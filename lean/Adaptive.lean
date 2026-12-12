import Strata
import Mathlib.Data.Fin.Tuple.Basic

/-! An adaptive tree of budget n can stop before n. Its query at each
node is a function only of the fixed tree and replies seen so far.
All observations of the oracle occur at ask nodes. -/
namespace Median.Adaptive
noncomputable section
variable {d n m w : ℕ} {Q A R U V Z : Type}

inductive Tree (Q A R : Type) : ℕ → Type
  | done {n : ℕ} (result : R) : Tree Q A R n
  | ask {n : ℕ} (request : Q) (next : A → Tree Q A R n) : Tree Q A R (n+1)

namespace Tree

def run (oracle : Q → A) : {n : ℕ} → Tree Q A R n → R
  | _, .done x => x
  | _, .ask q next => run oracle (next (oracle q))

/-- Make one batch, then continue adaptively with the full tuple of replies.
The postprocessor sees no oracle and may consume at most m further queries. -/
def batch : {n : ℕ} → (Fin n → Q) → ((Fin n → A) → Tree Q A R m) → Tree Q A R (m+n)
  | 0, _, post => post Fin.elim0
  | n+1, pts, post =>
    .ask (pts 0) (fun a => batch (fun i : Fin n => pts i.succ)
      (fun tail => post (Fin.cons (α:=fun _ => A) a tail)))

theorem run_batch (oracle : Q → A) (pts : Fin n → Q) (post : (Fin n → A) → Tree Q A R m) :
    run oracle (batch pts post) = run oracle (post (fun i => oracle (pts i))) := by
  induction n with
  | zero =>
    rw [batch]
    exact congrArg (fun v => run oracle (post v)) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [batch,run,ih]
    apply congrArg (fun v => run oracle (post v))
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp

/-- Compile each source query to a width-w batch, then follow the branch
selected by the fully reconstructed answer. -/
def compile (queries : Q → Fin w → U) (reply : Q → (Fin w → V) → A) (out : R → Z) :
    {n : ℕ} → Tree Q A R n → Tree U V Z (w*n)
  | _, .done x => .done (out x)
  | _, .ask q next => batch (queries q) (fun y => compile queries reply out (next (reply q y)))

theorem run_compile (queries : Q → Fin w → U) (reply : Q → (Fin w → V) → A)
    (out : R → Z) (small : U → V) (big : Q → A)
    (correct : ∀ q, reply q (fun i => small (queries q i)) = big q)
    (t : Tree Q A R n) :
    run small (compile queries reply out t) = out (run big t) := by
  induction t with
  | done x => rfl
  | ask q next ih =>
    rw [compile,run_batch,correct,run]
    exact ih _

end Tree
#print axioms Tree.run_batch
#print axioms Tree.run_compile
end
end Median.Adaptive
