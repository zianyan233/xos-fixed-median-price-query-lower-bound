import Adaptive

/-! Local valuation information, followed by any free postprocessing.
Quotations are already adjusted for the sampled additive coefficients.
The price, handle address, gate coins, and postprocessor can depend on the
visible request and an external random tape, not on unobserved map values. -/
namespace Median.Adaptive
noncomputable section
variable {d n m w : ℕ} {Q A R U V Z : Type}

open scoped Classical
abbrev Map (d : ℕ) := Vec d → Vec d
abbrev Point (d : ℕ) := {x : Vec d // Cube x}
def pointOracle (F : Map d) (x : Point d) := F x.1

/-- All unused locations can be filled with zero: the locality result is
valid for arbitrary maps, not merely Lipschitz ones. Identical query points
do not present a problem, since their true replies agree. -/
def fill (p : Fin n → Point d) (r : Fin n → Vec d) : Map d :=
  fun x => if h : ∃ i, (p i).1 = x then r h.choose else fun _ => 0

theorem fill_observed (p : Fin n → Point d) (F : Map d) (i : Fin n) :
    fill p (fun j => pointOracle F (p j)) (p i).1 = F (p i).1 := by
  classical
  have h : ∃ j, (p j).1 = (p i).1 := ⟨i,rfl⟩
  unfold fill
  rw [dif_pos h]
  exact congrArg F h.choose_spec

def Covered (d : ℕ) (observe : Map d → A) : Prop :=
  ∃ pts : Fin (d+1) → Point d, ∀ F G : Map d,
    (∀ i, F (pts i).1 = G (pts i).1) → observe F = observe G

/-- An agreement theorem becomes a decision tree without access to any
hard-coded map. The tree is chosen outside the universal quantifier on F. -/
theorem simulate (observe : Map d → Q → A)
    (cover : ∀ q, Covered d (fun F => observe F q))
    (out : R → Z) (t : Tree Q A R n) :
    ∃ u : Tree (Point d) (Vec d) Z ((d+1)*n),
      ∀ F, Tree.run (pointOracle F) u = out (Tree.run (observe F) t) := by
  unfold Covered at cover
  choose pts agree using cover
  let reply : Q → (Fin (d+1) → Vec d) → A := fun q v => observe (fill (pts q) v) q
  refine ⟨Tree.compile pts reply out t,?_⟩
  intro F
  apply Tree.run_compile
  intro q
  exact agree q _ F (fill_observed (pts q) F)

/-- A strengthened oracle. fixed handles map-independent replies. slice
can use the entire gate vector for a fixed S, including value and prescribed
support. quote can use all tied demand optimizers, not just one of them. -/
inductive Slot (I A : Type) (d : ℕ)
  | fixed (a : A)
  | slice (coins : Vec d) (S : Finset I) (post : (I → ℝ) → A)
  | quote (coins : Vec d) (p q : I → ℝ)
      (post : (Finset I → Finset I → Prop) → A)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (lab : I → Fin d) (M : ℝ)

def answer (F : Map d) : Slot I A d → A
  | .fixed a => a
  | .slice coins S post => post (gate lab (encode F) coins S)
  | .quote coins p q post => post (Demand lab (copies d) M p q (gate lab (encode F) coins))

omit [Fintype I] in
theorem slice_one (coins : Vec d) (S : Finset I) (F G : Map d)
    (agree : F (location (code (cnt lab S))) = G (location (code (cnt lab S)))) :
    gate lab (encode F) coins S = gate lab (encode G) coins S := by
  funext j
  unfold gate encode
  split_ifs <;> first | rfl | (rename_i n h h'; rw [agree] at h; contradiction)

theorem answer_covered (big : 3*(Fintype.card I:ℝ)+1 ≤ M) (s : Slot I A d) :
    Covered d (fun F => answer lab M F s) := by
  cases s with
  | fixed a =>
    exact ⟨fun _ => ⟨fun _ => 0,fun _ => ⟨le_rfl,by norm_num⟩⟩,fun _ _ _ => rfl⟩
  | slice coins S post =>
    let x := code (cnt lab S)
    refine ⟨fun _ => ⟨location x,location_cube x⟩,?_⟩
    intro F G h
    exact congrArg post (slice_one lab coins S F G (h 0))
  | quote coins p q post =>
    obtain ⟨pts,inside,valid⟩ := continuous_queries lab M p q big
    refine ⟨fun i => ⟨pts i,inside i⟩,?_⟩
    intro F G h
    exact congrArg post (funext fun S => funext fun T => propext (valid F G coins h S T))

/-- Value and deterministic support coefficients of the sampled reader
use just one slice. Each coefficient of the additive perturbation is fixed
on this handle. The disjoint input/output item sets are two copies of I. -/
def payload (r t : I → ℝ) (S T : Finset I) (row : I → ℝ) :
    ℝ × (I → ℝ) × (I → ℝ) :=
  (fee M S + bulk lab (copies d) M S + (∑ j ∈ T, row j) +
      (∑ j ∈ S, r j) + ∑ j ∈ T, t j,
    (fun j => if j ∈ S then share lab (copies d) M S j + r j else 0),
    (fun j => if j ∈ T then row j + t j else 0))

theorem payload_response (F : Map d) (coins : Vec d) (r t : I → ℝ) (S T : Finset I) :
    answer lab M F (.slice coins S (payload lab M r t S T)) =
    (reader lab (copies d) M (gate lab (encode F) coins) S T +
      (∑ j ∈ S, r j) + ∑ j ∈ T, t j,
     (fun j => if j ∈ S then share lab (copies d) M S j + r j else 0),
     (fun j => if j ∈ T then gate lab (encode F) coins S j + t j else 0)) := rfl

#print axioms fill_observed
#print axioms simulate
#print axioms answer_covered
#print axioms payload_response
end
end Median.Adaptive
