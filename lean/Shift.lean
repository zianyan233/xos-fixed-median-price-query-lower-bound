import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local code for a count vector. All answers in a unit cube around a
    demand-query center are determined by at most d+1 hidden evaluations. -/
namespace Median

def width (d : ℕ) := 2 * (d + 1)
def copies (d : ℕ) := 1000000 * width d
def Blocked (d k s : ℕ) : Prop :=
  (k + 2*s) % width d = 0 ∨ (k + 2*s) % width d + 1 = width d

theorem block_unique {d k s t : ℕ} (hs : s ≤ d) (ht : t ≤ d)
    (bs : Blocked d k s) (bt : Blocked d k t) : s = t := by
  let a := (k + 2*s) / width d
  let b := (k + 2*t) / width d
  let u := (k + 2*s) % width d
  let v := (k + 2*t) % width d
  have aa : 2 * ((d+1)*a) + u = k + 2*s := by
    rw [← Nat.mul_assoc]; exact Nat.div_add_mod _ _
  have bb : 2 * ((d+1)*b) + v = k + 2*t := by
    rw [← Nat.mul_assoc]; exact Nat.div_add_mod _ _
  have us : u = 0 ∨ u + 1 = 2 * (d+1) := bs
  have vs : v = 0 ∨ v + 1 = 2 * (d+1) := bt
  have ev : u = v := by omega
  rcases lt_trichotomy a b with ab|ab|ab
  · have q := Nat.mul_le_mul_left (d+1) (show a+1 ≤ b from ab)
    rw [Nat.mul_add, Nat.mul_one] at q
    omega
  · rw [ab] at aa; omega
  · have q := Nat.mul_le_mul_left (d+1) (show b+1 ≤ a from ab)
    rw [Nat.mul_add, Nat.mul_one] at q
    omega

def Safe {d : ℕ} (k : Fin d → ℕ) (s : ℕ) : Prop :=
  s ≤ d ∧ ∀ i, ¬ Blocked d (k i) s

theorem safe_exists {d : ℕ} (k : Fin d → ℕ) : ∃ s, Safe k s := by
  classical
  by_contra no
  have h : ∀ s : Fin (d+1), ∃ i : Fin d, Blocked d (k i) s.val := by
    intro s
    by_contra h'
    exact no ⟨s.val,Nat.le_of_lt_succ s.isLt,fun i e => h' ⟨i,e⟩⟩
  choose f hf using h
  have inj : Function.Injective f := by
    intro s t eq
    have H := hf s
    rw [eq] at H
    exact Fin.ext (block_unique (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ t.isLt)
      H (hf t))
  have bad := Fintype.card_le_of_injective f inj
  simp at bad

open scoped Classical in
noncomputable def shift {d : ℕ} (k : Fin d → ℕ) : ℕ := Nat.find (safe_exists k)

theorem shift_safe {d : ℕ} (k : Fin d → ℕ) : Safe k (shift k) := by
  classical
  exact Nat.find_spec (safe_exists k)

def snap (d k s : ℕ) := width d * ((k + 2*s) / width d) - 2*s

theorem snap_bounds (d k s : ℕ) : snap d k s ≤ k ∧ k < snap d k s + width d := by
  have h := Nat.div_add_mod (k+2*s) (width d)
  have m := Nat.mod_lt (k+2*s) (show 0 < width d by unfold width; omega)
  unfold snap
  omega

theorem snap_eq {d k a s : ℕ} (ok : ¬ Blocked d k s) (h : k ≤ a+1) (g : a ≤ k+1) :
    snap d k s = snap d a s := by
  have h0 := Nat.div_add_mod (k+2*s) (width d)
  have m := Nat.mod_lt (k+2*s) (show 0 < width d by unfold width; omega)
  unfold Blocked at ok
  have div : (a + 2*s) / width d = (k + 2*s) / width d := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm _ (width d), Nat.mul_add, Nat.mul_one]; omega
  unfold snap
  rw [div]

def centerCode {d : ℕ} (a : Fin d → ℕ) (s : Fin (d+1)) (i : Fin d) : ℕ :=
  snap d (a i) s.val
noncomputable def code {d : ℕ} (k : Fin d → ℕ) (i : Fin d) : ℕ :=
  snap d (k i) (shift k)
def Near {d : ℕ} (k a : Fin d → ℕ) : Prop := ∀ i, k i ≤ a i+1 ∧ a i ≤ k i+1

theorem query_cover {d : ℕ} {k a : Fin d → ℕ} (h : Near k a) :
    ∃ s : Fin (d+1), code k = centerCode a s := by
  have hs := shift_safe k
  refine ⟨⟨shift k,Nat.lt_succ_of_le hs.1⟩,?_⟩
  funext i
  exact snap_eq (hs.2 i) (h i).1 (h i).2

theorem oracle_local {d : ℕ} {T : Type*} (a : Fin d → ℕ)
    (f g : (Fin d → ℕ) → T)
    (hag : ∀ s : Fin (d+1), f (centerCode a s) = g (centerCode a s))
    {k : Fin d → ℕ} (h : Near k a) : f (code k) = g (code k) := by
  obtain ⟨s,hs⟩ := query_cover h
  rw [hs,hag]

#print axioms block_unique
#print axioms safe_exists
#print axioms snap_bounds
#print axioms query_cover
#print axioms oracle_local
end Median
