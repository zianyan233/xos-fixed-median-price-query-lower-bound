import XCompose
import Mathlib.Data.Nat.Sqrt

/-! Integer-exponent consequence of an external exponential point-query
lower bound. Exponents are ordinary natural-number floors throughout. -/
namespace Median.Adaptive
noncomputable section
variable {d n m w : ℕ} {Q A R U V Z : Type}

theorem square_le_two_pow {s : ℕ} (h : 4 ≤ s) : s*s ≤ 2^s := by
  induction s, h using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [Nat.pow_succ]
    have hg := Nat.mul_le_mul_right s hs
    nlinarith

theorem root_items (hd : 0 < d) : Nat.sqrt (itemCount d) ≤ 3000*d := by
  have h := (Nat.sqrt_le _).trans (item_quadratic hd).2
  by_contra bad
  have g : 3000*d < Nat.sqrt (itemCount d) := by omega
  have q := Nat.mul_self_lt_mul_self_iff.mpr g
  nlinarith

theorem overhead {c : ℕ} (hc : 0 < c) (size : 8*c*c ≤ d) :
    d+1 ≤ 2^(d/(2*c)) := by
  let s := d/(2*c)
  have p : 0 < 2*c := by omega
  have hs : 4*c ≤ s := (Nat.le_div_iff_mul_le p).mpr (by nlinarith)
  have h : d+1 ≤ 2*c*(s+1) := Nat.lt_mul_div_succ d p
  have a : 2*c*(s+1) ≤ s*s := by
    have g := Nat.mul_le_mul_left s hs
    nlinarith
  exact (h.trans a).trans (square_le_two_pow (by omega))

theorem exponent_compare {c : ℕ} (hd : 0 < d) (hc : 0 < c) :
    Nat.sqrt (itemCount d) / (6000*c) ≤ d/(2*c) := by
  have p : 0 < 2*c := by omega
  apply (Nat.le_div_iff_mul_le p).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3000 by decide)
  have h := (Nat.div_mul_le_self (Nat.sqrt (itemCount d)) (6000*c)).trans (root_items hd)
  calc
    _ = Nat.sqrt (itemCount d) / (6000*c) * (6000*c) := by ring
    _ ≤ _ := h

theorem absorb_overhead {c : ℕ} (hc : 0 < c) (size : 8*c*c ≤ d)
    (cost : 2^(d/c) ≤ (d+1)*n) :
    2^(Nat.sqrt (itemCount d)/(6000*c)) ≤ n := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) size
  let s := d/(2*c)
  have hi : s + s ≤ d / c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    have q : s * (2*c) ≤ d := Nat.div_mul_le_self d (2*c)
    nlinarith
  have a : 2^(Nat.sqrt (itemCount d)/(6000*c)) ≤ 2^s :=
    Nat.pow_le_pow_right (by decide) (exponent_compare hd hc)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  calc
    _ ≤ 2^s * 2^s := Nat.mul_le_mul (overhead hc size) a
    _ = 2^(s+s) := (pow_add (2:ℕ) s s).symm
    _ ≤ 2^(d/c) := Nat.pow_le_pow_right (by decide) hi
    _ ≤ _ := cost

theorem more_items {e : ℕ} (h : d < e) : itemCount d < itemCount e := by
  rw [item_count,item_count]
  nlinarith [Nat.mul_le_mul_right (d+1) (show d+1 ≤ e by omega)]

variable {Ω I : Type} [Fintype I] [DecidableEq I]

/-- The hard premise is a point-query statement only. It mentions no
prices, auction instances or sample handles. -/
theorem median_lower (lab : I → Fin d) (M : ℝ) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    {c : ℕ} (hc : 0 < c) (size : 8*c*c ≤ d)
    (μ : Score Ω) (hard : BrouwerLower μ d (2^(d/c)))
    (prep : Ω → Q → Slot I A d) (alg : Ω → Tree Q A (Prices d) n)
    (event : Map d → Prices d → Prop)
    (bridge : ∀ F, SelfMap F → Lip79 F → ∀ p, event F p → GridSuccess F p)
    (success : ∀ F, SelfMap F → Lip79 F →
      2/3 ≤ μ.mass (fun ω => event F (Tree.run (response lab M prep ω F) (alg ω)))) :
    2^(Nat.sqrt (itemCount d)/(6000*c)) ≤ n := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) size
  exact absorb_overhead hc size
    (query_transfer lab M hd big μ hard prep alg event bridge success)

#print axioms square_le_two_pow
#print axioms root_items
#print axioms overhead
#print axioms exponent_compare
#print axioms absorb_overhead
#print axioms more_items
#print axioms median_lower
end
end Median.Adaptive
