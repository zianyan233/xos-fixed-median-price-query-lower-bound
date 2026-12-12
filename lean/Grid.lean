import Demand

namespace Median
open Finset
noncomputable section

def eps : ℝ := 1/1000000
def tgt (t : ℝ) := 5/(2*(4-t))
def clip (x : ℝ) := min (5/6:ℝ) (max (5/8:ℝ) x)
def dec (x : ℝ) := 4-5/(2*clip x)
def UnitR (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

theorem eps_pos : 0 < eps := by unfold eps; norm_num
theorem tgt_range {t : ℝ} (ht : UnitR t) : 5/8 ≤ tgt t ∧ tgt t ≤ 5/6 := by
  have hp : 0 < 2*(4-t) := by linarith [ht.2]
  unfold tgt
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [ht.1,ht.2]

theorem clip_range (x : ℝ) : 5/8 ≤ clip x ∧ clip x ≤ 5/6 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem dec_unit (x : ℝ) : UnitR (dec x) := by
  obtain ⟨lo,hi⟩ := clip_range x
  have hp : 0 < 2 * clip x := by linarith
  unfold UnitR dec
  constructor
  · have b : 5 / (2*clip x) ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  · have b : (3:ℝ) ≤ 5 / (2*clip x) := (le_div_iff₀ hp).mpr (by linarith)
    linarith

theorem unsold_bound {z t : ℝ} (ht : UnitR t)
    (h : |z * (4-t)/5 - 1/2| ≤ eps) : |z - tgt t| ≤ 2*eps := by
  have hp : 0 < 2*(4-t) := by linarith [ht.2]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold tgt
  rw [abs_le,le_sub_iff_add_le',sub_le_iff_le_add]
  unfold eps at hl hu ⊢
  constructor
  · rw [← le_sub_iff_add_le, div_le_iff₀ hp]
    linarith [ht.2]
  · rw [← sub_le_iff_le_add, sub_le_comm, le_div_iff₀ hp]
    linarith [ht.2]

theorem dec_bound {x t w : ℝ} (ht : UnitR t)
    (h : |x - tgt t| ≤ w) : |dec x - t| ≤ 7*w := by
  have hw := le_trans (abs_nonneg _) h
  have htgt := tgt_range ht
  have hx : |clip x - tgt t| ≤ w := by
    obtain ⟨hl,hu⟩ := abs_le.mp h
    unfold clip
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      exact le_min (by linarith [htgt.2]) (le_max_of_le_right (by linarith))
    · rw [sub_le_iff_le_add]
      exact min_le_of_right_le (max_le (by linarith [htgt.1]) (by linarith))
  have lo := (clip_range x).1
  have hp : 0 < 2*clip x := by linarith
  have pos : 0 ≤ 4-t := by linarith [ht.2]
  have eq : (4-t) * tgt t = 5/2 := by
    have n : 4-t ≠ 0 := by linarith [ht.2]
    unfold tgt
    field_simp
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pos
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pos
  have c := mul_nonneg hw ht.1
  have d := mul_le_mul_of_nonneg_left lo hw
  unfold dec
  apply abs_le.mpr
  constructor
  · have q : 5/(2*clip x) ≤ 4 - (t - 7*w) := by
      rw [div_le_iff₀ hp]
      linarith
    linarith
  · have q : 4 - (t + 7*w) ≤ 5/(2*clip x) := by
      rw [le_div_iff₀ hp]
      linarith
    linarith

/-- A single rotated stratum. The thresholds may be heterogeneous. -/
def kept (L : ℕ) (u : ℝ) (z : ℕ → ℝ) :=
   (range L).filter (fun r : ℕ => (r:ℝ)+u ≤ L * z r)

theorem stratified {L : ℕ} (lp : 0 < L) {z : ℕ → ℝ} {t w u : ℝ}
    (ht : UnitR t) (hw : 0 ≤ w) (hu : UnitR u)
    (hz : ∀ r < L, |z r - t| ≤ w) :
    |((kept L u z).card:ℝ) / L - t| ≤ w + 1 / (L:ℝ) := by
  let a := kept L u z
  have lp' : 0 < (L:ℝ) := by exact_mod_cast lp
  have le : a.card ≤ L := by
    have p : a ⊆ range L := filter_subset _ _
    exact (card_le_card p).trans (le_of_eq (card_range L))
  have h1 : (a.card:ℝ) ≤ (L:ℝ) * (t + w) + 1 := by
    by_cases h : a.card = 0
    · rw [h,Nat.cast_zero]
      linarith [mul_nonneg lp'.le (add_nonneg ht.1 hw)]
    have ls : (range (a.card-1)).card < a.card := by rw [card_range]; omega
    obtain ⟨j,jm,jl⟩ := exists_mem_notMem_of_card_lt_card ls
    obtain ⟨jr,jv⟩ := mem_filter.mp jm
    have nl := mem_range.mp jr
    have nj : a.card ≤ j + 1 := by simp only [mem_range] at jl; omega
    have sj : (a.card:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast nj
    have up : z j ≤ t+w := by linarith [(abs_le.mp (hz j nl)).2]
    have mu := mul_le_mul_of_nonneg_left up lp'.le
    linarith [hu.1]
  have h2 : (L:ℝ) * (t - w) ≤ (a.card:ℝ) + 1 := by
    by_cases h : a.card = L
    · rw [h]; linarith [mul_le_mul_of_nonneg_left (show t-w ≤ 1 by linarith [ht.2]) lp'.le]
    have ls : a.card < (range (a.card + 1)).card := by rw [card_range]; omega
    obtain ⟨j,jm,jl⟩ := exists_mem_notMem_of_card_lt_card ls
    have lj := mem_range.mp jm
    have nj : j < L := by omega
    have no : ¬ ((j:ℝ)+u ≤ L*z j) := fun v => jl (mem_filter.mpr ⟨mem_range.mpr nj,v⟩)
    have sj : (j:ℝ) ≤ a.card := by exact_mod_cast (Nat.le_of_lt_succ lj)
    have dn : t-w ≤ z j := by linarith [(abs_le.mp (hz j nj)).1]
    have mu := mul_le_mul_of_nonneg_left dn lp'.le
    linarith [hu.2]
  change |(a.card:ℝ) / L - t| ≤ w + 1/(L:ℝ)
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

#print axioms unsold_bound
#print axioms dec_bound
#print axioms stratified
end
end Median
