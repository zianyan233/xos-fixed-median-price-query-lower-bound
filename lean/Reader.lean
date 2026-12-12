import Shift
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Median
open Finset
noncomputable section
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (lab : I → Fin d) (L : ℕ) (M : ℝ)
variable (C : Finset I → I → ℝ)

def cnt (S : Finset I) (i : Fin d) := (S.filter (fun j => lab j = i)).card

def bulk (S : Finset I) := ∑ i : Fin d,
    M * (cnt lab S i : ℝ) * (2 * L + 1 - cnt lab S i)

def fee (S : Finset I) : ℝ := if S = ∅ then 0 else M * Fintype.card I

def reader (S T : Finset I) := fee M S + bulk lab L M S + ∑ j ∈ T, C S j

def marginal (k : ℕ) := 2*M*((L:ℝ) - k)

def Accurate : Prop := ∀ S j, 0 ≤ C S j ∧ C S j ≤ 3
def FullEmpty : Prop := ∀ j, C ∅ j = 3
def Capacity : Prop := ∀ i, cnt lab univ i ≤ L

omit [Fintype I] [DecidableEq I] in
theorem cnt_mono {S T : Finset I} (h : S ⊆ T) (i : Fin d) :
    cnt lab S i ≤ cnt lab T i :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype I] in
theorem cnt_add {S : Finset I} {j : I} (hj : j ∉ S) (i : Fin d) :
    cnt lab (insert j S) i = cnt lab S i + if lab j = i then 1 else 0 := by
  by_cases h : lab j = i <;> simp [cnt, filter_insert, h, hj, card_insert_of_notMem]

omit [Fintype I] in
theorem bulk_add {S : Finset I} {j : I} (hj : j ∉ S) :
    bulk lab L M (insert j S) = bulk lab L M S + marginal L M (cnt lab S (lab j)) := by
  rw [← sub_eq_iff_eq_add']
  unfold bulk
  rw [← sum_sub_distrib, sum_eq_single (lab j)]
  · rw [cnt_add lab hj, if_pos rfl, Nat.cast_add, Nat.cast_one]
    unfold marginal
    ring
  · intro i _ h
    rw [cnt_add lab hj, if_neg (Ne.symm h), Nat.add_zero, sub_self]
  · simp

omit [Fintype I] [DecidableEq I] in
theorem coefficient_sum (h : Accurate C) (N : ℕ) (S T : Finset I) (hn : T.card ≤ N) :
    0 ≤ ∑ j ∈ T, C S j ∧ ∑ j ∈ T, C S j ≤ 3*(N:ℝ) := by
  constructor
  · exact sum_nonneg fun j _ => (h S j).1
  · have b := sum_le_card_nsmul T (C S) 3 fun j _ => (h S j).2
    rw [nsmul_eq_mul] at b
    have a : (T.card:ℝ) ≤ N := by exact_mod_cast hn
    linarith

omit [DecidableEq I] in
theorem coeff_bounds (h : Accurate C) (S T : Finset I) :
    0 ≤ ∑ j ∈ T, C S j ∧ ∑ j ∈ T, C S j ≤ 3*(Fintype.card I:ℝ) :=
  coefficient_sum C h _ S T (card_le_univ _)

theorem fee_add_le (hm : 0 ≤ M) (S : Finset I) (j : I) :
    fee M S ≤ fee M (insert j S) := by
  unfold fee
  rw [if_neg (insert_nonempty _ _).ne_empty]
  split
  · positivity
  · exact le_rfl

theorem marginal_lower (cap : Capacity lab L) (hm : 0 ≤ M)
    {S : Finset I} {j : I} (hj : j ∉ S) :
    2 * M ≤ marginal L M (cnt lab S (lab j)) := by
  have q := (cnt_mono lab (subset_univ (insert j S)) (lab j)).trans (cap _)
  rw [cnt_add lab hj, if_pos rfl] at q
  have k : (cnt lab S (lab j):ℝ) + 1 ≤ L := by exact_mod_cast q
  unfold marginal
  nlinarith

theorem always_read (cap : Capacity lab L) (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    (hne : 1 ≤ Fintype.card I) (hc : Accurate C)
    {S : Finset I} {j : I} (hj : j ∉ S) (T : Finset I) :
    reader lab L M C S T + 2 < reader lab L M C (insert j S) T := by
  have hh : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hne
  have hm : 0 ≤ M := by linarith
  have b := fee_add_le M hm S j
  have q := marginal_lower lab L M cap hm hj
  unfold reader; rw [bulk_add lab L M hj]
  linarith [(coeff_bounds C hc S T).2, (coeff_bounds C hc (insert j S) T).1]

def XOS (v : Finset I → Finset I → ℝ) : Prop :=
  ∀ S T : Finset I, ∃ u w : I → ℝ,
    (∀ j, 0 ≤ u j ∧ 0 ≤ w j) ∧
    (∀ j ∉ S, u j = 0) ∧ (∀ j ∉ T, w j = 0) ∧
    v S T = (∑ j ∈ S, u j) + ∑ j ∈ T, w j ∧
    ∀ A B : Finset I, (∑ j ∈ A, u j) + ∑ j ∈ B, w j ≤ v A B

def share (S : Finset I) (j : I) :=
  (M * Fintype.card I / (S.card:ℝ)) + M * (2*(L:ℝ)+1 - cnt lab S (lab j))

omit [Fintype I] [DecidableEq I] in
theorem expand_bulk (S : Finset I) :
    (∑ j ∈ S, M * (2*(L:ℝ)+1 - cnt lab S (lab j))) = bulk lab L M S := by
  rw [← sum_fiberwise S lab]
  unfold bulk
  apply sum_congr rfl
  intro i _
  have h :
      (∑ j ∈ S with lab j = i, M * (2*(L:ℝ)+1 - cnt lab S (lab j))) =
      ∑ _j ∈ S with lab _j = i, M * (2*(L:ℝ)+1 - cnt lab S i) := by
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [h, sum_const, nsmul_eq_mul]
  unfold cnt
  ring

theorem share_exact (S : Finset I) :
    (∑ j ∈ S, share lab L M S j) = fee M S + bulk lab L M S := by
  unfold share
  rw [sum_add_distrib, expand_bulk, sum_const, nsmul_eq_mul]
  by_cases he : S = ∅
  · simp [fee, he]
  have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  rw [mul_div_cancel₀ _ hn, fee, if_neg he]

omit [DecidableEq I] in
theorem share_nonneg (cap : Capacity lab L) (hm : 0 ≤ M) (S : Finset I) (j : I) :
    0 ≤ share lab L M S j := by
  have q : (cnt lab S (lab j):ℝ) ≤ L := by
    exact_mod_cast (cnt_mono lab (subset_univ S) (lab j)).trans (cap _)
  unfold share
  exact add_nonneg (by positivity) (mul_nonneg hm (by linarith [Nat.cast_nonneg (α := ℝ) L]))

theorem partial_share (hm : 0 ≤ M) {A S : Finset I} (ha : A ⊂ S) (ane : A ≠ ∅) :
    (∑ j ∈ A, share lab L M S j) + M ≤ fee M A + bulk lab L M A := by
  have hc : (A.card:ℝ)+1 ≤ S.card := by exact_mod_cast (card_lt_card ha)
  have hb : (S.card:ℝ) ≤ Fintype.card I := by exact_mod_cast S.card_le_univ
  have hp : 0 < (S.card:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) A.card]
  have fq : M ≤ M * Fintype.card I / (S.card:ℝ) :=
    (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hb hm)
  have w := mul_le_mul_of_nonneg_right hc (le_trans hm fq)
  rw [add_mul,one_mul,mul_div_cancel₀ _ hp.ne'] at w
  have bound : (∑ j ∈ A, M * (2*(L:ℝ)+1 - cnt lab S (lab j))) ≤ bulk lab L M A := by
    rw [← expand_bulk]
    apply sum_le_sum
    intro j _
    have n : (cnt lab A (lab j):ℝ) ≤ cnt lab S (lab j) := by
      exact_mod_cast cnt_mono lab ha.1 (lab j)
    exact mul_le_mul_of_nonneg_left (by linarith) hm
  unfold share
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, fee, if_neg ane]
  linarith

theorem reader_mono (cap : Capacity lab L) (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    (hc : Accurate C) {A S B T : Finset I} (hs : A ⊆ S) (ht : B ⊆ T) :
    reader lab L M C A B ≤ reader lab L M C S T := by
  have any (U : Finset I) : reader lab L M C A B ≤ reader lab L M C (U ∪ A) B := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U _ ih =>
      rw [insert_union]
      by_cases hi : i ∈ U ∪ A
      · rwa [insert_eq_of_mem hi]
      have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      have inc := always_read lab L M C cap hM hn hc hi B
      linarith
  have q := any S
  rw [union_eq_left.mpr hs] at q
  apply q.trans
  unfold reader
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg ht (fun j _ _ => (hc S j).1)) _

theorem dominated (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    (hc : Accurate C) (he : FullEmpty C)
    {A S : Finset I} (hs : A ⊆ S) (B : Finset I) :
    (∑ j ∈ A, share lab L M S j) + ∑ j ∈ B, C S j ≤ reader lab L M C A B := by
  have hm : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  by_cases ha : A = ∅
  · subst A
    have h : (∑ j ∈ B, C S j) ≤ ∑ j ∈ B, C ∅ j := by
      apply sum_le_sum
      intro j _
      rw [he j]
      exact (hc S j).2
    simpa [reader,bulk,cnt,fee] using h
  by_cases h : S ⊆ A
  · have f := Subset.antisymm hs h
    subst A
    rw [share_exact]
    exact le_rfl
  have p := partial_share lab L M hm (show A ⊂ S from ⟨hs,h⟩) ha
  unfold reader
  linarith [(coeff_bounds C hc S B).2,(coeff_bounds C hc A B).1]

omit [Fintype I] in
theorem masked_sum (A S : Finset I) (f : I → ℝ) :
    (∑ j ∈ A, if j ∈ S then f j else 0) = ∑ j ∈ A ∩ S, f j := by
  rw [← sum_filter]
  have e : A.filter (· ∈ S) = A ∩ S := by ext; simp
  rw [e]

theorem reader_xos (cap : Capacity lab L) (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    (hc : Accurate C) (he : FullEmpty C) : XOS (reader lab L M C) := by
  have hm : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  intro S T
  refine ⟨fun j => if j ∈ S then share lab L M S j else 0,
     fun j => if j ∈ T then C S j else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · dsimp only; split; exact share_nonneg lab L M cap hm S j; exact le_rfl
    · dsimp only; split; exact (hc S j).1; exact le_rfl
  · intro j h; exact if_neg h
  · intro j h; exact if_neg h
  · rw [masked_sum,masked_sum,inter_self,inter_self,share_exact]; rfl
  · intro A B
    rw [masked_sum,masked_sum]
    exact (dominated lab L M C hM hc he inter_subset_right (B ∩ T)).trans
      (reader_mono lab L M C cap hM hc inter_subset_left inter_subset_left)

omit [Fintype I] in
theorem xos_additive {v : Finset I → Finset I → ℝ} (h : XOS v)
    {r t : I → ℝ} (hr : ∀ j, 0 ≤ r j) (ht : ∀ j, 0 ≤ t j) :
    XOS (fun S T => v S T + (∑ j ∈ S, r j) + ∑ j ∈ T, t j) := by
  intro S T
  obtain ⟨u,w,pos,us,wt,ex,le⟩ := h S T
  refine ⟨fun j => u j + if j ∈ S then r j else 0, fun j => w j + if j ∈ T then t j else 0,
    ?_,?_,?_,?_,?_⟩
  · intro j
    constructor
    · exact add_nonneg (pos j).1 (by split; exact hr j; exact le_rfl)
    · exact add_nonneg (pos j).2 (by split; exact ht j; exact le_rfl)
  · intro j hj; simp [us j hj,hj]
  · intro j hj; simp [wt j hj,hj]
  · dsimp only; rw [sum_add_distrib,sum_add_distrib,masked_sum,masked_sum,inter_self,inter_self,ex]; ring
  · intro A B
    rw [sum_add_distrib,sum_add_distrib,masked_sum,masked_sum]
    have lt : (∑ j ∈ A ∩ S, r j) ≤ ∑ j ∈ A, r j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ => hr j
    have rt : (∑ j ∈ B ∩ T, t j) ≤ ∑ j ∈ B, t j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ => ht j
    linarith [le A B]

#print axioms bulk_add
#print axioms always_read
#print axioms partial_share
#print axioms reader_mono
#print axioms reader_xos
#print axioms xos_additive
end
end Median
