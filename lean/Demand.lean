import Reader
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

namespace Median
open Finset
noncomputable section
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (lab : I → Fin d) (L : ℕ) (M : ℝ)
variable (p q : I → ℝ)
variable (C : Finset I → I → ℝ)

def baseline (S : Finset I) := bulk lab L M S - ∑ j ∈ S, p j
def surplus (S T : Finset I) := reader lab L M C S T - (∑ j ∈ S, p j) - ∑ j ∈ T, q j

def Demand (S T : Finset I) : Prop :=
  ∀ U V, surplus lab L M p q C U V ≤ surplus lab L M p q C S T

def Center (S : Finset I) : Prop := ∀ U, baseline lab L M p U ≤ baseline lab L M p S

def Stable (S : Finset I) : Prop :=
  ∀ U, (S.Nonempty → U.Nonempty) →
    baseline lab L M p U ≤ baseline lab L M p S + 3 * Fintype.card I

omit [DecidableEq I] in
theorem center_exists : ∃ S, Center lab L M p S := by
  obtain ⟨S,_,h⟩ := exists_max_image univ (baseline lab L M p) univ_nonempty
  exact ⟨S,fun U => h U (mem_univ _)⟩

theorem demand_exists : ∃ S T, Demand lab L M p q C S T := by
  obtain ⟨⟨S,T⟩,_,h⟩ := exists_max_image univ
    (fun z : Finset I × Finset I => surplus lab L M p q C z.1 z.2) univ_nonempty
  exact ⟨S,T,fun U V => h (U,V) (mem_univ _)⟩

omit [DecidableEq I] in
theorem center_stable {S : Finset I} (h : Center lab L M p S) :
    Stable lab L M p S := by
  intro U _
  linarith [h U,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem demand_stable (hm : 0 ≤ M) (hc : Accurate C)
    {S T : Finset I} (h : Demand lab L M p q C S T) :
    Stable lab L M p S := by
  intro U hsub
  have hf : fee M S ≤ fee M U := by
    unfold fee
    by_cases hs : S = ∅
    · rw [if_pos hs]
      split
      · exact le_rfl
      · positivity
    · rw [if_neg hs, if_neg (hsub (nonempty_iff_ne_empty.mpr hs)).ne_empty]
  have hh := h U T
  unfold surplus reader at hh
  unfold baseline
  linarith [(coeff_bounds C hc S T).2,(coeff_bounds C hc U T).1]

omit [Fintype I] in
theorem baseline_insert {S : Finset I} {j : I} (h : j ∉ S) :
    baseline lab L M p (insert j S) =
    baseline lab L M p S + marginal L M (cnt lab S (lab j)) - p j := by
  unfold baseline
  rw [sum_insert h, bulk_add lab L M h]
  ring

theorem count_bound (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    {S A : Finset I} (hs : Stable lab L M p S) (ha : Stable lab L M p A)
    (i : Fin d) : cnt lab S i ≤ cnt lab A i + 1 := by
  by_contra bad
  have lt : (A.filter (fun j => lab j = i)).card < (S.filter (fun j => lab j = i)).card :=
    lt_trans (Nat.lt_succ_self _) (lt_of_not_ge bad)
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨js,ji⟩ := mem_filter.mp hj
  have ja : j ∉ A := fun e => hj' (mem_filter.mpr ⟨e,ji⟩)
  have ha' := ha (insert j A) (fun _ => insert_nonempty _ _)
  rw [baseline_insert lab L M p ja,ji] at ha'
  have ceq : cnt lab S i = cnt lab (S.erase j) i + 1 := by
    have h := cnt_add lab (notMem_erase j S) i
    rw [insert_erase js, if_pos ji] at h
    exact h
  have near : cnt lab A i + 1 ≤ cnt lab (S.erase j) i := by omega
  have ne : (S.erase j).Nonempty := by
    apply card_pos.mp
    have q : cnt lab (S.erase j) i ≤ (S.erase j).card := card_filter_le _ _
    omega
  have hs' := hs (S.erase j) (fun _ => ne)
  have er := baseline_insert lab L M p (notMem_erase j S)
  rw [insert_erase js, ji] at er
  rw [er] at hs'
  have realle : (cnt lab A i:ℝ) + 1 ≤ cnt lab (S.erase j) i := by exact_mod_cast near
  have hm : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have mul := mul_le_mul_of_nonneg_left realle hm
  unfold marginal at ha' hs'
  linarith

theorem demand_local (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M) (hc : Accurate C)
    {S A T : Finset I} (hs : Demand lab L M p q C S T) (ha : Center lab L M p A) :
    Near (cnt lab S) (cnt lab A) := by
  have hm : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have a := center_stable lab L M p ha
  have b := demand_stable lab L M p q C hm hc hs
  exact fun i => ⟨count_bound lab L M p hM b a i,count_bound lab L M p hM a b i⟩

abbrev Hidden (d : ℕ) := (Fin d → ℕ) → Fin d → ℝ
def gate (F : Hidden d) (w : Fin d → ℝ) (S : Finset I) (j : I) : ℝ :=
  if S = ∅ then 3 else if w (lab j) ≤ F (code (cnt lab S)) (lab j) then 3 else 0

omit [Fintype I] in
theorem gate_ok (F : Hidden d) (w : Fin d → ℝ) : Accurate (gate lab F w) := by
  intro S j
  unfold gate
  split_ifs <;> norm_num

omit [Fintype I] in
theorem gate_empty (F : Hidden d) (w : Fin d → ℝ) : FullEmpty (gate lab F w) := by
  intro j; simp [gate]

theorem active_xos (cap : Capacity lab L) (hM : 3 * (Fintype.card I:ℝ)+1 ≤ M)
    (F : Hidden d) (w : Fin d → ℝ) {r t : I → ℝ}
    (hr : ∀ j, 0 ≤ r j) (ht : ∀ j, 0 ≤ t j) :
    XOS (fun S T => reader lab L M (gate lab F w) S T +
      (∑ j ∈ S, r j) + ∑ j ∈ T, t j) :=
  xos_additive (reader_xos lab L M _ cap hM (gate_ok lab F w) (gate_empty lab F w)) hr ht

theorem transfer_demand (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    {S T A : Finset I} (ha : Center lab L M p A) (F G : Hidden d) (w : Fin d → ℝ)
    (agree : ∀ s : Fin (d+1), F (centerCode (cnt lab A) s) = G (centerCode (cnt lab A) s))
    (hs : Demand lab L M p q (gate lab F w) S T) :
    Demand lab L M p q (gate lab G w) S T := by
  have eq (U V : Finset I) (h : Near (cnt lab U) (cnt lab A)) :
      surplus lab L M p q (gate lab G w) U V = surplus lab L M p q (gate lab F w) U V := by
    have zg := oracle_local (cnt lab A) F G agree h
    simp only [surplus,reader,gate,zg]
  obtain ⟨U,V,hu⟩ := demand_exists lab L M p q (gate lab G w)
  intro U' V'
  apply (hu U' V').trans
  rw [eq U V (demand_local lab L M p q _ hM (gate_ok lab G w) hu ha),
      eq S T (demand_local lab L M p q _ hM (gate_ok lab F w) hs ha)]
  exact hs U V

theorem demand_oracle (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M) :
    ∃ queries : Fin (d+1) → Fin d → ℕ, ∀ (F G : Hidden d) (w : Fin d → ℝ),
      (∀ s, F (queries s) = G (queries s)) →
        ∀ S T, Demand lab L M p q (gate lab F w) S T ↔ Demand lab L M p q (gate lab G w) S T := by
  obtain ⟨A,ha⟩ := center_exists lab L M p
  refine ⟨centerCode (cnt lab A),?_⟩
  intro F G w agree S T
  exact ⟨transfer_demand lab L M p q hM ha F G w agree,
    transfer_demand lab L M p q hM ha G F w fun s => (agree s).symm⟩


/-- The quoted prices have the additive perturbation subtracted.
    Used only when actual quotes are in [1,2] and noise is in [0,1/4]. -/
theorem active_behavior (cap : Capacity lab L)
    (hM : 3 * (Fintype.card I:ℝ) + 1 ≤ M)
    (F : Hidden d) (w : Fin d → ℝ)
    (hp : ∀ j, p j ≤ 2) (hq : ∀ j, 0 < q j ∧ q j < 3)
    {S T A B : Finset I} (sa : S ⊆ A) (tb : T ⊆ B)
    (best : ∀ U ⊆ A, ∀ V ⊆ B, surplus lab L M p q (gate lab F w) U V ≤
      surplus lab L M p q (gate lab F w) S T) :
    S = A ∧ ∀ j, j ∈ T ↔ j ∈ B ∧ gate lab F w A j = 3 := by
  have e : S = A := by
    apply Subset.antisymm sa
    intro j hj
    by_contra h
    have a := best (insert j S) (insert_subset hj sa) T tb
    unfold surplus at a
    rw [sum_insert h] at a
    have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
    have b := always_read lab L M _ cap hM hn (gate_ok lab F w) h T
    linarith [hp j]
  subst S
  refine ⟨rfl,?_⟩
  intro j
  constructor
  · intro h
    refine ⟨tb h,?_⟩
    have a := best A (Subset.refl _) (T.erase j) ((erase_subset j T).trans tb)
    unfold surplus reader at a
    have b := sum_erase_add T (gate lab F w A) h
    have c := sum_erase_add T q h
    have pos : 0 < gate lab F w A j := by linarith [(hq j).1]
    unfold gate at pos ⊢
    split_ifs at pos ⊢ <;> first | rfl | linarith
  · rintro ⟨hj,g⟩
    by_contra h
    have a := best A (Subset.refl _) (insert j T) (insert_subset hj tb)
    unfold surplus reader at a
    rw [sum_insert h, sum_insert h, g] at a
    linarith [(hq j).2]

#print axioms active_xos
#print axioms demand_local
#print axioms demand_oracle
#print axioms active_behavior
end
end Median
