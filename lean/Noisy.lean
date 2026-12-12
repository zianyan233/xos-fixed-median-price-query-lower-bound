import Slices

/-! Expose the precise support certificate returned by the reader, and
translate arbitrary noisy quotes to the entire demand correspondence. -/
namespace Median.Adaptive
noncomputable section
open Finset
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable (lab : I → Fin d) (M : ℝ)

abbrev Reply (I : Type) := ℝ × (I → ℝ) × (I → ℝ)

def Supports (v : Finset I → Finset I → ℝ) (S T : Finset I) (a : Reply I) : Prop :=
  a.1 = v S T ∧ (∀ j, 0 ≤ a.2.1 j ∧ 0 ≤ a.2.2 j) ∧
  (∀ j ∉ S, a.2.1 j = 0) ∧ (∀ j ∉ T, a.2.2 j = 0) ∧
  v S T = (∑ j ∈ S, a.2.1 j) + ∑ j ∈ T, a.2.2 j ∧
  ∀ A B : Finset I, (∑ j ∈ A, a.2.1 j) + ∑ j ∈ B, a.2.2 j ≤ v A B

def noisy (F : Map d) (w : Vec d) (r t : I → ℝ) (S T : Finset I) :=
  reader lab (copies d) M (gate lab (encode F) w) S T +
    (∑ j ∈ S, r j) + ∑ j ∈ T, t j

theorem noisy_normalized (F : Map d) (w : Vec d) (r t : I → ℝ) :
    noisy lab M F w r t ∅ ∅ = 0 := by
  simp [noisy,reader,fee,bulk,cnt]

theorem noisy_support (cap : Capacity lab (copies d))
    (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    (F : Map d) (w : Vec d) (r t : I → ℝ) (hr : ∀ j, 0 ≤ r j) (ht : ∀ j, 0 ≤ t j)
    (S T : Finset I) :
    Supports (noisy lab M F w r t) S T
      (answer lab M F (.slice w S (payload lab M r t S T))) := by
  rw [payload_response]
  have hm : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have ok := gate_ok lab (encode F) w
  have he := gate_empty lab (encode F) w
  dsimp only [Supports,noisy]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro j
    constructor
    · split
      · exact add_nonneg (share_nonneg lab (copies d) M cap hm S j) (hr j)
      · exact le_rfl
    · split
      · exact add_nonneg (ok S j).1 (ht j)
      · exact le_rfl
  · intro j hj; exact if_neg hj
  · intro j hj; exact if_neg hj
  · rw [masked_sum,masked_sum,inter_self,inter_self,sum_add_distrib,sum_add_distrib,share_exact]
    unfold reader; ring
  · intro A B
    rw [masked_sum,masked_sum,sum_add_distrib,sum_add_distrib]
    have h := (dominated lab (copies d) M _ big ok he
      (show A ∩ S ⊆ S from inter_subset_right) (B ∩ T)).trans
        (reader_mono lab (copies d) M _ cap big ok inter_subset_left inter_subset_left)
    have a : (∑ j ∈ A ∩ S, r j) ≤ ∑ j ∈ A, r j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ => hr j
    have b : (∑ j ∈ B ∩ T, t j) ≤ ∑ j ∈ B, t j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ => ht j
    linarith

omit [Fintype I] [DecidableEq I] in
theorem supports_mono {v : Finset I → Finset I → ℝ} {S T U V : Finset I} {a : Reply I}
    (h : Supports v S T a) (su : S ⊆ U) (tv : T ⊆ V) : v S T ≤ v U V := by
  obtain ⟨_,pos,_,_,eq,bd⟩ := h
  rw [eq]
  apply le_trans _ (bd U V)
  exact add_le_add (sum_le_sum_of_subset_of_nonneg su fun j _ _ => (pos j).1)
    (sum_le_sum_of_subset_of_nonneg tv fun j _ _ => (pos j).2)

def Best (v : Finset I → Finset I → ℝ) (p q : I → ℝ) (S T : Finset I) : Prop :=
  ∀ U V, v U V - (∑ j ∈ U, p j) - (∑ j ∈ V, q j) ≤
    v S T - (∑ j ∈ S, p j) - (∑ j ∈ T, q j)

theorem adjusted_demand (F : Map d) (w : Vec d) (r t p q : I → ℝ) :
    Best (noisy lab M F w r t) p q =
    Demand lab (copies d) M (fun j => p j-r j) (fun j => q j-t j) (gate lab (encode F) w) := by
  funext S T; apply propext
  simp only [Best,noisy,Demand,surplus,sum_sub_distrib]
  constructor <;> intro h A B <;> linarith [h A B]

#print axioms noisy_normalized
#print axioms noisy_support
#print axioms supports_mono
#print axioms adjusted_demand
end
end Median.Adaptive
