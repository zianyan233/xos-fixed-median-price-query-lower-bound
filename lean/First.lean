import Rotation
import Jitter

/-! Generic additive demand and counts in each labeled group. -/
namespace Median.Continuous
open MeasureTheory Set Function Finset
noncomputable section
variable {d : ℕ}

abbrev Item (d : ℕ) := Fin d × Label d

def firstQuote (a : Sample d) (i : Fin d) (j : Label d) :=
  1 + ((((Equiv.addRight (a i).1).symm j).val:ℝ) + (a i).2) / copies d

theorem firstQuote_le (p : Table d) (a : Sample d) (i : Fin d) (j : Label d) :
    firstQuote a i j ≤ p i j ↔ (a i).2 ≤ limitAt p i j ((Equiv.addRight (a i).1).symm j) := by
  unfold firstQuote limitAt
  rw [← le_sub_iff_add_le',div_le_iff₀ (copies_posR d)]
  constructor <;> intro h <;> linarith

theorem first_bounds (d : ℕ) :
    ∀ᵐ a ∂raw d, ∀ i j, 1 < firstQuote a i j ∧ firstQuote a i j ≤ 2 := by
  filter_upwards [offset_support d] with a ha
  intro i j
  let r := (Equiv.addRight (a i).1).symm j
  have h : (r.val:ℝ) + 1 ≤ copies d := by exact_mod_cast r.isLt
  have lo := div_pos (show 0 < (r.val:ℝ) + (a i).2 by
    linarith [(ha i).1,Nat.cast_nonneg (α := ℝ) r.val]) (copies_posR d)
  have hi : ((r.val:ℝ) + (a i).2) / copies d ≤ 1 := by
    rw [div_le_iff₀ (copies_posR d)]
    linarith [(ha i).2]
  change 1 < 1 + ((r.val:ℝ) + (a i).2)/copies d ∧ _
  unfold firstQuote
  dsimp [r] at *
  constructor <;> linarith

theorem first_notie (p : Table d) :
    ∀ᵐ a ∂raw d, ∀ i j, firstQuote a i j ≠ p i j := by
  have h : ∀ᵐ a ∂raw d, ∀ i j r, (a i).2 ≠ limitAt p i j r := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro r
    have hn : ∀ᵐ u ∂uniform, u ≠ limitAt p i j r := by
      rw [ae_iff]; simp
    have h' : ∀ᵐ b ∂(rotation d).prod uniform, b.2 ≠ limitAt p i j r :=
      Measure.quasiMeasurePreserving_snd.ae hn
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => (rotation d).prod uniform) (i := i) h'
  filter_upwards [h] with a ha
  intro i j eq
  apply ha i j ((Equiv.addRight (a i).1).symm j)
  unfold firstQuote at eq
  unfold limitAt
  have t := (div_eq_iff (copies_posR d).ne').mp (eq_sub_of_add_eq' eq)
  linarith

theorem additive_unique {I : Type*} [DecidableEq I] (g : I → ℝ) (h : ∀ i, g i ≠ 0) :
    UniqueDemand (fun S => ∑ j ∈ S, g j) := by
  intro A
  let f := fun S : Finset I => ∑ j ∈ S, g j
  obtain ⟨S,hs,hu⟩ := exists_max_image A.powerset f (powerset_nonempty _)
  have sub := mem_powerset.mp hs
  have mx : ∀ T ⊆ A, f T ≤ f S := fun T ht => hu _ (mem_powerset.mpr ht)
  refine ⟨S, ⟨sub,mx⟩,?_⟩
  suffices ∀ U V : Finset I, U ⊆ A → V ⊆ A →
      (∀ T ⊆ A, f T ≤ f U) → (∀ T ⊆ A, f T ≤ f V) → U ⊆ V by
    intro T ht
    exact Subset.antisymm (this T S ht.1 sub ht.2 mx) (this S T sub ht.1 mx ht.2)
  intro U V su sv mu mv j hj
  by_contra hn
  have l := mu _ ((erase_subset j U).trans su)
  have u := mv _ (insert_subset (su hj) sv)
  unfold f at l u
  rw [sum_insert hn] at u
  exact h j (by linarith [sum_erase_add U g hj])

def oneGain (p : Table d) (a : Sample d) (j : Item d) : ℝ :=
  firstQuote a j.1 j.2 - p j.1 j.2

theorem first_generic (p t : Table d) :
    ∀ᵐ ab ∂(raw d).prod (raw d),
      UniqueDemand (fun S => ∑ j ∈ S, Sum.elim (oneGain p ab.1) (oneGain t ab.2) j) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (first_notie p),
    Measure.quasiMeasurePreserving_snd.ae (first_notie t)] with ab ha hb
  apply additive_unique
  rintro (j|j)
  · exact sub_ne_zero.mpr (ha _ _)
  · exact sub_ne_zero.mpr (hb _ _)

def available (p : Table d) (a : Sample d) : Finset (Item d) :=
  Finset.univ.filter fun j => firstQuote a j.1 j.2 ≤ p j.1 j.2

theorem mem_available (p : Table d) (a : Sample d) (i : Fin d) (j : Label d) :
    (i,j) ∈ available p a ↔ firstQuote a i j ≤ p i j := by simp [available]

theorem alive_iff (p q : Table d) :
    ∀ᵐ a ∂raw d, ∀ i j,
      (realized p q).alive (compress p a) i j = 1 ↔ (i,j) ∈ available p a := by
  filter_upwards [compress_bits p q] with a ha
  intro i j
  rw [ha i j,mem_available,firstQuote_le]
  split_ifs <;> simp_all only [zero_ne_one,iff_self]

theorem group_card {Ω : Type*} [Fintype Ω] (X : Block d Ω) (o : Ω)
    (A : Finset (Item d)) (h : ∀ i j, X.alive o i j = 1 ↔ (i,j) ∈ A) :
    cnt Prod.fst A = X.count o := by
  funext i
  unfold cnt Block.count
  let e := X.order o i
  refine Finset.card_bij (fun j _ => (e.symm j.2).val) ?_ ?_ ?_
  · rintro ⟨k,j⟩ hj
    obtain ⟨m,hki⟩ := mem_filter.mp hj
    change k = i at hki
    subst k
    have b := (h i j).mpr m
    unfold Block.alive at b
    split at b
    · assumption
    · exact (zero_ne_one b).elim
  · rintro ⟨k,j⟩ hj ⟨l,u⟩ hu eq
    have hk : k = i := (mem_filter.mp hj).2
    have hl : l = i := (mem_filter.mp hu).2
    exact Prod.ext (hk.trans hl.symm) (e.symm.injective (Fin.ext eq))
  · intro r hr
    let n : Label d := ⟨r,mem_range.mp (mem_filter.mp hr).1⟩
    refine ⟨(i,e n),mem_filter.mpr ⟨(h i (e n)).mp ?_,rfl⟩,?_⟩
    · unfold Block.alive
      rw [show X.order o i = e from rfl, Equiv.symm_apply_apply, if_pos hr]
    · change (e.symm (e n)).val = r
      rw [Equiv.symm_apply_apply]

theorem capacity (d : ℕ) : Capacity (Prod.fst : Item d → Fin d) (copies d) := by
  intro i
  unfold cnt
  calc
    _ ≤ (Finset.univ : Finset (Label d)).card := by
      refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
      rintro ⟨k,j⟩ hj ⟨l,u⟩ hu eq
      have hk : k = i := (mem_filter.mp hj).2
      have hl : l = i := (mem_filter.mp hu).2
      exact Prod.ext (hk.trans hl.symm) eq
    _ = _ := by simp [Label]

theorem counts_empty (A : Finset (Item d)) :
    (∀ i, cnt Prod.fst A i = 0) ↔ A = ∅ := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr ne
    have hz := h j.1
    unfold cnt at hz
    have hp : 0 < (A.filter (fun k => k.1 = j.1)).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    exact hp.ne' hz
  · rintro rfl i; simp [cnt]

#print axioms first_notie
#print axioms first_generic
#print axioms alive_iff
#print axioms group_card
#print axioms capacity
end
end Median.Continuous

