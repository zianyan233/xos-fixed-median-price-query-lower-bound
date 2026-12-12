import Measured
import Handles
import ProbabilityBridge

/-! The abstract handles specialize to both buyers of the actual sales
experiment. In particular the utility tested by the demand oracle is the
same objective as the one optimized in the definition of the sales rate. -/
namespace Median.Adaptive
noncomputable section
open Finset MeasureTheory Median.Continuous
variable {d : ℕ}

theorem num_items (d : ℕ) : Fintype.card (AllItems d) = itemCount d := by
  simp [AllItems,Item,Label,itemCount,two_mul]

def fromTable (p : Table d) (j : Item d) := p j.1 j.2

def firstSample (a b : Sample d) : Handle (Item d) d :=
  .additive (fromTable (firstQuote a)) (fromTable (firstQuote b))

def secondSample (r : Fin 3) (w : Vec d) (u : Jitter d) : Handle (Item d) d :=
  let x := fun j => u (.inl j) / 4
  let y := fun j => u (.inr j) / 4
  if r = 0 then .additive x y else if r = 1 then .readX w x y else .readY w x y

inductive Side where | buyerOne | buyerTwo

def sample (z : Run d) : Side → Handle (Item d) d
  | .buyerOne => firstSample z.1.1 z.1.2.1
  | .buyerTwo => secondSample z.1.2.2.1 z.1.2.2.2 z.2

def utility (F : Map d) (h : Handle (Item d) d) (p t : Table d)
    (S T : Finset (Item d)) :=
  worth Prod.fst (amount d) F h S T - (∑ j ∈ S, fromTable p j) - ∑ j ∈ T, fromTable t j

theorem first_utility (F : Map d) (p t : Table d) (a b : Sample d) (S T : Finset (Item d)) :
    utility F (firstSample a b) p t S T =
      (∑ j ∈ S, oneGain p a j) + ∑ j ∈ T, oneGain t b j := by
  simp only [utility,firstSample,worth,addValue,fromTable,oneGain,sum_sub_distrib]
  ring

theorem first_optimal (p : Table d) (a : Sample d) (S : Finset (Item d)) :
    (∑ j ∈ S, oneGain p a j) ≤ ∑ j ∈ (available p a)ᶜ, oneGain p a j := by
  let U := (available p a)ᶜ
  have bad : (∑ j ∈ S \ U, oneGain p a j) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    have h : j ∈ available p a := by simpa [U] using (mem_sdiff.mp hj).2
    exact sub_nonpos.mpr ((mem_available p a j.1 j.2).mp h)
  rw [← sum_inter_add_sum_sdiff S U]
  refine (add_le_of_nonpos_right bad).trans (sum_le_sum_of_subset_of_nonneg
    inter_subset_right ?_)
  intro j hj _
  have h := (mem_compl.mp hj)
  exact sub_nonneg.mpr (le_of_not_ge (mt (mem_available p a j.1 j.2).mpr h))

theorem purchased_optimal (F : Map d) (p t : Table d) (a b : Sample d) :
    Best (worth Prod.fst (amount d) F (firstSample a b)) (fromTable p) (fromTable t)
      (available p a)ᶜ (available t b)ᶜ := by
  intro S T
  change utility F (firstSample a b) p t S T ≤ utility F (firstSample a b) p t _ _
  rw [first_utility,first_utility]
  exact add_le_add (first_optimal _ _ _) (first_optimal _ _ _)

theorem second_utility (F : Map d) (p t : Table d) (r : Fin 3) (w : Vec d) (u : Jitter d)
    (S T : Finset (Item d)) :
    utility F (secondSample r w u) p t S T = score p t F id r w u S T := by
  unfold utility secondSample score
  dsimp only
  split_ifs <;> simp only [worth,addValue,noisy,fromTable,surplus,adjusted,sum_sub_distrib] <;> ring

theorem second_is_optimal (F : Map d) (p t : Table d) (r : Fin 3) (w : Vec d) (u : Jitter d)
    (S T : Finset (Item d)) :
    Best (worth Prod.fst (amount d) F (secondSample r w u)) (fromTable p) (fromTable t) S T ↔
      Opt (score p t F id r w u) univ univ S T := by
  change (∀ U V, utility F (secondSample r w u) p t U V ≤
    utility F (secondSample r w u) p t S T) ↔ _
  simp only [second_utility,Opt,subset_univ,true_and,forall_const]

theorem sample_ok (d : ℕ) : ∀ᵐ z ∂draws d, ∀ b, Allowed (sample z b) := by
  have y : ∀ᵐ z ∂draws d, ∀ i j, 1 < firstQuote z.1.2.1 i j ∧ firstQuote z.1.2.1 i j ≤ 2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (first_bounds d)))
  filter_upwards [first_draws d,y,both_support d] with z hx hy hn
  intro b
  cases b with
  | buyerOne =>
    exact ⟨fun j => zero_le_one.trans (hx j.1 j.2).1.le,
      fun j => zero_le_one.trans (hy j.1 j.2).1.le⟩
  | buyerTwo =>
    have pos : ∀ j, 0 ≤ z.2 j / 4 := fun j =>
      div_nonneg (hn.2 j).1.le (by norm_num)
    simp only [sample,secondSample]
    split_ifs <;> exact ⟨fun j => pos (.inl j),fun j => pos (.inr j)⟩

def Promise (F : Map d) (z : Run d) : Prop :=
  ∀ b : Side, let h := sample z b
    let v := worth Prod.fst (amount d) F h
    (v ∅ ∅ = 0 ∧ XOS v ∧ ∀ S T A B, S ⊆ A → T ⊆ B → v S T ≤ v A B) ∧
    ∀ a, Honest v a (answer Prod.fst (amount d) F (prepare Prod.fst (amount d) h a))

theorem sample_promised (d : ℕ) : ∀ᵐ z ∂draws d, ∀ F, Promise F z := by
  filter_upwards [sample_ok d] with z hz
  intro F b
  exact ⟨valuation_promise _ _ (capacity d) le_rfl F _ (hz b),
    truthful _ _ (capacity d) le_rfl F _ (hz b)⟩

#print axioms num_items
#print axioms first_utility
#print axioms first_optimal
#print axioms purchased_optimal
#print axioms second_utility
#print axioms second_is_optimal
#print axioms sample_ok
#print axioms sample_promised
end
end Median.Adaptive
