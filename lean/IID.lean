import Actual
import Mathlib.Probability.ProductMeasure

/-! An infinite independent sequence of sample profiles together with
an independent private random tape. A source decision tree is chosen
using only its private coins, never the sample contents. -/
namespace Median.Adaptive
noncomputable section
open MeasureTheory Median.Continuous

abbrev Tape (Ω : Type) (d : ℕ) := Ω × (ℕ → Run d)

def profiles (d : ℕ) := Measure.infinitePi (fun _ : ℕ => draws d)

instance profiles_prob (d : ℕ) : IsProbabilityMeasure (profiles d) := by
  unfold profiles; infer_instance

theorem profiles_product (d : ℕ) (s : Finset ℕ) (t : ℕ → Set (Run d))
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    profiles d (Set.pi (s : Set ℕ) t) = ∏ i ∈ s, draws d (t i) :=
  Measure.infinitePi_pi _ ht

theorem profiles_promised (d : ℕ) :
    ∀ᵐ z ∂profiles d, ∀ i F, Promise F (z i) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => draws d) i).quasiMeasurePreserving.ae
    (sample_promised d)

variable {Ω : Type} [MeasurableSpace Ω]

def tapes (μ : Measure Ω) (d : ℕ) : Measure (Tape Ω d) :=
  μ.prod (profiles d)

instance tapes_prob (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) :
    IsProbabilityMeasure (tapes μ d) := by
  unfold tapes; infer_instance

theorem tape_promised (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) :
    ∀ᵐ z ∂tapes μ d, ∀ i F, Promise F (z.2 i) :=
  Measure.quasiMeasurePreserving_snd.ae (profiles_promised d)

def MedianAlgorithm {d n : ℕ} (μ : Measure Ω) (A : Ω → Market d n) : Prop :=
  Calibrated (tapes μ d) Prod.snd (fun z => A z.1)

/-- The concrete capped randomized query lower bound. Supply the published
point-query theorem as the sole external mathematical premise. -/
theorem iid_lower (paper : PaperAFP) :
    ∃ C d₀ : ℕ, 0 < C ∧ ∀ d ≥ d₀, ∀ n,
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Market d n),
        MedianAlgorithm μ A → 2^(Nat.sqrt (Fintype.card (AllItems d))/C) ≤ n := by
  obtain ⟨C,k,hC,h⟩ := xos_query_lower paper
  refine ⟨C,k,hC,?_⟩
  intro d hd n Ω _ μ _ A ha
  exact h d hd n (Tape Ω d) (tapes μ d) Prod.snd (fun z => A z.1) ha

#print axioms profiles_product
#print axioms profiles_promised
#print axioms tape_promised
#print axioms iid_lower
end
end Median.Adaptive
