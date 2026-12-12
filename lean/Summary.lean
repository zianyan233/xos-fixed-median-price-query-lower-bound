import MarketAudit
import Orientation

/-! Top-level interface: a single price vector, both blocks evaluated in
one run, randomized algorithms with a hard cap on queries, and the precise
family of legal two-buyer inputs. -/
namespace Median.Adaptive
noncomputable section
open MeasureTheory Finset Median.Continuous
variable {d n : ℕ}

theorem actual_objective (F : Map d) (p t : Table d) (z : Run d) :
    utility F (sample z .buyerTwo) p t = trial p t F id z :=
  funext fun S => funext fun T => second_utility F p t _ _ _ S T

/-- For each fixed price vector, the actual buying process first selects
the complement of the available sets; it then has unique second demand.
This uses the very same valuations that answer queries. -/
def Sequential (F : Map d) : Prop :=
  ∀ p t : Table d, ∀ᵐ z ∂draws d,
    Opt (utility F (sample z .buyerOne) p t) univ univ
      (available p z.1.1)ᶜ (available t z.1.2.1)ᶜ ∧
    ∃! b : Finset (Item d) × Finset (Item d),
      Opt (utility F (sample z .buyerTwo) p t)
        (available p z.1.1) (available t z.1.2.1) b.1 b.2

theorem sequential (F : Map d) : Sequential F := by
  intro p t
  filter_upwards [both_generic F p t] with z h
  exact ⟨⟨subset_univ _,subset_univ _,fun S _ T _ =>
      purchased_optimal F p t z.1.1 z.1.2.1 S T⟩,
    h .buyerTwo _ _⟩

/-- The success test uses probabilities of measurable events on the
same space of real profile draws, for both blocks. -/
theorem sales_events (p t : Table d) (F : Map d) (i : Fin d) (j : Label d) :
    MeasurableSet (failure p t F id i j) ∧ MeasurableSet (failureY p t F id i j) := by
  refine ⟨failure_measurable _ _ _ _ _ _,?_⟩
  rw [orient_event]
  exact (flip_pres d).measurable (failure_measurable _ _ _ _ _ _)

def Legal (F : Map d) : Prop :=
  MarketPromise F ∧ Sequential F ∧
  (∀ p t z, utility F (sample z .buyerTwo) p t = trial p t F id z) ∧
  ∀ p t i j, MeasurableSet (failure p t F id i j) ∧ MeasurableSet (failureY p t F id i j)

theorem legal (F : Map d) : Legal F :=
  ⟨market_promised F,sequential F,actual_objective F,fun p t => sales_events p t F⟩

/-- The source solver may draw a different vector on each tape. The
median inequalities concern that one returned vector, never averages of
prices or sale probabilities across solver tapes. -/
def Solves {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Market d n) : Prop :=
  ∀ F : Map d, SelfMap F → SupLip F → Legal F →
    let p := fun z : Tape Ω d => output z.2 (A z.1) F
    (∀ i, Measurable (fun z => (p z).1 i (first d))) ∧
    MeasurableSet {z | SameRunMedian F (p z)} ∧
    2/3 ≤ (tapes μ d).real {z | SameRunMedian F (p z)}

theorem solves_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Market d n) :
    Solves μ A ↔ MedianAlgorithm μ A := by
  constructor
  · intro h F hf hl
    simpa only [same_run_median] using h F hf hl (legal F)
  · intro h F hf hl _
    simpa only [same_run_median] using h F hf hl

/-- End-to-end transfer, conditional only on the external randomized
point-query theorem stated in PaperAFP. -/
theorem fixed_vector_lower (paper : PaperAFP) :
    ∃ C d₀ : ℕ, 0 < C ∧ ∀ d ≥ d₀,
      Fintype.card (AllItems d) = 4000000 * d * (d+1) ∧
      (∀ F : Map d, Legal F) ∧
      ∀ n, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Market d n), Solves μ A →
        2^(Nat.sqrt (Fintype.card (AllItems d))/C) ≤ n := by
  obtain ⟨C,k,hC,h⟩ := iid_lower paper
  refine ⟨C,k,hC,?_⟩
  intro d hd
  refine ⟨?_,legal,?_⟩
  · rw [num_items,item_count]
  · intro n Ω _ μ _ A ha
    exact h d hd n Ω μ A ((solves_iff μ A).mp ha)

#print axioms actual_objective
#print axioms sequential
#print axioms sales_events
#print axioms legal
#print axioms solves_iff
#print axioms fixed_vector_lower
end
end Median.Adaptive
