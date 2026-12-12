import Samples

/-! One-vector approximate median pricing for the concrete two-buyer
experiment. Every user-visible query has one persistent address. The
entire tape, including latent random numbers for future calls, is
permitted to affect the source tree; the hidden map is not. -/
namespace Median.Adaptive
noncomputable section
open MeasureTheory Median.Continuous
variable {Ω : Type} {d n : ℕ}

abbrev Request (d : ℕ) := ℕ × Side × Action (Item d)
abbrev Market (d n : ℕ) := Tree (Request d) (Answer (Item d)) (Prices d) n

def book (z : ℕ → Run d) (q : Request d) : Slot (Item d) (Answer (Item d)) d :=
  prepare Prod.fst (amount d) (sample (z q.1) q.2.1) q.2.2

def output (z : ℕ → Run d) (A : Market d n) (F : Map d) : Prices d :=
  Tree.run (fun q => answer Prod.fst (amount d) F (book z q)) A

/-- A single compiled tree per tape, chosen independently of F. Its output
on every path equals the decoded prices, and successful paths have strictly
better residual than the point-query threshold. -/
theorem concrete_compiler (hd : 0 < d) (bank : Ω → ℕ → Run d) (A : Ω → Market d n) :
    ∃ solver : Ω → Tree (Point d) (Vec d) (Point d) ((d+1)*n),
      ∀ ω F, let x := Tree.run (pointOracle F) (solver ω)
        let p := output (bank ω) (A ω) F
        x = decode p ∧ (SelfMap F → SupLip F → ActualMedian F p →
          dist (F x.1) x.1 ≤ 3388*eps ∧ dist (F x.1) x.1 < 1/88) := by
  obtain ⟨solver,eq⟩ := tape_compiler Prod.fst (amount d) le_rfl (fun ω => book (bank ω)) A
  refine ⟨solver,?_⟩
  intro ω F
  let p := output (bank ω) (A ω) F
  have he : Tree.run (pointOracle F) (solver ω) = decode p := eq ω F
  refine ⟨he,?_⟩
  intro hf hl hm
  have valid : Close (decode p).1 (F (decode p).1) (3388*eps) :=
    (actual_decoder hd hf ((lipschitz_metric F).mpr hl) hm).2.1
  have hp : 0 ≤ 3388*eps := mul_nonneg (by norm_num) eps_pos.le
  have hh := (close_metric hp).mp valid
  rw [he,dist_comm]
  exact ⟨hh,lt_of_le_of_lt hh residual_strict⟩

variable [MeasurableSpace Ω]

/-- A success probability on each separate valid hidden map, not a
coordinatewise average of the sales rates at several different prices. -/
def Calibrated (μ : Measure Ω) (bank : Ω → ℕ → Run d) (A : Ω → Market d n) : Prop :=
  ∀ F : Map d, SelfMap F → SupLip F →
    let p := fun ω => output (bank ω) (A ω) F
    (∀ i, Measurable (fun ω => (p ω).1 i (first d))) ∧
    MeasurableSet {ω | ActualMedian F (p ω)} ∧ 2/3 ≤ μ.real {ω | ActualMedian F (p ω)}

theorem actual_transfer {B : ℕ} (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hard : PointLower μ d B) (bank : Ω → ℕ → Run d) (A : Ω → Market d n)
    (success : Calibrated μ bank A) : B ≤ (d+1)*n :=
  measured_transfer Prod.fst (amount d) le_rfl hd μ hard (fun ω => book (bank ω)) A
    ActualMedian (fun _ hf _ _ hm => median_grid hf hm)
    (fun F hf hl => success F hf ((lipschitz_metric F).mp hl))

/-- The sole external paper statement: Babichenko, arXiv:1306.6686,
§2.1 and §3.4, Corollary 1, specialized to success at least 2/3.
One pair (c,d₀) works uniformly for every solver and random tape.
The premise is not proved here. -/
def PaperAFP : Prop :=
  ∃ c d₀ : ℕ, 0 < c ∧ ∀ d ≥ d₀,
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      PointLower μ d (2^(d/c))

/-- This quantifies over all tape laws, including the conventional IID
case. Even access to the entire exogenous tape cannot help. -/
theorem xos_query_lower (paper : PaperAFP) :
    ∃ C d₀ : ℕ, 0 < C ∧ ∀ d ≥ d₀, ∀ n,
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (bank : Ω → ℕ → Run d) (A : Ω → Market d n),
        Calibrated μ bank A → 2^(Nat.sqrt (Fintype.card (AllItems d))/C) ≤ n := by
  obtain ⟨c,k,hc,h⟩ := paper
  refine ⟨6000*c,max k (8*c*c),by positivity,?_⟩
  intro d hd n Ω _ μ _ bank A success
  obtain ⟨hk,size⟩ := max_le_iff.mp hd
  have pos : 0 < d := lt_of_lt_of_le (by positivity) size
  rw [num_items]
  exact absorb_overhead hc size (actual_transfer pos μ (h d hk Ω μ) bank A success)

#print axioms concrete_compiler
#print axioms actual_transfer
#print axioms xos_query_lower
end
end Median.Adaptive
