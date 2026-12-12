import Growth
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic

/-! The concrete seed-space version. Only first-copy output prices must
be measurable. In particular the argument never models a randomized
price distribution as a single vector whose sales are averaged. -/
namespace Median.Adaptive
noncomputable section
variable {d n m w : ℕ} {Q A R U V Z : Type}

open MeasureTheory
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

/-- The metric on a finite product of real lines is the sup metric. -/
theorem close_metric {x y : Vec d} {r : ℝ} (hr : 0 ≤ r) :
    Close x y r ↔ dist x y ≤ r := by
  rw [dist_pi_le_iff hr]
  simp only [Close,Real.dist_eq]

def SupLip (F : Map d) : Prop :=
  ∀ x y, Cube x → Cube y → dist (F x) (F y) ≤ 79 * dist x y

theorem lipschitz_metric (F : Map d) : Lip79 F ↔ SupLip F := by
  constructor
  · intro h x y hx hy
    have a := (close_metric (x:=x) (y:=y) dist_nonneg).mpr le_rfl
    exact (close_metric (mul_nonneg (by norm_num) dist_nonneg)).mp
      (h x y hx hy _ dist_nonneg a)
  · intro h x y hx hy r hr a
    apply (close_metric (mul_nonneg (by norm_num) hr)).mpr
    exact (h x y hx hy).trans
      (mul_le_mul_of_nonneg_left ((close_metric hr).mp a) (by norm_num))

theorem continuous_cube {F : Map d} (lip : SupLip F) :
    Continuous (fun x : Point d => F x.1) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  refine ⟨ε/80,by positivity,?_⟩
  intro y h
  change dist y.1 x.1 < ε/80 at h
  apply lt_of_le_of_lt (lip y.1 x.1 y.2 x.2)
  linarith

theorem measurable_read (p : Ω → Prices d)
    (h : ∀ i, Measurable (fun ω => (p ω).1 i (first d))) :
    Measurable (fun ω => decode (p ω)) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω => dec ((p ω).1 i (first d)-1))
  have z : Measurable (fun ω => (p ω).1 i (first d)-1) :=
    (h i).sub measurable_const
  have c : Measurable (fun ω => clip ((p ω).1 i (first d)-1)) :=
    measurable_const.min (measurable_const.max z)
  exact measurable_const.sub (measurable_const.div (measurable_const.mul c))

def won (F : Map d) (v : Ω → Point d) : Set Ω :=
  {ω | dist (F (v ω).1) (v ω).1 ≤ 1/88}

theorem measurable_won {F : Map d} (lip : SupLip F) {v : Ω → Point d}
    (h : Measurable v) : MeasurableSet (won F v) := by
  have ct : Continuous (fun x : Point d => dist (F x.1) x.1) :=
    (continuous_cube lip).dist continuous_subtype_val
  exact measurableSet_le (ct.measurable.comp h) measurable_const

/-- The external assertion is written only in terms of cube queries and
the sup distance. The event and the output are measurable by hypothesis.
It does not quantify over any valuation, price or demand oracle. -/
def PointLower (μ : Measure Ω) (d B : ℕ) : Prop :=
  ∀ N, ∀ solver : Ω → Tree (Point d) (Vec d) (Point d) N,
    (∀ F, SelfMap F → SupLip F →
      let v := fun ω => Tree.run (pointOracle F) (solver ω)
      Measurable v ∧ MeasurableSet (won F v) ∧ 2/3 ≤ μ.real (won F v)) → B ≤ N

/-- Concrete probability formulation. The same μ describes all coins
in both runs, and is independent of the hidden map. -/
theorem measured_transfer (lab : I → Fin d) (M : ℝ) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    (hd : 0 < d) {B : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hard : PointLower μ d B)
    (prep : Ω → Q → Slot I A d) (alg : Ω → Tree Q A (Prices d) n)
    (event : Map d → Prices d → Prop)
    (bridge : ∀ F, SelfMap F → Lip79 F → ∀ p, event F p → GridSuccess F p)
    (success : ∀ F, SelfMap F → Lip79 F →
      let p := fun ω => Tree.run (response lab M prep ω F) (alg ω)
      (∀ i, Measurable (fun ω => (p ω).1 i (first d))) ∧
      MeasurableSet {ω | event F (p ω)} ∧ 2/3 ≤ μ.real {ω | event F (p ω)}) :
    B ≤ (d+1)*n := by
  obtain ⟨solver,exact_run⟩ := tape_compiler lab M big prep alg
  refine hard _ solver ?_
  intro F hf hL
  have hl := (lipschitz_metric F).mpr hL
  obtain ⟨hm,_,hs⟩ := success F hf hl
  let p := fun ω => Tree.run (response lab M prep ω F) (alg ω)
  let v := fun ω => Tree.run (pointOracle F) (solver ω)
  have eq : v = fun ω => decode (p ω) := funext fun ω => exact_run ω F
  have vm : Measurable v := eq.symm ▸ measurable_read p hm
  refine ⟨vm,measurable_won hL vm,hs.trans ?_⟩
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω good
  have h := decode_valid hd F hf hl (p ω) (bridge F hf hl (p ω) good)
  change dist (F (v ω).1) (v ω).1 ≤ 1/88
  rw [eq,dist_comm]
  exact (close_metric (by norm_num : (0:ℝ) ≤ 1/88)).mp h

theorem measured_lower (lab : I → Fin d) (M : ℝ) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    {c : ℕ} (hc : 0 < c) (size : 8*c*c ≤ d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hard : PointLower μ d (2^(d/c)))
    (prep : Ω → Q → Slot I A d) (alg : Ω → Tree Q A (Prices d) n)
    (event : Map d → Prices d → Prop)
    (bridge : ∀ F, SelfMap F → Lip79 F → ∀ p, event F p → GridSuccess F p)
    (success : ∀ F, SelfMap F → Lip79 F →
      let p := fun ω => Tree.run (response lab M prep ω F) (alg ω)
      (∀ i, Measurable (fun ω => (p ω).1 i (first d))) ∧
      MeasurableSet {ω | event F (p ω)} ∧ 2/3 ≤ μ.real {ω | event F (p ω)}) :
    2^(Nat.sqrt (itemCount d)/(6000*c)) ≤ n := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) size
  exact absorb_overhead hc size
    (measured_transfer lab M big hd μ hard prep alg event bridge success)

#print axioms close_metric
#print axioms lipschitz_metric
#print axioms continuous_cube
#print axioms measurable_read
#print axioms measurable_won
#print axioms measured_transfer
#print axioms measured_lower
end
end Median.Adaptive
