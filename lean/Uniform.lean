import Strata
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-! Explicit atomless uniforms and finite stratum compression. -/
namespace Median.Continuous
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ioc]

instance uniform_noatoms : NullSingletonClass uniform := by
  unfold uniform
  infer_instance

theorem uniform_support : ∀ᵐ u ∂uniform, u ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem uniform_cdf (t : ℝ) : uniform.real (Iic t) = span01 t := by
  unfold uniform span01
  rw [measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    Real.volume_real_Ioc,sub_zero]
  change max (min 1 t) 0 = _
  rcases le_total 1 t with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ t),min_eq_left h]
    norm_num
  rw [min_eq_right h,min_eq_right (max_le (by norm_num) h),max_comm]

theorem uniform_cdf_unit {t : ℝ} (ht : UnitR t) : uniform.real (Iic t) = t := by
  rw [uniform_cdf,span01,max_eq_right ht.1,min_eq_right ht.2]

theorem uniforms_cdf {ι : Type*} [Fintype ι] (i : ι) (t : ℝ) :
    (Measure.pi (fun _ : ι => uniform)).real {w | w i ≤ t} = span01 t := by
  change (Measure.pi (fun _ : ι => uniform)).real ((fun w : ι → ℝ => w i) ⁻¹' (Iic t)) = _
  exact ((measurePreserving_eval (fun _ : ι => uniform) i).measureReal_preimage
    (measurableSet_Iic (a := t)).nullMeasurableSet).trans (uniform_cdf t)

theorem uniforms_support {ι : Type*} [Fintype ι] :
    ∀ᵐ w ∂Measure.pi (fun _ : ι => uniform), ∀ i, w i ∈ Ioc (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : ι => uniform) (i := i) uniform_support

/-- A finite support containing the comparison thresholds (clipped to the
unit interval). The image of a uniform draw under `representative` has
exactly the same comparisons at every one of these thresholds. -/
structure Mesh where
  nodes : Finset ℝ
  one : (1:ℝ) ∈ nodes
  unit : ∀ u ∈ nodes, UnitR u

namespace Mesh
variable (C : Mesh)

def choices (u : ℝ) : Finset ℝ := C.nodes.filter (fun t => span01 u ≤ t)
theorem has_choice (u : ℝ) : (C.choices u).Nonempty :=
  ⟨1,Finset.mem_filter.mpr ⟨C.one,min_le_left _ _⟩⟩

def representative (u : ℝ) : ↥C.nodes :=
  ⟨(C.choices u).min' (C.has_choice u),
    (Finset.mem_filter.mp (Finset.min'_mem _ (C.has_choice u))).1⟩

theorem rep_ge (u : ℝ) : span01 u ≤ (C.representative u : ℝ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (C.has_choice u))).2

theorem rep_le (u : ℝ) {t : ℝ} (ht : t ∈ C.nodes) (h : span01 u ≤ t) :
    (C.representative u : ℝ) ≤ t :=
  Finset.min'_le (C.choices u) t (Finset.mem_filter.mpr ⟨ht,h⟩)

theorem rep_mono : Monotone C.representative := by
  intro a b hab
  exact C.rep_le a (C.representative b).property
    ((min_le_min le_rfl (max_le_max le_rfl hab)).trans (C.rep_ge b))

theorem rep_measurable : Measurable C.representative := by
  have h : Monotone (fun u => (C.representative u : ℝ)) := fun _ _ hu => C.rep_mono hu
  exact h.measurable.subtype_mk

theorem same_comparison {u t : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    (h : span01 t ∈ C.nodes) :
    (C.representative u : ℝ) ≤ t ↔ u ≤ t := by
  have eq : span01 u = u := by
    rw [span01,max_eq_right hu.1.le,min_eq_right hu.2]
  constructor
  · intro hle
    exact eq ▸ (C.rep_ge u).trans hle
  · intro hut
    have hs : span01 u ≤ span01 t := min_le_min le_rfl (max_le_max le_rfl hut)
    refine (C.rep_le _ h hs).trans ?_
    exact min_le_of_right_le (max_le (hu.1.le.trans hut) le_rfl)

def prob : Measure ↥C.nodes := uniform.map C.representative

instance prob_normalized : IsProbabilityMeasure C.prob :=
  Measure.isProbabilityMeasure_map C.rep_measurable.aemeasurable

theorem prob_cdf {t : ℝ} (h : span01 t ∈ C.nodes) :
    C.prob.real {u | u.val ≤ t} = span01 t := by
  unfold prob
  rw [map_measureReal_apply C.rep_measurable (Set.to_countable _).measurableSet,
    ← uniform_cdf]
  apply measureReal_congr
  filter_upwards [uniform_support] with u hu
  exact propext (C.same_comparison hu h)

end Mesh

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Recover a finite weighted law without changing any event probabilities. -/
def totalLaw (μ : Measure Ω) [IsProbabilityMeasure μ] : Law Ω where
  mass ω := μ.real {ω}
  pos _ := measureReal_nonneg
  total := by
    have pair : Pairwise (Disjoint on (fun ω : Ω => ({ω} : Set Ω))) := by
      intro i j hn
      exact disjoint_singleton.mpr hn
    rw [← measureReal_iUnion_fintype pair (fun i => measurableSet_singleton i)]
    have all : (⋃ ω : Ω, ({ω} : Set Ω)) = Set.univ := by ext x; simp
    rw [all,probReal_univ]

theorem indicator_avg (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) [DecidablePred (· ∈ s)] :
    (totalLaw μ).avg (fun ω => if ω ∈ s then 1 else 0) = μ.real s := by
  classical
  let f := fun ω : Ω => ({ω} : Set Ω) ∩ s
  have eq : s = ⋃ ω, f ω := by ext x; simp [f]
  have pair : Pairwise (Disjoint on f) := by
    intro i j hn
    exact Disjoint.mono inter_subset_left inter_subset_left (disjoint_singleton.mpr hn)
  conv_rhs => rw [eq, measureReal_iUnion_fintype pair (fun i => (Set.to_countable _).measurableSet)]
  unfold Law.avg
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hw : ω ∈ s
  · simp [f,hw,totalLaw]
  · simp [f,hw,totalLaw]

#print axioms uniform_cdf
#print axioms uniforms_cdf
#print axioms Mesh.same_comparison
#print axioms Mesh.prob_cdf
#print axioms indicator_avg
end
end Median.Continuous
