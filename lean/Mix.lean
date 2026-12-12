import Rotation

/-! Disjoint probability events over the three modes and the independent
gate sample, and exact disintegration on finite grid atoms. -/
namespace Median.Continuous
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
variable {d : ℕ}

def mode : Measure (Fin 3) := ∑ r : Fin 3, ENNReal.ofReal (modeMass r) • Measure.dirac r

theorem mode_atom (r : Fin 3) : mode.real {r} = modeMass r := by
  have p : 0 ≤ modeMass r := by unfold modeMass; split <;> norm_num
  rw [Measure.real,mode,Measure.finsetSum_apply]
  rw [Finset.sum_eq_single r]
  · rw [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_singleton r),smul_eq_mul,mul_one,ENNReal.toReal_ofReal p]
  · intro a _ ha
    rw [Measure.smul_apply,Measure.dirac_apply,Set.indicator_of_notMem (show a ∉ ({r} : Set (Fin 3)) from ha),smul_zero]
  · simp

instance mode_prob : IsProbabilityMeasure mode := by
  constructor
  rw [mode,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg, modes_normalized, ENNReal.ofReal_one]
  intros; unfold modeMass; split <;> norm_num

abbrev GateDraw (d : ℕ) := Fin 3 × Vec d
def gates (d : ℕ) : Measure (GateDraw d) := mode.prod (Measure.pi (fun _ : Fin d => uniform))
instance gates_prob (d : ℕ) : IsProbabilityMeasure (gates d) := by unfold gates; infer_instance

def stays (i : Fin d) (h : ℝ) : Set (GateDraw d) :=
  (({0} : Set (Fin 3)) ×ˢ Set.univ) ∪ (({2} : Set (Fin 3)) ×ˢ {w | h < w i})

theorem stays_meas (i : Fin d) (h : ℝ) : MeasurableSet (stays i h) :=
  ((measurableSet_singleton _).prod MeasurableSet.univ).union
    ((measurableSet_singleton _).prod (measurableSet_lt measurable_const (measurable_pi_apply i)))

theorem stays_mass (i : Fin d) {h : ℝ} (hu : UnitR h) :
    (gates d).real (stays i h) = 3/5 + (1-h)/5 := by
  let W := Measure.pi (fun _ : Fin d => uniform)
  have hW : IsProbabilityMeasure W := by unfold W; infer_instance
  have off : W.real {w | h < w i} = 1-h := by
    rw [show {w : Vec d | h < w i} = {w : Vec d | w i ≤ h}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (measurableSet_le (measurable_pi_apply i) measurable_const)]
    unfold W
    rw [uniforms_cdf,span01,max_eq_right hu.1,min_eq_right hu.2]
  have dis : Disjoint (({0} : Set (Fin 3)) ×ˢ (Set.univ : Set (Vec d)))
      (({2} : Set (Fin 3)) ×ˢ {w | h < w i}) := by
    rw [Set.disjoint_left]
    intro z hz hw
    exact (show (0:Fin 3) ≠ 2 by decide) ((show z.1 = 0 from hz.1).symm.trans hw.1)
  unfold stays gates
  rw [measureReal_union' dis ((measurableSet_singleton _).prod MeasurableSet.univ),
    measureReal_prod_prod, measureReal_prod_prod,mode_atom,mode_atom,probReal_univ, off]
  norm_num [modeMass, show (2:Fin 3) ≠ 0 by decide]
  ring

theorem source_mass {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν] (s : α → Set β) (hs : ∀ a, MeasurableSet (s a)) :
    MeasurableSet {z : α × β | z.2 ∈ s z.1} ∧
    (μ.prod ν).real {z : α × β | z.2 ∈ s z.1} =
      (totalLaw μ).avg (fun a => ν.real (s a)) := by
  let r := fun a => ({a} : Set α) ×ˢ s a
  have hm : ∀ a, MeasurableSet (r a) := fun a => (measurableSet_singleton _).prod (hs a)
  have eq : {z : α × β | z.2 ∈ s z.1} = ⋃ a, r a := by ext; simp [r]
  have pair : Pairwise (Disjoint on r) := by
    intro a b h
    exact Set.disjoint_left.mpr (fun z u v => h ((show z.1 = a from u.1).symm.trans v.1))
  rw [eq,measureReal_iUnion_fintype pair hm]
  refine ⟨MeasurableSet.iUnion hm, Finset.sum_congr rfl fun a _ => ?_⟩
  exact measureReal_prod_prod _ _

def compressedTail {p t : Table d} (X : Block d (Atoms p)) (Y : Block d (Atoms t))
    (F : Vec d → Vec d) (i : Fin d) (j : Label d) (x : Atoms p) (y : Atoms t) :
    Set (GateDraw d) :=
  if X.alive x i j = 1 then stays i (Y.reply F y i) else ∅

theorem compressedTail_mass {p t : Table d} (X : Block d (Atoms p)) (Y : Block d (Atoms t))
    {F : Vec d → Vec d} (hf : SelfMap F) (i : Fin d) (j : Label d)
    (x : Atoms p) (y : Atoms t) :
    (gates d).real (compressedTail X Y F i j x y) = mixed (X.alive x i j) (Y.reply F y i) := by
  have hu : UnitR (Y.reply F y i) := by
    unfold Block.reply
    split
    · exact ⟨by norm_num,le_rfl⟩
    · exact hf _ (Y.rounded_cube y) i
  unfold compressedTail
  rw [mixed_exact]
  by_cases h : X.alive x i j = 1
  · rw [if_pos h,h,one_mul,stays_mass i hu]
  have h0 : X.alive x i j = 0 := by
    unfold Block.alive at h ⊢
    split at h
    · exact (h rfl).elim
    · rename_i hn; exact if_neg hn
  rw [if_neg h,h0,zero_mul,measureReal_empty]

def compressedEvent (p q t u : Table d) (F : Vec d → Vec d)
    (i : Fin d) (j : Label d) : Set (Atoms p × Atoms t × GateDraw d) :=
  {z | z.2.2 ∈ compressedTail (realized p q) (realized t u) F i j z.1 z.2.1}

theorem compressed_mass (p q t u : Table d) {F : Vec d → Vec d}
    (hf : SelfMap F) (i : Fin d) (j : Label d) :
    MeasurableSet (compressedEvent p q t u F i j) ∧
    ((grid p).prod ((grid t).prod (gates d))).real (compressedEvent p q t u F i j) =
      (realized p q).law.avg (fun x => (realized t u).law.avg
        (fun y => mixed ((realized p q).alive x i j) ((realized t u).reply F y i))) := by
  let s := compressedTail (realized p q) (realized t u) F i j
  have tail (x : Atoms p) (y : Atoms t) : MeasurableSet (s x y) := by
    unfold s compressedTail
    split
    · exact stays_meas _ _
    exact MeasurableSet.empty
  have inner := fun x => source_mass (grid t) (gates d) (s x) (tail x)
  have outer := source_mass (grid p) ((grid t).prod (gates d))
    (fun x => {z | z.2 ∈ s x z.1}) (fun x => (inner x).1)
  refine ⟨outer.1, outer.2.trans ?_⟩
  apply congrArg (totalLaw (grid p)).avg
  funext x
  apply (inner x).2.trans
  apply congrArg (totalLaw (grid t)).avg
  funext y
  exact compressedTail_mass _ _ hf _ _ _ _

#print axioms mode_atom
#print axioms stays_mass
#print axioms source_mass
#print axioms compressed_mass
end
end Median.Continuous

