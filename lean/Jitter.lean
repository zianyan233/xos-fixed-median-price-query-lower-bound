import Uniform

/-! Removing utility ties by genuinely independent continuous additive noise. -/
namespace Median.Continuous
open MeasureTheory Set Function Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def UniqueDemand (v : Finset I → ℝ) : Prop :=
  ∀ A : Finset I, ∃! S : Finset I, S ⊆ A ∧ ∀ T ⊆ A, v T ≤ v S

omit [Fintype I] in
theorem unique_of_distinct (v : Finset I → ℝ)
    (h : ∀ S T, S ≠ T → v S ≠ v T) : UniqueDemand v := by
  intro A
  obtain ⟨S,hs,hu⟩ := exists_max_image A.powerset v (powerset_nonempty _)
  refine ⟨S, ⟨mem_powerset.mp hs,fun T ht => hu _ (mem_powerset.mpr ht)⟩,?_⟩
  intro T ht
  by_contra hn
  exact h T S hn (le_antisymm (hu T (mem_powerset.mpr ht.1)) (ht.2 S (mem_powerset.mp hs)))

/-- Split off one coordinate. A measurable event containing at most one
point on every such line has zero product measure, by Tonelli. -/
theorem thin_zero (i : I) {s : Set (I → ℝ)} (hs : MeasurableSet s)
    (thin : ∀ x ∈ s, ∀ y ∈ s, (∀ j, j ≠ i → x j = y j) → x = y) :
    (Measure.pi (fun _ : I => uniform)) s = 0 := by
  let P := fun j : I => j ≠ i
  let : DecidablePred P := fun j => inferInstanceAs (Decidable (j ≠ i))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) P
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : I => uniform) P
  have hq := MeasurePreserving.symm e hp
  rw [← hq.map_eq,Measure.map_apply hq.measurable hs]
  apply Measure.measure_prod_null_of_ae_null (hq.measurable hs)
  refine ae_of_all _ fun a => ?_
  have : NullSingletonClass (Measure.pi (fun _ : {j : I // ¬P j} => uniform)) :=
    Measure.pi_nullSingletonClass ⟨i,fun h => h rfl⟩
  apply Set.Subsingleton.measure_zero
  intro b₁ h₁ b₂ h₂
  have hxy : e.symm (a,b₁) = e.symm (a,b₂) := by
    apply thin _ h₁ _ h₂
    intro j hj
    have t₁ := congrArg (fun z => z.1 ⟨j,hj⟩) (e.apply_symm_apply (a,b₁))
    have t₂ := congrArg (fun z => z.1 ⟨j,hj⟩) (e.apply_symm_apply (a,b₂))
    exact t₁.trans t₂.symm
  exact congrArg Prod.snd (e.symm.injective hxy)

def jittered (v : Finset I → ℝ) (p w : I → ℝ) (S : Finset I) :=
  v S + ∑ j ∈ S, (w j / 4 - p j)

omit [Fintype I] [DecidableEq I] in
theorem meas_jitter (v : Finset I → ℝ) (p : I → ℝ) (S : Finset I) :
    Measurable (fun w => jittered v p w S) :=
  measurable_const.add (S.measurable_fun_sum (fun i _ =>
    ((measurable_pi_apply i).div_const 4).sub measurable_const))

theorem one_jitter (v : Finset I → ℝ) (p : I → ℝ) {S T : Finset I}
    (i : I) (hi : i ∈ S) (ho : i ∉ T) :
    ∀ᵐ w ∂Measure.pi (fun _ : I => uniform), jittered v p w S ≠ jittered v p w T := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine thin_zero i (measurableSet_eq_fun (meas_jitter v p S) (meas_jitter v p T)) ?_
  intro x hx y hy h
  change jittered v p x S = jittered v p x T at hx
  change jittered v p y S = jittered v p y T at hy
  have comparison (U : Finset I) (hU : i ∉ U) :
      (∑ j ∈ U, (x j / 4 - p j)) = ∑ j ∈ U, (y j / 4 - p j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [h j (by rintro rfl; contradiction)]
  have eT := comparison T ho
  have eS := comparison (S.erase i) (notMem_erase _ _)
  have e₁ := sum_erase_add S (fun j => x j/4 - p j) hi
  have e₂ := sum_erase_add S (fun j => y j/4 - p j) hi
  unfold jittered at hx hy
  funext j
  by_cases hji : j = i
  · subst j; linarith
  exact h j hji

theorem jitter_distinct (v : Finset I → ℝ) (p : I → ℝ) :
    ∀ᵐ w ∂Measure.pi (fun _ : I => uniform),
    ∀ S T, S ≠ T → jittered v p w S ≠ jittered v p w T := by
  apply ae_all_iff.mpr
  intro S
  apply ae_all_iff.mpr
  intro T
  by_cases eq : S = T
  · exact ae_of_all _ (fun _ h => (h eq).elim)
  by_cases hs : S ⊆ T
  · have nt : ¬T ⊆ S := fun ht => eq (Subset.antisymm hs ht)
    obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp nt
    filter_upwards [one_jitter v p i hi ho] with w hw
    exact fun _ => Ne.symm hw
  obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp hs
  filter_upwards [one_jitter v p i hi ho] with w hw
  exact fun _ => hw

theorem jitter_unique (v : Finset I → ℝ) (p : I → ℝ) :
    ∀ᵐ w ∂Measure.pi (fun _ : I => uniform), UniqueDemand (jittered v p w) := by
  filter_upwards [jitter_distinct v p] with w hw
  exact unique_of_distinct _ hw

/-- In particular, all possible binary gate tables simultaneously have
unique demand at the specified quotes. No measurability of table selection
is needed for this almost-sure assertion. -/
theorem jitter_tables {T : Type*} [Fintype T] (v : T → Finset I → ℝ) (p : I → ℝ) :
    ∀ᵐ w ∂Measure.pi (fun _ : I => uniform), ∀ t, UniqueDemand (jittered (v t) p w) :=
  ae_all_iff.mpr fun t => jitter_unique (v t) p

#print axioms thin_zero
#print axioms jitter_distinct
#print axioms jitter_unique
#print axioms jitter_tables
end
end Median.Continuous

