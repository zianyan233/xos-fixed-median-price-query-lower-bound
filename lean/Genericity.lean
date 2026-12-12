import ProbabilityBridge

/-! Joint measurability and genericity for the two actual utility maximizations.
No regularity of the table function is needed: each fixed bundle asks
about only one fixed grid point. -/
namespace Median.Continuous
open MeasureTheory Finset
noncomputable section
variable {d : ℕ}

def trial (p t : Table d) (A B : Vec d → Vec d) (z : Run d) :=
  score p t A B z.1.2.2.1 z.1.2.2.2 z.2

theorem measurable_trial (p t : Table d) (A B : Vec d → Vec d)
    (S T : Finset (Item d)) : Measurable (fun z => trial p t A B z S T) := by
  have hm : Measurable (fun z : Run d => z.1.2.2.1) :=
    measurable_fst.snd.snd.fst
  have hw : Measurable (fun z : Run d => z.1.2.2.2) :=
    measurable_fst.snd.snd.snd
  have net (u : Table d) (k : Item d → AllItems d) (U : Finset (Item d)) :
      Measurable (fun z : Run d => ∑ j ∈ U, adjusted u z.2 k j) :=
    U.measurable_fun_sum (fun j _ =>
      measurable_const.sub (((measurable_pi_apply (k j)).comp measurable_snd).div_const 4))
  have active (F : Vec d → Vec d) (U V : Finset (Item d)) :
      Measurable (fun z : Run d => reader Prod.fst (copies d) (amount d)
        (gate Prod.fst (encode F) z.1.2.2.2) U V) := by
    apply Measurable.add measurable_const
    apply V.measurable_fun_sum
    intro j _
    unfold gate
    by_cases e : U = ∅
    · simp only [if_pos e]; exact measurable_const
    simp only [if_neg e]
    exact Measurable.ite (measurableSet_le ((measurable_pi_apply j.1).comp hw)
      measurable_const) measurable_const measurable_const
  have ex := net p Sum.inl S
  have ey := net t Sum.inr T
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) (ex.neg.sub ey)
    (Measurable.ite (measurableSet_eq_fun hm measurable_const)
      (((active A S T).sub ex).sub ey) (((active B T S).sub ey).sub ex))

private theorem m_all {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : α → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem m_ex {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : α → ι → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∃ i, P x i} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem ms_sub (p : Table d) {f : Run d → Sample d} (hf : Measurable f)
    (S : Finset (Item d)) : MeasurableSet {z | S ⊆ available p (f z)} := by
  change MeasurableSet {z | ∀ j : Item d, j ∈ S → j ∈ available p (f z)}
  apply m_all
  rintro ⟨i,j⟩
  apply MeasurableSet.imp (MeasurableSet.const _)
  simp only [mem_available]
  let h : Label d → ℝ := fun b => (((Equiv.addRight b).symm j).val : ℝ)
  have e := (measurable_pi_apply i).comp hf
  exact measurableSet_le (measurable_const.add
    ((((measurable_of_countable h).comp e.fst).add e.snd).div_const _)) measurable_const

theorem opt_measurable (p t : Table d) (A B : Vec d → Vec d) (S T : Finset (Item d)) :
    MeasurableSet {z | Opt (trial p t A B z)
      (available p z.1.1) (available t z.1.2.1) S T} := by
  have hx := ms_sub p (f := fun z : Run d => z.1.1) measurable_fst.fst
  have hy := ms_sub t (f := fun z : Run d => z.1.2.1) measurable_fst.snd.fst
  unfold Opt
  refine (hx S).inter ((hy T).inter ?_)
  apply m_all
  intro U
  apply MeasurableSet.imp (hx U)
  apply m_all
  intro V
  exact (hy V).imp (measurableSet_le (measurable_trial p t A B U V)
    (measurable_trial p t A B S T))

theorem failure_measurable (p t : Table d) (A B : Vec d → Vec d) (i : Fin d) (j : Label d) :
    MeasurableSet (failure p t A B i j) := by
  have hj := ms_sub p (f := fun z : Run d => z.1.1) measurable_fst.fst {(i,j)}
  simp only [singleton_subset_iff] at hj
  unfold failure Unsold
  refine hj.inter ?_
  apply m_ex
  intro S
  apply m_ex
  intro T
  exact (opt_measurable p t A B S T).inter (MeasurableSet.const _)

def baseUtility (p t : Table d) (A B : Vec d → Vec d) (r : Fin 3) (w : Vec d)
    (U : Finset (AllItems d)) := score p t A B r w 0 U.toLeft U.toRight

theorem trial_jitter (p t : Table d) (A B : Vec d → Vec d)
    (r : Fin 3) (w : Vec d) (n : Jitter d) (S T : Finset (Item d)) :
    score p t A B r w n S T =
      jittered (baseUtility p t A B r w) 0 n (S.disjSum T) := by
  simp only [jittered, baseUtility, sum_disjSum, toLeft_disjSum, toRight_disjSum,
    score, surplus, adjusted, Pi.zero_apply, zero_div, sub_zero, sum_sub_distrib]
  split_ifs <;> ring

theorem second_distinct (p t : Table d) (A B : Vec d → Vec d) :
    ∀ᵐ z ∂draws d, ∀ S T U V, trial p t A B z S T = trial p t A B z U V → S = U ∧ T = V := by
  apply ae_all_iff.mpr; intro S
  apply ae_all_iff.mpr; intro T
  apply ae_all_iff.mpr; intro U
  apply ae_all_iff.mpr; intro V
  have hm := (measurableSet_eq_fun (measurable_trial p t A B S T)
    (measurable_trial p t A B U V)).imp (MeasurableSet.const (S = U ∧ T = V))
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  refine ae_of_all _ fun g => ?_
  filter_upwards [jitter_distinct (baseUtility p t A B g.2.2.1 g.2.2.2) 0] with n hn
  intro eq
  apply disjSum_inj.mp
  by_contra h
  apply hn _ _ h
  rw [← trial_jitter, ← trial_jitter]
  exact eq

theorem second_generic (p t : Table d) (A B : Vec d → Vec d) :
    ∀ᵐ z ∂draws d, ∀ X Y, ∃! b : Finset (Item d) × Finset (Item d),
      Opt (trial p t A B z) X Y b.1 b.2 := by
  filter_upwards [second_distinct p t A B] with z hz
  intro X Y
  obtain ⟨S,T,h⟩ := opt_exists (trial p t A B z) X Y
  refine ⟨(S,T),h,?_⟩
  rintro ⟨U,V⟩ k
  have e := hz U V S T (le_antisymm (h.2.2 _ k.1 _ k.2.1) (k.2.2 _ h.1 _ h.2.1))
  exact Prod.ext e.1 e.2

#print axioms measurable_trial
#print axioms failure_measurable
#print axioms trial_jitter
#print axioms second_distinct
#print axioms second_generic
end
end Median.Continuous

