import Genericity

/-! The second block is evaluated in the *same* experiment. A simultaneous
permutation of the two raw blocks, active modes, and noise coordinates
preserves the full product law and exchanges their labels. -/
namespace Median.Continuous
open MeasureTheory Finset
noncomputable section
variable {d : ℕ}

def flipMode : Fin 3 → Fin 3 := Equiv.swap 1 2
def flipNoise (n : Jitter d) : Jitter d := fun j => n (Sum.swap j)
def flipRun (z : Run d) : Run d :=
  ((z.1.2.1,z.1.1,flipMode z.1.2.2.1,z.1.2.2.2),flipNoise z.2)

theorem mode_pres : MeasurePreserving flipMode mode mode := by
  have h : Measurable flipMode := measurable_of_countable _
  refine ⟨h,Measure.ext_of_measureReal_singleton fun r => ?_⟩
  have invol : Function.Involutive flipMode := by
    intro i; simp [flipMode]
  have eq : flipMode ⁻¹' {r} = {flipMode r} := by
    ext i
    change flipMode i = r ↔ i = flipMode r
    exact ⟨fun e => (invol i).symm.trans (congrArg flipMode e),
      fun e => (congrArg flipMode e).trans (invol r)⟩
  rw [map_measureReal_apply h (measurableSet_singleton r),eq,mode_atom,mode_atom,modeMass,modeMass]
  have he : flipMode r = 0 ↔ r = 0 := by
    have a : flipMode 0 = 0 := by decide
    rw [← a, invol.injective.eq_iff,a]
  simp only [he]

theorem noise_pres (d : ℕ) : MeasurePreserving flipNoise (noise d) (noise d) :=
  measurePreserving_arrowCongr' (fun _ : AllItems d => uniform) (fun _ : AllItems d => uniform)
    (Equiv.sumComm (Item d) (Item d)) (MeasurableEquiv.refl ℝ)
      (fun _ => MeasurePreserving.id uniform)

theorem flip_pres (d : ℕ) : MeasurePreserving flipRun (draws d) (draws d) := by
  have assoc := measurePreserving_prodAssoc (raw d) (raw d) (gates d)
  have hgate : MeasurePreserving (Prod.map flipMode id) (gates d) (gates d) :=
    mode_pres.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin d => uniform)))
  have both := (Measure.measurePreserving_swap (μ := raw d) (ν := raw d)).prod hgate
  exact (assoc.comp (both.comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc assoc))).prod
    (noise_pres d)

theorem swap_score (p t : Table d) (A B : Vec d → Vec d) (r : Fin 3)
    (w : Vec d) (n : Jitter d) (S T : Finset (Item d)) :
    score t p B A (flipMode r) w (flipNoise n) T S = score p t A B r w n S T := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · simp only [score, show flipMode 0 = 0 by decide, if_true, adjusted, flipNoise,
      Sum.swap_inl, Sum.swap_inr]
    ring
  · rfl
  · rfl

theorem swap_opt (p t : Table d) (A B : Vec d → Vec d) (z : Run d)
    (X Y S T : Finset (Item d)) :
    Opt (trial t p B A (flipRun z)) Y X T S ↔ Opt (trial p t A B z) X Y S T := by
  constructor
  · intro h
    refine ⟨h.2.1,h.1,fun U hu V hv => ?_⟩
    have q := h.2.2 V hv U hu
    simp only [trial,flipRun,swap_score] at q
    exact q
  · intro h
    refine ⟨h.2.1,h.1,fun V hv U hu => ?_⟩
    simp only [trial,flipRun,swap_score]
    exact h.2.2 U hu V hv

def failureY (p t : Table d) (A B : Vec d → Vec d) (i : Fin d) (j : Label d) :
    Set (Run d) :=
  {z | (i,j) ∈ available t z.1.2.1 ∧ ∃ S T,
    Opt (trial p t A B z) (available p z.1.1) (available t z.1.2.1) S T ∧ (i,j) ∉ T}

def salesY (p t : Table d) (A B : Vec d → Vec d) : Table d :=
  fun i j => 1 - (draws d).real (failureY p t A B i j)

theorem orient_event (p t : Table d) (A B : Vec d → Vec d) (i : Fin d) (j : Label d) :
    failureY p t A B i j = flipRun ⁻¹' failure t p B A i j := by
  ext z
  constructor
  · rintro ⟨h,S,T,u,v⟩
    exact ⟨h,T,S,(swap_opt p t A B z _ _ S T).mpr u,v⟩
  · rintro ⟨h,T,S,u,v⟩
    exact ⟨h,S,T,(swap_opt p t A B z _ _ S T).mp u,v⟩

theorem same_run (p t : Table d) (A B : Vec d → Vec d) :
    salesY p t A B = sales t p B A := by
  funext i j
  unfold salesY sales
  rw [orient_event,(flip_pres d).measureReal_preimage
    (failure_measurable t p B A i j).nullMeasurableSet]

def SameRunMedian (F : Vec d → Vec d) (p : Table d × Table d) : Prop :=
  (∀ i j, Mid (p.1 i j) (sales p.1 p.2 F id i j)) ∧
  (∀ i j, Mid (p.2 i j) (salesY p.1 p.2 F id i j))

theorem same_run_median (F : Vec d → Vec d) (p : Table d × Table d) :
    SameRunMedian F p ↔ ActualMedian F p := by
  unfold SameRunMedian ActualMedian
  rw [same_run]

theorem same_run_decoder (hd : 0 < d) {F : Vec d → Vec d} {p : Table d × Table d}
    (hf : SelfMap F) (hl : Lip79 F) (hm : SameRunMedian F p) :
    let x := fun i => dec (p.1 i (first d) - 1)
    Cube x ∧ Close x (F x) (3388*eps) ∧ ∀ i, |x i - F x i| < 1/88 :=
  actual_decoder hd hf hl ((same_run_median _ _).mp hm)

#print axioms mode_pres
#print axioms noise_pres
#print axioms flip_pres
#print axioms swap_score
#print axioms swap_opt
#print axioms orient_event
#print axioms same_run
#print axioms same_run_median
#print axioms same_run_decoder
end
end Median.Continuous

