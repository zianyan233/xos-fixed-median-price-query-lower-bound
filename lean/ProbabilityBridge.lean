import Mix
import Outcome

/-! The posted-price sale rate, defined using demand on the actual product of
continuous draws, realizes the finite grid hypotheses used by the decoder. -/
namespace Median.Continuous
open MeasureTheory Set Function
noncomputable section
variable {d : ℕ}

abbrev Run (d : ℕ) := (Sample d × Sample d × GateDraw d) × Jitter d

def draws (d : ℕ) : Measure (Run d) :=
  ((raw d).prod ((raw d).prod (gates d))).prod (noise d)

instance draws_prob (d : ℕ) : IsProbabilityMeasure (draws d) := by
  unfold draws; infer_instance

def failure (p t : Table d) (A B : Vec d → Vec d) (i : Fin d) (j : Label d) :
    Set (Run d) :=
  {z | Unsold p t A B (i,j) z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2}

def sales (p t : Table d) (A B : Vec d → Vec d) : Table d :=
  fun i j => 1 - (draws d).real (failure p t A B i j)

theorem both_support (d : ℕ) :
    ∀ᵐ z ∂draws d, Cube z.1.2.2.2 ∧ OrdinaryNoise z.2 := by
  have w : ∀ᵐ z ∂draws d, ∀ i, z.1.2.2.2 i ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        uniforms_support)))
  have n : ∀ᵐ z ∂draws d, OrdinaryNoise z.2 :=
    Measure.quasiMeasurePreserving_snd.ae uniforms_support
  filter_upwards [w,n] with z hw hn
  exact ⟨fun i => ⟨(hw i).1.le,(hw i).2⟩,hn⟩

theorem first_draws (d : ℕ) :
    ∀ᵐ z ∂draws d, ∀ i j, 1 < firstQuote z.1.1 i j ∧ firstQuote z.1.1 i j ≤ 2 :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (first_bounds d))

theorem passive_mass (d : ℕ) :
    (draws d).real {z | z.1.2.2.1 = 0} = 3/5 := by
  have hm : MeasurePreserving (fun z : Run d => z.1.2.2.1) (draws d) mode :=
    (measurePreserving_fst (μ := mode) (ν := Measure.pi (fun _ : Fin d => uniform))).comp
      ((measurePreserving_snd (μ := raw d) (ν := gates d)).comp
        ((measurePreserving_snd (μ := raw d) (ν := (raw d).prod (gates d))).comp
          (measurePreserving_fst (ν := noise d))))
  exact (hm.measureReal_preimage (measurableSet_singleton (0:Fin 3)).nullMeasurableSet).trans
    ((mode_atom 0).trans (if_pos rfl))

theorem actual_extremes (p t : Table d) (A B : Vec d → Vec d) :
    (realized p (sales p t A B)).ExtremeSales := by
  intro i j
  change Extremes (p i j) (1 - (draws d).real (failure p t A B i j))
  constructor
  · intro lo
    have eq : failure p t A B i j =ᵐ[draws d] (∅ : Set (Run d)) := by
      filter_upwards [first_draws d] with z hz
      apply propext
      refine iff_of_false (fun h => ?_) id
      exact (not_lt_of_ge (((mem_available p z.1.1 i j).mp h.1).trans lo)) (hz i j).1
    rw [measureReal_congr eq,measureReal_empty,sub_zero]
  · intro hi
    have sub : {z : Run d | z.1.2.2.1 = 0} ≤ᵐ[draws d] failure p t A B i j := by
      filter_upwards [first_draws d,both_support d] with z hz hn
      intro hr
      change z.1.2.2.1 = 0 at hr
      change Unsold p t A B (i,j) z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2
      rw [hr]
      obtain ⟨S,T,best⟩ := opt_exists (score p t A B 0 z.1.2.2.2 z.2)
        (available p z.1.1) (available t z.1.2.1)
      refine ⟨(mem_available _ _ _ _).mpr ((hz i j).2.trans hi), S,T,best,
        inactive_skips best ?_⟩
      change 0 < p i j - z.2 (Sum.inl (i,j))/4
      linarith [(hn.2 (Sum.inl (i,j))).2]
    have m : (draws d).real {z | z.1.2.2.1 = 0} ≤ (draws d).real (failure p t A B i j) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    linarith [passive_mass d]

def packed (p t : Table d) (z : Run d) : Atoms p × Atoms t × GateDraw d :=
  (compress p z.1.1,compress t z.1.2.1,z.1.2.2)

theorem packed_measure (p t : Table d) :
    MeasurePreserving (packed p t) (draws d) ((grid p).prod ((grid t).prod (gates d))) :=
  ((compress_measure p).prod ((compress_measure t).prod (MeasurePreserving.id (gates d)))).comp
    (measurePreserving_fst (ν := noise d))

theorem failure_reduction {p t : Table d} (q u : Table d) (A B : Vec d → Vec d)
    (hp : OpenPrices p) (ht : OpenPrices t) (i : Fin d) (j : Label d) :
    failure p t A B i j =ᵐ[draws d] ((packed p t) ⁻¹' compressedEvent p q t u B i j) := by
  have h₁ : ∀ᵐ z ∂draws d, ∀ i j, (realized p q).alive (compress p z.1.1) i j = 1 ↔
      (i,j) ∈ available p z.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (alive_iff p q))
  have h₂ : ∀ᵐ z ∂draws d, ∀ i j, (realized t u).alive (compress t z.1.2.1) i j = 1 ↔
      (i,j) ∈ available t z.1.2.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (alive_iff t u)))
  filter_upwards [h₁,h₂,both_support d] with z x y c
  apply propext
  change Unsold p t A B (i,j) z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 ↔
    z.1.2.2 ∈ compressedTail (realized p q) (realized t u) B i j
      (compress p z.1.1) (compress t z.1.2.1)
  rw [unsold_iff hp ht y _ _ c.1 _ c.2,← x i j]
  unfold compressedTail
  split
  · rename_i h
    simp only [h,true_and,stays,mem_union,mem_prod,mem_univ,mem_singleton_iff,
      mem_ofPred_eq,and_true]
  · rename_i h
    simp only [h,false_and,notMem_empty]

theorem actual_modes {p t : Table d} (u : Table d) (A : Vec d → Vec d)
    {B : Vec d → Vec d} (hb : SelfMap B) (hp : OpenPrices p) (ht : OpenPrices t) :
    (realized p (sales p t A B)).ProductModes (realized t u) B := by
  intro i j
  let q := sales p t A B
  obtain ⟨hs,e⟩ := compressed_mass p q t u hb i j
  change 1 - (1 - (draws d).real (failure p t A B i j)) = _
  rw [sub_sub_cancel,measureReal_congr (failure_reduction q u A B hp ht i j),
    (packed_measure p t).measureReal_preimage hs.nullMeasurableSet]
  exact e

/-- A block is written first when evaluating one of its coordinates.
Relabelling the two equally likely active modes exchanges their roles.
Both blocks use the same two predetermined price vectors. -/
def ActualMedian (F : Vec d → Vec d) (p : Table d × Table d) : Prop :=
  (∀ i j, Mid (p.1 i j) (sales p.1 p.2 F id i j)) ∧
  (∀ i j, Mid (p.2 i j) (sales p.2 p.1 id F i j))

theorem median_grid {F : Vec d → Vec d} {p : Table d × Table d}
    (hf : SelfMap F) (hm : ActualMedian F p) :
    ∃ (α β : Type) (fa : Fintype α) (fb : Fintype β)
      (X : @Block d α fa) (Y : @Block d β fb),
      X.price = p.1 ∧ Y.price = p.2 ∧ X.GridExperiment Y F ∧ X.IsMedian ∧ Y.IsMedian := by
  let q := sales p.1 p.2 F id
  let u := sales p.2 p.1 id F
  refine ⟨Atoms p.1, Atoms p.2, inferInstance, inferInstance, realized p.1 q, realized p.2 u,
    rfl,rfl, ⟨actual_extremes _ _ _ _,actual_extremes _ _ _ _,?_⟩,hm.1,hm.2⟩
  intro ix iy
  exact ⟨realized_rank p.1 q,realized_rank p.2 u,
    actual_modes u F (B := id) (fun _ h => h) ix iy, actual_modes q id hf iy ix⟩

theorem actual_decoder (hd : 0 < d) {F : Vec d → Vec d} {p : Table d × Table d}
    (hf : SelfMap F) (hl : Lip79 F) (hm : ActualMedian F p) :
    let x := fun i => dec (p.1 i (first d) - 1)
    Cube x ∧ Close x (F x) (3388*eps) ∧ ∀ i, |x i - F x i| < 1/88 := by
  obtain ⟨α,β,fa,fb,X,Y,px,_,he,hx,hy⟩ := median_grid hf hm
  have eq : (fun i => dec (p.1 i (first d) - 1)) = X.read := by
    funext i
    unfold Block.read Block.z
    rw [px]
  have res := X.decoder_from_grid Y hd hf hl he hx hy
  rw [← eq] at res
  exact res

#print axioms actual_extremes
#print axioms packed_measure
#print axioms failure_reduction
#print axioms actual_modes
#print axioms median_grid
#print axioms actual_decoder
end
end Median.Continuous

