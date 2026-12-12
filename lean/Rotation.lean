import Uniform

/-! Realize the finite Block interface from a continuous rotated grid. -/
namespace Median.Continuous
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
variable {d : ℕ}

instance copies_nz (d : ℕ) : NeZero (copies d) := ⟨(copies_pos d).ne'⟩
abbrev Table (d : ℕ) := Fin d → Label d → ℝ

def rotation (d : ℕ) : Measure (Label d) :=
  (copies d : ℝ≥0∞)⁻¹ • Measure.count

instance rotation_prob (d : ℕ) : IsProbabilityMeasure (rotation d) := by
  constructor
  have e : (univ : Set (Label d)) = ↑(Finset.univ : Finset (Label d)) := by ext; simp
  have h : (copies d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (copies_pos d).ne'
  rw [rotation,Measure.smul_apply,smul_eq_mul,e,Measure.count_apply_finset,Finset.card_univ,
    Fintype.card_fin, ENNReal.inv_mul_cancel h (by finiteness)]

theorem rotation_atom (j : Label d) : (rotation d).real {j} = 1 / (copies d : ℝ) := by
  rw [rotation,measureReal_ennreal_smul_apply]
  simp [Measure.real,one_div]

def limitAt (p : Table d) (i : Fin d) (j r : Label d) : ℝ :=
  (copies d:ℝ) * (p i j - 1) - r.val

def mesh (p : Table d) : Mesh where
  nodes := insert 1 (Finset.univ.image
    (fun z : Fin d × Label d × Label d => span01 (limitAt p z.1 z.2.1 z.2.2)))
  one := Finset.mem_insert_self _ _
  unit := by
    intro u hu
    rcases Finset.mem_insert.mp hu with h|h
    · subst u; exact ⟨by norm_num,le_rfl⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem threshold_in_mesh (p : Table d) (i : Fin d) (j r : Label d) :
    span01 (limitAt p i j r) ∈ (mesh p).nodes :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j,r),Finset.mem_univ _,rfl⟩)

abbrev Sample (d : ℕ) := Fin d → Label d × ℝ
abbrev Cell (p : Table d) := Label d × ↥(mesh p).nodes
abbrev Atoms (p : Table d) := Fin d → Cell p

def raw (d : ℕ) : Measure (Sample d) :=
  Measure.pi (fun _ : Fin d => (rotation d).prod uniform)
def cellLaw (p : Table d) : Measure (Cell p) :=
  (rotation d).prod (mesh p).prob
def grid (p : Table d) : Measure (Atoms p) :=
  Measure.pi (fun _ : Fin d => cellLaw p)

instance raw_prob (d : ℕ) : IsProbabilityMeasure (raw d) := by unfold raw; infer_instance
instance cell_prob (p : Table d) : IsProbabilityMeasure (cellLaw p) := by unfold cellLaw; infer_instance
instance grid_prob (p : Table d) : IsProbabilityMeasure (grid p) := by unfold grid; infer_instance

def compress (p : Table d) (a : Sample d) : Atoms p :=
  fun i => ((a i).1,(mesh p).representative (a i).2)

theorem compress_measure (p : Table d) : MeasurePreserving (compress p) (raw d) (grid p) := by
  have hm : MeasurePreserving (mesh p).representative uniform (mesh p).prob :=
    ⟨(mesh p).rep_measurable,rfl⟩
  exact measurePreserving_pi (fun _ : Fin d => (rotation d).prod uniform)
    (fun _ => cellLaw p) (fun _ => (MeasurePreserving.id (rotation d)).prod hm)

theorem offset_support (d : ℕ) :
    ∀ᵐ a ∂raw d, ∀ i, (a i).2 ∈ Ioc (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(rotation d).prod uniform, x.2 ∈ Ioc (0:ℝ) 1 := by
    apply Measure.quasiMeasurePreserving_snd.ae
    exact uniform_support
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => (rotation d).prod uniform) (i := i) h

def realized (p q : Table d) : Block d (Atoms p) where
  price := p
  sale := q
  law := totalLaw (grid p)
  offset a i := (a i).2.val
  offset_unit a i := (mesh p).unit _ (a i).2.property
  order a i := Equiv.addRight (a i).1

theorem label_survives {Ω : Type*} [Fintype Ω] (X : Block d Ω) (a : Ω)
    (i : Fin d) (j : Label d) :
    X.alive a i j = if X.offset a i ≤ limitAt X.price i j ((X.order a i).symm j)
      then 1 else 0 := by
  have h := ((X.order a i).symm j).isLt
  unfold Block.alive
  have e : X.threshold a i ((X.order a i).symm j).val = X.price i j - 1 := by
    rw [Block.threshold,dif_pos h]
    simp [Block.z]
  simp only [kept, Finset.mem_filter, Finset.mem_range, h, true_and, e, limitAt, le_sub_iff_add_le']

theorem compress_bits (p q : Table d) :
    ∀ᵐ a ∂raw d, ∀ i j,
    (realized p q).alive (compress p a) i j =
    if (a i).2 ≤ limitAt p i j ((Equiv.addRight (a i).1).symm j) then 1 else 0 := by
  filter_upwards [offset_support d] with a h
  intro i j
  rw [label_survives]
  change (if ((mesh p).representative (a i).2).val ≤ limitAt p i j
    ((Equiv.addRight (a i).1).symm j) then (1:ℝ) else 0) = _
  simp only [(mesh p).same_comparison (h i) (threshold_in_mesh p i j _)]

theorem rotation_rank (j s r : Label d) :
    ((Equiv.addRight s).symm j).val = r.val ↔ s = j-r := by
  rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  change j = r + s ↔ _
  exact ⟨fun e => by rw [e,add_comm,add_sub_cancel_right], fun e => by rw [e,add_sub_cancel]⟩

theorem realized_rank (p q : Table d) : (realized p q).ByRank := by
  classical
  intro i j r hr
  let k : Label d := ⟨r,hr⟩
  let t := limitAt p i j k
  let s : Set (Cell p) := ({j-k} : Set (Label d)) ×ˢ {u | u.val ≤ t}
  let E : Set (Atoms p) := (fun a => a i) ⁻¹' s
  have point (a : Atoms p) :
      (if (((realized p q).order a i).symm j).val = r then (realized p q).alive a i j else 0)
      = if a ∈ E then 1 else 0 := by
    rw [label_survives]
    have h : (((realized p q).order a i).symm j).val = r ↔ (a i).1 = j-k :=
      rotation_rank j (a i).1 k
    have he : a ∈ E ↔ (a i).1 = j-k ∧ (a i).2.val ≤ t := Iff.rfl
    by_cases e : (((realized p q).order a i).symm j).val = r
    · have ek : ((realized p q).order a i).symm j = k := Fin.ext e
      rw [if_pos e,ek,he,and_iff_right (h.mp e)]
      rfl
    · rw [if_neg e, if_neg (fun u => e (h.mpr (he.mp u).1))]
  calc
    _ = (totalLaw (grid p)).avg (fun a => if a ∈ E then 1 else 0) :=
      congrArg (totalLaw (grid p)).avg (funext point)
    _ = (grid p).real E := indicator_avg (grid p) E
    _ = (cellLaw p).real s :=
      (measurePreserving_eval (fun _ : Fin d => cellLaw p) i).measureReal_preimage
        (s.to_countable.measurableSet.nullMeasurableSet)
    _ = _ := by
      unfold cellLaw s t
      rw [measureReal_prod_prod,rotation_atom,(mesh p).prob_cdf (threshold_in_mesh p i j k)]
      change 1 / (copies d:ℝ) * span01 (limitAt p i j k) =
        span01 (limitAt p i j k) / (copies d:ℝ)
      ring

#print axioms rotation_atom
#print axioms compress_measure
#print axioms compress_bits
#print axioms realized_rank
end
end Median.Continuous

