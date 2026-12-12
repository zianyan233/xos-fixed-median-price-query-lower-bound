import FixedVector

/-!
The three-mode finite mixture and the one-coordinate rotated strata.
The model interface below supplies individual stratum masses and a finite
product experiment; the marginal and the collapsed sales rate are *derived*.
-/
namespace Median
open Finset
noncomputable section

/-- The mass of a unit uniform variable below a threshold. -/
def span01 (t : ℝ) := min 1 (max 0 t)

theorem span_difference (t : ℝ) :
    span01 t = max 0 t - max 0 (t-1) := by
  unfold span01
  by_cases hn : t ≤ 0
  · rw [max_eq_left hn,max_eq_left (by linarith : t-1 ≤ 0),min_eq_right (by norm_num)]
    ring
  rw [max_eq_right (le_of_not_ge hn)]
  by_cases hp : t ≤ 1
  · rw [max_eq_left (by linarith : t-1 ≤ 0),min_eq_right hp,sub_zero]
  rw [max_eq_right (by linarith : 0 ≤ t-1),min_eq_left (le_of_not_ge hp)]
  ring

theorem stratum_mass {L : ℕ} {z : ℝ} (hz : UnitR z) :
    (∑ r ∈ range L, span01 ((L:ℝ)*z-r)) = (L:ℝ)*z := by
  let f := fun r : ℕ => max 0 ((L:ℝ)*z-r)
  calc
    _ = ∑ r ∈ range L, (f r - f (r+1)) := by
      refine sum_congr rfl fun r _ => ?_
      unfold f
      rw [span_difference, Nat.cast_add, Nat.cast_one, ← sub_sub]
    _ = f 0 - f L := sum_range_sub' f L
    _ = _ := by
      have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
      have h0 := mul_nonneg hL hz.1
      have h1 : (L:ℝ)*z-(L:ℝ) ≤ 0 := by
        linarith [mul_le_mul_of_nonneg_left hz.2 hL]
      unfold f
      rw [Nat.cast_zero,sub_zero,max_eq_right h0,max_eq_left h1,sub_zero]

theorem stratum_average {L : ℕ} (hl : 0 < L) {z : ℝ} (hz : UnitR z) :
    (∑ r ∈ range L, span01 ((L:ℝ)*z-r) / L) = z := by
  have pos : (0:ℝ) < L := by exact_mod_cast hl
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, stratum_mass hz]
  field_simp

/-- The three mode labels are relative to the item: 0 inactive,
1 reads this block, 2 reads the opposite block. -/
def modeMass (r : Fin 3) : ℝ := if r = 0 then 3/5 else 1/5
def unsoldGivenMode (h : ℝ) (r : Fin 3) : ℝ :=
  if r = 0 then 1 else if r = 1 then 0 else 1-h
def mixed (a h : ℝ) : ℝ :=
  ∑ r : Fin 3, modeMass r * (a * unsoldGivenMode h r)

theorem three_mode_sum (f : Fin 3 → ℝ) :
    (∑ r, f r) = f 0 + f 1 + f 2 := by
  have all : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [all, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

theorem modes_normalized : (∑ r, modeMass r) = 1 := by
  rw [three_mode_sum]
  norm_num [modeMass, show (2:Fin 3) ≠ 0 by decide]

theorem mixed_exact (a h : ℝ) :
    mixed a h = a * (3/5 + (1-h)/5) := by
  unfold mixed
  rw [three_mode_sum]
  norm_num [modeMass,unsoldGivenMode, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  ring

namespace Block
variable {d : ℕ} {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
variable (X : Block d Ω) (Y : Block d Ψ)

/-- Probability of survival jointly with a specified rank.
This is the atom-level data supplied by uniform cyclic rotation and offset. -/
def ByRank : Prop :=
  ∀ i j (r : ℕ), r < copies d →
    X.law.avg (fun ω => if ((X.order ω i).symm j).val = r then X.alive ω i j else 0)
      = span01 ((copies d : ℝ) * X.z i j - r) / copies d

theorem marginal_from_rank (hi : X.Interior) (h : X.ByRank) : X.Marginal := by
  intro i j
  have hz : UnitR (X.z i j) := by
    unfold UnitR z
    constructor <;> linarith [(hi i j).1,(hi i j).2]
  calc
    _ = ∑ ω, ∑ r ∈ range (copies d),
          X.law.mass ω * (if ((X.order ω i).symm j).val = r then X.alive ω i j else 0) := by
      unfold Law.avg
      refine sum_congr rfl fun ω _ => ?_
      rw [← mul_sum, sum_ite_eq _ _ (fun _ => X.alive ω i j),
        if_pos (mem_range.mpr ((X.order ω i).symm j).isLt)]
    _ = ∑ r ∈ range (copies d), X.law.avg
          (fun ω => if ((X.order ω i).symm j).val = r then X.alive ω i j else 0) := sum_comm
    _ = ∑ r ∈ range (copies d), span01 ((copies d : ℝ)*X.z i j-r) / copies d :=
      sum_congr rfl fun r hr => h i j r (mem_range.mp hr)
    _ = X.z i j := stratum_average (copies_pos d) hz

/-- Finite product of the two independent grid outcomes, with the mode still
explicitly summed. Each output gate has already been integrated over W. -/
def ProductModes (F : Vec d → Vec d) : Prop :=
  ∀ i j, 1-X.sale i j =
    X.law.avg (fun ξ => Y.law.avg (fun ω => mixed (X.alive ξ i j) (Y.reply F ω i)))

theorem from_modes {F : Vec d → Vec d} (h : X.ProductModes Y F) :
    X.SaleExperiment Y F := by
  intro i j
  simpa only [mixed_exact] using h i j

structure GridExperiment (F : Vec d → Vec d) : Prop where
  boundX : X.ExtremeSales
  boundY : Y.ExtremeSales
  joint : X.Interior → Y.Interior →
    X.ByRank ∧ Y.ByRank ∧ X.ProductModes Y id ∧ Y.ProductModes X F

theorem from_grid {F : Vec d → Vec d} (he : X.GridExperiment Y F) :
    X.Experiment Y F := by
  refine ⟨he.boundX,he.boundY,?_⟩
  intro ix iy
  obtain ⟨rx,ry,sx,sy⟩ := he.joint ix iy
  exact ⟨X.marginal_from_rank ix rx, Y.marginal_from_rank iy ry,
    X.from_modes Y sx,Y.from_modes X sy⟩

theorem decoder_from_grid (hd : 0 < d) {F : Vec d → Vec d}
    (hf : SelfMap F) (hl : Lip79 F)
    (he : X.GridExperiment Y F) (mx : X.IsMedian) (my : Y.IsMedian) :
    Cube X.read ∧ Close X.read (F X.read) (3388*eps) ∧
    (∀ i, |X.read i - F X.read i| < 1/88) :=
  X.fixed_vector_decoder Y hd hf hl (X.from_grid Y he) mx my

end Block
#print axioms stratum_mass
#print axioms stratum_average
#print axioms modes_normalized
#print axioms mixed_exact
#print axioms Block.marginal_from_rank
#print axioms Block.from_modes
#print axioms Block.from_grid
#print axioms Block.decoder_from_grid
end
end Median
