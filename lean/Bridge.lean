import Grid
import Mathlib.Algebra.Order.Group.MinMax

/-! Exact residual bounds for the single-output-vector median-price reduction.
All averages below are finite weighted sums; no probability space is axiomatized.
-/
namespace Median
open Finset
noncomputable section
variable {d : ℕ}

theorem dec_tgt {t : ℝ} (h : UnitR t) : dec (tgt t) = t := by
  have b := dec_bound (x := tgt t) (w := 0) h (by simp)
  simpa [sub_eq_zero] using b

theorem tgt_dec (x : ℝ) : tgt (dec x) = clip x := by
  have hp : 0 < clip x := by linarith [(clip_range x).1]
  unfold tgt dec
  rw [sub_sub_cancel]
  field_simp

theorem dec_lip (x y : ℝ) : |dec x - dec y| ≤ 7 * |x-y| := by
  have hc : |clip x - clip y| ≤ |x-y| := by
    unfold clip
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    refine max_le (by simp) ?_
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    exact max_le (by simp) le_rfl
  have he : dec (clip x) = dec x := by
    rw [← tgt_dec, dec_tgt (dec_unit x)]
  rw [← he]
  apply dec_bound (dec_unit y)
  rwa [tgt_dec]

theorem copies_pos (d : ℕ) : 0 < copies d := by unfold copies width; omega
theorem copies_posR (d : ℕ) : 0 < (copies d : ℝ) := by exact_mod_cast copies_pos d

theorem mesh_bounds (d : ℕ) :
    1 / (copies d : ℝ) ≤ eps ∧ (width d : ℝ) / (copies d : ℝ) = eps := by
  have hp := copies_posR d
  have w : (1:ℝ) ≤ width d := by
    exact_mod_cast (show 1 ≤ width d by unfold width; omega)
  have eq : (width d : ℝ) / (copies d : ℝ) = eps := by
    rw [div_eq_iff hp.ne']
    unfold copies eps
    push_cast
    ring
  exact ⟨(div_le_div_of_nonneg_right w hp.le).trans_eq eq, eq⟩

theorem snap_scaled (d a s : ℕ) :
    |(snap d a s : ℝ) / copies d - (a : ℝ) / copies d| ≤ eps := by
  have h := snap_bounds d a s
  have l : (snap d a s : ℝ) ≤ a := by exact_mod_cast h.1
  have u : (a : ℝ) < (snap d a s : ℝ) + width d := by exact_mod_cast h.2
  rw [← sub_div, abs_div, abs_of_pos (copies_posR d), ← (mesh_bounds d).2]
  apply div_le_div_of_nonneg_right _ (copies_posR d).le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem count_lower {k : ℕ} {t : ℝ} (ht : UnitR t)
    (h : |(k:ℝ) / copies d - tgt t| ≤ 2*eps + 1/(copies d:ℝ)) : 0 < k := by
  by_contra hz
  have e : k = 0 := by omega
  rw [e,Nat.cast_zero,zero_div] at h
  have a := (abs_le.mp h).1
  have m := (mesh_bounds d).1
  unfold eps at a m
  linarith [(tgt_range ht).1]

theorem raw_closeness {k : ℕ} {t z : ℝ}
    (h : |(k:ℝ) / copies d - tgt t| ≤ 2*eps + 1/(copies d:ℝ))
    (hz : |z - tgt t| ≤ 2*eps) (s : ℕ) :
    |(snap d k s : ℝ) / copies d - z| ≤ 6*eps := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨c,e⟩ := abs_le.mp hz
  obtain ⟨f,g⟩ := abs_le.mp (snap_scaled d k s)
  have m := (mesh_bounds d).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rounded_closeness {k : ℕ} {t z : ℝ}
    (h : |(k:ℝ) / copies d - tgt t| ≤ 2*eps + 1/(copies d:ℝ))
    (hz : |z - tgt t| ≤ 2*eps) (s : ℕ) :
    |dec ((snap d k s : ℝ) / copies d) - dec z| ≤ 42*eps := by
  apply (dec_lip _ _).trans
  linarith [raw_closeness h hz s]

/-- The law only has to describe the finite support of the count vectors.
An atom may store one realizing grid shift and order as additional data. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  pos : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

variable {Ω : Type*} [Fintype Ω]
namespace Law

def avg (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ ω, μ.mass ω * f ω

theorem avg_const (μ : Law Ω) (c : ℝ) : μ.avg (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul, μ.total, one_mul]

theorem avg_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.avg f ≤ μ.avg g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.pos ω)

theorem avg_unit (μ : Law Ω) {f : Ω → ℝ} (h : ∀ ω, UnitR (f ω)) :
    UnitR (μ.avg f) := by
  constructor
  · exact (μ.avg_const 0).symm.le.trans (μ.avg_mono fun ω => (h ω).1)
  · exact (μ.avg_mono (g := fun _ => 1) fun ω => (h ω).2).trans_eq (μ.avg_const 1)

theorem avg_near (μ : Law Ω) {f : Ω → ℝ} {t w : ℝ}
    (h : ∀ ω, |f ω - t| ≤ w) : |μ.avg f - t| ≤ w := by
  have l : t-w ≤ μ.avg f := by
    rw [← μ.avg_const (t-w)]
    exact μ.avg_mono fun ω => by linarith [(abs_le.mp (h ω)).1]
  have u : μ.avg f ≤ t+w := by
    rw [← μ.avg_const (t+w)]
    exact μ.avg_mono fun ω => by linarith [(abs_le.mp (h ω)).2]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem unsold_avg (μ : Law Ω) (z : ℝ) (f : Ω → ℝ) :
    μ.avg (fun ω => z * (3/5 + (1-f ω)/5)) = z * (4 - μ.avg f)/5 := by
  calc
    _ = ∑ ω, (μ.mass ω * (z*4/5) - (z/5)*(μ.mass ω * f ω)) := by
      unfold avg
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, μ.total]
      unfold avg
      ring

end Law
#print axioms dec_tgt
#print axioms dec_lip
#print axioms mesh_bounds
#print axioms count_lower
#print axioms raw_closeness
#print axioms rounded_closeness
#print axioms Law.avg_near
#print axioms Law.unsold_avg
end
end Median
