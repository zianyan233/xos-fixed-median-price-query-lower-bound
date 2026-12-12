import Blocks

/-!
End of the analytic reduction. This module does not formalize an external
fixed-point query lower bound. It explicitly displays the probabilistic
identities taken as input and the arithmetic fixed-point guarantee as output.
-/
namespace Median
noncomputable section
variable {d : ℕ}

/-- Cost bridge: the price instance has this many individual items. -/
def itemCount (d : ℕ) := 2 * (d * copies d)

theorem item_count (d : ℕ) :
    itemCount d = 4000000 * d * (d+1) := by
  unfold itemCount copies width
  ring

theorem item_quadratic (hd : 0 < d) :
    4000000*d^2 ≤ itemCount d ∧ itemCount d ≤ 8000000*d^2 := by
  rw [item_count]
  have h : d ≤ d^2 := by simpa [pow_two] using Nat.mul_le_mul_left d hd
  constructor <;> nlinarith

/-- Decoding the integer location supplied by the local-query lemma. -/
def location (k : Fin d → ℕ) : Vec d := fun i => dec ((k i : ℝ) / copies d)
def encode (F : Vec d → Vec d) : Hidden d := fun k => F (location k)
theorem location_cube (k : Fin d → ℕ) : Cube (location k) := fun _ => dec_unit _

/-- At most d+1 points of the *continuous* map inside the cube fix the
entire demand correspondence, including every tie. -/
theorem continuous_queries {I : Type*} [Fintype I] [DecidableEq I]
    (lab : I → Fin d) (M : ℝ) (p q : I → ℝ)
    (hM : 3*(Fintype.card I:ℝ)+1 ≤ M) :
    ∃ pts : Fin (d+1) → Vec d, (∀ s, Cube (pts s)) ∧
      ∀ (F G : Vec d → Vec d) (w : Vec d), (∀ s, F (pts s) = G (pts s)) →
        ∀ S T, Demand lab (copies d) M p q (gate lab (encode F) w) S T ↔
          Demand lab (copies d) M p q (gate lab (encode G) w) S T := by
  obtain ⟨queries,h⟩ := demand_oracle lab (copies d) M p q hM
  refine ⟨fun s => location (queries s), fun _ => location_cube _, ?_⟩
  intro F G w hfg
  exact h (encode F) (encode G) w hfg

theorem residual_arithmetic {x hx y hy fx : ℝ}
    (a : |x-hx| ≤ 14*eps)
    (b : |hx-y| ≤ 42*eps)
    (c : |y-hy| ≤ 14*eps)
    (e : |hy-fx| ≤ 79*(42*eps)) :
    |x-fx| ≤ 3388*eps := by
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  obtain ⟨c₁,c₂⟩ := abs_le.mp c
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem residual_strict : 3388*eps < 1/88 := by
  unfold eps
  norm_num

namespace Block
variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
variable (X : Block d Ω) (Y : Block d Ψ)

/-- Model assumptions only: boundary sales, and for interior prices the two
marginals and two product averages of the three-mode experiment. -/
structure Experiment (F : Vec d → Vec d) : Prop where
  boundX : X.ExtremeSales
  boundY : Y.ExtremeSales
  rates : X.Interior → Y.Interior →
    X.Marginal ∧ Y.Marginal ∧ X.SaleExperiment Y id ∧ Y.SaleExperiment X F

/-- All four links of the decoder, before the final triangle inequality. -/
theorem decode_links (hd : 0 < d) {F : Vec d → Vec d}
    (hf : SelfMap F) (hl : Lip79 F)
    (he : X.Experiment Y F) (mx : X.IsMedian) (my : Y.IsMedian) :
    Close X.read (Y.response id) (14*eps) ∧
    Close (Y.response id) Y.read (42*eps) ∧
    Close Y.read (X.response F) (14*eps) ∧
    Close (X.response F) (F X.read) (79*(42*eps)) := by
  have ix := X.prices_inside mx he.boundX
  have iy := Y.prices_inside my he.boundY
  obtain ⟨fx,fy,sx,sy⟩ := he.rates ix iy
  have hi : SelfMap (id : Vec d → Vec d) := fun _ h => h
  have tx := Y.response_cube hi
  have ty := X.response_cube hf
  have cx := X.calibrate Y hi mx ix fx sx
  have cy := Y.calibrate X hf my iy fy sy
  exact ⟨X.anchor_close tx cx, Y.response_id_close hd ty cy,
         Y.anchor_close ty cy, X.response_F_close hd tx cx hl⟩

/-- The first-copy decoder depends on prices alone, with no point query.
A fixed successful vector implies the strict fixed-point residual. -/
theorem fixed_vector_decoder (hd : 0 < d) {F : Vec d → Vec d}
    (hf : SelfMap F) (hl : Lip79 F)
    (he : X.Experiment Y F) (mx : X.IsMedian) (my : Y.IsMedian) :
    Cube X.read ∧ Close X.read (F X.read) (3388*eps) ∧
    (∀ i, |X.read i - F X.read i| < 1/88) := by
  obtain ⟨a,b,c,e⟩ := X.decode_links Y hd hf hl he mx my
  have h : Close X.read (F X.read) (3388*eps) :=
    fun i => residual_arithmetic (a i) (b i) (c i) (e i)
  exact ⟨X.read_cube, h, fun i => lt_of_le_of_lt (h i) residual_strict⟩

end Block

#print axioms item_count
#print axioms item_quadratic
#print axioms continuous_queries
#print axioms residual_arithmetic
#print axioms residual_strict
#print axioms Block.decode_links
#print axioms Block.fixed_vector_decoder
end
end Median
