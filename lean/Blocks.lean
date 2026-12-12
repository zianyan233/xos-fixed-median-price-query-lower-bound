import Bridge

/-!
Finite, deterministic decoding data for the two blocks. The hypothesis `Marginal`
is the one-copy marginal of the rotated grid. `SaleExperiment` is the finite
product-law expression for the two independent blocks after conditioning on
the two grid outcomes and integrating the three modes and the output gate.
Neither is a hypothesis of price closeness.
-/
namespace Median
open Finset
noncomputable section
variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Label (d : ℕ) := Fin (copies d)
def first (d : ℕ) : Label d := ⟨0, copies_pos d⟩

def Cube (x : Vec d) : Prop := ∀ i, UnitR (x i)
def Close (x y : Vec d) (r : ℝ) : Prop := ∀ i, |x i - y i| ≤ r
def SelfMap (F : Vec d → Vec d) : Prop := ∀ x, Cube x → Cube (F x)
def Lip79 (F : Vec d → Vec d) : Prop :=
  ∀ x y, Cube x → Cube y → ∀ r : ℝ, 0 ≤ r → Close x y r → Close (F x) (F y) (79*r)

def Mid (p q : ℝ) : Prop :=
  0 ≤ p ∧ q ≤ 1/2+eps ∧ (0 < p → 1/2-eps ≤ q)
def Extremes (p q : ℝ) : Prop :=
  (p ≤ 1 → q = 1) ∧ (2 ≤ p → q ≤ 2/5)

theorem strict_price {p q : ℝ} (hm : Mid p q) (he : Extremes p q) :
    1 < p ∧ p < 2 := by
  obtain ⟨_, hu, hl⟩ := hm
  unfold eps at hu hl
  constructor
  · by_contra! h
    linarith [he.1 h]
  · by_contra! h
    linarith [he.2 h, hl (by linarith)]

theorem near_target {p q t : ℝ} (hm : Mid p q) (hp : 1 < p)
    (ht : UnitR t) (hq : 1-q = (p-1)*(4-t)/5) :
    |(p-1)-tgt t| ≤ 2*eps := by
  apply unsold_bound ht
  rw [← hq]
  apply abs_le.mpr
  constructor <;> linarith [hm.2.1,hm.2.2 (by linarith)]

structure Block (d : ℕ) (Ω : Type*) [Fintype Ω] where
  price : Fin d → Label d → ℝ
  sale : Fin d → Label d → ℝ
  law : Law Ω
  offset : Ω → Fin d → ℝ
  offset_unit : ∀ ω i, UnitR (offset ω i)
  order : Ω → Fin d → Equiv.Perm (Label d)

namespace Block
variable {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ]
variable (X : Block d Ω) (Y : Block d Ψ)

def z (i : Fin d) (j : Label d) := X.price i j - 1
def read : Vec d := fun i => dec (X.z i (first d))
def threshold (ω : Ω) (i : Fin d) (r : ℕ) : ℝ :=
  if h : r < copies d then X.z i (X.order ω i ⟨r,h⟩) else 0

def count (ω : Ω) (i : Fin d) : ℕ :=
  (kept (copies d) (X.offset ω i) (X.threshold ω i)).card

def alive (ω : Ω) (i : Fin d) (j : Label d) : ℝ :=
  if ((X.order ω i).symm j).val ∈ kept (copies d) (X.offset ω i) (X.threshold ω i)
  then 1 else 0

def rounded (ω : Ω) : Vec d :=
  fun i => dec ((code (X.count ω) i : ℝ) / copies d)

def EmptyInput (ω : Ω) : Prop := ∀ i, X.count ω i = 0
open scoped Classical in
def reply (F : Vec d → Vec d) (ω : Ω) : Vec d :=
  if X.EmptyInput ω then fun _ => 1 else F (X.rounded ω)

def response (F : Vec d → Vec d) : Vec d :=
  fun i => X.law.avg (fun ω => X.reply F ω i)

def IsMedian : Prop := ∀ i j, Mid (X.price i j) (X.sale i j)
def ExtremeSales : Prop := ∀ i j, Extremes (X.price i j) (X.sale i j)
def Interior : Prop := ∀ i j, 1 < X.price i j ∧ X.price i j < 2
def Marginal : Prop := ∀ i j, X.law.avg (fun ω => X.alive ω i j) = X.z i j
def SaleExperiment (F : Vec d → Vec d) : Prop :=
  ∀ i j, 1-X.sale i j =
    X.law.avg (fun ξ => Y.law.avg (fun ω =>
      X.alive ξ i j * (3/5 + (1-Y.reply F ω i)/5)))

def Calibrated (h : Vec d) : Prop :=
  ∀ i j, |X.z i j - tgt (h i)| ≤ 2*eps

theorem read_cube : Cube X.read := fun _ => dec_unit _
theorem rounded_cube (ω : Ω) : Cube (X.rounded ω) := fun _ => dec_unit _

theorem response_cube {F : Vec d → Vec d} (hf : SelfMap F) : Cube (X.response F) := by
  intro i
  apply X.law.avg_unit
  intro ω
  unfold reply
  split
  · exact ⟨by norm_num, le_rfl⟩
  · exact hf _ (X.rounded_cube ω) i

theorem prices_inside (hm : X.IsMedian) (he : X.ExtremeSales) : X.Interior :=
  fun i j => strict_price (hm i j) (he i j)

theorem unsold {F : Vec d → Vec d} (hX : X.Marginal)
    (h : X.SaleExperiment Y F) (i : Fin d) (j : Label d) :
    1-X.sale i j = X.z i j * (4 - Y.response F i)/5 := by
  rw [h i j, ← hX i j]
  simp_rw [Law.unsold_avg]
  change X.law.avg (fun ξ => X.alive ξ i j * (4 - Y.response F i)/5) = _
  unfold Law.avg
  conv_rhs => rw [div_eq_mul_inv,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem calibrate {F : Vec d → Vec d} (hf : SelfMap F) (hM : X.IsMedian)
    (hp : X.Interior) (hX : X.Marginal) (h : X.SaleExperiment Y F) :
    X.Calibrated (Y.response F) :=
  fun i j => near_target (hM i j) (hp i j).1 (Y.response_cube hf i) (X.unsold Y hX h i j)

theorem count_close {t : Vec d} (hu : Cube t) (hc : X.Calibrated t)
    (ω : Ω) (i : Fin d) :
    |(X.count ω i : ℝ) / copies d - tgt (t i)| ≤ 2*eps + 1/(copies d:ℝ) := by
  have ht : UnitR (tgt (t i)) :=
    ⟨by linarith [(tgt_range (hu i)).1], by linarith [(tgt_range (hu i)).2]⟩
  apply stratified (copies_pos d) ht (by linarith [eps_pos]) (X.offset_unit ω i)
  intro r hr
  rw [threshold,dif_pos hr]
  exact hc _ _

theorem full_groups {t : Vec d} (hu : Cube t) (hc : X.Calibrated t)
    (ω : Ω) (i : Fin d) : 0 < X.count ω i :=
  count_lower (hu i) (X.count_close hu hc ω i)

theorem reply_nonempty (hd : 0 < d) {t : Vec d} (hu : Cube t)
    (hc : X.Calibrated t) (F : Vec d → Vec d) (ω : Ω) :
    X.reply F ω = F (X.rounded ω) := by
  have n : ¬ X.EmptyInput ω := fun e =>
    (X.full_groups hu hc ω ⟨0,hd⟩).ne' (e ⟨0,hd⟩)
  exact if_neg n

theorem anchor_close {t : Vec d} (hu : Cube t) (hc : X.Calibrated t) :
    Close X.read t (14*eps) := by
  intro i
  have h := dec_bound (hu i) (hc i (first d))
  unfold read
  linarith

theorem rounded_close {t : Vec d} (hu : Cube t) (hc : X.Calibrated t) (ω : Ω) :
    Close (X.rounded ω) X.read (42*eps) := by
  intro i
  exact rounded_closeness (X.count_close hu hc ω i) (hc i (first d)) (shift (X.count ω))

theorem response_id_close (hd : 0 < d) {t : Vec d} (hu : Cube t)
    (hc : X.Calibrated t) :
    Close (X.response id) X.read (42*eps) := by
  intro i
  apply X.law.avg_near
  intro ω
  rw [X.reply_nonempty hd hu hc]
  exact X.rounded_close hu hc ω i

theorem response_F_close (hd : 0 < d) {t : Vec d} (hu : Cube t)
    (hc : X.Calibrated t) {F : Vec d → Vec d} (hf : Lip79 F) :
    Close (X.response F) (F X.read) (79*(42*eps)) := by
  intro i
  apply X.law.avg_near
  intro ω
  rw [X.reply_nonempty hd hu hc]
  exact hf _ _ (X.rounded_cube ω) X.read_cube _ (by linarith [eps_pos])
    (X.rounded_close hu hc ω) i

end Block

#print axioms strict_price
#print axioms near_target
#print axioms Block.unsold
#print axioms Block.calibrate
#print axioms Block.count_close
#print axioms Block.full_groups
#print axioms Block.reply_nonempty
#print axioms Block.anchor_close
#print axioms Block.rounded_close
#print axioms Block.response_id_close
#print axioms Block.response_F_close
end
end Median
