import Slices

/-! A pathwise reduction with the same arbitrary external seed, encompassing
both the solver's coins and a table of persistent sample-handle randomness.
The decoder sees only the output prices. Babichenko's result is a parameter,
never a declaration in the logical environment. -/
namespace Median.Adaptive
noncomputable section
variable {d n m w : ℕ} {Q A R U V Z : Type}

abbrev Row (d : ℕ) := Fin d → Label d → ℝ
abbrev Prices (d : ℕ) := Row d × Row d

def decode (p : Prices d) : Point d :=
  ⟨fun i => dec (p.1 i (first d) - 1),fun _ => dec_unit _⟩

/-- Only the existence of a realizing experiment matters. A simulator
does not receive grid atoms, sale rates, or a success certificate. -/
def GridSuccess (F : Map d) (p : Prices d) : Prop :=
  ∃ (α β : Type) (fa : Fintype α) (fb : Fintype β)
    (X : @Block d α fa) (Y : @Block d β fb),
      X.price = p.1 ∧ Y.price = p.2 ∧ X.GridExperiment Y F ∧ X.IsMedian ∧ Y.IsMedian

def AFP (F : Map d) (x : Point d) : Prop := Close x.1 (F x.1) (1/88)

theorem decode_valid (hd : 0 < d) (F : Map d) (hf : SelfMap F) (hl : Lip79 F)
    (p : Prices d) (h : GridSuccess F p) : AFP F (decode p) := by
  obtain ⟨α,β,fa,fb,X,Y,hx,_,grid,mx,my⟩ := h
  have eq : (decode p).1 = X.read := by
    funext i
    change dec (p.1 i (first d) - 1) = dec (X.price i (first d) - 1)
    rw [hx]
  unfold AFP
  rw [eq]
  exact fun i => le_of_lt ((X.decoder_from_grid Y hd hf hl grid mx my).2.2 i)

variable {Ω I : Type} [Fintype I] [DecidableEq I]
variable (lab : I → Fin d) (M : ℝ)

/-- Ω contains all random draws, including the latent variables of all
sample handles. A fixed request prepared twice on the same tape has
identical latent parameters. Neither tape nor preparation is given F. -/
def response (prep : Ω → Q → Slot I A d) (ω : Ω) (F : Map d) (q : Q) : A :=
  answer lab M F (prep ω q)

theorem tape_compiler (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    (prep : Ω → Q → Slot I A d) (alg : Ω → Tree Q A (Prices d) n) :
    ∃ solver : Ω → Tree (Point d) (Vec d) (Point d) ((d+1)*n),
      ∀ ω F, Tree.run (pointOracle F) (solver ω) =
        decode (Tree.run (response lab M prep ω F) (alg ω)) := by
  have h := fun ω : Ω =>
    simulate (response lab M prep ω) (fun q => answer_covered lab M big (prep ω q))
      decode (alg ω)
  choose solver eq using h
  exact ⟨solver,eq⟩

theorem pathwise (hd : 0 < d) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    (prep : Ω → Q → Slot I A d) (alg : Ω → Tree Q A (Prices d) n) :
    ∃ solver : Ω → Tree (Point d) (Vec d) (Point d) ((d+1)*n),
      ∀ F, SelfMap F → Lip79 F → ∀ ω,
        GridSuccess F (Tree.run (response lab M prep ω F) (alg ω)) →
        AFP F (Tree.run (pointOracle F) (solver ω)) := by
  obtain ⟨solver,eq⟩ := tape_compiler lab M big prep alg
  refine ⟨solver,?_⟩
  intro F hf hl ω success
  rw [eq ω F]
  exact decode_valid hd F hf hl _ success

/-- Outer randomization enters only by monotonicity of success under event
inclusion. For a conventional probability space this can be taken as
the inner probability (or ordinary probability on measurable events).
No probabilistic lower bound is asserted for arbitrary scores. -/
structure Score (Ω : Type) where
  mass : (Ω → Prop) → ℝ
  mono : ∀ {E D : Ω → Prop}, (∀ w, E w → D w) → mass E ≤ mass D

/-- Fixed-dimension external point-query lower-bound hypothesis at 2/3.
Every individual point query is constrained by its subtype to the cube.
The same Score must be used on both sides of the transfer. -/
def BrouwerLower (μ : Score Ω) (d B : ℕ) : Prop :=
  ∀ N, ∀ solver : Ω → Tree (Point d) (Vec d) (Point d) N,
    (∀ F, SelfMap F → Lip79 F →
      2/3 ≤ μ.mass (fun ω => AFP F (Tree.run (pointOracle F) (solver ω)))) → B ≤ N

/-- Event may be the actual median predicate. The only model interface
is that on each successful price vector the finite experiments exist. -/
theorem query_transfer (hd : 0 < d) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    {B : ℕ} (μ : Score Ω) (hard : BrouwerLower μ d B)
    (prep : Ω → Q → Slot I A d) (alg : Ω → Tree Q A (Prices d) n)
    (event : Map d → Prices d → Prop)
    (bridge : ∀ F, SelfMap F → Lip79 F → ∀ p, event F p → GridSuccess F p)
    (success : ∀ F, SelfMap F → Lip79 F →
      2/3 ≤ μ.mass (fun ω => event F (Tree.run (response lab M prep ω F) (alg ω)))) :
    B ≤ (d+1)*n := by
  obtain ⟨solver,good⟩ := pathwise lab M hd big prep alg
  refine hard _ solver ?_
  intro F hf hl
  apply (success F hf hl).trans
  exact μ.mono (fun ω h => good F hf hl ω (bridge F hf hl _ h))

#print axioms decode_valid
#print axioms tape_compiler
#print axioms pathwise
#print axioms query_transfer
end
end Median.Adaptive
