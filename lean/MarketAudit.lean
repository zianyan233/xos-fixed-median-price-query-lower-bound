import IID
import Genericity

/-! Check the distributional promise for the actual sampled valuations.
The quantifier over prices is outside the almost-sure statement. -/
namespace Median.Adaptive
noncomputable section
open MeasureTheory Finset Median.Continuous
variable {d : ℕ}

theorem separated (d : ℕ) :
    MeasurePreserving
      (fun z : Run d => ((z.1.1,z.1.2.1),(z.1.2.2,z.2)))
      (draws d) (((raw d).prod (raw d)).prod ((gates d).prod (noise d))) := by
  have assoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (raw d) (raw d) (gates d))
  exact (measurePreserving_prodAssoc ((raw d).prod (raw d)) (gates d) (noise d)).comp
    (assoc.prod (MeasurePreserving.id (noise d)))

theorem first_pair_generic (F : Map d) (p t : Table d) :
    ∀ᵐ z ∂draws d, ∀ X Y, ∃! b : Finset (Item d) × Finset (Item d),
      Opt (utility F (sample z .buyerOne) p t) X Y b.1 b.2 := by
  have noX : ∀ᵐ z ∂draws d, ∀ i j, firstQuote z.1.1 i j ≠ p i j :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (first_notie p))
  have noY : ∀ᵐ z ∂draws d, ∀ i j, firstQuote z.1.2.1 i j ≠ t i j :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (first_notie t)))
  filter_upwards [noX,noY] with z hx hy
  intro X Y
  obtain ⟨S,hs,us⟩ := additive_unique (oneGain p z.1.1)
    (fun j => sub_ne_zero.mpr (hx j.1 j.2)) X
  obtain ⟨T,ht,ut⟩ := additive_unique (oneGain t z.1.2.1)
    (fun j => sub_ne_zero.mpr (hy j.1 j.2)) Y
  simp only [sample,Opt,first_utility]
  refine ⟨(S,T),⟨hs.1,ht.1,fun U hu V hv => add_le_add (hs.2 U hu) (ht.2 V hv)⟩,?_⟩
  rintro ⟨U,V⟩ ⟨hu,hv,max⟩
  exact Prod.ext (us U ⟨hu,fun W hw => le_of_add_le_add_right (max W hw V hv)⟩)
    (ut V ⟨hv,fun W hw => le_of_add_le_add_left (max U hu W hw)⟩)

def Generic (F : Map d) : Prop :=
  ∀ p t : Table d, ∀ᵐ z ∂draws d, ∀ b X Y, ∃! a : Finset (Item d) × Finset (Item d),
      Opt (utility F (sample z b) p t) X Y a.1 a.2

theorem both_generic (F : Map d) : Generic F := by
  intro p t
  filter_upwards [first_pair_generic F p t,second_generic p t F id] with z hx hy
  intro b X Y
  cases b with
  | buyerOne => exact hx X Y
  | buyerTwo =>
    have eq : utility F (sample z .buyerTwo) p t = trial p t F id z :=
      funext fun S => funext fun T => second_utility F p t _ _ _ S T
    rw [eq]
    exact hy X Y

/-- Every map in the fixed-point lower-bound promise produces two
independent, generic valuations satisfying the stated XOS-oracle promise.
The first buyer is additive by the definition of firstSample. -/
def MarketPromise (F : Map d) : Prop :=
  Fintype.card (AllItems d) = itemCount d ∧
  MeasurePreserving (fun z : Run d => ((z.1.1,z.1.2.1),(z.1.2.2,z.2)))
    (draws d) (((raw d).prod (raw d)).prod ((gates d).prod (noise d))) ∧
  (∀ᵐ z ∂draws d, Promise F z) ∧ Generic F

theorem market_promised (F : Map d) : MarketPromise F := by
  refine ⟨num_items d,separated d,?_,both_generic F⟩
  filter_upwards [sample_promised d] with z h
  exact h F

#print axioms separated
#print axioms first_pair_generic
#print axioms both_generic
#print axioms market_promised
end
end Median.Adaptive
