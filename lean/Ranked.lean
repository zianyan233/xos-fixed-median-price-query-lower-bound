import Noisy
import Mathlib.Data.Fintype.EquivFin

/-! Fix a single permutation of bundles once, independently of all
samples and prices. Return the first optimal bundle in this order. -/
namespace Median.Adaptive
noncomputable section
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

abbrev Bundle (I : Type) := Finset I × Finset I

def rankBundle : Bundle I ≃ Fin (Fintype.card (Bundle I)) :=
  Fintype.equivFin _

def Earliest (P : Finset I → Finset I → Prop) (z : Bundle I) : Prop :=
  P z.1 z.2 ∧ ∀ y : Bundle I, P y.1 y.2 → rankBundle z ≤ rankBundle y

def byRank (P : Finset I → Finset I → Prop) : Bundle I :=
  if h : ∃ z, Earliest P z then h.choose else (∅,∅)

theorem first_in_order (P : Finset I → Finset I → Prop) (h : ∃ z : Bundle I, P z.1 z.2) :
    Earliest P (byRank P) := by
  classical
  let S := univ.filter (fun z : Bundle I => P z.1 z.2)
  obtain ⟨z,hz⟩ := h
  have hn : S.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨u,hu,lo⟩ := exists_min_image S rankBundle hn
  have hex : ∃ u, Earliest P u := ⟨u,(mem_filter.mp hu).2,
    fun y hy => lo y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  unfold byRank
  rw [dif_pos hex]
  exact hex.choose_spec

theorem rank_best (v : Finset I → Finset I → ℝ) (p q : I → ℝ) :
    Earliest (Best v p q) (byRank (Best v p q)) := by
  apply first_in_order
  let f := fun z : Bundle I => v z.1 z.2 - (∑ j ∈ z.1,p j) - (∑ j ∈ z.2,q j)
  obtain ⟨z,_,hz⟩ := exists_max_image univ f univ_nonempty
  exact ⟨z,fun S T => hz (S,T) (mem_univ _)⟩

#print axioms first_in_order
#print axioms rank_best
end
end Median.Adaptive
