import Ranked

/-! A table of persistent sample handles. All observations from each
fixed handle are proved to concern one valuation and one support family.
A support call returns the full pair (value, clause), so ordinary value
calls can be modeled by retaining just the first component. -/
namespace Median.Adaptive
open Finset
noncomputable section
variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I]

inductive Handle (I : Type) (d : ℕ)
  | additive (r t : I → ℝ)
  | readX (w : Vec d) (r t : I → ℝ)
  | readY (w : Vec d) (r t : I → ℝ)

def Allowed : Handle I d → Prop
  | .additive r t | .readX _ r t | .readY _ r t => (∀ j, 0 ≤ r j) ∧ ∀ j, 0 ≤ t j

inductive Action (I : Type)
  | support (S T : Finset I)
  | demand (p q : I → ℝ)

abbrev Answer (I : Type) := Reply I ⊕ (Finset I × Finset I)

def addValue (r t : I → ℝ) (S T : Finset I) :=
  (∑ j ∈ S, r j) + ∑ j ∈ T, t j

def additiveReply (r t : I → ℝ) (S T : Finset I) : Reply I :=
  (addValue r t S T, fun j => if j ∈ S then r j else 0, fun j => if j ∈ T then t j else 0)

def flipReply (a : Reply I) : Reply I := (a.1,a.2.2,a.2.1)

omit [Fintype I] in
theorem additive_support (r t : I → ℝ) (hr : ∀ j, 0 ≤ r j) (ht : ∀ j, 0 ≤ t j)
    (S T : Finset I) : Supports (addValue r t) S T (additiveReply r t S T) := by
  dsimp only [Supports,additiveReply,addValue]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro j
    exact ⟨by split; exact hr j; exact le_rfl, by split; exact ht j; exact le_rfl⟩
  · intro j hj; exact if_neg hj
  · intro j hj; exact if_neg hj
  · rw [masked_sum,masked_sum,inter_self,inter_self]
  · intro A B
    rw [masked_sum,masked_sum]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ => hr j)
      (sum_le_sum_of_subset_of_nonneg inter_subset_left fun j _ _ => ht j)

omit [Fintype I] [DecidableEq I] in
theorem support_flip {v : Finset I → Finset I → ℝ} {a : Reply I} {S T : Finset I}
    (h : Supports v S T a) : Supports (fun A B => v B A) T S (flipReply a) := by
  obtain ⟨e,np,ss,tt,eq,bd⟩ := h
  exact ⟨e,fun j => (np j).symm,tt,ss,eq.trans (add_comm _ _),fun A B =>
    (add_comm _ _).le.trans (bd B A)⟩

variable (lab : I → Fin d) (M : ℝ)

def worth (F : Map d) : Handle I d → Finset I → Finset I → ℝ
  | .additive r t => addValue r t
  | .readX w r t => noisy lab M F w r t
  | .readY w r t => fun S T => noisy lab M id w t r T S

def prepare : Handle I d → Action I → Slot I (Answer I) d
  | .additive r t, .support S T => .fixed (.inl (additiveReply r t S T))
  | .additive r t, .demand p q => .fixed (.inr (byRank (Best (addValue r t) p q)))
  | .readX w r t, .support S T => .slice w S fun g => .inl (payload lab M r t S T g)
  | .readX w r t, .demand p q =>
    .quote w (fun j => p j-r j) (fun j => q j-t j) fun D => .inr (byRank D)
  | .readY w r t, .support S T =>
    .fixed (.inl (flipReply (answer lab M id (.slice w T (payload lab M t r T S)))))
  | .readY w r t, .demand p q =>
    .fixed (.inr (byRank (Best (fun S T => noisy lab M id w t r T S) p q)))

def Honest (v : Finset I → Finset I → ℝ) : Action I → Answer I → Prop
  | .support S T, .inl a => Supports v S T a
  | .demand p q, .inr z => Earliest (Best v p q) z
  | _, _ => False

theorem ordered_request (F : Map d) (h : Handle I d) (p q : I → ℝ) :
    answer lab M F (prepare lab M h (.demand p q)) =
      .inr (byRank (Best (worth lab M F h) p q)) := by
  cases h with
  | additive => rfl
  | readY => rfl
  | readX w r t =>
    simp only [prepare,answer,worth,adjusted_demand]

theorem truthful (cap : Capacity lab (copies d)) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    (F : Map d) (h : Handle I d) (ok : Allowed h) (a : Action I) :
    Honest (worth lab M F h) a (answer lab M F (prepare lab M h a)) := by
  cases a with
  | demand p q =>
    rw [ordered_request]
    exact rank_best _ _ _
  | support S T =>
    cases h with
    | additive r t => exact additive_support r t ok.1 ok.2 S T
    | readX w r t => exact noisy_support lab M cap big F w r t ok.1 ok.2 S T
    | readY w r t => exact support_flip (noisy_support lab M cap big id w t r ok.2 ok.1 T S)

theorem valuation_promise (cap : Capacity lab (copies d)) (big : 3*(Fintype.card I:ℝ)+1 ≤ M)
    (F : Map d) (h : Handle I d) (ok : Allowed h) :
    let v := worth lab M F h
    v ∅ ∅ = 0 ∧ XOS v ∧ ∀ S T A B, S ⊆ A → T ⊆ B → v S T ≤ v A B := by
  let v := worth lab M F h
  have ex : ∀ S T, ∃ a, Supports v S T a := by
    intro S T
    have h' := truthful lab M cap big F h ok (.support S T)
    cases e : answer lab M F (prepare lab M h (.support S T)) with
    | inl a => rw [e] at h'; exact ⟨a,h'⟩
    | inr z => rw [e] at h'; exact False.elim h'
  constructor
  · obtain ⟨a,_,_,_,_,eq,_⟩ := ex ∅ ∅
    simpa only [sum_empty,zero_add] using eq
  constructor
  · intro S T
    obtain ⟨a,_,h⟩ := ex S T
    exact ⟨a.2.1,a.2.2,h⟩
  · intro S T A B hs ht
    exact supports_mono (ex S T).choose_spec hs ht

#print axioms additive_support
#print axioms support_flip
#print axioms ordered_request
#print axioms truthful
#print axioms valuation_promise
end
end Median.Adaptive
