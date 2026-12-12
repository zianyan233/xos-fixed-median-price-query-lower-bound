import First

/-! Itemwise unsold events for the three actual utility maximizations. -/
namespace Median.Continuous
open MeasureTheory Finset
noncomputable section
variable {d : ℕ}
abbrev AllItems (d : ℕ) := Item d ⊕ Item d
abbrev Jitter (d : ℕ) := AllItems d → ℝ
def noise (d : ℕ) : Measure (Jitter d) := Measure.pi (fun _ : AllItems d => uniform)
instance noise_prob (d : ℕ) : IsProbabilityMeasure (noise d) := by unfold noise; infer_instance

def amount (d : ℕ) : ℝ := 3 * Fintype.card (Item d) + 1
def adjusted (p : Table d) (n : Jitter d) (incl : Item d → AllItems d) (j : Item d) :=
  p j.1 j.2 - n (incl j)/4

def score (p t : Table d) (A B : Vec d → Vec d)
    (r : Fin 3) (w : Vec d) (n : Jitter d) (S T : Finset (Item d)) : ℝ :=
  let cost := adjusted p n Sum.inl
  let other := adjusted t n Sum.inr
  if r = 0 then -(∑ j ∈ S, cost j) - ∑ j ∈ T, other j
  else if r = 1 then surplus Prod.fst (copies d) (amount d) cost other
    (gate Prod.fst (encode A) w) S T
  else surplus Prod.fst (copies d) (amount d) other cost
    (gate Prod.fst (encode B) w) T S

def Opt (f : Finset (Item d) → Finset (Item d) → ℝ)
    (X Y S T : Finset (Item d)) : Prop :=
  S ⊆ X ∧ T ⊆ Y ∧ ∀ U ⊆ X, ∀ V ⊆ Y, f U V ≤ f S T

theorem opt_exists (f : Finset (Item d) → Finset (Item d) → ℝ)
    (X Y : Finset (Item d)) : ∃ S T, Opt f X Y S T := by
  obtain ⟨⟨S,T⟩,h,w⟩ := exists_max_image (X.powerset ×ˢ Y.powerset)
    (fun z => f z.1 z.2) (Finset.Nonempty.product (powerset_nonempty _) (powerset_nonempty _))
  have a := mem_product.mp h
  exact ⟨S,T,mem_powerset.mp a.1,mem_powerset.mp a.2,fun U hu V hv =>
    w (U,V) (mem_product.mpr ⟨mem_powerset.mpr hu,mem_powerset.mpr hv⟩)⟩

def OpenPrices (p : Table d) : Prop := ∀ i j, 1 < p i j ∧ p i j < 2
def OrdinaryNoise (n : Jitter d) : Prop := ∀ j, n j ∈ Set.Ioc (0:ℝ) 1

theorem adjusted_open {p : Table d} {n : Jitter d} (hp : OpenPrices p)
    (hn : OrdinaryNoise n) (incl : Item d → AllItems d) (j : Item d) :
    0 < adjusted p n incl j ∧ adjusted p n incl j < 2 := by
  unfold adjusted
  obtain ⟨a,b⟩ := hp j.1 j.2
  obtain ⟨c,e⟩ := hn (incl j)
  constructor <;> linarith

theorem inactive_skips {p t : Table d} {A B : Vec d → Vec d}
    {w : Vec d} {n : Jitter d} {X Y S T : Finset (Item d)}
    (best : Opt (score p t A B 0 w n) X Y S T)
    {j : Item d} (hi : 0 < adjusted p n Sum.inl j) : j ∉ S := by
  intro h
  have a := best.2.2 (S.erase j) ((erase_subset j S).trans best.1) T best.2.1
  simp only [score,if_true] at a
  have e := sum_erase_add S (adjusted p n Sum.inl) h
  linarith

theorem reads_every {p t : Table d} {A B : Vec d → Vec d}
    {w : Vec d} {n : Jitter d} {X Y S T : Finset (Item d)}
    (hp : OpenPrices p) (ht : OpenPrices t) (hn : OrdinaryNoise n)
    (best : Opt (score p t A B 1 w n) X Y S T) : S = X := by
  have b := best.2.2
  simp only [score,one_ne_zero,if_false,if_true] at b
  exact (active_behavior Prod.fst (copies d) (amount d)
    (adjusted p n Sum.inl) (adjusted t n Sum.inr) (capacity d) le_rfl (encode A) w
    (fun j => (adjusted_open hp hn _ j).2.le)
    (fun j => ⟨(adjusted_open ht hn _ j).1,lt_trans (adjusted_open ht hn _ j).2 (by norm_num)⟩)
    best.1 best.2.1 b).1

theorem reads_other {p t : Table d} {A B : Vec d → Vec d}
    {w : Vec d} {n : Jitter d} {X Y S T : Finset (Item d)}
    (hp : OpenPrices p) (ht : OpenPrices t) (hn : OrdinaryNoise n)
    (best : Opt (score p t A B 2 w n) X Y S T) (j : Item d) :
    j ∈ S ↔ j ∈ X ∧ gate Prod.fst (encode B) w Y j = 3 := by
  have b := best.2.2
  simp only [score,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,if_false] at b
  exact (active_behavior Prod.fst (copies d) (amount d)
    (adjusted t n Sum.inr) (adjusted p n Sum.inl) (capacity d) le_rfl (encode B) w
    (fun j => (adjusted_open ht hn _ j).2.le)
    (fun j => ⟨(adjusted_open hp hn _ j).1,lt_trans (adjusted_open hp hn _ j).2 (by norm_num)⟩)
    best.2.1 best.1 (fun U hu V hv => b V hv U hu)).2 j

/-- The event is expressed before compressing or integrating out any draw.
The existential tie resolution agrees almost surely with any fixed chooser. -/
def Unsold (p t : Table d) (A B : Vec d → Vec d) (j : Item d)
    (a b : Sample d) (r : Fin 3) (w : Vec d) (n : Jitter d) : Prop :=
  j ∈ available p a ∧ ∃ S T, Opt (score p t A B r w n) (available p a) (available t b) S T ∧ j ∉ S

theorem gate_reply {t u : Table d} (B : Vec d → Vec d) {b : Sample d}
    (h : ∀ i j, (realized t u).alive (compress t b) i j = 1 ↔ (i,j) ∈ available t b)
    (w : Vec d) (hw : Cube w) (i : Fin d) (j : Label d) :
    gate Prod.fst (encode B) w (available t b) (i,j) = 3 ↔
      w i ≤ (realized t u).reply B (compress t b) i := by
  have ec := group_card (realized t u) (compress t b) (available t b) h
  have e : (realized t u).EmptyInput (compress t b) ↔ available t b = ∅ := by
    unfold Block.EmptyInput
    rw [← ec,counts_empty]
  by_cases h0 : available t b = ∅
  · rw [gate,if_pos h0,Block.reply,if_pos (e.mpr h0)]
    exact iff_of_true rfl (hw i).2
  rw [gate,if_neg h0,Block.reply,if_neg (mt e.mp h0),ec]
  change (if w i ≤ B ((realized t u).rounded (compress t b)) i then (3:ℝ) else 0) = 3 ↔ _
  split_ifs with he
  · exact iff_of_true rfl he
  · exact iff_of_false (by norm_num) he

theorem unsold_iff {p t u : Table d} {A B : Vec d → Vec d} {a b : Sample d}
    (hp : OpenPrices p) (ht : OpenPrices t)
    (h : ∀ i j, (realized t u).alive (compress t b) i j = 1 ↔ (i,j) ∈ available t b)
    (r : Fin 3) (w : Vec d) (hw : Cube w) (n : Jitter d) (hn : OrdinaryNoise n)
    (i : Fin d) (j : Label d) :
    Unsold p t A B (i,j) a b r w n ↔
    (i,j) ∈ available p a ∧
      (r = 0 ∨ (r = 2 ∧ (realized t u).reply B (compress t b) i < w i)) := by
  obtain ⟨S,T,best⟩ := opt_exists (score p t A B r w n) (available p a) (available t b)
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · constructor
    · exact fun g => ⟨g.1,Or.inl rfl⟩
    · exact fun g => ⟨g.1,S,T,best,inactive_skips best (adjusted_open hp hn _ _).1⟩
  · constructor
    · rintro ⟨g,U,V,bu,hn'⟩
      exact (hn' (reads_every hp ht hn bu ▸ g)).elim
    · rintro ⟨_,c|⟨c,_⟩⟩ <;> exact absurd c (by decide)
  · have eq := gate_reply B h w hw i j
    constructor
    · rintro ⟨g,U,V,bu,hn'⟩
      refine ⟨g,Or.inr ⟨rfl,lt_of_not_ge (fun hle => ?_)⟩⟩
      exact hn' ((reads_other hp ht hn bu _).mpr ⟨g,eq.mpr hle⟩)
    · rintro ⟨g,c|⟨_,lt⟩⟩
      · exact absurd c (by decide)
      refine ⟨g,S,T,best,fun hj => ?_⟩
      exact (not_le_of_gt lt) (eq.mp ((reads_other hp ht hn best _).mp hj).2)

#print axioms opt_exists
#print axioms inactive_skips
#print axioms reads_every
#print axioms reads_other
#print axioms gate_reply
#print axioms unsold_iff
end
end Median.Continuous

