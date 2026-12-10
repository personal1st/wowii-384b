import ConjectureLab.T11Ears
import ConjectureLab.T17M19BaseData
import Mathlib.Data.Fintype.Sum

namespace ConjectureLab.T17M19Base

open Finset T11Ears
set_option maxRecDepth 65536
set_option maxHeartbeats 400000000

abbrev Edge (n : ℕ) (p : Entry) (x y : Fin n) : Prop :=
  p.1.testBit (n*x.val+y.val) = true

def deletion (n : ℕ) (p : Entry) : Finset (Fin n) :=
  univ.filter (fun x => p.2.1.testBit x.val = true)

private def valid (n : ℕ) (p : Entry) : Bool :=
  decide ((deletion n p).card = p.2.2 ∧ ∀ x ∈ deletion n p,
    2 ≤ ((univ.filter (Edge n p x)).filter (fun y => y ∉ deletion n p)).card)

def allCones := cones17 ++ cones18 ++ cones

private theorem cones17_valid : cones17.all (valid 9) = true := by decide +kernel
private theorem cones18_valid : cones18.all (valid 9) = true := by decide +kernel
private theorem cones_valid : cones.all (valid 9) = true := by decide +kernel
private theorem all_cones_valid : allCones.all (valid 9) = true := by
  simp [allCones, List.all_append, cones17_valid, cones18_valid, cones_valid]
private theorem exteriors_valid : exteriors.all (valid 7) = true := by decide +kernel

theorem catalogue_sizes :
    cones17.length = 786 ∧ cones18.length = 485 ∧ cones.length = 249 ∧ exteriors.length = 1044 ∧
    cones17.countP (fun p => p.2.2 == 6) = 772 ∧ cones17.countP (fun p => p.2.2 == 7) = 14 ∧
    cones18.countP (fun p => p.2.2 == 6) = 465 ∧ cones18.countP (fun p => p.2.2 == 7) = 20 ∧
    cones.countP (fun p => p.2.2 == 6) = 227 ∧
    cones.countP (fun p => p.2.2 == 7) = 22 ∧
    exteriors.countP (fun p => decide (3 ≤ p.2.2)) = 906 ∧
    exteriors.countP (fun p => decide (2 ≤ p.2.2)) = 1016 ∧
    227 * 906 + 22 * 1016 = 228014 := by decide +kernel

/-- Count the actual catalogue pairs whose two recorded deletions add to nine or more. -/
def coveredPairs (rows : List Entry) := (rows.map fun c =>
  exteriors.countP (fun w => decide (9 ≤ c.2.2 + w.2.2))).sum

private theorem count_by_cone (rows : List Entry)
    (kinds : ∀ c ∈ rows, c.2.2 = 6 ∨ c.2.2 = 7) :
    coveredPairs rows = (rows.map fun c => if c.2.2 = 6 then 906 else 1016).sum := by
  have n6 : exteriors.countP (fun w => decide (9 ≤ 6 + w.2.2)) = 906 := by decide +kernel
  have n7 : exteriors.countP (fun w => decide (9 ≤ 7 + w.2.2)) = 1016 := by decide +kernel
  have byCone : ∀ c ∈ rows,
      exteriors.countP (fun w => decide (9 ≤ c.2.2 + w.2.2)) =
        (if c.2.2 = 6 then 906 else 1016) := by
    intro c hc
    rcases kinds c hc with h | h
    · simpa [h] using n6
    · simpa [h] using n7
  unfold coveredPairs
  rw [List.map_congr_left byCone]

theorem coveredPairs_eq :
    coveredPairs cones17 = 713656 ∧ coveredPairs cones18 = 441610 ∧ coveredPairs cones = 228014 := by
  rw [count_by_cone cones17 (by decide +kernel), count_by_cone cones18 (by decide +kernel),
      count_by_cone cones (by decide +kernel)]
  decide +kernel

private theorem lift_at {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : A → A → Prop) [DecidableRel E] (F : B → B → Prop) [DecidableRel F]
    (s : Finset A) (t : Finset B) (f : A → B) (inj : Function.Injective f)
    (edges : ∀ x y, E x y → F (f x) (f y)) (outside : ∀ y, f y ∈ t → y ∈ s)
    (hs : Removable E s) (x : A) (hx : x ∈ s) :
    2 ≤ ((univ.filter (F (f x))).filter (fun y => y ∉ t)).card := by
  obtain ⟨a, ha, b, hb, different⟩ := one_lt_card.mp (hs x hx)
  have kept : ∀ y ∈ (univ.filter (E x)).filter (fun z => z ∉ s),
      f y ∈ (univ.filter (F (f x))).filter (fun z => z ∉ t) := by
    intro y hy
    obtain ⟨edge, keep⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, edges x y (mem_filter.mp edge).2⟩,
      fun inside => keep (outside y inside)⟩
  exact one_lt_card.mpr ⟨f a, kept a ha, f b, kept b hb, fun e => different (inj e)⟩

/-- Any choice of cross edges preserves each catalogue deletion witness. -/
theorem nine_in_extension (c w : Entry) (hc : c ∈ allCones) (hw : w ∈ exteriors)
    (size : 9 ≤ c.2.2 + w.2.2)
    (E : (Fin 9 ⊕ Fin 7) → (Fin 9 ⊕ Fin 7) → Prop) [DecidableRel E]
    (left : ∀ x y, Edge 9 c x y → E (.inl x) (.inl y))
    (right : ∀ x y, Edge 7 w x y → E (.inr x) (.inr y)) :
    ∃ s, s.card = 9 ∧ Removable E s := by
  have vC := of_decide_eq_true (show valid 9 c = true from List.all_eq_true.mp all_cones_valid c hc)
  have vW := of_decide_eq_true (show valid 7 w = true from List.all_eq_true.mp exteriors_valid w hw)
  let both := (deletion 9 c).disjSum (deletion 7 w)
  have large : 9 ≤ both.card := by simpa only [both, card_disjSum, vC.1, vW.1] using size
  have removable : Removable E both := by
    intro v hv
    cases v with
    | inl x =>
      exact lift_at _ E (deletion 9 c) both Sum.inl Sum.inl_injective left
        (fun _ h => inl_mem_disjSum.mp h) vC.2 x (inl_mem_disjSum.mp hv)
    | inr x =>
      exact lift_at _ E (deletion 7 w) both Sum.inr Sum.inr_injective right
        (fun _ h => inr_mem_disjSum.mp h) vW.2 x (inr_mem_disjSum.mp hv)
  obtain ⟨s, sub, card⟩ := exists_subset_card_eq large
  refine ⟨s, card, ?_⟩
  intro x hx
  apply (removable x (sub hx)).trans (card_le_card ?_)
  intro y hy
  obtain ⟨edge, keep⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨edge, fun inside => keep (sub inside)⟩

end ConjectureLab.T17M19Base

#print axioms ConjectureLab.T17M19Base.catalogue_sizes
#print axioms ConjectureLab.T17M19Base.coveredPairs_eq
#print axioms ConjectureLab.T17M19Base.nine_in_extension
