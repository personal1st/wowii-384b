import ConjectureLab.T11Ears
import Mathlib.Data.Fintype.Option

namespace ConjectureLab.Q11Structure

open Finset

variable {V : Type*} [DecidableEq V]

/-- The apex is `none`. Missing adjacencies among different base vertices
are precisely the edges of the given missing-edge graph. -/
def Missing (F : V → V → Prop) : Option V → Option V → Prop
  | some a, some b => F a b
  | _, _ => False

def ConeEdge (F : V → V → Prop) (x a : Option V) : Prop := x ≠ a ∧ ¬ Missing F x a

instance (F : V → V → Prop) [DecidableRel F] : DecidableRel (ConeEdge F) := by
  intro x a
  cases x <;> cases a <;> unfold ConeEdge Missing <;> infer_instance

noncomputable def Supports (F : V → V → Prop) (K : Finset (Option V)) : Prop := by
  classical
  exact ∀ x ∉ K, 2 ≤ (K.filter (fun a => x ≠ a ∧ ¬ Missing F x a)).card

private def Closed (F : V → V → Prop) (K : Finset (Option V)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ x, Missing F x a → Missing F x b → x ∈ K

private theorem supports_iff_closed (F : V → V → Prop) (K : Finset (Option V))
    (three : K.card = 3) : Supports F K ↔ Closed F K := by
  classical
  have partition (x : Option V) (hx : x ∉ K) :
      (K.filter (Missing F x)).card + (K.filter (fun a => x ≠ a ∧ ¬ Missing F x a)).card = 3 := by
    have same : K.filter (fun a => x ≠ a ∧ ¬ Missing F x a) =
        K.filter (fun a => ¬ Missing F x a) := by
      ext a
      by_cases h : a ∈ K
      · have ne : x ≠ a := fun eq => hx (eq ▸ h)
        simp [h, ne]
      · simp [h]
    rw [same, card_filter_add_card_filter_not, three]
  constructor
  · intro h a ha b hb ab x xa xb
    by_contra hx
    have part := partition x hx
    have enough := h x hx
    have small : (K.filter (Missing F x)).card ≤ 1 := by omega
    exact ab (card_le_one.mp small a (mem_filter.mpr ⟨ha, xa⟩) b (mem_filter.mpr ⟨hb, xb⟩))
  · intro closed x hx
    have small : (K.filter (Missing F x)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      by_contra ne
      obtain ⟨ha, xa⟩ := mem_filter.mp ha
      obtain ⟨hb, xb⟩ := mem_filter.mp hb
      exact hx (closed a ha b hb ne x xa xb)
    have part := partition x hx
    omega

def FreeTriangle (F : V → V → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F a b ∧ F a c ∧ F b c ∧
    (∀ x, F x a → F x b → x = c) ∧
    (∀ x, F x a → F x c → x = b) ∧ (∀ x, F x b → F x c → x = a)

private theorem third (F : V → V → Prop) (irr : ∀ u, ¬ F u u)
    {K : Finset (Option V)} (closed : Closed F K) {a b c : Option V}
    (shape : K = {a,b,c}) (diff : a ≠ b) :
    ∀ x, Missing F x a → Missing F x b → x = c := by
  subst K
  intro x xa xb
  have hx := closed a (by simp) b (by simp) diff x xa xb
  have loop (u : Option V) : ¬ Missing F u u := by cases u <;> simp [Missing, irr]
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | h
  · exact False.elim (loop _ xa)
  · exact False.elim (loop _ xb)
  · exact h

/-- A retained triple in the cone exists exactly when the missing graph has
a pair without a common neighbour, or a triangle sharing no edge with another triangle. -/
theorem retained_triple_iff (F : V → V → Prop) (irr : ∀ u, ¬ F u u)
    (symm : ∀ {u w}, F u w → F w u) :
    (∃ K : Finset (Option V), K.card = 3 ∧ Supports F K) ↔
    (∃ a b, a ≠ b ∧ ¬ ∃ x, F x a ∧ F x b) ∨ FreeTriangle F := by
  classical
  constructor
  · rintro ⟨K, size, support⟩
    by_cases pair : ∃ a b, a ≠ b ∧ ¬ ∃ x, F x a ∧ F x b
    · exact Or.inl pair
    right
    push Not at pair
    obtain ⟨a, b, c, ab, ac, bc, shape⟩ := card_eq_three.mp size
    have closed := (supports_iff_closed F K size).mp support
    have xy := third F irr closed shape ab
    have xz := third F irr closed (a := a) (b := c) (c := b) (by grind) ac
    have yz := third F irr closed (a := b) (b := c) (c := a) (by grind) bc
    cases a <;> cases b <;> cases c <;> simp_all only [ne_eq, not_true_eq_false,
      Option.some.injEq, Missing]
    case none.some.some b c =>
      obtain ⟨u, ub, uc⟩ := pair b c bc
      exact False.elim (by simpa [Missing] using yz (some u) ub uc)
    case some.none.some a c =>
      obtain ⟨u, ua, uc⟩ := pair a c ac
      exact False.elim (by simpa [Missing] using xz (some u) ua uc)
    case some.some.none a b =>
      obtain ⟨u, ua, ub⟩ := pair a b ab
      exact False.elim (by simpa [Missing] using xy (some u) ua ub)
    case some.some.some a b c =>
      have abOnly (u : V) (ua : F u a) (ub : F u b) : u = c :=
        Option.some.inj (xy (some u) ua ub)
      have acOnly (u : V) (ua : F u a) (uc : F u c) : u = b :=
        Option.some.inj (xz (some u) ua uc)
      have bcOnly (u : V) (ub : F u b) (uc : F u c) : u = a :=
        Option.some.inj (yz (some u) ub uc)
      obtain ⟨u, ua, ub⟩ := pair a b ab
      obtain rfl := abOnly u ua ub
      obtain ⟨w, wa, wu⟩ := pair a u ac
      obtain rfl := acOnly w wa wu
      exact ⟨a, w, u, ab, ac, bc, symm wa, symm ua, symm ub, abOnly, acOnly, bcOnly⟩
  · rintro (⟨a, b, ab, empty⟩ | ⟨a, b, c, ab, ac, bc, _, _, _, xy, xz, yz⟩)
    · let K : Finset (Option V) := {none, some a, some b}
      have size : K.card = 3 := by simp [K, ab]
      refine ⟨K, size, (supports_iff_closed F K size).mpr ?_⟩
      intro i hi j hj ij u ui uj
      cases u with
      | none => simp [K]
      | some u =>
        simp only [K, mem_insert, mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          first | contradiction | exact False.elim (empty ⟨u, ui, uj⟩) |
            exact False.elim (empty ⟨u, uj, ui⟩)
    · let K : Finset (Option V) := {some a, some b, some c}
      have size : K.card = 3 := by simp [K, ab, ac, bc]
      refine ⟨K, size, (supports_iff_closed F K size).mpr ?_⟩
      intro i hi j hj ij u ui uj
      simp only [K, mem_insert, mem_singleton] at hi hj ⊢
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        cases u <;> simp_all [Missing]

/-- In the eleven-vertex base case, a retained triple gives a nine-element
removable set in the twelve-vertex cone, in the project's usual sense. -/
theorem nine_from_three [Fintype V] (size : Fintype.card V = 11)
    (F : V → V → Prop) [DecidableRel F] (K : Finset (Option V))
    (three : K.card = 3) (h : Supports F K) :
    ∃ S : Finset (Option V), S.card = 9 ∧ T11Ears.Removable (ConeEdge F) S := by
  classical
  refine ⟨univ \ K, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_option, size, three]
  · intro x hx
    have same : ((univ.filter (ConeEdge F x)).filter (fun w => w ∉ univ \ K)) =
        K.filter (fun w => x ≠ w ∧ ¬ Missing F x w) := by
      ext a
      simp [ConeEdge, and_comm, and_left_comm]
    rw [same]
    exact h x (mem_sdiff.mp hx).2

end ConjectureLab.Q11Structure

#print axioms ConjectureLab.Q11Structure.retained_triple_iff
#print axioms ConjectureLab.Q11Structure.nine_from_three
