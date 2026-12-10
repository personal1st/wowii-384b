import Mathlib.Data.Finset.Card

namespace ConjectureLab.Q9M28Exterior

open Finset

variable {V : Type*} [DecidableEq V]

/-- Every vertex of the ten-point cone outside `H` has two witnesses in `H`. -/
def Supports (E : V → V → Prop) (D H : Finset V) : Prop :=
  H ⊆ D ∧ H.card = 3 ∧
    ∀ u ∈ D, u ∉ H → ∃ p ∈ H, ∃ q ∈ H, p ≠ q ∧ E u p ∧ E u q

def Fits (E : V → V → Prop) (D : Finset V) (a b : V) : Prop :=
  ∃ H, Supports E D H ∧ a ∈ H ∧ b ∈ H

def NineDeletable (E : V → V → Prop) : Prop :=
  ∃ S : Finset V, S.card = 9 ∧
    ∀ u ∈ S, ∃ p ∉ S, ∃ q ∉ S, p ≠ q ∧ E u p ∧ E u q

/-- Delete two leaves with a retained common hub and one contact each in `H`. -/
theorem delete_exterior_pair {E : V → V → Prop} {D H : Finset V} {x y hub a b : V}
    (size : D.card = 10) (support : Supports E D H)
    (hx : x ∉ D) (hy : y ∉ D) (hh : hub ∉ D) (xy : x ≠ y)
    (xh : x ≠ hub) (yh : y ≠ hub) (ex : E x hub) (ey : E y hub)
    (ha : a ∈ H) (hb : b ∈ H) (ea : E x a) (eb : E y b) : NineDeletable E := by
  obtain ⟨sub, triple, inner⟩ := support
  let S := insert x (insert y (D \ H))
  have inS (u : V) : u ∈ S ↔ u = x ∨ u = y ∨ u ∈ D ∧ u ∉ H := by simp [S]
  have keep {u : V} (mem : u ∈ H) : u ∉ S := by
    intro hus
    rcases (inS u).mp hus with rfl | rfl | ⟨_, h⟩
    · exact hx (sub mem)
    · exact hy (sub mem)
    · exact h mem
  have hubKept : hub ∉ S := by simp [inS, xh.symm, yh.symm, hh]
  have core : (D \ H).card = 7 := by rw [card_sdiff_of_subset sub, size, triple]
  refine ⟨S, ?_, ?_⟩
  · simp [S, card_insert_of_notMem, xy, hx, hy, core]
  · intro u hu
    rcases (inS u).mp hu with rfl | rfl | ⟨hd, hout⟩
    · exact ⟨hub, hubKept, a, keep ha, fun e => hh (e ▸ sub ha), ex, ea⟩
    · exact ⟨hub, hubKept, b, keep hb, fun e => hh (e ▸ sub hb), ey, eb⟩
    · obtain ⟨p, hp, q, hq, diff, ep, eq⟩ := inner u hd hout
      exact ⟨p, keep hp, q, keep hq, diff, ep, eq⟩

/-- Three exterior leaves yield nine deletions if all individual contacts fit
and the graph of non-fitting pairs on the base is triangle-free. -/
theorem three_leaves {E : V → V → Prop} {J D : Finset V} (size : D.card = 10)
    (covered : ∀ p ∈ J, Fits E D p p)
    (noBadTriangle : ∀ p ∈ J, ∀ q ∈ J, ∀ r ∈ J, p ≠ q → p ≠ r → q ≠ r →
        ¬ (¬ Fits E D p q ∧ ¬ Fits E D p r ∧ ¬ Fits E D q r))
    (leaf contact : Fin 3 → V) (distinct : Function.Injective leaf) (hub : V)
    (hubOut : hub ∉ D) (leafOut : ∀ i, leaf i ∉ D) (offHub : ∀ i, leaf i ≠ hub)
    (inBase : ∀ i, contact i ∈ J) (hubEdge : ∀ i, E (leaf i) hub)
    (baseEdge : ∀ i, E (leaf i) (contact i)) : NineDeletable E := by
  classical
  have choosePair (i j : Fin 3) (different : i ≠ j)
      (fits : Fits E D (contact i) (contact j)) : NineDeletable E := by
    obtain ⟨H, support, ha, hb⟩ := fits
    exact delete_exterior_pair size support (leafOut i) (leafOut j) hubOut
      (fun e => different (distinct e)) (offHub i) (offHub j) (hubEdge i) (hubEdge j)
      ha hb (baseEdge i) (baseEdge j)
  by_contra impossible
  have avoid (i j : Fin 3) (h : i ≠ j) : ¬ Fits E D (contact i) (contact j) :=
    fun fits => impossible (choosePair i j h fits)
  have differentContacts : Function.Injective contact := by
    intro i j eq
    by_contra different
    exact avoid i j different (eq ▸ covered (contact j) (inBase j))
  exact noBadTriangle _ (inBase 0) _ (inBase 1) _ (inBase 2)
    (differentContacts.ne (by decide)) (differentContacts.ne (by decide))
    (differentContacts.ne (by decide))
    ⟨avoid 0 1 (by decide), avoid 0 2 (by decide), avoid 1 2 (by decide)⟩

end ConjectureLab.Q9M28Exterior

#print axioms ConjectureLab.Q9M28Exterior.delete_exterior_pair
#print axioms ConjectureLab.Q9M28Exterior.three_leaves
