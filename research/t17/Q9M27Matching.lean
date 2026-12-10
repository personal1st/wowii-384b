import ConjectureLab.T11Ears

namespace ConjectureLab.Q9M27Matching

open Finset T11Ears

variable {V : Type*} [DecidableEq V]

/-- Unequal counts at the ends of an exterior matching edge give a triangle
at exactly one end. The other two vertices of that triangle lie in the base. -/
theorem matching_anchor (E : V → V → Prop) (T : Finset (Finset V)) (J : Finset V)
    (x y : V)
    (tri : ∀ t ∈ T, t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → E a b)
    (onlyX : ∀ z, E x z → z ≠ y → z ∈ J) (onlyY : ∀ z, E y z → z ≠ x → z ∈ J)
    (unequal : (T.filter (x ∈ ·)).card ≠ (T.filter (y ∈ ·)).card) :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ E a b ∧ ((E x a ∧ E x b) ∨ (E y a ∧ E y b)) := by
  classical
  have asymmetric : ∃ t ∈ T, (x ∈ t ∧ y ∉ t) ∨ (y ∈ t ∧ x ∉ t) := by
    by_contra! h
    apply unequal
    congr 1
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨ht, hx⟩
      exact ⟨ht, (h t ht).1 hx⟩
    · rintro ⟨ht, hy⟩
      exact ⟨ht, (h t ht).2 hy⟩
  obtain ⟨t, ht, h⟩ := asymmetric
  obtain ⟨size, edges⟩ := tri t ht
  have extract (u v : V) (hu : u ∈ t) (hv : v ∉ t)
      (inside : ∀ z, E u z → z ≠ v → z ∈ J) :
      ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ E a b ∧ E u a ∧ E u b := by
    have two : (t.erase u).card = 2 := by rw [card_erase_of_mem hu, size]
    obtain ⟨a, b, diff, hab⟩ := card_eq_two.mp two
    have ha : a ∈ t.erase u := by simp [hab]
    have hb : b ∈ t.erase u := by simp [hab]
    obtain ⟨au, atv⟩ := mem_erase.mp ha
    obtain ⟨bu, btv⟩ := mem_erase.mp hb
    have ea := edges u hu a atv au.symm
    have eb := edges u hu b btv bu.symm
    exact ⟨a, inside a ea (fun eq => hv (eq ▸ atv)),
      b, inside b eb (fun eq => hv (eq ▸ btv)), diff, edges a atv b btv diff, ea, eb⟩
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨a, ha, b, hb, ab, e, ea, eb⟩ := extract x y hx hy onlyX
    exact ⟨a, ha, b, hb, ab, e, Or.inl ⟨ea, eb⟩⟩
  · obtain ⟨a, ha, b, hb, ab, e, ea, eb⟩ := extract y x hy hx onlyY
    exact ⟨a, ha, b, hb, ab, e, Or.inr ⟨ea, eb⟩⟩

/-- Keep K inside the ten-vertex cone D. Each chosen exterior vertex has
two contacts in K, or one there and its surviving matching partner outside D.
Choosing one fewer exterior vertex than the size of K yields nine deletions. -/
theorem nine_from_components [Fintype V] (E : V → V → Prop) [DecidableRel E]
    (D K X : Finset V) (ten : D.card = 10) (sub : K ⊆ D) (away : Disjoint X D)
    (number : X.card + 1 = K.card)
    (inner : ∀ u ∈ D, u ∉ K → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ E u a ∧ E u b)
    (outside : ∀ u ∈ X,
      (∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ E u a ∧ E u b) ∨
      (∃ a ∈ K, ∃ v ∉ D, v ∉ X ∧ E u a ∧ E u v)) :
    ∃ S : Finset V, S.card = 9 ∧ Removable E S := by
  let S := (D \ K) ∪ X
  have split : Disjoint (D \ K) X :=
    disjoint_left.mpr (fun _ hu hx => disjoint_left.mp away hx (mem_sdiff.mp hu).1)
  have kept (a : V) (ha : a ∈ K) : a ∉ S := by
    intro hs
    rcases mem_union.mp hs with h | h
    · exact (mem_sdiff.mp h).2 ha
    · exact disjoint_left.mp away h (sub ha)
  have supports (u a b : V) (ab : a ≠ b) (ea : E u a) (eb : E u b)
      (ha : a ∉ S) (hb : b ∉ S) :
      2 ≤ ((univ.filter (E u)).filter fun w => w ∉ S).card := by
    have h : ({a,b} : Finset V) ⊆ (univ.filter (E u)).filter (fun w => w ∉ S) := by
      intro w hw
      rcases (by simpa using hw : w = a ∨ w = b) with rfl | rfl <;> simp [*]
    simpa [ab] using card_le_card h
  refine ⟨S, ?_, ?_⟩
  · dsimp [S]
    rw [card_union_of_disjoint split, card_sdiff_of_subset sub, ten]
    have h := card_le_card sub
    omega
  · intro u hu
    rcases mem_union.mp hu with h | h
    · obtain ⟨a, ha, b, hb, ab, ea, eb⟩ :=
        inner u (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
      exact supports u a b ab ea eb (kept a ha) (kept b hb)
    · rcases outside u h with ⟨a, ha, b, hb, ab, ea, eb⟩ | ⟨a, ha, v, vd, vx, ea, ev⟩
      · exact supports u a b ab ea eb (kept a ha) (kept b hb)
      · apply supports u a v (fun eq => vd (eq ▸ sub ha)) ea ev (kept a ha)
        simp [S, vd, vx]

end ConjectureLab.Q9M27Matching

#print axioms ConjectureLab.Q9M27Matching.matching_anchor
#print axioms ConjectureLab.Q9M27Matching.nine_from_components
