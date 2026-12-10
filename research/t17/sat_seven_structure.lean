import ConjectureLab.T11Ears

namespace ConjectureLab.T17Seven

open Finset T11Ears

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (E : V → V → Prop) [DecidableRel E]

def outsideNeighbours (B : Finset V) (u : V) : Finset V :=
  (univ.filter (E u)).filter fun w => w ∉ B

/-- A seven-vertex deletion internally witnessed in D can be enlarged by two
outside vertices if each still sees two neighbours after losing the other. -/
theorem nine_of_two (loopless : ∀ v, ¬ E v v) (B D : Finset V) (sub : B ⊆ D)
    (size : B.card = 7)
    (inside : ∀ b ∈ B, 2 ≤ ((D \ B).filter (E b)).card)
    {u v : V} (hu : u ∉ D) (hv : v ∉ D) (ne : u ≠ v)
    (nu : 2 ≤ ((outsideNeighbours E B u).erase v).card)
    (nv : 2 ≤ ((outsideNeighbours E B v).erase u).card) :
    ∃ T : Finset V, T.card = 9 ∧ Removable E T := by
  refine ⟨insert u (insert v B), ?_, ?_⟩
  · have ub : u ∉ B := fun h => hu (sub h)
    have vb : v ∉ B := fun h => hv (sub h)
    simp [ne, ub, vb, size]
  · intro w hw
    rcases mem_insert.mp hw with wu | hw
    · subst w
      apply nu.trans (card_le_card ?_)
      intro t ht
      obtain ⟨tv, h⟩ := mem_erase.mp ht
      obtain ⟨adj, tb⟩ := mem_filter.mp h
      have tu : t ≠ u := by
        rintro rfl
        exact loopless _ (mem_filter.mp adj).2
      exact mem_filter.mpr ⟨adj, by simpa [tu, tv] using tb⟩
    rcases mem_insert.mp hw with wv | wb
    · subst w
      apply nv.trans (card_le_card ?_)
      intro t ht
      obtain ⟨tu, h⟩ := mem_erase.mp ht
      obtain ⟨adj, tb⟩ := mem_filter.mp h
      have tv : t ≠ v := by
        rintro rfl
        exact loopless _ (mem_filter.mp adj).2
      exact mem_filter.mpr ⟨adj, by simpa [tu, tv] using tb⟩
    · apply (inside w wb).trans (card_le_card ?_)
      intro t ht
      obtain ⟨h, edge⟩ := mem_filter.mp ht
      obtain ⟨td, tb⟩ := mem_sdiff.mp h
      have tu : t ≠ u := fun h => hu (h ▸ td)
      have tv : t ≠ v := fun h => hv (h ▸ td)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, edge⟩, by simpa [tu, tv] using tb⟩

omit [Fintype V] in
private theorem two_left (S : Finset V) (v : V) (h : 3 ≤ S.card) : 2 ≤ (S.erase v).card := by
  by_cases m : v ∈ S
  · rw [card_erase_of_mem m]
    omega
  · rw [erase_eq_of_notMem m]
    omega

/-- The exterior vertices of residual degree at least two are pairwise
adjacent. Two of them cannot both have residual degree at least three. -/
theorem exceptional_pair (symm : ∀ a b, E a b ↔ E b a) (loopless : ∀ a, ¬ E a a)
    (B D : Finset V) (sub : B ⊆ D) (size : B.card = 7)
    (inside : ∀ b ∈ B, 2 ≤ ((D \ B).filter (E b)).card)
    (cap : ∀ T : Finset V, T.card = 9 → ¬ Removable E T)
    {u v : V} (hu : u ∉ D) (hv : v ∉ D) (ne : u ≠ v)
    (nu : 2 ≤ (outsideNeighbours E B u).card) (nv : 2 ≤ (outsideNeighbours E B v).card) :
    E u v ∧ ¬ (3 ≤ (outsideNeighbours E B u).card ∧ 3 ≤ (outsideNeighbours E B v).card) := by
  have forbidden (a : 2 ≤ ((outsideNeighbours E B u).erase v).card)
      (b : 2 ≤ ((outsideNeighbours E B v).erase u).card) : False := by
    obtain ⟨T, sz, good⟩ := nine_of_two E loopless B D sub size inside hu hv ne a b
    exact cap T sz good
  constructor
  · by_contra h
    have au : v ∉ outsideNeighbours E B u := fun m => h (mem_filter.mp (mem_filter.mp m).1).2
    have av : u ∉ outsideNeighbours E B v := fun m =>
      h ((symm _ _).mpr (mem_filter.mp (mem_filter.mp m).1).2)
    exact forbidden (by simpa [erase_eq_of_notMem au] using nu)
      (by simpa [erase_eq_of_notMem av] using nv)
  · rintro ⟨a, b⟩
    exact forbidden (two_left _ _ a) (two_left _ _ b)

theorem exceptional_card_le_three (B H : Finset V) (outside : ∀ w ∈ H, w ∉ B)
    (pairs : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → E u v ∧
      ¬ (3 ≤ (outsideNeighbours E B u).card ∧ 3 ≤ (outsideNeighbours E B v).card)) :
    H.card ≤ 3 := by
  by_contra! many
  have three (u : V) (hu : u ∈ H) : 3 ≤ (outsideNeighbours E B u).card := by
    have sub : H.erase u ⊆ outsideNeighbours E B u := by
      intro w hw
      obtain ⟨wu, wh⟩ := mem_erase.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (pairs u hu w wh wu.symm).1⟩, outside w wh⟩
    have stronger := card_le_card sub
    rw [card_erase_of_mem hu] at stronger
    omega
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp (show 1 < H.card by omega)
  exact (pairs u hu v hv uv).2 ⟨three u hu, three v hv⟩

end ConjectureLab.T17Seven
