module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears

namespace ConjectureLab.T13Cone

open Finset T11Ears

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (E : V → V → Prop) [DecidableRel E]

/-- If k vertices are removable with witnesses inside D and no k+1 vertices
are removable in the whole graph, each vertex outside D has at most one
neighbour outside the k selected vertices. -/
public theorem outside_neighbours_le_one (loopless : ∀ v, ¬ E v v)
    (D S : Finset V) (k : ℕ) (sub : S ⊆ D) (size : S.card = k)
    (inside : ∀ v ∈ S, 2 ≤ ((D \ S).filter (E v)).card)
    (cap : ∀ T : Finset V, T.card = k + 1 → ¬ Removable E T)
    (u : V) (outside : u ∉ D) :
    ((univ.filter (E u)).filter fun w => w ∉ S).card ≤ 1 := by
  by_contra! many
  have fresh : u ∉ S := fun hu => outside (sub hu)
  apply cap (insert u S) (by rw [card_insert_of_notMem fresh, size])
  unfold Removable
  intro v hv
  rcases mem_insert.mp hv with h | vs
  · subst v
    apply (show 2 ≤ _ from many).trans (card_le_card ?_)
    intro w hw
    obtain ⟨ew, ws⟩ := mem_filter.mp hw
    have ne : w ≠ u := by
      rintro rfl
      exact loopless _ (mem_filter.mp ew).2
    exact mem_filter.mpr ⟨ew, fun h => (mem_insert.mp h).elim ne ws⟩
  · apply (inside v vs).trans (card_le_card ?_)
    intro w hw
    obtain ⟨member, edge⟩ := mem_filter.mp hw
    obtain ⟨wd, ws⟩ := mem_sdiff.mp member
    have ne : w ≠ u := fun h => outside (h ▸ wd)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, edge⟩,
      fun h => (mem_insert.mp h).elim ne ws⟩

/-- Consequently the induced graph outside D has maximum degree at most one. -/
public theorem outside_degree_le_one (D S : Finset V) (sub : S ⊆ D)
    (bound : ∀ u ∉ D, ((univ.filter (E u)).filter fun w => w ∉ S).card ≤ 1) :
    ∀ u ∉ D, ((univ.filter (E u)).filter fun w => w ∉ D).card ≤ 1 := by
  intro u outside
  apply (card_le_card ?_).trans (bound u outside)
  intro w hw
  obtain ⟨edge, wd⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨edge, fun ws => wd (sub ws)⟩

end ConjectureLab.T13Cone
