import ConjectureLab.T11Ears

namespace ConjectureLab.T17Q9Exterior

open Finset T11Ears

variable {V : Type*} [Fintype V] [DecidableEq V]

private def need (E : V → V → Prop) [DecidableRel E] (x : V) (B : Finset V) : ℕ :=
  2 - (B.filter (E x)).card

/-- Reserve the missing neighbours of two exterior vertices in a common
cone triple. B is the set of exterior vertices that stay. The cone then
supplies seven deletions, and the two exterior vertices supply the last two. -/
theorem nine_from_three_kept (E : V → V → Prop) [DecidableRel E]
    (C J B : Finset V) (x y : V) (distinct : x ≠ y) (size : C.card = 10)
    (jc : J ⊆ C) (bc : Disjoint B C)
    (ci : Disjoint C {x,y}) (bi : Disjoint B {x,y})
    (enough : ∀ z ∈ ({x,y} : Finset V),
      2 ≤ (J.filter (E z)).card + (B.filter (E z)).card)
    (two : (2 - (B.filter (E x)).card) + (2 - (B.filter (E y)).card) ≤ 2)
    (cover : ∀ T ⊆ J, T.card ≤ 2 → ∃ K ⊆ C, K.card = 3 ∧ T ⊆ K ∧
      ∀ v ∈ C \ K, 2 ≤ (K.filter (E v)).card) :
    ∃ s : Finset V, s.card = 9 ∧ Removable E s := by
  classical
  have choose (z : V) (hz : z ∈ ({x,y} : Finset V)) :
      ∃ A ⊆ J.filter (E z), A.card = need E z B := by
    apply exists_subset_card_eq
    have := enough z hz
    unfold need
    omega
  obtain ⟨X, xsub, xc⟩ := choose x (by simp)
  obtain ⟨Y, ysub, yc⟩ := choose y (by simp)
  have into {z : V} {A : Finset V} (h : A ⊆ J.filter (E z)) : A ⊆ J :=
    fun _ hm => (mem_filter.mp (h hm)).1
  have small : (X ∪ Y).card ≤ 2 := by
    have h := card_union_le X Y
    rw [xc, yc] at h
    exact h.trans two
  obtain ⟨K, kc, kh, tk, supports⟩ := cover (X ∪ Y) (union_subset (into xsub) (into ysub)) small
  let I : Finset V := {x,y}
  let s := (C \ K) ∪ I
  have disj : Disjoint (C \ K) I := disjoint_left.mpr
    (fun _ h hi => disjoint_left.mp ci (mem_sdiff.mp h).1 hi)
  have keepK (v : V) (hv : v ∈ K) : v ∉ s := by
    intro hd
    rcases mem_union.mp hd with h | h
    · exact (mem_sdiff.mp h).2 hv
    · exact disjoint_left.mp ci (kc hv) h
  have keepB (v : V) (hv : v ∈ B) : v ∉ s := by
    intro hd
    rcases mem_union.mp hd with h | h
    · exact disjoint_left.mp bc hv (mem_sdiff.mp h).1
    · exact disjoint_left.mp bi hv h
  have exterior (z : V) (A : Finset V) (ha : A ⊆ J.filter (E z)) (ak : A ⊆ K)
      (ac : A.card = need E z B) :
      2 ≤ ((univ.filter (E z)).filter fun u => u ∉ s).card := by
    have split : Disjoint A (B.filter (E z)) := disjoint_left.mpr
      (fun _ h hb => disjoint_left.mp bc (mem_filter.mp hb).1 (jc (into ha h)))
    have n : 2 ≤ (A ∪ B.filter (E z)).card := by
      rw [card_union_of_disjoint split, ac]
      unfold need
      omega
    apply n.trans (card_le_card ?_)
    intro u hu
    rcases mem_union.mp hu with a | b
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (ha a)).2⟩, keepK _ (ak a)⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp b).2⟩, keepB _ (mem_filter.mp b).1⟩
  refine ⟨s, ?_, ?_⟩
  · have pair : I.card = 2 := by simp [I, distinct]
    simp only [s, card_union_of_disjoint disj, card_sdiff_of_subset kc, size, kh, pair]
  · intro v hv
    rcases mem_union.mp hv with h | h
    · apply (supports v h).trans (card_le_card ?_)
      intro w hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, keepK _ (mem_filter.mp hw).1⟩
    · have eq : v = x ∨ v = y := by simpa [I] using h
      rcases eq with rfl | rfl
      · exact exterior _ X xsub (subset_union_left.trans tk) xc
      · exact exterior _ Y ysub (subset_union_right.trans tk) yc

end ConjectureLab.T17Q9Exterior

#print axioms ConjectureLab.T17Q9Exterior.nine_from_three_kept
