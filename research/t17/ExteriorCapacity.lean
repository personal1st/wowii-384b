import ConjectureLab.T11Ears
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ConjectureLab.T17Capacity

open Finset T11Ears

private theorem large_column {X K : Type*} [DecidableEq X] [DecidableEq K]
    (I : Finset X) (F : Finset K) (Q : X → K → Prop) [DecidableRel Q] (h : ℕ)
    (excess : F.card * (h-1) < ∑ x ∈ I, (F.filter (Q x)).card) :
    ∃ k ∈ F, h ≤ (I.filter (fun x => Q x k)).card := by
  classical
  by_contra! small
  have bound : (∑ k ∈ F, (I.filter (fun x => Q x k)).card) ≤ F.card * (h-1) := by
    clear excess
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha, Nat.add_mul, one_mul, Nat.add_comm _ (h-1)]
      apply Nat.add_le_add
      · have := small a (mem_insert_self _ _)
        omega
      · exact ih (fun k hk => small k (mem_insert_of_mem hk))
  simp only [card_filter] at excess bound
  rw [sum_comm] at excess
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

def Sees (E : V → V → Prop) [DecidableRel E] (x : V) (K : Finset V) : Prop :=
  2 ≤ (K.filter (E x)).card

instance (E : V → V → Prop) [DecidableRel E] (x : V) (K : Finset V) :
    Decidable (Sees E x K) := inferInstanceAs (Decidable (2 ≤ (K.filter (E x)).card))

/-- A strict excess of total support across the family of retained cone sets
produces an actual nine-deletion. B consists of permanently retained exterior
vertices, while I is the collection of exterior vertices available to delete. -/
theorem nine_of_capacity (E : V → V → Prop) [DecidableRel E] (C I B : Finset V)
    (size : C.card = 9) (ci : Disjoint C I) (bc : Disjoint B C) (bi : Disjoint B I)
    (F : Finset (Finset V)) (h : ℕ)
    (cone : ∀ K ∈ F, K ⊆ C ∧ K.card = h ∧ ∀ x ∈ C \ K, Sees E x K)
    (excess : F.card * (h-1) < ∑ x ∈ I, (F.filter (fun K => Sees E x (K ∪ B))).card) :
    ∃ s : Finset V, s.card = 9 ∧ Removable E s := by
  classical
  obtain ⟨K,hK,large⟩ := large_column I F (fun x K => Sees E x (K ∪ B)) h excess
  obtain ⟨kc,kh,inside⟩ := cone K hK
  obtain ⟨A,sub,ah⟩ := exists_subset_card_eq large
  have ai : A ⊆ I := fun x hx => (mem_filter.mp (sub hx)).1
  have disj : Disjoint (C \ K) A := disjoint_left.mpr (fun _ hx ha =>
    disjoint_left.mp ci (mem_sdiff.mp hx).1 (ai ha))
  let s := (C \ K) ∪ A
  have fixed : ∀ y ∈ K ∪ B, y ∉ s := by
    intro y hy deleted
    rcases mem_union.mp deleted with inner | outer
    · rcases mem_union.mp hy with hy | hy
      · exact (mem_sdiff.mp inner).2 hy
      · exact disjoint_left.mp bc hy (mem_sdiff.mp inner).1
    · rcases mem_union.mp hy with hy | hy
      · exact disjoint_left.mp ci (kc hy) (ai outer)
      · exact disjoint_left.mp bi hy (ai outer)
  have hle : h ≤ 9 := kh ▸ size ▸ card_le_card kc
  refine ⟨s, ?_, ?_⟩
  · dsimp [s]
    rw [card_union_of_disjoint disj, card_sdiff_of_subset kc, size, kh, ah]
    omega
  · intro x hx
    have support : Sees E x (K ∪ B) := by
      rcases mem_union.mp hx with inner | outer
      · apply (inside x inner).trans (card_le_card ?_)
        intro y hy
        exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
      · exact (mem_filter.mp (sub outer)).2
    apply support.trans (card_le_card ?_)
    intro y hy
    obtain ⟨kept,edge⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩, fixed _ kept⟩

end ConjectureLab.T17Capacity

#print axioms ConjectureLab.T17Capacity.nine_of_capacity
