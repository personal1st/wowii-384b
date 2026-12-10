import Mathlib.Data.Finset.Card

namespace ConjectureLab.T17Q9M30

open Finset

variable {V : Type*} [DecidableEq V]

/-- The apex is adjacent to every base vertex. In the base we complement F. -/
def ConeEdge (F : V → V → Prop) : Option V → Option V → Prop
  | none, none => False
  | none, some _ | some _, none => True
  | some a, some b => a ≠ b ∧ ¬ F a b

def Supports (E : Option V → Option V → Prop) (K : Finset (Option V)) : Prop :=
  ∀ x ∉ K, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ E x a ∧ E x b

/-- In a square-free missing-edge graph whose triangles are isolated components,
any two base points extend to a triple supporting all the other cone points. -/
theorem pair_in_triple (F : V → V → Prop) (loopless : ∀ x, ¬ F x x)
    (noSquare : ∀ {p q z x}, p ≠ q → F z p → F z q → F x p → F x q → x = z)
    (triClosed : ∀ {x z p q}, F x z → F z p → F x p → F z q → q = x ∨ q = p)
    {p q : V} (different : p ≠ q) :
    ∃ K : Finset (Option V), K.card = 3 ∧ some p ∈ K ∧ some q ∈ K ∧ Supports (ConeEdge F) K := by
  classical
  by_cases common : ∃ z, F z p ∧ F z q
  · obtain ⟨z, zp, zq⟩ := common
    have nzp : z ≠ p := fun h => loopless p (h ▸ zp)
    have nzq : z ≠ q := fun h => loopless q (h ▸ zq)
    let K : Finset (Option V) := {some p, some q, some z}
    have mp : some p ∈ K := by simp [K]
    have mq : some q ∈ K := by simp [K]
    have mz : some z ∈ K := by simp [K]
    refine ⟨K, by simp [K, different, nzp.symm, nzq.symm], mp, mq, ?_⟩
    intro x outside
    cases x with
    | none => exact ⟨some p, mp, some q, mq, by simpa using different, trivial, trivial⟩
    | some x =>
      have xp : x ≠ p := fun h => outside (h ▸ mp)
      have xq : x ≠ q := fun h => outside (h ▸ mq)
      have xz : x ≠ z := fun h => outside (h ▸ mz)
      by_cases hxz : F x z
      · have np : ¬ F x p := fun h => (triClosed hxz zp h zq).elim xq.symm different.symm
        have nq : ¬ F x q := fun h => (triClosed hxz zq h zp).elim xp.symm different
        exact ⟨some p, mp, some q, mq, by simpa using different, ⟨xp, np⟩, ⟨xq, nq⟩⟩
      · by_cases hxp : F x p
        · have nq : ¬ F x q := fun h => xz (noSquare different zp zq hxp h)
          exact ⟨some q, mq, some z, mz, by simpa using nzq.symm, ⟨xq, nq⟩, ⟨xz, hxz⟩⟩
        · exact ⟨some p, mp, some z, mz, by simpa using nzp.symm, ⟨xp, hxp⟩, ⟨xz, hxz⟩⟩
  · let K : Finset (Option V) := {some p, some q, none}
    have mp : some p ∈ K := by simp [K]
    have mq : some q ∈ K := by simp [K]
    have ma : none ∈ K := by simp [K]
    refine ⟨K, by simp [K, different], mp, mq, ?_⟩
    intro x outside
    cases x with
    | none => exact False.elim (outside ma)
    | some x =>
      have xp : x ≠ p := fun h => outside (h ▸ mp)
      have xq : x ≠ q := fun h => outside (h ▸ mq)
      by_cases hxp : F x p
      · have nq : ¬ F x q := fun h => common ⟨x, hxp, h⟩
        exact ⟨none, ma, some q, mq, by simp, trivial, ⟨xq, nq⟩⟩
      · exact ⟨none, ma, some p, mp, by simp, trivial, ⟨xp, hxp⟩⟩

end ConjectureLab.T17Q9M30

#print axioms ConjectureLab.T17Q9M30.pair_in_triple
