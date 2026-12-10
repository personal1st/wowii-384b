import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card

namespace ConjectureLab.T17Spectrum

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def label (ts : Finset (Finset V)) (v : V) := (ts.filter (fun t => v ∈ t)).card
def labels (ts : Finset (Finset V)) := univ.image (label ts)
def allowed (m : ℕ) := (range (m+1)).erase 0
def missing (m : ℕ) (ts : Finset (Finset V)) := allowed m \ labels ts

/-- In a graph with distinct vertex counts, summing the attained labels counts
each triangle three times. The proof applies to every finite family of triples. -/
theorem sum_labels (ts : Finset (Finset V)) (three : ∀ t ∈ ts, t.card = 3)
    (distinct : Function.Injective (label ts)) :
    (∑ k ∈ labels ts, k) = ts.card * 3 := by
  classical
  unfold labels
  rw [sum_image (fun _ _ _ _ eq => distinct eq)]
  simp only [label, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ ts, t.card := by
      apply sum_congr rfl
      intro t _
      rw [← card_filter]
      simp
    _ = ∑ _ ∈ ts, 3 := sum_congr rfl (fun t ht => three t ht)
    _ = ts.card * 3 := by simp

private theorem inventory (m : ℕ) (ts : Finset (Finset V))
    (three : ∀ t ∈ ts, t.card = 3) (distinct : Function.Injective (label ts))
    (bounded : ∀ v, 0 < label ts v ∧ label ts v ≤ m) (order : Fintype.card V = 16) :
    (missing m ts).card = (allowed m).card - 16 ∧
    (∑ k ∈ missing m ts, k) + ts.card * 3 = ∑ k ∈ allowed m, k := by
  have sub : labels ts ⊆ allowed m := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    have h := bounded v
    simp only [allowed, mem_erase, mem_range]
    omega
  have card : (labels ts).card = 16 := by
    simpa [labels, card_image_of_injective _ distinct] using order
  constructor
  · rw [missing, card_sdiff_of_subset sub, card]
  · rw [← sum_labels ts three distinct]
    exact sum_sdiff sub

theorem missing17 (ts : Finset (Finset V)) (three : ∀ t ∈ ts, t.card = 3)
    (distinct : Function.Injective (label ts)) (bounded : ∀ v, 0 < label ts v ∧ label ts v ≤ 17)
    (order : Fintype.card V = 16) :
    (missing 17 ts).card = 1 ∧
    ∀ k ∈ missing 17 ts, k = 3 ∨ k = 6 ∨ k = 9 ∨ k = 12 ∨ k = 15 := by
  obtain ⟨hc, hs⟩ := inventory 17 ts three distinct bounded order
  have c : (allowed 17).card = 17 := by decide
  have s : (∑ k ∈ allowed 17, k) = 153 := by decide
  rw [c] at hc
  rw [s] at hs
  refine ⟨hc, ?_⟩
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  intro k hk
  have hlim := (mem_sdiff.mp hk).1
  simp only [allowed, mem_erase, mem_range] at hlim
  rw [ha, mem_singleton] at hk
  rw [ha, sum_singleton] at hs
  omega

theorem missing18 (ts : Finset (Finset V)) (three : ∀ t ∈ ts, t.card = 3)
    (distinct : Function.Injective (label ts)) (bounded : ∀ v, 0 < label ts v ∧ label ts v ≤ 18)
    (order : Fintype.card V = 16) :
    (missing 18 ts).card = 2 ∧ ∀ a b : ℕ, a ≠ b → missing 18 ts = {a,b} →
      (a % 3 = 0 ∧ b % 3 = 0) ∨ (a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1) := by
  obtain ⟨hc, hs⟩ := inventory 18 ts three distinct bounded order
  have c : (allowed 18).card = 18 := by decide
  have s : (∑ k ∈ allowed 18, k) = 171 := by decide
  rw [c] at hc
  rw [s] at hs
  refine ⟨hc, ?_⟩
  intro a b h e
  rw [e] at hs
  simp [h] at hs
  omega

end ConjectureLab.T17Spectrum

#print axioms ConjectureLab.T17Spectrum.missing17
#print axioms ConjectureLab.T17Spectrum.missing18
