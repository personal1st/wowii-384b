module

public import ConjectureLab.CutWitness
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset

namespace ConjectureLab.T11Ears

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex of the selected set has two neighbours outside it. -/
public def Removable (E : V → V → Prop) [DecidableRel E] (S : Finset V) : Prop :=
  ∀ v ∈ S, 2 ≤ ((univ.filter (E v)).filter fun w => w ∉ S).card

/-- In a simple graph, the triangles at v correspond to adjacent unordered pairs
of neighbours of v. Each pair below is a two-element finset. -/
public def trianglesAt (E : V → V → Prop) [DecidableRel E] (v : V) : ℕ :=
  (((univ.filter (E v)).powersetCard 2).filter
    fun pair => ∀ a ∈ pair, ∀ b ∈ pair, a ≠ b → E a b).card

/-- A vertex of degree below three contributes only zero or one triangle.
At least half the high vertices are simultaneously removable by a maximum cut. -/
public theorem high_count_bounds (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (k : ℕ) (cap : ∀ S, Removable E S → S.card ≤ k) :
    let H := univ.filter fun v => 3 ≤ (univ.filter (E v)).card
    (univ.image (trianglesAt E)).card ≤ H.card + 2 ∧ H.card ≤ 2 * k := by
  let H := univ.filter fun v => 3 ≤ (univ.filter (E v)).card
  change (univ.image (trianglesAt E)).card ≤ H.card + 2 ∧ H.card ≤ 2 * k
  have covers : univ.image (trianglesAt E) ⊆ H.image (trianglesAt E) ∪ {0, 1} := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := mem_image.mp ha
    by_cases vh : v ∈ H
    · exact mem_union_left _ (mem_image_of_mem _ vh)
    · have deg : (univ.filter (E v)).card < 3 := by simpa [H] using vh
      have small : trianglesAt E v ≤ ((univ.filter (E v)).card).choose 2 := by
        unfold trianglesAt
        rw [← card_powersetCard]
        exact card_le_card (filter_subset _ _)
      have cases : (univ.filter (E v)).card = 0 ∨ (univ.filter (E v)).card = 1 ∨
          (univ.filter (E v)).card = 2 := by omega
      apply mem_union_right
      simp only [mem_insert, mem_singleton]
      rcases cases with d | d | d <;> rw [d] at small <;> simp at small <;> omega
  have distinct := card_le_card covers
  have bound := card_union_le (H.image (trianglesAt E)) ({0, 1} : Finset ℕ)
  have img : (H.image (trianglesAt E)).card ≤ H.card := card_image_le
  have two : ({0, 1} : Finset ℕ).card = 2 := by decide
  obtain ⟨S, _, enough, good⟩ := CutWitness.removable_high_vertices E symm loopless
  have maximum := cap S good
  change H.card ≤ 2 * S.card at enough
  omega

/-- With eleven distinct triangle counts, failure to remove six vertices forces
exactly nine or ten vertices of degree at least three. -/
public theorem t11_high_count (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (eleven : (univ.image (trianglesAt E)).card = 11)
    (cap : ∀ S, Removable E S → S.card ≤ 5) :
    let H := univ.filter fun v => 3 ≤ (univ.filter (E v)).card
    H.card = 9 ∨ H.card = 10 := by
  have bounds := high_count_bounds E symm loopless 5 cap
  dsimp only at bounds ⊢
  omega

/-- With thirteen distinct triangle counts, failure to remove seven vertices
forces exactly eleven or twelve vertices of degree at least three. -/
public theorem t13_high_count (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (thirteen : (univ.image (trianglesAt E)).card = 13)
    (cap : ∀ S, Removable E S → S.card ≤ 6) :
    let H := univ.filter fun v => 3 ≤ (univ.filter (E v)).card
    H.card = 11 ∨ H.card = 12 := by
  have bounds := high_count_bounds E symm loopless 6 cap
  dsimp only at bounds ⊢
  omega

/-- With fifteen distinct triangle counts, failure to remove eight vertices
forces exactly thirteen or fourteen vertices of degree at least three. -/
public theorem t15_high_count (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (fifteen : (univ.image (trianglesAt E)).card = 15)
    (cap : ∀ S, Removable E S → S.card ≤ 7) :
    let H := univ.filter fun v => 3 ≤ (univ.filter (E v)).card
    H.card = 13 ∨ H.card = 14 := by
  have bounds := high_count_bounds E symm loopless 7 cap
  dsimp only at bounds ⊢
  omega

/-- Vertices of the high set touched by the selected ears. -/
public def touched (E : V → V → Prop) [DecidableRel E] (B H : Finset V) : Finset V :=
  B.biUnion fun v => H.filter (E v)

/-- If every removable set has size at most k, an independent set B of vertices of
degree at least two uses two units per vertex, less the distinct high endpoints it touches. -/
public theorem ear_budget (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (B H : Finset V) (apart : Disjoint B H)
    (indep : ∀ v ∈ B, ∀ w ∈ B, ¬ E v w)
    (earDegree : ∀ v ∈ B, 2 ≤ (univ.filter (E v)).card)
    (highDegree : ∀ v ∈ H, 3 ≤ (univ.filter (E v)).card)
    (k : ℕ) (cap : ∀ S, Removable E S → S.card ≤ k) :
    B.card ≤ k ∧ 2 * B.card + H.card ≤ 2 * k + (touched E B H).card := by
  let P := B.biUnion fun v => univ.filter (E v)
  have inP (v w : V) (vb : v ∈ B) (edge : E v w) : w ∈ P :=
    mem_biUnion.mpr ⟨v, vb, mem_filter.mpr ⟨mem_univ _, edge⟩⟩
  have BP : Disjoint B P := by
    refine disjoint_left.mpr fun w wb wp => ?_
    obtain ⟨v, vb, vw⟩ := mem_biUnion.mp wp
    exact indep v vb w wb (mem_filter.mp vw).2
  have free : Disjoint (H \ P) (B ∪ P) := by
    refine disjoint_left.mpr fun v vh hv => ?_
    obtain ⟨hh, hp⟩ := mem_sdiff.mp vh
    exact (mem_union.mp hv).elim (fun hb => disjoint_left.mp apart hb hh) hp
  have witnesses (v : V) (vb : v ∈ B) : 2 ≤ (P.filter (E v)).card := by
    apply (earDegree v vb).trans (card_le_card ?_)
    exact fun w hw => mem_filter.mpr ⟨inP v w vb (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩
  have degree (v : V) (vf : v ∈ H \ P) : 3 ≤ (univ.filter fun w => E v w ∧ w ∉ B).card := by
    obtain ⟨vh, vp⟩ := mem_sdiff.mp vf
    apply (highDegree v vh).trans (card_le_card ?_)
    intro w hw
    have vw := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _, vw, fun wb => vp (inP w v wb ((symm v w).mp vw))⟩
  obtain ⟨S, sub, size, good⟩ :=
    CutWitness.extend_seed E symm loopless B P (H \ P) BP free witnesses degree
  have bs : Disjoint B S := by
    exact disjoint_left.mpr fun v vb vs => disjoint_left.mp apart vb (mem_sdiff.mp (sub vs)).1
  have total := cap (B ∪ S) good
  rw [card_union_of_disjoint bs] at total
  have supports : H ∩ P = touched E B H := by
    ext w
    simp only [P, touched, mem_inter, mem_biUnion, mem_filter, mem_univ, true_and]
    grind
  have partition := card_sdiff_add_card_inter H P
  rw [supports] at partition
  omega

omit [Fintype V] in
/-- If Q contains one chosen vertex per pendant triangle, each of these ears
touches at most one high vertex. All other ears touch at most two. -/
public theorem distinct_endpoints (E : V → V → Prop) [DecidableRel E]
    (B H Q : Finset V) (subset : Q ⊆ B)
    (ordinary : ∀ v ∈ B, (H.filter (E v)).card ≤ 2)
    (pendant : ∀ v ∈ Q, (H.filter (E v)).card ≤ 1) :
    (touched E B H).card + Q.card ≤ 2 * B.card := by
  induction B using Finset.induction_on generalizing Q with
  | empty =>
    have eq : Q = ∅ := subset_empty.mp subset
    simp [eq, touched]
  | @insert v B fresh ih =>
    have prev : Q.erase v ⊆ B := by
      intro w hw
      exact (mem_insert.mp (subset (mem_erase.mp hw).2)).resolve_left (mem_erase.mp hw).1
    have previous := ih (Q.erase v) prev
      (fun w hw => ordinary w (mem_insert_of_mem hw))
      (fun w hw => pendant w (mem_erase.mp hw).2)
    have bound := card_union_le (H.filter (E v)) (touched E B H)
    rw [touched, biUnion_insert, ← touched, card_insert_of_notMem fresh]
    by_cases vq : v ∈ Q
    · have small := pendant v vq
      have erased := card_erase_add_one vq
      omega
    · simp only [erase_eq_of_notMem vq] at previous
      have small := ordinary v (mem_insert_self _ _)
      omega

/-- In a reduced graph of odd diversity 2k+1, h counts the high vertices, e the
selected ears, p their pendant partners, and u their distinct high endpoints. -/
public theorem odd_ear_sizes (k h e p u n : ℕ) (lower : 2*k-1 ≤ h) (ears : e ≤ k)
    (budget : 2 * e + h ≤ 2*k + u) (ends : u + p ≤ 2 * e)
    (order : n ≤ h + e + p + 1) :
    (h = 2*k-1 ∨ h = 2*k) ∧ p ≤ 1 ∧ (h = 2*k → p = 0 ∧ u = 2 * e) ∧
      (p = 1 → h = 2*k-1 ∧ u + 1 = 2 * e) ∧ n ≤ 3*k+1 := by
  omega

/-- Size bounds for the t=11 high-core search. -/
public theorem t11_sizes (h e p u n : ℕ) (lower : 9 ≤ h) (ears : e ≤ 5)
    (budget : 2 * e + h ≤ 10 + u) (ends : u + p ≤ 2 * e)
    (order : n ≤ h + e + p + 1) :
    (h = 9 ∨ h = 10) ∧ p ≤ 1 ∧ (h = 10 → p = 0 ∧ u = 2 * e) ∧
      (p = 1 → h = 9 ∧ u + 1 = 2 * e) ∧ n ≤ 16 :=
  odd_ear_sizes 5 h e p u n lower ears budget ends order

/-- Size bounds for the t=13 high-core search. -/
public theorem t13_sizes (h e p u n : ℕ) (lower : 11 ≤ h) (ears : e ≤ 6)
    (budget : 2 * e + h ≤ 12 + u) (ends : u + p ≤ 2 * e)
    (order : n ≤ h + e + p + 1) :
    (h = 11 ∨ h = 12) ∧ p ≤ 1 ∧ (h = 12 → p = 0 ∧ u = 2 * e) ∧
      (p = 1 → h = 11 ∧ u + 1 = 2 * e) ∧ n ≤ 19 :=
  odd_ear_sizes 6 h e p u n lower ears budget ends order

/-- Size bounds for the t=15 high-core search. -/
public theorem t15_sizes (h e p u n : ℕ) (lower : 13 ≤ h) (ears : e ≤ 7)
    (budget : 2 * e + h ≤ 14 + u) (ends : u + p ≤ 2 * e)
    (order : n ≤ h + e + p + 1) :
    (h = 13 ∨ h = 14) ∧ p ≤ 1 ∧ (h = 14 → p = 0 ∧ u = 2 * e) ∧
      (p = 1 → h = 13 ∧ u + 1 = 2 * e) ∧ n ≤ 22 :=
  odd_ear_sizes 7 h e p u n lower ears budget ends order

end ConjectureLab.T11Ears
