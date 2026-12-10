module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

namespace ConjectureLab.CutWitness

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The score counts both orientations of every crossing edge. -/
private def weight (E : V → V → Prop) [DecidableRel E] (c : V → Bool) (v w : V) : Nat :=
  if E v w ∧ c v ≠ c w then 1 else 0

private def score (f : V → V → Nat) := ∑ v, ∑ w, f v w

private theorem separate_vertex (f : V → V → Nat) (symm : ∀ v w, f v w = f w v)
    (x : V) (diag : f x x = 0) :
    score f = (∑ v ∈ univ.erase x, ∑ w ∈ univ.erase x, f v w) + 2 * (∑ w, f x w) := by
  have row (v : V) : (∑ w, f v w) = (∑ w ∈ univ.erase x, f v w) + f v x :=
    (sum_erase_add _ _ (mem_univ x)).symm
  have col : (∑ w ∈ univ.erase x, f w x) = ∑ w, f x w := by
    calc
      _ = ∑ w ∈ univ.erase x, f x w := sum_congr rfl (fun w _ => symm w x)
      _ = _ := by simpa [diag] using (row x).symm
  unfold score
  rw [← sum_erase_add univ (fun v => ∑ w, f v w) (mem_univ x)]
  rw [sum_congr rfl (fun v (_ : v ∈ univ.erase x) => row v), sum_add_distrib, col]
  omega

/-- A precolouring can be extended to a cut that is locally optimal at every free vertex. -/
public theorem balanced_extending (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (fixed : Finset V) (initial : V → Bool) :
    ∃ c : V → Bool, (∀ v ∈ fixed, c v = initial v) ∧ ∀ v ∉ fixed,
      (univ.filter fun w => E v w ∧ c v = c w).card ≤
      (univ.filter fun w => E v w ∧ c v ≠ c w).card := by
  classical
  let extensions := univ.filter fun d : V → Bool => ∀ v ∈ fixed, d v = initial v
  have init_mem : initial ∈ extensions := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
  obtain ⟨c, admissible, best⟩ := exists_max_image extensions
    (fun d => score (weight E d)) ⟨initial, init_mem⟩
  have fixed_eq := (mem_filter.mp admissible).2
  refine ⟨c, fixed_eq, fun x free => ?_⟩
  let flip (v : V) := if v = x then !(c x) else c v
  have still_extends : flip ∈ extensions := by
    refine mem_filter.mpr ⟨mem_univ _, fun y hy => ?_⟩
    have hne : y ≠ x := fun h => free (h ▸ hy)
    simpa [flip, hne] using fixed_eq y hy
  have optimum := best flip still_extends
  have cut (d : V → Bool) := separate_vertex (weight E d)
    (fun v w => by simp only [weight, symm v w, ne_comm (a := d v) (b := d w)]) x
    (by simp [weight])
  have rest : (∑ v ∈ univ.erase x, ∑ w ∈ univ.erase x, weight E flip v w) =
      ∑ v ∈ univ.erase x, ∑ w ∈ univ.erase x, weight E c v w := by
    refine sum_congr rfl (fun v hv => sum_congr rfl (fun w hw => ?_))
    simp [weight, flip, (mem_erase.mp hv).1, (mem_erase.mp hw).1]
  have opposite : (∑ w, weight E c x w) = (univ.filter fun w => E x w ∧ c x ≠ c w).card := by
    simp [weight]
  have after : (∑ w, weight E flip x w) = (univ.filter fun w => E x w ∧ c x = c w).card := by
    calc
      _ = ∑ w, if E x w ∧ c x = c w then 1 else 0 := by
        refine sum_congr rfl (fun w _ => ?_)
        by_cases hw : w = x
        · subst w
          simp [weight, loopless x]
        · cases hx : c x <;> cases hy : c w <;> simp [weight, flip, hw, hx, hy]
      _ = _ := by simp
  change score (weight E flip) ≤ score (weight E c) at optimum
  rw [cut flip, cut c, rest, after, opposite] at optimum
  omega

/-- Removable candidates can also include low-degree vertices on an alternately precoloured
even cycle: two oppositely precoloured neighbours suffice for each fixed candidate. -/
public theorem removable_with_pins (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (H fixed : Finset V) (initial : V → Bool)
    (high : ∀ v ∈ H, v ∉ fixed → 3 ≤ (univ.filter (E v)).card)
    (supported : ∀ v ∈ H, v ∈ fixed →
      2 ≤ (univ.filter fun w => E v w ∧ w ∈ fixed ∧ initial v ≠ initial w).card) :
    ∃ S : Finset V, S ⊆ H ∧ H.card ≤ 2 * S.card ∧
      ∀ v ∈ S, 2 ≤ ((univ.filter (E v)).filter fun w => w ∉ S).card := by
  classical
  obtain ⟨c, fixed_eq, balanced⟩ := balanced_extending E symm loopless fixed initial
  have two (x : V) (hx : x ∈ H) : 2 ≤ (univ.filter fun w => E x w ∧ c x ≠ c w).card := by
    by_cases pinned : x ∈ fixed
    · apply (supported x hx pinned).trans (card_le_card ?_)
      intro w hw
      obtain ⟨edge, hwf, different⟩ := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, edge, by rwa [fixed_eq x pinned, fixed_eq w hwf]⟩
    have degree := high x hx pinned
    have partition := card_filter_add_card_filter_not (s := univ.filter (E x)) (fun w => c x = c w)
    simp only [filter_filter] at partition
    have b := balanced x pinned
    simp only [ne_eq] at b ⊢
    omega
  have half (b : Bool) (hb : H.card ≤ 2 * (H.filter fun v => c v = b).card) :
      let S := H.filter fun v => c v = b
      S ⊆ H ∧ H.card ≤ 2 * S.card ∧
        ∀ v ∈ S, 2 ≤ ((univ.filter (E v)).filter fun w => w ∉ S).card := by
    refine ⟨filter_subset _ _, hb, fun v hv => (two v (mem_filter.mp hv).1).trans (card_le_card ?_)⟩
    intro w hw
    obtain ⟨edge, different⟩ := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, edge⟩, ?_⟩
    exact fun hc => different ((mem_filter.mp hv).2.trans (mem_filter.mp hc).2.symm)
  have partition := card_filter_add_card_filter_not (s := H) (fun x => c x = true)
  simp only [Bool.not_eq_true] at partition
  by_cases h : H.card ≤ 2 * (H.filter fun v => c v = true).card
  · exact ⟨_, half true h⟩
  · exact ⟨_, half false (by omega)⟩

private theorem removable_among (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v) (H : Finset V)
    (high : ∀ v ∈ H, 3 ≤ (univ.filter (E v)).card) :
    ∃ S : Finset V, S ⊆ H ∧ H.card ≤ 2 * S.card ∧
      ∀ v ∈ S, 2 ≤ ((univ.filter (E v)).filter fun w => w ∉ S).card :=
  removable_with_pins E symm loopless H ∅ (fun _ => false) (fun v hv _ => high v hv)
    (fun v _ h => (notMem_empty v h).elim)

/-- In any finite loopless undirected graph, a subset of the vertices of degree at least three
containing at least half of them can be removed while retaining two neighbours per removed vertex. -/
public theorem removable_high_vertices (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v) :
    let H := univ.filter fun v => 3 ≤ (univ.filter (E v)).card
    ∃ S : Finset V, S ⊆ H ∧ H.card ≤ 2 * S.card ∧
      ∀ v ∈ S, 2 ≤ ((univ.filter (E v)).filter fun w => w ∉ S).card :=
  removable_among E symm loopless _ (fun _ hv => (mem_filter.mp hv).2)

/-- Extend a removable seed A while keeping P. Each seed vertex needs two protected neighbours.
Among any candidate set H outside A and P with degree at least three in the graph without A,
at least half can be removed in addition to A. Candidates may have neighbours in A. -/
public theorem extend_seed (E : V → V → Prop) [DecidableRel E]
    (symm : ∀ v w, E v w ↔ E w v) (loopless : ∀ v, ¬ E v v)
    (A P H : Finset V) (separate : Disjoint A P) (candidates : Disjoint H (A ∪ P))
    (witnesses : ∀ v ∈ A, 2 ≤ (P.filter (E v)).card)
    (high : ∀ v ∈ H, 3 ≤ (univ.filter fun w => E v w ∧ w ∉ A).card) :
    ∃ S : Finset V, S ⊆ H ∧ H.card ≤ 2 * S.card ∧
      ∀ v ∈ A ∪ S, 2 ≤ ((univ.filter (E v)).filter fun w => w ∉ A ∪ S).card := by
  classical
  let F (v w : V) : Prop := E v w ∧ v ∉ A ∧ w ∉ A
  have fsym (v w : V) : F v w ↔ F w v := by simp only [F, symm v w]; tauto
  have floop (v : V) : ¬ F v v := fun hv => loopless v hv.1
  have remains (v : V) (hv : v ∈ H) : 3 ≤ (univ.filter (F v)).card := by
    have outside : v ∉ A := fun ha => disjoint_left.mp candidates hv (mem_union_left _ ha)
    simpa [F, outside] using high v hv
  obtain ⟨S, sub, size, good⟩ := removable_among F fsym floop H remains
  refine ⟨S, sub, size, fun v hv => ?_⟩
  rcases mem_union.mp hv with ha | hs
  · apply (witnesses v ha).trans (card_le_card ?_)
    intro w hw
    obtain ⟨hp, hedge⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hedge⟩, fun hin => ?_⟩
    rcases mem_union.mp hin with hwa | hws
    · exact disjoint_left.mp separate hwa hp
    · exact disjoint_left.mp candidates (sub hws) (mem_union_right _ hp)
  · apply (good v hs).trans (card_le_card ?_)
    intro w hw
    obtain ⟨hF, hnot⟩ := mem_filter.mp hw
    obtain ⟨hedge, _, outside⟩ := (mem_filter.mp hF).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hedge⟩,
      fun hin => (mem_union.mp hin).elim outside hnot⟩

end ConjectureLab.CutWitness
