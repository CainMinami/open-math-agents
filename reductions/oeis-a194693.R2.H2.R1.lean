import OMAReductions.R_oeis_a194693_R2
import Mathlib

/-! Unit vertical motion bounds all vertices at stage n by height n.
A vertex above the old height has a first appearance during the corner
expansion. Its strip constraints need only be checked at that appearance.
The incidence and blocking conditions are separate from these bounds. -/
namespace OMA.R_oeis_a194693_R2_H2_R1

open OMA.S_oeis_a194693 Finset

def H1 : Prop :=
  ∀ n : ℕ, ∀ e ∈ structureAt n,
    |e.1.2 - e.2.2| ≤ 1 ∧ e.1.2 ≤ (n:ℤ) ∧ e.2.2 ≤ (n:ℤ)

def H2 : Prop :=
  ∀ m t : ℕ, 0 < m → m ≤ t →
    ∀ v ∈ vertices (structureAt t), v ∉ vertices (structureAt m) →
    ∃ r : ℕ, m ≤ r ∧ r < t ∧ v ∈ vertices (addedEdges (structureAt r)) ∧
      v ∉ vertices (structureAt r)

def H3 : Prop :=
  ∀ k K : ℕ, 2 ≤ k → 2 ^ k + 2 ≤ K →
    let S₀ := structureAt (2 ^ K + 2 ^ k)
    let X : ℤ := (2 ^ (K - 1) : ℕ)
    let Y : ℤ := (2 ^ K : ℕ)
    let M : ℤ := (2 ^ k : ℕ)
    let h : ℤ := (2 ^ (k - 1) : ℕ)
    neighbors S₀ (X + h, Y + M) = {(X + h - 1, Y + M - 1)} ∧
    neighbors S₀ (X - M + 1, Y + h - 1) = {(X - M + 2, Y + h)} ∧
    (∀ i : ℕ, i < 2 ^ (k - 1) →
      neighbors S₀ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ)) =
        {(X - M + 2 + (i : ℤ), Y + h + (i : ℤ))}) ∧
    (∀ v ∈ vertices S₀, 0 < v.1 →
      v ≠ (X + h, Y + M) → v ≠ (X - M + 1, Y + h - 1) →
      (∀ i : ℕ, i < 2 ^ (k - 1) → v ≠ (X - M + 1 + (i : ℤ), Y + h + 1 + (i : ℤ))) →
      (neighbors S₀ v).card = 1 → v ≠ (0, 0) → 2 * |v.1| ≤ v.2 →
      ∀ u ∈ neighbors S₀ v, ∀ nd ∈ branchDirs (v.1 - u.1, v.2 - u.2),
        let e := mkEdge v (v.1 + nd.1, v.2 + nd.2)
        e ∈ S₀ ∨ (isDiag e = true ∧ oppDiag e ∈ S₀))

def H4 : Prop :=
  ∀ k K : ℕ, 2 ≤ k → 2 ^ k + 2 ≤ K →
    let X : ℤ := (2 ^ (K - 1) : ℕ)
    let Y : ℤ := (2 ^ K : ℕ)
    let M : ℤ := (2 ^ k : ℕ)
    let h : ℤ := (2 ^ (k - 1) : ℕ)
    ∀ t : ℕ, 2 ^ K ≤ t → t < 2 ^ K + 2 ^ k →
    ∀ v ∈ vertices (addedEdges (structureAt t)), v ∉ vertices (structureAt t) →
      0 < v.1 → Y < v.2 →
      v.2 - v.1 ≤ Y - X + 3 * h ∧ X - M + 1 ≤ v.1 ∧
      (v.1 = X - M + 1 → Y + h - 1 ≤ v.2) ∧
      (v.1 = X - M + 2 → Y + h ≤ v.2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a194693_R2.H2 := by
  intro hc hh hf hg k K hk hK
  obtain ⟨ha,hb,hd,he⟩ := hf k K hk hK
  refine ⟨ha,hb,hd,he,?_⟩
  intro v hv hp hy
  have height (n : ℕ) (h : v ∈ vertices (structureAt n)) : v.2 ≤ (n:ℤ) := by
    obtain ⟨e,hm,hv'⟩ := mem_biUnion.mp h
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact (hc n e hm).2.1
    · exact (hc n e hm).2.2
  have ho : v ∉ vertices (structureAt (2^K)) := fun h => (not_lt.mpr (height _ h)) hy
  obtain ⟨t,ht,ht',ha',hn⟩ := hh (2^K) (2^K + 2^k) (by positivity) (Nat.le_add_right _ _) v hv ho
  refine ⟨?_, hg k K hk hK t ht ht' v ha' hn hp hy⟩
  simpa only [Nat.cast_add] using height (2^K + 2^k) hv

end OMA.R_oeis_a194693_R2_H2_R1
