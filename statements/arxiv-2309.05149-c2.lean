-- corrects: arxiv-2309.05149
import Mathlib

/-! Babson and Spaliński, Conjecture 1 (pp. 24–25). The printed q varies
with m. In Y of dimension k the full skeleton includes every k-element
set and the independent choices are on (k+1)-element sets. -/

open scoped BigOperators
open Filter Finset

namespace OMA.S_arxiv_2309_05149_c2

noncomputable def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def expectation {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (f : (I → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ g, (∏ i, weight p (g i)) * f g

noncomputable def eventIndicator (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

noncomputable def probability {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ)
    (E : (I → Bool) → Prop) : ℝ := expectation p (fun g => eventIndicator (E g))

abbrev Faces (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Faces n)

def neighbors {n : ℕ} (g : Sym2 (Fin n) → Bool) (S : Faces n) : Faces n :=
  (univ \ S).filter (fun v => ∀ u ∈ S, g s(v, u) = true)

noncomputable def multipleNeighbor {n : ℕ} (m : ℕ) (g : Sym2 (Fin n) → Bool) :
    Family n := by
  classical
  exact univ.filter (fun S => m ≤ (neighbors g S).card)

abbrev Slice (n k : ℕ) := {S : Faces n // S.card = k}

noncomputable def linialMeshulam {n : ℕ} {k : ℕ} (g : Slice n (k+1) → Bool) :
    Family n := by
  classical
  exact univ.filter (fun S => S.card ≤ k ∨ ∃ h : S.card = k+1, g ⟨S, h⟩ = true)

noncomputable def variation {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
    (p q : ℝ) (f : (A → Bool) → C) (g : (B → Bool) → C) : ℝ :=
  ⨆ E : Finset C, |probability p (fun x => f x ∈ E) -
    probability q (fun x => g x ∈ E)|

noncomputable def density (n k : ℕ) := (k : ℝ) - 1 / (n : ℝ)

noncomputable def edgeProb (n k : ℕ) : ℝ := (n : ℝ) ^ (-(density n k)⁻¹ : ℝ)

noncomputable def faceProb (n k m : ℕ) : ℝ :=
  (n : ℝ) ^ (-((k : ℝ) * (m : ℝ)) / density n k)

theorem main : ∀ k : ℕ, 0 < k → ∃ n : ℕ → ℕ,
    (∀ m, 2 ≤ n m) ∧ Tendsto n atTop atTop ∧
    Tendsto (fun m => variation (edgeProb (n m) k) (faceProb (n m) k m)
      (multipleNeighbor (n := n m) m) (linialMeshulam (n := n m) (k := k)))
      atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2309_05149_c2

