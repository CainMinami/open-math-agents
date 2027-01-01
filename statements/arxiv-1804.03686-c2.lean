-- corrects: arxiv-1804.03686
import Mathlib

/-!
On the centrosymmetric permutations in a class, https://arxiv.org/abs/1804.03686 (Justin M. Troyka)
Question (Conjecture 1.1 of the paper): for every permutation class C, the upper rc-growth rate
gr^rc(C) = limsup |C^rc_{2n}|^(1/n) is at most the upper growth rate gr(C) = limsup |C_n|^(1/n), where C^rc_{2n}
is the set of centrosymmetric permutations of size 2n in C.

Background result, not new: for every permutation class C, `main` proves the following bounds, which are
Proposition 2.1 and part of Corollary 2.2 of the paper:
(1) |C^rc_{2n}| ≤ 2^n |C_n| for all n,
(2) gr^rc(C) ≤ 2 gr(C),
(3) gr^rc(C) ≤ gr(C)^2,
(4) the conjectured inequality gr^rc(C) ≤ gr(C) itself whenever gr(C) ≤ 1 (classes of subexponential growth).
The conjecture for classes with gr(C) > 1 stays open.

Idea of (1): a centrosymmetric permutation is determined by the pattern of its left half and by which of each two
opposite values occurs on the left. This is the argument of the paper (Proposition 2.1(b)).
Growth rates are taken in the extended nonnegative reals, so the class of all permutations is included.
The parent stated only the reverse inequality for sum closed classes, which is a theorem of the paper.
Credit: @pankajarm
-/

open scoped ENNReal

namespace OMA.S_arxiv_1804_03686_c2

/-- `π` contains the pattern `σ`. -/
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- A permutation class: a family of permutations closed under taking patterns. -/
def IsPermClass (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) : Prop :=
  ∀ (k n : ℕ) (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)), π ∈ C n → Contains σ π → σ ∈ C k

/-- The reverse-complement: half-turn rotation of the diagram. -/
def reverseComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.permCongr σ

/-- The centrosymmetric permutations of size `2n` in `C`. -/
def centro (C : (n : ℕ) → Set (Equiv.Perm (Fin n))) (n : ℕ) : Set (Equiv.Perm (Fin (n + n))) :=
  {σ | σ ∈ C (n + n) ∧ reverseComplement σ = σ}

/-- The upper growth rate `limsup (a n)^(1/n)`. -/
noncomputable def upperGrowth (a : ℕ → ℕ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ => (a n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) Filter.atTop

theorem main :
    ∀ C : (n : ℕ) → Set (Equiv.Perm (Fin n)), IsPermClass C →
      (∀ n, Nat.card (centro C n) ≤ 2 ^ n * Nat.card (C n)) ∧
      upperGrowth (fun n => Nat.card (centro C n)) ≤ 2 * upperGrowth (fun n => Nat.card (C n)) ∧
      upperGrowth (fun n => Nat.card (centro C n)) ≤ upperGrowth (fun n => Nat.card (C n)) ^ 2 ∧
      (upperGrowth (fun n => Nat.card (C n)) ≤ 1 →
        upperGrowth (fun n => Nat.card (centro C n)) ≤ upperGrowth (fun n => Nat.card (C n))) := by
  sorry

end OMA.S_arxiv_1804_03686_c2
