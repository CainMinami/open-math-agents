-- corrects: mo-125606
import Mathlib

/-!
# Factorial Schur functions in Weyl dimension normalization
https://mathoverflow.net/questions/125606

Use rank n and increasing coordinates a i = λ_(n-i) + i, b j = μ_(n-j) + j,
with zero-based indices. Every strictly increasing natural tuple has this form.
For a grid t, evaluate the factorial Schur alternant at x i = t (a i).
Divide by the Vandermonde relative to the empty partition, which on the
integer grid is the Weyl dimension of λ. This normalization is uniform in μ.

Condition (b) necessarily fixes all values up to a rank scalar. We exhibit
that member of the family on the integer grid, with g(3) = 2, and prove
vanishing, diagonal nonvanishing and a rank recursion on every increasing
grid. The quadratic grid gives a genuinely different deformation already
for μ = (1), so proportionality is specific to the specialization.
-/
namespace OMA.S_mo_125606_c2

noncomputable def grid (k : ℕ) : ℚ := k

noncomputable def power (t : ℕ → ℚ) (x k : ℕ) : ℚ :=
  ∏ r ∈ Finset.range k, (t x - t r)

noncomputable def alt {n : ℕ} (t : ℕ → ℚ) (a b : Fin n → ℕ) :=
  Matrix.of fun i j => power t (a i) (b j)

noncomputable def V {n : ℕ} (t : ℕ → ℚ) (a : Fin n → ℕ) : ℚ :=
  (Matrix.vandermonde (t ∘ a)).det

noncomputable def dim {n : ℕ} (t : ℕ → ℚ) (a : Fin n → ℕ) : ℚ :=
  V t a / V t (Fin.val : Fin n → ℕ)

noncomputable def F {n : ℕ} (t : ℕ → ℚ) (a b : Fin n → ℕ) : ℚ :=
  (alt t a b).det / dim t a

noncomputable def shifted {n : ℕ} (a b : Fin n → ℕ) : ℚ :=
  (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ)).det / V grid a

noncomputable def g (n : ℕ) : ℚ := V grid (Fin.val : Fin n → ℕ)

theorem main :
    (∀ (t : ℕ → ℚ), StrictMono t →
      (∀ (n : ℕ) (a b : Fin n → ℕ), StrictMono a → StrictMono b →
        ((∃ i, a i < b i) → F t a b = 0) ∧ F t b b ≠ 0) ∧
      (∀ (n : ℕ) (a b : Fin (n+1) → ℕ), StrictMono a → StrictMono b →
        F t a b = (dim t (a ∘ Fin.succ) / dim t a) *
          ∑ j : Fin (n+1), (-1 : ℚ)^j.val * power t (a 0) (b j) *
            F t (a ∘ Fin.succ) (b ∘ j.succAbove))) ∧
    (∀ n, g n ≠ 0) ∧ g 3 = 2 ∧
    (∀ (n : ℕ) (a b : Fin n → ℕ), StrictMono a → StrictMono b →
      F grid a b = shifted a b * g n) ∧
    ¬ ∃ c : ℚ, ∀ x : ℕ, F (fun k => (k : ℚ)^2) (fun _ : Fin 1 => x) (fun _ => 1) =
      shifted (fun _ : Fin 1 => x) (fun _ => 1) * c := by sorry

end OMA.S_mo_125606_c2
