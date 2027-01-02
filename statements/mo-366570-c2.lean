-- corrects: mo-366570
import Mathlib

/-!
# Non-linear version of the Chevalley–Eilenberg complex
Source https://mathoverflow.net/questions/366570

We take "complex" in the strict global sense of the discussion on the post.
Keep the given Jacobi map on all of C². Its composite with the conjugation
orbit map already vanishes by Jacobi. Ask for pointed smooth maps in every
higher degree with consecutive composites zero, including across C² → C³ → C⁴.
We allow even linear maps among the candidates. A negative answer thus
obstructs nonlinear ones as well. This does not address weaker homotopy notions.

Use coordinates on a finite dimensional real vector space. Binary cochains
are written unbundled. Higher ones carry their usual operator norms.
In the second CE sum j indexes the remaining tuple after deleting i, so
the original second index is i.succAbove j.
-/
namespace OMA.S_mo_366570_c2

open scoped ContDiff
abbrev V (n : ℕ) := Fin n → ℝ
abbrev C (n k : ℕ) := ContinuousAlternatingMap ℝ (V n) (V n) (Fin k)

def Binary {n : ℕ} (c : V n → V n → V n) : Prop :=
  (∀ x y z, c (x + y) z = c x z + c y z) ∧
  (∀ (r : ℝ) x y, c (r • x) y = r • c x y) ∧
  (∀ x y, c x y = -c y x)

def jac {n : ℕ} (c : V n → V n → V n) (x y z : V n) :=
  c x (c y z) + c y (c z x) + c z (c x y)

noncomputable def ce {n k : ℕ} (b : V n → V n → V n) (a : C n (k+1))
    (x : Fin (k+2) → V n) : V n :=
  (∑ i : Fin (k+2), (-1 : ℝ) ^ i.val • b (x i) (a (x ∘ i.succAbove))) +
  ∑ i : Fin (k+2), ∑ j : Fin (k+1),
    if i < i.succAbove j then
      (-1 : ℝ) ^ (i.val + (i.succAbove j).val) •
        a (Fin.cons (α := fun _ => V n) (b (x i) (x (i.succAbove j))) (x ∘ i.succAbove ∘ j.succAbove))
    else 0

theorem main : ∀ (n : ℕ) (b : V n → V n → V n), Binary b →
    (∀ x y z, jac b x y z = 0) →
    ∃ F : (k : ℕ) → C n (k+3) → C n (k+4),
      (∀ c : V n → V n → V n, Binary c →
        ∃ J : C n 3, (∀ x, J x = jac c (x 0) (x 1) (x 2)) ∧ F 0 J = 0) ∧
      ∀ k, ContDiff ℝ ∞ (F k) ∧ F k 0 = 0 ∧
        (∀ a x, (fderiv ℝ (F k) 0 a) x = ce b a x) ∧
        (∀ a, F (k+1) (F k a) = 0) := by sorry

end OMA.S_mo_366570_c2
