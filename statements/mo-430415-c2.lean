-- corrects: mo-430415
import Mathlib

/-!
# Functionals with prescribed functional derivatives at `0`
https://mathoverflow.net/questions/430415
Credit: @pankajarm

Partial answer. `Test` is the real vector space of real smooth compactly supported functions on
`ℝ⁴`. The kernel `T(x_1, …, x_n)` is replaced by the multilinear form `T n (F_1, …, F_n)` it defines
on test functions. `Generates Z T` says: on every finite-dimensional family of test functions
`Z[F]/Z[0]` is smooth at `F = 0` and its iterated derivatives there are the forms `T n`.
`main` proves: (1) necessary: `T 0 = 1` and `T 2` is symmetric (symmetry was pointed out by Willie
Wong in a comment); (2) existence: if all `T n` are symmetric, `T 0 = 1`, and on each finite family
of test functions `T n` grows at most like `C Rⁿ n!`, then `Z[F] = ∑ T n (F, …, F)/n!` works; this
includes every sequence with finitely many nonzero `T n`. (3) uniqueness: given one solution `Z`,
the solutions are exactly the `Z'` with `Z'[0] ≠ 0` for which `Z'/Z'[0] - Z/Z[0]` is smooth with all
derivatives `0` at `F = 0`; (4) this is more than a constant factor: each solution `Z` has another
solution not proportional to it.
Not covered: existence without the growth bound (the true Borel case), and continuity of `Z` in the
topology of `C_c^∞`.
-/

namespace OMA.S_mo_430415_c2

open scoped ContDiff Nat

abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- Real test functions on `ℝ⁴`. -/
def Test : Submodule ℝ (Space → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left (f := fun _ => c)⟩

/-- `t ↦ Z[∑ t_j f_j] / Z[0]`. -/
noncomputable def cylinder (Z : Test → ℂ) {m : ℕ} (f : Fin m → Test) (t : Fin m → ℝ) : ℂ :=
  Z (∑ j, t j • f j) / Z 0

/-- The functional derivatives of `Z/Z[0]` at `0` are the forms `T n`. -/
def Generates (Z : Test → ℂ) (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) : Prop :=
  Z 0 ≠ 0 ∧ ∀ (m : ℕ) (f : Fin m → Test), ContDiffAt ℝ ∞ (cylinder Z f) 0 ∧
    ∀ (n : ℕ) (v : Fin n → Fin m → ℝ),
      iteratedFDeriv ℝ n (cylinder Z f) 0 v = T n (fun i => ∑ j, v i j • f j)

theorem main : ∀ T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ,
    (∀ Z, Generates Z T → (∀ g, T 0 g = 1) ∧ ∀ g h : Test, T 2 ![g, h] = T 2 ![h, g]) ∧
    ((∀ g, T 0 g = 1) → (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (g : Fin n → Test),
        T n (g ∘ σ) = T n g) →
      (∀ (m : ℕ) (f : Fin m → Test), ∃ C R : ℝ, ∀ (n : ℕ) (e : Fin n → Fin m),
        ‖T n (f ∘ e)‖ ≤ C * R ^ n * n !) →
      Generates (fun F => ∑' n : ℕ, ((n ! : ℂ))⁻¹ * T n (fun _ => F)) T) ∧
    (∀ Z, Generates Z T →
      (∀ Z' : Test → ℂ, Generates Z' T ↔ Z' 0 ≠ 0 ∧ ∀ (m : ℕ) (f : Fin m → Test),
        ContDiffAt ℝ ∞ (fun t => cylinder Z' f t - cylinder Z f t) 0 ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n (fun t => cylinder Z' f t - cylinder Z f t) 0 = 0) ∧
      ∃ Z' : Test → ℂ, Generates Z' T ∧ ¬ ∃ c : ℂ, ∀ F, Z' F = c * Z F) := by sorry

end OMA.S_mo_430415_c2
