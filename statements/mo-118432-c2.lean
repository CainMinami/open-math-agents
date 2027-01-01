-- corrects: mo-118432
import Mathlib

/-! # Lax pairs for linear PDEs
https://mathoverflow.net/questions/118432

For general M, compatibility means cancellation of the auxiliary field
under cross differentiation. It need not mean existence, even locally
(the example M = ∂x, k = 0 forces contradictory x derivatives).

For nonzero q the system cannot literally be a homogeneous spectral
and evolution system in the same scalar unknown, since zero always
solves the latter.

For evolution equations q_y = P(∂x)q we also give an isospectral
realization. Coefficients of P are listed in ascending order. N represents
the divided difference (P(z) - P(lam))/(z - lam). The second component
is a smooth field, normalized to 1 to recover the inhomogeneous pair.
The operator derivative is [∂y,L] on time-dependent test fields.
-/
namespace OMA.S_mo_118432_c2
noncomputable section
open scoped ContDiff
abbrev Plane := ℝ × ℝ

def fields : Subalgebra ℂ (Plane → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' c := show ContDiff ℝ ∞ (fun _ : Plane => (c : ℂ)) from contDiff_const
  add_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  mul_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  zero_mem' := show ContDiff ℝ ∞ (fun _ : Plane => (0 : ℂ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : Plane => (1 : ℂ)) from contDiff_const

abbrev V := ↥fields

def D (v : Plane) : Module.End ℂ V where
  toFun f := ⟨fun p => fderiv ℝ f.val p v,
    ((show ContDiff ℝ ∞ f.val from f.property).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.val + g.val) p v = _ + _
    rw [fderiv_add ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) p)
      ((show ContDiff ℝ ∞ g.val from g.property).differentiable (by simp) p)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (c • f.val) p v = c • fderiv ℝ f.val p v
    rw [fderiv_const_smul ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) p)]
    rfl

def X := D (1,0)
def Y := D (0,1)
def lam (k : ℂ) := -(Complex.I * k)
def A (k : ℂ) (u : V) := X u - lam k • u

def P : List ℂ → V → V
  | [], _ => 0
  | a :: t, u => a • u + X (P t u)

def value (z : ℂ) : List ℂ → ℂ
  | [] => 0
  | a :: t => a + z * value z t

def N (z : ℂ) : List ℂ → V → V
  | [], _ => 0
  | _ :: t, u => P t u + z • N z t u

def L (k : ℂ) (q : V) (φ : V × V) : V × V :=
  (X φ.1 - q * φ.2, X φ.2 + lam k • φ.2)

def B (k : ℂ) (t : List ℂ) (q : V) (φ : V × V) : V × V :=
  (value (lam k) t • φ.1 + N (lam k) t q * φ.2, 0)

def dt (φ : V × V) : V × V := (Y φ.1, Y φ.2)

theorem main :
    (∀ (M : Algebra.adjoin ℂ ({X,Y} : Set (Module.End ℂ V))) (k : ℂ) (q μ : V),
      A k (M.val μ) - M.val (A k μ - q) = M.val q ∧
      (A k μ = q → M.val μ = 0 → M.val q = 0)) ∧
    (∀ (M : Algebra.adjoin ℂ ({X,Y} : Set (Module.End ℂ V))) (k : ℂ) (q : V),
      q ≠ 0 → ¬ ∃ (S T : Module.End ℂ V) (z : ℂ), ∀ μ : V,
        (S μ = z • μ ∧ Y μ = T μ) ↔ (A k μ = q ∧ M.val μ = 0)) ∧
    (X 1 = 0 ∧ ¬ ∃ μ : V, A 0 μ = 1 ∧ X μ = 0) ∧
    (∀ (t : List ℂ) (k : ℂ) (q : V),
      (∀ μ : V, (L k q (μ,1) = lam k • (μ,1) ∧ dt (μ,1) = B k t q (μ,1)) ↔
        (A k μ = q ∧ Y μ = P t μ)) ∧
      ((∀ φ : V × V, (dt (L k q φ) - L k q (dt φ)) +
        (L k q (B k t q φ) - B k t q (L k q φ)) = 0) ↔ Y q = P t q)) := by sorry

end
end OMA.S_mo_118432_c2
