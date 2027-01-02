-- corrects: mo-202834
import Mathlib

/-!
MathOverflow 202834, second revision, https://mathoverflow.net/questions/202834

The displayed formula applies the Dirichlet-to-Neumann operator to an interior
function. Allow any map T back to boundary data, even nonlinear. We prove
impossibility uniformly for all representations on the indicated spaces,
hence also for the two Weil models and every choice of characters.
The nonzero vertices of the quadratic extension include the base field units
via b. The normalized Laplacian is written as the average of differences.
-/

namespace OMA.S_mo_202834_c2

variable (F K : Type) [Field F] [Field K] [Algebra F K]

def b (t : Fˣ) : Kˣ := Units.map (algebraMap F K).toMonoidHom t

def Interior := {z : Kˣ // z ∉ Set.range (b F K)}

def dist [Fintype F] (z w : K) : K :=
  let q := Fintype.card F
  4 * ((z - w) * (z - w)^q) / ((z - z^q) * (w - w^q))

variable {F K}

noncomputable def lap (N : Kˣ → Finset Kˣ) (u : Kˣ → ℂ) (z : Kˣ) : ℂ :=
  ((N z).card : ℂ)⁻¹ * ∑ w ∈ N z, (u z - u w)

def solves (N : Kˣ → Finset Kˣ) (f : Fˣ → ℂ) (u : Kˣ → ℂ) : Prop :=
  (∀ t, u (b F K t) = f t) ∧ (∀ z : Interior F K, lap N u z.val = 0)

theorem main : ∀ (F K : Type) [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K], Module.finrank F K = 2 →
    ∀ (δ : F), ¬ IsSquare δ → ∀ (s : K), s^2 = algebraMap F K δ →
    ∀ (r : F) (σ : Representation ℂ (Matrix.GeneralLinearGroup (Fin 2) F) (Interior F K → ℂ))
      (ω : Representation ℂ (Matrix.GeneralLinearGroup (Fin 2) F) (Fˣ → ℂ)),
    ¬ ∃ (N : Kˣ → Finset Kˣ) (U : (Fˣ → ℂ) → Kˣ → ℂ)
        (T : (Interior F K → ℂ) → Fˣ → ℂ),
      (∀ z, (N z).Nonempty ∧ z ∉ N z) ∧
      (∀ z w, w ∈ N z ↔ z ∈ N w) ∧
      (∀ z w : Interior F K, w.val ∈ N z.val ↔
        z ≠ w ∧ dist F K z.val w.val = algebraMap F K r) ∧
      (∀ f, solves N f (U f) ∧ ∀ u, solves N f u → u = U f) ∧
      (∀ g f t, ω g f t =
        lap N (U (T (σ g (fun z => U f z.val)))) (b F K t)) := by sorry

end OMA.S_mo_202834_c2
