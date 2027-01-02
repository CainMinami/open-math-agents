-- corrects: mo-317424
import Mathlib

/-!
# Local well-posedness of the quadratic NLS on the circle
https://mathoverflow.net/questions/317424

We use the continuous periodic representatives on ℝ with period 2π. The constant,
cosines and sines give the usual Fourier description of H^s, with the zero sine
coefficient fixed to zero. The bound in `Small` is on the squared Sobolev norm
(up to the harmless normalization of the constant mode).

The equation is tested against every Fourier mode. Above the embedding threshold
s > 4 + 1/2 we use its equivalent classical form. Indeed C_t H^s embeds in
C_t C^4_x there, and the equation then gives a continuous time derivative.
The two signs are encoded by the real coefficient σ. We ask for a common local
time around each datum, uniqueness in C_t H^s and continuous dependence there,
uniformly in time on the indicated interval.
-/

namespace OMA.S_mo_317424_c2

open Set
noncomputable section

def weight (s : ℝ) (a b : ℕ → ℂ) (n : ℕ) : ℝ :=
  (1 + (n : ℝ)^2) ^ s * (‖a n‖^2 + ‖b n‖^2)

def Small (s R : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ a b : ℕ → ℂ, b 0 = 0 ∧ Summable (weight s a b) ∧
    (∑' n, weight s a b n) < R ∧
    ∀ x : ℝ, HasSum (fun n : ℕ => a n * (Real.cos (n * x) : ℂ) +
        b n * (Real.sin (n * x) : ℂ)) (f x)

def Hs (s : ℝ) (f : ℝ → ℂ) : Prop := ∃ R, Small s R f

def Path (s T : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioo (-T) T, Hs s (u t) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r ∈ Ioo (-T) T, |r - t| < δ → Small s ε (fun x => u r x - u t x)

def Joint (T : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ t ∈ Ioo (-T) T, ∀ x, ContinuousAt (fun p : ℝ × ℝ => u p.1 p.2) (t, x)

def Twice (T : ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  ∃ a : ℝ → ℝ → ℂ, Joint T u ∧ Joint T a ∧ Joint T v ∧
    ∀ t ∈ Ioo (-T) T, ∀ x, HasDerivAt (u t) (a t x) x ∧ HasDerivAt (a t) (v t x) x

def mode (n : ℤ) (f : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (-Complex.I * n * x) * f x

def N (z : ℂ) : ℂ := (‖z‖ : ℂ) * z

def Equation (s σ T : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  if 9 / 2 < s then
    ∃ v w : ℝ → ℝ → ℂ, Twice T u v ∧ Twice T v w ∧
      ∀ t ∈ Ioo (-T) T, ∀ x, HasDerivAt (fun r => u r x)
        (Complex.I * (v t x + σ * N (u t x))) t
  else
    ∀ t ∈ Ioo (-T) T, ∀ n : ℤ, HasDerivAt (fun r => mode n (u r))
      (Complex.I * (-(n : ℂ)^2 * mode n (u t) + σ * mode n (fun x => N (u t x)))) t

def Solves (s σ T : ℝ) (f : ℝ → ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  u 0 = f ∧ Path s T u ∧ Equation s σ T u

def LocalWP (s σ : ℝ) : Prop :=
  ∀ f : ℝ → ℂ, Hs s f → ∃ T ρ : ℝ, 0 < T ∧ 0 < ρ ∧
    ∃ S : (ℝ → ℂ) → ℝ → ℝ → ℂ,
      ∀ g, Hs s g → Small s ρ (fun x => g x - f x) →
        Solves s σ T g (S g) ∧
        (∀ u, Solves s σ T g u → ∀ t ∈ Ioo (-T) T, u t = S g t) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ h, Hs s h → Small s ρ (fun x => h x - f x) →
            Small s δ (fun x => h x - g x) →
            ∀ t ∈ Ioo (-T) T, Small s ε (fun x => S h t x - S g t x)

theorem main : ∀ s : ℝ, 1 < s → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → LocalWP s σ := by sorry

end
end OMA.S_mo_317424_c2
