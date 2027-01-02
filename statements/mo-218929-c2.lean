-- corrects: mo-218929
import Mathlib

/-!
For each finite field (including every finite extension), evaluate the twisted
sums and the full character sum giving the point count after adding q + 2.
J₃ is the three-character Jacobi sum with arguments adding to one.
-/
namespace OMA.S_mo_218929_c2
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

instance charFinite : Fintype (MulChar F ℂ) := Fintype.ofFinite _

def μ (x : F) : ℂ := (quadraticChar F x : ℤ)

def J₃ (A B : MulChar F ℂ) : ℂ :=
  ∑ u : F, ∑ v : F, A u * B v * μ (1 - u - v)

def evaluation (b : F) (χ : MulChar F ℂ) : ℂ :=
  (∑ ψ : MulChar F ℂ, ψ (-1) * (χ * ψ^2) ((-2*b)⁻¹) *
    J₃ (χ * ψ^2) ψ⁻¹) / (Fintype.card (MulChar F ℂ) : ℂ)

theorem main :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (b : F) (d : ℕ) (hodd : Odd (Fintype.card F))
    (hb : b ≠ 0) (hp : b ≠ 1) (hm : b ≠ -1)
    (hd : 0 < d) (hc : Nat.Coprime d (Fintype.card F)),
    (∀ χ : MulChar F ℂ, (∑ z : F, χ z * μ (z^2 + 2*b*z + 1)) = evaluation b χ) ∧
    (∑ x : F, μ (x^(2*d) + 2*b*x^d + 1)) =
      1 + (∑ χ : MulChar F ℂ, if χ^d = 1 then evaluation b χ else 0) *
        (Fintype.card F - 1 : ℂ) / (Fintype.card (MulChar F ℂ) : ℂ) := by sorry
end
end OMA.S_mo_218929_c2
