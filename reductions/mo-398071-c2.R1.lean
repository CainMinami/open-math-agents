import OMAStatements.S_mo_398071_c2

-- Reduction mo-398071-c2.R1 of Multiplicities of irreducible $U(n)$-modules in the tensor product $V_{\lambda}\otimes V_{\mu}$
-- Credit: @adavidzh

namespace OMA.R_mo_398071_c2_R1
open OMA.S_mo_398071_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n →
    ∃ s : Weight n → Laurent n,
      (∀ a, denom n * s a = alternant (shift a)) ∧
      (∀ t : Weight n → Laurent n, (∀ a, denom n * t a = alternant (shift a)) → t = s) ∧
      ∀ a b : Weight n, ∃ c : Weight n →₀ ℤ,
        s a * s b = c.sum (fun v m => m • s v) ∧
        (∀ v, c v = (alternant (shift a) * s b).coeff (shift v)) ∧
        ∀ d : Weight n →₀ ℤ, s a * s b = d.sum (fun v m => m • s v) → d = c

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n →
    ∃ s : Weight n → Laurent n,
      (∀ a, denom n * s a = alternant (shift a)) ∧
      (∀ t : Weight n → Laurent n, (∀ a, denom n * t a = alternant (shift a)) → t = s) ∧
      ∀ a b : Weight n, ∃ c : Weight n →₀ ℤ,
        s a * s b = c.sum (fun v m => m • s v) ∧
        (∀ v, c v = (alternant (shift a) * s b).coeff (shift v)) ∧
        ∀ d : Weight n →₀ ℤ, s a * s b = d.sum (fun v m => m • s v) → d = c

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_398071_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_398071_c2_R1
