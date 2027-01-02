-- corrects: mo-111235
import Mathlib

/-!
How to construct Weil numbers in a given CM quartic field?
https://mathoverflow.net/questions/111235

Enumerate the balanced ideals and discard nonprincipal ones. For any generator
a of a remaining ideal, decompose the unit q/(a conjugate(a)) as ζ ε^m.
Only the exponent m/2 can correct a, and the full unit equality checks the
torsion component too. The resulting generators differ by roots of unity.
-/
namespace OMA.S_mo_111235_c2
open NumberField NumberField.IsCMField NumberField.Units

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

def Weil (q : ℕ) (x : 𝓞 K) : Prop :=
  ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ^ 2 = (q : ℝ)

def balanced (p n : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | I * I.map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom =
    Ideal.span {(p : 𝓞 K)} ^ n}

def Fundamental (ε : (𝓞 K)ˣ) : Prop :=
  ∀ u : (𝓞 K)ˣ, ∃! t : torsion K × ℤ, u = t.1.val * ε ^ t.2

noncomputable def unitNorm (u : (𝓞 K)ˣ) : (𝓞 K)ˣ :=
  u * unitsComplexConj K u

theorem main : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
    Module.finrank ℚ K = 4 → ∀ (p n q : ℕ), Nat.Prime p → 0 < n → q = p ^ n →
    (balanced K p n).Finite ∧
    (∀ x : 𝓞 K, Weil K q x → Ideal.span {x} ∈ balanced K p n) ∧
    ∃ ε : (𝓞 K)ˣ, Fundamental K ε ∧
      ∀ I ∈ balanced K p n, ∀ a : 𝓞 K, Ideal.span {a} = I →
        ∃ (d : (𝓞 K)ˣ) (ζ : torsion K) (m : ℤ),
          a * ringOfIntegersComplexConj K a * d.val = (q : 𝓞 K) ∧
          d = ζ.val * ε ^ m ∧
          ∀ x : 𝓞 K, (Weil K q x ∧ Ideal.span {x} = I) ↔
            Even m ∧ d = (unitNorm K ε) ^ (m / 2) ∧
              ∃ ξ : torsion K, x = a * (ξ.val * ε ^ (m / 2)).val := by sorry

end OMA.S_mo_111235_c2
