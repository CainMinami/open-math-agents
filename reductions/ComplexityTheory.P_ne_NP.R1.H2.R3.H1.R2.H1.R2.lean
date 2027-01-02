import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1
-- Bijective 1-bit IND-CPA encryption with linear advice to 1-bit-stretch PRG.

/-!
# From bijective 1-bit IND-CPA encryption to a 1-bit-stretch PRG

Suppose `E : Bool × List Bool → List Bool` is a polynomial-time injective
encryption map satisfying `(E (b, s)).length = s.length + 1` such that `E (false, U_n)`
and `E (true, U_n)` are computationally indistinguishable against deterministic tests
with advice `r` (`|r| ≤ n + 1`) up to advantage `1 / (n + 1)`.
Because `(b, s) ↦ E (b, s)` bijects `Bool × {0,1}^n` onto `{0,1}^{n+1}`, the uniform
distribution on `{0,1}^{n+1}` is the exact equal mixture of `E (false, U_n)` and
`E (true, U_n)`. Hence fixing `b = false` yields a 1-bit-stretch PRG whose
distinguishing advantage against `U_{n+1}` is exactly half the IND-CPA advantage,
strictly less than `1 / (2 * (n + 1))`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2
open ComplexityTheory Finset
open scoped BigOperators

private lemma enc_bijective_len (E : Bool × List Bool → List Bool)
    (hinj : Function.Injective E) (hlen : ∀ b s, (E (b, s)).length = s.length + 1) (n : ℕ) :
    ∃ e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool),
      ∀ b s, List.ofFn (e (b, s)) = E (b, List.ofFn s) := by
  let φ : Bool × (Fin n → Bool) → (Fin (n + 1) → Bool) := fun q i =>
    (E (q.1, List.ofFn q.2))[i.val]'(by rw [hlen, List.length_ofFn]; exact i.isLt)
  have hφ_ofFn : ∀ b s, List.ofFn (φ (b, s)) = E (b, List.ofFn s) := by
    intro b s
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi _
      simp only [List.getElem_ofFn, φ]
  have hφ_inj : Function.Injective φ := by
    rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
    have h1 := congrArg List.ofFn h
    rw [hφ_ofFn, hφ_ofFn] at h1
    have h2 := hinj h1
    obtain ⟨hb, hs⟩ := Prod.mk.inj h2
    exact Prod.ext hb (List.ofFn_injective hs)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [pow_succ, mul_comm]⟩
  exact ⟨Equiv.ofBijective φ hφ_bij, hφ_ofFn⟩

/-- Bijective 1-bit IND-CPA encryption against deterministic tests with linear advice. -/
def H1 : Prop :=
  ∃ E : Bool × List Bool → List Bool,
    IsPolyTime E ∧ Function.Injective E ∧ (∀ b s, (E (b, s)).length = s.length + 1) ∧
    ∀ D : List Bool × List Bool → Bool, IsPolyTime D → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 1 →
        (𝔼 s : Fin n → Bool, if D (E (false, List.ofFn s), r) then (1 : ℚ) else 0) -
        (𝔼 s : Fin n → Bool, if D (E (true, List.ofFn s), r) then (1 : ℚ) else 0) <
          1 / ((n : ℚ) + 1)

/-- Machine closure for fixing the message bit to `false`. -/
def H2 : Prop :=
  ∀ E : Bool × List Bool → List Bool, IsPolyTime E →
    IsPolyTime (fun s : List Bool => E (false, s))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2.H1 := by
  rintro ⟨E, hE, hinj, hlen, hind⟩ hFix
  refine ⟨fun s => E (false, s), hFix E hE, fun s => hlen false s, ?_⟩
  intro D hD
  obtain ⟨n, hn⟩ := hind D hD
  refine ⟨n, ?_⟩
  intro r hr
  have hbound := hn r hr
  obtain ⟨e, he⟩ := enc_bijective_len E hinj hlen n
  have hunif :
      (𝔼 x : Fin (n + 1) → Bool, if D (List.ofFn x, r) then (1 : ℚ) else 0) =
        ((𝔼 s : Fin n → Bool, if D (E (false, List.ofFn s), r) then (1 : ℚ) else 0) +
         (𝔼 s : Fin n → Bool, if D (E (true, List.ofFn s), r) then (1 : ℚ) else 0)) / 2 := by
    have h1 :
        (𝔼 x : Fin (n + 1) → Bool, if D (List.ofFn x, r) then (1 : ℚ) else 0) =
          𝔼 q : Bool × (Fin n → Bool), if D (E (q.1, List.ofFn q.2), r) then (1 : ℚ) else 0 := by
      exact (Fintype.expect_equiv e _ _ (fun q => by rcases q with ⟨b, s⟩; dsimp only; rw [he b s])).symm
    rw [h1, ← univ_product_univ, expect_product, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    ring
  rw [hunif]
  have hhalf : (1 / ((n : ℚ) + 1)) / 2 = 1 / (2 * ((n : ℚ) + 1)) := by
    have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2
