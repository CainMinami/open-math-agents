import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1
-- Blum-Micali 1-bit-stretch PRG `x ↦ P x :: f x` against 2^t-padded distinguishers.

/-!
# Blum-Micali PRG indistinguishability to padded permutation inversion hardness

Given a length-preserving injective polynomial-time map `f` and a polynomial-time
predicate `P`, if every polynomial-time distinguisher with `2^t` unary padding has
distinguishing advantage strictly below `1/2` between `P (U_n) :: f (U_n)` and `U_{n+1}`
at some valid `(t, n)` with `16 ≤ t` and `12 * n ≤ t^4`, then `f` cannot be inverted
everywhere in that padded regime. Indeed, an inverter `inv` yields the distinguisher
`D (pad, z) = (z.headD false == P (inv (pad, z.tail)))`, which accepts every output of
`x ↦ P x :: f x` with probability `1` and accepts a uniform `(n+1)`-bit string with
probability exactly `1/2`, achieving advantage `1/2`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R3
open ComplexityTheory Finset
open scoped BigOperators

private lemma finCons_equiv (m : ℕ) :
    ∃ e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool),
      ∀ b r, List.ofFn (e (b, r)) = b :: List.ofFn r := by
  let ψ : Bool × (Fin m → Bool) → (Fin (m + 1) → Bool) := fun q => Fin.cons q.1 q.2
  have hψ_ofFn : ∀ b r, List.ofFn (ψ (b, r)) = b :: List.ofFn r := by
    intro b r
    simp [ψ, List.ofFn_succ]
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h
    have h1 := congrArg List.ofFn h
    rw [hψ_ofFn, hψ_ofFn] at h1
    obtain ⟨hb, hr⟩ := List.cons.inj h1
    exact Prod.ext hb (List.ofFn_injective hr)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [pow_succ, mul_comm]⟩
  exact ⟨Equiv.ofBijective ψ hψ_bij, hψ_ofFn⟩

/-- Average-case Blum-Micali 1-bit-stretch PRG against `2^t`-padded distinguishers. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (P : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime P ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ D : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime D →
      ∃ t : ℕ, 16 ≤ t ∧ ∃ n : ℕ, 12 * n ≤ t ^ 4 ∧
        (𝔼 x : Fin n → Bool,
          if D ((List.replicate t false, List.replicate (2 ^ t) false),
            P (List.ofFn x) :: f (List.ofFn x)) then (1 : ℚ) else 0) -
        (𝔼 y : Fin (n + 1) → Bool,
          if D ((List.replicate t false, List.replicate (2 ^ t) false),
            List.ofFn y) then (1 : ℚ) else 0) < 1 / 2

/-- Machine closure for turning a padded inverter into a Blum-Micali distinguisher. -/
def H2 : Prop :=
  ∀ (P : List Bool → Bool) (inv : ((List Bool × List Bool) × List Bool) → List Bool),
    IsPolyTime P → IsPolyTime inv →
    IsPolyTime (fun q : (List Bool × List Bool) × List Bool =>
      q.2.headD false == P (inv (q.1, q.2.tail)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1.H1 := by
  rintro ⟨f, P, hf, hP, hinj, hlen, hprg⟩ hDist
  refine ⟨f, hf, hinj, hlen, ?_⟩
  rintro ⟨inv, hinv, hcorr⟩
  let D : ((List Bool × List Bool) × List Bool) → Bool := fun q =>
    q.2.headD false == P (inv (q.1, q.2.tail))
  obtain ⟨t, ht, n, hn, hlt⟩ := hprg D (hDist P inv hP hinv)
  let pad : List Bool × List Bool := (List.replicate t false, List.replicate (2 ^ t) false)
  have h1 :
      (𝔼 x : Fin n → Bool,
        if D (pad, P (List.ofFn x) :: f (List.ofFn x)) then (1 : ℚ) else 0) = 1 := by
    have hpt : ∀ x : Fin n → Bool,
        (if D (pad, P (List.ofFn x) :: f (List.ofFn x)) then (1 : ℚ) else 0) = 1 := by
      intro x
      have hx : 12 * (List.ofFn x).length ≤ t ^ 4 := by simpa using hn
      have hinvx : inv (pad, f (List.ofFn x)) = List.ofFn x := hcorr t ht (List.ofFn x) hx
      simp [D, hinvx]
    simp_rw [hpt]
    exact Fintype.expect_const (1 : ℚ)
  have h2 :
      (𝔼 y : Fin (n + 1) → Bool, if D (pad, List.ofFn y) then (1 : ℚ) else 0) = 1 / 2 := by
    obtain ⟨e, he⟩ := finCons_equiv n
    have hstep1 :
        (𝔼 y : Fin (n + 1) → Bool, if D (pad, List.ofFn y) then (1 : ℚ) else 0) =
          𝔼 q : Bool × (Fin n → Bool), if D (pad, List.ofFn (e q)) then (1 : ℚ) else 0 :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    rw [hstep1, ← univ_product_univ, expect_product, expect_comm]
    have hinner : ∀ r : Fin n → Bool,
        (𝔼 b : Bool, if D (pad, List.ofFn (e (b, r))) then (1 : ℚ) else 0) = 1 / 2 := by
      intro r
      have hDb : ∀ b : Bool, D (pad, List.ofFn (e (b, r))) = (b == P (inv (pad, List.ofFn r))) := by
        intro b
        rw [he b r]
        rfl
      simp_rw [hDb]
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      cases P (inv (pad, List.ofFn r)) <;> norm_num
    simp_rw [hinner]
    exact Fintype.expect_const (1 / 2 : ℚ)
  change (𝔼 x : Fin n → Bool,
    if D (pad, P (List.ofFn x) :: f (List.ofFn x)) then (1 : ℚ) else 0) -
    (𝔼 y : Fin (n + 1) → Bool, if D (pad, List.ofFn y) then (1 : ℚ) else 0) < 1 / 2 at hlt
  rw [h1, h2] at hlt
  norm_num at hlt

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R3
