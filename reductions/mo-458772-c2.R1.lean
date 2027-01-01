import OMAStatements.S_mo_458772_c2

-- Reduction mo-458772-c2.R1 of Automorphism group of the first Weyl field
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_458772_c2_R1

open Polynomial

section Helpers

variable {D : Type} [DivisionRing D] [Algebra ℂ D]

/-! ### Part 1: Weyl commutation identities and transcendence -/

private lemma aeval_comm {x : D} (P Q : Polynomial ℂ) :
    aeval x P * aeval x Q = aeval x Q * aeval x P := by
  rw [← map_mul, mul_comm, map_mul]

omit [Algebra ℂ D] in
private lemma comm_inv_of_comm {a b : D} (h : a * b = b * a) :
    a * b⁻¹ = b⁻¹ * a := by
  by_cases hb : b = 0
  · simp [hb]
  · have h1 : b * (a * b⁻¹) = b * (b⁻¹ * a) := by
      rw [← mul_assoc, ← h, mul_assoc, mul_inv_cancel₀ hb, mul_one,
        ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    exact mul_left_cancel₀ hb h1

private lemma comm_aeval_inv {x : D} (P Q : Polynomial ℂ) :
    aeval x P * (aeval x Q)⁻¹ = (aeval x Q)⁻¹ * aeval x P :=
  comm_inv_of_comm (aeval_comm P Q)

private lemma comm_inv_aeval_inv {x : D} (P Q : Polynomial ℂ) :
    (aeval x P)⁻¹ * (aeval x Q)⁻¹ = (aeval x Q)⁻¹ * (aeval x P)⁻¹ :=
  comm_inv_of_comm (comm_aeval_inv Q P).symm

private lemma weyl_comm_aeval {x d : D} (hxd : d * x - x * d = 1) (P : Polynomial ℂ) :
    d * aeval x P - aeval x P * d = aeval x P.derivative := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul]
    rw [← hp, ← hq]
    abel
  | monomial n c =>
    rw [derivative_monomial]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
      one_mul]
    cases n with
    | zero =>
      simp
    | succ k =>
      have hpow : d * x ^ (k + 1) - x ^ (k + 1) * d = ((k + 1 : ℕ) : ℂ) • x ^ k := by
        clear c
        induction k with
        | zero =>
          simpa [one_smul] using hxd
        | succ m ih =>
          have h1 : d * x ^ (m + 2) - x ^ (m + 2) * d =
              (d * x ^ (m + 1) - x ^ (m + 1) * d) * x + x ^ (m + 1) * (d * x - x * d) := by
            rw [pow_succ, mul_sub, sub_mul]
            simp only [mul_assoc]
            abel
          rw [h1, ih, hxd, mul_one, smul_mul_assoc, ← pow_succ]
          nth_rw 2 [← one_smul ℂ (x ^ (m + 1))]
          rw [← add_smul]
          push_cast
          rfl
      rw [← smul_sub, hpow, mul_smul]
      simp only [Nat.add_sub_cancel]

private lemma aeval_eq_zero_iff {x d : D} (hxd : d * x - x * d = 1) (P : Polynomial ℂ) :
    aeval x P = 0 ↔ P = 0 := by
  constructor
  · intro hP
    induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
    | _ m ih =>
      by_cases h0 : P = 0
      · exact h0
      · cases m with
        | zero =>
          have hdeg : P.natDegree = 0 := hn
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hP ⊢
          simp only [aeval_C] at hP
          have hc : P.coeff 0 = 0 := (RingHom.injective (algebraMap ℂ D)) (by simpa using hP)
          simp [hc]
        | succ k =>
          have hderiv0 : aeval x P.derivative = 0 := by
            rw [← weyl_comm_aeval hxd, hP, mul_zero, zero_mul, sub_zero]
          have hderiv_ne : P.derivative ≠ 0 := by
            intro hd
            have hlt : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp hd
            omega
          have hlt : P.derivative.natDegree < k + 1 := by
            rw [← hn]
            exact Polynomial.natDegree_derivative_lt (by omega)
          exact absurd (ih P.derivative.natDegree hlt P.derivative hderiv0 rfl) hderiv_ne
  · rintro rfl
    simp

private lemma aeval_ne_zero {x d : D} (hxd : d * x - x * d = 1) {P : Polynomial ℂ} (hP : P ≠ 0) :
    aeval x P ≠ 0 :=
  fun h => hP ((aeval_eq_zero_iff hxd P).mp h)

/-! ### Part 2: Embedding `RatFunc ℂ` into `D` via `(x, d)` -/

private noncomputable def ratEmbed {x d : D} (hxd : d * x - x * d = 1) : RatFunc ℂ →ₐ[ℂ] D where
  toFun f := aeval x f.num * (aeval x f.denom)⁻¹
  map_one' := by
    simp only [RatFunc.num_one, RatFunc.denom_one, map_one, inv_one, mul_one]
  map_mul' f g := by
    have hdf : aeval x f.denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero f)
    have hdg : aeval x g.denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero g)
    have hdfg : aeval x (f * g).denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero (f * g))
    have hrel := congrArg (aeval x) (RatFunc.num_denom_mul f g)
    simp only [map_mul] at hrel
    have h1 : aeval x (f * g).num * (aeval x (f * g).denom)⁻¹ *
        (aeval x f.denom * aeval x g.denom) =
        aeval x f.num * aeval x g.num := by
      calc aeval x (f * g).num * (aeval x (f * g).denom)⁻¹ * (aeval x f.denom * aeval x g.denom)
          = aeval x (f * g).num * (aeval x f.denom * aeval x g.denom) *
              (aeval x (f * g).denom)⁻¹ := by
            rw [← map_mul (aeval x) f.denom g.denom, mul_assoc,
              ← comm_aeval_inv (f.denom * g.denom) (f * g).denom, map_mul, ← mul_assoc]
        _ = aeval x f.num * aeval x g.num * aeval x (f * g).denom *
              (aeval x (f * g).denom)⁻¹ := by rw [hrel]
        _ = aeval x f.num * aeval x g.num := by
            rw [mul_assoc, mul_inv_cancel₀ hdfg, mul_one]
    have h2 : (aeval x f.num * (aeval x f.denom)⁻¹) * (aeval x g.num * (aeval x g.denom)⁻¹) *
        (aeval x f.denom * aeval x g.denom) =
        aeval x f.num * aeval x g.num := by
      calc (aeval x f.num * (aeval x f.denom)⁻¹) * (aeval x g.num * (aeval x g.denom)⁻¹) *
              (aeval x f.denom * aeval x g.denom)
          = aeval x f.num * ((aeval x f.denom)⁻¹ * aeval x g.num) *
              ((aeval x g.denom)⁻¹ * aeval x f.denom) * aeval x g.denom := by
            simp only [mul_assoc]
        _ = aeval x f.num * (aeval x g.num * (aeval x f.denom)⁻¹) *
              (aeval x f.denom * (aeval x g.denom)⁻¹) * aeval x g.denom := by
            rw [← comm_aeval_inv g.num f.denom, ← comm_aeval_inv f.denom g.denom]
        _ = aeval x f.num * aeval x g.num * ((aeval x f.denom)⁻¹ * aeval x f.denom) *
              ((aeval x g.denom)⁻¹ * aeval x g.denom) := by
            simp only [mul_assoc]
        _ = aeval x f.num * aeval x g.num := by
            rw [inv_mul_cancel₀ hdf, mul_one, inv_mul_cancel₀ hdg, mul_one]
    exact mul_right_cancel₀ (mul_ne_zero hdf hdg) (h1.trans h2.symm)
  map_zero' := by
    simp only [RatFunc.num_zero, RatFunc.denom_zero, map_zero, map_one, inv_one, mul_one]
  map_add' f g := by
    have hdf : aeval x f.denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero f)
    have hdg : aeval x g.denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero g)
    have hdfg : aeval x (f + g).denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero (f + g))
    have hrel := congrArg (aeval x) (RatFunc.num_denom_add f g)
    simp only [map_mul, map_add] at hrel
    have h1 : aeval x (f + g).num * (aeval x (f + g).denom)⁻¹ *
        (aeval x f.denom * aeval x g.denom) =
        aeval x f.num * aeval x g.denom + aeval x f.denom * aeval x g.num := by
      calc aeval x (f + g).num * (aeval x (f + g).denom)⁻¹ * (aeval x f.denom * aeval x g.denom)
          = aeval x (f + g).num * (aeval x f.denom * aeval x g.denom) *
              (aeval x (f + g).denom)⁻¹ := by
            rw [← map_mul (aeval x) f.denom g.denom, mul_assoc,
              ← comm_aeval_inv (f.denom * g.denom) (f + g).denom, map_mul, ← mul_assoc]
        _ = (aeval x f.num * aeval x g.denom + aeval x f.denom * aeval x g.num) *
              aeval x (f + g).denom * (aeval x (f + g).denom)⁻¹ := by rw [hrel]
        _ = aeval x f.num * aeval x g.denom + aeval x f.denom * aeval x g.num := by
            rw [mul_assoc, mul_inv_cancel₀ hdfg, mul_one]
    have h2 : (aeval x f.num * (aeval x f.denom)⁻¹ + aeval x g.num * (aeval x g.denom)⁻¹) *
        (aeval x f.denom * aeval x g.denom) =
        aeval x f.num * aeval x g.denom + aeval x f.denom * aeval x g.num := by
      rw [add_mul]
      congr 1
      · calc aeval x f.num * (aeval x f.denom)⁻¹ * (aeval x f.denom * aeval x g.denom)
            = aeval x f.num * ((aeval x f.denom)⁻¹ * aeval x f.denom) * aeval x g.denom := by
              simp only [mul_assoc]
          _ = aeval x f.num * aeval x g.denom := by rw [inv_mul_cancel₀ hdf, mul_one]
      · calc aeval x g.num * (aeval x g.denom)⁻¹ * (aeval x f.denom * aeval x g.denom)
            = aeval x g.num * (aeval x f.denom * (aeval x g.denom)⁻¹) * aeval x g.denom := by
              rw [mul_assoc (aeval x g.num), ← mul_assoc (aeval x g.denom)⁻¹,
                ← comm_aeval_inv f.denom g.denom, ← mul_assoc]
          _ = aeval x g.num * aeval x f.denom * ((aeval x g.denom)⁻¹ * aeval x g.denom) := by
              simp only [mul_assoc]
          _ = aeval x f.denom * aeval x g.num := by
              rw [inv_mul_cancel₀ hdg, mul_one, aeval_comm]
    exact mul_right_cancel₀ (mul_ne_zero hdf hdg) (h1.trans h2.symm)
  commutes' c := by
    change aeval x (RatFunc.C c).num * (aeval x (RatFunc.C c).denom)⁻¹ = algebraMap ℂ D c
    have hnum : (RatFunc.C c).num = Polynomial.C c := by
      rw [← RatFunc.algebraMap_C c, RatFunc.num_algebraMap]
    have hden : (RatFunc.C c).denom = 1 := by
      rw [← RatFunc.algebraMap_C c, RatFunc.denom_algebraMap]
    rw [hnum, hden, map_one, inv_one, mul_one, aeval_C]

private lemma ratEmbed_algebraMap_div {x d : D} (hxd : d * x - x * d = 1)
    (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ratEmbed hxd (algebraMap (Polynomial ℂ) (RatFunc ℂ) P /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Q) =
      aeval x P * (aeval x Q)⁻¹ := by
  set f := algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
  have hrel := congrArg (aeval x) ((RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl : f.num * Q = P * f.denom)
  simp only [map_mul] at hrel
  have hQa : aeval x Q ≠ 0 := aeval_ne_zero hxd hQ
  have hda : aeval x f.denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero f)
  change aeval x f.num * (aeval x f.denom)⁻¹ = aeval x P * (aeval x Q)⁻¹
  have h1 : aeval x f.num * (aeval x f.denom)⁻¹ * (aeval x Q * aeval x f.denom) =
      aeval x P * aeval x f.denom := by
    calc aeval x f.num * (aeval x f.denom)⁻¹ * (aeval x Q * aeval x f.denom)
        = aeval x f.num * (aeval x Q * (aeval x f.denom)⁻¹) * aeval x f.denom := by
          rw [mul_assoc (aeval x f.num), ← mul_assoc (aeval x f.denom)⁻¹,
            ← comm_aeval_inv Q f.denom, ← mul_assoc]
      _ = aeval x f.num * aeval x Q * ((aeval x f.denom)⁻¹ * aeval x f.denom) := by
          simp only [mul_assoc]
      _ = aeval x P * aeval x f.denom := by
          rw [inv_mul_cancel₀ hda, mul_one, hrel]
  have h2 : aeval x P * (aeval x Q)⁻¹ * (aeval x Q * aeval x f.denom) =
      aeval x P * aeval x f.denom := by
    calc aeval x P * (aeval x Q)⁻¹ * (aeval x Q * aeval x f.denom)
        = aeval x P * ((aeval x Q)⁻¹ * aeval x Q) * aeval x f.denom := by
          simp only [mul_assoc]
      _ = aeval x P * aeval x f.denom := by rw [inv_mul_cancel₀ hQa, mul_one]
  exact mul_right_cancel₀ (mul_ne_zero hQa hda) (h1.trans h2.symm)

private lemma ratEmbed_algebraMap {x d : D} (hxd : d * x - x * d = 1) (P : Polynomial ℂ) :
    ratEmbed hxd (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = aeval x P := by
  have h := ratEmbed_algebraMap_div hxd P 1 one_ne_zero
  simpa using h

private lemma ratEmbed_X {x d : D} (hxd : d * x - x * d = 1) :
    ratEmbed hxd RatFunc.X = x := by
  rw [show RatFunc.X = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X from rfl,
    ratEmbed_algebraMap, aeval_X]

private lemma ratEmbed_C {x d : D} (hxd : d * x - x * d = 1) (c : ℂ) :
    ratEmbed hxd (RatFunc.C c) = algebraMap ℂ D c := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

private lemma ratEmbed_injective {x d : D} (hxd : d * x - x * d = 1) :
    Function.Injective (ratEmbed hxd) :=
  RingHom.injective (ratEmbed hxd).toRingHom

private lemma ratEmbed_comm_x {x d : D} (hxd : d * x - x * d = 1) (f : RatFunc ℂ) :
    ratEmbed hxd f * x = x * ratEmbed hxd f := by
  have h := congrArg (ratEmbed hxd) (mul_comm f RatFunc.X)
  simpa only [map_mul, ratEmbed_X hxd] using h

private lemma ratEmbed_d_comm {x d : D} (hxd : d * x - x * d = 1) (f : RatFunc ℂ) :
    ∃ f' : RatFunc ℂ, d * ratEmbed hxd f = ratEmbed hxd f * d + ratEmbed hxd f' := by
  have hQ : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hQa : aeval x f.denom ≠ 0 := aeval_ne_zero hxd hQ
  have hP := weyl_comm_aeval hxd f.num
  have hD := weyl_comm_aeval hxd f.denom
  -- d * P = P * d + P', and d * Q⁻¹ = Q⁻¹ * d - Q' * Q⁻²
  have hQinv : d * (aeval x f.denom)⁻¹ =
      (aeval x f.denom)⁻¹ * d - aeval x f.denom.derivative * (aeval x f.denom)⁻¹ * (aeval x f.denom)⁻¹ := by
    have hmul : aeval x f.denom * (d * (aeval x f.denom)⁻¹) * aeval x f.denom =
        aeval x f.denom * ((aeval x f.denom)⁻¹ * d -
          aeval x f.denom.derivative * (aeval x f.denom)⁻¹ * (aeval x f.denom)⁻¹) * aeval x f.denom := by
      have hDQ : aeval x f.denom * d = d * aeval x f.denom - aeval x f.denom.derivative := by
        rw [← hD]; abel
      have hlhs : aeval x f.denom * (d * (aeval x f.denom)⁻¹) * aeval x f.denom =
          aeval x f.denom * d := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hQa, mul_one]
      have hrhs : aeval x f.denom * ((aeval x f.denom)⁻¹ * d -
          aeval x f.denom.derivative * (aeval x f.denom)⁻¹ * (aeval x f.denom)⁻¹) * aeval x f.denom =
          d * aeval x f.denom - aeval x f.denom.derivative := by
        rw [mul_sub, sub_mul]
        congr 1
        · rw [← mul_assoc, mul_inv_cancel₀ hQa, one_mul]
        · calc aeval x f.denom * (aeval x f.denom.derivative * (aeval x f.denom)⁻¹ *
                  (aeval x f.denom)⁻¹) * aeval x f.denom
              = (aeval x f.denom * aeval x f.denom.derivative) * (aeval x f.denom)⁻¹ *
                  ((aeval x f.denom)⁻¹ * aeval x f.denom) := by simp only [mul_assoc]
            _ = aeval x f.denom.derivative * (aeval x f.denom * (aeval x f.denom)⁻¹) * 1 := by
                rw [inv_mul_cancel₀ hQa, aeval_comm f.denom f.denom.derivative, mul_one, mul_one,
                  mul_assoc]
            _ = aeval x f.denom.derivative := by rw [mul_inv_cancel₀ hQa, mul_one, mul_one]
      rw [hlhs, hrhs, hDQ]
    exact mul_left_cancel₀ hQa (mul_right_cancel₀ hQa hmul)
  refine ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.num.derivative * f.denom - f.num * f.denom.derivative) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f.denom * f.denom), ?_⟩
  rw [ratEmbed_algebraMap_div hxd _ _ (mul_ne_zero hQ hQ)]
  change d * (aeval x f.num * (aeval x f.denom)⁻¹) =
    aeval x f.num * (aeval x f.denom)⁻¹ * d +
    aeval x (f.num.derivative * f.denom - f.num * f.denom.derivative) *
      (aeval x (f.denom * f.denom))⁻¹
  have hdP : d * aeval x f.num = aeval x f.num * d + aeval x f.num.derivative := by
    rw [← hP]; abel
  calc d * (aeval x f.num * (aeval x f.denom)⁻¹)
      = (d * aeval x f.num) * (aeval x f.denom)⁻¹ := by rw [mul_assoc]
    _ = (aeval x f.num * d + aeval x f.num.derivative) * (aeval x f.denom)⁻¹ := by rw [hdP]
    _ = aeval x f.num * (d * (aeval x f.denom)⁻¹) +
          aeval x f.num.derivative * (aeval x f.denom)⁻¹ := by rw [add_mul, mul_assoc]
    _ = aeval x f.num * ((aeval x f.denom)⁻¹ * d -
          aeval x f.denom.derivative * (aeval x f.denom)⁻¹ * (aeval x f.denom)⁻¹) +
          aeval x f.num.derivative * (aeval x f.denom)⁻¹ := by rw [hQinv]
    _ = aeval x f.num * (aeval x f.denom)⁻¹ * d +
          (aeval x f.num.derivative * (aeval x f.denom)⁻¹ -
            aeval x f.num * aeval x f.denom.derivative * (aeval x f.denom)⁻¹ * (aeval x f.denom)⁻¹) := by
          rw [mul_sub]; simp only [mul_assoc]; abel
    _ = aeval x f.num * (aeval x f.denom)⁻¹ * d +
          aeval x (f.num.derivative * f.denom - f.num * f.denom.derivative) *
            (aeval x (f.denom * f.denom))⁻¹ := by
          congr 1
          simp only [map_sub, map_mul, mul_inv_rev, sub_mul]
          congr 1
          · calc aeval x f.num.derivative * (aeval x f.denom)⁻¹
                = aeval x f.num.derivative * (aeval x f.denom * (aeval x f.denom)⁻¹) *
                    (aeval x f.denom)⁻¹ := by rw [mul_inv_cancel₀ hQa, mul_one]
              _ = aeval x f.num.derivative * aeval x f.denom *
                    ((aeval x f.denom)⁻¹ * (aeval x f.denom)⁻¹) := by simp only [mul_assoc]
          · simp only [mul_assoc]

/-! ### Part 3: Centralizer theorem `C_D(x) = ℂ(x)` via `K[d]` degree descent -/

omit [Algebra ℂ D] in
private lemma weyl_pow_d_comm_x {x d : D} (hxd : d * x - x * d = 1) (k : ℕ) :
    d ^ (k + 1) * x - x * d ^ (k + 1) = ((k + 1 : ℕ) : D) * d ^ k := by
  induction k with
  | zero => simpa using hxd
  | succ m ih =>
    have h1 : d ^ (m + 2) * x - x * d ^ (m + 2) =
        d * (d ^ (m + 1) * x - x * d ^ (m + 1)) + (d * x - x * d) * d ^ (m + 1) := by
      rw [pow_succ', mul_sub, sub_mul]
      simp only [mul_assoc]
      abel
    rw [h1, ih, hxd, one_mul]
    have hcomm : d * ((m + 1 : ℕ) : D) = ((m + 1 : ℕ) : D) * d := Nat.cast_commute (m + 1) d |>.symm
    rw [← mul_assoc, hcomm, mul_assoc, ← pow_succ']
    nth_rw 2 [← one_mul (d ^ (m + 1))]
    rw [← add_mul]
    push_cast
    rfl

private def inKd {x d : D} (hxd : d * x - x * d = 1) (m : ℕ) (z : D) : Prop :=
  ∃ c : Fin (m + 1) → RatFunc ℂ, z = ∑ i : Fin (m + 1), ratEmbed hxd (c i) * d ^ i.val

private lemma inKd_mono {x d : D} (hxd : d * x - x * d = 1) {m n : ℕ} (hmn : m ≤ n) {z : D}
    (hz : inKd hxd m z) : inKd hxd n z := by
  rcases hz with ⟨c, rfl⟩
  let g : ℕ → D := fun k => if h : k < m + 1 then ratEmbed hxd (c ⟨k, h⟩) * d ^ k else 0
  refine ⟨fun i => if h : i.val < m + 1 then c ⟨i.val, h⟩ else 0, ?_⟩
  have h1 : (∑ i : Fin (m + 1), ratEmbed hxd (c i) * d ^ i.val) = ∑ k ∈ Finset.range (m + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (m + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, dif_pos i.isLt]
  have h2 : (∑ i : Fin (n + 1),
      ratEmbed hxd (if h : i.val < m + 1 then c ⟨i.val, h⟩ else 0) * d ^ i.val) =
      ∑ k ∈ Finset.range (n + 1), g k := by
    rw [← Fin.sum_univ_eq_sum_range g (n + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < m + 1
    · simp only [g, dif_pos h]
    · simp only [g, dif_neg h, map_zero, zero_mul]
  rw [h1, h2]
  exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun k _ hk => by
    have hk' : ¬ k < m + 1 := fun h => hk (Finset.mem_range.mpr h)
    exact dif_neg hk'

private lemma inKd_zero_add {x d : D} (hxd : d * x - x * d = 1) (f : RatFunc ℂ) :
    inKd hxd 0 (ratEmbed hxd f) :=
  ⟨fun _ => f, by simp⟩

private lemma inKd_add {x d : D} (hxd : d * x - x * d = 1) {m n : ℕ} {a b : D}
    (ha : inKd hxd m a) (hb : inKd hxd n b) : inKd hxd (max m n) (a + b) := by
  rcases inKd_mono hxd (le_max_left m n) ha with ⟨ca, rfl⟩
  rcases inKd_mono hxd (le_max_right m n) hb with ⟨cb, rfl⟩
  refine ⟨fun i => ca i + cb i, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_mul]

private lemma inKd_mul_ratEmbed_left {x d : D} (hxd : d * x - x * d = 1) {m : ℕ} {a : D}
    (f : RatFunc ℂ) (ha : inKd hxd m a) : inKd hxd m (ratEmbed hxd f * a) := by
  rcases ha with ⟨c, rfl⟩
  refine ⟨fun i => f * c i, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

private lemma inKd_mul_d_right {x d : D} (hxd : d * x - x * d = 1) {m : ℕ} {a : D}
    (ha : inKd hxd m a) : inKd hxd (m + 1) (a * d) := by
  rcases ha with ⟨c, rfl⟩
  refine ⟨Fin.cases (0 : RatFunc ℂ) c, ?_⟩
  rw [Finset.sum_mul]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, map_zero, zero_mul, zero_add, Fin.cases_succ, Fin.val_succ, pow_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]

private lemma inKd_d_pow_mul_ratEmbed {x d : D} (hxd : d * x - x * d = 1) (k : ℕ) (f : RatFunc ℂ) :
    inKd hxd k (d ^ k * ratEmbed hxd f) := by
  induction k generalizing f with
  | zero =>
    simpa using inKd_zero_add hxd f
  | succ m ih =>
    rcases ratEmbed_d_comm hxd f with ⟨f', hf'⟩
    have h1 : d ^ (m + 1) * ratEmbed hxd f =
        (d ^ m * ratEmbed hxd f) * d + d ^ m * ratEmbed hxd f' := by
      rw [pow_succ, mul_assoc, hf', mul_add, mul_assoc]
    rw [h1]
    have hA : inKd hxd (m + 1) ((d ^ m * ratEmbed hxd f) * d) := inKd_mul_d_right hxd (ih f)
    have hB : inKd hxd (m + 1) (d ^ m * ratEmbed hxd f') :=
      inKd_mono hxd (Nat.le_succ m) (ih f')
    simpa [max_self] using inKd_add hxd hA hB

private lemma inKd_mul_d_pow {x d : D} (hxd : d * x - x * d = 1) {m : ℕ} {a : D}
    (ha : inKd hxd m a) (k : ℕ) : inKd hxd (m + k) (a * d ^ k) := by
  induction k with
  | zero => simpa using ha
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    simpa [Nat.add_assoc] using inKd_mul_d_right hxd ih

private lemma inKd_mul {x d : D} (hxd : d * x - x * d = 1) {m n : ℕ} {a b : D}
    (ha : inKd hxd m a) (hb : inKd hxd n b) : ∃ k, inKd hxd k (a * b) := by
  rcases ha with ⟨ca, rfl⟩
  rcases hb with ⟨cb, rfl⟩
  rw [Finset.sum_mul]
  have hsum : ∀ (S : Finset (Fin (m + 1))) (F : Fin (m + 1) → D),
      (∀ i ∈ S, ∃ k, inKd hxd k (F i)) → ∃ k, inKd hxd k (∑ i ∈ S, F i) := by
    classical
    intro S F hF
    induction S using Finset.induction with
    | empty => exact ⟨0, ⟨fun _ => 0, by simp⟩⟩
    | @insert a s has ih =>
      rcases hF a (Finset.mem_insert_self a s) with ⟨k1, hk1⟩
      rcases ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) with ⟨k2, hk2⟩
      rw [Finset.sum_insert has]
      exact ⟨max k1 k2, inKd_add hxd hk1 hk2⟩
  refine hsum Finset.univ _ fun i _ => ?_
  rw [Finset.mul_sum]
  have hsum2 : ∀ (S : Finset (Fin (n + 1))) (F : Fin (n + 1) → D),
      (∀ j ∈ S, ∃ k, inKd hxd k (F j)) → ∃ k, inKd hxd k (∑ j ∈ S, F j) := by
    classical
    intro S F hF
    induction S using Finset.induction with
    | empty => exact ⟨0, ⟨fun _ => 0, by simp⟩⟩
    | @insert a s has ih =>
      rcases hF a (Finset.mem_insert_self a s) with ⟨k1, hk1⟩
      rcases ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)) with ⟨k2, hk2⟩
      rw [Finset.sum_insert has]
      exact ⟨max k1 k2, inKd_add hxd hk1 hk2⟩
  refine hsum2 Finset.univ _ fun j _ => ?_
  have hstep : ratEmbed hxd (ca i) * d ^ i.val * (ratEmbed hxd (cb j) * d ^ j.val) =
      ratEmbed hxd (ca i) * ((d ^ i.val * ratEmbed hxd (cb j)) * d ^ j.val) := by
    simp only [mul_assoc]
  rw [hstep]
  exact ⟨i.val + j.val,
    inKd_mul_ratEmbed_left hxd (ca i)
      (inKd_mul_d_pow hxd (inKd_d_pow_mul_ratEmbed hxd i.val (cb j)) j.val)⟩

private lemma adjoin_subset_Kd {x d : D} (hxd : d * x - x * d = 1) {z : D}
    (hz : z ∈ Algebra.adjoin ℂ ({x, d} : Set D)) : ∃ m, inKd hxd m z := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases hy with rfl | rfl
    · exact ⟨0, ⟨fun _ => RatFunc.X, by simp [ratEmbed_X hxd]⟩⟩
    · refine ⟨1, ⟨fun i => if i.val = 1 then 1 else 0, ?_⟩⟩
      simp [Fin.sum_univ_two]
  · intro c
    exact ⟨0, ⟨fun _ => RatFunc.C c, by simp [ratEmbed_C hxd]⟩⟩
  · rintro a b _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, inKd_add hxd hm hn⟩
  · rintro a b _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact inKd_mul hxd hm hn

private lemma kd_comm_x {x d : D} (hxd : d * x - x * d = 1) (m : ℕ) (c : Fin (m + 2) → RatFunc ℂ) :
    (∑ i : Fin (m + 2), ratEmbed hxd (c i) * d ^ i.val) * x -
      x * (∑ i : Fin (m + 2), ratEmbed hxd (c i) * d ^ i.val) =
    ∑ j : Fin (m + 1), ratEmbed hxd (((j.val + 1 : ℕ) : RatFunc ℂ) * c j.succ) * d ^ j.val := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have h0 : ratEmbed hxd (c 0) * d ^ (0 : Fin (m + 2)).val * x -
      x * (ratEmbed hxd (c 0) * d ^ (0 : Fin (m + 2)).val) = 0 := by
    simp only [Fin.val_zero, pow_zero, mul_one, ratEmbed_comm_x, sub_self]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomm : x * (ratEmbed hxd (c j.succ) * d ^ (j.val + 1)) =
      ratEmbed hxd (c j.succ) * (x * d ^ (j.val + 1)) := by
    rw [← mul_assoc, ← ratEmbed_comm_x, mul_assoc]
  rw [Fin.val_succ, hcomm, mul_assoc, ← mul_sub, weyl_pow_d_comm_x hxd j.val]
  rw [map_mul, map_natCast, ← mul_assoc]
  congr 1
  exact (Nat.cast_commute (j.val + 1) (ratEmbed hxd (c j.succ))).symm

private lemma kd_linear_indep {x d : D} (hxd : d * x - x * d = 1) :
    ∀ (m : ℕ) (c : Fin (m + 1) → RatFunc ℂ),
      (∑ i : Fin (m + 1), ratEmbed hxd (c i) * d ^ i.val) = 0 → ∀ i, c i = 0 := by
  intro m
  induction m with
  | zero =>
    intro c hc i
    have h0 : ratEmbed hxd (c 0) = 0 := by simpa using hc
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact ratEmbed_injective hxd (by simpa using h0)
  | succ k ih =>
    intro c hc
    have hcx : (∑ i : Fin (k + 2), ratEmbed hxd (c i) * d ^ i.val) * x -
        x * (∑ i : Fin (k + 2), ratEmbed hxd (c i) * d ^ i.val) = 0 := by
      rw [hc, zero_mul, mul_zero, sub_zero]
    rw [kd_comm_x hxd k c] at hcx
    have hsucc : ∀ j : Fin (k + 1), c j.succ = 0 := by
      intro j
      have hj := ih (fun j => ((j.val + 1 : ℕ) : RatFunc ℂ) * c j.succ) hcx j
      have hne : ((j.val + 1 : ℕ) : RatFunc ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact (mul_eq_zero.mp hj).resolve_left hne
    have h0 : c 0 = 0 := by
      rw [Fin.sum_univ_succ] at hc
      have hrest : ∑ j : Fin (k + 1), ratEmbed hxd (c j.succ) * d ^ j.succ.val = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hsucc j, map_zero, zero_mul]
      rw [hrest, add_zero] at hc
      exact ratEmbed_injective hxd (by simpa using hc)
    intro i
    refine Fin.cases h0 hsucc i

private lemma centralizer_eq_ratEmbed {x d : D}
    (hwp : OMA.S_mo_458772_c2.weylPresentation D x d)
    {z : D} (hz : z * x = x * z) :
    ∃ f : RatFunc ℂ, z = ratEmbed hwp.1 f := by
  classical
  have hxd : d * x - x * d = 1 := hwp.1
  have hex : ∃ m : ℕ, ∃ a b : D, b ≠ 0 ∧ inKd hxd m b ∧ (∃ k, inKd hxd k a) ∧ z * b = a := by
    rcases hwp.2 z with ⟨a, ha, b, hb, hb0, rfl⟩
    rcases adjoin_subset_Kd hxd ha with ⟨ka, hka⟩
    rcases adjoin_subset_Kd hxd hb with ⟨kb, hkb⟩
    exact ⟨kb, a, b, hb0, hkb, ⟨ka, hka⟩, by rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, m = Nat.find hex := ⟨Nat.find hex, rfl⟩
  have hm : ∃ a b : D, b ≠ 0 ∧ inKd hxd m b ∧ (∃ k, inKd hxd k a) ∧ z * b = a :=
    hm_eq.symm ▸ Nat.find_spec hex
  have hmin_all : ∀ k < m, ¬ ∃ a b : D, b ≠ 0 ∧ inKd hxd k b ∧ (∃ r, inKd hxd r a) ∧ z * b = a := by
    intro k hk
    exact Nat.find_min hex (hm_eq ▸ hk)
  rcases hm with ⟨a, b, hb0, ⟨cb, hcb⟩, ⟨ka, ⟨ca, hca⟩⟩, hzb⟩
  cases m with
  | zero =>
    have hb_eq : b = ratEmbed hxd (cb 0) := by simpa using hcb
    have hcb0 : cb 0 ≠ 0 := fun h => hb0 (by rw [hb_eq, h, map_zero])
    have hax : a * x = x * a := by
      calc a * x = z * b * x := by rw [hzb]
        _ = z * (b * x) := by rw [mul_assoc]
        _ = z * (x * b) := by rw [hb_eq, ratEmbed_comm_x]
        _ = (z * x) * b := by rw [mul_assoc]
        _ = (x * z) * b := by rw [hz]
        _ = x * a := by rw [mul_assoc, hzb]
    have ha_rat : ∃ fa : RatFunc ℂ, a = ratEmbed hxd fa := by
      cases ka with
      | zero => exact ⟨ca 0, by simpa using hca⟩
      | succ k' =>
        have hcx : (∑ i : Fin (k' + 2), ratEmbed hxd (ca i) * d ^ i.val) * x -
            x * (∑ i : Fin (k' + 2), ratEmbed hxd (ca i) * d ^ i.val) = 0 := by
          rw [← hca, hax, sub_self]
        rw [kd_comm_x hxd k' ca] at hcx
        have hsucc : ∀ j : Fin (k' + 1), ca j.succ = 0 := by
          intro j
          have hj := kd_linear_indep hxd k' _ hcx j
          exact (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
        refine ⟨ca 0, ?_⟩
        rw [hca, Fin.sum_univ_succ]
        have hrest : ∑ j : Fin (k' + 1), ratEmbed hxd (ca j.succ) * d ^ j.succ.val = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hsucc j, map_zero, zero_mul]
        simpa [hrest]
    rcases ha_rat with ⟨fa, hfa⟩
    refine ⟨fa / cb 0, ?_⟩
    rw [map_div₀, ← hfa, ← hb_eq, ← hzb, mul_div_cancel_right₀ z hb0]
  | succ m' =>
    exfalso
    have hmin := hmin_all m' (Nat.lt_succ_self m')
    have hcb_m : cb (Fin.last (m' + 1)) ≠ 0 := by
      intro hlast
      apply hmin
      refine ⟨a, b, hb0, ⟨fun i => cb i.castSucc, ?_⟩, ⟨ka, ⟨ca, hca⟩⟩, hzb⟩
      rw [hcb, Fin.sum_univ_castSucc, hlast, map_zero, zero_mul, add_zero]
      rfl
    set b' := b * x - x * b
    set a' := a * x - x * a
    have hzb' : z * b' = a' := by
      calc z * (b * x - x * b) = (z * b) * x - (z * x) * b := by rw [mul_sub, mul_assoc, mul_assoc]
        _ = a * x - (x * z) * b := by rw [hzb, hz]
        _ = a * x - x * a := by rw [mul_assoc, hzb]
    have hb'_in : inKd hxd m' b' := by
      refine ⟨fun j => ((j.val + 1 : ℕ) : RatFunc ℂ) * cb j.succ, ?_⟩
      change b * x - x * b = _
      rw [hcb, kd_comm_x hxd m' cb]
    have hb'_ne : b' ≠ 0 := by
      intro hb'0
      have h1 : (∑ j : Fin (m' + 1),
          ratEmbed hxd (((j.val + 1 : ℕ) : RatFunc ℂ) * cb j.succ) * d ^ j.val) = 0 := by
        rw [← kd_comm_x hxd m' cb, ← hcb]; exact hb'0
      have hlast := kd_linear_indep hxd m' _ h1 (Fin.last m')
      have hne : ((m' + 1 : ℕ) : RatFunc ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      exact hcb_m ((mul_eq_zero.mp hlast).resolve_left hne)
    have ha'_in : ∃ k, inKd hxd k a' := by
      have hx_in : inKd hxd 0 x := ⟨fun _ => RatFunc.X, by simp [ratEmbed_X hxd]⟩
      rcases inKd_mul hxd ⟨ca, hca⟩ hx_in with ⟨k1, hk1⟩
      rcases inKd_mul hxd hx_in ⟨ca, hca⟩ with ⟨k2, hk2⟩
      have hneg : inKd hxd k2 (-(x * a)) := by
        have := inKd_mul_ratEmbed_left hxd (-1) hk2
        simpa [map_neg, map_one] using this
      exact ⟨max k1 k2, by simpa [a', sub_eq_add_neg] using inKd_add hxd hk1 hneg⟩
    exact hmin ⟨a', b', hb'_ne, hb'_in, ha'_in, hzb'⟩

/-! ### Part 4: Ore right-fraction preservation for Weyl pairs -/

private lemma aeval_mem_adjoin_pair (u p : D) (P : Polynomial ℂ) :
    aeval u P ∈ Algebra.adjoin ℂ ({u, p} : Set D) := by
  induction P using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add]; exact Subalgebra.add_mem _ hq hr
  | monomial n c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _
      (Algebra.subset_adjoin (by simp)) n) c

private lemma inv_aeval_mul_p {u p : D} (hup : p * u - u * p = 1)
    {W : Polynomial ℂ} (hW : W ≠ 0) :
    (aeval u W)⁻¹ * p =
      (p * aeval u W + aeval u W.derivative) * (aeval u W ^ 2)⁻¹ := by
  have hWa : aeval u W ≠ 0 := aeval_ne_zero hup hW
  have hW2 : aeval u W ^ 2 ≠ 0 := pow_ne_zero 2 hWa
  have hcomm := weyl_comm_aeval hup W
  have hWp : aeval u W * p = p * aeval u W - aeval u W.derivative := by
    rw [← hcomm]; abel
  have heq : aeval u W * ((aeval u W)⁻¹ * p) * aeval u W ^ 2 =
      aeval u W * ((p * aeval u W + aeval u W.derivative) * (aeval u W ^ 2)⁻¹) *
        aeval u W ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hWa, one_mul]
    rw [mul_assoc (aeval u W), mul_assoc (p * aeval u W + aeval u W.derivative),
      inv_mul_cancel₀ hW2, mul_one, mul_add, ← mul_assoc, hWp, sub_mul,
      aeval_comm W.derivative W, pow_two, mul_assoc]
    abel
  exact mul_left_cancel₀ hWa (mul_right_cancel₀ hW2 heq)

omit [Algebra ℂ D] in
private lemma pow_sub_mul_pow_inv {w : D} (hw : w ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    w ^ (b - a) * (w ^ b)⁻¹ = (w ^ a)⁻¹ := by
  have h : w ^ b = w ^ a * w ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  rw [h, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw), one_mul]

omit [Algebra ℂ D] in
private lemma pow_inv_mul_pow_of_le {w : D} (hw : w ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    (w ^ a)⁻¹ * w ^ b = w ^ (b - a) := by
  have h : w ^ b = w ^ a * w ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw), one_mul]

omit [Algebra ℂ D] in
private lemma pow_inv_mul_pow_of_gt {w : D} (hw : w ≠ 0) {a b : ℕ} (hab : b < a) :
    (w ^ a)⁻¹ * w ^ b = (w ^ (a - b))⁻¹ := by
  have h : w ^ a = w ^ b * w ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
  rw [h, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw), mul_one]

private lemma inv_pow_comm_adjoin {u p : D} (hup : p * u - u * p = 1)
    {W : Polynomial ℂ} (hW : W ≠ 0) :
    ∀ q ∈ Algebra.adjoin ℂ ({u, p} : Set D),
      ∀ n : ℕ, ∃ q' ∈ Algebra.adjoin ℂ ({u, p} : Set D), ∃ k : ℕ,
        (aeval u W ^ n)⁻¹ * q = q' * (aeval u W ^ k)⁻¹ := by
  set w := aeval u W
  have hw0 : w ≠ 0 := aeval_ne_zero hup hW
  have hw_mem : w ∈ Algebra.adjoin ℂ ({u, p} : Set D) := aeval_mem_adjoin_pair u p W
  have hw'_mem : aeval u W.derivative ∈ Algebra.adjoin ℂ ({u, p} : Set D) :=
    aeval_mem_adjoin_pair u p W.derivative
  have hpow_comm_w : ∀ (r : ℕ) (P : Polynomial ℂ), (w ^ r)⁻¹ * aeval u P = aeval u P * (w ^ r)⁻¹ := by
    intro r P
    rw [show w ^ r = aeval u (W ^ r) by rw [map_pow]]
    exact (comm_aeval_inv P (W ^ r)).symm
  have hp_case : ∀ n : ℕ, ∃ q' ∈ Algebra.adjoin ℂ ({u, p} : Set D), ∃ k : ℕ,
      (w ^ n)⁻¹ * p = q' * (w ^ k)⁻¹ := by
    intro n
    induction n with
    | zero =>
      exact ⟨p, Algebra.subset_adjoin (by simp), 0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨q1, hq1, k1, hk1⟩
      rw [show (w ^ (m + 1))⁻¹ = (w ^ m)⁻¹ * w⁻¹ by
            rw [pow_succ', mul_inv_rev],
          mul_assoc, inv_aeval_mul_p hup hW, ← mul_assoc, mul_add, ← mul_assoc, hk1,
          hpow_comm_w m W.derivative]
      have hcomm1 : (w ^ k1)⁻¹ * w = w * (w ^ k1)⁻¹ := hpow_comm_w k1 W
      rw [mul_assoc q1, hcomm1, ← mul_assoc q1]
      set K := max k1 m
      have hL : (q1 * w) * (w ^ k1)⁻¹ = (q1 * w * w ^ (K - k1)) * (w ^ K)⁻¹ := by
        rw [mul_assoc (q1 * w), pow_sub_mul_pow_inv hw0 (le_max_left k1 m)]
      have hR : aeval u W.derivative * (w ^ m)⁻¹ =
          (aeval u W.derivative * w ^ (K - m)) * (w ^ K)⁻¹ := by
        rw [mul_assoc, pow_sub_mul_pow_inv hw0 (le_max_right k1 m)]
      rw [hL, hR, ← add_mul, mul_assoc]
      have hden : (w ^ K)⁻¹ * (w ^ 2)⁻¹ = (w ^ (K + 2))⁻¹ := by
        rw [show (w ^ K)⁻¹ * (w ^ 2)⁻¹ = (w ^ 2)⁻¹ * (w ^ K)⁻¹ by
          rw [show w ^ 2 = aeval u (W ^ 2) by rw [map_pow],
              show w ^ K = aeval u (W ^ K) by rw [map_pow]]
          exact comm_inv_aeval_inv (W ^ K) (W ^ 2), ← mul_inv_rev, ← pow_add]
      rw [hden]
      refine ⟨q1 * w * w ^ (K - k1) + aeval u W.derivative * w ^ (K - m), ?_, K + 2, rfl⟩
      exact Subalgebra.add_mem _
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hq1 hw_mem) (Subalgebra.pow_mem _ hw_mem _))
        (Subalgebra.mul_mem _ hw'_mem (Subalgebra.pow_mem _ hw_mem _))
  intro q hq
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hq
  · intro y hy n
    rcases hy with hy | hy
    · subst hy
      refine ⟨y, Algebra.subset_adjoin (by simp), n, ?_⟩
      simpa using hpow_comm_w n Polynomial.X
    · subst hy
      exact hp_case n
  · intro c n
    refine ⟨algebraMap ℂ D c, Subalgebra.algebraMap_mem _ c, n, ?_⟩
    exact (Algebra.commutes c (w ^ n)⁻¹).symm
  · intro a b _ _ iha ihb n
    rcases iha n with ⟨a', ha', ka, hka⟩
    rcases ihb n with ⟨b', hb', kb, hkb⟩
    set K := max ka kb
    have hA : a' * (w ^ ka)⁻¹ = (a' * w ^ (K - ka)) * (w ^ K)⁻¹ := by
      rw [mul_assoc, pow_sub_mul_pow_inv hw0 (le_max_left ka kb)]
    have hB : b' * (w ^ kb)⁻¹ = (b' * w ^ (K - kb)) * (w ^ K)⁻¹ := by
      rw [mul_assoc, pow_sub_mul_pow_inv hw0 (le_max_right ka kb)]
    refine ⟨a' * w ^ (K - ka) + b' * w ^ (K - kb),
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha' (Subalgebra.pow_mem _ hw_mem _))
        (Subalgebra.mul_mem _ hb' (Subalgebra.pow_mem _ hw_mem _)), K, ?_⟩
    rw [mul_add, hka, hkb, hA, hB, add_mul]
  · intro a b _ _ iha ihb n
    rcases iha n with ⟨a', ha', ka, hka⟩
    rcases ihb ka with ⟨b', hb', kb, hkb⟩
    refine ⟨a' * b', Subalgebra.mul_mem _ ha' hb', kb, ?_⟩
    rw [← mul_assoc, hka, mul_assoc, hkb, ← mul_assoc]

private lemma weylPresentation_of_localized {x d u p : D}
    (hwp : OMA.S_mo_458772_c2.weylPresentation D x d)
    (hup : p * u - u * p = 1)
    {W : Polynomial ℂ} (hW : W ≠ 0)
    (hx : ∃ q ∈ Algebra.adjoin ℂ ({u, p} : Set D), ∃ k : ℕ, x = q * (aeval u W ^ k)⁻¹)
    (hd : ∃ q ∈ Algebra.adjoin ℂ ({u, p} : Set D), ∃ k : ℕ, d = q * (aeval u W ^ k)⁻¹) :
    OMA.S_mo_458772_c2.weylPresentation D u p := by
  set A := Algebra.adjoin ℂ ({u, p} : Set D)
  set w := aeval u W
  have hw0 : w ≠ 0 := aeval_ne_zero hup hW
  have hw_mem : w ∈ A := aeval_mem_adjoin_pair u p W
  have hsub : ∀ z ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ q ∈ A, ∃ k : ℕ, z = q * (w ^ k)⁻¹ := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro y hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hd
    · intro c
      exact ⟨algebraMap ℂ D c, Subalgebra.algebraMap_mem _ c, 0, by simp⟩
    · rintro a b _ _ ⟨qa, hqa, ka, rfl⟩ ⟨qb, hqb, kb, rfl⟩
      set K := max ka kb
      have hA : qa * (w ^ ka)⁻¹ = (qa * w ^ (K - ka)) * (w ^ K)⁻¹ := by
        rw [mul_assoc, pow_sub_mul_pow_inv hw0 (le_max_left ka kb)]
      have hB : qb * (w ^ kb)⁻¹ = (qb * w ^ (K - kb)) * (w ^ K)⁻¹ := by
        rw [mul_assoc, pow_sub_mul_pow_inv hw0 (le_max_right ka kb)]
      exact ⟨qa * w ^ (K - ka) + qb * w ^ (K - kb),
        Subalgebra.add_mem _ (Subalgebra.mul_mem _ hqa (Subalgebra.pow_mem _ hw_mem _))
          (Subalgebra.mul_mem _ hqb (Subalgebra.pow_mem _ hw_mem _)), K,
        by rw [hA, hB, ← add_mul]⟩
    · rintro a b _ _ ⟨qa, hqa, ka, rfl⟩ ⟨qb, hqb, kb, rfl⟩
      rcases inv_pow_comm_adjoin hup hW qb hqb ka with ⟨qb', hqb', k', hk'⟩
      refine ⟨qa * qb', Subalgebra.mul_mem _ hqa hqb', k' + kb, ?_⟩
      calc qa * (w ^ ka)⁻¹ * (qb * (w ^ kb)⁻¹)
          = qa * ((w ^ ka)⁻¹ * qb) * (w ^ kb)⁻¹ := by simp only [mul_assoc]
        _ = qa * (qb' * (w ^ k')⁻¹) * (w ^ kb)⁻¹ := by rw [hk']
        _ = qa * qb' * ((w ^ k')⁻¹ * (w ^ kb)⁻¹) := by simp only [mul_assoc]
        _ = qa * qb' * (w ^ (k' + kb))⁻¹ := by
            congr 1
            rw [show (w ^ k')⁻¹ * (w ^ kb)⁻¹ = (w ^ kb)⁻¹ * (w ^ k')⁻¹ by
              rw [show w ^ k' = aeval u (W ^ k') by rw [map_pow],
                  show w ^ kb = aeval u (W ^ kb) by rw [map_pow]]
              exact comm_inv_aeval_inv (W ^ k') (W ^ kb),
              ← mul_inv_rev, ← pow_add]
  refine ⟨hup, fun z => ?_⟩
  rcases hwp.2 z with ⟨P, hP, Q, hQ, hQ0, rfl⟩
  rcases hsub P hP with ⟨p1, hp1, k1, rfl⟩
  rcases hsub Q hQ with ⟨p2, hp2, k2, rfl⟩
  have hp20 : p2 ≠ 0 := fun h => hQ0 (by simp [h])
  rw [mul_inv_rev, inv_inv]
  by_cases hk : k1 ≤ k2
  · refine ⟨p1 * w ^ (k2 - k1), Subalgebra.mul_mem _ hp1 (Subalgebra.pow_mem _ hw_mem _),
      p2, hp2, hp20, ?_⟩
    calc p1 * (w ^ k1)⁻¹ * (w ^ k2 * p2⁻¹)
        = p1 * ((w ^ k1)⁻¹ * w ^ k2) * p2⁻¹ := by simp only [mul_assoc]
      _ = p1 * w ^ (k2 - k1) * p2⁻¹ := by rw [pow_inv_mul_pow_of_le hw0 hk]
  · have hk' : k2 < k1 := Nat.lt_of_not_ge hk
    refine ⟨p1, hp1, p2 * w ^ (k1 - k2),
      Subalgebra.mul_mem _ hp2 (Subalgebra.pow_mem _ hw_mem _),
      mul_ne_zero hp20 (pow_ne_zero _ hw0), ?_⟩
    calc p1 * (w ^ k1)⁻¹ * (w ^ k2 * p2⁻¹)
        = p1 * ((w ^ k1)⁻¹ * w ^ k2) * p2⁻¹ := by simp only [mul_assoc]
      _ = p1 * ((w ^ (k1 - k2))⁻¹ * p2⁻¹) := by rw [pow_inv_mul_pow_of_gt hw0 hk', mul_assoc]
      _ = p1 * (p2 * w ^ (k1 - k2))⁻¹ := by rw [mul_inv_rev]

/-! ### Part 5: Möbius coordinate change of Weyl presentation -/

private lemma mobius_weylPresentation {x d : D}
    (hwp : OMA.S_mo_458772_c2.weylPresentation D x d)
    {a b c e : ℂ} (hdet : a * e - b * c ≠ 0) :
    let den := c • x + algebraMap ℂ D e
    let u := (a • x + algebraMap ℂ D b) * den⁻¹
    let du := (a * e - b * c)⁻¹ • (den ^ 2 * d)
    OMA.S_mo_458772_c2.weylPresentation D u du := by
  intro den u du
  have hxd : d * x - x * d = 1 := hwp.1
  set Pnum : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  set Pden : Polynomial ℂ := Polynomial.C c * Polynomial.X + Polynomial.C e
  have hPnum : aeval x Pnum = a • x + algebraMap ℂ D b := by
    simp [Pnum, Algebra.smul_def]
  have hPden : aeval x Pden = den := by
    simp [Pden, den, Algebra.smul_def]
  have hPden_ne : Pden ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa [Pden] using this
    have he0 : e = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 0) h0
      simpa [Pden] using this
    exact hdet (by simp [hc0, he0])
  have hden0 : den ≠ 0 := by
    rw [← hPden]; exact aeval_ne_zero hxd hPden_ne
  -- Compute [d, u] = (a*e - b*c) • den⁻²
  have hd_num : d * (a • x + algebraMap ℂ D b) - (a • x + algebraMap ℂ D b) * d =
      algebraMap ℂ D a := by
    have h := weyl_comm_aeval hxd Pnum
    rw [hPnum] at h
    simpa [Pnum, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X] using h
  have hd_den : d * den - den * d = algebraMap ℂ D c := by
    have h := weyl_comm_aeval hxd Pden
    rw [hPden] at h
    simpa [Pden, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X] using h
  have hd_den_inv : d * den⁻¹ = den⁻¹ * d - algebraMap ℂ D c * den⁻¹ * den⁻¹ := by
    have hmul : den * (d * den⁻¹) * den =
        den * (den⁻¹ * d - algebraMap ℂ D c * den⁻¹ * den⁻¹) * den := by
      have h1 : den * d = d * den - algebraMap ℂ D c := by rw [← hd_den]; abel
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hden0, mul_one, mul_sub, sub_mul,
        ← mul_assoc, mul_inv_cancel₀ hden0, one_mul]
      have h2 : den * (algebraMap ℂ D c * den⁻¹ * den⁻¹) * den = algebraMap ℂ D c := by
        calc den * (algebraMap ℂ D c * den⁻¹ * den⁻¹) * den
            = (den * algebraMap ℂ D c) * den⁻¹ * (den⁻¹ * den) := by simp only [mul_assoc]
          _ = algebraMap ℂ D c * (den * den⁻¹) * 1 := by
              rw [inv_mul_cancel₀ hden0, ← Algebra.commutes c den, mul_one, mul_one, mul_assoc]
          _ = algebraMap ℂ D c := by rw [mul_inv_cancel₀ hden0, mul_one, mul_one]
      rw [h2, h1]
    exact mul_left_cancel₀ hden0 (mul_right_cancel₀ hden0 hmul)
  have hcomm_num_den : (a • x + algebraMap ℂ D b) * den = den * (a • x + algebraMap ℂ D b) := by
    rw [← hPnum, ← hPden]; exact aeval_comm Pnum Pden
  have hcomm_u_den : den ^ 2 * u = u * den ^ 2 := by
    have h1 : den * u = u * den := by
      change den * ((a • x + algebraMap ℂ D b) * den⁻¹) = (a • x + algebraMap ℂ D b) * den⁻¹ * den
      rw [← mul_assoc, ← hcomm_num_den, mul_assoc, mul_inv_cancel₀ hden0, mul_one,
        mul_assoc, inv_mul_cancel₀ hden0, mul_one]
    rw [pow_two, mul_assoc, h1, ← mul_assoc, h1, mul_assoc]
  have hdu_comm : d * u - u * d = (a * e - b * c) • (den ^ 2)⁻¹ := by
    have hd_num' : d * (a • x + algebraMap ℂ D b) =
        (a • x + algebraMap ℂ D b) * d + algebraMap ℂ D a := by
      rw [← hd_num]; abel
    have hstep : d * u - u * d =
        algebraMap ℂ D a * den⁻¹ - (a • x + algebraMap ℂ D b) * algebraMap ℂ D c * den⁻¹ * den⁻¹ := by
      change d * ((a • x + algebraMap ℂ D b) * den⁻¹) -
        (a • x + algebraMap ℂ D b) * den⁻¹ * d = _
      rw [← mul_assoc, hd_num', add_mul, mul_assoc, hd_den_inv, mul_sub]
      simp only [mul_assoc]
      abel
    rw [hstep]
    have hdet_eq : algebraMap ℂ D a * den - (a • x + algebraMap ℂ D b) * algebraMap ℂ D c =
        algebraMap ℂ D (a * e - b * c) := by
      simp only [den, Algebra.smul_def, mul_add, add_mul, map_sub, map_mul]
      have h1 : algebraMap ℂ D a * (algebraMap ℂ D c * x) =
          algebraMap ℂ D a * x * algebraMap ℂ D c := by
        rw [← mul_assoc, ← map_mul, mul_comm a c, map_mul, mul_assoc]
        exact Algebra.commutes c (algebraMap ℂ D a * x)
      rw [h1]
      abel
    calc algebraMap ℂ D a * den⁻¹ - (a • x + algebraMap ℂ D b) * algebraMap ℂ D c * den⁻¹ * den⁻¹
        = (algebraMap ℂ D a * den) * (den⁻¹ * den⁻¹) -
            (a • x + algebraMap ℂ D b) * algebraMap ℂ D c * (den⁻¹ * den⁻¹) := by
          congr 1
          · calc algebraMap ℂ D a * den⁻¹
                = algebraMap ℂ D a * (den * den⁻¹) * den⁻¹ := by
                  rw [mul_inv_cancel₀ hden0, mul_one]
              _ = algebraMap ℂ D a * den * (den⁻¹ * den⁻¹) := by simp only [mul_assoc]
          · simp only [mul_assoc]
      _ = (algebraMap ℂ D a * den - (a • x + algebraMap ℂ D b) * algebraMap ℂ D c) *
            (den⁻¹ * den⁻¹) := by rw [← sub_mul]
      _ = algebraMap ℂ D (a * e - b * c) * (den ^ 2)⁻¹ := by
          rw [hdet_eq, pow_two, mul_inv_rev]
      _ = (a * e - b * c) • (den ^ 2)⁻¹ := by rw [Algebra.smul_def]
  have hup : du * u - u * du = 1 := by
    have h1 : du * u - u * du = (a * e - b * c)⁻¹ • (den ^ 2 * (d * u - u * d)) := by
      simp only [du, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      congr 1
      calc den ^ 2 * d * u - u * (den ^ 2 * d)
          = den ^ 2 * (d * u) - (u * den ^ 2) * d := by simp only [mul_assoc]
        _ = den ^ 2 * (d * u) - (den ^ 2 * u) * d := by rw [hcomm_u_den]
        _ = den ^ 2 * (d * u - u * d) := by rw [mul_sub, mul_assoc]
    rw [h1, hdu_comm, mul_smul_comm, smul_smul, inv_mul_cancel₀ hdet, one_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hden0)]
  set W : Polynomial ℂ := Polynomial.C a - Polynomial.C c * Polynomial.X
  have hW_ne : W ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa [W] using this
    have ha0 : a = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 0) h0
      simpa [W] using this
    exact hdet (by simp [ha0, hc0])
  have hw_eq : aeval u W = (a * e - b * c) • den⁻¹ := by
    simp only [W, map_sub, map_mul, aeval_C, aeval_X, u]
    have h1 : algebraMap ℂ D a - algebraMap ℂ D c * ((a • x + algebraMap ℂ D b) * den⁻¹) =
        (algebraMap ℂ D a * den - algebraMap ℂ D c * (a • x + algebraMap ℂ D b)) * den⁻¹ := by
      rw [sub_mul, mul_assoc, mul_inv_cancel₀ hden0, mul_one, mul_assoc]
    rw [h1]
    have h2 : algebraMap ℂ D a * den - algebraMap ℂ D c * (a • x + algebraMap ℂ D b) =
        algebraMap ℂ D (a * e - b * c) := by
      simp only [den, Algebra.smul_def, mul_add, map_sub, map_mul]
      have hca : algebraMap ℂ D a * (algebraMap ℂ D c * x) =
          algebraMap ℂ D c * (algebraMap ℂ D a * x) := by
        rw [← mul_assoc, ← map_mul, mul_comm a c, map_mul, mul_assoc]
      have hcb : algebraMap ℂ D c * algebraMap ℂ D b = algebraMap ℂ D b * algebraMap ℂ D c := by
        rw [← map_mul, mul_comm c b, map_mul]
      rw [hca, hcb]
      abel
    rw [h2, Algebra.smul_def]
  have hw0 : aeval u W ≠ 0 := aeval_ne_zero hup hW_ne
  have hx_loc : ∃ q ∈ Algebra.adjoin ℂ ({u, du} : Set D), ∃ k : ℕ, x = q * (aeval u W ^ k)⁻¹ := by
    refine ⟨e • u - algebraMap ℂ D b,
      Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) e)
        (Subalgebra.algebraMap_mem _ b), 1, ?_⟩
    rw [pow_one]
    have hmul : (e • u - algebraMap ℂ D b) = x * aeval u W := by
      rw [hw_eq]
      have h1 : e • u - algebraMap ℂ D b =
          (algebraMap ℂ D e * (a • x + algebraMap ℂ D b) - algebraMap ℂ D b * den) * den⁻¹ := by
        rw [sub_mul, mul_assoc (algebraMap ℂ D b) den den⁻¹, mul_inv_cancel₀ hden0, mul_one]
        simp only [u, Algebra.smul_def, mul_assoc]
      rw [h1]
      have h2 : algebraMap ℂ D e * (a • x + algebraMap ℂ D b) - algebraMap ℂ D b * den =
          x * algebraMap ℂ D (a * e - b * c) := by
        simp only [den, Algebra.smul_def, mul_add, map_sub, map_mul, mul_sub]
        have h1' : algebraMap ℂ D e * (algebraMap ℂ D a * x) =
            x * (algebraMap ℂ D a * algebraMap ℂ D e) := by
          rw [← mul_assoc, ← map_mul, mul_comm e a, Algebra.commutes (a * e) x, map_mul]
        have h2' : algebraMap ℂ D b * (algebraMap ℂ D c * x) =
            x * (algebraMap ℂ D b * algebraMap ℂ D c) := by
          rw [← mul_assoc, ← map_mul, Algebra.commutes (b * c) x, map_mul]
        have h3' : algebraMap ℂ D e * algebraMap ℂ D b = algebraMap ℂ D b * algebraMap ℂ D e := by
          rw [← map_mul, mul_comm e b, map_mul]
        rw [h1', h2', h3']
        abel
      rw [h2, Algebra.smul_def, mul_assoc]
    rw [hmul, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have hd_loc : ∃ q ∈ Algebra.adjoin ℂ ({u, du} : Set D), ∃ k : ℕ, d = q * (aeval u W ^ k)⁻¹ := by
    have hd_eq : d = (a * e - b * c)⁻¹ • (aeval u W ^ 2 * du) := by
      have h1 : aeval u W ^ 2 = ((a * e - b * c) ^ 2) • (den ^ 2)⁻¹ := by
        rw [hw_eq, pow_two, pow_two, smul_mul_smul_comm, ← mul_inv_rev, ← pow_two, ← pow_two]
      rw [h1]
      simp only [du, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [← mul_assoc (den ^ 2)⁻¹ (den ^ 2) d, inv_mul_cancel₀ (pow_ne_zero 2 hden0), one_mul]
      have hscal : (a * e - b * c)⁻¹ * ((a * e - b * c)⁻¹ * (a * e - b * c) ^ 2) = 1 := by
        field_simp [hdet]
      rw [hscal, one_smul]
    refine ⟨(a * e - b * c)⁻¹ • (aeval u W ^ 2 * du), ?_, 0, by rw [pow_zero, inv_one, mul_one]; exact hd_eq⟩
    exact Subalgebra.smul_mem _
      (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (aeval_mem_adjoin_pair u du W) 2)
        (Algebra.subset_adjoin (by simp))) _
  exact weylPresentation_of_localized hwp hup hW_ne hx_loc hd_loc

/-! ### Part 6: Gauge shift and twisted coboundary averaging -/

private lemma gauge_shift_weylPresentation {u du : D}
    (hwp : OMA.S_mo_458772_c2.weylPresentation D u du) (f : RatFunc ℂ) :
    OMA.S_mo_458772_c2.weylPresentation D u (du + ratEmbed hwp.1 f) := by
  set p := du + ratEmbed hwp.1 f
  have hup : p * u - u * p = 1 := by
    have h1 : du * u - u * du = 1 := hwp.1
    calc p * u - u * p = du * u - u * du := by
          simp only [p, add_mul, mul_add, ratEmbed_comm_x hwp.1 f]
          abel
      _ = 1 := h1
  have hQ : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hQa : aeval u f.denom ≠ 0 := aeval_ne_zero hup hQ
  have hu_loc : ∃ q ∈ Algebra.adjoin ℂ ({u, p} : Set D), ∃ k : ℕ, u = q * (aeval u f.denom ^ k)⁻¹ :=
    ⟨u, Algebra.subset_adjoin (by simp), 0, by simp⟩
  have hdu_loc : ∃ q ∈ Algebra.adjoin ℂ ({u, p} : Set D), ∃ k : ℕ, du = q * (aeval u f.denom ^ k)⁻¹ := by
    refine ⟨p * aeval u f.denom - aeval u f.num,
      Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp)) (aeval_mem_adjoin_pair u p f.denom))
        (aeval_mem_adjoin_pair u p f.num), 1, ?_⟩
    rw [pow_one, sub_mul, mul_assoc, mul_inv_cancel₀ hQa, mul_one]
    change du = (du + aeval u f.num * (aeval u f.denom)⁻¹) - aeval u f.num * (aeval u f.denom)⁻¹
    abel
  exact weylPresentation_of_localized hwp hup hQ hu_loc hdu_loc

private lemma sigma_preserves_ratEmbed_range {x d : D} (hxd : d * x - x * d = 1)
    (σ : D ≃ₐ[ℂ] D) (f₀ : RatFunc ℂ) (hσx : σ x = ratEmbed hxd f₀) :
    ∀ f : RatFunc ℂ, ∃ g : RatFunc ℂ, σ (ratEmbed hxd f) = ratEmbed hxd g := by
  have hpoly : ∀ P : Polynomial ℂ, ∃ g : RatFunc ℂ, σ (aeval x P) = ratEmbed hxd g := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rcases hp with ⟨gp, hgp⟩
      rcases hq with ⟨gq, hgq⟩
      exact ⟨gp + gq, by rw [map_add, map_add, hgp, hgq, map_add]⟩
    | monomial n c =>
      refine ⟨RatFunc.C c * f₀ ^ n, ?_⟩
      simp only [aeval_monomial, map_mul, map_pow, AlgEquiv.commutes, hσx, ratEmbed_C]
  intro f
  rcases hpoly f.num with ⟨gn, hgn⟩
  rcases hpoly f.denom with ⟨gd, hgd⟩
  have hgd0 : gd ≠ 0 := by
    intro h0
    have hd0 : aeval x f.denom ≠ 0 := aeval_ne_zero hxd (RatFunc.denom_ne_zero f)
    have hσ0 : σ (aeval x f.denom) ≠ 0 := fun h => hd0 (σ.injective (by simpa using h))
    rw [hgd, h0, map_zero] at hσ0
    exact hσ0 rfl
  refine ⟨gn / gd, ?_⟩
  change σ (aeval x f.num * (aeval x f.denom)⁻¹) = _
  rw [map_mul, map_inv₀, hgn, hgd, map_div₀, div_eq_mul_inv]

private noncomputable def restrictRatEquiv {x d : D} (hxd : d * x - x * d = 1)
    (σ : D ≃ₐ[ℂ] D) {n : ℕ} (hn : 0 < n) (hσn : σ ^ n = 1)
    (f₀ : RatFunc ℂ) (hσx : σ x = ratEmbed hxd f₀) : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ := by
  classical
  have hpres := sigma_preserves_ratEmbed_range hxd σ f₀ hσx
  let φ := ratEmbed hxd
  have hinj := ratEmbed_injective hxd
  let τFun : RatFunc ℂ → RatFunc ℂ := fun f => Classical.choose (hpres f)
  have hτ : ∀ f, φ (τFun f) = σ (φ f) := fun f => (Classical.choose_spec (hpres f)).symm
  have hτ_iter : ∀ k f, φ (τFun^[k] f) = (σ ^ k) (φ f) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [Function.iterate_succ_apply', hτ, ih, pow_succ', AlgEquiv.mul_apply]
  have hτ_inv : ∀ f, τFun^[n] f = f := by
    intro f
    apply hinj
    rw [hτ_iter, hσn]
    rfl
  let τInv : RatFunc ℂ → RatFunc ℂ := τFun^[n - 1]
  have hleft : Function.LeftInverse τInv τFun := by
    intro f
    change τFun^[n - 1] (τFun f) = f
    rw [← Function.iterate_succ_apply τFun (n - 1) f, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact hτ_inv f
  have hright : Function.RightInverse τInv τFun := by
    intro f
    change τFun (τFun^[n - 1] f) = f
    rw [← Function.iterate_succ_apply' τFun (n - 1) f, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact hτ_inv f
  exact
    { toFun := τFun
      invFun := τInv
      left_inv := hleft
      right_inv := hright
      map_mul' := fun a b => hinj (by rw [map_mul, hτ, hτ, hτ, map_mul, map_mul])
      map_add' := fun a b => hinj (by rw [map_add, hτ, hτ, hτ, map_add, map_add])
      commutes' := fun c => hinj (by rw [hτ, AlgHom.commutes, AlgEquiv.commutes]) }

private lemma restrictRatEquiv_spec {x d : D} (hxd : d * x - x * d = 1)
    (σ : D ≃ₐ[ℂ] D) {n : ℕ} (hn : 0 < n) (hσn : σ ^ n = 1)
    (f₀ : RatFunc ℂ) (hσx : σ x = ratEmbed hxd f₀) (f : RatFunc ℂ) :
    ratEmbed hxd (restrictRatEquiv hxd σ hn hσn f₀ hσx f) = σ (ratEmbed hxd f) := by
  classical
  exact (Classical.choose_spec (sigma_preserves_ratEmbed_range hxd σ f₀ hσx f)).symm

private lemma restrictRatEquiv_pow_eq_one {x d : D} (hxd : d * x - x * d = 1)
    (σ : D ≃ₐ[ℂ] D) {n : ℕ} (hn : 0 < n) (hσn : σ ^ n = 1)
    (f₀ : RatFunc ℂ) (hσx : σ x = ratEmbed hxd f₀) :
    (restrictRatEquiv hxd σ hn hσn f₀ hσx) ^ n = 1 := by
  set τ := restrictRatEquiv hxd σ hn hσn f₀ hσx
  have hiter : ∀ k f, ratEmbed hxd ((τ ^ k) f) = (σ ^ k) (ratEmbed hxd f) := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [pow_succ', AlgEquiv.mul_apply, restrictRatEquiv_spec, ih, pow_succ', AlgEquiv.mul_apply]
  ext f
  apply ratEmbed_injective hxd
  rw [hiter, hσn]
  rfl

private lemma adjoin_invariant_of_eigenvectors {u p : D} (σ : D ≃ₐ[ℂ] D) {ζ : ℂ} (hζ : ζ ≠ 0)
    (hσu : σ u = ζ • u) (hσp : σ p = ζ⁻¹ • p) :
    σ '' (Algebra.adjoin ℂ ({u, p} : Set D) : Set D) =
      (Algebra.adjoin ℂ ({u, p} : Set D) : Set D) := by
  have hfwd : ∀ z ∈ Algebra.adjoin ℂ ({u, p} : Set D), σ z ∈ Algebra.adjoin ℂ ({u, p} : Set D) := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro y hy
      rcases hy with rfl | rfl
      · rw [hσu]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) ζ
      · rw [hσp]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) ζ⁻¹
    · intro c
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ c
    · intro a b _ _ ha hb
      rw [map_add]; exact Subalgebra.add_mem _ ha hb
    · intro a b _ _ ha hb
      rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  have hbwd : ∀ z ∈ Algebra.adjoin ℂ ({u, p} : Set D),
      σ.symm z ∈ Algebra.adjoin ℂ ({u, p} : Set D) := by
    have hinv_u : σ.symm u = ζ⁻¹ • u := by
      apply σ.injective
      rw [AlgEquiv.apply_symm_apply, map_smul, hσu, smul_smul, inv_mul_cancel₀ hζ, one_smul]
    have hinv_p : σ.symm p = ζ • p := by
      apply σ.injective
      rw [AlgEquiv.apply_symm_apply, map_smul, hσp, smul_smul, mul_inv_cancel₀ hζ, one_smul]
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro y hy
      rcases hy with rfl | rfl
      · rw [hinv_u]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) ζ⁻¹
      · rw [hinv_p]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) ζ
    · intro c
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ c
    · intro a b _ _ ha hb
      rw [map_add]; exact Subalgebra.add_mem _ ha hb
    · intro a b _ _ ha hb
      rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hfwd w hw
  · intro hz
    exact ⟨σ.symm z, hbwd z hz, AlgEquiv.apply_symm_apply σ z⟩

private lemma twisted_coboundary {u du : D}
    (hwp : OMA.S_mo_458772_c2.weylPresentation D u du)
    (σ : D ≃ₐ[ℂ] D) {n : ℕ} (hn : 0 < n) (hσn : σ ^ n = 1)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hζn : ζ ^ n = 1) (hσu : σ u = ζ • u) :
    ∃ f : RatFunc ℂ, σ (du + ratEmbed hwp.1 f) = ζ⁻¹ • (du + ratEmbed hwp.1 f) := by
  have hup : du * u - u * du = 1 := hwp.1
  have hgu : (σ du - ζ⁻¹ • du) * u = u * (σ du - ζ⁻¹ • du) := by
    have h1 : σ (du * u - u * du) = 1 := by rw [hup, map_one]
    rw [map_sub, map_mul, map_mul, hσu, mul_smul_comm, smul_mul_assoc, ← smul_sub] at h1
    have h2 : σ du * u - u * σ du = ζ⁻¹ • (1 : D) := by
      have h3 := congrArg (fun z : D => ζ⁻¹ • z) h1
      simpa [smul_smul, inv_mul_cancel₀ hζ] using h3
    have h4 : (σ du - ζ⁻¹ • du) * u - u * (σ du - ζ⁻¹ • du) = 0 := by
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      have hre : σ du * u - ζ⁻¹ • (du * u) - (u * σ du - ζ⁻¹ • (u * du)) =
          (σ du * u - u * σ du) - ζ⁻¹ • (du * u - u * du) := by
        rw [smul_sub]; abel
      rw [hre, h2, hup, sub_self]
    exact sub_eq_zero.mp h4
  rcases centralizer_eq_ratEmbed hwp hgu with ⟨g, hg⟩
  -- T z := ζ • σ z has T^n = id and T du = du + ζ • g
  let T : D → D := fun z => ζ • σ z
  have hT_smul : ∀ (c : ℂ) (a : D), T (c • a) = c • T a := fun c a => by
    simp only [T, map_smul]
    exact smul_comm ζ c (σ a)
  have hT_sum : ∀ (S : Finset ℕ) (F : ℕ → D), T (∑ i ∈ S, F i) = ∑ i ∈ S, T (F i) := by
    intro S F
    simp only [T, map_sum, Finset.smul_sum]
  have hT_pow : ∀ k z, (T^[k]) z = (ζ ^ k) • (σ ^ k) z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', ih]
      simp only [T, map_smul, smul_smul, pow_succ', AlgEquiv.mul_apply]
  have hT_n : ∀ z, (T^[n]) z = z := by
    intro z
    rw [hT_pow, hζn, one_smul, hσn]
    rfl
  have hT_du : T du - du = ζ • ratEmbed hup g := by
    simp only [T]
    have h1 : σ du = ζ⁻¹ • du + ratEmbed hup g := by rw [← hg]; abel
    rw [h1, smul_add, smul_smul, mul_inv_cancel₀ hζ, one_smul]
    abel
  -- Partial sums s k = ∑_{j < k} T^j (ζ • φ g) = T^k du - du
  let s : ℕ → D := fun k => ∑ j ∈ Finset.range k, (T^[j]) (ζ • ratEmbed hup g)
  have hs_eq : ∀ k, s k = (T^[k]) du - du := by
    intro k
    induction k with
    | zero => simp [s]
    | succ m ih =>
      rw [show s (m + 1) = s m + (T^[m]) (ζ • ratEmbed hup g) from Finset.sum_range_succ _ m,
        ih, ← hT_du]
      have hTm_sub : ∀ a b, (T^[m]) (a - b) = (T^[m]) a - (T^[m]) b := by
        intro a b; rw [hT_pow, hT_pow, hT_pow, map_sub, smul_sub]
      rw [hTm_sub, ← Function.iterate_succ_apply T m du]
      abel
  have hs_n : s n = 0 := by rw [hs_eq, hT_n, sub_self]
  have hTs : ∀ k, T (s k) = s (k + 1) - ζ • ratEmbed hup g := by
    intro k
    rw [hs_eq, hs_eq]
    have h1 : T ((T^[k]) du - du) = T ((T^[k]) du) - T du := by
      simp [T, map_sub, smul_sub]
    rw [h1, ← Function.iterate_succ_apply' T k du, ← hT_du]
    abel
  -- Each T^j (ζ • φ g) lies in ratEmbed range
  have hpres : ∀ f : RatFunc ℂ, ∃ f' : RatFunc ℂ, σ (ratEmbed hup f) = ratEmbed hup f' :=
    sigma_preserves_ratEmbed_range hup σ (RatFunc.C ζ * RatFunc.X) (by
      rw [map_mul, ratEmbed_C, ratEmbed_X, ← Algebra.smul_def, hσu])
  have hT_range : ∀ j, ∃ f' : RatFunc ℂ, (T^[j]) (ζ • ratEmbed hup g) = ratEmbed hup f' := by
    intro j
    induction j with
    | zero =>
      refine ⟨RatFunc.C ζ * g, ?_⟩
      simp [map_mul, ratEmbed_C, Algebra.smul_def]
    | succ m ih =>
      rcases ih with ⟨fm, hfm⟩
      rcases hpres fm with ⟨fm', hfm'⟩
      refine ⟨RatFunc.C ζ * fm', ?_⟩
      rw [Function.iterate_succ_apply', hfm]
      simp only [T, hfm', map_mul, ratEmbed_C, Algebra.smul_def]
  have hs_range : ∀ k, ∃ fk : RatFunc ℂ, s k = ratEmbed hup fk := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [s]⟩
    | succ m ih =>
      rcases ih with ⟨fm, hfm⟩
      rcases hT_range m with ⟨gm, hgm⟩
      refine ⟨fm + gm, ?_⟩
      rw [show s (m + 1) = s m + (T^[m]) (ζ • ratEmbed hup g) from Finset.sum_range_succ _ m,
        hfm, hgm, map_add]
  have hsum_range : ∃ F : RatFunc ℂ, (∑ k ∈ Finset.range n, s k) = ratEmbed hup F := by
    have hgen : ∀ N : ℕ, ∃ F : RatFunc ℂ, (∑ k ∈ Finset.range N, s k) = ratEmbed hup F := by
      intro N
      induction N with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        rcases ih with ⟨Fm, hFm⟩
        rcases hs_range m with ⟨sm, hsm⟩
        exact ⟨Fm + sm, by rw [Finset.sum_range_succ, hFm, hsm, map_add]⟩
    exact hgen n
  rcases hsum_range with ⟨F, hF⟩
  refine ⟨RatFunc.C ((n : ℂ)⁻¹) * F, ?_⟩
  set fVal : D := ratEmbed hup (RatFunc.C ((n : ℂ)⁻¹) * F)
  have hf_eq : fVal = ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, s k := by
    simp only [fVal, map_mul, ratEmbed_C, ← hF, Algebra.smul_def]
  have hTf_sub : T fVal - fVal = -(ζ • ratEmbed hup g) := by
    rw [hf_eq, hT_smul, ← smul_sub, hT_sum (Finset.range n) s, ← Finset.sum_sub_distrib]
    have htele : ∑ k ∈ Finset.range n, (T (s k) - s k) =
        (∑ k ∈ Finset.range n, (s (k + 1) - s k)) -
          ∑ _k ∈ Finset.range n, (ζ • ratEmbed hup g) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hTs k]
      abel
    rw [htele, Finset.sum_range_sub s n, hs_n, show s 0 = 0 from by simp [s], sub_self, zero_sub,
      Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_neg, smul_smul]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    rw [inv_mul_cancel₀ hn0, one_smul]
  have hσf : σ fVal = ζ⁻¹ • fVal - ratEmbed hup g := by
    have h1 : ζ • σ fVal = fVal - ζ • ratEmbed hup g := by
      have h0 : T fVal = fVal - ζ • ratEmbed hup g := by
        rw [sub_eq_add_neg, ← hTf_sub]
        abel
      exact h0
    have h2 := congrArg (fun z : D => ζ⁻¹ • z) h1
    simpa [smul_sub, smul_smul, inv_mul_cancel₀ hζ] using h2
  have hσdu : σ du = ζ⁻¹ • du + ratEmbed hup g := by rw [← hg]; abel
  change σ (du + fVal) = ζ⁻¹ • (du + fVal)
  rw [map_add, hσdu, hσf, smul_add]
  abel

end Helpers

/-- Coordinate-subfield stabilization (the Alev-Dumas / Berest-Wilson frontier):
every finite-order C-automorphism of the first Weyl field stabilizes some rational
coordinate subfield C(x) belonging to a Weyl presentation (x, d) of D. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D],
    (∃ x d : D, OMA.S_mo_458772_c2.weylPresentation D x d) →
    ∀ σ : D ≃ₐ[ℂ] D, (∃ n : ℕ, 0 < n ∧ σ ^ n = 1) →
      ∃ x d : D, OMA.S_mo_458772_c2.weylPresentation D x d ∧
        ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
          σ x = Polynomial.aeval x P * (Polynomial.aeval x Q)⁻¹

/-- Finite-order diagonalization on RatFunc C (Luroth theorem + PGL_2(C) diagonalization):
every finite-order C-automorphism of C(X) admits a Mobius coordinate
u = (a*X + b) / (c*X + e) with a*e - b*c != 0 that is an eigenvector. -/
def H2 : Prop :=
  ∀ τ : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ, (∃ n : ℕ, 0 < n ∧ τ ^ n = 1) →
    ∃ a b c e ζ : ℂ, a * e - b * c ≠ 0 ∧
      τ ((RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C e)) =
        RatFunc.C ζ *
          ((RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C e))

theorem main : H1 → H2 → type_of% @OMA.S_mo_458772_c2.main := by
  intro hH1 hH2 D _ _ hex σ hfin
  rcases hfin with ⟨n, hn, hσn⟩
  rcases hH1 D hex σ ⟨n, hn, hσn⟩ with ⟨x, d, hwp, P, Q, hQ, hσx⟩
  -- Restrict σ to an automorphism τ of RatFunc ℂ with τ^n = 1
  set f₀ : RatFunc ℂ :=
    algebraMap (Polynomial ℂ) (RatFunc ℂ) P / algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
  have hσx' : σ x = ratEmbed hwp.1 f₀ := by
    rw [hσx, ratEmbed_algebraMap_div hwp.1 P Q hQ]
  set τ := restrictRatEquiv hwp.1 σ hn hσn f₀ hσx'
  have hτn : τ ^ n = 1 := restrictRatEquiv_pow_eq_one hwp.1 σ hn hσn f₀ hσx'
  -- Apply H2 to obtain a Mobius eigenvector u = (a*x + b) / (c*x + e)
  rcases hH2 τ ⟨n, hn, hτn⟩ with ⟨a, b, c, e, ζ, hdet, hτu⟩
  set uR : RatFunc ℂ :=
    (RatFunc.C a * RatFunc.X + RatFunc.C b) / (RatFunc.C c * RatFunc.X + RatFunc.C e)
  set den : D := c • x + algebraMap ℂ D e
  set u : D := (a • x + algebraMap ℂ D b) * den⁻¹
  set du : D := (a * e - b * c)⁻¹ • (den ^ 2 * d)
  have hwp_u : OMA.S_mo_458772_c2.weylPresentation D u du :=
    mobius_weylPresentation hwp hdet
  -- Verify ratEmbed hwp.1 uR = u and hence σ u = ζ • u
  have huR_eq : ratEmbed hwp.1 uR = u := by
    simp only [uR, div_eq_mul_inv, map_mul, map_inv₀, map_add, ratEmbed_C, ratEmbed_X,
      u, den, Algebra.smul_def]
  have hσu : σ u = ζ • u := by
    rw [← huR_eq, ← restrictRatEquiv_spec hwp.1 σ hn hσn f₀ hσx' uR,
      hτu, map_mul, ratEmbed_C, Algebra.smul_def]
  -- Deduce ζ ≠ 0 and ζ^n = 1 from u ≠ 0 and σ^n = 1
  have hu0 : u ≠ 0 := by
    intro hu_zero
    have hnum_zero : a • x + algebraMap ℂ D b = 0 := by
      have hden_ne : den ≠ 0 := by
        have hPden : Polynomial.C c * Polynomial.X + Polynomial.C e ≠ 0 := by
          intro h0
          have hc0 : c = 0 := by simpa using congrArg (fun p => Polynomial.coeff p 1) h0
          have he0 : e = 0 := by simpa using congrArg (fun p => Polynomial.coeff p 0) h0
          exact hdet (by simp [hc0, he0])
        have hval := aeval_ne_zero hwp.1 hPden
        simpa [den, Algebra.smul_def] using hval
      exact (mul_eq_zero.mp hu_zero).resolve_right (inv_ne_zero hden_ne)
    have hPnum : Polynomial.C a * Polynomial.X + Polynomial.C b = 0 :=
      (aeval_eq_zero_iff hwp.1 _).mp (by simpa [Algebra.smul_def] using hnum_zero)
    have ha0 : a = 0 := by simpa using congrArg (fun p => Polynomial.coeff p 1) hPnum
    have hb0 : b = 0 := by simpa using congrArg (fun p => Polynomial.coeff p 0) hPnum
    exact hdet (by simp [ha0, hb0])
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hσu
    exact hu0 (σ.injective (by simpa using hσu))
  have hσ_pow_u : ∀ k, (σ ^ k) u = (ζ ^ k) • u := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_smul, hσu, smul_smul, pow_succ]
  have hζn : ζ ^ n = 1 := by
    have h1 : (ζ ^ n) • u = (1 : ℂ) • u := by
      rw [← hσ_pow_u n, hσn, one_smul]; rfl
    have h2 : (ζ ^ n - 1) • u = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hu0
  -- Twisted coboundary averaging gives f ∈ RatFunc ℂ with σ (du + φ f) = ζ⁻¹ • (du + φ f)
  rcases twisted_coboundary hwp_u σ hn hσn hζ0 hζn hσu with ⟨f, hσp⟩
  exact ⟨u, du + ratEmbed hwp_u.1 f,
    gauge_shift_weylPresentation hwp_u f,
    adjoin_invariant_of_eigenvectors σ hζ0 hσu hσp⟩

end OMA.R_mo_458772_c2_R1
