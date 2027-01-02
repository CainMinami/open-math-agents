import OMAReductions.R_mo_315266_R1
import Mathlib

/-
Proof of `mo-315266.R1.H1`: Manin–Drinfeld theorem for `X_0(N)`.

Every degree-zero cuspidal divisor `D : CuspDivisor N` on `X_0(N)` has a positive
integer multiple `n • D` (`0 < n`) that is principal (`IsCuspidalPrincipal N (n • D)`).

Proof structure (explicit Siegel units + finite Fourier inversion + `L(2, χ) ≠ 0`):
1. `SL(2, ℤ)` generation by `S` and `T` via Euclidean descent on `|γ 1 0|`.
2. Nonvanishing of `jacobiTheta₂ z τ` off `(1/2 + ℤ) + (1/2 + ℤ) τ` via a canonical
   doubly-periodic infinite product, `dslope` removable singularity, Liouville's theorem,
   and `∫_0^1 jacobiTheta₂ x τ dx = 1 ≠ 0`.
3. Theta functions with characteristics `thetaChar α β τ`, their exact transformation laws
   under `ℤ²`-shifts, `T`, and `S` (using Mathlib's `jacobiTheta₂_functional_equation`),
   and level-`N` Siegel units `siegelUnit N a z = (thetaChar (a₀/N + 1/2) (a₁/N + 1/2) z / η z)^(24 N²)`,
   which satisfy `siegelUnit N a (γ • z) = siegelUnit N (a * γ) z` for all `γ ∈ SL(2, ℤ)`
   and have `q`-order `ordCoeff N (a 0) = 12 N² B₂((a 0).val / N)` at `∞`.
4. `Γ₀(N)`-averaged modular units `normUnit N a` over the finite Borel subgroup
   `B₀(N) ⊆ SL(2, ZMod N)` (lifted explicitly to `Γ₀(N)`). Using the exact orbit-stabilizer
   cancellation `cuspWidth N d * |Stab_{B₀(N)}(v)| = N`, the divisor of `normUnit N a` at
   every cusp `p : Cusp N` equals `N * ∑_{v ∈ Orbit_p} ordCoeff N (a · v)`.
5. Full rank on `Div⁰(Cusp N) ⊗ ℚ`:
   - `sum_prim_B2_eq_zero`: pairing `d` with `p * d` for a prime `p ∣ N / gcd(a₀, a₁, N)`
     shows `∑_{v ∈ P_N} B₂((a · v).val / N) = 0`, so every `div(normUnit N a)` has degree 0.
   - `kernel_zero_of_sum_B2_zero`: finite Fourier inversion on `ZMod N` and `(ZMod N)²`,
     Mathlib's `hasSum_one_div_nat_pow_mul_cos`, strong downward induction on `gcd(a₀, a₁, N)`,
     `DirichletCharacter.sum_characters_eq`, and the elementary telescoping lower bound
     `Re L(2, χ) ≥ 1 - ∑_{n ≥ 2} 1/n² ≥ 1/4 > 0` show that any even function `g` on `(ZMod N)²`
     with `∑ g = 0` orthogonal to all `B₂(a · -)` (`a ≠ 0`) vanishes identically.
   - Finite-dimensional `ℚ`-duality yields `n > 0` with `n • D` a `ℤ`-linear combination of
     principal divisors `div(normUnit N a)`.

Reduction credit: `@austinfm`
Statement credit: `@Toolbloxindex`
-/

namespace OMA.P_mo_315266_R1_H1

noncomputable section

open Complex Real Filter Topology Matrix CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open OMA.S_mo_315266 OMA.R_mo_315266_R1
open scoped UpperHalfPlane BigOperators ArithmeticFunction.Moebius

/- ### Section 1: `SL(2, ℤ)` generation by `S` and `T` -/

private lemma sl2z_S_sq : (ModularGroup.S : Matrix.SpecialLinearGroup (Fin 2) ℤ) * ModularGroup.S = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma sl2z_T_zpow_apply (k : ℤ) :
    (ModularGroup.T ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 =
      !![1, k; 0, 1] := by
  have hnat (n : ℕ) :
      (ModularGroup.T ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 =
        !![1, (n : ℤ); 0, 1] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ n ih =>
      rw [pow_succ]
      change (ModularGroup.T ^ n).1 * ModularGroup.T.1 = _
      rw [ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
      omega
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    change Matrix.adjugate (ModularGroup.T ^ (n + 1)).1 = _
    rw [hnat (n + 1), Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Int.negSucc_eq]

private lemma sl2z_induction {P : Matrix.SpecialLinearGroup (Fin 2) ℤ → Prop}
    (h1 : P 1) (hS : P ModularGroup.S) (hT : P ModularGroup.T)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) :
    ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, P γ := by
  have hneg1 : P (-1) := sl2z_S_sq ▸ hmul _ _ hS hS
  have hTz : ∀ k : ℤ, P (ModularGroup.T ^ k) := by
    intro k
    have hTn : ∀ n : ℕ, P (ModularGroup.T ^ n) := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ]; exact hmul _ _ ih hT
    cases k with
    | ofNat n => simpa using hTn n
    | negSucc n => rw [zpow_negSucc]; exact hinv _ (hTn (n + 1))
  have hmain : ∀ n : ℕ, ∀ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, (γ.1 1 0).natAbs = n → P γ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro γ hn
      by_cases h0 : γ.1 1 0 = 0
      · have hdet : γ.1 0 0 * γ.1 1 1 = 1 := by
          have hd := γ.2
          rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hd
          exact hd
        have ha : γ.1 0 0 = 1 ∨ γ.1 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
        rcases ha with ha | ha
        · have hd : γ.1 1 1 = 1 := by nlinarith
          have hγ : γ = ModularGroup.T ^ (γ.1 0 1) := by
            ext i j
            rw [sl2z_T_zpow_apply]
            fin_cases i <;> fin_cases j <;> simp [ha, hd, h0]
          rw [hγ]; exact hTz _
        · have hd : γ.1 1 1 = -1 := by nlinarith
          have hγ : γ = (-1) * ModularGroup.T ^ (-(γ.1 0 1)) := by
            apply Subtype.ext
            change γ.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T ^ (-(γ.1 0 1))).1
            rw [sl2z_T_zpow_apply]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hd, h0]
          rw [hγ]; exact hmul _ _ hneg1 (hTz _)
      · let c := γ.1 1 0
        let a := γ.1 0 0
        let q := a / c
        let γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ := ModularGroup.S * (ModularGroup.T ^ (-q) * γ)
        have hγ'_10 : γ'.1 1 0 = a % c := by
          have hTγ : (ModularGroup.T ^ (-q) * γ).1 0 0 = a - q * c := by
            change ((ModularGroup.T ^ (-q)).1 * γ.1) 0 0 = a - q * c
            rw [sl2z_T_zpow_apply, Matrix.mul_apply, Fin.sum_univ_two]
            simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              one_mul, neg_mul]
            ring
          change (ModularGroup.S.1 * (ModularGroup.T ^ (-q) * γ).1) 1 0 = a % c
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [ModularGroup.S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, one_mul, zero_mul, add_zero, hTγ]
          have hdiv : c * q + a % c = a := Int.mul_ediv_add_emod a c
          linarith
        have hlt : (γ'.1 1 0).natAbs < n := by
          rw [hγ'_10, ← hn]
          have h1' : 0 ≤ a % c := Int.emod_nonneg a h0
          have h2' : a % c < (c.natAbs : ℤ) := Int.emod_lt a h0
          exact Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg h1']; exact h2')
        have hPγ' : P γ' := ih _ hlt γ' rfl
        have hγeq : γ = ModularGroup.T ^ q * (ModularGroup.S⁻¹ * γ') := by
          simp [γ', _root_.zpow_neg]
        rw [hγeq]
        exact hmul _ _ (hTz q) (hmul _ _ (hinv _ hS) hPγ')
  intro γ
  exact hmain (γ.1 1 0).natAbs γ rfl

/- ### Section 2: Nonvanishing of `jacobiTheta₂` off half-lattice points -/

section ThetaNonvanishing

private def thetaProdHalf (τ : ℂ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z))

private def thetaProd (τ : ℂ) (z : ℂ) : ℂ :=
  thetaProdHalf τ z * thetaProdHalf τ (-z)

private lemma norm_exp_thetaProdTerm (τ z : ℂ) (n : ℕ) :
    ‖cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z)‖ =
      Real.exp (-π * (2 * (n : ℝ) + 1) * τ.im - 2 * π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
    natCast_re, natCast_im, one_re, one_im, re_ofNat, im_ofNat]
  ring

private lemma summable_thetaProdTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable (fun n : ℕ => ‖cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z)‖) := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-π * τ.im - 2 * π * z.im) *
      (Real.exp (-2 * π * τ.im)) ^ n) := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_nonneg _) ?_)
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  refine hgeom.congr (fun n => ?_)
  rw [norm_exp_thetaProdTerm, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

private lemma multipliable_thetaProdHalf {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Multipliable (fun n : ℕ => 1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z)) :=
  multipliable_one_add_of_summable (summable_thetaProdTerm hτ z)

private lemma differentiable_thetaProdHalf {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (thetaProdHalf τ) := by
  rw [← differentiableOn_univ]
  have hmlu : MultipliableLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) => 1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z)) Set.univ := by
    refine ⟨thetaProdHalf τ, ?_⟩
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hcK
    rcases K.eq_empty_or_nonempty with hE | hN
    · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hE] using tendstoUniformlyOn_empty
    · obtain ⟨z₀, _, _, hB⟩ := hcK.exists_sSup_image_eq_and_ge hN
        (show ContinuousOn (fun z : ℂ => -z.im) K by fun_prop)
      let M := -z₀.im
      have hsum : Summable (fun n : ℕ => Real.exp (-π * τ.im + 2 * π * M) *
          (Real.exp (-2 * π * τ.im)) ^ n) := by
        refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_nonneg _) ?_)
        rw [Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      refine hsum.hasProdUniformlyOn_nat_one_add hcK (.of_forall fun n z hz => ?_) (fun _ => by fun_prop)
      rw [norm_exp_thetaProdTerm, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hle : -z.im ≤ M := hB z hz
      nlinarith [Real.pi_pos]
  exact hmlu.hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ => by fun_prop))
    isOpen_univ

private lemma differentiable_thetaProd {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (thetaProd τ) :=
  (differentiable_thetaProdHalf hτ).mul ((differentiable_thetaProdHalf hτ).comp differentiable_neg)

private lemma cexp_eq_neg_one_iff (w : ℂ) :
    cexp w = -1 ↔ ∃ m : ℤ, w = (2 * (m : ℂ) + 1) * (π * I) := by
  have hneg1 : (-1 : ℂ) = cexp (π * I) := Complex.exp_pi_mul_I.symm
  rw [hneg1, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; ring⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; ring⟩

private lemma thetaProdHalf_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProdHalf τ z = 0 ↔ ∃ (n : ℕ) (m : ℤ), z = -((n : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2) := by
  have hne_iff : (∀ n : ℕ, 1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z) ≠ 0) ↔
      thetaProdHalf τ z ≠ 0 := by
    constructor
    · intro h
      exact tprod_one_add_ne_zero_of_summable h (summable_thetaProdTerm hτ z)
    · intro h n hn
      have hm := multipliable_thetaProdHalf hτ z
      have h0 : thetaProdHalf τ z = 0 :=
        tendsto_nhds_unique hm.hasProd (tendsto_const_nhds.congr'
          ((Filter.eventually_ge_atTop ({n} : Finset ℕ)).mono fun s hs =>
            (Finset.prod_eq_zero (hs (Finset.mem_singleton_self n)) hn).symm))
      exact h h0
  have h0_iff : thetaProdHalf τ z = 0 ↔
      ∃ n : ℕ, 1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z) = 0 := by
    rw [← not_iff_not, ← ne_eq, ← hne_iff]; simp
  rw [h0_iff]
  constructor
  · rintro ⟨n, hn⟩
    have heq : cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z) = -1 := by
      linear_combination hn
    obtain ⟨m, hm⟩ := (cexp_eq_neg_one_iff _).mp heq
    refine ⟨n, m, ?_⟩
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ hpi
    linear_combination hm
  · rintro ⟨n, m, rfl⟩
    refine ⟨n, ?_⟩
    have heq : cexp (π * I * (2 * (n : ℂ) + 1) * τ +
        2 * π * I * (-((n : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2))) = -1 := by
      rw [cexp_eq_neg_one_iff]
      exact ⟨m, by ring⟩
    linear_combination heq

private lemma thetaProd_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProd τ z = 0 ↔ ∃ (k m : ℤ), z = ((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2) := by
  rw [thetaProd, mul_eq_zero, thetaProdHalf_eq_zero_iff hτ, thetaProdHalf_eq_zero_iff hτ]
  constructor
  · rintro (⟨n, m, rfl⟩ | ⟨n, m, hz⟩)
    · refine ⟨-(n : ℤ) - 1, m, ?_⟩
      push_cast; ring
    · refine ⟨(n : ℤ), -m - 1, ?_⟩
      have : z = ((n : ℂ) + 1 / 2) * τ - ((m : ℂ) + 1 / 2) := by linear_combination -hz
      rw [this]; push_cast; ring
  · rintro ⟨k, m, rfl⟩
    by_cases hk : 0 ≤ k
    · right
      refine ⟨k.toNat, -m - 1, ?_⟩
      have hkn : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hkn]; push_cast; ring
    · left
      refine ⟨(-k - 1).toNat, m, ?_⟩
      have hkn : (((-k - 1).toNat : ℕ) : ℂ) = (-k - 1 : ℤ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hkn]; push_cast; ring

private lemma thetaProd_add_one (τ z : ℂ) : thetaProd τ (z + 1) = thetaProd τ z := by
  have hhalf (w : ℂ) : thetaProdHalf τ (w + 1) = thetaProdHalf τ w := by
    unfold thetaProdHalf
    congr 1; funext n
    have h1 : cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * (w + 1)) =
        cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * w) := by
      rw [show π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * (w + 1) =
        (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * w) + 2 * π * I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h1]
  have hneg : thetaProdHalf τ (-(z + 1)) = thetaProdHalf τ (-z) := by
    have := hhalf (-z - 1)
    rw [show -z - 1 + 1 = -z by ring] at this
    rw [show -(z + 1) = -z - 1 by ring]
    exact this.symm
  simp only [thetaProd, hhalf z, hneg]

private lemma thetaProdHalf_shift_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (1 + cexp (π * I * τ + 2 * π * I * z)) * thetaProdHalf τ (z + τ) = thetaProdHalf τ z := by
  let f : ℕ → ℂ := fun n => 1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * z)
  have hrest_eq : (fun n : ℕ => f (n + 1)) =
      (fun n : ℕ => 1 + cexp (π * I * (2 * (n : ℂ) + 1) * τ + 2 * π * I * (z + τ))) := by
    funext n; dsimp only [f]; congr 2; push_cast; ring
  have hm_succ : Multipliable (fun n : ℕ => f (n + 1)) :=
    hrest_eq ▸ multipliable_thetaProdHalf hτ (z + τ)
  have hshift : ∏' n, f n = f 0 * ∏' n, f (n + 1) := tprod_eq_zero_mul' (f := f) hm_succ
  have h0 : f 0 = 1 + cexp (π * I * τ + 2 * π * I * z) := by dsimp only [f]; congr 2; simp
  rw [h0, hrest_eq] at hshift
  exact hshift.symm

private lemma thetaProdHalf_neg_shift_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProdHalf τ (-(z + τ)) =
      (1 + cexp (-π * I * τ - 2 * π * I * z)) * thetaProdHalf τ (-z) := by
  have h := thetaProdHalf_shift_tau hτ (-(z + τ))
  rw [show -(z + τ) + τ = -z by ring] at h
  rw [← h]
  congr 2; ring

private lemma thetaProd_add_tau_of_ne {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ)
    (hne : 1 + cexp (π * I * τ + 2 * π * I * z) ≠ 0) :
    thetaProd τ (z + τ) = cexp (-π * I * (τ + 2 * z)) * thetaProd τ z := by
  have h1 := thetaProdHalf_shift_tau hτ z
  have h2 := thetaProdHalf_neg_shift_tau hτ z
  have hexp : 1 + cexp (-π * I * τ - 2 * π * I * z) =
      (1 + cexp (π * I * τ + 2 * π * I * z)) * cexp (-π * I * (τ + 2 * z)) := by
    rw [add_mul, one_mul, ← Complex.exp_add, add_comm (cexp _)]
    congr 1
    · rw [show π * I * τ + 2 * π * I * z + -π * I * (τ + 2 * z) = 0 by ring, Complex.exp_zero]
    · congr 1; ring
  apply mul_left_cancel₀ hne
  calc
    (1 + cexp (π * I * τ + 2 * π * I * z)) * thetaProd τ (z + τ)
        = ((1 + cexp (π * I * τ + 2 * π * I * z)) * thetaProdHalf τ (z + τ)) *
            thetaProdHalf τ (-(z + τ)) := by rw [thetaProd]; ring
    _ = thetaProdHalf τ z * ((1 + cexp (-π * I * τ - 2 * π * I * z)) * thetaProdHalf τ (-z)) := by
          rw [h1, h2]
    _ = (1 + cexp (π * I * τ + 2 * π * I * z)) *
          (cexp (-π * I * (τ + 2 * z)) * thetaProd τ z) := by
          rw [hexp, thetaProd]; ring

private lemma thetaProd_add_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProd τ (z + τ) = cexp (-π * I * (τ + 2 * z)) * thetaProd τ z := by
  by_cases hne : 1 + cexp (π * I * τ + 2 * π * I * z) ≠ 0
  · exact thetaProd_add_tau_of_ne hτ z hne
  · have hcont : Continuous (fun w : ℂ =>
        thetaProd τ (w + τ) - cexp (-π * I * (τ + 2 * w)) * thetaProd τ w) := by
      have hd := (differentiable_thetaProd hτ).continuous
      exact (hd.comp (continuous_id.add continuous_const)).sub
        ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add
          (continuous_const.mul continuous_id)))).mul hd)
    suffices h0 : (fun w : ℂ => thetaProd τ (w + τ) - cexp (-π * I * (τ + 2 * w)) * thetaProd τ w) z = 0 from
      sub_eq_zero.mp h0
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        thetaProd τ ((z + r) + τ) - cexp (-π * I * (τ + 2 * (z + r))) * thetaProd τ (z + r) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
      have hne' : 1 + cexp (π * I * τ + 2 * π * I * (z + r)) ≠ 0 := by
        intro hz'
        have hce1 : cexp (π * I * τ + 2 * π * I * z) = -1 := by
          push Not at hne; linear_combination hne
        have hce2 : cexp (π * I * τ + 2 * π * I * (z + r)) = -1 := by linear_combination hz'
        have hr1 : cexp (2 * π * I * (r : ℂ)) = 1 := by
          have : cexp (π * I * τ + 2 * π * I * (z + r)) =
              cexp (π * I * τ + 2 * π * I * z) * cexp (2 * π * I * (r : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [hce1, hce2] at this
          linear_combination this
        rw [Complex.exp_eq_one_iff] at hr1
        obtain ⟨k, hk⟩ := hr1
        have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hrk : (r : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination hk
        have hrk' : r = (k : ℝ) := by exact_mod_cast hrk
        rcases hr with ⟨hr0, hr1'⟩
        rw [hrk'] at hr0 hr1'
        have hk0 : (0 : ℤ) < k := by exact_mod_cast hr0
        have hk1 : k < 1 := by
          have : (k : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
          exact_mod_cast this
        omega
      exact sub_eq_zero.mpr (thetaProd_add_tau_of_ne hτ (z + r) hne')
    have htend : Tendsto (fun r : ℝ => z + (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
      have : Tendsto (fun r : ℝ => z + (r : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (z + (0 : ℂ))) :=
        tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0)
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ((hcont.tendsto z).comp htend)
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma deriv_thetaProd_half_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (thetaProd τ) (τ / 2 + 1 / 2) ≠ 0 := by
  let z₀ : ℂ := τ / 2 + 1 / 2
  have h1ne : thetaProdHalf τ z₀ ≠ 0 := by
    rw [ne_eq, thetaProdHalf_eq_zero_iff hτ]
    rintro ⟨n, m, hz⟩
    have him := congrArg Complex.im hz
    simp only [z₀, add_im, add_re, div_ofNat_im, div_ofNat_re, one_im, one_re, zero_div, add_zero,
      mul_im, neg_im, natCast_im, neg_re, natCast_re, intCast_im] at him
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  let tail : ℂ → ℂ := fun z => thetaProdHalf τ (-z + τ)
  have htail_eq : ∀ z, thetaProdHalf τ (-z) = (1 + cexp (π * I * τ - 2 * π * I * z)) * tail z := by
    intro z
    have h := thetaProdHalf_shift_tau hτ (-z)
    simpa [tail, sub_eq_add_neg, mul_neg] using h.symm
  have htail_diff : DifferentiableAt ℂ tail z₀ :=
    (differentiable_thetaProdHalf hτ _).comp z₀ (by fun_prop)
  have htail_ne : tail z₀ ≠ 0 := by
    rw [ne_eq, thetaProdHalf_eq_zero_iff hτ]
    rintro ⟨n, m, hz⟩
    have him := congrArg Complex.im hz
    simp only [z₀, add_im, add_re, neg_im, div_ofNat_im, div_ofNat_re, one_im, one_re, zero_div,
      add_zero, mul_im, natCast_im, neg_re, natCast_re, intCast_im] at him
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hf0 : 1 + cexp (π * I * τ - 2 * π * I * z₀) = 0 := by
    have : π * I * τ - 2 * π * I * z₀ = -(π * I) := by dsimp [z₀]; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hfd : HasDerivAt (fun z : ℂ => 1 + cexp (π * I * τ - 2 * π * I * z)) (2 * π * I) z₀ := by
    have hlin : HasDerivAt (fun z : ℂ => π * I * τ - 2 * π * I * z) (-(2 * π * I)) z₀ := by
      simpa using (hasDerivAt_const z₀ (π * I * τ)).fun_sub ((hasDerivAt_id' z₀).const_mul (2 * π * I))
    have hexp := hlin.cexp
    have hval : cexp (π * I * τ - 2 * π * I * z₀) * -(2 * π * I) = 2 * π * I := by
      have : π * I * τ - 2 * π * I * z₀ = -(π * I) := by dsimp [z₀]; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    rw [hval] at hexp
    simpa using (hasDerivAt_const z₀ (1 : ℂ)).fun_add hexp
  have hprod_eq : thetaProd τ = fun z =>
      (1 + cexp (π * I * τ - 2 * π * I * z)) * (thetaProdHalf τ z * tail z) := by
    funext z; rw [thetaProd, htail_eq z]; ring
  have hrest_diff : DifferentiableAt ℂ (fun z => thetaProdHalf τ z * tail z) z₀ :=
    (differentiable_thetaProdHalf hτ z₀).mul htail_diff
  have hderiv : HasDerivAt (thetaProd τ) (2 * π * I * (thetaProdHalf τ z₀ * tail z₀)) z₀ := by
    rw [hprod_eq]
    have hmul := hfd.mul hrest_diff.hasDerivAt
    rwa [hf0, zero_mul, add_zero] at hmul
  rw [hderiv.deriv]
  exact mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) (mul_ne_zero h1ne htail_ne)

private lemma jacobiTheta₂_half_eq_zero (τ : ℂ) :
    jacobiTheta₂ (τ / 2 + 1 / 2) τ = 0 := by
  have h1 : jacobiTheta₂ (τ / 2 + 1 / 2) τ = jacobiTheta₂ (-(τ / 2 + 1 / 2)) τ :=
    (jacobiTheta₂_neg_left _ τ).symm
  have h2 : jacobiTheta₂ (-(τ / 2 + 1 / 2) + 1) τ = jacobiTheta₂ (-(τ / 2 + 1 / 2)) τ :=
    jacobiTheta₂_add_left _ τ
  have h3 : jacobiTheta₂ ((-(τ / 2 + 1 / 2) + 1) + τ) τ =
      cexp (-π * I * (τ + 2 * (-(τ / 2 + 1 / 2) + 1))) * jacobiTheta₂ (-(τ / 2 + 1 / 2) + 1) τ :=
    jacobiTheta₂_add_left' _ τ
  have harg : -(τ / 2 + 1 / 2) + 1 + τ = τ / 2 + 1 / 2 := by ring
  have hexp : cexp (-π * I * (τ + 2 * (-(τ / 2 + 1 / 2) + 1))) = -1 := by
    rw [show -π * I * (τ + 2 * (-(τ / 2 + 1 / 2) + 1)) = -(π * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [harg, hexp, h2, ← h1] at h3
  linear_combination h3 / 2

private lemma integral_jacobiTheta₂_eq_one {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ x in (0 : ℝ)..1, jacobiTheta₂ (x : ℂ) τ = 1 := by
  have hsum_norm : Summable (fun n : ℤ => Real.exp (-π * τ.im * (n : ℝ) ^ 2)) := by
    simpa [mul_comm, mul_assoc] using summable_pow_mul_jacobiTheta₂_term_bound 0 hτ 0
  have hbound : ∀ n : ℤ, ∀ x : ℝ, ‖jacobiTheta₂_term n (x : ℂ) τ‖ ≤ Real.exp (-π * τ.im * (n : ℝ) ^ 2) := by
    intro n x
    rw [norm_jacobiTheta₂_term, ofReal_im, mul_zero, sub_zero]
    exact le_of_eq (by congr 1; ring)
  have hint_tsum : HasSum (fun n : ℤ => ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ)
      (∫ x in (0 : ℝ)..1, ∑' n : ℤ, jacobiTheta₂_term n (x : ℂ) τ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => Real.exp (-π * τ.im * (n : ℝ) ^ 2)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (Continuous.aestronglyMeasurable (by unfold jacobiTheta₂_term; fun_prop))
    · intro n
      exact Filter.Eventually.of_forall fun x _ => hbound n x
    · exact Filter.Eventually.of_forall fun _ _ => hsum_norm
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun x _ => (hasSum_jacobiTheta₂_term (x : ℂ) hτ)
  have hterm : ∀ n : ℤ, ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ = if n = 0 then 1 else 0 := by
    intro n
    have hsplit : (fun x : ℝ => jacobiTheta₂_term n (x : ℂ) τ) =
        fun x : ℝ => cexp (π * I * (n : ℂ) ^ 2 * τ) * cexp (2 * π * I * (n : ℂ) * (x : ℂ)) := by
      funext x; rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring
    rw [hsplit, intervalIntegral.integral_const_mul]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn]
      suffices h0 : ∫ x in (0 : ℝ)..1, cexp (2 * π * I * (n : ℂ) * (x : ℂ)) = 0 by
        rw [h0, mul_zero]
      let c : ℂ := 2 * π * I * (n : ℂ)
      have hc : c ≠ 0 := by
        simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hn]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => cexp (c * (t : ℂ)) / c) (cexp (c * (x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have he1 : cexp c = 1 := by
        dsimp only [c]
        rw [show (2 * π * I * (n : ℂ)) = (n : ℂ) * (2 * π * I) by ring]
        exact Complex.exp_int_mul_two_pi_mul_I n
      simp [he1]
  have htsum_eq : ∑' n : ℤ, ∫ x in (0 : ℝ)..1, jacobiTheta₂_term n (x : ℂ) τ = 1 := by
    simp [hterm]
  rw [← htsum_eq]
  exact hint_tsum.tsum_eq.symm

private lemma jacobiTheta₂_ne_zero_of_not_half_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ)
    (hz : ∀ k m : ℤ, z ≠ ((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2)) :
    jacobiTheta₂ z τ ≠ 0 := by
  let g : ℂ → ℂ := fun w => jacobiTheta₂ w τ
  let h : ℂ → ℂ := thetaProd τ
  have hg_diff : Differentiable ℂ g := fun w => differentiableAt_jacobiTheta₂_fst w hτ
  have hh_diff : Differentiable ℂ h := differentiable_thetaProd hτ
  have hz₀ : h (τ / 2 + 1 / 2) = 0 := by
    rw [thetaProd_eq_zero_iff hτ]
    exact ⟨0, 0, by push_cast; ring⟩
  have hgz₀ : g (τ / 2 + 1 / 2) = 0 := jacobiTheta₂_half_eq_zero τ
  have hhd_ne : deriv h (τ / 2 + 1 / 2) ≠ 0 := deriv_thetaProd_half_ne_zero hτ
  -- Periodicity of `g` and `h` on lattice `ℤ * τ + ℤ`
  have hshift_eq : ∀ (k m : ℤ) (w : ℂ),
      ∃ c : ℂ, c ≠ 0 ∧ g (w + (k : ℂ) * τ + (m : ℂ)) = c * g w ∧
        h (w + (k : ℂ) * τ + (m : ℂ)) = c * h w := by
    have hshift_m : ∀ (m : ℤ) (w : ℂ), g (w + (m : ℂ)) = g w ∧ h (w + (m : ℂ)) = h w := by
      intro m
      induction m using Int.induction_on with
      | zero => intro w; simp
      | succ m ih =>
        intro w
        have : w + ((m + 1 : ℤ) : ℂ) = (w + (m : ℂ)) + 1 := by push_cast; ring
        rw [this]
        exact ⟨(jacobiTheta₂_add_left _ τ).trans (ih w).1,
          (thetaProd_add_one τ _).trans (ih w).2⟩
      | pred m ih =>
        intro w
        have hstep1 := (jacobiTheta₂_add_left (w - (m : ℂ) - 1) τ)
        have hstep2 := (thetaProd_add_one τ (w - (m : ℂ) - 1))
        rw [show w - (m : ℂ) - 1 + 1 = w + ((-m : ℤ) : ℂ) by push_cast; ring] at hstep1 hstep2
        have : w + ((-m - 1 : ℤ) : ℂ) = w - (m : ℂ) - 1 := by push_cast; ring
        rw [this]
        exact ⟨hstep1.symm.trans (ih w).1, hstep2.symm.trans (ih w).2⟩
    have hshift_k : ∀ (k : ℤ) (w : ℂ),
        ∃ c : ℂ, c ≠ 0 ∧ g (w + (k : ℂ) * τ) = c * g w ∧ h (w + (k : ℂ) * τ) = c * h w := by
      intro k
      induction k using Int.induction_on with
      | zero => intro w; exact ⟨1, one_ne_zero, by simp, by simp⟩
      | succ k ih =>
        intro w
        obtain ⟨c, hc, hg1, hh1⟩ := ih w
        refine ⟨cexp (-π * I * (τ + 2 * (w + (k : ℂ) * τ))) * c,
          mul_ne_zero (Complex.exp_ne_zero _) hc, ?_, ?_⟩
        · dsimp only [g] at hg1 ⊢
          push_cast at hg1 ⊢
          rw [show w + ((k : ℂ) + 1) * τ = (w + (k : ℂ) * τ) + τ by ring,
            jacobiTheta₂_add_left', hg1, ← mul_assoc]
        · dsimp only [h] at hh1 ⊢
          push_cast at hh1 ⊢
          rw [show w + ((k : ℂ) + 1) * τ = (w + (k : ℂ) * τ) + τ by ring,
            thetaProd_add_tau hτ, hh1, ← mul_assoc]
      | pred k ih =>
        intro w
        obtain ⟨c, hc, hg1, hh1⟩ := ih w
        let e := cexp (-π * I * (τ + 2 * (w + ((-k - 1 : ℤ) : ℂ) * τ)))
        have he : e ≠ 0 := Complex.exp_ne_zero _
        refine ⟨e⁻¹ * c, mul_ne_zero (inv_ne_zero he) hc, ?_, ?_⟩
        · have hstep := jacobiTheta₂_add_left' (w + ((-k - 1 : ℤ) : ℂ) * τ) τ
          rw [show w + ((-k - 1 : ℤ) : ℂ) * τ + τ = w + ((-k : ℤ) : ℂ) * τ by push_cast; ring] at hstep
          change g (w + ((-k : ℤ) : ℂ) * τ) = e * g (w + ((-k - 1 : ℤ) : ℂ) * τ) at hstep
          rw [hg1] at hstep
          apply mul_left_cancel₀ he
          rw [← hstep]; field_simp [he]
        · have hstep := thetaProd_add_tau hτ (w + ((-k - 1 : ℤ) : ℂ) * τ)
          rw [show w + ((-k - 1 : ℤ) : ℂ) * τ + τ = w + ((-k : ℤ) : ℂ) * τ by push_cast; ring] at hstep
          change h (w + ((-k : ℤ) : ℂ) * τ) = e * h (w + ((-k - 1 : ℤ) : ℂ) * τ) at hstep
          rw [hh1] at hstep
          apply mul_left_cancel₀ he
          rw [← hstep]; field_simp [he]
    intro k m w
    obtain ⟨c, hc, hgk, hhk⟩ := hshift_k k w
    refine ⟨c, hc, ?_, ?_⟩
    · rw [(hshift_m m (w + (k : ℂ) * τ)).1, hgk]
    · rw [(hshift_m m (w + (k : ℂ) * τ)).2, hhk]
  -- Construct the entire doubly-periodic quotient `f = g / h`
  let f : ℂ → ℂ := fun w => if h w = 0 then deriv g (τ / 2 + 1 / 2) / deriv h (τ / 2 + 1 / 2) else g w / h w
  have hf_per : ∀ (k m : ℤ) (w : ℂ), f (w + (k : ℂ) * τ + (m : ℂ)) = f w := by
    intro k m w
    obtain ⟨c, hc, hgk, hhk⟩ := hshift_eq k m w
    dsimp only [f]
    rw [hgk, hhk]; simp only [mul_eq_zero_iff_left hc]
    split_ifs with h0
    · rfl
    · exact mul_div_mul_left _ _ hc
  -- Differentiability at `z₀ = τ / 2 + 1 / 2` via `dslope`
  have hf_diff_z0 : DifferentiableAt ℂ f (τ / 2 + 1 / 2) := by
    let z₀ : ℂ := τ / 2 + 1 / 2
    have hds_g : DifferentiableAt ℂ (dslope g z₀) z₀ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg_diff.differentiableOn z₀ (Set.mem_univ _)
        |>.differentiableAt Filter.univ_mem
    have hds_h : DifferentiableAt ℂ (dslope h z₀) z₀ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hh_diff.differentiableOn z₀ (Set.mem_univ _)
        |>.differentiableAt Filter.univ_mem
    have hds_h_ne : dslope h z₀ z₀ ≠ 0 := by
      rw [dslope_same]; exact hhd_ne
    have hq_diff : DifferentiableAt ℂ (fun w => dslope g z₀ w / dslope h z₀ w) z₀ :=
      hds_g.div hds_h hds_h_ne
    -- Show `dslope g z₀ w / dslope h z₀ w = f w` on a neighborhood of `z₀`
    have hne_near : ∀ᶠ w in 𝓝 z₀, dslope h z₀ w ≠ 0 :=
      hds_h.continuousAt.eventually_ne hds_h_ne
    refine hq_diff.congr_of_eventuallyEq ?_
    filter_upwards [hne_near] with w hw
    by_cases hwz : w = z₀
    · subst hwz
      simp only [dslope_same]; dsimp only [f, z₀]; rw [if_pos hz₀]
    · have hh_eq : h w = (w - z₀) * dslope h z₀ w := by
        have h1 := (sub_smul_dslope h z₀ w).symm
        rw [show h z₀ = 0 from hz₀, sub_zero, smul_eq_mul] at h1
        exact h1
      have hg_eq : g w = (w - z₀) * dslope g z₀ w := by
        have h1 := (sub_smul_dslope g z₀ w).symm
        rw [show g z₀ = 0 from hgz₀, sub_zero, smul_eq_mul] at h1
        exact h1
      have hw_ne : w - z₀ ≠ 0 := sub_ne_zero.mpr hwz
      have hhw : h w ≠ 0 := by rw [hh_eq]; exact mul_ne_zero hw_ne hw
      simp only [f, if_neg hhw, hg_eq, hh_eq]
      exact mul_div_mul_left _ _ hw_ne
  -- Differentiability everywhere on `ℂ`
  have hf_diff : Differentiable ℂ f := by
    intro w
    by_cases hw : h w = 0
    · obtain ⟨k, m, rfl⟩ := (thetaProd_eq_zero_iff hτ w).mp hw
      have htrans : f = fun u => f ((u - ((k : ℂ) * τ + (m : ℂ))) + (k : ℂ) * τ + (m : ℂ)) := by
        funext u; congr 1; ring
      have hcomp : DifferentiableAt ℂ (fun u => f (u - ((k : ℂ) * τ + (m : ℂ))))
          (((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2)) := by
        have harg : ((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2) - ((k : ℂ) * τ + (m : ℂ)) =
            τ / 2 + 1 / 2 := by ring
        have hd1 : DifferentiableAt ℂ f
            ((fun u : ℂ => u - ((k : ℂ) * τ + (m : ℂ))) (((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2))) := by
          dsimp only; rw [harg]; exact hf_diff_z0
        have hd2 : DifferentiableAt ℂ (fun u : ℂ => u - ((k : ℂ) * τ + (m : ℂ)))
            (((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2)) :=
          differentiableAt_id.fun_sub (differentiableAt_const _)
        obtain ⟨f', hf'⟩ := hd1
        obtain ⟨g', hg'⟩ := hd2
        exact (HasFDerivAt.comp (g := f) (f := fun u : ℂ => u - ((k : ℂ) * τ + (m : ℂ)))
          (((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2)) hf' hg').differentiableAt
      have heq : (fun u => f (u - ((k : ℂ) * τ + (m : ℂ)))) = f := by
        funext u
        have h1 := (hf_per k m (u - ((k : ℂ) * τ + (m : ℂ)))).symm
        rwa [show u - ((k : ℂ) * τ + (m : ℂ)) + (k : ℂ) * τ + (m : ℂ) = u by ring] at h1
      rwa [heq] at hcomp
    · have hne_near : ∀ᶠ u in 𝓝 w, h u ≠ 0 := hh_diff.continuous.continuousAt.eventually_ne hw
      refine ((hg_diff w).div (hh_diff w) hw).congr_of_eventuallyEq ?_
      filter_upwards [hne_near] with u hu
      simp [f, hu]
  -- Boundedness of `f` on `ℂ` via the compact fundamental parallelogram
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    let P : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) * τ + (p.2 : ℂ)) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hP_comp : IsCompact P :=
      (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hsub : Set.range f ⊆ f '' P := by
      rintro _ ⟨w, rfl⟩
      let s : ℝ := w.im / τ.im
      let k : ℤ := ⌊s⌋
      let a : ℝ := s - (k : ℝ)
      let t : ℝ := (w - (s : ℂ) * τ).re
      let m : ℤ := ⌊t⌋
      let b : ℝ := t - (m : ℝ)
      let w₀ : ℂ := (a : ℂ) * τ + (b : ℂ)
      have hw₀_mem : w₀ ∈ P := by
        refine ⟨(a, b), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
        · exact sub_nonneg.mpr (Int.floor_le s)
        · linarith [Int.lt_floor_add_one s]
        · exact sub_nonneg.mpr (Int.floor_le t)
        · linarith [Int.lt_floor_add_one t]
      have hw_eq : w = w₀ + (k : ℂ) * τ + (m : ℂ) := by
        apply Complex.ext
        · simp only [w₀, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, intCast_re,
            intCast_im]
          dsimp only [b, t, a, s]
          simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          ring
        · simp only [w₀, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_re,
            intCast_im]
          dsimp only [a, s]
          have hne : τ.im ≠ 0 := hτ.ne'
          field_simp [hne]
          ring
      exact ⟨w₀, hw₀_mem, by rw [hw_eq, hf_per k m w₀]⟩
    exact (hP_comp.image hf_diff.continuous).isBounded.subset hsub
  -- Liouville: `f` is constant `c`, so `g w = c * h w` for all `w`
  let c := f 0
  have hf_const : ∀ w, f w = c := fun w => hf_diff.apply_eq_apply_of_bounded hf_bdd w 0
  have hgh : ∀ w, g w = c * h w := by
    intro w
    by_cases hw : h w = 0
    · obtain ⟨k, m, rfl⟩ := (thetaProd_eq_zero_iff hτ w).mp hw
      obtain ⟨d, _, hgk, _⟩ := hshift_eq k m (τ / 2 + 1 / 2)
      have harg : (τ / 2 + 1 / 2) + (k : ℂ) * τ + (m : ℂ) = ((k : ℂ) + 1 / 2) * τ + ((m : ℂ) + 1 / 2) := by
        ring
      rw [← harg, hgk, hgz₀, mul_zero, harg, hw, mul_zero]
    · have := hf_const w
      simp only [f, if_neg hw] at this
      rw [← this, div_mul_cancel₀ _ hw]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hg0 : ∀ x : ℝ, jacobiTheta₂ (x : ℂ) τ = 0 := fun x => by
      simpa [g, hc0] using hgh (x : ℂ)
    have hint := integral_jacobiTheta₂_eq_one hτ
    simp [hg0] at hint
  have hh_ne : h z ≠ 0 := by
    rw [ne_eq, thetaProd_eq_zero_iff hτ]
    rintro ⟨k, m, hkm⟩
    exact hz k m hkm
  change g z ≠ 0
  rw [hgh z]
  exact mul_ne_zero hc_ne hh_ne

end ThetaNonvanishing

/- ### Section 3: Theta with characteristics and level-`N` Siegel units -/

section SiegelUnits

private def thetaChar (α β : ℝ) (τ : ℂ) : ℂ :=
  cexp (π * I * (α : ℂ) ^ 2 * τ + 2 * π * I * (α : ℂ) * (β : ℂ)) *
    jacobiTheta₂ ((α : ℂ) * τ + (β : ℂ)) τ

private lemma differentiableOn_thetaChar (α β : ℝ) :
    DifferentiableOn ℂ (thetaChar α β) {z : ℂ | 0 < z.im} := by
  intro τ hτ
  have h1 : DifferentiableAt ℂ (fun z : ℂ => cexp (π * I * (α : ℂ) ^ 2 * z + 2 * π * I * (α : ℂ) * (β : ℂ))) τ := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ ((α : ℂ) * z + (β : ℂ)) z) τ := by
    have hfd : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        ((fun z : ℂ => ((α : ℂ) * z + (β : ℂ), z)) τ) :=
      (hasFDerivAt_jacobiTheta₂ ((α : ℂ) * τ + (β : ℂ)) hτ).differentiableAt
    have hpair : DifferentiableAt ℂ (fun z : ℂ => ((α : ℂ) * z + (β : ℂ), z)) τ :=
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (α : ℂ) * z + (β : ℂ)) τ).prodMk differentiableAt_id
    obtain ⟨f', hf'⟩ := hfd
    obtain ⟨g', hg'⟩ := hpair
    exact (HasFDerivAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
      (f := fun z : ℂ => ((α : ℂ) * z + (β : ℂ), z)) τ hf' hg').differentiableAt
  exact (h1.mul h2).differentiableWithinAt

private lemma thetaChar_eq_tsum {α β : ℝ} {τ : ℂ} :
    thetaChar α β τ = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + (α : ℂ)) ^ 2 * τ +
      2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)) := by
  rw [thetaChar, jacobiTheta₂, ← tsum_mul_left]
  congr 1; funext n
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1; ring

private lemma thetaChar_add_one_left (α β : ℝ) (τ : ℂ) :
    thetaChar (α + 1) β τ = thetaChar α β τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1; funext n
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  push_cast
  congr 1; ring

private lemma thetaChar_add_one_right (α β : ℝ) (τ : ℂ) :
    thetaChar α (β + 1) τ = cexp (2 * π * I * (α : ℂ)) * thetaChar α β τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum, ← tsum_mul_left]
  congr 1; funext n
  rw [← Complex.exp_add]
  have h1 : cexp (2 * π * I * (n : ℂ)) = 1 := by
    rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I n
  have hsplit : π * I * ((n : ℂ) + (α : ℂ)) ^ 2 * τ +
      2 * π * I * ((n : ℂ) + (α : ℂ)) * ((β : ℂ) + 1) =
      (2 * π * I * (α : ℂ) + (π * I * ((n : ℂ) + (α : ℂ)) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ))) + 2 * π * I * (n : ℂ) := by ring
  push_cast
  rw [hsplit, Complex.exp_add, h1, mul_one]

private lemma thetaChar_add_int_left (α β : ℝ) (k : ℤ) (τ : ℂ) :
    thetaChar (α + k) β τ = thetaChar α β τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, thetaChar_add_one_left, ih]
  | pred k ih =>
    have := thetaChar_add_one_left (α + ((-k - 1 : ℤ) : ℝ)) β τ
    rw [show α + ((-k - 1 : ℤ) : ℝ) + 1 = α + ((-k : ℤ) : ℝ) by push_cast; ring] at this
    exact this.symm.trans ih

private lemma thetaChar_add_int_right (α β : ℝ) (m : ℤ) (τ : ℂ) :
    thetaChar α (β + m) τ = cexp (2 * π * I * (α : ℂ) * (m : ℂ)) * thetaChar α β τ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, thetaChar_add_one_right, ih, ← mul_assoc,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  | pred m ih =>
    have := thetaChar_add_one_right α (β + ((-m - 1 : ℤ) : ℝ)) τ
    rw [show β + ((-m - 1 : ℤ) : ℝ) + 1 = β + ((-m : ℤ) : ℝ) by push_cast; ring] at this
    rw [ih] at this
    have he : cexp (2 * π * I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ he
    rw [← this, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

private lemma thetaChar_T (α β : ℝ) (τ : ℂ) :
    thetaChar α β (τ + 1) =
      cexp (-π * I * (α : ℂ) * ((α : ℂ) + 1)) * thetaChar α (β + α + 1 / 2) τ := by
  rw [thetaChar_eq_tsum, thetaChar_eq_tsum, ← tsum_mul_left]
  congr 1; funext n
  rw [← Complex.exp_add]
  have hpar : Even (n ^ 2 - n) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨2 * k ^ 2 - k, ?_⟩; ring
    · refine ⟨2 * k ^ 2 + k, ?_⟩; ring
  obtain ⟨r, hr⟩ := hpar
  have h1 : cexp (π * I * ((n : ℂ) ^ 2 - (n : ℂ))) = 1 := by
    have hcast : ((n : ℂ) ^ 2 - (n : ℂ)) = 2 * (r : ℂ) := by
      have : n ^ 2 - n = 2 * r := by omega
      exact_mod_cast this
    rw [hcast, show π * I * (2 * (r : ℂ)) = (r : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I r
  have hexp : π * I * ((n : ℂ) + (α : ℂ)) ^ 2 * (τ + 1) +
      2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ) =
      (-π * I * (α : ℂ) * ((α : ℂ) + 1) + (π * I * ((n : ℂ) + (α : ℂ)) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + (α : ℂ)) * (((β + α + 1 / 2 : ℝ) : ℂ)))) +
      π * I * ((n : ℂ) ^ 2 - (n : ℂ)) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, h1, mul_one]

private lemma thetaChar_S (α β : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar α β (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (α : ℂ) * (β : ℂ)) * thetaChar β (-α) τ := by
  have hτne : τ ≠ 0 := fun h => by simp [h] at hτ
  have hne : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτne)]
    exact Complex.exp_ne_zero _
  have hfe := jacobiTheta₂_functional_equation ((β : ℂ) * τ - (α : ℂ)) τ
  have harg : ((β : ℂ) * τ - (α : ℂ)) / τ = (α : ℂ) * (-1 / τ) + (β : ℂ) := by
    field_simp [hτne]; ring
  rw [harg] at hfe
  have hsolve : jacobiTheta₂ ((α : ℂ) * (-1 / τ) + (β : ℂ)) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ) *
        jacobiTheta₂ ((β : ℂ) * τ - (α : ℂ)) τ := by
    rw [hfe]
    have hinv : cexp (π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ) *
        cexp (-π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add]
      rw [show π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ +
        -π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ = 0 by ring, Complex.exp_zero]
    calc
      jacobiTheta₂ ((α : ℂ) * (-1 / τ) + (β : ℂ)) (-1 / τ)
          = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
              (cexp (π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ) *
                cexp (-π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ)) *
              jacobiTheta₂ ((α : ℂ) * (-1 / τ) + (β : ℂ)) (-1 / τ) := by
            rw [mul_one_div_cancel hne, hinv, one_mul, one_mul]
      _ = _ := by ring
  unfold thetaChar
  rw [hsolve]
  have harg2 : (β : ℂ) * τ + ((-α : ℝ) : ℂ) = (β : ℂ) * τ - (α : ℂ) := by push_cast; ring
  rw [harg2]
  have hexp : cexp (π * I * (α : ℂ) ^ 2 * (-1 / τ) + 2 * π * I * (α : ℂ) * (β : ℂ)) *
      cexp (π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ) =
      cexp (2 * π * I * (α : ℂ) * (β : ℂ)) *
        cexp (π * I * (β : ℂ) ^ 2 * τ + 2 * π * I * (β : ℂ) * ((-α : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hτne]; ring
  calc
    cexp (π * I * (α : ℂ) ^ 2 * (-1 / τ) + 2 * π * I * (α : ℂ) * (β : ℂ)) *
        ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ) *
          jacobiTheta₂ ((β : ℂ) * τ - (α : ℂ)) τ)
        = (-I * τ) ^ (1 / 2 : ℂ) *
            (cexp (π * I * (α : ℂ) ^ 2 * (-1 / τ) + 2 * π * I * (α : ℂ) * (β : ℂ)) *
              cexp (π * I * ((β : ℂ) * τ - (α : ℂ)) ^ 2 / τ)) *
            jacobiTheta₂ ((β : ℂ) * τ - (α : ℂ)) τ := by ring
    _ = _ := by rw [hexp]; ring

private def siegelUnit (N : ℕ+) (a : Fin 2 → ZMod (N : ℕ)) (z : ℂ) : ℂ :=
  thetaChar (((a 0).val : ℝ) / (N : ℝ) + 1 / 2) (((a 1).val : ℝ) / (N : ℝ) + 1 / 2) z ^
    (24 * (N : ℕ) ^ 2) / (ModularForm.eta z ^ (24 * (N : ℕ) ^ 2))

private lemma cexp_pow_24N2_of_half_rat (N : ℕ+) (k : ℤ) :
    cexp (2 * π * I * ((k : ℂ) / (2 * (N : ℂ) ^ 2))) ^ (24 * (N : ℕ) ^ 2) = 1 := by
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have : ((24 * (N : ℕ) ^ 2 : ℕ) : ℂ) * (2 * π * I * ((k : ℂ) / (2 * (N : ℂ) ^ 2))) =
      ((12 * k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp [hN]; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I (12 * k)

private lemma thetaChar_pow_24N2_eq_of_mod (N : ℕ+) (r₁ s₁ r₂ s₂ : ℤ)
    (hr : (r₁ : ZMod (N : ℕ)) = (r₂ : ZMod (N : ℕ)))
    (hs : (s₁ : ZMod (N : ℕ)) = (s₂ : ZMod (N : ℕ))) (τ : ℂ) :
    thetaChar ((r₁ : ℝ) / (N : ℝ) + 1 / 2) ((s₁ : ℝ) / (N : ℝ) + 1 / 2) τ ^ (24 * (N : ℕ) ^ 2) =
      thetaChar ((r₂ : ℝ) / (N : ℝ) + 1 / 2) ((s₂ : ℝ) / (N : ℝ) + 1 / 2) τ ^ (24 * (N : ℕ) ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hd1 : ((N : ℕ) : ℤ) ∣ r₁ - r₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hr
  have hd2 : ((N : ℕ) : ℤ) ∣ s₁ - s₂ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hs
  obtain ⟨k, hk⟩ := hd1
  obtain ⟨m, hm⟩ := hd2
  have hα : (r₁ : ℝ) / (N : ℝ) + 1 / 2 = ((r₂ : ℝ) / (N : ℝ) + 1 / 2) + (k : ℝ) := by
    have : (r₁ : ℝ) = (r₂ : ℝ) + (N : ℝ) * (k : ℝ) := by exact_mod_cast (by linarith : r₁ = r₂ + N * k)
    rw [this]; field_simp [hN]; ring
  have hβ : (s₁ : ℝ) / (N : ℝ) + 1 / 2 = ((s₂ : ℝ) / (N : ℝ) + 1 / 2) + (m : ℝ) := by
    have : (s₁ : ℝ) = (s₂ : ℝ) + (N : ℝ) * (m : ℝ) := by exact_mod_cast (by linarith : s₁ = s₂ + N * m)
    rw [this]; field_simp [hN]; ring
  rw [hα, hβ, thetaChar_add_int_left, thetaChar_add_int_right, mul_pow]
  have hpow1 : cexp (2 * π * I * (((r₂ : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) * (m : ℂ)) ^ (24 * (N : ℕ) ^ 2) = 1 := by
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have heq : 2 * π * I * (((r₂ : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) * (m : ℂ) =
        2 * π * I * ((((2 * r₂ + (N : ℤ)) * m * (N : ℤ) : ℤ) : ℂ) / (2 * (N : ℂ) ^ 2)) := by
      push_cast; field_simp [hNc]
    rw [heq]
    exact cexp_pow_24N2_of_half_rat N _
  rw [hpow1, one_mul]

private lemma differentiableOn_siegelUnit (N : ℕ+) (a : Fin 2 → ZMod (N : ℕ)) :
    DifferentiableOn ℂ (siegelUnit N a) {z : ℂ | 0 < z.im} := by
  intro z hz
  unfold siegelUnit
  have h1 : DifferentiableWithinAt ℂ
      (fun w : ℂ => thetaChar (((a 0).val : ℝ) / (N : ℝ) + 1 / 2)
        (((a 1).val : ℝ) / (N : ℝ) + 1 / 2) w ^ (24 * (N : ℕ) ^ 2)) {w : ℂ | 0 < w.im} z :=
    (differentiableOn_thetaChar _ _ z hz).fun_pow (24 * (N : ℕ) ^ 2)
  have h2 : DifferentiableWithinAt ℂ (fun w : ℂ => ModularForm.eta w ^ (24 * (N : ℕ) ^ 2))
      {w : ℂ | 0 < w.im} z :=
    ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).fun_pow (24 * (N : ℕ) ^ 2)).differentiableWithinAt
  exact h1.fun_div h2 (pow_ne_zero _ (eta_ne_zero hz))

private lemma siegelUnit_ne_zero (N : ℕ+) {a : Fin 2 → ZMod (N : ℕ)} (ha : a ≠ 0) (z : ℍ) :
    siegelUnit N a (z : ℂ) ≠ 0 := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  unfold siegelUnit
  refine div_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (eta_ne_zero z.2))
  unfold thetaChar
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  apply jacobiTheta₂_ne_zero_of_not_half_lattice z.2
  intro k m heq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have him := congrArg Complex.im heq
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_ofNat_im, one_im,
    zero_div, intCast_im] at him
  have hαeq : ((a 0).val : ℝ) / (N : ℝ) = (k : ℝ) := by
    have : (((a 0).val : ℝ) / (N : ℝ) + 1 / 2) * z.im = ((k : ℝ) + 1 / 2) * z.im := by
      simpa using him
    have := mul_right_cancel₀ z.2.ne' this
    linarith
  have hk0 : (a 0).val = 0 := by
    have hlt : ((a 0).val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast (a 0).val_lt)
    have hge : 0 ≤ ((a 0).val : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
    rw [hαeq] at hlt hge
    have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast hge
    have hk_lt : k < 1 := by exact_mod_cast hlt
    have hk_eq : k = 0 := by omega
    rw [hk_eq, Int.cast_zero, div_eq_zero_iff] at hαeq
    exact Nat.cast_eq_zero.mp (hαeq.resolve_right hNpos.ne')
  have hre := congrArg Complex.re heq
  simp only [hk0, Nat.cast_zero, zero_div] at hαeq
  have hk_z : k = 0 := by exact_mod_cast hαeq.symm
  subst hk_z
  simp only [hk0, Nat.cast_zero, zero_div, zero_add, Int.cast_zero, add_re, mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero, div_ofNat_re, div_ofNat_im, one_re, one_im,
    zero_div, intCast_re] at hre
  have hβeq : ((a 1).val : ℝ) / (N : ℝ) = (m : ℝ) := by linarith
  have hm0 : (a 1).val = 0 := by
    have hlt : ((a 1).val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast (a 1).val_lt)
    have hge : 0 ≤ ((a 1).val : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
    rw [hβeq] at hlt hge
    have hm_ge : (0 : ℤ) ≤ m := by exact_mod_cast hge
    have hm_lt : m < 1 := by exact_mod_cast hlt
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Int.cast_zero, div_eq_zero_iff] at hβeq
    exact Nat.cast_eq_zero.mp (hβeq.resolve_right hNpos.ne')
  apply ha
  funext i
  fin_cases i
  · exact (ZMod.val_eq_zero (a 0)).mp hk0
  · exact (ZMod.val_eq_zero (a 1)).mp hm0

private def redSL (N : ℕ+) : Matrix.SpecialLinearGroup (Fin 2) ℤ →*
    Matrix.SpecialLinearGroup (Fin 2) (ZMod (N : ℕ)) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (N : ℕ)))

private lemma redSL_apply (N : ℕ+) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ((redSL N γ : Matrix.SpecialLinearGroup (Fin 2) (ZMod (N : ℕ))) : Matrix (Fin 2) (Fin 2) (ZMod (N : ℕ))) i j =
      (γ.1 i j : ZMod (N : ℕ)) := rfl

private lemma eta_pow_24_T (z : ℍ) :
    ModularForm.eta ((ModularGroup.T • z : ℍ) : ℂ) ^ 24 = ModularForm.eta (z : ℂ) ^ 24 := by
  change ModularForm.discriminant (ModularGroup.T • z) = ModularForm.discriminant z
  rw [ModularForm.discriminant_eq_q_prod, ModularForm.discriminant_eq_q_prod,
    UpperHalfPlane.modular_T_smul]
  have hcoe : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = 1 + (z : ℂ) := UpperHalfPlane.coe_vadd 1 z
  rw [hcoe]
  have hq : Function.Periodic.qParam 1 (1 + (z : ℂ)) = Function.Periodic.qParam 1 (z : ℂ) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, one_mul]
  simp only [ModularForm.eta_q, hq]

private lemma eta_pow_24_S (z : ℍ) :
    ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) ^ 24 =
      (z : ℂ) ^ 12 * ModularForm.eta (z : ℂ) ^ 24 := by
  have hSz : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [div_eq_mul_inv]
  rw [hSz]
  have he : ModularForm.eta (-1 / (z : ℂ)) =
      (Complex.sqrt I)⁻¹ * (Complex.sqrt (z : ℂ) * ModularForm.eta (z : ℂ)) :=
    ModularForm.eta_comp_eq_csqrt_I_inv z.2
  have hsq24 (w : ℂ) (hw : w ≠ 0) : (Complex.sqrt w) ^ 24 = w ^ 12 := by
    have hsq : (Complex.sqrt w) ^ 2 = w := by
      change (w ^ (2⁻¹ : ℂ)) ^ 2 = w
      rw [Complex.cpow_def_of_ne_zero hw, sq, ← Complex.exp_add,
        show Complex.log w * (2⁻¹ : ℂ) + Complex.log w * (2⁻¹ : ℂ) = Complex.log w by ring,
        Complex.exp_log hw]
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, hsq]
  have hI12 : (I : ℂ) ^ 12 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, Complex.I_pow_four, one_pow]
  rw [he, mul_pow, mul_pow, inv_pow, hsq24 I Complex.I_ne_zero, hsq24 (z : ℂ) z.ne_zero,
    hI12, inv_one, one_mul]

private lemma siegelUnit_T (N : ℕ+) (a : Fin 2 → ZMod (N : ℕ)) (z : ℍ) :
    siegelUnit N a ((ModularGroup.T • z : ℍ) : ℂ) =
      siegelUnit N (Matrix.vecMul a (redSL N ModularGroup.T).1) (z : ℂ) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  unfold siegelUnit
  have hTz : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul]
    simp [UpperHalfPlane.coe_vadd, add_comm]
  rw [hTz]
  have heta : ModularForm.eta ((z : ℂ) + 1) ^ (24 * (N : ℕ) ^ 2) =
      ModularForm.eta (z : ℂ) ^ (24 * (N : ℕ) ^ 2) := by
    rw [pow_mul, pow_mul, ← hTz, eta_pow_24_T z]
  rw [heta]
  congr 1
  rw [thetaChar_T, mul_pow]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hfac : cexp (-π * I * ((((a 0).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) *
      (((((a 0).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) + 1)) ^ (24 * (N : ℕ) ^ 2) = 1 := by
    let r : ℤ := (a 0).val
    have hexp : -π * I * ((((a 0).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) *
        (((((a 0).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) + 1) =
        2 * π * I * (((-((2 * r + (N : ℤ)) * (2 * r + 3 * (N : ℤ))) : ℤ) : ℂ) / (8 * (N : ℂ) ^ 2)) := by
      simp only [r]; push_cast; field_simp [hNc]; ring
    rw [hexp, ← Complex.exp_nat_mul]
    have hmul : ((24 * (N : ℕ) ^ 2 : ℕ) : ℂ) *
        (2 * π * I * (((-((2 * r + (N : ℤ)) * (2 * r + 3 * (N : ℤ))) : ℤ) : ℂ) / (8 * (N : ℂ) ^ 2))) =
        ((-3 * ((2 * r + (N : ℤ)) * (2 * r + 3 * (N : ℤ))) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; field_simp [hNc]; ring
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hfac, one_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have harg : (((a 1).val : ℝ) / (N : ℝ) + 1 / 2) + (((a 0).val : ℝ) / (N : ℝ) + 1 / 2) + 1 / 2 =
      ((((a 0).val + (a 1).val + (N : ℕ) : ℤ) : ℝ) / (N : ℝ) + 1 / 2) := by
    push_cast; field_simp [hN]; ring
  rw [harg]
  have hredT : (redSL N ModularGroup.T).1 = !![1, 1; 0, 1] := by
    ext i j; rw [redSL_apply]; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]
  have hv0 : Matrix.vecMul a (redSL N ModularGroup.T).1 0 = a 0 := by
    rw [hredT]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hv1 : Matrix.vecMul a (redSL N ModularGroup.T).1 1 = a 0 + a 1 := by
    rw [hredT]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hr : ((((a 0).val : ℤ) : ZMod (N : ℕ))) =
      (((Matrix.vecMul a (redSL N ModularGroup.T).1 0).val : ℤ) : ZMod (N : ℕ)) := by
    simp [hv0]
  have hs : ((((a 0).val + (a 1).val + (N : ℕ) : ℤ) : ZMod (N : ℕ))) =
      (((Matrix.vecMul a (redSL N ModularGroup.T).1 1).val : ℤ) : ZMod (N : ℕ)) := by
    simp [hv1]
  simpa using thetaChar_pow_24N2_eq_of_mod N ((a 0).val : ℤ)
    ((a 0).val + (a 1).val + (N : ℕ) : ℤ)
    ((Matrix.vecMul a (redSL N ModularGroup.T).1 0).val : ℤ)
    ((Matrix.vecMul a (redSL N ModularGroup.T).1 1).val : ℤ) hr hs (z : ℂ)

private lemma cpow_half_pow_24 (w : ℂ) (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)) ^ 24 = w ^ 12 := by
  have hsq : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [Complex.cpow_def_of_ne_zero hw, sq, ← Complex.exp_add,
      show Complex.log w * (1 / 2 : ℂ) + Complex.log w * (1 / 2 : ℂ) = Complex.log w by ring,
      Complex.exp_log hw]
  rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, hsq]

private lemma siegelUnit_S (N : ℕ+) (a : Fin 2 → ZMod (N : ℕ)) (z : ℍ) :
    siegelUnit N a ((ModularGroup.S • z : ℍ) : ℂ) =
      siegelUnit N (Matrix.vecMul a (redSL N ModularGroup.S).1) (z : ℂ) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  unfold siegelUnit
  have hSz : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [div_eq_mul_inv]
  have heta : ModularForm.eta ((ModularGroup.S • z : ℍ) : ℂ) ^ (24 * (N : ℕ) ^ 2) =
      (z : ℂ) ^ (12 * (N : ℕ) ^ 2) * ModularForm.eta (z : ℂ) ^ (24 * (N : ℕ) ^ 2) := by
    rw [pow_mul, eta_pow_24_S z, mul_pow, ← pow_mul, ← pow_mul]
  rw [heta, hSz, thetaChar_S _ _ z.2]
  have hzne : (z : ℂ) ≠ 0 := z.ne_zero
  have hwne : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hzne
  have hcpow : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (24 * (N : ℕ) ^ 2) = (z : ℂ) ^ (12 * (N : ℕ) ^ 2) := by
    rw [pow_mul, cpow_half_pow_24 _ hwne, mul_pow,
      show (-I : ℂ) ^ 12 = 1 by
        have : (-I : ℂ) ^ 4 = 1 := by ring_nf; simp
        rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, this, one_pow],
      one_mul, ← pow_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hfac : cexp (2 * π * I * ((((a 0).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) *
      ((((a 1).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ)) ^ (24 * (N : ℕ) ^ 2) = 1 := by
    let r : ℤ := (a 0).val
    let s : ℤ := (a 1).val
    have hexp : 2 * π * I * ((((a 0).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) *
        ((((a 1).val : ℝ) / (N : ℝ) + 1 / 2 : ℝ) : ℂ) =
        2 * π * I * ((((2 * r + (N : ℤ)) * (2 * s + (N : ℤ)) : ℤ) : ℂ) / (4 * (N : ℂ) ^ 2)) := by
      simp only [r, s]; push_cast; field_simp [hNc]; ring
    rw [hexp, ← Complex.exp_nat_mul]
    have hmul : ((24 * (N : ℕ) ^ 2 : ℕ) : ℂ) *
        (2 * π * I * ((((2 * r + (N : ℤ)) * (2 * s + (N : ℤ)) : ℤ) : ℂ) / (4 * (N : ℂ) ^ 2))) =
        ((6 * ((2 * r + (N : ℤ)) * (2 * s + (N : ℤ))) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; field_simp [hNc]; ring
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [mul_pow, mul_pow, hcpow, hfac, mul_one]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hzne)]
  congr 1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have harg : -(((a 0).val : ℝ) / (N : ℝ) + 1 / 2) =
      (((-(a 0).val - (N : ℤ) : ℤ) : ℝ) / (N : ℝ) + 1 / 2) := by
    push_cast; field_simp [hN]; ring
  rw [harg]
  have hredS : (redSL N ModularGroup.S).1 = !![0, -1; 1, 0] := by
    ext i j; rw [redSL_apply]; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
  have hv0 : Matrix.vecMul a (redSL N ModularGroup.S).1 0 = a 1 := by
    rw [hredS]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hv1 : Matrix.vecMul a (redSL N ModularGroup.S).1 1 = -a 0 := by
    rw [hredS]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hr : ((((a 1).val : ℤ) : ZMod (N : ℕ))) =
      (((Matrix.vecMul a (redSL N ModularGroup.S).1 0).val : ℤ) : ZMod (N : ℕ)) := by
    simp [hv0]
  have hs : (((-(a 0).val - (N : ℤ) : ℤ) : ZMod (N : ℕ))) =
      (((Matrix.vecMul a (redSL N ModularGroup.S).1 1).val : ℤ) : ZMod (N : ℕ)) := by
    simp [hv1]
  simpa using thetaChar_pow_24N2_eq_of_mod N ((a 1).val : ℤ) (-(a 0).val - (N : ℤ) : ℤ)
    ((Matrix.vecMul a (redSL N ModularGroup.S).1 0).val : ℤ)
    ((Matrix.vecMul a (redSL N ModularGroup.S).1 1).val : ℤ) hr hs (z : ℂ)

private lemma siegelUnit_sl2z (N : ℕ+) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ (a : Fin 2 → ZMod (N : ℕ)) (z : ℍ),
      siegelUnit N a ((γ • z : ℍ) : ℂ) =
        siegelUnit N (Matrix.vecMul a (redSL N γ).1) (z : ℂ) := by
  refine sl2z_induction (P := fun γ => ∀ (a : Fin 2 → ZMod (N : ℕ)) (z : ℍ), siegelUnit N a ((γ • z : ℍ) : ℂ) = siegelUnit N (Matrix.vecMul a (redSL N γ).1) (z : ℂ)) ?_ ?_ ?_ ?_ ?_ γ
  · intro a z; simp [redSL]
  · intro a z; exact siegelUnit_S N a z
  · intro a z; exact siegelUnit_T N a z
  · intro g₁ g₂ h₁ h₂ a z
    rw [mul_smul, h₁ a (g₂ • z), h₂ _ z, map_mul]
    congr 1
    exact Matrix.vecMul_vecMul a (redSL N g₁).1 (redSL N g₂).1
  · intro g hg a z
    have h := hg (Matrix.vecMul a (redSL N g⁻¹).1) (g⁻¹ • z)
    rw [smul_inv_smul] at h
    have hmul : Matrix.vecMul (Matrix.vecMul a (redSL N g⁻¹).1) (redSL N g).1 = a := by
      rw [Matrix.vecMul_vecMul]
      have h1 : (redSL N g⁻¹).1 * (redSL N g).1 = (redSL N (g⁻¹ * g)).1 := by rw [map_mul]; rfl
      rw [h1, inv_mul_cancel, map_one]
      exact Matrix.vecMul_one a
    rw [hmul] at h
    exact h.symm

/-- Exact integer order of `siegelUnit N a` in `qParam 1 z`: `12 N² B₂((a 0).val / N)`. -/
private def ordCoeff (N : ℕ+) (x : ZMod (N : ℕ)) : ℤ :=
  12 * (x.val : ℤ) ^ 2 - 12 * (N : ℤ) * (x.val : ℤ) + 2 * (N : ℤ) ^ 2

private lemma tendsto_tsum_theta_tail {α β : ℝ} {c : ℝ}
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, n ≠ -1 → n ≠ 0 →
      c + δ ≤ ((n : ℝ) + α) ^ 2) :
    Tendsto (fun z : ℍ => ∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else
      cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
        2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)))
      atImInfty (𝓝 0) := by
  obtain ⟨δ, hδ, hδ_le⟩ := hgap
  -- For `z.im ≥ 1`, dominate uniformly by an integrable/summable Gaussian bound times `exp(-π δ z.im / 2)`
  have hdom : ∀ (z : ℍ), 1 ≤ z.im →
      ∀ n : ℤ, ‖if n = -1 ∨ n = 0 then (0 : ℂ) else
        cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
          2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ))‖ ≤
        Real.exp (-π * (δ / 2) * z.im) *
          Real.exp (-π / 2 * (((n : ℝ) + α) ^ 2 - c)) := by
    intro z hz1 n
    by_cases hn : n = -1 ∨ n = 0
    · rw [if_pos hn, norm_zero]
      positivity
    · rw [if_neg hn, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
      have hre : (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
          2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)).re =
          -π * (((n : ℝ) + α) ^ 2 - c) * z.im := by
        simp only [sq, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
          Complex.I_re, Complex.I_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
          UpperHalfPlane.coe_im]
        ring
      rw [hre]
      push Not at hn
      have hle := hδ_le n hn.1 hn.2
      have hpos : δ ≤ ((n : ℝ) + α) ^ 2 - c := by linarith
      have h1 : δ * z.im ≤ (((n : ℝ) + α) ^ 2 - c) * z.im :=
        mul_le_mul_of_nonneg_right hpos (by linarith)
      have h2 : (((n : ℝ) + α) ^ 2 - c) ≤ (((n : ℝ) + α) ^ 2 - c) * z.im :=
        le_mul_of_one_le_right (by linarith) hz1
      nlinarith [Real.pi_pos]
  have hsum : Summable (fun n : ℤ => Real.exp (-π / 2 * (((n : ℝ) + α) ^ 2 - c))) := by
    have h0 := summable_pow_mul_jacobiTheta₂_term_bound |α| (show (0 : ℝ) < 1 / 2 by norm_num) 0
    have h1 := h0.mul_left (Real.exp (-π / 2 * (α ^ 2 - c)))
    refine h1.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_)
    rw [pow_zero, one_mul, ← Real.exp_add, Real.exp_le_exp]
    have hle : -(n : ℝ) * α ≤ |α| * ((|n| : ℤ) : ℝ) := by
      have : -((n : ℝ) * α) ≤ |(n : ℝ) * α| := neg_le_abs _
      rw [abs_mul, mul_comm, ← Int.cast_abs] at this
      linarith
    have hsq : ((n : ℝ) + α) ^ 2 = (n : ℝ) ^ 2 + 2 * (n : ℝ) * α + α ^ 2 := by ring
    rw [hsq]
    have hnn : 0 ≤ |α| * ((|n| : ℤ) : ℝ) :=
      mul_nonneg (abs_nonneg α) (by exact_mod_cast abs_nonneg n)
    nlinarith [Real.pi_pos, hle, hnn]
  let S := ∑' n : ℤ, Real.exp (-π / 2 * (((n : ℝ) + α) ^ 2 - c))
  have hbound : ∀ᶠ z : ℍ in atImInfty,
      ‖∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else
        cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
          2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ))‖ ≤
        Real.exp (-π * (δ / 2) * z.im) * S := by
    filter_upwards [Filter.preimage_mem_comap (Filter.Ici_mem_atTop (1 : ℝ))] with z hz1
    have hsum_z : Summable (fun n : ℤ => Real.exp (-π * (δ / 2) * z.im) *
        Real.exp (-π / 2 * (((n : ℝ) + α) ^ 2 - c))) := hsum.mul_left _
    calc
      ‖∑' n : ℤ, _‖ ≤ ∑' n : ℤ, ‖_‖ := norm_tsum_le_tsum_norm (hsum_z.of_norm_bounded (hdom z hz1)).norm
      _ ≤ ∑' n : ℤ, (Real.exp (-π * (δ / 2) * z.im) * Real.exp (-π / 2 * (((n : ℝ) + α) ^ 2 - c))) :=
            Summable.tsum_le_tsum (hdom z hz1) (hsum_z.of_norm_bounded (hdom z hz1)).norm hsum_z
      _ = Real.exp (-π * (δ / 2) * z.im) * S := tsum_mul_left
  refine squeeze_zero_norm' hbound ?_
  have hlim : Tendsto (fun z : ℍ => Real.exp (-π * (δ / 2) * z.im)) atImInfty (𝓝 0) := by
    have hneg : Tendsto (fun y : ℝ => -π * (δ / 2) * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    exact (Real.tendsto_exp_atBot.comp hneg).comp Filter.tendsto_comap
  simpa using hlim.mul_const S

private lemma tendsto_siegelUnit_atImInfty (N : ℕ+) {a : Fin 2 → ZMod (N : ℕ)} (ha : a ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧
      Tendsto (fun z : ℍ => siegelUnit N a (z : ℂ) *
        Function.Periodic.qParam 1 (z : ℂ) ^ (-(ordCoeff N (a 0))))
        atImInfty (𝓝 b) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let r : ℕ := (a 0).val
  let s : ℕ := (a 1).val
  have hrlt : r < (N : ℕ) := (a 0).val_lt
  have hslt : s < (N : ℕ) := (a 1).val_lt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  let α : ℝ := (r : ℝ) / (N : ℝ) + 1 / 2
  let β : ℝ := (s : ℝ) / (N : ℝ) + 1 / 2
  let c : ℝ := ((r : ℝ) / (N : ℝ) - 1 / 2) ^ 2
  -- Step 1: `thetaChar α β z * cexp(-π i c z)` tends to a nonzero constant `b₀`
  have htheta_lim : ∃ b₀ : ℂ, b₀ ≠ 0 ∧
      Tendsto (fun z : ℍ => thetaChar α β (z : ℂ) * cexp (-π * I * (c : ℂ) * (z : ℂ)))
        atImInfty (𝓝 b₀) := by
    have hsplit : ∀ z : ℍ,
        thetaChar α β (z : ℂ) * cexp (-π * I * (c : ℂ) * (z : ℂ)) =
          cexp (π * I * (((-1 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
            2 * π * I * ((-1 : ℤ) + (α : ℂ)) * (β : ℂ)) +
          cexp (π * I * (((0 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
            2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ)) +
          ∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else
            cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
              2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)) := by
      intro z
      rw [thetaChar_eq_tsum, ← tsum_mul_right]
      let g : ℤ → ℂ := fun n =>
        cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
          2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ))
      have hterm : ∀ n : ℤ,
          cexp (π * I * ((n : ℂ) + (α : ℂ)) ^ 2 * (z : ℂ) +
            2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)) * cexp (-π * I * (c : ℂ) * (z : ℂ)) = g n := by
        intro n; rw [← Complex.exp_add]; congr 1; ring
      simp_rw [hterm]
      have hg_sum : Summable g := by
        have hjt := (summable_jacobiTheta₂_term_iff ((α : ℂ) * (z : ℂ) + (β : ℂ)) (z : ℂ)).mpr z.2
        have hmul := hjt.mul_left
          (cexp (π * I * (α : ℂ) ^ 2 * (z : ℂ) + 2 * π * I * (α : ℂ) * (β : ℂ) -
            π * I * (c : ℂ) * (z : ℂ)))
        refine hmul.congr (fun n => ?_)
        rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring
      have hfin : ∑ n ∈ ({(-1 : ℤ), (0 : ℤ)} : Finset ℤ), g n = g (-1) + g 0 := by
        rw [Finset.sum_pair (by decide)]
      have hsplit_fin := hg_sum.sum_add_tsum_compl (s := ({(-1 : ℤ), (0 : ℤ)} : Finset ℤ))
      rw [hfin] at hsplit_fin
      rw [← hsplit_fin]
      congr 1
      have hcompl : ∑' n : ↥((({(-1 : ℤ), (0 : ℤ)} : Finset ℤ) : Set ℤ)ᶜ), g n =
          ∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else g n := by
        rw [tsum_subtype]
        refine tsum_congr (fun n => ?_)
        by_cases hn : n = -1 ∨ n = 0
        · simp [Set.indicator, hn]
        · simp [Set.indicator, hn]
      exact hcompl
    have htail : Tendsto (fun z : ℍ => ∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else
        cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
          2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ))) atImInfty (𝓝 0) := by
      apply tendsto_tsum_theta_tail
      refine ⟨1 / (N : ℝ), div_pos one_pos hNpos, fun n hn1 hn0 => ?_⟩
      have hposN : 0 < 1 / (N : ℝ) := div_pos one_pos hNpos
      have hrN_nonneg : 0 ≤ (r : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg r) hNpos.le
      have hrN_le : (r : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) := by
        have hle1 : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hrlt
        rw [div_le_iff₀ hNpos]
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        have hmul : (1 - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) - 1 := by field_simp [hNne]
        linarith
      have hα_lo : (1 / 2 : ℝ) ≤ α := by dsimp only [α]; linarith
      have hα_hi : α ≤ 3 / 2 - 1 / (N : ℝ) := by dsimp only [α]; linarith
      have hc_eq : c = (α - 1) ^ 2 := by dsimp only [α, c]; ring
      have hinv_le : 1 / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        exact_mod_cast N.pos
      rcases lt_or_gt_of_ne hn0 with hlt | hgt
      · have hn_le : n ≤ -2 := by omega
        have hn_r : (n : ℝ) ≤ -2 := by exact_mod_cast hn_le
        have hstep : (-2 + α) ^ 2 ≤ ((n : ℝ) + α) ^ 2 := by nlinarith
        have hdiff : (-2 + α) ^ 2 - (α - 1) ^ 2 = 3 - 2 * α := by ring
        rw [hc_eq]
        linarith
      · have hn_ge : 1 ≤ n := by omega
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        rw [hc_eq]
        nlinarith
    -- Check exponent of `n = -1` term: `(-1 + α)^2 - c = 0` ALWAYS!
    have hneg1_exp : (((-1 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) = 0 := by
      dsimp only [α, c]; push_cast; ring
    by_cases hr0 : r = 0
    · -- Case `r = 0`, so `0 < s < N` (since `a ≠ 0`)
      have hs0 : s ≠ 0 := by
        intro hs0
        apply ha; funext i; fin_cases i
        · exact (ZMod.val_eq_zero (a 0)).mp hr0
        · exact (ZMod.val_eq_zero (a 1)).mp hs0
      have h0_exp : (((0 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) = 0 := by
        dsimp only [α, c]; rw [hr0]; push_cast; ring
      let b₀ : ℂ := cexp (2 * π * I * ((-1 : ℤ) + (α : ℂ)) * (β : ℂ)) +
        cexp (2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ))
      have hb₀_ne : b₀ ≠ 0 := by
        intro hb0
        have hrat : cexp (2 * π * I * (β : ℂ)) = -1 := by
          have hmul : cexp (2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ)) =
              cexp (2 * π * I * ((-1 : ℤ) + (α : ℂ)) * (β : ℂ)) * cexp (2 * π * I * (β : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have h1 : cexp (2 * π * I * ((-1 : ℤ) + (α : ℂ)) * (β : ℂ)) *
              (1 + cexp (2 * π * I * (β : ℂ))) = 0 := by
            dsimp only [b₀] at hb0
            rw [hmul] at hb0
            linear_combination hb0
          have h2 := (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)
          linear_combination h2
        rw [cexp_eq_neg_one_iff] at hrat
        obtain ⟨m, hm⟩ := hrat
        have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hβeq : (β : ℂ) = (m : ℂ) + 1 / 2 := by
          apply mul_left_cancel₀ hpi
          linear_combination hm
        have hβr : β = (m : ℝ) + 1 / 2 :=
          Complex.ofReal_inj.mp (by push_cast; exact hβeq)
        have hs_eq : (s : ℝ) / (N : ℝ) = (m : ℝ) := by dsimp only [β] at hβr; linarith
        have hlt : (s : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hslt)
        have hgt : 0 < (s : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)) hNpos
        rw [hs_eq] at hlt hgt
        have hm0 : (0 : ℤ) < m := by exact_mod_cast hgt
        have hm1 : m < 1 := by exact_mod_cast hlt
        omega
      refine ⟨b₀, hb₀_ne, ?_⟩
      have hfun : (fun z : ℍ => thetaChar α β (z : ℂ) * cexp (-π * I * (c : ℂ) * (z : ℂ))) =
          fun z : ℍ => b₀ + ∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else
            cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
              2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)) := by
        funext z
        rw [hsplit z, hneg1_exp, h0_exp]
        simp [b₀]
      rw [hfun]
      simpa using tendsto_const_nhds.add htail
    · -- Case `0 < r < N`: `n = 0` term has strictly positive exponent `2 r / N` and tends to 0!
      have hrpos : 0 < (r : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)) hNpos
      let b₀ : ℂ := cexp (2 * π * I * ((-1 : ℤ) + (α : ℂ)) * (β : ℂ))
      have h0_tend : Tendsto (fun z : ℍ =>
          cexp (π * I * (((0 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
            2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ))) atImInfty (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ z : ℍ, ‖cexp (π * I * (((0 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
            2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ))‖ =
            Real.exp (-2 * π * ((r : ℝ) / (N : ℝ)) * z.im) := by
          intro z
          rw [Complex.norm_exp]
          congr 1
          have hsub : (((0 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) = ((2 * ((r : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
            dsimp only [α, c]; push_cast; ring
          rw [hsub]
          have hre1 : (π * I * ((2 * ((r : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (z : ℂ)).re =
              -2 * π * ((r : ℝ) / (N : ℝ)) * z.im := by
            simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
              UpperHalfPlane.coe_im]
            ring
          have hre2 : (2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ)).re = 0 := by
            simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, Complex.I_re,
              Complex.I_im, intCast_re, intCast_im, re_ofNat, im_ofNat]
            ring
          rw [add_re, hre1, hre2, add_zero]
        simp_rw [hnorm]
        have hneg : Tendsto (fun y : ℝ => -2 * π * ((r : ℝ) / (N : ℝ)) * y) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
        exact (Real.tendsto_exp_atBot.comp hneg).comp Filter.tendsto_comap
      refine ⟨b₀, Complex.exp_ne_zero _, ?_⟩
      have hfun : (fun z : ℍ => thetaChar α β (z : ℂ) * cexp (-π * I * (c : ℂ) * (z : ℂ))) =
          fun z : ℍ => b₀ +
            cexp (π * I * (((0 : ℤ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
              2 * π * I * ((0 : ℤ) + (α : ℂ)) * (β : ℂ)) +
            ∑' n : ℤ, if n = -1 ∨ n = 0 then (0 : ℂ) else
              cexp (π * I * (((n : ℂ) + (α : ℂ)) ^ 2 - (c : ℂ)) * (z : ℂ) +
                2 * π * I * ((n : ℂ) + (α : ℂ)) * (β : ℂ)) := by
        funext z
        rw [hsplit z, hneg1_exp]
        simp [b₀]
      rw [hfun]
      simpa using (tendsto_const_nhds.add h0_tend).add htail
  -- Step 2: Combine with `Δ(z) = qParam 1 z * ∏' (1 - eta_q n z)^24`
  obtain ⟨b₀, hb₀, hlim₀⟩ := htheta_lim
  refine ⟨b₀ ^ (24 * (N : ℕ) ^ 2), pow_ne_zero _ hb₀, ?_⟩
  have hprod_lim : Tendsto (fun z : ℍ => (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24) ^ ((N : ℕ) ^ 2))
      atImInfty (𝓝 1) := by
    simpa using ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.pow ((N : ℕ) ^ 2)
  have hdiv := (hlim₀.pow (24 * (N : ℕ) ^ 2)).div hprod_lim one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr (fun z => ?_)
  have hΔ : ModularForm.eta (z : ℂ) ^ (24 * (N : ℕ) ^ 2) =
      Function.Periodic.qParam 1 (z : ℂ) ^ ((N : ℕ) ^ 2) *
        (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24) ^ ((N : ℕ) ^ 2) := by
    rw [pow_mul, ← mul_pow]
    congr 1
    simpa [ModularForm.discriminant] using ModularForm.discriminant_eq_q_prod z
  have hqpow : cexp (-π * I * (c : ℂ) * (z : ℂ)) ^ (24 * (N : ℕ) ^ 2) *
      Function.Periodic.qParam 1 (z : ℂ) ^ ((N : ℕ) ^ 2) =
      Function.Periodic.qParam 1 (z : ℂ) ^ (-(ordCoeff N (a 0))) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    dsimp only [c, ordCoeff, r]
    push_cast
    field_simp [hNc]
    ring
  change (thetaChar α β (z : ℂ) * cexp (-π * I * (c : ℂ) * (z : ℂ))) ^ (24 * (N : ℕ) ^ 2) /
      (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24) ^ ((N : ℕ) ^ 2) =
    siegelUnit N a (z : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ (-(ordCoeff N (a 0)))
  unfold siegelUnit
  rw [hΔ, mul_pow]
  have hqne : Function.Periodic.qParam 1 (z : ℂ) ^ ((N : ℕ) ^ 2) ≠ 0 :=
    pow_ne_zero _ (Function.Periodic.qParam_ne_zero (z : ℂ))
  have hpne : (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24) ^ ((N : ℕ) ^ 2) ≠ 0 := by
    have hne := ModularForm.discriminant_ne_zero z
    rw [ModularForm.discriminant_eq_q_prod] at hne
    exact pow_ne_zero _ (mul_ne_zero_iff.mp hne).2
  rw [← hqpow]
  dsimp only [α, β, r, s]
  field_simp [hqne, hpne]

end SiegelUnits

/- ### Section 4: `Γ₀(N)`-averaged modular units and cusp orders -/

section BorelAndCusps

/-- The finite upper-triangular subgroup `B₀(N) ⊆ SL(2, ZMod N)`. -/
private def B0 (N : ℕ+) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod (N : ℕ))) where
  carrier := {g | g.1 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    change (a.1 * b.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]; simp
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) (ZMod (N : ℕ))) 1 0 = 0; simp
  inv_mem' := by
    intro a ha
    change (↑a⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (N : ℕ))) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_eq_zero]
    exact ha

private lemma redSL_mem_B0 (N : ℕ+) (γ : CongruenceSubgroup.Gamma0 (N : ℕ)) :
    redSL N γ.1 ∈ B0 N := by
  have hmem := CongruenceSubgroup.Gamma0_mem.mp γ.2
  change ((γ.1.1 1 0 : ℤ) : ZMod (N : ℕ)) = 0
  exact hmem

private def B0_equiv_units_prod (N : ℕ+) :
    B0 N ≃ (ZMod (N : ℕ))ˣ × ZMod (N : ℕ) :=
  { toFun := fun g =>
      (Units.mk (g.1.1 0 0) (g.1.1 1 1)
        (by
          have hd := g.1.2
          rw [Matrix.det_fin_two, g.2, mul_zero, sub_zero] at hd
          exact hd)
        (by
          have hd := g.1.2
          rw [Matrix.det_fin_two, g.2, mul_zero, sub_zero, mul_comm] at hd
          exact hd),
        g.1.1 0 1)
    invFun := fun ub =>
      ⟨⟨!![ub.1.val, ub.2; 0, ub.1.inv], by
        rw [Matrix.det_fin_two]; simp⟩, rfl⟩
    left_inv := fun g => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g.2.symm]
    right_inv := fun ub => by
      ext <;> simp }

private instance (N : ℕ+) : Fintype (B0 N) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  exact Fintype.ofEquiv _ (B0_equiv_units_prod N).symm

/-- Primitive vectors in `(ZMod N)²`: `gcd(v₀.val, v₁.val, N) = 1`. -/
private def IsPrim (N : ℕ+) (v : Fin 2 → ZMod (N : ℕ)) : Prop :=
  Nat.gcd (Nat.gcd (v 0).val (v 1).val) (N : ℕ) = 1

private instance (N : ℕ+) : DecidablePred (IsPrim N) := fun _v => inferInstanceAs (Decidable (_ = 1))

private lemma isPrim_iff_exists_bezout (N : ℕ+) (v : Fin 2 → ZMod (N : ℕ)) :
    IsPrim N v ↔ ∃ x y : ZMod (N : ℕ), x * v 0 + y * v 1 = 1 := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  constructor
  · intro hp
    let g := Nat.gcd (v 0).val (v 1).val
    have h1 : ((Nat.gcdA (v 0).val (v 1).val : ℤ) * (v 0).val +
        (Nat.gcdB (v 0).val (v 1).val : ℤ) * (v 1).val) = (g : ℤ) := by
      simpa [g, mul_comm] using (Nat.gcd_eq_gcd_ab (v 0).val (v 1).val).symm
    have h2 : ((Nat.gcdA g (N : ℕ) : ℤ) * g + (Nat.gcdB g (N : ℕ) : ℤ) * (N : ℕ)) = 1 := by
      have := (Nat.gcd_eq_gcd_ab g (N : ℕ)).symm
      rw [hp] at this
      simpa [mul_comm] using this
    refine ⟨((Nat.gcdA g (N : ℕ) * Nat.gcdA (v 0).val (v 1).val : ℤ) : ZMod (N : ℕ)),
      ((Nat.gcdA g (N : ℕ) * Nat.gcdB (v 0).val (v 1).val : ℤ) : ZMod (N : ℕ)), ?_⟩
    have hcast : (((Nat.gcdA g (N : ℕ) : ℤ) * ((Nat.gcdA (v 0).val (v 1).val : ℤ) * (v 0).val +
        (Nat.gcdB (v 0).val (v 1).val : ℤ) * (v 1).val) +
        (Nat.gcdB g (N : ℕ) : ℤ) * (N : ℕ) : ℤ) : ZMod (N : ℕ)) = 1 := by
      rw [h1, h2]; simp
    push_cast at hcast
    simpa [ZMod.natCast_zmod_val, mul_add, mul_assoc] using hcast
  · rintro ⟨x, y, hxy⟩
    let d := Nat.gcd (Nat.gcd (v 0).val (v 1).val) (N : ℕ)
    have hd0 : d ∣ (v 0).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hd1 : d ∣ (v 1).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have hdN : d ∣ (N : ℕ) := Nat.gcd_dvd_right _ _
    have hmod : ((x.val * (v 0).val + y.val * (v 1).val : ℕ) : ZMod (N : ℕ)) = 1 := by
      simpa [ZMod.natCast_zmod_val] using hxy
    have hdvdN : ((N : ℕ) ∣ (x.val * (v 0).val + y.val * (v 1).val) - 1 ∧
        1 ≤ x.val * (v 0).val + y.val * (v 1).val) ∨
        (x.val * (v 0).val + y.val * (v 1).val) = 0 := by
      by_cases hz : x.val * (v 0).val + y.val * (v 1).val = 0
      · exact Or.inr hz
      · left
        have h1 : (1 : ℕ) ≤ x.val * (v 0).val + y.val * (v 1).val := Nat.pos_of_ne_zero hz
        have hsub : (((x.val * (v 0).val + y.val * (v 1).val - 1 : ℕ) : ZMod (N : ℕ))) = 0 := by
          rw [Nat.cast_sub h1, hmod, Nat.cast_one, sub_self]
        exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hsub, h1⟩
    have hd_sum : d ∣ x.val * (v 0).val + y.val * (v 1).val :=
      dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)
    rcases hdvdN with ⟨hdN', h1⟩ | hz
    · have hdsub : d ∣ x.val * (v 0).val + y.val * (v 1).val - 1 := hdN.trans hdN'
      have hd1' : d ∣ 1 := (Nat.dvd_sub_iff_right h1 hd_sum).mp hdsub
      exact Nat.eq_one_of_dvd_one hd1'
    · rw [hz, Nat.cast_zero] at hmod
      have hdvd1 : (N : ℕ) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (N : ℕ)).mp (by simpa using hmod.symm)
      exact Nat.eq_one_of_dvd_one (hdN.trans hdvd1)

private lemma isPrim_mulVec (N : ℕ+) (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (N : ℕ)))
    {v : Fin 2 → ZMod (N : ℕ)} (hv : IsPrim N v) :
    IsPrim N (Matrix.mulVec g.1 v) := by
  rw [isPrim_iff_exists_bezout] at hv ⊢
  obtain ⟨x, y, hxy⟩ := hv
  let u : Fin 2 → ZMod (N : ℕ) := Matrix.vecMul ![x, y] g⁻¹.1
  refine ⟨u 0, u 1, ?_⟩
  have hdot : dotProduct u (Matrix.mulVec g.1 v) = dotProduct ![x, y] v := by
    rw [Matrix.dotProduct_mulVec, show u = Matrix.vecMul ![x, y] g⁻¹.1 from rfl,
      Matrix.vecMul_vecMul, show g⁻¹.1 * g.1 = (g⁻¹ * g).1 from rfl, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
  have hxy' : dotProduct ![x, y] v = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hxy
  simpa [dotProduct, Fin.sum_univ_two] using hdot.trans hxy'

private lemma isPrim_col1_redSL (N : ℕ+) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    IsPrim N (fun i => (redSL N γ).1 i 0) := by
  rw [isPrim_iff_exists_bezout]
  refine ⟨(redSL N γ).1 1 1, -(redSL N γ).1 0 1, ?_⟩
  have hd := (redSL N γ).2
  rw [Matrix.det_fin_two] at hd
  linear_combination hd

private lemma cusp_ext {N : ℕ+} {p q : Cusp N} (hd : p.1 = q.1)
    (hr : p.2.val.val = q.2.val.val) : p = q := by
  rcases p with ⟨d₁, u₁⟩
  rcases q with ⟨d₂, u₂⟩
  dsimp only at hd hr
  subst hd
  congr 1
  apply Units.ext
  have : NeZero (cuspModulus N d₁) :=
    ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos d₁.2 N.pos))⟩
  rw [← ZMod.natCast_zmod_val u₁.val, ← ZMod.natCast_zmod_val u₂.val, hr]

private lemma cusp_val_eq_of_eq {N : ℕ+} {p q : Cusp N} (h : p = q) :
    p.2.val.val = q.2.val.val := by
  subst h; rfl

/-- Map a primitive vector `v ∈ (ZMod N)²` to its `X_0(N)` cusp. -/
private def cuspOfVec (N : ℕ+) (v : Fin 2 → ZMod (N : ℕ)) (hv : IsPrim N v) : Cusp N :=
  let d : CuspDenominator N := ⟨Nat.gcd (v 1).val (N : ℕ), Nat.gcd_dvd_right _ _⟩
  let h : ℕ := cuspModulus N d
  let r : ZMod h := ((v 0).val : ZMod h) * (((v 1).val / d.val : ℕ) : ZMod h)
  have hr : IsUnit r := by
    have hcast : r = (((v 0).val * ((v 1).val / d.val) : ℕ) : ZMod h) := by push_cast; rfl
    rw [hcast, ZMod.isUnit_iff_coprime]
    have hcop1 : Nat.Coprime (v 0).val h := by
      have hh : h ∣ d.val := Nat.gcd_dvd_left _ _
      have hcopd : Nat.Coprime (v 0).val d.val := by
        unfold Nat.Coprime
        have : Nat.gcd (v 0).val (Nat.gcd (v 1).val (N : ℕ)) = 1 := by
          rw [← Nat.gcd_assoc]; exact hv
        exact this
      exact hcopd.coprime_dvd_right hh
    have hcop2 : Nat.Coprime ((v 1).val / d.val) h := by
      have hh : h ∣ (N : ℕ) / d.val := Nat.gcd_dvd_right _ _
      have hdpos : 0 < d.val := Nat.gcd_pos_of_pos_right _ N.pos
      have hcopN : Nat.Coprime ((v 1).val / d.val) ((N : ℕ) / d.val) :=
        Nat.coprime_div_gcd_div_gcd hdpos
      exact hcopN.coprime_dvd_right hh
    exact hcop1.mul_left hcop2
  ⟨d, hr.unit⟩

private lemma cuspOfVec_col1_of_represents (N : ℕ+) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (p : Cusp N) (hrep : RepresentsCusp N γ p) :
    cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ) = p := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  obtain ⟨hd, hr⟩ := hrep
  let a : ℤ := γ.1 0 0
  let c : ℤ := γ.1 1 0
  let x : ℕ := ((a : ZMod (N : ℕ))).val
  let y : ℕ := ((c : ZMod (N : ℕ))).val
  have hsubN : ((N : ℕ) : ℤ) ∣ (y : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    simp [y]
  have hgcd : Nat.gcd y (N : ℕ) = p.1.val := by
    have hd1 : Nat.gcd y (N : ℕ) = Nat.gcd c.natAbs (N : ℕ) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hd_y : ((Nat.gcd y (N : ℕ) : ℕ) : ℤ) ∣ (y : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
        have hd_N : ((Nat.gcd y (N : ℕ) : ℕ) : ℤ) ∣ ((N : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have hd_c : ((Nat.gcd y (N : ℕ) : ℕ) : ℤ) ∣ c := by
          have := dvd_sub hd_y (hd_N.trans hsubN)
          simpa using this
        exact Int.natCast_dvd.mp hd_c
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hd_c : ((Nat.gcd c.natAbs (N : ℕ) : ℕ) : ℤ) ∣ c :=
          Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd_N : ((Nat.gcd c.natAbs (N : ℕ) : ℕ) : ℤ) ∣ ((N : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
        have hd_y : ((Nat.gcd c.natAbs (N : ℕ) : ℕ) : ℤ) ∣ (y : ℤ) := by
          have := dvd_add (hd_N.trans hsubN) hd_c
          simpa using this
        exact Int.natCast_dvd_natCast.mp hd_y
    rw [hd1]
    exact hd
  have hcol0 : ((redSL N γ).1 0 0).val = x := by simp [redSL_apply, x, a]
  have hcol1 : ((redSL N γ).1 1 0).val = y := by simp [redSL_apply, y, c]
  have hd_eq : (cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ)).1 = p.1 := by
    apply Subtype.ext
    change Nat.gcd ((redSL N γ).1 1 0).val (N : ℕ) = p.1.val
    rw [hcol1, hgcd]
  -- Show the unit residues agree mod `h = cuspModulus N p.1`
  have hunit : ((x : ZMod (cuspModulus N p.1)) * ((y / p.1.val : ℕ) : ZMod (cuspModulus N p.1))) = p.2.val := by
    let d : ℕ := p.1.val
    let h : ℕ := cuspModulus N p.1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos p.1.property N.pos
    have hd_dvd_N : d ∣ (N : ℕ) := p.1.property
    have hh_dvd_d : h ∣ d := Nat.gcd_dvd_left _ _
    have hh_dvd_Nd : h ∣ (N : ℕ) / d := Nat.gcd_dvd_right _ _
    have hh_dvd_N : h ∣ (N : ℕ) := hh_dvd_d.trans hd_dvd_N
    have hx_mod : (x : ZMod h) = (a : ZMod h) := by
      have hN : ((x : ℤ) : ZMod (N : ℕ)) = (a : ZMod (N : ℕ)) := by simp [x]
      have := congrArg (ZMod.castHom hh_dvd_N (ZMod h)) hN
      simpa using this
    have hy_mod : ((y / d : ℕ) : ZMod h) = ((c / (d : ℤ) : ℤ) : ZMod h) := by
      have hdy : d ∣ y := by change p.1.val ∣ y; rw [← hgcd]; exact Nat.gcd_dvd_left y (N : ℕ)
      have hdc : (d : ℤ) ∣ c := by
        have : d ∣ c.natAbs := by change p.1.val ∣ c.natAbs; rw [← hd]; exact Nat.gcd_dvd_left c.natAbs (N : ℕ)
        exact Int.natCast_dvd.mpr this
      obtain ⟨k, hk⟩ := hsubN
      have hNfact : ((N : ℕ) : ℤ) = (d : ℤ) * (((N : ℕ) / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd_N).symm
      have hy_eq : (y : ℤ) = (d : ℤ) * ((y / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdy).symm
      have hc_eq : c = (d : ℤ) * (c / (d : ℤ)) := (Int.mul_ediv_cancel' hdc).symm
      have hdiv_eq : ((y / d : ℕ) : ℤ) - c / (d : ℤ) = (((N : ℕ) / d : ℕ) : ℤ) * k := by
        have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
        apply mul_left_cancel₀ hd0
        linear_combination -hy_eq + hc_eq + hk + hNfact * k
      have hh_dvd : (h : ℤ) ∣ ((y / d : ℕ) : ℤ) - c / (d : ℤ) := by
        rw [hdiv_eq]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hh_dvd_Nd) k
      have h0 : (((((y / d : ℕ) : ℤ) - c / (d : ℤ)) : ℤ) : ZMod h) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh_dvd
      rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at h0
      exact h0
    rw [hx_mod, hy_mod]
    simpa [a, c, d, h, Int.cast_mul] using hr
  refine cusp_ext hd_eq ?_
  have h1 : (cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ)).2.val.val =
      (x * (y / p.1.val)) % cuspModulus N p.1 := by
    have hval : (cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ)).2.val =
        ((((redSL N γ).1 0 0).val * (((redSL N γ).1 1 0).val / (cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ)).1.val) : ℕ) :
          ZMod (cuspModulus N (cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ)).1)) :=
      (Nat.cast_mul _ _).symm
    have : NeZero (cuspModulus N (cuspOfVec N (fun i => (redSL N γ).1 i 0) (isPrim_col1_redSL N γ)).1) :=
      ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (cuspOfVec N _ _).1.2 N.pos))⟩
    rw [hval, ZMod.val_natCast, hd_eq, hcol0, hcol1]
  have h2 : p.2.val.val = (x * (y / p.1.val)) % cuspModulus N p.1 := by
    have : NeZero (cuspModulus N p.1) :=
      ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos p.1.2 N.pos))⟩
    rw [← hunit, ← Nat.cast_mul, ZMod.val_natCast]
  rw [h1, h2]

private lemma cuspOfVec_B0_inv (N : ℕ+) (g : B0 N) (v : Fin 2 → ZMod (N : ℕ)) (hv : IsPrim N v) :
    cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv) = cuspOfVec N v hv := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let u : (ZMod (N : ℕ))ˣ := (B0_equiv_units_prod N g).1
  let b : ZMod (N : ℕ) := (B0_equiv_units_prod N g).2
  have hg00 : g.1.1 0 0 = u.val := rfl
  have hg01 : g.1.1 0 1 = b := rfl
  have hg10 : g.1.1 1 0 = 0 := g.2
  have hg11 : g.1.1 1 1 = u.inv := rfl
  have hw0 : Matrix.mulVec g.1.1 v 0 = u.val * v 0 + b * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg00, hg01]
  have hw1 : Matrix.mulVec g.1.1 v 1 = u.inv * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11]
  have hgcd : Nat.gcd (Matrix.mulVec g.1.1 v 1).val (N : ℕ) = Nat.gcd (v 1).val (N : ℕ) := by
    have hcop : Nat.Coprime u.inv.val (N : ℕ) := by
      have hu_inv : IsUnit ((u.inv.val : ℕ) : ZMod (N : ℕ)) := by
        rw [ZMod.natCast_zmod_val]; exact ⟨u⁻¹, rfl⟩
      exact (ZMod.isUnit_iff_coprime _ _).mp hu_inv
    have hmod : (Matrix.mulVec g.1.1 v 1).val ≡ u.inv.val * (v 1).val [MOD (N : ℕ)] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hw1]
    rw [hmod.gcd_eq]
    exact hcop.gcd_mul_left_cancel (v 1).val
  let d : ℕ := Nat.gcd (v 1).val (N : ℕ)
  let h : ℕ := Nat.gcd d ((N : ℕ) / d)
  have hd_eq : (cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv)).1 =
      (cuspOfVec N v hv).1 := Subtype.ext hgcd
  have hunit_eq : ((Matrix.mulVec g.1.1 v 0).val : ZMod h) *
      (((Matrix.mulVec g.1.1 v 1).val / d : ℕ) : ZMod h) =
      ((v 0).val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h) := by
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ N.pos
    have hd_dvd_N : d ∣ (N : ℕ) := Nat.gcd_dvd_right _ _
    have hh_dvd_d : h ∣ d := Nat.gcd_dvd_left _ _
    have hh_dvd_Nd : h ∣ (N : ℕ) / d := Nat.gcd_dvd_right _ _
    have hh_dvd_N : h ∣ (N : ℕ) := hh_dvd_d.trans hd_dvd_N
    have hv1_dvd : d ∣ (v 1).val := Nat.gcd_dvd_left _ _
    have hw1_dvd : d ∣ (Matrix.mulVec g.1.1 v 1).val := by
      change Nat.gcd (v 1).val (N : ℕ) ∣ _; rw [← hgcd]; exact Nat.gcd_dvd_left _ _
    -- Mod `h`: `(w 0) ≡ u * v 0` since `h ∣ d ∣ v 1`
    have hw0_h : ((Matrix.mulVec g.1.1 v 0).val : ZMod h) =
        (u.val.val : ZMod h) * ((v 0).val : ZMod h) := by
      have hv1_0 : ((v 1).val : ZMod h) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hh_dvd_d.trans hv1_dvd)
      have h0 : ((Matrix.mulVec g.1.1 v 0).val : ZMod h) =
          (u.val.val : ZMod h) * ((v 0).val : ZMod h) + (b.val : ZMod h) * ((v 1).val : ZMod h) := by
        have hcast := congrArg (ZMod.castHom hh_dvd_N (ZMod h))
          (by simpa [ZMod.natCast_zmod_val] using hw0 :
            (((Matrix.mulVec g.1.1 v 0).val : ℕ) : ZMod (N : ℕ)) =
              ((u.val.val : ℕ) : ZMod (N : ℕ)) * ((v 0).val : ZMod (N : ℕ)) +
              ((b.val : ℕ) : ZMod (N : ℕ)) * ((v 1).val : ZMod (N : ℕ)))
        simpa only [map_add, map_mul, map_natCast] using hcast
      rw [h0, hv1_0, mul_zero, add_zero]
    -- Mod `h`: `w 1 / d ≡ u⁻¹ * (v 1 / d)` since `h ∣ N / d`
    have hw1_h : (((Matrix.mulVec g.1.1 v 1).val / d : ℕ) : ZMod h) =
        (u.inv.val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h) := by
      have hN : (((Matrix.mulVec g.1.1 v 1).val : ℕ) : ZMod (N : ℕ)) =
          ((u.inv.val * (v 1).val : ℕ) : ZMod (N : ℕ)) := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hw1
      have hsub : ((N : ℕ) : ℤ) ∣ ((Matrix.mulVec g.1.1 v 1).val : ℤ) -
          (u.inv.val : ℤ) * ((v 1).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul]
        simpa [sub_eq_zero, Nat.cast_mul] using hN
      obtain ⟨k, hk⟩ := hsub
      have hNfact : ((N : ℕ) : ℤ) = (d : ℤ) * (((N : ℕ) / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd_dvd_N).symm
      have hw_eq : ((Matrix.mulVec g.1.1 v 1).val : ℤ) =
          (d : ℤ) * (((Matrix.mulVec g.1.1 v 1).val / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hw1_dvd).symm
      have hv_eq : ((v 1).val : ℤ) = (d : ℤ) * (((v 1).val / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hv1_dvd).symm
      have hdiv_eq : (((Matrix.mulVec g.1.1 v 1).val / d : ℕ) : ℤ) -
          (u.inv.val : ℤ) * (((v 1).val / d : ℕ) : ℤ) = (((N : ℕ) / d : ℕ) : ℤ) * k := by
        have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
        apply mul_left_cancel₀ hd0
        linear_combination -hw_eq + (u.inv.val : ℤ) * hv_eq + hk + hNfact * k
      have h0 : ((((((Matrix.mulVec g.1.1 v 1).val / d : ℕ) : ℤ) -
          (u.inv.val : ℤ) * (((v 1).val / d : ℕ) : ℤ)) : ℤ) : ZMod h) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          (hdiv_eq ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hh_dvd_Nd) k)
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at h0
      exact h0
    have hu_inv : (u.val.val : ZMod h) * (u.inv.val : ZMod h) = 1 := by
      have h1 : ((u.val.val : ℕ) : ZMod (N : ℕ)) * ((u.inv.val : ℕ) : ZMod (N : ℕ)) = 1 := by
        simp
      have h2 := congrArg (ZMod.castHom hh_dvd_N (ZMod h)) h1
      simpa only [map_mul, map_natCast, map_one] using h2
    rw [hw0_h, hw1_h]
    calc
      (u.val.val : ZMod h) * ((v 0).val : ZMod h) *
          ((u.inv.val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h))
          = ((u.val.val : ZMod h) * (u.inv.val : ZMod h)) *
              (((v 0).val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h)) := by ring
      _ = ((v 0).val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h) := by rw [hu_inv, one_mul]
  refine cusp_ext hd_eq ?_
  have : NeZero h := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ N.pos))⟩
  have h1 : (cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv)).2.val.val =
      ((Matrix.mulVec g.1.1 v 0).val * ((Matrix.mulVec g.1.1 v 1).val / d)) % h := by
    have hval : (cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv)).2.val =
        ((((Matrix.mulVec g.1.1 v 0).val * ((Matrix.mulVec g.1.1 v 1).val / (cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv)).1.val)) : ℕ) :
          ZMod (cuspModulus N (cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv)).1)) :=
      (Nat.cast_mul _ _).symm
    have : NeZero (cuspModulus N (cuspOfVec N (Matrix.mulVec g.1.1 v) (isPrim_mulVec N g.1 hv)).1) :=
      ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (cuspOfVec N _ _).1.2 N.pos))⟩
    rw [hval, ZMod.val_natCast, hd_eq]
    rfl
  have h2 : (cuspOfVec N v hv).2.val.val = ((v 0).val * ((v 1).val / d)) % h := by
    have hval : (cuspOfVec N v hv).2.val = (((v 0).val * ((v 1).val / d) : ℕ) : ZMod h) :=
      (Nat.cast_mul _ _).symm
    change ((cuspOfVec N v hv).2.val : ZMod h).val = ((v 0).val * ((v 1).val / d)) % h
    rw [hval]
    exact ZMod.val_natCast h _
  rw [h1, h2]
  have hzv := congrArg ZMod.val hunit_eq
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast] at hzv
  exact hzv

/-- Exact fiber size of `g ↦ g * v` on `B0 N`: for any `v, w ∈ P_N` with the same cusp,
the number of `g ∈ B0 N` with `g * v = w` is `Nat.gcd N d^2`. -/
private lemma card_B0_send_eq (N : ℕ+) {v w : Fin 2 → ZMod (N : ℕ)}
    (hv : IsPrim N v) (hw : IsPrim N w)
    (hcusp : cuspOfVec N v hv = cuspOfVec N w hw) :
    (Finset.univ.filter fun g : B0 N => Matrix.mulVec g.1.1 v = w).card =
      Nat.gcd (N : ℕ) ((cuspOfVec N v hv).1.val ^ 2) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let d : ℕ := Nat.gcd (v 1).val (N : ℕ)
  let h : ℕ := Nat.gcd d ((N : ℕ) / d)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ N.pos
  have hd_dvd_N : d ∣ (N : ℕ) := Nat.gcd_dvd_right _ _
  have hdw : Nat.gcd (w 1).val (N : ℕ) = d := by
    have := congrArg (fun p : Cusp N => p.1.val) hcusp
    exact this.symm
  have hr_eq : ((v 0).val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h) =
      ((w 0).val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h) := by
    have hvals : (cuspOfVec N v hv).2.val.val = (cuspOfVec N w hw).2.val.val :=
      cusp_val_eq_of_eq hcusp
    have hmod_w : cuspModulus N (cuspOfVec N w hw).1 = h := by
      change Nat.gcd (Nat.gcd (w 1).val (N : ℕ)) ((N : ℕ) / Nat.gcd (w 1).val (N : ℕ)) = h
      rw [hdw]
    have : NeZero h := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hdpos)⟩
    have : NeZero (cuspModulus N (cuspOfVec N v hv).1) := ‹NeZero h›
    have : NeZero (cuspModulus N (cuspOfVec N w hw).1) := by
      rw [hmod_w]; exact ‹NeZero h›
    have hl : ((cuspOfVec N v hv).2.val.val : ZMod h) =
        ((v 0).val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h) :=
      ZMod.natCast_zmod_val ((cuspOfVec N v hv).2.val)
    have hr' : ((cuspOfVec N w hw).2.val.val : ZMod h) =
        ((w 0).val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h) := by
      have hvalw : (cuspOfVec N w hw).2.val =
          ((w 0).val : ZMod (cuspModulus N (cuspOfVec N w hw).1)) *
            (((w 1).val / (cuspOfVec N w hw).1.val : ℕ) : ZMod (cuspModulus N (cuspOfVec N w hw).1)) := rfl
      have h2 : (((w 0).val * ((w 1).val / d) : ℕ) % h) = (cuspOfVec N w hw).2.val.val := by
        have h3 : (cuspOfVec N w hw).1.val = d := hdw
        have h4 : cuspModulus N (cuspOfVec N w hw).1 = h := hmod_w
        rw [hvalw]
        have : (((w 0).val : ZMod (cuspModulus N (cuspOfVec N w hw).1)) *
            (((w 1).val / (cuspOfVec N w hw).1.val : ℕ) : ZMod (cuspModulus N (cuspOfVec N w hw).1))).val =
            ((w 0).val * ((w 1).val / (cuspOfVec N w hw).1.val)) % cuspModulus N (cuspOfVec N w hw).1 := by
          rw [← Nat.cast_mul, ZMod.val_natCast]
        rw [this, h3, h4]
      rw [← h2, ZMod.natCast_mod, Nat.cast_mul]
    rw [← hl, hvals, hr']
  -- Re-index `g ∈ B0 N` by `(u, b) ∈ (ZMod N)ˣ × ZMod N`
  have hcard_eq : (Finset.univ.filter fun g : B0 N => Matrix.mulVec g.1.1 v = w).card =
      (Finset.univ.filter fun ub : (ZMod (N : ℕ))ˣ × ZMod (N : ℕ) =>
        ub.1.val * v 0 + ub.2 * v 1 = w 0 ∧ ub.1.inv * v 1 = w 1).card := by
    refine Finset.card_bij (fun g _ => B0_equiv_units_prod N g) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have h0 := congrFun hg.2 0
        simpa [B0_equiv_units_prod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      · have h1 := congrFun hg.2 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
        have hg10 : g.1.1 1 0 = 0 := g.2
        rw [hg10, zero_mul, zero_add] at h1
        exact h1
    · intro g₁ _ g₂ _ h
      exact (B0_equiv_units_prod N).injective h
    · intro ub hub
      rw [Finset.mem_filter] at hub
      refine ⟨(B0_equiv_units_prod N).symm ub, ?_, (B0_equiv_units_prod N).apply_symm_apply ub⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext i; fin_cases i
      · simpa [B0_equiv_units_prod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hub.2.1
      · simpa [B0_equiv_units_prod, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hub.2.2
  rw [hcard_eq]
  -- Count pairs `(u, b)` where `u⁻¹ * v 1 = w 1` AND `u * v 0 + b * v 1 = w 0`.
  -- Step A: For any fixed `u`, `∃ b, b * v 1 = w 0 - u * v 0` iff `d ∣ (w 0 - u * v 0)`,
  -- and when it exists there are EXACTLY `d` choices of `b : ZMod N`!
  have hfib_b : ∀ u : (ZMod (N : ℕ))ˣ,
      (Finset.univ.filter fun b : ZMod (N : ℕ) => u.val * v 0 + b * v 1 = w 0).card =
        if (u.val.val : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d) then d else 0 := by
    intro u
    have hv1_dvd : d ∣ (v 1).val := Nat.gcd_dvd_left _ _
    have : NeZero d := ⟨hdpos.ne'⟩
    split_ifs with hcond
    · -- Show at least one `b₀` exists, and solutions are `b₀ + k * (N / d)` (`k < d`)
      have hsub_dvd : (d : ℤ) ∣ (w 0).val - (u.val.val : ℤ) * (v 0).val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul]
        simpa [sub_eq_zero] using hcond.symm
      obtain ⟨q, hq⟩ := hsub_dvd
      have hbez : (Nat.gcdA (v 1).val (N : ℕ) : ℤ) * (v 1).val +
          (Nat.gcdB (v 1).val (N : ℕ) : ℤ) * (N : ℕ) = d := by
        simpa [d, mul_comm] using (Nat.gcd_eq_gcd_ab (v 1).val (N : ℕ)).symm
      let b₀ : ZMod (N : ℕ) := ((q * Nat.gcdA (v 1).val (N : ℕ) : ℤ) : ZMod (N : ℕ))
      have hb₀ : u.val * v 0 + b₀ * v 1 = w 0 := by
        have h1 : (b₀ : ZMod (N : ℕ)) * v 1 = (((q * (d : ℤ)) : ℤ) : ZMod (N : ℕ)) := by
          have : (q * (Nat.gcdA (v 1).val (N : ℕ) * (v 1).val +
              Nat.gcdB (v 1).val (N : ℕ) * (N : ℕ)) : ℤ) = q * d := by rw [hbez]
          have hcast := congrArg (Int.cast : ℤ → ZMod (N : ℕ)) this
          push_cast at hcast
          simpa [b₀, ZMod.natCast_zmod_val, mul_add, mul_assoc] using hcast
        rw [h1]
        have h2 : (((q * (d : ℤ)) : ℤ) : ZMod (N : ℕ)) = w 0 - u.val * v 0 := by
          have : q * (d : ℤ) = (w 0).val - (u.val.val : ℤ) * (v 0).val := by linarith
          rw [this]; push_cast; simp
        rw [h2]; ring
      -- Biject `{b | u * v 0 + b * v 1 = w 0}` with `Fin d` via `k ↦ b₀ + k * (N / d)`
      have hNd_pos : 0 < (N : ℕ) / d := Nat.div_pos (Nat.le_of_dvd N.pos hd_dvd_N) hdpos
      refine (Finset.card_bij (fun (b : ZMod (N : ℕ)) _ =>
          (⟨(b - b₀).val / ((N : ℕ) / d), Nat.div_lt_of_lt_mul (by
            rw [Nat.div_mul_cancel hd_dvd_N]
            exact (b - b₀).val_lt)⟩ : Fin d)) ?_ ?_ ?_).trans (Fintype.card_fin d)
      · intro b _; exact Finset.mem_univ _
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_filter] at hb₁ hb₂
        have hdiff (b : ZMod (N : ℕ)) (hb : u.val * v 0 + b * v 1 = w 0) :
            ((N : ℕ) / d) ∣ (b - b₀).val := by
          have h0 : (b - b₀) * v 1 = 0 := by linear_combination hb - hb₀
          have hN : (N : ℕ) ∣ (b - b₀).val * (v 1).val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val]
            exact h0
          have hNd : ((N : ℕ) / d) ∣ (b - b₀).val * ((v 1).val / d) := by
            obtain ⟨t, ht⟩ := hN
            refine ⟨t, ?_⟩
            have hmul : d * ((b - b₀).val * ((v 1).val / d)) = d * (((N : ℕ) / d) * t) := by
              calc
                d * ((b - b₀).val * ((v 1).val / d)) = (b - b₀).val * (d * ((v 1).val / d)) := by ring
                _ = (b - b₀).val * (v 1).val := by rw [Nat.mul_div_cancel' hv1_dvd]
                _ = (N : ℕ) * t := ht
                _ = (d * ((N : ℕ) / d)) * t := by rw [Nat.mul_div_cancel' hd_dvd_N]
                _ = d * (((N : ℕ) / d) * t) := by ring
            exact Nat.eq_of_mul_eq_mul_left hdpos hmul
          exact (Nat.coprime_div_gcd_div_gcd hdpos).symm.dvd_of_dvd_mul_right hNd
        have hdiv1 := hdiff b₁ hb₁.2
        have hdiv2 := hdiff b₂ hb₂.2
        have hqeq : (b₁ - b₀).val / ((N : ℕ) / d) = (b₂ - b₀).val / ((N : ℕ) / d) :=
          congrArg Fin.val heq
        have hveq : (b₁ - b₀).val = (b₂ - b₀).val := by
          rw [← Nat.mul_div_cancel' hdiv1, ← Nat.mul_div_cancel' hdiv2, hqeq]
        have hsub : b₁ - b₀ = b₂ - b₀ := by
          rw [← ZMod.natCast_zmod_val (b₁ - b₀), ← ZMod.natCast_zmod_val (b₂ - b₀), hveq]
        exact sub_left_inj.mp hsub
      · intro k _
        let b : ZMod (N : ℕ) := b₀ + ((k.val * ((N : ℕ) / d) : ℕ) : ZMod (N : ℕ))
        refine ⟨b, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hk0 : ((k.val * ((N : ℕ) / d) : ℕ) : ZMod (N : ℕ)) * v 1 = 0 := by
            rw [← ZMod.natCast_zmod_val (v 1), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            obtain ⟨t, ht⟩ := hv1_dvd
            refine ⟨k.val * t, ?_⟩
            calc
              k.val * ((N : ℕ) / d) * (v 1).val = k.val * ((N : ℕ) / d) * (d * t) := by rw [ht]
              _ = (d * ((N : ℕ) / d)) * (k.val * t) := by ring
              _ = (N : ℕ) * (k.val * t) := by rw [Nat.mul_div_cancel' hd_dvd_N]
          linear_combination hb₀ + hk0
        · apply Fin.ext
          change (b - b₀).val / ((N : ℕ) / d) = k.val
          have hsub : b - b₀ = ((k.val * ((N : ℕ) / d) : ℕ) : ZMod (N : ℕ)) := by
            simp [b]
          have hlt : k.val * ((N : ℕ) / d) < (N : ℕ) := by
            have hklt : k.val < d := k.isLt
            calc
              k.val * ((N : ℕ) / d) < d * ((N : ℕ) / d) := Nat.mul_lt_mul_of_pos_right hklt hNd_pos
              _ = (N : ℕ) := Nat.mul_div_cancel' hd_dvd_N
          rw [hsub, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hNd_pos]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hbeq
      apply hcond
      have hcast := congrArg (ZMod.castHom hd_dvd_N (ZMod d))
        (by simpa [ZMod.natCast_zmod_val] using hbeq :
          ((u.val.val : ℕ) : ZMod (N : ℕ)) * ((v 0).val : ZMod (N : ℕ)) +
            ((b.val : ℕ) : ZMod (N : ℕ)) * ((v 1).val : ZMod (N : ℕ)) = ((w 0).val : ZMod (N : ℕ)))
      have hv1_0 : ((v 1).val : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hv1_dvd
      simpa only [map_add, map_mul, map_natCast, hv1_0, mul_zero, add_zero] using hcast
  -- Step B: Count units `u ∈ (ZMod N)ˣ` satisfying BOTH:
  --   (i) `u⁻¹ * v 1 = w 1` (i.e. `u ≡ u₁ (mod N/d)`) AND
  --   (ii) `u * v 0 ≡ w 0 (mod d)` (i.e. `u ≡ u₂ (mod d)`).
  -- Since `u₁ ≡ u₂ (mod h)` by `hr_eq`, CRT gives a unique residue mod `lcm(d, N/d) = N / h`,
  -- which is coprime to `N`, yielding EXACTLY `h` units `u ∈ (ZMod N)ˣ`!
  have hcard_prod : (Finset.univ.filter fun ub : (ZMod (N : ℕ))ˣ × ZMod (N : ℕ) =>
        ub.1.val * v 0 + ub.2 * v 1 = w 0 ∧ ub.1.inv * v 1 = w 1).card =
      ∑ u ∈ (Finset.univ.filter fun u : (ZMod (N : ℕ))ˣ =>
        u.inv * v 1 = w 1 ∧ (u.val.val : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d)), d := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrewrite : ∀ u : (ZMod (N : ℕ))ˣ,
        (∑ b : ZMod (N : ℕ), if u.val * v 0 + b * v 1 = w 0 ∧ u.inv * v 1 = w 1 then 1 else 0) =
        if u.inv * v 1 = w 1 ∧ (u.val.val : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d) then d else 0 := by
      intro u
      by_cases h1 : u.inv * v 1 = w 1
      · simp only [h1, and_true, true_and]
        rw [← Finset.card_filter, hfib_b u]
      · simp only [h1, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hrewrite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hcard_prod, Finset.sum_const, smul_eq_mul]
  -- Prove the `u`-filter has cardinality `h`
  have hu_card : (Finset.univ.filter fun u : (ZMod (N : ℕ))ˣ =>
      u.inv * v 1 = w 1 ∧ (u.val.val : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d)).card = h := by
    let M : ℕ := (N : ℕ) / d
    let L : ℕ := (N : ℕ) / h
    have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left _ hdpos
    have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd N.pos hd_dvd_N) hdpos
    have hh_dvd_d : h ∣ d := Nat.gcd_dvd_left _ _
    have hh_dvd_M : h ∣ M := Nat.gcd_dvd_right _ _
    have hh_dvd_N : h ∣ (N : ℕ) := hh_dvd_d.trans hd_dvd_N
    have hL_eq : L = Nat.lcm d M := by
      have h1 : d * M = (N : ℕ) := Nat.mul_div_cancel' hd_dvd_N
      have h2 : Nat.gcd d M * Nat.lcm d M = d * M := Nat.gcd_mul_lcm d M
      rw [h1] at h2
      exact (Nat.div_eq_of_eq_mul_right hh_pos h2.symm)
    have hL_pos : 0 < L := Nat.div_pos (Nat.le_of_dvd N.pos hh_dvd_N) hh_pos
    have : NeZero d := ⟨hdpos.ne'⟩
    have : NeZero M := ⟨hM_pos.ne'⟩
    have : NeZero h := ⟨hh_pos.ne'⟩
    have : NeZero L := ⟨hL_pos.ne'⟩
    -- Existence of one solution `u₀ : ℕ` mod `L` via CRT on `d` and `M`
    have hcop_v0d : Nat.Coprime (v 0).val d := by
      unfold Nat.Coprime
      rw [← Nat.gcd_assoc]; exact hv
    have hcop_w0d : Nat.Coprime (w 0).val d := by
      unfold Nat.Coprime
      rw [← hdw, ← Nat.gcd_assoc]; exact hw
    have hcop_v1M : Nat.Coprime ((v 1).val / d) M := Nat.coprime_div_gcd_div_gcd hdpos
    have hcop_w1M : Nat.Coprime ((w 1).val / d) M := by
      have : Nat.Coprime ((w 1).val / Nat.gcd (w 1).val (N : ℕ)) ((N : ℕ) / Nat.gcd (w 1).val (N : ℕ)) :=
        Nat.coprime_div_gcd_div_gcd (hdw.symm ▸ hdpos)
      rwa [hdw] at this
    -- Target residue `a₁ : ZMod d` with `a₁ * v 0 = w 0 (mod d)`
    let u_v0 : (ZMod d)ˣ := ((ZMod.isUnit_iff_coprime (v 0).val d).mpr hcop_v0d).unit
    let u_w0 : (ZMod d)ˣ := ((ZMod.isUnit_iff_coprime (w 0).val d).mpr hcop_w0d).unit
    let a₁ : ZMod d := (u_w0 * u_v0⁻¹).val
    -- Target residue `a₂ : ZMod M` with `a₂ * (w 1 / d) = (v 1 / d) (mod M)` (so `a₂⁻¹ * (v 1 / d) = w 1 / d`)
    let u_v1 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime ((v 1).val / d) M).mpr hcop_v1M).unit
    let u_w1 : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime ((w 1).val / d) M).mpr hcop_w1M).unit
    let a₂ : ZMod M := (u_v1 * u_w1⁻¹).val
    -- Compatibility: `a₁ ≡ a₂ (mod h)`
    have hcompat : (a₁.val : ZMod h) = (a₂.val : ZMod h) := by
      have hu_v0 : IsUnit ((v 0).val : ZMod h) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (hcop_v0d.coprime_dvd_right hh_dvd_d)
      have hu_w1 : IsUnit (((w 1).val / d : ℕ) : ZMod h) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (hcop_w1M.coprime_dvd_right hh_dvd_M)
      have h1 : (a₁.val : ZMod h) * ((v 0).val : ZMod h) = ((w 0).val : ZMod h) := by
        have hd_eq' : ((a₁.val : ℕ) : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d) := by
          rw [ZMod.natCast_zmod_val]
          have : a₁ = u_w0.val * u_v0.inv := rfl
          rw [this]
          have hv0u : ((v 0).val : ZMod d) = u_v0.val := rfl
          have hw0u : ((w 0).val : ZMod d) = u_w0.val := rfl
          rw [hv0u, hw0u, mul_assoc, u_v0.inv_val, mul_one]
        have := congrArg (ZMod.castHom hh_dvd_d (ZMod h)) hd_eq'
        simpa only [map_mul, map_natCast] using this
      have h2 : (a₂.val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h) = (((v 1).val / d : ℕ) : ZMod h) := by
        have hM_eq' : ((a₂.val : ℕ) : ZMod M) * (((w 1).val / d : ℕ) : ZMod M) = (((v 1).val / d : ℕ) : ZMod M) := by
          rw [ZMod.natCast_zmod_val]
          have : a₂ = u_v1.val * u_w1.inv := rfl
          rw [this]
          have hv1u : (((v 1).val / d : ℕ) : ZMod M) = u_v1.val := rfl
          have hw1u : (((w 1).val / d : ℕ) : ZMod M) = u_w1.val := rfl
          rw [hv1u, hw1u, mul_assoc, u_w1.inv_val, mul_one]
        have := congrArg (ZMod.castHom hh_dvd_M (ZMod h)) hM_eq'
        simpa only [map_mul, map_natCast] using this
      apply hu_v0.mul_right_cancel
      apply hu_w1.mul_right_cancel
      calc
        (a₁.val : ZMod h) * ((v 0).val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h)
            = ((w 0).val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h) := by rw [h1]
        _ = ((v 0).val : ZMod h) * (((v 1).val / d : ℕ) : ZMod h) := hr_eq.symm
        _ = ((v 0).val : ZMod h) * ((a₂.val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h)) := by rw [h2]
        _ = (a₂.val : ZMod h) * ((v 0).val : ZMod h) * (((w 1).val / d : ℕ) : ZMod h) := by ring
    -- Lift `(a₁, a₂)` to a single integer `r₀ < L` via Bézout on `d, M`
    have hdiff_h : (h : ℤ) ∣ (a₂.val : ℤ) - (a₁.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      simpa [sub_eq_zero] using hcompat.symm
    obtain ⟨t, ht⟩ := hdiff_h
    have hbez : (Nat.gcdA d M : ℤ) * d + (Nat.gcdB d M : ℤ) * M = h := by
      simpa [h, mul_comm] using (Nat.gcd_eq_gcd_ab d M).symm
    let z₀ : ℤ := (a₁.val : ℤ) + t * (Nat.gcdA d M : ℤ) * d
    let r₀ : ℕ := (z₀ % (L : ℤ)).toNat
    have hr₀_lt : r₀ < L := by
      have h0 : 0 ≤ z₀ % (L : ℤ) := Int.emod_nonneg z₀ (by exact_mod_cast hL_pos.ne')
      have h1 : z₀ % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos z₀ (by exact_mod_cast hL_pos)
      omega
    have hr₀_mod_d : (r₀ : ZMod d) = a₁ := by
      have hd_dvd_L : d ∣ L := hL_eq ▸ Nat.dvd_lcm_left d M
      have h1 : (r₀ : ℤ) ≡ z₀ [ZMOD d] :=
        (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd_dvd_L)
          (by
            have h0 : 0 ≤ z₀ % (L : ℤ) := Int.emod_nonneg z₀ (by exact_mod_cast hL_pos.ne')
            have : (r₀ : ℤ) = z₀ % (L : ℤ) := Int.toNat_of_nonneg h0
            rw [this]
            exact Int.mod_modEq z₀ (L : ℤ)))
      have h2 : z₀ ≡ (a₁.val : ℤ) [ZMOD d] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-(t * Nat.gcdA d M), by dsimp only [z₀]; ring⟩
      have h3 := h1.trans h2
      have h4 : ((r₀ : ℤ) : ZMod d) = ((a₁.val : ℤ) : ZMod d) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h3
      simpa [ZMod.natCast_zmod_val] using h4
    have hr₀_mod_M : (r₀ : ZMod M) = a₂ := by
      have hM_dvd_L : M ∣ L := hL_eq ▸ Nat.dvd_lcm_right d M
      have h1 : (r₀ : ℤ) ≡ z₀ [ZMOD M] :=
        (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hM_dvd_L)
          (by
            have h0 : 0 ≤ z₀ % (L : ℤ) := Int.emod_nonneg z₀ (by exact_mod_cast hL_pos.ne')
            have : (r₀ : ℤ) = z₀ % (L : ℤ) := Int.toNat_of_nonneg h0
            rw [this]
            exact Int.mod_modEq z₀ (L : ℤ)))
      have h2 : z₀ ≡ (a₂.val : ℤ) [ZMOD M] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨t * Nat.gcdB d M, ?_⟩
        dsimp only [z₀]
        have : t * (Nat.gcdA d M : ℤ) * d + t * (Nat.gcdB d M : ℤ) * M = t * h := by
          linear_combination t * hbez
        linarith
      have h3 := h1.trans h2
      have h4 : ((r₀ : ℤ) : ZMod M) = ((a₂.val : ℤ) : ZMod M) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h3
      simpa [ZMod.natCast_zmod_val] using h4
    -- Every `m = r₀ + k * L` (`k < h`) is coprime to `N`, and these are EXACTLY the solutions!
    have hcop_lift : ∀ k : ℕ, Nat.Coprime (r₀ + k * L) (N : ℕ) := by
      intro k
      have hcop_d : Nat.Coprime (r₀ + k * L) d := by
        have hcast : ((r₀ + k * L : ℕ) : ZMod d) = a₁ := by
          have hdL : d ∣ L := hL_eq ▸ Nat.dvd_lcm_left d M
          have h0 : (L : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdL
          simp [hr₀_mod_d, h0]
        have hu : IsUnit ((r₀ + k * L : ℕ) : ZMod d) := by
          rw [hcast]; exact ⟨u_w0 * u_v0⁻¹, rfl⟩
        exact (ZMod.isUnit_iff_coprime _ _).mp hu
      have hcop_M : Nat.Coprime (r₀ + k * L) M := by
        have hcast : ((r₀ + k * L : ℕ) : ZMod M) = a₂ := by
          have hML : M ∣ L := hL_eq ▸ Nat.dvd_lcm_right d M
          have h0 : (L : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hML
          simp [hr₀_mod_M, h0]
        have hu : IsUnit ((r₀ + k * L : ℕ) : ZMod M) := by
          rw [hcast]; exact ⟨u_v1 * u_w1⁻¹, rfl⟩
        exact (ZMod.isUnit_iff_coprime _ _).mp hu
      rw [← Nat.mul_div_cancel' hd_dvd_N]
      exact hcop_d.mul_right hcop_M
    -- Characterize membership in the `u`-filter by `(u.val.val : ZMod L) = r₀`
    have hu_iff : ∀ u : (ZMod (N : ℕ))ˣ,
        (u.inv * v 1 = w 1 ∧ (u.val.val : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d)) ↔
          (u.val.val : ZMod L) = (r₀ : ZMod L) := by
      intro u
      have hcond1 : u.inv * v 1 = w 1 ↔ (u.val.val : ZMod M) = a₂ := by
        have hrew : u.inv * v 1 = w 1 ↔ v 1 = u.val * w 1 := by
          constructor
          · intro h1; rw [← h1, ← mul_assoc, u.val_inv, one_mul]
          · intro h1; rw [h1, ← mul_assoc, u.inv_val, one_mul]
        rw [hrew]
        constructor
        · intro heq
          have hv1_dvd : d ∣ (v 1).val := Nat.gcd_dvd_left _ _
          have hw1_dvd : d ∣ (w 1).val := hdw ▸ Nat.gcd_dvd_left _ _
          have hsub : ((N : ℕ) : ℤ) ∣ ((v 1).val : ℤ) - (u.val.val : ℤ) * ((w 1).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul]
            simpa [sub_eq_zero, ZMod.natCast_zmod_val] using heq
          obtain ⟨q, hq⟩ := hsub
          have hNfact : ((N : ℕ) : ℤ) = (d : ℤ) * (M : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_dvd_N).symm
          have hv_eq : ((v 1).val : ℤ) = (d : ℤ) * (((v 1).val / d : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hv1_dvd).symm
          have hw_eq : ((w 1).val : ℤ) = (d : ℤ) * (((w 1).val / d : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hw1_dvd).symm
          have hM_dvd : (M : ℤ) ∣ (((v 1).val / d : ℕ) : ℤ) -
              (u.val.val : ℤ) * (((w 1).val / d : ℕ) : ℤ) := by
            refine ⟨q, ?_⟩
            have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
            apply mul_left_cancel₀ hd0
            linear_combination -hv_eq + (u.val.val : ℤ) * hw_eq + hq + hNfact * q
          have hM_eq : (((v 1).val / d : ℕ) : ZMod M) =
              (u.val.val : ZMod M) * (((w 1).val / d : ℕ) : ZMod M) := by
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hM_dvd
            rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
              sub_eq_zero] at h0
            exact h0
          have ha2 : a₂ * (((w 1).val / d : ℕ) : ZMod M) = (((v 1).val / d : ℕ) : ZMod M) := by
            change u_v1.val * u_w1.inv * u_w1.val = u_v1.val
            rw [mul_assoc, u_w1.inv_val, mul_one]
          exact u_w1.isUnit.mul_right_cancel (hM_eq.symm.trans ha2.symm)
        · intro ha2_eq
          have hv1_dvd : d ∣ (v 1).val := Nat.gcd_dvd_left _ _
          have hw1_dvd : d ∣ (w 1).val := hdw ▸ Nat.gcd_dvd_left _ _
          have hM_eq : (u.val.val : ZMod M) * (((w 1).val / d : ℕ) : ZMod M) =
              (((v 1).val / d : ℕ) : ZMod M) := by
            rw [ha2_eq]
            change u_v1.val * u_w1.inv * u_w1.val = u_v1.val
            rw [mul_assoc, u_w1.inv_val, mul_one]
          have hM_dvd : (M : ℤ) ∣ (u.val.val : ℤ) * (((w 1).val / d : ℕ) : ℤ) -
              (((v 1).val / d : ℕ) : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
              Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
            exact hM_eq
          obtain ⟨q, hq⟩ := hM_dvd
          have hN_dvd : ((N : ℕ) : ℤ) ∣ (u.val.val : ℤ) * ((w 1).val : ℤ) - ((v 1).val : ℤ) := by
            refine ⟨q, ?_⟩
            have hNfact : ((N : ℕ) : ℤ) = (d : ℤ) * (M : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' hd_dvd_N).symm
            have hv_eq : ((v 1).val : ℤ) = (d : ℤ) * (((v 1).val / d : ℕ) : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' hv1_dvd).symm
            have hw_eq : ((w 1).val : ℤ) = (d : ℤ) * (((w 1).val / d : ℕ) : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' hw1_dvd).symm
            rw [hNfact, hv_eq, hw_eq]
            linear_combination (d : ℤ) * hq
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hN_dvd
          rw [Int.cast_sub, Int.cast_mul, sub_eq_zero] at h0
          simpa [ZMod.natCast_zmod_val] using h0.symm
      have hcond2 : (u.val.val : ZMod d) * ((v 0).val : ZMod d) = ((w 0).val : ZMod d) ↔
          (u.val.val : ZMod d) = a₁ := by
        constructor
        · intro heq
          have ha1 : a₁ * ((v 0).val : ZMod d) = ((w 0).val : ZMod d) := by
            change u_w0.val * u_v0.inv * u_v0.val = u_w0.val
            rw [mul_assoc, u_v0.inv_val, mul_one]
          exact u_v0.isUnit.mul_right_cancel (heq.trans ha1.symm)
        · intro ha1_eq
          rw [ha1_eq]
          change u_w0.val * u_v0.inv * u_v0.val = u_w0.val
          rw [mul_assoc, u_v0.inv_val, mul_one]
      rw [hcond1, hcond2, ← hr₀_mod_M, ← hr₀_mod_d]
      constructor
      · rintro ⟨hM', hd'⟩
        have hd_dvd : (d : ℤ) ∣ (u.val.val : ℤ) - (r₀ : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
          simpa [sub_eq_zero] using hd'
        have hM_dvd : (M : ℤ) ∣ (u.val.val : ℤ) - (r₀ : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
          simpa [sub_eq_zero] using hM'
        have hL_dvd : (L : ℤ) ∣ (u.val.val : ℤ) - (r₀ : ℤ) := by
          rw [hL_eq]
          exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hd_dvd) (Int.natCast_dvd.mp hM_dvd))
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hL_dvd
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at h0
        exact h0
      · intro hL'
        have hdL : d ∣ L := hL_eq ▸ Nat.dvd_lcm_left d M
        have hML : M ∣ L := hL_eq ▸ Nat.dvd_lcm_right d M
        exact ⟨by simpa only [map_natCast] using congrArg (ZMod.castHom hML (ZMod M)) hL',
          by simpa only [map_natCast] using congrArg (ZMod.castHom hdL (ZMod d)) hL'⟩
    -- Biject the `u`-filter with `Fin h` via `k ↦ r₀ + k * L`
    refine (Finset.card_bij (fun (u : (ZMod (N : ℕ))ˣ) _ =>
        (⟨u.val.val / L, Nat.div_lt_of_lt_mul (by
          rw [mul_comm, Nat.mul_div_cancel' hh_dvd_N]
          exact u.val.val_lt)⟩ : Fin h)) ?_ ?_ ?_).trans (Fintype.card_fin h)
    · intro u _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      have h1 := (hu_iff u₁).mp hu₁.2
      have h2 := (hu_iff u₂).mp hu₂.2
      have hmod1 : u₁.val.val % L = r₀ := by
        have := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr₀_lt] at this
        exact this
      have hmod2 : u₂.val.val % L = r₀ := by
        have := congrArg ZMod.val h2
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr₀_lt] at this
        exact this
      have hdiv : u₁.val.val / L = u₂.val.val / L := congrArg Fin.val heq
      have hval : u₁.val.val = u₂.val.val := by
        rw [← Nat.div_add_mod u₁.val.val L, ← Nat.div_add_mod u₂.val.val L, hdiv, hmod1, hmod2]
      apply Units.ext
      rw [← ZMod.natCast_zmod_val u₁.val, ← ZMod.natCast_zmod_val u₂.val, hval]
    · intro k _
      let m := r₀ + k.val * L
      have hm_lt : m < (N : ℕ) := by
        have hk : k.val + 1 ≤ h := k.isLt
        have hN_eq : h * L = (N : ℕ) := Nat.mul_div_cancel' hh_dvd_N
        dsimp only [m]
        nlinarith
      let u : (ZMod (N : ℕ))ˣ := ((ZMod.isUnit_iff_coprime m (N : ℕ)).mpr (hcop_lift k.val)).unit
      have huval : u.val.val = m := ZMod.val_natCast_of_lt hm_lt
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hu_iff u).mpr ?_⟩
        rw [huval]; simp [m]
      · apply Fin.ext
        change u.val.val / L = k.val
        rw [huval]
        simp only [m]
        rw [Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt hr₀_lt, zero_add]
  rw [hu_card]
  -- `h * d = Nat.gcd N d^2`
  change h * d = Nat.gcd (N : ℕ) (d ^ 2)
  have h1 : d * Nat.gcd d ((N : ℕ) / d) = Nat.gcd (d * d) (d * ((N : ℕ) / d)) :=
    (Nat.gcd_mul_left d d ((N : ℕ) / d)).symm
  rw [Nat.mul_div_cancel' hd_dvd_N, ← sq] at h1
  rw [Nat.gcd_comm (N : ℕ) (d ^ 2), mul_comm h d]
  exact h1

/-- The `Γ₀(N)`-averaged Siegel modular unit `normUnit N a`. -/
private def normUnit (N : ℕ+) (a : Fin 2 → ZMod (N : ℕ)) (z : ℂ) : ℂ :=
  ∏ g : B0 N, siegelUnit N (Matrix.vecMul a g.1.1) z

private instance (N : ℕ+) : Fintype (CuspDenominator N) :=
  Fintype.ofFinset ((N : ℕ).divisors) (fun _ => Nat.mem_divisors.trans (and_iff_left N.ne_zero))

private instance (N : ℕ+) (d : CuspDenominator N) : NeZero (cuspModulus N d) :=
  ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos d.2 N.pos))⟩

private instance (N : ℕ+) : Fintype (Cusp N) := Sigma.instFintype

/-- The cuspidal divisor of `normUnit N a` on `X_0(N)`:
`normDiv N a p = N * ∑_{v ∈ P_N, cuspOfVec v = p} ordCoeff N (a · v)`. -/
private def normDiv (N : ℕ+) (a : Fin 2 → ZMod (N : ℕ)) : CuspDivisor N :=
  Finsupp.onFinset Finset.univ
    (fun p : Cusp N =>
      (N : ℤ) * ∑ v ∈ (Finset.univ.filter fun v : Fin 2 → ZMod (N : ℕ) =>
        ∃ hv : IsPrim N v, cuspOfVec N v hv = p),
        ordCoeff N (a 0 * v 0 + a 1 * v 1))
    (fun _ _ => Finset.mem_univ _)

private lemma normUnit_isCuspidalPrincipal (N : ℕ+) {a : Fin 2 → ZMod (N : ℕ)} (ha : a ≠ 0) :
    IsCuspidalPrincipal N (normDiv N a) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  refine ⟨normUnit N a, ?_, ?_, ?_, ?_⟩
  · -- DifferentiableOn
    change DifferentiableOn ℂ (fun z => ∏ g ∈ (Finset.univ : Finset (B0 N)),
      siegelUnit N (Matrix.vecMul a g.1.1) z) {z : ℂ | 0 < z.im}
    refine Finset.prod_induction (p := fun f : ℂ → ℂ => DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
      (f := fun g : B0 N => siegelUnit N (Matrix.vecMul a g.1.1))
      (fun _ _ hf hg => hf.mul hg) (differentiableOn_const 1)
      (fun g _ => differentiableOn_siegelUnit N (Matrix.vecMul a g.1.1)) |> fun h =>
      h.congr (fun z _ => (Finset.prod_apply z Finset.univ _).symm)
  · -- Nonvanishing on `ℍ`
    intro z
    unfold normUnit
    refine Finset.prod_ne_zero_iff.mpr (fun g _ => ?_)
    apply siegelUnit_ne_zero N _ z
    intro h0
    apply ha
    have := congrArg (fun w => Matrix.vecMul w g.1⁻¹.1) h0
    rw [Matrix.vecMul_vecMul, show g.1.1 * g.1⁻¹.1 = (g.1 * g.1⁻¹).1 from rfl, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact this
  · -- `Γ₀(N)`-invariance
    intro γ z
    unfold normUnit
    let g₀ : B0 N := ⟨redSL N γ.1, redSL_mem_B0 N γ⟩
    have hstep : ∀ g : B0 N, siegelUnit N (Matrix.vecMul a g.1.1) ((γ.1 • z : ℍ) : ℂ) =
        siegelUnit N (Matrix.vecMul a (g * g₀).1.1) (z : ℂ) := by
      intro g
      rw [siegelUnit_sl2z N γ.1, Matrix.vecMul_vecMul]
      rfl
    simp_rw [hstep]
    exact Fintype.prod_equiv (Equiv.mulRight g₀) _ _ (fun _ => rfl)
  · -- Asymptotics at every cusp `p`
    intro p γ hrep
    let v₀ : Fin 2 → ZMod (N : ℕ) := fun i => (redSL N γ).1 i 0
    have hv₀ : IsPrim N v₀ := isPrim_col1_redSL N γ
    have hcp : cuspOfVec N v₀ hv₀ = p := cuspOfVec_col1_of_represents N γ p hrep
    -- Each factor `g ∈ B0 N` has `qParam 1 z`-order `ordCoeff N (a · (g * v₀))`
    have hfac : ∀ g : B0 N, ∃ b : ℂ, b ≠ 0 ∧
        Tendsto (fun z : ℍ =>
          siegelUnit N (Matrix.vecMul a (g.1 * redSL N γ).1) (z : ℂ) *
            Function.Periodic.qParam 1 (z : ℂ) ^ (-(ordCoeff N (a 0 * (Matrix.mulVec g.1.1 v₀) 0 +
              a 1 * (Matrix.mulVec g.1.1 v₀) 1))))
          atImInfty (𝓝 b) := by
      intro g
      have hne : Matrix.vecMul a (g.1 * redSL N γ).1 ≠ 0 := by
        intro h0
        apply ha
        have := congrArg (fun w => Matrix.vecMul w (g.1 * redSL N γ)⁻¹.1) h0
        rw [Matrix.vecMul_vecMul,
          show (g.1 * redSL N γ).1 * (g.1 * redSL N γ)⁻¹.1 = ((g.1 * redSL N γ) * (g.1 * redSL N γ)⁻¹).1 from rfl,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one, Matrix.zero_vecMul] at this
        exact this
      have h0eq : Matrix.vecMul a (g.1 * redSL N γ).1 0 =
          a 0 * (Matrix.mulVec g.1.1 v₀) 0 + a 1 * (Matrix.mulVec g.1.1 v₀) 1 := by
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₀, Matrix.mul_apply]
      rw [← h0eq]
      exact tendsto_siegelUnit_atImInfty N hne
    choose bf hbf_ne hbf_lim using hfac
    refine ⟨∏ g : B0 N, bf g, Finset.prod_ne_zero_iff.mpr (fun g _ => hbf_ne g), ?_⟩
    -- Compare the total exponent `normDiv N a p` with `cuspWidth N p.1 * ∑ g, ordCoeff N (a · (g * v₀))`
    have hexp_eq : (normDiv N a p : ℤ) = (cuspWidth N p.1 : ℤ) *
        ∑ g : B0 N, ordCoeff N (a 0 * (Matrix.mulVec g.1.1 v₀) 0 + a 1 * (Matrix.mulVec g.1.1 v₀) 1) := by
      -- Group `g : B0 N` by `w = g * v₀`
      let S : Finset (Fin 2 → ZMod (N : ℕ)) :=
        Finset.univ.filter fun v => ∃ hv : IsPrim N v, cuspOfVec N v hv = p
      have hsum_fiber : ∑ g : B0 N,
          ordCoeff N (a 0 * (Matrix.mulVec g.1.1 v₀) 0 + a 1 * (Matrix.mulVec g.1.1 v₀) 1) =
          ∑ w ∈ S, (Finset.univ.filter fun g : B0 N => Matrix.mulVec g.1.1 v₀ = w).card *
            ordCoeff N (a 0 * w 0 + a 1 * w 1) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : B0 N => Matrix.mulVec g.1.1 v₀)
          (s := Finset.univ) (t := S)]
        · refine Finset.sum_congr rfl (fun w _ => ?_)
          have : ∀ g ∈ Finset.univ.filter (fun g : B0 N => Matrix.mulVec g.1.1 v₀ = w),
              ordCoeff N (a 0 * (Matrix.mulVec g.1.1 v₀) 0 + a 1 * (Matrix.mulVec g.1.1 v₀) 1) =
              ordCoeff N (a 0 * w 0 + a 1 * w 1) := by
            intro g hg; rw [(Finset.mem_filter.mp hg).2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        · intro g _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, isPrim_mulVec N g.1 hv₀, ?_⟩
          rw [cuspOfVec_B0_inv N g v₀ hv₀, hcp]
      rw [hsum_fiber]
      have hcard_const : ∀ w ∈ S,
          ((Finset.univ.filter fun g : B0 N => Matrix.mulVec g.1.1 v₀ = w).card : ℤ) =
            (Nat.gcd (N : ℕ) (p.1.val ^ 2) : ℤ) := by
        intro w hw
        obtain ⟨hwP, hwc⟩ := (Finset.mem_filter.mp hw).2
        have hc := card_B0_send_eq N hv₀ hwP (hcp.trans hwc.symm)
        rw [hcp] at hc
        exact_mod_cast hc
      have hsum_const : ∑ w ∈ S, ((Finset.univ.filter fun g : B0 N => Matrix.mulVec g.1.1 v₀ = w).card : ℤ) *
            ordCoeff N (a 0 * w 0 + a 1 * w 1) =
          (Nat.gcd (N : ℕ) (p.1.val ^ 2) : ℤ) * ∑ w ∈ S, ordCoeff N (a 0 * w 0 + a 1 * w 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun w hw => by rw [hcard_const w hw])
      rw [hsum_const, ← mul_assoc]
      have hwmul : (cuspWidth N p.1 : ℤ) * (Nat.gcd (N : ℕ) (p.1.val ^ 2) : ℤ) = (N : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (N : ℕ) (p.1.val ^ 2))
      rw [hwmul]
      simp [normDiv, S]
    -- Product of limits equals limit of product
    have hprod_lim : Tendsto (fun z : ℍ =>
        ∏ g : B0 N, (siegelUnit N (Matrix.vecMul a (g.1 * redSL N γ).1) (z : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (-(ordCoeff N (a 0 * (Matrix.mulVec g.1.1 v₀) 0 +
            a 1 * (Matrix.mulVec g.1.1 v₀) 1)))))
        atImInfty (𝓝 (∏ g : B0 N, bf g)) :=
      tendsto_finsetProd Finset.univ (fun g _ => hbf_lim g)
    refine hprod_lim.congr (fun z => ?_)
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold normUnit
      refine Finset.prod_congr rfl (fun g _ => ?_)
      rw [siegelUnit_sl2z N γ, Matrix.vecMul_vecMul]
      rfl
    · have hprod_zpow : ∀ (s : Finset (B0 N)) (f : B0 N → ℤ),
          ∏ g ∈ s, Function.Periodic.qParam 1 (z : ℂ) ^ (f g) =
            Function.Periodic.qParam 1 (z : ℂ) ^ (∑ g ∈ s, f g) := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih,
            zpow_add₀ (Function.Periodic.qParam_ne_zero (z : ℂ))]
      rw [hprod_zpow, Finset.sum_neg_distrib, hexp_eq]
      -- `qParam 1 z ^ (-k) = qParam w z ^ (-(w * k))`
      have hwpos : 0 < cuspWidth N p.1 :=
        Nat.div_pos (Nat.le_of_dvd N.pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ N.pos)
      have hqw : Function.Periodic.qParam (cuspWidth N p.1 : ℝ) (z : ℂ) ^ (cuspWidth N p.1 : ℤ) =
          Function.Periodic.qParam 1 (z : ℂ) := by
        rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_int_mul]
        congr 1
        have hwne : (cuspWidth N p.1 : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
        push_cast; field_simp [hwne]
      rw [← hqw, ← _root_.zpow_mul, mul_neg]

end BorelAndCusps

/- ### Section 5: Full rank via Fourier transform on `(ZMod N)²` and `L(2, χ) ≠ 0` -/

section FullRank

private def B2 (t : ℝ) : ℝ := t ^ 2 - t + 1 / 6

private def B2Mod (N : ℕ+) (x : ZMod (N : ℕ)) : ℝ := B2 ((x.val : ℝ) / (N : ℝ))

private lemma ordCoeff_eq_B2Mod (N : ℕ+) (x : ZMod (N : ℕ)) :
    (ordCoeff N x : ℝ) = 12 * (N : ℝ) ^ 2 * B2Mod N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  unfold ordCoeff B2Mod B2
  push_cast
  field_simp [hN]
  ring

private lemma sum_B2_range (k : ℕ) (hk : 0 < k) :
    ∑ j ∈ Finset.range k, B2 ((j : ℝ) / (k : ℝ)) = 1 / (6 * (k : ℝ)) := by
  have hsum_id : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum_sq : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold B2
  simp_rw [div_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_sq k, hsum_id k]
  field_simp [hk0]
  ring

/-- `∑_{v ∈ P_N} B₂((a · v).val / N) = 0` for every `a ≠ 0` in `(ZMod N)²`. -/
private lemma sum_prim_B2_eq_zero (N : ℕ+) {a : Fin 2 → ZMod (N : ℕ)} (ha : a ≠ 0) :
    ∑ v ∈ Finset.univ.filter (IsPrim N), B2Mod N (a 0 * v 0 + a 1 * v 1) = 0 := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  -- Express `1_{IsPrim N v}` via Möbius sum over `d ∈ N.divisors` dividing `v 0` and `v 1`
  have hmob : ∀ v : Fin 2 → ZMod (N : ℕ),
      (if IsPrim N v then (1 : ℝ) else 0) =
        ∑ d ∈ (N : ℕ).divisors, if d ∣ (v 0).val ∧ d ∣ (v 1).val then (μ d : ℝ) else 0 := by
    intro v
    let g := Nat.gcd (Nat.gcd (v 0).val (v 1).val) (N : ℕ)
    have hfilt : (N : ℕ).divisors.filter (fun d => d ∣ (v 0).val ∧ d ∣ (v 1).val) = g.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, g, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdN, hN0⟩, hd0, hd1⟩
        exact ⟨⟨⟨hd0, hd1⟩, hdN⟩, (Nat.gcd_pos_of_pos_right _ N.pos).ne'⟩
      · rintro ⟨⟨⟨hd0, hd1⟩, hdN⟩, _⟩
        exact ⟨⟨hdN, N.ne_zero⟩, hd0, hd1⟩
    rw [← Finset.sum_filter, hfilt]
    have hsum : (∑ d ∈ g.divisors, (μ d : ℤ)) = if g = 1 then 1 else 0 := by
      have h1 := congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (f := fun x y => μ x * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h1
      have h2 : (∑ d ∈ g.divisors, μ d * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) (g / d)) =
          ∑ d ∈ g.divisors, (μ d : ℤ) := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hgd : g / d ≠ 0 := by
          have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ N.pos
          have hdle : d ≤ g := Nat.le_of_dvd hgpos (Nat.dvd_of_mem_divisors hd)
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hgpos
          exact (Nat.div_pos hdle hdpos).ne'
        simp [ArithmeticFunction.zeta_apply, hgd]
      rw [h2] at h1
      exact h1
    have hsumR : (∑ d ∈ g.divisors, (μ d : ℝ)) = if g = 1 then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hsum
      simpa only [Int.cast_sum, apply_ite, Int.cast_one, Int.cast_zero] using this
    exact hsumR.symm
  rw [Finset.sum_filter]
  have hrew : ∀ v : Fin 2 → ZMod (N : ℕ),
      (if IsPrim N v then B2Mod N (a 0 * v 0 + a 1 * v 1) else 0) =
        ∑ d ∈ (N : ℕ).divisors,
          (if d ∣ (v 0).val ∧ d ∣ (v 1).val then (μ d : ℝ) * B2Mod N (a 0 * v 0 + a 1 * v 1) else 0) := by
    intro v
    have h1 := congrArg (· * B2Mod N (a 0 * v 0 + a 1 * v 1)) (hmob v)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_mul] at h1
    exact h1
  simp_rw [hrew]
  rw [Finset.sum_comm]
  -- Evaluate the inner sum `S(d) = ∑_{d ∣ v₀, d ∣ v₁} B2Mod N (a · v)` for each `d ∣ N`
  let g_a := Nat.gcd (Nat.gcd (a 0).val (a 1).val) (N : ℕ)
  let m : ℕ := (N : ℕ) / g_a
  have hga_dvd : g_a ∣ (N : ℕ) := Nat.gcd_dvd_right _ _
  have hga_pos : 0 < g_a := Nat.gcd_pos_of_pos_right _ N.pos
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by
      have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd N.pos hga_dvd) hga_pos
      omega
    have hgaN : g_a = (N : ℕ) := by
      have h1 : g_a * m = (N : ℕ) := Nat.mul_div_cancel' hga_dvd
      rw [hm1, mul_one] at h1
      exact h1
    have ha0 : (N : ℕ) ∣ (a 0).val := by
      have hd0 : g_a ∣ (a 0).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      rw [hgaN] at hd0; exact hd0
    have ha1 : (N : ℕ) ∣ (a 1).val := by
      have hd1 : g_a ∣ (a 1).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      rw [hgaN] at hd1; exact hd1
    apply ha; funext i; fin_cases i
    · exact (ZMod.val_eq_zero (a 0)).mp (Nat.eq_zero_of_dvd_of_lt ha0 (a 0).val_lt)
    · exact (ZMod.val_eq_zero (a 1)).mp (Nat.eq_zero_of_dvd_of_lt ha1 (a 1).val_lt)
  have hinner : ∀ d ∈ (N : ℕ).divisors,
      (∑ v : Fin 2 → ZMod (N : ℕ),
        if d ∣ (v 0).val ∧ d ∣ (v 1).val then B2Mod N (a 0 * v 0 + a 1 * v 1) else 0) =
      ((N : ℝ) ^ 2 / (6 * (m : ℝ) ^ 2)) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 := by
    intro d hd
    have hdN : d ∣ (N : ℕ) := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdN N.pos
    let M := (N : ℕ) / d
    have hMpos : 0 < M := Nat.div_pos (Nat.le_of_dvd N.pos hdN) hdpos
    have : NeZero M := ⟨hMpos.ne'⟩
    -- Re-index `{v | d ∣ v 0 ∧ d ∣ v 1}` by `(x, y) : ZMod M × ZMod M` via `v = (d * x, d * y)`
    let φ : ZMod M × ZMod M →+ ZMod (N : ℕ) :=
      { toFun := fun xy => ((d * xy.1.val : ℕ) : ZMod (N : ℕ)) * a 0 +
          ((d * xy.2.val : ℕ) : ZMod (N : ℕ)) * a 1
        map_zero' := by simp
        map_add' := by
          intro p q
          have hadd (u w : ZMod M) : (((d * (u + w).val : ℕ)) : ZMod (N : ℕ)) =
              ((d * u.val : ℕ) : ZMod (N : ℕ)) + ((d * w.val : ℕ) : ZMod (N : ℕ)) := by
            rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
            have hM : (u + w).val ≡ u.val + w.val [MOD M] := by
              rw [← ZMod.natCast_eq_natCast_iff]; simp
            have hmul := hM.mul_left' d
            rwa [Nat.mul_div_cancel' hdN, mul_add] at hmul
          rw [Prod.fst_add, Prod.snd_add, hadd, hadd]
          ring }
    have hsum_xy : (∑ v : Fin 2 → ZMod (N : ℕ),
        if d ∣ (v 0).val ∧ d ∣ (v 1).val then B2Mod N (a 0 * v 0 + a 1 * v 1) else 0) =
        ∑ xy : ZMod M × ZMod M, B2Mod N (φ xy) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun v _ => ((((v 0).val / d : ℕ) : ZMod M), (((v 1).val / d : ℕ) : ZMod M)))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        obtain ⟨hd10, hd11⟩ := (Finset.mem_filter.mp hv₁).2
        obtain ⟨hd20, hd21⟩ := (Finset.mem_filter.mp hv₂).2
        have hlt (v : Fin 2 → ZMod (N : ℕ)) (i : Fin 2) : (v i).val / d < M :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdN]; exact (v i).val_lt)
        have h0 : (v₁ 0).val / d = (v₂ 0).val / d := by
          have := congrArg (fun p : ZMod M × ZMod M => p.1.val) heq
          simpa [ZMod.val_natCast_of_lt (hlt v₁ 0), ZMod.val_natCast_of_lt (hlt v₂ 0)] using this
        have h1 : (v₁ 1).val / d = (v₂ 1).val / d := by
          have := congrArg (fun p : ZMod M × ZMod M => p.2.val) heq
          simpa [ZMod.val_natCast_of_lt (hlt v₁ 1), ZMod.val_natCast_of_lt (hlt v₂ 1)] using this
        funext i; fin_cases i
        · change v₁ 0 = v₂ 0
          have hv : (v₁ 0).val = (v₂ 0).val := by rw [← Nat.mul_div_cancel' hd10, ← Nat.mul_div_cancel' hd20, h0]
          rw [← ZMod.natCast_zmod_val (v₁ 0), ← ZMod.natCast_zmod_val (v₂ 0), hv]
        · change v₁ 1 = v₂ 1
          have hv : (v₁ 1).val = (v₂ 1).val := by rw [← Nat.mul_div_cancel' hd11, ← Nat.mul_div_cancel' hd21, h1]
          rw [← ZMod.natCast_zmod_val (v₁ 1), ← ZMod.natCast_zmod_val (v₂ 1), hv]
      · intro xy _
        let v : Fin 2 → ZMod (N : ℕ) := fun i =>
          if i = 0 then ((d * xy.1.val : ℕ) : ZMod (N : ℕ)) else ((d * xy.2.val : ℕ) : ZMod (N : ℕ))
        have hlt1 : d * xy.1.val < (N : ℕ) := by
          calc d * xy.1.val < d * M := Nat.mul_lt_mul_of_pos_left xy.1.val_lt hdpos
            _ = (N : ℕ) := Nat.mul_div_cancel' hdN
        have hlt2 : d * xy.2.val < (N : ℕ) := by
          calc d * xy.2.val < d * M := Nat.mul_lt_mul_of_pos_left xy.2.val_lt hdpos
            _ = (N : ℕ) := Nat.mul_div_cancel' hdN
        have hv0 : (v 0).val = d * xy.1.val := ZMod.val_natCast_of_lt hlt1
        have hv1 : (v 1).val = d * xy.2.val := ZMod.val_natCast_of_lt hlt2
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0 ▸ dvd_mul_right _ _, hv1 ▸ dvd_mul_right _ _⟩, ?_⟩
        apply Prod.ext
        · change (((v 0).val / d : ℕ) : ZMod M) = xy.1
          rw [hv0, Nat.mul_div_cancel_left _ hdpos, ZMod.natCast_zmod_val]
        · change (((v 1).val / d : ℕ) : ZMod M) = xy.2
          rw [hv1, Nat.mul_div_cancel_left _ hdpos, ZMod.natCast_zmod_val]
      · intro v hv
        obtain ⟨hd0, hd1⟩ := (Finset.mem_filter.mp hv).2
        have hlt (i : Fin 2) : (v i).val / d < M :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hdN]; exact (v i).val_lt)
        congr 1
        change a 0 * v 0 + a 1 * v 1 =
          ((d * (((v 0).val / d : ℕ) : ZMod M).val : ℕ) : ZMod (N : ℕ)) * a 0 +
          ((d * (((v 1).val / d : ℕ) : ZMod M).val : ℕ) : ZMod (N : ℕ)) * a 1
        rw [ZMod.val_natCast_of_lt (hlt 0), ZMod.val_natCast_of_lt (hlt 1),
          Nat.mul_div_cancel' hd0, Nat.mul_div_cancel' hd1,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
    rw [hsum_xy]
    -- Compute the range of `φ : ZMod M × ZMod M →+ ZMod N`: it is `{j * g' | j < k}` where
    -- `g' = gcd(d * a₀, d * a₁, N) = d * gcd(a₀, a₁, M)` and `k = N / g' = m / gcd(m, d)`!
    let g' := Nat.gcd (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ)
    have hg'_dvd : g' ∣ (N : ℕ) := Nat.gcd_dvd_right _ _
    have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_right _ N.pos
    let k := (N : ℕ) / g'
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd N.pos hg'_dvd) hg'_pos
    -- Range of `φ` is exactly `{x : ZMod N | g' ∣ x.val}`
    have hrange : ∀ y : ZMod (N : ℕ), y ∈ φ.range ↔ g' ∣ y.val := by
      intro y
      constructor
      · rintro ⟨xy, rfl⟩
        have h0 : g' ∣ d * (a 0).val :=
          (Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left _ _))
        have h1 : g' ∣ d * (a 1).val :=
          (Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _))
        have htot : g' ∣ d * xy.1.val * (a 0).val + d * xy.2.val * (a 1).val := by
          refine dvd_add ?_ ?_
          · rw [show d * xy.1.val * (a 0).val = xy.1.val * (d * (a 0).val) by ring]
            exact dvd_mul_of_dvd_right h0 _
          · rw [show d * xy.2.val * (a 1).val = xy.2.val * (d * (a 1).val) by ring]
            exact dvd_mul_of_dvd_right h1 _
        have hcast : ((d * xy.1.val * (a 0).val + d * xy.2.val * (a 1).val : ℕ) : ZMod (N : ℕ)) = φ xy := by
          simp [φ]
        have hmod := congrArg (ZMod.castHom hg'_dvd (ZMod g')) hcast
        have : NeZero g' := ⟨hg'_pos.ne'⟩
        have hzero : ((φ xy).val : ZMod g') = 0 := by
          have hl : ((d * xy.1.val * (a 0).val + d * xy.2.val * (a 1).val : ℕ) : ZMod g') = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr htot
          have h1 : ZMod.castHom hg'_dvd (ZMod g') (φ xy) = 0 := by
            rw [← hmod, map_natCast, hl]
          have h2 : ZMod.castHom hg'_dvd (ZMod g') (φ xy) = ((φ xy).val : ZMod g') := by
            conv_lhs => rw [← ZMod.natCast_zmod_val (φ xy)]
            exact map_natCast _ _
          rw [← h2, h1]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hzero
      · intro hgy
        obtain ⟨q, hq⟩ := hgy
        have hb1 : (Nat.gcdA (a 0).val (a 1).val : ℤ) * (a 0).val +
            (Nat.gcdB (a 0).val (a 1).val : ℤ) * (a 1).val = Nat.gcd (a 0).val (a 1).val := by
          simpa [mul_comm] using (Nat.gcd_eq_gcd_ab (a 0).val (a 1).val).symm
        have hb2 : (Nat.gcdA (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ) : ℤ) *
            (d * Nat.gcd (a 0).val (a 1).val) +
            (Nat.gcdB (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ) : ℤ) * (N : ℕ) = g' := by
          simpa [g', mul_comm] using (Nat.gcd_eq_gcd_ab (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ)).symm
        let c1 : ℤ := q * Nat.gcdA (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ) * Nat.gcdA (a 0).val (a 1).val
        let c2 : ℤ := q * Nat.gcdA (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ) * Nat.gcdB (a 0).val (a 1).val
        refine ⟨((c1 : ZMod M), (c2 : ZMod M)), ?_⟩
        have hl1 : (((d * (c1 : ZMod M).val : ℕ) : ℤ) : ZMod (N : ℕ)) = (((d : ℤ) * c1 : ℤ) : ZMod (N : ℕ)) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          have h1 : (M : ℤ) ∣ c1 - ((c1 : ZMod M).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
              ZMod.natCast_zmod_val, sub_self]
          obtain ⟨t, ht⟩ := h1
          have hN' : ((d : ℤ) * (M : ℤ)) = (N : ℕ) := by exact_mod_cast Nat.mul_div_cancel' hdN
          refine ⟨t, ?_⟩
          push_cast
          linear_combination (d : ℤ) * ht + hN' * t
        have hl2 : (((d * (c2 : ZMod M).val : ℕ) : ℤ) : ZMod (N : ℕ)) = (((d : ℤ) * c2 : ℤ) : ZMod (N : ℕ)) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          have h1 : (M : ℤ) ∣ c2 - ((c2 : ZMod M).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
              ZMod.natCast_zmod_val, sub_self]
          obtain ⟨t, ht⟩ := h1
          have hN' : ((d : ℤ) * (M : ℤ)) = (N : ℕ) := by exact_mod_cast Nat.mul_div_cancel' hdN
          refine ⟨t, ?_⟩
          push_cast
          linear_combination (d : ℤ) * ht + hN' * t
        change ((d * (c1 : ZMod M).val : ℕ) : ZMod (N : ℕ)) * a 0 +
          ((d * (c2 : ZMod M).val : ℕ) : ZMod (N : ℕ)) * a 1 = y
        have hcast1 : ((d * (c1 : ZMod M).val : ℕ) : ZMod (N : ℕ)) = ((d : ℤ) * c1 : ZMod (N : ℕ)) := by
          simpa [Int.cast_mul, Int.cast_natCast] using hl1
        have hcast2 : ((d * (c2 : ZMod M).val : ℕ) : ZMod (N : ℕ)) = ((d : ℤ) * c2 : ZMod (N : ℕ)) := by
          simpa [Int.cast_mul, Int.cast_natCast] using hl2
        rw [hcast1, hcast2, ← ZMod.natCast_zmod_val (a 0), ← ZMod.natCast_zmod_val (a 1),
          ← ZMod.natCast_zmod_val y, hq]
        have hcomb : (d : ℤ) * c1 * (a 0).val + (d : ℤ) * c2 * (a 1).val +
            (q : ℤ) * Nat.gcdB (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ) * (N : ℕ) = (g' : ℤ) * q := by
          dsimp only [c1, c2]
          linear_combination (q : ℤ) * (Nat.gcdA (d * Nat.gcd (a 0).val (a 1).val) (N : ℕ) : ℤ) *
            (d : ℤ) * hb1 + (q : ℤ) * hb2
        have hcz := congrArg (Int.cast : ℤ → ZMod (N : ℕ)) hcomb
        push_cast at hcz
        simpa [ZMod.natCast_self] using hcz
    -- Every element of `φ.range` has the SAME fiber size `M^2 / k` (homomorphism kernel!)
    have hfib_card : ∀ y ∈ φ.range,
        (Finset.univ.filter fun xy : ZMod M × ZMod M => φ xy = y).card =
          (Finset.univ.filter fun xy : ZMod M × ZMod M => φ xy = 0).card := by
      intro y ⟨xy₀, hxy₀⟩
      refine Finset.card_bij (fun xy _ => xy - xy₀) ?_ ?_ ?_
      · intro xy hxy
        rw [Finset.mem_filter] at hxy ⊢
        exact ⟨Finset.mem_univ _, by rw [map_sub, hxy.2, hxy₀, sub_self]⟩
      · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
      · intro xy hxy
        rw [Finset.mem_filter] at hxy
        refine ⟨xy + xy₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hxy.2, hxy₀, zero_add]⟩,
          add_sub_cancel_right _ _⟩
    let imgFin : Finset (ZMod (N : ℕ)) := Finset.univ.filter (fun y => g' ∣ y.val)
    have himg_card : imgFin.card = k := by
      refine (Finset.card_bij (fun y _ => (⟨y.val / g', Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_div_cancel' hg'_dvd]; exact y.val_lt)⟩ : Fin k)) ?_ ?_ ?_).trans (Fintype.card_fin k)
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        have hd1 : g' ∣ y₁.val := (Finset.mem_filter.mp hy₁).2
        have hd2 : g' ∣ y₂.val := (Finset.mem_filter.mp hy₂).2
        have hq : y₁.val / g' = y₂.val / g' := congrArg Fin.val heq
        have hv : y₁.val = y₂.val := by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq]
        rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, hv]
      · intro j _
        have hlt : j.val * g' < (N : ℕ) := by
          calc j.val * g' < k * g' := Nat.mul_lt_mul_of_pos_right j.isLt hg'_pos
            _ = (N : ℕ) := Nat.div_mul_cancel hg'_dvd
        refine ⟨((j.val * g' : ℕ) : ZMod (N : ℕ)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_left _ _⟩, ?_⟩
        apply Fin.ext
        change (((j.val * g' : ℕ) : ZMod (N : ℕ))).val / g' = j.val
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hg'_pos]
    let kerCard : ℕ := (Finset.univ.filter fun xy : ZMod M × ZMod M => φ xy = 0).card
    have hker_mul : k * kerCard = M ^ 2 := by
      have hpart : (Finset.univ : Finset (ZMod M × ZMod M)).card =
          ∑ y ∈ imgFin, (Finset.univ.filter fun xy : ZMod M × ZMod M => φ xy = y).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext xy
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, imgFin]
          exact ⟨φ xy, (hrange (φ xy)).mp ⟨xy, rfl⟩, rfl⟩
        · intro y₁ _ y₂ _ hne
          exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
      have hsum_c : ∑ y ∈ imgFin, (Finset.univ.filter fun xy : ZMod M × ZMod M => φ xy = y).card =
          imgFin.card * kerCard := by
        rw [Finset.sum_congr rfl (fun y hy => hfib_card y ((hrange y).mpr (Finset.mem_filter.mp hy).2)),
          Finset.sum_const, smul_eq_mul]
      rw [hsum_c, himg_card] at hpart
      simpa [Fintype.card_prod, ZMod.card, sq] using hpart.symm
    have hsum_fib : ∑ xy : ZMod M × ZMod M, B2Mod N (φ xy) =
        (kerCard : ℝ) * ∑ y ∈ imgFin, B2Mod N y := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (s := Finset.univ) (t := imgFin)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        have hcon : ∀ xy ∈ Finset.univ.filter (fun xy : ZMod M × ZMod M => φ xy = y),
            B2Mod N (φ xy) = B2Mod N y := fun xy hxy => by rw [(Finset.mem_filter.mp hxy).2]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul,
          hfib_card y ((hrange y).mpr (Finset.mem_filter.mp hy).2)]
      · intro xy _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrange (φ xy)).mp ⟨xy, rfl⟩⟩
    have hsum_img : ∑ y ∈ imgFin, B2Mod N y = 1 / (6 * (k : ℝ)) := by
      rw [← sum_B2_range k hk_pos]
      refine Finset.sum_bij (fun y _ => y.val / g') ?_ ?_ ?_ ?_
      · intro y _
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hg'_dvd]; exact y.val_lt))
      · intro y₁ hy₁ y₂ hy₂ hq
        have hd1 : g' ∣ y₁.val := (Finset.mem_filter.mp hy₁).2
        have hd2 : g' ∣ y₂.val := (Finset.mem_filter.mp hy₂).2
        have hv : y₁.val = y₂.val := by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq]
        rw [← ZMod.natCast_zmod_val y₁, ← ZMod.natCast_zmod_val y₂, hv]
      · intro j hj
        have hlt : j * g' < (N : ℕ) := by
          calc j * g' < k * g' := Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) hg'_pos
            _ = (N : ℕ) := Nat.div_mul_cancel hg'_dvd
        exact ⟨((j * g' : ℕ) : ZMod (N : ℕ)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_left _ _⟩,
          by rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hg'_pos]⟩
      · intro y hy
        unfold B2Mod
        congr 1
        have hdy : g' ∣ y.val := (Finset.mem_filter.mp hy).2
        have hy_eq : (y.val : ℝ) = ((y.val / g' : ℕ) : ℝ) * (g' : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hdy).symm
        have hN_eq : (N : ℝ) = (k : ℝ) * (g' : ℝ) := by
          exact_mod_cast (Nat.div_mul_cancel hg'_dvd).symm
        have hg'_ne : (g' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg'_pos.ne'
        rw [hy_eq, hN_eq]
        field_simp [hg'_ne]
    rw [hsum_fib, hsum_img]
    -- Algebra: `kerCard = M^2 / k`, `k = m / gcd(m, d)`, `M = N / d`!
    have hk_eq : k * Nat.gcd m d = m := by
      -- `g' = gcd(d * gcd(a₀, a₁), N)` and `g_a = gcd(gcd(a₀, a₁), N)`, `m = N / g_a`
      -- Note `g' = g_a * gcd(d, m)`!
      have hg'_fact : g' = g_a * Nat.gcd m d := by
        have hN_eq : (N : ℕ) = g_a * m := (Nat.mul_div_cancel' hga_dvd).symm
        have hga_dvd_a : g_a ∣ Nat.gcd (a 0).val (a 1).val := Nat.gcd_dvd_left _ _
        have hcop_am : Nat.Coprime (Nat.gcd (a 0).val (a 1).val / g_a) m :=
          Nat.coprime_div_gcd_div_gcd hga_pos
        have ha_eq : Nat.gcd (a 0).val (a 1).val = g_a * (Nat.gcd (a 0).val (a 1).val / g_a) :=
          (Nat.mul_div_cancel' hga_dvd_a).symm
        have hstep : g' = Nat.gcd (g_a * (d * (Nat.gcd (a 0).val (a 1).val / g_a))) (g_a * m) := by
          have hlhs : d * Nat.gcd (a 0).val (a 1).val = g_a * (d * (Nat.gcd (a 0).val (a 1).val / g_a)) := by
            conv_lhs => rw [ha_eq]
            ring
          exact congrArg₂ Nat.gcd hlhs hN_eq
        rw [hstep, Nat.gcd_mul_left]
        congr 1
        rw [mul_comm d]
        exact (hcop_am.gcd_mul_left_cancel d).trans (Nat.gcd_comm d m)
      have hmul : g_a * (k * Nat.gcd m d) = g_a * m := by
        calc
          g_a * (k * Nat.gcd m d) = k * (g_a * Nat.gcd m d) := by ring
          _ = k * g' := by rw [← hg'_fact]
          _ = (N : ℕ) := Nat.div_mul_cancel hg'_dvd
          _ = g_a * m := (Nat.mul_div_cancel' hga_dvd).symm
      exact Nat.eq_of_mul_eq_mul_left hga_pos hmul
    have hkerR : (kerCard : ℝ) * (k : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast (mul_comm k kerCard ▸ hker_mul)
    have hMR : (M : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdN
    have hkR : (k : ℝ) * (Nat.gcd m d : ℝ) = (m : ℝ) := by exact_mod_cast hk_eq
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hker_eq : (kerCard : ℝ) = (M : ℝ) ^ 2 / (k : ℝ) := eq_div_of_mul_eq hk0 hkerR
    have hM_eq : (M : ℝ) = (N : ℝ) / (d : ℝ) := eq_div_of_mul_eq hd0 hMR
    rw [hker_eq, hM_eq]
    have hgcd_eq : (Nat.gcd m d : ℝ) = (m : ℝ) / (k : ℝ) :=
      eq_div_of_mul_eq hk0 (by linarith)
    rw [hgcd_eq]
    field_simp [hk0, hd0, hm0]
  -- Now simplify `∑_{d ∣ N} μ(d) * S(d)` by pairing `d` with `p * d` for a prime `p ∣ m`!
  have hsum_rew : ∑ d ∈ (N : ℕ).divisors, ∑ v : Fin 2 → ZMod (N : ℕ),
        (if d ∣ (v 0).val ∧ d ∣ (v 1).val then (μ d : ℝ) * B2Mod N (a 0 * v 0 + a 1 * v 1) else 0) =
      ((N : ℝ) ^ 2 / (6 * (m : ℝ) ^ 2)) *
        ∑ d ∈ (N : ℕ).divisors, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have h1 : (∑ v : Fin 2 → ZMod (N : ℕ),
        if d ∣ (v 0).val ∧ d ∣ (v 1).val then (μ d : ℝ) * B2Mod N (a 0 * v 0 + a 1 * v 1) else 0) =
        (μ d : ℝ) * ∑ v : Fin 2 → ZMod (N : ℕ),
          if d ∣ (v 0).val ∧ d ∣ (v 1).val then B2Mod N (a 0 * v 0 + a 1 * v 1) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
    rw [h1, hinner d hd]; ring
  rw [hsum_rew]
  suffices hzero : ∑ d ∈ (N : ℕ).divisors, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 = 0 by
    rw [hzero, mul_zero]
  -- Pick a prime `p ∣ m` (hence `p ∣ N`); pair `d` (`p ∤ d`, squarefree) with `p * d`!
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpN : p ∣ (N : ℕ) := hpm.trans (Nat.div_dvd_of_dvd hga_dvd)
  let Ssf := (N : ℕ).divisors.filter Squarefree
  have hsf_eq : ∑ d ∈ (N : ℕ).divisors, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 =
      ∑ d ∈ Ssf, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun d _ hns => ?_)
    have hnsf : ¬ Squarefree d := fun h => hns (Finset.mem_filter.mpr ⟨‹_›, h⟩)
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
  rw [hsf_eq]
  let S0 := Ssf.filter (fun d => ¬ p ∣ d)
  let S1 := Ssf.filter (fun d => p ∣ d)
  have hpart : ∑ d ∈ Ssf, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 =
      (∑ d ∈ S0, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2) +
      (∑ d ∈ S1, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Ssf (fun d => p ∣ d), add_comm]
  rw [hpart]
  have hbij : ∑ d ∈ S1, (μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2 =
      ∑ d ∈ S0, -((μ d : ℝ) * ((Nat.gcd m d : ℝ) / (d : ℝ)) ^ 2) := by
    refine Finset.sum_bij (fun d _ => d / p) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdsf, hpd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdN, hsf⟩ := Finset.mem_filter.mp hdsf
      have hd_eq : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
      have hndvd : ¬ p ∣ d / p := by
        intro h2
        have hp2 : p * p ∣ d := hd_eq ▸ Nat.mul_dvd_mul_left p h2
        exact hp.not_isUnit (hsf p hp2)
      have hsf' : Squarefree (d / p) := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hpd).trans (Nat.dvd_of_mem_divisors hdN), N.ne_zero⟩,
          hsf'⟩, hndvd⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : p ∣ d₁ := (Finset.mem_filter.mp hd₁).2
      have h2 : p ∣ d₂ := (Finset.mem_filter.mp hd₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro d hd
      obtain ⟨hdsf, hndvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdN, hsf⟩ := Finset.mem_filter.mp hdsf
      have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
      have hpdN : p * d ∣ (N : ℕ) := hcop.mul_dvd_of_dvd_of_dvd hpN (Nat.dvd_of_mem_divisors hdN)
      have hsf_pd : Squarefree (p * d) := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf⟩
      refine ⟨p * d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hpdN, N.ne_zero⟩, hsf_pd⟩, dvd_mul_right p d⟩,
        Nat.mul_div_cancel_left d hp.pos⟩
    · intro d hd
      obtain ⟨hdsf, hpd⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hsf⟩ := Finset.mem_filter.mp hdsf
      let d' := d / p
      have hd_eq : d = p * d' := (Nat.mul_div_cancel' hpd).symm
      have hndvd : ¬ p ∣ d' := by
        intro h2; exact hp.not_isUnit (hsf p (hd_eq ▸ Nat.mul_dvd_mul_left p h2))
      have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hndvd
      have hsf' : Squarefree d' := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
      have hμ : (μ d : ℝ) = -(μ d' : ℝ) := by
        rw [hd_eq, ArithmeticFunction.moebius_apply_of_squarefree (hd_eq ▸ hsf),
          ArithmeticFunction.moebius_apply_of_squarefree hsf']
        have hd'0 : d' ≠ 0 := fun h => by rw [h, mul_zero] at hd_eq; exact hsf.ne_zero hd_eq
        have hcard : ArithmeticFunction.cardFactors (p * d') = ArithmeticFunction.cardFactors d' + 1 := by
          rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hd'0,
            ArithmeticFunction.cardFactors_apply_prime hp, add_comm]
        rw [hcard, pow_succ]
        push_cast; ring
      have hgcd_eq : Nat.gcd m d = p * Nat.gcd m d' := by
        obtain ⟨m', hm'⟩ := hpm
        rw [hm', hd_eq, Nat.gcd_mul_left]
        congr 1
        exact (hcop.gcd_mul_left_cancel m').symm
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hd'0 : d' ≠ 0 := fun h => by rw [h, mul_zero] at hd_eq; exact hsf.ne_zero hd_eq
      have hd'ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd'0
      conv_lhs => rw [hμ, hgcd_eq, hd_eq]
      change -(μ d' : ℝ) * (((p * Nat.gcd m d' : ℕ) : ℝ) / ((p * d' : ℕ) : ℝ)) ^ 2 =
        -((μ d' : ℝ) * ((Nat.gcd m d' : ℝ) / (d' : ℝ)) ^ 2)
      push_cast
      field_simp [hpne, hd'ne]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Finite geometric sum orthogonality on `ZMod N`. -/
private lemma sum_cexp_zmod (N : ℕ+) (k : ZMod (N : ℕ)) :
    ∑ r : ZMod (N : ℕ), cexp (2 * π * I * ((k * r).val : ℂ) / (N : ℂ)) =
      if k = 0 then (N : ℂ) else 0 := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hterm : ∀ r : ZMod (N : ℕ),
      cexp (2 * π * I * ((k * r).val : ℂ) / (N : ℂ)) =
        cexp (2 * π * I * (k.val : ℂ) / (N : ℂ)) ^ r.val := by
    intro r
    rw [← Complex.exp_nat_mul]
    have hmod : ((k * r).val : ℤ) ≡ (k.val * r.val : ℤ) [ZMOD (N : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have heq : 2 * π * I * ((k * r).val : ℂ) / (N : ℂ) =
        (r.val : ℂ) * (2 * π * I * (k.val : ℂ) / (N : ℂ)) + (t : ℂ) * (2 * π * I) := by
      have htc : ((k * r).val : ℂ) = (k.val : ℂ) * (r.val : ℂ) + (N : ℂ) * (t : ℂ) := by
        exact_mod_cast (by linarith : ((k * r).val : ℤ) = (k.val : ℤ) * (r.val : ℤ) + (N : ℕ) * t)
      rw [htc]; field_simp [hN]
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  let ζ : ℂ := cexp (2 * π * I * (k.val : ℂ) / (N : ℂ))
  have hsum_range : ∑ r : ZMod (N : ℕ), ζ ^ r.val = ∑ j ∈ Finset.range (N : ℕ), ζ ^ j := by
    refine Finset.sum_bij (fun r _ => r.val) (fun r _ => Finset.mem_range.mpr r.val_lt)
      (fun r₁ _ r₂ _ h => by rw [← ZMod.natCast_zmod_val r₁, ← ZMod.natCast_zmod_val r₂, h])
      (fun j hj => ⟨(j : ZMod (N : ℕ)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun _ _ => rfl)
  rw [hsum_range]
  split_ifs with hk0
  · subst hk0
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkN : (k.val : ℂ) = (m : ℂ) * (N : ℂ) := by
        apply mul_left_cancel₀ hpi
        have : 2 * π * I * (k.val : ℂ) = (m : ℂ) * (2 * π * I) * (N : ℂ) := by
          have := congrArg (· * (N : ℂ)) hm
          field_simp [hN] at this ⊢
          linear_combination this
        linear_combination this
      have hkZ : (k.val : ℤ) = m * (N : ℕ) := by exact_mod_cast hkN
      have hdvd : (N : ℕ) ∣ k.val := Int.natCast_dvd_natCast.mp ⟨m, by linarith⟩
      exact hk0 ((ZMod.val_eq_zero k).mp (Nat.eq_zero_of_dvd_of_lt hdvd k.val_lt))
    have hζN : ζ ^ (N : ℕ) = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have : (N : ℂ) * (2 * π * I * (k.val : ℂ) / (N : ℂ)) = ((k.val : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; field_simp [hN]
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I _
    have hgeom := geom_sum_mul ζ (N : ℕ)
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

/-- Elementary telescoping lower bound: `∑' n : ℕ, 1 / (n + 2)^2 ≤ 3 / 4 < 1`. -/
private lemma tsum_inv_sq_from_two_lt_one :
    ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 < 1 := by
  have hsum_tele : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have hsum_sq : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    refine hsum_tele.summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne']
    have hnum : 1 * ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * 1 = 1 := by push_cast; ring
    rw [hnum]
    exact one_div_le_one_div_of_le (mul_pos h1 h2) (by push_cast; nlinarith)
  have hsplit := Summable.tsum_eq_zero_add hsum_sq
  have htele2 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / ((n + 3 : ℕ) : ℝ)) (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / ((n + 3 : ℕ) : ℝ)) =
          1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => norm_num
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact hbase.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h1 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ n + 3)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have htail_le : ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℕ) : ℝ) ^ 2 ≤
      ∑' n : ℕ, ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 / ((n + 3 : ℕ) : ℝ)) := by
    refine Summable.tsum_le_tsum (fun n => ?_) ((summable_nat_add_iff 1).mpr hsum_sq) htele2.summable
    have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne']
    have hnum : 1 * ((n + 3 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ) * 1 = 1 := by push_cast; ring
    rw [hnum]
    exact one_div_le_one_div_of_le (mul_pos h1 h2) (by push_cast; nlinarith)
  rw [htele2.tsum_eq] at htail_le
  rw [hsplit]
  norm_num at htail_le ⊢
  linarith

private lemma dirichlet_norm_le_one {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (x : ZMod M) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    let k : ℕ := Fintype.card (ZMod M)ˣ
    have hk_ne : k ≠ 0 := Fintype.card_ne_zero
    have hpow : (χ u.val) ^ k = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val]
      have hcard : u ^ k = 1 := pow_card_eq_one
      rw [hcard, Units.val_one, map_one]
    have hnorm : ‖χ u.val‖ ^ k = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have h1 : ‖χ u.val‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : ‖χ u.val‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg _) hlt hk_ne
        linarith
      · have hgt1 : 1 < ‖χ u.val‖ ^ k := one_lt_pow₀ hgt hk_ne
        linarith
    exact le_of_eq h1
  · rw [χ.map_nonunit hx, norm_zero]; exact zero_le_one

private lemma tsum_int_split {f : ℤ → ℂ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  let e : (Unit ⊕ (ℕ ⊕ ℕ)) ≃ ℤ :=
    { toFun := Sum.elim (fun _ => 0) (Sum.elim (fun n => ((n + 1 : ℕ) : ℤ)) (fun n => -((n + 1 : ℕ) : ℤ)))
      invFun := fun m =>
        if m = 0 then Sum.inl ()
        else if 0 < m then Sum.inr (Sum.inl (m.toNat - 1))
        else Sum.inr (Sum.inr ((-m).toNat - 1))
      left_inv := by
        rintro (⟨⟩ | (n | n))
        · simp
        · simp only [Sum.elim_inr, Sum.elim_inl, Nat.cast_add, Nat.cast_one]
          rw [if_neg (by omega), if_pos (by omega)]
          have : (((n : ℤ) + 1).toNat - 1) = n := by omega
          rw [this]
        · simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one]
          rw [if_neg (by omega), if_neg (by omega)]
          have : ((-(-((n : ℤ) + 1))).toNat - 1) = n := by omega
          rw [this]
      right_inv := by
        intro m
        by_cases hm0 : m = 0
        · simp [hm0]
        · by_cases hmpos : 0 < m
          · simp only [if_neg hm0, if_pos hmpos, Sum.elim_inr, Sum.elim_inl]
            omega
          · simp only [if_neg hm0, if_neg hmpos, Sum.elim_inr]
            omega }
  rw [← e.tsum_eq]
  have hfe : Summable (f ∘ e) := (e.summable_iff).mpr hf
  have h1 : Summable (fun x : Unit => f (e (Sum.inl x))) := hfe.comp_injective Sum.inl_injective
  have h2 : Summable (fun x : ℕ ⊕ ℕ => f (e (Sum.inr x))) := hfe.comp_injective Sum.inr_injective
  have h3 : Summable (fun n : ℕ => f (e (Sum.inr (Sum.inl n)))) := h2.comp_injective Sum.inl_injective
  have h4 : Summable (fun n : ℕ => f (e (Sum.inr (Sum.inr n)))) := h2.comp_injective Sum.inr_injective
  have hsum1 : ∑' x : Unit ⊕ (ℕ ⊕ ℕ), f (e x) =
      (∑' x : Unit, f (e (Sum.inl x))) + ∑' x : ℕ ⊕ ℕ, f (e (Sum.inr x)) :=
    Summable.tsum_sum h1 h2
  have hsum2 : ∑' x : ℕ ⊕ ℕ, f (e (Sum.inr x)) =
      (∑' n : ℕ, f (e (Sum.inr (Sum.inl n)))) + ∑' n : ℕ, f (e (Sum.inr (Sum.inr n))) :=
    Summable.tsum_sum h3 h4
  have hunit : (∑' x : Unit, f (e (Sum.inl x))) = f 0 := by
    rw [tsum_fintype]; simp [e]
  rw [hsum1, hsum2, hunit, ← add_assoc]
  rfl

private lemma tsum_nat_shift1 (f : ℕ → ℂ) (hf : Summable f) :
    ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) :=
  Summable.tsum_eq_zero_add hf

private lemma tsum_nat_shift2 (f : ℕ → ℂ) (hf : Summable f) :
    ∑' n : ℕ, f n = f 0 + f 1 + ∑' n : ℕ, f (n + 2) := by
  rw [tsum_nat_shift1 f hf, tsum_nat_shift1 (fun n => f (n + 1)) ((summable_nat_add_iff 1).mpr hf),
    add_assoc]

/-- Nonvanishing of `L(2, χ)` for any Dirichlet character `χ : DirichletCharacter ℂ M`. -/
private lemma L2_ne_zero {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else χ (n : ZMod M) / ((n : ℂ) ^ 2)) ≠ 0 := by
  let F : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else χ (n : ZMod M) / ((n : ℂ) ^ 2)
  change ∑' n : ℕ, F n ≠ 0
  have hsum_norm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (n : ℝ) ^ 2) := by
    have h2 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    refine h2.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
  have hχ_norm : ∀ x : ZMod M, ‖χ x‖ ≤ 1 := dirichlet_norm_le_one χ
  have hsum : Summable F := by
    refine hsum_norm.of_norm_bounded (fun n => ?_)
    dsimp only [F]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hχ_norm _) (by positivity)
  have hF0 : F 0 = 0 := if_pos rfl
  have hF1 : F 1 = 1 := by simp [F]
  have hsplit : ∑' n : ℕ, F n = 1 + ∑' n : ℕ, F (n + 2) := by
    rw [tsum_nat_shift2 F hsum, hF0, hF1, zero_add]
  intro h0
  rw [hsplit] at h0
  have hnorm1 : (1 : ℝ) = ‖∑' n : ℕ, F (n + 2)‖ := by
    have hneg : (∑' n : ℕ, F (n + 2)) = -1 := by linear_combination h0
    rw [hneg, norm_neg, norm_one]
  have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hbd : ∀ n : ℕ, ‖F (n + 2)‖ ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hne : n + 2 ≠ 0 := Nat.succ_ne_zero _
    dsimp only [F]
    rw [if_neg hne, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hχ_norm _) (by positivity)
  have hF2_sum : Summable (fun n : ℕ => ‖F (n + 2)‖) := (hsum2.of_norm_bounded hbd).norm
  have hle : ‖∑' n : ℕ, F (n + 2)‖ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
    (norm_tsum_le_tsum_norm hF2_sum).trans (Summable.tsum_le_tsum hbd hF2_sum hsum2)
  have hlt := tsum_inv_sq_from_two_lt_one
  linarith

/-- Fourier series of `B2Mod N r` via Mathlib's `hasSum_one_div_nat_pow_mul_cos`. -/
private lemma B2Mod_eq_tsum_int (N : ℕ+) (r : ZMod (N : ℕ)) :
    (B2Mod N r : ℂ) = (1 / (2 * (π : ℂ) ^ 2)) *
      ∑' m : ℤ, if m = 0 then (0 : ℂ) else
        (1 / (m : ℂ) ^ 2) * cexp (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)) := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have hx : (r.val : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
     (div_le_one hNpos).mpr (by exact_mod_cast r.val_lt.le)⟩
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hB2_eval : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval ((r.val : ℝ) / (N : ℝ)) =
      B2Mod N r := by
    rw [Polynomial.eval_map]
    simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval₂_add,
      Polynomial.eval₂_monomial]
    rw [Finset.sum_range_zero, Polynomial.eval₂_zero, zero_add,
      bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
      _root_.bernoulli_one,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    simp only [Nat.choose, eq_ratCast, Rat.cast_one, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_mul, B2Mod, B2]
    ring
  rw [show 2 * 1 = 2 by norm_num, hB2_eval] at hcos
  have hcoeff : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ 2 / 2 / (2 : ℕ).factorial = π ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hcoeff] at hcos
  have hcosC : HasSum (fun n : ℕ => (1 / (n : ℂ) ^ 2) *
      ((cexp (2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ)) +
        cexp (-2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ))) / 2))
      ((π : ℂ) ^ 2 * (B2Mod N r : ℂ)) := by
    have h1 := Complex.ofRealCLM.hasSum hcos
    have hval : Complex.ofRealCLM (π ^ 2 * B2Mod N r) = (π : ℂ) ^ 2 * (B2Mod N r : ℂ) := by
      simp [Complex.ofRealCLM_apply]
    rw [hval] at h1
    refine h1.congr_fun (fun n => ?_)
    simp only [Complex.ofRealCLM_apply, ofReal_mul, ofReal_div, ofReal_one, ofReal_pow,
      ofReal_natCast, ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have ha : (2 : ℂ) * π * (n : ℂ) * ((r.val : ℂ) / (N : ℂ)) * I =
        2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ) := by ring
    have hb : -((2 : ℂ) * π * (n : ℂ) * ((r.val : ℂ) / (N : ℂ))) * I =
        -2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ) := by ring
    rw [ha, hb]
  have hsum_int : Summable (fun m : ℤ => if m = 0 then (0 : ℂ) else
      (1 / (m : ℂ) ^ 2) * cexp (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ))) := by
    have hbase : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (1 : ℝ) / (m : ℝ) ^ 2) := by
      have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      apply Summable.of_nat_of_neg
      · exact hnat.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
      · exact hnat.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
    refine hbase.of_norm_bounded (fun m => ?_)
    by_cases hm : m = 0
    · simp [hm]
    · simp only [if_neg hm, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_intCast,
        Complex.norm_exp]
      have hre : (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)).re = 0 := by
        have : 2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ) =
            ((2 * π * (m : ℝ) * (r.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.mul_I_re, ofReal_im, neg_zero]
      rw [hre, Real.exp_zero, mul_one, sq_abs]
  -- Pair `+n` and `-n` in the `ℤ`-sum to match `2 * π^2 * B2Mod N r`
  have htsum_eq : (∑' m : ℤ, if m = 0 then (0 : ℂ) else
        (1 / (m : ℂ) ^ 2) * cexp (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ))) =
      2 * (π : ℂ) ^ 2 * (B2Mod N r : ℂ) := by
    have hsplit_z : (∑' m : ℤ, if m = 0 then (0 : ℂ) else
          (1 / (m : ℂ) ^ 2) * cexp (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ))) =
        ∑' n : ℕ, (if n = 0 then (0 : ℂ) else
          (1 / (n : ℂ) ^ 2) * (cexp (2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ)) +
            cexp (-2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ)))) := by
      let fint : ℤ → ℂ := fun m => if m = 0 then (0 : ℂ) else
        (1 / (m : ℂ) ^ 2) * cexp (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ))
      change ∑' m : ℤ, fint m = _
      rw [tsum_int_split (f := fint) hsum_int]
      have hf0 : fint 0 = 0 := if_pos rfl
      rw [hf0, zero_add]
      let fpos : ℕ → ℂ := fun n =>
        (1 / ((n + 1 : ℕ) : ℂ) ^ 2) * cexp (2 * π * I * ((n + 1 : ℕ) : ℂ) * (r.val : ℂ) / (N : ℂ))
      let fneg : ℕ → ℂ := fun n =>
        (1 / ((n + 1 : ℕ) : ℂ) ^ 2) * cexp (-2 * π * I * ((n + 1 : ℕ) : ℂ) * (r.val : ℂ) / (N : ℂ))
      have hpos_eq : (fun n : ℕ => fint ((n + 1 : ℕ) : ℤ)) = fpos := by
        funext n
        dsimp only [fint, fpos]
        rw [if_neg (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n)), Int.cast_natCast]
      have hneg_eq : (fun n : ℕ => fint (-((n + 1 : ℕ) : ℤ))) = fneg := by
        funext n
        dsimp only [fint, fneg]
        rw [if_neg (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n))),
          Int.cast_neg, Int.cast_natCast, neg_sq]
        congr 2; ring
      have hpos_s : Summable fpos :=
        (hsum_int.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)))).congr
          (fun n => congrFun hpos_eq n)
      have hneg_s : Summable fneg :=
        (hsum_int.comp_injective (fun a b h => by dsimp only at h; omega : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)))).congr
          (fun n => congrFun hneg_eq n)
      rw [hpos_eq, hneg_eq, ← hpos_s.tsum_add hneg_s]
      let frhs : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else
        (1 / (n : ℂ) ^ 2) * (cexp (2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ)) +
          cexp (-2 * π * I * (n : ℂ) * (r.val : ℂ) / (N : ℂ)))
      have hsum_rhs : Summable frhs := by
        refine (hcosC.summable.mul_left 2).congr (fun n => ?_)
        dsimp only [frhs]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [if_neg hn]; ring
      change ∑' n : ℕ, (fpos n + fneg n) = ∑' n : ℕ, frhs n
      rw [tsum_nat_shift1 frhs hsum_rhs, show frhs 0 = 0 from if_pos rfl, zero_add]
      refine tsum_congr (fun n => ?_)
      dsimp only [fpos, fneg, frhs]
      rw [if_neg (Nat.succ_ne_zero n)]
      ring
    rw [hsplit_z]
    have h2cos := (hcosC.mul_left 2).tsum_eq
    conv_rhs => rw [mul_assoc, ← h2cos]
    refine tsum_congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]; ring
  rw [htsum_eq]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Convolution of level-`M` Hurwitz zeta sums with an even Dirichlet character gives `L(2, χ⁻¹)`. -/
private lemma dirichlet_sum_CM_eq_L2 (N : ℕ+) {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (heven_χ : χ (-1) = 1)
    (hsum_m : Summable (fun m : ℤ => if m = 0 then (0 : ℂ) else (1 / (m : ℂ) ^ 2))) :
    ∑ r : (ZMod M)ˣ,
      (((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
        ∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod M) = r.val then (1 / (m : ℂ) ^ 2) else 0) * χ⁻¹ r.val =
      ((N : ℂ) / (π : ℂ) ^ 2) *
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else χ⁻¹ (n : ZMod M) / ((n : ℂ) ^ 2) := by
  have hsumm : ∀ r ∈ (Finset.univ : Finset (ZMod M)ˣ),
      Summable (fun m : ℤ => if m ≠ 0 ∧ (m : ZMod M) = r.val then
        (1 / (m : ℂ) ^ 2) * χ⁻¹ r.val else 0) := by
    intro r _
    refine (hsum_m.norm.mul_right ‖χ⁻¹ r.val‖).of_norm_bounded (fun m => ?_)
    by_cases hc : m ≠ 0 ∧ (m : ZMod M) = r.val
    · simp [hc]
    · simp [hc]
  have hstep1 : ∑ r : (ZMod M)ˣ,
        (((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
          ∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod M) = r.val then (1 / (m : ℂ) ^ 2) else 0) * χ⁻¹ r.val =
      ((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
        ∑' m : ℤ, if m = 0 then (0 : ℂ) else χ⁻¹ (m : ZMod M) / ((m : ℂ) ^ 2) := by
    have hrew : ∀ r : (ZMod M)ˣ,
        ((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
          (∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod M) = r.val then (1 / (m : ℂ) ^ 2) else 0) *
          χ⁻¹ r.val =
        ((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
          ∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod M) = r.val then
            (1 / (m : ℂ) ^ 2) * χ⁻¹ r.val else 0 := by
      intro r; rw [mul_assoc, ← tsum_mul_right]; congr 1; refine tsum_congr (fun m => ?_); split_ifs <;> simp
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [← Summable.tsum_finsetSum hsumm]
    refine tsum_congr (fun m => ?_)
    by_cases hm : m = 0
    · simp [hm]
    · simp only [ne_eq, hm, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hu : IsUnit (m : ZMod M)
      · rw [Finset.sum_eq_single hu.unit]
        · simp [div_eq_mul_inv, mul_comm]
        · intro r _ hne
          rw [if_neg (fun heq => hne (Units.ext heq.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [χ⁻¹.map_nonunit hu, zero_div]
        refine Finset.sum_eq_zero (fun r _ => ?_)
        rw [if_neg (fun heq => hu ⟨r, heq.symm⟩)]
  rw [hstep1]
  have hsum_χ : Summable (fun m : ℤ => if m = 0 then (0 : ℂ) else χ⁻¹ (m : ZMod M) / ((m : ℂ) ^ 2)) := by
    refine hsum_m.norm.of_norm_bounded (fun m => ?_)
    by_cases hm : m = 0
    · simp [hm]
    · simp only [if_neg hm, norm_div, norm_pow, Complex.norm_intCast, norm_one]
      exact div_le_div_of_nonneg_right (dirichlet_norm_le_one χ⁻¹ _) (by positivity)
  have heven_inv : χ⁻¹ (-1) = 1 := by
    rw [MulChar.inv_apply, show (-1 : ZMod M) = ((-1 : (ZMod M)ˣ) : ZMod M) by simp,
      Ring.inverse_unit (-1 : (ZMod M)ˣ)]
    simpa using heven_χ
  have hpair : (∑' m : ℤ, if m = 0 then (0 : ℂ) else χ⁻¹ (m : ZMod M) / ((m : ℂ) ^ 2)) =
      2 * ∑' n : ℕ, if n = 0 then (0 : ℂ) else χ⁻¹ (n : ZMod M) / ((n : ℂ) ^ 2) := by
    let fχ : ℤ → ℂ := fun m => if m = 0 then (0 : ℂ) else χ⁻¹ (m : ZMod M) / ((m : ℂ) ^ 2)
    change ∑' m : ℤ, fχ m = _
    rw [tsum_int_split (f := fχ) hsum_χ, show fχ 0 = 0 from if_pos rfl, zero_add]
    have hneg_eq : ∀ n : ℕ, fχ (-((n + 1 : ℕ) : ℤ)) = fχ ((n + 1 : ℕ) : ℤ) := by
      intro n
      dsimp only [fχ]
      have hnz : ((n + 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hnz' : -((n + 1 : ℕ) : ℤ) ≠ 0 := neg_ne_zero.mpr hnz
      rw [if_neg hnz', if_neg hnz, Int.cast_neg, Int.cast_neg, Int.cast_natCast,
        Int.cast_natCast, neg_sq]
      congr 1
      rw [show -(↑(n + 1 : ℕ) : ZMod M) = (-1 : ZMod M) * (↑(n + 1 : ℕ) : ZMod M) by ring,
        map_mul, heven_inv, one_mul]
    rw [tsum_congr hneg_eq, ← two_mul]
    congr 1
    let gχ : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else χ⁻¹ (n : ZMod M) / ((n : ℂ) ^ 2)
    change ∑' n : ℕ, fχ ((n + 1 : ℕ) : ℤ) = ∑' n : ℕ, gχ n
    have hsum_nat : Summable gχ :=
      (hsum_χ.comp_injective Int.ofNat_injective).congr (fun n => by
        dsimp only [gχ, Function.comp_apply]
        by_cases hn : n = 0
        · simp [hn]
        · rw [Int.ofNat_eq_natCast, if_neg (Int.natCast_ne_zero.mpr hn), if_neg hn,
            Int.cast_natCast, Int.cast_natCast])
    rw [tsum_nat_shift1 gχ hsum_nat, show gχ 0 = 0 from if_pos rfl, zero_add]
    refine tsum_congr (fun n => ?_)
    dsimp only [fχ, gχ]
    rw [if_neg (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero n)), if_neg (Nat.succ_ne_zero n),
      Int.cast_natCast, Int.cast_natCast]
  rw [hpair]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Core kernel vanishing theorem: any even `g : (Fin 2 → ZMod N) → ℂ` with `∑ g = 0`
orthogonal to `v ↦ B₂((a · v).val / N)` for all `a ≠ 0` vanishes identically. -/
private lemma kernel_zero_of_sum_B2_zero (N : ℕ+)
    (g : (Fin 2 → ZMod (N : ℕ)) → ℂ)
    (heven : ∀ v, g (-v) = g v)
    (hsum0 : ∑ v : Fin 2 → ZMod (N : ℕ), g v = 0)
    (horth : ∀ a : Fin 2 → ZMod (N : ℕ), a ≠ 0 →
      ∑ v : Fin 2 → ZMod (N : ℕ), g v * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) = 0) :
    ∀ v, g v = 0 := by
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  let ψ : ZMod (N : ℕ) → ℂ := fun x => cexp (2 * π * I * (x.val : ℂ) / (N : ℂ))
  have hψ_add : ∀ x y : ZMod (N : ℕ), ψ (x + y) = ψ x * ψ y := by
    intro x y
    dsimp only [ψ]; rw [← Complex.exp_add]
    have hmod : ((x + y).val : ℤ) ≡ (x.val + y.val : ℤ) [ZMOD (N : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have heq : 2 * π * I * ((x + y).val : ℂ) / (N : ℂ) =
        (2 * π * I * (x.val : ℂ) / (N : ℂ) + 2 * π * I * (y.val : ℂ) / (N : ℂ)) +
        (t : ℂ) * (2 * π * I) := by
      have htc : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) + (N : ℂ) * (t : ℂ) := by
        exact_mod_cast (by linarith : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) + (N : ℕ) * t)
      rw [htc]; field_simp [hN]
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hψ_int : ∀ (m : ℤ) (r : ZMod (N : ℕ)),
      cexp (2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)) = ψ ((m : ZMod (N : ℕ)) * r) := by
    intro m r
    dsimp only [ψ]
    have hmod : (((m : ZMod (N : ℕ)) * r).val : ℤ) ≡ m * (r.val : ℤ) [ZMOD (N : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have heq : 2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ) =
        2 * π * I * (((m : ZMod (N : ℕ)) * r).val : ℂ) / (N : ℂ) + (t : ℂ) * (2 * π * I) := by
      have htc : (m : ℂ) * (r.val : ℂ) = (((m : ZMod (N : ℕ)) * r).val : ℂ) + (N : ℂ) * (t : ℂ) := by
        exact_mod_cast (by linarith : m * (r.val : ℤ) = (((m : ZMod (N : ℕ)) * r).val : ℤ) + (N : ℕ) * t)
      rw [show 2 * π * I * (m : ℂ) * (r.val : ℂ) / (N : ℂ) =
        2 * π * I * ((m : ℂ) * (r.val : ℂ)) / (N : ℂ) by ring, htc]
      field_simp [hN]
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Define 2D finite Fourier transform `gHat a = ∑ v, g v * ψ (a · v)`
  let gHat : (Fin 2 → ZMod (N : ℕ)) → ℂ := fun a =>
    ∑ v : Fin 2 → ZMod (N : ℕ), g v * ψ (a 0 * v 0 + a 1 * v 1)
  have hgHat0 : gHat 0 = 0 := by
    simp [gHat, ψ, hsum0]
  have hgHat_even : ∀ a, gHat (-a) = gHat a := by
    intro a
    dsimp only [gHat]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun v => ?_)
    simp [heven v]
  -- Fourier coefficient of `B2Mod N`: `Bhat k = (N / (2 π²)) * ∑'_{m ≡ k (mod N), m ≠ 0} 1/m²`
  let Bhat : ZMod (N : ℕ) → ℂ := fun k =>
    ((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
      ∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k then (1 / (m : ℂ) ^ 2) else 0
  have hsum_m : Summable (fun m : ℤ => if m = 0 then (0 : ℂ) else (1 / (m : ℂ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hR : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (1 : ℝ) / (m : ℝ) ^ 2) := by
      apply Summable.of_nat_of_neg
      · exact hnat.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
      · exact hnat.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
    refine hR.of_norm_bounded (fun m => ?_)
    by_cases hm : m = 0 <;> simp [hm]
  -- Key identity: `B2Mod N r = (1 / N) * ∑ k : ZMod N, Bhat k * ψ (k * r)`
  have hB2_expand : ∀ r : ZMod (N : ℕ),
      (B2Mod N r : ℂ) = (1 / (N : ℂ)) * ∑ k : ZMod (N : ℕ), Bhat k * ψ (k * r) := by
    intro r
    rw [B2Mod_eq_tsum_int]
    have hfactor : (1 / (N : ℂ)) * ∑ k : ZMod (N : ℕ), Bhat k * ψ (k * r) =
        (1 / (2 * (π : ℂ) ^ 2)) *
          ∑ k : ZMod (N : ℕ), ∑' m : ℤ,
            if m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k then (1 / (m : ℂ) ^ 2) * ψ (k * r) else 0 := by
      have hrew : ∀ k : ZMod (N : ℕ), Bhat k * ψ (k * r) =
          ((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
            ∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k then (1 / (m : ℂ) ^ 2) * ψ (k * r) else 0 := by
        intro k
        dsimp only [Bhat]
        rw [mul_assoc, ← tsum_mul_right]
        congr 1; refine tsum_congr (fun m => ?_); split_ifs <;> simp
      simp_rw [hrew, ← Finset.mul_sum]
      field_simp [hN]
    rw [hfactor]
    congr 1
    have hsumm : ∀ k ∈ (Finset.univ : Finset (ZMod (N : ℕ))),
        Summable (fun m : ℤ => if m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k then
          (1 / (m : ℂ) ^ 2) * ψ (k * r) else 0) := by
      intro k _
      refine (hsum_m.norm).of_norm_bounded (fun m => ?_)
      by_cases hc : m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k
      · have hψ1 : ‖ψ (k * r)‖ = 1 := by
          dsimp only [ψ]; rw [Complex.norm_exp]
          have hre : (2 * π * I * ((k * r).val : ℂ) / (N : ℂ)).re = 0 := by
            have : 2 * π * I * ((k * r).val : ℂ) / (N : ℂ) =
                ((2 * π * ((k * r).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
            rw [this, Complex.mul_I_re, ofReal_im, neg_zero]
          rw [hre, Real.exp_zero]
        simp [hc, hψ1]
      · simp [hc]
    rw [← Summable.tsum_finsetSum hsumm]
    refine tsum_congr (fun m => ?_)
    by_cases hm : m = 0
    · simp [hm]
    · rw [if_neg hm]
      simp only [ne_eq, hm, not_false_eq_true, true_and]
      rw [Finset.sum_ite_eq Finset.univ (m : ZMod (N : ℕ)), if_pos (Finset.mem_univ _), hψ_int]
  -- Hence for every `a ≠ 0`: `∑ k : ZMod N, Bhat k * gHat (k • a) = 0`!
  have hconv : ∀ a : Fin 2 → ZMod (N : ℕ), a ≠ 0 →
      ∑ k : ZMod (N : ℕ), Bhat k * gHat (k • a) = 0 := by
    intro a ha
    have h0 := horth a ha
    simp_rw [hB2_expand] at h0
    have hrew : ∑ v : Fin 2 → ZMod (N : ℕ), g v * ((1 / (N : ℂ)) *
          ∑ k : ZMod (N : ℕ), Bhat k * ψ (k * (a 0 * v 0 + a 1 * v 1))) =
        (1 / (N : ℂ)) * ∑ k : ZMod (N : ℕ), Bhat k * gHat (k • a) := by
      conv_lhs =>
        arg 2; ext v
        rw [← mul_assoc, mul_comm (g v), mul_assoc, Finset.mul_sum]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have harg : k * (a 0 * v 0 + a 1 * v 1) = (k • a) 0 * v 0 + (k • a) 1 * v 1 := by
        simp [Pi.smul_apply]; ring
      rw [harg]; ring
    rw [hrew] at h0
    exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hN)
  -- Downward strong induction on `d = gcd(a₀, a₁, N)` (via `N - d`) proving `gHat a = 0` for ALL `a`!
  have hgHat_all : ∀ s : ℕ, ∀ a : Fin 2 → ZMod (N : ℕ),
      (N : ℕ) - Nat.gcd (Nat.gcd (a 0).val (a 1).val) (N : ℕ) = s → gHat a = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a hs
      let d := Nat.gcd (Nat.gcd (a 0).val (a 1).val) (N : ℕ)
      have hdN : d ∣ (N : ℕ) := Nat.gcd_dvd_right _ _
      have hd_le : d ≤ (N : ℕ) := Nat.le_of_dvd N.pos hdN
      by_cases ha0 : a = 0
      · subst ha0; exact hgHat0
      have hd_lt : d < (N : ℕ) := by
        refine lt_of_le_of_ne hd_le (fun heq => ha0 ?_)
        funext i; fin_cases i
        · have hd0 : d ∣ (a 0).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
          rw [heq] at hd0
          exact (ZMod.val_eq_zero (a 0)).mp (Nat.eq_zero_of_dvd_of_lt hd0 (a 0).val_lt)
        · have hd1 : d ∣ (a 1).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
          rw [heq] at hd1
          exact (ZMod.val_eq_zero (a 1)).mp (Nat.eq_zero_of_dvd_of_lt hd1 (a 1).val_lt)
      let M : ℕ := (N : ℕ) / d
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ N.pos
      have hM_gt1 : 1 < M := by
        have h1 : d * M = (N : ℕ) := Nat.mul_div_cancel' hdN
        nlinarith
      have : NeZero M := ⟨by omega⟩
      -- Helper: `d < gcd(k • a, N)` whenever `¬ Nat.Coprime k.val M`
      have hkill : ∀ k : ZMod (N : ℕ), ¬ Nat.Coprime k.val M → gHat (k • a) = 0 := by
        intro k hncop
        let g₁ := Nat.gcd k.val M
        have hg₁_gt1 : 1 < g₁ := by
          have hpos : 0 < g₁ := Nat.gcd_pos_of_pos_right _ (by omega)
          have hne1 : g₁ ≠ 1 := hncop
          omega
        have hd_dvd_a0 : d ∣ (a 0).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
        have hd_dvd_a1 : d ∣ (a 1).val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        have hdg1_dvd_N : d * g₁ ∣ (N : ℕ) := by
          rw [← Nat.mul_div_cancel' hdN]
          exact Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right k.val M)
        have hdg1_dvd_k0 : d * g₁ ∣ ((k * a 0).val) := by
          have h1 : d * g₁ ∣ k.val * (a 0).val := by
            rw [mul_comm d g₁]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left k.val M) hd_dvd_a0
          have : NeZero (d * g₁) := ⟨(Nat.mul_pos hdpos (by omega)).ne'⟩
          have hcast := congrArg (ZMod.castHom hdg1_dvd_N (ZMod (d * g₁)))
            (show (((k * a 0).val : ℕ) : ZMod (N : ℕ)) = ((k.val * (a 0).val : ℕ) : ZMod (N : ℕ)) by
              simp)
          have h0 : ((k.val * (a 0).val : ℕ) : ZMod (d * g₁)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr h1
          have h2 : (((k * a 0).val : ℕ) : ZMod (d * g₁)) = 0 := by
            simpa only [map_natCast, h0] using hcast
          exact (ZMod.natCast_eq_zero_iff _ _).mp h2
        have hdg1_dvd_k1 : d * g₁ ∣ ((k * a 1).val) := by
          have h1 : d * g₁ ∣ k.val * (a 1).val := by
            rw [mul_comm d g₁]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left k.val M) hd_dvd_a1
          have : NeZero (d * g₁) := ⟨(Nat.mul_pos hdpos (by omega)).ne'⟩
          have hcast := congrArg (ZMod.castHom hdg1_dvd_N (ZMod (d * g₁)))
            (show (((k * a 1).val : ℕ) : ZMod (N : ℕ)) = ((k.val * (a 1).val : ℕ) : ZMod (N : ℕ)) by
              simp)
          have h0 : ((k.val * (a 1).val : ℕ) : ZMod (d * g₁)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr h1
          have h2 : (((k * a 1).val : ℕ) : ZMod (d * g₁)) = 0 := by
            simpa only [map_natCast, h0] using hcast
          exact (ZMod.natCast_eq_zero_iff _ _).mp h2
        have hdg1_le : d * g₁ ≤ Nat.gcd (Nat.gcd ((k • a) 0).val ((k • a) 1).val) (N : ℕ) :=
          Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ N.pos)
            (Nat.dvd_gcd (Nat.dvd_gcd hdg1_dvd_k0 hdg1_dvd_k1) hdg1_dvd_N)
        have hlt_s : (N : ℕ) - Nat.gcd (Nat.gcd ((k • a) 0).val ((k • a) 1).val) (N : ℕ) < s := by
          have : d < d * g₁ := lt_mul_of_one_lt_right hdpos hg₁_gt1
          omega
        exact ih _ hlt_s (k • a) rfl
      -- Also `u • a` for any unit `u : (ZMod M)ˣ` depends ONLY on `u mod M` (since `M • a = 0`)!
      have hMa : ((M : ℕ) : ZMod (N : ℕ)) • a = 0 := by
        funext i
        have hd_i : d ∣ (a i).val := by
          fin_cases i
          · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
          · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        obtain ⟨q, hq⟩ := hd_i
        change ((M : ℕ) : ZMod (N : ℕ)) * a i = 0
        rw [← ZMod.natCast_zmod_val (a i), hq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact ⟨q, by calc M * (d * q) = (d * M) * q := by ring
          _ = (N : ℕ) * q := by rw [Nat.mul_div_cancel' hdN]⟩
      have hsmul_mod : ∀ k₁ k₂ : ZMod (N : ℕ), (k₁.val : ZMod M) = (k₂.val : ZMod M) →
          k₁ • a = k₂ • a := by
        intro k₁ k₂ hmod
        have hdvd : (M : ℤ) ∣ (k₁.val : ℤ) - (k₂.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]; simpa [sub_eq_zero] using hmod
        obtain ⟨t, ht⟩ := hdvd
        have hdiff : k₁ - k₂ = ((t : ZMod (N : ℕ)) * ((M : ℕ) : ZMod (N : ℕ))) := by
          have := congrArg (Int.cast : ℤ → ZMod (N : ℕ)) ht
          push_cast at this
          simpa [ZMod.natCast_zmod_val, mul_comm] using this
        have : (k₁ - k₂) • a = 0 := by rw [hdiff, mul_smul, hMa, smul_zero]
        exact sub_eq_zero.mp (by rwa [sub_smul] at this)
      -- Define `hfun : ZMod M → ℂ` by `hfun r = gHat ((r.val : ZMod N) • a)`
      let hfun : ZMod M → ℂ := fun r => gHat ((r.val : ZMod (N : ℕ)) • a)
      have hhfun_smul : ∀ (k : ZMod (N : ℕ)), gHat (k • a) = hfun (k.val : ZMod M) := by
        intro k
        dsimp only [hfun]
        congr 1
        refine hsmul_mod k ((k.val : ZMod M).val : ZMod (N : ℕ)) ?_
        have hM_le : M ≤ (N : ℕ) := Nat.div_le_self (N : ℕ) d
        have hltN : (k.val : ZMod M).val < (N : ℕ) := lt_of_lt_of_le (k.val : ZMod M).val_lt hM_le
        rw [ZMod.val_natCast_of_lt hltN, ZMod.natCast_zmod_val]
      have hhfun_mul : ∀ (u r : ZMod M),
          gHat ((u.val : ZMod (N : ℕ)) • ((r.val : ZMod (N : ℕ)) • a)) = hfun (u * r) := by
        intro u r
        rw [smul_smul, hhfun_smul]
        congr 1
        have hM_dvd_N : M ∣ (N : ℕ) := Nat.div_dvd_of_dvd hdN
        have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
          (show (((((u.val : ZMod (N : ℕ)) * (r.val : ZMod (N : ℕ))).val : ℕ)) : ZMod (N : ℕ)) =
              ((u.val : ℕ) : ZMod (N : ℕ)) * ((r.val : ℕ) : ZMod (N : ℕ)) by
            simp)
        rw [map_mul, map_natCast, map_natCast, map_natCast,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
        exact hcast
      -- Group `hconv ((u.val : ZMod N) • a)` by `r = (k.val : ZMod M) ∈ (ZMod M)ˣ`
      let CM : ZMod M → ℂ := fun r =>
        ((N : ℂ) / (2 * (π : ℂ) ^ 2)) *
          ∑' m : ℤ, if m ≠ 0 ∧ (m : ZMod M) = r then (1 / (m : ℂ) ^ 2) else 0
      have hCM_sum : ∀ r : ZMod M,
          ∑ k ∈ (Finset.univ.filter fun k : ZMod (N : ℕ) => (k.val : ZMod M) = r), Bhat k = CM r := by
        intro r
        dsimp only [Bhat, CM]
        rw [← Finset.mul_sum]
        congr 1
        have hsumm : ∀ k ∈ (Finset.univ.filter fun k : ZMod (N : ℕ) => (k.val : ZMod M) = r),
            Summable (fun m : ℤ => if m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k then (1 / (m : ℂ) ^ 2) else 0) := by
          intro k _
          refine hsum_m.norm.of_norm_bounded (fun m => ?_)
          by_cases hc : m ≠ 0 ∧ (m : ZMod (N : ℕ)) = k
          · simp [hc]
          · simp [hc]
        rw [← Summable.tsum_finsetSum hsumm]
        refine tsum_congr (fun m => ?_)
        have hM_dvd_N : M ∣ (N : ℕ) := Nat.div_dvd_of_dvd hdN
        by_cases hm : m = 0
        · simp [hm]
        · simp only [ne_eq, hm, not_false_eq_true, true_and]
          by_cases hmr : (m : ZMod M) = r
          · rw [if_pos hmr]
            have hmem : (m : ZMod (N : ℕ)) ∈ Finset.univ.filter (fun k : ZMod (N : ℕ) => (k.val : ZMod M) = r) := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
                (show (((m : ZMod (N : ℕ)).val : ℕ) : ZMod (N : ℕ)) = (m : ZMod (N : ℕ)) by
                  simp)
              simpa only [map_natCast, map_intCast, hmr] using hcast
            rw [Finset.sum_ite_eq _ (m : ZMod (N : ℕ)), if_pos hmem]
          · rw [if_neg hmr]
            refine Finset.sum_eq_zero (fun k hk => ?_)
            rw [if_neg]
            intro heq
            apply hmr
            have hk_r : (k.val : ZMod M) = r := (Finset.mem_filter.mp hk).2
            have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
              (show (((k.val : ℕ) : ZMod (N : ℕ))) = (m : ZMod (N : ℕ)) by
                rw [ZMod.natCast_zmod_val, heq])
            simpa only [map_natCast, map_intCast, hk_r] using hcast.symm
      have hconvM : ∀ u : (ZMod M)ˣ, ∑ r : (ZMod M)ˣ, CM r.val * hfun (r.val * u.val) = 0 := by
        intro u
        -- Note `(u.val.val : ZMod N) • a ≠ 0` since `u.val` is coprime to `M`
        have hua_ne : (u.val.val : ZMod (N : ℕ)) • a ≠ 0 := by
          intro h0
          have h1 : ((u.val.val : ZMod (N : ℕ)) * (u.inv.val : ZMod (N : ℕ))) • a = a := by
            have hM_eq : (((u.val.val : ZMod (N : ℕ)) * (u.inv.val : ZMod (N : ℕ))).val : ZMod M) =
                ((1 : ZMod (N : ℕ)).val : ZMod M) := by
              have hM_dvd_N : M ∣ (N : ℕ) := Nat.div_dvd_of_dvd hdN
              have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
                (show (((((u.val.val : ZMod (N : ℕ)) * (u.inv.val : ZMod (N : ℕ))).val : ℕ)) : ZMod (N : ℕ)) =
                    ((u.val.val : ℕ) : ZMod (N : ℕ)) * ((u.inv.val : ℕ) : ZMod (N : ℕ)) by
                  simp)
              have h1N : ((1 : ZMod (N : ℕ)).val : ZMod M) = 1 := by
                have hcast1 := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
                  (show (((1 : ZMod (N : ℕ)).val : ℕ) : ZMod (N : ℕ)) = 1 by simp)
                simpa only [map_natCast, map_one] using hcast1
              rw [h1N]
              rw [map_mul, map_natCast, map_natCast, map_natCast,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, u.val_inv] at hcast
              exact hcast
            simpa using hsmul_mod _ 1 hM_eq
          rw [mul_comm, mul_smul, h0, smul_zero] at h1
          exact ha0 h1.symm
        have hc := hconv ((u.val.val : ZMod (N : ℕ)) • a) hua_ne
        -- Keep only `k` coprime to `M`
        have honly_cop : ∑ k : ZMod (N : ℕ), Bhat k * gHat (k • ((u.val.val : ZMod (N : ℕ)) • a)) =
            ∑ r : (ZMod M)ˣ, CM r.val * hfun (r.val * u.val) := by
          have hrew : ∀ k : ZMod (N : ℕ),
              Bhat k * gHat (k • ((u.val.val : ZMod (N : ℕ)) • a)) =
                if IsUnit (k.val : ZMod M) then
                  Bhat k * hfun ((k.val : ZMod M) * u.val)
                else 0 := by
            intro k
            by_cases hku : IsUnit (k.val : ZMod M)
            · rw [if_pos hku]
              congr 1
              rw [smul_smul, hhfun_smul]
              congr 1
              have hM_dvd_N : M ∣ (N : ℕ) := Nat.div_dvd_of_dvd hdN
              have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
                (show (((((k * (u.val.val : ZMod (N : ℕ))).val : ℕ)) : ZMod (N : ℕ))) =
                    ((k.val : ℕ) : ZMod (N : ℕ)) * ((u.val.val : ℕ) : ZMod (N : ℕ)) by
                  simp)
              rw [map_mul, map_natCast, map_natCast, map_natCast, ZMod.natCast_zmod_val] at hcast
              exact hcast
            · rw [if_neg hku]
              have hncop : ¬ Nat.Coprime (k * (u.val.val : ZMod (N : ℕ))).val M := by
                intro hcop
                have hu_unit : IsUnit ((k * (u.val.val : ZMod (N : ℕ))).val : ZMod M) :=
                  (ZMod.isUnit_iff_coprime _ _).mpr hcop
                have hM_dvd_N : M ∣ (N : ℕ) := Nat.div_dvd_of_dvd hdN
                have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
                  (show (((((k * (u.val.val : ZMod (N : ℕ))).val : ℕ)) : ZMod (N : ℕ))) =
                      ((k.val : ℕ) : ZMod (N : ℕ)) * ((u.val.val : ℕ) : ZMod (N : ℕ)) by
                    simp)
                have heq : ((k * (u.val.val : ZMod (N : ℕ))).val : ZMod M) = (k.val : ZMod M) * u.val := by
                  rw [map_mul, map_natCast, map_natCast, map_natCast, ZMod.natCast_zmod_val] at hcast
                  exact hcast
                rw [heq] at hu_unit
                exact hku (isUnit_of_mul_isUnit_left hu_unit)
              rw [smul_smul, hkill _ hncop, mul_zero]
          simp_rw [hrew]
          rw [← Finset.sum_filter]
          -- Partition by `r : (ZMod M)ˣ`
          have hfib : (∑ k ∈ Finset.univ.filter (fun k : ZMod (N : ℕ) => IsUnit (k.val : ZMod M)),
                Bhat k * hfun ((k.val : ZMod M) * u.val)) =
              ∑ r : (ZMod M)ˣ, ∑ k ∈ Finset.univ.filter (fun k : ZMod (N : ℕ) => (k.val : ZMod M) = r.val),
                Bhat k * hfun (r.val * u.val) := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun k : ZMod (N : ℕ) => if h : IsUnit (k.val : ZMod M) then h.unit else 1)
              (s := Finset.univ.filter (fun k : ZMod (N : ℕ) => IsUnit (k.val : ZMod M)))
              (t := Finset.univ)]
            · refine Finset.sum_congr rfl (fun r _ => ?_)
              have hfeq : (Finset.univ.filter (fun k : ZMod (N : ℕ) => IsUnit (k.val : ZMod M))).filter
                    (fun k => (if h : IsUnit (k.val : ZMod M) then h.unit else 1) = r) =
                  Finset.univ.filter (fun k : ZMod (N : ℕ) => (k.val : ZMod M) = r.val) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hk, hreq⟩
                  rw [dif_pos hk] at hreq
                  exact congrArg Units.val hreq
                · intro hkeq
                  have hk : IsUnit (k.val : ZMod M) := hkeq ▸ ⟨r, rfl⟩
                  refine ⟨hk, ?_⟩
                  rw [dif_pos hk]
                  exact Units.ext hkeq
              rw [hfeq]
              refine Finset.sum_congr rfl (fun k hk => ?_)
              rw [(Finset.mem_filter.mp hk).2]
            · intro _ _; exact Finset.mem_univ _
          rw [hfib]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.sum_mul, hCM_sum r.val]
        rw [← honly_cop]; exact hc
      -- Show `∑ w : (ZMod M)ˣ, χ w.val * hfun w.val = 0` for EVERY `χ : DirichletCharacter ℂ M`!
      have hchar_zero : ∀ χ : DirichletCharacter ℂ M,
          ∑ w : (ZMod M)ˣ, χ w.val * hfun w.val = 0 := by
        intro χ
        have hχ_neg1 : χ (-1) = 1 ∨ χ (-1) = -1 := by
          have hsq : χ (-1) ^ 2 = 1 := by
            rw [sq, ← map_mul, neg_mul_neg, one_mul, map_one]
          exact sq_eq_one_iff.mp hsq
        rcases hχ_neg1 with heven_χ | hodd_χ
        · -- Even character: convolve `hconvM` with `χ`, factor out `L(2, χ⁻¹) ≠ 0`!
          have h0 : ∑ u : (ZMod M)ˣ, χ u.val * ∑ r : (ZMod M)ˣ, CM r.val * hfun (r.val * u.val) = 0 := by
            simp [hconvM]
          have hfact : (∑ u : (ZMod M)ˣ, χ u.val * ∑ r : (ZMod M)ˣ, CM r.val * hfun (r.val * u.val)) =
              (∑ r : (ZMod M)ˣ, CM r.val * χ⁻¹ r.val) * (∑ w : (ZMod M)ˣ, χ w.val * hfun w.val) := by
            conv_lhs => simp only [Finset.mul_sum]
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]
            refine (Fintype.sum_equiv (Equiv.mulLeft r) _ _ (fun u => ?_))
            simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul]
            have hinv : χ r.val * χ r.inv = 1 := by rw [← map_mul, r.val_inv, map_one]
            have hχinv : χ⁻¹ r.val = χ r.inv := by
              rw [MulChar.inv_apply, Ring.inverse_unit r]
              rfl
            calc
              χ u.val * (CM r.val * hfun (r.val * u.val))
                  = (χ r.val * χ r.inv) * (χ u.val * (CM r.val * hfun (r.val * u.val))) := by
                    rw [hinv, one_mul]
              _ = CM r.val * χ r.inv * (χ r.val * χ u.val * hfun (r.val * u.val)) := by ring
              _ = CM r.val * χ⁻¹ r.val * (χ r.val * χ u.val * hfun (r.val * u.val)) := by
                    rw [hχinv]
          rw [hfact] at h0
          -- Show `∑ r, CM r * χ⁻¹ r = (N / π²) * L(2, χ⁻¹) ≠ 0`
          have hL_eq : ∑ r : (ZMod M)ˣ, CM r.val * χ⁻¹ r.val =
              ((N : ℂ) / (π : ℂ) ^ 2) *
                ∑' n : ℕ, if n = 0 then (0 : ℂ) else χ⁻¹ (n : ZMod M) / ((n : ℂ) ^ 2) :=
            dirichlet_sum_CM_eq_L2 N χ heven_χ hsum_m
          have hL_ne : ∑ r : (ZMod M)ˣ, CM r.val * χ⁻¹ r.val ≠ 0 := by
            rw [hL_eq]
            exact mul_ne_zero (div_ne_zero hN (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)))
              (L2_ne_zero χ⁻¹)
          exact (mul_eq_zero.mp h0).resolve_left hL_ne
        · -- Odd character: `w ↦ -w` negates `χ w` and fixes `hfun w`!
          have hhfun_neg : ∀ w : (ZMod M)ˣ, hfun (-w).val = hfun w.val := by
            intro w
            have hneg_mod : ((-w).val.val : ZMod (N : ℕ)) • a = -((w.val.val : ZMod (N : ℕ)) • a) := by
              rw [← _root_.neg_smul]
              refine hsmul_mod _ _ ?_
              have hM_dvd_N : M ∣ (N : ℕ) := Nat.div_dvd_of_dvd hdN
              have hcast := congrArg (ZMod.castHom hM_dvd_N (ZMod M))
                (show ((((-(w.val.val : ZMod (N : ℕ))).val : ℕ)) : ZMod (N : ℕ)) =
                    -(w.val.val : ZMod (N : ℕ)) by simp)
              rw [map_neg, map_natCast, map_natCast, ZMod.natCast_zmod_val] at hcast
              rw [hcast]
              have h1 : (((-w).val.val : ℕ) : ZMod M) = (-w).val := ZMod.natCast_zmod_val (-w).val
              have h2 : ((((-w).val.val : ZMod (N : ℕ)).val : ℕ) : ZMod M) = (-w).val := by
                have hlt : (-w).val.val < (N : ℕ) := lt_of_lt_of_le (-w).val.val_lt (Nat.div_le_self _ _)
                rw [ZMod.val_natCast_of_lt hlt, h1]
              rw [h2, Units.val_neg]
            dsimp only [hfun]
            rw [hneg_mod, hgHat_even]
          have hneg_sum : ∑ w : (ZMod M)ˣ, χ w.val * hfun w.val =
              -(∑ w : (ZMod M)ˣ, χ w.val * hfun w.val) := by
            rw [← Finset.sum_neg_distrib]
            refine Fintype.sum_equiv (Equiv.mulLeft (-1)) _ _ (fun w => ?_)
            simp only [Equiv.coe_mulLeft, Units.val_neg, neg_mul, one_mul]
            have h1 : χ (-w.val) = -χ w.val := by
              rw [show -w.val = (-1 : ZMod M) * w.val by ring, map_mul, hodd_χ, neg_one_mul]
            rw [h1]
            have h2 : hfun (-w.val) = hfun w.val := by simpa using hhfun_neg w
            rw [h2]; ring
          linear_combination hneg_sum / 2
      -- Apply Dirichlet character orthogonality (`DirichletCharacter.sum_characters_eq`)!
      have horth_sum : ∑ χ : DirichletCharacter ℂ M, ∑ w : (ZMod M)ˣ, χ w.val * hfun w.val = 0 := by
        simp [hchar_zero]
      rw [Finset.sum_comm] at horth_sum
      have hcoll : ∑ w : (ZMod M)ˣ, ∑ χ : DirichletCharacter ℂ M, χ w.val * hfun w.val =
          (M.totient : ℂ) * hfun 1 := by
        have hterm : ∀ w : (ZMod M)ˣ,
            ∑ χ : DirichletCharacter ℂ M, χ w.val * hfun w.val =
              if w = 1 then (M.totient : ℂ) * hfun 1 else 0 := by
          intro w
          rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq ℂ w.val]
          by_cases hw : w = 1
          · subst hw; simp
          · have hne : w.val ≠ 1 := fun h => hw (Units.ext h)
            simp [hw, hne]
        simp_rw [hterm]
        simp
      rw [hcoll] at horth_sum
      have htot : (M.totient : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
      have hh1 : hfun 1 = 0 := (mul_eq_zero.mp horth_sum).resolve_left htot
      have : Fact (1 < M) := ⟨hM_gt1⟩
      have h1val : (1 : ZMod M).val = 1 := ZMod.val_one M
      dsimp only [hfun] at hh1
      rw [h1val, Nat.cast_one, one_smul] at hh1
      exact hh1
  -- All Fourier coefficients `gHat a = 0` → finite Fourier inversion gives `g v = 0`!
  intro v
  have hinv : ∑ a : Fin 2 → ZMod (N : ℕ), gHat a * ψ (-(a 0 * v 0 + a 1 * v 1)) =
      (N : ℂ) ^ 2 * g v := by
    dsimp only [gHat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner_v : ∀ w : Fin 2 → ZMod (N : ℕ),
        ∑ a : Fin 2 → ZMod (N : ℕ), g w * ψ (a 0 * w 0 + a 1 * w 1) * ψ (-(a 0 * v 0 + a 1 * v 1)) =
          if w = v then (N : ℂ) ^ 2 * g v else 0 := by
      intro w
      have hrew : ∀ a : Fin 2 → ZMod (N : ℕ),
          g w * ψ (a 0 * w 0 + a 1 * w 1) * ψ (-(a 0 * v 0 + a 1 * v 1)) =
            g w * (ψ ((w 0 - v 0) * a 0) * ψ ((w 1 - v 1) * a 1)) := by
        intro a
        rw [mul_assoc, ← hψ_add, ← hψ_add]
        congr 2; ring
      simp_rw [hrew, ← Finset.mul_sum]
      have hprod : (∑ a : Fin 2 → ZMod (N : ℕ), ψ ((w 0 - v 0) * a 0) * ψ ((w 1 - v 1) * a 1)) =
          (∑ a₀ : ZMod (N : ℕ), ψ ((w 0 - v 0) * a₀)) * (∑ a₁ : ZMod (N : ℕ), ψ ((w 1 - v 1) * a₁)) := by
        rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (finTwoArrowEquiv (ZMod (N : ℕ))) _ _ (fun _ => rfl)
      rw [hprod, sum_cexp_zmod N (w 0 - v 0), sum_cexp_zmod N (w 1 - v 1)]
      by_cases hwv : w = v
      · subst hwv; simp [sq, mul_comm]
      · rw [if_neg hwv]
        have hne : w 0 - v 0 ≠ 0 ∨ w 1 - v 1 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hwv; funext i; fin_cases i
          · exact sub_eq_zero.mp hall.1
          · exact sub_eq_zero.mp hall.2
        rcases hne with h0 | h1
        · simp [h0]
        · simp [h1]
    simp_rw [hinner_v]
    simp
  have hzero : ∑ a : Fin 2 → ZMod (N : ℕ), gHat a * ψ (-(a 0 * v 0 + a 1 * v 1)) = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [hgHat_all _ a rfl, zero_mul]
  rw [hzero] at hinv
  exact (mul_eq_zero.mp hinv.symm).resolve_left (pow_ne_zero 2 hN)

end FullRank

/- ### Section 6: Final assembly of Manin–Drinfeld (`mo-315266.R1.H1`) -/

private theorem manin_drinfeld : OMA.R_mo_315266_R1.H1 := by
  intro N D hdeg
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  by_cases hN1 : (N : ℕ) = 1
  · -- For `N = 1`, there is a unique cusp, so `D = 0`!
    have hD0 : D = 0 := by
      ext p
      have huniq : ∀ q : Cusp N, q = p := by
        intro q
        have h1 : q.1.val = 1 := Nat.eq_one_of_dvd_one (hN1 ▸ q.1.property)
        have h2 : p.1.val = 1 := Nat.eq_one_of_dvd_one (hN1 ▸ p.1.property)
        have hf : q.1 = p.1 := Subtype.ext (h1.trans h2.symm)
        refine cusp_ext hf ?_
        have hm : cuspModulus N q.1 = 1 := by
          unfold cuspModulus; rw [h1]; simp
        have hm2 : cuspModulus N p.1 = 1 := by
          unfold cuspModulus; rw [h2]; simp
        have hq0 : q.2.val.val = 0 := Nat.lt_one_iff.mp (hm ▸ q.2.val.val_lt)
        have hp0 : p.2.val.val = 0 := Nat.lt_one_iff.mp (hm2 ▸ p.2.val.val_lt)
        exact hq0.trans hp0.symm
      have hsum : D.sum (fun _ m => m) = D p := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [Finset.sum_eq_single p]
        · intro q _ hne; exact absurd (huniq q) hne
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hsum] at hdeg
      exact hdeg
    exact ⟨1, Nat.one_pos, by rw [hD0, smul_zero]; exact principal_zero N⟩
  -- For `N ≥ 2`: show `D` lies in the `ℚ`-span of `{normDiv N a | a ≠ 0}`!
  let toQ : CuspDivisor N →ₗ[ℤ] (Cusp N → ℚ) :=
    { toFun := fun E p => (E p : ℚ)
      map_add' := fun E₁ E₂ => by ext p; simp
      map_smul' := fun c E => by ext p; simp }
  let A := {a : Fin 2 → ZMod (N : ℕ) // a ≠ 0}
  let W : Submodule ℚ (Cusp N → ℚ) := Submodule.span ℚ (Set.range fun a : A => toQ (normDiv N a.1))
  have hmem : toQ D ∈ W := by
    by_contra hnot
    -- Find a `ℚ`-linear functional `φ` vanishing on `W` with `φ (toQ D) ≠ 0`
    obtain ⟨φ, hφD, hφW⟩ := Submodule.exists_le_ker_of_notMem hnot
    let c : Cusp N → ℂ := fun p => ((φ (Pi.single p 1) : ℚ) : ℂ)
    have hφ_eval : ∀ v : Cusp N → ℚ, (φ v : ℂ) = ∑ p : Cusp N, (v p : ℂ) * c p := by
      intro v
      have hv : v = ∑ p : Cusp N, v p • Pi.single p (1 : ℚ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      simp [c, map_smul, smul_eq_mul]
    -- `c` annihilates `normDiv N a` for all `a ≠ 0`
    have horth_c : ∀ a : Fin 2 → ZMod (N : ℕ), a ≠ 0 →
        ∑ v ∈ Finset.univ.filter (IsPrim N),
          (if h : IsPrim N v then c (cuspOfVec N v h) else 0) *
            (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) = 0 := by
      intro a ha
      have h0 : φ (toQ (normDiv N a)) = 0 := by
        have hmemW : toQ (normDiv N a) ∈ W := Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
        exact hφW hmemW
      have h0C : (φ (toQ (normDiv N a)) : ℂ) = 0 := by rw [h0]; simp
      rw [hφ_eval] at h0C
      -- Unfold `normDiv N a` and re-group by `v ∈ P_N`
      have hrew : (∑ p : Cusp N, (toQ (normDiv N a) p : ℂ) * c p) =
          (12 * (N : ℂ) ^ 3) *
            ∑ v ∈ Finset.univ.filter (IsPrim N),
              (if h : IsPrim N v then c (cuspOfVec N v h) else 0) *
                (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) := by
        have hinner : ∀ p : Cusp N, (toQ (normDiv N a) p : ℂ) * c p =
            (12 * (N : ℂ) ^ 3) *
              ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → ZMod (N : ℕ) =>
                ∃ hv : IsPrim N v, cuspOfVec N v hv = p),
                (if h : IsPrim N v then c (cuspOfVec N v h) else 0) *
                  (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) := by
          intro p
          simp only [toQ, LinearMap.coe_mk, AddHom.coe_mk, normDiv, Finsupp.onFinset_apply,
            Int.cast_mul, Int.cast_natCast, Int.cast_sum, Rat.cast_mul, Rat.cast_natCast,
            Rat.cast_sum, Rat.cast_intCast, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun v hv => ?_)
          obtain ⟨hvP, hvc⟩ := (Finset.mem_filter.mp hv).2
          rw [dif_pos hvP, hvc]
          have hord : ((ordCoeff N (a 0 * v 0 + a 1 * v 1) : ℤ) : ℂ) =
              12 * (N : ℂ) ^ 2 * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) := by
            have := congrArg (Complex.ofReal : ℝ → ℂ) (ordCoeff_eq_B2Mod N (a 0 * v 0 + a 1 * v 1))
            simpa using this
          rw [hord]; ring
        simp_rw [hinner, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun v : Fin 2 → ZMod (N : ℕ) => if h : IsPrim N v then cuspOfVec N v h else
            ⟨⟨1, one_dvd _⟩, 1⟩)
          (s := Finset.univ.filter (IsPrim N)) (t := Finset.univ)]
        · refine Finset.sum_congr rfl (fun p _ => ?_)
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hv, rfl⟩
            exact ⟨hv, by rw [dif_pos hv]⟩
          · rintro ⟨hv, hvp⟩
            rw [dif_pos hv] at hvp
            exact ⟨hv, hvp⟩
        · intro _ _; exact Finset.mem_univ _
      rw [hrew] at h0C
      have h12N : (12 * (N : ℂ) ^ 3) ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 3 (Nat.cast_ne_zero.mpr N.ne_zero))
      exact (mul_eq_zero.mp h0C).resolve_left h12N
    -- Define `f v = c (cuspOfVec v)` on `P_N` (0 outside) and subtract mean `λ` on `P_N`
    let Pfin : Finset (Fin 2 → ZMod (N : ℕ)) := Finset.univ.filter (IsPrim N)
    have hPne : Pfin.Nonempty := by
      refine ⟨![1, 0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have : Fact (1 < (N : ℕ)) := ⟨by have := N.pos; omega⟩
      have h1 : ((1 : ZMod (N : ℕ)).val) = 1 := ZMod.val_one (N : ℕ)
      simp [IsPrim, h1]
    have hPcard_ne : (Pfin.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_pos.ne'
    let f : (Fin 2 → ZMod (N : ℕ)) → ℂ := fun v =>
      if h : IsPrim N v then c (cuspOfVec N v h) else 0
    let lam : ℂ := (∑ v ∈ Pfin, f v) / (Pfin.card : ℂ)
    let g : (Fin 2 → ZMod (N : ℕ)) → ℂ := fun v =>
      if IsPrim N v then f v - lam else 0
    have hg_even : ∀ v, g (-v) = g v := by
      intro v
      have hneg_prim : IsPrim N (-v) ↔ IsPrim N v := by
        rw [isPrim_iff_exists_bezout, isPrim_iff_exists_bezout]
        constructor
        · rintro ⟨x, y, hxy⟩; exact ⟨-x, -y, by simpa using hxy⟩
        · rintro ⟨x, y, hxy⟩; exact ⟨-x, -y, by simpa using hxy⟩
      have hneg_cusp : ∀ hv : IsPrim N v,
          cuspOfVec N (-v) (hneg_prim.mpr hv) = cuspOfVec N v hv := by
        intro hv
        let negI : B0 N := ⟨-1, by
          change ((-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod (N : ℕ))).1) 1 0 = 0
          simp⟩
        have hmv : Matrix.mulVec negI.1.1 v = -v := by
          funext i; fin_cases i <;> simp [negI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have := cuspOfVec_B0_inv N negI v hv
        simpa [hmv] using this
      dsimp only [g, f]
      by_cases hv : IsPrim N v
      · have hv' : IsPrim N (-v) := hneg_prim.mpr hv
        rw [if_pos hv', if_pos hv, dif_pos hv', dif_pos hv, hneg_cusp hv]
      · have hv' : ¬ IsPrim N (-v) := fun h => hv (hneg_prim.mp h)
        rw [if_neg hv', if_neg hv]
    have hg_sum0 : ∑ v : Fin 2 → ZMod (N : ℕ), g v = 0 := by
      dsimp only [g]
      rw [← Finset.sum_filter]
      change ∑ v ∈ Pfin, (f v - lam) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp only [lam]
      field_simp [hPcard_ne]
      ring
    have hg_orth : ∀ a : Fin 2 → ZMod (N : ℕ), a ≠ 0 →
        ∑ v : Fin 2 → ZMod (N : ℕ), g v * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) = 0 := by
      intro a ha
      have hrew : (∑ v : Fin 2 → ZMod (N : ℕ), g v * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ)) =
          (∑ v ∈ Pfin, f v * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ)) -
          lam * (∑ v ∈ Pfin, (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ)) := by
        dsimp only [g]
        have hite : ∀ v : Fin 2 → ZMod (N : ℕ),
            (if IsPrim N v then f v - lam else 0) * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) =
              if IsPrim N v then (f v - lam) * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) else 0 := by
          intro v; split_ifs <;> ring
        simp_rw [hite, ← Finset.sum_filter]
        change ∑ v ∈ Pfin, (f v - lam) * (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) = _
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrew, horth_c a ha]
      have hsumP : ∑ v ∈ Pfin, (B2Mod N (a 0 * v 0 + a 1 * v 1) : ℂ) = 0 := by
        have := congrArg (Complex.ofReal : ℝ → ℂ) (sum_prim_B2_eq_zero N ha)
        simpa [Pfin] using this
      rw [hsumP, mul_zero, sub_zero]
    have hg0 : ∀ v, g v = 0 := kernel_zero_of_sum_B2_zero N g hg_even hg_sum0 hg_orth
    -- Every cusp `p : Cusp N` is hit by some primitive vector `v ∈ P_N`, so `c p = lam`!
    have hc_const : ∀ p : Cusp N, c p = lam := by
      intro p
      let d : ℕ := p.1.val
      let h : ℕ := cuspModulus N p.1
      have hd_dvd_N : d ∣ (N : ℕ) := p.1.property
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_N N.pos
      have hh_dvd_d : h ∣ d := Nat.gcd_dvd_left _ _
      have : NeZero d := ⟨hdpos.ne'⟩
      have : NeZero h := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hdpos)⟩
      obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hh_dvd_d p.2
      let v : Fin 2 → ZMod (N : ℕ) := ![((u.val.val : ℕ) : ZMod (N : ℕ)), (d : ZMod (N : ℕ))]
      have hcop_ud : Nat.Coprime u.val.val d := by
        have hu' : IsUnit ((u.val.val : ℕ) : ZMod d) := by rw [ZMod.natCast_zmod_val]; exact ⟨u, rfl⟩
        exact (ZMod.isUnit_iff_coprime _ _).mp hu'
      have hgcd_dN : Nat.gcd ((d : ZMod (N : ℕ)).val) (N : ℕ) = d := by
        by_cases hdN : d = (N : ℕ)
        · rw [hdN, ZMod.natCast_self, ZMod.val_zero, Nat.gcd_zero_left]
        · have hlt : d < (N : ℕ) := lt_of_le_of_ne (Nat.le_of_dvd N.pos hd_dvd_N) hdN
          rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_eq_left hd_dvd_N]
      have hv_prim : IsPrim N v := by
        unfold IsPrim
        rw [Nat.gcd_assoc]
        change Nat.gcd ((u.val.val : ZMod (N : ℕ)).val) (Nat.gcd ((d : ZMod (N : ℕ)).val) (N : ℕ)) = 1
        rw [hgcd_dN]
        have hlt_u : u.val.val < (N : ℕ) := lt_of_lt_of_le u.val.val_lt (Nat.le_of_dvd N.pos hd_dvd_N)
        rw [ZMod.val_natCast_of_lt hlt_u]
        exact hcop_ud
      have hv_cusp : cuspOfVec N v hv_prim = p := by
        have hd_eq : (cuspOfVec N v hv_prim).1 = p.1 := Subtype.ext hgcd_dN
        refine cusp_ext hd_eq ?_
        have hlt_u : u.val.val < (N : ℕ) := lt_of_lt_of_le u.val.val_lt (Nat.le_of_dvd N.pos hd_dvd_N)
        have hv0 : (v 0).val = u.val.val := ZMod.val_natCast_of_lt hlt_u
        have hdiv1 : (((d : ZMod (N : ℕ)).val / d : ℕ) : ZMod h) = 1 := by
          by_cases hdN : d = (N : ℕ)
          · have hh1 : h = 1 := by
              change Nat.gcd d ((N : ℕ) / d) = 1
              rw [hdN, Nat.div_self N.pos, Nat.gcd_one_right]
            have : Subsingleton (ZMod h) := by rw [hh1]; infer_instance
            exact Subsingleton.elim _ _
          · have hlt : d < (N : ℕ) := lt_of_le_of_ne (Nat.le_of_dvd N.pos hd_dvd_N) hdN
            rw [ZMod.val_natCast_of_lt hlt, Nat.div_self hdpos, Nat.cast_one]
        have hmap : ((u.val.val : ℕ) : ZMod h) = p.2.val := by
          have hm := congrArg Units.val hu
          have h1 : (ZMod.castHom hh_dvd_d (ZMod h)) ((u.val.val : ℕ) : ZMod d) = p.2.val := by
            rw [ZMod.natCast_zmod_val]; exact hm
          simpa only [map_natCast] using h1
        have h1 : (cuspOfVec N v hv_prim).2.val.val =
            ((v 0).val * ((v 1).val / d)) % h := by
          have hval : (cuspOfVec N v hv_prim).2.val =
              (((v 0).val * ((v 1).val / (cuspOfVec N v hv_prim).1.val) : ℕ) :
                ZMod (cuspModulus N (cuspOfVec N v hv_prim).1)) := (Nat.cast_mul _ _).symm
          rw [hval, ZMod.val_natCast, hd_eq]
        have h2 : ((v 0).val * ((v 1).val / d)) % h = p.2.val.val := by
          have hmod : (((v 0).val * ((v 1).val / d) : ℕ) : ZMod h) = p.2.val := by
            rw [Nat.cast_mul, hv0]
            change ((u.val.val : ℕ) : ZMod h) * (((d : ZMod (N : ℕ)).val / d : ℕ) : ZMod h) = p.2.val
            rw [hdiv1, mul_one, hmap]
          have := congrArg ZMod.val hmod
          rw [ZMod.val_natCast] at this
          exact this
        rw [h1, h2]
      have hg_v := hg0 v
      simp only [g, f, if_pos hv_prim, dif_pos hv_prim, hv_cusp] at hg_v
      exact sub_eq_zero.mp hg_v
    -- Now `φ (toQ D) = lam * ∑ p, D p = lam * 0 = 0`, contradicting `hφD`!
    apply hφD
    have h0C : (φ (toQ D) : ℂ) = 0 := by
      rw [hφ_eval]
      simp_rw [hc_const, ← Finset.sum_mul]
      have hdegC : (∑ p : Cusp N, (toQ D p : ℂ)) = 0 := by
        have h1 : (∑ p : Cusp N, D p) = 0 := by
          rw [← Finsupp.sum_fintype D (fun _ m => m) (fun _ => rfl)]
          exact hdeg
        have h2 := congrArg (Int.cast : ℤ → ℂ) h1
        simpa [toQ] using h2
      rw [hdegC, zero_mul]
    exact_mod_cast h0C
  -- Express `toQ D` as a finite `ℚ`-linear combination of `toQ (normDiv N a)` (`a ≠ 0`), then clear denominators!
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨coeff, hcoeff⟩ := hmem
  -- Common positive denominator `n = ∏ a : A, (coeff a).den`
  let n : ℕ := ∏ a : A, (coeff a).den
  have hn_pos : 0 < n := Finset.prod_pos (fun a _ => (coeff a).pos)
  -- Define integer multipliers `m a : ℤ` so that `(n : ℚ) * coeff a = (m a : ℚ)`
  have hex_int : ∀ a : A, ∃ m : ℤ, (n : ℚ) * coeff a = (m : ℚ) := by
    intro a
    have hdvd : (coeff a).den ∣ n := Finset.dvd_prod_of_mem (fun b : A => (coeff b).den) (Finset.mem_univ a)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ) * (coeff a).num, ?_⟩
    have hq : coeff a = ((coeff a).num : ℚ) / ((coeff a).den : ℚ) := (Rat.num_div_den (coeff a)).symm
    have hden_ne : ((coeff a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (coeff a).pos.ne'
    conv_lhs => rw [hq, hk]
    push_cast
    field_simp [hden_ne]
  choose m hm using hex_int
  have hD_eq : n • D = ∑ a : A, m a • normDiv N a.1 := by
    ext p
    have h1 : ((n • D) p : ℚ) = ((∑ a : A, m a • normDiv N a.1) p : ℚ) := by
      have h2 := congrArg (fun v : Cusp N → ℚ => (n : ℚ) * v p) hcoeff
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [Finset.mul_sum] at h2
      have h3 : (∑ a : A, (n : ℚ) * (coeff a * toQ (normDiv N a.1) p)) =
          ∑ a : A, (m a : ℚ) * toQ (normDiv N a.1) p := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← mul_assoc, hm a]
      rw [h3] at h2
      simpa [toQ, map_sum, map_zsmul, Finsupp.sum_apply, smul_eq_mul] using h2.symm
    exact_mod_cast h1
  refine ⟨n, hn_pos, ?_⟩
  rw [hD_eq]
  refine principal_finset_sum Finset.univ (fun a : A => m a • normDiv N a.1) (fun a _ => ?_)
  exact principal_zsmul (normUnit_isCuspidalPrincipal N a.2) (m a)

end

end OMA.P_mo_315266_R1_H1

theorem OMA.solution : OMA.R_mo_315266_R1.H1 :=
  OMA.P_mo_315266_R1_H1.manin_drinfeld

