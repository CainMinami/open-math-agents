import OMAStatements.S_arxiv_2509_07792

-- Reduction arxiv-2509.07792.R2 of Integer moments of the derivatives of the Riemann zeta function
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2509_07792_R2

open OMA.S_arxiv_2509_07792 Complex Filter Asymptotics
open scoped BigOperators

private lemma ordinate_finite (T : ℝ) : (zeroOrdinates T).Finite := by
  let f (γ : ℝ) : ℂ := 1 / 2 + γ * I
  have hi : Function.Injective f := by
    intro x y h
    simpa [f] using congrArg Complex.im h
  have hfin : (f '' zeroOrdinates T).Finite := by
    apply ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset
    rintro _ ⟨γ, hγ, rfl⟩
    rcases hγ with ⟨hpos, hle, hzero⟩
    refine ⟨?_, by simpa [f, riemannZetaZeros] using hzero⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : (f γ).re = 1 / 2 := by norm_num [f, Complex.div_re, Complex.mul_re]
    have him : (f γ).im = γ := by norm_num [f, Complex.div_im, Complex.mul_im]
    calc
      _ ≤ |(f γ).re| + |(f γ).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos]
        linarith [le_abs_self T]
  have hb : Set.BijOn f (zeroOrdinates T) (f '' zeroOrdinates T) :=
    ⟨fun x hx => ⟨x, hx, rfl⟩, hi.injOn, fun _ h => h⟩
  exact hb.finite_iff_finite.mpr hfin

private lemma finite_limits {α : Type*} (s : Finset α) (f : α → ℝ → ℂ) (b : α → ℂ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (b i))) :
    Tendsto (fun T => ∑ i ∈ s, f i T) atTop (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (nhds 0))
  | insert a s ha ih =>
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h₁.add h₂

/-- First polarize at each ordinate, then commute the two finite sums. -/
private lemma weighted_polarization {α : Type*} (U : Finset α) (k : ℕ)
    (w : α → ℂ) (x : α → Fin k → ℂ) (H : ℂ)
    (hp : ∀ a : Fin k → ℂ, ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℂ) ^ (k - S.card) * (∑ j ∈ S, a j) ^ k = (k.factorial : ℂ) * ∏ j, a j) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℂ) ^ (k - S.card) * ((∑ γ ∈ U, w γ * (∑ j ∈ S, x γ j) ^ k) / H)) =
      (k.factorial : ℂ) * ((∑ γ ∈ U, w γ * ∏ j, x γ j) / H) := by
  let P := (Finset.univ : Finset (Fin k)).powerset
  let c (S : Finset (Fin k)) := (-1 : ℂ) ^ (k - S.card)
  have hsum : (∑ S ∈ P, c S * ∑ γ ∈ U, w γ * (∑ j ∈ S, x γ j) ^ k) =
      (k.factorial : ℂ) * ∑ γ ∈ U, w γ * ∏ j, x γ j := by
    calc
      _ = ∑ S ∈ P, ∑ γ ∈ U, w γ * (c S * (∑ j ∈ S, x γ j) ^ k) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ γ ∈ U, w γ * ∑ S ∈ P, c S * (∑ j ∈ S, x γ j) ^ k := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        simp_rw [show ∀ γ, (∑ S ∈ P, c S * (∑ j ∈ S, x γ j) ^ k) =
          (k.factorial : ℂ) * ∏ j, x γ j from fun γ => hp (x γ)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  change (∑ S ∈ P, c S * ((∑ γ ∈ U, w γ * (∑ j ∈ S, x γ j) ^ k) / H)) = _
  calc
    _ = (∑ S ∈ P, c S * ∑ γ ∈ U, w γ * (∑ j ∈ S, x γ j) ^ k) / H := by
      simp only [Finset.sum_div, mul_div_assoc]
    _ = _ := by rw [hsum, mul_div_assoc]

private lemma normalized_product {α : Type*} {k : ℕ} (U : Finset α) (n : Fin k → ℕ)
    (w : α → ℂ) (f : α → Fin k → ℂ) (L A : ℂ) :
    (∑ γ ∈ U, w γ * ∏ j, f γ j / L ^ (n j)) / (A * L) =
      (∑ γ ∈ U, w γ * ∏ j, f γ j) / (A * L ^ (∑ j, n j + 1)) := by
  have hsum : (∑ γ ∈ U, w γ * ∏ j, f γ j / L ^ (n j)) =
      (∑ γ ∈ U, w γ * ∏ j, f γ j) / L ^ (∑ j, n j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, mul_div_assoc]
  rw [hsum, div_div, pow_succ]
  congr 1
  ring

private lemma leading_ne_zero {k : ℕ} (n : Fin k → ℕ) : (leadingConstant n : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold leadingConstant
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (by positivity)
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity

/-- The diagonal moment of each subset sum of logarithmically normalized
derivatives. The model sums over assignments of the k factors to that subset. -/
def H1 : Prop := by
  classical
  exact RiemannHypothesis → ∀ (k : ℕ) (n : Fin k → ℕ), (∀ j, 1 ≤ n j) →
    ∀ S : Finset (Fin k), Tendsto (fun T : ℝ =>
      let a := T / (2 * Real.pi)
      let L := Real.log a
      (∑ᶠ γ ∈ zeroOrdinates T, (zeroMultiplicity γ : ℂ) *
        (∑ j ∈ S, iteratedDeriv (n j) riemannZeta (1 / 2 + γ * I) / (L : ℂ) ^ (n j)) ^ k) /
        ((a * L : ℝ) : ℂ)) atTop
      (nhds (∑ f : Fin k → Fin k,
        if ∀ i, f i ∈ S then (leadingConstant (n ∘ f) : ℂ) else 0))

/-- Polarization of a pure power and the same alternating extraction in the
finite model. The latter selects the bijective assignments of factors. -/
def H2 : Prop := by
  classical
  exact (∀ (k : ℕ) (a : Fin k → ℂ),
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℂ) ^ (k - S.card) * (∑ j ∈ S, a j) ^ k) = (k.factorial : ℂ) * ∏ j, a j) ∧
    ∀ (k : ℕ) (n : Fin k → ℕ),
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℂ) ^ (k - S.card) *
      ∑ f : Fin k → Fin k, if ∀ i, f i ∈ S then (leadingConstant (n ∘ f) : ℂ) else 0) =
      (k.factorial : ℂ) * (leadingConstant n : ℂ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_07792.main := by
  classical
  intro h₁ ⟨hpol, hmodel⟩ rh k n hn
  let P := (Finset.univ : Finset (Fin k)).powerset
  let c (S : Finset (Fin k)) := (-1 : ℂ) ^ (k - S.card)
  let a (T : ℝ) := T / (2 * Real.pi)
  let L (T : ℝ) := Real.log (a T)
  let u (γ : ℝ) (j : Fin k) := iteratedDeriv (n j) riemannZeta (1 / 2 + γ * I)
  let w (γ : ℝ) := (zeroMultiplicity γ : ℂ)
  let x (T γ : ℝ) (j : Fin k) := u γ j / (L T : ℂ) ^ (n j)
  let D (S : Finset (Fin k)) (T : ℝ) :=
    (∑ᶠ γ ∈ zeroOrdinates T, w γ * (∑ j ∈ S, x T γ j) ^ k) / ((a T * L T : ℝ) : ℂ)
  let B (S : Finset (Fin k)) := ∑ f : Fin k → Fin k,
    if ∀ i, f i ∈ S then (leadingConstant (n ∘ f) : ℂ) else 0
  let N (T : ℝ) := mixedMoment n T / ((a T * L T ^ (∑ j, n j + 1) : ℝ) : ℂ)
  have hlim : Tendsto (fun T => ∑ S ∈ P, c S * D S T) atTop
      (nhds ((k.factorial : ℂ) * (leadingConstant n : ℂ))) := by
    have h := finite_limits P (fun S T => c S * D S T) (fun S => c S * B S)
      (fun S _ => (tendsto_const_nhds (x := c S)).mul (h₁ rh k n hn S))
    have hm : (∑ S ∈ P, c S * B S) = (k.factorial : ℂ) * (leadingConstant n : ℂ) := hmodel k n
    rwa [hm] at h
  have hnorm : Tendsto (fun T => (k.factorial : ℂ) * N T) atTop
      (nhds ((k.factorial : ℂ) * (leadingConstant n : ℂ))) := by
    refine hlim.congr fun T => ?_
    have hf := ordinate_finite T
    let U := hf.toFinset
    change (∑ S ∈ P, c S * D S T) = (k.factorial : ℂ) * N T
    have hd (S : Finset (Fin k)) : D S T =
        (∑ γ ∈ U, w γ * (∑ j ∈ S, x T γ j) ^ k) / ((a T : ℂ) * (L T : ℂ)) := by
      dsimp only [D, U]
      rw [finsum_mem_eq_finite_toFinset_sum _ hf, Complex.ofReal_mul]
    simp_rw [hd]
    rw [weighted_polarization U k w (x T) _ (hpol k)]
    have ht := normalized_product U n w u (L T : ℂ) (a T : ℂ)
    unfold N mixedMoment
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Complex.ofReal_mul, Complex.ofReal_pow]
    exact congrArg (fun y : ℂ => (k.factorial : ℂ) * y) ht
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hN : Tendsto N atTop (nhds (leadingConstant n : ℂ)) := by
    have h := (tendsto_const_nhds (x := (k.factorial : ℂ)⁻¹)).mul hnorm
    simpa only [← mul_assoc, inv_mul_cancel₀ hk, one_mul] using h
  apply isEquivalent_of_tendsto_one
  have h := hN.div_const (leadingConstant n : ℂ)
  rw [div_self (leading_ne_zero n)] at h
  refine h.congr fun T => ?_
  change N T / (leadingConstant n : ℂ) = mixedMoment n T / mainTerm n T
  unfold N a L
  rw [mainTerm, mul_assoc, Complex.ofReal_mul (leadingConstant n), div_div, mul_comm]

end OMA.R_arxiv_2509_07792_R2
