import FormalConjectures.ErdosProblems.«1095»
import Mathlib

-- Assembled from closed R1 tree of Erdos1095.erdos_1095.variants.lower_solved (PR lane, 36 family pts)
-- 0 @[simp], 0 instances, 0 private/public name overlaps (aside from OMA.solution).
-- Every piece is section-wrapped so all `open ... renaming ...` and `open scoped` remain isolated.

-- === R1 (reductions/Erdos1095.erdos_1095.variants.lower_solved.R1.lean) ===
section OMAWrap_R1
/-! The moderate-range obstruction and the two counting estimates in
Konyagin's proof. We derive the rational-approximation condition from
Lucas's theorem, and use Vandermonde's identity to give an admissible
index for the Erdős–Selfridge function. -/

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1

open Filter Asymptotics
open scoped BigOperators

private theorem admissible_nonempty (k : ℕ) (hk : 0 < k) :
    {m : ℕ | k + 1 < m ∧ k < (m.choose k).minFac}.Nonempty := by
  classical
  let F := (k + 2).factorial
  let L := F * F
  have hF : 2 ≤ F := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (by omega))
  have hL : 1 < L := by dsimp [L]; nlinarith
  have hchoose : 1 < (L + k).choose k := by
    have hmon := Nat.choose_le_choose k (show k + 1 ≤ L + k by omega)
    rw [Nat.choose_succ_self_right] at hmon
    omega
  refine ⟨L + k, by omega, ?_⟩
  by_contra! hmin
  let p := ((L + k).choose k).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ≤ k := hmin
  have hpF : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
  have hterm (j : ℕ) (hj : j < k) : p ∣ L.choose (j + 1) := by
    have hjF : j + 1 ∣ F := Nat.dvd_factorial (Nat.succ_pos _) (by omega)
    have hjp : (j + 1) * p ∣ L := Nat.mul_dvd_mul hjF hpF
    have hL' : L - 1 + 1 = L := by omega
    have hidentity := Nat.add_one_mul_choose_eq (L - 1) j
    rw [hL', mul_comm (L.choose (j + 1))] at hidentity
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos j)
    rw [← hidentity]
    exact dvd_mul_of_dvd_left hjp _
  have hexpand :
      (L + k).choose k = (∑ j ∈ Finset.range k, L.choose (j + 1) * k.choose (k - (j + 1))) + 1 := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    simp
  have hsum : p ∣ ∑ j ∈ Finset.range k, L.choose (j + 1) * k.choose (k - (j + 1)) := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (hterm j (Finset.mem_range.mp hj)) _
  have hdvd : p ∣ (L + k).choose k := Nat.minFac_dvd _
  rw [hexpand] at hdvd
  have hdvd1 : p ∣ 1 := (Nat.dvd_add_iff_right hsum).2 hdvd
  exact hp.not_dvd_one hdvd1

private theorem rational_approximation {k n p u w : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ n.choose k) (hu : u = w * p) (hw : k / p + 1 = w) :
    ∃ v : ℕ, n * w < v * u ∧ v * u ≤ n * w + w * (u - k) := by
  have hdigit : k % p ≤ n % p := by
    by_contra! h
    let _ : Fact p.Prime := ⟨hp⟩
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
    rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
    exact hndvd (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod))
  have hk := Nat.mod_add_div k p
  have hn := Nat.mod_add_div n p
  have hlt := Nat.mod_lt n hp.pos
  let v := n / p + 1
  have hv : v * p = n + (p - n % p) := by
    dsimp [v]
    rw [Nat.add_mul, one_mul, mul_comm (n / p)]
    omega
  have hk' : u = k + (p - k % p) := by
    rw [hu, ← hw, Nat.add_mul, one_mul, mul_comm (k / p)]
    have := Nat.mod_lt k hp.pos
    omega
  refine ⟨v, ?_, ?_⟩
  · have hwpos : 0 < w := hw ▸ Nat.succ_pos (k / p)
    have hnv : n < v * p := by omega
    calc
      n * w = w * n := Nat.mul_comm _ _
      _ < w * (v * p) := Nat.mul_lt_mul_of_pos_left hnv hwpos
      _ = v * u := by rw [hu, mul_left_comm]
  · have hnv : v * p ≤ n + (u - k) := by omega
    calc
      v * u = w * (v * p) := by rw [hu, mul_left_comm]
      _ ≤ w * (n + (u - k)) := Nat.mul_le_mul_left w hnv
      _ = n * w + w * (u - k) := by rw [Nat.mul_add, mul_comm w n]

/-- Small-prime divisibility below the cubic threshold. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k + 1 < n → n < k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k

/-- A short interval contains many multiples of primes with small multipliers. -/
def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∃ U : Finset ℕ,
    d * (k : ℝ) ^ (3 / 4 : ℝ) ≤ U.card ∧
    ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ p w : ℕ, p.Prime ∧ p ≤ k ∧ 2 ≤ w ∧
        (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧ u = w * p ∧ k / p + 1 = w

/-- For subexponential n in the long range, too few nearby u admit
a rational approximation from above with a small denominator. -/
def H3 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 3 ≤ n →
      (n : ℝ) < Real.exp (c * Real.log k ^ 2) →
      ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
        ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
          n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
        (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ)

theorem main : H1 → H2 → H3 → type_of% @Erdos1095.erdos_1095.variants.lower_solved := by
  intro hmoderate hdense hsparse
  obtain ⟨d, hd, hdense⟩ := hdense
  obtain ⟨c, hc, hsparse⟩ := hsparse d hd
  refine ⟨c, hc, IsBigO.of_bound 1 ?_⟩
  filter_upwards [hmoderate, hdense, hsparse, eventually_ge_atTop (1 : ℕ)] with k hm hdense hsparse hk
  have hmem : Erdos1095.g k ∈ {m : ℕ | k + 1 < m ∧ k < (m.choose k).minFac} :=
    Nat.sInf_mem (admissible_nonempty k hk)
  obtain ⟨hg, hfac⟩ := hmem
  have hbound : Real.exp (c * Real.log k ^ 2) ≤ (Erdos1095.g k : ℝ) := by
    by_contra! hs
    let n := Erdos1095.g k
    have hn (p : ℕ) (hp : p.Prime) (hpk : p ≤ k) : ¬ p ∣ n.choose k := fun hpd ↦
      (not_le_of_gt hfac) ((Nat.minFac_le_of_dvd hp.two_le hpd).trans hpk)
    by_cases hcut : n < k ^ 3
    · obtain ⟨p, hp, hpk, hpd⟩ := hm n hg hcut
      exact hn p hp hpk hpd
    · obtain ⟨U, hcard, hU⟩ := hdense
      apply (not_lt_of_ge hcard)
      apply hsparse n (Nat.le_of_not_gt hcut) hs U
      intro u hu
      obtain ⟨hku, hub, p, w, hp, hpk, hw, hwb, hprod, hquot⟩ := hU u hu
      obtain ⟨v, hv, hv'⟩ := rational_approximation hp (hn p hp hpk) hprod hquot
      exact ⟨hku, hub, v, w, hw, hwb, hv, hv'⟩
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), one_mul] using hbound

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1
end OMAWrap_R1

-- === H3 (proofs/Erdos1095.erdos_1095.variants.lower_solved.R1.H3.lean) ===
section OMAWrap_H3
/-! Erdős 1095 `lower_solved`, hypothesis H3: definitions.

`H3stmt` is the reduction's `H3`, copied verbatim.
`KonyaginThm` is a weakened form of Konyagin's integer-point theorem (Mathematika 46 (1999),
Theorem 2 (4)), in the λ-form of van Doorn–Tang (arXiv:2606.19863, Theorem 4.1): the exponents
`1/(2r-1)`, `1/(r-1)`, `1/(2r)` are replaced by `1/(3r-2)`, `1/(2r-2)`, `1/(3r-1)`. -/

open Filter Real

namespace OMA.E1095

/-- Verbatim copy of `H3` from `reductions/Erdos1095.erdos_1095.variants.lower_solved.R1.lean`. -/
def H3stmt : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 3 ≤ n →
      (n : ℝ) < Real.exp (c * Real.log k ^ 2) →
      ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
        ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
          n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
        (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ)

/-- The three Konyagin terms (with the weakened exponents). -/
noncomputable def konT (r : ℕ) (W δ lam Dr Dr1 : ℝ) : ℝ :=
  (Dr * lam ^ r * W ^ 2) ^ ((3 * (r : ℝ) - 2)⁻¹) +
  (δ * W ^ 2 / (Dr * lam ^ r)) ^ ((2 * (r : ℝ) - 2)⁻¹) +
  (Dr1 * lam * W ^ 2 / Dr) ^ ((3 * (r : ℝ) - 1)⁻¹)

/-- Konyagin's theorem on integer points close to rationals of small height near a smooth curve. -/
def KonyaginThm : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ N W δ lam Dr Dr1 : ℝ, 0 < N → 1 ≤ W → 0 < δ → 1 ≤ lam →
    0 < Dr → 0 < Dr1 → ∀ f : ℝ → ℝ, ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)) →
    (∀ x ∈ Set.Icc (0 : ℝ) N, Dr / 2 ≤ |deriv^[r] f x| ∧ |deriv^[r] f x| ≤ Dr ∧
        |deriv^[r + 1] f x| ≤ Dr1) →
    ∀ S : Finset ℤ, (∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N ∧
        ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ W ∧ |f u - (v : ℝ) / w| < δ) →
    (S.card : ℝ) ≤ C * N * konT r W δ lam Dr Dr1 + C * r * lam

/-- Iterated derivatives of `x ↦ n / (x + k)`. -/
theorem iter_deriv_recip (n k : ℝ) (j : ℕ) (x : ℝ) :
    deriv^[j] (fun y : ℝ => n * (y + k)⁻¹) x = n * ((-1) ^ j * j.factorial * (x + k) ^ (-1 - j : ℤ)) := by
  have h1 : ∀ j : ℕ, deriv^[j] (fun y : ℝ => n * (y + k)⁻¹) =
      fun y => n * deriv^[j] (fun y : ℝ => (1 * y + k)⁻¹) y := by
    intro j
    induction j with
    | zero => funext y; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      rw [Function.iterate_succ_apply']
      exact congrFun (deriv_const_mul_field' (v := fun y : ℝ => deriv^[j] (fun y : ℝ => (1 * y + k)⁻¹) y) n) y
  rw [h1, iter_deriv_inv_linear]
  simp

end OMA.E1095


/-! Konyagin, algebraic step: moments against polynomials, binomial shift. -/

open Polynomial Finset

namespace OMA.E1095.Kon

/-- Power moment of `b` at nodes `y`. -/
noncomputable def mom {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (p : ℕ) : ℝ :=
  ∑ i, b i * (y i : ℝ) ^ p

theorem mom_poly_le {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (s : ℕ)
    (hv : ∀ p < s, mom b y p = 0) (Q : ℝ[X]) (hQ : Q.natDegree ≤ s) :
    ∑ i, b i * Q.eval (y i : ℝ) = Q.coeff s * mom b y s := by
  have h1 : ∀ i, b i * Q.eval (y i : ℝ) =
      ∑ p ∈ range (s + 1), Q.coeff p * (b i * (y i : ℝ) ^ p) := by
    intro i
    rw [eval_eq_sum_range' (n := s + 1) (by omega), mul_sum]
    exact sum_congr rfl (fun p _ => by ring)
  rw [sum_congr rfl (fun i _ => h1 i), sum_comm, sum_range_succ]
  have h0 : ∑ p ∈ range s, ∑ i, Q.coeff p * (b i * (y i : ℝ) ^ p) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [← mul_sum]
    have := hv p (mem_range.1 hp)
    unfold mom at this
    rw [this, mul_zero]
  rw [h0, zero_add, ← mul_sum]
  rfl

theorem mom_poly_lt {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (s : ℕ)
    (hv : ∀ p < s, mom b y p = 0) (Q : ℝ[X]) (hQ : Q.natDegree < s) :
    ∑ i, b i * Q.eval (y i : ℝ) = 0 := by
  rw [mom_poly_le b y s hv Q hQ.le, coeff_eq_zero_of_natDegree_lt hQ, zero_mul]

theorem choose_eq_eval (y e : ℕ) :
    ((y.choose e : ℕ) : ℝ) = (descPochhammer ℝ e).eval (y : ℝ) / (e.factorial : ℝ) := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- The binomial shift: from a vector whose first nonzero moment is `s = r + e`, multiplying
by `C(y, e)` gives a vector whose moments below `r` vanish and whose binomial `r`-moment is nonzero. -/
theorem shift_moments {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (r e : ℕ)
    (hv : ∀ p < r + e, mom b y p = 0) (hs : mom b y (r + e) ≠ 0) :
    (∀ p < r, ∑ i, b i * ((y i).choose e : ℝ) * (y i : ℝ) ^ p = 0) ∧
    ∑ i, b i * ((y i).choose e : ℝ) * ((y i).choose r : ℝ) ≠ 0 := by
  have hfe : (e.factorial : ℝ) ≠ 0 := by positivity
  have hfr : (r.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · intro p hp
    have hdeg : (descPochhammer ℝ e * X ^ p).natDegree < r + e := by
      rw [(monic_descPochhammer ℝ e).natDegree_mul' (by simp), descPochhammer_natDegree,
        natDegree_X_pow]
      omega
    have h := mom_poly_lt b y (r + e) hv _ hdeg
    have e1 : ∀ i, b i * ((y i).choose e : ℝ) * (y i : ℝ) ^ p =
        (b i * (descPochhammer ℝ e * X ^ p).eval (y i : ℝ)) / e.factorial := by
      intro i
      rw [choose_eq_eval, eval_mul, eval_pow, eval_X]
      ring
    rw [sum_congr rfl (fun i _ => e1 i), ← sum_div, h, zero_div]
  · have hm : (descPochhammer ℝ e * descPochhammer ℝ r).Monic :=
      (monic_descPochhammer ℝ e).mul (monic_descPochhammer ℝ r)
    have hdeg : (descPochhammer ℝ e * descPochhammer ℝ r).natDegree = r + e := by
      rw [(monic_descPochhammer ℝ e).natDegree_mul (monic_descPochhammer ℝ r),
        descPochhammer_natDegree, descPochhammer_natDegree]
      ring
    have h := mom_poly_le b y (r + e) hv _ hdeg.le
    rw [← hdeg, hm.coeff_natDegree, one_mul, hdeg] at h
    have e1 : ∀ i, b i * ((y i).choose e : ℝ) * ((y i).choose r : ℝ) =
        (b i * (descPochhammer ℝ e * descPochhammer ℝ r).eval (y i : ℝ)) /
          (e.factorial * r.factorial) := by
      intro i
      rw [choose_eq_eval, choose_eq_eval, eval_mul]
      field_simp
    rw [sum_congr rfl (fun i _ => e1 i), ← sum_div, h]
    exact div_ne_zero hs (mul_ne_zero hfe hfr)

/-- Vandermonde: a nonzero vector has a nonzero moment below the number of (distinct) nodes. -/
theorem exists_mom_ne {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (hy : Function.Injective y)
    (hb : b ≠ 0) : ∃ p < n, mom b y p ≠ 0 := by
  by_contra h
  push_neg at h
  apply hb
  have hdet : (Matrix.vandermonde (fun i => (y i : ℝ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact hy (by simpa using hij)
  apply Matrix.eq_zero_of_vecMul_eq_zero hdet
  funext j
  have := h j j.isLt
  unfold mom at this
  simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  exact this

end OMA.E1095.Kon


/-! Konyagin, step: Siegel's lemma by pigeonhole, for the binomial moments. -/

open Finset

namespace OMA.E1095.Kon

theorem siegel (n r : ℕ) (hr : 1 ≤ r) (hn : 2 * r ≤ n) (y w : Fin n → ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hP : ∏ p ∈ range r, (∑ i, w i * (y i).choose p + 1) ≤ H ^ r) :
    ∃ a : Fin n → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
      ∀ p < r, ∑ i, a i * ((w i : ℤ) * ((y i).choose p : ℤ)) = 0 := by
  classical
  set S : ℕ → ℕ := fun p => ∑ i, w i * (y i).choose p with hS
  let g : (Fin n → ℕ) → (Fin r → ℕ) := fun x p => ∑ i, x i * (w i * (y i).choose p)
  let A : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => range (H + 1))
  let B : Finset (Fin r → ℕ) := Fintype.piFinset (fun p : Fin r => range (H * S p + 1))
  have hmaps : ∀ x ∈ A, g x ∈ B := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro p
    rw [mem_range, Nat.lt_succ_iff]
    simp only [g, hS]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have := mem_range.1 (hx i)
    exact Nat.mul_le_mul_right _ (by omega)
  have hcard : B.card < A.card := by
    have cA : A.card = (H + 1) ^ n := by simp [A]
    have cB : B.card = ∏ p : Fin r, (H * S p + 1) := by simp [B]
    rw [cA, cB]
    have e1 : H ^ r * ∏ p ∈ range r, (S p + 1) = ∏ p : Fin r, (H * (S p + 1)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        Fin.prod_univ_eq_prod_range (fun p => S p + 1)]
    have h1 : ∏ p : Fin r, (H * S p + 1) ≤ H ^ r * ∏ p ∈ range r, (S p + 1) := by
      rw [e1]
      apply prod_le_prod'
      intro p _
      nlinarith
    have h2 : H ^ r * ∏ p ∈ range r, (S p + 1) ≤ H ^ n := by
      calc H ^ r * ∏ p ∈ range r, (S p + 1) ≤ H ^ r * H ^ r := Nat.mul_le_mul_left _ hP
        _ = H ^ (2 * r) := by ring
        _ ≤ H ^ n := Nat.pow_le_pow_right hH hn
    have h3 : H ^ n < (H + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  obtain ⟨x, hx, x', hx', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun i => (x i : ℤ) - x' i, ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · intro i
    rw [Fintype.mem_piFinset] at hx hx'
    have h1 := mem_range.1 (hx i)
    have h2 := mem_range.1 (hx' i)
    rw [abs_le]
    constructor <;> push_cast <;> omega
  · intro p hp
    have := congrFun heq ⟨p, hp⟩
    simp only [g] at this
    have h' : (∑ i, (x i : ℤ) * ((w i : ℤ) * ((y i).choose p : ℤ))) =
        ∑ i, (x' i : ℤ) * ((w i : ℤ) * ((y i).choose p : ℤ)) := by exact_mod_cast this
    simp only [sub_mul, sum_sub_distrib, h', sub_self]

end OMA.E1095.Kon


/-! Konyagin, step: Taylor expansion with Lagrange remainder in the `deriv^[p]` form. -/

open Real

namespace OMA.E1095.Kon

theorem taylor_bound (f : ℝ → ℝ) (r : ℕ) (N : ℝ)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)))
    (c h D1 : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hcN : c + h ≤ N)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) N, |deriv^[r + 1] f x| ≤ D1) :
    |f (c + h) - ∑ p ∈ Finset.range (r + 1), deriv^[p] f c * h ^ p / (p.factorial : ℝ)| ≤
      D1 * h ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0
    have : ∑ p ∈ Finset.range (r + 1), deriv^[p] f c * (0:ℝ) ^ p / (p.factorial : ℝ)
        = f c := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp
      · intro i _
        simp
    rw [add_zero, this]
    simp
  · have hsub : Set.Icc c (c + h) ⊆ Set.Ioo (-1) (N + 1) := by
      intro x hx
      constructor <;> linarith [hx.1, hx.2]
    have hopen : IsOpen (Set.Ioo (-1 : ℝ) (N + 1)) := isOpen_Ioo
    have hCA : ∀ x ∈ Set.Icc c (c + h), ContDiffAt ℝ (r + 1 : ℕ) f x := fun x hx =>
      (hf.contDiffAt (hopen.mem_nhds (hsub hx)))
    have heq : ∀ k : ℕ, k ≤ r + 1 → ∀ x ∈ Set.Icc c (c + h),
        iteratedDerivWithin k f (Set.Icc c (c + h)) x = deriv^[k] f x := by
      intro k hk x hx
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        ((hCA x hx).of_le (by exact_mod_cast hk)) hx, iteratedDeriv_eq_iterate]
    have hne : c ≠ c + h := by linarith
    have huI : Set.uIcc c (c + h) = Set.Icc c (c + h) := Set.uIcc_of_le (by linarith)
    have huO : Set.uIoo c (c + h) = Set.Ioo c (c + h) := by
      ext x; simp [Set.uIoo, Set.uIcc, min_eq_left (show c ≤ c + h by linarith),
        max_eq_right (show c ≤ c + h by linarith)]
    have hcd : ContDiffOn ℝ r f (Set.uIcc c (c + h)) := by
      rw [huI]
      exact (hf.mono hsub).of_le (by exact_mod_cast Nat.le_succ r)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin r f (Set.uIcc c (c + h)))
        (Set.uIoo c (c + h)) := by
      rw [huI, huO]
      have : DifferentiableOn ℝ (deriv^[r] f) (Set.Ioo c (c + h)) := by
        intro x hx
        have hx' : x ∈ Set.Icc c (c + h) := Set.Ioo_subset_Icc_self hx
        have hk : ∀ k : ℕ, k ≤ r → ContDiffOn ℝ ((r + 1 - k : ℕ) : ℕ∞) (deriv^[k] f)
            (Set.Ioo (-1) (N + 1)) := by
          intro k
          induction k with
          | zero => intro _; simpa using hf
          | succ k ih =>
            intro hk
            have := (ih (by omega)).deriv_of_isOpen hopen (m := ((r + 1 - (k + 1) : ℕ) : ℕ∞))
              (by
                have : r + 1 - (k + 1) + 1 = r + 1 - k := by omega
                exact_mod_cast this.le)
            rw [Function.iterate_succ_apply']
            exact this
        have h1 := (hk r le_rfl)
        simp at h1
        exact (((h1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds (hsub hx'))).differentiableWithinAt)
      refine this.congr ?_
      intro x hx
      exact heq r (Nat.le_succ r) x (Set.Ioo_subset_Icc_self hx)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange (n := r) hne hcd hdiff
    rw [huO] at hx'
    rw [huI] at hrem
    have hx'I : x' ∈ Set.Icc c (c + h) := Set.Ioo_subset_Icc_self hx'
    rw [heq (r + 1) le_rfl x' hx'I] at hrem
    have hT : taylorWithinEval f r (Set.Icc c (c + h)) c (c + h) =
        ∑ p ∈ Finset.range (r + 1), deriv^[p] f c * h ^ p / (p.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [heq k (by have := Finset.mem_range.1 hk; omega) c (Set.left_mem_Icc.2 (by linarith))]
      simp only [smul_eq_mul, add_sub_cancel_left]
      ring
    rw [hT] at hrem
    have hxD := hD x' ⟨by linarith [hx'I.1], by linarith [hx'I.2]⟩
    rw [hrem, add_sub_cancel_left, abs_div, abs_mul, abs_pow, abs_of_nonneg hpos.le,
      abs_of_pos (by positivity : (0:ℝ) < ((r+1).factorial : ℝ))]
    gcongr

end OMA.E1095.Kon


/-! Konyagin, step: a block of length `r X` (in a progression of step `l`) cannot contain `2r`
good points, under three smallness conditions. -/

open Finset Real

namespace OMA.E1095.Kon

theorem rX_pow_le (r p q : ℕ) (X : ℝ) (hX : 1 ≤ X) (hpq : p ≤ q) :
    ((r : ℝ) * X) ^ p / (p.factorial : ℝ) ≤ X ^ q * Real.exp r := by
  have h1 : ((r : ℝ) * X) ^ p / (p.factorial : ℝ) = X ^ p * ((r : ℝ) ^ p / (p.factorial : ℝ)) := by
    rw [mul_pow]; ring
  rw [h1]
  exact mul_le_mul (pow_le_pow_right₀ hX hpq) (Real.pow_div_factorial_le_exp (x := (r : ℝ)) (by positivity) p)
    (by positivity) (by positivity)

theorem choose_le_X (r y p q : ℕ) (X : ℝ) (hX : 1 ≤ X) (hy : (y : ℝ) ≤ r * X) (hpq : p ≤ q) :
    ((y.choose p : ℕ) : ℝ) ≤ X ^ q * Real.exp r := by
  calc ((y.choose p : ℕ) : ℝ) ≤ (y : ℝ) ^ p / (p.factorial : ℝ) := Nat.choose_le_pow_div p y
    _ ≤ ((r : ℝ) * X) ^ p / (p.factorial : ℝ) := by gcongr
    _ ≤ _ := rX_pow_le r p q X hX hpq

/-- Vanishing binomial moments imply vanishing power moments. -/
theorem bin_to_pow {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (s : ℕ)
    (hv : ∀ p < s, ∑ i, b i * ((y i).choose p : ℝ) = 0) : ∀ p < s, mom b y p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    have hlow : ∀ q < p, mom b y q = 0 := fun q hq => ih q hq (by omega)
    have h := mom_poly_le b y p hlow (descPochhammer ℝ p) (by rw [descPochhammer_natDegree])
    have hc : (descPochhammer ℝ p).coeff p = 1 := by
      have := (monic_descPochhammer ℝ p).coeff_natDegree
      rwa [descPochhammer_natDegree] at this
    rw [hc, one_mul] at h
    rw [← h]
    have e1 : ∀ i, b i * (descPochhammer ℝ p).eval (y i : ℝ) =
        (p.factorial : ℝ) * (b i * ((y i).choose p : ℝ)) := by
      intro i
      rw [choose_eq_eval]
      field_simp
    rw [sum_congr rfl (fun i _ => e1 i), ← mul_sum, hv p hp, mul_zero]

theorem block_vec (r : ℕ) (hr : 2 ≤ r) (W X : ℝ) (hW : 1 ≤ W) (hX : 1 ≤ X)
    (y : Fin (2 * r) → ℕ) (hy : Function.Injective y) (hyM : ∀ i, (y i : ℝ) ≤ r * X)
    (w : Fin (2 * r) → ℕ) (hw : ∀ i, 0 < w i) (hwW : ∀ i, (w i : ℝ) ≤ W) :
    ∃ a' : Fin (2 * r) → ℤ,
      (∀ i, |(a' i : ℝ)| ≤ 6 * r * W * Real.exp r ^ 2 * X ^ (2 * r - 2)) ∧
      (∀ p < r, mom (fun i => (a' i : ℝ) * w i) y p = 0) ∧
      (∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ)) ≠ 0 ∧
      mom (fun i => (a' i : ℝ) * w i) y r =
        (r.factorial : ℝ) * ((∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ) : ℤ) : ℝ) := by
  classical
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hW0 : 0 < W := by linarith
  have hX0 : 0 < X := by linarith
  have hE1 : 1 ≤ Real.exp r := Real.one_le_exp (by positivity)
  -- Siegel
  set G : ℝ := 3 * r * W * Real.exp r * X ^ (r - 1) with hG
  have hXr1 : 1 ≤ X ^ (r - 1) := one_le_pow₀ hX
  have hG1 : 1 ≤ G := by
    rw [hG]
    have : (1 : ℝ) ≤ 3 * r * W := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (3 * r * W) * Real.exp r * X ^ (r - 1) := by gcongr
  set H : ℕ := ⌈G⌉₊ with hHdef
  have hGH : G ≤ H := Nat.le_ceil G
  have hH2 : (H : ℝ) ≤ 2 * G := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ G)
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := le_trans hG1 hGH
    exact_mod_cast this
  have hP : ∏ p ∈ range r, (∑ i, w i * (y i).choose p + 1) ≤ H ^ r := by
    have hR : ((∏ p ∈ range r, (∑ i, w i * (y i).choose p + 1) : ℕ) : ℝ) ≤ ((H ^ r : ℕ) : ℝ) := by
      push_cast
      calc ∏ p ∈ range r, (∑ i, (w i : ℝ) * ((y i).choose p : ℝ) + 1)
          ≤ ∏ p ∈ range r, (H : ℝ) := by
            apply prod_le_prod (fun p _ => by positivity)
            intro p hp
            have hp' : p ≤ r - 1 := by have := mem_range.1 hp; omega
            have hsum : ∑ i, (w i : ℝ) * ((y i).choose p : ℝ) ≤
                ∑ _i : Fin (2 * r), W * (X ^ (r - 1) * Real.exp r) :=
              sum_le_sum (fun i _ => mul_le_mul (hwW i) (choose_le_X r (y i) p (r - 1) X hX (hyM i) hp')
                (by positivity) (by positivity))
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
            push_cast at hsum
            have : (1 : ℝ) ≤ r * W * Real.exp r * X ^ (r - 1) := by
              calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
                _ ≤ r * W * Real.exp r * X ^ (r - 1) := by gcongr; linarith
            nlinarith
        _ = (H : ℝ) ^ r := by rw [prod_const, card_range]
    exact_mod_cast hR
  obtain ⟨a, ha0, haH, hamom⟩ := siegel (2 * r) r (by omega) le_rfl y w H hH1 hP
  -- power moments of b = a w
  set b : Fin (2 * r) → ℝ := fun i => (a i : ℝ) * w i with hb
  have hbpow : ∀ p < r, mom b y p = 0 := by
    apply bin_to_pow
    intro p hp
    have := hamom p hp
    have h' : ((∑ i, a i * ((w i : ℤ) * ((y i).choose p : ℤ)) : ℤ) : ℝ) = 0 := by
      rw [this]; simp
    push_cast at h'
    rw [← h']
    exact sum_congr rfl (fun i _ => by simp only [hb]; ring)
  have hbne : b ≠ 0 := by
    intro h0
    apply ha0
    funext i
    have := congrFun h0 i
    simp only [hb, Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hw i).ne'
  have hex : ∃ p, p < 2 * r ∧ mom b y p ≠ 0 := by
    obtain ⟨p, hp, hp'⟩ := exists_mom_ne b y hy hbne
    exact ⟨p, hp, hp'⟩
  set s := Nat.find hex with hsdef
  have hs := Nat.find_spec hex
  rw [← hsdef] at hs
  have hsmin : ∀ p < s, mom b y p = 0 := by
    intro p hp
    have := Nat.find_min hex (hsdef ▸ hp)
    push_neg at this
    exact this (by omega)
  have hrs : r ≤ s := by
    by_contra h
    exact hs.2 (hbpow s (by omega))
  obtain ⟨e, he⟩ : ∃ e, s = r + e := ⟨s - r, by omega⟩
  have hre : r + e < 2 * r := by omega
  rw [he] at hsmin hs
  obtain ⟨P1, P2⟩ := shift_moments b y r e hsmin hs.2
  -- the shifted vector
  set a' : Fin (2 * r) → ℤ := fun i => a i * ((y i).choose e : ℤ) with ha'
  set Bint : ℤ := ∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ) with hBint
  have hBreal : (Bint : ℝ) = ∑ i, b i * ((y i).choose e : ℝ) * ((y i).choose r : ℝ) := by
    rw [hBint]; push_cast
    exact sum_congr rfl (fun i _ => by simp only [ha', hb]; push_cast; ring)
  have hBne : Bint ≠ 0 := by
    intro h0
    apply P2
    rw [← hBreal, h0, Int.cast_zero]
  have hB1 : (1 : ℝ) ≤ |(Bint : ℝ)| := by
    have := Int.one_le_abs hBne
    rw [← Int.cast_abs]; exact_mod_cast this
  set b' : Fin (2 * r) → ℝ := fun i => b i * ((y i).choose e : ℝ) with hb'
  have hb'a : ∀ i, b' i = (a' i : ℝ) * w i := by
    intro i; simp only [hb', hb, ha']; push_cast; ring
  have hb'mom : ∀ p < r, mom b' y p = 0 := by
    intro p hp
    have := P1 p hp
    rw [← this]
    rfl
  have hb'r : mom b' y r = (r.factorial : ℝ) * Bint := by
    have h := mom_poly_le b' y r hb'mom (descPochhammer ℝ r) (by rw [descPochhammer_natDegree])
    have hc : (descPochhammer ℝ r).coeff r = 1 := by
      have := (monic_descPochhammer ℝ r).coeff_natDegree
      rwa [descPochhammer_natDegree] at this
    rw [hc, one_mul] at h
    rw [← h, hBreal, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [choose_eq_eval (y i) r]
    simp only [hb']
    field_simp
  refine ⟨a', fun i => ?_, fun p hp => ?_, hBne, ?_⟩
  · simp only [ha']
    push_cast
    rw [abs_mul, Nat.abs_cast]
    have h1 : |(a i : ℝ)| ≤ 2 * (3 * r * W * Real.exp r * X ^ (r - 1)) :=
      le_trans (by exact_mod_cast haH i) hH2
    have h2 := choose_le_X r (y i) e (r - 1) X hX (hyM i) (by omega)
    have e2 : X ^ (2 * r - 2) = X ^ (r - 1) * X ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e2]
    calc |(a i : ℝ)| * ((y i).choose e : ℝ) ≤ 2 * (3 * r * W * Real.exp r * X ^ (r - 1)) *
          (X ^ (r - 1) * Real.exp r) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [← hb'mom p hp]
    exact congrArg (fun z => mom z y p) (funext fun i => (hb'a i).symm)
  · rw [← hb'r]
    exact congrArg (fun z => mom z y r) (funext fun i => (hb'a i).symm)


theorem sum_card_const {n : ℕ} (q : ℝ) : ∑ _i : Fin n, q = n * q := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The Taylor main term collapses to the `r`-th term. -/
theorem taylor_collapse (r : ℕ) (n : ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ) (d : ℕ → ℝ) (lr : ℝ)
    (hv : ∀ p < r, mom b y p = 0) (B : ℝ) (hB : mom b y r = (r.factorial : ℝ) * B) :
    ∑ i, b i * ∑ p ∈ range (r + 1), d p * (lr * y i) ^ p / (p.factorial : ℝ) =
      d r * lr ^ r * B := by
  have e1 : ∑ i, b i * ∑ p ∈ range (r + 1), d p * (lr * y i) ^ p / (p.factorial : ℝ) =
      ∑ p ∈ range (r + 1), d p * lr ^ p / (p.factorial : ℝ) * mom b y p := by
    simp only [mul_sum, mom]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    rw [mul_pow]; ring
  rw [e1, sum_range_succ, sum_eq_zero (fun p hp => by rw [hv p (mem_range.1 hp), mul_zero]),
    zero_add, hB]
  have : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Final arithmetic contradiction. -/
theorem final_step (Z : ℤ) (M0 Rs E Dl α : ℝ) (hZ : (Z : ℝ) = M0 + Rs - E)
    (hM0 : |M0| ≤ α) (hα : α ≤ 1 / 4) (hRs : |Rs| ≤ Dl / 8) (hE : |E| ≤ Dl / 8)
    (hDl : Dl ≤ 1 / 4) (hDl0 : 0 < Dl) (hlow : Dl / 2 ≤ |M0|) : False := by
  have h1 : |(Z : ℝ)| < 1 := by
    rw [hZ]
    have := abs_sub (M0 + Rs) E
    have := abs_add_le M0 Rs
    linarith
  have hZ0 : Z = 0 := by
    by_contra h
    have h2 := Int.one_le_abs h
    have : (1 : ℝ) ≤ |(Z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h2
    linarith
  rw [hZ0, Int.cast_zero] at hZ
  have e : M0 = E - Rs := by linarith
  have := abs_sub E Rs
  rw [e] at hlow
  linarith

theorem Y_ge_one (r : ℕ) (hr : 2 ≤ r) (W : ℝ) (hW : 1 ≤ W) :
    1 ≤ 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 := by
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ W ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ Real.exp r ^ 3 := one_le_pow₀ (Real.one_le_exp (by positivity))
  calc (1 : ℝ) ≤ 12 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

theorem block_false (r : ℕ) (hr : 2 ≤ r) (f : ℝ → ℝ) (N D D1 W δ X : ℝ)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)))
    (hder : ∀ x ∈ Set.Icc (0 : ℝ) N, D / 2 ≤ |deriv^[r] f x| ∧ |deriv^[r] f x| ≤ D ∧
        |deriv^[r + 1] f x| ≤ D1)
    (hD : 0 < D) (hW : 1 ≤ W) (hX : 1 ≤ X) (l : ℕ) (hl : 1 ≤ l) (c : ℤ) (hc : 0 ≤ c)
    (y : Fin (2 * r) → ℕ) (hy : Function.Injective y) (hyM : ∀ i, (y i : ℝ) ≤ r * X)
    (hyN : ∀ i, ((c : ℝ) + l * y i) ≤ N)
    (v : Fin (2 * r) → ℤ) (w : Fin (2 * r) → ℕ) (hw : ∀ i, 0 < w i) (hwW : ∀ i, (w i : ℝ) ≤ W)
    (hgood : ∀ i, |f ((c : ℝ) + l * y i) - v i / w i| < δ)
    (hA : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) ≤ 1 / 4)
    (hB : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ (r + 1) * D1) * X ^ (3 * r - 1) ≤
      (l : ℝ) ^ r * D / 8)
    (hC : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * δ * X ^ (2 * r - 2) ≤ (l : ℝ) ^ r * D / 8) :
    False := by
  have hW0 : 0 < W := by linarith
  have hX0 : 0 < X := by linarith
  have hE1 : 1 ≤ Real.exp r := Real.one_le_exp (by positivity)
  have hcN : (c : ℝ) ≤ N := by
    have := hyN ⟨0, by omega⟩
    have : (0 : ℝ) ≤ l * y ⟨0, by omega⟩ := by positivity
    linarith
  have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hcI : (c : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨hc0, hcN⟩
  have hD1 : 0 ≤ D1 := le_trans (abs_nonneg _) (hder c hcI).2.2
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hgood ⟨0, by omega⟩).le
  obtain ⟨a', ha'K, hmom, hBne, hBr⟩ := block_vec r hr W X hW hX y hy hyM w hw hwW
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * r * W * Real.exp r ^ 2 * X ^ (2 * r - 2) := ⟨_, rfl⟩
  obtain ⟨Bint, hBint⟩ : ∃ B : ℤ, B = ∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ) := ⟨_, rfl⟩
  rw [← hBint] at hBne hBr
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (2 * r) → ℝ, b' = fun i => (a' i : ℝ) * w i := ⟨_, rfl⟩
  rw [← hb'] at hmom hBr
  have hb'K : ∀ i, |b' i| ≤ K * W := by
    intro i
    rw [hb', abs_mul, Nat.abs_cast, hK]
    exact mul_le_mul (ha'K i) (hwW i) (by positivity) (by positivity)
  have hK2 : 2 * r * (K * W) = 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 2 * X ^ (2 * r - 2) := by
    rw [hK]; ring
  have hK0 : 0 ≤ K * W := le_trans (abs_nonneg _) (hb'K ⟨0, by omega⟩)
  -- Taylor
  obtain ⟨T, hT⟩ : ∃ T : Fin (2 * r) → ℝ, T = fun i =>
      ∑ p ∈ range (r + 1), deriv^[p] f c * ((l : ℝ) * y i) ^ p / (p.factorial : ℝ) := ⟨_, rfl⟩
  have hTay : ∀ i, |f ((c : ℝ) + l * y i) - T i| ≤
      D1 * ((l : ℝ) * y i) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    intro i
    rw [hT]
    exact taylor_bound f r N hf c (l * y i) D1 hc0 (by positivity) (hyN i)
      (fun x hx => (hder x hx).2.2)
  have hsumT : ∑ i, b' i * T i = deriv^[r] f c * (l : ℝ) ^ r * Bint := by
    rw [hT]
    exact taylor_collapse r (2 * r) b' y (fun p => deriv^[p] f c) l hmom Bint hBr
  -- remainder
  have hRs : |∑ i, b' i * (f ((c : ℝ) + l * y i) - T i)| ≤ (l : ℝ) ^ r * D / 8 := by
    refine le_trans ?_ hB
    have hi : ∀ i, |b' i * (f ((c : ℝ) + l * y i) - T i)| ≤
        K * W * (D1 * ((l : ℝ) ^ (r + 1) * (X ^ (r + 1) * Real.exp r))) := by
      intro i
      rw [abs_mul]
      apply mul_le_mul (hb'K i) _ (abs_nonneg _) hK0
      refine (hTay i).trans ?_
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hD1
      rw [mul_pow, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (y i : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
            ((r : ℝ) * X) ^ (r + 1) / ((r + 1).factorial : ℝ) := by gcongr; exact hyM i
        _ ≤ _ := rX_pow_le r (r + 1) (r + 1) X hX le_rfl
    calc _ ≤ ∑ i, |b' i * (f ((c : ℝ) + l * y i) - T i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * r), K * W * (D1 * ((l : ℝ) ^ (r + 1) * (X ^ (r + 1) * Real.exp r))) :=
          sum_le_sum (fun i _ => hi i)
      _ = 2 * r * (K * W) * (D1 * ((l : ℝ) ^ (r + 1) * (X ^ (r + 1) * Real.exp r))) := by
          rw [sum_card_const]; push_cast; ring
      _ = _ := by
          rw [hK2]
          have : X ^ (3 * r - 1) = X ^ (2 * r - 2) * X ^ (r + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
  -- approximation error
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = ∑ i, a' i * v i := ⟨_, rfl⟩
  have hE : |∑ i, b' i * f ((c : ℝ) + l * y i) - Z| ≤ (l : ℝ) ^ r * D / 8 := by
    refine le_trans ?_ hC
    have e1 : ∑ i, b' i * f ((c : ℝ) + l * y i) - Z =
        ∑ i, (a' i : ℝ) * w i * (f ((c : ℝ) + l * y i) - v i / w i) := by
      rw [hZ]; push_cast
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [hb']
      have : (w i : ℝ) ≠ 0 := by exact_mod_cast (hw i).ne'
      field_simp
    rw [e1]
    have hi : ∀ i, |(a' i : ℝ) * w i * (f ((c : ℝ) + l * y i) - v i / w i)| ≤ K * W * δ := by
      intro i
      rw [abs_mul]
      have : |(a' i : ℝ) * w i| ≤ K * W := by
        have := hb'K i; rw [hb'] at this; exact this
      exact mul_le_mul this (hgood i).le (abs_nonneg _) hK0
    calc _ ≤ ∑ i, |(a' i : ℝ) * w i * (f ((c : ℝ) + l * y i) - v i / w i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * r), K * W * δ := sum_le_sum (fun i _ => hi i)
      _ = 2 * r * (K * W) * δ := by rw [sum_card_const]; push_cast; ring
      _ = (12 * (r : ℝ) ^ 2 * W ^ 2 * X ^ (2 * r - 2) * δ) * Real.exp r ^ 2 := by rw [hK2]; ring
      _ ≤ (12 * (r : ℝ) ^ 2 * W ^ 2 * X ^ (2 * r - 2) * δ) * Real.exp r ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by norm_num)) (by positivity)
      _ = _ := by ring
  -- main term
  have hBbd : |(Bint : ℝ)| ≤ 2 * r * (K * W) * (X ^ r * Real.exp r) := by
    have hBreal : (Bint : ℝ) = ∑ i, b' i * ((y i).choose r : ℝ) := by
      rw [hBint, hb']; push_cast
      exact sum_congr rfl (fun i _ => by ring)
    rw [hBreal]
    calc _ ≤ ∑ i, |b' i * ((y i).choose r : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * r), K * W * (X ^ r * Real.exp r) := by
          apply sum_le_sum
          intro i _
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (hb'K i) (choose_le_X r (y i) r r X hX (hyM i) le_rfl) (by positivity)
            hK0
      _ = _ := by rw [sum_card_const]; push_cast; ring
  have hdr : |deriv^[r] f c| ≤ D := (hder c hcI).2.1
  have hdr2 : D / 2 ≤ |deriv^[r] f c| := (hder c hcI).1
  have hlp : (0 : ℝ) < (l : ℝ) ^ r := by positivity
  have hmain : |deriv^[r] f c * (l : ℝ) ^ r * Bint| ≤
      12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hlp]
    rw [hK2] at hBbd
    have e3 : X ^ (3 * r - 2) = X ^ (2 * r - 2) * X ^ r := by
      rw [← pow_add]; congr 1; omega
    rw [e3]
    calc |deriv^[r] f c| * (l : ℝ) ^ r * |(Bint : ℝ)| ≤ D * (l : ℝ) ^ r *
          (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 2 * X ^ (2 * r - 2) * (X ^ r * Real.exp r)) := by
          gcongr
      _ = _ := by ring
  have hB1 : (1 : ℝ) ≤ |(Bint : ℝ)| := by
    have := Int.one_le_abs hBne
    rw [← Int.cast_abs]; exact_mod_cast this
  have hlow : (l : ℝ) ^ r * D / 2 ≤ |deriv^[r] f c * (l : ℝ) ^ r * Bint| := by
    rw [abs_mul, abs_mul, abs_of_pos hlp]
    have h1 : D / 2 * (l : ℝ) ^ r ≤ |deriv^[r] f c| * (l : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right hdr2 hlp.le
    have h2 : |deriv^[r] f c| * (l : ℝ) ^ r ≤ |deriv^[r] f c| * (l : ℝ) ^ r * |(Bint : ℝ)| := by
      have h0 : 0 ≤ |deriv^[r] f c| * (l : ℝ) ^ r := by positivity
      nlinarith
    linarith
  have hDl0 : 0 < (l : ℝ) ^ r * D := by positivity
  have hDl : (l : ℝ) ^ r * D ≤ 1 / 4 := by
    have hY := Y_ge_one r hr W hW
    have hXp : 1 ≤ X ^ (3 * r - 2) := one_le_pow₀ hX
    have h1 : (l : ℝ) ^ r * D ≤ 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) :=
      le_mul_of_one_le_left hDl0.le hY
    have h2 : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) ≤
        12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) :=
      le_mul_of_one_le_right (by positivity) hXp
    linarith
  have hsplit : (Z : ℝ) = deriv^[r] f c * (l : ℝ) ^ r * Bint +
      ∑ i, b' i * (f ((c : ℝ) + l * y i) - T i) - (∑ i, b' i * f ((c : ℝ) + l * y i) - Z) := by
    rw [← hsumT]
    simp only [mul_sub, sum_sub_distrib]
    ring
  exact final_step Z _ _ _ ((l : ℝ) ^ r * D) _ hsplit hmain hA hRs hE hDl hDl0 hlow

end OMA.E1095.Kon


/-! Konyagin, step: counting by residue classes mod `l` and blocks of length `L`. -/

namespace OMA.E1095.Kon

theorem block_count (S : Finset ℤ) (N : ℝ) (hN : 0 ≤ N) (hS : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N)
    (l L B : ℕ) (hl : 0 < l) (hL : 0 < L)
    (hblock : ∀ c : ℤ, 0 ≤ c →
      (S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y)).card ≤ B) :
    (S.card : ℝ) ≤ B * (N / L + l) := by
  set K : ℕ := ⌊N / ((l : ℝ) * L)⌋₊ with hK
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hsub : S ⊆ (Finset.range l ×ˢ Finset.range (K + 1)).biUnion
      (fun p : ℕ × ℕ => S.filter (fun u => ∃ y : ℕ, y < L ∧
        u = ((p.1 : ℤ) + (l : ℤ) * L * p.2) + (l : ℤ) * y)) := by
    intro u hu
    obtain ⟨h0, hN'⟩ := hS u hu
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have h1 : n = n % l + l * (n / l) := (Nat.mod_add_div n l).symm
    have h2 : n / l = n / l % L + L * (n / l / L) := (Nat.mod_add_div (n / l) L).symm
    have h3 : n = n % l + l * L * (n / l / L) + l * (n / l % L) := by
      generalize n / l / L = a at *
      generalize n / l % L = b at *
      generalize n / l = q at *
      generalize n % l = r at *
      subst h2
      nlinarith
    have hk : n / l / L ≤ K := by
      rw [hK]
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity)]
      have a1 : n / l / L * L ≤ n / l := Nat.div_mul_le_self _ _
      have a2 : n / l * l ≤ n := Nat.div_mul_le_self _ _
      have a3 : n / l / L * L * l ≤ n := le_trans (Nat.mul_le_mul_right l a1) a2
      have a4 : ((n / l / L * L * l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast a3
      push_cast at a4
      push_cast at hN'
      nlinarith
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨(n % l, n / l / L), ⟨Nat.mod_lt _ hl, by simp only; omega⟩, hu, n / l % L,
      Nat.mod_lt _ hL, ?_⟩
    simp only
    exact_mod_cast h3
  have hcard : S.card ≤ (l * (K + 1)) * B := by
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_card_nsmul _ _ B (fun p _ => hblock _ (by positivity))
      _ = _ := by simp
  have hKle : (K : ℝ) ≤ N / ((l : ℝ) * L) := Nat.floor_le (by positivity)
  have hc : (S.card : ℝ) ≤ (l * (K + 1) : ℕ) * B := by exact_mod_cast hcard
  push_cast at hc
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  calc (S.card : ℝ) ≤ l * (K + 1) * B := hc
    _ ≤ l * (N / ((l : ℝ) * L) + 1) * B := by gcongr
    _ = B * (N / L + l) := by field_simp

end OMA.E1095.Kon


/-! Konyagin, final assembly: `konyagin : KonyaginThm`. -/

open Finset Real

namespace OMA.E1095.Kon

/-- From `X ≤ 1 / z^{1/k}` get `z X^k ≤ 1`. -/
theorem pow_le_of_le_rpow (k : ℕ) (hk : 0 < k) (kr : ℝ) (hkr : (k : ℝ) = kr) (z X : ℝ)
    (hz : 0 < z) (hX : 0 ≤ X) (h : X * z ^ kr⁻¹ ≤ 1) : z * X ^ k ≤ 1 := by
  have hq : (z ^ kr⁻¹) ^ k = z := by
    rw [← hkr]; exact Real.rpow_inv_natCast_pow hz.le hk.ne'
  have h1 : (X * z ^ kr⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) h
  rw [mul_pow, hq] at h1
  linarith

theorem term_bound (K Q Q' k c : ℝ) (hk : 0 < k) (hK0 : 0 ≤ K) (hK : K ≤ Real.exp (c * k))
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Q') : (K * Q) ^ k⁻¹ ≤ Real.exp c * Q' ^ k⁻¹ := by
  rw [Real.mul_rpow hK0 hQ0]
  apply mul_le_mul _ (Real.rpow_le_rpow hQ0 hQ (by positivity)) (by positivity) (by positivity)
  calc K ^ k⁻¹ ≤ (Real.exp (c * k)) ^ k⁻¹ := Real.rpow_le_rpow hK0 hK (by positivity)
    _ = Real.exp c := by rw [← Real.exp_mul]; congr 1; field_simp

theorem exp_four_ge : (96 : ℝ) ≤ Real.exp 5 ∧ (48 : ℝ) ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h0 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  constructor
  · rw [e5]; nlinarith [pow_le_pow_left₀ (by norm_num) h0 5]
  · rw [e4]; nlinarith [pow_le_pow_left₀ (by norm_num) h0 4]

theorem nat_le_exp (r : ℕ) : (r : ℝ) ≤ Real.exp r := by
  have := Real.add_one_le_exp (r : ℝ); linarith

theorem sq_le_exp (r : ℕ) : (r : ℝ) ^ 2 ≤ Real.exp (2 * r) := by
  rw [show (2 : ℝ) * r = r + r by ring, Real.exp_add, sq]
  exact mul_le_mul (nat_le_exp r) (nat_le_exp r) (by positivity) (by positivity)

theorem two_pow_le_exp (r : ℕ) : (2 : ℝ) ^ r ≤ Real.exp r := by
  rw [← Real.exp_one_rpow, Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) r

/-- No block of length `L ≤ r X` contains `2r` good points. -/
theorem block_le (r : ℕ) (hr : 2 ≤ r) (f : ℝ → ℝ) (N D D1 W δ X : ℝ)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)))
    (hder : ∀ x ∈ Set.Icc (0 : ℝ) N, D / 2 ≤ |deriv^[r] f x| ∧ |deriv^[r] f x| ≤ D ∧
        |deriv^[r + 1] f x| ≤ D1)
    (hD : 0 < D) (hW : 1 ≤ W) (hX : 1 ≤ X) (l : ℕ) (hl : 1 ≤ l) (L : ℕ) (hLX : (L : ℝ) ≤ r * X)
    (hA : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) ≤ 1 / 4)
    (hB : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ (r + 1) * D1) * X ^ (3 * r - 1) ≤
      (l : ℝ) ^ r * D / 8)
    (hC : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * δ * X ^ (2 * r - 2) ≤ (l : ℝ) ^ r * D / 8)
    (S : Finset ℤ) (hS : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N ∧
        ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ W ∧ |f u - (v : ℝ) / w| < δ)
    (c : ℤ) (hc : 0 ≤ c) :
    (S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y)).card ≤ 2 * r - 1 := by
  classical
  by_contra h
  have h2 : 2 * r ≤ (S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h2
  have hmem : ∀ i : Fin (2 * r), T.orderEmbOfFin hTcard i ∈
      S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y) :=
    fun i => hTsub (Finset.orderEmbOfFin_mem T hTcard i)
  have hY : ∀ i : Fin (2 * r), ∃ y : ℕ, y < L ∧ T.orderEmbOfFin hTcard i = c + (l : ℤ) * y :=
    fun i => (mem_filter.1 (hmem i)).2
  choose y hyL hyeq using hY
  have hS' : ∀ i : Fin (2 * r), ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ W ∧
      |f (T.orderEmbOfFin hTcard i) - (v : ℝ) / w| < δ :=
    fun i => (hS _ (mem_filter.1 (hmem i)).1).2.2
  choose v w hw hwW hgood using hS'
  have hcast : ∀ i, ((T.orderEmbOfFin hTcard i : ℤ) : ℝ) = (c : ℝ) + l * y i := by
    intro i; rw [hyeq i]; push_cast; ring
  have hyinj : Function.Injective y := by
    intro i j hij
    apply (T.orderEmbOfFin hTcard).injective
    rw [hyeq i, hyeq j, hij]
  apply block_false r hr f N D D1 W δ X hf hder hD hW hX l hl c hc y hyinj
    (fun i => le_trans (by exact_mod_cast (hyL i).le) hLX)
    (fun i => by rw [← hcast i]; exact (hS _ (mem_filter.1 (hmem i)).1).2.1)
    v w hw hwW (fun i => by rw [← hcast i]; exact hgood i) hA hB hC

/-- `|S| ≤ N + 1`. -/
theorem card_le_N (S : Finset ℤ) (N : ℝ) (hN : 0 ≤ N) (hS : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N) :
    (S.card : ℝ) ≤ N + 1 := by
  classical
  have := block_count S N hN hS 1 1 1 one_pos one_pos (by
    intro c _
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨y1, hy1, e1⟩ := (mem_filter.1 ha).2
    obtain ⟨y2, hy2, e2⟩ := (mem_filter.1 hb).2
    have : y1 = 0 := by omega
    have : y2 = 0 := by omega
    subst y1; subst y2
    rw [e1, e2])
  simpa using this

end OMA.E1095.Kon

namespace OMA.E1095

open Kon

theorem t_le_konT (r : ℕ) (hr : 2 ≤ r) (W δ lam Dr Dr1 : ℝ) (hW : 1 ≤ W) (hδ : 0 < δ)
    (hlam : 1 ≤ lam) (hDr : 0 < Dr) (hDr1 : 0 < Dr1) (l : ℕ) (hl1 : 1 ≤ l) (hll : (l : ℝ) ≤ lam)
    (hl2 : lam ≤ 2 * l) :
    (4 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 2)⁻¹ +
    (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ (r + 1) * Dr1) /
      ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 1)⁻¹ +
    (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * δ / ((l : ℝ) ^ r * Dr)) ^ (2 * (r : ℝ) - 2)⁻¹
      ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hE := exp_four_ge
  have hsq := sq_le_exp r
  have h2r := two_pow_le_exp r
  have hexp3 : Real.exp r ^ 3 = Real.exp (3 * r) := by
    rw [← Real.exp_nat_mul]; norm_num
  -- term 1
  have t1 : (4 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ r * Dr)) ^
      (3 * (r : ℝ) - 2)⁻¹ ≤ Real.exp 6 * (Dr * lam ^ r * W ^ 2) ^ (3 * (r : ℝ) - 2)⁻¹ := by
    have e : 4 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ r * Dr) =
        (48 * (r : ℝ) ^ 2 * Real.exp (3 * r)) * (W ^ 2 * (l : ℝ) ^ r * Dr) := by
      rw [hexp3]; ring
    rw [e]
    apply term_bound _ _ _ _ _ (by linarith) (by positivity) _ (by positivity)
    · have : (l : ℝ) ^ r ≤ lam ^ r := pow_le_pow_left₀ hl0.le hll r
      have h0 : 0 ≤ W ^ 2 * Dr := by positivity
      nlinarith
    · calc 48 * (r : ℝ) ^ 2 * Real.exp (3 * r) ≤ Real.exp 4 * Real.exp (2 * r) * Real.exp (3 * r) := by
            gcongr; exact hE.2
        _ = Real.exp (4 + 5 * r) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (6 * (3 * r - 2)) := Real.exp_le_exp.2 (by linarith)
  -- term 3 (the Dr1 term)
  have t3 : (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ (r + 1) * Dr1) /
      ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 1)⁻¹ ≤
      Real.exp 6 * (Dr1 * lam * W ^ 2 / Dr) ^ (3 * (r : ℝ) - 1)⁻¹ := by
    have e : 8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ (r + 1) * Dr1) /
        ((l : ℝ) ^ r * Dr) = (96 * (r : ℝ) ^ 2 * Real.exp (3 * r)) * (Dr1 * l * W ^ 2 / Dr) := by
      rw [hexp3]; field_simp; ring
    rw [e]
    apply term_bound _ _ _ _ _ (by linarith) (by positivity) _ (by positivity)
    · apply div_le_div_of_nonneg_right _ hDr.le
      have h0 : 0 ≤ Dr1 * W ^ 2 := by positivity
      nlinarith
    · calc 96 * (r : ℝ) ^ 2 * Real.exp (3 * r) ≤ Real.exp 5 * Real.exp (2 * r) * Real.exp (3 * r) := by
            gcongr; exact hE.1
        _ = Real.exp (5 + 5 * r) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (6 * (3 * r - 1)) := Real.exp_le_exp.2 (by linarith)
  -- term 2 (the delta term)
  have t2 : (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * δ / ((l : ℝ) ^ r * Dr)) ^
      (2 * (r : ℝ) - 2)⁻¹ ≤ Real.exp 9 * (δ * W ^ 2 / (Dr * lam ^ r)) ^ (2 * (r : ℝ) - 2)⁻¹ := by
    have hlr : lam ^ r ≤ 2 ^ r * (l : ℝ) ^ r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hl2 r
    have e : 8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * δ / ((l : ℝ) ^ r * Dr) =
        (96 * (r : ℝ) ^ 2 * Real.exp (3 * r) * 2 ^ r) * (δ * W ^ 2 / (Dr * (2 ^ r * (l : ℝ) ^ r))) := by
      rw [hexp3]; field_simp; norm_num
    rw [e]
    apply term_bound _ _ _ _ _ (by linarith) (by positivity) _ (by positivity)
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlr hDr.le
    · calc 96 * (r : ℝ) ^ 2 * Real.exp (3 * r) * 2 ^ r ≤
            Real.exp 5 * Real.exp (2 * r) * Real.exp (3 * r) * Real.exp r := by
            gcongr; exact hE.1
        _ = Real.exp (5 + 6 * r) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (9 * (2 * r - 2)) := Real.exp_le_exp.2 (by linarith)
  have h69 : Real.exp 6 ≤ Real.exp 9 := Real.exp_le_exp.2 (by norm_num)
  have p1 : 0 ≤ (Dr * lam ^ r * W ^ 2) ^ (3 * (r : ℝ) - 2)⁻¹ := by positivity
  have p3 : 0 ≤ (Dr1 * lam * W ^ 2 / Dr) ^ (3 * (r : ℝ) - 1)⁻¹ := by positivity
  unfold konT
  nlinarith

set_option maxHeartbeats 800000 in
theorem konyagin : KonyaginThm := by
  refine ⟨4 * Real.exp 9, by positivity, ?_⟩
  intro r hr N W δ lam Dr Dr1 hN hW hδ hlam hDr hDr1 f hf hder S hS
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE9 : 1 ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌊lam⌋₊ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by rw [hl]; exact Nat.le_floor (by exact_mod_cast hlam)
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hll : (l : ℝ) ≤ lam := by rw [hl]; exact Nat.floor_le (by linarith)
  have hl2 : lam ≤ 2 * l := by
    have := Nat.lt_floor_add_one lam
    rw [← hl] at this
    linarith
  have hS0 : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N := fun u hu => ⟨(hS u hu).1, (hS u hu).2.1⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Y_ge_one r hr W hW
  have hDl0 : 0 < (l : ℝ) ^ r * Dr := by positivity
  obtain ⟨t1, ht1⟩ : ∃ t, t = (4 * Y * ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, t = (8 * Y * ((l : ℝ) ^ (r + 1) * Dr1) / ((l : ℝ) ^ r * Dr)) ^
    (3 * (r : ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = (8 * Y * δ / ((l : ℝ) ^ r * Dr)) ^ (2 * (r : ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  have hkon : t1 + t3 + t2 ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by
    rw [ht1, ht2, ht3, hY]; exact t_le_konT r hr W δ lam Dr Dr1 hW hδ hlam hDr hDr1 l hl1 hll hl2
  have ht1p : 0 < t1 := by rw [ht1]; positivity
  have ht2p : 0 < t2 := by rw [ht2]; positivity
  have ht3p : 0 < t3 := by rw [ht3]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = t1 + t3 + t2 := ⟨_, rfl⟩
  have htp : 0 < t := by rw [ht]; positivity
  have hkonT0 : 0 ≤ konT r W δ lam Dr Dr1 := by unfold konT; positivity
  by_cases ht1' : 1 ≤ t
  · -- trivial case
    have hcard := card_le_N S N hN.le hS0
    have hk : 1 ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by linarith
    have h1 : N ≤ 4 * Real.exp 9 * N * konT r W δ lam Dr Dr1 := by nlinarith
    have h2 : 1 ≤ 4 * Real.exp 9 * r * lam := by
      have : (1 : ℝ) ≤ r * lam := by nlinarith
      nlinarith
    linarith
  · push_neg at ht1'
    -- block length
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊(r : ℝ) / t⌋₊ := ⟨_, rfl⟩
    have hrt : (r : ℝ) ≤ r / t := by rw [le_div_iff₀ htp]; nlinarith
    have hLr : r ≤ L := by rw [hL]; exact Nat.le_floor hrt
    have hLle : (L : ℝ) ≤ r / t := by rw [hL]; exact Nat.floor_le (by positivity)
    have hLge : (r : ℝ) / t / 2 ≤ L := by
      have := Nat.lt_floor_add_one ((r : ℝ) / t)
      rw [← hL] at this
      have : (1 : ℝ) ≤ r / t := le_trans (by linarith) hrt
      linarith
    have hL0 : (0 : ℝ) < L := by
      have : (r : ℝ) ≤ L := by exact_mod_cast hLr
      linarith
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L / r := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by
      rw [hX, le_div_iff₀ (by positivity)]; simpa using (show (r : ℝ) ≤ L by exact_mod_cast hLr)
    have hXt : X * t ≤ 1 := by
      rw [hX]
      have : (L : ℝ) * t ≤ r := by rwa [le_div_iff₀ htp] at hLle
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; exact this
    have hLX : (L : ℝ) ≤ r * X := by rw [hX]; field_simp; exact le_rfl
    have hX0 : 0 ≤ X := by linarith
    -- the three conditions
    have hA : Y * ((l : ℝ) ^ r * Dr) * X ^ (3 * r - 2) ≤ 1 / 4 := by
      have := pow_le_of_le_rpow (3 * r - 2) (by omega) (3 * (r : ℝ) - 2)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring) (4 * Y * ((l : ℝ) ^ r * Dr)) X
        (by positivity) hX0 (by rw [← ht1]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hX0) hXt)
      linarith
    have hB : Y * ((l : ℝ) ^ (r + 1) * Dr1) * X ^ (3 * r - 1) ≤ (l : ℝ) ^ r * Dr / 8 := by
      have := pow_le_of_le_rpow (3 * r - 1) (by omega) (3 * (r : ℝ) - 1)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
        (8 * Y * ((l : ℝ) ^ (r + 1) * Dr1) / ((l : ℝ) ^ r * Dr)) X
        (by positivity) hX0 (by rw [← ht3]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hX0) hXt)
      rw [div_mul_eq_mul_div, div_le_one hDl0] at this
      linarith
    have hC : Y * δ * X ^ (2 * r - 2) ≤ (l : ℝ) ^ r * Dr / 8 := by
      have := pow_le_of_le_rpow (2 * r - 2) (by omega) (2 * (r : ℝ) - 2)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
        (8 * Y * δ / ((l : ℝ) ^ r * Dr)) X (by positivity) hX0 (by rw [← ht2]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hX0) hXt)
      rw [div_mul_eq_mul_div, div_le_one hDl0] at this
      linarith
    rw [hY] at hA hB hC
    have hcount := block_count S N hN.le hS0 l L (2 * r - 1) (by omega) (by exact_mod_cast hL0)
      (fun c hc => block_le r hr f N Dr Dr1 W δ X hf hder hDr hW hX1 l hl1 L hLX hA hB hC S hS c hc)
    have hB' : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * r := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hNL : N / L ≤ 2 * t * N / r := by
      rw [div_le_div_iff₀ hL0 (by positivity)]
      have : (r : ℝ) ≤ 2 * t * L := by
        have := hLge
        rw [div_div, div_le_iff₀ (by positivity)] at this
        linarith
      nlinarith
    have hfin : (S.card : ℝ) ≤ 4 * t * N + 2 * r * lam := by
      calc (S.card : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * (N / L + l) := hcount
        _ ≤ 2 * r * (N / L + l) := mul_le_mul_of_nonneg_right hB' (by positivity)
        _ ≤ 2 * r * (2 * t * N / r + lam) := by gcongr
        _ = 4 * t * N + 2 * r * lam := by field_simp; ring
    have hk : t ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by rw [ht]; exact hkon
    have h1 : 4 * t * N ≤ 4 * Real.exp 9 * N * konT r W δ lam Dr Dr1 := by
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * N)
      linarith
    have h2 : 2 * r * lam ≤ 4 * Real.exp 9 * r * lam := by
      have : (0 : ℝ) ≤ r * lam := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 4 * Real.exp 9) this
      linarith
    linarith

end OMA.E1095


/-! Erdős 1095 `lower_solved`, H3 in the elementary range `k^{1.03} ≤ n ≤ k^{1.9}`.

For a fixed `w`, the numerator is forced to be `v = ⌊nw/u⌋ + 1`. There are at most
`n w N / k² + 2` such values. Each fiber has diameter at most `N (k+N)/n`, which gives
`|U| ≤ Σ_w (2kN/n + 1)(nwN/k² + 2) = o(k^{3/4})`
(van Doorn–Tang, arXiv:2606.19863, §3). -/

open Filter Real Finset

namespace OMA.E1095

end OMA.E1095


/-! Erdős 1095 `lower_solved`: `KonyaginThm → H3` on the whole range `k^{1.9} ≤ n < exp(c log² k)`.

Parameters: `t = k^{1/40}`, `N = t^{30}`, `W = t` and `δ = t^{-10}`.
`r` is the least `r ≥ 2` with `n r! ≤ k^r t^{35}`, and `λ^r = k^r t^{35}/(n r!)`, so `D_r λ^r = t^{-5}`
and `λ^r ≤ k`. All three Konyagin terms are then at most `(t^{-3})^{1/(2R)}`, with `R ≈ 2c log k`. -/

open Filter Real Finset

namespace OMA.E1095

theorem abs_iter_deriv_recip (n K : ℝ) (hn : 0 ≤ n) (j : ℕ) (x : ℝ) (hx : 0 < x + K) :
    |deriv^[j] (fun y : ℝ => n * (y + K)⁻¹) x| = n * j.factorial / (x + K) ^ (j + 1) := by
  rw [iter_deriv_recip]
  have : (x + K) ^ (-1 - (j : ℤ)) = ((x + K) ^ (j + 1))⁻¹ := by
    rw [show (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [this, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hn, Nat.abs_cast, abs_inv, abs_of_pos (pow_pos hx _)]
  ring

theorem lin_le_exp (a b m : ℝ) (hm : 0 < m) : ∃ M : ℝ, ∀ L ≥ M, a * L + b ≤ exp (L / m) := by
  refine ⟨max 1 (2 * m ^ 2 * (|a| + |b|)), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 2 * m ^ 2 * (|a| + |b|) ≤ L := le_trans (le_max_right _ _) hL
  have hq := quadratic_le_exp_of_nonneg (x := L / m) (by positivity)
  have h1 : (L / m) ^ 2 / 2 = L ^ 2 / (2 * m ^ 2) := by field_simp
  have h2 : (|a| + |b|) * L ≤ L ^ 2 / (2 * m ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hL2 (by linarith : (0 : ℝ) ≤ L)]
  have h3 : a * L + b ≤ (|a| + |b|) * L := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_left hL1 (abs_nonneg b), le_abs_self b]
  have : 0 ≤ 1 + L / m := by positivity
  linarith

theorem konT_le (r R : ℕ) (hr : 2 ≤ r) (hrR : r ≤ R) (t lam Dr Dr1 : ℝ) (ht : 1 < t)
    (hDr : 0 < Dr) (hDr1 : 0 < Dr1) (hlam : 1 ≤ lam) (h1 : Dr * lam ^ r = 1 / t ^ 5)
    (h3 : Dr1 * lam * t ^ 2 / Dr ≤ 1 / t ^ 3) :
    konT r t (1 / t ^ 10) lam Dr Dr1 ≤ 3 * (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) := by
  have ht0 : 0 < t := by linarith
  have hy0 : (0 : ℝ) < 1 / t ^ 3 := by positivity
  have hy1 : 1 / t ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ ht.le
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrR' : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have key : ∀ e : ℝ, (3 * (R : ℝ))⁻¹ ≤ e → (1 / t ^ 3) ^ e ≤ (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) :=
    fun e he => rpow_le_rpow_of_exponent_ge hy0 hy1 he
  have e1 : Dr * lam ^ r * t ^ 2 = 1 / t ^ 3 := by rw [h1]; field_simp
  have e2 : 1 / t ^ 10 * t ^ 2 / (Dr * lam ^ r) = 1 / t ^ 3 := by rw [h1]; field_simp
  unfold konT
  rw [e1, e2]
  have k1 := key ((3 * (r : ℝ) - 2)⁻¹) (by apply inv_anti₀ (by linarith); linarith)
  have k2 := key ((2 * (r : ℝ) - 2)⁻¹) (by apply inv_anti₀ (by linarith); linarith)
  have k3 : (Dr1 * lam * t ^ 2 / Dr) ^ ((3 * (r : ℝ) - 1)⁻¹) ≤ (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) :=
    (rpow_le_rpow (by positivity) h3 (inv_nonneg.2 (by linarith))).trans
      (key _ (by apply inv_anti₀ (by linarith); linarith))
  linarith

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The shifted point set and its goodness. -/
theorem kon_points (k n : ℕ) (t : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40) (U : Finset ℕ)
    (hU : ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + t ^ 30 ∧ ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ t ∧
      n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) :
    ∃ S : Finset ℤ, S.card = U.card ∧ ∀ s ∈ S, 0 ≤ s ∧ (s : ℝ) ≤ t ^ 30 ∧
      ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ t ∧
        |(fun y : ℝ => (n : ℝ) * (y + k)⁻¹) s - (v : ℝ) / w| < 1 / t ^ 10 := by
  have ht0 : 0 < t := by linarith
  refine ⟨U.image (fun u : ℕ => (u : ℤ) - k),
    card_image_of_injective _ (fun a b h => by simpa using h), ?_⟩
  intro s hs
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
  obtain ⟨h1u, h2u, v, w, hw2, hwW, hv1, hv2⟩ := hU u hu
  have hku : (k : ℝ) < u := by exact_mod_cast h1u
  refine ⟨by omega, ?_, v, w, by omega, hwW, ?_⟩
  · push_cast; linarith
  · simp only
    push_cast
    have hu0 : (0 : ℝ) < u := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have hw0 : (0 : ℝ) < w := by
      have : (2 : ℝ) ≤ w := by exact_mod_cast hw2
      linarith
    have e : ((u : ℝ) - k + k)⁻¹ = 1 / u := by rw [sub_add_cancel, one_div]
    rw [e]
    have hv1' : (n : ℝ) * w < v * u := by exact_mod_cast hv1
    have hv2' : (v : ℝ) * u ≤ n * w + w * (u - k) := by
      have := (Nat.cast_le (α := ℝ)).2 hv2
      push_cast [Nat.cast_sub h1u.le] at this; exact this
    have e2 : (n : ℝ) * (1 / u) - v / w = -((v * u - n * w) / (u * w)) := by
      field_simp; ring
    rw [e2, abs_neg, abs_of_pos (div_pos (by linarith) (by positivity)),
      div_lt_iff₀ (by positivity)]
    have hk10 : (k : ℝ) / t ^ 10 = t ^ 30 := by rw [hKt]; field_simp
    have hlt : (u : ℝ) - k < u / t ^ 10 := by
      have := div_lt_div_of_pos_right hku (by positivity : (0 : ℝ) < t ^ 10)
      linarith
    calc (v : ℝ) * u - n * w ≤ w * (u - k) := by linarith
      _ < w * (u / t ^ 10) := mul_lt_mul_of_pos_left hlt hw0
      _ = 1 / t ^ 10 * (u * w) := by ring

/-- Smoothness and derivative bounds of `y ↦ n/(y+k)` on `[0, t^{30}]`. -/
theorem kon_deriv (k n r : ℕ) (t : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40) (hn : (0 : ℝ) < n)
    (hr : 2 * ((r : ℝ) + 1) ≤ t ^ 10) :
    ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun y : ℝ => (n : ℝ) * (y + k)⁻¹)
      (Set.Ioo (-1) (t ^ 30 + 1)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) (t ^ 30),
      (n * r.factorial / (k : ℝ) ^ (r + 1)) / 2 ≤ |deriv^[r] (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) x| ∧
      |deriv^[r] (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) x| ≤ n * r.factorial / (k : ℝ) ^ (r + 1) ∧
      |deriv^[r + 1] (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) x| ≤
        n * (r + 1).factorial / (k : ℝ) ^ (r + 1 + 1) := by
  have ht0 : 0 < t := by linarith
  have hk0 : (0 : ℝ) < k := by rw [hKt]; positivity
  have hxK : ∀ x : ℝ, -1 < x → 0 < x + k := by
    intro x hx
    have : (1 : ℝ) < t ^ 40 := one_lt_pow₀ ht1 (by norm_num)
    rw [hKt]; linarith
  refine ⟨?_, ?_⟩
  · apply contDiffOn_const.mul
    apply ContDiffOn.inv (contDiffOn_id.add contDiffOn_const)
    intro x hx; exact (hxK x hx.1).ne'
  have hk30 : (k : ℝ) * (1 / t ^ 10) = t ^ 30 := by rw [hKt]; field_simp
  intro x hx
  obtain ⟨hx0, hxN⟩ := hx
  have hxk : 0 < x + k := by linarith
  rw [abs_iter_deriv_recip _ _ hn.le _ _ hxk, abs_iter_deriv_recip _ _ hn.le _ _ hxk]
  have hkx : (k : ℝ) ≤ x + k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hb : x + k ≤ k * (1 + 1 / t ^ 10) := by rw [mul_add, mul_one, hk30]; linarith
    have hhalf : ((r + 1 : ℕ) : ℝ) * (1 / t ^ 10) ≤ 1 / 2 := by
      push_cast; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have ha : (1 + 1 / t ^ 10) ^ (r + 1) ≤ 2 := by
      calc (1 + 1 / t ^ 10) ^ (r + 1) ≤ (Real.exp (1 / t ^ 10)) ^ (r + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / t ^ 10)]) _
        _ = Real.exp (((r + 1 : ℕ) : ℝ) * (1 / t ^ 10)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hhalf
        _ ≤ 2 := exp_half_le_two
    calc (x + k) ^ (r + 1) ≤ (k * (1 + 1 / t ^ 10)) ^ (r + 1) := pow_le_pow_left₀ hxk.le hb _
      _ = (k : ℝ) ^ (r + 1) * (1 + 1 / t ^ 10) ^ (r + 1) := mul_pow _ _ _
      _ ≤ (k : ℝ) ^ (r + 1) * 2 := mul_le_mul_of_nonneg_left ha (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hk0.le hkx _)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hk0.le hkx _)

/-- Choice of `r` (minimal) and `λ`. -/
theorem kon_choose (k n R : ℕ) (t : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40)
    (hn1 : t ^ 76 ≤ n) (hR2 : 2 ≤ R) (hPR : (n : ℝ) * (R.factorial : ℝ) ≤ (k : ℝ) ^ R * t ^ 35) :
    ∃ r : ℕ, ∃ lam : ℝ, 2 ≤ r ∧ r ≤ R ∧ 1 ≤ lam ∧ lam ≤ t ^ 20 ∧
      (n * r.factorial / (k : ℝ) ^ (r + 1)) * lam ^ r = 1 / t ^ 5 := by
  classical
  have ht0 : 0 < t := by linarith
  have hk0 : (0 : ℝ) < k := by rw [hKt]; positivity
  have hex : ∃ r : ℕ, 2 ≤ r ∧ (n : ℝ) * (r.factorial : ℝ) ≤ (k : ℝ) ^ r * t ^ 35 :=
    ⟨R, hR2, hPR⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hrdef] at hspec
  obtain ⟨hr2, hrP⟩ := hspec
  have hrR : r ≤ R := hrdef ▸ Nat.find_min' hex ⟨hR2, hPR⟩
  have hmin : ∀ m < r, ¬ (2 ≤ m ∧ (n : ℝ) * (m.factorial : ℝ) ≤ (k : ℝ) ^ m * t ^ 35) :=
    fun m hm => Nat.find_min hex (hrdef ▸ hm)
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hfr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (k : ℝ) ^ r * t ^ 35 / (n * r.factorial) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB, le_div_iff₀ (by positivity)]; linarith
  have hBK : B ≤ k := by
    rw [hB, div_le_iff₀ (by positivity)]
    by_cases hr3 : r = 2
    · have h75 : (k : ℝ) * t ^ 35 ≤ n * 2 := by
        calc (k : ℝ) * t ^ 35 = t ^ 75 := by rw [hKt]; ring
          _ ≤ t ^ 76 := pow_le_pow_right₀ ht1.le (by norm_num)
          _ ≤ n := hn1
          _ ≤ n * 2 := by linarith
      rw [hr3, Nat.factorial_two]; push_cast
      calc (k : ℝ) ^ 2 * t ^ 35 = (k : ℝ) * ((k : ℝ) * t ^ 35) := by ring
        _ ≤ (k : ℝ) * ((n : ℝ) * 2) := mul_le_mul_of_nonneg_left h75 hk0.le
    · have h2m : 2 ≤ r - 1 := by omega
      have hlt : (k : ℝ) ^ (r - 1) * t ^ 35 < n * ((r - 1).factorial : ℝ) := by
        by_contra h; push_neg at h; exact hmin (r - 1) (by omega) ⟨h2m, h⟩
      have hfle : ((r - 1).factorial : ℝ) ≤ r.factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hkr : (k : ℝ) ^ r = k * (k : ℝ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc (k : ℝ) ^ r * t ^ 35 = k * ((k : ℝ) ^ (r - 1) * t ^ 35) := by rw [hkr]; ring
        _ ≤ k * (n * ((r - 1).factorial : ℝ)) := mul_le_mul_of_nonneg_left hlt.le hk0.le
        _ ≤ k * (n * r.factorial) := by gcongr
  have hr0 : r ≠ 0 := by omega
  refine ⟨r, B ^ ((r : ℝ)⁻¹), hr2, hrR, Real.one_le_rpow hB1 (by positivity), ?_, ?_⟩
  · have hlamr : (B ^ ((r : ℝ)⁻¹)) ^ r = B := Real.rpow_inv_natCast_pow (by linarith) hr0
    have hlam1 : 1 ≤ B ^ ((r : ℝ)⁻¹) := Real.one_le_rpow hB1 (by positivity)
    have h2 : (B ^ ((r : ℝ)⁻¹)) ^ 2 ≤ (t ^ 20) ^ 2 := by
      calc (B ^ ((r : ℝ)⁻¹)) ^ 2 ≤ (B ^ ((r : ℝ)⁻¹)) ^ r := pow_le_pow_right₀ hlam1 hr2
        _ = B := hlamr
        _ ≤ k := hBK
        _ = (t ^ 20) ^ 2 := by rw [hKt]; ring
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (two_ne_zero)
    linarith
  · rw [Real.rpow_inv_natCast_pow (by linarith) hr0, hB, hKt]; field_simp; ring

theorem kon_h3 (k n r : ℕ) (t lam : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40) (hn : (0 : ℝ) < n)
    (hlam1 : 1 ≤ lam) (hlamt : lam ≤ t ^ 20) (hr1 : (r : ℝ) + 1 ≤ t ^ 15) :
    (n * (r + 1).factorial / (k : ℝ) ^ (r + 1 + 1)) * lam * t ^ 2 /
      (n * r.factorial / (k : ℝ) ^ (r + 1)) ≤ 1 / t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hfr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have e : (n * (r + 1).factorial / (k : ℝ) ^ (r + 1 + 1)) * lam * t ^ 2 /
      (n * r.factorial / (k : ℝ) ^ (r + 1)) = (r + 1) * lam * t ^ 2 / t ^ 40 := by
    rw [Nat.factorial_succ, hKt]; push_cast; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((r : ℝ) + 1) * lam * t ^ 2 * t ^ 3 ≤ t ^ 15 * t ^ 20 * t ^ 2 * t ^ 3 := by gcongr
    _ = 1 * t ^ 40 := by ring

theorem kon_PR (k n R : ℕ) (A t : ℝ) (hk0 : (0 : ℝ) < k) (ht1 : 1 < t)
    (hRe : (R : ℝ) ≤ Real.exp (Real.log k / 2)) (hRlo : A * Real.log k + 2 ≤ R)
    (hL1 : 1 ≤ Real.log k) (hn2 : (n : ℝ) < Real.exp (A / 2 * Real.log k ^ 2)) :
    (n : ℝ) * (R.factorial : ℝ) ≤ (k : ℝ) ^ R * t ^ 35 := by
  have hfac : (R.factorial : ℝ) ≤ Real.exp (R * (Real.log k / 2)) := by
    rw [Real.exp_nat_mul]
    calc (R.factorial : ℝ) ≤ (R : ℝ) ^ R := by exact_mod_cast Nat.factorial_le_pow R
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hRe R
  have hKR : (k : ℝ) ^ R = Real.exp (R * Real.log k) := by
    rw [Real.exp_nat_mul, Real.exp_log hk0]
  have hcL : A / 2 * Real.log k ^ 2 ≤ R * (Real.log k / 2) := by
    have := mul_le_mul_of_nonneg_right hRlo (by linarith : (0 : ℝ) ≤ Real.log k)
    nlinarith
  calc (n : ℝ) * R.factorial
      ≤ Real.exp (A / 2 * Real.log k ^ 2) * Real.exp (R * (Real.log k / 2)) :=
        mul_le_mul hn2.le hfac (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (A / 2 * Real.log k ^ 2 + R * (Real.log k / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (R * Real.log k) := Real.exp_le_exp.2 (by linarith)
    _ = (k : ℝ) ^ R := hKR.symm
    _ ≤ (k : ℝ) ^ R * t ^ 35 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1.le)

theorem kon_eps (L Λ A ε t : ℝ) (R : ℕ) (hpow3 : t ^ 3 = Real.exp (3 * (L / 40))) (hε0 : 0 < ε)
    (hΛε : Real.log (1 / ε) ≤ Λ) (hΛ1 : 1 ≤ Λ) (hAΛ : A * Λ = 3 / 160)
    (hRhi : (R : ℝ) < A * L + 3) (hLΛ : 480 * Λ ≤ L) (hR2 : 2 ≤ R) :
    (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) ≤ ε := by
  have hRpos : (0 : ℝ) < R := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    linarith
  have key : Λ ≤ 3 * (L / 40) * (3 * (R : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hΛ0 : 0 < Λ := by linarith
    have h := mul_lt_mul_of_pos_left hRhi hΛ0
    have e : Λ * (A * L + 3) = 3 / 160 * L + 3 * Λ := by
      rw [mul_add, ← mul_assoc, mul_comm Λ A, hAΛ]; ring
    linarith
  rw [hpow3, one_div, ← Real.exp_neg, ← Real.exp_mul]
  calc _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 ?_
    _ = ε := Real.exp_log hε0
  have hlε : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlε]
  have : -(3 * (L / 40)) * (3 * (R : ℝ))⁻¹ = -(3 * (L / 40) * (3 * (R : ℝ))⁻¹) := by ring
  rw [this]
  linarith

/-- Konyagin's theorem gives H3 on `k^{1.9} ≤ n < exp(c log² k)`. -/
theorem H3kon (hKon : KonyaginThm) : ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ (19 / 10 : ℝ) ≤ n →
      (n : ℝ) < Real.exp (c * Real.log k ^ 2) →
      ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
        ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
          n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
        (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hK⟩ := hKon
  intro d hd
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = d / (6 * C) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max 1 (Real.log (1 / ε)) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := hΛ ▸ le_max_left _ _
  have hΛε : Real.log (1 / ε) ≤ Λ := hΛ ▸ le_max_right _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 / (160 * Λ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAΛ : A * Λ = 3 / 160 := by rw [hA]; field_simp
  refine ⟨A / 2, by positivity, ?_⟩
  obtain ⟨M2, hM2⟩ := lin_le_exp A 3 2 (by norm_num)
  obtain ⟨M3, hM3⟩ := lin_le_exp (2 * A) 8 4 (by norm_num)
  obtain ⟨M4, hM4⟩ := lin_le_exp (2 * C * A / d) (6 * C / d + 1) 4 (by norm_num)
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max (max M2 M3) (max M4 (max (480 * Λ) 1)))]
    with k hkL
  intro n hn1 hn2 U hU
  have hL2 : M2 ≤ Real.log k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkL
  have hL3 : M3 ≤ Real.log k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkL
  have hL4 : M4 ≤ Real.log k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkL
  have hLΛ : 480 * Λ ≤ Real.log k :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hkL
  have hL1 : 1 ≤ Real.log k :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hkL
  have hk0 : (0 : ℝ) < k := by
    rcases (Nat.cast_nonneg (α := ℝ) k).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hL1; norm_num at hL1
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (Real.log k / 40) := ⟨_, rfl⟩
  have hpowt : ∀ m : ℕ, t ^ m = Real.exp ((m : ℝ) * (Real.log k / 40)) := by
    intro m; rw [ht, ← Real.exp_nat_mul]
  have hKt : (k : ℝ) = t ^ 40 := by
    rw [hpowt, show ((40 : ℕ) : ℝ) * (Real.log k / 40) = Real.log k by push_cast; ring,
      Real.exp_log hk0]
  have hrp : ∀ (y : ℝ) (m : ℕ), Real.log k * y = (m : ℝ) * (Real.log k / 40) →
      (k : ℝ) ^ y = t ^ m := by
    intro y m h; rw [Real.rpow_def_of_pos hk0, h, hpowt]
  have h34 : (k : ℝ) ^ (3 / 4 : ℝ) = t ^ 30 := hrp _ 30 (by push_cast; ring)
  have h140 : (k : ℝ) ^ (1 / 40 : ℝ) = t ^ 1 := hrp _ 1 (by push_cast; ring)
  have h19 : (k : ℝ) ^ (19 / 10 : ℝ) = t ^ 76 := hrp _ 76 (by push_cast; ring)
  have ht10 : t ^ 10 = Real.exp (Real.log k / 4) := by rw [hpowt]; congr 1; push_cast; ring
  have hpow3 : t ^ 3 = Real.exp (3 * (Real.log k / 40)) := by rw [hpowt]; push_cast; ring_nf
  have ht1 : 1 < t := by
    rw [ht]; have := Real.add_one_le_exp (Real.log k / 40); linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈A * Real.log k⌉₊ + 2 := ⟨_, rfl⟩
  have hAL0 : 0 ≤ A * Real.log k := by positivity
  have hRlo : A * Real.log k + 2 ≤ R := by
    rw [hR]; push_cast; linarith [Nat.le_ceil (A * Real.log k)]
  have hRhi : (R : ℝ) < A * Real.log k + 3 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one hAL0]
  have hR2 : 2 ≤ R := by rw [hR]; omega
  have h2R1 : 2 * ((R : ℝ) + 1) ≤ t ^ 10 := by rw [ht10]; linarith [hM3 _ hL3]
  have hPR := kon_PR k n R A t hk0 ht1 (by linarith [hM2 _ hL2]) hRlo hL1 hn2
  rw [h19] at hn1
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  obtain ⟨r, lam, hr2, hrR, hlam1, hlamt, h1⟩ := kon_choose k n R t ht1 hKt hn1 hR2 hPR
  have hrR' : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have hr10 : 2 * ((r : ℝ) + 1) ≤ t ^ 10 := by linarith
  have hr1 : (r : ℝ) + 1 ≤ t ^ 15 := by
    have : t ^ 10 ≤ t ^ 15 := pow_le_pow_right₀ ht1.le (by norm_num)
    linarith [pow_pos ht0 10]
  obtain ⟨hcont, hderiv⟩ := kon_deriv k n r t ht1 hKt hnr hr10
  simp only [h34, h140, pow_one] at hU
  obtain ⟨S, hcardS, hSgood⟩ := kon_points k n t ht1 hKt U hU
  have h3 := kon_h3 k n r t lam ht1 hKt hnr hlam1 hlamt hr1
  have hfr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hmain := hK r hr2 (t ^ 30) t (1 / t ^ 10) lam _ _ (by positivity) ht1.le (by positivity)
    hlam1 (by positivity) (by positivity) (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) hcont hderiv S hSgood
  have hkT := konT_le r R hr2 hrR t lam _ _ ht1 (by positivity) (by positivity) hlam1 h1 h3
  have hY := kon_eps (Real.log k) Λ A ε t R hpow3 hε0 hΛε hΛ1 hAΛ hRhi hLΛ hR2
  have hCR : C * r * lam < d / 2 * t ^ 30 := by
    have h4 := hM4 _ hL4
    rw [← ht10] at h4
    have hCR' : C * R < d / 2 * t ^ 10 := by
      have e : d / 2 * ((2 * C * A / d) * Real.log k + (6 * C / d + 1)) =
          C * (A * Real.log k + 3) + d / 2 := by field_simp; ring
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ d / 2)
      have := mul_lt_mul_of_pos_left hRhi hC
      linarith
    calc C * r * lam ≤ C * R * t ^ 20 := by gcongr
      _ < d / 2 * t ^ 10 * t ^ 20 := mul_lt_mul_of_pos_right hCR' (by positivity)
      _ = d / 2 * t ^ 30 := by ring
  rw [h34]
  calc (U.card : ℝ) = S.card := by rw [hcardS]
    _ ≤ C * t ^ 30 * konT r t (1 / t ^ 10) lam _ _ + C * r * lam := hmain
    _ ≤ C * t ^ 30 * (3 * ε) + C * r * lam := by gcongr; linarith [hkT, hY]
    _ < C * t ^ 30 * (3 * ε) + d / 2 * t ^ 30 := by linarith
    _ = d * t ^ 30 := by rw [hε]; field_simp; ring

end OMA.E1095


/-! Erdős 1095 `lower_solved`: H3 assembly.

* `H3_of_kon : KonyaginThm → H3stmt`, where `H3stmt` is the reduction's `H3` verbatim.
* `H3mid_of_kon : KonyaginThm → H3mid`. This covers `k^{1.03} ≤ n < k³`: the elementary count
  `H3elem` handles `n ≤ k^{1.9}` and Konyagin handles the rest.
* `H3low_of_H3mid : H3mid → ∀ c > 0, H3low c`, with `H3low` as in `h1/H1Split.lean`. -/

open Filter Real

namespace OMA.E1095

theorem rpow19_le_pow3 (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ^ (19 / 10 : ℝ) ≤ (k : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)

theorem H3_of_kon (hK : KonyaginThm) : H3stmt := by
  intro d hd
  obtain ⟨c, hc, hev⟩ := H3kon hK d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
  intro n hn3 hn2 U hU
  refine hk n ?_ hn2 U hU
  exact (rpow19_le_pow3 k hk1).trans (by exact_mod_cast hn3)

end OMA.E1095


/-! Erdős 1095 `lower_solved`, hypothesis H3, proved unconditionally from `konyagin`. -/

namespace OMA.E1095

theorem H3_proved : H3stmt := H3_of_kon konyagin

end OMA.E1095


theorem e1095_sol_h3 : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H3 := OMA.E1095.H3_proved
end OMAWrap_H3

-- === H1 (proofs/Erdos1095.erdos_1095.variants.lower_solved.R1.H1.lean) ===
section OMAWrap_H1
open ArithmeticFunction renaming moebius → 𝒦,vonMangoldt_nonneg → 𝒽,vonMangoldt_apply_prime → 𝓩,vonMangoldt_le_log → 𝓲,abs_moebius_le_one → 𝓳,vonMangoldt_sum → 𝓶,zeta_apply → 𝕧,zeta → 𝕨,vonMangoldt_eq_zero_iff → 𝕩,one_apply_ne → 𝕫,mul_apply → 𝕬,moebius_mul_coe_zeta → 𝕭,moebius_apply_one → 𝕮
open Complex renaming I → 𝓂,ofReal_re → 𝓐,ofReal_sin → 𝓜,ofReal_cos → 𝓠,ofReal_im → 𝓡,exp_mul_I → 𝓢,norm_real → 𝓪,re_sum → 𝓯,I_re → 𝓺,I_im → 𝓻,re_le_norm → 𝔀,mul_re → 𝔃,add_re → 𝔄,ofReal_pow → 𝔡,mul_conj' → 𝔨,normSq_apply → 𝕄,re → 𝕏,sq_norm → 𝕝,mul_im → 𝕢,add_im → 𝕣,sub_re → 𝕿,sub_im → 𝖀,one_re → 𝖁,one_im → 𝖂,norm_ofNat → 𝖃,norm_natCast → 𝖄,norm_intCast → 𝖅,norm_exp_ofReal_mul_I → 𝖆,norm_conj → 𝖇,norm_I → 𝖈,im_sum → 𝖉,exp_int_mul_two_pi_mul_I → 𝖊,exp_conj → 𝖋,exp_add → 𝖌,exp → 𝖍,conj_re → 𝖎,conj_ofReal → 𝖏,conj_I → 𝖐,abs_re_le_norm → 𝖑,abs_im_le_norm → 𝖒,I_sq → 𝖓
open Filter renaming eventuallyEq_iff_exists_mem → 𝓦,tendsto_atTop → 𝓬,eventually_atTop → 𝔂,eventually_ge_atTop → Č
open Finset renaming mem_filter → 𝒜,Ioc → 𝒝,Ico → 𝒠,range → 𝒡,sum_congr → 𝒢,Icc → 𝒣,mem_Ico → 𝒥,mem_Icc → 𝒧,mem_Ioc → 𝒩,mem_range → 𝒬,sum_filter_add_sum_filter_not → 𝒯,mem_coe → 𝒲,sum_le_sum → 𝒳,sum_const_zero → 𝒴,sum_insert → 𝒷,mul_sum → 𝒸,mem_insert → 𝒻,sum_comm → 𝓁,sum_ite → 𝓃,card_le_card → 𝓆,sum_le_sum_of_subset_of_nonneg → 𝓈,sum_add_distrib → 𝓌,sum_empty → 𝓎,sum_filter → 𝓑,sum_const → 𝓔,sum_nbij → 𝓗,filter_subset → 𝓫,mem_image → 𝓰,sum_nonneg → 𝓷,sum_mul → 𝓸,disjoint_left → 𝓹,abs_sum_le_sum_abs → 𝓾,Ioc_eq_empty → 𝓿,sum_eq_zero → 𝔁,sum_sub_distrib → 𝔅,not_nonempty_iff_eq_empty → 𝔆,card_image_of_injective → 𝔊,sum_singleton → 𝔋,mem_singleton → 𝔌,card_range → 𝔑,max'_mem → 𝔗,sum_range_succ → 𝔙,min'_le → 𝔜,le_max' → 𝔝,mem_biUnion → 𝔤,sum_subset → 𝔩,range_zero → 𝔪,sum_union → 𝔭,sum_image → 𝔮,mem_union → 𝔯,sum_mul_sq_le_sq_mul_sq → 𝔰,min'_mem → 𝔴,Icc_subset_Icc_right → 𝔷,sum_eq_single → 𝕊,sum_apply → 𝕜,sum_fiberwise_of_maps_to → 𝖔,sum_biUnion → 𝖕,prod_nonneg → 𝖖,prod_mul_distrib → 𝖗,prod_le_prod' → 𝖘,prod_le_prod → 𝖙,prod_insert → 𝖚,prod_filter → 𝖛,prod_dvd_prod_of_subset → 𝖜,prod_const → 𝖝,notMem_empty → 𝖞,mem_product → 𝖟,filter_union → Ā,filter_true_of_mem → ā,filter_image → Ă,filter_congr → ă,disjoint_filter_filter → Ą,card_product → ą,card_image_le → Ć,card_empty → ć,card_biUnion → Ĉ,Ioc_subset_Ioc → ĉ,Ico_self → Ċ,Ico_eq_empty → ċ
open Function renaming comp → 𝔸,Injective → 𝕉,onFun → 𝕛,comp_def → 𝕾
open Int renaming floor → 𝓣,floor_mono → 𝓼,lt_floor_add_one → 𝕖,floor_le → 𝕷
open Nat renaming mul_div_cancel' → 𝒱,cast_nonneg → 𝒾,mul_div_cancel_left → 𝓀,mem_divisors → 𝓄,pos_of_dvd_of_pos → 𝓉,le_induction → 𝓊,Prime → 𝓍,le_of_dvd → 𝓏,div_mul_le_self → 𝓒,lt_mul_div_succ → 𝓖,le_div_iff_mul_le → 𝓘,add_sub_cancel → 𝓨,pow_le_pow_right → 𝓭,div_le_div_right → 𝓮,le_mul_of_pos_right → 𝓴,eq_of_mul_eq_mul_right → 𝓽,mod_lt → 𝔍,sqrt → 𝔎,div_pos → 𝔔,div_div_self → 𝔖,cast_sub → 𝔚,sub_one_lt_floor → 𝔟,choose_mul_factorial_mul_factorial → 𝔢,floor → 𝔣,pow_le_pow_left → 𝔦,div_le_div_left → 𝔧,pos_of_ne_zero → 𝔫,le_floor → 𝔱,floor_le → 𝔲,factorial_pos → 𝔳,mod_eq_of_lt → 𝔵,lt_succ_self → 𝔶,div_le_self → 𝔹,cast_div_le → 𝔺,mul_le_mul → 𝕀,eq_of_mul_eq_mul_left → 𝕂,factorial → 𝕃,strong_induction_on → 𝕇,dvd_of_mem_divisors → 𝕈,card_Ioc → 𝕌,card_Ico → 𝕍,card_Icc → 𝕎,le_mul_of_pos_left → 𝕐,sub_eq_zero_of_le → 𝕑,div_lt_iff_lt_mul → 𝕒,div_one → 𝕓,pow_log_le_self → 𝕙,div_ne_zero_iff → 𝕚,mod_eq_sub_mod → 𝕟,factorial_succ → 𝕠,div_dvd_of_dvd → 𝕡,succ_le_of_lt → 𝕥,lt_succ_of_le → 𝕦,div_add_mod → 𝕯,cast_zero → 𝕴,sub_self → 𝕵,ne_of_gt → 𝕶,sqrt_le → 𝕸,le_sqrt → 𝕹,le_ceil → 𝕺
open Real renaming log → 𝒞,rpow_le_rpow_of_exponent_le → 𝒤,rpow_nonneg → 𝒨,rpow_add → 𝒪,rpow_pos_of_pos → 𝒭,sqrt → 𝒰,rpow_le_rpow → 𝒵,rpow_natCast → 𝒶,rpow_mul → 𝒹,sin → 𝒺,cos → 𝒼,rpow_one → 𝒿,log_le_log → 𝓅,log_nonneg → 𝓇,mul_rpow → 𝓋,rpow_le_rpow_of_nonpos → 𝓓,one_le_rpow → 𝓙,norm_eq_abs → 𝓚,sin_sq_add_cos_sq → 𝓛,pi_pos → 𝓥,log_le_sub_one_of_pos → 𝓧,sqrt_nonneg → 𝓱,log_div → 𝓵,exp → 𝔇,log_exp → 𝔈,rpow_lt_rpow_of_exponent_lt → 𝔉,exp_pos → 𝔏,log_two_gt_d9 → 𝔐,sqrt_eq_rpow → 𝔒,cos_two_mul' → 𝔓,rpow_neg → 𝔕,log_mul → 𝔘,log_lt_log → 𝔛,exp_bound → 𝔞,div_rpow → 𝔥,rpow_neg_one → 𝔬,zero_rpow → 𝔾,hasDerivAt_rpow_const → 𝔿,log_rpow → 𝕁,sq_sqrt → 𝕅,log_pow → 𝕆,sin_nat_mul_pi → 𝕕,mul_self_sqrt → 𝕗,exp_one_lt_d9 → 𝕘,rpow_add_one → 𝕞,sin_two_mul → 𝕤,rpow_sub → 𝕰,pi_lt_d2 → 𝕱,le_sqrt → 𝕲,cos_neg → 𝕳,sum_le_exp_of_nonneg → č,sqrt_pos → Ď,sqrt_mul → ď,sin_sub → Đ,sin_pos_of_pos_of_lt_pi → đ,sin_pi_sub → Ē,sin_nonneg_of_nonneg_of_le_pi → ē,rpow_zero → Ĕ,rpow_lt_one → ĕ,rpow_le_rpow_of_exponent_ge → Ė,rpow_def_of_pos → ė,pi_gt_three → Ę,mul_le_sin → ę,log_two_lt_d9 → Ě,log_pos → ě,inv_rpow → Ĝ,hasDerivAt_sin → ĝ,finsetProd_rpow → Ğ,exp_add → ğ,cos_sub_nat_mul_two_pi → Ġ,cos_nonneg_of_mem_Icc → ġ,cos_le_one → Ģ,continuousAt_rpow_const → ģ,add_one_le_exp → Ĥ,abs_sin_le_abs → ĥ
open Set renaming PairwiseDisjoint → 𝕔,InjOn → 𝕽


/-!
# Proof of `Erdos1095.erdos_1095.variants.lower_solved.R1.H1`

We prove that for all sufficiently large `k` and every `n` with `k + 1 < n < k ^ 3`,
there exists a prime `p ≤ k` dividing `n.choose k`.
-/

open Filter Finset Real Complex
open scoped BigOperators ArithmeticFunction.vonMangoldt

namespace Erdos1095H1

/- ### Section 1: Elementary Kummer/Lucas facts and Range 1 (`k + 1 < n ≤ k + k^{11/20}`) -/

private lemma kummer_mod_le {n k p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ n.choose k) :
    k % p ≤ n % p := by
  by_contra! h
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
  exact hndvd (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod))

private lemma card_mul_two_or_three_Ioc (k r : ℕ) :
    r / 2 ≤ ((𝒝 k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
  have hsub : ((𝒝 k (k + r)).filter (fun m => 2 ∣ m)) ⊆
      (𝒝 k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m) := by
    intro m hm
    simp only [𝒜] at hm ⊢
    exact ⟨hm.1, Or.inl hm.2⟩
  refine le_trans ?_ (𝓆 hsub)
  let f : ℕ → ℕ := fun j => 2 * (k / 2 + 1 + j)
  have hfinj : 𝕉 f := fun a b h => by dsimp [f] at h; omega
  have hmap : (𝒡 (r / 2)).image f ⊆ (𝒝 k (k + r)).filter (fun m => 2 ∣ m) := by
    intro m hm
    rcases 𝓰.mp hm with ⟨j, hj, rfl⟩
    rw [𝒬] at hj
    rw [𝒜, 𝒩]
    exact ⟨⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ⟨k / 2 + 1 + j, rfl⟩⟩
  calc r / 2 = (𝒡 (r / 2)).card := (𝔑 _).symm
    _ = ((𝒡 (r / 2)).image f).card := (𝔊 _ hfinj).symm
    _ ≤ ((𝒝 k (k + r)).filter (fun m => 2 ∣ m)).card := 𝓆 hmap

private lemma card_mul_two_or_three_six (a : ℕ) :
    4 ≤ ((𝒝 a (a + 6)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
  have h6 : 𝒝 a (a + 6) = (𝒣 1 6).image (fun j => a + j) := by
    ext x; simp only [𝒩, 𝓰, 𝒧]
    constructor
    · intro hx; exact ⟨x - a, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  have hinj : 𝕉 (fun j => a + j) := add_right_injective a
  rw [h6, Ă, 𝔊 _ hinj]
  have hfeq : (𝒣 1 6).filter (fun j => 2 ∣ a + j ∨ 3 ∣ a + j) =
      (𝒣 1 6).filter (fun j => 2 ∣ a % 6 + j ∨ 3 ∣ a % 6 + j) := ă (fun j _ => by omega)
  rw [hfeq]
  have hfin : ∀ r : Fin 6,
      4 ≤ ((𝒣 1 6).filter (fun j => 2 ∣ r.val + j ∨ 3 ∣ r.val + j)).card := by decide
  exact hfin ⟨a % 6, 𝔍 a (by norm_num)⟩

private lemma card_mul_two_or_three_Ioc_six (k r : ℕ) :
    4 * (r / 6) ≤ ((𝒝 k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
  let S := (𝒝 k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)
  let B : Finset ℕ := 𝒡 (r / 6)
  have hblk : ∀ q ∈ B,
      4 ≤ ((𝒝 (k + 6 * q) (k + 6 * (q + 1))).filter (fun m => 2 ∣ m ∨ 3 ∣ m)).card := by
    intro q _
    rw [show k + 6 * (q + 1) = (k + 6 * q) + 6 by omega]
    exact card_mul_two_or_three_six (k + 6 * q)
  let g : ℕ → Finset ℕ := fun q =>
    (𝒝 (k + 6 * q) (k + 6 * (q + 1))).filter (fun m => 2 ∣ m ∨ 3 ∣ m)
  have hdisj : 𝕔 (B : Set ℕ) g := by
    intro q1 _ q2 _ hne
    dsimp only [𝕛]
    rw [𝓹]
    intro x hx1 hx2
    simp only [g, 𝒜, 𝒩] at hx1 hx2
    omega
  have hsub : B.biUnion g ⊆ S := by
    intro x hx
    rcases 𝔤.mp hx with ⟨q, hq, hxq⟩
    rw [𝒬] at hq
    simp only [g, S, 𝒜, 𝒩] at hxq ⊢
    exact ⟨⟨by omega, by omega⟩, hxq.2⟩
  calc 4 * (r / 6) = ∑ _q ∈ B, 4 := by simp [B, mul_comm]
    _ ≤ ∑ q ∈ B, (g q).card := 𝒳 hblk
    _ = (B.biUnion g).card := (Ĉ hdisj).symm
    _ ≤ S.card := 𝓆 hsub

private lemma prod_Ioc_eq_choose_mul_factorial (k r : ℕ) :
    ∏ m ∈ 𝒝 k (k + r), m = (k + r).choose r * r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIoc : 𝒝 k (k + (r + 1)) = insert (k + r + 1) (𝒝 k (k + r)) := by
      ext x; simp only [𝒩, 𝒻]; omega
    rw [hIoc, 𝖚 (by simp), ih]
    have hch := 𝔢 (show r + 1 ≤ k + (r + 1) by omega)
    have hch' := 𝔢 (show r ≤ k + r by omega)
    have hsub1 : k + (r + 1) - (r + 1) = k := by omega
    have hsub2 : k + r - r = k := by omega
    rw [hsub1] at hch; rw [hsub2] at hch'
    have hfac : (k + (r + 1)).factorial = (k + r + 1) * (k + r).factorial := by
      rw [show k + (r + 1) = (k + r) + 1 by omega, 𝕠]
    have hmul : (k + r + 1) * ((k + r).choose r * r.factorial) * k.factorial =
        (k + (r + 1)).choose (r + 1) * (r + 1).factorial * k.factorial := by
      calc (k + r + 1) * ((k + r).choose r * r.factorial) * k.factorial
          = (k + r + 1) * ((k + r).choose r * r.factorial * k.factorial) := by ring
        _ = (k + r + 1) * (k + r).factorial := by rw [hch']
        _ = (k + (r + 1)).factorial := hfac.symm
        _ = (k + (r + 1)).choose (r + 1) * (r + 1).factorial * k.factorial := hch.symm
    exact 𝓽 (𝔳 k) hmul

private lemma range1_exists_prime_dvd {k n : ℕ} (hk : 100000 ≤ k) (hkn : k + 1 < n)
    (hr_le : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  by_contra! hno
  set r := n - k
  have hr2 : 2 ≤ r := by omega
  have hnr : n = k + r := by omega
  have hr_lt_k : r < k := by
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hpow : (k : ℝ) ^ (11 / 20 : ℝ) < (k : ℝ) ^ (1 : ℝ) := 𝔉 (by exact_mod_cast (by omega : 1 < k)) (by norm_num)
    rw [𝒿] at hpow
    have : (r : ℝ) < (k : ℝ) := lt_of_le_of_lt hr_le hpow
    exact_mod_cast this
  have hchoose_eq : n.choose k = (k + r).choose r := by
    rw [hnr, ← Nat.choose_symm (show r ≤ k + r by omega), 𝓨]
  have hno_r : ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ (k + r).choose r := by
    intro p hp hpk; rw [← hchoose_eq]; exact hno p hp hpk
  let S := (𝒝 k (k + r)).filter (fun m => 2 ∣ m ∨ 3 ∣ m)
  have hS_smooth : ∀ m ∈ S, ∀ q : ℕ, q.Prime → q ∣ m → q ≤ k := by
    intro m hm q hq hqm
    simp only [S, 𝒜, 𝒩] at hm
    rcases hm.2 with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht2 : 2 ≤ t := by omega
      by_contra! hqk
      have hq_not_dvd_2 : ¬ q ∣ 2 := fun h => by have := 𝓏 (by norm_num) h; omega
      have hqt : q ∣ t := (hq.dvd_mul.mp (ht ▸ hqm)).resolve_left hq_not_dvd_2
      have := 𝓏 (by omega) hqt
      omega
    · have ht2 : 2 ≤ t := by omega
      by_contra! hqk
      have hq_not_dvd_3 : ¬ q ∣ 3 := fun h => by have := 𝓏 (by norm_num) h; omega
      have hqt : q ∣ t := (hq.dvd_mul.mp (ht ▸ hqm)).resolve_left hq_not_dvd_3
      have := 𝓏 (by omega) hqt
      omega
  have hcop : Nat.Coprime (∏ m ∈ S, m) ((k + r).choose r) := by
    apply Nat.Coprime.prod_left
    intro m hm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (m.gcd ((k + r).choose r)).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hqg : q ∣ m.gcd ((k + r).choose r) := Nat.minFac_dvd _
    exact hno_r q hq (hS_smooth m hm q hq (dvd_trans hqg (Nat.gcd_dvd_left _ _)))
      (dvd_trans hqg (Nat.gcd_dvd_right _ _))
  have hdvd_prod : (∏ m ∈ S, m) ∣ ∏ m ∈ 𝒝 k (k + r), m := 𝖜 S (𝒝 k (k + r)) id (𝓫 _ _)
  rw [prod_Ioc_eq_choose_mul_factorial] at hdvd_prod
  have hdvd_fac : (∏ m ∈ S, m) ∣ r.factorial :=
    hcop.dvd_of_dvd_mul_left hdvd_prod
  have hprod_le : ∏ m ∈ S, m ≤ r.factorial := 𝓏 (𝔳 r) hdvd_fac
  have hk_pow_le : k ^ S.card ≤ r ^ r := by
    calc k ^ S.card = ∏ _m ∈ S, k := by simp
      _ ≤ ∏ m ∈ S, m := 𝖘 (fun m hm => by
            simp only [S, 𝒜, 𝒩] at hm; omega)
      _ ≤ r.factorial := hprod_le
      _ ≤ r ^ r := Nat.factorial_le_pow r
  by_cases hr40 : r ≤ 40
  · have hScard : r / 2 ≤ S.card := card_mul_two_or_three_Ioc k r
    have h1 : k ^ (r / 2) ≤ r ^ r := le_trans (𝓭 (by omega) hScard) hk_pow_le
    by_cases hr3 : r ≤ 3
    · have hScard1 : 1 ≤ r / 2 := by omega
      have h2 : k ≤ r ^ r := by
        simpa [pow_one] using le_trans (𝓭 (by omega) hScard1) h1
      have h3 : r ^ r ≤ 3 ^ 3 := by interval_cases r <;> norm_num
      omega
    · have h2r5 : 2 * r ≤ 5 * (r / 2) := by omega
      have hpow5 : (k ^ (r / 2)) ^ 5 ≤ (r ^ r) ^ 5 := 𝔦 h1 5
      rw [← pow_mul, ← pow_mul] at hpow5
      have hleft : k ^ (2 * r) ≤ k ^ (r / 2 * 5) := 𝓭 (by omega) (by omega)
      have hright : r ^ (r * 5) ≤ 40 ^ (5 * r) := by
        rw [mul_comm r 5]; exact 𝔦 hr40 _
      have hcmp : (k ^ 2) ^ r ≤ (40 ^ 5) ^ r := by
        rw [← pow_mul, ← pow_mul]; exact le_trans hleft (le_trans hpow5 hright)
      have hk2 : 40 ^ 5 < k ^ 2 := by nlinarith
      have := Nat.pow_lt_pow_left hk2 (show r ≠ 0 by omega)
      omega
  · have hr41 : 41 ≤ r := by omega
    have hScard : 4 * (r / 6) ≤ S.card := card_mul_two_or_three_Ioc_six k r
    have h7 : 7 * r ≤ 12 * S.card := by omega
    have hk_r : (k : ℝ) ^ (S.card : ℝ) ≤ (r : ℝ) ^ (r : ℝ) := by
      rw [𝒶, 𝒶]; exact_mod_cast hk_pow_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hlog : (S.card : ℝ) * 𝒞 k ≤ (r : ℝ) * 𝒞 r := by
      have h1 := 𝓅 (𝒭 hk_pos _) hk_r
      rwa [𝕁 hk_pos, 𝕁 hr_pos] at h1
    have hlog_r : 𝒞 r ≤ (11 / 20 : ℝ) * 𝒞 k := by
      have h1 := 𝓅 hr_pos hr_le
      rwa [𝕁 hk_pos] at h1
    have hlog_k_pos : 0 < 𝒞 (k : ℝ) := ě (by exact_mod_cast (by omega : 1 < k))
    have h7r : (7 : ℝ) * (r : ℝ) ≤ 12 * (S.card : ℝ) := by exact_mod_cast h7
    nlinarith

/- ### Section 2: Chebyshev 1852 bounds (`0.921 x ≤ θ(x) ≤ 1.106 x`) and Divisor Bound -/

private noncomputable def Tfun (N : ℕ) : ℝ := ∑ n ∈ 𝒣 1 N, 𝒞 n
private noncomputable def psi (N : ℕ) : ℝ := ∑ n ∈ 𝒣 1 N, Λ n
private noncomputable def theta (N : ℕ) : ℝ :=
  ∑ p ∈ (𝒣 1 N).filter 𝓍, 𝒞 p

private lemma Tfun_lower (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * 𝒞 N - N + 1 ≤ Tfun N := by
  induction N, hN using 𝓊 with
  | base => simp [Tfun]
  | succ n hn ih =>
    have hIcc : 𝒣 1 (n + 1) = insert (n + 1) (𝒣 1 n) := by
      ext x; simp only [𝒧, 𝒻]; omega
    unfold Tfun at ih ⊢
    rw [hIcc, 𝒷 (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : 𝒞 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have h := 𝓧 (div_pos hn1_pos hn_pos)
      have heq : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    rw [𝓵 hn1_pos.ne' hn_pos.ne'] at hlog_le
    have hmul : (n : ℝ) * (𝒞 ((n + 1 : ℕ) : ℝ) - 𝒞 (n : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_le hn_pos.le
      rwa [mul_one_div_cancel hn_pos.ne'] at this
    push_cast at hmul ⊢
    linarith

private lemma Tfun_upper (N : ℕ) (hN : 1 ≤ N) :
    Tfun N ≤ (N : ℝ) * 𝒞 N - N + 2 + 𝒞 N := by
  have hharm : ∀ m : ℕ, 1 ≤ m →
      Tfun m ≤ (m : ℝ) * 𝒞 m - m + 1 + ∑ j ∈ 𝒣 2 m, (1 / (j : ℝ)) := by
    intro m hm
    induction m, hm using 𝓊 with
    | base => simp [Tfun]
    | succ n hn ih =>
      have hIcc : 𝒣 1 (n + 1) = insert (n + 1) (𝒣 1 n) := by
        ext x; simp only [𝒧, 𝒻]; omega
      have hIcc2 : 𝒣 2 (n + 1) = insert (n + 1) (𝒣 2 n) := by
        ext x; simp only [𝒧, 𝒻]; omega
      unfold Tfun at ih ⊢
      rw [hIcc, 𝒷 (by simp), hIcc2, 𝒷 (by simp)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_le : 𝒞 ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
        have h := 𝓧 (div_pos hn_pos hn1_pos)
        have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        linarith
      rw [𝓵 hn_pos.ne' hn1_pos.ne'] at hlog_le
      have hlog_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ 𝒞 ((n + 1 : ℕ) : ℝ) - 𝒞 (n : ℝ) := by
        linarith
      have hmul : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ≤
          (n : ℝ) * (𝒞 ((n + 1 : ℕ) : ℝ) - 𝒞 (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge hn_pos.le
      have hfrac : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      rw [hfrac] at hmul
      push_cast at hmul ⊢
      linarith
  have hsum_le : ∑ j ∈ 𝒣 2 N, (1 / (j : ℝ)) ≤ 𝒞 N + 1 := by
    have hstep : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ 𝒣 2 m, (1 / (j : ℝ)) ≤ 𝒞 m := by
      intro m hm
      induction m, hm using 𝓊 with
      | base => simp
      | succ n hn ih =>
        have hIcc2 : 𝒣 2 (n + 1) = insert (n + 1) (𝒣 2 n) := by
          ext x; simp only [𝒧, 𝒻]; omega
        rw [hIcc2, 𝒷 (by simp)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog_le : 𝒞 ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
          have h := 𝓧 (div_pos hn_pos hn1_pos)
          have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hn1_pos.ne']; ring
          linarith
        rw [𝓵 hn_pos.ne' hn1_pos.ne'] at hlog_le
        linarith
    linarith [hstep N hN]
  linarith [hharm N hN]

private lemma Tfun_eq_sum_psi (N : ℕ) :
    Tfun N = ∑ m ∈ 𝒣 1 N, psi (N / m) := by
  unfold Tfun psi
  have hlog : ∀ n ∈ 𝒣 1 N, 𝒞 (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (𝓶 (n := n)).symm
  rw [𝒢 rfl hlog]
  have h1 : ∑ n ∈ 𝒣 1 N, ∑ d ∈ n.divisors, Λ d =
      ∑ n ∈ 𝒣 1 N, ∑ d ∈ 𝒣 1 N, if d ∣ n then Λ d else 0 := by
    refine 𝒢 rfl fun n hn => ?_
    rw [𝓃, 𝒴, add_zero]
    refine 𝒢 ?_ fun _ _ => rfl
    ext d; simp only [𝓄, 𝒜, 𝒧] at hn ⊢
    constructor
    · rintro ⟨hdn, hn0⟩
      exact ⟨⟨𝓉 hdn (by omega), le_trans (𝓏 (by omega) hdn) hn.2⟩, hdn⟩
    · rintro ⟨⟨_, _⟩, hdn⟩; exact ⟨hdn, by omega⟩
  rw [h1, 𝓁]
  have h2 : ∑ d ∈ 𝒣 1 N, ∑ n ∈ 𝒣 1 N, (if d ∣ n then Λ d else 0) =
      ∑ d ∈ 𝒣 1 N, ∑ m ∈ 𝒣 1 (N / d), Λ d := by
    refine 𝒢 rfl fun d hd => ?_
    rw [𝓃, 𝒴, add_zero, 𝓔, 𝓔]
    congr 1
    have hd_pos : 0 < d := (𝒧.mp hd).1
    have hbij : ((𝒣 1 N).filter (fun n => d ∣ n)) =
        (𝒣 1 (N / d)).image (fun m => d * m) := by
      ext n; simp only [𝒜, 𝒧, 𝓰]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, m, rfl⟩
        exact ⟨m, ⟨by nlinarith, (𝓘 hd_pos).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (𝓘 hd_pos).mp hmN⟩,
          ⟨m, rfl⟩⟩
    rw [hbij, 𝔊 _ (fun a b h => 𝕂 hd_pos h)]
  rw [h2]
  have h3 : ∑ d ∈ 𝒣 1 N, ∑ m ∈ 𝒣 1 (N / d), Λ d =
      ∑ d ∈ 𝒣 1 N, ∑ m ∈ 𝒣 1 N, if d * m ≤ N then Λ d else 0 := by
    refine 𝒢 rfl fun d hd => ?_
    have hd_pos : 0 < d := (𝒧.mp hd).1
    rw [𝓃, 𝒴, add_zero]
    refine 𝒢 ?_ fun _ _ => rfl
    ext m; simp only [𝒜, 𝒧]
    constructor
    · intro ⟨hm1, hmN⟩
      have hdm : d * m ≤ N := by rw [mul_comm]; exact (𝓘 hd_pos).mp hmN
      exact ⟨⟨hm1, le_trans (𝕐 m hd_pos) hdm⟩, hdm⟩
    · intro ⟨⟨hm1, _⟩, hdm⟩
      exact ⟨hm1, (𝓘 hd_pos).mpr (by linarith)⟩
  rw [h3, 𝓁]
  refine 𝒢 rfl fun m hm => ?_
  have hm_pos : 0 < m := (𝒧.mp hm).1
  rw [𝓃, 𝒴, add_zero]
  refine 𝒢 ?_ fun _ _ => rfl
  ext d; simp only [𝒜, 𝒧]
  constructor
  · intro ⟨⟨hd1, _⟩, hdm⟩
    exact ⟨hd1, (𝓘 hm_pos).mpr hdm⟩
  · intro ⟨hd1, hdN⟩
    have hdm : d * m ≤ N := (𝓘 hm_pos).mp hdN
    exact ⟨⟨hd1, le_trans (𝓴 d hm_pos) hdm⟩, hdm⟩

private lemma psi_mono : Monotone psi := by
  intro a b hab
  unfold psi
  exact 𝓈 (𝔷 hab)
    (fun _ _ _ => 𝒽)

private def chebCoeff (m : ℕ) : ℤ :=
  (1 : ℤ) - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0) -
    (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

private def chebPrefix (M : ℕ) : ℤ := ∑ m ∈ 𝒣 1 M, chebCoeff m

private lemma chebCoeff_period (m : ℕ) : chebCoeff (m + 30) = chebCoeff m := by
  unfold chebCoeff
  have h2 : 2 ∣ m + 30 ↔ 2 ∣ m := by omega
  have h3 : 3 ∣ m + 30 ↔ 3 ∣ m := by omega
  have h5 : 5 ∣ m + 30 ↔ 5 ∣ m := by omega
  have h30 : 30 ∣ m + 30 ↔ 30 ∣ m := by omega
  simp [h2, h3, h5, h30]

private lemma chebPrefix_period (M : ℕ) : chebPrefix (M + 30) = chebPrefix M := by
  have hsum30 : ∑ j ∈ 𝒣 1 30, chebCoeff j = 0 := by decide
  have hsplit : 𝒣 1 (M + 30) = 𝒣 1 M ∪ 𝒣 (M + 1) (M + 30) := by
    ext x; simp only [𝒧, 𝔯]; omega
  have hdisj : Disjoint (𝒣 1 M) (𝒣 (M + 1) (M + 30)) := by
    rw [𝓹]; intro x hx1 hx2; simp only [𝒧] at hx1 hx2; omega
  unfold chebPrefix
  rw [hsplit, 𝔭 hdisj]
  suffices h0 : ∑ m ∈ 𝒣 (M + 1) (M + 30), chebCoeff m = 0 by omega
  have hshift : ∀ k : ℕ, ∑ m ∈ 𝒣 (k + 1) (k + 30), chebCoeff m =
      ∑ j ∈ 𝒣 1 30, chebCoeff j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 𝒣 (k + 2) (k + 31) = insert (k + 31) (𝒣 (k + 2) (k + 30)) := by
        ext x; simp only [𝒧, 𝒻]; omega
      have h2 : 𝒣 (k + 1) (k + 30) = insert (k + 1) (𝒣 (k + 2) (k + 30)) := by
        ext x; simp only [𝒧, 𝒻]; omega
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 30 = k + 31 by omega, h1, 𝒷 (by simp)]
      rw [h2, 𝒷 (by simp)] at ih
      have hp : chebCoeff (k + 31) = chebCoeff (k + 1) := by
        simpa [show k + 1 + 30 = k + 31 by omega] using chebCoeff_period (k + 1)
      omega
  rw [hshift M, hsum30]

private lemma chebPrefix_bounds (M : ℕ) : 0 ≤ chebPrefix M ∧ chebPrefix M ≤ 1 := by
  induction M using 𝕇 with
  | h M ih =>
    by_cases hM : M < 30
    · have : ∀ m : Fin 30, 0 ≤ chebPrefix m.val ∧ chebPrefix m.val ≤ 1 := by decide
      exact this ⟨M, hM⟩
    · have hsub : M = (M - 30) + 30 := by omega
      rw [hsub, chebPrefix_period]
      exact ih (M - 30) (by omega)

private lemma chebPrefix_small :
    chebPrefix 1 = 1 ∧ chebPrefix 2 = 1 ∧ chebPrefix 3 = 1 ∧ chebPrefix 4 = 1 ∧
    chebPrefix 5 = 1 ∧ chebPrefix 6 = 0 := by decide

private lemma chebU_eq_sum (N : ℕ) :
    Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30) =
      ∑ m ∈ 𝒣 1 N, (chebCoeff m : ℝ) * psi (N / m) := by
  have hdiv : ∀ d : ℕ, 1 ≤ d →
      Tfun (N / d) = ∑ m ∈ 𝒣 1 N, (if d ∣ m then (1 : ℝ) else 0) * psi (N / m) := by
    intro d hd
    rw [Tfun_eq_sum_psi]
    have hbij : (𝒣 1 N).filter (fun m => d ∣ m) =
        (𝒣 1 (N / d)).image (fun q => d * q) := by
      ext m; simp only [𝒜, 𝒧, 𝓰]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, q, rfl⟩
        exact ⟨q, ⟨by nlinarith, (𝓘 (by omega)).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (𝓘 (by omega)).mp hqN⟩,
          ⟨q, rfl⟩⟩
    have hsum : ∑ m ∈ 𝒣 1 N, (if d ∣ m then (1 : ℝ) else 0) * psi (N / m) =
        ∑ m ∈ (𝒣 1 N).filter (fun m => d ∣ m), psi (N / m) := by
      simp only [ite_mul, one_mul, zero_mul, ← 𝓑]
    rw [hsum, hbij, 𝔮 (fun a _ b _ h => 𝕂 (by omega) h)]
    refine 𝒢 rfl fun q _ => ?_
    rw [Nat.div_div_eq_div_mul]
  rw [Tfun_eq_sum_psi N, hdiv 2 (by norm_num), hdiv 3 (by norm_num),
    hdiv 5 (by norm_num), hdiv 30 (by norm_num)]
  simp only [← 𝔅, ← 𝓌]
  refine 𝒢 rfl fun m _ => ?_
  unfold chebCoeff
  split_ifs <;> push_cast <;> ring

private lemma chebU_bounds_psi (N : ℕ) (hN : 6 ≤ N) :
    psi N - psi (N / 6) ≤
      Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30) ∧
    Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30) ≤ psi N := by
  rw [chebU_eq_sum]
  have habel : ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ 𝒣 1 M, (chebCoeff m : ℝ) * psi (N / m) =
        (chebPrefix M : ℝ) * psi (N / M) +
          ∑ m ∈ 𝒣 1 (M - 1), (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) := by
    intro M hM
    induction M, hM using 𝓊 with
    | base => simp [chebPrefix]
    | succ m hm ih =>
      have hIcc1 : 𝒣 1 (m + 1) = insert (m + 1) (𝒣 1 m) := by
        ext x; simp only [𝒧, 𝒻]; omega
      have hIcc2 : 𝒣 1 m = insert m (𝒣 1 (m - 1)) := by
        ext x; simp only [𝒧, 𝒻]; omega
      have hpref : chebPrefix (m + 1) = chebPrefix m + chebCoeff (m + 1) := by
        unfold chebPrefix; rw [hIcc1, 𝒷 (by simp)]; ring
      rw [hIcc1, 𝒷 (by simp), ih, 𝓨, hIcc2, 𝒷 (by simp; omega), hpref]
      push_cast; ring
  rw [habel N (by omega)]
  have hdiff_nn : ∀ m ∈ 𝒣 1 (N - 1), 0 ≤ psi (N / m) - psi (N / (m + 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := (𝒧.mp hm).1
    have hle : N / (m + 1) ≤ N / m := 𝔧 (by omega) (by omega)
    linarith [psi_mono hle]
  have hpsi_nn : ∀ x, 0 ≤ psi x := fun x => 𝓷 (fun _ _ => 𝒽)
  have hS_lo : ∀ m, (0 : ℝ) ≤ (chebPrefix m : ℝ) := fun m => by exact_mod_cast (chebPrefix_bounds m).1
  have hS_hi : ∀ m, (chebPrefix m : ℝ) ≤ 1 := fun m => by exact_mod_cast (chebPrefix_bounds m).2
  constructor
  · have hsub5 : 𝒣 1 5 ⊆ 𝒣 1 (N - 1) := 𝔷 (by omega)
    have hge5 : ∑ m ∈ 𝒣 1 5, (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) ≤
        ∑ m ∈ 𝒣 1 (N - 1), (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) := 𝓈 hsub5 (fun m hm _ => mul_nonneg (hS_lo m) (hdiff_nn m hm))
    have h5eq : ∑ m ∈ 𝒣 1 5, (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) =
        psi N - psi (N / 6) := by
      have hIcc5 : 𝒣 1 5 = {1, 2, 3, 4, 5} := by decide
      rw [hIcc5]
      simp [chebPrefix_small.1, chebPrefix_small.2.1, chebPrefix_small.2.2.1,
        chebPrefix_small.2.2.2.1, chebPrefix_small.2.2.2.2.1]
    have h0 : 0 ≤ (chebPrefix N : ℝ) * psi (N / N) := mul_nonneg (hS_lo N) (hpsi_nn _)
    linarith
  · have hle : (chebPrefix N : ℝ) * psi (N / N) +
        ∑ m ∈ 𝒣 1 (N - 1), (chebPrefix m : ℝ) * (psi (N / m) - psi (N / (m + 1))) ≤
        1 * psi (N / N) + ∑ m ∈ 𝒣 1 (N - 1), 1 * (psi (N / m) - psi (N / (m + 1))) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (hS_hi N) (hpsi_nn _))
        (𝒳 fun m hm => mul_le_mul_of_nonneg_right (hS_hi m) (hdiff_nn m hm))
    have htel : ∀ M : ℕ, 1 ≤ M →
        psi (N / M) + ∑ m ∈ 𝒣 1 (M - 1), (psi (N / m) - psi (N / (m + 1))) = psi N := by
      intro M hM
      induction M, hM using 𝓊 with
      | base => simp
      | succ m hm ih =>
        have hIcc2 : 𝒣 1 m = insert m (𝒣 1 (m - 1)) := by
          ext x; simp only [𝒧, 𝒻]; omega
        rw [𝓨, hIcc2, 𝒷 (by simp; omega)]
        linarith
    have := htel N (by omega)
    simp only [one_mul] at hle
    linarith

private lemma log_three_div_two_bounds :
    (40546 / 100000 : ℝ) < 𝒞 (3 / 2 : ℝ) ∧ 𝒞 (3 / 2 : ℝ) < (40547 / 100000 : ℝ) := by
  have h1 := 𝔞 (x := (40546 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  have h2 := 𝔞 (x := (40547 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  simp only [𝔙, 𝔪, 𝓎, 𝕃] at h1 h2
  rw [abs_le] at h1 h2
  have he1 : 𝔇 (40546 / 100000 : ℝ) < (3 / 2 : ℝ) := by norm_num at h1; linarith
  have he2 : (3 / 2 : ℝ) < 𝔇 (40547 / 100000 : ℝ) := by norm_num at h2; linarith
  constructor
  · have := 𝔛 (𝔏 _) he1; rwa [𝔈] at this
  · have := 𝔛 (by norm_num) he2; rwa [𝔈] at this

private lemma log_five_div_four_bounds :
    (22314 / 100000 : ℝ) < 𝒞 (5 / 4 : ℝ) ∧ 𝒞 (5 / 4 : ℝ) < (22315 / 100000 : ℝ) := by
  have h1 := 𝔞 (x := (22314 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  have h2 := 𝔞 (x := (22315 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  simp only [𝔙, 𝔪, 𝓎, 𝕃] at h1 h2
  rw [abs_le] at h1 h2
  have he1 : 𝔇 (22314 / 100000 : ℝ) < (5 / 4 : ℝ) := by norm_num at h1; linarith
  have he2 : (5 / 4 : ℝ) < 𝔇 (22315 / 100000 : ℝ) := by norm_num at h2; linarith
  constructor
  · have := 𝔛 (𝔏 _) he1; rwa [𝔈] at this
  · have := 𝔛 (by norm_num) he2; rwa [𝔈] at this

private lemma chebA_bounds :
    let A : ℝ := 𝒞 2 / 2 + 𝒞 3 / 3 + 𝒞 5 / 5 - 𝒞 30 / 30
    (9212 / 10000 : ℝ) ≤ A ∧ A ≤ (9214 / 10000 : ℝ) := by
  have h2lo : (69314 / 100000 : ℝ) < 𝒞 2 := by
    have := 𝔐; linarith
  have h2hi : 𝒞 2 < (69315 / 100000 : ℝ) := by
    have := Ě; linarith
  have h3eq : 𝒞 (3 : ℝ) = 𝒞 2 + 𝒞 (3 / 2 : ℝ) := by
    rw [← 𝔘 (by norm_num) (by norm_num)]; norm_num
  have h5eq : 𝒞 (5 : ℝ) = 2 * 𝒞 2 + 𝒞 (5 / 4 : ℝ) := by
    have h4 : 𝒞 (4 : ℝ) = 2 * 𝒞 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, 𝕆]; norm_num
    rw [← h4, ← 𝔘 (by norm_num) (by norm_num)]; norm_num
  have h30eq : 𝒞 (30 : ℝ) = 𝒞 2 + 𝒞 3 + 𝒞 5 := by
    rw [← 𝔘 (by norm_num) (by norm_num), ← 𝔘 (by norm_num) (by norm_num)]
    norm_num
  have h32 := log_three_div_two_bounds
  have h54 := log_five_div_four_bounds
  dsimp only
  rw [h30eq, h3eq, h5eq]
  constructor <;> linarith

private lemma Tfun_div_approx (N d : ℕ) (hd : 1 ≤ d) (hNd : d ≤ N) :
    |(Tfun (N / d) - ((N : ℝ) / d * 𝒞 (N / d) - (N : ℝ) / d))| ≤
      2 * 𝒞 N + 4 := by
  have hq : 1 ≤ N / d := 𝔔 hNd (by omega)
  have hlo := Tfun_lower (N / d) hq
  have hhi := Tfun_upper (N / d) hq
  have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := 𝔺
  have hq_ge : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    have : N < (N / d + 1) * d := by
      have := 𝓖 N (show 0 < d by omega); linarith
    exact_mod_cast this.le
  have hq_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hq
  have hNd_pos : (0 : ℝ) < (N : ℝ) / d := div_pos (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_q_le : 𝒞 ((N / d : ℕ) : ℝ) ≤ 𝒞 ((N : ℝ) / d) := 𝓅 hq_pos hq_le
  have hlog_Nd_le : 𝒞 ((N : ℝ) / d) ≤ 𝒞 (N : ℝ) := 𝓅 hNd_pos (div_le_self hN_pos.le (by exact_mod_cast hd))
  have hlog_q_nn : 0 ≤ 𝒞 ((N / d : ℕ) : ℝ) := 𝓇 (by exact_mod_cast hq)
  have hlog_diff : 𝒞 ((N : ℝ) / d) - 𝒞 ((N / d : ℕ) : ℝ) ≤ 1 / ((N / d : ℕ) : ℝ) := by
    rw [← 𝓵 hNd_pos.ne' hq_pos.ne']
    have h1 := 𝓧 (div_pos hNd_pos hq_pos)
    have h2 : ((N : ℝ) / d) / ((N / d : ℕ) : ℝ) - 1 ≤ 1 / ((N / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hq_pos, add_mul, one_mul, div_mul_cancel₀ _ hq_pos.ne']
      linarith
    linarith
  have hmul_diff : ((N / d : ℕ) : ℝ) * (𝒞 ((N : ℝ) / d) - 𝒞 ((N / d : ℕ) : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlog_diff hq_pos.le
    rwa [mul_one_div_cancel hq_pos.ne'] at this
  have h1 : ((N / d : ℕ) : ℝ) * 𝒞 ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) / d * 𝒞 ((N : ℝ) / d) :=
    mul_le_mul hq_le hlog_q_le hlog_q_nn hNd_pos.le
  have h2 : (N : ℝ) / d * 𝒞 ((N : ℝ) / d) - ((N / d : ℕ) : ℝ) * 𝒞 ((N / d : ℕ) : ℝ) ≤ 𝒞 N + 1 := by
    have hsplit : (N : ℝ) / d * 𝒞 ((N : ℝ) / d) - ((N / d : ℕ) : ℝ) * 𝒞 ((N / d : ℕ) : ℝ) =
        ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * 𝒞 ((N : ℝ) / d) +
        ((N / d : ℕ) : ℝ) * (𝒞 ((N : ℝ) / d) - 𝒞 ((N / d : ℕ) : ℝ)) := by ring
    rw [hsplit]
    have ha : ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) * 𝒞 ((N : ℝ) / d) ≤ 1 * 𝒞 N :=
      mul_le_mul (by linarith) hlog_Nd_le (by linarith) (by norm_num)
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma chebU_asymp (N : ℕ) (hN : 30 ≤ N) :
    let U := Tfun N - Tfun (N / 2) - Tfun (N / 3) - Tfun (N / 5) + Tfun (N / 30)
    (9212 / 10000 : ℝ) * N - (10 * 𝒞 N + 20) ≤ U ∧
    U ≤ (9214 / 10000 : ℝ) * N + (10 * 𝒞 N + 20) := by
  have h1 := Tfun_div_approx N 1 (by norm_num) (by omega)
  have h2 := Tfun_div_approx N 2 (by norm_num) (by omega)
  have h3 := Tfun_div_approx N 3 (by norm_num) (by omega)
  have h5 := Tfun_div_approx N 5 (by norm_num) (by omega)
  have h30 := Tfun_div_approx N 30 (by norm_num) (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one, 𝕓] at h1 h2 h3 h5 h30
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmain :
      ((N : ℝ) * 𝒞 N - N) -
      ((N : ℝ) / 2 * 𝒞 ((N : ℝ) / 2) - (N : ℝ) / 2) -
      ((N : ℝ) / 3 * 𝒞 ((N : ℝ) / 3) - (N : ℝ) / 3) -
      ((N : ℝ) / 5 * 𝒞 ((N : ℝ) / 5) - (N : ℝ) / 5) +
      ((N : ℝ) / 30 * 𝒞 ((N : ℝ) / 30) - (N : ℝ) / 30) =
      (𝒞 2 / 2 + 𝒞 3 / 3 + 𝒞 5 / 5 - 𝒞 30 / 30) * N := by
    rw [𝓵 hN_pos.ne' (by norm_num), 𝓵 hN_pos.ne' (by norm_num), 𝓵 hN_pos.ne' (by norm_num), 𝓵 hN_pos.ne' (by norm_num)]
    ring
  rw [abs_le] at h1 h2 h3 h5 h30
  have hA := chebA_bounds
  dsimp only at hA ⊢
  have hAlo : (9212 / 10000 : ℝ) * N ≤
      (𝒞 2 / 2 + 𝒞 3 / 3 + 𝒞 5 / 5 - 𝒞 30 / 30) * N :=
    mul_le_mul_of_nonneg_right hA.1 hN_pos.le
  have hAhi : (𝒞 2 / 2 + 𝒞 3 / 3 + 𝒞 5 / 5 - 𝒞 30 / 30) * N ≤
      (9214 / 10000 : ℝ) * N :=
    mul_le_mul_of_nonneg_right hA.2 hN_pos.le
  constructor <;> linarith

private lemma psi_upper_all (N : ℕ) :
    psi N ≤ (110568 / 100000 : ℝ) * N + 20 * (𝒞 (N + 2)) ^ 2 + 100 := by
  induction N using 𝕇 with
  | h N ih =>
    by_cases hN30 : N < 30
    · have hpsi_le : psi N ≤ (N : ℝ) * 𝒞 (N + 2) := by
        unfold psi
        calc ∑ n ∈ 𝒣 1 N, Λ n
            ≤ ∑ _n ∈ 𝒣 1 N, 𝒞 (N + 2) := by
              refine 𝒳 fun n hn => ?_
              have hn' := 𝒧.mp hn
              calc Λ n ≤ 𝒞 n := 𝓲
                _ ≤ 𝒞 (N + 2) := 𝓅 (by exact_mod_cast hn'.1) (by exact_mod_cast (by omega : n ≤ N + 2))
          _ = (N : ℝ) * 𝒞 (N + 2) := by simp
      have hlog32 : 𝒞 ((N : ℝ) + 2) ≤ 4 := by
        have h1 : (N : ℝ) + 2 ≤ 𝔇 4 := by
          have := č (x := (4 : ℝ)) (by norm_num) 5
          simp only [𝔙, 𝔪, 𝓎, 𝕃] at this
          norm_num at this
          have hN' : (N : ℝ) ≤ 29 := by exact_mod_cast (by omega : N ≤ 29)
          linarith
        have := 𝓅 (by positivity) h1
        rwa [𝔈] at this
      have hN' : (N : ℝ) ≤ 29 := by exact_mod_cast (by omega : N ≤ 29)
      have h1 : (N : ℝ) * 𝒞 (N + 2) ≤ 29 * 4 := by
        nlinarith [𝓇 (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith)]
      have hsq : 0 ≤ (𝒞 ((N : ℝ) + 2)) ^ 2 := sq_nonneg _
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := 𝒾 N
      -- Note: 29 * 4 = 116; when N >= 16, 1.10568 * N + 100 >= 117.6; when N < 16, 16 * 4 = 64 <= 100!
      by_cases hN16 : N < 16
      · have : (N : ℝ) * 𝒞 (N + 2) ≤ 15 * 4 := by
          have : (N : ℝ) ≤ 15 := by exact_mod_cast (by omega : N ≤ 15)
          nlinarith [𝓇 (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith)]
        linarith
      · have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ N)
        linarith
    · have hN30 : 30 ≤ N := by omega
      have hU := (chebU_bounds_psi N (by omega)).1
      have hU_hi := (chebU_asymp N hN30).2
      have hih := ih (N / 6) (Nat.div_lt_self (by omega) (by norm_num))
      have hdiv_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := 𝔺
      have hlog_step : 𝒞 (((N / 6 : ℕ) : ℝ) + 2) ≤ 𝒞 ((N : ℝ) + 2) - 1 := by
        have hpos1 : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) + 2 := by positivity
        have hpos2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hratio : (((N / 6 : ℕ) : ℝ) + 2) * 𝔇 1 ≤ (N : ℝ) + 2 := by
          have he : 𝔇 1 ≤ 3 := by
            have := 𝕘; linarith
          have hN30' : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN30
          nlinarith
        have hlg := 𝓅 (mul_pos hpos1 (𝔏 1)) hratio
        rw [𝔘 hpos1.ne' (𝔏 1).ne', 𝔈] at hlg
        linarith
      have hlog_ge2 : (2 : ℝ) ≤ 𝒞 ((N : ℝ) + 2) := by
        have he2 : 𝔇 2 ≤ (N : ℝ) + 2 := by
          have h1 := 𝕘
          have h2 : 𝔇 2 = 𝔇 1 * 𝔇 1 := by
            rw [← ğ]; norm_num
          have hN30' : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN30
          nlinarith [𝔏 1]
        have := 𝓅 (𝔏 2) he2
        rwa [𝔈] at this
      have hsq_diff : (𝒞 (((N / 6 : ℕ) : ℝ) + 2)) ^ 2 ≤
          (𝒞 ((N : ℝ) + 2)) ^ 2 - 2 * 𝒞 ((N : ℝ) + 2) + 1 := by
        have hnn : 0 ≤ 𝒞 (((N / 6 : ℕ) : ℝ) + 2) := 𝓇 (by linarith)
        nlinarith
      have hlogN_le : 𝒞 (N : ℝ) ≤ 𝒞 ((N : ℝ) + 2) := 𝓅 (by exact_mod_cast (by omega : 0 < N)) (by linarith)
      linarith

private lemma psi_sub_theta_le (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ psi N - theta N ∧ psi N - theta N ≤ 2 * 𝒰 N * (𝒞 N + 1) ^ 2 := by
  unfold psi theta
  have htheta_eq : ∑ p ∈ (𝒣 1 N).filter 𝓍, 𝒞 p =
      ∑ p ∈ (𝒣 1 N).filter 𝓍, Λ p := 𝒢 rfl fun p hp =>
      (𝓩 (𝒜.mp hp).2).symm
  rw [htheta_eq]
  have hdiff : ∑ n ∈ 𝒣 1 N, Λ n - ∑ p ∈ (𝒣 1 N).filter 𝓍, Λ p =
      ∑ n ∈ (𝒣 1 N).filter (fun n => ¬ n.Prime), Λ n := by
    have hsplit := 𝒯 (𝒣 1 N) 𝓍 (fun n => Λ n)
    linarith
  rw [hdiff]
  refine ⟨𝓷 (fun _ _ => 𝒽), ?_⟩
  let S := (𝒣 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hS_eq : ∑ n ∈ (𝒣 1 N).filter (fun n => ¬ n.Prime), Λ n = ∑ n ∈ S, Λ n := by
    symm
    refine 𝔩 (fun n hn => by
      simp only [S, 𝒜] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) ?_
    intro n hn hnS
    simp only [S, 𝒜] at hn hnS
    have hnp : ¬ IsPrimePow n := fun hpp => hnS ⟨hn.1, hn.2, hpp⟩
    exact 𝕩.mpr hnp
  rw [hS_eq]
  let Pset := (𝒣 1 (𝔎 N)).filter 𝓍
  let Kset := 𝒣 2 (Nat.log 2 N)
  have hS_sub : S ⊆ (Pset ×ˢ Kset).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, 𝒜, 𝒧] at hn
    obtain ⟨⟨hn1, hnN⟩, hnotp, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnotp; exact hnotp hp
    have hp_sq : p ^ 2 ≤ N := le_trans (𝓭 hp.pos hk2) hnN
    have hp_le : p ≤ 𝔎 N := 𝕹.mpr (by nlinarith)
    have hk_le : k ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans (𝔦 hp.two_le k) hnN)
    exact 𝓰.mpr ⟨(p, k), 𝖟.mpr
      ⟨𝒜.mpr ⟨𝒧.mpr ⟨hp.pos, hp_le⟩, hp⟩,
       𝒧.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hcard_S : (S.card : ℝ) ≤ 𝒰 N * (Nat.log 2 N : ℝ) := by
    have h1 : S.card ≤ (Pset ×ˢ Kset).card := le_trans (𝓆 hS_sub) Ć
    have h2 : Pset.card ≤ 𝔎 N := by
      calc Pset.card ≤ (𝒣 1 (𝔎 N)).card := 𝓆 (𝓫 _ _)
        _ = 𝔎 N := by simp
    have h3 : Kset.card ≤ Nat.log 2 N := by simp [Kset]
    have h4 : S.card ≤ 𝔎 N * Nat.log 2 N := by
      rw [ą] at h1; exact le_trans h1 (𝕀 h2 h3)
    have hsq_le : (𝔎 N : ℝ) ≤ 𝒰 N := by
      rw [𝕲 (𝒾 _) (𝒾 _), sq]
      exact_mod_cast 𝕸 N
    calc (S.card : ℝ) ≤ (𝔎 N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast h4
      _ ≤ 𝒰 N * (Nat.log 2 N : ℝ) := mul_le_mul_of_nonneg_right hsq_le (𝒾 _)
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * 𝒞 N := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast 𝕙 2 (by omega : N ≠ 0)
    have hlg := 𝓅 (by positivity) h2pow
    rw [𝕆] at hlg
    have hl2 : (1 / 2 : ℝ) < 𝒞 2 := by have := 𝔐; linarith
    nlinarith [𝒾 (α := ℝ) (Nat.log 2 N)]
  have hlogN_nn : 0 ≤ 𝒞 (N : ℝ) := 𝓇 (by exact_mod_cast (by omega : 1 ≤ N))
  calc ∑ n ∈ S, Λ n
      ≤ ∑ _n ∈ S, 𝒞 N := by
        refine 𝒳 fun n hn => ?_
        have hn' := (𝒜.mp hn).1
        have hn'' := 𝒧.mp hn'
        exact le_trans 𝓲
          (𝓅 (by exact_mod_cast hn''.1) (by exact_mod_cast hn''.2))
    _ = (S.card : ℝ) * 𝒞 N := by simp
    _ ≤ (𝒰 N * (2 * 𝒞 N)) * 𝒞 N := by
        have h1 : (S.card : ℝ) ≤ 𝒰 N * (2 * 𝒞 N) :=
          le_trans hcard_S (mul_le_mul_of_nonneg_left hlog2 (𝓱 _))
        exact mul_le_mul_of_nonneg_right h1 hlogN_nn
    _ ≤ 2 * 𝒰 N * (𝒞 N + 1) ^ 2 := by
        have hsq : 𝒞 (N : ℝ) ^ 2 ≤ (𝒞 N + 1) ^ 2 := by nlinarith
        have hsnn : 0 ≤ 𝒰 N := 𝓱 _
        nlinarith

private lemma theta_eventually_bounds :
    ∀ᶠ N : ℕ in atTop, (921 / 1000 : ℝ) * N ≤ theta N ∧ theta N ≤ (1106 / 1000 : ℝ) * N := by
  have hlo1 : ∀ᶠ N : ℕ in atTop,
      10 * 𝒞 N + 20 + 2 * 𝒰 N * (𝒞 N + 1) ^ 2 ≤ (2 / 10000 : ℝ) * N := by
    have hlog := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop).bound (show (0 : ℝ) < 1 by norm_num)
    have hrp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev := hrp.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 1000000 by norm_num))
    filter_upwards [hlog, hev, eventually_ge_atTop (100000 : ℕ)] with N hlg hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    simp only [𝔸, 𝓚] at hlg
    rw [abs_of_nonneg (𝓇 hN1), abs_of_pos (𝒭 hNpos _), one_mul] at hlg
    have hlog1 : 𝒞 (N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := 𝓙 hN1 (by norm_num)
      linarith
    have hsq : 𝒰 (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := 𝔒 _
    have hterm : 2 * 𝒰 (N : ℝ) * (𝒞 N + 1) ^ 2 ≤ 8 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (𝒞 (N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by
        nlinarith [𝓇 hN1]
      have h2 : (2 * (N : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, ← 𝒶 ((N : ℝ) ^ (1 / 8 : ℝ)) 2, ← 𝒹 hNpos.le]
        norm_num
      have h3 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← 𝒪 hNpos]; norm_num
      rw [hsq]
      nlinarith [𝒭 hNpos (1 / 2 : ℝ)]
    have hterm2 : (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) * N := by
      calc (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ) + 1) := by norm_num
        _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := 𝒪 hNpos _ _
        _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) * N := by rw [𝒿]
    have hlog_le_N : 10 * 𝒞 (N : ℝ) + 20 ≤ 30 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := 𝒤 hN1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := 𝓙 hN1 (by norm_num)
      linarith
    nlinarith
  have hhi1 : ∀ᶠ N : ℕ in atTop,
      20 * (𝒞 ((N : ℝ) + 2)) ^ 2 + 100 ≤ (32 / 100000 : ℝ) * N := by
    have hlog := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).bound
      (show (0 : ℝ) < 1 by norm_num)
    have hrp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev := hrp.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 10000000 by norm_num))
    filter_upwards [hlog, hev, eventually_ge_atTop (1000000 : ℕ)] with N hlg hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    simp only [𝔸, 𝓚] at hlg
    rw [abs_of_nonneg (𝓇 (by linarith)),
      abs_of_pos (𝒭 (by linarith : (0 : ℝ) < (N : ℝ) + 2) _), one_mul] at hlg
    have hsq : (𝒞 ((N : ℝ) + 2)) ^ 2 ≤ ((N : ℝ) + 2) ^ (1 / 2 : ℝ) := by
      have h1 : (𝒞 ((N : ℝ) + 2)) ^ 2 ≤ (((N : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ 2 := by
        nlinarith [𝓇 (show (1 : ℝ) ≤ (N : ℝ) + 2 by linarith)]
      have h2 : (((N : ℝ) + 2) ^ (1 / 4 : ℝ)) ^ 2 = ((N : ℝ) + 2) ^ (1 / 2 : ℝ) := by
        rw [← 𝒶 _ 2, ← 𝒹 (by linarith)]; norm_num
      linarith
    have hadd : ((N : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hle : (N : ℝ) + 2 ≤ 4 * (N : ℝ) := by linarith
      calc ((N : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (4 * (N : ℝ)) ^ (1 / 2 : ℝ) := 𝒵 (by linarith) hle (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := 𝓋 (by norm_num) hNpos.le
        _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            have : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← 𝒶,
                ← 𝒹 (by norm_num)]; norm_num
            rw [this]
    have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) * N := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by norm_num
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := 𝒪 hNpos _ _
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * N := by rw [𝒿]
    have h100 : (100 : ℝ) ≤ 100 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := 𝓙 hN1 (by norm_num)
      linarith
    nlinarith
  filter_upwards [hlo1, hhi1, eventually_ge_atTop (30 : ℕ)] with N hlo hhi hN30
  have hU := chebU_bounds_psi N (by omega)
  have hUa := chebU_asymp N hN30
  have hst := psi_sub_theta_le N (by omega)
  have hup := psi_upper_all N
  dsimp only at hUa
  constructor <;> linarith

private lemma theta_dyadic_lower :
    ∀ᶠ P : ℕ in atTop, (7 / 10 : ℝ) * P ≤ theta (2 * P) - theta P := by
  have ht2 : Tendsto (fun P : ℕ => 2 * P) atTop atTop :=
    𝓬.mpr fun b => 𝔂.mpr ⟨b, fun P hP => by omega⟩
  filter_upwards [theta_eventually_bounds, ht2.eventually theta_eventually_bounds] with P hP h2P
  have hlo := h2P.1
  have hhi := hP.2
  push_cast at hlo
  linarith

private lemma theta_five_eighths_lower :
    ∀ᶠ k : ℕ in atTop, (2 / 100 : ℝ) * k ≤ theta (5 * k / 8) - theta (k / 2) := by
  have ht1 : Tendsto (fun k : ℕ => 5 * k / 8) atTop atTop :=
    𝓬.mpr fun b => 𝔂.mpr ⟨2 * b + 8, fun k hk => by omega⟩
  have ht2 : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    𝓬.mpr fun b => 𝔂.mpr ⟨2 * b + 2, fun k hk => by omega⟩
  filter_upwards [ht1.eventually theta_eventually_bounds, ht2.eventually theta_eventually_bounds,
    eventually_ge_atTop (10000 : ℕ)] with k h1 h2 hk
  have hlo := h1.1
  have hhi := h2.2
  have h58 : (5 : ℝ) * k / 8 - 1 ≤ ((5 * k / 8 : ℕ) : ℝ) := by
    have : 5 * k < 8 * (5 * k / 8 + 1) := by omega
    have : (5 : ℝ) * k < 8 * (((5 * k / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have h12 : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := 𝔺
  have hk' : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma divisors_card_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ 1000 := ⟨2 ^ 1000, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2000 : ℝ) ^ B := ⟨(2000 : ℝ) ^ B, rfl⟩
  have hC_pos : 0 < C := by rw [hC]; exact pow_pos (by norm_num) B
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn0
  have hfact : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn0).symm
  have hprod_cast : ((n.divisors.card : ℕ) : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [hcard, Nat.cast_prod]
  have hpow_cast : (n : ℝ) ^ (1 / 1000 : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := by
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [hfact]
      push_cast; rfl
    rw [hcast, Ğ _ _ (fun p _ => pow_nonneg (𝒾 p) _)]
  rw [hprod_cast, hpow_cast]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < B then (2000 : ℝ) else 1) * ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p
    have he1 : 1 ≤ e := 𝔫 (Finsupp.mem_support_iff.mp hp)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have he_div_nn : (0 : ℝ) ≤ (e : ℝ) / 1000 := div_nonneg (𝒾 e) (by norm_num)
    have hpe : ((p : ℝ) ^ e) ^ (1 / 1000 : ℝ) = (p : ℝ) ^ ((e : ℝ) / 1000) := by
      rw [← 𝒶, ← 𝒹 hp_pos.le]; congr 1; ring
    rw [hpe]
    split_ifs with hlt
    · have h2le : (2 : ℝ) ^ ((e : ℝ) / 1000) ≤ (p : ℝ) ^ ((e : ℝ) / 1000) := 𝒵 (by norm_num) (by exact_mod_cast hprime.two_le) he_div_nn
      have hexp : 1 + (e : ℝ) * 𝒞 2 / 1000 ≤ (2 : ℝ) ^ ((e : ℝ) / 1000) := by
        rw [ė (by norm_num : (0 : ℝ) < 2)]
        have := Ĥ (𝒞 2 * ((e : ℝ) / 1000))
        linarith only [this]
      have hl2 : (1 / 2 : ℝ) < 𝒞 2 := by have := 𝔐; linarith only [this]
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := 𝒾 e
      push_cast
      nlinarith only [h2le, hexp, hl2, he_nn]
    · have hge : B ≤ p := Nat.le_of_not_lt hlt
      have h2e : (2 : ℝ) ^ e ≤ (p : ℝ) ^ ((e : ℝ) / 1000) := by
        calc (2 : ℝ) ^ e = ((2 : ℝ) ^ (1000 : ℝ)) ^ ((e : ℝ) / 1000) := by
              rw [← 𝒹 (by norm_num : (0 : ℝ) ≤ 2), ← 𝒶]
              congr 1; ring
          _ ≤ (p : ℝ) ^ ((e : ℝ) / 1000) := by
              apply 𝒵 (𝒨 (by norm_num) _) _ he_div_nn
              rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, 𝒶]
              exact_mod_cast (hB ▸ hge)
      have he_le_2e : e + 1 ≤ 2 ^ e := 𝕥 (@Nat.lt_two_pow_self e)
      have he_r : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he_le_2e
      linarith only [h2e, he_r]
  have h1 : ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      (∏ p ∈ n.primeFactors, (if p < B then (2000 : ℝ) else 1)) *
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := by
    rw [← 𝖗]
    exact 𝖙 (fun _ _ => 𝒾 _) hterm
  have h2 : ∏ p ∈ n.primeFactors, (if p < B then (2000 : ℝ) else 1) ≤ C := by
    have hfilt : ∏ p ∈ n.primeFactors, (if p < B then (2000 : ℝ) else 1) =
        (2000 : ℝ) ^ (n.primeFactors.filter (· < B)).card := by
      rw [← 𝖛, 𝖝]
    rw [hfilt, hC]
    have hcard_le : (n.primeFactors.filter (· < B)).card ≤ B := by
      have hsub : n.primeFactors.filter (· < B) ⊆ 𝒡 B := fun p hp =>
        𝒬.mpr (𝒜.mp hp).2
      exact le_trans (𝓆 hsub) (by simp)
    exact pow_le_pow_right₀ (by norm_num) hcard_le
  have hprod_nn : 0 ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ (1 / 1000 : ℝ) := 𝖖 fun _ _ => 𝒨 (pow_nonneg (𝒾 _) _) _
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hprod_nn)

/- ### Section 3: Van der Corput Derivative Tests (j = 1 and inductive j ≥ 2) -/

private noncomputable def e (t : ℝ) : ℂ := 𝖍 (2 * Real.pi * 𝓂 * t)

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 : ℂ) * Real.pi * 𝓂 * t = ((2 * Real.pi * t : ℝ) : ℂ) * 𝓂 by
    push_cast; ring]
  exact 𝖆 _

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← 𝖌]
  congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← 𝖋]
  congr 1
  simp [𝖐, map_ofNat]

private lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_add_int (x : ℝ) (m : ℤ) : e (x + m) = e x := by
  rw [e_add]
  suffices h : e (m : ℝ) = 1 by rw [h, mul_one]
  unfold e
  rw [show (2 : ℂ) * Real.pi * 𝓂 * (m : ℝ) = (m : ℤ) * (2 * Real.pi * 𝓂) by
    push_cast; ring]
  exact 𝖊 m

private lemma norm_sum_e_neg (s : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ n ∈ s, e (-f n)‖ = ‖∑ n ∈ s, e (f n)‖ := by
  have h : ∑ n ∈ s, e (-f n) = starRingEnd ℂ (∑ n ∈ s, e (f n)) := by
    rw [map_sum]
    exact 𝒢 rfl fun n _ => e_neg (f n)
  rw [h, 𝖇]

private lemma two_mul_le_sin_pi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ 𝒺 (Real.pi * x) := by
  have h := ę (show 0 ≤ Real.pi * x by positivity)
    (show Real.pi * x ≤ Real.pi / 2 by nlinarith [𝓥])
  have hpi : (2 : ℝ) / Real.pi * (Real.pi * x) = 2 * x := by
    field_simp [𝓥.ne']
  linarith

private lemma one_sub_e_inv_formula {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    (1 - e θ)⁻¹ = (1 / 2 : ℂ) + (𝓂 / 2) *
      ((𝒼 (Real.pi * θ) / 𝒺 (Real.pi * θ) : ℝ) : ℂ) := by
  set s : ℝ := 𝒺 (Real.pi * θ)
  set c : ℝ := 𝒼 (Real.pi * θ)
  have hsin_pos : 0 < s := lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hθ0.le hθ1)
  have hsin_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have he_eq : e θ = (𝒼 (2 * (Real.pi * θ)) : ℂ) +
      (𝒺 (2 * (Real.pi * θ)) : ℂ) * 𝓂 := by
    unfold e
    rw [show (2 : ℂ) * Real.pi * 𝓂 * θ = ((2 * (Real.pi * θ) : ℝ) : ℂ) * 𝓂 by
      push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
  have hcos2 : 𝒼 (2 * (Real.pi * θ)) = 1 - 2 * s ^ 2 := by
    rw [𝔓]; linarith [𝓛 (Real.pi * θ)]
  have hsin2 : 𝒺 (2 * (Real.pi * θ)) = 2 * s * c := 𝕤 _
  have hpyth : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by
    exact_mod_cast 𝓛 (Real.pi * θ)
  have hmul : (1 - e θ) * ((1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)) = 1 := by
    rw [he_eq, hcos2, hsin2]
    push_cast
    field_simp [hsin_ne]
    linear_combination (2 * (s : ℂ)) * hpyth - (2 * (s : ℂ) * (c : ℂ) ^ 2) * 𝖓
  exact inv_eq_of_mul_eq_one_right hmul

private lemma norm_one_sub_e_inv_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ‖(1 - e θ)⁻¹‖ ≤ 1 / (4 * θ) := by
  have hsin_ge : 2 * θ ≤ 𝒺 (Real.pi * θ) := two_mul_le_sin_pi hθ0.le hθ1
  have hsin_pos : 0 < 𝒺 (Real.pi * θ) := by linarith
  have hform := one_sub_e_inv_formula hθ0 hθ1
  rw [hform]
  set s := 𝒺 (Real.pi * θ)
  set c := 𝒼 (Real.pi * θ)
  have hnorm_sq : ‖(1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)‖ ^ 2 = 1 / (4 * s ^ 2) := by
    have hre : ((1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)).re = 1 / 2 := by simp
    have him : ((1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)).im = c / (2 * s) := by
      simp [div_eq_mul_inv]; field_simp [hsin_pos.ne']
    rw [𝕝, 𝕄, hre, him]
    have hpyth : s ^ 2 + c ^ 2 = 1 := 𝓛 (Real.pi * θ)
    field_simp [hsin_pos.ne']
    linarith
  have hnorm : ‖(1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)‖ = 1 / (2 * s) := by
    have hnn1 : 0 ≤ ‖(1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)‖ := norm_nonneg _
    have hnn2 : 0 ≤ 1 / (2 * s) := by positivity
    have hsq : ‖(1 / 2 : ℂ) + (𝓂 / 2) * ((c / s : ℝ) : ℂ)‖ ^ 2 = (1 / (2 * s)) ^ 2 := by
      rw [hnorm_sq]; ring
    nlinarith
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma cot_pi_sub_nonneg {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1 / 2) :
    0 ≤ 𝒼 (Real.pi * x) / 𝒺 (Real.pi * x) - 𝒼 (Real.pi * y) / 𝒺 (Real.pi * y) := by
  have hsx : 0 < 𝒺 (Real.pi * x) :=
    lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hx0.le (le_trans hxy hy1))
  have hsy : 0 < 𝒺 (Real.pi * y) :=
    lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi (le_trans hx0.le hxy) hy1)
  have heq : 𝒼 (Real.pi * x) / 𝒺 (Real.pi * x) - 𝒼 (Real.pi * y) / 𝒺 (Real.pi * y) = 𝒺 (Real.pi * y - Real.pi * x) / (𝒺 (Real.pi * x) * 𝒺 (Real.pi * y)) := by
    rw [Đ]
    field_simp [hsx.ne', hsy.ne']
  rw [heq]
  apply div_nonneg _ (mul_pos hsx hsy).le
  apply ē
  · nlinarith [𝓥]
  · nlinarith [𝓥]

private lemma kusmin_landau_core {a b : ℕ} {f : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hmono : (∀ n, a ≤ n → n + 2 < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) ∨
             (∀ n, a ≤ n → n + 2 < b → f (n + 2) - f (n + 1) ≤ f (n + 1) - f n))
    (hlo : ∀ n, a ≤ n → n + 1 < b → lam ≤ f (n + 1) - f n)
    (hhi : ∀ n, a ≤ n → n + 1 < b → f (n + 1) - f n ≤ 1 / 2) :
    ‖∑ n ∈ 𝒠 a b, e (f n)‖ ≤ 1 + 1 / lam := by
  by_cases hba : b ≤ a
  · rw [ċ (by omega), 𝓎, norm_zero]; positivity
  by_cases hba1 : b = a + 1
  · subst hba1
    rw [show 𝒠 a (a + 1) = {a} by ext x; simp, 𝔋, norm_e]
    have : 0 ≤ 1 / lam := by positivity
    linarith
  have hba2 : a + 2 ≤ b := by omega
  let θ : ℕ → ℝ := fun n => f (n + 1) - f n
  let c : ℕ → ℂ := fun n => (1 - e (θ n))⁻¹
  have h1sub_ne : ∀ n, a ≤ n → n + 1 < b → 1 - e (θ n) ≠ 0 := by
    intro n ha hb h0
    have hθ0 : 0 < θ n := lt_of_lt_of_le hlam (hlo n ha hb)
    have hθ1 : θ n ≤ 1 / 2 := hhi n ha hb
    have hsin_pos : 0 < 𝒺 (Real.pi * θ n) :=
      lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hθ0.le hθ1)
    have hre1 : (e (θ n)).re = 1 := by
      have : e (θ n) = 1 := sub_eq_zero.mp h0 |>.symm
      rw [this]; simp
    have hre2 : (e (θ n)).re = 𝒼 (2 * (Real.pi * θ n)) := by
      unfold e
      rw [show (2 : ℂ) * Real.pi * 𝓂 * θ n = ((2 * (Real.pi * θ n) : ℝ) : ℂ) * 𝓂 by
        push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
      simp only [𝔄, 𝓐, 𝔃, 𝓺, mul_zero, 𝓡, 𝓻, mul_one, sub_zero, add_zero]
    rw [hre2, 𝔓] at hre1
    nlinarith [sq_pos_of_pos hsin_pos, 𝓛 (Real.pi * θ n)]
  have hterm : ∀ n, a ≤ n → n + 1 < b → e (f n) = c n * (e (f n) - e (f (n + 1))) := by
    intro n ha hb
    have hdiff : e (f n) - e (f (n + 1)) = e (f n) * (1 - e (θ n)) := by
      have : f (n + 1) = f n + θ n := by dsimp [θ]; ring
      rw [this, e_add]; ring
    rw [hdiff]
    dsimp [c]
    have hne := h1sub_ne n ha hb
    field_simp [hne]
  have hsbp : ∀ m : ℕ, a + 1 ≤ m → m ≤ b - 1 →
      ∑ n ∈ 𝒠 a m, e (f n) =
        c a * e (f a) - c (m - 1) * e (f m) +
        ∑ n ∈ 𝒠 a (m - 1), (c (n + 1) - c n) * e (f (n + 1)) := by
    intro m hm1 hmb
    induction m, hm1 using 𝓊 with
    | base =>
      rw [show 𝒠 a (a + 1) = {a} by ext x; simp,
        show a + 1 - 1 = a by omega, Ċ, 𝓎, 𝔋, add_zero]
      have := hterm a (le_refl a) (by omega)
      linear_combination this
    | succ k hk ih =>
      have hIco1 : 𝒠 a (k + 1) = insert k (𝒠 a k) := by
        ext x; simp only [𝒥, 𝒻]; omega
      have hIco2 : 𝒠 a k = insert (k - 1) (𝒠 a (k - 1)) := by
        ext x; simp only [𝒥, 𝒻]; omega
      rw [hIco1, 𝒷 (by simp), ih (by omega), 𝓨, hIco2, 𝒷 (by simp)]
      have htk := hterm k (by omega) (by omega)
      have hkm : k - 1 + 1 = k := by omega
      rw [hkm]
      linear_combination htk
  have hsplit_top : 𝒠 a b = insert (b - 1) (𝒠 a (b - 1)) := by
    ext x; simp only [𝒥, 𝒻]; omega
  rw [hsplit_top, 𝒷 (by simp), hsbp (b - 1) (by omega) (le_refl _)]
  have hnorm_le : ‖e (f (b - 1)) + (c a * e (f a) - c (b - 1 - 1) * e (f (b - 1)) +
      ∑ n ∈ 𝒠 a (b - 1 - 1), (c (n + 1) - c n) * e (f (n + 1)))‖ ≤
      1 + ‖c a‖ + ‖c (b - 2)‖ + ∑ n ∈ 𝒠 a (b - 2), ‖c (n + 1) - c n‖ := by
    have hb2eq : b - 1 - 1 = b - 2 := by omega
    rw [hb2eq]
    calc ‖e (f (b - 1)) + (c a * e (f a) - c (b - 2) * e (f (b - 1)) +
            ∑ n ∈ 𝒠 a (b - 2), (c (n + 1) - c n) * e (f (n + 1)))‖
        ≤ ‖e (f (b - 1))‖ + ‖c a * e (f a) - c (b - 2) * e (f (b - 1)) +
            ∑ n ∈ 𝒠 a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖ := norm_add_le _ _
      _ ≤ 1 + (‖c a * e (f a)‖ + ‖c (b - 2) * e (f (b - 1))‖ +
            ‖∑ n ∈ 𝒠 a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖) := by
          rw [norm_e]
          have h1 := norm_add_le (c a * e (f a) - c (b - 2) * e (f (b - 1)))
            (∑ n ∈ 𝒠 a (b - 2), (c (n + 1) - c n) * e (f (n + 1)))
          have h2 := norm_sub_le (c a * e (f a)) (c (b - 2) * e (f (b - 1)))
          linarith
      _ ≤ 1 + ‖c a‖ + ‖c (b - 2)‖ + ∑ n ∈ 𝒠 a (b - 2), ‖c (n + 1) - c n‖ := by
          have ha1 : ‖c a * e (f a)‖ = ‖c a‖ := by rw [norm_mul, norm_e, mul_one]
          have hb1 : ‖c (b - 2) * e (f (b - 1))‖ = ‖c (b - 2)‖ := by rw [norm_mul, norm_e, mul_one]
          have hsum : ‖∑ n ∈ 𝒠 a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖ ≤
              ∑ n ∈ 𝒠 a (b - 2), ‖c (n + 1) - c n‖ := by
            calc ‖∑ n ∈ 𝒠 a (b - 2), (c (n + 1) - c n) * e (f (n + 1))‖
                ≤ ∑ n ∈ 𝒠 a (b - 2), ‖(c (n + 1) - c n) * e (f (n + 1))‖ :=
                  norm_sum_le _ _
              _ = ∑ n ∈ 𝒠 a (b - 2), ‖c (n + 1) - c n‖ := 𝒢 rfl fun n _ => by rw [norm_mul, norm_e, mul_one]
          linarith
  have hca : ‖c a‖ ≤ 1 / (4 * lam) := by
    have hθa0 : 0 < θ a := lt_of_lt_of_le hlam (hlo a (le_refl a) (by omega))
    have hθa1 : θ a ≤ 1 / 2 := hhi a (le_refl a) (by omega)
    exact le_trans (norm_one_sub_e_inv_le hθa0 hθa1)
      (one_div_le_one_div_of_le (by positivity) (by linarith [hlo a (le_refl a) (by omega)]))
  have hcb : ‖c (b - 2)‖ ≤ 1 / (4 * lam) := by
    have hθb0 : 0 < θ (b - 2) := lt_of_lt_of_le hlam (hlo (b - 2) (by omega) (by omega))
    have hθb1 : θ (b - 2) ≤ 1 / 2 := hhi (b - 2) (by omega) (by omega)
    exact le_trans (norm_one_sub_e_inv_le hθb0 hθb1)
      (one_div_le_one_div_of_le (by positivity) (by linarith [hlo (b - 2) (by omega) (by omega)]))
  let cotPi : ℕ → ℝ := fun n => 𝒼 (Real.pi * θ n) / 𝒺 (Real.pi * θ n)
  have hcot_nn : ∀ n, a ≤ n → n + 1 < b → 0 ≤ cotPi n := by
    intro n ha hb
    have hθ0 : 0 < θ n := lt_of_lt_of_le hlam (hlo n ha hb)
    have hθ1 : θ n ≤ 1 / 2 := hhi n ha hb
    apply div_nonneg
    · exact ġ ⟨by nlinarith [𝓥], by nlinarith [𝓥]⟩
    · exact (lt_of_lt_of_le (by linarith) (two_mul_le_sin_pi hθ0.le hθ1)).le
  have hcot_le : ∀ n, a ≤ n → n + 1 < b → cotPi n ≤ 1 / (2 * lam) := by
    intro n ha hb
    have hθ0 : 0 < θ n := lt_of_lt_of_le hlam (hlo n ha hb)
    have hθ1 : θ n ≤ 1 / 2 := hhi n ha hb
    have hs : 2 * lam ≤ 𝒺 (Real.pi * θ n) :=
      le_trans (by linarith [hlo n ha hb]) (two_mul_le_sin_pi hθ0.le hθ1)
    have hcos : 𝒼 (Real.pi * θ n) ≤ 1 := Ģ _
    calc 𝒼 (Real.pi * θ n) / 𝒺 (Real.pi * θ n)
        ≤ 1 / 𝒺 (Real.pi * θ n) := div_le_div_of_nonneg_right hcos (by linarith)
      _ ≤ 1 / (2 * lam) := one_div_le_one_div_of_le (by positivity) hs
  have hdiff_norm : ∀ n ∈ 𝒠 a (b - 2),
      ‖c (n + 1) - c n‖ = |cotPi (n + 1) - cotPi n| / 2 := by
    intro n hn
    rw [𝒥] at hn
    have h1 := one_sub_e_inv_formula (lt_of_lt_of_le hlam (hlo (n + 1) (by omega) (by omega)))
      (hhi (n + 1) (by omega) (by omega))
    have h0 := one_sub_e_inv_formula (lt_of_lt_of_le hlam (hlo n (by omega) (by omega)))
      (hhi n (by omega) (by omega))
    change ‖(1 - e (θ (n + 1)))⁻¹ - (1 - e (θ n))⁻¹‖ = _
    rw [h1, h0]
    have hsub : ((1 / 2 : ℂ) + 𝓂 / 2 * (cotPi (n + 1) : ℂ)) -
        ((1 / 2 : ℂ) + 𝓂 / 2 * (cotPi n : ℂ)) =
        (𝓂 / 2) * ((cotPi (n + 1) - cotPi n : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, norm_mul, norm_div, 𝖈, 𝖃, 𝓪, 𝓚]
    ring
  have htel_sum : ∑ n ∈ 𝒠 a (b - 2), ‖c (n + 1) - c n‖ ≤ 1 / (4 * lam) := by
    rw [𝒢 rfl hdiff_norm]
    rcases hmono with hinc | hdec
    · have hterm_eq : ∀ n ∈ 𝒠 a (b - 2),
          |cotPi (n + 1) - cotPi n| / 2 = (cotPi n - cotPi (n + 1)) / 2 := by
        intro n hn
        rw [𝒥] at hn
        have hge : 0 ≤ cotPi n - cotPi (n + 1) :=
          cot_pi_sub_nonneg (lt_of_lt_of_le hlam (hlo n (by omega) (by omega)))
            (hinc n (by omega) (by omega)) (hhi (n + 1) (by omega) (by omega))
        rw [abs_of_nonpos (by linarith)]; ring
      rw [𝒢 rfl hterm_eq]
      have htel : ∀ m, a ≤ m → ∑ n ∈ 𝒠 a m, (cotPi n - cotPi (n + 1)) / 2 =
          (cotPi a - cotPi m) / 2 := by
        intro m hm
        induction m, hm using 𝓊 with
        | base => simp
        | succ k hk ih =>
          have hIco : 𝒠 a (k + 1) = insert k (𝒠 a k) := by
            ext x; simp only [𝒥, 𝒻]; omega
          rw [hIco, 𝒷 (by simp), ih]; ring
      rw [htel (b - 2) (by omega)]
      have h1 := hcot_le a (le_refl a) (by omega)
      have h2 := hcot_nn (b - 2) (by omega) (by omega)
      have hdiv : 1 / (4 * lam) = (1 / (2 * lam)) / 2 := by ring
      linarith
    · have hterm_eq : ∀ n ∈ 𝒠 a (b - 2),
          |cotPi (n + 1) - cotPi n| / 2 = (cotPi (n + 1) - cotPi n) / 2 := by
        intro n hn
        rw [𝒥] at hn
        have hge : 0 ≤ cotPi (n + 1) - cotPi n :=
          cot_pi_sub_nonneg (lt_of_lt_of_le hlam (hlo (n + 1) (by omega) (by omega)))
            (hdec n (by omega) (by omega)) (hhi n (by omega) (by omega))
        rw [abs_of_nonneg hge]
      rw [𝒢 rfl hterm_eq]
      have htel : ∀ m, a ≤ m → ∑ n ∈ 𝒠 a m, (cotPi (n + 1) - cotPi n) / 2 =
          (cotPi m - cotPi a) / 2 := by
        intro m hm
        induction m, hm using 𝓊 with
        | base => simp
        | succ k hk ih =>
          have hIco : 𝒠 a (k + 1) = insert k (𝒠 a k) := by
            ext x; simp only [𝒥, 𝒻]; omega
          rw [hIco, 𝒷 (by simp), ih]; ring
      rw [htel (b - 2) (by omega)]
      have h1 := hcot_le (b - 2) (by omega) (by omega)
      have h2 := hcot_nn a (le_refl a) (by omega)
      have hdiv : 1 / (4 * lam) = (1 / (2 * lam)) / 2 := by ring
      linarith
  have h14 : 1 / (4 * lam) + 1 / (4 * lam) + 1 / (4 * lam) ≤ 1 / lam := by
    have : 0 < 1 / lam := by positivity
    linarith [show 1 / (4 * lam) = (1 / 4) * (1 / lam) by ring]
  linarith

private lemma deriv_bounds_of_second_deriv {f : ℝ → ℝ} {u v lo hi : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Set.Icc u v, DifferentiableAt ℝ f x)
    (hlo : ∀ x ∈ Set.Icc u v, lo ≤ deriv f x)
    (hhi : ∀ x ∈ Set.Icc u v, deriv f x ≤ hi) :
    lo * (v - u) ≤ f v - f u ∧ f v - f u ≤ hi * (v - u) := by
  by_cases heq : u = v
  · subst heq; simp
  have hlt : u < v := lt_of_le_of_ne huv heq
  have hcont : ContinuousOn f (Set.Icc u v) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := fun x hx =>
    (hf x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
  have hcIcc : c ∈ Set.Icc u v := ⟨hc.1.le, hc.2.le⟩
  have hsub_pos : 0 < v - u := sub_pos.mpr hlt
  have heq_mul : f v - f u = deriv f c * (v - u) := by
    rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
  rw [heq_mul]
  exact ⟨mul_le_mul_of_nonneg_right (hlo c hcIcc) hsub_pos.le,
         mul_le_mul_of_nonneg_right (hhi c hcIcc) hsub_pos.le⟩

private lemma vdc_second_deriv {a b : ℕ} {f : ℝ → ℝ} {lam A : ℝ}
    (hab : a < b) (hlam : 0 < lam) (hA : 1 ≤ A)
    (hf0 : ∀ x ∈ Set.Icc (a : ℝ) b, DifferentiableAt ℝ f x)
    (hf1 : ∀ x ∈ Set.Icc (a : ℝ) b, DifferentiableAt ℝ (deriv f) x)
    (hlo : ∀ x ∈ Set.Icc (a : ℝ) b, lam ≤ deriv (deriv f) x)
    (hhi : ∀ x ∈ Set.Icc (a : ℝ) b, deriv (deriv f) x ≤ A * lam) :
    ‖∑ n ∈ 𝒠 a b, e (f n)‖ ≤
      16 * A * ((b - a : ℕ) : ℝ) *
        (𝒰 lam + ((b - a : ℕ) : ℝ)⁻¹ + ((b - a : ℕ) : ℝ)⁻¹ * (𝒰 lam)⁻¹) := by
  set N : ℝ := ((b - a : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
  have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ b - a by omega)
  have hsq_pos : 0 < 𝒰 lam := Ď.mpr hlam
  have htriv : ‖∑ n ∈ 𝒠 a b, e (f n)‖ ≤ N := by
    calc ‖∑ n ∈ 𝒠 a b, e (f n)‖
        ≤ ∑ n ∈ 𝒠 a b, ‖e (f n)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ 𝒠 a b, (1 : ℝ) := 𝒢 rfl fun n _ => norm_e _
      _ = N := by simp [N]
  by_cases hlam_big : 1 / 4 ≤ lam
  · have hsq_ge : 1 / 2 ≤ 𝒰 lam := by
      have : (1 / 2 : ℝ) ^ 2 ≤ lam := by linarith
      exact (𝕲 (by norm_num) hlam.le).mpr this
    have h1 : 0 ≤ N⁻¹ := by positivity
    have h2 : 0 ≤ N⁻¹ * (𝒰 lam)⁻¹ := by positivity
    have hAN : 2 * N ≤ 16 * A * N := by nlinarith only [hA, hN_pos]
    have hsum_ge : 1 / 2 ≤ 𝒰 lam + N⁻¹ + N⁻¹ * (𝒰 lam)⁻¹ := by linarith only [hsq_ge, h1, h2]
    nlinarith only [htriv, hAN, hsum_ge, hN_pos]
  have hlam_lt : lam < 1 / 4 := lt_of_not_ge hlam_big
  set δ : ℝ := 𝒰 lam
  have hδ_pos : 0 < δ := hsq_pos
  have hδ_lt : δ < 1 / 2 := by
    have hsq : δ ^ 2 = lam := 𝕅 hlam.le
    nlinarith
  by_cases hb1 : b = a + 1
  · have hN1 : N = 1 := by simp [N, hb1]
    have hpos1 : 0 ≤ δ := hδ_pos.le
    have hpos2 : 0 ≤ δ⁻¹ := by positivity
    rw [hN1] at htriv ⊢
    norm_num at htriv ⊢
    nlinarith only [htriv, hA, hpos1, hpos2]
  have hab2 : a + 2 ≤ b := by omega
  let θ : ℕ → ℝ := fun n => f (n + 1) - f n
  have hθ_mvt : ∀ n, a ≤ n → n + 1 < b →
      ∃ ξ ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ), θ n = deriv f ξ := by
    intro n ha hb
    have hsub : Set.Icc (n : ℝ) (n + 1 : ℝ) ⊆ Set.Icc (a : ℝ) b := fun x hx =>
      ⟨le_trans (by exact_mod_cast ha) hx.1,
       le_trans hx.2 (by exact_mod_cast (show n + 1 ≤ b by omega))⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : (n : ℝ) < n + 1)
      (fun x hx => (hf0 x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hf0 x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableWithinAt)
    refine ⟨ξ, hξ, ?_⟩
    dsimp [θ]
    rw [hslope]; field_simp; ring
  have hderiv_diff : ∀ x y, (a : ℝ) ≤ x → x ≤ y → y ≤ b →
      lam * (y - x) ≤ deriv f y - deriv f x ∧ deriv f y - deriv f x ≤ A * lam * (y - x) := by
    intro x y hax hxy hyb
    have hsub : Set.Icc x y ⊆ Set.Icc (a : ℝ) b := fun t ht => ⟨le_trans hax ht.1, le_trans ht.2 hyb⟩
    exact deriv_bounds_of_second_deriv hxy (fun t ht => hf1 t (hsub ht))
      (fun t ht => hlo t (hsub ht)) (fun t ht => hhi t (hsub ht))
  have hθ_mono : ∀ n m, a ≤ n → n ≤ m → m + 1 < b → θ n ≤ θ m := by
    intro n m ha hnm hb
    by_cases heq : n = m
    · subst heq; exact le_refl _
    obtain ⟨ξ1, hξ1, h1⟩ := hθ_mvt n ha (by omega)
    obtain ⟨ξ2, hξ2, h2⟩ := hθ_mvt m (by omega) hb
    have hle : ξ1 ≤ ξ2 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
      push_cast at this
      linarith [hξ1.2, hξ2.1]
    have h1Icc : (a : ℝ) ≤ ξ1 := le_trans (by exact_mod_cast ha) hξ1.1.le
    have h2Icc : ξ2 ≤ b := le_trans hξ2.2.le (by exact_mod_cast (show m + 1 ≤ b by omega))
    have hbd := (hderiv_diff ξ1 ξ2 h1Icc hle h2Icc).1
    nlinarith
  have hθ_gap : ∀ n m, a ≤ n → n + 2 ≤ m → m + 1 < b →
      lam * ((m - n - 1 : ℕ) : ℝ) ≤ θ m - θ n := by
    intro n m ha hnm hb
    obtain ⟨ξ1, hξ1, h1⟩ := hθ_mvt n ha (by omega)
    obtain ⟨ξ2, hξ2, h2⟩ := hθ_mvt m (by omega) hb
    have hle : ξ1 ≤ ξ2 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
      push_cast at this; linarith [hξ1.2, hξ2.1]
    have h1Icc : (a : ℝ) ≤ ξ1 := le_trans (by exact_mod_cast ha) hξ1.1.le
    have h2Icc : ξ2 ≤ b := le_trans hξ2.2.le (by exact_mod_cast (show m + 1 ≤ b by omega))
    have hbd := (hderiv_diff ξ1 ξ2 h1Icc hle h2Icc).1
    have hdiff_ge : ((m - n - 1 : ℕ) : ℝ) ≤ ξ2 - ξ1 := by
      have hcast : ((m - n - 1 : ℕ) : ℝ) = (m : ℝ) - ((n : ℝ) + 1) := by
        have : m - n - 1 + (n + 1) = m := by omega
        have : (((m - n - 1) + (n + 1) : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      linarith [hξ1.2, hξ2.1]
    nlinarith
  have hθ_span : θ (b - 2) - θ a ≤ A * lam * N := by
    by_cases h2eq : a = b - 2
    · rw [← h2eq, sub_self]; positivity
    obtain ⟨ξ1, hξ1, h1⟩ := hθ_mvt a (le_refl a) (by omega)
    obtain ⟨ξ2, hξ2, h2⟩ := hθ_mvt (b - 2) (by omega) (by omega)
    have h1Icc : (a : ℝ) ≤ ξ1 := le_trans (le_refl _) hξ1.1.le
    have h2Icc : ξ2 ≤ b := le_trans hξ2.2.le (by exact_mod_cast (show b - 2 + 1 ≤ b by omega))
    have hle : ξ1 ≤ ξ2 := by
      have : ((a + 1 : ℕ) : ℝ) ≤ ((b - 2 : ℕ) : ℝ) := by exact_mod_cast (show a + 1 ≤ b - 2 by omega)
      push_cast at this; linarith [hξ1.2, hξ2.1]
    have hbd := (hderiv_diff ξ1 ξ2 h1Icc hle h2Icc).2
    have hspan : ξ2 - ξ1 ≤ N := by
      have : (b : ℝ) - (a : ℝ) = N := by
        have hba' : a + (b - a) = b := by omega
        have : ((a + (b - a) : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hba'
        push_cast at this; dsimp [N]; linarith
      linarith
    have hAl_nn : 0 ≤ A * lam := by positivity
    nlinarith
  let mMin : ℤ := 𝓣 (θ a + 1 / 2)
  let mMax : ℤ := 𝓣 (θ (b - 2) + 1 / 2)
  have hm_le : mMin ≤ mMax := 𝓼 (by linarith [hθ_mono a (b - 2) (le_refl a) (by omega) (by omega)])
  let Mset : Finset ℤ := 𝒣 mMin mMax
  let J : Finset ℕ := 𝒠 a (b - 1)
  have hpart : ∑ n ∈ J, e (f n) =
      ∑ m ∈ Mset, ∑ n ∈ J.filter (fun n => 𝓣 (θ n + 1 / 2) = m), e (f n) := by
    rw [𝖔]
    intro n hn
    rw [𝒥] at hn
    simp only [Mset, 𝒧]
    exact ⟨𝓼 (by linarith [hθ_mono a n (le_refl a) hn.1 (by omega)]), 𝓼 (by linarith [hθ_mono n (b - 2) hn.1 (by omega) (by omega)])⟩
  have hfiber_bound : ∀ m ∈ Mset,
      ‖∑ n ∈ J.filter (fun n => 𝓣 (θ n + 1 / 2) = m), e (f n)‖ ≤ 6 / δ := by
    intro m _
    let Im := J.filter (fun n => 𝓣 (θ n + 1 / 2) = m)
    let ImNeg := Im.filter (fun n => θ n < (m : ℝ) - δ)
    let ImMid := Im.filter (fun n => (m : ℝ) - δ ≤ θ n ∧ θ n ≤ (m : ℝ) + δ)
    let ImPos := Im.filter (fun n => (m : ℝ) + δ < θ n)
    have hIm_split : ∑ n ∈ Im, e (f n) =
        ∑ n ∈ ImNeg, e (f n) + ∑ n ∈ ImMid, e (f n) + ∑ n ∈ ImPos, e (f n) := by
      have h1 : ∑ n ∈ Im, e (f n) = ∑ n ∈ ImNeg, e (f n) +
          ∑ n ∈ Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ)), e (f n) :=
        (𝒯 Im (fun n => θ n < (m : ℝ) - δ) _).symm
      have h2 : ∑ n ∈ Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ)), e (f n) =
          ∑ n ∈ (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => θ n ≤ (m : ℝ) + δ), e (f n) +
          ∑ n ∈ (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => ¬ (θ n ≤ (m : ℝ) + δ)), e (f n) :=
        (𝒯 _ (fun n => θ n ≤ (m : ℝ) + δ) _).symm
      have hmid_eq : (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => θ n ≤ (m : ℝ) + δ) = ImMid := by
        ext n; simp only [ImMid, 𝒜]; constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_of_not_gt h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, not_lt.mpr h2⟩, h3⟩
      have hpos_eq : (Im.filter (fun n => ¬ (θ n < (m : ℝ) - δ))).filter (fun n => ¬ (θ n ≤ (m : ℝ) + δ)) = ImPos := by
        ext n; simp only [ImPos, 𝒜]; constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, lt_of_not_ge h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, not_lt.mpr (by linarith)⟩, not_le.mpr h2⟩
      rw [h1, h2, hmid_eq, hpos_eq]; ring
    -- Bound ImMid
    have hMid_le : ‖∑ n ∈ ImMid, e (f n)‖ ≤ 2 + 2 / δ := by
      calc ‖∑ n ∈ ImMid, e (f n)‖
          ≤ ∑ n ∈ ImMid, ‖e (f n)‖ := norm_sum_le _ _
        _ = (ImMid.card : ℝ) := by simp [norm_e]
        _ ≤ 2 + 2 / δ := by
          by_cases hne : ImMid.Nonempty
          · let n1 := ImMid.min' hne
            let n2 := ImMid.max' hne
            have hn1 : n1 ∈ ImMid := 𝔴 _ hne
            have hn2 : n2 ∈ ImMid := 𝔗 _ hne
            have hsub : ImMid ⊆ 𝒣 n1 n2 := fun x hx =>
              𝒧.mpr ⟨𝔜 _ x hx, 𝔝 _ x hx⟩
            have h12 : n1 ≤ n2 := 𝔜 _ n2 hn2
            have hcard : ImMid.card ≤ n2 - n1 + 1 := by
              have hcl := 𝓆 hsub
              simp only [𝕎] at hcl
              omega
            by_cases hclose : n2 < n1 + 2
            · have : (ImMid.card : ℝ) ≤ 2 := by exact_mod_cast (show ImMid.card ≤ 2 by omega)
              have : 0 ≤ 2 / δ := by positivity
              linarith
            · have hn1J : n1 ∈ J := (𝒜.mp (𝒜.mp hn1).1).1
              have hn2J : n2 ∈ J := (𝒜.mp (𝒜.mp hn2).1).1
              have hgap := hθ_gap n1 n2 (𝒥.mp hn1J).1 (by omega)
                (by have := (𝒥.mp hn2J).2; omega)
              have hθ1 : (m : ℝ) - δ ≤ θ n1 := (𝒜.mp hn1).2.1
              have hθ2 : θ n2 ≤ (m : ℝ) + δ := (𝒜.mp hn2).2.2
              have hlam_eq : lam = δ * δ := (𝕗 hlam.le).symm
              have hdiff_le : ((n2 - n1 - 1 : ℕ) : ℝ) ≤ 2 / δ := by
                have hmul : lam * ((n2 - n1 - 1 : ℕ) : ℝ) ≤ 2 * δ := by linarith
                rw [hlam_eq] at hmul
                have : δ * ((n2 - n1 - 1 : ℕ) : ℝ) ≤ 2 := by nlinarith
                exact (le_div_iff₀ hδ_pos).mpr (by linarith)
              have hcard_r : (ImMid.card : ℝ) ≤ ((n2 - n1 - 1 : ℕ) : ℝ) + 2 := by
                exact_mod_cast (show ImMid.card ≤ n2 - n1 - 1 + 2 by omega)
              linarith
          · rw [𝔆.mp hne, ć, 𝕴]
            positivity
    -- Helper: any subset of J defined by a monotone interval of θ is a Finset.Ico
    have hPos_le : ‖∑ n ∈ ImPos, e (f n)‖ ≤ 1 + 1 / δ := by
      by_cases hne : ImPos.Nonempty
      · let u := ImPos.min' hne
        let v := ImPos.max' hne + 1
        have hu : u ∈ ImPos := 𝔴 _ hne
        have hv : ImPos.max' hne ∈ ImPos := 𝔗 _ hne
        have huv_eq : ImPos = 𝒠 u v := by
          ext x
          simp only [𝒥]
          constructor
          · intro hx
            exact ⟨𝔜 _ x hx, 𝕦 (𝔝 _ x hx)⟩
          · intro ⟨hux, hxv⟩
            have huJ := (𝒜.mp (𝒜.mp hu).1).1
            have hvJ := (𝒜.mp (𝒜.mp hv).1).1
            have hxJ : x ∈ J := 𝒥.mpr
              ⟨le_trans (𝒥.mp huJ).1 hux, lt_of_le_of_lt (by omega) (𝒥.mp hvJ).2⟩
            have hθ_lo : θ u ≤ θ x := hθ_mono u x (𝒥.mp huJ).1 hux (by have := (𝒥.mp hxJ).2; omega)
            have hθ_hi : θ x ≤ θ (ImPos.max' hne) :=
              hθ_mono x (ImPos.max' hne) (𝒥.mp hxJ).1 (by omega) (by have := (𝒥.mp hvJ).2; omega)
            have hfl_u : 𝓣 (θ u + 1 / 2) = m := (𝒜.mp (𝒜.mp hu).1).2
            have hfl_v : 𝓣 (θ (ImPos.max' hne) + 1 / 2) = m :=
              (𝒜.mp (𝒜.mp hv).1).2
            have hfl_x : 𝓣 (θ x + 1 / 2) = m := le_antisymm
              (hfl_v ▸ 𝓼 (by linarith)) (hfl_u ▸ 𝓼 (by linarith))
            exact 𝒜.mpr ⟨𝒜.mpr ⟨hxJ, hfl_x⟩,
              lt_of_lt_of_le (𝒜.mp hu).2 hθ_lo⟩
        rw [huv_eq]
        let g : ℕ → ℝ := fun n => f n - (m : ℝ) * (n : ℝ)
        have hsum_eq : ∑ n ∈ 𝒠 u v, e (f n) = ∑ n ∈ 𝒠 u v, e (g n) := by
          refine 𝒢 rfl fun n _ => ?_
          have h2 : f n = g n + ((m * (n : ℤ) : ℤ) : ℝ) := by dsimp [g]; push_cast; ring
          rw [h2, e_add_int]
        rw [hsum_eq]
        apply kusmin_landau_core hδ_pos
        · left
          intro n hnu hnv
          have hnI : n ∈ ImPos := huv_eq ▸ 𝒥.mpr ⟨hnu, by omega⟩
          have hn1I : n + 1 ∈ ImPos := huv_eq ▸ 𝒥.mpr ⟨by omega, by omega⟩
          have hnJ := (𝒜.mp (𝒜.mp hnI).1).1
          have hn1J := (𝒜.mp (𝒜.mp hn1I).1).1
          have hmono' := hθ_mono n (n + 1) (𝒥.mp hnJ).1 (by omega)
            (by have := (𝒥.mp hn1J).2; omega)
          dsimp [g, θ] at hmono' ⊢; push_cast at hmono' ⊢
          have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
          rw [h2] at hmono'; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImPos := huv_eq ▸ 𝒥.mpr ⟨hnu, by omega⟩
          have hgt : (m : ℝ) + δ < θ n := (𝒜.mp hnI).2
          dsimp [g, θ] at hgt ⊢; push_cast; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImPos := huv_eq ▸ 𝒥.mpr ⟨hnu, by omega⟩
          have hfl : 𝓣 (θ n + 1 / 2) = m := (𝒜.mp (𝒜.mp hnI).1).2
          have hlt := 𝕖 (θ n + 1 / 2)
          rw [hfl] at hlt
          dsimp [g, θ] at hlt ⊢; push_cast; linarith
      · rw [𝔆.mp hne, 𝓎, norm_zero]; positivity
    have hNeg_le : ‖∑ n ∈ ImNeg, e (f n)‖ ≤ 1 + 1 / δ := by
      by_cases hne : ImNeg.Nonempty
      · let u := ImNeg.min' hne
        let v := ImNeg.max' hne + 1
        have hu : u ∈ ImNeg := 𝔴 _ hne
        have hv : ImNeg.max' hne ∈ ImNeg := 𝔗 _ hne
        have huv_eq : ImNeg = 𝒠 u v := by
          ext x
          simp only [𝒥]
          constructor
          · intro hx
            exact ⟨𝔜 _ x hx, 𝕦 (𝔝 _ x hx)⟩
          · intro ⟨hux, hxv⟩
            have huJ := (𝒜.mp (𝒜.mp hu).1).1
            have hvJ := (𝒜.mp (𝒜.mp hv).1).1
            have hxJ : x ∈ J := 𝒥.mpr
              ⟨le_trans (𝒥.mp huJ).1 hux, lt_of_le_of_lt (by omega) (𝒥.mp hvJ).2⟩
            have hθ_lo : θ u ≤ θ x := hθ_mono u x (𝒥.mp huJ).1 hux (by have := (𝒥.mp hxJ).2; omega)
            have hθ_hi : θ x ≤ θ (ImNeg.max' hne) :=
              hθ_mono x (ImNeg.max' hne) (𝒥.mp hxJ).1 (by omega) (by have := (𝒥.mp hvJ).2; omega)
            have hfl_u : 𝓣 (θ u + 1 / 2) = m := (𝒜.mp (𝒜.mp hu).1).2
            have hfl_v : 𝓣 (θ (ImNeg.max' hne) + 1 / 2) = m :=
              (𝒜.mp (𝒜.mp hv).1).2
            have hfl_x : 𝓣 (θ x + 1 / 2) = m := le_antisymm
              (hfl_v ▸ 𝓼 (by linarith)) (hfl_u ▸ 𝓼 (by linarith))
            exact 𝒜.mpr ⟨𝒜.mpr ⟨hxJ, hfl_x⟩,
              lt_of_le_of_lt hθ_hi (𝒜.mp hv).2⟩
        rw [huv_eq]
        let g : ℕ → ℝ := fun n => (m : ℝ) * (n : ℝ) - f n
        have hsum_eq : ‖∑ n ∈ 𝒠 u v, e (f n)‖ = ‖∑ n ∈ 𝒠 u v, e (g n)‖ := by
          rw [← norm_sum_e_neg]
          congr 1
          refine 𝒢 rfl fun n _ => ?_
          have h2 : -f n = g n + (((-m) * (n : ℤ) : ℤ) : ℝ) := by dsimp [g]; push_cast; ring
          rw [h2, e_add_int]
        rw [hsum_eq]
        apply kusmin_landau_core hδ_pos
        · right
          intro n hnu hnv
          have hnI : n ∈ ImNeg := huv_eq ▸ 𝒥.mpr ⟨hnu, by omega⟩
          have hn1I : n + 1 ∈ ImNeg := huv_eq ▸ 𝒥.mpr ⟨by omega, by omega⟩
          have hnJ := (𝒜.mp (𝒜.mp hnI).1).1
          have hn1J := (𝒜.mp (𝒜.mp hn1I).1).1
          have hmono' := hθ_mono n (n + 1) (𝒥.mp hnJ).1 (by omega)
            (by have := (𝒥.mp hn1J).2; omega)
          dsimp [g, θ] at hmono' ⊢; push_cast at hmono' ⊢
          have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
          rw [h2] at hmono'; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImNeg := huv_eq ▸ 𝒥.mpr ⟨hnu, by omega⟩
          have hlt : θ n < (m : ℝ) - δ := (𝒜.mp hnI).2
          dsimp [g, θ] at hlt ⊢; push_cast; linarith
        · intro n hnu hnv
          have hnI : n ∈ ImNeg := huv_eq ▸ 𝒥.mpr ⟨hnu, by omega⟩
          have hfl : 𝓣 (θ n + 1 / 2) = m := (𝒜.mp (𝒜.mp hnI).1).2
          have hge := 𝕷 (θ n + 1 / 2)
          rw [hfl] at hge
          dsimp [g, θ] at hge ⊢; push_cast; linarith
      · rw [𝔆.mp hne, 𝓎, norm_zero]; positivity
    have htri : ‖∑ n ∈ Im, e (f n)‖ ≤ 4 + 4 / δ := by
      rw [hIm_split]
      have h1 := norm_add_le (∑ n ∈ ImNeg, e (f n) + ∑ n ∈ ImMid, e (f n)) (∑ n ∈ ImPos, e (f n))
      have h2 := norm_add_le (∑ n ∈ ImNeg, e (f n)) (∑ n ∈ ImMid, e (f n))
      have h4eq : 4 / δ = 1 / δ + 2 / δ + 1 / δ := by ring
      linarith only [h1, h2, hMid_le, hPos_le, hNeg_le, h4eq]
    have h4le : (4 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith
    have h6eq : 6 / δ = 2 / δ + 4 / δ := by ring
    change ‖∑ n ∈ Im, e (f n)‖ ≤ 6 / δ
    linarith only [htri, h4le, h6eq]
  have hMcard : (Mset.card : ℝ) ≤ A * lam * N + 2 := by
    have hcard : (Mset.card : ℤ) = mMax - mMin + 1 := by
      rw [Int.card_Icc]; omega
    have hcard_r : (Mset.card : ℝ) = (mMax : ℝ) - (mMin : ℝ) + 1 := by exact_mod_cast hcard
    have hmax_le : (mMax : ℝ) ≤ θ (b - 2) + 1 / 2 := 𝕷 _
    have hmin_ge : θ a + 1 / 2 - 1 < (mMin : ℝ) := by linarith [𝕖 (θ a + 1 / 2)]
    linarith
  have htop : 𝒠 a b = insert (b - 1) J := by
    ext x; simp only [J, 𝒥, 𝒻]; omega
  have htotal : ‖∑ n ∈ 𝒠 a b, e (f n)‖ ≤ 1 + (A * lam * N + 2) * (6 / δ) := by
    rw [htop, 𝒷 (by simp [J])]
    calc ‖e (f ((b - 1 : ℕ) : ℝ)) + ∑ n ∈ J, e (f n)‖
        ≤ ‖e (f ((b - 1 : ℕ) : ℝ))‖ + ‖∑ n ∈ J, e (f n)‖ := norm_add_le _ _
      _ = 1 + ‖∑ m ∈ Mset, ∑ n ∈ J.filter (fun n => 𝓣 (θ n + 1 / 2) = m), e (f n)‖ := by
          rw [norm_e, hpart]
      _ ≤ 1 + ∑ m ∈ Mset, ‖∑ n ∈ J.filter (fun n => 𝓣 (θ n + 1 / 2) = m), e (f n)‖ := by
          linarith [norm_sum_le Mset (fun m => ∑ n ∈ J.filter (fun n => 𝓣 (θ n + 1 / 2) = m), e (f n))]
      _ ≤ 1 + ∑ _m ∈ Mset, (6 / δ) := by linarith [𝒳 hfiber_bound]
      _ = 1 + (Mset.card : ℝ) * (6 / δ) := by simp
      _ ≤ 1 + (A * lam * N + 2) * (6 / δ) := by
          have : 0 ≤ 6 / δ := by positivity
          nlinarith
  have hsimp : (A * lam * N + 2) * (6 / δ) = 6 * A * N * δ + 12 * δ⁻¹ := by
    have hsq : lam = δ * δ := (𝕗 hlam.le).symm
    rw [hsq]; field_simp [hδ_pos.ne']; ring
  have hRHS : 16 * A * N * (δ + N⁻¹ + N⁻¹ * δ⁻¹) =
      16 * A * N * δ + 16 * A + 16 * A * δ⁻¹ := by
    field_simp [hN_pos.ne', hδ_pos.ne']
  rw [hsimp] at htotal
  rw [hRHS]
  have h1 : 0 ≤ A * N * δ := by positivity
  have h2 : 0 ≤ δ⁻¹ := by positivity
  nlinarith

private lemma weyl_vdc_ineq {a b H : ℕ} {f : ℕ → ℝ} (hab : a < b) (hH1 : 1 ≤ H) (hHN : H ≤ b - a) :
    ‖∑ n ∈ 𝒠 a b, e (f n)‖ ^ 2 ≤
      (2 * ((b - a : ℕ) : ℝ) / H) *
        (((b - a : ℕ) : ℝ) +
          2 * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖) := by
  set N := b - a
  set S : ℂ := ∑ n ∈ 𝒠 a b, e (f n)
  let v : ℕ → ℂ := fun k => if H ≤ k ∧ k < N + H then e (f (a + k - H)) else 0
  have hshift : ∀ j ∈ 𝒡 H, ∑ m ∈ 𝒡 (N + H), v (m + j) = S := by
    intro j hj
    rw [𝒬] at hj
    have hfilt : ∑ m ∈ 𝒡 (N + H), v (m + j) =
        ∑ m ∈ (𝒡 (N + H)).filter (fun m => H ≤ m + j ∧ m + j < N + H),
          e (f (a + (m + j) - H)) := by
      rw [𝓑]
    rw [hfilt]
    refine 𝓗 (fun m => a + (m + j) - H) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [𝒜, 𝒬] at hm
      rw [𝒥]; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [𝒲, 𝒜, 𝒬] at hm1 hm2
      dsimp only at heq; omega
    · intro n hn
      simp only [𝒲, 𝒥] at hn
      refine ⟨n - a + H - j, ?_, by dsimp only; omega⟩
      simp only [𝒲, 𝒜, 𝒬]; omega
    · intro m _; rfl
  have hHS : (H : ℂ) * S = ∑ m ∈ 𝒡 (N + H), ∑ j ∈ 𝒡 H, v (m + j) := by
    rw [𝓁]
    calc (H : ℂ) * S = ∑ _j ∈ 𝒡 H, S := by simp
      _ = ∑ j ∈ 𝒡 H, ∑ m ∈ 𝒡 (N + H), v (m + j) :=
          (𝒢 rfl hshift).symm
  have hCS : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ m ∈ 𝒡 (N + H), ‖∑ j ∈ 𝒡 H, v (m + j)‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖S‖ ≤ ∑ m ∈ 𝒡 (N + H), ‖∑ j ∈ 𝒡 H, v (m + j)‖ := by
      have : ‖(H : ℂ) * S‖ = (H : ℝ) * ‖S‖ := by rw [norm_mul, 𝖄]
      rw [← this, hHS]
      exact norm_sum_le _ _
    have h2 : (∑ m ∈ 𝒡 (N + H), (1 : ℝ) * ‖∑ j ∈ 𝒡 H, v (m + j)‖) ^ 2 ≤
        (∑ _m ∈ 𝒡 (N + H), (1 : ℝ) ^ 2) *
        (∑ m ∈ 𝒡 (N + H), ‖∑ j ∈ 𝒡 H, v (m + j)‖ ^ 2) := 𝔰 _ _ _
    simp only [one_mul, one_pow, 𝓔, 𝔑, nsmul_eq_mul, mul_one] at h2
    have hnn : 0 ≤ (H : ℝ) * ‖S‖ := by positivity
    have hsq : ((H : ℝ) * ‖S‖) ^ 2 ≤ (∑ m ∈ 𝒡 (N + H), ‖∑ j ∈ 𝒡 H, v (m + j)‖) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    have hsq_eq : ((H : ℝ) * ‖S‖) ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by ring
    linarith
  have hexpand : ∑ m ∈ 𝒡 (N + H), ‖∑ j ∈ 𝒡 H, v (m + j)‖ ^ 2 =
      (∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H,
        ∑ m ∈ 𝒡 (N + H), v (m + j) * starRingEnd ℂ (v (m + k))).re := by
    have hre : ∀ m, ‖∑ j ∈ 𝒡 H, v (m + j)‖ ^ 2 =
        (∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H, v (m + j) * starRingEnd ℂ (v (m + k))).re := by
      intro m
      have hmul := 𝔨 (∑ j ∈ 𝒡 H, v (m + j))
      have hre_eq : (‖∑ j ∈ 𝒡 H, v (m + j)‖ ^ 2 : ℝ) =
          ((∑ j ∈ 𝒡 H, v (m + j)) * starRingEnd ℂ (∑ j ∈ 𝒡 H, v (m + j))).re := by
        have := congr_arg 𝕏 hmul
        simpa only [← 𝔡, 𝓐] using this.symm
      rw [hre_eq, map_sum, 𝓸]
      simp only [𝒸]
    calc ∑ m ∈ 𝒡 (N + H), ‖∑ j ∈ 𝒡 H, v (m + j)‖ ^ 2
        = ∑ m ∈ 𝒡 (N + H),
            (∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H, v (m + j) * starRingEnd ℂ (v (m + k))).re := 𝒢 rfl fun m _ => hre m
      _ = (∑ m ∈ 𝒡 (N + H),
            ∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H, v (m + j) * starRingEnd ℂ (v (m + k))).re := by
          rw [𝓯]
      _ = (∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H,
            ∑ m ∈ 𝒡 (N + H), v (m + j) * starRingEnd ℂ (v (m + k))).re := by
          congr 1
          rw [𝓁]
          refine 𝒢 rfl fun j _ => 𝓁
  have hpair_eq : ∀ j ∈ 𝒡 H, ∀ k ∈ 𝒡 H, k ≤ j →
      ∑ m ∈ 𝒡 (N + H), v (m + j) * starRingEnd ℂ (v (m + k)) =
        ∑ n ∈ 𝒠 a (b - (j - k)), e (f (n + (j - k)) - f n) := by
    intro j hj k hk hkj
    rw [𝒬] at hj hk
    have hfilt : ∑ m ∈ 𝒡 (N + H), v (m + j) * starRingEnd ℂ (v (m + k)) =
        ∑ m ∈ (𝒡 (N + H)).filter (fun m => H ≤ m + k ∧ m + j < N + H),
          e (f (a + (m + j) - H) - f (a + (m + k) - H)) := by
      rw [𝓑]
      refine 𝒢 rfl fun m _ => ?_
      dsimp [v]
      by_cases hcond : H ≤ m + k ∧ m + j < N + H
      · rw [if_pos (by omega : H ≤ m + j ∧ m + j < N + H),
          if_pos (by omega : H ≤ m + k ∧ m + k < N + H), if_pos hcond]
        exact (e_sub _ _).symm
      · rw [if_neg hcond]
        by_cases h1 : H ≤ m + j ∧ m + j < N + H
        · rw [if_pos h1, if_neg (by omega : ¬ (H ≤ m + k ∧ m + k < N + H))]; simp
        · rw [if_neg h1]; simp
    rw [hfilt]
    refine 𝓗 (fun m => a + (m + k) - H) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [𝒜, 𝒬] at hm
      rw [𝒥]; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [𝒲, 𝒜, 𝒬] at hm1 hm2
      dsimp only at heq; omega
    · intro n hn
      simp only [𝒲, 𝒥] at hn
      refine ⟨n - a + H - k, ?_, by dsimp only; omega⟩
      simp only [𝒲, 𝒜, 𝒬]; omega
    · intro m hm
      simp only [𝒜, 𝒬] at hm
      congr 1; congr 1; congr 1; omega
  have hinner_le : (∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H,
      ∑ m ∈ 𝒡 (N + H), v (m + j) * starRingEnd ℂ (v (m + k))).re ≤
      (H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
    let T : ℕ → ℕ → ℂ := fun j k => ∑ m ∈ 𝒡 (N + H), v (m + j) * starRingEnd ℂ (v (m + k))
    have hdiag : ∀ j ∈ 𝒡 H, (T j j).re = (N : ℝ) := by
      intro j hj
      dsimp [T]
      rw [hpair_eq j hj j hj (le_refl j)]
      simp only [𝕵, add_zero, sub_self]
      have he0 : e 0 = 1 := by unfold e; simp
      simp [he0, N]
    have hconj : ∀ j k, (T k j).re = (T j k).re := by
      intro j k
      have : T k j = starRingEnd ℂ (T j k) := by
        dsimp [T]; rw [map_sum]
        refine 𝒢 rfl fun m _ => by simp [mul_comm]
      rw [this, 𝖎]
    have hre_le : ∀ j ∈ 𝒡 H, ∀ k ∈ 𝒡 H,
        (T j k).re ≤ if j = k then (N : ℝ)
          else ‖∑ n ∈ 𝒠 a (b - (if k ≤ j then j - k else k - j)),
            e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖ := by
      intro j hj k hk
      split_ifs with heq hkj
      · subst heq; exact (hdiag j hj).le
      · dsimp [T]; rw [hpair_eq j hj k hk hkj]; exact 𝔀 _
      · rw [← hconj j k]; dsimp [T]; rw [hpair_eq k hk j hj (by omega)]; exact 𝔀 _
    calc (∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H, T j k).re
        = ∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H, (T j k).re := by
          simp only [𝓯]
      _ ≤ ∑ j ∈ 𝒡 H, ∑ k ∈ 𝒡 H,
            (if j = k then (N : ℝ)
             else ‖∑ n ∈ 𝒠 a (b - (if k ≤ j then j - k else k - j)),
               e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) := 𝒳 fun j hj => 𝒳 fun k hk => hre_le j hj k hk
      _ = (H : ℝ) * (N : ℝ) +
          ∑ j ∈ 𝒡 H, ∑ k ∈ (𝒡 H).filter (fun k => k < j),
            ‖∑ n ∈ 𝒠 a (b - (j - k)), e (f (n + (j - k)) - f n)‖ +
          ∑ j ∈ 𝒡 H, ∑ k ∈ (𝒡 H).filter (fun k => j < k),
            ‖∑ n ∈ 𝒠 a (b - (k - j)), e (f (n + (k - j)) - f n)‖ := by
          have hsplit_k : ∀ j ∈ 𝒡 H,
              ∑ k ∈ 𝒡 H,
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ 𝒠 a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) =
              (N : ℝ) +
              ∑ k ∈ (𝒡 H).filter (fun k => k < j),
                ‖∑ n ∈ 𝒠 a (b - (j - k)), e (f (n + (j - k)) - f n)‖ +
              ∑ k ∈ (𝒡 H).filter (fun k => j < k),
                ‖∑ n ∈ 𝒠 a (b - (k - j)), e (f (n + (k - j)) - f n)‖ := by
            intro j hj
            rw [← 𝒯 (𝒡 H) (fun k => k = j)]
            have h1 : ∑ k ∈ (𝒡 H).filter (fun k => k = j),
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ 𝒠 a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) = (N : ℝ) := by
              rw [show (𝒡 H).filter (fun k => k = j) = {j} by
                ext k; simp only [𝒜, 𝔌]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩]
              simp
            rw [h1]
            rw [← 𝒯 ((𝒡 H).filter (fun k => ¬ k = j))
              (fun k => k < j)]
            have ha1 : ((𝒡 H).filter (fun k => ¬ k = j)).filter (fun k => k < j) =
                (𝒡 H).filter (fun k => k < j) := by
              ext k; simp only [𝒜]
              exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
            have ha2 : ((𝒡 H).filter (fun k => ¬ k = j)).filter (fun k => ¬ k < j) =
                (𝒡 H).filter (fun k => j < k) := by
              ext k; simp only [𝒜]
              exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
            rw [ha1, ha2]
            have hs1 : ∑ k ∈ (𝒡 H).filter (fun k => k < j),
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ 𝒠 a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) =
                ∑ k ∈ (𝒡 H).filter (fun k => k < j),
                  ‖∑ n ∈ 𝒠 a (b - (j - k)), e (f (n + (j - k)) - f n)‖ := 𝒢 rfl fun k hk => by
                have := (𝒜.mp hk).2
                rw [if_neg (by omega), if_pos (by omega)]
            have hs2 : ∑ k ∈ (𝒡 H).filter (fun k => j < k),
                (if j = k then (N : ℝ)
                 else ‖∑ n ∈ 𝒠 a (b - (if k ≤ j then j - k else k - j)),
                   e (f (n + (if k ≤ j then j - k else k - j)) - f n)‖) =
                ∑ k ∈ (𝒡 H).filter (fun k => j < k),
                  ‖∑ n ∈ 𝒠 a (b - (k - j)), e (f (n + (k - j)) - f n)‖ := 𝒢 rfl fun k hk => by
                have := (𝒜.mp hk).2
                rw [if_neg (by omega), if_neg (by omega)]
            rw [hs1, hs2]; ring
          rw [𝒢 rfl hsplit_k, 𝓌, 𝓌]
          simp
      _ ≤ (H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
          have htri1 : ∑ j ∈ 𝒡 H, ∑ k ∈ (𝒡 H).filter (fun k => k < j),
              ‖∑ n ∈ 𝒠 a (b - (j - k)), e (f (n + (j - k)) - f n)‖ ≤
              (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
            calc ∑ j ∈ 𝒡 H, ∑ k ∈ (𝒡 H).filter (fun k => k < j),
                  ‖∑ n ∈ 𝒠 a (b - (j - k)), e (f (n + (j - k)) - f n)‖
                ≤ ∑ _j ∈ 𝒡 H,
                    ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
                  refine 𝒳 fun j hj => ?_
                  rw [𝒬] at hj
                  have hinj : 𝕽 (fun k => j - k) ((𝒡 H).filter (fun k => k < j) : Set ℕ) := by
                    intro k1 hk1 k2 hk2 heq
                    simp only [𝒲, 𝒜, 𝒬] at hk1 hk2
                    dsimp only at heq; omega
                  have himg : ((𝒡 H).filter (fun k => k < j)).image (fun k => j - k) ⊆ 𝒠 1 H := by
                    intro h hh
                    rcases 𝓰.mp hh with ⟨k, hk, rfl⟩
                    simp only [𝒜, 𝒬] at hk
                    rw [𝒥]; omega
                  rw [← 𝔮 (f := fun h => ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖)
                    (fun k1 hk1 k2 hk2 heq => hinj hk1 hk2 heq)]
                  exact 𝓈 himg (fun _ _ _ => norm_nonneg _)
              _ = (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by simp
          have htri2 : ∑ j ∈ 𝒡 H, ∑ k ∈ (𝒡 H).filter (fun k => j < k),
              ‖∑ n ∈ 𝒠 a (b - (k - j)), e (f (n + (k - j)) - f n)‖ ≤
              (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
            calc ∑ j ∈ 𝒡 H, ∑ k ∈ (𝒡 H).filter (fun k => j < k),
                  ‖∑ n ∈ 𝒠 a (b - (k - j)), e (f (n + (k - j)) - f n)‖
                ≤ ∑ _j ∈ 𝒡 H,
                    ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
                  refine 𝒳 fun j hj => ?_
                  rw [𝒬] at hj
                  have hinj : 𝕽 (fun k => k - j) ((𝒡 H).filter (fun k => j < k) : Set ℕ) := by
                    intro k1 hk1 k2 hk2 heq
                    simp only [𝒲, 𝒜, 𝒬] at hk1 hk2
                    dsimp only at heq; omega
                  have himg : ((𝒡 H).filter (fun k => j < k)).image (fun k => k - j) ⊆ 𝒠 1 H := by
                    intro h hh
                    rcases 𝓰.mp hh with ⟨k, hk, rfl⟩
                    simp only [𝒜, 𝒬] at hk
                    rw [𝒥]; omega
                  rw [← 𝔮 (f := fun h => ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖)
                    (fun k1 hk1 k2 hk2 heq => hinj hk1 hk2 heq)]
                  exact 𝓈 himg (fun _ _ _ => norm_nonneg _)
              _ = (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by simp
          linarith
  have hNH_le : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show N + H ≤ 2 * N by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hsum_nn : 0 ≤ (H : ℝ) * (N : ℝ) +
      2 * (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := by
    have : 0 ≤ ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖ := 𝓷 fun _ _ => norm_nonneg _
    positivity
  have hmain : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) +
        2 * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖)) := by
    have h1 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N + H : ℕ) : ℝ) *
        ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖) := by
      rw [hexpand] at hCS
      exact le_trans hCS (mul_le_mul_of_nonneg_left hinner_le (𝒾 _))
    have h2 : ((N + H : ℕ) : ℝ) * ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖) ≤
        (2 * (N : ℝ)) * ((H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖) :=
      mul_le_mul_of_nonneg_right hNH_le hsum_nn
    linarith
  have hdiv := div_le_div_of_nonneg_right hmain (sq_nonneg (H : ℝ))
  have hlhs : (H : ℝ) ^ 2 * ‖S‖ ^ 2 / (H : ℝ) ^ 2 = ‖S‖ ^ 2 := by field_simp [hH_pos.ne']
  have hrhs : (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) +
      2 * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖)) / (H : ℝ) ^ 2 =
      (2 * (N : ℝ) / H) * ((N : ℝ) +
        2 * ∑ h ∈ 𝒠 1 H, ‖∑ n ∈ 𝒠 a (b - h), e (f (n + h) - f n)‖) := by
    field_simp [hH_pos.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

private lemma sum_rpow_neg_le (H : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∑ h ∈ 𝒠 1 H, (h : ℝ) ^ (-α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
  have hstep : ∀ h : ℕ, 1 ≤ h →
      (1 / 2 : ℝ) * (h : ℝ) ^ (-α) ≤ (h : ℝ) ^ (1 - α) - ((h - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro h hh
    by_cases hh1 : h = 1
    · subst hh1; rw [𝕵, 𝕴, 𝔾 (by linarith : (1 - α) ≠ 0)]; norm_num
    have hgt : ((h - 1 : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast (show h - 1 < h by omega)
    have hpos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < h - 1 by omega)
    let g : ℝ → ℝ := fun x => x ^ (1 - α)
    have hcont : ContinuousOn g (Set.Icc ((h - 1 : ℕ) : ℝ) h) := fun x hx =>
      (ģ x (1 - α) (Or.inl (lt_of_lt_of_le hpos hx.1).ne')).continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo ((h - 1 : ℕ) : ℝ) h) := fun x hx =>
      (𝔿 (Or.inl (lt_trans hpos hx.1).ne')).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hgt hcont hdiff
    have hξ_pos : 0 < ξ := lt_trans hpos hξ.1
    have hdg : deriv g ξ = (1 - α) * ξ ^ (-α) := by
      have hd := 𝔿 (p := 1 - α) (Or.inl hξ_pos.ne')
      rw [hd.deriv]; congr 1; ring
    have hsub1 : (h : ℝ) - ((h - 1 : ℕ) : ℝ) = 1 := by
      have : h - 1 + 1 = h := by omega
      have : (((h - 1) + 1 : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have heq : (h : ℝ) ^ (1 - α) - ((h - 1 : ℕ) : ℝ) ^ (1 - α) = (1 - α) * ξ ^ (-α) := by
      dsimp [g] at hslope; rw [hsub1, div_one, hdg] at hslope; exact hslope.symm
    rw [heq]
    have hpow_le : (h : ℝ) ^ (-α) ≤ ξ ^ (-α) := 𝓓 hξ_pos hξ.2.le (by linarith)
    have hpow_nn : 0 ≤ (h : ℝ) ^ (-α) := 𝒨 (𝒾 h) _
    nlinarith
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ h ∈ 𝒠 1 m, (1 / 2 : ℝ) * (h : ℝ) ^ (-α) ≤ ((m - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro m hm
    induction m, hm using 𝓊 with
    | base => simp [𝔾 (by linarith : (1 - α) ≠ 0)]
    | succ k hk ih =>
      have hIco : 𝒠 1 (k + 1) = insert k (𝒠 1 k) := by
        ext x; simp only [𝒥, 𝒻]; omega
      rw [hIco, 𝒷 (by simp), 𝓨]
      linarith [hstep k hk]
  by_cases hH0 : H = 0
  · subst hH0; simp [𝔾 (by linarith : (1 - α) ≠ 0)]
  have h1 := htel H (by omega)
  rw [← 𝒸] at h1
  have hle : ((H - 1 : ℕ) : ℝ) ^ (1 - α) ≤ (H : ℝ) ^ (1 - α) := 𝒵 (𝒾 _) (by exact_mod_cast (show H - 1 ≤ H by omega)) (by linarith)
  linarith

private lemma iteratedDeriv_shift_sub {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hdiff : ∀ m < k, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x) :
    ∀ x : ℝ, 0 < x →
      iteratedDeriv k (fun t => f (t + h) - f t) x =
        iteratedDeriv k f (x + h) - iteratedDeriv k f x := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    have hfeq : iteratedDeriv k (fun t => f (t + h) - f t) =ᶠ[nhds x]
        fun t => iteratedDeriv k f (t + h) - iteratedDeriv k f t :=
      𝓦.mpr ⟨Set.Ioi 0, hnhds,
        fun t ht => ih (fun m hm => hdiff m (by omega)) t ht⟩
    rw [hfeq.deriv_eq]
    have hd1 : HasDerivAt (fun t => iteratedDeriv k f (t + h)) (deriv (iteratedDeriv k f) (x + h)) x := by
      have h1 := (hdiff k (𝔶 k) (x + h) (by linarith)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t + h) 1 x := (hasDerivAt_id x).add_const h
      have hcomp := h1.comp x h2
      simpa only [𝕾, mul_one] using hcomp
    have hd2 : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) x) x :=
      (hdiff k (𝔶 k) x hx).hasDerivAt
    exact (hd1.sub hd2).deriv

private lemma differentiableAt_iteratedDeriv_shift_sub {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hdiff : ∀ m ≤ k, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x) :
    ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv k (fun t => f (t + h) - f t)) x := by
  intro x hx
  have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
  have hfeq : iteratedDeriv k (fun t => f (t + h) - f t) =ᶠ[nhds x]
      fun t => iteratedDeriv k f (t + h) - iteratedDeriv k f t :=
    𝓦.mpr ⟨Set.Ioi 0, hnhds,
      fun t ht => iteratedDeriv_shift_sub hh k (fun m hm => hdiff m (by omega)) t ht⟩
  refine hfeq.differentiableAt_iff.mpr ?_
  have hd1 : DifferentiableAt ℝ (fun t => iteratedDeriv k f (t + h)) x :=
    (hdiff k (le_refl k) (x + h) (by linarith)).comp x ((differentiableAt_id).add_const h)
  exact hd1.sub (hdiff k (le_refl k) x hx)

private noncomputable def vdcD (j : ℕ) : ℝ := (2 : ℝ) ^ j - 2
private noncomputable def vdcK (j : ℕ) : ℝ := (2 : ℝ) ^ (j - 2)

private lemma vdc_kth_deriv : ∀ j : ℕ, 2 ≤ j →
    ∀ {a b : ℕ} {f : ℝ → ℝ} {lam A : ℝ},
      1 ≤ a → a < b → 0 < lam → 1 ≤ A →
      (∀ m < j, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x) →
      (∀ x ∈ Set.Icc (a : ℝ) b, lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ A * lam) →
      ‖∑ n ∈ 𝒠 a b, e (f n)‖ ≤
        16 * A * ((b - a : ℕ) : ℝ) *
          (lam ^ (1 / vdcD j) + ((b - a : ℕ) : ℝ) ^ (-(1 / vdcK j)) +
            ((b - a : ℕ) : ℝ) ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
  intro j hj
  induction j, hj using 𝓊 with
  | base =>
    intro a b f lam A ha1 hab hlam hA hdiff hbd
    have hD2 : vdcD 2 = 2 := by unfold vdcD; norm_num
    have hK2 : vdcK 2 = 1 := by unfold vdcK; norm_num
    rw [hD2, hK2]
    set N : ℝ := ((b - a : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
    have hsq1 : lam ^ (1 / 2 : ℝ) = 𝒰 lam := (𝔒 lam).symm
    have hsq2 : lam ^ (-(1 / 2 : ℝ)) = (𝒰 lam)⁻¹ := by
      rw [𝔕 hlam.le, 𝔒]
    have hNinv : N ^ (-(1 / 1 : ℝ)) = N⁻¹ := by
      rw [show -(1 / 1 : ℝ) = -1 by norm_num, 𝔬]
    rw [hsq1, hsq2, hNinv]
    have h2eq : ∀ x, iteratedDeriv 2 f x = deriv (deriv f) x := fun x => by
      simp [iteratedDeriv_succ]
    apply vdc_second_deriv hab hlam hA
    · intro x hx; exact hdiff 0 (by norm_num) x (lt_of_lt_of_le (by exact_mod_cast ha1) hx.1)
    · intro x hx
      have h1 := hdiff 1 (by norm_num) x (lt_of_lt_of_le (by exact_mod_cast ha1) hx.1)
      simpa [iteratedDeriv_one] using h1
    · intro x hx; rw [← h2eq]; exact (hbd x hx).1
    · intro x hx; rw [← h2eq]; exact (hbd x hx).2
  | succ j hj ih =>
    intro a b f lam A ha1 hab hlam hA hdiff hbd
    set N : ℝ := ((b - a : ℕ) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
    have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ b - a by omega)
    have hD_ge2 : 2 ≤ vdcD j := by
      unfold vdcD
      have h2j : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
        have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
        linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      linarith
    have hK_ge1 : 1 ≤ vdcK j := by
      unfold vdcK
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hD_succ : vdcD (j + 1) = 2 * (vdcD j + 1) := by unfold vdcD; rw [pow_succ]; ring
    have hK_succ : vdcK (j + 1) = 2 * vdcK j := by
      unfold vdcK
      rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]; ring
    have hD_pos : 0 < vdcD j := by linarith
    have hD1_pos : 0 < vdcD (j + 1) := by linarith
    have hK_pos : 0 < vdcK j := by linarith
    have hK1_pos : 0 < vdcK (j + 1) := by linarith
    have htriv : ‖∑ n ∈ 𝒠 a b, e (f n)‖ ≤ N := by
      calc ‖∑ n ∈ 𝒠 a b, e (f n)‖
          ≤ ∑ n ∈ 𝒠 a b, ‖e (f n)‖ := norm_sum_le _ _
        _ = N := by simp [norm_e, N]
    have ht1_nn : 0 ≤ lam ^ (1 / vdcD (j + 1)) := 𝒨 hlam.le _
    have ht2_nn : 0 ≤ N ^ (-(1 / vdcK (j + 1))) := 𝒨 hN_pos.le _
    have ht3_nn : 0 ≤ N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) :=
      mul_nonneg ht2_nn (𝒨 hlam.le _)
    -- Case 1: 1 <= lam
    by_cases hlam1 : 1 ≤ lam
    · have hge1 : 1 ≤ lam ^ (1 / vdcD (j + 1)) := 𝓙 hlam1 (by positivity)
      have hAN : N ≤ 16 * A * N := by nlinarith only [hA, hN_pos]
      have hsum_ge : 1 ≤ lam ^ (1 / vdcD (j + 1)) + N ^ (-(1 / vdcK (j + 1))) +
          N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
        linarith only [hge1, ht2_nn, ht3_nn]
      nlinarith only [htriv, hAN, hsum_ge, hN_pos]
    have hlam_lt1 : lam < 1 := lt_of_not_ge hlam1
    set X : ℝ := lam ^ (-(1 / (vdcD j + 1)))
    have hX_gt1 : 1 < X := by
      dsimp [X]
      rw [𝔕 hlam.le, one_lt_inv_iff₀]
      exact ⟨𝒭 hlam _, ĕ hlam.le hlam_lt1 (by positivity)⟩
    -- Case 2: N / 2 < X
    by_cases hsmall : N / 2 < X
    · have hN_lt : N < 2 * X := by linarith
      have hNpow_ge : (2 * X) ^ (-(1 / vdcK (j + 1))) ≤ N ^ (-(1 / vdcK (j + 1))) := 𝓓 hN_pos hN_lt.le (neg_nonpos.mpr (by positivity))
      have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / vdcK (j + 1))) := by
        have h1 : -(1 : ℝ) ≤ -(1 / vdcK (j + 1)) := by
          have : 1 / vdcK (j + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hK1_pos.le
          linarith
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by rw [𝔬]; norm_num
          _ ≤ (2 : ℝ) ^ (-(1 / vdcK (j + 1))) := 𝒤 (by norm_num) h1
      have hXpow : X ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) ≥ 1 := by
        have heq1 : X ^ (-(1 / vdcK (j + 1))) = lam ^ (1 / (vdcK (j + 1) * (vdcD j + 1))) := by
          dsimp [X]
          rw [← 𝒹 hlam.le]
          congr 1; field_simp [hK1_pos.ne', (show vdcD j + 1 ≠ 0 by linarith)]
        rw [heq1, ← 𝒪 hlam]
        have hexp_le : 1 / (vdcK (j + 1) * (vdcD j + 1)) + -(1 / vdcD (j + 1)) ≤ 0 := by
          rw [hD_succ]
          have hK2 : 2 ≤ vdcK (j + 1) := by linarith
          have hle : 2 * (vdcD j + 1) ≤ vdcK (j + 1) * (vdcD j + 1) := by nlinarith
          have hdiv := one_div_le_one_div_of_le (show 0 < 2 * (vdcD j + 1) by linarith) hle
          linarith
        calc (1 : ℝ) = lam ^ (0 : ℝ) := (Ĕ lam).symm
          _ ≤ lam ^ (1 / (vdcK (j + 1) * (vdcD j + 1)) + -(1 / vdcD (j + 1))) := Ė hlam hlam_lt1.le hexp_le
      have hprod_ge : 1 / 2 ≤ N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
        have hmul : (2 * X) ^ (-(1 / vdcK (j + 1))) =
            (2 : ℝ) ^ (-(1 / vdcK (j + 1))) * X ^ (-(1 / vdcK (j + 1))) := 𝓋 (by norm_num) (by linarith)
        have h1 : (2 : ℝ) ^ (-(1 / vdcK (j + 1))) *
            (X ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1)))) ≤
            N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
          rw [← mul_assoc, ← hmul]
          exact mul_le_mul_of_nonneg_right hNpow_ge (𝒨 hlam.le _)
        have h2 : (1 / 2 : ℝ) * 1 ≤ (2 : ℝ) ^ (-(1 / vdcK (j + 1))) *
            (X ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1)))) :=
          mul_le_mul h2pow hXpow (by norm_num) (𝒨 (by norm_num) _)
        linarith
      have hAN : 2 * N ≤ 16 * A * N := by nlinarith only [hA, hN_pos]
      have hsum_ge : 1 / 2 ≤ lam ^ (1 / vdcD (j + 1)) + N ^ (-(1 / vdcK (j + 1))) +
          N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1))) := by
        linarith only [ht1_nn, ht2_nn, hprod_ge]
      nlinarith only [htriv, hAN, hsum_ge, hN_pos]
    -- Case 3: X <= N / 2
    have hX_le : X ≤ N / 2 := le_of_not_gt hsmall
    have hN_ge3 : 3 ≤ b - a := by
      have : (2 : ℝ) < ((b - a : ℕ) : ℝ) := by dsimp [N] at hX_le; linarith
      have : 2 < b - a := by exact_mod_cast this
      omega
    set H : ℕ := Nat.ceil X
    have hH_ge2 : 2 ≤ H := by
      have : 1 < (H : ℝ) := lt_of_lt_of_le hX_gt1 (𝕺 X)
      have : 1 < H := by exact_mod_cast this
      omega
    have hH_geX : X ≤ (H : ℝ) := 𝕺 X
    have hH_le2X : (H : ℝ) ≤ 2 * X := by
      have h1 : (H : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hH_leN : H ≤ b - a := by
      have : (H : ℝ) ≤ ((b - a : ℕ) : ℝ) := by dsimp [N] at hX_le; linarith
      exact_mod_cast this
    have hweyl := weyl_vdc_ineq (f := fun n => f (n : ℝ)) hab (by omega) hH_leN
    -- Bound each inner sum S_h using IH
    have hSh_bound : ∀ h ∈ 𝒠 1 H,
        ‖∑ n ∈ 𝒠 a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖ ≤
          16 * A * N *
            (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by
      intro h hh
      rw [𝒥] at hh
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
      have habh : a < b - h := by omega
      let g : ℝ → ℝ := fun t => f (t + (h : ℝ)) - f t
      have hgeq : ∀ n : ℕ, f ((n + h : ℕ) : ℝ) - f (n : ℝ) = g (n : ℝ) := fun n => by
        dsimp [g]; push_cast; rfl
      rw [𝒢 rfl fun n _ => by rw [hgeq n]]
      have hg_diff : ∀ m < j, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m g) x := by
        intro m hm x hx
        exact differentiableAt_iteratedDeriv_shift_sub hh_pos.le m
          (fun r hr => hdiff r (by omega)) x hx
      have hg_bd : ∀ x ∈ Set.Icc (a : ℝ) ((b - h : ℕ) : ℝ),
          (h : ℝ) * lam ≤ iteratedDeriv j g x ∧ iteratedDeriv j g x ≤ A * ((h : ℝ) * lam) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast ha1) hx.1
        rw [iteratedDeriv_shift_sub hh_pos.le j (fun r hr => hdiff r (by omega)) x hx_pos]
        have hsub : Set.Icc x (x + (h : ℝ)) ⊆ Set.Icc (a : ℝ) b := by
          intro t ht
          refine ⟨le_trans hx.1 ht.1, le_trans ht.2 ?_⟩
          have hbh : ((b - h : ℕ) : ℝ) + (h : ℝ) = (b : ℝ) := by
            exact_mod_cast (show b - h + h = b by omega)
          linarith [hx.2]
        have hmvt := deriv_bounds_of_second_deriv (f := iteratedDeriv j f)
          (u := x) (v := x + (h : ℝ)) (lo := lam) (hi := A * lam) (by linarith)
          (fun t ht => hdiff j (𝔶 j) t (lt_of_lt_of_le (by exact_mod_cast ha1) (hsub ht).1))
          (fun t ht => by rw [← iteratedDeriv_succ]; exact (hbd t (hsub ht)).1)
          (fun t ht => by rw [← iteratedDeriv_succ]; exact (hbd t (hsub ht)).2)
        have hdiff_eq : x + (h : ℝ) - x = (h : ℝ) := by ring
        rw [hdiff_eq] at hmvt
        exact ⟨by linarith [hmvt.1], by linarith [hmvt.2]⟩
      have hih := ih ha1 habh (mul_pos hh_pos hlam) hA hg_diff hg_bd
      set Nh : ℝ := ((b - h - a : ℕ) : ℝ)
      have hNh_pos : 0 < Nh := by dsimp [Nh]; exact_mod_cast (show 0 < b - h - a by omega)
      have hNh_le : Nh ≤ N := by dsimp [Nh, N]; exact_mod_cast (show b - h - a ≤ b - a by omega)
      have hNh_pow : Nh * Nh ^ (-(1 / vdcK j)) ≤ N * N ^ (-(1 / vdcK j)) := by
        have h1 : ∀ y : ℝ, 0 < y → y * y ^ (-(1 / vdcK j)) = y ^ (1 - 1 / vdcK j) := fun y hy => by
          calc y * y ^ (-(1 / vdcK j)) = y ^ (1 : ℝ) * y ^ (-(1 / vdcK j)) := by rw [𝒿]
            _ = y ^ (1 + -(1 / vdcK j)) := (𝒪 hy _ _).symm
            _ = y ^ (1 - 1 / vdcK j) := by ring_nf
        rw [h1 Nh hNh_pos, h1 N hN_pos]
        have hexp_nn : 0 ≤ 1 - 1 / vdcK j := by
          have : 1 / vdcK j ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
          linarith
        exact 𝒵 hNh_pos.le hNh_le hexp_nn
      have hhl_nn1 : 0 ≤ ((h : ℝ) * lam) ^ (1 / vdcD j) := 𝒨 (by positivity) _
      have hhl_nn2 : 0 ≤ ((h : ℝ) * lam) ^ (-(1 / vdcD j)) := 𝒨 (by positivity) _
      have hstep1 : Nh * (((h : ℝ) * lam) ^ (1 / vdcD j) + Nh ^ (-(1 / vdcK j)) +
          Nh ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) ≤
          N * (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
          N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by
        have ha' : Nh * ((h : ℝ) * lam) ^ (1 / vdcD j) ≤ N * ((h : ℝ) * lam) ^ (1 / vdcD j) :=
          mul_le_mul_of_nonneg_right hNh_le hhl_nn1
        have hc' : (Nh * Nh ^ (-(1 / vdcK j))) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) ≤
            (N * N ^ (-(1 / vdcK j))) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) :=
          mul_le_mul_of_nonneg_right hNh_pow hhl_nn2
        linarith
      have h16A_nn : 0 ≤ 16 * A := by positivity
      calc ‖∑ n ∈ 𝒠 a (b - h), e (g (n : ℝ))‖
          ≤ 16 * A * Nh * (((h : ℝ) * lam) ^ (1 / vdcD j) + Nh ^ (-(1 / vdcK j)) +
              Nh ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := hih
        _ = (16 * A) * (Nh * (((h : ℝ) * lam) ^ (1 / vdcD j) + Nh ^ (-(1 / vdcK j)) +
              Nh ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)))) := by ring
        _ ≤ (16 * A) * (N * (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)))) :=
            mul_le_mul_of_nonneg_left hstep1 h16A_nn
        _ = 16 * A * N * (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by ring
    -- Sum hSh_bound over h in Ico 1 H
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hsum_h : ∑ h ∈ 𝒠 1 H,
        ‖∑ n ∈ 𝒠 a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖ ≤
        16 * A * N *
          ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
           (H : ℝ) * N ^ (-(1 / vdcK j)) +
           2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
      have hcard_Ico : ((𝒠 1 H).card : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (show (𝒠 1 H).card ≤ H by simp)
      have hs1 : ∑ h ∈ 𝒠 1 H, ((h : ℝ) * lam) ^ (1 / vdcD j) ≤
          (H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) := by
        calc ∑ h ∈ 𝒠 1 H, ((h : ℝ) * lam) ^ (1 / vdcD j)
            ≤ ∑ _h ∈ 𝒠 1 H, ((H : ℝ) * lam) ^ (1 / vdcD j) := by
              refine 𝒳 fun h hh => ?_
              have hle : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (𝒥.mp hh).2.le
              exact 𝒵 (by positivity) (by nlinarith) (by positivity)
          _ = ((𝒠 1 H).card : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) := by simp
          _ ≤ (H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) :=
              mul_le_mul_of_nonneg_right hcard_Ico (𝒨 (by positivity) _)
      have hs2 : ∑ _h ∈ 𝒠 1 H, N ^ (-(1 / vdcK j)) ≤ (H : ℝ) * N ^ (-(1 / vdcK j)) := by
        rw [𝓔, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_Ico (𝒨 hN_pos.le _)
      have hs3 : ∑ h ∈ 𝒠 1 H, N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) ≤
          2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) := by
        have hfac : ∀ h ∈ 𝒠 1 H,
            N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j)) =
              (N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) * (h : ℝ) ^ (-(1 / vdcD j)) := fun h _ => by
          rw [𝓋 (𝒾 h) hlam.le]; ring
        rw [𝒢 rfl hfac, ← 𝒸]
        have hsr := sum_rpow_neg_le H (show 0 < 1 / vdcD j by positivity)
          (show 1 / vdcD j ≤ 1 / 2 by exact one_div_le_one_div_of_le (by norm_num) hD_ge2)
        have hnn : 0 ≤ N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) :=
          mul_nonneg (𝒨 hN_pos.le _) (𝒨 hlam.le _)
        have hmul := mul_le_mul_of_nonneg_left hsr hnn
        linarith
      calc ∑ h ∈ 𝒠 1 H,
              ‖∑ n ∈ 𝒠 a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖
          ≤ ∑ h ∈ 𝒠 1 H, 16 * A * N *
              (((h : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
                N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := 𝒳 hSh_bound
        _ = 16 * A * N *
              (∑ h ∈ 𝒠 1 H, ((h : ℝ) * lam) ^ (1 / vdcD j) +
               ∑ _h ∈ 𝒠 1 H, N ^ (-(1 / vdcK j)) +
               ∑ h ∈ 𝒠 1 H, N ^ (-(1 / vdcK j)) * ((h : ℝ) * lam) ^ (-(1 / vdcD j))) := by
            rw [← 𝒸, 𝓌, 𝓌]
        _ ≤ 16 * A * N *
              ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
               (H : ℝ) * N ^ (-(1 / vdcK j)) +
               2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    -- Relate the H-terms to the squares of the (j+1)-terms
    set t1 := lam ^ (1 / vdcD (j + 1))
    set t2 := N ^ (-(1 / vdcK (j + 1)))
    set t3 := N ^ (-(1 / vdcK (j + 1))) * lam ^ (-(1 / vdcD (j + 1)))
    have ht1_sq : t1 ^ 2 = lam ^ (1 / (vdcD j + 1)) := by
      dsimp [t1]
      rw [← 𝒶 _ 2, ← 𝒹 hlam.le, hD_succ]
      congr 1; push_cast; field_simp [(show vdcD j + 1 ≠ 0 by linarith)]
    have ht2_sq : t2 ^ 2 = N ^ (-(1 / vdcK j)) := by
      dsimp [t2]
      rw [← 𝒶 _ 2, ← 𝒹 hN_pos.le, hK_succ]
      congr 1; push_cast; field_simp [hK_pos.ne']
    have ht3_sq : t3 ^ 2 = N ^ (-(1 / vdcK j)) * lam ^ (-(1 / (vdcD j + 1))) := by
      dsimp [t3]
      rw [mul_pow, ← 𝒶 _ 2, ← 𝒹 hN_pos.le,
        ← 𝒶 _ 2, ← 𝒹 hlam.le, hK_succ, hD_succ]
      congr 1
      · congr 1; push_cast; field_simp [hK_pos.ne']
      · congr 1; push_cast; field_simp [(show vdcD j + 1 ≠ 0 by linarith)]
    have hHinv_le : (H : ℝ)⁻¹ ≤ t1 ^ 2 := by
      rw [ht1_sq]
      calc (H : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ (by linarith) hH_geX
        _ = lam ^ (1 / (vdcD j + 1)) := by
            dsimp [X]; rw [← 𝔕 hlam.le, neg_neg]
    have hHlam_le : ((H : ℝ) * lam) ^ (1 / vdcD j) ≤ 2 * t1 ^ 2 := by
      rw [ht1_sq]
      have h1 : (H : ℝ) * lam ≤ 2 * (X * lam) := by
        have := mul_le_mul_of_nonneg_right hH_le2X hlam.le
        linarith only [this]
      have hXlam : X * lam = lam ^ (vdcD j / (vdcD j + 1)) := by
        dsimp [X]
        calc lam ^ (-(1 / (vdcD j + 1))) * lam
            = lam ^ (-(1 / (vdcD j + 1))) * lam ^ (1 : ℝ) := by rw [𝒿]
          _ = lam ^ (-(1 / (vdcD j + 1)) + 1) := (𝒪 hlam _ _).symm
          _ = lam ^ (vdcD j / (vdcD j + 1)) := by
              congr 1; field_simp [(show vdcD j + 1 ≠ 0 by linarith)]; ring
      have h2pow : (2 : ℝ) ^ (1 / vdcD j) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / vdcD j) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒤 (by norm_num) (div_le_one_of_le₀ (by linarith) hD_pos.le)
          _ = 2 := 𝒿 2
      calc ((H : ℝ) * lam) ^ (1 / vdcD j)
          ≤ (2 * (X * lam)) ^ (1 / vdcD j) := 𝒵 (by positivity) h1 (by positivity)
        _ = (2 : ℝ) ^ (1 / vdcD j) * (X * lam) ^ (1 / vdcD j) := 𝓋 (by norm_num) (by positivity)
        _ ≤ 2 * (X * lam) ^ (1 / vdcD j) :=
            mul_le_mul_of_nonneg_right h2pow (𝒨 (by positivity) _)
        _ = 2 * lam ^ (1 / (vdcD j + 1)) := by
            rw [hXlam, ← 𝒹 hlam.le]
            congr 2; field_simp [hD_pos.ne', (show vdcD j + 1 ≠ 0 by linarith)]
    have hHlam_neg_le : (H : ℝ) ^ (-(1 / vdcD j)) * lam ^ (-(1 / vdcD j)) ≤
        lam ^ (-(1 / (vdcD j + 1))) := by
      have h1 : (H : ℝ) ^ (-(1 / vdcD j)) ≤ X ^ (-(1 / vdcD j)) := 𝓓 (by linarith) hH_geX (neg_nonpos.mpr (by positivity))
      have h2 : X ^ (-(1 / vdcD j)) * lam ^ (-(1 / vdcD j)) = lam ^ (-(1 / (vdcD j + 1))) := by
        dsimp [X]
        rw [← 𝒹 hlam.le, ← 𝒪 hlam]
        congr 1; field_simp [hD_pos.ne', (show vdcD j + 1 ≠ 0 by linarith)]; ring
      exact le_trans (mul_le_mul_of_nonneg_right h1 (𝒨 hlam.le _)) h2.le
    have hHdiv : (H : ℝ) ^ (1 - 1 / vdcD j) / (H : ℝ) = (H : ℝ) ^ (-(1 / vdcD j)) := by
      calc (H : ℝ) ^ (1 - 1 / vdcD j) / (H : ℝ)
          = (H : ℝ) ^ (1 - 1 / vdcD j) * (H : ℝ) ^ (-(1 : ℝ)) := by rw [div_eq_mul_inv, 𝔬]
        _ = (H : ℝ) ^ ((1 - 1 / vdcD j) + -(1 : ℝ)) := (𝒪 hH_pos _ _).symm
        _ = (H : ℝ) ^ (-(1 / vdcD j)) := by congr 1; ring
    have hsq_bound : ‖∑ n ∈ 𝒠 a b, e (f (n : ℝ))‖ ^ 2 ≤
        (16 * A * N * (t1 + t2 + t3)) ^ 2 := by
      have hstepA : ‖∑ n ∈ 𝒠 a b, e (f (n : ℝ))‖ ^ 2 ≤
          2 * N ^ 2 * (H : ℝ)⁻¹ +
          64 * A * N ^ 2 *
            (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
             2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
        have h1 : (2 * N / (H : ℝ)) * (N + 2 * ∑ h ∈ 𝒠 1 H,
            ‖∑ n ∈ 𝒠 a (b - h), e (f ((n + h : ℕ) : ℝ) - f (n : ℝ))‖) ≤
            (2 * N / (H : ℝ)) * (N + 2 * (16 * A * N *
              ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
               (H : ℝ) * N ^ (-(1 / vdcK j)) +
               2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hsum_h]
        have h2 : (2 * N / (H : ℝ)) * (N + 2 * (16 * A * N *
              ((H : ℝ) * ((H : ℝ) * lam) ^ (1 / vdcD j) +
               (H : ℝ) * N ^ (-(1 / vdcK j)) +
               2 * (H : ℝ) ^ (1 - 1 / vdcD j) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))))) =
            2 * N ^ 2 * (H : ℝ)⁻¹ +
            64 * A * N ^ 2 *
              (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
               2 * ((H : ℝ) ^ (1 - 1 / vdcD j) / (H : ℝ)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := by
          field_simp [hH_pos.ne']; ring
        rw [h2, hHdiv] at h1
        exact le_trans hweyl h1
      have hstepB : 2 * N ^ 2 * (H : ℝ)⁻¹ +
          64 * A * N ^ 2 *
            (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
             2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
          130 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
        have hA2 : A ≤ A ^ 2 := by nlinarith only [hA]
        have h1leA2 : 1 ≤ A ^ 2 := by nlinarith only [hA]
        have h3term : (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) ≤ t3 ^ 2 := by
          rw [ht3_sq]
          have : (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) =
              N ^ (-(1 / vdcK j)) * ((H : ℝ) ^ (-(1 / vdcD j)) * lam ^ (-(1 / vdcD j))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hHlam_neg_le (𝒨 hN_pos.le _)
        have hpart1 : 2 * N ^ 2 * (H : ℝ)⁻¹ ≤ 2 * A ^ 2 * N ^ 2 * t1 ^ 2 := by
          have h1 : 2 * N ^ 2 * (H : ℝ)⁻¹ ≤ 2 * N ^ 2 * t1 ^ 2 :=
            mul_le_mul_of_nonneg_left hHinv_le (by positivity)
          have h2 : 2 * N ^ 2 * t1 ^ 2 ≤ 2 * A ^ 2 * N ^ 2 * t1 ^ 2 := by
            have : 0 ≤ 2 * N ^ 2 * t1 ^ 2 := by positivity
            nlinarith only [h1leA2, this]
          linarith only [h1, h2]
        have hpart2 : 64 * A * N ^ 2 *
            (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
             2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
            128 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
          have hinner : ((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
              2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)) ≤
              2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
            have ht2sq : 0 ≤ t2 ^ 2 := sq_nonneg t2
            linarith only [hHlam_le, h3term, ht2_sq, ht2sq]
          have hAN : 64 * A * N ^ 2 ≤ 64 * A ^ 2 * N ^ 2 := by
            have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
            nlinarith only [hA2, hN2]
          have hnn_sum : 0 ≤ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by positivity
          calc 64 * A * N ^ 2 * (((H : ℝ) * lam) ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
                2 * (H : ℝ) ^ (-(1 / vdcD j)) * N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)))
              ≤ 64 * A * N ^ 2 * (2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2)) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ ≤ 64 * A ^ 2 * N ^ 2 * (2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2)) :=
                mul_le_mul_of_nonneg_right hAN hnn_sum
            _ = 128 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by ring
        have hp2 : 0 ≤ A ^ 2 * N ^ 2 * t2 ^ 2 := by positivity
        have hp3 : 0 ≤ A ^ 2 * N ^ 2 * t3 ^ 2 := by positivity
        linarith only [hpart1, hpart2, hp2, hp3]
      have hstepC : 130 * A ^ 2 * N ^ 2 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤
          (16 * A * N * (t1 + t2 + t3)) ^ 2 := by
        have hcross : t1 ^ 2 + t2 ^ 2 + t3 ^ 2 ≤ (t1 + t2 + t3) ^ 2 := by
          nlinarith only [ht1_nn, ht2_nn, ht3_nn]
        have hAN2 : 0 ≤ A ^ 2 * N ^ 2 := by positivity
        have h1 : 130 * (A ^ 2 * N ^ 2) * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤
            130 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
        have h2 : 130 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 ≤
            256 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 := by
          have : 0 ≤ (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 := by positivity
          linarith only [this]
        have heq : (16 * A * N * (t1 + t2 + t3)) ^ 2 =
            256 * (A ^ 2 * N ^ 2) * (t1 + t2 + t3) ^ 2 := by ring
        linarith only [h1, h2, heq]
      exact le_trans hstepA (le_trans hstepB hstepC)
    have hrhs_nn : 0 ≤ 16 * A * N * (t1 + t2 + t3) := by positivity
    nlinarith only [hsq_bound, hrhs_nn, norm_nonneg (∑ n ∈ 𝒠 a b, e (f (n : ℝ)))]

/- Specialization to `f(x) = c / x` -/

private lemma iteratedDeriv_inv_div (c : ℝ) : ∀ k : ℕ, ∀ x : ℝ, x ≠ 0 →
    iteratedDeriv k (fun t : ℝ => c / t) x =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * c / x ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hnhds : {t : ℝ | t ≠ 0} ∈ nhds x := isOpen_ne.mem_nhds hx
    have hfeq : iteratedDeriv k (fun t : ℝ => c / t) =ᶠ[nhds x]
        fun t : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * c / t ^ (k + 1) :=
      𝓦.mpr ⟨{t : ℝ | t ≠ 0}, hnhds, fun t ht => ih t ht⟩
    rw [hfeq.deriv_eq]
    have hpow : HasDerivAt (fun t : ℝ => (t ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℝ) * x ^ k) / (x ^ (k + 1)) ^ 2) x :=
      (hasDerivAt_pow (k + 1) x).inv (pow_ne_zero _ hx)
    have hmul : HasDerivAt (fun t : ℝ => ((-1 : ℝ) ^ k * (k.factorial : ℝ) * c) * (t ^ (k + 1))⁻¹)
        (((-1 : ℝ) ^ k * (k.factorial : ℝ) * c) * (-(((k + 1 : ℕ) : ℝ) * x ^ k) / (x ^ (k + 1)) ^ 2)) x :=
      hpow.const_mul _
    have hdiv_eq : (fun t : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * c / t ^ (k + 1)) =
        (fun t : ℝ => ((-1 : ℝ) ^ k * (k.factorial : ℝ) * c) * (t ^ (k + 1))⁻¹) := by
      ext t; rw [div_eq_mul_inv]
    rw [hdiv_eq, hmul.deriv, 𝕠]
    push_cast
    field_simp [hx]
    ring

private lemma iteratedDeriv_neg_const_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => c * f t) x = c * iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfeq : iteratedDeriv k (fun t : ℝ => c * f t) = fun t => c * iteratedDeriv k f t :=
      funext ih
    rw [hfeq, deriv_const_mul_field]

private lemma inv_exp_sum_j1 {L a b : ℕ} {c : ℝ} (hL : 1 ≤ L) (hLa : L ≤ a) (_hab : a ≤ b)
    (hbL : b ≤ 2 * L) (hc : 0 < c) (hc_le : c / (L : ℝ) ^ 2 ≤ 1 / 2) :
    ‖∑ n ∈ 𝒠 a b, e (c / (n : ℝ))‖ ≤ 1 + 4 * (L : ℝ) ^ 2 / c := by
  rw [← norm_sum_e_neg]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlam : 0 < c / (4 * (L : ℝ) ^ 2) := by positivity
  have hcore := kusmin_landau_core (a := a) (b := b) (f := fun n => -(c / (n : ℝ))) hlam
    (by
      right
      intro n hna hnb
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hn3 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have h1 : -(c / ((n + 2 : ℕ) : ℝ)) - -(c / ((n + 1 : ℕ) : ℝ)) =
          c / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn2.ne', hn3.ne']; ring
      have h2 : -(c / ((n + 1 : ℕ) : ℝ)) - -(c / (n : ℝ)) =
          c / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1.ne', hn2.ne']; ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_left hc.le (mul_pos hn1 hn2)
        (by push_cast; nlinarith))
    (by
      intro n hna hnb
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h2 : -(c / ((n + 1 : ℕ) : ℝ)) - -(c / (n : ℝ)) =
          c / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1.ne', hn2.ne']; ring
      rw [h2]
      have hprod : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
        have hna' : (n : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show n ≤ 2 * L by omega)
        have hnb' : ((n + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * L by omega)
        nlinarith
      exact div_le_div_of_nonneg_left hc.le (mul_pos hn1 hn2) hprod)
    (by
      intro n hna hnb
      have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h2 : -(c / ((n + 1 : ℕ) : ℝ)) - -(c / (n : ℝ)) =
          c / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1.ne', hn2.ne']; ring
      rw [h2]
      have hprod : (L : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have hna' : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show L ≤ n by omega)
        have hnb' : (L : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ n + 1 by omega)
        nlinarith
      exact le_trans (div_le_div_of_nonneg_left hc.le (sq_pos_of_pos hLpos) hprod) hc_le)
  have heq : 1 / (c / (4 * (L : ℝ) ^ 2)) = 4 * (L : ℝ) ^ 2 / c := by field_simp [hc.ne']
  rwa [heq] at hcore

private lemma inv_exp_sum_L (j : ℕ) (hj : 2 ≤ j) {L a b : ℕ} {c : ℝ}
    (hL : 1 ≤ L) (hLa : L ≤ a) (hab : a ≤ b) (hbL : b ≤ 2 * L) (hc : 0 < c) :
    let X := c / (L : ℝ) ^ (j + 1)
    let Cj : ℝ := 16 * (2 : ℝ) ^ (j + 1) *
      ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j))
    ‖∑ n ∈ 𝒠 a b, e (c / (n : ℝ))‖ ≤
      Cj * (L : ℝ) *
        (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
  dsimp only
  set X : ℝ := c / (L : ℝ) ^ (j + 1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hX_pos : 0 < X := by positivity
  have hD_pos : 0 < vdcD j := by
    unfold vdcD
    have : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    linarith
  have hK_ge1 : 1 ≤ vdcK j := by unfold vdcK; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK_pos : 0 < vdcK j := by linarith
  by_cases heq : a = b
  · subst heq; simp; positivity
  have hlt : a < b := lt_of_le_of_ne hab heq
  set sgn : ℝ := (-1 : ℝ) ^ j
  let f : ℝ → ℝ := fun t => sgn * (c / t)
  have hnorm_eq : ‖∑ n ∈ 𝒠 a b, e (c / (n : ℝ))‖ = ‖∑ n ∈ 𝒠 a b, e (f (n : ℝ))‖ := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hs : sgn = 1 := by dsimp [sgn]; rw [show m + m = 2 * m by omega, pow_mul]; norm_num
      congr 1; refine 𝒢 rfl fun n _ => by dsimp [f]; rw [hs, one_mul]
    · have hs : sgn = -1 := by dsimp [sgn]; rw [pow_succ, pow_mul]; norm_num
      rw [← norm_sum_e_neg]
      congr 1; refine 𝒢 rfl fun n _ => by dsimp [f]; rw [hs]; ring_nf
  rw [hnorm_eq]
  set lam : ℝ := (j.factorial : ℝ) * c / (2 * (L : ℝ)) ^ (j + 1)
  set A : ℝ := (2 : ℝ) ^ (j + 1)
  have hlam_pos : 0 < lam := by positivity
  have hA_ge1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hf_diff : ∀ m < j, ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (iteratedDeriv m f) x := by
    intro m _ x hx
    have hnhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    have hfeq : iteratedDeriv m f =ᶠ[nhds x]
        fun t : ℝ => (sgn * (-1 : ℝ) ^ m * (m.factorial : ℝ) * c) * (t ^ (m + 1))⁻¹ :=
      𝓦.mpr ⟨Set.Ioi 0, hnhds, fun t ht => by
        dsimp [f]
        rw [iteratedDeriv_neg_const_mul, iteratedDeriv_inv_div c m t ht.ne']
        ring⟩
    refine hfeq.differentiableAt_iff.mpr ?_
    exact ((differentiableAt_id.pow (m + 1)).inv (pow_ne_zero _ hx.ne')).const_mul _
  have hf_bd : ∀ x ∈ Set.Icc (a : ℝ) b, lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ A * lam := by
    intro x hx
    have hx_geL : (L : ℝ) ≤ x := le_trans (by exact_mod_cast hLa) hx.1
    have hx_le2L : x ≤ 2 * (L : ℝ) := le_trans hx.2 (by exact_mod_cast hbL)
    have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx_geL
    have hd_eq : iteratedDeriv j f x = (j.factorial : ℝ) * c / x ^ (j + 1) := by
      dsimp [f]
      rw [iteratedDeriv_neg_const_mul, iteratedDeriv_inv_div c j x hx_pos.ne']
      have hsq : sgn * (-1 : ℝ) ^ j = 1 := by
        dsimp [sgn]; rw [← mul_pow]; norm_num
      calc sgn * ((-1 : ℝ) ^ j * (j.factorial : ℝ) * c / x ^ (j + 1))
          = (sgn * (-1 : ℝ) ^ j) * ((j.factorial : ℝ) * c / x ^ (j + 1)) := by ring
        _ = (j.factorial : ℝ) * c / x ^ (j + 1) := by rw [hsq, one_mul]
    rw [hd_eq]
    have hAlam : A * lam = (j.factorial : ℝ) * c / (L : ℝ) ^ (j + 1) := by
      dsimp [A, lam]; rw [mul_pow]; field_simp [hL_pos.ne']
    rw [hAlam]
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hx_pos _)
        (pow_le_pow_left₀ hx_pos.le hx_le2L _)
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL_pos _)
        (pow_le_pow_left₀ hL_pos.le hx_geL _)
  have hvdc := vdc_kth_deriv j hj (by omega) hlt hlam_pos hA_ge1 hf_diff hf_bd
  set N : ℝ := ((b - a : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < b - a by omega)
  have hN_leL : N ≤ (L : ℝ) := by dsimp [N]; exact_mod_cast (show b - a ≤ L by omega)
  have hN_pow : N * N ^ (-(1 / vdcK j)) ≤ (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by
    have h1 : ∀ y : ℝ, 0 < y → y * y ^ (-(1 / vdcK j)) = y ^ (1 - 1 / vdcK j) := fun y hy => by
      calc y * y ^ (-(1 / vdcK j)) = y ^ (1 : ℝ) * y ^ (-(1 / vdcK j)) := by rw [𝒿]
        _ = y ^ (1 + -(1 / vdcK j)) := (𝒪 hy _ _).symm
        _ = y ^ (1 - 1 / vdcK j) := by ring_nf
    rw [h1 N hN_pos, h1 (L : ℝ) hL_pos]
    have hexp_nn : 0 ≤ 1 - 1 / vdcK j := by
      have : 1 / vdcK j ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
      linarith
    exact 𝒵 hN_pos.le hN_leL hexp_nn
  have hlam_eq : lam = ((j.factorial : ℝ) / (2 : ℝ) ^ (j + 1)) * X := by
    dsimp [lam, X]; rw [mul_pow]; field_simp [hL_pos.ne']
  have hfac_ge1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast 𝔳 j
  set M : ℝ := (j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j)
  have hM_ge1 : 1 ≤ M := by
    have h1 : 1 ≤ (j.factorial : ℝ) ^ (1 / vdcD j) := 𝓙 hfac_ge1 (by positivity)
    have h2 : 0 ≤ (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j) := 𝒨 (by norm_num) _
    linarith
  have hlam_p1 : lam ^ (1 / vdcD j) ≤ M * X ^ (1 / vdcD j) := by
    have hle : lam ≤ (j.factorial : ℝ) * X := by
      rw [hlam_eq]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      have hdiv : (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (j.factorial : ℝ) :=
        div_le_self (by positivity) h2ge1
      exact mul_le_mul_of_nonneg_right hdiv hX_pos.le
    calc lam ^ (1 / vdcD j) ≤ ((j.factorial : ℝ) * X) ^ (1 / vdcD j) := 𝒵 hlam_pos.le hle (by positivity)
      _ = (j.factorial : ℝ) ^ (1 / vdcD j) * X ^ (1 / vdcD j) := 𝓋 (by positivity) hX_pos.le
      _ ≤ M * X ^ (1 / vdcD j) := by
          have : 0 ≤ (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j) := 𝒨 (by norm_num) _
          exact mul_le_mul_of_nonneg_right (by linarith) (𝒨 hX_pos.le _)
  have hlam_p2 : lam ^ (-(1 / vdcD j)) ≤ M * X ^ (-(1 / vdcD j)) := by
    have hge : ((2 : ℝ) ^ (j + 1))⁻¹ * X ≤ lam := by
      rw [hlam_eq]
      have h1 : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hfac_ge1 (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hX_pos.le
    calc lam ^ (-(1 / vdcD j))
        ≤ (((2 : ℝ) ^ (j + 1))⁻¹ * X) ^ (-(1 / vdcD j)) := 𝓓 (by positivity) hge (neg_nonpos.mpr (by positivity))
      _ = (((2 : ℝ) ^ (j + 1))⁻¹) ^ (-(1 / vdcD j)) * X ^ (-(1 / vdcD j)) := 𝓋 (by positivity) hX_pos.le
      _ = (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j) * X ^ (-(1 / vdcD j)) := by
          congr 1
          rw [Ĝ (by positivity), 𝔕 (by positivity), inv_inv,
            ← 𝒶 (2 : ℝ) (j + 1), ← 𝒹 (by norm_num)]
          congr 1; push_cast; ring
      _ ≤ M * X ^ (-(1 / vdcD j)) := by
          have : 0 ≤ (j.factorial : ℝ) ^ (1 / vdcD j) := 𝒨 (by positivity) _
          exact mul_le_mul_of_nonneg_right (by linarith) (𝒨 hX_pos.le _)
  have hstep1 : N * (lam ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
      N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
      M * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
    have ha1 : N * lam ^ (1 / vdcD j) ≤ M * (L : ℝ) * X ^ (1 / vdcD j) := by
      calc N * lam ^ (1 / vdcD j) ≤ (L : ℝ) * (M * X ^ (1 / vdcD j)) :=
            mul_le_mul hN_leL hlam_p1 (𝒨 hlam_pos.le _) hL_pos.le
        _ = M * (L : ℝ) * X ^ (1 / vdcD j) := by ring
    have ha2 : N * N ^ (-(1 / vdcK j)) ≤ M * (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by
      have : 0 ≤ (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by positivity
      calc N * N ^ (-(1 / vdcK j)) ≤ 1 * ((L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))) := by linarith
        _ ≤ M * ((L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))) := mul_le_mul_of_nonneg_right hM_ge1 this
        _ = M * (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by ring
    have ha3 : N * (N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) ≤
        M * (L : ℝ) * ((L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
      calc N * (N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)))
          = (N * N ^ (-(1 / vdcK j))) * lam ^ (-(1 / vdcD j)) := by ring
        _ ≤ ((L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))) * (M * X ^ (-(1 / vdcD j))) :=
            mul_le_mul hN_pow hlam_p2 (𝒨 hlam_pos.le _) (by positivity)
        _ = M * (L : ℝ) * ((L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by ring
    linarith
  calc ‖∑ n ∈ 𝒠 a b, e (f (n : ℝ))‖
      ≤ 16 * A * N * (lam ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
          N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j))) := hvdc
    _ = (16 * A) * (N * (lam ^ (1 / vdcD j) + N ^ (-(1 / vdcK j)) +
          N ^ (-(1 / vdcK j)) * lam ^ (-(1 / vdcD j)))) := by ring
    _ ≤ (16 * A) * (M * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)))) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = 16 * A * M * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by ring

/- ### Section 4: Universal Exponential Sum Bound, Vaughan's Identity, and Prime Sums -/

private lemma inv_exp_sum_Ioc_L (j : ℕ) (hj : 2 ≤ j) {L a b : ℕ} {c : ℝ}
    (hL : 1 ≤ L) (hLa : L ≤ a) (hab : a ≤ b) (hbL : b ≤ 2 * L + 4) (hc : 0 < c) :
    let X := c / (L : ℝ) ^ (j + 1)
    let Cj : ℝ := 16 * (2 : ℝ) ^ (j + 1) *
      ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j)) + 5
    ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤
      Cj * (L : ℝ) *
        (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
          (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
  dsimp only
  set X : ℝ := c / (L : ℝ) ^ (j + 1)
  set C0 : ℝ := 16 * (2 : ℝ) ^ (j + 1) *
      ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hK_ge1 : 1 ≤ vdcK j := by unfold vdcK; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK_pos : 0 < vdcK j := by linarith
  have hLterm_ge1 : (1 : ℝ) ≤ (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by
    have heq : (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) = (L : ℝ) ^ (1 - 1 / vdcK j) := by
      calc (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j))
          = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) := by rw [𝒿]
        _ = (L : ℝ) ^ (1 + -(1 / vdcK j)) := (𝒪 hL_pos _ _).symm
        _ = (L : ℝ) ^ (1 - 1 / vdcK j) := by ring_nf
    rw [heq]
    exact 𝓙 hL_ge1 (by
      have : 1 / vdcK j ≤ 1 := div_le_one_of_le₀ hK_ge1 hK_pos.le
      linarith)
  have hX_nn : 0 ≤ X ^ (1 / vdcD j) := 𝒨 (by positivity) _
  have hLX_nn : 0 ≤ (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)) :=
    mul_nonneg (𝒨 hL_pos.le _) (𝒨 (by positivity) _)
  let s1 := (𝒝 a b).filter (fun n => n < 2 * L)
  let s2 := (𝒝 a b).filter (fun n => ¬ (n < 2 * L))
  have hsplit : ∑ n ∈ 𝒝 a b, e (c / (n : ℝ)) =
      ∑ n ∈ s1, e (c / (n : ℝ)) + ∑ n ∈ s2, e (c / (n : ℝ)) :=
    (𝒯 _ _ _).symm
  have hs2_card : s2.card ≤ 5 := by
    have hsub : s2 ⊆ 𝒣 (2 * L) (2 * L + 4) := fun n hn => by
      simp only [s2, 𝒜, 𝒩] at hn
      rw [𝒧]; omega
    have h1 := 𝓆 hsub
    simp only [𝕎] at h1; omega
  have hs2_norm : ‖∑ n ∈ s2, e (c / (n : ℝ))‖ ≤ 5 := by
    calc ‖∑ n ∈ s2, e (c / (n : ℝ))‖
        ≤ ∑ n ∈ s2, ‖e (c / (n : ℝ))‖ := norm_sum_le _ _
      _ = (s2.card : ℝ) := by simp [norm_e]
      _ ≤ 5 := by exact_mod_cast hs2_card
  have hs1_norm : ‖∑ n ∈ s1, e (c / (n : ℝ))‖ ≤
      C0 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
    by_cases hle : a + 1 ≤ min (b + 1) (2 * L)
    · have hs1_eq : s1 = 𝒠 (a + 1) (min (b + 1) (2 * L)) := by
        ext n; simp only [s1, 𝒜, 𝒩, 𝒥]; omega
      rw [hs1_eq]
      exact inv_exp_sum_L j hj hL (by omega) hle (min_le_right _ _) hc
    · have hs1_empty : s1 = ∅ := by
        ext n; simp only [s1, 𝒜, 𝒩, 𝖞, iff_false]; omega
      rw [hs1_empty, 𝓎, norm_zero]
      have hC0_nn : 0 ≤ C0 := by positivity
      have hL2_nn : 0 ≤ (L : ℝ) ^ (-(1 / vdcK j)) := 𝒨 hL_pos.le _
      positivity
  have h5_le : (5 : ℝ) ≤ 5 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
      (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by
    have : 5 * (L : ℝ) * (L : ℝ) ^ (-(1 / vdcK j)) ≥ 5 := by nlinarith only [hLterm_ge1]
    nlinarith only [this, hL_pos, hX_nn, hLX_nn]
  have htri := norm_add_le (∑ n ∈ s1, e (c / (n : ℝ))) (∑ n ∈ s2, e (c / (n : ℝ)))
  rw [hsplit]
  have hrhs : (C0 + 5) * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
      (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) =
      C0 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) +
      5 * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := by ring
  linarith only [htri, hs1_norm, hs2_norm, h5_le, hrhs]

private lemma inv_exp_sum_universal :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
  let Cj : ℕ → ℝ := fun j => 16 * (2 : ℝ) ^ (j + 1) *
    ((j.factorial : ℝ) ^ (1 / vdcD j) + (2 : ℝ) ^ ((j + 1 : ℝ) / vdcD j)) + 5
  let C0 : ℝ := 3 * max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5))
  have hC0_pos : 0 < C0 := by
    have : 0 < Cj 2 := by dsimp [Cj]; positivity
    have : Cj 2 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    dsimp [C0]; linarith
  refine ⟨C0, hC0_pos, fun {L a b c} hL hLa hab hbL hclo hchi => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hc_pos : 0 < c := lt_of_lt_of_le (𝒭 hL_pos _) hclo
  have hL39 : (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) = (L : ℝ) ^ (39 / 40 : ℝ) := by
    calc (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ))
        = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by rw [𝒿]
      _ = (L : ℝ) ^ (1 + -(1 / 40 : ℝ)) := (𝒪 hL_pos _ _).symm
      _ = (L : ℝ) ^ (39 / 40 : ℝ) := by norm_num
  have hstep : ∀ j : ℕ, 2 ≤ j → Cj j ≤ C0 / 3 →
      ∀ r1 r2 : ℝ, (L : ℝ) ^ r1 ≤ c → c ≤ (L : ℝ) ^ r2 →
      (r2 - (j + 1 : ℝ)) / vdcD j ≤ -(1 / 40 : ℝ) →
      -(1 / vdcK j) ≤ -(1 / 40 : ℝ) →
      -(1 / vdcK j) - (r1 - (j + 1 : ℝ)) / vdcD j ≤ -(1 / 40 : ℝ) →
      ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
    intro j hj hCj r1 r2 hr1 hr2 he1 he2 he3
    have hD_pos : 0 < vdcD j := by
      unfold vdcD
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    have hv := inv_exp_sum_Ioc_L j hj hL hLa hab hbL hc_pos
    set X : ℝ := c / (L : ℝ) ^ (j + 1)
    have hX_pos : 0 < X := by positivity
    have hX_hi : X ≤ (L : ℝ) ^ (r2 - (j + 1 : ℝ)) := by
      dsimp [X]
      rw [𝕰 hL_pos, 𝕞 hL_pos.ne', 𝒶]
      have : (L : ℝ) ^ (j + 1) = (L : ℝ) ^ j * (L : ℝ) := by rw [pow_succ]
      rw [this]
      exact div_le_div_of_nonneg_right hr2 (by positivity)
    have hX_lo : (L : ℝ) ^ (r1 - (j + 1 : ℝ)) ≤ X := by
      dsimp [X]
      rw [𝕰 hL_pos, 𝕞 hL_pos.ne', 𝒶]
      have : (L : ℝ) ^ (j + 1) = (L : ℝ) ^ j * (L : ℝ) := by rw [pow_succ]
      rw [this]
      exact div_le_div_of_nonneg_right hr1 (by positivity)
    have ht1 : X ^ (1 / vdcD j) ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      calc X ^ (1 / vdcD j) ≤ ((L : ℝ) ^ (r2 - (j + 1 : ℝ))) ^ (1 / vdcD j) := 𝒵 hX_pos.le hX_hi (by positivity)
        _ = (L : ℝ) ^ ((r2 - (j + 1 : ℝ)) / vdcD j) := by
            rw [← 𝒹 hL_pos.le]; congr 1; ring
        _ ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := 𝒤 hL_ge1 he1
    have ht2 : (L : ℝ) ^ (-(1 / vdcK j)) ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := 𝒤 hL_ge1 he2
    have ht3 : (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)) ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      have h1 : X ^ (-(1 / vdcD j)) ≤ ((L : ℝ) ^ (r1 - (j + 1 : ℝ))) ^ (-(1 / vdcD j)) := 𝓓 (𝒭 hL_pos _) hX_lo (neg_nonpos.mpr (by positivity))
      calc (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))
          ≤ (L : ℝ) ^ (-(1 / vdcK j)) * ((L : ℝ) ^ (r1 - (j + 1 : ℝ))) ^ (-(1 / vdcD j)) :=
            mul_le_mul_of_nonneg_left h1 (𝒨 hL_pos.le _)
        _ = (L : ℝ) ^ (-(1 / vdcK j) - (r1 - (j + 1 : ℝ)) / vdcD j) := by
            rw [← 𝒹 hL_pos.le, ← 𝒪 hL_pos]; congr 1; ring
        _ ≤ (L : ℝ) ^ (-(1 / 40 : ℝ)) := 𝒤 hL_ge1 he3
    have hsum3 : X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
        (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j)) ≤ 3 * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      linarith only [ht1, ht2, ht3]
    have hCj_nn : 0 ≤ Cj j := by dsimp [Cj]; positivity
    calc ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖
        ≤ Cj j * (L : ℝ) * (X ^ (1 / vdcD j) + (L : ℝ) ^ (-(1 / vdcK j)) +
            (L : ℝ) ^ (-(1 / vdcK j)) * X ^ (-(1 / vdcD j))) := hv
      _ ≤ (C0 / 3) * (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by
          have h1 := mul_le_mul_of_nonneg_left hsum3 (mul_nonneg hCj_nn hL_pos.le)
          have h2 : Cj j * (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) ≤
              (C0 / 3) * (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by
            have : 0 ≤ (L : ℝ) * (3 * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by positivity
            nlinarith only [hCj, this]
          linarith only [h1, h2]
      _ = C0 * ((L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ))) := by ring
      _ = C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by rw [hL39]
  by_cases hc1 : c ≤ (L : ℝ) ^ (5 / 2 : ℝ)
  · apply hstep 2 (by norm_num) (by
      have : Cj 2 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp [C0]; linarith) (7 / 5) (5 / 2) hclo hc1
    · unfold vdcD; norm_num
    · unfold vdcK; norm_num
    · unfold vdcD vdcK; norm_num
  have hc1' : (L : ℝ) ^ (5 / 2 : ℝ) ≤ c := le_of_not_ge hc1
  by_cases hc2 : c ≤ (L : ℝ) ^ (13 / 4 : ℝ)
  · apply hstep 3 (by norm_num) (by
      have : Cj 3 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      dsimp [C0]; linarith) (5 / 2) (13 / 4) hc1' hc2
    · unfold vdcD; norm_num
    · unfold vdcK; norm_num
    · unfold vdcD vdcK; norm_num
  have hc2' : (L : ℝ) ^ (13 / 4 : ℝ) ≤ c := le_of_not_ge hc2
  by_cases hc3 : c ≤ (L : ℝ) ^ (17 / 4 : ℝ)
  · apply hstep 4 (by norm_num) (by
      have : Cj 4 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [C0]; linarith) (13 / 4) (17 / 4) hc2' hc3
    · unfold vdcD; norm_num
    · unfold vdcK; norm_num
    · unfold vdcD vdcK; norm_num
  have hc3' : (L : ℝ) ^ (17 / 4 : ℝ) ≤ c := le_of_not_ge hc3
  apply hstep 5 (by norm_num) (by
    have : Cj 5 ≤ max (max (Cj 2) (Cj 3)) (max (Cj 4) (Cj 5)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp [C0]; linarith) (17 / 4) (21 / 4) hc3' hchi
  · unfold vdcD; norm_num
  · unfold vdcK; norm_num
  · unfold vdcD vdcK; norm_num

/- Vaughan's Identity -/

private noncomputable def vaughanF (U n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ U), (𝒦 d : ℝ)

private noncomputable def vaughanC (U V t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V),
    (𝒦 d : ℝ) * Λ (t / d)

private lemma vaughanF_one (U : ℕ) (hU : 1 ≤ U) : vaughanF U 1 = 1 := by
  unfold vaughanF
  have : (1 : ℕ).divisors.filter (· ≤ U) = {1} := by
    ext d; simp only [Nat.divisors_one, 𝒜, 𝔌]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hU⟩⟩
  rw [this, 𝔋, 𝕮]; simp

private lemma vaughanF_eq_zero {U n : ℕ} (hn1 : 1 < n) (hnU : n ≤ U) : vaughanF U n = 0 := by
  unfold vaughanF
  have hfilt : n.divisors.filter (· ≤ U) = n.divisors := ā fun d hd => le_trans (𝓏 (by omega) (𝕈 hd)) hnU
  rw [hfilt]
  have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f n) 𝕭
  rw [𝕫 (by omega), 𝕬,
    Nat.sum_divisorsAntidiagonal (fun d k => 𝒦 d * (𝕨 : ArithmeticFunction ℤ) k)] at h1
  have h2 : ∑ d ∈ n.divisors, 𝒦 d = 0 := by
    convert h1 using 1
    refine 𝒢 rfl fun d hd => ?_
    have hnd : n / d ≠ 0 := 𝕚.mpr
      ⟨(Nat.pos_of_mem_divisors hd).ne', 𝓏 (by omega) (𝕈 hd)⟩
    simp [𝕧, hnd]
  exact_mod_cast h2

private lemma abs_vaughanF_le (U n : ℕ) : |vaughanF U n| ≤ (n.divisors.card : ℝ) := by
  unfold vaughanF
  calc |∑ d ∈ n.divisors.filter (· ≤ U), (𝒦 d : ℝ)|
      ≤ ∑ d ∈ n.divisors.filter (· ≤ U), |(𝒦 d : ℝ)| := 𝓾 _ _
    _ ≤ ∑ _d ∈ n.divisors.filter (· ≤ U), (1 : ℝ) := by
        refine 𝒳 fun d _ => ?_
        exact_mod_cast (𝓳 (n := d))
    _ = ((n.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast 𝓆 (𝓫 _ _)

private lemma abs_vaughanC_le (U V t : ℕ) : |vaughanC U V t| ≤ 𝒞 t := by
  unfold vaughanC
  calc |∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V),
          (𝒦 d : ℝ) * Λ (t / d)|
      ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V),
          |(𝒦 d : ℝ) * Λ (t / d)| := 𝓾 _ _
    _ ≤ ∑ d ∈ t.divisors.filter (fun d => d ≤ U ∧ t / d ≤ V), Λ (t / d) := by
        refine 𝒳 fun d _ => ?_
        rw [abs_mul, abs_of_nonneg 𝒽]
        have h : |(𝒦 d : ℝ)| ≤ 1 := by
          exact_mod_cast (𝓳 (n := d))
        nlinarith only [h, 𝒽 (n := t / d)]
    _ ≤ ∑ d ∈ t.divisors, Λ (t / d) := 𝓈 (𝓫 _ _)
          (fun _ _ _ => 𝒽)
    _ = ∑ d ∈ t.divisors, Λ d := Nat.sum_div_divisors t (fun d => Λ d)
    _ = 𝒞 t := 𝓶

private lemma vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ (𝒣 1 U).filter (· ∣ n), (𝒦 d : ℝ) * 𝒞 ((n / d : ℕ) : ℝ)) -
      (∑ t ∈ (𝒣 1 (U * V)).filter (· ∣ n), vaughanC U V t) -
      (∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ V < n / a), vaughanF U a * Λ (n / a)) := by
  have hn0 : n ≠ 0 := by omega
  have hconv1 : ∑ a ∈ n.divisors, vaughanF U a * Λ (n / a) =
      ∑ d ∈ (𝒣 1 U).filter (· ∣ n), (𝒦 d : ℝ) * 𝒞 ((n / d : ℕ) : ℝ) := by
    have hexp : ∑ a ∈ n.divisors, vaughanF U a * Λ (n / a) =
        ∑ a ∈ n.divisors, ∑ d ∈ (𝒣 1 U).filter (· ∣ n),
          if d ∣ a then (𝒦 d : ℝ) * Λ (n / a) else 0 := by
      refine 𝒢 rfl fun a ha => ?_
      unfold vaughanF
      rw [𝓸, 𝓃, 𝒴, add_zero]
      refine 𝒢 ?_ fun _ _ => rfl
      ext d
      simp only [𝒜, 𝓄, 𝒧] at ha ⊢
      constructor
      · rintro ⟨⟨hda, ha0⟩, hdU⟩
        exact ⟨⟨⟨𝓉 hda (𝔫 ha0), hdU⟩, dvd_trans hda ha.1⟩, hda⟩
      · rintro ⟨⟨⟨_, hdU⟩, _⟩, hda⟩
        exact ⟨⟨hda, 𝕶 (𝓉 ha.1 (by omega))⟩, hdU⟩
    rw [hexp, 𝓁]
    refine 𝒢 rfl fun d hd => ?_
    simp only [𝒜, 𝒧] at hd
    rw [𝓃, 𝒴, add_zero, ← 𝒸]
    congr 1
    rw [← 𝓶 (n := n / d)]
    refine 𝓗 (fun a => n / a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [𝒜, 𝓄] at ha
      rw [𝓄]
      rcases ha.2 with ⟨k, rfl⟩
      rcases ha.1.1 with ⟨m, hm⟩
      refine ⟨⟨k, ?_⟩, 𝕚.mpr ⟨by omega, 𝓏 (by omega) hd.2⟩⟩
      have hdk0 : 0 < d * k := by
        by_contra h0
        have : d * k = 0 := by omega
        rw [this, zero_mul] at hm; omega
      have h1 : n / (d * k) = m := by
        rw [hm, 𝓀 _ hdk0]
      have h2 : n / d = k * m := by
        rw [hm, mul_assoc, 𝓀 _ (by omega : 0 < d)]
      rw [h1, h2, mul_comm]
    · intro a1 ha1 a2 ha2 heq
      simp only [𝒲, 𝒜, 𝓄] at ha1 ha2
      dsimp only at heq
      have h1 : a1 * (n / a1) = n := 𝒱 ha1.1.1
      have h2 : a2 * (n / a2) = n := 𝒱 ha2.1.1
      rw [heq] at h1
      have hpos : 0 < n / a2 := 𝔔 (𝓏 (by omega) ha2.1.1)
        (𝓉 ha2.1.1 (by omega))
      exact 𝓽 hpos (h1.trans h2.symm)
    · intro m hm
      simp only [𝒲, 𝓄] at hm
      rcases hm.1 with ⟨k, hk⟩
      have hd_dvd : d ∣ n := hd.2
      have hmk : d * k * m = n := by
        calc d * k * m = d * (m * k) := by ring
          _ = d * (n / d) := by rw [← hk]
          _ = n := 𝒱 hd_dvd
      refine ⟨d * k, ?_, ?_⟩
      · simp only [𝒲, 𝒜, 𝓄]
        exact ⟨⟨⟨m, hmk.symm⟩, hn0⟩, ⟨k, rfl⟩⟩
      · dsimp only
        have hk0 : 0 < d * k := by
          by_contra h0
          have : d * k = 0 := by omega
          rw [this, zero_mul] at hmk; omega
        rw [← hmk, 𝓀 _ hk0]
    · intro a _; rfl
  have hconv2 : ∑ a ∈ n.divisors, vaughanF U a * Λ (n / a) =
      Λ n +
      (∑ a ∈ n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V), vaughanF U a * Λ (n / a)) +
      (∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ V < n / a), vaughanF U a * Λ (n / a)) := by
    rw [← 𝒯 n.divisors (fun a => a = 1)]
    have h1 : ∑ a ∈ n.divisors.filter (fun a => a = 1), vaughanF U a * Λ (n / a) = Λ n := by
      have : n.divisors.filter (fun a => a = 1) = {1} := by
        ext a; simp only [𝒜, 𝓄, 𝔌]
        exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ one_dvd n, hn0⟩, h⟩⟩
      rw [this, 𝔋, vaughanF_one U hU, 𝕓, one_mul]
    rw [h1]
    rw [← 𝒯 (n.divisors.filter (fun a => ¬ a = 1)) (fun a => n / a ≤ V)]
    have hf1 : (n.divisors.filter (fun a => ¬ a = 1)).filter (fun a => n / a ≤ V) =
        n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V) := by
      ext a; simp only [𝒜]; tauto
    have hf2 : ∑ a ∈ (n.divisors.filter (fun a => ¬ a = 1)).filter (fun a => ¬ (n / a ≤ V)),
        vaughanF U a * Λ (n / a) =
        ∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ V < n / a), vaughanF U a * Λ (n / a) := by
      symm
      refine 𝔩 ?_ ?_
      · intro a ha
        simp only [𝒜, 𝒧, 𝓄] at ha ⊢
        exact ⟨⟨⟨ha.2.1, hn0⟩, by omega⟩, by omega⟩
      · intro a ha hnot
        simp only [𝒜, 𝓄, 𝒧] at ha hnot
        have ha1 : 1 < a := by
          have : 0 < a := 𝓉 ha.1.1.1 (by omega)
          omega
        have haU : a ≤ U := by
          by_contra hgt
          exact hnot ⟨⟨by omega, 𝓏 (by omega) ha.1.1.1⟩, ha.1.1.1, by omega⟩
        rw [vaughanF_eq_zero ha1 haU, zero_mul]
    rw [hf1, hf2]; ring
  have hmid : ∑ a ∈ n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V), vaughanF U a * Λ (n / a) =
      ∑ t ∈ (𝒣 1 (U * V)).filter (· ∣ n), vaughanC U V t := by
    have h1 : ∑ a ∈ n.divisors.filter (fun a => a ≠ 1 ∧ n / a ≤ V), vaughanF U a * Λ (n / a) =
        ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V), vaughanF U a * Λ (n / a) := by
      refine 𝒢 ?_ fun _ _ => rfl
      ext a; simp only [𝒜, 𝓄]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_, h3⟩
        intro heq; subst heq; rw [𝕓] at h3; omega
    rw [h1]
    -- Both sides equal ∑_{d ≤ U, b ≤ V, d*b ∣ n} μ(d) Λ(b)
    have hlhs : ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V), vaughanF U a * Λ (n / a) =
        ∑ d ∈ 𝒣 1 U, ∑ b ∈ 𝒣 1 V,
          if d * b ∣ n then (𝒦 d : ℝ) * Λ b else 0 := by
      have ha_eq : ∀ a ∈ n.divisors.filter (fun a => n / a ≤ V),
          vaughanF U a * Λ (n / a) =
          ∑ d ∈ 𝒣 1 U, if d ∣ a then (𝒦 d : ℝ) * Λ (n / a) else 0 := by
        intro a ha
        simp only [𝒜, 𝓄] at ha
        unfold vaughanF
        rw [𝓸, 𝓃, 𝒴, add_zero]
        refine 𝒢 ?_ fun _ _ => rfl
        ext d; simp only [𝒜, 𝓄, 𝒧]
        constructor
        · rintro ⟨⟨hda, ha0⟩, hdU⟩
          exact ⟨⟨𝓉 hda (𝔫 ha0), hdU⟩, hda⟩
        · rintro ⟨⟨hd1, hdU⟩, hda⟩
          exact ⟨⟨hda, 𝕶 (𝓉 ha.1.1 (by omega))⟩, hdU⟩
      rw [𝒢 rfl ha_eq, 𝓁]
      refine 𝒢 rfl fun d hd => ?_
      simp only [𝒧] at hd
      rw [𝓃, 𝒴, add_zero, 𝓃, 𝒴, add_zero]
      refine 𝓗 (fun a => n / a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [𝒜, 𝓄, 𝒧] at ha ⊢
        have hpos : 0 < n / a := 𝔔 (𝓏 (by omega) ha.1.1.1)
          (𝓉 ha.1.1.1 (by omega))
        refine ⟨⟨hpos, ha.1.2⟩, ?_⟩
        rcases ha.2 with ⟨k, rfl⟩
        exact ⟨k, by
          calc n = d * k * (n / (d * k)) := (𝒱 ha.1.1.1).symm
            _ = d * (n / (d * k)) * k := by ring⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [𝒲, 𝒜, 𝓄] at ha1 ha2
        dsimp only at heq
        have h1' : a1 * (n / a1) = n := 𝒱 ha1.1.1.1
        have h2' : a2 * (n / a2) = n := 𝒱 ha2.1.1.1
        rw [heq] at h1'
        have hpos : 0 < n / a2 := 𝔔 (𝓏 (by omega) ha2.1.1.1)
          (𝓉 ha2.1.1.1 (by omega))
        exact 𝓽 hpos (h1'.trans h2'.symm)
      · intro b hb
        simp only [𝒲, 𝒜, 𝒧] at hb
        rcases hb.2 with ⟨k, hk⟩
        refine ⟨d * k, ?_, ?_⟩
        · simp only [𝒲, 𝒜, 𝓄]
          have hdk_dvd : d * k ∣ n := ⟨b, by linarith⟩
          have hdiv : n / (d * k) = b := by
            have hdk0 : 0 < d * k := by
              by_contra h0; have : d * k = 0 := by omega
              have : n = 0 := by rw [hk]; calc d * b * k = d * k * b := by ring
                _ = 0 := by rw [this, zero_mul]
              omega
            rw [show n = (d * k) * b by linarith, 𝓀 _ hdk0]
          exact ⟨⟨⟨hdk_dvd, hn0⟩, hdiv ▸ hb.1.2⟩, ⟨k, rfl⟩⟩
        · dsimp only
          have hdk0 : 0 < d * k := by
            by_contra h0; have : d * k = 0 := by omega
            have : n = 0 := by rw [hk]; calc d * b * k = d * k * b := by ring
              _ = 0 := by rw [this, zero_mul]
            omega
          rw [show n = (d * k) * b by linarith, 𝓀 _ hdk0]
      · intro a _; rfl
    have hrhs : ∑ t ∈ (𝒣 1 (U * V)).filter (· ∣ n), vaughanC U V t =
        ∑ d ∈ 𝒣 1 U, ∑ b ∈ 𝒣 1 V,
          if d * b ∣ n then (𝒦 d : ℝ) * Λ b else 0 := by
      have ht_eq : ∀ t ∈ (𝒣 1 (U * V)).filter (· ∣ n),
          vaughanC U V t = ∑ d ∈ 𝒣 1 U, ∑ b ∈ 𝒣 1 V,
            if d * b = t then (𝒦 d : ℝ) * Λ b else 0 := by
        intro t ht
        simp only [𝒜, 𝒧] at ht
        unfold vaughanC
        have hstep : ∑ d ∈ 𝒣 1 U, ∑ b ∈ 𝒣 1 V,
            (if d * b = t then (𝒦 d : ℝ) * Λ b else 0) =
            ∑ d ∈ 𝒣 1 U,
              if d ∣ t ∧ t / d ≤ V then (𝒦 d : ℝ) * Λ (t / d) else 0 := by
          refine 𝒢 rfl fun d hd => ?_
          simp only [𝒧] at hd
          by_cases hcond : d ∣ t ∧ t / d ≤ V
          · rw [if_pos hcond]
            have htd1 : 1 ≤ t / d := 𝔔 (𝓏 (by omega) hcond.1) (by omega)
            rw [𝕊 (t / d)]
            · rw [if_pos (𝒱 hcond.1)]
            · intro b _ hne
              rw [if_neg]; intro heq
              exact hne (by rw [← heq, 𝓀 _ (by omega)])
            · intro hnot
              exact absurd (𝒧.mpr ⟨htd1, hcond.2⟩) hnot
          · rw [if_neg hcond]
            refine 𝔁 fun b hb => ?_
            simp only [𝒧] at hb
            rw [if_neg]; intro heq
            apply hcond
            exact ⟨⟨b, heq.symm⟩, by rw [← heq, 𝓀 _ (by omega)]; exact hb.2⟩
        rw [hstep, 𝓃, 𝒴, add_zero]
        refine 𝒢 ?_ fun _ _ => rfl
        ext d; simp only [𝒜, 𝓄, 𝒧]
        constructor
        · rintro ⟨⟨hdt, ht0⟩, hdU, htdV⟩
          exact ⟨⟨𝓉 hdt (by omega), hdU⟩, hdt, htdV⟩
        · rintro ⟨⟨hd1, hdU⟩, hdt, htdV⟩
          exact ⟨⟨hdt, by omega⟩, hdU, htdV⟩
      rw [𝒢 rfl ht_eq, 𝓁]
      refine 𝒢 rfl fun d hd => ?_
      rw [𝓁]
      refine 𝒢 rfl fun b hb => ?_
      simp only [𝒧] at hd hb
      by_cases hdvd : d * b ∣ n
      · rw [if_pos hdvd]
        rw [𝕊 (d * b)]
        · rw [if_pos rfl]
        · intro t _ hne; rw [if_neg (Ne.symm hne)]
        · intro hnot
          exfalso; apply hnot
          rw [𝒜, 𝒧]
          exact ⟨⟨by nlinarith, 𝕀 hd.2 hb.2⟩, hdvd⟩
      · rw [if_neg hdvd]
        refine 𝔁 fun t ht => ?_
        simp only [𝒜] at ht
        rw [if_neg]; intro heq; exact hdvd (heq ▸ ht.2)
    rw [hlhs, hrhs]
  linarith only [hconv1, hconv2, hmid]

private lemma norm_sum_log_mul_le {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) {g : ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hbd : ∀ w ∈ 𝒣 u v, ‖∑ m ∈ 𝒝 u w, g m‖ ≤ M) :
    ‖∑ m ∈ 𝒝 u v, (𝒞 (m : ℝ) : ℂ) * g m‖ ≤ 2 * 𝒞 (v : ℝ) * M := by
  let S : ℕ → ℂ := fun w => ∑ m ∈ 𝒝 u w, g m
  have habel : ∀ w, u ≤ w →
      ∑ m ∈ 𝒝 u w, (𝒞 (m : ℝ) : ℂ) * g m =
        (𝒞 (w : ℝ) : ℂ) * S w -
        ∑ m ∈ 𝒝 u (w - 1), ((𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ) : ℝ) : ℂ) * S m := by
    intro w hw
    induction w, hw using 𝓊 with
    | base =>
      simp [S]
    | succ k hk ih =>
      have hIoc1 : 𝒝 u (k + 1) = insert (k + 1) (𝒝 u k) := by
        ext x; simp only [𝒩, 𝒻]; omega
      rw [hIoc1, 𝒷 (by simp), ih, 𝓨]
      have hSk1 : S (k + 1) = S k + g (k + 1) := by
        dsimp [S]; rw [hIoc1, 𝒷 (by simp)]; ring
      by_cases hku : k = u
      · have hSk : S k = 0 := by rw [hku]; simp [S]
        have hI1 : 𝒝 u (k - 1) = ∅ := 𝓿 (by omega)
        have hI2 : 𝒝 u k = ∅ := 𝓿 (by omega)
        rw [hI1, hI2, 𝓎, hSk1, hSk]; ring
      · have hIoc2 : 𝒝 u k = insert k (𝒝 u (k - 1)) := by
          ext x; simp only [𝒩, 𝒻]; omega
        rw [hIoc2, 𝒷 (by simp; omega), hSk1]
        push_cast; ring
  rw [habel v huv]
  have hlogv_nn : 0 ≤ 𝒞 (v : ℝ) := 𝓇 (by exact_mod_cast (show 1 ≤ v by omega))
  have hlogu_nn : 0 ≤ 𝒞 (u : ℝ) := 𝓇 (by exact_mod_cast hu)
  have h1 : ‖(𝒞 (v : ℝ) : ℂ) * S v‖ ≤ 𝒞 (v : ℝ) * M := by
    rw [norm_mul, 𝓪, 𝓚, abs_of_nonneg hlogv_nn]
    exact mul_le_mul_of_nonneg_left (hbd v (𝒧.mpr ⟨huv, le_refl v⟩)) hlogv_nn
  have h2 : ‖∑ m ∈ 𝒝 u (v - 1),
      ((𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ) : ℝ) : ℂ) * S m‖ ≤ 𝒞 (v : ℝ) * M := by
    calc ‖∑ m ∈ 𝒝 u (v - 1),
            ((𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ) : ℝ) : ℂ) * S m‖
        ≤ ∑ m ∈ 𝒝 u (v - 1),
            ‖((𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ) : ℝ) : ℂ) * S m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ 𝒝 u (v - 1), (𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ)) * M := by
          refine 𝒳 fun m hm => ?_
          rw [𝒩] at hm
          have hdiff_nn : 0 ≤ 𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ m + 1 by omega)
            linarith [𝓅 hm_pos hm_le]
          rw [norm_mul, 𝓪, 𝓚, abs_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hbd m (𝒧.mpr ⟨by omega, by omega⟩)) hdiff_nn
      _ = (∑ m ∈ 𝒝 u (v - 1), (𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ))) * M := by
          rw [← 𝓸]
      _ ≤ 𝒞 (v : ℝ) * M := by
          apply mul_le_mul_of_nonneg_right _ hM
          by_cases hvu : v = u
          · subst hvu; rw [𝓿 (by omega), 𝓎]; exact hlogv_nn
          · have htel : ∀ w, u + 1 ≤ w →
                ∑ m ∈ 𝒝 u (w - 1), (𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ)) = 𝒞 (w : ℝ) - 𝒞 ((u + 1 : ℕ) : ℝ) := by
              intro w hw
              induction w, hw using 𝓊 with
              | base => simp
              | succ k hk ih =>
                have hIoc2 : 𝒝 u k = insert k (𝒝 u (k - 1)) := by
                  ext x; simp only [𝒩, 𝒻]; omega
                rw [𝓨, hIoc2, 𝒷 (by simp; omega), ih]; ring
            rw [htel v (by omega)]
            have : 0 ≤ 𝒞 ((u + 1 : ℕ) : ℝ) := 𝓇 (by exact_mod_cast (show 1 ≤ u + 1 by omega))
            linarith
  have htri := norm_sub_le ((𝒞 (v : ℝ) : ℂ) * S v)
    (∑ m ∈ 𝒝 u (v - 1), ((𝒞 ((m + 1 : ℕ) : ℝ) - 𝒞 (m : ℝ) : ℝ) : ℂ) * S m)
  linarith only [htri, h1, h2]

private lemma bilinear_offdiag_term_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ))
    {P A B M L R1 R2 m1 m2 : ℕ} {Y : ℝ}
    (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hP_20 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ))
    (hP_50 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 50 : ℝ))
    (hM1 : 1 ≤ M)
    (hMhi : (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ))
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y)
    (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (hL1 : 1 ≤ L) (hLR1 : L ≤ R1) (hR2L : R2 ≤ 2 * L + 4)
    (hL_lo : (P : ℝ) / (3 * (M : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ))
    (hm1 : m1 ∈ 𝒝 M (2 * M))
    (hm2 : m2 ∈ 𝒝 M (2 * M))
    (hgt : (M : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) < |(m1 : ℝ) - (m2 : ℝ)|) :
    ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
      e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_ge1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hY_pos : 0 < Y := lt_of_lt_of_le (𝒭 hP_pos _) hYlo
  set Δ : ℝ := (M : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hM_pos (𝒭 hP_pos _)
  set u := max R1 (max (A / m1) (A / m2))
  set v := min R2 (min (B / m1) (B / m2))
  by_cases huv : v ≤ u
  · rw [𝓿 (by omega), 𝓎, norm_zero]; positivity
  have huv' : u ≤ v := by omega
  have hm1_mem := 𝒩.mp hm1
  have hm2_mem := 𝒩.mp hm2
  have hm1_pos : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast (show 0 < m1 by omega)
  have hm2_pos : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast (show 0 < m2 by omega)
  set c : ℝ := Y * |(m2 : ℝ) - (m1 : ℝ)| / ((m1 : ℝ) * (m2 : ℝ))
  have hnorm_c : ‖∑ r ∈ 𝒝 u v, e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ =
      ‖∑ r ∈ 𝒝 u v, e (c / (r : ℝ))‖ := by
    have hdiff_eq : Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) =
        Y * ((m2 : ℝ) - (m1 : ℝ)) / ((m1 : ℝ) * (m2 : ℝ)) := by
      field_simp [hm1_pos.ne', hm2_pos.ne']
    by_cases h12 : (m1 : ℝ) ≤ (m2 : ℝ)
    · congr 1; refine 𝒢 rfl fun r _ => ?_
      rw [hdiff_eq]; dsimp [c]; rw [abs_of_nonneg (by linarith only [h12])]
    · rw [← norm_sum_e_neg]
      congr 1; refine 𝒢 rfl fun r _ => ?_
      rw [hdiff_eq]; dsimp [c]; rw [abs_of_neg (by linarith only [h12])]; congr 1; ring
  rw [hnorm_c]
  have hc_lo : (L : ℝ) ^ (7 / 5 : ℝ) ≤ c := by
    have h1 : (P : ℝ) ^ (152 / 100 : ℝ) / (4 * (M : ℝ)) ≤ c := by
      have hY : (P : ℝ) ^ (152 / 100 : ℝ) = (P : ℝ) ^ (154 / 100 : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) := by
        rw [← 𝒪 hP_pos]; norm_num
      have hnum : (P : ℝ) ^ (154 / 100 : ℝ) * Δ ≤ Y * |(m2 : ℝ) - (m1 : ℝ)| := by
        have hgt' : Δ < |(m2 : ℝ) - (m1 : ℝ)| := by rwa [abs_sub_comm]
        exact mul_le_mul hYlo hgt'.le hΔ_pos.le hY_pos.le
      have hden : (m1 : ℝ) * (m2 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by
        have h1' : (m1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm1_mem.2
        have h2' : (m2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2_mem.2
        nlinarith only [h1', h2', hm1_pos, hm2_pos, hM_pos]
      calc (P : ℝ) ^ (152 / 100 : ℝ) / (4 * (M : ℝ))
          = (P : ℝ) ^ (154 / 100 : ℝ) * Δ / (4 * (M : ℝ) ^ 2) := by
            rw [hY]; dsimp [Δ]; field_simp [hM_pos.ne']
        _ ≤ Y * |(m2 : ℝ) - (m1 : ℝ)| / (4 * (M : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ c := div_le_div_of_nonneg_left (mul_nonneg hY_pos.le (abs_nonneg _)) (mul_pos hm1_pos hm2_pos) hden
    have hL75 : (L : ℝ) ^ (7 / 5 : ℝ) ≤ 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (M : ℝ) ^ (7 / 5 : ℝ) := by
      have h2p : (2 : ℝ) ^ (7 / 5 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := 𝒤 (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      calc (L : ℝ) ^ (7 / 5 : ℝ) ≤ (2 * (P : ℝ) / (M : ℝ)) ^ (7 / 5 : ℝ) := 𝒵 hL_pos.le hL_hi (by norm_num)
        _ = (2 : ℝ) ^ (7 / 5 : ℝ) * ((P : ℝ) / (M : ℝ)) ^ (7 / 5 : ℝ) := by
            rw [mul_div_assoc, 𝓋 (by norm_num) (by positivity)]
        _ ≤ 4 * ((P : ℝ) / (M : ℝ)) ^ (7 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h2p (𝒨 (by positivity) _)
        _ = 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (M : ℝ) ^ (7 / 5 : ℝ) := by
            rw [𝔥 hP_pos.le hM_pos.le]; ring
    have hcmp : 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (M : ℝ) ^ (7 / 5 : ℝ) ≤
        (P : ℝ) ^ (152 / 100 : ℝ) / (4 * (M : ℝ)) := by
      have hMge1 : (1 : ℝ) ≤ (M : ℝ) ^ (2 / 5 : ℝ) := 𝓙 (by exact_mod_cast hM1) (by norm_num)
      have hMpow : (M : ℝ) ^ (7 / 5 : ℝ) = (M : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := by
        calc (M : ℝ) ^ (7 / 5 : ℝ) = (M : ℝ) ^ (1 + 2 / 5 : ℝ) := by norm_num
          _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := 𝒪 hM_pos _ _
          _ = (M : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := by rw [𝒿]
      have hPpow : (P : ℝ) ^ (152 / 100 : ℝ) = (P : ℝ) ^ (7 / 5 : ℝ) * (P : ℝ) ^ (12 / 100 : ℝ) := by
        rw [← 𝒪 hP_pos]; norm_num
      have h16 : (16 : ℝ) ≤ (P : ℝ) ^ (12 / 100 : ℝ) := by
        have h12 := 𝒤 hP_ge1 (show (1 / 20 : ℝ) ≤ 12 / 100 by norm_num)
        linarith only [h12, hP_20]
      rw [hMpow, hPpow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hP75_pos : 0 < (P : ℝ) ^ (7 / 5 : ℝ) := 𝒭 hP_pos _
      have ha : 16 * (P : ℝ) ^ (7 / 5 : ℝ) ≤ (P : ℝ) ^ (7 / 5 : ℝ) * (P : ℝ) ^ (12 / 100 : ℝ) := by
        nlinarith only [h16, hP75_pos]
      have hb : (M : ℝ) ≤ (M : ℝ) * (M : ℝ) ^ (2 / 5 : ℝ) := by nlinarith only [hMge1, hM_pos]
      have hc := mul_le_mul ha hb hM_pos.le (by positivity)
      linarith only [hc]
    linarith only [h1, hL75, hcmp]
  have hc_hi : c ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
    have h1 : c ≤ (P : ℝ) ^ (305 / 100 : ℝ) / (M : ℝ) := by
      have hdiff_le : |(m2 : ℝ) - (m1 : ℝ)| ≤ (M : ℝ) := by
        have h1' : (M : ℝ) < (m1 : ℝ) := by exact_mod_cast hm1_mem.1
        have h2' : (m1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm1_mem.2
        have h3' : (M : ℝ) < (m2 : ℝ) := by exact_mod_cast hm2_mem.1
        have h4' : (m2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm2_mem.2
        rw [abs_le]; constructor <;> linarith only [h1', h2', h3', h4']
      have hden_ge : (M : ℝ) ^ 2 ≤ (m1 : ℝ) * (m2 : ℝ) := by
        have h1' : (M : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm1_mem.1.le
        have h2' : (M : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm2_mem.1.le
        nlinarith only [h1', h2', hM_pos]
      calc c = Y * |(m2 : ℝ) - (m1 : ℝ)| / ((m1 : ℝ) * (m2 : ℝ)) := rfl
        _ ≤ (P : ℝ) ^ (305 / 100 : ℝ) * (M : ℝ) / ((m1 : ℝ) * (m2 : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul hYhi hdiff_le (abs_nonneg _) (by positivity)) (by positivity)
        _ ≤ (P : ℝ) ^ (305 / 100 : ℝ) * (M : ℝ) / (M : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos) hden_ge
        _ = (P : ℝ) ^ (305 / 100 : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
    have hL21 : (P : ℝ) ^ (21 / 4 : ℝ) / (729 * (M : ℝ) ^ (21 / 4 : ℝ)) ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
      have h3p : (3 : ℝ) ^ (21 / 4 : ℝ) ≤ 729 := by
        calc (3 : ℝ) ^ (21 / 4 : ℝ) ≤ (3 : ℝ) ^ (6 : ℝ) := 𝒤 (by norm_num) (by norm_num)
          _ = 729 := by norm_num
      calc (P : ℝ) ^ (21 / 4 : ℝ) / (729 * (M : ℝ) ^ (21 / 4 : ℝ))
          ≤ (P : ℝ) ^ (21 / 4 : ℝ) / ((3 : ℝ) ^ (21 / 4 : ℝ) * (M : ℝ) ^ (21 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right h3p (𝒨 hM_pos.le _))
        _ = ((P : ℝ) / (3 * (M : ℝ))) ^ (21 / 4 : ℝ) := by
            rw [𝔥 hP_pos.le (by positivity), 𝓋 (by norm_num) hM_pos.le]
        _ ≤ (L : ℝ) ^ (21 / 4 : ℝ) := 𝒵 (by positivity) hL_lo (by norm_num)
    have hcmp : (P : ℝ) ^ (305 / 100 : ℝ) / (M : ℝ) ≤
        (P : ℝ) ^ (21 / 4 : ℝ) / (729 * (M : ℝ) ^ (21 / 4 : ℝ)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have hM4 : (M : ℝ) ^ (17 / 4 : ℝ) ≤ 32 * (P : ℝ) ^ (17 / 8 : ℝ) := by
        have h2p : (2 : ℝ) ^ (17 / 4 : ℝ) ≤ 32 := by
          calc (2 : ℝ) ^ (17 / 4 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := 𝒤 (by norm_num) (by norm_num)
            _ = 32 := by norm_num
        calc (M : ℝ) ^ (17 / 4 : ℝ) ≤ (2 * (P : ℝ) ^ (1 / 2 : ℝ)) ^ (17 / 4 : ℝ) := 𝒵 hM_pos.le hMhi (by norm_num)
          _ = (2 : ℝ) ^ (17 / 4 : ℝ) * ((P : ℝ) ^ (1 / 2 : ℝ)) ^ (17 / 4 : ℝ) := 𝓋 (by norm_num) (𝒨 hP_pos.le _)
          _ ≤ 32 * (P : ℝ) ^ (17 / 8 : ℝ) := by
              rw [← 𝒹 hP_pos.le, show (1 / 2 : ℝ) * (17 / 4 : ℝ) = 17 / 8 by norm_num]
              exact mul_le_mul_of_nonneg_right h2p (𝒨 hP_pos.le _)
      have hMsplit : (M : ℝ) ^ (21 / 4 : ℝ) = (M : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ) := by
        calc (M : ℝ) ^ (21 / 4 : ℝ) = (M : ℝ) ^ (1 + 17 / 4 : ℝ) := by norm_num
          _ = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ) := 𝒪 hM_pos _ _
          _ = (M : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ) := by rw [𝒿]
      have hPsplit : (P : ℝ) ^ (21 / 4 : ℝ) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (P : ℝ) ^ (3 / 40 : ℝ) := by
        rw [← 𝒪 hP_pos, ← 𝒪 hP_pos]; norm_num
      have hP340 : (729 * 32 : ℝ) ≤ (P : ℝ) ^ (3 / 40 : ℝ) := by
        have h1' : (P : ℝ) ^ (3 / 40 : ℝ) = (P : ℝ) ^ (1 / 20 : ℝ) * (P : ℝ) ^ (1 / 40 : ℝ) := by
          rw [← 𝒪 hP_pos]; norm_num
        have h2' : (P : ℝ) ^ (1 / 50 : ℝ) ≤ (P : ℝ) ^ (1 / 40 : ℝ) := 𝒤 hP_ge1 (by norm_num)
        rw [h1']; nlinarith only [hP_20, hP_50, h2']
      rw [hMsplit, hPsplit]
      have h1' : (P : ℝ) ^ (305 / 100 : ℝ) * (729 * ((M : ℝ) * (M : ℝ) ^ (17 / 4 : ℝ))) ≤
          (P : ℝ) ^ (305 / 100 : ℝ) * (729 * ((M : ℝ) * (32 * (P : ℝ) ^ (17 / 8 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hM4 hM_pos.le
      have h2' : (P : ℝ) ^ (305 / 100 : ℝ) * (729 * ((M : ℝ) * (32 * (P : ℝ) ^ (17 / 8 : ℝ)))) =
          (729 * 32 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) := by ring
      have h3' : (729 * 32 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) ≤
          (P : ℝ) ^ (3 / 40 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hP340 (by positivity)
      have h4' : (P : ℝ) ^ (3 / 40 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (M : ℝ)) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (17 / 8 : ℝ) * (P : ℝ) ^ (3 / 40 : ℝ) * (M : ℝ) := by ring
      linarith only [h1', h2', h3', h4']
    linarith only [h1, hL21, hcmp]
  exact hU_exp hL1 (le_trans hLR1 (le_max_left _ _)) huv' (le_trans (min_le_left _ _) hR2L) hc_lo hc_hi

private lemma bilinear_slice_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ))
    {P A B M L R1 R2 : ℕ} {Y : ℝ} {α β : ℕ → ℝ} {Bα Bβ : ℝ}
    (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hP_20 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ))
    (hP_50 : (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 50 : ℝ))
    (hM1 : 1 ≤ M)
    (hMlo : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ))
    (hMhi : (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ))
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y)
    (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (hBα : 0 ≤ Bα) (hBβ : 0 ≤ Bβ)
    (hα : ∀ m ∈ 𝒝 M (2 * M), |α m| ≤ Bα)
    (hβ : ∀ r ∈ 𝒝 (A / (2 * M)) (B / M), |β r| ≤ Bβ)
    (hL_ge_L0 : A / (2 * M) ≤ L) (hLR1 : L ≤ R1) (hR12 : R1 ≤ R2) (hR2L : R2 ≤ 2 * L + 4)
    (hR2BM : R2 ≤ B / M)
    (hL_lo : (P : ℝ) / (3 * (M : ℝ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ))
    (hP_over_M_ge : (P : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (P : ℝ) / (M : ℝ)) :
    ‖∑ r ∈ 𝒝 R1 R2, ∑ m ∈ (𝒝 M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
      4 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_ge1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ (L : ℝ) := by
      have h1' : (P : ℝ) ^ (1 / 20 : ℝ) ≤ (P : ℝ) ^ (1 / 2 : ℝ) := 𝒤 hP_ge1 (by norm_num)
      have h2' : (1000 : ℝ) ≤ (P : ℝ) / (M : ℝ) := by linarith only [h1', hP_20, hP_over_M_ge]
      have h3' : (P : ℝ) / (3 * (M : ℝ)) = ((P : ℝ) / (M : ℝ)) / 3 := by ring
      linarith only [h2', h3', hL_lo]
    exact_mod_cast this
  have hL1 : 1 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let Inner : ℕ → ℂ := fun r =>
    ∑ m ∈ (𝒝 M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
      (α m : ℂ) * e (Y / ((m * r : ℕ) : ℝ))
  have hfactor : ∑ r ∈ 𝒝 R1 R2, ∑ m ∈ (𝒝 M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
      ∑ r ∈ 𝒝 R1 R2, (β r : ℂ) * Inner r := by
    refine 𝒢 rfl fun r _ => ?_
    dsimp [Inner]; rw [𝒸]
    refine 𝒢 rfl fun m _ => by push_cast; ring
  rw [hfactor]
  have hCS : ‖∑ r ∈ 𝒝 R1 R2, (β r : ℂ) * Inner r‖ ^ 2 ≤
      (∑ r ∈ 𝒝 R1 R2, (β r) ^ 2) * (∑ r ∈ 𝒝 R1 R2, ‖Inner r‖ ^ 2) := by
    have h1 : ‖∑ r ∈ 𝒝 R1 R2, (β r : ℂ) * Inner r‖ ≤
        ∑ r ∈ 𝒝 R1 R2, |β r| * ‖Inner r‖ := by
      calc ‖∑ r ∈ 𝒝 R1 R2, (β r : ℂ) * Inner r‖
          ≤ ∑ r ∈ 𝒝 R1 R2, ‖(β r : ℂ) * Inner r‖ := norm_sum_le _ _
        _ = ∑ r ∈ 𝒝 R1 R2, |β r| * ‖Inner r‖ := 𝒢 rfl fun r _ => by rw [norm_mul, 𝓪, 𝓚]
    have h2 := 𝔰 (𝒝 R1 R2) (fun r => |β r|) (fun r => ‖Inner r‖)
    simp only [sq_abs] at h2
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  have hβ_sum : ∑ r ∈ 𝒝 R1 R2, (β r) ^ 2 ≤ (2 * (L : ℝ)) * Bβ ^ 2 := by
    have hcard : ((𝒝 R1 R2).card : ℝ) ≤ 2 * (L : ℝ) := by
      rw [𝕌]; exact_mod_cast (show R2 - R1 ≤ 2 * L by omega)
    calc ∑ r ∈ 𝒝 R1 R2, (β r) ^ 2
        ≤ ∑ _r ∈ 𝒝 R1 R2, Bβ ^ 2 := by
          refine 𝒳 fun r hr => ?_
          have hr' : r ∈ 𝒝 (A / (2 * M)) (B / M) := by
            rw [𝒩] at hr ⊢; omega
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hβ r hr') 2
      _ = ((𝒝 R1 R2).card : ℝ) * Bβ ^ 2 := by simp
      _ ≤ (2 * (L : ℝ)) * Bβ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg Bβ)
  have hInner_expand : ∑ r ∈ 𝒝 R1 R2, ‖Inner r‖ ^ 2 ≤
      Bα ^ 2 * ∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
        ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
          e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ := by
    let u : ℕ → ℕ → ℂ := fun r m =>
      if A / m < r ∧ r ≤ B / m then (α m : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) else 0
    have hInner_eq : ∀ r, Inner r = ∑ m ∈ 𝒝 M (2 * M), u r m := fun r => by
      dsimp [Inner, u]; rw [𝓑]
    have hre : ∀ r, ‖Inner r‖ ^ 2 =
        (∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
          u r m1 * starRingEnd ℂ (u r m2)).re := by
      intro r
      rw [hInner_eq r]
      have hmul := 𝔨 (∑ m ∈ 𝒝 M (2 * M), u r m)
      have hre_eq : (‖∑ m ∈ 𝒝 M (2 * M), u r m‖ ^ 2 : ℝ) =
          ((∑ m ∈ 𝒝 M (2 * M), u r m) * starRingEnd ℂ (∑ m ∈ 𝒝 M (2 * M), u r m)).re := by
        have := congr_arg 𝕏 hmul
        simpa only [← 𝔡, 𝓐] using this.symm
      rw [hre_eq, map_sum, 𝓸]; simp only [𝒸]
    have hswap : ∑ r ∈ 𝒝 R1 R2, ‖Inner r‖ ^ 2 =
        ∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
          (∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re := by
      calc ∑ r ∈ 𝒝 R1 R2, ‖Inner r‖ ^ 2
          = ∑ r ∈ 𝒝 R1 R2, (∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
              u r m1 * starRingEnd ℂ (u r m2)).re := 𝒢 rfl fun r _ => hre r
        _ = (∑ r ∈ 𝒝 R1 R2, ∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
              u r m1 * starRingEnd ℂ (u r m2)).re := by rw [𝓯]
        _ = (∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
              ∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re := by
            congr 1; rw [𝓁]; exact 𝒢 rfl fun _ _ => 𝓁
        _ = ∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
              (∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re := by
            simp only [𝓯]
    rw [hswap, 𝒸]
    refine 𝒳 fun m1 hm1 => ?_
    rw [𝒸]
    refine 𝒳 fun m2 hm2 => ?_
    have hpair : ∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2) =
        ((α m1 * α m2 : ℝ) : ℂ) *
          ∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ)) := by
      rw [𝒸]
      have hfilt : ∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2) =
          ∑ r ∈ (𝒝 R1 R2).filter (fun r => (A / m1 < r ∧ r ≤ B / m1) ∧ (A / m2 < r ∧ r ≤ B / m2)),
            ((α m1 * α m2 : ℝ) : ℂ) * e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ)) := by
        rw [𝓑]
        refine 𝒢 rfl fun r _ => ?_
        dsimp [u]
        by_cases hc1 : A / m1 < r ∧ r ≤ B / m1
        · by_cases hc2 : A / m2 < r ∧ r ≤ B / m2
          · rw [if_pos hc1, if_pos hc2, if_pos ⟨hc1, hc2⟩, map_mul, 𝖏]
            have hexp : Y / ((m1 * r : ℕ) : ℝ) - Y / ((m2 * r : ℕ) : ℝ) =
                Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ) := by
              push_cast; ring
            calc (α m1 : ℂ) * e (Y / ((m1 * r : ℕ) : ℝ)) * ((α m2 : ℂ) * starRingEnd ℂ (e (Y / ((m2 * r : ℕ) : ℝ))))
                = ((α m1 * α m2 : ℝ) : ℂ) * (e (Y / ((m1 * r : ℕ) : ℝ)) * starRingEnd ℂ (e (Y / ((m2 * r : ℕ) : ℝ)))) := by
                  push_cast; ring
              _ = ((α m1 * α m2 : ℝ) : ℂ) * e (Y / ((m1 * r : ℕ) : ℝ) - Y / ((m2 * r : ℕ) : ℝ)) := by
                  rw [← e_sub]
              _ = ((α m1 * α m2 : ℝ) : ℂ) * e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ)) := by
                  rw [hexp]
          · rw [if_pos hc1, if_neg hc2, if_neg (by tauto)]; simp
        · simp [hc1]
      rw [hfilt]
      refine 𝒢 ?_ fun _ _ => rfl
      ext r; simp only [𝒜, 𝒩]; omega
    calc (∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2)).re
        ≤ ‖∑ r ∈ 𝒝 R1 R2, u r m1 * starRingEnd ℂ (u r m2)‖ := 𝔀 _
      _ = |α m1 * α m2| * ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ := by
          rw [hpair, norm_mul, 𝓪, 𝓚]
      _ ≤ Bα ^ 2 * ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [abs_mul, sq]
          exact mul_le_mul (hα m1 hm1) (hα m2 hm2) (abs_nonneg _) hBα
  set Δ : ℝ := (M : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))
  have hΔ_pos : 0 < Δ := mul_pos hM_pos (𝒭 hP_pos _)
  have hΔ_ge1 : 1 ≤ Δ := by
    have h1 : (P : ℝ) ^ (1 / 50 : ℝ) ≤ (P : ℝ) ^ (11 / 100 : ℝ) := 𝒤 hP_ge1 (by norm_num)
    have h2 : (P : ℝ) ^ (1 / 50 : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) = 1 := by
      rw [← 𝒪 hP_pos]; norm_num
    have h3 : (P : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) := le_trans h1 hMlo
    have h4 := mul_le_mul_of_nonneg_right h3 (𝒨 hP_pos.le (-(1 / 50 : ℝ)))
    dsimp [Δ]; linarith only [h2, h4]
  have hpair_sum : ∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
      ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
        e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
      (M : ℝ) ^ 2 * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
    have hrow : ∀ m1 ∈ 𝒝 M (2 * M),
        ∑ m2 ∈ 𝒝 M (2 * M),
          ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
          (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
      intro m1 hm1
      rw [← 𝒯 (𝒝 M (2 * M)) (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)]
      have hnear : ∑ m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ),
          ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
          (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))) := by
        have hcard_near : (((𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)).card : ℝ) ≤
            3 * Δ := by
          let d := 𝔣 Δ
          have hsub : (𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ) ⊆
              𝒣 (m1 - d) (m1 + d) := by
            intro m2 hm2
            rw [𝒜] at hm2
            rw [𝒧]
            have habs := abs_le.mp hm2.2
            have h1 : m1 - m2 ≤ d := 𝔱 (by
              by_cases hle : m2 ≤ m1
              · rw [𝔚 hle]; linarith only [habs.2]
              · simp [𝕑 (by omega : m1 ≤ m2)]; exact hΔ_pos.le)
            have h2 : m2 - m1 ≤ d := 𝔱 (by
              by_cases hle : m1 ≤ m2
              · rw [𝔚 hle]; linarith only [habs.1]
              · simp [𝕑 (by omega : m2 ≤ m1)]; exact hΔ_pos.le)
            omega
          have hc1 := 𝓆 hsub
          simp only [𝕎] at hc1
          have hc2 : (m1 + d) + 1 - (m1 - d) ≤ 2 * d + 1 := by omega
          have hd_le : (d : ℝ) ≤ Δ := 𝔲 hΔ_pos.le
          have hc3 : (((𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)).card : ℝ) ≤
              2 * (d : ℝ) + 1 := by exact_mod_cast le_trans hc1 hc2
          linarith only [hc3, hd_le, hΔ_ge1]
        have htriv_r : ∀ m2, ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤ 2 * (L : ℝ) := by
          intro m2
          calc ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
                  e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
              ≤ ∑ _r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))), (1 : ℝ) := by
                calc _ ≤ ∑ r ∈ _, ‖e _‖ := norm_sum_le _ _
                  _ = _ := 𝒢 rfl fun _ _ => norm_e _
            _ ≤ ((𝒝 R1 R2).card : ℝ) := by
                simp only [𝓔, nsmul_eq_mul, mul_one]
                exact_mod_cast 𝓆 (ĉ (le_max_left _ _) (min_le_left _ _))
            _ ≤ 2 * (L : ℝ) := by
                rw [𝕌]; exact_mod_cast (show R2 - R1 ≤ 2 * L by omega)
        calc ∑ m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ),
              ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
                e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
            ≤ ∑ _m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ), (2 * (L : ℝ)) := 𝒳 fun m2 _ => htriv_r m2
          _ = (((𝒝 M (2 * M)).filter (fun m2 : ℕ => |(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)).card : ℝ) * (2 * (L : ℝ)) := by simp
          _ ≤ (3 * Δ) * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_right hcard_near (by positivity)
          _ = (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ))) := by dsimp [Δ]; ring
      have hoff : ∑ m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
          ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
            e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤
          (M : ℝ) * (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
        have hterm : ∀ m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
            ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
              e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := by
          intro m2 hm2
          rw [𝒜] at hm2
          exact bilinear_offdiag_term_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMhi hYlo hYhi
            hL1 hLR1 hR2L hL_lo hL_hi hm1 hm2.1 (lt_of_not_ge hm2.2)
        calc ∑ m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
              ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
                e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
            ≤ ∑ _m2 ∈ (𝒝 M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)),
                (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := 𝒳 hterm
          _ = (((𝒝 M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ))).card : ℝ) *
                (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by simp
          _ ≤ (M : ℝ) * (C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcard_le : ((𝒝 M (2 * M)).filter (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ))).card ≤ M := by
                have h1 := 𝓆 (𝓫 (fun m2 : ℕ => ¬ (|(m1 : ℝ) - (m2 : ℝ)| ≤ Δ)) (𝒝 M (2 * M)))
                simp only [𝕌] at h1; omega
              exact_mod_cast hcard_le
      linarith only [hnear, hoff]
    calc ∑ m1 ∈ 𝒝 M (2 * M), ∑ m2 ∈ 𝒝 M (2 * M),
            ‖∑ r ∈ 𝒝 (max R1 (max (A / m1) (A / m2))) (min R2 (min (B / m1) (B / m2))),
              e (Y * (1 / (m1 : ℝ) - 1 / (m2 : ℝ)) / (r : ℝ))‖
        ≤ ∑ _m1 ∈ 𝒝 M (2 * M),
            (M : ℝ) * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := 𝒳 hrow
      _ = (M : ℝ) ^ 2 * (6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ)) := by
          have hcard : (𝒝 M (2 * M)).card = M := by simp; omega
          rw [𝓔, hcard, nsmul_eq_mul]; ring
  have hL_ge_P48 : (P : ℝ) ^ (48 / 100 : ℝ) ≤ (L : ℝ) := by
    have h1 : (P : ℝ) ^ (1 / 2 : ℝ) / 6 ≤ (L : ℝ) := by
      have heq : (P : ℝ) / (3 * (M : ℝ)) = ((P : ℝ) / (M : ℝ)) / 3 := by ring
      linarith only [hL_lo, hP_over_M_ge, heq]
    have h2 : (P : ℝ) ^ (1 / 2 : ℝ) = (P : ℝ) ^ (48 / 100 : ℝ) * (P : ℝ) ^ (1 / 50 : ℝ) := by
      rw [← 𝒪 hP_pos]; norm_num
    rw [h2] at h1
    have h3 : (P : ℝ) ^ (48 / 100 : ℝ) * 6 ≤ (P : ℝ) ^ (48 / 100 : ℝ) * (P : ℝ) ^ (1 / 50 : ℝ) := by
      nlinarith only [𝒭 hP_pos (48 / 100 : ℝ), hP_50]
    linarith only [h1, h3]
  have hL39_le : (L : ℝ) ^ (39 / 40 : ℝ) ≤ (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
    have h1 : (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      calc (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) ^ (1 + -(1 / 40 : ℝ)) := by norm_num
        _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := 𝒪 hL_pos _ _
        _ = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by rw [𝒿]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hL_pos.le
    calc (L : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ((P : ℝ) ^ (48 / 100 : ℝ)) ^ (-(1 / 40 : ℝ)) := 𝓓 (𝒭 hP_pos _) hL_ge_P48 (by norm_num)
      _ = (P : ℝ) ^ (-(48 / 4000 : ℝ)) := by rw [← 𝒹 hP_pos.le]; congr 1; norm_num
      _ ≤ (P : ℝ) ^ (-(1 / 100 : ℝ)) := 𝒤 hP_ge1 (by norm_num)
  have hP50_le : (P : ℝ) ^ (-(1 / 50 : ℝ)) ≤ (P : ℝ) ^ (-(1 / 100 : ℝ)) := 𝒤 hP_ge1 (by norm_num)
  have hML_le : (M : ℝ) * (L : ℝ) ≤ 2 * (P : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hL_hi hM_pos.le
    have heq : (M : ℝ) * (2 * (P : ℝ) / (M : ℝ)) = 2 * (P : ℝ) := by field_simp [hM_pos.ne']
    linarith only [hmul, heq]
  have hsq_all : ‖∑ r ∈ 𝒝 R1 R2, (β r : ℂ) * Inner r‖ ^ 2 ≤
      (4 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 := by
    have h1 : 6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) + C0 * (L : ℝ) ^ (39 / 40 : ℝ) ≤
        (6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have ha : 6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 6 * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hP50_le (by positivity)
      have hb : C0 * (L : ℝ) ^ (39 / 40 : ℝ) ≤ C0 * ((L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hL39_le hC0.le
      linarith only [ha, hb]
    have h2 : ∑ r ∈ 𝒝 R1 R2, ‖Inner r‖ ^ 2 ≤
        Bα ^ 2 * ((M : ℝ) ^ 2 * ((6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ)))) := by
      have h2a := le_trans hInner_expand (mul_le_mul_of_nonneg_left hpair_sum (sq_nonneg Bα))
      have h2b := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg Bα) (sq_nonneg (M : ℝ)))
      linarith only [h2a, h2b]
    have h3 : (∑ r ∈ 𝒝 R1 R2, (β r) ^ 2) * (∑ r ∈ 𝒝 R1 R2, ‖Inner r‖ ^ 2) ≤
        (2 * (L : ℝ) * Bβ ^ 2) * (Bα ^ 2 * ((M : ℝ) ^ 2 * ((6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ))))) :=
      mul_le_mul hβ_sum h2 (𝓷 fun _ _ => sq_nonneg _) (by positivity)
    have h4 : (2 * (L : ℝ) * Bβ ^ 2) * (Bα ^ 2 * ((M : ℝ) ^ 2 * ((6 + C0) * (L : ℝ) * (P : ℝ) ^ (-(1 / 100 : ℝ))))) =
        2 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * ((M : ℝ) * (L : ℝ)) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by ring
    have hML2 : ((M : ℝ) * (L : ℝ)) ^ 2 ≤ 4 * (P : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hML_le 2
      linarith only [hsq, show (2 * (P : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 2 by ring]
    have hP199 : ((P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 = (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      rw [← 𝒶 _ 2, ← 𝒹 hP_pos.le,
        ← 𝒶 (P : ℝ) 2, ← 𝒪 hP_pos]
      congr 1; norm_num
    have hsq6 : (𝒰 (6 + C0)) ^ 2 = 6 + C0 := 𝕅 (by linarith only [hC0])
    have h5 : (4 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 =
        16 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      calc (4 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) ^ 2
          = 16 * (𝒰 (6 + C0)) ^ 2 * Bα ^ 2 * Bβ ^ 2 * ((P : ℝ) ^ (199 / 200 : ℝ)) ^ 2 := by ring
        _ = 16 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * ((P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ))) := by
            rw [hsq6, hP199]
        _ = 16 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by ring
    have h6 : 2 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * ((M : ℝ) * (L : ℝ)) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) ≤
        8 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by
      have hcoef : 0 ≤ 2 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hML2 hcoef
      linarith only [hmul]
    have h7 : 0 ≤ 8 * (6 + C0) * Bα ^ 2 * Bβ ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ (-(1 / 100 : ℝ)) := by positivity
    linarith only [hCS, h3, h4, h5, h6, h7]
  have hrhs_nn : 0 ≤ 4 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by positivity
  nlinarith only [hsq_all, hrhs_nn, norm_nonneg (∑ r ∈ 𝒝 R1 R2, (β r : ℂ) * Inner r)]

private lemma bilinear_block_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ A B M : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
      (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) →
      ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
      ∀ α β : ℕ → ℝ, ∀ Bα Bβ : ℝ, 0 ≤ Bα → 0 ≤ Bβ →
      (∀ m ∈ 𝒝 M (2 * M), |α m| ≤ Bα) →
      (∀ r ∈ 𝒝 (A / (2 * M)) (B / M), |β r| ≤ Bβ) →
      ‖∑ m ∈ 𝒝 M (2 * M), ∑ r ∈ 𝒝 (A / m) (B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
        8 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by
  have hP1 : ∀ᶠ P : ℕ in atTop, (1000000 : ℝ) ≤ (P : ℝ) := by
    filter_upwards [eventually_ge_atTop (1000000 : ℕ)] with P hP; exact_mod_cast hP
  have hP2 : ∀ᶠ P : ℕ in atTop, (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (10000 : ℝ))
  have hP3 : ∀ᶠ P : ℕ in atTop, (10000 : ℝ) ≤ (P : ℝ) ^ (1 / 50 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 50 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (10000 : ℝ))
  filter_upwards [hP1, hP2, hP3] with P hP_big hP_20 hP_50 A B M hPA hAB hBP hMlo hMhi Y hYlo hYhi α β Bα Bβ hBα hBβ hα hβ
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_big]
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by linarith only [hP_big]
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (𝒭 hP_pos _) hMlo
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans (𝓙 hP_ge1 (by norm_num)) hMlo
    exact_mod_cast this
  set L0 : ℕ := A / (2 * M)
  have hL0_ge : (P : ℝ) / (2 * (M : ℝ)) - 1 ≤ (L0 : ℝ) := by
    have h1 : A < (L0 + 1) * (2 * M) := by
      rw [mul_comm]; exact 𝓖 A (show 0 < 2 * M by omega)
    have h2 : (P : ℝ) ≤ (A : ℝ) := by exact_mod_cast hPA
    have h3 : (A : ℝ) < ((L0 : ℝ) + 1) * (2 * (M : ℝ)) := by exact_mod_cast h1
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith only [h2, h3]
  have hL0_le : (L0 : ℝ) ≤ (P : ℝ) / (M : ℝ) := by
    have h1 : (L0 : ℝ) ≤ (A : ℝ) / (2 * (M : ℝ)) := by
      have : L0 * (2 * M) ≤ A := 𝓒 A (2 * M)
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast this
    have h2 : (A : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show A ≤ 2 * P by omega)
    have h3 : (A : ℝ) / (2 * (M : ℝ)) ≤ (2 * (P : ℝ)) / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (2 * (P : ℝ)) / (2 * (M : ℝ)) = (P : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
    linarith only [h1, h3, h4]
  have hP_over_M_ge : (P : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (P : ℝ) / (M : ℝ) := by
    have h1 : (P : ℝ) / (2 * (P : ℝ) ^ (1 / 2 : ℝ)) ≤ (P : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left hP_pos.le hM_pos hMhi
    have h2 : (P : ℝ) / (2 * (P : ℝ) ^ (1 / 2 : ℝ)) = (P : ℝ) ^ (1 / 2 : ℝ) / 2 := by
      have hsq : (P : ℝ) = (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← 𝒪 hP_pos]; norm_num
      have hsp : 0 < (P : ℝ) ^ (1 / 2 : ℝ) := 𝒭 hP_pos _
      conv_lhs => arg 1; rw [hsq]
      field_simp [hsp.ne']
    linarith only [h1, h2]
  have hL0_ge_quarter : (P : ℝ) / (3 * (M : ℝ)) ≤ (L0 : ℝ) := by
    have hPm : (1000 : ℝ) ≤ (P : ℝ) / (M : ℝ) := by
      have h1 : (P : ℝ) ^ (1 / 20 : ℝ) ≤ (P : ℝ) ^ (1 / 2 : ℝ) := 𝒤 hP_ge1 (by norm_num)
      linarith only [h1, hP_20, hP_over_M_ge]
    have hsub : (P : ℝ) / (3 * (M : ℝ)) ≤ (P : ℝ) / (2 * (M : ℝ)) - 1 := by
      have heq : (P : ℝ) / (2 * (M : ℝ)) - (P : ℝ) / (3 * (M : ℝ)) = (P : ℝ) / (M : ℝ) / 6 := by ring
      linarith only [heq, hPm]
    linarith only [hsub, hL0_ge]
  have hBM_le : B / M ≤ 4 * L0 + 4 := by
    have h2 : B ≤ 2 * A := by omega
    have h3 : A < (L0 + 1) * (2 * M) := by
      rw [mul_comm]; exact 𝓖 A (show 0 < 2 * M by omega)
    have h4 : B < (4 * L0 + 4) * M := by nlinarith only [h2, h3]
    exact (𝕒 (by omega)).mpr h4 |>.le
  have hswap_all : ∑ m ∈ 𝒝 M (2 * M), ∑ r ∈ 𝒝 (A / m) (B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
      ∑ r ∈ 𝒝 L0 (B / M),
        ∑ m ∈ (𝒝 M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
          ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) := by
    have h1 : ∀ m ∈ 𝒝 M (2 * M),
        ∑ r ∈ 𝒝 (A / m) (B / m), ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
        ∑ r ∈ 𝒝 L0 (B / M),
          if A / m < r ∧ r ≤ B / m then ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) else 0 := by
      intro m hm
      rw [𝒩] at hm
      rw [𝓃, 𝒴, add_zero]
      refine 𝒢 ?_ fun _ _ => rfl
      ext r; simp only [𝒩, 𝒜]
      have hlo : L0 ≤ A / m := 𝔧 hm.2 (by omega)
      have hhi : B / m ≤ B / M := 𝔧 hm.1.le (by omega)
      omega
    rw [𝒢 rfl h1, 𝓁]
    refine 𝒢 rfl fun r _ => ?_
    rw [𝓃, 𝒴, add_zero]
  rw [hswap_all]
  have hL0_hi2 : (L0 : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ) := by
    have h2eq : 2 * ((P : ℝ) / (M : ℝ)) = 2 * (P : ℝ) / (M : ℝ) := by ring
    have hpos : 0 ≤ (P : ℝ) / (M : ℝ) := by positivity
    linarith only [hL0_le, h2eq, hpos]
  have h2L0_lo : (P : ℝ) / (3 * (M : ℝ)) ≤ ((2 * L0 : ℕ) : ℝ) := by
    push_cast; linarith only [hL0_ge_quarter, 𝒾 (α := ℝ) L0]
  have h2L0_hi : ((2 * L0 : ℕ) : ℝ) ≤ 2 * (P : ℝ) / (M : ℝ) := by
    push_cast
    have h2eq : 2 * ((P : ℝ) / (M : ℝ)) = 2 * (P : ℝ) / (M : ℝ) := by ring
    linarith only [hL0_le, h2eq]
  by_cases hBM_small : B / M ≤ 2 * L0
  · by_cases hBM_lo : B / M < L0
    · rw [𝓿 (by omega), 𝓎, norm_zero]; positivity
    have h1 := bilinear_slice_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMlo hMhi hYlo hYhi
      hBα hBβ hα hβ (le_refl L0) (le_refl L0) (by omega) (by omega) (le_refl _)
      hL0_ge_quarter hL0_hi2 hP_over_M_ge
    have hnn : 0 ≤ 4 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by positivity
    linarith only [h1, hnn]
  · have hsplit : 𝒝 L0 (B / M) = 𝒝 L0 (2 * L0) ∪ 𝒝 (2 * L0) (B / M) := by
      ext r; simp only [𝒩, 𝔯]; omega
    have hdisj : Disjoint (𝒝 L0 (2 * L0)) (𝒝 (2 * L0) (B / M)) := by
      rw [𝓹]; intro r hr1 hr2; simp only [𝒩] at hr1 hr2; omega
    rw [hsplit, 𝔭 hdisj]
    have h1 := bilinear_slice_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMlo hMhi hYlo hYhi
      hBα hBβ hα hβ (R2 := 2 * L0) (le_refl L0) (le_refl L0) (by omega) (by omega) (by omega)
      hL0_ge_quarter hL0_hi2 hP_over_M_ge
    have h2 := bilinear_slice_bound hC0 hU_exp hP_ge1 hP_20 hP_50 hM1 hMlo hMhi hYlo hYhi
      hBα hBβ hα hβ (by omega) (le_refl _) (by omega) (by omega) (le_refl _)
      h2L0_lo h2L0_hi hP_over_M_ge
    have htri := norm_add_le
      (∑ r ∈ 𝒝 L0 (2 * L0), ∑ m ∈ (𝒝 M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)))
      (∑ r ∈ 𝒝 (2 * L0) (B / M), ∑ m ∈ (𝒝 M (2 * M)).filter (fun m => A / m < r ∧ r ≤ B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)))
    linarith only [htri, h1, h2]

private lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ 𝒣 1 N, (1 / (d : ℝ)) ≤ 𝒞 (N : ℝ) + 1 := by
  induction N, hN using 𝓊 with
  | base => simp
  | succ n hn ih =>
    have hIcc : 𝒣 1 (n + 1) = insert (n + 1) (𝒣 1 n) := by
      ext x; simp only [𝒧, 𝒻]; omega
    rw [hIcc, 𝒷 (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : 𝒞 ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ -(1 / ((n + 1 : ℕ) : ℝ)) := by
      have h := 𝓧 (div_pos hn_pos hn1_pos)
      have heq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn1_pos.ne']; ring
      linarith
    rw [𝓵 hn_pos.ne' hn1_pos.ne'] at hlog_le
    linarith

private lemma vaughan_decomp_sum {A B U : ℕ} {Y : ℝ} (hU1 : 1 ≤ U) (hUA : U ≤ A) :
    ∑ n ∈ 𝒝 A B, (Λ n : ℂ) * e (Y / (n : ℝ)) =
      (∑ d ∈ 𝒣 1 U, (𝒦 d : ℂ) *
        ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))) -
      (∑ t ∈ 𝒣 1 (U * U), (vaughanC U U t : ℂ) *
        ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))) -
      (∑ n ∈ 𝒝 A B, ∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ))) := by
  have hterm : ∀ n ∈ 𝒝 A B, (Λ n : ℂ) * e (Y / (n : ℝ)) =
      (∑ d ∈ (𝒣 1 U).filter (· ∣ n),
        (𝒦 d : ℂ) * (𝒞 ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ))) -
      (∑ t ∈ (𝒣 1 (U * U)).filter (· ∣ n), (vaughanC U U t : ℂ) * e (Y / (n : ℝ))) -
      (∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ))) := by
    intro n hn
    have hnU : U < n := lt_of_le_of_lt hUA (𝒩.mp hn).1
    have hv := vaughan_identity (V := U) hU1 hnU
    rw [hv]
    push_cast
    simp only [sub_mul, 𝓸, mul_assoc]
  rw [𝒢 rfl hterm, 𝔅, 𝔅]
  congr 1; congr 1
  · have h1 : ∑ n ∈ 𝒝 A B, ∑ d ∈ (𝒣 1 U).filter (· ∣ n),
        (𝒦 d : ℂ) * (𝒞 ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
        ∑ d ∈ 𝒣 1 U, ∑ n ∈ (𝒝 A B).filter (fun n => d ∣ n),
          (𝒦 d : ℂ) * (𝒞 ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) := by
      have ha : ∀ n ∈ 𝒝 A B,
          ∑ d ∈ (𝒣 1 U).filter (· ∣ n),
            (𝒦 d : ℂ) * (𝒞 ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
          ∑ d ∈ 𝒣 1 U, if d ∣ n then
            (𝒦 d : ℂ) * (𝒞 ((n / d : ℕ) : ℝ) : ℂ) * e (Y / (n : ℝ)) else 0 :=
        fun n _ => 𝓑 _ _
      rw [𝒢 rfl ha, 𝓁]
      exact 𝒢 rfl fun d _ => (𝓑 _ _).symm
    rw [h1]
    refine 𝒢 rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (𝒧.mp hd).1
    rw [𝒸]
    refine 𝓗 (fun n => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [𝒜, 𝒩] at hn ⊢
      have hmul := 𝒱 hn.2
      have hdiv := 𝓒 A d
      exact ⟨by nlinarith only [hmul, hdiv, hn.1.1], 𝓮 hn.1.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [𝒲, 𝒜] at hn1 hn2
      dsimp only at heq
      rw [← 𝒱 hn1.2, ← 𝒱 hn2.2, heq]
    · intro m hm
      simp only [𝒲, 𝒩] at hm
      refine ⟨d * m, ?_, 𝓀 m (by omega)⟩
      simp only [𝒲, 𝒜, 𝒩]
      have hlo : A < d * m := by
        have hlt := 𝓖 A (show 0 < d by omega)
        have hle : A / d + 1 ≤ m := hm.1
        nlinarith only [hlt, hle]
      have hhi : d * m ≤ B := by
        have hle := 𝓒 B d
        nlinarith only [hle, hm.2]
      exact ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
    · intro n hn
      simp only [𝒜] at hn
      rw [𝒱 hn.2]; ring
  · have h2 : ∑ n ∈ 𝒝 A B, ∑ t ∈ (𝒣 1 (U * U)).filter (· ∣ n),
        (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) =
        ∑ t ∈ 𝒣 1 (U * U), ∑ n ∈ (𝒝 A B).filter (fun n => t ∣ n),
          (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) := by
      have ha : ∀ n ∈ 𝒝 A B,
          ∑ t ∈ (𝒣 1 (U * U)).filter (· ∣ n), (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) =
          ∑ t ∈ 𝒣 1 (U * U), if t ∣ n then (vaughanC U U t : ℂ) * e (Y / (n : ℝ)) else 0 :=
        fun n _ => 𝓑 _ _
      rw [𝒢 rfl ha, 𝓁]
      exact 𝒢 rfl fun t _ => (𝓑 _ _).symm
    rw [h2]
    refine 𝒢 rfl fun t ht => ?_
    have ht1 : 1 ≤ t := (𝒧.mp ht).1
    rw [𝒸]
    refine 𝓗 (fun n => n / t) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [𝒜, 𝒩] at hn ⊢
      have hmul := 𝒱 hn.2
      have hdiv := 𝓒 A t
      exact ⟨by nlinarith only [hmul, hdiv, hn.1.1], 𝓮 hn.1.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [𝒲, 𝒜] at hn1 hn2
      dsimp only at heq
      rw [← 𝒱 hn1.2, ← 𝒱 hn2.2, heq]
    · intro m hm
      simp only [𝒲, 𝒩] at hm
      refine ⟨t * m, ?_, 𝓀 m (by omega)⟩
      simp only [𝒲, 𝒜, 𝒩]
      have hlo : A < t * m := by
        have hlt := 𝓖 A (show 0 < t by omega)
        have hle : A / t + 1 ≤ m := hm.1
        nlinarith only [hlt, hle]
      have hhi : t * m ≤ B := by
        have hle := 𝓒 B t
        nlinarith only [hle, hm.2]
      exact ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
    · intro n hn
      simp only [𝒜] at hn
      rw [𝒱 hn.2]

private lemma vaughan_typeI_inner_bound {C0 : ℝ}
    (hC0 : 0 < C0)
    (hU_exp : ∀ {L a b : ℕ} {c : ℝ},
      1 ≤ L → L ≤ a → a ≤ b → b ≤ 2 * L + 4 →
      (L : ℝ) ^ (7 / 5 : ℝ) ≤ c → c ≤ (L : ℝ) ^ (21 / 4 : ℝ) →
      ‖∑ n ∈ 𝒝 a b, e (c / (n : ℝ))‖ ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ))
    {P A B t w : ℕ} {Y : ℝ}
    (hP_ge1 : (1 : ℝ) ≤ (P : ℝ))
    (hP100 : (1000000 : ℝ) ≤ (P : ℝ) ^ (1 / 100 : ℝ))
    (hPA : P ≤ A) (hAB : A ≤ B) (hBP : B ≤ 2 * P)
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y)
    (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (ht1 : 1 ≤ t) (ht_le : (t : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ))
    (hw : w ∈ 𝒣 (A / t) (B / t)) :
    ‖∑ m ∈ 𝒝 (A / t) w, e (Y / ((t * m : ℕ) : ℝ))‖ ≤
      2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith only [hP_ge1]
  rw [𝒧] at hw
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  set L : ℕ := A / t
  have hP_over_t : (P : ℝ) ^ (76 / 100 : ℝ) ≤ (P : ℝ) / (t : ℝ) := by
    have h1 : (P : ℝ) / (P : ℝ) ^ (24 / 100 : ℝ) ≤ (P : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_left hP_pos.le ht_pos ht_le
    have h2 : (P : ℝ) / (P : ℝ) ^ (24 / 100 : ℝ) = (P : ℝ) ^ (76 / 100 : ℝ) := by
      rw [div_eq_mul_inv, ← 𝔕 hP_pos.le]
      calc (P : ℝ) * (P : ℝ) ^ (-(24 / 100 : ℝ))
          = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (-(24 / 100 : ℝ)) := by rw [𝒿]
        _ = (P : ℝ) ^ (1 + -(24 / 100 : ℝ)) := (𝒪 hP_pos _ _).symm
        _ = (P : ℝ) ^ (76 / 100 : ℝ) := by norm_num
    linarith only [h1, h2]
  have hL_ge : (P : ℝ) / (2 * (t : ℝ)) ≤ (L : ℝ) := by
    have h1 : A < (L + 1) * t := by
      rw [mul_comm]; exact 𝓖 A (show 0 < t by omega)
    have h2 : (P : ℝ) ≤ (A : ℝ) := by exact_mod_cast hPA
    have h3 : (A : ℝ) < ((L : ℝ) + 1) * (t : ℝ) := by exact_mod_cast h1
    have h4 : (P : ℝ) / (t : ℝ) - 1 ≤ (L : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ ht_pos]; linarith only [h2, h3]
    have hbig : (10 : ℝ) ≤ (P : ℝ) / (t : ℝ) := by
      have h5 := 𝒤 hP_ge1 (show (1 / 100 : ℝ) ≤ 76 / 100 by norm_num)
      linarith only [h5, hP100, hP_over_t]
    have hhalf : (P : ℝ) / (2 * (t : ℝ)) = ((P : ℝ) / (t : ℝ)) / 2 := by ring
    linarith only [h4, hbig, hhalf]
  have hL_le : (L : ℝ) ≤ 2 * (P : ℝ) / (t : ℝ) := by
    have h1 : L * t ≤ A := 𝓒 A t
    have h2 : (L : ℝ) * (t : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show L * t ≤ 2 * P by omega)
    exact (le_div_iff₀ ht_pos).mpr h2
  have hL1 : 1 ≤ L := by
    have hbig : (10 : ℝ) ≤ (P : ℝ) / (t : ℝ) := by
      have h5 := 𝒤 hP_ge1 (show (1 / 100 : ℝ) ≤ 76 / 100 by norm_num)
      linarith only [h5, hP100, hP_over_t]
    have hhalf : (P : ℝ) / (2 * (t : ℝ)) = ((P : ℝ) / (t : ℝ)) / 2 := by ring
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hbig, hhalf, hL_ge]
    exact_mod_cast this
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hw_le : w ≤ 2 * L + 4 := by
    have hB2A : B ≤ 2 * A := by omega
    have h1 : A < (L + 1) * t := by
      rw [mul_comm]; exact 𝓖 A (show 0 < t by omega)
    have h2 : B < (2 * L + 2) * t := by nlinarith only [hB2A, h1]
    have h3 : B / t ≤ 2 * L + 2 := (𝕒 (by omega)).mpr h2 |>.le
    omega
  have heq_sum : ∑ m ∈ 𝒝 L w, e (Y / ((t * m : ℕ) : ℝ)) =
      ∑ m ∈ 𝒝 L w, e ((Y / (t : ℝ)) / (m : ℝ)) := 𝒢 rfl fun m _ => by push_cast; rw [div_div]
  rw [heq_sum]
  have hc_lo : (L : ℝ) ^ (7 / 5 : ℝ) ≤ Y / (t : ℝ) := by
    have h2p : (2 : ℝ) ^ (7 / 5 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (7 / 5 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := 𝒤 (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hL75 : (L : ℝ) ^ (7 / 5 : ℝ) ≤ 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) := by
      calc (L : ℝ) ^ (7 / 5 : ℝ) ≤ (2 * (P : ℝ) / (t : ℝ)) ^ (7 / 5 : ℝ) := 𝒵 hL_pos.le hL_le (by norm_num)
        _ = (2 : ℝ) ^ (7 / 5 : ℝ) * ((P : ℝ) / (t : ℝ)) ^ (7 / 5 : ℝ) := by
            rw [mul_div_assoc, 𝓋 (by norm_num) (by positivity)]
        _ ≤ 4 * ((P : ℝ) / (t : ℝ)) ^ (7 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h2p (𝒨 (by positivity) _)
        _ = 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) := by
            rw [𝔥 hP_pos.le ht_pos.le]; ring
    have ht75 : (t : ℝ) ≤ (t : ℝ) ^ (7 / 5 : ℝ) := by
      calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (𝒿 _).symm
        _ ≤ (t : ℝ) ^ (7 / 5 : ℝ) := 𝒤 ht_ge1 (by norm_num)
    have hP14 : 4 * (P : ℝ) ^ (7 / 5 : ℝ) ≤ (P : ℝ) ^ (154 / 100 : ℝ) := by
      have hsplit : (P : ℝ) ^ (154 / 100 : ℝ) = (P : ℝ) ^ (7 / 5 : ℝ) * (P : ℝ) ^ (14 / 100 : ℝ) := by
        rw [← 𝒪 hP_pos]; norm_num
      have h14 : (4 : ℝ) ≤ (P : ℝ) ^ (14 / 100 : ℝ) := by
        have h5 := 𝒤 hP_ge1 (show (1 / 100 : ℝ) ≤ 14 / 100 by norm_num)
        linarith only [h5, hP100]
      rw [hsplit]; nlinarith only [h14, 𝒭 hP_pos (7 / 5 : ℝ)]
    calc (L : ℝ) ^ (7 / 5 : ℝ) ≤ 4 * (P : ℝ) ^ (7 / 5 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) := hL75
      _ ≤ (P : ℝ) ^ (154 / 100 : ℝ) / (t : ℝ) ^ (7 / 5 : ℝ) :=
          div_le_div_of_nonneg_right hP14 (by positivity)
      _ ≤ (P : ℝ) ^ (154 / 100 : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) ht_pos ht75
      _ ≤ Y / (t : ℝ) := div_le_div_of_nonneg_right hYlo ht_pos.le
  have hc_hi : Y / (t : ℝ) ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
    have h2p : (2 : ℝ) ^ (21 / 4 : ℝ) ≤ 64 := by
      calc (2 : ℝ) ^ (21 / 4 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := 𝒤 (by norm_num) (by norm_num)
        _ = 64 := by norm_num
    have hL21 : (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ)) ≤ (L : ℝ) ^ (21 / 4 : ℝ) := by
      calc (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ))
          ≤ (P : ℝ) ^ (21 / 4 : ℝ) / ((2 : ℝ) ^ (21 / 4 : ℝ) * (t : ℝ) ^ (21 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right h2p (𝒨 ht_pos.le _))
        _ = ((P : ℝ) / (2 * (t : ℝ))) ^ (21 / 4 : ℝ) := by
            rw [𝔥 hP_pos.le (by positivity), 𝓋 (by norm_num) ht_pos.le]
        _ ≤ (L : ℝ) ^ (21 / 4 : ℝ) := 𝒵 (by positivity) hL_ge (by norm_num)
    have hcmp : (P : ℝ) ^ (305 / 100 : ℝ) / (t : ℝ) ≤
        (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ)) := by
      rw [div_le_div_iff₀ ht_pos (by positivity)]
      have ht4 : (t : ℝ) ^ (17 / 4 : ℝ) ≤ (P : ℝ) ^ (102 / 100 : ℝ) := by
        calc (t : ℝ) ^ (17 / 4 : ℝ) ≤ ((P : ℝ) ^ (24 / 100 : ℝ)) ^ (17 / 4 : ℝ) := 𝒵 ht_pos.le ht_le (by norm_num)
          _ = (P : ℝ) ^ (102 / 100 : ℝ) := by rw [← 𝒹 hP_pos.le]; norm_num
      have htsplit : (t : ℝ) ^ (21 / 4 : ℝ) = (t : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ) := by
        calc (t : ℝ) ^ (21 / 4 : ℝ) = (t : ℝ) ^ (1 + 17 / 4 : ℝ) := by norm_num
          _ = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ) := 𝒪 ht_pos _ _
          _ = (t : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ) := by rw [𝒿]
      have hPsplit : (P : ℝ) ^ (21 / 4 : ℝ) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (P : ℝ) ^ (118 / 100 : ℝ) := by
        rw [← 𝒪 hP_pos, ← 𝒪 hP_pos]; norm_num
      have h64 : (64 : ℝ) ≤ (P : ℝ) ^ (118 / 100 : ℝ) := by
        have h5 := 𝒤 hP_ge1 (show (1 / 100 : ℝ) ≤ 118 / 100 by norm_num)
        linarith only [h5, hP100]
      rw [htsplit, hPsplit]
      have h1 : (P : ℝ) ^ (305 / 100 : ℝ) * (64 * ((t : ℝ) * (t : ℝ) ^ (17 / 4 : ℝ))) ≤
          (P : ℝ) ^ (305 / 100 : ℝ) * (64 * ((t : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left ht4 ht_pos.le
      have h2 : (P : ℝ) ^ (305 / 100 : ℝ) * (64 * ((t : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ))) =
          64 * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) := by ring
      have h3 : 64 * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) ≤
          (P : ℝ) ^ (118 / 100 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right h64 (by positivity)
      have h4 : (P : ℝ) ^ (118 / 100 : ℝ) * ((P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (t : ℝ)) =
          (P : ℝ) ^ (305 / 100 : ℝ) * (P : ℝ) ^ (102 / 100 : ℝ) * (P : ℝ) ^ (118 / 100 : ℝ) * (t : ℝ) := by ring
      linarith only [h1, h2, h3, h4]
    calc Y / (t : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) / (t : ℝ) := div_le_div_of_nonneg_right hYhi ht_pos.le
      _ ≤ (P : ℝ) ^ (21 / 4 : ℝ) / (64 * (t : ℝ) ^ (21 / 4 : ℝ)) := hcmp
      _ ≤ (L : ℝ) ^ (21 / 4 : ℝ) := hL21
  have huv := hU_exp hL1 (le_refl L) hw.1 hw_le hc_lo hc_hi
  have hL_ge_P75 : (P : ℝ) ^ (75 / 100 : ℝ) ≤ (L : ℝ) := by
    have h1 : (P : ℝ) ^ (76 / 100 : ℝ) / 2 ≤ (L : ℝ) := by
      have hhalf : (P : ℝ) / (2 * (t : ℝ)) = ((P : ℝ) / (t : ℝ)) / 2 := by ring
      linarith only [hL_ge, hP_over_t, hhalf]
    have h2 : (P : ℝ) ^ (76 / 100 : ℝ) = (P : ℝ) ^ (75 / 100 : ℝ) * (P : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← 𝒪 hP_pos]; norm_num
    rw [h2] at h1
    have h3 : (P : ℝ) ^ (75 / 100 : ℝ) * 2 ≤ (P : ℝ) ^ (75 / 100 : ℝ) * (P : ℝ) ^ (1 / 100 : ℝ) := by
      nlinarith only [𝒭 hP_pos (75 / 100 : ℝ), hP100]
    linarith only [h1, h3]
  have hL39 : (L : ℝ) ^ (39 / 40 : ℝ) ≤ 2 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by
    have h1 : (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by
      calc (L : ℝ) ^ (39 / 40 : ℝ) = (L : ℝ) ^ (1 + -(1 / 40 : ℝ)) := by norm_num
        _ = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := 𝒪 hL_pos _ _
        _ = (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ)) := by rw [𝒿]
    have h2 : (L : ℝ) ^ (-(1 / 40 : ℝ)) ≤ (P : ℝ) ^ (-(15 / 1000 : ℝ)) := by
      calc (L : ℝ) ^ (-(1 / 40 : ℝ)) ≤ ((P : ℝ) ^ (75 / 100 : ℝ)) ^ (-(1 / 40 : ℝ)) := 𝓓 (𝒭 hP_pos _) hL_ge_P75 (by norm_num)
        _ = (P : ℝ) ^ (-(75 / 4000 : ℝ)) := by rw [← 𝒹 hP_pos.le]; congr 1; norm_num
        _ ≤ (P : ℝ) ^ (-(15 / 1000 : ℝ)) := 𝒤 hP_ge1 (by norm_num)
    have hPeq : (P : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ)) = (P : ℝ) ^ (985 / 1000 : ℝ) := by
      calc (P : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ))
          = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ)) := by rw [𝒿]
        _ = (P : ℝ) ^ (1 + -(15 / 1000 : ℝ)) := (𝒪 hP_pos _ _).symm
        _ = (P : ℝ) ^ (985 / 1000 : ℝ) := by norm_num
    rw [h1]
    calc (L : ℝ) * (L : ℝ) ^ (-(1 / 40 : ℝ))
        ≤ (2 * (P : ℝ) / (t : ℝ)) * (P : ℝ) ^ (-(15 / 1000 : ℝ)) :=
          mul_le_mul hL_le h2 (𝒨 hL_pos.le _) (by positivity)
      _ = 2 * ((P : ℝ) * (P : ℝ) ^ (-(15 / 1000 : ℝ))) / (t : ℝ) := by ring
      _ = 2 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by rw [hPeq]
  calc ‖∑ m ∈ 𝒝 L w, e ((Y / (t : ℝ)) / (m : ℝ))‖
      ≤ C0 * (L : ℝ) ^ (39 / 40 : ℝ) := huv
    _ ≤ C0 * (2 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ)) := mul_le_mul_of_nonneg_left hL39 hC0.le
    _ = 2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ) := by ring

private lemma vaughan_dyadic_bilinear {C0 : ℝ} {P A B U Q : ℕ} {Y : ℝ}
    (hC0 : 0 < C0) (hPnat : 1000000 ≤ P) (hPA : P ≤ A) (hAB : A ≤ B) (hBP : B ≤ 2 * P)
    (hU1 : 1 ≤ U) (hU_ge : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (U : ℝ))
    (hQ_le_2P : Q ≤ 2 * P) (hQ_le_r : (Q : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ))
    (hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y) (hYhi : Y ≤ (P : ℝ) ^ (305 / 100 : ℝ))
    (hbilP : ∀ A B M : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
      (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) →
      ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
      ∀ α β : ℕ → ℝ, ∀ Bα Bβ : ℝ, 0 ≤ Bα → 0 ≤ Bβ →
      (∀ m ∈ 𝒝 M (2 * M), |α m| ≤ Bα) →
      (∀ r ∈ 𝒝 (A / (2 * M)) (B / M), |β r| ≤ Bβ) →
      ‖∑ m ∈ 𝒝 M (2 * M), ∑ r ∈ 𝒝 (A / m) (B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
        8 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ))
    (α β : ℕ → ℝ) (Bα Bβ : ℝ) (hBα : 0 ≤ Bα) (hBβ : 0 ≤ Bβ)
    (hα : ∀ m, U < m → m ≤ Q → |α m| ≤ Bα)
    (hβ : ∀ r, 1 ≤ r → r ≤ 2 * P → |β r| ≤ Bβ) :
    ‖∑ m ∈ 𝒝 U Q, ∑ r ∈ 𝒝 (A / m) (B / m),
      ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
      16 * 𝒰 (6 + C0) * Bα * Bβ * (𝒞 (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) := by
  let α' : ℕ → ℝ := fun m => if m ≤ Q then α m else 0
  set J : ℕ := Nat.log 2 (2 * P) + 1
  have hQ_lt : Q < U * 2 ^ J := by
    have h1 : 2 * P < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) (2 * P)
    have h3 : 2 ^ J ≤ U * 2 ^ J := 𝕐 _ (by omega)
    omega
  let Jset := (𝒡 J).filter (fun j => U * 2 ^ j ≤ Q)
  have hcover : 𝒝 U Q ⊆ Jset.biUnion (fun j => 𝒝 (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
    intro m hm
    rw [𝒩] at hm
    rw [𝔤]
    let S_j := (𝒡 (J + 1)).filter (fun j => U * 2 ^ j < m)
    have hSne : S_j.Nonempty := ⟨0, 𝒜.mpr ⟨𝒬.mpr (by omega), by simpa using hm.1⟩⟩
    let j := S_j.max' hSne
    have hj_mem : j ∈ S_j := 𝔗 _ hSne
    simp only [S_j, 𝒜, 𝒬] at hj_mem
    have hj_ltJ : j < J := by
      by_contra hge
      have hjeq : j = J := by omega
      rw [hjeq] at hj_mem; omega
    have hm_le : m ≤ 2 * (U * 2 ^ j) := by
      by_contra hgt
      have hmem1 : j + 1 ∈ S_j := 𝒜.mpr
        ⟨𝒬.mpr (by omega), by rw [pow_succ]; linarith⟩
      have := 𝔝 S_j (j + 1) hmem1
      omega
    exact ⟨j, 𝒜.mpr ⟨𝒬.mpr hj_ltJ, by omega⟩,
      𝒩.mpr ⟨hj_mem.2, hm_le⟩⟩
  have hdisj : 𝕔 (Jset : Set ℕ) (fun j => 𝒝 (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
    intro j1 _ j2 _ hne
    dsimp only [𝕛]
    rw [𝓹]
    intro m hm1 hm2
    simp only [𝒩] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : 2 * (U * 2 ^ j1) ≤ U * 2 ^ j2 := by
        have hpw : 2 ^ (j1 + 1) ≤ 2 ^ j2 := 𝓭 (by norm_num) hlt
        rw [pow_succ] at hpw; nlinarith only [hpw]
      omega
    · have h2le : 2 * (U * 2 ^ j2) ≤ U * 2 ^ j1 := by
        have hpw : 2 ^ (j2 + 1) ≤ 2 ^ j1 := 𝓭 (by norm_num) hgt
        rw [pow_succ] at hpw; nlinarith only [hpw]
      omega
  have hsum_eq : ∑ m ∈ 𝒝 U Q, ∑ r ∈ 𝒝 (A / m) (B / m),
        ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
      ∑ j ∈ Jset, ∑ m ∈ 𝒝 (U * 2 ^ j) (2 * (U * 2 ^ j)),
        ∑ r ∈ 𝒝 (A / m) (B / m),
          ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) := by
    rw [← 𝖕 hdisj]
    have hsub_eq : ∑ m ∈ 𝒝 U Q, ∑ r ∈ 𝒝 (A / m) (B / m),
          ((α m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) =
        ∑ m ∈ 𝒝 U Q, ∑ r ∈ 𝒝 (A / m) (B / m),
          ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ)) := 𝒢 rfl fun m hm => by
        have hle : m ≤ Q := (𝒩.mp hm).2
        refine 𝒢 rfl fun r _ => by dsimp [α']; rw [if_pos hle]
    rw [hsub_eq]
    refine 𝔩 hcover ?_
    intro m hm hmnot
    rw [𝔤] at hm
    rcases hm with ⟨j, _, hmj⟩
    rw [𝒩] at hmj
    have hgtU : U < m := lt_of_le_of_lt (𝓴 U (by positivity)) hmj.1
    have hgtQ : ¬ m ≤ Q := fun hle => hmnot (𝒩.mpr ⟨hgtU, hle⟩)
    refine 𝔁 fun r _ => by dsimp [α']; rw [if_neg hgtQ]; simp
  rw [hsum_eq]
  have hJcard : (Jset.card : ℝ) ≤ 2 * (𝒞 (2 * (P : ℝ)) + 1) := by
    have hc1 : Jset.card ≤ J := le_trans (𝓆 (𝓫 _ _)) (by simp)
    have hlog2 : (Nat.log 2 (2 * P) : ℝ) ≤ 2 * 𝒞 (2 * (P : ℝ)) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 (2 * P)) ≤ (2 * (P : ℝ)) := by
        exact_mod_cast 𝕙 2 (by omega : 2 * P ≠ 0)
      have hlg := 𝓅 (by positivity) h2pow
      rw [𝕆] at hlg
      have hl2 : (1 / 2 : ℝ) < 𝒞 2 := by linarith only [𝔐]
      nlinarith only [hlg, hl2, 𝒾 (α := ℝ) (Nat.log 2 (2 * P))]
    have hc2 : (Jset.card : ℝ) ≤ (Nat.log 2 (2 * P) : ℝ) + 1 := by exact_mod_cast hc1
    linarith only [hc2, hlog2]
  have hblk : ∀ j ∈ Jset,
      ‖∑ m ∈ 𝒝 (U * 2 ^ j) (2 * (U * 2 ^ j)),
        ∑ r ∈ 𝒝 (A / m) (B / m),
          ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ ≤
        8 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ) := by
    intro j hj
    simp only [Jset, 𝒜, 𝒬] at hj
    set M := U * 2 ^ j
    have hMlo : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (M : ℝ) :=
      le_trans hU_ge (by exact_mod_cast 𝓴 U (by positivity))
    have hMhi : (M : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) := le_trans (by exact_mod_cast hj.2) hQ_le_r
    refine hbilP A B M hPA hAB hBP hMlo hMhi Y hYlo hYhi α' β Bα Bβ hBα hBβ ?_ ?_
    · intro m hm
      rw [𝒩] at hm
      dsimp [α']
      split_ifs with hle
      · exact hα m (lt_of_le_of_lt (𝓴 U (by positivity)) hm.1) hle
      · simp [hBα]
    · intro r hr
      rw [𝒩] at hr
      exact hβ r (𝕥 (Nat.lt_of_le_of_lt (Nat.zero_le _) hr.1))
        (le_trans hr.2 (le_trans (𝔹 B M) hBP))
  calc ‖∑ j ∈ Jset, ∑ m ∈ 𝒝 (U * 2 ^ j) (2 * (U * 2 ^ j)),
          ∑ r ∈ 𝒝 (A / m) (B / m),
            ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖
      ≤ ∑ j ∈ Jset, ‖∑ m ∈ 𝒝 (U * 2 ^ j) (2 * (U * 2 ^ j)),
          ∑ r ∈ 𝒝 (A / m) (B / m),
            ((α' m * β r : ℝ) : ℂ) * e (Y / ((m * r : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Jset, (8 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) := 𝒳 hblk
    _ = (Jset.card : ℝ) * (8 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) := by simp
    _ ≤ (2 * (𝒞 (2 * (P : ℝ)) + 1)) * (8 * 𝒰 (6 + C0) * Bα * Bβ * (P : ℝ) ^ (199 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_right hJcard (by positivity)
    _ = 16 * 𝒰 (6 + C0) * Bα * Bβ * (𝒞 (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) := by ring

private lemma vaughan_typeII_split {P A B U Q : ℕ} {Y : ℝ}
    (hBP : B ≤ 2 * P) (hQ : Q = 𝔎 (2 * P)) (hU1 : 1 ≤ U) (_hUQ : U < Q) :
    ∑ n ∈ 𝒝 A B,
      ∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
    (∑ a ∈ 𝒝 U Q, ∑ b ∈ 𝒝 (A / a) (B / a),
      ((vaughanF U a * (if U < b then Λ b else 0) : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ))) +
    (∑ b ∈ 𝒝 U Q, ∑ a ∈ 𝒝 (A / b) (B / b),
      ((Λ b * (if Q < a then vaughanF U a else 0) : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ))) := by
  have h1 : ∀ n ∈ 𝒝 A B,
      ∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)) =
      (∑ a ∈ 𝒝 U Q, if a ∣ n ∧ U < n / a then
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)) else 0) +
      (∑ b ∈ 𝒝 U Q, if b ∣ n ∧ Q < n / b then
        ((Λ b * vaughanF U (n / b) : ℝ) : ℂ) * e (Y / (n : ℝ)) else 0) := by
    intro n hn
    rw [𝒩] at hn
    rw [← 𝒯 _ (fun a => a ≤ Q)]
    congr 1
    · rw [𝓃, 𝒴, add_zero]
      refine 𝒢 ?_ fun _ _ => rfl
      ext a; simp only [𝒜, 𝒧, 𝒩]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, hdvd, hU'⟩, haQ⟩; exact ⟨⟨by omega, haQ⟩, hdvd, hU'⟩
      · rintro ⟨⟨ha1, haQ⟩, hdvd, hU'⟩
        exact ⟨⟨⟨by omega, 𝓏 (by omega) hdvd⟩, hdvd, hU'⟩, haQ⟩
    · rw [𝓃, 𝒴, add_zero]
      refine 𝓗 (fun a => n / a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [𝒜, 𝒧, 𝒩] at ha ⊢
        have haQ : Q < a := by omega
        have hleQ : n / a ≤ Q := by
          by_contra hgt
          have h1' : Q + 1 ≤ a := haQ
          have h2' : Q + 1 ≤ n / a := by omega
          have h3' : (Q + 1) * (Q + 1) ≤ a * (n / a) := 𝕀 h1' h2'
          rw [𝒱 ha.1.2.1] at h3'
          have h4' : 2 * P < (Q + 1) * (Q + 1) := hQ ▸ Nat.lt_succ_sqrt (2 * P)
          omega
        have hdvd_b : n / a ∣ n := 𝕡 ha.1.2.1
        have hdiv_b : n / (n / a) = a := 𝔖 ha.1.2.1 (by omega)
        exact ⟨⟨ha.1.2.2, hleQ⟩, hdvd_b, by rw [hdiv_b]; exact haQ⟩
      · intro a1 ha1 a2 ha2 heq
        simp only [𝒲, 𝒜] at ha1 ha2
        dsimp only at heq
        have h1' := 𝒱 ha1.1.2.1
        have h2' := 𝒱 ha2.1.2.1
        rw [heq] at h1'
        have hpos : 0 < n / a2 := by omega
        exact 𝓽 hpos (h1'.trans h2'.symm)
      · intro b hb
        simp only [𝒲, 𝒜, 𝒩] at hb
        refine ⟨n / b, ?_, 𝔖 hb.2.1 (by omega)⟩
        simp only [𝒲, 𝒜, 𝒧]
        have ha_dvd : n / b ∣ n := 𝕡 hb.2.1
        have hdiv_a : n / (n / b) = b := 𝔖 hb.2.1 (by omega)
        exact ⟨⟨⟨by omega, 𝔹 n b⟩, ha_dvd, by rw [hdiv_a]; exact hb.1.1⟩, by omega⟩
      · intro a ha
        simp only [𝒜] at ha
        rw [𝔖 ha.1.2.1 (by omega), mul_comm (vaughanF U a)]
  rw [𝒢 rfl h1, 𝓌, 𝓁]
  conv_lhs => arg 2; rw [𝓁]
  congr 1
  · refine 𝒢 rfl fun a ha => ?_
    rw [𝒩] at ha
    rw [𝓃, 𝒴, add_zero]
    have hfilt_b : ∑ b ∈ 𝒝 (A / a) (B / a),
          ((vaughanF U a * (if U < b then Λ b else 0) : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ)) =
        ∑ b ∈ (𝒝 (A / a) (B / a)).filter (fun b => U < b),
          ((vaughanF U a * Λ b : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ)) := by
      rw [𝓑]
      refine 𝒢 rfl fun b _ => by split_ifs <;> simp
    rw [hfilt_b]
    refine 𝓗 (fun n => n / a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [𝒜, 𝒩] at hn ⊢
      have hmul := 𝒱 hn.2.1
      have hdiv := 𝓒 A a
      exact ⟨⟨by nlinarith only [hmul, hdiv, hn.1.1], 𝓮 hn.1.2⟩, hn.2.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [𝒲, 𝒜] at hn1 hn2
      dsimp only at heq
      rw [← 𝒱 hn1.2.1, ← 𝒱 hn2.2.1, heq]
    · intro b hb
      simp only [𝒲, 𝒜, 𝒩] at hb
      refine ⟨a * b, ?_, 𝓀 b (by omega)⟩
      simp only [𝒲, 𝒜, 𝒩]
      have hlo : A < a * b := by
        have hlt := 𝓖 A (show 0 < a by omega)
        have hle : A / a + 1 ≤ b := hb.1.1
        nlinarith only [hlt, hle]
      have hhi : a * b ≤ B := by
        have hle := 𝓒 B a
        nlinarith only [hle, hb.1.2]
      exact ⟨⟨hlo, hhi⟩, ⟨b, rfl⟩, by rw [𝓀 b (by omega)]; exact hb.2⟩
    · intro n hn
      simp only [𝒜] at hn
      rw [𝒱 hn.2.1]
  · refine 𝒢 rfl fun b hb => ?_
    rw [𝒩] at hb
    rw [𝓃, 𝒴, add_zero]
    have hfilt_a : ∑ a ∈ 𝒝 (A / b) (B / b),
          ((Λ b * (if Q < a then vaughanF U a else 0) : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ)) =
        ∑ a ∈ (𝒝 (A / b) (B / b)).filter (fun a => Q < a),
          ((Λ b * vaughanF U a : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ)) := by
      rw [𝓑]
      refine 𝒢 rfl fun a _ => by split_ifs <;> simp
    rw [hfilt_a]
    refine 𝓗 (fun n => n / b) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [𝒜, 𝒩] at hn ⊢
      have hmul := 𝒱 hn.2.1
      have hdiv := 𝓒 A b
      exact ⟨⟨by nlinarith only [hmul, hdiv, hn.1.1], 𝓮 hn.1.2⟩, hn.2.2⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [𝒲, 𝒜] at hn1 hn2
      dsimp only at heq
      rw [← 𝒱 hn1.2.1, ← 𝒱 hn2.2.1, heq]
    · intro a ha
      simp only [𝒲, 𝒜, 𝒩] at ha
      refine ⟨b * a, ?_, 𝓀 a (by omega)⟩
      simp only [𝒲, 𝒜, 𝒩]
      have hlo : A < b * a := by
        have hlt := 𝓖 A (show 0 < b by omega)
        have hle : A / b + 1 ≤ a := ha.1.1
        nlinarith only [hlt, hle]
      have hhi : b * a ≤ B := by
        have hle := 𝓒 B b
        nlinarith only [hle, ha.1.2]
      exact ⟨⟨hlo, hhi⟩, ⟨a, rfl⟩, by rw [𝓀 a (by omega)]; exact ha.2⟩
    · intro n hn
      simp only [𝒜] at hn
      rw [𝒱 hn.2.1]

private lemma prime_exp_sum_bound :
    ∀ᶠ P : ℕ in atTop, ∀ A B : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
      ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
        ‖∑ p ∈ (𝒝 A B).filter 𝓍, (𝒞 p : ℂ) * e (Y / p)‖ ≤
          2 * (P : ℝ) ^ (499 / 500 : ℝ) := by
  obtain ⟨C0, hC0, hU_exp⟩ := inv_exp_sum_universal
  obtain ⟨Cdiv, hCdiv, hdiv_bd⟩ := divisors_card_bound
  have hbil := bilinear_block_bound hC0 hU_exp
  have hlog_small : ∀ᶠ P : ℕ in atTop, 𝒞 (2 * (P : ℝ)) + 1 ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by
    have hlo := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2000 by norm_num)).comp_tendsto
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (show (0 : ℝ) < 2 by norm_num))).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have hpow : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 2000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlo, hpow.eventually (eventually_ge_atTop (4 : ℝ)), eventually_ge_atTop (10 : ℕ)] with P hlg hp4 hP10
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
    simp only [𝔸, 𝓚] at hlg
    rw [abs_of_nonneg (𝓇 (by linarith only [hP1])), abs_of_pos (𝒭 (by positivity) _)] at hlg
    have h2p : (2 * (P : ℝ)) ^ (1 / 2000 : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [𝓋 (by norm_num) hPpos.le]
      have h2 : (2 : ℝ) ^ (1 / 2000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒤 (by norm_num) (by norm_num)
          _ = 2 := 𝒿 2
      exact mul_le_mul_of_nonneg_right h2 (𝒨 hPpos.le _)
    linarith only [hlg, hp4, h2p]
  let Kconst : ℝ := 1000 * (C0 + 1) * (Cdiv + 1) * (𝒰 (6 + C0) + 1)
  have hP_const : ∀ᶠ P : ℕ in atTop, Kconst ≤ (P : ℝ) ^ (1 / 1000 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 1000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop Kconst)
  have hP_big : ∀ᶠ P : ℕ in atTop, (1000000 : ℝ) ≤ (P : ℝ) ^ (1 / 100 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (1000000 : ℝ))
  filter_upwards [hbil, hlog_small, hP_const, hP_big, eventually_ge_atTop (1000000 : ℕ)] with
    P hbilP hlogP hPK hP100 hPnat A B hPA hAB hBP Y hYlo hYhi
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hlog2P_nn : 0 ≤ 𝒞 (2 * (P : ℝ)) := 𝓇 (by linarith only [hP_ge1])
  have hLambda_bound : ‖∑ n ∈ 𝒝 A B, (Λ n : ℂ) * e (Y / (n : ℝ))‖ ≤ (P : ℝ) ^ (499 / 500 : ℝ) := by
    set U : ℕ := 𝔣 ((P : ℝ) ^ (12 / 100 : ℝ))
    have hU_le : (U : ℝ) ≤ (P : ℝ) ^ (12 / 100 : ℝ) := 𝔲 (𝒨 hP_pos.le _)
    have hU_ge : (P : ℝ) ^ (11 / 100 : ℝ) ≤ (U : ℝ) := by
      have h1 : (P : ℝ) ^ (12 / 100 : ℝ) - 1 < (U : ℝ) := 𝔟 _
      have h2 : (P : ℝ) ^ (12 / 100 : ℝ) = (P : ℝ) ^ (11 / 100 : ℝ) * (P : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← 𝒪 hP_pos]; norm_num
      have h3 : (1 : ℝ) ≤ (P : ℝ) ^ (11 / 100 : ℝ) := 𝓙 hP_ge1 (by norm_num)
      rw [h2] at h1; nlinarith only [h1, h3, hP100]
    have hU1 : 1 ≤ U := by
      have : (1 : ℝ) ≤ (U : ℝ) := le_trans (𝓙 hP_ge1 (by norm_num)) hU_ge
      exact_mod_cast this
    have hU_lt_P : U < P := by
      have hPgt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
      have h1 : (P : ℝ) ^ (12 / 100 : ℝ) < (P : ℝ) ^ (1 : ℝ) := 𝔉 hPgt1 (by norm_num)
      rw [𝒿] at h1
      have : (U : ℝ) < (P : ℝ) := lt_of_le_of_lt hU_le h1
      exact_mod_cast this
    have hU2_le : ((U * U : ℕ) : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ) := by
      push_cast
      have hsq : ((P : ℝ) ^ (12 / 100 : ℝ)) ^ 2 = (P : ℝ) ^ (24 / 100 : ℝ) := by
        rw [← 𝒶 _ 2, ← 𝒹 hP_pos.le]; norm_num
      nlinarith only [hU_le, hsq, 𝒨 hP_pos.le (12 / 100 : ℝ), 𝒾 (α := ℝ) U]
    have hv_sum := vaughan_decomp_sum (A := A) (B := B) (Y := Y) hU1 (by omega)
    have hT1 : ‖∑ d ∈ 𝒣 1 U, (𝒦 d : ℂ) *
        ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ ≤
        (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
      have hterm1 : ∀ d ∈ 𝒣 1 U,
          ‖(𝒦 d : ℂ) *
            ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ ≤
            4 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) := by
        intro d hd
        rw [𝒧] at hd
        have hmu : ‖(𝒦 d : ℂ)‖ ≤ 1 := by
          rw [𝖅]
          exact_mod_cast (𝓳 (n := d))
        have hAd1 : 1 ≤ A / d := 𝔔 (by omega) (by omega)
        have hAdBd : A / d ≤ B / d := 𝓮 hAB
        have hd_le : (d : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ) :=
          le_trans (by exact_mod_cast le_trans hd.2 (𝓴 U (by omega))) hU2_le
        have habel := norm_sum_log_mul_le hAd1 hAdBd (by positivity)
          (fun w hw => vaughan_typeI_inner_bound hC0 hU_exp hP_ge1 hP100 hPA hAB hBP hYlo hYhi hd.1 hd_le hw)
        have hlogBd : 𝒞 ((B / d : ℕ) : ℝ) ≤ 𝒞 (2 * (P : ℝ)) := by
          apply 𝓅 (by exact_mod_cast (show 0 < B / d by omega))
          have : B / d ≤ 2 * P := le_trans (𝔹 B d) hBP
          exact_mod_cast this
        rw [norm_mul]
        have h1 : ‖(𝒦 d : ℂ)‖ *
            ‖∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ ≤
            1 * (2 * 𝒞 ((B / d : ℕ) : ℝ) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ))) :=
          mul_le_mul hmu habel (norm_nonneg _) (by norm_num)
        have h2 : 2 * 𝒞 ((B / d : ℕ) : ℝ) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ)) ≤
            2 * 𝒞 (2 * (P : ℝ)) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hlogBd]) (by positivity)
        have h3 : 2 * 𝒞 (2 * (P : ℝ)) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (d : ℝ)) =
            4 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) := by ring
        linarith only [h1, h2, h3]
      have hharm : ∑ d ∈ 𝒣 1 U, (1 / (d : ℝ)) ≤ 𝒞 (2 * (P : ℝ)) + 1 := by
        have h1 := harmonic_le_log_add_one U hU1
        have h2 : 𝒞 (U : ℝ) ≤ 𝒞 (2 * (P : ℝ)) := 𝓅 (by exact_mod_cast hU1) (by exact_mod_cast (show U ≤ 2 * P by omega))
        linarith only [h1, h2]
      calc ‖∑ d ∈ 𝒣 1 U, (𝒦 d : ℂ) *
              ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖
          ≤ ∑ d ∈ 𝒣 1 U, ‖(𝒦 d : ℂ) *
              ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ 𝒣 1 U, (4 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ))) := 𝒳 hterm1
        _ = (4 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ)) * ∑ d ∈ 𝒣 1 U, (1 / (d : ℝ)) := by
            rw [← 𝒸]
        _ ≤ (4 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ) := by
            have ha : 𝒞 (2 * (P : ℝ)) ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by linarith only [hlogP]
            have h1 : 4 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) ≤
                4 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) := by
              have hnn : 0 ≤ 4 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) := by positivity
              nlinarith only [ha, hnn]
            exact mul_le_mul h1 (le_trans hharm hlogP) (𝓷 fun _ _ => by positivity) (by positivity)
        _ = 4 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by
            have heq : (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ) =
                (P : ℝ) ^ (986 / 1000 : ℝ) := by
              rw [← 𝒪 hP_pos, ← 𝒪 hP_pos]; norm_num
            calc (4 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ)
                = 4 * C0 * ((P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ)) := by ring
              _ = 4 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by rw [heq]
        _ ≤ (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
            have h4C : 12 * C0 ≤ (P : ℝ) ^ (12 / 1000 : ℝ) := by
              have hK1 : 12 * C0 ≤ Kconst := by
                dsimp [Kconst]
                have h1 : 1 ≤ Cdiv + 1 := by linarith only [hCdiv]
                have h2 : 1 ≤ 𝒰 (6 + C0) + 1 := by linarith only [𝓱 (6 + C0)]
                have h3 : 1 ≤ (Cdiv + 1) * (𝒰 (6 + C0) + 1) := by nlinarith only [h1, h2]
                nlinarith only [h3, hC0]
              have hP12 : (P : ℝ) ^ (1 / 1000 : ℝ) ≤ (P : ℝ) ^ (12 / 1000 : ℝ) := 𝒤 hP_ge1 (by norm_num)
              linarith only [hK1, hPK, hP12]
            have hsplit : (P : ℝ) ^ (499 / 500 : ℝ) = (P : ℝ) ^ (986 / 1000 : ℝ) * (P : ℝ) ^ (12 / 1000 : ℝ) := by
              rw [← 𝒪 hP_pos]; norm_num
            rw [hsplit]
            nlinarith only [h4C, 𝒨 hP_pos.le (986 / 1000 : ℝ)]
    have hT2 : ‖∑ t ∈ 𝒣 1 (U * U), (vaughanC U U t : ℂ) *
        ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖ ≤
        (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
      have hterm2 : ∀ t ∈ 𝒣 1 (U * U),
          ‖(vaughanC U U t : ℂ) * ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖ ≤
            2 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (t : ℝ)) := by
        intro t ht
        rw [𝒧] at ht
        have ht_le : (t : ℝ) ≤ (P : ℝ) ^ (24 / 100 : ℝ) := le_trans (by exact_mod_cast ht.2) hU2_le
        have hct : ‖(vaughanC U U t : ℂ)‖ ≤ 𝒞 (2 * (P : ℝ)) := by
          rw [𝓪, 𝓚]
          have h1 := abs_vaughanC_le U U t
          have ht_le2P : (t : ℝ) ≤ 2 * (P : ℝ) := by
            have h24 : (P : ℝ) ^ (24 / 100 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) := 𝒤 hP_ge1 (by norm_num)
            rw [𝒿] at h24
            linarith only [ht_le, h24, hP_pos]
          have h2 : 𝒞 (t : ℝ) ≤ 𝒞 (2 * (P : ℝ)) := 𝓅 (by exact_mod_cast ht.1) ht_le2P
          linarith only [h1, h2]
        have hinner := vaughan_typeI_inner_bound hC0 hU_exp hP_ge1 hP100 hPA hAB hBP hYlo hYhi ht.1 ht_le
          (𝒧.mpr ⟨𝓮 hAB, le_refl _⟩)
        rw [norm_mul]
        have h1 := mul_le_mul hct hinner (norm_nonneg _) hlog2P_nn
        have h2 : 𝒞 (2 * (P : ℝ)) * (2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) / (t : ℝ)) =
            2 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (t : ℝ)) := by ring
        linarith only [h1, h2]
      have hharm : ∑ t ∈ 𝒣 1 (U * U), (1 / (t : ℝ)) ≤ 𝒞 (2 * (P : ℝ)) + 1 := by
        have hU2_pos : 1 ≤ U * U := Nat.mul_pos hU1 hU1
        have h1 := harmonic_le_log_add_one (U * U) hU2_pos
        have hU2_le2P : ((U * U : ℕ) : ℝ) ≤ 2 * (P : ℝ) := by
          have h24 : (P : ℝ) ^ (24 / 100 : ℝ) ≤ (P : ℝ) ^ (1 : ℝ) := 𝒤 hP_ge1 (by norm_num)
          rw [𝒿] at h24; linarith only [hU2_le, h24, hP_pos]
        have h2 : 𝒞 ((U * U : ℕ) : ℝ) ≤ 𝒞 (2 * (P : ℝ)) := 𝓅 (by exact_mod_cast hU2_pos) hU2_le2P
        linarith only [h1, h2]
      calc ‖∑ t ∈ 𝒣 1 (U * U), (vaughanC U U t : ℂ) *
              ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖
          ≤ ∑ t ∈ 𝒣 1 (U * U), ‖(vaughanC U U t : ℂ) *
              ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ t ∈ 𝒣 1 (U * U), (2 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) * (1 / (t : ℝ))) := 𝒳 hterm2
        _ = (2 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ)) * ∑ t ∈ 𝒣 1 (U * U), (1 / (t : ℝ)) := by
            rw [← 𝒸]
        _ ≤ (2 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ) := by
            have ha : 𝒞 (2 * (P : ℝ)) ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by linarith only [hlogP]
            have h1 : 2 * C0 * 𝒞 (2 * (P : ℝ)) * (P : ℝ) ^ (985 / 1000 : ℝ) ≤
                2 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) := by
              have hnn : 0 ≤ 2 * C0 * (P : ℝ) ^ (985 / 1000 : ℝ) := by positivity
              nlinarith only [ha, hnn]
            exact mul_le_mul h1 (le_trans hharm hlogP) (𝓷 fun _ _ => by positivity) (by positivity)
        _ = 2 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by
            have heq : (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ) =
                (P : ℝ) ^ (986 / 1000 : ℝ) := by
              rw [← 𝒪 hP_pos, ← 𝒪 hP_pos]; norm_num
            calc (2 * C0 * (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 2000 : ℝ)
                = 2 * C0 * ((P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (985 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ)) := by ring
              _ = 2 * C0 * (P : ℝ) ^ (986 / 1000 : ℝ) := by rw [heq]
        _ ≤ (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
            have h6C : 6 * C0 ≤ (P : ℝ) ^ (12 / 1000 : ℝ) := by
              have hK1 : 6 * C0 ≤ Kconst := by
                dsimp [Kconst]
                have h1 : 1 ≤ Cdiv + 1 := by linarith only [hCdiv]
                have h2 : 1 ≤ 𝒰 (6 + C0) + 1 := by linarith only [𝓱 (6 + C0)]
                have h3 : 1 ≤ (Cdiv + 1) * (𝒰 (6 + C0) + 1) := by nlinarith only [h1, h2]
                nlinarith only [h3, hC0]
              have hP12 : (P : ℝ) ^ (1 / 1000 : ℝ) ≤ (P : ℝ) ^ (12 / 1000 : ℝ) := 𝒤 hP_ge1 (by norm_num)
              linarith only [hK1, hPK, hP12]
            have hsplit : (P : ℝ) ^ (499 / 500 : ℝ) = (P : ℝ) ^ (986 / 1000 : ℝ) * (P : ℝ) ^ (12 / 1000 : ℝ) := by
              rw [← 𝒪 hP_pos]; norm_num
            rw [hsplit]
            nlinarith only [h6C, 𝒨 hP_pos.le (986 / 1000 : ℝ)]
    have hT3 : ‖∑ n ∈ 𝒝 A B, ∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
        ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ))‖ ≤
        (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
      set Q : ℕ := 𝔎 (2 * P)
      have hQ_sq_le : Q * Q ≤ 2 * P := 𝕸 (2 * P)
      have hQ_le_r : (Q : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (Q : ℝ) ^ 2 ≤ 2 * (P : ℝ) := by rw [sq]; exact_mod_cast hQ_sq_le
        have h2 : (2 * (P : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (P : ℝ) := by
          rw [mul_pow, ← 𝒶 ((P : ℝ) ^ (1 / 2 : ℝ)) 2, ← 𝒹 hP_pos.le]; norm_num
        nlinarith only [h1, h2, hP_pos, 𝒾 (α := ℝ) Q, 𝒨 hP_pos.le (1 / 2 : ℝ)]
      have hU_lt_Q : U < Q := by
        have hPgt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
        have h2 : (P : ℝ) ^ (24 / 100 : ℝ) < (P : ℝ) := by
          have hlt := 𝔉 hPgt1 (show (24 / 100 : ℝ) < 1 by norm_num)
          rwa [𝒿] at hlt
        have h3 : (U + 1) * (U + 1) ≤ 2 * P := by
          have hU2 : U * U < P := by exact_mod_cast lt_of_le_of_lt hU2_le h2
          nlinarith only [hU2, hU_lt_P]
        have h4 : U + 1 ≤ Q := 𝕹.mpr h3
        omega
      rw [vaughan_typeII_split hBP rfl hU1 hU_lt_Q]
      set Bf : ℝ := 2 * Cdiv * (P : ℝ) ^ (1 / 1000 : ℝ)
      set Bl : ℝ := 𝒞 (2 * (P : ℝ))
      have hBf_nn : 0 ≤ Bf := by positivity
      have hvf_le : ∀ n, 1 ≤ n → n ≤ 2 * P → |vaughanF U n| ≤ Bf := by
        intro n hn1 hn2P
        have h1 := abs_vaughanF_le U n
        have h2 := hdiv_bd n hn1
        have h3 : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 * (P : ℝ) ^ (1 / 1000 : ℝ) := by
          calc (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 * (P : ℝ)) ^ (1 / 1000 : ℝ) := 𝒵 (𝒾 n) (by exact_mod_cast hn2P) (by norm_num)
            _ = (2 : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) := 𝓋 (by norm_num) hP_pos.le
            _ ≤ 2 * (P : ℝ) ^ (1 / 1000 : ℝ) := by
                have h2le : (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 := by
                  calc (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝒤 (by norm_num) (by norm_num)
                    _ = 2 := 𝒿 2
                exact mul_le_mul_of_nonneg_right h2le (𝒨 hP_pos.le _)
        have h4 : Cdiv * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ Bf := by
          dsimp [Bf]; nlinarith only [hCdiv, h3]
        linarith only [h1, h2, h4]
      have hLam_le : ∀ n, 1 ≤ n → n ≤ 2 * P → |Λ n| ≤ Bl := by
        intro n hn1 hn2P
        rw [abs_of_nonneg 𝒽]
        exact le_trans 𝓲
          (𝓅 (by exact_mod_cast hn1) (by exact_mod_cast hn2P))
      have hQ_le_2P : Q ≤ 2 * P := Nat.sqrt_le_self (2 * P)
      have hpart1 := vaughan_dyadic_bilinear hC0 hPnat hPA hAB hBP hU1 hU_ge hQ_le_2P hQ_le_r hYlo hYhi hbilP
        (vaughanF U) (fun b => if U < b then Λ b else 0) Bf Bl hBf_nn hlog2P_nn
        (fun m hm1 hm2 => hvf_le m (by omega) (le_trans hm2 hQ_le_2P))
        (fun r hr1 hr2 => by
          split_ifs
          · exact hLam_le r hr1 hr2
          · simp [hlog2P_nn])
      have hpart2 := vaughan_dyadic_bilinear hC0 hPnat hPA hAB hBP hU1 hU_ge hQ_le_2P hQ_le_r hYlo hYhi hbilP
        (fun b => Λ b) (fun a => if Q < a then vaughanF U a else 0) Bl Bf hlog2P_nn hBf_nn
        (fun m hm1 hm2 => hLam_le m (by omega) (le_trans hm2 hQ_le_2P))
        (fun r hr1 hr2 => by
          split_ifs
          · exact hvf_le r hr1 hr2
          · simp [hBf_nn])
      have htri := norm_add_le
        (∑ a ∈ 𝒝 U Q, ∑ b ∈ 𝒝 (A / a) (B / a),
          ((vaughanF U a * (if U < b then Λ b else 0) : ℝ) : ℂ) * e (Y / ((a * b : ℕ) : ℝ)))
        (∑ b ∈ 𝒝 U Q, ∑ a ∈ 𝒝 (A / b) (B / b),
          ((Λ b * (if Q < a then vaughanF U a else 0) : ℝ) : ℂ) * e (Y / ((b * a : ℕ) : ℝ)))
      have hsum_bd : 32 * 𝒰 (6 + C0) * Bf * Bl * (𝒞 (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) ≤
          (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
        have h1 : Bl * (𝒞 (2 * (P : ℝ)) + 1) ≤ (P : ℝ) ^ (1 / 1000 : ℝ) := by
          have ha : Bl ≤ (P : ℝ) ^ (1 / 2000 : ℝ) := by dsimp [Bl]; linarith only [hlogP]
          have hb : (P : ℝ) ^ (1 / 2000 : ℝ) * (P : ℝ) ^ (1 / 2000 : ℝ) = (P : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← 𝒪 hP_pos]; norm_num
          have hc := mul_le_mul ha hlogP (by linarith only [hlog2P_nn]) (𝒨 hP_pos.le _)
          linarith only [hc, hb]
        have hconst : 3 * (64 * 𝒰 (6 + C0) * Cdiv) ≤ Kconst := by
          dsimp [Kconst]
          have h1' : 1 ≤ C0 + 1 := by linarith only [hC0]
          have h2' : Cdiv ≤ Cdiv + 1 := by linarith
          have h3' : 𝒰 (6 + C0) ≤ 𝒰 (6 + C0) + 1 := by linarith
          have h4' : 𝒰 (6 + C0) * Cdiv ≤ (Cdiv + 1) * (𝒰 (6 + C0) + 1) := by
            nlinarith only [h2', h3', 𝓱 (6 + C0), hCdiv]
          have h5' : (Cdiv + 1) * (𝒰 (6 + C0) + 1) ≤
              (C0 + 1) * ((Cdiv + 1) * (𝒰 (6 + C0) + 1)) := by
            have hnn : 0 ≤ (Cdiv + 1) * (𝒰 (6 + C0) + 1) := by positivity
            nlinarith only [h1', hnn]
          have h6' : 1000 * (C0 + 1) * (Cdiv + 1) * (𝒰 (6 + C0) + 1) =
              1000 * ((C0 + 1) * ((Cdiv + 1) * (𝒰 (6 + C0) + 1))) := by ring
          nlinarith only [h4', h5', h6', 𝓱 (6 + C0), hCdiv]
        have hPpow : (P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) *
            (P : ℝ) ^ (199 / 200 : ℝ) = (P : ℝ) ^ (499 / 500 : ℝ) := by
          rw [← 𝒪 hP_pos, ← 𝒪 hP_pos, ← 𝒪 hP_pos]; norm_num
        have hstep1 : 32 * 𝒰 (6 + C0) * Bf * Bl * (𝒞 (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) =
            (64 * 𝒰 (6 + C0) * Cdiv) * (Bl * (𝒞 (2 * (P : ℝ)) + 1)) *
              ((P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (199 / 200 : ℝ)) := by dsimp [Bf]; ring
        rw [hstep1]
        have hstep2 : (64 * 𝒰 (6 + C0) * Cdiv) * (Bl * (𝒞 (2 * (P : ℝ)) + 1)) ≤
            ((1 / 3 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul (by linarith only [hconst, hPK]) h1 (by positivity) (by positivity)
        have hstep3 := mul_le_mul_of_nonneg_right hstep2
          (mul_nonneg (𝒨 hP_pos.le (1 / 1000 : ℝ)) (𝒨 hP_pos.le (199 / 200 : ℝ)))
        have hstep4 : ((1 / 3 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) *
            ((P : ℝ) ^ (1 / 1000 : ℝ) * (P : ℝ) ^ (199 / 200 : ℝ)) =
            (1 / 3 : ℝ) * (P : ℝ) ^ (499 / 500 : ℝ) := by
          rw [← hPpow]; ring
        linarith only [hstep3, hstep4]
      have hcomm : 16 * 𝒰 (6 + C0) * Bl * Bf * (𝒞 (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) =
          16 * 𝒰 (6 + C0) * Bf * Bl * (𝒞 (2 * (P : ℝ)) + 1) * (P : ℝ) ^ (199 / 200 : ℝ) := by ring
      linarith only [htri, hpart1, hpart2, hcomm, hsum_bd]
    rw [hv_sum]
    have htri1 := norm_sub_le
      ((∑ d ∈ 𝒣 1 U, (𝒦 d : ℂ) *
          ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ))) -
        (∑ t ∈ 𝒣 1 (U * U), (vaughanC U U t : ℂ) *
          ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ))))
      (∑ n ∈ 𝒝 A B, ∑ a ∈ (𝒣 (U + 1) n).filter (fun a => a ∣ n ∧ U < n / a),
          ((vaughanF U a * Λ (n / a) : ℝ) : ℂ) * e (Y / (n : ℝ)))
    have htri2 := norm_sub_le
      (∑ d ∈ 𝒣 1 U, (𝒦 d : ℂ) *
          ∑ m ∈ 𝒝 (A / d) (B / d), (𝒞 (m : ℝ) : ℂ) * e (Y / ((d * m : ℕ) : ℝ)))
      (∑ t ∈ 𝒣 1 (U * U), (vaughanC U U t : ℂ) *
          ∑ m ∈ 𝒝 (A / t) (B / t), e (Y / ((t * m : ℕ) : ℝ)))
    linarith only [htri1, htri2, hT1, hT2, hT3]
  have hprime_eq : ∑ p ∈ (𝒝 A B).filter 𝓍, (𝒞 p : ℂ) * e (Y / p) =
      (∑ n ∈ 𝒝 A B, (Λ n : ℂ) * e (Y / (n : ℝ))) -
      (∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))) := by
    have h1 := (𝒯 (𝒝 A B) 𝓍
      (fun n => (Λ n : ℂ) * e (Y / (n : ℝ)))).symm
    have h2 : ∑ p ∈ (𝒝 A B).filter 𝓍, (Λ p : ℂ) * e (Y / (p : ℝ)) =
        ∑ p ∈ (𝒝 A B).filter 𝓍, (𝒞 p : ℂ) * e (Y / (p : ℝ)) := 𝒢 rfl fun p hp => by
        rw [𝓩 (𝒜.mp hp).2]
    rw [← h2]
    exact eq_sub_of_add_eq h1.symm
  have hnonprime : ‖∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))‖ ≤
      (P : ℝ) ^ (499 / 500 : ℝ) := by
    have hsub : (𝒝 A B).filter (fun n => ¬ n.Prime) ⊆ (𝒣 1 (2 * P)).filter (fun n => ¬ n.Prime) := by
      intro n hn
      simp only [𝒜, 𝒩, 𝒧] at hn ⊢
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    have hst := (psi_sub_theta_le (2 * P) (by omega)).2
    have hsum_eq : ∑ n ∈ (𝒣 1 (2 * P)).filter (fun n => ¬ n.Prime), Λ n =
        psi (2 * P) - theta (2 * P) := by
      unfold psi theta
      have h1 := 𝒯 (𝒣 1 (2 * P)) 𝓍 (fun n => Λ n)
      have h2 : ∑ p ∈ (𝒣 1 (2 * P)).filter 𝓍, 𝒞 p =
          ∑ p ∈ (𝒣 1 (2 * P)).filter 𝓍, Λ p := 𝒢 rfl fun p hp =>
          (𝓩 (𝒜.mp hp).2).symm
      linarith only [h1, h2]
    have hbd1 : ‖∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))‖ ≤
        2 * 𝒰 (2 * (P : ℝ)) * (𝒞 (2 * (P : ℝ)) + 1) ^ 2 := by
      calc ‖∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ))‖
          ≤ ∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), ‖(Λ n : ℂ) * e (Y / (n : ℝ))‖ := norm_sum_le _ _
        _ = ∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), Λ n := 𝒢 rfl fun n _ => by
              rw [norm_mul, norm_e, mul_one, 𝓪, 𝓚,
                abs_of_nonneg 𝒽]
        _ ≤ ∑ n ∈ (𝒣 1 (2 * P)).filter (fun n => ¬ n.Prime), Λ n := 𝓈 hsub (fun _ _ _ => 𝒽)
        _ = psi (2 * P) - theta (2 * P) := hsum_eq
        _ ≤ 2 * 𝒰 ((2 * P : ℕ) : ℝ) * (𝒞 ((2 * P : ℕ) : ℝ) + 1) ^ 2 := hst
        _ = 2 * 𝒰 (2 * (P : ℝ)) * (𝒞 (2 * (P : ℝ)) + 1) ^ 2 := by push_cast; rfl
    have hsq2 : 2 * 𝒰 (2 * (P : ℝ)) ≤ 4 * (P : ℝ) ^ (1 / 2 : ℝ) := by
      rw [ď (by norm_num), 𝔒 (P : ℝ)]
      have hsq : 𝒰 2 ≤ 2 := by nlinarith only [𝕅 (by norm_num : (0 : ℝ) ≤ 2), 𝓱 2]
      nlinarith only [hsq, 𝒨 hP_pos.le (1 / 2 : ℝ)]
    have hlog2 : (𝒞 (2 * (P : ℝ)) + 1) ^ 2 ≤ (P : ℝ) ^ (1 / 1000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by linarith only [hlog2P_nn]) hlogP 2
      have h2 : ((P : ℝ) ^ (1 / 2000 : ℝ)) ^ 2 = (P : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← 𝒶 _ 2, ← 𝒹 hP_pos.le]; norm_num
      linarith only [h1, h2]
    have h4le : (4 : ℝ) ≤ (P : ℝ) ^ (497 / 1000 : ℝ) := by
      have hle := 𝒤 hP_ge1 (show (1 / 100 : ℝ) ≤ 497 / 1000 by norm_num)
      linarith only [hle, hP100]
    have hPsplit : (P : ℝ) ^ (499 / 500 : ℝ) =
        (P : ℝ) ^ (497 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [← 𝒪 hP_pos, ← 𝒪 hP_pos]; norm_num
    have h2 : 2 * 𝒰 (2 * (P : ℝ)) * (𝒞 (2 * (P : ℝ)) + 1) ^ 2 ≤
        (4 * (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) :=
      mul_le_mul hsq2 hlog2 (sq_nonneg _) (by positivity)
    have h3 : (4 * (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) ≤
        ((P : ℝ) ^ (497 / 1000 : ℝ) * (P : ℝ) ^ (1 / 2 : ℝ)) * (P : ℝ) ^ (1 / 1000 : ℝ) := by
      have hnn : 0 ≤ (P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 1000 : ℝ) := by positivity
      nlinarith only [h4le, hnn]
    linarith only [hbd1, h2, h3, hPsplit]
  rw [hprime_eq]
  have htri := norm_sub_le (∑ n ∈ 𝒝 A B, (Λ n : ℂ) * e (Y / (n : ℝ)))
    (∑ n ∈ (𝒝 A B).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * e (Y / (n : ℝ)))
  linarith only [htri, hLambda_bound, hnonprime]

/- ### Section 5: Elementary Fejér Approximation, Ranges 2 & 3, and `OMA.solution` -/

private noncomputable def fejerS (M : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ 𝒠 1 M, (1 - (h : ℝ) / M) * 𝒺 (2 * Real.pi * h * t) / (Real.pi * h)

private noncomputable def fejerF (K : ℕ) (t : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ‖∑ j ∈ 𝒡 K, e ((j : ℝ) * t)‖ ^ 2

private lemma fejerF_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejerF K t := by
  unfold fejerF; positivity

private lemma fejerF_eq_cos (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    fejerF K t = 1 + 2 * ∑ h ∈ 𝒠 1 K, (1 - (h : ℝ) / K) * 𝒼 (2 * Real.pi * h * t) := by
  unfold fejerF
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hexp : ‖∑ j ∈ 𝒡 K, e ((j : ℝ) * t)‖ ^ 2 =
      ∑ j ∈ 𝒡 K, ∑ k ∈ 𝒡 K, 𝒼 (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) := by
    have hmul := 𝔨 (∑ j ∈ 𝒡 K, e ((j : ℝ) * t))
    have hre_eq : (‖∑ j ∈ 𝒡 K, e ((j : ℝ) * t)‖ ^ 2 : ℝ) =
        ((∑ j ∈ 𝒡 K, e ((j : ℝ) * t)) * starRingEnd ℂ (∑ k ∈ 𝒡 K, e ((k : ℝ) * t))).re := by
      have := congr_arg 𝕏 hmul
      simpa only [← 𝔡, 𝓐] using this.symm
    rw [hre_eq, map_sum, 𝓸]
    simp only [𝒸, 𝓯]
    refine 𝒢 rfl fun j _ => 𝒢 rfl fun k _ => ?_
    rw [← e_sub]
    unfold e
    rw [show (2 : ℂ) * Real.pi * 𝓂 * (((j : ℝ) * t - (k : ℝ) * t : ℝ) : ℂ) =
      ((2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t : ℝ) : ℂ) * 𝓂 by push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
    simp only [𝔄, 𝓐, 𝔃, 𝓺, mul_zero, 𝓡, 𝓻, mul_one, sub_zero, add_zero]
  rw [hexp]
  -- Group pairs (j, k) by j = k, j > k (h = j - k), j < k (h = k - j)
  have hsum_split : ∑ j ∈ 𝒡 K, ∑ k ∈ 𝒡 K, 𝒼 (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) =
      (K : ℝ) + 2 * ∑ h ∈ 𝒠 1 K, ((K - h : ℕ) : ℝ) * 𝒼 (2 * Real.pi * h * t) := by
    have hrow : ∀ j ∈ 𝒡 K,
        ∑ k ∈ 𝒡 K, 𝒼 (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) =
        1 + ∑ h ∈ 𝒠 1 (j + 1), 𝒼 (2 * Real.pi * h * t) +
            ∑ h ∈ 𝒠 1 (K - j), 𝒼 (2 * Real.pi * h * t) := by
      intro j hj
      rw [𝒬] at hj
      rw [← 𝒯 (𝒡 K) (fun k => k = j)]
      have hdiag : ∑ k ∈ (𝒡 K).filter (fun k => k = j), 𝒼 (2 * Real.pi * ((j : ℝ) - (k : ℝ)) * t) = 1 := by
        rw [show (𝒡 K).filter (fun k => k = j) = {j} by
          ext k; simp only [𝒜, 𝔌, 𝒬]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩]
        simp
      rw [hdiag]
      rw [← 𝒯 ((𝒡 K).filter (fun k => ¬ k = j)) (fun k => k < j)]
      have hf1 : ((𝒡 K).filter (fun k => ¬ k = j)).filter (fun k => k < j) =
          (𝒡 K).filter (fun k => k < j) := by
        ext k; simp only [𝒜]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have hf2 : ((𝒡 K).filter (fun k => ¬ k = j)).filter (fun k => ¬ k < j) =
          (𝒡 K).filter (fun k => j < k) := by
        ext k; simp only [𝒜]; exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
      rw [hf1, hf2, ← add_assoc]; congr 1; congr 1
      · refine 𝓗 (fun k => j - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [𝒜, 𝒬] at hk; rw [𝒥]; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [𝒲, 𝒜, 𝒬] at hk1 hk2
          dsimp only at heq; omega
        · intro h hh; simp only [𝒲, 𝒥] at hh
          refine ⟨j - h, ?_, by dsimp only; omega⟩
          simp only [𝒲, 𝒜, 𝒬]; omega
        · intro k hk; simp only [𝒜] at hk
          rw [𝔚 hk.2.le]
      · refine 𝓗 (fun k => k - j) ?_ ?_ ?_ ?_
        · intro k hk; simp only [𝒜, 𝒬] at hk; rw [𝒥]; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [𝒲, 𝒜, 𝒬] at hk1 hk2
          dsimp only at heq; omega
        · intro h hh; simp only [𝒲, 𝒥] at hh
          refine ⟨j + h, ?_, by dsimp only; omega⟩
          simp only [𝒲, 𝒜, 𝒬]; omega
        · intro k hk; simp only [𝒜] at hk
          rw [𝔚 hk.2.le, ← 𝕳]; congr 1; ring
    rw [𝒢 rfl hrow, 𝓌, 𝓌]
    simp only [𝓔, 𝔑, nsmul_eq_mul, mul_one]
    have hsum1 : ∑ j ∈ 𝒡 K, ∑ h ∈ 𝒠 1 (j + 1), 𝒼 (2 * Real.pi * h * t) =
        ∑ h ∈ 𝒠 1 K, ((K - h : ℕ) : ℝ) * 𝒼 (2 * Real.pi * h * t) := by
      have ha : ∀ j ∈ 𝒡 K,
          ∑ h ∈ 𝒠 1 (j + 1), 𝒼 (2 * Real.pi * h * t) =
          ∑ h ∈ 𝒠 1 K, if h ≤ j then 𝒼 (2 * Real.pi * h * t) else 0 := by
        intro j hj; rw [𝒬] at hj
        rw [𝓃, 𝒴, add_zero]
        refine 𝒢 ?_ fun _ _ => rfl
        ext h; simp only [𝒥, 𝒜]; omega
      rw [𝒢 rfl ha, 𝓁]
      refine 𝒢 rfl fun h hh => ?_
      rw [𝒥] at hh
      rw [𝓃, 𝒴, add_zero, 𝓔, nsmul_eq_mul]
      congr 1
      have : (𝒡 K).filter (fun j => h ≤ j) = 𝒠 h K := by
        ext j; simp only [𝒜, 𝒬, 𝒥]; omega
      rw [this, 𝕍]
    have hsum2 : ∑ j ∈ 𝒡 K, ∑ h ∈ 𝒠 1 (K - j), 𝒼 (2 * Real.pi * h * t) =
        ∑ h ∈ 𝒠 1 K, ((K - h : ℕ) : ℝ) * 𝒼 (2 * Real.pi * h * t) := by
      have ha : ∀ j ∈ 𝒡 K,
          ∑ h ∈ 𝒠 1 (K - j), 𝒼 (2 * Real.pi * h * t) =
          ∑ h ∈ 𝒠 1 K, if j + h < K then 𝒼 (2 * Real.pi * h * t) else 0 := by
        intro j hj; rw [𝒬] at hj
        rw [𝓃, 𝒴, add_zero]
        refine 𝒢 ?_ fun _ _ => rfl
        ext h; simp only [𝒥, 𝒜]; omega
      rw [𝒢 rfl ha, 𝓁]
      refine 𝒢 rfl fun h hh => ?_
      rw [𝒥] at hh
      rw [𝓃, 𝒴, add_zero, 𝓔, nsmul_eq_mul]
      congr 1
      have : (𝒡 K).filter (fun j => j + h < K) = 𝒡 (K - h) := by
        ext j; simp only [𝒜, 𝒬]; omega
      rw [this, 𝔑]
    rw [hsum1, hsum2]; ring
  rw [hsum_split, mul_add, one_div, inv_mul_cancel₀ hK_pos.ne']
  congr 1
  rw [← mul_assoc, 𝒸, 𝒸]
  refine 𝒢 rfl fun h hh => ?_
  rw [𝒥] at hh
  rw [𝔚 hh.2.le]
  field_simp [hK_pos.ne']

private lemma hasDerivAt_fejerS_add (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    HasDerivAt (fun x => fejerS M x + x) (fejerF M t) t := by
  rw [fejerF_eq_cos M hM t]
  have hsum : HasDerivAt (fun x => fejerS M x)
      (∑ h ∈ 𝒠 1 M, 2 * (1 - (h : ℝ) / M) * 𝒼 (2 * Real.pi * h * t)) t := by
    unfold fejerS
    have hfun : (fun x => ∑ h ∈ 𝒠 1 M,
          (1 - (h : ℝ) / M) * 𝒺 (2 * Real.pi * h * x) / (Real.pi * h)) =
        ∑ h ∈ 𝒠 1 M, fun x =>
          ((1 - (h : ℝ) / M) / (Real.pi * h)) * 𝒺 ((2 * Real.pi * h) * x) := by
      ext x; simp only [𝕜]; refine 𝒢 rfl fun h _ => by ring
    rw [hfun]
    have hd := HasDerivAt.sum (u := 𝒠 1 M)
      (A := fun h x => ((1 - (h : ℝ) / M) / (Real.pi * h)) * 𝒺 ((2 * Real.pi * h) * x))
      (A' := fun h => 2 * (1 - (h : ℝ) / M) * 𝒼 (2 * Real.pi * h * t))
      (x := t) (fun h hh => by
        rw [𝒥] at hh
        have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
        have hlin : HasDerivAt (fun x => (2 * Real.pi * h) * x) (2 * Real.pi * h) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
        have hsin : HasDerivAt (fun x => 𝒺 ((2 * Real.pi * h) * x))
            (𝒼 ((2 * Real.pi * h) * t) * (2 * Real.pi * h)) t :=
          (ĝ ((2 * Real.pi * h) * t)).comp t hlin
        have hmul := hsin.const_mul ((1 - (h : ℝ) / M) / (Real.pi * h))
        have hval : ((1 - (h : ℝ) / M) / (Real.pi * h)) * (𝒼 ((2 * Real.pi * h) * t) * (2 * Real.pi * h)) =
            2 * (1 - (h : ℝ) / M) * 𝒼 (2 * Real.pi * h * t) := by
          field_simp [𝓥.ne', hh_pos.ne']
        rwa [hval] at hmul)
    simpa [𝕜] using hd
  have h1 := hsum.add (hasDerivAt_id t)
  have hval : (∑ h ∈ 𝒠 1 M, 2 * (1 - (h : ℝ) / M) * 𝒼 (2 * Real.pi * h * t)) + 1 =
      1 + 2 * ∑ h ∈ 𝒠 1 M, (1 - (h : ℝ) / M) * 𝒼 (2 * Real.pi * h * t) := by
    rw [𝒸, add_comm]
    congr 1; refine 𝒢 rfl fun h _ => by ring
  rwa [hval] at h1

private lemma fejerF_le_inv_sin_sq (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    fejerF M t ≤ 1 / ((M : ℝ) * (𝒺 (Real.pi * t)) ^ 2) := by
  have hsin_pos : 0 < 𝒺 (Real.pi * t) := đ (by nlinarith [𝓥]) (by nlinarith [𝓥])
  have hnorm_1sub : ‖1 - e t‖ = 2 * 𝒺 (Real.pi * t) := by
    have he_eq : e t = (𝒼 (2 * (Real.pi * t)) : ℂ) + (𝒺 (2 * (Real.pi * t)) : ℂ) * 𝓂 := by
      unfold e
      rw [show (2 : ℂ) * Real.pi * 𝓂 * t = ((2 * (Real.pi * t) : ℝ) : ℂ) * 𝓂 by
        push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
    have hre : (1 - e t).re = 2 * (𝒺 (Real.pi * t)) ^ 2 := by
      rw [he_eq]
      simp only [𝕿, 𝖁, 𝔄, 𝓐, 𝔃, 𝓺, mul_zero, 𝓡, 𝓻, mul_one, sub_zero, add_zero]
      rw [𝔓]; linarith [𝓛 (Real.pi * t)]
    have him : (1 - e t).im = -2 * 𝒺 (Real.pi * t) * 𝒼 (Real.pi * t) := by
      rw [he_eq]
      simp only [𝖀, 𝖂, 𝕣, 𝓡, 𝕢, 𝓺, mul_zero, 𝓐, 𝓻, mul_one, add_zero, zero_add]
      rw [𝕤]; ring
    have hsq : ‖1 - e t‖ ^ 2 = (2 * 𝒺 (Real.pi * t)) ^ 2 := by
      rw [𝕝, 𝕄, hre, him]
      have hpyth := 𝓛 (Real.pi * t)
      nlinarith [sq_nonneg (𝒺 (Real.pi * t))]
    nlinarith [norm_nonneg (1 - e t), hsin_pos]
  have hgeom : (1 - e t) * ∑ j ∈ 𝒡 M, e ((j : ℝ) * t) = 1 - e ((M : ℝ) * t) := by
    have hpow : ∀ j : ℕ, e ((j : ℝ) * t) = (e t) ^ j := by
      intro j
      induction j with
      | zero => unfold e; simp
      | succ j ih =>
        rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring
    rw [𝒢 rfl fun j _ => hpow j, hpow M]
    have := mul_geom_sum (e t) M
    linear_combination -this
  have hsum_norm : ‖∑ j ∈ 𝒡 M, e ((j : ℝ) * t)‖ ≤ 1 / 𝒺 (Real.pi * t) := by
    have h1 : ‖1 - e t‖ * ‖∑ j ∈ 𝒡 M, e ((j : ℝ) * t)‖ = ‖1 - e ((M : ℝ) * t)‖ := by
      rw [← norm_mul, hgeom]
    have h2 : ‖1 - e ((M : ℝ) * t)‖ ≤ 2 := by
      calc ‖1 - e ((M : ℝ) * t)‖ ≤ ‖(1 : ℂ)‖ + ‖e ((M : ℝ) * t)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_e]; norm_num
    rw [hnorm_1sub] at h1
    rw [le_div_iff₀ hsin_pos]; linarith
  unfold fejerF
  have hsq : ‖∑ j ∈ 𝒡 M, e ((j : ℝ) * t)‖ ^ 2 ≤ (1 / 𝒺 (Real.pi * t)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (1 / (M : ℝ)) * ‖∑ j ∈ 𝒡 M, e ((j : ℝ) * t)‖ ^ 2
      ≤ (1 / (M : ℝ)) * (1 / 𝒺 (Real.pi * t)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / ((M : ℝ) * (𝒺 (Real.pi * t)) ^ 2) := by ring

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ 𝒼 x := by
  have hcos : 𝒼 x = 1 - 2 * (𝒺 (x / 2)) ^ 2 := by
    have h1 := 𝔓 (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith [𝓛 (x / 2)]
  have hsin : (𝒺 (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (𝒺 (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ĥ (x := x / 2)) 2
  linarith

private lemma fejer_B1_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    |(1 / 2 - t) - fejerS 200000 t| ≤ 18 / 1000 + (1 / 10) * fejerF 20 t := by
  let g : ℝ → ℝ := fun x => fejerS 200000 x + x
  have hg_deriv : ∀ x, HasDerivAt g (fejerF 200000 x) x := fun x =>
    hasDerivAt_fejerS_add 200000 (by norm_num) x
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun x => (hg_deriv x).differentiableAt)
    (fun x => by rw [(hg_deriv x).deriv]; exact fejerF_nonneg 200000 x)
  have hg0 : g 0 = 0 := by dsimp [g, fejerS]; simp
  have hg1 : g 1 = 1 := by
    dsimp [g, fejerS]
    have h0 : ∑ h ∈ 𝒠 (1 : ℕ) 200000,
        (1 - (h : ℝ) / 200000) * 𝒺 (2 * Real.pi * h * 1) / (Real.pi * h) = 0 := by
      refine 𝔁 fun h _ => ?_
      have hs : 𝒺 (2 * Real.pi * (h : ℝ) * 1) = 0 := by
        rw [mul_one, show 2 * Real.pi * (h : ℝ) = ((2 * h : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact 𝕕 (2 * h)
      rw [hs]; ring
    rw [h0, zero_add]
  have hg_half : g (1 / 2) = 1 / 2 := by
    dsimp [g, fejerS]
    have h0 : ∑ h ∈ 𝒠 (1 : ℕ) 200000,
        (1 - (h : ℝ) / 200000) * 𝒺 (2 * Real.pi * h * (1 / 2)) / (Real.pi * h) = 0 := by
      refine 𝔁 fun h _ => ?_
      have hs : 𝒺 (2 * Real.pi * (h : ℝ) * (1 / 2)) = 0 := by
        rw [show 2 * Real.pi * (h : ℝ) * (1 / 2) = (h : ℝ) * Real.pi by ring]
        exact 𝕕 h
      rw [hs]; ring
    rw [h0, zero_add]
  have hg_bounds : 0 ≤ g t ∧ g t ≤ 1 := ⟨hg0 ▸ hg_mono ht0, hg1 ▸ hg_mono ht1.le⟩
  have hdiff_eq : (1 / 2 - t) - fejerS 200000 t = 1 / 2 - g t := by dsimp [g]; ring
  rw [hdiff_eq]
  by_cases hmid : 1 / 120 ≤ t ∧ t ≤ 119 / 120
  · have hderiv_le : ∀ x ∈ Set.Icc (1 / 120 : ℝ) (119 / 120), deriv g x ≤ 18 / 1000 := by
      intro x hx
      rw [(hg_deriv x).deriv]
      have h1 := fejerF_le_inv_sin_sq 200000 (by norm_num) (t := x) (by linarith [hx.1]) (by linarith [hx.2])
      have hsin_ge : 1 / 60 ≤ 𝒺 (Real.pi * x) := by
        by_cases hx2 : x ≤ 1 / 2
        · linarith [two_mul_le_sin_pi (by linarith [hx.1]) hx2, hx.1]
        · have hx2' : 1 - x ≤ 1 / 2 := by linarith
          have hsym : 𝒺 (Real.pi * x) = 𝒺 (Real.pi * (1 - x)) := by
            rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Ē]
          rw [hsym]
          linarith [two_mul_le_sin_pi (by linarith [hx.2]) hx2', hx.2]
      have hsq : (1 / 60 : ℝ) ^ 2 ≤ (𝒺 (Real.pi * x)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hsin_ge 2
      have h2 : 1 / ((200000 : ℝ) * (𝒺 (Real.pi * x)) ^ 2) ≤ 1 / ((200000 : ℝ) * (1 / 60 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h3 : 1 / ((200000 : ℝ) * (1 / 60 : ℝ) ^ 2) = 18 / 1000 := by norm_num
      linarith only [h1, h2, h3]
    have hlip : |g t - g (1 / 2)| ≤ 18 / 1000 := by
      by_cases hle : t ≤ 1 / 2
      · have hbd := deriv_bounds_of_second_deriv hle
          (fun x _ => (hg_deriv x).differentiableAt)
          (fun x _ => by rw [(hg_deriv x).deriv]; exact fejerF_nonneg 200000 x)
          (fun x hx => hderiv_le x ⟨le_trans hmid.1 hx.1, le_trans hx.2 (by norm_num)⟩)
        rw [abs_of_nonpos (by linarith [hbd.1])]
        nlinarith [hbd.2, hmid.1]
      · have hge : 1 / 2 ≤ t := le_of_not_ge hle
        have hbd := deriv_bounds_of_second_deriv hge
          (fun x _ => (hg_deriv x).differentiableAt)
          (fun x _ => by rw [(hg_deriv x).deriv]; exact fejerF_nonneg 200000 x)
          (fun x hx => hderiv_le x ⟨le_trans (by norm_num) hx.1, le_trans hx.2 hmid.2⟩)
        rw [abs_of_nonneg (by linarith [hbd.1])]
        nlinarith [hbd.2, hmid.2]
    rw [hg_half, abs_sub_comm] at hlip
    have hf20 := fejerF_nonneg 20 t
    linarith
  · -- Near 0 or 1: |1/2 - g t| ≤ 1/2 and fejerF 20 t ≥ 5
    have htriv : |1 / 2 - g t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hF20 : 5 ≤ fejerF 20 t := by
      have hre_ge : ∀ j ∈ 𝒡 20, (1 / 2 : ℝ) ≤ (e ((j : ℝ) * t)).re := by
        intro j hj
        rw [𝒬] at hj
        have hre : (e ((j : ℝ) * t)).re = 𝒼 (2 * Real.pi * (j : ℝ) * t) := by
          unfold e
          rw [show (2 : ℂ) * Real.pi * 𝓂 * (((j : ℝ) * t : ℝ) : ℂ) =
            ((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * 𝓂 by push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
          simp only [𝔄, 𝓐, 𝔃, 𝓺, mul_zero, 𝓡, 𝓻, mul_one, sub_zero, add_zero]
        rw [hre]
        have hj19 : (j : ℝ) ≤ 19 := by exact_mod_cast (show j ≤ 19 by omega)
        have hpi : Real.pi < 315 / 100 := by linarith [𝕱]
        have h2pj : 2 * Real.pi * (j : ℝ) ≤ 120 := by
          nlinarith only [hpi, hj19, 𝓥, 𝒾 (α := ℝ) j]
        have h2pj_nn : 0 ≤ 2 * Real.pi * (j : ℝ) := by positivity
        have hcase : t < 1 / 120 ∨ 119 / 120 < t := by
          by_contra h
          exact hmid ⟨by linarith [not_or.mp h |>.1], by linarith [not_or.mp h |>.2]⟩
        rcases hcase with hlt | hgt
        · have hx : |2 * Real.pi * (j : ℝ) * t| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg h2pj_nn ht0)]
            nlinarith only [h2pj, h2pj_nn, hlt, ht0]
          have hx2 : (2 * Real.pi * (j : ℝ) * t) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith only [hx, abs_nonneg (2 * Real.pi * (j : ℝ) * t)]
          linarith [one_sub_sq_div_two_le_cos (2 * Real.pi * (j : ℝ) * t)]
        · have hcos_eq : 𝒼 (2 * Real.pi * (j : ℝ) * t) = 𝒼 (2 * Real.pi * (j : ℝ) * (1 - t)) := by
            calc 𝒼 (2 * Real.pi * (j : ℝ) * t)
                = 𝒼 (2 * Real.pi * (j : ℝ) * t - (j : ℕ) * (2 * Real.pi)) :=
                  (Ġ _ j).symm
              _ = 𝒼 (-(2 * Real.pi * (j : ℝ) * (1 - t))) := by congr 1; ring
              _ = 𝒼 (2 * Real.pi * (j : ℝ) * (1 - t)) := 𝕳 _
          rw [hcos_eq]
          have hx : |2 * Real.pi * (j : ℝ) * (1 - t)| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg h2pj_nn (by linarith only [ht1]))]
            nlinarith only [h2pj, h2pj_nn, hgt, ht1]
          have hx2 : (2 * Real.pi * (j : ℝ) * (1 - t)) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith only [hx, abs_nonneg (2 * Real.pi * (j : ℝ) * (1 - t))]
          linarith [one_sub_sq_div_two_le_cos (2 * Real.pi * (j : ℝ) * (1 - t))]
      have hsum_re : (10 : ℝ) ≤ (∑ j ∈ 𝒡 20, e ((j : ℝ) * t)).re := by
        rw [𝓯]
        calc (10 : ℝ) = ∑ _j ∈ 𝒡 20, (1 / 2 : ℝ) := by norm_num
          _ ≤ ∑ j ∈ 𝒡 20, (e ((j : ℝ) * t)).re := 𝒳 hre_ge
      have hnorm : (10 : ℝ) ≤ ‖∑ j ∈ 𝒡 20, e ((j : ℝ) * t)‖ :=
        le_trans hsum_re (𝔀 _)
      unfold fejerF
      have hsq : (10 : ℝ) ^ 2 ≤ ‖∑ j ∈ 𝒡 20, e ((j : ℝ) * t)‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hnorm 2
      norm_num at hsq ⊢; linarith
    linarith

private lemma fejer_prime_sum_bounds {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {X : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hexp : ∀ h ∈ 𝒠 (1 : ℕ) 200000,
      ‖∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))‖ ≤ E) :
    |∑ p ∈ S, 𝒞 p * fejerS 200000 (((X % p : ℕ) : ℝ) / p)| ≤ 200000 * E ∧
    |∑ p ∈ S, 𝒞 p * (fejerF 20 (((X % p : ℕ) : ℝ) / p) - 1)| ≤ 40 * E := by
  have he_mod : ∀ p ∈ S, ∀ h : ℕ,
      e ((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ))) = e (((h : ℝ) * (X : ℝ)) / (p : ℝ)) := by
    intro p hp h
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
    set q : ℕ := X / p
    have hdiv : (X : ℝ) = (p : ℝ) * (q : ℝ) + ((X % p : ℕ) : ℝ) := by
      exact_mod_cast (𝕯 X p).symm
    have heq : ((h : ℝ) * (X : ℝ)) / (p : ℝ) =
        (h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)) + (((h * q : ℕ) : ℤ) : ℝ) := by
      rw [hdiv]; push_cast; field_simp [hp_pos.ne']; ring
    rw [heq, e_add_int]
  constructor
  · have hswap : ∑ p ∈ S, 𝒞 p * fejerS 200000 (((X % p : ℕ) : ℝ) / p) =
        ∑ h ∈ 𝒠 (1 : ℕ) 200000, ((1 - (h : ℝ) / 200000) / (Real.pi * h)) *
          (∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im := by
      unfold fejerS
      simp only [𝒸]
      rw [𝓁]
      refine 𝒢 rfl fun h _ => ?_
      rw [𝖉, 𝒸]
      refine 𝒢 rfl fun p hp => ?_
      rw [← he_mod p hp h]
      have him : ((𝒞 p : ℂ) * e ((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)))).im = 𝒞 p * 𝒺 (2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ))) := by
        unfold e
        rw [show (2 : ℂ) * Real.pi * 𝓂 * (((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
          ((2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * 𝓂 by push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
        simp only [𝕢, 𝓐, 𝕣, 𝓡, 𝓺, mul_zero, zero_mul, 𝓻, mul_one, zero_add, add_zero]
      rw [him]; ring
    rw [hswap]
    calc |∑ h ∈ 𝒠 (1 : ℕ) 200000, ((1 - (h : ℝ) / 200000) / (Real.pi * h)) *
            (∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im|
        ≤ ∑ h ∈ 𝒠 (1 : ℕ) 200000, |((1 - (h : ℝ) / 200000) / (Real.pi * h)) *
            (∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im| := 𝓾 _ _
      _ ≤ ∑ _h ∈ 𝒠 (1 : ℕ) 200000, E := by
          refine 𝒳 fun h hh => ?_
          rw [abs_mul]
          have hhh := 𝒥.mp hh
          have hcoef : |(1 - (h : ℝ) / 200000) / (Real.pi * h)| ≤ 1 := by
            have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhh.1
            have h1 : 0 ≤ (1 - (h : ℝ) / 200000) / (Real.pi * h) := by
              apply div_nonneg _ (mul_pos 𝓥 hh_pos).le
              have : (h : ℝ) ≤ 200000 := by exact_mod_cast hhh.2.le
              linarith
            rw [abs_of_nonneg h1, div_le_one (mul_pos 𝓥 hh_pos)]
            have h1' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhh.1
            have h2' : 0 ≤ (h : ℝ) / 200000 := by positivity
            nlinarith [Ę]
          have him_le : |(∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im| ≤ E :=
            le_trans (𝖒 _) (hexp h hh)
          calc |(1 - (h : ℝ) / 200000) / (Real.pi * h)| *
                |(∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).im|
              ≤ 1 * E := mul_le_mul hcoef him_le (abs_nonneg _) (by norm_num)
            _ = E := one_mul E
      _ ≤ 200000 * E := by
          simp only [𝓔, 𝕍, nsmul_eq_mul]
          have : ((200000 - 1 : ℕ) : ℝ) ≤ 200000 := by norm_num
          nlinarith
  · have hswap : ∑ p ∈ S, 𝒞 p * (fejerF 20 (((X % p : ℕ) : ℝ) / p) - 1) =
        ∑ h ∈ 𝒠 (1 : ℕ) 20, (2 * (1 - (h : ℝ) / 20)) *
          (∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re := by
      have hf : ∀ p ∈ S, 𝒞 p * (fejerF 20 (((X % p : ℕ) : ℝ) / p) - 1) =
          ∑ h ∈ 𝒠 (1 : ℕ) 20, (2 * (1 - (h : ℝ) / 20)) *
            (𝒞 p * 𝒼 (2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ)))) := by
        intro p _
        rw [fejerF_eq_cos 20 (by norm_num), add_sub_cancel_left, 𝒸, 𝒸]
        refine 𝒢 rfl fun h _ => by ring
      rw [𝒢 rfl hf, 𝓁]
      refine 𝒢 rfl fun h _ => ?_
      rw [𝓯, 𝒸]
      refine 𝒢 rfl fun p hp => ?_
      rw [← he_mod p hp h]
      have hre : ((𝒞 p : ℂ) * e ((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)))).re = 𝒞 p * 𝒼 (2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ))) := by
        unfold e
        rw [show (2 : ℂ) * Real.pi * 𝓂 * (((h : ℝ) * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
          ((2 * Real.pi * h * (((X % p : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * 𝓂 by push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
        simp only [𝔃, 𝓐, 𝔄, 𝓡, 𝓺, mul_zero, zero_mul, 𝓻, mul_one, sub_zero, add_zero]
      rw [hre]
    rw [hswap]
    calc |∑ h ∈ 𝒠 (1 : ℕ) 20, (2 * (1 - (h : ℝ) / 20)) *
            (∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re|
        ≤ ∑ h ∈ 𝒠 (1 : ℕ) 20, |(2 * (1 - (h : ℝ) / 20)) *
            (∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re| := 𝓾 _ _
      _ ≤ ∑ _h ∈ 𝒠 (1 : ℕ) 20, (2 * E) := by
          refine 𝒳 fun h hh => ?_
          rw [abs_mul]
          have hhh := 𝒥.mp hh
          have hcoef : |2 * (1 - (h : ℝ) / 20)| ≤ 2 := by
            have h1 : 0 ≤ 1 - (h : ℝ) / 20 := by
              have : (h : ℝ) ≤ 20 := by exact_mod_cast hhh.2.le
              linarith
            rw [abs_of_nonneg (by linarith)]
            have : 0 ≤ (h : ℝ) / 20 := by positivity
            linarith
          have hre_le : |(∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))).re| ≤ E :=
            le_trans (𝖑 _) (hexp h (𝒥.mpr ⟨hhh.1, by omega⟩))
          exact mul_le_mul hcoef hre_le (abs_nonneg _) (by norm_num)
      _ ≤ 40 * E := by
          simp only [𝓔, 𝕍, nsmul_eq_mul]
          have : ((20 - 1 : ℕ) : ℝ) ≤ 20 := by norm_num
          nlinarith

private lemma theta_Ioc_eq (A B : ℕ) (hAB : A ≤ B) :
    ∑ p ∈ (𝒝 A B).filter 𝓍, 𝒞 p = theta B - theta A := by
  unfold theta
  have hsplit : 𝒣 1 B = 𝒣 1 A ∪ 𝒝 A B := by
    ext x; simp only [𝒧, 𝔯, 𝒩]; omega
  have hdisj : Disjoint (𝒣 1 A) (𝒝 A B) := by
    rw [𝓹]; intro x h1 h2; simp only [𝒧, 𝒩] at h1 h2; omega
  have hfsplit : (𝒣 1 B).filter 𝓍 =
      (𝒣 1 A).filter 𝓍 ∪ (𝒝 A B).filter 𝓍 := by
    rw [hsplit, Ā]
  have hfdisj : Disjoint ((𝒣 1 A).filter 𝓍) ((𝒝 A B).filter 𝓍) := Ą hdisj
  rw [hfsplit, 𝔭 hfdisj]
  ring

private lemma range2_exists_prime_dvd :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k + 1 < n →
      (k : ℝ) ^ (11 / 20 : ℝ) < ((n - k : ℕ) : ℝ) →
      (n : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  have ht_35 : Tendsto (fun k : ℕ => 𝔣 ((k : ℝ) ^ (35 / 100 : ℝ))) atTop atTop :=
    𝓬.mpr fun b =>
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (b : ℝ))).mono fun k hk => 𝔱 hk
  have ht_60 : Tendsto (fun k : ℕ => 𝔣 ((k : ℝ) ^ (6 / 10 : ℝ))) atTop atTop :=
    𝓬.mpr fun b =>
      (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (b : ℝ))).mono fun k hk => 𝔱 hk
  have hP_gap : ∀ᶠ P : ℕ in atTop, (20000000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 500 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_gt_atTop (20000000 : ℝ))
  have hP_big305 : ∀ᶠ P : ℕ in atTop, (10000000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (10000000 : ℝ))
  have hGoodP : ∀ᶠ P : ℕ in atTop,
      (7 / 10 : ℝ) * (P : ℝ) ≤ theta (2 * P) - theta P ∧
      (∀ A B : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
        ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
          ‖∑ p ∈ (𝒝 A B).filter 𝓍, (𝒞 p : ℂ) * e (Y / p)‖ ≤
            2 * (P : ℝ) ^ (499 / 500 : ℝ)) ∧
      (20000000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) ∧
      (10000000 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) ∧
      1000 ≤ P := by
    filter_upwards [theta_dyadic_lower, prime_exp_sum_bound, hP_gap, hP_big305, eventually_ge_atTop (1000 : ℕ)]
      with P h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [ht_35.eventually hGoodP, ht_60.eventually hGoodP, eventually_ge_atTop (100000 : ℕ)]
    with k hG35 hG60 hk n hkn hr_gt hn_le
  by_contra! hno
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  -- Helper: given a valid P with 2*P ≤ k and all 3 shifted terms in [P^1.54, P^3.05], derive contradiction
  have hcontra_P : ∀ P : ℕ, 2 * P ≤ k →
      ((7 / 10 : ℝ) * (P : ℝ) ≤ theta (2 * P) - theta P) →
      (∀ A B : ℕ, P ≤ A → A ≤ B → B ≤ 2 * P →
        ∀ Y : ℝ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ Y → Y ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
          ‖∑ p ∈ (𝒝 A B).filter 𝓍, (𝒞 p : ℂ) * e (Y / p)‖ ≤
            2 * (P : ℝ) ^ (499 / 500 : ℝ)) →
      (20000000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) →
      1000 ≤ P →
      (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((n - k : ℕ) : ℝ) →
      (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) →
      (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) →
      (200000 : ℝ) * (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) →
      False := by
    intro P h2Pk hth hexpP hgap hP1000 hlo1 hlo2 hlo3 hhi
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    let S := (𝒝 P (2 * P)).filter 𝓍
    set E : ℝ := 2 * (P : ℝ) ^ (499 / 500 : ℝ)
    have hE_nn : 0 ≤ E := by positivity
    have hcall : ∀ X : ℕ, (P : ℝ) ^ (154 / 100 : ℝ) ≤ (X : ℝ) → (X : ℝ) ≤ (n : ℝ) →
        ∀ h ∈ 𝒠 (1 : ℕ) 200000,
          ‖∑ p ∈ S, (𝒞 p : ℂ) * e (((h : ℝ) * (X : ℝ)) / (p : ℝ))‖ ≤ E := by
      intro X hXlo hXhi h hh
      rw [𝒥] at hh
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.1
      have hh2 : (h : ℝ) ≤ 200000 := by exact_mod_cast hh.2.le
      have hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (h : ℝ) * (X : ℝ) := by
        nlinarith [𝒭 hP_pos (154 / 100 : ℝ)]
      have hYhi : (h : ℝ) * (X : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
        have : (h : ℝ) * (X : ℝ) ≤ 200000 * (n : ℝ) :=
          mul_le_mul hh2 hXhi (𝒾 X) (by norm_num)
        linarith
      exact hexpP P (2 * P) (le_refl P) (by omega) (le_refl _) ((h : ℝ) * (X : ℝ)) hYlo hYhi
    have hfb1 := fejer_prime_sum_bounds (S := S) (fun p hp => (𝒜.mp hp).2) hE_nn
      (hcall (n - k) hlo1 (by exact_mod_cast (show n - k ≤ n by omega)))
    have hfb2 := fejer_prime_sum_bounds (S := S) (fun p hp => (𝒜.mp hp).2) hE_nn
      (hcall k hlo2 (by exact_mod_cast (show k ≤ n by omega)))
    have hfb3 := fejer_prime_sum_bounds (S := S) (fun p hp => (𝒜.mp hp).2) hE_nn
      (hcall n hlo3 (le_refl _))
    -- Pointwise Kummer + Fejer inequality for each p ∈ S
    have hpt : ∀ p ∈ S,
        (1 / 10 : ℝ) * 𝒞 p ≤ 𝒞 p * (fejerS 200000 ((((n - k) % p : ℕ) : ℝ) / p) +
            fejerS 200000 (((k % p : ℕ) : ℝ) / p) -
            fejerS 200000 (((n % p : ℕ) : ℝ) / p) +
            (1 / 10) * (fejerF 20 ((((n - k) % p : ℕ) : ℝ) / p) - 1) +
            (1 / 10) * (fejerF 20 (((k % p : ℕ) : ℝ) / p) - 1) +
            (1 / 10) * (fejerF 20 (((n % p : ℕ) : ℝ) / p) - 1)) := by
      intro p hp
      have hp' := 𝒜.mp hp
      have hp_prime : p.Prime := hp'.2
      have hp_le_k : p ≤ k := le_trans (𝒩.mp hp'.1).2 h2Pk
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog_nn : 0 ≤ 𝒞 (p : ℝ) := 𝓇 (by exact_mod_cast hp_prime.one_le)
      have hkm : k % p ≤ n % p := kummer_mod_le hp_prime (hno p hp_prime hp_le_k)
      have hmod_sum : (n - k) % p + k % p = n % p := by
        have h1 : (n - k) + k = n := by omega
        have h2 : ((n - k) % p + k % p) % p = n % p := by
          rw [← Nat.add_mod, h1]
        have hlt1 : k % p < p := 𝔍 k hp_prime.pos
        have hlt2 : (n - k) % p < p := 𝔍 (n - k) hp_prime.pos
        have hlt3 : n % p < p := 𝔍 n hp_prime.pos
        by_cases hsum_lt : (n - k) % p + k % p < p
        · rwa [𝔵 hsum_lt] at h2
        · have hmod2 : ((n - k) % p + k % p) % p = (n - k) % p + k % p - p := by
            rw [𝕟 (by omega), 𝔵 (by omega)]
          rw [hmod2] at h2; omega
      set x := (((n - k) % p : ℕ) : ℝ) / p
      set y := ((k % p : ℕ) : ℝ) / p
      set z := ((n % p : ℕ) : ℝ) / p
      have hxyz : x + y - z = 0 := by
        dsimp [x, y, z]
        have : (((n - k) % p : ℕ) : ℝ) + ((k % p : ℕ) : ℝ) = ((n % p : ℕ) : ℝ) := by
          exact_mod_cast hmod_sum
        field_simp [hp_pos.ne']; linarith
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast 𝔍 (n - k) hp_prime.pos)
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast 𝔍 k hp_prime.pos)
      have hz0 : 0 ≤ z := by positivity
      have hz1 : z < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast 𝔍 n hp_prime.pos)
      have hbx := abs_le.mp (fejer_B1_bound hx0 hx1)
      have hby := abs_le.mp (fejer_B1_bound hy0 hy1)
      have hbz := abs_le.mp (fejer_B1_bound hz0 hz1)
      have hinner : (1 / 10 : ℝ) ≤ fejerS 200000 x + fejerS 200000 y - fejerS 200000 z +
          (1 / 10) * (fejerF 20 x - 1) + (1 / 10) * (fejerF 20 y - 1) + (1 / 10) * (fejerF 20 z - 1) := by
        linarith only [hxyz, hbx.2, hby.2, hbz.1]
      nlinarith only [hinner, hlog_nn]
    have hsum_ge := 𝒳 hpt
    rw [← 𝒸, theta_Ioc_eq P (2 * P) (by omega)] at hsum_ge
    have hpt_rw : ∀ p ∈ S, 𝒞 (p : ℝ) * (fejerS 200000 ((((n - k) % p : ℕ) : ℝ) / p) + fejerS 200000 (((k % p : ℕ) : ℝ) / p) -
          fejerS 200000 (((n % p : ℕ) : ℝ) / p) +
          (1 / 10 : ℝ) * (fejerF 20 ((((n - k) % p : ℕ) : ℝ) / p) - 1) +
          (1 / 10 : ℝ) * (fejerF 20 (((k % p : ℕ) : ℝ) / p) - 1) +
          (1 / 10 : ℝ) * (fejerF 20 (((n % p : ℕ) : ℝ) / p) - 1)) = 𝒞 (p : ℝ) * fejerS 200000 ((((n - k) % p : ℕ) : ℝ) / p) + 𝒞 (p : ℝ) * fejerS 200000 (((k % p : ℕ) : ℝ) / p) - 𝒞 (p : ℝ) * fejerS 200000 (((n % p : ℕ) : ℝ) / p) +
        (1 / 10 : ℝ) * (𝒞 (p : ℝ) * (fejerF 20 ((((n - k) % p : ℕ) : ℝ) / p) - 1)) +
        (1 / 10 : ℝ) * (𝒞 (p : ℝ) * (fejerF 20 (((k % p : ℕ) : ℝ) / p) - 1)) +
        (1 / 10 : ℝ) * (𝒞 (p : ℝ) * (fejerF 20 (((n % p : ℕ) : ℝ) / p) - 1)) := fun _ _ => by ring
    rw [𝒢 rfl hpt_rw] at hsum_ge
    simp only [𝓌, 𝔅, ← 𝒸] at hsum_ge
    have h1 := (abs_le.mp hfb1.1).2
    have h2 := (abs_le.mp hfb2.1).2
    have h3 := (abs_le.mp hfb3.1).1
    have h4 := (abs_le.mp hfb1.2).2
    have h5 := (abs_le.mp hfb2.2).2
    have h6 := (abs_le.mp hfb3.2).2
    have hPsplit : (P : ℝ) = (P : ℝ) ^ (499 / 500 : ℝ) * (P : ℝ) ^ (1 / 500 : ℝ) := by
      rw [← 𝒪 hP_pos]; norm_num
    have hrhs_le : (1 / 10 : ℝ) * (theta (2 * P) - theta P) ≤ 600012 * E := by
      linarith only [hsum_ge, h1, h2, h3, h4, h5, h6]
    have hcontra : (7 / 100 : ℝ) * (P : ℝ) ≤ 1200024 * (P : ℝ) ^ (499 / 500 : ℝ) := by
      dsimp [E] at hrhs_le; linarith only [hth, hrhs_le]
    conv_lhs at hcontra => rw [hPsplit]
    nlinarith only [hcontra, hgap, 𝒭 hP_pos (499 / 500 : ℝ)]
  -- Split into subcase 2a (n ≤ 2 * k) and subcase 2b (2 * k < n)
  by_cases hn2k : n ≤ 2 * k
  · set P := 𝔣 ((k : ℝ) ^ (35 / 100 : ℝ))
    have hP_le : (P : ℝ) ≤ (k : ℝ) ^ (35 / 100 : ℝ) := 𝔲 (𝒨 hk_pos.le _)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP_ge_half : (k : ℝ) ^ (35 / 100 : ℝ) / 2 ≤ (P : ℝ) := by
      have h1 : (k : ℝ) ^ (35 / 100 : ℝ) - 1 < (P : ℝ) := 𝔟 _
      have h2 : (1000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hG35.2.2.2.2
      linarith
    have h2Pk : 2 * P ≤ k := by
      have h1 : (2 : ℝ) * (P : ℝ) ≤ (k : ℝ) := by
        have h1' : (k : ℝ) ^ (35 / 100 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := 𝒤 hk_ge1 (by norm_num)
        have h2' : 2 * (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
          have hsq : (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← 𝒪 hk_pos]; norm_num
          have h100 : (2 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
            have h4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
            have := 𝒵 (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have h42 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← 𝒶,
                ← 𝒹 (by norm_num)]; norm_num
            linarith
          conv_rhs => rw [hsq]
          nlinarith only [h100, 𝒭 hk_pos (1 / 2 : ℝ)]
        linarith
      exact_mod_cast h1
    have hlo1 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      have h1 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ) := by
        calc (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((k : ℝ) ^ (35 / 100 : ℝ)) ^ (154 / 100 : ℝ) := 𝒵 hP_pos.le hP_le (by norm_num)
          _ = (k : ℝ) ^ (539 / 1000 : ℝ) := by rw [← 𝒹 hk_pos.le]; congr 1; norm_num
          _ ≤ (k : ℝ) ^ (11 / 20 : ℝ) := 𝒤 hk_ge1 (by norm_num)
      linarith
    have hlo2 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) :=
      le_trans hlo1 (by exact_mod_cast (show n - k ≤ k by omega))
    have hlo3 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) :=
      le_trans hlo2 (by exact_mod_cast (show k ≤ n by omega))
    have hhi : (200000 : ℝ) * (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
      have hk_le : (k : ℝ) ≤ (2 * (P : ℝ)) ^ (20 / 7 : ℝ) := by
        have h1 : (k : ℝ) ^ (35 / 100 : ℝ) ≤ 2 * (P : ℝ) := by linarith
        calc (k : ℝ) = ((k : ℝ) ^ (35 / 100 : ℝ)) ^ (20 / 7 : ℝ) := by
              rw [← 𝒹 hk_pos.le]; norm_num
          _ ≤ (2 * (P : ℝ)) ^ (20 / 7 : ℝ) := 𝒵 (by positivity) h1 (by norm_num)
      have h2p : (2 : ℝ) ^ (20 / 7 : ℝ) ≤ 8 := by
        calc (2 : ℝ) ^ (20 / 7 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := 𝒤 (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hPge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
      have h1 : (200000 : ℝ) * (n : ℝ) ≤ 400000 * (k : ℝ) := by
        have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hn2k
        linarith
      have h2 : 400000 * (k : ℝ) ≤ 3200000 * (P : ℝ) ^ (3 : ℝ) := by
        have ha : (2 * (P : ℝ)) ^ (20 / 7 : ℝ) ≤ 8 * (P : ℝ) ^ (3 : ℝ) := by
          rw [𝓋 (by norm_num) hP_pos.le]
          have hb : (P : ℝ) ^ (20 / 7 : ℝ) ≤ (P : ℝ) ^ (3 : ℝ) := 𝒤 hPge1 (by norm_num)
          exact mul_le_mul h2p hb (𝒨 hP_pos.le _) (by norm_num)
        nlinarith only [hk_le, ha]
      have h3 : 3200000 * (P : ℝ) ^ (3 : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
        have hsplit : (P : ℝ) ^ (305 / 100 : ℝ) = (P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (1 / 20 : ℝ) := by
          rw [← 𝒪 hP_pos]; norm_num
        rw [hsplit]
        nlinarith only [hG35.2.2.2.1, 𝒭 hP_pos (3 : ℝ)]
      linarith only [h1, h2, h3]
    exact hcontra_P P h2Pk hG35.1 hG35.2.1 hG35.2.2.1 hG35.2.2.2.2 hlo1 hlo2 hlo3 hhi
  · -- Subcase 2b: 2 * k < n ≤ k^(9/5)
    set P := 𝔣 ((k : ℝ) ^ (6 / 10 : ℝ))
    have hP_le : (P : ℝ) ≤ (k : ℝ) ^ (6 / 10 : ℝ) := 𝔲 (𝒨 hk_pos.le _)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hP_ge_half : (k : ℝ) ^ (6 / 10 : ℝ) / 2 ≤ (P : ℝ) := by
      have h1 : (k : ℝ) ^ (6 / 10 : ℝ) - 1 < (P : ℝ) := 𝔟 _
      have h2 : (1000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hG60.2.2.2.2
      linarith
    have h2Pk : 2 * P ≤ k := by
      have h1 : (2 : ℝ) * (P : ℝ) ≤ (k : ℝ) := by
        have hsplit : (k : ℝ) = (k : ℝ) ^ (6 / 10 : ℝ) * (k : ℝ) ^ (4 / 10 : ℝ) := by
          rw [← 𝒪 hk_pos]; norm_num
        have h2ge : (2 : ℝ) ≤ (k : ℝ) ^ (4 / 10 : ℝ) := by
          have h100 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
          have h1' := 𝒵 (by norm_num) h100 (by norm_num : (0 : ℝ) ≤ 4 / 10)
          have h2' : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← 𝒶,
              ← 𝒹 (by norm_num)]; norm_num
          have h3' : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (4 / 10 : ℝ) := 𝒤 (by norm_num) (by norm_num)
          linarith
        conv_rhs => rw [hsplit]
        nlinarith only [hP_le, h2ge, 𝒭 hk_pos (6 / 10 : ℝ)]
      exact_mod_cast h1
    have hlo2 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) := by
      calc (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((k : ℝ) ^ (6 / 10 : ℝ)) ^ (154 / 100 : ℝ) := 𝒵 hP_pos.le hP_le (by norm_num)
        _ = (k : ℝ) ^ (924 / 1000 : ℝ) := by rw [← 𝒹 hk_pos.le]; congr 1; norm_num
        _ ≤ (k : ℝ) ^ (1 : ℝ) := 𝒤 hk_ge1 (by norm_num)
        _ = (k : ℝ) := 𝒿 _
    have hlo1 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ ((n - k : ℕ) : ℝ) :=
      le_trans hlo2 (by exact_mod_cast (show k ≤ n - k by omega))
    have hlo3 : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) :=
      le_trans hlo2 (by exact_mod_cast (show k ≤ n by omega))
    have hhi : (200000 : ℝ) * (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
      have hk95 : (k : ℝ) ^ (9 / 5 : ℝ) ≤ 8 * (P : ℝ) ^ (3 : ℝ) := by
        have h1 : (k : ℝ) ^ (6 / 10 : ℝ) ≤ 2 * (P : ℝ) := by linarith
        calc (k : ℝ) ^ (9 / 5 : ℝ) = ((k : ℝ) ^ (6 / 10 : ℝ)) ^ (3 : ℝ) := by
              rw [← 𝒹 hk_pos.le]; congr 1; norm_num
          _ ≤ (2 * (P : ℝ)) ^ (3 : ℝ) := 𝒵 (by positivity) h1 (by norm_num)
          _ = (2 : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (3 : ℝ) := 𝓋 (by norm_num) hP_pos.le
          _ = 8 * (P : ℝ) ^ (3 : ℝ) := by norm_num
      have hsplit : (P : ℝ) ^ (305 / 100 : ℝ) = (P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (1 / 20 : ℝ) := by
        rw [← 𝒪 hP_pos]; norm_num
      have h1 : (200000 : ℝ) * (n : ℝ) ≤ 1600000 * (P : ℝ) ^ (3 : ℝ) := by nlinarith only [hn_le, hk95]
      rw [hsplit]
      nlinarith only [h1, hG60.2.2.2.1, 𝒭 hP_pos (3 : ℝ)]
    exact hcontra_P P h2Pk hG60.1 hG60.2.1 hG60.2.2.1 hG60.2.2.2.2 hlo1 hlo2 hlo3 hhi

private lemma range3_exists_prime_dvd :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ (9 / 5 : ℝ) < (n : ℝ) → n < k ^ 3 →
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k := by
  have ht_half : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    𝓬.mpr fun b => 𝔂.mpr ⟨2 * b + 2, fun k hk => by omega⟩
  have hP_gap : ∀ᶠ P : ℕ in atTop, (1000 : ℝ) < (P : ℝ) ^ (1 / 500 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 500 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_gt_atTop (1000 : ℝ))
  have hP_305 : ∀ᶠ P : ℕ in atTop, (27 : ℝ) ≤ (P : ℝ) ^ (1 / 20 : ℝ) := by
    have ht : Tendsto (fun P : ℕ => (P : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop (27 : ℝ))
  filter_upwards [theta_five_eighths_lower, ht_half.eventually prime_exp_sum_bound,
    ht_half.eventually hP_gap, ht_half.eventually hP_305, eventually_ge_atTop (1000 : ℕ)]
    with k hth hexpP hgap h305 hk n hn_gt hn_lt
  by_contra! hno
  set P := k / 2
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  let S := (𝒝 (k / 2) (5 * k / 8)).filter 𝓍
  have hYlo : (P : ℝ) ^ (154 / 100 : ℝ) ≤ (n : ℝ) := by
    have h1 : (P : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k / 2 ≤ k by omega)
    calc (P : ℝ) ^ (154 / 100 : ℝ) ≤ (k : ℝ) ^ (154 / 100 : ℝ) := 𝒵 hP_pos.le h1 (by norm_num)
      _ ≤ (k : ℝ) ^ (9 / 5 : ℝ) := 𝒤 hk_ge1 (by norm_num)
      _ ≤ (n : ℝ) := hn_gt.le
  have hYhi : (n : ℝ) ≤ (P : ℝ) ^ (305 / 100 : ℝ) := by
    have hk_le : (k : ℝ) ≤ 3 * (P : ℝ) := by exact_mod_cast (show k ≤ 3 * (k / 2) by omega)
    have hn_r : (n : ℝ) ≤ (k : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝒶]
      exact_mod_cast hn_lt.le
    have h1 : (k : ℝ) ^ (3 : ℝ) ≤ 27 * (P : ℝ) ^ (3 : ℝ) := by
      calc (k : ℝ) ^ (3 : ℝ) ≤ (3 * (P : ℝ)) ^ (3 : ℝ) := 𝒵 hk_pos.le hk_le (by norm_num)
        _ = (3 : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (3 : ℝ) := 𝓋 (by norm_num) hP_pos.le
        _ = 27 * (P : ℝ) ^ (3 : ℝ) := by norm_num
    have hsplit : (P : ℝ) ^ (305 / 100 : ℝ) = (P : ℝ) ^ (3 : ℝ) * (P : ℝ) ^ (1 / 20 : ℝ) := by
      rw [← 𝒪 hP_pos]; norm_num
    rw [hsplit]
    nlinarith only [hn_r, h1, h305, 𝒭 hP_pos (3 : ℝ)]
  have hexp := hexpP (k / 2) (5 * k / 8) (le_refl _) (by omega) (by omega) (n : ℝ) hYlo hYhi
  -- Lower bound ‖∑_{p ∈ S} log p * e(n / p)‖ ≥ (1/5) * (theta (5*k/8) - theta (k/2))
  have hlower : (1 / 5 : ℝ) * (theta (5 * k / 8) - theta (k / 2)) ≤
      ‖∑ p ∈ S, (𝒞 p : ℂ) * e ((n : ℝ) / (p : ℝ))‖ := by
    have hpt : ∀ p ∈ S, (1 / 5 : ℝ) * 𝒞 p ≤
        (e (-(4 / 5 : ℝ)) * ((𝒞 p : ℂ) * e ((n : ℝ) / (p : ℝ)))).re := by
      intro p hp
      have hp' := 𝒜.mp hp
      have hp_prime : p.Prime := hp'.2
      have hp_Ioc := 𝒩.mp hp'.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog_nn : 0 ≤ 𝒞 (p : ℝ) := 𝓇 (by exact_mod_cast hp_prime.one_le)
      have hkm : k % p ≤ n % p := kummer_mod_le hp_prime (hno p hp_prime (by omega))
      have hkmod : k % p = k - p := by
        rw [𝕟 (by omega), 𝔵 (by omega)]
      have h35 : (3 / 5 : ℝ) ≤ ((n % p : ℕ) : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 : 3 * p ≤ 5 * (k - p) := by omega
        have h2 : 3 * p ≤ 5 * (n % p) := by omega
        have h3 : (3 : ℝ) * (p : ℝ) ≤ 5 * ((n % p : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      have hlt1 : ((n % p : ℕ) : ℝ) / (p : ℝ) < 1 :=
        (div_lt_one hp_pos).mpr (by exact_mod_cast 𝔍 n hp_prime.pos)
      set t : ℝ := ((n % p : ℕ) : ℝ) / (p : ℝ)
      have hre_eq : (e (-(4 / 5 : ℝ)) * ((𝒞 p : ℂ) * e ((n : ℝ) / (p : ℝ)))).re = 𝒞 p * 𝒼 (2 * Real.pi * (t - 4 / 5)) := by
        set q : ℕ := n / p
        have hdiv : (n : ℝ) = (p : ℝ) * (q : ℝ) + ((n % p : ℕ) : ℝ) := by
          exact_mod_cast (𝕯 n p).symm
        have he_eq : e (-(4 / 5 : ℝ)) * e ((n : ℝ) / (p : ℝ)) = e (t - 4 / 5) := by
          rw [← e_add]
          have : -(4 / 5 : ℝ) + (n : ℝ) / (p : ℝ) = (t - 4 / 5) + ((q : ℤ) : ℝ) := by
            dsimp [t]; rw [hdiv]; push_cast; field_simp [hp_pos.ne']; ring
          rw [this, e_add_int]
        have hmul_eq : e (-(4 / 5 : ℝ)) * ((𝒞 p : ℂ) * e ((n : ℝ) / (p : ℝ))) =
            (𝒞 p : ℂ) * e (t - 4 / 5) := by rw [← he_eq]; ring
        rw [hmul_eq]
        unfold e
        rw [show (2 : ℂ) * Real.pi * 𝓂 * ((t - 4 / 5 : ℝ) : ℂ) =
          ((2 * Real.pi * (t - 4 / 5) : ℝ) : ℂ) * 𝓂 by push_cast; ring, 𝓢, ← 𝓠, ← 𝓜]
        simp only [𝔃, 𝓐, 𝔄, 𝓡, 𝓺, mul_zero, zero_mul, 𝓻, mul_one, sub_zero, add_zero]
      rw [hre_eq]
      have hcos_ge : (1 / 5 : ℝ) ≤ 𝒼 (2 * Real.pi * (t - 4 / 5)) := by
        have habs : |t - 4 / 5| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
        have hpi : Real.pi < 315 / 100 := by linarith [𝕱]
        have hx : |2 * Real.pi * (t - 4 / 5)| ≤ 126 / 100 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          nlinarith [abs_nonneg (t - 4 / 5)]
        have hx2 : (2 * Real.pi * (t - 4 / 5)) ^ 2 ≤ (126 / 100 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        linarith [one_sub_sq_div_two_le_cos (2 * Real.pi * (t - 4 / 5))]
      nlinarith only [hcos_ge, hlog_nn]
    have hsum := 𝒳 hpt
    rw [← 𝒸, theta_Ioc_eq (k / 2) (5 * k / 8) (by omega),
      ← 𝓯, ← 𝒸] at hsum
    have hnorm : ‖e (-(4 / 5 : ℝ)) * ∑ p ∈ S, (𝒞 p : ℂ) * e ((n : ℝ) / (p : ℝ))‖ =
        ‖∑ p ∈ S, (𝒞 p : ℂ) * e ((n : ℝ) / (p : ℝ))‖ := by
      rw [norm_mul, norm_e, one_mul]
    exact le_trans hsum (hnorm ▸ 𝔀 _)
  have hk_ge2P : 2 * (P : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  have hPsplit : (P : ℝ) = (P : ℝ) ^ (499 / 500 : ℝ) * (P : ℝ) ^ (1 / 500 : ℝ) := by
    rw [← 𝒪 hP_pos]; norm_num
  have hcontra : (1 / 125 : ℝ) * (P : ℝ) ≤ 2 * (P : ℝ) ^ (499 / 500 : ℝ) := by
    linarith only [hth, hlower, hexp, hk_ge2P]
  conv_lhs at hcontra => rw [hPsplit]
  nlinarith only [hcontra, hgap, 𝒭 hP_pos (499 / 500 : ℝ)]

end Erdos1095H1

theorem e1095_sol_h1 : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1 := by
  unfold OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1
  filter_upwards [Erdos1095H1.range2_exists_prime_dvd, Erdos1095H1.range3_exists_prime_dvd, Č (100000 : ℕ)] with k hr2 hr3 hk n hkn hnk3
  by_cases h1 : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ)
  · exact Erdos1095H1.range1_exists_prime_dvd hk hkn h1
  · by_cases h2 : (n : ℝ) ≤ (k : ℝ) ^ (9 / 5 : ℝ)
    · exact hr2 n hkn (lt_of_not_ge h1) h2
    · exact hr3 n (lt_of_not_ge h2) hnk3
end OMAWrap_H1

-- === H2 (proofs/Erdos1095.erdos_1095.variants.lower_solved.R1.H2.lean) ===
section OMAWrap_H2
-- Step Erdos1095.erdos_1095.variants.lower_solved.R1.H2: hypothesis H2 of reduction Erdos1095.erdos_1095.variants.lower_solved.R1
-- Short-interval prime library adapted from proofs/Mills.exists-prime.R1.H1.lean (one lemma generalized), credit @carterleffen.

/-!
The library below is the merged proof `proofs/Mills.exists-prime.R1.H1.lean` (explicit formula,
zero-density estimate and Vinogradov zero-free region, after Ingham 1937), without its final
theorems. One change: its lemma `È.aen` now stops at the quantitative bound it already proves,
`ψ(k + h) - ψ(k) ≥ h / 2`, and states it for every real `k ≥ X` and every `h ∈ [k^θ, k]`
(`θ < 2/3`), in the form `θ(k + h) - θ(k) ≥ 3h/8` after removing prime powers.

The argument for H2 is at the end of the file. For each `w ∈ (1, k^{1/40}]` count the primes `p` in
`(k/w, (k + k^{3/4})/w]`; then `u = w p` lies in `(k, k + k^{3/4}]` and `⌊k/p⌋ = w - 1`. Such a `p`
exceeds `k^{39/40}`, so different pairs `(w, p)` give different `u`. Each interval has length
`k^{3/4}/w ≥ (k/w)^θ`, so it holds at least `(3/8)(k^{3/4}/w)/log k` primes, and the harmonic sum
`∑_{1<w≤k^{1/40}} 1/w ≥ log k/40 - 1` cancels the `log k`. This gives `≥ (3/640) k^{3/4}` values of `u`.
-/

open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
alias î:=mul_le_mul_of_nonneg_left
alias ą:=mul_le_mul_of_nonneg_right
alias Ĉ:=pow_le_pow_left₀
alias ċ:=norm_nonneg
alias ħ:=div_le_div_iff₀
alias ĕ:=div_le_iff₀
alias ř:=div_le_div_of_nonneg_right
alias Ċ:=abs_of_pos
alias Ď:=mul_le_mul
alias Ş:=div_le_div_of_nonneg_left
alias Ϛ:=finsum_mem_eq_finite_toFinset_sum
alias Ξ:=differentiable_riemannZeta₁
alias ġ:=abs_of_nonneg
alias Ĥ:=le_div_iff₀
alias ĉ:=norm_mul
alias ğ:=le_max_left
alias ī:=le_trans
alias ū:=differentiableAt_id
alias Ģ:=mul_nonneg
alias Ņ:=dist_eq_norm
alias İ:=sub_ne_zero
alias ļ:=le_max_right
alias Ł:=nsmul_eq_mul
alias ὅ:=riemannZeta_ne_zero_of_one_le_re
alias ĩ:=sq_nonneg
alias ŀ:=norm_sum_le
alias ἕ:=abs_sub_abs_le_abs_sub
alias ĝ:=mul_one
alias Χ:=continuous_const
alias Ἴ:=one_div_le_one_div_of_le
alias Ś:=norm_add_le
alias ō:=div_le_one
alias Β:=one_le_pow₀
alias ĸ:=congrArg
alias ὄ:=pow_le_pow_iff_left₀
alias Ŕ:=abs_nonneg
alias Ũ:=norm_sub_le
alias Ἢ:=continuousOn_const
alias Ŝ:=add_le_add
alias Ķ:=pow_pos
alias Ū:=div_nonneg
alias ἰ:=lt_of_lt_of_le
alias ώ:=analyticOrderAt_eq_zero
alias ᾁ:=isOpen_compl_singleton
alias ύ:=smul_eq_mul
alias ὗ:=pow_le_pow_right₀
alias ά:=summable_nat_add_iff
alias ϋ:=mul_assoc
alias ᾡ:=norm_tsum_le_tsum_norm
alias Ŵ:=mul_comm
alias ś:=congrFun
alias Ϟ:=abs_of_neg
alias ί:=tendsto_const_nhds
alias Ἧ:=norm_pos_iff
alias Ὑ:=logDeriv_apply
alias Ῑ:=integrable_exp_neg_mul_sq
alias ų:=le_or_gt
alias ŵ:=add_zero
alias Œ:=one_mul
alias Α:=sub_self
alias ź:=norm_div
alias ŝ:=mul_pow
alias ϐ:=le_of_eq
alias ῢ:=mul_div_cancel_left₀
alias ᾮ:=div_eq_mul_one_div
alias 𝔩:=differentiableAt_riemannZeta
alias Ŭ:=mul_pos
alias ὂ:=abs_sub_comm
alias Ὢ:=mul_div_assoc
alias Ἇ:=norm_zero
alias ᾃ:=div_eq_mul_inv
alias ϟ:=zero_add
alias ώ:=one_div
alias 𝕾:=add_sub_cancel_left
alias ſ:=abs_neg
alias 𝖅:=intervalIntegrable_const
alias Ϻ:=sub_zero
alias ῄ:=mul_one_div_cancel
alias ῇ:=div_mul_eq_mul_div
alias ἶ:=pow_nonneg
alias ὤ:=mul_ne_zero
alias ῡ:=measurableSet_Ioi
alias ὡ:=le_abs_self
alias k7:=finsum_eq_sum_of_support_subset
alias ἲ:=norm_pow
alias lg:=le_of_mul_le_mul_left
alias ᾰ:=finsum_nonneg
alias l6:=tendsto_natCast_atTop_atTop
alias ᾄ:=pow_ne_zero
alias ἀ:=div_pow
alias Ί:=dist_zero_right
alias ma:=continuous_iff_continuousAt
alias mg:=riemannZeta_eq_inv_sub_mul
alias 𝔱:=div_div_eq_mul_div
alias ῧ:=eq_or_lt_of_le
alias Ἅ:=div_pos
alias m3:=mem_ball_zero_iff
alias m4:=isLittleO_log_rpow_atTop
alias m5:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias ᾥ:=mul_one_div
alias Ἔ:=map_sum
alias Ά:=lt_div_iff₀
alias nb:=harmonic_le_one_add_log
alias nm:=differentiableAt_const
alias ᾂ:=isOpen_lt
alias n3:=closure_ball
alias Ἦ:=abs_mul
alias ᾠ:=sub_nonneg
alias Ὓ:=pow_succ
alias og:=zeta_eq_tsum_one_div_nat_add_one_cpow
alias ῃ:=sub_eq_zero
alias ἷ:=pow_mul
alias Ὁ:=pow_add
alias oz:=logDeriv_congr_nhds
alias o0:=analyticOrderAt_mul
alias o9:=tendsto_zero_iff_norm_tendsto_zero
alias 𝕮:=tsum_mul_left
alias pn:=integral_rpow
alias 𝔮:=hasDerivAt_id
alias pq:=dist_triangle
alias 𝕸:=continuous_id
alias p7:=riemannZeta_ne_zero_of_one_lt_re
alias ᾧ:=neg_div
alias qa:=mul_div_cancel₀
alias ὶ:=map_mul
alias qc:=div_mul_cancel₀
alias qj:=LSeries_one_mul_Lseries_moebius
alias qm:=one_le_mul_of_one_le_of_one_le
alias qs:=norm_sub_norm_le
alias qt:=measurable_const
alias qy:=hasDerivAt_ofReal_cpow_const
alias 𝕹:=zero_lt_one
alias q8:=slope_def_field
alias q9:=pow_sum_div_card_le_sum_pow
alias ra:=norm_prod
alias 𝔬:=mul_eq_zero
alias rd:=integrableOn_Ioi_rpow_of_lt
alias rn:=LSeries_one_eq_riemannZeta
alias ro:=sub_eq_add_neg
alias rp:=mul_div_assoc'
alias 𝕲:=neg_abs_le
alias 𝔣:=div_eq_iff
alias se:=riemannZeta_one_ne_zero
alias ᾞ:=one_pow
alias 𝕶:=neg_zero
alias sh:=mul_lt_mul_of_pos_right
alias Ῐ:=lt_or_ge
alias sj:=logDeriv_prod
alias sm:=le_of_forall_pos_le_add
alias sn:=integral_complex_ofReal
alias 𝖇:=div_neg
alias su:=div_le_div₀
alias s3:=tendsto_rpow_neg_atTop
alias s4:=convex_halfSpace_re_gt
alias s5:=analyticOn_riemannZeta
alias tf:=logDeriv_mul
alias tg:=logDeriv_div
alias th:=finsum_mem_coe_finset
alias ti:=dslope_of_ne
alias ub:=tendsto_nhds_unique
alias uc:=one_div_pos
alias Ᾱ:=mul_add
alias ῥ:=abs_pos
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą
section
namespace Ä
open Finset
def Ú (k s:ℕ) (x:Fin s → ℤ):Fin k → ℤ:=λ j ↦ ∑ i,x i^(j.val+1)
abbrev ï (s:ℕ) (A:Finset ℤ):Finset (Fin s → ℤ):=ϻ λ _:Fin s ↦ A
def J (k s:ℕ) (A:Finset ℤ):ℕ:=
 ((ï s A ×ˢ ï s A).filter λ b ↦ Ú k s b.1=Ú k s b.2).card
def ŗ (k s:ℕ) (A:Finset ℤ) (h:Fin k → ℤ):ℕ:=((ï s A).filter λ x ↦ Ú k s x=h).card
lemma 𝓒 (k s:ℕ) (A:Finset ℤ) (g:(Fin k → ℤ) → ℕ):
  ∑ h∈(ï s A).image (Ú k s),ŗ k s A h*g h=∑ x∈ï s A,g (Ú k s x):=by
 classical
 rw[ ←  ὢ (s:=ï s A) (t:=(ï s A).image (Ú k s))
  (g:=Ú k s) (λ x d ↦ ὃ _ d)]
 apply û rfl
 intro h _
 rw[û rfl (g:=λ _ ↦ g h) (λ x d ↦ by rw[(ú.mp d).2]),
  ķ,ύ,ŗ]
lemma 𝓙 (k s:ℕ) (A:Finset ℤ) (m:Fin k → ℤ):
  ((ï s A ×ˢ ï s A).filter λ j ↦ Ú k s j.1-Ú k s j.2=m).card=
   ∑ x∈ï s A,ŗ k s A (Ú k s x-m):=by
 classical
 rw[ῌ,ἦ]
 apply û rfl
 intro x _
 rw[ŗ,ῌ]
 apply û rfl
 intro y _
 congr 1
 apply propext
 constructor
 ·intro h; rw[ ←  h]; abel
 ·intro h; rw[h]; abel
lemma aq7 (k s:ℕ) (A:Finset ℤ):
  J k s A=∑ h∈(ï s A).image (Ú k s),ŗ k s A h^2:=by
 have c:=𝓙 k s A 0
 simp only[Ϻ,ῃ] at c
 rw[J,c, ←  𝓒 k s A (λ h ↦ ŗ k s A h)]
 apply û rfl; intro h _; ring
lemma am3 {k s:ℕ} {A:Finset ℤ} {h:Fin k → ℤ} (f:h∉(ï s A).image (Ú k s)):
  ŗ k s A h=0:=by
 rw[ŗ,n8,qn]
 intro x j d
 exact f (d ▸ ὃ _ j)
lemma x5 (k s:ℕ) (A:Finset ℤ) (m:Fin k → ℤ):
  ((ï s A ×ˢ ï s A).filter λ E ↦ Ú k s E.1-Ú k s E.2=m).card ≤ J k s A:=by
 classical
 set H:=(ï s A).image (Ú k s) with K
 rw[𝓙, ←  𝓒 k s A (λ h ↦ ŗ k s A (h-m)),aq7]
 have G:∑ h∈H,ŗ k s A (h-m)^2 ≤ ∑ h∈H,ŗ k s A h^2:=by
  have B:ᾪ (λ h:Fin k → ℤ ↦ h-m) H:=λ a _ b _ D ↦ by
   simpa using D
  rw[ ←  py (f:=λ h ↦ ŗ k s A h^2) (g:=λ h ↦ h-m) B]
  calc ∑ h∈H.image (λ h ↦ h-m),ŗ k s A h^2
     ≤  ∑ h∈H.image (λ h ↦ h-m) ∪ H,ŗ k s A h^2:=
        Finset.sum_le_sum_of_subset q5
   _ = ∑ h∈H,ŗ k s A h^2:=by
       symm
       apply Finset.sum_subset Finset.subset_union_right
       intro h _ L
       rw[am3 L]; simp
 have C:∀ h∈H,2*(ŗ k s A h*ŗ k s A (h-m)) ≤ 
   ŗ k s A h^2+ŗ k s A (h-m)^2:=by
  intro h _
  nlinarith[ĩ ((ŗ k s A h:ℤ)-ŗ k s A (h-m))]
 have M:=đ C
 rw[ ←  Ħ,ἁ] at M
 rw[ ←  K]
 omega
section Newton
variable {F:Type*} [Field F]
lemma ac9 {k:ℕ} (G:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  {u v:Fin k → F} (h:∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=∑ i,v i^j):
  ∀ j ≤ k,(univ.val.map u).esymm j=(univ.val.map v).esymm j:=by
 intro j
 induction j using Nat.strong_induction_on with
 | _ j ih=>
  intro E
  rcases ό j with rfl | B
  ·simp[Multiset.esymm]
  have z:∀ w:Fin k → F,(j:F)*(univ.val.map w).esymm j=(-1)^(j+1)*
    ∑ a∈antidiagonal j with a.1<j,
     (-1)^a.1*(univ.val.map w).esymm a.1*∑ i,w i^a.2:=by
   intro w
   have:=ĸ (MvPolynomial.aeval w) (MvPolynomial.mul_esymm_eq_sum (Fin k) F j)
   simp only[ὶ,Ἔ,map_pow,map_neg,map_one,map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.psum,MvPolynomial.aeval_X] at this
   exact this
  have e:(j:F)*(univ.val.map u).esymm j=(j:F)*(univ.val.map v).esymm j:=by
   rw[z u,z v]
   congr 1
   apply û rfl
   intro a D
   rw[ú,Finset.HasAntidiagonal.mem_antidiagonal] at D
   rw[ih a.1 D.2 (by omega),h a.2 (by omega) (by omega)]
  exact mul_left_cancel₀ (G j B E) e
lemma abb {k:ℕ} (A:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  {u v:Fin k → F} (h:∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=∑ i,v i^j):
  univ.val.map u=univ.val.map v:=by
 have q:((univ.val.map u).map λ t ↦ rr-Polynomial.C t).prod=
   ((univ.val.map v).map λ t ↦ rr-Polynomial.C t).prod:=by
  rw[oe,oe]
  simp only[Multiset.card_map,Finset.card_val,ύ,ᾩ]
  apply û rfl
  intro j x
  rw[ac9 A h j (by simpa [𝔴] using x)]
 have:=ĸ Polynomial.roots q
 rwa[nk,nk] at this
lemma v3 {k:ℕ} (H:∀ j:ℕ,0<j → j ≤ k → (j:F)≠0)
  (U:Finset (Fin k → F)) (c:ℕ → F)
  (G:∀ u∈U,∀ j:ℕ,0<j → j ≤ k → ∑ i,u i^j=c j):U.card ≤ k.factorial:=by
 classical
 rcases U.eq_empty_or_nonempty with rfl | ⟨A,C⟩
 ·simp
 have K:U.image Έ ⊆ (Έ A).permutations.toFinset:=by
  intro l E
  rw[Ŧ] at E
  obtain ⟨u,J,rfl⟩:=E
  rw[List.mem_toFinset,List.mem_permutations, ←  Multiset.coe_eq_coe, ←  Fin.univ_val_map,
    ←  Fin.univ_val_map]
  exact abb H
   (λ j B D ↦ (G u J j B D).trans (G A C j B D).symm)
 calc U.card=(U.image Έ).card:=
       (Finset.card_image_of_injective _ List.ofFn_injective).symm
  _ ≤ (Έ A).permutations.toFinset.card:=Ž K
  _ ≤ (Έ A).permutations.length:=List.toFinset_card_le _
  _=k.factorial:=by rw[List.length_permutations,List.length_ofFn]
end Newton
lemma afx (a b:ℤ) (j:ℕ):b^2∣(a+b)^j-a^j-j*a^(j-1)*b:=by
 obtain ⟨q,k⟩:=Polynomial.binomExpansion (rr^j:Polynomial ℤ) a b
 simp only[Polynomial.eval_pow,Polynomial.eval_X,Polynomial.derivative_X_pow,
  Polynomial.eval_mul,Polynomial.eval_C] at k
 exact ⟨q,by rw[k]; ring⟩
lemma ali {p:ℕ} (hp:p.Prime) {k:ℕ} (X:k<p) {m:ℕ} (hm:1 ≤ m)
  {u w:Fin k → ℤ} (H:∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)
  (hσ:∀ j:ℕ,0<j → j ≤ k → 
   (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j):
  ∀ i,(p:ℤ)∣w i:=by
 have:=Fact.mk hp
 have U:∀ j:ℕ,0<j → j ≤ k → (p:ℤ)∣∑ i,(j:ℤ)*u i^(j-1)*w i:=by
  intro j J L
  have R:=hσ j J L
  have S:(p:ℤ)^(m+1)∣∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-
    j*u i^(j-1)*((p:ℤ)^m*w i)):=by
   apply Finset.dvd_sum
   intro i _
   refine dvd_trans ?_ (afx (u i) ((p:ℤ)^m*w i) j)
   rw[ŝ, ←  ἷ]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have A:∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j=
    ∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-j*u i^(j-1)*((p:ℤ)^m*w i))+
    (p:ℤ)^m*∑ i,(j:ℤ)*u i^(j-1)*w i:=by
   rw[Ħ, ←  Ἡ, ←  ἁ]
   apply û rfl
   intro i _
   ring
  rw[A] at R
  have Q:=(dvd_add_right S).mp R
  rw[Ὓ] at Q
  exact (mul_dvd_mul_iff_left (ᾄ m (by exact_mod_cast hp.ne_zero))).mp Q
 have B:𝔤 λ i ↦ (u i:ZMod p):=by
  intro i j E
  by_contra D
  apply H i j D
  rw[ ←  ῒ]
  push_cast
  exact ῃ.mpr E
 have Y:∀ e:Fin k,∑ i,(u i:ZMod p)^(e:ℕ)*(w i:ZMod p)=0:=by
  intro e
  have:=U (e+1) (by omega) (by omega)
  rw[ ←  ῒ] at this
  push_cast at this
  try simp only[oo] at this
  have D:((e:ℕ)+1:ZMod p)≠0:=by
   have T:(((e:ℕ)+1:ℕ):ZMod p)≠0:=by
    rw[Ne,qz]
    intro G
    have:=ἵ (by omega) G
    omega
   exact_mod_cast T
  simp_rw[ϋ] at this
  rw[ ←  Ħ] at this
  exact (𝔬.mp this).resolve_left D
 have C:(Matrix.vandermonde λ i ↦ (u i:ZMod p)).transpose.det≠0:=by
  rw[Matrix.det_transpose,Matrix.det_vandermonde]
  apply 𝕬.mpr
  intro i _
  apply 𝕬.mpr
  intro j W
  exact İ.mpr (λ h ↦ (Υ (Finset.mem_Ioi.mp W)) (B h))
 have K:Matrix.mulVec (Matrix.vandermonde λ i ↦ (u i:ZMod p)).transpose
   (λ i ↦ (w i:ZMod p))=0:=by
  ext e
  simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply,
   om]
  exact Y e
 have ñ:=Matrix.eq_zero_of_mulVec_eq_zero C K
 intro i
 have O:=ś ñ i
 simp only[om] at O
 rwa[ῒ] at O
lemma afy (k:ℕ):∑ j:Fin k,(k-1-j.val)=k*(k-1)/2:=by
 rw[md (λ j ↦ k-1-j) k,q4 (λ j ↦ j) k,
  Finset.sum_range_id]
lemma ajj {p:ℕ} (hp:p.Prime) {k:ℕ} (hpk:k<p) (I:Finset ℤ)
  (hI:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b → a=b) (c:Fin k → ℤ):
  ((ï k I).filter λ u ↦ (∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)∧
    ∀ j:Fin k,(p:ℤ)^(j.val+1)∣Ú k k u j-c j).card ≤ 
   k.factorial*p^(k*(k-1)/2):=by
 classical
 have:=Fact.mk hp
 have zc:(0:ℤ)<p:=by exact_mod_cast hp.pos
 set U := (ï k I).filter λ u ↦ (∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j)∧
       ∀ j:Fin k,(p:ℤ)^(j.val+1)∣Ú k k u j-c j with hU
 set e:(Fin k → ℤ) → (Fin k → ℤ):=λ u j ↦ 
  ((Ú k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val) with he
 set H:=ϻ λ j:Fin k ↦ Finset.Ico (0:ℤ) ((p:ℤ)^(k-1-j.val))
  with O
 have ae8:U.image e ⊆ H:=by
  intro b hb
  rw[Ŧ] at hb
  obtain ⟨u,_,rfl⟩:=hb
  rw[O,ὲ]
  intro j
  rw[Ἳ]
  have hq:(0:ℤ)<(p:ℤ)^(k-1-j.val):=Ķ zc _
  exact ⟨𝖁 _ hq.ne',oq _ hq⟩
 have Y:H.card=p^(k*(k-1)/2):=by
  rw[O,𝔪]
  simp only[Int.card_Ico,Ϻ]
  rw[ ←  afy, ←  𝖂]
  apply o6 rfl
  intro j _
  rw[ ←  rx,𝖃]
 have yu:∀ b∈U.image e,(U.filter λ u ↦ e u=b).card ≤ k.factorial:=by
  intro b _
  set S:=U.filter λ u ↦ e u=b with hFb
  set r:(Fin k → ℤ) → (Fin k → ZMod p):=λ u i ↦ (u i:ZMod p) with hr
  have azp:∀ u∈S,∀ v∈S,∀ j:Fin k,
    (p:ℤ)^k∣Ú k k v j-Ú k k u j:=by
   intro u D v C j
   rw[hFb,ú] at D C
   have hdu:=(ú.mp D.1).2.2 j
   have hdv:=(ú.mp C.1).2.2 j
   have am5:((Ú k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val)=
     ((Ú k k v j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val):=by
    have h1:=ś D.2 j
    have h2:=ś C.2 j
    simp only[he] at h1 h2
    rw[h1,h2]
   have hd:=Int.ModEq.dvd am5
   have R:(p:ℤ)^k=(p:ℤ)^(j.val+1)*(p:ℤ)^(k-1-j.val):=by
    rw[ ←  Ὁ]; congr 1; omega
   rw[R]
   have e1:=nr hdu
   have e2:=nr hdv
   have:Ú k k v j-Ú k k u j=(p:ℤ)^(j.val+1)*
     ((Ú k k v j-c j)/(p:ℤ)^(j.val+1)-
      (Ú k k u j-c j)/(p:ℤ)^(j.val+1)):=by
    rw[mul_sub,e1,e2]; ring
   rw[this]
   exact mul_dvd_mul_left _ hd
  have V:ᾪ r S:=by
   intro u D v C a3g
   have B:u∈U:=(ú.mp D).1
   have aat:∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j:=
    (ú.mp B).2.1
   have X:∀ i,(p:ℤ)∣v i-u i:=by
    intro i
    have:=ś a3g i
    simp only[hr] at this
    rw[ ←  ῒ]
    push_cast
    rw[this,Α]
   have a3h:∀ m:ℕ,1 ≤ m → m ≤ k → ∀ i,(p:ℤ)^m∣v i-u i:=by
    intro m hm1
    induction m,hm1 using Nat.le_induction with
    | base=>intro _; simpa using X
    | succ m hm ih=>
     intro Q
     have ih':=ih (by omega)
     set w:Fin k → ℤ:=λ i ↦ (v i-u i)/(p:ℤ)^m with hw
     have L:∀ i,v i=u i+(p:ℤ)^m*w i:=by
      intro i
      simp only[hw]
      rw[nr (ih' i)]; ring
     have hσ:∀ j:ℕ,0<j → j ≤ k → 
       (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j:=by
      intro j J K
      have h:=azp u D v C ⟨j-1,by omega⟩
      simp only[Ú] at h
      rw[show j-1+1=j by omega] at h
      simp_rw[ ←  L]
      exact dvd_trans (pow_dvd_pow _ Q) h
     have T:=ali hp hpk (by omega) aat hσ
     intro i
     rw[L i,𝕾,Ὓ]
     exact mul_dvd_mul_left _ (T i)
   funext i
   rcases ό k with G | G
   ·subst G; exact Fin.elim0 i
   have R:=a3h k G ì i
   have W:u i∈I:=ὲ.mp (ú.mp B).1 i
   have hvU:v∈U:=(ú.mp C).1
   have hvi:v i∈I:=ὲ.mp (ú.mp hvU).1 i
   exact (hI _ hvi _ W R).symm
  rw[ ←  qo V]
  set c':ℕ → ZMod p:=λ j ↦ if h:j-1<k then (c ⟨j-1,h⟩:ZMod p) else 0 with hc'
  apply v3 (F:=ZMod p) _ _ c'
  ·intro v C j J K
   rw[Ŧ] at C
   obtain ⟨u,D,rfl⟩:=C
   have B:u∈U:=(ú.mp D).1
   have hd:=(ú.mp B).2.2 ⟨j-1,by omega⟩
   have A:(p:ℤ)∣Ú k k u ⟨j-1,by omega⟩-c ⟨j-1,by omega⟩:=
    dvd_trans (dvd_pow_self _ (by omega)) hd
   rw[ ←  ῒ,Int.cast_sub,ῃ] at A
   simp only[Ú] at A
   rw[show j-1+1=j by omega] at A
   push_cast at A
   simp only[hr,hc',dif_pos (show j-1<k by omega)]
   exact A
  ·intro j J K
   rw[Ne,qz]
   intro aq8
   have:=ἵ J aq8
   omega
 calc U.card ≤ k.factorial*(U.image e).card:=ᾭ U _ yu
  _ ≤ k.factorial*H.card:=Ὕ _ (Ž ae8)
  _=k.factorial*p^(k*(k-1)/2):=by rw[Y]
lemma ῷ {s:ℕ} (x:Fin s → ℤ) (c:ℤ) (j:ℕ):
  ∑ i,(x i+c)^j=∑ l∈Ó (j+1),(∑ i,x i^l)*c^(j-l)*(j.choose l):=by
 simp_rw[add_pow,Ἱ]
 rw[ϱ]
lemma aiv {s k:ℕ} {x y:Fin s → ℤ}
  (h:∀ l:ℕ,0<l → l ≤ k → ∑ i,x i^l=∑ i,y i^l) (c:ℤ):
  ∀ j:ℕ,j ≤ k → ∑ i,(x i+c)^j=∑ i,(y i+c)^j:=by
 intro j u
 rw[ῷ,ῷ]
 apply û rfl
 intro l q
 rw[ŏ] at q
 rcases ό l with rfl | d
 ·simp
 ·rw[h l d (by omega)]
lemma zi {k s:ℕ} (x y:Fin s → ℤ) (c:ℤ):
  Ú k s (λ i ↦ x i+c)=Ú k s (λ i ↦ y i+c)↔Ú k s x=Ú k s y:=by
 have d:∀ (x y:Fin s → ℤ) (c:ℤ),Ú k s x=Ú k s y → 
   Ú k s (λ i ↦ x i+c)=Ú k s (λ i ↦ y i+c):=by
  intro x y c D
  funext j
  have h:∀ l:ℕ,0<l → l ≤ k → ∑ i,x i^l=∑ i,y i^l:=by
   intro l B q
   have:=ś D ⟨l-1,by omega⟩
   simp only[Ú] at this
   rwa[show l-1+1=l by omega] at this
  exact aiv h c (j.val+1) j.isLt
 constructor
 ·intro A
  have:=d _ _ (-c) A
  simpa using this
 ·exact d x y c
section Fourier
open Complex
def Ŋ (k:ℕ) (x:ℤ):Fin k → ℤ:=λ j ↦ x^(j.val+1)
lemma 𝔡 (k s:ℕ) (x:Fin s → ℤ):Ú k s x=∑ i,Ŋ k (x i):=by
 funext j
 simp[Ú,Ŋ,pz]
noncomputable def ŋ (M:ℕ) {k:ℕ} (a:Fin k → ℕ) (n:Fin k → ℤ):ℂ:=
 ϙ (2*Ē*I*(((∑ j,(a j:ℤ)*n j:ℤ):ℂ)/M))
lemma ὒ (M:ℕ) {k:ℕ} (a:Fin k → ℕ) (n j:Fin k → ℤ):
  ŋ M a (n+j)=ŋ M a n*ŋ M a j:=by
 unfold ŋ
 rw[ ←  ῐ]
 congr 1
 simp only[𝕭,Ᾱ,ἁ]
 push_cast
 ring
lemma auc (M:ℕ) {k:ℕ} (a:Fin k → ℕ):ŋ M a 0=1:=by
 simp[ŋ]
lemma au8 (M:ℕ) {k:ℕ} (a:Fin k → ℕ) (n:Fin k → ℤ):
  ŋ M a (-n)=(Ø ℂ) (ŋ M a n):=by
 unfold ŋ
 rw[ ←  m2]
 congr 1
 simp only[ru,mul_neg,𝖈,ὶ,map_div₀,map_natCast,
  map_intCast,lr,n1,map_ofNat]
 push_cast
 ring
lemma au9 (M:ℕ) {k:ℕ} (a:Fin k → ℕ) {ι:Type*} (t:Finset ι) (v:ι → Fin k → ℤ):
  ŋ M a (∑ i∈t,v i)=∏ i∈t,ŋ M a (v i):=by
 classical
 refine n7 t ?_ ?_
 ·simp[auc]
 ·intro i t d g
  rw[έ d,os d,ὒ,g]
lemma alj (M:ℕ) (N:0<M) (m:ℤ):
  ∑ b∈Ó M,ϙ (2*Ē*I*((((b:ℤ)*m:ℤ):ℂ)/M))=
   if (M:ℤ)∣m then (M:ℂ) else 0:=by
 have A:(M:ℂ)≠0:=by exact_mod_cast N.ne'
 obtain ⟨z,ñ⟩:∃ z,z=ϙ (2*Ē*I*((m:ℂ)/M)):=⟨_,rfl⟩
 have B:∀ b:ℕ,ϙ (2*Ē*I*((((b:ℤ)*m:ℤ):ℂ)/M))=z^b:=by
  intro b
  rw[ñ, ←  n9]
  congr 1
  push_cast
  ring
 simp_rw[B]
 have E:(2*Ē*I:ℂ)≠0:=by simp[qd,Complex.I_ne_zero]
 split_ifs with G
 ·obtain ⟨t,rfl⟩:=G
  have:z=1:=by
   rw[ñ,ke]
   refine ⟨t, ?_⟩
   push_cast
   rw[ῢ _ A]
   ring
  simp[this]
 ·have J:z≠1:=by
   intro H
   rw[ñ,ke] at H
   obtain ⟨t,O⟩:=H
   apply G
   refine ⟨t, ?_⟩
   have K:(2*Ē*I)*((m:ℂ)/M)=(2*Ē*I)*t:=by rw[O]; ring
   have F:=mul_left_cancel₀ E K
   rw[𝔣 A] at F
   have L:((m:ℤ):ℂ)=(((M:ℤ)*t:ℤ):ℂ):=by rw[F]; push_cast; ring
   exact_mod_cast L
  have D:z^M=1:=by
   rw[ñ, ←  n9,ke]
   refine ⟨m, ?_⟩
   rw[Ŵ,ϋ,qc _ A]
   ring
  rw[geom_sum_eq J,D,Α,zero_div]
lemma aud (M:ℕ) (A:0<M) {k:ℕ} (n:Fin k → ℤ):
  ∑ a∈ϻ (λ _:Fin k ↦ Ó M),ŋ M a n=
   if ∀ j,(M:ℤ)∣n j then (M:ℂ)^k else 0:=by
 have q:∀ a:Fin k → ℕ,ŋ M a n=
   ∏ j,ϙ (2*Ē*I*(((((a j:ℕ):ℤ)*n j:ℤ):ℂ)/M)):=by
  intro a
  unfold ŋ
  rw[ ←  Complex.exp_sum]
  congr 1
  push_cast
  rw[ϸ,Ħ]
 simp_rw[q]
 rw[ ←  Ῠ (λ _:Fin k ↦ Ó M)
  (λ j b ↦ ϙ (2*Ē*I*(((((b:ℕ):ℤ)*n j:ℤ):ℂ)/M)))]
 simp_rw[alj M A]
 rw[Fintype.prod_ite_zero]
 split_ifs <;> simp
def ů {β:Type*} (k s:ℕ) (U:Finset β) (g:β → Fin k → ℤ) (B:Finset ℤ):ℕ:=
 (((U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B)).filter λ q ↦ 
  g q.1.1+Ú k s q.2.1=g q.1.2+Ú k s q.2.2).card
noncomputable def Ὃ (M:ℕ) {k:ℕ} {β:Type*} (U:Finset β) (g:β → Fin k → ℤ)
  (a:Fin k → ℕ):ℂ:=
 ∑ u∈U,ŋ M a (g u)
noncomputable def š (M k:ℕ) (B:Finset ℤ) (a:Fin k → ℕ):ℂ:=∑ x∈B,ŋ M a (Ŋ k x)
lemma am6 (M k s:ℕ) (B:Finset ℤ) (a:Fin k → ℕ):
  ∑ x∈ï s B,ŋ M a (Ú k s x)=š M k B a^s:=by
 simp_rw[𝔡,au9]
 rw[š, ←  Fin.prod_const,Ῠ]
lemma zs {α:Type*} (t:Finset α) (f:α → ℂ):
  ∑ q∈t ×ˢ t,f q.1*(Ø ℂ) (f q.2)=
   (∑ x∈t,f x)*(Ø ℂ) (∑ x∈t,f x):=by
 rw[ἦ,Ἔ,ὕ]
lemma ahe (M:ℕ) (E:0<M) {β:Type*} (k s:ℕ) (U:Finset β)
  (g:β → Fin k → ℤ) (B:Finset ℤ)
  (G:∀ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),∀ j,
   |(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j|<M):
  (ů k s U g B:ℂ)*(M:ℂ)^k=
   ∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    Ὃ M U g a*(Ø ℂ) (Ὃ M U g a)*
     (š M k B a^s*(Ø ℂ) (š M k B a^s)):=by
 classical
 have J:(ů k s U g B:ℂ)*(M:ℂ)^k=
   ∑ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    ŋ M a (g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)):=by
  rw[ů,ῌ]
  push_cast
  rw[Ἱ]
  apply û rfl
  intro q H
  rw[aud M E]
  have A:(∀ j,(M:ℤ)∣(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j)↔
    g q.1.1+Ú k s q.2.1=g q.1.2+Ú k s q.2.2:=by
   constructor
   ·intro h
    rw[ ←  ῃ]
    funext j
    exact qx (h j) (G q H j)
   ·intro h j
    rw[h,Α]
    exact dvd_zero _
  by_cases h:g q.1.1+Ú k s q.2.1=g q.1.2+Ú k s q.2.2
  ·rw[ô h,ô (A.mpr h),Œ]
  ·rw[ã h,ã (mt A.mp h),þ]
 rw[J,ϱ]
 apply û rfl
 intro a _
 have C:∀ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),
   ŋ M a (g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2))=
    (ŋ M a (g q.1.1)*(Ø ℂ) (ŋ M a (g q.1.2)))*
     (ŋ M a (Ú k s q.2.1)*(Ø ℂ) (ŋ M a (Ú k s q.2.2))):=by
  intro q _
  rw[ro,ὒ,ὒ,au8,ὒ,ὶ]
  ring
 rw[û rfl C,ἦ]
 simp only[]
 rw[ ←  ὕ,
  zs U (λ u ↦ ŋ M a (g u)),
  zs (ï s B) (λ x ↦ ŋ M a (Ú k s x)),am6,Ὃ]
lemma yq (M:ℕ) (d:0<M) {β:Type*} (k s:ℕ) (U:Finset β)
  (g:β → Fin k → ℤ) (B:Finset ℤ)
  (z:∀ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),∀ j,
   |(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j|<M):
  (ů k s U g B:ℝ)*(M:ℝ)^k=
   ∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    ‖Ὃ M U g a‖^2*‖š M k B a‖^(2*s):=by
 have h:=ahe M d k s U g B z
 simp_rw[ῦ,ἲ] at h
 apply Complex.ofReal_injective
 push_cast
 rw[h]
 apply û rfl
 intro a _
 push_cast
 ring
lemma ajk {β:Type*} (k s:ℕ) (hs:1 ≤ s) (U:Finset β) (g:β → Fin k → ℤ)
  (B:Finset ℤ) (p:ℕ) (hp:0<p) (z:ℤ → ℕ) (S:∀ x∈B,z x<p):
  ů k s U g B ≤ p^(2*s-1)*∑ r∈Ó p,ů k s U g (B.filter λ x ↦ z x=r):=by
 classical
 obtain ⟨M,J⟩:∃ M:ℕ,M=(∑ q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B),
   ∑ j,((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs)+1:=⟨_,rfl⟩
 have P:0<M:=by rw[J]; exact Nat.succ_pos _
 have C:∀ V ⊆ B,∀ q∈(U ×ˢ U) ×ˢ (ï s V ×ˢ ï s V),∀ j,
   |(g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j|<M:=by
  intro V D q E j
  have G:q∈(U ×ˢ U) ×ˢ (ï s B ×ˢ ï s B):=by
   simp only[Ň,ὲ] at E ⊢
   exact ⟨E.1,λ i ↦ D (E.2.1 i),λ i ↦ D (E.2.2 i)⟩
  have h1:((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs ≤ 
    ∑ j,((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs:=
   𝖆
    (f:=λ j ↦ ((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs)
    (λ _ _ ↦ ῑ _) (𝔭 j)
  have h2:=𝖆
   (f:=λ q:(β × β) × ((Fin s → ℤ) × (Fin s → ℤ)) ↦ 
    ∑ j,((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs)
   (λ _ _ ↦ ῑ _) G
  try simp only at h2
  rw[Int.abs_eq_natAbs]
  have:((g q.1.1+Ú k s q.2.1-(g q.1.2+Ú k s q.2.2)) j).natAbs<M:=by omega
  exact_mod_cast this
 have O:=yq M P k s U g B (C B (subset_refl _))
 have L:∀ r∈Ó p,(ů k s U g (B.filter λ x ↦ z x=r):ℝ)*(M:ℝ)^k=
   ∑ a∈ϻ (λ _:Fin k ↦ Ó M),
    ‖Ὃ M U g a‖^2*‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s):=
  λ r _ ↦ yq M P k s U g _ (C _ (r7 _ _))
 have x6:(0:ℝ)<(p:ℝ)^(2*s-1):=Ķ (by exact_mod_cast hp) _
 have X:∀ a:Fin k → ℕ,‖š M k B a‖^(2*s) ≤ 
   (p:ℝ)^(2*s-1)*∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s):=by
  intro a
  have Z:š M k B a=∑ r∈Ó p,š M k (B.filter λ x ↦ z x=r) a:=by
   unfold š
   exact (ὢ (g:=z)
    (λ x hx ↦ ŏ.mpr (S x hx)) _).symm
  have R:‖š M k B a‖ ≤ ∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖:=by
   rw[Z]; exact ŀ _ _
  have W:=q9 (s:=Ó p)
   (f:=λ r ↦ ‖š M k (B.filter λ x ↦ z x=r) a‖) (λ _ _ ↦ ċ _) (2*s-1)
  rw[Ἥ,show 2*s-1+1=2*s by omega,
   ĕ x6] at W
  calc ‖š M k B a‖^(2*s)
     ≤  (∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖)^(2*s):=
        Ĉ (ċ _) R _
   _ ≤ _:=by linarith[W]
 have H:(0:ℝ)<(M:ℝ)^k:=Ķ (by exact_mod_cast P) _
 have K:(ů k s U g B:ℝ)*(M:ℝ)^k ≤ 
   ((p^(2*s-1)*∑ r∈Ó p,ů k s U g (B.filter λ x ↦ z x=r):ℕ):ℝ)*
    (M:ℝ)^k:=by
  rw[O]
  calc ∑ a∈ϻ (λ _:Fin k ↦ Ó M),‖Ὃ M U g a‖^2*‖š M k B a‖^(2*s)
    ≤ ∑ a∈ϻ (λ _:Fin k ↦ Ó M),‖Ὃ M U g a‖^2*
        ((p:ℝ)^(2*s-1)*
         ∑ r∈Ó p,‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s)):=
        đ (λ a _ ↦ î (X a) (by positivity))
   _ = ∑ a∈ϻ (λ _:Fin k ↦ Ó M),∑ r∈Ó p,(p:ℝ)^(2*s-1)*
         (‖Ὃ M U g a‖^2*‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s)):=by
       apply û rfl
       intro a _
       rw[Ħ,Ħ]
       apply û rfl
       intro r _
       ring
   _ = ∑ r∈Ó p,(p:ℝ)^(2*s-1)*∑ a∈ϻ (λ _:Fin k ↦ Ó M),
         ‖Ὃ M U g a‖^2*‖š M k (B.filter λ x ↦ z x=r) a‖^(2*s):=by
       rw[ϱ]
       apply û rfl
       intro r _
       rw[Ħ]
   _ = ∑ r∈Ó p,(p:ℝ)^(2*s-1)*
         ((ů k s U g (B.filter λ x ↦ z x=r):ℝ)*(M:ℝ)^k):=by
       apply û rfl
       intro r Y
       rw[L r Y]
   _ = ((p^(2*s-1)*∑ r∈Ó p,ů k s U g (B.filter λ x ↦ z x=r):ℕ):ℝ)*
         (M:ℝ)^k:=by
       push_cast
       rw[Ħ,Ἱ]
       apply û rfl
       intro r _
       ring
 have:=le_of_mul_le_mul_right K H
 exact_mod_cast this
end Fourier
lemma Ĩ {s:ℕ} {A:Finset ℤ} {x:Fin s → ℤ}:x∈ï s A↔∀ i,x i∈A:=
 ὲ
lemma 𝓺 {s:ℕ} {A B:Finset ℤ} (h:A ⊆ B):ï s A ⊆ ï s B:=
 λ _ b ↦ Ĩ.mpr λ i ↦ h (Ĩ.mp b i)
lemma avc (k s:ℕ) {A B:Finset ℤ} (h:A ⊆ B):J k s A ≤ J k s B:=by
 unfold J
 apply Ž
 apply Finset.filter_subset_filter
 exact Finset.product_subset_product (𝓺 h) (𝓺 h)
lemma aue (k s:ℕ) (A:Finset ℤ) (c:ℤ):J k s (A.image (·+c))=J k s A:=by
 classical
 unfold J
 symm
 apply Finset.card_bij (λ C _ ↦ ((λ i ↦ C.1 i+c),(λ i ↦ C.2 i+c)))
 ·intro C q
  rw[ú,Ň] at q ⊢
  refine ⟨⟨Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp q.1.1 i),
   Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp q.1.2 i)⟩, ?_⟩
  exact (zi _ _ c).mpr q.2
 ·intro a _ b _ B
  simp only[ὰ] at B
  ext i
  ·have:=ś B.1 i; simpa using this
  ·have:=ś B.2 i; simpa using this
 ·intro C q
  rw[ú,Ň] at q
  have D:∀ z∈ï s (A.image (·+c)),∀ i,z i-c∈A:=by
   intro z ñ i
   obtain ⟨a,E,h⟩:=Ŧ.mp (Ĩ.mp ñ i)
   rw[ ←  h]; simpa using E
  refine ⟨((λ i ↦ C.1 i-c),(λ i ↦ C.2 i-c)), ?_, ?_⟩
  ·rw[ú,Ň]
   refine ⟨⟨Ĩ.mpr (D _ q.1.1),Ĩ.mpr (D _ q.1.2)⟩, ?_⟩
   rw[ ←  zi _ _ c]
   simpa using q.2
  ·ext i <;> simp
lemma alk (k s:ℕ) (a Q:ℤ):J k s (Icc a (a+Q-1))=J k s (Icc 1 Q):=by
 rw[show Icc a (a+Q-1)=(Icc (1:ℤ) Q).image (·+(a-1)) by
  rw[Finset.image_add_right_Icc]; congr 1 <;> ring,aue]
lemma adk (k s:ℕ) {B:Finset ℤ} {a Q:ℤ} (h:B ⊆ Icc a (a+Q-1)):
  J k s B ≤ J k s (Icc 1 Q):=
 (avc k s h).trans (alk k s a Q).le
lemma aiw (k:ℕ) {n:ℕ} (x:Fin n → ℤ) (π:Ἒ (Fin n)):
  Ú k n (x∘π)=Ú k n x:=by
 funext j
 simp only[Ú,Ᾰ]
 exact Equiv.sum_comp π (λ i ↦ x i^(j.val+1))
lemma adl {k s:ℕ} (ι:Fin k → Fin (k+s)) (hι:𝔤 ι):
  ∃ π:Ἒ (Fin (k+s)),∀ j:Fin k,π (Ἓ s j)=ι j:=by
 classical
 let z:{x:Fin (k+s) // x.val<k} ≃ Fin k:=
  {toFun:=λ x ↦ ⟨x.1.val,x.2⟩
   invFun:=λ j ↦ ⟨Ἓ s j,by simp⟩
   left_inv:=by intro x; ext; simp
   right_inv:=by intro j; ext; simp }
 let A:Fin k ≃ {x:Fin (k+s) // x∈Set.range ι}:=Equiv.ofInjective ι hι
 let e:=z.trans A
 refine ⟨e.extendSubtype,λ j ↦ ?_⟩
 rw[Equiv.extendSubtype_apply_of_mem e _ (by simp)]
 simp[e,z,A]
def Ὅ (p k s:ℕ) (x:Fin (k+s) → ℤ):Prop:=
 ∀ i j:Fin k,i≠j → ¬ (p:ℤ)∣x (Ἓ s i)-x (Ἓ s j)
lemma xx {p k s:ℕ} (x:Fin (k+s) → ℤ)
  (h:k ≤ (univ.image λ i ↦ x i % p).card):
  ∃ π:Ἒ (Fin (k+s)),Ὅ p k s (x∘π):=by
 classical
 obtain ⟨R,K,H⟩:=Finset.exists_subset_card_eq h
 let eR:Fin k ≃ R:=(R.equivFin.trans (finCongr H)).symm
 have G:∀ j:Fin k,∃ i,x i % p=(eR j:ℤ):=by
  intro j
  have:=K (eR j).2
  rw[Ŧ] at this
  obtain ⟨i,_,L⟩:=this
  exact ⟨i,L⟩
 choose ι hι using G
 have D:𝔤 ι:=by
  intro a b A
  have:(eR a:ℤ)=eR b:=by rw[ ←  hι a, ←  hι b,A]
  exact eR.injective (Subtype.ext this)
 obtain ⟨π,hπ⟩:=adl ι D
 refine ⟨π,λ a b A J ↦ A ?_⟩
 simp only[Ᾰ,hπ] at J
 have B:x (ι a) % p=x (ι b) % p:=by
  have:=(Int.modEq_iff_dvd.mpr J)
  exact this.symm
 rw[hι a,hι b] at B
 exact eR.injective (Subtype.ext B)
lemma aix (P p:ℕ) (D:0<p) (r:ℤ):
  ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card ≤ P/p+1:=by
 have C:(0:ℤ)<p:=by exact_mod_cast D
 have A:∀ a∈(Icc (1:ℤ) P).filter (λ a:ℤ ↦ a % (p:ℤ)=r),a/p∈Icc (0:ℤ) ((P/p:ℕ)):=by
  intro a k
  rw[ú,ē] at k
  rw[ē]
  refine ⟨Int.ediv_nonneg (by linarith) C.le, ?_⟩
  push_cast
  exact Int.ediv_le_ediv C k.1.2
 have z:ᾪ (λ a:ℤ ↦ a/p) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r):=by
  intro a k b B q
  rw[ŉ,ú] at k B
  have E:=nf a p
  have F:=nf b p
  simp only at q
  rw[q,k.2] at E
  rw[B.2] at F
  linarith
 calc ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card
    ≤  (Icc (0:ℤ) ((P/p:ℕ))).card:=Ἕ _ A z
  _ = P/p+1:=by
      rw[ᾴ,Ϻ, ←  ry, ←  Nat.cast_add,𝖃]
noncomputable def ἑ (p k s P:ℕ):Finset (Fin (k+s) → ℤ):=
 (ï (k+s) (Icc 1 P)).filter λ x ↦ (univ.image λ i ↦ x i % p).card<k
lemma ahg (p k s P:ℕ) (L:0<p) (Q:1 ≤ k) (J:k-1 ≤ p):
  (ἑ p k s P).card ≤ p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
 classical
 have O:ἑ p k s P ⊆ ((Ico (0:ℤ) p).powersetCard (k-1)).biUnion
   (λ R ↦ ï (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R)):=by
  intro x G
  rw[ἑ,ú] at G
  have D:(univ.image λ i ↦ x i % p) ⊆ Ico (0:ℤ) p:=by
   intro r A
   rw[Ŧ] at A
   obtain ⟨i,_,rfl⟩:=A
   rw[Ἳ]
   have M:(0:ℤ)<p:=by exact_mod_cast L
   exact ⟨𝖁 _ M.ne',oq _ M⟩
  obtain ⟨R,H,B,E⟩:=Finset.exists_subsuperset_card_eq (n:=k-1) D (by have:=G.2; omega)
   (by simpa using J)
  rw[𝕽]
  refine ⟨R,rk.mpr ⟨B,E⟩,Ĩ.mpr λ i ↦ ?_⟩
  rw[ú]
  exact ⟨Ĩ.mp G.1 i,H (ὃ _ (𝔭 i))⟩
 refine (Ž O).trans ((𝔥).trans ?_)
 have z:∀ R∈(Ico (0:ℤ) p).powersetCard (k-1),
   (ï (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R)).card ≤ 
    ((k-1)*(P/p+1))^(k+s):=by
  intro R z
  rw[rk] at z
  rw[𝔪,𝕴,ύ,ᾩ]
  apply ἧ
  calc ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R).card
    = (R.biUnion λ r ↦ (Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card:=by
        congr 1
        ext a
        simp only[ú,𝕽]
        constructor
        ·rintro ⟨K,N⟩; exact ⟨_,N,K,rfl⟩
        ·rintro ⟨r,A,K,rfl⟩; exact ⟨K,A⟩
   _ ≤ ∑ r∈R,((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)=r).card:=𝔥
   _ ≤ ∑ _r∈R,(P/p+1):=đ λ r _ ↦ aix P p L r
   _=(k-1)*(P/p+1):=by rw[ķ,z.2,ύ]
 calc ∑ R∈(Ico (0:ℤ) p).powersetCard (k-1),
       (ï (k+s) ((Icc (1:ℤ) P).filter λ a:ℤ ↦ a % (p:ℤ)∈R)).card
    ≤  ∑ _R∈(Ico (0:ℤ) p).powersetCard (k-1),((k-1)*(P/p+1))^(k+s):=
       đ z
  _ = p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
      rw[ķ,Finset.card_powersetCard,ύ]
      simp
lemma 𝓫 (k a b:ℕ) (u:Fin a → ℤ) (x:Fin b → ℤ):
  Ú k (a+b) (Fin.append u x)=Ú k a u+Ú k b x:=by
 funext j
 simp[Ú,Fin.sum_univ_add]
lemma yv (k s P:ℕ) (c:Fin k → ℤ):
  ((ï (k+s) (Icc 1 P)).filter λ y ↦ Ú k (k+s) y=c).card ≤ k.factorial*P^s:=by
 classical
 set Y:=(ï (k+s) (Icc 1 P)).filter λ y ↦ Ú k (k+s) y=c with U
 have H:Y.image (λ y ↦ λ i:Fin s ↦ y (Ἐ k i)) ⊆ ï s (Icc 1 P):=by
  intro z ñ
  rw[Ŧ] at ñ
  obtain ⟨y,A,rfl⟩:=ñ
  exact Ĩ.mpr λ i ↦ Ĩ.mp (ú.mp A).1 _
 have R:∀ z∈Y.image (λ y ↦ λ i:Fin s ↦ y (Ἐ k i)),
   (Y.filter λ y ↦ (λ i:Fin s ↦ y (Ἐ k i))=z).card ≤ k.factorial:=by
  intro z _
  set M:=Y.filter λ y ↦ (λ i:Fin s ↦ y (Ἐ k i))=z with D
  have E:ᾪ (λ y:Fin (k+s) → ℤ ↦ λ i:Fin k ↦ ((y (Ἓ s i):ℤ):ℚ))
    M:=by
   intro y A L G J
   rw[ŉ,D,ú] at A G
   have O:∀ i:Fin k,y (Ἓ s i)=L (Ἓ s i):=by
    intro i
    have:=ś J i
    simp only at this
    exact_mod_cast this
   have Q:∀ i:Fin s,y (Ἐ k i)=L (Ἐ k i):=by
    intro i
    have:=ś (A.2.trans G.2.symm) i
    exact this
   funext i
   refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i
   ·exact O i
   ·exact Q i
  rw[ ←  qo E]
  apply v3 (F:=ℚ) (λ j C _ ↦ by exact_mod_cast C.ne')
   _ (λ j ↦ ((if h:j-1<k then c ⟨j-1,h⟩ else 0:ℤ):ℚ)-
    ∑ i:Fin s,((z i:ℤ):ℚ)^j)
  intro v K j S T
  rw[Ŧ] at K
  obtain ⟨y,A,rfl⟩:=K
  rw[D,ú] at A
  have B:=(ú.mp A.1).2
  have N:Ú k (k+s) y=Ú k k (λ i ↦ y (Ἓ s i))+
    Ú k s (λ i ↦ y (Ἐ k i)):=by
   rw[ ←  𝓫]
   congr 1
   funext i
   refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i <;> simp
  rw[N,A.2] at B
  have C:=ś B ⟨j-1,by omega⟩
  simp only[Ú,𝕭] at C
  rw[show j-1+1=j by omega] at C
  rw[dif_pos (show j-1<k by omega), ←  C]
  push_cast
  ring
 calc Y.card ≤ k.factorial*(Y.image (λ y ↦ λ i:Fin s ↦ y (Ἐ k i))).card:=
       ᾭ Y _ R
  _ ≤ k.factorial*(ï s (Icc 1 P)).card:=Ὕ _ (Ž H)
  _ = k.factorial*P^s:=by
      rw[𝔪,𝕴,ύ,ᾩ]
      simp
lemma 𝓕 (k s:ℕ) (y:Fin (k+s) → ℤ):
  Ú k (k+s) y=Ú k k (λ i ↦ y (Ἓ s i))+
   Ú k s (λ i ↦ y (Ἐ k i)):=by
 funext j
 simp[Ú,Fin.sum_univ_add]
lemma am8 (k a b:ℕ) (u v:Fin a → ℤ) (x y:Fin b → ℤ) (c:ℤ):
  Ú k a u+Ú k b x=Ú k a v+Ú k b y↔
   Ú k a (λ i ↦ u i+c)+Ú k b (λ i ↦ x i+c)=
    Ú k a (λ i ↦ v i+c)+Ú k b (λ i ↦ y i+c):=by
 rw[ ←  𝓫, ←  𝓫, ←  𝓫, ←  𝓫]
 have e:∀ (w:Fin a → ℤ) (z:Fin b → ℤ),
   Fin.append (λ i ↦ w i+c) (λ i ↦ z i+c)=λ i ↦ Fin.append w z i+c:=by
  intro w z
  funext i
  refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i <;> simp
 rw[e,e]
 exact (zi _ _ c).symm
lemma ῼ (k s:ℕ) (q:ℤ) (z:Fin s → ℤ) (j:Fin k):
  Ú k s (λ i ↦ q*z i) j=q^(j.val+1)*Ú k s z j:=by
 simp[Ú,ŝ,Ħ]
lemma alm {k s P p:ℕ} (hp:0<p) (r:ℤ) (B:Finset ℤ)
  (W:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r) (u v:Fin k → ℤ):
  ((ï s B ×ˢ ï s B).filter λ A ↦ Ú k k u+Ú k s A.1=Ú k k v+Ú k s A.2).card ≤ 
   if (∀ j:Fin k,(p:ℤ)^(j.val+1)∣
       Ú k k (λ i ↦ u i-r) j-Ú k k (λ i ↦ v i-r) j)
   then J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) else 0:=by
 classical
 have T:(0:ℤ)<p:=by exact_mod_cast hp
 have D:∀ x∈B,x=(p:ℤ)*(x/p)+r:=by
  intro x K
  have:=nf x p
  rw[(W x K).2] at this
  linarith
 have H:∀ x∈ï s B,∀ y∈ï s B,
   (Ú k k u+Ú k s x=Ú k k v+Ú k s y↔
    ∀ j : Fin k,(p:ℤ)^(j.val+1)*
        (Ú k s (λ i ↦ x i/p) j-Ú k s (λ i ↦ y i/p) j)=
     Ú k k (λ i ↦ v i-r) j-Ú k k (λ i ↦ u i-r) j):=by
  intro x K y hy
  rw[am8 k k s u v x y (-r)]
  have ex:(λ i ↦ x i+-r)=λ i ↦ (p:ℤ)*(x i/p):=by
   funext i; have:=D (x i) (Ĩ.mp K i); linarith
  have Y:(λ i ↦ y i+-r)=λ i ↦ (p:ℤ)*(y i/p):=by
   funext i; have:=D (y i) (Ĩ.mp hy i); linarith
  have eu:(λ i ↦ u i+-r)=λ i ↦ u i-r:=by funext i; ring
  have ev:(λ i ↦ v i+-r)=λ i ↦ v i-r:=by funext i; ring
  rw[ex,Y,eu,ev]
  constructor
  ·intro h j
   have V:=ś h j
   simp only[𝕭,ῼ] at V
   linarith
  ·intro h
   funext j
   have V:=h j
   simp only[𝕭,ῼ]
   linarith
 split_ifs with O
 ·obtain ⟨m,X⟩:∃ m:Fin k → ℤ,m=λ j ↦ 
    (Ú k k (λ i ↦ v i-r) j-Ú k k (λ i ↦ u i-r) j)/(p:ℤ)^(j.val+1):=
   ⟨_,rfl⟩
  set Z:=B.image (λ x ↦ x/(p:ℤ)) with hZ
  have S:∀ A∈(ï s B ×ˢ ï s B).filter
    (λ A ↦ Ú k k u+Ú k s A.1=Ú k k v+Ú k s A.2),
    (λ A:(Fin s → ℤ) × (Fin s → ℤ) ↦ ((λ i ↦ A.1 i/(p:ℤ)),
     (λ i ↦ A.2 i/(p:ℤ)))) A∈
     (ï s Z ×ˢ ï s Z).filter (λ M ↦ Ú k s M.1-Ú k s M.2=m):=by
   intro A E
   rw[ú,Ň] at E
   rw[ú,Ň]
   refine ⟨⟨Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp E.1.1 i),
    Ĩ.mpr λ i ↦ ὃ _ (Ĩ.mp E.1.2 i)⟩, ?_⟩
   have h:=(H _ E.1.1 _ E.1.2).mp E.2
   funext j
   simp only[X,rt]
   rw[ ←  h j,Int.mul_ediv_cancel_left _ (ᾄ _ T.ne')]
  have L:ᾪ (λ A:(Fin s → ℤ) × (Fin s → ℤ) ↦ ((λ i ↦ A.1 i/(p:ℤ)),
    (λ i ↦ A.2 i/(p:ℤ))))
    ((ï s B ×ˢ ï s B).filter
     (λ A ↦ Ú k k u+Ú k s A.1=Ú k k v+Ú k s A.2)):=by
   intro a R b Q G
   rw[ŉ,ú,Ň] at R Q
   simp only[ὰ] at G
   ext i
   ·rw[D _ (Ĩ.mp R.1.1 i),D _ (Ĩ.mp Q.1.1 i),ś G.1 i]
   ·rw[D _ (Ĩ.mp R.1.2 i),D _ (Ĩ.mp Q.1.2 i),ś G.2 i]
  calc _ ≤ ((ï s Z ×ˢ ï s Z).filter λ M ↦ Ú k s M.1-Ú k s M.2=m).card:=
        Ἕ _ S L
   _ ≤ J k s Z:=x5 k s Z m
   _ ≤ J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply adk k s (a:=0)
       intro z ñ
       rw[hZ,Ŧ] at ñ
       obtain ⟨x,K,rfl⟩:=ñ
       have U:=(W x K).1
       rw[ē] at U ⊢
       have h2:x/(p:ℤ) ≤ (P:ℤ)/p:=Int.ediv_le_ediv T U.2
       have h3:((P/p:ℕ):ℤ)=(P:ℤ)/p:=Int.natCast_div P p
       constructor
       ·exact Int.ediv_nonneg (by linarith) T.le
       ·linarith
 ·rw[Nat.le_zero,n8,qn]
  intro A E h
  rw[Ň] at E
  apply O
  intro j
  have:=(H _ E.1 _ E.2).mp h j
  exact ⟨-(Ú k s (λ i ↦ A.1 i/p) j-Ú k s (λ i ↦ A.2 i/p) j),by linarith⟩
noncomputable def ἡ (p k P:ℕ):Finset (Fin k → ℤ):=
 (ï k (Icc 1 P)).filter λ u ↦ ∀ i j,i≠j → ¬ (p:ℤ)∣u i-u j
lemma ὓ (s P:ℕ):(ï s (Icc (1:ℤ) P)).card=P^s:=by
 rw[𝔪,𝕴,ύ,ᾩ]
 simp
lemma aln {k s P p:ℕ} (hp:p.Prime) (R:k<p) (V:P ≤ p^k) (r:ℤ)
  (B:Finset ℤ) (hB:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r):
  ů k s (ἡ p k P) (Ú k k) B ≤ 
   P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
 classical
 set U:=ἡ p k P with Y
 set D:=J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) with hJq
 set A:(Fin k → ℤ) → (Fin k → ℤ) → Prop:=λ u v ↦ ∀ j:Fin k,(p:ℤ)^(j.val+1)∣
     Ú k k (λ i ↦ u i-r) j-Ú k k (λ i ↦ v i-r) j with aso
 have Q:ů k s U (Ú k k) B=∑ z∈U ×ˢ U,
   ((ï s B ×ˢ ï s B).filter λ C ↦ 
    Ú k k z.1+Ú k s C.1=Ú k k z.2+Ú k s C.2).card:=by
  rw[ů,ῌ,ἦ]
  apply û rfl
  intro z _
  rw[ῌ]
 have G:∀ v:Fin k → ℤ,(U.filter λ u ↦ A u v).card ≤ 
   k.factorial*p^(k*(k-1)/2):=by
  intro v
  set I:=(Icc (1:ℤ) P).image (·-r) with Z
  have H:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b → a=b:=by
   intro a ha b hb hd
   rw[Z,Ŧ] at ha hb
   obtain ⟨a',K,rfl⟩:=ha
   obtain ⟨b',W,rfl⟩:=hb
   rw[ē] at K W
   have bdi:(P:ℤ) ≤ (p:ℤ)^k:=by exact_mod_cast V
   have xj:|a'-r-(b'-r)|<(p:ℤ)^k:=by
    rw[Ϙ]; constructor <;> linarith
   have:=qx hd xj
   linarith
  refine ī ?_ (ajj hp R I H (Ú k k (λ i ↦ v i-r)))
  apply Ἕ (λ u ↦ λ i ↦ u i-r)
  ·intro u O
   rw[ŉ,ú] at O
   rw[ŉ]
   have E:=O.1
   rw[Y,ἡ,ú] at E
   rw[ú]
   refine ⟨Ĩ.mpr λ i ↦ ?_,λ i j M ↦ ?_,λ j ↦ O.2 j⟩
   ·rw[Z]; exact ὃ _ (Ĩ.mp E.1 i)
   ·simp only[sub_sub_sub_cancel_right]
    exact E.2 i j M
  ·intro a _ b _ S
   funext i
   have:=ś S i
   simp only at this
   linarith
 have X:∀ z∈U ×ˢ U,((ï s B ×ˢ ï s B).filter λ C ↦ 
   Ú k k z.1+Ú k s C.1=Ú k k z.2+Ú k s C.2).card ≤ 
    if A z.1 z.2 then D else 0:=λ z _ ↦ 
  alm (Nat.Prime.pos hp) r B hB z.1 z.2
 have L:U.card ≤ P^k:=by
  rw[Y,ἡ, ←  ὓ k P]
  exact nh _ _
 rw[Q]
 calc ∑ z∈U ×ˢ U,((ï s B ×ˢ ï s B).filter λ C ↦ 
       Ú k k z.1+Ú k s C.1=Ú k k z.2+Ú k s C.2).card
    ≤  ∑ z∈U ×ˢ U,(if A z.1 z.2 then D else 0):=đ X
  _ = ∑ v∈U,∑ u∈U,(if A u v then D else 0):=by
      rw[ἦ,ϱ]
  _ = ∑ v∈U,(U.filter λ u ↦ A u v).card*D:=by
      apply û rfl
      intro v _
      rw[ ←  ᾛ,ķ,ύ]
  _ ≤ ∑ _v∈U,(k.factorial*p^(k*(k-1)/2))*D:=
      đ λ v _ ↦ ὺ _ (G v)
  _ = U.card*((k.factorial*p^(k*(k-1)/2))*D):=by
      rw[ķ,ύ]
  _ ≤ P^k*((k.factorial*p^(k*(k-1)/2))*D):=ὺ _ L
  _=P^k*(k.factorial*p^(k*(k-1)/2))*D:=by ring
lemma auf (p k s P:ℕ):
    J k (k+s) (Icc 1 P) ≤ ((k+s).factorial)^2*ů k s (ἡ p k P) (Ú k k) (Icc 1 P)+
      2*((ἑ p k s P).card*(k.factorial*P^s)):=by
  classical
  set A:Finset ℤ:=Icc 1 P with hA
  set S:=(ï (k+s) A ×ˢ ï (k+s) A).filter
    (λ z ↦ Ú k (k+s) z.1=Ú k (k+s) z.2) with L
  set D:=ἑ p k s P with M
  have hJ:J k (k+s) A=S.card:=rfl
  rw[hJ, ←  Finset.card_filter_add_card_filter_not
    (λ z:(Fin (k+s) → ℤ) × (Fin (k+s) → ℤ) ↦ z.1∉D∧z.2∉D)]
  set G:=S.filter (λ z ↦ Ὅ p k s z.1∧Ὅ p k s z.2) with hG
  have W:G.card ≤ ů k s (ἡ p k P) (Ú k k) A:=by
    unfold ů
    apply Ἕ
      (λ z ↦ (((λ i ↦ z.1 (Ἓ s i)),(λ i ↦ z.2 (Ἓ s i))),
        ((λ i ↦ z.1 (Ἐ k i)),(λ i ↦ z.2 (Ἐ k i)))))
    · intro z B
      rw[ŉ,hG,ú,L,ú,Ň] at B
      rw[ŉ,ú,Ň,Ň,
        Ň]
      refine ⟨⟨⟨?_, ?_⟩,Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.1 _,
        Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.2 _⟩, ?_⟩
      · rw[ἡ,ú]
        exact ⟨Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.1 _,B.2.1⟩
      · rw[ἡ,ú]
        exact ⟨Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.2 _,B.2.2⟩
      · have h:=B.1.2
        rw[𝓕,𝓕] at h
        exact h
    · intro a _ b _ C
      simp only[ὰ] at C
      ext i
      · refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i
        · exact ś C.1.1 i
        · exact ś C.2.1 i
      · refine Ὲ (λ i ↦ ?_) (λ i ↦ ?_) i
        · exact ś C.1.2 i
        · exact ś C.2.2 i
  have Z:∀ E:Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)),
      (S.filter λ z ↦ Ὅ p k s (z.1∘E.1)∧Ὅ p k s (z.2∘E.2)).card ≤ 
        G.card:=by
    intro E
    apply Ἕ (λ z ↦ (z.1∘E.1,z.2∘E.2))
    · intro z B
      rw[ŉ,ú,L,ú,Ň] at B
      rw[ŉ,hG,ú,L,ú,Ň]
      refine ⟨⟨⟨Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.1 _,
        Ĩ.mpr λ i ↦ Ĩ.mp B.1.1.2 _⟩, ?_⟩,B.2⟩
      simp only[aiw]
      exact B.1.2
    · intro a _ b _ C
      simp only[ὰ] at C
      ext i
      · have:=ś C.1 (E.1.symm i)
        simpa using this
      · have:=ś C.2 (E.2.symm i)
        simpa using this
  have X:(S.filter λ z ↦ z.1∉D∧z.2∉D).card ≤ ((k+s).factorial)^2*G.card:=by
    have uj:(S.filter λ z ↦ z.1∉D∧z.2∉D) ⊆
        (Finset.univ:Finset (Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)))).biUnion
          (λ E ↦ S.filter λ z ↦ 
            Ὅ p k s (z.1∘E.1)∧Ὅ p k s (z.2∘E.2)):=by
      intro z B
      rw[ú] at B
      have K:=B.1
      rw[L,ú,Ň] at K
      have H:k ≤ (univ.image λ i ↦ z.1 i % p).card:=by
        by_contra v7
        apply B.2.1
        rw[M,ἑ,ú]
        exact ⟨K.1.1,by omega⟩
      have hy:k ≤ (univ.image λ i ↦ z.2 i % p).card:=by
        by_contra v7
        apply B.2.2
        rw[M,ἑ,ú]
        exact ⟨K.1.2,by omega⟩
      obtain ⟨π,hπ⟩:=xx z.1 H
      obtain ⟨π',hπ'⟩:=xx z.2 hy
      rw[𝕽]
      exact ⟨(π,π'),𝔭 _,ú.mpr ⟨B.1,hπ,hπ'⟩⟩
    calc _ ≤ _:=Ž uj
      _ ≤ ∑ E:Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)),
          (S.filter λ z ↦ Ὅ p k s (z.1∘E.1)∧
            Ὅ p k s (z.2∘E.2)).card:=𝔥
      _ ≤ ∑ bca:Ἒ (Fin (k+s)) × Ἒ (Fin (k+s)),G.card:=
          đ λ E _ ↦ Z E
      _ = ((k+s).factorial)^2*G.card:=by
          rw[ķ,ύ,Fintype.card_prod,Fintype.card_perm,
            ᾩ,ύ]
          ring
  have R:(S.filter λ z ↦ z.1∈D).card ≤ D.card*(k.factorial*P^s):=by
    refine (ᾭ (f:=Prod.fst) _ (k.factorial*P^s) ?_).trans ?_
    · intro x _
      calc ((S.filter λ z ↦ z.1∈D).filter λ z ↦ z.1=x).card
           ≤  ((ï (k+s) A).filter λ y ↦ Ú k (k+s) y=Ú k (k+s) x).card:=by
            apply Ἕ Prod.snd
            · intro z B
              rw[ŉ,ú,ú,L,ú,
                Ň] at B
              rw[ŉ,ú]
              exact ⟨B.1.1.1.2,by rw[ ←  B.2]; exact B.1.1.2.symm⟩
            · intro a Q b O C
              rw[ŉ,ú] at Q O
              exact 𝕺 (Q.2.trans O.2.symm) C
        _ ≤ k.factorial*P^s:=yv k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply ὺ
      apply Ž
      intro x H
      rw[Ŧ] at H
      obtain ⟨z,B,rfl⟩:=H
      exact (ú.mp B).2
  have V:(S.filter λ z ↦ z.2∈D).card ≤ D.card*(k.factorial*P^s):=by
    refine (ᾭ (f:=Prod.snd) _ (k.factorial*P^s) ?_).trans ?_
    · intro y _
      calc ((S.filter λ z ↦ z.2∈D).filter λ z ↦ z.2=y).card
           ≤  ((ï (k+s) A).filter λ x ↦ Ú k (k+s) x=Ú k (k+s) y).card:=by
            apply Ἕ Prod.fst
            · intro z B
              rw[ŉ,ú,ú,L,ú,
                Ň] at B
              rw[ŉ,ú]
              exact ⟨B.1.1.1.1,
 by rw [← B.2]; exact B.1.1.2⟩
            · intro a Q b O C
              rw[ŉ,ú] at Q O
              exact 𝕺 C (Q.2.trans O.2.symm)
        _ ≤ k.factorial*P^s:=yv k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply ὺ
      apply Ž
      intro x H
      rw[Ŧ] at H
      obtain ⟨z,B,rfl⟩:=H
      exact (ú.mp B).2
  have Y:(S.filter λ z ↦ ¬(z.1∉D∧z.2∉D)).card ≤ 
      (S.filter λ z ↦ z.1∈D).card+(S.filter λ z ↦ z.2∈D).card:=by
    refine ī (Ž ?_) (r8 _ _)
    intro z B
    simp only[ú,p0] at B ⊢
    tauto
  calc _ ≤ ((k+s).factorial)^2*G.card+
        ((S.filter λ z ↦ z.1∈D).card+(S.filter λ z ↦ z.2∈D).card):=
        qw X Y
    _ ≤ ((k+s).factorial)^2*ů k s (ἡ p k P) (Ú k k) A+
        (D.card*(k.factorial*P^s)+D.card*(k.factorial*P^s)):=
        qw (Ὕ _ W) (qw R V)
    _=_:=by ring
lemma ahi {p k s P:ℕ} (E:p.Prime) (A:k<p) (B:P ≤ p^k) (H:1 ≤ s):
  J k (k+s) (Icc 1 P) ≤ 
   ((k+s).factorial)^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)))))+
   2*((ἑ p k s P).card*(k.factorial*P^s)):=by
 classical
 have G:0<p:=E.pos
 have D:(0:ℤ)<p:=by exact_mod_cast G
 refine (auf p k s P).trans (Nat.add_le_add_right (Ὕ _ ?_) _)
 have C:∀ x∈Icc (1:ℤ) P,(x % p).toNat<p:=by
  intro x _
  have K:=𝖁 x D.ne'
  have L:= oq x D
  omega
 refine (ajk k s H (ἡ p k P) (Ú k k) (Icc 1 P) p G
  (λ x ↦ (x % p).toNat) C).trans (Ὕ _ ?_)
 calc ∑ r∈Ó p,ů k s (ἡ p k P) (Ú k k) ((Icc (1:ℤ) P).filter
       λ x ↦ (x % p).toNat=r)
   ≤ ∑ _r∈Ó p,P^k*(k.factorial*p^(k*(k-1)/2))*
       J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply đ
       intro r _
       apply aln E A B (r:ℤ)
       intro x F
       rw[ú] at F
       refine ⟨F.1, ?_⟩
       have K:=𝖁 x D.ne'
       omega
  _ = p*(P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ))):=by
      rw[ķ,Ἥ,ύ]
lemma ahj {X Q e:ℝ} (f:0<X) (z:X/4 ≤ Q) (q:Q ≤ 2*X):
  Q^e ≤ (4:ℝ)^|e| *X^e:=by
 have k:0<Q:=by linarith[Ἅ f (by norm_num:(0:ℝ)<4)]
 rcases ų 0 e with d | d
 ·rw[ġ d]
  calc Q^e ≤ (2*X)^e:=ϲ k.le q d
   _=2^e *X^e:=Ϝ (by norm_num) f.le
   _ ≤ 4^e *X^e:=by
       apply ą _ (Ἀ f.le _)
       exact ϲ (by norm_num) (by norm_num) d
 ·rw[Ϟ d]
  calc Q^e ≤ (X/4)^e:=
        Ὗ (Ἅ f (by norm_num)) z d.le
   _ = X^e *(4:ℝ)^(-e):=by
       rw[ri f.le (by norm_num),Ἶ (by norm_num),ᾃ]
   _=(4:ℝ)^(-e)*X^e:=by ring
lemma abo (k P:ℕ) (U:1 ≤ k) (T:k^k ≤ P):
  ∃ p:ℕ,p.Prime∧k<p∧P ≤ p^k∧(P:ℝ)^((k:ℝ)⁻¹)<p∧
   (p:ℝ) ≤ 4*(P:ℝ)^((k:ℝ)⁻¹):=by
 classical
 have E:1 ≤ P:=ī (qv _ _ (by omega)) T
 have A:∃ n,P ≤ n^k:=⟨P,Nat.le_self_pow (by omega) P⟩
 have F:P ≤ (ž A)^k:=Nat.find_spec A
 have M:ž A≠0:=by
  intro h; rw[h,zero_pow (by omega)] at F; omega
 have S:k ≤ ž A:=by
  by_contra h
  push Not at h
  have:(ž A)^k<k^k:=Nat.pow_lt_pow_left h (by omega)
  omega
 have L:(ž A-1)^k<P:=by
  have:=Nat.find_min A (show ž A-1< ž A by omega)
  push Not at this
  exact this
 obtain ⟨p,R,D,H⟩:= od (ž A) M
 have C:k≠0:=by omega
 have B:((P:ℝ)^((k:ℝ)⁻¹))^k=P:=ΰ (Ĝ _) C
 have G:0 ≤ (P:ℝ)^((k:ℝ)⁻¹):=Ἀ (Ĝ _) _
 have V:1 ≤ (P:ℝ)^((k:ℝ)⁻¹):=
  Ἠ (by exact_mod_cast E) (by positivity)
 have Q:(P:ℝ)^((k:ℝ)⁻¹) ≤ (ž A:ℝ):=by
  have h:(P:ℝ) ≤ (ž A:ℝ)^k:=by exact_mod_cast F
  rw[ ←  B] at h
  exact le_of_pow_le_pow_left₀ C (Ĝ _) h
 have K:(ž A:ℝ)-1<(P:ℝ)^((k:ℝ)⁻¹):=by
  by_contra h
  push Not at h
  have O:((ž A-1:ℕ):ℝ)=(ž A:ℝ)-1:=by
   rw[ὁ (by omega),ry]
  have J:((P:ℝ)^((k:ℝ)⁻¹))^k ≤ ((ž A-1:ℕ):ℝ)^k:=by
   rw[O]; exact Ĉ G h k
  rw[B] at J
  have:P ≤ (ž A-1)^k:=by exact_mod_cast J
  omega
 refine ⟨p,R,by omega,ī F (ἧ D.le k), ?_, ?_⟩
 ·have:(ž A:ℝ)<p:=by exact_mod_cast D
  linarith
 ·have:(p:ℝ) ≤ 2*(ž A:ℝ):=by exact_mod_cast H
  linarith
lemma aug (k n P:ℕ):(J k n (Icc 1 (P:ℤ)):ℝ) ≤ ((P:ℝ)^n)^2:=by
 have h:J k n (Icc 1 (P:ℤ)) ≤ (P^n)^2:=by
  unfold J
  refine (nh _ _).trans ?_
  rw[ᾫ,ὓ,sq]
 exact_mod_cast h
noncomputable def Ζ (k s:ℕ) (Δ C:ℝ):ℝ:=
 (((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
     |2*((k+s:ℕ):ℝ)-k*(k+1)/2+
      max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)|+
  ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)+
  2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial)
lemma apc {k s:ℕ} {Δ C:ℝ} (hk:2 ≤ k) (hs:1 ≤ s) (x9:0 ≤ C)
  (hC:∀ P:ℕ,1 ≤ P → 
   (J k s (Icc 1 (P:ℤ)):ℝ) ≤ C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+Δ)):
  ∀ P:ℕ,1 ≤ P → (J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ Ζ k s Δ C*(P:ℝ)^
   (2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
 have hkR:(2:ℝ) ≤ k:=by exact_mod_cast hk
 have hk0:(k:ℝ)≠0:=by linarith
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with V
 set e:=2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ' with he
 set H:=2*(s:ℝ)-k*(k+1)/2+Δ with hes
 set A:ℕ:=k^k with bcb
 have avo:(1:ℝ) ≤ A:=by exact_mod_cast qv _ _ (by omega)
 set E:ℕ:=2*s+k*(k-1)/2 with W
 set K0:ℝ:=((A:ℝ)^(k+s))^2*(A:ℝ)^|e| with ya
 set T:ℝ:=((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^E*(C*(4:ℝ)^|H|)
  with hK1
 set K2:ℝ:=2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial) with hK2
 have a3j:0 ≤ K0:=by positivity
 have Y:0 ≤ T:=by positivity
 have avq:0 ≤ K2:=by positivity
 have hsc:Ζ k s Δ C=K0+T+K2:=rfl
 rw[hsc]
 intro P hP
 have B:(1:ℝ) ≤ P:=by exact_mod_cast hP
 have F:(0:ℝ)<P:=by linarith
 have S:0 ≤ (P:ℝ)^e:=Ἀ F.le _
 rcases Ῐ P A with wz | avs
 ·
  have h1:=aug k (k+s) P
  have h2:((P:ℝ)^(k+s))^2 ≤ ((A:ℝ)^(k+s))^2:=by
   have:(P:ℝ) ≤ A:=by exact_mod_cast wz.le
   gcongr
  have h3:1 ≤ (A:ℝ)^|e| *(P:ℝ)^e:=by
   rcases ų 0 e with D | D
   ·exact qm (Ἠ avo (Ŕ _))
     (Ἠ B D)
   ·rw[Ϟ D]
    have:(A:ℝ)^e ≤ (P:ℝ)^e:=
     Ὗ F (by exact_mod_cast wz.le) D.le
    calc (1:ℝ)=(A:ℝ)^(-e)*(A:ℝ)^e:=by
          rw[ ←  œ (by linarith)]; simp
     _ ≤ (A:ℝ)^(-e)*(P:ℝ)^e:=
         î this (Ἀ (by linarith) _)
  have h4:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ K0*(P:ℝ)^e:=by
   calc (J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ ((A:ℝ)^(k+s))^2:=h1.trans h2
    _=((A:ℝ)^(k+s))^2*1:=by ring
    _ ≤ ((A:ℝ)^(k+s))^2*((A:ℝ)^|e| *(P:ℝ)^e):=
        î h3 (by positivity)
    _=K0*(P:ℝ)^e:=by rw[ya]; ring
  linarith[Ģ Y S,Ģ avq S]
 ·
  obtain ⟨p,hp,hkp,hPp,a3k,hp4⟩:=abo k P (by omega) avs
  set θ:=(P:ℝ)^((k:ℝ)⁻¹) with hθ
  have zj:1 ≤ θ:=Ἠ B (by positivity)
  have L:(0:ℝ)<p:=by linarith
  have U:=ahi hp hkp hPp hs
  set Q:ℕ:=P/p+1 with hQ
  have hJQ:J k s (Icc 1 ((P/p:ℕ)+1:ℤ))=J k s (Icc 1 (Q:ℤ)):=by
   rw[hQ]; push_cast; rfl
  rw[hJQ] at U
  set X:=(P:ℝ)^(1-(k:ℝ)⁻¹) with hX
  have O:X=(P:ℝ)/θ:=by
   rw[hX,rg F,Ϸ]
  have bdl:θ ≤ P:=by
   calc θ=(P:ℝ)^((k:ℝ)⁻¹):=rfl
    _ ≤ (P:ℝ)^(1:ℝ):=ĺ B (by
        rw[inv_le_one₀ (by linarith)]; linarith)
    _=P:=Ϸ _
  have hX1:1 ≤ X:=by rw[O,Ĥ (by linarith)]; linarith
  have anc:0<X:=by linarith
  have azs:X/4 ≤ (Q:ℝ):=by
   have h1:(P:ℝ)/p ≤ Q:=by
    rw[hQ,ĕ L]
    have:P<p*(P/p+1):=Nat.lt_mul_div_succ P hp.pos
    push_cast
    have h':((P:ℕ):ℝ)<(p:ℝ)*((P/p:ℕ)+1):=by exact_mod_cast this
    linarith
   have h2:X/4 ≤ (P:ℝ)/p:=by
    rw[O,div_div,ħ (by positivity) L]
    nlinarith
   linarith
  have Z:(Q:ℝ) ≤ 2*X:=by
   have h1:((P/p:ℕ):ℝ) ≤ (P:ℝ)/p:=Nat.cast_div_le
   have h2:(P:ℝ)/p ≤ X:=by
    rw[O]; exact Ş (by linarith) (by linarith) a3k.le
   rw[hQ]; push_cast; linarith
  have hQ1:1 ≤ Q:=by rw[hQ]; exact Nat.le_add_left 1 _
  have G:∀ N:ℕ,(p:ℝ)^N ≤ (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
   intro N
   calc (p:ℝ)^N ≤ (4*θ)^N:=Ĉ L.le hp4 N
    _=(4:ℝ)^N*θ^N:=ŝ _ _ _
    _ = (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
        rw[hθ, ←  ϊ ((P:ℝ)^((k:ℝ)⁻¹)) N,
          ←  Ε (Ĝ _)]
        congr 2
        ring
  have hJs:(J k s (Icc 1 (Q:ℤ)):ℝ) ≤ C*((4:ℝ)^|H| *(P:ℝ)^((1-(k:ℝ)⁻¹)*H)):=by
   refine (hC Q hQ1).trans (î ?_ x9)
   rw[Ε F.le, ←  hX]
   exact ahj anc azs Z
  have hkk:((k*(k-1)/2:ℕ):ℝ)=(k:ℝ)*(k-1)/2:=by
   rw[Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num),𝖄,
    ὁ (by omega)]
   push_cast; ring
  have a3l:(E:ℝ)=2*s+(k:ℝ)*(k-1)/2:=by
   rw[W]; push_cast[hkk]; ring
  have azt:(((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ) ≤ 
    T*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
   have hpN:p^(2*s-1)*(p*(P^k*(k.factorial*p^(k*(k-1)/2))*
     J k s (Icc 1 (Q:ℤ))))=p^E*P^k*k.factorial*J k s (Icc 1 (Q:ℤ)):=by
    have h2s:p^(2*s-1)*p=p^(2*s):=by
     rw[ ←  Ὓ]; congr 1; omega
    rw[W,Ὁ, ←  h2s]
    ring
   rw[hpN]
   simp only[𝖄,rx]
   have hPk:(P:ℝ)^k=(P:ℝ)^(k:ℝ):=(ϊ _ _).symm
   have xm:(E:ℝ)/k+k+(1-(k:ℝ)⁻¹)*H=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ:=by
    rw[a3l,hes]; push_cast; field_simp; ring
   calc ((k+s).factorial:ℝ)^2*((p:ℝ)^E*(P:ℝ)^k*k.factorial*
         (J k s (Icc 1 (Q:ℤ)):ℝ))
     ≤ ((k+s).factorial:ℝ)^2*(((4:ℝ)^E*(P:ℝ)^((E:ℝ)/k))*
         (P:ℝ)^(k:ℝ)*k.factorial*
         (C*((4:ℝ)^|H| *(P:ℝ)^((1-(k:ℝ)⁻¹)*H)))):=by
         rw[hPk]
         gcongr
         ·exact G E
    _ = T*((P:ℝ)^((E:ℝ)/k)*(P:ℝ)^(k:ℝ)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*H)):=by rw[hK1]; ring
    _ = T*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
        rw[ ←  œ F, ←  œ F,xm]
  have ahh:((2*((ἑ p k s P).card*(k.factorial*P^s)):ℕ):ℝ) ≤ 
    K2*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
     ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
   have hb:=ahg p k s P hp.pos (by omega) (by omega)
   have hb':((ἑ p k s P).card:ℝ) ≤ (p.choose (k-1):ℝ)*
     (((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s):=by
    rw[hQ] at *
    exact_mod_cast hb
   have hch:(p.choose (k-1):ℝ) ≤ (p:ℝ)^(k-1):=by
    have:=Nat.choose_le_pow_div (α:=ℝ) (k-1) p
    refine this.trans (div_le_self (by positivity) ?_)
    exact_mod_cast Ὺ.mpr (Nat.factorial_ne_zero _)
   have hQX:(((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s) ≤ 
     (((k-1:ℕ):ℝ)*2)^(k+s)*(P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)):=by
    rw[Ε F.le, ←  hX,ϊ, ←  ŝ,ϋ]
    apply Ĉ (by positivity)
    exact î Z (Ĝ _)
   have x1:(((k-1:ℕ):ℝ))=(k:ℝ)-1:=by rw[ὁ (by omega),ry]
   have xm:(((k-1:ℕ):ℝ))/k+(1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)+s=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+((k:ℝ)*(k-1)/2-(s+1)/k):=by
    rw[x1]; push_cast; field_simp; ring
   have hPs:(P:ℝ)^s=(P:ℝ)^(s:ℝ):=(ϊ _ _).symm
   simp only[𝖄,rx,Nat.cast_ofNat]
   calc 2*((ἑ p k s P).card*(k.factorial*(P:ℝ)^s))
     ≤ 2 * (((p:ℝ)^(k-1)*((((k-1:ℕ):ℝ)*2)^(k+s)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
         gcongr
         exact hb'.trans (Ď hch hQX (by positivity) (by positivity))
    _ ≤ 2 * ((((4:ℝ)^(k-1)*(P:ℝ)^((((k-1:ℕ):ℝ))/k))*
          ((((k-1:ℕ):ℝ)*2)^(k+s)*
          (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
        gcongr
        exact G (k-1)
    _ = K2*((P:ℝ)^((((k-1:ℕ):ℝ))/k)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))*(P:ℝ)^(s:ℝ)):=by
        rw[hK2,hPs]; ring
    _=_:=by rw[ ←  œ F, ←  œ F,xm]
  have avv:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ) ≤ 
    (P:ℝ)^e:=
   ĺ B (by
    have hm:=ğ ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,V]
    linarith)
  have avw:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    ((k:ℝ)*(k-1)/2-(s+1)/k)) ≤ (P:ℝ)^e:=
   ĺ B (by
    have hm:=ļ ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,V]
    linarith)
  have M:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ 
    (((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
     p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ)+
    ((2*((ἑ p k s P).card*(k.factorial*P^s)):ℕ):ℝ):=by
   exact_mod_cast U
  have uq:(J k (k+s) (Icc 1 (P:ℤ)):ℝ) ≤ T*(P:ℝ)^e+K2*(P:ℝ)^e:=by
   refine M.trans (Ŝ (azt.trans ?_) (ahh.trans ?_))
   ·exact î avv Y
   ·exact î avw avq
  linarith[Ģ a3j S]
lemma avx (k P:ℕ):J k k (Icc 1 (P:ℤ)) ≤ k.factorial*P^k:=by
 classical
 unfold J
 set S:=(ï k (Icc (1:ℤ) P) ×ˢ ï k (Icc (1:ℤ) P)).filter
  (λ q ↦ Ú k k q.1=Ú k k q.2) with D
 refine (ᾭ (f:=Prod.fst) S k.factorial ?_).trans ?_
 ·intro x _
  calc (S.filter λ q ↦ q.1=x).card
     ≤  ((ï k (Icc (1:ℤ) P)).filter λ y ↦ Ú k k y=Ú k k x).card:=by
        apply Ἕ Prod.snd
        ·intro q j
         rw[ŉ,ú,D,ú,
          Ň] at j
         rw[ŉ,ú]
         exact ⟨j.1.1.2,by rw[ ←  j.2]; exact j.1.2.symm⟩
        ·intro a A b C z
         rw[ŉ,ú] at A C
         exact 𝕺 (A.2.trans C.2.symm) z
   _ ≤ k.factorial:=by
       have:=yv k 0 P (Ú k k x)
       simpa using this
 ·apply Ὕ
  rw[ ←  ὓ k P]
  apply Ž
  intro x B
  rw[Ŧ] at B
  obtain ⟨q,j,rfl⟩:=B
  rw[D,ú,Ň] at j
  exact j.1.1
noncomputable def ϕ (k:ℕ):ℕ → ℝ
 | 0=>(k:ℝ)*(k-1)/2
 | τ + 1=>max ((1-1/(k:ℝ))*ϕ k τ)
     ((k:ℝ)*(k-1)/2-(((k*(τ+1):ℕ):ℝ)+1)/k)
lemma ᾒ (k:ℕ) (g:2 ≤ k):
  ∀ τ,0 ≤ ϕ k τ∧ϕ k τ ≤ (k:ℝ)*(k-1)/2:=by
 have f:(2:ℝ) ≤ k:=by exact_mod_cast g
 have q:0 ≤ 1-1/(k:ℝ):=by
  rw[ᾠ,ō (by linarith)]; linarith
 have j:1-1/(k:ℝ) ≤ 1:=by
  have:0 ≤ 1/(k:ℝ):=by positivity
  linarith
 intro τ
 induction τ with
 | zero=>
  simp only[ϕ]
  constructor
  ·have:(0:ℝ) ≤ (k:ℝ)-1:=by linarith
   positivity
  ·exact ì
 | succ τ ih=>
  simp only[ϕ]
  constructor
  ·exact ī (Ģ q ih.1) (ğ _ _)
  ·apply max_le
   ·nlinarith[ih.1,ih.2]
   ·have:0 ≤ (((k*(τ+1):ℕ):ℝ)+1)/k:=by positivity
    linarith
lemma ane (k:ℕ) (j:2 ≤ k) (m:ℕ):
  ϕ k (𝔵 ((k:ℝ)*(k-1)/2)+m) ≤ 
   (1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2):=by
 have E:(2:ℝ) ≤ k:=by exact_mod_cast j
 have D:0 ≤ 1-1/(k:ℝ):=by
  rw[ᾠ,ō (by linarith)]; linarith
 set τ₀:=𝔵 ((k:ℝ)*(k-1)/2) with G
 induction m with
 | zero=>simpa using (ᾒ k j τ₀).2
 | succ m ih=>
  rw[show τ₀+(m+1)=(τ₀+m)+1 by ring]
  simp only[ϕ]
  have B:(k:ℝ)*(k-1)/2-(((k*(τ₀+m+1):ℕ):ℝ)+1)/k ≤ 
    (1-1/(k:ℝ))*ϕ k (τ₀+m):=by
   have K:(k:ℝ)*(k-1)/2 ≤ τ₀:=Ϡ _
   have J:(((k*(τ₀+m+1):ℕ):ℝ)+1)/k>=(τ₀:ℝ)+1:=by
    rw[ge_iff_le,Ĥ (by linarith)]
    push_cast
    nlinarith
   have H:=Ģ D (ᾒ k j (τ₀+m)).1
   linarith
  rw[max_eq_left B,Ὓ]
  calc (1-1/(k:ℝ))*ϕ k (τ₀+m)
     ≤  (1-1/(k:ℝ))*((1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2)):=
        î ih D
   _=(1-1/(k:ℝ))^m*(1-1/(k:ℝ))*((k:ℝ)*(k-1)/2):=by ring
end Ä
end
section
namespace Å
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma ada (x:ℝ):0 ≤ 3+4*Ő x+Ő (2*x):=by
 rw[Real.cos_two_mul]; nlinarith[ĩ (1+Ő x)]
lemma wk {n:ℕ} (q:n≠0) (σ γ:ℝ):
  (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re=
   Λ n*Ù (-σ*Ñ n)*Ő (γ*Ñ n):=by
 rw[rj q]
 have B:(n:ℂ)≠0:=by exact_mod_cast q
 rw[ᾃ, ←  cpow_neg,cpow_def_of_ne_zero B]
 have A:Complex.log (n:ℂ)=(Ñ n:ℂ):=by
  rw[ ←  m7,ῗ (Ĝ n)]
 rw[A]
 have e:(Ñ n:ℂ)*-((σ:ℂ)+γ*I)=
   ((-σ*Ñ n:ℝ):ℂ)+((-(γ*Ñ n):ℝ):ℂ)*I:=by push_cast; ring
 rw[e,Complex.exp_add_mul_I, ←  ou, ←  Ť, ←  ť]
 simp only[mul_re,ð,ā,add_re,I_re,I_im,mul_im,add_im]
 rw[Real.cos_neg]
 ring
lemma zk {s:ℂ} (f:1<s.re):ä (ũ (λ n:ℕ ↦ (Λ n:ℂ)) s):=
 ArithmeticFunction.LSeriesSummable_vonMangoldt f
lemma ahk {σ γ:ℝ} (hσ:1<σ):
  0 ≤ 3*(-Ô Î (σ:ℂ)).re+
   4*(-Ô Î ((σ:ℂ)+γ*I)).re+
   (-Ô Î ((σ:ℂ)+((2*γ:ℝ):ℂ)*I)).re:=by
 have H:∀ γ':ℝ,-Ô Î ((σ:ℂ)+γ'*I)=
   ý (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ'*I):=by
  intro γ'
  have D:1<((σ:ℂ)+γ'*I).re:=by simp; exact hσ
  rw[ka D,Ὑ,
   ᾧ]
 have K:=H 0
 simp only[ofReal_zero,þ,ŵ] at K
 rw[K,H γ,H (2*γ)]
 have D:∀ γ':ℝ,1<((σ:ℂ)+γ'*I).re:=λ γ' ↦ by simp; exact hσ
 have P:1<(σ:ℂ).re:=by simp; exact hσ
 have j:=zk P
 have C:=zk (D γ)
 have B:=zk (D (2*γ))
 unfold ý
 rw[qk j,qk C,qk B,
   ←  𝕮, ←  𝕮]
 have sa:ä λ n ↦ 3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re:=by
  simpa using (rl.summable j).mul_left 3
 have J:ä λ n ↦ 4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re:=by
  simpa using (rl.summable C).mul_left 4
 have Q:ä λ n ↦ (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  simpa using (rl.summable B)
 have e:∑' n,(3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re+
   4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re)=
   ∑' n,3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re+
   ∑' n,4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   ∑' n,(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  rw[(sa.add J).tsum_add Q,sa.tsum_add J]
 rw[ ←  e]
 apply tsum_nonneg
 intro n
 rcases eq_or_ne n 0 with rfl | G
 ·simp
 have E:(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re=Λ n*Ù (-σ*Ñ n):=by
  have:=wk G σ 0
  simp only[ofReal_zero,þ,ŵ,Real.cos_zero,ĝ] at this
  exact this
 rw[E,wk G,wk G]
 have hΛ:0 ≤ Λ n:=ArithmeticFunction.vonMangoldt_nonneg
 have N:0<Ù (-σ*Ñ n):=ĳ _
 have O:=ada (γ*Ñ n)
 rw[show 2*γ*Ñ n=2*(γ*Ñ n) by ring]
 have:0 ≤ Λ n*Ù (-σ*Ñ n):=Ģ hΛ N.le
 nlinarith
lemma z4:∃ xg > 0,∃ abe:ℝ,∀ η:ℝ,0<η → η<xg → 
  (-Ô Î ((1+η:ℝ):ℂ)).re ≤ 1/η+abe:=by
 obtain ⟨C,B⟩:=log_deriv_riemannZeta_add_inv_sub_bounded.bound
 rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at B
 obtain ⟨ε,hε,A⟩:=B
 refine ⟨ε,hε,C,λ η hη q ↦ ?_⟩
 set s:ℂ:=((1+η:ℝ):ℂ) with k
 have G:s≠1:=by
  intro h; have:=ĸ re h; simp[k] at this; linarith
 have E:dist s 1<ε:=by
  rw[Ņ,k]
  have:((1+η:ℝ):ℂ)-1=(η:ℂ):=by push_cast; ring
  rw[this,Ĺ,Ě,Ċ hη]; exact q
 have F:=A E G
 simp only[Č,ĝ] at F
 set X:ℂ:=deriv Î s/Î s+(s-1)⁻¹ with D
 have j:(s-1)⁻¹=((1/η:ℝ):ℂ):=by
  rw[k]; push_cast; ring
 have e:-Ô Î s=((1/η:ℝ):ℂ)-X:=by
  rw[Ὑ,D, ←  j]; ring
 rw[e,sub_re,ð]
 have J:=ϡ X
 have H:=neg_le_abs X.re
 linarith
lemma ux {a:ℝ} (z:0<a) (N:ℕ):
  ∑ n∈Ĵ N,(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
 have A:∀ M:ℕ,∑ n∈Ĵ (M+2),(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
  intro M
  rw[fq,fq]
  have k:∑ i∈Ĵ M,((i+1+1:ℕ):ℝ)^(-(1+a)) ≤ 
    ∫ u in (1:ℝ)..1+M,u^(-(1+a)):=by
   have:=lx (x₀:=1) (a:=M) (f:=λ u:ℝ ↦ u^(-(1+a)))
    (by
     intro u B v _ d
     exact Ὗ (by linarith[B.1]) d (by linarith))
   refine ī (ϐ ?_) this
   apply û rfl
   intro i _
   push_cast; ring_nf
  have G:(0:ℝ) ≤ M:=Ĝ M
  have F:∫ u in (1:ℝ)..1+M,u^(-(1+a))=((1+M)^(-a)-1)/(-a):=by
   rw[pn (Or.inr ⟨by linarith,by
    rw[Ἷ (by linarith)]; norm_num⟩)]
   rw[show -(1+a)+1=-a by ring,oi]
  have H:0 ≤ (1+(M:ℝ))^(-a):=by positivity
  have C:((1+M)^(-a)-1)/(-a) ≤ 1/a:=by
   rw[𝖇, ←  ᾧ]
   apply ř (by linarith) z.le
  have D:((0:ℕ):ℝ)^(-(1+a))=0:=by
   rw[mw]; exact qu (by linarith)
  have E:((0+1:ℕ):ℝ)^(-(1+a))=1:=by simp
  rw[D,E]
  linarith
 calc ∑ n∈Ĵ N,(n:ℝ)^(-(1+a))
    ≤  ∑ n∈Ĵ (N+2),(n:ℝ)^(-(1+a)):=
       Ŷ (jn.mpr (by omega))
        (λ _ _ _ ↦ by positivity)
  _ ≤ 1+1/a:=A N
lemma abf {s:ℂ} (E:1<s.re):(s.re-1)/s.re ≤ ‖Î s‖:=by
 have k:=qj E
 rw[rn E] at k
 have A:ä λ n:ℕ ↦ ‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr E)
 set a:=s.re-1 with O
 have B:0<a:=by linarith
 have H:∀ n:ℕ,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+a)):=by
  intro n
  rw[r4]
  split_ifs with D
  ·positivity
  ·have Q:(1:ℝ) ≤ n:=by exact_mod_cast Ὺ.mpr D
   have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast 𝔧
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^s.re:=
         ř hμ (by positivity)
    _ = (n:ℝ)^(-(1+a)):=by
        rw[O,show -(1+(s.re-1))=-s.re by ring,Ἶ (by linarith),ώ]
 have G:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ 1+1/a:=by
  calc ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ ∑' n,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=ᾡ A
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+a)):=
       𝕱 H A (ᾤ.mpr (by linarith))
   _ ≤ 1+1/a:=
       lh (λ n ↦ by positivity) (ux B)
 have D:=ĸ norm k
 rw[ĉ,Č] at D
 have J:0<‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=by
  by_contra h; push Not at h
  have:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖=0:=le_antisymm h (ċ _)
  rw[this,ê] at D; exact zero_ne_one D
 have P:1+1/a=s.re/a:=by field_simp; ring
 rw[P] at G
 have K:‖Î s‖=1/‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=by
  field_simp; linarith
 rw[K,ħ (by linarith) J]
 rw[Ĥ B] at G
 nlinarith
end Å
namespace Æ
open Complex Set Filter Topology Metric
lemma 𝓻 {f:ℂ → ℂ} (hf:ç ℂ f) {ρ:ℂ} (K:Õ f ρ≠⊤):
  ∃ g:ℂ → ℂ,ç ℂ g∧g ρ≠0∧
   ∀ z,f z=(z-ρ)^(Ï f ρ)*g z:=by
 set n:=Ï f ρ with J
 have L:Õ f ρ=n:=(lk K).symm
 obtain ⟨H,a3m,B,hev⟩:=((hf.analyticAt ρ).analyticOrderAt_eq_natCast).mp L
 set g:ℂ → ℂ:=λ z ↦ if z=ρ then H ρ else f z/(z-ρ)^n with j
 refine ⟨g, ?_,by simp[j,B], ?_⟩
 ·intro z
  by_cases ñ:z=ρ
  ·subst ñ
   have:g =ᶠ[𝓝 z] H:=by
    filter_upwards[hev] with w G
    by_cases F:w=z
    ·simp[j,F]
    ·simp only[j,ã F,G,ύ]
     rw[ῢ _ (ᾄ _ (İ.mpr F))]
   exact a3m.differentiableAt.congr_of_eventuallyEq this
  ·have:g =ᶠ[𝓝 z] λ w ↦ f w/(w-ρ)^n:=by
    filter_upwards[ᾁ.mem_nhds ñ] with w G
    simp[j,show w≠ρ from G]
   refine DifferentiableAt.congr_of_eventuallyEq ?_ this
   exact (hf z).div (by fun_prop) (ᾄ _ (İ.mpr ñ))
 ·intro z
  by_cases ñ:z=ρ
  ·subst ñ
   have:=hev.self_of_nhds
   simp only[ύ] at this
   rw[this]; simp[j]
  ·simp only[j,ã ñ]
   rw[qa _ (ᾄ _ (İ.mpr ñ))]
lemma yb {f:ℂ → ℂ} (T:ç ℂ f) (N:∀ ρ,Õ f ρ≠⊤)
  (S:Finset ℂ):
  ∃ g:ℂ → ℂ,ç ℂ g∧(∀ ρ∈S,g ρ≠0)∧
   (∀ z,f z=(∏ ρ∈S,(z-ρ)^(Ï f ρ))*g z)∧
   ∀ w∉S,Õ g w=Õ f w:=by
 classical
 refine n7 S ?_ ?_
 ·exact ⟨f,T,by simp,by simp,λ _ _ ↦ rfl⟩
 ·intro a S L P
  obtain ⟨g,Q,E,H,B⟩:=P
  have k:Õ g a=Õ f a:=B a L
  obtain ⟨D,hg',G,j⟩:=𝓻 Q (by rw[k]; exact N a)
  have R:Ï g a=Ï f a:=by
   unfold Ï; rw[k]
  rw[R] at j
  refine ⟨D,hg', ?_, ?_, ?_⟩
  ·intro ρ C
   rw[Ἰ] at C
   rcases C with rfl | C
   ·exact G
   ·intro K; apply E ρ C; rw[j ρ,K,ê]
  ·intro z; rw[os L,H z,j z]; ring
  ·intro w J
   rw[Ἰ,not_or] at J
   have e:g=(λ z ↦ (z-a)^(Ï f a))*D:=funext j
   have M:Õ g w=
     Õ (λ z ↦ (z-a)^(Ï f a)) w+Õ D w:=by
    rw[e]; exact o0 (by fun_prop) (hg'.analyticAt w)
   have K:Õ (λ z ↦ (z-a)^(Ï f a)) w=0:=
    ώ.mpr (Or.inr (ᾄ _ (İ.mpr J.1)))
   rw[K,ϟ] at M
   rw[ ←  M,B w J.2]
lemma wc (ρ z:ℂ) (m:ℕ):
  Ô (λ w ↦ (w-ρ)^m) z=m/(z-ρ):=by
 rw[logDeriv_fun_pow (by fun_prop) m]
 simp[Ὑ,ᾃ]
lemma 𝓵 {f:ℂ → ℂ} (hf:ç ℂ f) (uq:∀ ρ,Õ f ρ≠⊤)
  {k:ℂ} {u:ℝ} (hu:0<u) (ai9:f k≠0) (S:Finset ℂ)
  (zl:∀ ρ∈S,ρ∈Ò k (11/5*u))
  (aaw:∀ ρ∈Ò k (11/5*u),f ρ=0 → ρ∈S)
  {M:ℝ} (hM:1 ≤ M) (R:∀ z∈sphere k (12/5*u),‖f z‖ ≤ M*‖f k‖)
  {z:ℂ} (ñ:z∈Ò k (2*u)) (zv:f z≠0):
  ‖Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)‖ ≤ 
   420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1)/u:=by
 classical
 obtain ⟨g,hg,hgS,hfg,-⟩:=yb hf uq S
 set m:ℂ → ℕ:=λ ρ ↦ Ï f ρ with hm
 set N:ℕ:=∑ ρ∈S,m ρ with hN
 set P:ℂ → ℂ:=λ w ↦ ∏ ρ∈S,(w-ρ)^m ρ with hP
 have L:∀ w,f w=P w*g w:=hfg
 have Q:∀ w∈Ò k (11/5*u),g w≠0:=by
  intro w G h0
  by_cases X:w∈S
  ·exact hgS w X h0
  ·exact X (aaw w G (by rw[L w,h0,ê]))
 have arc:g k≠0:=Q k (ę (by positivity))
 have afa:∀ w∈sphere k (12/5*u),(u/5:ℝ)^N ≤ ‖P w‖:=by
  intro w G
  simp only[hP,ra,ἲ]
  rw[hN, ←  𝖂]
  apply 𝕳 (λ _ _ ↦ by positivity)
  intro ρ V
  apply Ĉ (by positivity)
  have Z:=zl ρ V
  rw[á,Ņ] at Z
  rw[mem_sphere,Ņ] at G
  have:=qs (w-k) (ρ-k)
  have e:(w-k)-(ρ-k)=w-ρ:=by ring
  rw[e] at this; linarith
 have ard:‖P k‖ ≤ (11/5*u:ℝ)^N:=by
  simp only[hP,ra,ἲ]
  rw[hN, ←  𝖂]
  apply 𝕳 (λ _ _ ↦ by positivity)
  intro ρ V
  apply Ĉ (ċ _)
  have Z:=zl ρ V
  rw[á,Ņ] at Z
  rw[norm_sub_rev]; exact Z
 have anh:∀ w∈Ò k (11/5*u),‖g w‖ ≤ M*‖f k‖/(u/5)^N:=by
  intro w G
  apply me (U:=ball k (12/5*u)) isBounded_ball
   hg.diffContOnCl
  ·intro v J
   rw[frontier_ball _ (by positivity)] at J
   have Y:=afa v J
   have avy:0<‖P v‖:=ἰ (by positivity) Y
   have hfv:‖f v‖=‖P v‖*‖g v‖:=by rw[L,ĉ]
   calc ‖g v‖=‖f v‖/‖P v‖:=by rw[hfv]; field_simp
    _ ≤ M*‖f k‖/(u/5)^N:=
        su (by positivity) (R v J) (by positivity) Y
  ·rw[n3 _ (by positivity)]
   exact í (by nlinarith) G
 have ajr:∀ w∈Ò k (11/5*u),‖g w‖ ≤ M*11^N*‖g k‖:=by
  intro w G
  have a3o:‖f k‖ ≤ ‖g k‖*(11/5*u)^N:=by
   rw[L,ĉ,Ŵ]
   exact î ard (ċ _)
  have hu5:0<(u/5)^N:=by positivity
  have e:(11/5*u:ℝ)^N/(u/5)^N=11^N:=by
   rw[ ←  ἀ]; congr 1; field_simp
  calc ‖g w‖ ≤ M*‖f k‖/(u/5)^N:=anh w G
   _ ≤ M*(‖g k‖*(11/5*u)^N)/(u/5)^N:=by gcongr
   _=M*‖g k‖*((11/5*u)^N/(u/5)^N):=by ring
   _=M*11^N*‖g k‖:=by rw[e]; ring
 set φ:ℂ → ℂ:=λ w ↦ deriv g w/g w with abr
 have hφ:à ℂ φ (ball k (11/5*u)):=λ w G ↦ 
  (((hg.analyticAt w).deriv.differentiableAt).div (hg w)
   (Q w (Đ G))).differentiableWithinAt
 obtain ⟨h,hh0,K⟩:=(hφ.isExactOn_ball).with_val_at k 0
 have xm:∀ w∈ball k (11/5*u),g w*ϙ (-h w)=g k:=by
  intro w G
  have yc:à ℂ (λ w ↦ g w*ϙ (-h w)) (ball k (11/5*u)):=
   λ v J ↦ ((hg v).mul ((K v J).differentiableAt.neg.cexp)).differentiableWithinAt
  have are:EqOn (deriv λ w ↦ g w*ϙ (-h w)) 0 (ball k (11/5*u)):=by
   intro v J
   have hd:ÿ (λ w ↦ g w*ϙ (-h w)) _ v:=
    (hg v).hasDerivAt.mul ((K v J).neg.cexp)
   rw[hd.deriv]
   have hgv:=Q v (Đ J)
   simp only[abr,om,ru]
   field_simp
   ring
  have:=(isOpen_ball).is_const_of_deriv_eq_zero (convex_ball k _).isPreconnected yc are
   G (mem_ball_self (by positivity))
  rw[this,hh0,𝕶,m1,ĝ]
 have tu:∀ w∈ball k (11/5*u),(h w).re ≤ Ñ M+N*Ñ 11:=by
  intro w G
  have hgw:g w=g k*ϙ (h w):=by
   rw[ ←  xm w G,ϋ, ←  ῐ,neg_add_cancel,m1,ĝ]
  have hn:‖g w‖=‖g k‖*Ù (h w).re:=by rw[hgw,ĉ,p5]
  have hr:=ajr w (Đ G)
  rw[hn] at hr
  have ani:0<‖g k‖:=Ἧ.mpr arc
  have hle:Ù (h w).re ≤ M*11^N:=by
   have:=hr; rw[Ŵ (M*11^N)] at this
   exact lg this ani
  have tj:0<M*11^N:=by positivity
  have:=(Ὣ tj).mpr hle
  rw[Ļ (by positivity) (by positivity),ń] at this
  exact this
 set A:ℝ:=Ñ M+N*Ñ 11+1 with ajs
 have hA:0<A:=by
  have Z:=ĵ hM
  have h2:0 ≤ (N:ℝ)*Ñ 11:=
   Ģ (Ĝ _) (ĵ (by norm_num))
  linarith
 have hBC:∀ v∈Ò k (21/10*u),‖h v‖ ≤ 42*A:=by
  intro v J
  set H:ℂ → ℂ:=λ w ↦ h (k+w) with hH
  have u3:∀ w∈ball (0:ℂ) (11/5*u),k+w∈ball k (11/5*u):=by
   intro w G
   rw[m3] at G
   rw[mem_ball,Ņ,𝕾]; exact G
  have hHd:à ℂ H (ball 0 (11/5*u)):=λ w G ↦ 
   (((K (k+w) (u3 w G)).differentiableAt).comp w
    (ū.const_add k)).differentiableWithinAt
  have wd:MapsTo H (ball 0 (11/5*u)) {z | z.re ≤ A}:=by
   intro w G
   simp only[o1,hH]
   have:=tu (k+w) (u3 w G)
   linarith
  have hH0:H 0=0:=by simp[hH,hh0]
  rw[á,Ņ] at J
  have G:v-k∈ball (0:ℂ) (11/5*u):=by
   rw[m3]; nlinarith
  have hb:=pg hA hHd wd (by positivity) G hH0
  simp only[hH,add_sub_cancel] at hb
  refine hb.trans ?_
  have xo:0<11/5*u-‖v-k‖:=by nlinarith
  rw[ĕ xo]
  nlinarith[ċ (v-k)]
 have ado:z∈ball k (11/5*u):=by
  rw[á] at ñ; rw[mem_ball]; nlinarith
 have ahl:‖deriv h z‖ ≤ 42*A/(u/10):=by
  apply gu (by positivity)
  ·apply i2
   rw[n3 _ (by positivity)]
   intro v J
   apply (K v ?_).differentiableAt.differentiableWithinAt
   rw[á] at J ñ; rw[mem_ball]
   nlinarith[pq v z k]
  ·intro v J
   apply hBC
   rw[mem_sphere] at J; rw[á] at ñ ⊢
   nlinarith[pq v z k]
 have hdz:deriv h z=φ z:=(K z ado).deriv
 have hPz:P z≠0:=λ h0 ↦ zv (by rw[L,h0,þ])
 have hgz:g z≠0:=Q z (Đ ado)
 have hPd:ë ℂ P z:=by simp only[hP]; fun_prop
 have ur:Ô f z=Ô P z+Ô g z:=by
  rw[show f=λ w ↦ P w*g w from funext L]
  exact tf z hPz hgz hPd (hg z)
 have anj:Ô P z=∑ ρ∈S,(m ρ:ℂ)/(z-ρ):=by
  have te:∀ ρ∈S,(z-ρ)^m ρ≠0:=λ ρ V ↦ (𝕬.mp hPz) ρ V
  rw[hP,sj (f:=λ ρ w ↦ (w-ρ)^m ρ) te (λ ρ _ ↦ by fun_prop)]
  exact û rfl (λ ρ _ ↦ wc ρ z (m ρ))
 have ajt:Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)=deriv h z:=by
  rw[hdz,ur,anj]
  simp only[hm,abr,Ὑ]
  ring
 rw[ajt]
 calc ‖deriv h z‖ ≤ 42*A/(u/10):=ahl
  _ = 420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1)/u:=by
      rw[ajs,hN]; push_cast; field_simp; ring
end Æ
namespace Ç
open Complex Set Filter Topology Metric Å Æ
def ᾶ (α A vd:ℝ):Prop:=
 ∀ s:ℂ,vd ≤ |s.im| → 1-Ñ |s.im|^(-α) ≤ s.re → s.re ≤ 3 → 
  ‖Î s‖ ≤ Ñ |s.im|^A
def Ų:Prop:=∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,Î ρ=0 → 0<ρ.re → afb ≤ |ρ.im| → 
    ρ.re ≤ 1-K*Ñ (Ñ |ρ.im|)/Ñ |ρ.im|
lemma ŕ {s:ℂ} (d:s≠1):Ð s=(s-1)*Î s:=by
 rw[mg d, ←  ϋ,mul_inv_cancel₀ (İ.mpr d),Œ]
lemma ᾷ (ρ:ℂ):Õ Ð ρ≠⊤:=by
 have hA:õ ℂ Ð univ:=λ z _ ↦ Ξ.analyticAt z
 have j:Ð 2≠0:=by
  rw[ŕ (by norm_num)]
  exact ὤ (by norm_num) (p7 (by norm_num))
 have g:Õ Ð 2=0:=ώ.mpr (Or.inr j)
 exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ ρ)
  (by rw[g]; exact ENat.zero_ne_top)
lemma 𝔀 {f:ℂ → ℂ} (hf:ç ℂ f) {U:Set ℂ} {ρ:ℂ} (x:ρ∈U):
  ş f U ρ=(Ï f ρ:ℤ):=by
 have hA:AnalyticAt ℂ f ρ:=hf.analyticAt ρ
 have j:MeromorphicOn f U:=λ z _ ↦ (hf.analyticAt z).meromorphicAt
 rw[qh j x,hA.meromorphicOrderAt_eq]
 unfold Ï
 generalize Õ f ρ=k
 induction k using 𝖀 <;> simp
lemma aju {f:ℂ → ℂ} (hf:ç ℂ f) {ρ:ℂ} (B:Õ f ρ≠⊤)
  (z:f ρ=0):1 ≤ Ï f ρ:=by
 have C:Õ f ρ≠0:=by
  intro h
  rw[ώ] at h
  rcases h with h | h
  ·exact h (hf.analyticAt ρ)
  ·exact h z
 by_contra d
 push Not at d
 have:Ï f ρ=0:=by omega
 apply C
 rw[ ←  lk B,this]; rfl
lemma zm:Ñ 11<5/2:=by
 rw[m6 (by norm_num)]
 have d:=ᾢ
 have f:(3/2:ℝ) ≤ Ù (1/2):=by linarith[ϓ (1/2:ℝ)]
 have:Ù (5/2)=Ù 1*Ù 1*Ù (1/2):=by
  rw[ ←  Į, ←  Į]; norm_num
 rw[this]
 have:(2.7182818283:ℝ)*2.7182818283*(3/2) ≤ Ù 1*Ù 1*Ù (1/2):=by
  apply Ď _ f (by norm_num) (by positivity)
  exact Ď d.le d.le (by norm_num) (by positivity)
 linarith
lemma 𝓯 {t η u B:ℝ} (ht:4 ≤ |t|) (hη:0<η) (ank:η ≤ 1) (hu:0<u)
  (x8:u ≤ 1/3) (hB:1 ≤ B)
  (hbd:∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*u),‖Î z‖ ≤ B):
  (-Ô Î (((1+η:ℝ):ℂ)+t *I)).re ≤ 
    1+13100*(Ñ (4*B/η)+1)/u∧
   ∀ ρ,Î ρ=0 → ρ∈Ò (((1+η:ℝ):ℂ)+t *I) (11/5*u) → 
    (-Ô Î (((1+η:ℝ):ℂ)+t *I)).re ≤ 
     1+13100*(Ñ (4*B/η)+1)/u-(1/((((1+η:ℝ):ℂ)+t *I)-ρ)).re:=by
 classical
 set E:ℂ:=((1+η:ℝ):ℂ)+t *I with ai9
 have Q:E.re=1+η:=by simp[ai9]
 have T:E.im=t:=by simp[ai9]
 have t8:0< |t|:=by linarith
 have xp:∀ w:ℂ,‖w-E‖ ≤ 12/5*u → w≠1:=by
  intro w P h
  rw[h] at P
  have Y:|(1-E).im| ≤ ‖1-E‖:=ň _
  have V:(1-E).im=-t:=by rw[sub_im,one_im,T,zero_sub]
  rw[V,ſ] at Y
  linarith
 have K:E≠1:=xp E (by rw[Α,Ἇ]; linarith)
 have auh:Î E≠0:=p7 (by rw[Q]; linarith)
 have zv:Ð E≠0:=by
  rw[ŕ K]; exact ὤ (İ.mpr K) auh
 have aah:|t| *η/2 ≤ ‖Ð E‖:=by
  rw[ŕ K,ĉ]
  have Y:|t| ≤ ‖E-1‖:=by
   have:=ň (E-1)
   rwa[sub_im,T,one_im,Ϻ] at this
  have V:=abf (s:=E) (by rw[Q]; linarith)
  rw[Q] at V
  have h3:η/2 ≤ (1+η-1)/(1+η):=by
   rw[show 1+η-1=η by ring,ħ (by norm_num) (by linarith)]; nlinarith
  calc |t| *η/2=|t| *(η/2):=by ring
   _ ≤ ‖E-1‖*‖Î E‖:=
       Ď Y (h3.trans V) (by linarith) (ċ _)
 have hup:∀ w∈sphere E (12/5*u),‖Ð w‖ ≤ 2*|t| *B:=by
  intro w P
  have zu:‖w-E‖=12/5*u:=by rw[mem_sphere,Ņ] at P; exact P
  have hw1:w≠1:=xp w zu.le
  rw[ŕ hw1,ĉ]
  have tu:|w.re-(1+η)| ≤ 12/5*u:=by
   have:=ϡ (w-E); rwa[sub_re,Q,zu] at this
  have um:|w.im-t| ≤ 12/5*u:=by
   have:=ň (w-E); rwa[sub_im,T,zu] at this
  have hn:‖w-1‖ ≤ 2*|t|:=by
   have:=Ἣ (w-1)
   have Y:|(w-1).re| ≤ 9/5:=by
    rw[sub_re,one_re]; rw[ö] at tu ⊢; constructor <;> linarith
   have V:|(w-1).im| ≤ |t|+4/5:=by
    rw[sub_im,one_im,Ϻ]
    have:=ἕ w.im t; linarith
   linarith
  calc ‖w-1‖*‖Î w‖ ≤ (2*|t|)*B:=
        Ď hn (hbd w P) (ċ _) (by linarith)
   _=2*|t| *B:=by ring
 set M:ℝ:=4*B/η with af1
 have w6:1 ≤ M:=by rw[af1,Ĥ hη]; linarith
 have hMf:2*|t| *B ≤ M*‖Ð E‖:=by
  calc 2*|t| *B=M*(|t| *η/2):=by
        rw[af1,ῇ,eq_div_iff hη.ne']; ring
   _ ≤ M*‖Ð E‖:=î aah (by linarith)
 have H:∀ w∈sphere E (12/5*u),‖Ð w‖ ≤ M*‖Ð E‖:=
  λ w P ↦ (hup w P).trans hMf
 set Z:Set ℂ:={ρ | Î ρ=0∧ρ∈Ò E (11/5*u)} with hZ
 have azw:Z.Finite:=by
  apply ((Ü E (11/5*u)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,G⟩
  exact ⟨G,h0⟩
 set S:=azw.toFinset with hS
 have aie:∀ ρ∈Ò E (11/5*u),ρ≠1:=by
  intro ρ G; apply xp; rw[á,Ņ] at G; linarith
 have zl:∀ ρ∈S,ρ∈Ò E (11/5*u):=by
  intro ρ G; rw[hS,Ğ] at G; exact G.2
 have av6:∀ ρ∈S,Î ρ=0:=by
  intro ρ G; rw[hS,Ğ] at G; exact G.1
 have aaw:∀ ρ∈Ò E (11/5*u),Ð ρ=0 → ρ∈S:=by
  intro ρ G h0
  have yd:=aie ρ G
  rw[ŕ yd] at h0
  rw[hS,Ğ]
  exact ⟨(𝔬.mp h0).resolve_left (İ.mpr yd),G⟩
 have hS1:∀ ρ∈S,Ð ρ=0:=by
  intro ρ G; rw[ŕ (aie ρ (zl ρ G)),av6 ρ G,ê]
 have U:(0:ℝ)<11/5*u:=by linarith
 have h12:(0:ℝ)<12/5*u:=by linarith
 have a3p:1 ≤ M*‖Ð E‖:=by
  refine ī ?_ hMf
  nlinarith[Ď ht hB (by norm_num) (Ŕ t)]
 have hJ:=p8 (c:=E) (r:=11/5*u) (R:=12/5*u)
  (f:=Ð) (by rw[Ċ U]; exact U)
  (by rw[Ċ U,Ċ h12]; linarith) a3p
  (λ z _ ↦ Ξ.analyticAt z) zv
  (by rw[Ċ h12]; exact H)
 rw[Ċ U] at hJ
 have anl:0<‖Ð E‖:=Ἧ.mpr zv
 have hRr:12/5*u/(11/5*u)=12/11:=by
  rw[mul_div_mul_right _ _ hu.ne']; norm_num
 rw[mul_div_cancel_right₀ M anl.ne',hRr] at hJ
 have xh:𝔯 (ş Ð (Ò E (11/5*u)))
   ⊆ ↑S:=by
  intro w P
  have hwB:w∈Ò E (11/5*u):=
   (ş Ð _).supportWithinDomain P
  rw[ŉ]
  apply aaw w hwB
  by_contra ñ
  apply P
  rw[𝔀 Ξ hwB]
  have:Õ Ð w=0:=ώ.mpr (Or.inr ñ)
  simp[Ï,this]
 rw[k7 _ xh] at hJ
 push_cast at hJ
 have hlM:0 ≤ Ñ M:=ĵ w6
 have hN:((∑ ρ∈S,Ï Ð ρ:ℕ):ℝ) ≤ 12*Ñ M:=by
  have e:((∑ ρ∈S,Ï Ð ρ:ℕ):ℝ)=
    ∑ ρ∈S,((ş Ð (Ò E (11/5*u)) ρ:ℤ):ℝ):=by
   push_cast
   apply û rfl
   intro ρ G
   rw[𝔀 Ξ (zl ρ G)]
   norm_cast
  rw[e]
  refine hJ.trans ?_
  have ur:1/12 ≤ Ñ (12/11):=by
   have:=ἠ (show (0:ℝ)<12/11 by norm_num)
   norm_num at this ⊢; linarith
  calc Ñ M/Ñ (12/11) ≤ Ñ M/(1/12):=
        Ş hlM (by norm_num) ur
   _=12*Ñ M:=by ring
 obtain ⟨sc,hsc⟩:∃ sc:ℂ,
   sc=∑ ρ∈S,(Ï Ð ρ:ℂ)/(E-ρ):=⟨_,rfl⟩
 have hL:=𝓵 Ξ ᾷ hu zv S
  zl aaw w6 H (ę (by linarith)) zv
 rw[ ←  hsc] at hL
 have av7:‖Ô Ð E-sc‖ ≤ 13100*(Ñ M+1)/u:=by
  refine hL.trans (ř ?_ hu.le)
  have av8:=zm
  have ast:0 ≤ Ñ 11:=ĵ (by norm_num)
  have:=Ď hN av8.le ast (by linarith)
  nlinarith
 have hev:Î =ᶠ[𝓝 E] λ w ↦ Ð w/(w-1):=by
  filter_upwards[ᾁ.mem_nhds K] with w P
  have zu:w≠1:=P
  rw[ŕ zu,ῢ _ (İ.mpr zu)]
 have hld:Ô Î E=Ô Ð E-1/(E-1):=by
  rw[(oz hev).self_of_nhds,
   tg (f:=Ð) (g:=λ w ↦ w-1) E zv
    (show E-1≠0 from İ.mpr K) (Ξ E) (by fun_prop)]
  congr 1
  simp[Ὑ]
 have hinv:‖1/(E-1)‖ ≤ 1:=by
  rw[ź,Č,ō (Ἧ.mpr (İ.mpr K))]
  have:=ň (E-1)
  rw[sub_im,T,one_im,Ϻ] at this
  linarith
 have aui:sc.re=∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  rw[hsc,Complex.re_sum]
  apply û rfl
  intro ρ _
  rw[ᾮ, ←  m7,Complex.re_ofReal_mul]
 have vw:∀ ρ∈S,0 ≤ (1/(E-ρ)).re:=by
  intro ρ G
  have yd:ρ.re<1:=by
   by_contra h; push Not at h; exact ὅ h (av6 ρ G)
  rw[ώ,Complex.inv_re]
  apply Ū _ (Complex.normSq_nonneg _)
  rw[sub_re,Q]; linarith
 have u5:(-Ô Î E).re ≤ 1+13100*(Ñ M+1)/u-
   ∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  rw[hld,neg_sub,sub_re, ←  aui]
  have Y:= ot (1/(E-1))
  have V:=ϡ (Ô Ð E-sc)
  rw[ö,sub_re] at V
  linarith[V.1]
 have af3:0 ≤ ∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=
  ŧ (λ ρ G ↦ Ģ (Ĝ _) (vw ρ G))
 refine ⟨by linarith, ?_⟩
 intro ρ yw ahm
 have X:ρ∈S:=by rw[hS,Ğ]; exact ⟨yw,ahm⟩
 have hm1:(1:ℝ) ≤ Ï Ð ρ:=by
  exact_mod_cast aju Ξ (ᾷ ρ)
   (hS1 ρ X)
 have a6s:=𝖆
  (f:=λ ρ ↦ (Ï Ð ρ:ℝ)*(1/(E-ρ)).re)
  (λ ρ G ↦ Ģ (Ĝ _) (vw ρ G)) X
 have Y:(1/(E-ρ)).re ≤ (Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  nlinarith[vw ρ X]
 linarith[u5]
lemma auj {α α' A A' vd anm:ℝ} (h:ᾶ α A vd) (hα:α ≤ α') (z:A ≤ A') (x:vd ≤ anm)
  (f:3 ≤ anm):ᾶ α' A' anm:=by
 intro s k C g
 have B:3 ≤ |s.im|:=f.trans k
 have p:1 ≤ Ñ |s.im|:=by
  have q:Ù 1 ≤ |s.im|:=by have:=ὣ; linarith
  have:=ĥ (ĳ 1) q; rwa[ᾀ] at this
 have q:Ñ |s.im|^(-α') ≤ Ñ |s.im|^(-α):=
  ĺ p (by linarith)
 calc ‖Î s‖ ≤ Ñ |s.im|^A:=h s (x.trans k) (by linarith) g
  _ ≤ Ñ |s.im|^A':=ĺ p z
lemma Ῥ {α A vd:ℝ} (q:ᾶ α A vd) (H:0 ≤ A) (hα:0 ≤ α) {T t η θ:ℝ}
  (O:vd+4 ≤ T) (K:3 ≤ vd) (F:T ≤ |t|) (J:|t| ≤ 2*T) (hη:0<η)
  (x:η ≤ θ/5) (N:θ ≤ 1) (hθ:θ ≤ (2*Ñ T)^(-α)):
  ∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*(θ/3)),
   ‖Î z‖ ≤ (2*Ñ T)^A:=by
 intro z ñ
 rw[mem_sphere,Ņ] at ñ
 have C:|z.re-(1+η)| ≤ 12/5*(θ/3):=by
  have:=ϡ (z-(((1+η:ℝ):ℂ)+t *I))
  rw[ñ] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).re=z.re-(1+η):=by simp
  rwa[e] at this
 have P:|z.im-t| ≤ 12/5*(θ/3):=by
  have:=ň (z-(((1+η:ℝ):ℂ)+t *I))
  rw[ñ] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).im=z.im-t:=by simp
  rwa[e] at this
 have M:0 ≤ θ:=by linarith
 rw[ö] at C
 have L:T-1 ≤ |z.im|:=by
  have:=ἕ t z.im; rw[ὂ] at this; linarith
 have D:|z.im| ≤ 2*T+1:=by
  have:=ἕ z.im t; linarith
 have Q:0<T:=by linarith
 have g:0<Ñ |z.im|:=ϑ (by linarith)
 have k:Ñ |z.im| ≤ 2*Ñ T:=by
  calc Ñ |z.im| ≤ Ñ (T^2):=ĥ (by linarith) (by nlinarith)
   _=2*Ñ T:=by rw[ń]; norm_num
 have E:θ ≤ Ñ |z.im|^(-α):=
  hθ.trans (Ὗ g k (by linarith))
 calc ‖Î z‖ ≤ Ñ |z.im|^A:=q z (by linarith) (by linarith) (by linarith)
  _ ≤ (2*Ñ T)^A:=ϲ g.le k H
lemma ari {α A vd:ℝ} (hGB:ᾶ α A vd) (bdn:1/2 ≤ α) (bdo:α<1) (hA:0 ≤ A)
  (af6:3 ≤ vd):Ų:=by
 obtain ⟨xg,ajv,F,azx⟩:=z4
 intro K
 obtain ⟨c,ajw⟩:∃ c:ℝ,c=2000000*(A+4):=⟨_,rfl⟩
 have t9:0<c:=by rw[ajw]; linarith
 have hc5:5 ≤ c:=by rw[ajw]; linarith
 obtain ⟨Z,al8⟩:∃ Z:ℝ,Z=max K 0:=⟨_,rfl⟩
 have a3q:K ≤ Z:=by rw[al8]; exact ğ _ _
 have bdp:0 ≤ Z:=by rw[al8]; exact ļ _ _
 obtain ⟨ε,al9⟩:∃ ε:ℝ,ε=1-α:=⟨_,rfl⟩
 have hε:0<ε:=by rw[al9]; linarith
 obtain ⟨X₀,ann⟩:∃ X₀:ℝ,X₀=max (max 1 (4*(3*|F|+5))) (2/xg):=⟨_,rfl⟩
 have hX1:1 ≤ X₀:=by rw[ann]; exact ī (ğ _ _) (ğ _ _)
 have hX2:4*(3*|F|+5) ≤ X₀:=by rw[ann]; exact ī (ļ _ _) (ğ _ _)
 have hX3:2/xg ≤ X₀:=by rw[ann]; exact ļ _ _
 have e1:∀ᶠ L:ℝ in Ć,X₀ ≤ Ñ L:=rm.eventually_ge_atTop X₀
 have e2:∀ᶠ L:ℝ in Ć,c*Ñ L ≤ L^(1/2:ℝ):=by
  have h:=(m4 (r:=1/2) (by norm_num)).bound (uc.mpr t9)
  filter_upwards[h,Ę (1:ℝ)] with L hL W
  rw[Ě,Ě,ġ (ĵ W),
   ġ (Ἀ (by linarith) _)] at hL
  calc c*Ñ L ≤ c*(1/c*L^(1/2:ℝ)):=î hL t9.le
   _=L^(1/2:ℝ):=by rw[ ←  ϋ,ῄ t9.ne',Œ]
 have e3:∀ᶠ L:ℝ in Ć,14*c*Z*Ñ L^2 ≤ L^ε:=by
  obtain ⟨d,hd⟩:∃ d:ℝ,d=14*c*Z:=⟨_,rfl⟩
  have hd0:0 ≤ d:=by rw[hd]; positivity
  have h:=(m4 (r:=ε/2) (by linarith)).bound
   (uc.mpr (show (0:ℝ)<d+1 by linarith))
  filter_upwards[h,Ę (1:ℝ)] with L hL W
  rw[Ě,Ě,ġ (ĵ W),
   ġ (Ἀ (by linarith) _)] at hL
  have vc:0<L:=by linarith
  have hpow:(L^(ε/2))^2=L^ε:=by
   rw[ ←  ϊ, ←  Ε vc.le]; congr 1; push_cast; ring
  have aax:=ĵ W
  have h2:Ñ L^2 ≤ (1/(d+1))^2*L^ε:=by
   rw[ ←  hpow, ←  ŝ]; exact Ĉ aax hL 2
  rw[ ←  hd]
  have a3r:0 ≤ L^ε:=Ἀ vc.le _
  have hdd:d*(1/(d+1))^2 ≤ 1:=by
   rw[ἀ,ᾞ,ᾥ,ō (by positivity)]; nlinarith
  calc d*Ñ L^2 ≤ d*((1/(d+1))^2*L^ε):=î h2 hd0
   _=(d*(1/(d+1))^2)*L^ε:=by ring
   _ ≤ 1*L^ε:=ą hdd a3r
   _=L^ε:=Œ _
 obtain ⟨L₁,azy⟩:=eventually_atTop.mp (e1.and (e2.and e3))
 refine ⟨max (vd+4) (Ù L₁),λ ρ yw bcf hT ↦ ?_⟩
 have bdq:ρ.re<1:=by
  by_contra h; push Not at h; exact ὅ h yw
 obtain ⟨T,H⟩:∃ T,T=|ρ.im|:=⟨_,rfl⟩
 rw[ ←  H] at hT ⊢
 have hT4:vd+4 ≤ T:=(ğ _ _).trans hT
 have hTe:Ù L₁ ≤ T:=(ļ _ _).trans hT
 have ua:0<T:=by linarith
 obtain ⟨L,O⟩:∃ L,L=Ñ T:=⟨_,rfl⟩
 rw[ ←  O]
 have awb:L₁ ≤ L:=by
  rw[O]; have:=ĥ (ĳ _) hTe; rwa[ᾀ] at this
 obtain ⟨hX,hc2,hc3⟩:=azy L awb
 obtain ⟨D,afc⟩:∃ D,D=Ñ L:=⟨_,rfl⟩
 rw[ ←  afc] at hX hc2 hc3 ⊢
 have ano:1 ≤ D:=hX1.trans hX
 have Q:0<L:=by rw[O]; exact ϑ (by linarith)
 have hLe:Ù 1 ≤ L:=by
  rw[ ←  ϛ Q, ←  afc]; exact Ŏ.mpr ano
 have hL2:2 ≤ L:=by have:=ᾢ; linarith
 have h2L:1 ≤ 2*L:=by linarith
 have S:0<2*L:=by linarith
 obtain ⟨θ,M⟩:∃ θ:ℝ,θ=(2*L)^(-α):=⟨_,rfl⟩
 have P:0<θ:=by rw[M]; exact Ἆ S _
 have zj:θ ≤ 1:=by rw[M]; exact Ῡ h2L (by linarith)
 have awd:1/(2*L) ≤ θ:=by
  rw[M,ώ, ←  o2]
  exact ĺ h2L (by linarith)
 have ajx:θ=(2:ℝ)^(-α)*L^(-α):=by
  rw[M,Ϝ (by norm_num) Q.le]
 have h2a:(2:ℝ)^(-α) ≤ 1:=Ῡ (by norm_num) (by linarith)
 have h2b:(1/2:ℝ) ≤ (2:ℝ)^(-α):=by
  rw[show (1/2:ℝ)=(2:ℝ)^(-1:ℝ) by rw[o2]; norm_num]
  exact ĺ (by norm_num) (by linarith)
 have hLa:L^(-α) ≤ L^(-(1/2:ℝ)):=
  ĺ (by linarith) (by linarith)
 have awe:0<L^(-α):=Ἆ Q _
 have auk:c*D*θ ≤ 1:=by
  have Y:θ ≤ L^(-(1/2:ℝ)):=by
   rw[ajx]
   calc (2:ℝ)^(-α)*L^(-α) ≤ 1*L^(-α):=ą h2a awe.le
    _=L^(-α):=Œ _
    _ ≤ L^(-(1/2:ℝ)):=hLa
  have h2:L^(1/2:ℝ)*L^(-(1/2:ℝ))=1:=by
   rw[ ←  œ Q]; norm_num
  calc c*D*θ ≤ L^(1/2:ℝ)*L^(-(1/2:ℝ)):=
        Ď hc2 Y P.le (Ἀ Q.le _)
   _=1:=h2
 have V:0<c*D:=Ŭ t9 (by linarith)
 obtain ⟨η,J⟩:∃ η:ℝ,η=θ/(c*D):=⟨_,rfl⟩
 have U:0<η:=by rw[J]; exact Ἅ P V
 have awf:θ^2 ≤ η:=by
  rw[J,Ĥ V]
  linarith[î auk P.le]
 have apr:η ≤ θ/5:=by
  rw[J]
  exact Ş P.le (by norm_num)
   (by linarith[Ď hc5 ano (by norm_num) t9.le])
 have aps:η ≤ 1/D:=by
  rw[J,ħ V (by linarith)]
  linarith[ą zj (by linarith:(0:ℝ) ≤ D),
   ą (by linarith:(1:ℝ) ≤ c) (by linarith:(0:ℝ) ≤ D)]
 have ank:η ≤ 1:=aps.trans (by rw[ō (by linarith)]; exact ano)
 have arj:η<xg:=by
  have Y:2 ≤ D*xg:=by have:=hX3.trans hX; rwa[ĕ ajv] at this
  have h2:1/D ≤ xg/2:=by rw[ħ (by linarith) (by norm_num)]; linarith
  linarith
 have bdr:η*(3*|F|+5) ≤ 1/4:=by
  have h4:4*(3*|F|+5) ≤ D:=hX2.trans hX
  calc η*(3*|F|+5) ≤ (1/D)*(3*|F|+5):=
        ą aps (by positivity)
   _ ≤ 1/4:=by rw[ῇ,Œ,ĕ (by linarith)]; linarith
 obtain ⟨B,ajy⟩:∃ B:ℝ,B=(2*L)^A:=⟨_,rfl⟩
 have hB1:1 ≤ B:=by rw[ajy]; exact Ἠ h2L hA
 have asy:θ ≤ (2*Ñ T)^(-α):=by rw[ ←  O,M]
 have asz:=Ῥ hGB hA (by linarith) (T:=T) (t:=ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[H]) (by rw[H]; linarith[Ŕ ρ.im]) U apr zj asy
 have as0:=Ῥ hGB hA (by linarith) (T:=T) (t:=2*ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[Ἦ,ἆ, ←  H]; linarith) (by rw[Ἦ,ἆ, ←  H])
  U apr zj asy
 rw[ ←  O, ←  ajy] at asz as0
 have yf:0<θ/3:=Ἅ P (by norm_num)
 have x8:θ/3 ≤ 1/3:=by linarith
 have hT7:4 ≤ |ρ.im|:=by rw[ ←  H]; linarith
 have h2T:4 ≤ |2*ρ.im|:=by rw[Ἦ,ἆ, ←  H]; linarith
 obtain ⟨hA1,awg⟩:=𝓯 hT7 U ank yf x8 hB1 asz
 obtain ⟨hA2,-⟩:=𝓯 h2T U ank yf x8 hB1 as0
 obtain ⟨E,hE⟩:∃ E:ℝ,E=13100*(Ñ (4*B/η)+1)/(θ/3):=⟨_,rfl⟩
 rw[ ←  hE] at hA1 awg hA2
 have anp:4*B/η ≤ 4*B*(2*L)^2:=by
  rw[ĕ U]
  have Y:(1/(2*L))^2 ≤ θ^2:=Ĉ (by positivity) awd 2
  have h2:(2*L)^2*(1/(2*L))^2=1:=by
   rw[ ←  ŝ,ῄ S.ne',ᾞ]
  have h3:1 ≤ (2*L)^2*η:=by
   calc (1:ℝ)=(2*L)^2*(1/(2*L))^2:=h2.symm
    _ ≤ (2*L)^2*θ^2:=î Y (by positivity)
    _ ≤ (2*L)^2*η:=î awf (by positivity)
  linarith[î h3 (show (0:ℝ) ≤ 4*B by linarith)]
 have anq:Ñ (4*B/η)+1 ≤ (2*A+8)*D:=by
  have Y:Ñ (4*B/η) ≤ Ñ (4*B*(2*L)^2):=
   ĥ (Ἅ (by linarith) U) anp
  have h2:Ñ (4*B*(2*L)^2)=
    Ñ 4+A*Ñ (2*L)+2*Ñ (2*L):=by
   rw[Ļ (Υ (by linarith:(0:ℝ)<4*B)) (ᾄ 2 S.ne'),
    Ļ (by norm_num) (Υ (by linarith:(0:ℝ)<B)),ajy,
    oj S,ń]
   push_cast; ring
  have h3:Ñ (2*L)=Ñ 2+D:=by
   rw[Ļ (by norm_num) Q.ne',afc]
  have h4:Ñ 4 ≤ 3:=by
   have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith
  have h5:Ñ 2<1:=by have:=Μ; linarith
  have h6:0 ≤ Ñ 2:=ĵ (by norm_num)
  rw[h2,h3] at Y
  linarith[î h5.le hA,Ģ (by linarith:(0:ℝ) ≤ A+6)
   (by linarith:(0:ℝ) ≤ D-1)]
 have bds:E*η ≤ 1/20:=by
  have e:E*η=39300*(Ñ (4*B/η)+1)/(c*D):=by
   rw[hE,J]; field_simp; ring
  rw[e,ĕ V,ajw]
  linarith[Ģ (by linarith:(0:ℝ) ≤ A+4) (by linarith:(0:ℝ) ≤ D)]
 have bdt:=ahk (σ:=1+η) (γ:=ρ.im) (by linarith)
 have hX0:=azx η U arj
 have amb:(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)-ρ=((1+η-ρ.re:ℝ):ℂ):=by
  apply Ὥ <;> simp
 have anr:0<1+η-ρ.re:=by linarith
 have af9:η/7 ≤ 1-ρ.re:=by
  by_cases hin:ρ∈Ò (((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I) (11/5*(θ/3))
  ·have hb:=awg ρ yw hin
   rw[amb] at hb
   have tu:(1/((1+η-ρ.re:ℝ):ℂ)).re=1/(1+η-ρ.re):=by
    rw[ ←  Complex.ofReal_one, ←  Complex.ofReal_div,o8]
   rw[tu] at hb
   have bcg:=ὡ F
   have key:4*(1/(1+η-ρ.re)) ≤ 3*(1/η)+3*|F|+5+5*E:=by
    linarith
   have hy:(1/(1+η-ρ.re))*(1+η-ρ.re)=1:= one_div_mul_cancel anr.ne'
   have a75:η*(1/η)=1:=ῄ U.ne'
   have k2:=î key U.le
   have k3:4*η*(1/(1+η-ρ.re)) ≤ 7/2:=by linarith
   have k4:=ą k3 anr.le
   have hy':η*((1/(1+η-ρ.re))*(1+η-ρ.re))=η:=by rw[hy,ĝ]
   linarith
  ·rw[á,Ņ,not_le] at hin
   have:‖ρ-(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)‖=1+η-ρ.re:=by
    rw[ ←  Τ,neg_sub,amb,Ĺ,Ě,Ċ anr]
   rw[this] at hin
   linarith
 have bdu:L^ε/2 ≤ θ*L:=by
  rw[ajx]
  have Y:L^(-α)*L=L^ε:=by
   rw[al9,show (1-α)=-α+1 by ring,œ Q,Ϸ]
  calc L^ε/2=(1/2)*L^ε:=by ring
   _ ≤ (2:ℝ)^(-α)*L^ε:=ą h2b (Ἀ Q.le _)
   _=(2:ℝ)^(-α)*L^(-α)*L:=by rw[ϋ,Y]
 have uq:Z*D/L ≤ η/7:=by
  rw[ĕ Q,J]
  have:θ/(c*D)/7*L=θ*L/(7*c*D):=by ring
  rw[this,Ĥ (Ŭ (Ŭ (by norm_num) t9) (by linarith))]
  linarith
 have hKK:K*D/L ≤ Z*D/L:=
  ř (ą a3q (by linarith)) Q.le
 linarith
lemma apt:(∃ α<1,∃ A vd,ᾶ α A vd) → Ų:=by
 rintro ⟨α,hα,A,vd,h⟩
 exact ari (auj h (ğ α (1/2)) (ğ A 0) (ğ vd 3)
  (ļ _ _)) (ļ _ _) (max_lt hα (by norm_num)) (ļ _ _)
  (ļ _ _)
end Ç
end
section
namespace È
open Complex Real Filter Finset
def Ὄ (T:ℝ):Set ℂ:={ρ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}
lemma ἄ {ρ:ℂ} (h:Î ρ=0):ρ.re<1:=by by_contra h'; exact ὅ (not_lt.mp h') h
lemma 𝔠 (T:ℝ):(Ὄ T).Finite:=
 ((Ü (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset λ ρ ⟨c,d,g⟩ ↦
  ⟨by rw[Ἑ,Ί]; have:=Ἣ ρ; rw[Ċ d] at this; linarith[ἄ c],c⟩
lemma acd {a b:ℝ} (q:0<a) (j:a ≤ b) {ρ:ℂ} (z:ρ≠0) (B:ρ.re ≤ 1):
  ‖((b:ℂ)^ρ-(a:ℂ)^ρ)/ρ‖ ≤ (b-a)*a^(ρ.re-1):=by
 have:=(convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ u k ↦ by simpa using (hasDerivAt_ofReal_cpow_const' (ἰ q k.1).ne' (r:=ρ-1) (by intro h; apply z; linear_combination h)).hasDerivWithinAt)
  (λ u k ↦ by rw[ῠ (ἰ q k.1)]; simpa using Ὗ q k.1 (by linarith))
  (Set.left_mem_Icc.mpr j) (Set.right_mem_Icc.mpr j)
 rw[← sub_div,Ě,ġ (by linarith)] at this; linarith
lemma alo (F:Finset ℂ) (m:ℂ → ℝ) (H:∀ ρ,0 ≤ m ρ) {x η:ℝ} (O:1 ≤ x) {J:ℕ} (K:0<J) (B:Ñ x ≤ J)
  (M:∀ ρ∈F,0 ≤ ρ.re∧ρ.re ≤ 1-η∧ρ.re<1):
  ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ Ù 1*∑ j∈(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   x^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ:=by
 classical
 have k:(0:ℝ)<J:=by exact_mod_cast K
 set A:=(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)
 set g:ℕ → ℂ → ℝ:=λ j ρ ↦ if (j:ℝ)/J ≤ ρ.re then Ù 1*(x^((j:ℝ)/J-1)*m ρ) else 0 with E
 have G:∀ j ρ,0 ≤ g j ρ:=λ j ρ ↦ by
  simp only[E]; split_ifs
  ·exact Ģ (ĳ 1).le (Ģ (by positivity) (H ρ))
  ·rfl
 have C:∀ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ j∈A,g j ρ:=λ ρ L ↦ by
  obtain ⟨S,hη,T⟩:=M ρ L
  set q:=⌊ρ.re*J⌋₊
  have N:(q:ℝ) ≤ ρ.re*J:=ὦ (by positivity)
  have Q:ρ.re*J<q+1:=ᾨ _
  have hσ:(q:ℝ)/J ≤ ρ.re:=by rw[ĕ k]; linarith
  have hσ':ρ.re-(q:ℝ)/J ≤ 1/J:=by rw[sub_le_iff_le_add,← add_div,Ĥ k]; linarith
  have D:m ρ*x^(ρ.re-1) ≤ g q ρ:=by
   simp only[E,ô hσ]
   have P:x^(ρ.re-1)=x^(ρ.re-(q:ℝ)/J)*x^((q:ℝ)/J-1):=by rw[← œ (by linarith)]; ring_nf
   have R:x^(ρ.re-(q:ℝ)/J) ≤ Ù 1:=(ĺ O hσ').trans (by rw[ἂ (by linarith),mul_one_div,Ŏ,ō k]; exact B)
   rw[P]; nlinarith[ą R (Ģ (by positivity:0 ≤ x^((q:ℝ)/J-1)) (H ρ))]
  exact D.trans (𝖆 (λ j _ ↦ G j ρ)
   (ú.mpr ⟨ŏ.mpr (by exact_mod_cast (show (q:ℝ)<J by nlinarith)),hσ.trans hη⟩))
 calc ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ ρ∈F,∑ j∈A,g j ρ:=đ C
  _=∑ j∈A,∑ ρ∈F,g j ρ:=ϱ
  _=_:=by rw[Ħ]; exact û rfl λ j _ ↦ by rw[ᾛ,Ħ,Ħ]; exact û rfl λ ρ _ ↦ by simp only[E]; split_ifs <;> ring
export Ç (Ų)
def ZD:Prop:=∃ A:ℝ,A<3∧∃ B C:ℝ,∀ σ T:ℝ,2 ≤ T →
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},(Ï Î ρ:ℝ)) ≤ C*T^(A*(1-σ))*Ñ T^B
def EF:Prop:=∃ C:ℝ,∀ x T:ℝ,2 ≤ x → 2 ≤ T → T ≤ x →
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ C*x*Ñ x^2/T
lemma 𝔞 {a b:ℝ} (z:a<b) (c:ℝ):∀ᶠ x:ℝ in Ć,c*(x^a*Ñ x^2) ≤ x^b:=by
 filter_upwards[((m4 (by linarith:0<(b-a)/2)).pow (n:=2) two_pos).bound (by positivity:0<1/(|c| +1)),eventually_gt_atTop 0] with x q j
 have k:(x^((b-a)/2))^2=x^(b-a):=by rw[← ϊ,← Ε j.le]; ring_nf
 rw[ἲ,ἲ,Ě,Ě,é,é,k] at q
 have A:|c| *Ñ x^2 ≤ x^(b-a):=(î q (Ŕ c)).trans (by rw[← ϋ,ᾥ]; have:|c| /(|c| +1) ≤ 1:=(ō (by positivity)).mpr (by linarith); nlinarith[Ἆ j (b-a)])
 rw[show x^b=x^a*x^(b-a) by rw[← œ j]; ring_nf]
 nlinarith[ą (ὡ c) (Ģ (Ἆ j a).le (ĩ (Ñ x))),Ἆ j a]
set_option maxHeartbeats 4000000 in
lemma aen (hZ:Ų) (hD:ZD) (hE:EF):
  ∃ θ:ℝ,θ<2/3∧∃ X:ℝ,∀ k h:ℝ,X ≤ k → k^θ ≤ h → h ≤ k → 3*h/8 ≤ 𝔳 (k+h)-𝔳 k:=by
 classical
 obtain ⟨A₀,hA₀,B₀,C₀,hCD⟩:=hD
 obtain ⟨CE₀,hCE⟩:=hE
 set A:=max A₀ 2; set B:=max B₀ 0; set M:=max C₀ 0; set V:=max CE₀ 0
 have hA2:2 ≤ A:=ļ _ _; have hA3:A<3:=max_lt hA₀ (by norm_num)
 set θ₁:=(1-1/A+2/3)/2; set δ:=1-A*(1-θ₁); set K:=(B+3)/δ
 have hδ:0<δ:=by
  have:A*(1-θ₁)=(A+3)/6:=by dsimp[θ₁]; field_simp; ring
  linarith
 have hθ₁:1/2 ≤ θ₁∧θ₁<2/3:=by
  have h1:1/A ≤ 1/2:=by rw[ħ (by linarith) two_pos]; linarith
  have h2:1/3<1/A:=by rw[div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  constructor <;> dsimp[θ₁] <;> linarith
 have ya:0 ≤ K:=Ū (by linarith[ļ B₀ 0]) hδ.le
 obtain ⟨afb,azz⟩:=hZ K
 set U:=max afb (Ù (Ù 1))
 obtain ⟨xg,ajv,aah⟩:∃ xg:ℝ,0<xg∧∀ ρ∈Ὄ U,ρ.re ≤ 1-xg:=by
  set F:=(𝔠 U).toFinset
  by_cases te:F.Nonempty
  ·obtain ⟨z,ñ,hmin⟩:=F.exists_min_image (λ ρ ↦ 1-ρ.re) te
   exact ⟨1-z.re,by linarith[ἄ ((Ğ _).mp ñ).1],λ ρ hρ ↦ by linarith[hmin ρ ((Ğ _).mpr hρ)]⟩
  ·exact ⟨1,one_pos,λ ρ hρ ↦ absurd ⟨ρ,(Ğ _).mpr hρ⟩ te⟩
 have h1:ď (λ T ↦ K*(Ñ (Ñ T)/Ñ T)) Ć (nhds 0):=by
  simpa using ((show ď (λ u ↦ Ñ u/u) Ć (nhds 0) by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp rm).const_mul K
 obtain ⟨ahp,ant⟩:=((h1.eventually (gt_mem_nhds ajv)).and (Ę U)).exists_forall_of_atTop
 have hZ':∀ T ≥ ahp,∀ ρ∈Ὄ T,ρ.re ≤ 1-K*Ñ (Ñ T)/Ñ T:=λ T hT ρ ⟨awl,tu,um⟩ ↦ by
  obtain ⟨v7,hTT⟩:=ant T hT; rw[Ὢ]
  by_cases wz:|ρ.im| ≤ U
  ·linarith[aah ρ ⟨awl,tu,wz⟩]
  ·push Not at wz
   have he:Ù (Ù 1) ≤ |ρ.im| :=(ļ _ _).trans wz.le
   have aej:Ù 1 ≤ Ñ |ρ.im| :=by rw[Ὣ (ἰ (ĳ _) he)]; exact he
   have aay:Ñ |ρ.im| ≤ Ñ T:=ĥ (ἰ (ĳ _) he) um
   have:=î (Real.log_div_self_antitoneOn (Set.mem_Ici.mpr aej) (Set.mem_Ici.mpr (aej.trans aay)) aay) ya
   have abh:=azz ρ awl tu ((ğ _ _).trans wz.le); rw[Ὢ] at abh; linarith
 set θ:=(θ₁+2/3)/2
 have hθ:θ₁<θ∧θ<2/3∧(1:ℝ)/2<θ:=⟨by dsimp[θ]; linarith,by dsimp[θ]; linarith,by dsimp[θ]; linarith⟩
 have ev:=(((Ę (max 2 (Ù 1))).and
  ((tendsto_rpow_atTop (by linarith:0<(1:ℝ)-θ₁)).eventually_ge_atTop (max (max 2 ahp) (Ù (24*Ù 1*M+1))))).and
  ((𝔞 hθ.1 (64*V)).and (𝔞 hθ.2.2 48)))
 obtain ⟨X,hX⟩:=ev.exists_forall_of_atTop
 refine ⟨θ,hθ.2.1,X,λ k h hxX hkh hhx ↦ ?_⟩
 obtain ⟨⟨hxe,anx⟩,hE3,hE4⟩:=hX k hxX
 set T:=k^(1-θ₁)
 have a3v:2 ≤ k:=(ğ _ _).trans hxe; have Q:0<k:=by linarith
 have hT2:2 ≤ T:=((ğ _ _).trans (ğ _ _)).trans anx
 have awo:ahp ≤ T:=((ļ _ _).trans (ğ _ _)).trans anx
 have ua:0<T:=by linarith
 have hTx:T ≤ k:=(ĺ (by linarith) (by linarith:1-θ₁ ≤ 1)).trans_eq (Ϸ k)
 have hh0:0<h:=(Ἆ Q θ).trans_le hkh
 have a8e:1 ≤ Ñ k:=by rw[Ὣ Q]; exact (ļ _ _).trans hxe
 have as4:24*Ù 1*M+1 ≤ Ñ T:=by rw[Ὣ ua]; exact (ļ _ _).trans anx
 have as9:0 ≤ M:=ļ _ _
 have apv:1 ≤ Ñ T:=by linarith[show 0 ≤ 24*Ù 1*M by positivity]
 have hLT:Ñ T=(1-θ₁)*Ñ k:=oj Q _
 set F:=(𝔠 T).toFinset with hF; set m:ℂ → ℝ:=λ ρ ↦ (Ï Î ρ:ℝ)
 set η:=K*Ñ (Ñ T)/Ñ T; set S:=∑ ρ∈F,m ρ*k^(ρ.re-1); set J:=⌈Ñ k⌉₊
 have a3y:(J:ℝ) ≤ 6*Ñ T:=by rw[hLT]; nlinarith[ἳ (show 0 ≤ Ñ k by linarith),show (1:ℝ)/3 ≤ 1-θ₁ by linarith]
 have hNj:∀ j∈(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   k^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ ≤ M*(1/Ñ T^3):=λ j hj ↦ by
  rw[ú] at hj; set σ:ℝ:=(j:ℝ)/J
  have abi:σ ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast (ŏ.mp hj.1).le) (by positivity)
  have hN:=hCD σ T hT2
  have arl:{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}=↑(F.filter (λ ρ ↦ σ ≤ ρ.re)):=by
   ext ρ; simp only[o1,ῂ,hF,Ğ,Ὄ,Set.mem_ofPred_eq]; tauto
  rw[arl,th] at hN
  have hN':∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ M*(T^(A*(1-σ))*Ñ T^B):=hN.trans (by
   have hTA:T^(A₀*(1-σ)) ≤ T^(A*(1-σ)):=ĺ (by linarith) (ą (ğ _ _) (by linarith))
   have hTB:Ñ T^B₀ ≤ Ñ T^B:=ĺ apv (ğ _ _)
   calc C₀*T^(A₀*(1-σ))*Ñ T^B₀ ≤ M*T^(A₀*(1-σ))*Ñ T^B₀:=ą (ą (ğ _ _) (by positivity)) (by positivity)
    _ ≤ M*(T^(A*(1-σ))*Ñ T^B):=by rw[ϋ]; exact î (Ď hTA hTB (by positivity) (by positivity)) as9)
  have anu:k^(σ-1)*T^(A*(1-σ))*Ñ T^B ≤ 1/Ñ T^3:=by
   set L:=Ñ (Ñ T) with hL
   have vc:0 ≤ L:=ĵ apv
   have W:0<Ñ T:=by linarith
   have a3t:1/Ñ T^3=Ù (-(3*L)):=by rw[ὸ,← ϛ W,← hL,← Ο]; push_cast; rw[ώ]
   rw[ἂ Q,ἂ ua,ἂ W,← hL,← Į,← Į,a3t,Ŏ]
   have h1:K*L ≤ (1-σ)*Ñ T:=by
    have:K*L/Ñ T ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith
    rwa[ĕ W] at this
   have h2:0 ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith[Ū (Ģ ya vc) W.le]
   have h3:Ñ T ≤ Ñ k:=by rw[hLT]; nlinarith
   have h5:δ*(K*L) ≤ δ*((1-σ)*Ñ k):=î (h1.trans (î h3 h2)) hδ.le
   have h6:δ*K=B+3:=by dsimp[K]; field_simp
   rw[hLT] at *; nlinarith
  calc k^(σ-1)*∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ k^(σ-1)*(M*(T^(A*(1-σ))*Ñ T^B)):=î hN' (by positivity)
   _=M*(k^(σ-1)*T^(A*(1-σ))*Ñ T^B):=by ring
   _ ≤ M*(1/Ñ T^3):=î anu as9
 have bdx:S ≤ 1/4:=by
  have hsum:=đ hNj; rw[ķ,Ł] at hsum
  have awp:(((Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)).card:ℝ) ≤ J:=by exact_mod_cast (nh _ _).trans (by simp)
  have hS1:S ≤ Ù 1*((J:ℝ)*(M*(1/Ñ T^3))):=
   (alo F m (λ _ ↦ Ĝ _) (by linarith) (Nat.ceil_pos.mpr (by linarith)) (Ϡ _)
    (λ ρ s8 ↦ let a:=(Ğ _).mp s8; ⟨a.2.1.le,hZ' T awo ρ a,ἄ a.1⟩)).trans
   (î (hsum.trans (ą awp (by positivity))) (ĳ 1).le)
  have hS2:Ù 1*((J:ℝ)*(M*(1/Ñ T^3))) ≤ 6*Ù 1*M/Ñ T^2:=
   (î (ą a3y (by positivity)) (ĳ 1).le).trans (ϐ (by field_simp))
  have:6*Ù 1*M/Ñ T^2 ≤ 1/4:=by rw[ĕ (by positivity)]; nlinarith[ĳ 1]
  linarith
 set Z:ℝ → ℂ:=λ y ↦ ∑ ρ∈F,(Ï Î ρ:ℂ)*(y:ℂ)^ρ/ρ
 have hEF:∀ y:ℝ,2 ≤ y → T ≤ y → ‖((Ö y:ℝ):ℂ)-(y:ℂ)+Z y‖ ≤ V*y*Ñ y^2/T:=λ y hy hTy ↦ by
  have:=hCE y T hy hT2 hTy
  rw[show {ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}=↑F by rw[rf]; rfl,th] at this
  exact this.trans (ř (ą (ą (ğ _ _) (by linarith)) (ĩ _)) ua.le)
 have awr:‖Z (k+h)-Z k‖ ≤ h*S:=by
  dsimp[Z]; rw[← Ἡ,Ħ]
  refine (ŀ _ _).trans (đ λ ρ s8 ↦ ?_)
  have a:=(Ğ _).mp s8
  have hb:=acd Q (by linarith:k ≤ k+h) (λ h0 ↦ by simp[h0] at a; exact lt_irrefl _ a.2.1) (ἄ a.1).le
  rw[show (Ï Î ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ-(Ï Î ρ:ℂ)*(k:ℂ)^ρ/ρ=
   (Ï Î ρ:ℂ)*((((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ) by ring,ĉ,ὴ]
  simp only[𝕾] at hb
  calc (m ρ)*‖(((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ‖ ≤ m ρ*(h*k^(ρ.re-1)):=î hb (Ĝ _)
   _=h*(m ρ*k^(ρ.re-1)):=by ring
 have apw:Ñ (k+h) ≤ 2*Ñ k:=by
  have:=ĥ (by linarith:0<k+h) (by nlinarith:k+h ≤ k*k); rw[Ļ Q.ne' Q.ne'] at this; linarith
 have hxT:k/T=k^θ₁:=by rw[𝔣 (by positivity),← œ Q]; norm_num
 have av7:V*(k+h)*Ñ (k+h)^2/T+V*k*Ñ k^2/T ≤ h/4:=by
  have h0:0 ≤ Ñ (k+h):=ĵ (by linarith); have hC0:0 ≤ V:=ļ _ _
  have h3:V*(2*k)*(2*Ñ k)^2/T=8*V*(k^θ₁*Ñ k^2):=by rw[← hxT]; field_simp; ring
  have h1:=ř (Ď (î (by linarith:k+h ≤ 2*k) hC0) (Ĉ h0 apw 2) (ĩ _) (by positivity)) ua.le
  have h2:=ř (Ď (î (by linarith:k ≤ 2*k) hC0) (by nlinarith:Ñ k^2 ≤ (2*Ñ k)^2) (ĩ _) (by positivity)) ua.le
  rw[h3] at h1 h2; linarith
 have bdy:h/2 ≤ Ö (k+h)-Ö k:=by
  set D:=Ö (k+h)-Ö k-h
  have hD:|D| ≤ V*(k+h)*Ñ (k+h)^2/T+V*k*Ñ k^2/T+h*S:=by
   rw[← Ě,← Ĺ,show ((D:ℝ):ℂ)=(((Ö (k+h):ℝ):ℂ)-((k+h:ℝ):ℂ)+Z (k+h))-(((Ö k:ℝ):ℂ)-(k:ℂ)+Z k)-(Z (k+h)-Z k) by dsimp[D]; push_cast; ring]
   exact (Ũ _ _).trans (Ŝ ((Ũ _ _).trans (Ŝ (hEF (k+h) (by linarith) (by linarith)) (hEF k a3v hTx))) awr)
  have:=𝕲 D; nlinarith
 have wu:Ö (k+h)-𝔳 (k+h) ≤ h/8:=(Chebyshev.psi_sub_theta_le (by linarith)).trans (by
  have zr:√(k+h) ≤ 2*k^(1/2:ℝ):=by
   rw[Ἵ]; exact (ϲ (by linarith) (by linarith:k+h ≤ 4*k) (by norm_num)).trans_eq
    (by rw[Ϝ (by norm_num) Q.le,show (4:ℝ)^(1/2:ℝ)=2 by rw[show (4:ℝ)=2^(2:ℝ) by norm_num,← Ε (by norm_num)]; norm_num])
  have:2*√(k+h)*Ñ (k+h) ≤ 2*(2*k^(1/2:ℝ))*(2*Ñ k):=Ď (by linarith) apw (ĵ (by linarith)) (by positivity)
  nlinarith[show 0 ≤ k^(1/2:ℝ) by positivity])
 have:=Chebyshev.theta_le_psi k
 linarith
end È
end
section
namespace É
open Complex Finset
open scoped Real
noncomputable def æ (x:ℝ):ℂ:=ϙ (((2*π*x:ℝ):ℂ)*I)
lemma Η (x:ℝ):‖æ x‖=1:=k9 _
lemma Ř (x y:ℝ):æ (x+y)=æ x*æ y:=by
 unfold æ; rw[ ←  ῐ]; congr 1; push_cast; ring
lemma Ὂ (k:ℤ):æ k=1:=by
 unfold æ
 have:(((2*π*(k:ℝ):ℝ):ℂ)*I)=(k:ℂ)*(2*π*I):=by push_cast; ring
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ahq (x:ℝ) (k:ℤ):æ (x+k)=æ x:=by
 rw[Ř,Ὂ,ĝ]
lemma Θ (x:ℝ):æ (-x)=(Ø ℂ) (æ x):=by
 unfold æ
 rw[ ←  m2,ὶ,lr,n1]
 congr 1; push_cast; ring
lemma az7 (d:ℝ):æ d=(Ő (2*π*d):ℂ)+(ľ (2*π*d):ℂ)*I:=by
 unfold æ; rw[Complex.exp_mul_I, ←  Ť, ←  ť]
lemma ᾎ {x y:ℝ} (d:0<x) (q:x ≤ y) (j:y<π):
  Ő y/ľ y ≤ Ő x/ľ x:=by
 have k:0<ľ x:=Ὰ d (by linarith)
 have c:0<ľ y:=Ὰ (by linarith) j
 rw[ħ c k]
 have h:=Real.sin_nonneg_of_nonneg_of_le_pi (ᾠ.mpr q) (by linarith)
 rw[Real.sin_sub] at h
 linarith
lemma an2 {x:ℝ} (j:0<x) (d:x ≤ π/2):0 ≤ Ő x/ľ x:=
 Ū (Real.cos_nonneg_of_mem_Icc ⟨by linarith,d⟩)
  (Ὰ j (by linarith[Ŗ])).le
lemma an3 {x:ℝ} (g:0<x) (j:x ≤ π/2):Ő x/ľ x ≤ 1/x:=by
 have u:0<ľ x:=Ὰ g (by linarith[Ŗ])
 rw[ħ u g]
 rcases ῧ j with h | h
 ·rw[h,Real.cos_pi_div_two]; simp[Real.sin_pi_div_two]
 ·have k:0<Ő x:=Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩
  have:=Real.lt_tan g h
  rw[Real.tan_eq_sin_div_cos,Ά k] at this
  linarith
lemma ahr {d:ℝ} (x:ľ (π*d)≠0):
  ((-1/2:ℂ)+((-(Ő (π*d)/ľ (π*d))/2:ℝ):ℂ)*I)*(æ d-1)=1:=by
 rw[az7]
 have k:2*π*d=2*(π*d):=by ring
 rw[k,Real.cos_two_mul,Real.sin_two_mul]
 set s:=ľ (π*d)
 set c:=Ő (π*d)
 have j:s^2+c^2=1:=Real.sin_sq_add_cos_sq _
 apply Ὥ
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  ring
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  linear_combination (-2*c:ℝ)*j
lemma apx (κ:ℕ → ℝ) (z:ℕ → ℂ) (ñ:∀ j,‖z j‖=1) (K:ℕ)
  (k:∀ j,j+1<K+1 → κ j ≤ κ (j+1)):
  ‖∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+(κ 0:ℂ)*z 0‖
    ≤  κ K-κ 0:=by
 induction K with
 | zero=>
  rw[Α,norm_le_zero_iff,Finset.sum_range_one]; ring
 | succ K ih=>
  have q:=ih (λ j A ↦ k j (by omega))
  have B:=k K (by omega)
  rw[ἱ]
  have e:∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)+
    (κ (K+1):ℂ)*(z (K+1+1)-z (K+1))-(κ (K+1):ℂ)*z (K+1+1)+
    (κ 0:ℂ)*z 0=
    (∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+
     (κ 0:ℂ)*z 0)+((κ K-κ (K+1):ℝ):ℂ)*z (K+1):=by
   push_cast; ring
  rw[e]
  refine (Ś _ _).trans ?_
  rw[ĉ,ñ,ĝ,Ĺ,Ě,abs_of_nonpos (by linarith)]
  linarith
lemma adx (φ:ℕ → ℝ) (K:ℕ) {δ:ℝ} (X:0<δ) (zn:δ ≤ 1/2)
  (hd:∀ j<K,δ ≤ φ (j+1)-φ j∧φ (j+1)-φ j ≤ 1-δ)
  (V:∀ j,j+1<K → φ (j+1)-φ j ≤ φ (j+2)-φ (j+1)):
  ‖∑ j∈Ó (K+1),æ (φ j)‖ ≤ 1+2*(Ő (π*δ)/ľ (π*δ)):=by
 have G:0<π*δ:=Ŭ Ŗ X
 have N:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have Y:=an2 G N
 rcases ό K with rfl | hK
 ·simp[Η]; linarith
 set d:ℕ → ℝ:=λ j ↦ φ (j+1)-φ j with L
 set B:ℝ:=Ő (π*δ)/ľ (π*δ)
 set κ:ℕ → ℝ:=λ j ↦ -(Ő (π*d j)/ľ (π*d j))/2 with hκ
 set z:ℕ → ℂ:=λ j ↦ æ (φ j) with H
 have E:∀ j,‖z j‖=1:=λ j ↦ Η _
 have D:∀ j<K,π*δ ≤ π*d j∧π*d j ≤ π-π*δ:=by
  intro j q
  obtain ⟨F,M⟩:=hd j q
  constructor
  ·exact î F Ŗ.le
  ·have:=î M Ŗ.le; linarith
 have S:∀ j<K,ľ (π*d j)≠0:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  exact (Ὰ (by linarith) (by linarith)).ne'
 have J:∀ j<K,-B/2 ≤ κ j∧κ j ≤ B/2:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  have u1:Ő (π*d j)/ľ (π*d j) ≤ B:=
   ᾎ G F (by linarith)
  have u2:Ő (π-π*δ)/ľ (π-π*δ) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) M (by linarith)
  rw[Real.cos_pi_sub,Real.sin_pi_sub,ᾧ] at u2
  simp only[hκ]
  constructor <;> linarith
 have O:∀ j,j+1<K → κ j ≤ κ (j+1):=by
  intro j q
  obtain ⟨F,_⟩:=D j (by omega)
  obtain ⟨_,W⟩:=D (j+1) q
  have hm:=V j q
  have:Ő (π*d (j+1))/ľ (π*d (j+1)) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) (î (by simpa [L] using hm)
    Ŗ.le) (by linarith)
  simp only[hκ]; linarith
 have Q:∀ j<K,z j=((-1/2:ℂ)+(κ j:ℂ)*I)*(z (j+1)-z j):=by
  intro j q
  have U:z (j+1)=z j*æ (d j):=by
   simp only[H,L]; rw[ ←  Ř]; congr 1; ring
  rw[U,show z j*æ (d j)-z j=z j*(æ (d j)-1) by ring,mul_left_comm,
   ahr (S j q),ĝ]
 obtain ⟨k,rfl⟩:∃ k,K=k+1:=⟨K-1,by omega⟩
 have hA:∑ j∈Ó (k+1),(-1/2:ℂ)*(z (j+1)-z j)=
   (-1/2:ℂ)*(z (k+1)-z 0):=by
  rw[ ←  Ħ,r6 (λ j ↦ z j)]
 have P:∑ j∈Ó (k+1),z j=(-1/2:ℂ)*(z (k+1)-z 0)+
   I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[û rfl (λ j q ↦ Q j (ŏ.mp q)), ←  hA,Ħ,
    ←  ἁ]
  exact û rfl (λ j _ ↦ by ring)
 have C:∑ j∈Ó (k+1+1),z j=
   z (k+1)+(-1/2:ℂ)*(z (k+1)-z 0)+
    I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[ἱ,P]; ring
 have Z:=apx κ z E k (λ j q ↦ O j q)
 set T:=∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j)
 have hT:‖T‖ ≤ (κ k-κ 0)+|κ k|+|κ 0|:=by
  have e:T=(T-(κ k:ℂ)*z (k+1)+(κ 0:ℂ)*z 0)+(κ k:ℂ)*z (k+1)-
    (κ 0:ℂ)*z 0:=by ring
  rw[e]
  refine (Ũ _ _).trans ?_
  refine (Ŝ (Ś _ _) ì).trans ?_
  rw[ĉ,ĉ,E,E,ĝ,ĝ,Ĺ,Ĺ,
   Ě,Ě]
  linarith
 rw[H] at C
 simp only at C
 rw[C]
 have e2:æ (φ (k+1))+(-1/2:ℂ)*(æ (φ (k+1))-æ (φ 0))=
   (1/2:ℂ)*æ (φ (k+1))+(1/2:ℂ)*æ (φ 0):=by ring
 rw[e2]
 refine (Ś _ _).trans ?_
 refine (Ŝ (Ś _ _) ì).trans ?_
 rw[ĉ,ĉ,ĉ,Η,Η,ᾱ]
 have F:‖(1/2:ℂ)‖=1/2:=by norm_num
 rw[F]
 obtain ⟨a1,a2⟩:=J k (by omega)
 obtain ⟨b1,b2⟩:=J 0 (by omega)
 have:(κ k-κ 0)+|κ k|+|κ 0| ≤ 2*B:=by
  rcases abs_cases (κ k) with ⟨h,_⟩ | ⟨h,_⟩ <;>
  rcases abs_cases (κ 0) with ⟨h',_⟩ | ⟨h',_⟩ <;> linarith
 linarith
lemma arp {δ:ℝ} (k:0<δ) (x:δ ≤ 1/2):
  1+2*(Ő (π*δ)/ľ (π*δ)) ≤ 2/δ:=by
 have c:0<π*δ:=Ŭ Ŗ k
 have j:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have h:=an3 c j
 have q:3<π:=ᾝ
 have w:1/(π*δ) ≤ 1/(3*δ):=Ἴ (by positivity) (by nlinarith)
 have B:2/δ-(1+2*(1/(3*δ)))=(4/3-δ)/δ:=by field_simp; ring
 have A:0 ≤ (4/3-δ)/δ:=Ū (by linarith) k.le
 linarith
lemma 𝓿 (φ:ℕ → ℝ) {A B:ℕ} (J:A ≤ B) {δ:ℝ} (F:0<δ) (E:δ ≤ 1/2)
  (k:ℤ) (K:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (H:∀ n,A ≤ n → n+1<B → φ (n+1)-φ n ≤ φ (n+2)-φ (n+1)):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 set ψ:ℕ → ℝ:=λ j ↦ φ (A+j)-k*(A+j:ℕ)
 have D:=adx ψ (B-A) F E
  (by
   intro j G
   obtain ⟨O,N⟩:=K (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have e:A+(j+1)=A+j+1:=by ring
   rw[e]; constructor <;> linarith)
  (by
   intro j G
   have h:=H (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have L:A+(j+1)=A+j+1:=by ring
   have M:A+(j+2)=A+j+2:=by ring
   rw[L,M]; linarith)
 have C:∑ n∈Icc A B,æ (φ n)=∑ j∈Ó (B-A+1),æ (ψ j):=by
  rw[ ←  Ὡ,ᾅ]
  rw[show B+1-A=B-A+1 by omega]
  refine û rfl (λ j _ ↦ ?_)
  simp only[ψ]
  rw[ro,show (-( (k:ℝ)*((A+j:ℕ):ℝ)))=(((-(k*(A+j:ℕ)):ℤ)):ℝ) by
   push_cast; ring,ahq]
 rw[C]
 exact D.trans (arp F E)
lemma ady (φ:ℕ → ℝ) {A B:ℕ} (j:A ≤ B) {δ:ℝ} (G:0<δ)
  (F:δ ≤ 1/2) (k:ℤ)
  (E:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (D:∀ n,A ≤ n → n+1<B → φ (n+2)-φ (n+1) ≤ φ (n+1)-φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 have g:=𝓿 (λ n ↦ -φ n) j G F (-k-1)
  (by
   intro n C q
   obtain ⟨a,b⟩:=E n C q
   push_cast; constructor <;> linarith)
  (by intro n C q; have:=D n C q; linarith)
 have e:∑ n∈Icc A B,æ (-φ n)=(Ø ℂ) (∑ n∈Icc A B,æ (φ n)):=by
  rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
 rw[e,Ἂ] at g
 exact g
def Ă (φ:ℕ → ℝ) (n:ℕ):ℝ:=φ (n+1)-φ n
lemma ᾏ (φ:ℕ → ℝ) {A B:ℕ} {f:ℝ}
  (q:∀ n,A ≤ n → n+2 ≤ B → f ≤ Ă φ (n+1)-Ă φ n):
  ∀ j n,A ≤ n → n+j+1 ≤ B → (j:ℝ)*f ≤ Ă φ (n+j)-Ă φ n:=by
 intro j
 induction j with
 | zero=>intro n _ _; simp
 | succ j ih=>
  intro n k x
  have C:=ih n k (by omega)
  have D:=q (n+j) (by omega) (by omega)
  rw[show n+(j+1)=n+j+1 by ring]
  push_cast; linarith
lemma zo (G:Finset ℕ) (f:G.Nonempty)
  (g:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G):
  G=Icc (G.min' f) (G.max' f):=by
 ext n
 constructor
 ·intro d
  exact ē.mpr ⟨G.min'_le n d,G.le_max' n d⟩
 ·intro d
  rw[ē] at d
  exact g _ (G.min'_mem f) _ (G.max'_mem f) n d.1 d.2
lemma 𝓤 (s:Finset ℕ) (φ:ℕ → ℝ):‖∑ n∈s,æ (φ n)‖ ≤ s.card:=by
 refine (ŀ _ _).trans ?_
 simp[Η]
lemma aeo (G:Finset ℕ) (c:ℝ) (E:0 ≤ c)
  (h:∀ a∈G,∀ b∈G,a ≤ b → (b:ℝ)-a ≤ c):(G.card:ℝ) ≤ c+1:=by
 rcases G.eq_empty_or_nonempty with B | f
 ·rw[B]; simp; linarith
 have k:G.min' f ≤ G.max' f:=G.min'_le _ (G.max'_mem f)
 have C:G ⊆ Icc (G.min' f) (G.max' f):=λ n z ↦ 
  ē.mpr ⟨G.min'_le n z,G.le_max' n z⟩
 have A:=Ž C
 rw[Ὤ] at A
 have H:=h _ (G.min'_mem f) _ (G.max'_mem f) k
 have J:((G.max' f+1-G.min' f:ℕ):ℝ)=(G.max' f:ℝ)-G.min' f+1:=by
  rw[ὁ (by omega)]; push_cast; ring
 have D:(G.card:ℝ) ≤ ((G.max' f+1-G.min' f:ℕ):ℝ):=by exact_mod_cast A
 linarith
lemma 𝓘             (φ : ℕ → ℝ) {A B : ℕ} (hAB : A + 1 ≤ B) {lam δ : ℝ} (vu   : 0 < lam)
    (uf : 0 < δ) (zn  : δ ≤ 1 / 2)
    (Z : ∀ n, A ≤ n → n + 2 ≤ B → lam ≤ Ă φ (n + 1) - Ă φ n) :
    ‖∑ n ∈ Icc A B, æ (φ n)‖ ≤
      1 + (Ă φ (B - 1) - Ă φ A + 2) * (2 * δ / lam + 1 + 2 / δ) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have R := ᾏ    φ Z
  have D : ∀ n m, A ≤ n → n ≤ m → m ≤ j → Ă φ n ≤ Ă φ m := by
    intro n m C O hm
    have := R (m - n) n C (by omega)
    rw [show n + (m - n) = m by omega] at this
    have : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) * lam := by positivity
    linarith
  set κ : ℕ → ℤ := λ n ↦  ⌊Ă φ n + δ⌋ with hκ
  have E   : ∀ n m, A ≤ n → n ≤ m → m ≤ j → κ n ≤ κ m := by
    intro n m C O hm
    exact Int.floor_le_floor (by linarith [D n m C O hm])
  have H : ∀ n, (κ n : ℝ) ≤ Ă φ n + δ ∧ Ă φ n + δ < κ n + 1 := λ n ↦ 
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [Finset.sum_Icc_succ_top (by omega), ← Finset.sum_fiberwise_of_maps_to
    (g := κ) (t := Icc (κ A) (κ j)) (by
      intro n C
      rw [Finset.mem_Icc] at C ⊢
      exact ⟨E   A n ì C.1 C.2, E   n j C.1 C.2 ì⟩)]
  set W : ℝ := 2 * δ / lam + 1 + 2 / δ
  have yu   : ∀ k : ℤ, ‖∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ ≤ W := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not _ (λ n ↦  Ă φ n < k + δ)]
    refine (norm_add_le _ _).trans ?_
    rw [Finset.filter_filter, Finset.filter_filter]
    set Y := (Icc A j).filter (λ n ↦  κ n = k ∧ Ă φ n < k + δ)
    set Gg := (Icc A j).filter (λ n ↦  κ n = k ∧ ¬ Ă φ n < k + δ)
    have U : ‖∑ n ∈ Y, æ (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (𝓤                  _ _).trans ?_
      refine aeo               Y (2 * δ / lam) (by positivity) ?_
      intro a K b Q X
      simp only [Y, Finset.mem_filter, Finset.mem_Icc] at K Q
      have hg := R (b - a) a K.1.1 (by omega)
      rw [show a + (b - a) = b by omega, Nat.cast_sub X] at hg
      have x1  := (H a).1
      rw [K.2.1] at x1 
      have hk2 := Q.2.2
      rw [le_div_iff₀ vu  ]; linarith
    have hg : ‖∑ n ∈ Gg, æ (φ n)‖ ≤ 2 / δ := by
      rcases Gg.eq_empty_or_nonempty with he | J 
      · rw [he]; simp; positivity
      have y7    : ∀ a ∈ Gg, ∀ b ∈ Gg, ∀ m, a ≤ m → m ≤ b → m ∈ Gg := by
        intro a K b U m M V
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at K U ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have := E   a m K.1.1 M (by omega)
          have := E   m b (by omega) V U.1.2
          omega
        · have := D a m K.1.1 M (by omega)
          intro v7 ; exact K.2.2 (by linarith)
      rw [zo            Gg J  y7   ]
      have S : Gg.min' J  ≤ Gg.max' J  := Gg.min'_le _ (Gg.max'_mem J )
      have T   : ∀ n, Gg.min' J  ≤ n → n ≤ Gg.max' J  → n ∈ Gg := λ n P Z ↦ 
        y7    _ (Gg.min'_mem J ) _ (Gg.max'_mem J ) n P Z
      refine 𝓿           φ S uf zn  k ?_ ?_
      · intro n P L
        have C := T   n P L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := H n
        rw [C.2.1] at this
        change k + δ ≤ Ă φ n ∧ Ă φ n ≤ k + 1 - δ
        constructor
        · push Not at C; exact C.2.2
        · linarith [this.2]
      · intro n P L
        have C := T   (n + 1) (by omega) L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := D n (n + 1) (by have := (T   n P (by omega)); simp only [Gg,
          Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1) (by omega) C.1.2
        simpa [Ă] using this
    linarith
  have a8l    : (((Icc (κ A) (κ j)).card : ℕ) : ℝ) ≤ Ă φ j - Ă φ A + 2 := by
    rw [Int.card_Icc]
    have hle : κ A ≤ κ j := E   A j ì (by omega) ì
    have h0 : (0 : ℤ) ≤ κ j + 1 - κ A := by omega
    have : (((κ j + 1 - κ A).toNat : ℕ) : ℝ) = ((κ j + 1 - κ A : ℤ) : ℝ) := by
      have := congrArg (λ z : ℤ ↦  (z : ℝ)) (Int.toNat_of_nonneg h0)
      exact_mod_cast this
    rw [this]; push_cast
    have a1 := (H A).2
    have a2 := (H j).1
    linarith
  have hW : 0 ≤ W := by positivity
  calc ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n) + æ (φ (j + 1))‖
      ≤ ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ + 1 := by
        refine (norm_add_le _ _).trans ?_; rw [Η     ]
    _ ≤ (∑ k ∈ Icc (κ A) (κ j), W) + 1 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (λ k _ ↦  yu   k))
    _ = ((Icc (κ A) (κ j)).card : ℝ) * W + 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ă φ j - Ă φ A + 2) * W + 1 := by gcongr
    _ = _ := by ring
lemma afg (φ:ℕ → ℝ) {A B:ℕ} (G:A+1 ≤ B) {C:ℝ} (E:0<C)
  (L:∀ n,A ≤ n → n+2 ≤ B → C ≤ Ă φ (n+1)-Ă φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ (Ă φ (B-1)-Ă φ A+2)*(6+4/å C):=by
 have U:0 ≤ Ă φ (B-1)-Ă φ A:=by
  have:=ᾏ φ L (B-1-A) A ì (by omega)
  rw[show A+(B-1-A)=B-1 by omega] at this
  have:(0:ℝ) ≤ ((B-1-A:ℕ):ℝ)*C:=by positivity
  linarith
 have F:0<å C:=ὀ.mpr E
 have S:å C^2=C:=ᾲ E.le
 have J:∃ δ:ℝ,0<δ∧δ ≤ 1/2∧2*δ/C+1+2/δ ≤ 5+4/å C:=by
  by_cases K:C ≤ 1/4
  ·refine ⟨å C,F, ?_, ?_⟩
   ·rw[show (1/2:ℝ)=å (1/4) by
     rw[show (1/4:ℝ)=(1/2)^2 by norm_num,ϰ (by norm_num)]]
    exact ϝ K
   ·have Q:=ὧ E.le
    have:2*å C/C=2/å C:=by
     rw[div_eq_div_iff E.ne' F.ne']; linear_combination 2*Q
    rw[this]
    have:4/å C=2/å C+2/å C:=by ring
    linarith
  ·push Not at K
   refine ⟨1/2,by norm_num,ì, ?_⟩
   have R:1/å C ≤ 4:=by
    rw[ĕ F]
    have:(1/4:ℝ) ≤ å C:=by
     rw[show (1/4:ℝ)=å (1/16) by
      rw[show (1/16:ℝ)=(1/4)^2 by norm_num,ϰ (by norm_num)]]
     exact ϝ (by linarith)
    linarith
   have H:2*(1/2)/C=(1/å C)*(1/å C):=by
    rw[div_mul_div_comm,Œ,ὧ E.le]; ring
   rw[H]
   have:(1/å C)*(1/å C) ≤ 4*(1/å C):=
    ą R (by positivity)
   have e:4/å C=4*(1/å C):=by ring
   have O:2/(1/2:ℝ)=4:=by norm_num
   rw[e,O]; linarith
 obtain ⟨δ,P,M,T⟩:=J
 have:=𝓘 φ G E P M L
 have V:0 ≤ 4/å C:=by positivity
 calc ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(2*δ/C+1+2/δ):=
       this
  _ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(5+4/å C):=by gcongr
  _ ≤ _:=by nlinarith
lemma yx (f:ℕ → ℂ) {A B H r:ℕ} (q:H ≤ A) (v:r<H)
  (k:∀ n,(n<A∨B<n) → f n=0):
  ∑ m∈Icc (A+1-H) B,f (m+r)=∑ n∈Icc A B,f n:=by
 rw[ ←  Ὡ, ←  Ὡ,Finset.sum_Ico_add']
 symm
 apply Finset.sum_subset
 ·intro n j
  simp only[Ἳ] at j ⊢
  omega
 ·intro n _ j
  apply k
  simp only[Ἳ] at j
  omega
lemma arq (z:ℕ → ℂ) {A B H:ℕ} (j:H ≤ A)
  (F:∀ n,(n<A∨B<n) → z n=0):
  (H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2 ≤ ((B+H-A:ℕ):ℝ)*
   ∑ r∈Ó H,∑ r'∈Ó H,
    ‖∑ m∈Icc (A+1-H) B,z (m+r)*(Ø ℂ) (z (m+r'))‖:=by
 set M:=Icc (A+1-H) B
 set v:ℕ → ℂ:=λ m ↦ ∑ r∈Ó H,z (m+r)
 have E:M.card=B+1-(A+1-H):=by simp only[M,Ὤ]
 have J:(H:ℂ)*∑ n∈Icc A B,z n=∑ m∈M,v m:=by
  simp only[v]
  rw[ϱ]
  rw[û rfl (λ r k ↦ yx z j (ŏ.mp k) F)]
  rw[ķ,Ἥ,Ł]
 have G:‖∑ m∈M,v m‖^2 ≤ (M.card:ℝ)*∑ m∈M,‖v m‖^2:=by
  calc ‖∑ m∈M,v m‖^2 ≤ (∑ m∈M,‖v m‖)^2:=by
        gcongr; exact ŀ _ _
   _ ≤ _:=sq_sum_le_card_mul_sum_sq
 have K:∀ m,(‖v m‖^2:ℝ)=(∑ r∈Ó H,∑ r'∈Ó H,
   z (m+r)*(Ø ℂ) (z (m+r'))).re:=by
  intro m
  have:v m*(Ø ℂ) (v m)=∑ r∈Ó H,∑ r'∈Ó H,
    z (m+r)*(Ø ℂ) (z (m+r')):=by
   simp only[v]; rw[Ἔ,ὕ]
  rw[ ←  this,ῦ]
  norm_cast
 have L:∑ m∈M,‖v m‖^2 ≤ ∑ r∈Ó H,∑ r'∈Ó H,
   ‖∑ m∈M,z (m+r)*(Ø ℂ) (z (m+r'))‖:=by
  simp_rw[K]
  rw[ ←  Complex.re_sum]
  rw[ϱ]
  simp_rw[ϱ (s:=M)]
  refine (ot _).trans ?_
  exact (ŀ _ _).trans (đ (λ r _ ↦ ŀ _ _))
 have e:(H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2=‖∑ m∈M,v m‖^2:=by
  rw[ ←  J,ĉ,ŝ,ὴ]
 have D:M.card ≤ B+H-A:=by rw[E]; omega
 rw[e]
 refine G.trans ?_
 have N:0 ≤ ∑ m∈M,‖v m‖^2:=ŧ (λ _ _ ↦ by positivity)
 calc (M.card:ℝ)*∑ m∈M,‖v m‖^2 ≤ ((B+H-A:ℕ):ℝ)*∑ m∈M,‖v m‖^2:=by
       gcongr
  _ ≤ _:=by gcongr
def Ὦ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ă φ (n+1)-Ă φ n
def ἐ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ὦ φ (n+1)-Ὦ φ n
lemma auo (u:ℕ → ℝ) {A:ℕ} {c:ℝ}:
  ∀ j,(∀ n,A ≤ n → n<A+j → u (n+1)-u n ≤ c) → u (A+j)-u A ≤ j*c:=by
 intro j
 induction j with
 | zero=>intro _; simp
 | succ j ih=>
  intro h
  have f:=ih (λ n f k ↦ h n f (by omega))
  have k:=h (A+j) (by omega) (by omega)
  rw[show A+(j+1)=A+j+1 by ring]
  push_cast; linarith
lemma ῶ (φ:ℕ → ℝ) (h m:ℕ):
  Ă (λ m ↦ φ (m+h)-φ m) m=∑ j∈Ó h,Ὦ φ (m+j):=by
 have:=r6 (λ j ↦ Ă φ (m+j)) h
 have e:∑ j∈Ó h,Ὦ φ (m+j)=∑ j∈Ó h,(Ă φ (m+(j+1))-Ă φ (m+j)):=by
  refine û rfl (λ j _ ↦ ?_)
  simp only[Ὦ]; rw[show m+(j+1)=m+j+1 by ring]
 rw[e,this]
 simp only[Ă]
 rw[show m+1+h=m+h+1 by ring]
 simp only[ŵ]
 ring
lemma 𝓠 (φ:ℕ → ℝ) (h n:ℕ):
  Ă (λ m ↦ φ (m+h)-φ m) (n+1)-Ă (λ m ↦ φ (m+h)-φ m) n=
   ∑ j∈Ó h,ἐ φ (n+j):=by
 rw[ῶ,ῶ, ←  Ἡ]
 refine û rfl (λ j _ ↦ ?_)
 simp only[ἐ]
 rw[show n+1+j=n+j+1 by ring]
lemma agg (φ:ℕ → ℝ) {A B:ℕ} (hAB:A ≤ B) {ν κ:ℝ} (hν:0<ν)
  (ars:ν^2 ≤ 1/2) (hκ:1 ≤ κ) (hA:2/ν ≤ A)
  (h3:∀ n,A ≤ n → n+3 ≤ B → ν^4 ≤ ἐ φ n∧ἐ φ n ≤ κ*ν^4):
  ‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ 
   22*κ*((B-A+1:ℕ):ℝ)^2*ν+22*((B-A+1:ℕ):ℝ)/ν^2:=by
 set N:ℕ:=B-A+1 with hN
 have bd0:ν ≤ 1:=by nlinarith
 have az8:1 ≤ 1/ν:=by rw[Ĥ hν]; linarith
 have bck:1 ≤ 1/ν^2:=by rw[Ĥ (by positivity)]; nlinarith
 have hN1:(1:ℝ) ≤ N:=by exact_mod_cast (show 1 ≤ N by omega)
 have agh:((Icc A B).card:ℝ)=N:=by
  rw[Ὤ,hN,show B+1-A=B-A+1 by omega]
 have hS:‖∑ n∈Icc A B,æ (φ n)‖ ≤ N:=by
  rw[ ←  agh]; exact 𝓤 _ _
 set H:ℕ:=⌈1/ν⌉₊ with hH
 have U:1/ν ≤ H:=Ϡ _
 have V:(H:ℝ) ≤ 2/ν:=by
  have:=ἳ (show 0 ≤ 1/ν by positivity)
  have:(2:ℝ)/ν=1/ν+1/ν:=by ring
  linarith
 have bcl:(1:ℝ) ≤ H:=az8.trans U
 have L:H ≤ A:=by exact_mod_cast V.trans hA
 by_cases Y:N<H
 ·
  have h1:(N:ℝ)<1/ν:=Nat.lt_ceil.mp Y
  have h2:1/ν ≤ 1/ν^2:=by
   rw[ħ hν (by positivity)]; nlinarith
  have hp:0 ≤ 22*κ*(N:ℝ)^2*ν:=by positivity
  have h3':(N:ℝ)*(1/ν^2) ≤ 22*N/ν^2:=by
   rw[ᾥ]; gcongr; linarith
  have hS2:‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ (N:ℝ)*(N:ℝ):=by
   rw[sq]; exact Ď hS hS (ċ _) (by positivity)
  have h4:(N:ℝ)*(N:ℝ) ≤ (N:ℝ)*(1/ν^2):=
   î (by linarith) (by positivity)
  linarith
 push Not at Y
 set J:ℝ:=10*N*κ*ν+11/ν^2 with M
 have bd1:0 ≤ J:=by positivity
 set z:ℕ → ℂ:=λ n ↦ if A ≤ n∧n ≤ B then æ (φ n) else 0 with ñ
 have xh:∀ n,(n<A∨B<n) → z n=0:=by
  intro n G; simp only[ñ]; rw[ã (by omega)]
 have hS':∑ n∈Icc A B,æ (φ n)=∑ n∈Icc A B,z n:=by
  refine û rfl (λ n G ↦ ?_)
  rw[ē] at G; simp only[ñ]; rw[ô G]
 set C:ℕ → ℕ → ℂ:=λ r E ↦ 
  ∑ m∈Icc (A+1-H) B,z (m+r)*(Ø ℂ) (z (m+E)) with hC
 have ate:∀ r E,E<r → r<H → 
   C r E=∑ n∈Icc A (B-(r-E)),æ (φ (n+(r-E))-φ n):=by
  intro r E hrr K
  set h:=r-E
  have e1:C r E=∑ m∈Icc (A+1-H) B,
    (λ n ↦ z (n+h)*(Ø ℂ) (z n)) (m+E):=by
   refine û rfl (λ m _ ↦ ?_)
   simp only
   rw[show m+E+h=m+r by omega]
  rw[e1,yx (λ n ↦ z (n+h)*(Ø ℂ) (z n)) L (by omega)
   (λ n G ↦ by simp only[xh n G,map_zero,ê])]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  ·intro n G; simp only[ē] at G ⊢; omega
  ·intro n G
   simp only[Ν,ē] at G
   rw[xh (n+h) (by omega),þ]
  ·intro n G
   simp only[ē] at G
   simp only[ñ]
   rw[ô (by omega),ô (by omega), ←  Θ, ←  Ř]
   ring_nf
 have az9:∀ r E,C r E=(Ø ℂ) (C E r):=by
  intro r E
  simp only[hC,Ἔ,ὶ,Complex.conj_conj]
  exact û rfl (λ m _ ↦ Ŵ _ _)
 have a0a:∀ r,r<H → ‖C r r‖ ≤ N:=by
  intro r K
  have:C r r=∑ n∈Icc A B,(λ n ↦ z n*(Ø ℂ) (z n)) n:=by
   rw[ ←  yx (λ n ↦ z n*(Ø ℂ) (z n)) L K
    (λ n G ↦ by simp only[xh n G,þ])]
  rw[this]
  refine (ŀ _ _).trans ?_
  have:∀ n∈Icc A B,‖z n*(Ø ℂ) (z n)‖ ≤ 1:=by
   intro n G
   rw[ē] at G
   simp only[ñ]; rw[ô G,ĉ,Ἂ,Η]; norm_num
  refine (đ this).trans ?_
  rw[ķ,Ł,ĝ,agh]
 have Q:∀ h,1 ≤ h → h<H → 
   ‖∑ n∈Icc A (B-h),æ (φ (n+h)-φ n)‖ ≤ J:=by
  intro h hh1 hhH
  set g:ℕ → ℝ:=λ m ↦ φ (m+h)-φ m with hg
  have bd2:1 ≤ J:=by
   have:0 ≤ 10*N*κ*ν:=by positivity
   have e:(11:ℝ)/ν^2=11*(1/ν^2):=by ring
   rw[M,e]; linarith
  by_cases P:A+1 ≤ B-h
  ·have h2:∀ n,A ≤ n → n+2 ≤ B-h → ν^4 ≤ Ă g (n+1)-Ă g n:=by
    intro n G hn2
    rw[hg,𝓠]
    have:∀ j∈Ó h,ν^4 ≤ ἐ φ (n+j):=λ j hj ↦ 
     (h3 (n+j) (by omega) (by have:=ŏ.mp hj; omega)).1
    have hs:=đ this
    rw[ķ,Ἥ,Ł] at hs
    have:(1:ℝ) ≤ h:=by exact_mod_cast hh1
    nlinarith[Ķ hν 4]
   have uf:0<ν^2:=by positivity
   have key:=𝓘 g P (Ķ hν 4) uf ars h2
   have hD:Ă g (B-h-1)-Ă g A ≤ N*(2*κ*ν^3):=by
    have ht:=auo (Ă g) (A:=A) (c:=h*(κ*ν^4)) (B-h-1-A) (by
     intro n G hn2
     rw[hg,𝓠]
     have:∀ j∈Ó h,ἐ φ (n+j) ≤ κ*ν^4:=λ j hj ↦ 
      (h3 (n+j) (by omega) (by have:=ŏ.mp hj; omega)).2
     have hs:=đ this
     rw[ķ,Ἥ,Ł] at hs
     exact hs)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at ht
    have hj:((B-h-1-A:ℕ):ℝ) ≤ N:=by
     rw[hN]; exact_mod_cast (by omega)
    have bd3:(h:ℝ)*ν ≤ 2:=by
     have:(h:ℝ) ≤ H:=by exact_mod_cast hhH.le
     have:=(Ĥ hν).mp (this.trans V); linarith
    have hc:0 ≤ (h:ℝ)*(κ*ν^4):=by positivity
    calc Ă g (B-h-1)-Ă g A ≤ ((B-h-1-A:ℕ):ℝ)*(h*(κ*ν^4)):=ht
     _ ≤ N*(h*(κ*ν^4)):=by gcongr
     _=N*(κ*ν^3)*(h*ν):=by ring
     _ ≤ N*(κ*ν^3)*2:=by gcongr
     _=_:=by ring
   have hw:2*ν^2/ν^4+1+2/ν^2 ≤ 5/ν^2:=by
    have e:2*ν^2/ν^4=2/ν^2:=by field_simp
    rw[e]
    have e2:(5:ℝ)/ν^2=2/ν^2+2/ν^2+1/ν^2:=by ring
    rw[e2]; linarith
   have hD0:0 ≤ Ă g (B-h-1)-Ă g A:=by
    have:=ᾏ g h2 (B-h-1-A) A ì (by omega)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at this
    have:(0:ℝ) ≤ ((B-h-1-A:ℕ):ℝ)*ν^4:=by positivity
    linarith
   have hw0:0 ≤ 2*ν^2/ν^4+1+2/ν^2:=by positivity
   calc ‖∑ n∈Icc A (B-h),æ (φ (n+h)-φ n)‖
      ≤  1+(Ă g (B-h-1)-Ă g A+2)*(2*ν^2/ν^4+1+2/ν^2):=key
    _ ≤ 1+(N*(2*κ*ν^3)+2)*(5/ν^2):=by gcongr
    _=1+10*N*κ*ν+10/ν^2:=by field_simp; ring
    _ ≤ J:=by
     rw[M]
     have e:(11:ℝ)/ν^2=10/ν^2+1/ν^2:=by ring
     rw[e]; linarith
  ·
   have hc:(Icc A (B-h)).card ≤ 1:=by rw[Ὤ]; omega
   refine (𝓤 _ _).trans ?_
   have:((Icc A (B-h)).card:ℝ) ≤ 1:=by exact_mod_cast hc
   linarith
 have hCb:∀ r,r<H → ∀ E,E<H → ‖C r E‖ ≤ (if E=r then (N:ℝ) else 0)+J:=by
  intro r K E O
  rcases lt_trichotomy E r with v7 | Z | hgt
  ·rw[ã v7.ne,ate r E v7 K,ϟ]
   exact Q (r-E) (by omega) (by omega)
  ·rw[ô Z,Z]; linarith[a0a r K]
  ·rw[ã hgt.ne',az9,Ἂ,ate E r hgt O,ϟ]
   exact Q (E-r) (by omega) (by omega)
 have a32:∀ r,r<H → ∑ E∈Ó H,‖C r E‖ ≤ N+H*J:=by
  intro r K
  refine (đ (λ E O ↦ hCb r K E (ŏ.mp O))).trans ?_
  rw[ἁ,Finset.sum_ite_eq' (Ó H) r,ô (ŏ.mpr K),
   ķ,Ἥ,Ł]
 have bd4:∑ r∈Ó H,∑ E∈Ó H,‖C r E‖ ≤ H*(N+H*J):=by
  refine (đ (λ r K ↦ a32 r (ŏ.mp K))).trans ?_
  rw[ķ,Ἥ,Ł]
 have hW:=arq z L xh
 rw[ ←  hS'] at hW
 have hBH:((B+H-A:ℕ):ℝ) ≤ 2*N:=by
  have:B+H-A ≤ 2*N:=by omega
  exact_mod_cast this
 have u5:(H:ℝ)^2*‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ (2*N)*(H*(N+H*J)):=by
  refine hW.trans ?_
  have h0:0 ≤ ∑ r∈Ó H,∑ E∈Ó H,‖C r E‖:=
   ŧ (λ _ _ ↦ ŧ (λ _ _ ↦ ċ _))
  calc ((B+H-A:ℕ):ℝ)*∑ r∈Ó H,∑ E∈Ó H,‖C r E‖
     ≤  (2*N)*∑ r∈Ó H,∑ E∈Ó H,‖C r E‖:=by gcongr
   _ ≤ _:=by gcongr
 have hHp:(0:ℝ)<H:=by linarith
 have e:(2*(N:ℝ))*(H*(N+H*J))=(H:ℝ)^2*(2*N*(N/H+J)):=by
  field_simp
 rw[e] at u5
 have hX:=lg u5 (by positivity)
 have hNH:(N:ℝ)/H ≤ N*ν:=by
  rw[ĕ hHp]
  have:=(ĕ hν).mp U
  nlinarith
 calc ‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ 2*N*(N/H+J):=hX
  _ ≤ 2*N*(N*ν+J):=by gcongr
  _ = 2*(N:ℝ)^2*ν+20*κ*(N:ℝ)^2*ν+22*N/ν^2:=by
      rw[M]; field_simp; ring
  _ ≤ _:=by
      have:2*(N:ℝ)^2*ν ≤ 2*κ*(N:ℝ)^2*ν:=by
       have:0 ≤ (N:ℝ)^2*ν:=by positivity
       nlinarith
      linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
noncomputable def Ŀ (s:ℂ) (n:ℕ):ℂ:=
 ∫ x in (n:ℝ)..(n+1),((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma ahs {x:ℝ} (c:0<x) (r:ℂ):(x:ℂ)^(r+1)=x*(x:ℂ)^r:=by
 rw[ᾯ _ _ (ofReal_ne_zero.mpr c.ne'),p6,Ŵ]
lemma zw (s:ℂ) {n:ℕ} (j:1 ≤ n):
  è (λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (ἇ (n:ℝ) (n+1)):=by
 have q:(0:ℝ)<n:=by exact_mod_cast j
 intro x g
 rw[Ἷ (by linarith)] at g
 have k:0<x:=by linarith[g.1]
 apply 𝕰
 apply p4
 ·exact (continuous_ofReal.comp (𝕸.sub Χ)).continuousAt
 ·exact Ĕ x _ (Or.inr k.ne')
lemma 𝓴 {s:ℂ} (J:s≠0) (K:s≠1) {n:ℕ} (E:1 ≤ n):
  Ŀ s n=((n+1:ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)+
   n*((n+1:ℂ)^(-s)-(n:ℂ)^(-s))/s:=by
 have N:(0:ℝ)<n:=by exact_mod_cast E
 have C:(1-s)≠0:=İ.mpr (ᾆ K)
 set F:ℝ → ℂ:=λ y ↦ (y:ℂ)^(1-s)/(1-s)+n*(y:ℂ)^(-s)/s with H
 have k:∀ x∈ἇ (n:ℝ) (n+1),ÿ F
   (((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) x:=by
  intro x G
  rw[Ἷ (by linarith)] at G
  have B:0<x:=by linarith[G.1]
  have d1:=(qy B.ne' C).div_const (1-s)
  have Ὦ:=((qy B.ne' (neg_ne_zero.mpr J)).const_mul
   (n:ℂ)).div_const s
  refine (d1.add Ὦ).congr_deriv ?_
  have L:(1-s-1:ℂ)=(-s-1)+1:=by ring
  rw[L,ahs B]
  field_simp
  push_cast
  ring
 have j:=(zw s E).intervalIntegrable (μ:=MeasureTheory.volume)
 unfold Ŀ
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt k j]
 simp only[H]
 push_cast
 field_simp
 ring
lemma ᾚ {s:ℂ} (A:0 ≤ s.re) {n:ℕ} (z:1 ≤ n):
  ‖Ŀ s n‖ ≤ (n:ℝ)^(-s.re-1):=by
 have q:(0:ℝ)<n:=by exact_mod_cast z
 have:=gs (a:=(n:ℝ)) (b:=n+1)
  (C:=(n:ℝ)^(-s.re-1))
  (f:=λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (by
   intro x j
   rw[Set.uIoc_of_le (by linarith)] at j
   have k:0<x:=by linarith[j.1]
   rw[ĉ,Ĺ,Ě,ě k]
   have D:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[j.1,j.2]
   have B:x^(-s-1).re ≤ (n:ℝ)^(-s.re-1):=by
    have:(-s-1).re=-s.re-1:=by simp
    rw[this]
    exact Ὗ q j.1.le (by linarith)
   calc |x-n| *x^(-s-1).re ≤ 1*(n:ℝ)^(-s.re-1):=by
         gcongr
    _=_:=Œ _)
 unfold Ŀ
 simpa using this
lemma alp {s:ℂ} (E:0<s.re) {n:ℕ} (q:1 ≤ n):
  ‖Ŀ s n‖ ≤ ((n:ℝ)^(-s.re)-((n:ℝ)+1)^(-s.re))/s.re:=by
 have F:(0:ℝ)<n:=by exact_mod_cast q
 have j:(n:ℝ) ≤ n+1:=by linarith
 unfold Ŀ
 refine (intervalIntegral.norm_integral_le_integral_norm j).trans ?_
 have wv:è (λ x:ℝ ↦ x^(-s.re-1)) (ἇ (n:ℝ) (n+1)):=by
  intro x k
  rw[Ἷ j] at k
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith[k.1]))).continuousWithinAt
 have C:∫ x in (n:ℝ)..(n+1),‖((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)‖ ≤ 
   ∫ x in (n:ℝ)..(n+1),x^(-s.re-1):=by
  apply ᾼ j
  ·exact ((zw s q).norm).intervalIntegrable
  ·exact wv.intervalIntegrable
  ·intro x k
   have D:0<x:=by linarith[k.1]
   rw[ĉ,Ĺ,Ě,ě D]
   have G:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[k.1,k.2]
   have:(-s-1).re=-s.re-1:=by simp
   rw[this]
   calc |x-n| *x^(-s.re-1) ≤ 1*x^(-s.re-1):=by gcongr
    _=_:=Œ _
 refine C.trans (ϐ ?_)
 rw[pn (Or.inr ⟨by linarith,by
  rw[Ἷ j]; intro h; linarith[h.1]⟩)]
 have e:-s.re-1+1=-s.re:=by ring
 rw[e]
 have B:-s.re≠0:=by linarith
 field_simp
 ring
lemma aiz {s:ℂ} (F:s≠0) (k:s≠1) {M:ℕ} (A:1 ≤ M):
  1/((M:ℂ)+1)^s=
   ((M:ℂ)^(1-s)-((M:ℂ)+1)^(1-s))/(s-1)-s*Ŀ s M:=by
 have q:(0:ℝ)<M:=by exact_mod_cast A
 have j:(M:ℂ)≠0:=by exact_mod_cast q.ne'
 have H:(M:ℂ)+1≠0:=by
  have:(0:ℝ)<M+1:=by linarith
  exact_mod_cast this.ne'
 have G:(1-s)≠0:=İ.mpr (ᾆ k)
 have J:(s-1)≠0:=İ.mpr k
 have B:(M:ℂ)^(1-s)=M*(M:ℂ)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ j,p6,Ŵ]
 have E:((M:ℂ)+1)^(1-s)=((M:ℂ)+1)*((M:ℂ)+1)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ H,p6,Ŵ]
 have D:1/((M:ℂ)+1)^s=((M:ℂ)+1)^(-s):=by
  rw[Complex.cpow_neg,ώ]
 rw[𝓴 F k A,D,B,E]
 field_simp
 ring
lemma agi {s:ℂ} (q:s≠0) (f:s≠1) {N:ℕ} (v:1 ≤ N) (j:ℕ):
  ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s=
   ∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/
    (s-1)-s*∑ k∈Ó j,Ŀ s (k+N):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[show N+(j+1)=(N+j)+1 by ring,ἱ,ih,ἱ,
   aiz q f (show 1 ≤ N+j by omega)]
  push_cast
  rw[show j+N=N+j by ring]
  ring
lemma ad0 {s:ℂ} (z:1<s.re) {N:ℕ} (C:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 have A:s≠0:=by intro h; rw[h] at z; simp at z; linarith
 have D:s≠1:=by intro h; rw[h] at z; simp at z
 have aeh:HasSum (λ k:ℕ ↦ 1/((k:ℂ)+1)^s) (Î s):=by
  rw[og z]
  have:ä (λ k:ℕ ↦ 1/((k:ℂ)+1)^s):=by
   have:=(ά 1).mpr (j7.mpr z)
   simpa using this
  exact this.hasSum
 have ai8:ä (λ k:ℕ ↦ Ŀ s (k+N)):=by
  refine q0 (g:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-s.re-1)) ?_ ?_
  ·exact (ά N).mpr (ᾤ.mpr (by linarith))
  ·intro k; exact ᾚ (by linarith) (by omega)
 have E:ď (λ j ↦ ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  have:=aeh.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine this.congr (λ j ↦ ?_)
  simp only[Ᾰ,add_comm j N]
 have F:ď (λ j:ℕ ↦ ((N+j:ℕ):ℂ)^(1-s)) Ć (𝓝 0):=by
  rw[o9]
  have h0:ď (λ j:ℕ ↦ ((N+j:ℕ):ℝ)^(-(s.re-1))) Ć (𝓝 0):=by
   have:=(s3 (show 0<s.re-1 by linarith)).comp
    (l6.comp (tendsto_add_atTop_nat N))
   refine this.congr (λ j ↦ ?_)
   simp only[Ᾰ]; push_cast; ring_nf
  refine h0.congr (λ j ↦ ?_)
  have B:(0:ℝ)<((N+j:ℕ):ℝ):=by exact_mod_cast (show 0<N+j by omega)
  rw[show (((N+j:ℕ):ℂ))=(((N+j:ℕ):ℝ):ℂ) by push_cast; rfl,
   ě B]
  congr 1; simp
 have G:ď (λ j ↦ ∑ k∈Ó j,Ŀ s (k+N)) Ć (𝓝 (∑' k,Ŀ s (k+N))):=
  ai8.hasSum.tendsto_sum_nat
 have t4:ď (λ j ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+
   ((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/(s-1)-
    s*∑ k∈Ó j,Ŀ s (k+N)) Ć
   (𝓝 (∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-0)/(s-1)-
    s*∑' k,Ŀ s (k+N))):=by
  refine ((ί.add ((ί.sub F).div_const _)).sub
   (ί.mul G))
 have:=ub E (t4.congr (λ j ↦ (agi A D C j).symm))
 rw[this,Ϻ]
def ἓ:Set ℂ:={s | 1/4<s.re∧1<s.im}
lemma yy:IsOpen ἓ:=
 (ᾂ Χ ό).inter
  (ᾂ Χ Complex.continuous_im)
lemma aht:Convex ℝ ἓ:=
 (s4 (1/4)).inter (convex_halfSpace_im_gt 1)
lemma 𝖋 {s:ℂ} (f:s∈ἓ):s≠0∧s≠1:=by
 obtain ⟨_,d⟩:=f
 constructor <;> (intro h; rw[h] at d; simp at d; try linarith)
lemma adb (N k:ℕ) (G:1 ≤ N):
  à ℂ (λ s ↦ Ŀ s (k+N)) ἓ:=by
 have F:1 ≤ k+N:=by omega
 have E:((k+N:ℕ):ℂ)≠0:=by exact_mod_cast (show k+N≠0 by omega)
 have C:((k+N:ℕ):ℂ)+1≠0:=by
  have:(0:ℝ)<((k+N:ℕ):ℝ)+1:=by positivity
  exact_mod_cast this.ne'
 refine DifferentiableOn.congr (f:=λ s:ℂ ↦ 
   ((((k+N:ℕ):ℂ)+1)^(1-s)-((k+N:ℕ):ℂ)^(1-s))/(1-s)+
   ((k+N:ℕ):ℂ)*((((k+N:ℕ):ℂ)+1)^(-s)-((k+N:ℕ):ℂ)^(-s))/s) ?_ ?_
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  have q:(1-s)≠0:=İ.mpr (ᾆ B)
  apply ὼ
  apply DifferentiableAt.add
  ·apply 𝖉 _ _ q
   ·exact ((ū.const_sub 1).const_cpow (Or.inl C)).sub
     ((ū.const_sub 1).const_cpow (Or.inl E))
   ·exact ū.const_sub 1
  ·apply 𝖉 _ ū z
   exact (((ū.neg).const_cpow (Or.inl C)).sub
    ((ū.neg).const_cpow (Or.inl E))).const_mul _
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  show Ŀ s (k+N)=_
  rw[𝓴 z B F]
lemma 𝓡 {s:ℂ} (B:s∈ἓ) {N:ℕ} (M:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 set g:ℂ → ℂ:=λ s ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
     s*∑' k,Ŀ s (k+N) with S
 have H:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have zt:õ ℂ Î ἓ:=by
  apply pe _ yy
  intro s B
  exact (𝔩 (𝖋 B).2).differentiableWithinAt
 have hgd:à ℂ g ἓ:=by
  have F:à ℂ (λ s ↦ ∑' k,Ŀ s (k+N)) ἓ:=by
   refine differentiableOn_tsum_of_summable_norm
    (u:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-(5/4:ℝ)))
    ((ά N).mpr (ᾤ.mpr (by norm_num)))
    (λ k ↦ adb N k M) yy ?_
   intro k s B
   refine (ᾚ (by linarith[B.1]) (by omega)).trans ?_
   apply ĺ
   ·exact_mod_cast (show 1 ≤ k+N by omega)
   ·linarith[B.1]
  intro s B
  obtain ⟨Q,R⟩:=𝖋 B
  have L:s-1≠0:=İ.mpr R
  apply qr
  ·apply DifferentiableWithinAt.add
   ·apply ὼ
    apply mj
    intro k _
    have C:((k:ℂ)+1)≠0:=by
     have:(0:ℝ)<(k:ℝ)+1:=by positivity
     exact_mod_cast this.ne'
    apply 𝖉 (nm _) _
    ·exact mm Q |>.mpr C |> λ h ↦ by
      simpa using (mm Q).mpr C
    ·exact ū.const_cpow (Or.inl C)
   ·apply ὼ
    exact ((ū.const_sub 1).const_cpow (Or.inl H)).div
     (ū.sub_const 1) L
  ·exact differentiableWithinAt_id.mul (F s B)
 have G:õ ℂ g ἓ:=hgd.analyticOnNhd yy
 have J:(2+2*I:ℂ)∈ἓ:=by
  constructor <;> norm_num
 have K:Î =ᶠ[𝓝 (2+2*I)] g:=by
  have an4:IsOpen {s:ℂ | 1<s.re}:=ᾂ Χ ό
  filter_upwards[an4.mem_nhds (show (1:ℝ)<(2+2*I:ℂ).re by norm_num)]
   with s B
  exact ad0 B M
 exact zt.eqOn_of_preconnected_of_eventuallyEq G aht.isPreconnected J K B
lemma 𝓪 {s:ℂ} (q:0<s.re) {N:ℕ} (A:1 ≤ N):
  ‖s*∑' k,Ŀ s (k+N)‖ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re):=by
 have hsum:ä (λ k:ℕ ↦ ‖Ŀ s (k+N)‖):=by
  refine ὖ (λ _ ↦ ċ _) (λ k ↦ ᾚ q.le (by omega))
   ((ά N).mpr (ᾤ.mpr (by linarith)))
 rw[ĉ]
 gcongr
 refine (ᾡ hsum).trans ?_
 refine hsum.tsum_le_of_sum_range_le (λ j ↦ ?_)
 have z:∀ k∈Ó j,‖Ŀ s (k+N)‖ ≤ 
   (((k+N:ℕ):ℝ)^(-s.re)-(((k+1+N:ℕ):ℝ))^(-s.re))/s.re:=by
  intro k _
  refine (alp q (by omega)).trans (ϐ ?_)
  push_cast; ring_nf
 refine (đ z).trans ?_
 rw[ ←  ϸ]
 have:=r0 (λ k ↦ (((k+N:ℕ):ℝ))^(-s.re)) j
 rw[this]
 simp only[ϟ]
 have:0 ≤ (((j+N:ℕ):ℝ))^(-s.re):=by positivity
 gcongr
 linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
lemma aw2 {x:ℝ} (k:0<x):
  1/(x+1) ≤ Ñ (x+1)-Ñ x∧Ñ (x+1)-Ñ x ≤ 1/x:=by
 have q:0<x+1:=by linarith
 rw[ ←  ἥ q.ne' k.ne']
 have j:0<(x+1)/x:=by positivity
 constructor
 ·have:=ἠ j
  have e:1-((x+1)/x)⁻¹=1/(x+1):=by field_simp; ring
  linarith
 ·have:=Ϲ j
  have e:(x+1)/x-1=1/x:=by field_simp; ring
  linarith
lemma aw3 {x:ℝ} (q:0<x):
  1/(x+1)^2 ≤ -(Ñ (x+2)-2*Ñ (x+1)+Ñ x):=by
 have z:0<x+1:=by linarith
 have j:0<x+2:=by linarith
 have e:-(Ñ (x+2)-2*Ñ (x+1)+Ñ x)=
   Ñ ((x+1)^2/(x*(x+2))):=by
  rw[ἥ (by positivity) (by positivity),Ļ q.ne' j.ne',ń]
  push_cast; ring
 rw[e]
 have k:0<(x+1)^2/(x*(x+2)):=by positivity
 have:=ἠ k
 have A:1-((x+1)^2/(x*(x+2)))⁻¹=1/(x+1)^2:=by field_simp; ring
 linarith
lemma aw4 {x:ℝ} (k:0<x):
  2/(x+3)^3 ≤ Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x∧
  Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x ≤ 2/x^3:=by
 have E:0<x+1:=by linarith
 have D:0<x+2:=by linarith
 have z:0<x+3:=by linarith
 set r:=(x+1)^3*(x+3)/(x*(x+2)^3) with q
 have A:0<r:=by positivity
 have e:Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x=
   Ñ r:=by
  rw[q,ἥ (by positivity) (by positivity),Ļ (by positivity)
   z.ne',Ļ k.ne' (by positivity),ń,ń]
  push_cast; ring
 rw[e]
 have B:r-1=(2*x+3)/(x*(x+2)^3):=by rw[q]; field_simp; ring
 have C:1-r⁻¹=(2*x+3)/((x+1)^3*(x+3)):=by rw[q]; field_simp; ring
 constructor
 ·have:=ἠ A
  have:2/(x+3)^3 ≤ (2*x+3)/((x+1)^3*(x+3)):=by
   rw[ħ (by positivity) (by positivity)]
   nlinarith[ĩ x,Ŭ k k,Ŭ (Ŭ k k) k]
  linarith
 ·have:=Ϲ A
  have:(2*x+3)/(x*(x+2)^3) ≤ 2/x^3:=by
   rw[ħ (by positivity) (by positivity)]
   nlinarith[ĩ x,Ŭ k k,Ŭ (Ŭ k k) k]
  linarith
noncomputable def Ý (c:ℝ) (n:ℕ):ℝ:=c*Ñ n
lemma aw6 {c:ℝ} (j:0 ≤ c) {n:ℕ} (q:1 ≤ n):
  2*c/((n:ℝ)+3)^3 ≤ ἐ (Ý c) n∧ἐ (Ý c) n ≤ 2*c/(n:ℝ)^3:=by
 have k:(0:ℝ)<n:=by exact_mod_cast q
 obtain ⟨A,z⟩:=aw4 k
 have e:ἐ (Ý c) n=c*(Ñ ((n:ℝ)+3)-3*Ñ ((n:ℝ)+2)+
   3*Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[ἐ,Ὦ,Ă,Ý]; push_cast; ring_nf
 rw[e]
 constructor
 ·have:=î A j
  calc 2*c/((n:ℝ)+3)^3=c*(2/((n:ℝ)+3)^3):=by ring
   _ ≤ _:=this
 ·have:=î z j
  calc _ ≤ c*(2/(n:ℝ)^3):=this
   _=_:=by ring
lemma ap2 {c:ℝ} (q:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  c/((n:ℝ)+1)^2 ≤ Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast j
 have h:=aw3 k
 have e:Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n=
   c*(-(Ñ ((n:ℝ)+2)-2*Ñ ((n:ℝ)+1)+Ñ n)):=by
  simp only[Ă,Ý]; push_cast; ring_nf
 rw[e]
 have:=î h q
 calc c/((n:ℝ)+1)^2=c*(1/((n:ℝ)+1)^2):=by ring
  _ ≤ _:=this
lemma ᾗ {c:ℝ} (f:0 ≤ c) {n:ℕ} (k:1 ≤ n):
  c/((n:ℝ)+1) ≤ Ă (Ý c) n∧Ă (Ý c) n ≤ c/n:=by
 have j:(0:ℝ)<n:=by exact_mod_cast k
 obtain ⟨z,q⟩:=aw2 j
 have e:Ă (Ý c) n=c*(Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[Ă,Ý]; push_cast; ring
 rw[e]
 constructor
 ·have:=î z f
  calc c/((n:ℝ)+1)=c*(1/((n:ℝ)+1)):=by ring
   _ ≤ _:=this
 ·have:=î q f
  calc _ ≤ c*(1/(n:ℝ)):=this
   _=_:=by ring
lemma alq {c:ℝ} (k:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  Ă (Ý c) (n+1) ≤ Ă (Ý c) n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast j
 have e:∀ m:ℕ,1 ≤ m → Ă (Ý c) m=c*Ñ (((m:ℝ)+1)/m):=by
  intro m A
  have f:(0:ℝ)< m:=by exact_mod_cast A
  simp only[Ă,Ý]; push_cast
  rw[ἥ (by positivity) f.ne']; ring
 rw[e n j,e (n+1) (by omega)]
 apply î _ k
 apply ĥ (by positivity)
 push_cast
 rw[ħ (by positivity) z]
 nlinarith
lemma ἢ {τ:ℝ} (g:4 ≤ τ):
  0<τ^5/(2*π)∧τ^5/(2*π) ≤ τ^5∧τ^5/8 ≤ τ^5/(2*π)∧
   (16:ℝ) ≤ τ^2∧(1024:ℝ) ≤ τ^5:=by
 have k:3<π:=ᾝ
 have d:π<4:=ᾜ
 have c:0<τ:=by linarith
 have j:(1024:ℝ) ≤ τ^5:=by
  have:=Ĉ (by norm_num) g 5; norm_num at this; linarith
 refine ⟨by positivity, ?_, ?_,by nlinarith,j⟩
 ·rw[ĕ (by positivity)]; nlinarith[Ķ c 5]
 ·rw[ħ (by norm_num) (by positivity)]; nlinarith[Ķ c 5]
lemma a34 {τ c:ℝ} {P m:ℕ} (z:m<2*P) (B:0<τ) (A:(P:ℝ) ≤ τ^2):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 have k:((Icc P m).card:ℝ) ≤ P:=by
  rw[Ὤ]; exact_mod_cast (show m+1-P ≤ P by omega)
 have f:=(𝓤 (Icc P m) (Ý c)).trans k
 have j:(0:ℝ) ≤ P:=by positivity
 have a1:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ (P:ℝ)*(P:ℝ):=by
  rw[sq]; exact Ď f f (ċ _) j
 have a2:(P:ℝ)*(P:ℝ) ≤ (P:ℝ)*τ^2:=î A j
 have C:(P:ℝ)*τ^2 ≤ 2000*P*τ^2:=by
  have:0 ≤ (P:ℝ)*τ^2:=by positivity
  linarith
 linarith
lemma a0c {τ c:ℝ} (U:4 ≤ τ) (L:c=τ^5/(2*π)) {P m:ℕ} (hP:1 ≤ P)
  (G:P ≤ m) (hm:m<2*P) (h1:τ^2<P) (V:(P:ℝ) ≤ τ^3):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨B,C,-,-,bcm⟩:=ἢ U
 rw[ ←  L] at B C
 have vh:0<τ:=by linarith
 have Z:(1:ℝ) ≤ P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 set ν:ℝ:=(c/(4*(P:ℝ)^3))^((4:ℕ)⁻¹:ℝ) with a6v
 have S:0<c/(4*(P:ℝ)^3):=by positivity
 have z:0<ν:=Ἆ S _
 have j:ν^4=c/(4*(P:ℝ)^3):=ΰ S.le (by norm_num)
 have hP3:τ^6 ≤ (P:ℝ)^3:=by
  have:=Ĉ (by positivity) h1.le 3
  calc τ^6=(τ^2)^3:=by ring
   _ ≤ _:=this
 have Y:τ^5 ≤ τ^6:=ὗ (by linarith) (by norm_num)
 have a8w:ν^4 ≤ 1/4:=by
  rw[j,ħ (by positivity) (by norm_num)]; linarith
 have H:ν^2 ≤ 1/2:=by
  have e:ν^4=(ν^2)^2:=by ring
  nlinarith[ĩ (ν^2)]
 have W:64 ≤ c:=by
  have a33:π<4:=ᾜ
  rw[L,Ĥ (by positivity)]; nlinarith
 have hA:2/ν ≤ P:=by
  have R:(2/ν)^4 ≤ (P:ℝ)^4:=by
   rw[ἀ,j,ĕ (by positivity)]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e]
   have:(64:ℝ) ≤ P*c:=by nlinarith
   linarith
  exact (ὄ (by positivity) wa.le (by norm_num)).mp R
 have h3:∀ n,P ≤ n → n+3 ≤ m → ν^4 ≤ ἐ (Ý c) n∧ἐ (Ý c) n ≤ 8*ν^4:=by
  intro n hn hn3
  obtain ⟨a,b⟩:=aw6 B.le (show 1 ≤ n by omega)
  have t6:(P:ℝ) ≤ n:=by exact_mod_cast hn
  have bco:(0:ℝ)<n:=by linarith
  have E:(n:ℝ)+3 ≤ 2*P:=by
   have:n+3 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[j]
  constructor
  ·refine ī ?_ a
   rw[ħ (by positivity) (by positivity)]
   have h:=Ĉ (by positivity) E 3
   have h':=î h B.le
   have e:c*(2*(P:ℝ))^3=2*c*(4*(P:ℝ)^3):=by ring
   linarith
  ·refine b.trans ?_
   have:=Ĉ (by positivity) t6 3
   rw[ĕ (by positivity)]
   have e:8*(c/(4*(P:ℝ)^3))*(n:ℝ)^3=2*c*((n:ℝ)^3/(P:ℝ)^3):=by
    field_simp; ring
   rw[e]
   have:1 ≤ (n:ℝ)^3/(P:ℝ)^3:=by rw[Ĥ (by positivity)]; linarith
   nlinarith
 have key:=agg (Ý c) G z H (by norm_num) hA h3
 have M:((m-P+1:ℕ):ℝ) ≤ P:=by exact_mod_cast (show m-P+1 ≤ P by omega)
 have O:(0:ℝ) ≤ ((m-P+1:ℕ):ℝ):=by positivity
 have F:(P:ℝ)*ν ≤ τ^2:=by
  have J:((P:ℝ)*ν)^4 ≤ (τ^2)^4:=by
   rw[ŝ,j]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e,ĕ (by norm_num)]
   have:(P:ℝ)*c ≤ τ^3*τ^5:=Ď V C B.le (by positivity)
   have T:(τ^2)^4=τ^3*τ^5:=by ring
   have:0 ≤ τ^3*τ^5:=by positivity
   linarith
  exact (ὄ (by positivity) (by positivity) (by norm_num)).mp J
 have Q:1/ν^2 ≤ 6*τ^2:=by
  have J:(1/ν^2)^2 ≤ (6*τ^2)^2:=by
   have e:(1/ν^2)^2=4*(P:ℝ)^3/c:=by
    rw[ἀ,ᾞ, ←  ἷ,j]; field_simp
   rw[e,ĕ B]
   have hP9:(P:ℝ)^3 ≤ τ^9:=by
    have:=Ĉ (by positivity) V 3
    calc (P:ℝ)^3 ≤ (τ^3)^3:=this
     _=τ^9:=by ring
   have K:τ^5/8 ≤ c:=(ἢ U).2.2.1.trans (ϐ L.symm)
   have h:=î K (by positivity:(0:ℝ) ≤ 36*τ^4)
   have T:(6*τ^2)^2=36*τ^4:=by ring
   have e3:36*τ^4*(τ^5/8)=9/2*τ^9:=by ring
   rw[T]
   linarith
  exact (ὄ (by positivity) (by positivity) (by norm_num)).mp J
 have X:0 ≤ 1/ν^2:=by positivity
 have e1:22*((m-P+1:ℕ):ℝ)/ν^2=22*((m-P+1:ℕ):ℝ)*(1/ν^2):=by
  ring
 have b1:22*8*((m-P+1:ℕ):ℝ)^2*ν ≤ 176*P*τ^2:=by
  have D:((m-P+1:ℕ):ℝ)^2 ≤ (P:ℝ)*P:=by
   rw[sq]; exact Ď M M O (by positivity)
  have h1':((m-P+1:ℕ):ℝ)^2*ν ≤ (P:ℝ)*P*ν:=
   ą D z.le
  have h2':(P:ℝ)*P*ν ≤ P*τ^2:=by
   rw[ϋ]; exact î F (by positivity)
  have e:22*8*((m-P+1:ℕ):ℝ)^2*ν=176*(((m-P+1:ℕ):ℝ)^2*ν):=by
   ring
  rw[e]; linarith
 have b2:22*((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ 132*P*τ^2:=by
  have:((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ P*(6*τ^2):=
   Ď M Q X (by positivity)
  have e:22*((m-P+1:ℕ):ℝ)*(1/ν^2)=22*(((m-P+1:ℕ):ℝ)*(1/ν^2)):=by
   ring
  rw[e]; linarith
 have hP2:0 ≤ (P:ℝ)*τ^2:=by positivity
 linarith
lemma axa {τ c:ℝ} (u0:4 ≤ τ) (hc:c=τ^5/(2*π)) {P m:ℕ} (O:1 ≤ P)
  (H:P+1 ≤ m) (hm:m<2*P) (h2:τ^3<P) (h3:(P:ℝ) ≤ τ^5):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨A,F,M,a0d,-⟩:=ἢ u0
 rw[ ←  hc] at A F M
 have E:0<τ:=by linarith
 have U:(1:ℝ) ≤ P:=by exact_mod_cast O
 have wa:(0:ℝ)<P:=by linarith
 set q:ℝ:=c/(4*(P:ℝ)^2) with Q
 have B:0<q:=by positivity
 have J:∀ n,P ≤ n → n+2 ≤ m → q ≤ Ă (λ k ↦ -Ý c k) (n+1)-
   Ă (λ k ↦ -Ý c k) n:=by
  intro n hn V
  refine ī ?_ (ap2 A.le (show 1 ≤ n by omega))
  have T:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[Q,ħ (by positivity) (by positivity)]
  have:=Ĉ (by positivity) T 2
  nlinarith
 have L:=afg (λ k ↦ -Ý c k) H B J
 have hD:Ă (λ k ↦ -Ý c k) (m-1)-Ă (λ k ↦ -Ý c k) P ≤ c/P:=by
  have a1:=(ᾗ A.le (show 1 ≤ m-1 by omega)).1
  have a2:=(ᾗ A.le O).2
  have Z:Ă (λ k ↦ -Ý c k) (m-1)=-Ă (Ý c) (m-1):=by simp only[Ă]; ring
  have e2:Ă (λ k ↦ -Ý c k) P=-Ă (Ý c) P:=by simp only[Ă]; ring
  rw[Z,e2]
  have:0 ≤ c/(((m-1:ℕ):ℝ)+1):=by positivity
  linarith
 have K:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ (c/P+2)*(6+4/å q):=by
  have e:∑ n∈Icc P m,æ (Ý c n)=(Ø ℂ) (∑ n∈Icc P m,æ (-Ý c n)):=by
   rw[Ἔ]
   exact û rfl (λ n _ ↦ by rw[Θ,Complex.conj_conj])
  rw[e,Ἂ]
  refine L.trans ?_
  have:0 ≤ 6+4/å q:=by positivity
  exact ą (by linarith) this
 have R:(c/P+2)^2 ≤ 2*(c/P)^2+8:=by nlinarith[ĩ (c/P-2)]
 have zr:(4/å q)^2=16/q:=by
  rw[ἀ,ᾲ B.le]; norm_num
 have hY:(6+4/å q)^2 ≤ 72+2*(16/q):=by
  nlinarith[ĩ (6-4/å q)]
 have N:16/q=64*(P:ℝ)^2/c:=by rw[Q]; field_simp; ring
 have t1:(c/P)^2 ≤ P*τ^2:=by
  rw[ἀ,ĕ (by positivity)]
  have hP3:τ^9 ≤ (P:ℝ)^3:=by
   have:=Ĉ (by positivity) h2.le 3
   calc τ^9=(τ^3)^3:=by ring
    _ ≤ _:=this
  have:c^2 ≤ τ^10:=by
   have:=Ĉ A.le F 2
   calc c^2 ≤ (τ^5)^2:=this
    _=τ^10:=by ring
  have e:(P:ℝ)*τ^2*(P:ℝ)^2=(P:ℝ)^3*τ^2:=by ring
  rw[e]
  nlinarith[Ķ E 9,Ķ E 2,Ķ E 10]
 have t2:c ≤ P*τ^2:=by
  have:τ^3*τ^2 ≤ P*τ^2:=by gcongr
  nlinarith[Ķ E 5]
 have t4:(P:ℝ)^2/c ≤ P*τ^2:=by
  rw[ĕ A]
  have:(P:ℝ) ≤ τ^2*c:=by
   have:τ^5 ≤ τ^2*(τ^5/8):=by nlinarith[Ķ E 5]
   nlinarith
  nlinarith
 have G:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have W:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
  calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ ((c/P+2)*(6+4/å q))^2:=
        Ĉ W K 2
   _=(c/P+2)^2*(6+4/å q)^2:=by ring
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/q)):=
       Ď R hY (by positivity) (by positivity)
   _=_:=by rw[N]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  field_simp; ring
 rw[e] at G
 have t3:(1:ℝ) ≤ P*τ^2:=by nlinarith
 linarith
lemma a0e {τ c:ℝ} (u0:4 ≤ τ) (L:c=τ^5/(2*π)) {P m:ℕ} (Z:1 ≤ P)
  (E:P ≤ m) (hm:m<2*P) (h3:τ^5<P) (axb:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨C,K,A,Y,-⟩:=ἢ u0
 rw[ ←  L] at C K A
 have Q:3<π:=ᾝ
 have H:0<τ:=by linarith
 have R:(1:ℝ) ≤ P:=by exact_mod_cast Z
 have M:(0:ℝ)<P:=by linarith
 set δ:ℝ:=c/(2*P) with B
 have J:0<δ:=by positivity
 have X:δ ≤ 1/2:=by
  rw[B,ħ (by positivity) (by norm_num)]; nlinarith
 have D:(3/2)*c ≤ P:=by
  have:(3/2)*c ≤ τ^5:=by
   rw[L]
   have e:(3/2:ℝ)*(τ^5/(2*π))=τ^5*(3/(4*π)):=by ring
   rw[e]
   have:3/(4*π) ≤ 1:=by rw[ō (by positivity)]; linarith
   nlinarith[Ķ H 5]
  linarith
 have hd:∀ n,P ≤ n → n< m → ((0:ℤ):ℝ)+δ ≤ Ý c (n+1)-Ý c n∧
   Ý c (n+1)-Ý c n ≤ ((0:ℤ):ℝ)+1-δ:=by
  intro n N T
  obtain ⟨a,b⟩:=ᾗ C.le (show 1 ≤ n by omega)
  simp only[Ă] at a b
  have W:(P:ℝ) ≤ n:=by exact_mod_cast N
  have O:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  simp only[Int.cast_zero,ϟ]
  constructor
  ·refine ī ?_ a
   rw[B,ħ (by positivity) (by positivity)]; nlinarith
  ·refine b.trans ?_
   have h4:c/n ≤ c/P:=Ş C.le M W
   have h5:c/P+δ ≤ 1:=by
    rw[B]
    have e:c/P+c/(2*P)=(3/2)*c/P:=by field_simp; ring
    rw[e,ō M]; exact D
   linarith
 have G:=ady (Ý c) E J X 0 hd (by
  intro n N O
  have:=alq C.le (show 1 ≤ n by omega)
  simpa [Ă] using this)
 have F:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ 4*P/c:=by
  refine G.trans (ϐ ?_)
  rw[B]; field_simp; ring
 have V:τ^10/64 ≤ c^2:=by
  have:=Ĉ (by positivity) A 2
  calc τ^10/64=(τ^5/8)^2:=by ring
   _ ≤ _:=this
 have U:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
 calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ (4*P/c)^2:=Ĉ U F 2
  _=16*P*P/c^2:=by ring
  _ ≤ _:=by
      rw[ĕ (by positivity)]
      have:16*(P:ℝ) ≤ 2000*c^2*τ^2:=by
       nlinarith[Ķ H 10,Ķ H 12]
      nlinarith
lemma ᾙ {τ:ℝ} (p:4 ≤ τ) {P m:ℕ} (q:1 ≤ P) (j:P ≤ m) (z:m<2*P)
  (A:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖^2 ≤ 2000*P*τ^2:=by
 have G:0<τ:=by linarith
 by_cases B:m=P
 ·have k:‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖=1:=by
   rw[B,Finset.Icc_self,nw,Η]
  rw[k]
  have E:(1:ℝ) ≤ P:=by exact_mod_cast q
  have:(16:ℝ) ≤ τ^2:=(ἢ p).2.2.2.1
  nlinarith
 rcases ų (P:ℝ) (τ^2) with k | k
 ·exact a34 z G k
 rcases ų (P:ℝ) (τ^3) with C | C
 ·exact a0c p rfl q j z k C
 rcases ų (P:ℝ) (τ^5) with D | D
 ·exact axa p rfl q (by omega) z C D
 ·exact a0e p rfl q j z D A
lemma ai0 (a:ℕ → ℝ) (w:ℕ → ℂ) (P:ℕ) (J:ℕ):
  ∑ j∈Ó (J+1),(a (P+j):ℂ)*w (P+j)=
   (a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)+
    ∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[ἱ,ih,ἱ (λ j ↦ ((a (P+j)-a (P+j+1):ℝ):ℂ)*_),
   ἱ (λ i ↦ w (P+i)) (J+1)]
  rw[show P+(J+1)=P+J+1 by ring]
  push_cast
  ring
lemma 𝓼 (a:ℕ → ℝ) (w:ℕ → ℂ) {P Q:ℕ} (C:P ≤ Q)
  (q:∀ n,P ≤ n → n ≤ Q → 0 ≤ a n) (D:∀ n,P ≤ n → n<Q → a (n+1) ≤ a n)
  {K:ℝ} (A:∀ m,P ≤ m → m ≤ Q → ‖∑ n∈Icc P m,w n‖ ≤ K):
  ‖∑ n∈Icc P Q,(a n:ℂ)*w n‖ ≤ a P*K:=by
 obtain ⟨J,rfl⟩:∃ J,Q=P+J:=⟨Q-P,by omega⟩
 have u:∀ (f:ℕ → ℂ) (j:ℕ),∑ n∈Icc P (P+j),f n=∑ i∈Ó (j+1),f (P+i):=by
  intro f j
  rw[ ←  Ὡ,ᾅ]
  rw[show P+j+1-P=j+1 by omega]
 have G:0 ≤ K:=(ċ _).trans (A P ì (by omega))
 rw[u,ai0]
 refine (Ś _ _).trans ?_
 have k:∀ j,j ≤ J → ‖∑ i∈Ó (j+1),w (P+i)‖ ≤ K:=by
  intro j z
  have:=A (P+j) (by omega) (by omega)
  rwa[u] at this
 have H:‖(a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)‖ ≤ a (P+J)*K:=by
  rw[ĉ,Ĺ,Ě,ġ (q _ (by omega) ì)]
  exact î (k J ì) (q _ (by omega) ì)
 have E:‖∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i)‖
    ≤  ∑ j∈Ó J,(a (P+j)-a (P+j+1))*K:=by
  refine (ŀ _ _).trans (đ (λ j z ↦ ?_))
  have z:=ŏ.mp z
  have B:0 ≤ a (P+j)-a (P+j+1):=by
   have:=D (P+j) (by omega) (by omega); linarith
  rw[ĉ,Ĺ,Ě,ġ B]
  exact î (k j z.le) B
 have F:∑ j∈Ó J,(a (P+j)-a (P+j+1))*K=(a P-a (P+J))*K:=by
  rw[ ←  Ἱ]
  have:=r0 (λ j ↦ a (P+j)) J
  simp only[ŵ] at this
  rw [show ∑ j∈Ó J,(a (P+j)-a (P+j+1))=
      ∑ j∈Ó J,(a (P+j)-a (P+(j+1))) by rfl,this]
 rw[F] at E
 have:a (P+J)*K+(a P-a (P+J))*K=a P*K:=by ring
 linarith
lemma ῳ {n:ℕ} (z:1 ≤ n) (t:ℝ):
  1/(n:ℂ)^((1/2:ℂ)+t *I)=
   ((1/å n:ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(1/2:ℂ)=((å n:ℝ):ℂ):=by
  rw[Ἵ,𝕻 k.le]; push_cast; ring_nf
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A]
 unfold æ Ý
 have D:(å n:ℂ)≠0:=by
  exact_mod_cast (ὀ.mpr k).ne'
 have q:(((2*π*-(t/(2*π)*Ñ n):ℝ):ℂ)*I)=
   -(((t *Ñ n:ℝ):ℂ)*I):=by
  push_cast; field_simp
 rw[q,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝖛 (N j:ℕ):
  ∀ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),2^j ≤ n∧n<2^(j+1):=by
 intro n d
 simp only[ú,ē] at d
 obtain ⟨⟨k,_⟩,h2⟩:=d
 constructor
 ·rw[ ←  h2]; exact n6 2 (by omega)
 ·rw[ ←  h2]; exact Nat.lt_pow_succ_log_self (by norm_num) n
lemma ach {τ:ℝ} (Y:4 ≤ τ) {N:ℕ} (hN:(N:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc 1 N,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ 
   45*τ*(Ī 2 N+1):=by
 set c:=τ^5/(2*π) with hc
 have X:0<τ:=by linarith
 rw[ ←  ὢ (g:=λ n ↦ Ī 2 n) (t:=Ó (Ī 2 N+1))
  (by
   intro n C
   simp only[ē] at C
   exact ŏ.mpr (o3 (ᾣ C.2)))]
 refine (ŀ _ _).trans ?_
 have Z:∀ j,‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),
   1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ 45*τ:=by
  intro j
  set G:=(Icc 1 N).filter (λ n ↦ Ī 2 n=j) with M
  rcases G.eq_empty_or_nonempty with V | k
  ·rw[V,ῆ,Ἇ]; positivity
  have Q:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G:=by
   intro a W b T m D J
   simp only[M,ú,ē] at W T ⊢
   refine ⟨⟨by omega,by omega⟩, ?_⟩
   have:=ᾣ (b:=2) D
   have:=ᾣ (b:=2) J
   omega
  rw[zo G k Q]
  set p:=G.min' k
  set q:=G.max' k
  have hp:=𝖛 N j p (G.min'_mem k)
  have hq:=𝖛 N j q (G.max'_mem k)
  have E:p ≤ q:=G.min'_le _ (G.max'_mem k)
  have A:=G.min'_mem k
  have L:=G.max'_mem k
  simp only[M,ú,ē] at A L
  have B:1 ≤ p:=A.1.1
  have hq2:q<2*p:=by
   have:2^(j+1)=2*2^j:=by ring
   omega
  have H:(p:ℝ) ≤ 2*τ^10:=by
   have:(p:ℝ) ≤ N:=by exact_mod_cast A.1.2
   linarith
  have R:∀ n∈Icc p q,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)=
    ((1/å n:ℝ):ℂ)*æ (-Ý c n):=by
   intro n C
   rw[ē] at C
   exact ῳ (by omega) _
  rw[û rfl R]
  have F:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,æ (-Ý c n)‖ ≤ 
    å (2000*p*τ^2):=by
   intro m K P
   have e:∑ n∈Icc p m,æ (-Ý c n)=(Ø ℂ) (∑ n∈Icc p m,æ (Ý c n)):=by
    rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
   rw[e,Ἂ]
   apply 𝕵
   exact ᾙ Y B K (by omega) H
  have:=𝓼 (λ n ↦ 1/å n) (λ n ↦ æ (-Ý c n)) E
   (λ n _ _ ↦ by positivity)
   (λ n C _ ↦ by
    have U:(0:ℝ)<å n:=ὀ.mpr (by exact_mod_cast (show 0<n by omega))
    apply Ἴ U
    exact ϝ (by push_cast; linarith))
   F
  refine this.trans ?_
  have zc:(0:ℝ)<p:=by exact_mod_cast B
  have O:0<å p:=ὀ.mpr zc
  rw[Ὶ (by positivity),Ὶ (by norm_num),ϰ X.le]
  have S:å 2000 ≤ 45:=by
   calc å 2000 ≤ å (45^2):=ϝ (by norm_num)
    _=45:=ϰ (by norm_num)
  calc 1/å p*(å 2000*å p*τ)=å 2000*τ:=by
        field_simp
   _ ≤ 45*τ:=by gcongr
 calc ∑ j∈Ó (Ī 2 N+1),‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),
       1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖
    ≤  ∑ j∈Ó (Ī 2 N+1),45*τ:=đ (λ j _ ↦ Z j)
  _=_:=by rw[ķ,Ἥ,Ł]; push_cast; ring
lemma ade {t:ℝ} (Y:1024 ≤ t):
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ 
   45*t^((5:ℕ)⁻¹:ℝ)*(Ī 2 ⌈t^2⌉₊+1)+6:=by
 have q:0<t:=by linarith
 set τ:ℝ:=t^((5:ℕ)⁻¹:ℝ) with P
 have j:τ^5=t:=ΰ q.le (by norm_num)
 have W:0<τ:=Ἆ q _
 have F:4 ≤ τ:=by
  have:(4:ℝ)^5 ≤ τ^5:=by rw[j]; norm_num; linarith
  exact (ὄ (by norm_num) W.le (by norm_num)).mp this
 set N:ℕ:=⌈t^2⌉₊ with L
 have C:t^2 ≤ N:=Ϡ _
 have M:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have O:(1:ℝ) ≤ t^2:=by nlinarith
 have B:0<N:=by
  have:(0:ℝ)<N:=by linarith
  exact_mod_cast this
 have D:(0:ℝ)<N:=by exact_mod_cast B
 set s:ℂ:=(1/2:ℂ)+t *I with z
 have H:s.re=1/2:=by simp[z]
 have G:s.im=t:=by simp[z]
 have J:s∈ἓ:=⟨by rw[H]; norm_num,by rw[G]; linarith⟩
 rw[𝓡 J B]
 have A:∑ k∈Ó N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[ ←  Ὡ,ᾅ,
   show N+1-1=N by omega]
  refine û rfl (λ k _ ↦ ?_)
  push_cast; ring_nf
 have u5:‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖ ≤ 45*τ*(Ī 2 N+1):=by
  rw[A]
  have E:s=(1/2:ℂ)+((τ^5:ℝ):ℂ)*I:=by rw[z,j]
  rw[E]
  apply ach F
  have:(2:ℝ)*τ^10=2*t^2:=by rw[ ←  j]; ring
  rw[this]; linarith
 have Q:å N ≤ 2*t:=by
  have:å N ≤ å ((2*t)^2):=ϝ (by nlinarith)
  rwa[ϰ (by linarith)] at this
 have K:t ≤ å N:=by
  have:å (t^2) ≤ å N:=ϝ C
  rwa[ϰ q.le] at this
 have yh:‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 2:=by
  rw[ź,ó B]
  have S:(1-s).re=1/2:=by simp[z]; norm_num
  rw[S, ←  Ἵ]
  have Z:t ≤ ‖s-1‖:=by
   have:=ň (s-1)
   have e:(s-1).im=t:=by simp[z]
   rw[e,Ċ q] at this; exact this
  rw[ĕ (by linarith)]
  linarith
 have X:‖s*∑' k,Ŀ s (k+N)‖ ≤ 4:=by
  refine (𝓪 (by rw[H]; norm_num) B).trans ?_
  rw[H]
  have T:‖s‖ ≤ 2*t:=by
   rw[z]
   refine (Ś _ _).trans ?_
   rw[ĉ,ᾱ,ĝ,Ĺ,Ě,
    Ċ q]
   have:‖(1/2:ℂ)‖=1/2:=by norm_num
   rw[this]; linarith
  have V:(N:ℝ)^(-(1/2:ℝ)) ≤ 1/t:=by
   rw[Ἶ D.le, ←  Ἵ, ←  ώ]
   exact Ἴ q K
  calc ‖s‖*((N:ℝ)^(-(1/2:ℝ))/(1/2)) ≤ (2*t)*((1/t)/(1/2)):=by
        gcongr
   _=4:=by field_simp; ring
 calc ‖∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,Ŀ s (k+N)‖
    ≤  ‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,Ŀ s (k+N)‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ 45*τ*(Ī 2 N+1)+2+4:=by gcongr
  _=_:=by ring
lemma agn {t:ℝ} (D:1024 ≤ t):
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ 200*t^((5:ℕ)⁻¹:ℝ)*Ñ t:=by
 have A:0<t:=by linarith
 have h:=ade D
 set N:ℕ:=⌈t^2⌉₊ with E
 have F:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have k:0<N:=by
  have:(0:ℝ)<N:=ἰ (by positivity) (Ϡ (t^2))
  exact_mod_cast this
 have B:(2:ℝ)/3<Ñ 2:=by
  have:=ὠ; linarith
 have q:6 ≤ Ñ t:=by
  have O:Ù 6 ≤ 1024:=by
   have:=ὣ
   have e:Ù 6=Ù 1^6:=by rw[ ←  Ο]; norm_num
   rw[e]
   calc Ù 1^6 ≤ (2.7182818286:ℝ)^6:=by gcongr
    _ ≤ 1024:=by norm_num
  rw[Ὣ A]; linarith
 have J:(Ī 2 N:ℝ)*Ñ 2 ≤ Ñ 2+2*Ñ t:=by
  have z:2^Ī 2 N ≤ N:=n6 2 k.ne'
  have H:((2:ℝ)^Ī 2 N) ≤ N:=by exact_mod_cast z
  have:=ĥ (by positivity) H
  rw[ń] at this
  have f:(N:ℝ) ≤ 2*t^2:=by nlinarith
  have:=this.trans (ĥ (by exact_mod_cast k) f)
  rw[Ļ (by norm_num) (by positivity),ń] at this
  push_cast at this; linarith
 have G:(Ī 2 N:ℝ)+1 ≤ 4*Ñ t:=by
  have L:(0:ℝ) ≤ Ī 2 N:=by positivity
  have:(Ī 2 N:ℝ) ≤ 1+3*Ñ t:=by
   by_contra j
   push Not at j
   have:(1+3*Ñ t)*Ñ 2<(Ī 2 N:ℝ)*Ñ 2:=
    sh j (by linarith)
   nlinarith
  linarith
 have K:1 ≤ t^((5:ℕ)⁻¹:ℝ):=Ἠ (by linarith) (by norm_num)
 calc ‖Î ((1/2:ℂ)+t *I)‖
    ≤  45*t^((5:ℕ)⁻¹:ℝ)*(Ī 2 N+1)+6:=h
  _ ≤ 45*t^((5:ℕ)⁻¹:ℝ)*(4*Ñ t)+6:=by gcongr
  _ ≤ 200*t^((5:ℕ)⁻¹:ℝ)*Ñ t:=by nlinarith
end É
namespace É
open Complex MeasureTheory Set Metric
open scoped Real
lemma aci {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α → ℝ}
  (_:∀ x,0 ≤ f x) (_:∀ x,0 ≤ g x) (V:Þ (λ x ↦ f x^2) μ)
  (hg:Þ (λ x ↦ g x^2) μ) (N:Þ (λ x ↦ f x*g x) μ):
  ∫ x,f x*g x ∂μ ≤ å (∫ x,f x^2 ∂μ)*å (∫ x,g x^2 ∂μ):=by
 set A:=∫ x,f x^2 ∂μ
 set B:=∫ x,g x^2 ∂μ
 have X:0 ≤ A:=ă (λ x ↦ ĩ _)
 have W:0 ≤ B:=ă (λ x ↦ ĩ _)
 have j:∀ l:ℝ,0<l → ∫ x,f x*g x ∂μ ≤ (l*A+B/l)/2:=by
  intro l hl
  have U:∫ x,f x*g x ∂μ ≤ ∫ x,(l*f x^2+g x^2/l)/2 ∂μ:=by
   apply integral_mono N
   ·exact ((V.const_mul l).add (hg.div_const l)).div_const 2
   ·intro x
    have:0 ≤ (l*f x-g x)^2/l:=by positivity
    have e:(l*f x^2+g x^2/l)/2-f x*g x=(l*f x-g x)^2/l/2:=by
     field_simp; ring
    simp only
    linarith
  have Y:∫ x,(l*f x^2+g x^2/l)/2 ∂μ=(l*A+B/l)/2:=by
   rw[integral_div,integral_add (V.const_mul l) (hg.div_const l),ù,
    integral_div]
  linarith
 rcases ῧ X with G | L
 ·
  rw[ ←  G,Real.sqrt_zero,þ]
  refine sm (λ ε hε ↦ ?_)
  have:=j (B/ε+1) (by positivity)
  rw[ ←  G,ê,ϟ] at this
  have Z:B/(B/ε+1)/2 ≤ ε:=by
   rw[div_div,ĕ (by positivity)]
   have:B ≤ ε*((B/ε+1)*2):=by
    have:ε*((B/ε+1)*2)=2*B+2*ε:=by field_simp
    rw[this]; linarith
   exact this
  linarith
 rcases ῧ W with H | Q
 ·rw[ ←  H,Real.sqrt_zero,ê]
  refine sm (λ ε hε ↦ ?_)
  have:=j (ε/(A+1)) (by positivity)
  rw[ ←  H,zero_div,ŵ] at this
  have Z:ε/(A+1)*A/2 ≤ ε:=by
   have:ε/(A+1)*A ≤ ε:=by
    rw[ῇ,ĕ (by positivity)]; nlinarith
   linarith
  linarith
 ·have K:A=å A*å A:=(ὧ X).symm
  have J:B=å B*å B:=(ὧ W).symm
  obtain ⟨C,E⟩:∃ x,x=å A:=⟨_,rfl⟩
  obtain ⟨D,F⟩:∃ x,x=å B:=⟨_,rfl⟩
  rw[ ←  E] at K ⊢
  rw[ ←  F] at J ⊢
  have P:0<C:=by rw[E]; exact ὀ.mpr L
  have O:0<D:=by rw[F]; exact ὀ.mpr Q
  have:=j (D/C) (by positivity)
  have U:D/C*A=D*C:=by
   rw[ῇ,𝔣 P.ne',K]; ring
  have Y:B/(D/C)=D*C:=by
   rw[𝔱,𝔣 O.ne',J]; ring
  rw[U,Y] at this
  linarith
lemma ᾈ {x w:ℂ} {r:ℝ} (h:‖x-w‖ ≤ r):w.re-r ≤ x.re∧x.re ≤ w.re+r:=by
 have:=ϡ (x-w)
 rw[Complex.sub_re] at this
 have:=abs_le.mp (this.trans h)
 constructor <;> linarith[this.1,this.2]
noncomputable def ģ (F:ℂ → ℂ) (σ:ℝ):ℝ:=∫ t:ℝ,‖F (σ+t *I)‖^2
lemma ahw (F:ℂ → ℂ) {a b δ M:ℝ} (hab:a<b) (uf:0<δ)
  (hF:à ℂ F {s | a-δ<s.re∧s.re<b+δ})
  (hM:∀ s:ℂ,a-δ<s.re → s.re<b+δ → ‖F s‖ ≤ M)
  (hJa:Þ (λ t:ℝ ↦ ‖F (a+t *I)‖^2))
  (hJb:Þ (λ t:ℝ ↦ ‖F (b+t *I)‖^2))
  {u:ℝ} (x8:a ≤ u) (hu2:u ≤ b) (R:ℝ):
  ∫ t in Icc (-R) R,‖F (u+t *I)‖^2 ≤ 
   ģ F a^((b-u)/(b-a))*ģ F b^((u-a)/(b-a)):=by
 set D:Set ℂ:={s | a-δ<s.re∧s.re<b+δ} with hD
 have axi:IsOpen D:=
  (ᾂ Χ ό).inter
   (ᾂ ό Χ)
 have hM0:0 ≤ M:=(ċ _).trans (hM a (by simp; linarith) (by simp; linarith))
 set μ:Measure ℝ:=volume.restrict (Icc (-R) R) with hμ
 have:IsFiniteMeasure μ:=by rw[hμ]; exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
 have axj:è F D:=hF.continuousOn
 have U:∀ z:ℂ,a-δ<z.re → z.re<b+δ → â (λ t:ℝ ↦ F (z+t *I)):=by
  intro z X h2
  have hc:â (λ t:ℝ ↦ z+(t:ℂ)*I):=by fun_prop
  refine axj.comp_continuous hc (λ t ↦ ?_)
  show z+(t:ℂ)*I∈D
  simp only[hD,Ἄ,add_re,mul_re,ð,I_re,ê,ā,I_im,
   ĝ,Α,ŵ]
  exact ⟨X,h2⟩
 set g:ℝ → ℂ:=λ t ↦ (Ø ℂ) (F (u+t *I)) with hg
 have hgc:â g:=by
  have:=U u (by simp; linarith) (by simp; linarith)
  exact continuous_conj.comp this
 have G:∀ t,‖g t‖ ≤ M:=by
  intro t; simp only[hg,Ἂ]
  exact hM _ (by simp; linarith) (by simp; linarith)
 set K:ℝ:=∫ t,‖F (u+t *I)‖^2 ∂μ with hK
 have ya:0 ≤ K:=ă (λ _ ↦ ĩ _)
 set Φ:ℂ → ℂ:=λ z ↦ ∫ t,F (z+t *I)*g t ∂μ with hΦ
 have a38:Φ u=(K:ℂ):=by
  simp only[hΦ,hK,hg]
  rw[ ←  sn]
  refine integral_congr_ae (Ż (λ t ↦ ?_))
  simp only
  rw[ῦ]; push_cast; ring
 have auq:∀ w:ℂ,a-δ/2<w.re → w.re<b+δ/2 → ‖deriv F w‖ ≤ M/(δ/4):=by
  intro w X h2
  apply gu (by positivity)
  ·apply i2
   apply hF.mono
   intro x E
   rw[n3 w (show δ/4≠0 by positivity)] at E
   rw[á,Ņ] at E
   have:=ᾈ E
   show a-δ<x.re∧x.re<b+δ
   constructor <;> linarith[this.1,this.2]
  ·intro x E
   rw[mem_sphere,Ņ] at E
   have:=ᾈ E.le
   exact hM x (by linarith[this.1]) (by linarith[this.2])
 have aur:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ë ℂ Φ z:=by
  intro z X h2
  have Z:∀ x∈ball z (δ/8),a-δ/2<x.re∧x.re<b+δ/2:=by
   intro x E
   rw[mem_ball,Ņ] at E
   have:=ᾈ E.le
   constructor <;> linarith[this.1,this.2]
  have Y:∀ (x:ℂ) (t:ℝ),(x+t *I).re=x.re:=by intro x t; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
   (F:=λ x t ↦ F (x+t *I)*g t) (F':=λ x t ↦ deriv F (x+t *I)*g t)
   (x₀:=z) (bound:=λ _ ↦ M/(δ/4)*M) (ball_mem_nhds z (by positivity:(0:ℝ)<δ/8))
   ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  ·filter_upwards[ball_mem_nhds z (by positivity:(0:ℝ)<δ/8)] with x E
   have:=Z x E
   exact ((U x (by linarith[this.1]) (by linarith[this.2])).mul hgc).aestronglyMeasurable
  ·refine Integrable.of_bound (C:=M*M) ?_ ?_
   ·exact ((U z (by linarith) (by linarith)).mul hgc).aestronglyMeasurable
   ·refine Ż (λ t ↦ ?_)
    rw[ĉ]
    exact Ď (hM _ (by rw[Y]; linarith) (by rw[Y]; linarith)) (G t)
     (ċ _) hM0
  ·exact (((measurable_deriv F).comp (by fun_prop:Measurable λ t:ℝ ↦ z+t *I)).mul
    hgc.measurable).aestronglyMeasurable
  ·refine Ż (λ t x E ↦ ?_)
   rw[ĉ]
   have:=Z x E
   exact Ď (auq _ (by rw[Y]; linarith[this.1]) (by rw[Y]; linarith[this.2]))
    (G t) (ċ _) (by positivity)
  ·exact integrable_const _
  ·refine Ż (λ t x E ↦ ?_)
   have:=Z x E
   have hd:ë ℂ F (x+t *I):=
    hF.differentiableAt (axi.mem_nhds (by
     simp only[hD,mem_ofPred_eq,Y]; constructor <;> linarith[this.1,this.2]))
   have X:ÿ (λ x ↦ x+(t:ℂ)*I) 1 x:=(𝔮 x).add_const _
   have h2:=hd.hasDerivAt.comp x X
   simp only[ĝ] at h2
   exact h2.mul_const (g t)
 have a39:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ‖Φ z‖ ≤ M*M*μ.real univ:=by
  intro z X h2
  refine norm_integral_le_of_norm_le_const (Ż (λ t ↦ ?_))
  rw[ĉ]
  have Y:(z+t *I).re=z.re:=by simp
  exact Ď (hM _ (by rw[Y]; linarith) (by rw[Y]; linarith)) (G t)
   (ċ _) hM0
 have hgK:∫ t,‖g t‖^2 ∂μ=K:=by
  simp only[hg,Ἂ,hK]
 have atl:∀ (σ:ℝ),(σ=a∨σ=b) → 
   Þ (λ t:ℝ ↦ ‖F (σ+t *I)‖^2) → ∀ z:ℂ,z.re=σ → 
   ‖Φ z‖ ≤ å (ģ F σ)*å K:=by
  intro σ hσ hint z ñ
  have abi:a-δ<σ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have an7:σ<b+δ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have hzc:â (λ t:ℝ ↦ F (z+t *I)):=U z (by rw[ñ]; exact abi)
   (by rw[ñ]; exact an7)
  have hbF:∀ t:ℝ,‖F (z+t *I)‖ ≤ M:=λ t ↦ hM _ (by simp[ñ]; exact abi)
   (by simp[ñ]; exact an7)
  have a0j:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖^2) μ:=
   Integrable.of_bound (C:=M^2) (hzc.norm.pow 2).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (ĩ _)]
     exact Ĉ (ċ _) (hbF t) 2))
  have aje:Þ (λ t:ℝ ↦ ‖g t‖^2) μ:=
   Integrable.of_bound (C:=M^2) (hgc.norm.pow 2).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (ĩ _)]
     exact Ĉ (ċ _) (G t) 2))
  have a0k:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖*‖g t‖) μ:=
   Integrable.of_bound (C:=M*M) (hzc.norm.mul hgc.norm).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (by positivity)]
     exact Ď (hbF t) (G t) (ċ _) hM0))
  have X:‖Φ z‖ ≤ ∫ t:ℝ,‖F (z+t *I)‖*‖g t‖ ∂μ:=by
   refine (norm_integral_le_integral_norm _).trans (ϐ ?_)
   exact integral_congr_ae (Ż (λ t ↦ ĉ _ _))
  have h2:=aci (μ:=μ) (λ t:ℝ ↦ ċ (F (z+t *I)))
   (λ t:ℝ ↦ ċ (g t)) a0j aje a0k
  have h3:∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ģ F σ:=by
   have wu:∀ t:ℝ,z+(t:ℂ)*I=σ+((t+z.im:ℝ):ℂ)*I:=by
    intro t; apply Ὥ <;> (simp[ñ]; try ring)
   have adh:(λ t:ℝ ↦ ‖F (z+t *I)‖^2)=
     (λ t:ℝ ↦ ‖F (σ+((t+z.im:ℝ):ℂ)*I)‖^2):=by
    funext t; rw[wu t]
   have a0l:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖^2):=by
    rw[adh]; exact hint.comp_add_right z.im
   calc ∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ∫ t:ℝ,‖F (z+t *I)‖^2:=
         setIntegral_le_integral a0l (Ż (λ _ ↦ ĩ _))
    _ = ģ F σ:=by
        rw[adh,ģ]
        exact integral_add_right_eq_self (λ t:ℝ ↦ ‖F (σ+t *I)‖^2) z.im
  rw[hgK] at h2
  refine X.trans (h2.trans ?_)
  gcongr
 have ñ:(u:ℂ)∈ß a b:=by
  simp[ß]; exact ⟨x8,hu2⟩
 have hdc:DiffContOnCl ℂ Φ (HadamardThreeLines.verticalStrip a b):=by
  apply i2
  intro z N
  have hcl:closure (HadamardThreeLines.verticalStrip a b) ⊆
    ß a b:=
   closure_minimal (λ x E ↦ Ioo_subset_Icc_self E)
    (isClosed_Icc.preimage ό)
  have:=hcl N
  simp only[ß,mem_preimage,mem_Icc] at this
  exact (aur z (by linarith[this.1]) (by linarith[this.2])).differentiableWithinAt
 have hB:BddAbove ((norm∘Φ) '' ß a b):=by
  refine ⟨M*M*μ.real univ, ?_⟩
  rintro _ ⟨z,N,rfl⟩
  simp only[ß,mem_preimage,mem_Icc] at N
  exact a39 z (by linarith[N.1]) (by linarith[N.2])
 have V:=HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab ñ hdc hB
  (λ z N ↦ atl a (Or.inl rfl) hJa z N) (λ z N ↦ atl b (Or.inr rfl) hJb z N)
 rw[a38,Ĺ,Ě,ġ ya] at V
 simp only[ð] at V
 set θ:=(u-a)/(b-a) with hθ
 have hba:b-a≠0:=Υ (sub_pos.mpr hab)
 have zj:1-θ=(b-u)/(b-a):=by
  rw[hθ,eq_div_iff hba,sub_mul,qc _ hba]; ring
 rw[ ←  zj]
 have a4a:0 ≤ ģ F a:=ă (λ _ ↦ ĩ _)
 have a4b:0 ≤ ģ F b:=ă (λ _ ↦ ĩ _)
 have am9:0 ≤ θ:=Ū (by linarith) (by linarith)
 have bcp:0 ≤ 1-θ:=by rw[zj]; exact Ū (by linarith) (by linarith)
 change K ≤ _
 rcases ῧ ya with a4c | atm
 ·rw[ ←  a4c]; positivity
 have e1:(å (ģ F a)*å K)^(1-θ)*
   (å (ģ F b)*å K)^θ=
   å K*(å (ģ F a)^(1-θ)*å (ģ F b)^θ):=by
  rw[Ϝ (ϒ _) (ϒ _),
   Ϝ (ϒ _) (ϒ _)]
  have:å K^(1-θ)*å K^θ=å K:=by
   rw[ ←  œ (ὀ.mpr atm)]; simp
  calc _=(å K^(1-θ)*å K^θ)*
        (å (ģ F a)^(1-θ)*å (ģ F b)^θ):=by ring
   _=_:=by rw[this]
 rw[e1] at V
 set Q:=å (ģ F a)^(1-θ)*å (ģ F b)^θ with hQ
 have hsK:=ὀ.mpr atm
 have a4d:K=å K*å K:=(ὧ ya).symm
 have h4:å K ≤ Q:=by
  have a4e:å K*å K ≤ å K*Q:=by
   rw[ὧ ya]; exact V
  exact lg a4e hsK
 have hQ0:0 ≤ Q:=by positivity
 have h5:K ≤ Q*Q:=by
  calc K=å K*å K:=a4d
   _ ≤ Q*Q:=Ď h4 h4 hsK.le hQ0
 have e2:Q*Q=ģ F a^(1-θ)*ģ F b^θ:=by
  rw[hQ]
  have ea:å (ģ F a)^(1-θ)*å (ģ F a)^(1-θ)=
    ģ F a^(1-θ):=by
   rw[ ←  Ϝ (ϒ _) (ϒ _),ὧ a4a]
  have eb:å (ģ F b)^θ*å (ģ F b)^θ=ģ F b^θ:=by
   rw[ ←  Ϝ (ϒ _) (ϒ _),ὧ a4b]
  calc _=(å (ģ F a)^(1-θ)*å (ģ F a)^(1-θ))*
        (å (ģ F b)^θ*å (ģ F b)^θ):=by ring
   _=_:=by rw[ea,eb]
 rw[ ←  e2]; exact h5
end É
namespace É
open Complex Finset MeasureTheory
open scoped Real
lemma 𝓾 (p:ℕ) (f:1 ≤ p):
  ∀ j,∑ i∈Ó j,1/((p+1+i:ℕ):ℝ)^2 ≤ 1/(p:ℝ)-1/((p+j:ℕ):ℝ):=by
 have C:(0:ℝ)<p:=by exact_mod_cast f
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[ἱ]
  have B:(0:ℝ)<((p+j:ℕ):ℝ):=by exact_mod_cast (show 0<p+j by omega)
  have D:1/((p+1+j:ℕ):ℝ)^2 ≤ 1/((p+j:ℕ):ℝ)-1/((p+(j+1):ℕ):ℝ):=by
   have k:((p+1+j:ℕ):ℝ)=((p+j:ℕ):ℝ)+1:=by push_cast; ring
   have A:((p+(j+1):ℕ):ℝ)=((p+j:ℕ):ℝ)+1:=by push_cast; ring
   rw[k,A]
   set q:=((p+j:ℕ):ℝ)
   rw[div_sub_div _ _ B.ne' (by positivity),ħ (by positivity) (by positivity)]
   nlinarith
  linarith
lemma 𝖕 (T:Finset ℕ) (p:ℕ) (A:1 ≤ p) (z:∀ k∈T,p<k):
  ∑ k∈T,1/(k:ℝ)^2 ≤ 1/(p:ℝ):=by
 rcases T.eq_empty_or_nonempty with C | f
 ·simp[C]
 set M:=T.max' f
 have B:T ⊆ Icc (p+1) M:=λ k d ↦ 
  ē.mpr ⟨z k d,T.le_max' k d⟩
 have D:p<M:=z M (T.max'_mem f)
 calc ∑ k∈T,1/(k:ℝ)^2 ≤ ∑ k∈Icc (p+1) M,1/(k:ℝ)^2:=
       Ŷ B (λ _ _ _ ↦ by positivity)
  _ = ∑ i∈Ó (M-p),1/((p+1+i:ℕ):ℝ)^2:=by
      rw[ ←  Ὡ,ᾅ,
       show M+1-(p+1)=M-p by omega]
  _ ≤ 1/(p:ℝ)-1/((p+(M-p):ℕ):ℝ):=𝓾 p A _
  _ ≤ 1/(p:ℝ):=by
      have:(0:ℝ) ≤ 1/((p+(M-p):ℕ):ℝ):=by positivity
      linarith
lemma 𝓛 {x:ℝ} (c:0<x):Ù (-x) ≤ 1/x:=by
 rw[ὸ, ←  ώ]
 apply Ἴ c
 linarith[ϓ x]
noncomputable def ϖ (Y:ℝ) (m n:ℕ):ℝ:=
 Ù (-(Y^2*(Ñ m-Ñ n)^2/4))
lemma 𝓑 (Y:ℝ) (m n:ℕ):ϖ Y m n=ϖ Y n m:=by
 unfold ϖ; congr 2; ring
lemma ap7 (Y:ℝ) (m n:ℕ):ϖ Y m n ≤ 1:=by
 unfold ϖ; rw[ῤ]
 have:0 ≤ Y^2*(Ñ m-Ñ n)^2/4:=by positivity
 linarith
lemma axm {Y:ℝ} (M:6 ≤ Y) {m n:ℕ} (C:1 ≤ n) (J:2*n< m):
  ϖ Y m n ≤ 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)):=by
 have A:(0:ℝ)<n:=by exact_mod_cast C
 have z:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
 have E:(2:ℝ)*n ≤ m:=by exact_mod_cast J.le
 set u:=Ñ m-Ñ n with L
 have j:u=Ñ ((m:ℝ)/n):=by rw[ἥ z.ne' A.ne']
 have D:Ñ 2 ≤ u:=by
  rw[j]; apply ĥ (by norm_num)
  rw[Ĥ A]; linarith
 have F:=ὠ
 have G:0<u:=by linarith
 have B:4 ≤ Y*u:=by nlinarith
 have N:Y^2*u^2/4>=Y*u:=by nlinarith
 have k:Ù u=(m:ℝ)/n:=by rw[j,ϛ (by positivity)]
 have H:Ù (-(2*u))=(n:ℝ)^2*(1/(m:ℝ)^2):=by
  rw[ὸ,show 2*u=u+u by ring,Į,k]
  field_simp
 have K:Ù (-((Y-2)*u)) ≤ 3/Y:=by
  refine (𝓛 (by nlinarith)).trans ?_
  rw[ħ (by nlinarith) (by linarith)]
  nlinarith
 unfold ϖ
 calc Ù (-(Y^2*u^2/4)) ≤ Ù (-(Y*u)):=Ŏ.mpr (by linarith)
  _ = Ù (-(2*u))*Ù (-((Y-2)*u)):=by
      rw[ ←  Į]; congr 1; ring
  _ ≤ (n:ℝ)^2*(1/(m:ℝ)^2)*(3/Y):=by
      rw[H]; exact î K (by positivity)
  _=_:=by ring
lemma an8 {m n:ℕ} (B:1 ≤ n) (k:n< m) (A:m ≤ 2*n):
  (((m-n:ℕ):ℝ)/(2*n)) ≤ Ñ m-Ñ n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast B
 have j:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
 rw[ ←  ἥ j.ne' z.ne']
 have:=ἠ (show (0:ℝ)< m/n by positivity)
 have q:(m:ℝ) ≤ 2*n:=by exact_mod_cast A
 have e:1-((m:ℝ)/n)⁻¹=((m:ℝ)-n)/m:=by field_simp
 rw[e] at this
 have u:((m-n:ℕ):ℝ)=(m:ℝ)-n:=by rw[ὁ k.le]
 rw[u]
 refine ī ?_ this
 apply Ş (by linarith[show (n:ℝ)< m by exact_mod_cast k]) j q
lemma akf {m n:ℕ} (q:1 ≤ m) (j:m<n):
  (((n-m:ℕ):ℝ)/(2*n)) ≤ Ñ n-Ñ m:=by
 have u:(0:ℝ)< m:=by exact_mod_cast q
 have z:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
 rw[ ←  ἥ z.ne' u.ne']
 have:=ἠ (show (0:ℝ)<n/m by positivity)
 have e:1-((n:ℝ)/m)⁻¹=((n:ℝ)-m)/n:=by field_simp
 rw[e] at this
 have A:((n-m:ℕ):ℝ)=(n:ℝ)-m:=by rw[ὁ j.le]
 rw[A]
 refine ī ?_ this
 have:0 ≤ (n:ℝ)-m:=by linarith[show (m:ℝ)<n by exact_mod_cast j]
 rw[ħ (by positivity) z]
 nlinarith
lemma 𝓳 {Y:ℝ} (G:0<Y) {n k:ℕ} (E:1 ≤ n) (q:1 ≤ k) {u:ℝ}
  (B:(k:ℝ)/(2*n) ≤ |u|):
  Ù (-(Y^2*u^2/4)) ≤ 16*(n:ℝ)^2/Y^2*(1/(k:ℝ)^2):=by
 have F:(0:ℝ)<n:=by exact_mod_cast E
 have D:(0:ℝ)<k:=by exact_mod_cast q
 have C:((k:ℝ)/(2*n))^2 ≤ u^2:=by
  rw[ ←  é u]; exact Ĉ (by positivity) B 2
 set x:=Y^2*(k:ℝ)^2/(16*(n:ℝ)^2) with j
 have A:0<x:=by positivity
 have z:x ≤ Y^2*u^2/4:=by
  have e:x=Y^2*((k:ℝ)/(2*n))^2/4:=by rw[j]; field_simp; ring
  rw[e]; gcongr
 calc Ù (-(Y^2*u^2/4)) ≤ Ù (-x):=Ŏ.mpr (by linarith)
  _ ≤ 1/x:=𝓛 A
  _=_:=by rw[j]; field_simp
lemma ap8 (S:Finset ℕ) (W:∀ m∈S,1 ≤ m) {Y:ℝ} (hY:6 ≤ Y) {n:ℕ}
  (B:1 ≤ n):∑ m∈S,ϖ Y m n ≤ 3+18*n/Y:=by
 have P:0<Y:=by linarith
 have t6:(0:ℝ)<n:=by exact_mod_cast B
 set K:ℕ:=⌈4*(n:ℝ)/Y⌉₊ with hK
 have z:1 ≤ K:=Ὺ.mpr (by
  rw[hK]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
 have C:4*(n:ℝ)/Y ≤ K:=Ϡ _
 have U:(K:ℝ)<4*(n:ℝ)/Y+1:=ἳ (by positivity)
 have Z:(0:ℝ)<K:=by exact_mod_cast z
 set c:ℝ:=16*(n:ℝ)^2/Y^2 with G
 have R:∀ m∈S,ϖ Y m n ≤ 
   (if 2*n< m then 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)) else 0)+
   (if m ≤ 2*n∧m ≤ n+K∧n ≤ m+K then 1 else 0)+
   (if m ≤ 2*n∧n+K< m then c*(1/((m-n:ℕ):ℝ)^2) else 0)+
   (if m+K<n then c*(1/((n-m:ℕ):ℝ)^2) else 0):=by
  intro m O
  have J:=W m O
  by_cases E:2*n< m
  ·rw[ô E,ã (by omega),ã (by omega),ã (by omega)]
   have:=axm hY B E
   linarith
  rw[ã E]
  by_cases Q:m ≤ 2*n∧m ≤ n+K∧n ≤ m+K
  ·rw[ô Q,ã (by omega),ã (by omega)]
   have:=ap7 Y m n; linarith
  rw[ã Q]
  by_cases h3:n+K< m
  ·rw[ô ⟨by omega,h3⟩,ã (by omega)]
   have L:=an8 (m:=m) (n:=n) B (by omega) (by omega)
   have:=𝓳 P B (show 1 ≤ m-n by omega)
    (u:=Ñ m-Ñ n) (by
     refine L.trans (ὡ _))
   unfold ϖ; rw[G]; linarith
  ·have h4:m+K<n:=by omega
   rw[ã (by omega),ô h4]
   have L:=akf (m:=m) (n:=n) J (by omega)
   have:=𝓳 P B (show 1 ≤ n-m by omega)
    (u:=Ñ m-Ñ n) (by
     rw[ὂ]; exact L.trans (ὡ _))
   unfold ϖ; rw[G]; linarith
 refine (đ R).trans ?_
 simp only[ἁ, ←  ᾛ]
 have xp:∑ m∈S.filter (λ m ↦ 2*n< m),3/Y*((n:ℝ)^2*(1/(m:ℝ)^2))
    ≤  3/Y*((n:ℝ)^2*(1/(2*n:ℕ))):=by
  rw[ ←  Ħ, ←  Ħ]
  gcongr
  exact 𝖕 _ (2*n) (by omega) (λ k q ↦ (ú.mp q).2)
 have bcr:3/Y*((n:ℝ)^2*(1/(2*n:ℕ)))=3/2*(n/Y):=by
  push_cast; field_simp
 have yh:∑ m∈S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K),(1:ℝ) ≤ 2*K+1:=by
  rw[ķ,Ł,ĝ]
  have V:S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K) ⊆ Icc (n-K) (n+K):=by
   intro m O
   simp only[ú,ē] at O ⊢
   omega
  have:=Ž V
  rw[Ὤ] at this
  have:(S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K)).card ≤ 2*K+1:=by omega
  exact_mod_cast this
 have hup:∑ m∈S.filter (λ m ↦ m ≤ 2*n∧n+K< m),c*(1/((m-n:ℕ):ℝ)^2)
    ≤  c*(1/K):=by
  rw[ ←  Ħ]
  gcongr
  rw[ ←  py (f:=λ k:ℕ ↦ 1/(k:ℝ)^2) (g:=λ m ↦ m-n) (by
   intro a H b D A
   simp only[ῂ,Ἄ] at H D
   simp only at A
   omega)]
  apply 𝖕 _ K z
  intro k q
  simp only[Ŧ,ú] at q
  obtain ⟨m,⟨_,_,h⟩,rfl⟩:=q
  omega
 have T:∑ m∈S.filter (λ m ↦ m+K<n),c*(1/((n-m:ℕ):ℝ)^2)
    ≤  c*(1/K):=by
  rw[ ←  Ħ]
  gcongr
  rw[ ←  py (f:=λ k:ℕ ↦ 1/(k:ℝ)^2) (g:=λ m ↦ n-m) (by
   intro a H b D A
   simp only[ῂ,Ἄ] at H D
   simp only at A
   omega)]
  apply 𝖕 _ K z
  intro k q
  simp only[Ŧ,ú] at q
  obtain ⟨m,⟨_,h⟩,rfl⟩:=q
  omega
 have hcK:c*(1/K) ≤ 4*(n/Y):=by
  rw[G,ᾥ,ĕ Z]
  have:4*(n:ℝ)/Y*(4*(n/Y)) ≤ K*(4*(n/Y)):=
   ą C (by positivity)
  have e:16*(n:ℝ)^2/Y^2=4*(n:ℝ)/Y*(4*(n/Y)):=by field_simp; ring
  rw[e]; linarith
 have X:2*(K:ℝ)+1 ≤ 8*(n/Y)+3:=by
  have:(K:ℝ) ≤ 4*(n/Y)+1:=by
   have e:4*(n:ℝ)/Y=4*(n/Y):=by ring
   linarith
  linarith
 have M:18*(n:ℝ)/Y=18*(n/Y):=by ring
 rw[M]
 have:0 ≤ (n:ℝ)/Y:=by positivity
 linarith
lemma art {Y:ℝ} (j:0<Y) (u:ℝ):
  ∫ t:ℝ,cexp (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0)=
   ((å π*Y*Ù (-(Y^2*u^2/4)):ℝ):ℂ):=by
 have k:(-(1/(Y:ℂ)^2)).re<0:=by
  have:(1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ):=by push_cast; ring
  rw[this, ←  ofReal_neg,ð]
  have:0<1/Y^2:=by positivity
  linarith
 rw[integral_cexp_quadratic k]
 have z:(π:ℂ)/ -(-(1/(Y:ℂ)^2))=((π*Y^2:ℝ):ℂ):=by
  push_cast; field_simp
 have A:(1/2:ℂ)=((1/2:ℝ):ℂ):=by push_cast; ring
 rw[z,A, ←  𝕻 (by positivity), ←  Ἵ,
  Ὶ Ŗ.le,ϰ j.le]
 have B:(0:ℂ)-(-(u:ℂ)*I)^2/(4*-(1/(Y:ℂ)^2))=
   ((-(Y^2*u^2/4):ℝ):ℂ):=by
  push_cast
  have:(Y:ℂ)≠0:=by exact_mod_cast j.ne'
  field_simp
  rw[I_sq]; ring
 rw[B, ←  ou]
 push_cast; ring
noncomputable def ű (t:ℝ) (n:ℕ):ℂ:=cexp (-((t *Ñ n:ℝ):ℂ)*I)
lemma 𝓨 (S:Finset ℕ) (O:∀ n∈S,1 ≤ n) (b:ℕ → ℂ) {Y:ℝ}
  (hY:6 ≤ Y):
  ∫ t:ℝ,‖∑ n∈S,b n*ű t n‖^2*Ù (-(1/Y^2)*t^2) ≤ 
   å π*∑ n∈S,‖b n‖^2*(3*Y+18*n):=by
 have P:0<Y:=by linarith
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with X
 set E:ℝ → ℝ → ℂ:=λ u t ↦ 
  cexp (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0) with N
 set G:ℕ → ℕ → ℝ:=λ m n ↦ å π*Y*ϖ Y m n with B
 have D:∀ u,Þ (E u):=by
  intro u
  have U:0<(1/(Y:ℂ)^2).re:=by
   have:(1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ):=by push_cast; ring
   rw[this,ð]; positivity
  exact integrable_cexp_quadratic U _ _
 have K:∀ m n:ℕ,∫ t,E (Ñ m-Ñ n) t=(G m n:ℂ):=by
  intro m n
  simp only[N,B,ϖ]
  rw[art P]
 have Q:∀ t:ℝ,((‖∑ n∈S,b n*ű t n‖^2*w t:ℝ):ℂ)=
   ∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*E (Ñ m-Ñ n) t:=by
  intro t
  have e0:((‖∑ n∈S,b n*ű t n‖^2*w t:ℝ):ℂ)=
    (∑ n∈S,b n*ű t n)*(Ø ℂ) (∑ n∈S,b n*ű t n)*(w t:ℂ):=by
   rw[ῦ]; push_cast; ring
  rw[e0,Ἔ,ὕ,Ἱ]
  refine û rfl (λ m _ ↦ ?_)
  rw[Ἱ]
  refine û rfl (λ n _ ↦ ?_)
  simp only[N,X,ű,ὶ]
  rw[ ←  m2]
  have J:(Ø ℂ) (-((t *Ñ n:ℝ):ℂ)*I)=((t *Ñ n:ℝ):ℂ)*I:=by
   rw[ὶ,map_neg,lr,n1]; ring
  rw[J,ou]
  have L:b m*cexp (-((t *Ñ m:ℝ):ℂ)*I)*
    ((Ø ℂ) (b n)*cexp (((t *Ñ n:ℝ):ℂ)*I))*
    cexp ((-(1/Y^2)*t^2:ℝ):ℂ)=
    b m*(Ø ℂ) (b n)*(cexp (-((t *Ñ m:ℝ):ℂ)*I)*
     cexp (((t *Ñ n:ℝ):ℂ)*I)*cexp ((-(1/Y^2)*t^2:ℝ):ℂ)):=by ring
  rw[L, ←  ῐ, ←  ῐ]
  congr 2
  push_cast; ring
 have z:∫ t:ℝ,‖∑ n∈S,b n*ű t n‖^2*w t=
   (∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ)).re:=by
  have H:=(sn (μ:=Ė)
   (f:=λ t ↦ ‖∑ n∈S,b n*ű t n‖^2*w t))
  rw[integral_congr_ae (Ż Q)] at H
  rw[integral_finsetSum _ (λ m _ ↦ integrable_finsetSum _
   (λ n _ ↦ (D _).const_mul _))] at H
  have h2:∀ m∈S,∫ t,∑ n∈S,b m*(Ø ℂ) (b n)*E (Ñ m-Ñ n) t=
    ∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ):=by
   intro m _
   rw[integral_finsetSum _ (λ n _ ↦ (D _).const_mul _)]
   refine û rfl (λ n _ ↦ ?_)
   rw[ù,K]
  rw[û rfl h2] at H
  rw[H,o8]
 rw[z]
 have k:∀ m n,0 ≤ G m n:=λ m n ↦ by simp only[B,ϖ]; positivity
 have j:(∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ)).re ≤ 
   ∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n:=by
  refine (ot _).trans ?_
  refine (ŀ _ _).trans (đ (λ m _ ↦ ?_))
  refine (ŀ _ _).trans (đ (λ n _ ↦ ?_))
  rw[ĉ,ĉ,Ἂ,Ĺ,Ě,
   ġ (k m n)]
  apply ą _ (k m n)
  nlinarith[ĩ (‖b m‖-‖b n‖)]
 have V:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=
   ∑ m∈S,‖b m‖^2*∑ n∈S,G n m:=by
  have J:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=
    (∑ m∈S,∑ n∈S,‖b m‖^2*G m n)/2+(∑ m∈S,∑ n∈S,‖b n‖^2*G m n)/2:=by
   rw[ϸ,ϸ, ←  ἁ]
   refine û rfl (λ m _ ↦ ?_)
   rw[ϸ,ϸ, ←  ἁ]
   refine û rfl (λ n _ ↦ by ring)
  have L:∑ m∈S,∑ n∈S,‖b n‖^2*G m n=∑ m∈S,∑ n∈S,‖b m‖^2*G m n:=by
   rw[ϱ]
   refine û rfl (λ m _ ↦ û rfl (λ n _ ↦ ?_))
   simp only[B]; rw[𝓑]
  rw[J,L]
  have T:∀ m∈S,∑ n∈S,‖b m‖^2*G m n=‖b m‖^2*∑ n∈S,G n m:=by
   intro m _
   rw[Ħ]
   refine û rfl (λ n _ ↦ ?_)
   simp only[B]; rw[𝓑]
  rw[û rfl T]; ring
 rw[V] at j
 refine j.trans ?_
 rw[Ħ]
 refine đ (λ m hm ↦ ?_)
 have Z:∑ n∈S,G n m ≤ å π*(3*Y+18*m):=by
  simp only[B]
  rw[ ←  Ħ]
  have:=ap8 S O hY (O m hm)
  calc å π*Y*∑ n∈S,ϖ Y n m ≤ å π*Y*(3+18*m/Y):=by
        gcongr
   _=å π*(3*Y+18*m):=by field_simp
 calc ‖b m‖^2*∑ n∈S,G n m ≤ ‖b m‖^2*(å π*(3*Y+18*m)):=
       î Z (by positivity)
  _=_:=by ring
end É
namespace É
open Complex Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
abbrev ad4:=@Å.ux
lemma ῲ {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ x∈Icc 1 Z,(x:ℝ)^(-σ) ≤ 1+1/(σ-1):=by
 have h:=ad4 (a:=σ-1) (by linarith) (Z+1)
 rw[show -(1+(σ-1))=-σ by ring] at h
 refine ī ?_ h
 apply Ŷ
 ·intro x j; simp only[ē,ŏ] at j ⊢; omega
 ·intro _ _ _; positivity
lemma ahx {n Z:ℕ} (hn:1 ≤ n) (j:n ≤ Z):
  n.divisors.card^2 ≤ (((Icc 1 Z ×ˢ Icc 1 Z) ×ˢ (Icc 1 Z ×ˢ Icc 1 Z)).filter
   (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)=n)).card:=by
 rw[sq, ←  ᾫ]
 have t6:n≠0:=by omega
 apply Ἕ (λ p ↦ ((į p.1 p.2,p.1/į p.1 p.2),
  (p.2/į p.1 p.2,n/Ἃ p.1 p.2)))
 ·intro p M
  simp only[Finset.coe_product,Set.mem_prod,ŉ,𝔷] at M
  obtain ⟨⟨H,-⟩,⟨hv,-⟩⟩:=M
  set u:=p.1; set v:=p.2
  have E:0<u:=𝔰 H (by omega)
  have C:0<v:=𝔰 hv (by omega)
  have k:0<į u v:=Nat.gcd_pos_of_pos_left _ E
  have z:į u v∣u:=pv u v
  have D:į u v∣v:= o4 u v
  have W:Ἃ u v∣n:=Nat.lcm_dvd H hv
  have K:0< Ἃ u v:=Nat.lcm_pos E C
  have B:u ≤ n:=ἵ (by omega) H
  have R:v ≤ n:=ἵ (by omega) hv
  have Q:Ἃ u v ≤ n:=ἵ (by omega) W
  have L:1 ≤ u/į u v:=(𝖊 k).mpr (ἵ E z)
  have U:1 ≤ v/į u v:=(𝖊 k).mpr (ἵ C D)
  have h3:1 ≤ n/Ἃ u v:=(𝖊 K).mpr Q
  have h4:u/į u v ≤ Z:=(Ὴ _ _).trans (B.trans j)
  have h5:v/į u v ≤ Z:=(Ὴ _ _).trans (R.trans j)
  have Y:n/Ἃ u v ≤ Z:=(Ὴ _ _).trans j
  have X:į u v ≤ Z:=(ἵ E z).trans (B.trans j)
  simp only[ῂ,Ň,ē,Ἄ]
  refine ⟨⟨⟨⟨k,X⟩,L,h4⟩,⟨U,h5⟩,h3,Y⟩, ?_⟩
  have J:u*(v/į u v)=Ἃ u v:=by
   rw[Ἃ,Nat.mul_div_assoc _ D]
  calc į u v*(u/į u v)*(v/į u v*(n/Ἃ u v))
    = (į u v*(u/į u v))*(v/į u v)*(n/Ἃ u v):=by ring
   _=Ἃ u v*(n/Ἃ u v):=by rw[ή z,J]
   _=n:=ή W
 ·intro p M q hq A
  simp only[ὰ] at A
  obtain ⟨⟨V,L⟩,U,-⟩:=A
  have G:p.1=į p.1 p.2*(p.1/į p.1 p.2):=
   (ή (pv _ _)).symm
  have O:p.2=į p.1 p.2*(p.2/į p.1 p.2):=
   (ή (o4 _ _)).symm
  have T:q.1=į q.1 q.2*(q.1/į q.1 q.2):=
   (ή (pv _ _)).symm
  have P:q.2=į q.1 q.2*(q.2/į q.1 q.2):=
   (ή (o4 _ _)).symm
  apply 𝕺
  ·calc p.1=į p.1 p.2*(p.1/į p.1 p.2):=G
    _=į q.1 q.2*(q.1/į q.1 q.2):=by rw[L,V]
    _=q.1:=T.symm
  ·calc p.2=į p.1 p.2*(p.2/į p.1 p.2):=O
    _=į q.1 q.2*(q.2/į q.1 q.2):=by rw[U,V]
    _=q.2:=P.symm
lemma Ů {n Z:ℕ} (z:1 ≤ n) (u:n ≤ Z):
  n.divisors.card ≤ ((Icc 1 Z ×ˢ Icc 1 Z).filter (λ q ↦ q.1*q.2=n)).card:=by
 apply Ἕ (λ x ↦ (x,n/x))
 ·intro x j
  simp only[ŉ,𝔷] at j
  obtain ⟨j,-⟩:=j
  have w:0<x:=𝔰 j (by omega)
  have k:x ≤ n:=ἵ (by omega) j
  simp only[ῂ,Ň,ē,Ἄ]
  refine ⟨⟨⟨by omega,by omega⟩,(𝖊 w).mpr k,
   (Ὴ _ _).trans u⟩,ή j⟩
 ·intro x _ y _ h
  simp only[ὰ] at h
  exact h.1
lemma 𝔃 {α:Type*} [DecidableEq α] (B:Finset α) (j:α → ℕ) (Z:ℕ)
  (z:∀ q∈B,1 ≤ j q) (f:ℕ → ℝ) (G:∀ n,0 ≤ f n):
  ∑ n∈Icc 1 Z,((B.filter (λ q ↦ j q=n)).card:ℝ)*f n ≤ ∑ q∈B,f (j q):=by
 have C:∑ n∈Icc 1 Z,((B.filter (λ q ↦ j q=n)).card:ℝ)*f n=
   ∑ q∈B.filter (λ q ↦ j q ≤ Z),f (j q):=by
  rw[ ←  ὢ (g:=j) (t:=Icc 1 Z) (by
   intro q k
   simp only[ú] at k
   exact ē.mpr ⟨z q k.1,k.2⟩)]
  refine û rfl (λ n A ↦ ?_)
  rw[ē] at A
  rw[û rfl (λ q k ↦ by rw[(ú.mp k).2]),
   ķ,Ł,ny]
  congr 2
  congr 1
  apply Finset.filter_congr
  intro q _
  constructor
  ·intro h; exact ⟨by omega,h⟩
  ·intro h; exact h.2
 rw[C]
 exact Ŷ (r7 _ _)
  (λ _ _ _ ↦ G _)
lemma ai1 {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ n∈Icc 1 Z,(n.divisors.card:ℝ)^2*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^4:=by
 set A:=Icc 1 Z
 set B:=(A ×ˢ A) ×ˢ (A ×ˢ A)
 set f:ℕ → ℝ:=λ x ↦ (x:ℝ)^(-σ) with H
 have j:∀ n,0 ≤ f n:=λ n ↦ by positivity
 have J:∑ n∈A,(n.divisors.card:ℝ)^2*f n ≤ 
   ∑ n∈A,((B.filter (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)=n)).card:ℝ)*f n:=by
  refine đ (λ n C ↦ ?_)
  rw[ē] at C
  apply ą _ (j n)
  exact_mod_cast ahx C.1 C.2
 have G:=𝔃 B (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)) Z (by
  intro q k
  simp only[B,A,Ň,ē] at k
  have:=ἴ (ἴ k.1.1.1 k.1.2.1) (ἴ k.2.1.1 k.2.2.1)
  simpa using this) f j
 have K:∑ q∈B,f (q.1.1*q.1.2*(q.2.1*q.2.2))=(∑ x∈A,f x)^4:=by
  have e:∀ a b c d:ℕ,f (a*b*(c*d))=f a*f b*(f c*f d):=by
   intro a b c d
   simp only[H]; push_cast
   rw[Ϝ (by positivity) (by positivity),Ϝ (by positivity)
    (by positivity),Ϝ (by positivity) (by positivity)]
  simp_rw[e]
  have E:∑ x∈A ×ˢ A,f x.1*f x.2=(∑ a∈A,f a)^2:=by
   rw[ἦ,sq,ὕ]
  rw[ἦ]
  have z:∑ x∈A ×ˢ A,∑ y∈A ×ˢ A,f x.1*f x.2*(f y.1*f y.2)=
    (∑ x∈A ×ˢ A,f x.1*f x.2)*(∑ y∈A ×ˢ A,f y.1*f y.2):=
   (ὕ _ _ _ _).symm
  rw[z,E]; ring
 have D:∑ x∈A,f x ≤ 1+1/(σ-1):=ῲ hσ Z
 have F:(∑ x∈A,f x)^4 ≤ (1+1/(σ-1))^4:=
  Ĉ (ŧ (λ x _ ↦ j x)) D 4
 calc _=∑ n∈A,(n.divisors.card:ℝ)^2*f n:=rfl
  _ ≤ _:=J.trans (G.trans (ϐ K |>.trans F))
lemma an9 {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ n∈Icc 1 Z,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^2:=by
 set A:=Icc 1 Z
 set B:=A ×ˢ A
 set f:ℕ → ℝ:=λ x ↦ (x:ℝ)^(-σ) with F
 have j:∀ n,0 ≤ f n:=λ n ↦ by positivity
 have G:∑ n∈A,(n.divisors.card:ℝ)*f n ≤ 
   ∑ n∈A,((B.filter (λ q ↦ q.1*q.2=n)).card:ℝ)*f n:=by
  refine đ (λ n z ↦ ?_)
  rw[ē] at z
  apply ą _ (j n)
  exact_mod_cast Ů z.1 z.2
 have E:=𝔃 B (λ q ↦ q.1*q.2) Z (by
  intro q k
  simp only[B,A,Ň,ē] at k
  have:=ἴ k.1.1 k.2.1
  simpa using this) f j
 have H:∑ q∈B,f (q.1*q.2)=(∑ x∈A,f x)^2:=by
  have e:∀ a b:ℕ,f (a*b)=f a*f b:=by
   intro a b; simp only[F]; push_cast
   rw[Ϝ (by positivity) (by positivity)]
  simp_rw[e]
  rw[ἦ,sq,ὕ]
 have C:∑ x∈A,f x ≤ 1+1/(σ-1):=ῲ hσ Z
 have D:(∑ x∈A,f x)^2 ≤ (1+1/(σ-1))^2:=
  Ĉ (ŧ (λ x _ ↦ j x)) C 2
 calc _=∑ n∈A,(n.divisors.card:ℝ)*f n:=rfl
  _ ≤ _:=G.trans (E.trans (ϐ H |>.trans D))
noncomputable def Ź (X n:ℕ):ℝ:=
 (∑ d∈(Icc 1 X).filter (·∣n),((μ d:ℤ):ℝ))-if n=1 then 1 else 0
noncomputable def ł (X:ℕ) (s:ℂ):ℂ:=∑ d∈Icc 1 X,((μ d:ℤ):ℂ)/(d:ℂ)^s
lemma acj (n:ℕ) (_:1 ≤ n):
  ∑ d∈n.divisors,((μ d:ℤ):ℝ)=if n=1 then 1 else 0:=by
 have h:=ĸ (λ f:ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
 simp only[coe_mul_zeta_apply,one_apply] at h
 have:((∑ d∈n.divisors,μ d:ℤ):ℝ)=((if n=1 then 1 else 0:ℤ):ℝ):=by rw[h]
 push_cast at this
 rw[this]
lemma Ġ {X n:ℕ} (_:1 ≤ n) (j:n ≤ X):
  (Icc 1 X).filter (·∣n)=n.divisors:=by
 ext d
 simp only[ú,ē,𝔷]
 constructor
 ·rintro ⟨-,h⟩; exact ⟨h,by omega⟩
 ·rintro ⟨h,-⟩
  have k:0<d:=𝔰 h (by omega)
  exact ⟨⟨k,(ἵ (by omega) h).trans j⟩,h⟩
lemma ᾔ {X n:ℕ} (p:1 ≤ n) (k:n ≤ X):Ź X n=0:=by
 unfold Ź
 rw[Ġ p k,acj n p]; ring
lemma ᾓ {X n:ℕ} (B:1 ≤ X) (q:1 ≤ n):|Ź X n| ≤ n.divisors.card:=by
 by_cases A:n=1
 ·rw[ᾔ q (by omega)]; simp
 unfold Ź
 rw[ã A,Ϻ]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
 have z:(Icc 1 X).filter (·∣n) ⊆ n.divisors:=by
  intro d k
  simp only[ú,ē,𝔷] at k ⊢
  exact ⟨k.2,by omega⟩
 calc ∑ d∈(Icc 1 X).filter (·∣n),|((μ d:ℤ):ℝ)| ≤ ∑ d∈(Icc 1 X).filter (·∣n),1:=
       đ (λ d _ ↦ by exact_mod_cast abs_moebius_le_one)
  _=((Icc 1 X).filter (·∣n)).card:=by simp
  _ ≤ n.divisors.card:=by exact_mod_cast Ž z
lemma 𝓷 {s:ℂ} (D:1<s.re) (X:ℕ):
  Î s*ł X s-1=∑' n:ℕ,(Ź X n:ℂ)/(n:ℂ)^s:=by
 have K:s≠0:=by intro h; rw[h] at D; simp at D; linarith
 have hsum:ä (λ m:ℕ ↦ 1/(m:ℂ)^s):=j7.mpr D
 rw[zeta_eq_tsum_one_div_nat_cpow D,ł,Ħ]
 have G:∀ d∈Icc 1 X,(∑' m:ℕ,1/(m:ℂ)^s)*(((μ d:ℤ):ℂ)/(d:ℂ)^s)=
   ∑' n:ℕ,(if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=by
  intro d G
  rw[ē] at G
  have J:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
  rw[ ←  tsum_mul_right]
  have hinj:𝔤 (λ m:ℕ ↦ d*m):=λ a b h ↦ by
   simpa [show d≠0 by omega] using h
  rw[ ←  hinj.tsum_eq (f:=λ n:ℕ ↦ if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0)]
  ·refine tsum_congr (λ m ↦ ?_)
   simp only[dvd_mul_right,if_true]
   push_cast
   rw[Complex.natCast_mul_natCast_cpow]
   field_simp
  ·intro n A
   simp only[nv,ne_eq,ite_eq_right_iff,Classical.not_imp] at A
   obtain ⟨k,rfl⟩:=A.1
   exact ⟨k,rfl⟩
 rw[û rfl G]
 have B:∀ d∈Icc 1 X,ä (λ n:ℕ ↦ 
   if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=by
  intro d _
  refine q0 (g:=λ n:ℕ ↦ ‖1/(n:ℂ)^s‖) hsum.norm (λ n ↦ ?_)
  split_ifs
  ·rw[ᾮ,ĉ]
   have:‖((μ d:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast abs_moebius_le_one
   calc _ ≤ 1*‖1/(n:ℂ)^s‖:=by gcongr
    _=_:=Œ _
  ·simp
 rw[ ←  Summable.tsum_finsetSum B]
 have H:(1:ℂ)=∑' n:ℕ,(if n=1 then (1:ℂ) else 0)/(n:ℂ)^s:=by
  rw[tsum_eq_single 1 (λ n A ↦ by simp[A])]; simp
 have E:ä (λ n:ℕ ↦ (if n=1 then (1:ℂ) else 0)/(n:ℂ)^s):=
  (hasSum_single 1 (λ n A ↦ by simp[A])).summable
 rw[H, ←  (summable_sum B).tsum_sub E]
 refine tsum_congr (λ n ↦ ?_)
 unfold Ź
 push_cast
 rw[sub_div,ϸ]
 congr 1
 ·rw[ᾛ]
 ·split_ifs <;> simp
end É
namespace É
open Complex Finset Metric MeasureTheory MeromorphicOn
open scoped Real
abbrev aco:=𝓾
abbrev ahy:=𝖕
noncomputable def ć (X:ℕ) (s:ℂ):ℂ:=Î s*ł X s-1
noncomputable def ñ (X:ℕ) (s:ℂ):ℂ:=1-ć X s^2
lemma 𝖌 (X:ℕ):ç ℂ (ł X):=by
 intro s
 unfold ł
 apply mj
 intro d A
 rw[ē] at A
 have k:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
 have q:(d:ℂ)^s≠0:=by
  rw[ΐ k]; exact Complex.exp_ne_zero _
 exact (nm _).div (ū.const_cpow (Or.inl k)) q
lemma xt (X:ℕ) {U:Set ℂ} (q:(1:ℂ)∉U):õ ℂ (ñ X) U:=by
 have g:IsOpen ({1}ᶜ:Set ℂ):=ᾁ
 have hd:à ℂ (ñ X) ({1}ᶜ:Set ℂ):=by
  intro s j
  have A:s≠1:=j
  apply ὼ
  unfold ñ ć
  exact (nm _).sub
   ((((𝔩 A).mul (𝖌 X s)).sub_const 1).pow 2)
 exact (hd.analyticOnNhd g).mono (λ z k ↦ by
  intro h; exact q (h ▸ k))
lemma a0n (X:ℕ) (s:ℂ):
  ñ X s=Î s*(ł X s*(2-Î s*ł X s)):=by
 unfold ñ ć; ring
lemma aoa {c:ℂ} {r R:ℝ} {g:ℂ → ℂ} (B:0<r) (K:r<R)
  (Q:õ ℂ g (Ò c R)) (D:g c≠0):
  (∑ᶠ u,(ş g (Ò c r) u:ℝ))*Ñ (R/r) ≤ 
   ῖ (λ z ↦ Ñ ‖g z‖) c R-Ñ ‖g c‖:=by
 have G:0<R:=B.trans K
 have j:0< |r|:=by rw[Ċ B]; exact B
 have C:|r|< |R|:=by rw[Ċ B,Ċ G]; exact K
 have agp:õ ℂ g (Ò c |R|):=by rw[Ċ G]; exact Q
 have L:=agp.circleAverage_log_norm G.ne' D
 have U:(𝔯 (λ u ↦ (ş g (Ò c r) u:ℝ))).Finite:=by
  apply ((ş g (Ò c r)).finiteSupport (Ü _ _)).subset
  intro u J
  simp only[nv,ne_eq,Int.cast_eq_zero] at J ⊢
  exact J
 rw[finsum_mul]
 have T:∑ᶠ u,(ş g (Ò c r) u:ℝ)*Ñ (R/r) ≤ 
   ∑ᶠ u,((ş g (Ò c |R|)) u)*Ñ (R*‖c-u‖⁻¹):=by
  rw[ ←  Ċ B]
  refine finsum_le_finsum' ?_ ?_ λ u ↦ ?_
  ·exact (ş g (Ò c |r|)).finiteSupport (Ü ..) |>.subset
    λ _ _ ↦ (by simp_all)
  ·exact (ş g (Ò c |R|)).finiteSupport (Ü ..) |>.subset
    λ _ _ ↦ (by simp_all)
  ·by_cases H:u∈Ò c |R|
   ·by_cases E:u∈Ò c |r|
    ·simp only[(agp.mono (í C.le)),E,
      AnalyticOnNhd.divisor_apply,agp,H]
     by_cases! h3:u=c
     ·rw[h3,(agp c (by simp)).analyticOrderAt_eq_zero.mpr D]
      simp
     simp +singlePass only[ ←  Real.log_abs]
     gcongr 2
     ·simp
     ·have:‖c-u‖≠0:=by simpa [ῃ] using h3.symm
      simpa [field,abs_div,j.trans C,dist_eq_norm'] using E
    ·simp only[E,not_false_eq_true,Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,
      Int.cast_zero,þ]
     refine Ģ (mod_cast (AnalyticOnNhd.divisor_nonneg agp) u) ?_
     apply Real.log_abs _ ▸ ĵ
     simp only[á,dist_eq_norm',not_le] at H E
     have:‖c-u‖≠0:=(j.trans E).ne'
     simpa [field]
   ·have:u∉Ò c |r|:=by
     simp_all
     linarith
    simp[H,this]
 linarith
lemma afk (X:ℕ) {c:ℂ} {r R:ℝ} (J:r ≤ R)
  (h1:(1:ℂ)∉Ò c R) (hhc:ñ X c≠0):
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ u,(ş (ñ X) (Ò c r) u:ℝ):=by
 set B:=Ò c r with hB
 have h1B:(1:ℂ)∉B:=λ h ↦ h1 (í J h)
 have uq:{ρ:ℂ | Î ρ=0∧ρ∈B}.Finite:=by
  apply ((Ü c r).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,K⟩; exact ⟨K,h0⟩
 have hA:õ ℂ (ñ X) (Ò c R):=xt X h1
 have G:õ ℂ (ñ X) B:=hA.mono (í J)
 have Y:(𝔯 (λ u ↦ (ş (ñ X) B u:ℝ))).Finite:=by
  apply ((ş (ñ X) B).finiteSupport (Ü _ _)).subset
  intro u L
  simp only[nv,ne_eq,Int.cast_eq_zero] at L ⊢
  exact L
 rw[Ϛ _ uq]
 rw[k7 _ (s:=uq.toFinset ∪ Y.toFinset) (by
  intro u L; simp only[Finset.coe_union,rf]; exact Or.inr L)]
 have U:∀ u,0 ≤ (ş (ñ X) B u:ℝ):=λ u ↦ by
  exact_mod_cast (AnalyticOnNhd.divisor_nonneg G) u
 refine ī ?_ (Ŷ q5
  (λ u _ _ ↦ U u))
 refine đ (λ ρ K ↦ ?_)
 rw[Ğ] at K
 obtain ⟨zt,D⟩:=K
 have yd:ρ≠1:=λ h ↦ h1B (h ▸ D)
 rw[AnalyticOnNhd.divisor_apply G D]
 have axq:AnalyticAt ℂ Î ρ:=s5 ρ yd
 have hMA:AnalyticAt ℂ (ł X) ρ:=(𝖌 X).analyticAt ρ
 have hqA:AnalyticAt ℂ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ:=
  hMA.mul (analyticAt_const.sub (axq.mul hMA))
 have V:ñ X=Î*(λ s ↦ ł X s*(2-Î s*ł X s)):=
  funext (a0n X)
 have Q:Õ (ñ X) ρ=Õ Î ρ+
   Õ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ:=by
  rw[V]; exact o0 axq hqA
 have H:0 ≤ r:=by
  have:=mem_closedBall.mp D; exact dist_nonneg.trans this
 have j:Õ (ñ X) ρ≠⊤:=by
  apply hA.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
   (ę (H.trans J)) (í J D)
  rw[(hA c (ę (H.trans J))).analyticOrderAt_eq_zero.mpr hhc]
  simp
 unfold Ï
 rw[Q] at j ⊢
 generalize Õ Î ρ=a at j ⊢
 generalize Õ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ=b at j ⊢
 induction a using 𝖀 with
 | top=>simp at j
 | coe m=>
  induction b using 𝖀 with
  | top=>simp at j
  | coe k=>
   rw[ ←  ENat.natCast_add,ENat.toNat_natCast]
   simp only[ENat.map_natCast,WithTop.untop₀_coe]
   push_cast
   have:(0:ℝ) ≤ k:=by positivity
   linarith
lemma aob {X:ℕ} (D:1 ≤ X) {s:ℂ} (B:3 ≤ s.re):‖ć X s‖ ≤ 1/(X:ℝ):=by
 have K:1<s.re:=by linarith
 have J:s≠0:=by intro h; rw[h] at B; simp at B; linarith
 unfold ć
 rw[𝓷 K X]
 set g:ℕ → ℝ:=λ n ↦ if X<n then 1/(n:ℝ)^2 else 0 with C
 have q:∀ n:ℕ,‖(Ź X n:ℂ)/(n:ℂ)^s‖ ≤ g n:=by
  intro n
  simp only[C]
  split_ifs with h
  ·have A:1 ≤ n:=by omega
   have E:(0:ℝ)<n:=by exact_mod_cast A
   rw[ź,ó (by omega),Ĺ,Ě]
   have O:=ᾓ D A
   have P:(n.divisors.card:ℝ) ≤ n:=by exact_mod_cast Nat.card_divisors_le_self n
   have z:(n:ℝ)^(3:ℝ) ≤ (n:ℝ)^s.re:=
    ĺ (by exact_mod_cast A) B
   have H:(n:ℝ)^(3:ℝ)=(n:ℝ)^3:=by norm_cast
   rw[ħ (by positivity) (by positivity)]
   rw[H] at z
   nlinarith[Ķ E 2,Ķ E 3]
  ·rcases ό n with L | M
   ·subst L; simp[o7 J]
   ·rw[ᾔ M (by omega)]; simp
 have aoc:ä g:=by
  refine ὖ (λ n ↦ by simp only[C]; split_ifs <;> positivity)
   (λ n ↦ ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num:1<2))
  simp only[C]; split_ifs
  ·exact ì
  ·positivity
 have hsum:ä (λ n:ℕ ↦ ‖(Ź X n:ℂ)/(n:ℂ)^s‖):=
  ὖ (λ _ ↦ ċ _) q aoc
 refine (ᾡ hsum).trans ((hsum.tsum_le_tsum q aoc).trans ?_)
 refine aoc.tsum_le_of_sum_le (λ F ↦ ?_)
 rw[ ←  ᾛ]
 exact ahy _ X D (λ k G ↦ (ú.mp G).2)
lemma 𝓦 (X:ℕ) {U:Set ℂ} (j:(1:ℂ)∉U):è (ć X) U:=by
 intro z g
 have k:z≠1:=λ h ↦ j (h ▸ g)
 unfold ć
 exact (((𝔩 k).continuousAt.mul
  (𝖌 X z).continuousAt).sub continuousAt_const).continuousWithinAt
lemma akh {X:ℕ} (T:2 ≤ X) {c:ℂ} {r R:ℝ} (K:0<r) (N:r<R)
  (L:(1:ℂ)∉Ò c R) (hc:3 ≤ c.re):
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},
      (Ï Î ρ:ℝ))*Ñ (R/r) ≤ 
   ῖ (λ z ↦ Ñ (1+‖ć X z‖^2)) c R+2/(X:ℝ)^2:=by
 have H:0<R:=K.trans N
 have hX0:(2:ℝ) ≤ X:=by exact_mod_cast T
 have P:=aob (by omega:1 ≤ X) hc
 have hx:‖ć X c‖^2 ≤ 1/(X:ℝ)^2:=by
  rw[ώ, ←  inv_pow, ←  ώ]; exact Ĉ (ċ _) P 2
 have hx4:1/(X:ℝ)^2 ≤ 1/4:=by
  rw[ħ (by positivity) (by norm_num)]; nlinarith
 have F:1-‖ć X c‖^2 ≤ ‖ñ X c‖:=by
  unfold ñ
  have:=qs (1:ℂ) (ć X c^2)
  rw[Č,ἲ] at this; linarith
 have E:ñ X c≠0:=by
  intro h; rw[h,Ἇ] at F; linarith
 have S:0 ≤ Ñ (R/r):=ĵ (by rw[Ĥ K]; linarith)
 have hZ:=afk X N.le L E
 have W:=aoa K N (xt X L) E
 have D:(1:ℂ)∉sphere c |R|:=by
  rw[Ċ H]; exact λ h ↦ L (sphere_subset_closedBall h)
 have u6:ῖ (λ z ↦ Ñ ‖ñ X z‖) c R ≤ 
   ῖ (λ z ↦ Ñ (1+‖ć X z‖^2)) c R:=by
  apply Real.circleAverage_mono
  ·apply MeromorphicOn.circleIntegrable_log_norm
   intro z V
   exact (xt X D z V).meromorphicAt
  ·apply ContinuousOn.circleIntegrable H.le
   have hc':=𝓦 X (U:=sphere c R)
    (by rw[Ċ H] at D; exact D)
   exact p3 (Ἢ.add (hc'.norm.pow 2))
    (λ z _ ↦ by positivity)
  ·intro z _
   by_cases Q:ñ X z=0
   ·rw[Q,Ἇ,Real.log_zero]; exact ĵ (by nlinarith[ċ (ć X z)])
   ·apply ĥ (Ἧ.mpr Q)
    unfold ñ
    refine (Ũ _ _).trans ?_
    rw[Č,ἲ]
 have bd8:-Ñ ‖ñ X c‖ ≤ 2/(X:ℝ)^2:=by
  set x:=‖ć X c‖^2 with Y
  have tp:0 ≤ x:=by positivity
  have G:0<1-x:=by linarith
  have h2:Ñ (1-x) ≤ Ñ ‖ñ X c‖:=ĥ G F
  have h3:=ἠ G
  have h4:-(2*x) ≤ 1-(1-x)⁻¹:=by
   rw[show 1-(1-x)⁻¹=-x/(1-x) by field_simp; ring]
   rw[Ĥ G]; nlinarith
  have:x ≤ 1/(X:ℝ)^2:=hx
  have e:2/(X:ℝ)^2=2*(1/(X:ℝ)^2):=by ring
  linarith
 calc (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},
       (Ï Î ρ:ℝ))*Ñ (R/r)
    ≤  (∑ᶠ u,(ş (ñ X) (Ò c r) u:ℝ))*Ñ (R/r):=
       ą hZ S
  _ ≤ _:=W
  _ ≤ _:=by linarith
lemma 𝓭 (c:ℂ) (R θ:ℝ):(ü c R θ).im=c.im+R*ľ θ:=by
 simp[ü,Complex.exp_ofReal_mul_I_im]
lemma akj (c:ℂ) (R θ:ℝ):(ü c R θ).re=c.re+R*Ő θ:=by
 simp[ü,Complex.exp_ofReal_mul_I_re]
lemma agr {a1 a2 γ η:ℝ} (hη:0 ≤ η) (D:a1 ≤ γ-η) (C:γ+η ≤ a2):
  2*η ≤ ∫ x in a1..a2,(if |γ-x| ≤ η then (1:ℝ) else 0):=by
 have e:(λ x:ℝ ↦ if |γ-x| ≤ η then (1:ℝ) else 0)=
   Ύ (ż (γ-η) (γ+η)) (λ _ ↦ (1:ℝ)):=by
  funext x
  simp only[Ύ,Set.mem_Icc]
  congr 1
  apply propext
  rw[ö]; constructor <;> intro h <;> constructor <;> linarith[h.1,h.2]
 rw[e,ᾟ (by linarith),
  MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
  o5,ύ,ĝ]
 have B:Ἁ (γ-η) (γ+η) ⊆ ż (γ-η) (γ+η) ∩ Ἁ a1 a2:=by
  intro x k; exact ⟨⟨k.1.le,k.2⟩,⟨by linarith[k.1],by linarith[k.2]⟩⟩
 have z:=measure_mono (μ:=Ė) B
 rw[Real.volume_Ioc] at z
 have A:Ė (ż (γ-η) (γ+η) ∩ Ἁ a1 a2)≠⊤:=
  ne_top_of_le_ne_top (by rw[Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
   (measure_mono Set.inter_subset_left)
 have:=(ENNReal.ofReal_le_iff_le_toReal A).mp z
 rw[Measure.real]
 linarith
lemma afl {X:ℕ} (hX:2 ≤ X) {σ η r R a1 a2 Q:ℝ} (hη:0<η) (hr:0<r)
  (ze:r<R) (W:a1 ≤ a2) (N:∀ B∈ż a1 a2,R+2 ≤ |B|)
  (a4j:∀ B∈ż a1 a2,∀ ρ:ℂ,Î ρ=0 → σ ≤ ρ.re → 0<ρ.re → 
   |ρ.im-B| ≤ η → ρ∈Ò (3+B*I) r)
  (hQ:∀ θ:ℝ,∫ B in a1..a2,
   Ñ (1+‖ć X (ü (3+B*I) R θ)‖^2) ≤ Q):
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},
      (Ï Î ρ:ℝ))*(2*η)*Ñ (R/r) ≤ 
   Q+(a2-a1)*(2/(X:ℝ)^2):=by
 have hR:0<R:=hr.trans ze
 have Y:0<Ñ (R/r):=ϑ (by rw[Ά hr]; linarith)
 set Z:={ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}
 have uq:Z.Finite:=by
  apply ((Ü (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,-,tu,adr,ahn⟩
  refine ⟨?_,h0⟩
  rw[á,Ί]
  have h1:ρ.re<1:=by
   by_contra h'; exact ὅ (not_lt.mp h') h0
  have:=Ἣ ρ
  rw[Ċ tu] at this
  have h2:|ρ.im| ≤ |a1|+|a2|:=by
   rw[ö]
   constructor
   ·linarith[𝕲 a1,Ŕ a2]
   ·linarith[ὡ a2,Ŕ a1]
  linarith
 set F:=uq.toFinset
 rw[Ϛ _ uq]
 set D:ℂ → ℝ → ℝ:=λ ρ x ↦ if |ρ.im-x| ≤ η then (1:ℝ) else 0 with H
 set Φ:ℝ → ℝ → ℝ:=λ B θ ↦ Ñ (1+‖ć X (ü (3+B*I) R θ)‖^2)
  with hΦ
 set A:ℝ → ℝ:=λ B ↦ ῖ (λ z ↦ Ñ (1+‖ć X z‖^2))
  (3+B*I) R with hA
 have axt:∀ B∈ż a1 a2,(1:ℂ)∉Ò (3+B*I) R:=by
  intro B V h
  rw[á,Ņ] at h
  have:=ň (1-(3+B*I))
  simp at this
  have:=N B V
  linarith
 have wu:∀ B∈ż a1 a2,
   ∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B ≤ 
    (A B+2/(X:ℝ)^2)/Ñ (R/r):=by
  intro B V
  have hc:=akh hX hr ze (axt B V) (c:=3+B*I) (by simp)
  rw[Ĥ Y]
  refine ī ?_ hc
  apply ą _ Y.le
  have a0o:{ρ:ℂ | Î ρ=0∧ρ∈Ò (3+B*I) r}.Finite:=by
   apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
   rintro ρ ⟨h0,E⟩; exact ⟨E,h0⟩
  rw[Ϛ _ a0o]
  have e:∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B=
    ∑ ρ∈F.filter (λ ρ ↦ |ρ.im-B| ≤ η),(Ï Î ρ:ℝ):=by
   rw[ᾛ]
   refine û rfl (λ ρ _ ↦ ?_)
   simp only[H]; split_ifs <;> simp
  rw[e]
  apply Ŷ
  ·intro ρ E
   simp only[ú,F,Ğ,Z,Ἄ] at E
   rw[Ğ]
   exact ⟨E.1.1,a4j B V ρ E.1.1 E.1.2.1 E.1.2.2.1 E.2⟩
  ·intro _ _ _; positivity
 have arw:∀ ρ:ℂ,Measurable (D ρ):=by
  intro ρ
  apply Measurable.ite _ qt qt
  exact measurableSet_le (by fun_prop) qt
 have P:∀ ρ:ℂ,ø (D ρ) Ė a1 a2:=by
  intro ρ
  refine (𝖅 (c:=(1:ℝ))).mono_fun' (arw ρ).aestronglyMeasurable
   (Ż (λ x ↦ ?_))
  simp only[H]; split_ifs <;> simp
 have acp:è (px Φ) (ż a1 a2 ×ˢ ż 0 (2*π)):=by
  have hcm:â (λ p:ℝ × ℝ ↦ ü (3+p.1*I) R p.2):=by
   unfold ü; fun_prop
  have wd:𝔦 (λ p:ℝ × ℝ ↦ ü (3+p.1*I) R p.2)
    (ż a1 a2 ×ˢ ż 0 (2*π)) ({1}ᶜ:Set ℂ):=by
   intro p hp h
   simp only[rq] at h
   have:=ĸ Complex.im h
   rw[𝓭] at this
   simp at this
   have hs:=sv p.2
   have hs2:=Real.sin_le_one p.2
   have hp1:=N p.1 (Set.mem_prod.mp hp).1
   rcases abs_cases p.1 with ⟨h1,_⟩ | ⟨h1,_⟩ <;> nlinarith
  have hf:=(𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hcm.continuousOn wd
  exact p3 (Ἢ.add (hf.norm.pow 2)) (λ p _ ↦ by positivity)
 have aje:Þ (px Φ)
   ((volume.restrict (Ἁ a1 a2)).prod (volume.restrict (Ἁ 0 (2*π)))):=by
  rw[Measure.prod_restrict, ←  Measure.volume_eq_prod]
  exact (acp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono 𝖟 𝖟)
 have K:∀ B,A B=(2*π)⁻¹*∫ θ in Ἁ 0 (2*π),Φ B θ:=by
  intro B
  simp only[hA,Real.circleAverage_def,ύ]
  rw[ᾟ (by positivity)]
 have att:ø A Ė a1 a2:=by
  rw[m5 W]
  have:=aje.integral_prod_left
  simp only[px] at this
  refine (this.const_mul (2*π)⁻¹).congr (Ż (λ B ↦ ?_))
  simp only; rw[K]
 have bd9:∫ B in a1..a2,A B ≤ Q:=by
  rw[ᾟ W]
  simp_rw[K]
  rw[ov]
  have hsw:=MeasureTheory.integral_integral_swap aje
  rw[hsw]
  have hb:∀ θ,∫ B in Ἁ a1 a2,Φ B θ ≤ Q:=by
   intro θ
   have:=hQ θ
   rwa[ᾟ W] at this
  have h2:∫ θ in Ἁ 0 (2*π),∫ B in Ἁ a1 a2,Φ B θ ≤ 
    ∫ θ in Ἁ 0 (2*π),Q:=by
   apply MeasureTheory.integral_mono_of_nonneg
   ·exact Ż (λ θ ↦ MeasureTheory.setIntegral_nonneg
     measurableSet_Ioc (λ x _ ↦ ĵ
      (by nlinarith[ċ (ć X (ü (3+x*I) R θ))])))
   ·exact integrable_const Q
   ·exact Ż hb
  rw[o5,Real.volume_real_Ioc_of_le (by positivity),Ϻ,
   ύ] at h2
  calc (2*π)⁻¹*∫ θ in Ἁ 0 (2*π),∫ B in Ἁ a1 a2,Φ B θ
     ≤  (2*π)⁻¹*(2*π*Q):=î h2 (by positivity)
   _=Q:=by field_simp
 have axw:∑ ρ∈F,(Ï Î ρ:ℝ)*(2*η) ≤ 
   ∫ B in a1..a2,∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B:=by
  rw[intervalIntegral.integral_finsetSum (λ ρ _ ↦ (P ρ).const_mul _)]
  refine đ (λ ρ E ↦ ?_)
  rw[ὥ]
  apply î _ (by positivity)
  simp only[F,Ğ,Z,Ἄ] at E
  exact agr hη.le (by linarith[E.2.2.2.1]) (by linarith[E.2.2.2.2])
 have aus:ø
   (λ B ↦ ∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B) Ė a1 a2:=by
  have:=IntervalIntegrable.sum (μ:=Ė) (a:=a1) (b:=a2) F
   (λ ρ _ ↦ (P ρ).const_mul (Ï Î ρ:ℝ))
  refine this.congr ?_
  exact λ x _ ↦ by simp[pz]
 have L:∫ B in a1..a2,∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B ≤ 
   ∫ B in a1..a2,(A B+2/(X:ℝ)^2)/Ñ (R/r):=by
  apply ᾼ W aus
  ·exact (att.add 𝖅).div_const _
  ·exact wu
 have G:∫ B in a1..a2,(A B+2/(X:ℝ)^2)/Ñ (R/r)=
   ((∫ B in a1..a2,A B)+(a2-a1)*(2/(X:ℝ)^2))/Ñ (R/r):=by
  rw[pk,pl att 𝖅,
   intervalIntegral.integral_const,ύ]
 rw[G] at L
 have J:(∑ ρ∈F,(Ï Î ρ:ℝ))*(2*η)=
   ∑ ρ∈F,(Ï Î ρ:ℝ)*(2*η):=Ἱ _ _ _
 rw[J]
 have h3:=axw.trans L
 rw[Ĥ Y] at h3
 linarith
end É
namespace Ê
open Complex Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Real Interval
noncomputable def Ń (v:ℝ):ℝ:=(v^2-v)/2
lemma 𝓱 {v:ℝ} (g:0 ≤ v) (j:v ≤ 1):|Ń v| ≤ 1/8:=by
 unfold Ń; rw[ö]; constructor <;> nlinarith[ĩ (v-1/2)]
lemma y0 (u:ℝ):|Ń (Ὀ u)| ≤ 1/8:=
 𝓱 (Int.fract_nonneg u) (Int.fract_lt_one u).le
lemma 𝓢 {n:ℕ} {u:ℝ} (k:u∈Icc (n:ℝ) (n+1)):
  Ń (Ὀ u)=Ń (u-n):=by
 rcases ῧ k.2 with h | h
 ·have:Ὀ u=0:=by
   rw[h,show ((n:ℝ)+1)=((n+1:ℕ):ℝ) by push_cast; ring]
   exact Int.fract_natCast _
  rw[this,h]; unfold Ń; ring
 ·have j:⌊u⌋=(n:ℤ):=by
   rw[Int.floor_eq_iff]; push_cast; exact ⟨k.1,h⟩
  rw[Ὀ,j]; push_cast; rfl
noncomputable def ἤ (u:ℝ):ℂ:=Ύ (Ioi 1) (λ u ↦ ((Ń (Ὀ u):ℝ):ℂ)) u
noncomputable def ἅ (s:ℂ):ℂ:=mellin ἤ (-s-1)
noncomputable def ἒ (s:ℂ) (u:ℝ):ℂ:=(u:ℂ)^(-s-2)*((Ń (Ὀ u):ℝ):ℂ)
lemma wq:Measurable λ u:ℝ ↦ ((Ń (Ὀ u):ℝ):ℂ):=by
 apply Complex.measurable_ofReal.comp
 unfold Ń
 have:=(measurable_fract (R:=ℝ))
 fun_prop
lemma ᾖ (s:ℂ) {u:ℝ} (j:0<u):‖ἒ s u‖ ≤ 1/8*u^(-s.re-2):=by
 unfold ἒ
 rw[ĉ,ῠ j,Ĺ,Ě]
 have:=y0 u
 have c:0 ≤ u^(-s-2).re:=by positivity
 simp only[sub_re,neg_re,re_ofNat] at c ⊢
 nlinarith
lemma yj {s:ℂ} (hσ:-1<s.re):IntegrableOn (ἒ s) (Ioi 1):=by
 have hint:IntegrableOn (λ u:ℝ ↦ 1/8*u^(-s.re-2)) (Ioi 1):=
  (rd (by linarith) 𝕹).const_mul _
 refine hint.mono' ?_ ?_
 ·have hc:è (λ u:ℝ ↦ (u:ℂ)^(-s-2)) (Ioi 1):=by
   intro u k
   apply 𝕰
   exact Ĕ u (-s-2) (Or.inr (by linarith[mem_Ioi.mp k]))
  exact (hc.aestronglyMeasurable ῡ).mul
   wq.aestronglyMeasurable
 ·refine (ae_restrict_iff' ῡ).mpr (Û λ u k ↦ ?_)
  exact ᾖ s (by linarith[mem_Ioi.mp k])
lemma ᾑ (s:ℂ):ἅ s=∫ u in Ioi 1,ἒ s u:=by
 unfold ἅ mellin ἤ ἒ
 have e:∀ t:ℝ,(t:ℂ)^(-s-1-1)•Ύ (Ioi 1)
   (λ u ↦ ((Ń (Ὀ u):ℝ):ℂ)) t=
   Ύ (Ioi 1) (λ u:ℝ ↦ (u:ℂ)^(-s-2)*((Ń (Ὀ u):ℝ):ℂ)) t:=by
  intro t
  by_cases j:t∈Ioi 1
  ·rw[nn j,nn j,ύ]
   congr 2; ring
  ·rw[𝔲 j,𝔲 j,smul_zero]
 simp_rw[e]
 rw[setIntegral_indicator ῡ,Ioi_inter_Ioi,
  show ((0:ℝ) ⊔ 1)=1 by norm_num]
lemma 𝓜 {s:ℂ} (hσ:-1<s.re):‖ἅ s‖ ≤ 1/(8*(s.re+1)):=by
 rw[ᾑ]
 calc ‖∫ u in Ioi 1,ἒ s u‖ ≤ ∫ u in Ioi (1:ℝ),1/8*u^(-s.re-2):=by
       apply MeasureTheory.norm_integral_le_of_norm_le
       ·exact (rd (by linarith) 𝕹).const_mul _
       ·refine (ae_restrict_iff' ῡ).mpr (Û λ u j ↦ ?_)
        exact ᾖ s (by linarith[mem_Ioi.mp j])
  _ = 1/(8*(s.re+1)):=by
      rw[ov,integral_Ioi_rpow_of_lt (by linarith) 𝕹,oi]
      have:-s.re-2+1=-(s.re+1):=by ring
      rw[this]
      field_simp
lemma 𝖖 (c:ℂ) {u:ℝ} (b:0<u):
  ÿ (λ y:ℝ ↦ (y:ℂ)^c) (c*(u:ℂ)^(c-1)) u:=
 ((Complex.hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr b)).hasDerivAt).comp_ofReal
lemma zy {s:ℂ} (M:s≠1) {a:ℝ} (P:0<a):
  s*(s+1)*∫ u in a..(a+1),(u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ)=
   -((a:ℂ)^(-s)+((a:ℂ)+1)^(-s))/2+
    (((a:ℂ)+1)^(1-s)-(a:ℂ)^(1-s))/(1-s):=by
 have Q:(1:ℂ)-s≠0:=İ.mpr (ᾆ M)
 set G:ℝ → ℂ:=λ u ↦ -s*((Ń (u-a):ℝ):ℂ)*(u:ℂ)^(-s-1)
     - (((u-a-1/2:ℝ)):ℂ)*(u:ℂ)^(-s)+(u:ℂ)^(1-s)/(1-s) with N
 have F:∀ u∈[[a,a+1]],ÿ G
   (s*(s+1)*((u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ))) u:=by
  intro u B
  rw[Ā (by linarith)] at B
  have j:0<u:=by linarith[B.1]
  have H:ÿ (λ y:ℝ ↦ ((Ń (y-a):ℝ):ℂ)) (((u-a-1/2:ℝ)):ℂ) u:=by
   have:ÿ (λ y:ℝ ↦ Ń (y-a)) (u-a-1/2) u:=by
    unfold Ń
    have C:=((𝔮 u).sub_const a)
    have h2:=(C.pow 2).sub C
    have h3:=h2.div_const 2
    refine (show ÿ (λ y:ℝ ↦ ((y-a)^2-(y-a))/2) _ u from h3).congr_deriv ?_
    first | (norm_num[id]; done) | (norm_num[id]; ring)
   exact this.ofReal_comp
  have ara:ÿ (λ y:ℝ ↦ (((y-a-1/2:ℝ)):ℂ)) 1 u:=by
   have:=(((𝔮 u).sub_const a).sub_const (1/2)).ofReal_comp
   simpa using this
  have C:=𝖖 (-s-1) j
  have h2:=𝖖 (-s) j
  have h3:=𝖖 (1-s) j
  have D:=(((H.const_mul (-s)).mul C).sub (ara.mul h2)).add (h3.div_const (1-s))
  refine (show ÿ G _ u from D).congr_deriv ?_
  rw[show -s-1-1=-s-2 by ring,show (1-s-1:ℂ)=-s by ring]
  have K:(u:ℂ)^(-s-1)=(u:ℂ)^(-s-2)*(u:ℂ):=by
   rw[show -s-1=(-s-2)+1 by ring,cpow_add _ _ (by exact_mod_cast j.ne'),cpow_one]
  have E:(u:ℂ)^(-s)=(u:ℂ)^(-s-2)*(u:ℂ)^2:=by
   rw[show (u:ℂ)^2=(u:ℂ)^(2:ℂ) by norm_cast, ←  cpow_add _ _ (by exact_mod_cast j.ne')]
   ring_nf
  rw[K,E]
  unfold Ń
  push_cast
  field_simp
  ring
 have q:ø
   (λ u:ℝ ↦ s*(s+1)*((u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ))) Ė a (a+1):=by
  apply ᾦ
  intro u B
  rw[Ā (by linarith)] at B
  have j:0<u:=by linarith[B.1]
  apply 𝕰
  apply p4 continuousAt_const
  apply p4
  ·exact Ĕ u (-s-2) (Or.inr j.ne')
  ·unfold Ń; fun_prop
 rw[ ←  ὥ,Ą F q]
 simp only[N]
 have L:Ń (a-a)=0:=by unfold Ń; ring
 have J:Ń (a+1-a)=0:=by unfold Ń; ring
 rw[L,J]
 push_cast
 ring
lemma yr {s:ℂ} (C:s≠1) (hσ:-1<s.re) (N:ℕ):
  s*(s+1)*∫ u in (1:ℝ)..(N+1),ἒ s u=
   -(∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s)+(1+((N:ℂ)+1)^(-s))/2+
    (((N:ℂ)+1)^(1-s)-1)/(1-s):=by
 have H:(1:ℂ)-s≠0:=İ.mpr (ᾆ C)
 induction N with
 | zero=>simp
 | succ N ih=>
  have k:∀ a b:ℝ,1 ≤ a → a ≤ b → ø (ἒ s) Ė a b:=by
   intro a b G B
   rw[m5 B]
   exact (yj hσ).mono_set (λ u q ↦ by
    simp only[mem_Ioi]; linarith[q.1])
  have F:(0:ℝ) ≤ N:=Ĝ N
  rw[ ←  gz (b:=(N:ℝ)+1)
   (k 1 _ ì (by linarith)) (k _ _ (by linarith) (by push_cast; linarith))]
  have A:∫ u in ((N:ℝ)+1)..(((N+1:ℕ):ℝ)+1),ἒ s u=
    ∫ u in ((N:ℝ)+1)..((N:ℝ)+1+1),
     (u:ℂ)^(-s-2)*((Ń (u-((N:ℝ)+1)):ℝ):ℂ):=by
   push_cast
   apply 𝕷
   intro u q
   rw[Ā (by linarith)] at q
   unfold ἒ
   have:=𝓢 (n:=N+1) (u:=u) (by push_cast; exact q)
   push_cast at this
   rw[this]
  rw[Ᾱ,ih,A,zy C (by linarith)]
  rw[ἱ (λ n:ℕ ↦ 1/((n:ℂ)+1)^s) (N+1)]
  push_cast
  have D:((N:ℂ)+1+1)^(-s)=1/((N:ℂ)+1+1)^s:=by
   rw[cpow_neg,ώ]
  have E:((N:ℂ)+1)^(-s)=1/((N:ℂ)+1)^s:=by
   rw[cpow_neg,ώ]
  rw[D,E]
  ring
lemma vf {w:ℂ} (k:w.re<0):
  ď (λ N:ℕ ↦ ((N:ℂ)+1)^w) Ć (𝓝 0):=by
 rw[o9]
 have e:∀ N:ℕ,‖((N:ℂ)+1)^w‖=((N:ℝ)+1)^w.re:=by
  intro N
  have:=ó (Nat.succ_pos N) w
  push_cast at this; exact this
 simp_rw[e]
 have j:ď (λ N:ℕ ↦ (N:ℝ)+1) Ć Ć:=
  tendsto_atTop_add_const_right _ 1 l6
 have:=(s3 (y:=-w.re) (by linarith)).comp j
 refine this.congr (λ N ↦ ?_)
 simp only[Ᾰ,neg_neg]
lemma yk {s:ℂ} (hσ:1<s.re):
  Î s=1/(s-1)+1/2-s*(s+1)*ἅ s:=by
 have D:s≠1:=by intro h; rw[h] at hσ; simp at hσ
 have G:(1:ℂ)-s≠0:=İ.mpr (ᾆ D)
 have hI:ď (λ N:ℕ ↦ s*(s+1)*∫ u in (1:ℝ)..(N+1),ἒ s u) Ć
   (𝓝 (s*(s+1)*ἅ s)):=by
  rw[ᾑ]
  apply Tendsto.const_mul
  exact intervalIntegral_tendsto_integral_Ioi 1 (yj (by linarith))
   (tendsto_atTop_add_const_right _ 1 l6)
 have hS:ď (λ N:ℕ ↦ ∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  rw[og hσ]
  have hsum:ä λ n:ℕ ↦ 1/((n:ℂ)+1)^s:=by
   have:=(ά 1).mpr (j7.mpr hσ)
   simpa using this
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 have hA:=vf (w:=-s) (by simp; linarith)
 have hB:=vf (w:=1-s) (by simp; linarith)
 have F:ď (λ N:ℕ ↦ -(∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s)+
   (1+((N:ℂ)+1)^(-s))/2+(((N:ℂ)+1)^(1-s)-1)/(1-s)) Ć
   (𝓝 (-Î s+(1+0)/2+(0-1)/(1-s))):=
  ((hS.neg.add ((hA.const_add 1).div_const 2)).add ((hB.sub_const 1).div_const (1-s)))
 have C:=ub (hI.congr (λ N ↦ yr D (by linarith) N)) F
 have:(0-1)/(1-s)=1/(s-1):=by
  rw[zero_sub,ᾧ, ←  𝖇,neg_sub]
 rw[this] at C
 linear_combination C
lemma ᾌ (u:ℝ):‖ἤ u‖ ≤ 1/8:=by
 unfold ἤ
 by_cases h:u∈Ioi 1
 ·rw[nn h,Ĺ,Ě]; exact y0 u
 ·rw[𝔲 h,Ἇ]; norm_num
lemma 𝓖:Measurable ἤ:=wq.indicator ῡ
lemma x3 {s:ℂ} (hσ:-1<s.re):ë ℂ ἅ s:=by
 have j:LocallyIntegrableOn ἤ (Ioi 0):=by
  apply LocallyIntegrable.locallyIntegrableOn
  apply (locallyIntegrable_const (((1/8:ℝ)):ℂ)).mono 𝓖.aestronglyMeasurable
  refine Û (λ u ↦ ?_)
  rw[Ĺ,Ě,Ċ (by norm_num)]
  exact ᾌ u
 have q:ἤ =O[Ć] (λ u:ℝ ↦ u^(-(0:ℝ))):=by
  apply IsBigO.of_bound (1/8)
  refine Û (λ u ↦ ?_)
  simp only[𝕶,Real.rpow_zero,Č,ĝ]
  exact ᾌ u
 have k:ἤ =O[𝓝[>] 0] (λ u:ℝ ↦ u^(-(-s.re-2))):=by
  apply IsBigO.of_bound 0
  have:∀ᶠ u in 𝓝[>] (0:ℝ),u<1:=nhdsWithin_le_nhds (Iio_mem_nhds 𝕹)
  filter_upwards[this] with u D
  unfold ἤ
  rw[𝔲 (by simp; linarith)]
  simp
 have C:=mellin_differentiableAt_of_isBigO_rpow j q (s:=-s-1) (by simp; linarith)
  k (by simp)
 show ë ℂ (λ s ↦ mellin ἤ (-s-1)) s
 exact C.comp (f:=λ s:ℂ ↦ -s-1) s (by fun_prop)
noncomputable def Κ (s:ℂ):ℂ:=1+(s-1)/2-(s-1)*s*(s+1)*ἅ s
lemma x4 {s:ℂ} (hσ:-1<s.re):Ð s=Κ s:=by
 set U:Set ℂ:={s:ℂ | -1<s.re} with B
 have F:IsOpen U:=ᾂ Χ ό
 have y7:Convex ℝ U:=s4 (-1)
 have h1:õ ℂ Ð U:=
  (Ξ.differentiableOn).analyticOnNhd F
 have G:õ ℂ Κ U:=by
  apply pe _ F
  intro z ñ
  have H:=x3 (s:=z) ñ
  apply ὼ
  unfold Κ
  fun_prop
 have j:Ð =ᶠ[𝓝 2] Κ:=by
  have:∀ᶠ z in 𝓝 (2:ℂ),1<z.re:=
   (ᾂ Χ ό).mem_nhds (by norm_num)
  filter_upwards[this] with z ñ
  have D:z≠1:=by intro h; rw[h] at ñ; simp at ñ
  have A:z-1≠0:=İ.mpr D
  have h:=yk ñ
  rw[mg D] at h
  calc Ð z=(z-1)*((z-1)⁻¹*Ð z):=by
        rw[ ←  ϋ,mul_inv_cancel₀ A,Œ]
   _=(z-1)*(1/(z-1)+1/2-z*(z+1)*ἅ z):=by rw[h]
   _=Κ z:=by unfold Κ; field_simp
 exact h1.eqOn_of_preconnected_of_eventuallyEq G y7.isPreconnected
  (by norm_num[B]) j hσ
lemma 𝓰 {s:ℂ} (hσ:-1<s.re) (c:s≠1):
  Î s=1/(s-1)+1/2-s*(s+1)*ἅ s:=by
 have j:s-1≠0:=İ.mpr c
 rw[mg c,x4 hσ]
 unfold Κ
 field_simp
lemma Ώ {s:ℂ} (hσ:-1<s.re) (d:s≠1):
  ‖Î s‖ ≤ 1/‖s-1‖+1/2+‖s‖*‖s+1‖/(8*(s.re+1)):=by
 rw[𝓰 hσ d]
 have k:=𝓜 hσ
 calc ‖1/(s-1)+1/2-s*(s+1)*ἅ s‖
    ≤  ‖1/(s-1)‖+‖(1/2:ℂ)‖+‖s*(s+1)*ἅ s‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ 1/‖s-1‖+1/2+‖s‖*‖s+1‖/(8*(s.re+1)):=by
      rw[ź,Č,ĉ,ĉ]
      have:‖(1/2:ℂ)‖=1/2:=by simp
      rw[this]
      have j:0 ≤ ‖s‖*‖s+1‖:=by positivity
      calc 1/‖s-1‖+1/2+‖s‖*‖s+1‖*‖ἅ s‖
         ≤  1/‖s-1‖+1/2+‖s‖*‖s+1‖*(1/(8*(s.re+1))):=by gcongr
       _=_:=by ring
lemma 𝖙 {s:ℂ} (P:-9/10 ≤ s.re) (H:s.re ≤ 4) (B:1 ≤ |s.im|):
  ‖Î s‖ ≤ 40*s.im^2:=by
 have C:s≠1:=by intro h; rw[h] at B; simp at B; linarith
 have N:=Ώ (by linarith) C
 have L:|s.im| ≤ ‖s-1‖:=by
  have:=ň (s-1); simpa using this
 have k:‖s‖ ≤ 5*|s.im|:=by
  have:=Ἣ s
  have:|s.re| ≤ 4:=abs_le.mpr ⟨by linarith,H⟩
  linarith
 have f:‖s+1‖ ≤ 6*|s.im|:=by
  have j:=Ἣ (s+1)
  have K:|(s+1).re| ≤ 5:=by simp; rw[ö]; constructor <;> linarith
  have E:(s+1).im=s.im:=by simp
  rw[E] at j
  linarith
 have G:1/‖s-1‖ ≤ 1:=by
  rw[ō (by linarith)]; linarith
 have q:s.im^2=|s.im|^2:=(é _).symm
 have J:‖s‖*‖s+1‖ ≤ 30*s.im^2:=by
  rw[q]
  have:=Ď k f (ċ _) (by positivity)
  nlinarith
 have O:(8:ℝ)/10 ≤ 8*(s.re+1):=by linarith
 have D:‖s‖*‖s+1‖/(8*(s.re+1)) ≤ 38*s.im^2:=by
  rw[ĕ (by linarith)]
  have:0 ≤ s.im^2:=ĩ _
  nlinarith
 have:1 ≤ s.im^2:=by rw[q]; nlinarith
 linarith
open scoped ArithmeticFunction.Moebius
open Metric
abbrev ux:=@Å.ux
lemma ᾕ {s:ℂ} (E:3/2 ≤ s.re):1/3 ≤ ‖Î s‖:=by
 have A:1<s.re:=by linarith
 have g:=qj A
 rw[rn A] at g
 have k:ä λ n:ℕ ↦ ‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr A)
 have B:∀ n:ℕ,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+1/2:ℝ)):=by
  intro n
  rw[r4]
  split_ifs with z
  ·positivity
  ·have D:(1:ℝ) ≤ n:=by exact_mod_cast Ὺ.mpr z
   have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast 𝔧
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^s.re:=
         ř hμ (by positivity)
    _=(n:ℝ)^(-s.re):=by rw[Ἶ (by linarith),ώ]
    _ ≤ (n:ℝ)^(-(1+1/2:ℝ)):=ĺ D (by linarith)
 have G:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ 3:=by
  calc ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ ∑' n,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=ᾡ k
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+1/2:ℝ)):=
       𝕱 B k (ᾤ.mpr (by norm_num))
   _ ≤ 1+1/(1/2):=
       lh (λ n ↦ by positivity) (ux (by norm_num))
   _=3:=by norm_num
 have z:=ĸ norm g
 rw[ĉ,Č] at z
 by_contra C
 push Not at C
 have F:0 ≤ ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=ċ _
 nlinarith[ċ (Î s)]
lemma 𝖏 {ρ:ℂ} (b:ρ≠1):AnalyticAt ℂ Î ρ:=
 s5 ρ b
export Ç (ŕ)
lemma Ό {ρ:ℂ} (j:ρ≠1):
  Õ Ð ρ=Õ Î ρ:=by
 have k:Ð =ᶠ[𝓝 ρ] (λ s ↦ s-1)*Î:=by
  filter_upwards[ᾁ.mem_nhds j] with s z
  exact ŕ z
 rw[analyticOrderAt_congr k,o0 (by fun_prop) (𝖏 j)]
 have q:Õ (λ s:ℂ ↦ s-1) ρ=0:=
  ώ.mpr (Or.inr (İ.mpr j))
 rw[q,ϟ]
lemma vv {U:Set ℂ} {ρ:ℂ} (x:ρ≠1) (B:ρ∈U):
  ş Ð U ρ=(Ï Î ρ:ℤ):=by
 have hA:AnalyticAt ℂ Ð ρ:=Ξ.analyticAt ρ
 have j:MeromorphicOn Ð U:=
  λ z _ ↦ (Ξ.analyticAt z).meromorphicAt
 rw[qh j B,hA.meromorphicOrderAt_eq,Ό x]
 unfold Ï
 generalize Õ Î ρ=k
 induction k using 𝖀 <;> simp
lemma 𝓓 {t:ℝ} (H:4 ≤ |t|):
  ((∑ᶠ u,ş Ð (Ò ((3/2:ℂ)+t *I) (11/5)) u:ℤ)
   : ℝ) ≤ 12*Ñ (1800*t^2):=by
 set k:ℂ:=(3/2:ℂ)+t *I with E
 have K:k.re=3/2:=by simp[E]
 have P:k.im=t:=by simp[E]
 have F:0< |t|:=by linarith
 have U:k≠1:=by intro h; have:=ĸ im h; simp[E] at this; rw[this] at H; simp at H; linarith
 have O:|t|/3 ≤ ‖Ð k‖:=by
  rw[ŕ U,ĉ]
  have Y:|t| ≤ ‖k-1‖:=by
   have:=ň (k-1); simpa [P] using this
  have W:=ᾕ (s:=k) (by rw[K])
  calc |t|/3=|t| *(1/3):=by ring
   _ ≤ ‖k-1‖*‖Î k‖:=Ď Y W (by norm_num) (ċ _)
 have X:Ð k≠0:=by
  intro h; rw[h,Ἇ] at O; linarith
 have C:∀ z∈sphere k |(12/5:ℝ)|,‖Ð z‖ ≤ 600*|t|^3:=by
  intro z ñ
  rw[mem_sphere,Ċ (by norm_num),Ņ] at ñ
  have tu:|z.re-3/2| ≤ 12/5:=by
   have:=ϡ (z-k); simp[E] at this; rw[ñ] at this; exact this
  have um:|z.im-t| ≤ 12/5:=by
   have:=ň (z-k); simp[E] at this; rw[ñ] at this; exact this
  have a4q:=abs_le.mp tu
  have D:|t|-12/5 ≤ |z.im|:=by
   have:=ἕ t z.im; rw[ὂ] at this; linarith
  have G:|z.im| ≤ |t|+12/5:=by
   have:=ἕ z.im t; linarith
  have Z:z≠1:=by
   intro h; rw[h] at D; simp at D; linarith
  rw[ŕ Z,ĉ]
  have L:=𝖙 (s:=z) (by linarith) (by linarith) (by linarith)
  have T:‖z-1‖ ≤ |t|+53/10:=by
   have:=Ἣ (z-1)
   have Y:|(z-1).re| ≤ 29/10:=by simp; rw[ö]; constructor <;> linarith
   have W:(z-1).im=z.im:=by simp
   rw[W] at this; linarith
  have zr:z.im^2 ≤ (|t|+12/5)^2:=by
   rw[ ←  é]; exact Ĉ (Ŕ _) G 2
  have hA:|t|+53/10 ≤ 12/5*|t|:=by linarith
  have hB:|t|+12/5 ≤ 12/5*|t|:=by linarith
  calc ‖z-1‖*‖Î z‖ ≤ (12/5*|t|)*(40*(12/5*|t|)^2):=by
        apply Ď (T.trans hA) _ (ċ _) (by positivity)
        calc ‖Î z‖ ≤ 40*z.im^2:=L
         _ ≤ 40*(12/5*|t|)^2:=by
             have:=Ĉ (by positivity) hB 2
             nlinarith
   _ ≤ 600*|t|^3:=by nlinarith[Ķ F 3]
 have w6:(1:ℝ) ≤ 600*|t|^3:=by
  have:(64:ℝ) ≤ |t|^3:=by
   have:=Ĉ (by norm_num) H 3; norm_num at this; linarith
  linarith
 have J:=p8 (c:=k) (r:=11/5) (R:=12/5)
  (M:=600*|t|^3) (by norm_num) (by norm_num) w6
  (λ z _ ↦ Ξ.analyticAt z) X C
 rw[Ċ (by norm_num:(0:ℝ)<11/5)] at J
 refine J.trans ?_
 have V:0<‖Ð k‖:=Ἧ.mpr X
 have Q:Ñ (600*|t|^3/‖Ð k‖) ≤ Ñ (1800*t^2):=by
  apply ĥ (by positivity)
  rw[ĕ V, ←  é t]
  nlinarith[Ķ F 2]
 have N:1/12 ≤ Ñ (12/5/(11/5)):=by
  have:=ἠ (show (0:ℝ)<12/5/(11/5) by norm_num)
  norm_num at this ⊢; linarith
 have S:0 ≤ Ñ (1800*t^2):=ĵ (by nlinarith[é t,Ķ F 2])
 calc Ñ (600*|t|^3/‖Ð k‖)/Ñ (12/5/(11/5))
    ≤  Ñ (1800*t^2)/Ñ (12/5/(11/5)):=
       ř Q (by linarith)
  _ ≤ Ñ (1800*t^2)/(1/12):=
      Ş S (by norm_num) N
  _=12*Ñ (1800*t^2):=by ring
lemma 𝖓 {t:ℝ} (K:4 ≤ |t|):
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)},
   (Ï Î ρ:ℝ) ≤ 12*Ñ (1800*t^2):=by
 set B:=Ò ((3/2:ℂ)+t *I) (11/5) with H
 have j:(1:ℂ)∉B:=by
  intro h
  rw[H,Ἑ,Ņ] at h
  have:=ň (1-((3/2:ℂ)+t *I))
  simp at this; linarith
 have A:{ρ:ℂ | Î ρ=0∧ρ∈B}.Finite:=by
  apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,s8⟩
  exact ⟨s8,h0⟩
 rw[Ϛ _ A]
 have G:𝔯 (ş Ð B) ⊆ ↑A.toFinset:=by
  intro u z
  have g:u∈B:=(ş Ð B).supportWithinDomain z
  have E:u≠1:=λ h ↦ j (h ▸ g)
  rw[ŉ,Ğ]
  refine ⟨?_,g⟩
  by_contra ñ
  apply z
  rw[vv E g]
  have:Õ Î u=0:=
   ώ.mpr (Or.inr ñ)
  simp[Ï,this]
 have J:=𝓓 K
 rw[k7 _ G] at J
 push_cast at J
 refine ī (ϐ ?_) J
 apply û rfl
 intro ρ s8
 rw[Ğ] at s8
 have L:ρ≠1:=λ h ↦ j (h ▸ s8.2)
 rw[vv L s8.2]
 push_cast; rfl
end Ê
namespace É
open Complex Finset Metric MeasureTheory
open scoped Real
noncomputable def Ĭ (X:ℕ) (Y:ℝ) (s:ℂ):ℂ:=
 (Ð s*ł X s-(s-1))/(s+1)*cexp (s^2/(Y:ℂ)^2)
lemma ᾉ {X:ℕ} {Y:ℝ} {s:ℂ} (j:s≠1):
  Ĭ X Y s=(s-1)/(s+1)*ć X s*cexp (s^2/(Y:ℂ)^2):=by
 unfold Ĭ ć
 rw[Ê.ŕ j]
 ring
lemma 𝖑 (X:ℕ) (Y:ℝ) {s:ℂ} (k:-1<s.re):
  ë ℂ (Ĭ X Y) s:=by
 have f:s+1≠0:=by
  intro h; have:=ĸ Ἲ h; simp at this; linarith
 have h1:ë ℂ (λ s ↦ Ð s*ł X s-(s-1)) s:=
  ((Ξ s).mul (𝖌 X s)).sub
   (ū.sub_const 1)
 have g:ë ℂ (λ s:ℂ ↦ s+1) s:=ū.add_const 1
 have j:ë ℂ (λ s:ℂ ↦ cexp (s^2/(Y:ℂ)^2)) s:=
  ((ū.pow 2).div_const _).cexp
 exact (h1.div g f).mul j
lemma 𝖚 (Y:ℝ) (s:ℂ):
  ‖cexp (s^2/(Y:ℂ)^2)‖=Ù ((s.re^2-s.im^2)/Y^2):=by
 rw[p5]
 congr 1
 have:s^2/(Y:ℂ)^2=s^2*((1/Y^2:ℝ):ℂ):=by push_cast; ring
 rw[this,Complex.mul_re,o8,Complex.ofReal_im,ê,Ϻ]
 simp[sq]
 ring
lemma 𝖘 {s:ℂ} (j:0 ≤ s.re):‖s-1‖ ≤ ‖s+1‖:=by
 have f:‖s-1‖^2=(s.re-1)^2+s.im^2:=by
  rw[ ←  𝔶,Ή]; simp; ring
 have d:‖s+1‖^2=(s.re+1)^2+s.im^2:=by
  rw[ ←  𝔶,Ή]; simp; ring
 have:‖s-1‖^2 ≤ ‖s+1‖^2:=by rw[f,d]; nlinarith
 exact (ὄ (ċ _) (ċ _) (by norm_num)).mp this
lemma 𝓚 {X:ℕ} {s:ℂ} (k:0 ≤ s.re):‖ł X s‖ ≤ X:=by
 unfold ł
 refine (ŀ _ _).trans ?_
 have:∀ d∈Icc 1 X,‖((Ἤ d:ℤ):ℂ)/(d:ℂ)^s‖ ≤ 1:=by
  intro d j
  rw[ē] at j
  rw[ź,ó (by omega),𝕼]
  have z:(1:ℝ) ≤ (d:ℝ)^s.re:=Ἠ (by exact_mod_cast j.1) k
  have q:|((Ἤ d:ℤ):ℝ)| ≤ 1:=by
   exact_mod_cast 𝔧
  rw[ō (by linarith)]; linarith
 refine (đ this).trans ?_
 simp
lemma ah1 {X:ℕ} {Y:ℝ} {s:ℂ} (q:0 ≤ s.re) (A:s.re ≤ 4)
  (k:1 ≤ |s.im|):
  ‖Ĭ X Y s‖ ≤ (40*X*s.im^2+1)*Ù ((s.re^2-s.im^2)/Y^2):=by
 have x:s≠1:=by intro h; rw[h] at k; simp at k; linarith
 have z:0<‖s+1‖:=Ἧ.mpr (by
  intro h; have:=ĸ Ἲ h; simp at this; linarith)
 unfold Ĭ
 rw[ĉ,𝖚,ź]
 gcongr
 rw[ĕ z]
 rw[Ê.ŕ x]
 have ñ:=Ê.𝖙 (s:=s) (by linarith) A k
 have C:=𝓚 (X:=X) q
 have B:=𝖘 q
 calc ‖(s-1)*Î s*ł X s-(s-1)‖
    ≤  ‖s-1‖*‖Î s‖*‖ł X s‖+‖s-1‖:=by
       refine (Ũ _ _).trans ?_; rw[ĉ,ĉ]
  _ ≤ ‖s-1‖*(40*s.im^2)*X+‖s-1‖:=by gcongr
  _=(40*X*s.im^2+1)*‖s-1‖:=by ring
  _ ≤ (40*X*s.im^2+1)*‖s+1‖:=by gcongr
lemma y2 (X:ℕ) {Y:ℝ} (hY:1 ≤ Y):
  ∃ K:ℝ,0 ≤ K∧∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → 
   ‖Ĭ X Y s‖^2 ≤ K*Ù (-(s.im^2/Y^2)):=by
 have U:0<Y:=by linarith
 set G:Set ℂ:=(ż (1/4:ℝ) 2) ×ℂ (ż (-1:ℝ) 1) with hKc
 have a4r:IsCompact G:=isCompact_Icc.reProdIm isCompact_Icc
 have V:è (Ĭ X Y) G:=by
  intro z ñ
  have:z.re∈ż (1/4:ℝ) 2:=(r9.mp ñ).1
  exact (𝖑 X Y (by linarith[this.1])).continuousAt.continuousWithinAt
 obtain ⟨j,Q⟩:=a4r.exists_bound_of_continuousOn V
 set B:ℝ:=(40*X+1)*Ù (4/Y^2) with hB
 refine ⟨max (j^2*Ù 1) (B^2*(2*Y^4+1)*2),le_max_of_le_left (by positivity),
  λ s h1 h2 ↦ ?_⟩
 rcases ų (|s.im|) 1 with J | J
 ·have H:s∈G:=r9.mpr ⟨⟨h1,h2⟩,abs_le.mp J⟩
  have k:=Q s H
  have bea:0 ≤ j:=(ċ _).trans k
  have xm:Ù (-1) ≤ Ù (-(s.im^2/Y^2)):=by
   apply Ŏ.mpr
   have:s.im^2 ≤ 1:=by rw[ ←  é]; nlinarith[Ŕ s.im]
   have:s.im^2/Y^2 ≤ 1:=by
    rw[ō (by positivity)]; nlinarith
   linarith
  calc ‖Ĭ X Y s‖^2 ≤ j^2:=Ĉ (ċ _) k 2
   _=j^2*Ù 1*Ù (-1):=by rw[ϋ, ←  Į]; simp
   _ ≤ j^2*Ù 1*Ù (-(s.im^2/Y^2)):=by gcongr
   _ ≤ _:=by gcongr; exact ğ _ _
 ·have k:=ah1 (X:=X) (Y:=Y) (by linarith) (by linarith) J.le
  set t:=s.im
  have Z:1 ≤ t^2:=by rw[ ←  é]; nlinarith
  have hE:Ù ((s.re^2-t^2)/Y^2) ≤ 
    Ù (4/Y^2)*Ù (-(t^2/Y^2)):=by
   rw[ ←  Į]; apply Ŏ.mpr
   have:s.re^2 ≤ 4:=by nlinarith
   rw[show 4/Y^2+-(t^2/Y^2)=(4-t^2)/Y^2 by ring]
   gcongr
  have hX:(40*X*t^2+1) ≤ (40*X+1)*t^2:=by nlinarith[Ĝ (α:=ℝ) X]
  have hF:‖Ĭ X Y s‖ ≤ B*(t^2*Ù (-(t^2/Y^2))):=by
   calc ‖Ĭ X Y s‖ ≤ (40*X*t^2+1)*Ù ((s.re^2-t^2)/Y^2):=k
    _ ≤ ((40*X+1)*t^2)*(Ù (4/Y^2)*Ù (-(t^2/Y^2))):=by
        gcongr
    _=_:=by rw[hB]; ring
  have hq:(t^2*Ù (-(t^2/Y^2)))^2 ≤ 
    (2*Y^4+1)*2*Ù (-(t^2/Y^2)):=by
   set x:=t^2/Y^2 with L
   have tp:0 ≤ x:=by positivity
   have hq1:x^2 ≤ 2*Ù x:=by
    have:=Real.quadratic_le_exp_of_nonneg tp; nlinarith
   have D:Ù (-x)*Ù x=1:=by rw[ ←  Į]; simp
   have beb:0<Ù (-x):=ĳ _
   have N:t^4=Y^4*x^2:=by rw[L]; field_simp
   have h4:t^4*Ù (-x) ≤ 2*Y^4:=by
    rw[N]
    have:x^2*Ù (-x) ≤ 2:=by
     calc x^2*Ù (-x) ≤ 2*Ù x*Ù (-x):=by gcongr
      _=2:=by rw[ϋ,Ŵ (Ù x),D,ĝ]
    nlinarith[ἶ U.le 4]
   calc (t^2*Ù (-x))^2=(t^4*Ù (-x))*Ù (-x):=by ring
    _ ≤ (2*Y^4)*Ù (-x):=by gcongr
    _ ≤ _:=by nlinarith[ἶ U.le 4]
  calc ‖Ĭ X Y s‖^2 ≤ (B*(t^2*Ù (-(t^2/Y^2))))^2:=
        Ĉ (ċ _) hF 2
   _=B^2*(t^2*Ù (-(t^2/Y^2)))^2:=by ring
   _ ≤ B^2*((2*Y^4+1)*2*Ù (-(t^2/Y^2))):=by gcongr
   _=B^2*(2*Y^4+1)*2*Ù (-(t^2/Y^2)):=by ring
   _ ≤ _:=by gcongr; exact ļ _ _
end É
namespace É
open Complex Finset Metric MeasureTheory
open scoped Real
lemma ah2:∃ K:ℝ,1 ≤ K∧∀ t:ℝ,
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ K*(|t|+3)^((9:ℝ)/40):=by
 have J:è (λ t:ℝ ↦ Î ((1/2:ℂ)+t *I)) (ż (-1024) 1024):=by
  intro t _
  have E:(1/2:ℂ)+t *I≠1:=by
   intro h; have:=ĸ Ἲ h; simp at this
  have hc:â (λ t:ℝ ↦ (1/2:ℂ)+t *I):=by fun_prop
  exact ((𝔩 E).continuousAt.comp
   (f:=λ t:ℝ ↦ (1/2:ℂ)+t *I) hc.continuousAt).continuousWithinAt
 obtain ⟨k,L⟩:=isCompact_Icc.exists_bound_of_continuousOn J
 have z:∀ t:ℝ,1024 ≤ t → ‖Î ((1/2:ℂ)+t *I)‖ ≤ 
   8000*(|t|+3)^((9:ℝ)/40):=by
  intro t D
  have B:0<t:=by linarith
  have h:=agn D
  have N:Ñ t ≤ 40*t^((1:ℝ)/40):=by
   have:=np B.le (show (0:ℝ)<1/40 by norm_num)
   linarith[show t^((1:ℝ)/40)/(1/40)=40*t^((1:ℝ)/40) by ring]
  have F:t^((5:ℕ)⁻¹:ℝ)*t^((1:ℝ)/40)=t^((9:ℝ)/40):=by
   rw[ ←  œ B]; norm_num
  have P:t^((9:ℝ)/40) ≤ (|t|+3)^((9:ℝ)/40):=by
   apply ϲ B.le _ (by norm_num)
   rw[Ċ B]; linarith
  have M:0 ≤ t^((5:ℕ)⁻¹:ℝ):=by positivity
  calc ‖Î ((1/2:ℂ)+t *I)‖ ≤ 200*t^((5:ℕ)⁻¹:ℝ)*Ñ t:=h
   _ ≤ 200*t^((5:ℕ)⁻¹:ℝ)*(40*t^((1:ℝ)/40)):=by gcongr
   _=8000*t^((9:ℝ)/40):=by rw[ ←  F]; ring
   _ ≤ _:=by gcongr
 refine ⟨max 8000 (max k 1),by simp,λ t ↦ ?_⟩
 have Q:(1:ℝ) ≤ (|t|+3)^((9:ℝ)/40):=
  Ἠ (by linarith[Ŕ t]) (by norm_num)
 have H:(8000:ℝ) ≤ max 8000 (max k 1):=ğ _ _
 rcases ų t (-1024) with D | D
 ·have hc:(1/2:ℂ)+t *I=(Ø ℂ) ((1/2:ℂ)+((-t:ℝ):ℂ)*I):=by
   apply Ὥ <;> simp
  rw[hc,riemannZeta_conj,Ἂ]
  have:=z (-t) (by linarith)
  rw[ſ] at this
  calc _ ≤ 8000*(|t|+3)^((9:ℝ)/40):=this
   _ ≤ _:=by gcongr
 rcases ų t 1024 with q | q
 ·have G:=L t ⟨D.le,q⟩
  have:k ≤ max 8000 (max k 1):=le_max_of_le_right (ğ _ _)
  calc _ ≤ k:=G
   _ ≤ max 8000 (max k 1):=this
   _=max 8000 (max k 1)*1:=(ĝ _).symm
   _ ≤ _:=by gcongr
 ·calc _ ≤ 8000*(|t|+3)^((9:ℝ)/40):=z t q.le
   _ ≤ _:=by gcongr
lemma akl {Y:ℝ} (E:3 ≤ Y) (t:ℝ):
  (|t|+3)^((9:ℝ)/20)*Ù (-(t^2/Y^2)) ≤ (2*Y)^((9:ℝ)/20):=by
 have B:0<Y:=by linarith
 have j:Ù (-(t^2/Y^2)) ≤ 1:=by
  rw[ῤ]; have:0 ≤ t^2/Y^2:=by positivity
  linarith
 rcases ų (|t|) Y with D | D
 ·have A:(|t|+3)^((9:ℝ)/20) ≤ (2*Y)^((9:ℝ)/20):=
   ϲ (by positivity) (by linarith) (by norm_num)
  calc _ ≤ (2*Y)^((9:ℝ)/20)*1:=by
        apply Ď A j (by positivity) (by positivity)
   _=_:=ĝ _
 ·set x:=|t|/Y with q
  have C:1<x:=by rw[q,Ά B]; linarith
  have z:t^2/Y^2=x^2:=by rw[q,ἀ,é]
  have A:|t|+3 ≤ 2*Y*x:=by
   have e:2*Y*x=2*|t|:=by rw[q]; field_simp
   rw[e]; linarith
  have F:(|t|+3)^((9:ℝ)/20) ≤ (2*Y)^((9:ℝ)/20)*x:=by
   calc (|t|+3)^((9:ℝ)/20) ≤ (2*Y*x)^((9:ℝ)/20):=
         ϲ (by positivity) A (by norm_num)
    _ = (2*Y)^((9:ℝ)/20)*x^((9:ℝ)/20):=
        Ϝ (by positivity) (by linarith)
    _ ≤ (2*Y)^((9:ℝ)/20)*x^(1:ℝ):=by
        gcongr
        ·exact C.le
        ·norm_num
    _=_:=by rw[Ϸ]
  have G:x*Ù (-(x^2)) ≤ 1:=by
   rw[ὸ, ←  ᾃ,ō (ĳ _)]
   have:=ϓ (x^2)
   nlinarith
  rw[z]
  calc (|t|+3)^((9:ℝ)/20)*Ù (-(x^2))
     ≤  (2*Y)^((9:ℝ)/20)*x*Ù (-(x^2)):=by gcongr
   _=(2*Y)^((9:ℝ)/20)*(x*Ù (-(x^2))):=by ring
   _ ≤ (2*Y)^((9:ℝ)/20)*1:=by gcongr
   _=_:=ĝ _
lemma aep (t:ℝ) (n:ℕ):æ (-Ý (t/(2*π)) n)=ű t n:=by
 unfold æ Ý ű
 congr 1
 push_cast
 field_simp
lemma 𝓬 (X:ℕ) (t:ℝ):
  ł X ((1/2:ℂ)+t *I)=
   ∑ n∈Icc 1 X,(((Ἤ n:ℤ):ℝ)*(1/å n):ℝ)*ű t n:=by
 unfold ł
 refine û rfl (λ n j ↦ ?_)
 rw[ē] at j
 rw[ᾮ,ῳ j.1,aep]
 push_cast; ring
lemma z0 {Y:ℝ} (d:0<Y) (c:ℝ) (f:1 ≤ c):
  ∫ t:ℝ,Ù (-(c/Y^2)*t^2) ≤ 2*Y:=by
 rw[integral_gaussian]
 have:π/(c/Y^2) ≤ (2*Y)^2:=by
  rw[𝔱,ĕ (by positivity)]
  have:=ᾜ
  nlinarith[ĩ Y]
 calc å (π/(c/Y^2)) ≤ å ((2*Y)^2):=ϝ this
  _=2*Y:=ϰ (by linarith)
lemma ah3:∃ K:ℝ,0 ≤ K∧∀ (X:ℕ) (Y:ℝ),1 ≤ X → 6 ≤ Y → 
  ģ (Ĭ X Y) (1/2) ≤ 
   K*((2*Y)^((9:ℝ)/20)*(3*Y*(1+Ñ X)+18*X)+Y):=by
 obtain ⟨D,bec,hKz⟩:=ah2
 refine ⟨8*å π*D^2+4,by positivity,λ X Y hX hY ↦ ?_⟩
 have xd:0<Y:=by linarith
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with hw
 set B:ℝ → ℂ:=λ t ↦ ∑ n∈Icc 1 X,
  (((Ἤ n:ℤ):ℝ)*(1/å n):ℝ)*ű t n with hMt
 have wu:∀ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2 ≤ 
   2*(2*D^2*(2*Y)^((9:ℝ)/20)*(‖B t‖^2*w t))+
    2*(2*Ù (-(2/Y^2)*t^2)):=by
  intro t
  set s:ℂ:=((1/2:ℝ):ℂ)+t *I with N
  have O:s.re=1/2:=by simp[N]
  have afi:s.im=t:=by simp[N]
  have uu:s≠1:=by intro h; have:=ĸ Ἲ h; rw[O] at this; simp at this
  rw[ᾉ uu,ĉ,ĉ,𝖚,O,afi,ź]
  have w0:(s+1).re=3/2:=by rw[Complex.add_re,O]; norm_num
  have tj:0<‖s+1‖:=Ἧ.mpr (λ h ↦ by rw[h] at w0; norm_num at w0)
  have ary:‖s-1‖/‖s+1‖ ≤ 1:=by
   rw[ō tj]
   exact 𝖘 (by rw[O]; norm_num)
  have V:ł X s=B t:=by
   rw[N,show B t=ł X ((1/2:ℂ)+t *I) from (𝓬 X t).symm]
   congr 1; push_cast; ring
  have zv:‖ć X s‖^2 ≤ 2*(‖Î s‖^2*‖B t‖^2)+2:=by
   unfold ć
   rw[V]
   have:=Ũ (Î s*B t) 1
   rw[ĉ,Č] at this
   nlinarith[ċ (Î s*B t-1),ċ (Î s),
    ċ (B t),ĩ (‖Î s‖*‖B t‖-1)]
  have ñ:‖Î s‖ ≤ D*(|t|+3)^((9:ℝ)/40):=by
   have:=hKz t
   rwa[show ((1/2:ℂ)+t *I)=s by rw[N]; push_cast; ring] at this
  have hz2:‖Î s‖^2 ≤ D^2*(|t|+3)^((9:ℝ)/20):=by
   have:=Ĉ (ċ _) ñ 2
   rw[ŝ, ←  ϊ ((|t|+3)^((9:ℝ)/40)), ←  Ε
    (by positivity)] at this
   norm_num at this ⊢
   exact this
  have hE:Ù (((1/2)^2-t^2)/Y^2)^2 ≤ 2*Ù (-(2/Y^2)*t^2):=by
   rw[ ←  Ο]
   have:((2:ℕ):ℝ)*(((1/2)^2-t^2)/Y^2)=1/(2*Y^2)+(-(2/Y^2)*t^2):=by
    push_cast; field_simp; ring
   rw[this,Į]
   gcongr
   have hl2:=ὠ
   have h72:1/(2*Y^2) ≤ Ñ 2:=by
    have:1/(2*Y^2) ≤ 1/72:=by
     rw[ħ (by positivity) (by norm_num)]; nlinarith
    linarith
   calc Ù (1/(2*Y^2)) ≤ Ù (Ñ 2):=Ŏ.mpr h72
    _=2:=ϛ (by norm_num)
  have hW:=akl (by linarith:(3:ℝ) ≤ Y) t
  have hw2:Ù (-(2/Y^2)*t^2)=Ù (-(t^2/Y^2))*w t:=by
   rw[hw, ←  Į]; congr 1; ring
  set E2:=Ù (-(2/Y^2)*t^2)
  have hE2:0 ≤ E2:=by positivity
  calc (‖s-1‖/‖s+1‖*‖ć X s‖*Ù (((1/2)^2-t^2)/Y^2))^2
     ≤  (1*‖ć X s‖*Ù (((1/2)^2-t^2)/Y^2))^2:=by gcongr
   _=‖ć X s‖^2*Ù (((1/2)^2-t^2)/Y^2)^2:=by ring
   _ ≤ (2*(D^2*(|t|+3)^((9:ℝ)/20)*‖B t‖^2)+2)*(2*E2):=by
       have a4s:‖ć X s‖^2 ≤ 2*(D^2*(|t|+3)^((9:ℝ)/20)*‖B t‖^2)+2:=by
        have:=ą hz2 (ĩ ‖B t‖)
        linarith
       exact Ď a4s hE (by positivity) (by positivity)
   _ = 2 * (2*D^2*(((|t|+3)^((9:ℝ)/20)*Ù (-(t^2/Y^2)))*
         (‖B t‖^2*w t)))+2*(2*E2):=by rw[hw2]; ring
   _ ≤ _:=by
       have h:=ą hW (by positivity:(0:ℝ) ≤ ‖B t‖^2*w t)
       have h2:=î h (by positivity:(0:ℝ) ≤ 2*(2*D^2))
       linarith
 have ax0:Þ (λ t ↦ ‖B t‖^2*w t):=by
  have Z:∀ t,‖B t‖^2 ≤ (X:ℝ)^2:=by
   intro t
   apply Ĉ (ċ _)
   rw[show B t=ł X ((1/2:ℂ)+t *I) from (𝓬 X t).symm]
   exact 𝓚 (by simp)
  refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul
   ((X:ℝ)^2)) ?_ (Ż (λ t ↦ ?_))
  ·apply kk
   simp only[hMt,hw,ű]
   fun_prop
  ·rw[Ě,ġ (by positivity)]
   simp only[hw]
   exact ą (Z t) (by positivity)
 have a0q:Þ (λ t:ℝ ↦ Ù (-(2/Y^2)*t^2)):=
  Ῑ (by positivity)
 obtain ⟨K,ya,hK⟩:=y2 X (by linarith:(1:ℝ) ≤ Y)
 have a0r:Þ (λ t:ℝ ↦ ‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2):=by
  refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul K)
   ?_ (Ż (λ t ↦ ?_))
  ·apply kk
   apply Continuous.pow
   apply Continuous.norm
   have:â (λ t:ℝ ↦ ((1/2:ℝ):ℂ)+t *I):=by fun_prop
   exact ma.mpr (λ t ↦ (𝖑 X Y (by simp; norm_num)).continuousAt.comp
    this.continuousAt)
  ·rw[Ě,ġ (by positivity)]
   have:=hK ((1/2:ℝ)+t *I) (by simp; norm_num) (by simp; norm_num)
   simp only[add_im,ā,mul_im,ð,I_im,ĝ,I_re,ê,ŵ,
    ϟ] at this
   calc _ ≤ K*Ù (-(t^2/Y^2)):=this
    _=_:=by congr 2; ring
 have hmv:=𝓨 (Icc 1 X) (λ n U ↦ (ē.mp U).1)
  (λ n ↦ ((((Ἤ n:ℤ):ℝ)*(1/å n):ℝ):ℂ)) hY
 have bed:∫ t,‖B t‖^2*w t ≤ å π*(3*Y*(1+Ñ X)+18*X):=by
  refine hmv.trans ?_
  apply î _ (ϒ _)
  have hb:∀ n∈Icc 1 X,‖((((Ἤ n:ℤ):ℝ)*(1/å n):ℝ):ℂ)‖^2*
    (3*Y+18*n) ≤ 3*Y*(1/(n:ℝ))+18:=by
   intro n U
   rw[ē] at U
   have t6:(0:ℝ)<n:=by exact_mod_cast U.1
   rw[Ĺ,Ě,é,ŝ,ἀ,ᾞ,
    ᾲ t6.le]
   have hmu:(((Ἤ n:ℤ):ℝ))^2 ≤ 1:=by
    have:=𝔧 (n:=n)
    have h':|((Ἤ n:ℤ):ℝ)| ≤ 1:=by exact_mod_cast this
    nlinarith[Ŕ ((Ἤ n:ℤ):ℝ),é ((Ἤ n:ℤ):ℝ)]
   calc _ ≤ 1*(1/(n:ℝ))*(3*Y+18*n):=by gcongr
    _=3*Y*(1/(n:ℝ))+18:=by field_simp
  refine (đ hb).trans (le_of_eq_of_le (by rw[ἁ,
    ←  Ħ,ķ,Ὤ,Ł]) ?_)
  have hH:∑ n∈Icc 1 X,1/(n:ℝ) ≤ 1+Ñ X:=by
   have h:=nb X
   have e:((č X:ℚ):ℝ)=∑ n∈Icc 1 X,1/(n:ℝ):=by
    rw[č, ←  Ὡ,ᾅ]
    push_cast
    refine û (by simp) (λ i _ ↦ ?_)
    ring
   rw[ ←  e]; exact_mod_cast h
  simp only[oo]
  nlinarith
 set C:=2*D^2*(2*Y)^((9:ℝ)/20) with hC
 have hI1:Þ (λ t ↦ 2*(C*(‖B t‖^2*w t))):=(ax0.const_mul C).const_mul 2
 have J:Þ (λ t:ℝ ↦ 2*(2*Ù (-(2/Y^2)*t^2))):=
  (a0q.const_mul 2).const_mul 2
 have G:∫ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2 ≤ 
   ∫ t:ℝ,(2*(C*(‖B t‖^2*w t))+2*(2*Ù (-(2/Y^2)*t^2))):=
  integral_mono a0r (hI1.add J) wu
 rw[integral_add hI1 J] at G
 simp only[ù] at G
 have hg:=z0 xd 2 (by norm_num)
 have hL:ģ (Ĭ X Y) (1/2)=∫ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2:=by
  unfold ģ; push_cast; rfl
 rw[hL]
 refine G.trans ?_
 have hP:0 ≤ (2*Y)^((9:ℝ)/20):=by positivity
 have hS:=ϒ π
 have a0s:0 ≤ Ñ X:=rh X
 calc 2*(2*D^2*(2*Y)^((9:ℝ)/20)*∫ t,‖B t‖^2*w t)+
       2*(2*∫ t:ℝ,Ù (-(2/Y^2)*t^2))
   ≤ 2 * (2*D^2*(2*Y)^((9:ℝ)/20)*
       (å π*(3*Y*(1+Ñ X)+18*X)))+2*(2*(2*Y)):=by
       gcongr
  _ = (4*å π*D^2)*((2*Y)^((9:ℝ)/20)*(3*Y*(1+Ñ X)+18*X))
        + 8*Y:=by ring
  _ ≤ _:=by
      have hQ:0 ≤ (2*Y)^((9:ℝ)/20)*(3*Y*(1+Ñ X)+18*X):=by positivity
      have bee:1 ≤ å π:=by
       rw[show (1:ℝ)=å 1 by simp]
       exact ϝ (by linarith[ᾝ])
      have hk:1 ≤ D^2:=by nlinarith
      have h1:4*å π*D^2 ≤ 8*å π*D^2+4:=by nlinarith
      have h2:8 ≤ 8*å π*D^2+4:=by nlinarith
      nlinarith[ą h1 hQ,ą h2 xd.le]
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma aqh {n:ℕ} (z:1 ≤ n) (u t:ℝ):
  1/(n:ℂ)^((u:ℂ)+t *I)=(((n:ℝ)^(-u):ℝ):ℂ)*ű t n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(u:ℂ)=(((n:ℝ)^u:ℝ):ℂ):=by
  rw[𝕻 k.le]; push_cast; rfl
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A,Ἶ k.le]
 unfold ű
 have D:((((n:ℝ)^u:ℝ)):ℂ)≠0:=by
  exact_mod_cast (Ἆ k u).ne'
 rw[neg_mul,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝓞 {X:ℕ} (hX:1 ≤ X) {Y:ℝ} (hY:6 ≤ Y) {u:ℝ} (hu:1<u):
  Þ (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2))∧
  ∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2) ≤ 
   2*å π*(18+3*Y/X)*(1+1/(2*u-2))^4+2:=by
 have xd:0<Y:=by linarith
 have hX0:(0:ℝ)<X:=by exact_mod_cast hX
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with H
 have O:Þ w:=Ῑ (by positivity)
 set D:ℕ → ℝ:=λ n ↦ (n.divisors.card:ℝ)*(n:ℝ)^(-u) with hD
 have hD0:∀ n,0 ≤ D n:=λ n ↦ by simp only[hD]; positivity
 have G:ä D:=by
  refine summable_of_sum_range_le hD0 (c:=(1+1/(u-1))^2) (λ Z ↦ ?_)
  have h:=an9 hu Z
  calc ∑ n∈Ó Z,D n ≤ ∑ n∈Icc 1 Z,D n:=by
        rw[sw]
        have:∑ n∈Ico 0 Z,D n=D 0+∑ n∈Ico 1 Z,D n:=by
         rcases ό Z with L | Q
         ·subst L; simp[hD]
         ·rw[pd Q]
        rw[this]
        have a4t:D 0=0:=by simp[hD]
        rw[a4t,ϟ]
        exact Ŷ (λ n E ↦ by
         simp only[Ἳ,ē] at E ⊢; omega) (λ n _ _ ↦ hD0 n)
   _=_:=rfl
   _ ≤ _:=h
 set a:ℕ → ℝ → ℂ:=λ n t ↦ (Ź X n:ℂ)/(n:ℂ)^((u:ℂ)+t *I) with ha
 have wm:∀ t:ℝ,1<((u:ℂ)+t *I).re:=λ t ↦ by simp; exact hu
 have zv:∀ t:ℝ,ć X ((u:ℂ)+t *I)=∑' n,a n t:=λ t ↦ 𝓷 (wm t) X
 have B:∀ n t,‖a n t‖ ≤ D n:=by
  intro n t
  rcases ό n with L | Q
  ·subst L
   have:((u:ℂ)+t *I)≠0:=λ h ↦ by have:=ĸ Ἲ h; simp at this; linarith
   simp[ha,o7 this,hD]
  ·simp only[ha,hD]
   rw[ź,ó Q,Ĺ,Ě]
   have hc:=ᾓ hX Q
   have tu:((u:ℂ)+t *I).re=u:=by simp
   rw[tu,Ἶ (by positivity), ←  ᾃ]
   gcongr
 have a4u:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)‖ ≤ ∑' n,D n:=by
  intro t
  rw[zv]
  exact (ᾡ (ὖ (λ _ ↦ ċ _)
   (λ n ↦ B n t) G)).trans (𝕱 (λ n ↦ B n t)
    (ὖ (λ _ ↦ ċ _) (λ n ↦ B n t) G) G)
 have wv:â (λ t:ℝ ↦ ć X ((u:ℂ)+t *I)):=by
  apply ma.mpr
  intro t
  have te:(u:ℂ)+t *I≠1:=λ h ↦ by
   have:=ĸ Ἲ h; simp at this; linarith
  have hc:â (λ t:ℝ ↦ (u:ℂ)+t *I):=by fun_prop
  exact (𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).continuousAt
   (ᾁ.mem_nhds te) |>.comp (f:=λ t:ℝ ↦ (u:ℂ)+t *I) hc.continuousAt
 have J:Þ (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2*w t):=by
  refine Integrable.mono' (O.const_mul ((∑' n,D n)^2)) ?_
   (Û (λ t ↦ ?_))
  ·exact ((wv.norm.pow 2).mul (by simp only[H]; fun_prop)).aestronglyMeasurable
  ·rw[Ě,ġ (by simp only[H]; positivity)]
   exact ą (Ĉ (ċ _) (a4u t) 2)
    (by simp only[H]; positivity)
 refine ⟨J, ?_⟩
 set ε:ℝ:=1/(2*Y) with hε
 have a4v:0<ε:=by positivity
 obtain ⟨Z,hZ⟩:∃ Z:ℕ,∑' k,D (k+Z) ≤ ε:=by
  have:=(tendsto_sum_nat_add D).eventually (Iic_mem_nhds a4v)
  obtain ⟨Z,hZ⟩:=this.exists
  exact ⟨Z,hZ⟩
 set P:ℝ → ℂ:=λ t ↦ ∑ n∈Ico 1 Z,((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)*ű t n with hP
 have hPa:∀ t:ℝ,P t=∑ n∈Ó Z,a n t:=by
  intro t
  rw[sw]
  rcases ό Z with L | Q
  ·subst L; simp[hP]
  rw[pd Q]
  have L:a 0 t=0:=by
   have:((u:ℂ)+t *I)≠0:=λ h ↦ by have:=ĸ Ἲ h; simp at this; linarith
   simp[ha,o7 this]
  rw[L,ϟ]
  refine û rfl (λ n E ↦ ?_)
  rw[Ἳ] at E
  simp only[ha]
  rw[ᾮ,aqh E.1]
  push_cast; ring
 have yc:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)-P t‖ ≤ ε:=by
  intro t
  have hsa:ä (λ n ↦ a n t):=
   (ὖ (λ _ ↦ ċ _) (λ n ↦ B n t) G).of_norm
  have e:=hsa.sum_add_tsum_nat_add Z
  rw[zv,hPa, ←  e,𝕾]
  have hsn:ä (λ k ↦ ‖a (k+Z) t‖):=
   ὖ (λ _ ↦ ċ _) (λ k ↦ B (k+Z) t)
    ((ά Z).mpr G)
  exact (ᾡ hsn).trans ((hsn.tsum_le_tsum (λ k ↦ B (k+Z) t)
   ((ά Z).mpr G)).trans hZ)
 have hmv:=𝓨 (Ico 1 Z) (λ n E ↦ (Ἳ.mp E).1)
  (λ n ↦ ((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)) hY
 have a0t:∑ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ 
   (18+3*Y/X)*(1+1/(2*u-2))^4:=by
  have hb:∀ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ 
    (18+3*Y/X)*((n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))):=by
   intro n E
   rw[Ἳ] at E
   have t6:(0:ℝ)<n:=by exact_mod_cast E.1
   rw[Ĺ,Ě,é,ŝ]
   by_cases K:n ≤ X
   ·rw[ᾔ E.1 K]; simp; positivity
   push Not at K
   have hc:=ᾓ hX E.1
   have hc2:Ź X n^2 ≤ (n.divisors.card:ℝ)^2:=by
    rw[ ←  é]; exact Ĉ (Ŕ _) hc 2
   have V:((n:ℝ)^(-u))^2=(n:ℝ)^(-(2*u-1))*(n:ℝ)⁻¹:=by
    rw[ ←  ϊ, ←  Ε t6.le, ←  o2, ←  œ t6]
    congr 1; push_cast; ring
   have a4w:(X:ℝ)<n:=by exact_mod_cast K
   have hinv:(n:ℝ)⁻¹*(3*Y+18*n) ≤ 18+3*Y/X:=by
    have e:(n:ℝ)⁻¹*(3*Y+18*n)=3*Y/n+18:=by field_simp
    rw[e]
    have:3*Y/n ≤ 3*Y/X:=Ş (by positivity) hX0 a4w.le
    linarith
   have zc:0 ≤ (n:ℝ)^(-(2*u-1)):=by positivity
   calc Ź X n^2*((n:ℝ)^(-u))^2*(3*Y+18*n)
     = Ź X n^2*(n:ℝ)^(-(2*u-1))*((n:ℝ)⁻¹*(3*Y+18*n)):=by
         rw[V]; ring
    _ ≤ (n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))*(18+3*Y/X):=by
        gcongr
    _=_:=by ring
  refine (đ hb).trans ?_
  rw[ ←  Ħ]
  gcongr
  have h:=ai1 (σ:=2*u-1) (by linarith) Z
  rw[show 2*u-1-1=2*u-2 by ring] at h
  refine ī ?_ h
  exact Ŷ (λ n E ↦ by
   simp only[Ἳ,ē] at E ⊢; omega) (λ n _ _ ↦ by positivity)
 have a4x:∀ t:ℝ,‖P t‖ ≤ ∑ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖:=by
  intro t
  refine (ŀ _ _).trans (đ (λ n _ ↦ ?_))
  rw[ĉ]
  have:‖ű t n‖=1:=by
   unfold ű; rw[ ←  ofReal_neg]; exact k9 _
  rw[this,ĝ]
 have ax1:â P:=by simp only[hP,ű]; fun_prop
 have a0u:Þ (λ t ↦ ‖P t‖^2*w t):=by
  refine Integrable.mono' (O.const_mul ((∑ n∈Ico 1 Z,
   ‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖)^2)) ?_ (Û (λ t ↦ ?_))
  ·exact ((ax1.norm.pow 2).mul (by simp only[H]; fun_prop)).aestronglyMeasurable
  ·rw[Ě,ġ (by simp only[H]; positivity)]
   exact ą (Ĉ (ċ _) (a4x t) 2)
    (by simp only[H]; positivity)
 have wu:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t ≤ 2*(‖P t‖^2*w t)+2*ε^2*w t:=by
  intro t
  have h1:‖ć X ((u:ℂ)+t *I)‖ ≤ ‖P t‖+ε:=by
   have:=norm_le_insert' (ć X ((u:ℂ)+t *I)) (P t)
   linarith[yc t]
  have hw0:0 ≤ w t:=by simp only[H]; positivity
  have h2:‖ć X ((u:ℂ)+t *I)‖^2 ≤ 2*‖P t‖^2+2*ε^2:=by
   nlinarith[ċ (ć X ((u:ℂ)+t *I)),ċ (P t),ĩ (‖P t‖-ε)]
  nlinarith
 have hI1:Þ (λ t:ℝ ↦ 2*(‖P t‖^2*w t)):=a0u.const_mul 2
 have W:Þ (λ t:ℝ ↦ 2*ε^2*w t):=O.const_mul (2*ε^2)
 have hI:∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t ≤ 
   ∫ t:ℝ,(2*(‖P t‖^2*w t)+2*ε^2*w t):=integral_mono J (hI1.add W) wu
 rw[integral_add hI1 W,ù,ù] at hI
 have hw2:∫ t:ℝ,w t ≤ 2*Y:=by
  have:=z0 xd 1 ì
  simpa [H] using this
 have bef:2*ε^2*(2*Y) ≤ 1:=by
  rw[hε]; field_simp; nlinarith
 calc ∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t
        ≤  (2*∫ t:ℝ,‖P t‖^2*w t)+2*ε^2*(∫ t:ℝ,w t):=hI
  _ ≤ 2*(å π*((18+3*Y/X)*(1+1/(2*u-2))^4))+2*ε^2*(2*Y):=by
      gcongr
      exact hmv.trans (î a0t (ϒ _))
  _ ≤ _:=by
      have:0 ≤ å π*((18+3*Y/X)*(1+1/(2*u-2))^4):=by positivity
      nlinarith
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma y3 {T:ℝ} (j:1<T):T^(1/Ñ T)=Ù 1:=by
 have k:0<T:=by linarith
 rw[ἂ k]
 congr 1
 have:Ñ T≠0:=(ϑ j).ne'
 field_simp
lemma ah4 {T M k D u:ℝ} (X:Ù 1 ≤ T) (hM:1 ≤ M)
  (N:0 ≤ k) (S:0 ≤ D)
  (h1:k ≤ M*T^((29:ℝ)/20)*Ñ T^4) (h2:D ≤ M*Ñ T^4)
  (x8:1/2 ≤ u) (V:u ≤ 1+1/Ñ T):
  k^((1+1/Ñ T-u)/(1+1/Ñ T-1/2))*
   D^((u-1/2)/(1+1/Ñ T-1/2)) ≤ 
   Ù 3*M*Ñ T^4*T^((29:ℝ)/10*(1-u)):=by
 set L:=Ñ T with Z
 have E:1<T:=ἰ (by have:=ϓ 1; linarith) X
 have U:0<T:=by linarith
 have hL1:1 ≤ L:=by rw[Z, ←  ᾀ 1]; exact ĥ (ĳ 1) X
 set b:=1+1/L with H
 have hbh : 1 / 2 ≤ b - 1 / 2 := by rw[H]; have:0<1/L:=by positivity
                                    linarith
 set θ1:=(b-u)/(b-1/2) with Y
 set θ2:=(u-1/2)/(b-1/2) with W
 have K:0<b-1/2:=by linarith
 have O:0 ≤ θ1:=Ū (by linarith) K.le
 have P:0 ≤ θ2:=Ū (by linarith) K.le
 have q:θ1+θ2=1:=by
  rw[Y,W, ←  add_div,show b-u+(u-1/2)=b-1/2 by ring,div_self K.ne']
 have G:0<M*L^4:=by positivity
 have hA:k^θ1 ≤ (M*L^4)^θ1*(T^((29:ℝ)/20))^θ1:=by
  rw[ ←  Ϝ G.le (by positivity)]
  exact ϲ N (by linarith[show M*T^((29:ℝ)/20)*L^4=
   M*L^4*T^((29:ℝ)/20) by ring]) O
 have hB:D^θ2 ≤ (M*L^4)^θ2:=ϲ S h2 P
 have Q:θ1 ≤ 2*(1-u)+2/L:=by
  rw[Y,ĕ K]
  have h0:0 ≤ 1-u+1/L:=by rw[H] at V; linarith
  have hp:0 ≤ (1-u+1/L)*(2/L):=Ģ h0 (by positivity)
  have e:(2*(1-u)+2/L)*(b-1/2)=(1-u+1/L)+(1-u+1/L)*(2/L):=by
   rw[H]; ring
  rw[e]
  have e2:b-u=1-u+1/L:=by rw[H]; ring
  rw[e2]; linarith
 have as8:(T^((29:ℝ)/20))^θ1 ≤ Ù 3*T^((29:ℝ)/10*(1-u)):=by
  rw[ ←  Ε U.le]
  calc T^((29:ℝ)/20*θ1) ≤ T^((29:ℝ)/10*(1-u)+(29/10)*(1/L)):=by
        apply ĺ E.le
        have:=î Q (by norm_num:(0:ℝ) ≤ 29/20)
        have e:(29:ℝ)/20*(2*(1-u)+2/L)=29/10*(1-u)+29/10*(1/L):=by
         ring
        linarith
   _ = T^((29:ℝ)/10*(1-u))*(T^(1/L))^((29:ℝ)/10):=by
       rw[œ U, ←  Ε U.le]; ring_nf
   _ = T^((29:ℝ)/10*(1-u))*Ù ((29:ℝ)/10):=by
       rw[Z,y3 E, ←  Real.exp_mul]; ring_nf
   _ ≤ T^((29:ℝ)/10*(1-u))*Ù 3:=by
       gcongr; norm_num
   _=_:=by ring
 calc k^θ1*D^θ2 ≤ ((M*L^4)^θ1*(T^((29:ℝ)/20))^θ1)*(M*L^4)^θ2:=
       Ď hA hB (by positivity) (by positivity)
  _ = (M*L^4)^(θ1+θ2)*(T^((29:ℝ)/20))^θ1:=by
      rw[œ G]; ring
  _=M*L^4*(T^((29:ℝ)/20))^θ1:=by rw[q,Ϸ]
  _ ≤ M*L^4*(Ù 3*T^((29:ℝ)/10*(1-u))):=by gcongr
  _=_:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma 𝖗 (X:ℕ) {Y:ℝ} (q:1 ≤ Y) {σ:ℝ} (E:1/4 ≤ σ) (D:σ ≤ 2):
  Þ (λ t:ℝ ↦ ‖Ĭ X Y ((σ:ℂ)+t *I)‖^2):=by
 obtain ⟨K,F,z⟩:=y2 X q
 have B:0<Y:=by linarith
 refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul K)
  ?_ (Û (λ t ↦ ?_))
 ·apply kk
  apply Continuous.pow
  apply Continuous.norm
  have hc:â (λ t:ℝ ↦ (σ:ℂ)+t *I):=by fun_prop
  exact ma.mpr (λ t ↦ (𝖑 X Y (by simp; linarith)).continuousAt.comp
   (f:=λ t:ℝ ↦ (σ:ℂ)+t *I) hc.continuousAt)
 ·rw[Ě,ġ (by positivity)]
  have:=z ((σ:ℂ)+t *I) (by simp; linarith) (by simp; linarith)
  have j:((σ:ℂ)+t *I).im=t:=by simp
  rw[j] at this
  calc _ ≤ K*Ù (-(t^2/Y^2)):=this
   _=_:=by congr 2; ring
lemma aoi (X:ℕ) {Y:ℝ} (j:1 ≤ Y):∃ M:ℝ,∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → 
  ‖Ĭ X Y s‖ ≤ M:=by
 obtain ⟨K,u,g⟩:=y2 X j
 refine ⟨å K,λ s q k ↦ ?_⟩
 have h:=g s q k
 have d:Ù (-(s.im^2/Y^2)) ≤ 1:=by
  rw[ῤ]; have:0 ≤ s.im^2/Y^2:=by positivity
  linarith
 have:‖Ĭ X Y s‖^2 ≤ K:=h.trans (by nlinarith)
 exact 𝕵 this
lemma alr {X:ℕ} (C:1 ≤ X) {Y:ℝ} (L:6 ≤ Y) {b:ℝ} (q:1<b) (B:b ≤ 2):
  ģ (Ĭ X Y) b ≤ 2*(2*å π*(18+3*Y/X)*(1+1/(2*b-2))^4+2):=by
 have M:0<Y:=by linarith
 obtain ⟨j,F⟩:=𝓞 C L q
 have D:∀ t:ℝ,‖Ĭ X Y ((b:ℂ)+t *I)‖^2 ≤ 
   2*(‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
  intro t
  set s:ℂ:=(b:ℂ)+t *I with k
  have A:s.re=b:=by simp[k]
  have z:s.im=t:=by simp[k]
  have J:s≠1:=by intro h; have:=ĸ Ἲ h; rw[A] at this; simp at this; linarith
  rw[ᾉ J,ĉ,ĉ,𝖚,A,z,ź]
  have G:0<‖s+1‖:=Ἧ.mpr (λ h ↦ by
   have:=ĸ Ἲ h; simp[k] at this; linarith)
  have H:‖s-1‖/‖s+1‖ ≤ 1:=by
   rw[ō G]; exact 𝖘 (by rw[A]; linarith)
  have N:Ù ((b^2-t^2)/Y^2)^2 ≤ 2*Ù (-(1/Y^2)*t^2):=by
   rw[ ←  Ο]
   have e:((2:ℕ):ℝ)*((b^2-t^2)/Y^2)=
     2*b^2/Y^2+(-(1/Y^2)*t^2+-(t^2/Y^2)):=by
    push_cast; field_simp; ring
   rw[e,Į,Į]
   have O:Ù (2*b^2/Y^2) ≤ 2:=by
    have K:=ὠ
    have:2*b^2/Y^2 ≤ Ñ 2:=by
     have:2*b^2/Y^2 ≤ 8/36:=by
      rw[ħ (by positivity) (by norm_num)]; nlinarith
     linarith
    calc _ ≤ Ù (Ñ 2):=Ŏ.mpr this
     _=2:=ϛ (by norm_num)
   have Q:Ù (-(t^2/Y^2)) ≤ 1:=by
    rw[ῤ]; have:0 ≤ t^2/Y^2:=by positivity
    linarith
   have P:=ĳ (-(1/Y^2)*t^2)
   calc Ù (2*b^2/Y^2)*(Ù (-(1/Y^2)*t^2)*Ù (-(t^2/Y^2)))
      ≤  2*(Ù (-(1/Y^2)*t^2)*1):=by gcongr
    _=_:=by ring
  calc (‖s-1‖/‖s+1‖*‖ć X s‖*Ù ((b^2-t^2)/Y^2))^2
     ≤  (1*‖ć X s‖*Ù ((b^2-t^2)/Y^2))^2:=by gcongr
   _=‖ć X s‖^2*Ù ((b^2-t^2)/Y^2)^2:=by ring
   _ ≤ ‖ć X s‖^2*(2*Ù (-(1/Y^2)*t^2)):=by gcongr
   _=_:=by ring
 unfold ģ
 calc ∫ t:ℝ,‖Ĭ X Y ((b:ℂ)+t *I)‖^2
    ≤  ∫ t:ℝ,2*(‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=
       integral_mono (𝖗 X (by linarith) (by linarith) B) (j.const_mul 2) D
  _ = 2*∫ t:ℝ,‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2):=
      ù _ _
  _ ≤ _:=by gcongr
lemma arz {X:ℕ} {Y:ℝ} (Q:0<Y) {s:ℂ} (N:0 ≤ s.re) (_:s.re ≤ 6)
  (k:6 ≤ |s.im|) (D:|s.im| ≤ Y):‖ć X s‖^2 ≤ 15*‖Ĭ X Y s‖^2:=by
 have L:s≠1:=by intro h; rw[h] at k; simp at k; linarith
 rw[ᾉ L,ĉ,ĉ,𝖚,ź]
 have J:6 ≤ ‖s-1‖:=by
  have:=ň (s-1); simp at this; linarith
 have A:0<‖s+1‖:=ἰ (by linarith) ((𝖘 N).trans' J)
 have B:3/4 ≤ ‖s-1‖/‖s+1‖:=by
  rw[Ĥ A]
  have:‖s+1‖ ≤ ‖s-1‖+2:=by
   calc ‖s+1‖=‖(s-1)+2‖:=by ring_nf
    _ ≤ ‖s-1‖+‖(2:ℂ)‖:=Ś _ _
    _=‖s-1‖+2:=by norm_num
  linarith
 have H:Ù (-1) ≤ Ù ((s.re^2-s.im^2)/Y^2):=by
  apply Ŏ.mpr
  have:s.im^2 ≤ Y^2:=by rw[ ←  é]; exact Ĉ (Ŕ _) D 2
  rw[Ĥ (by positivity)]; nlinarith[ĩ s.re]
 have V:Ù (-1)*Ù 1=1:=by rw[ ←  Į]; simp
 have G:Ù 1<2.7182818286:=ὣ
 have O:0<Ù (-1):=ĳ _
 set q:=‖s-1‖/‖s+1‖*Ù ((s.re^2-s.im^2)/Y^2)
 have P:3/4*Ù (-1) ≤ q:=Ď B H O.le (by positivity)
 have K:1 ≤ 15*q^2:=by
  have U:(3/4*Ù (-1))^2 ≤ q^2:=Ĉ (by positivity) P 2
  have S:1 ≤ 15*(3/4*Ù (-1))^2:=by
   have:Ù (-1)=1/Ù 1:=by rw[ὸ,ώ]
   rw[this]
   rw[show 15*(3/4*(1/Ù 1))^2=135/16/Ù 1^2 by field_simp; ring]
   rw[Ĥ (by positivity)]
   nlinarith[ĳ 1]
  linarith
 calc ‖ć X s‖^2 ≤ 15*q^2*‖ć X s‖^2:=by nlinarith[ĩ ‖ć X s‖]
  _=_:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma Ὧ {T:ℝ} (d:Ù 8 ≤ T):2980 ≤ T∧8 ≤ Ñ T:=by
 have j:(2980:ℝ) ≤ Ù 8:=by
  have:=ϓ 1
  have e:Ù 8=Ù 1^8:=by rw[ ←  Ο]; norm_num
  have k:(2.7182818283:ℝ)<Ù 1:=ᾢ
  rw[e]
  calc (2980:ℝ) ≤ 2.7182818283^8:=by norm_num
   _ ≤ Ù 1^8:=by gcongr
 refine ⟨j.trans d, ?_⟩
 rw[ ←  ᾀ 8]
 exact ĥ (ĳ 8) d
lemma aoj {T:ℝ} (E:Ù 8 ≤ T):
  (2*(T+10))^((9:ℝ)/20)*(3*(T+10)*(1+Ñ (⌈T⌉₊:ℕ))+18*(⌈T⌉₊:ℕ))
   + (T+10) ≤ 110*T^((29:ℝ)/20)*Ñ T^4:=by
 obtain ⟨B,F⟩:=Ὧ E
 set L:=Ñ T
 have x:0<T:=by linarith
 have M:(T:ℝ) ≤ (⌈T⌉₊:ℕ):=Ϡ T
 have C:((⌈T⌉₊:ℕ):ℝ)<T+1:=ἳ x.le
 have k:(0:ℝ)<(⌈T⌉₊:ℕ):=by linarith
 have G:Ñ (⌈T⌉₊:ℕ) ≤ 2*L:=by
  have A:Ñ (⌈T⌉₊:ℕ) ≤ Ñ (T^2):=ĥ k (by nlinarith)
  rw[ń] at A; push_cast at A; linarith
 have H:2*(T+10) ≤ 4*T:=by linarith
 have D:(2*(T+10))^((9:ℝ)/20) ≤ 2*T^((9:ℝ)/20):=by
  calc (2*(T+10))^((9:ℝ)/20) ≤ (4*T)^((9:ℝ)/20):=
        ϲ (by positivity) H (by norm_num)
   _=(4:ℝ)^((9:ℝ)/20)*T^((9:ℝ)/20):=Ϝ (by norm_num) x.le
   _ ≤ 2*T^((9:ℝ)/20):=by
       gcongr
       calc (4:ℝ)^((9:ℝ)/20) ≤ (4:ℝ)^((1:ℝ)/2):=
             ĺ (by norm_num) (by norm_num)
        _ = 2:=by
            rw[show (4:ℝ)=2^(2:ℝ) by norm_num, ←  Ε (by norm_num)]; norm_num
 have J:3*(T+10)*(1+Ñ (⌈T⌉₊:ℕ))+18*(⌈T⌉₊:ℕ) ≤ 54*T*L:=by
  have N:0 ≤ Ñ (⌈T⌉₊:ℕ):=rh _
  nlinarith
 have q:T^((9:ℝ)/20)*T=T^((29:ℝ)/20):=by
  rw[ ←  Real.rpow_add_one x.ne']; norm_num
 have f:T ≤ T^((29:ℝ)/20):=by
  calc T=T^(1:ℝ):=(Ϸ T).symm
   _ ≤ _:=ĺ (by linarith) (by norm_num)
 have K:L ≤ L^4:=by
  have Q:1 ≤ L^3:=Β (by linarith)
  nlinarith
 have O:0 ≤ T^((9:ℝ)/20):=by positivity
 calc _ ≤ 2*T^((9:ℝ)/20)*(54*T*L)+2*T:=
       Ŝ (Ď D J (by positivity) (by positivity)) (by linarith)
  _=108*(T^((9:ℝ)/20)*T)*L+2*T:=by ring
  _ ≤ 108*T^((29:ℝ)/20)*L+2*T^((29:ℝ)/20)*L:=by
      rw[q]; nlinarith[f,show (1:ℝ) ≤ L by linarith]
  _=110*T^((29:ℝ)/20)*L:=by ring
  _ ≤ _:=by gcongr
lemma aok {L Y X:ℝ} (F:8 ≤ L) (C:0<X) (f:3*Y/X ≤ 6) (E:0 ≤ Y):
  2*(2*å π*(18+3*Y/X)*(1+L/2)^4+2) ≤ 197*L^4:=by
 have d:(1+L/2)^4 ≤ L^4:=Ĉ (by positivity) (by linarith) 4
 have j:å π ≤ 2:=by
  rw[show (2:ℝ)=å 4 by rw[show (4:ℝ)=2^2 by norm_num,ϰ (by norm_num)]]
  exact ϝ (by linarith[ᾜ])
 have z:1 ≤ L^4:=Β (by linarith)
 have D:0 ≤ 3*Y/X:=by positivity
 have B:2*å π*(18+3*Y/X) ≤ 2*2*24:=
  Ď (by linarith) (by linarith) (by positivity) (by norm_num)
 have g:2*å π*(18+3*Y/X)*(1+L/2)^4 ≤ (2*2*24)*L^4:=
  Ď B d (by positivity) (by norm_num)
 linarith
set_option maxHeartbeats 2000000 in
lemma akp:∃ C0:ℝ,0<C0∧∀ T:ℝ,Ù 8 ≤ T → ∀ u B P:ℝ,
  1/2 ≤ u → u ≤ 6 → B ≤ P → (6 ≤ B∨P ≤ -6) → -(T+4) ≤ B → P ≤ T+4 → 
  ∫ t in B..P,‖ć ⌈T⌉₊ ((u:ℂ)+t *I)‖^2 ≤ 
   C0*Ñ T^4*max 1 (T^((29:ℝ)/10*(1-u))):=by
 obtain ⟨K1,a40,hK1⟩:=ah3
 set M:ℝ:=110*K1+197 with hM
 have w6:1 ≤ M:=by rw[hM]; linarith
 have a0y:197 ≤ M:=by rw[hM]; linarith
 refine ⟨15*Ù 3*M+300,by positivity, ?_⟩
 intro T hT u B P x8 hu2 G y8 ht1 ht2
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 set X:ℕ:=⌈T⌉₊ with atu
 set Y:ℝ:=T+10 with N
 have ua:0<T:=by linarith
 have hX1:(T:ℝ) ≤ X:=Ϡ T
 have hX:1 ≤ X:=by
  have:(1:ℝ) ≤ X:=by linarith
  exact_mod_cast this
 have hY6:6 ≤ Y:=by rw[N]; linarith
 have xd:0<Y:=by linarith
 have ug:0<L:=by linarith
 have a0z:1 ≤ max 1 (T^((29:ℝ)/10*(1-u))):=ğ _ _
 have hL4:0 ≤ L^4:=by positivity
 have V:∀ t∈ἇ B P,6 ≤ |t|∧|t| ≤ T+4:=by
  intro t D
  rw[Ἷ G] at D
  rcases y8 with h | h
  ·rw[Ċ (by linarith[D.1])]; constructor <;> linarith[D.1,D.2]
  ·rw[Ϟ (by linarith[D.2])]; constructor <;> linarith[D.1,D.2]
 have wv:è (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2) (ἇ B P):=by
  have hc:â (λ t:ℝ ↦ (u:ℂ)+t *I):=by fun_prop
  have wd:𝔦 (λ t:ℝ ↦ (u:ℂ)+t *I) (ἇ B P) ({1}ᶜ:Set ℂ):=by
   intro t D h
   simp only[rq] at h
   have:=ĸ Complex.im h; simp at this
   have:=(V t D).1; rw[‹t=0›] at this; simp at this; linarith
  exact (((𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hc.continuousOn wd).norm).pow 2
 have atv:ø (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2) Ė B P:=
  wv.intervalIntegrable
 rcases ų (1+1/L) u with Z | Z
 ·
  obtain ⟨Q,hbd⟩:=𝓞 hX hY6 (show 1<u by
   have:0<1/L:=by positivity
   linarith)
  have wu:∀ t∈ἇ B P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
   intro t D
   have h:=V t D
   have hw:Ù (-1) ≤ Ù (-(1/Y^2)*t^2):=by
    apply Ŏ.mpr
    have:t^2 ≤ Y^2:=by
     rw[ ←  é]; exact Ĉ (Ŕ _) (by rw[N]; linarith[h.2]) 2
    have:1/Y^2*t^2 ≤ 1:=by
     rw[ῇ,Œ,ō (by positivity)]; exact this
    linarith
   have he:1 ≤ 3*Ù (-1):=by
    rw[ὸ]
    have:=ὣ
    rw[ ←  ᾃ,Ĥ (ĳ 1)]; linarith
   nlinarith[ĩ ‖ć X ((u:ℂ)+t *I)‖]
  have h1:∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    ∫ t in B..P,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=
   ᾼ G atv ((Q.const_mul 3).intervalIntegrable)
    (λ t D ↦ wu t (by rw[Ἷ G]; exact D))
  have h2:∫ t in B..P,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)) ≤ 
    ∫ t:ℝ,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
   rw[ᾟ G]
   exact setIntegral_le_integral (Q.const_mul 3) (Û (λ t ↦ by positivity))
  rw[ù] at h2
  have hq:1/(2*u-2) ≤ L/2:=by
   have:2/L ≤ 2*u-2:=by
    have:1/L ≤ u-1:=by linarith
    rw[ĕ ug] at this ⊢; nlinarith
   have h2L:0<2/L:=by positivity
   rw[ĕ (by linarith)]
   calc (1:ℝ)=L/2*(2/L):=by field_simp
    _ ≤ L/2*(2*u-2):=by gcongr
  have beg  : 0 < 2 * u - 2 := by have:0<1/L:=by positivity
                                  linarith
  have hq4:(1+1/(2*u-2))^4 ≤ L^4:=by
   apply Ĉ (by positivity); linarith
  have hYX:3*Y/X ≤ 6:=by
   rw[ĕ (by linarith)]; rw[N]; linarith
  have hpi:å π ≤ 2:=by
   rw[show (2:ℝ)=å 4 by rw[show (4:ℝ)=2^2 by norm_num,ϰ (by norm_num)]]
   exact ϝ (by linarith[ᾜ])
  have beh:2*å π*(18+3*Y/X)*(1+1/(2*u-2))^4+2 ≤ 98*L^4:=by
   have h1L:1 ≤ L^4:=Β (by linarith)
   have:2*å π*(18+3*Y/X) ≤ 2*2*24:=by
    have:0 ≤ å π:=ϒ _
    have:0 ≤ 3*Y/X:=by positivity
    nlinarith
   nlinarith[ϒ π,show 0 ≤ 3*Y/X by positivity,
    show 0 ≤ (1+1/(2*u-2))^4 by positivity]
  calc ∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 3*(98*L^4):=by linarith
   _ ≤ 300*L^4*1:=by nlinarith
   _ ≤ (15*Ù 3*M+300)*L^4*max 1 (T^((29:ℝ)/10*(1-u))):=by
       have:0 ≤ 15*Ù 3*M:=by positivity
       nlinarith[î a0z hL4]
 ·
  set b:=1+1/L with hb
  have h1L:0<1/L:=by positivity
  have hb1:1<b:=by rw[hb]; linarith
  have hb2:b ≤ 9/8:=by
   rw[hb]; have:1/L ≤ 1/8:=by rw[ħ ug (by norm_num)]; linarith
   linarith
  obtain ⟨MF,hMF⟩:=aoi X (by linarith:(1:ℝ) ≤ Y)
  have h3l:=ahw (Ĭ X Y) (a:=1/2) (b:=b) (δ:=1/8) (M:=MF)
   (by linarith) (by norm_num)
   (by
    intro s hs
    exact (𝖑 X Y (by linarith[hs.1])).differentiableWithinAt)
   (λ s h1 h2 ↦ hMF s (by linarith) (by linarith))
   (by simpa using 𝖗 X (by linarith:(1:ℝ) ≤ Y) (σ:=1/2) (by norm_num) (by norm_num))
   (𝖗 X (by linarith:(1:ℝ) ≤ Y) (by linarith) (by linarith))
   x8 Z.le (T+4)
  have hJ1:ģ (Ĭ X Y) (1/2) ≤ M*T^((29:ℝ)/20)*L^4:=by
   refine (hK1 X Y hX hY6).trans ?_
   have h:=aoj hT
   rw[ ←  atu] at h
   have:K1*((2*Y)^((9:ℝ)/20)*(3*Y*(1+Ñ X)+18*X)+Y) ≤ 
     K1*(110*T^((29:ℝ)/20)*L^4):=î h a40
   have tj:0 ≤ T^((29:ℝ)/20)*L^4:=by positivity
   calc _ ≤ K1*(110*T^((29:ℝ)/20)*L^4):=this
    _=(110*K1)*(T^((29:ℝ)/20)*L^4):=by ring
    _ ≤ M*(T^((29:ℝ)/20)*L^4):=by
        apply ą _ tj; rw[hM]; linarith
    _=_:=by ring
  have hJ2:ģ (Ĭ X Y) b ≤ M*L^4:=by
   refine (alr hX hY6 hb1 (by linarith)).trans ?_
   have e:1/(2*b-2)=L/2:=by rw[hb]; field_simp; ring
   rw[e]
   have hYX:3*Y/X ≤ 6:=by
    rw[ĕ (by linarith)]; rw[N]; linarith
   refine (aok hL8 (by linarith) hYX xd.le).trans ?_
   exact ą a0y hL4
  have a41:0 ≤ ģ (Ĭ X Y) (1/2):=ă (λ _ ↦ ĩ _)
  have a42:0 ≤ ģ (Ĭ X Y) b:=ă (λ _ ↦ ĩ _)
  have hia:=ah4 (ī (Ŏ.mpr (by norm_num)) hT) w6 a41 a42 hJ1 hJ2 x8 Z.le
  have wu:∀ t∈ἇ B P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=by
   intro t D
   have h:=V t D
   exact arz xd (by simp; linarith) (by simp; linarith) (by simpa using h.1)
    (by simp; rw[N]; linarith[h.2])
  have atw:Þ (λ t:ℝ ↦ ‖Ĭ X Y ((u:ℂ)+t *I)‖^2):=
   𝖗 X (by linarith) (by linarith) (by linarith)
  have h1:∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    ∫ t in B..P,15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=
   ᾼ G atv ((atw.const_mul 15).intervalIntegrable)
    (λ t D ↦ wu t (by rw[Ἷ G]; exact D))
  have h2:∫ t in B..P,15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2 ≤ 
    15*∫ t in ż (-(T+4)) (T+4),‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=by
   rw[ὥ,ᾟ G]
   refine î ?_ (by norm_num)
   exact setIntegral_mono_set atw.integrableOn
    (Û (λ t ↦ ĩ _))
    (𝖟.trans (Set.Icc_subset_Icc ht1 ht2)).eventuallyLE
  have a00:T^((29:ℝ)/10*(1-u)) ≤ max 1 (T^((29:ℝ)/10*(1-u))):=
   ļ _ _
  calc ∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2
     ≤  15*∫ t in ż (-(T+4)) (T+4),‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=h1.trans h2
   _ ≤ 15*(ģ (Ĭ X Y) (1/2)^((b-u)/(b-1/2))*
        ģ (Ĭ X Y) b^((u-1/2)/(b-1/2))):=by gcongr
   _ ≤ 15*(Ù 3*M*L^4*T^((29:ℝ)/10*(1-u))):=by gcongr
   _ ≤ (15*Ù 3*M+300)*L^4*max 1 (T^((29:ℝ)/10*(1-u))):=by
       have tj:0 ≤ Ù 3*M*L^4:=by positivity
       have:0 ≤ (300:ℝ)*L^4*max 1 (T^((29:ℝ)/10*(1-u))):=by positivity
       nlinarith[î a00 tj]
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma akr (tn R θ:ℝ):
  ü (3+tn*I) R θ=((3+R*Ő θ:ℝ):ℂ)+((tn+R*ľ θ:ℝ):ℂ)*I:=by
 apply Ὥ
 ·rw[akj]; simp[Complex.cos_ofReal_re]
 ·rw[𝓭]; simp[Complex.sin_ofReal_re]
lemma aeq (x:ℝ):Ñ (1+x^2) ≤ x^2:=by
 have:=Ϲ (show (0:ℝ)<1+x^2 by positivity)
 linarith
lemma aer:∃ E:ℝ,0<E∧∀ T:ℝ,Ù 8 ≤ T → ∀ z a1 a2:ℝ,
  1/2 ≤ z → z ≤ 1 → a1 ≤ a2 → ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) → 
  ∀ θ:ℝ,∫ j in a1..a2,
   Ñ (1+‖ć ⌈T⌉₊ (ü (3+j*I) (3-z) θ)‖^2) ≤ 
    E*Ñ T^4*max 1 (T^((29:ℝ)/10*(1-z))):=by
 obtain ⟨E,x9,hC⟩:=akp
 refine ⟨E,x9,λ T V z a1 a2 uu hs2 ha G θ ↦ ?_⟩
 obtain ⟨hT1,hL8⟩:=Ὧ V
 set R:=3-z with Y
 set u:=3+R*Ő θ with Z
 set c:=R*ľ θ with hc
 have bei:=Real.neg_one_le_cos θ
 have bcu:=Real.cos_le_one θ
 have aro:=sv θ
 have bcv:=Real.sin_le_one θ
 have hR2:2 ≤ R:=by rw[Y]; linarith
 have hR3:R ≤ 5/2:=by rw[Y]; linarith
 have x8:z ≤ u:=by rw[Z]; nlinarith
 have P:u ≤ 6:=by rw[Z]; nlinarith
 have Q:|c| ≤ R:=by
  rw[hc,Ἦ,Ċ (by linarith:(0:ℝ)<R)]
  exact mul_le_of_le_one_right (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
 have bcw:=abs_le.mp Q
 set X:=⌈T⌉₊
 have K:∀ j:ℝ,ü (3+j*I) R θ=(u:ℂ)+((j+c:ℝ):ℂ)*I:=by
  intro j; rw[akr]
 have te:∀ t:ℝ,6 ≤ |t| → (u:ℂ)+(t:ℂ)*I≠1:=by
  intro t W h
  have:=ĸ Complex.im h; simp at this
  rw[this] at W; simp at W; linarith
 have H:∀ j∈ἇ a1 a2,6 ≤ |j+c|:=by
  intro j B
  rw[Ἷ ha] at B
  rcases G with ⟨A,D⟩ | ⟨A,D⟩
  ·rw[Ċ (by linarith[B.1])]; linarith[B.1]
  ·rw[Ϟ (by linarith[B.2])]; linarith[B.2]
 have wv:è (λ j:ℝ ↦ ‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2)
   (ἇ a1 a2):=by
  have hcm:â (λ j:ℝ ↦ (u:ℂ)+((j+c:ℝ):ℂ)*I):=by fun_prop
  have wd:𝔦 (λ j:ℝ ↦ (u:ℂ)+((j+c:ℝ):ℂ)*I) (ἇ a1 a2)
    ({1}ᶜ:Set ℂ):=λ j B ↦ te _ (H j B)
  exact (((𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hcm.continuousOn wd).norm).pow 2
 have ax7:è (λ j:ℝ ↦ Ñ (1+‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2))
   (ἇ a1 a2):=
  p3 (Ἢ.add wv) (λ _ _ ↦ by positivity)
 simp_rw[K]
 calc ∫ j in a1..a2,Ñ (1+‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2)
    ≤  ∫ j in a1..a2,‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2:=
       ᾼ ha ax7.intervalIntegrable wv.intervalIntegrable
        (λ j _ ↦ aeq _)
  _ = ∫ t in (a1+c)..(a2+c),‖ć X ((u:ℂ)+(t:ℂ)*I)‖^2:=
      intervalIntegral.integral_comp_add_right (λ t:ℝ ↦ ‖ć X ((u:ℂ)+(t:ℂ)*I)‖^2) c
  _ ≤ E*Ñ T^4*max 1 (T^((29:ℝ)/10*(1-u))):=by
      apply hC T V u (a1+c) (a2+c) (by linarith) P (by linarith)
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩
       ·left; linarith
       ·right; linarith
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩ <;> linarith
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩ <;> linarith
  _ ≤ _:=by
      have J:1 ≤ T:=by linarith
      have:T^((29:ℝ)/10*(1-u)) ≤ T^((29:ℝ)/10*(1-z)):=
       ĺ J (by linarith)
      have N:max 1 (T^((29:ℝ)/10*(1-u))) ≤ max 1 (T^((29:ℝ)/10*(1-z))):=
       max_le_max ì this
      have:0 ≤ E*Ñ T^4:=by positivity
      exact î N this
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma w9 {S f:Set ℂ} (d:f.Finite) (h:S ⊆ f):
  ∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ ρ∈f,(Ï Î ρ:ℝ):=by
 have j:S.Finite:=d.subset h
 rw[Ϛ _ j,Ϛ _ d]
 apply Ŷ
 ·intro x g; rw[Ğ] at g ⊢; exact h g
 ·intro _ _ _; positivity
lemma 𝖝 (σ a1 a2:ℝ):
  {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1 ≤ ρ.im∧ρ.im ≤ a2}.Finite:=by
 apply ((Ü (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,-,tu,adr,ahn⟩
 refine ⟨?_,h0⟩
 rw[á,Ί]
 have j:ρ.re<1:=by
  by_contra h'; exact ὅ (not_lt.mp h') h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 have g:|ρ.im| ≤ |a1|+|a2|:=by
  rw[ö]
  constructor
  ·linarith[𝕲 a1,Ŕ a2]
  ·linarith[ὡ a2,Ŕ a1]
 linarith
set_option maxHeartbeats 2000000 in
lemma aks:∃ C2:ℝ,0<C2∧∀ T:ℝ,Ù 8 ≤ T → ∀ σ:ℝ,
  1/2+2/Ñ T ≤ σ → σ ≤ 1 → ∀ a1 a2:ℝ,a1+2 ≤ a2 → 
  ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) → 
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},
   (Ï Î ρ:ℝ) ≤ 
   C2*Ñ T^6*T^((29:ℝ)/10*(1-σ)):=by
 obtain ⟨G,x9,hC⟩:=aer
 refine ⟨9/2*(G*Ù 3+2),by positivity, ?_⟩
 intro T hT σ abi an7 a1 a2 ha y8
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 have ug:0<L:=by linarith
 set δ:=1/L with Y
 have ahu:0<δ:=by positivity
 have bej:δ ≤ 1/8:=by rw[Y,ħ ug (by norm_num)]; linarith
 have a43:2/L=2*δ:=by rw[Y]; ring
 rw[a43] at abi
 set K:=σ-δ with A
 set R:=3-K with hR
 set η:=å ((3-σ)*δ) with hη
 set r:=å ((3-σ)^2+η^2) with hr
 have bcx:2 ≤ 3-σ:=by linarith
 have bcy:3-σ ≤ 5/2:=by linarith
 have a44:η^2=(3-σ)*δ:=ᾲ (by positivity)
 have bek:0 ≤ η:=ϒ _
 have ank:η ≤ 1:=by
  rw[hη,show (1:ℝ)=å 1 by simp]
  exact ϝ (by nlinarith)
 have a01:δ ≤ η:=by
  rw[hη]
  apply 𝕵
  nlinarith
 have U:r^2=(3-σ)^2+η^2:=ᾲ (by positivity)
 have S:0<r:=ὀ.mpr (by positivity)
 have O:0<R:=by rw[hR,A]; linarith
 have hR3:R ≤ 3:=by rw[hR,A]; linarith
 have bel:R^2-r^2=(3-σ)*δ+δ^2:=by
  rw[U,a44,hR,A]; ring
 have ze:r<R:=by
  have:r^2<R^2:=by nlinarith
  exact (pow_lt_pow_iff_left₀ S.le O.le (by norm_num)).mp this
 have ur:δ/9 ≤ Ñ (R/r):=by
  have D:=ἠ (show 0<R/r by positivity)
  have B:1-(R/r)⁻¹=(R-r)/R:=by field_simp
  rw[B] at D
  have h3:(R-r)*(R+r)=R^2-r^2:=by ring
  have h4:δ/R ≤ R-r:=by
   rw[ĕ O]
   have:(R-r)*(R+r) ≤ (R-r)*(2*R):=by
    apply î (by linarith) (by linarith)
   nlinarith
  have h5:δ/9 ≤ (R-r)/R:=by
   rw[ħ (by norm_num) O]
   have:δ/R*R=δ:=by field_simp
   nlinarith
  linarith
 set X:ℕ:=⌈T⌉₊ with atu
 have hX1:(T:ℝ) ≤ X:=Ϡ T
 have hX2:2 ≤ X:=by
  have:(2:ℝ) ≤ X:=by linarith
  exact_mod_cast this
 have a02:1/2 ≤ K:=by rw[A]; linarith
 have a03:K ≤ 1:=by rw[A]; linarith
 have hQ:=hC T hT K a1 a2 a02 a03 (by linarith) y8
 have hci:=afl (X:=X) (σ:=σ) (η:=η) (r:=r) (R:=R) (a1:=a1) (a2:=a2)
  hX2 (ἰ ahu a01) S ze (by linarith)
  (by
   intro V Z
   rcases y8 with ⟨D,B⟩ | ⟨D,B⟩
   ·rw[Ċ (by linarith[Z.1])]; linarith[Z.1]
   ·rw[Ϟ (by linarith[Z.2])]; linarith[Z.2])
  (by
   intro V _ ρ h0 bcz tu um
   rw[á,Ņ]
   have w0:ρ.re<1:=by
    by_contra h'; exact ὅ (not_lt.mp h') h0
   have zr:‖ρ-(3+V*I)‖^2=(ρ.re-3)^2+(ρ.im-V)^2:=by
    rw[ ←  𝔶,Ή]; simp; ring
   have D:(ρ.re-3)^2 ≤ (3-σ)^2:=by nlinarith
   have B:(ρ.im-V)^2 ≤ η^2:=by
    rw[ ←  é]; exact Ĉ (Ŕ _) um 2
   have:‖ρ-(3+V*I)‖^2 ≤ r^2:=by rw[zr,U]; linarith
   exact (ὄ (ċ _) S.le (by norm_num)).mp this)
  (λ θ ↦ hQ θ)
 have uj:{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1} ⊆
   {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}:=by
  rintro ρ ⟨h0,D,B,h3,h4⟩
  exact ⟨h0,D,B,by linarith,by linarith⟩
 have u6:=w9 (𝖝 σ (a1+η) (a2-η)) uj
 set N:=∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},
  (Ï Î ρ:ℝ) with hN
 set W:=∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},
  (Ï Î ρ:ℝ) with hN'
 have hN0:0 ≤ N:=by
  rw[hN]; exact ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 have av7:(a2-a1)*(2/(X:ℝ)^2) ≤ 1:=by
  have D:a2-a1 ≤ 2*T+2:=by rcases y8 with ⟨D,B⟩ | ⟨D,B⟩ <;> linarith
  have B:2/(X:ℝ)^2 ≤ 2/T^2:=by
   apply Ş (by norm_num) (by positivity)
   exact Ĉ (by linarith) hX1 2
  have h3:(2*T+2)*(2/T^2) ≤ 1:=by
   rw[rp,ō (by positivity)]; nlinarith
  calc (a2-a1)*(2/(X:ℝ)^2) ≤ (2*T+2)*(2/T^2):=
        Ď D B (by positivity) (by linarith)
   _ ≤ 1:=h3
 have ua:0<T:=by linarith
 have hTe:T^((29:ℝ)/10*(1-K))=Ù ((29:ℝ)/10)*T^((29:ℝ)/10*(1-σ)):=by
  have e:(29:ℝ)/10*(1-K)=(29:ℝ)/10*(1-σ)+(29/10)*(1/L):=by
   rw[A,Y]; ring
  have B:T^((29:ℝ)/10*(1/L))=Ù ((29:ℝ)/10):=by
   have h:=y3 (T:=T) (by linarith)
   rw[ ←  hL] at h
   rw[Ŵ,Ε ua.le,h,Real.exp_one_rpow]
  rw[e,œ ua,B]; ring
 have ax8:1 ≤ T^((29:ℝ)/10*(1-σ)):=
  Ἠ (by linarith) (by linarith)
 have he3:Ù ((29:ℝ)/10) ≤ Ù 3:=Ŏ.mpr (by norm_num)
 have hE1:1 ≤ Ù ((29:ℝ)/10):=qe (by norm_num)
 set P:=T^((29:ℝ)/10*(1-σ)) with hP
 have ar0:max 1 (T^((29:ℝ)/10*(1-K))) ≤ Ù 3*P:=by
  rw[hTe]
  apply max_le
  ·nlinarith
  ·exact ą he3 (by linarith)
 have hL4:1 ≤ L^4:=Β (by linarith)
 have hQ':G*L^4*max 1 (T^((29:ℝ)/10*(1-K))) ≤ G*L^4*(Ù 3*P):=
  î ar0 (Ģ x9.le (by positivity))
 have bem:W*(2*η)*Ñ (R/r) ≤ G*L^4*(Ù 3*P)+1:=by
  have:=hci; linarith
 have aah:N*(2*δ^2/9) ≤ W*(2*η)*Ñ (R/r):=by
  have D:2*δ^2/9 ≤ 2*η*Ñ (R/r):=by
   have:2*δ*(δ/9) ≤ 2*η*Ñ (R/r):=
    Ď (by linarith) ur (by positivity) (by linarith)
   linarith[show 2*δ*(δ/9)=2*δ^2/9 by ring]
  have B:N*(2*δ^2/9) ≤ N*(2*η*Ñ (R/r)):=
   î D hN0
  have h3:N*(2*η*Ñ (R/r)) ≤ W*(2*η*Ñ (R/r)):=
   ą u6 (Ģ (by positivity) (by linarith))
  linarith[show W*(2*η)*Ñ (R/r)=W*(2*η*Ñ (R/r)) by ring]
 have a45:δ^2*L^2=1:=by rw[Y]; field_simp
 have hP1:1 ≤ L^4*P:=by nlinarith
 have uq:N*(2*δ^2/9) ≤ (G*Ù 3+2)*(L^4*P):=by
  have:G*L^4*(Ù 3*P)+1 ≤ (G*Ù 3+2)*(L^4*P):=by nlinarith
  linarith
 have J:=î uq (show (0:ℝ) ≤ 9/2*L^2 by positivity)
 have e1:9/2*L^2*(N*(2*δ^2/9))=N*(δ^2*L^2):=by ring
 rw[e1,a45,ĝ] at J
 calc N ≤ 9/2*L^2*((G*Ù 3+2)*(L^4*P)):=J
  _=9/2*(G*Ù 3+2)*L^6*P:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma 𝓶 (σ T:ℝ):
  {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}.Finite:=by
 apply (𝖝 σ (-T) T).subset
 rintro ρ ⟨h0,h1,h2,h3⟩
 exact ⟨h0,h1,h2,by linarith[𝕲 ρ.im],by linarith[ὡ ρ.im]⟩
lemma als:∃ Ct:ℝ,0<Ct∧∀ T:ℝ,Ù 8 ≤ T → 
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℝ) ≤ Ct *T*Ñ T:=by
 set S5:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ 5}
 set A:=∑ᶠ ρ∈S5,(Ï Î ρ:ℝ) with hK5
 have ben:0 ≤ A:=ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 refine ⟨A+108,by positivity,λ T hT ↦ ?_⟩
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 have ua:0<T:=by linarith
 set S:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} with J
 have H:S.Finite:=𝓶 0 T
 set F:=H.toFinset
 rw[Ϛ _ H]
 rw[ ←  gm F (λ ρ ↦ |ρ.im|<5)]
 have P:∑ ρ∈F.filter (λ ρ ↦ |ρ.im|<5),(Ï Î ρ:ℝ) ≤ A:=by
  have V:S5.Finite:=𝓶 0 5
  rw[hK5,Ϛ _ V]
  apply Ŷ
  ·intro ρ s8
   simp only[ú,F,Ğ,J,Ἄ] at s8
   rw[Ğ]
   exact ⟨s8.1.1,s8.1.2.1,s8.1.2.2.1,s8.2.le⟩
  ·intro _ _ _; positivity
 set N:=⌈T⌉₊ with an5
 have hN1:(N:ℝ)<T+1:=ἳ ua.le
 have hN2:T ≤ (N:ℝ):=Ϡ T
 have wd:∀ ρ∈F.filter (λ ρ ↦ ¬ |ρ.im|<5),
   ⌊ρ.im⌋∈𝔫 (-(N:ℤ)-1) (N:ℤ):=by
  intro ρ s8
  simp only[ú,F,Ğ,J,Ἄ] at s8
  have hb:=abs_le.mp s8.1.2.2.2
  rw[ē]
  constructor
  ·have E:((-(N:ℤ)-1:ℤ):ℝ) ≤ ρ.im:=by push_cast; linarith
   have:=Int.floor_mono E
   rw[Int.floor_intCast] at this
   omega
  ·have:(⌊ρ.im⌋:ℝ) ≤ N:=by linarith[pc ρ.im]
   exact_mod_cast this
 rw[ ←  ὢ wd]
 have yu:∀ k∈𝔫 (-(N:ℤ)-1) (N:ℤ),
   ∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<5)).filter (λ ρ ↦ ⌊ρ.im⌋=k),
    (Ï Î ρ:ℝ) ≤ 36*L:=by
  intro k O
  by_cases te:((F.filter (λ ρ ↦ ¬ |ρ.im|<5)).filter (λ ρ ↦ ⌊ρ.im⌋=k)).Nonempty
  swap
  ·rw[Finset.not_nonempty_iff_eq_empty.mp te,ῆ]; positivity
  obtain ⟨ρ0,yw⟩:=te
  simp only[ú,F,Ğ,J,Ἄ] at yw
  set t:ℝ:=(k:ℝ)+1/2 with ht
  have x1:=pc ρ0.im
  have hk2:=nt ρ0.im
  rw[yw.2] at x1 hk2
  have ht4:4 ≤ |t|:=by
   have Q:=yw.1.2
   push Not at Q
   rcases ų 0 ρ0.im with tj | X
   ·rw[ġ tj] at Q; rw[Ċ (by linarith)]; linarith
   ·rw[Ϟ X] at Q; rw[Ϟ (by linarith)]; linarith
  have W:|t| ≤ T+2:=by
   rw[ē] at O
   have E:((-(N:ℤ)-1:ℤ):ℝ) ≤ k:=by exact_mod_cast O.1
   have h2:(k:ℝ) ≤ N:=by exact_mod_cast O.2
   push_cast at E
   rw[ö]; constructor <;> linarith
  have G:=Ê.𝖓 ht4
  set B:={ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)}
  have U:B.Finite:=by
   apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
   rintro ρ ⟨h0,s8⟩; exact ⟨s8,h0⟩
  rw[Ϛ _ U] at G
  refine ī ?_ (G.trans ?_)
  ·apply Ŷ
   ·intro ρ s8
    simp only[ú,F,Ğ,J,Ἄ] at s8
    rw[Ğ]
    refine ⟨s8.1.1.1, ?_⟩
    rw[á,Ņ]
    have w0:ρ.re<1:=by
     by_contra h'; exact ὅ (not_lt.mp h') s8.1.1.1
    have Y:=pc ρ.im
    have hf2:=nt ρ.im
    rw[s8.2] at Y hf2
    have zr:‖ρ-((3/2:ℂ)+t *I)‖^2=(ρ.re-3/2)^2+(ρ.im-t)^2:=by
     rw[ ←  𝔶,Ή]; simp; ring
    have E:(ρ.re-3/2)^2 ≤ 9/4:=by nlinarith[s8.1.1.2.2.1]
    have h2:(ρ.im-t)^2 ≤ 1/4:=by rw[ht]; nlinarith
    have:‖ρ-((3/2:ℂ)+t *I)‖^2 ≤ (11/5)^2:=by rw[zr]; nlinarith
    exact (ὄ (ċ _) (by norm_num) (by norm_num)).mp this
   ·intro _ _ _; positivity
  ·
   have E:1800*t^2 ≤ T^3:=by
    have:t^2 ≤ (T+2)^2:=by
     rw[ ←  é]; exact Ĉ (Ŕ _) W 2
    nlinarith
   have h2:Ñ (1800*t^2) ≤ 3*L:=by
    have e:Ñ (T^3)=3*L:=by rw[ń,hL]; push_cast; ring
    rw[ ←  e]
    have t8:0<t^2:=by
     have:(0:ℝ)< |t|:=by linarith
     rw[ ←  é]; positivity
    exact ĥ (by positivity) E
   linarith
 have D:=đ yu
 rw[ķ,ᾴ,Ł] at D
 have hc:(((N:ℤ)+1-(-(N:ℤ)-1)).toNat:ℝ)=2*N+2:=by
  have:((N:ℤ)+1-(-(N:ℤ)-1))=((2*N+2:ℕ):ℤ):=by push_cast; ring
  rw[this,𝖃]; push_cast; ring
 rw[hc] at D
 have hTL:1 ≤ T*L:=by nlinarith
 have h3:(2*(N:ℝ)+2)*(36*L) ≤ 108*(T*L):=by nlinarith
 have h4:A ≤ A*(T*L):=by nlinarith
 calc _ ≤ A+(2*(N:ℝ)+2)*(36*L):=Ŝ P D
  _ ≤ A*(T*L)+108*(T*L):=by linarith
  _=(A+108)*T*L:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma xu {F:Finset ℂ} {f:Set ℂ} (d:f.Finite) (h:∀ ρ∈F,ρ∈f):
  ∑ ρ∈F,(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ ρ∈f,(Ï Î ρ:ℝ):=by
 rw[Ϛ _ d]
 apply Ŷ
 ·intro x g; rw[Ğ]; exact h x g
 ·intro _ _ _; positivity
lemma aes {T σ:ℝ} (A:Ù 8 ≤ T) (hσ:σ<1/2+2/Ñ T):
  T ≤ Ù 6*T^((29:ℝ)/10*(1-σ)):=by
 obtain ⟨k,B⟩:=Ὧ A
 have j:0<T:=by linarith
 set L:=Ñ T with F
 have f:0<L:=by linarith
 have E:(1:ℝ)-6/L ≤ (29:ℝ)/10*(1-σ):=by
  have:(29:ℝ)/10*(1-σ)>=(29:ℝ)/10*(1/2-2/L):=by nlinarith
  have G:6/L ≤ 6/8:=by rw[ħ f (by norm_num)]; linarith
  have e:(29:ℝ)/10*(1/2-2/L)=29/20-(29/5)*(1/L):=by ring
  have H:(6:ℝ)/L=6*(1/L):=by ring
  have C:1/L ≤ 1/8:=by rw[ħ f (by norm_num)]; linarith
  nlinarith[show (0:ℝ)<1/L by positivity]
 have D:T^((1:ℝ)-6/L)=T*Ù (-6):=by
  have d:=y3 (T:=T) (by linarith)
  rw[ ←  F] at d
  rw[rg j,Ϸ,show (6:ℝ)/L=6*(1/L) by ring,Ŵ (6:ℝ),
   Ε j.le,d,Real.exp_one_rpow,ᾃ,ὸ]
 have q:T^((1:ℝ)-6/L) ≤ T^((29:ℝ)/10*(1-σ)):=
  ĺ (by linarith) E
 rw[D] at q
 have z:Ù 6*Ù (-6)=1:=by rw[ ←  Į]; simp
 calc T=Ù 6*(T*Ù (-6)):=by rw[Ŵ T, ←  ϋ,z,Œ]
  _ ≤ _:=by gcongr
lemma ar1:∃ A:ℝ,A<3∧∃ B C:ℝ,∀ σ T:ℝ,2 ≤ T → 
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℝ)) ≤ C*T^(A*(1-σ))*Ñ T^B:=by
 obtain ⟨Q,hC2,Z⟩:=aks
 obtain ⟨z,hCt,a46⟩:=als
 set S8:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ Ù 8}
 have V:S8.Finite:=𝓶 0 (Ù 8)
 set G:=∑ᶠ ρ∈S8,(Ï Î ρ:ℝ) with W
 have beo:0 ≤ G:=ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 refine ⟨29/10,by norm_num,6,10*G+Ù 6*z+2*Q,λ σ T hT ↦ ?_⟩
 set C:=10*G+Ù 6*z+2*Q with hC
 have x9:0 ≤ C:=by positivity
 set S:={ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} with hS
 have agw:S.Finite:=𝓶 σ T
 have ua:0<T:=by linarith
 have aax:0 ≤ Ñ T:=ĵ (by linarith)
 have hB:Ñ T^(6:ℝ)=Ñ T^(6:ℕ):=by
  rw[show (6:ℝ)=((6:ℕ):ℝ) by norm_num,ϊ]
 rw[hB]
 by_cases U:1 ≤ σ
 ·
  have ayb:S=∅:=by
   ext ρ
   simp only[hS,Ἄ,Set.mem_empty_iff_false,iff_false]
   rintro ⟨D,E,-,-⟩
   exact ὅ (by linarith) D
  rw[ayb,finsum_mem_empty]
  positivity
 push Not at U
 have hP1:1 ≤ T^((29:ℝ)/10*(1-σ)):=Ἠ (by linarith) (by linarith)
 rcases Ῐ T (Ù 8) with hTs | H
 ·
  have E:∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ G:=by
   rw[W]
   apply w9 V
   rintro ρ ⟨D,E,q,M⟩
   exact ⟨D,q.le,q,by linarith⟩
  have hl2:(1:ℝ)/10 ≤ Ñ T^6:=by
   have:=ὠ
   have q:Ñ 2 ≤ Ñ T:=ĥ (by norm_num) hT
   have:(0.69:ℝ)^6 ≤ Ñ T^6:=Ĉ (by norm_num) (by linarith) 6
   have M:(1:ℝ)/10 ≤ (0.69:ℝ)^6:=by norm_num
   linarith
  have R:10*G ≤ C:=by rw[hC]; have:=ĳ 6; nlinarith
  calc _ ≤ G:=E
   _=10*G*(1/10):=by ring
   _ ≤ C*(T^((29:ℝ)/10*(1-σ))*Ñ T^6):=by
       apply Ď R _ (by norm_num) x9
       nlinarith
   _=_:=by ring
 obtain ⟨hT1,hL8⟩:=Ὧ H
 set L:=Ñ T with hL
 have hL6:1 ≤ L^6:=Β (by linarith)
 have hX:1 ≤ L^6*T^((29:ℝ)/10*(1-σ)):=by nlinarith
 rcases Ῐ σ (1/2+2/L) with a47 | Y
 ·
  have E:∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ 
    ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
     (Ï Î ρ:ℝ):=by
   apply w9 (𝓶 0 T)
   rintro ρ ⟨D,E,q,M⟩
   exact ⟨D,q.le,q,M⟩
  have q:=a46 T H
  have M:=aes H a47
  have hLL:L ≤ L^6:=by
   have:1 ≤ L^5:=Β (by linarith)
   nlinarith
  have h4:z *T*L ≤ (Ù 6*z)*(T^((29:ℝ)/10*(1-σ))*L^6):=by
   have h5:z *T ≤ z *(Ù 6*T^((29:ℝ)/10*(1-σ))):=
    î M hCt.le
   have h6:z *T*L ≤ z *(Ù 6*T^((29:ℝ)/10*(1-σ)))*L^6:=
    Ď h5 hLL (by linarith) (by positivity)
   linarith[show z *(Ù 6*T^((29:ℝ)/10*(1-σ)))*L^6=
    (Ù 6*z)*(T^((29:ℝ)/10*(1-σ))*L^6) by ring]
  have hCe:Ù 6*z ≤ C:=by rw[hC]; linarith
  calc _ ≤ z *T*L:=E.trans q
   _ ≤ (Ù 6*z)*(T^((29:ℝ)/10*(1-σ))*L^6):=h4
   _ ≤ C*(T^((29:ℝ)/10*(1-σ))*L^6):=
       ą hCe (by positivity)
   _=_:=by ring
 ·
  set F:=agw.toFinset
  rw[Ϛ _ agw]
  rw[ ←  gm F (λ ρ ↦ |ρ.im|<10)]
  rw[ ←  gm (F.filter (λ ρ ↦ ¬ |ρ.im|<10))
   (λ ρ ↦ 0<ρ.im)]
  have u3:∀ ρ∈F,Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T:=by
   intro ρ s8; rw[Ğ] at s8; exact s8
  have aah:∑ ρ∈F.filter (λ ρ ↦ |ρ.im|<10),(Ï Î ρ:ℝ) ≤ G:=by
   rw[W]
   apply xu V
   intro ρ s8
   rw[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1
   have:(10:ℝ) ≤ Ù 8:=by
    have:=(Ὧ (le_refl (Ù 8))).1; linarith
   exact ⟨D,q.le,q,by linarith[s8.2]⟩
  have tj:=Z T H σ Y U.le 9 (T+1) (by linarith) (Or.inl ⟨ì,ì⟩)
  have ae9:=Z T H σ Y U.le (-(T+1)) (-9) (by linarith) (Or.inr ⟨ì,ì⟩)
  have hp:∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<10)).filter (λ ρ ↦ 0<ρ.im),
    (Ï Î ρ:ℝ) ≤ Q*L^6*T^((29:ℝ)/10*(1-σ)):=by
   refine ī (xu (𝖝 σ (9+1) (T+1-1)) ?_) tj
   intro ρ s8
   simp only[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1.1
   have J:=s8.1.2
   push Not at J
   rw[Ċ s8.2] at J M
   exact ⟨D,E,q,by linarith,by linarith⟩
  have hn:∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<10)).filter (λ ρ ↦ ¬ 0<ρ.im),
    (Ï Î ρ:ℝ) ≤ Q*L^6*T^((29:ℝ)/10*(1-σ)):=by
   refine ī (xu (𝖝 σ (-(T+1)+1) (-9-1)) ?_) ae9
   intro ρ s8
   simp only[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1.1
   have J:=s8.1.2
   push Not at J
   have a06:ρ.im ≤ 0:=by have:=s8.2; push Not at this; exact this
   rw[abs_of_nonpos a06] at J M
   exact ⟨D,E,q,by linarith,by linarith⟩
  have R:G+2*Q ≤ C:=by
   rw[hC]; have:=ĳ 6; nlinarith
  calc _ ≤ G+(Q*L^6*T^((29:ℝ)/10*(1-σ))+
        Q*L^6*T^((29:ℝ)/10*(1-σ))):=Ŝ aah (Ŝ hp hn)
   _ ≤ (G+2*Q)*(L^6*T^((29:ℝ)/10*(1-σ))):=by nlinarith
   _ ≤ C*(L^6*T^((29:ℝ)/10*(1-σ))):=
       ą R (by positivity)
   _=_:=by ring
end É
namespace É
def alu:Prop:=∃ A:ℝ,A<3∧∃ B C:ℝ,∀ σ T:ℝ,2 ≤ T → 
    (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
     (Ï Î ρ:ℝ)) ≤ C*T^(A*(1-σ))*Ñ T^B
lemma aql:alu:=ar1
end É
end
section
namespace Á
open Complex Set Filter Topology intervalIntegral MeasureTheory
open scoped Interval Real
noncomputable def ϳ (f:ℂ → ℂ) (a b c d:ℝ):ℂ:=
 (∫ σ:ℝ in a..b,f (σ+c*I))-(∫ σ:ℝ in a..b,f (σ+d*I))
  + I*(∫ t:ℝ in c..d,f (b+t *I))-I*(∫ t:ℝ in c..d,f (a+t *I))
lemma yl {f:ℂ → ℂ} {a b c d:ℝ}
  (j:à ℂ f ([[a,b]] ×ℂ [[c,d]])):ϳ f a b c d=0:=by
 have:=integral_boundary_rect_eq_zero_of_differentiableOn f (a+c*I) (b+d*I)
  (by simpa using j)
 simpa [ϳ,ύ] using this
lemma agx (z w:ℂ) (t:ℝ):ÿ (λ t:ℝ ↦ z+t *w) w t:=by
 have:=((𝔮 t).ofReal_comp.mul_const w).const_add z
 simpa using this
lemma 𝖒 {z w:ℂ} {u v:ℝ} (k:∀ t∈[[u,v]],z+t *w∈slitPlane):
  ∫ t in u..v,w/(z+t *w)=log (z+v*w)-log (z+u*w):=by
 have B:∀ t∈[[u,v]],z+t *w≠0:=λ t j ↦ slitPlane_ne_zero (k t j)
 apply Ą
 ·intro t j
  have F:=(Complex.hasDerivAt_log (k t j)).comp t (agx z w t)
  have E:w/(z+t *w)=(z+t *w)⁻¹*w:=by rw[div_eq_inv_mul]
  rw[E]; exact F
 ·apply ᾦ
  exact Ἢ.div (by fun_prop) B
lemma z8 {z:ℂ} (h:0<z.im):log z-log (-z)=π*I:=by
 apply Ὥ <;> simp[Complex.log_re,Complex.log_im,arg_neg_eq_arg_sub_pi_of_im_pos h]
lemma z9 {z:ℂ} (h:z.im<0):log z-log (-z)=-(π*I):=by
 apply Ὥ <;> simp[Complex.log_re,Complex.log_im,arg_neg_eq_arg_add_pi_of_im_neg h]
lemma agy {a b c d:ℝ} {p:ℂ} (K:a<p.re) (N:p.re<b) (J:c<p.im)
  (M:p.im<d):ϳ (λ s ↦ 1/(s-p)) a b c d=2*π*I:=by
 set j:ℂ:=a+c*I-p
 set q:ℂ:=b+c*I-p
 set A:ℂ:=b+d*I-p
 set k:ℂ:=a+d*I-p
 have F:∫ σ:ℝ in a..b,1/((σ:ℂ)+c*I-p)=log q-log j:=by
  have:=𝖒 (z:=c*I-p) (w:=1) (u:=a) (v:=b) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; right; simp; intro h; linarith)
  have e:(λ σ:ℝ ↦ 1/((σ:ℂ)+c*I-p))=λ σ:ℝ ↦ 1/(c*I-p+σ*1):=by
   funext σ; congr 1; ring
  rw[e,this]
  congr 2 <;> ring
 have E:∫ σ:ℝ in a..b,1/((σ:ℂ)+d*I-p)=log A-log k:=by
  have:=𝖒 (z:=d*I-p) (w:=1) (u:=a) (v:=b) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; right; simp; intro h; linarith)
  have e:(λ σ:ℝ ↦ 1/((σ:ℂ)+d*I-p))=λ σ:ℝ ↦ 1/(d*I-p+σ*1):=by
   funext σ; congr 1; ring
  rw[e,this]
  congr 2 <;> ring
 have C:∫ t:ℝ in c..d,1/((b:ℂ)+t *I-p)=-I*(log A-log q):=by
  have:=𝖒 (z:=b-p) (w:=I) (u:=c) (v:=d) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; left; simp; linarith)
  have e:(λ t:ℝ ↦ 1/((b:ℂ)+t *I-p))=λ t:ℝ ↦ -I*(I/(b-p+t *I)):=by
   funext t; rw[ ←  Ὢ,neg_mul,I_mul_I,neg_neg]; congr 1; ring
  rw[e,ὥ,this]
  congr 3 <;> simp only[q,A] <;> ring
 have H:∫ t:ℝ in c..d,1/((a:ℂ)+t *I-p)=-I*(log (-k)-log (-j)):=by
  have:=𝖒 (z:=p-a) (w:=-I) (u:=c) (v:=d) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; left; simp; linarith)
  have e:(λ t:ℝ ↦ 1/((a:ℂ)+t *I-p))=
    λ t:ℝ ↦ -I*(-I/(p-a+t *-I)):=by
   funext t
   rw[ ←  Ὢ,neg_mul_neg,I_mul_I,ᾧ, ←  𝖇]
   congr 1; ring
  rw[e,ὥ,this]
  congr 3 <;> simp only[j,k] <;> ring
 have D:log k-log (-k)=π*I:=z8 (by simp[k]; linarith)
 have G:log j-log (-j)=-(π*I):=z9 (by simp[j]; linarith)
 simp only[ϳ]
 rw[F,E,C,H]
 linear_combination D-G+(log (-k)-log (-j)-(log A-log q))*I_mul_I
lemma ὔ {f g:ℂ → ℂ} {R:Set ℂ} (P:Finset ℂ) (r:ℂ → ℂ) {γ:ℝ → ℂ}
  (xe:â γ) {u v:ℝ} (z:∀ t∈[[u,v]],γ t∈R)
  (j:∀ t∈[[u,v]],∀ p∈P,γ t≠p) (C:è g R)
  (B:∀ s∈R,s∉P → f s=g s+∑ p∈P,r p/(s-p)):
  ∫ t in u..v,f (γ t)=(∫ t in u..v,g (γ t))+∑ p∈P,r p*∫ t in u..v,1/(γ t-p):=by
 have E:∫ t in u..v,f (γ t)=∫ t in u..v,(g (γ t)+∑ p∈P,r p/(γ t-p)):=
  integral_congr (λ t k ↦ B _ (z t k) (λ D ↦ j t k _ D rfl))
 have q:∀ p∈P,ø (λ t ↦ r p/(γ t-p)) Ė u v:=by
  intro p A
  apply ᾦ
  exact Ἢ.div (xe.continuousOn.sub Ἢ)
   (λ t k ↦ İ.mpr (j t k p A))
 rw[E,pl,intervalIntegral.integral_finsetSum q]
 ·congr 1
  apply û rfl
  intro p _
  rw[ ←  ὥ]
  congr 1; funext t; rw[ᾥ]
 ·exact (C.comp xe.continuousOn z).intervalIntegrable
 ·apply ᾦ
  apply continuousOn_finsetSum
  intro p A
  exact Ἢ.div (xe.continuousOn.sub Ἢ)
   (λ t k ↦ İ.mpr (j t k p A))
lemma w7 {f g:ℂ → ℂ} {a b c d:ℝ} (P:Finset ℂ) (r:ℂ → ℂ)
  (C:∀ p∈P,a<p.re∧p.re<b∧c<p.im∧p.im<d)
  (G:è g ([[a,b]] ×ℂ [[c,d]]))
  (x:∀ s∈[[a,b]] ×ℂ [[c,d]],s∉P → f s=g s+∑ p∈P,r p/(s-p)):
  ϳ f a b c d=ϳ g a b c d+2*π*I*∑ p∈P,r p:=by
 have A:∀ τ:ℝ,â λ σ:ℝ ↦ (σ:ℂ)+τ*I:=λ τ ↦ by fun_prop
 have D:∀ τ:ℝ,â λ t:ℝ ↦ (τ:ℂ)+t *I:=λ τ ↦ by fun_prop
 have O:=ὔ P r (A c) (u:=a) (v:=b)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ im h; simp at this; linarith[(C p j).2.2.1]) G x
 have N:=ὔ P r (A d) (u:=a) (v:=b)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ im h; simp at this; linarith[(C p j).2.2.2]) G x
 have J:=ὔ P r (D b) (u:=c) (v:=d)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ re h; simp at this; linarith[(C p j).2.1]) G x
 have U:=ὔ P r (D a) (u:=c) (v:=d)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ re h; simp at this; linarith[(C p j).1]) G x
 have H:∀ p∈P,(∫ σ:ℝ in a..b,1/((σ:ℂ)+c*I-p))
   - (∫ σ:ℝ in a..b,1/((σ:ℂ)+d*I-p))
   + I*(∫ t:ℝ in c..d,1/((b:ℂ)+t *I-p))
   - I*(∫ t:ℝ in c..d,1/((a:ℂ)+t *I-p))=2*π*I:=by
  intro p j
  obtain ⟨S,Q,M,K⟩:=C p j
  have:=agy S Q M K
  simpa [ϳ] using this
 simp only[ϳ]
 rw[O,N,J,U]
 have E:(∑ p∈P,r p*∫ σ:ℝ in a..b,1/((σ:ℂ)+c*I-p))
   - (∑ p∈P,r p*∫ σ:ℝ in a..b,1/((σ:ℂ)+d*I-p))
   + I*(∑ p∈P,r p*∫ t:ℝ in c..d,1/((b:ℂ)+t *I-p))
   - I*(∑ p∈P,r p*∫ t:ℝ in c..d,1/((a:ℂ)+t *I-p))
   = 2*π*I*∑ p∈P,r p:=by
  rw[Ħ,Ħ, ←  Ἡ, ←  ἁ,
    ←  Ἡ,Ħ]
  apply û rfl
  intro p j
  linear_combination r p*H p j
 linear_combination E
noncomputable def Ō (y c T:ℝ):ℂ:=
 ∫ t:ℝ in (-T)..T,(y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)
lemma zg {y:ℝ} (j:0<y) (k:y≠1) (u v:ℝ):
  ∫ σ in u..v,y^σ=(y^v-y^u)/Ñ y:=by
 have B:Ñ y≠0:=by
  intro h
  rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact k h; linarith]
 rw[Ą (f:=λ σ ↦ y^σ/Ñ y)]
 ·ring
 ·intro σ _
  have:=((Real.hasStrictDerivAt_const_rpow j σ).hasDerivAt).div_const (Ñ y)
  rwa[Ὢ,div_self B,ĝ] at this
 ·exact (Χ.rpow 𝕸 λ _ ↦ Or.inl j.ne').intervalIntegrable _ _
lemma ᾘ {y:ℝ} (g:0<y) (s:ℂ) (B:ℝ) (f:0<B) (d:B ≤ ‖s‖):
  ‖(y:ℂ)^s/s‖ ≤ y^s.re/B:=by
 rw[ź,ῠ g]
 exact Ş (by positivity) f d
lemma 𝖍 {y:ℝ} (q:0<y) (C:y≠1) {u v τ:ℝ} (A:u ≤ v)
  (B:τ≠0):
  ‖∫ σ:ℝ in u..v,(y:ℂ)^((σ:ℂ)+τ*I)/((σ:ℂ)+τ*I)‖ ≤ 
   (y^v-y^u)/(|τ| *Ñ y):=by
 have j:0< |τ|:=ῥ.mpr B
 calc _ ≤ ∫ σ in u..v,y^σ/|τ|:=by
       apply 𝕿 A
       ·refine Û (λ σ _ ↦ ?_)
        have:=ᾘ q ((σ:ℂ)+τ*I) |τ| j (by
         have:=ň ((σ:ℂ)+τ*I); simpa using this)
        simpa using this
       ·exact ((Χ.rpow 𝕸 λ _ ↦ Or.inl q.ne').div_const
         _).intervalIntegrable _ _
  _ = (y^v-y^u)/(|τ| *Ñ y):=by
      rw[pk,zg q C]
      field_simp
lemma 𝓣 {y c T:ℝ} (E:0<y) (G:y<1) (Z:0<c) (M:0<T):
  ‖Ō y c T‖ ≤ 2*y^c/(T*(-Ñ y)):=by
 have hL:Ñ y<0:=Real.log_neg E G
 set f:ℂ → ℂ:=λ s ↦ (y:ℂ)^s/s
 have A:∀ U,c<U → ‖Ō y c T‖ ≤ 2*y^c/(T*(-Ñ y))+2*T/U:=by
  intro U D
  have C:0<U:=Z.trans D
  have F:ϳ f c U (-T) T=0:=by
   apply yl
   intro s N
   rw[ė] at N
   have Q:c ≤ s.re:=by
    have:=N.1; rw[Ā D.le] at this; exact this.1
   have W:s≠0:=λ h ↦ by rw[h] at Q; simp at Q; linarith
   apply ὼ
   apply 𝖉 _ ū W
   exact (ū).const_cpow (Or.inl (by exact_mod_cast E.ne'))
  simp only[ϳ,f] at F
  have Y:I*Ō y c T=(∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+(-T:ℝ)*I)/
    ((σ:ℂ)+(-T:ℝ)*I))-(∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+T*I)/
    ((σ:ℂ)+T*I))+I*∫ t:ℝ in (-T)..T,(y:ℂ)^((U:ℂ)+t *I)/
    ((U:ℂ)+t *I):=by
   unfold Ō; linear_combination -F
  have hB:=𝖍 E G.ne D.le (τ:=-T) (by linarith)
  have S:=𝖍 E G.ne D.le (τ:=T) (by linarith)
  have V:‖∫ t:ℝ in (-T)..T,(y:ℂ)^((U:ℂ)+t *I)/((U:ℂ)+t *I)‖ ≤ 
    1/U*|T-(-T)|:=by
   apply gs
   intro t _
   have:=ᾘ E ((U:ℂ)+t *I) U C (by
    have:=ϡ ((U:ℂ)+t *I); simp at this
    rw[Ċ C] at this; exact this)
   refine this.trans ?_
   simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
    ŵ]
   gcongr
   exact Real.rpow_le_one E.le G.le C.le
  have X:|T-(-T)|=2*T:=by rw[Ċ (by linarith)]; ring
  rw[X] at V
  have K:‖Ō y c T‖=‖I*Ō y c T‖:=by simp
  rw[K,Y]
  have h1:=Ũ ((∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+(-T:ℝ)*I)/
    ((σ:ℂ)+(-T:ℝ)*I))) (∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+T*I)/
    ((σ:ℂ)+T*I))
  have h2:=Ś ((∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+(-T:ℝ)*I)/
    ((σ:ℂ)+(-T:ℝ)*I))-(∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+T*I)/
    ((σ:ℂ)+T*I))) (I*∫ t:ℝ in (-T)..T,(y:ℂ)^((U:ℂ)+t *I)/
    ((U:ℂ)+t *I))
  rw[ĉ,ᾱ,Œ] at h2
  have J:|(-T)|=T:=by rw[ſ,Ċ M]
  have H:|T|=T:=Ċ M
  rw[J] at hB; rw[H] at S
  have hyU:0 ≤ y^U:=by positivity
  have e1:(y^U-y^c)/(T*Ñ y) ≤ y^c/(T*(-Ñ y)):=by
   have hd:0<T*(-Ñ y):=by nlinarith
   rw[show (y^U-y^c)/(T*Ñ y)=(y^c-y^U)/(T*(-Ñ y)) by
    rw[ ←  neg_div_neg_eq]; ring_nf]
   exact ř (by linarith) hd.le
  have e2:2*y^c/(T*(-Ñ y))=y^c/(T*(-Ñ y))+
    y^c/(T*(-Ñ y)):=by ring
  have e3:1/U*(2*T)=2*T/U:=by ring
  linarith
 apply ge_of_tendsto (f:=λ U ↦ 2*y^c/(T*(-Ñ y))+2*T/U) (x:=Ć)
 ·have:=(ί (x:=2*y^c/(T*(-Ñ y)))).add
   ((ί (x:=2*T)).div_atTop tendsto_id)
  simpa using this
 ·filter_upwards[eventually_gt_atTop c] with U D using A U D
lemma Ὸ {y c T:ℝ} (G:1<y) (hc:0<c) (H:0<T):
  ‖Ō y c T-2*π‖ ≤ 2*y^c/(T*Ñ y):=by
 have F:0<y:=by linarith
 have hL:0<Ñ y:=ϑ G
 have V:(y:ℂ)≠0:=by exact_mod_cast F.ne'
 set f:ℂ → ℂ:=λ s ↦ (y:ℂ)^s/s
 set g:ℂ → ℂ:=dslope (λ s ↦ (y:ℂ)^s) 0
 have hgd:ç ℂ g:=by
  have:à ℂ g univ:=(differentiableOn_dslope 𝔨).mpr
   (λ z _ ↦ ((ū).const_cpow (Or.inl V)).differentiableWithinAt)
  exact λ z ↦ (this z (mem_univ z)).differentiableAt 𝔨
 have C:∀ U,0<U → 
   ‖Ō y c T-2*π‖ ≤ 2*y^c/(T*Ñ y)+2*T/U:=by
  intro U E
  have D:=w7 (f:=f) (g:=g) (a:=-U) (b:=c) (c:=-T) (d:=T)
   {0} (λ _ ↦ 1)
   (by
    intro p Y; rw[nx] at Y; subst Y
    simp only[zero_re,zero_im]; exact ⟨by linarith,hc,by linarith,H⟩)
   hgd.continuous.continuousOn
   (by
    intro s _ X
    rw[nx] at X
    simp only[f,g,nw]
    rw[ti _ X,q8,cpow_zero]
    simp only[Ϻ]
    rw[ ←  add_div,sub_add_cancel])
  have Q:ϳ g (-U) c (-T) T=0:=yl hgd.differentiableOn
  rw[Q,ϟ,nw] at D
  simp only[ϳ,f] at D
  set B:=∫ σ:ℝ in (-U)..c,(y:ℂ)^((σ:ℂ)+((-T:ℝ):ℂ)*I)/
      ((σ:ℂ)+((-T:ℝ):ℂ)*I)
  set N:=∫ σ:ℝ in (-U)..c,(y:ℂ)^((σ:ℂ)+(T:ℂ)*I)/((σ:ℂ)+(T:ℂ)*I)
  set M:=∫ t:ℝ in (-T)..T,(y:ℂ)^(((-U:ℝ):ℂ)+t *I)/(((-U:ℝ):ℂ)+t *I)
  have hP:I*(Ō y c T-2*π)=N-B+I*M:=by
   unfold Ō; linear_combination D
  have hB:=𝖍 F G.ne' (u:=-U) (v:=c) (by linarith) (τ:=-T)
   (by linarith)
  have z1:=𝖍 F G.ne' (u:=-U) (v:=c) (by linarith) (τ:=T)
   (by linarith)
  have K:‖M‖ ≤ 1/U*|T-(-T)|:=by
   apply gs
   intro t _
   have:=ᾘ F (((-U:ℝ):ℂ)+t *I) U E (by
    have:=ϡ (((-U:ℝ):ℂ)+t *I); simp at this
    rw[Ċ E] at this; simpa using this)
   refine this.trans ?_
   simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
    ŵ]
   gcongr
   exact Ῡ G.le (by linarith)
  have xj:|T-(-T)|=2*T:=by rw[Ċ (by linarith)]; ring
  rw[xj] at K
  have R:|(-T)|=T:=by rw[ſ,Ċ H]
  have J:|T|=T:=Ċ H
  rw[R] at hB; rw[J] at z1
  have S:‖Ō y c T-2*π‖=‖I*(Ō y c T-2*π)‖:=by simp
  rw[S,hP]
  have h1:=Ũ N B
  have h2:=Ś (N-B) (I*M)
  rw[ĉ,ᾱ,Œ] at h2
  have hyU:0<y^(-U):=by positivity
  have e1:(y^c-y^(-U))/(T*Ñ y) ≤ y^c/(T*Ñ y):=
   ř (by linarith) (by positivity)
  have e2:2*y^c/(T*Ñ y)=y^c/(T*Ñ y)+
    y^c/(T*Ñ y):=by ring
  have e3:1/U*(2*T)=2*T/U:=by ring
  linarith
 apply ge_of_tendsto (f:=λ U ↦ 2*y^c/(T*Ñ y)+2*T/U) (x:=Ć)
 ·have:=(ί (x:=2*y^c/(T*Ñ y))).add
   ((ί (x:=2*T)).div_atTop tendsto_id)
  simpa using this
 ·filter_upwards[eventually_gt_atTop 0] with U Z using C U Z
lemma v9 {y c:ℝ} (j:0<y) (k:0<c):
  â λ t:ℝ ↦ (y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I):=by
 have g:(y:ℂ)≠0:=by exact_mod_cast j.ne'
 apply Continuous.div
 ·exact Continuous.const_cpow (by fun_prop) (Or.inl g)
 ·fun_prop
 ·intro t h
  have:=ĸ re h
  simp at this; linarith
lemma w1 {y c:ℝ} (j:0<y) (q:0<c) (t:ℝ):
  ‖(y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)‖ ≤ 2*y^c/(c+|t|):=by
 have f:=ϡ ((c:ℂ)+t *I)
 have k:=ň ((c:ℂ)+t *I)
 simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
  ŵ,add_im,mul_im,ϟ] at f k
 rw[Ċ q] at f
 have:=ᾘ j ((c:ℂ)+t *I) ((c+|t|)/2) (by positivity) (by linarith)
 simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
  ŵ] at this
 calc _ ≤ y^c/((c+|t|)/2):=this
  _=2*y^c/(c+|t|):=by rw[𝔱]; ring
lemma ym {c T K:ℝ} (q:0<c) (k:0 ≤ T):
  ∫ t in (0:ℝ)..T,K/(c+t)=K*(Ñ (c+T)-Ñ c):=by
 rw[Ą (f:=λ t ↦ K*Ñ (c+t))]
 ·simp only[ŵ]; ring
 ·intro t j
  rw[Ā k] at j
  have h:=(((hasDerivAt_id' t).const_add c).log (by linarith[j.1])).const_mul K
  exact h.congr_deriv (by ring)
 ·apply ᾦ
  apply Ἢ.div (by fun_prop)
  intro t j
  rw[Ā k] at j
  linarith[j.1]
lemma aoo {y c T:ℝ} (D:0<y) (q:0<c) (C:0 ≤ T):
  ‖Ō y c T‖ ≤ 4*y^c*(Ñ (c+T)-Ñ c):=by
 set F:ℝ → ℂ:=λ t ↦ (y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)
 have hF:â F:=v9 D q
 have H:Ō y c T=(∫ t in (0:ℝ)..T,F (-t))+∫ t in (0:ℝ)..T,F t:=by
  have E:= oc (a:=0) (b:=T) F
  simp only[𝕶] at E
  rw[E]
  unfold Ō
  rw[gz (hF.intervalIntegrable _ _)
   (hF.intervalIntegrable _ _)]
 have k:∀ G:ℝ → ℂ,(∀ t,0 ≤ t → ‖G t‖ ≤ 2*y^c/(c+t)) → 
   ‖∫ t in (0:ℝ)..T,G t‖ ≤ 2*y^c*(Ñ (c+T)-Ñ c):=by
  intro G J
  rw[ ←  ym q C]
  apply 𝕿 C
  ·exact Û (λ t j ↦ J t j.1.le)
  ·apply ᾦ
   apply Ἢ.div (by fun_prop)
   intro t j
   rw[Ā C] at j
   linarith[j.1]
 have L:=k (λ t ↦ F (-t)) (λ t j ↦ by
  have:=w1 D q (-t)
  rwa[ſ,ġ j] at this)
 have K:=k F (λ t j ↦ by
  have:=w1 D q t
  rwa[ġ j] at this)
 rw[H]
 calc _ ≤ ‖∫ t in (0:ℝ)..T,F (-t)‖+‖∫ t in (0:ℝ)..T,F t‖:=Ś _ _
  _ ≤ _:=by linarith
open ArithmeticFunction
export Ê (ux)
lemma z2 {a:ℝ} (c:0<a):ä λ n:ℕ ↦ (n:ℝ)^(-(1+a)):=
 ᾤ.mpr (by linarith)
lemma aku {a:ℝ} (c:0<a):∑' n:ℕ,(n:ℝ)^(-(1+a)) ≤ 1+1/a:=
 lh (λ n ↦ by positivity) (ux c)
lemma w8 {δ:ℝ} (B:0<δ) (n:ℕ):
  Λ n*(n:ℝ)^(-(1+δ)) ≤ 2/δ*(n:ℝ)^(-(1+δ/2)):=by
 rcases ό n with rfl | k
 ·simp only[mw,ql,þ]; positivity
 have j:(0:ℝ)<n:=by exact_mod_cast k
 have A:Λ n ≤ (n:ℝ)^(δ/2)/(δ/2):=
  vonMangoldt_le_log.trans (np j.le (by linarith))
 have z:(n:ℝ)^(δ/2)*(n:ℝ)^(-(1+δ))=(n:ℝ)^(-(1+δ/2)):=by
  rw[ ←  œ j]; ring_nf
 calc Λ n*(n:ℝ)^(-(1+δ)) ≤ (n:ℝ)^(δ/2)/(δ/2)*(n:ℝ)^(-(1+δ)):=
       ą A (by positivity)
  _=2/δ*(n:ℝ)^(-(1+δ/2)):=by rw[ ←  z,𝔱]; ring
lemma vg {δ:ℝ} (c:0<δ):
  ä λ n:ℕ ↦ Λ n*(n:ℝ)^(-(1+δ)):=
 ὖ (λ n ↦ Ģ ò (by positivity))
  (w8 c) ((z2 (half_pos c)).mul_left _)
lemma aan {δ:ℝ} (j:0<δ):
  ∑' n:ℕ,Λ n*(n:ℝ)^(-(1+δ)) ≤ 2/δ*(1+2/δ):=by
 calc _ ≤ ∑' n:ℕ,2/δ*(n:ℝ)^(-(1+δ/2)):=
       𝕱 (w8 j) (vg j)
        ((z2 (half_pos j)).mul_left _)
  _=2/δ*∑' n:ℕ,(n:ℝ)^(-(1+δ/2)):=𝕮
  _ ≤ 2/δ*(1+2/δ):=by
      have:=aku (half_pos j)
      rw[one_div_div] at this
      exact î this (by positivity)
lemma aas {x:ℝ} (j:0 ≤ x) (n:ℕ) (s:ℂ):
  ((x/n:ℝ):ℂ)^s=(x:ℂ)^s/(n:ℂ)^s:=by
 rw[ofReal_div,div_cpow_ofReal_nonneg j (Ĝ n),ofReal_natCast]
lemma ai2 {x c T:ℝ} (G:0<x) (U:1<c):
  HasSum (λ n:ℕ ↦ (Λ n:ℂ)*Ō (x/n) c T)
   (∫ t:ℝ in (-T)..T,ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
    ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I))):=by
 have N:0<c:=by linarith
 set F:ℕ → ℝ → ℂ:=λ n t ↦ 
  (Λ n:ℂ)*(((x/n:ℝ):ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)) with C
 have J:∀ n,â (F n):=by
  intro n
  rcases ό n with rfl | B
  ·simp only[C,ql,ofReal_zero,þ]; exact Χ
  ·exact Χ.mul
    (v9 (Ἅ G (by exact_mod_cast B)) N)
 have E:ä λ n:ℕ ↦ Λ n*(x/n)^c/c:=by
  have h1:ä λ n:ℕ ↦ Λ n*(n:ℝ)^(-(1+(c-1))):=
   vg (by linarith)
  refine (h1.mul_left (x^c/c)).congr (λ n ↦ ?_)
  rcases ό n with rfl | B
  ·simp
  ·have O:(0:ℝ)<n:=by exact_mod_cast B
   rw[ri G.le O.le,show -(1+(c-1))=-c by ring,Ἶ O.le]
   field_simp
 have A:∀ n:ℕ,∀ t:ℝ,‖F n t‖ ≤ Λ n*(x/n)^c/c:=by
  intro n t
  rcases ό n with rfl | B
  ·simp[C]
  ·have Q:0<x/n:=Ἅ G (by exact_mod_cast B)
   have:=ᾘ Q ((c:ℂ)+t *I) c N (by
    have:=ϡ ((c:ℂ)+t *I); simp at this
    rwa[Ċ N] at this)
   simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
    ŵ] at this
   simp only[C,ĉ,Ĺ,Ě,
    ġ (ò:0 ≤ Λ n)]
   rw[Ὢ]
   exact î this ò
 have K:∀ t:ℝ,HasSum (λ n ↦ F n t) (ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
       ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I))):=by
  intro t
  have P:1<((c:ℂ)+t *I).re:=by simp; linarith
  have h:=(LSeriesSummable_vonMangoldt P).hasSum.mul_right
   ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I))
  have e:(λ n ↦ F n t)=λ i ↦ ũ (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I) i*
    ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)):=by
   funext n
   rcases ό n with rfl | B
   ·simp[C]
   ·rw[rj B.ne',C]
    simp only
    rw[aas G.le]
    ring
  rw[e]; exact h
 have D:=intervalIntegral.hasSum_integral_of_dominated_convergence (μ:=Ė)
  (a:=-T) (b:=T) (F:=F)
  (f := λ t ↦ ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
      ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)))
  (λ n _ ↦ Λ n*(x/n)^c/c)
  (λ n ↦ (J n).aestronglyMeasurable)
  (λ n ↦ Û (λ t _ ↦ A n t))
  (Û (λ t _ ↦ E))
  𝖅
  (Û (λ t _ ↦ K t))
 simp only[C,ὥ] at D
 exact D
lemma ab7 (M:ℕ):
  ∑ k∈Ĵ M,(1:ℝ)/(k+1) ≤ 1+Ñ M:=by
 have h:=nb M
 have e:((č M:ℚ):ℝ)=∑ k∈Ĵ M,(1:ℝ)/(k+1):=by
  simp[č]
 linarith
lemma aea (m N:ℕ) (D:m ≤ N):
  ∑ n∈Ĵ (N+1),(1:ℝ)/(|(n:ℝ)-m|+1) ≤ 2*(1+Ñ (N+1)):=by
 rw[ ←  Finset.sum_range_add_sum_Ico _ (show m ≤ N+1 by omega)]
 have B:=ab7 (N+1)
 have x:∀ M ≤ N+1,∑ k∈Ĵ M,(1:ℝ)/(k+1) ≤ 
   ∑ k∈Ĵ (N+1),(1:ℝ)/(k+1):=
  λ M A ↦ Ŷ (jn.mpr A)
   (λ _ _ _ ↦ by positivity)
 have G:∑ n∈Ĵ m,(1:ℝ)/(|(n:ℝ)-m|+1) ≤ 
   ∑ k∈Ĵ m,(1:ℝ)/(k+1):=by
  rw[ ←  q4 (λ n:ℕ ↦ (1:ℝ)/(|(n:ℝ)-m|+1)) m]
  apply đ
  intro j z
  rw[ŏ] at z
  have:((m-1-j:ℕ):ℝ)=m-1-j:=by
   rw[Nat.sub_sub,ὁ (by omega)]; push_cast; ring
  rw[this,show (m:ℝ)-1-j-m=-(1+j) by ring,ſ,
   ġ (by positivity)]
  apply Ἴ (by positivity); linarith
 have E:∑ n∈Finset.Ico m (N+1),(1:ℝ)/(|(n:ℝ)-m|+1)=
   ∑ k∈Ĵ (N+1-m),(1:ℝ)/(k+1):=by
  rw[ᾅ]
  apply û rfl
  intro k _
  push_cast
  rw[show (m:ℝ)+k-m=k by ring,ġ (Ĝ k)]
 have J:=x m (by omega)
 have C:=x (N+1-m) (by omega)
 push_cast at B
 linarith
lemma aop {x:ℝ} (j:0 ≤ x) (n:ℕ) (h:1 ≤ |(n:ℝ)-x|):
  1/|(n:ℝ)-x| ≤ 3/(|(n:ℝ)-⌊x⌋₊|+1):=by
 have q:=ὦ j
 have k:=ᾨ x
 have u:|(n:ℝ)-⌊x⌋₊| ≤ |(n:ℝ)-x|+1:=by
  calc |(n:ℝ)-⌊x⌋₊|=|((n:ℝ)-x)+(x-⌊x⌋₊)|:=by ring_nf
   _ ≤ |(n:ℝ)-x|+|x-⌊x⌋₊|:=abs_add_le _ _
   _ ≤ |(n:ℝ)-x|+1:=by
       rw[ġ (show (0:ℝ) ≤ x-⌊x⌋₊ by linarith)]; linarith
 rw[ħ (by linarith) (by positivity)]
 linarith
noncomputable def ņ (x:ℝ) (n:ℕ):ℂ:=if (n:ℝ) ≤ x then 2*(π:ℂ) else 0
lemma 𝓲 (n:ℕ) (P:ℂ) (x:ℝ):
  ‖(Λ n:ℂ)*P-(Λ n:ℂ)*ņ x n‖=Λ n*‖P-ņ x n‖:=by
 rw[ ←  mul_sub,ĉ,Ĺ,Ě,
  ġ (ò:0 ≤ Λ n)]
lemma aye {x c T:ℝ} (F:0<x) (C:0<c) (q:0<T) {n:ℕ} (H:0<n)
  (E:(n:ℝ) ≤ x/2∨2*x ≤ n):
  ‖Ō (x/n) c T-ņ x n‖ ≤ 2*(x/n)^c/(T*Ñ 2):=by
 have B:(0:ℝ)<n:=by exact_mod_cast H
 have G:0<Ñ 2:=ϑ (by norm_num)
 have D:0<x/n:=Ἅ F B
 rcases E with h | h
 ·have z:ņ x n=2*(π:ℂ):=by unfold ņ; rw[ô (by linarith)]
  have k:2 ≤ x/n:=by rw[Ĥ B]; linarith
  have A:Ñ 2 ≤ Ñ (x/n):=ĥ (by norm_num) k
  rw[z]
  refine (Ὸ (by linarith) C q).trans ?_
  apply Ş (by positivity) (by positivity)
  exact î A q.le
 ·have z:ņ x n=0:=by unfold ņ; rw[ã (by linarith)]
  have k:x/n ≤ 2⁻¹:=by
   rw[ĕ B]; linarith
  have A:Ñ 2 ≤ -Ñ (x/n):=by
   have:=ĥ D k
   rw[Real.log_inv] at this; linarith
  rw[z,Ϻ]
  refine (𝓣 D (by linarith) C q).trans ?_
  apply Ş (by positivity) (by positivity)
  exact î A q.le
lemma ayf {x c T:ℝ} (K:0<x) (q:0<c) (G:(2:ℝ)^c ≤ 2*Ù 1)
  (A:0<T) {n:ℕ} (O:x/2<n) (N:(n:ℝ)<2*x) (L:1 ≤ |(n:ℝ)-x|):
  ‖Ō (x/n) c T-ņ x n‖ ≤ 8*Ù 1*x/(T*|(n:ℝ)-x|):=by
 have k:(0:ℝ)<n:=by linarith
 have B:0<x/n:=Ἅ K k
 have M:0< |(n:ℝ)-x|:=by linarith
 have P:0<Ù 1:=ĳ 1
 rcases lt_or_gt_of_ne (show (n:ℝ)≠x by intro h; rw[h,Α,abs_zero] at L; linarith)
  with v7 | hgt
 ·have D:ņ x n=2*(π:ℂ):=by unfold ņ; rw[ô v7.le]
  have C:1<x/n:=by rw[Ά k]; linarith
  have J:x/n ≤ 2:=by rw[ĕ k]; linarith
  have H:(x/n)^c ≤ 2*Ù 1:=
   (ϲ B.le J q.le).trans G
  have E:|(n:ℝ)-x|=x-n:=by rw[ὂ,Ċ (by linarith)]
  have F:|(n:ℝ)-x|/x ≤ Ñ (x/n):=by
   have:=ἠ B
   rw[inv_div] at this
   rw[E]
   calc (x-n)/x=1-n/x:=by field_simp
    _ ≤ _:=this
  rw[D]
  refine (Ὸ C q A).trans ?_
  calc 2*(x/n)^c/(T*Ñ (x/n)) ≤ 2*(x/n)^c/(T*(|(n:ℝ)-x|/x)):=
        Ş (by positivity) (by positivity)
         (î F A.le)
   _=2*(x/n)^c*x/(T*|(n:ℝ)-x|):=by field_simp
   _ ≤ 8*Ù 1*x/(T*|(n:ℝ)-x|):=by
       apply ř _ (by positivity)
       nlinarith
 ·have D:ņ x n=0:=by unfold ņ; rw[ã (by linarith)]
  have C:x/n<1:=by rw[div_lt_one k]; linarith
  have H:(x/n)^c ≤ 1:=Real.rpow_le_one B.le C.le q.le
  have E:|(n:ℝ)-x|=n-x:=Ċ (by linarith)
  have F:|(n:ℝ)-x|/(2*x) ≤ -Ñ (x/n):=by
   have:=ἠ (Ἅ k K)
   rw[inv_div] at this
   have e:Ñ (n/x)=-Ñ (x/n):=by
    rw[ ←  Real.log_inv,inv_div]
   rw[E, ←  e]
   calc ((n:ℝ)-x)/(2*x) ≤ ((n:ℝ)-x)/n:=
         Ş (by linarith) k (by linarith)
    _=1-x/n:=by field_simp
    _ ≤ _:=this
  rw[D,Ϻ]
  refine (𝓣 B C q A).trans ?_
  calc 2*(x/n)^c/(T*-Ñ (x/n)) ≤ 
        2*(x/n)^c/(T*(|(n:ℝ)-x|/(2*x))):=
        Ş (by positivity) (by positivity)
         (î F A.le)
   _=4*(x/n)^c*x/(T*|(n:ℝ)-x|):=by field_simp; ring
   _ ≤ 8*Ù 1*x/(T*|(n:ℝ)-x|):=by
       apply ř _ (by positivity)
       have:1 ≤ Ù 1:=by linarith[ϓ 1]
       nlinarith
lemma auu {x c T:ℝ} (J:2 ≤ x) (C:1 ≤ c) (g:(2:ℝ)^c ≤ 2*Ù 1)
  (D:0 ≤ T) {n:ℕ} (h:|(n:ℝ)-x|<1):
  ‖Ō (x/n) c T-ņ x n‖ ≤ 8*Ù 1*Ñ (c+T)+2*π:=by
 have H:=abs_lt.mp h
 have q:(0:ℝ)<n:=by linarith
 have z:0<x/n:=Ἅ (by linarith) q
 have k:x/n ≤ 2:=by rw[ĕ q]; linarith
 have G:(x/n)^c ≤ 2*Ù 1:=
  (ϲ z.le k (by linarith)).trans g
 have B:=aoo z (by linarith:(0:ℝ)<c) D
 have F:0 ≤ Ñ c:=ĵ C
 have E:0 ≤ Ñ (c+T):=ĵ (by linarith)
 have A:‖ņ x n‖ ≤ 2*π:=by
  unfold ņ; split_ifs
  ·simp[Ċ Ŗ]
  ·simp[Ŗ.le]
 calc ‖Ō (x/n) c T-ņ x n‖ ≤ ‖Ō (x/n) c T‖+‖ņ x n‖:=Ũ _ _
  _ ≤ 4*(x/n)^c*(Ñ (c+T)-Ñ c)+2*π:=Ŝ B A
  _ ≤ 8*Ù 1*Ñ (c+T)+2*π:=by
      have K:0 ≤ (x/n)^c:=by positivity
      nlinarith
noncomputable def ŭ (x:ℝ):ℝ:=1+1/Ñ x
lemma aqo {x:ℝ} (k:0 ≤ x):
  ∑' n:ℕ,(Λ n:ℂ)*ņ x n=2*π*(Ö x:ℂ):=by
 rw[tsum_eq_sum (s:=𝔫 0 ⌊x⌋₊)]
 ·rw[Chebyshev.psi_eq_sum_Icc]
  push_cast
  rw[Ħ]
  apply û rfl
  intro n j
  have:(n:ℝ) ≤ x:=by
   have:=(ē.mp j).2
   exact (϶ k).mp this
  unfold ņ; rw[ô this]; ring
 ·intro n j
  have:¬ (n:ℝ) ≤ x:=by
   intro h
   apply j
   exact ē.mpr ⟨ῑ _,rv h⟩
  unfold ņ; rw[ã this,ê]
lemma ayg {L e d:ℝ} (B:d ≤ L) (f:0.6931471803<d) (x:e<2.7182818286)
  (_:0<e):4*e *L*(1+2*L)/d ≤ 60*L^2:=by
 have z:0<L:=by linarith
 rw[ĕ (by linarith)]
 have A:1 ≤ 1.5*L:=by linarith
 have q:L*(1+2*L) ≤ 3.5*L^2:=by nlinarith
 have j:4*e *(L*(1+2*L)) ≤ 4*2.7182818286*(3.5*L^2):=
  Ď (by linarith) q (by positivity) (by norm_num)
 have k:60*L^2*0.6931471803 ≤ 60*L^2*d:=
  î f.le (by positivity)
 have:=ĩ L
 calc 4*e *L*(1+2*L)=4*e *(L*(1+2*L)):=by ring
  _ ≤ 4*2.7182818286*(3.5*L^2):=j
  _ ≤ 60*L^2*0.6931471803:=by linarith
  _ ≤ 60*L^2*d:=k
lemma ayh {L e A B:ℝ} (C:0.69 ≤ L) (d:e<2.7182818286) (f:0 ≤ A)
  (k:A ≤ 2*L) (j:0 ≤ B) (z:B ≤ 3*L):48*e *A*(1+B) ≤ 1200*L^2:=by
 have w:A*(1+B) ≤ 2*L*(4.5*L):=Ď k (by linarith) (by linarith) (by linarith)
 have q:0 ≤ A*(1+B):=by positivity
 have x:e *(A*(1+B)) ≤ 2.7182818286*(2*L*(4.5*L)):=
  Ď d.le w q (by norm_num)
 have:=ĩ L
 calc 48*e *A*(1+B)=48*(e *(A*(1+B))):=by ring
  _ ≤ 48*(2.7182818286*(2*L*(4.5*L))):=by linarith
  _ ≤ 1200*L^2:=by nlinarith
lemma ayi {L e A C p:ℝ} (q:0.69 ≤ L) (j:e<2.7182818286) (_:0<e)
  (k:p<3.15) (_:0<p) (_:0 ≤ A) (f:A ≤ 2*L) (c:0 ≤ C) (d:C ≤ 3*L):
  2*(A*(8*e *C+2*p)) ≤ 300*L^2:=by
 have w:e *C ≤ 2.7182818286*(3*L):=Ď j.le d c (by norm_num)
 have g:8*e *C+2*p ≤ 75*L:=by nlinarith
 have z:A*(8*e *C+2*p) ≤ 2*L*(75*L):=
  Ď f g (by positivity) (by linarith)
 nlinarith
set_option maxHeartbeats 1000000 in
lemma aoq {x T:ℝ} (hx:2 ≤ x) (hT:2 ≤ T) (hTx:T ≤ 2*x):
  ‖(∫ t:ℝ in (-T)..T,ý (λ n ↦ (Λ n:ℂ)) ((ŭ x:ℂ)+t *I)*
      ((x:ℂ)^((ŭ x:ℂ)+t *I)/((ŭ x:ℂ)+t *I)))-
   2*π*(Ö x:ℂ)‖ ≤ 2500*x*Ñ x^2/T:=by
 set L:=Ñ x with acu
 have Q:0<x:=by linarith
 have ua:0<T:=by linarith
 have aay:0.6931471803<Ñ 2:=ὠ
 have hL2:Ñ 2 ≤ L:=ĥ (by norm_num) hx
 have vc:0<L:=by linarith
 have he:Ù 1<2.7182818286:=ὣ
 have he0:0<Ù 1:=ĳ 1
 have hpi:π<3.15:=ἔ
 set c:=ŭ x with bc0
 have Y:c=1+1/L:=rfl
 have hiL:0<1/L:=uc.mpr vc
 have ber:1/L ≤ 1.5:=by rw[ĕ vc]; linarith
 have hc1:1<c:=by rw[Y]; linarith
 have hxc:x^c=Ù 1*x:=by
  rw[ἂ Q,Y, ←  acu,Ᾱ,ĝ,ῄ vc.ne',
   Į,ϛ Q]; ring
 have h2c:(2:ℝ)^c ≤ 2*Ù 1:=by
  rw[ἂ (by norm_num),Y,Ᾱ,ĝ,Į,
   ϛ (by norm_num)]
  gcongr
  rw[ᾥ,ō vc]; exact hL2
 have hA:=ai2 (T:=T) Q hc1
 set m:=⌊x⌋₊ with hm
 set N:=⌊2*x⌋₊ with hN
 have hmx:=ὦ Q.le
 have hxm:=ᾨ x
 have hN2:(N:ℝ) ≤ 2*x:=ὦ (by linarith)
 have an6:2*x<N+1:=ᾨ (2*x)
 have hmN:m ≤ N:=Nat.floor_le_floor (by linarith)
 set E:ℕ → ℂ:=λ n ↦ (Λ n:ℂ)*Ō (x/n) c T-(Λ n:ℂ)*ņ x n with hE
 have hJs:ä λ n:ℕ ↦ (Λ n:ℂ)*ņ x n:=by
  apply summable_of_ne_finset_zero (s:=𝔫 0 m)
  intro n V
  have:¬ (n:ℝ) ≤ x:=by
   intro h
   apply V
   exact ē.mpr ⟨ῑ _,rv h⟩
  unfold ņ; rw[ã this,ê]
 have yc:(∫ t:ℝ in (-T)..T,ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
       ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)))-2*π*(Ö x:ℂ)=
   ∑' n,E n:=by
  rw[ ←  aqo Q.le, ←  hA.tsum_eq]
  exact (hA.summable.tsum_sub hJs).symm
 rw[yc]
 set W:ℝ:=2*x^c/(T*Ñ 2) with X
 set b:ℕ → ℝ:=λ n ↦ W*(Λ n*(n:ℝ)^(-(1+1/L))) with hb
 set w:ℕ → ℝ:=λ n ↦ if x/2<n∧(n:ℝ)<2*x then ‖E n‖ else 0 with hw
 have Z:0<W:=by positivity
 have hb0:∀ n,0 ≤ b n:=λ n ↦ 
  Ģ Z.le (Ģ ò (by positivity))
 have hbs:ä b:=(vg hiL).mul_left W
 have hws:HasSum w (∑ n∈Ĵ (N+1),w n):=by
  apply hasSum_sum_of_ne_finset_zero
  intro n V
  rw[ŏ,not_lt] at V
  have:(N:ℝ)+1 ≤ n:=by exact_mod_cast V
  simp only[hw]
  rw[ã (by intro h; linarith[h.2])]
 have hle:∀ n,‖E n‖ ≤ b n+w n:=by
  intro n
  by_cases P:x/2<n∧(n:ℝ)<2*x
  ·simp only[hw,ô P]; linarith[hb0 n]
  ·simp only[hw,ã P,ŵ]
   rcases ό n with rfl | V
   ·have:E 0=0:=by simp[hE]
    rw[this,Ἇ]; exact hb0 0
   ·have xp:(n:ℝ) ≤ x/2∨2*x ≤ n:=by
     by_cases h:(n:ℝ) ≤ x/2
     ·exact Or.inl h
     ·right; push Not at h P; exact P h
    simp only[hE]
    rw[𝓲]
    have hf:=aye (c:=c) Q (by linarith) ua V xp
    calc Λ n*‖Ō (x/n) c T-ņ x n‖ ≤ 
          Λ n*(2*(x/n)^c/(T*Ñ 2)):=
          î hf ò
     _ = b n:=by
         simp only[hb,X]
         rw[ri Q.le (Ĝ _), ←  Y,
          Ἶ (Ĝ _)]
         field_simp
 have u5:=tsum_of_norm_bounded (hbs.hasSum.add hws) hle
 have hbt:∑' n,b n ≤ W*(2/(1/L)*(1+2/(1/L))):=by
  simp only[hb]
  rw[𝕮]
  exact î (aan hiL) Z.le
 set A:=Ñ (2*x) with as5
 set Cc:=Ñ (c+T) with bc1
 have hA0:0<A:=ϑ (by linarith)
 have x9:0 ≤ Cc:=ĵ (by linarith)
 set G:ℝ:=24*Ù 1*x*A/T with w6
 set U:ℝ:=A*(8*Ù 1*Cc+2*π) with hM2
 have bae:0 ≤ G:=by positivity
 have baf:0 ≤ U:=by have:=Ŗ; positivity
 have hwn:∀ n∈Ĵ (N+1),w n ≤ 
   G*(1/(|(n:ℝ)-m|+1))+(if |(n:ℝ)-x|<1 then U else 0):=by
  intro n _
  have bes:0 ≤ (if |(n:ℝ)-x|<1 then U else 0):=by split_ifs <;> linarith
  by_cases P:x/2<n∧(n:ℝ)<2*x
  ·simp only[hw,ô P]
   have v8:(0:ℝ)<n:=by linarith[P.1]
   have hΛ:Λ n ≤ A:=vonMangoldt_le_log.trans (ĥ v8 P.2.le)
   simp only[hE]
   rw[𝓲]
   by_cases D:|(n:ℝ)-x|<1
   ·rw[ô D]
    have h1:=auu hx hc1.le h2c ua.le D
    have h2:0 ≤ 8*Ù 1*Ñ (c+T)+2*π:=by
     have:=Ŗ; positivity
    have h3:Λ n*‖Ō (x/n) c T-ņ x n‖ ≤ U:=
     calc _ ≤ Λ n*(8*Ù 1*Ñ (c+T)+2*π):=
           î h1 ò
      _ ≤ A*(8*Ù 1*Ñ (c+T)+2*π):=
          ą hΛ h2
    have:0 ≤ G*(1/(|(n:ℝ)-m|+1)):=by positivity
    linarith
   ·rw[ã D,ŵ]
    push Not at D
    have h1:=ayf Q (by linarith) h2c ua P.1 P.2 D
    have h4:=aop Q.le n D
    have hd:0< |(n:ℝ)-x|:=by linarith
    calc Λ n*‖Ō (x/n) c T-ņ x n‖ ≤ 
          Λ n*(8*Ù 1*x/(T*|(n:ℝ)-x|)):=
          î h1 ò
     _ ≤ A*(8*Ù 1*x/(T*|(n:ℝ)-x|)):=
         ą hΛ (by positivity)
     _=A*8*Ù 1*x/T*(1/|(n:ℝ)-x|):=by field_simp
     _ ≤ A*8*Ù 1*x/T*(3/(|(n:ℝ)-m|+1)):=
         î h4 (by positivity)
     _=G*(1/(|(n:ℝ)-m|+1)):=by simp only[w6]; field_simp; ring
  ·simp only[hw,ã P]
   have:0 ≤ G*(1/(|(n:ℝ)-m|+1)):=by positivity
   linarith
 have aa0:((Ĵ (N+1)).filter (λ n:ℕ ↦ |(n:ℝ)-x|<1)).card ≤ 2:=by
  have uj:(Ĵ (N+1)).filter (λ n:ℕ ↦ |(n:ℝ)-x|<1) ⊆ {m,m+1}:=by
   intro n V
   rw[ú] at V
   have h:=abs_lt.mp V.2
   have h1:m<n+1:=by exact_mod_cast (by linarith:(m:ℝ)<n+1)
   have h2:n< m+2:=by exact_mod_cast (by linarith:(n:ℝ)< m+2)
   rw[Ἰ,nx]
   omega
  calc _ ≤ ({m,m+1}:Finset ℕ).card:=Ž uj
   _ ≤ ({m+1}:Finset ℕ).card+1:=Finset.card_insert_le _ _
   _=2:=by simp
 have a07:∑ n∈Ĵ (N+1),w n ≤ 
   G*(2*(1+Ñ (N+1)))+2*U:=by
  calc ∑ n∈Ĵ (N+1),w n ≤ ∑ n∈Ĵ (N+1),
        (G*(1/(|(n:ℝ)-m|+1))+(if |(n:ℝ)-x|<1 then U else 0)):=
        đ hwn
   _ = G*∑ n∈Ĵ (N+1),(1/(|(n:ℝ)-m|+1))+
       ((Ĵ (N+1)).filter (λ n:ℕ ↦ |(n:ℝ)-x|<1)).card*U:=by
       rw[ἁ, ←  Ħ,Finset.sum_ite,Finset.sum_const_zero,
        ŵ,ķ,Ł]
   _ ≤ G*(2*(1+Ñ (N+1)))+2*U:=by
       gcongr
       ·exact aea m N hmN
       ·exact_mod_cast aa0
 have bc2:Ñ (4*x)=2*Ñ 2+L:=by
  rw[Ļ (by norm_num) Q.ne',show (4:ℝ)=2^2 by norm_num,ń]
  push_cast; ring
 have hA2:A ≤ 2*L:=by
  rw[as5,Ļ (by norm_num) Q.ne']; linarith
 have hB3:Ñ (N+1) ≤ 3*L:=by
  have:=ĥ (by positivity) (show (N:ℝ)+1 ≤ 4*x by linarith)
  linarith
 have hB0:0 ≤ Ñ (N+1):=ĵ (by linarith[(Ĝ N:(0:ℝ) ≤ N)])
 have hC3:Cc ≤ 3*L:=by
  have:=ĥ (by linarith) (show c+T ≤ 4*x by rw[Y]; linarith)
  linarith
 set r:=x/T with hr
 have hr0:0<r:=by positivity
 have hr1:1/2 ≤ r:=by rw[hr,Ĥ ua]; linarith
 have e1:W*(2/(1/L)*(1+2/(1/L)))=r*(4*Ù 1*L*(1+2*L)/Ñ 2):=by
  simp only[X,hr]; rw[hxc]; field_simp; ring
 have e2:G*(2*(1+Ñ (N+1)))=r*(48*Ù 1*A*(1+Ñ (N+1))):=by
  simp only[w6,hr]; field_simp; ring
 have b1:=ayg hL2 aay he he0
 have b2:=ayh (L:=L) (e:=Ù 1) (by linarith) he hA0.le hA2 hB0 hB3
 have b3:=ayi (L:=L) (by linarith) he he0 hpi Ŗ hA0.le hA2 x9 hC3
 have af9:2500*x*L^2/T=r*(2500*L^2):=by simp only[hr]; field_simp
 rw[af9]
 have ayk:0 ≤ L^2:=ĩ L
 have hrL:1/2*L^2 ≤ r*L^2:=ą hr1 ayk
 calc ‖∑' n,E n‖ ≤ ∑' n,b n+∑ n∈Ĵ (N+1),w n:=u5
  _ ≤ W*(2/(1/L)*(1+2/(1/L)))+(G*(2*(1+Ñ (N+1)))+2*U):=
      Ŝ hbt a07
  _ ≤ r*(60*L^2)+(r*(1200*L^2)+300*L^2):=by
      rw[e1,e2]
      exact Ŝ (î b1 hr0.le)
       (Ŝ (î b2 hr0.le) b3)
  _ ≤ r*(2500*L^2):=by linarith
end Á
namespace Ã
open Complex Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Real Interval
export Ê (Ń)
export Ê (𝓱)
export Ê (y0)
export Ê (𝓢)
export Ê (ἤ)
export Ê (ἅ)
export Ê (ἒ)
export Ê (wq)
export Ê (ᾖ)
export Ê (yj)
export Ê (ᾑ)
export Ê (𝓜)
export Ê (𝖖)
export Ê (zy)
export Ê (yr)
export Ê (vf)
export Ê (yk)
export Ê (ᾌ)
export Ê (𝓖)
export Ê (x3)
export Ê (Κ)
export Ê (x4)
export Ê (𝓰)
export Ê (Ώ)
export Ê (𝖙)
open scoped ArithmeticFunction.Moebius
open Metric
export Ê (ux)
export Ê (ᾕ)
export Ê (𝖏)
export Ç (ŕ)
export Ê (Ό)
export Ê (vv)
export Ê (𝓓)
export Ê (𝖓)
end Ã
namespace À
open Complex Set Filter Topology Metric
export Æ (𝓻)
export Æ (yb)
export Æ (wc)
lemma ah6 {f:ℂ→ℂ} (J:ç ℂ f) (H:∀ ρ,Õ f ρ≠⊤)
  {k:ℂ} (B:f k≠0) (S:Finset ℂ) (D:∀ ρ∈S,ρ∈Ò k (11/5))
  (A:∀ ρ∈Ò k (11/5),f ρ=0→ρ∈S)
  {M:ℝ} (E:1≤M) (j:∀ z∈sphere k (12/5),‖f z‖≤M*‖f k‖)
  {z:ℂ} (ñ:z∈Ò k 2) (G:f z≠0):
  ‖Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)‖≤
   420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1):=by
 simpa using Æ.𝓵 J H zero_lt_one B S (by simpa using D) (by simpa using A) E (by simpa using j) (by simpa using ñ) G
end À
namespace Ã
open Complex Set Filter Topology Metric À
lemma acw {t:ℝ} (z:4 ≤ |t|):
  |t|/3 ≤ ‖Ð ((3/2:ℂ)+t *I)‖:=by
 set f:ℂ:=(3/2:ℂ)+t *I with k
 have q:f.re=3/2:=by simp[k]
 have x:f.im=t:=by simp[k]
 have j:f≠1:=by
  intro h; have:=ĸ im h; simp[k] at this; rw[this] at z; simp at z; linarith
 rw[ŕ j,ĉ]
 have B:|t| ≤ ‖f-1‖:=by
  have:=ň (f-1); simpa [x] using this
 have A:=ᾕ (s:=f) (by rw[q])
 calc |t|/3=|t| *(1/3):=by ring
  _ ≤ ‖f-1‖*‖Î f‖:=Ď B A (by norm_num) (ċ _)
lemma acx {t:ℝ} (O:4 ≤ |t|):
  ∀ z∈sphere ((3/2:ℂ)+t *I) (12/5),‖Ð z‖ ≤ 600*|t|^3:=by
 set D:ℂ:=(3/2:ℂ)+t *I with E
 have F:0< |t|:=by linarith
 intro z ñ
 rw[mem_sphere,Ņ] at ñ
 have H:|z.re-3/2| ≤ 12/5:=by
  have:=ϡ (z-D); simp[E] at this; rw[ñ] at this; exact this
 have P:|z.im-t| ≤ 12/5:=by
  have:=ň (z-D); simp[E] at this; rw[ñ] at this; exact this
 have J:=abs_le.mp H
 have g:|t|-12/5 ≤ |z.im|:=by
  have:=ἕ t z.im; rw[ὂ] at this; linarith
 have k:|z.im| ≤ |t|+12/5:=by
  have:=ἕ z.im t; linarith
 have G:z≠1:=by
  intro h; rw[h] at g; simp at g; linarith
 rw[ŕ G,ĉ]
 have C:=𝖙 (s:=z) (by linarith) (by linarith) (by linarith)
 have j:‖z-1‖ ≤ |t|+53/10:=by
  have:=Ἣ (z-1)
  have Q:|(z-1).re| ≤ 29/10:=by simp; rw[ö]; constructor <;> linarith
  have M:(z-1).im=z.im:=by simp
  rw[M] at this; linarith
 have L:|t|+53/10 ≤ 12/5*|t|:=by linarith
 have K:|t|+12/5 ≤ 12/5*|t|:=by linarith
 calc ‖z-1‖*‖Î z‖ ≤ (12/5*|t|)*(40*(12/5*|t|)^2):=by
       apply Ď (j.trans L) _ (ċ _) (by positivity)
       calc ‖Î z‖ ≤ 40*z.im^2:=C
        _ ≤ 40*(12/5*|t|)^2:=by
            have N:z.im^2 ≤ (12/5*|t|)^2:=by
             rw[ ←  é]; exact Ĉ (Ŕ _) (k.trans K) 2
            linarith
  _ ≤ 600*|t|^3:=by nlinarith[Ķ F 3]
export Ç (ᾷ)
def ὑ (t:ℝ):Set ℂ:=
 {ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)}
lemma Ľ (t:ℝ):(ὑ t).Finite:=by
 apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,s8⟩
 exact ⟨s8,h0⟩
lemma xv {t:ℝ} (c:4 ≤ |t|) {r:ℝ} (d:r ≤ 11/5):
  (1:ℂ)∉Ò ((3/2:ℂ)+t *I) r:=by
 intro h
 rw[Ἑ,Ņ] at h
 have:=ň (1-((3/2:ℂ)+t *I))
 simp at this; linarith
export Ç (zm)
lemma adg {t:ℝ} (B:4 ≤ |t|) {z:ℂ}
  (ñ:z∈Ò ((3/2:ℂ)+t *I) 2) (P:Î z≠0):
  ‖Ô Î z-∑ ρ∈(Ľ t).toFinset,
    (Ï Î ρ:ℂ)/(z-ρ)‖ ≤ 
   13100*Ñ (1800*t^2)+421:=by
 classical
 set A:ℂ:=(3/2:ℂ)+t *I with t9
 set S:=(Ľ t).toFinset with Y
 have V:0< |t|:=by linarith
 have G:z≠1:=λ h ↦ xv B (r:=2) (by norm_num) (h ▸ ñ)
 have Z:Ð z≠0:=by
  rw[ŕ G]; exact ὤ (İ.mpr G) P
 have E:|t|/3 ≤ ‖Ð A‖:=acw B
 have te:Ð A≠0:=by
  intro h; have h':=E; rw[h,Ἇ] at h'; linarith
 have W:∀ ρ∈S,ρ∈Ò A (11/5):=by
  intro ρ k; rw[Y,Ğ] at k; exact k.2
 have K:∀ ρ∈Ò A (11/5),Ð ρ=0 → ρ∈S:=by
  intro ρ k h0
  have J:ρ≠1:=λ h ↦ xv B ì (h ▸ k)
  rw[ŕ J] at h0
  rw[Y,Ğ]
  exact ⟨(𝔬.mp h0).resolve_left (İ.mpr J),k⟩
 have hX0:0 ≤ Ñ (1800*t^2):=
  ĵ (by nlinarith[é t,Ķ V 2])
 have hM:(1:ℝ) ≤ 1800*t^2:=by nlinarith[é t,Ķ V 2]
 have q:∀ w∈sphere A (12/5),‖Ð w‖ ≤ 1800*t^2*‖Ð A‖:=by
  intro w O
  refine (acx B w O).trans ?_
  have:600*|t|^3=1800*t^2*(|t|/3):=by rw[ ←  é t]; ring
  rw[this]
  exact î E (by positivity)
 have L:=ah6 Ξ ᾷ te S
  W K hM q ñ Z
 have D:∀ ρ∈S,Ï Ð ρ=Ï Î ρ:=by
  intro ρ k
  have J:ρ≠1:=λ h ↦ xv B ì (h ▸ W ρ k)
  unfold Ï; rw[Ό J]
 have U:∑ ρ∈S,Ï Ð ρ=∑ ρ∈S,Ï Î ρ:=
  û rfl D
 have N:∑ ρ∈S,((Ï Ð ρ:ℕ):ℂ)/(z-ρ)=
   ∑ ρ∈S,((Ï Î ρ:ℕ):ℂ)/(z-ρ):=
  û rfl (λ ρ k ↦ by rw[D ρ k])
 rw[N,U] at L
 have apb:((∑ ρ∈S,Ï Î ρ:ℕ):ℝ) ≤ 12*Ñ (1800*t^2):=by
  have this:∑ᶠ ρ∈ὑ t,(Ï Î ρ:ℝ) ≤ 
    12*Ñ (1800*t^2):=𝖓 B
  rw[Ϛ _ (Ľ t)] at this
  push_cast; exact this
 have Q:Î =ᶠ[𝓝 z] λ w ↦ Ð w/(w-1):=by
  filter_upwards[ᾁ.mem_nhds G] with w O
  have zu:w≠1:=O
  rw[ŕ zu,ῢ _ (İ.mpr zu)]
 have T:Ô Î z=Ô Ð z-1/(z-1):=by
  rw[(oz Q).self_of_nhds,
   tg (f:=Ð) (g:=λ w ↦ w-1) z Z
    (show z-1≠0 from İ.mpr G) (Ξ z) (by fun_prop)]
  congr 1
  simp[Ὑ]
 have H:‖1/(z-1)‖ ≤ 1:=by
  rw[ź,Č,ō (Ἧ.mpr (İ.mpr G))]
  rw[Ἑ,Ņ] at ñ
  have h1:=ň (z-A)
  have h2:=ň (z-1)
  simp[t9] at h1 h2
  have:=ἕ t z.im
  rw[ὂ] at h1
  linarith
 rw[T]
 have av8:=zm
 have ast:0 ≤ Ñ 11:=ĵ (by norm_num)
 calc ‖Ô Ð z-1/(z-1)-∑ ρ∈S,(Ï Î ρ:ℂ)/(z-ρ)‖
   = ‖(Ô Ð z-∑ ρ∈S,(Ï Î ρ:ℂ)/(z-ρ))
       - 1/(z-1)‖:=by ring_nf
  _ ≤ ‖Ô Ð z-∑ ρ∈S,(Ï Î ρ:ℂ)/(z-ρ)‖
       + ‖1/(z-1)‖:=Ũ _ _
  _ ≤ 420*(Ñ (1800*t^2)+(12*Ñ (1800*t^2))*(5/2)+1)+1:=by
      refine Ŝ (L.trans ?_) H
      gcongr
  _ ≤ 13100*Ñ (1800*t^2)+421:=by nlinarith
end Ã
namespace Í.zh
open Complex Set
open scoped Real
lemma u4 {s:ℂ} (W:-1<s.re) (X:s.re ≤ 0):
  Î s≠0:=by
 by_cases N:s=0
 ·rw[N,riemannZeta_zero]; norm_num
 set w:ℂ:=1-s with H
 have J:1 ≤ w.re:=by simp[H]; linarith
 have O:w.re<2:=by simp[H]; linarith
 have B:w≠1:=by intro h; apply N; rw[H] at h; linear_combination -h
 have A:∀ n:ℕ,w≠-n:=by
  intro n h
  have:=ĸ re h
  simp at this
  have:(0:ℝ) ≤ n:=Ĝ n
  linarith
 have D:=riemannZeta_one_sub A B
 rw[show 1-w=s by rw[H]; ring] at D
 rw[D]
 have V:Gamma w≠0:=Gamma_ne_zero A
 have ñ:Î w≠0:=ὅ J
 have S:(2*(π:ℂ))^(-w)≠0:=by
  apply (cpow_ne_zero_iff_of_exponent_ne_zero _).mpr
  ·have:(0:ℝ)<2*π:=by positivity
   exact_mod_cast this.ne'
  ·intro h
   have:=ĸ re h
   simp at this; linarith
 have T:Complex.cos (π*w/2)≠0:=by
  intro h
  rw[Complex.cos_eq_zero_iff] at h
  obtain ⟨k,M⟩:=h
  have j:w=2*k+1:=by
   have P:(π:ℂ)≠0:=by exact_mod_cast qd
   field_simp at M
   exact M
  have U:=ĸ re j
  have R:=ĸ im j
  simp at U R
  have K:k=0:=by
   have L:(0:ℝ) ≤ k:=by linarith
   have Q:(k:ℝ)<1/2:=by linarith
   have:(0:ℤ) ≤ k:=by exact_mod_cast L
   have:k<1:=by
    have:(k:ℝ)<1:=by linarith
    exact_mod_cast this
   omega
  apply B
  rw[j,K]; simp
 exact ὤ (ὤ (ὤ (ὤ two_ne_zero S) V) T) ñ
lemma afn (G:Finset ℝ) (T:ℝ):
  ∃ T'∈Icc T (T+1),∀ γ∈G,1/(2*((G.card:ℝ)+1)) ≤ |T'-γ|:=by
 by_contra A
 push Not at A
 set n:=G.card with W
 have H:(0:ℝ)<(n:ℝ)+1:=by positivity
 set ε:ℝ:=1/(2*((n:ℝ)+1)) with hε
 set t:ℕ → ℝ:=λ k ↦ T+k/((n:ℝ)+1) with J
 have L:∀ k∈Ĵ (n+1),t k∈Icc T (T+1):=by
  intro k j
  rw[ŏ] at j
  have P:(k:ℝ) ≤ n:=by exact_mod_cast 𝔴.mp j
  constructor
  ·simp only[J]; have:0 ≤ (k:ℝ)/((n:ℝ)+1):=by positivity
   linarith
  ·simp only[J]
   have:(k:ℝ)/((n:ℝ)+1) ≤ 1:=by rw[ō H]; linarith
   linarith
 have D:∀ k∈Ĵ (n+1),∃ γ∈G,|t k-γ|<ε:=
  λ k j ↦ A (t k) (L k j)
 choose! f hf using D
 obtain ⟨x,Q,y,V,Y,E⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to
  (s:=Ĵ (n+1)) (t:=G) (by simp[W]) (λ k j ↦ (hf k j).1)
 have K:=(hf x Q).2
 have X:=(hf y V).2
 rw[E] at K
 have B:|t x-t y|<2*ε:=by
  calc |t x-t y|=|(t x-f y)-(t y-f y)|:=by ring_nf
   _ ≤ |t x-f y|+|t y-f y|:=abs_sub _ _
   _<ε+ε:=add_lt_add K X
   _=2*ε:=by ring
 have O:t x-t y=((x:ℝ)-y)/((n:ℝ)+1):=by simp only[J]; ring
 have U:(1:ℝ) ≤ |(x:ℝ)-y|:=by
  rcases lt_or_gt_of_ne Y with h | h
  ·have:(x:ℝ)+1 ≤ y:=by exact_mod_cast h
   rw[ὂ,Ċ (by linarith)]; linarith
  ·have:(y:ℝ)+1 ≤ x:=by exact_mod_cast h
   rw[Ċ (by linarith)]; linarith
 rw[O,abs_div,Ċ H,hε] at B
 have:2*(1/(2*((n:ℝ)+1)))=1/((n:ℝ)+1):=by field_simp
 rw[this,div_lt_div_iff_of_pos_right H] at B
 linarith
end Í.zh
namespace Â
open Complex Set Filter Topology Metric
open scoped Real Interval
lemma aao {ρ:ℂ} (d:ρ≠1):Õ Î ρ≠⊤:=by
 rw[ ←  Ã.Ό d]
 exact Ã.ᾷ ρ
lemma Ű {ρ:ℂ} (d:ρ≠1) (C:Î ρ=0):
  1 ≤ Ï Î ρ:=by
 have B:=Ã.𝖏 d
 have z:= aao d
 have D:Õ Î ρ≠0:=by
  intro h
  rw[ώ] at h
  rcases h with h | h
  ·exact h B
  ·exact h C
 by_contra q
 push Not at q
 have:Ï Î ρ=0:=by omega
 apply D
 rw[ ←  lk z,this]; rfl
lemma agz {K:Set ℂ} (Z:Finset ℂ) (L:(1:ℂ)∉Z)
  (O:∀ ρ∈K,ρ≠1 → Î ρ=0 → ρ∈Z):
  ∃ G:ℂ → ℂ,ç ℂ G∧(∀ w∈K,G w≠0)∧
   ∀ s,s∉Z → s≠1 → Î s≠0 → 
    Ô Î s=∑ ρ∈Z,(Ï Î ρ:ℂ)/(s-ρ)
     - 1/(s-1)+Ô G s:=by
 classical
 obtain ⟨G,hG,W,H,-⟩:=À.yb Ξ
  Ã.ᾷ Z
 have M:∀ ρ∈Z,Ï Ð ρ=Ï Î ρ:=by
  intro ρ C
  have yd:ρ≠1:=λ h ↦ L (h ▸ C)
  unfold Ï; rw[Ã.Ό yd]
 set P:ℂ → ℂ:=λ w ↦ ∏ ρ∈Z,(w-ρ)^Ï Î ρ with T
 have k:∀ w,Ð w=P w*G w:=by
  intro w; rw[H w,T]; congr 1
  exact o6 rfl (λ ρ C ↦ by rw[M ρ C])
 refine ⟨G,hG, ?_, ?_⟩
 ·intro w Q B
  have ñ:Ð w=0:=by rw[k,B,ê]
  have A:w≠1:=by intro h; rw[h,riemannZeta₁_one] at ñ; exact one_ne_zero ñ
  rw[Ã.ŕ A] at ñ
  have zt:Î w=0:=(𝔬.mp ñ).resolve_left (İ.mpr A)
  exact W w (O w Q A zt) B
 ·intro s hsZ E U
  have q:Ð s≠0:=by
   rw[Ã.ŕ E]; exact ὤ (İ.mpr E) U
  have D:P s≠0:=λ B ↦ q (by rw[k,B,þ])
  have Y:G s≠0:=λ B ↦ q (by rw[k,B,ê])
  have R:Î =ᶠ[𝓝 s] λ w ↦ Ð w/(w-1):=by
   filter_upwards[ᾁ.mem_nhds E] with w Q
   have zu:w≠1:=Q
   rw[Ã.ŕ zu,ῢ _ (İ.mpr zu)]
  have V:Ô Î s=Ô Ð s-1/(s-1):=by
   rw[(oz R).self_of_nhds,
    tg (f:=Ð) (g:=λ w ↦ w-1) s q
     (show s-1≠0 from İ.mpr E) (Ξ s) (by fun_prop)]
   congr 1
   simp[Ὑ]
  have J:ë ℂ P s:=by simp only[T]; fun_prop
  have N:Ô Ð s=Ô P s+Ô G s:=by
   rw[show Ð=λ w ↦ P w*G w from funext k]
   exact tf s D Y J (hG s)
  have X:Ô P s=∑ ρ∈Z,(Ï Î ρ:ℂ)/(s-ρ):=by
   have te:∀ ρ∈Z,(s-ρ)^Ï Î ρ≠0:=
    λ ρ C ↦ (𝕬.mp D) ρ C
   rw[T,sj (f:=λ ρ w ↦ (w-ρ)^Ï Î ρ) te
    (λ ρ _ ↦ by fun_prop)]
   exact û rfl (λ ρ _ ↦ À.wc ρ s _)
  rw[V,N,X]; ring
noncomputable def ŷ (x:ℝ) (p:ℂ):ℂ → ℂ:=dslope (λ w:ℂ ↦ (x:ℂ)^w) p
lemma 𝓹 {x:ℝ} {p s:ℂ} (h:s≠p):ŷ x p s=((x:ℂ)^s-(x:ℂ)^p)/(s-p):=by
 unfold ŷ; rw[ti _ h,q8]
lemma z3 {x:ℝ} (j:0<x) (p:ℂ):ç ℂ (ŷ x p):=by
 have g:(x:ℂ)≠0:=by exact_mod_cast j.ne'
 have:à ℂ (ŷ x p) univ:=(differentiableOn_dslope 𝔨).mpr
  (λ z _ ↦ ((ū).const_cpow (Or.inl g)).differentiableWithinAt)
 exact λ z ↦ (this z (mem_univ z)).differentiableAt 𝔨
lemma ai3 {x:ℝ} {p s a:ℂ} (q:p≠0) (j:s≠p) (k:s≠0):
  -(a/(s-p))*((x:ℂ)^s/s)=
   (-(a*(x:ℂ)^p/p))/(s-p)+(a/p)/(s-0)-(a/p)*(ŷ x p s-ŷ x 0 s):=by
 rw[𝓹 j,𝓹 k,cpow_zero]
 have t:s-p≠0:=İ.mpr j
 field_simp
 ring
lemma aky {x:ℝ} (Φ:ℂ → ℂ) {s:ℂ} (j:s≠0):
  -Φ s*((x:ℂ)^s/s)=
   (-Φ 0)/(s-0)-dslope (λ w ↦ Φ w*(x:ℂ)^w) 0 s:=by
 rw[ti _ j,q8,cpow_zero]
 field_simp
 ring
lemma afo {x:ℝ} (j:Finset ℂ) (D:(0:ℂ)∉j) (a Φ:ℂ → ℂ) {s:ℂ}
  (G:s≠0) (E:s∉j):
  -(∑ p∈j,a p/(s-p)+Φ s)*((x:ℂ)^s/s)=
   (-(∑ p∈j,(a p/p)*(ŷ x p s-ŷ x 0 s))-
       dslope (λ w ↦ Φ w*(x:ℂ)^w) 0 s)+
    ∑ q∈insert 0 j,(if q=0 then (∑ p∈j,a p/p)-Φ 0
     else -(a q*(x:ℂ)^q/q))/(s-q):=by
 classical
 rw[έ D,ô rfl]
 have J:∀ q∈j,(if q=0 then (∑ p∈j,a p/p)-Φ 0 else -(a q*(x:ℂ)^q/q))
   / (s-q)=(-(a q*(x:ℂ)^q/q))/(s-q):=by
  intro q L
  rw[ã (fun (h:q=0)=>D (h ▸ L))]
 rw[û rfl J]
 have H:∀ p∈j,-(a p/(s-p))*((x:ℂ)^s/s)=
   (-(a p*(x:ℂ)^p/p))/(s-p)+(a p/p)/(s-0)-
    (a p/p)*(ŷ x p s-ŷ x 0 s):=by
  intro p A
  exact ai3 (fun (h:p=0)=>D (h ▸ A)) (fun (h:s=p)=>E (h ▸ A)) G
 have B:=aky (x:=x) Φ G
 have z:-(∑ p∈j,a p/(s-p))*((x:ℂ)^s/s)=
   ∑ p∈j,((-(a p*(x:ℂ)^p/p))/(s-p)+(a p/p)/(s-0)-
    (a p/p)*(ŷ x p s-ŷ x 0 s)):=by
  rw[neg_mul,Ἱ, ←  𝖈]
  apply û rfl
  intro p A
  rw[ ←  H p A]; ring
 have K:∑ p∈j,((-(a p*(x:ℂ)^p/p))/(s-p)+(a p/p)/(s-0)-
       (a p/p)*(ŷ x p s-ŷ x 0 s))=
   ∑ p∈j,(-(a p*(x:ℂ)^p/p))/(s-p)+(∑ p∈j,a p/p)/(s-0)-
    ∑ p∈j,(a p/p)*(ŷ x p s-ŷ x 0 s):=by
  rw[Ἡ,ἁ,ϸ]
 calc -(∑ p∈j,a p/(s-p)+Φ s)*((x:ℂ)^s/s)
   = -(∑ p∈j,a p/(s-p))*((x:ℂ)^s/s)+-Φ s*((x:ℂ)^s/s):=by ring
  _ = _:=by
      rw[z,K,B]
      have:((∑ p∈j,a p/p)-Φ 0)/(s-0)=
        (∑ p∈j,a p/p)/(s-0)+(-Φ 0)/(s-0):=by ring
      rw[this]; ring
end Â
namespace Â
open Complex Set Filter Topology Metric
open scoped Real Interval
export È (ἄ)
lemma ῴ {ρ:ℂ} (h:Î ρ=0) (d:-1<ρ.re):0<ρ.re:=by
 by_contra f
 exact Í.zh.u4 d (not_lt.mp f) h
lemma y4 {x:ℝ} (c:1<x):1<Á.ŭ x:=by
 unfold Á.ŭ
 have:=ϑ c
 have:0<1/Ñ x:=by positivity
 linarith
lemma ai4 {x L:ℝ} (hx:1<x) (z1:0<L) (Z:Finset ℂ)
  (Y:∀ ρ∈Z,Î ρ=0∧0<ρ.re∧|ρ.im|<L)
  (aot:∀ ρ,Î ρ=0 → 0<ρ.re → |ρ.im| ≤ L → ρ∈Z):
  Á.ϳ (λ s ↦ -Ô Î s*((x:ℂ)^s/s))
    (-1/2) (Á.ŭ x) (-L) L=
   2*π*I*((x:ℂ)-∑ ρ∈Z,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ
    - Ô Î 0):=by
 classical
 set c:=Á.ŭ x with hc
 have hc1:1<c:= y4 hx
 have tp:0<x:=by linarith
 set K:Set ℂ:=[[(-1/2:ℝ),c]] ×ℂ [[-L,L]] with hK
 have atz:∀ s:ℂ,s∈K↔-1/2 ≤ s.re∧s.re ≤ c∧-L ≤ s.im∧s.im ≤ L:=by
  intro s
  rw[hK,ė,Ā (by linarith),Ā (by linarith)]
  simp only[mem_Icc]; tauto
 have J:(1:ℂ)∉Z:=λ h ↦ se (Y 1 h).1
 have h0Z:(0:ℂ)∉Z:=λ h ↦ by have:=(Y 0 h).2.1; simp at this
 have hZK:∀ ρ∈K,ρ≠1 → Î ρ=0 → ρ∈Z:=by
  intro ρ s8 _ h0
  rw[atz] at s8
  exact aot ρ h0 (ῴ h0 (by linarith)) (abs_le.mpr ⟨s8.2.2.1,s8.2.2.2⟩)
 have h0K:(0:ℂ)∈K:=(atz 0).mpr
  ⟨by norm_num,by norm_num; linarith,by norm_num; linarith,by norm_num; linarith⟩
 obtain ⟨G,hG,hGK,a5e⟩:=agz Z J hZK
 set U:Set ℂ:={w | G w≠0} with hU
 have hUo:IsOpen U:=isOpen_ne_fun hG.continuous Χ
 have X:K ⊆ U:=λ w Q ↦ hGK w Q
 set Φ:ℂ → ℂ:=Ô G with hΦ
 have a5f:à ℂ Φ U:=λ w Q ↦ 
  (((hG.analyticAt w).deriv.differentiableAt).div (hG w) Q).differentiableWithinAt
 set E:Finset ℂ:=insert 1 Z with H
 set a:ℂ → ℂ:=λ p ↦ if p=1 then -1 else (Ï Î p:ℂ) with ha
 have N:(0:ℂ)∉E:=by
  rw[H,Ἰ,not_or]; exact ⟨zero_ne_one,h0Z⟩
 have a5g:∀ s∈K,s∉E → Î s≠0:=by
  intro s hs B h0
  rw[H,Ἰ,not_or] at B
  exact B.2 (hZK s hs B.1 h0)
 have hld:∀ s∈K,s∉E → Ô Î s=∑ p∈E,a p/(s-p)+Φ s:=by
  intro s hs B
  have zt:=a5g s hs B
  rw[H,Ἰ,not_or] at B
  rw[a5e s B.2 B.1 zt,H,έ J]
  have:∀ ρ∈Z,a ρ/(s-ρ)=(Ï Î ρ:ℂ)/(s-ρ):=by
   intro ρ s8
   simp only[ha,ã (fun (h:ρ=1)=>J (h ▸ s8))]
  rw[û rfl this]
  simp only[ha,ô rfl]
  ring
 set g:ℂ → ℂ:=λ s ↦ -(∑ p∈E,(a p/p)*(ŷ x p s-ŷ x 0 s))-
     dslope (λ w ↦ Φ w*(x:ℂ)^w) 0 s with hg
 have a5h:(x:ℂ)≠0:=by exact_mod_cast tp.ne'
 have hDd:à ℂ (dslope (λ w ↦ Φ w*(x:ℂ)^w) 0) U:=by
  have h0U:U∈𝓝 (0:ℂ):=hUo.mem_nhds (X h0K)
  apply (differentiableOn_dslope h0U).mpr
  intro w Q
  exact ((a5f w Q).differentiableAt (hUo.mem_nhds Q) |>.mul
   ((ū).const_cpow (Or.inl a5h))).differentiableWithinAt
 have hgd:à ℂ g K:=by
  intro w Q
  apply qr
  ·apply DifferentiableWithinAt.neg
   apply ὼ
   apply mj
   intro p _
   exact ((z3 tp p w).sub (z3 tp 0 w)).const_mul _
  ·exact ((hDd w (X Q)).differentiableAt (hUo.mem_nhds (X Q))).differentiableWithinAt
 set r:ℂ → ℂ:=λ q ↦ if q=0 then (∑ p∈E,a p/p)-Φ 0
     else -(a q*(x:ℂ)^q/q) with hr
 have ah5:=Á.w7
  (f:=λ s ↦ -Ô Î s*((x:ℂ)^s/s)) (g:=g)
  (a:=-1/2) (b:=c) (c:=-L) (d:=L) (insert 0 E) r
  (by
   intro p V
   rw[Ἰ] at V
   rcases V with rfl | V
   ·exact ⟨by norm_num,by norm_num; linarith,by norm_num; linarith,
     by norm_num; linarith⟩
   rw[H,Ἰ] at V
   rcases V with rfl | V
   ·exact ⟨by norm_num,by norm_num; linarith,by norm_num; linarith,
     by norm_num; linarith⟩
   ·obtain ⟨h0,tu,um⟩:=Y p V
    have h1:=ἄ h0
    have:=abs_lt.mp um
    exact ⟨by linarith,by linarith,this.1,this.2⟩)
  (hgd.continuousOn)
  (by
   intro s hs B
   rw[Ἰ,not_or] at B
   rw[hld s hs B.2]
   exact afo E N a Φ B.1 B.2)
 rw[Á.yl hgd,ϟ] at ah5
 rw[ah5]
 have hl0:Ô Î 0=-(∑ p∈E,a p/p)+Φ 0:=by
  rw[hld 0 h0K N]
  simp only[zero_sub,𝖇,𝖈]
 have a1a:∑ q∈insert 0 E,r q=
   ((∑ p∈E,a p/p)-Φ 0)+∑ q∈E,-(a q*(x:ℂ)^q/q):=by
  rw[έ N]
  simp only[hr,ô rfl]
  congr 1
  apply û rfl
  intro q hq
  rw[ã (fun (h:q=0)=>N (h ▸ hq))]
 have ayn:∑ q∈E,-(a q*(x:ℂ)^q/q)=
   (x:ℂ)-∑ ρ∈Z,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ:=by
  rw[H,έ J]
  simp only[ha,ô rfl,cpow_one]
  have:∀ ρ∈Z,-((if ρ=1 then (-1:ℂ) else (Ï Î ρ:ℂ))*
    (x:ℂ)^ρ/ρ)=-((Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ):=by
   intro ρ s8
   rw[ã (fun (h:ρ=1)=>J (h ▸ s8))]
  rw[û rfl this,𝖈]
  ring
 rw[a1a,ayn,hl0]
 ring
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
lemma 𝔢 {x:ℝ} (F:1<x) {τ a b B:ℝ} (E:τ≠0) (A:a ≤ b) (C:0 ≤ B)
  (j:∀ σ∈Icc a b,‖Ô Î ((σ:ℂ)+τ*I)‖ ≤ B):
  ‖∫ σ:ℝ in a..b,-Ô Î ((σ:ℂ)+τ*I)*
      ((x:ℂ)^((σ:ℂ)+τ*I)/((σ:ℂ)+τ*I))‖ ≤ B*x^b/(|τ| *Ñ x):=by
 have k:0<x:=by linarith
 have H:0<Ñ x:=ϑ F
 have q:0< |τ|:=ῥ.mpr E
 calc _ ≤ ∫ σ in a..b,B*(x^σ/|τ|):=by
       apply 𝕿 A
       ·refine Û (λ σ hσ ↦ ?_)
        rw[ĉ,Τ]
        have G:=j σ ⟨hσ.1.le,hσ.2⟩
        have D:=Á.ᾘ k ((σ:ℂ)+τ*I) |τ| q (by
         have:=ň ((σ:ℂ)+τ*I); simpa using this)
        simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,
         Α,ŵ] at D
        exact Ď G D (ċ _) C
       ·exact (((Χ.rpow 𝕸 λ _ ↦ Or.inl k.ne').div_const
         _).const_mul B).intervalIntegrable _ _
  _ = B/|τ| *((x^b-x^a)/Ñ x):=by
      rw[ ←  Á.zg k (by linarith) a b,
        ←  ὥ]
      congr 1; funext σ; ring
  _ ≤ B*x^b/(|τ| *Ñ x):=by
      have:0 ≤ x^a:=by positivity
      rw[div_mul_div_comm]
      apply ř _ (by positivity)
      exact î (by linarith) C
lemma 𝖎 {t:ℝ} (d:4 ≤ |t|):
  ((∑ ρ∈(Ľ t).toFinset,Ï Î ρ:ℕ):ℝ) ≤ 
   12*Ñ (1800*t^2):=by
 have h:∑ᶠ ρ∈ὑ t,(Ï Î ρ:ℝ) ≤ 
   12*Ñ (1800*t^2):=𝖓 d
 rw[Ϛ _ (Ľ t)] at h
 push_cast; exact h
lemma xf {t:ℝ} (q:4 ≤ |t|) {s:ℂ}
  (A:s∈Ò ((3/2:ℂ)+t *I) 2) (B:Î s≠0) {δ:ℝ} (k:0<δ)
  (C:∀ ρ∈(Ľ t).toFinset,δ ≤ ‖s-ρ‖):
  ‖Ô Î s‖ ≤ 12*Ñ (1800*t^2)/δ+13100*Ñ (1800*t^2)
   + 421:=by
 have D:=adg q A B
 have j:‖∑ ρ∈(Ľ t).toFinset,
   (Ï Î ρ:ℂ)/(s-ρ)‖ ≤ 12*Ñ (1800*t^2)/δ:=by
  calc _ ≤ ∑ ρ∈(Ľ t).toFinset,‖(Ï Î ρ:ℂ)/(s-ρ)‖:=
        ŀ _ _
   _ ≤ ∑ ρ∈(Ľ t).toFinset,(Ï Î ρ:ℝ)/δ:=by
       apply đ
       intro ρ s8
       rw[ź,ὴ]
       exact Ş (Ĝ _) k (C ρ s8)
   _ = ((∑ ρ∈(Ľ t).toFinset,Ï Î ρ:ℕ):ℝ)/δ:=by
       rw[ ←  ϸ]; push_cast; rfl
   _ ≤ 12*Ñ (1800*t^2)/δ:=
       ř (𝖎 q) k.le
 calc ‖Ô Î s‖ ≤ ‖Ô Î s-∑ ρ∈(Ľ t).toFinset,
       (Ï Î ρ:ℂ)/(s-ρ)‖+‖∑ ρ∈(Ľ t).toFinset,
       (Ï Î ρ:ℂ)/(s-ρ)‖:=norm_le_norm_sub_add _ _
  _ ≤ _:=by linarith
lemma 𝓽 {t:ℝ} {ρ:ℂ} (g:ρ∈ὑ t):0<ρ.re∧ρ.re<1:=by
 obtain ⟨d,f⟩:=g
 rw[Ἑ,Ņ] at f
 have:=ϡ (ρ-((3/2:ℂ)+t *I))
 simp at this
 have j:=(abs_le.mp (this.trans f)).1
 exact ⟨ῴ d (by linarith),ἄ d⟩
lemma ag0 {t:ℝ} {ρ:ℂ} (c:ρ∈ὑ t):|ρ.im-t| ≤ 11/5:=by
 obtain ⟨-,d⟩:=c
 rw[Ἑ,Ņ] at d
 have:=ň (ρ-((3/2:ℂ)+t *I))
 simp at this
 linarith
lemma afp {t:ℝ} (q:4 ≤ |t|):
  ‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ 
   24*Ñ (1800*t^2)+13100*Ñ (1800*t^2)+421:=by
 set s:ℂ:=((-1/2:ℝ):ℂ)+t *I with d
 have j:s∈Ò ((3/2:ℂ)+t *I) 2:=by
  rw[Ἑ,Ņ,d]
  have:((-1/2:ℝ):ℂ)+t *I-((3/2:ℂ)+t *I)=-2:=by push_cast; ring
  rw[this]; simp
 have k:Î s≠0:=
  Í.zh.u4 (by simp[d]; norm_num) (by simp[d]; norm_num)
 have h:=xf q j k (δ:=1/2) (by norm_num) (by
  intro ρ s8
  rw[Ğ] at s8
  have A:=(𝓽 s8).1
  have:=ϡ (s-ρ)
  have e:(s-ρ).re=-1/2-ρ.re:=by simp[d]
  rw[e,Ϟ (by linarith)] at this
  linarith)
 have e:12*Ñ (1800*t^2)/(1/2)=24*Ñ (1800*t^2):=by ring
 linarith
lemma afq:∃ uh:ℝ,0 ≤ uh∧∀ t∈Icc (-4:ℝ) 4,
  ‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ uh:=by
 have F:è (λ t:ℝ ↦ ‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖)
   (Icc (-4) 4):=by
  intro t _
  apply 𝕰
  apply ContinuousAt.norm
  set s:ℂ:=((-1/2:ℝ):ℂ)+t *I with g
  have E:s≠1:=by intro h; have:=ĸ re h; simp[g] at this; norm_num at this
  have k:Î s≠0:=
   Í.zh.u4 (by simp[g]; norm_num)
    (by simp[g]; norm_num)
  have hA:=𝖏 E
  have B:ContinuousAt (λ z ↦ deriv Î z/Î z) s:=
   hA.deriv.continuousAt.div hA.continuousAt k
  exact B.comp (f:=λ t:ℝ ↦ ((-1/2:ℝ):ℂ)+t *I) (by fun_prop)
 obtain ⟨K,D⟩:=isCompact_Icc.exists_bound_of_continuousOn F
 refine ⟨max K 0,ļ _ _,λ t j ↦ ?_⟩
 have:=D t j
 rw[norm_norm] at this
 exact this.trans (ğ _ _)
lemma ak0 {x j D:ℝ} (U:1<x) (H:0 ≤ j) (G:0 ≤ D)
  (A:∀ t∈Icc (-j) j,‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ D):
  ‖∫ t:ℝ in (-j)..j,-Ô Î (((-1/2:ℝ):ℂ)+t *I)*
      ((x:ℂ)^(((-1/2:ℝ):ℂ)+t *I)/(((-1/2:ℝ):ℂ)+t *I))‖ ≤ 
   4*D*x^(-1/2:ℝ)*(Ñ (1/2+j)-Ñ (1/2)):=by
 have Q:0<x:=by linarith
 set K:ℝ:=2*D*x^(-1/2:ℝ) with M
 have S:0 ≤ K:=by positivity
 set g:ℝ → ℝ:=λ t ↦ K/(1/2+|t|) with J
 have hgc:â g:=by
  apply Continuous.div Χ (by fun_prop)
  intro t; positivity
 have N:∀ t∈Icc (-j) j,‖-Ô Î (((-1/2:ℝ):ℂ)+t *I)*
   ((x:ℂ)^(((-1/2:ℝ):ℂ)+t *I)/(((-1/2:ℝ):ℂ)+t *I))‖ ≤ g t:=by
  intro t q
  rw[ĉ,Τ]
  have E:=ϡ (((-1/2:ℝ):ℂ)+t *I)
  have R:=ň (((-1/2:ℝ):ℂ)+t *I)
  simp at E R
  have L:=Á.ᾘ Q (((-1/2:ℝ):ℂ)+t *I)
   ((1/2+|t|)/2) (by positivity) (by norm_num at E ⊢; linarith)
  simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
   ŵ] at L
  calc _ ≤ D*(x^(-1/2:ℝ)/((1/2+|t|)/2)):=
        Ď (A t q) L (ċ _) G
   _=g t:=by simp only[J,M]; field_simp
 have F:∫ t in (-j)..j,g t=2*(K*(Ñ (1/2+j)-Ñ (1/2))):=by
  rw[ ←  gz (b:=0) (hgc.intervalIntegrable _ _)
   (hgc.intervalIntegrable _ _)]
  have E:= oc (a:=0) (b:=j) g
  simp only[𝕶] at E
  rw[ ←  E]
  have O:∫ t in (0:ℝ)..j,g (-t)=∫ t in (0:ℝ)..j,K/(1/2+t):=by
   apply 𝕷
   intro t q
   rw[Ā H] at q
   simp only[J,ſ,ġ q.1]
  have P:∫ t in (0:ℝ)..j,g t=∫ t in (0:ℝ)..j,K/(1/2+t):=by
   apply 𝕷
   intro t q
   rw[Ā H] at q
   simp only[J,ġ q.1]
  rw[O,P,Á.ym (by norm_num) H]
  ring
 calc _ ≤ ∫ t in (-j)..j,g t:=by
       apply 𝕿 (by linarith)
       ·exact Û (λ t q ↦ N t ⟨q.1.le,q.2⟩)
       ·exact hgc.intervalIntegrable _ _
  _ = 4*D*x^(-1/2:ℝ)*(Ñ (1/2+j)-Ñ (1/2)):=by
      rw[F,M]; ring
lemma ar3 {x f:ℝ} (q:1<x):
  ∫ t : ℝ in (-f)..f,-Ô Î ((Á.ŭ x:ℂ)+t *I)*
      ((x:ℂ)^((Á.ŭ x:ℂ)+t *I)/
       ((Á.ŭ x:ℂ)+t *I))=
   ∫ t:ℝ in (-f)..f,ý (λ n ↦ (ph n:ℂ))
    ((Á.ŭ x:ℂ)+t *I)*
    ((x:ℂ)^((Á.ŭ x:ℂ)+t *I)/
     ((Á.ŭ x:ℂ)+t *I)):=by
 apply 𝕷
 intro t _
 have u:= y4 q
 have j:1<((Á.ŭ x:ℂ)+t *I).re:=by simp; linarith
 simp only
 rw[ka j,Ὑ,ᾧ]
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
lemma afr (t:ℝ):
  ((Ľ t).toFinset.card:ℝ) ≤ 
   ((∑ ρ∈(Ľ t).toFinset,Ï Î ρ:ℕ):ℝ):=by
 have:(Ľ t).toFinset.card ≤ 
   ∑ ρ∈(Ľ t).toFinset,Ï Î ρ:=by
  rw[Finset.card_eq_sum_ones]
  apply đ
  intro ρ s8
  rw[Ğ] at s8
  have g:=s8.1
  have j:ρ≠1:=λ h ↦ se (h ▸ g)
  exact Ű j g
 exact_mod_cast this
lemma 𝖞 {ρ:ℂ} {t:ℝ} (c:Î ρ=0) (j:0<ρ.re) (A:ρ.re<1)
  (k:|ρ.im-t| ≤ 1/2):ρ∈ὑ t:=by
 refine ⟨c, ?_⟩
 rw[Ἑ,Ņ]
 have d:‖ρ-((3/2:ℂ)+t *I)‖^2=(ρ.re-3/2)^2+(ρ.im-t)^2:=by
  rw[Complex.sq_norm,Ή]; simp; ring
 have D:(ρ.re-3/2)^2 ≤ 9/4:=by nlinarith
 have B:(ρ.im-t)^2 ≤ 1/4:=by
  rw[ ←  é]; nlinarith[Ŕ (ρ.im-t)]
 nlinarith[ċ (ρ-((3/2:ℂ)+t *I))]
def ἣ (T:ℝ):Set ℂ:=
 {ρ:ℂ | Î ρ=0∧0<ρ.re∧T-3 ≤ |ρ.im|∧|ρ.im| ≤ T+4}
lemma 𝖔 (T:ℝ):(ἣ T).Finite:=by
 apply ((Ü (0:ℂ) (T+5)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,tu,-,um⟩
 refine ⟨?_,h0⟩
 rw[Ἑ,Ί]
 have c:=ἄ h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 linarith
lemma ayp {T:ℝ} (hT:10 ≤ T):
  ((𝖔 T).toFinset.card:ℝ) ≤ 192*Ñ (1800*(T+4)^2):=by
 classical
 set q:ℕ → ℝ:=λ k ↦ T-3+k with z
 set C:Finset ℂ:=(Ĵ 8).biUnion
  (λ k ↦ (Ľ (q k)).toFinset ∪ (Ľ (-(q k))).toFinset) with V
 have X:(𝖔 T).toFinset ⊆ C:=by
  intro ρ s8
  rw[Ğ] at s8
  obtain ⟨J,R,x8,hu2⟩:=s8
  have O:=ἄ J
  set u:=|ρ.im| with Q
  set v:=u-(T-3)+1/2 with hv
  have G:0 ≤ v:=by linarith
  set k:=⌊v⌋₊ with E
  have x1:(k:ℝ) ≤ v:=ὦ G
  have hk2:v<k+1:=ᾨ v
  have K:k<8:=by
   have:v<8:=by linarith
   exact (Nat.floor_lt G).mpr (by exact_mod_cast this)
  have D:|u-q k| ≤ 1/2:=by
   simp only[z]; rw[ö]; constructor <;> linarith
  rw[V,𝕽]
  refine ⟨k,ŏ.mpr K, ?_⟩
  rw[p0,Ğ,Ğ]
  rcases ų 0 ρ.im with H | H
  ·left
   apply 𝖞 J R O
   rw[Q,ġ H] at D; exact D
  ·right
   apply 𝖞 J R O
   rw[Q,Ϟ H] at D
   rw[show ρ.im- -q k=-(-ρ.im-q k) by ring,ſ]; exact D
 have S:∀ k∈Ĵ 8,∀ t:ℝ,|t|=q k → 
   ((Ľ t).toFinset.card:ℝ) ≤ 12*Ñ (1800*(T+4)^2):=by
  intro k E t P
  have Z:(k:ℝ) ≤ 7:=by
   have:=ŏ.mp E; exact_mod_cast 𝔴.mp this
  have beu:7 ≤ q k:=by simp only[z]; have:(0:ℝ) ≤ k:=Ĝ k; linarith
  have M:4 ≤ |t|:=by rw[P]; linarith
  refine (afr t).trans ((𝖎 M).trans ?_)
  have:1800*t^2 ≤ 1800*(T+4)^2:=by
   have Y:t^2=(q k)^2:=by rw[ ←  é,P]
   have h2:q k ≤ T+4:=by simp only[z]; linarith
   rw[Y]; nlinarith
  have W:0<1800*t^2:=by
   have h:0< |t|:=by linarith
   have:0<t^2:=by rw[ ←  é]; exact Ķ h 2
   linarith
  have:=ĥ W this
  linarith
 calc ((𝖔 T).toFinset.card:ℝ) ≤ (C.card:ℝ):=by
       exact_mod_cast Ž X
  _ ≤ ∑ k∈Ĵ 8,(((Ľ (q k)).toFinset ∪
        (Ľ (-(q k))).toFinset).card:ℝ):=by
      rw[V]; exact_mod_cast 𝔥
  _ ≤ ∑ k∈Ĵ 8,(24*Ñ (1800*(T+4)^2)):=by
      apply đ
      intro k E
      have hA:=S k E (q k) (Ċ (by simp only[z]; have:(0:ℝ) ≤ k:=Ĝ k; linarith))
      have hB:=S k E (-(q k)) (by rw[ſ]; exact Ċ (by simp only[z]; have:(0:ℝ) ≤ k:=Ĝ k; linarith))
      have:=r8 (Ľ (q k)).toFinset (Ľ (-(q k))).toFinset
      have:(((Ľ (q k)).toFinset ∪ (Ľ (-(q k))).toFinset).card:ℝ) ≤ 
        ((Ľ (q k)).toFinset.card:ℝ)+((Ľ (-(q k))).toFinset.card:ℝ):=by
       exact_mod_cast this
      linarith
  _=192*Ñ (1800*(T+4)^2):=by simp; ring
lemma aqs {T:ℝ} (D:10 ≤ T):∃ j∈Icc T (T+1),∀ ρ∈ἣ T,
  1/(2*(192*Ñ (1800*(T+4)^2)+1)) ≤ abs (j-|ρ.im|):=by
 classical
 set G:Finset ℝ:=(𝖔 T).toFinset.image (λ ρ ↦ |ρ.im|) with H
 obtain ⟨j,C,k⟩:=Í.zh.afn G T
 refine ⟨j,C,λ ρ A ↦ ?_⟩
 have B:|ρ.im|∈G:=Ŧ.mpr ⟨ρ,(Ğ _).mpr A,rfl⟩
 refine ī ?_ (k _ B)
 have E:(G.card:ℝ) ≤ 192*Ñ (1800*(T+4)^2):=by
  refine ī ?_ (ayp D)
  exact_mod_cast Finset.card_image_le
 apply Ἴ (by positivity)
 linarith
lemma ah7 {T k t:ℝ} (j:k∈Icc T (T+1)) (q:|t|=k) {ρ:ℂ}
  (d:ρ∈ὑ t):ρ∈ἣ T:=by
 have p:=ag0 d
 have o:=(𝓽 d).1
 refine ⟨d.1,o, ?_, ?_⟩
 ·have:=ἕ t ρ.im
  rw[ὂ] at p
  linarith[j.1]
 ·have:=ἕ ρ.im t
  linarith[j.2]
lemma acy {T T' δ:ℝ} (P:10 ≤ T) (B:T'∈Icc T (T+1)) (H:0<δ)
  (F:∀ ρ∈ἣ T,δ ≤ abs (T'-|ρ.im|)) {τ:ℝ} (A:|τ|=T') {σ:ℝ}
  (M:-1/2 ≤ σ) (L:σ ≤ 7/2):
  ‖Ô Î ((σ:ℂ)+τ*I)‖ ≤ 
   12*Ñ (1800*τ^2)/δ+13100*Ñ (1800*τ^2)+421:=by
 have q:4 ≤ |τ|:=by rw[A]; linarith[B.1]
 set s:ℂ:=(σ:ℂ)+τ*I with C
 have j:s∈Ò ((3/2:ℂ)+τ*I) 2:=by
  rw[Ἑ,Ņ]
  have:s-((3/2:ℂ)+τ*I)=((σ-3/2:ℝ):ℂ):=by rw[C]; push_cast; ring
  rw[this,Ĺ,Ě,ö]; constructor <;> linarith
 have D:∀ ρ∈ὑ τ,δ ≤ ‖s-ρ‖:=by
  intro ρ k
  have K:=ah7 B A k
  have Q:=F ρ K
  have O:=ň (s-ρ)
  have e:(s-ρ).im=τ-ρ.im:=by simp[C]
  rw[e] at O
  have N:=abs_abs_sub_abs_le_abs_sub τ ρ.im
  rw[A] at N
  linarith
 have E:Î s≠0:=by
  intro J
  have G:s∈ὑ τ:=⟨J,í (by norm_num) j⟩
  have:=D s G
  rw[Α,Ἇ] at this
  linarith
 exact xf q j E H (λ ρ k ↦ D ρ ((Ğ _).mp k))
lemma alv {x T:ℝ} (U:1<x) (Y:10 ≤ T) (D:Finset ℂ)
  (O:∀ ρ∈D,Î ρ=0∧0<ρ.re∧T< |ρ.im|∧|ρ.im| ≤ T+1):
  ‖∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   24*Ñ (1800*(T+1/2)^2)*x/T:=by
 classical
 have P:0<x:=by linarith
 set A:=(Ľ (T+1/2)).toFinset
 set B:=(Ľ (-(T+1/2))).toFinset
 have E:D ⊆ A ∪ B:=by
  intro ρ s8
  obtain ⟨j,J,k,N⟩:=O ρ s8
  have z:=ἄ j
  rw[p0,Ğ,Ğ]
  rcases ų 0 ρ.im with H | H
  ·left; apply 𝖞 j J z
   rw[ġ H] at k N; rw[ö]; constructor <;> linarith
  ·right; apply 𝖞 j J z
   rw[Ϟ H] at k N; rw[ö]; constructor <;> linarith
 have Q:∀ ρ∈D,‖(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   (Ï Î ρ:ℝ)*(x/T):=by
  intro ρ s8
  obtain ⟨j,J,k,-⟩:=O ρ s8
  have z:=ἄ j
  rw[ź,ĉ,ὴ,ῠ P,
   Ὢ]
  apply î _ (Ĝ _)
  have L:x^ρ.re ≤ x:=by
   calc x^ρ.re ≤ x^(1:ℝ):=ĺ U.le z.le
    _=x:=Ϸ x
  have W:T ≤ ‖ρ‖:=by have:=ň ρ; linarith
  exact su P.le L (by linarith) W
 have V:=𝖎 (t:=T+1/2) (by rw[Ċ (by linarith)]; linarith)
 have K:=𝖎 (t:=-(T+1/2)) (by rw[ſ,Ċ (by linarith)]; linarith)
 rw[neg_sq] at K
 have G:((∑ ρ∈D,Ï Î ρ:ℕ):ℝ) ≤ 
   24*Ñ (1800*(T+1/2)^2):=by
  have k:∑ ρ∈D,Ï Î ρ ≤ 
    ∑ ρ∈A ∪ B,Ï Î ρ:=
   Ŷ E (λ _ _ _ ↦ ῑ _)
  have N:=Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=λ ρ ↦ Ï Î ρ)
  have X:∑ ρ∈A ∪ B,Ï Î ρ ≤ 
    ∑ ρ∈A,Ï Î ρ+∑ ρ∈B,Ï Î ρ:=by
   omega
  have Z:((∑ ρ∈D,Ï Î ρ:ℕ):ℝ) ≤ 
    ((∑ ρ∈A,Ï Î ρ:ℕ):ℝ)+
     ((∑ ρ∈B,Ï Î ρ:ℕ):ℝ):=by
   exact_mod_cast k.trans X
  linarith
 calc ‖∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖
    ≤  ∑ ρ∈D,‖(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖:=ŀ _ _
  _ ≤ ∑ ρ∈D,(Ï Î ρ:ℝ)*(x/T):=đ Q
  _ = ((∑ ρ∈D,Ï Î ρ:ℕ):ℝ)*(x/T):=by
      rw[ ←  Ἱ]; push_cast; rfl
  _ ≤ 24*Ñ (1800*(T+1/2)^2)*(x/T):=
      ą G (by positivity)
  _=24*Ñ (1800*(T+1/2)^2)*x/T:=by ring
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
def a5j (T:ℝ):Set ℂ:={ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}
lemma Ÿ (T:ℝ):(a5j T).Finite:=by
 apply ((Ü (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,tu,um⟩
 refine ⟨?_,h0⟩
 rw[Ἑ,Ί]
 have c:=ἄ h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 linarith
lemma afs {x:ℝ} (q:1 ≤ x) (F:Finset ℂ)
  (j:∀ ρ∈F,Î ρ=0∧0<ρ.re):
  ‖∑ ρ∈F,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   x*∑ ρ∈F,(Ï Î ρ:ℝ)/‖ρ‖:=by
 have k:0<x:=by linarith
 refine (ŀ _ _).trans ?_
 rw[Ħ]
 apply đ
 intro ρ s8
 obtain ⟨z,d⟩:=j ρ s8
 have A:=ἄ z
 rw[ź,ĉ,ὴ,ῠ k]
 have B:x^ρ.re ≤ x:=by
  calc x^ρ.re ≤ x^(1:ℝ):=ĺ q A.le
   _=x:=Ϸ x
 have C:0<‖ρ‖:=Ἧ.mpr (λ h ↦ by rw[h] at d; simp at d)
 calc (Ï Î ρ:ℝ)*x^ρ.re/‖ρ‖
    ≤  (Ï Î ρ:ℝ)*x/‖ρ‖:=by gcongr
  _=x*((Ï Î ρ:ℝ)/‖ρ‖):=by ring
lemma 𝓧 {x:ℝ} (d:10 ≤ x):2 ≤ Ñ x:=by
 rw[Ὣ (by linarith)]
 have f:=ὣ
 have:Ù 2=Ù 1*Ù 1:=by rw[ ←  Į]; norm_num
 rw[this]
 have c:=ĳ 1
 nlinarith
lemma ᾍ {x y:ℝ} (d:10 ≤ x) (z:1 ≤ y) (f:y ≤ 2*x):
  Ñ (1800*y^2) ≤ 7*Ñ x:=by
 have q:=𝓧 d
 have B:Ñ (1800*y^2) ≤ Ñ (7200*x^2):=
  ĥ (by positivity) (by nlinarith)
 have A:Ñ (7200*x^2)=Ñ 7200+2*Ñ x:=by
  rw[Ļ (by norm_num) (by positivity),ń]; push_cast; ring
 have k:Ñ 7200<9:=by
  rw[m6 (by norm_num)]
  have j:=ᾢ
  have:Ù 9=Ù 1^9:=by rw[ ←  Ο]; norm_num
  rw[this]
  have:(2.7182818283:ℝ)^9 ≤ Ù 1^9:=Ĉ (by norm_num) j.le 9
  have:(7200:ℝ)<(2.7182818283:ℝ)^9:=by norm_num
  linarith
 linarith
lemma ag2:Ñ 5<2:=by
 rw[m6 (by norm_num)]
 have c:=ᾢ
 have:Ù 2=Ù 1*Ù 1:=by rw[ ←  Į]; norm_num
 rw[this]; nlinarith
lemma ak2 {x:ℝ} (j:1<x):
  x^Á.ŭ x=Ù 1*x:=by
 have c:0<x:=by linarith
 have q:0<Ñ x:=ϑ j
 unfold Á.ŭ
 rw[ἂ c,Ᾱ,ĝ,ῄ q.ne',Į,
  ϛ c]; ring
set_option maxHeartbeats 4000000 in
lemma a1c {uh:ℝ} (aa9:0 ≤ uh)
  (ak3:∀ t∈Icc (-4:ℝ) 4,‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ uh)
  {x T:ℝ} (hx:2 ≤ x) (hT:10 ≤ T) (hTx:T ≤ x):
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
      (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   (2700000+8*uh+7*‖Ô Î 0‖)*x*Ñ x^2/T:=by
 classical
 have aov:10 ≤ x:=ī hT hTx
 have x2:1<x:=by linarith
 have tp:0<x:=by linarith
 set G:=Ñ x with ayq
 have ajg:2 ≤ G:=𝓧 aov
 have ua:0<T:=by linarith
 set Q:ℝ:=x*G^2/T with hQ
 have hxT:1 ≤ x/T:=by rw[Ĥ ua]; linarith
 have bc4:(4:ℝ) ≤ G^2:=by
  rw[sq]; exact ī (by norm_num) (Ď ajg ajg (by norm_num) (by linarith))
 have aqt:2*G ≤ G^2:=by
  rw[sq]; exact ą ajg (by linarith)
 have hQ1:G^2 ≤ Q:=by
  rw[hQ,Ŵ x,Ὢ]
  have:=î hxT (ĩ G)
  linarith
 have hQ4:4 ≤ Q:=by linarith
 obtain ⟨A,ak4,xp⟩:=aqs hT
 set ar4:=Ñ (1800*(T+4)^2) with bc5
 have bav:0 ≤ ar4:=ĵ (by
  have:(1:ℝ) ≤ (T+4)^2:=Β (by linarith)
  linarith)
 set δ0:ℝ:=1/(2*(192*ar4+1)) with ahu
 have ab0:0<δ0:=by positivity
 have ar5:T ≤ A:=ak4.1
 have bev:A ≤ T+1:=ak4.2
 have U:0<A:=by linarith
 set c:=Á.ŭ x with hc
 have hc1:1<c:= y4 x2
 have hc2:c ≤ 3/2:=by
  rw[hc]; unfold Á.ŭ
  rw[ ←  ayq]
  have:1/G ≤ 1/2:=Ἴ (by norm_num) ajg
  linarith
 set Z':=(Ÿ A).toFinset with Y
 have a1d:∀ ρ:ℂ,Î ρ=0 → 0<ρ.re → |ρ.im|≠A:=by
  intro ρ V tu heq
  have hW:ρ∈ἣ T:=⟨V,tu,by linarith,by linarith⟩
  have:=xp ρ hW
  rw[heq,Α,abs_zero] at this
  linarith
 have akz:∀ ρ∈Z',Î ρ=0∧0<ρ.re∧|ρ.im|<A:=by
  intro ρ s8
  rw[Y,Ğ] at s8
  exact ⟨s8.1,s8.2.1,lt_of_le_of_ne s8.2.2 (a1d ρ s8.1 s8.2.1)⟩
 have aot:∀ ρ,Î ρ=0 → 0<ρ.re → |ρ.im| ≤ A → ρ∈Z':=by
  intro ρ V tu um
  rw[Y,Ğ]; exact ⟨V,tu,um⟩
 have acp:=ai4 x2 U Z' akz aot
 simp only[Á.ϳ] at acp
 set K:=∫ σ:ℝ in (-1/2)..c,-Ô Î ((σ:ℂ)+((-A:ℝ):ℂ)*I)*
     ((x:ℂ)^((σ:ℂ)+((-A:ℝ):ℂ)*I)/((σ:ℂ)+((-A:ℝ):ℂ)*I)) with bew
 set O:=∫ σ:ℝ in (-1/2)..c,-Ô Î ((σ:ℂ)+(A:ℂ)*I)*
     ((x:ℂ)^((σ:ℂ)+(A:ℂ)*I)/((σ:ℂ)+(A:ℂ)*I)) with bex
 set R:=∫ t:ℝ in (-A)..A,-Ô Î ((c:ℂ)+t *I)*
     ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)) with hR
 set Lf:=∫ t:ℝ in (-A)..A,-Ô Î (((-1/2:ℝ):ℂ)+t *I)*
     ((x:ℂ)^(((-1/2:ℝ):ℂ)+t *I)/(((-1/2:ℝ):ℂ)+t *I)) with hLf
 set J:=Ô Î 0 with bc6
 set Sz:=∑ ρ∈Z',(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ with hSz
 have abd:2*(π:ℂ)*(((Ö x:ℝ):ℂ)-(x:ℂ)+Sz)=
   -(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K-I*O+Lf:=by
  linear_combination (-I)*acp+(R-Lf-2*π*((x:ℂ)-Sz-J))*I_mul_I
 have hL':Ñ (1800*A^2) ≤ 7*G:=ᾍ aov (by linarith) (by linarith)
 have bey:0 ≤ Ñ (1800*A^2):=ĵ (by
  have:(1:ℝ) ≤ A^2:=Β (by linarith)
  linarith)
 have bax:ar4 ≤ 7*G:=ᾍ aov (by linarith) (by linarith)
 have ayr:1/δ0 ≤ 2690*G:=by
  rw[ahu,one_div_one_div]; linarith
 set Bh:ℝ:=12*Ñ (1800*A^2)/δ0+13100*Ñ (1800*A^2)+421
  with hBh
 have ays:0 ≤ Bh:=by positivity
 have ayt:Bh ≤ 320000*G^2:=by
  have h1:12*Ñ (1800*A^2)/δ0 ≤ 12*(7*G)*(2690*G):=by
   rw[ᾮ]
   apply Ď (by linarith) ayr (by positivity) (by positivity)
  rw[hBh]; linarith
 have ayu:∀ τ:ℝ,|τ|=A → ∀ σ∈Icc (-1/2:ℝ) c,
   ‖Ô Î ((σ:ℂ)+τ*I)‖ ≤ Bh:=by
  intro τ u0 σ hσ
  have:=acy hT ak4 ab0 xp u0 hσ.1 (by linarith[hσ.2])
  have e:τ^2=A^2:=by rw[ ←  é,u0]
  rw[e] at this; exact this
 have hxc:x^c ≤ 3*x:=by
  rw[hc,ak2 x2]
  have:=ὣ
  exact ą (by linarith) tp.le
 have at2:∀ τ:ℝ,|τ|=A → Bh*x^c/(|τ| *G) ≤ 960000*Q:=by
  intro τ u0
  rw[u0]
  have baz:0<G:=by linarith
  have xo:0<A*G:=by positivity
  have h1:Bh*x^c ≤ 960000*x*G^2:=by
   have:=Ď ayt hxc (by positivity) (by positivity)
   linarith
  have hxl:960000*x*G ≤ 960000*x*G^2:=by
   have:=î (show G ≤ G^2 by linarith) tp.le
   linarith
  calc Bh*x^c/(A*G) ≤ 960000*x*G^2/(A*G):=
        ř h1 xo.le
   _=960000*x*G/A:=by field_simp
   _ ≤ 960000*x*G/T:=Ş (by positivity) ua ar5
   _ ≤ 960000*x*G^2/T:=ř hxl ua.le
   _=960000*Q:=by rw[hQ]; ring
 have bc7:‖K‖ ≤ 960000*Q:=by
  have:=𝔢 x2 (τ:=-A) (a:=-1/2) (b:=c) (B:=Bh) (by linarith)
   (by linarith) ays (ayu (-A) (by rw[ſ,Ċ U]))
  exact this.trans (at2 (-A) (by rw[ſ,Ċ U]))
 have bc8:‖O‖ ≤ 960000*Q:=by
  have:=𝔢 x2 (τ:=A) (a:=-1/2) (b:=c) (B:=Bh) (by linarith)
   (by linarith) ays (ayu A (Ċ U))
  exact this.trans (at2 A (Ċ U))
 set Bl:ℝ:=uh+13124*Ñ (1800*A^2)+421 with hBl
 have a5k:0 ≤ Bl:=by positivity
 have a1e:∀ t∈Icc (-A) A,‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ Bl:=by
  intro t ht
  by_cases h4:|t|<4
  ·have:=ak3 t ⟨by linarith[(abs_lt.mp h4).1],by linarith[(abs_lt.mp h4).2]⟩
   linarith
  ·push Not at h4
   have h1:=afp h4
   have h2:Ñ (1800*t^2) ≤ Ñ (1800*A^2):=by
    apply Real.log_le_log (by have:0< |t|:=by linarith
                              have:0<t^2:=by rw[ ←  é]; exact Ķ this 2
                              linarith)
    have:t^2 ≤ A^2:=by
     rw[ ←  é t]; exact Ĉ (Ŕ _) (abs_le.mpr ⟨ht.1,ht.2⟩) 2
    linarith
   linarith
 have bez:‖Lf‖ ≤ (4*uh+738312)*Q:=by
  have h:=ak0 x2 U.le a5k a1e
  have hxh:x^(-1/2:ℝ) ≤ 1:=Ῡ x2.le (by norm_num)
  have ur:Ñ (1/2+A)-Ñ (1/2) ≤ 2*G:=by
   rw[ ←  ἥ (by linarith) (by norm_num)]
   have h5:Ñ ((1/2+A)/(1/2)) ≤ Ñ (5*x):=
    ĥ (by positivity) (by rw[ĕ (by norm_num)]; linarith)
   rw[Ļ (by norm_num) tp.ne'] at h5
   linarith[ag2]
  have aax:0 ≤ Ñ (1/2+A)-Ñ (1/2):=by
   rw[ ←  ἥ (by linarith) (by norm_num)]
   exact ĵ (by rw[Ĥ (by norm_num)]; linarith)
  have ba1:Bl ≤ uh+92289*G:=by rw[hBl]; linarith
  calc ‖Lf‖ ≤ 4*Bl*x^(-1/2:ℝ)*(Ñ (1/2+A)-Ñ (1/2)):=h
   _ ≤ 4*Bl*1*(2*G):=by gcongr
   _ ≤ 4*(uh+92289*G)*1*(2*G):=by gcongr
   _ ≤ (4*uh+738312)*G^2:=by
       have:=î aqt aa9
       linarith
   _ ≤ (4*uh+738312)*Q:=î hQ1 (by positivity)
 have hRP:‖R-2*π*((Ö x:ℝ):ℂ)‖ ≤ 2500*Q:=by
  have h1:R=∫ t:ℝ in (-A)..A,ý (λ n ↦ (ph n:ℂ))
    ((c:ℂ)+t *I)*((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)):=ar3 x2
  rw[h1]
  have h2:=Á.aoq hx (by linarith) (show A ≤ 2*x by linarith)
  refine h2.trans ?_
  calc 2500*x*Ñ x^2/A ≤ 2500*x*Ñ x^2/T:=
        Ş (by positivity) ua ar5
   _=2500*Q:=by rw[hQ,ayq]; ring
 have ba2:‖2*(π:ℂ)*J‖ ≤ 7*‖J‖*Q:=by
  rw[ĉ,ĉ,ţ,Ĺ,Ě,
   Ċ Ŗ]
  have:=ἔ
  have V:=ċ J
  have h1:2*π*‖J‖ ≤ 7*‖J‖:=ą (by linarith) V
  have h2:‖J‖*1 ≤ ‖J‖*Q:=î (by linarith) V
  linarith
 have uj:(Ÿ T).toFinset ⊆ Z':=by
  intro ρ s8
  rw[Ğ] at s8
  rw[Y,Ğ]
  exact ⟨s8.1,s8.2.1,ī s8.2.2 ar5⟩
 set D:=Z' \ (Ÿ T).toFinset with hD
 have ayv:∀ ρ∈D,Î ρ=0∧0<ρ.re∧T< |ρ.im|∧|ρ.im| ≤ T+1:=by
  intro ρ s8
  rw[hD,Ν,Y,Ğ,Ğ] at s8
  obtain ⟨⟨V,tu,um⟩,hnot⟩:=s8
  refine ⟨V,tu, ?_,by linarith⟩
  by_contra hle; push Not at hle
  exact hnot ⟨V,tu,hle⟩
 have hDb:=alv x2 hT D ayv
 have be0:24*Ñ (1800*(T+1/2)^2)*x/T ≤ 84*Q:=by
  have h1:Ñ (1800*(T+1/2)^2) ≤ 7*G:=ᾍ aov (by linarith) (by linarith)
  have h2:24*Ñ (1800*(T+1/2)^2)*x ≤ 84*(x*G^2):=by
   have:=ą h1 tp.le
   have h3:=î aqt tp.le
   linarith
  calc 24*Ñ (1800*(T+1/2)^2)*x/T ≤ 84*(x*G^2)/T:=
        ř h2 ua.le
   _=84*Q:=by rw[hQ]; ring
 have u8:∑ ρ∈(Ÿ T).toFinset,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ
   = Sz-∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ:=by
  rw[hSz,hD, ←  Finset.sum_sdiff uj]; ring
 have hE:‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖ ≤ 
   ‖R-2*π*((Ö x:ℝ):ℂ)‖+‖2*(π:ℂ)*J‖+‖K‖+‖O‖+‖Lf‖:=by
  have hpi:(1:ℝ) ≤ ‖2*(π:ℂ)‖:=by
   rw[ĉ,ţ,Ĺ,Ě,
    Ċ Ŗ]
   have:=ᾝ; linarith
  have hn:=ĸ norm abd
  rw[ĉ] at hn
  have hX:‖-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K-I*O+Lf‖ ≤ 
    ‖R-2*π*((Ö x:ℝ):ℂ)‖+‖2*(π:ℂ)*J‖+‖K‖+‖O‖+‖Lf‖:=by
   have e1:=Ś (-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K
    - I*O) Lf
   have e2:=Ũ (-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K)
    (I*O)
   have e3:=Ś (-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J) (I*K)
   have e4:=Ũ (-(R-2*π*((Ö x:ℝ):ℂ))) (2*π*J)
   rw[Τ] at e4
   rw[ĉ,ᾱ,Œ] at e2 e3
   linarith
  have V:‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖ ≤ 
    ‖2*(π:ℂ)‖*‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖:=
   le_mul_of_one_le_left (ċ _) hpi
  linarith
 calc ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
       (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖
   = ‖(((Ö x:ℝ):ℂ)-(x:ℂ)+Sz)-
       ∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖:=by
       rw[u8]; ring_nf
  _ ≤ ‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖+
        ‖∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖:=Ũ _ _
  _ ≤ (2500*Q+7*‖J‖*Q+960000*Q+960000*Q+(4*uh+738312)*Q)+84*Q:=by
      gcongr
      ·linarith
      ·linarith
  _ ≤ (2700000+8*uh+7*‖Ô Î 0‖)*x*Ñ x^2/T:=by
      have e:(2700000+8*uh+7*‖J‖)*x*G^2/T=
        (2700000+8*uh+7*‖J‖)*Q:=by rw[hQ]; ring
      rw[e]
      have:0 ≤ uh*Q:=Ģ aa9 (by linarith)
      linarith
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
lemma a1f {x T:ℝ} (J:2 ≤ x) (E:2 ≤ T) (D:T<10):
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
      (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   30*(7+∑ ρ∈(Ÿ 10).toFinset,(Ï Î ρ:ℝ)/‖ρ‖)*
    x*Ñ x^2/T:=by
 classical
 have B:0<x:=by linarith
 have H:0<T:=by linarith
 set M:=∑ ρ∈(Ÿ 10).toFinset,(Ï Î ρ:ℝ)/‖ρ‖ with U
 have G:(Ÿ T).toFinset ⊆ (Ÿ 10).toFinset:=by
  intro ρ d
  rw[Ğ] at d ⊢
  exact ⟨d.1,d.2.1,ī d.2.2 D.le⟩
 have q:∀ ρ∈(Ÿ 10).toFinset,ρ∉(Ÿ T).toFinset → 
   0 ≤ (Ï Î ρ:ℝ)/‖ρ‖:=λ _ _ _ ↦ by positivity
 have N:0 ≤ M:=ŧ (λ _ _ ↦ by positivity)
 have O:‖∑ ρ∈(Ÿ T).toFinset,
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ x*M:=by
  refine (afs (by linarith) _ (λ ρ d ↦ by
   rw[Ğ] at d; exact ⟨d.1,d.2.1⟩)).trans ?_
  exact î (Ŷ G q) B.le
 have hψ:Ö x ≤ 6*x:=by
  have Q:=Chebyshev.psi_le_const_mul_self B.le
  have X:Ñ 4<2:=by
   rw[show (4:ℝ)=2^2 by norm_num,ń]
   have:=Μ; push_cast; linarith
  nlinarith
 have k:=Chebyshev.psi_nonneg x
 have A:‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ x*(7+M):=by
  have P:=Ś (((Ö x:ℝ):ℂ)-(x:ℂ)) (∑ ρ∈(Ÿ T).toFinset,
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ)
  have K:=Ũ ((Ö x:ℝ):ℂ) (x:ℂ)
  rw[Ĺ,Ě,ġ k,Ĺ,
   Ě,Ċ B] at K
  linarith
 have W:0.69<Ñ x:=by
  have:=ĥ (by norm_num) J
  have:=ὠ; linarith
 have L:(1:ℝ) ≤ 3*Ñ x^2:=by nlinarith
 refine A.trans ?_
 have V:x*(7+M) ≤ x*(7+M)*(3*Ñ x^2):=by
  have:0 ≤ x*(7+M):=by positivity
  nlinarith
 have R:x*(7+M)*(3*Ñ x^2)*1 ≤ x*(7+M)*(3*Ñ x^2)*(10/T):=
  î (by rw[Ĥ H]; linarith) (by positivity)
 calc x*(7+M) ≤ x*(7+M)*(3*Ñ x^2)*(10/T):=by linarith
  _=30*(7+M)*x*Ñ x^2/T:=by ring
lemma ar6:∃ C:ℝ,∀ x T:ℝ,2 ≤ x → 2 ≤ T → T ≤ x → 
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+
   ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T},
    (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ C*x*Ñ x^2/T:=by
 obtain ⟨uh,H,G⟩:=afq
 set M:=∑ ρ∈(Ÿ 10).toFinset,(Ï Î ρ:ℝ)/‖ρ‖
 set D:ℝ:=30*(7+M)
 set E:ℝ:=2700000+8*uh+7*‖Ô Î 0‖
 refine ⟨max D E,λ x T L P J ↦ ?_⟩
 have Q:({ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}:Set ℂ).Finite:=Ÿ T
 rw[Ϛ _ Q]
 have V:0<x:=by linarith
 have W:0<T:=by linarith
 have U:0 ≤ x*Ñ x^2/T:=by positivity
 have K:∀ C:ℝ,C ≤ max D E → C*x*Ñ x^2/T ≤ max D E*x*Ñ x^2/T:=by
  intro C O
  have:=ą O U
  calc C*x*Ñ x^2/T=C*(x*Ñ x^2/T):=by ring
   _ ≤ max D E*(x*Ñ x^2/T):=this
   _=max D E*x*Ñ x^2/T:=by ring
 by_cases z:T<10
 ·exact (a1f L P z).trans (K D (ğ _ _))
 ·push Not at z
  exact (a1c H G L z J).trans (K E (ļ _ _))
end Â
end
section
namespace Ë
open Complex Finset É
open scoped Real
def 𝖜 (A D:ℕ):Prop:=
 ∃ c:ℝ,0<c∧∃ K:ℝ,∃ w2:ℕ,∃ vd:ℝ,∀ t:ℝ,vd ≤ t → 
  ∀ N N':ℕ,w2 ≤ N → (N:ℝ)<t → N' ≤ 2*N → 
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A)
lemma 𝓸 {n:ℕ} (q:1 ≤ n) (t:ℝ):
  (n:ℂ)^(-((t:ℂ)*I))=æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast q
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
   ←  ῗ k.le]
 unfold æ Ý
 congr 1
 push_cast
 field_simp
lemma ag3 {n:ℕ} (j:1 ≤ n) (σ t:ℝ):
  1/(n:ℂ)^((σ:ℂ)+t *I)=
   (((n:ℝ)^(-σ):ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast j
 have i:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ ←  𝓸 j,ώ, ←  Complex.cpow_neg,neg_add,ᾯ _ _ i,
  𝕻 k.le]
 push_cast
 rfl
lemma ai5 (f:ℕ → ℂ) (N:ℕ) {uh:ℝ} (C:0 ≤ uh)
  (h:∀ p q:ℕ,1 ≤ p → p ≤ q → q<2*p → q ≤ N → ‖∑ n∈Icc p q,f n‖ ≤ uh):
  ‖∑ n∈Icc 1 N,f n‖ ≤ uh*(Ī 2 N+1):=by
 rw[ ←  ὢ (g:=λ n ↦ Ī 2 n) (t:=Ó (Ī 2 N+1))
  (by
   intro n H
   simp only[ē] at H
   exact ŏ.mpr (o3 (ᾣ H.2)))]
 refine (ŀ _ _).trans ?_
 have K:∀ j,‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),f n‖ ≤ uh:=by
  intro j
  set G:=(Icc 1 N).filter (λ n ↦ Ī 2 n=j) with F
  rcases G.eq_empty_or_nonempty with O | d
  ·rw[O,ῆ,Ἇ]; exact C
  have M:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G:=by
   intro a J b L m B D
   simp only[F,ú,ē] at J L ⊢
   refine ⟨⟨by omega,by omega⟩, ?_⟩
   have:=ᾣ (b:=2) B
   have:=ᾣ (b:=2) D
   omega
  rw[zo G d M]
  set p:=G.min' d
  set q:=G.max' d
  have P:=𝖛 N j p (G.min'_mem d)
  have Q:=𝖛 N j q (G.max'_mem d)
  have E:p ≤ q:=G.min'_le _ (G.max'_mem d)
  have k:=G.min'_mem d
  have A:=G.max'_mem d
  simp only[F,ú,ē] at k A
  refine h p q k.1.1 E ?_ A.1.2
  have:2^(j+1)=2*2^j:=by ring
  omega
 calc ∑ j∈Ó (Ī 2 N+1),‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),f n‖
    ≤  ∑ j∈Ó (Ī 2 N+1),uh:=đ (λ j _ ↦ K j)
  _=_:=by rw[ķ,Ἥ,Ł]; push_cast; ring
lemma y5 {σ:ℝ} (hσ:0<σ) (t:ℝ) {p q:ℕ} (C:1 ≤ p) (j:p ≤ q) {Kb:ℝ}
  (A:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,æ (-Ý (t/(2*π)) n)‖ ≤ Kb):
  ‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖ ≤ (p:ℝ)^(-σ)*Kb:=by
 have z:∀ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)=
   (((n:ℝ)^(-σ):ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
  intro n k
  rw[ē] at k
  exact ag3 (by omega) σ t
 rw[û rfl z]
 exact 𝓼 (λ n ↦ (n:ℝ)^(-σ)) (λ n ↦ æ (-Ý (t/(2*π)) n)) j
  (λ n _ _ ↦ by positivity)
  (λ n k _ ↦ by
   have B:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
   exact Ὗ B (by push_cast; linarith) (by linarith))
  A
lemma alw {A D:ℕ} (hA:1 ≤ A) {c K M ρ lam:ℝ} (C:0<c) (T:0 ≤ K)
  (w6:1 ≤ M) (S:2 ≤ c*M) (L:2*K ≤ c*M) (G:1 ≤ ρ) (Q:M ≤ ρ*lam):
  K/lam^D+(ρ/ρ^(A+D+1)-c*lam^A)*(lam*ρ^(A+D+1)) ≤ 0:=by
 have Z:0<ρ:=by linarith
 have vu:0<lam:=by
  by_contra h
  push Not at h
  nlinarith
 have V:ρ^(A+D+1)≠0:=by positivity
 set x:=ρ*lam with j
 have F:1 ≤ x:=by linarith
 have O:ρ/ρ^(A+D+1)*(lam*ρ^(A+D+1))=x:=by
  rw[j]; field_simp
 have R:c*lam^A*(lam*ρ^(A+D+1))=c*x^A*(x*ρ^D):=by
  rw[j]; ring
 have H:K/lam^D=K*ρ^D/x^D:=by
  rw[j,ŝ]
  have:lam^D≠0:=by positivity
  have:ρ^D≠0:=by positivity
  field_simp
 rw[sub_mul,O,R,H]
 have B:1 ≤ x^D:=Β F
 have q:1 ≤ ρ^D:=Β G
 have z:x ≤ x^A:=le_self_pow₀ F (by omega)
 have W:K*ρ^D/x^D ≤ K*ρ^D:=div_le_self (by positivity) B
 have X:c*x ≤ c*x^A:=î z C.le
 have P:c*M ≤ c*x:=î Q C.le
 set y:=c*x^A
 have U:2 ≤ y:=by linarith
 have J:2*K ≤ y:=by linarith
 have k:0 ≤ x*ρ^D:=by positivity
 have f1:0 ≤ (y-2)*(x*ρ^D):=Ģ (by linarith) k
 have f2:0 ≤ (y-2*K)*(x*ρ^D):=Ģ (by linarith) k
 have Y:0 ≤ K*(x*ρ^D-ρ^D):=Ģ T (by nlinarith)
 have f4:x ≤ x*ρ^D:=le_mul_of_one_le_right (by linarith) q
 nlinarith
lemma aqu {t θ p:ℝ} (C:1 ≤ t) (hθ:θ ≤ 3/10) (A:t ≤ p):
  p^(θ-1)*å (2000*p*(t^((5:ℕ)⁻¹:ℝ))^2) ≤ 45:=by
 have d:0<t:=by linarith
 have D:0<p:=by linarith
 set τ:=t^((5:ℕ)⁻¹:ℝ) with B
 have E:0<τ:=Ἆ d _
 rw[Ὶ (by positivity),Ὶ (by norm_num),ϰ E.le]
 have f:å 2000 ≤ 45:=by
  calc å 2000 ≤ å (45^2):=ϝ (by norm_num)
   _=45:=ϰ (by norm_num)
 have F:p^(θ-1)*å p=p^(θ-1/2):=by
  rw[Ἵ, ←  œ D]; congr 1; ring
 have G:p^(θ-1/2) ≤ t^(θ-1/2):=
  Ὗ d A (by linarith)
 have H:t^(θ-1/2) ≤ t^(-(1/5:ℝ)):=
  ĺ C (by linarith)
 have k:τ*t^(-(1/5:ℝ))=1:=by
  rw[B, ←  œ d]; norm_num
 have J:0 ≤ p^(θ-1/2):=by positivity
 calc p^(θ-1)*(å 2000*å p*τ)
   = å 2000*(τ*(p^(θ-1)*å p)):=by ring
  _=å 2000*(τ*p^(θ-1/2)):=by rw[F]
  _ ≤ 45*(τ*t^(-(1/5:ℝ))):=by
      gcongr
      exact G.trans H
  _=45:=by rw[k,ĝ]
lemma ar9 {A D:ℕ} (hA:1 ≤ A) {c K:ℝ} (hc:0<c) (hK:0 ≤ K) {P:ℕ} {t:ℝ}
  (Y:∀ N N':ℕ,P ≤ N → 1 ≤ N → (N:ℝ)<t → N' ≤ 2*N → 
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A))
  {M ρ σ:ℝ} (w6:1 ≤ M) (hMc:2 ≤ c*M) (hMK:2*K ≤ c*M) (s8:1 ≤ ρ)
  (ht:1024 ≤ t) (hL:ρ^(A+D+1)=Ñ t) (hθ:ρ/Ñ t ≤ 3/10)
  (hσ:1-ρ/Ñ t ≤ σ) {p q:ℕ} (H:1 ≤ p) (G:p ≤ q) (hq:q<2*p)
  (wu:(p:ℝ) ≤ 2*t^2):
  ‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖ ≤ 
   max (max 45 (P:ℝ)) (Ù M):=by
 have t8:0<t:=by linarith
 have ug:0<Ñ t:=ϑ (by linarith)
 have am9:0 ≤ ρ/Ñ t:=by positivity
 have O:0<σ:=by linarith
 have U:(0:ℝ)<p:=by exact_mod_cast H
 have C:(1:ℝ) ≤ p:=by exact_mod_cast H
 have hw:(p:ℝ)^(-σ) ≤ (p:ℝ)^(ρ/Ñ t-1):=
  ĺ C (by linarith)
 have h45:(45:ℝ) ≤ max (max 45 (P:ℝ)) (Ù M):=
  (ğ _ _).trans (ğ _ _)
 have T:‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖ ≤ 
   (p:ℝ)^(ρ/Ñ t):=by
  have:=y5 O t H G (Kb:=p) (λ m B Q ↦ by
   refine (𝓤 (Icc p m) (λ n ↦ -Ý (t/(2*π)) n)).trans ?_
   rw[Ὤ]
   have:m+1-p ≤ p:=by omega
   exact_mod_cast this)
  refine this.trans ?_
  calc (p:ℝ)^(-σ)*p ≤ (p:ℝ)^(ρ/Ñ t-1)*p:=by gcongr
   _=(p:ℝ)^(ρ/Ñ t):=by
    rw[Real.rpow_sub_one U.ne']; field_simp
 rcases ų t p with abh | wz
 ·
  have J:(t^((5:ℕ)⁻¹:ℝ))^5=t:=ΰ t8.le (by norm_num)
  have vh:0<t^((5:ℕ)⁻¹:ℝ):=Ἆ t8 _
  have afh:4 ≤ t^((5:ℕ)⁻¹:ℝ):=by
   have:(4:ℝ)^5 ≤ (t^((5:ℕ)⁻¹:ℝ))^5:=by rw[J]; norm_num; linarith
   exact (ὄ (by norm_num) vh.le (by norm_num)).mp this
  have:=y5 O t H G
   (Kb:=å (2000*p*(t^((5:ℕ)⁻¹:ℝ))^2)) (λ m B Q ↦ by
    have e:∑ n∈Icc p m,æ (-Ý (t/(2*π)) n)=
      (Ø ℂ) (∑ n∈Icc p m,æ (Ý (t/(2*π)) n)):=by
     rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
    rw[e,Ἂ]
    apply 𝕵
    have hb:=ᾙ afh H B (by omega) (by
     rw[show (t^((5:ℕ)⁻¹:ℝ))^10=((t^((5:ℕ)⁻¹:ℝ))^5)^2 by ring,J]
     exact wu)
    rw[J] at hb
    exact hb)
  refine this.trans ((ą hw (ϒ _)).trans ?_)
  exact (aqu (by linarith) hθ abh).trans h45
 rcases Ῐ p P with W | V
 ·
  refine T.trans ?_
  have h1:(p:ℝ)^(ρ/Ñ t) ≤ (p:ℝ)^(1:ℝ):=
   ĺ C (by linarith)
  rw[Ϸ] at h1
  have Z:(p:ℝ) ≤ P:=by exact_mod_cast W.le
  exact h1.trans (Z.trans ((ļ _ _).trans (ğ _ _)))
 set j:=Ñ p/Ñ t with vu
 have X:Ñ p=j*ρ^(A+D+1):=by
  rw[hL,vu]; field_simp
 have ayx:ρ/Ñ t *Ñ p=ρ*j:=by rw[vu]; ring
 rcases Ῐ (ρ*j) M with v7 | hge
 ·
  refine T.trans ?_
  rw[ἂ U]
  refine (Ŏ.mpr ?_).trans (ļ _ _)
  rw[Ŵ,ayx]; exact v7.le
 ·
  have a5n:∀ m,p ≤ m → m ≤ q → ‖∑ n∈Icc p m,æ (-Ý (t/(2*π)) n)‖ ≤ 
    1+Ù (K/j^D)*(p:ℝ)^(1-c*j^A):=by
   intro m B Q
   rw[ ←  Finset.Ioc_insert_left B,έ (by simp)]
   refine (Ś _ _).trans (Ŝ (ϐ (Η _)) ?_)
   have e:∑ n∈Ioc p m,æ (-Ý (t/(2*π)) n)=
     ∑ n∈Ioc p m,(n:ℂ)^(-((t:ℂ)*I)):=
    û rfl (λ n hn ↦ (𝓸 (by simp at hn; omega) t).symm)
   rw[e]
   exact Y p m V H wz (by omega)
  have hKb:0 ≤ 1+Ù (K/j^D)*(p:ℝ)^(1-c*j^A):=by positivity
  refine (y5 O t H G a5n).trans
   ((ą hw hKb).trans ?_)
  have xm:=alw (D:=D) hA hc hK w6 hMc hMK s8 hge
  rw[ ←  X,hL] at xm
  have e3:(p:ℝ)^(ρ/Ñ t-1)*(p:ℝ)^(1-c*j^A)=
    Ù ((ρ/Ñ t-c*j^A)*Ñ p):=by
   rw[ ←  œ U,ἂ U]; congr 1; ring
  have h1:(p:ℝ)^(ρ/Ñ t-1) ≤ 1:=
   Ῡ C (by linarith)
  calc (p:ℝ)^(ρ/Ñ t-1)*(1+Ù (K/j^D)*(p:ℝ)^(1-c*j^A))
    = (p:ℝ)^(ρ/Ñ t-1)+Ù (K/j^D)*
        ((p:ℝ)^(ρ/Ñ t-1)*(p:ℝ)^(1-c*j^A)):=by ring
   _ = (p:ℝ)^(ρ/Ñ t-1)+
         Ù (K/j^D+(ρ/Ñ t-c*j^A)*Ñ p):=by
       rw[e3,Į]
   _ ≤ 1+Ù 0:=by
       gcongr
   _ ≤ max (max 45 (P:ℝ)) (Ù M):=by rw[Real.exp_zero]; linarith
lemma ah9 {A D:ℕ} (hA:1 ≤ A) {c K:ℝ} (T:0<c) (hK:0 ≤ K) {V:ℕ}
  {t:ℝ}
  (W:∀ N N':ℕ,V ≤ N → 1 ≤ N → (N:ℝ)<t → N' ≤ 2*N → 
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A))
  {M ρ σ:ℝ} (w6:1 ≤ M) (hMc:2 ≤ c*M) (Y:2*K ≤ c*M) (s8:4 ≤ ρ)
  (ht:1024 ≤ t) (hL:ρ^(A+D+1)=Ñ t) (hσ:1-ρ/Ñ t ≤ σ)
  (be1:σ ≤ 3):
  ‖Î ((σ:ℂ)+t *I)‖ ≤ 
   max (max 45 (V:ℝ)) (Ù M)*(4*Ñ t)+5:=by
 have z:0<t:=by linarith
 have ug:0<Ñ t:=ϑ (by linarith)
 have hθ:ρ/Ñ t ≤ 1/4:=by
  have Q:ρ ≤ ρ^(A+D):=le_self_pow₀ (by linarith) (by omega)
  have P:ρ^(A+D+1)=ρ^(A+D)*ρ:= Ὓ _ _
  rw[ĕ ug, ←  hL,P]; nlinarith
 set uh:=max (max 45 (V:ℝ)) (Ù M) with aa9
 have O:0 ≤ uh:=ī (by norm_num) ((ğ 45 (V:ℝ)).trans (ğ _ _))
 set N:ℕ:=⌈t^2⌉₊ with an5
 have X:t^2 ≤ N:=Ϡ _
 have hN2:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have ht2:(1:ℝ) ≤ t^2:=by nlinarith
 have B:0<N:=by
  have:(0:ℝ)<N:=by linarith
  exact_mod_cast this
 have j:(0:ℝ)<N:=by exact_mod_cast B
 have F:(1:ℝ) ≤ N:=by exact_mod_cast B
 set s:ℂ:=(σ:ℂ)+t *I with J
 have wm:s.re=σ:=by simp[J]
 have afi:s.im=t:=by simp[J]
 have bc9:3/4 ≤ σ:=by linarith
 have hsU:s∈ἓ:=⟨by rw[wm]; linarith,by rw[afi]; linarith⟩
 rw[𝓡 hsU B]
 have G:∑ k∈Ó N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[ ←  Ὡ,ᾅ,
   show N+1-1=N by omega]
  refine û rfl (λ k _ ↦ ?_)
  push_cast; ring_nf
 have u5:‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖ ≤ uh*(Ī 2 N+1):=by
  rw[G]
  refine ai5 _ N O (λ p q hp H hq hqN ↦ ?_)
  have hpN:(p:ℝ) ≤ N:=by exact_mod_cast (H.trans hqN)
  exact ar9 hA T hK W w6 hMc Y (by linarith) ht hL (by linarith) hσ hp H hq
   (by linarith)
 have a0g:6 ≤ Ñ t:=by
  have Q:Ù 6 ≤ 1024:=by
   have:=ὣ
   have e:Ù 6=Ù 1^6:=by rw[ ←  Ο]; norm_num
   rw[e]
   calc Ù 1^6 ≤ (2.7182818286:ℝ)^6:=by gcongr
    _ ≤ 1024:=by norm_num
  rw[Ὣ z]; linarith
 have aay:(2:ℝ)/3<Ñ 2:=by
  have:=ὠ; linarith
 have a0h:(Ī 2 N:ℝ)*Ñ 2 ≤ Ñ 2+2*Ñ t:=by
  have hp:2^Ī 2 N ≤ N:=n6 2 B.ne'
  have x6:((2:ℝ)^Ī 2 N) ≤ N:=by exact_mod_cast hp
  have:=ĥ (by positivity) x6
  rw[ń] at this
  have Z:(N:ℝ) ≤ 2*t^2:=by nlinarith
  have:=this.trans (ĥ j Z)
  rw[Ļ (by norm_num) (by positivity),ń] at this
  push_cast at this; linarith
 have ap3:(Ī 2 N:ℝ)+1 ≤ 4*Ñ t:=by
  have h0:(0:ℝ) ≤ Ī 2 N:=by positivity
  have:(Ī 2 N:ℝ) ≤ 1+3*Ñ t:=by
   by_contra T
   push Not at T
   have:(1+3*Ñ t)*Ñ 2<(Ī 2 N:ℝ)*Ñ 2:=
    sh T (by linarith)
   nlinarith
  linarith
 have ahv:t ≤ å N:=by
  have:å (t^2) ≤ å N:=ϝ X
  rwa[ϰ z.le] at this
 have yh:‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 1:=by
  rw[ź,ó B]
  have tu:(1-s).re=1-σ:=by simp[J]
  rw[tu]
  have um:t ≤ ‖s-1‖:=by
   have:=ň (s-1)
   have e:(s-1).im=t:=by simp[J]
   rw[e,Ċ z] at this; exact this
  have Q:(N:ℝ)^(1-σ) ≤ (N:ℝ)^((3:ℕ)⁻¹:ℝ):=
   ĺ F (by norm_num; linarith)
  have P:(N:ℝ)^((3:ℕ)⁻¹:ℝ) ≤ (t^3)^((3:ℕ)⁻¹:ℝ):=
   ϲ j.le (by nlinarith) (by norm_num)
  rw[Real.pow_rpow_inv_natCast z.le (by norm_num)] at P
  rw[ĕ (by linarith)]; linarith
 have a0f:‖s*∑' k,Ŀ s (k+N)‖ ≤ 4:=by
  refine (𝓪 (by rw[wm]; linarith) B).trans ?_
  rw[wm]
  have hsn:‖s‖ ≤ 2*t:=by
   rw[J]
   refine (Ś _ _).trans ?_
   rw[ĉ,ᾱ,ĝ,Ĺ,Ĺ,
    Ě,Ě,Ċ z,Ċ (by linarith:0<σ)]
   linarith
  have hNi:(N:ℝ)^(-σ) ≤ 1/t:=by
   have Q:(N:ℝ)^(-σ) ≤ (N:ℝ)^(-(1/2:ℝ)):=
    ĺ F (by linarith)
   have P:(N:ℝ)^(-(1/2:ℝ)) ≤ 1/t:=by
    rw[Ἶ j.le, ←  Ἵ, ←  ώ]
    exact Ἴ z ahv
   exact Q.trans P
  calc ‖s‖*((N:ℝ)^(-σ)/σ) ≤ (2*t)*((1/t)/(3/4)):=by gcongr
   _=8/3:=by field_simp; ring
   _ ≤ 4:=by norm_num
 calc ‖∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,Ŀ s (k+N)‖
    ≤  ‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,Ŀ s (k+N)‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ uh*(Ī 2 N+1)+1+4:=by gcongr
  _ ≤ uh*(4*Ñ t)+5:=by
      have:=î ap3 O
      linarith
lemma asa {A D:ℕ} (hA:1 ≤ A) (h:𝖜 A D):
  ∃ α<1,∃ B J,Ç.ᾶ α B J:=by
 obtain ⟨c,F,K',w2,J,Q⟩:=h
 set K:=max K' 0 with as7
 have hK:0 ≤ K:=ļ _ _
 set M:=max (max 1 (2/c)) (2*K/c) with af1
 have w6:1 ≤ M:=(ğ _ _).trans (ğ _ _)
 have hMc:2 ≤ c*M:=by
  have:2/c ≤ M:=(ļ _ _).trans (ğ _ _)
  have:=î this F.le
  rwa[qa _ F.ne'] at this
 have X:2*K ≤ c*M:=by
  have:2*K/c ≤ M:=ļ _ _
  have:=î this F.le
  rwa[qa _ F.ne'] at this
 set uh:=max (max 45 (w2:ℝ)) (Ù M) with aa9
 set E:ℕ:=A+D+1 with hE
 have hE0:(0:ℝ)<(E:ℝ):=by positivity
 set U:=max (max J 1024) (Ù (max ((4:ℝ)^E) (4*uh+5))) with bda
 refine ⟨1 - 1 / (E : ℝ), by have:0<1/(E:ℝ):=by positivity
                             linarith,2,U, ?_⟩
 intro s V tu arh
 set t:=|s.im| with z
 have af6:J ≤ t:=((ğ _ _).trans (ğ _ _)).trans V
 have ht:1024 ≤ t:=((ļ _ _).trans (ğ _ _)).trans V
 have t8:0<t:=by linarith
 have G:max ((4:ℝ)^E) (4*uh+5) ≤ Ñ t:=by
  rw[Ὣ t8]; exact (ļ _ _).trans V
 have hL4:(4:ℝ)^E ≤ Ñ t:=(ğ _ _).trans G
 have hLK:4*uh+5 ≤ Ñ t:=(ļ _ _).trans G
 have H:0<Ñ t:=ϑ (by linarith)
 set ρ:=Ñ t^((E:ℝ)⁻¹) with ba9
 have yw:0 ≤ ρ:=Ἀ H.le _
 have hL:ρ^E=Ñ t:=ΰ H.le (by omega)
 have a5p:4 ≤ ρ:=by
  have:(4:ℝ)^E ≤ ρ^E:=by rw[hL]; exact hL4
  exact (ὄ (by norm_num) yw (by omega)).mp this
 have hθ:Ñ t^(-(1-1/(E:ℝ)))=ρ/Ñ t:=by
  rw[show -(1-1/(E:ℝ))=(E:ℝ)⁻¹-1 by ring,rg H,Ϸ]
 rw[hθ] at tu
 have P:∀ N O:ℕ,w2 ≤ N → 1 ≤ N → (N:ℝ)<t → O ≤ 2*N → 
   ‖∑ n∈Ioc N O,(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 
    Ù (K/(Ñ N/Ñ t)^D)*
     (N:ℝ)^(1-c*(Ñ N/Ñ t)^A):=by
  intro N O h1 h1' h2 h3
  refine (Q t af6 N O h1 h2 h3).trans ?_
  have T:(1:ℝ) ≤ N:=by exact_mod_cast h1'
  have hy:0 ≤ (Ñ N/Ñ t)^D:=
   ἶ (Ū (ĵ T) H.le) D
  have:K'/(Ñ N/Ñ t)^D ≤ K/(Ñ N/Ñ t)^D:=
   ř (ğ _ _) hy
  exact ą (Ŏ.mpr this) (by positivity)
 have ñ:=ah9 (D:=D) hA F hK P w6 hMc X a5p ht hL tu arh
 have Y:‖Î s‖=‖Î ((s.re:ℂ)+t *I)‖:=by
  rcases ų 0 s.im with W | W
  ·rw[z,ġ W,Complex.re_add_im]
  ·have e:(s.re:ℂ)+t *I=(Ø ℂ) s:=by
    apply Ὥ <;> simp[z,Ϟ W]
   rw[e,riemannZeta_conj,Ἂ]
 rw[Y,Real.rpow_two]
 refine ñ.trans ?_
 have ak5:0 ≤ uh:=ī (by norm_num) ((ğ 45 (w2:ℝ)).trans (ğ _ _))
 nlinarith
lemma aqw {A D:ℕ} (b:1 ≤ A) (h:𝖜 A D):Ç.Ų:=
 Ç.apt (asa b h)
lemma aft {A D:ℕ} (b:1 ≤ A) (h:𝖜 A D):È.Ų:=
 (show Ç.Ų↔È.Ų from Iff.rfl).mp (aqw b h)
end Ë
end
section
namespace Ì
open Finset Ä
noncomputable def ő (x:ℝ):ℝ:=|x-round x|
lemma 𝖐 (x:ℝ):0 ≤ ő x:=Ŕ _
lemma 𝓥 (x:ℝ):ő x ≤ 1/2:=abs_sub_round x
noncomputable def ĭ (H θ:ℝ):ℝ:=
 if ő θ=0 then 2*H else min (2*H) (1/(2*ő θ))
lemma 𝓮 (H θ:ℝ):ĭ H θ ≤ 2*H:=by
 unfold ĭ
 split_ifs
 ·exact ì
 ·exact min_le_left _ _
lemma aqx {H θ:ℝ} (h:0<ő θ):ĭ H θ ≤ 1/(2*ő θ):=by
 unfold ĭ
 rw[ã h.ne']
 exact min_le_right _ _
lemma ὐ {H:ℝ} (g:0 ≤ H) (θ:ℝ):0 ≤ ĭ H θ:=by
 unfold ĭ
 split_ifs
 ·linarith
 ·exact le_min (by linarith) (by have:=𝖐 θ; positivity)
lemma ag4 (S:Finset ℤ) (D:ℝ) (J:∀ g∈S,∀ g'∈S,|((g-g':ℤ):ℝ)| ≤ D):
  S.card ≤ ⌊D⌋₊+1:=by
 classical
 rcases S.eq_empty_or_nonempty with rfl | B
 ·simp
 set g₀:=S.min' B with hg₀
 have H:𝔦 (λ g:ℤ ↦ (g-g₀).toNat) S (Ó (⌊D⌋₊+1)):=by
  intro g z
  rw[ŉ] at z
  rw[ŉ,ŏ]
  have L:g₀ ≤ g:=S.min'_le g z
  have E:=J g z g₀ (S.min'_mem B)
  have M:((g-g₀).toNat:ℝ) ≤ D:=by
   have e:(((g-g₀).toNat:ℕ):ℤ)=g-g₀:=ll (by omega)
   have K:(((g-g₀).toNat:ℕ):ℝ)=((g-g₀:ℤ):ℝ):=by exact_mod_cast e
   rw[K]
   exact ī (ὡ _) E
  have G:=rv M
  exact o3 G
 have k:ᾪ (λ g:ℤ ↦ (g-g₀).toNat) S:=by
  intro a A b C u
  rw[ŉ] at A C
  have L:g₀ ≤ a:=S.min'_le a A
  have E:g₀ ≤ b:=S.min'_le b C
  simp only at u
  omega
 have:=Ἕ _ H k
 rwa[Ἥ] at this
lemma ak6 (x:ℝ):|((round x:ℤ):ℝ)| ≤ |x|+1/2:=by
 have h:=abs_sub_round x
 have:=ἕ (round x:ℝ) x
 rw[ὂ] at h
 linarith
lemma afu (α:ℝ) (hα:α≠0) (H:ℕ) (a b:ℝ) (hab:a ≤ b):
  (((Ioo (-(H:ℤ)) H).filter λ g:ℤ ↦ a ≤ ő (α*g)∧ő (α*g)<b).card:ℝ) ≤ 
   4*(H*|α|+3)*((b-a)/|α|+1):=by
 classical
 have S:0< |α|:=ῥ.mpr hα
 set W:=(Ioo (-(H:ℤ)) H).filter λ g:ℤ ↦ a ≤ ő (α*g)∧ő (α*g)<b with Z
 set f:ℤ → ℤ × Bool:=λ g ↦ (round (α*g),decide (0 ≤ α*g-round (α*g))) with X
 set R:ℤ:=⌈(H:ℝ)*|α|⌉+1 with U
 have yu:∀ c∈W.image f,(W.filter λ g ↦ f g=c).card ≤ ⌊(b-a)/|α|⌋₊+1:=by
  intro c _
  apply ag4
  intro g D C z
  rw[ú,Z,ú] at D z
  have L:f g=f C:=D.2.trans z.2.symm
  simp only[X,ὰ,decide_eq_decide] at L
  obtain ⟨O,V⟩:=L
  have A:=D.1.2.1
  have j:=D.1.2.2
  have E:=z.1.2.1
  have G:=z.1.2.2
  simp only[ő] at A j E G
  have yc:|α*g-α*C| ≤ b-a:=by
   rw[O] at A j
   by_cases M:0 ≤ α*g-round (α*C)
   ·have J:0 ≤ α*C-round (α*C):=by
     have:=V.mp (by rw[O] at *; exact M)
     exact this
    rw[ġ M] at A j
    rw[ġ J] at E G
    rw[ö]; constructor <;> linarith
   ·push Not at M
    have J:α*C-round (α*C)<0:=by
     by_contra K
     push Not at K
     apply absurd (V.mpr K)
     rw[O]
     linarith
    rw[Ϟ M] at A j
    rw[Ϟ J] at E G
    rw[ö]; constructor <;> linarith
  have:|α| *|((g-C:ℤ):ℝ)| ≤ b-a:=by
   rw[ ←  Ἦ]; push_cast; rw[mul_sub]; exact yc
  rw[Ĥ S]
  linarith
 have Q:W.image f ⊆ (Icc (-R) R) ×ˢ (univ:Finset Bool):=by
  intro c K
  rw[Ŧ] at K
  obtain ⟨g,D,rfl⟩:=K
  rw[Z,ú,ᾳ] at D
  simp only[X]
  rw[Ň,ē]
  refine ⟨?_,𝔭 _⟩
  have P:=ak6 (α*g)
  have h2:|α*(g:ℝ)| ≤ |α| *H:=by
   rw[Ἦ]
   apply î _ (Ŕ _)
   rw[ö]
   constructor
   ·have:(-(H:ℤ):ℝ)<g:=by exact_mod_cast D.1.1
    push_cast at this; linarith
   ·have:(g:ℝ)<(H:ℤ):=by exact_mod_cast D.1.2
    push_cast at this; linarith
  have h3:(H:ℝ)*|α| ≤ ⌈(H:ℝ)*|α|⌉:=Int.le_ceil _
  have Y:|((round (α*g):ℤ):ℝ)|<(R:ℝ):=by
   rw[U]; push_cast; linarith
  have h5:|round (α*g)|<R:=by exact_mod_cast Y
  rw[Ϙ] at h5
  constructor <;> omega
 have T:((W.image f).card:ℝ) ≤ 2*(2*((H:ℝ)*|α|)+5):=by
  have P:=Ž Q
  rw[ᾫ,ᾴ,ύ,Fintype.card_bool] at P
  have h2:((R+1- -R).toNat:ℝ) ≤ 2*((H:ℝ)*|α|)+5:=by
   have h3:(0:ℤ) ≤ R+1- -R:=by
    have:(0:ℤ) ≤ ⌈(H:ℝ)*|α|⌉:=Int.ceil_nonneg (by positivity)
    omega
   have e:(((R+1- -R).toNat:ℕ):ℤ)=R+1- -R:=ll h3
   have e':(((R+1- -R).toNat:ℕ):ℝ)=((R+1- -R:ℤ):ℝ):=by exact_mod_cast e
   rw[e',U]
   push_cast
   have:=Int.ceil_lt_add_one ((H:ℝ)*|α|)
   linarith
  have Y:((W.image f).card:ℝ) ≤ ((R+1- -R).toNat:ℝ)*2:=by exact_mod_cast P
  linarith
 have u5:=ᾭ W _ yu
 have hfl:((⌊(b-a)/|α|⌋₊:ℕ):ℝ) ≤ (b-a)/|α|:=
  ὦ (Ū (by linarith) S.le)
 calc (W.card:ℝ) ≤ ((⌊(b-a)/|α|⌋₊+1:ℕ):ℝ)*((W.image f).card:ℝ):=by
       exact_mod_cast u5
  _ ≤ ((b-a)/|α|+1)*(2*(2*((H:ℝ)*|α|)+5)):=by
      apply Ď _ T (Ĝ _) (by positivity)
      push_cast; linarith
  _ ≤ 4*(H*|α|+3)*((b-a)/|α|+1):=by
      have:0 ≤ (b-a)/|α|+1:=by
       have:=Ū (show 0 ≤ b-a by linarith) S.le
       linarith
      nlinarith
lemma aqy (α:ℝ) (E:α≠0) (hα:|α| ≤ 1/2) (H:ℕ) (hH:1 ≤ H*|α|):
    ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ 100*(H:ℝ)^2*|α| *(1+Ñ (1/|α|)):=by
  classical
  have C:0< |α|:=ῥ.mpr E
  have hH0:(0:ℝ) ≤ H:=Ĝ _
  set G:=Ioo (-(H:ℤ)) H with hG
  set A:=⌊1/(2*|α|)⌋₊ with L
  set ι:ℤ → ℕ:=λ g ↦ ⌊ő (α*g)/|α|⌋₊ with hι
  have Z:∀ g∈G,ι g∈Ó (A+1):=by
    intro g _
    rw[ŏ,𝔴]
    apply Nat.floor_le_floor
    rw[ħ C (by positivity)]
    have:=𝓥 (α*g)
    nlinarith
  rw[ ←  ὢ Z]
  have M:∀ i:ℕ,(((G.filter λ g ↦ ι g=i).card:ℝ)) ≤ 8*(H*|α|+3):=by
    intro i
    have W:G.filter (λ g ↦ ι g=i) ⊆ G.filter λ g:ℤ ↦ 
        (i:ℝ)*|α| ≤ ő (α*g)∧ő (α*g)<((i:ℝ)+1)*|α|:=by
      intro g D
      rw[ú] at D ⊢
      refine ⟨D.1, ?_⟩
      have B:0 ≤ ő (α*g)/|α|:=Ū (𝖐 _) C.le
      have J:=(Nat.floor_eq_iff B).mp D.2
      rw[Ĥ C,div_lt_iff₀ C] at *
      exact ⟨J.1,J.2⟩
    have h:=afu α E H ((i:ℝ)*|α|) (((i:ℝ)+1)*|α|) (by nlinarith)
    have e:(((i:ℝ)+1)*|α|-(i:ℝ)*|α|)/|α|+1=2:=by field_simp; ring
    rw[e] at h
    calc (((G.filter λ g ↦ ι g=i).card:ℝ)) ≤ ((G.filter λ g:ℤ ↦ 
          (i:ℝ)*|α| ≤ ő (α*g)∧ő (α*g)<((i:ℝ)+1)*|α|).card:ℝ):=by
          exact_mod_cast Ž W
      _ ≤ 4*(H*|α|+3)*2:=h
      _=8*(H*|α|+3):=by ring
  have T:∀ i∈Ó (A+1),∑ g∈G.filter (λ g ↦ ι g=i),ĭ H (α*g) ≤ 
      8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
    intro i _
    have X:∀ g∈G.filter (λ g ↦ ι g=i),
        ĭ H (α*g) ≤ (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      intro g D
      split_ifs with S
      · exact 𝓮 _ _
      · rw[ú] at D
        have B:0 ≤ ő (α*g)/|α|:=Ū (𝖐 _) C.le
        have J:=(Nat.floor_eq_iff B).mp D.2
        have hi:(1:ℝ) ≤ i:=by exact_mod_cast Ὺ.mpr S
        have h2:(i:ℝ)*|α| ≤ ő (α*g):=by
          have:=J.1; rwa[Ĥ C] at this
        have h3:0<ő (α*g):=ἰ (by positivity) h2
        refine (aqx h3).trans ?_
        rw[ħ (by positivity) (by positivity)]
        nlinarith
    have P:0 ≤ (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      split_ifs <;> positivity
    calc ∑ g∈G.filter (λ g ↦ ι g=i),ĭ H (α*g)
         ≤  ∑ _g∈G.filter (λ g ↦ ι g=i),(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          đ X
      _ = ((G.filter λ g ↦ ι g=i).card:ℝ)*
            (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
          rw[ķ,Ł]
      _ ≤ 8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          ą (M i) P
  refine (đ T).trans ?_
  rw[ ←  Ħ,fq]
  simp only[Nat.succ_ne_zero,if_false,if_true]
  have Q:∑ i∈Ó A,1/(2*((i+1:ℕ):ℝ)*|α|)=
      (č A:ℝ)/(2*|α|):=by
    rw[č,Rat.cast_sum,ϸ]
    apply û rfl
    intro i _
    push_cast
    field_simp
  rw[Q]
  have Y:0 ≤ Ñ (1/|α|):=ĵ (by rw[Ĥ C]; linarith)
  have bdb:Ñ A ≤ Ñ (1/|α|):=by
    rcases ό A with B | B
    · rw[B,mw,Real.log_zero]; exact Y
    · apply ĥ (by exact_mod_cast B)
      have:=ὦ (show 0 ≤ 1/(2*|α|) by positivity)
      rw[ ←  L] at this
      calc (A:ℝ) ≤ 1/(2*|α|):=this
        _ ≤ 1/|α|:=by
          apply Ş (by norm_num) C (by linarith)
  have hh:=nb A
  have F:1/(2*|α|) ≤ (H:ℝ)/2:=by
    rw[ħ (by positivity) (by norm_num)]; nlinarith
  have O:0 ≤ (č A:ℝ):=by
    rw[č]; push_cast; positivity
  have U:(č A:ℝ)/(2*|α|) ≤ ((H:ℝ)/2)*(1+Ñ (1/|α|)):=by
    rw[ᾮ,Ŵ]
    apply Ď F (by linarith) O (by positivity)
  have V:(H:ℝ)*|α|+3 ≤ 4*((H:ℝ)*|α|):=by linarith
  calc 8*((H:ℝ)*|α|+3)*((č A:ℝ)/(2*|α|)+2*(H:ℝ))
       ≤  8*(4*((H:ℝ)*|α|))*(((H:ℝ)/2)*(1+Ñ (1/|α|))+2*(H:ℝ)):=by
        have B:0 ≤ (č A:ℝ)/(2*|α|)+2*(H:ℝ):=by positivity
        apply Ď (by linarith) (by linarith) B (by positivity)
    _=16*(H:ℝ)^2
 * |α| *(1+Ñ (1/|α|))+64*(H:ℝ)^2*|α|:=by ring
    _ ≤ 100*(H:ℝ)^2*|α| *(1+Ñ (1/|α|)):=by
        have:0 ≤ (H:ℝ)^2*|α|:=by positivity
        nlinarith
open É (æ Ř Η Θ Ὂ)
lemma auv:æ 0=1:=by simpa using Ὂ 0
lemma 𝔁 {ι:Type*} (t:Finset ι) (f:ι → ℝ):æ (∑ i∈t,f i)=∏ i∈t,æ (f i):=by
 classical
 refine n7 t ?_ ?_
 ·simp[auv]
 ·intro i t d g
  rw[έ d,os d,Ř,g]
lemma aox (θ:ℝ) (n:ℕ):æ (n*θ)=æ θ^n:=by
 unfold æ
 rw[ ←  n9]
 congr 1
 push_cast
 ring
lemma Ὼ (H:ℕ):(Ioo (-(H:ℤ)) H).card=2*H-1:=by
 rw[Int.card_Ioo]; omega
lemma aoy (H:ℕ) (f:ℤ → ℂ):
  ∑ g∈Ioo (-(H:ℤ)) H,f g=∑ j∈Ó (2*H-1),f ((j:ℤ)-(H-1)):=by
 symm
 apply Finset.sum_bij' (λ (j:ℕ) _ ↦ (j:ℤ)-(H-1)) (λ (g:ℤ) _ ↦ (g+(H-1)).toNat)
 ·intro j d; rw[ŏ] at d; rw[ᾳ]; omega
 ·intro g c; rw[ᾳ] at c; rw[ŏ]; omega
 ·intro j _; omega
 ·intro g c; rw[ᾳ] at c; omega
 ·intro j _; rfl
lemma ak8 (θ:ℝ):4*ő θ ≤ ‖æ θ-1‖:=by
 set x:=θ-round θ with B
 have A:æ θ=æ x:=by
  rw[B,ro,Ř,
   show -((round θ:ℤ):ℝ)=((-round θ:ℤ):ℝ) by push_cast; ring,Ὂ,ĝ]
 have q:‖æ x-1‖=2*|ľ (Ē*x)|:=by
  unfold æ
  rw[Ŵ,Complex.norm_exp_I_mul_ofReal_sub_one,Ě,Ἦ,ἆ,
   show 2*Ē*x/2=Ē*x by ring]
 have J:|x| ≤ 1/2:=𝓥 θ
 have F:2*|x| ≤ |ľ (Ē*x)|:=by
  have H:0 ≤ Ē*|x|:=by positivity
  have G:Ē*|x| ≤ Ē/2:=by nlinarith[Ŗ]
  have j:=Real.mul_le_sin H G
  have E:2/Ē*(Ē*|x|)=2*|x|:=by field_simp
  rw[E] at j
  rcases ų 0 x with D | D
  ·rw[ġ D] at j ⊢
   rw[ġ (by linarith)]
   exact j
  ·rw[Ϟ D] at j ⊢
   have e:ľ (Ē*x)=-ľ (Ē*-x):=by
    rw[mul_neg,Real.sin_neg,neg_neg]
   rw[e,ſ,ġ (by linarith)]
   exact j
 have:ő θ=|x|:=rfl
 rw[A,q,this]
 linarith
lemma ak9 (H:ℕ) (θ:ℝ):‖∑ g∈Ioo (-(H:ℤ)) H,æ (θ*g)‖ ≤ ĭ H θ:=by
 have z:‖∑ g∈Ioo (-(H:ℤ)) H,æ (θ*g)‖ ≤ 2*H:=by
  refine (ŀ _ _).trans ?_
  simp only[Η,ķ,Ł,ĝ]
  rw[Ὼ]
  have:((2*H-1:ℕ):ℝ) ≤ 2*H:=by
   have:2*H-1 ≤ 2*H:=Nat.sub_le _ _
   exact_mod_cast this
  exact this
 unfold ĭ
 split_ifs with E
 ·exact z
 ·refine le_min z ?_
  have hν:0<ő θ:=lt_of_le_of_ne (𝖐 θ) (ᾆ E)
  rw[aoy H]
  have A:∀ j:ℕ,æ (θ*(((j:ℤ)-(H-1):ℤ):ℝ))=
    æ (θ*(-(H:ℝ)+1))*æ θ^j:=by
   intro j
   rw[ ←  aox, ←  Ř]
   congr 1
   push_cast
   ring
  simp_rw[A]
  rw[ ←  Ħ,ĉ,Η,Œ]
  have ñ:=ak8 θ
  have B:æ θ≠1:=by
   intro h; rw[h,Α,Ἇ] at ñ; linarith
  rw[geom_sum_eq B,ź]
  have C:‖æ θ^(2*H-1)-1‖ ≤ 2:=by
   refine (Ũ _ _).trans ?_
   rw[ἲ,Η,ᾞ,Č]
   norm_num
  have D:0<‖æ θ-1‖:=by linarith
  rw[ħ D (by positivity)]
  nlinarith
def Š {k:ℕ} (θ:Fin k → ℝ) (v:Fin k → ℤ):ℝ:=∑ j,θ j*(v j:ℝ)
lemma ay1 {k:ℕ} {ι:Type*} (θ:Fin k → ℝ) (t:Finset ι) (v:ι → Fin k → ℤ):
  Š θ (∑ i∈t,v i)=∑ i∈t,Š θ (v i):=by
 unfold Š
 simp only[pz,Int.cast_sum,Ħ]
 rw[ϱ]
lemma ay2 {k:ℕ} (θ:Fin k → ℝ) (a b:Fin k → ℤ):Š θ (a-b)=Š θ a-Š θ b:=by
 unfold Š
 simp only[rt,Int.cast_sub,mul_sub,Ἡ]
noncomputable def W (k:ℕ) (X:Finset ℤ) (θ:Fin k → ℝ):ℂ:=∑ y∈X,æ (Š θ (Ŋ k y))
lemma a1j (k s:ℕ) (X:Finset ℤ) (θ:Fin k → ℝ):
  W k X θ^s=∑ x∈ï s X,æ (Š θ (Ú k s x)):=by
 simp_rw[𝔡,ay1,𝔁]
 rw[W, ←  Fin.prod_const,Ῠ]
def Ţ (k s:ℕ) (q:(Fin s → ℤ) × (Fin s → ℤ)):Fin k → ℤ:=Ú k s q.1-Ú k s q.2
lemma 𝓔 (k s:ℕ) (X:Finset ℤ) (θ:Fin k → ℝ):
  ((‖W k X θ‖^(2*s):ℝ):ℂ)=∑ q∈ï s X ×ˢ ï s X,æ (Š θ (Ţ k s q)):=by
 have d:((‖W k X θ‖^(2*s):ℝ):ℂ)=W k X θ^s*(Ø ℂ) (W k X θ^s):=by
  rw[ῦ,ἲ]
  push_cast
  ring
 rw[d,a1j,Ἔ,ὕ,ἦ]
 apply û rfl
 intro x _
 apply û rfl
 intro z _
 rw[ ←  Θ, ←  Ř,Ţ,ay2]
 ring_nf
noncomputable def ϔ (k s:ℕ) (X:Finset ℤ) (h:Fin k → ℤ):ℕ:=
 ((ï s X ×ˢ ï s X).filter λ q ↦ Ţ k s q=h).card
lemma ᾊ {M:Type*} [AddCommMonoid M] [Module ℕ M] (k s:ℕ) (X:Finset ℤ)
  (f:(Fin k → ℤ) → M):
  ∑ q∈ï s X ×ˢ ï s X,f (Ţ k s q)=
   ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),ϔ k s X h•f h:=by
 classical
 rw[ ←  ὢ (g:=Ţ k s)
  (t:=(ï s X ×ˢ ï s X).image (Ţ k s)) (λ q j ↦ ὃ _ j)]
 apply û rfl
 intro h _
 rw[û rfl (g:=λ _ ↦ f h) (λ q j ↦ by rw[(ú.mp j).2]),
  ķ,ϔ]
lemma 𝔟 (k s:ℕ) (X:Finset ℤ) (h:Fin k → ℤ):ϔ k s X h ≤ J k s X:=
 x5 k s X h
def Ρ {k:ℕ} (α:Fin k → ℝ) (h:Fin k → ℤ):Fin k → ℝ:=λ j ↦ α j*h j
lemma ala (k s:ℕ) (X:Finset ℤ) (α:Fin k → ℝ):
  ∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s) ≤ 
   ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℝ)*‖W k X (Ρ α h)‖:=by
 have z:∀ (m:ℤ) (h:Fin k → ℤ),
   Š (λ j ↦ α j*(m:ℝ)^(j.val+1)) h=Š (Ρ α h) (Ŋ k m):=by
  intro m h
  unfold Š Ρ Ŋ
  apply û rfl
  intro j _
  push_cast
  ring
 have A:((∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s):ℝ):ℂ)=
   ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℂ)*W k X (Ρ α h):=by
  push_cast
  simp_rw[ ←  Complex.ofReal_pow,𝓔]
  rw[ϱ]
  simp_rw[z]
  have:=ᾊ k s X (λ h ↦ ∑ m∈X,æ (Š (Ρ α h) (Ŋ k m)))
  rw[this]
  apply û rfl
  intro h _
  rw[Ł,W]
 have q:∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s)=
   ‖∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℂ)*W k X (Ρ α h)‖:=by
  rw[ ←  A,Ĺ,Ě,ġ (by positivity)]
 rw[q]
 refine (ŀ _ _).trans (ϐ ?_)
 apply û rfl
 intro h _
 rw[ĉ,ὴ]
lemma aoz (k s:ℕ) (X:Finset ℤ) (α:Fin k → ℝ) (A:Fin k → ℕ)
  (L:∀ q∈ï s X ×ˢ ï s X,∀ j,|Ţ k s q j|<A j):
  ∑ h∈ϻ (λ j ↦ Ioo (-(A j:ℤ)) (A j)),‖W k X (Ρ α h)‖^(2*s) ≤ 
   (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
 classical
 set D:=ϻ (λ j ↦ Ioo (-(A j:ℤ)) (A j)) with K
 have O:((∑ h∈D,‖W k X (Ρ α h)‖^(2*s):ℝ):ℂ)=
   ∑ q∈ï s X ×ˢ ï s X,∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),
    æ ((α j*(Ţ k s q j:ℝ))*g):=by
  push_cast
  simp_rw[ ←  Complex.ofReal_pow,𝓔]
  rw[ϱ]
  apply û rfl
  intro q _
  rw[Ῠ]
  apply û rfl
  intro h _
  unfold Š Ρ
  rw[𝔁]
  apply o6 rfl
  intro j _
  congr 1
  ring
 have G:∑ h∈D,‖W k X (Ρ α h)‖^(2*s) ≤ 
   ∑ q∈ï s X ×ˢ ï s X,∏ j,ĭ (A j) (α j*(Ţ k s q j:ℝ)):=by
  have Q:∑ h∈D,‖W k X (Ρ α h)‖^(2*s)=
    ‖((∑ h∈D,‖W k X (Ρ α h)‖^(2*s):ℝ):ℂ)‖:=by
   rw[Ĺ,Ě,ġ (by positivity)]
  rw[Q,O]
  refine (ŀ _ _).trans (đ λ q _ ↦ ?_)
  rw[ra]
  apply 𝕳 (λ j _ ↦ ċ _)
  intro j _
  exact ak9 (A j) _
 refine G.trans ?_
 have E:∀ (j:Fin k) (g:ℤ),0 ≤ ĭ (A j) (α j*g):=
  λ j g ↦ ὐ (Ĝ _) _
 rw[ᾊ (M:=ℝ) k s X (λ h ↦ ∏ j,ĭ (A j) (α j*(h j:ℝ)))]
 calc ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),ϔ k s X h•∏ j,ĭ (A j) (α j*(h j:ℝ))
    ≤  ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(J k s X:ℝ)*∏ j,ĭ (A j) (α j*(h j:ℝ)):=by
       apply đ
       intro h _
       rw[Ł]
       apply ą _ (𝕯 λ j _ ↦ E j _)
       exact_mod_cast 𝔟 k s X h
  _ ≤ ∑ h∈D,(J k s X:ℝ)*∏ j,ĭ (A j) (α j*(h j:ℝ)):=by
      apply Ŷ
      ·intro h N
       rw[Ŧ] at N
       obtain ⟨q,P,rfl⟩:=N
       rw[K,ὲ]
       intro j
       have:=L q P j
       rw[Ϙ] at this
       rw[ᾳ]
       exact this
      ·intro h _ _
       exact Ģ (Ĝ _) (𝕯 λ j _ ↦ E j _)
  _ = (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
      rw[ ←  Ħ,Ῠ]
lemma ase {ι:Type*} (t:Finset ι) (w a:ι → ℝ) (E:∀ i∈t,0 ≤ w i)
  (H:∀ i∈t,0 ≤ a i) (s:ℕ) (P:1 ≤ s):
  (∑ i∈t,w i*a i)^(2*s) ≤ 
   (∑ i∈t,w i)^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
 set k:=∑ i∈t,w i with K
 have A:0 ≤ k:=ŧ E
 rcases A.eq_or_lt with L | D
 ·have ñ:∀ i∈t,w i=0:=(Finset.sum_eq_zero_iff_of_nonneg E).mp L.symm
  have:∑ i∈t,w i*a i=0:=Finset.sum_eq_zero λ i B ↦ by rw[ñ i B,þ]
  rw[this,zero_pow (by omega)]
  apply Ģ (Ģ (ἶ A _) (ŧ λ i _ ↦ ĩ _))
  exact ŧ λ i B ↦ ἶ (H i B) _
 have C:=Real.pow_arith_mean_le_arith_mean_pow t (λ i ↦ w i/k) a
  (λ i B ↦ Ū (E i B) A) (by rw[ ←  ϸ,div_self D.ne'])
  H s
 have M:∑ i∈t,w i/k *a i=(∑ i∈t,w i*a i)/k:=by
  rw[ϸ]; apply û rfl; intro i _; ring
 have N:∑ i∈t,w i/k *a i^s=(∑ i∈t,w i*a i^s)/k:=by
  rw[ϸ]; apply û rfl; intro i _; ring
 rw[M,N,ἀ,ħ (Ķ D _) D] at C
 have O:(∑ i∈t,w i*a i)^s ≤ k^(s-1)*∑ i∈t,w i*a i^s:=by
  have e:k^s=k^(s-1)*k:=by rw[ ←  Ὓ]; congr 1; omega
  rw[e] at C
  nlinarith[Ķ D (s-1)]
 have G:0 ≤ ∑ i∈t,w i*a i:=ŧ λ i B ↦ Ģ (E i B) (H i B)
 have J:=Finset.sum_mul_sq_le_sq_mul_sq t w (λ i ↦ a i^s)
 calc (∑ i∈t,w i*a i)^(2*s)=((∑ i∈t,w i*a i)^s)^2:=by ring
  _ ≤ (k^(s-1)*∑ i∈t,w i*a i^s)^2:=
      Ĉ (ἶ G _) O 2
  _ = k^(2*s-2)*(∑ i∈t,w i*a i^s)^2:=by
      rw[ŝ, ←  ἷ]; congr 2; omega
  _ ≤ k^(2*s-2)*((∑ i∈t,w i^2)*∑ i∈t,(a i^s)^2):=
      î J (ἶ A _)
  _ = k^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
      rw[ϋ]; congr 2
      apply û rfl; intro i _; ring
lemma 𝓗 (k s:ℕ) (X:Finset ℤ):
  ∑ h∈(ï s X ×ˢ ï s X).image (Ţ k s),(ϔ k s X h:ℝ)=
   ((ï s X ×ˢ ï s X).card:ℝ):=by
 have:=ᾊ (M:=ℝ) k s X (λ _ ↦ (1:ℝ))
 simp only[Ł,ĝ,ķ] at this
 rw[ ←  this]
lemma asf (k s:ℕ) (R:1 ≤ s) (X:Finset ℤ) (α:Fin k → ℝ) (A:Fin k → ℕ)
  (D:∀ q∈ï s X ×ˢ ï s X,∀ j,|Ţ k s q j|<A j):
  (∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
   (((ï s X ×ˢ ï s X).card:ℝ))^(2*s-1)*(J k s X:ℝ)^2*
    ∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
 classical
 set u:=(ï s X ×ˢ ï s X).image (Ţ k s) with G
 set B:=((ï s X ×ˢ ï s X).card:ℝ) with U
 have Q:0 ≤ ∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s):=
  ŧ λ _ _ ↦ by positivity
 have L:=ala k s X α
 have S:=ase u (λ h ↦ (ϔ k s X h:ℝ)) (λ h ↦ ‖W k X (Ρ α h)‖)
  (λ _ _ ↦ Ĝ _) (λ _ _ ↦ ċ _) s R
 have M:∑ h∈u,(ϔ k s X h:ℝ)^2 ≤ (J k s X:ℝ)*B:=by
  calc ∑ h∈u,(ϔ k s X h:ℝ)^2 ≤ ∑ h∈u,(J k s X:ℝ)*(ϔ k s X h:ℝ):=by
        apply đ
        intro h _
        rw[sq]
        apply ą _ (Ĝ _)
        exact_mod_cast 𝔟 k s X h
   _=(J k s X:ℝ)*B:=by rw[ ←  Ħ,𝓗]
 have E:∑ h∈u,‖W k X (Ρ α h)‖^(2*s) ≤ 
   (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
  refine ī ?_ (aoz k s X α A D)
  apply Ŷ
  ·intro h N
   rw[G,Ŧ] at N
   obtain ⟨q,Y,rfl⟩:=N
   rw[ὲ]
   intro j
   have:=D q Y j
   rw[Ϙ] at this
   rw[ᾳ]
   exact this
  ·intro _ _ _; positivity
 have T:0 ≤ ∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=
  𝕯 λ j _ ↦ ŧ λ g _ ↦ ὐ (Ĝ _) _
 have K:0 ≤ B:=Ĝ _
 have O:(0:ℝ) ≤ J k s X:=Ĝ _
 calc (∑ m∈X,‖W k X (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)
    ≤  (∑ h∈u,(ϔ k s X h:ℝ)*‖W k X (Ρ α h)‖)^(2*s):=
       Ĉ Q L _
  _ ≤ (∑ h∈u,(ϔ k s X h:ℝ))^(2*s-2)*(∑ h∈u,(ϔ k s X h:ℝ)^2)*
        (∑ h∈u,‖W k X (Ρ α h)‖^(2*s)):=S
  _ ≤ B^(2*s-2)*((J k s X:ℝ)*B)*
       ((J k s X:ℝ)*∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g)):=by
      rw[𝓗]
      apply Ď (î M (ἶ K _)) E
       (ŧ λ _ _ ↦ by positivity) (by positivity)
  _ = B^(2*s-1)*(J k s X:ℝ)^2*
       ∏ j,∑ g∈Ioo (-(A j:ℤ)) (A j),ĭ (A j) (α j*g):=by
      rw[show 2*s-1=(2*s-2)+1 by omega,Ὓ]
      ring
noncomputable def ψ (t x:ℝ):ℝ:=-(t/(2*Ē))*Ñ x
lemma ᾐ (t:ℝ) {n:ℕ} (A:1 ≤ n):
  (n:ℂ)^(-((t:ℂ)*Ὠ))=æ (ψ t n):=by
 have z:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
 rw[ΐ z,æ,ψ]
 have k:Complex.log (n:ℂ)=((Ñ n:ℝ):ℂ):=by
  rw[ ←  m7,ῗ (Ĝ n)]
 rw[k]
 congr 1
 have j:(Ē:ℂ)≠0:=by exact_mod_cast qd
 push_cast
 field_simp
lemma ϗ (g:ℕ → ℂ) (N f:ℕ) (h:N ≤ f):
  ∑ n∈Ioc N f,(g n-g (n+1))=g (N+1)-g (f+1):=by
 induction f,h using Nat.le_induction with
 | base=>simp
 | succ m hm ih=>
  rw[Finset.sum_Ioc_succ_top hm,ih]
  ring
lemma ἃ (f:ℕ → ℂ) (k:∀ n,‖f n‖ ≤ 1) (N j y:ℕ):
  ‖∑ n∈Ioc N j,f n-∑ n∈Ioc N j,f (n+y)‖ ≤ 2*y:=by
 induction y with
 | zero=>simp
 | succ y ih=>
  have q:‖∑ n∈Ioc N j,f (n+y)-∑ n∈Ioc N j,f (n+(y+1))‖ ≤ 2:=by
   rcases ų N j with h | h
   ·rw[ ←  Ἡ]
    have e:∀ n,f (n+y)-f (n+(y+1))=(λ m ↦ f (m+y)) n-(λ m ↦ f (m+y)) (n+1):=by
     intro n; simp only; ring_nf
    simp_rw[e]
    rw[ϗ _ N j h]
    refine (Ũ _ _).trans ?_
    linarith[k (N+1+y),k (j+1+y)]
   ·rw[s0 (by omega)]
    simp
  calc ‖∑ n∈Ioc N j,f n-∑ n∈Ioc N j,f (n+(y+1))‖
     ≤  ‖∑ n∈Ioc N j,f n-∑ n∈Ioc N j,f (n+y)‖+
        ‖∑ n∈Ioc N j,f (n+y)-∑ n∈Ioc N j,f (n+(y+1))‖:=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
   _ ≤ 2*y+2:=Ŝ ih q
   _=2*((y+1:ℕ):ℝ):=by push_cast; ring
noncomputable def ı (t:ℝ) (k:ℕ) (n:ℝ):Fin k → ℝ:=
 λ j ↦ -(t/(2*Ē))*(-1)^(j.val)/((j.val+1)*n^(j.val+1))
lemma ao0 (t:ℝ) (k:ℕ) {n y:ℝ} (B:0<n) (D:0 ≤ y) (G:2*y ≤ n):
  |ψ t (n+y)-ψ t n-∑ j:Fin k,ı t k n j*y^(j.val+1)| ≤ 
   |t|/Ē*(y/n)^(k+1):=by
 set x:=-(y/n) with A
 have z:|x|=y/n:=by rw[A,ſ,ġ (Ū D B.le)]
 have M:|x| ≤ 1/2:=by rw[z,ĕ B]; linarith
 have H:|x|<1:=by linarith
 have J:=Real.abs_log_sub_add_sum_range_le H k
 have E:Ñ (n+y)=Ñ n+Ñ (1-x):=by
  rw[ ←  Ļ B.ne' (by rw[A]; have:=Ū D B.le; linarith)]
  congr 1
  rw[A]; field_simp; ring
 have q:∑ j:Fin k,ı t k n j*y^(j.val+1)=
   (t/(2*Ē))*∑ i∈Ó k,x^(i+1)/(i+1):=by
  rw[Ħ,
    ←  md (λ i ↦ t/(2*Ē)*(x^(i+1)/(i+1))) k]
  apply û rfl
  intro i _
  simp only[ı]
  rw[A,neg_pow (y/n),ἀ y n]
  field_simp
  ring
 have C:ψ t (n+y)-ψ t n-∑ j:Fin k,ı t k n j*y^(j.val+1)=
   -(t/(2*Ē))*((∑ i∈Ó k,x^(i+1)/(i+1))+Ñ (1-x)):=by
  rw[q,ψ,ψ,E]
  ring
 rw[C,Ἦ,ſ,abs_div,Ċ (by positivity:(0:ℝ)<2*Ē)]
 have K:=Ŗ
 have L:|x|^(k+1)/(1-|x|) ≤ 2*(y/n)^(k+1):=by
  rw[ĕ (by linarith), ←  z]
  have:0 ≤ |x|^(k+1):=by positivity
  nlinarith
 calc |t|/(2*Ē)*|(∑ i∈Ó k,x^(i+1)/(i+1))+Ñ (1-x)|
    ≤  |t|/(2*Ē)*(2*(y/n)^(k+1)):=
       î (J.trans L) (by positivity)
  _=|t|/Ē*(y/n)^(k+1):=by field_simp
lemma ag6 (x:ℝ):‖æ x-1‖ ≤ 2*Ē*|x|:=by
 unfold æ
 rw[Ŵ]
 have:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Ē*x)
 rw[Ě,Ἦ,Ċ (by positivity:(0:ℝ)<2*Ē)] at this
 exact this
lemma ai6 (t:ℝ) (k M:ℕ) {n:ℝ} (C:0<n) (U:2*(M:ℝ)^2 ≤ n):
  ‖∑ m₁∈Icc (1:ℤ) M,∑ m₂∈Icc (1:ℤ) M,æ (ψ t (n+(m₁:ℝ)*m₂))‖ ≤ 
   ∑ m₁∈Icc (1:ℤ) M,‖W k (Icc 1 M) (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
 set X:=Icc (1:ℤ) M with H
 have J:∀ m∈X,(1:ℝ) ≤ m∧(m:ℝ) ≤ M:=by
  intro m G
  rw[H,ē] at G
  exact ⟨by exact_mod_cast G.1,by exact_mod_cast G.2⟩
 have O:∀ m₁∈X,∀ m₂∈X,
   ‖æ (ψ t (n+(m₁:ℝ)*m₂))-æ (ψ t n)*
    æ (Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂))‖ ≤ 
    2*|t| *((M:ℝ)^2/n)^(k+1):=by
  intro m₁ h₁ m₂ h₂
  obtain ⟨a1,a2⟩:=J m₁ h₁
  obtain ⟨V,S⟩:=J m₂ h₂
  set y:=(m₁:ℝ)*m₂ with K
  have z:0 ≤ y:=by positivity
  have A:y ≤ (M:ℝ)^2:=by rw[K,sq]; exact Ď a2 S (by linarith) (by linarith)
  have D:2*y ≤ n:=by linarith
  have L:=ao0 t k C z D
  have B:Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂)=
    ∑ j:Fin k,ı t k n j*y^(j.val+1):=by
   unfold Š Ŋ
   apply û rfl
   intro j _
   rw[K,ŝ]
   push_cast
   ring
  rw[B, ←  Ř]
  set r:=ψ t (n+y)-ψ t n-∑ j:Fin k,ı t k n j*y^(j.val+1) with P
  have e:ψ t (n+y)=(ψ t n+∑ j:Fin k,ı t k n j*y^(j.val+1))+r:=by
   rw[P]; ring
  rw[e,Ř, ←  mul_sub_one,ĉ,Η,Œ]
  refine (ag6 r).trans ?_
  have E:(y/n)^(k+1) ≤ ((M:ℝ)^2/n)^(k+1):=
   Ĉ (Ū z C.le) (ř A C.le) _
  have N:=Ŗ
  calc 2*Ē*|r| ≤ 2*Ē*(|t|/Ē*(y/n)^(k+1)):=
        î L (by positivity)
   _=2*|t| *(y/n)^(k+1):=by field_simp
   _ ≤ 2*|t| *((M:ℝ)^2/n)^(k+1):=
       î E (by positivity)
 have Q:∑ m₁∈X,∑ m₂∈X,æ (ψ t (n+(m₁:ℝ)*m₂))=
   æ (ψ t n)*∑ m₁∈X,W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))+
   ∑ m₁∈X,∑ m₂∈X,(æ (ψ t (n+(m₁:ℝ)*m₂))-æ (ψ t n)*
    æ (Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂))):=by
  simp only[W,Ħ,Ἡ]
  ring
 rw[Q]
 refine (Ś _ _).trans (Ŝ ?_ ?_)
 ·rw[ĉ,Η,Œ]
  exact ŀ _ _
 ·refine (ŀ _ _).trans ?_
  calc ∑ m₁∈X,‖∑ m₂∈X,(æ (ψ t (n+(m₁:ℝ)*m₂))-æ (ψ t n)*
        æ (Š (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1)) (Ŋ k m₂)))‖
     ≤  ∑ m₁∈X,∑ a1m∈X,2*|t| *((M:ℝ)^2/n)^(k+1):=by
        apply đ
        intro m₁ h₁
        refine (ŀ _ _).trans (đ λ m₂ h₂ ↦ O m₁ h₁ m₂ h₂)
   _ = (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
       rw[ķ,ķ,H,ᾴ,Ł,Ł]
       simp only[add_sub_cancel_right,𝖃]
       ring
noncomputable def Ĳ (n:ℕ):ℝ:=((4*n:ℕ):ℝ)^(8*n^3)
lemma ᾋ {n:ℕ} (i:1 ≤ n):1 ≤ Ĳ n:=by
 unfold Ĳ
 apply Β
 exact_mod_cast (by omega:1 ≤ 4*n)
lemma auw {n i:ℕ} (j:1 ≤ n) (h:n ≤ i):Ĳ n ≤ Ĳ i:=by
 unfold Ĳ
 calc ((4*n:ℕ):ℝ)^(8*n^3) ≤ ((4*i:ℕ):ℝ)^(8*n^3):=
       Ĉ (Ĝ _) (by exact_mod_cast (by omega:4*n ≤ 4*i)) _
  _ ≤ ((4*i:ℕ):ℝ)^(8*i^3):=by
      apply ὗ (by exact_mod_cast (by omega:1 ≤ 4*i))
      have:=ἧ h 3
      omega
lemma a5y (k s:ℕ) (A:1 ≤ k):
  ((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2) ≤ (4*(k+s))^(8*(k+s)^3):=by
 have e:((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2)=
   k^(k*(k+s)*2+k*(4*(k+s)^2)):=by
  rw[ ←  ἷ, ←  ἷ, ←  ἷ, ←  Ὁ]; ring_nf
 rw[e]
 calc k^(k*(k+s)*2+k*(4*(k+s)^2))
    ≤  (4*(k+s))^(k*(k+s)*2+k*(4*(k+s)^2)):=
       ἧ (by omega) _
  _ ≤ (4*(k+s))^(8*(k+s)^3):=by
      apply ᾇ (by omega)
      have d:k ≤ k+s:=by omega
      have j:1 ≤ k+s:=by omega
      have C:k*(k+s) ≤ (k+s)^2:=by rw[sq]; exact ὺ _ d
      have z:k*(k+s)^2 ≤ (k+s)^3:=by
       rw[show (k+s)^3=(k+s)*(k+s)^2 by ring]
       exact ὺ _ d
      have B:(k+s)^2 ≤ (k+s)^3:=ᾇ j (by norm_num)
      nlinarith
lemma a5z (k s:ℕ) (E:2 ≤ k) (H:1 ≤ s):
  ((k+s).factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*(k+s)^2) ≤ 
   (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,D⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[ ←  D]
 have j:3 ≤ n:=by omega
 have A:n.factorial ≤ (4*n)^n:=
  (nq n).trans (ἧ (by omega) _)
 have d:k.factorial ≤ (4*n)^n:=(Nat.factorial_le (by omega)).trans A
 have u:∀ a:ℕ,4^a ≤ (4*n)^a:=λ a ↦ ἧ (by omega) a
 have B:2*s+k*(k-1)/2 ≤ 2*n^2:=by
  have K:k*(k-1)/2 ≤ k*(k-1):=Ὴ _ _
  have J:k*(k-1) ≤ n*n:=ἴ (by omega) (by omega)
  have G:s ≤ n:=by omega
  have C:2*n ≤ n*n:=by nlinarith
  rw[sq]; omega
 calc (n.factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*n^2)
    ≤  ((4*n)^n)^2*(4*n)^n*(4*n)^(2*n^2)*(4*n)^(4*n^2):=
       ἴ (ἴ (ἴ (ἧ A 2) d)
        ((u _).trans (ᾇ (by omega) B))) (u _)
  _ = (4*n)^(n*2+n+2*n^2+4*n^2):=by
      rw[ ←  ἷ, ←  Ὁ, ←  Ὁ, ←  Ὁ]
  _ ≤ (4*n)^(8*n^3):=by
      apply ᾇ (by omega)
      have C:3*n ≤ n^2:=by nlinarith
      have F:3*n^2 ≤ n^3:=by
       rw[show n^3=n*n^2 by ring]; exact ὺ _ j
      nlinarith
lemma a50 (k s:ℕ) (z:2 ≤ k) (A:1 ≤ s):
  4^(k-1)*((k-1)*2)^(k+s)*k.factorial ≤ (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,d⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[ ←  d]
 have j:3 ≤ n:=by omega
 have x:k.factorial ≤ (4*n)^n:=
  (nq k).trans ((ἧ (by omega) _).trans
   (ᾇ (by omega) (by omega)))
 calc 4^(k-1)*((k-1)*2)^n*k.factorial
    ≤  (4*n)^n*(4*n)^n*(4*n)^n:=
       ἴ (ἴ
        ((ἧ (show 4 ≤ 4*n by omega) _).trans
         (ᾇ (by omega) (show k-1 ≤ n by omega)))
        (ἧ (show (k-1)*2 ≤ 4*n by omega) n)) x
  _=(4*n)^(n+n+n):=by rw[ ←  Ὁ, ←  Ὁ]
  _ ≤ (4*n)^(8*n^3):=by
      apply ᾇ (by omega)
      have B:n ≤ n^3:=Nat.le_self_pow (by norm_num) n
      omega
lemma asg {k s:ℕ} {Δ C:ℝ} (j:2 ≤ k) (H:1 ≤ s) (L:0 ≤ Δ)
  (hΔ:Δ ≤ (k:ℝ)^2) (Y:0 ≤ C):Ζ k s Δ C ≤ 3*Ĳ (k+s)*(C+1):=by
 have X:(2:ℝ) ≤ k:=by exact_mod_cast j
 have T:(1:ℝ) ≤ s:=by exact_mod_cast H
 set n:=k+s with V
 have N:(n:ℝ)=k+s:=by rw[V]; push_cast; ring
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with E
 have S:0 ≤ 1-1/(k:ℝ):=by rw[ᾠ,ō (by linarith)]; linarith
 have Z:1-1/(k:ℝ) ≤ 1:=by linarith[show (0:ℝ) ≤ 1/(k:ℝ) by positivity]
 have hD0:0 ≤ Δ':=ī (Ģ S L) (ğ _ _)
 have W:Δ' ≤ (k:ℝ)^2:=by
  apply max_le
  ·nlinarith
  ·have:0 ≤ ((s:ℝ)+1)/k:=by positivity
   nlinarith
 have Q:|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ ((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[ö]
  constructor <;> nlinarith
 have J:|2*(s:ℝ)-k*(k+1)/2+Δ| ≤ ((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[ö]
  constructor <;> nlinarith
 have G:(1:ℝ) ≤ ((k^k:ℕ):ℝ):=by exact_mod_cast qv _ _ (by omega)
 have F:((k^k:ℕ):ℝ)^|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ 
   ((k^k:ℕ):ℝ)^(4*n^2):=by
  rw[ ←  ϊ _ (4*n^2)]
  exact ĺ G Q
 have K:(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ| ≤ (4:ℝ)^(4*n^2):=by
  rw[ ←  ϊ _ (4*n^2)]
  exact ĺ (by norm_num) J
 have hA:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^(4*n^2) ≤ Ĳ n:=by
  unfold Ĳ
  exact_mod_cast a5y k s (by omega)
 have U:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (4:ℝ)^(4*n^2) ≤ Ĳ n:=by
  unfold Ĳ
  exact_mod_cast a5z k s j H
 have M:(4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial ≤ Ĳ n:=by
  unfold Ĳ
  exact_mod_cast a50 k s j H
 have O:1 ≤ Ĳ n:=ᾋ (by omega)
 unfold Ζ
 rw[ ←  E]
 have t1:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
   |2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'| ≤ Ĳ n:=
  ī (î F (by positivity)) hA
 have t2:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|) ≤ Ĳ n*C:=by
  have:=î K
   (show (0:ℝ) ≤ ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)
    by positivity)
  calc ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)
    = C*(((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|):=by ring
   _ ≤ C*Ĳ n:=î (this.trans U) Y
   _=Ĳ n*C:=by ring
 nlinarith
noncomputable def ϴ (k:ℕ):ℕ → ℝ
 | 0=>k.factorial
 | τ+1=>Ζ k (k*(τ+1)) (ϕ k τ) (ϴ k τ)
lemma alb {k s:ℕ} {Δ C:ℝ} (c:0 ≤ C):0 ≤ Ζ k s Δ C:=by
 unfold Ζ
 apply add_nonneg (add_nonneg (by positivity) (Ģ (by positivity)
  (Ģ c (by positivity)))) (by positivity)
lemma 𝔂 (k:ℕ) (A:2 ≤ k):∀ τ:ℕ,0 ≤ ϴ k τ∧∀ P:ℕ,1 ≤ P → 
  (J k (k*(τ+1)) (Icc 1 (P:ℤ)):ℝ) ≤ 
   ϴ k τ*(P:ℝ)^(2*((k*(τ+1):ℕ):ℝ)-k*(k+1)/2+ϕ k τ):=by
 intro τ
 induction τ with
 | zero=>
  refine ⟨by simp only[ϴ]; positivity,λ P _ ↦ ?_⟩
  have h:=avx k P
  simp only[ϴ,ϕ,ϟ,ĝ]
  have q:2*(k:ℝ)-k*(k+1)/2+(k:ℝ)*(k-1)/2=(k:ℝ):=by ring
  rw[q,ϊ]
  exact_mod_cast h
 | succ τ ih=>
  obtain ⟨j,B⟩:=ih
  refine ⟨alb j, ?_⟩
  have h:=apc A (by nlinarith) j B
  rw[show k+k*(τ+1)=k*(τ+1+1) by ring] at h
  exact h
lemma auy (k:ℕ) (q:2 ≤ k):∀ τ:ℕ,
  ϴ k τ+1 ≤ (4*Ĳ (k*(τ+2)))^τ*((k.factorial:ℝ)+1):=by
 intro τ
 induction τ with
 | zero=>simp[ϴ]
 | succ τ ih=>
  have E:=ᾒ k q τ
  have F:(2:ℝ) ≤ k:=by exact_mod_cast q
  have A:ϕ k τ ≤ (k:ℝ)^2:=by nlinarith[E.2]
  have D:=(𝔂 k q τ).1
  have G:=asg (s:=k*(τ+1)) q (by nlinarith) E.1 A D
  rw[show k+k*(τ+1)=k*(τ+2) by ring] at G
  have H:1 ≤ Ĳ (k*(τ+2)):=ᾋ (by nlinarith)
  have K:Ĳ (k*(τ+2)) ≤ Ĳ (k*(τ+1+2)):=auw (by nlinarith) (by nlinarith)
  have C:ϴ k (τ+1)+1 ≤ 4*Ĳ (k*(τ+2))*(ϴ k τ+1):=by
   show Ζ k (k*(τ+1)) (ϕ k τ) (ϴ k τ)+1 ≤ _
   nlinarith
  have j:(4*Ĳ (k*(τ+2)))^τ ≤ (4*Ĳ (k*(τ+1+2)))^τ:=
   Ĉ (by linarith) (by linarith) _
  have J:(0:ℝ) ≤ (k.factorial:ℝ)+1:=by positivity
  calc ϴ k (τ+1)+1 ≤ 4*Ĳ (k*(τ+2))*(ϴ k τ+1):=C
   _ ≤ 4*Ĳ (k*(τ+1+2))*((4*Ĳ (k*(τ+1+2)))^τ*((k.factorial:ℝ)+1)):=by
       apply Ď (by linarith) (ih.trans (ą j J))
        (by linarith[D]) (by linarith)
   _=(4*Ĳ (k*(τ+1+2)))^(τ+1)*((k.factorial:ℝ)+1):=by ring
lemma alc (k:ℕ) (A:2 ≤ k):∃ s:ℕ,∃ C:ℝ,1 ≤ s∧s ≤ 4*k^3∧0 ≤ C∧
  Ñ (C+1) ≤ 100000*(k:ℝ)^14∧∀ P:ℕ,1 ≤ P → 
   (J k s (Icc 1 (P:ℤ)):ℝ) ≤ C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by
 have hkR:(2:ℝ) ≤ k:=by exact_mod_cast A
 have X:(1:ℝ) ≤ k:=by linarith
 set D:=(k:ℝ)*(k-1)/2 with O
 set τ:=𝔵 D+2*k^2 with u0
 have M:D ≤ ((k^2:ℕ):ℝ):=by push_cast; nlinarith
 have bdc:𝔵 D ≤ k^2:=Nat.ceil_le.mpr M
 have S:τ ≤ 3*k^2:=by omega
 have be3:ϕ k τ ≤ 1:=by
  have h:=ane k A (2*k^2)
  rw[ ←  O, ←  u0] at h
  refine h.trans ?_
  have t9:0 ≤ 1-1/(k:ℝ):=by rw[ᾠ,ō (by linarith)]; linarith
  have Z:1-1/(k:ℝ) ≤ Ù (-(1/(k:ℝ))):=by
   have:=ϓ (-(1/(k:ℝ))); linarith
  have W:(1-1/(k:ℝ))^(2*k^2) ≤ Ù (-(2*(k:ℝ))):=by
   calc (1-1/(k:ℝ))^(2*k^2) ≤ (Ù (-(1/(k:ℝ))))^(2*k^2):=
         Ĉ t9 Z _
    _=Ù (((2*k^2:ℕ):ℝ)*(-(1/(k:ℝ)))):=(Ο _ _).symm
    _ = Ù (-(2*(k:ℝ))):=by
        congr 1; push_cast; field_simp
  have h3:D ≤ Ù (2*(k:ℝ)):=by
   have e1:=ϓ (k:ℝ)
   have e2:Ù (2*(k:ℝ))=Ù k*Ù k:=by
    rw[ ←  Į]; ring_nf
   rw[e2,O]
   nlinarith[ĳ (k:ℝ)]
  have T:0 ≤ D:=by rw[O]; nlinarith
  calc (1-1/(k:ℝ))^(2*k^2)*D ≤ Ù (-(2*(k:ℝ)))*Ù (2*(k:ℝ)):=
        Ď W h3 T (ĳ _).le
   _=1:=by rw[ ←  Į]; simp
 obtain ⟨Y,hJ⟩:=𝔂 k A τ
 refine ⟨k*(τ+1),ϴ k τ,by nlinarith, ?_,Y, ?_,λ P hP ↦ ?_⟩
 ·have:k*(τ+1) ≤ k*(3*k^2+1):=Ὕ _ (by omega)
  nlinarith
 ·
  have F:=auy k A τ
  set n:=k*(τ+2) with hn
  have xb:1 ≤ n:=by nlinarith
  have H:(n:ℝ) ≤ 5*(k:ℝ)^3:=by
   have:n ≤ k*(3*k^2+2):=Ὕ _ (by omega)
   have h':(n:ℝ) ≤ (k:ℝ)*(3*(k:ℝ)^2+2):=by exact_mod_cast this
   nlinarith
  have V:(τ:ℝ) ≤ 3*(k:ℝ)^2:=by exact_mod_cast S
  have hB1:=ᾋ xb
  have tj:0<(4*Ĳ n)^τ*((k.factorial:ℝ)+1):=by positivity
  have L:Ñ (ϴ k τ+1) ≤ Ñ ((4*Ĳ n)^τ*((k.factorial:ℝ)+1)):=
   ĥ (by linarith) F
  rw[Ļ (by positivity) (by positivity),ń] at L
  have K:Ñ (4*Ĳ n) ≤ 3+20000*(k:ℝ)^12:=by
   rw[Ļ (by norm_num) (by linarith),Ĳ,ń]
   have h4:Ñ 4 ≤ 3:=by
    have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith
   have z:Ñ ((4*n:ℕ):ℝ) ≤ 4*(n:ℝ):=by
    have:=Ϲ (show (0:ℝ)<((4*n:ℕ):ℝ) by
     exact_mod_cast (by omega:0<4*n))
    push_cast at this ⊢; linarith
   have t6:(0:ℝ) ≤ n:=Ĝ _
   have hn4:(n:ℝ)^4 ≤ (5*(k:ℝ)^3)^4:=Ĉ t6 H 4
   push_cast
   have:((8*n^3:ℕ):ℝ)*Ñ ((4*n:ℕ):ℝ) ≤ 32*(n:ℝ)^4:=by
    push_cast
    have E:Ñ (4*(n:ℝ)) ≤ 4*(n:ℝ):=by push_cast at z; exact z
    have:=î E (show (0:ℝ) ≤ 8*(n:ℝ)^3 by positivity)
    nlinarith
   push_cast at this
   nlinarith
  have bdd:Ñ ((k.factorial:ℝ)+1) ≤ 1+(k:ℝ)^2:=by
   have hf:((k.factorial:ℝ)+1) ≤ 2*(k:ℝ)^k:=by
    have Z:(k.factorial:ℝ) ≤ (k:ℝ)^k:=by exact_mod_cast nq k
    have W:(1:ℝ) ≤ (k:ℝ)^k:=Β X
    linarith
   have hl:=ĥ (by positivity) hf
   rw[Ļ (by norm_num) (by positivity),ń] at hl
   have W:Ñ 2 ≤ 1:=by
    have:=Ϲ (show (0:ℝ)<2 by norm_num); linarith
   have Q:Ñ (k:ℝ) ≤ k:=by
    have:=Ϲ (show (0:ℝ)<k by linarith); linarith
   have:(k:ℝ)*Ñ k ≤ (k:ℝ)*k:=î Q (by linarith)
   nlinarith
  have ash:(k:ℝ)^2 ≤ (k:ℝ)^14:=ὗ X (by norm_num)
  have bbk:(τ:ℝ)*Ñ (4*Ĳ n) ≤ 3*(k:ℝ)^2*(3+20000*(k:ℝ)^12):=by
   have G:0 ≤ Ñ (4*Ĳ n):=ĵ (by linarith)
   exact Ď V K G (by positivity)
  have e:3*(k:ℝ)^2*(3+20000*(k:ℝ)^12)=9*(k:ℝ)^2+60000*(k:ℝ)^14:=by
   ring
  nlinarith
 ·have U:(1:ℝ) ≤ P:=by exact_mod_cast hP
  refine (hJ P hP).trans (î ?_ Y)
  apply ĺ U
  linarith
lemma asi (x:ℝ):æ x=É.æ x:=rfl
lemma ag7 (t:ℝ) {n:ℕ} (j:1 ≤ n):
  (n:ℂ)^(-((t:ℂ)*Ὠ))=
   (Ø ℂ) (É.æ (É.Ý (t/(2*Ē)) n)):=by
 rw[ᾐ t j, ←  asi, ←  Θ]
 congr 1
 unfold ψ É.Ý
 ring
lemma ald {t:ℝ} (K:1024 ≤ t) {N j:ℕ} (S:1 ≤ N) (Q:(N:ℝ)<t)
  (L:j ≤ 2*N):
  ‖∑ n∈Ioc N j,(n:ℂ)^(-((t:ℂ)*Ὠ))‖ ≤ 
   64*å N*t^((1:ℝ)/5):=by
 have G:0<t:=by linarith
 set τ:=t^((1:ℝ)/5) with F
 have q:τ^5=t:=by
  rw[F, ←  ϊ, ←  Ε G.le]; norm_num
 have C:4 ≤ τ:=by
  have:(4:ℝ)=(1024:ℝ)^((1:ℝ)/5):=by
   rw[show (1024:ℝ)=4^(5:ℝ) by norm_num, ←  Ε (by norm_num)]; norm_num
  rw[this,F]
  exact ϲ (by norm_num) K (by norm_num)
 have E:0 ≤ 64*å N*τ:=by positivity
 rcases ų j N with H | W
 ·rw[s0 (by omega)]
  simp only[ῆ,Ἇ]
  exact E
 have D:Ioc N j=Icc (N+1) j:=by
  ext n; simp only[ᾬ,ē]; omega
 rw[D]
 have A:∑ n∈Icc (N+1) j,(n:ℂ)^(-((t:ℂ)*Ὠ))=
   (Ø ℂ) (∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n)):=by
  rw[Ἔ]
  apply û rfl
  intro n U
  rw[ē] at U
  rw[q,ag7 t (by omega)]
 rw[A,Ἂ]
 have O:=É.ᾙ C (P:=N+1) (m:=j) (by omega) (by omega) (by omega)
  (by
   have V:τ^10=t^2:=by rw[show τ^10=(τ^5)^2 by ring,q]
   rw[V]; push_cast; nlinarith)
 have J:(1:ℝ) ≤ N:=by exact_mod_cast S
 have Z:(((N+1:ℕ):ℝ)) ≤ 2*N:=by push_cast; linarith
 have X:‖∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n)‖^2 ≤ 
   (64*å N*τ)^2:=by
  refine O.trans ?_
  have M:å N^2=N:=ᾲ (by linarith)
  have:(64*å N*τ)^2=4096*N*τ^2:=by rw[ŝ,ŝ,M]; ring
  rw[this]
  have T:0 ≤ τ^2:=by positivity
  nlinarith
 by_contra B
 push Not at B
 have Y:=ċ (∑ n∈Icc (N+1) j,É.æ (É.Ý (τ^5/(2*Ē)) n))
 nlinarith
lemma a56 (t:ℝ) (k M N A:ℕ) (hM:1 ≤ M) (U:A ≤ 2*N) (hMN:2*(M:ℝ)^2 ≤ N):
  ‖∑ n∈Ioc N A,æ (ψ t n)‖ ≤ 
   (∑ n∈Ioc N A,∑ m₁∈Icc (1:ℤ) M,
    ‖W k (Icc 1 M) (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))+2*(M:ℝ)^2:=by
 classical
 set X:=Icc (1:ℤ) M with P
 set S:=∑ n∈Ioc N A,æ (ψ t n) with hS
 have xi:(0:ℝ)<M:=by exact_mod_cast hM
 have J:(0:ℝ)<N:=by nlinarith
 have B:X.card=M:=by rw[P,ᾴ]; simp
 have O:((Ioc N A).card:ℝ) ≤ N:=by
  rw[rz]; exact_mod_cast (by omega:A-N ≤ N)
 have Q:∀ m∈X,1 ≤ m∧m ≤ M:=λ m R ↦ by rw[P,ē] at R; exact R
 have F:∀ m₁∈X,∀ m₂∈X,
   ‖S-∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))‖ ≤ 2*(M:ℝ)^2:=by
  intro m₁ h₁ m₂ h₂
  obtain ⟨a1,a2⟩:=Q m₁ h₁
  obtain ⟨b1,b2⟩:=Q m₂ h₂
  have K:0 ≤ m₁*m₂:=by positivity
  have C:(((m₁*m₂).toNat:ℕ):ℝ)=(m₁:ℝ)*m₂:=by
   have:(((m₁*m₂).toNat:ℕ):ℤ)=m₁*m₂:=ll K
   exact_mod_cast this
  have h:=ἃ (λ n ↦ æ (ψ t n)) (λ n ↦ ϐ (Η _)) N A (m₁*m₂).toNat
  have e:∀ n:ℕ,æ (ψ t ((n+(m₁*m₂).toNat:ℕ):ℝ))=
    æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
   intro n; push_cast; rw[C]
  simp only[e] at h
  refine h.trans ?_
  rw[C]
  have ha:(m₁:ℝ) ≤ M:=by exact_mod_cast a2
  have V:(m₂:ℝ) ≤ M:=by exact_mod_cast b2
  have ha1:(1:ℝ) ≤ m₁:=by exact_mod_cast a1
  have Z:(1:ℝ) ≤ m₂:=by exact_mod_cast b1
  have:(m₁:ℝ)*m₂ ≤ (M:ℝ)^2:=by
   rw[sq]; exact Ď ha V (by linarith) (by linarith)
  linarith
 have G:((M:ℂ)^2)*S=
   ∑ m₁∈X,∑ m₂∈X,(S-∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)))+
   ∑ n∈Ioc N A,∑ m₁∈X,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
  have h1:∑ m₁∈X,∑ m₂∈X,∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))=
    ∑ n∈Ioc N A,∑ m₁∈X,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
   calc ∑ m₁∈X,∑ m₂∈X,∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))
     = ∑ m₁∈X,∑ n∈Ioc N A,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=
         û rfl (λ m₁ _ ↦ ϱ)
    _=_:=ϱ
  rw[ ←  h1]
  simp only[Ἡ,ķ,B,Ł]
  ring
 have T:∀ n∈Ioc N A,‖∑ m₁∈X,∑ m₂∈X,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))‖ ≤ 
   ∑ m₁∈X,‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)):=by
  intro n D
  rw[ᾬ] at D
  have H:(N:ℝ)<n:=by exact_mod_cast D.1
  have Y:(0:ℝ)<n:=by linarith
  refine (ai6 t k M Y (by linarith)).trans ?_
  apply Ŝ ì
  apply î _ (by positivity)
  apply î _ (by positivity)
  apply Ĉ (by positivity)
  exact Ş (by positivity) J H.le
 have u5:(M:ℝ)^2*‖S‖ ≤ (M:ℝ)^2*(2*(M:ℝ)^2)+
   ((∑ n∈Ioc N A,∑ m₁∈X,‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)+
    N*((M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
  have D:‖((M:ℂ)^2)*S‖=(M:ℝ)^2*‖S‖:=by
   rw[ĉ,ἲ,ὴ]
  rw[ ←  D,G]
  refine (Ś _ _).trans (Ŝ ?_ ?_)
  ·refine (ŀ _ _).trans ?_
   calc ∑ m₁∈X,‖∑ m₂∈X,(S-∑ n∈Ioc N A,æ (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)))‖
      ≤  ∑ m₁∈X,∑ a1m∈X,2*(M:ℝ)^2:=by
         apply đ
         intro m₁ h₁
         exact (ŀ _ _).trans (đ λ m₂ h₂ ↦ F m₁ h₁ m₂ h₂)
    _ = (M:ℝ)^2*(2*(M:ℝ)^2):=by
        simp only[ķ,B,Ł]; ring
  ·refine (ŀ _ _).trans ?_
   refine (đ T).trans ?_
   rw[ἁ,ķ,Ł]
   apply Ŝ ì
   apply ą O (by positivity)
 have L:(0:ℝ)<(M:ℝ)^2:=by positivity
 have:‖S‖ ≤ 2*(M:ℝ)^2+((∑ n∈Ioc N A,∑ m₁∈X,
   ‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))):=by
  rw[ ←  mul_le_mul_iff_of_pos_left L]
  calc (M:ℝ)^2*‖S‖ ≤ _:=u5
   _ = (M:ℝ)^2*(2*(M:ℝ)^2+((∑ n∈Ioc N A,∑ m₁∈X,
       ‖W k X (λ j ↦ ı t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
       N*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
       field_simp
 linarith
lemma asj (s:ℕ) (H:1 ≤ s) (I:Finset ℕ) (X:Finset ℤ) (a:ℕ → ℤ → ℝ)
  (D:∀ n m,0 ≤ a n m) (Yb:ℝ) (G:∀ n∈I,∑ m∈X,a n m^(2*s) ≤ Yb):
  (∑ n∈I,∑ m∈X,a n m)^(2*s) ≤ 
   ((I.card:ℝ)*X.card)^(2*s-1)*((I.card:ℝ)*Yb):=by
 rw[ ←  Finset.sum_product']
 have A:=q9 (s:=I ×ˢ X) (f:=λ p ↦ a p.1 p.2)
  (λ p _ ↦ D _ _) (2*s-1)
 rw[show 2*s-1+1=2*s by omega,ᾫ] at A
 push_cast at A
 rcases (show (0:ℝ) ≤ (I.card:ℝ)*X.card by positivity).eq_or_lt with B | E
 ·have C:(I ×ˢ X).card=0:=by
   rw[ᾫ]; exact_mod_cast B.symm
  rw[n8.mp C,ῆ,zero_pow (by omega)]
  rw[ ←  B,zero_pow (by omega),þ]
 rw[ĕ (Ķ E _)] at A
 have k:∑ p∈I ×ˢ X,a p.1 p.2^(2*s) ≤ (I.card:ℝ)*Yb:=by
  rw[ἦ]
  calc ∑ n∈I,∑ m∈X,a n m^(2*s) ≤ ∑ _n∈I,Yb:=đ G
   _=(I.card:ℝ)*Yb:=by rw[ķ,Ł]
 calc (∑ p∈I ×ˢ X,a p.1 p.2)^(2*s) ≤ 
       (∑ p∈I ×ˢ X,a p.1 p.2^(2*s))*((I.card:ℝ)*X.card)^(2*s-1):=A
  _ ≤ ((I.card:ℝ)*Yb)*((I.card:ℝ)*X.card)^(2*s-1):=
      ą k (by positivity)
  _=_:=by ring
lemma ay5 (k s M:ℕ) (C:1 ≤ s):
  ∀ q∈ï s (Icc (1:ℤ) M) ×ˢ ï s (Icc (1:ℤ) M),∀ j:Fin k,
   |Ţ k s q j|<((s*M^(j.val+1):ℕ):ℤ):=by
 intro q z j
 rw[Ň] at z
 have A:∀ x∈ï s (Icc (1:ℤ) M),(s:ℤ) ≤ Ú k s x j∧
   Ú k s x j ≤ (s:ℤ)*(M:ℤ)^(j.val+1):=by
  intro x D
  have g:∀ i,1 ≤ x i∧x i ≤ M:=λ i ↦ by
   have:=Ĩ.mp D i; rw[ē] at this; exact this
  unfold Ú
  constructor
  ·calc (s:ℤ)=∑ _i:Fin s,(1:ℤ):=by simp
    _ ≤ ∑ i,x i^(j.val+1):=đ λ i _ ↦ Β (g i).1
  ·calc ∑ i,x i^(j.val+1) ≤ ∑ _i:Fin s,(M:ℤ)^(j.val+1):=
         đ λ i _ ↦ Ĉ (by linarith[(g i).1]) (g i).2 _
    _=(s:ℤ)*(M:ℤ)^(j.val+1):=by simp
 obtain ⟨H,G⟩:=A q.1 z.1
 obtain ⟨J,E⟩:=A q.2 z.2
 have B:(1:ℤ) ≤ s:=by exact_mod_cast C
 unfold Ţ
 rw[rt,Ϙ]
 push_cast
 constructor <;> linarith
lemma alx (H:ℕ) (α:ℝ):
  ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ 4*(H:ℝ)^2:=by
 calc ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ ∑ _g∈Ioo (-(H:ℤ)) H,2*(H:ℝ):=
       đ λ g _ ↦ 𝓮 _ _
  _=((2*H-1:ℕ):ℝ)*(2*H):=by rw[ķ,Ὼ,Ł]
  _ ≤ (2*H)*(2*H):=by
      apply ą _ (by positivity)
      have:2*H-1 ≤ 2*H:=Nat.sub_le _ _
      exact_mod_cast this
  _=4*(H:ℝ)^2:=by ring
lemma ale (n:ℕ):∑ i∈Ó n,2*(i+1)=n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[ἱ,ih]; ring
lemma au0 (k s M:ℕ):
  ∏ j:Fin k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)):=by
 have e:∀ j:Fin k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4*(s:ℝ)^2)*(M:ℝ)^(2*(j.val+1)):=by
  intro j; push_cast; ring
 simp_rw[e]
 rw[my,𝕴,𝖂,ύ,
  ᾩ,ŝ, ←  ἷ]
 congr 2
 rw[md (λ i ↦ 2*(i+1)) k]
 exact ale k
lemma a1q (k s M:ℕ) (X:1 ≤ s) (hM:1 ≤ M) (α:Fin k → ℝ) {C e:ℝ} (_:0 ≤ C)
  (hJ:(J k s (Icc (1:ℤ) M):ℝ) ≤ C*(M:ℝ)^e)
  (A B:Fin k) (hj:A≠B) {g₁ g₂:ℝ} (_:0 ≤ g₁) (_:0 ≤ g₂)
  (S:∑ g∈Ioo (-((s*M^(A.val+1):ℕ):ℤ)) ((s*M^(A.val+1):ℕ):ℤ),
    ĭ ((s*M^(A.val+1):ℕ):ℝ) (α A*g) ≤ 
    4*(((s*M^(A.val+1):ℕ):ℝ))^2*g₁)
  (U:∑ g∈Ioo (-((s*M^(B.val+1):ℕ):ℤ)) ((s*M^(B.val+1):ℕ):ℤ),
    ĭ ((s*M^(B.val+1):ℕ):ℝ) (α B*g) ≤ 
    4*(((s*M^(B.val+1):ℕ):ℝ))^2*g₂):
  (∑ m∈Icc (1:ℤ) M,‖W k (Icc 1 M) (λ j ↦ α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
   (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
    (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂)):=by
 classical
 set z:Fin k → ℕ:=λ j ↦ s*M^(j.val+1) with Q
 have hY:=asf k s X (Icc (1:ℤ) M) α z (ay5 k s M X)
 have O:((ï s (Icc (1:ℤ) M) ×ˢ ï s (Icc (1:ℤ) M)).card:ℝ)=(M:ℝ)^(2*s):=by
  rw[ᾫ]
  have D:=ὓ s M
  push_cast[D]
  ring
 rw[O] at hY
 set G:Fin k → ℝ:=λ j ↦ (if j=A then g₁ else 1)*(if j=B then g₂ else 1) with E
 have L:∀ j:Fin k,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g) ≤ 
   4*((z j:ℕ):ℝ)^2*G j:=by
  intro j
  by_cases D:j=A
  ·subst D
   simp only[E,ã hj,ĝ]
   exact S
  ·by_cases h2:j=B
   ·subst h2
    simp only[E,ã D,Œ]
    exact U
   ·simp only[E,ã D,ã h2,ĝ]
    exact alx _ _
 have V:∏ j,G j=g₁*g₂:=by
  rw[E,my,r5,r5]
 have R:∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g) ≤ 
   ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂):=by
  calc ∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g)
     ≤  ∏ j,(4*((z j:ℕ):ℝ)^2*G j):=by
        apply 𝕳
        ·intro j _
         exact ŧ λ g _ ↦ ὐ (Ĝ _) _
        ·intro j _; exact L j
   _=(∏ j:Fin k,4*((z j:ℕ):ℝ)^2)*∏ j,G j:=my
   _ = ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂):=by
       rw[V,Q,au0]
 have Z:(0:ℝ)<M:=by exact_mod_cast hM
 have T:(0:ℝ) ≤ J k s (Icc (1:ℤ) M):=Ĝ _
 have N:((J k s (Icc (1:ℤ) M):ℝ))^2 ≤ C^2*(M:ℝ)^(2*e):=by
  calc ((J k s (Icc (1:ℤ) M):ℝ))^2 ≤ (C*(M:ℝ)^e)^2:=Ĉ T hJ 2
   _ = C^2*(M:ℝ)^(2*e):=by
       rw[ŝ, ←  ϊ ((M:ℝ)^e) 2, ←  Ε Z.le]
       push_cast; ring_nf
 have K:0 ≤ ∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g):=
  𝕯 λ j _ ↦ ŧ λ g _ ↦ ὐ (Ĝ _) _
 refine hY.trans ?_
 calc ((M:ℝ)^(2*s))^(2*s-1)*((J k s (Icc (1:ℤ) M):ℝ))^2*
       ∏ j,∑ g∈Ioo (-(z j:ℤ)) (z j),ĭ (z j) (α j*g)
   ≤ ((M:ℝ)^(2*s))^(2*s-1)*(C^2*(M:ℝ)^(2*e))*
       (((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂)):=by
       apply Ď (î N (by positivity)) R K (by positivity)
  _ = (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
        (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂)):=by
      rw[œ Z,ϊ,Ὁ,ἷ]
      ring
lemma au1 {t:ℝ} (c:0<t) (k:ℕ) {n:ℝ} (g:0<n) (j:Fin k):
  |ı t k n j|=t/(2*Ē*((j.val:ℝ)+1)*n^(j.val+1)):=by
 unfold ı
 rw[abs_div,Ἦ,ſ,abs_pow,ſ,abs_one,ᾞ,ĝ,
  Ċ (by positivity:(0:ℝ)<t/(2*Ē)),
  Ċ (by positivity:(0:ℝ)<((j.val:ℝ)+1)*n^(j.val+1))]
 field_simp
lemma 𝓩 (H:ℕ) {α B HB:ℝ} (d:α≠0) (hα:|α| ≤ 1/2) (j:1 ≤ H*|α|)
  (C:|α| ≤ B) (A:(H:ℝ) ≤ HB):
  ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g) ≤ 4*(H:ℝ)^2*(25*B*(1+Ñ HB)):=by
 have h:=aqy α d hα H j
 have f:0< |α|:=ῥ.mpr d
 have z:(0:ℝ)<H:=by
  by_contra h0; push Not at h0
  have:(H:ℝ)=0:=le_antisymm h0 (Ĝ _)
  rw[this,þ] at j; linarith
 have D:Ñ (1/|α|) ≤ Ñ HB:=by
  apply ĥ (by positivity)
  rw[ĕ f]
  nlinarith
 have E:0 ≤ Ñ (1/|α|):=ĵ (by rw[Ĥ f]; linarith)
 calc ∑ g∈Ioo (-(H:ℤ)) H,ĭ H (α*g)
    ≤  100*(H:ℝ)^2*|α| *(1+Ñ (1/|α|)):=h
  _ ≤ 100*(H:ℝ)^2*B*(1+Ñ HB):=by
      apply Ď (î C (by positivity)) (by linarith)
       (by linarith) (by nlinarith)
  _=4*(H:ℝ)^2*(25*B*(1+Ñ HB)):=by ring
lemma ag9 {x:ℝ} (c:0 ≤ x):Ñ x ≤ 2*å x:=by
 have h:=np c (show (0:ℝ)<1/2 by norm_num)
 rw[ ←  Ἵ] at h
 linarith
lemma aha:(4:ℝ) ≤ Ù 2:=by
 have c:=ᾢ
 have:Ù 2=Ù 1*Ù 1:=by rw[ ←  Į]; norm_num
 nlinarith
lemma afv {q:ℝ} (j:1 ≤ q):8*q ≤ Ù (3*q):=by
 have x:Ù (3*q)=Ù q^3:=by
  rw[ ←  Ο]; norm_num
 have d:1+q ≤ Ù q:=by have:=ϓ q; linarith
 have z:(1+q)^3 ≤ Ù q^3:=Ĉ (by linarith) d 3
 have c:0 ≤ q^2+4*q-1:=by nlinarith
 have s:=Ģ (ᾠ.mpr j) c
 have k:(1+q)^3-8*q=(q-1)*(q^2+4*q-1):=by ring
 linarith
lemma 𝓐 {t L u x:ℝ} {N M s k n:ℕ} (j:Fin k) (G:0<t) (Z:0<L)
  (t7:(0:ℝ)<N) (D:(N:ℝ)=Ù L) (C:t=Ù (u*L))
  (X:x=Ù (49/100*L)) (hx2:2 ≤ x) (ao3:x/2 ≤ M) (P:(1:ℝ) ≤ s)
  (V:(N:ℝ)<n) (Y:(n:ℝ) ≤ 2*N) (hu2:20/9 ≤ u)
  (hqu:u ≤ (j.val:ℝ)+1) (a57:(j.val:ℝ)+1 ≤ u+2)
  (hqL:5*((j.val:ℝ)+1) ≤ 6/1000*L):
  ı t k n j≠0∧|ı t k n j| ≤ 1/2∧
   1 ≤ ((s*M^(j.val+1):ℕ):ℝ)*|ı t k n j|∧
   |ı t k n j| ≤ t/(N:ℝ)^(j.val+1):=by
 have W:(0:ℝ)<n:=by linarith
 have J:=au1 G k W j
 set q:=j.val+1 with U
 have A:(q:ℝ)=(j.val:ℝ)+1:=by rw[U]; push_cast; ring
 have hpi:=Ŗ
 have hq1:(1:ℝ) ≤ (j.val:ℝ)+1:=by have:=Ĝ (α:=ℝ) j.val; linarith
 have E:2 ≤ 2*Ē*((j.val:ℝ)+1):=by nlinarith[ᾝ]
 have Q:(N:ℝ)^q ≤ (n:ℝ)^q:=Ĉ t7.le V.le q
 have B:(0:ℝ)<(n:ℝ)^q:=Ķ W q
 have xo:(n:ℝ)^q ≤ 2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q:=by
  have:=ą E B.le
  linarith
 have htq:t ≤ (N:ℝ)^q:=by
  rw[C,D, ←  Ο]
  apply Ŏ.mpr
  rw[A]
  exact ą hqu Z.le
 have au2:|ı t k n j| ≤ t/(N:ℝ)^q:=by
  rw[J]
  apply Ş G.le (by positivity)
  exact Q.trans xo
 refine ⟨?_, ?_, ?_,au2⟩
 ·intro h0
  have H:|ı t k n j|=0:=by rw[h0,abs_zero]
  rw[J] at H
  have:0<t/(2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q):=by positivity
  linarith
 ·rw[J,ĕ (by positivity)]
  have:=ą E B.le
  linarith
 ·rw[J]
  have hMq:(x/2)^q ≤ (M:ℝ)^q:=Ĉ (by linarith) ao3 q
  have T:(n:ℝ)^q ≤ (2*N)^q:=Ĉ W.le Y q
  have ay9:(0:ℝ)<2^q:=by positivity
  have O:(2:ℝ)^q*2^q ≤ Ù ((q:ℝ)*2):=by
   rw[ ←  ŝ,Ο]
   exact Ĉ (by norm_num) (by norm_num; exact aha) q
  have K:2*Ē*((j.val:ℝ)+1) ≤ Ù (3*q):=by
   have H:2*Ē*((j.val:ℝ)+1) ≤ 8*(q:ℝ):=by
    rw[A]; nlinarith[ᾜ]
   exact H.trans (afv (by rw[A]; exact hq1))
  have xm:3*(q:ℝ)+(q:ℝ)*2+q*L ≤ u*L+q*(49/100*L):=by
   rw[A]
   have H:=ą a57 Z.le
   have h2:=ą hu2 Z.le
   nlinarith
  have S:2*Ē*((j.val:ℝ)+1)*(2*(N:ℝ))^q ≤ t *(x/2)^q:=by
   have e1:(2*(N:ℝ))^q=2^q*Ù (q*L):=by
    rw[ŝ,D, ←  Ο]
   have e2:(x/2)^q=Ù (q*(49/100*L))/2^q:=by
    rw[ἀ,X, ←  Ο]
   rw[e1,e2,C,rp,Ĥ ay9]
   calc 2*Ē*((j.val:ℝ)+1)*(2^q*Ù (q*L))*2^q
     = (2*Ē*((j.val:ℝ)+1))*Ù (q*L)*(2^q*2^q):=by ring
    _ ≤ Ù (3*q)*Ù (q*L)*Ù ((q:ℝ)*2):=by
        apply Ď (ą K (ĳ _).le) O
         (by positivity) (by positivity)
    _ = Ù (3*q+(q:ℝ)*2+q*L):=by
        rw[ ←  Į, ←  Į]; ring_nf
    _ ≤ Ù (u*L+q*(49/100*L)):=Ŏ.mpr (by linarith)
    _=Ù (u*L)*Ù (q*(49/100*L)):=Į _ _
  have bde:2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q ≤ t *(M:ℝ)^q:=by
   calc 2*Ē*((j.val:ℝ)+1)*(n:ℝ)^q
      ≤  2*Ē*((j.val:ℝ)+1)*(2*(N:ℝ))^q:=
         î T (by positivity)
    _ ≤ t *(x/2)^q:=S
    _ ≤ t *(M:ℝ)^q:=î hMq G.le
  rw[rp,Ĥ (by positivity),Œ]
  push_cast
  have a6a:0 ≤ (M:ℝ)^q:=by positivity
  have:t *(M:ℝ)^q ≤ (s:ℝ)*(M:ℝ)^q*t:=by
   have:=ą P (Ģ a6a G.le)
   linarith
  linarith
lemma aly {t:ℝ} {N V:ℕ} (hN2:2 ≤ N) (hNt:(N:ℝ)<t) (hN':V ≤ 2*N)
  (vu:Ñ N/Ñ t ≤ 9/20)
  (hL:10^50*(Ñ t/Ñ N)^14 ≤ Ñ N):
  ‖∑ n∈Ioc N V,(n:ℂ)^(-((t:ℂ)*Ὠ))‖ ≤ 
   (N:ℝ)^(1-(1/10^18)*(Ñ N/Ñ t)^6):=by
 classical
 have hNR:(2:ℝ) ≤ N:=by exact_mod_cast hN2
 have K:(0:ℝ)<N:=by linarith
 have t8:0<t:=by linarith
 set L:=Ñ N with acu
 set T:=Ñ t with ace
 have O:0<L:=ϑ (by linarith)
 have hLT:L<T:=ϵ K hNt
 have ua:0<T:=by linarith
 set u:=T/L with hu
 have x8:1 ≤ u:=by rw[hu,Ĥ O]; linarith
 have hu2:20/9 ≤ u:=by
  rw[hu,Ĥ O]
  have:=vu; rw[ĕ ua] at this; linarith
 have a1s:L/T=1/u:=by rw[hu]; field_simp
 have be5:1 ≤ u^14:=Β x8
 have a6b:(10:ℝ)^50 ≤ L:=ī (by linarith) hL
 have aem:∀ a:ℝ,(N:ℝ)^a=Ù (a*L):=by
  intro a; rw[ἂ K,Ŵ]
 have ac0:t=Ù (u*L):=by
  rw[hu,qc _ O.ne',ace,ϛ t8]
 have P:(N:ℝ)=Ù L:=by rw[acu,ϛ K]
 set k:ℕ:=⌈50*u⌉₊+100 with hk
 have hk2:2 ≤ k:=by omega
 have a6c:50*u+100 ≤ (k:ℝ):=by
  rw[hk]; push_cast; linarith[Ϡ (50*u)]
 have aza:(k:ℝ) ≤ 150*u:=by
  rw[hk]; push_cast
  have:=ἳ (show 0 ≤ 50*u by linarith)
  linarith
 have x1:(1:ℝ) ≤ k:=by linarith
 have hLk:10^19*(k:ℝ)^14 ≤ L:=by
  have D:(k:ℝ)^14 ≤ (150*u)^14:=Ĉ (by linarith) aza 14
  have G:(150*u)^14=150^14*u^14:=by ring
  have h3:(10:ℝ)^19*150^14 ≤ 10^50:=by norm_num
  have h4:=ą h3 (show (0:ℝ) ≤ u^14 by positivity)
  have h5:=î D (show (0:ℝ) ≤ 10^19 by norm_num)
  rw[G] at h5
  linarith
 have ash:(k:ℝ) ≤ (k:ℝ)^14:=by
  calc (k:ℝ)=(k:ℝ)^1:=(pow_one _).symm
   _ ≤ (k:ℝ)^14:=ὗ x1 (by norm_num)
 obtain ⟨s,C,uu,hs4,x9,a1t,hJ⟩:=alc k hk2
 have H:(1:ℝ) ≤ s:=by exact_mod_cast uu
 have asl:(s:ℝ) ≤ 4*(k:ℝ)^3:=by exact_mod_cast hs4
 set x:=(N:ℝ)^((49:ℝ)/100) with hx
 have U:x=Ù (49/100*L):=aem _
 have hx2:2 ≤ x:=by
  rw[U]; have:=ϓ (49/100*L); linarith
 set M:ℕ:=⌊x⌋₊ with hM
 have anp:(M:ℝ) ≤ x:=ὦ (by linarith)
 have ao3:x/2 ≤ M:=by
  have:=ᾨ x
  rw[ ←  hM] at this
  linarith
 have asm:(1:ℝ) ≤ M:=by linarith
 have w6:1 ≤ M:=by exact_mod_cast asm
 have xi:(0:ℝ)<M:=by linarith
 have anq:Ñ M ≤ 49/100*L:=by
  have:=ĥ xi anp
  rwa[U,ᾀ] at this
 have hM2:(M:ℝ)^2 ≤ Ù (98/100*L):=by
  calc (M:ℝ)^2 ≤ x^2:=Ĉ (by linarith) anp 2
   _=Ù (98/100*L):=by rw[U, ←  Ο]; congr 1; push_cast; ring
 have hMN:2*(M:ℝ)^2 ≤ N:=by
  rw[P]
  have D:Ù L=Ù (98/100*L)*Ù (2/100*L):=by
   rw[ ←  Į]; ring_nf
  have G:2 ≤ Ù (2/100*L):=by
   have:=ϓ (2/100*L); linarith
  rw[D]
  have:=î G (ĳ (98/100*L)).le
  linarith
 set p₀:ℕ:=⌈u⌉₊ with bdf
 have alf:u ≤ p₀:=Ϡ u
 have am2:(p₀:ℝ)<u+1:=ἳ (by linarith)
 have bbt:2 ≤ p₀:=by
  have:(2:ℝ)<p₀:=by linarith
  exact_mod_cast this.le
 have azc:p₀+1<k:=by
  have:((p₀+1:ℕ):ℝ)<k:=by push_cast; linarith
  exact_mod_cast this
 set w3:Fin k:=⟨p₀-1,by omega⟩ with at8
 set w4:Fin k:=⟨p₀,by omega⟩ with at9
 have hj:w3≠w4:=by
  intro h; have:=ĸ Fin.val h; simp[at8,at9] at this; omega
 have aua:w3.val+1=p₀:=by simp[at8]; omega
 have aub:w4.val+1=p₀+1:=by simp[at9]
 have alg:(w3.val:ℝ)+1=p₀:=by exact_mod_cast aua
 have alh:(w4.val:ℝ)+1=p₀+1:=by exact_mod_cast aub
 have aq4:5*((p₀:ℝ)+1) ≤ 6/1000*L:=by
  have:(p₀:ℝ)+1 ≤ k:=by
   have:((p₀+1:ℕ):ℝ) ≤ k:=by exact_mod_cast azc.le
   push_cast at this; exact this
  linarith
 set Λ:=1+Ñ (((s*M^k:ℕ):ℝ)) with hΛ
 have a6d:(1:ℝ) ≤ ((s*M^k:ℕ):ℝ):=by
  push_cast; exact qm H (Β asm)
 have azd:1 ≤ Λ:=by have:=ĵ a6d; linarith
 have a1u:Λ ≤ (k:ℝ)*L:=by
  rw[hΛ]
  push_cast
  rw[Ļ (by linarith) (by positivity),ń]
  have D:Ñ s ≤ s:=by
   have:=Ϲ (show (0:ℝ)<s by linarith); linarith
  have G:(k:ℝ)*Ñ M ≤ (k:ℝ)*(49/100*L):=
   î anq (by linarith)
  have be6:(k:ℝ)^3 ≤ (k:ℝ)^15:=ὗ x1 (by norm_num)
  have bdg:(1:ℝ) ≤ (k:ℝ)^15:=Β x1
  have hkL:=î hLk (show (0:ℝ) ≤ k by linarith)
  have e:(k:ℝ)*(10^19*(k:ℝ)^14)=10^19*(k:ℝ)^15:=by ring
  rw[e] at hkL
  linarith
 have aze:((s*M^(w3.val+1):ℕ):ℝ) ≤ ((s*M^k:ℕ):ℝ)∧
   ((s*M^(w4.val+1):ℕ):ℝ) ≤ ((s*M^k:ℕ):ℝ):=by
  constructor <;> push_cast <;> apply î _ (by linarith) <;>
   apply ὗ asm <;> omega
 have hNq:t ≤ (N:ℝ)^p₀:=by
  rw[ac0,P, ←  Ο]
  apply Ŏ.mpr
  exact ą alf O.le
 set X:=Icc (1:ℤ) M with hX
 set g₁:ℝ:=25*1*Λ with ao1
 set g₂:ℝ:=25*(1/(N:ℝ))*Λ with ao2
 set e:ℝ:=2*(s:ℝ)-k*(k+1)/2+1 with he
 set EM:ℝ:=(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e with hEM
 have a6e:EM=4*(s:ℝ)^2+2*s+2:=by
  rw[hEM,he]
  have:(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)=
    2*(s:ℝ)*(2*s-1)+k*(k+1):=by
   rw[Nat.cast_add,𝖄,ὁ (by omega)]; push_cast; ring
  rw[this]; ring
 set Q:ℝ:=(C+1)^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂) with hQ
 have azf:0<Λ:=by linarith only[azd]
 have hC1:0<C+1:=by linarith only[x9]
 have ahc:0<g₁:=by rw[ao1]; positivity
 have ahd:0<g₂:=by rw[ao2]; positivity
 have hA1:0<(C+1)^2:=Ķ hC1 2
 have hA2:(0:ℝ)<(4:ℝ)^k:=by positivity
 have hA3:(0:ℝ)<(s:ℝ)^(2*k):=Ķ (by linarith only[H]) _
 have hQ0:0<Q:=by rw[hQ]; exact Ŭ (Ŭ hA1 (Ŭ hA2 hA3)) (Ŭ ahc ahd)
 set δ:ℝ:=1/(400*(s:ℝ)^2) with uf
 have a6f:Ñ g₁=Ñ 25+Ñ Λ:=by
  rw[show g₁=25*Λ by rw[ao1]; ring,Ļ (by norm_num) azf.ne']
 have a6g:Ñ g₂=Ñ 25+Ñ Λ-L:=by
  rw[show g₂=25*Λ/N by rw[ao2]; ring,ἥ (by positivity) K.ne',
   Ļ (by norm_num) azf.ne',acu]
 have a1v:Ñ Q=2*Ñ (C+1)+k*Ñ 4+2*k*Ñ s+
   2*Ñ 25+2*Ñ Λ-L:=by
  rw[hQ,Ļ (Ŭ hA1 (Ŭ hA2 hA3)).ne' (Ŭ ahc ahd).ne',
   Ļ hA1.ne' (Ŭ hA2 hA3).ne',Ļ hA2.ne' hA3.ne',
   Ļ ahc.ne' ahd.ne',a6f,a6g,ń,ń,ń]
  push_cast; ring
 have abd:2*Ñ M+Ñ Q+L/100+4*(s:ℝ)^2*Ñ 3 ≤ 0:=by
  rw[a1v]
  have l4:Ñ 4 ≤ 3:=by
   have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith only[this]
  have l3:Ñ 3 ≤ 2:=by
   have:=Ϲ (show (0:ℝ)<3 by norm_num); linarith only[this]
  have l25:Ñ 25 ≤ 24:=by
   have:=Ϲ (show (0:ℝ)<25 by norm_num); linarith only[this]
  have ls:Ñ s ≤ 4*(k:ℝ)^3:=by
   have:=Ϲ (show (0:ℝ)<s by linarith only[H])
   linarith only[this,asl]
  have lΛ:Ñ Λ ≤ L/1000:=by
   refine (ag9 (by linarith only[azd])).trans ?_
   have D:Λ ≤ ((L/2000)^2):=by
    have a6h:(k:ℝ) ≤ L/(4*10^6):=by
     rw[Ĥ (by norm_num)]; linarith only[hLk,ash,x1]
    have G:=ą a6h O.le
    have e:L/(4*10^6)*L=(L/2000)^2:=by ring
    linarith only[G,e,a1u]
   have G:=ϝ D
   rw[ϰ (by linarith only[O])] at G
   linarith only[G]
  have hk4:(k:ℝ)^4 ≤ (k:ℝ)^14:=ὗ x1 (by norm_num)
  have hk6:(k:ℝ)^6 ≤ (k:ℝ)^14:=ὗ x1 (by norm_num)
  have hs2:(s:ℝ)^2 ≤ 16*(k:ℝ)^6:=by
   have:=Ĉ (by linarith only[H]) asl 2
   have e:(4*(k:ℝ)^3)^2=16*(k:ℝ)^6:=by ring
   linarith only[this,e]
  have hks:(k:ℝ)*Ñ s ≤ (k:ℝ)*(4*(k:ℝ)^3):=
   î ls (by linarith only[x1])
  have a6i:=ĵ (show (1:ℝ) ≤ 3 by norm_num)
  have a1w:(s:ℝ)^2*Ñ 3 ≤ 16*(k:ℝ)^6*2:=
   Ď hs2 l3 a6i (by positivity)
  have a6j:(k:ℝ)*Ñ 4 ≤ (k:ℝ)*3:=
   î l4 (by linarith only[x1])
  have a6k:(k:ℝ)*(4*(k:ℝ)^3)=4*(k:ℝ)^4:=by ring
  linarith only[a1t,a6j,hks,a6k,l25,lΛ,a1w,hk4,hk6,ash,x1,hLk,anq,O]
 have ahu:0<δ:=by rw[uf]; positivity
 have a6l:δ ≤ 1/400:=by
  rw[uf,ħ (by positivity) (by norm_num)]
  have:=Β (n:=2) H
  linarith only[this]
 have a6m:(N:ℝ)*(2*|t| *((M:ℝ)^2/N)^(k+1)) ≤ 2:=by
  have D:(M:ℝ)^2/N ≤ Ù (-(2/100*L)):=by
   rw[ĕ K,P, ←  Į]
   refine hM2.trans (ϐ ?_)
   congr 1; ring
  have G:((M:ℝ)^2/N)^(k+1) ≤ Ù (-(2/100*L))^(k+1):=
   Ĉ (by positivity) D _
  rw[ ←  Ο] at G
  rw[Ċ t8]
  have h3:(N:ℝ)*t *Ù (((k+1:ℕ):ℝ)*-(2/100*L)) ≤ 1:=by
   rw[P,ac0, ←  Į, ←  Į]
   apply ῤ.mpr
   push_cast
   have:=ą a6c O.le
   linarith only[this,O]
  calc (N:ℝ)*(2*t *((M:ℝ)^2/N)^(k+1))
     ≤  (N:ℝ)*(2*t *Ù (((k+1:ℕ):ℝ)*-(2/100*L))):=by
        apply î _ K.le
        exact î G (by positivity)
   _=2*((N:ℝ)*t *Ù (((k+1:ℕ):ℝ)*-(2/100*L))):=by ring
   _ ≤ 2:=by linarith only[h3]
 have au3:2+2*(M:ℝ)^2 ≤ 2/3*Ù ((1-δ)*L):=by
  have D:Ù ((1-δ)*L)>=Ù (98/100*L)*10:=by
   have G:(1-δ)*L>=98/100*L+175/10000*L:=by
    have:=ą a6l O.le
    linarith only[this]
   have h3:Ù (175/10000*L)>=10:=by
    have:=ϓ (175/10000*L); linarith only[this,a6b]
   calc Ù ((1-δ)*L)>=Ù (98/100*L+175/10000*L):=
         Ŏ.mpr G
    _=Ù (98/100*L)*Ù (175/10000*L):=Į _ _
    _ ≥ Ù (98/100*L)*10:=
        î h3 (ĳ _).le
  have h4:1 ≤ Ù (98/100*L):=qe (by positivity)
  linarith only[D,h4,hM2]
 have a6n:(1/10^18)*(Ñ N/Ñ t)^6 ≤ δ:=by
  rw[ ←  acu, ←  ace,a1s,uf,one_div_pow,one_div_mul_one_div]
  have hs2:(s:ℝ)^2 ≤ 16*150^6*u^6:=by
   have D:(s:ℝ) ≤ 4*(150*u)^3:=
    asl.trans (î
     (Ĉ (by linarith only[x1]) aza 3) (by norm_num))
   have G:=Ĉ (by linarith only[H]) D 2
   have e:(4*(150*u)^3)^2=16*150^6*u^6:=by ring
   linarith only[G,e]
  apply Ἴ (by positivity)
  have h3:(400:ℝ)*(16*150^6) ≤ 10^18:=by norm_num
  have h4:=ą h3 (show (0:ℝ) ≤ u^6 by positivity)
  linarith only[h4,hs2]
 have uq:Ù ((1-δ)*L) ≤ 
   (N:ℝ)^(1-(1/10^18)*(Ñ N/Ñ t)^6):=by
  rw[aem]
  apply Ŏ.mpr
  have:=ą a6n O.le
  linarith only[this]
 have hJM:(J k s (Icc (1:ℤ) M):ℝ) ≤ (C+1)*(M:ℝ)^e:=by
  have D:=hJ M w6
  have hMe:0 ≤ (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=Ἀ xi.le _
  rw[he]
  have e2:(C+1)*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)=
    C*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)+
     (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by ring
  linarith only[D,hMe,e2]
 have hYn:∀ n∈Ioc N V,
   (∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s) ≤ 
    (M:ℝ)^EM*Q:=by
  intro n hn
  rw[ᾬ] at hn
  have hnR:(N:ℝ)<n:=by exact_mod_cast hn.1
  have ao4:(n:ℝ) ≤ 2*N:=by exact_mod_cast (ī hn.2 hN')
  obtain ⟨a0,a1,a2,a3⟩:=𝓐 (s:=s) (M:=M) w3 t8 O K P ac0 U hx2
   ao3 H hnR ao4 hu2 (by rw[alg]; exact alf) (by rw[alg]; linarith only[am2])
   (by rw[alg]; linarith only[aq4])
  obtain ⟨b0,b1,b2,b3⟩:=𝓐 (s:=s) (M:=M) w4 t8 O K P ac0 U hx2
   ao3 H hnR ao4 hu2 (by rw[alh]; linarith only[alf]) (by rw[alh]; linarith only[am2])
   (by rw[alh]; exact aq4)
  have hB1:|ı t k n w3| ≤ 1:=by
   refine a3.trans ?_
   rw[ō (by positivity),aua]
   exact hNq
  have hB2:|ı t k n w4| ≤ 1/(N:ℝ):=by
   refine b3.trans ?_
   rw[aub,Ὓ,ħ (by positivity) K,Œ]
   exact ą hNq K.le
  have ajh:=𝓩 (s*M^(w3.val+1)) a0 a1 a2 hB1 aze.1
  have aji:=𝓩 (s*M^(w4.val+1)) b0 b1 b2 hB2 aze.2
  rw[ ←  hΛ] at ajh aji
  exact a1q k s M uu w6 (ı t k n) hC1.le hJM w3 w4 hj ahc.le ahd.le ajh aji
 set Yb:ℝ:=Ù ((EM*Ñ M+Ñ Q)/(2*s)) with hYb
 have azg:Ñ ((M:ℝ)^EM*Q)=EM*Ñ M+Ñ Q:=by
  rw[Ļ (Ἆ xi _).ne' hQ0.ne',oj xi]
 have a6o:∀ n∈Ioc N V,
   ∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖^(2*s) ≤ Yb:=by
  intro n hn
  set Yv:=∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖^(2*s) with hYv
  have a6p:0 ≤ Yv:=ŧ λ _ _ ↦ by positivity
  rcases a6p.eq_or_lt with h0 | tj
  ·rw[ ←  h0]; exact (ĳ _).le
  ·have D:=ĥ (Ķ tj _) (hYn n hn)
   rw[ń,azg] at D
   have G:Ñ Yv ≤ (EM*Ñ M+Ñ Q)/(2*s):=by
    rw[Ĥ (by positivity)]; push_cast at D; linarith only[D]
   calc Yv=Ù (Ñ Yv):=(ϛ tj).symm
    _ ≤ Yb:=Ŏ.mpr G
 set Z:=∑ n∈Ioc N V,∑ m∈X,‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖ with hZ
 have a1x:=asj s uu (Ioc N V) X
  (λ n m ↦ ‖W k X (λ j ↦ ı t k n j*(m:ℝ)^(j.val+1))‖) (λ _ _ ↦ ċ _)
  Yb a6o
 have aq5:((Ioc N V).card:ℝ) ≤ N:=by
  rw[rz]; exact_mod_cast (by omega:V-N ≤ N)
 have ag8:(X.card:ℝ)=M:=by rw[hX,ᾴ]; simp
 have azh:Z^(2*s) ≤ ((N:ℝ)*M)^(2*s-1)*((N:ℝ)*Yb):=by
  refine a1x.trans ?_
  rw[ag8]
  apply Ď (Ĉ (Ģ (Ĝ _) xi.le)
   (ą aq5 xi.le) _)
   (ą aq5 (ĳ _).le)
   (Ģ (Ĝ _) (ĳ _).le)
   (ἶ (Ģ K.le xi.le) _)
 have a6q:Z ≤ Ù ((1-δ)*L+2*Ñ M-Ñ 3):=by
  have hZ0:0 ≤ Z:=ŧ λ _ _ ↦ ŧ λ _ _ ↦ ċ _
  rcases hZ0.eq_or_lt with h0 | tj
  ·rw[ ←  h0]; exact (ĳ _).le
  have D:=ĥ (Ķ tj _) azh
  rw[ń,Ļ (by positivity) (by positivity),ń,
   Ļ K.ne' xi.ne',Ļ K.ne' (ĳ _).ne',
   ᾀ, ←  acu] at D
  have xc:(0:ℝ)<s:=by linarith only[H]
  have azi:(1-δ)*L+2*Ñ M-Ñ 3-
    (((2*s-1:ℕ):ℝ)*(L+Ñ M)+(L+(EM*Ñ M+Ñ Q)/(2*s)))/
     ((2*s:ℕ):ℝ)=
    -(2*Ñ M+Ñ Q+L/100+4*(s:ℝ)^2*Ñ 3)/
     (4*(s:ℝ)^2):=by
   rw[a6e,uf,ὁ (by omega)]
   push_cast
   field_simp
   ring
  have hdiv:0 ≤ -(2*Ñ M+Ñ Q+L/100+4*(s:ℝ)^2*Ñ 3)/
    (4*(s:ℝ)^2):=Ū (by linarith only[abd]) (by positivity)
  have G:Ñ Z ≤ (((2*s-1:ℕ):ℝ)*(L+Ñ M)+
    (L+(EM*Ñ M+Ñ Q)/(2*s)))/((2*s:ℕ):ℝ):=by
   rw[Ĥ (by positivity)]
   push_cast at D ⊢
   linarith only[D]
  have a1y:Ñ Z ≤ (1-δ)*L+2*Ñ M-Ñ 3:=by
   linarith only[G,azi,hdiv]
  calc Z=Ù (Ñ Z):=(ϛ tj).symm
   _ ≤ _:=Ŏ.mpr a1y
 have hS:=a56 t k M N V w6 hN' hMN
 have a6r:∑ n∈Ioc N V,(n:ℂ)^(-((t:ℂ)*Ὠ))=∑ n∈Ioc N V,æ (ψ t n):=by
  apply û rfl
  intro n hn
  rw[ᾬ] at hn
  exact ᾐ t (by omega)
 rw[a6r]
 have hZM:Z/(M:ℝ)^2 ≤ Ù ((1-δ)*L)/3:=by
  rw[ĕ (by positivity)]
  refine a6q.trans (ϐ ?_)
  rw[Real.exp_sub,Į,ϛ (by norm_num:(0:ℝ)<3),
   show 2*Ñ M=Ñ ((M:ℝ)^2) by rw[ń]; push_cast; ring,
   ϛ (by positivity)]
  ring
 linarith only[hS,hZM,a6m,au3,uq]
lemma afw (t:ℝ) (N j:ℕ) (k:j ≤ 2*N):
  ‖∑ n∈Ioc N j,(n:ℂ)^(-((t:ℂ)*Ὠ))‖ ≤ N:=by
 refine (ŀ _ _).trans ?_
 have h:∀ n∈Ioc N j,‖(n:ℂ)^(-((t:ℂ)*Ὠ))‖=1:=by
  intro n p
  rw[ᾬ] at p
  rw[ᾐ t (by omega),Η]
 rw[û rfl h,ķ,Ł,ĝ,rz]
 exact_mod_cast (by omega:j-N ≤ N)
lemma aq6:Ë.𝖜 6 14:=by
 refine ⟨1/10^18,by positivity,10^50,⌈Ù 2000⌉₊,0,λ t _ N N' hN F D ↦ ?_⟩
 have M:Ù 2000 ≤ N:=Nat.ceil_le.mp hN
 have O:(2:ℝ) ≤ N:=by
  have:=ϓ (2000:ℝ); linarith
 have S:2 ≤ N:=by exact_mod_cast O
 have K:(0:ℝ)<N:=by linarith
 have t8:0<t:=by linarith
 set L:=Ñ N with acu
 set T:=Ñ t with P
 have vc:0<L:=ϑ (by linarith)
 have hLT:L<T:=ϵ K F
 have U:0<T:=by linarith
 have bb8:2000 ≤ L:=by
  have h2:=ĥ (ĳ _) M
  rwa[ᾀ] at h2
 set A:=L/T with Y
 have Q:0<A:=Ἅ vc U
 have X:A ≤ 1:=by rw[Y,ō U]; linarith
 have bdh:A^6 ≤ 1:=pow_le_one₀ Q.le X
 have G:∀ a:ℝ,(N:ℝ)^a=Ù (a*L):=by
  intro a; rw[ἂ K,Ŵ]
 have hE1:1 ≤ Ù (10^50/A^14):=qe (by positivity)
 have W:0 ≤ (N:ℝ)^(1-1/10^18*A^6):=Ἀ K.le _
 have J:∀ B:ℝ,B ≤ (N:ℝ)^(1-1/10^18*A^6) → 
   B ≤ Ù (10^50/A^14)*(N:ℝ)^(1-1/10^18*A^6):=by
  intro B hB
  nlinarith
 by_cases C:A ≤ 9/20
 ·by_cases u5:10^50*(T/L)^14 ≤ L
  ·exact J _ (aly S F D C u5)
  ·
   push Not at u5
   refine (afw t N N' D).trans ?_
   have H:(T/L)^14=1/A^14:=by rw[Y,ἀ,ἀ]; field_simp
   have h1:(N:ℝ)=(N:ℝ)^(1/10^18*A^6)*(N:ℝ)^(1-1/10^18*A^6):=by
    rw[ ←  œ K]; norm_num
   have h2:(N:ℝ)^(1/10^18*A^6) ≤ Ù (10^50/A^14):=by
    rw[G]
    apply Ŏ.mpr
    have:10^50/A^14=10^50*(T/L)^14:=by rw[H]; ring
    rw[this]
    nlinarith
   calc (N:ℝ)=(N:ℝ)^(1/10^18*A^6)*(N:ℝ)^(1-1/10^18*A^6):=h1
    _ ≤ _:=ą h2 W
 ·
  push Not at C
  apply J
  have V:(1024:ℝ) ≤ t:=by
   have:(1024:ℝ) ≤ N:=by
    have:=ϓ (2000:ℝ); linarith
   linarith
  refine (ald V (by omega) F D).trans ?_
  have zr:å N=Ù (L/2):=by
   rw[Ἵ,G]; ring_nf
  have Z:t^((1:ℝ)/5)=Ù (T/5):=by
   rw[ἂ t8, ←  P]; ring_nf
  have H:T ≤ 20/9*L:=by
   have:=C; rw[Y,Ά U] at this; linarith
  rw[zr,Z,G]
  have h64:(64:ℝ) ≤ Ù (L/25):=by
   have:=ϓ (L/25); linarith
  calc 64*Ù (L/2)*Ù (T/5)
     ≤  Ù (L/25)*Ù (L/2)*Ù (T/5):=by
        gcongr
   _=Ù (L/25+L/2+T/5):=by rw[ ←  Į, ←  Į]
   _ ≤ Ù ((1-1/10^18*A^6)*L):=by
       apply Ŏ.mpr
       nlinarith
end Ì
lemma Ì.ao5:È.Ų:=
 Ë.aft (by norm_num) Ì.aq6
end

open Filter

namespace OMA_Erdos1095_R1_H2

/-- `θ(x + h) - θ(x)` is at most the number of primes in `(x, x + h]` times `log (x + h)`. -/
theorem theta_sub_le_card_mul_log {x h : ℝ} (hx : 1 ≤ x) (h0 : 0 ≤ h) :
    Chebyshev.theta (x + h) - Chebyshev.theta x ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime).card : ℝ) * Real.log (x + h) := by
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have e : Chebyshev.theta (x + h) - Chebyshev.theta x =
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊x⌋₊) hfl]
    ring
  rw [e]
  have hle : ∀ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime,
      Real.log p ≤ Real.log (x + h) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    apply Real.log_le_log (by exact_mod_cast hp.2.pos)
    exact (Nat.le_floor_iff (by linarith)).1 hp.1.2
  calc _ ≤ ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime, Real.log (x + h) :=
        Finset.sum_le_sum hle
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The harmonic sum up to `n` is at least `log (n + 1)`. -/
theorem log_le_sum_inv (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ)) := by
  have := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

/-- The multiplier `w ∈ (1, W]` and the prime `p` in `(k/w, (k + k^{3/4})/w]` give `u = w p`. -/
theorem main
    (hS : ∃ θ : ℝ, θ < 2 / 3 ∧ ∃ X : ℝ, ∀ k h : ℝ, X ≤ k → k ^ θ ≤ h → h ≤ k →
      3 * h / 8 ≤ Chebyshev.theta (k + h) - Chebyshev.theta k) :
    OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2 := by
  obtain ⟨θ₀, hθ₀, X, hX⟩ := hS
  set θ := max θ₀ 0 with hθdef
  have hθ0 : 0 ≤ θ := le_max_right _ _
  have hθ : θ < 2 / 3 := max_lt hθ₀ (by norm_num)
  refine ⟨3 / 640, by norm_num, ?_⟩
  have ev1 : ∀ᶠ k : ℕ in atTop, Real.exp 80 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have ev2 : ∀ᶠ k : ℕ in atTop, max X 1 ≤ (k : ℝ) ^ (39 / 40 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [ev1, ev2] with k hk1 hk2
  set K : ℝ := (k : ℝ) with hKdef
  have hK1 : 1 ≤ K := le_trans (Real.one_le_exp (by norm_num)) hk1
  have hK0 : 0 < K := by linarith
  have hL : 80 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le hK0]; exact hk1
  -- rpow facts
  have rp : ∀ a b : ℝ, K ^ a * K ^ b = K ^ (a + b) := fun a b => (Real.rpow_add hK0 a b).symm
  have mono : ∀ a b : ℝ, a ≤ b → K ^ a ≤ K ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hK1 hab
  have e40 : K ^ (1 / 40 : ℝ) * K ^ (39 / 40 : ℝ) = K := by
    rw [rp]; norm_num
  have h34 : K ^ (3 / 4 : ℝ) ≤ K := by
    calc K ^ (3 / 4 : ℝ) ≤ K ^ (1 : ℝ) := mono _ _ (by norm_num)
      _ = K := Real.rpow_one K
  have h40_39 : K ^ (1 / 40 : ℝ) ≤ K ^ (39 / 40 : ℝ) := mono _ _ (by norm_num)
  have h34_39 : K ^ (3 / 4 : ℝ) ≤ K ^ (39 / 40 : ℝ) := mono _ _ (by norm_num)
  have hθ40 : K ^ θ * K ^ (1 / 40 : ℝ) ≤ K ^ (3 / 4 : ℝ) := by
    rw [rp]; exact mono _ _ (by linarith)
  have hpos40 : 0 < K ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos hK0 _
  have hpos39 : 0 < K ^ (39 / 40 : ℝ) := Real.rpow_pos_of_pos hK0 _
  have hpos34 : 0 < K ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hK0 _
  have hposθ : 0 < K ^ θ := Real.rpow_pos_of_pos hK0 _
  set W := ⌊K ^ (1 / 40 : ℝ)⌋₊ with hWdef
  set P : ℕ → Finset ℕ := fun w =>
    (Finset.Ioc ⌊K / w⌋₊ ⌊K / w + K ^ (3 / 4 : ℝ) / w⌋₊).filter Nat.Prime with hPdef
  set S := (Finset.Ioc 1 W).sigma P with hSdef
  -- facts about w
  have wfacts : ∀ w ∈ Finset.Ioc 1 W, (2 : ℝ) ≤ w ∧ (w : ℝ) ≤ K ^ (1 / 40 : ℝ) := by
    intro w hw
    rw [Finset.mem_Ioc] at hw
    refine ⟨by exact_mod_cast hw.1, ?_⟩
    exact (Nat.le_floor_iff (Real.rpow_nonneg hK0.le _)).1 hw.2
  -- facts about p
  have pfacts : ∀ w ∈ Finset.Ioc 1 W, ∀ p ∈ P w, p.Prime ∧ K < (w : ℝ) * p ∧
      (w : ℝ) * p ≤ K + K ^ (3 / 4 : ℝ) ∧ K ^ (39 / 40 : ℝ) < p := by
    intro w hw p hp
    obtain ⟨hw2, hwK⟩ := wfacts w hw
    have hw0 : (0 : ℝ) < w := by linarith
    simp only [hPdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    rw [Nat.floor_lt (by positivity)] at h1
    rw [Nat.le_floor_iff (by positivity)] at h2
    rw [div_lt_iff₀ hw0] at h1
    have h2' : (w : ℝ) * p ≤ K + K ^ (3 / 4 : ℝ) := by
      rw [← add_div, le_div_iff₀ hw0] at h2; linarith
    refine ⟨hpr, by linarith, h2', ?_⟩
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    by_contra hcon
    push Not at hcon
    have : (w : ℝ) * p ≤ K ^ (1 / 40 : ℝ) * K ^ (39 / 40 : ℝ) :=
      mul_le_mul hwK hcon hp0 hpos40.le
    rw [e40] at this
    linarith
  refine ⟨S.image (fun q => q.1 * q.2), ?_, ?_⟩
  · -- the count
    have hinj : Set.InjOn (fun q : (_ : ℕ) × ℕ => q.1 * q.2) (S : Set ((_ : ℕ) × ℕ)) := by
      rintro ⟨w₁, p₁⟩ hq₁ ⟨w₂, p₂⟩ hq₂ heq
      simp only [hSdef, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hq₁ hq₂
      simp only at heq
      obtain ⟨hpr₁, -, -, hbig₁⟩ := pfacts w₁ hq₁.1 p₁ hq₁.2
      obtain ⟨hpr₂, -, -, hbig₂⟩ := pfacts w₂ hq₂.1 p₂ hq₂.2
      obtain ⟨hw₂2, hw₂K⟩ := wfacts w₂ hq₂.1
      have hdvd : p₁ ∣ w₂ * p₂ := ⟨w₁, by rw [← heq, mul_comm]⟩
      rcases (Nat.Prime.dvd_mul hpr₁).1 hdvd with h | h
      · exfalso
        have hle : p₁ ≤ w₂ := Nat.le_of_dvd (by have := (Finset.mem_Ioc.1 hq₂.1).1; omega) h
        have : (p₁ : ℝ) ≤ w₂ := by exact_mod_cast hle
        linarith
      · have hpp : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hpr₁ hpr₂).1 h
        subst hpp
        have hw : w₁ = w₂ := Nat.eq_of_mul_eq_mul_right hpr₁.pos heq
        subst hw
        rfl
    rw [Finset.card_image_of_injOn hinj, hSdef, Finset.card_sigma]
    push_cast
    set L := Real.log K with hLdef
    have hL0 : 0 < L := by linarith
    set c : ℝ := 3 * K ^ (3 / 4 : ℝ) / (8 * L) with hcdef
    have hterm : ∀ w ∈ Finset.Ioc 1 W, c * (1 / (w : ℝ)) ≤ ((P w).card : ℝ) := by
      intro w hw
      obtain ⟨hw2, hwK⟩ := wfacts w hw
      have hw0 : (0 : ℝ) < w := by linarith
      have hx1 : K ^ (39 / 40 : ℝ) ≤ K / w := by
        rw [le_div_iff₀ hw0]
        calc K ^ (39 / 40 : ℝ) * w ≤ K ^ (39 / 40 : ℝ) * K ^ (1 / 40 : ℝ) :=
              mul_le_mul_of_nonneg_left hwK hpos39.le
          _ = K := by rw [mul_comm]; exact e40
      have hXx : X ≤ K / w := le_trans (le_trans (le_max_left _ _) hk2) hx1
      have h1x : 1 ≤ K / w := le_trans (le_trans (le_max_right _ _) hk2) hx1
      have hKw : K / w ≤ K := div_le_self hK0.le (by linarith)
      have hθh : (K / w) ^ θ₀ ≤ K ^ (3 / 4 : ℝ) / w := by
        calc (K / w) ^ θ₀ ≤ (K / w) ^ θ := Real.rpow_le_rpow_of_exponent_le h1x (le_max_left _ _)
          _ ≤ K ^ θ := Real.rpow_le_rpow (by linarith) hKw hθ0
          _ ≤ K ^ (3 / 4 : ℝ) / w := by
            rw [le_div_iff₀ hw0]
            calc K ^ θ * w ≤ K ^ θ * K ^ (1 / 40 : ℝ) := mul_le_mul_of_nonneg_left hwK hposθ.le
              _ ≤ _ := hθ40
      have hhx : K ^ (3 / 4 : ℝ) / w ≤ K / w := div_le_div_of_nonneg_right h34 hw0.le
      have hmain := hX (K / w) (K ^ (3 / 4 : ℝ) / w) hXx hθh hhx
      have hcnt := theta_sub_le_card_mul_log h1x (le_of_lt (div_pos hpos34 hw0))
      have hsum_le : K / w + K ^ (3 / 4 : ℝ) / w ≤ K := by
        rw [← add_div, div_le_iff₀ hw0]; nlinarith
      have hpos_sum : 0 < K / w + K ^ (3 / 4 : ℝ) / w := by positivity
      have hlog : Real.log (K / w + K ^ (3 / 4 : ℝ) / w) ≤ L := Real.log_le_log hpos_sum hsum_le
      have hcard0 : (0 : ℝ) ≤ ((P w).card : ℝ) := Nat.cast_nonneg _
      have key : 3 * (K ^ (3 / 4 : ℝ) / w) / 8 ≤ ((P w).card : ℝ) * L :=
        le_trans hmain (le_trans hcnt (mul_le_mul_of_nonneg_left hlog hcard0))
      rw [hcdef, div_mul_div_comm, div_le_iff₀ (by positivity)]
      have hA : K ^ (3 / 4 : ℝ) / w * w = K ^ (3 / 4 : ℝ) := div_mul_cancel₀ _ hw0.ne'
      have h8 := mul_le_mul_of_nonneg_right key hw0.le
      nlinarith
    have hsum1 : c * ∑ w ∈ Finset.Ioc 1 W, (1 / (w : ℝ)) ≤ ∑ w ∈ Finset.Ioc 1 W, ((P w).card : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hW1 : 1 ≤ W := by
      rw [hWdef, Nat.le_floor_iff (Real.rpow_nonneg hK0.le _)]
      push_cast
      exact Real.one_le_rpow hK1 (by norm_num)
    have hharm : Real.log ((W : ℝ) + 1) - 1 ≤ ∑ w ∈ Finset.Ioc 1 W, (1 / (w : ℝ)) := by
      have h := log_le_sum_inv W
      rw [← Finset.add_sum_Ioc_eq_sum_Icc hW1] at h
      simp only [Nat.cast_one, div_one] at h
      linarith
    have hWlog : L / 40 ≤ Real.log ((W : ℝ) + 1) := by
      have hlt : K ^ (1 / 40 : ℝ) < (W : ℝ) + 1 := Nat.lt_floor_add_one _
      have := Real.log_le_log hpos40 hlt.le
      rw [Real.log_rpow hK0] at this
      linarith
    have hc0 : 0 ≤ c := by positivity
    have hfin : 3 / 640 * K ^ (3 / 4 : ℝ) ≤ c * (L / 40 - 1) := by
      rw [hcdef]
      have : 3 * K ^ (3 / 4 : ℝ) / (8 * L) * (L / 40 - 1) =
          3 * K ^ (3 / 4 : ℝ) / 320 - 3 * K ^ (3 / 4 : ℝ) / (8 * L) := by
        field_simp
        ring
      rw [this]
      have : 3 * K ^ (3 / 4 : ℝ) / (8 * L) ≤ 3 * K ^ (3 / 4 : ℝ) / 640 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    calc 3 / 640 * K ^ (3 / 4 : ℝ) ≤ c * (L / 40 - 1) := hfin
      _ ≤ c * ∑ w ∈ Finset.Ioc 1 W, (1 / (w : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ _ := hsum1
  · intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨⟨w, p⟩, hq, rfl⟩ := hu
    simp only [hSdef, Finset.mem_sigma] at hq
    obtain ⟨hpr, hlo, hhi, hbig⟩ := pfacts w hq.1 p hq.2
    obtain ⟨hw2, hwK⟩ := wfacts w hq.1
    have hw2n : 2 ≤ w := (Finset.mem_Ioc.1 hq.1).1
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    rw [hKdef] at hlo hhi hwK
    refine ⟨show k < w * p by exact_mod_cast hlo, by push_cast; exact hhi, p, w, hpr, ?_, hw2n, hwK, rfl, ?_⟩
    · have : (p : ℝ) ≤ k := by nlinarith
      exact_mod_cast this
    · -- k / p = w - 1
      have hlo' : (w - 1) * p ≤ k := by
        have : ((w - 1 : ℕ) : ℝ) * p ≤ k := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          nlinarith
        exact_mod_cast this
      have hhi' : k < (w - 1 + 1) * p := by
        rw [Nat.sub_add_cancel (by omega)]
        exact_mod_cast hlo
      rw [Nat.div_eq_of_lt_le hlo' hhi']
      omega

end OMA_Erdos1095_R1_H2

theorem e1095_sol_h2 : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H2 :=
  OMA_Erdos1095_R1_H2.main (È.aen Ì.ao5 É.aql Â.ar6)
end OMAWrap_H2

theorem OMA.solution : type_of% @Erdos1095.erdos_1095.variants.lower_solved :=
  OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.main
    e1095_sol_h1
    e1095_sol_h2
    e1095_sol_h3
