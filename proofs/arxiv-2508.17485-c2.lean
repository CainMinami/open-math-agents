import OMAStatements.S_arxiv_2508_17485_c2
import Mathlib

/-!
Proof of arxiv-2508.17485-c2. Source of the statement and of the idea (the groups of rational maps between elliptic
curves are interpretable in ℂ(t), and complex multiplication is read off from divisibility by two in them):
T. Scanlon, Decidability of some complicated structures definable in ℂ(t), Section 3,
https://arxiv.org/abs/2508.17485

The argument as carried out here. Write D = t³ + a t + b and let L = ℂ(t)(w), w² = D, be the function field of E.
1. An elliptic curve over ℂ has no nonconstant point over ℂ(t) (descent on four squares in a pencil of polynomials).
   Hence every point of E'(L) is a constant plus an odd point (X, Y w) with X, Y in ℂ(t) and D Y² = f(X).
   In particular the constants are defined by ∃ y, y² = x³ - x, and E, E' are isogenous exactly when
   D Y² = f(X) has a solution with X not constant.
2. The degree h(X) of the x-coordinate is a height on odd points: h(2P) = 4 h(P) exactly, h(P) = 0 only for
   constants, and h(P + η) + h(P - η) ≤ 2 h(P) + 2 for the generic point η = (t, w).
3. If for every odd P one of 2P, 2(P + η) lies in 4 E(L), then descent on the height shows that every rational map
   is n η + constant. The converse is immediate. So E has complex multiplication exactly when some odd P has
   2P and 2(P + η) both outside 4 E(L), and this is a first-order condition on a, b and t by the duplication and
   addition formulas.
-/

section PolyPart
open Polynomial

lemma sq_of_coprime_mul {A B c : ℂ[X]} (h : IsCoprime A B) (he : A * B = c ^ 2) : ∃ s, A = s ^ 2 := by
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' h he
  obtain ⟨r, hr, hr'⟩ := isUnit_iff.mp u.isUnit
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 2)
  exact ⟨C s * d, by rw [mul_pow, ← C_pow, hs, hr', ← hu]; ring⟩

lemma sq_C_mul {A : ℂ[X]} (r : ℂ) (h : ∃ s, A = s ^ 2) : ∃ s, C r * A = s ^ 2 := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 2)
  exact ⟨C s * d, by rw [mul_pow, ← C_pow, hs]⟩

lemma coprime_lin {u v : ℂ[X]} (h : IsCoprime u v) (r s r' s' : ℂ) (hd : r * s' - s * r' ≠ 0) :
    IsCoprime (C r * u + C s * v) (C r' * u + C s' * v) := by
  obtain ⟨x, y, hxy⟩ := h
  have hk : C (r * s' - s * r')⁻¹ * (C r * C s' - C s * C r') = (1 : ℂ[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ hd, C_1]
  refine ⟨C (r * s' - s * r')⁻¹ * (x * C s' - y * C r'), C (r * s' - s * r')⁻¹ * (y * C r - x * C s), ?_⟩
  linear_combination (C (r * s' - s * r')⁻¹ * (C r * C s' - C s * C r')) * hxy + hk

/-- four squares in a pencil -/
lemma squares_descent : ∀ n : ℕ, ∀ (u v : ℂ[X]) (l : ℂ), l ≠ 0 → l ≠ 1 → IsCoprime u v →
    max u.natDegree v.natDegree ≤ n → (∃ a, u = a ^ 2) → (∃ b, v = b ^ 2) → (∃ c, u - v = c ^ 2) →
    (∃ d, u - C l * v = d ^ 2) → u.natDegree = 0 ∧ v.natDegree = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v l hl0 hl1 huv hn ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    have hab : IsCoprime a b := by
      rw [ha, hb] at huv
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).1 huv
    have dau : u.natDegree = 2 * a.natDegree := by rw [ha, natDegree_pow]
    have dbv : v.natDegree = 2 * b.natDegree := by rw [hb, natDegree_pow]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · omega
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq l (by norm_num : 0 < 2)
    have m0 : μ ≠ 0 := by rintro rfl; exact hl0 (by rw [← hμ]; ring)
    have m1 : 1 - μ ≠ 0 := by
      intro h; apply hl1; rw [← hμ]; linear_combination (-1 - μ) * h
    have m2 : 1 + μ ≠ 0 := by
      intro h; apply hl1; rw [← hμ]; linear_combination (μ - 1) * h
    have c1 : IsCoprime (C 1 * a + C 1 * b) (C 1 * a + C (-1) * b) := coprime_lin hab _ _ _ _ (by norm_num)
    have c2 : IsCoprime (C 1 * a + C μ * b) (C 1 * a + C (-μ) * b) := coprime_lin hab _ _ _ _ (by
      intro h; apply m0; linear_combination (-1/2) * h)
    have e1 : (C 1 * a + C 1 * b) * (C 1 * a + C (-1) * b) = c ^ 2 := by
      rw [← hc, ha, hb]; simp only [C_1, C_neg]; ring
    have e2 : (C 1 * a + C μ * b) * (C 1 * a + C (-μ) * b) = d ^ 2 := by
      rw [← hd, ha, hb, ← hμ]; simp only [C_1, C_neg, C_pow]; ring
    have s1 := sq_of_coprime_mul c1 e1
    have s2 := sq_of_coprime_mul c1.symm (by rw [mul_comm, e1])
    have s3 := sq_of_coprime_mul c2 e2
    have s4 := sq_of_coprime_mul c2.symm (by rw [mul_comm, e2])
    have t1 := sq_C_mul ((1 - μ) / 2) s1
    have t2 := sq_C_mul (-(1 + μ) / 2) s2
    have t4 := sq_C_mul ((1 - μ) / (1 + μ)) s3
    have hdeg : ∀ r s : ℂ, (C r * a + C s * b).natDegree ≤ max a.natDegree b.natDegree := fun r s =>
      (natDegree_add_le _ _).trans (max_le_max (natDegree_C_mul_le _ _) (natDegree_C_mul_le _ _))
    have eU : C ((1 - μ) / 2) * (C 1 * a + C 1 * b) = C ((1 - μ) / 2) * a + C ((1 - μ) / 2) * b := by
      rw [C_1]; ring
    have eV : C (-(1 + μ) / 2) * (C 1 * a + C (-1) * b) = C (-(1 + μ) / 2) * a + C ((1 + μ) / 2) * b := by
      rw [C_1, show -(1 + μ) / 2 = -((1 + μ) / 2) by ring]; simp only [C_neg, C_1]; ring
    have key := ih (max a.natDegree b.natDegree) (by omega)
      (C ((1 - μ) / 2) * (C 1 * a + C 1 * b)) (C (-(1 + μ) / 2) * (C 1 * a + C (-1) * b))
      (((1 - μ) / (1 + μ)) ^ 2) (pow_ne_zero 2 (div_ne_zero m1 m2)) (by
        intro h
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 m2)] at h
        apply m0; linear_combination (-1/4) * h) (by
        rw [eU, eV]
        apply coprime_lin hab
        have : (1 - μ) / 2 * ((1 + μ) / 2) - (1 - μ) / 2 * (-(1 + μ) / 2) = (1 - μ) * (1 + μ) / 2 := by ring
        rw [this]
        exact div_ne_zero (mul_ne_zero m1 m2) two_ne_zero)
      (by rw [eU, eV]; exact max_le (hdeg _ _) (hdeg _ _)) t1 t2
      (by
        obtain ⟨z, hz⟩ := s4
        refine ⟨z, ?_⟩
        rw [← hz, eU, eV]
        have i1 : C 1 * a + C (-μ) * b = C ((1 - μ) / 2 - (-(1 + μ) / 2)) * a + C ((1 - μ) / 2 - (1 + μ) / 2) * b := by
          congr 3 <;> ring
        rw [i1, C_sub, C_sub]; ring)
      (by
        obtain ⟨z, hz⟩ := t4
        refine ⟨z, ?_⟩
        rw [← hz, eU, eV]
        have i1 : C ((1 - μ) / (1 + μ)) * (C 1 * a + C μ * b) =
            C ((1 - μ) / 2 - ((1 - μ) / (1 + μ)) ^ 2 * (-(1 + μ) / 2)) * a +
            C ((1 - μ) / 2 - ((1 - μ) / (1 + μ)) ^ 2 * ((1 + μ) / 2)) * b := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
          congr 3 <;> · field_simp; try ring
        rw [i1, C_sub, C_sub, C_mul, C_mul]; ring)
    obtain ⟨k1, k2⟩ := key
    rw [natDegree_C_mul (div_ne_zero m1 two_ne_zero)] at k1
    rw [natDegree_C_mul (div_ne_zero (neg_ne_zero.2 m2) two_ne_zero)] at k2
    have za : a = C (1/2) * (C 1 * a + C 1 * b) + C (1/2) * (C 1 * a + C (-1) * b) := by
      have h2 : C (1/2 : ℂ) * 2 = 1 := by
        rw [show (2 : ℂ[X]) = C 2 from rfl, ← C_mul]; norm_num
      simp only [C_1, C_neg]; linear_combination (-a) * h2
    have zb : b = C (1/2) * (C 1 * a + C 1 * b) + C (-1/2) * (C 1 * a + C (-1) * b) := by
      have h2 : C (1/2 : ℂ) * 2 = 1 := by
        rw [show (2 : ℂ[X]) = C 2 from rfl, ← C_mul]; norm_num
      rw [show (-1/2 : ℂ) = -(1/2) by ring]
      simp only [C_1, C_neg]; linear_combination (-b) * h2
    have da : a.natDegree ≤ 0 := by
      rw [za]
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans k1.le)
        ((natDegree_C_mul_le _ _).trans k2.le))
    have db : b.natDegree ≤ 0 := by
      rw [zb]
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans k1.le)
        ((natDegree_C_mul_le _ _).trans k2.le))
    omega

lemma cubic_roots (a b : ℂ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ∃ e₁ e₂ e₃ : ℂ,
    e₁ + e₂ + e₃ = 0 ∧ a = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧ b = - (e₁ * e₂ * e₃) ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  obtain ⟨e, he⟩ := IsAlgClosed.exists_root (X ^ 3 + C a * X + C b : ℂ[X]) (by
    have : (X ^ 3 + C a * X + C b : ℂ[X]).degree = 3 := by compute_degree!
    rw [this]; norm_num)
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at he
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 * e ^ 2 - 4 * a) (by norm_num : 0 < 2)
  have h1 : e + (-e + s) / 2 + (-e - s) / 2 = 0 := by ring
  have h2 : a = e * ((-e + s) / 2) + e * ((-e - s) / 2) + (-e + s) / 2 * ((-e - s) / 2) := by
    linear_combination (1/4) * hs
  have h3 : b = - (e * ((-e + s) / 2) * ((-e - s) / 2)) := by
    linear_combination he - (e/4) * hs
  have hd : -(4 * a ^ 3 + 27 * b ^ 2) =
      ((e - (-e + s) / 2) * (e - (-e - s) / 2) * ((-e + s) / 2 - (-e - s) / 2)) ^ 2 := by
    generalize (-e + s) / 2 = f at *
    generalize (-e - s) / 2 = g at *
    have : g = -e - f := by linear_combination h1
    subst this
    rw [h2, h3]; ring
  refine ⟨e, (-e + s) / 2, (-e - s) / 2, h1, h2, h3, ?_, ?_, ?_⟩ <;> intro h <;> apply hΔ <;>
    rw [← neg_eq_zero, hd]
  · rw [← h]; ring
  · rw [← h]; ring
  · rw [h]; ring

lemma algC (c : ℂ) : algebraMap ℂ (RatFunc ℂ) c = algebraMap ℂ[X] (RatFunc ℂ) (C c) := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) c, Polynomial.algebraMap_apply]
  simp

lemma exists_rep (X : RatFunc ℂ) : ∃ p q : ℂ[X], q ≠ 0 ∧ IsCoprime p q ∧
    X * algebraMap ℂ[X] (RatFunc ℂ) q = algebraMap ℂ[X] (RatFunc ℂ) p ∧ algebraMap ℂ[X] (RatFunc ℂ) q ≠ 0 := by
  refine ⟨X.num, X.denom, RatFunc.denom_ne_zero X, RatFunc.isCoprime_num_denom X, ?_,
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero X)⟩
  have h := RatFunc.num_div_denom X
  rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero X))] at h
  exact h.symm

theorem ell_const (a b : ℂ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : RatFunc ℂ)
    (h : y ^ 2 = x ^ 3 + algebraMap ℂ _ a * x + algebraMap ℂ _ b) : ∃ c, x = algebraMap ℂ _ c := by
  obtain ⟨e₁, e₂, e₃, h0, ha, hb, h12, h13, h23⟩ := cubic_roots a b hΔ
  obtain ⟨p, q, hq, hpq, hx, hq'⟩ := exists_rep x
  have hsq : (y * algebraMap ℂ[X] (RatFunc ℂ) q ^ 2) ^ 2 = algebraMap ℂ[X] (RatFunc ℂ)
      (q * ((p - C e₁ * q) * ((p - C e₂ * q) * (p - C e₃ * q)))) := by
    have : e₃ = -e₁ - e₂ := by linear_combination h0
    subst this
    simp only [map_mul, map_sub, map_neg, ← hx, ← algC, mul_pow, h, ha, hb, map_add]
    ring
  have hint : IsIntegral ℂ[X] (y * algebraMap ℂ[X] (RatFunc ℂ) q ^ 2) := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [hsq]; exact isIntegral_algebraMap
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw, ← map_pow] at hsq
  have hsq' := RatFunc.algebraMap_injective ℂ hsq
  have cq : ∀ e : ℂ, IsCoprime q (p - C e * q) := fun e => by
    have := coprime_lin hpq 0 1 1 (-e) (by norm_num)
    simpa [sub_eq_add_neg] using this
  have cc : ∀ e f : ℂ, e ≠ f → IsCoprime (p - C e * q) (p - C f * q) := fun e f hef => by
    have := coprime_lin hpq 1 (-e) 1 (-f) (by
      intro h; apply hef; linear_combination h)
    simpa [sub_eq_add_neg] using this
  have s0 := sq_of_coprime_mul ((cq e₁).mul_right ((cq e₂).mul_right (cq e₃))) hsq'.symm
  have s1 : ∃ s, p - C e₁ * q = s ^ 2 := sq_of_coprime_mul
    (B := q * ((p - C e₂ * q) * (p - C e₃ * q))) (c := w)
    ((cq e₁).symm.mul_right ((cc _ _ h12).mul_right (cc _ _ h13))) (by rw [hsq']; ring)
  have s2 : ∃ s, p - C e₂ * q = s ^ 2 := sq_of_coprime_mul
    (B := q * ((p - C e₁ * q) * (p - C e₃ * q))) (c := w)
    ((cq e₂).symm.mul_right ((cc _ _ h12.symm).mul_right (cc _ _ h23))) (by rw [hsq']; ring)
  have s3 : ∃ s, p - C e₃ * q = s ^ 2 := sq_of_coprime_mul
    (B := q * ((p - C e₁ * q) * (p - C e₂ * q))) (c := w)
    ((cq e₃).symm.mul_right ((cc _ _ h13.symm).mul_right (cc _ _ h23.symm))) (by rw [hsq']; ring)
  have h21 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 h12.symm
  have key := squares_descent _ (p - C e₁ * q) (C (e₂ - e₁) * q) ((e₃ - e₁) / (e₂ - e₁))
    (div_ne_zero (sub_ne_zero.2 h13.symm) h21) (by
      rw [Ne, div_eq_one_iff_eq h21]; intro h; apply h23; linear_combination -h)
    (by
      have := coprime_lin hpq 1 (-e₁) 0 (e₂ - e₁) (by simpa using h21)
      simpa [sub_eq_add_neg] using this) le_rfl s1 (sq_C_mul _ s0)
    (by obtain ⟨s, hs⟩ := s2; exact ⟨s, by rw [← hs, C_sub]; ring⟩)
    (by
      obtain ⟨s, hs⟩ := s3
      refine ⟨s, ?_⟩
      rw [← hs, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ h21, C_sub]; ring)
  obtain ⟨k1, k2⟩ := key
  rw [natDegree_C_mul h21] at k2
  obtain ⟨r, hr⟩ := natDegree_eq_zero.1 k1
  obtain ⟨s, hs⟩ := natDegree_eq_zero.1 k2
  refine ⟨(r + e₁ * s) / s, ?_⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact hq (by rw [← hs, C_0])
  rw [map_div₀, eq_div_iff (by simpa using hs0), algC, hs, hx, algC, C_add, C_mul, hr, hs]
  congr 1; ring

noncomputable def ht (X : RatFunc ℂ) : ℕ := max X.num.natDegree X.denom.natDegree

lemma ht_eq {p q : ℂ[X]} (hq : q ≠ 0) (hpq : IsCoprime p q) {X : RatFunc ℂ}
    (hX : X * algebraMap ℂ[X] (RatFunc ℂ) q = algebraMap ℂ[X] (RatFunc ℂ) p) :
    ht X = max p.natDegree q.natDegree := by
  have h1 : algebraMap ℂ[X] (RatFunc ℂ) X.num = X * algebraMap ℂ[X] (RatFunc ℂ) X.denom := by
    have h := RatFunc.num_div_denom X
    rwa [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero X))] at h
  have h2 : X.num * q = p * X.denom := by
    apply RatFunc.algebraMap_injective
    rw [map_mul, map_mul, h1, ← hX]; ring
  have hc := RatFunc.isCoprime_num_denom X
  have d1 : X.denom ∣ q := hc.symm.dvd_of_dvd_mul_left ⟨p, by rw [h2]; ring⟩
  have d2 : q ∣ X.denom := hpq.symm.dvd_of_dvd_mul_left ⟨X.num, by rw [← h2]; ring⟩
  have e : X.denom.natDegree = q.natDegree := le_antisymm (natDegree_le_of_dvd d1 hq)
    (natDegree_le_of_dvd d2 (RatFunc.denom_ne_zero X))
  have e' : X.num.natDegree = p.natDegree := by
    by_cases hp : p = 0
    · subst hp
      have : X.num = 0 := by
        have := h2; rw [zero_mul] at this
        exact (mul_eq_zero.1 this).resolve_right hq
      rw [this]
    · have hn : X.num ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h2
        exact (mul_ne_zero hp (RatFunc.denom_ne_zero X)) h2.symm
      have := congrArg natDegree h2
      rw [natDegree_mul hn hq, natDegree_mul hp (RatFunc.denom_ne_zero X)] at this
      omega
  rw [ht, e, e']

lemma ht_zero {X : RatFunc ℂ} (h : ht X = 0) : ∃ c, X = algebraMap ℂ _ c := by
  unfold ht at h
  have h1 : X.num.natDegree = 0 := by omega
  have h2 : X.denom.natDegree = 0 := by omega
  obtain ⟨p, hp⟩ := natDegree_eq_zero.1 h1
  obtain ⟨q, hq⟩ := natDegree_eq_zero.1 h2
  refine ⟨p / q, ?_⟩
  rw [← RatFunc.num_div_denom X, ← hp, ← hq, map_div₀, algC, algC]

lemma ht_const (c : ℂ) : ht (algebraMap ℂ _ c) = 0 := by
  rw [ht_eq (p := C c) (q := 1) one_ne_zero isCoprime_one_right (by rw [algC]; simp)]; simp

lemma ht_X : ht (RatFunc.X) = 1 := by
  rw [ht_eq (p := X) (q := 1) one_ne_zero isCoprime_one_right (by simp)]; simp

/-- doubling multiplies the height by four -/
theorem ht_dbl (a b : ℂ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x x' : RatFunc ℂ)
    (h : x' * (4 * (x ^ 3 + algebraMap ℂ _ a * x + algebraMap ℂ _ b)) =
      x ^ 4 - 2 * algebraMap ℂ _ a * x ^ 2 - 8 * algebraMap ℂ _ b * x + algebraMap ℂ _ a ^ 2) :
    ht x' = 4 * ht x := by
  obtain ⟨p, q, hq, hpq, hx, hq'⟩ := exists_rep x
  set F := p ^ 4 - 2 * C a * p ^ 2 * q ^ 2 - 8 * C b * p * q ^ 3 + C a ^ 2 * q ^ 4 with hF
  set G := 4 * (p ^ 3 * q + C a * p * q ^ 3 + C b * q ^ 4) with hG
  have hk : (C (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ : ℂ[X]) * (4 * (4 * C a ^ 3 + 27 * C b ^ 2)) = 1 := by
    have : (4 * (4 * C a ^ 3 + 27 * C b ^ 2) : ℂ[X]) = C (4 * (4 * a ^ 3 + 27 * b ^ 2)) := by
      simp [map_ofNat]
    rw [this, ← C_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hΔ), C_1]
  set k := (C (4 * (4 * a ^ 3 + 27 * b ^ 2))⁻¹ : ℂ[X]) with hkd
  have I1 : k * ((12 * p ^ 2 * q + 16 * C a * q ^ 3) * F - (3 * p ^ 3 - 5 * C a * p * q ^ 2 - 27 * C b * q ^ 3) * G)
      = q ^ 7 := by
    have : ((12 * p ^ 2 * q + 16 * C a * q ^ 3) * F - (3 * p ^ 3 - 5 * C a * p * q ^ 2 - 27 * C b * q ^ 3) * G)
      = (4 * (4 * C a ^ 3 + 27 * C b ^ 2)) * q ^ 7 := by rw [hF, hG]; ring
    rw [this, ← mul_assoc, hk, one_mul]
  have I2 : k * ((4 * (4 * C a ^ 3 + 27 * C b ^ 2) * p ^ 3 - 4 * C a ^ 2 * C b * p ^ 2 * q +
      4 * C a * (3 * C a ^ 3 + 22 * C b ^ 2) * p * q ^ 2 + 12 * C b * (C a ^ 3 + 8 * C b ^ 2) * q ^ 3) * F +
      (C a ^ 2 * C b * p ^ 3 + C a * (5 * C a ^ 3 + 32 * C b ^ 2) * p ^ 2 * q +
        2 * C b * (13 * C a ^ 3 + 96 * C b ^ 2) * p * q ^ 2 - 3 * C a ^ 2 * (C a ^ 3 + 8 * C b ^ 2) * q ^ 3) * G)
      = p ^ 7 := by
    have : ((4 * (4 * C a ^ 3 + 27 * C b ^ 2) * p ^ 3 - 4 * C a ^ 2 * C b * p ^ 2 * q +
      4 * C a * (3 * C a ^ 3 + 22 * C b ^ 2) * p * q ^ 2 + 12 * C b * (C a ^ 3 + 8 * C b ^ 2) * q ^ 3) * F +
      (C a ^ 2 * C b * p ^ 3 + C a * (5 * C a ^ 3 + 32 * C b ^ 2) * p ^ 2 * q +
        2 * C b * (13 * C a ^ 3 + 96 * C b ^ 2) * p * q ^ 2 - 3 * C a ^ 2 * (C a ^ 3 + 8 * C b ^ 2) * q ^ 3) * G)
      = (4 * (4 * C a ^ 3 + 27 * C b ^ 2)) * p ^ 7 := by rw [hF, hG]; ring
    rw [this, ← mul_assoc, hk, one_mul]
  have hFG : IsCoprime F G := by
    have h7 : IsCoprime (p ^ 7) (q ^ 7) := hpq.pow
    obtain ⟨r, s, hrs⟩ := h7
    rw [← I1, ← I2] at hrs
    exact ⟨r * (k * (4 * (4 * C a ^ 3 + 27 * C b ^ 2) * p ^ 3 - 4 * C a ^ 2 * C b * p ^ 2 * q +
      4 * C a * (3 * C a ^ 3 + 22 * C b ^ 2) * p * q ^ 2 + 12 * C b * (C a ^ 3 + 8 * C b ^ 2) * q ^ 3)) +
      s * (k * (12 * p ^ 2 * q + 16 * C a * q ^ 3)),
      r * (k * (C a ^ 2 * C b * p ^ 3 + C a * (5 * C a ^ 3 + 32 * C b ^ 2) * p ^ 2 * q +
        2 * C b * (13 * C a ^ 3 + 96 * C b ^ 2) * p * q ^ 2 - 3 * C a ^ 2 * (C a ^ 3 + 8 * C b ^ 2) * q ^ 3)) -
      s * (k * (3 * p ^ 3 - 5 * C a * p * q ^ 2 - 27 * C b * q ^ 3)), by rw [← hrs]; ring⟩
  have e1 : algebraMap ℂ[X] (RatFunc ℂ) G =
      (4 * (x ^ 3 + algebraMap ℂ _ a * x + algebraMap ℂ _ b)) * algebraMap ℂ[X] (RatFunc ℂ) q ^ 4 := by
    rw [hG]; simp only [map_mul, map_add, map_pow, map_ofNat, ← hx, ← algC]; ring
  have e2 : algebraMap ℂ[X] (RatFunc ℂ) F =
    (x ^ 4 - 2 * algebraMap ℂ _ a * x ^ 2 - 8 * algebraMap ℂ _ b * x + algebraMap ℂ _ a ^ 2)
      * algebraMap ℂ[X] (RatFunc ℂ) q ^ 4 := by
    rw [hF]; simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ← hx, ← algC]; ring
  have hG0 : G ≠ 0 := by
    intro hG0
    rw [hG0, map_zero, eq_comm, mul_eq_zero] at e1
    have e1' := e1.resolve_right (pow_ne_zero 4 hq')
    rw [← h, e1', mul_zero, zero_mul] at e2
    have hF0 : F = 0 := RatFunc.algebraMap_injective ℂ (by rw [e2, map_zero])
    rw [hF0, hG0] at I1
    exact pow_ne_zero 7 hq (by rw [← I1]; ring)
  have hrep : x' * algebraMap ℂ[X] (RatFunc ℂ) G = algebraMap ℂ[X] (RatFunc ℂ) F := by
    rw [e1, e2, ← h]; ring
  rw [ht_eq hG0 hFG hrep, ht_eq hq hpq hx]
  set m := max p.natDegree q.natDegree with hm
  have mon : ∀ (c : ℂ) (i j N : ℕ), (i + j) * m ≤ N → (C c * p ^ i * q ^ j).natDegree ≤ N := by
    intro c i j N hN
    refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C c).le
      (natDegree_pow_le_of_le i (le_max_left p.natDegree q.natDegree)))
      (natDegree_pow_le_of_le j (le_max_right p.natDegree q.natDegree))).trans ?_
    rw [← hm]; nlinarith
  have bF : F.natDegree ≤ 4 * m := by
    have : F = C 1 * p ^ 4 * q ^ 0 + C (-2 * a) * p ^ 2 * q ^ 2 + C (-8 * b) * p ^ 1 * q ^ 3 +
        C (a ^ 2) * p ^ 0 * q ^ 4 := by
      rw [hF]; simp only [C_mul, C_neg, C_pow, C_1, show (C 2 : ℂ[X]) = 2 from rfl, show (C 8 : ℂ[X]) = 8 from rfl]; ring
    rw [this]
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (mon _ _ _ _ (by omega)) (mon _ _ _ _ (by omega))) (mon _ _ _ _ (by omega))) (mon _ _ _ _ (by omega))
  have bG : G.natDegree ≤ 4 * m := by
    have : G = C 4 * p ^ 3 * q ^ 1 + C (4 * a) * p ^ 1 * q ^ 3 + C (4 * b) * p ^ 0 * q ^ 4 := by
      rw [hG]; simp only [C_mul, show (C 4 : ℂ[X]) = 4 from rfl]; ring
    rw [this]
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (mon _ _ _ _ (by omega)) (mon _ _ _ _ (by omega))) (mon _ _ _ _ (by omega))
  apply le_antisymm (max_le bF bG)
  by_contra hlt
  push Not at hlt
  have lF : F.natDegree ≤ 4 * m - 1 := by omega
  have lG : G.natDegree ≤ 4 * m - 1 := by omega
  have cub : ∀ c₀ c₁ c₂ c₃ : ℂ, (C c₀ * p ^ 3 * q ^ 0 + C c₁ * p ^ 2 * q ^ 1 + C c₂ * p ^ 1 * q ^ 2 +
      C c₃ * p ^ 0 * q ^ 3).natDegree ≤ 3 * m := fun c₀ c₁ c₂ c₃ =>
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (mon _ _ _ _ (by omega)) (mon _ _ _ _ (by omega))) (mon _ _ _ _ (by omega))) (mon _ _ _ _ (by omega))
  have kd : k.natDegree ≤ 0 := by rw [hkd]; exact (natDegree_C _).le
  have fin : ∀ U V Z : ℂ[X], U.natDegree ≤ 3 * m → V.natDegree ≤ 3 * m → k * (U * F + V * G) = Z ^ 7 →
      7 * Z.natDegree ≤ 7 * m - 1 := by
    intro U V Z hU hV hZ
    rw [← natDegree_pow, ← hZ]
    refine (natDegree_mul_le_of_le kd (natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le hU lF) (natDegree_mul_le_of_le hV lG))).trans ?_
    omega
  have f1 := fin _ _ q (cub 0 12 0 (16 * a)) (cub (-3) 0 (5 * a) (27 * b)) (by
    rw [← I1]; simp only [C_mul, C_neg, C_0, show (C 12 : ℂ[X]) = 12 from rfl, show (C 16 : ℂ[X]) = 16 from rfl,
      show (C 3 : ℂ[X]) = 3 from rfl, show (C 5 : ℂ[X]) = 5 from rfl, show (C 27 : ℂ[X]) = 27 from rfl]; ring)
  have f2 := fin _ _ p (cub (4 * (4 * a ^ 3 + 27 * b ^ 2)) (-4 * a ^ 2 * b) (4 * a * (3 * a ^ 3 + 22 * b ^ 2))
      (12 * b * (a ^ 3 + 8 * b ^ 2)))
      (cub (a ^ 2 * b) (a * (5 * a ^ 3 + 32 * b ^ 2)) (2 * b * (13 * a ^ 3 + 96 * b ^ 2))
        (-3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2))) (by
    rw [← I2]; simp only [C_mul, C_neg, C_add, C_pow, show (C 12 : ℂ[X]) = 12 from rfl,
      show (C 3 : ℂ[X]) = 3 from rfl, show (C 5 : ℂ[X]) = 5 from rfl, show (C 27 : ℂ[X]) = 27 from rfl,
      show (C 4 : ℂ[X]) = 4 from rfl, show (C 22 : ℂ[X]) = 22 from rfl, show (C 8 : ℂ[X]) = 8 from rfl,
      show (C 32 : ℂ[X]) = 32 from rfl, show (C 2 : ℂ[X]) = 2 from rfl, show (C 13 : ℂ[X]) = 13 from rfl,
      show (C 96 : ℂ[X]) = 96 from rfl]; ring)
  omega

lemma deg_inf {r₁ s₁ r₂ s₂ : ℂ[X]} {N : ℕ} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) (h0 : (s₁ * s₂).natDegree ≤ N)
    (h1 : (r₁ * s₂ + r₂ * s₁).natDegree ≤ N) (h2 : (r₁ * r₂).natDegree ≤ N) :
    max r₁.natDegree s₁.natDegree + max r₂.natDegree s₂.natDegree ≤ N := by
  rw [natDegree_mul h₁ h₂] at h0
  rcases le_or_gt r₁.natDegree s₁.natDegree with a | a <;> rcases le_or_gt r₂.natDegree s₂.natDegree with b | b
  · omega
  · have hr : r₂ ≠ 0 := by rintro rfl; simp at b
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_mul hr h₁] at h1
    · omega
    · rw [natDegree_mul hr h₁]; exact natDegree_mul_le.trans_lt (by omega)
  · have hr : r₁ ≠ 0 := by rintro rfl; simp at a
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_mul hr h₂] at h1
    · omega
    · rw [natDegree_mul hr h₂]; exact natDegree_mul_le.trans_lt (by omega)
  · have hr : r₂ ≠ 0 := by rintro rfl; simp at b
    have hr' : r₁ ≠ 0 := by rintro rfl; simp at a
    rw [natDegree_mul hr' hr] at h2
    omega

/-- the parallelogram inequality for the generic point -/
theorem ht_par (a b : ℂ) (x y m m' : RatFunc ℂ) (hxt : x ≠ RatFunc.X)
    (h : (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * y ^ 2 =
      x ^ 3 + algebraMap ℂ _ a * x + algebraMap ℂ _ b)
    (hm : m * (x - RatFunc.X) = y - 1) (hm' : m' * (x - RatFunc.X) = y + 1) :
    ht ((RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * m ^ 2 - x - RatFunc.X) +
    ht ((RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * m' ^ 2 - x - RatFunc.X) ≤
      2 * ht x + 2 := by
  set t : RatFunc ℂ := RatFunc.X with ht'
  set A := algebraMap ℂ (RatFunc ℂ) a with hA
  set B := algebraMap ℂ (RatFunc ℂ) b with hB
  set D := t ^ 3 + A * t + B with hD
  set x₁ := D * m ^ 2 - x - t with hx1
  set x₂ := D * m' ^ 2 - x - t with hx2
  have he : x - t ≠ 0 := sub_ne_zero.2 hxt
  have k1 : x₁ * (x - t) ^ 2 = D * (y - 1) ^ 2 - (x + t) * (x - t) ^ 2 := by rw [← hm, hx1]; ring
  have k2 : x₂ * (x - t) ^ 2 = D * (y + 1) ^ 2 - (x + t) * (x - t) ^ 2 := by rw [← hm', hx2]; ring
  have hS : (x₁ + x₂) * (x - t) ^ 2 = 2 * ((x + t) * (x * t + A) + 2 * B) := by
    linear_combination k1 + k2 + 2 * h + 2 * hD
  have hP : (x₁ * x₂) * (x - t) ^ 2 = (x * t - A) ^ 2 - 4 * B * (x + t) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 he)
    have : x₁ * x₂ * (x - t) ^ 2 * (x - t) ^ 2 = (x₁ * (x - t) ^ 2) * (x₂ * (x - t) ^ 2) := by ring
    rw [this, k1, k2]
    have h3 : (D * (y - 1) ^ 2 - (x + t) * (x - t) ^ 2) * (D * (y + 1) ^ 2 - (x + t) * (x - t) ^ 2) =
      (D * y ^ 2 - D) ^ 2 - 2 * (x + t) * (x - t) ^ 2 * (D * y ^ 2 + D) + (x + t) ^ 2 * (x - t) ^ 4 := by ring
    rw [h3, h, hD]; ring
  obtain ⟨p, q, hq, hpq, hx, hq'⟩ := exists_rep x
  obtain ⟨r₁, s₁, hs₁, c₁, hr₁, hs₁'⟩ := exists_rep x₁
  obtain ⟨r₂, s₂, hs₂, c₂, hr₂, hs₂'⟩ := exists_rep x₂
  rw [ht_eq hq hpq hx, ht_eq hs₁ c₁ hr₁, ht_eq hs₂ c₂ hr₂]
  have htX : t = algebraMap ℂ[X] (RatFunc ℂ) X := by rw [ht']; simp
  set g₀ := (p - X * q) ^ 2 with hg0
  set g₁ := 2 * ((p + X * q) * (p * X + C a * q) + 2 * C b * q ^ 2) with hg1
  set g₂ := (p * X - C a * q) ^ 2 - 4 * C b * q * (p + X * q) with hg2
  have E1 : s₁ * s₂ * g₁ = (r₁ * s₂ + r₂ * s₁) * g₀ := by
    apply RatFunc.algebraMap_injective
    rw [hg1, hg0]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ← hx, ← hr₁, ← hr₂, ← algC, ← htX, ← hA, ← hB]
    linear_combination (-(algebraMap ℂ[X] (RatFunc ℂ) s₁ * algebraMap ℂ[X] (RatFunc ℂ) s₂ *
      algebraMap ℂ[X] (RatFunc ℂ) q ^ 2)) * hS
  have E2 : s₁ * s₂ * g₂ = (r₁ * r₂) * g₀ := by
    apply RatFunc.algebraMap_injective
    rw [hg2, hg0]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ← hx, ← hr₁, ← hr₂, ← algC, ← htX, ← hA, ← hB]
    linear_combination (-(algebraMap ℂ[X] (RatFunc ℂ) s₁ * algebraMap ℂ[X] (RatFunc ℂ) s₂ *
      algebraMap ℂ[X] (RatFunc ℂ) q ^ 2)) * hP
  have hg00 : g₀ ≠ 0 := by
    intro h0
    have h1 : p - X * q = 0 := pow_eq_zero_iff (by norm_num) |>.1 h0
    apply hxt
    apply mul_right_cancel₀ hq'
    rw [hx, htX, ← map_mul]
    exact congrArg _ (by linear_combination h1)
  have hdvd : s₁ * s₂ ∣ g₀ := by
    obtain ⟨α, β, h1⟩ := c₁
    obtain ⟨γ, δ, h2⟩ := c₂
    -- 1 lies in the ideal generated by the three forms
    set κ := α * δ - β * γ
    have hone : (α * γ * (r₁ * r₂) + β * δ * (s₁ * s₂) + β * γ * (r₁ * s₂ + r₂ * s₁) + κ * (r₁ * s₂)) = 1 := by
      have := congrArg₂ (· * ·) h1 h2
      simp only [mul_one] at this
      rw [← this]; ring
    have hsq : (r₁ * s₂) * (r₁ * s₂) = (r₁ * s₂) * (r₁ * s₂ + r₂ * s₁) - (r₁ * r₂) * (s₁ * s₂) := by ring
    have d0 : s₁ * s₂ ∣ (s₁ * s₂) * g₀ := dvd_mul_right _ _
    have d1 : s₁ * s₂ ∣ (r₁ * s₂ + r₂ * s₁) * g₀ := ⟨g₁, E1.symm⟩
    have d2 : s₁ * s₂ ∣ (r₁ * r₂) * g₀ := ⟨g₂, E2.symm⟩
    obtain ⟨z0, h0⟩ := d0
    obtain ⟨z1, hz1⟩ := d1
    obtain ⟨z2, hz2⟩ := d2
    have l1 : ∀ W, ∃ z, W * g₀ = s₁ * s₂ * z + κ * (r₁ * s₂) * W * g₀ := fun W => by
      refine ⟨W * (α * γ * z2 + β * δ * g₀ + β * γ * z1), ?_⟩
      linear_combination (-(W * g₀)) * hone + W * α * γ * hz2 + W * β * γ * hz1
    obtain ⟨z, hz⟩ := l1 1
    obtain ⟨z', hz'⟩ := l1 (κ * (r₁ * s₂))
    refine ⟨z + z' + κ ^ 2 * (r₁ * s₂ * z1 - r₁ * r₂ * g₀), ?_⟩
    linear_combination hz + hz' + κ ^ 2 * (r₁ * s₂) * hz1
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by rintro rfl; exact hg00 (by rw [hk, mul_zero])
  have hss : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have F1 : g₁ = (r₁ * s₂ + r₂ * s₁) * k := by
    apply mul_left_cancel₀ hss; rw [E1, hk]; ring
  have F2 : g₂ = (r₁ * r₂) * k := by
    apply mul_left_cancel₀ hss; rw [E2, hk]; ring
  set M := max p.natDegree q.natDegree with hM
  have dp : p.natDegree ≤ M := le_max_left _ _
  have dq : q.natDegree ≤ M := le_max_right _ _
  have dX : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
  have dC : ∀ c : ℂ, (C c).natDegree ≤ 0 := fun c => (natDegree_C c).le
  have dl : (p - X * q).natDegree ≤ M + 1 :=
    (natDegree_sub_le_of_le (m := M + 1) (n := M + 1) (dp.trans (by omega))
      ((natDegree_mul_le_of_le dX dq).trans (by omega))).trans (by simp)
  have dl' : (p + X * q).natDegree ≤ M + 1 :=
    natDegree_add_le_of_degree_le (dp.trans (by omega)) ((natDegree_mul_le_of_le dX dq).trans (by omega))
  have dr : (p * X + C a * q).natDegree ≤ M + 1 :=
    natDegree_add_le_of_degree_le (natDegree_mul_le_of_le dp dX)
      ((natDegree_mul_le_of_le (dC a) dq).trans (by omega))
  have dr' : (p * X - C a * q).natDegree ≤ M + 1 :=
    natDegree_sub_le_of_le (natDegree_mul_le_of_le dp dX)
      ((natDegree_mul_le_of_le (dC a) dq).trans (by omega : 0 + M ≤ M + 1)) |>.trans (by simp)
  have G0 : g₀.natDegree ≤ 2 * M + 2 := (natDegree_pow_le_of_le 2 dl).trans (by omega)
  have G1 : g₁.natDegree ≤ 2 * M + 2 := by
    refine (natDegree_mul_le_of_le (dC 2) (natDegree_add_le_of_degree_le (n := 2 * M + 2)
      ((natDegree_mul_le_of_le dl' dr).trans (by omega))
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le (dC 2) (dC b)) (natDegree_pow_le_of_le 2 dq)).trans
        (by omega)))).trans (by omega)
  have G2 : g₂.natDegree ≤ 2 * M + 2 := by
    refine (natDegree_sub_le_of_le (m := 2 * M + 2) (n := 2 * M + 2) ((natDegree_pow_le_of_le 2 dr').trans (by omega))
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (dC 4) (dC b)) dq) dl').trans
        (by omega))).trans (by simp)
  have quot : ∀ U V : ℂ[X], V = U * k → V.natDegree ≤ 2 * M + 2 → U.natDegree ≤ 2 * M + 2 := by
    intro U V h hV
    by_cases hU : U = 0
    · rw [hU]; simp
    · rw [h, natDegree_mul hU hk0] at hV; omega
  exact deg_inf hs₁ hs₂ (quot _ _ hk G0) (quot _ _ F1 G1) (quot _ _ F2 G2)

/-- odd degree: no nonzero constant is D * square -/
lemma odd_deg (a b k : ℂ) (hk : k ≠ 0) (y : RatFunc ℂ) :
    (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * y ^ 2 ≠ algebraMap ℂ _ k := by
  intro h
  have hk' : algebraMap ℂ (RatFunc ℂ) k ≠ 0 := by simpa using hk
  have hD : (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (X ^ 3 + C a * X + C b) := by
    simp [algC]
  have hdeg : (X ^ 3 + C a * X + C b : ℂ[X]).natDegree = 3 := by compute_degree!
  have hD0 : (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b : RatFunc ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact hk' h.symm
  have hy : y ≠ 0 := by
    rintro rfl; apply hk'; rw [← h]; ring
  have := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hD0 (mul_ne_zero hy hy), RatFunc.intDegree_mul hy hy, hD,
    RatFunc.intDegree_polynomial, hdeg, algC, RatFunc.intDegree_polynomial, natDegree_C] at this
  push_cast at this
  omega

end PolyPart
/-! ### points -/
section Pts
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type} [Field F] [DecidableEq F]

lemma dbl_some {W : WeierstrassCurve.Affine F} (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (h20 : (2 : F) ≠ 0)
    {x y : F} (h : W.Nonsingular x y) (hy : y ≠ 0) : ∃ x' y' h', Point.some x y h + Point.some x y h =
      Point.some x' y' h' ∧
      x' * (4 * (x ^ 3 + W.a₄ * x + W.a₆)) = x ^ 4 - 2 * W.a₄ * x ^ 2 - 8 * W.a₆ * x + W.a₄ ^ 2 := by
  have hn : y ≠ W.negY x y := by
    rw [negY, h1, h3]; intro h0; apply hy
    have : 2 * y = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left h20
  refine ⟨_, _, _, Point.add_self_of_Y_ne hn, ?_⟩
  have heq := (equation_iff ..).1 h.1
  rw [h1, h2, h3] at heq
  rw [addX, slope_of_Y_ne rfl hn, negY, h1, h2, h3]
  have hd : y - (-y - 0 * x - 0) = 2 * y := by ring
  rw [hd]
  have hf : x ^ 3 + W.a₄ * x + W.a₆ = y ^ 2 := by linear_combination -heq
  have h2y : 2 * y ≠ 0 := mul_ne_zero h20 hy
  set l := (3 * x ^ 2 + 2 * 0 * x + W.a₄ - 0 * y) / (2 * y) with hl
  have hl' : l * (2 * y) = 3 * x ^ 2 + W.a₄ := by rw [hl, div_mul_cancel₀ _ h2y]; ring
  rw [hf]
  linear_combination (l * (2 * y) + 3 * x ^ 2 + W.a₄) * hl' + 8 * x * hf

lemma dbl_zero {W : WeierstrassCurve.Affine F} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    {x y : F} (h : W.Nonsingular x y) (hy : y = 0) : Point.some x y h + Point.some x y h = 0 := by
  apply Point.add_self_of_Y_eq
  rw [negY, h1, h3, hy]; ring

lemma add_ne {W : WeierstrassCurve.Affine F} (h1 : W.a₁ = 0) (h2 : W.a₂ = 0)
    {x₁ y₁ x₂ y₂ : F} (h : W.Nonsingular x₁ y₁) (h' : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ x' y' h'', Point.some x₁ y₁ h + Point.some x₂ y₂ h' = Point.some x' y' h'' ∧
      x' = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
  refine ⟨_, _, _, Point.add_of_X_ne hx, ?_⟩
  rw [addX, slope_of_X_ne hx, h1, h2]; ring
end Pts

/-- the function field of `y² = x³ + a x + b`, abstractly -/
structure Ctx (F : Type) [Field F] [Algebra ℂ F] (a b : ℂ) where
  i : RatFunc ℂ →ₐ[ℂ] F
  s : F →ₐ[ℂ] F
  w : F
  si : ∀ k, s (i k) = i k
  sw : s w = -w
  w0 : w ≠ 0
  ww : w ^ 2 = i (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b)
  span : ∀ z, ∃ p q, z = i p + i q * w

lemma N_f {F : Type} [Field F] [Algebra ℂ F] (a b : ℂ) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x : F)
    (h : x ^ 3 + algebraMap ℂ F a * x + algebraMap ℂ F b = 0)
    (h' : x ^ 4 - 2 * algebraMap ℂ F a * x ^ 2 - 8 * algebraMap ℂ F b * x + algebraMap ℂ F a ^ 2 = 0) : False := by
  have h2 : (3 * x ^ 2 + algebraMap ℂ F a) ^ 2 = 0 := by linear_combination 8 * x * h + h'
  have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  apply hΔ
  apply (algebraMap ℂ F).injective
  have ha : algebraMap ℂ F a = - (3 * x ^ 2) := by linear_combination h3
  rw [ha] at h
  have hb : algebraMap ℂ F b = 2 * x ^ 3 := by linear_combination h
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, ha, hb]; ring

section Main
open WeierstrassCurve WeierstrassCurve.Affine OMA.S_arxiv_2508_17485_c2
variable {F : Type} [Field F] [Algebra ℂ F] [DecidableEq F]

lemma bc1 (a b : ℂ) : ((curve a b).baseChange F).a₁ = 0 := by simp [curve, WeierstrassCurve.baseChange]
lemma bc2 (a b : ℂ) : ((curve a b).baseChange F).a₂ = 0 := by simp [curve, WeierstrassCurve.baseChange]
lemma bc3 (a b : ℂ) : ((curve a b).baseChange F).a₃ = 0 := by simp [curve, WeierstrassCurve.baseChange]
lemma bc4 (a b : ℂ) : ((curve a b).baseChange F).a₄ = algebraMap ℂ F a := by
  simp [curve, WeierstrassCurve.baseChange]
lemma bc6 (a b : ℂ) : ((curve a b).baseChange F).a₆ = algebraMap ℂ F b := by
  simp [curve, WeierstrassCurve.baseChange]

lemma disc (a b : ℂ) : (curve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma ell_iff (a b : ℂ) : (curve a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, disc]; simp

lemma j_eq (a b : ℂ) [h : (curve a b).IsElliptic] (j : ℂ) :
    (curve a b).j = j ↔ j * (4 * a ^ 3 + 27 * b ^ 2) = 6912 * a ^ 3 := by
  have hΔ := (ell_iff a b).1 h
  have h1 : (curve a b).Δ ≠ 0 := by rw [disc]; exact mul_ne_zero (by norm_num) hΔ
  have hc : (curve a b).c₄ = -48 * a := by
    simp [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hc, inv_mul_eq_iff_eq_mul₀ h1, disc]
  constructor
  · intro h; linear_combination (1/16) * h
  · intro h; linear_combination 16 * h

lemma eq_bc {a b : ℂ} {x y : F} (h : ((curve a b).baseChange F).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + algebraMap ℂ F a * x + algebraMap ℂ F b := by
  have := (equation_iff ..).1 h.1
  rw [bc1, bc2, bc3, bc4, bc6] at this
  linear_combination this

lemma ns_bc {a b : ℂ} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {x y : F}
    (h : y ^ 2 = x ^ 3 + algebraMap ℂ F a * x + algebraMap ℂ F b) :
    ((curve a b).baseChange F).toAffine.Nonsingular x y := by
  haveI := (ell_iff a b).2 hΔ
  haveI : ((curve a b).baseChange F).IsElliptic := inferInstanceAs ((curve a b).map (algebraMap ℂ F)).IsElliptic
  rw [← equation_iff_nonsingular, equation_iff, bc1, bc2, bc3, bc4, bc6]
  linear_combination h

lemma two0 : (2 : F) ≠ 0 := by
  intro h
  have := (algebraMap ℂ F).injective (a₁ := 2) (a₂ := 0) (by rw [map_ofNat, h, map_zero])
  norm_num at this

/-- group of points -/
abbrev Pt (F : Type) [Field F] [Algebra ℂ F] (a b : ℂ) := ((curve a b).baseChange F).toAffine.Point

def IsC {a b : ℂ} (P : Pt F a b) : Prop :=
  P = .zero ∨ ∃ (x y : ℂ) (h : _), P = .some (algebraMap ℂ F x) (algebraMap ℂ F y) h

noncomputable def bhom (F : Type) [Field F] [Algebra ℂ F] [DecidableEq F] (a b : ℂ) : Pt ℂ a b →+ Pt F a b :=
  Point.map (Algebra.ofId ℂ F)

lemma isC_iff {a b : ℂ} (P : Pt F a b) : IsC P ↔ ∃ Q, bhom F a b Q = P := by
  constructor
  · rintro (rfl | ⟨x, y, h, rfl⟩)
    · exact ⟨0, map_zero _⟩
    · exact ⟨.some x y ((WeierstrassCurve.Affine.baseChange_nonsingular (curve a b) (Algebra.ofId ℂ F).injective x y).1 h), rfl⟩
  · rintro ⟨_ | ⟨x, y, h⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨x, y, (WeierstrassCurve.Affine.baseChange_nonsingular (curve a b) (Algebra.ofId ℂ F).injective x y).2 h, rfl⟩

lemma IsC.add {a b : ℂ} {P Q : Pt F a b} (hP : IsC P) (hQ : IsC Q) : IsC (P + Q) := by
  rw [isC_iff] at *
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  exact ⟨p + q, map_add _ _ _⟩

/-- doubling relation on x-coordinates -/
def Dbl (A B x x' : F) : Prop := x' * (4 * (x ^ 3 + A * x + B)) = x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2

lemma dbl_bc {a b : ℂ} {x y : F} (h : ((curve a b).baseChange F).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x' y' h', (Point.some x y h + Point.some x y h : Pt F a b) = Point.some x' y' h' ∧
      Dbl (algebraMap ℂ F a) (algebraMap ℂ F b) x x' := by
  have := dbl_some (bc1 a b) (bc2 a b) (bc3 a b) two0 h hy
  rw [bc4, bc6] at this
  exact this

/-- constant points are divisible by two -/
lemma half_const {a b : ℂ} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (Q : Pt ℂ a b) : ∃ R : Pt ℂ a b, R + R = Q := by
  rcases Q with _ | ⟨x₀, y₀, h⟩
  · exact ⟨0, add_zero _⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 4 - Polynomial.C (2 * a) * Polynomial.X ^ 2 -
      Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2) - Polynomial.C (4 * x₀) *
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) : Polynomial ℂ) (by
    have : (Polynomial.X ^ 4 - Polynomial.C (2 * a) * Polynomial.X ^ 2 -
      Polynomial.C (8 * b) * Polynomial.X + Polynomial.C (a ^ 2) - Polynomial.C (4 * x₀) *
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) : Polynomial ℂ).degree = 4 := by
        compute_degree!
    rw [this]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hx
  have hf : x ^ 3 + a * x + b ≠ 0 := by
    intro h0
    exact N_f (F := ℂ) a b hΔ x h0 (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; linear_combination hx + 4 * x₀ * h0)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a * x + b) (by norm_num : 0 < 2)
  have hy0 : y ≠ 0 := by rintro rfl; apply hf; rw [← hy]; ring
  have hR : ((curve a b).baseChange ℂ).toAffine.Nonsingular x y := ns_bc hΔ (by simpa using hy)
  obtain ⟨x', y', h', e, hd⟩ := dbl_bc hR hy0
  have hxx : x' = x₀ := by
    have : x' * (4 * (x ^ 3 + a * x + b)) = x₀ * (4 * (x ^ 3 + a * x + b)) := by
      simp only [Dbl, Algebra.algebraMap_self, RingHom.id_apply] at hd
      linear_combination hd + hx
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hf) this
  rcases (Point.X_eq_iff (h₁ := h') (h₂ := h)).1 hxx with e' | e'
  · exact ⟨_, e.trans e'⟩
  · refine ⟨-Point.some x y hR, ?_⟩
    rw [← neg_add, e, e', neg_neg]

namespace Ctx
variable {a b : ℂ} (c : Ctx F a b) {a' b' : ℂ}

/-- the action of the involution on points -/
noncomputable def S (a' b' : ℂ) : Pt F a' b' →+ Pt F a' b' := Point.map c.s

lemma iinj : Function.Injective c.i := c.i.toRingHom.injective

lemma ss (z : F) : c.s (c.s z) = z := by
  obtain ⟨p, q, rfl⟩ := c.span z
  simp [c.si, c.sw]

lemma SS (P : Pt F a' b') : c.S a' b' (c.S a' b' P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [S, Point.map_some, Point.some.injEq]
    exact ⟨c.ss x, c.ss y⟩

lemma S_const {P : Pt F a' b'} (h : IsC P) : c.S a' b' P = P := by
  rcases h with rfl | ⟨x, y, h, rfl⟩
  · rfl
  · simp only [S, Point.map_some, Point.some.injEq, AlgHom.commutes, and_self]

lemma fix {z : F} (h : c.s z = z) : ∃ p, z = c.i p := by
  obtain ⟨p, q, rfl⟩ := c.span z
  simp only [map_add, map_mul, c.si, c.sw] at h
  have : (2 : F) * (c.i q * c.w) = 0 := by linear_combination -h
  exact ⟨p, by rw [(mul_eq_zero.1 this).resolve_left two0, add_zero]⟩

lemma anti {z : F} (h : c.s z = -z) : ∃ q, z = c.i q * c.w := by
  obtain ⟨p, q, rfl⟩ := c.span z
  simp only [map_add, map_mul, c.si, c.sw] at h
  have : (2 : F) * c.i p = 0 := by linear_combination h
  exact ⟨q, by rw [(mul_eq_zero.1 this).resolve_left two0, zero_add]⟩

lemma i_const (z : ℂ) : c.i (algebraMap ℂ _ z) = algebraMap ℂ F z := c.i.commutes z

lemma even_const (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) {P : Pt F a' b'} (h : c.S a' b' P = P) : IsC P := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact .inl rfl
  simp only [S, Point.map_some, Point.some.injEq] at h
  obtain ⟨X, rfl⟩ := c.fix h.1
  obtain ⟨Y, rfl⟩ := c.fix h.2
  have he := eq_bc hn
  have he' : Y ^ 2 = X ^ 3 + algebraMap ℂ _ a' * X + algebraMap ℂ _ b' := by
    apply c.iinj
    simpa only [map_add, map_mul, map_pow, c.i_const] using he
  obtain ⟨x, rfl⟩ := ell_const a' b' hΔ X Y he'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a' * x + b') (by norm_num : 0 < 2)
  have h0 : (Y - algebraMap ℂ _ y) * (Y - algebraMap ℂ _ (-y)) = 0 := by
    have hy' := congrArg (algebraMap ℂ (RatFunc ℂ)) hy
    simp only [map_pow, map_add, map_mul] at hy'
    rw [map_neg]; linear_combination he' - hy'
  rcases mul_eq_zero.1 h0 with h0 | h0
  · obtain rfl := sub_eq_zero.1 h0
    have hn' := hn
    rw [c.i_const, c.i_const] at hn'
    exact .inr ⟨x, y, hn', by simp only [c.i_const]⟩
  · obtain rfl := sub_eq_zero.1 h0
    have hn' := hn
    rw [c.i_const, c.i_const] at hn'
    exact .inr ⟨x, -y, hn', by simp only [c.i_const]⟩

/-- odd rational maps -/
def Odd (P : Pt F a' b') : Prop := c.S a' b' P = -P

lemma Odd.add {P Q : Pt F a' b'} (hP : c.Odd P) (hQ : c.Odd Q) : c.Odd (P + Q) := by
  unfold Odd at *; rw [map_add, hP, hQ]; abel
lemma Odd.neg {P : Pt F a' b'} (hP : c.Odd P) : c.Odd (-P) := by
  unfold Odd at *; rw [map_neg, hP]
lemma Odd.zero : c.Odd (0 : Pt F a' b') := by
  unfold Odd; rw [map_zero, neg_zero]
lemma Odd.zsmul {P : Pt F a' b'} (hP : c.Odd P) (n : ℤ) : c.Odd (n • P) := by
  unfold Odd at *; rw [map_zsmul, hP, zsmul_neg]

lemma decomp (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (P : Pt F a' b') : ∃ Q k, c.Odd Q ∧ IsC k ∧ P = Q + k := by
  have h1 : IsC (P + c.S a' b' P) := c.even_const hΔ (by rw [map_add, c.SS, add_comm])
  obtain ⟨q, hq⟩ := (isC_iff _).1 h1
  obtain ⟨r, rfl⟩ := half_const hΔ q
  have hk : IsC (bhom F a' b' r) := (isC_iff _).2 ⟨r, rfl⟩
  refine ⟨P - bhom F a' b' r, bhom F a' b' r, ?_, hk, by abel⟩
  unfold Odd
  rw [map_sub, c.S_const hk]
  rw [map_add] at hq
  have : c.S a' b' P = bhom F a' b' r + bhom F a' b' r - P := by rw [hq]; abel
  rw [this]; abel

lemma odd_some {x y : F} {h : ((curve a' b').baseChange F).toAffine.Nonsingular x y}
    (ho : c.Odd (Point.some x y h : Pt F a' b')) : ∃ X Y, x = c.i X ∧ y = c.i Y * c.w ∧
    (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * Y ^ 2 =
      X ^ 3 + algebraMap ℂ _ a' * X + algebraMap ℂ _ b' := by
  simp only [Odd, S, Point.map_some, Point.neg_some, Point.some.injEq, negY, bc1, bc3] at ho
  obtain ⟨X, rfl⟩ := c.fix ho.1
  obtain ⟨Y, rfl⟩ := c.anti (by rw [ho.2]; ring)
  refine ⟨X, Y, rfl, rfl, ?_⟩
  apply c.iinj
  have he := eq_bc h
  rw [mul_pow, c.ww, ← map_pow, ← map_mul] at he
  rw [mul_comm, he]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, c.i_const]

lemma mk_ns (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) {X Y : RatFunc ℂ}
    (h : (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * Y ^ 2 =
      X ^ 3 + algebraMap ℂ _ a' * X + algebraMap ℂ _ b') :
    ((curve a' b').baseChange F).toAffine.Nonsingular (c.i X) (c.i Y * c.w) := by
  apply ns_bc hΔ
  rw [mul_pow, c.ww, ← map_pow, ← map_mul, mul_comm, h]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, c.i_const]

lemma mk_odd {X Y : RatFunc ℂ} (h : ((curve a' b').baseChange F).toAffine.Nonsingular (c.i X) (c.i Y * c.w)) :
    c.Odd (Point.some _ _ h : Pt F a' b') := by
  simp only [Odd, S, Point.map_some, Point.neg_some, Point.some.injEq, negY, bc1, bc3]
  exact ⟨c.si X, by rw [map_mul, c.si, c.sw]; ring⟩

lemma D0 (c : Ctx F a b) : (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b : RatFunc ℂ) ≠ 0 := by
  intro h
  have := c.ww
  rw [h, map_zero] at this
  exact c.w0 (pow_eq_zero_iff two_ne_zero |>.1 this)

lemma Dbl_i {X X' : RatFunc ℂ} : Dbl (algebraMap ℂ F a') (algebraMap ℂ F b') (c.i X) (c.i X') ↔
    Dbl (algebraMap ℂ _ a') (algebraMap ℂ _ b') X X' := by
  unfold Dbl
  rw [← c.iinj.eq_iff (a := X' * _)]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, c.i_const]

/-- a point with constant x-coordinate is constant -/
lemma constX {x : ℂ} {Y : RatFunc ℂ} {h : ((curve a' b').baseChange F).toAffine.Nonsingular
    (c.i (algebraMap ℂ _ x)) (c.i Y * c.w)}
    (he : (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * Y ^ 2 =
      algebraMap ℂ _ x ^ 3 + algebraMap ℂ _ a' * algebraMap ℂ _ x + algebraMap ℂ _ b') :
    IsC (Point.some _ _ h : Pt F a' b') := by
  have hY : Y = 0 := by
    by_contra hY
    have h1 : x ^ 3 + a' * x + b' ≠ 0 := by
      intro h0
      have := congrArg (algebraMap ℂ (RatFunc ℂ)) h0
      simp only [map_add, map_mul, map_pow, map_zero] at this
      rw [this] at he
      exact mul_ne_zero c.D0 (pow_ne_zero 2 hY) he
    exact odd_deg a b _ h1 Y (by rw [he]; simp)
  subst hY
  have h' := h
  rw [c.i_const, map_zero, zero_mul, ← map_zero (algebraMap ℂ F)] at h'
  exact .inr ⟨x, 0, h', by simp only [c.i_const, map_zero, zero_mul]⟩

/-- height of a point -/
noncomputable def hgt (P : Pt F a' b') : ℕ :=
  match P with
  | .zero => 0
  | .some x _ _ => ht (Function.invFun c.i x)

lemma hgt_some {X : RatFunc ℂ} {y : F} (h : ((curve a' b').baseChange F).toAffine.Nonsingular (c.i X) y) :
    c.hgt (Point.some _ _ h : Pt F a' b') = ht X := by
  simp only [hgt]
  rw [Function.leftInverse_invFun c.iinj]

lemma hgt_const {P : Pt F a' b'} (ho : c.Odd P) (h : c.hgt P = 0) : IsC P := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact .inl rfl
  obtain ⟨X, Y, rfl, rfl, he⟩ := c.odd_some ho
  rw [c.hgt_some] at h
  obtain ⟨x, rfl⟩ := ht_zero h
  exact c.constX he

lemma hgt_dbl (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) {P : Pt F a' b'} (ho : c.Odd P) :
    c.hgt (P + P) = 4 * c.hgt P := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  by_cases hy : y = 0
  · rw [dbl_zero (bc1 _ _) (bc3 _ _) hn hy]
    obtain ⟨X, Y, rfl, hY, he⟩ := c.odd_some ho
    have hY0 : Y = 0 := by
      rw [hy, eq_comm, mul_eq_zero] at hY
      exact c.iinj (by rw [hY.resolve_right c.w0, map_zero])
    rw [hY0] at he
    obtain ⟨e₁, e₂, e₃, h0, ha, hb, -, -, -⟩ := cubic_roots a' b' hΔ
    have h1 : (X - algebraMap ℂ _ e₁) * ((X - algebraMap ℂ _ e₂) * (X - algebraMap ℂ _ e₃)) = 0 := by
      have h0' := congrArg (algebraMap ℂ (RatFunc ℂ)) h0
      simp only [map_add, map_zero] at h0'
      simp only [ha, hb, map_add, map_mul, map_neg] at he
      linear_combination -he - X ^ 2 * h0'
    have h2 : ht X = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rw [sub_eq_zero.1 h, ht_const]
      rcases mul_eq_zero.1 h with h | h
      · rw [sub_eq_zero.1 h, ht_const]
      · rw [sub_eq_zero.1 h, ht_const]
    rw [c.hgt_some, h2]; rfl
  · obtain ⟨x', y', h', e, hd⟩ := dbl_bc hn hy
    have ho2 := c.odd_some (e ▸ Odd.add c ho ho)
    obtain ⟨X', Y', rfl, rfl, he'⟩ := ho2
    obtain ⟨X, Y, rfl, rfl, he⟩ := c.odd_some ho
    rw [e, c.hgt_some, c.hgt_some]
    exact ht_dbl a' b' hΔ X X' (c.Dbl_i.1 hd)

/-- `2 P = 4 R` for some odd `R`, in coordinates -/
def Q4 (a b : ℂ) (A B X : RatFunc ℂ) : Prop := ∃ R Y U V : RatFunc ℂ,
  (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * Y ^ 2 = R ^ 3 + A * R + B ∧
    Dbl A B R U ∧ Dbl A B U V ∧ Dbl A B X V

lemma Dbl_ne (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) {X X' : F}
    (h : Dbl (algebraMap ℂ _ a') (algebraMap ℂ _ b') X X') : X ^ 3 + algebraMap ℂ _ a' * X + algebraMap ℂ _ b' ≠ 0 := by
  intro h0
  rw [Dbl, h0] at h
  exact N_f a' b' hΔ X h0 (by rw [← h]; ring)

lemma Q4_iff (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) {X : RatFunc ℂ} {y : F}
    (h : ((curve a' b').baseChange F).toAffine.Nonsingular (c.i X) y) (hy : y ≠ 0) :
    Q4 a b (algebraMap ℂ _ a') (algebraMap ℂ _ b') X ↔
      ∃ R : Pt F a' b', c.Odd R ∧ (Point.some _ _ h + Point.some _ _ h : Pt F a' b') = (R + R) + (R + R) := by
  constructor
  · rintro ⟨R, Y, U, V, e, d1, d2, d3⟩
    have hR := c.mk_ns hΔ e
    have yne : ∀ {x y x' : F}, ((curve a' b').baseChange F).toAffine.Nonsingular x y →
        Dbl (algebraMap ℂ _ a') (algebraMap ℂ _ b') x x' → y ≠ 0 := by
      intro x y x' hn hd h0
      apply Dbl_ne hΔ hd
      rw [← eq_bc hn, h0]; ring
    have uniq : ∀ {x x' x'' : F}, Dbl (algebraMap ℂ _ a') (algebraMap ℂ _ b') x x' →
        Dbl (algebraMap ℂ _ a') (algebraMap ℂ _ b') x x'' → x' = x'' := by
      intro x x' x'' h1 h2
      have hne := Dbl_ne hΔ h1
      unfold Dbl at h1 h2
      rw [← h2] at h1
      have h4 : (4 : F) ≠ 0 := by
        have := mul_ne_zero (two0 (F := F)) two0; norm_num at this; exact this
      exact mul_right_cancel₀ (mul_ne_zero h4 hne) h1
    rw [← c.Dbl_i] at d1 d2 d3
    obtain ⟨u, v, hu, e1, f1⟩ := dbl_bc hR (yne hR d1)
    obtain rfl := uniq f1 d1
    obtain ⟨u', v', hu', e2, f2⟩ := dbl_bc hu (yne hu d2)
    obtain rfl := uniq f2 d2
    obtain ⟨u'', v'', hu'', e3, f3⟩ := dbl_bc h hy
    obtain rfl := uniq f3 d3
    rcases (Point.X_eq_iff (h₁ := hu'') (h₂ := hu')).1 rfl with e' | e'
    · exact ⟨_, c.mk_odd hR, by rw [e1, e2, e3, e']⟩
    · exact ⟨_, Odd.neg c (c.mk_odd hR), by rw [← neg_add, ← neg_add, e1, e2, e3, e']⟩
  · rintro ⟨R, ho, e⟩
    obtain ⟨u'', v'', hu'', e3, f3⟩ := dbl_bc h hy
    rw [e3] at e
    rcases R with _ | ⟨x, y₁, hR⟩
    · exact absurd e (Point.some_ne_zero _)
    have hy1 : y₁ ≠ 0 := by
      intro h0
      rw [dbl_zero (bc1 _ _) (bc3 _ _) hR h0] at e
      exact absurd e (Point.some_ne_zero _)
    obtain ⟨u, v, hu, e1, f1⟩ := dbl_bc hR hy1
    have ho1 := c.odd_some (e1 ▸ Odd.add c ho ho)
    have hv : v ≠ 0 := by
      intro h0
      rw [e1, dbl_zero (bc1 _ _) (bc3 _ _) hu h0] at e
      exact absurd e (Point.some_ne_zero _)
    obtain ⟨u', v', hu', e2, f2⟩ := dbl_bc hu hv
    have ho2 := c.odd_some (e2 ▸ (e1 ▸ Odd.add c (Odd.add c ho ho) (Odd.add c ho ho)))
    obtain ⟨X₀, Y₀, rfl, rfl, he⟩ := c.odd_some ho
    obtain ⟨U, U', rfl, rfl, -⟩ := ho1
    obtain ⟨V, V', rfl, rfl, -⟩ := ho2
    rw [e1, e2] at e
    simp only [Point.some.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact ⟨X₀, Y₀, U, V, he, c.Dbl_i.1 f1, c.Dbl_i.1 f2, c.Dbl_i.1 f3⟩

end Ctx
end Main
section CMpart
open WeierstrassCurve WeierstrassCurve.Affine OMA.S_arxiv_2508_17485_c2
variable {F : Type} [Field F] [Algebra ℂ F] [DecidableEq F]
namespace Ctx
variable {a b : ℂ} (c : Ctx F a b)

lemma ns_e (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {e : RatFunc ℂ} (he : e ^ 2 = 1) :
    ((curve a b).baseChange F).toAffine.Nonsingular (c.i RatFunc.X) (c.i e * c.w) :=
  c.mk_ns hΔ (by rw [he, mul_one])

/-- the generic point -/
noncomputable def eta (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : Pt F a b :=
  .some _ _ (c.ns_e hΔ (one_pow 2))

lemma eta_odd (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : c.Odd (c.eta hΔ) := c.mk_odd _

lemma neg_eta (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    -c.eta hΔ = .some _ _ (c.ns_e hΔ (e := -1) (by norm_num)) := by
  simp only [eta, Point.neg_some, Point.some.injEq, negY, bc1, bc3, true_and, map_neg, map_one]; ring

lemma add_e {X Y e : RatFunc ℂ} (hX : X ≠ RatFunc.X)
    (h : ((curve a b).baseChange F).toAffine.Nonsingular (c.i X) (c.i Y * c.w))
    (h' : ((curve a b).baseChange F).toAffine.Nonsingular (c.i RatFunc.X) (c.i e * c.w)) :
    ∃ y' h'', (Point.some _ _ h + Point.some _ _ h' : Pt F a b) =
      .some (c.i ((RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * ((Y - e) / (X - RatFunc.X)) ^ 2
        - X - RatFunc.X)) y' h'' := by
  obtain ⟨x', y', h'', e1, e2⟩ := add_ne (bc1 a b) (bc2 a b) h h' (c.iinj.ne hX)
  have : x' = c.i ((RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) *
      ((Y - e) / (X - RatFunc.X)) ^ 2 - X - RatFunc.X) := by
    rw [e2, map_sub, map_sub, map_mul, ← c.ww, map_pow, map_div₀, map_sub, map_sub]; ring
  subst this
  exact ⟨y', h'', e1⟩

lemma x_eq (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {y : F}
    (h : ((curve a b).baseChange F).toAffine.Nonsingular (c.i RatFunc.X) y) :
    (.some _ _ h : Pt F a b) = c.eta hΔ ∨ (.some _ _ h : Pt F a b) = - c.eta hΔ :=
  (Point.X_eq_iff (h₁ := h) (h₂ := c.ns_e hΔ (one_pow 2))).1 rfl

lemma hgt_par (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {P : Pt F a b} (ho : c.Odd P) (h0 : P ≠ 0)
    (h1 : P ≠ c.eta hΔ) (h2 : P ≠ -c.eta hΔ) :
    c.hgt (P + c.eta hΔ) + c.hgt (P - c.eta hΔ) ≤ 2 * c.hgt P + 2 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact absurd rfl h0
  obtain ⟨X, Y, rfl, rfl, he⟩ := c.odd_some ho
  have hX : X ≠ RatFunc.X := by
    rintro rfl
    rcases c.x_eq hΔ hn with h | h
    · exact h1 h
    · exact h2 h
  have hX' : X - RatFunc.X ≠ 0 := sub_ne_zero.2 hX
  obtain ⟨y1, k1, e1⟩ := c.add_e hX hn (c.ns_e hΔ (one_pow 2))
  obtain ⟨y2, k2, e2⟩ := c.add_e hX hn (c.ns_e hΔ (e := -1) (by norm_num))
  rw [sub_eq_add_neg, c.neg_eta, e2, eta, e1, c.hgt_some, c.hgt_some, c.hgt_some]
  exact ht_par a b X Y _ _ hX he (div_mul_cancel₀ _ hX') (by rw [div_mul_cancel₀ _ hX']; ring)

lemma two_tors (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {T : Pt F a b} (ho : c.Odd T) (h : T + T = 0) : IsC T := by
  apply c.hgt_const ho
  have h1 := c.hgt_dbl hΔ ho
  rw [h] at h1
  have : c.hgt (0 : Pt F a b) = 0 := rfl
  omega

theorem descent (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (H : ∀ P : Pt F a b, c.Odd P → ∃ R : Pt F a b, c.Odd R ∧ (P + P = (R + R) + (R + R) ∨
      (P + c.eta hΔ) + (P + c.eta hΔ) = (R + R) + (R + R))) :
    ∀ n, ∀ P : Pt F a b, c.Odd P → c.hgt P = n → ∃ (k : ℤ) (z : Pt F a b), IsC z ∧ P = k • c.eta hΔ + z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P ho hn
    have hη := c.eta_odd hΔ
    have z0 : IsC (0 : Pt F a b) := .inl rfl
    by_cases h0 : P = 0
    · exact ⟨0, 0, z0, by rw [h0]; simp⟩
    by_cases h1 : P = c.eta hΔ
    · exact ⟨1, 0, z0, by rw [h1]; simp⟩
    by_cases h2 : P = -c.eta hΔ
    · exact ⟨-1, 0, z0, by rw [h2]; simp⟩
    by_cases h3 : c.hgt P = 0
    · exact ⟨0, P, c.hgt_const ho h3, by simp⟩
    have step : ∀ (Q R : Pt F a b), c.Odd Q → c.Odd R → Q + Q = (R + R) + (R + R) → c.hgt Q ≤ c.hgt P + 1 →
        ∃ (k : ℤ) (z : Pt F a b), IsC z ∧ Q = k • c.eta hΔ + z := by
      intro Q R hQ hR e hle
      have e1 := c.hgt_dbl hΔ hQ
      have e2 := c.hgt_dbl hΔ hR
      have e3 := c.hgt_dbl hΔ (Odd.add c hR hR)
      rw [e, e3, e2] at e1
      obtain ⟨k, z, hz, hk⟩ := ih (c.hgt R) (by omega) R hR rfl
      have hT : IsC (Q - (R + R)) := by
        apply c.two_tors hΔ
        · rw [sub_eq_add_neg]; exact Odd.add c hQ (Odd.neg c (Odd.add c hR hR))
        · have : Q - (R + R) + (Q - (R + R)) = (Q + Q) - ((R + R) + (R + R)) := by abel
          rw [this, e, sub_self]
      refine ⟨k + k, z + z + (Q - (R + R)), (hz.add hz).add hT, ?_⟩
      have : Q = (R + R) + (Q - (R + R)) := by abel
      rw [add_smul]
      nth_rewrite 1 [this]
      nth_rewrite 1 2 [hk]
      abel
    obtain ⟨R, hR, e | e⟩ := H P ho
    · exact step P R ho hR e (by omega)
    · have hp := c.hgt_par hΔ ho h0 h1 h2
      rcases le_or_gt (c.hgt (P + c.eta hΔ)) (c.hgt P + 1) with hl | hl
      · obtain ⟨k, z, hz, hk⟩ := step _ R (Odd.add c ho hη) hR e hl
        refine ⟨k - 1, z, hz, ?_⟩
        rw [sub_smul, one_smul]
        rw [← sub_eq_iff_eq_add] at hk
        rw [← sub_eq_iff_eq_add, ← hk]; abel
      · obtain ⟨k, z, hz, hk⟩ := step (P - c.eta hΔ) (R - c.eta hΔ)
          (by rw [sub_eq_add_neg]; exact Odd.add c ho (Odd.neg c hη))
          (by rw [sub_eq_add_neg]; exact Odd.add c hR (Odd.neg c hη))
          (by
            have : P - c.eta hΔ + (P - c.eta hΔ) = (P + c.eta hΔ) + (P + c.eta hΔ) -
              (c.eta hΔ + c.eta hΔ + (c.eta hΔ + c.eta hΔ)) := by abel
            rw [this, e]; abel) (by omega)
        refine ⟨k + 1, z, hz, ?_⟩
        rw [add_smul, one_smul]
        rw [sub_eq_iff_eq_add] at hk
        rw [hk]; abel

end Ctx

/-- the formula for complex multiplication -/
def Phi (a b : ℂ) (A B : RatFunc ℂ) : Prop := ∃ x y : RatFunc ℂ,
  (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * y ^ 2 = x ^ 3 + A * x + B ∧
  ¬ x = RatFunc.X ∧ ¬ x ^ 3 + A * x + B = 0 ∧ ¬ Ctx.Q4 a b A B x ∧
  ∃ m z : RatFunc ℂ, m * (x - RatFunc.X) = y - 1 ∧
    z = (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * m ^ 2 - x - RatFunc.X ∧
    ¬ z ^ 3 + A * z + B = 0 ∧ ¬ Ctx.Q4 a b A B z

namespace Ctx
variable {a b : ℂ} (c : Ctx F a b)

lemma y_ne {a' b' : ℂ} {X : RatFunc ℂ} {y : F} (h : ((curve a' b').baseChange F).toAffine.Nonsingular (c.i X) y) :
    y ≠ 0 ↔ ¬ X ^ 3 + algebraMap ℂ _ a' * X + algebraMap ℂ _ b' = 0 := by
  rw [not_iff_not]
  have he := eq_bc h
  have : c.i (X ^ 3 + algebraMap ℂ _ a' * X + algebraMap ℂ _ b') = y ^ 2 := by
    rw [he]; simp only [map_add, map_mul, map_pow, c.i_const]
  constructor
  · intro h0
    apply c.iinj
    rw [this, h0, map_zero]; ring
  · intro h0
    rw [h0, map_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this.symm

theorem phi_iff (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : Phi a b (algebraMap ℂ _ a) (algebraMap ℂ _ b) ↔
    ∃ P : Pt F a b, ∀ (n : ℤ) (z : Pt F a b), IsC z → P ≠ n • c.eta hΔ + z := by
  have hη := c.eta_odd hΔ
  constructor
  · rintro ⟨x, y, he, hxt, hf, hq, m, z, hm, hz, hf', hq'⟩
    have hP := c.mk_ns hΔ he
    have hPo := c.mk_odd hP
    have hx' : x - RatFunc.X ≠ 0 := sub_ne_zero.2 hxt
    obtain rfl : m = (y - 1) / (x - RatFunc.X) := by rw [eq_div_iff hx', hm]
    obtain ⟨y1, k1, e1⟩ := c.add_e hxt hP (c.ns_e hΔ (one_pow 2))
    rw [← hz] at k1
    have e1' : (Point.some _ _ hP + c.eta hΔ : Pt F a b) = .some _ _ k1 := by
      rw [eta, e1]; simp only [hz]
    refine ⟨.some _ _ hP, fun n k hk e => ?_⟩
    have hko : c.Odd k := by
      have : k = .some _ _ hP + -(n • c.eta hΔ) := by rw [e]; abel
      rw [this]; exact Odd.add c hPo (Odd.neg c (Odd.zsmul c hη n))
    have hkk : k + k = 0 := by
      have h1 := c.S_const hk
      rw [Odd, h1] at hko
      nth_rewrite 1 [hko]; abel
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · apply hq
      refine (c.Q4_iff hΔ hP ((c.y_ne hP).2 hf)).2 ⟨j • c.eta hΔ, Odd.zsmul c hη j, ?_⟩
      rw [e, two_mul, add_smul]
      have : ∀ u : Pt F a b, u + u + k + (u + u + k) = u + u + (u + u) + (k + k) := fun u => by abel
      rw [this, hkk, add_zero]
    · apply hq'
      refine (c.Q4_iff hΔ k1 ((c.y_ne k1).2 hf')).2 ⟨j • c.eta hΔ + c.eta hΔ, Odd.add c (Odd.zsmul c hη j) hη, ?_⟩
      rw [← e1', e, two_mul, add_smul, add_smul, one_smul]
      have : ∀ u v : Pt F a b, u + u + v + k + v + (u + u + v + k + v) =
        u + v + (u + v) + (u + v + (u + v)) + (k + k) := fun u v => by abel
      rw [this, hkk, add_zero]
  · rintro ⟨P, hP⟩
    by_contra hphi
    obtain ⟨Q, k, hQ, hk, rfl⟩ := c.decomp hΔ P
    have H : ∀ P : Pt F a b, c.Odd P → ∃ R : Pt F a b, c.Odd R ∧ (P + P = (R + R) + (R + R) ∨
      (P + c.eta hΔ) + (P + c.eta hΔ) = (R + R) + (R + R)) := by
      intro P ho
      have o0 : c.Odd (0 : Pt F a b) := Odd.zero c
      rcases P with _ | ⟨x, y, hn⟩
      · exact ⟨0, o0, .inl rfl⟩
      obtain ⟨X, Y, rfl, rfl, he⟩ := c.odd_some ho
      by_cases hX : X = RatFunc.X
      · subst hX
        rcases c.x_eq hΔ hn with h | h
        · exact ⟨c.eta hΔ, hη, .inr (by rw [h])⟩
        · exact ⟨0, o0, .inr (by rw [h]; simp)⟩
      by_cases hy : c.i Y * c.w = 0
      · exact ⟨0, o0, .inl (by rw [dbl_zero (bc1 _ _) (bc3 _ _) hn hy]; simp)⟩
      by_contra hno
      push Not at hno
      apply hphi
      have hx' : X - RatFunc.X ≠ 0 := sub_ne_zero.2 hX
      obtain ⟨y1, k1, e1⟩ := c.add_e hX hn (c.ns_e hΔ (one_pow 2))
      have e1' : (Point.some _ _ hn + c.eta hΔ : Pt F a b) = .some _ _ k1 := e1
      have hy1 : y1 ≠ 0 := by
        intro h0
        apply (hno 0 o0).2
        rw [e1', dbl_zero (bc1 _ _) (bc3 _ _) k1 h0]; simp
      refine ⟨X, Y, he, hX, (c.y_ne hn).1 hy, ?_, (Y - 1) / (X - RatFunc.X), _, div_mul_cancel₀ _ hx', rfl,
        (c.y_ne k1).1 hy1, ?_⟩
      · intro hq
        obtain ⟨R, hR, e⟩ := (c.Q4_iff hΔ hn hy).1 hq
        exact (hno R hR).1 e
      · intro hq
        obtain ⟨R, hR, e⟩ := (c.Q4_iff hΔ k1 hy1).1 hq
        exact (hno R hR).2 (by rw [e1', e])
    obtain ⟨n, z, hz, e⟩ := c.descent hΔ H _ Q hQ rfl
    exact hP n (z + k) (hz.add hk) (by rw [e]; abel)

/-- nonconstant maps -/
theorem isog_iff (c : Ctx F a b) {a' b' : ℂ} (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) : (∃ P : Pt F a' b', ¬ IsC P) ↔
    ∃ x y : RatFunc ℂ, (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * y ^ 2 =
      x ^ 3 + algebraMap ℂ _ a' * x + algebraMap ℂ _ b' ∧ ¬ ∃ z, x = algebraMap ℂ _ z := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Q, k, hQ, hk, rfl⟩ := c.decomp hΔ P
    rcases Q with _ | ⟨x, y, hn⟩
    · exact absurd (by rw [show (Point.zero : Pt F a' b') = 0 from rfl, zero_add]; exact hk) hP
    obtain ⟨X, Y, rfl, rfl, he⟩ := c.odd_some hQ
    refine ⟨X, Y, he, ?_⟩
    rintro ⟨z, rfl⟩
    exact hP ((c.constX he).add hk)
  · rintro ⟨x, y, he, hx⟩
    have hP := c.mk_ns hΔ he
    refine ⟨.some _ _ hP, ?_⟩
    rintro (h | ⟨u, v, h, e⟩)
    · exact absurd h (Point.some_ne_zero _)
    · simp only [Point.some.injEq] at e
      exact hx ⟨u, c.iinj (by rw [e.1, c.i_const])⟩

end Ctx
end CMpart
section FFpart
open WeierstrassCurve WeierstrassCurve.Affine OMA.S_arxiv_2508_17485_c2 Polynomial

theorem ctx_abs {R L : Type} [CommRing R] [IsDomain R] [Algebra ℂ[X] R] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra ℂ L] (a b : ℂ) (of : ℂ[X] →+* R) (Y : R) (hYY : Y ^ 2 = of (X ^ 3 + C a * X + C b))
    (hspan : ∀ z : R, ∃ p q : ℂ[X], z = of p + of q * Y) (hzero : ∀ p q : ℂ[X], of p + of q * Y = 0 → p = 0 ∧ q = 0)
    (s₀ : R →+* R) (s₀of : ∀ p, s₀ (of p) = of p) (s₀Y : s₀ Y = -Y)
    (algL : ∀ z : ℂ, algebraMap ℂ L z = algebraMap R L (of (C z))) :
    ∃ c : Ctx L a b, c.i RatFunc.X = algebraMap R L (of X) ∧ c.w = algebraMap R L Y := by
  have s₀s : ∀ z, s₀ (s₀ z) = z := fun z => by
    obtain ⟨p, q, rfl⟩ := hspan z
    simp only [map_add, map_mul, s₀of, s₀Y, map_neg, neg_neg]
  have s₀inj : Function.Injective s₀ := fun x y h => by rw [← s₀s x, h, s₀s]
  let φ : R →+* L := algebraMap R L
  have φinj : Function.Injective φ := IsFractionRing.injective R L
  let s₁ : L →+* L := IsFractionRing.lift (g := φ.comp s₀) (φinj.comp s₀inj)
  have s₁φ : ∀ z, s₁ (φ z) = φ (s₀ z) := fun z => IsFractionRing.lift_algebraMap _ z
  have comm : ∀ z : ℂ, s₁ (algebraMap ℂ L z) = algebraMap ℂ L z := fun z => by
    rw [algL]; change s₁ (φ _) = φ _; rw [s₁φ, s₀of]
  let s : L →ₐ[ℂ] L := { s₁ with commutes' := comm }
  have sφ : ∀ z, s (φ z) = φ (s₀ z) := s₁φ
  have ofinj : Function.Injective of := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact (hzero p 0 (by rw [hp, map_zero, zero_mul, add_zero])).1
  let g : ℂ[X] →ₐ[ℂ] L := { φ.comp of with commutes' := fun z => (algL z).symm }
  have gdef : ∀ p, g p = φ (of p) := fun p => rfl
  have ginj : Function.Injective g := φinj.comp ofinj
  let i : RatFunc ℂ →ₐ[ℂ] L := RatFunc.liftAlgHom g (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective g ginj)
  have ip : ∀ p : ℂ[X], i (algebraMap ℂ[X] (RatFunc ℂ) p) = φ (of p) := fun p => by
    have := RatFunc.liftAlgHom_apply_div g (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective g ginj) p 1
    rw [map_one, div_one, map_one, div_one] at this
    exact this
  have iX : i RatFunc.X = φ (of X) := by
    rw [← RatFunc.algebraMap_X, ip]
  refine ⟨⟨i, s, φ Y, ?_, ?_, ?_, ?_, ?_⟩, iX, rfl⟩
  · intro k
    rw [← RatFunc.num_div_denom k, map_div₀, map_div₀, ip, ip, sφ, sφ, s₀of, s₀of]
  · rw [sφ, s₀Y, map_neg]
  · intro h
    have h0 : Y = 0 := φinj (by rw [h, map_zero])
    have := (hzero 0 1 (by rw [h0]; simp)).2
    exact one_ne_zero this
  · rw [← map_pow, hYY, ← ip]
    congr 1
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, algC]
  · intro z
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨p, q, rfl⟩ := hspan u
    obtain ⟨p', q', rfl⟩ := hspan v
    have hv0 : of p' + of q' * Y ≠ 0 := nonZeroDivisors.ne_zero hv
    set D : ℂ[X] := X ^ 3 + C a * X + C b with hD
    set N : ℂ[X] := p' ^ 2 - q' ^ 2 * D with hN
    have hNf : (of p' + of q' * Y) * (of p' - of q' * Y) = of N := by
      rw [hN, map_sub, map_mul, map_pow, map_pow, ← hYY]; ring
    have hc0 : of p' - of q' * Y ≠ 0 := by
      intro h
      apply hv0
      have := congrArg s₀ h
      simpa only [map_sub, map_mul, s₀of, s₀Y, map_zero, mul_neg, sub_neg_eq_add] using this
    have hN0 : of N ≠ 0 := by rw [← hNf]; exact mul_ne_zero hv0 hc0
    have hφN : φ (of N) ≠ 0 := by rw [Ne, ← map_zero φ]; exact φinj.ne hN0
    have hφv : φ (of p' + of q' * Y) ≠ 0 := by rw [Ne, ← map_zero φ]; exact φinj.ne hv0
    refine ⟨algebraMap ℂ[X] (RatFunc ℂ) (p * p' - q * q' * D) / algebraMap ℂ[X] (RatFunc ℂ) N,
      algebraMap ℂ[X] (RatFunc ℂ) (q * p' - p * q') / algebraMap ℂ[X] (RatFunc ℂ) N, ?_⟩
    rw [map_div₀, map_div₀, ip, ip, ip, div_mul_eq_mul_div, ← add_div, ← map_mul, ← map_add]
    change φ _ / φ _ = _
    rw [div_eq_div_iff hφv hφN, ← map_mul, ← map_mul]
    congr 1
    rw [← hNf]
    simp only [map_sub, map_mul, ← hYY]
    ring

theorem exists_ctx (a b : ℂ) : ∃ c : Ctx (curve a b).toAffine.FunctionField a b,
    c.i RatFunc.X = xFun (curve a b) ∧ c.w = yFun (curve a b) := by
  have e : (curve a b).toAffine.polynomial = X ^ 2 + C (C 0 * X + C 0) * X -
      C (X ^ 3 + C 0 * X ^ 2 + C a * X + C b) := rfl
  have hYY : (CoordinateRing.mk (curve a b).toAffine X) ^ 2 =
      algebraMap ℂ[X] (curve a b).toAffine.CoordinateRing (X ^ 3 + C a * X + C b) := by
    have h := (congrArg (CoordinateRing.mk (curve a b).toAffine) e).symm.trans AdjoinRoot.mk_self
    have key : CoordinateRing.mk (curve a b).toAffine (X ^ 2 + C (C 0 * X + C 0) * X -
      C (X ^ 3 + C 0 * X ^ 2 + C a * X + C b)) = (CoordinateRing.mk (curve a b).toAffine X) ^ 2 +
        algebraMap ℂ[X] (curve a b).toAffine.CoordinateRing (C 0 * X + C 0) * CoordinateRing.mk (curve a b).toAffine X -
        algebraMap ℂ[X] (curve a b).toAffine.CoordinateRing (X ^ 3 + C 0 * X ^ 2 + C a * X + C b) := by
      rw [map_sub, map_add, map_mul, map_pow]; rfl
    have z0 : (C 0 * X + C 0 : ℂ[X]) = 0 := by simp
    have z1 : (X ^ 3 + C 0 * X ^ 2 + C a * X + C b : ℂ[X]) = X ^ 3 + C a * X + C b := by simp
    rw [key, z0, z1, map_zero, zero_mul, add_zero, sub_eq_zero] at h
    exact h
  exact ctx_abs (R := (curve a b).toAffine.CoordinateRing) a b (algebraMap ℂ[X] (curve a b).toAffine.CoordinateRing)
    (CoordinateRing.mk (curve a b).toAffine X) hYY
    (fun z => by
      obtain ⟨p, q, h⟩ := CoordinateRing.exists_smul_basis_eq z
      exact ⟨p, q, by rw [← h, Algebra.smul_def, Algebra.smul_def, mul_one]⟩)
    (fun p q h => by
      apply CoordinateRing.smul_basis_eq_zero (W' := (curve a b).toAffine)
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]; exact h)
    (AdjoinRoot.lift (algebraMap ℂ[X] (curve a b).toAffine.CoordinateRing)
      (-(CoordinateRing.mk (curve a b).toAffine X)) (by
        refine (congrArg (eval₂ _ _) e).trans ?_
        simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, C_0, zero_mul, add_zero, map_zero,
          neg_sq]
        rw [hYY, sub_self]))
    (fun p => AdjoinRoot.lift_of _) (AdjoinRoot.lift_root _) (fun z => rfl)

end FFpart
section DefPart
open FirstOrder FirstOrder.Language

/-- definable predicates -/
def Dfn {M : Type} [FirstOrder.Language.ring.Structure M] {α : Type} (p : (α → M) → Prop) : Prop :=
  ∃ φ : FirstOrder.Language.ring.Formula α, ∀ v, φ.Realize v ↔ p v

def Tm {M : Type} [FirstOrder.Language.ring.Structure M] {α : Type} (f : (α → M) → M) : Prop :=
  ∃ t : FirstOrder.Language.ring.Term α, ∀ v, t.realize v = f v

section
variable {M : Type} [Field M] [FirstOrder.Ring.CompatibleRing M] {α : Type}

lemma Tm.var (i : α) : Tm (fun v : α → M => v i) := ⟨Term.var i, fun v => rfl⟩
lemma Tm.add {f g : (α → M) → M} (hf : Tm f) (hg : Tm g) : Tm (fun v => f v + g v) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨s, hs⟩ := hg
  exact ⟨t + s, fun v => by simp [ht, hs]⟩
lemma Tm.mul {f g : (α → M) → M} (hf : Tm f) (hg : Tm g) : Tm (fun v => f v * g v) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨s, hs⟩ := hg
  exact ⟨t * s, fun v => by simp [ht, hs]⟩
lemma Tm.neg {f : (α → M) → M} (hf : Tm f) : Tm (fun v => - f v) := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨-t, fun v => by simp [ht]⟩
lemma Tm.sub {f g : (α → M) → M} (hf : Tm f) (hg : Tm g) : Tm (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma Tm.pow {f : (α → M) → M} (hf : Tm f) (n : ℕ) : Tm (fun v => f v ^ n) := by
  induction n with
  | zero => exact ⟨1, fun v => by simp⟩
  | succ n ih => simpa only [pow_succ] using ih.mul hf
lemma Tm.nat (n : ℕ) : Tm (fun _ : α → M => (n : M)) := by
  induction n with
  | zero => exact ⟨0, fun v => by simp⟩
  | succ n ih =>
    have h1 : Tm (fun _ : α → M => (1 : M)) := ⟨1, fun v => by simp⟩
    simpa only [Nat.cast_succ] using ih.add h1
lemma Tm.ofNat (n : ℕ) [n.AtLeastTwo] : Tm (fun _ : α → M => (OfNat.ofNat n : M)) := by
  simpa using Tm.nat (M := M) (α := α) (OfNat.ofNat n)
lemma Tm.zero : Tm (fun _ : α → M => (0 : M)) := ⟨0, fun v => by simp⟩
lemma Tm.one : Tm (fun _ : α → M => (1 : M)) := ⟨1, fun v => by simp⟩

lemma Dfn.eq {f g : (α → M) → M} (hf : Tm f) (hg : Tm g) : Dfn (fun v => f v = g v) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨s, hs⟩ := hg
  exact ⟨t.equal s, fun v => by simp [Formula.realize_equal, ht, hs]⟩
lemma Dfn.and {p q : (α → M) → Prop} (hp : Dfn p) (hq : Dfn q) : Dfn (fun v => p v ∧ q v) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨s, hs⟩ := hq
  exact ⟨t ⊓ s, fun v => by simp [Formula.realize_inf, ht, hs]⟩
lemma Dfn.not {p : (α → M) → Prop} (hp : Dfn p) : Dfn (fun v => ¬ p v) := by
  obtain ⟨t, ht⟩ := hp
  exact ⟨∼t, fun v => by simp [Formula.realize_not, ht]⟩
lemma Dfn.ex {p : M → (α → M) → Prop} (hp : Dfn (fun w : α ⊕ Unit → M => p (w (.inr ())) (fun a => w (.inl a)))) :
    Dfn (fun v => ∃ x, p x v) := by
  obtain ⟨t, ht⟩ := hp
  refine ⟨t.iExs Unit, fun v => ?_⟩
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i (), by simpa using (ht _).1 hi⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, (ht _).2 (by simpa using hx)⟩

lemma definable₁_of {s : Set M} {t : M} {p : M → M → Prop} (h : Dfn (fun v : Bool → M => p (v false) (v true)))
    (hs : ∀ x, x ∈ s ↔ p t x) : Set.Definable₁ {t} FirstOrder.Language.ring s := by
  obtain ⟨φ, hφ⟩ := h
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (fun b => if b then .inr 0 else .inl ⟨t, rfl⟩), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, hφ, hs]
  simp

lemma definable₂_of {s : Set (M × M)} {t : M} {p : M → M → M → Prop}
    (h : Dfn (fun v : Option Bool → M => p (v none) (v (some false)) (v (some true))))
    (hs : ∀ x y, (x, y) ∈ s ↔ p t x y) : Set.Definable₂ {t} FirstOrder.Language.ring s := by
  obtain ⟨φ, hφ⟩ := h
  rw [Set.Definable₂, Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (fun b => match b with | none => .inl ⟨t, rfl⟩ | some false => .inr 0 | some true => .inr 1), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, hφ, hs]
  simp
end
end DefPart
section Final
open WeierstrassCurve WeierstrassCurve.Affine OMA.S_arxiv_2508_17485_c2

lemma hasCM_iff (a b : ℂ) [h : (curve a b).IsElliptic] :
    HasCM (curve a b) ↔ Phi a b (algebraMap ℂ _ a) (algebraMap ℂ _ b) := by
  classical
  obtain ⟨c, h1, h2⟩ := exists_ctx a b
  have hΔ := (ell_iff a b).1 h
  have hid : idMap (curve a b) = c.eta hΔ := by
    unfold idMap Ctx.eta Point.mk
    simp only [Point.some.injEq]
    exact ⟨h1.symm, by rw [map_one, one_mul, h2]⟩
  rw [c.phi_iff hΔ, HasCM, hid]
  have inst : ∀ x y : DecidableEq (curve a b).toAffine.FunctionField, x = y := fun x y => Subsingleton.elim x y
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun n z hz => ?_⟩
    have := hφ n z hz
    convert this
  · rintro ⟨φ, hφ⟩
    refine ⟨φ, fun n z hz => ?_⟩
    have := hφ n z hz
    convert this

lemma isog_iff' (a b a' b' : ℂ) (hΔ : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) :
    IsIsogenous (curve a b) (curve a' b') ↔
    ∃ x y : RatFunc ℂ, (RatFunc.X ^ 3 + algebraMap ℂ _ a * RatFunc.X + algebraMap ℂ _ b) * y ^ 2 =
      x ^ 3 + algebraMap ℂ _ a' * x + algebraMap ℂ _ b' ∧ ¬ ∃ z, x = algebraMap ℂ _ z := by
  classical
  obtain ⟨c, h1, h2⟩ := exists_ctx a b
  exact c.isog_iff hΔ

/-- constants, by the curve `y² = x³ - x` -/
lemma const_iff (x : RatFunc ℂ) : (∃ z : ℂ, x = algebraMap ℂ _ z) ↔ ∃ y, y ^ 2 = x ^ 3 - x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 - z) (by norm_num : 0 < 2)
    exact ⟨algebraMap ℂ _ y, by rw [← map_pow, hy, map_sub, map_pow]⟩
  · rintro ⟨y, hy⟩
    exact ell_const (-1) 0 (by norm_num) x y (by rw [hy, map_neg, map_one, map_zero]; ring)

theorem dfn_const : Dfn (fun v : Bool → RatFunc ℂ => ∃ y, y ^ 2 = v true ^ 3 - v true) := by
  apply Dfn.ex
  apply Dfn.eq <;> repeat first | exact Tm.var _ | apply Tm.sub | apply Tm.pow

theorem main_const : Set.Definable₁ {RatFunc.X} FirstOrder.Language.ring (Set.range const) := by
  refine definable₁_of (p := fun _ x => ∃ y, y ^ 2 = x ^ 3 - x) dfn_const (fun x => ?_)
  rw [← const_iff]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩

lemma dfn_K {α : Type} (i : α) : Dfn (fun v : α → RatFunc ℂ => ∃ y, y ^ 2 = v i ^ 3 - v i) := by
  apply Dfn.ex
  apply Dfn.eq <;> repeat first | exact Tm.var _ | apply Tm.sub | apply Tm.pow

/-- `Q4` with all parameters in `ℂ(t)` -/
def Q4K (t A B X : RatFunc ℂ) : Prop := ∃ R Y U V : RatFunc ℂ,
  (t ^ 3 + A * t + B) * Y ^ 2 = R ^ 3 + A * R + B ∧
    U * (4 * (R ^ 3 + A * R + B)) = R ^ 4 - 2 * A * R ^ 2 - 8 * B * R + A ^ 2 ∧
    V * (4 * (U ^ 3 + A * U + B)) = U ^ 4 - 2 * A * U ^ 2 - 8 * B * U + A ^ 2 ∧
    V * (4 * (X ^ 3 + A * X + B)) = X ^ 4 - 2 * A * X ^ 2 - 8 * B * X + A ^ 2

set_option maxHeartbeats 2000000 in
lemma dfn_q4 {α : Type} (i j k l : α) : Dfn (fun v : α → RatFunc ℂ => Q4K (v i) (v j) (v k) (v l)) := by
  unfold Q4K
  repeat' first
    | exact dfn_K _ | (apply Dfn.ex; beta_reduce) | apply Dfn.and | apply Dfn.not
  all_goals
    apply Dfn.eq <;> repeat' first
      | exact Tm.var _ | exact Tm.ofNat _ | exact Tm.one | exact Tm.zero | apply Tm.add | apply Tm.sub | apply Tm.mul | apply Tm.pow

/-- `Phi` with all parameters in `ℂ(t)` -/
def PhiK (t A B : RatFunc ℂ) : Prop := ∃ x y : RatFunc ℂ,
  (t ^ 3 + A * t + B) * y ^ 2 = x ^ 3 + A * x + B ∧ ¬ x = t ∧ ¬ x ^ 3 + A * x + B = 0 ∧ ¬ Q4K t A B x ∧
  ∃ m z : RatFunc ℂ, m * (x - t) = y - 1 ∧ z = (t ^ 3 + A * t + B) * m ^ 2 - x - t ∧
    ¬ z ^ 3 + A * z + B = 0 ∧ ¬ Q4K t A B z

set_option maxHeartbeats 2000000 in
lemma dfn_phi {α : Type} (i j k : α) : Dfn (fun v : α → RatFunc ℂ => PhiK (v i) (v j) (v k)) := by
  unfold PhiK
  repeat' first
    | exact dfn_K _ | exact dfn_q4 _ _ _ _ | (apply Dfn.ex; beta_reduce) | apply Dfn.and | apply Dfn.not
  all_goals
    apply Dfn.eq <;> repeat' first
      | exact Tm.var _ | exact Tm.ofNat _ | exact Tm.one | exact Tm.zero | apply Tm.add | apply Tm.sub | apply Tm.mul | apply Tm.pow

/-- the defining condition of CM -/
def CMK (t x : RatFunc ℂ) : Prop := ∃ A B : RatFunc ℂ, (∃ y, y ^ 2 = A ^ 3 - A) ∧ (∃ y, y ^ 2 = B ^ 3 - B) ∧
  ¬ 4 * A ^ 3 + 27 * B ^ 2 = 0 ∧ x * (4 * A ^ 3 + 27 * B ^ 2) = 6912 * A ^ 3 ∧ PhiK t A B

set_option maxHeartbeats 2000000 in
theorem dfn_cm : Dfn (fun v : Bool → RatFunc ℂ => CMK (v false) (v true)) := by
  unfold CMK
  repeat' first
    | exact dfn_K _ | exact dfn_q4 _ _ _ _ | exact dfn_phi _ _ _ | (apply Dfn.ex; beta_reduce) | apply Dfn.and | apply Dfn.not
  all_goals
    apply Dfn.eq <;> repeat' first
      | exact Tm.var _ | exact Tm.ofNat _ | exact Tm.one | exact Tm.zero | apply Tm.add | apply Tm.sub | apply Tm.mul | apply Tm.pow

/-- the defining condition of Isog -/
def IsogK (t u v : RatFunc ℂ) : Prop := ∃ A B A' B' : RatFunc ℂ, (∃ y, y ^ 2 = A ^ 3 - A) ∧ (∃ y, y ^ 2 = B ^ 3 - B) ∧
  (∃ y, y ^ 2 = A' ^ 3 - A') ∧ (∃ y, y ^ 2 = B' ^ 3 - B') ∧
  ¬ 4 * A ^ 3 + 27 * B ^ 2 = 0 ∧ ¬ 4 * A' ^ 3 + 27 * B' ^ 2 = 0 ∧
  u * (4 * A ^ 3 + 27 * B ^ 2) = 6912 * A ^ 3 ∧ v * (4 * A' ^ 3 + 27 * B' ^ 2) = 6912 * A' ^ 3 ∧
  ∃ x y, (t ^ 3 + A * t + B) * y ^ 2 = x ^ 3 + A' * x + B' ∧ ¬ ∃ y, y ^ 2 = x ^ 3 - x

set_option maxHeartbeats 2000000 in
theorem dfn_isog : Dfn (fun v : Option Bool → RatFunc ℂ => IsogK (v none) (v (some false)) (v (some true))) := by
  unfold IsogK
  repeat' first
    | exact dfn_K _ | exact dfn_q4 _ _ _ _ | exact dfn_phi _ _ _ | (apply Dfn.ex; beta_reduce) | apply Dfn.and | apply Dfn.not
  all_goals
    apply Dfn.eq <;> repeat' first
      | exact Tm.var _ | exact Tm.ofNat _ | exact Tm.one | exact Tm.zero | apply Tm.add | apply Tm.sub | apply Tm.mul | apply Tm.pow

lemma disc_alg (a b : ℂ) : 4 * algebraMap ℂ (RatFunc ℂ) a ^ 3 + 27 * algebraMap ℂ (RatFunc ℂ) b ^ 2 =
    algebraMap ℂ _ (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]

lemma disc_ne (a b : ℂ) : ¬ 4 * algebraMap ℂ (RatFunc ℂ) a ^ 3 + 27 * algebraMap ℂ (RatFunc ℂ) b ^ 2 = 0 ↔
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [disc_alg, map_eq_zero]

/-- the `j`-invariant inside `ℂ(t)` -/
lemma j_alg (a b : ℂ) [h : (curve a b).IsElliptic] (x : RatFunc ℂ) :
    x * (4 * algebraMap ℂ (RatFunc ℂ) a ^ 3 + 27 * algebraMap ℂ (RatFunc ℂ) b ^ 2) =
      6912 * algebraMap ℂ (RatFunc ℂ) a ^ 3 ↔ const ((curve a b).j) = x := by
  have hΔ := (ell_iff a b).1 h
  have hj := (j_eq a b _).1 rfl
  have hj' := congrArg (algebraMap ℂ (RatFunc ℂ)) hj
  rw [map_mul, ← disc_alg] at hj'
  have e : algebraMap ℂ (RatFunc ℂ) (6912 * a ^ 3) = 6912 * algebraMap ℂ (RatFunc ℂ) a ^ 3 := by
    simp only [map_mul, map_pow, map_ofNat]
  rw [e] at hj'
  rw [← hj', const]
  constructor
  · intro h1; exact (mul_right_cancel₀ ((disc_ne a b).2 hΔ) h1).symm
  · rintro rfl; rfl

theorem main_cm : Set.Definable₁ {RatFunc.X} FirstOrder.Language.ring (const '' CM) := by
  refine definable₁_of (p := CMK) dfn_cm (fun x => ?_)
  constructor
  · rintro ⟨j, ⟨a, b, h, hcm, rfl⟩, rfl⟩
    exact ⟨algebraMap ℂ _ a, algebraMap ℂ _ b, (const_iff _).1 ⟨a, rfl⟩, (const_iff _).1 ⟨b, rfl⟩,
      (disc_ne a b).2 ((ell_iff a b).1 h), (j_alg a b _).2 rfl, (hasCM_iff a b).1 hcm⟩
  · rintro ⟨A, B, hA, hB, hd, hj, hphi⟩
    obtain ⟨a, rfl⟩ := (const_iff _).2 hA
    obtain ⟨b, rfl⟩ := (const_iff _).2 hB
    have h := (ell_iff a b).2 ((disc_ne a b).1 hd)
    exact ⟨_, ⟨a, b, h, (hasCM_iff a b).2 hphi, rfl⟩, (j_alg a b _).1 hj⟩

theorem main_isog : Set.Definable₂ {RatFunc.X} FirstOrder.Language.ring (Prod.map const const '' Isog) := by
  refine definable₂_of (p := IsogK) dfn_isog (fun u v => ?_)
  constructor
  · rintro ⟨⟨j, j'⟩, ⟨a, b, a', b', h, h', hi, e1, e2⟩, e⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at e e1 e2
    obtain ⟨x, y, h1, h2⟩ := (isog_iff' a b a' b' ((ell_iff a' b').1 h')).1 hi
    exact ⟨algebraMap ℂ _ a, algebraMap ℂ _ b, algebraMap ℂ _ a', algebraMap ℂ _ b', (const_iff _).1 ⟨a, rfl⟩,
      (const_iff _).1 ⟨b, rfl⟩, (const_iff _).1 ⟨a', rfl⟩, (const_iff _).1 ⟨b', rfl⟩,
      (disc_ne a b).2 ((ell_iff a b).1 h), (disc_ne a' b').2 ((ell_iff a' b').1 h'),
      (j_alg a b _).2 (by rw [e1, e.1]), (j_alg a' b' _).2 (by rw [e2, e.2]), x, y, h1,
      by rw [← const_iff]; exact h2⟩
  · rintro ⟨A, B, A', B', hA, hB, hA', hB', hd, hd', hj, hj', x, y, h1, h2⟩
    obtain ⟨a, rfl⟩ := (const_iff _).2 hA
    obtain ⟨b, rfl⟩ := (const_iff _).2 hB
    obtain ⟨a', rfl⟩ := (const_iff _).2 hA'
    obtain ⟨b', rfl⟩ := (const_iff _).2 hB'
    have h := (ell_iff a b).2 ((disc_ne a b).1 hd)
    have h' := (ell_iff a' b').2 ((disc_ne a' b').1 hd')
    refine ⟨((curve a b).j, (curve a' b').j), ⟨a, b, a', b', h, h', ?_, rfl, rfl⟩, ?_⟩
    · exact (isog_iff' a b a' b' ((disc_ne a' b').1 hd')).2 ⟨x, y, h1, by rw [const_iff]; exact h2⟩
    · simp only [Prod.map_apply, (j_alg a b _).1 hj, (j_alg a' b' _).1 hj']
end Final

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485_c2.main :=
  ⟨main_const, main_cm, main_isog⟩
