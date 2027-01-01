import OMAStatements.S_mo_483445_c2

/-!
# Proof of mo-483445-c2 (Hiary's identity (29) for `χ(1 + C₁x)`)

Write `a_p = q.factorization p`, `C₁ = C1 q`, `D₁ = D1 q`, `c_p = C1 (p^{a_p})`,
`d_p = D1 (p^{a_p})`.

* Prime powers: `(p^a).factorization = single p a`, so `C1 (p^a) = p^{⌈a/2⌉}` and
  `D1 (p^a) = p^{a-⌈a/2⌉}`; since `⌈a/2⌉ ≤ a`, `c_p d_p = p^{a_p}`.
* Multiplicativity: `C1 q` is by definition the product over the prime factors of `q`, so
  `C₁ = ∏_p c_p`, likewise `D₁ = ∏_p d_p`, and `C₁ D₁ = ∏_p p^{a_p} = q`.
* First equality: the hypothesis `χ = ∏_p χ_p` at `n = 1 + C₁x`.
* Second equality (the point of the question): `c_p ∣ C₁`, say `C₁ = c_p M_p`. Then
  `1 + C₁x = 1 + c_p (M_p x)`, so the local identity applied at `y = M_p x` (not at `y = x`)
  gives `χ_p(1 + C₁x) = exp(2πi L_p M_p x / d_p)` with `M_p = C₁/c_p`, and the product of the
  exponentials is the exponential of the sum (`Complex.exp_sum`).
* Third equality: `(C₁/c_p)/d_p = C₁/(c_p d_p) = C₁/p^{a_p}`, termwise, as complex numbers.
* Fourth equality: `C₁ = q/D₁`, so `x C₁ ∑_p L_p/p^{a_p} = L̃ x / D₁` with `L̃ = q ∑_p L_p/p^{a_p}`.
All equalities hold already between the arguments of `exp`; no reduction modulo `1` is used.

Prior work: G. A. Hiary, https://arxiv.org/abs/1510.00950, proof of Lemma 3.3, displays
(28)–(30), where this step is stated; comment by tomos on https://mathoverflow.net/questions/483445
(the Chinese remainder decomposition behind `χ = ∏ χ_j`); the other comments on the page (the
asker, Alec Rhea) concern the wording of the post.
Proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_483445_c2_aux
open OMA.S_mo_483445_c2 Complex

theorem ceil_half_le (a : ℕ) : ⌈(a : ℚ) / 2⌉₊ ≤ a := by
  rw [Nat.ceil_le]
  have : (0 : ℚ) ≤ a := by positivity
  linarith

theorem C1_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : C1 (p ^ a) = p ^ ⌈(a : ℚ) / 2⌉₊ := by
  unfold C1
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  simp

theorem D1_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : D1 (p ^ a) = p ^ (a - ⌈(a : ℚ) / 2⌉₊) := by
  unfold D1
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  simp

theorem C1_mul_D1_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    C1 (p ^ a) * D1 (p ^ a) = p ^ a := by
  rw [C1_prime_pow hp, D1_prime_pow hp, ← pow_add, Nat.add_sub_cancel' (ceil_half_le a)]

theorem C1_eq (q : ℕ) : C1 q = ∏ p ∈ q.primeFactors, C1 (p ^ q.factorization p) := by
  unfold C1
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← C1, C1_prime_pow (Nat.prime_of_mem_primeFactors hp)]

theorem D1_eq (q : ℕ) : D1 q = ∏ p ∈ q.primeFactors, D1 (p ^ q.factorization p) := by
  unfold D1
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← D1, D1_prime_pow (Nat.prime_of_mem_primeFactors hp)]

theorem C1_mul_D1 {q : ℕ} (hq : q ≠ 0) : C1 q * D1 q = q := by
  rw [C1_eq, D1_eq, ← Finset.prod_mul_distrib]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq]
  exact Finset.prod_congr rfl fun p hp => C1_mul_D1_prime_pow (Nat.prime_of_mem_primeFactors hp) _

theorem C1_prime_pow_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) : C1 (p ^ a) ≠ 0 := by
  rw [C1_prime_pow hp]; exact pow_ne_zero _ hp.ne_zero

theorem D1_prime_pow_ne_zero {p : ℕ} (hp : p.Prime) (a : ℕ) : D1 (p ^ a) ≠ 0 := by
  rw [D1_prime_pow hp]; exact pow_ne_zero _ hp.ne_zero

theorem D1_ne_zero {q : ℕ} (hq : q ≠ 0) : D1 q ≠ 0 := by
  intro h
  have := C1_mul_D1 hq
  rw [h, mul_zero] at this
  exact hq this.symm

end OMA_mo_483445_c2_aux

open OMA_mo_483445_c2_aux in
theorem OMA.solution : type_of% @OMA.S_mo_483445_c2.main := by
  intro q hq χ χj hχ L hL x
  have hq0 : q ≠ 0 := hq.ne'
  refine ⟨hχ _, ?_, ?_, ?_⟩
  · have key : ∀ p ∈ q.primeFactors,
        χj p ((1 + (OMA.S_mo_483445_c2.C1 q : ℤ) * x : ℤ) : ZMod (p ^ q.factorization p)) =
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) *
            ((L p : ℂ) * ((OMA.S_mo_483445_c2.C1 q : ℂ) /
              (OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) : ℂ)) /
              (OMA.S_mo_483445_c2.D1 (p ^ q.factorization p) : ℂ))) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨M, hM⟩ : OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) ∣ OMA.S_mo_483445_c2.C1 q := by
        rw [C1_eq q]; exact Finset.dvd_prod_of_mem _ hp
      have h1 : (1 + (OMA.S_mo_483445_c2.C1 q : ℤ) * x : ℤ) =
          1 + (OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) : ℤ) * ((M : ℤ) * x) := by
        rw [hM]; push_cast; ring
      rw [h1, hL p hp]
      congr 1
      have hc : (OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) : ℂ) ≠ 0 := by
        exact_mod_cast C1_prime_pow_ne_zero hpp _
      have hd : (OMA.S_mo_483445_c2.D1 (p ^ q.factorization p) : ℂ) ≠ 0 := by
        exact_mod_cast D1_prime_pow_ne_zero hpp _
      rw [hM]
      push_cast
      field_simp
    rw [Finset.prod_congr rfl key, ← Complex.exp_sum, Finset.mul_sum]
  · have hsum : (∑ p ∈ q.primeFactors,
          (L p : ℂ) * ((OMA.S_mo_483445_c2.C1 q : ℂ) /
            (OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) : ℂ)) /
            (OMA.S_mo_483445_c2.D1 (p ^ q.factorization p) : ℂ)) =
        (OMA.S_mo_483445_c2.C1 q : ℂ) *
          ∑ p ∈ q.primeFactors, (L p : ℂ) / ((p : ℂ) ^ q.factorization p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hc : (OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) : ℂ) ≠ 0 := by
        exact_mod_cast C1_prime_pow_ne_zero hpp _
      have hd : (OMA.S_mo_483445_c2.D1 (p ^ q.factorization p) : ℂ) ≠ 0 := by
        exact_mod_cast D1_prime_pow_ne_zero hpp _
      have hpa : ((p : ℂ) ^ q.factorization p) =
          (OMA.S_mo_483445_c2.C1 (p ^ q.factorization p) : ℂ) *
            (OMA.S_mo_483445_c2.D1 (p ^ q.factorization p) : ℂ) := by
        exact_mod_cast (C1_mul_D1_prime_pow hpp (q.factorization p)).symm
      rw [hpa]
      field_simp
    rw [hsum, mul_assoc (2 * Real.pi * Complex.I * (x : ℂ))]
  · congr 1
    have hd : (OMA.S_mo_483445_c2.D1 q : ℂ) ≠ 0 := by exact_mod_cast D1_ne_zero hq0
    have hqc : (q : ℂ) = (OMA.S_mo_483445_c2.C1 q : ℂ) * (OMA.S_mo_483445_c2.D1 q : ℂ) := by
      exact_mod_cast (C1_mul_D1 hq0).symm
    rw [hqc]
    field_simp
