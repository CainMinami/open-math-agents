import OMAReductions.R_oeis_a250205_R1

/-!
# A single trace test for the base-six Riesel problem

Source: https://oeis.org/A250205
Credit: @winsid96
Adapted from my superseded #421581 for @ordinarybob's reduction at 91.
Here the hypotheses use the proved modular algorithm, with explicit bounds
for short witnesses and specified exponents for all sixteen long entries.
The Frobenius and trace lemmas are due to @NikitaSergeev07 in A236374.R2.
Coefficient data: http://www.noprimeleftbehind.net/crus/all-ks-riesel-base6.txt
and http://www.noprimeleftbehind.net/crus/Riesel-conjectures.htm#R6 (December 2026).

For N = n * 6^k - 1 in the target range and k ≥ 7, primality is equivalent
to C_{n * 6^(k-1)}(t) = 1 mod N for some integer t. Here C is the monic
Chebyshev polynomial. In any residue characteristic p dividing N, a root
u with trace t has order dividing p-1 or p+1. The prescribed trace makes
u^(n * 6^(k-1)) a primitive sixth root. Thus the order of u^n contains
both 2^k and 3^k, and p ≥ 6^k - 1. The converse uses a primitive root of
order N+1 and descends its trace to the prime field.

For efficient checking, compute C_n(t) modulo N by doubling and then
apply x ↦ (x^3 - 3x)^2 - 2 exactly k-1 times. This avoids constructing
the polynomial or factoring n. For the first six exponents use ordinary
primality checks. The example 92 * 6^49 - 1 uses trace 11.

Moving each coefficient to the last multiple by a power of six below the
cutoff leaves 56,457 coefficients from 14,115 through 84,686. H1 has 56,440
short entries and H2 has the sixteen longer ones. Both tables still need
formal verification. H3 is the open chain 1597, 9582, 57492. Its exponent
is for 1597. The sieve uses 7, 43, 37, 19, 11 and 13. The equivalence
lastChain shows that no prime for 1597 is lost in imposing those classes.
-/

namespace OMA.R_oeis_a250205_R1_H2_R1

section

open Polynomial.Chebyshev

lemma twice (t k : ℤ) :
    (C ℤ (2*k)).eval t = (C ℤ k).eval t ^ 2 - 2 := by
  rw [C_mul, C_two, Polynomial.eval_comp]
  simp

lemma twicePlusOne (t k : ℤ) :
    (C ℤ (1+2*k)).eval t = (C ℤ k).eval t * (C ℤ (k+1)).eval t - t := by
  have eq := C_mul_C ℤ (k+1) k
  rw [show k+1+k = 1+2*k by ring, show k+1-k = 1 by ring, C_one] at eq
  have h := congrArg (Polynomial.eval t) eq
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X] at h
  rw [mul_comm ((C ℤ k).eval t)]
  exact eq_sub_of_add_eq h.symm

lemma sixTimes (t k : ℤ) :
    (C ℤ (6*k)).eval t = (((C ℤ k).eval t)^3 - 3 * (C ℤ k).eval t)^2 - 2 := by
  have eq := C_mul_C ℤ (2*k) k
  rw [show 2*k+k = 3*k by ring, show 2*k-k = k by ring] at eq
  have h := congrArg (Polynomial.eval t) eq
  rw [Polynomial.eval_mul, Polynomial.eval_add, twice] at h
  have third : (C ℤ (3*k)).eval t = ((C ℤ k).eval t)^3 - 3 * (C ℤ k).eval t := by
    rw [eq_sub_of_add_eq h.symm]
    ring
  rw [show 6*k = 2*(3*k) by ring, twice, third]

end

section

open Polynomial.Chebyshev

/-- Little-endian binary digits are folded from the right. Each
state is the pair of consecutive traces at the prefix read so far. -/
lemma binaryTrace (N t : ℤ) (n : ℕ) :
    ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1 ≡
      (C ℤ (n:ℤ)).eval t [ZMOD N] := by
  let step := (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N))
  have go : ∀ l : List ℕ, (∀ b ∈ l, b < 2) →
      let r := l.foldr step (2,t)
      let k : ℤ := (Nat.ofDigits (2:ℕ) l : ℕ)
      r.1 ≡ (C ℤ k).eval t [ZMOD N] ∧ r.2 ≡ (C ℤ (k+1)).eval t [ZMOD N] := by
    intro l
    induction l with
    | nil =>
      intro _
      simp [C_zero, Nat.ofDigits]
    | cons b l ih =>
      intro bounded
      let r := l.foldr step (2,t)
      let k : ℤ := (Nat.ofDigits (2:ℕ) l : ℕ)
      obtain ⟨h0,h1⟩ := ih (fun z hz => bounded z (List.mem_cons_of_mem _ hz))
      have mid : (r.1*r.2-t) % N ≡ (C ℤ (1+2*k)).eval t [ZMOD N] := by
        rw [twicePlusOne]
        exact (Int.mod_modEq _ _).trans ((h0.mul h1).sub_right t)
      have lt := bounded b (by simp)
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · have h : ((Nat.ofDigits (2:ℕ) (0::l) : ℕ):ℤ) = 2*k := by
          rw [Nat.ofDigits_cons, zero_add, Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [List.foldr]
        rw [h, twice, add_comm (2*k)]
        exact ⟨(Int.mod_modEq _ _).trans ((h0.pow 2).sub_right 2), mid⟩
      · have h : ((Nat.ofDigits (2:ℕ) (1::l) : ℕ):ℤ) = 1+2*k := by
          rw [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [List.foldr]
        rw [h, show 1+2*k+1 = 2*(k+1) by ring, twice]
        exact ⟨mid, (Int.mod_modEq _ _).trans ((h1.pow 2).sub_right 2)⟩
  have result := (go (Nat.digits 2 n) (fun b hb => Nat.digits_lt_base (by decide) hb)).1
  rwa [Nat.ofDigits_digits] at result

end

section

open Polynomial.Chebyshev

lemma scaledTrace (t N x : ℤ) (n a : ℕ)
    (hx : x ≡ (C ℤ (n:ℤ)).eval t [ZMOD N]) :
    (fun z : ℤ => ((z^3 - 3*z)^2 - 2) % N)^[a] x ≡
      (C ℤ ((n * 6^a : ℕ) : ℤ)).eval t [ZMOD N] := by
  induction a with
  | zero => simpa using hx
  | succ a ih =>
    rw [Function.iterate_succ_apply',
      show (n*6^(a+1) : ℕ) = 6*(n*6^a) by ring, Nat.cast_mul, Nat.cast_ofNat, sixTimes]
    exact (Int.mod_modEq _ _).trans ((((ih.pow 3).sub (ih.mul_left 3)).pow 2).sub_right 2)

lemma modularTest (R : ℕ → ℕ → ℤ → ℤ) (hR : R = (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init))
    (n a : ℕ) (t : ℤ) :
    ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣ R n a t - 1 ↔
    ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣ (C ℤ ((n * 6^a : ℕ) : ℤ)).eval t - 1 := by
  subst R
  rw [← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd]
  have h := scaledTrace t ((n * 6^(a+1) - 1 : ℕ) : ℤ) _ n a (binaryTrace _ _ _)
  exact ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

end

section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma firstCertificate :
    let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
    ((92 * 6^(48+1) - 1 : ℕ) : ℤ) ∣ R 92 48 11 - 1 := by
  decide +kernel

end

section

/-- One trace value forces both prime-power components of the order. -/
lemma sixOrder {K : Type*} [Field K] (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (v : K) (hv : v ≠ 0) (a : ℕ) (ht : v ^ (6^a) + (v ^ (6^a))⁻¹ = 1) :
    6^(a+1) ∣ orderOf v := by
  let z := v ^ (6^a)
  have hz : z ≠ 0 := pow_ne_zero _ hv
  have he : z^2 + 1 = z := by
    have hm := congrArg (fun x : K => z * x) ht
    change z * (z + z⁻¹) = z * 1 at hm
    rwa [mul_add, mul_inv_cancel₀ hz, mul_one, ← pow_two] at hm
  have hc : z^3 = -1 := by linear_combination (z + 1) * he
  have hne : z^2 ≠ 1 := by
    intro h
    apply h3
    have e : z = 2 := by linear_combination h - he
    rw [e] at h
    linear_combination h
  have one : z^6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hc]; norm_num
  have u : (v ^ (3^(a+1))) ^ (2^a) = z^3 := by
    rw [← pow_mul, ← show v ^ (6^a) = z from rfl, ← pow_mul, pow_succ,
      show (6 : ℕ) = 3 * 2 by decide, mul_pow]
    congr 1
    ring
  have w : (v ^ (2^(a+1))) ^ (3^a) = z^2 := by
    rw [← pow_mul, ← show v ^ (6^a) = z from rfl, ← pow_mul, pow_succ,
      show (6 : ℕ) = 2 * 3 by decide, mul_pow]
    congr 1
    ring
  have two : orderOf (v ^ (3^(a+1))) = 2^(a+1) := by
    apply orderOf_eq_prime_pow
    · rw [u, hc]
      intro bad
      exact h2 (by linear_combination -bad)
    · rw [pow_succ 2 a, pow_mul, u, ← pow_mul]
      exact one
  have three : orderOf (v ^ (2^(a+1))) = 3^(a+1) := by
    apply orderOf_eq_prime_pow
    · rw [w]
      exact hne
    · rw [pow_succ 3 a, pow_mul, w, ← pow_mul]
      exact one
  rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
  apply (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
  · rw [← two]
    exact orderOf_pow_dvd _
  · rw [← three]
    exact orderOf_pow_dvd _

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L29-L48 (via LTS Wiki)
theorem root_power (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u ≠ 0) (t : ℤ) (ht : u + u⁻¹ = t) :
    u^(p-1) = 1 ∨ u^(p+1) = 1 := by
  have hp := Fact.out (p := p.Prime)
  have hf : (t : K)^p = t := by
    let f := ZMod.castHom (R := K) (m := p) (by exact dvd_refl p)
    have h := congrArg f (ZMod.pow_card (t : ZMod p))
    simpa only [map_pow, map_intCast] using h
  have he : u^p + (u⁻¹)^p = u + u⁻¹ := by
    rw [← add_pow_char, ht, hf]
  have hi : u^p * (u⁻¹)^p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have hfactors : (u^p-u)*(u^p-u⁻¹) = 0 := by
    linear_combination (u^p)*he - hi + (mul_inv_cancel₀ hu : u*u⁻¹=1)
  rcases mul_eq_zero.mp hfactors with h | h
  · left
    have hh := sub_eq_zero.mp h
    rw [← Nat.sub_add_cancel hp.pos, pow_succ] at hh
    exact mul_right_cancel₀ hu (by simpa using hh : u^(p-1)*u = 1*u)
  · right
    rw [pow_succ, sub_eq_zero.mp h, inv_mul_cancel₀ hu]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L50-L64 (via LTS Wiki)
theorem trace_roots {K : Type*} [Field K] (t : ℤ) (u : K) (hu : u ≠ 0)
    (ht : u + u⁻¹ = t) (n : ℕ) :
    (((Polynomial.Chebyshev.C ℤ ((n : ℕ) : ℤ)).eval t : ℤ) : K) = u^n + (u⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.C_zero]; ring
  | one => simpa using ht.symm
  | more n h0 h1 =>
    push_cast
    rw [Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    push_cast
    push_cast at h1
    rw [h0, h1, ← ht]
    simp only [pow_succ]
    have hi := mul_inv_cancel₀ hu
    linear_combination u^n*hi + (u⁻¹)^n*hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L66-L78 (via LTS Wiki)
theorem exists_trace_root {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2:K) ≠ 0)
    (t : ℤ) : ∃ u : K, u ≠ 0 ∧ u+u⁻¹=t := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((t:K)^2-4) (by decide : 0 < 2)
  let u := ((t:K)+z)/2
  have he : u^2-(t:K)*u+1 = 0 := by
    dsimp [u]
    field_simp
    linear_combination hz
  have hu : u ≠ 0 := by intro h; simp [h] at he
  refine ⟨u, hu, ?_⟩
  apply mul_right_cancel₀ hu
  rw [add_mul, inv_mul_cancel₀ hu]
  linear_combination he

-- The least-factor argument below adapts NikitaSergeev07's binary trace criterion.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/843ba449e1d4a1215dacd280870c2271f3bcab2a/reductions/oeis-a236374.R2.lean#L99-L143 (via LTS Wiki)
/-- A single residue of one suffices for both factors of the base. -/
theorem sixthCertificate (N h a : ℕ) (t : ℤ)
    (hn : 1 < N) (h2 : ¬ 2 ∣ N) (h3 : ¬ 3 ∣ N) (size : N < (6^(a+1)-1)^2)
    (trace : (N : ℤ) ∣ (Polynomial.Chebyshev.C ℤ ((h*6^a : ℕ) : ℤ)).eval t - 1) :
    N.Prime := by
  by_contra hcomposite
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp4 : 3 < p := by
    have p2 : p ≠ 2 := fun e => h2 (e ▸ hpN)
    have p3 : p ≠ 3 := fun e => h3 (e ▸ hpN)
    have := hp.two_le
    omega
  let K := AlgebraicClosure (ZMod p)
  have htwo : (2 : K) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (CharP.cast_eq_zero_iff K p 2).not.mpr h
  have hthree : (3 : K) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    simpa using (CharP.cast_eq_zero_iff K p 3).not.mpr h
  obtain ⟨u, hu, ht⟩ := exists_trace_root htwo t
  have one : (((Polynomial.Chebyshev.C ℤ ((h*6^a : ℕ) : ℤ)).eval t : ℤ) : K) = 1 := by
    have hd := (show (p : ℤ) ∣ (N : ℤ) by exact_mod_cast hpN).trans trace
    have hz := (CharP.intCast_eq_zero_iff K p _).mpr hd
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hz
    exact hz
  have terms := (trace_roots t u hu ht (h*6^a)).symm.trans one
  have div := sixOrder htwo hthree (u^h) (pow_ne_zero _ hu) a (by
    simpa only [← pow_mul, ← inv_pow] using terms)
  have pbound : 6^(a+1) ≤ p+1 := by
    rcases root_power p u hu t ht with h1 | h1
    · have hpw : (u^h)^(p-1) = 1 := by rw [pow_right_comm, h1, one_pow]
      have := Nat.le_of_dvd (by omega : 0 < p-1) (div.trans (orderOf_dvd_of_pow_eq_one hpw))
      omega
    · have hpw : (u^h)^(p+1) = 1 := by rw [pow_right_comm, h1, one_pow]
      exact Nat.le_of_dvd (by omega) (div.trans (orderOf_dvd_of_pow_eq_one hpw))
  have hlow : 6^(a+1)-1 ≤ p := by omega
  have := Nat.pow_le_pow_left hlow 2
  have := Nat.minFac_sq_le_self (by omega : 0 < N) hcomposite
  dsimp [p] at *
  omega

end

section

/-- A small divisor rules out an entire progression of exponents. -/
lemma excludedClass {k : ℕ} (hp : (1597 * 6^k - 1).Prime)
    (p d r : ℕ) (lo : 1 < p) (hi : p < 1596)
    (cycle : 6^d ≡ 1 [MOD p]) (hit : 1597 * 6^r ≡ 1 [MOD p]) : k % d ≠ r := by
  intro h
  have eq : 6 ^ k ≡ 6 ^ r [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div k d, h, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (cycle.pow (k/d)).mul_left (6^r)
  have dv := ((eq.mul_left 1597).trans hit).symm.dvd'
  have pos : 0 < (6 : ℕ)^k := by positivity
  rcases hp.eq_one_or_self_of_dvd p dv with bad | bad <;> omega

/-- Only eight residues per 180 exponents remain for the outstanding chain. -/
lemma residualClasses {k : ℕ} (hp : (1597 * 6^k - 1).Prime) :
    k % 180 ∈ ({33, 57, 69, 93, 105, 129, 165, 177} : Finset ℕ) := by
  have h2 := excludedClass hp 7 2 0 (by decide) (by decide) (by decide) (by decide)
  have h3 := excludedClass hp 43 3 2 (by decide) (by decide) (by decide) (by decide)
  have h4 := excludedClass hp 37 4 3 (by decide) (by decide) (by decide) (by decide)
  have h9 := excludedClass hp 19 9 0 (by decide) (by decide) (by decide) (by decide)
  have h10 := excludedClass hp 11 10 1 (by decide) (by decide) (by decide) (by decide)
  have h12 := excludedClass hp 13 12 1 (by decide) (by decide) (by decide) (by decide)
  have first : ∀ i : Fin 12, i.val % 2 ≠ 0 → i.val % 3 ≠ 2 → i.val % 4 ≠ 3 →
      i.val ≠ 1 → i.val = 9 := by decide
  have hk : k % 12 = 9 := by
    apply first ⟨k % 12, Nat.mod_lt _ (by decide)⟩
    · simp only [Nat.mod_mod_of_dvd k (by decide : 2 ∣ 12)]; assumption
    · simp only [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 12)]; assumption
    · simp only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 12)]; assumption
    · exact h12
  have classify : ∀ i : Fin 15, (12*i.val+9) % 9 ≠ 0 → (12*i.val+9) % 10 ≠ 1 →
      12*i.val+9 ∈ ({33, 57, 69, 93, 105, 129, 165, 177} : Finset ℕ) := by decide
  let i : Fin 15 := ⟨k % 180 / 12, by omega⟩
  have eq : 12*i.val+9 = k % 180 := by
    have hd := Nat.mod_add_div (k%180) 12
    rw [Nat.mod_mod_of_dvd k (by decide : 12 ∣ 180), hk] at hd
    exact (Nat.add_comm _ _).trans hd
  have HC := classify i
  rw [eq, Nat.mod_mod_of_dvd k (by decide : 9 ∣ 180),
    Nat.mod_mod_of_dvd k (by decide : 10 ∣ 180)] at HC
  exact HC h9 h10

end

section

/-- Completeness for a prime of the form 6e - 1. A primitive root of order
N+1 has a trace in the prime field and its e-th power is a primitive sixth root. -/
lemma traceExists {N e : ℕ} (prime : N.Prime) (he : N+1 = e*6) :
    ∃ t : ℤ, (N : ℤ) ∣ (Polynomial.Chebyshev.C ℤ (e : ℤ)).eval t - 1 := by
  let _ : Fact N.Prime := ⟨prime⟩
  let K := AlgebraicClosure (ZMod N)
  have nz : NeZero ((↑(N+1 : ℕ)) : K) := by
    constructor
    rw [Nat.cast_add, CharP.cast_eq_zero K N, Nat.cast_one, zero_add]
    exact one_ne_zero
  obtain ⟨u, root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (N+1)
  have hu := root.ne_zero (by omega)
  have frob : u^N = u⁻¹ := by
    apply mul_right_cancel₀ hu
    rw [← pow_succ, root.pow_eq_one, inv_mul_cancel₀ hu]
  have fixed : (u + u⁻¹)^N = u + u⁻¹ := by
    rw [add_pow_char, inv_pow, frob, inv_inv, add_comm]
  obtain ⟨t, ht⟩ := (mem_bot_iff_intCast N K).mp
    ((Subfield.mem_bot_iff_pow_eq_self K N).mpr fixed)
  let z := u ^ e
  have prim : IsPrimitiveRoot z 6 := IsPrimitiveRoot.pow (by omega : 0 < N+1) root he
  have cube : z ^ 3 = -1 := by
    have sq : (z^3)^2 = 1 := by rw [← pow_mul]; exact prim.pow_eq_one
    exact (sq_eq_one_iff.mp sq).resolve_left (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ne : z + 1 ≠ 0 := by
    intro eq
    have minus := eq_neg_of_add_eq_zero_left eq
    apply prim.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide)
    rw [minus]
    norm_num
  have quad : z^2 - z + 1 = 0 := by
    apply mul_right_cancel₀ ne
    linear_combination cube
  refine ⟨t, (CharP.intCast_eq_zero_iff K N _).mp ?_⟩
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero, trace_roots t u hu ht.symm e, inv_pow]
  change z + z⁻¹ = 1
  have hz : z ≠ 0 := pow_ne_zero _ hu
  apply mul_right_cancel₀ hz
  rw [add_mul, inv_mul_cancel₀ hz, one_mul]
  linear_combination quad

end

section

/-- From exponent 7 on, the smooth part alone exceeds the square root threshold. -/
lemma baseSixIff {n a : ℕ} (hn : 0 < n) (ub : n < 84687) (ha : 6 ≤ a) :
    (n * 6^(a+1) - 1).Prime ↔ ∃ t : ℤ, ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.C ℤ ((n * 6^a : ℕ) : ℤ)).eval t - 1 := by
  have hb : 279936 ≤ 6^(a+1) :=
    (show 279936 = 6^7 by decide).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 6) (by omega))
  have big := Nat.mul_le_mul_right (6^(a+1)) (show 1 ≤ n by omega)
  rw [one_mul] at big
  have eq : n * 6^(a+1) - 1 + 1 = n * 6^a * 6 := by
    rw [Nat.sub_add_cancel (by omega), pow_succ, mul_assoc]
  constructor
  · exact fun prime => traceExists prime eq
  rintro ⟨t, ht⟩
  apply sixthCertificate _ n a t (by omega) _ _ _ ht
  · omega
  · omega
  · have prod := Nat.mul_le_mul_right (6^(a+1)) (show n ≤ 84684 + 2 by omega)
    have sub : (6^(a+1) - 1 + 1 : ℕ) = 6^(a+1) := by omega
    generalize 6^(a+1) = x at hb prod sub ⊢
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    rw [Nat.succ_sub_one]
    nlinarith [Nat.sub_le (n * y.succ) 1,
      Nat.mul_le_mul_right y (show 84687 ≤ y by omega)]

lemma transfer {n : ℕ} (pos : 0 < n) (ub : n < 84687) (exc : n % 5 ≠ 1)
    (top : ∀ m : ℕ, 14115 ≤ m → m < 84687 → m % 5 ≠ 1 →
      ∃ k : ℕ, 0 < k ∧ (m * 6^k - 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ (n * 6^k - 1).Prime := by
  induction h : 84687 - n using Nat.strong_induction_on generalizing n with
  | h d ih =>
    by_cases hn : 14115 ≤ n
    · exact top n hn ub exc
    obtain ⟨k, hk, hp⟩ := ih (84687 - n * 6) (by omega) (n := n*6)
      (by omega) (by omega) (by omega) rfl
    exact ⟨k+1, by omega, by rw [pow_succ', ← mul_assoc]; exact hp⟩

end

open OMA.S_oeis_a250205

/-- The residue algorithm is both necessary and sufficient, with no
conditions on the trace other than the one modular test. -/
lemma fastIff (R : ℕ → ℕ → ℤ → ℤ) (hr : R = (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init))
    {n a : ℕ} (hn : 0 < n) (ub : n < 84687) (ha : 6 ≤ a) :
    (n * 6^(a+1) - 1).Prime ↔ ∃ t : ℤ, ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣ R n a t - 1 := by
  rw [baseSixIff hn ub ha]
  exact exists_congr fun t => (modularTest R hr n a t).symm

/-- A kernel-checked witness immediately above the parent cutoff. -/
lemma firstAfterCutoff : 0 < a 92 := by
  let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
  have hp := (fastIff R rfl (by decide : 0 < 92) (by decide) (by decide : 6 ≤ 48)).mpr
    ⟨11, firstCertificate⟩
  exact OMA.R_oeis_a250205_R1.pos_of 49 (by decide) hp

/-- Short entries. At most 27,097 iterations after binary initialization. -/
def H1 : Prop :=
  let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
  let L : Finset (ℕ × ℕ) := {(40657, 39086), (58757, 49121), (37295, 65411), (33627, 66261),
     (21799, 99608), (79815, 113776), (57462, 121097), (29847, 141525),
     (48950, 143235), (59095, 171928), (78959, 458113), (57023, 483560),
     (51017, 528802), (77743, 560744), (43994, 569497), (36772, 1723286)}
  ∀ n : ℕ, 14115 ≤ n → n < 84687 → n % 5 ≠ 1 → n ≠ 57492 →
    n ∉ L.image Prod.fst →
    (∃ k : ℕ, 0 < k ∧ k ≤ 6 ∧ (n * 6^k - 1).Prime) ∨
    ∃ (a : ℕ) (t : ℤ), 6 ≤ a ∧ a < 27098 ∧ 3 ≤ t ∧ t ≤ 71 ∧
      ((n * 6^(a+1) - 1 : ℕ) : ℤ) ∣ R n a t - 1

/-- For the sixteen longer entries, fix (coefficient, exponent minus one)
using the CRUS table after transferring factors of six to the coefficient. -/
def H2 : Prop :=
  let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
  let L : Finset (ℕ × ℕ) := {(40657, 39086), (58757, 49121), (37295, 65411), (33627, 66261),
     (21799, 99608), (79815, 113776), (57462, 121097), (29847, 141525),
     (48950, 143235), (59095, 171928), (78959, 458113), (57023, 483560),
     (51017, 528802), (77743, 560744), (43994, 569497), (36772, 1723286)}
  ∀ p ∈ L, ∃ t : ℤ, ((p.1 * 6^(p.2+1) - 1 : ℕ) : ℤ) ∣ R p.1 p.2 t - 1

/-- One remaining coefficient. The eight possible classes are proved above. -/
def H3 : Prop :=
  let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
  ∃ (a : ℕ) (t : ℤ), 8 ≤ a ∧ (a+1) % 180 ∈ ({33, 57, 69, 93, 105, 129, 165, 177} : Finset ℕ) ∧
    ((1597 * 6^(a+1) - 1 : ℕ) : ℤ) ∣ R 1597 a t - 1

lemma lastChain : H3 ↔ ∃ k : ℕ, 0 < k ∧ (1597 * 6^k - 1).Prime := by
  let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
  constructor
  · rintro ⟨a, t, ha, _, cert⟩
    exact ⟨a+1, by omega, (fastIff R rfl (by decide : 0 < 1597) (by decide) (by omega : 6 ≤ a)).mpr
      ⟨t, cert⟩⟩
  rintro ⟨k, pos, hp⟩
  have cls := residualClasses hp
  have lb : 9 ≤ k := by
    by_contra! small
    rw [Nat.mod_eq_of_lt (by omega : k < 180)] at cls
    simp only [Finset.mem_insert, Finset.mem_singleton] at cls
    omega
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨t, ht⟩ := (fastIff R rfl (by decide : 0 < 1597) (by decide) (by omega : 6 ≤ a)).mp hp
  exact ⟨a, t, by omega, cls, ht⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a250205_R1.H2 := by
  intro short long last n pos ub exc
  let R := (fun (n a : ℕ) (t : ℤ) =>
    let N : ℤ := ((n * 6^(a+1) - 1 : ℕ) : ℤ)
    let init := ((Nat.digits 2 n).foldr (fun (b : ℕ) (v : ℤ × ℤ) =>
      let c := (v.1*v.2 - t) % N
      if b = 0 then ((v.1^2 - 2) % N, c) else (c, (v.2^2 - 2) % N)) (2, t)).1
    (fun x : ℤ => ((x^3 - 3*x)^2 - 2) % N)^[a] init)
  let L : Finset (ℕ × ℕ) := {(40657, 39086), (58757, 49121), (37295, 65411), (33627, 66261),
     (21799, 99608), (79815, 113776), (57462, 121097), (29847, 141525),
     (48950, 143235), (59095, 171928), (78959, 458113), (57023, 483560),
     (51017, 528802), (77743, 560744), (43994, 569497), (36772, 1723286)}
  have top : ∀ m : ℕ, 14115 ≤ m → m < 84687 → m % 5 ≠ 1 →
      ∃ k : ℕ, 0 < k ∧ (m * 6^k - 1).Prime := by
    intro m lo hi hm
    by_cases special : m = 57492
    · subst m
      obtain ⟨a, t, ha, _, ht⟩ := last
      have hp := (fastIff R rfl (by decide : 0 < 1597) (by decide) (by omega : 6 ≤ a)).mpr ⟨t, ht⟩
      refine ⟨a-1, by omega, ?_⟩
      rw [show a+1 = 2+(a-1) by omega, pow_add, ← mul_assoc] at hp
      exact hp
    have useCert : ∀ (a : ℕ) (t : ℤ), 6 ≤ a → ((m * 6^(a+1) - 1 : ℕ) : ℤ) ∣
      R m a t - 1 →
        ∃ k : ℕ, 0 < k ∧ (m * 6^k - 1).Prime :=
      fun a t ha h => ⟨a+1, by omega, (fastIff R rfl (by omega : 0 < m) hi ha).mpr ⟨t, h⟩⟩
    by_cases hard : m ∈ L.image Prod.fst
    · obtain ⟨p, mem, rfl⟩ := Finset.mem_image.mp hard
      obtain ⟨t, ht⟩ := long p mem
      have six : ∀ q ∈ L, 6 ≤ q.2 := by unfold L; decide +kernel
      exact useCert p.2 t (six p mem) ht
    rcases short m lo hi hm special hard with ⟨k, hk, _, hp⟩ | ⟨a, t, ha, _, _, _, ht⟩
    · exact ⟨k, hk, hp⟩
    · exact useCert a t ha ht
  have h : {k : ℕ | 0 < k ∧ (n * 6^k - 1).Prime}.Nonempty := transfer (by omega : 0 < n) ub exc top
  exact (Nat.sInf_mem h).1

end OMA.R_oeis_a250205_R1_H2_R1
