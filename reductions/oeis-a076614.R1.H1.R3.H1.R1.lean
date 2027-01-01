import OMAReductions.R_oeis_a076614_R1_H1_R3

/-!
# A finite exponent test for each prime prefix

Source: https://oeis.org/A076614
-- Credit: @winsid96

Compress both exponents modulo a common period for the small prefixes.
For longer prefixes compare the largest term with the sum of the rest.
The resulting exponent bound improves with the final prime gap.

H1 is a finite computation. H2 uses the explicit logarithm bound from
Bravo and Luca, Powers of Two as Sums of Two Lucas Numbers, Theorem 4
(https://cs.uwaterloo.ca/journals/JIS/VOL17/Bravo/luca37.pdf).
H3 still requires a uniform argument as the prefix length grows.
-/

namespace OMA.R_oeis_a076614_R1_H1_R3_H1_R1

open Nat
open OMA.S_oeis_a076614

/-- Finite test. The period is 45 times 2^28. Keep the low exponents
to allow nonunits modulo 2^29. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 29 ≤ n → n ≤ 1000000000 → n % 12 = 5 →
    0 < a → 0 < b → a ≤ 12079595548 → b ≤ 12079595548 →
    Even a → Even b → (a < b ∨ 29 ≤ b) →
    ∃ m : ℕ, ((m.Prime ∧ m-1 ∣ 12079595520) ∨ m = 2^29) ∧
      ¬ S a n ≡ 2^b [MOD m]

/-- A two-logarithm bound. This is the degree-one, two-integer specialization
of Matveev's estimate, as stated by Bravo and Luca, Theorem 4. -/
def H2 : Prop :=
  ∀ p k l : ℕ, 4 ≤ p → 0 < k → k < l → p^k < 2^l →
    Real.exp (-(1000000000 * (1 + Real.log l) * Real.log p)) <
      (2:ℝ)^l / (p:ℝ)^k - 1

/-- For each remaining prefix test a finite range, shortened when there
is a large gap between the last two primes. Only small moduli are allowed. -/
def H3 : Prop :=
  ∀ i k l : ℕ, 1000000000 < i+2 → (i+2) % 12 = 5 →
    0 < k → k < l → Even k → Even l →
    let p := Nat.nth Nat.Prime (i+1)
    let q := Nat.nth Nat.Prime i
    l ≤ 2*k*p → (k:ℝ) * ((p:ℝ)-q) ≤ 10^11 * (p:ℝ) * (Real.log p)^2 →
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ p ∧ ¬ S k (i+2) ≡ 2^l [MOD m]

section

lemma absorb (p k l : ℝ) (hp : 4 ≤ p) (hk : 0 < k) (hl : 0 < l)
    (hu : l ≤ 2*k*p) :
    1 + Real.log l ≤ k / (17179869184*p^2) + 38 * Real.log p := by
  have pp : 0 < p := by linarith
  have hlp : 1 ≤ Real.log p := by
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ p by linarith)
    rw [Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_gt_d9]
  have hh := Real.log_le_sub_one_of_pos
    (show 0 < k/(17179869184*p^2) by positivity)
  have ht := Real.log_le_log hl hu
  have e : Real.log 17179869184 = 34 * Real.log 2 := by
    convert Real.log_pow (2:ℝ) 34 using 1 <;> norm_num
  rw [Real.log_div hk.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    e,Real.log_pow] at hh
  rw [Real.log_mul (by positivity) pp.ne', Real.log_mul (by norm_num) hk.ne'] at ht
  norm_num at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma gap_budget (p q k l : ℝ) (hp : 4 ≤ p) (hq : 0 < q) (hqp : q+1 ≤ p)
    (hk : 0 < k) (hl : 0 < l) (hu : l ≤ 2*k*p)
    (close : -(1000000000 * (1 + Real.log l) * Real.log p) <
      Real.log p + k * Real.log q - k * Real.log p) :
    k * (p-q) ≤ 10^11 * p * (Real.log p)^2 := by
  have pp : 0 < p := by linarith
  have lp : 0 < Real.log p := Real.log_pos (by linarith)
  have gap : p-q ≤ p * (Real.log p - Real.log q) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hq pp)
    rw [Real.log_div hq.ne' pp.ne'] at h
    have m := mul_le_mul_of_nonneg_left h pp.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ pp.ne'] at m
    linarith only [m]
  have h := mul_le_mul_of_nonneg_right (absorb p k l hp hk hl hu) lp.le
  have hsmall : k / (17179869184*p^2) * Real.log p ≤ k / (17179869184*p) := by
    calc
      _ ≤ k / (17179869184*p^2) * p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.log_le_sub_one_of_pos pp]
      _ = _ := by field_simp
  have hlarge : Real.log p ≤ (Real.log p)^2 := by
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ p by linarith)
    rw [Real.log_pow] at ht
    norm_num at ht
    nlinarith [Real.log_two_gt_d9]
  have key : k * (Real.log p - Real.log q) ≤
      k / (10*p) + 40000000000 * (Real.log p)^2 := by
    have eq : k/(10*p) = (17179869184/10)*(k/(17179869184*p)) := by field_simp
    rw [eq]
    linarith only [h,close,hsmall,hlarge,sq_nonneg (Real.log p),
      show 0 ≤ k/(17179869184*p) by positivity]
  have k' := mul_le_mul_of_nonneg_left key pp.le
  rw [mul_add, show p*(k/(10*p))=k/10 by field_simp] at k'
  linarith only [k',mul_le_mul_of_nonneg_left gap hk.le,
    mul_le_mul_of_nonneg_left hqp hk.le,show 0 ≤ p * (Real.log p)^2 by positivity]

end

section

/-- Keep the first 28 exponents intact to handle the factor 2 in the base. -/
lemma representative (k : ℕ) (hk : 0 < k) (ek : Even k) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 12079595548 ∧ Even a ∧ (k < 29 → a = k) ∧
      (29 ≤ k → 29 ≤ a) ∧
      ∀ m : ℕ, (m.Prime ∧ m-1 ∣ 12079595520) ∨ m = 2^29 →
        ∀ x : ℕ, x^k ≡ x^a [MOD m] := by
  by_cases small : k < 29
  · exact ⟨k,hk,by omega,ek,fun _ => rfl,by omega,fun _ _ _ => Nat.ModEq.refl _⟩
  let a := 29+(k-29)%12079595520
  let t := (k-29)/12079595520
  have e : k = a + 12079595520*t := by
    unfold a t
    omega
  have ha : 29 ≤ a := by unfold a; omega
  refine ⟨a,by omega,by unfold a; omega,?_,by omega,fun _ => ha,?_⟩
  · rw [Nat.even_iff] at ek ⊢
    omega
  intro m hm x
  have periodic (hφ : m.totient ∣ 12079595520) (hc : x.Coprime m) :
      x^k ≡ x^a [MOD m] := by
    obtain ⟨r,hr⟩ := dvd_trans hφ (dvd_mul_right 12079595520 t)
    rw [e,hr,pow_add,pow_mul]
    simpa using ((Nat.ModEq.pow_totient hc).pow r).mul_left (x^a)
  rcases hm with ⟨pm,pm'⟩ | rfl
  · by_cases d : m ∣ x
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow d hk.ne')).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_pow d (by omega : a ≠ 0))).symm
    exact periodic (by rwa [Nat.totient_prime pm]) (pm.coprime_iff_not_dvd.mpr d).symm
  · by_cases d : 2 ∣ x
    · have zero (j : ℕ) (hj : 29 ≤ j) : x^j ≡ 0 [MOD 2^29] :=
        Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow_of_dvd d 29).trans (pow_dvd_pow x hj))
      exact (zero k (by omega)).trans (zero a ha).symm
    have hφ : Nat.totient (2^29) ∣ 12079595520 := by
      rw [Nat.totient_prime_pow Nat.prime_two (by decide)]
      norm_num
    exact periodic hφ ((Nat.prime_two.coprime_iff_not_dvd.mpr d).symm.pow_right _)

end

lemma last_gap (bound : H2) (p q k l : ℕ)
    (hp : 4 ≤ p) (hq : 0 < q) (hqp : q < p)
    (hk : 0 < k) (hkl : k < l) (hl : l ≤ 2*k*p)
    (lead : p^k < 2^l) (tail : 2^l ≤ p^k + p*q^k) :
    (k:ℝ) * ((p:ℝ)-q) ≤ 10^11 * (p:ℝ) * (Real.log p)^2 := by
  have pp : (0:ℝ) < p := by positivity
  have pq : (0:ℝ) < q := by positivity
  have rt : (2:ℝ)^l ≤ (p:ℝ)^k + p*(q:ℝ)^k := by exact_mod_cast tail
  have b : Real.exp (-(1000000000 * (1 + Real.log l) * Real.log p)) <
      ((p:ℝ) * (q:ℝ)^k) / (p:ℝ)^k := by
    apply lt_of_lt_of_le (bound p k l hp hk hkl lead)
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,
      div_mul_cancel₀ _ (by positivity),one_mul]
    linarith only [rt]
  have hb := Real.log_lt_log (Real.exp_pos _) b
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
    Real.log_mul pp.ne' (by positivity),Real.log_pow,Real.log_pow] at hb
  refine gap_budget p q k l (by exact_mod_cast hp) pq ?_ (by positivity) ?_ ?_ hb
  · exact_mod_cast (show q+1 ≤ p from hqp)
  · exact_mod_cast hk.trans hkl
  · exact_mod_cast hl

lemma table_exclusion (tab : H1) {n k l : ℕ} (hn : 29 ≤ n) (hmax : n ≤ 1000000000)
    (hm : n % 12 = 5) (hk : 0 < k) (kl : k < l) (ek : Even k) (el : Even l) :
    S k n ≠ 2^l := by
  obtain ⟨a,ha,hA,ea,ea₀,_,pa⟩ := representative k hk ek
  obtain ⟨b,hb,hB,eb,eb₀,eb₁,pb⟩ := representative l (hk.trans kl) el
  have rel : a < b ∨ 29 ≤ b := by
    by_cases h : 29 ≤ l
    · exact Or.inr (eb₁ h)
    · rw [ea₀ (by omega),eb₀ (by omega)]
      exact Or.inl kl
  obtain ⟨m,hmod,hne⟩ := tab n a b hn hmax hm ha hb hA hB ea eb rel
  have row (r : ℕ) : S k r ≡ S a r [MOD m] := by
    induction r with
    | zero => simp [S, Nat.ModEq]
    | succ r ih =>
      rw [S, S, Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add (pa m hmod _)
  intro e
  apply hne
  have h := (row n).symm
  rw [e] at h
  exact h.trans (pb m hmod 2)

lemma exp_ceiling (p k l : ℕ) (hk : 0 < k) (h : 2^l ≤ p * p^k) : l ≤ 2*k*p := by
  have a : p ≤ 2^p := by
    suffices g : ∀ n : ℕ, n < 2^n from (g p).le
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^l ≤ p * p^k := h
    _ ≤ 2^p * (2^p)^k := Nat.mul_le_mul a (Nat.pow_le_pow_left a _)
    _ = 2^(p + p*k) := by rw [pow_add, pow_mul]
    _ ≤ 2^(2*k*p) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_left p hk]

lemma beyond_table (bound : H2) (sieve : H3) {i k l : ℕ}
    (hn : 1000000000 < i+2) (hm : (i+2) % 12 = 5)
    (hk : 0 < k) (kl : k < l) (ek : Even k) (el : Even l) :
    S k (i+2) ≠ 2^l := by
  intro eq
  let p := Nat.nth Nat.Prime (i+1)
  let q := Nat.nth Nat.Prime i
  have hp : i+1+2 ≤ p := Nat.add_two_le_nth_prime _
  have hq : 0 < q := (Nat.prime_nth_prime i).pos
  have qp : q < p := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have decomp : S k (i+1) + p^k = 2^l := by
    rw [← eq, S, S, Finset.sum_range_succ _ (i+1)]
  have pos : 0 < S k (i+1) := by
    unfold S
    rw [Finset.sum_range_succ]
    exact Nat.add_pos_right _ (pow_pos hq k)
  have t : S k (i+1) ≤ p*q^k :=
    (OMA.PrimePrefixGap.upper k i).trans (Nat.mul_le_mul_right _ (by omega))
  have hu : l ≤ 2*k*p := exp_ceiling p k l hk (by
    rw [← eq]
    exact (OMA.PrimePrefixGap.upper k (i+1)).trans (Nat.mul_le_mul_right _ (by omega)))
  have hgap := last_gap bound p q k l (by omega) hq qp hk kl hu (by omega) (by omega)
  obtain ⟨m,_,_,h⟩ := sieve i k l hn hm hk kl ek el hu hgap
  exact h (by rw [eq])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a076614_R1_H1_R3.H1 := by
  intro tab bound sieve k l n hk kl ek el floor mods
  have hn : 29 ≤ n := by split at floor <;> omega
  have tk : 2 ≤ k := by obtain ⟨u,hu⟩ := ek; omega
  have four := mods 0 2 tk (by omega)
    (by rw [Nat.nth_prime_zero_eq_two, show Nat.totient (2^2) = 2 by decide]; exact even_iff_two_dvd.mp ek)
    (by rw [Nat.nth_prime_zero_eq_two, show Nat.totient (2^2) = 2 by decide]; exact even_iff_two_dvd.mp el)
  have three := mods 1 1 hk (by omega)
    (by rw [Nat.nth_prime_one_eq_three, pow_one, Nat.totient_prime Nat.prime_three]; exact
      even_iff_two_dvd.mp ek)
    (by rw [Nat.nth_prime_one_eq_three, pow_one, Nat.totient_prime Nat.prime_three]; exact
      even_iff_two_dvd.mp el)
  simp only [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, if_pos (show 0 < n by omega),
    if_pos (show 1 < n by omega), if_pos (show 0 < 1 by decide), if_neg (lt_irrefl 1),
    pow_one, Nat.ModEq] at four three
  have hm : n % 12 = 5 := by omega
  by_cases h : n ≤ 1000000000
  · exact table_exclusion tab hn h hm hk kl ek el
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  exact beyond_table bound sieve (by omega) hm hk kl ek el

end OMA.R_oeis_a076614_R1_H1_R3_H1_R1
