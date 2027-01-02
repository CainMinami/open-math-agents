import OMAStatements.S_oeis_a069208_c2

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta
open OMA.S_oeis_a069208_c2

namespace Schulte

private theorem powerful_mul {m n : ℕ} (h : m.Coprime n) :
    Powerful (m * n) ↔ Powerful m ∧ Powerful n := by
  unfold Powerful
  rw [h.primeFactors_mul]
  constructor
  · rintro ⟨hne, hs⟩
    refine ⟨⟨left_ne_zero_of_mul hne, ?_⟩, ⟨right_ne_zero_of_mul hne, ?_⟩⟩
    · intro p hp
      have hc := (h.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2
      exact hc.dvd_of_dvd_mul_right (hs p (mem_union_left _ hp))
    · intro p hp
      have hc := (h.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2
      exact hc.dvd_of_dvd_mul_left (hs p (mem_union_right _ hp))
  · rintro ⟨⟨hm, sm⟩, ⟨hn, sn⟩⟩
    refine ⟨mul_ne_zero hm hn, ?_⟩
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact dvd_mul_of_dvd_left (sm p hp) _
    · exact dvd_mul_of_dvd_right (sn p hp) _

private theorem chi_mult : chi.IsMultiplicative := by
  refine ⟨by simp [chi, Powerful], ?_⟩
  intro m n h
  simp only [chi, coe_mk, powerful_mul h]
  split_ifs <;> simp_all

private theorem P_sum (f : ℕ → ℤ) (n : ℕ) :
    P f n = ∑ d ∈ n.divisors, (chi d : ℤ) * f d := by
  rw [P, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Powerful d <;> simp [chi, h]

private theorem P_mult (f : ℕ → ℤ) (h1 : f 1 = 1)
    (hf : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) :
    P f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n →
      P f (m * n) = P f m * P f n := by
  let g : ArithmeticFunction ℤ := ⟨fun d => (chi d : ℤ) * f d, by simp⟩
  have hg : g.IsMultiplicative := by
    apply IsMultiplicative.iff_ne_zero.mpr
    refine ⟨by simp [g, chi_mult.map_one, h1], ?_⟩
    intro m n hm hn hc
    simp only [g, coe_mk, chi_mult.map_mul_of_coprime hc, Nat.cast_mul,
      hf m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc]
    exact mul_mul_mul_comm _ _ _ _
  have hz : (ζ * g : ArithmeticFunction ℤ).IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul hg
  have he (n : ℕ) : P f n = (ζ * g : ArithmeticFunction ℤ) n := by
    rw [P_sum, coe_zeta_mul_apply]
    rfl
  simp only [he]
  exact ⟨hz.map_one, fun _ _ _ _ hc => hz.map_mul_of_coprime hc⟩

private theorem inversion (f : ℕ → ℤ) (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, moebius d * P f (n / d) = (chi n : ℤ) * f n := by
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => moebius a * P f b)]
  exact (sum_eq_iff_sum_mul_moebius_eq (f := fun d => (chi d : ℤ) * f d)
    (g := P f)).mp (fun k _ => (P_sum f k).symm) n hn

-- Factoring out φ(n) over ℚ makes the first divisor sum a product
-- of multiplicative functions. All divisions in A itself are exact.
private def phi : ArithmeticFunction ℚ :=
  ⟨fun n => n.totient, by simp⟩

private def ratios : ArithmeticFunction ℚ :=
  phi.pmul (ζ * (ζ : ArithmeticFunction ℚ).pdiv phi)

private theorem ratios_mult : ratios.IsMultiplicative := by
  have h : phi.IsMultiplicative := by
    refine ⟨by simp [phi], ?_⟩
    intro m n hc
    simp [phi, Nat.totient_mul hc]
  have hz : (ζ : ArithmeticFunction ℚ).IsMultiplicative := isMultiplicative_zeta.natCast
  exact h.pmul (hz.mul (hz.pdiv h))

private theorem ratios_apply (n : ℕ) : ratios n = (A n : ℚ) := by
  rw [ratios, pmul_apply, coe_zeta_mul_apply, mul_sum, A, Nat.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdpos := Nat.pos_of_mem_divisors hd
  have hp : (d.totient : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
  rw [Nat.cast_div (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)) hp,
    pdiv_apply, natCoe_apply, zeta_apply_ne hdpos.ne', Nat.cast_one, mul_one_div]
  rfl

private theorem weighted_apply (n : ℕ) :
    (chi * ArithmeticFunction.id) n = ∑ d ∈ n.divisors.filter Powerful, n / d := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => chi a * ArithmeticFunction.id b),
    sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Powerful d <;> simp [chi, h]

private theorem high_power {p : ℕ} (hp : p.Prime) (j : ℕ) :
    Powerful (p ^ (j + 1 + 1)) := by
  refine ⟨pow_ne_zero _ hp.ne_zero, ?_⟩
  rw [Nat.primeFactors_prime_pow (by omega) hp]
  intro q hq
  rw [mem_singleton.mp hq]
  exact pow_dvd_pow p (by omega)

private theorem low_power {p : ℕ} (hp : p.Prime) : ¬ Powerful p := by
  intro h
  have hs := h.2 p (by simp [hp.primeFactors])
  have : 2 ≤ (1 : ℕ) := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by simpa using hs)
  omega

-- At p^(k+1), the terms for 1 and p combine to p^(k+1).
-- For d = p^(j+2), the common factor p-1 cancels from the totient ratio.
private theorem prime_power (p e : ℕ) (hp : p.Prime) :
    A (p ^ e) = (chi * ArithmeticFunction.id) (p ^ e) := by
  rw [weighted_apply, A, sum_filter]
  cases e with
  | zero => simp [Powerful]
  | succ k =>
    rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
      sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have h1 : Powerful 1 := by simp [Powerful]
    simp only [zero_add, pow_zero, pow_one, Nat.totient_one, Nat.div_one, if_pos h1,
      if_neg (low_power hp), add_zero]
    simp only [Nat.totient_prime_pow_succ hp, Nat.totient_prime hp, Nat.mul_div_cancel _ hp1]
    have combine : p ^ k + p ^ k * (p - 1) = p ^ (k + 1) := by
      calc
        _ = p ^ k * (1 + (p - 1)) := by rw [mul_add, mul_one]
        _ = _ := by rw [show 1 + (p - 1) = p by omega, pow_succ]
    rw [add_assoc, combine]
    refine congrArg (· + p ^ (k + 1)) (sum_congr rfl fun j _ => ?_)
    rw [if_pos (high_power hp j), Nat.mul_div_mul_right _ _ hp1,
      pow_succ p k, pow_succ p (j + 1), Nat.mul_div_mul_right _ _ hp.pos]

private theorem formula (n : ℕ) (_hn : 0 < n) :
    A n = ∑ d ∈ n.divisors.filter Powerful, n / d := by
  have hw := chi_mult.mul isMultiplicative_id
  have he : ratios = ((chi * ArithmeticFunction.id : ArithmeticFunction ℕ) :
      ArithmeticFunction ℚ) := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ratios_mult _ hw.natCast).mpr
    intro p e hp
    rw [ratios_apply, natCoe_apply, prime_power p e hp]
  rw [← weighted_apply]
  exact Nat.cast_injective (R := ℚ) (by rw [← ratios_apply, he, natCoe_apply])

end Schulte

theorem OMA.solution : type_of% @OMA.S_oeis_a069208_c2.main :=
  ⟨Schulte.P_mult, Schulte.inversion, Schulte.formula⟩
