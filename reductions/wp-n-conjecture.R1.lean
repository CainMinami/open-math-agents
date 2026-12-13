import OMAStatements.S_wp_n_conjecture

/-!
# Reduction of the Browkin–Brzeziński `n`-Conjecture to Positive-Integer `abc` (`n = 3`) and Higher Order (`n ≥ 4`)

Eliminates continuous `ε > 0` by monotonicity of `r ↦ r ^ x` on `[1, ∞)` (after proving
`1 ≤ rad (∏ i, (a i).natAbs)` from the absence of vanishing proper subsums), and separates `n = 3`
from `n ≥ 4`.

For `n = 3`, proves that `a₀ + a₁ + a₂ = 0` with `gcd(a₀, a₁, a₂) = 1` and no zero proper subsum
forces pairwise coprimality of `|a₀|, |a₁|, |a₂|` and exact sign normalization into a positive
integer triple `a + b = c` (`0 < a`, `0 < b`, `Nat.Coprime a b`) with `max(|a₀|, |a₁|, |a₂|) = c`
and `|a₀| · |a₁| · |a₂| = a * b * c`, reducing the `n = 3` case to the standard positive-integer
`abc` conjecture (`H1`) and the `n ≥ 4` case to discretized `ε = 1 / (k + 1)` (`H2`).
-/

namespace OMA.R_wp_n_conjecture_R1

open OMA.S_wp_n_conjecture

private theorem one_le_rad (m : ℕ) : 1 ≤ rad m := by
  unfold rad
  exact Finset.one_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

private theorem coprime_of_three_sum_zero {x y z : ℤ}
    (hsum : x + y + z = 0)
    (hgcd : Finset.univ.gcd (![x, y, z] : Fin 3 → ℤ) = 1) :
    Nat.Coprime x.natAbs y.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd x.natAbs y.natAbs
  have hdx : (d : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdy : (d : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdz : (d : ℤ) ∣ z := by
    have hxy : (d : ℤ) ∣ x + y := dvd_add hdx hdy
    have hz : z = -(x + y) := by omega
    rw [hz]
    exact dvd_neg.mpr hxy
  have hdall : ∀ i : Fin 3, (d : ℤ) ∣ (![x, y, z] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i
    · exact hdx
    · exact hdy
    · exact hdz
  have hd_dvd_gcd : (d : ℤ) ∣ Finset.univ.gcd (![x, y, z] : Fin 3 → ℤ) :=
    Finset.dvd_gcd (fun i _ => hdall i)
  rw [hgcd] at hd_dvd_gcd
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_dvd_gcd)

private theorem normalize_three_sum_zero {x y z : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hsum : x + y + z = 0)
    (hgcd : Finset.univ.gcd (![x, y, z] : Fin 3 → ℤ) = 1) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      max x.natAbs (max y.natAbs z.natAbs) = c ∧
      x.natAbs * y.natAbs * z.natAbs = a * b * c := by
  have hxy : Nat.Coprime x.natAbs y.natAbs := coprime_of_three_sum_zero hsum hgcd
  have hyz : Nat.Coprime y.natAbs z.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d : ℕ := Nat.gcd y.natAbs z.natAbs
    have hdy : (d : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdz : (d : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hdx : (d : ℤ) ∣ x := by
      have hx_eq : x = -(y + z) := by omega
      rw [hx_eq]
      exact dvd_neg.mpr (dvd_add hdy hdz)
    have hd_dvd : (d : ℤ) ∣ Finset.univ.gcd (![x, y, z] : Fin 3 → ℤ) := by
      refine Finset.dvd_gcd (fun i _ => ?_)
      fin_cases i
      · exact hdx
      · exact hdy
      · exact hdz
    rw [hgcd] at hd_dvd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_dvd)
  have hzx : Nat.Coprime z.natAbs x.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d : ℕ := Nat.gcd z.natAbs x.natAbs
    have hdz : (d : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdx : (d : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hdy : (d : ℤ) ∣ y := by
      have hy_eq : y = -(z + x) := by omega
      rw [hy_eq]
      exact dvd_neg.mpr (dvd_add hdz hdx)
    have hd_dvd : (d : ℤ) ∣ Finset.univ.gcd (![x, y, z] : Fin 3 → ℤ) := by
      refine Finset.dvd_gcd (fun i _ => ?_)
      fin_cases i
      · exact hdx
      · exact hdy
      · exact hdz
    rw [hgcd] at hd_dvd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_dvd)
  have hxpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hypos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hzpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  by_cases h1 : x.natAbs + y.natAbs = z.natAbs
  · exact ⟨x.natAbs, y.natAbs, z.natAbs, hxpos, hypos, hxy, h1, by omega, rfl⟩
  · by_cases h2 : y.natAbs + z.natAbs = x.natAbs
    · exact ⟨y.natAbs, z.natAbs, x.natAbs, hypos, hzpos, hyz, h2, by omega, by ring⟩
    · have h3 : z.natAbs + x.natAbs = y.natAbs := by omega
      exact ⟨z.natAbs, x.natAbs, y.natAbs, hzpos, hxpos, hzx, h3, by omega, by ring⟩

/-- Positive-integer `abc` conjecture (`n = 3` case) at unit-fraction exponents `1 + 1 / (k + 1)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) < C * ((rad (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

/-- Higher-order Browkin–Brzeziński conjecture (`n ≥ 4`) at unit-fraction exponents
`2 * n - 5 + 1 / (k + 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ a : Fin n → ℤ,
      Finset.univ.gcd a = 1 →
      ∑ i, a i = 0 →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, a i ≠ 0) →
      ((Finset.univ.sup (fun i => (a i).natAbs) : ℕ) : ℝ) <
        C * ((rad (∏ i, (a i).natAbs) : ℕ) : ℝ) ^ ((2 * (n : ℝ) - 5) + 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_wp_n_conjecture.main := by
  intro h1 h2 n hn ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hle : 1 / ((k : ℝ) + 1) ≤ ε := hk.le
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · obtain ⟨C, hCpos, hC⟩ := h1 k
    refine ⟨C, fun a hgcd hsum hno => ?_⟩
    have ha_eq : a = ![a 0, a 1, a 2] := by
      ext i
      fin_cases i <;> rfl
    have hne : ∀ i : Fin 3, a i ≠ 0 := by
      intro i
      have hne_univ : ({i} : Finset (Fin 3)) ≠ Finset.univ := by
        intro heq
        have hcard := congrArg Finset.card heq
        simp at hcard
      simpa using hno {i} (Finset.singleton_nonempty i) hne_univ
    have hsum3 : a 0 + a 1 + a 2 = 0 := by
      simpa [Fin.sum_univ_three] using hsum
    have hgcd3 : Finset.univ.gcd (![a 0, a 1, a 2] : Fin 3 → ℤ) = 1 := by
      rwa [← ha_eq]
    obtain ⟨u, v, w, hu, hv, hcop, huvw, hmax, hprod⟩ :=
      normalize_three_sum_zero (hne 0) (hne 1) (hne 2) hsum3 hgcd3
    have hsup : Finset.univ.sup (fun i : Fin 3 => (a i).natAbs) = w := by
      rw [← hmax]
      apply le_antisymm
      · refine Finset.sup_le (fun i _ => ?_)
        fin_cases i
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      · refine max_le (Finset.le_sup (f := fun i : Fin 3 => (a i).natAbs) (Finset.mem_univ (0 : Fin 3)))
          (max_le (Finset.le_sup (f := fun i : Fin 3 => (a i).natAbs) (Finset.mem_univ (1 : Fin 3)))
            (Finset.le_sup (f := fun i : Fin 3 => (a i).natAbs) (Finset.mem_univ (2 : Fin 3))))
    have hprod' : (∏ i : Fin 3, (a i).natAbs) = u * v * w := by
      rw [Fin.prod_univ_three]
      exact hprod
    rw [hsup, hprod']
    have hbase := hC u v w hu hv hcop huvw
    have hrad1 : (1 : ℝ) ≤ (rad (u * v * w) : ℝ) := by exact_mod_cast one_le_rad (u * v * w)
    have hexp : 1 + 1 / ((k : ℝ) + 1) ≤ (2 * (3 : ℝ) - 5) + ε := by linarith
    have hrpow : ((rad (u * v * w) : ℕ) : ℝ) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
        ((rad (u * v * w) : ℕ) : ℝ) ^ ((2 * (3 : ℝ) - 5) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hrad1 hexp
    exact lt_of_lt_of_le hbase (mul_le_mul_of_nonneg_left hrpow hCpos.le)
  · obtain ⟨C, hCpos, hC⟩ := h2 n hgt k
    refine ⟨C, fun a hgcd hsum hno => ?_⟩
    have hbase := hC a hgcd hsum hno
    have hrad1 : (1 : ℝ) ≤ (rad (∏ i, (a i).natAbs) : ℝ) := by
      exact_mod_cast one_le_rad (∏ i, (a i).natAbs)
    have hexp : (2 * (n : ℝ) - 5) + 1 / ((k : ℝ) + 1) ≤ (2 * (n : ℝ) - 5) + ε := by linarith
    have hrpow : ((rad (∏ i, (a i).natAbs) : ℕ) : ℝ) ^ ((2 * (n : ℝ) - 5) + 1 / ((k : ℝ) + 1)) ≤
        ((rad (∏ i, (a i).natAbs) : ℕ) : ℝ) ^ ((2 * (n : ℝ) - 5) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hrad1 hexp
    exact lt_of_lt_of_le hbase (mul_le_mul_of_nonneg_left hrpow hCpos.le)

end OMA.R_wp_n_conjecture_R1
