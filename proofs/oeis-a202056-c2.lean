import OMAStatements.S_oeis_a202056_c2

namespace OMA.S_oeis_a202056_c2

/-- 若 q² 是 34 的整数倍，则 q 本身是 34 的整数倍。 -/
private lemma clear34 {q : ℚ} {z : ℤ} (h : q ^ 2 = 34 * (z : ℚ)) :
    ∃ m : ℤ, q = 34 * (m : ℚ) := by
  have hs : IsSquare (34 * z : ℤ) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨q, ?_⟩
    push_cast
    rw [← h, sq]
  obtain ⟨n, hn⟩ := hs
  rw [← sq] at hn
  have hd : (34 : ℤ) ∣ n ^ 2 := ⟨z, hn.symm⟩
  have p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have r : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h2 : (2 : ℤ) ∣ n := p.dvd_of_dvd_pow (dvd_trans (by decide : (2 : ℤ) ∣ 34) hd)
  have h17 : (17 : ℤ) ∣ n := r.dvd_of_dvd_pow (dvd_trans (by decide : (17 : ℤ) ∣ 34) hd)
  obtain ⟨m, hm⟩ : (34 : ℤ) ∣ n := by omega
  have he : q ^ 2 = (n : ℚ) ^ 2 := by rw [h]; exact_mod_cast hn
  rw [hm] at he
  push_cast at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · exact ⟨m, e⟩
  · exact ⟨-m, by push_cast; rw [e, mul_neg]⟩

/-- 乘以范数为 1 的 35 - 6√34，严格减小第二个系数的绝对值。 -/
private lemma noPell (a b : ℤ) (h : a ^ 2 + 1 = 34 * b ^ 2) : False := by
  induction b using WellFounded.induction
      (measure (fun v : ℤ => v.natAbs)).wf generalizing a with
  | h b ih =>
    have he : |a| ^ 2 + 1 = 34 * |b| ^ 2 := by simpa only [sq_abs] using h
    have hb : 1 ≤ |b| := by
      have hne : b ≠ 0 := by
        intro e
        rw [e] at h
        nlinarith [sq_nonneg a]
      have := abs_pos.mpr hne
      omega
    have hlo : 34 * |b| < 6 * |a| := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ 34 * |b| + 6 * |a| by positivity)]
    have hhi : 6 * |a| < 36 * |b| := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ 6 * |a| + 36 * |b| by positivity)]
    refine ih (35 * |b| - 6 * |a|) ?_ (35 * |a| - 204 * |b|) ?_
    · change (35 * |b| - 6 * |a|).natAbs < b.natAbs
      rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs, abs_lt]
      constructor <;> linarith
    · linear_combination he

private lemma impossible (d : ℕ) (hd : admissible 34 d) : False := by
  obtain ⟨_, x, y, hm, hk⟩ := hd
  have hx : (x : ℚ) ^ 3 = (y : ℚ) ^ 2 + d := by exact_mod_cast hm
  have hp : (d : ℚ) ^ 2 + 270 * d * 34 ^ 3 + 3645 * 34 ^ 6 =
      2916 * (x : ℚ) * 34 ^ 5 := by exact_mod_cast hk
  let t : ℚ := ((d : ℚ) / (27 * 34 ^ 3) + 1) / 2
  have hd' : (d : ℚ) = 27 * 34 ^ 3 * (2 * t - 1) := by unfold t; ring
  have hx' : (x : ℚ) = 34 * (t ^ 2 + 4 * t - 1) := by
    rw [hd'] at hp
    linarith only [hp]
  obtain ⟨m, hm⟩ := clear34 (q := 34 * (t + 2)) (z := (x : ℤ) + 170) (by
    push_cast
    rw [hx']
    ring)
  have ht : t + 2 = (m : ℚ) := by linarith only [hm]
  let g := 34 * (t ^ 2 + t - 1)
  have hy : (y : ℚ) ^ 2 = g ^ 2 * (34 * ((t + 5) ^ 2 + 1)) := by
    rw [hx', hd'] at hx
    unfold g
    linear_combination -hx
  have hg : g ≠ 0 := by
    unfold g
    rw [show t = (m : ℚ) - 2 by linarith only [ht]]
    intro e
    have he : (m : ℤ) ^ 2 - 3 * m + 1 = 0 := by
      exact_mod_cast (show (m : ℚ) ^ 2 - 3 * m + 1 = 0 by linarith only [e])
    have hgap : m ≤ 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
    rcases hgap with h | h | h | h <;> nlinarith
  have hw : ((y : ℚ) / g) ^ 2 = 34 * (↑((m + 3) ^ 2 + 1 : ℤ) : ℚ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hg), hy]
    push_cast
    rw [← ht]
    ring
  obtain ⟨b, hb⟩ := clear34 hw
  rw [hb] at hw
  push_cast at hw
  apply noPell (m + 3) b
  exact_mod_cast (show ((m : ℚ) + 3) ^ 2 + 1 = 34 * (b : ℚ) ^ 2 by linarith only [hw])

private lemma listed34 : listed 34 := by
  refine ⟨by decide, by norm_num, ?_⟩
  intro p hp hd
  rw [show 34 = 2 * 17 by rfl] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h]
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h]
    decide

end OMA.S_oeis_a202056_c2

open OMA.S_oeis_a202056_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202056_c2.main) := by
  intro h
  obtain ⟨d, hd⟩ := h 34 listed34
  exact impossible d hd.1
