import OMAStatements.S_oeis_a253779_c2

open OMA.S_oeis_a253779_c2 PowerSeries

private def root (n : ℕ) : ℤ :=
  let t : ℤ := m n
  t * (t^2 - 1) * (t^2 + 2) / 6

private lemma integral (t : ℤ) (h : ¬ 3 ∣ t) :
    (∃ b : ℤ, 6*b = (t-1)*(t^2*(t-2)-4*(t+1))) ∧
    6 * (t*(t^2-1)*(t^2+2) / 6) = t*(t^2-1)*(t^2+2) := by
  let x := t / 6
  have cases : t = 6*x+1 ∨ t = 6*x+2 ∨ t = 6*x+4 ∨ t = 6*x+5 := by
    unfold x
    omega
  refine ⟨?_, Int.mul_ediv_cancel' ?_⟩
  · rcases cases with e|e|e|e <;> rw [e]
    · exact ⟨216*x^4+36*x^3-30*x^2-9*x, by ring⟩
    · exact ⟨216*x^4+180*x^3+24*x^2-12*x-2, by ring⟩
    · exact ⟨216*x^4+468*x^3+348*x^2+96*x+6, by ring⟩
    · exact ⟨216*x^4+612*x^3+618*x^2+255*x+34, by ring⟩
  · rcases cases with e|e|e|e <;> rw [e]
    · exact ⟨1296*x^5+1080*x^4+396*x^3+78*x^2+6*x, by ring⟩
    · exact ⟨1296*x^5+2160*x^4+1476*x^3+516*x^2+90*x+6, by ring⟩
    · exact ⟨1296*x^5+4320*x^4+5796*x^3+3912*x^2+1326*x+180, by ring⟩
    · exact ⟨1296*x^5+5400*x^4+9036*x^3+7590*x^2+3198*x+540, by ring⟩

private lemma allowed (n : ℕ) (hn : 1 ≤ n) : ¬ 3 ∣ m n := by
  unfold m
  omega

private lemma value (n : ℕ) (hn : 1 ≤ n) :
    6 * root n = (m n : ℤ) * ((m n : ℤ)^2-1) * ((m n : ℤ)^2+2) :=
  (integral _ (by exact_mod_cast allowed n hn)).2

private lemma cubes (b : ℤ) (N : ℕ) :
    4 * (∑ i ∈ Finset.range N, (b + (i : ℤ))^3) =
      ((b+N)*(b+N-1))^2 - (b*(b-1))^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

private lemma realize (n : ℕ) (hn : 1 ≤ n) : block n (root n) := by
  obtain ⟨⟨b,hb⟩,hc⟩ := integral (m n : ℤ) (by exact_mod_cast allowed n hn)
  change 6 * root n = _ at hc
  refine ⟨b,hb,?_⟩
  apply mul_left_cancel₀ (show (5184 : ℤ) ≠ 0 by decide)
  rw [show (5184 : ℤ) = 1296 * 4 by decide, mul_assoc, cubes, Nat.cast_pow]
  generalize (m n : ℤ) = t at hb hc ⊢
  generalize root n = c at hc ⊢
  calc
    _ = ((6*b+6*t^3)*(6*b+6*t^3-6))^2 -
        (6*b*(6*b-6))^2 := by ring
    _ = 24 * (6*c)^3 := by rw [hb,hc]; ring
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
private lemma series :
    PowerSeries.mk root * ((X - 1)^6 * (X + 1)^5) =
        6 * X^2 * (X^8 + 29 * X^7 + 55 * X^6 + 241 * X^5 + 158 * X^4 +
          241 * X^3 + 55 * X^2 + 29 * X + 1) := by
  let F := PowerSeries.mk root
  have left : F * ((X - 1)^6 * (X + 1)^5) =
      F - (F * X^1) - (5 : ℕ) • (F * X^2) + (5 : ℕ) • (F * X^3) + (10 : ℕ) • (F * X^4) - (10 : ℕ) • (F * X^5) - (10 : ℕ) • (F * X^6) + (10 : ℕ) • (F * X^7) + (5 : ℕ) • (F * X^8) - (5 : ℕ) • (F * X^9) - (F * X^10) + (F * X^11) := by simp only [nsmul_eq_mul]; push_cast; ring
  have right : (6 * X^2 * (X^8 + 29 * X^7 + 55 * X^6 + 241 * X^5 + 158 * X^4 +
          241 * X^3 + 55 * X^2 + 29 * X + 1) : PowerSeries ℤ) =
      (6 : ℕ) • (X^2 : PowerSeries ℤ) + (174 : ℕ) • (X^3 : PowerSeries ℤ) + (330 : ℕ) • (X^4 : PowerSeries ℤ) + (1446 : ℕ) • (X^5 : PowerSeries ℤ) + (948 : ℕ) • (X^6 : PowerSeries ℤ) + (1446 : ℕ) • (X^7 : PowerSeries ℤ) + (330 : ℕ) • (X^8 : PowerSeries ℤ) + (174 : ℕ) • (X^9 : PowerSeries ℤ) + (6 : ℕ) • (X^10 : PowerSeries ℤ) := by simp only [nsmul_eq_mul]; push_cast; ring
  rw [right, show PowerSeries.mk root = F from rfl, left]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  simp only [
    nsmul_eq_mul, Nat.cast_ofNat]
  by_cases h : n ≤ 11
  · interval_cases n <;> decide
  have hz : ∀ i : ℕ, i ≤ 11 → i ≤ n := by omega
  have ne : ∀ i : ℕ, i ≤ 11 → n ≠ i := by omega
  simp only [if_pos (hz 1 (by decide)), if_pos (hz 2 (by decide)), if_pos (hz 3 (by decide)), if_pos (hz 4 (by decide)), if_pos (hz 5 (by decide)), if_pos (hz 6 (by decide)), if_pos (hz 7 (by decide)), if_pos (hz 8 (by decide)), if_pos (hz 9 (by decide)), if_pos (hz 10 (by decide)), if_pos (hz 11 (by decide)),
    if_neg (ne 2 (by decide)), if_neg (ne 3 (by decide)), if_neg (ne 4 (by decide)), if_neg (ne 5 (by decide)), if_neg (ne 6 (by decide)), if_neg (ne 7 (by decide)), if_neg (ne 8 (by decide)), if_neg (ne 9 (by decide)), if_neg (ne 10 (by decide)), mul_zero, add_zero]
  have aux (j : ℕ) (hj : j ≤ 11) :
      6 * root (n-j) = (m (n-j) : ℤ) * ((m (n-j) : ℤ)^2-1) * ((m (n-j) : ℤ)^2+2) :=
    value _ (by omega)
  have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  apply mul_left_cancel₀ (show (6 : ℤ) ≠ 0 by decide)
  rcases parity with hp | hp
  · have e0 : (m (n - 0) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-1 : ℤ) := by unfold m; omega
    have e1 : (m (n - 1) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-2 : ℤ) := by unfold m; omega
    have e2 : (m (n - 2) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-4 : ℤ) := by unfold m; omega
    have e3 : (m (n - 3) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-5 : ℤ) := by unfold m; omega
    have e4 : (m (n - 4) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-7 : ℤ) := by unfold m; omega
    have e5 : (m (n - 5) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-8 : ℤ) := by unfold m; omega
    have e6 : (m (n - 6) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-10 : ℤ) := by unfold m; omega
    have e7 : (m (n - 7) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-11 : ℤ) := by unfold m; omega
    have e8 : (m (n - 8) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-13 : ℤ) := by unfold m; omega
    have e9 : (m (n - 9) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-14 : ℤ) := by unfold m; omega
    have e10 : (m (n - 10) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-16 : ℤ) := by unfold m; omega
    have e11 : (m (n - 11) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-17 : ℤ) := by unfold m; omega
    have h0 := aux 0 (by decide)
    rw [e0] at h0
    have h1 := aux 1 (by decide)
    rw [e1] at h1
    have h2 := aux 2 (by decide)
    rw [e2] at h2
    have h3 := aux 3 (by decide)
    rw [e3] at h3
    have h4 := aux 4 (by decide)
    rw [e4] at h4
    have h5 := aux 5 (by decide)
    rw [e5] at h5
    have h6 := aux 6 (by decide)
    rw [e6] at h6
    have h7 := aux 7 (by decide)
    rw [e7] at h7
    have h8 := aux 8 (by decide)
    rw [e8] at h8
    have h9 := aux 9 (by decide)
    rw [e9] at h9
    have h10 := aux 10 (by decide)
    rw [e10] at h10
    have h11 := aux 11 (by decide)
    rw [e11] at h11
    linear_combination 1 * h0 - 1 * h1 - 5 * h2 + 5 * h3 + 10 * h4 - 10 * h5 - 10 * h6 + 10 * h7 + 5 * h8 - 5 * h9 - 1 * h10 + 1 * h11
  · have e0 : (m (n - 0) : ℤ) = 3 * (↑(n / 2) : ℤ) + (1 : ℤ) := by unfold m; omega
    have e1 : (m (n - 1) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-1 : ℤ) := by unfold m; omega
    have e2 : (m (n - 2) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-2 : ℤ) := by unfold m; omega
    have e3 : (m (n - 3) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-4 : ℤ) := by unfold m; omega
    have e4 : (m (n - 4) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-5 : ℤ) := by unfold m; omega
    have e5 : (m (n - 5) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-7 : ℤ) := by unfold m; omega
    have e6 : (m (n - 6) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-8 : ℤ) := by unfold m; omega
    have e7 : (m (n - 7) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-10 : ℤ) := by unfold m; omega
    have e8 : (m (n - 8) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-11 : ℤ) := by unfold m; omega
    have e9 : (m (n - 9) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-13 : ℤ) := by unfold m; omega
    have e10 : (m (n - 10) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-14 : ℤ) := by unfold m; omega
    have e11 : (m (n - 11) : ℤ) = 3 * (↑(n / 2) : ℤ) + (-16 : ℤ) := by unfold m; omega
    have h0 := aux 0 (by decide)
    rw [e0] at h0
    have h1 := aux 1 (by decide)
    rw [e1] at h1
    have h2 := aux 2 (by decide)
    rw [e2] at h2
    have h3 := aux 3 (by decide)
    rw [e3] at h3
    have h4 := aux 4 (by decide)
    rw [e4] at h4
    have h5 := aux 5 (by decide)
    rw [e5] at h5
    have h6 := aux 6 (by decide)
    rw [e6] at h6
    have h7 := aux 7 (by decide)
    rw [e7] at h7
    have h8 := aux 8 (by decide)
    rw [e8] at h8
    have h9 := aux 9 (by decide)
    rw [e9] at h9
    have h10 := aux 10 (by decide)
    rw [e10] at h10
    have h11 := aux 11 (by decide)
    rw [e11] at h11
    linear_combination 1 * h0 - 1 * h1 - 5 * h2 + 5 * h3 + 10 * h4 - 10 * h5 - 10 * h6 + 10 * h7 + 5 * h8 - 5 * h9 - 1 * h10 + 1 * h11

theorem OMA.solution : type_of% @OMA.S_oeis_a253779_c2.main := by
  refine ⟨root, by decide, ?_, ?_, ?_, series⟩
  · intro n hn
    refine ⟨fun h => allowed n hn (Nat.prime_three.dvd_of_dvd_pow h), ?_⟩
    intro c
    constructor
    · rintro ⟨b,hb,hs⟩
      obtain ⟨d,hd,ht⟩ := realize n hn
      have eq : b = d := by omega
      subst d
      exact (show Odd 3 by decide).strictMono_pow.injective (hs.symm.trans ht)
    · rintro rfl
      exact realize n hn
  · rintro n hn ⟨k,rfl⟩
    have h := value (k+k) hn
    have e : (m (k+k) : ℤ) = 3*(k : ℤ)-1 := by unfold m; omega
    rw [e] at h
    push_cast
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination 32 * h
  · rintro n hn ⟨k,rfl⟩
    have h := value (2*k+1) hn
    have e : (m (2*k+1) : ℤ) = 3*(k : ℤ)+1 := by unfold m; omega
    rw [e] at h
    push_cast
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination 32 * h

