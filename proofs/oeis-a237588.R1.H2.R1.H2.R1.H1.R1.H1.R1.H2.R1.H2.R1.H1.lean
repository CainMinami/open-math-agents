import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a237588.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
--   oeis-a237588.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ b : ℕ, 600 < b → b ≤ 1200 → Odd b → 1 < b → 3 < (b*b).minFac →
--   (b*b).primeFactors.card = 3 → (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
--   p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) → 3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

/-! A kernel check shows `3 σ(b²) + 1 ≠ 4 b²` for every `b = 601..1200`, so the other
hypotheses are not needed. `σ(b²)` is computed from the factorization of `b` by trial division
over the primes up to `67` (`sg2`), exact for `b < 71 ^ 2 = 5041`: each prime power `p ^ k ∥ b`
contributes `σ(p ^ (2k))`, and a leftover prime `r` contributes `1 + r + r ^ 2`.
The hypotheses are not vacuous: `b = 1001 = 7 · 11 · 13` is odd, `b² = 7² · 11² · 13²` has three
prime factors, all above `3`, and for `(p, e, m) = (7, 2, 20449)`, `(11, 2, 8281)`, `(13, 2, 5929)`
we get `55 ≤ 73017 < 81796`, `131 ≤ 31293 < 33124`, `181 ≤ 22743 < 23716`; there
`3 σ(b²) + 1 = 3 · 1387323 + 1 = 4161970 ≠ 4008004 = 4 b²`. -/

namespace A237588Step

open ArithmeticFunction

/-- Strip the prime `p` from `m` (with fuel); returns the cofactor and `σ (p ^ (2k))`. -/
def strip2 (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | f + 1, m =>
    if m % p = 0 then ((strip2 p f (m / p)).1, 1 + p + p * p * (strip2 p f (m / p)).2)
    else (m, 1)

/-- `σ (m ^ 2)` by trial division over a list of primes. -/
def sg2 : List ℕ → ℕ → ℕ
  | [], m => if m = 1 then 1 else 1 + m + m * m
  | p :: ps, m => (strip2 p 13 m).2 * sg2 ps (strip2 p 13 m).1

def P67 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

lemma P67_prime : ∀ p ∈ P67, p.Prime := by decide

lemma P67_cover : ∀ q, q < 71 → q.Prime → q ∈ P67 := by decide

lemma sigma_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = 1 + p * sigma 1 (p ^ k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_pow_succ hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  rw [h, show sigma 1 1 = 1 from isMultiplicative_sigma.map_one]; ring
lemma sigma_pow_two_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (2 * (k + 1))) = 1 + p + p * p * sigma 1 (p ^ (2 * k)) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, sigma_pow_succ hp, sigma_pow_succ hp]
  ring

lemma sigma_prime_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p * p := by
  rw [sigma_pow_succ hp 1, pow_one, sigma_prime hp]; ring

lemma strip2_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    ∃ k, m = p ^ k * (strip2 p f m).1 ∧ (strip2 p f m).2 = sigma 1 (p ^ (2 * k)) ∧
      ¬ p ∣ (strip2 p f m).1 ∧ 0 < (strip2 p f m).1
  | 0, m, hm, hlt => by simp at hlt; omega
  | f + 1, m, hm, hlt => by
    by_cases hd : m % p = 0
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have h2 := hp.two_le
      have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hmeq : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      have h3 : 2 * (m / p) ≤ m := by
        calc 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ h2
          _ = m := Nat.mul_div_cancel' hdvd
      have hlt' : m / p < 2 ^ f := by rw [pow_succ] at hlt; omega
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip2_spec hp f (m / p) hq hlt'
      simp only [strip2, if_pos hd]
      generalize strip2 p f (m / p) = r at hk1 hk2 hk3 hk4 ⊢
      refine ⟨k + 1, ?_, ?_, hk3, hk4⟩
      · rw [hmeq, hk1]; ring
      · rw [hk2, sigma_pow_two_succ hp]
    · simp only [strip2, if_neg hd]
      refine ⟨0, by simp, by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hm⟩

lemma sg2_spec : ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, p.Prime) → 0 < m → m < 5041 →
    (∀ q, q.Prime → q ∣ m → q ∈ L ∨ 71 ≤ q) → sg2 L m = sigma 1 (m ^ 2)
  | [], m, _, hm, hlt, hcov => by
    simp only [sg2]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have hpm : m.Prime := by
        by_contra hnp
        have hmf : m.minFac.Prime := Nat.minFac_prime h1
        have h71 := (hcov _ hmf (Nat.minFac_dvd m)).resolve_left (by simp)
        have hsq := Nat.minFac_sq_le_self hm hnp
        nlinarith
      exact (sigma_prime_sq hpm).symm
  | p :: ps, m, hL, hm, hlt, hcov => by
    have hp : p.Prime := hL p (by simp)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip2_spec hp 13 m hm (by norm_num; omega)
    simp only [sg2]
    generalize strip2 p 13 m = r at hk1 hk2 hk3 hk4 ⊢
    have hr_dvd : r.1 ∣ m := ⟨p ^ k, by rw [hk1]; ring⟩
    have hrle : r.1 ≤ m := Nat.le_of_dvd hm hr_dvd
    have ih := sg2_spec ps r.1 (fun q hq => hL q (by simp [hq])) hk4 (by omega)
      (fun q hq hqd => by
        rcases hcov q hq (dvd_trans hqd hr_dvd) with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hqd hk3
          · exact Or.inl h
        · exact Or.inr h)
    rw [ih, hk2]
    have hsq : m ^ 2 = p ^ (2 * k) * r.1 ^ 2 := by rw [hk1]; ring
    rw [hsq]
    exact (isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow (2 * k) 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hk3))).symm

lemma sg2P_eq {m : ℕ} (hm : 0 < m) (hlt : m < 5041) : sg2 P67 m = sigma 1 (m ^ 2) :=
  sg2_spec P67 m P67_prime hm hlt fun q hq _ => by
    by_cases h : q < 71
    · exact Or.inl (P67_cover q h hq)
    · exact Or.inr (by omega)

def chk : Bool :=
  (List.range' 601 600).all fun b => !(Nat.beq (3 * sg2 P67 b + 1) (4 * (b * b)))

set_option maxRecDepth 100000 in
lemma chk_true : chk = true := by decide +kernel

lemma main_b (b : ℕ) (hlo : 600 < b) (hhi : b ≤ 1200) :
    3 * sigma 1 (b * b) + 1 ≠ 4 * (b * b) := by
  have h := List.all_eq_true.mp chk_true b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.not_eq_true'] at h
  have hs : sg2 P67 b = sigma 1 (b * b) := by rw [sg2P_eq (by omega) (by omega), sq]
  rw [← hs]
  intro he
  rw [he] at h
  simp at h

end A237588Step

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  fun b hlo hhi _ _ _ _ _ => A237588Step.main_b b hlo hhi
