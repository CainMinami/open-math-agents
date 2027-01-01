import OMAReductions.R_oeis_a227760_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a227760.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a227760.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → ¬ n.Prime → (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
--   sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = n % p) →
--   sigma 1 (sigma 1 n) ≠ sigma 1 n + n

/-! A kernel check shows `σ(σ(n)) ≠ σ(n) + n` for every `n = 601..1200`, so the two extra
hypotheses are not needed. `σ` is computed by trial division over the primes up to `67`
(`sg`), which is exact below `71 ^ 2 = 5041`; every `σ(n)` in range is at most `3844`.
The hypotheses are not vacuous: `n = 620` is composite, `σ(620) = 1344 = 2 ^ 6 · 3 · 7`, and
`σ(1344 / 2 ^ 6) = σ(21) = 32 ≡ 0 = 620 mod 2`, `σ(448) = 1016 ≡ 2 ≡ 620 mod 3`,
`σ(192) = 508 ≡ 4 ≡ 620 mod 7`; there `σ(σ(620)) = σ(1344) = 4064 ≠ 1964`. -/

namespace A227760Step

open ArithmeticFunction

/-- Strip the prime `p` from `m` (with fuel); returns the cofactor and `σ (p ^ k)`. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | f + 1, m =>
    if m % p = 0 then ((strip p f (m / p)).1, 1 + p * (strip p f (m / p)).2)
    else (m, 1)

/-- `σ` by trial division over a list of primes. -/
def sg : List ℕ → ℕ → ℕ
  | [], m => if m = 1 then 1 else m + 1
  | p :: ps, m => (strip p 13 m).2 * sg ps (strip p 13 m).1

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

lemma strip_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    ∃ k, m = p ^ k * (strip p f m).1 ∧ (strip p f m).2 = sigma 1 (p ^ k) ∧
      ¬ p ∣ (strip p f m).1 ∧ 0 < (strip p f m).1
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
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp f (m / p) hq hlt'
      simp only [strip, if_pos hd]
      generalize strip p f (m / p) = r at hk1 hk2 hk3 hk4 ⊢
      refine ⟨k + 1, ?_, ?_, hk3, hk4⟩
      · rw [hmeq, hk1]; ring
      · rw [hk2, sigma_pow_succ hp]
    · simp only [strip, if_neg hd]
      refine ⟨0, by simp, by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hm⟩

lemma sg_spec : ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, p.Prime) → 0 < m → m < 5041 →
    (∀ q, q.Prime → q ∣ m → q ∈ L ∨ 71 ≤ q) → sg L m = sigma 1 m
  | [], m, _, hm, hlt, hcov => by
    simp only [sg]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have hpm : m.Prime := by
        by_contra hnp
        have hmf : m.minFac.Prime := Nat.minFac_prime h1
        have h71 := (hcov _ hmf (Nat.minFac_dvd m)).resolve_left (by simp)
        have hsq := Nat.minFac_sq_le_self hm hnp
        nlinarith
      exact (sigma_prime hpm).symm
  | p :: ps, m, hL, hm, hlt, hcov => by
    have hp : p.Prime := hL p (by simp)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp 13 m hm (by norm_num; omega)
    simp only [sg]
    generalize strip p 13 m = r at hk1 hk2 hk3 hk4 ⊢
    have hr_dvd : r.1 ∣ m := ⟨p ^ k, by rw [hk1]; ring⟩
    have hrle : r.1 ≤ m := Nat.le_of_dvd hm hr_dvd
    have ih := sg_spec ps r.1 (fun q hq => hL q (by simp [hq])) hk4 (by omega)
      (fun q hq hqd => by
        rcases hcov q hq (dvd_trans hqd hr_dvd) with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hqd hk3
          · exact Or.inl h
        · exact Or.inr h)
    rw [ih, hk2]
    conv_rhs => rw [hk1]
    exact (isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk3))).symm

lemma sgP_eq {m : ℕ} (hm : 0 < m) (hlt : m < 5041) : sg P67 m = sigma 1 m :=
  sg_spec P67 m P67_prime hm hlt fun q hq _ => by
    by_cases h : q < 71
    · exact Or.inl (P67_cover q h hq)
    · exact Or.inr (by omega)

def chk : Bool :=
  (List.range' 601 600).all fun n =>
    Nat.blt 0 (sg P67 n) && Nat.blt (sg P67 n) 5041 &&
      !(Nat.beq (sg P67 (sg P67 n)) (sg P67 n + n))

set_option maxRecDepth 100000 in
lemma chk_true : chk = true := by decide +kernel

lemma main_n (n : ℕ) (hlo : 600 < n) (hhi : n ≤ 1200) :
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n := by
  have h := List.all_eq_true.mp chk_true n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hs : sg P67 n = sigma 1 n := sgP_eq (by omega) (by omega)
  have hss : sg P67 (sg P67 n) = sigma 1 (sg P67 n) := sgP_eq h0 h1
  rw [← hs, ← hss]
  intro he
  rw [he] at h2
  simp at h2

end A227760Step

theorem OMA.solution : OMA.R_oeis_a227760_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun n hlo hhi _ _ => A227760Step.main_n n hlo hhi
