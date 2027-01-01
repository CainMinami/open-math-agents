import OMAStatements.S_mo_81729_c2

namespace QuasiMersenne
open Finset

private theorem splitComposite {m : ℕ} (hm : 2 ≤ m) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ m = p * q := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  have h : 2 ≤ q := by
    by_contra! h
    interval_cases q
    · simp at hq
      omega
    · simp at hq
      exact hc (hq.symm ▸ hp)
  exact ⟨_, q, hp, Nat.minFac_le_of_dvd h (hq ▸ dvd_mul_left q m.minFac : q ∣ m), hq⟩

private theorem noSquare {n p : ℕ} (hn : 2 ≤ n) (h : mersenne n = p * p) : False := by
  have t := mersenne_mod_four hn
  rw [h, Nat.mul_mod] at t
  have : p % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases p % 4 <;> norm_num at t

private theorem noCube {n p : ℕ} (hp : 2 ≤ p)
    (h : mersenne n = p * (p * p)) : False := by
  let d := p * (p - 1) + 1
  have hd : 1 < d := by
    dsimp [d]
    have : 0 < p * (p - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have ho : Odd d := by
    rw [Nat.odd_iff]
    unfold d
    rw [Nat.add_mod, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one p with t | t
    · simp [t]
    · have u : (p - 1) % 2 = 0 := by omega
      simp [u]
  have he : d ∣ 2 ^ n := by
    refine ⟨p + 1, ?_⟩
    rw [← succ_mersenne, h]
    unfold d
    generalize ht : p - 1 = k
    have hk : p = k + 1 := by omega
    rw [hk]
    ring
  have := ((Nat.coprime_two_right.mpr ho).pow_right n).eq_one_of_dvd he
  omega

private theorem four {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : p < q) :
    ¬ (p * q).Prime ∧ (p * q).divisors.card = 4 := by
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h
    · exact hp.ne_one h
    · omega)
  refine ⟨Nat.not_prime_mul hp.ne_one hq.ne_one, ?_⟩
  rw [hc.card_divisors_mul, hp.divisors, hq.divisors]
  simp [Ne.symm hp.ne_one, Ne.symm hq.ne_one]

private theorem meanBound {n : ℕ} (hn : 9 ≤ n) :
    4 * mersenne n < ∑ k ∈ Ioc 0 (mersenne n), k.divisors.card := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  let t := 2 ^ a
  have ht : 0 < t := by unfold t; positivity
  have he : mersenne (9 + a) + 1 = 512 * t := by
    rw [succ_mersenne, pow_add]; rfl
  simp_rw [← ArithmeticFunction.sigma_zero_apply]
  rw [ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div]
  calc
    _ < (∑ i ∈ Ioc 0 40, 511 / i) * t := by
      have h : (∑ i ∈ Ioc 0 40, 511 / i : ℕ) = 2169 := by decide +kernel
      rw [h]
      omega
    _ ≤ ∑ i ∈ Ioc 0 40, mersenne (9 + a) / i := by
      rw [Finset.sum_mul]
      refine sum_le_sum fun i hi => (Nat.le_div_iff_mul_le (mem_Ioc.mp hi).1).mpr ?_
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right t (Nat.div_mul_le_self 511 i)).trans (by omega)
    _ ≤ _ := sum_le_sum_of_subset (fun i hi => by simp only [mem_Ioc] at *; omega)

private theorem factors {n : ℕ} (hn : 2 ≤ n) (hc : ¬ (mersenne n).Prime)
    (hs : (mersenne n).divisors.card ≤ 4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ mersenne n = p * q ∧
      ∀ d : ℕ, 1 < d → d ∣ mersenne n → d * d < mersenne n → d = p := by
  have hm : 1 < mersenne n := one_lt_mersenne.mpr hn
  obtain ⟨p,q,hp,hle,he⟩ := splitComposite hm hc
  have h2 := hp.two_le
  have hl : p < q := hle.lt_of_ne (by rintro rfl; exact noSquare hn he)
  have hq : q < mersenne n := by nlinarith
  have hd : ({1,p,q,mersenne n} : Finset ℕ) = (mersenne n).divisors := by
    apply eq_of_subset_of_card_le
    · intro x hx
      apply Nat.mem_divisors.mpr
      refine ⟨?_, by omega⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_dvd _
      · rw [he]; exact dvd_mul_right _ _
      · rw [he]; exact dvd_mul_left _ _
      · exact dvd_refl _
    · have hh : ({1,p,q,mersenne n} : Finset ℕ).card = 4 := by
        simp [show 1 ≠ p by omega, show 1 ≠ q by omega, show 1 ≠ mersenne n by omega,
          hl.ne, show p ≠ mersenne n by omega, hq.ne]
      omega
  have small : ∀ d : ℕ, 1 < d → d ∣ mersenne n → d < q → d = p := by
    intro d h1 hdv hlt
    have hmem := Nat.mem_divisors.mpr ⟨hdv, show mersenne n ≠ 0 by omega⟩
    rw [← hd] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    omega
  have hprime : q.Prime := by
    by_contra h
    obtain ⟨a,b,ha,hab,hprod⟩ := splitComposite (by omega : 2 ≤ q) h
    have ha2 := ha.two_le
    have hb : b < q := by nlinarith
    have dv : q ∣ mersenne n := by rw [he]; exact dvd_mul_left _ _
    have ea := small a ha2 (dvd_trans (Dvd.intro b hprod.symm) dv) (by omega)
    have eb := small b (by omega) (dvd_trans (by rw [hprod]; exact dvd_mul_left _ _) dv) hb
    exact noCube (n := n) h2 (by rw [he, hprod, ea, eb])
  refine ⟨p,q,hp,hprime,hl,he,fun d h1 hdv hlt => small d h1 hdv ?_⟩
  by_contra! h
  exact (not_le.mpr hlt) (he.le.trans (Nat.mul_le_mul (by omega) h))

private theorem smallSquare {a n : ℕ} (ha : 1 < a) (hn : a + a ≤ n) :
    mersenne a * mersenne a < mersenne n := by
  apply lt_of_lt_of_le _ (mersenne_le_mersenne.mpr hn)
  have h := succ_mersenne (a + a)
  rw [pow_add, ← succ_mersenne] at h
  have := one_lt_mersenne.mpr ha
  nlinarith

end QuasiMersenne

open QuasiMersenne

theorem OMA.solution : type_of% @OMA.S_mo_81729_c2.main := by
  refine ⟨?_, fun _ hn => meanBound hn, ?_, ?_⟩
  · intro n hn
    constructor
    · rintro ⟨hc, hs⟩
      obtain ⟨p,q,hp,hq,hl,he,small⟩ := factors hn hc hs
      by_cases h : n.Prime
      · exact Or.inl ⟨h,p,q,hp,hq,hl,he⟩
      obtain ⟨a,b,ha,hab,hprod⟩ := splitComposite hn h
      have ha2 := ha.two_le
      have hb2 : 2 ≤ b := by omega
      have da : a ∣ n := ⟨b,hprod⟩
      have db : b ∣ n := by rw [hprod]; exact dvd_mul_left _ _
      have ea := small (mersenne a) (one_lt_mersenne.mpr ha2)
        (Nat.pow_sub_one_dvd_pow_sub_one 2 da) (smallSquare ha2 (by nlinarith))
      have eb := small (mersenne b) (one_lt_mersenne.mpr hb2)
        (Nat.pow_sub_one_dvd_pow_sub_one 2 db) (smallSquare hb2 (by nlinarith))
      have e := strictMono_mersenne.injective (ea.trans eb.symm)
      right
      refine ⟨a,ha,by rw [hprod, ← e, sq],ea.symm ▸ hp,?_⟩
      rw [ea, he, Nat.mul_div_cancel_left _ hp.pos]
      exact hq
    · rintro (⟨_,p,q,hp,hq,hl,he⟩ | ⟨r,hr,he,hp,hq⟩)
      · rw [he]
        exact ⟨(four hp hq hl).1, (four hp hq hl).2.le⟩
      · have hd : mersenne r ∣ mersenne n :=
          Nat.pow_sub_one_dvd_pow_sub_one 2 (by rw [he, sq]; exact dvd_mul_right _ _)
        have hm := Nat.mul_div_cancel' hd
        have hr2 := hr.two_le
        have hs := smallSquare hr2 (show r + r ≤ n by nlinarith)
        have hl : mersenne r < mersenne n / mersenne r := by
          by_contra! h
          exact hs.not_ge (hm.ge.trans (Nat.mul_le_mul_left _ h))
        have ht := four hp hq hl
        rw [hm] at ht
        exact ⟨ht.1, ht.2.le⟩
  · change ¬ Nat.Prime (7 * 73) ∧ (Nat.divisors (7 * 73)).card = 4
    exact four (by norm_num) (by norm_num) (by decide)
  · change ¬ Nat.Prime (23 * 89) ∧ (Nat.divisors (23 * 89)).card = 4
    exact four (by norm_num) (by norm_num) (by decide)
