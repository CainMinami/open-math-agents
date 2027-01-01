import OMAStatements.S_oeis_a087262_c2
import Mathlib

namespace PfA087262
open OMA.S_oeis_a087262_c2

lemma ev {n : ℕ} (h : n % 2 = 0) : collatz n = n / 2 := by simp [collatz, h]
lemma od {n : ℕ} (h : n % 2 = 1) : collatz n = 3 * n + 1 := by simp [collatz, h]

lemma start (n : ℕ) : n ∈ trajectory n := ⟨0, rfl, by simp⟩

lemma next {n x : ℕ} (hx : x ∈ trajectory n) (h1 : x ≠ 1) : collatz x ∈ trajectory n := by
  obtain ⟨k, hk, hi⟩ := hx
  refine ⟨k+1, by rw [Function.iterate_succ_apply', hk], ?_⟩
  intro i hik
  rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | h
  · exact hi i h
  · rw [h, hk]; exact h1

lemma prev {n x : ℕ} (hx : x ∈ trajectory n) (h : x ≠ n) :
    ∃ y ∈ trajectory n, y ≠ 1 ∧ collatz y = x := by
  obtain ⟨k, hk, hi⟩ := hx
  cases k with
  | zero => exact absurd hk.symm h
  | succ k =>
    rw [Function.iterate_succ_apply'] at hk
    exact ⟨_, ⟨k, rfl, fun i hik => hi i (by omega)⟩, hi k (by omega), hk⟩

lemma posn {n x : ℕ} (hn : 1 ≤ n) (hx : x ∈ trajectory n) : 1 ≤ x := by
  obtain ⟨k, hk, -⟩ := hx
  subst hk
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (collatz^[k] n) with h | h
    · rw [ev h]; omega
    · rw [od h]; omega

lemma last {n P : ℕ} (hn : 1 ≤ n) (hP : IsPeak n P) (hne : P ≠ n) :
    ∃ x ∈ trajectory n, x ≠ 1 ∧ x % 2 = 1 ∧ 1 ≤ x ∧ P = 3*x+1 ∧ P % 4 = 0 := by
  obtain ⟨x, hx, hx1, hxP⟩ := prev hP.1 hne
  have h0 := posn hn hx
  have hle : x ≤ P := hP.2 hx
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [ev h] at hxP; omega
  rw [od h] at hxP
  have h2 := next hP.1 (by omega : P ≠ 1)
  rw [ev (by omega : P % 2 = 0)] at h2
  refine ⟨x, hx, hx1, h, h0, hxP.symm, ?_⟩
  by_contra hc
  have h3 := next h2 (by omega)
  rw [od (by omega)] at h3
  have := hP.2 h3
  omega

lemma mod12 {n P : ℕ} (hn : 1 ≤ n) (hP : IsPeak n P) (hne : P ≠ n) : P % 12 = 4 := by
  obtain ⟨x, _, _, _, _, h1, h2⟩ := last hn hP hne
  omega

lemma mod36 {n P : ℕ} (hn : 1 ≤ n) (hP : IsPeak n P) (hne : P ≠ n) (hd : n ∣ P) : P % 36 = 16 := by
  obtain ⟨x, hx, hx1, hodd, h0, h1, h2⟩ := last hn hP hne
  have hxn : ¬ x ∣ n := by
    intro h
    have h3 : x ∣ 3*x+1 := h1 ▸ h.trans hd
    exact hx1 (Nat.dvd_one.1 ((Nat.dvd_add_right (Dvd.intro_left 3 rfl)).1 h3))
  obtain ⟨y, hy, hy1, hyx⟩ := prev hx (fun h => hxn (h ▸ dvd_rfl))
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  swap
  · rw [od h] at hyx; omega
  rw [ev h] at hyx
  have hy2 : y = 2*x := by omega
  obtain ⟨z, hz, hz1, hzy⟩ := prev hy (fun h => hxn ⟨2, by omega⟩)
  have hzP : z ≤ P := hP.2 hz
  rcases Nat.mod_two_eq_zero_or_one z with h' | h'
  · rw [ev h'] at hzy; omega
  rw [od h'] at hzy
  omega

lemma halve (j n : ℕ) : collatz^[j] (2^j*n) = n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2^(j+1)*n = 2*(2^j*n) := by ring
    rw [Function.iterate_succ_apply, e, ev (by omega), Nat.mul_div_cancel_left _ (by norm_num), ih]

lemma one_orbit (k : ℕ) : collatz^[k] 1 = 1 ∨ collatz^[k] 1 = 2 ∨ collatz^[k] 1 = 4 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

lemma nopow {n P : ℕ} (hn : 1 ≤ n) (h1 : 1 ∈ trajectory n) (hP : IsPeak n P) (hne : P ≠ n) (j : ℕ) :
    P ≠ 2^j*n := by
  intro hj
  have h12 := mod12 hn hP hne
  obtain ⟨k, hk, hi⟩ := hP.1
  obtain ⟨t, ht, -⟩ := h1
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact absurd hk.symm hne
    · exact h
  have hper : collatz^[j+k] n = n := by
    rw [Function.iterate_add_apply, hk, hj, halve]
  have hper' : collatz^[(j+k)*t] n = n := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hper t
  have ht2 : t ≤ (j+k)*t := Nat.le_mul_of_pos_left t (by omega)
  have horb : collatz^[(j+k)*t - t] 1 = n := by
    rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel ht2, hper']
  have hsmall : n = 1 ∨ n = 2 ∨ n = 4 := by
    have := one_orbit ((j+k)*t - t); rw [horb] at this; exact this
  have hk3 : ∀ m, collatz^[m] n = 1 → k ≤ m := by
    intro m hm
    by_contra hc
    exact hi m (by omega) hm
  rcases hsmall with h | h | h
  · subst h; have := hk3 0 rfl; omega
  · subst h
    have := hk3 1 (by decide)
    have hk1 : k = 1 := by omega
    subst hk1
    have : collatz^[1] 2 = 1 := by decide
    omega
  · subst h
    have := hk3 2 (by decide)
    have h2 : collatz^[1] 4 = 2 := by decide
    have h3 : collatz^[2] 4 = 1 := by decide
    have hk1 : k = 1 ∨ k = 2 := by omega
    rcases hk1 with h | h <;> subst h <;> omega

lemma fin_peak (n t : ℕ) (ht : collatz^[t] n = 1) :
    ∃ P, IsPeak n P := by
  have hfin : (trajectory n).Finite := by
    refine ((Set.finite_Iic t).image (fun k => collatz^[k] n)).subset ?_
    rintro x ⟨k, hk, hi⟩
    refine ⟨k, ?_, hk⟩
    by_contra hc
    exact hi t (by simpa using hc) ht
  obtain ⟨P, hP, hm⟩ := Set.exists_max_image _ id hfin ⟨n, start n⟩
  exact ⟨P, hP, fun x hx => hm x hx⟩

lemma isPeak_of (n t P : ℕ) (ht : collatz^[t] n = 1) (k : ℕ) (hk : collatz^[k] n = P)
    (hi : ∀ i < k, collatz^[i] n ≠ 1) (hb : ∀ i ≤ t, collatz^[i] n ≤ P) : IsPeak n P := by
  refine ⟨⟨k, hk, hi⟩, ?_⟩
  rintro x ⟨m, hm, hmi⟩
  have : m ≤ t := by
    by_contra hc
    exact hmi t (by omega) ht
  exact hm ▸ hb m this

end PfA087262

theorem OMA.solution : type_of% @OMA.S_oeis_a087262_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n P hn hP h3 hd
    by_contra hne
    have := PfA087262.mod12 hn hP hne
    have := h3.trans hd
    omega
  · intro n P hn hP hne
    exact ⟨PfA087262.mod12 hn hP hne, PfA087262.mod36 hn hP hne⟩
  · intro n hn h1
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht, -⟩ := h1
      exact PfA087262.fin_peak n t ht
    · intro P hP hd hne
      have hpow := PfA087262.nopow hn h1 hP hne
      have h12 := PfA087262.mod12 hn hP hne
      obtain ⟨q, hq⟩ := hd
      have hdiv : P / n = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
      have hq3 : ¬ 3 ∣ q := by
        intro h
        have : 3 ∣ P := hq ▸ h.mul_left n
        omega
      have e0 := hpow 0
      have e1 := hpow 1
      have e2 := hpow 2
      have e3 := hpow 3
      have e4 := hpow 4
      have big : ∀ c, 5 ≤ c → c * n ≤ n * c := fun c _ => by rw [mul_comm]
      have hne' : ∀ c, q = c → P = c * n := fun c h => by rw [hq, h, mul_comm]
      norm_num at e0 e1 e2 e3 e4
      have hcop : n % 2 = 1 → 4 ∣ q := fun h => by
        have h4 : 4 ∣ n * q := by rw [← hq]; omega
        exact (Nat.Coprime.dvd_of_dvd_mul_left (by
          have : Nat.Coprime 2 n := (Nat.coprime_two_left).2 (Nat.odd_iff.2 h)
          exact Nat.Coprime.pow_left 2 this) h4)
      have hcop2 : n % 4 = 2 → 2 ∣ q := fun h => by
        obtain ⟨m, hm⟩ : ∃ m, n = 2*m := ⟨n/2, by omega⟩
        have h4 : 2 ∣ m * q := by
          have : P = 2*(m*q) := by rw [hq, hm]; ring
          omega
        exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_two_left).2 (Nat.odd_iff.2 (by omega))) h4)
      have n0 : q ≠ 0 := fun h => by have := hne' 0 h; omega
      have n1 : q ≠ 1 := fun h => by have := hne' 1 h; omega
      have n2 : q ≠ 2 := fun h => by have := hne' 2 h; omega
      have n4 : q ≠ 4 := fun h => by have := hne' 4 h; omega
      have n8 : q ≠ 8 := fun h => by have := hne' 8 h; omega
      have n16 : q ≠ 16 := fun h => by have := hne' 16 h; omega
      refine ⟨hpow, by rw [hdiv]; exact hq3, ?_, ?_, ?_⟩
      · rw [hq, mul_comm]; exact Nat.mul_le_mul_left n (by omega)
      · intro h; have := hcop2 h
        rw [hq, mul_comm]; exact Nat.mul_le_mul_left n (by omega)
      · intro h; have := hcop h
        rw [hq, mul_comm]; exact Nat.mul_le_mul_left n (by omega)
  · exact PfA087262.isPeak_of 1 0 1 rfl 0 rfl (by simp) (by decide)
  · exact PfA087262.isPeak_of 3 7 16 (by decide) 3 (by decide) (by decide) (by decide)
