import OMAStatements.S_arxiv_1901_07882_c2
import Mathlib

namespace WeakGoldbach
open OMA.S_arxiv_1901_07882_c2

private theorem two_S (m p q : ℕ) :
    2 * S m p q = m * (2 * (p : ℤ) + ((m : ℤ) - 1) * ((q : ℤ) - p)) := by
  unfold S
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private theorem S_even (n p q : ℕ) :
    S (2 * n) p q = n * (2 * (p : ℤ) + (2 * (n : ℤ) - 1) * ((q : ℤ) - p)) := by
  have := two_S (2 * n) p q
  push_cast at this
  linarith

private theorem S_odd (n p q : ℕ) :
    S (2 * n + 1) p q = (2 * (n : ℤ) + 1) * ((p : ℤ) + n * ((q : ℤ) - p)) := by
  have := two_S (2 * n + 1) p q
  push_cast at this
  linarith

private theorem not_pow (a : ℕ) (ha : Even a) (h2 : 2 < a) (h : ∀ k : ℕ, a ≠ 2 ^ k) : RepEven a := by
  obtain ⟨p, hp, hpa, hodd⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ≠ 2 := by
    by_contra hcon
    push Not at hcon
    exact h _ (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun {d} hd hda => hcon d hd hda)
  have hpo : Odd p := hp.odd_of_ne_two hodd
  have h2p : 2 * p ∣ a :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 hpo) ha.two_dvd hpa
  obtain ⟨n, hn⟩ := h2p
  refine ⟨n, p, p, Nat.pos_of_ne_zero (by rintro rfl; omega), hp, hpo, hp, hpo, ?_⟩
  rw [S_even, hn]; push_cast; ring

private theorem gold (a p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (h : a = p + q) : RepEven a := by
  refine ⟨1, p, q, one_pos, hp, hpo, hq, hqo, ?_⟩
  rw [S_even, h]; push_cast; ring

private theorem small (k : ℕ) (h1 : 2 ≤ k) (h2 : k < 26) : RepEven (2 ^ k) := by
  interval_cases k
  · refine ⟨2, 7, 3, by norm_num, by norm_num, by decide, by norm_num, by decide, ?_⟩
    rw [S_even]; norm_num
  · exact gold _ 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 13 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 29 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 61 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 19 109 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 5 251 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 509 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 1021 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 19 2029 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 4093 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 13 8179 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 16381 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 19 32749 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 17 65519 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 13 131059 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 5 262139 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 19 524269 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 1048573 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 19 2097133 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 4194301 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 37 8388571 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 3 16777213 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
  · exact gold _ 61 33554371 (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)

private theorem pow_case (P : ℕ → Prop) (a : ℕ) (ha : Even a) (h2 : 2 < a) (hP : P a)
    (h : ∀ k : ℕ, 2 ≤ k → P (2 ^ k) → RepEven (2 ^ k)) : RepEven a := by
  by_cases hk : ∃ k : ℕ, a = 2 ^ k
  · obtain ⟨k, rfl⟩ := hk
    refine h k ?_ hP
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at h2
  · push Not at hk
    exact not_pow a ha h2 hk

private theorem comp_odd (a : ℕ) (ha : Odd a) (h1 : 1 < a) (hnp : ¬ a.Prime) : RepOdd a := by
  obtain ⟨b, hb⟩ := a.minFac_dvd
  have hp := Nat.minFac_prime (n := a) (by omega)
  have ho := ha
  rw [hb, Nat.odd_mul] at ho
  obtain ⟨hpo, n, hn⟩ := ho
  have hn0 : 0 < n := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    apply hnp
    rw [hb, hn]; simpa using hp
  refine ⟨n, a.minFac, a.minFac, hn0, hp, hpo, hp, hpo, ?_⟩
  rw [S_odd, sub_self, mul_zero, add_zero]
  calc (a : ℤ) = ((a.minFac * b : ℕ) : ℤ) := by rw [← hb]
    _ = _ := by rw [hn]; push_cast; ring

private theorem prime_core (m n : ℕ) (hm : (2 * m + 1).Prime) (hn : 0 < n) (x : ℤ)
    (h : ((2 * m + 1 : ℕ) : ℤ) = (2 * (n : ℤ) + 1) * x) : n = m ∧ x = 1 := by
  have hd : 2 * n + 1 ∣ 2 * m + 1 := by
    have : ((2 * n + 1 : ℕ) : ℤ) ∣ ((2 * m + 1 : ℕ) : ℤ) := ⟨x, by rw [h]; push_cast; ring⟩
    exact_mod_cast this
  have hnm : n = m := by
    rcases (Nat.dvd_prime hm).1 hd with h1 | h1 <;> omega
  subst hnm
  refine ⟨rfl, ?_⟩
  push_cast at h
  have h0 : (2 * (n : ℤ) + 1) ≠ 0 := by positivity
  exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact h)).symm

private theorem prime_odd (m : ℕ) (hm2 : 2 ≤ m) (hm : (2 * m + 1).Prime) :
    RepOdd (2 * m + 1) ↔
      ∃ k : ℕ, 0 < k ∧ (2 * k * m + 1).Prime ∧ (2 * k * (m - 1) + 1).Prime := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  constructor
  · rintro ⟨n, p, q, hn, hp, ⟨u, hu⟩, hq, ⟨v, hv⟩, h⟩
    rw [S_odd] at h
    obtain ⟨rfl, hx⟩ := prime_core _ _ hm hn _ h
    have hp1 := hp.one_lt
    have huv : v < u := by
      by_contra hle
      push Not at hle
      have h1 : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) * ((q : ℤ) - p) := by
        apply mul_nonneg (by positivity)
        rw [hu, hv]; push_cast
        have : (u : ℤ) ≤ v := by exact_mod_cast hle
        linarith
      have : (1 : ℤ) < p := by exact_mod_cast hp1
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt huv
    refine ⟨k + 1, by omega, ?_, ?_⟩
    · have : p = 2 * (k + 1) * (r + 1) + 1 := by
        zify
        rw [hu, hv, hk] at hx
        rw [hu, hk]
        push_cast at hx ⊢
        linarith
      rwa [← this]
    · have : q = 2 * (k + 1) * (r + 1 - 1) + 1 := by
        rw [Nat.add_sub_cancel]
        zify
        rw [hu, hv, hk] at hx
        rw [hv]
        push_cast at hx ⊢
        linarith
      rwa [← this]
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨r + 1, _, _, by omega, h1, ⟨k * (r + 1), by ring⟩, h2, ⟨k * (r + 1 - 1), by ring⟩, ?_⟩
    rw [S_odd, Nat.add_sub_cancel]
    push_cast; ring

private theorem three : ¬ RepOdd 3 := by
  rintro ⟨n, p, q, hn, hp, _, hq, _, h⟩
  rw [S_odd] at h
  obtain ⟨rfl, hx⟩ := prime_core 1 n (by norm_num) hn ((p : ℤ) + n * ((q : ℤ) - p)) h
  have : (q : ℤ) = 1 := by rw [← hx, Nat.cast_one]; ring
  exact hq.one_lt.ne' (by exact_mod_cast this)

end WeakGoldbach

open WeakGoldbach OMA.S_arxiv_1901_07882_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_07882_c2.main := by
  refine ⟨not_pow, ⟨fun h k hk => ?_, fun h a ha h2 => ?_⟩, fun a ha h2 hlt => ?_, comp_odd,
    prime_odd, three⟩
  · have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact h _ ((Nat.even_pow.2 ⟨even_two, by omega⟩)) (by omega)
  · exact pow_case (fun _ => True) a ha h2 trivial fun k hk _ => h k hk
  · exact pow_case (fun a => a < 2 ^ 26) a ha h2 hlt fun k hk hk' =>
      small k hk ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hk')
