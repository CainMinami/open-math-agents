import OMAReductions.R_oeis_a281189_R1_H2_R1_H2_R1

namespace OMA.A281189Lucas

def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e % 2 = 1 then pm f (a * a % m) (e / 2) m * a % m else pm f (a * a % m) (e / 2) m

theorem pm_spec : ∀ f a e m, e < 2 ^ f → pm f a e m = a ^ e % m
  | 0, a, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | f + 1, a, e, m, h => by
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have he : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    simp only [pm, pm_spec f _ _ _ h2]
    split_ifs with ho
    · have : a ^ e = (a * a) ^ (e / 2) * a := by
        conv_lhs => rw [he, ho, pow_succ, pow_mul, sq]
      rw [← Nat.pow_mod, Nat.mod_mul_mod, this]
    · have ho' : e % 2 = 0 := by omega
      have : a ^ e = (a * a) ^ (e / 2) := by
        conv_lhs => rw [he, ho', add_zero, pow_mul, sq]
      rw [← Nat.pow_mod, this]

theorem lucas' (p a f : ℕ) (hp : 2 ≤ p) (hf : p < 2 ^ f)
    (h1 : pm f a (p - 1) p = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → pm f a ((p - 1) / q) p ≠ 1) : p.Prime := by
  have key : ∀ e, e < 2 ^ f → (((a : ℕ) : ZMod p) ^ e = 1 ↔ pm f a e p = 1) := by
    intro e he
    rw [pm_spec f a e p he, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show 1 < p by omega)]
  refine lucas_primality p (a : ZMod p) ((key _ (by omega)).2 h1) ?_
  intro q hq hqd
  rw [Ne, key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  exact hd q hq hqd

theorem two_or (q i j r : ℕ) (hr : r.Prime) (hq : q.Prime) (h : q ∣ 2 ^ i * r ^ j) :
    q = 2 ∨ q = r := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow h))

theorem P13 : (1 + (2 * 13) ^ 8 * 13 ^ 16).Prime := by
  refine lucas' _ 3 100 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have e : 1 + (2 * 13) ^ 8 * 13 ^ 16 - 1 = 2 ^ 8 * 13 ^ 24 := by norm_num
  rw [e] at hqd
  rcases two_or q 8 24 13 (by norm_num) hq hqd with rfl | rfl <;> decide +kernel

theorem P17 : (1 + (2 * 17) ^ 1 * 2839714).Prime := by
  refine lucas' _ 2 30 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have e : 1 + (2 * 17) ^ 1 * 2839714 - 1 = 2 ^ 2 * 17 ^ 6 := by norm_num
  rw [e] at hqd
  rcases two_or q 2 6 17 (by norm_num) hq hqd with rfl | rfl <;> decide +kernel

theorem P23 : (1 + (2 * 23) ^ 4 * 1).Prime := by
  refine lucas' _ 3 30 (by norm_num) (by norm_num) (by decide +kernel) ?_
  intro q hq hqd
  have e : 1 + (2 * 23) ^ 4 * 1 - 1 = 2 ^ 4 * 23 ^ 4 := by norm_num
  rw [e] at hqd
  rcases two_or q 4 4 23 (by norm_num) hq hqd with rfl | rfl <;> decide +kernel

end OMA.A281189Lucas

open OMA.A281189Lucas in
theorem OMA.solution : OMA.R_oeis_a281189_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨65537, 13 ^ 16, 16, 8, by norm_num, P13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 2839714, 5, 1, by norm_num, P17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1, 1, 4, by norm_num, P23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
