import OMAStatements.S_oeis_a088164_c2

-- Upstream: lefttosolve statements/oeis-a088164-c2.lean (declaration OMA.S_oeis_a088164_c2.main)
-- Credit: @TataSatyaPratheek
-- Disproof at the composite n = N = 409407431 = 59 * 1559 * 4451 (the counterexample reported in
-- review issue #371869 by chalu72; this Lean is our own). The left side fails since N is not prime.
-- For the right side, with A_p(i) = sum_{a<p} a^i: if p^3 | A_p(e+2), p^2 | A_p(e+1), p | A_p(e)
-- then p^3 | sum_{j<pM} j^(e+2) for every M (expand (a + pm)^(e+2) to second order in pm).
-- The nine values A_p(N-2) mod p^3, A_p(N-3) mod p^2, A_p(N-4) mod p are computed by the kernel
-- (`decide +kernel`, binary modular exponentiation with a proved specification); the three
-- prime cubes are pairwise coprime with product N^3.

namespace OMA.P_oeis_a088164_c2

/-- `b ^ e % m` by binary exponentiation; the first argument bounds the bit length of `e`. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e => if e = 0 then 1 % m else
      if e % 2 = 1 then b * pm m f (b * b % m) (e / 2) % m else pm m f (b * b % m) (e / 2)

/-- `(∑_{a < n} a ^ e) % m`, computed term by term. -/
def sm (m e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (sm m e n + pm m 40 n e) % m

theorem pm_spec (m : ℕ) : ∀ f b e, e < 2 ^ f → pm m f b e = b ^ e % m
  | 0, b, e, he => by
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | f + 1, b, e, he => by
    have ih := pm_spec m f (b * b % m) (e / 2) (by rw [pow_succ] at he; omega)
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih]
      have he' : b ^ e = b * (b * b) ^ (e / 2) := by
        conv_lhs => rw [← Nat.div_add_mod e 2, h1]
        rw [pow_succ, pow_mul, sq]
        ring
      have hm : (b * b % m) ^ (e / 2) % m ≡ (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).trans (Nat.ModEq.pow _ (Nat.mod_modEq _ _))
      exact (Nat.ModEq.mul_left b hm).trans (by rw [he'])
    · rw [ih]
      have h2 : e % 2 = 0 := by omega
      have he' : (b * b) ^ (e / 2) = b ^ e := by
        conv_rhs => rw [← Nat.div_add_mod e 2, h2, add_zero, pow_mul, sq]
      exact (Nat.ModEq.pow _ (Nat.mod_modEq _ _)).trans (by rw [he'])

theorem sm_spec (m e : ℕ) (he : e < 2 ^ 40) : ∀ n, sm m e n = (∑ a ∈ Finset.range n, a ^ e) % m
  | 0 => by simp [sm]
  | n + 1 => by
    rw [sm, sm_spec m e he n, pm_spec m 40 n e he, Finset.sum_range_succ, ← Nat.add_mod]

theorem expand (e : ℕ) : ∀ a c : ℕ, ∃ Q : ℕ, (a + c) ^ (e + 2) =
    a ^ (e + 2) + (e + 2) * a ^ (e + 1) * c + (e + 2).choose 2 * a ^ e * c ^ 2 + c ^ 3 * Q := by
  induction e with
  | zero => intro a c; exact ⟨0, by simp; ring⟩
  | succ e ih =>
    intro a c
    obtain ⟨Q, hQ⟩ := ih a c
    refine ⟨(e + 2).choose 2 * a ^ e + (a + c) * Q, ?_⟩
    have hc : (e + 1 + 2).choose 2 = (e + 2).choose 2 + (e + 2) := by
      rw [show e + 1 + 2 = (e + 2) + 1 by ring, Nat.choose_succ_succ', Nat.choose_one_right]
      ring
    have h3 : (a + c) ^ (e + 1 + 2) = (a + c) ^ (e + 2) * (a + c) := by
      rw [← pow_succ]
    rw [hc, h3, hQ]
    ring

theorem block (p e : ℕ) (h3 : p ^ 3 ∣ ∑ a ∈ Finset.range p, a ^ (e + 2))
    (h2 : p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ (e + 1)) (h1 : p ∣ ∑ a ∈ Finset.range p, a ^ e) :
    ∀ M, p ^ 3 ∣ ∑ j ∈ Finset.range (p * M), j ^ (e + 2) := by
  choose Q hQ using expand e
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add, mul_one, Finset.sum_range_add]
    refine dvd_add ih ?_
    have hs : ∑ x ∈ Finset.range p, (p * M + x) ^ (e + 2) =
        ∑ x ∈ Finset.range p, x ^ (e + 2) +
        (e + 2) * (p * M) * ∑ x ∈ Finset.range p, x ^ (e + 1) +
        (e + 2).choose 2 * (p * M) ^ 2 * ∑ x ∈ Finset.range p, x ^ e +
        (p * M) ^ 3 * ∑ x ∈ Finset.range p, Q x (p * M) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_comm (p * M) x, hQ x (p * M)]
      ring
    rw [hs]
    refine dvd_add (dvd_add (dvd_add h3 ?_) ?_) ?_
    · obtain ⟨k, hk⟩ := h2
      exact ⟨(e + 2) * M * k, by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ := h1
      exact ⟨(e + 2).choose 2 * M ^ 2 * k, by rw [hk]; ring⟩
    · exact ⟨M ^ 3 * ∑ x ∈ Finset.range p, Q x (p * M), by ring⟩

theorem range_Ico (N E : ℕ) (hN : 0 < N) (hE : E ≠ 0) :
    ∑ j ∈ Finset.range N, j ^ E = ∑ j ∈ Finset.Ico 1 N, j ^ E := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, zero_pow hE, zero_add]

theorem combine (S : ℕ) (h1 : 59 ^ 3 ∣ S) (h2 : 1559 ^ 3 ∣ S) (h3 : 4451 ^ 3 ∣ S) :
    409407431 ^ 3 ∣ S := by
  rw [show (409407431 : ℕ) ^ 3 = 59 ^ 3 * 1559 ^ 3 * 4451 ^ 3 by norm_num]
  have c1 : Nat.Coprime (59 ^ 3) (1559 ^ 3) := by norm_num
  have c2 : Nat.Coprime (59 ^ 3 * 1559 ^ 3) (4451 ^ 3) := by norm_num
  exact c2.mul_dvd_of_dvd_of_dvd (c1.mul_dvd_of_dvd_of_dvd h1 h2) h3

set_option maxRecDepth 100000 in
theorem p59 : 59 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 := by
  have h3 : sm (59 ^ 3) (409407427 + 2) 59 = 0 := by decide +kernel
  have h2 : sm (59 ^ 2) (409407427 + 1) 59 = 0 := by decide +kernel
  have h1 : sm 59 409407427 59 = 0 := by decide +kernel
  rw [sm_spec _ _ (by norm_num)] at h3 h2 h1
  have := block 59 409407427 (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h2)
    (Nat.dvd_of_mod_eq_zero h1) 6939109
  rwa [show 59 * 6939109 = 409407431 by norm_num,
    show 409407427 + 2 = 409407429 by norm_num] at this

set_option maxRecDepth 100000 in
theorem p1559 : 1559 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 := by
  have h3 : sm (1559 ^ 3) (409407427 + 2) 1559 = 0 := by decide +kernel
  have h2 : sm (1559 ^ 2) (409407427 + 1) 1559 = 0 := by decide +kernel
  have h1 : sm 1559 409407427 1559 = 0 := by decide +kernel
  rw [sm_spec _ _ (by norm_num)] at h3 h2 h1
  have := block 1559 409407427 (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h2)
    (Nat.dvd_of_mod_eq_zero h1) 262609
  rwa [show 1559 * 262609 = 409407431 by norm_num,
    show 409407427 + 2 = 409407429 by norm_num] at this

set_option maxRecDepth 100000 in
theorem p4451 : 4451 ^ 3 ∣ ∑ j ∈ Finset.range 409407431, j ^ 409407429 := by
  have h3 : sm (4451 ^ 3) (409407427 + 2) 4451 = 0 := by decide +kernel
  have h2 : sm (4451 ^ 2) (409407427 + 1) 4451 = 0 := by decide +kernel
  have h1 : sm 4451 409407427 4451 = 0 := by decide +kernel
  rw [sm_spec _ _ (by norm_num)] at h3 h2 h1
  have := block 4451 409407427 (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h2)
    (Nat.dvd_of_mod_eq_zero h1) 91981
  rwa [show 4451 * 91981 = 409407431 by norm_num,
    show 409407427 + 2 = 409407429 by norm_num] at this

/-- The composite number `409407431 = 59 · 1559 · 4451` satisfies `N³ ∣ S_{N−2}(N)`. -/
theorem key : (∑ j ∈ Finset.Ico 1 409407431, j ^ (409407431 - 2)) ≡ 0 [MOD 409407431 ^ 3] := by
  rw [Nat.modEq_zero_iff_dvd, show 409407431 - 2 = 409407429 by norm_num,
    ← range_Ico _ _ (by norm_num) (by norm_num)]
  exact combine _ p59 p1559 p4451

end OMA.P_oeis_a088164_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088164_c2.main) := by
  intro h
  have hN : ¬ Nat.Prime 409407431 := by norm_num
  exact hN ((h 409407431 (by norm_num)).mpr OMA.P_oeis_a088164_c2.key).1
