import OMAStatements.S_oeis_a145552

namespace OMA.S_oeis_a145552_proof

private lemma prime_dvd_quad {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) {a b : ℤ}
    (h : (p : ℤ) ∣ a ^ 2 - a * b + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have := Fact.mk hp
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h
  obtain ⟨k, hk⟩ : 3 ∣ 2 * p - 1 := by omega
  -- cubing is injective in `ZMod p` since `3 * k = 2 * p - 1`
  have key (z : ZMod p) : (z ^ 3) ^ k = z := by
    rw [← pow_mul, ← hk, two_mul, Nat.add_sub_assoc hp.one_le, pow_add, ZMod.pow_card,
      ← pow_succ', Nat.sub_add_cancel hp.one_le, ZMod.pow_card]
  have e : (a : ZMod p) = -b := by
    rw [← key a, show (a : ZMod p) ^ 3 = (-b) ^ 3 by linear_combination ((a : ZMod p) + b) * h, key]
  rw [e] at h ⊢
  rcases mul_eq_zero.1 (show (3 : ZMod p) * (b : ZMod p) ^ 2 = 0 by linear_combination h) with h3 | hb
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
      ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h3))
    omega
  · simp [pow_eq_zero_iff two_ne_zero |>.1 hb]

private lemma prime_dvd_of_cubes {p k m x y : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hbound : 4 * m < p ^ (2 * k)) (hx : 0 < x) (hxy : x ^ 3 + y ^ 3 = p ^ k * m) :
    p ∣ x ∧ p ∣ y := by
  by_contra hnot
  have h0 : (p : ℤ) ^ k ∣ ((x : ℤ) + y) * ((x : ℤ) ^ 2 - x * y + y ^ 2) :=
    ⟨m, by zify at hxy; linear_combination hxy⟩
  have h1 := (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right k
    (fun h => hnot (by exact_mod_cast prime_dvd_quad hp hp3 h)) h0
  have h2 : (p ^ k) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) :=
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (by exact_mod_cast h1)) 3).trans
      (add_pow_le x.zero_le y.zero_le 3)
  rw [pow_mul'] at hbound
  rw [hxy] at h2
  nlinarith [Nat.mul_lt_mul_of_pos_left hbound (pow_pos hp.pos k)]

private lemma prime_sq_dvd {p m x y : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hm : 4 * m < p ^ 6)
    (hx : 0 < x) (heq : x ^ 3 + y ^ 3 = p ^ 6 * m) : p ^ 2 ∣ x ∧ p ^ 2 ∣ y := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := prime_dvd_of_cubes (k := 6) hp hp3
    (hm.trans_le (Nat.pow_le_pow_right hp.pos (by norm_num))) hx heq
  obtain ⟨c, d⟩ := prime_dvd_of_cubes (x := a) (y := b) (k := 3) (m := m) hp hp3 hm
    (Nat.pos_of_mul_pos_left hx)
    (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (by linear_combination heq))
  exact ⟨sq p ▸ mul_dvd_mul_left p c, sq p ▸ mul_dvd_mul_left p d⟩

private lemma sol_base (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) (heq : x ^ 3 + y ^ 3 = 6080256576) :
    (x = 228 ∧ y = 1824) ∨ (x = 1026 ∧ y = 1710) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have h1 := pow_add_pow_le x.zero_le (x + d).zero_le three_ne_zero
  have h2 := add_pow_le x.zero_le (x + d).zero_le 3
  have h3 := Odd.nat_add_dvd_pow_add_pow x (x + d) (by decide : Odd 3)
  have h4 : (x + (x + d)) * ((x + (x + d)) ^ 2 + 3 * d ^ 2) = 4 * (x ^ 3 + (x + d) ^ 3) := by ring
  rw [heq] at h1 h2 h3 h4
  generalize hs : x + (x + d) = s at h1 h2 h3 h4
  have hd : d = Nat.sqrt ((4 * 6080256576 / s - s ^ 2) / 3) := by
    rw [← h4, Nat.mul_div_cancel_left _ (by omega), Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ three_pos, Nat.sqrt_eq']
  obtain ⟨_, _, h, w, e⟩ := dvd_mul.1 (show s ∣ 2 ^ 6 * 3 ^ 6 * 19 ^ 4 from h3)
  obtain ⟨_, _, u, v, rfl⟩ := dvd_mul.1 h
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 u
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 v
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 19)).1 w
  have := (by set_option synthInstance.maxSize 999 in decide :
      ∀ a ≤ 6, ∀ b ≤ 6, ∀ c ≤ 4, 6080256576 ≤ (2 ^ a * 3 ^ b * 19 ^ c) ^ 3 →
        (2 ^ a * 3 ^ b * 19 ^ c) ^ 3 ≤ 4 * 6080256576 →
        2 ^ a * 3 ^ b * 19 ^ c ∈ [1944, 2052, 2166, 2592, 2736, 2888]) a ha b hb c hc (e ▸ h1) (e ▸ h2)
  rw [← e] at this
  fin_cases this <;> norm_num at hd <;> subst hd <;> omega

end OMA.S_oeis_a145552_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a145552.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, h, hp, h3⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 4 * 6080256576) three_ne_zero
    (by norm_num : Nat.Coprime 2 3)
  have h6 : p ≤ p ^ 6 := Nat.le_self_pow (by norm_num) p
  have h2 : 0 < p ^ 2 := pow_pos hp.pos 2
  refine ⟨p ^ 6 * 6080256576, ⟨⟨p ^ 3 * 77976, by ring⟩,
    Finset.card_eq_two.2 ⟨(p ^ 2 * 228, p ^ 2 * 1824), (p ^ 2 * 1026, p ^ 2 * 1710),
      by simp [hp.ne_zero], ?_⟩⟩, by omega⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hx, -⟩, -⟩, hxy, heq⟩
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := OMA.S_oeis_a145552_proof.prime_sq_dvd hp h3 (by omega) hx heq
    simpa [hp.ne_zero] using OMA.S_oeis_a145552_proof.sol_base a b (Nat.pos_of_mul_pos_left hx)
      (Nat.le_of_mul_le_mul_left hxy h2)
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 6) (by linear_combination heq))
  · intro h
    have heq : x ^ 3 + y ^ 3 = p ^ 6 * 6080256576 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have : 0 < x ∧ x ≤ y := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have := Nat.le_self_pow three_ne_zero x
    have := Nat.le_self_pow three_ne_zero y
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, heq⟩
