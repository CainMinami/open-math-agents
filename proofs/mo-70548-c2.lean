import OMAStatements.S_mo_70548_c2
-- Problem: mo-70548-c2
-- Upstream: open-math-agents statements/mo-70548-c2.lean (declaration OMA.S_mo_70548_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
(1) `Nat.prod_fermatNumber`. (2) induction with `x²-1=(x-1)(x+1)`. (3) `Nat.coprime_fermatNumber_fermatNumber`. (4) gcd with a product of pairwise coprime factors splits (`Nat.Coprime.gcd_mul`). (5) `x-1 ∣ x²-1` for both arguments. (6) `2^(2^n)-1` is odd and `3^(2^n)-1 ≢ 0 mod 3`. (7) a prime `p ∣ a n` divides some `F_k`, `k<n`; then `2` has order `2^(k+1)` mod `p` (`orderOf_eq_prime_pow`), which divides `p-1` (`ZMod.orderOf_dvd_card_sub_one`); and `p` odd divides `∏(3^(2^j)+1)`. (8) for a Fermat prime `p = F_k`, `k ≥ 1`: `p ≡ 1 mod 4` and `p ≡ 2 mod 3`, so by quadratic reciprocity (`ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`) 3 is a non-residue; Euler`s criterion gives `3^((p-1)/2) = -1`, so `ord_p 3 = 2^(2^k)`; hence `p ∣ 3^(2^n)-1 ↔ 2^k ≤ n`, and `p ∣ 2^(2^n)-1 ↔ k < n` by coprimality. (9) `2^(2^20)` and `3^(2^20)` are `1` modulo the product, checked by 20 modular squarings (`decide` on a squaring recursion), then `a 20 ∣ a n`. (10) `norm_num`.
-/

namespace OMA.P705
open OMA.S_mo_70548_c2 Finset

lemma fermat_eq (k : ℕ) : fermat k = Nat.fermatNumber k := rfl

lemma sq_sub_one (x : ℕ) (hx : 1 ≤ x) : x ^ 2 - 1 = (x - 1) * (x + 1) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  have : (1 + y) ^ 2 = y * (1 + y + 1) + 1 := by ring
  rw [this, Nat.add_sub_cancel]

lemma p1 (n : ℕ) : 2 ^ (2 ^ n) - 1 = ∏ k ∈ range n, fermat k := by
  simp only [fermat_eq]
  rw [Nat.prod_fermatNumber, Nat.fermatNumber]
  omega

lemma p2 (n : ℕ) : 3 ^ (2 ^ n) - 1 = 2 * ∏ k ∈ range n, (3 ^ (2 ^ k) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, pow_succ, pow_mul,
      sq_sub_one _ (Nat.one_le_pow _ _ (by norm_num))]

lemma p3 (i j : ℕ) (h : i ≠ j) : Nat.Coprime (fermat i) (fermat j) :=
  Nat.coprime_fermatNumber_fermatNumber h

lemma gcd_prod (m n : ℕ) :
    Nat.gcd (∏ k ∈ range n, fermat k) m = ∏ k ∈ range n, Nat.gcd (fermat k) m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← ih, Nat.gcd_comm, Nat.Coprime.gcd_mul,
      Nat.gcd_comm, Nat.gcd_comm m]
    exact Nat.coprime_prod_left_iff.2 fun k hk => p3 k n (by simp at hk; omega)

lemma p4 (n : ℕ) : a n = ∏ k ∈ range n, Nat.gcd (fermat k) (3 ^ (2 ^ n) - 1) := by
  rw [a, p1, gcd_prod]

lemma dvd2 (b n : ℕ) : b ^ (2 ^ n) - 1 ∣ b ^ (2 ^ (n + 1)) - 1 := by
  have := Nat.sub_dvd_pow_sub_pow (x := b ^ (2 ^ n)) (y := 1) (n := 2)
  rwa [one_pow, ← pow_mul, ← pow_succ] at this

lemma p5 (n : ℕ) : a n ∣ a (n + 1) :=
  Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd2 2 n))
    ((Nat.gcd_dvd_right _ _).trans (dvd2 3 n))

lemma p6 (n : ℕ) : ¬ (2 ∣ a n) ∧ ¬ (3 ∣ a n) := by
  constructor
  · intro h
    have h1 := h.trans (Nat.gcd_dvd_left _ _)
    have h2 : 2 ∣ 2 ^ (2 ^ n) := dvd_pow_self 2 (by positivity)
    have h3 : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow
    omega
  · intro h
    have h1 := h.trans (Nat.gcd_dvd_right _ _)
    have h2 : 3 ∣ 3 ^ (2 ^ n) := dvd_pow_self 3 (by positivity)
    have h3 : 1 ≤ 3 ^ (2 ^ n) := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma natCast_pow_sub_one {p b m : ℕ} (hb : 1 ≤ b) :
    p ∣ b ^ m - 1 ↔ ((b : ZMod p)) ^ m = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hb), sub_eq_zero]
  push_cast; rfl

lemma p7 (n p : ℕ) (hp : p.Prime) (hd : p ∣ a n) :
    (∃ k < n, p ∣ fermat k ∧ 2 ^ (k + 1) ∣ p - 1) ∧
      (∃ j < n, p ∣ 3 ^ (2 ^ j) + 1) := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; exact (p6 n).1 hd
  constructor
  · have h1 := hd.trans (Nat.gcd_dvd_left _ _)
    rw [p1, Prime.dvd_finsetProd_iff hp.prime] at h1
    obtain ⟨k, hk, hpk⟩ := h1
    refine ⟨k, by simpa using hk, hpk, ?_⟩
    have hF : ((2 : ℕ) : ZMod p) ^ (2 ^ k) = -1 := by
      rw [← ZMod.natCast_eq_zero_iff, fermat] at hpk
      push_cast at hpk ⊢
      exact eq_neg_of_add_eq_zero_left hpk
    have hne : (-1 : ZMod p) ≠ 1 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_ofNat]
        calc (2 : ZMod p) = 1 - (-1) := by ring
          _ = 0 := by rw [h, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    have hord : orderOf ((2 : ℕ) : ZMod p) = 2 ^ (k + 1) := by
      apply orderOf_eq_prime_pow
      · rw [hF]; exact hne
      · rw [pow_succ, pow_mul, hF]; norm_num
    rw [← hord]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h0
    rw [h0, zero_pow (by positivity)] at hF
    exact one_ne_zero (neg_eq_zero.1 hF.symm)
  · have h1 := hd.trans (Nat.gcd_dvd_right _ _)
    rw [p2] at h1
    have h2 : p ∣ ∏ k ∈ range n, (3 ^ (2 ^ k) + 1) := by
      rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
      · exact h
    rw [Prime.dvd_finsetProd_iff hp.prime] at h2
    obtain ⟨j, hj, h⟩ := h2
    exact ⟨j, by simpa using hj, h⟩

lemma p8 (k : ℕ) (hk : 1 ≤ k) (hpr : (fermat k).Prime) (n : ℕ) :
    fermat k ∣ a n ↔ 2 ^ k ≤ n := by
  set p := fermat k with hpdef
  have := Fact.mk hpr
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h4 : 4 ∣ 2 ^ (2 ^ k) := by
    have := pow_dvd_pow 2 h2k; norm_num at this; exact this
  have hp5 : 5 ≤ p := by
    have : 4 ≤ 2 ^ (2 ^ k) := Nat.le_of_dvd (by positivity) h4
    rw [hpdef, fermat]; omega
  have hA : p ∣ 2 ^ (2 ^ n) - 1 ↔ k < n := by
    rw [p1]
    constructor
    · intro h
      by_contra hkn
      have hc : Nat.Coprime p (∏ j ∈ range n, fermat j) :=
        Nat.coprime_prod_right_iff.2 fun j hj => p3 k j (by simp at hj; omega)
      have := Nat.Coprime.eq_one_of_dvd hc h
      omega
    · intro h
      exact dvd_prod_of_mem _ (by simpa using h)
  have hmod4 : p % 4 = 1 := by rw [hpdef, fermat]; omega
  have hmod3 : p % 3 = 2 := by
    rw [hpdef, fermat]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = 2 * m := ⟨2 ^ (k - 1), by
      rw [← pow_succ']; congr 1; omega⟩
    rw [hm, pow_mul]
    norm_num [Nat.add_mod, Nat.pow_mod]
  have hns : ¬ IsSquare (((3 : ℕ) : ZMod p)) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hmod4 (by norm_num), ← ZMod.natCast_mod,
      hmod3]
    decide
  have h30 : ((3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hhalf : p / 2 = 2 ^ (2 ^ k - 1) := by
    have : 2 ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpdef, fermat, this]; omega
  have hneg : ((3 : ℕ) : ZMod p) ^ (2 ^ (2 ^ k - 1)) = -1 := by
    rw [← hhalf]
    rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) h30 with h | h
    · exact absurd ((ZMod.euler_criterion p h30).2 h) hns
    · exact h
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat]
      calc (2 : ZMod p) = 1 - (-1) := by ring
        _ = 0 := by rw [h, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hord : orderOf ((3 : ℕ) : ZMod p) = 2 ^ (2 ^ k) := by
    have e : 2 ^ k = 2 ^ k - 1 + 1 := by omega
    rw [e]
    apply orderOf_eq_prime_pow
    · rw [hneg]; exact hne
    · rw [pow_succ, pow_mul, hneg]; norm_num
  have hB : p ∣ 3 ^ (2 ^ n) - 1 ↔ 2 ^ k ≤ n := by
    rw [natCast_pow_sub_one (by norm_num), ← orderOf_dvd_iff_pow_eq_one, hord,
      Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  rw [a, Nat.dvd_gcd_iff, hA, hB]
  have := Nat.lt_two_pow_self (n := k)
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

def sqm (b M : ℕ) : ℕ → ℕ
  | 0 => b % M
  | i + 1 => (sqm b M i) ^ 2 % M

lemma sqm_eq (b M i : ℕ) : b ^ (2 ^ i) % M = sqm b M i := by
  induction i with
  | zero => simp [sqm]
  | succ i ih => rw [sqm, ← ih, pow_succ, pow_mul, Nat.pow_mod]

lemma dvd_of_mod (x M : ℕ) (h : x % M = 1) : M ∣ x - 1 := by
  have := Nat.dvd_sub_mod (n := M) x
  rwa [h] at this

lemma a_dvd_of (n M : ℕ) (h2 : 2 ^ (2 ^ n) % M = 1) (h3 : 3 ^ (2 ^ n) % M = 1) :
    M ∣ a n :=
  Nat.dvd_gcd (dvd_of_mod _ _ h2) (dvd_of_mod _ _ h3)

lemma p9 (n : ℕ) (hn : 20 ≤ n) : 5 * 17 * 257 * 65537 * 13631489 ∣ a n := by
  have h2 : sqm 2 (5 * 17 * 257 * 65537 * 13631489) 20 = 1 := by decide
  have h3 : sqm 3 (5 * 17 * 257 * 65537 * 13631489) 20 = 1 := by decide
  have h20 : 5 * 17 * 257 * 65537 * 13631489 ∣ a 20 :=
    a_dvd_of 20 _ (sqm_eq 2 _ 20 ▸ h2) (sqm_eq 3 _ 20 ▸ h3)
  induction n, hn using Nat.le_induction with
  | base => exact h20
  | succ m _ ih => exact ih.trans (p5 m)

lemma p10 : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 85 := by
  norm_num [a]

theorem sol_aux :
    (∀ n : ℕ, 2 ^ (2 ^ n) - 1 = ∏ k ∈ Finset.range n, fermat k) ∧
    (∀ n : ℕ, 3 ^ (2 ^ n) - 1 = 2 * ∏ k ∈ Finset.range n, (3 ^ (2 ^ k) + 1)) ∧
    (∀ i j : ℕ, i ≠ j → Nat.Coprime (fermat i) (fermat j)) ∧
    (∀ n : ℕ, a n = ∏ k ∈ Finset.range n, Nat.gcd (fermat k) (3 ^ (2 ^ n) - 1)) ∧
    (∀ n : ℕ, a n ∣ a (n + 1)) ∧
    (∀ n : ℕ, ¬ (2 ∣ a n) ∧ ¬ (3 ∣ a n)) ∧
    (∀ n p : ℕ, p.Prime → p ∣ a n →
      (∃ k < n, p ∣ fermat k ∧ 2 ^ (k + 1) ∣ p - 1) ∧
      (∃ j < n, p ∣ 3 ^ (2 ^ j) + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (fermat k).Prime → ∀ n : ℕ, fermat k ∣ a n ↔ 2 ^ k ≤ n) ∧
    (∀ n : ℕ, 20 ≤ n → 5 * 17 * 257 * 65537 * 13631489 ∣ a n) ∧
    (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 85) :=
  ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩

end OMA.P705

theorem OMA.solution : type_of% @OMA.S_mo_70548_c2.main := OMA.P705.sol_aux

