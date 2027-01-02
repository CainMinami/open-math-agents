import OMAReductions.R_oeis_a261281_R1

/-!
# A261281, H2: the weight lost outside S is small

If `W (a t) ≠ 0` but `a t ∉ S`, then one of `p^2 - 2` (with `p = prime (a t)` or
`p = prime (prime (a t))`) is a prime power that is not prime. Since `p^2 - 2` is
never a square, it is `q^k` with `k ≥ 3`. Such values below `2^(2e)` are counted by
pairs `(q, k)` with `q < 2^r` (when `2e ≤ 3r`) and `k < 2e`.

The sizes come from a Chebyshev-type bound `2^x ≤ (x+1) x^π(x)`, which gives
`prime m ≤ 2^e` whenever `e m + 1 < 2^e`. On the scale `T = 2^(8c)` the count is
at most `2^(24c) ≤ T^3` once `c ≥ 3a + 43`.
-/

namespace A261281Loss

open OMA.S_oeis_a261281 Finset

theorem cube_of_primePow {x : ℕ} (hx : 2 ≤ x) (hp : IsPrimePow (x ^ 2 - 2))
    (hn : ¬ (x ^ 2 - 2).Prime) : ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ x ^ 2 - 2 = q ^ k := by
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff _).mp hp
  refine ⟨q, k, hq, ?_, he.symm⟩
  by_contra hlt
  interval_cases k
  · rw [pow_one] at he
    exact hn (he ▸ hq)
  · have h4 : 4 ≤ x ^ 2 := by nlinarith
    have h2 : q ^ 2 + 2 = x ^ 2 := by rw [he]; omega
    have hq2 := hq.two_le
    have hqx : q + 1 ≤ x := by
      by_contra hc
      have hxq : x ≤ q := by omega
      have := Nat.mul_le_mul hxq hxq
      nlinarith
    have := Nat.mul_le_mul hqx hqx
    nlinarith

theorem prime_two_le (m : ℕ) : 2 ≤ prime m := (Nat.prime_nth_prime _).two_le

theorem prime_mono {m n : ℕ} (h : m ≤ n) : prime m ≤ prime n :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

theorem prime_inj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : prime m = prime n) : m = n := by
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

theorem sq_sub_two_inj {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (h : x ^ 2 - 2 = y ^ 2 - 2) :
    x = y := by
  have hx4 : 4 ≤ x ^ 2 := by nlinarith
  have hy4 : 4 ≤ y ^ 2 := by nlinarith
  have hxy : x ^ 2 = y ^ 2 := by omega
  exact Nat.pow_left_injective (by norm_num) hxy

open scoped Classical in
theorem term_le {j : ℕ} (hj : 0 < j) :
    (if j ∈ S then (0 : ℝ) else min (1 : ℝ)
      |ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) *
        ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2)|) ≤
    (if (∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime j ^ 2 - 2 = q ^ k) then (1 : ℝ) else 0) +
    (if (∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (prime j) ^ 2 - 2 = q ^ k) then (1 : ℝ) else 0) := by
  have hA2 := prime_two_le j
  have hB2 := prime_two_le (prime j)
  have hm := min_le_left (1 : ℝ) |ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) *
      ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2)|
  by_cases h1 : j ∈ S
  · rw [if_pos h1]
    split_ifs <;> norm_num
  rw [if_neg h1]
  by_cases h2 : ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime j ^ 2 - 2 = q ^ k
  · rw [if_pos h2]
    split_ifs <;> linarith
  by_cases h3 : ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (prime j) ^ 2 - 2 = q ^ k
  · rw [if_pos h3]
    split_ifs <;> linarith
  rw [if_neg h2, if_neg h3]
  · have hS : ¬ ((prime j ^ 2 - 2).Prime ∧ (prime (prime j) ^ 2 - 2).Prime) := by
      intro h
      apply h1
      simp only [S, Set.mem_setOf_eq]
      exact ⟨hj, h.1, h.2⟩
    have key : ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) *
        ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2) = 0 := by
      by_cases hAp : (prime j ^ 2 - 2).Prime
      · have hBp : ¬ (prime (prime j) ^ 2 - 2).Prime := fun h => hS ⟨hAp, h⟩
        have : ArithmeticFunction.vonMangoldt (prime (prime j) ^ 2 - 2) = 0 := by
          by_contra hne
          exact h3 (cube_of_primePow hB2 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne) hBp)
        rw [this, mul_zero]
      · have : ArithmeticFunction.vonMangoldt (prime j ^ 2 - 2) = 0 := by
          by_contra hne
          exact h2 (cube_of_primePow hA2 (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne) hAp)
        rw [this, zero_mul]
    rw [key]
    simp

open scoped Classical in
/-- The loss sum of H2 on `Icc 1 N`. -/
noncomputable def loss (a N : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 N, if a * t ∈ S then (0 : ℝ) else min (1 : ℝ)
    |ArithmeticFunction.vonMangoldt (prime (a * t) ^ 2 - 2) *
      ArithmeticFunction.vonMangoldt (prime (prime (a * t)) ^ 2 - 2)|

open scoped Classical in
theorem loss_le (a N : ℕ) (ha : 0 < a) :
    loss a N ≤
      (((Icc 1 N).filter fun t =>
          ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (a * t) ^ 2 - 2 = q ^ k).card : ℝ) +
      (((Icc 1 N).filter fun t =>
          ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (prime (a * t)) ^ 2 - 2 = q ^ k).card : ℝ) := by
  unfold loss
  calc _ ≤ ∑ t ∈ Icc 1 N,
        ((if (∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (a * t) ^ 2 - 2 = q ^ k) then (1 : ℝ) else 0) +
        (if (∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (prime (a * t)) ^ 2 - 2 = q ^ k)
          then (1 : ℝ) else 0)) := by
        apply sum_le_sum
        intro t ht
        have h1 := (mem_Icc.mp ht).1
        exact term_le (Nat.mul_pos ha (by omega))
    _ = _ := by rw [sum_add_distrib, sum_boole, sum_boole]

open scoped Classical in
theorem loss_mono (a : ℕ) {N N' : ℕ} (h : N ≤ N') : loss a N ≤ loss a N' := by
  unfold loss
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
  intro t _ _
  split_ifs
  · exact le_rfl
  · exact le_min zero_le_one (abs_nonneg _)

theorem card_le_of_pow {s : Finset ℕ} (V : ℕ → ℕ) (hV : Set.InjOn V s) (e r : ℕ)
    (her : 2 * e ≤ 3 * r) (hlt : ∀ t ∈ s, V t < 2 ^ (2 * e))
    (hpow : ∀ t ∈ s, ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ V t = q ^ k) :
    s.card ≤ 2 ^ r * (2 * e) := by
  choose! Q K hQ hK hE using hpow
  have hmaps : ∀ t ∈ s, (Q t, K t) ∈ range (2 ^ r) ×ˢ range (2 * e) := by
    intro t ht
    have h1 := hlt t ht
    rw [hE t ht] at h1
    have hq2 := (hQ t ht).two_le
    simp only [mem_product, mem_range]
    constructor
    · by_contra hge
      push_neg at hge
      have : 2 ^ (2 * e) ≤ Q t ^ K t := calc
        2 ^ (2 * e) ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by norm_num) her
        _ = (2 ^ r) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ (Q t) ^ 3 := Nat.pow_le_pow_left hge 3
        _ ≤ Q t ^ K t := Nat.pow_le_pow_right (by omega) (hK t ht)
      omega
    · by_contra hge
      push_neg at hge
      have : 2 ^ (2 * e) ≤ Q t ^ K t := calc
        2 ^ (2 * e) ≤ 2 ^ (K t) := Nat.pow_le_pow_right (by norm_num) hge
        _ ≤ Q t ^ K t := Nat.pow_le_pow_left hq2 _
      omega
  have hinj : Set.InjOn (fun t => (Q t, K t)) s := by
    intro u hu v hv huv
    simp only [Prod.mk.injEq] at huv
    apply hV hu hv
    rw [hE u hu, hE v hv, huv.1, huv.2]
  calc s.card ≤ (range (2 ^ r) ×ˢ range (2 * e)).card :=
        card_le_card_of_injOn _ (fun t ht => hmaps t ht) hinj
    _ = 2 ^ r * (2 * e) := by rw [card_product, card_range, card_range]

theorem lcmUpto_le (x : ℕ) (hx : x ≠ 0) : Nat.lcmUpto x ≤ x ^ Nat.primeCounting x := by
  rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p hx

theorem prime_le_two_pow (m e : ℕ) (hm : 1 ≤ m) (he : e * m + 1 < 2 ^ e) :
    prime m ≤ 2 ^ e := by
  have hx : (2 ^ e : ℕ) ≠ 0 := by positivity
  have hcount : m ≤ Nat.primeCounting (2 ^ e) := by
    by_contra hlt
    push_neg at hlt
    have h1 := Chebyshev.two_pow_le_mul_lcmUpto (2 ^ e)
    have h2 := lcmUpto_le (2 ^ e) hx
    have h3 : (2 ^ e) ^ (Nat.primeCounting (2 ^ e)) ≤ (2 ^ e) ^ (m - 1) :=
      Nat.pow_le_pow_right (by positivity) (by omega)
    have h4 : (2 ^ e + 1) * (2 ^ e) ^ (m - 1) ≤ 2 ^ (e * m + 1) := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      calc (2 ^ e + 1) * (2 ^ e) ^ (m' + 1 - 1) ≤ 2 ^ (e + 1) * 2 ^ (e * m') := by
            apply Nat.mul_le_mul
            · rw [pow_succ]
              have := Nat.one_le_two_pow (n := e)
              omega
            · rw [Nat.add_sub_cancel, ← pow_mul]
        _ = 2 ^ (e * (m' + 1) + 1) := by
            rw [← pow_add]
            congr 1
            ring
    have h5 : 2 ^ (e * m + 1) < 2 ^ (2 ^ e) := Nat.pow_lt_pow_right (by norm_num) he
    have h6 : 2 ^ (2 ^ e) ≤ 2 ^ (e * m + 1) :=
      h1.trans ((Nat.mul_le_mul_left _ (h2.trans h3)).trans h4)
    omega
  have hc : m - 1 < Nat.count Nat.Prime (2 ^ e + 1) := by
    have : Nat.primeCounting (2 ^ e) = Nat.count Nat.Prime (2 ^ e + 1) := rfl
    omega
  have := Nat.nth_lt_of_lt_count hc
  unfold prime
  omega

theorem step (A s e : ℕ) (h : e + 2 ≤ 2 ^ s) : e * 2 ^ A + 1 < 2 ^ (A + s) := by
  have hA : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have h' := Nat.mul_le_mul_right (2 ^ A) h
  rw [pow_add]
  nlinarith

theorem final_arith (a c : ℕ) (hc : 3 * a + 43 ≤ c) :
    2 ^ (23 * c + 2 * a + 30) * (2 * (34 * c + 3 * a + 44)) +
      2 ^ (23 * c + 2 * a + 30) * (2 * (34 * c + 3 * a + 44)) ≤ 2 ^ (24 * c) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hc
  have hsplit : 2 ^ (24 * (3 * a + 43 + v)) =
      2 ^ (23 * (3 * a + 43 + v) + 2 * a + 30) * (2 ^ a * 2 ^ v * 8192) := by
    rw [show 2 ^ a * 2 ^ v * 8192 = 2 ^ (a + 13 + v) by ring, ← pow_add]
    congr 1
    ring
  rw [hsplit]
  have ha1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hv1 : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
  have hprod := Nat.mul_le_mul ha1 hv1
  have key : 4 * (34 * (3 * a + 43 + v) + 3 * a + 44) ≤ 2 ^ a * 2 ^ v * 8192 := by
    nlinarith
  have := Nat.mul_le_mul_left (2 ^ (23 * (3 * a + 43 + v) + 2 * a + 30)) key
  linarith

open scoped Classical in
theorem bound (a c : ℕ) (ha : 0 < a) (hc : 3 * a + 43 ≤ c) :
    loss a (2 ^ (32 * c + 32)) ≤ ((2 ^ (24 * c) : ℕ) : ℝ) := by
  set N := 2 ^ (32 * c + 32) with hN
  set A := a + 32 * c + 32 with hAdef
  set s := c + a + 6 with hs
  set e1 := A + s with he1
  set e2 := e1 + s with he2
  set r := 23 * c + 2 * a + 30 with hr
  have hc1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have ha1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hsbig : e2 + 2 ≤ 2 ^ s := by
    rw [hs, pow_add, pow_add]
    have := Nat.mul_le_mul hc1 ha1
    simp only [he2, he1, hAdef, hs]
    nlinarith
  have hJ : ∀ t ∈ Icc 1 N, 1 ≤ a * t ∧ a * t ≤ 2 ^ A := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_Icc.mp ht
    refine ⟨Nat.mul_pos ha (by omega), ?_⟩
    rw [hAdef, add_assoc, pow_add]
    exact Nat.mul_le_mul (by omega) h2
  have hP1 : prime (2 ^ A) ≤ 2 ^ e1 :=
    prime_le_two_pow _ _ Nat.one_le_two_pow (step A s e1 (by omega))
  have hP2 : prime (2 ^ e1) ≤ 2 ^ e2 :=
    prime_le_two_pow _ _ Nat.one_le_two_pow (step e1 s e2 hsbig)
  have he12 : 2 ^ e1 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX1 : ∀ t ∈ Icc 1 N, prime (a * t) ≤ 2 ^ e2 := fun t ht =>
    ((prime_mono (hJ t ht).2).trans hP1).trans he12
  have hX2 : ∀ t ∈ Icc 1 N, prime (prime (a * t)) ≤ 2 ^ e2 := fun t ht =>
    (prime_mono ((prime_mono (hJ t ht).2).trans hP1)).trans hP2
  have hsq : ∀ x : ℕ, 2 ≤ x → x ≤ 2 ^ e2 → x ^ 2 - 2 < 2 ^ (2 * e2) := by
    intro x hx hxe
    have h1 : x ^ 2 ≤ (2 ^ e2) ^ 2 := Nat.pow_le_pow_left hxe 2
    rw [← pow_mul, mul_comm] at h1
    have : 4 ≤ x ^ 2 := by nlinarith
    omega
  have her : 2 * e2 ≤ 3 * r := by omega
  have cA := card_le_of_pow (s := (Icc 1 N).filter fun t =>
      ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (a * t) ^ 2 - 2 = q ^ k)
    (fun t => prime (a * t) ^ 2 - 2)
    (by
      intro u hu v hv huv
      have hu' := (mem_filter.mp hu).1
      have hv' := (mem_filter.mp hv).1
      have h1 := sq_sub_two_inj (prime_two_le _) (prime_two_le _) huv
      have h2 := prime_inj (hJ u hu').1 (hJ v hv').1 h1
      exact Nat.eq_of_mul_eq_mul_left ha h2)
    e2 r her
    (fun t ht => hsq _ (prime_two_le _) (hX1 t (mem_filter.mp ht).1))
    (fun t ht => (mem_filter.mp ht).2)
  have cB := card_le_of_pow (s := (Icc 1 N).filter fun t =>
      ∃ q k : ℕ, q.Prime ∧ 3 ≤ k ∧ prime (prime (a * t)) ^ 2 - 2 = q ^ k)
    (fun t => prime (prime (a * t)) ^ 2 - 2)
    (by
      intro u hu v hv huv
      have hu' := (mem_filter.mp hu).1
      have hv' := (mem_filter.mp hv).1
      have h1 := sq_sub_two_inj (prime_two_le _) (prime_two_le _) huv
      have h2 := prime_inj (by have := prime_two_le (a * u); omega)
        (by have := prime_two_le (a * v); omega) h1
      have h3 := prime_inj (hJ u hu').1 (hJ v hv').1 h2
      exact Nat.eq_of_mul_eq_mul_left ha h3)
    e2 r her
    (fun t ht => hsq _ (prime_two_le _) (hX2 t (mem_filter.mp ht).1))
    (fun t ht => (mem_filter.mp ht).2)
  have hfin : 2 ^ r * (2 * e2) + 2 ^ r * (2 * e2) ≤ 2 ^ (24 * c) := by
    have h := final_arith a c hc
    have hE : e2 = 34 * c + 3 * a + 44 := by omega
    rw [hE]
    exact h
  calc loss a N ≤ _ := loss_le a N ha
    _ ≤ ((2 ^ r * (2 * e2) + 2 ^ r * (2 * e2) : ℕ) : ℝ) := by
        push_cast
        exact add_le_add (by exact_mod_cast cA) (by exact_mod_cast cB)
    _ ≤ _ := by exact_mod_cast hfin

theorem core (a : ℕ) (ha : 0 < a) :
    ∃ B : ℕ, ∀ T : ℕ, B ≤ T → loss a (T ^ 4) ≤ (T : ℝ) ^ 3 := by
  refine ⟨2 ^ (8 * (3 * a + 43)), fun T hT => ?_⟩
  have hT0 : T ≠ 0 := by
    have : 1 ≤ 2 ^ (8 * (3 * a + 43)) := Nat.one_le_two_pow
    omega
  have hl : 8 * (3 * a + 43) ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) hT
  set c := Nat.log 2 T / 8 with hcdef
  have hc : 3 * a + 43 ≤ c := by omega
  have hlo : 2 ^ (8 * c) ≤ T :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hT0)
  have hhi : T ≤ 2 ^ (8 * c + 8) :=
    (Nat.lt_pow_succ_log_self (by norm_num) T).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : T ^ 4 ≤ 2 ^ (32 * c + 32) := by
    calc T ^ 4 ≤ (2 ^ (8 * c + 8)) ^ 4 := Nat.pow_le_pow_left hhi 4
      _ = 2 ^ (32 * c + 32) := by rw [← pow_mul]; congr 1; ring
  have h3 : 2 ^ (24 * c) ≤ T ^ 3 := by
    calc 2 ^ (24 * c) = (2 ^ (8 * c)) ^ 3 := by rw [← pow_mul]; congr 1; ring
      _ ≤ T ^ 3 := Nat.pow_le_pow_left hlo 3
  calc loss a (T ^ 4) ≤ loss a (2 ^ (32 * c + 32)) := loss_mono a h4
    _ ≤ ((2 ^ (24 * c) : ℕ) : ℝ) := bound a c ha hc
    _ ≤ (T : ℝ) ^ 3 := by exact_mod_cast h3

end A261281Loss

theorem OMA.solution : OMA.R_oeis_a261281_R1.H2 := by
  intro a ha
  obtain ⟨B, hB⟩ := A261281Loss.core a ha
  exact ⟨B, fun T hT => hB T hT⟩
