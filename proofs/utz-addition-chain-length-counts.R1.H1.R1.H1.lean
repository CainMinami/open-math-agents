import OMAReductions.R_utz_addition_chain_length_counts_R1_H1_R1

-- Step utz-addition-chain-length-counts.R1.H1.R1.H1: hypothesis H1 of reduction utz-addition-chain-length-counts.R1.H1.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ r x : ℕ, 5 ≤ r → 2^r < 2*x+1 → 2*x+1 < 2^(r+1) →     additionChainLength (2*x+1) ≤ r+2 → (Nat.digits 2 (2*x+1)).sum ≤ 4

open OMA.S_utz_addition_chain_length_counts
open OMA.R_utz_addition_chain_length_counts_R1.Utz

namespace OMA.UtzH1Proof

lemma pow2_shift {a b k : ℕ} (h : a = b + k) : 2 ^ a = 2 ^ k * 2 ^ b := by
  rw [h, pow_add, mul_comm]

/-- Binary digit sum (popcount). -/
def nu (x : ℕ) : ℕ := (Nat.digits 2 x).sum

lemma nu_zero : nu 0 = 0 := by simp [nu]

lemma nu_one : nu 1 = 1 := by decide

lemma nu_eq_mod_add_div (n : ℕ) : nu n = n % 2 + nu (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [nu]
  · unfold nu
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn), List.sum_cons]

lemma nu_two_mul (x : ℕ) : nu (2 * x) = nu x := by
  rw [nu_eq_mod_add_div]
  simp

lemma nu_two_mul_add_one (x : ℕ) : nu (2 * x + 1) = 1 + nu x := by
  rw [nu_eq_mod_add_div]
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [h1, h2]

lemma nu_mul_pow_two (x k : ℕ) : nu (x * 2 ^ k) = nu x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (x * 2 ^ k) 2, nu_two_mul, ih]

lemma nu_pow_two (k : ℕ) : nu (2 ^ k) = 1 := by
  simpa [nu_one] using nu_mul_pow_two 1 k

lemma nu_add_pow_two_mul (q x k : ℕ) (hx : x < 2 ^ k) :
    nu (q * 2 ^ k + x) = nu q + nu x := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp [nu_zero]
  | succ k ih =>
    have hx' : x / 2 < 2 ^ k := by
      rw [pow_succ] at hx; omega
    rw [nu_eq_mod_add_div (q * 2 ^ (k + 1) + x), nu_eq_mod_add_div x]
    have h2q : q * 2 ^ (k + 1) + x = 2 * (q * 2 ^ k) + x := by rw [pow_succ]; ring
    have hmod : (q * 2 ^ (k + 1) + x) % 2 = x % 2 := by rw [h2q]; omega
    have hdiv : (q * 2 ^ (k + 1) + x) / 2 = q * 2 ^ k + x / 2 := by rw [h2q]; omega
    rw [hmod, hdiv, ih (x / 2) hx']
    omega

lemma nu_pow_two_sub_one (d : ℕ) : nu (2 ^ d - 1) = d := by
  induction d with
  | zero => simp [nu_zero]
  | succ d ih =>
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have heq : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
      rw [pow_succ]; omega
    rw [heq, nu_two_mul_add_one, ih]
    omega

lemma nu_succ_le (z : ℕ) : nu (z + 1) ≤ nu z + 1 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rw [nu_eq_mod_add_div (z + 1), nu_eq_mod_add_div z]
    by_cases hz : z % 2 = 0
    · have h1 : (z + 1) % 2 = 1 := by omega
      have h2 : (z + 1) / 2 = z / 2 := by omega
      rw [h1, h2]; omega
    · have h1 : (z + 1) % 2 = 0 := by omega
      have h2 : (z + 1) / 2 = z / 2 + 1 := by omega
      have hlt : z / 2 < z := by omega
      have hih := ih (z / 2) hlt
      rw [h1, h2]; omega

lemma nu_add_le (x y : ℕ) : nu (x + y) ≤ nu x + nu y := by
  suffices ∀ s x y, x + y = s → nu (x + y) ≤ nu x + nu y from this (x + y) x y rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y hxy
    by_cases h0 : s = 0
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; simp [nu_zero]
    · rw [nu_eq_mod_add_div (x + y), nu_eq_mod_add_div x, nu_eq_mod_add_div y]
      by_cases hboth : x % 2 = 1 ∧ y % 2 = 1
      · have hmod : (x + y) % 2 = 0 := by omega
        have hdiv : (x + y) / 2 = (x / 2 + y / 2) + 1 := by omega
        have hlt : x / 2 + y / 2 < s := by omega
        have hih := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
        have hsc := nu_succ_le (x / 2 + y / 2)
        rw [hmod, hdiv]; omega
      · have hmod : (x + y) % 2 = x % 2 + y % 2 := by omega
        have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
        have hlt : x / 2 + y / 2 < s := by omega
        have hih := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
        rw [hmod, hdiv]; omega

lemma nu_add_carry_one (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hxy : 2 ^ k ≤ x + y) :
    nu (x + y) + 1 ≤ nu x + nu y := by
  induction k generalizing x y with
  | zero =>
    simp at hx hy hxy; omega
  | succ k ih =>
    rw [pow_succ] at hx hy hxy
    rw [nu_eq_mod_add_div (x + y), nu_eq_mod_add_div x, nu_eq_mod_add_div y]
    by_cases hboth : x % 2 = 1 ∧ y % 2 = 1
    · have hmod : (x + y) % 2 = 0 := by omega
      have hdiv : (x + y) / 2 = (x / 2 + y / 2) + 1 := by omega
      have hsc := nu_succ_le (x / 2 + y / 2)
      have hle := nu_add_le (x / 2) (y / 2)
      rw [hmod, hdiv]; omega
    · have hmod : (x + y) % 2 = x % 2 + y % 2 := by omega
      have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
      have hih := ih (x / 2) (y / 2) (by omega) (by omega) (by omega)
      rw [hmod, hdiv]; omega

lemma nu_add_pow_same_log (L x : ℕ) (hx1 : 2 ^ L ≤ x) (hx2 : x < 2 ^ (L + 1)) :
    nu (x + 2 ^ L) = nu x := by
  set r := x - 2 ^ L
  have hr : r < 2 ^ L := by rw [pow_succ] at hx2; omega
  have hx : x = 1 * 2 ^ L + r := by omega
  have hxl : x + 2 ^ L = 2 * 2 ^ L + r := by omega
  rw [hxl, nu_add_pow_two_mul 2 r L hr, hx, nu_add_pow_two_mul 1 r L hr]
  have h2 : nu 2 = 1 := by decide
  rw [h2, nu_one]

/-- The d-carry lemma: if `2^L ≤ x < 2^(L+1)`, `y < 2^(L+1-d)`, and `x + y ≥ 2^(L+1)`,
then `nu (x + y) + d + 1 ≤ nu x + nu y`. -/
lemma nu_add_d_carry (L d x y : ℕ) (_hx1 : 2 ^ L ≤ x) (hx2 : x < 2 ^ (L + 1))
    (_hd1 : 1 ≤ d) (hd2 : d ≤ L + 1) (hy : y < 2 ^ (L + 1 - d)) (hxy : 2 ^ (L + 1) ≤ x + y) :
    nu (x + y) + d + 1 ≤ nu x + nu y := by
  set k := L + 1 - d
  have hpow : 2 ^ d * 2 ^ k = 2 ^ (L + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  set M := (2 ^ d - 1) * 2 ^ k
  have hM : M + 2 ^ k = 2 ^ (L + 1) := by
    change (2 ^ d - 1) * 2 ^ k + 2 ^ k = 2 ^ (L + 1)
    have h1 : (2 ^ d - 1) * 2 ^ k + 2 ^ k = (2 ^ d - 1 + 1) * 2 ^ k := by ring
    rw [h1, Nat.sub_add_cancel h2d, hpow]
  have hxM : M ≤ x := by omega
  set x' := x - M
  have hx' : x' < 2 ^ k := by omega
  have hx_eq : x = (2 ^ d - 1) * 2 ^ k + x' := by omega
  have hnux : nu x = d + nu x' := by
    rw [hx_eq, nu_add_pow_two_mul (2 ^ d - 1) x' k hx', nu_pow_two_sub_one d]
  have hcarry : nu (x' + y) + 1 ≤ nu x' + nu y :=
    nu_add_carry_one k x' y hx' hy (by omega)
  set z := x' + y - 2 ^ k
  have hz : z < 2 ^ k := by omega
  have hxy_eq : x + y = 2 ^ d * 2 ^ k + z := by omega
  have hxy'_eq : x' + y = 1 * 2 ^ k + z := by omega
  have hnuxy : nu (x + y) = nu (x' + y) := by
    rw [hxy_eq, nu_add_pow_two_mul (2 ^ d) z k hz, nu_pow_two d,
        hxy'_eq, nu_add_pow_two_mul 1 z k hz, nu_one]
  omega

/-! ### Part 2: Chain basics and small-step excess -/

def excess (a : ℕ → ℕ) (i : ℕ) : ℕ := i - Nat.log 2 (a i)

lemma chain_pos {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a) {i : ℕ} (hi : i ≤ m) :
    0 < a i := by
  have h := ha.2.1.monotoneOn (show 0 ∈ Set.Iic m from Nat.zero_le m) hi (Nat.zero_le i)
  rw [ha.1] at h
  omega

lemma chain_mono {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ m) : a i ≤ a j :=
  ha.2.1.monotoneOn (hij.trans hj) hj hij

lemma chain_step_le_two_mul {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ m) : a i ≤ 2 * a (i - 1) := by
  obtain ⟨j, hj, k, hk, hsum⟩ := ha.2.2.2 i hi0 hi
  have hj' : a j ≤ a (i - 1) := chain_mono ha (by omega) (by omega)
  have hk' : a k ≤ a (i - 1) := chain_mono ha (by omega) (by omega)
  omega

lemma log_bounds {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a) {i : ℕ} (hi : i ≤ m) :
    2 ^ Nat.log 2 (a i) ≤ a i ∧ a i < 2 ^ (Nat.log 2 (a i) + 1) := by
  have hpos := chain_pos ha hi
  exact ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos), Nat.lt_pow_succ_log_self (by decide) (a i)⟩

lemma log_step {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ m) :
    Nat.log 2 (a (i - 1)) ≤ Nat.log 2 (a i) ∧ Nat.log 2 (a i) ≤ Nat.log 2 (a (i - 1)) + 1 := by
  have hmono : a (i - 1) ≤ a i := chain_mono ha (by omega) hi
  have hle : Nat.log 2 (a (i - 1)) ≤ Nat.log 2 (a i) := Nat.log_mono_right hmono
  have h2 := chain_step_le_two_mul ha hi0 hi
  have hb := (log_bounds ha (by omega : i - 1 ≤ m)).2
  have hlt : a i < 2 ^ (Nat.log 2 (a (i - 1)) + 2) := by
    rw [pow_succ]; omega
  have hhi : Nat.log 2 (a i) < Nat.log 2 (a (i - 1)) + 2 :=
    (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt (chain_pos ha hi))).mpr hlt
  exact ⟨hle, by omega⟩

lemma log_le_index {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i : ℕ} (hi : i ≤ m) : Nat.log 2 (a i) ≤ i := by
  induction i with
  | zero => rw [ha.1]; simp
  | succ i ih =>
    have hstep := (log_step ha (by omega) hi).2
    have hih := ih (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    omega

lemma excess_zero {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a) : excess a 0 = 0 := by
  simp [excess, ha.1]

lemma excess_step {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i : ℕ} (hi0 : 0 < i) (hi : i ≤ m) :
    (Nat.log 2 (a i) = Nat.log 2 (a (i - 1)) + 1 ∧ excess a i = excess a (i - 1)) ∨
    (Nat.log 2 (a i) = Nat.log 2 (a (i - 1)) ∧ excess a i = excess a (i - 1) + 1) := by
  have h1 := log_step ha hi0 hi
  have h2 := log_le_index ha (by omega : i - 1 ≤ m)
  unfold excess
  omega

lemma excess_mono {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : excess a i ≤ excess a j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; rfl
    · have hih := ih (by omega) (by omega)
      rcases excess_step ha (by omega) hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        (simp only [Nat.add_sub_cancel] at heq; omega)

lemma log_eq_of_excess {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i : ℕ} (hi : i ≤ m) : Nat.log 2 (a i) + excess a i = i := by
  have h := log_le_index ha hi
  unfold excess; omega

/-! ### Part 3: Regime 0 and Exact Regime 1 Classification -/

lemma regime0 {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {i : ℕ} (hi : i ≤ m) (h0 : excess a i = 0) : a i = 2 ^ i := by
  induction i with
  | zero => simpa using ha.1
  | succ i ih =>
    have h0' : excess a i = 0 := by
      have hm := excess_mono ha (by omega : i ≤ i + 1) hi
      omega
    have hai := ih (by omega) h0'
    have h2 := chain_step_le_two_mul ha (by omega) hi
    simp only [Nat.add_sub_cancel] at h2
    have hlb := (log_bounds ha hi).1
    have hlog : Nat.log 2 (a (i + 1)) = i + 1 := by
      have := log_eq_of_excess ha hi; omega
    rw [hlog] at hlb
    rw [hai] at h2
    rw [pow_succ'] at hlb
    omega

/-- Exact structure of an addition chain prefix `0, ..., k-1` whose first small step is `t1`
and all indices `< k` have excess ≤ 1. -/
def R1State (a : ℕ → ℕ) (t1 k : ℕ) : Prop :=
  1 ≤ t1 ∧ t1 < k ∧
  (∀ u < t1, a u = 2 ^ u) ∧
  ( (∃ c, t1 ≤ c ∧ ∀ u, t1 ≤ u → u < k →
      (u < c → 2 ≤ u ∧ a u = 3 * 2 ^ (u - 2)) ∧
      (c ≤ u → a u = 2 ^ (u - 1))) ∨
    (2 ≤ t1 ∧ a t1 = 3 * 2 ^ (t1 - 2) ∧
      ∃ c, t1 + 1 ≤ c ∧ ∀ u, t1 + 1 ≤ u → u < k →
      (u < c → 3 ≤ u ∧ a u = 5 * 2 ^ (u - 3)) ∧
      (c ≤ u → a u = 2 ^ (u - 1))) ∨
    (∃ c, t1 + 2 ≤ c ∧ ∀ u, t1 ≤ u → u < k →
      (u < c → 2 ≤ u ∧ a u = 3 * 2 ^ (u - 2)) ∧
      (c ≤ u → 4 ≤ u ∧ a u = 9 * 2 ^ (u - 4))) ∨
    (∃ d0, 2 ≤ d0 ∧ d0 + 1 ≤ t1 ∧ a t1 = (2 ^ d0 + 1) * 2 ^ (t1 - 1 - d0) ∧
      ((∀ u, t1 < u → u < k → a u = 2 ^ (u - 1)) ∨
       (∀ u, t1 < u → u < k → a u = (2 ^ d0 + 1) * 2 ^ (u - 1 - d0)) ∨
       (∀ u, t1 < u → u < k → a u = (2 ^ (d0 + 1) + 1) * 2 ^ (u - 2 - d0)))) )

lemma r1_log {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {u : ℕ} (hu : u ≤ m) (h1 : excess a u = 1) :
    Nat.log 2 (a u) = u - 1 := by
  have := log_eq_of_excess ha hu; omega

lemma r1_nu_le_two {a : ℕ → ℕ} {t1 k : ℕ} (hR : R1State a t1 k) {u : ℕ} (hu : u < k) :
    nu (a u) ≤ 2 := by
  rcases hR with ⟨ht1, _, h0, hbranch⟩
  by_cases hlt : u < t1
  · rw [h0 u hlt, nu_pow_two]; omega
  have hge : t1 ≤ u := by omega
  rcases hbranch with ⟨c, _, hc⟩ | ⟨_, ht1eq, c, _, hc⟩ | ⟨c, _, hc⟩ | ⟨d0, hd0, _, ht1eq, hsub⟩
  · by_cases huc : u < c
    · rw [(hc u hge hu).1 huc |>.2, nu_mul_pow_two]; decide
    · rw [(hc u hge hu).2 (by omega), nu_pow_two]; omega
  · by_cases heq : u = t1
    · subst u; rw [ht1eq, nu_mul_pow_two]; decide
    · by_cases huc : u < c
      · rw [(hc u (by omega) hu).1 huc |>.2, nu_mul_pow_two]; decide
      · rw [(hc u (by omega) hu).2 (by omega), nu_pow_two]; omega
  · by_cases huc : u < c
    · rw [(hc u hge hu).1 huc |>.2, nu_mul_pow_two]; decide
    · rw [(hc u hge hu).2 (by omega) |>.2, nu_mul_pow_two]; decide
  · by_cases heq : u = t1
    · subst u; rw [ht1eq, nu_mul_pow_two]
      calc nu (2 ^ d0 + 1) ≤ nu (2 ^ d0) + nu 1 := nu_add_le _ _
        _ = 2 := by rw [nu_pow_two, nu_one]
    · rcases hsub with hA | hB | hC
      · rw [hA u (by omega) hu, nu_pow_two]; omega
      · rw [hB u (by omega) hu, nu_mul_pow_two]
        calc nu (2 ^ d0 + 1) ≤ nu (2 ^ d0) + nu 1 := nu_add_le _ _
          _ = 2 := by rw [nu_pow_two, nu_one]
      · rw [hC u (by omega) hu, nu_mul_pow_two]
        calc nu (2 ^ (d0 + 1) + 1) ≤ nu (2 ^ (d0 + 1)) + nu 1 := nu_add_le _ _
          _ = 2 := by rw [nu_pow_two, nu_one]

lemma r1_le_three_halves {a : ℕ → ℕ} {t1 k : ℕ} (hR : R1State a t1 k) {u : ℕ} (hu : u < k) :
    (u < t1 → a u = 2 ^ u) ∧ (t1 ≤ u → 2 ^ (u - 1) ≤ a u ∧ 2 * a u ≤ 3 * 2 ^ (u - 1)) := by
  rcases hR with ⟨ht1, _, h0, hbranch⟩
  refine ⟨h0 u, fun hge => ?_⟩
  rcases hbranch with ⟨c, _, hc⟩ | ⟨ht12, ht1eq, c, _, hc⟩ | ⟨c, _, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, hsub⟩
  · by_cases huc : u < c
    · obtain ⟨hu2, heq⟩ := (hc u hge hu).1 huc
      rw [heq]
      have hpow : 2 ^ (u - 1) = 2 * 2 ^ (u - 2) := by
        exact pow2_shift (k := 1) (by omega)
      omega
    · rw [(hc u hge hu).2 (by omega)]; omega
  · by_cases heq : u = t1
    · subst u; rw [ht1eq]
      have hpow : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by
        exact pow2_shift (k := 1) (by omega)
      omega
    · by_cases huc : u < c
      · obtain ⟨hu3, heq⟩ := (hc u (by omega) hu).1 huc
        rw [heq]
        have hpow : 2 ^ (u - 1) = 4 * 2 ^ (u - 3) := by
          exact pow2_shift (k := 2) (by omega)
        omega
      · rw [(hc u (by omega) hu).2 (by omega)]; omega
  · by_cases huc : u < c
    · obtain ⟨hu2, heq⟩ := (hc u hge hu).1 huc
      rw [heq]
      have hpow : 2 ^ (u - 1) = 2 * 2 ^ (u - 2) := by
        exact pow2_shift (k := 1) (by omega)
      omega
    · obtain ⟨hu4, heq⟩ := (hc u hge hu).2 (by omega)
      rw [heq]
      have hpow : 2 ^ (u - 1) = 8 * 2 ^ (u - 4) := by
        exact pow2_shift (k := 3) (by omega)
      omega
  · have h2d0 : 4 ≤ 2 ^ d0 := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ d0 := Nat.pow_le_pow_right (by decide) hd0
    by_cases heq : u = t1
    · subst u; rw [ht1eq]
      have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      have h1 : 2 ^ d0 * 2 ^ (t1 - 1 - d0) ≤ (2 ^ d0 + 1) * 2 ^ (t1 - 1 - d0) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 * ((2 ^ d0 + 1) * 2 ^ (t1 - 1 - d0)) ≤ 3 * (2 ^ d0 * 2 ^ (t1 - 1 - d0)) := by
        nlinarith [Nat.one_le_pow (t1 - 1 - d0) 2 (by decide)]
      exact ⟨h1, h2⟩
    · rcases hsub with hA | hB | hC
      · rw [hA u (by omega) hu]; omega
      · rw [hB u (by omega) hu]
        have hpow : 2 ^ (u - 1) = 2 ^ d0 * 2 ^ (u - 1 - d0) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have h1 : 2 ^ d0 * 2 ^ (u - 1 - d0) ≤ (2 ^ d0 + 1) * 2 ^ (u - 1 - d0) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 2 * ((2 ^ d0 + 1) * 2 ^ (u - 1 - d0)) ≤ 3 * (2 ^ d0 * 2 ^ (u - 1 - d0)) := by
          nlinarith [Nat.one_le_pow (u - 1 - d0) 2 (by decide)]
        exact ⟨h1, h2⟩
      · rw [hC u (by omega) hu]
        have hpow : 2 ^ (u - 1) = 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have h1 : 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) ≤ (2 ^ (d0 + 1) + 1) * 2 ^ (u - 2 - d0) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2d1 : 8 ≤ 2 ^ (d0 + 1) := by rw [pow_succ]; omega
        have h2 : 2 * ((2 ^ (d0 + 1) + 1) * 2 ^ (u - 2 - d0)) ≤
            3 * (2 ^ (d0 + 1) * 2 ^ (u - 2 - d0)) := by
          nlinarith [Nat.one_le_pow (u - 2 - d0) 2 (by decide)]
        exact ⟨h1, h2⟩

lemma r1_bound_lt {a : ℕ → ℕ} {t1 k : ℕ} (hR : R1State a t1 k) {u : ℕ} (hu : u < k) :
    (u < t1 → a u = 2 ^ u) ∧ (t1 ≤ u → a u < 2 ^ u) := by
  have h := r1_le_three_halves hR hu
  refine ⟨h.1, fun hge => ?_⟩
  have h2 := (h.2 hge).2
  have hpow : 2 ^ u = 2 * 2 ^ (u - 1) := by
    rcases hR with ⟨ht1, _, _, _⟩
    exact pow2_shift (k := 1) (by omega)
  have hpos : 0 < 2 ^ (u - 1) := Nat.pow_pos (by decide)
  omega

/-- Base step for R1State at `k = t1 + 1`. -/
lemma r1_state_base {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {t1 : ℕ} (ht1m : t1 ≤ m) (hex1 : excess a t1 = 1)
    (hprev : ∀ u < t1, excess a u = 0) :
    R1State a t1 (t1 + 1) := by
  have ht1pos : 1 ≤ t1 := by
    by_contra h
    have : t1 = 0 := by omega
    subst this
    rw [excess_zero ha] at hex1; omega
  have h0 : ∀ u < t1, a u = 2 ^ u := fun u hu => regime0 ha (by omega) (hprev u hu)
  obtain ⟨j, hj, k, hk, hsum⟩ := ha.2.2.2 t1 (by omega) ht1m
  rw [h0 j hj, h0 k hk] at hsum
  have hlog : Nat.log 2 (a t1) = t1 - 1 := r1_log ha ht1m hex1
  have hb := log_bounds ha ht1m
  rw [hlog] at hb
  have hgt : 2 ^ (t1 - 1) < a t1 := by
    have hlt := ha.2.1 (show t1 - 1 ≤ m by omega) ht1m (by omega)
    rw [h0 (t1 - 1) (by omega)] at hlt
    exact hlt
  have hlt2 : a t1 < 2 ^ t1 := by
    have : t1 - 1 + 1 = t1 := by omega
    rw [this] at hb; exact hb.2
  -- WLOG j ≤ k: since 2^j + 2^k > 2^(t1-1) and < 2^t1 with j, k ≤ t1 - 1, max(j,k) = t1 - 1 and min < t1 - 1
  have hjk_cases : (j = t1 - 1 ∧ k < t1 - 1) ∨ (k = t1 - 1 ∧ j < t1 - 1) := by
    by_cases hj1 : j = t1 - 1
    · left; refine ⟨hj1, ?_⟩
      by_contra hge
      have hk1 : k = t1 - 1 := by omega
      rw [hj1, hk1] at hsum
      have : 2 ^ (t1 - 1) + 2 ^ (t1 - 1) = 2 ^ t1 := by
        have h := pow2_shift (a := t1) (b := t1 - 1) (k := 1) (by omega); omega
      omega
    · by_cases hk1 : k = t1 - 1
      · right; exact ⟨hk1, by omega⟩
      · exfalso
        have hj2 : j ≤ t1 - 2 := by omega
        have hk2 : k ≤ t1 - 2 := by omega
        have h1 : 2 ^ j ≤ 2 ^ (t1 - 2) := Nat.pow_le_pow_right (by decide) hj2
        have h2 : 2 ^ k ≤ 2 ^ (t1 - 2) := Nat.pow_le_pow_right (by decide) hk2
        have hpow : 2 ^ (t1 - 2) + 2 ^ (t1 - 2) = 2 ^ (t1 - 1) := by
          have h := pow2_shift (a := t1 - 1) (b := t1 - 2) (k := 1) (by omega); omega
        omega
  obtain ⟨u0, hu0, hat1⟩ : ∃ u0 < t1 - 1, a t1 = 2 ^ (t1 - 1) + 2 ^ u0 := by
    rcases hjk_cases with ⟨rfl, hklt⟩ | ⟨rfl, hjlt⟩
    · exact ⟨k, hklt, hsum⟩
    · exact ⟨j, hjlt, by omega⟩
  set d0 := (t1 - 1) - u0
  have hd0pos : 1 ≤ d0 := by omega
  refine ⟨ht1pos, by omega, h0, ?_⟩
  by_cases hd1 : d0 = 1
  · left
    refine ⟨t1 + 1, by omega, fun u hu1 hu2 => ?_⟩
    have hut : u = t1 := by omega
    subst u
    refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
    have hpow : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by exact pow2_shift (k := 1) (by omega)
    have hu0eq : u0 = t1 - 2 := by omega
    rw [hat1, hu0eq, hpow]; ring
  · right; right; right
    refine ⟨d0, by omega, by omega, ?_, Or.inl (fun u hu1 hu2 => by omega)⟩
    have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
      rw [← pow_add]; congr 1; omega
    have hu0eq : u0 = t1 - 1 - d0 := by omega
    rw [hat1, hu0eq, hpow]; ring

/-- Single big-step transition for R1State: given a valid R1State on `[0, k)`, if a value
`v = a j + a l` (`j, l < k`) satisfies `2 ^ (k - 1) ≤ v < 2 ^ k`,
then extending `a` by `v` at index `k` preserves R1State. -/
lemma r1_state_step_val {a : ℕ → ℕ} {t1 k j l v : ℕ}
    (hR : R1State a t1 k) (hj : j < k) (hl : l < k)
    (hv : v = a j + a l) (hv_lo : 2 ^ (k - 1) ≤ v) (hv_hi : v < 2 ^ k) :
    R1State (Function.update a k v) t1 (k + 1) := by
  have ht1 : 1 ≤ t1 := hR.1
  have ht1k : t1 < k := hR.2.1
  have h0 : ∀ u < t1, a u = 2 ^ u := hR.2.2.1
  have hupd_lt : ∀ u < k, Function.update a k v u = a u := fun u hu =>
    Function.update_of_ne (by omega) v a
  have hupd_k : Function.update a k v k = v := Function.update_self k v a
  have h0' : ∀ u < t1, Function.update a k v u = 2 ^ u := fun u hu => by
    rw [hupd_lt u (by omega), h0 u hu]
  have h_le : ∀ u < k, (u < t1 → a u = 2 ^ u) ∧ (t1 ≤ u → a u < 2 ^ u) :=
    fun u hu => r1_bound_lt hR hu
  have h_32 : ∀ u < k, t1 ≤ u → 2 ^ (u - 1) ≤ a u ∧ 2 * a u ≤ 3 * 2 ^ (u - 1) :=
    fun u hu => (r1_le_three_halves hR hu).2
  suffices hmain : ∀ j l, j ≤ l → j < k → l < k → v = a j + a l →
      R1State (Function.update a k v) t1 (k + 1) by
    rcases le_total j l with h | h
    · exact hmain j l h hj hl hv
    · exact hmain l j h hl hj (by omega)
  intro j l hjl hj hl hv
  -- Helper for pow_two scaling
  have h2pow : ∀ e : ℕ, 2 ^ (e + 1) = 2 * 2 ^ e := fun e => by rw [pow_succ']
  -- Split on k = t1 + 1 vs k ≥ t1 + 2
  by_cases hk1 : k = t1 + 1
  · -- Case k = t1 + 1: elements < k are 2^0, ..., 2^(t1-1) and a t1
    have hlo : 2 ^ t1 ≤ v := by simpa [hk1] using hv_lo
    have hhi : v < 2 ^ (t1 + 1) := by simpa [hk1] using hv_hi
    have hlt_t1 : l = t1 - 1 ∨ l = t1 := by
      by_contra h
      have hl2 : l ≤ t1 - 2 := by omega
      have hj2 : j ≤ t1 - 2 := by omega
      rw [h0 j (by omega), h0 l (by omega)] at hv
      have h1 : 2 ^ j ≤ 2 ^ (t1 - 2) := Nat.pow_le_pow_right (by decide) hj2
      have h2 : 2 ^ l ≤ 2 ^ (t1 - 2) := Nat.pow_le_pow_right (by decide) hl2
      have hpow : 2 * 2 ^ (t1 - 2) < 2 ^ t1 := by
        have hpos : 0 < 2 ^ (t1 - 2) := Nat.pow_pos (by decide)
        by_cases ht12 : 2 ≤ t1
        · have : 2 ^ t1 = 4 * 2 ^ (t1 - 2) := by
            exact pow2_shift (k := 2) (by omega)
          omega
        · omega
      omega
    -- First handle v = 2^t1 uniformly (works in every branch!)
    have handle_pow2 : v = 2 ^ t1 → R1State (Function.update a k v) t1 (k + 1) := by
      intro hv2
      refine ⟨ht1, by omega, h0', ?_⟩
      rcases hR.2.2.2 with ⟨c, hct, hc⟩ | ⟨ht12, ht1eq, c, hct, hc⟩ | ⟨c, hct, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, _⟩
      · left
        by_cases hct1 : t1 < c
        · refine ⟨t1 + 1, by omega, fun u hu1 hu2 => ?_⟩
          by_cases huk : u = k
          · subst u; refine ⟨fun h => by omega, fun _ => ?_⟩
            rw [hupd_k, hv2, hk1]; simp
          · have hut : u = t1 := by omega
            subst u; refine ⟨fun _ => ?_, fun h => by omega⟩
            rw [hupd_lt t1 (by omega)]; exact (hc t1 le_rfl (by omega)).1 hct1
        · refine ⟨t1, le_rfl, fun u hu1 hu2 => ?_⟩
          refine ⟨fun h => by omega, fun _ => ?_⟩
          by_cases huk : u = k
          · subst u; rw [hupd_k, hv2, hk1]; simp
          · have hut : u = t1 := by omega
            subst u; rw [hupd_lt t1 (by omega)]; exact (hc t1 le_rfl (by omega)).2 (by omega)
      · left
        refine ⟨t1 + 1, by omega, fun u hu1 hu2 => ?_⟩
        by_cases huk : u = k
        · subst u; refine ⟨fun h => by omega, fun _ => ?_⟩
          rw [hupd_k, hv2, hk1]; simp
        · have hut : u = t1 := by omega
          subst u; refine ⟨fun _ => ⟨ht12, ?_⟩, fun h => by omega⟩
          rw [hupd_lt t1 (by omega)]; exact ht1eq
      · left
        refine ⟨t1 + 1, by omega, fun u hu1 hu2 => ?_⟩
        by_cases huk : u = k
        · subst u; refine ⟨fun h => by omega, fun _ => ?_⟩
          rw [hupd_k, hv2, hk1]; simp
        · have hut : u = t1 := by omega
          subst u; refine ⟨fun _ => ?_, fun h => by omega⟩
          rw [hupd_lt t1 (by omega)]; exact (hc t1 le_rfl (by omega)).1 (by omega)
      · right; right; right
        refine ⟨d0, hd0, hd0t, ?_, Or.inl fun u hu1 hu2 => ?_⟩
        · rw [hupd_lt t1 (by omega)]; exact ht1eq
        · have huk : u = k := by omega
          subst u; rw [hupd_k, hv2, hk1]; simp
    -- Now case split on l = t1 - 1 vs l = t1
    rcases hlt_t1 with hl1 | hl1
    · -- l = t1 - 1: a l = 2^(t1-1), so a j ≥ 2^(t1-1) => j = t1 - 1 => v = 2^t1
      have hj1 : j = t1 - 1 := by
        by_contra hne
        have hjlt : j ≤ t1 - 2 := by omega
        rw [h0 j (by omega), h0 l (by omega), hl1] at hv
        have h1 : 2 ^ j ≤ 2 ^ (t1 - 2) := Nat.pow_le_pow_right (by decide) hjlt
        have hpow : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by
          by_cases ht12 : 2 ≤ t1
          · exact pow2_shift (k := 1) (by omega)
          · omega
        have hpow2 : 2 ^ t1 = 2 * 2 ^ (t1 - 1) := by exact pow2_shift (k := 1) (by omega)
        omega
      apply handle_pow2
      rw [hv, hj1, hl1, h0 (t1 - 1) (by omega)]
      have h := pow2_shift (a := t1) (b := t1 - 1) (k := 1) (by omega); omega
    · -- l = t1
      subst l
      -- Inspect a t1 from hR.2.2.2:
      -- Either a t1 = 2^(t1-1), or a t1 = 3 * 2^(t1-2) (with 2 ≤ t1), or a t1 = (2^d0 + 1) * 2^(t1-1-d0) (2 ≤ d0)
      by_cases hjt : j = t1
      · -- Doubling: v = 2 * a t1
        subst j
        refine ⟨ht1, by omega, h0', ?_⟩
        rcases hR.2.2.2 with ⟨c, hct, hc⟩ | ⟨ht12, ht1eq, c, hct, hc⟩ | ⟨c, hct, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, _⟩
        · left
          by_cases hct1 : t1 < c
          · refine ⟨t1 + 2, by omega, fun u hu1 hu2 => ?_⟩
            obtain ⟨ht12, hat1⟩ := (hc t1 le_rfl (by omega)).1 hct1
            by_cases huk : u = k
            · subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
              rw [hupd_k, hv, hat1, hk1]
              have : t1 + 1 - 2 = t1 - 2 + 1 := by omega
              rw [this, pow_succ]; ring
            · have hut : u = t1 := by omega
              subst u; refine ⟨fun _ => ⟨ht12, ?_⟩, fun h => by omega⟩
              rw [hupd_lt t1 (by omega)]; exact hat1
          · refine ⟨t1, le_rfl, fun u hu1 hu2 => ?_⟩
            refine ⟨fun h => by omega, fun _ => ?_⟩
            have hat1 := (hc t1 le_rfl (by omega)).2 (by omega)
            by_cases huk : u = k
            · subst u; rw [hupd_k, hv, hat1, hk1]
              have : t1 + 1 - 1 = t1 - 1 + 1 := by omega
              rw [this, pow_succ]; ring
            · have hut : u = t1 := by omega
              subst u; rw [hupd_lt t1 (by omega)]; exact hat1
        · left
          refine ⟨t1 + 2, by omega, fun u hu1 hu2 => ?_⟩
          by_cases huk : u = k
          · subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, ht1eq, hk1]
            have : t1 + 1 - 2 = t1 - 2 + 1 := by omega
            rw [this, pow_succ]; ring
          · have hut : u = t1 := by omega
            subst u; refine ⟨fun _ => ⟨ht12, ?_⟩, fun h => by omega⟩
            rw [hupd_lt t1 (by omega)]; exact ht1eq
        · left
          obtain ⟨ht12, hat1⟩ := (hc t1 le_rfl (by omega)).1 (by omega)
          refine ⟨t1 + 2, by omega, fun u hu1 hu2 => ?_⟩
          by_cases huk : u = k
          · subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, hat1, hk1]
            have : t1 + 1 - 2 = t1 - 2 + 1 := by omega
            rw [this, pow_succ]; ring
          · have hut : u = t1 := by omega
            subst u; refine ⟨fun _ => ⟨ht12, ?_⟩, fun h => by omega⟩
            rw [hupd_lt t1 (by omega)]; exact hat1
        · right; right; right
          refine ⟨d0, hd0, hd0t, ?_, Or.inr (Or.inl fun u hu1 hu2 => ?_)⟩
          · rw [hupd_lt t1 (by omega)]; exact ht1eq
          · have huk : u = k := by omega
            subst u; rw [hupd_k, hv, ht1eq, hk1]
            have : t1 + 1 - 1 - d0 = (t1 - 1 - d0) + 1 := by omega
            rw [this, pow_succ]; ring
      · -- j < t1, so a j = 2^j
        have haj : a j = 2 ^ j := h0 j (by omega)
        -- Split on whether j = t1 - 1 or j ≤ t1 - 2
        by_cases hj1 : j = t1 - 1
        · -- v = 2^(t1-1) + a t1
          subst hj1
          rcases hR.2.2.2 with ⟨c, hct, hc⟩ | ⟨ht12, ht1eq, c, hct, hc⟩ | ⟨c, hct, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, _⟩
          · by_cases hct1 : t1 < c
            · obtain ⟨ht12, hat1⟩ := (hc t1 le_rfl (by omega)).1 hct1
              -- v = 2^(t1-1) + 3 * 2^(t1-2) = 5 * 2^(t1-2) -> Branch 2!
              refine ⟨ht1, by omega, h0', Or.inr (Or.inl ?_)⟩
              refine ⟨ht12, by rw [hupd_lt t1 (by omega)]; exact hat1, t1 + 2, by omega, fun u hu1 hu2 => ?_⟩
              have huk : u = k := by omega
              subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
              rw [hupd_k, hv, haj, hat1, hk1]
              have hpow : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by exact pow2_shift (k := 1) (by omega)
              have hsub : t1 + 1 - 3 = t1 - 2 := by omega
              rw [hsub, hpow]; ring
            · have hat1 := (hc t1 le_rfl (by omega)).2 (by omega)
              apply handle_pow2
              rw [hv, haj, hat1]
              have h := pow2_shift (a := t1) (b := t1 - 1) (k := 1) (by omega); omega
          · refine ⟨ht1, by omega, h0', Or.inr (Or.inl ?_)⟩
            refine ⟨ht12, by rw [hupd_lt t1 (by omega)]; exact ht1eq, t1 + 2, by omega, fun u hu1 hu2 => ?_⟩
            have huk : u = k := by omega
            subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, haj, ht1eq, hk1]
            have hpow : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by exact pow2_shift (k := 1) (by omega)
            have hsub : t1 + 1 - 3 = t1 - 2 := by omega
            rw [hsub, hpow]; ring
          · obtain ⟨ht12, hat1⟩ := (hc t1 le_rfl (by omega)).1 (by omega)
            refine ⟨ht1, by omega, h0', Or.inr (Or.inl ?_)⟩
            refine ⟨ht12, by rw [hupd_lt t1 (by omega)]; exact hat1, t1 + 2, by omega, fun u hu1 hu2 => ?_⟩
            have huk : u = k := by omega
            subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, haj, hat1, hk1]
            have hpow : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by exact pow2_shift (k := 1) (by omega)
            have hsub : t1 + 1 - 3 = t1 - 2 := by omega
            rw [hsub, hpow]; ring
          · refine ⟨ht1, by omega, h0', Or.inr (Or.inr (Or.inr ?_))⟩
            refine ⟨d0, hd0, hd0t, by rw [hupd_lt t1 (by omega)]; exact ht1eq, Or.inr (Or.inr fun u hu1 hu2 => ?_)⟩
            have huk : u = k := by omega
            subst u; rw [hupd_k, hv, haj, ht1eq, hk1]
            have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
              rw [← pow_add]; congr 1; omega
            have hsub : t1 + 1 - 2 - d0 = t1 - 1 - d0 := by omega
            rw [hsub, hpow, pow_succ']; ring
        · -- j ≤ t1 - 2: since a t1 ≤ 3/2 * 2^(t1-1) and a j ≤ 2^(t1-2), v = a j + a t1 ≤ 2^t1, so v = 2^t1!
          have hj2 : j ≤ t1 - 2 := by omega
          have h32 := (h_32 t1 (by omega) le_rfl).2
          have ht12 : 2 ≤ t1 := by omega
          have h1 : 2 ^ j ≤ 2 ^ (t1 - 2) := Nat.pow_le_pow_right (by decide) hj2
          have hpow1 : 2 ^ (t1 - 1) = 2 * 2 ^ (t1 - 2) := by exact pow2_shift (k := 1) (by omega)
          have hpow2 : 2 ^ t1 = 4 * 2 ^ (t1 - 2) := by
            exact pow2_shift (k := 2) (by omega)
          apply handle_pow2
          omega
  · -- Case k ≥ t1 + 2!
    have hk2 : t1 + 2 ≤ k := by omega
    -- First show EVERY u ≤ k - 2 satisfies a u < 2^(k - 2), hence l = k - 1!
    have hlt_k2 : ∀ u ≤ k - 2, a u < 2 ^ (k - 2) := by
      intro u hu
      by_cases hut : u < t1
      · rw [h0 u hut]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · have hbu := (h_le u (by omega)).2 (by omega)
        calc a u < 2 ^ u := hbu
          _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) hu
    have hl_eq : l = k - 1 := by
      by_contra hne
      have h1 := hlt_k2 l (by omega)
      have h2 := hlt_k2 j (by omega)
      have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by exact pow2_shift (k := 1) (by omega)
      omega
    subst hl_eq
    -- Helper: if a (k - 1) = 2 ^ (k - 2), then j = k - 1 and v = 2 ^ (k - 1)
    have h_if_pow2 : a (k - 1) = 2 ^ (k - 2) → v = 2 ^ (k - 1) := by
      intro hap
      by_cases hjk : j = k - 1
      · rw [hv, hjk, hap]
        have h := pow2_shift (a := k - 1) (b := k - 2) (k := 1) (by omega); omega
      · exfalso
        have h1 := hlt_k2 j (by omega)
        have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by exact pow2_shift (k := 1) (by omega)
        omega
    -- Now split on the 4 branches of hR!
    rcases hR.2.2.2 with ⟨c, hct, hc⟩ | ⟨ht12, ht1eq, c, hct, hc⟩ | ⟨c, hct, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, hsub⟩
    · -- Branch 1: R1_3_pow
      by_cases hkc : k - 1 < c
      · -- a u = 3 * 2^(u-2) for all t1 ≤ u ≤ k - 1
        obtain ⟨hk_ge2, hak1⟩ := (hc (k - 1) (by omega) (by omega)).1 hkc
        by_cases hjk : j = k - 1
        · -- Doubling: v = 3 * 2^(k-2)
          refine ⟨ht1, by omega, h0', Or.inl ⟨k + 1, by omega, fun u hu1 hu2 => ?_⟩⟩
          by_cases huk : u = k
          · subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, hjk, hak1]
            have : k - 2 = k - 1 - 2 + 1 := by omega
            rw [this, pow_succ]; ring
          · rw [hupd_lt u (by omega)]
            refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
        · -- j ≤ k - 2
          by_cases hjt1 : j < t1
          · -- a j = 2^j; only j = k - 3 (when t1 = k - 2) can reach 2^(k-1), giving v = 2^(k-1)!
            have haj : a j = 2 ^ j := h0 j hjt1
            have hk3 : 3 ≤ k := by omega
            have hpow : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
              exact pow2_shift (k := 2) (by omega)
            have hj_ge : 2 ^ (k - 3) ≤ 2 ^ j := by
              have : k - 1 - 2 = k - 3 := by omega
              rw [this] at hak1; omega
            have hj_eq : j = k - 3 := by
              have hle : k - 3 ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hj_ge
              omega
            have hv2 : v = 2 ^ (k - 1) := by
              have : k - 1 - 2 = k - 3 := by omega
              rw [this] at hak1; rw [hv, haj, hj_eq, hak1, hpow]; ring
            refine ⟨ht1, by omega, h0', Or.inl ⟨k, by omega, fun u hu1 hu2 => ?_⟩⟩
            by_cases huk : u = k
            · subst u; refine ⟨fun h => by omega, fun _ => ?_⟩
              rw [hupd_k, hv2]
            · rw [hupd_lt u (by omega)]
              refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
          · -- t1 ≤ j ≤ k - 2: a j = 3 * 2^(j-2)
            obtain ⟨hj2, haj⟩ := (hc j (by omega) (by omega)).1 (by omega)
            have hk4 : 4 ≤ k := by omega
            have hpow : 2 ^ (k - 1) = 8 * 2 ^ (k - 4) := by
              exact pow2_shift (k := 3) (by omega)
            have hak1' : a (k - 1) = 6 * 2 ^ (k - 4) := by
              rw [hak1]
              have : k - 1 - 2 = k - 4 + 1 := by omega
              rw [this, pow_succ]; ring
            have hj_eq : j = k - 2 := by
              by_contra hne
              have hj3 : j ≤ k - 3 := by omega
              have hle : 2 ^ (j - 2) ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by decide) (by omega)
              have hk5 : 5 ≤ k := by omega
              have hpow4 : 2 ^ (k - 4) = 2 * 2 ^ (k - 5) := by exact pow2_shift (k := 1) (by omega)
              have hpos5 : 0 < 2 ^ (k - 5) := Nat.pow_pos (by decide)
              omega
            have hv9 : v = 9 * 2 ^ (k - 4) := by
              rw [hv, haj, hj_eq, hak1']
              have : k - 2 - 2 = k - 4 := by omega
              rw [this]; ring
            refine ⟨ht1, by omega, h0', Or.inr (Or.inr (Or.inl ⟨k, by omega, fun u hu1 hu2 => ?_⟩))⟩
            by_cases huk : u = k
            · subst u; refine ⟨fun h => by omega, fun _ => ⟨hk4, ?_⟩⟩
              rw [hupd_k, hv9]
            · rw [hupd_lt u (by omega)]
              refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
      · -- c ≤ k - 1: a (k - 1) = 2^(k-2), so v = 2^(k-1)
        have hv2 := h_if_pow2 ((hc (k - 1) (by omega) (by omega)).2 (by omega))
        refine ⟨ht1, by omega, h0', Or.inl ⟨c, hct, fun u hu1 hu2 => ?_⟩⟩
        by_cases huk : u = k
        · subst u; refine ⟨fun h => by omega, fun _ => by rw [hupd_k, hv2]⟩
        · rw [hupd_lt u (by omega)]; exact hc u hu1 (by omega)
    · -- Branch 2: R1_3_5_pow
      by_cases hkc : k - 1 < c
      · obtain ⟨hk3, hak1⟩ := (hc (k - 1) (by omega) (by omega)).1 hkc
        have hk4 : 4 ≤ k := by omega
        by_cases hjk : j = k - 1
        · refine ⟨ht1, by omega, h0', Or.inr (Or.inl ⟨ht12, by rw [hupd_lt t1 (by omega)]; exact ht1eq,
            k + 1, by omega, fun u hu1 hu2 => ?_⟩)⟩
          by_cases huk : u = k
          · subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, hjk, hak1]
            have : k - 3 = k - 1 - 3 + 1 := by omega
            rw [this, pow_succ]; ring
          · rw [hupd_lt u (by omega)]
            refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
        · -- j ≤ k - 2: need a j ≥ 3 * 2^(k-4), only j = t1 = k - 2 works -> v = 2^(k-1)!
          have hpow : 2 ^ (k - 1) = 8 * 2 ^ (k - 4) := by
            exact pow2_shift (k := 3) (by omega)
          have hak1' : a (k - 1) = 5 * 2 ^ (k - 4) := by
            rw [hak1]; congr 2
          have hj_ge : 3 * 2 ^ (k - 4) ≤ a j := by omega
          by_cases hjt1 : j < t1
          · exfalso
            rw [h0 j hjt1] at hj_ge
            have hle : 2 ^ j ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
            have hpow3 : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by exact pow2_shift (k := 1) (by omega)
            have hpos : 0 < 2 ^ (k - 4) := Nat.pow_pos (by decide)
            omega
          · by_cases hjeqt1 : j = t1
            · subst j
              have ht1eq_k2 : t1 = k - 2 := by
                by_contra hne
                have hle : 2 ^ (t1 - 2) ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by decide) (by omega)
                have hk5 : 5 ≤ k := by omega
                have hpow4 : 2 ^ (k - 4) = 2 * 2 ^ (k - 5) := by exact pow2_shift (k := 1) (by omega)
                have hpos5 : 0 < 2 ^ (k - 5) := Nat.pow_pos (by decide)
                rw [ht1eq] at hj_ge; omega
              have hv2 : v = 2 ^ (k - 1) := by
                rw [hv, ht1eq, hak1', hpow]
                have : t1 - 2 = k - 4 := by omega
                rw [this]; ring
              refine ⟨ht1, by omega, h0', Or.inr (Or.inl ⟨ht12, by rw [hupd_lt t1 (by omega)]; exact ht1eq,
                k, by omega, fun u hu1 hu2 => ?_⟩)⟩
              by_cases huk : u = k
              · subst u; refine ⟨fun h => by omega, fun _ => by rw [hupd_k, hv2]⟩
              · rw [hupd_lt u (by omega)]
                refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
            · exfalso
              obtain ⟨hj3, haj⟩ := (hc j (by omega) (by omega)).1 (by omega)
              have hle : 2 ^ (j - 3) ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by decide) (by omega)
              have hk5 : 5 ≤ k := by omega
              have hpow4 : 2 ^ (k - 4) = 2 * 2 ^ (k - 5) := by exact pow2_shift (k := 1) (by omega)
              have hpos5 : 0 < 2 ^ (k - 5) := Nat.pow_pos (by decide)
              rw [haj] at hj_ge; omega
      · have hv2 := h_if_pow2 ((hc (k - 1) (by omega) (by omega)).2 (by omega))
        refine ⟨ht1, by omega, h0', Or.inr (Or.inl ⟨ht12, by rw [hupd_lt t1 (by omega)]; exact ht1eq,
          c, hct, fun u hu1 hu2 => ?_⟩)⟩
        by_cases huk : u = k
        · subst u; refine ⟨fun h => by omega, fun _ => by rw [hupd_k, hv2]⟩
        · rw [hupd_lt u (by omega)]; exact hc u hu1 (by omega)
    · -- Branch 3: R1_3_9
      by_cases hkc : k - 1 < c
      · -- Identical to Branch 1 (since no 9 has appeared yet!)
        obtain ⟨hk2', hak1⟩ := (hc (k - 1) (by omega) (by omega)).1 hkc
        by_cases hjk : j = k - 1
        · refine ⟨ht1, by omega, h0', Or.inl ⟨k + 1, by omega, fun u hu1 hu2 => ?_⟩⟩
          by_cases huk : u = k
          · subst u; refine ⟨fun _ => ⟨by omega, ?_⟩, fun h => by omega⟩
            rw [hupd_k, hv, hjk, hak1]
            have : k - 2 = k - 1 - 2 + 1 := by omega
            rw [this, pow_succ]; ring
          · rw [hupd_lt u (by omega)]
            refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
        · by_cases hjt1 : j < t1
          · have haj : a j = 2 ^ j := h0 j hjt1
            have hpow : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
              exact pow2_shift (k := 2) (by omega)
            have hj_ge : 2 ^ (k - 3) ≤ 2 ^ j := by
              have : k - 1 - 2 = k - 3 := by omega
              rw [this] at hak1; omega
            have hj_eq : j = k - 3 := by
              have hle : k - 3 ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hj_ge
              omega
            have hv2 : v = 2 ^ (k - 1) := by
              have : k - 1 - 2 = k - 3 := by omega
              rw [this] at hak1; rw [hv, haj, hj_eq, hak1, hpow]; ring
            refine ⟨ht1, by omega, h0', Or.inl ⟨k, by omega, fun u hu1 hu2 => ?_⟩⟩
            by_cases huk : u = k
            · subst u; refine ⟨fun h => by omega, fun _ => by rw [hupd_k, hv2]⟩
            · rw [hupd_lt u (by omega)]
              refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
          · obtain ⟨hj2, haj⟩ := (hc j (by omega) (by omega)).1 (by omega)
            have hk4 : 4 ≤ k := by omega
            have hpow : 2 ^ (k - 1) = 8 * 2 ^ (k - 4) := by
              exact pow2_shift (k := 3) (by omega)
            have hak1' : a (k - 1) = 6 * 2 ^ (k - 4) := by
              rw [hak1]
              have : k - 1 - 2 = k - 4 + 1 := by omega
              rw [this, pow_succ]; ring
            have hj_eq : j = k - 2 := by
              by_contra hne
              have hle : 2 ^ (j - 2) ≤ 2 ^ (k - 5) := Nat.pow_le_pow_right (by decide) (by omega)
              have hk5 : 5 ≤ k := by omega
              have hpow4 : 2 ^ (k - 4) = 2 * 2 ^ (k - 5) := by exact pow2_shift (k := 1) (by omega)
              have hpos5 : 0 < 2 ^ (k - 5) := Nat.pow_pos (by decide)
              omega
            have hv9 : v = 9 * 2 ^ (k - 4) := by
              rw [hv, haj, hj_eq, hak1']
              have : k - 2 - 2 = k - 4 := by omega
              rw [this]; ring
            refine ⟨ht1, by omega, h0', Or.inr (Or.inr (Or.inl ⟨k, by omega, fun u hu1 hu2 => ?_⟩))⟩
            by_cases huk : u = k
            · subst u; refine ⟨fun h => by omega, fun _ => ⟨hk4, ?_⟩⟩
              rw [hupd_k, hv9]
            · rw [hupd_lt u (by omega)]
              refine ⟨fun _ => (hc u hu1 (by omega)).1 (by omega), fun h => by omega⟩
      · -- c ≤ k - 1: a (k - 1) = 9 * 2^(k - 5), ONLY doubling is possible!
        obtain ⟨hk4', hak1⟩ := (hc (k - 1) (by omega) (by omega)).2 (by omega)
        have hk5 : 5 ≤ k := by omega
        have hjk : j = k - 1 := by
          by_contra hne
          have hpow : 2 ^ (k - 1) = 16 * 2 ^ (k - 5) := by
            exact pow2_shift (k := 4) (by omega)
          have hak1' : a (k - 1) = 9 * 2 ^ (k - 5) := by
            rw [hak1]; congr 2
          have haj_ub : a j ≤ 6 * 2 ^ (k - 5) := by
            by_cases hjt1 : j < t1
            · rw [h0 j hjt1]
              have hle : 2 ^ j ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow3 : 2 ^ (k - 3) = 4 * 2 ^ (k - 5) := by
                exact pow2_shift (k := 2) (by omega)
              omega
            · have h32 := (h_32 j (by omega) (by omega)).2
              have hle : 2 ^ (j - 1) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow3 : 2 ^ (k - 3) = 4 * 2 ^ (k - 5) := by
                exact pow2_shift (k := 2) (by omega)
              omega
          have hpos : 0 < 2 ^ (k - 5) := Nat.pow_pos (by decide)
          omega
        refine ⟨ht1, by omega, h0', Or.inr (Or.inr (Or.inl ⟨c, hct, fun u hu1 hu2 => ?_⟩))⟩
        by_cases huk : u = k
        · subst u; refine ⟨fun h => by omega, fun _ => ⟨by omega, ?_⟩⟩
          rw [hupd_k, hv, hjk, hak1]
          have : k - 4 = k - 1 - 4 + 1 := by omega
          rw [this, pow_succ]; ring
        · rw [hupd_lt u (by omega)]; exact hc u hu1 (by omega)
    · -- Branch 4: d0 ≥ 2, k ≥ t1 + 2: ONLY doubling is possible!
      have h2d0 : 4 ≤ 2 ^ d0 := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d0 := Nat.pow_le_pow_right (by decide) hd0
      have h_54 : ∀ u < k, t1 ≤ u → 4 * a u ≤ 5 * 2 ^ (u - 1) := by
        intro u hu hge
        by_cases heq : u = t1
        · subst u; rw [ht1eq]
          have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; nlinarith [Nat.one_le_pow (t1 - 1 - d0) 2 (by decide)]
        · rcases hsub with hA | hB | hC
          · rw [hA u (by omega) hu]; omega
          · rw [hB u (by omega) hu]
            have hpow : 2 ^ (u - 1) = 2 ^ d0 * 2 ^ (u - 1 - d0) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]; nlinarith [Nat.one_le_pow (u - 1 - d0) 2 (by decide)]
          · rw [hC u (by omega) hu]
            have hpow : 2 ^ (u - 1) = 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) := by
              rw [← pow_add]; congr 1; omega
            have h2d1 : 8 ≤ 2 ^ (d0 + 1) := by rw [pow_succ]; omega
            rw [hpow]; nlinarith [Nat.one_le_pow (u - 2 - d0) 2 (by decide)]
      have hjk : j = k - 1 := by
        by_contra hne
        have hak1_54 := h_54 (k - 1) (by omega) (by omega)
        have haj_54 : 4 * a j ≤ 5 * 2 ^ (k - 3) := by
          by_cases hjt1 : j < t1
          · rw [h0 j hjt1]
            have hle : 2 ^ j ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · have h1 := h_54 j (by omega) (by omega)
            have hle : 2 ^ (j - 1) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        have hk3 : 3 ≤ k := by omega
        have hpow1 : 2 ^ (k - 1 - 1) = 2 * 2 ^ (k - 3) := by exact pow2_shift (k := 1) (by omega)
        have hpow2 : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
          exact pow2_shift (k := 2) (by omega)
        have hpos : 0 < 2 ^ (k - 3) := Nat.pow_pos (by decide)
        omega
      refine ⟨ht1, by omega, h0', Or.inr (Or.inr (Or.inr ⟨d0, hd0, hd0t,
        by rw [hupd_lt t1 (by omega)]; exact ht1eq, ?_⟩))⟩
      rcases hsub with hA | hB | hC
      · left; intro u hu1 hu2
        by_cases huk : u = k
        · subst u; rw [hupd_k, hv, hjk, hA (k - 1) (by omega) (by omega)]
          have h := pow2_shift (a := k - 1) (b := k - 1 - 1) (k := 1) (by omega); omega
        · rw [hupd_lt u (by omega)]; exact hA u hu1 (by omega)
      · right; left; intro u hu1 hu2
        by_cases huk : u = k
        · subst u; rw [hupd_k, hv, hjk, hB (k - 1) (by omega) (by omega)]
          have : k - 1 - d0 = (k - 1 - 1 - d0) + 1 := by omega
          rw [this, pow_succ]; ring
        · rw [hupd_lt u (by omega)]; exact hB u hu1 (by omega)
      · right; right; intro u hu1 hu2
        by_cases huk : u = k
        · subst u; rw [hupd_k, hv, hjk, hC (k - 1) (by omega) (by omega)]
          have : k - 2 - d0 = (k - 1 - 2 - d0) + 1 := by omega
          rw [this, pow_succ]; ring
        · rw [hupd_lt u (by omega)]; exact hC u hu1 (by omega)

lemma r1_state_of_chain {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {t1 k : ℕ} (ht1k : t1 < k) (hkm : k ≤ m + 1)
    (hex1 : excess a t1 = 1) (hprev : ∀ u < t1, excess a u = 0)
    (hall : ∀ u < k, excess a u ≤ 1) :
    R1State a t1 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = t1
    · subst hbase
      exact r1_state_base ha (by omega) hex1 hprev
    · have hRk := ih (by omega) (by omega) (fun u hu => hall u (by omega))
      have hexk : excess a k = 1 := by
        have h1 := excess_mono ha (by omega : t1 ≤ k) (by omega)
        have h2 := hall k (by omega)
        omega
      have hlog : Nat.log 2 (a k) = k - 1 := r1_log ha (by omega) hexk
      have hb := log_bounds ha (by omega : k ≤ m)
      rw [hlog] at hb
      have hhi : a k < 2 ^ k := by
        have : k - 1 + 1 = k := by omega
        rw [this] at hb; exact hb.2
      obtain ⟨j, hj, l, hl, hsum⟩ := ha.2.2.2 k (by omega) (by omega)
      have hstep := r1_state_step_val hRk hj hl hsum hb.1 hhi
      have hfun : Function.update a k (a k) = a := Function.update_eq_self k a
      rwa [hfun] at hstep

/-! ### Part 4: GoodHigh Invariant and Regime 2 (`excess ≤ 2`) -/

/-- The exact structural invariant for elements with excess 2 and `a ≥ (4/3) * 2^L`. -/
def GoodHighAt (L a : ℕ) : Prop :=
  3 * a < 4 * 2 ^ L ∨
  (1 ≤ L ∧ a = 3 * 2 ^ (L - 1)) ∨
  (2 ≤ L ∧ ∃ u ≤ L - 2, a = 3 * 2 ^ (L - 1) + 2 ^ u) ∨
  (3 ≤ L ∧ ∃ u ≤ L - 3, a = 3 * 2 ^ (L - 1) + 3 * 2 ^ u) ∨
  (3 ≤ L ∧ a = 11 * 2 ^ (L - 3)) ∨
  (4 ≤ L ∧ a = 23 * 2 ^ (L - 4)) ∨
  (5 ≤ L ∧ a = 43 * 2 ^ (L - 5)) ∨
  (5 ≤ L ∧ a = 45 * 2 ^ (L - 5))

lemma goodHighAt_two_mul {L a : ℕ} (h : GoodHighAt L a) : GoodHighAt (L + 1) (2 * a) := by
  rcases h with h1 | ⟨hL, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩
  · left; rw [pow_succ']; omega
  · right; left; refine ⟨by omega, ?_⟩
    have : L + 1 - 1 = L - 1 + 1 := by omega
    rw [this, pow_succ]; ring
  · right; right; left; refine ⟨by omega, u + 1, by omega, ?_⟩
    have h1 : L + 1 - 1 = L - 1 + 1 := by omega
    rw [h1, pow_succ, pow_succ]; ring
  · right; right; right; left; refine ⟨by omega, u + 1, by omega, ?_⟩
    have h1 : L + 1 - 1 = L - 1 + 1 := by omega
    rw [h1, pow_succ, pow_succ]; ring
  · right; right; right; right; left; refine ⟨by omega, ?_⟩
    have : L + 1 - 3 = L - 3 + 1 := by omega
    rw [this, pow_succ]; ring
  · right; right; right; right; right; left; refine ⟨by omega, ?_⟩
    have : L + 1 - 4 = L - 4 + 1 := by omega
    rw [this, pow_succ]; ring
  · right; right; right; right; right; right; left; refine ⟨by omega, ?_⟩
    have : L + 1 - 5 = L - 5 + 1 := by omega
    rw [this, pow_succ]; ring
  · right; right; right; right; right; right; right; refine ⟨by omega, ?_⟩
    have : L + 1 - 5 = L - 5 + 1 := by omega
    rw [this, pow_succ]; ring

lemma goodHighAt_of_le_three_halves {L a : ℕ} (h : 2 * a ≤ 3 * 2 ^ L)
    (hcases : a = 2 ^ L ∨ (1 ≤ L ∧ a = 3 * 2 ^ (L - 1)) ∨ 3 * a < 4 * 2 ^ L) :
    GoodHighAt L a := by
  rcases hcases with rfl | h3 | hlt
  · left; have : 0 < 2 ^ L := Nat.pow_pos (by decide); omega
  · right; left; exact h3
  · left; exact hlt

lemma goodHighAt_le_15_8 {L a : ℕ} (h : GoodHighAt L a) : 8 * a ≤ 15 * 2 ^ L := by
  rcases h with h1 | ⟨hL, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩
  · omega
  · have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
    omega
  · have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
      exact pow2_shift (k := 2) (by omega)
    have hpow1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by exact pow2_shift (k := 1) (by omega)
    have hule : 2 ^ u ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) hu
    omega
  · have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
      exact pow2_shift (k := 3) (by omega)
    have hpow1 : 2 ^ (L - 1) = 4 * 2 ^ (L - 3) := by
      exact pow2_shift (k := 2) (by omega)
    have hule : 2 ^ u ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) hu
    omega
  · have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
      exact pow2_shift (k := 3) (by omega)
    omega
  · have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
      exact pow2_shift (k := 4) (by omega)
    omega
  · have hpow : 2 ^ L = 32 * 2 ^ (L - 5) := by
      exact pow2_shift (k := 5) (by omega)
    omega
  · have hpow : 2 ^ L = 32 * 2 ^ (L - 5) := by
      exact pow2_shift (k := 5) (by omega)
    omega

lemma goodHighAt_ge_8_5 {L a : ℕ} (h : GoodHighAt L a) (hge : 8 * 2 ^ L ≤ 5 * a) :
    (2 ≤ L ∧ a = 7 * 2 ^ (L - 2)) ∨
    (3 ≤ L ∧ a = 13 * 2 ^ (L - 3)) ∨
    (3 ≤ L ∧ a = 15 * 2 ^ (L - 3)) ∨
    (4 ≤ L ∧ a = 27 * 2 ^ (L - 4)) := by
  rcases h with h1 | ⟨hL, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩
  · omega
  · have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
    have hpos : 0 < 2 ^ (L - 1) := Nat.pow_pos (by decide)
    omega
  · have hpow1 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
    have h5u : 2 ^ (L - 1) ≤ 5 * 2 ^ u := by omega
    by_cases hu1 : u = L - 2
    · left; refine ⟨hL, ?_⟩
      have hpow2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by exact pow2_shift (k := 1) (by omega)
      rw [hu1, hpow2]; ring
    · by_cases hu2 : L ≥ 3 ∧ u = L - 3
      · right; left; refine ⟨hu2.1, ?_⟩
        have hpow3 : 2 ^ (L - 1) = 4 * 2 ^ (L - 3) := by
          exact pow2_shift (k := 2) (by omega)
        rw [hu2.2, hpow3]; ring
      · exfalso
        have hL4 : 4 ≤ L := by omega
        have hule : 2 ^ u ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow4 : 2 ^ (L - 1) = 8 * 2 ^ (L - 4) := by
          exact pow2_shift (k := 3) (by omega)
        have hpos : 0 < 2 ^ (L - 4) := Nat.pow_pos (by decide)
        omega
  · have hpow1 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
    have h15u : 2 ^ (L - 1) ≤ 15 * 2 ^ u := by omega
    by_cases hu1 : u = L - 3
    · right; right; left; refine ⟨hL, ?_⟩
      have hpow3 : 2 ^ (L - 1) = 4 * 2 ^ (L - 3) := by
        exact pow2_shift (k := 2) (by omega)
      rw [hu1, hpow3]; ring
    · by_cases hu2 : L ≥ 4 ∧ u = L - 4
      · right; right; right; refine ⟨hu2.1, ?_⟩
        have hpow4 : 2 ^ (L - 1) = 8 * 2 ^ (L - 4) := by
          exact pow2_shift (k := 3) (by omega)
        rw [hu2.2, hpow4]; ring
      · exfalso
        have hL5 : 5 ≤ L := by omega
        have hule : 2 ^ u ≤ 2 ^ (L - 5) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow5 : 2 ^ (L - 1) = 16 * 2 ^ (L - 5) := by
          exact pow2_shift (k := 4) (by omega)
        have hpos : 0 < 2 ^ (L - 5) := Nat.pow_pos (by decide)
        omega
  · have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
      exact pow2_shift (k := 3) (by omega)
    have hpos : 0 < 2 ^ (L - 3) := Nat.pow_pos (by decide)
    omega
  · have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
      exact pow2_shift (k := 4) (by omega)
    have hpos : 0 < 2 ^ (L - 4) := Nat.pow_pos (by decide)
    omega
  · have hpow : 2 ^ L = 32 * 2 ^ (L - 5) := by
      exact pow2_shift (k := 5) (by omega)
    have hpos : 0 < 2 ^ (L - 5) := Nat.pow_pos (by decide)
    omega
  · have hpow : 2 ^ L = 32 * 2 ^ (L - 5) := by
      exact pow2_shift (k := 5) (by omega)
    have hpos : 0 < 2 ^ (L - 5) := Nat.pow_pos (by decide)
    omega

lemma goodHighAt_ge_5_3 {L a : ℕ} (h : GoodHighAt L a) (hge : 5 * 2 ^ L ≤ 3 * a) :
    (2 ≤ L ∧ a = 7 * 2 ^ (L - 2)) ∨
    (3 ≤ L ∧ a = 15 * 2 ^ (L - 3)) ∨
    (4 ≤ L ∧ a = 27 * 2 ^ (L - 4)) := by
  have h85 : 8 * 2 ^ L ≤ 5 * a := by omega
  rcases goodHighAt_ge_8_5 h h85 with h1 | ⟨hL, rfl⟩ | h3 | h4
  · exact Or.inl h1
  · exfalso
    have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
      exact pow2_shift (k := 3) (by omega)
    have hpos : 0 < 2 ^ (L - 3) := Nat.pow_pos (by decide)
    omega
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

lemma goodHighAt_ge_16_9 {L a : ℕ} (h : GoodHighAt L a) (hge : 16 * 2 ^ L ≤ 9 * a) :
    3 ≤ L ∧ a = 15 * 2 ^ (L - 3) := by
  have h53 : 5 * 2 ^ L ≤ 3 * a := by omega
  rcases goodHighAt_ge_5_3 h h53 with ⟨hL, rfl⟩ | h2 | ⟨hL, rfl⟩
  · exfalso
    have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
      exact pow2_shift (k := 2) (by omega)
    have hpos : 0 < 2 ^ (L - 2) := Nat.pow_pos (by decide)
    omega
  · exact h2
  · exfalso
    have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
      exact pow2_shift (k := 4) (by omega)
    have hpos : 0 < 2 ^ (L - 4) := Nat.pow_pos (by decide)
    omega

lemma nu_three_mul_of_goodHighAt {L z : ℕ} (h : GoodHighAt L z) (hge : 4 * 2 ^ L ≤ 3 * z) :
    nu (3 * z) ≤ 4 := by
  rcases h with h1 | ⟨_, rfl⟩ | ⟨_, u, _, rfl⟩ | ⟨_, u, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · omega
  · have : 3 * (3 * 2 ^ (L - 1)) = 9 * 2 ^ (L - 1) := by ring
    rw [this, nu_mul_pow_two]; decide
  · have : 3 * (3 * 2 ^ (L - 1) + 2 ^ u) = 9 * 2 ^ (L - 1) + 3 * 2 ^ u := by ring
    rw [this]
    calc nu (9 * 2 ^ (L - 1) + 3 * 2 ^ u)
        ≤ nu (9 * 2 ^ (L - 1)) + nu (3 * 2 ^ u) := nu_add_le _ _
      _ = nu 9 + nu 3 := by rw [nu_mul_pow_two, nu_mul_pow_two]
      _ ≤ 4 := by decide
  · have : 3 * (3 * 2 ^ (L - 1) + 3 * 2 ^ u) = 9 * 2 ^ (L - 1) + 9 * 2 ^ u := by ring
    rw [this]
    calc nu (9 * 2 ^ (L - 1) + 9 * 2 ^ u)
        ≤ nu (9 * 2 ^ (L - 1)) + nu (9 * 2 ^ u) := nu_add_le _ _
      _ = nu 9 + nu 9 := by rw [nu_mul_pow_two, nu_mul_pow_two]
      _ ≤ 4 := by decide
  · have : 3 * (11 * 2 ^ (L - 3)) = 33 * 2 ^ (L - 3) := by ring
    rw [this, nu_mul_pow_two]; decide
  · have : 3 * (23 * 2 ^ (L - 4)) = 69 * 2 ^ (L - 4) := by ring
    rw [this, nu_mul_pow_two]; decide
  · have : 3 * (43 * 2 ^ (L - 5)) = 129 * 2 ^ (L - 5) := by ring
    rw [this, nu_mul_pow_two]; decide
  · have : 3 * (45 * 2 ^ (L - 5)) = 135 * 2 ^ (L - 5) := by ring
    rw [this, nu_mul_pow_two]; decide

/-- Unified d=2 lemma (handles both `a_{i-1} + a_{i-3}` and `2*a_{i-2} + a_{i-3}`). -/
lemma nu_add_of_goodHighAt_d2 {L x y : ℕ} (hL2 : 2 ≤ L)
    (hx1 : 2 ^ L ≤ x) (hx2 : x < 2 ^ (L + 1))
    (hy1 : 2 ^ (L - 2) ≤ y) (hy2 : y < 2 ^ (L - 1))
    (hnux : nu x ≤ 4) (hnuy : nu y ≤ 4)
    (hGx : GoodHighAt L x) (hGy : GoodHighAt (L - 2) y)
    (hxy4 : x ≤ 4 * y) (hsum : 2 ^ (L + 1) ≤ x + y) :
    nu (x + y) ≤ 4 := by
  by_cases hle7 : nu x + nu y ≤ 7
  · have hcarry := nu_add_d_carry L 2 x y hx1 hx2 (by omega) (by omega)
      (by rw [show L + 1 - 2 = L - 1 by omega]; exact hy2) hsum
    omega
  -- Otherwise nu x = 4 and nu y = 4
  have hnux4 : nu x = 4 := by omega
  have hnuy4 : nu y = 4 := by omega
  -- 5 * y ≥ 2^(L+1) = 8 * 2^(L-2)
  have h5y : 8 * 2 ^ (L - 2) ≤ 5 * y := by
    have hpow : 2 ^ (L + 1) = 8 * 2 ^ (L - 2) := by
      exact pow2_shift (k := 3) (by omega)
    omega
  -- Only y = 15 * 2^(L-5) or y = 27 * 2^(L-6) have nu y = 4
  have hy_cases : (5 ≤ L ∧ y = 15 * 2 ^ (L - 5)) ∨ (6 ≤ L ∧ y = 27 * 2 ^ (L - 6)) := by
    rcases goodHighAt_ge_8_5 hGy h5y with ⟨hL, hy⟩ | ⟨hL, hy⟩ | ⟨hL, hy⟩ | ⟨hL, hy⟩
    · rw [hy, nu_mul_pow_two] at hnuy4; norm_num [nu] at hnuy4
    · rw [hy, nu_mul_pow_two] at hnuy4; norm_num [nu] at hnuy4
    · left; refine ⟨by omega, ?_⟩; rw [hy]; congr 2
    · right; refine ⟨by omega, ?_⟩; rw [hy]; congr 2
  -- x > 3 * 2^(L-1) and nu x = 4 => x = 3 * 2^(L-1) + 3 * 2^u with u ≤ L - 3
  have hx_gt : 3 * 2 ^ (L - 1) < x := by
    have hpow : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
      exact pow2_shift (k := 2) (by omega)
    omega
  have hx_form : ∃ u ≤ L - 3, 3 ≤ L ∧ x = 3 * 2 ^ (L - 1) + 3 * 2 ^ u := by
    rcases hGx with h1 | ⟨_, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, u, hu, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩ | ⟨hL, rfl⟩
    · exfalso
      have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
      omega
    · omega
    · exfalso
      have hle : nu (3 * 2 ^ (L - 1) + 2 ^ u) ≤ 3 := by
        calc nu (3 * 2 ^ (L - 1) + 2 ^ u)
            ≤ nu (3 * 2 ^ (L - 1)) + nu (2 ^ u) := nu_add_le _ _
          _ = nu 3 + 1 := by rw [nu_mul_pow_two, nu_pow_two]
          _ = 3 := by decide
      omega
    · exact ⟨u, hu, hL, rfl⟩
    · exfalso
      have hpow : 2 ^ (L - 1) = 4 * 2 ^ (L - 3) := by
        exact pow2_shift (k := 2) (by omega)
      omega
    · exfalso
      have hpow : 2 ^ (L - 1) = 8 * 2 ^ (L - 4) := by
        exact pow2_shift (k := 3) (by omega)
      omega
    · exfalso
      have hpow : 2 ^ (L - 1) = 16 * 2 ^ (L - 5) := by
        exact pow2_shift (k := 4) (by omega)
      omega
    · exfalso
      have hpow : 2 ^ (L - 1) = 16 * 2 ^ (L - 5) := by
        exact pow2_shift (k := 4) (by omega)
      omega
  obtain ⟨u, hu, _, rfl⟩ := hx_form
  rcases hy_cases with ⟨hL5, rfl⟩ | ⟨hL6, rfl⟩
  · -- y = 15 * 2^(L-5)
    have hpow1 : 2 ^ (L - 1) = 16 * 2 ^ (L - 5) := by
      exact pow2_shift (k := 4) (by omega)
    have hpow2 : 2 ^ (L + 1) = 64 * 2 ^ (L - 5) := by
      exact pow2_shift (k := 6) (by omega)
    have h3u : 2 ^ (L - 5) ≤ 3 * 2 ^ u := by omega
    by_cases h1 : u = L - 3
    · have hu_eq : 2 ^ u = 4 * 2 ^ (L - 5) := by
        rw [h1]; exact pow2_shift (k := 2) (by omega)
      have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 15 * 2 ^ (L - 5) = 75 * 2 ^ (L - 5) := by
        rw [hpow1, hu_eq]; ring
      rw [heq, nu_mul_pow_two]; decide
    · by_cases h2 : u = L - 4
      · have hu_eq : 2 ^ u = 2 * 2 ^ (L - 5) := by
          rw [h2]; exact pow2_shift (k := 1) (by omega)
        have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 15 * 2 ^ (L - 5) = 69 * 2 ^ (L - 5) := by
          rw [hpow1, hu_eq]; ring
        rw [heq, nu_mul_pow_two]; decide
      · by_cases h3 : u = L - 5
        · have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 15 * 2 ^ (L - 5) = 66 * 2 ^ (L - 5) := by
            rw [hpow1, h3]; ring
          rw [heq, nu_mul_pow_two]; decide
        · by_cases h4 : L ≥ 6 ∧ u = L - 6
          · have hpow5 : 2 ^ (L - 5) = 2 * 2 ^ (L - 6) := by exact pow2_shift (k := 1) (by omega)
            have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 15 * 2 ^ (L - 5) = 129 * 2 ^ (L - 6) := by
              rw [hpow1, h4.2, hpow5]; ring
            rw [heq, nu_mul_pow_two]; decide
          · exfalso
            have hL7 : 7 ≤ L := by omega
            have hule : 2 ^ u ≤ 2 ^ (L - 7) := Nat.pow_le_pow_right (by decide) (by omega)
            have hpow5 : 2 ^ (L - 5) = 4 * 2 ^ (L - 7) := by
              exact pow2_shift (k := 2) (by omega)
            have hpos : 0 < 2 ^ (L - 7) := Nat.pow_pos (by decide)
            omega
  · -- y = 27 * 2^(L-6)
    have hpow1 : 2 ^ (L - 1) = 32 * 2 ^ (L - 6) := by
      exact pow2_shift (k := 5) (by omega)
    have hpow2 : 2 ^ (L + 1) = 128 * 2 ^ (L - 6) := by
      exact pow2_shift (k := 7) (by omega)
    have h3u : 5 * 2 ^ (L - 6) ≤ 3 * 2 ^ u := by omega
    by_cases h1 : u = L - 3
    · have hu_eq : 2 ^ u = 8 * 2 ^ (L - 6) := by
        rw [h1]; exact pow2_shift (k := 3) (by omega)
      have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 27 * 2 ^ (L - 6) = 147 * 2 ^ (L - 6) := by
        rw [hpow1, hu_eq]; ring
      rw [heq, nu_mul_pow_two]; decide
    · by_cases h2 : u = L - 4
      · have hu_eq : 2 ^ u = 4 * 2 ^ (L - 6) := by
          rw [h2]; exact pow2_shift (k := 2) (by omega)
        have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 27 * 2 ^ (L - 6) = 135 * 2 ^ (L - 6) := by
          rw [hpow1, hu_eq]; ring
        rw [heq, nu_mul_pow_two]; decide
      · by_cases h3 : u = L - 5
        · have hu_eq : 2 ^ u = 2 * 2 ^ (L - 6) := by
            rw [h3]; exact pow2_shift (k := 1) (by omega)
          have heq : 3 * 2 ^ (L - 1) + 3 * 2 ^ u + 27 * 2 ^ (L - 6) = 129 * 2 ^ (L - 6) := by
            rw [hpow1, hu_eq]; ring
          rw [heq, nu_mul_pow_two]; decide
        · exfalso
          have hule : 2 ^ u ≤ 2 ^ (L - 6) := Nat.pow_le_pow_right (by decide) (by omega)
          have hpos : 0 < 2 ^ (L - 6) := Nat.pow_pos (by decide)
          omega

/-- GoodHighAt for step `i ≥ t2 + 2` when adding `x = a (i - 1)` and `y = a (i - 2)`. -/
lemma goodHighAt_add_step_ge2 {L x y : ℕ} (hL1 : 1 ≤ L)
    (hxy2 : x ≤ 2 * y) (hGx : GoodHighAt L x) (hGy : GoodHighAt (L - 1) y) :
    GoodHighAt (L + 1) (x + y) := by
  by_cases hlt : 3 * (x + y) < 4 * 2 ^ (L + 1)
  · left; exact hlt
  -- 9 * y ≥ 3 * (x + y) ≥ 4 * 2^(L+1) = 16 * 2^(L-1)
  have h9y : 16 * 2 ^ (L - 1) ≤ 9 * y := by
    have hpow : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
      exact pow2_shift (k := 2) (by omega)
    omega
  obtain ⟨hL4', hy⟩ := goodHighAt_ge_16_9 hGy h9y
  have hL4 : 4 ≤ L := by omega
  have hy' : y = 15 * 2 ^ (L - 4) := by rw [hy]; congr 2
  -- 3 * x ≥ 4 * 2^(L+1) - 3 * y = (128 - 45) * 2^(L-4) = 83 * 2^(L-4) > 5 * 2^L = 80 * 2^(L-4)
  have hpowL : 2 ^ L = 16 * 2 ^ (L - 4) := by
    exact pow2_shift (k := 4) (by omega)
  have hpowL1 : 2 ^ (L + 1) = 32 * 2 ^ (L - 4) := by
    exact pow2_shift (k := 5) (by omega)
  have h53 : 5 * 2 ^ L ≤ 3 * x := by omega
  rcases goodHighAt_ge_5_3 hGx h53 with ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, hx⟩
  · -- x = 7 * 2^(L-2) = 28 * 2^(L-4) -> x + y = 43 * 2^(L-4)
    right; right; right; right; right; right; left
    refine ⟨by omega, ?_⟩
    have hpow2 : 2 ^ (L - 2) = 4 * 2 ^ (L - 4) := by
      exact pow2_shift (k := 2) (by omega)
    have hsub : L + 1 - 5 = L - 4 := by omega
    rw [hx, hy', hpow2, hsub]; ring
  · -- x = 15 * 2^(L-3) = 30 * 2^(L-4) -> x + y = 45 * 2^(L-4)
    right; right; right; right; right; right; right
    refine ⟨by omega, ?_⟩
    have hpow3 : 2 ^ (L - 3) = 2 * 2 ^ (L - 4) := by exact pow2_shift (k := 1) (by omega)
    have hsub : L + 1 - 5 = L - 4 := by omega
    rw [hx, hy', hpow3, hsub]; ring
  · -- x = 27 * 2^(L-4): 3 * 27 = 81 < 83, contradiction!
    exfalso
    have hpos : 0 < 2 ^ (L - 4) := Nat.pow_pos (by decide)
    omega

/-- GoodHighAt for `x + 2^L` when `GoodHighAt L x`. -/
lemma goodHighAt_add_pow {L x : ℕ} (hGx : GoodHighAt L x) :
    GoodHighAt (L + 1) (x + 2 ^ L) := by
  by_cases hlt : 3 * (x + 2 ^ L) < 4 * 2 ^ (L + 1)
  · left; exact hlt
  have h53 : 5 * 2 ^ L ≤ 3 * x := by rw [pow_succ'] at hlt; omega
  rcases goodHighAt_ge_5_3 hGx h53 with ⟨hL2, rfl⟩ | ⟨hL3, rfl⟩ | ⟨hL4, rfl⟩
  · right; right; right; right; left; refine ⟨by omega, ?_⟩
    have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
      exact pow2_shift (k := 2) (by omega)
    have hsub : L + 1 - 3 = L - 2 := by omega
    rw [hpow, hsub]; ring
  · right; right; right; right; right; left; refine ⟨by omega, ?_⟩
    have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
      exact pow2_shift (k := 3) (by omega)
    have hsub : L + 1 - 4 = L - 3 := by omega
    rw [hpow, hsub]; ring
  · right; right; right; right; right; right; left; refine ⟨by omega, ?_⟩
    have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
      exact pow2_shift (k := 4) (by omega)
    have hsub : L + 1 - 5 = L - 4 := by omega
    rw [hpow, hsub]; ring

/-- Scaling down by 2 preserves `GoodHighAt`. -/
lemma goodHighAt_of_two_mul {L a : ℕ} (h : GoodHighAt (L + 1) (2 * a)) : GoodHighAt L a := by
  rcases h with h1 | ⟨hL, heq⟩ | ⟨hL, u, hu, heq⟩ | ⟨hL, u, hu, heq⟩ | ⟨hL, heq⟩ | ⟨hL, heq⟩ | ⟨hL, heq⟩ | ⟨hL, heq⟩
  · left; rw [pow_succ'] at h1; omega
  · right; left
    have hL1 : 1 ≤ L := by
      by_contra h0
      have : L = 0 := by omega
      subst this; simp at heq; omega
    refine ⟨hL1, ?_⟩
    have hpow : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
    omega
  · right; right; left
    have hL2 : 2 ≤ L := by
      by_contra h0
      have hLle : L ≤ 1 := by omega
      have hL1 : L = 1 := by omega
      subst hL1
      have hu0 : u = 0 := by omega
      subst hu0; simp at heq; omega
    have hu1 : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      subst hu0
      have hpow : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
      omega
    refine ⟨hL2, u - 1, by omega, ?_⟩
    have hpow1 : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
    have hpow2 : 2 ^ u = 2 * 2 ^ (u - 1) := pow2_shift (k := 1) (by omega)
    omega
  · right; right; right; left
    have hL3 : 3 ≤ L := by
      by_contra h0
      have hL2 : L = 2 := by omega
      subst hL2
      have hu0 : u = 0 := by omega
      subst hu0; simp at heq; omega
    have hu1 : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      subst hu0
      have hpow : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
      omega
    refine ⟨hL3, u - 1, by omega, ?_⟩
    have hpow1 : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
    have hpow2 : 2 ^ u = 2 * 2 ^ (u - 1) := pow2_shift (k := 1) (by omega)
    omega
  · right; right; right; right; left
    have hL3 : 3 ≤ L := by
      by_contra h0
      have hL2 : L = 2 := by omega
      subst hL2; simp at heq; omega
    refine ⟨hL3, ?_⟩
    have hpow : 2 ^ (L + 1 - 3) = 2 * 2 ^ (L - 3) := pow2_shift (k := 1) (by omega)
    omega
  · right; right; right; right; right; left
    have hL4 : 4 ≤ L := by
      by_contra h0
      have hL3 : L = 3 := by omega
      subst hL3; simp at heq; omega
    refine ⟨hL4, ?_⟩
    have hpow : 2 ^ (L + 1 - 4) = 2 * 2 ^ (L - 4) := pow2_shift (k := 1) (by omega)
    omega
  · right; right; right; right; right; right; left
    have hL5 : 5 ≤ L := by
      by_contra h0
      have hL4 : L = 4 := by omega
      subst hL4; simp at heq; omega
    refine ⟨hL5, ?_⟩
    have hpow : 2 ^ (L + 1 - 5) = 2 * 2 ^ (L - 5) := pow2_shift (k := 1) (by omega)
    omega
  · right; right; right; right; right; right; right
    have hL5 : 5 ≤ L := by
      by_contra h0
      have hL4 : L = 4 := by omega
      subst hL4; simp at heq; omega
    refine ⟨hL5, ?_⟩
    have hpow : 2 ^ (L + 1 - 5) = 2 * 2 ^ (L - 5) := pow2_shift (k := 1) (by omega)
    omega

lemma goodHighAt_of_mul_pow_two {L k a : ℕ} (h : GoodHighAt (L + k) (a * 2 ^ k)) : GoodHighAt L a := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply goodHighAt_of_two_mul
    have h1 : L + k + 1 = L + (k + 1) := by omega
    have h2 : 2 * (a * 2 ^ k) = a * 2 ^ (k + 1) := by rw [pow_succ]; ring
    rwa [h1, h2]

lemma goodHighAt_mul_pow_two {L k a : ℕ} (h : GoodHighAt L a) : GoodHighAt (L + k) (a * 2 ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 : L + (k + 1) = (L + k) + 1 := by omega
    have h2 : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ]; ring
    rw [h1, h2]
    exact goodHighAt_two_mul ih

/-- Constant-time boolean test for `GoodHighAt 7 n` (no powers, no loops). -/
def goodHigh7 (n : ℕ) : Bool :=
  decide (n ≤ 170) ||
  n == 172 || n == 176 || n == 180 || n == 184 ||
  n == 192 || n == 193 || n == 194 || n == 195 || n == 196 ||
  n == 198 || n == 200 || n == 204 || n == 208 || n == 216 ||
  n == 224 || n == 240

lemma goodHigh7_sound (n : ℕ) (h : goodHigh7 n = true) : GoodHighAt 7 n := by
  unfold goodHigh7 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((((((((((((((h | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · left; omega
  · right; right; right; right; right; right; left; exact ⟨by decide, by decide⟩
  · right; right; right; right; left; exact ⟨by decide, by decide⟩
  · right; right; right; right; right; right; right; exact ⟨by decide, by decide⟩
  · right; right; right; right; right; left; exact ⟨by decide, by decide⟩
  · right; left; exact ⟨by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 0, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 1, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 0, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 2, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 1, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 3, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 2, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 4, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 3, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 5, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 4, by decide, by decide⟩

/-- Constant-time boolean test for `GoodHighAt 8 n` (no powers, no loops). -/
def goodHigh8 (n : ℕ) : Bool :=
  decide (n ≤ 341) ||
  n == 344 || n == 352 || n == 360 || n == 368 ||
  n == 384 || n == 385 || n == 386 || n == 387 || n == 388 ||
  n == 390 || n == 392 || n == 396 || n == 400 || n == 408 ||
  n == 416 || n == 432 || n == 448 || n == 480

lemma goodHigh8_sound (n : ℕ) (h : goodHigh8 n = true) : GoodHighAt 8 n := by
  unfold goodHigh8 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((((((((((((((((((h | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · left; omega
  · right; right; right; right; right; right; left; exact ⟨by decide, by decide⟩
  · right; right; right; right; left; exact ⟨by decide, by decide⟩
  · right; right; right; right; right; right; right; exact ⟨by decide, by decide⟩
  · right; right; right; right; right; left; exact ⟨by decide, by decide⟩
  · right; left; exact ⟨by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 0, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 1, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 0, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 2, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 1, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 3, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 2, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 4, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 3, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 5, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 4, by decide, by decide⟩
  · right; right; left; exact ⟨by decide, 6, by decide, by decide⟩
  · right; right; right; left; exact ⟨by decide, 5, by decide, by decide⟩

def smallCoeff : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 17

def pow2Fin8 : Fin 8 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 16
  | ⟨5, _⟩ => 32
  | ⟨6, _⟩ => 64
  | ⟨7, _⟩ => 128

lemma pow2Fin8_eq (s : Fin 8) : pow2Fin8 s = 2 ^ s.val := by
  fin_cases s <;> rfl

def checkSmallPair7 (i1 i2 : Fin 5) (s1 s2 : Fin 8) : Bool :=
  let c1 := smallCoeff i1
  let c2 := smallCoeff i2
  let x := c1 * pow2Fin8 s1
  let y := c2 * pow2Fin8 s2
  let bad :=
    ((c1 == 3 && c2 == 5 && decide (128 ≤ x)) || (c2 == 3 && c1 == 5 && decide (128 ≤ y))) ||
    ((c1 == 3 && c2 == 9 && decide (128 ≤ x)) || (c2 == 3 && c1 == 9 && decide (128 ≤ y))) ||
    ((c1 == 3 && c2 == 17) || (c2 == 3 && c1 == 17)) ||
    ((c1 == 5 && c2 == 17) || (c2 == 5 && c1 == 17)) ||
    ((c1 == 5 && c2 == 9 && decide (128 ≤ x)) || (c2 == 5 && c1 == 9 && decide (128 ≤ y))) ||
    ((c1 == 9 && c2 == 17 && decide (128 ≤ x)) || (c2 == 9 && c1 == 17 && decide (128 ≤ y)))
  bad || !decide (x + y < 256) || goodHigh7 (x + y)

lemma checkSmallPair7_all :
    (List.finRange 5).all (fun i1 =>
      (List.finRange 5).all (fun i2 =>
        (List.finRange 8).all (fun s1 =>
          (List.finRange 8).all (fun s2 => checkSmallPair7 i1 i2 s1 s2)))) = true := by
  decide

lemma small_pair7_table :
    ∀ (i1 i2 : Fin 5) (s1 s2 : Fin 8),
      let c1 := smallCoeff i1
      let c2 := smallCoeff i2
      let x := c1 * 2 ^ s1.val
      let y := c2 * 2 ^ s2.val
      ¬ ((c1 = 3 ∧ c2 = 5 ∧ 128 ≤ x) ∨ (c2 = 3 ∧ c1 = 5 ∧ 128 ≤ y)) →
      ¬ ((c1 = 3 ∧ c2 = 9 ∧ 128 ≤ x) ∨ (c2 = 3 ∧ c1 = 9 ∧ 128 ≤ y)) →
      ¬ ((c1 = 3 ∧ c2 = 17) ∨ (c2 = 3 ∧ c1 = 17)) →
      ¬ ((c1 = 5 ∧ c2 = 17) ∨ (c2 = 5 ∧ c1 = 17)) →
      ¬ ((c1 = 5 ∧ c2 = 9 ∧ 128 ≤ x) ∨ (c2 = 5 ∧ c1 = 9 ∧ 128 ≤ y)) →
      ¬ ((c1 = 9 ∧ c2 = 17 ∧ 128 ≤ x) ∨ (c2 = 9 ∧ c1 = 17 ∧ 128 ≤ y)) →
      x + y < 256 →
      GoodHighAt 7 (x + y) := by
  intro i1 i2 s1 s2 c1 c2 x y h35 h39 h317 h517 h59 h917 hlt
  have hall := checkSmallPair7_all
  simp only [List.all_eq_true] at hall
  have h := hall i1 (List.mem_finRange i1) i2 (List.mem_finRange i2)
    s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
  unfold checkSmallPair7 at h
  rw [pow2Fin8_eq s1, pow2Fin8_eq s2] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  dsimp only [c1, c2, x, y] at h35 h39 h317 h517 h59 h917 hlt ⊢
  apply goodHigh7_sound
  rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | hgood
  · exfalso; exact h35 (by rcases h1 with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩ <;> [exact Or.inl ⟨a, b, c⟩; exact Or.inr ⟨a, b, c⟩])
  · exfalso; exact h39 (by rcases h2 with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩ <;> [exact Or.inl ⟨a, b, c⟩; exact Or.inr ⟨a, b, c⟩])
  · exfalso; exact h317 h3
  · exfalso; exact h517 h4
  · exfalso; exact h59 (by rcases h5 with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩ <;> [exact Or.inl ⟨a, b, c⟩; exact Or.inr ⟨a, b, c⟩])
  · exfalso; exact h917 (by rcases h6 with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩ <;> [exact Or.inl ⟨a, b, c⟩; exact Or.inr ⟨a, b, c⟩])
  · exfalso; exact h7 hlt
  · exact hgood

def checkSmallTriple7_0 (i1 i2 : Fin 5) (s1 s2 : Fin 8) : Bool :=
  let c1 := smallCoeff i1
  let c2 := smallCoeff i2
  let x := c1 * pow2Fin8 s1
  let y := c2 * pow2Fin8 s2
  !((c1 == 1 || c1 == 3 || c1 == 5) && (c2 == 1 || c2 == 3 || c2 == 5) &&
    (!(c1 == 3) || decide (x < 128)) && (!(c2 == 3) || decide (y < 128)) &&
    decide (x + y < 256)) ||
  goodHigh8 (x + y + 160)

def checkSmallTriple7_1 (i1 i2 : Fin 5) (s1 s2 : Fin 8) : Bool :=
  let c1 := smallCoeff i1
  let c2 := smallCoeff i2
  let x := c1 * pow2Fin8 s1
  let y := c2 * pow2Fin8 s2
  !((((c1 == 1 || c1 == 3 || c1 == 9) && (c2 == 1 || c2 == 3 || c2 == 9)) ||
     ((c1 == 1 || c1 == 5 || c1 == 9) && (c2 == 1 || c2 == 5 || c2 == 9))) &&
    (!(c1 == 3) || decide (x < 128)) && (!(c2 == 3) || decide (y < 128)) &&
    (!(c1 == 5) || decide (x < 128)) && (!(c2 == 5) || decide (y < 128)) &&
    decide (x + y < 256)) ||
  goodHigh8 (x + y + 144)

def checkSmallTriple7_2 (i1 i2 : Fin 5) (s1 s2 : Fin 8) : Bool :=
  let c1 := smallCoeff i1
  let c2 := smallCoeff i2
  let x := c1 * pow2Fin8 s1
  let y := c2 * pow2Fin8 s2
  !((c1 == 1 || c1 == 9 || c1 == 17) && (c2 == 1 || c2 == 9 || c2 == 17) &&
    (!(c1 == 9) || decide (x < 128)) && (!(c2 == 9) || decide (y < 128)) &&
    decide (x + y < 256)) ||
  goodHigh8 (x + y + 136)

lemma checkSmallTriple7_0_all :
    (List.finRange 5).all (fun i1 => (List.finRange 5).all (fun i2 =>
      (List.finRange 8).all (fun s1 => (List.finRange 8).all (fun s2 =>
        checkSmallTriple7_0 i1 i2 s1 s2)))) = true := by decide

lemma checkSmallTriple7_1_all :
    (List.finRange 5).all (fun i1 => (List.finRange 5).all (fun i2 =>
      (List.finRange 8).all (fun s1 => (List.finRange 8).all (fun s2 =>
        checkSmallTriple7_1 i1 i2 s1 s2)))) = true := by decide

lemma checkSmallTriple7_2_all :
    (List.finRange 5).all (fun i1 => (List.finRange 5).all (fun i2 =>
      (List.finRange 8).all (fun s1 => (List.finRange 8).all (fun s2 =>
        checkSmallTriple7_2 i1 i2 s1 s2)))) = true := by decide

lemma small_triple7_table :
    ∀ (i1 i2 : Fin 5) (s1 s2 : Fin 8),
      let c1 := smallCoeff i1
      let c2 := smallCoeff i2
      let x := c1 * 2 ^ s1.val
      let y := c2 * 2 ^ s2.val
      (((c1 = 1 ∨ c1 = 3 ∨ c1 = 5) ∧ (c2 = 1 ∨ c2 = 3 ∨ c2 = 5) ∧
          (c1 = 3 → x < 128) ∧ (c2 = 3 → y < 128) ∧ x + y < 256 →
          GoodHighAt 8 (x + y + 160)) ∧
       ((((c1 = 1 ∨ c1 = 3 ∨ c1 = 9) ∧ (c2 = 1 ∨ c2 = 3 ∨ c2 = 9)) ∨
         ((c1 = 1 ∨ c1 = 5 ∨ c1 = 9) ∧ (c2 = 1 ∨ c2 = 5 ∨ c2 = 9))) ∧
          (c1 = 3 → x < 128) ∧ (c2 = 3 → y < 128) ∧
          (c1 = 5 → x < 128) ∧ (c2 = 5 → y < 128) ∧ x + y < 256 →
          GoodHighAt 8 (x + y + 144)) ∧
       ((c1 = 1 ∨ c1 = 9 ∨ c1 = 17) ∧ (c2 = 1 ∨ c2 = 9 ∨ c2 = 17) ∧
          (c1 = 9 → x < 128) ∧ (c2 = 9 → y < 128) ∧ x + y < 256 →
          GoodHighAt 8 (x + y + 136))) := by
  intro i1 i2 s1 s2 c1 c2 x y
  have h0 := checkSmallTriple7_0_all
  have h1 := checkSmallTriple7_1_all
  have h2 := checkSmallTriple7_2_all
  simp only [List.all_eq_true] at h0 h1 h2
  have hp0 := h0 i1 (List.mem_finRange i1) i2 (List.mem_finRange i2) s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
  have hp1 := h1 i1 (List.mem_finRange i1) i2 (List.mem_finRange i2) s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
  have hp2 := h2 i1 (List.mem_finRange i1) i2 (List.mem_finRange i2) s1 (List.mem_finRange s1) s2 (List.mem_finRange s2)
  unfold checkSmallTriple7_0 at hp0
  unfold checkSmallTriple7_1 at hp1
  unfold checkSmallTriple7_2 at hp2
  rw [pow2Fin8_eq s1, pow2Fin8_eq s2] at hp0 hp1 hp2
  dsimp only at hp0 hp1 hp2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hc1, hc2, h3x, h3y, hlt⟩
    apply goodHigh8_sound
    have hP : (((c1 == 1 || c1 == 3 || c1 == 5) && (c2 == 1 || c2 == 3 || c2 == 5) &&
        (!(c1 == 3) || decide (x < 128)) && (!(c2 == 3) || decide (y < 128)) &&
        decide (x + y < 256))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        beq_eq_false_iff_ne, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hlt⟩
      · rcases hc1 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
      · rcases hc2 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
      · exact if h : c1 = 3 then Or.inr (h3x h) else Or.inl h
      · exact if h : c2 = 3 then Or.inr (h3y h) else Or.inl h
    dsimp only [c1, c2, x, y] at hP ⊢
    rw [hP] at hp0
    simpa using hp0
  · rintro ⟨hc12, h3x, h3y, h5x, h5y, hlt⟩
    apply goodHigh8_sound
    have hP : (((((c1 == 1 || c1 == 3 || c1 == 9) && (c2 == 1 || c2 == 3 || c2 == 9)) ||
        ((c1 == 1 || c1 == 5 || c1 == 9) && (c2 == 1 || c2 == 5 || c2 == 9))) &&
        (!(c1 == 3) || decide (x < 128)) && (!(c2 == 3) || decide (y < 128)) &&
        (!(c1 == 5) || decide (x < 128)) && (!(c2 == 5) || decide (y < 128)) &&
        decide (x + y < 256))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        beq_eq_false_iff_ne, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hlt⟩
      · rcases hc12 with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · left; constructor
          · rcases hc1 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
          · rcases hc2 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
        · right; constructor
          · rcases hc1 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
          · rcases hc2 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
      · exact if h : c1 = 3 then Or.inr (h3x h) else Or.inl h
      · exact if h : c2 = 3 then Or.inr (h3y h) else Or.inl h
      · exact if h : c1 = 5 then Or.inr (h5x h) else Or.inl h
      · exact if h : c2 = 5 then Or.inr (h5y h) else Or.inl h
    dsimp only [c1, c2, x, y] at hP ⊢
    rw [hP] at hp1
    simpa using hp1
  · rintro ⟨hc1, hc2, h9x, h9y, hlt⟩
    apply goodHigh8_sound
    have hP : (((c1 == 1 || c1 == 9 || c1 == 17) && (c2 == 1 || c2 == 9 || c2 == 17) &&
        (!(c1 == 9) || decide (x < 128)) && (!(c2 == 9) || decide (y < 128)) &&
        decide (x + y < 256))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        beq_eq_false_iff_ne, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hlt⟩
      · rcases hc1 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
      · rcases hc2 with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]
      · exact if h : c1 = 9 then Or.inr (h9x h) else Or.inl h
      · exact if h : c2 = 9 then Or.inr (h9y h) else Or.inl h
    dsimp only [c1, c2, x, y] at hP ⊢
    rw [hP] at hp2
    simpa using hp2

lemma small_coeff_index {c : ℕ} (hc : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 9 ∨ c = 17) :
    ∃ i : Fin 5, smallCoeff i = c := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩
  · exact ⟨⟨3, by decide⟩, rfl⟩
  · exact ⟨⟨4, by decide⟩, rfl⟩

lemma small_coeff_ub_5_4 {L c e : ℕ}
    (hc : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 9 ∨ c = 17)
    (hlt : c * 2 ^ e < 2 ^ (L + 1))
    (hne3 : ¬ (c = 3 ∧ 1 ≤ L ∧ e = L - 1)) :
    4 * (c * 2 ^ e) ≤ 5 * 2 ^ L := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have : e ≤ L := by
      by_contra h
      have : 2 ^ (L + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 2 ^ e ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) this
    omega
  · by_cases hL2 : L < 2
    · have : e = 0 := by
        by_contra h
        have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        by_cases hL0 : L = 0
        · subst hL0; omega
        · have hL1 : L = 1 := by omega
          subst hL1
          have : 2 ^ 2 ≤ 2 ^ e := by
            by_cases he1 : e = 1
            · exfalso; exact hne3 ⟨rfl, by omega, by omega⟩
            · exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
      subst this
      by_cases hL0 : L = 0
      · subst hL0; omega
      · exfalso; exact hne3 ⟨rfl, by omega, by omega⟩
    · have he : e ≤ L - 2 := by
        by_contra h
        by_cases he1 : e = L - 1
        · exact hne3 ⟨rfl, by omega, he1⟩
        · have : 2 ^ L ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ'] at hlt; omega
      have hle : 2 ^ e ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) he
      have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := pow2_shift (k := 2) (by omega)
      omega
  · by_cases hL2 : L < 2
    · exfalso
      have : 2 ^ (L + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      omega
    · have he : e ≤ L - 2 := by
        by_contra h
        have : 2 ^ (L - 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := pow2_shift (k := 2) (by omega)
        omega
      have hle : 2 ^ e ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) he
      have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := pow2_shift (k := 2) (by omega)
      omega
  · by_cases hL3 : L < 3
    · exfalso
      have : 2 ^ (L + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      omega
    · have he : e ≤ L - 3 := by
        by_contra h
        have : 2 ^ (L - 2) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (L + 1) = 8 * 2 ^ (L - 2) := pow2_shift (k := 3) (by omega)
        omega
      have hle : 2 ^ e ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) he
      have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := pow2_shift (k := 3) (by omega)
      omega
  · by_cases hL4 : L < 4
    · exfalso
      have : 2 ^ (L + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      omega
    · have he : e ≤ L - 4 := by
        by_contra h
        have : 2 ^ (L - 3) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (L + 1) = 16 * 2 ^ (L - 3) := pow2_shift (k := 4) (by omega)
        omega
      have hle : 2 ^ e ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right (by decide) he
      have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := pow2_shift (k := 4) (by omega)
      omega

/-- GoodHighAt for sums of two numbers of the form `c * 2^e` with `c ∈ {1,3,5,9,17}`. -/
lemma goodHighAt_small_pair {L c1 c2 e1 e2 : ℕ}
    (hc1 : c1 = 1 ∨ c1 = 3 ∨ c1 = 5 ∨ c1 = 9 ∨ c1 = 17)
    (hc2 : c2 = 1 ∨ c2 = 3 ∨ c2 = 5 ∨ c2 = 9 ∨ c2 = 17)
    (hno35 : ¬ ((c1 = 3 ∧ c2 = 5 ∧ 2 ^ L ≤ 3 * 2 ^ e1) ∨ (c2 = 3 ∧ c1 = 5 ∧ 2 ^ L ≤ 3 * 2 ^ e2)))
    (hno39 : ¬ ((c1 = 3 ∧ c2 = 9 ∧ 2 ^ L ≤ 3 * 2 ^ e1) ∨ (c2 = 3 ∧ c1 = 9 ∧ 2 ^ L ≤ 3 * 2 ^ e2)))
    (hno317 : ¬ ((c1 = 3 ∧ c2 = 17) ∨ (c2 = 3 ∧ c1 = 17)))
    (hno517 : ¬ ((c1 = 5 ∧ c2 = 17) ∨ (c2 = 5 ∧ c1 = 17)))
    (hno59 : ¬ ((c1 = 5 ∧ c2 = 9 ∧ 2 ^ L ≤ 5 * 2 ^ e1) ∨ (c2 = 5 ∧ c1 = 9 ∧ 2 ^ L ≤ 5 * 2 ^ e2)))
    (hno917 : ¬ ((c1 = 9 ∧ c2 = 17 ∧ 2 ^ L ≤ 9 * 2 ^ e1) ∨ (c2 = 9 ∧ c1 = 17 ∧ 2 ^ L ≤ 9 * 2 ^ e2)))
    (hsum_lt : c1 * 2 ^ e1 + c2 * 2 ^ e2 < 2 ^ (L + 1)) :
    GoodHighAt L (c1 * 2 ^ e1 + c2 * 2 ^ e2) := by
  -- First reduce to 7 ≤ L by scaling up with 2^(7 - L)!
  suffices h7 : ∀ L e1 e2, 7 ≤ L →
      ¬ ((c1 = 3 ∧ c2 = 5 ∧ 2 ^ L ≤ 3 * 2 ^ e1) ∨ (c2 = 3 ∧ c1 = 5 ∧ 2 ^ L ≤ 3 * 2 ^ e2)) →
      ¬ ((c1 = 3 ∧ c2 = 9 ∧ 2 ^ L ≤ 3 * 2 ^ e1) ∨ (c2 = 3 ∧ c1 = 9 ∧ 2 ^ L ≤ 3 * 2 ^ e2)) →
      ¬ ((c1 = 5 ∧ c2 = 9 ∧ 2 ^ L ≤ 5 * 2 ^ e1) ∨ (c2 = 5 ∧ c1 = 9 ∧ 2 ^ L ≤ 5 * 2 ^ e2)) →
      ¬ ((c1 = 9 ∧ c2 = 17 ∧ 2 ^ L ≤ 9 * 2 ^ e1) ∨ (c2 = 9 ∧ c1 = 17 ∧ 2 ^ L ≤ 9 * 2 ^ e2)) →
      c1 * 2 ^ e1 + c2 * 2 ^ e2 < 2 ^ (L + 1) →
      GoodHighAt L (c1 * 2 ^ e1 + c2 * 2 ^ e2) by
    by_cases hL7 : 7 ≤ L
    · exact h7 L e1 e2 hL7 hno35 hno39 hno59 hno917 hsum_lt
    · set k := 7 - L
      apply goodHighAt_of_mul_pow_two (k := k)
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have heq : (c1 * 2 ^ e1 + c2 * 2 ^ e2) * 2 ^ k = c1 * 2 ^ (e1 + k) + c2 * 2 ^ (e2 + k) := by
        rw [pow_add, pow_add]; ring
      rw [heq]
      have hscale : ∀ c e, 2 ^ (L + k) ≤ c * 2 ^ (e + k) → 2 ^ L ≤ c * 2 ^ e := by
        intro c e hle
        rw [pow_add, pow_add, ← mul_assoc] at hle
        exact Nat.le_of_mul_le_mul_right hle hpos
      apply h7 (L + k) (e1 + k) (e2 + k) (by omega)
      · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩)
        · exact hno35 (Or.inl ⟨a, b, hscale 3 e1 h⟩)
        · exact hno35 (Or.inr ⟨a, b, hscale 3 e2 h⟩)
      · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩)
        · exact hno39 (Or.inl ⟨a, b, hscale 3 e1 h⟩)
        · exact hno39 (Or.inr ⟨a, b, hscale 3 e2 h⟩)
      · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩)
        · exact hno59 (Or.inl ⟨a, b, hscale 5 e1 h⟩)
        · exact hno59 (Or.inr ⟨a, b, hscale 5 e2 h⟩)
      · rintro (⟨a, b, h⟩ | ⟨a, b, h⟩)
        · exact hno917 (Or.inl ⟨a, b, hscale 9 e1 h⟩)
        · exact hno917 (Or.inr ⟨a, b, hscale 9 e2 h⟩)
      · have hpow : 2 ^ (L + k + 1) = 2 ^ (L + 1) * 2 ^ k := by
          rw [show L + k + 1 = (L + 1) + k by omega, pow_add]
        rw [hpow, ← heq]
        exact Nat.mul_lt_mul_of_pos_right hsum_lt hpos
  clear hno35 hno39 hno59 hno917 hsum_lt
  intro L e1 e2 hL7 hno35 hno39 hno59 hno917 hsum_lt
  by_cases hlt : 3 * (c1 * 2 ^ e1 + c2 * 2 ^ e2) < 4 * 2 ^ L
  · left; exact hlt
  have h1lt : c1 * 2 ^ e1 < 2 ^ (L + 1) := by omega
  have h2lt : c2 * 2 ^ e2 < 2 ^ (L + 1) := by omega
  have hsmall_other : ∀ ca cb ea eb,
      (ca = 1 ∨ ca = 3 ∨ ca = 5 ∨ ca = 9 ∨ ca = 17) →
      (cb = 1 ∨ cb = 3 ∨ cb = 5 ∨ cb = 9 ∨ cb = 17) →
      ¬ (ca = 3 ∧ cb = 5 ∧ 2 ^ L ≤ 3 * 2 ^ ea) →
      ¬ (ca = 3 ∧ cb = 9 ∧ 2 ^ L ≤ 3 * 2 ^ ea) →
      ¬ (ca = 3 ∧ cb = 17) →
      ca * 2 ^ ea < 2 ^ (L + 1) →
      4 * 2 ^ L ≤ 3 * (ca * 2 ^ ea + cb * 2 ^ eb) →
      8 ≤ L → eb ≤ L - 8 →
      GoodHighAt L (ca * 2 ^ ea + cb * 2 ^ eb) := by
    intro ca cb ea eb hca hcb h35 h39 h317 halt hge hL8 heb
    by_cases h3a : ca = 3 ∧ 1 ≤ L ∧ ea = L - 1
    · rcases h3a with ⟨rfl, _, rfl⟩
      rcases hcb with rfl | rfl | rfl | rfl | rfl
      · right; right; left; refine ⟨by omega, eb, by omega, by ring⟩
      · right; right; right; left; refine ⟨by omega, eb, by omega, by ring⟩
      · exfalso; apply h35; refine ⟨rfl, rfl, ?_⟩
        have := pow2_shift (a := L) (b := L - 1) (k := 1) (by omega); omega
      · exfalso; apply h39; refine ⟨rfl, rfl, ?_⟩
        have := pow2_shift (a := L) (b := L - 1) (k := 1) (by omega); omega
      · exfalso; exact h317 ⟨rfl, rfl⟩
    · exfalso
      have ha_ub := small_coeff_ub_5_4 hca halt h3a
      have hcb_le : cb ≤ 17 := by rcases hcb with rfl | rfl | rfl | rfl | rfl <;> omega
      have heb_le : 2 ^ eb ≤ 2 ^ (L - 8) := Nat.pow_le_pow_right (by decide) heb
      have hpow : 2 ^ L = 256 * 2 ^ (L - 8) := pow2_shift (k := 8) (by omega)
      have hpos : 0 < 2 ^ (L - 8) := Nat.pow_pos (by decide)
      have hmul : cb * 2 ^ eb ≤ 17 * 2 ^ (L - 8) := Nat.mul_le_mul hcb_le heb_le
      omega
  by_cases hbig : 8 ≤ L ∧ e2 ≤ L - 8
  · exact hsmall_other c1 c2 e1 e2 hc1 hc2 (fun h => hno35 (Or.inl h)) (fun h => hno39 (Or.inl h))
      (fun h => hno317 (Or.inl h)) h1lt (by omega) hbig.1 hbig.2
  by_cases hbig1 : 8 ≤ L ∧ e1 ≤ L - 8
  · rw [add_comm]
    exact hsmall_other c2 c1 e2 e1 hc2 hc1 (fun h => hno35 (Or.inr h)) (fun h => hno39 (Or.inr h))
      (fun h => hno317 (Or.inr h)) h2lt (by omega) hbig1.1 hbig1.2
  -- Now 7 ≤ L and BOTH e1 ≥ L - 7 and e2 ≥ L - 7! Factor out B = L - 7 so L = 7 + B!
  let B := L - 7
  have hLB : 7 + B = L := by omega
  have he1B : B ≤ e1 := by omega
  have he2B : B ≤ e2 := by omega
  let s1 := e1 - B
  let s2 := e2 - B
  have hs1_le : s1 < 8 := by
    by_contra h
    have h1 : 2 ^ (L + 1) ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ c1 := by rcases hc1 with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 2 ^ e1 ≤ c1 * 2 ^ e1 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hs2_le : s2 < 8 := by
    by_contra h
    have h1 : 2 ^ (L + 1) ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ c2 := by rcases hc2 with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 2 ^ e2 ≤ c2 * 2 ^ e2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨i1, hi1⟩ := small_coeff_index hc1
  obtain ⟨i2, hi2⟩ := small_coeff_index hc2
  have hposB : 0 < 2 ^ B := Nat.pow_pos (by decide)
  have he1_eq : c1 * 2 ^ e1 = (c1 * 2 ^ s1) * 2 ^ B := by
    have : e1 = s1 + B := by omega
    rw [this, pow_add]; ring
  have he2_eq : c2 * 2 ^ e2 = (c2 * 2 ^ s2) * 2 ^ B := by
    have : e2 = s2 + B := by omega
    rw [this, pow_add]; ring
  have h2L_eq : 2 ^ L = 128 * 2 ^ B := by rw [← hLB, pow_add]; norm_num
  have h2L1_eq : 2 ^ (L + 1) = 256 * 2 ^ B := by
    have : L + 1 = 8 + B := by omega
    rw [this, pow_add]; norm_num
  have hsum' : c1 * 2 ^ s1 + c2 * 2 ^ s2 < 256 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ B)
    rw [add_mul, ← he1_eq, ← he2_eq, ← h2L1_eq]; exact hsum_lt
  have hge_lift1 : ∀ c, c1 = c → 128 ≤ c * 2 ^ s1 → 2 ^ L ≤ c * 2 ^ e1 := by
    intro c hc hle
    rw [← hc, he1_eq, h2L_eq, hc]
    exact Nat.mul_le_mul_right _ hle
  have hge_lift2 : ∀ c, c2 = c → 128 ≤ c * 2 ^ s2 → 2 ^ L ≤ c * 2 ^ e2 := by
    intro c hc hle
    rw [← hc, he2_eq, h2L_eq, hc]
    exact Nat.mul_le_mul_right _ hle
  have htab := small_pair7_table i1 i2 ⟨s1, hs1_le⟩ ⟨s2, hs2_le⟩
  simp only [hi1, hi2] at htab
  have hG7 : GoodHighAt 7 (c1 * 2 ^ s1 + c2 * 2 ^ s2) := by
    apply htab
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact hno35 (Or.inl ⟨h1, h2, hge_lift1 3 h1 (by simpa [h1] using h3)⟩)
      · exact hno35 (Or.inr ⟨h1, h2, hge_lift2 3 h1 (by simpa [h1] using h3)⟩)
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact hno39 (Or.inl ⟨h1, h2, hge_lift1 3 h1 (by simpa [h1] using h3)⟩)
      · exact hno39 (Or.inr ⟨h1, h2, hge_lift2 3 h1 (by simpa [h1] using h3)⟩)
    · exact hno317
    · exact hno517
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact hno59 (Or.inl ⟨h1, h2, hge_lift1 5 h1 (by simpa [h1] using h3)⟩)
      · exact hno59 (Or.inr ⟨h1, h2, hge_lift2 5 h1 (by simpa [h1] using h3)⟩)
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact hno917 (Or.inl ⟨h1, h2, hge_lift1 9 h1 (by simpa [h1] using h3)⟩)
      · exact hno917 (Or.inr ⟨h1, h2, hge_lift2 9 h1 (by simpa [h1] using h3)⟩)
    · exact hsum'
  have hres := goodHighAt_mul_pow_two (k := B) hG7
  rw [hLB] at hres
  have hfinal : (c1 * 2 ^ s1 + c2 * 2 ^ s2) * 2 ^ B = c1 * 2 ^ e1 + c2 * 2 ^ e2 := by
    rw [he1_eq, he2_eq]; ring
  rwa [hfinal] at hres

/-- GoodHighAt for triples `c1*2^e1 + c2*2^e2 + aj` with `aj ∈ {5*2^(L-2), 9*2^(L-3), 17*2^(L-4)}`. -/
lemma goodHighAt_small_triple {L c1 c2 e1 e2 j : ℕ}
    (hc1 : c1 = 1 ∨ c1 = 3 ∨ c1 = 5 ∨ c1 = 9 ∨ c1 = 17)
    (hc2 : c2 = 1 ∨ c2 = 3 ∨ c2 = 5 ∨ c2 = 9 ∨ c2 = 17)
    (hsum_lt : c1 * 2 ^ e1 + c2 * 2 ^ e2 < 2 ^ (L + 1))
    (hj : (j = 0 ∧ 2 ≤ L ∧ (c1 = 1 ∨ c1 = 3 ∨ c1 = 5) ∧ (c2 = 1 ∨ c2 = 3 ∨ c2 = 5) ∧
            (c1 = 3 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 3 → c2 * 2 ^ e2 < 2 ^ L)) ∨
          (j = 1 ∧ 3 ≤ L ∧
            (((c1 = 1 ∨ c1 = 3 ∨ c1 = 9) ∧ (c2 = 1 ∨ c2 = 3 ∨ c2 = 9)) ∨
             ((c1 = 1 ∨ c1 = 5 ∨ c1 = 9) ∧ (c2 = 1 ∨ c2 = 5 ∨ c2 = 9))) ∧
            (c1 = 3 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 3 → c2 * 2 ^ e2 < 2 ^ L) ∧
            (c1 = 5 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 5 → c2 * 2 ^ e2 < 2 ^ L)) ∨
          (j = 2 ∧ 4 ≤ L ∧ (c1 = 1 ∨ c1 = 9 ∨ c1 = 17) ∧ (c2 = 1 ∨ c2 = 9 ∨ c2 = 17) ∧
            (c1 = 9 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 9 → c2 * 2 ^ e2 < 2 ^ L))) :
    GoodHighAt (L + 1) (c1 * 2 ^ e1 + c2 * 2 ^ e2 +
      if j = 0 then 5 * 2 ^ (L - 2) else if j = 1 then 9 * 2 ^ (L - 3) else 17 * 2 ^ (L - 4)) := by
  -- Reduce to 7 ≤ L by scaling up with 2^(7 - L)!
  suffices h7 : ∀ L e1 e2, 7 ≤ L → c1 * 2 ^ e1 + c2 * 2 ^ e2 < 2 ^ (L + 1) →
      ((j = 0 ∧ 2 ≤ L ∧ (c1 = 1 ∨ c1 = 3 ∨ c1 = 5) ∧ (c2 = 1 ∨ c2 = 3 ∨ c2 = 5) ∧
          (c1 = 3 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 3 → c2 * 2 ^ e2 < 2 ^ L)) ∨
        (j = 1 ∧ 3 ≤ L ∧
          (((c1 = 1 ∨ c1 = 3 ∨ c1 = 9) ∧ (c2 = 1 ∨ c2 = 3 ∨ c2 = 9)) ∨
           ((c1 = 1 ∨ c1 = 5 ∨ c1 = 9) ∧ (c2 = 1 ∨ c2 = 5 ∨ c2 = 9))) ∧
          (c1 = 3 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 3 → c2 * 2 ^ e2 < 2 ^ L) ∧
          (c1 = 5 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 5 → c2 * 2 ^ e2 < 2 ^ L)) ∨
        (j = 2 ∧ 4 ≤ L ∧ (c1 = 1 ∨ c1 = 9 ∨ c1 = 17) ∧ (c2 = 1 ∨ c2 = 9 ∨ c2 = 17) ∧
          (c1 = 9 → c1 * 2 ^ e1 < 2 ^ L) ∧ (c2 = 9 → c2 * 2 ^ e2 < 2 ^ L))) →
      GoodHighAt (L + 1) (c1 * 2 ^ e1 + c2 * 2 ^ e2 +
        if j = 0 then 5 * 2 ^ (L - 2) else if j = 1 then 9 * 2 ^ (L - 3) else 17 * 2 ^ (L - 4)) by
    by_cases hL7 : 7 ≤ L
    · exact h7 L e1 e2 hL7 hsum_lt hj
    · set k := 7 - L
      apply goodHighAt_of_mul_pow_two (k := k)
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hL1k : L + 1 + k = (L + k) + 1 := by omega
      rw [hL1k]
      have hscale_lt : ∀ c e, c * 2 ^ e < 2 ^ L → c * 2 ^ (e + k) < 2 ^ (L + k) := by
        intro c e hlt
        rw [pow_add, pow_add, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hlt hpos
      have hsum_k : c1 * 2 ^ (e1 + k) + c2 * 2 ^ (e2 + k) < 2 ^ (L + k + 1) := by
        have hpow : 2 ^ (L + k + 1) = 2 ^ (L + 1) * 2 ^ k := by
          rw [show L + k + 1 = (L + 1) + k by omega, pow_add]
        have heq : c1 * 2 ^ (e1 + k) + c2 * 2 ^ (e2 + k) = (c1 * 2 ^ e1 + c2 * 2 ^ e2) * 2 ^ k := by
          rw [pow_add, pow_add]; ring
        rw [hpow, heq]; exact Nat.mul_lt_mul_of_pos_right hsum_lt hpos
      have hbody : (c1 * 2 ^ e1 + c2 * 2 ^ e2 +
          if j = 0 then 5 * 2 ^ (L - 2) else if j = 1 then 9 * 2 ^ (L - 3) else 17 * 2 ^ (L - 4)) * 2 ^ k =
          c1 * 2 ^ (e1 + k) + c2 * 2 ^ (e2 + k) +
          if j = 0 then 5 * 2 ^ (L + k - 2) else if j = 1 then 9 * 2 ^ (L + k - 3) else 17 * 2 ^ (L + k - 4) := by
        rcases hj with ⟨rfl, hL, _⟩ | ⟨rfl, hL, _⟩ | ⟨rfl, hL, _⟩
        · simp only [↓reduceIte]
          have : L + k - 2 = (L - 2) + k := by omega
          rw [this, pow_add, pow_add, pow_add]; ring
        · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          have : L + k - 3 = (L - 3) + k := by omega
          rw [this, pow_add, pow_add, pow_add]; ring
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          have : L + k - 4 = (L - 4) + k := by omega
          rw [this, pow_add, pow_add, pow_add]; ring
      rw [hbody]
      apply h7 (L + k) (e1 + k) (e2 + k) (by omega) hsum_k
      rcases hj with ⟨rfl, hL, h1, h2, h3a, h3b⟩ | ⟨rfl, hL, hor, h3a, h3b, h5a, h5b⟩ | ⟨rfl, hL, h1, h2, h9a, h9b⟩
      · exact Or.inl ⟨rfl, by omega, h1, h2, fun h => hscale_lt _ _ (h3a h), fun h => hscale_lt _ _ (h3b h)⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega, hor, fun h => hscale_lt _ _ (h3a h), fun h => hscale_lt _ _ (h3b h),
          fun h => hscale_lt _ _ (h5a h), fun h => hscale_lt _ _ (h5b h)⟩)
      · exact Or.inr (Or.inr ⟨rfl, by omega, h1, h2, fun h => hscale_lt _ _ (h9a h), fun h => hscale_lt _ _ (h9b h)⟩)
  clear hsum_lt hj
  intro L e1 e2 hL7 hsum_lt hj
  set aj := if j = 0 then 5 * 2 ^ (L - 2) else if j = 1 then 9 * 2 ^ (L - 3) else 17 * 2 ^ (L - 4)
  by_cases hlt : 3 * (c1 * 2 ^ e1 + c2 * 2 ^ e2 + aj) < 4 * 2 ^ (L + 1)
  · left; exact hlt
  have haj_ub : 4 * aj ≤ 5 * 2 ^ L := by
    rcases hj with ⟨rfl, hL, _⟩ | ⟨rfl, hL, _⟩ | ⟨rfl, hL, _⟩
    · simp only [aj, ↓reduceIte]
      have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := pow2_shift (k := 2) (by omega)
      omega
    · simp only [aj, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := pow2_shift (k := 3) (by omega)
      omega
    · simp only [aj, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := pow2_shift (k := 4) (by omega)
      omega
  have hne3_1 : ¬ (c1 = 3 ∧ 1 ≤ L ∧ e1 = L - 1) := by
    rintro ⟨rfl, hL, rfl⟩
    have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
    rcases hj with ⟨_, _, _, _, h3, _⟩ | ⟨_, _, _, h3, _⟩ | ⟨_, _, h1, _⟩
    · have := h3 rfl; omega
    · have := h3 rfl; omega
    · omega
  have hne3_2 : ¬ (c2 = 3 ∧ 1 ≤ L ∧ e2 = L - 1) := by
    rintro ⟨rfl, hL, rfl⟩
    have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := pow2_shift (k := 1) (by omega)
    rcases hj with ⟨_, _, _, _, _, h3⟩ | ⟨_, _, _, _, h3, _⟩ | ⟨_, _, _, h2, _⟩
    · have := h3 rfl; omega
    · have := h3 rfl; omega
    · omega
  have hx_ub : 4 * (c1 * 2 ^ e1) ≤ 5 * 2 ^ L := small_coeff_ub_5_4 hc1 (by omega) hne3_1
  have hy_ub : 4 * (c2 * 2 ^ e2) ≤ 5 * 2 ^ L := small_coeff_ub_5_4 hc2 (by omega) hne3_2
  have he1_ge : 8 ≤ L → L - 7 ≤ e1 := by
    intro hL8; by_contra h
    have hle : 2 ^ e1 ≤ 2 ^ (L - 8) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc1le : c1 ≤ 17 := by rcases hc1 with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpow : 2 ^ L = 256 * 2 ^ (L - 8) := pow2_shift (k := 8) (by omega)
    have hmul : c1 * 2 ^ e1 ≤ 17 * 2 ^ (L - 8) := Nat.mul_le_mul hc1le hle
    have hpos : 0 < 2 ^ (L - 8) := Nat.pow_pos (by decide)
    rw [pow_succ'] at hlt; omega
  have he2_ge : 8 ≤ L → L - 7 ≤ e2 := by
    intro hL8; by_contra h
    have hle : 2 ^ e2 ≤ 2 ^ (L - 8) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc2le : c2 ≤ 17 := by rcases hc2 with rfl | rfl | rfl | rfl | rfl <;> omega
    have hpow : 2 ^ L = 256 * 2 ^ (L - 8) := pow2_shift (k := 8) (by omega)
    have hmul : c2 * 2 ^ e2 ≤ 17 * 2 ^ (L - 8) := Nat.mul_le_mul hc2le hle
    have hpos : 0 < 2 ^ (L - 8) := Nat.pow_pos (by decide)
    rw [pow_succ'] at hlt; omega
  let B := L - 7
  have hLB : 7 + B = L := by omega
  have he1B : B ≤ e1 := if h8 : 8 ≤ L then he1_ge h8 else by omega
  have he2B : B ≤ e2 := if h8 : 8 ≤ L then he2_ge h8 else by omega
  let s1 := e1 - B
  let s2 := e2 - B
  have hs1_le : s1 < 8 := by
    by_contra h
    have h1 : 2 ^ (L + 1) ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ c1 := by rcases hc1 with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 2 ^ e1 ≤ c1 * 2 ^ e1 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hs2_le : s2 < 8 := by
    by_contra h
    have h1 : 2 ^ (L + 1) ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ c2 := by rcases hc2 with rfl | rfl | rfl | rfl | rfl <;> omega
    have h3 : 2 ^ e2 ≤ c2 * 2 ^ e2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨i1, hi1⟩ := small_coeff_index hc1
  obtain ⟨i2, hi2⟩ := small_coeff_index hc2
  have hposB : 0 < 2 ^ B := Nat.pow_pos (by decide)
  have he1_eq : c1 * 2 ^ e1 = (c1 * 2 ^ s1) * 2 ^ B := by
    have : e1 = s1 + B := by omega
    rw [this, pow_add]; ring
  have he2_eq : c2 * 2 ^ e2 = (c2 * 2 ^ s2) * 2 ^ B := by
    have : e2 = s2 + B := by omega
    rw [this, pow_add]; ring
  have h2L_eq : 2 ^ L = 128 * 2 ^ B := by rw [← hLB, pow_add]; norm_num
  have h2L1_eq : 2 ^ (L + 1) = 256 * 2 ^ B := by
    have : L + 1 = 8 + B := by omega
    rw [this, pow_add]; norm_num
  have hsum' : c1 * 2 ^ s1 + c2 * 2 ^ s2 < 256 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ B)
    rw [add_mul, ← he1_eq, ← he2_eq, ← h2L1_eq]; exact hsum_lt
  have hlt_cancel1 : c1 * 2 ^ e1 < 2 ^ L → c1 * 2 ^ s1 < 128 := fun h =>
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ B) (by rw [← he1_eq, ← h2L_eq]; exact h)
  have hlt_cancel2 : c2 * 2 ^ e2 < 2 ^ L → c2 * 2 ^ s2 < 128 := fun h =>
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ B) (by rw [← he2_eq, ← h2L_eq]; exact h)
  have hL1B : 8 + B = L + 1 := by omega
  rcases hj with ⟨rfl, _, h1, h2, h3a, h3b⟩ | ⟨rfl, _, hor, h3a, h3b, h5a, h5b⟩ | ⟨rfl, _, h1, h2, h9a, h9b⟩
  · have htab := (small_triple7_table i1 i2 ⟨s1, hs1_le⟩ ⟨s2, hs2_le⟩).1
    simp only [hi1, hi2] at htab
    have hG8 := htab ⟨h1, h2, fun hc => hlt_cancel1 (h3a hc), fun hc => hlt_cancel2 (h3b hc), hsum'⟩
    have hres := goodHighAt_mul_pow_two (k := B) hG8
    rw [hL1B] at hres
    have haj_eq : aj = 160 * 2 ^ B := by
      simp only [aj, ↓reduceIte]
      have : L - 2 = 5 + B := by omega
      rw [this, pow_add]; ring
    have hfinal : (c1 * 2 ^ s1 + c2 * 2 ^ s2 + 160) * 2 ^ B = c1 * 2 ^ e1 + c2 * 2 ^ e2 + aj := by
      rw [he1_eq, he2_eq, haj_eq]; ring
    rwa [hfinal] at hres
  · have htab := (small_triple7_table i1 i2 ⟨s1, hs1_le⟩ ⟨s2, hs2_le⟩).2.1
    simp only [hi1, hi2] at htab
    have hG8 := htab ⟨hor, fun hc => hlt_cancel1 (h3a hc), fun hc => hlt_cancel2 (h3b hc),
      fun hc => hlt_cancel1 (h5a hc), fun hc => hlt_cancel2 (h5b hc), hsum'⟩
    have hres := goodHighAt_mul_pow_two (k := B) hG8
    rw [hL1B] at hres
    have haj_eq : aj = 144 * 2 ^ B := by
      simp only [aj, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have : L - 3 = 4 + B := by omega
      rw [this, pow_add]; ring
    have hfinal : (c1 * 2 ^ s1 + c2 * 2 ^ s2 + 144) * 2 ^ B = c1 * 2 ^ e1 + c2 * 2 ^ e2 + aj := by
      rw [he1_eq, he2_eq, haj_eq]; ring
    rwa [hfinal] at hres
  · have htab := (small_triple7_table i1 i2 ⟨s1, hs1_le⟩ ⟨s2, hs2_le⟩).2.2
    simp only [hi1, hi2] at htab
    have hG8 := htab ⟨h1, h2, fun hc => hlt_cancel1 (h9a hc), fun hc => hlt_cancel2 (h9b hc), hsum'⟩
    have hres := goodHighAt_mul_pow_two (k := B) hG8
    rw [hL1B] at hres
    have haj_eq : aj = 136 * 2 ^ B := by
      simp only [aj, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have : L - 4 = 3 + B := by omega
      rw [this, pow_add]; ring
    have hfinal : (c1 * 2 ^ s1 + c2 * 2 ^ s2 + 136) * 2 ^ B = c1 * 2 ^ e1 + c2 * 2 ^ e2 + aj := by
      rw [he1_eq, he2_eq, haj_eq]; ring
    rwa [hfinal] at hres

/-- GoodHighAt for `a p + a q` at step `t2` (where `L = t2 - 2`) given `R1State a t1 t2`. -/
lemma goodHighAt_of_r1_pair {a : ℕ → ℕ} {t1 t2 p q : ℕ}
    (hR : R1State a t1 t2) (ht2 : 2 ≤ t2) (hp : p < t2) (hq : q < t2)
    (hsum_lt : a p + a q < 2 ^ (t2 - 1)) :
    GoodHighAt (t2 - 2) (a p + a q) := by
  set L := t2 - 2
  have hL1 : L + 1 = t2 - 1 := by omega
  rw [← hL1] at hsum_lt
  rcases hR with ⟨ht1, ht1t2, h0, hbranch⟩
  rcases hbranch with ⟨c, hct, hc⟩ | ⟨ht12, ht1eq, c, hct, hc⟩ | ⟨c, hct, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, hsub⟩
  · have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 3) ∧ a u = cu * 2 ^ eu := by
      intro u hu
      by_cases hlt : u < t1
      · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
      · by_cases huc : u < c
        · exact ⟨3, u - 2, Or.inr rfl, ((hc u (by omega) hu).1 huc).2⟩
        · exact ⟨1, u - 1, Or.inl rfl, by rw [(hc u (by omega) hu).2 (by omega)]; ring⟩
    obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
    obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
    rw [h1, h2] at hsum_lt ⊢
    exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl <;> simp)
      (by rcases hc2 with rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
      hsum_lt
  · have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 3 ∨ cu = 5) ∧ a u = cu * 2 ^ eu ∧
        (cu = 5 → t1 + 2 ≤ t2) ∧ (cu = 3 → t1 + 2 ≤ t2 → cu * 2 ^ eu < 2 ^ L) := by
      intro u hu
      by_cases hlt : u < t1
      · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega, by omega⟩
      · by_cases heq : u = t1
        · subst u
          refine ⟨3, t1 - 2, Or.inr (Or.inl rfl), ht1eq, by omega, fun _ hge => ?_⟩
          have hle : 2 ^ (t1 - 2) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
            exact pow2_shift (k := 2) (by omega)
          have hpos : 0 < 2 ^ (L - 2) := Nat.pow_pos (by decide)
          omega
        · by_cases huc : u < c
          · exact ⟨5, u - 3, Or.inr (Or.inr rfl), ((hc u (by omega) hu).1 huc).2,
              fun _ => by omega, by omega⟩
          · exact ⟨1, u - 1, Or.inl rfl, by rw [(hc u (by omega) hu).2 (by omega)]; ring,
              by omega, by omega⟩
    obtain ⟨c1, e1, hc1, h1, h5_1, h3_1⟩ := hform p hp
    obtain ⟨c2, e2, hc2, h2, h5_2, h3_2⟩ := hform q hq
    rw [h1, h2] at hsum_lt ⊢
    exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl | rfl <;> simp)
      (by rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rintro (⟨rfl, rfl, hge⟩ | ⟨rfl, rfl, hge⟩)
          · have := h3_1 rfl (h5_2 rfl); omega
          · have := h3_2 rfl (h5_1 rfl); omega)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      hsum_lt
  · have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 3 ∨ cu = 9) ∧ a u = cu * 2 ^ eu ∧
        (cu = 9 → c < t2) ∧ (cu = 3 → c < t2 → cu * 2 ^ eu < 2 ^ L) := by
      intro u hu
      by_cases hlt : u < t1
      · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega, by omega⟩
      · by_cases huc : u < c
        · obtain ⟨_, hau⟩ := (hc u (by omega) hu).1 huc
          refine ⟨3, u - 2, Or.inr (Or.inl rfl), hau, by omega, fun _ hct2 => ?_⟩
          have hle : 2 ^ (u - 2) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
            exact pow2_shift (k := 2) (by omega)
          have hpos : 0 < 2 ^ (L - 2) := Nat.pow_pos (by decide)
          omega
        · obtain ⟨_, hau⟩ := (hc u (by omega) hu).2 (by omega)
          exact ⟨9, u - 4, Or.inr (Or.inr rfl), hau, fun _ => by omega, by omega⟩
    obtain ⟨c1, e1, hc1, h1, h9_1, h3_1⟩ := hform p hp
    obtain ⟨c2, e2, hc2, h2, h9_2, h3_2⟩ := hform q hq
    rw [h1, h2] at hsum_lt ⊢
    exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl | rfl <;> simp)
      (by rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rintro (⟨rfl, rfl, hge⟩ | ⟨rfl, rfl, hge⟩)
          · have := h3_1 rfl (h9_2 rfl); omega
          · have := h3_2 rfl (h9_1 rfl); omega)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
      hsum_lt
  · by_cases hd2 : d0 = 2
    · subst hd2
      rcases hsub with hA | hB | hC
      · -- u < t1: 1; u = t1: 5; u > t1: 1
        have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 5) ∧ a u = cu * 2 ^ eu := by
          intro u hu
          by_cases hlt : u < t1
          · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
          · by_cases heq : u = t1
            · subst u; exact ⟨5, t1 - 3, Or.inr rfl, by rw [ht1eq]; congr 2⟩
            · exact ⟨1, u - 1, Or.inl rfl, by rw [hA u (by omega) hu]; ring⟩
        obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
        obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
        rw [h1, h2] at hsum_lt ⊢
        exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl <;> simp)
          (by rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          hsum_lt
      · -- u < t1: 1; u ≥ t1: 5
        have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 5) ∧ a u = cu * 2 ^ eu := by
          intro u hu
          by_cases hlt : u < t1
          · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
          · by_cases heq : u = t1
            · subst u; exact ⟨5, t1 - 3, Or.inr rfl, by rw [ht1eq]; congr 2⟩
            · exact ⟨5, u - 3, Or.inr rfl, by rw [hB u (by omega) hu]; congr 2⟩
        obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
        obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
        rw [h1, h2] at hsum_lt ⊢
        exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl <;> simp)
          (by rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
          hsum_lt
      · -- u < t1: 1; u = t1: 5; u > t1: 9
        have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 5 ∨ cu = 9) ∧ a u = cu * 2 ^ eu ∧
            (cu = 9 → t1 + 2 ≤ t2) ∧ (cu = 5 → t1 + 2 ≤ t2 → cu * 2 ^ eu < 2 ^ L) := by
          intro u hu
          by_cases hlt : u < t1
          · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega, by omega⟩
          · by_cases heq : u = t1
            · subst u
              refine ⟨5, t1 - 3, Or.inr (Or.inl rfl), by rw [ht1eq]; congr 2, by omega, fun _ hge => ?_⟩
              have hle : 2 ^ (t1 - 3) ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) (by omega)
              have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
                exact pow2_shift (k := 3) (by omega)
              have hpos : 0 < 2 ^ (L - 3) := Nat.pow_pos (by decide)
              omega
            · exact ⟨9, u - 4, Or.inr (Or.inr rfl), by
                have := hC u (by omega) hu
                have hsub1 : u - 2 - 2 = u - 4 := by omega
                rw [this, hsub1]; ring, fun _ => by omega, by omega⟩
        obtain ⟨c1, e1, hc1, h1, h9_1, h5_1⟩ := hform p hp
        obtain ⟨c2, e2, hc2, h2, h9_2, h5_2⟩ := hform q hq
        rw [h1, h2] at hsum_lt ⊢
        exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl | rfl <;> simp)
          (by rcases hc2 with rfl | rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
          (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
          (by rintro (⟨rfl, rfl, hge⟩ | ⟨rfl, rfl, hge⟩)
              · have := h5_1 rfl (h9_2 rfl); omega
              · have := h5_2 rfl (h9_1 rfl); omega)
          (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
          hsum_lt
    · by_cases hd3 : d0 = 3
      · subst hd3
        rcases hsub with hA | hB | hC
        · have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 9) ∧ a u = cu * 2 ^ eu := by
            intro u hu
            by_cases hlt : u < t1
            · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
            · by_cases heq : u = t1
              · subst u; exact ⟨9, t1 - 4, Or.inr rfl, by rw [ht1eq]; congr 2⟩
              · exact ⟨1, u - 1, Or.inl rfl, by rw [hA u (by omega) hu]; ring⟩
          obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
          obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
          rw [h1, h2] at hsum_lt ⊢
          exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl <;> simp)
            (by rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            hsum_lt
        · have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 9) ∧ a u = cu * 2 ^ eu := by
            intro u hu
            by_cases hlt : u < t1
            · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
            · by_cases heq : u = t1
              · subst u; exact ⟨9, t1 - 4, Or.inr rfl, by rw [ht1eq]; congr 2⟩
              · exact ⟨9, u - 4, Or.inr rfl, by rw [hB u (by omega) hu]; congr 2⟩
          obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
          obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
          rw [h1, h2] at hsum_lt ⊢
          exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl <;> simp)
            (by rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp)
            hsum_lt
        · have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 9 ∨ cu = 17) ∧ a u = cu * 2 ^ eu ∧
              (cu = 17 → t1 + 2 ≤ t2) ∧ (cu = 9 → t1 + 2 ≤ t2 → cu * 2 ^ eu < 2 ^ L) := by
            intro u hu
            by_cases hlt : u < t1
            · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega, by omega⟩
            · by_cases heq : u = t1
              · subst u
                refine ⟨9, t1 - 4, Or.inr (Or.inl rfl), by rw [ht1eq]; congr 2, by omega, fun _ hge => ?_⟩
                have hle : 2 ^ (t1 - 4) ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right (by decide) (by omega)
                have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
                  exact pow2_shift (k := 4) (by omega)
                have hpos : 0 < 2 ^ (L - 4) := Nat.pow_pos (by decide)
                omega
              · exact ⟨17, u - 5, Or.inr (Or.inr rfl), by
                  have := hC u (by omega) hu
                  have hsub1 : u - 2 - 3 = u - 5 := by omega
                  rw [this, hsub1]; ring, fun _ => by omega, by omega⟩
          obtain ⟨c1, e1, hc1, h1, h17_1, h9_1⟩ := hform p hp
          obtain ⟨c2, e2, hc2, h2, h17_2, h9_2⟩ := hform q hq
          rw [h1, h2] at hsum_lt ⊢
          exact goodHighAt_small_pair (by rcases hc1 with rfl | rfl | rfl <;> simp)
            (by rcases hc2 with rfl | rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
            (by rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl <;> simp)
            (by rintro (⟨rfl, rfl, hge⟩ | ⟨rfl, rfl, hge⟩)
                · have := h9_1 rfl (h17_2 rfl); omega
                · have := h9_2 rfl (h17_1 rfl); omega)
            hsum_lt
      · -- d0 ≥ 4: EVERY u < t2 satisfies 16 * a u ≤ 17 * 2^(log u)!
        have hd4 : 4 ≤ d0 := by omega
        have hL4 : 4 ≤ L := by omega
        have h2d0 : 16 ≤ 2 ^ d0 := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ d0 := Nat.pow_le_pow_right (by decide) hd4
        have hlog_u : ∀ u < t2,
            let lu := if u < t1 then u else u - 1
            lu ≤ L ∧ 2 ^ lu ≤ a u ∧ 16 * a u ≤ 17 * 2 ^ lu := by
          intro u hu
          by_cases hlt : u < t1
          · simp only [hlt, ↓reduceIte]; rw [h0 u hlt]; refine ⟨by omega, le_rfl, by omega⟩
          · simp only [hlt, ↓reduceIte]
            refine ⟨by omega, ?_, ?_⟩
            · by_cases heq : u = t1
              · subst u; rw [ht1eq]
                have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
              · rcases hsub with hA | hB | hC
                · rw [hA u (by omega) hu]
                · rw [hB u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ d0 * 2 ^ (u - 1 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
                · rw [hC u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
            · by_cases heq : u = t1
              · subst u; rw [ht1eq]
                have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow]; nlinarith [Nat.one_le_pow (t1 - 1 - d0) 2 (by decide)]
              · rcases hsub with hA | hB | hC
                · rw [hA u (by omega) hu]; omega
                · rw [hB u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ d0 * 2 ^ (u - 1 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hpow]; nlinarith [Nat.one_le_pow (u - 1 - d0) 2 (by decide)]
                · rw [hC u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  have h2d1 : 32 ≤ 2 ^ (d0 + 1) := by rw [pow_succ]; omega
                  rw [hpow]; nlinarith [Nat.one_le_pow (u - 2 - d0) 2 (by decide)]
        by_cases hlt_43 : 3 * (a p + a q) < 4 * 2 ^ L
        · left; exact hlt_43
        -- For 3 * (a p + a q) ≥ 4 * 2^L, we MUST have {lp, lq} = {L, L - 1}!
        set lp := if p < t1 then p else p - 1
        set lq := if q < t1 then q else q - 1
        obtain ⟨hlpL, hlp_lo, hlp_hi⟩ := hlog_u p hp
        obtain ⟨hlqL, hlq_lo, hlq_hi⟩ := hlog_u q hq
        change lp ≤ L at hlpL
        change 2 ^ lp ≤ a p at hlp_lo
        change 16 * a p ≤ 17 * 2 ^ lp at hlp_hi
        change lq ≤ L at hlqL
        change 2 ^ lq ≤ a q at hlq_lo
        change 16 * a q ≤ 17 * 2 ^ lq at hlq_hi
        have hpowL : 2 ^ L = 4 * 2 ^ (L - 2) := by
          exact pow2_shift (k := 2) (by omega)
        have hpowL1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by exact pow2_shift (k := 1) (by omega)
        have hpos2 : 0 < 2 ^ (L - 2) := Nat.pow_pos (by decide)
        -- Helper: prove GoodHighAt L (a x + a y) when lx = L and ly = L - 1!
        have h_pair_LL1 : ∀ x y, x < t2 → y < t2 →
            (if x < t1 then x else x - 1) = L → (if y < t1 then y else y - 1) = L - 1 →
            GoodHighAt L (a x + a y) := by
          intro x y hx hy hlx hly
          -- What can a x be when lx = L? Either 2^L, or (2^d0+1)*2^(L-d0), or (2^(d0+1)+1)*2^(L-d0-1)!
          -- What can a y be when ly = L - 1? Either 2^(L-1), or (2^d0+1)*2^(L-1-d0), or (2^(d0+1)+1)*2^(L-2-d0)!
          -- Moreover, if a x has d0+1 (Branch C, x > t1), then y ≤ t1 has 2^(L-1) or d0 (at y = t1), OR y > t1 has d0+1!
          have hax_pow : a x = 2 ^ L → GoodHighAt L (a x + a y) := by
            intro hax; rw [hax]
            by_cases hylt : y < t1
            · have hy_eq : y = L - 1 := by simp [hylt] at hly; exact hly
              rw [h0 y hylt, hy_eq]; right; left; refine ⟨by omega, ?_⟩
              have : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
              omega
            · have hy_eq : y = L := by simp [hylt] at hly; omega
              by_cases hy_t1 : y = t1
              · rw [hy_t1, ht1eq]
                right; right; left; refine ⟨by omega, t1 - 1 - d0, by omega, ?_⟩
                have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                have h2 : 2 ^ d0 * 2 ^ (t1 - 1 - d0) = 2 ^ (L - 1) := by
                  rw [← pow_add]; congr 1; omega
                rw [Nat.add_mul, one_mul, h2, h1]; ring
              · rcases hsub with hA | hB | hC
                · rw [hA y (by omega) hy]; right; left; refine ⟨by omega, ?_⟩
                  have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                  have h2 : y - 1 = L - 1 := by omega
                  rw [h2]; omega
                · rw [hB y (by omega) hy]
                  right; right; left; refine ⟨by omega, y - 1 - d0, by omega, ?_⟩
                  have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                  have h2 : 2 ^ d0 * 2 ^ (y - 1 - d0) = 2 ^ (L - 1) := by
                    rw [← pow_add]; congr 1; omega
                  rw [Nat.add_mul, one_mul, h2, h1]; ring
                · rw [hC y (by omega) hy]
                  right; right; left; refine ⟨by omega, y - 2 - d0, by omega, ?_⟩
                  have h1 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                  have h2 : 2 ^ (d0 + 1) * 2 ^ (y - 2 - d0) = 2 ^ (L - 1) := by
                    rw [← pow_add]; congr 1; omega
                  rw [Nat.add_mul, one_mul, h2, h1]; ring
          have hay_pow : a y = 2 ^ (L - 1) → GoodHighAt L (a x + a y) := by
            intro hay; rw [hay]
            by_cases hxlt : x < t1
            · have hx_eq : x = L := by simp [hxlt] at hlx; exact hlx
              rw [h0 x hxlt, hx_eq]; right; left; refine ⟨by omega, ?_⟩
              have : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
              omega
            · have hx_eq : x = L + 1 := by simp [hxlt] at hlx; omega
              by_cases hx_t1 : x = t1
              · rw [hx_t1, ht1eq]
                right; right; left; refine ⟨by omega, t1 - 1 - d0, by omega, ?_⟩
                have h1 : 2 ^ d0 * 2 ^ (t1 - 1 - d0) = 2 ^ L := by
                  rw [← pow_add]; congr 1; omega
                have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                rw [Nat.add_mul, one_mul, h1, h2]; ring
              · rcases hsub with hA | hB | hC
                · rw [hA x (by omega) hx]; right; left; refine ⟨by omega, ?_⟩
                  have h1 : x - 1 = L := by omega
                  have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                  rw [h1]; omega
                · rw [hB x (by omega) hx]
                  right; right; left; refine ⟨by omega, x - 1 - d0, by omega, ?_⟩
                  have h1 : 2 ^ d0 * 2 ^ (x - 1 - d0) = 2 ^ L := by
                    rw [← pow_add]; congr 1; omega
                  have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                  rw [Nat.add_mul, one_mul, h1, h2]; ring
                · rw [hC x (by omega) hx]
                  right; right; left; refine ⟨by omega, x - 2 - d0, by omega, ?_⟩
                  have h1 : 2 ^ (d0 + 1) * 2 ^ (x - 2 - d0) = 2 ^ L := by
                    rw [← pow_add]; congr 1; omega
                  have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                  rw [Nat.add_mul, one_mul, h1, h2]; ring
          by_cases hxlt : x < t1
          · exact hax_pow (by rw [h0 x hxlt]; simp [hxlt] at hlx; rw [hlx])
          by_cases hylt : y < t1
          · exact hay_pow (by rw [h0 y hylt]; simp [hylt] at hly; rw [hly])
          have hx_eq : x = L + 1 := by simp [hxlt] at hlx; omega
          have hy_eq : y = L := by simp [hylt] at hly; omega
          -- Both x ≥ t1 and y ≥ t1, so t1 ≤ y < x = L + 1, hence x > t1!
          rcases hsub with hA | hB | hC
          · exact hax_pow (by rw [hA x (by omega) hx]; congr 1; omega)
          · -- Both have (2^d0 + 1): a x + a y = 3 * 2^(L-1) + 3 * 2^(L - 1 - d0)!
            have hax : a x = (2 ^ d0 + 1) * 2 ^ (L - d0) := by
              rw [hB x (by omega) hx]; congr 2; omega
            have hay : a y = (2 ^ d0 + 1) * 2 ^ (L - 1 - d0) := by
              by_cases hyt1 : y = t1
              · rw [hyt1, ht1eq]; congr 2; omega
              · rw [hB y (by omega) hy]; congr 2; omega
            right; right; right; left
            refine ⟨by omega, L - 1 - d0, by omega, ?_⟩
            have h1 : 2 ^ (L - d0) = 2 * 2 ^ (L - 1 - d0) := by exact pow2_shift (k := 1) (by omega)
            have h2 : 2 ^ d0 * 2 ^ (L - 1 - d0) = 2 ^ (L - 1) := by
              rw [← pow_add]; congr 1; omega
            have hgoal : (2 ^ d0 + 1) * (2 * 2 ^ (L - 1 - d0)) + (2 ^ d0 + 1) * 2 ^ (L - 1 - d0) =
                3 * (2 ^ d0 * 2 ^ (L - 1 - d0)) + 3 * 2 ^ (L - 1 - d0) := by ring
            rw [hax, hay, h1, hgoal, h2]
          · -- x > t1 has (2^(d0+1)+1)*2^(L-1-d0), y ≥ t1 either y = t1 or y > t1!
            have hax : a x = (2 ^ (d0 + 1) + 1) * 2 ^ (L - 1 - d0) := by
              rw [hC x (by omega) hx]; congr 2; omega
            by_cases hyt1 : y = t1
            · have hay : a y = (2 ^ d0 + 1) * 2 ^ (L - 1 - d0) := by
                rw [hyt1, ht1eq]; congr 2; omega
              right; right; left
              refine ⟨by omega, L - d0, by omega, ?_⟩
              have h1 : 2 ^ (d0 + 1) = 2 * 2 ^ d0 := by rw [pow_succ']
              have h2 : 2 ^ d0 * 2 ^ (L - 1 - d0) = 2 ^ (L - 1) := by
                rw [← pow_add]; congr 1; omega
              have h3 : 2 ^ (L - d0) = 2 * 2 ^ (L - 1 - d0) := by exact pow2_shift (k := 1) (by omega)
              rw [hax, hay, h1, h3, ← h2]; ring
            · have hay : a y = (2 ^ (d0 + 1) + 1) * 2 ^ (L - 2 - d0) := by
                rw [hC y (by omega) hy]; congr 2; omega
              right; right; right; left
              refine ⟨by omega, L - 2 - d0, by omega, ?_⟩
              have h1 : 2 ^ (L - 1 - d0) = 2 * 2 ^ (L - 2 - d0) := by exact pow2_shift (k := 1) (by omega)
              have h2 : 2 ^ (d0 + 1) * 2 ^ (L - 2 - d0) = 2 ^ (L - 1) := by
                rw [← pow_add]; congr 1; omega
              rw [hax, hay, h1, ← h2]; ring
        -- Now prove {lp, lq} = {L, L - 1}!
        by_cases hlp : lp = L
        · by_cases hlq : lq = L
          · exfalso; rw [hlp] at hlp_lo; rw [hlq] at hlq_lo; rw [pow_succ'] at hsum_lt; omega
          · by_cases hlq1 : lq = L - 1
            · exact h_pair_LL1 p q hp hq hlp hlq1
            · exfalso
              have hle : 2 ^ lq ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [hlp] at hlp_hi
              omega
        · by_cases hlq : lq = L
          · by_cases hlp1 : lp = L - 1
            · rw [add_comm]; exact h_pair_LL1 q p hq hp hlq hlp1
            · exfalso
              have hle : 2 ^ lp ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [hlq] at hlq_hi
              omega
          · exfalso
            have hle1 : 2 ^ lp ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hle2 : 2 ^ lq ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega

/-- GoodHighAt for `a p + a q + a (t2 - 1)` at step `t2 + 1` when `a (t2 - 1) ≠ 2 ^ (t2 - 2)`. -/
lemma goodHighAt_of_r1_triple {a : ℕ → ℕ} {t1 t2 p q : ℕ}
    (hR : R1State a t1 t2) (ht2 : 2 ≤ t2) (hp : p < t2) (hq : q < t2)
    (hgt : a (t2 - 1) < a p + a q) (hsum_lt : a p + a q < 2 ^ (t2 - 1))
    (hG_t2 : GoodHighAt (t2 - 2) (a p + a q)) :
    GoodHighAt (t2 - 1) (a p + a q + a (t2 - 1)) := by
  set L := t2 - 2 with hLdef
  have hL1 : t2 - 1 = L + 1 := by omega
  have hsum_lt : a p + a q < 2 ^ (L + 1) := by rw [← hL1]; exact hsum_lt
  suffices hgoal : GoodHighAt (L + 1) (a p + a q + a (t2 - 1)) by rwa [← hL1] at hgoal
  -- If a (t2 - 1) = 2 ^ L, use goodHighAt_add_pow!
  by_cases hpow2 : a (t2 - 1) = 2 ^ L
  · rw [hpow2]; exact goodHighAt_add_pow hG_t2
  -- If a (t2 - 1) = 3 * 2 ^ (L - 1) (with 1 ≤ L), then since a p + a q > 3 * 2 ^ (L - 1) and GoodHighAt L (a p + a q):
  by_cases h3 : 1 ≤ L ∧ a (t2 - 1) = 3 * 2 ^ (L - 1)
  · rcases h3 with ⟨hLpos, ha3⟩
    rw [ha3] at hgt ⊢
    rcases hG_t2 with hlt | ⟨_, heq⟩ | ⟨hL2, u, hu, heq⟩ | ⟨hL3, u, hu, heq⟩ | ⟨hL3, heq⟩ | ⟨hL4, heq⟩ | ⟨hL5, heq⟩ | ⟨hL5, heq⟩
    · exfalso
      have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
      omega
    · omega
    · right; right; left; refine ⟨by omega, u, by omega, ?_⟩
      have h1 : L + 1 - 1 = L - 1 + 1 := by omega
      rw [heq, h1, pow_succ]; ring
    · right; right; right; left; refine ⟨by omega, u, by omega, ?_⟩
      have h1 : L + 1 - 1 = L - 1 + 1 := by omega
      rw [heq, h1, pow_succ]; ring
    · exfalso
      have hpow : 2 ^ (L - 1) = 4 * 2 ^ (L - 3) := by
        exact pow2_shift (k := 2) (by omega)
      omega
    · exfalso
      have hpow : 2 ^ (L - 1) = 8 * 2 ^ (L - 4) := by
        exact pow2_shift (k := 3) (by omega)
      omega
    · exfalso
      have hpow : 2 ^ (L - 1) = 16 * 2 ^ (L - 5) := by
        exact pow2_shift (k := 4) (by omega)
      omega
    · exfalso
      have hpow : 2 ^ (L - 1) = 16 * 2 ^ (L - 5) := by
        exact pow2_shift (k := 4) (by omega)
      omega
  -- Now split on the 4 branches of hR!
  rcases hR with ⟨ht1, ht1t2, h0, hbranch⟩
  rcases hbranch with ⟨c, hct, hc⟩ | ⟨ht12, ht1eq, c, hct, hc⟩ | ⟨c, hct, hc⟩ | ⟨d0, hd0, hd0t, ht1eq, hsub⟩
  · -- Branch 1: a (t2 - 1) is either 3 * 2^(L-1) or 2^L, both already handled!
    exfalso
    by_cases hltc : t2 - 1 < c
    · obtain ⟨hge2, heq⟩ := (hc (t2 - 1) (by omega) (by omega)).1 hltc
      apply h3; refine ⟨by omega, ?_⟩; rw [heq, show t2 - 1 - 2 = L - 1 by omega]
    · have heq := (hc (t2 - 1) (by omega) (by omega)).2 (by omega)
      apply hpow2; rw [heq, show t2 - 1 - 1 = L by omega]
  · -- Branch 2: a (t2 - 1) must be 5 * 2^(L - 2) (since t2 - 1 = t1 => 3, c ≤ t2 - 1 => 2^L)!
    have ht1_lt : t1 + 1 ≤ t2 - 1 := by
      by_contra h
      have heq : t2 - 1 = t1 := by omega
      apply h3; refine ⟨by omega, ?_⟩; rw [heq, ht1eq, show t1 - 2 = L - 1 by omega]
    have hltc : t2 - 1 < c := by
      by_contra h
      have heq := (hc (t2 - 1) ht1_lt (by omega)).2 (by omega)
      apply hpow2; rw [heq, show t2 - 1 - 1 = L by omega]
    obtain ⟨hge3, ha5⟩ := (hc (t2 - 1) ht1_lt (by omega)).1 hltc
    have hL2 : 2 ≤ L := by omega
    have ha5' : a (t2 - 1) = 5 * 2 ^ (L - 2) := by rw [ha5, show t2 - 1 - 3 = L - 2 by omega]
    have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 3 ∨ cu = 5) ∧ a u = cu * 2 ^ eu ∧
        (cu = 3 → cu * 2 ^ eu < 2 ^ L) := by
      intro u hu
      by_cases hlt : u < t1
      · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega⟩
      · by_cases heq : u = t1
        · subst u
          refine ⟨3, t1 - 2, Or.inr (Or.inl rfl), ht1eq, fun _ => ?_⟩
          have hle : 2 ^ (t1 - 2) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
            exact pow2_shift (k := 2) (by omega)
          have hpos : 0 < 2 ^ (L - 2) := Nat.pow_pos (by decide)
          omega
        · by_cases huc : u < c
          · exact ⟨5, u - 3, Or.inr (Or.inr rfl), ((hc u (by omega) hu).1 huc).2, by omega⟩
          · exact ⟨1, u - 1, Or.inl rfl, by rw [(hc u (by omega) hu).2 (by omega)]; ring, by omega⟩
    obtain ⟨c1, e1, hc1, h1, h3_1⟩ := hform p hp
    obtain ⟨c2, e2, hc2, h2, h3_2⟩ := hform q hq
    rw [h1, h2] at hsum_lt ⊢; rw [ha5']
    have hres := goodHighAt_small_triple (j := 0) (by rcases hc1 with rfl | rfl | rfl <;> simp)
      (by rcases hc2 with rfl | rfl | rfl <;> simp) hsum_lt
      (Or.inl ⟨rfl, hL2, hc1, hc2, h3_1, h3_2⟩)
    simpa using hres
  · -- Branch 3: a (t2 - 1) must be 9 * 2^(L - 3)!
    have hgec : c ≤ t2 - 1 := by
      by_contra h
      obtain ⟨hge2, heq⟩ := (hc (t2 - 1) (by omega) (by omega)).1 (by omega)
      apply h3; refine ⟨by omega, ?_⟩; rw [heq, show t2 - 1 - 2 = L - 1 by omega]
    obtain ⟨hge4, ha9⟩ := (hc (t2 - 1) (by omega) (by omega)).2 hgec
    have hL3 : 3 ≤ L := by omega
    have ha9' : a (t2 - 1) = 9 * 2 ^ (L - 3) := by rw [ha9, show t2 - 1 - 4 = L - 3 by omega]
    have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 3 ∨ cu = 9) ∧ a u = cu * 2 ^ eu ∧
        (cu = 3 → cu * 2 ^ eu < 2 ^ L) := by
      intro u hu
      by_cases hlt : u < t1
      · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega⟩
      · by_cases huc : u < c
        · obtain ⟨_, hau⟩ := (hc u (by omega) hu).1 huc
          refine ⟨3, u - 2, Or.inr (Or.inl rfl), hau, fun _ => ?_⟩
          have hle : 2 ^ (u - 2) ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
            exact pow2_shift (k := 2) (by omega)
          have hpos : 0 < 2 ^ (L - 2) := Nat.pow_pos (by decide)
          omega
        · exact ⟨9, u - 4, Or.inr (Or.inr rfl), ((hc u (by omega) hu).2 (by omega)).2, by omega⟩
    obtain ⟨c1, e1, hc1, h1, h3_1⟩ := hform p hp
    obtain ⟨c2, e2, hc2, h2, h3_2⟩ := hform q hq
    rw [h1, h2] at hsum_lt ⊢; rw [ha9']
    have hres := goodHighAt_small_triple (j := 1) (by rcases hc1 with rfl | rfl | rfl <;> simp)
      (by rcases hc2 with rfl | rfl | rfl <;> simp) hsum_lt
      (Or.inr (Or.inl ⟨rfl, hL3, Or.inl ⟨hc1, hc2⟩, h3_1, h3_2, by omega, by omega⟩))
    simpa using hres
  · -- Branch 4: d0 ≥ 2
    by_cases hd2 : d0 = 2
    · subst hd2
      have hL2 : 2 ≤ L := by omega
      by_cases ht2_t1 : t2 - 1 = t1
      · -- a (t2 - 1) = a t1 = 5 * 2^(L - 2)
        have ha5' : a (t2 - 1) = 5 * 2 ^ (L - 2) := by
          rw [ht2_t1, ht1eq, show t1 - 1 - 2 = L - 2 by omega]; ring
        have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 5) ∧ a u = cu * 2 ^ eu := by
          intro u hu
          by_cases hlt : u < t1
          · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
          · have heq : u = t1 := by omega
            subst u; exact ⟨5, t1 - 3, Or.inr rfl, by rw [ht1eq]; congr 2⟩
        obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
        obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
        rw [h1, h2] at hsum_lt ⊢; rw [ha5']
        have hres := goodHighAt_small_triple (j := 0) (by rcases hc1 with rfl | rfl <;> simp)
          (by rcases hc2 with rfl | rfl <;> simp) hsum_lt
          (Or.inl ⟨rfl, hL2, by rcases hc1 with rfl | rfl <;> simp, by rcases hc2 with rfl | rfl <;> simp,
            by omega, by omega⟩)
        simpa using hres
      · -- t1 < t2 - 1
        rcases hsub with hA | hB | hC
        · exfalso; apply hpow2; rw [hA (t2 - 1) (by omega) (by omega), show t2 - 1 - 1 = L by omega]
        · have ha5' : a (t2 - 1) = 5 * 2 ^ (L - 2) := by
            have := hB (t2 - 1) (by omega) (by omega)
            have hsub1 : t2 - 1 - 1 - 2 = L - 2 := by omega
            rw [this, hsub1]; ring
          have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 5) ∧ a u = cu * 2 ^ eu := by
            intro u hu
            by_cases hlt : u < t1
            · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
            · by_cases heq : u = t1
              · subst u; exact ⟨5, t1 - 3, Or.inr rfl, by rw [ht1eq]; congr 2⟩
              · exact ⟨5, u - 3, Or.inr rfl, by rw [hB u (by omega) hu]; congr 2⟩
          obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
          obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
          rw [h1, h2] at hsum_lt ⊢; rw [ha5']
          have hres := goodHighAt_small_triple (j := 0) (by rcases hc1 with rfl | rfl <;> simp)
            (by rcases hc2 with rfl | rfl <;> simp) hsum_lt
            (Or.inl ⟨rfl, hL2, by rcases hc1 with rfl | rfl <;> simp, by rcases hc2 with rfl | rfl <;> simp,
              by omega, by omega⟩)
          simpa using hres
        · have hL3 : 3 ≤ L := by omega
          have ha9' : a (t2 - 1) = 9 * 2 ^ (L - 3) := by
            have := hC (t2 - 1) (by omega) (by omega)
            have hsub1 : t2 - 1 - 2 - 2 = L - 3 := by omega
            rw [this, hsub1]; ring
          have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 5 ∨ cu = 9) ∧ a u = cu * 2 ^ eu ∧
              (cu = 5 → cu * 2 ^ eu < 2 ^ L) := by
            intro u hu
            by_cases hlt : u < t1
            · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega⟩
            · by_cases heq : u = t1
              · subst u
                refine ⟨5, t1 - 3, Or.inr (Or.inl rfl), by rw [ht1eq]; congr 2, fun _ => ?_⟩
                have hle : 2 ^ (t1 - 3) ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) (by omega)
                have hpow : 2 ^ L = 8 * 2 ^ (L - 3) := by
                  exact pow2_shift (k := 3) (by omega)
                have hpos : 0 < 2 ^ (L - 3) := Nat.pow_pos (by decide)
                omega
              · exact ⟨9, u - 4, Or.inr (Or.inr rfl), by
                  have := hC u (by omega) hu
                  have hsub1 : u - 2 - 2 = u - 4 := by omega
                  rw [this, hsub1]; ring, by omega⟩
          obtain ⟨c1, e1, hc1, h1, h5_1⟩ := hform p hp
          obtain ⟨c2, e2, hc2, h2, h5_2⟩ := hform q hq
          rw [h1, h2] at hsum_lt ⊢; rw [ha9']
          have hres := goodHighAt_small_triple (j := 1) (by rcases hc1 with rfl | rfl | rfl <;> simp)
            (by rcases hc2 with rfl | rfl | rfl <;> simp) hsum_lt
            (Or.inr (Or.inl ⟨rfl, hL3, Or.inr ⟨hc1, hc2⟩, by omega, by omega, h5_1, h5_2⟩))
          simpa using hres
    · by_cases hd3 : d0 = 3
      · subst hd3
        have hL3 : 3 ≤ L := by omega
        by_cases ht2_t1 : t2 - 1 = t1
        · have ha9' : a (t2 - 1) = 9 * 2 ^ (L - 3) := by
            rw [ht2_t1, ht1eq, show t1 - 1 - 3 = L - 3 by omega]; ring
          have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 9) ∧ a u = cu * 2 ^ eu := by
            intro u hu
            by_cases hlt : u < t1
            · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
            · have heq : u = t1 := by omega
              subst u; exact ⟨9, t1 - 4, Or.inr rfl, by rw [ht1eq]; congr 2⟩
          obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
          obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
          rw [h1, h2] at hsum_lt ⊢; rw [ha9']
          have hres := goodHighAt_small_triple (j := 1) (by rcases hc1 with rfl | rfl <;> simp)
            (by rcases hc2 with rfl | rfl <;> simp) hsum_lt
            (Or.inr (Or.inl ⟨rfl, hL3, Or.inl ⟨by rcases hc1 with rfl | rfl <;> simp, by rcases hc2 with rfl | rfl <;> simp⟩,
              by omega, by omega, by omega, by omega⟩))
          simpa using hres
        · rcases hsub with hA | hB | hC
          · exfalso; apply hpow2; rw [hA (t2 - 1) (by omega) (by omega), show t2 - 1 - 1 = L by omega]
          · have ha9' : a (t2 - 1) = 9 * 2 ^ (L - 3) := by
              have := hB (t2 - 1) (by omega) (by omega)
              have hsub1 : t2 - 1 - 1 - 3 = L - 3 := by omega
              rw [this, hsub1]; ring
            have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 9) ∧ a u = cu * 2 ^ eu := by
              intro u hu
              by_cases hlt : u < t1
              · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring⟩
              · by_cases heq : u = t1
                · subst u; exact ⟨9, t1 - 4, Or.inr rfl, by rw [ht1eq]; congr 2⟩
                · exact ⟨9, u - 4, Or.inr rfl, by rw [hB u (by omega) hu]; congr 2⟩
            obtain ⟨c1, e1, hc1, h1⟩ := hform p hp
            obtain ⟨c2, e2, hc2, h2⟩ := hform q hq
            rw [h1, h2] at hsum_lt ⊢; rw [ha9']
            have hres := goodHighAt_small_triple (j := 1) (by rcases hc1 with rfl | rfl <;> simp)
              (by rcases hc2 with rfl | rfl <;> simp) hsum_lt
              (Or.inr (Or.inl ⟨rfl, hL3, Or.inl ⟨by rcases hc1 with rfl | rfl <;> simp, by rcases hc2 with rfl | rfl <;> simp⟩,
                by omega, by omega, by omega, by omega⟩))
            simpa using hres
          · have hL4 : 4 ≤ L := by omega
            have ha17' : a (t2 - 1) = 17 * 2 ^ (L - 4) := by
              have := hC (t2 - 1) (by omega) (by omega)
              have hsub1 : t2 - 1 - 2 - 3 = L - 4 := by omega
              rw [this, hsub1]; ring
            have hform : ∀ u < t2, ∃ cu eu, (cu = 1 ∨ cu = 9 ∨ cu = 17) ∧ a u = cu * 2 ^ eu ∧
                (cu = 9 → cu * 2 ^ eu < 2 ^ L) := by
              intro u hu
              by_cases hlt : u < t1
              · exact ⟨1, u, Or.inl rfl, by rw [h0 u hlt]; ring, by omega⟩
              · by_cases heq : u = t1
                · subst u
                  refine ⟨9, t1 - 4, Or.inr (Or.inl rfl), by rw [ht1eq]; congr 2, fun _ => ?_⟩
                  have hle : 2 ^ (t1 - 4) ≤ 2 ^ (L - 4) := Nat.pow_le_pow_right (by decide) (by omega)
                  have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
                    exact pow2_shift (k := 4) (by omega)
                  have hpos : 0 < 2 ^ (L - 4) := Nat.pow_pos (by decide)
                  omega
                · exact ⟨17, u - 5, Or.inr (Or.inr rfl), by
                    have := hC u (by omega) hu
                    have hsub1 : u - 2 - 3 = u - 5 := by omega
                    rw [this, hsub1]; ring, by omega⟩
            obtain ⟨c1, e1, hc1, h1, h9_1⟩ := hform p hp
            obtain ⟨c2, e2, hc2, h2, h9_2⟩ := hform q hq
            rw [h1, h2] at hsum_lt ⊢; rw [ha17']
            have hres := goodHighAt_small_triple (j := 2) (by rcases hc1 with rfl | rfl | rfl <;> simp)
              (by rcases hc2 with rfl | rfl | rfl <;> simp) hsum_lt
              (Or.inr (Or.inr ⟨rfl, hL4, hc1, hc2, h9_1, h9_2⟩))
            simpa using hres
      · -- d0 ≥ 4: ALWAYS 3 * (a p + a q + a (t2 - 1)) < 4 * 2^(L+1) since 3 * 85 < 256!
        left
        have hd4 : 4 ≤ d0 := by omega
        have hL4 : 4 ≤ L := by omega
        have h2d0 : 16 ≤ 2 ^ d0 := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ d0 := Nat.pow_le_pow_right (by decide) hd4
        have h_17_16 : ∀ u < t2,
            let lu := if u < t1 then u else u - 1
            lu ≤ L ∧ 2 ^ lu ≤ a u ∧ 16 * a u ≤ 17 * 2 ^ lu := by
          intro u hu
          by_cases hlt : u < t1
          · simp only [hlt, ↓reduceIte]; rw [h0 u hlt]; refine ⟨by omega, le_rfl, by omega⟩
          · simp only [hlt, ↓reduceIte]
            refine ⟨by omega, ?_, ?_⟩
            · by_cases heq : u = t1
              · subst u; rw [ht1eq]
                have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
              · rcases hsub with hA | hB | hC
                · rw [hA u (by omega) hu]
                · rw [hB u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ d0 * 2 ^ (u - 1 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
                · rw [hC u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
            · by_cases heq : u = t1
              · subst u; rw [ht1eq]
                have hpow : 2 ^ (t1 - 1) = 2 ^ d0 * 2 ^ (t1 - 1 - d0) := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow]; nlinarith [Nat.one_le_pow (t1 - 1 - d0) 2 (by decide)]
              · rcases hsub with hA | hB | hC
                · rw [hA u (by omega) hu]; omega
                · rw [hB u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ d0 * 2 ^ (u - 1 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hpow]; nlinarith [Nat.one_le_pow (u - 1 - d0) 2 (by decide)]
                · rw [hC u (by omega) hu]
                  have hpow : 2 ^ (u - 1) = 2 ^ (d0 + 1) * 2 ^ (u - 2 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  have h2d1 : 32 ≤ 2 ^ (d0 + 1) := by rw [pow_succ]; omega
                  rw [hpow]; nlinarith [Nat.one_le_pow (u - 2 - d0) 2 (by decide)]
        obtain ⟨hlpL, hlp_lo, hlp_hi⟩ := h_17_16 p hp
        obtain ⟨hlqL, hlq_lo, hlq_hi⟩ := h_17_16 q hq
        obtain ⟨hltL, _, hlt_hi⟩ := h_17_16 (t2 - 1) (by omega)
        set lp := if p < t1 then p else p - 1
        set lq := if q < t1 then q else q - 1
        have hlt_le : 16 * a (t2 - 1) ≤ 17 * 2 ^ L := by
          have : 2 ^ (if t2 - 1 < t1 then t2 - 1 else t2 - 1 - 1) ≤ 2 ^ L :=
            Nat.pow_le_pow_right (by decide) hltL
          omega
        -- At least one of lp, lq is ≤ L - 1 (otherwise a p + a q ≥ 2^L + 2^L = 2^(L+1))!
        have hnotboth : lp ≤ L - 1 ∨ lq ≤ L - 1 := by
          by_contra h
          have h1 : lp = L := by omega
          have h2 : lq = L := by omega
          rw [h1] at hlp_lo; rw [h2] at hlq_lo; rw [pow_succ'] at hsum_lt; omega
        have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
        have hpowL1 : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
          exact pow2_shift (k := 2) (by omega)
        have hpos : 0 < 2 ^ (L - 1) := Nat.pow_pos (by decide)
        rcases hnotboth with h1 | h2
        · have h1' : 2 ^ lp ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) h1
          have h2' : 2 ^ lq ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hlqL
          omega
        · have h1' : 2 ^ lp ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hlpL
          have h2' : 2 ^ lq ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) h2
          omega

/-- Main inductive invariant for Regime 2 (`excess a i = 2`). -/
lemma regime2_invariant {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    {t1 t2 : ℕ} (ht1t2 : t1 < t2) (ht2m : t2 ≤ m)
    (hex1 : excess a t1 = 1) (hprev1 : ∀ u < t1, excess a u = 0)
    (hex2 : excess a t2 = 2) (hprev2 : ∀ u < t2, excess a u ≤ 1)
    (hmax2 : ∀ u ≤ m, excess a u ≤ 2) :
    ∀ i, t2 ≤ i → i ≤ m → nu (a i) ≤ 4 ∧ GoodHighAt (i - 2) (a i) := by
  have hR : R1State a t1 t2 := r1_state_of_chain ha ht1t2 (by omega) hex1 hprev1 hprev2
  have ht1pos : 1 ≤ t1 := hR.1
  have ht2ge2 : 2 ≤ t2 := by omega
  have hlog2 : ∀ i, t2 ≤ i → i ≤ m → Nat.log 2 (a i) = i - 2 := by
    intro i hi1 hi2
    have hexi : excess a i = 2 := by
      have h1 := excess_mono ha hi1 hi2
      have h2 := hmax2 i hi2
      omega
    have := log_eq_of_excess ha hi2; omega
  have hbounds2 : ∀ i, t2 ≤ i → i ≤ m → 2 ^ (i - 2) ≤ a i ∧ a i < 2 ^ (i - 1) := by
    intro i hi1 hi2
    have hb := log_bounds ha hi2
    rw [hlog2 i hi1 hi2] at hb
    have h1 : i - 2 + 1 = i - 1 := by omega
    rwa [h1] at hb
  have hr1_lt_L : ∀ u < t2, a u < 2 ^ (t2 - 1) := by
    intro u hu
    have hb := r1_bound_lt hR hu
    by_cases hlt : u < t1
    · rw [hb.1 hlt]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    · calc a u < 2 ^ u := hb.2 (by omega)
        _ ≤ 2 ^ (t2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  -- Helper: any u < t2 with 2^(t2-2) ≤ a u is either 2^(t2-2) or u = t2 - 1!
  have hr1_same_log : ∀ u < t2, 2 ^ (t2 - 2) ≤ a u → a u = 2 ^ (t2 - 2) ∨ u = t2 - 1 := by
    intro u hu hge
    by_cases heq : u = t2 - 1
    · right; exact heq
    · left
      by_cases hlt : u < t1
      · rw [hR.2.2.1 u hlt] at hge ⊢
        have hle : t2 - 2 ≤ u := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hge
        have : u = t2 - 2 := by omega
        rw [this]
      · exfalso
        have hbu := (r1_bound_lt hR hu).2 (by omega)
        have hle : 2 ^ u ≤ 2 ^ (t2 - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  -- Strong induction on i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi1 hi2
    obtain ⟨hbi1, hbi2⟩ := hbounds2 i hi1 hi2
    by_cases hi_t2 : i = t2
    · -- Base case: i = t2
      subst i
      obtain ⟨p, hp, q, hq, hsum⟩ := ha.2.2.2 t2 (by omega) hi2
      have hnu : nu (a t2) ≤ 4 := by
        rw [hsum]
        calc nu (a p + a q) ≤ nu (a p) + nu (a q) := nu_add_le _ _
          _ ≤ 2 + 2 := Nat.add_le_add (r1_nu_le_two hR hp) (r1_nu_le_two hR hq)
          _ = 4 := by decide
      have hG : GoodHighAt (t2 - 2) (a t2) := by
        rw [hsum] at hbi2 ⊢
        exact goodHighAt_of_r1_pair hR ht2ge2 hp hq hbi2
      exact ⟨hnu, hG⟩
    · by_cases hi_t2_1 : i = t2 + 1
      · -- Case i = t2 + 1
        subst i
        obtain ⟨hnu_t2, hG_t2⟩ := ih t2 (by omega) le_rfl (by omega)
        obtain ⟨hbt1, hbt2⟩ := hbounds2 t2 le_rfl (by omega)
        obtain ⟨j, hj, k, hk, hsum⟩ := ha.2.2.2 (t2 + 1) (by omega) hi2
        -- WLOG j ≤ k
        suffices hmain : ∀ j k, j ≤ k → j < t2 + 1 → k < t2 + 1 → a (t2 + 1) = a j + a k →
            nu (a (t2 + 1)) ≤ 4 ∧ GoodHighAt (t2 + 1 - 2) (a (t2 + 1)) by
          rcases le_total j k with h | h
          · exact hmain j k h hj hk hsum
          · exact hmain k j h hk hj (by omega)
        intro j k hjk hj hk hsum
        have hsub : t2 + 1 - 2 = t2 - 1 := by omega
        rw [hsub]
        by_cases hk_lt : k < t2
        · -- Both j, k < t2: apply r1_state_step_val!
          have hhi : a (t2 + 1) < 2 ^ t2 := by simpa [show t2 + 1 - 1 = t2 by omega] using hbi2
          have hlo : 2 ^ (t2 - 1) ≤ a (t2 + 1) := by simpa [show t2 + 1 - 2 = t2 - 1 by omega] using hbi1
          have hR' := r1_state_step_val hR (by omega : j < t2) hk_lt hsum hlo hhi
          have hnu' : nu (a (t2 + 1)) ≤ 2 := by
            have := r1_nu_le_two hR' (show t2 < t2 + 1 by omega)
            simpa using this
          have hG' : GoodHighAt (t2 - 1) (a (t2 + 1)) := by
            have h32 := (r1_le_three_halves hR' (show t2 < t2 + 1 by omega)).2 (by omega)
            simp only [Function.update_self] at h32
            -- Any R1 element with log = t2 - 1 is either 2^(t2-1), 3*2^(t2-2), or ≤ 5/4 * 2^(t2-1) < 4/3 * 2^(t2-1)!
            by_cases hlt43 : 3 * a (t2 + 1) < 4 * 2 ^ (t2 - 1)
            · left; exact hlt43
            · -- Check which branch of hR' can give 3 * v ≥ 4 * 2^(t2-1): ONLY 3 * 2^(t2-2)!
              rcases hR'.2.2.2 with ⟨c, _, hc⟩ | ⟨_, _, c, _, hc⟩ | ⟨c, _, hc⟩ | ⟨d0, hd0, _, _, hsub'⟩
              · by_cases htc : t2 < c
                · obtain ⟨hge2, heq⟩ := (hc t2 (by omega) (by omega)).1 htc
                  simp only [Function.update_self] at heq
                  right; left; refine ⟨by omega, ?_⟩; rw [heq]; congr 2
                · have heq := (hc t2 (by omega) (by omega)).2 (by omega)
                  simp only [Function.update_self] at heq
                  exfalso; have : 0 < 2 ^ (t2 - 1) := Nat.pow_pos (by decide); omega
              · by_cases htc : t2 < c
                · obtain ⟨hge3, heq⟩ := (hc t2 (by omega) (by omega)).1 htc
                  simp only [Function.update_self] at heq
                  exfalso
                  have hpow : 2 ^ (t2 - 1) = 4 * 2 ^ (t2 - 3) := by
                    exact pow2_shift (k := 2) (by omega)
                  have hpos : 0 < 2 ^ (t2 - 3) := Nat.pow_pos (by decide)
                  omega
                · have heq := (hc t2 (by omega) (by omega)).2 (by omega)
                  simp only [Function.update_self] at heq
                  exfalso; have : 0 < 2 ^ (t2 - 1) := Nat.pow_pos (by decide); omega
              · by_cases htc : t2 < c
                · obtain ⟨hge2, heq⟩ := (hc t2 (by omega) (by omega)).1 htc
                  simp only [Function.update_self] at heq
                  right; left; refine ⟨by omega, ?_⟩; rw [heq]; congr 2
                · obtain ⟨hge4, heq⟩ := (hc t2 (by omega) (by omega)).2 (by omega)
                  simp only [Function.update_self] at heq
                  exfalso
                  have hpow : 2 ^ (t2 - 1) = 8 * 2 ^ (t2 - 4) := by
                    exact pow2_shift (k := 3) (by omega)
                  have hpos : 0 < 2 ^ (t2 - 4) := Nat.pow_pos (by decide)
                  omega
              · exfalso
                have h2d0 : 4 ≤ 2 ^ d0 := by
                  calc 4 = 2 ^ 2 := by decide
                    _ ≤ 2 ^ d0 := Nat.pow_le_pow_right (by decide) hd0
                rcases hsub' with hA | hB | hC
                · have heq := hA t2 (by omega) (by omega)
                  simp only [Function.update_self] at heq
                  have : 0 < 2 ^ (t2 - 1) := Nat.pow_pos (by decide); omega
                · have heq := hB t2 (by omega) (by omega)
                  simp only [Function.update_self] at heq
                  have hpow : 2 ^ (t2 - 1) = 2 ^ d0 * 2 ^ (t2 - 1 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  have hpos : 0 < 2 ^ (t2 - 1 - d0) := Nat.pow_pos (by decide)
                  have hlt : 3 * (2 ^ d0 + 1) < 4 * 2 ^ d0 := by omega
                  have hmul := Nat.mul_lt_mul_of_pos_right hlt hpos
                  rw [heq, hpow] at hlt43; linarith
                · have heq := hC t2 (by omega) (by omega)
                  simp only [Function.update_self] at heq
                  have hpow : 2 ^ (t2 - 1) = 2 ^ (d0 + 1) * 2 ^ (t2 - 2 - d0) := by
                    rw [← pow_add]; congr 1; omega
                  have h2d1 : 8 ≤ 2 ^ (d0 + 1) := by rw [pow_succ]; omega
                  have hpos : 0 < 2 ^ (t2 - 2 - d0) := Nat.pow_pos (by decide)
                  have hlt : 3 * (2 ^ (d0 + 1) + 1) < 4 * 2 ^ (d0 + 1) := by omega
                  have hmul := Nat.mul_lt_mul_of_pos_right hlt hpos
                  rw [heq, hpow] at hlt43; linarith
          exact ⟨by omega, hG'⟩
        · -- k = t2
          have hkeq : k = t2 := by omega
          subst k
          by_cases hjeq : j = t2
          · -- Doubling: a (t2 + 1) = 2 * a t2
            subst j
            have h2 : a (t2 + 1) = 2 * a t2 := by omega
            rw [h2, nu_two_mul]
            refine ⟨hnu_t2, ?_⟩
            have h1 : t2 - 1 = t2 - 2 + 1 := by omega
            rw [h1]; exact goodHighAt_two_mul hG_t2
          · -- j < t2, a (t2 + 1) = a t2 + a j
            have hj_lt : j < t2 := by omega
            have hsum' : a (t2 + 1) = a t2 + a j := by omega
            by_cases haj_lt : a j < 2 ^ (t2 - 2)
            · -- Subcase a j < 2 ^ (t2 - 2): d = 1 double-carry gives nu ≤ 4, and 15/8 + 3/4 = 21/8 < 8/3 gives GoodHigh!
              have hnu' : nu (a (t2 + 1)) ≤ 4 := by
                rw [hsum']
                have hL1 : t2 - 2 + 1 = t2 - 1 := by omega
                have hcarry := nu_add_d_carry (t2 - 2) 1 (a t2) (a j) hbt1
                  (by rw [hL1]; exact hbt2) le_rfl (by omega)
                  (by rw [show t2 - 2 + 1 - 1 = t2 - 2 by omega]; exact haj_lt)
                  (by rw [show t2 - 2 + 1 = t2 + 1 - 2 by omega, ← hsum']; exact hbi1)
                have hnuj := r1_nu_le_two hR hj_lt
                omega
              have hG' : GoodHighAt (t2 - 1) (a (t2 + 1)) := by
                left
                rw [hsum']
                have h15 := goodHighAt_le_15_8 hG_t2
                -- Also a j ≤ 3/4 * 2^(t2-2)!
                have haj_34 : 4 * a j ≤ 3 * 2 ^ (t2 - 2) := by
                  have h32 := r1_le_three_halves hR hj_lt
                  by_cases hjlt1 : j < t1
                  · rw [h32.1 hjlt1] at haj_lt ⊢
                    have hle : j ≤ t2 - 3 := by
                      by_contra h
                      have : 2 ^ (t2 - 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
                      omega
                    by_cases ht23 : 3 ≤ t2
                    · have hle' : 2 ^ j ≤ 2 ^ (t2 - 3) := Nat.pow_le_pow_right (by decide) hle
                      have hpow : 2 ^ (t2 - 2) = 2 * 2 ^ (t2 - 3) := by exact pow2_shift (k := 1) (by omega)
                      omega
                    · exfalso; have ht22 : t2 = 2 := by omega
                      have hj0 : j = 0 := by omega
                      rw [ht22, hj0] at haj_lt; omega
                  · have hge := h32.2 (by omega)
                    have hle : j - 1 ≤ t2 - 3 := by
                      by_contra h
                      have : 2 ^ (t2 - 2) ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                      omega
                    by_cases ht23 : 3 ≤ t2
                    · have hle' : 2 ^ (j - 1) ≤ 2 ^ (t2 - 3) := Nat.pow_le_pow_right (by decide) hle
                      have hpow : 2 ^ (t2 - 2) = 2 * 2 ^ (t2 - 3) := by exact pow2_shift (k := 1) (by omega)
                      omega
                    · exfalso; have ht22 : t2 = 2 := by omega
                      have hj1 : j = 1 := by omega
                      have hge1 := hge.1
                      rw [ht22, hj1] at haj_lt; rw [hj1] at hge1; simp at haj_lt hge1; omega
                have hpow : 2 ^ (t2 - 1) = 2 * 2 ^ (t2 - 2) := by exact pow2_shift (k := 1) (by omega)
                have hpos : 0 < 2 ^ (t2 - 2) := Nat.pow_pos (by decide)
                omega
              exact ⟨hnu', hG'⟩
            · -- Subcase 2 ^ (t2 - 2) ≤ a j: either a j = 2 ^ (t2 - 2), or j = t2 - 1!
              rcases hr1_same_log j hj_lt (by omega) with haj_pow | hj_eq
              · -- a j = 2 ^ (t2 - 2)
                have hnu' : nu (a (t2 + 1)) ≤ 4 := by
                  rw [hsum', haj_pow]
                  have hL1 : t2 - 2 + 1 = t2 - 1 := by omega
                  rw [nu_add_pow_same_log (t2 - 2) (a t2) hbt1 (by rw [hL1]; exact hbt2)]
                  exact hnu_t2
                have hG' : GoodHighAt (t2 - 1) (a (t2 + 1)) := by
                  rw [hsum', haj_pow]
                  have h1 : t2 - 1 = t2 - 2 + 1 := by omega
                  rw [h1]; exact goodHighAt_add_pow hG_t2
                exact ⟨hnu', hG'⟩
              · -- j = t2 - 1!
                subst hj_eq
                obtain ⟨p, hp, q, hq, hsum_t2⟩ := ha.2.2.2 t2 (by omega) (by omega)
                have hnu' : nu (a (t2 + 1)) ≤ 4 := by
                  rw [hsum', hsum_t2]
                  -- WLOG a p ≤ a q:
                  suffices hnu_pq : ∀ p q, p < t2 → q < t2 → a p ≤ a q → a t2 = a p + a q →
                      nu (a p + a q + a (t2 - 1)) ≤ 4 by
                    rcases le_total (a p) (a q) with h | h
                    · exact hnu_pq p q hp hq h hsum_t2
                    · rw [add_comm (a p) (a q)]; exact hnu_pq q p hq hp h (by omega)
                  intro p q hp hq hpq hsum_t2
                  by_cases hq_lt : a q < 2 ^ (t2 - 2)
                  · -- Both a p, a q < 2^(t2-2), while a p + a q = a t2 ≥ 2^(t2-2): carry!
                    have hcarry := nu_add_carry_one (t2 - 2) (a p) (a q) (by omega) hq_lt (by omega)
                    have hnup := r1_nu_le_two hR hp
                    have hnuq := r1_nu_le_two hR hq
                    have hnu_t2_3 : nu (a p + a q) ≤ 3 := by omega
                    -- Write a p + a q = 2^(t2-2) + R (nu R ≤ 2) and a (t2 - 1) = 2^(t2-2) + S (nu S ≤ 1)
                    set R := a p + a q - 2 ^ (t2 - 2)
                    set S := a (t2 - 1) - 2 ^ (t2 - 2)
                    have hRlt : R < 2 ^ (t2 - 2) := by
                      have : 2 ^ (t2 - 1) = 2 * 2 ^ (t2 - 2) := by exact pow2_shift (k := 1) (by omega)
                      omega
                    have hSlt : S < 2 ^ (t2 - 2) := by
                      have h1 := hr1_lt_L (t2 - 1) (by omega)
                      have : 2 ^ (t2 - 1) = 2 * 2 ^ (t2 - 2) := by exact pow2_shift (k := 1) (by omega)
                      omega
                    have hnuR : nu R ≤ 2 := by
                      have heq : a p + a q = 1 * 2 ^ (t2 - 2) + R := by omega
                      rw [heq, nu_add_pow_two_mul 1 R (t2 - 2) hRlt, nu_one] at hnu_t2_3
                      omega
                    have hnuS : nu S ≤ 1 := by
                      have hnu_j := r1_nu_le_two hR (show t2 - 1 < t2 by omega)
                      have heq : a (t2 - 1) = 1 * 2 ^ (t2 - 2) + S := by omega
                      rw [heq, nu_add_pow_two_mul 1 S (t2 - 2) hSlt, nu_one] at hnu_j
                      omega
                    have htot : a p + a q + a (t2 - 1) = 2 ^ (t2 - 1) + (R + S) := by
                      have : 2 ^ (t2 - 1) = 2 * 2 ^ (t2 - 2) := by exact pow2_shift (k := 1) (by omega)
                      omega
                    rw [htot]
                    calc nu (2 ^ (t2 - 1) + (R + S))
                        ≤ nu (2 ^ (t2 - 1)) + nu (R + S) := nu_add_le _ _
                      _ ≤ 1 + (nu R + nu S) := by rw [nu_pow_two]; linarith [nu_add_le R S]
                      _ ≤ 4 := by omega
                  · -- 2^(t2-2) ≤ a q: so either a q = 2^(t2-2) or q = t2 - 1!
                    rcases hr1_same_log q hq (by omega) with haq_pow | hq_eq
                    · have hre : a p + a q + a (t2 - 1) = (a (t2 - 1) + 2 ^ (t2 - 2)) + a p := by omega
                      rw [hre]
                      have hL1 : t2 - 2 + 1 = t2 - 1 := by omega
                      have hnu_add : nu (a (t2 - 1) + 2 ^ (t2 - 2)) = nu (a (t2 - 1)) :=
                        nu_add_pow_same_log (t2 - 2) (a (t2 - 1)) (by omega)
                          (by rw [hL1]; exact hr1_lt_L (t2 - 1) (by omega))
                      calc nu ((a (t2 - 1) + 2 ^ (t2 - 2)) + a p)
                          ≤ nu (a (t2 - 1) + 2 ^ (t2 - 2)) + nu (a p) := nu_add_le _ _
                        _ = nu (a (t2 - 1)) + nu (a p) := by rw [hnu_add]
                        _ ≤ 2 + 2 := Nat.add_le_add (r1_nu_le_two hR (by omega)) (r1_nu_le_two hR hp)
                        _ = 4 := by decide
                    · subst hq_eq
                      have hre : a p + a (t2 - 1) + a (t2 - 1) = 2 * a (t2 - 1) + a p := by omega
                      rw [hre]
                      calc nu (2 * a (t2 - 1) + a p)
                          ≤ nu (2 * a (t2 - 1)) + nu (a p) := nu_add_le _ _
                        _ = nu (a (t2 - 1)) + nu (a p) := by rw [nu_two_mul]
                        _ ≤ 2 + 2 := Nat.add_le_add (r1_nu_le_two hR (by omega)) (r1_nu_le_two hR hp)
                        _ = 4 := by decide
                have hG' : GoodHighAt (t2 - 1) (a (t2 + 1)) := by
                  have hgt : a (t2 - 1) < a p + a q := by
                    rw [← hsum_t2]
                    exact ha.2.1 (show t2 - 1 ≤ m by omega) ht2m (by omega)
                  rw [hsum', hsum_t2]
                  exact goodHighAt_of_r1_triple hR ht2ge2 hp hq hgt (by rw [← hsum_t2]; exact hbt2)
                    (by rw [← hsum_t2]; exact hG_t2)
                exact ⟨hnu', hG'⟩
      · -- Case i ≥ t2 + 2!
        have hi_ge : t2 + 2 ≤ i := by omega
        let L := i - 3
        have hL_i2 : i - 2 = L + 1 := by omega
        have hL_i1 : i - 1 = L + 2 := by omega
        obtain ⟨hnu_1, hG_1⟩ := ih (i - 1) (by omega) (by omega) (by omega)
        have hG_1' : GoodHighAt L (a (i - 1)) := by
          rw [show i - 1 - 2 = L by omega] at hG_1; exact hG_1
        obtain ⟨hb1_lo, hb1_hi⟩ := hbounds2 (i - 1) (by omega) (by omega)
        have hb1_lo' : 2 ^ L ≤ a (i - 1) := by rw [show i - 1 - 2 = L by omega] at hb1_lo; exact hb1_lo
        have hb1_hi' : a (i - 1) < 2 ^ (L + 1) := by rw [show i - 1 - 1 = L + 1 by omega] at hb1_hi; exact hb1_hi
        -- Every u ≤ i - 2 satisfies a u < 2^L!
        have hlt_L : ∀ u ≤ i - 2, a u < 2 ^ L := by
          intro u hu
          have hlu : Nat.log 2 (a u) < L := by
            have hm := Nat.log_mono_right (b := 2) (chain_mono ha hu (by omega : i - 2 ≤ m))
            have hl2 := hlog2 (i - 2) (by omega) (by omega)
            omega
          have hbu := (log_bounds ha (by omega : u ≤ m)).2
          calc a u < 2 ^ (Nat.log 2 (a u) + 1) := hbu
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        obtain ⟨j, hj, k, hk, hsum⟩ := ha.2.2.2 i (by omega) hi2
        suffices hmain : ∀ j k, j ≤ k → j < i → k < i → a i = a j + a k →
            nu (a i) ≤ 4 ∧ GoodHighAt (L + 1) (a i) by
          have hres : nu (a i) ≤ 4 ∧ GoodHighAt (L + 1) (a i) := by
            rcases le_total j k with h | h
            · exact hmain j k h hj hk hsum
            · exact hmain k j h hk hj (by omega)
          rw [hL_i2]; exact hres
        intro j k hjk hj hk hsum
        -- Must have k = i - 1 (since a u < 2^L for all u ≤ i - 2 and a i ≥ 2^(L+1))!
        have hk_eq : k = i - 1 := by
          by_contra hne
          have h1 := hlt_L k (by omega)
          have h2 := hlt_L j (by omega)
          rw [hL_i2, pow_succ'] at hbi1; omega
        subst hk_eq
        by_cases hj_eq : j = i - 1
        · -- Doubling
          subst hj_eq
          have h2 : a i = 2 * a (i - 1) := by omega
          rw [h2, nu_two_mul]
          exact ⟨hnu_1, goodHighAt_two_mul hG_1'⟩
        · -- Non-doubling big step: j ≤ i - 2, a i = a (i - 1) + a j ≥ 2^(L+1)
          have hj_le : j ≤ i - 2 := by omega
          have hsum' : a i = a (i - 1) + a j := by omega
          have hbi1' : 2 ^ (L + 1) ≤ a (i - 1) + a j := by rw [← hsum', ← hL_i2]; exact hbi1
          -- 1. Prove GoodHighAt (L + 1) (a i):
          have hG_i : GoodHighAt (L + 1) (a i) := by
            rw [hsum']
            by_cases hj_i2 : j = i - 2
            · subst hj_i2
              have hL1 : 1 ≤ L := by omega
              obtain ⟨_, hG_2⟩ := ih (i - 2) (by omega) (by omega) (by omega)
              have hG_2' : GoodHighAt (L - 1) (a (i - 2)) := by
                rw [show i - 2 - 2 = L - 1 by omega] at hG_2; exact hG_2
              have h2y : a (i - 1) ≤ 2 * a (i - 2) := by
                have := chain_step_le_two_mul ha (by omega : 0 < i - 1) (by omega)
                rw [show i - 1 - 1 = i - 2 by omega] at this; exact this
              exact goodHighAt_add_step_ge2 hL1 h2y hG_1' hG_2'
            · -- j ≤ i - 3, so 4 * a j ≤ 3 * 2^L and 8 * a (i - 1) ≤ 15 * 2^L => 3*(a(i-1)+a j) < 4*2^(L+1)!
              left
              have hL1 : 1 ≤ L := by omega
              have h15 := goodHighAt_le_15_8 hG_1'
              have haj_34 : 4 * a j ≤ 3 * 2 ^ L := by
                have hj3 : j ≤ i - 3 := by omega
                have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                by_cases hj_t2 : t2 ≤ j
                · have hb := (hbounds2 j hj_t2 (by omega)).2
                  have hlt : a j < 2 ^ (L - 1) := calc
                    a j < 2 ^ (j - 1) := hb
                    _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
                · have h32 := r1_le_three_halves hR (by omega : j < t2)
                  by_cases hjt1 : j < t1
                  · rw [h32.1 hjt1]
                    have hle : 2 ^ j ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    omega
                  · have hge := h32.2 (by omega)
                    have hle : 2 ^ (j - 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    omega
              have hpow1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
              have hpos : 0 < 2 ^ L := Nat.pow_pos (by decide)
              omega
          -- 2. Prove nu (a i) ≤ 4:
          have hnu_i : nu (a i) ≤ 4 := by
            rw [hsum']
            by_cases hj_t2 : j < t2
            · -- j < t2 => nu (a j) ≤ 2, d = 1 double-carry gives nu ≤ 4 + 2 - 2 = 4!
              have hcarry := nu_add_d_carry L 1 (a (i - 1)) (a j) hb1_lo' hb1_hi' le_rfl (by omega)
                (by simp; exact hlt_L j hj_le) hbi1'
              have hnuj := r1_nu_le_two hR hj_t2
              omega
            · -- t2 ≤ j ≤ i - 2
              have hj_ge : t2 ≤ j := by omega
              by_cases hj_le4 : j + 4 ≤ i
              · -- d = 3 (or more): a j < 2^(L - 2), nu ≤ 4 + 4 - 4 = 4!
                obtain ⟨hnuj, _⟩ := ih j (by omega) hj_ge (by omega)
                have haj_lt : a j < 2 ^ (L - 2) := by
                  have hb := (hbounds2 j hj_ge (by omega)).2
                  calc a j < 2 ^ (j - 1) := hb
                    _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
                have hL2 : 2 ≤ L := by omega
                have hcarry := nu_add_d_carry L 3 (a (i - 1)) (a j) hb1_lo' hb1_hi' (by omega) (by omega)
                  (by rw [show L + 1 - 3 = L - 2 by omega]; exact haj_lt) hbi1'
                omega
              · by_cases hj_3 : j = i - 3
                · -- d = 2: j = i - 3 ≥ t2! Use nu_add_of_goodHighAt_d2!
                  subst hj_3
                  obtain ⟨hnuj, hGj⟩ := ih (i - 3) (by omega) hj_ge (by omega)
                  obtain ⟨hbj1, hbj2⟩ := hbounds2 (i - 3) hj_ge (by omega)
                  have hL2 : 2 ≤ L := by omega
                  have hGj' : GoodHighAt (L - 2) (a (i - 3)) := by
                    rw [show i - 3 - 2 = L - 2 by omega] at hGj; exact hGj
                  have hbj1' : 2 ^ (L - 2) ≤ a (i - 3) := by
                    rw [show i - 3 - 2 = L - 2 by omega] at hbj1; exact hbj1
                  have hbj2' : a (i - 3) < 2 ^ (L - 1) := by
                    rw [show i - 3 - 1 = L - 1 by omega] at hbj2; exact hbj2
                  have hle4 : a (i - 1) ≤ 4 * a (i - 3) := by
                    have h1 := chain_step_le_two_mul ha (by omega : 0 < i - 1) (by omega)
                    have h2 := chain_step_le_two_mul ha (by omega : 0 < i - 2) (by omega)
                    have hs1 : i - 1 - 1 = i - 2 := by omega
                    have hs2 : i - 2 - 1 = i - 3 := by omega
                    rw [hs1] at h1; rw [hs2] at h2; omega
                  exact nu_add_of_goodHighAt_d2 hL2 hb1_lo' hb1_hi' hbj1' hbj2'
                    hnu_1 hnuj hG_1' hGj' hle4 hbi1'
                · -- j = i - 2 ≥ t2! Expand a (i - 1) = a p + a q!
                  have hj_2 : j = i - 2 := by omega
                  subst hj_2
                  obtain ⟨hnu_2, hG_2⟩ := ih (i - 2) (by omega) hj_ge (by omega)
                  obtain ⟨hb2_lo, hb2_hi⟩ := hbounds2 (i - 2) hj_ge (by omega)
                  have hL1 : 1 ≤ L := by omega
                  have hG_2' : GoodHighAt (L - 1) (a (i - 2)) := by
                    rw [show i - 2 - 2 = L - 1 by omega] at hG_2; exact hG_2
                  have hb2_lo' : 2 ^ (L - 1) ≤ a (i - 2) := by
                    rw [show i - 2 - 2 = L - 1 by omega] at hb2_lo; exact hb2_lo
                  have hb2_hi' : a (i - 2) < 2 ^ L := by
                    rw [show i - 2 - 1 = L by omega] at hb2_hi; exact hb2_hi
                  obtain ⟨p, hp, q, hq, hsum1⟩ := ha.2.2.2 (i - 1) (by omega) (by omega)
                  suffices hsub_pq : ∀ p q, p ≤ q → p < i - 1 → q < i - 1 → a (i - 1) = a p + a q →
                      nu (a (i - 1) + a (i - 2)) ≤ 4 by
                    rcases le_total p q with h | h
                    · exact hsub_pq p q h hp hq hsum1
                    · exact hsub_pq q p h hq hp (by omega)
                  intro p q hpq hp hq hsum1
                  by_cases hq_lt : q < i - 2
                  · -- Only possible if i - 2 = t2 (so p, q < t2)!
                    by_cases hi2_t2 : i - 2 = t2
                    · have hR' := r1_state_step_val hR (by omega : p < t2) (by omega : q < t2) hsum1
                        (by rw [show t2 - 1 = L by omega]; exact hb1_lo')
                        (by rw [show t2 = L + 1 by omega]; exact hb1_hi')
                      have hnu1_2 : nu (a (i - 1)) ≤ 2 := by
                        have := r1_nu_le_two hR' (show t2 < t2 + 1 by omega)
                        simpa using this
                      have hcarry := nu_add_d_carry L 1 (a (i - 1)) (a (i - 2)) hb1_lo' hb1_hi'
                        le_rfl (by omega) (by simp; exact hb2_hi') hbi1'
                      omega
                    · exfalso
                      -- For i - 2 > t2, every u ≤ i - 3 has a u < 2^(L-1), so a p + a q < 2^L ≤ a (i - 1)!
                      have hlt_L1 : ∀ u ≤ i - 3, a u < 2 ^ (L - 1) := by
                        intro u hu
                        have hm := Nat.log_mono_right (b := 2) (chain_mono ha hu (by omega : i - 3 ≤ m))
                        have hl3 := hlog2 (i - 3) (by omega) (by omega)
                        have hbu := (log_bounds ha (by omega : u ≤ m)).2
                        calc a u < 2 ^ (Nat.log 2 (a u) + 1) := hbu
                          _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                      have h1 := hlt_L1 p (by omega)
                      have h2 := hlt_L1 q (by omega)
                      have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                      omega
                  · -- q = i - 2
                    have hq_eq : q = i - 2 := by omega
                    subst hq_eq
                    by_cases hp_eq : p = i - 2
                    · -- a (i - 1) = 2 * a (i - 2) => a i = 3 * a (i - 2)!
                      subst hp_eq
                      have h3z : a (i - 1) + a (i - 2) = 3 * a (i - 2) := by omega
                      rw [h3z]
                      have hge : 4 * 2 ^ (L - 1) ≤ 3 * a (i - 2) := by
                        have hpow : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
                          exact pow2_shift (k := 2) (by omega)
                        omega
                      exact nu_three_mul_of_goodHighAt hG_2' hge
                    · -- p < i - 2: a (i - 1) + a (i - 2) = 2 * a (i - 2) + a p!
                      have hre : a (i - 1) + a (i - 2) = 2 * a (i - 2) + a p := by omega
                      rw [hre]
                      have hx1 : 2 ^ L ≤ 2 * a (i - 2) := by
                        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by exact pow2_shift (k := 1) (by omega)
                        omega
                      have hx2 : 2 * a (i - 2) < 2 ^ (L + 1) := by rw [pow_succ']; omega
                      have hsum_2p : 2 ^ (L + 1) ≤ 2 * a (i - 2) + a p := by omega
                      by_cases hp_t2 : p < t2
                      · -- p < t2: a p < 2^L (since p < i - 2 ≤ i - 2!) and nu (a p) ≤ 2 -> double-carry d = 1!
                        have hap_lt : a p < 2 ^ L := hlt_L p (by omega)
                        have hcarry := nu_add_d_carry L 1 (2 * a (i - 2)) (a p) hx1 hx2
                          le_rfl (by omega) (by simp; exact hap_lt) hsum_2p
                        rw [nu_two_mul] at hcarry
                        have hnup := r1_nu_le_two hR hp_t2
                        omega
                      · have hp_ge : t2 ≤ p := by omega
                        by_cases hp_le4 : p + 4 ≤ i
                        · -- p ≤ i - 4: a p < 2^(L - 2), d = 3 carry!
                          obtain ⟨hnup, _⟩ := ih p (by omega) hp_ge (by omega)
                          have hap_lt : a p < 2 ^ (L - 2) := by
                            have hb := (hbounds2 p hp_ge (by omega)).2
                            calc a p < 2 ^ (p - 1) := hb
                              _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by decide) (by omega)
                          have hL2 : 2 ≤ L := by omega
                          have hcarry := nu_add_d_carry L 3 (2 * a (i - 2)) (a p) hx1 hx2
                            (by omega) (by omega)
                            (by rw [show L + 1 - 3 = L - 2 by omega]; exact hap_lt) hsum_2p
                          rw [nu_two_mul] at hcarry
                          omega
                        · -- p = i - 3 ≥ t2! Use nu_add_of_goodHighAt_d2 on X = 2 * a (i - 2), Y = a (i - 3)!
                          have hp_eq3 : p = i - 3 := by omega
                          subst hp_eq3
                          obtain ⟨hnup, hGp⟩ := ih (i - 3) (by omega) hp_ge (by omega)
                          obtain ⟨hbp1, hbp2⟩ := hbounds2 (i - 3) hp_ge (by omega)
                          have hL2 : 2 ≤ L := by omega
                          have hGp' : GoodHighAt (L - 2) (a (i - 3)) := by
                            rw [show i - 3 - 2 = L - 2 by omega] at hGp; exact hGp
                          have hbp1' : 2 ^ (L - 2) ≤ a (i - 3) := by
                            rw [show i - 3 - 2 = L - 2 by omega] at hbp1; exact hbp1
                          have hbp2' : a (i - 3) < 2 ^ (L - 1) := by
                            rw [show i - 3 - 1 = L - 1 by omega] at hbp2; exact hbp2
                          have h2z_le4 : 2 * a (i - 2) ≤ 4 * a (i - 3) := by
                            have h2 := chain_step_le_two_mul ha (by omega : 0 < i - 2) (by omega)
                            have hs : i - 2 - 1 = i - 3 := by omega
                            rw [hs] at h2; omega
                          have hG_2x : GoodHighAt L (2 * a (i - 2)) := by
                            have h1 : L = L - 1 + 1 := by omega
                            rw [h1]; exact goodHighAt_two_mul hG_2'
                          have hnu_2x : nu (2 * a (i - 2)) ≤ 4 := by rw [nu_two_mul]; exact hnu_2
                          exact nu_add_of_goodHighAt_d2 hL2 hx1 hx2 hbp1' hbp2'
                            hnu_2x hnup hG_2x hGp' h2z_le4 hsum_2p
          exact ⟨hnu_i, hG_i⟩

/-- Knuth's Theorem B: any addition chain with at most 2 small steps ends at a number with
binary digit sum at most 4. -/
theorem knuth_theorem_B {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    (hm : excess a m ≤ 2) : nu n ≤ 4 := by
  have hall : ∀ u ≤ m, excess a u ≤ 2 := fun u hu => (excess_mono ha hu le_rfl).trans hm
  by_cases h0 : ∀ u ≤ m, excess a u = 0
  · have := regime0 ha le_rfl (h0 m le_rfl)
    rw [← ha.2.2.1, this, nu_pow_two]; omega
  · push Not at h0
    -- Let t1 be the least u ≤ m with excess a u ≥ 1
    classical
    let P1 : ℕ → Prop := fun u => u ≤ m ∧ 1 ≤ excess a u
    have hP1 : ∃ u, P1 u := by
      obtain ⟨u, hu, hne⟩ := h0
      exact ⟨u, hu, by omega⟩
    let t1 := Nat.find hP1
    have ht1_spec : P1 t1 := Nat.find_spec hP1
    have hprev1 : ∀ u < t1, excess a u = 0 := by
      intro u hu
      have hnot := Nat.find_min hP1 hu
      simp only [P1, not_and, not_le] at hnot
      have := hnot (by omega)
      omega
    have ht1_pos : 0 < t1 := by
      by_contra h
      have : t1 = 0 := by omega
      have h1 := ht1_spec.2
      rw [this, excess_zero ha] at h1; omega
    have hex1 : excess a t1 = 1 := by
      have hstep := excess_step ha ht1_pos ht1_spec.1
      have hprev := hprev1 (t1 - 1) (by omega)
      rcases hstep with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
    by_cases h1 : ∀ u ≤ m, excess a u ≤ 1
    · have hR := r1_state_of_chain ha (show t1 < m + 1 by omega) le_rfl hex1 hprev1
        (fun u hu => h1 u (by omega))
      have hnu := r1_nu_le_two hR (show m < m + 1 by omega)
      rw [← ha.2.2.1]; omega
    · push Not at h1
      let P2 : ℕ → Prop := fun u => u ≤ m ∧ 2 ≤ excess a u
      have hP2 : ∃ u, P2 u := by
        obtain ⟨u, hu, hgt⟩ := h1
        exact ⟨u, hu, by omega⟩
      let t2 := Nat.find hP2
      have ht2_spec : P2 t2 := Nat.find_spec hP2
      have hprev2 : ∀ u < t2, excess a u ≤ 1 := by
        intro u hu
        have hnot := Nat.find_min hP2 hu
        simp only [P2, not_and, not_le] at hnot
        have := hnot (by omega)
        omega
      have ht1t2 : t1 < t2 := by
        by_contra h
        have hle : t2 ≤ t1 := by omega
        have hm1 := excess_mono ha hle ht1_spec.1
        omega
      have hex2 : excess a t2 = 2 := by
        have h2 := hall t2 ht2_spec.1
        have h2' := ht2_spec.2
        omega
      have hres := regime2_invariant ha ht1t2 ht2_spec.1 hex1 hprev1 hex2 hprev2 hall m ht2_spec.1 le_rfl
      rw [← ha.2.2.1]
      exact hres.1

end OMA.UtzH1Proof

theorem OMA.solution : OMA.R_utz_addition_chain_length_counts_R1_H1_R1.H1 := by
  intro r x _ hlo hhi hlen
  obtain ⟨a, ha⟩ := chain_exists (2 * x + 1) (by omega)
  have hlog : Nat.log 2 (2 * x + 1) = r := by
    have h1 : r ≤ Nat.log 2 (2 * x + 1) :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    have h2 : Nat.log 2 (2 * x + 1) < r + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hhi
    omega
  have hex : OMA.UtzH1Proof.excess a (additionChainLength (2 * x + 1)) ≤ 2 := by
    unfold OMA.UtzH1Proof.excess
    rw [ha.2.2.1, hlog]
    omega
  exact OMA.UtzH1Proof.knuth_theorem_B ha hex


