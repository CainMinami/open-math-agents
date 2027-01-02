import OMAReductions.R_mse_4887134_R3_H2_R1_H2_R1

/-
The repeated-squaring and Lucas proofs are adapted from @Energetix39
on the preceding interval. The four surviving indices 353, 408, 438, 534
all admit the same witness 38.

For 302 ≤ k ≤ 602 with k % 20 ≠ 3, the number N = 3 * 2 ^ k + 1 is prime whenever 2 ^ (N - 1) ≡ 1 (mod N).
Each k is settled in the kernel by repeated squaring modulo N: either 8 ^ (2 ^ k) is not 1 modulo N, so the
congruence fails, or a base a passes the Lucas test for N - 1 = 3 * 2 ^ k (the prime divisors are 2 and 3).
-/

namespace Lift302

/-- Evaluate a natural number before passing it on (keeps kernel terms small). -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

/-- `sq N j x` squares `x` modulo `N`, `j` times. -/
def sq (N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => force (Nat.mod (Nat.mul x x) N) fun y => sq N j y

theorem sq_modEq (N : ℕ) : ∀ j x : ℕ, sq N j x ≡ x ^ 2 ^ j [MOD N] := by
  intro j
  induction j with
  | zero => intro x; simp [sq, Nat.ModEq]
  | succ j ih =>
    intro x
    have h1 : sq N (j + 1) x = sq N j (x * x % N) := by
      show force _ _ = _
      rw [force_eq]
      rfl
    rw [h1]
    refine (ih (x * x % N)).trans ?_
    have h2 : x * x % N ≡ x * x [MOD N] := Nat.mod_modEq _ _
    have h3 := h2.pow (2 ^ j)
    have h4 : (x * x) ^ 2 ^ j = x ^ 2 ^ (j + 1) := by
      rw [← pow_two, ← pow_mul, pow_succ, Nat.mul_comm]
    rw [h4] at h3
    exact h3

/-- The modulus. -/
def modulus (k : ℕ) : ℕ := Nat.succ (Nat.mul 3 (Nat.pow 2 k))

theorem modulus_eq (k : ℕ) : modulus k = 3 * 2 ^ k + 1 := rfl

/-- The congruence `2 ^ (N - 1) ≡ 1` fails. -/
def chkC (k : ℕ) : Bool :=
  !(Nat.beq (Nat.mod (sq (modulus k) k 8) (modulus k)) 1)

/-- The base `a` passes the Lucas test for `N`. -/
def chkP (k a : ℕ) : Bool :=
  force (Nat.mod (Nat.mul (Nat.mul a a) a) (modulus k)) fun b =>
    Nat.beq (Nat.mod (sq (modulus k) k b) (modulus k)) 1 &&
    (!(Nat.beq (Nat.mod (sq (modulus k) (Nat.pred k) b) (modulus k)) 1) &&
     !(Nat.beq (Nat.mod (sq (modulus k) k a) (modulus k)) 1))

theorem one_lt_modulus (k : ℕ) : 1 < modulus k := by
  have : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [modulus_eq]; omega

theorem chkC_sound (k : ℕ) (h : chkC k = true)
    (hc : 2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1]) : False := by
  rw [← modulus_eq] at hc
  unfold chkC at h
  rw [Bool.not_eq_true'] at h
  have h8 : (2 : ℕ) ^ (3 * 2 ^ k) = 8 ^ 2 ^ k := by rw [pow_mul]; norm_num
  rw [h8] at hc
  have h1 : sq (modulus k) k 8 ≡ 1 [MOD modulus k] := (sq_modEq _ k 8).trans hc
  have h2 : sq (modulus k) k 8 % modulus k = 1 := by
    have := h1
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt (one_lt_modulus k)]
  have h3 : Nat.beq (Nat.mod (sq (modulus k) k 8) (modulus k)) 1 = true := by
    have e : Nat.mod (sq (modulus k) k 8) (modulus k) = 1 := h2
    rw [e]; rfl
  rw [h3] at h
  exact Bool.noConfusion h

theorem modEq_one_of_beq {N x : ℕ} (hN : 1 < N) (h : Nat.beq (Nat.mod x N) 1 = true) :
    x ≡ 1 [MOD N] := by
  have h' : x % N = 1 := Nat.eq_of_beq_eq_true h
  unfold Nat.ModEq
  rw [h', Nat.mod_eq_of_lt hN]

theorem not_modEq_one_of_beq {N x : ℕ} (hN : 1 < N) (h : (!(Nat.beq (Nat.mod x N) 1)) = true) :
    ¬ x ≡ 1 [MOD N] := by
  intro hx
  unfold Nat.ModEq at hx
  rw [Nat.mod_eq_of_lt hN] at hx
  have h' : Nat.beq (Nat.mod x N) 1 = true := by
    have e : Nat.mod x N = 1 := hx
    rw [e]; rfl
  rw [h'] at h
  exact Bool.noConfusion h

theorem chkP_sound (k a : ℕ) (hk : 1 ≤ k) (h : chkP k a = true) : (3 * 2 ^ k + 1).Prime := by
  rw [← modulus_eq]
  have hN := one_lt_modulus k
  unfold chkP at h
  rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hb : a * a * a % modulus k ≡ a ^ 3 [MOD modulus k] := by
    have : a * a * a = a ^ 3 := by ring
    rw [← this]; exact Nat.mod_modEq _ _
  have e1 : a ^ (3 * 2 ^ k) ≡ 1 [MOD modulus k] := by
    have := (sq_modEq (modulus k) k (a * a * a % modulus k)).symm.trans (modEq_one_of_beq hN h1)
    rw [pow_mul]
    exact (hb.pow (2 ^ k)).symm.trans this
  have e2 : ¬ a ^ (3 * 2 ^ (k - 1)) ≡ 1 [MOD modulus k] := by
    intro hx
    apply not_modEq_one_of_beq hN h2
    rw [pow_mul] at hx
    exact ((sq_modEq (modulus k) (k - 1) (a * a * a % modulus k)).trans (hb.pow (2 ^ (k - 1)))).trans hx
  have e3 : ¬ a ^ 2 ^ k ≡ 1 [MOD modulus k] := by
    intro hx
    exact not_modEq_one_of_beq hN h3 ((sq_modEq (modulus k) k a).trans hx)
  have hpred : modulus k - 1 = 3 * 2 ^ k := by rw [modulus_eq]; omega
  have cast : ∀ e : ℕ, ((a : ZMod (modulus k)) ^ e = 1) ↔ a ^ e ≡ 1 [MOD modulus k] := by
    intro e
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (modulus k)), ZMod.natCast_eq_natCast_iff]
  apply lucas_primality (modulus k) (a : ZMod (modulus k))
  · rw [hpred]; exact (cast _).mpr e1
  · intro q hq hdvd
    rw [hpred] at hdvd ⊢
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h3' | h2'
    · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'
      subst hq3
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact fun hx => e3 ((cast _).mp hx)
    · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2')
      subst hq2
      have hk' : 3 * 2 ^ k / 2 = 3 * 2 ^ (k - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
        rfl
      rw [hk']
      exact fun hx => e2 ((cast _).mp hx)

def good (k : ℕ) : Bool :=
  Nat.beq (Nat.mod k 20) 3 || (chkC k || chkP k 38)

set_option maxRecDepth 8192 in
private theorem test302 : (List.range' 302 50).all good = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem test352 : (List.range' 352 50).all good = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem test402 : (List.range' 402 50).all good = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem test452 : (List.range' 452 50).all good = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem test502 : (List.range' 502 50).all good = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem test552 : (List.range' 552 51).all good = true := by decide +kernel

private theorem verified {k : ℕ} (lo : 301 < k) (hi : k ≤ 602) : good k = true := by
  by_cases h302 : k < 352
  · exact List.all_eq_true.mp test302 k (by rw [List.mem_range'_1]; omega)
  by_cases h352 : k < 402
  · exact List.all_eq_true.mp test352 k (by rw [List.mem_range'_1]; omega)
  by_cases h402 : k < 452
  · exact List.all_eq_true.mp test402 k (by rw [List.mem_range'_1]; omega)
  by_cases h452 : k < 502
  · exact List.all_eq_true.mp test452 k (by rw [List.mem_range'_1]; omega)
  by_cases h502 : k < 552
  · exact List.all_eq_true.mp test502 k (by rw [List.mem_range'_1]; omega)
  exact List.all_eq_true.mp test552 k (by rw [List.mem_range'_1]; omega)

end Lift302

open Lift302 in
theorem OMA.solution : OMA.R_mse_4887134_R3_H2_R1_H2_R1.H1 := by
  intro k lo hi hk h
  have pass := verified lo hi
  simp only [good, Bool.or_eq_true] at pass
  rcases pass with hc | hc | hp
  · exact (hk (Nat.eq_of_beq_eq_true hc)).elim
  · exact (chkC_sound k hc h).elim
  · exact chkP_sound k 38 (by omega) hp
