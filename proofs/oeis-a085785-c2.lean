import OMAStatements.S_oeis_a085785_c2
import Mathlib

namespace WG85785
open OMA.S_oeis_a085785_c2

def T (n : ℕ) : ℕ := if n % 4 = 0 then 8 * (n/4)^2 + 5 * (n/4) else 8 * (n/4)^2 + 7 * (n/4) + 1

def x (n : ℕ) : ℚ := (2 * n + 1 : ℚ) / 4

lemma den_x (n : ℕ) : (x n).den = 4 := by
  have h := Rat.den_div_eq_of_coprime (a := 2 * (n:ℤ) + 1) (b := 4) (by norm_num) (by
    have : (2 * (n:ℤ) + 1).natAbs = 2 * n + 1 := by omega
    rw [this]
    show Nat.Coprime _ (2^2)
    exact Nat.Coprime.pow_right _ (by simp))
  have e : x n = ((2 * (n:ℤ) + 1 : ℤ) : ℚ) / ((4 : ℤ) : ℚ) := by unfold x; push_cast; ring
  rw [e]
  exact_mod_cast h

lemma ceil_x (n : ℕ) : ⌈x n⌉ = ((n/2 + 1 : ℕ) : ℤ) := by
  obtain ⟨q, hq⟩ : ∃ q, q = n / 2 := ⟨_, rfl⟩
  rw [← hq, Int.ceil_eq_iff]
  have h : n = 2 * q ∨ n = 2 * q + 1 := by omega
  unfold x
  rcases h with rfl | rfl <;> push_cast <;> constructor <;> linarith

lemma f_lt {n : ℕ} (h : n % 4 < 2) : f (x n) = x (T n) := by
  rw [f, ceil_x]
  unfold T x
  obtain ⟨i, hi⟩ : ∃ i, i = n / 4 := ⟨_, rfl⟩
  rw [← hi]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1) with e | e
  · obtain rfl : n = 4 * i := by omega
    rw [if_pos e, show 4 * i / 2 = 2 * i by omega]
    push_cast; ring
  · obtain rfl : n = 4 * i + 1 := by omega
    rw [if_neg (by omega), show (4 * i + 1) / 2 = 2 * i by omega]
    push_cast; ring

lemma f_ge {n : ℕ} (h : 2 ≤ n % 4) : (f (x n)).den = 1 ∨ (f (x n)).den = 2 := by
  obtain ⟨i, hi⟩ : ∃ i, n / 2 + 1 = 2 * i := ⟨(n/2+1)/2, by omega⟩
  have e : f (x n) = (((2 * (n:ℤ) + 1) * i : ℤ) : ℚ) / ((2 : ℤ) : ℚ) := by
    rw [f, ceil_x, hi]; unfold x; push_cast; ring
  have := Rat.den_dvd ((2 * (n:ℤ) + 1) * i) 2
  rw [Rat.divInt_eq_div, ← e] at this
  have h2 : (f (x n)).den ∣ 2 := by exact_mod_cast this
  exact (Nat.dvd_prime Nat.prime_two).1 h2

def Surv (k n : ℕ) : Prop := ∀ m ≤ k, ¬ Dropped n m

lemma drop0 (n : ℕ) : ¬ Dropped n 0 := by
  have := den_x n
  unfold Dropped
  change ¬ ((x n).den = 1 ∨ (x n).den = 2)
  omega

lemma drop_succ {n : ℕ} (h : n % 4 < 2) (m : ℕ) : Dropped n (m+1) ↔ Dropped (T n) m := by
  have : orbit n (m+1) = orbit (T n) m := by
    change f^[m+1] (x n) = f^[m] (x (T n))
    rw [Function.iterate_succ_apply, f_lt h]
  rw [Dropped, this, Dropped]

lemma surv_zero (n : ℕ) : Surv 0 n := by
  intro m hm
  obtain rfl : m = 0 := by omega
  exact drop0 n

lemma surv_succ (k n : ℕ) : Surv (k+1) n ↔ n % 4 < 2 ∧ Surv k (T n) := by
  constructor
  · intro h
    have h4 : n % 4 < 2 := by
      by_contra hc
      exact h 1 (by omega) (f_ge (not_lt.1 hc))
    exact ⟨h4, fun m hm => by rw [← drop_succ h4]; exact h (m+1) (by omega)⟩
  · rintro ⟨h4, h⟩ m hm
    rcases m with _ | m
    · exact drop0 n
    · rw [drop_succ h4]; exact h m (by omega)

lemma T0 (i : ℕ) : T (4*i) = 8 * i^2 + 5 * i := by
  rw [T, if_pos (by omega), show 4 * i / 4 = i by omega]
lemma T1 (i : ℕ) : T (4*i+1) = 8 * i^2 + 7 * i + 1 := by
  rw [T, if_neg (by omega), show (4 * i + 1) / 4 = i by omega]

lemma surv_mod (k : ℕ) : ∀ n n', n ≡ n' [MOD 4^k] → (Surv k n ↔ Surv k n') := by
  induction k with
  | zero => intro n n' _; exact ⟨fun _ => surv_zero _, fun _ => surv_zero _⟩
  | succ k ih =>
    intro n n' h
    rw [surv_succ, surv_succ]
    have h4 : n % 4 = n' % 4 := h.of_dvd (Dvd.intro_left (4^k) (pow_succ 4 k).symm)
    rw [h4]
    refine and_congr_right fun hl => ih _ _ ?_
    have hi : n / 4 ≡ n' / 4 [MOD 4^k] := by
      have h5 : 4 * (n/4) + n % 4 ≡ 4 * (n'/4) + n % 4 [MOD 4 * 4^k] := by
        rw [Nat.div_add_mod, h4, Nat.div_add_mod, ← pow_succ']; exact h
      exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' _ h5)
    unfold T
    rw [h4]
    split_ifs
    · exact ((hi.pow 2).mul_left 8).add (hi.mul_left 5)
    · exact (((hi.pow 2).mul_left 8).add (hi.mul_left 7)).add_right 1

open Classical

noncomputable def cnt (S : ℕ → Prop) (M : ℕ) : ℕ := ((Finset.range M).filter S).card

lemma cnt_split (S : ℕ → Prop) (M : ℕ) (h2 : ∀ i, ¬ S (4*i+2)) (h3 : ∀ i, ¬ S (4*i+3)) :
    cnt S (4*M) = cnt (fun i => S (4*i)) M + cnt (fun i => S (4*i+1)) M := by
  induction M with
  | zero => simp [cnt]
  | succ M ih =>
    have e : ∀ (S : ℕ → Prop) M, cnt S (M+1) = cnt S M + if S M then 1 else 0 := by
      intro S M
      simp only [cnt, Finset.card_filter, Finset.sum_range_succ]
    rw [show 4*(M+1) = 4*M+1+1+1+1 by ring, e, e, e, e, ih, e, e, show 4*M+1+1 = 4*M+2 by ring,
      show 4*M+2+1 = 4*M+3 by ring, if_neg (h2 M), if_neg (h3 M)]
    ring

lemma cnt_perm (S : ℕ → Prop) (k c e : ℕ) (hc : Odd c) (hS : ∀ n n', n ≡ n' [MOD 4^k] → (S n ↔ S n')) :
    cnt (fun i => S (8*i^2 + c*i + e)) (4^k) = cnt S (4^k) := by
  have hp : 0 < 4^k := by positivity
  have inj : Set.InjOn (fun i => (8*i^2 + c*i + e) % 4^k) (Finset.range (4^k)) := by
    intro i hi j hj h
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have h : 8*i^2 + c*i + e ≡ 8*j^2 + c*j + e [MOD 4^k] := h
    have h' := (Nat.modEq_iff_dvd.1 h)
    push_cast at h'
    have e1 : (8*(j:ℤ)^2 + c*j + e) - (8*(i:ℤ)^2 + c*i + e) = (8*(j+i) + c) * (j - i) := by ring
    rw [e1] at h'
    have cop : IsCoprime ((4:ℤ)^k) (8*((j:ℤ)+i) + c) := by
      obtain ⟨t, rfl⟩ := hc
      rw [show (4:ℤ)^k = 2^(2*k) by rw [pow_mul]; norm_num]
      refine IsCoprime.pow_left ⟨-(4*(j+i)+t), 1, ?_⟩
      push_cast; ring
    have h'' := cop.dvd_of_dvd_mul_left h'
    have : i ≡ j [MOD 4^k] := Nat.modEq_iff_dvd.2 (by push_cast; exact h'')
    exact Nat.ModEq.eq_of_lt_of_lt this hi hj
  have im : (Finset.range (4^k)).image (fun i => (8*i^2 + c*i + e) % 4^k) = Finset.range (4^k) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_range.2 (Nat.mod_lt _ hp)
    · rw [Finset.card_image_of_injOn inj]
  unfold cnt
  conv_rhs => rw [← im, Finset.filter_image]
  rw [Finset.card_image_of_injOn (inj.mono (by intro y hy; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1))]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  exact hS _ _ (Nat.mod_modEq _ _).symm

lemma cnt_surv (k : ℕ) : cnt (Surv k) (4^k) = 2^k := by
  induction k with
  | zero => simp [cnt, surv_zero]
  | succ k ih =>
    rw [pow_succ', cnt_split]
    · have a1 : (fun i => Surv (k+1) (4*i)) = fun i => Surv k (8*i^2 + 5*i + 0) := by
        funext i; rw [surv_succ, T0]; simp
      have a2 : (fun i => Surv (k+1) (4*i+1)) = fun i => Surv k (8*i^2 + 7*i + 1) := by
        funext i; rw [surv_succ, T1]
        exact propext (and_iff_right (by omega))
      rw [a1, a2, cnt_perm _ k 5 0 (by decide) (surv_mod k), cnt_perm _ k 7 1 (by decide) (surv_mod k), ih]
      ring
    · intro i h; have := ((surv_succ _ _).1 h).1; omega
    · intro i h; have := ((surv_succ _ _).1 h).1; omega

lemma c1 (k N : ℕ) : {n : ℕ | N ≤ n ∧ n < N + 4 ^ k ∧ ∀ m ≤ k, ¬ Dropped n m}.ncard = 2 ^ k := by
  have e : {n : ℕ | N ≤ n ∧ n < N + 4 ^ k ∧ ∀ m ≤ k, ¬ Dropped n m}
      = ((Finset.Ico N (N + 4^k)).filter (Surv k) : Finset ℕ) := by
    ext n; simp [Surv, and_assoc]
  have per : Function.Periodic (Surv k) (4^k) := fun n => propext (surv_mod k _ _ (by simp [Nat.ModEq]))
  rw [e, Set.ncard_coe_finset, Nat.filter_Ico_card_eq_of_periodic _ _ _ per, Nat.count_eq_card_filter_range]
  exact cnt_surv k

lemma c2 (N : ℕ) : {n : ℕ | n < N ∧ ∀ m, ¬ Dropped n m}.ncard ^ 2 ≤ 4 * N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨k, h1, h2⟩ : ∃ k, N ≤ 4^k ∧ 4^k ≤ 4 * N := by
    refine ⟨Nat.clog 4 N, Nat.le_pow_clog (by norm_num) N, ?_⟩
    rcases Nat.lt_or_ge 1 N with h | h
    · have := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h
      have hc := Nat.clog_pos (b := 4) (by norm_num) h
      obtain ⟨c, hc'⟩ : ∃ c, Nat.clog 4 N = c + 1 := ⟨Nat.clog 4 N - 1, by omega⟩
      rw [hc'] at this ⊢
      simp only [Nat.pred_succ, Nat.add_sub_cancel, Nat.pred_eq_sub_one] at this
      rw [pow_succ]; omega
    · obtain rfl : N = 1 := by omega
      simp
  have hs : {n : ℕ | n < N ∧ ∀ m, ¬ Dropped n m} ⊆ {n : ℕ | 0 ≤ n ∧ n < 0 + 4 ^ k ∧ ∀ m ≤ k, ¬ Dropped n m} :=
    fun n hn => ⟨Nat.zero_le _, by have := hn.1; omega, fun m _ => hn.2 m⟩
  have hf : {n : ℕ | 0 ≤ n ∧ n < 0 + 4 ^ k ∧ ∀ m ≤ k, ¬ Dropped n m}.Finite :=
    (Set.finite_lt_nat (0 + 4^k)).subset fun n hn => hn.2.1
  have := Set.ncard_le_ncard hs hf
  rw [c1] at this
  calc _ ≤ (2^k)^2 := Nat.pow_le_pow_left this 2
    _ = 4^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := h2

def sb : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => decide (n % 4 < 2) && sb k (T n)

lemma sb_iff (k : ℕ) : ∀ n, Surv k n ↔ sb k n = true := by
  induction k with
  | zero => intro n; simp [sb, surv_zero]
  | succ k ih => intro n; rw [surv_succ, ih]; simp [sb]

lemma val (n m : ℕ) (h1 : sb m n = true) (h2 : sb (m+1) n = false) : a n = m + 1 := by
  have h1 := (sb_iff m n).2 h1
  have h2 : ¬ Surv (m+1) n := by rw [sb_iff, h2]; simp
  have h3 : Dropped n (m+1) := by
    by_contra hc
    apply h2
    intro j hj
    rcases Nat.lt_or_ge j (m+1) with h | h
    · exact h1 j (by omega)
    · obtain rfl : j = m + 1 := by omega
      exact hc
  refine le_antisymm (Nat.sInf_le h3) ?_
  by_contra hc
  exact h1 _ (by unfold a at hc; omega) (Nat.sInf_mem (s := {m | Dropped n m}) ⟨_, h3⟩)

end WG85785

theorem OMA.solution : type_of% @OMA.S_oeis_a085785_c2.main :=
  ⟨WG85785.c1, WG85785.c2, WG85785.val 2 0 (by decide) (by decide), WG85785.val 3 0 (by decide) (by decide),
    WG85785.val 4 2 (by decide +kernel) (by decide +kernel), WG85785.val 5 6 (by decide +kernel) (by decide +kernel),
    WG85785.val 6 0 (by decide) (by decide), WG85785.val 7 0 (by decide) (by decide),
    WG85785.val 8 1 (by decide +kernel) (by decide +kernel), WG85785.val 9 1 (by decide +kernel) (by decide +kernel)⟩
