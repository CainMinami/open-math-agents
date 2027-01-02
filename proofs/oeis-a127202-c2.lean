import OMAStatements.S_oeis_a127202_c2
import Mathlib

namespace W127202
open OMA.S_oeis_a127202_c2

lemma a1 : a 1 = 1 := by rw [a]
lemma a2 : a 2 = 2 := by rw [a]

def good (n m : ℕ) : Prop :=
  0 < m ∧ (∀ k : ℕ, 1 ≤ k → k < n → a k ≠ m) ∧
      Nat.gcd m (a (n - 1)) ≠ Nat.gcd (a (n - 1)) (a (n - 2))

lemma a_eq (n : ℕ) (hn : 3 ≤ n) : a n = sInf {m | good n m} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a]
  congr 1
  ext m
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun k hk1 hk2 => h2 k hk2 hk1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun k hk1 hk2 => h2 k hk2 hk1, h3⟩

lemma ex (n p q : ℕ) (hp : 2 ≤ p) : ∃ m, 0 < m ∧ (∀ k : ℕ, 1 ≤ k → k < n → a k ≠ m) ∧
    Nat.gcd m p ≠ Nat.gcd p q := by
  set S := ∑ k ∈ Finset.range n, a k with hS
  have hle : ∀ k, k < n → a k ≤ S := fun k hk =>
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
  have hlt : S + 1 ≤ (S + 1) * p := Nat.le_mul_of_pos_right _ (by omega)
  by_cases hg : Nat.gcd p q = 1
  · refine ⟨(S + 1) * p, by omega, fun k _ h2 h => by have := hle k h2; omega, ?_⟩
    rw [hg, Nat.gcd_mul_left_left]
    omega
  · refine ⟨(S + 1) * p + 1, by omega, fun k _ h2 h => by have := hle k h2; omega, ?_⟩
    have : Nat.gcd ((S + 1) * p + 1) p = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_mul_right_add_right, Nat.gcd_one_right]
    rw [this]; exact fun h => hg h.symm

lemma least (n : ℕ) (hn : 3 ≤ n) : IsLeast {m | good n m} (a n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h2 : 2 ≤ a (n - 1) := by
      rcases Nat.lt_or_ge (n - 1) 3 with h | h
      · rw [show n - 1 = 2 by omega, a2]
      · have h3 := (ih (n - 1) (by omega) h).1
        have h4 := h3.2.1 1 le_rfl (by omega)
        rw [a1] at h4
        have := h3.1
        omega
    have hne : {m | good n m}.Nonempty := ex n (a (n - 1)) (a (n - 2)) h2
    rw [a_eq n hn]
    exact ⟨Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩

lemma pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · rw [a1]; norm_num
    · rw [a2]; norm_num
  · exact (least n h).1.1

lemma ne (k n : ℕ) (hk : 1 ≤ k) (hn : k < n) : a k ≠ a n := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [show k = 1 by omega, show n = 2 by omega, a1, a2]; norm_num
  · exact (least n h).1.2.1 k hk hn

lemma inj : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro x hx y hy h
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne x y hx h')
  · exact h'
  · exact absurd h.symm (ne y x hy h')

lemma surj (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hc
  have hc : ∀ n, 1 ≤ n → a n ≠ m := fun n h1 h2 => hc ⟨n, h1, h2⟩
  have fin : {n : ℕ | 1 ≤ n ∧ a n ≤ m}.Finite :=
    Set.Finite.of_injOn (f := a) (t := Set.Iic m) (fun x hx => hx.2) (fun x hx y hy h => inj hx.1 hy.1 h)
      (Set.finite_Iic m)
  obtain ⟨N, hN⟩ := fin.bddAbove
  have big : ∀ n, N + 3 ≤ n → m < a n := by
    intro n hn
    by_contra h
    have h1 : n ≤ N := hN ⟨by omega, by omega⟩
    omega
  let g : ℕ → ℕ := fun n => Nat.gcd (a n) (a (n - 1))
  have e : ∀ n, N + 3 ≤ n → Nat.gcd m (a (n - 1)) = g (n - 1) := by
    intro n hn
    by_contra h
    have h1 := (least n (by omega)).2 (show good n m from ⟨hm, fun k h1 _ => hc k h1, h⟩)
    have := big n hn
    omega
  have step : ∀ n, N + 3 ≤ n → g n < g (n - 1) := by
    intro n hn
    have e1 := e n hn
    have e2 : Nat.gcd m (a n) = g n := e (n + 1) (by omega)
    have d1 : g n ∣ m := e2 ▸ Nat.gcd_dvd_left m (a n)
    have d2 : g n ∣ a (n - 1) := Nat.gcd_dvd_right _ _
    have d3 : g n ∣ g (n - 1) := e1 ▸ Nat.dvd_gcd d1 d2
    have h0 : 0 < g (n - 1) := Nat.gcd_pos_of_pos_left _ (pos (n - 1) (by omega))
    have hn' : g n ≠ g (n - 1) := (least n (by omega)).1.2.2
    exact lt_of_le_of_ne (Nat.le_of_dvd h0 d3) hn'
  have desc : ∀ k, g (N + 2 + k) + k ≤ g (N + 2) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h : g (N + 2 + (k + 1)) < g (N + 2 + k) := step (N + 2 + (k + 1)) (by omega)
      omega
  have := desc (g (N + 2) + 1)
  omega

lemma val (n v : ℕ) (hn : 3 ≤ n) (hg : good n v) (hno : ∀ m < v, ¬ good n m) : a n = v := by
  have h := least n hn
  refine le_antisymm (h.2 hg) ?_
  by_contra hc
  exact hno _ (by omega) h.1

lemma a3 : a 3 = 4 := by
  refine val 3 4 le_rfl ⟨by norm_num, ?_, ?_⟩ ?_
  · intro k h1 h2; interval_cases k <;> simp [a1, a2]
  · show Nat.gcd 4 (a 2) ≠ Nat.gcd (a 2) (a 1); rw [a1, a2]; decide
  · rintro m hm ⟨h1, h2, h3⟩
    have h3 : Nat.gcd m (a 2) ≠ Nat.gcd (a 2) (a 1) := h3
    have e1 := h2 1 (by norm_num) (by norm_num)
    have e2 := h2 2 (by norm_num) (by norm_num)
    rw [a1, a2] at h3
    rw [a1] at e1; rw [a2] at e2
    interval_cases m <;> revert h3 e1 e2 <;> decide

lemma a4 : a 4 = 3 := by
  refine val 4 3 (by norm_num) ⟨by norm_num, ?_, ?_⟩ ?_
  · intro k h1 h2; interval_cases k <;> simp [a1, a2, a3]
  · show Nat.gcd 3 (a 3) ≠ Nat.gcd (a 3) (a 2); rw [a3, a2]; decide
  · rintro m hm ⟨h1, h2, -⟩
    have e1 := h2 1 (by norm_num) (by norm_num)
    have e2 := h2 2 (by norm_num) (by norm_num)
    rw [a1] at e1; rw [a2] at e2
    omega

lemma a5 : a 5 = 6 := by
  refine val 5 6 (by norm_num) ⟨by norm_num, ?_, ?_⟩ ?_
  · intro k h1 h2; interval_cases k <;> simp [a1, a2, a3, a4]
  · show Nat.gcd 6 (a 4) ≠ Nat.gcd (a 4) (a 3); rw [a4, a3]; decide
  · rintro m hm ⟨h1, h2, h3⟩
    have h3 : Nat.gcd m (a 4) ≠ Nat.gcd (a 4) (a 3) := h3
    have e1 := h2 4 (by norm_num) (by norm_num)
    rw [a4, a3] at h3
    rw [a4] at e1
    interval_cases m <;> revert h3 e1 <;> decide

lemma a6 : a 6 = 5 := by
  refine val 6 5 (by norm_num) ⟨by norm_num, ?_, ?_⟩ ?_
  · intro k h1 h2; interval_cases k <;> simp [a1, a2, a3, a4, a5]
  · show Nat.gcd 5 (a 5) ≠ Nat.gcd (a 5) (a 4); rw [a5, a4]; decide
  · rintro m hm ⟨h1, h2, -⟩
    have e1 := h2 1 (by norm_num) (by norm_num)
    have e2 := h2 2 (by norm_num) (by norm_num)
    have e3 := h2 3 (by norm_num) (by norm_num)
    have e4 := h2 4 (by norm_num) (by norm_num)
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3; rw [a4] at e4
    omega

lemma a7 : a 7 = 10 := by
  refine val 7 10 (by norm_num) ⟨by norm_num, ?_, ?_⟩ ?_
  · intro k h1 h2; interval_cases k <;> simp [a1, a2, a3, a4, a5, a6]
  · show Nat.gcd 10 (a 6) ≠ Nat.gcd (a 6) (a 5); rw [a6, a5]; decide
  · rintro m hm ⟨h1, h2, h3⟩
    have h3 : Nat.gcd m (a 6) ≠ Nat.gcd (a 6) (a 5) := h3
    have e1 := h2 6 (by norm_num) (by norm_num)
    rw [a6, a5] at h3
    rw [a6] at e1
    interval_cases m <;> revert h3 e1 <;> decide

end W127202

theorem OMA.solution : type_of% @OMA.S_oeis_a127202_c2.main :=
  ⟨⟨W127202.a1, W127202.a2, W127202.a3, W127202.a4, W127202.a5, W127202.a6, W127202.a7⟩,
    fun n hn => W127202.least n hn,
    fun n hn => W127202.pos n hn, W127202.inj,
    fun m hm => by obtain ⟨n, h1, h2⟩ := W127202.surj m hm; exact ⟨n, h1, h2⟩⟩
