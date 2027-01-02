import OMAStatements.S_mo_503909_c2
import Mathlib

namespace CuteRuns
open OMA.S_mo_503909_c2

/-- A divisor `d` without the digit `0` that works for `k` and for `m` works for `m * 10 ^ e + k`. -/
private lemma cute_extend (m k d e : ℕ) (hd : 1 < d) (hm : 0 < m / d) (hdm : d ∣ m) (hdk : d ∣ k)
    (hk : 1 < k / d) (h0 : 0 ∉ Nat.digits 10 d)
    (h1 : ∀ x ∈ Nat.digits 10 d, x ∉ Nat.digits 10 (k / d))
    (h2 : ∀ x ∈ Nat.digits 10 d, x ∉ Nat.digits 10 (m / d))
    (he : (Nat.digits 10 (k / d)).length ≤ e) : Cute (m * 10 ^ e + k) := by
  refine ⟨d, k / d + 10 ^ e * (m / d), hd, by omega, ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := hdm
    obtain ⟨v, rfl⟩ := hdk
    have hd0 : 0 < d := by omega
    rw [Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0]
    ring
  · intro x hx hx'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [← Nat.digits_append_zeroes_append_digits (by norm_num) hm] at hx'
    simp only [List.mem_append, List.mem_replicate] at hx'
    rcases hx' with (h | h) | h
    · exact h1 x hx h
    · exact h0 (h.2 ▸ hx)
    · exact h2 x hx h

private def M : ℕ := 63723807013412088838888834236207162319820634686233500
private def D : List ℕ :=
  [2, 3, 4, 5, 2, 11, 2, 21, 2, 83, 2, 139, 2, 3, 2, 31, 2, 79, 2, 3, 2, 7, 3, 5, 2, 3, 2, 11, 2]

private lemma table : ∀ i < 29, 1 < D.getD i 0 ∧ 0 < M / D.getD i 0 ∧ M % D.getD i 0 = 0 ∧
    (8399342 + i) % D.getD i 0 = 0 ∧ 1 < (8399342 + i) / D.getD i 0 ∧
    0 ∉ Nat.digits 10 (D.getD i 0) ∧
    (∀ x ∈ Nat.digits 10 (D.getD i 0), x ∉ Nat.digits 10 ((8399342 + i) / D.getD i 0)) ∧
    (∀ x ∈ Nat.digits 10 (D.getD i 0), x ∉ Nat.digits 10 (M / D.getD i 0)) ∧
    (Nat.digits 10 ((8399342 + i) / D.getD i 0)).length ≤ 7 := by
  decide +kernel

private lemma units_mem {a : ℕ} (h : 0 < a) : a % 10 ∈ Nat.digits 10 a := by
  rw [Nat.digits_def' (by norm_num) h]; simp

private lemma tens_mem {a : ℕ} (h : 10 ≤ a) : a / 10 % 10 ∈ Nat.digits 10 a := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  exact List.mem_cons_of_mem _ (units_mem (by omega))

private lemma residues : ∀ r < 100, ∀ s < 100, r * s % 100 = 9 ∧ r % 10 ≠ s % 10 →
    r / 10 = s / 10 ∧ (r % 10 = 9 ∨ r % 10 = 1) ∧ (s % 10 = 9 ∨ s % 10 = 1) := by
  decide +kernel

/-- A cute number ending in `09` is a multiple of `9`. -/
private lemma nine_dvd {x : ℕ} (hx : x % 100 = 9) (h : Cute x) : 9 ∣ x := by
  obtain ⟨a, b, ha, hb, rfl, hab⟩ := h
  have hu : a % 10 ≠ b % 10 := fun h => hab _ (units_mem (by omega)) (h ▸ units_mem (by omega))
  rw [Nat.mul_mod] at hx
  obtain ⟨h1, h2, h3⟩ := residues (a % 100) (Nat.mod_lt _ (by norm_num)) (b % 100)
    (Nat.mod_lt _ (by norm_num)) ⟨hx, by omega⟩
  by_cases ha' : a < 10
  · have : a = 9 := by omega
    subst this; exact dvd_mul_right _ _
  by_cases hb' : b < 10
  · have : b = 9 := by omega
    subst this; exact dvd_mul_left _ _
  have ht : a / 10 % 10 = b / 10 % 10 := by omega
  exact absurd (ht ▸ tens_mem (by omega)) (hab _ (tens_mem (by omega)))

end CuteRuns

open CuteRuns in
theorem OMA.solution : type_of% @OMA.S_mo_503909_c2.main := by
  refine ⟨fun N => ?_, fun n => ?_⟩
  · refine ⟨M * 10 ^ (N + 7) + 8399342, ?_, fun i hi => ?_⟩
    · have h1 : N + 7 < 10 ^ (N + 7) := Nat.lt_pow_self (by norm_num)
      have h2 : 1 * 10 ^ (N + 7) ≤ M * 10 ^ (N + 7) := Nat.mul_le_mul_right _ (by norm_num [M])
      omega
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := table i hi
      rw [add_assoc]
      exact cute_extend M _ _ _ a1 a2 (Nat.dvd_of_mod_eq_zero a3) (Nat.dvd_of_mod_eq_zero a4)
        a5 a6 a7 a8 (by omega)
  · by_contra hcon
    push Not at hcon
    have h1 := nine_dvd (x := n + (109 - n % 100) % 100) (by omega) (hcon _ (by omega))
    have h2 := nine_dvd (x := n + ((109 - n % 100) % 100 + 100)) (by omega) (hcon _ (by omega))
    omega
