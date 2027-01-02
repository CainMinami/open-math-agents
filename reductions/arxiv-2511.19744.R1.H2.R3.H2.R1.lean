import OMAReductions.R_arxiv_2511_19744_R1_H2_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_arxiv_2511_19744_R1_H2_R3_H2_R1

private theorem prime_pow_eq {p e : ℕ} (hp : p.Prime) (hdvd : p - 1 ∣ e) :
    ∀ a : ZMod p, a ^ (e + 1) = a := by
  have : Fact p.Prime := ⟨hp⟩
  intro a
  by_cases ha : a = 0
  · subst ha; simp
  · obtain ⟨k, hk⟩ := hdvd
    rw [pow_succ, hk, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

private theorem prod_pow_eq {m n k : ℕ} (hcop : Nat.Coprime m n)
    (hm : ∀ a : ZMod m, a ^ k = a) (hn : ∀ a : ZMod n, a ^ k = a) :
    ∀ a : ZMod (m * n), a ^ k = a := by
  intro a
  apply (ZMod.chineseRemainder hcop).injective
  rw [map_pow]
  ext
  · simp [hm]
  · simp [hn]

private theorem M1_car : ∀ a : ZMod 26126929754915, a ^ (4 * 26126929754915 + 1) = a := by
  have h0 : ∀ a : ZMod 5, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h1 : ∀ a : ZMod 11, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h2 : ∀ a : ZMod 23, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h3 : ∀ a : ZMod 47, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h4 : ∀ a : ZMod 461, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h5 : ∀ a : ZMod 941, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have h6 : ∀ a : ZMod 1013, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have c0 : ∀ a : ZMod 5, a ^ (4 * 26126929754915 + 1) = a := h0
  have c1 : ∀ a : ZMod 55, a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) c0 h1
  have c2 : ∀ a : ZMod 1265, a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) c1 h2
  have c3 : ∀ a : ZMod 59455, a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) c2 h3
  have c4 : ∀ a : ZMod 27408755, a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) c3 h4
  have c5 : ∀ a : ZMod 25791638455, a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) c4 h5
  have c6 : ∀ a : ZMod 26126929754915, a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) c5 h6
  exact c6

private theorem not_dvd_M1 (r : ℕ) (hr : OMA.S_arxiv_2511_19744.IsTodaPrime 273 r) (hne5 : r ≠ 5) : ¬ r ∣ 26126929754915 := by
  intro hdvd
  have hp : r.Prime := hr.1
  have h4 : (r - 1) ∣ 4 * 273 := hr.2.2.1
  have hle : r ≤ 1093 := by have := Nat.le_of_dvd (by norm_num) h4; omega
  have heq6 : 26126929754915 = 25791638455 * 1013 := by norm_num
  rw [heq6] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd | hp6
  swap
  · have hpeq : r = 1013 := ((by norm_num : Nat.Prime 1013).eq_one_or_self_of_dvd r hp6).resolve_left hp.ne_one
    subst hpeq; norm_num at h4
  have heq5 : 25791638455 = 27408755 * 941 := by norm_num
  rw [heq5] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd | hp5
  swap
  · have hpeq : r = 941 := ((by norm_num : Nat.Prime 941).eq_one_or_self_of_dvd r hp5).resolve_left hp.ne_one
    subst hpeq; norm_num at h4
  have heq4 : 27408755 = 59455 * 461 := by norm_num
  rw [heq4] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd | hp4
  swap
  · have hpeq : r = 461 := ((by norm_num : Nat.Prime 461).eq_one_or_self_of_dvd r hp4).resolve_left hp.ne_one
    subst hpeq; norm_num at h4
  have heq3 : 59455 = 1265 * 47 := by norm_num
  rw [heq3] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd | hp3
  swap
  · have hpeq : r = 47 := ((by norm_num : Nat.Prime 47).eq_one_or_self_of_dvd r hp3).resolve_left hp.ne_one
    subst hpeq; norm_num at h4
  have heq2 : 1265 = 55 * 23 := by norm_num
  rw [heq2] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd | hp2
  swap
  · have hpeq : r = 23 := ((by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd r hp2).resolve_left hp.ne_one
    subst hpeq; norm_num at h4
  have heq1 : 55 = 5 * 11 := by norm_num
  rw [heq1] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd | hp1
  swap
  · have hpeq : r = 11 := ((by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd r hp1).resolve_left hp.ne_one
    subst hpeq; norm_num at h4
  have hpeq0 : r = 5 := ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd r hdvd).resolve_left hp.ne_one
  exact hne5 hpeq0

def H1 : Prop :=
  ∀ r : ℕ, OMA.S_arxiv_2511_19744.IsTodaPrime 273 r → r ≠ 5 →
    ∀ B : ℕ, 26126929754915 ≤ B → B < 54732180222268646604455232844611755 →
      ∃ m : ℕ, B < m ∧ Odd m ∧ ¬ r ∣ m ∧ ∀ a : ZMod m, a ^ (4 * m + 1) = a

def H2 : Prop :=
  ∀ r : ℕ, OMA.S_arxiv_2511_19744.IsTodaPrime 273 r → r ≠ 5 →
    ∀ B : ℕ, 54732180222268646604455232844611755 ≤ B →
      ∃ m : ℕ, B < m ∧ Odd m ∧ ¬ r ∣ m ∧ ∀ a : ZMod m, a ^ (4 * m + 1) = a

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H2_R3.H2 := by
  intro h1 h2 r hr hne5 B
  by_cases hB1 : B < 26126929754915
  · exact ⟨26126929754915, hB1, ⟨13063464877457, by norm_num⟩, not_dvd_M1 r hr hne5, M1_car⟩
  · by_cases hB2 : B < 54732180222268646604455232844611755
    · exact h1 r hr hne5 B (by omega) hB2
    · exact h2 r hr hne5 B (by omega)

end OMA.R_arxiv_2511_19744_R1_H2_R3_H2_R1
