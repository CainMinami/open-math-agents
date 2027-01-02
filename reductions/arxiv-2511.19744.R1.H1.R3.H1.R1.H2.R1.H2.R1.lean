import OMAReductions.R_arxiv_2511_19744_R1_H1_R3_H1_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1_H2_R1_H2_R1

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

private theorem wit1 : ∀ a : ZMod 26126929754915, a ^ (4 * 26126929754915 + 1) = a := by
  have hp0 : ∀ a : ZMod 5, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp1 : ∀ a : ZMod 11, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp2 : ∀ a : ZMod 23, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp3 : ∀ a : ZMod 47, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp4 : ∀ a : ZMod 461, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp5 : ∀ a : ZMod 941, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp6 : ∀ a : ZMod 1013, a ^ (4 * 26126929754915 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hprod1 : ∀ a : ZMod (5 * 11), a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) hp0 hp1
  have hprod2 : ∀ a : ZMod (55 * 23), a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) hprod1 hp2
  have hprod3 : ∀ a : ZMod (1265 * 47), a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) hprod2 hp3
  have hprod4 : ∀ a : ZMod (59455 * 461), a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) hprod3 hp4
  have hprod5 : ∀ a : ZMod (27408755 * 941), a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) hprod4 hp5
  have hprod6 : ∀ a : ZMod (25791638455 * 1013), a ^ (4 * 26126929754915 + 1) = a := prod_pow_eq (by norm_num) hprod5 hp6
  simpa using hprod6

def H1 : Prop :=
  ∀ B : ℕ, 26126929754915 ≤ B → B < 54732180222268646604455232844611755 → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

def H2 : Prop :=
  ∀ B : ℕ, 54732180222268646604455232844611755 ≤ B → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt1 : B < 26126929754915
  · exact ⟨26126929754915, hlt1, ⟨13063464877457, by norm_num⟩, by norm_num, wit1⟩
  · by_cases hlt2 : B < 54732180222268646604455232844611755
    · exact h1 B (by omega) hlt2
    · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1_H2_R1_H2_R1
