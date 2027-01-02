import OMAReductions.R_arxiv_2511_19744_R1_H2_R3
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_arxiv_2511_19744_R1_H2_R3_H1_R1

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

private theorem wit1 : ∀ a : ZMod 1412757114855177, a ^ (4 * 1412757114855177 + 1) = a := by
  have hp0 : ∀ a : ZMod 3, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp1 : ∀ a : ZMod 7, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp2 : ∀ a : ZMod 13, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp3 : ∀ a : ZMod 29, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp4 : ∀ a : ZMod 43, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp5 : ∀ a : ZMod 53, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp6 : ∀ a : ZMod 59, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp7 : ∀ a : ZMod 79, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp8 : ∀ a : ZMod 107, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hp9 : ∀ a : ZMod 157, a ^ (4 * 1412757114855177 + 1) = a := prime_pow_eq (by norm_num) (by norm_num)
  have hprod1 : ∀ a : ZMod (3 * 7), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hp0 hp1
  have hprod2 : ∀ a : ZMod (21 * 13), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod1 hp2
  have hprod3 : ∀ a : ZMod (273 * 29), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod2 hp3
  have hprod4 : ∀ a : ZMod (7917 * 43), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod3 hp4
  have hprod5 : ∀ a : ZMod (340431 * 53), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod4 hp5
  have hprod6 : ∀ a : ZMod (18042843 * 59), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod5 hp6
  have hprod7 : ∀ a : ZMod (1064527737 * 79), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod6 hp7
  have hprod8 : ∀ a : ZMod (84097691223 * 107), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod7 hp8
  have hprod9 : ∀ a : ZMod (8998452960861 * 157), a ^ (4 * 1412757114855177 + 1) = a := prod_pow_eq (by norm_num) hprod8 hp9
  simpa using hprod9

def H1 : Prop :=
  ∀ B : ℕ, 1412757114855177 ≤ B → B < 9382698697560888779168271 → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬5 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

def H2 : Prop :=
  ∀ B : ℕ, 9382698697560888779168271 ≤ B → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬5 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H2_R3.H1 := by
  intro h1 h2 B
  by_cases hlt1 : B < 1412757114855177
  · exact ⟨1412757114855177, hlt1, ⟨706378557427588, by norm_num⟩, by norm_num, wit1⟩
  · by_cases hlt2 : B < 9382698697560888779168271
    · exact h1 B (by omega) hlt2
    · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R1_H2_R3_H1_R1
