-- corrects: mo-420327
import Mathlib

/-!
# Wieferich primes in the Goormaghtigh equation

来源 https://mathoverflow.net/questions/420327

原帖询问两类问题之间有何联系。这里给出一个一般性的回答。对任意
Goormaghtigh 解，考察较大底数 a 和公共值 R(a,b) 的奇素因子。
当较小底数为 2 时，这两类素因子是否为 Wieferich 素数，分别由
它们在 a 与 d−1、公共值与 d 中的重数之差精确判定。

陈述同时给出任意较小底数 c 下的重数公式。R 用等比和表示，
当 x > 1 时等于 (x^n − 1) / (x − 1)。原题的正整数范围允许使用 ℕ。
-/

namespace OMA.S_mo_420327_c2

def R (x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, x ^ i

def Goormaghtigh (a b c d : ℕ) : Prop :=
  a > c ∧ c > 1 ∧ b > 2 ∧ d > 2 ∧ R a b = R c d

def Wieferich (p : ℕ) : Prop :=
  p.Prime ∧ p ^ 2 ∣ (2 : ℕ) ^ (p - 1) - 1

theorem main :
    ∀ a b c d : ℕ, Goormaghtigh a b c d →
    ∀ p : ℕ, p.Prime → 2 < p →
      (p ∣ a → ¬ p ∣ c →
        padicValNat p a + padicValNat p (c - 1) =
          padicValNat p (c ^ (p - 1) - 1) + padicValNat p (d - 1)) ∧
      (p ∣ R a b →
        padicValNat p (a ^ (p - 1) - 1) + padicValNat p b + padicValNat p (c - 1) =
          padicValNat p (c ^ (p - 1) - 1) + padicValNat p d + padicValNat p (a - 1)) ∧
      (c = 2 →
        (p ∣ a → (Wieferich p ↔ p ^ (padicValNat p (d - 1) + 2) ∣ a)) ∧
        (p ∣ R a b → (Wieferich p ↔ p ^ (padicValNat p d + 2) ∣ R a b))) := by sorry

end OMA.S_mo_420327_c2
