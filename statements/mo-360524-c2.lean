-- corrects: mo-360524
import Mathlib

namespace OMA.S_mo_360524_c2

/-! 两侧均为开集的有理数分割。任意窄的有理区间条件同时保证两侧非空且无间隙。
有理近似序列仅用于说明加减与有理缩放的计算规则，乘积由 Conway 的两组选项刻画。 -/
structure Cut where
  L : ℚ → Prop
  R : ℚ → Prop
  sep : ∀ a b, L a → R b → a < b
  left : ∀ a, L a ↔ ∃ b, a < b ∧ L b
  right : ∀ b, R b ↔ ∃ a, a < b ∧ R a
  tight : ∀ ε : ℚ, 0 < ε → ∃ a b, L a ∧ R b ∧ b - a < ε

abbrev SeqQ := CauSeq ℚ abs
abbrev rat (a : ℚ) : SeqQ := CauSeq.const abs a

def Reads (x : Cut) (f : SeqQ) : Prop :=
  (∀ q, x.L q ↔ rat q < f) ∧ (∀ q, x.R q ↔ f < rat q)

def Represents (scale : ℚ → Cut → Cut) (add sub : Cut → Cut → Cut)
    (embed : ℚ → Cut) (x y z : Cut) : Prop :=
  let opt := fun a b => sub (add (scale a y) (scale b x)) (embed (a*b))
  ∀ q : ℚ,
    (z.L q ↔ ∃ a b, ((x.L a ∧ y.L b) ∨ (x.R a ∧ y.R b)) ∧ (opt a b).L q) ∧
    (z.R q ↔ ∃ a b, ((x.L a ∧ y.R b) ∨ (x.R a ∧ y.L b)) ∧ (opt a b).R q)

theorem main :
    (∀ x : Cut, ∃ f, Reads x f) ∧
    ∃ (embed : ℚ → Cut) (scale : ℚ → Cut → Cut) (add sub mul : Cut → Cut → Cut),
      (∀ a, Reads (embed a) (rat a)) ∧
      (∀ a x f, Reads x f → Reads (scale a x) (rat a * f)) ∧
      (∀ x y f g, Reads x f → Reads y g → Reads (add x y) (f + g) ∧
        Reads (sub x y) (f - g)) ∧
      (∀ x y z, Represents scale add sub embed x y z ↔ z = mul x y) ∧
      (∀ a x, mul (embed a) x = scale a x) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) := by sorry

end OMA.S_mo_360524_c2
