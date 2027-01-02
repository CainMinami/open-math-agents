-- corrects: mo-187801
import Mathlib

/-!
# 固定无四次幂因子的整数后，如何选取使整数点数最大的二次多项式

原题 https://mathoverflow.net/questions/187801

给出逐个 n 求出全局最优多项式的有限搜索。三元组按二次项、一次项、常数项
排列。smoothOnly 为真时要求四次式无重根。当 n 非零时，重根只能在二次
多项式的临界点出现，代入即得下面的判别条件。允许二次多项式本身为平方。

bothSigns 为假时每个可行的整数 x 只计一次，取非负 y 作为代表。为真时计
全部整数点。输出多项式的解都在 x 非负的区间内，故忽略 x 的符号也达到
相应的最大值。搜索界依赖 n。原帖的秩和跨 n 的一致有界性不作为假设。

另给出一个非奇异实例，至少有 40 个不同的正横坐标，取 y 非负。
-/

namespace OMA.S_mo_187801_c2

abbrev Quad := ℤ × ℤ × ℤ

def value (q : Quad) (x : ℤ) : ℤ := q.1 * x^2 + q.2.1 * x + q.2.2

def shift (q : Quad) (t : ℤ) : Quad :=
  (q.1, 2 * q.1 * t + q.2.1, value q t)

abbrev admissible (n : ℤ) (smoothOnly : Bool) (q : Quad) : Prop :=
  q.1 ≠ 0 ∧ (smoothOnly = true →
    (q.2.1^2 - 4 * q.1 * q.2.2)^2 + 16 * q.1^2 * n ≠ 0)

abbrev point (n : ℤ) (bothSigns : Bool) (q : Quad) (p : ℤ × ℤ) : Prop :=
  (bothSigns = true ∨ 0 ≤ p.2) ∧ p.2^2 - (value q p.1)^2 = n

def interval (l u : ℤ) : Finset ℤ :=
  (Finset.range (u - l + 1).toNat).image fun i : ℕ => l + (i : ℤ)

def candidates (n : ℤ) (smoothOnly : Bool) : Finset Quad :=
  ((interval (-(4 * (n.natAbs : ℤ))) (4 * (n.natAbs : ℤ))) ×ˢ
   (interval (-(6 * (n.natAbs : ℤ))) (6 * (n.natAbs : ℤ))) ×ˢ
   (interval (-(n.natAbs : ℤ)) (n.natAbs : ℤ))).filter (admissible n smoothOnly)

def window (n : ℤ) (bothSigns : Bool) (q : Quad) : Finset (ℤ × ℤ) :=
  ((interval 0 (8 * (n.natAbs : ℤ))) ×ˢ
   (interval (-(n.natAbs : ℤ)) (n.natAbs : ℤ))).filter (point n bothSigns q)

def winners (n : ℤ) (smoothOnly bothSigns : Bool) : Finset Quad :=
  let pool := (candidates n smoothOnly).image (fun q => shift q (-(4 * (n.natAbs : ℤ))))
  pool.filter fun q => (window n bothSigns q).card =
    pool.sup (fun r => (window n bothSigns r).card)

def exampleN : ℤ := -(7420738134810^2)

def exampleQ : Quad := (1, 0, 7208887820826)

theorem main :
    (∀ n : ℤ, (∀ p : ℕ, p.Prime → ¬ (p : ℤ)^4 ∣ n) →
      ∀ smoothOnly bothSigns : Bool,
        (winners n smoothOnly bothSigns).Nonempty ∧
        ∀ q ∈ winners n smoothOnly bothSigns,
          admissible n smoothOnly q ∧
          (∀ p, p ∈ window n bothSigns q ↔ point n bothSigns q p) ∧
          ∀ r : Quad, admissible n smoothOnly r →
            ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, point n bothSigns r p) →
              S.card ≤ (window n bothSigns q).card) ∧
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ)^4 ∣ exampleN) ∧
    admissible exampleN true exampleQ ∧
    ∃ S : Finset (ℤ × ℤ), S.card = 40 ∧ (S.image Prod.fst).card = 40 ∧
      ∀ p ∈ S, 0 < p.1 ∧ point exampleN false exampleQ p := by sorry

end OMA.S_mo_187801_c2
