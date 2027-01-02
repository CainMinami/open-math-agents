-- corrects: mo-434656
import Mathlib

/-!
# MO 434656 的折叠算法与已有的 radix-2 FFT

原题 https://mathoverflow.net/questions/434656 （2022 年）
先例 D. J. Bernstein, *Multidigit Multiplication for Mathematicians* (2001), §7, pp. 7–8.
https://cr.yp.to/papers/m3-20010811-retypeset-20220327.pdf

该节的 FFT trick 把模 X^(2m) − s² 的运算分到模 X^m − s 和 X^m + s
的两个环中，分别递归处理这两支称为 decimation in frequency。
这里在复数域上从任意非零参数出发。以完整有序计算树的相等性表达算法辨认，
包括每个节点的模参数、两个输入和乘积。参考树直接取原多项式的余式，
因而它的构造不依赖原帖的折叠公式。文献年代及名称由以上出处给出。
-/

namespace OMA.S_mo_434656_c2

open Polynomial

/-- 长度 2m 的系数表以 X^m 为界分成低半部和高半部。 -/
noncomputable def fold (m : ℕ) (s : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p %ₘ (X ^ m) + C s * (p /ₘ (X ^ m))

/-- 低半部取和的一半，高半部取差除以 2s。 -/
noncomputable def unfoldPair (m : ℕ) (s : ℂ) (a b : ℂ[X]) : ℂ[X] :=
  C (1 / 2 : ℂ) * (a + b) + X ^ m * (C (1 / (2 * s)) * (a - b))

inductive Tree where
  | leaf (w : ℂ) (p q r : ℂ[X])
  | branch (m : ℕ) (w : ℂ) (p q r : ℂ[X]) (pos neg : Tree)

def output : Tree → ℂ[X]
  | .leaf _ _ _ r => r
  | .branch _ _ _ _ r _ _ => r

/-- 原帖 multiply 的调用树。两个子调用只使用系数折叠给出的输入。 -/
noncomputable def multiply : ℕ → ℂ → ℂ[X] → ℂ[X] → Tree
  | 0, w, p, q => .leaf w p q (C (p.coeff 0 * q.coeff 0))
  | k + 1, w, p, q =>
    let m := 2 ^ k
    let s := w ^ (1 / 2 : ℂ)
    let a := multiply k s (fold m s p) (fold m s q)
    let b := multiply k (-s) (fold m (-s) p) (fold m (-s) q)
    .branch m w p q (unfoldPair m s (output a) (output b)) a b

noncomputable def residue (n : ℕ) (w : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p %ₘ (X ^ n - C w)

/-- Bernstein §7 的递归 CRT 分解。每个节点都独立给出该商环中的标准代表元。 -/
noncomputable def radixTwoCRT (p q : ℂ[X]) : ℕ → ℂ → Tree
  | 0, w => .leaf w (residue 1 w p) (residue 1 w q) (residue 1 w (p * q))
  | k + 1, w =>
    let d := residue (2 ^ (k + 1)) w
    let s := w ^ (1 / 2 : ℂ)
    .branch (2 ^ k) w (d p) (d q) (d (p * q))
      (radixTwoCRT p q k s) (radixTwoCRT p q k (-s))

/-- 稠密系数表上的复数算术计数。每个内节点先计算 s、-s 和 2s，各计一次。
四次折叠各做 m 次乘加，展开每对做一次加、一次减和两次除法。
叶子做一次乘法。切片、拼接和记录调用树不计入算术量。 -/
def work : Tree → ℕ
  | .leaf _ _ _ _ => 1
  | .branch m _ _ _ _ a b => work a + work b + 4 * (2 * m) + 4 * m + 3

/-- 对 n = 2^k 个系数的输入，整个递归与已知 FFT 分解一致，
返回模乘余式，算术量恰为 (6k + 4)n − 3，即 O(n log n)。
最后一项给出计数所用的逐系数运算。 -/
theorem main :
    (∀ (k : ℕ) (w : ℂ) (p q : ℂ[X]), w ≠ 0 →
      p.natDegree < 2 ^ k → q.natDegree < 2 ^ k →
      multiply k w p q = radixTwoCRT p q k w ∧
      output (multiply k w p q) = (p * q) %ₘ (X ^ (2 ^ k) - C w) ∧
      work (multiply k w p q) + 3 = (6 * k + 4) * 2 ^ k) ∧
    (∀ (m i : ℕ) (s : ℂ) (p a b : ℂ[X]), i < m →
      a.natDegree < m → b.natDegree < m →
      (fold m s p).coeff i = p.coeff i + s * p.coeff (i + m) ∧
      (unfoldPair m s a b).coeff i = (a.coeff i + b.coeff i) / 2 ∧
      (unfoldPair m s a b).coeff (i + m) = (a.coeff i - b.coeff i) / (2 * s)) := by sorry

end OMA.S_mo_434656_c2
