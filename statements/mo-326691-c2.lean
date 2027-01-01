-- corrects: mo-326691
import Mathlib

/-!
# 指定位置取最大字母的项链计数
https://mathoverflow.net/questions/326691

位置从零开始。字典序条件要求每次循环移位在首个不同位置的字母较大。
把字母表大小写成 k+1。按最大字母以外出现的字母数 m 分组，
得到关于 k 的二项式展开。系数由长度 n 的满射秩序列给出，与 k 无关。
-/
namespace OMA.S_mo_326691_c2

open Finset

def minimalRotation {n q : ℕ} (s : Fin n → Fin q) : Prop :=
  ∀ r i : Fin n, (∀ t : Fin n, t < i → s t = s (t + r)) → s i ≤ s (i + r)

open scoped Classical in
noncomputable def count (n k : ℕ) (j : Fin n) : ℕ :=
  #{s : Fin n → Fin (k+1) | minimalRotation s ∧ s j = Fin.last k}

open scoped Classical in
noncomputable def coefficient (n m : ℕ) (j : Fin n) : ℕ :=
  ∑ p : Fin n → Fin (m+1), if Function.Surjective p ∧ p j = Fin.last m ∧
    minimalRotation p then 1 else 0

theorem main : ∀ (n k : ℕ) (j : Fin n),
    count n k j = ∑ m ∈ range n, k.choose m * coefficient n m j := by sorry

end OMA.S_mo_326691_c2
