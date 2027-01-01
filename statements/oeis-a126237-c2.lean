-- corrects: oeis-a126237
import Mathlib

/-!
OEIS A126237 与 A126014。队列元素记录权重和最终树中的深度。
合并两个最小权重时，两个子节点的深度均比父节点大一，允许任意平局选择。
初始权重为 1 到 n，故前两次必定合并 1、2，再合并两个 3。
直接写出这两步后，队列留下权重 6 的父节点及 4 到 n 的叶子。
-/
namespace OMA.S_oeis_a126237_c2

inductive Huffman : Multiset (ℕ × ℕ) → Prop
  | root (w : ℕ) : Huffman {(w, 0)}
  | merge (a b d : ℕ) (s : Multiset (ℕ × ℕ))
      (hab : a ≤ b) (least : ∀ p ∈ s, b ≤ p.1)
      (next : Huffman ((a+b,d) ::ₘ s)) :
      Huffman ((a,d+1) ::ₘ (b,d+1) ::ₘ s)

def Code (n : ℕ) (b : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, b 1 = d+2 ∧ b 2 = d+2 ∧ b 3 = d+1 ∧
    Huffman ((6,d) ::ₘ ((Finset.Icc 4 n).val.map fun k => (k,b k)))

def lengths (n : ℕ) (b : ℕ → ℕ) := (Finset.Icc 1 n).image b

/-- 按 A126237 的等价定义，行长等于不同码长数减一。 -/
def rowLength (n : ℕ) (b : ℕ → ℕ) := (lengths n b).card - 1

open Classical in
theorem main : ∀ (n : ℕ) (b : ℕ → ℕ), 3 ≤ n → Code n b →
    lengths n b = Finset.Icc (b n) (b 1) ∧
    rowLength n b = b 1 - b n ∧
    (b n = Nat.log 2 (2*(n+1)/3) →
     b 1 = Nat.log 2 n + Nat.log 2 (2*n/3) →
     rowLength n b = if (∃ k : ℕ, n = 3*2^k - 1) then Nat.log 2 n - 1
       else Nat.log 2 n) := by sorry

end OMA.S_oeis_a126237_c2
