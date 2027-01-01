-- corrects: mo-339464
import Mathlib

/-!
# 按染色多项式一次项计数
原题 https://mathoverflow.net/questions/339464
沿用 @romechenko 在 mo-339464 中的图编码和容斥多项式。
每条无向边用较小端点在前的有序对表示。重标号保持一次项，
故在标号图上取值域即可计数。包括断开图。

递推从所有二元赋值开始。每步分别保留全部赋值、仅保留两端同色的赋值，
递归后把第一张表和两张表的逐项差拼接。叶子检查是否恰有两个赋值。
整个递推不需要构造多项式或枚举每张图的生成子图。
-/
namespace OMA.S_mo_339464_c2

open Polynomial

def possibleEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2

def graph {n : ℕ} (E : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

noncomputable def chromaticPolynomial {n : ℕ} (E : Finset (Fin n × Fin n)) :
    ℤ[X] :=
  ∑ F ∈ E.powerset,
    C ((-1 : ℤ) ^ F.card) * X ^ Nat.card (graph F).ConnectedComponent

noncomputable def classCount (n : ℕ) : ℕ :=
  ((possibleEdges n).powerset.image fun E => (chromaticPolynomial E).coeff 1).card

def table {n : ℕ} : List (Fin n × Fin n) → Finset (Fin n → Fin 2) → List ℤ
  | [], A => [if A.card = 2 then 1 else 0]
  | e :: es, A =>
    let u := table es A
    let v := table es (A.filter fun c => c e.1 = c e.2)
    u ++ List.zipWith (· - ·) u v

def ordered {α : Type} [LinearOrder α] (s : Finset α) : List α := s.sort (· ≤ ·)

def answer (n : ℕ) : ℕ :=
  letI : LinearOrder (Fin n × Fin n) := LinearOrder.lift' toLex toLex.injective
  (table (ordered (possibleEdges n)) Finset.univ).toFinset.card

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ E ⊆ possibleEdges n, graph E = G) ∧
    (∀ (n : ℕ) (E : Finset (Fin n × Fin n)), E ⊆ possibleEdges n →
      ∀ k : ℕ, (chromaticPolynomial E).eval (k : ℤ) =
        (Nat.card ((graph E).Coloring (Fin k)) : ℤ)) ∧
    (∀ (n : ℕ) (E D : Finset (Fin n × Fin n)), E ⊆ possibleEdges n →
      D ⊆ possibleEdges n → (σ : Equiv.Perm (Fin n)) →
      (∀ i j, (graph E).Adj i j ↔ (graph D).Adj (σ i) (σ j)) →
      (chromaticPolynomial E).coeff 1 = (chromaticPolynomial D).coeff 1) ∧
    ∀ n : ℕ, classCount n = answer n := by sorry

end OMA.S_mo_339464_c2
