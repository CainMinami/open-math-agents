-- corrects: mo-117146
import Mathlib

namespace OMA.S_mo_117146_c2
open Finset Polynomial

noncomputable section

def words (n : ℕ) (ζ : ℂ) : ℕ :=
  ∑ x : Fin n → Fin n, if (∑ i, ζ^(x i).val) = 0 then 1 else 0

def poly {n : ℕ} (c : Fin n → ℕ) : ℚ[X] :=
  ∑ j, monomial (j : Fin n).val (c j : ℚ)

def freeIndices (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun j => n.totient + 1 ≤ j.val)

def tails (n : ℕ) : Finset (Fin n → ℕ) :=
  (range (n+1)).biUnion fun k => piAntidiag (freeIndices n) k

/-! 与全 1 的计数向量相比，差多项式在 1 和 ζ 处都消失。
因此给定高次项后，低次项由一次多项式取余唯一确定。
枚举的尾向量总数为 choose (2n - φ(n) - 1) n（n > 1）。 -/
def recover {n : ℕ} (t : Fin n → ℕ) : Fin n → ℕ :=
  let low := (poly (fun _ : Fin n => 1) - poly t) %ₘ
    (cyclotomic n ℚ * cyclotomic 1 ℚ)
  fun j => t j + (low.coeff j.val).num.toNat

def valid {n : ℕ} (c : Fin n → ℕ) : Prop :=
  (∑ j, c j) = n ∧ poly c %ₘ cyclotomic n ℚ = 0

def algorithm (n : ℕ) : ℕ := by
  classical
  exact if n = 1 then 0 else
    ∑ c ∈ ((tails n).image recover).filter valid, Nat.multinomial univ c

theorem main : ∀ (n : ℕ), 0 < n → ∀ (ζ : ℂ), IsPrimitiveRoot ζ n →
    words n ζ = algorithm n ∧ (n.Prime → words n ζ = n.factorial) := by sorry

end
end OMA.S_mo_117146_c2
