-- corrects: mo-133310
import Mathlib

namespace OMA.S_mo_133310_c2
open Finset
variable {p : ℕ} [Fact p.Prime]

def sums (B C : Finset (ZMod p)) : Finset (ZMod p) :=
  (B ×ˢ C).image (fun t => t.1 + t.2)

def distance (A S : Finset (ZMod p)) : ℕ :=
  (S \ A).card + (A \ S).card

def room (B U : Finset (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun c => ∀ b ∈ B, b + c ∈ U

def mass (U : Finset (ZMod p)) : ℕ :=
  ∑ B ∈ (univ : Finset (Finset (ZMod p))).filter (fun B => 2 ≤ B.card),
    (2 ^ (room B U).card - ((room B U).card + 1))

/-! 对包含于 U 的有序分解总数做子集格反演。每步扣除所有真子集的贡献，
深度超过 U 的基数时得到恰好生成 U 的分解数。 -/
def coeff : ℕ → Finset (ZMod p) → ℕ
  | 0, _ => 0
  | n + 1, U => mass U - ∑ T ∈ U.ssubsets, coeff n T

def support (p : ℕ) [Fact p.Prime] : Finset (Finset (ZMod p)) :=
  insert univ (univ.filter fun U => 0 < coeff (U.card + 1) U)

def optimum (A : Finset (ZMod p)) : ℕ :=
  (support p).inf' (by exact ⟨univ, mem_insert_self _ _⟩) (distance A)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    (∃ B C : Finset (ZMod p), 2 ≤ B.card ∧ 2 ≤ C.card ∧
      distance A (sums B C) = optimum A) ∧
    (∀ B C : Finset (ZMod p), 2 ≤ B.card → 2 ≤ C.card →
      optimum A ≤ distance A (sums B C)) ∧
    (2 ≤ A.card → (p - 1) * optimum A ≤ A.card * (p - A.card)) := by sorry

end OMA.S_mo_133310_c2
