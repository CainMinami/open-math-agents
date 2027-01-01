-- corrects: mo-286821
import Mathlib

/-!
按 MathOverflow 286821 回答的约定，计数 x < y < z 的单色三元组。
每对 (x,y) 唯一确定 z。对所有平衡染色和颜色取最大值时，
两个计数分别为 Θ(m²) 和 Θ(m log m)，且同一染色同时见证两个下界。
-/
namespace OMA.S_mo_286821_c2
open Finset

def balanced (ε : ℝ) (m : ℕ) (c : ℕ → Bool) : Prop :=
  ∀ b : Bool, ε * m < (((Icc 1 m).filter (fun x => c x = b)).card : ℝ)

def row (op : ℕ → ℕ → ℕ) (m : ℕ) (c : ℕ → Bool) (b : Bool) (x : ℕ) : ℕ :=
  ((Icc 1 m).filter fun y => x < y ∧ y < op x y ∧ op x y ≤ m ∧
    c x = b ∧ c y = b ∧ c (op x y) = b).card

def triples (op : ℕ → ℕ → ℕ) (m : ℕ) (c : ℕ → Bool) (b : Bool) : ℕ :=
  ∑ x ∈ Ico 1 (m+1), row op m c b x

theorem main : ∀ ε : ℝ, 0 < ε → ε < 1/2 →
    ∀ᶠ m : ℕ in Filter.atTop,
      (∀ (c : ℕ → Bool) (b : Bool), triples (· + ·) m c b ≤ m^2 ∧
        triples (· * ·) m c b ≤ m * (Nat.log 2 m + 1)) ∧
      (∃ c : ℕ → Bool, balanced ε m c ∧
        m^2 ≤ 64 * triples (· + ·) m c true ∧
        m * Nat.log 2 m ≤ 64 * triples (· * ·) m c true) ∧
      64 * (m * (Nat.log 2 m + 1)) < m^2 := by sorry

end OMA.S_mo_286821_c2
