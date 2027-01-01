-- corrects: mo-216030
import Mathlib

/-!
# Odds of small residues
https://mathoverflow.net/questions/216030

Use natural density in expanding positive cubes, conditioning on the
inequalities in the first question only. Each alternative requires its
own inverse to exist. For the first, (a*b)*t ≡ 1 already implies this.
The witness t is the least nonnegative residue in either case.
-/

namespace OMA.S_mo_216030_c2
open Filter Finset Topology
open scoped Classical

def hit (c : ℝ) (m a b : ℕ) : Prop :=
  a.Coprime b ∧ ∃ t : ℕ, t < m ∧ (t : ℝ) < Real.log m ^ c ∧
    (a * b * t ≡ 1 [MOD m] ∨ (a.Coprime m ∧ a * t ≡ b [MOD m]))

def sample (restricted : Bool) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n) ×ˢ (Icc 1 n)).filter fun (m,a,b) =>
    restricted = true → a < m ∧ b < m ∧ m < a * b

noncomputable def probability (c : ℝ) (restricted : Bool) (n : ℕ) : ℝ :=
  let s := sample restricted n
  ((s.filter fun (m,a,b) => hit c m a b).card : ℝ) / s.card

theorem main : ∀ c : ℝ, 1 ≤ c →
    Tendsto (probability c true) atTop (𝓝 0) ∧
    Tendsto (probability c false) atTop (𝓝 0) := by sorry

end OMA.S_mo_216030_c2
