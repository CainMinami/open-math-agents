-- corrects: mo-360481
import Mathlib

/-!
Arithmetic-geometric mean for rationals? (MathOverflow 360481)
Use the real AGM on nonnegative inputs, with positive denominators.
The strict error test enumerates depths and bounded integer quadruples.
For fixed positive tolerance an expanding interval has explicit witnesses.
Near the height cutoff even half-integers inaccessible to any diagonal
input are attained within a vanishing error by consecutive integers.
-/
namespace OMA.S_mo_360481_c2
open Filter

def growth (f : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b in atTop,
    c * Real.log (Real.log b) ≤ f b ∧ f b ≤ C * Real.log b

noncomputable def step (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (min x y, max x y)
  | n+1 => let z := step x y n
           (Real.sqrt (z.1 * z.2), (z.1 + z.2) / 2)

noncomputable def agm (x y : ℝ) : ℝ := sSup (Set.range fun n => (step x y n).1)

def allowed (H : ℝ) (a d c e : ℕ) : Prop :=
  0 < d ∧ 0 < e ∧ (a:ℝ) < H ∧ (d:ℝ) < H ∧ (c:ℝ) < H ∧ (e:ℝ) < H

def hit (H r ε : ℝ) : Prop :=
  ∃ a d c e, allowed H a d c e ∧ |r - agm (a / (d:ℝ)) (c / (e:ℝ))| < ε

theorem main : ∀ f : ℝ → ℝ, growth f →
  (∀ (b ε : ℝ) (p q : ℕ), 0 < b → 0 < ε → 0 < p → 0 < q → (p:ℝ) < b → (q:ℝ) < b →
    let r := (p:ℝ) / q
    hit (f b) r ε ↔ ∃ n a d c e : ℕ, allowed (f b) a d c e ∧
      |r - (step (a / (d:ℝ)) (c / (e:ℝ)) n).1| + f b / 2^n < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 0 < D ∧ ∀ᶠ b in atTop,
    ∀ p q : ℕ, 0 < p → 0 < q → (p:ℝ) < b → (q:ℝ) < b →
    let r := (p:ℝ) / q
    r ≤ f b / (2 * D) →
    let k := ⌊r * D⌋₊
    allowed (f b) (k+1) D (k+2) D ∧
    |r - agm ((k+1:ℕ) / (D:ℝ)) ((k+2:ℕ) / (D:ℝ))| < ε) ∧
  (∀ᶠ b in atTop, ∃ n : ℕ, 0 < n ∧ f b < ↑(2*n+1 : ℕ) ∧ ↑(2*n+1 : ℕ) < b ∧ 2 < b ∧
    allowed (f b) n 1 (n+1) 1 ∧
    |↑(2*n+1 : ℕ) / (2:ℝ) - agm n (n+1)| < 1 / (4 * f b) ∧
    ∀ a d : ℕ, allowed (f b) a d a d →
      (1:ℝ)/2 ≤ |↑(2*n+1 : ℕ) / (2:ℝ) - agm (a / (d:ℝ)) (a / (d:ℝ))|) := by sorry

end OMA.S_mo_360481_c2
