import OMAReductions.R_oeis_a072124_R1_H2_R1
import Mathlib

/-!
Use the first two moments of the digit frequencies on the alphabet 1, 2, 4.
The first moment counts positions and the second counts ordered pairs with
equal digits, including the diagonal. A strict dispersion estimate rules
out a frequency at or below the threshold.
-/
namespace OMA.R_oeis_a072124_R1_H2_R1_H1_R1

/-- Sum any weight over the positions occupied by the three selected digits. -/
def H1 : Prop :=
  ∀ (L : List ℕ) (w : ℕ → ℕ),
    let A := L.filter (fun d => decide (d = 1 ∨ d = 2 ∨ d = 4))
    (A.map w).sum = L.count 1 * w 1 + L.count 2 * w 2 + L.count 4 * w 4

/-- The extremal second moment for one small frequency. -/
def H2 : Prop :=
  ∀ x y z N : ℕ, 3*N < x+y+z → x ≤ N →
    (x+y+z)^2 + 3*N^2 ≤ 2*(x^2+y^2+z^2) + 2*N*(x+y+z)

/-- An absolute mass bound and a collision bound for the three-digit alphabet. -/
def H3 : Prop :=
  ∀ k : ℕ, 27336 < k → Even k →
    let L := Nat.digits 10 (k.factorial / 10^(k/10))
    let A := L.filter (fun d => decide (d = 1 ∨ d = 2 ∨ d = 4))
    let C := (A.map (fun d => A.count d)).sum
    30000 < A.length ∧ 2*C + 20000*A.length < A.length^2 + 300000000

theorem main : H1 → H2 → H3 → OMA.R_oeis_a072124_R1_H2_R1.H1 := by
  intro h1 h2 h3 k hk he hs
  let L := Nat.digits 10 (k.factorial / 10^(k/10))
  let A := L.filter (fun d => decide (d = 1 ∨ d = 2 ∨ d = 4))
  have hm : A.length = L.count 1 + L.count 2 + L.count 4 := by
    simpa [A] using h1 L (fun _ => 1)
  have hc : (A.map (fun d => A.count d)).sum =
      (L.count 1)^2 + (L.count 2)^2 + (L.count 4)^2 := by
    have h := h1 L (fun d => A.count d)
    have ha1 : A.count 1 = L.count 1 := List.count_filter (p := fun d => decide (d = 1 ∨ d = 2 ∨ d = 4)) (by decide)
    have ha2 : A.count 2 = L.count 2 := List.count_filter (p := fun d => decide (d = 1 ∨ d = 2 ∨ d = 4)) (by decide)
    have ha4 : A.count 4 = L.count 4 := List.count_filter (p := fun d => decide (d = 1 ∨ d = 2 ∨ d = 4)) (by decide)
    dsimp only at h
    rw [ha1, ha2, ha4] at h
    simpa only [pow_two] using h
  have ht : 30000 < A.length ∧
      2*(A.map (fun d => A.count d)).sum + 20000*A.length < A.length^2 + 300000000 :=
    h3 k hk he
  rw [hc, hm] at ht
  have hb := h2 (L.count 1) (L.count 2) (L.count 4) 10000 ht.1 hs
  exact (ht.2.not_ge hb).elim

end OMA.R_oeis_a072124_R1_H2_R1_H1_R1
