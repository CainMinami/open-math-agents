import OMAReductions.R_oeis_a340462_R2
import Mathlib.RingTheory.Int.Basic

-- Credit: @djinyus
-- Source: https://oeis.org/A340462
-- Credit: @sunidhiashtekar (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/223201
-- Credit: @brownjasonlee (the lines m = 3n ± 1 and the elliptic map)
-- Source: https://lefttosolve.com/p/oeis-a340462 (note of 2026-12-09)

namespace OMA.R_oeis_a340462_R2_H2_R1

/-!
Put k = 2h-s and L = 2h+s. The odd leg gives L²-x² = k²-1.
On k = -1 the even-leg square would force a square congruent to
3 modulo 4. On k = 1 the problem leads to an integral point on
a fixed elliptic curve. We do not assume any table of its points.

Off those lines the two positive divisors d = L-|x| and e = L+|x|
of k²-1 determine h and s uniquely. Only finitely many pairs have
to be tested per signed k. A further gap test holds simultaneously
at every ratio q²/(2p²), by comparing 2p²h+q²s to |pqx|.
-/

def H1 : Prop :=
  ∀ X Y : ℤ, 6 < X → X % 20 = 6 → Y^2 ≠ X^3-X^2+9*X-9

def H2 : Prop :=
  ∀ k d e h s : ℤ, 0 < d → d < e → d*e = k^2-1 →
    d+e = 2*(2*h+s) → k = 2*h-s → 2*(2*h+s) ≤ k^2 →
    0 < h → h < s → Odd h → IsCoprime s h → 3*s^3 < 2*h^4 →
    (∀ p q : ℤ, 0 < p → 0 < q →
      let D := (2*p^2*h-q^2*s)^2-(p*q)^2
      D = 0 ∨ 2*(2*p^2*h+q^2*s)-1 ≤ |D|) →
    IsSquare (4*s^2-4*h^2+1) → ¬ IsSquare (4*s^2+4*h^2+1)

lemma square_gap (A B : ℤ) (ha : 0 < A) :
    A^2-B^2 = 0 ∨ 2*A-1 ≤ |A^2-B^2| := by
  rw [← sq_abs B]
  rcases lt_trichotomy |B| A with lt | eq | gt
  · right
    have le : |B| ≤ A-1 := by omega
    have h := mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ A-1+|B| by have := abs_nonneg B; omega)
    exact le_trans (by nlinarith only [h] : 2*A-1 ≤ A^2-|B|^2) (le_abs_self _)
  · left
    rw [eq, sub_self]
  · right
    have le : A+1 ≤ |B| := by omega
    have h := mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ |B|+(A+1) by omega)
    exact le_trans (by nlinarith only [h] : 2*A-1 ≤ -(A^2-|B|^2)) (neg_le_abs _)

lemma weighted (h s x p q : ℤ) (hh : 0 < h) (hs : 0 < s)
    (hx : x^2 = 8*s*h+1) (hp : 0 < p) (hq : 0 < q) :
    let D := (2*p^2*h-q^2*s)^2-(p*q)^2
    D = 0 ∨ 2*(2*p^2*h+q^2*s)-1 ≤ |D| := by
  dsimp only
  rw [show (2*p^2*h-q^2*s)^2-(p*q)^2 = (2*p^2*h+q^2*s)^2-(p*q*x)^2 by
    rw [mul_pow (p*q), hx]
    ring]
  exact square_gap _ _ (by positivity)

lemma positive_square (s b y : ℤ) (hs : 0 < s)
    (hc : IsCoprime s b) (he : s*b = y^2) : ∃ r : ℤ, s = r^2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime hc he
  · exact ⟨r, hr⟩
  · nlinarith [sq_nonneg r]

lemma minus_line (h s y : ℤ) (hh : Odd h) (hs : 0 < s)
    (hk : 2*h-s = -1) (hy : y^2 = 4*s^2-4*h^2+1) : False := by
  have se : s = 2*h+1 := by omega
  have hc : IsCoprime s (3*s+2) := by
    refine ⟨1+3*h,-h,?_⟩
    rw [se]
    ring
  obtain ⟨r,hr⟩ := positive_square s (3*s+2) y hs hc (by rw [hy, se]; ring)
  obtain ⟨i,hi⟩ := hh
  have mod4 : r^2 % 4 = 3 := by omega
  rw [sq, Int.mul_emod] at mod4
  have : 0 ≤ r % 4 := Int.emod_nonneg _ (by decide)
  have : r % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  rcases (show r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 by omega) with e | e | e | e <;>
    rw [e] at mod4 <;> revert mod4 <;> decide

lemma plus_line (bound : H1) (h s y z : ℤ) (hh : Odd h) (hs : h < s)
    (hk : 2*h-s = 1) (hy : y^2 = 4*s^2-4*h^2+1)
    (hz : z^2 = 4*s^2+4*h^2+1) : False := by
  have se : s = 2*h-1 := by omega
  have hc : IsCoprime s (3*s-2) := by
    refine ⟨3*h-1,-h,?_⟩
    rw [se]
    ring
  obtain ⟨r,hr⟩ := positive_square s (3*s-2) y (by omega) hc (by rw [hy, se]; ring)
  obtain ⟨i,hi⟩ := hh
  apply bound (5*s+1) (5*r*z) (by omega) (by omega)
  rw [mul_pow, mul_pow, hz, ← hr, se]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a340462_R2.H2 := by
  intro first rest h s u v a b x hh hs odd co band _ _ _ _ uv ab vu sum hx
  have sp : 0 < s := by omega
  have hy : (2*s-a)^2 = 4*s^2-4*h^2+1 := by
    rw [show b = 4*s-a by omega] at ab
    nlinarith only [ab]
  have hz : (2*s+u)^2 = 4*s^2+4*h^2+1 := by
    rw [show v = 4*s+u by omega] at uv
    nlinarith only [uv]
  by_cases neg : 2*h-s = -1
  · exact minus_line h s _ odd sp neg hy
  by_cases pos : 2*h-s = 1
  · exact plus_line first h s _ _ odd hs pos hy hz
  let L := 2*h+s
  let k := 2*h-s
  have lp : 0 < L := by dsimp [L]; omega
  have diff : L^2-x^2 = k^2-1 := by
    dsimp [L,k]
    rw [hx]
    ring
  have nz : 1 < k^2 := by
    have g := square_gap L x lp
    rw [diff] at g
    have l2 : 2 ≤ L := by dsimp [L]; omega
    have ne : k^2 ≠ 1 := by
      intro one
      have z0 : (k-1)*(k+1) = 0 := by nlinarith only [one]
      rcases mul_eq_zero.mp z0 with a0 | a0 <;> dsimp [k] at a0 <;> omega
    have kn := sq_nonneg k
    by_contra! hle
    have hz0 : k^2 = 0 := by omega
    rw [hz0, show |(0:ℤ)-1| = 1 by decide] at g
    omega
  have lt : |x| < L := by
    by_contra! ge
    have f := mul_nonneg (sub_nonneg.mpr ge) (show 0 ≤ |x|+L by omega)
    nlinarith only [f, diff, nz, sq_abs x]
  have xp : 0 < |x| := abs_pos.mpr (by intro eq; rw [eq] at hx; nlinarith [mul_pos hh sp])
  have pair : (L-|x|)*(L+|x|) = k^2-1 := by
    rw [← diff, ← sq_abs x]
    ring
  have size : 2*L ≤ k^2 := by
    rcases square_gap L x lp with z | g
    · omega
    rw [diff, abs_of_pos (by omega : 0 < k^2-1)] at g
    omega
  apply rest k (L-|x|) (L+|x|) h s (by omega) (by omega) pair (by dsimp [L]; ring)
    rfl size hh hs odd co band (weighted h s x · · hh sp hx)
  · exact ⟨2*s-a, by rw [← hy, sq]⟩
  · exact ⟨2*s+u, by rw [← hz, sq]⟩

end OMA.R_oeis_a340462_R2_H2_R1
