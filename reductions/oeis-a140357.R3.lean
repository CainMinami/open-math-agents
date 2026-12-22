import OMAStatements.S_oeis_a140357
import Mathlib

-- Reduction oeis-a140357.R3 of A140357: balanced crossings and binary itineraries.
-- Credit: @cngilliland
-- Credit: @para1lel
-- Source: https://oeis.org/A140357
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/306656
-- The separation estimate and deadline are from PR 306656, credited below.

/-!
For any two trajectories that never meet, in every window starting
at denominator m ≥ 1001 and ending at 3600000000 m³ there is a time
with next denominator t, positions x,y and gap g = |x−y| satisfying

    3|t−x−y| < 2g    and    t² ≤ 60000g³.

In particular they straddle t/2 with both distances greater than g/6.
Agreement of their binary itineraries after any finite prefix therefore
characterizes eventual equality. This also holds for the OEIS convention
which cuts at the current index divided by two.

For the proof, let S be the sum after one update. Start at a large gap
given by the R2 deadline. If g² ≥ D S with D ≥ 1000, then outside the
indicated central strip the analogous inequality holds next time with
D replaced by D+4. Also the next gap is at least D, so the growth
cannot continue for long. Transferring the size through this argument
preserves exponent 2/3.

The two open questions split balanced crossings by size. H1 rules out
late crossings of relative gap at least 1/10. H2 asks only for windows
without crossings in the intermediate range. Both are necessary.
-/

namespace OMA.R_oeis_a140357_R3
open OMA.S_oeis_a140357

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/306656
-- The following lemmas through restart are by @cngilliland in R2,
-- building on @PythonProgrammer77's note 2656499. Rechecked here.
private theorem square (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)
    grind only

private theorem box {x y : Int} (lo : -y ≤ x) (hi : x ≤ y) : x*x ≤ y*y := by
  have := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  grind only

private theorem bounds {m x : Nat} (hm : 1 ≤ m) (hx : x ≤ m) :
    let M := (m : Int)
    let X := (x : Int)
    let A := (rule m x : Int)
    A ≤ M ∧ M*A ≤ 4*X*(M-X) ∧ 4*X*(M-X) < M*(A+1) := by
  dsimp only [rule]
  have ha := Int.ofNat_le.mpr (Nat.div_mul_le_self (4*x*(m-x)) m)
  have hb := Int.ofNat_lt.mpr (Nat.lt_mul_div_succ (4*x*(m-x)) hm)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one,
    Int.ofNat_sub hx] at ha hb
  refine ⟨Int.le_of_mul_le_mul_left ?_ (show (0:Int) < m by omega), ?_, hb⟩
  · have := square ((m:Int) - 2*x)
    grind only
  · grind only

private theorem jump {m x y a b : Int} (_hm : 1 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (h : a = b+1 ∨ b = a+1) (d : x = y+1 ∨ y = x+1) :
    -(m-1) ≤ 2*(x+y-m) ∧ 2*(x+y-m) ≤ m-1 := by
  rcases h with h|h <;> rcases d with d|d <;> subst_vars <;> grind only

private theorem next_loc {m x y a b : Int} (hm : 100 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (h : a = b+1 ∨ b = a+1) (d : x = y+1 ∨ y = x+1) :
    3*(m+1) - 2*(a+b) ≤ 6 := by
  obtain ⟨lo,hi⟩ := jump (by omega) l u v w h d
  have hs := box lo hi
  have hd : (x-y)*(x-y) = 1 := by rcases d with d|d <;> subst_vars <;> grind only
  apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
  grind only

private theorem round_cell {m x a : Int} (hm : 100 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (lo : -8 ≤ 4*x-3*m) (hi : 4*x-3*m ≤ 8) :
    let t := 9*m-8*x-4*a
    (4*x = 3*m ∧ 0 ≤ t ∧ t ≤ 3) ∨ (4*x ≠ 3*m ∧ 1 ≤ t ∧ t ≤ 4) := by
  dsimp only
  have hs := box (x := 4*x-3*m) (y := 8) (by omega) hi
  have ht : 0 ≤ 9*m-8*x-4*a ∧ 9*m-8*x-4*a ≤ 4 := by
    have sn := square (4*x-3*m)
    constructor
    · apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
      grind only
    · apply Classical.byContradiction
      intro e
      have := Int.mul_le_mul_of_nonneg_left (show 5 ≤ 9*m-8*x-4*a by omega)
        (show 0 ≤ m by omega)
      grind only
  by_cases e : 4*x = 3*m
  · left
    refine ⟨e,ht.1,?_⟩
    have sq : (4*x-3*m)*(4*x-3*m) = 0 := by rw [show 4*x-3*m=0 by omega]; decide +kernel
    have hlt : m*(9*m-8*x-4*a) < m*4 := by grind only
    have := Int.lt_of_mul_lt_mul_left hlt (by omega)
    omega
  · right
    have sq : 0 < (4*x-3*m)*(4*x-3*m) := by
      have hn := Int.mul_ne_zero (show 4*x-3*m ≠ 0 by omega) (show 4*x-3*m ≠ 0 by omega)
      have := square (4*x-3*m)
      omega
    have hlt : m*0 < m*(9*m-8*x-4*a) := by grind only
    have := Int.lt_of_mul_lt_mul_left hlt (by omega)
    omega

private theorem locked {m x y a b : Int} (hm : 100 ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (h : a = b+1 ∨ b = a+1) (d : x = y+1 ∨ y = x+1)
    (loc : 3*m-2*(x+y) ≤ 6) : 3*m-2*(x+y) = 2 := by
  obtain ⟨_,hi⟩ := jump (by omega) l u v w h d
  have hx := round_cell hm l u (by omega) (by omega)
  have hy := round_cell hm v w (by omega) (by omega)
  dsimp only at hx hy
  omega

private theorem local_bound {m x y a b c e g h K : Int}
    (hm : 100 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (am : a ≤ m) (bm : b ≤ m)
    (hc : 0 ≤ c) (he : 0 ≤ e)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (cl : (m+1)*c ≤ 4*a*(m+1-a)) (el : (m+1)*e ≤ 4*b*(m+1-b))
    (gg : g = x-y ∨ g = y-x) (hh : h = a-b ∨ h = b-a)
    (_hp : 1 ≤ h) (_hK : 0 ≤ K) (fold : g*g ≤ K*m) :
    4*(g*g)*(c+e) ≤ (a+b)*(h+1)*(h+1) + 32*(K+2)*(g*g) := by
  have m0 : 0 ≤ m := by omega
  have p0 : 0 ≤ a+b := by omega
  have gs : g*g = (x-y)*(x-y) := by rcases gg with rfl|rfl <;> grind only
  have db : -(m*(h+1)) ≤ 4*(x-y)*(m-x-y) ∧ 4*(x-y)*(m-x-y) ≤ m*(h+1) := by
    have z := Int.mul_nonneg m0 (show 0 ≤ h by omega)
    rcases hh with rfl|rfl <;> grind only
  have ds : 16*(g*g)*((m-x-y)*(m-x-y)) ≤ m*m*((h+1)*(h+1)) := by
    have := box db.1 db.2
    rw [gs]
    grind only
  have s : m*m*(c+e) ≤ 4*(a+b)*((m-x-y)*(m-x-y) + g*g + 2*m) := by
    have dif := square (a-b)
    have step : m*(c+e) ≤ 2*(a+b)*(2*m+2-a-b) := by grind only
    have bnd : m*(2*m+2-a-b) ≤ 2*((m-x-y)*(m-x-y) + g*g + 2*m) := by
      grind only
    have := Int.mul_le_mul_of_nonneg_left bnd p0
    have := Int.mul_le_mul_of_nonneg_left step m0
    grind only
  have rem : (a+b)*(g*g + 2*m) ≤ 2*m*m*(K+2) := by
    have t1 := Int.mul_le_mul_of_nonneg_left (show g*g+2*m ≤ K*m + 2*m by omega) p0
    have t2 := Int.mul_le_mul_of_nonneg_right (show a+b ≤ 2*m by omega)
      (show 0 ≤ K*m + 2*m by have := square g; omega)
    grind only
  have z1 := Int.mul_le_mul_of_nonneg_left s (square g)
  have z2 := Int.mul_le_mul_of_nonneg_left ds p0
  have z3 := Int.mul_le_mul_of_nonneg_left rem (square g)
  apply Int.le_of_mul_le_mul_left (a := m*m) _ (Int.mul_pos (by omega) (by omega))
  grind only

private theorem lip {m x y a b g h : Int} (hm : 100 ≤ m)
    (ax : 0 ≤ x) (bx : x ≤ m) (ay : 0 ≤ y) (by' : y ≤ m)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (gg : g = x-y ∨ g = y-x) (hh : h = a-b ∨ h = b-a) (gp : 1 ≤ g) : h ≤ 4*g := by
  have s := Int.mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ x+y by omega)
  have t := Int.mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ 2*m-x-y by omega)
  have z : m*h < m*(4*g+1) := by
    rcases gg with rfl|rfl <;> rcases hh with rfl|rfl <;> grind only
  have := Int.lt_of_mul_lt_mul_left z (by omega)
  omega

private theorem margin {g h : Int} (gp : 1 ≤ g) (hp : 1 ≤ h) (lim : h ≤ 4*g)
    (different : g ≠ 1 ∨ h ≠ 1) :
    max 2 (4*g-3)*((h+1)*(h+1)) + g*g ≤ 4*(g*g)*max 2 (4*h-3) := by
  by_cases e : g = 1
  · have : h = 2 ∨ h = 3 ∨ h = 4 := by omega
    subst g
    rcases this with rfl|rfl|rfl <;> decide +kernel
  rw [Int.max_eq_right (show 2 ≤ 4*g-3 by omega)]
  by_cases f : h = 1
  · subst h
    rw [Int.max_eq_left (by decide)]
    have := square (g-2)
    grind only
  rw [Int.max_eq_right (show 2 ≤ 4*h-3 by omega)]
  have z := Int.mul_nonneg (show 0 ≤ 4*g-3 by omega)
    (Int.mul_nonneg (show 0 ≤ h-2 by omega) (show 0 ≤ 4*g-h by omega))
  by_cases q : g = 2
  · subst g
    grind only
  have z' := Int.mul_nonneg (show 0 ≤ 4*g-12 by omega) (show 0 ≤ 4*g-h by omega)
  have := square g
  grind only

private theorem contract {g h S T K B D : Int}
    (gp : 1 ≤ g) (hp : 1 ≤ h) (lim : h ≤ 4*g)
    (different : g ≠ 1 ∨ h ≠ 1) (dp : 0 ≤ D) (de : D = 8*(K+2)) (big : 54*D ≤ B)
    (cap : S ≤ B*max 2 (4*g-3)+2*D)
    (recurr : 4*(g*g)*T ≤ S*(h+1)*(h+1) + 32*(K+2)*(g*g)) :
    T ≤ B*max 2 (4*h-3) := by
  have z := Int.mul_le_mul_of_nonneg_left (margin gp hp lim different) (show 0 ≤ B by omega)
  have v := Int.mul_le_mul_of_nonneg_right cap (square (h+1))
  have r := Int.mul_le_mul_of_nonneg_left (box (x := h+1) (y := 5*g)
    (by omega) (by omega)) dp
  have w := Int.mul_le_mul_of_nonneg_right big (square g)
  apply Int.le_of_mul_le_mul_left (a := 4*(g*g)) _
    (Int.mul_pos (by decide) (Int.mul_pos (by omega) (by omega)))
  subst D
  grind only

private theorem prefix_bound {g s : Nat → Int} {K : Int} {N : Nat} (kp : 100 ≤ K)
    (gp : ∀ i, 1 ≤ g i)
    (base : s 0 ≤ 2*K) (lim : ∀ i, g (i+1) ≤ 4*g i)
    (four : ∀ i, g i = 1 → g (i+1) = 1 → g (i+2) = 1 → g (i+3) = 1 → False)
    (recurr : ∀ i, i < N → 4*(g i*g i)*s (i+1) ≤
        s i*(g (i+1)+1)*(g (i+1)+1) + 32*(K+2)*(g i*g i)) :
    s N ≤ 1800*K*g N := by
  let D := 8*(K+2)
  let W (i : Nat) := (54*D)*max 2 (4*g i-3)
  have dp : 0 ≤ D := by unfold D; omega
  have caps (i : Nat) (hi : i ≤ N) :
      s i ≤ W i+2*D ∧
      (g i = 1 → g (i+1) = 1 → s i ≤ W i+D) ∧
      (g i = 1 → g (i+1) = 1 → g (i+2) = 1 → s i ≤ W i) := by
    induction i with
    | zero =>
      have z := Int.mul_le_mul_of_nonneg_left (show 2 ≤ max 2 (4*g 0-3) by omega)
        (show 0 ≤ 54*D by omega)
      have b : s 0 ≤ W 0 := by unfold W; unfold D at *; omega
      exact ⟨by omega,fun _ _ => by omega,fun _ _ _ => b⟩
    | succ i ih =>
      obtain ⟨u,v,w⟩ := ih (by omega)
      have reci := recurr i hi
      by_cases q : g i ≠ 1 ∨ g (i+1) ≠ 1
      · have b : s (i+1) ≤ W (i+1) :=
          contract (gp i) (gp (i+1)) (lim i) q dp rfl (Int.le_refl _) u reci
        exact ⟨by omega,fun _ _ => by omega,fun _ _ _ => b⟩
      · have a : g i = 1 := by omega
        have b : g (i+1) = 1 := by omega
        have eq : W (i+1) = W i := by unfold W; rw [a,b]
        have st : s (i+1) ≤ s i + D := by rw [a,b] at reci; unfold D; omega
        have h := v a b
        exact ⟨by omega,fun _ c => by have := w a b c; omega,
          fun _ c d => False.elim (four i a b c d)⟩
  have u := (caps N (Nat.le_refl _)).1
  have p := gp N
  have v := Int.mul_le_mul_of_nonneg_left (show max 2 (4*g N-3) ≤ 4*g N-2 by omega)
    (show 0 ≤ 54*D by omega)
  have w := Int.mul_le_mul_of_nonneg_right (show 216*D ≤ 1800*K by unfold D; omega)
    (show 0 ≤ g N by omega)
  unfold W at u
  grind only

private theorem abs_gap (x y : Int) :
    ((x-y).natAbs : Int) = x-y ∨ ((x-y).natAbs : Int) = y-x := by omega

/-- A bound on all previous gaps controls the current one from below.
Only indices strictly before N need an upper bound. -/
theorem separation {m K : Int} {X Y : Nat → Int} {N : Nat}
    (hm : 100 ≤ m) (kp : m ≤ K)
    (ax : ∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i)
    (ay : ∀ i : Nat, 0 ≤ Y i ∧ Y i ≤ m+i)
    (Xrule : ∀ i : Nat, let t := m+i
                        0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                        t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1))
    (Yrule : ∀ i : Nat, let t := m+i
                        0 ≤ Y (i+1) ∧ Y (i+1) ≤ t ∧
                        t*Y (i+1) ≤ 4*Y i*(t-Y i) ∧ 4*Y i*(t-Y i) < t*(Y (i+1)+1))
    (never : ∀ i, X i ≠ Y i)
    (fold : ∀ i : Nat, i < N → (X i-Y i)*(X i-Y i) ≤ K*(m+i)) :
    X (N+1)+Y (N+1) ≤ 1800*K*((X N-Y N).natAbs:Int) := by
  let g : Nat → Int := fun i => (X i-Y i).natAbs
  let s : Nat → Int := fun i => X (i+1) + Y (i+1)
  have gp (i : Nat) : 1 ≤ g i := by have := never i; unfold g; omega
  have unit (i : Nat) (h : g i = 1) : X i = Y i+1 ∨ Y i = X i+1 := by
    unfold g at h
    omega
  have center (i : Nat) (h0 : g i = 1) (h1 : g (i+1) = 1) (h2 : g (i+2) = 1) :
      3*(m+(i:Int)+1)-2*(X (i+1)+Y (i+1)) = 2 := by
    obtain ⟨_,_,l,u⟩ := Xrule i
    obtain ⟨_,_,v,w⟩ := Yrule i
    obtain ⟨_,_,l',u'⟩ := Xrule (i+1)
    obtain ⟨_,_,v',w'⟩ := Yrule (i+1)
    have loc := next_loc (by omega) l u v w (unit _ h1) (unit _ h0)
    have z := locked (by omega) l' u' v' w' (unit _ h2) (unit _ h1) (by omega)
    omega
  have four (i : Nat) (h0 : g i = 1) (h1 : g (i+1) = 1)
      (h2 : g (i+2) = 1) (h3 : g (i+3) = 1) : False := by
    have := center i h0 h1 h2
    have := center (i+1) h1 h2 h3
    omega
  have lim (i : Nat) : g (i+1) ≤ 4*g i := by
    obtain ⟨_,_,l,u⟩ := Xrule i
    obtain ⟨_,_,v,w⟩ := Yrule i
    exact lip (by omega) (ax i).1 (ax i).2 (ay i).1 (ay i).2 l u v w
      (abs_gap _ _) (abs_gap _ _) (gp _)
  have recur (i : Nat) (hi : i < N) : 4*(g i*g i)*s (i+1) ≤
      s i*(g (i+1)+1)*(g (i+1)+1) + 32*(K+2)*(g i*g i) := by
    obtain ⟨ha,am,l,u⟩ := Xrule i
    obtain ⟨hb,bm,v,w⟩ := Yrule i
    obtain ⟨hc,_,cl,_⟩ := Xrule (i+1)
    obtain ⟨he,_,el,_⟩ := Yrule (i+1)
    rw [show m+((i+1:Nat):Int) = m+(i:Int)+1 by omega] at cl el
    exact local_bound (by omega) ha hb am bm hc he l u v w cl el (abs_gap _ _)
      (abs_gap _ _) (gp _) (by omega) (by
        show ((X i-Y i).natAbs:Int)*((X i-Y i).natAbs:Int) ≤ K*(m+i)
        rw [← Int.natCast_mul, Int.natAbs_mul_self]
        exact fold i hi)
  have base : s 0 ≤ 2*K := by
    have a := (Xrule 0).2.1
    have b := (Yrule 0).2.1
    change X (0+1)+Y (0+1) ≤ _
    omega
  exact prefix_bound (by omega) gp base lim four recur

private theorem high {m K s d : Int} (hm : 100000000*K*K*K ≤ m)
    (pos : 0 < m) (kp : 100 ≤ K) (small : d*d ≤ K*m)
    (sep : s ≤ 1800*K*(d.natAbs:Int)) : 4*s ≤ m := by
  have u : 0 ≤ 7200*K*(d.natAbs:Int) := Int.mul_nonneg
    (Int.mul_nonneg (by decide) (by omega)) (by omega)
  have v : (d.natAbs:Int)*(d.natAbs:Int) ≤ K*m := by
    rw [← Int.natCast_mul, Int.natAbs_mul_self]
    exact small
  have z := Int.mul_le_mul_of_nonneg_left v (square K)
  have w := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
  have r := square m
  have h : 7200*K*(d.natAbs:Int) ≤ m := by
    apply Int.le_of_mul_le_mul_left (a := 7200*K*(d.natAbs:Int)+m) _ (by omega)
    grind only
  grind only

/-- A finite deadline for a square-root-scale excursion with arbitrary
multiplier K, using only an initial segment of length 2·10^8 K³. -/
theorem deadline {m K : Int} {X Y : Nat → Int}
    (hm : 100 ≤ m) (kp : m ≤ K) (pos : ∀ i, 1 ≤ X (i+1))
    (ax : ∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i)
    (ay : ∀ i : Nat, 0 ≤ Y i ∧ Y i ≤ m+i)
    (Xrule : ∀ i : Nat, let t := m+i
                        0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                        t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1))
    (Yrule : ∀ i : Nat, let t := m+i
                        0 ≤ Y (i+1) ∧ Y (i+1) ≤ t ∧
                        t*Y (i+1) ≤ 4*Y i*(t-Y i) ∧ 4*Y i*(t-Y i) < t*(Y (i+1)+1))
    (never : ∀ i, X i ≠ Y i)
    : ∃ i : Nat, (i:Int) ≤ 200000000*K*K*K ∧
      K*(m+i) < (X i-Y i)*(X i-Y i) := by
  let L := (100000000*K*K*K).toNat
  have zz : K ≤ 100000000*K*K*K := by
    have u := Int.mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (show 0 ≤ K by omega)
    have v := Int.mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) (square K)
    grind only
  have eq : (L:Int) = 100000000*K*K*K := by unfold L; omega
  have double : 200000000*K*K*K = (L:Int)+L := by rw [eq]; grind only
  apply Classical.byContradiction
  intro no
  have small (i : Nat) (hi : i ≤ L+L) : (X i-Y i)*(X i-Y i) ≤ K*(m+i) := by
    exact Int.le_of_not_gt (fun e => no ⟨i,by omega,e⟩)
  have low (j : Nat) (hj : L ≤ j) (hj' : j ≤ L+L) : 4*X (j+1) ≤ m+j := by
    have sep := separation hm kp ax ay Xrule Yrule never
      (N := j) (fun i hi => small i (by omega))
    have := high (by omega) (by omega) (by omega) (small j hj') sep
    have := (Yrule j).1
    omega
  have grows (j : Nat) (hj : L ≤ j) (hj' : j ≤ L+L) : X (j+1) < X (j+2) := by
    have hx := pos j
    have hh := low j hj hj'
    have u := (Xrule (j+1)).2.2.2
    have hd := Int.mul_le_mul_of_nonneg_left
      (show 2*(m+((j+1:Nat):Int)) ≤ 4*(m+((j+1:Nat):Int)-X (j+1)) by omega)
      (show 0 ≤ X (j+1) by omega)
    have ht : (m+((j+1:Nat):Int))*(2*X (j+1)) <
              (m+((j+1:Nat):Int))*(X (j+2)+1) := by grind only
    have := Int.lt_of_mul_lt_mul_left ht (by omega)
    omega
  have lin (i : Nat) (hi : i ≤ L) : (i:Int) < X (L+i+1) := by
    induction i with
    | zero => exact pos L
    | succ i ih =>
      have u := ih (by omega)
      have v : X (L+i+1) < X (L+(i+1)+1) := grows (L+i) (by omega) (by omega)
      omega
  have := lin L (by omega)
  have := low (L+L) (by omega) (by omega)
  omega

private theorem valid {n x : Nat} (hn : 1 ≤ n) (hx : 1 ≤ x) (le : x ≤ n) (i : Nat) :
    1 ≤ orbit n x i ∧ orbit n x i ≤ n+i := by
  induction i with
  | zero => exact ⟨hx,le⟩
  | succ i ih =>
    rw [orbit]
    have u := bounds (m := n+i+1) (by omega) (show orbit n x i ≤ n+i+1 by omega)
    dsimp only at u
    let a := (orbit n x i : Int)
    let t := ((n+i+1:Nat):Int)
    have e := Int.mul_nonneg (show 0 ≤ a-1 by unfold a; omega)
      (show 0 ≤ t-a-1 by unfold t a; omega)
    have f : t ≤ 4*a*(t-a) := by
      have : 2 ≤ t := by unfold t; omega
      grind only
    have h := u.2.2
    have p : 0 < (rule (n+i+1) (orbit n x i) : Int) := by
      have v : t*1 < t*((rule (n+i+1) (orbit n x i):Int)+1) :=
        Int.lt_of_le_of_lt (by rw [Int.mul_one]; exact f) h
      have := Int.lt_of_mul_lt_mul_left v (show 0 ≤ t by unfold t; omega)
      omega
    have := u.1
    rw [← Nat.add_assoc]
    omega

private theorem paths {n x : Nat} (hn : 1 ≤ n) (hx : 1 ≤ x) (le : x ≤ n) :
    let X : Nat → Int := fun i => orbit n x i
    let m := (n:Int)+1
    (∀ i : Nat, 0 ≤ X i ∧ X i ≤ m+i) ∧
    (∀ i : Nat, let t := m+i
                0 ≤ X (i+1) ∧ X (i+1) ≤ t ∧
                t*X (i+1) ≤ 4*X i*(t-X i) ∧ 4*X i*(t-X i) < t*(X (i+1)+1)) := by
  dsimp only
  constructor
  · intro i
    have := valid hn hx le i
    omega
  · intro i
    have := valid hn hx le i
    have h := bounds (m := n+i+1) (by omega) (show orbit n x i ≤ n+i+1 by omega)
    rw [orbit, show (n:Int)+1+i = ((n+i+1:Nat):Int) by omega]
    exact ⟨by omega,h⟩

private theorem restart (n x t i : Nat) :
    orbit (n+t) (orbit n x t) i = orbit n x (t+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [orbit, ih, ← Nat.add_assoc t i 1, orbit, Nat.add_assoc n t i]


/-- If the gap is large compared with the sum of the two outputs, a
step outside the central strip still has a substantial output gap. -/
theorem away_gap {m D g h q S : Int}
    (hm : 100 ≤ m) (hd : 1000 ≤ D) (gp : 1 ≤ g) (hp : 1 ≤ h)
    (sh : h ≤ S) (ds : D*S ≤ g*g) (away : 2*g ≤ 3*q)
    (gap : 4*g*q ≤ m*(h+1))
    (sum : 2*m*m ≤ m*(S+2) + 2*(q*q+g*g)) : D ≤ h := by
  have q0 : 0 ≤ q := by omega
  by_cases t : m ≤ 3*q
  · have l := Int.mul_le_mul_of_nonneg_left t (show 0 ≤ g by omega)
    have v : 4*g ≤ 3*(h+1) := by
      apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
      grind only
    have a : g ≤ h := by omega
    apply Int.le_trans _ a
    apply Int.le_of_mul_le_mul_right (a := g) _ (by omega)
    have := Int.mul_le_mul_of_nonneg_left (show g ≤ S by omega) (show 0 ≤ D by omega)
    exact Int.le_trans this ds
  · have v1 := box (x := 3*q) (y := m) (by omega) (by omega)
    have v2 := box (x := 2*g) (y := m) (by omega) (by omega)
    have v : m ≤ S := by
      have t0 := Int.mul_nonneg (show 0 ≤ m-100 by omega) (show 0 ≤ m by omega)
      apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
      grind only
    have v3 := Int.mul_le_mul_of_nonneg_left v (show 0 ≤ D by omega)
    have v4 := Int.mul_le_mul_of_nonneg_left away (show 0 ≤ g by omega)
    have wh : 8*D ≤ 3*(h+1) := by
      apply Int.le_of_mul_le_mul_left (a := m) _ (by omega)
      grind only
    omega

theorem gain_arithmetic {D h U : Int} (hd : 1000 ≤ D) (dh : D ≤ h)
    (up : 0 ≤ U) (b : 16*D*U ≤ 13*(h+1)*(h+1) + 256*D) :
    (D+4)*U ≤ h*h := by
  have := Int.mul_nonneg (show 0 ≤ h-1000 by omega) (show 0 ≤ h by omega)
  have := Int.mul_nonneg (show 0 ≤ D-60 by omega) up
  grind only
/-- Away from a balanced fold, the lower bound on gap squared divided
by the next-state sum increases by at least four at each step. -/
theorem gain {m D g h q S U : Int}
    (hm : 100 ≤ m) (hd : 1000 ≤ D) (gp : 1 ≤ g) (hp : 1 ≤ h)
    (sh : h ≤ S) (sm : S ≤ 2*m) (up : 0 ≤ U)
    (ds : D*S ≤ g*g) (away : 2*g ≤ 3*q)
    (gap : 4*g*q ≤ m*(h+1))
    (sum : 2*m*m ≤ m*(S+2) + 2*(q*q+g*g))
    (nxt : m*m*U ≤ 4*S*(q*q+g*g+2*m)) :
    D ≤ h ∧ (D+4)*U ≤ h*h := by
  have dh := away_gap hm hd gp hp sh ds away gap sum
  have m0 : 0 ≤ m := by omega
  have s0 : 0 ≤ S := by omega
  have g0 : 0 ≤ g := by omega
  have v := box (x := 2*g) (y := 3*q) (by omega) away
  have ww := Int.mul_le_mul_of_nonneg_left v s0
  have mm := Int.mul_le_mul_of_nonneg_right sm m0
  have z : m*m*U ≤ 13*S*q*q + 16*m*m := by grind only
  have qq : 0 ≤ 4*g*q := Int.mul_nonneg (by omega) (by omega)
  have sq := box (x := 4*g*q) (y := m*(h+1)) (by omega) gap
  have za := Int.mul_le_mul_of_nonneg_left z (square g)
  have zb := Int.mul_le_mul_of_nonneg_left sq s0
  have rr : 16*(g*g)*U ≤ 13*S*(h+1)*(h+1)+256*(g*g) := by
    apply Int.le_of_mul_le_mul_left (a := m*m) _ (Int.mul_pos (by omega) (by omega))
    grind only
  have ra := Int.mul_le_mul_of_nonneg_left rr (show 0 ≤ D by omega)
  have rb := Int.mul_le_mul_of_nonneg_right ds (square (h+1))
  refine ⟨dh,gain_arithmetic hd dh up ?_⟩
  apply Int.le_of_mul_le_mul_left (a := g*g) _ (Int.mul_pos gp gp)
  grind only

/-- Convert the two floor rules at a pair into bounds for the next two sums.
Write q for the distance of x+y from the denominator. -/
theorem pair_bounds {m x y a b c e g h q : Int} (hm : 100 ≤ m)
    (ap : 0 ≤ a) (bp : 0 ≤ b)
    (cp : 0 ≤ c) (ep : 0 ≤ e)
    (l : m*a ≤ 4*x*(m-x)) (u : 4*x*(m-x) < m*(a+1))
    (v : m*b ≤ 4*y*(m-y)) (w : 4*y*(m-y) < m*(b+1))
    (cl : (m+1)*c ≤ 4*a*(m+1-a)) (el : (m+1)*e ≤ 4*b*(m+1-b))
    (gg : g = x-y ∨ g = y-x) (hh : h = a-b ∨ h = b-a)
    (qq : q = m-x-y ∨ q = x+y-m) (hp : 1 ≤ h) :
    4*g*q ≤ m*(h+1) ∧ 2*m*m ≤ m*(a+b+2) + 2*(q*q+g*g) ∧
    m*m*(c+e) ≤ 4*(a+b)*(q*q+g*g+2*m) := by
  have m0 : 0 ≤ m := by omega
  have gs : g*g = (x-y)*(x-y) := by rcases gg with rfl|rfl <;> grind only
  have qs : q*q = (m-x-y)*(m-x-y) := by rcases qq with rfl|rfl <;> grind only
  have bb : -(m*(h+1)) ≤ 4*(x-y)*(m-x-y) ∧ 4*(x-y)*(m-x-y) ≤ m*(h+1) := by
    have z := Int.mul_nonneg m0 (show 0 ≤ h by omega)
    rcases hh with rfl|rfl <;> grind only
  refine ⟨?_,?_,?_⟩
  · rcases gg with rfl|rfl <;> rcases qq with rfl|rfl <;> grind only
  · grind only
  · have dif := square (a-b)
    have step : m*(c+e) ≤ 2*(a+b)*(2*m+2-a-b) := by grind only
    have bnd : m*(2*m+2-a-b) ≤ 2*(q*q+g*g + 2*m) := by grind only
    have := Int.mul_le_mul_of_nonneg_left bnd (show 0 ≤ a+b by omega)
    have := Int.mul_le_mul_of_nonneg_left step m0
    grind only
/-- Scale at the first sufficiently balanced fold after a large excursion. -/
theorem sized_fold {m t D g q S : Int}
    (hm : 1000 ≤ m) (mt : m ≤ t) (hd : m ≤ D) (gp : 1 ≤ g) (qp : 0 ≤ q)
    (ds : D*S ≤ g*g) (center : 3*q < 2*g)
    (sum : 2*t*t ≤ t*(S+2) + 2*(q*q+g*g))
    (cap : t ≤ 3600000000*m*m*m) : t*t ≤ 60000*g*g*g := by
  have gt : 0 ≤ g := by omega
  have tp : 0 < t := by omega
  have t0 : 0 ≤ t := by omega
  by_cases c : t ≤ 2*g
  · have := box (x := t) (y := 2*g) (by omega) c
    have := Int.mul_nonneg (show 0 ≤ g-1 by omega) (square g)
    have := square g
    grind only
  have v1 := box (x := 3*q) (y := t) (by omega) (by omega)
  have v2 := box (x := 2*g) (y := t) (by omega) (by omega)
  have v : t ≤ S := by
    have := Int.mul_nonneg (show 0 ≤ t-100 by omega) t0
    apply Int.le_of_mul_le_mul_left (a := t) _ tp
    grind only
  have z : m*t ≤ g*g := by
    have := Int.mul_le_mul_of_nonneg_left v (show 0 ≤ m by omega)
    have := Int.mul_le_mul_of_nonneg_right hd (show 0 ≤ S by omega)
    grind only
  have za := Int.mul_nonneg (show 0 ≤ m by omega) t0
  have zb := box (x := m*t) (y := g*g) (by omega) z
  have zc := Int.mul_le_mul_of_nonneg_right zb za
  have zd := Int.mul_le_mul_of_nonneg_left z (square (g*g))
  have ze := Int.mul_le_mul_of_nonneg_right cap (Int.mul_nonneg (square t) t0)
  have gg := Int.mul_nonneg (square g) gt
  have ps : 0 < t*t+60000*g*g*g := by
    have := Int.mul_pos tp tp
    grind only
  apply Int.le_of_mul_le_mul_left _ ps
  linear_combination ze + 3600000000*zc + 3600000000*zd

/-- Transfer of the excursion to a visit with both large gap and
small midpoint error, with an explicit upper bound on the time. -/
theorem transfer {m : Int} {G Q S : Nat → Int}
    (hm : 1000 ≤ m)
    (gp : ∀ i, 1 ≤ G i) (qp : ∀ i, 0 ≤ Q i)
    (sh : ∀ i, G (i+1) ≤ S i) (sm : ∀ i, S i ≤ 2*(m+i))
    (rules : ∀ i : Nat, let t := m+i
      4*G i*Q i ≤ t*(G (i+1)+1) ∧
      2*t*t ≤ t*(S i+2)+2*(Q i*Q i+G i*G i) ∧
      t*t*S (i+1) ≤ 4*S i*(Q i*Q i+G i*G i+2*t))
    {k : Nat} (kp : (k:Int) ≤ 200000000*(2*m)*(2*m)*(2*m))
    (exc : 2*m*(m+k) < G k*G k) :
    ∃ i : Nat, m+i ≤ 3600000000*m*m*m ∧
      3*Q i < 2*G i ∧ (m+i)*(m+i) ≤ 60000*G i*G i*G i := by
  have cub : m ≤ m*m*m := by
    have u := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m by omega)
    have v := Int.mul_nonneg (show 0 ≤ m-1 by omega) (square m)
    grind only
  have bd : (k:Int) ≤ 1600000000*(m*m*m) := by grind only
  let L := (m+k+1).toNat
  have el : (L:Int) = m+k+1 := by unfold L; omega
  by_contra no
  have stepD (j : Nat) (hj : j ≤ L)
      (d : (m+4*(j:Int))*S (k+j) ≤ G (k+j)*G (k+j)) :
      m+4*(j:Int) ≤ G (k+j+1) ∧
      (m+4*(j:Int)+4)*S (k+j+1) ≤ G (k+j+1)*G (k+j+1) := by
    obtain ⟨g1,g2,g3⟩ := rules (k+j)
    have cap : m+((k+j:Nat):Int) ≤ 3600000000*m*m*m := by
      rw [show 3600000000*m*m*m = 3600000000*(m*m*m) by ring]
      omega
    have away : 2*G (k+j) ≤ 3*Q (k+j) := by
      apply Int.le_of_not_gt
      intro hc
      exact no ⟨k+j,cap,hc,sized_fold hm (by omega) (by omega) (gp _) (qp _) d hc g2 cap⟩
    have := gp (k+j+1+1)
    have := sh (k+j+1)
    exact gain (by omega) (by omega) (gp _) (gp _) (sh _) (sm _) (by omega)
      d away g1 g2 g3
  have ds (j : Nat) (hj : j ≤ L) :
      (m+4*(j:Int))*S (k+j) ≤ G (k+j)*G (k+j) := by
    induction j with
    | zero =>
      have := Int.mul_le_mul_of_nonneg_left (sm k) (show 0 ≤ m by omega)
      simp only [Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero]
      grind only
    | succ j ih =>
      rw [← Nat.add_assoc k j 1,show m+4*((j+1:Nat):Int) = m+4*(j:Int)+4 by omega]
      exact (stepD j (by omega) (ih (by omega))).2
  have := (stepD L (Nat.le_refl _) (ds L (Nat.le_refl _))).1
  have := sh (k+L)
  have := sm (k+L)
  omega
theorem fold_deadline {n x y : Nat} (hn : 1000 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n)
    (never : ∀ i, orbit n x i ≠ orbit n y i) :
    let m := (n:Int)+1
    ∃ i : Nat, let t := m+i
               let a : Int := orbit n x i
               let b : Int := orbit n y i
               let g : Int := (a-b).natAbs
               t ≤ 3600000000*m*m*m ∧
               3*((t-(a+b)).natAbs:Int) < 2*g ∧ t*t ≤ 60000*g*g*g := by
  obtain ⟨ax,rx⟩ := paths (by omega) hx hxn
  obtain ⟨ay,ry⟩ := paths (by omega) hy hyn
  dsimp only at rx ry
  let m := (n:Int)+1
  let X : Nat → Int := fun i => orbit n x i
  let Y : Nat → Int := fun i => orbit n y i
  let G : Nat → Int := fun i => (X i-Y i).natAbs
  let Q : Nat → Int := fun i => (m+i-(X i+Y i)).natAbs
  let S : Nat → Int := fun i => X (i+1)+Y (i+1)
  have hm : 1000 ≤ m := by unfold m; omega
  have gp (i : Nat) : 1 ≤ G i := by
    have := never i
    unfold G X Y
    omega
  have qp (i : Nat) : 0 ≤ Q i := Int.natCast_nonneg _
  have sh (i : Nat) : G (i+1) ≤ S i := by
    have := (rx i).1
    have := (ry i).1
    unfold G S X Y
    omega
  have sm (i : Nat) : S i ≤ 2*(m+i) := by
    have a : X (i+1) ≤ m+i := (rx i).2.1
    have b : Y (i+1) ≤ m+i := (ry i).2.1
    unfold S
    omega
  obtain ⟨k,b,e⟩ := deadline (X := X) (Y := Y) (m := m) (K := 2*m)
    (by omega) (by omega) (fun i => Int.ofNat_le.mpr (valid (by omega) hx hxn (i+1)).1)
    ax ay rx ry (fun i h => never i (by unfold X Y at h; omega))
  have exc : 2*m*(m+k) < G k*G k := by
    unfold G
    rw [← Int.natCast_mul,Int.natAbs_mul_self]
    exact e
  apply transfer hm gp qp sh sm _ b exc
  intro i
  obtain ⟨ha,_,l,u⟩ := rx i
  obtain ⟨hb,_,v,w⟩ := ry i
  obtain ⟨hc,_,cl,_⟩ := rx (i+1)
  obtain ⟨he,_,el,_⟩ := ry (i+1)
  rw [show (n:Int)+1+((i+1:Nat):Int) = (n:Int)+1+(i:Int)+1 by omega] at cl el
  exact pair_bounds (by omega) ha hb hc he l u v w cl el
    (abs_gap _ _) (abs_gap _ _) (by unfold Q m X Y; omega) (gp _)
/-- The same conclusion holds in a prescribed window arbitrarily far
along two orbits, including orbits with a small starting index. -/
theorem recurring {n x y : Nat} (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n)
    (never : ∀ i, orbit n x i ≠ orbit n y i) (r : Nat) (hr : 1000 ≤ n+r) :
    ∃ i ≥ r,
      let m := (n:Int)+1+r
      let t := (n:Int)+1+i
      let a : Int := orbit n x i
      let b : Int := orbit n y i
      let g : Int := (a-b).natAbs
      t ≤ 3600000000*m*m*m ∧
        3*((t-(a+b)).natAbs:Int) < 2*g ∧ t*t ≤ 60000*g*g*g := by
  obtain ⟨a,b⟩ := valid hn hx hxn r
  obtain ⟨c,d⟩ := valid hn hy hyn r
  have tail : ∀ j, orbit (n+r) (orbit n x r) j ≠ orbit (n+r) (orbit n y r) j := by
    intro j
    rw [restart,restart]
    exact never _
  obtain ⟨j,hj⟩ := fold_deadline hr a b c d tail
  refine ⟨r+j,by omega,?_⟩
  dsimp only at hj ⊢
  rw [restart,restart,show ((n+r:Nat):Int)+1 = (n:Int)+1+r by omega] at hj
  rw [show (n:Int)+1+((r+j:Nat):Int) = (n:Int)+1+r+j by omega]
  exact hj

/-- A binary left/right itinerary, up to any finite prefix, determines
the entire tail up to eventual equality. The cut is at the current index
divided by two, as in the logistic map comment on OEIS. -/
theorem itinerary {n x y : Nat} (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) :
    (∃ T : Nat, ∀ i ≥ T, 2*orbit n x i ≤ n+i ↔ 2*orbit n y i ≤ n+i) ↔
    ∃ i, orbit n x i = orbit n y i := by
  constructor
  · rintro ⟨T,hT⟩
    by_contra! h
    obtain ⟨i,hi,_,bal,_⟩ := recurring hn hx hxn hy hyn h (T+1000) (by omega)
    have := hT i (by omega)
    omega
  · rintro ⟨i,hi⟩
    refine ⟨i,fun j hj => ?_⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← restart,← restart,hi]

/-- Eventually all sufficiently balanced crossings have sub-threshold
gap (less than one tenth of the denominator). -/
def H1 : Prop :=
  ∀ n x y : Nat, 1 ≤ n → 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
    ∃ T : Nat, ∀ i ≥ T,
      let t := (n:Int)+1+i
      let a : Int := orbit n x i
      let b : Int := orbit n y i
      let g : Int := (a-b).natAbs
      3*((t-(a+b)).natAbs:Int) < 2*g → 10*g < t

/-- Arbitrarily late intervals without a balanced crossing in the
intermediate range. No constraint on larger or smaller crossings. -/
def H2 : Prop :=
  ∀ n x y : Nat, 1 ≤ n → 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
    ∀ T : Nat, ∃ r ≥ T, ∀ i ≥ r,
      let m := (n:Int)+1+r
      let t := (n:Int)+1+i
      let a : Int := orbit n x i
      let b : Int := orbit n y i
      let g : Int := (a-b).natAbs
      t ≤ 3600000000*m*m*m → 3*((t-(a+b)).natAbs:Int) < 2*g →
        10*g < t → 60000*g*g*g < t*t

theorem meet (hl : H1) (hi : H2) {n x y : Nat} (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y) (hyn : y ≤ n) :
    ∃ i, orbit n x i = orbit n y i := by
  by_contra! never
  obtain ⟨T,ht⟩ := hl n x y hn hx hxn hy hyn
  obtain ⟨r,hr,window⟩ := hi n x y hn hx hxn hy hyn (T+1000)
  obtain ⟨i,hs,cap,bal,sz⟩ := recurring hn hx hxn hy hyn never r (by omega)
  exact Int.not_lt_of_ge sz (window i hs cap bal (ht i (by omega) bal))

theorem necessary
    (h : ∀ n x : Nat, 1 ≤ n → 1 ≤ x → x ≤ n →
      ∃ j : Nat, orbit n x j = orbit 1 1 (n - 1 + j)) : H1 ∧ H2 := by
  have all (n x y : Nat) (hn : 1 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n)
      (hy : 1 ≤ y) (hyn : y ≤ n) :
      ∃ T : Nat, ∀ i ≥ T, orbit n x i = orbit n y i := by
    have tail (z : Nat) (hz : 1 ≤ z) (hzn : z ≤ n) :
        ∃ k : Nat, ∀ i ≥ k, orbit n z i = orbit 1 1 (n-1+i) := by
      obtain ⟨k,hk⟩ := h n z hn hz hzn
      refine ⟨k,fun i hi => ?_⟩
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [← Nat.add_assoc (n-1) k r,← restart,← restart,hk]
      rw [show n+k = 1+(n-1+k) by omega]
    obtain ⟨a,ha⟩ := tail x hx hxn
    obtain ⟨b,hb⟩ := tail y hy hyn
    exact ⟨a+b,fun i hi => (ha i (by omega)).trans (hb i (by omega)).symm⟩
  constructor
  · intro n x y hn hx hxn hy hyn
    obtain ⟨T,ht⟩ := all n x y hn hx hxn hy hyn
    refine ⟨T,fun i hi => ?_⟩
    dsimp only
    rw [ht i hi]
    omega
  · intro n x y hn hx hxn hy hyn T
    obtain ⟨s,hs⟩ := all n x y hn hx hxn hy hyn
    refine ⟨T+s,by omega,fun i hi => ?_⟩
    dsimp only
    rw [hs i (by omega)]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a140357.main := by
  intro a b n x hn hx hxn
  obtain ⟨u,v⟩ := valid (n := 1) (x := 1) (by decide) (by decide) (by decide) (n-1)
  obtain ⟨i,hi⟩ := meet a b hn hx hxn u (by omega)
  refine ⟨i,?_⟩
  rw [← restart,show 1+(n-1) = n by omega]
  exact hi

end OMA.R_oeis_a140357_R3
