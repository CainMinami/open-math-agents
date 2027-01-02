import OMAReductions.R_oeis_a084829_R1_H2_R1_H2_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Step oeis-a084829.R1.H2.R1.H2.R1.H2, hypothesis H2 of reduction oeis-a084829.R1.H2.R1.H2.R1
-- Credit: @flash631
-- Source: https://oeis.org/A084829
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0a5184277e0fd4997cf4fc2e80b32dc06ad70751/reductions/oeis-a084829.R1.H2.R1.H2.R1.lean

/-!
# The one-triangle estimate

Write x, y, z for the squared chord lengths, r for the positive
square root in the question and s for arctan (r / (8-x-y-z)).
The angle opposite the first chord is s + π/2 + arctan ((x-y-z)/r).
The three angles add to π + 2s. This cancels π from the estimate.

Sort the chords. If the smallest is at least d, ordinary vertices
give a lower bound at every corner. Otherwise, a short side must
meet a pole. For each possible pole there are two cases, according
as one or two sides are short. Both placements of the pole are
tested when just the first side is short.

The five certificates split closed boxes along one coordinate at
a time. One unit on the integer grid represents 10⁻⁸. A leaf gives
bounds on r and on the effective pole radius. The verifier checks
these witnesses by multiplication. It bounds arctan by polynomials
with rational coefficients and rounds each correction outwards.
The kernel checks every block, including the one excluded box.
-/

namespace Cap

def S : Nat := 100000000

def low3 (a b : Nat) := (3*a*b^2 - a^3)*S / (3*b^3)

def high5 (a b : Nat) := (15*a*b^4 + 3*a^5 - 5*a^3*b^2)*S / (15*b^5) + 1

def low7 (a b : Nat) := (105*a*b^6 + 21*a^5*b^2 - (35*a^3*b^4 + 15*a^7))*S / (105*b^7)

def tilt (n : Nat) :=
  if 5*n ≤ 2*S then 157079600 - high5 n S
  else 78539800 + low7 (S-n) (S+n) - high5 (n-S) (S+n)

def amount (h p n : Nat) := h + low3 p S + tilt n

def fee (l z : Nat) := min (2000*S^2) (min (8500*S*(l-S))
    (450*S*z + 2050*z^2 + 55*S*(10*z - 23*(106930000-l))))

structure Cell where
  a : Nat
  b : Nat
  c : Nat
  A : Nat
  B : Nat
  C : Nat

def plusQ (x y z : Nat) := 2*S^2*(x*y+x*z+y*z)

def minusQ (x y z : Nat) := S^2*(x^2+y^2+z^2)+x*y*z

def bottom (e : Cell) (r : Nat) : Bool :=
  decide (10000*r*S^2 ≤ 10202*e.a*e.b*e.c) ||
  (decide (r^2*S^4 + minusQ (e.a^2) (e.b^2) (e.c^2) ≤ plusQ (e.a^2) (e.b^2) (e.c^2)) &&
   decide (r^2*S^4 + minusQ (e.a^2) (e.b^2) (e.C^2) ≤ plusQ (e.a^2) (e.b^2) (e.C^2)))

def top (e : Cell) (r : Nat) : Bool :=
  decide (e.A^2+e.B^2 ≤ e.c^2) &&
  decide (plusQ (e.A^2) (e.B^2) (e.c^2) ≤ r^2*S^4 + minusQ (e.A^2) (e.B^2) (e.c^2))

def cut (e : Cell) (j : Nat) (right : Bool) : Cell :=
  if j = 0 then
    let m := (e.a + e.A)/2
    if right then ⟨m,max m e.b,max m e.c,e.A,e.B,e.C⟩
    else ⟨e.a,e.b,e.c,m,e.B,e.C⟩
  else if j = 1 then
    let m := (e.b + e.B)/2
    if right then ⟨e.a,m,max m e.c,e.A,e.B,e.C⟩
    else ⟨e.a,e.b,e.c,min e.A m,m,e.C⟩
  else
    let m := (e.c + e.C)/2
    if right then ⟨e.a,e.b,m,e.A,e.B,e.C⟩
    else ⟨e.a,e.b,e.c,min e.A m,min e.B m,m⟩

def weak (m : Nat) : Bool := m == 1 || m == 3

def initial (m : Nat) : Cell :=
  let z := if weak m then 63282000 else 69927000
  if m = 0 then ⟨75609600,75609600,75609600,140000000,140000000,140000000⟩
  else if m ≤ 2 then ⟨z,75609600,75609600,75609700,140000000,140000000⟩
  else ⟨z,z,75609600,75609700,75609700,140000000⟩

end Cap

namespace Cap

noncomputable def val (n : ℕ) : ℝ := (n:ℝ)/100000000

structure Within (e : Cell) (a b c : ℝ) : Prop where
  la : val e.a ≤ a
  lb : val e.b ≤ b
  lc : val e.c ≤ c
  ua : a ≤ val e.A
  ub : b ≤ val e.B
  uc : c ≤ val e.C
  ab : a ≤ b
  bc : b ≤ c
  pos : 0 < val e.a
  lowAB : val e.a ≤ val e.b
  lowBC : val e.b ≤ val e.c
  highAB : val e.A ≤ val e.B
  highBC : val e.B ≤ val e.C
  cap : val e.C ≤ 14/10

end Cap

namespace Cap

def poleTest (m A M : Nat) : Bool :=
  let limit := if weak m then 37804900 else 41601100
  decide (m = 0) ||
  (decide (M ≤ limit) &&
    (decide (M = limit) ||
      decide ((181416^2-137168^2)*S^3 + 181416^2*(M*A^2+S*M^2) ≤ 2*S^2*M*181416^2)))

def weight (m M : Nat) : Nat :=
  if m = 0 then 0 else (if weak m then 813900000 else 393000000) + 83*37804800 - 83*M

structure Part where
  ang : Nat
  pos : Nat
  neg : Nat

def part (l L p n h : Nat) : Part := ⟨amount h p n,fee l p,fee L n⟩

def cost (t : Nat) := 114106800 - t

def pays (m M h : Nat) (u v w : Part) (atB : Bool) : Bool :=
  let f := cost u.ang + (if weak m && atB then 0 else cost v.ang) +
    (if weak m && !atB then 0 else cost w.ang)
  let price := (if weak m then 1021*10000*S*5516000 else 0) + 1000000*S*f
  let reward := 1021*100*weight m M*(if atB then v.ang else w.ang)
  decide (1021*(10000*S*28157000+u.neg+v.neg+w.neg)+price ≤
    1021*(20000*S*h+u.pos+v.pos+w.pos)+reward)

def passed (m : Nat) (e : Cell) (lo hi M : Nat) : Bool :=
  let h := low7 (lo*S) (8*S^2 - e.a^2 - e.b^2 - e.c^2)
  let u := part e.a e.A 0 ((e.B^2+e.C^2-e.a^2)/lo+1) h
  let v := part e.b e.B 0 ((e.A^2+e.C^2-e.b^2)/lo+1) h
  let w := part e.c e.C ((e.c^2-(e.A^2+e.B^2))/hi) ((e.A^2+e.B^2-e.c^2)/lo+1) h
  pays m M h u v w false &&
    (if m = 1 ∨ m = 2 then pays m M h u v w true else true)

def valid (m : Nat) (e : Cell) (lo hi M : Nat) : Bool :=
  if lo = 0 then top e hi && decide (10000*hi*S^2 < 10202*e.a*e.b*e.c)
  else decide (0 < hi) && bottom e lo &&
    (decide (e.c^2 ≤ e.A^2+e.B^2) || top e hi) &&
    poleTest m e.A M && passed m e lo hi M

/-- The low two bits specify a coordinate to split or a leaf.
Each leaf has three 29-bit integers. A zero return signals rejection. -/
def readTree (m : Nat) : Nat → Cell → Nat → Nat
  | 0, _, _ => 0
  | n+1, e, t =>
    if t = 0 then 0
    else if t % 4 = 3 then
      if valid m e (t/4%2^29) (t/2^31%2^29) (t/2^60%2^29) then t/2^89 else 0
    else
      let j := t%4
      let r := readTree m n (cut e j false) (t/4)
      readTree m n (cut e j true) r

inductive Covered (m : Nat) : Cell → Prop where
  | checked (n : Nat) (e : Cell) (t : Nat) (ok : readTree m n e t = 1) : Covered m e
  | branch (e : Cell) (j : Nat) (l : Covered m (cut e j false))
      (r : Covered m (cut e j true)) : Covered m e

structure Block (m : Nat) (e : Cell) where
  depth : Nat
  bits : Nat
  checked : readTree m depth e bits = 1

theorem Block.cover {m : Nat} {e : Cell} (x : Block m e) : Covered m e :=
  .checked x.depth e x.bits x.checked

end Cap

namespace Cap

noncomputable def Q (x y z : ℝ) := 4*y*z - (y+z-x)^2 - x*y*z

noncomputable def theta (x y z : ℝ) :=
  Real.arccos ((y+z-x-y*z/2) /
    (2*Real.sqrt (y*(1-y/4))*Real.sqrt (z*(1-z/4))))

noncomputable def small (x y z r : ℝ) := Real.arctan (r/(8-x-y-z))

noncomputable def ratio (x y z r : ℝ) := (x-y-z)/r

def circleArg (r m t : ℝ) : Prop :=
  0 < t ∧ t < Real.pi ∧ r * Real.cos t = m * Real.sin t

lemma circle_arg_unique {r m p q : ℝ} (hr : 0 < r)
    (hp : circleArg r m p) (hq : circleArg r m q) : p = q := by
  obtain ⟨hp0, hpp, hp⟩ := hp
  obtain ⟨hq0, hqp, hq⟩ := hq
  have hs : r * Real.sin (p-q) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin p * hq - Real.sin q * hp
  have hzero := (mul_eq_zero.mp hs).resolve_left hr.ne'
  exact sub_eq_zero.mp ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hzero)

lemma circle_arg_add {r m n v p q : ℝ} (hr : 0 < r)
    (hp : circleArg r m p) (hq : circleArg r n q) (hmn : 0 < m+n)
    (hprod : m*n-r^2 = (m+n)*v) : circleArg r v (p+q) := by
  obtain ⟨hp0, hpp, hp⟩ := hp
  obtain ⟨hq0, hqp, hq⟩ := hq
  have hs : r * Real.sin (p+q) = (m+n) * Real.sin p * Real.sin q := by
    rw [Real.sin_add]
    linear_combination Real.sin q * hp + Real.sin p * hq
  have hsin : 0 < Real.sin (p+q) := by
    have hpos := mul_pos (mul_pos hmn (Real.sin_pos_of_pos_of_lt_pi hp0 hpp))
      (Real.sin_pos_of_pos_of_lt_pi hq0 hqp)
    rw [← hs, ← mul_zero r] at hpos
    exact lt_of_mul_lt_mul_left hpos hr.le
  have hupper : p+q < Real.pi := by
    by_contra! h
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi (x := p+q-Real.pi) (by linarith) (by linarith)
    have ha := Real.sin_add_pi (p+q-Real.pi)
    rw [sub_add_cancel] at ha
    linarith only [hn, ha, hsin]
  have hc : r^2 * Real.cos (p+q) = (m*n-r^2) * Real.sin p * Real.sin q := by
    rw [Real.cos_add]
    calc
      _ = (r * Real.cos p) * (r * Real.cos q) - r^2 * Real.sin p * Real.sin q := by ring
      _ = _ := by rw [hp, hq]; ring
  rw [hprod] at hc
  refine ⟨by linarith, hupper, mul_left_cancel₀ hr.ne' ?_⟩
  linear_combination hc - v * hs

lemma circle_arg_complement {r m p : ℝ} (hp : circleArg r m p) :
    circleArg r (-m) (Real.pi-p) := by
  obtain ⟨hp0, hpp, hp⟩ := hp
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Real.cos_pi_sub, Real.sin_pi_sub]
  linear_combination -hp

lemma circle_arg_arccos {r m d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hd2 : d^2 = m^2+r^2) : circleArg r m (Real.arccos (m/d)) := by
  have hmsq : m^2 < d^2 := by nlinarith only [hd2, sq_pos_of_pos hr]
  have hmabs := (sq_lt_sq₀ (abs_nonneg m) hd.le).1 (by simpa only [sq_abs] using hmsq)
  have hm := abs_lt.mp hmabs
  have hlo : -1 < m/d := (lt_div_iff₀ hd).2 (by simpa using hm.1)
  have hhi : m/d < 1 := (div_lt_iff₀ hd).2 (by simpa using hm.2)
  have hs : Real.sin (Real.arccos (m/d)) = r/d := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (div_nonneg hr.le hd.le)]
    congr 1
    field_simp [hd.ne']
    linarith only [hd2]
  refine ⟨Real.arccos_pos.mpr hhi, Real.arccos_lt_pi.mpr hlo, ?_⟩
  rw [Real.cos_arccos hlo.le hhi.le, hs]
  ring

lemma circle_arg_theta (x y z r : ℝ) (hy : 0 < y) (hz : 0 < z)
    (hy' : y < 2) (hz' : z < 2) (hr : 0 < r) (he : r^2 = Q x y z) :
    circleArg r (y+z-x-y*z/2) (theta x y z) := by
  have hypos : 0 < y * (1-y/4) := mul_pos hy (by linarith)
  have hzpos : 0 < z * (1-z/4) := mul_pos hz (by linarith)
  let d : ℝ := 2*Real.sqrt (y*(1-y/4))*Real.sqrt (z*(1-z/4))
  have hd : 0 < d := by dsimp only [d]; positivity
  change circleArg r (y+z-x-y*z/2) (Real.arccos ((y+z-x-y*z/2)/d))
  apply circle_arg_arccos hr hd
  dsimp only [d]
  rw [mul_pow, mul_pow, Real.sq_sqrt hypos.le, Real.sq_sqrt hzpos.le, he, Q]
  ring

lemma circle_arctan_relation (t : ℝ) :
    Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
  have h := Real.tan_arctan t
  rw [Real.tan_eq_sin_div_cos] at h
  exact (div_eq_iff (Real.cos_arctan_pos t).ne').mp h

lemma circle_arg_small {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    circleArg r b (Real.arctan (r/b)) := by
  refine ⟨Real.arctan_pos.mpr (div_pos hr hb), ?_, ?_⟩
  · exact (Real.arctan_lt_pi_div_two _).trans (half_lt_self Real.pi_pos)
  · rw [circle_arctan_relation]
    field_simp [hb.ne']

lemma circle_arg_corner (x y z r : ℝ) (hr : 0 < r) :
    circleArg r (y+z-x) (Real.pi/2 + Real.arctan (ratio x y z r)) := by
  have hlow := Real.neg_pi_div_two_lt_arctan (ratio x y z r)
  have hhigh := Real.arctan_lt_pi_div_two (ratio x y z r)
  refine ⟨by linarith only [hlow], by linarith only [hhigh], ?_⟩
  rw [add_comm (Real.pi/2), Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
    circle_arctan_relation]
  unfold ratio
  field_simp [hr.ne']
  ring

lemma angle_change (x y z r : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x < 2) (hy' : y < 2) (hz' : z < 2)
    (hr : 0 < r) (he : r^2 = Q x y z) :
    theta x y z = small x y z r + Real.pi/2 + Real.arctan (ratio x y z r) := by
  have hb : x < 8-x-y-z := by linarith only [hx', hy', hz']
  have hs : circleArg r (8-x-y-z) (small x y z r) := circle_arg_small hr (hx.trans hb)
  have hc := circle_arg_corner x y z r hr
  have hprod : (8-x-y-z)*(y+z-x)-r^2 = (8-x-y-z+(y+z-x))*(y+z-x-y*z/2) := by
    rw [he, Q]
    ring
  have hsum := circle_arg_add hr hs hc (by linarith) hprod
  rw [add_assoc]
  exact circle_arg_unique hr (circle_arg_theta x y z r hy hz hy' hz' hr he) hsum

lemma excess (x y z r : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x < 2) (hy' : y < 2) (hz' : z < 2)
    (hr : 0 < r) (he : r^2 = Q x y z) :
    theta x y z + theta y z x + theta z x y = Real.pi + 2 * small x y z r := by
  have heY : r^2 = Q y z x := by rw [he]; unfold Q; ring
  have heZ : r^2 = Q z x y := by rw [he]; unfold Q; ring
  have hY := angle_change y z x r hy hz hx hy' hz' hx' hr heY
  have hZ := angle_change z x y r hz hx hy hz' hx' hy' hr heZ
  have hsmallY : small y z x r = small x y z r := by
    unfold small
    rw [show 8-y-z-x = 8-x-y-z by ring]
  have hsmallZ : small z x y r = small x y z r := by
    unfold small
    rw [show 8-z-x-y = 8-x-y-z by ring]
  have hprod : (z+x-y)*(x+y-z)-r^2 = (z+x-y+(x+y-z)) * -(y+z-x-y*z/2) := by
    rw [he, Q]
    ring
  have hsum := circle_arg_add hr (circle_arg_corner y z x r hr) (circle_arg_corner z x y r hr)
    (by linarith) hprod
  have hcompl := circle_arg_complement (circle_arg_theta x y z r hy hz hy' hz' hr he)
  have hrel := circle_arg_unique hr hcompl hsum
  rw [hY, hZ, hsmallY, hsmallZ]
  linarith only [hrel]

end Cap

namespace Cap

noncomputable def area (x y z : ℝ) := 4*x*y - (x+y-z)^2 - x*y*z

lemma area_mono_first (x X y z : ℝ) (hx : x ≤ X)
    (hX : X ≤ y) (hy : y ≤ 2) (hz : 0 ≤ z) : area x y z ≤ area X y z := by
  apply sub_nonneg.mp
  calc
    0 ≤ (X - x) * ((y - X) + (y - x) + z * (2 - y)) :=
      mul_nonneg (sub_nonneg.mpr hx)
        (add_nonneg (add_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr (hx.trans hX)))
          (mul_nonneg hz (sub_nonneg.mpr hy)))
    _ = area X y z - area x y z := by unfold area; ring

lemma area_mono_second (x y Y z : ℝ) (hx : 0 ≤ x)
    (hy : y ≤ Y) (hY : Y ≤ z) (hz : z ≤ 2) : area x y z ≤ area x Y z := by
  apply sub_nonneg.mp
  calc
    0 ≤ (Y - y) * (x * (2 - z) + (z - Y) + (z - y)) :=
      mul_nonneg (sub_nonneg.mpr hy)
        (add_nonneg (add_nonneg (mul_nonneg hx (sub_nonneg.mpr hz)) (sub_nonneg.mpr hY))
          (sub_nonneg.mpr (hy.trans hY)))
    _ = area x Y z - area x y z := by unfold area; ring

lemma area_mono_equal (x z Y : ℝ) (hx : 0 ≤ x)
    (hz : z ≤ Y) (hY : Y ≤ 2) : area x z z ≤ area x Y Y := by
  apply sub_nonneg.mp
  calc
    0 ≤ x * (Y - z) * (4 - Y - z) :=
      mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hz)) (by linarith only [hz, hY])
    _ = area x Y Y - area x z z := by unfold area; ring

lemma area_third_diff (x y u v : ℝ) :
    area x y v - area x y u = (v - u) * (2 * (x + y) - x*y - u - v) := by
  unfold area
  ring

lemma area_endpoint_lower (x y z Z t : ℝ) (hz : z ≤ Z) (ht : Z ≤ t) :
    min (area x y z) (area x y t) ≤ area x y Z := by
  by_cases hs : z + Z ≤ 2 * (x + y) - x*y
  · refine (min_le_left _ _).trans ?_
    apply sub_nonneg.mp
    rw [area_third_diff]
    exact mul_nonneg (sub_nonneg.mpr hz) (by linarith only [hs])
  · refine (min_le_right _ _).trans ?_
    apply sub_nonneg.mp
    rw [area_third_diff]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
      (by linarith only [hz.trans ht, not_le.mp hs])

lemma area_clipped_upper (x y s t Z : ℝ) (hs : t ≤ s) (hZ : s ≤ Z) :
    area x y s ≤ area x y (min Z (max t (x+y-x*y/2))) := by
  let k := x+y-x*y/2
  change area x y s ≤ area x y (min Z (max t k))
  by_cases hkt : k ≤ t
  · rw [max_eq_left hkt, min_eq_right (hs.trans hZ)]
    apply sub_nonneg.mp
    rw [area_third_diff]
    dsimp only [k] at hkt
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs) (by linarith only [hs, hkt])
  · rw [max_eq_right (le_of_not_ge hkt)]
    by_cases hZk : Z ≤ k
    · rw [min_eq_left hZk]
      apply sub_nonneg.mp
      rw [area_third_diff]
      dsimp only [k] at hZk
      exact mul_nonneg (sub_nonneg.mpr hZ) (by linarith only [hZ, hZk])
    · rw [min_eq_right (le_of_not_ge hZk)]
      apply sub_nonneg.mp
      rw [area_third_diff, show 2 * (x + y) - x*y - s - k = k - s by dsimp only [k]; ring]
      exact mul_self_nonneg _

lemma area_lower (x y z X Y Z t : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ha : x ≤ X) (hb : y ≤ Y) (hc : z ≤ Z) (hd : Z ≤ t)
    (hXY : X ≤ Y) (hYZ : Y ≤ Z) (ht : t < 2) :
    min (area x y z) (area x y t) ≤ area X Y Z := by
  have hZ2 := hd.trans ht.le
  have hZ0 := hx.le.trans (hxy.trans (hyz.trans hc))
  calc
    _ ≤ area x y Z := area_endpoint_lower x y z Z t hc hd
    _ ≤ area x Y Z := area_mono_second x y Y Z hx.le hb hYZ hZ2
    _ ≤ area X Y Z := area_mono_first x X Y Z ha hXY (hYZ.trans hZ2) hZ0

lemma area_upper (x y z X Y Z t : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ha : x ≤ X) (hb : y ≤ Y) (hc : z ≤ Z) (hd : t ≤ z)
    (hXY : X ≤ Y) (hYZ : Y ≤ Z) (hZ : Z < 2) :
    area x y z ≤ area X Y (min Z (max t (X+Y-X*Y/2))) := by
  let B := max Y z
  have zB : z ≤ B := le_max_right _ _
  have BZ : B ≤ Z := max_le hYZ hc
  have hB0 := hx.le.trans (hxy.trans (hyz.trans zB))
  have moveSecond : area x y z ≤ area x Y B := by
    by_cases h : Y ≤ z
    · rw [show B = z from max_eq_right h]
      exact area_mono_second x y Y z hx.le hb h (hc.trans hZ.le)
    · have h' : z ≤ Y := le_of_not_ge h
      rw [show B = Y from max_eq_left h']
      exact (area_mono_second x y z z hx.le hyz le_rfl (hc.trans hZ.le)).trans
        (area_mono_equal x z Y hx.le h' (hYZ.trans hZ.le))
  calc
    _ ≤ area x Y B := moveSecond
    _ ≤ area X Y B := area_mono_first x X Y B ha hXY (hYZ.trans hZ.le) hB0
    _ ≤ _ := area_clipped_upper X Y B t Z (hd.trans zB) BZ

end Cap

namespace Cap

lemma atan_lower3 (t : ℝ) (ht : 0 ≤ t) : t - t^3/3 ≤ Real.arctan t := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.arctan y - (y - y^3/3))
      (x^4 / (1 + x^2)) x := by
    have hden : 1 + x^2 ≠ 0 := by positivity
    convert (Real.hasDerivAt_arctan x).fun_sub
      ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 3)) using 1 <;> try rfl
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hden]
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (by intro x; exact div_nonneg (by positivity) (by positivity))
  exact sub_nonneg.mp (by simpa using hm ht)

lemma atan_upper5 (t : ℝ) (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t^3/3 + t^5/5 := by
  have hd (x : ℝ) : HasDerivAt (fun y => y - y^3/3 + y^5/5 - Real.arctan y)
      (x^6 / (1 + x^2)) x := by
    have hden : 1 + x^2 ≠ 0 := by positivity
    convert (((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 3)).fun_add
      ((hasDerivAt_pow 5 x).div_const 5)).fun_sub (Real.hasDerivAt_arctan x) using 1 <;> try rfl
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hden]
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (by intro x; exact div_nonneg (by positivity) (by positivity))
  exact sub_nonneg.mp (by simpa using hm ht)

lemma atan_lower7 (t : ℝ) (ht : 0 ≤ t) :
    t - t^3/3 + t^5/5 - t^7/7 ≤ Real.arctan t := by
  have hd (x : ℝ) : HasDerivAt (fun y => Real.arctan y - (y - y^3/3 + y^5/5 - y^7/7))
      (x^8 / (1 + x^2)) x := by
    have hden : 1 + x^2 ≠ 0 := by positivity
    convert (Real.hasDerivAt_arctan x).fun_sub
      ((((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 3)).fun_add
        ((hasDerivAt_pow 5 x).div_const 5)).fun_sub ((hasDerivAt_pow 7 x).div_const 7)) using 1 <;> try rfl
    norm_num only [Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hden]
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (by intro x; exact div_nonneg (by positivity) (by positivity))
  exact sub_nonneg.mp (by simpa using hm ht)

lemma atan_shift (g : ℝ) (hg : g < 0) :
    Real.pi/2 + Real.arctan g = Real.pi/4 + Real.arctan ((1+g)/(1-g)) := by
  have h := Real.arctan_add (x := 1) (y := g) (by simpa using hg.trans zero_lt_one)
  rw [Real.arctan_one, one_mul] at h
  linarith only [h]

lemma atan_lower5_neg (t : ℝ) (ht : t ≤ 0) :
    t - t^3/3 + t^5/5 ≤ Real.arctan t := by
  have h := atan_upper5 (-t) (neg_nonneg.mpr ht)
  rw [Real.arctan_neg] at h
  linarith only [h]

end Cap

namespace Cap

noncomputable def d : ℝ := 137168/181416

noncomputable def root (a b c : ℝ) := Real.sqrt (Q (a^2) (b^2) (c^2))

noncomputable def angle (a b c : ℝ) := theta (a^2) (b^2) (c^2)

noncomputable def gain (l g : ℝ) :=
  let z := max g 0
  min (1/5) (min (85/100 * max (l-1) 0)
    (45/1000*z + 205/1000*z^2 + 55/1000 * max (z - 23/10 * max (10693/10000-l) 0) 0))

def edge (u : ℝ) (j k : ℕ) (l : ℝ) :=
  (j = 0 ∨ k = 0) ∧
  (d ≤ l ∨ (j+k = 1 ∧ u*(2-l^2-u) ≤ 1-d^2) ∨
    (j+k = 2 ∧ (d-u)*(2-l^2-(d-u)) ≤ 1-d^2))

noncomputable def bonus (u : ℝ) (m : ℕ) :=
  if m = 1 then 3750/100000 + 83/100 * (d/2-u)
  else if m = 2 then 3930/100000 + 83/100 * (u-d/2)
  else (0:ℝ)

noncomputable def adjust (u : ℝ) (m : ℕ) (t : ℝ) :=
  t + bonus u m * t +
    (if m = 1 then 4389/100000 * t
     else 5516/100000 - max (1141068/1000000 - t) 0 / (1021/100))

noncomputable def score (u : ℝ) (m : ℕ) (a b c : ℝ) :=
  let g := (a^2 - b^2 - c^2) / root a b c
  adjust u m (angle a b c) + (gain a g - gain a (-g))

def Good (u : ℝ) (i j k : ℕ) (a b c : ℝ) :=
  Real.pi + 28157/100000 + 3 * (5516/100000) ≤
    score u i a b c + score u j b c a + score u k c a b

def Claim (u : ℝ) (i j k : ℕ) (a b c : ℝ) :=
  i ≤ 2 → j ≤ 2 → k ≤ 2 →
  (0 < a ∧ a ≤ 14/10) → (0 < b ∧ b ≤ 14/10) → (0 < c ∧ c ≤ 14/10) →
  edge u j k a → edge u k i b → edge u i j c →
  10202/10000 * a * b * c ≤ root a b c → Good u i j k a b c

noncomputable def deficit (t : ℝ) := max (1141068/1000000 - t) 0 / (1021/100)

noncomputable def rate (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then 0 else (if weak m then 8139/100000 else 3930/100000) + 83/100 * (d/2-t)

noncomputable def delta (l x y z r : ℝ) :=
  gain l (ratio x y z r) - gain l (-ratio x y z r)

def Fair (m : ℕ) (atB : Bool) (a b c r t : ℝ) :=
  let x := a^2
  let y := b^2
  let z := c^2
  let v := theta y z x
  let w := theta z x y
  28157/100000 + (if weak m then 5516/100000 else 0) +
      deficit (theta x y z) + (if weak m && atB then 0 else deficit v) +
      (if weak m && !atB then 0 else deficit w) ≤
    2 * small x y z r + delta a x y z r + delta b y z x r + delta c z x y r +
      rate m t * (if atB then v else w)

def Mark (m : ℕ) (atB : Bool) (a t : ℝ) :=
  (atB = true → m = 1 ∨ m = 2) ∧
  (m ≠ 0 → (if weak m then 61697/181416 ≤ t ∧ t ≤ d/2
            else d/2 ≤ t ∧ t ≤ d-61697/181416) ∧ t*(2-a^2-t) ≤ 1-d^2)

end Cap

namespace Cap

lemma label_cycle (a b c : ℝ) : root a b c = root b c a := by
  unfold root Q
  congr 1
  ring

lemma lbl_root_swap (a b c : ℝ) : root a b c = root a c b := by
  unfold root Q
  congr 1
  ring

lemma lbl_angle_swap (a b c : ℝ) : angle a b c = angle a c b := by
  unfold angle theta
  congr 1
  congr 1 <;> ring

lemma lbl_score_swap (u : ℝ) (i : ℕ) (a b c : ℝ) :
    score u i a b c = score u i a c b := by
  unfold score
  rw [lbl_angle_swap a b c, lbl_root_swap a b c, show a^2-b^2-c^2 = a^2-c^2-b^2 by ring]

lemma lbl_edge_swap (u : ℝ) (j k : ℕ) (a : ℝ) : edge u j k a ↔ edge u k j a := by
  simp only [edge, (or_comm : (j = 0 ∨ k = 0) ↔ (k = 0 ∨ j = 0)), Nat.add_comm j k]

lemma lbl_claim_cycle {u : ℝ} {i j k : ℕ} {a b c : ℝ}
    (h : Claim u j k i b c a) : Claim u i j k a b c := by
  intro hi hj hk ha hb hc hA hB hC hr
  have hr' : 10202/10000 * b * c * a ≤ root b c a := by
    rw [← label_cycle a b c]
    linarith only [hr]
  have hg := h hj hk hi hb hc ha hB hC hA hr'
  unfold Good at hg ⊢
  linarith only [hg]

lemma lbl_claim_swap {u : ℝ} {i j k : ℕ} {a b c : ℝ}
    (h : Claim u i k j a c b) : Claim u i j k a b c := by
  intro hi hj hk ha hb hc hA hB hC hr
  have hr' : 10202/10000 * a * c * b ≤ root a c b := by
    rw [← lbl_root_swap a b c]
    linarith only [hr]
  have hg := h hi hk hj ha hc hb ((lbl_edge_swap u j k a).mp hA)
    ((lbl_edge_swap u i j c).mp hC) ((lbl_edge_swap u k i b).mp hB) hr'
  unfold Good at hg ⊢
  rw [lbl_score_swap u i a c b, lbl_score_swap u k c b a, lbl_score_swap u j b a c] at hg
  linarith only [hg]

lemma labels_ordered (u : ℝ)
    (hs : ∀ (i j k : ℕ) (a b c : ℝ), a ≤ b → b ≤ c → Claim u i j k a b c) :
    ∀ (i j k : ℕ) (a b c : ℝ), Claim u i j k a b c := by
  intro i j k a b c
  rcases le_total a b with hab | hba
  · by_cases hbc : b ≤ c
    · exact hs i j k a b c hab hbc
    · have hcb := (le_of_not_ge hbc : c ≤ b)
      rcases le_total a c with hac | hca
      · exact lbl_claim_swap (hs i k j a c b hac hcb)
      · exact lbl_claim_cycle (lbl_claim_cycle (hs k i j c a b hca hab))
  · rcases le_total a c with hac | hca
    · exact lbl_claim_cycle (lbl_claim_swap (hs j i k b a c hba hac))
    · rcases le_total b c with hbc | hcb
      · exact lbl_claim_cycle (hs j k i b c a hbc hca)
      · exact lbl_claim_swap (lbl_claim_cycle (hs k j i c b a hcb hba))

lemma lbl_angle_nonneg (a b c : ℝ) : 0 ≤ angle a b c := by
  unfold angle theta
  exact Real.arccos_nonneg _

lemma lbl_weak_extra (t : ℝ) :
    0 ≤ 8139/100000 * t - 5516/100000 + deficit t := by
  unfold deficit
  by_cases h : t ≤ (1141068/1000000 : ℝ)
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [h]
  · have hlt := lt_of_not_ge h
    rw [max_eq_right (sub_nonpos.mpr hlt.le)]
    linarith only [hlt]

lemma lbl_adjust_base (u t : ℝ) (m : ℕ) (hu : 61697/181416 ≤ u) (hu' : u ≤ d/2)
    (ht : 0 ≤ t) : t + 5516/100000 - deficit t ≤ adjust u m t := by
  by_cases h1 : m = 1
  · subst m
    change t + 5516/100000 - deficit t ≤
      t + (3750/100000 + 83/100 * (d/2-u)) * t + 4389/100000 * t
    have hweak := lbl_weak_extra t
    have hn := mul_nonneg (sub_nonneg.mpr hu') ht
    nlinarith only [hweak, hn]
  · by_cases h2 : m = 2
    · subst m
      change t + 5516/100000 - deficit t ≤
        t + (3930/100000 + 83/100 * (u-d/2)) * t + (5516/100000 - deficit t)
      have hstrong : 0 ≤ 3930/100000 + 83/100 * (u-d/2) := by
        unfold d
        linarith only [hu]
      have hn := mul_nonneg hstrong ht
      linarith only [hn]
    · simp only [adjust, bonus, h1, h2, if_false, zero_mul, add_zero, deficit]
      linarith

lemma lbl_score_delta (u : ℝ) (m : ℕ) (a b c : ℝ) :
    score u m a b c = adjust u m (angle a b c) + delta a (a^2) (b^2) (c^2) (root a b c) := rfl

lemma lbl_theta_angle (a b c : ℝ) : theta (a^2) (b^2) (c^2) = angle a b c := rfl

lemma lbl_deficit_expr (t : ℝ) : max (1141068/1000000 - t) 0 / (1021/100) = deficit t := rfl

lemma label_all (u a b c : ℝ) (i j k : ℕ) (hu : 61697/181416 ≤ u) (hu' : u ≤ d/2)
    (he : angle a b c + angle b c a + angle c a b =
      Real.pi + 2 * small (a^2) (b^2) (c^2) (root a b c))
    (h : Fair 0 false a b c (root a b c) u) :
    Good u i j k a b c := by
  have ha := lbl_adjust_base u (angle a b c) i hu hu' (lbl_angle_nonneg a b c)
  have hb := lbl_adjust_base u (angle b c a) j hu hu' (lbl_angle_nonneg b c a)
  have hc := lbl_adjust_base u (angle c a b) k hu hu' (lbl_angle_nonneg c a b)
  simp [Fair, weak, rate, lbl_theta_angle] at h
  simp only [Good, lbl_score_delta]
  rw [← label_cycle a b c, label_cycle c a b]
  linarith only [he, h, ha, hb, hc]

lemma label_pole (u a b c : ℝ) (m : ℕ) (atB : Bool)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4)
    (he : angle a b c + angle b c a + angle c a b =
      Real.pi + 2 * small (a^2) (b^2) (c^2) (root a b c))
    (h : Fair m atB a b c (root a b c) (if weak m then u else d-u)) :
    Good u 0 (if atB then (if weak m then 1 else 2) else 0)
      (if atB then 0 else (if weak m then 1 else 2)) a b c := by
  rcases hm with rfl | rfl | rfl | rfl <;> cases atB <;>
    simp [Fair, weak, rate, lbl_theta_angle] at h <;>
    simp [Good, lbl_score_delta, weak, adjust, bonus, lbl_deficit_expr] <;>
    rw [← label_cycle a b c, label_cycle c a b] <;>
    nlinarith only [he, h]

end Cap

namespace Cap

lemma cl_edge_zero (u l : ℝ) (h : edge u 0 0 l) : d ≤ l := by
  simpa [edge] using h

lemma cl_mark (u a : ℝ) (m : ℕ) (atB : Bool) (hsite : atB = true → m = 1 ∨ m = 2)
    (hu : 61697/181416 ≤ u) (hu' : u ≤ d/2)
    (h : (if weak m then u else d-u) * (2-a^2-(if weak m then u else d-u)) ≤ 1-d^2) :
    Mark m atB a (if weak m then u else d-u) := by
  refine ⟨hsite, ?_⟩
  intro _
  cases hm : weak m with
  | false =>
    simp only [hm, Bool.false_eq_true, if_false] at h ⊢
    exact ⟨⟨by linarith only [hu'], by linarith only [hu]⟩, h⟩
  | true =>
    simp only [hm, if_true] at h ⊢
    exact ⟨⟨hu, hu'⟩, h⟩

lemma pole_cases (u a b c : ℝ) (i j k : ℕ)
    (hu : 61697/181416 ≤ u) (hu' : u ≤ d/2) (ha : a < d) (hbc : b ≤ c)
    (h1 : edge u j k a) (h2 : edge u k i b) (h3 : edge u i j c)
    (he : angle a b c + angle b c a + angle c a b =
      Real.pi + 2 * small (a^2) (b^2) (c^2) (root a b c))
    (hp : ∀ (m : ℕ) (atB : Bool),
      (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) → d ≤ c →
      (if m ≤ 2 then d ≤ b else b < d) →
      Mark m atB a (if weak m then u else d-u) →
      Fair m atB a b c (root a b c) (if weak m then u else d-u)) :
    Good u i j k a b c := by
  obtain ⟨hzero, hlong⟩ := h1
  have hshort := hlong.resolve_left (not_le_of_gt ha)
  rcases hzero with hj | hk
  · subst j
    rw [Nat.zero_add] at hshort
    have hk0 : k ≠ 0 := by rcases hshort with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hi : i = 0 := h2.1.resolve_left hk0
    subst i
    have hc := cl_edge_zero u c h3
    by_cases hb : d ≤ b
    · rcases hshort with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
      · have hm := cl_mark u a 1 false (by simp) hu hu' hq
        exact label_pole u a b c 1 false (by decide) he (hp 1 false (by decide) hc hb hm)
      · have hm := cl_mark u a 2 false (by simp) hu hu' hq
        exact label_pole u a b c 2 false (by decide) he (hp 2 false (by decide) hc hb hm)
    · have hb' : b < d := lt_of_not_ge hb
      rcases hshort with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
      · have hm := cl_mark u a 3 false (by simp) hu hu' hq
        exact label_pole u a b c 3 false (by decide) he (hp 3 false (by decide) hc hb' hm)
      · have hm := cl_mark u a 4 false (by simp) hu hu' hq
        exact label_pole u a b c 4 false (by decide) he (hp 4 false (by decide) hc hb' hm)
  · subst k
    rw [Nat.add_zero] at hshort
    have hj0 : j ≠ 0 := by rcases hshort with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hi : i = 0 := h3.1.resolve_right hj0
    subst i
    have hb := cl_edge_zero u b h2
    have hc := hb.trans hbc
    rcases hshort with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · have hm := cl_mark u a 1 true (fun _ => Or.inl rfl) hu hu' hq
      exact label_pole u a b c 1 true (by decide) he (hp 1 true (by decide) hc hb hm)
    · have hm := cl_mark u a 2 true (fun _ => Or.inr rfl) hu hu' hq
      exact label_pole u a b c 2 true (by decide) he (hp 2 true (by decide) hc hb hm)

end Cap

namespace Cap

lemma rnd_floor (m d : ℕ) (hd : 0 < d) : val (m*S/d) ≤ (m:ℝ)/d := by
  have hm : m * S / d * d ≤ m * S := Nat.div_mul_le_self _ _
  have hcast : ((m*S/d : ℕ) : ℝ) * (d:ℝ) ≤ (m:ℝ) * (S:ℝ) := by exact_mod_cast hm
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [val, div_le_div_iff₀ (by norm_num) hd']
  simpa only [S, Nat.cast_ofNat] using hcast

lemma rnd_ceil (m d : ℕ) (hd : 0 < d) : (m:ℝ)/d ≤ val (m*S/d+1) := by
  have hm : m * S < (m * S / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hcast : (m:ℝ) * (S:ℝ) < ((m*S/d+1 : ℕ) : ℝ) * (d:ℝ) := by exact_mod_cast hm
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [val, div_le_div_iff₀ hd' (by norm_num)]
  simpa only [S, Nat.cast_ofNat] using hcast.le

lemma rnd_real_sub_le (m n : ℕ) : (m:ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  by_cases h : n ≤ m
  · rw [Nat.cast_sub h]
  · have hn : m ≤ n := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hn, Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast hn)

lemma rnd_val_add (m n : ℕ) : val (m+n) = val m + val n := by
  simp only [val, Nat.cast_add, add_div]

lemma rnd_sub_bound (m k : ℕ) (r s : ℝ) (hm : val m ≤ r) (hk : s ≤ val k)
    (hn : 0 ≤ r - s) : val (m-k) ≤ r-s := by
  by_cases h : k ≤ m
  · rw [val, Nat.cast_sub h, sub_div]
    exact sub_le_sub hm hk
  · simpa only [Nat.sub_eq_zero_of_le (le_of_not_ge h), val, Nat.cast_zero, zero_div] using hn

lemma below_low3 (a b : ℕ) (hb : 0 < b) :
    val (low3 a b) ≤ Real.arctan ((a:ℝ)/b) := by
  by_cases h : a^3 ≤ 3*a*b^2
  · have he : ((↑(3*a*b^2 - a^3 : ℕ) : ℝ) / ↑(3*b^3 : ℕ)) =
        (a:ℝ)/b - ((a:ℝ)/b)^3/3 := by
      rw [Nat.cast_sub h]
      push_cast
      have hb' : (b:ℝ) ≠ 0 := by positivity
      field_simp [hb']
    exact (rnd_floor _ _ (by positivity : 0 < 3*b^3)).trans
      (he.trans_le (atan_lower3 _ (by positivity)))
  · simp only [low3, Nat.sub_eq_zero_of_le (le_of_not_ge h), zero_mul, Nat.zero_div,
      val, Nat.cast_zero, zero_div]
    exact Real.arctan_nonneg.mpr (by positivity)

lemma above_high5 (a b : ℕ) (hb : 0 < b) :
    Real.arctan ((a:ℝ)/b) ≤ val (high5 a b) := by
  have he : (a:ℝ)/b - ((a:ℝ)/b)^3/3 + ((a:ℝ)/b)^5/5 =
      ((↑(15*a*b^4 + 3*a^5 : ℕ) : ℝ) - ↑(5*a^3*b^2 : ℕ)) / ↑(15*b^5 : ℕ) := by
    push_cast
    have hb' : (b:ℝ) ≠ 0 := by positivity
    field_simp [hb']
    ring
  refine (atan_upper5 _ (by positivity)).trans (he.trans_le ?_)
  exact (div_le_div_of_nonneg_right (rnd_real_sub_le _ _) (by positivity)).trans
    (rnd_ceil _ _ (by positivity : 0 < 15*b^5))

lemma below_low7 (a b : ℕ) (hb : 0 < b) :
    val (low7 a b) ≤ Real.arctan ((a:ℝ)/b) := by
  by_cases h : 35*a^3*b^4 + 15*a^7 ≤ 105*a*b^6 + 21*a^5*b^2
  · have he : ((↑(105*a*b^6 + 21*a^5*b^2 - (35*a^3*b^4 + 15*a^7) : ℕ) : ℝ) /
        ↑(105*b^7 : ℕ)) = (a:ℝ)/b - ((a:ℝ)/b)^3/3 + ((a:ℝ)/b)^5/5 - ((a:ℝ)/b)^7/7 := by
      rw [Nat.cast_sub h]
      push_cast
      have hb' : (b:ℝ) ≠ 0 := by positivity
      field_simp [hb']
      ring
    exact (rnd_floor _ _ (by positivity : 0 < 105*b^7)).trans
      (he.trans_le (atan_lower7 _ (by positivity)))
  · simp only [low7, Nat.sub_eq_zero_of_le (le_of_not_ge h), zero_mul, Nat.zero_div,
      val, Nat.cast_zero, zero_div]
    exact Real.arctan_nonneg.mpr (by positivity)

lemma rnd_shift_parts (n : ℕ) :
    Real.arctan ((1 + -val n) / (1 - -val n)) =
      Real.arctan ((↑(S-n):ℝ)/↑(S+n)) - Real.arctan ((↑(n-S):ℝ)/↑(S+n)) := by
  have hfrac : (1 + -val n) / (1 - -val n) = ((S:ℝ) - n) / ((S:ℝ) + n) := by
    simp only [val, S, Nat.cast_ofNat, sub_neg_eq_add]
    have hz : 0 < (100000000 : ℝ) + (n:ℝ) := by positivity
    have hz' : 0 < 1 + (n:ℝ)/100000000 := by positivity
    field_simp [hz.ne', hz'.ne']
    ring
  rw [hfrac]
  rcases le_total n S with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, Real.arctan_zero, sub_zero,
      Nat.cast_sub h, Nat.cast_add]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, Real.arctan_zero, zero_sub,
      Nat.cast_sub h, Nat.cast_add, ← Real.arctan_neg, ← neg_div, neg_sub]

lemma below_tilt (n : ℕ) : val (tilt n) ≤ Real.pi/2 - Real.arctan (val n) := by
  have hS : 0 < S := by norm_num [S]
  have hpos : 0 ≤ Real.pi/2 - Real.arctan (val n) :=
    sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le
  by_cases h : 5*n ≤ 2*S
  · rw [tilt, if_pos h]
    have hpi : val 157079600 ≤ Real.pi/2 := by
      norm_num [val]
      linarith only [Real.pi_gt_d6]
    exact rnd_sub_bound _ _ _ _ hpi (above_high5 n S hS) hpos
  · rw [tilt, if_neg h]
    have hn : 0 < n := by
      by_contra! hzero
      exact h (by simp [Nat.eq_zero_of_le_zero hzero])
    have hv : 0 < val n := by unfold val; positivity
    have hd : 0 < S+n := by positivity
    have hpi : val 78539800 ≤ Real.pi/4 := by
      norm_num [val]
      linarith only [Real.pi_gt_d6]
    have hshift := atan_shift (-val n) (neg_lt_zero.mpr hv)
    rw [Real.arctan_neg, rnd_shift_parts n] at hshift
    have he : Real.pi/4 + Real.arctan ((↑(S-n):ℝ)/↑(S+n)) -
        Real.arctan ((↑(n-S):ℝ)/↑(S+n)) = Real.pi/2 - Real.arctan (val n) := by
      linarith only [hshift]
    rw [← he]
    apply rnd_sub_bound
    · rw [rnd_val_add]
      exact add_le_add hpi (below_low7 (S-n) (S+n) hd)
    · exact above_high5 (n-S) (S+n) hd
    · rw [he]
      exact hpos

lemma below_amount (h p n : ℕ) (s g : ℝ) (hh : val h ≤ s)
    (hp : val p ≤ max g 0) (hn : max (-g) 0 ≤ val n) :
    val (amount h p n) ≤ s + Real.pi/2 + Real.arctan g := by
  have hS : 0 < S := by norm_num [S]
  have hp' := (below_low3 p S hS).trans (Real.arctan_le_arctan_iff.mpr hp)
  have hn' := Real.arctan_le_arctan_iff.mpr hn
  have ht := below_tilt n
  rw [amount, rnd_val_add, rnd_val_add]
  by_cases hg : 0 ≤ g
  · rw [max_eq_left hg] at hp'
    have han : 0 ≤ Real.arctan (val n) := Real.arctan_nonneg.mpr (by unfold val; positivity)
    linarith only [hh, hp', ht, han]
  · rw [max_eq_right (le_of_not_ge hg), Real.arctan_zero] at hp'
    rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hg)), Real.arctan_neg] at hn'
    linarith only [hh, hp', ht, hn']

end Cap

namespace Cap

lemma grid_nonneg (i : ℕ) : 0 ≤ val i := by unfold val; positivity

lemma grid_zero : val 0 = 0 := by norm_num [val]

lemma grid_pos (i : ℕ) (h : 0 < i) : 0 < val i := by unfold val; positivity

lemma grid_order (i j : ℕ) : val i ≤ val j ↔ i ≤ j := by
  rw [val, val, div_le_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_le

lemma grid_sub (i j : ℕ) : val (i-j) = max (val i-val j) 0 := by
  by_cases h : j ≤ i
  · rw [max_eq_left (sub_nonneg.mpr ((grid_order _ _).2 h))]
    simp only [val, Nat.cast_sub h, sub_div]
  · rw [max_eq_right (sub_nonpos.mpr ((grid_order _ _).2 (by omega))),
      Nat.sub_eq_zero_of_le (by omega : i ≤ j),grid_zero]

lemma grid_trunc (i j : ℕ) : (i:ℝ)-j ≤ ((i-j:ℕ):ℝ) := by
  by_cases h : j ≤ i
  · rw [Nat.cast_sub h]
  · have ht : (i:ℝ) ≤ j := by exact_mod_cast (le_of_not_ge h)
    exact (sub_nonpos.mpr ht).trans (Nat.cast_nonneg _)

lemma grid_ratio_high (i J K lo : ℕ) (x y z r : ℝ) (hr : 0 < r)
    (hx : val i ^ 2 ≤ x) (hy : y ≤ val J ^ 2) (hz : z ≤ val K ^ 2)
    (hl : 0 < lo) (hb : val lo ≤ r) :
    max (-ratio x y z r) 0 ≤ val ((J^2+K^2-i^2)/lo+1) := by
  let N := (J^2+K^2-i^2)/lo+1
  have hn : J^2+K^2-i^2 < N*lo :=
    (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  have hh : (↑(J^2+K^2:ℕ):ℝ) - ↑(i^2:ℕ) ≤ (N:ℝ)*lo :=
    (grid_trunc _ _).trans (by exact_mod_cast hn.le)
  push_cast at hh
  have hv : val J^2 + val K^2 - val i^2 ≤ val N * val lo := by
    simp only [val]
    linarith only [hh]
  apply max_le _ (grid_nonneg _)
  rw [ratio, ← neg_div, div_le_iff₀ hr]
  exact le_trans (by linarith only [hx,hy,hz,hv] : -(x-y-z) ≤ val N * val lo)
    (mul_le_mul_of_nonneg_left hb (grid_nonneg N))

lemma grid_ratio_low (i J K hi : ℕ) (x y z r : ℝ) (hr : 0 < r)
    (hx : val i ^ 2 ≤ x) (hy : y ≤ val J ^ 2) (hz : z ≤ val K ^ 2)
    (hb : i^2 ≤ J^2+K^2 ∨ r ≤ val hi) :
    val ((i^2-(J^2+K^2))/hi) ≤ max (ratio x y z r) 0 := by
  by_cases h : i^2 ≤ J^2+K^2
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_div,grid_zero]
    exact le_max_right _ _
  have hu := hb.resolve_left h
  let N := (i^2-(J^2+K^2))/hi
  have hn : N*hi ≤ i^2-(J^2+K^2) := Nat.div_mul_le_self _ _
  have hh : (N:ℝ)*hi ≤ ↑(i^2-(J^2+K^2):ℕ) := by exact_mod_cast hn
  rw [Nat.cast_sub (le_of_not_ge h)] at hh
  push_cast at hh
  have hv : val N * val hi ≤ val i^2 - (val J^2 + val K^2) := by
    simp only [val]
    linarith only [hh]
  apply le_trans _ (le_max_left _ _)
  rw [ratio,le_div_iff₀ hr]
  apply le_trans (mul_le_mul_of_nonneg_left hu (grid_nonneg N))
  linarith only [hx,hy,hz,hv]

lemma grid_small (i j k lo : ℕ) (x y z r : ℝ)
    (hx : val i ^ 2 ≤ x) (hy : val j ^ 2 ≤ y) (hz : val k ^ 2 ≤ z)
    (ht : 0 < 8-x-y-z) (hb : val lo ≤ r) :
    let N : ℕ := 8*S^2-i^2-j^2-k^2
    0 < N ∧ (↑(lo*S : ℕ) : ℝ)/N ≤ r/(8-x-y-z) := by
  let N : ℕ := 8*S^2-i^2-j^2-k^2
  have h1 := grid_trunc (8*S^2) (i^2)
  have h2 := grid_trunc (8*S^2-i^2) (j^2)
  have h3 := grid_trunc (8*S^2-i^2-j^2) (k^2)
  have hm : (8-x-y-z)*100000000^2 ≤ (N:ℝ) := by
    unfold N
    simp only [val] at hx hy hz
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, S] at h1 h2 h3 ⊢
    linarith only [hx,hy,hz,h1,h2,h3]
  have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hm
  refine ⟨by exact_mod_cast hp, ?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right hb ht.le)
  rw [div_le_div_iff₀ hp ht]
  have hm' := mul_le_mul_of_nonneg_left hm (grid_nonneg lo)
  simp only [Nat.cast_mul,S,Nat.cast_ofNat,val] at hm' ⊢
  linarith only [hm']

end Cap

namespace Cap

noncomputable def realFee (f : ℕ) : ℝ := (f:ℝ)/100000000000000000000

lemma fee_cast_sub (m n : ℕ) : ((m-n : ℕ) : ℝ) = max ((m:ℝ)-n) 0 := by
  by_cases h : n ≤ m
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hn : m ≤ n := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hn, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hn))]

lemma fee_max_mul (c x : ℝ) (hc : 0 ≤ c) : max (c*x) 0 = c * max x 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]
  · have hxn : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hxn), max_eq_right hxn, mul_zero]

lemma fee_div_min (a b k : ℝ) (hk : 0 ≤ k) : min a b / k = min (a/k) (b/k) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hk)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hk)]

lemma fee_exact (l z : ℕ) : realFee (fee l z) = gain (val l) (val z) := by
  have hz : max (val z) 0 = val z := max_eq_left (by unfold val; positivity)
  have hsize : max ((l:ℝ)-100000000) 0 = 100000000 * max (val l-1) 0 := by
    rw [← fee_max_mul _ _ (by norm_num : 0 ≤ (100000000:ℝ))]
    congr 1
    unfold val
    ring
  have hthreshold : max (106930000-(l:ℝ)) 0 =
      100000000 * max (10693/10000-val l) 0 := by
    rw [← fee_max_mul _ _ (by norm_num : 0 ≤ (100000000:ℝ))]
    congr 1
    unfold val
    ring
  have hbonus : max (10*(z:ℝ) - 23 * max (106930000-(l:ℝ)) 0) 0 =
      1000000000 * max (val z - 23/10 * max (10693/10000-val l) 0) 0 := by
    rw [hthreshold, ← fee_max_mul _ _ (by norm_num : 0 ≤ (1000000000:ℝ))]
    congr 1
    unfold val
    ring
  simp only [realFee, fee, gain, hz, Nat.cast_min, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    fee_cast_sub, S, Nat.cast_ofNat,
    fee_div_min _ _ _ (by norm_num : 0 ≤ (100000000000000000000:ℝ)), hsize, hbonus]
  congr 1
  · norm_num
  · congr 1 <;> unfold val <;> ring

lemma gain_mono (a b x y : ℝ) (h : a ≤ b) (g : max x 0 ≤ max y 0) :
    gain a x ≤ gain b y := by
  have hsize : max (a-1) 0 ≤ max (b-1) 0 := max_le_max (sub_le_sub_right h _) le_rfl
  have hgap : max (10693/10000-b) 0 ≤ max (10693/10000-a) 0 :=
    max_le_max (sub_le_sub_left h _) le_rfl
  have hpen := mul_le_mul_of_nonneg_left hgap (by norm_num : 0 ≤ (23/10:ℝ))
  have hbonus := max_le_max (sub_le_sub g hpen) (le_refl (0:ℝ))
  have hpow : (max x 0)^2 ≤ (max y 0)^2 := (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr g
  unfold gain
  refine min_le_min le_rfl (min_le_min ?_ ?_)
  · exact mul_le_mul_of_nonneg_left hsize (by norm_num)
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left g (by norm_num))
      (mul_le_mul_of_nonneg_left hpow (by norm_num)))
      (mul_le_mul_of_nonneg_left hbonus (by norm_num))

lemma gain_bound (l L p n : ℕ) (a x y z r : ℝ)
    (h : val l ≤ a) (h' : a ≤ val L)
    (hp : val p ≤ max (ratio x y z r) 0)
    (hn : max (-ratio x y z r) 0 ≤ val n) :
    realFee (fee l p) - realFee (fee L n) ≤ delta a x y z r := by
  have hpp : 0 ≤ val p := by unfold val; positivity
  have hnn : 0 ≤ val n := by unfold val; positivity
  rw [fee_exact, fee_exact, delta]
  exact sub_le_sub (gain_mono _ _ _ _ h (by simpa only [max_eq_left hpp] using hp))
    (gain_mono _ _ _ _ h' (by simpa only [max_eq_left hnn] using hn))

lemma cost_bound (k : ℕ) (t : ℝ) (ht : val k ≤ t) :
    deficit t ≤ (cost k : ℝ) / 1021000000 := by
  have hscaled : max ((114106800:ℝ)-(k:ℝ)) 0 =
      100000000 * max (1141068/1000000-val k) 0 := by
    rw [← fee_max_mul _ _ (by norm_num : 0 ≤ (100000000:ℝ))]
    congr 1
    unfold val
    ring
  have he : (cost k : ℝ) / 1021000000 = deficit (val k) := by
    rw [cost, fee_cast_sub, Nat.cast_ofNat, hscaled]
    unfold deficit
    ring
  rw [he]
  unfold deficit
  exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub_left ht _) le_rfl) (by norm_num)

end Cap

namespace Cap

def Holds (u : Part) (θ g : ℝ) : Prop :=
  val u.ang ≤ θ ∧ realFee u.pos - realFee u.neg ≤ g

lemma hold_part (l L p n h : ℕ) (a x y z r : ℝ) (hl : val l ≤ a) (hu : a ≤ val L)
    (hs : val h ≤ small x y z r)
    (hp : val p ≤ max (ratio x y z r) 0)
    (hn : max (-ratio x y z r) 0 ≤ val n)
    (he : theta x y z = small x y z r + Real.pi/2 + Real.arctan (ratio x y z r)) :
    Holds (part l L p n h) (theta x y z) (delta a x y z r) := by
  refine ⟨?_,gain_bound l L p n a x y z r hl hu hp hn⟩
  rw [he]
  exact below_amount h p n _ _ hs hp hn

set_option maxHeartbeats 1200000 in
lemma pay_scaled (m M h : ℕ) (u v w : Part) (atB : Bool)
    (hp : pays m M h u v w atB = true) :
    (28157/100000:ℝ) + (if weak m then 5516/100000 else 0) +
      (cost u.ang:ℝ)/1021000000 +
      (if weak m && atB then 0 else (cost v.ang:ℝ)/1021000000) +
      (if weak m && !atB then 0 else (cost w.ang:ℝ)/1021000000) ≤
    2 * val h + (realFee u.pos - realFee u.neg) + (realFee v.pos - realFee v.neg) +
      (realFee w.pos - realFee w.neg) +
      (weight m M:ℝ)/10000000000 * (if atB then val v.ang else val w.ang) := by
  cases hw : weak m <;> cases atB <;>
    simp [pays,hw,S,val,realFee] at hp ⊢ <;>
    have hn := (Nat.cast_le (α := ℝ)).2 hp <;>
    push_cast at hn <;>
    linarith only [hn]

lemma pay_fair (m M h : ℕ) (u v w : Part) (atB : Bool) (a b c r t : ℝ)
    (hp : pays m M h u v w atB = true)
    (hs : val h ≤ small (a^2) (b^2) (c^2) r)
    (hu : Holds u (theta (a^2) (b^2) (c^2)) (delta a (a^2) (b^2) (c^2) r))
    (hv : Holds v (theta (b^2) (c^2) (a^2)) (delta b (b^2) (c^2) (a^2) r))
    (hw : Holds w (theta (c^2) (a^2) (b^2)) (delta c (c^2) (a^2) (b^2) r))
    (hr : (weight m M:ℝ)/10000000000 ≤ rate m t) : Fair m atB a b c r t := by
  have cred := pay_scaled m M h u v w atB hp
  have e1 := cost_bound _ _ hu.1
  have e2 := cost_bound _ _ hv.1
  have e3 := cost_bound _ _ hw.1
  have rv := mul_le_mul hr hv.1 (grid_nonneg _) (le_trans (by positivity) hr)
  have rw' := mul_le_mul hr hw.1 (grid_nonneg _) (le_trans (by positivity) hr)
  dsimp only [Fair]
  have ua := hu.2
  have va := hv.2
  have wa := hw.2
  cases hwk : weak m <;> cases atB <;>
    simp [hwk] at cred ⊢ <;>
    linarith only [cred,hs,e1,e2,e3,rv,rw',ua,va,wa]

end Cap

namespace Cap

lemma rb_scale_pos : 0 < (S : ℝ) := by norm_num [S]

lemma rb_val_scale (n : ℕ) : val n = (n : ℝ) / (S : ℝ) := by norm_num [val, S]

lemma rb_val_nonneg (n : ℕ) : 0 ≤ val n := by
  rw [rb_val_scale]
  exact div_nonneg (Nat.cast_nonneg n) rb_scale_pos.le

lemma rb_area_scaled (a b c : ℕ) :
    area (val a ^ 2) (val b ^ 2) (val c ^ 2) * (S : ℝ)^6 =
      (plusQ (a^2) (b^2) (c^2) : ℝ) - (minusQ (a^2) (b^2) (c^2) : ℝ) := by
  simp only [rb_val_scale, area, plusQ, minusQ, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp [rb_scale_pos.ne']
  ring

lemma rb_square_scaled (n : ℕ) :
    val n ^ 2 * (S : ℝ)^6 = (n : ℝ)^2 * (S : ℝ)^4 := by
  rw [rb_val_scale]
  field_simp [rb_scale_pos.ne']

lemma rb_grid_lower (a b c n : ℕ)
    (h : n^2*S^4 + minusQ (a^2) (b^2) (c^2) ≤ plusQ (a^2) (b^2) (c^2)) :
    val n ^ 2 ≤ area (val a ^ 2) (val b ^ 2) (val c ^ 2) := by
  have hR : (n : ℝ)^2 * (S : ℝ)^4 + (minusQ (a^2) (b^2) (c^2) : ℝ) ≤
      (plusQ (a^2) (b^2) (c^2) : ℝ) := by exact_mod_cast h
  have scaled : val n ^ 2 * (S : ℝ)^6 ≤
      area (val a ^ 2) (val b ^ 2) (val c ^ 2) * (S : ℝ)^6 := by
    rw [rb_square_scaled, rb_area_scaled]
    linarith only [hR]
  exact le_of_mul_le_mul_right scaled (pow_pos rb_scale_pos 6)

lemma rb_grid_upper (a b c n : ℕ)
    (h : plusQ (a^2) (b^2) (c^2) ≤ n^2*S^4 + minusQ (a^2) (b^2) (c^2)) :
    area (val a ^ 2) (val b ^ 2) (val c ^ 2) ≤ val n ^ 2 := by
  have hR : (plusQ (a^2) (b^2) (c^2) : ℝ) ≤
      (n : ℝ)^2 * (S : ℝ)^4 + (minusQ (a^2) (b^2) (c^2) : ℝ) := by exact_mod_cast h
  have scaled : area (val a ^ 2) (val b ^ 2) (val c ^ 2) * (S : ℝ)^6 ≤
      val n ^ 2 * (S : ℝ)^6 := by
    rw [rb_square_scaled, rb_area_scaled]
    linarith only [hR]
  exact le_of_mul_le_mul_right scaled (pow_pos rb_scale_pos 6)

lemma rb_product_compare (a b c n : ℕ) :
    (val n ≤ 10202/10000 * val a * val b * val c ↔ 10000*n*S^2 ≤ 10202*a*b*c) ∧
    (val n < 10202/10000 * val a * val b * val c ↔ 10000*n*S^2 < 10202*a*b*c) := by
  have scaleN : val n = (10000 * (n : ℝ) * (S : ℝ)^2) / (10000 * (S : ℝ)^3) := by
    rw [rb_val_scale]
    field_simp [rb_scale_pos.ne']
  have scaleP : 10202/10000 * val a * val b * val c =
      (10202 * (a : ℝ) * (b : ℝ) * (c : ℝ)) / (10000 * (S : ℝ)^3) := by
    simp only [rb_val_scale]
    field_simp [rb_scale_pos.ne']
  have denom : 0 < (10000 : ℝ) * (S : ℝ)^3 := mul_pos (by norm_num) (pow_pos rb_scale_pos 3)
  constructor
  · rw [scaleN, scaleP, div_le_div_iff_of_pos_right denom]
    norm_cast
  · rw [scaleN, scaleP, div_lt_div_iff_of_pos_right denom]
    norm_cast

lemma rb_within_product (e : Cell) (a b c : ℝ) (hw : Within e a b c) :
    10202/10000 * val e.a * val e.b * val e.c ≤ 10202/10000 * a * b * c := by
  have kpos : 0 ≤ (10202/10000 : ℝ) := by norm_num
  have a0 : 0 ≤ a := (rb_val_nonneg _).trans hw.la
  have b0 : 0 ≤ b := (rb_val_nonneg _).trans hw.lb
  have ab := mul_le_mul (mul_le_mul_of_nonneg_left hw.la kpos) hw.lb (rb_val_nonneg _)
    (mul_nonneg kpos a0)
  exact mul_le_mul ab hw.lc (rb_val_nonneg _) (mul_nonneg (mul_nonneg kpos a0) b0)

lemma rb_cap_square (e : Cell) (a b c : ℝ) (hw : Within e a b c) : val e.C ^ 2 < 2 :=
  (pow_le_pow_left₀ (rb_val_nonneg _) hw.cap 2).trans_lt (by norm_num)

lemma bottom_bound (e : Cell) (a b c r : ℝ) (hr : 0 < r)
    (hw : Within e a b c) (hr2 : r^2 = area (a^2) (b^2) (c^2))
    (hp : 10202/10000 * a * b * c ≤ r)
    (lo : ℕ) (hl : bottom e lo = true) : val lo ≤ r := by
  have h :
      10000*lo*S^2 ≤ 10202*e.a*e.b*e.c ∨
      (lo^2*S^4 + minusQ (e.a^2) (e.b^2) (e.c^2) ≤ plusQ (e.a^2) (e.b^2) (e.c^2) ∧
       lo^2*S^4 + minusQ (e.a^2) (e.b^2) (e.C^2) ≤ plusQ (e.a^2) (e.b^2) (e.C^2)) := by
    simpa only [bottom, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq] using hl
  rcases h with h | ⟨hlo, hhi⟩
  · exact ((rb_product_compare e.a e.b e.c lo).1.mpr h).trans ((rb_within_product e a b c hw).trans hp)
  · have ha0 : 0 ≤ a := hw.pos.le.trans hw.la
    have hb0 := ha0.trans hw.ab
    have hc0 := hb0.trans hw.bc
    have grid := le_min (rb_grid_lower e.a e.b e.c lo hlo) (rb_grid_lower e.a e.b e.C lo hhi)
    have band := area_lower (val e.a ^ 2) (val e.b ^ 2) (val e.c ^ 2) (a^2) (b^2) (c^2)
      (val e.C ^ 2) (pow_pos hw.pos 2)
      (pow_le_pow_left₀ (rb_val_nonneg _) hw.lowAB 2)
      (pow_le_pow_left₀ (rb_val_nonneg _) hw.lowBC 2)
      (pow_le_pow_left₀ (rb_val_nonneg _) hw.la 2)
      (pow_le_pow_left₀ (rb_val_nonneg _) hw.lb 2)
      (pow_le_pow_left₀ (rb_val_nonneg _) hw.lc 2)
      (pow_le_pow_left₀ hc0 hw.uc 2)
      (pow_le_pow_left₀ ha0 hw.ab 2)
      (pow_le_pow_left₀ hb0 hw.bc 2) (rb_cap_square e a b c hw)
    exact (sq_le_sq₀ (rb_val_nonneg _) hr.le).mp (grid.trans (band.trans_eq hr2.symm))

lemma top_bound (e : Cell) (a b c r : ℝ) (hr : 0 < r)
    (hw : Within e a b c) (hr2 : r^2 = area (a^2) (b^2) (c^2))
    (hi : ℕ) (hh : top e hi = true) : r ≤ val hi := by
  have h : e.A^2+e.B^2 ≤ e.c^2 ∧
      plusQ (e.A^2) (e.B^2) (e.c^2) ≤ hi^2*S^4 + minusQ (e.A^2) (e.B^2) (e.c^2) := by
    simpa only [top, Bool.and_eq_true_iff, decide_eq_true_eq] using hh
  have hR : (e.A : ℝ)^2 + (e.B : ℝ)^2 ≤ (e.c : ℝ)^2 := by exact_mod_cast h.1
  have vertexBound : val e.A ^ 2 + val e.B ^ 2 ≤ val e.c ^ 2 := by
    simp only [rb_val_scale, div_pow, ← add_div]
    exact (div_le_div_iff_of_pos_right (pow_pos rb_scale_pos 2)).mpr hR
  have vertex : val e.A ^ 2 + val e.B ^ 2 - val e.A ^ 2 * val e.B ^ 2 / 2 ≤ val e.c ^ 2 :=
    (sub_le_self _ (by positivity)).trans vertexBound
  have ha : 0 < a := hw.pos.trans_le hw.la
  have hb0 := ha.le.trans hw.ab
  have hc0 := hb0.trans hw.bc
  have floor := pow_le_pow_left₀ (rb_val_nonneg _) hw.lc 2
  have ceil := pow_le_pow_left₀ hc0 hw.uc 2
  have band := area_upper (a^2) (b^2) (c^2) (val e.A ^ 2) (val e.B ^ 2) (val e.C ^ 2)
    (val e.c ^ 2) (pow_pos ha 2)
    (pow_le_pow_left₀ ha.le hw.ab 2)
    (pow_le_pow_left₀ hb0 hw.bc 2)
    (pow_le_pow_left₀ ha.le hw.ua 2)
    (pow_le_pow_left₀ hb0 hw.ub 2) ceil floor
    (pow_le_pow_left₀ (rb_val_nonneg _) hw.highAB 2)
    (pow_le_pow_left₀ (rb_val_nonneg _) hw.highBC 2)
    (rb_cap_square e a b c hw)
  rw [max_eq_left vertex, min_eq_right (floor.trans ceil)] at band
  exact (sq_le_sq₀ hr.le (rb_val_nonneg _)).mp
    (hr2.le.trans (band.trans (rb_grid_upper e.A e.B e.c hi h.2)))

lemma exclude_bound (e : Cell) (a b c r : ℝ) (hr : 0 < r)
    (hw : Within e a b c) (hr2 : r^2 = area (a^2) (b^2) (c^2))
    (hp : 10202/10000 * a * b * c ≤ r)
    (hi : ℕ) (hh : top e hi = true) (hex : 10000*hi*S^2 < 10202*e.a*e.b*e.c) : False := by
  have below := (rb_product_compare e.a e.b e.c hi).2.mpr hex
  have productLow := (rb_within_product e a b c hw).trans hp
  have rootHigh := top_bound e a b c r hr hw hr2 hi hh
  exact (not_lt_of_ge (productLow.trans rootHigh)) below

end Cap

namespace Cap

lemma pol_val_nonneg (n : ℕ) : 0 ≤ val n := by
  unfold val
  positivity

lemma pol_val_mono {n N : ℕ} (h : n ≤ N) : val n ≤ val N := by
  unfold val
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

lemma pol_scaled_bound (A M : ℕ)
    (h : (181416^2-137168^2)*S^3 + 181416^2*(M*A^2+S*M^2) ≤ 2*S^2*M*181416^2) :
    1-d^2 ≤ val M * (2-(val A)^2-val M) := by
  have hc := (Nat.cast_le (α := ℝ)).2 h
  push_cast [Nat.cast_sub (by norm_num : (137168 : ℕ)^2 ≤ 181416^2)] at hc
  norm_num only [S, Nat.cast_ofNat] at hc
  unfold d val
  nlinarith only [hc]

lemma pol_t_bound (a t : ℝ) (A M : ℕ) (ha : 0 < a) (ha' : a ≤ val A)
    (ht : t ≤ 42/100) (hM : M ≤ 41601100)
    (hp : 1-d^2 ≤ val M * (2-(val A)^2-val M))
    (hs : t * (2-a^2-t) ≤ 1-d^2) : t ≤ val M := by
  have h0 := pol_val_nonneg M
  have hM' : val M ≤ 42/100 := (pol_val_mono hM).trans (by norm_num [val])
  have hp' : 1-d^2 ≤ val M * (2-a^2-val M) := by
    have sq := pow_le_pow_left₀ ha.le ha' 2
    exact hp.trans (mul_le_mul_of_nonneg_left (by linarith only [sq]) h0)
  have hprod : t * val M < 1-d^2 :=
    (mul_le_mul ht hM' h0 (by norm_num)).trans_lt (by norm_num [d])
  have slope : 0 < 2-a^2-val M-t := by
    by_contra! h
    have hmul := mul_nonpos_of_nonneg_of_nonpos h0 h
    nlinarith only [hmul, hp', hprod]
  by_contra! h
  have strict := mul_pos (sub_pos.mpr h) slope
  nlinarith only [strict, hp', hs]

lemma pol_weight_bound (m M : ℕ) (t : ℝ) (hm : m ≠ 0) (hM : M ≤ 41601100)
    (ht : t ≤ val M) : (weight m M : ℝ) / 10000000000 ≤ rate m t := by
  let base : ℕ := if weak m then 813900000 else 393000000
  have hbase : 393000000 ≤ base := by
    dsimp only [base]
    split <;> omega
  have hsub : 83*M ≤ base + 83*37804800 := by omega
  have baseScale : (base : ℝ) / 10000000000 =
      (if weak m then 8139/100000 else 3930/100000) := by
    cases hw : weak m <;> norm_num [base, hw]
  have hd : (37804800 : ℝ) / 100000000 ≤ d/2 := by norm_num [d]
  simp only [weight, rate, if_neg hm]
  rw [← baseScale]
  change ((base + 83*37804800 - 83*M : ℕ) : ℝ) / 10000000000 ≤ _
  simp only [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  unfold val at ht
  linarith only [hd, ht]

lemma pole_fee (m : ℕ) (atB : Bool) (a t : ℝ) (A M : ℕ)
    (ha : 0 < a) (ha' : a ≤ val A)
    (h : Mark m atB a t) (hM : poleTest m A M = true) :
    (weight m M : ℝ) / 10000000000 ≤ rate m t := by
  by_cases hm : m = 0
  · simp [weight, rate, hm]
  let limit : ℕ := if weak m then 37804900 else 41601100
  have checked : M ≤ limit ∧
      (M = limit ∨ (181416^2-137168^2)*S^3 + 181416^2*(M*A^2+S*M^2) ≤ 2*S^2*M*181416^2) := by
    simpa only [poleTest, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq,
      hm, false_or] using hM
  have limitHigh : limit ≤ 41601100 := by
    dsimp only [limit]
    split <;> omega
  have tLimit : t ≤ val limit := by
    have range := (h.2 hm).1
    cases hw : weak m
    · simp only [hw, Bool.false_eq_true, if_false] at range
      have cutoff : d-61697/181416 ≤ val 41601100 := by norm_num [d, val]
      simpa [limit, hw] using range.2.trans cutoff
    · simp only [hw, if_true] at range
      have cutoff : d/2 ≤ val 37804900 := by norm_num [d, val]
      simpa [limit, hw] using range.2.trans cutoff
  have Mhigh := checked.1.trans limitHigh
  have thigh : t ≤ 42/100 := tLimit.trans ((pol_val_mono limitHigh).trans (by norm_num [val]))
  have htM : t ≤ val M := by
    rcases checked.2 with heq | hpoly
    · simpa only [heq] using tLimit
    · exact pol_t_bound a t A M ha ha' thigh Mhigh (pol_scaled_bound A M hpoly) (h.2 hm).2
  exact pol_weight_bound m M t hm Mhigh htM

lemma pol_start_bound (a t s b : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 42/100) (hb : b ≤ 7/10) (hbase : 1-d^2 < s*(2-b^2-s))
    (hts : t*(2-a^2-t) ≤ 1-d^2) : b ≤ a := by
  by_contra! hab
  have haSq := pow_le_pow_left₀ ha.le hab.le 2
  have hbSq := pow_le_pow_left₀ (ha.le.trans hab.le) hb 2
  have slope : 0 ≤ 2-b^2-t-s := by
    norm_num at hbSq
    linarith only [hbSq, hst, ht]
  have monoT := mul_nonneg (sub_nonneg.mpr hst) slope
  have monoA := mul_nonneg (hs.trans hst) (sub_nonneg.mpr haSq)
  nlinarith only [monoT, monoA, hbase, hts]

lemma pole_start (a t : ℝ) (ha : 0 < a)
    (ht : 61697/181416 ≤ t) (ht' : t ≤ d-61697/181416)
    (hts : t * (2-a^2-t) ≤ 1-d^2) :
    val 63282000 ≤ a ∧ (d/2 ≤ t → val 69927000 ≤ a) := by
  have ht42 : t ≤ 42/100 := ht'.trans (by norm_num [d])
  refine ⟨?_, fun hd => ?_⟩
  · exact pol_start_bound a t (61697/181416) (val 63282000) ha (by norm_num) ht ht42
      (by norm_num [val]) (by norm_num [d, val]) hts
  · exact pol_start_bound a t (d/2) (val 69927000) ha (by norm_num [d]) hd ht42
      (by norm_num [val]) (by norm_num [d, val]) hts

end Cap

namespace Cap

lemma start_d_lower : val 75609600 ≤ d := by norm_num [val, d]

lemma start_d_upper : d ≤ val 75609700 := by norm_num [val, d]

lemma start_cap : val 140000000 = 14/10 := by norm_num [val]

lemma start_short_lower (a t : ℝ) (m : ℕ) (posB : Bool)
    (hm : m ≠ 0) (ha : 0 < a) (ht : Mark m posB a t) :
    val (if weak m then 63282000 else 69927000) ≤ a := by
  obtain ⟨bounds, hside⟩ := ht.2 hm
  cases hw : weak m
  · have range : d/2 ≤ t ∧ t ≤ d-61697/181416 := by simpa [hw] using bounds
    have hlo : 61697/181416 ≤ t := (show 61697/181416 ≤ d/2 by norm_num [d]).trans range.1
    simpa [hw] using (pole_start a t ha hlo range.2 hside).2 range.1
  · have range : 61697/181416 ≤ t ∧ t ≤ d/2 := by simpa [hw] using bounds
    have hhi : t ≤ d-61697/181416 := range.2.trans (by norm_num [d])
    simpa [hw] using (pole_start a t ha range.1 hhi hside).1

lemma begin_zero (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcap : c ≤ 14/10)
    (ha : d ≤ a) : Within (initial 0) a b c := by
  have lowerA := start_d_lower.trans ha
  have lowerB := lowerA.trans hab
  have upperC : c ≤ val 140000000 := by simpa only [start_cap] using hcap
  have upperB := hbc.trans upperC
  change Within ⟨75609600, 75609600, 75609600, 140000000, 140000000, 140000000⟩ a b c
  exact ⟨lowerA, lowerB, lowerB.trans hbc, hab.trans upperB, upperB, upperC, hab, hbc,
    by norm_num [val], le_rfl, le_rfl, le_rfl, le_rfl, by norm_num [val]⟩

lemma begin_short (a b c t : ℝ) (m : ℕ) (posB : Bool)
    (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4)
    (hab : a ≤ b) (hbc : b ≤ c) (hcap : c ≤ 14/10)
    (ha : 0 < a) (has : a < d) (hc : d ≤ c)
    (hb : if m ≤ 2 then d ≤ b else b < d)
    (ht : Mark m posB a t) : Within (initial m) a b c := by
  have hm0 : m ≠ 0 := by omega
  let z : ℕ := if weak m then 63282000 else 69927000
  have lowerA : val z ≤ a := start_short_lower a t m posB hm0 ha ht
  have zpos : 0 < val z := by
    dsimp only [z]
    split <;> norm_num [val]
  have zlo : val z ≤ val 75609600 := by
    dsimp only [z]
    split <;> norm_num [val]
  have lowerC := start_d_lower.trans hc
  have upperA := has.le.trans start_d_upper
  have upperC : c ≤ val 140000000 := by simpa only [start_cap] using hcap
  by_cases hm2 : m ≤ 2
  · have lowerB : val 75609600 ≤ b := start_d_lower.trans (by simpa [hm2] using hb)
    rw [initial, if_neg hm0, if_pos hm2]
    change Within ⟨z, 75609600, 75609600, 75609700, 140000000, 140000000⟩ a b c
    exact ⟨lowerA, lowerB, lowerC, upperA, hbc.trans upperC, upperC, hab, hbc,
      zpos, zlo, le_rfl, by norm_num [val], le_rfl, by norm_num [val]⟩
  · have bd : b < d := by simpa [hm2] using hb
    rw [initial, if_neg hm0, if_neg hm2]
    change Within ⟨z, z, 75609600, 75609700, 75609700, 140000000⟩ a b c
    exact ⟨lowerA, lowerA.trans hab, lowerC, upperA, bd.le.trans start_d_upper, upperC, hab, hbc,
      zpos, le_rfl, zlo, le_rfl, by norm_num [val], by norm_num [val]⟩

end Cap

namespace Cap

lemma sqcap (a : ℝ) (h : 0 < a) (hu : a ≤ 14/10) : a^2 < 2 := by
  have h1 := pow_le_pow_left₀ h.le hu 2
  linarith

lemma rootfacts (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 10202/10000*a*b*c ≤ root a b c) :
    0 < root a b c ∧ (root a b c)^2 = Q (a^2) (b^2) (c^2) := by
  have hr : 0 < root a b c := lt_of_lt_of_le (by positivity) hp
  exact ⟨hr, Real.sq_sqrt (Real.sqrt_pos.mp hr).le⟩

lemma turn (x y z r : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x < 2) (hy' : y < 2) (hz' : z < 2)
    (hr : 0 < r) (he : r^2 = Q x y z) :
    (theta x y z = small x y z r + Real.pi/2 + Real.arctan (ratio x y z r)) ∧
    (theta y z x = small y z x r + Real.pi/2 + Real.arctan (ratio y z x r)) ∧
    (theta z x y = small z x y r + Real.pi/2 + Real.arctan (ratio z x y r)) := by
  refine ⟨angle_change _ _ _ _ hx hy hz hx' hy' hz' hr he,
    angle_change _ _ _ _ hy hz hx hy' hz' hx' hr ?_,
    angle_change _ _ _ _ hz hx hy hz' hx' hy' hr ?_⟩ <;> rw [he] <;> unfold Q <;> ring

set_option maxHeartbeats 1200000 in
lemma grid_pass (m : ℕ) (atB : Bool) (a b c r t : ℝ)
    (hr : 0 < r) (he : r^2 = Q (a^2) (b^2) (c^2)) (hm : Mark m atB a t)
    (e : Cell) (lo hi M : ℕ) (hw : Within e a b c)
    (hl : 0 < lo) (hb : val lo ≤ r) (hu : e.c^2 ≤ e.A^2+e.B^2 ∨ r ≤ val hi)
    (hM : poleTest m e.A M = true) (hh : passed m e lo hi M = true) :
    Fair m atB a b c r t := by
  have ha := hw.pos.trans_le hw.la
  have hB := ha.trans_le hw.ab
  have hc := hB.trans_le hw.bc
  have capC := hw.uc.trans hw.cap
  have capB := hw.bc.trans capC
  have capA := hw.ab.trans capB
  have sa := sqcap a ha capA
  have sb := sqcap b hB capB
  have sc := sqcap c hc capC
  have la := pow_le_pow_left₀ (grid_nonneg _) hw.la 2
  have lb := pow_le_pow_left₀ (grid_nonneg _) hw.lb 2
  have lc := pow_le_pow_left₀ (grid_nonneg _) hw.lc 2
  have ua := pow_le_pow_left₀ ha.le hw.ua 2
  have ub := pow_le_pow_left₀ hB.le hw.ub 2
  have uc := pow_le_pow_left₀ hc.le hw.uc 2
  have ht : 0 < 8-a^2-b^2-c^2 := by linarith only [sa,sb,sc]
  obtain ⟨ha',hb',hc'⟩ := turn _ _ _ _ (by positivity) (by positivity) (by positivity)
    sa sb sc hr he
  let h := low7 (lo*S) (8*S^2-e.a^2-e.b^2-e.c^2)
  have hv := grid_small _ _ _ _ _ _ _ _ la lb lc ht hb
  have hs : val h ≤ small (a^2) (b^2) (c^2) r :=
    (below_low7 _ _ hv.1).trans (Real.arctan_le_arctan_iff.mpr hv.2)
  have hs' : val h ≤ small (b^2) (c^2) (a^2) r := by
    rw [small,show 8-b^2-c^2-a^2=8-a^2-b^2-c^2 by ring]
    exact hs
  have hs'' : val h ≤ small (c^2) (a^2) (b^2) r := by
    rw [small,show 8-c^2-a^2-b^2=8-a^2-b^2-c^2 by ring]
    exact hs
  have nA := grid_ratio_high _ _ _ _ _ _ _ _ hr la ub uc hl hb
  have nB := grid_ratio_high _ _ _ _ _ _ _ _ hr lb uc ua hl hb
  rw [Nat.add_comm (e.C^2) (e.A^2)] at nB
  have nC := grid_ratio_high _ _ _ _ _ _ _ _ hr lc ua ub hl hb
  have pC := grid_ratio_low _ _ _ _ _ _ _ _ hr lc ua ub hu
  have hA := hold_part _ _ 0 _ _ _ _ _ _ _ hw.la hw.ua hs
    (by rw [grid_zero]; exact le_max_right _ _) nA ha'
  have hB' := hold_part _ _ 0 _ _ _ _ _ _ _ hw.lb hw.ub hs'
    (by rw [grid_zero]; exact le_max_right _ _) nB hb'
  have hC := hold_part _ _ _ _ _ _ _ _ _ _ hw.lc hw.uc hs'' pC nC hc'
  have hr' := pole_fee m atB a t e.A M ha hw.ua hm hM
  refine pay_fair _ _ _ _ _ _ _ _ _ _ _ _ ?_ hs hA hB' hC hr'
  simp only [passed,Bool.and_eq_true] at hh
  cases atB with
  | false => exact hh.1
  | true =>
    have q := hh.2
    rw [if_pos (hm.1 rfl)] at q
    exact q

lemma certified_leaf (m : ℕ) (atB : Bool) (a b c t : ℝ) (hm : Mark m atB a t)
    (hp : 10202/10000*a*b*c ≤ root a b c)
    (e : Cell) (lo hi M : ℕ) (hw : Within e a b c) (hv : valid m e lo hi M = true) :
    Fair m atB a b c (root a b c) t := by
  have ha := hw.pos.trans_le hw.la
  have hb := ha.trans_le hw.ab
  have hc := hb.trans_le hw.bc
  obtain ⟨hr,he⟩ := rootfacts a b c ha hb hc hp
  have harea : root a b c ^ 2 = area (a^2) (b^2) (c^2) := by
    rw [he]
    unfold area Q
    ring
  by_cases h0 : lo = 0
  · simp only [valid, if_pos h0,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact (exclude_bound _ _ _ _ _ hr hw harea hp _ hv.1 hv.2).elim
  simp only [valid, if_neg h0,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨_,hl⟩,hu⟩,hM⟩,hh⟩ := hv
  exact grid_pass _ _ _ _ _ _ _ hr he hm e lo hi M hw (Nat.pos_of_ne_zero h0)
    (bottom_bound _ _ _ _ _ hr hw harea hp _ hl)
    (hu.imp_right (top_bound _ _ _ _ _ hr hw harea _)) hM hh

end Cap

namespace Cap

lemma dv_val_le {a b : ℕ} : val a ≤ val b ↔ a ≤ b := by
  unfold val
  rw [div_le_div_iff_of_pos_right (by norm_num : 0 < (100000000 : ℝ)), Nat.cast_le]

lemma dv_val_max (a b : ℕ) : val (max a b) = max (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (dv_val_le.mpr h)]
  · rw [max_eq_left h, max_eq_left (dv_val_le.mpr h)]

lemma dv_val_min (a b : ℕ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (dv_val_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (dv_val_le.mpr h)]

lemma dv_mid {lo hi : ℕ} (h : val lo ≤ val hi) :
    val lo ≤ val ((lo+hi)/2) ∧ val ((lo+hi)/2) ≤ val hi := by
  have hle := dv_val_le.mp h
  constructor <;> apply dv_val_le.mpr <;> omega

lemma cover_cut (e : Cell) (a b c : ℝ) (h : Within e a b c) (j : ℕ) :
    Within (cut e j false) a b c ∨ Within (cut e j true) a b c := by
  by_cases h0 : j = 0
  · simp [cut, h0]
    let m := (e.a + e.A)/2
    have hm : val e.a ≤ val m ∧ val m ≤ val e.A := dv_mid (h.la.trans h.ua)
    by_cases ha : a ≤ val m
    · exact Or.inl ⟨h.la, h.lb, h.lc, ha, h.ub, h.uc, h.ab, h.bc, h.pos,
        h.lowAB, h.lowBC, hm.2.trans h.highAB, h.highBC, h.cap⟩
    · have ham : val m ≤ a := le_of_not_ge ha
      right
      refine ⟨ham, ?_, ?_, h.ua, h.ub, h.uc, h.ab, h.bc, h.pos.trans_le hm.1,
        ?_, ?_, h.highAB, h.highBC, h.cap⟩
      · rw [dv_val_max]
        exact max_le (ham.trans h.ab) h.lb
      · rw [dv_val_max]
        exact max_le (ham.trans (h.ab.trans h.bc)) h.lc
      · rw [dv_val_max]
        exact le_max_left _ _
      · simp only [dv_val_max]
        exact max_le_max le_rfl h.lowBC
  · by_cases h1 : j = 1
    · simp [cut, h1]
      let m := (e.b + e.B)/2
      have hm : val e.b ≤ val m ∧ val m ≤ val e.B := dv_mid (h.lb.trans h.ub)
      by_cases hb : b ≤ val m
      · left
        refine ⟨h.la, h.lb, h.lc, ?_, hb, h.uc, h.ab, h.bc, h.pos,
          h.lowAB, h.lowBC, ?_, hm.2.trans h.highBC, h.cap⟩
        · rw [dv_val_min]
          exact le_min h.ua (h.ab.trans hb)
        · rw [dv_val_min]
          exact min_le_right _ _
      · have hbm : val m ≤ b := le_of_not_ge hb
        right
        refine ⟨h.la, hbm, ?_, h.ua, h.ub, h.uc, h.ab, h.bc, h.pos,
          h.lowAB.trans hm.1, ?_, h.highAB, h.highBC, h.cap⟩
        · rw [dv_val_max]
          exact max_le (hbm.trans h.bc) h.lc
        · rw [dv_val_max]
          exact le_max_left _ _
    · simp [cut, h0, h1]
      let m := (e.c + e.C)/2
      have hm : val e.c ≤ val m ∧ val m ≤ val e.C := dv_mid (h.lc.trans h.uc)
      by_cases hc : c ≤ val m
      · left
        refine ⟨h.la, h.lb, h.lc, ?_, ?_, hc, h.ab, h.bc, h.pos,
          h.lowAB, h.lowBC, ?_, ?_, hm.2.trans h.cap⟩
        · rw [dv_val_min]
          exact le_min h.ua (h.ab.trans (h.bc.trans hc))
        · rw [dv_val_min]
          exact le_min h.ub (h.bc.trans hc)
        · simp only [dv_val_min]
          exact min_le_min h.highAB le_rfl
        · rw [dv_val_min]
          exact min_le_right _ _
      · exact Or.inr ⟨h.la, h.lb, le_of_not_ge hc, h.ua, h.ub, h.uc, h.ab, h.bc,
          h.pos, h.lowAB, h.lowBC.trans hm.1, h.highAB, h.highBC, h.cap⟩

lemma dv_zero_tree (m n : ℕ) (e : Cell) : readTree m n e 0 = 0 := by
  cases n <;> rfl

lemma cover_tree (m : ℕ) (a b c r t : ℝ) (atB : Bool)
    (leaf : ∀ (e : Cell) (lo hi M : ℕ), Within e a b c → valid m e lo hi M = true →
      Fair m atB a b c r t)
    (e : Cell) (he : Within e a b c) (hc : Covered m e) : Fair m atB a b c r t := by
  by_contra hbad
  have hz : ∀ (n : ℕ) (cell : Cell), Within cell a b c → ∀ bits, readTree m n cell bits = 0 := by
    intro n
    induction n with
    | zero => intro cell _ bits; rfl
    | succ n ih =>
      intro cell hw bits
      rw [readTree]
      by_cases h0 : bits = 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        by_cases h3 : bits % 4 = 3
        · rw [if_pos h3]
          have hv : valid m cell (bits/4%2^29) (bits/2^31%2^29) (bits/2^60%2^29) ≠ true := by
            intro hvalid
            exact hbad (leaf cell _ _ _ hw hvalid)
          rw [if_neg hv]
        · rw [if_neg h3]
          rcases cover_cut cell a b c hw (bits % 4) with hl | hr
          · change readTree m n (cut cell (bits%4) true)
              (readTree m n (cut cell (bits%4) false) (bits/4)) = 0
            rw [ih _ hl]
            exact dv_zero_tree _ _ _
          · exact ih _ hr _
  revert he
  induction hc with
  | checked n cell bits ok =>
    intro hw
    exact Nat.zero_ne_one ((hz n cell hw bits).symm.trans ok)
  | branch cell j _ _ ihl ihr =>
    intro hw
    exact (cover_cut cell a b c hw j).elim ihl ihr

end Cap

namespace Cap

def w0_1 := initial 0
def w0_2 := cut w0_1 0 false
def w0_3 := cut w0_2 1 false
def w0_4 := cut w0_3 2 false
def w0_5 := cut w0_4 0 false
def w0_6 := cut w0_5 1 false
def w0_7 := cut w0_6 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_7 : Block 0 w0_7 :=
  ⟨36,0x400000000000001329d04d60000000000000097c3e06b000000000000004bf1e9e38000000000000025c7b82ec000000000000012f451aa6000000000000009738b757000000000000004b685905a0000000000000025c9a0f6c000000000000012d87dac600000000000000969d9eab000000000000004b31d499c920000000000000025d05df8c000000000000012dcfd2d6000000000000009689185f0000000000000012d22c0fe0000000000000096357bd7000000000000004b40da4b8000000000000025948753c000000000000012c464dc680000000000000096378287000000000000004b04ce578000000000000025802281c000000000000012bb8cee724800000000000000963e1aef000000000000004b0934418000000000000025795839c000000000000004af3be8b800000000000002578c8b9c000000000000012b767277000000000000002578e974c000000000000012b6d90be00000000000000256eefb6c000000000000012b4b44e60000000000000095a36cef000000000000004ac7dad9c9200000000000000256f581ec000000000000012b4f9e9e000000000000009591e8370000000000000012b24e12e0000000000000095915b9b000000000000004abe5dc5c0000000000000095917d2b000000000000004abdd1dd800000000000000957cdd73000000000000004ab9024d80000000000000255c5e43c000000000000012ace703724800000000000000957d454f000000000000004ab94789800000000000002559f0d1c000000000000004ab3f2c5800000000000002559e81ec000000000000012aba4ccf000000000000002559ea3ec000000000000012ab9c1fe0000000000000025574bbbc000000000000012aaf9fa6000000000000009557ad2b000000000000004aa939edc920000000000000025575235c000000000000012aafe4b600000000000000955296770000000000000012aa53e160000000000000095528dcf000000000000004aa6a32dc00000000000000954fd523000000000000004aa69a87c00000000000000954d487f000000000000004aa54e21800000000000002552a4e7c000000000000012a8fe1a724800000000000000954d4ef3000000000000004aa6a43f800000000000002551fe5cd000000000000004aa5515b800000000000002551fdd2c000000000000012a8a994e8000000000000009547fb97000000000000004aa2a87b800000000000002551545fc000000000000012a87f86e000000000000009542a723448000000000000012a8aa63e000000000000009543fe5f000000000000004aa154a58000000000000009542a9cf000000000000004aa0aa7780000000000000255054f6c000000000000012a82aa26000000000000009540004324000000000000004aa0aabb8000000000000025500031c000000000000012a81560e00000000000000953f56530000000000000012a8001d600000000000000953f5697000000000000004a9f5627a400000000000000953f56b7000000000000004a9f563780000000000000254fab1dc000000000000012a7caeae00000000000000953e02334000000000000004a9f2baf80000000000000254f808fc000000000000012a7b5a3e00000000000000953dd7b3000000000000004a9ed69180000000000000254f5601d24924924924924924,by decide +kernel⟩
def w0_8 := cut w0_6 2 true
def w0_9 := cut w0_8 0 false
def w0_10 := cut w0_9 1 false
def w0_11 := cut w0_10 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_11 : Block 0 w0_11 :=
  ⟨5,0x1000000000000004c6ef1518000000000000025ff1f20c0000000000000130898fce000000000000009750961f0000000000000013005e4e6000000000000009720bdbb24,by decide +kernel⟩
def w0_12 := cut w0_10 2 true
def w0_13 := cut w0_12 0 false
def w0_14 := cut w0_13 1 false
def w0_15 := cut w0_14 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_15 : Block 0 w0_15 :=
  ⟨17,0x40000000000000131d2e92e00000000000000985e816300000000000000130c94bcf000000000000002617524dc00000000000001302f4ba68000000000000026054fc6c000000000000012f9eedb60000000000000097fb356b000000000000004bebd61f920000000000000025f74c8ae000000000000004be852a38000000000000025f638afe000000000000004bd6516f8000000000000025eb0339c000000000000012f10944600000000000000978d802b90000000000000012fb12a460000000000000097b59e1f4000000000000012f6a0836000000000000009792045b000000000000004bcaeccbc90000000000000025e2251fc000000000000012f1b97170000000000000025dd9b23c000000000000012ec85da60000000000000025def51fc000000000000012ed38fae40000000000000097644143000000000000004ba900078000000000000025d48128c000000000000012e7f767e0000000000000025d54031c000000000000012e85a0d648000000000000009769da87000000000000004babe5678000000000000025d69b16e000000000000004babe7b78000000000000025d16dfac000000000000004bad38838000000000000025d21c85c924000000000000004bc9285f8000000000000025e589bfe000000000000004bc044e38000000000000025dbab54c000000000000004bc247a58000000000000025e11a2ec000000000000012ee5c48690000000000000025dbb011c000000000000012eb9c26600000000000000975f29af8000000000000012eb9cbc600000000000000974aff5b0000000000000012ebe5cd600000000000000974d600f24000000000000004bb97ab98000000000000025d8518bc000000000000012ec66e1f0000000000000025d852bcc000000000000012eb0e01e00000000000000974f94934000000000000004bb19ded8000000000000025d69b35c000000000000012ea33a86924920000000000000025f79c33c000000000000012f77c78e0000000000000097bb45af000000000000004bcc81558000000000000025e6e094e4000000000000004bcead9bc0000000000000097995117000000000000004bcde8e1c000000000000009787e7df000000000000004bc3e0678000000000000025dd9a5dd0000000000000012ef28b7f0000000000000025dd9f3ac000000000000012ec9f956000000000000009766975b8000000000000012eca02fe00000000000000975c3e3b000000000000004ba9bd3da0000000000000025d9a70dc000000000000012ebbc93e0000000000000097552c93000000000000004baafac7c920000000000000025de565cc000000000000012ee1662e00000000000000976807770000000000000012ed29aa70000000000000025da0316c000000000000012ebec0a6000000000000009756b3e7000000000000004bb007c18000000000000025d5d9e8c90000000000000012eb021972480000000000000097594397924,by decide +kernel⟩
def w0_16 := cut w0_14 2 true
def w0_17 := cut w0_16 0 false
def w0_18 := cut w0_17 1 false
def w0_19 := cut w0_18 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_19 : Block 0 w0_19 :=
  ⟨13,0x1000000000000004bdbe0378000000000000025f16872e000000000000004bc917258000000000000025e46817c000000000000012ed885c60000000000000097745edb90000000000000012f41b6160000000000000097a0491b000000000000004bbdde498000000000000025e097d2e48000000000000012ed91276000000000000009774a6378000000000000012eb3299e00000000000000974689d30000000000000012ec3cc9e00000000000000974f100b2000000000000004ba34da18000000000000025cce2bfc000000000000012e70025f0000000000000025cce3d4c000000000000012e5406060000000000000097207553000000000000004b916205c8000000000000009738058b000000000000004b9743558000000000000025c9419dd24000000000000004ba790dd8000000000000025cf11aac000000000000012e80b7b70000000000000025cf12c2c000000000000012e65b2f600000000000000972966a74000000000000004ba030218000000000000025cdbef8c000000000000012e5b2c9e924800000000000000977c04ef000000000000004bc15453c0000000000000097697897000000000000004bab6b0d80000000000000097704ef3000000000000004baeefa590000000000000025d5ba01c000000000000012e88825e000000000000009747f70f8000000000000012e888b3e00000000000000973195db0000000000000012e8ff71600000000000000973565b724000000000000004baef8bd8000000000000025d2df79c000000000000012e9704d6000000000000009739064b0000000000000012e9db54600000000000000973c780324924,by decide +kernel⟩
def w0_20 := cut w0_18 2 true
def w0_21 := cut w0_20 0 false
def w0_22 := cut w0_21 1 false
def w0_23 := cut w0_22 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_23 : Block 0 w0_23 :=
  ⟨14,0x8000000000000025d681c2c000000000000012ec7554f0000000000000025d1a9a6c000000000000012e8d09360000000000000097332f274000000000000004ba8405f8000000000000025d4178ec000000000000012e7a801690000000000000025ccd004c000000000000012e5308360000000000000097297ba7000000000000004b8fe12da0000000000000025cbace9c000000000000012e49ff96400000000000000971fc68b000000000000004b8b01998000000000000025c62bd1e000000000000004b8b02218000000000000025c4485cc000000000000012e187c7e00000000000000970cec3790000000000000012e2eb7c60000000000000097127ad7000000000000004b893d8b8000000000000025c36658c48000000000000012e3160ae000000000000009713d10b000000000000004b8778ab8000000000000025c41186e490000000000000012e4a080e00000000000000971b4ea3000000000000004b8ef0abc00000000000000971b4fb3000000000000004b88cbd9800000000000000971c9aa3000000000000004b89730d90000000000000025c77899c000000000000012e321426000000000000009714315b4924000000000000004b9ea89b8000000000000025ca82afc000000000000012e5dc7570000000000000025ca83c0c000000000000012e40cee6000000000000009716be63000000000000004b8c0017c0000000000000097193ed790000000000000012e5dcfee0000000000000097254e17000000000000004b8dd9638000000000000025c78690e4924,by decide +kernel⟩
def w0_24 := cut w0_22 2 true
def w0_25 := cut w0_24 0 false
def w0_26 := cut w0_25 1 false
def w0_27 := cut w0_26 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_27 : Block 0 w0_27 :=
  ⟨14,0x8000000000000025ca190cc000000000000012e3d182e00000000000000971e83c7000000000000004b8a5713a0000000000000025c9086fc000000000000012e4832b600000000000000971a51f748000000000000012e29648e00000000000000970fc11b0000000171c74bcb85694da0000000000000097129d0b000000000000004b86d90fb00000000b8b100c5c2b4e8c00000005c44cb22e0bc53e00000002e171979705e2db0000000170914dcb81b50980000000b834e6e5c03c4ad000000005c311422e0d39b600000002e139b31704248300000001706f990b80d60980000000b83ab065c0824de49000000005c5e2ab2e188a0e00000002e253e4170755cf0000000170db328b83ab0580000000b859e505c13789c00000005c1ec952e04cc4e00000002e101cd9702c2e3800000005c2317e2e0b2e0e00000002e0f15097031f6b2448000000000000012e1b664e00000002e281081708c5bb000000000000004b851933c00000002e1e3c21708c5f70000000170ca868b83277b80000000b8490ba5c0f5f6c00000005c25f2e2e08679700000000b8519545c1c18ec00000005c23de92e091f064800000002e210b7970a32a70000000170e10f8b83de4580000000b8546a85c15194c00000005c2b9f22e0b42e700000000b85ce0c5c21c8bc00000005c298622e0bf8b64924800000000000000971a561f000000000000004b8ab6058000000000000025c4212bd000000000000004b8c17178000000000000025c4d296d8000000000000012e210b7600000000000000970b9bdb00000001711385cb85ce0b80000000b8762045c249b8c00000005c2fd7d2e0d631e00000002e189f397070bdf90000000000000012e189f36000000000000009709dad70000000170ca914b83b2fb80000000b86812a5c1eff7e490000000000000012e23d45e00000000000000970d0213000000000000004b8681298000000000000025c2a37fc000000000000012e10331e000000000000009708730f8000000000000012e1680ce000000000000009708cc5b2448000000000000012e2696ce00000000000000970e6513000000000000004b87e26fc00000000000000970e6553000000000000004b85f8f18000000000000025c25f95c000000000000012e13ae0f0000000000000025c28be0e4000000000000004b87e28d8000000000000025c354a3c000000000000012e15bfc600000000000000970b8f77924924,by decide +kernel⟩
def w0_28 := cut w0_26 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_28 : Block 0 w0_28 :=
  ⟨13,0x8000000000000025c72e76c00000005cd990a2e258a1600000002e590289712bcdb00000001722a4ecb846529a0000000000000025c630abc000000000000012e3174de00000002e50c00970ed66f4800000005c8aa452e119cc600000002e2b94e1703cecf00000001710d378b7f68e7a00000002e318561706df1700000001713cf58b80f2dfb00000000b852b305bfb4b5c00000005c156a92df3a6a600000002dff32216f9d38f000000016fd19f0b7ba9c180000000b7d4d5a5bd34d6d000000005c0179d2df5356600000002dfbbf996f81b1f000000016fb6104b7acdb3a4800000002e17b6197005e7300000001706e124b7db06380000000b80f3625bed840c00000005bfda412df1c3c600000002df84d016f662a3000000016fceb28b7b9483c8900000000b876d445c079b0c00000005c219152df9d5d600000002e13c8816fe71bf800000005c0daf22df9d64e00000002e01dde16fa6cef000000016fdaefcb7bf74b80000000b7f38fe5be2cd5e400000001704ed80b7f38fd80000000b8138c85befd2ac00000005bfcd0b2df2ee7e00000002dffeb096fa3a579249000000005ca190d2e1db50e00000002e375bd1709e22f00000001716be24b82763ba00000002e3d183170cd82b000000017199fe8b83f309b00000000b882aae5c13b5fc00000005c2d8382dffea8e00000002e0b5a496fff5830000000170331a8b7ebc8f80000000b805b085bebf26d000000005c19afd2e016c1e00000002e07e1d96fe3a1b0000000170175c4b7ddf05a4800000002e2399d97066bf30000000170cda3cb80bac380000000b83f38e5c05d70c00000005c15b3f2dfdf48e00000002e0469596fc7eab00000001702f2bcb7e9f3bc8900000000b8a59245c1f9c6c00000005c394152e05e4fe00000002e1f86597046c33800000005c257c02e05e57600000002e0dcb91700782700000001703b000b7efeb980000000b8236385bfaee6e40000000170ad3a4b82363780000000b842da85c07cafc00000005c14a042dfef1e600000002e0bc5b97003577924924,by decide +kernel⟩
theorem r0_26 : Covered 0 w0_26 := .branch w0_26 2 r0_27.cover r0_28.cover
def w0_29 := cut w0_25 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_29 : Block 0 w0_29 :=
  ⟨4,0x1000000000000004b9848d58000000000000025cc1c2ac000000000000012e3952de800000000000000973c02d3000000000000004b9df0a78000000000000025ca14e1d2,by decide +kernel⟩
theorem r0_25 : Covered 0 w0_25 := .branch w0_25 1 r0_26 r0_29.cover
def w0_30 := cut w0_24 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_30 : Block 0 w0_30 :=
  ⟨2,0x1000000000000004ba2312f8000000000000025d3e6b5e,by decide +kernel⟩
theorem r0_24 : Covered 0 w0_24 := .branch w0_24 0 r0_25 r0_30.cover
theorem r0_22 : Covered 0 w0_22 := .branch w0_22 2 r0_23.cover r0_24
def w0_31 := cut w0_21 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_31 : Block 0 w0_31 :=
  ⟨5,0x4000000000000012ed77a3e00000000000000976b373b000000000000004ba210058000000000000025d3d5e0e4000000000000004bc041658000000000000025dffe39c000000000000012eb3856e000000000000009763655392,by decide +kernel⟩
theorem r0_21 : Covered 0 w0_21 := .branch w0_21 1 r0_22 r0_31.cover
def w0_32 := cut w0_20 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_32 : Block 0 w0_32 :=
  ⟨2,0x1000000000000004bc97ea18000000000000025e9b9f8e,by decide +kernel⟩
theorem r0_20 : Covered 0 w0_20 := .branch w0_20 0 r0_21 r0_32.cover
theorem r0_18 : Covered 0 w0_18 := .branch w0_18 2 r0_19.cover r0_20
def w0_33 := cut w0_17 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_33 : Block 0 w0_33 :=
  ⟨5,0x20000000000000097e0668f000000000000004bef200b8000000000000025e47bbfc000000000000012f4ba3372000000000000002612a225c000000000000013003b0768000000000000025ffe46dc000000000000012f6d443e0000000000000097c47b6f92,by decide +kernel⟩
theorem r0_17 : Covered 0 w0_17 := .branch w0_17 1 r0_18 r0_33.cover
def w0_34 := cut w0_16 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_34 : Block 0 w0_34 :=
  ⟨3,0x80000000000000260b5cdac0000000000000131b8e43600000000000000984bb0ab2,by decide +kernel⟩
theorem r0_16 : Covered 0 w0_16 := .branch w0_16 0 r0_17 r0_34.cover
theorem r0_14 : Covered 0 w0_14 := .branch w0_14 2 r0_15.cover r0_16
def w0_35 := cut w0_13 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_35 : Block 0 w0_35 :=
  ⟨6,0x800000000000002654d8c3c00000000000001318691ae80000000000000262e8e09c0000000000000130522576000000000000009891cf83000000000000004c2387f792000000000000002638e835c0000000000000131b112260000000000000098a18c93000000000000004c2cd01f800000000000000985f421792,by decide +kernel⟩
theorem r0_13 : Covered 0 w0_13 := .branch w0_13 1 r0_14 r0_35.cover
def w0_36 := cut w0_12 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_36 : Block 0 w0_36 :=
  ⟨3,0x80000000000000269d8229c0000000000000132b021fe000000000000002658c0b8e,by decide +kernel⟩
theorem r0_12 : Covered 0 w0_12 := .branch w0_12 0 r0_13 r0_36.cover
theorem r0_10 : Covered 0 w0_10 := .branch w0_10 2 r0_11.cover r0_12
def w0_37 := cut w0_9 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_37 : Block 0 w0_37 :=
  ⟨6,0x2000000000000009b2b9947000000000000004d38875d8000000000000026948e67e400000000000001349115ce000000000000009a22095380000000000000133bb609e000000000000009945525b000000000000001329866e72000000000000002630af06e,by decide +kernel⟩
theorem r0_9 : Covered 0 w0_9 := .branch w0_9 1 r0_10 r0_37.cover
def w0_38 := cut w0_8 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_38 : Block 0 w0_38 :=
  ⟨2,0x1000000000000004da2692780000000000000269fd48ee,by decide +kernel⟩
theorem r0_8 : Covered 0 w0_8 := .branch w0_8 0 r0_9 r0_38.cover
theorem r0_6 : Covered 0 w0_6 := .branch w0_6 2 r0_7.cover r0_8
def w0_39 := cut w0_5 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_39 : Block 0 w0_39 :=
  ⟨5,0x80000000000000278be251c0000000000000137cdc2c6800000000000002749254cc0000000000000139dee506000000000000009c08db474000000000000004d6fa537800000000000002681f05ae4,by decide +kernel⟩
theorem r0_5 : Covered 0 w0_5 := .branch w0_5 1 r0_6 r0_39.cover
def w0_40 := cut w0_4 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_40 : Block 0 w0_40 :=
  ⟨3,0x8000000000000028660411c00000000000001401baa0e000000000000009d766d634,by decide +kernel⟩
theorem r0_4 : Covered 0 w0_4 := .branch w0_4 0 r0_5 r0_40.cover
def w0_41 := cut w0_3 2 true
def w0_42 := cut w0_41 0 false
def w0_43 := cut w0_42 1 false
def w0_44 := cut w0_43 2 false
def w0_45 := cut w0_44 0 false
def w0_46 := cut w0_45 1 false
def w0_47 := cut w0_46 2 false
def w0_48 := cut w0_47 0 false
def w0_49 := cut w0_48 1 false
def w0_50 := cut w0_49 2 false
def w0_51 := cut w0_50 0 false
def w0_52 := cut w0_51 1 false
def w0_53 := cut w0_52 2 false
def w0_54 := cut w0_53 0 false
def w0_55 := cut w0_54 1 false
def w0_56 := cut w0_55 2 false
def w0_57 := cut w0_56 0 false
def w0_58 := cut w0_57 1 false
def w0_59 := cut w0_58 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_59 : Block 0 w0_59 :=
  ⟨13,0x80000000ba231305c40f48c00000005caa2b92e0c561600000002e41168970622fb0000000171691f4b7e097da00000000b9848d65c324aac00000005c9a81f2e19150e00000002e396b7970289574800000005c5a5832df82df600000002e12cb196f708af000000017045ff4b78fe73a00000002e1925596fa4e4b0000000170790c4b7aa31fb00000000b7edcd05bc7f79c00000005be2bcc2dd9df3600000002de5a3096ecefd7000000016f04b04b75343180000000b76e2305b9f833d000000005bce9112ddb88be00000002de23c796eb3d63000000016ee9814b745b23a4800000002dfeb1c96f3a443000000016fa5050b774beb80000000b7aa3a05bba604c00000005bcb0892dd8231600000002dded5d96e98ae7000000016f03cecb752f57c8900000000b8146b05bd51cfc00000005befb852de0795e00000002dfb11016f1de27800000005bdb9b82de079d600000002de8c5616edb753000000016f10e14b7598cf80000000b78ef325bb00ede4000000016f88324b78ef3180000000b7afff25bbd66ec00000005bcab782dd9a9e600000002de6f9096eda55b9249000000005c72e772e051abe00000002e1f64f96fd867b0000000170ab440b7c410fa00000002e258a19700b14b0000000170dca74b7dd851b00000000b8211505be20c8c00000005bfc7e62de6f88e00000002df2a0096f37c83000000016f6cd3cb787c6380000000b7a25285bb9d3ad000000005be87042de8949e00000002def33796f1c70b000000016f51748b77a1d3a4800000002e0b69116fa1c0f00000001700b354b7a8b8580000000b7dd8d45bd45d1c00000005be4c0f2de528f600000002debc6d96f0118b000000016f6aeb8b786f4dc8900000000b8467325beec69c00000005c090f02ded5cf600000002e07a1b16f8428f800000005bf50fa2ded5d6e00000002df586d16f42cd3000000016f7792cb78d56980000000b7c21665bc9d8de4000000016fed2d8b7c216580000000b7e29a25bd7075c00000005be42e72de6817e00000002df3a7216f40a77924924,by decide +kernel⟩
def w0_60 := cut w0_58 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_60 : Block 0 w0_60 :=
  ⟨13,0x1000000017320654b81750980000000b9c2cec5c26ba9e0000000171dde78b7c5d0980000000b89e0c45be2c88c00000005c26aa82ddd080e800000002e489ea96ff8db30000000171a4120b7fc2d780000000b881c8a5bd59add200000001709aea8b7743fb80000000b7e155a5ba5aaac00000005bdc58c2dc89f9680000000b7fc6da5bb39a8c00000005be9f3c2dcf9f26c00000002de08b996e450c7000000016eb2c5cb6f99b180000000b7299025b7cce6c00000005b8a8fe2db42ae600000000b7309325b80572c00000005b8e1352db5f12e4800000002de400596e61263000000016ece8a0b707b7380000000b73e8485b83dc7c00000005b950fd2dbcd21e00000002dc3af316dbdadf000000016e2b734b6e5e25c8900000000b7ab5585b9f423c00000005bba85f2dc56dee00000002de0add96e4739b800000005ba62d42dc56e6600000002dcdff496e02a17000000016e395f4b6ece6b80000000b7239ec5b79f22e4000000016eb42a0b7239eb80000000b745bf45b879ebc00000005b954382dbeb6c600000002dcc5a196e0395f9249000000005c40f492dead55e00000002e05c6416f054eb000000016fdd61cb75a0d1a00000002e0c56196f3b5970000000170121c4b775307b00000000b7b8d6c5bad0a7c00000005bc823d2dcc59a600000002dd83a096e62d0b000000016e992c4b71d0eb80000000b7384325b8459fd000000005bb3da32dce10c600000002dd4d9896e47da3000000016e7e2dcb70f961a4800000002df18f396ecf68b000000016f3b798b73f14f80000000b7753885b9f8b6c00000005bb078e2dcab12e00000002dd178f96e2ce2f000000016e99540b71d461c8900000000b7e0b7e5bba9c3c00000005bd58b52dd32a0600000002dee15696eb4403800000005bc150b2dd32a7e00000002ddb98916e70beb000000016ea6d2cb72413b80000000b75a2205b956d4e4000000016f1fde8b75a21f80000000b77bb785ba2ef6c00000005bb069e2dcc66ae00000002dd9dfb16e70a7f924924,by decide +kernel⟩
theorem r0_58 : Covered 0 w0_58 := .branch w0_58 2 r0_59.cover r0_60.cover
def w0_61 := cut w0_57 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_61 : Block 0 w0_61 :=
  ⟨5,0x80000000bb013b65c5cdf2c00000005d30aee2e2e2f9600000002e63ec41702da27000000017384984b84cf4dc80000000000000097244f53000000000000004b92176780000000ba228e65c40b3dd2,by decide +kernel⟩
theorem r0_57 : Covered 0 w0_57 := .branch w0_57 1 r0_58 r0_61.cover
def w0_62 := cut w0_56 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_62 : Block 0 w0_62 :=
  ⟨2,0x1000000000000004b95bea98000000000000025ce1675e,by decide +kernel⟩
theorem r0_56 : Covered 0 w0_56 := .branch w0_56 0 r0_57 r0_62.cover
def w0_63 := cut w0_55 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_63 : Block 0 w0_63 :=
  ⟨16,0x200000002ede38a970f38030000000177be3f4b8ee463c00000002e8d06216fa78b7000000017321250b7d2cdb80000000b8b46405b96829c00000005c76e3d2dda85b7200000000ba9e0065c251c0c00000005cfe29c2e124f0600000002e495cc16f4accf0000000172b6d40b7def87c900000000b8b4e1a5b96c03c00000005c772322ddaa4cf00000000b80fdea5b6d097c00000005bde89a2db6755e00000002dda9cf96d0ce734000000017094704b717a2f80000000b7f7e7a5b8bb27c00000005bd2e222db12056900000000b76a9345b43490c00000005b7c89e2d972be600000002db3de416c65be7400000005b8bd182d9f03c600000002dbb89f16ca4bcf6000000016d2c80cb632e6d80000000b66c7d05b04811c00000005b1d68c2d77c62e00000002d90ad396bce2679000000005b52e902d90ad3600000002d9f07a16c31c07000000016ca4cc8b618e1f80000000b63d8545b01fa6c00000005b145192d7bc1a68900000000b6c4a025b29331c00000005b45d1c2d8a285600000002da6c3096c708bf800000005b30fd82d8a28c600000002d9348816c277bf000000016c708f8b5fed7ba00000000b6717365b1c23dc00000005b2e5122d88daa600000002d91f3f96c1d1834924000000016f4bc78b6c4a0180000000b735c185b4d7e5c00000005b8632c2d9c5ae680000000b7536fc5b5cbc7c00000005b951962da401d6c00000002db4f7316ce2e6b000000016d54b10b647ce180000000b6792505b23e7ec00000005b322be2d87890600000000b680cf65b27c4ac00000005b360312d89795e4800000002db8bf496d019eb000000016d73110b65739d80000000b6900f25b2b9ddc00000005b3da6d2d909b8e00000002d99a2c16c5b3f344800000005b8074c2da403c600000002db227116ccd127000000016daf27cb675bc5c00000002da7cca16ccd15f000000016d14f1cb651c5780000000b675be25b1e7f5d000000005b571ce2d9d6f8600000002da662016cc200b000000016d09aa0b64c417a4924800000002e497ca96f4bc770000000172b7d54b7df76dc00000002e20b5a96ea6df7000000017061ff8b75331180000000b7df5725b80653d000000005c5cdf32de35f5e00000002e1a17f96f1a7cb00000001702e610b73b535a400000002df7ddb96e01d2f000000016ee15c8b6d784580000000b7479025b5718fd000000016f1afb0b6f51f980000000b7647e25b65f62d800000005b87dad2dab8e6e00000002db99be96d09a67000000016d6b65cb684d4f80000000b6a10505b2db40c000000016d7a4a0b68c55d80000000b6a87b05b31785c9000000005b8f32f2daf493e00000002dbd4bd16d279bf000000016d97e84b693cfb80000000b6b751e5b3f90dc00000005b515742d9a9c9e8900000000b73b72a5b65fa0c00000005b81e982da8ab2e00000002dc496b16d62deb800000005b6d53b2da8ab9e00000002db183316d1c103000000016d5426cb67960980000000b6b17125b40669e4000000016dd27d4b6b171180000000b6d4abc5b4e694c00000005b5c6402da20cb600000002db005f96d1f22f9249000000005c0ba852dcedca600000002dea77896e24963000000016f01facb6e936ba00000002df174296e5e0ef000000016f3a1c8b70611fb00000000b749cf65b749f4c00000005b906382db0058600000002dbc1ff96d802fb000000016db7e1cb696e91800000002dbdee896d8ec17000000016dc65e0b69e39b9200000000b7581085b7bdd0c00000005b978bb2db3a83e00000002dc186796d9d457000000016de32ccb6ba13980000000b6d5dde5b52c1ac00000005b6e88f2dab318722400000002ddd0ff16e0c33b000000016e7a980b6dd10180000000b74b6525b75b1ae000000016e28bbcb6dd11d80000000b6ffe225b64452c00000005b721f82dad007600000002dbad9516d766d79000000005b914322dbad94e00000002dc384896dadcaf000000016de5090b6c264980000000b6f99ce5b64c5ce4924924,by decide +kernel⟩
theorem r0_55 : Covered 0 w0_55 := .branch w0_55 2 r0_56 r0_63.cover
def w0_64 := cut w0_54 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_64 : Block 0 w0_64 :=
  ⟨5,0x4000000000000012e70d8b600000002f4648e1737ee7f0000000176edbc8b877cd980000000bbdd1345c7625ee4000000000000004ba9e0058000000000000025d4cf8ac000000000000012e567a06000000000000009738188392,by decide +kernel⟩
theorem r0_54 : Covered 0 w0_54 := .branch w0_54 1 r0_55 r0_64.cover
def w0_65 := cut w0_53 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_65 : Block 0 w0_65 :=
  ⟨2,0x1000000000000004bb0beb78000000000000025def8fce,by decide +kernel⟩
theorem r0_53 : Covered 0 w0_53 := .branch w0_53 0 r0_54 r0_65.cover
def w0_66 := cut w0_52 2 true
def w0_67 := cut w0_66 0 false
def w0_68 := cut w0_67 1 false
def w0_69 := cut w0_68 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_69 : Block 0 w0_69 :=
  ⟨15,0x200000002ea606396ef703b000000017617d70b7fe353c00000002e52ef616da31d3000000017148ce8b6d09eb80000000b7bd4965b1367ac00000005bfedd62d9ac5b7200000000b9c362e5bab220c00000005c8efd02dd5540600000002e0f18796d5b13b0000000170f2870b6ee2cfc900000000b7bdc305b13a35c00000005bff1aa2d9ae3cf00000000b714d245ae8eacc00000005b6006e2d74668600000002d9adc396af86234000000016eac884b616a1180000000b7020005b0b328c00000005b56f252d706006900000000b66b8f45abe274c00000005afa3b32d49a50600000002d85a8496a93727800000005ac6e772d49a6de00000002d58c23169f7647000000016a707a0b4d0c37a00000000b59f3185a9c1e7c00000005aba3de2d43591600000002d52702969c50c74800000005ae0cee2d52702600000002d65c2416a3df13000000016ab64d4b51efa580000000b545cc65a7a158c000000016ad8ddcb53070b80000000b5571ce5a82d91c924000000016d5c064b5c19db80000000b6385665ab633bc00000005b2ccb52d63a7df00000000b5d2a7e5ab6376c00000005ad411b2d5071f600000002d5d42016a2e36f000000016afb338b51fc51c800000002d78e5196afb337000000016b7240cb55303180000000b58ea705aa9826c00000005abcb2b2d4a19ce2400000002d8145696b1d4df000000016bb5844b56420d80000000b59f96e5ab2113c00000005ac52ec2d4e655600000000b5b06965aba915c00000005acd9c12d52a97e4924800000002e0f37616d5c0630000000170f3804b6eea75c00000002de57a496cb32d3000000016e84480b6595a180000000b6ee88a5b027bcd000000005be9e2e2da6aebe00000002de01f916d34fbf000000016e5ac30b6469c7a400000002dbba9d96c0a2b3000000016cf4c58b5dab2f80000000b65048c5ad830ed000000016d35760b5fbdff80000000b670c125ae8d79d800000005b0ad542d6c1a5600000002d7ad9d16b0c07b000000016b718f8b55b99180000000b5c11ec5ab203de4000000016c4c448b5c11eb80000000b5fbef25acb64bc00000005ae8db72d65b2ce00000002d6f25796ad8de312000000016c8d758b5d1b6d80000000b60c5a05ad3b8ec00000005b0e53f2d6dff3f00000000b5e231e5ad3b9bc00000005ae68c72d5f49e600000000b5f28fc5adbff5c00000005aeebf82d6370c649200000000b72d8085b235d5c00000005b5d5022d87262600000002da431996be5107400000005b6d0982d8f376e00000002dac16316c25dab6000000016cadb78b5f28fb80000000b62cd8e5ae4358c00000005afd5a02d67905600000002d80b4396b4ceb39000000005b336ff2d80b43600000002d8f3b416bb1787000000016c25ea0b5d8bdf80000000b5fdf445ae1d87c00000005af47912d6ba8a68900000000b6869225b097a7c00000005b267222d7a3c1e00000002d972fc16bf20f7800000005b117e32d7a3c8600000002d8380e16ba7da3000000016bf2130b5bee6da00000000b632e6e5afc84bc00000005b0efb12d79031e00000002d8241016b9e1c74924924,by decide +kernel⟩
def w0_70 := cut w0_68 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_70 : Block 0 w0_70 :=
  ⟨13,0x1000000017336adcb6600a380000000ba1d4885b78c03e00000001708e2b8b5b1efd80000000b79bc405ad8840c00000005b54a072d40c0b600000002dbc42796a9d9af9000000005c6682b2d915fe600000002e08edb96c8927b000000016e6deb8b598af980000000b77b0945af0574e4800000005b54db32d40dd8600000002dbc60216a9e837800000005afe5532d2afa5e00000002d69758169575ff000000016a9e490b45427fa00000000b6457fa5a7c1f2c00000005af798c2d3e011600000002d6641e169420cb4800000005aa7a0e2d15111600000002d34946167f8d430000000169f07ccb4235cbc00000002d19eaa167f8e2b000000016877ab0b3d077380000000b40ffa259d23b7d000000005a3d78d2d03fe8600000002d13cb7167c822f000000016846c7cb3b822ba400000002d2848c96846c7b0000000168eb038b3f78c980000000b436aea59e5d79c00000005a24ed32cf7c72724800000002d6649416942463000000016a3b618b449d3380000000b542a945a37e73e0000000169681bcb449da580000000b4887da5a0f12dc00000005a2e73c2cfc9abe800000002d31b67968b9cef000000016936b58b43144180000000b46fd5c5a02cd4d20000000169d82ccb46fd5b80000000b4c0b945a2221bc00000005a4152b2d062ace00000002d25559968573a39249000000005b9bb6a2d66493e00000002ddee0796bc249f800000005b463a62d50aa4e00000002d8daad96a84dd7000000016bc20e8b4ebf95a00000000b6d18ea5ac5979c00000005b3e2442d62bd0e00000002d89ca316a6a0bb4800000005af09282d3b059600000002d59ca21692a9e3000000016b165e8b4ba55bc00000002d3fa1c1692aacb0000000169a675cb469e6580000000b4a7e905a1f382d000000005a886ca2d29fa3e00000002d39678168f913f000000016974ba4b45124fa400000002d4d48c96974ba3000000016a14134b48f0ef80000000b4ccb2e5a31dd8c00000005a6f7532d1d8caf24800000002d89d1b16a6a463000000016b5d7c4b4dee2f80000000b5d1d5a5a817bce000000016a8e360b4deea580000000b51c1245a59df0c00000005a7881e2d222306800000002d563d3169e2077000000016a5bf98b4c5e8580000000b502ff05a4d639d2000000016af89d4b502fef80000000b55177e5a6bfa2c00000005a8a6e22d2b38fe00000002d49a6e1697dc57924924,by decide +kernel⟩
theorem r0_68 : Covered 0 w0_68 := .branch w0_68 2 r0_69.cover r0_70.cover
def w0_71 := cut w0_67 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_71 : Block 0 w0_71 :=
  ⟨5,0x400000005e5a3792dee724600000002ed9a2216f6c357000000017332e54b65e38180000000ba1b5c45b77d31e4000000017b27b68b8cd05580000000bc4d65e5c649b4c00000005d4b1242dde67e600000002ec27bc16ff895b92,by decide +kernel⟩
theorem r0_67 : Covered 0 w0_67 := .branch w0_67 1 r0_68 r0_71.cover
def w0_72 := cut w0_66 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_72 : Block 0 w0_72 :=
  ⟨2,0x1000000017e8e424b9121f180000000c017e425d0ea43e,by decide +kernel⟩
theorem r0_66 : Covered 0 w0_66 := .branch w0_66 0 r0_67 r0_72.cover
theorem r0_52 : Covered 0 w0_52 := .branch w0_52 2 r0_53 r0_66
def w0_73 := cut w0_51 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_73 : Block 0 w0_73 :=
  ⟨5,0x4000000000000012eee494e0000000000000097753e47000000017e7e404b90aadf80000000c00fa345d0acb7e4000000000000004bd93db38000000000000025ec1d3bc000000000000012ec0fe6600000000000000977addb392,by decide +kernel⟩
theorem r0_51 : Covered 0 w0_51 := .branch w0_51 1 r0_52 r0_73.cover
def w0_74 := cut w0_50 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_74 : Block 0 w0_74 :=
  ⟨2,0x1000000000000004be5b1f9800000000000002600bf20e,by decide +kernel⟩
theorem r0_50 : Covered 0 w0_50 := .branch w0_50 0 r0_51 r0_74.cover
def w0_75 := cut w0_49 2 true
def w0_76 := cut w0_75 0 false
def w0_77 := cut w0_76 1 false
def w0_78 := cut w0_77 2 false
def w0_79 := cut w0_78 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_79 : Block 0 w0_79 :=
  ⟨15,0x1000000017541be8b69fb2980000000b946b845a9be5bd0000000172862c0b5345e180000000b74788a59e5599c00000005bf3bb32d1ee5bf200000000bbb92545b443d0c00000005d31bd32da13b0600000002e1fe9a96a48b6700000001722085cb5c52d1c900000000b7494ca59e6325c00000005bf4a132d1f542f00000000b5e4248598aafcc00000005a982562cc5220e00000002d095d0964baf0f0000000168f9c48b2b94adc800000002da21e89679136b000000016badab8b3c7bfb80000000b4d2488598983fc00000005a92d652cdaad872400000002d09786964bbc730000000168faa18b2b9b6fc00000002cdc019164039fb000000016629890b1a5833800000002cf226d964bc74f0000000166dbdacb202859900000000b2b9b7058d2cedc000000059182442c524c8e00000002c978ea162f08738000000058de8892c3b29ee00000002c7518a96208cff8000000059015032c5e129600000002c752f8162380c324000000016626ea4b202a0580000000b28ba6e58d366bc0000000595c4712c75342f00000000b2198d058a56e2c000000059182c02c58853700000000b25d8a058ea6bac00000005917f982c5e4ae649200000000b4d2b805989ba8c00000005a930e92cdac90f00000000b41f250595c470c000000059e28482c975bc600000000b473a8e5988684c00000005a0d0e92cc4266e00000002cf02b81656c8b348000000059b59222c97627e00000002cb93c4964049bb000000016621a14b22f45dc00000002c9cfc59634de870000000165146f0b1bda67c00000002cad9839645e997000000016512284b201c5980000000b25bc0458ea1b9d24000000016781940b2b660d80000000b33c2d6592ddcbc000000059b38412ca1ea5700000000b2cc44659007aac000000059710392c85c8b700000000b30d2ac5943d81c0000000597013c2c969cd600000002cacc751645a5eb49249000000005c40bd72d49874600000002e4487c96b8dee3800000005b927c12d1cea3600000002d9d5ef968e5927000000016aee284b3c05ad80000000b5c684a5a09fe0e4000000016f73924b516b6580000000b70c6845a8ae94c00000005b0a01b2d1967de00000002d97e571696a95392000000016aef0b4b3c0c9f80000000b5c6f725a0a362e00000001698c59cb36708180000000b46d2f859b3684c00000005a0a2812cc343ce800000002d45ad99677674700000001697c8b4b3bb02580000000b465f4459b0e8ed2000000016828d8cb30d2ab80000000b39161859598b1c000000059dd9d22cb7804700000000b3228c059598e9c0000000597acd72c96397e00000000b337ccc5964516c0000000598576e2c9ba40e400000002cd87b6965bc0ff00000001666a658b2b114580000000b30871459420ced240000000168cc218b361ed980000000b3e49345984351c00000005a06b672ccc94b700000000b376cde5984389c000000059a51292cabb2f600000000b38b8e4598ebacc000000059af7bb2cb0fd16400000002ced2bc96664b3700000001671077cb305ae980000000b35bc24596c7e4d249000000005b0a3b72d19842e00000002d980291696b79b800000005ab2a572d035b3600000002d435951681a68f00000001696b404b3b4931a00000000b5b1efe5a2ed2bc00000005aad49d2d175b1e00000002d40d649680ab134800000005a5ade72ced2bc600000002d0d720966b77670000000168bb4b0b384a43c00000002cf2440166b78470000000167395d4b302acd800000002cf7544966e08d3000000016762030b317551900000000b40574e59c255ac000000059eca442cd611e600000002ce63c196657bab00000001675a2b8b34045dc9200000000b5037625a02ba6c00000005a4282e2ceb43a600000002d2afa6167a9f63800000005a0cabe2ceb456e00000002cfb4f3966a91d7000000005a168d92cf046ee00000002d00447966d16ff20000000168a888cb3d502380000000b4285e059d4728c000000059f464b2cdf306e00000002cff1c59672157f9249249,by decide +kernel⟩
def w0_80 := cut w0_78 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_80 : Block 0 w0_80 :=
  ⟨2,0x1000000017aa59ccb6a16e780000000be5b1fa5bf4a12e,by decide +kernel⟩
theorem r0_78 : Covered 0 w0_78 := .branch w0_78 0 r0_79.cover r0_80.cover
def w0_81 := cut w0_77 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_81 : Block 0 w0_81 :=
  ⟨14,0x10000000175d1238b3af4a180000000bc2d0845a9ca27e000000017028ed0b3adaf380000000b6a8a345919488d000000016d4a844b22f65b80000000b476f7858590cac00000005a9bccd2c615a07200000000b96a6905a9bcccc00000005c03d0b2cf1955e80000000b8041f859e1847c00000005af7e3e2c93f37e00000002da7eca96623013920000000168f1358b0b3a9b80000000b53945058c3806e000000016601ad8aff2c7b80000000b24395457f9006c0000000588f0862bcc3c0600000002c61a6b15f3ca7f90000000059e32ac2c322bde00000002cc2e149618fc8b0000000163d9d50b0096d980000000b25106c5839222e480000000588f3af2bcc54b600000002c61c0395f3d6f780000000582f6f32b9bb96e00000002c322be15dbb3738000000057cf5be2b9bbf7e00000002bcf92195c1b04b000000015d4d470adabe0780000000aeddb4456f2186e4000000016013a50aeddb4380000000afaa090573e713c0000000578a18b2b86face00000002bd286e95ca621f9240000000163daa34b009d2780000000b2516f05839551e000000016260840afaa08f80000000b0d160e57a5015c00000001632b398b01384580000000b1375b657da113c8000000058395522bd286e600000002c04e1195dd3e2b000000015efee84ae89a2980000000afb43ba575fd0ae40000000161b28c4afb43b980000000b07ac1a57aa5b3c000000057f43982bbd437600000002c0706c95e53d2b9249000000005af8bdb2c945bbe00000002da85ba1662653b800000005a41a092c65672e00000002cf2b48163299b3000000016565eccb0d8df180000000b312bfa589ea25e4000000016a6f970b259c6180000000b481ae6592c795c000000059b83472c67deee00000002cf2fe1963ff15b92000000016566bf4b0d946180000000b31329e589ed64e0000000163f18d4b07ac1980000000b19b22c580e00dc0000000164b38c4b0dfc7780000000b1fcbdc5840d3bc80000000589ed652c0706c600000002c37f1e15f7a71f00000001609e69caf5e34380000000b081c1257c8f7ee400000001633fc98b081c1180000000b1429cc5811bfec00000005859e072bf1473600000002c394d215fef7839240000000166e1a84b19fe4b80000000b3cc64c58fffa7e000000016571438b1429cb80000000b25c32e58728d4c00000001662abf4b1a348180000000b2b988658a330dc8000000058fffa82c394d1e00000002c5ccdd9610f23b000000016346904b0b8c93c00000002c45875960539cf00000001628cf7cb05b54dc800000002c9778e9628cf7b0000000163a5a04b0e975d80000000b201cfe588ccc4e0000000162bcef8b08c4fd80000000b17651258524cce00000001634b3b8b1199f380000000b1776f2585e604c924924,by decide +kernel⟩
theorem r0_77 : Covered 0 w0_77 := .branch w0_77 2 r0_78 r0_81.cover
def w0_82 := cut w0_76 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_82 : Block 0 w0_82 :=
  ⟨5,0x200000003062b63172faaef000000017dc4f5cb69da07a00000002fb4ea596d20ea30000000175c3244b3a8de580000000bc25c7e5a994b9e40000000186f3a40b96a68f80000000c0e0d9a5cae1c2c00000005ea5a6d2da69fce00000002f94d7a96fc424392,by decide +kernel⟩
theorem r0_76 : Covered 0 w0_76 := .branch w0_76 1 r0_77 r0_82.cover
def w0_83 := cut w0_75 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_83 : Block 0 w0_83 :=
  ⟨2,0x1000000018da8304b98415f8000000000000025e16841e,by decide +kernel⟩
theorem r0_75 : Covered 0 w0_75 := .branch w0_75 0 r0_76 r0_83.cover
theorem r0_49 : Covered 0 w0_49 := .branch w0_49 2 r0_50 r0_75
def w0_84 := cut w0_48 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_84 : Block 0 w0_84 :=
  ⟨5,0x4000000000000012fc9b6be0000000000000097ddc9ef000000018d69370b9691978000000000000025e08020e4000000000000004c379d1f800000000000002619ca19c000000000000012f8f06360000000000000097fedbb392,by decide +kernel⟩
theorem r0_48 : Covered 0 w0_48 := .branch w0_48 1 r0_49 r0_84.cover
def w0_85 := cut w0_47 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_85 : Block 0 w0_85 :=
  ⟨2,0x1000000000000004c4afe2580000000000000264443d8e,by decide +kernel⟩
theorem r0_47 : Covered 0 w0_47 := .branch w0_47 0 r0_48 r0_85.cover
def w0_86 := cut w0_46 2 true
def w0_87 := cut w0_86 0 false
def w0_88 := cut w0_87 1 false
def w0_89 := cut w0_88 2 false
def w0_90 := cut w0_89 0 false
def w0_91 := cut w0_90 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_91 : Block 0 w0_91 :=
  ⟨14,0x100000001690ef28af5a26d80000000b2f7ae4560943bc000000016caa590b1654d580000000b4d00b0571ac3bc8000000058b1ed12b044c1e00000002bf3b32954d15bf4000000057e5f882a9982c600000002b49fd195174813000000015c683e8a9ddaefc800000002cd1c3b95c683e700000001637a580ac97fd3a00000002c6e8b99592a6ef000000015e6bf48aaf61ed80000000b02dcb65601ef9e4800000005694aa12a2ee31e00000002b8d61e153be0738000000055c2dd829f8ce8e00000002aac91194e1371f00000000564bfea2a427cd600000002af1e661521294f0000000155ee49ca833bcfa400000002a77c0e94e1414f000000015213e6ca62fa7d80000000a7a079852aa2fcc0000000541a085297b8c77200000000aaf77c2541a084c00000005512c9929d7410600000002a3136b14d0a3b70000000152a5c48a7192e7c9200000000af376b2557bbe0c00000005817a262b01514700000000ad9fc0c5512c98c000000056692be2a89397600000002b013ae952a518b4000000015d3a9b8ab366a180000000add2c8a559adc3c0000000568426f2a999e46900000000ac0545254a9711c00000005557a972a1fc3fe00000002acd9a895217e438000000054ef18929ea9bae00000002a99b4515071d27900000000568454c2a99b44e00000002aeeb899532c3df000000015879898aa1da09c00000002abb331151895030000000156e0570aa1db6780000000ab0978454a6da9c9249000000005bff1242cd224be00000002da0c6d1605e897000000005cc20b02d417d6600000002e04a8616403c0f2000000016a08c1cb02dcb580000000b3850c2574ea6dd000000016703da4ae9a65b80000000b11bd4e56839d6c000000059002b22b801e4f200000000b69da0859002b1c00000005a942662c1eb51e80000000b5250c6583be54c0000000596dc5f2bbbf77e00000002ceb6bd15fab52f9200000001623aad8ad08a9780000000b201e085700f82e000000015f21d28ac3cc4b80000000aec9324561e075c00000005700c952adbf44e800000002c1eb5215a71d67000000015f6bae8ad3831180000000aef0fda56376f1d2000000015c03e0cab702b780000000acbc1a25551402c0000000569c75a2ac931e700000000abf0f8055514b4c000000055c580d2a75069e00000000ac6f3ac55926f0c00000005604ff32a95f8464800000002bbc576158de757000000015b66818aba47f380000000ae2b22c5610d81e0000000159d5f88aba495f80000000ac86774556c892c000000015ac88a4ac21c7380000000ad0074a55de6a8c0000000564e3d32ad5edce924800000002cb747995de2baf00000001675e944afd7317c00000002c56d3795c56457000000016131ed8ae2a64580000000afd6cf856b1f33d0000000059194892bc4eb2e00000002c5cb3695e25d4300000001608c648ae4f2c980000000b0b345a57609d6e48000000057eb98c2b59114600000002ba826615938c63000000015e27598ad14a03c00000002b76c7595938f4b000000015aeffdcac383eb80000000ad14b7c55e9ec3d000000005727c6a2b452dee00000002b7b479159625fb000000015b150f0ac4d7e9a4800000002c11a5595c9f1a7000000016167538aec19c7c00000002be119195b14df7000000015fe58f8adfdd99c00000002bb067215b150ef000000015cbfb50ad27b0d80000000adfdf1a566258fd000000005798a972b7f7c6600000002bb40ed95b3793b000000015c6d864ad397a980000000ae6efe056b97cae492492,by decide +kernel⟩
def w0_92 := cut w0_90 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_92 : Block 0 w0_92 :=
  ⟨6,0x1000000017887ac8b28d78b80000000b79b1f457ac625c00000005caa01d2c58f687200000002de3b6b95e9b66b00000001728e754b1583fbc00000002d2060615b6a4b70000000165ddb50ac0d2b3800000002d93bc795f97e1f00000001698da4cae2fe5f9200000000bf26db05b2778ec00000005d74a032cd1c3b600000002f171c396a08c1b90000000175b7e78b33aed580000000bc4ea1c5a7bdcde000000016fef4f4b1ba2e580000000b6797ee5814af7c0000000172faaf0b381ed180000000b808a2658fddbac92,by decide +kernel⟩
theorem r0_90 : Covered 0 w0_90 := .branch w0_90 1 r0_91.cover r0_92.cover
def w0_93 := cut w0_89 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_93 : Block 0 w0_93 :=
  ⟨3,0x80000000c212c325c6e0f1c00000005f9924b2ca4cb2600000000c4afe265b2a963e,by decide +kernel⟩
theorem r0_89 : Covered 0 w0_89 := .branch w0_89 0 r0_90 r0_93.cover
def w0_94 := cut w0_88 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_94 : Block 0 w0_94 :=
  ⟨13,0x400000005da0e742c093f5e00000002e0442995947efb0000000169aa720a91385ba00000000bef230e5a6a9c7c00000005df5d8d2c62065600000002e3707915c5cb6f4800000005a67dbd2a43bb1600000002bcb4e894adbd4300000001631032ca8310f5c80000000af231a852b28acc000000058beb6b2a09e9c700000000abb42ce51c9735c000000054f8321286c904e00000000ae293225332b2ac0000000563974a29251f364800000002e3585515c5264300000001676e5e0aac1f2180000000b5bcd1c5691ce3e4000000059d5fc82aadfe5600000002d6c44f15a322c78000000058386522a41230e00000002bb1c8814e847c3000000005946bc62adce19600000002c3bea89537da63248000000055dc878295bc12600000002a7de541436cf530000000057172dc2a0c8f0e00000002b1ea169493202f20000000150621eca1b56c380000000a667b384fe9047d000000014ccacac9fcff8b80000000a32d6ee4ef3cb4c0000000524bf0327dc1ef7200000000aac1f22524bf02c000000054837f628b1373e80000000a9048c45161535c000000052fa9a6283ac9f6000000029d1763144b033b9200000001465d0d49de898780000000a4990184fb8c3ae0000000142a4c949bf8f3780000000a2c4dd04ec559be000000013ee30ec9a03e5180000000a0ec3ce4dcf60ee4000000014becbe0a0ec3cd80000000a7470c2512c9c1e000000014853d789f0ddf580000000a58202a50417e2e0000000144b27089f0e22f80000000a16ecd44e95551c000000014771e10a08342580000000a2d268a4f54153c9240000000160ec730aac331180000000aecf27c53a3860c000000016526594ad24ed180000000b0f817a54e1f47c800000005691ce429d1762e00000002add87294b040534000000055b9c33295fe9d600000002a228cb1476f91b000000015385470a50aa49c800000002bd63131538546f000000015b6fbe0a80cedda00000002b6d49715014dcb0000000155df0c0a65116180000000ac1130853c5c02e4800000005445b7a28ee3c1e00000002a70fa414a17aaf800000005366c63287aa1ce00000002a033b794689ea3800000005285eac287ab3ee0000000290a4309402f8b300000000532928128d14ff60000000295cc8c944c0427000000014926014a179f5da4800000002abc35114ca4a030000000158250f0a78cc35c00000002a5021794ae64630000000150cd368a492b37800000002a9a2b814d62257000000015324160a5d429b900000000a78cc365249804c0000000535889628ec65ae000000029751e41459e5c74000000015177190a5d478f80000000a7e33a4527b514c000000053385c62905f696000000029c282a1496f377924924,by decide +kernel⟩
theorem r0_88 : Covered 0 w0_88 := .branch w0_88 2 r0_89 r0_94.cover
def w0_95 := cut w0_87 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_95 : Block 0 w0_95 :=
  ⟨7,0x20000000329e5a016dbb55b0000000182e61ecb02007f80000000c4d2c7a5a67dbce4000000060a0d9d2bfe13e60000000312754c169473eb800000005d9538b2b2699de00000002dfbbe81590e84f00000001697e628a9011dda00000000bed8bf458beb6ac00000005de33da2c5a043e00000002e30fe015c33683490000000067934c72fb62fce000000032813e7971ac2a74000000064e3c042e296fde0000000307dd1d96b62277000000017e13fc8b27c5ab80000000312498f96c787f392,by decide +kernel⟩
theorem r0_87 : Covered 0 w0_87 := .branch w0_87 1 r0_88 r0_95.cover
def w0_96 := cut w0_86 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_96 : Block 0 w0_96 :=
  ⟨3,0x80000000d5966fa61ee8aec00000006810c602dbcb94e0000000000000025f79186e,by decide +kernel⟩
theorem r0_86 : Covered 0 w0_86 := .branch w0_86 0 r0_87 r0_96.cover
theorem r0_46 : Covered 0 w0_46 := .branch w0_46 2 r0_47 r0_86
def w0_97 := cut w0_45 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_97 : Block 0 w0_97 :=
  ⟨6,0x80000000000000267c85a1c0000000000000130f14de68000000000000026182b66c00000006a8e68c2f543e96000000033dc87716d3bb2b0000000000000012fa3110720000000000000026c67f75c0000000000000133c9a636800000000000002671317ec00000000000001310e6f6e0000000000000099004d4792,by decide +kernel⟩
theorem r0_45 : Covered 0 w0_45 := .branch w0_45 1 r0_46 r0_97.cover
def w0_98 := cut w0_44 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_98 : Block 0 w0_98 :=
  ⟨3,0x80000000000000267fd2e8c000000000000013b091f66000000000000009b2b280f2,by decide +kernel⟩
theorem r0_44 : Covered 0 w0_44 := .branch w0_44 0 r0_45 r0_98.cover
def w0_99 := cut w0_43 2 true
def w0_100 := cut w0_99 0 false
def w0_101 := cut w0_100 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_101 : Block 0 w0_101 :=
  ⟨14,0x80000000bdc574a5169d39c0000000573dce426a647a6000000027764919259215b4000000019061f00ae8a87580000000c18ccdc5331d1ec00000005a8685a2815ffae00000002ead8e214b0d47790000000067fd2e92ead8e1e0000000327f43316725b8b000000017f3ee84ac2e24f80000000c3dd15e58f9d44e4800000005a7dde2280f725e00000002ea8a9194af0bff8000000056b8f632712b29600000002ce4b71942d2d4f000000015fc59589d2fd339200000002b548f81382cbf70000000166dcf74a1553b380000000afb71a44e8b49dc8000000052bc300260f657600000002b075c013a4cbbb0000000150a3b5098d818da00000002a1079313198b1f0000000148c43f495e20d1a4800000002fe26c89583adff00000001878a6f4b1e0a43c00000002e391a7150b3a6b000000016ad7c74a46d809800000002f5f896955650e790000000171771d8a841e4b80000000b53a840522790fc000000017aa1f4caa8f5cdc00000002c78291148c43f3000000015ca8b38a067f79a00000002b90827940b32cb000000014f410e49c47d5f80000000aaa55a04fe887be4000000016dbb55caaa559f80000000b38865a5378f47d0000000166e7af8a6e114d80000000ad746e0518d57fc0000000580892c298a56e724900000000a586a3c4c2be58c00000005617128274cbe6e00000002a1674d931bbedb0000000148e296095fbda7a40000000274bf4d128c997f0000000148db01495f567180000000a06f2664a05176d0000000140cfef493fd481800000009c51fec490c419d20000000128d6058908c021800000009c55610490f7b4c00000004c0f4752393be5e4800000002c7cea2948e295f000000015cbaff4a06f26580000000a7b0e9e4e2ab07c0000000555b75927f7f827200000000b6f2e54555b758c000000059c955329be944600000002b61c979465578b000000016049fb0a63a99dc900000000a7acd1a4e28ff5c0000000555943a27f70b3700000000a3d2f704c0f474c0000000537d28926f48d6f2000000028f2ca4930306db000000014de3d209bcb367c000000027f70b39279196300000001464d73899c0ee980000000a133f844bd4345c90000000056c13c428c9ae6e00000002c0802014c6c95b8000000054f4b5b27d0aaae00000002b28fdf944ea29b90000000153c0dac9f3b09f80000000ac9a67851366c0e000000014c6c95c9d450e180000000a4546bc4da069bc00000001521dd8ca0897b580000000a73ca7c4f4be5cc92000000013fbfc1493cbbe180000000a32abc64de98abc0000000509ceb525eaec7e4000000026f48d71232bc67000000013381dd48f575338000000027d0aab12b1a59b000000013a8a1c49366d0b90000000097abb2046983a8c00000004da237d24d9e53e0000000264ec3192273a2f000000012e56c7c8f044bfa480000000298ea6793e873d30000000148b57c09b446f9800000002a44e17144ec38b000000014e86d549e9bb79900000000a27514e4c9d862c00000005044bdb264e52e6000000027a6af292e551474000000014adbd449e9abc980000000a3950fa4e52cc8d000000014725cd89ca3afd80000000a1b56c44d547b3d2000000013d376f4972b63d800000009ca59924a8a2adc00000004d54f2524bd9be680000000286d9ea93553c93000000013c8691898a76fd800000009fd20904d2c080e0000000138a1d08969ee8f800000009de89884c2cbebe492492,by decide +kernel⟩
def w0_102 := cut w0_100 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_102 : Block 0 w0_102 :=
  ⟨8,0x400000006c4bcc02cd22e16000000032f0ba79561c5fb40000000658ec9f2a8e518e00000002f5f799144d264f4000000000000004bd7de6380000000d4b306e573dce3c00000006da54fb2ea8a9172000000034fb00295c0715300000001b4c6bd8ba053cbc000000031f5f5d15c9d797000000017857958a648f2b80000000c162e6c56a91efe400000005df04802984d49600000003043b5695a25443800000005a63d7c27fbca6600000002e99f1b94a9aeaf90000000067c85a22cdb9ee6000000032597539664af27000000017e90930abeb30980000000c37d78a58d3bade492,by decide +kernel⟩
theorem r0_100 : Covered 0 w0_100 := .branch w0_100 1 r0_101.cover r0_102.cover
def w0_103 := cut w0_99 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_103 : Block 0 w0_103 :=
  ⟨3,0x80000000f0d456259d9969c00000000000001363d0e160000000000000097b8ae932,by decide +kernel⟩
theorem r0_99 : Covered 0 w0_99 := .branch w0_99 0 r0_100 r0_103.cover
theorem r0_43 : Covered 0 w0_43 := .branch w0_43 2 r0_44 r0_99
def w0_104 := cut w0_42 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_104 : Block 0 w0_104 :=
  ⟨11,0x400000000000001376a3576000000000000009de25e13800000000000001313f49fe000000000000009b12f2ff9000000000000004cf03ffd80000000000000266ad698c0000000766c3c5306a60668000000000000009c573c9f000000000000004e0400cd8000000000000026ad2e1ed200000001de25e14bb8340f80000000e2b9e505904ad0c000000000000004cb1d93d8000000000000025e529eec90000000000000013e025a2e00000000000000a0113e5b000000000000004fd206cd8000000000000027c121e6d2000000000000004e5bca5380000000000000275c45d9e4000000000000013b4d004e000000000000009d3f14f7000000000000004e1c7707a0000000000000027b15723c000000000000013d0199c70000000000000027798bb4d000000000000004ec431d780000000000000278a718bc000000000000013bd23dae80000000000000276d45a7c000000000000013b19c99f00000000000000275365f3d2000000000000004e5bb081a40000000000000099ca2bbf000000000000004e1aa9dd8000000000000026b9880ec92,by decide +kernel⟩
theorem r0_42 : Covered 0 w0_42 := .branch w0_42 1 r0_43 r0_104.cover
def w0_105 := cut w0_41 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_105 : Block 0 w0_105 :=
  ⟨5,0x40000000000000143c237ce000000000000009f033833000000000000004dee55c3a0000000000000028dd668fc000000000000014580ab0f00000000000000285ee991c0000000000000142161bbf0000000000000027d23dadd2,by decide +kernel⟩
theorem r0_41 : Covered 0 w0_41 := .branch w0_41 0 r0_42 r0_105.cover
theorem r0_3 : Covered 0 w0_3 := .branch w0_3 2 r0_4 r0_41
def w0_106 := cut w0_2 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_106 : Block 0 w0_106 :=
  ⟨17,0x10000000000000053dbeca98000000000000029599176c0000000000000053281ab58000000000000029b35a41e000000000000005228ac83a00000000000000a3c94ff30000000000000050d34817a0000000000000029fc66afc000000000000014e17a58e8000000000000029bf964fc000000000000014c49e416800000000000000a5dd33070000000000000052810305800000000000000a4e0051b00000000000000520be1939200000000000000a5f6d0530000000000000052949df1a00000000000000a4dc51ab00000000000000520d08b9a0000000000000028c30670c00000000000001448bb567248000000000000028f31c67c00000000000001455db4de00000000000000a307181b9000000000000005075468780000000000000284e83b3c000000000000013f6ae9d600000000000000286c8c3ac00000000000001409e2b464800000000000000a0f24f130000000000000051a87a038000000000000028ab36e6c0000000000000143f628ce90000000000000027a7dacbc000000000000014060752f2000000000000009f6a1acf000000000000004f6bf73d800000000000002773c599d000000000000001429482fe00000000000000a09486574000000000000013fb131c6000000000000009ffe4e338000000000000013e3c0b66000000000000009f6b367b92000000000000004e7c80e9800000000000002726ba81c000000000000013674d8c68000000000000009ebc069b000000000000004f1e47af80000000000000274d483fd240000000000000051d80c1b8000000000000028be2ec2d000000000000005139a5878000000000000028843306c00000000000001438cd6ef200000000000000287d0676c0000000000000142b187ae00000000000000a0ca66f74000000000000005114061580000000000000284fcb78d0000000000000050cb8281800000000000002859bfc5c0000000000000142038f2e800000000000000a089818f0000000000000050133eb5c9200000000000000a126fff7000000000000005064326d800000000000002849d03ac000000000000014108857648000000000000027f30f58c00000000000001403d3a3e000000000000009f7147a70000000000000013fbb24be000000000000009f82750b000000000000004f99a831a4800000000000000a0458e7b00000000000000505dfc7b800000000000002806d241c8000000000000013f0cf37e8000000000000027b9a029c000000000000013f5d7776000000000000009f76d5a74000000000000013e0b5716000000000000009ecebf9348000000000000013c47e22e800000000000000a0caaab30000000000000050343c6da00000000000000a02a7653000000000000004ffbe4498000000000000027f2cf28e4000000000000004ff97b2f8000000000000027d61a8fc000000000000004fc9e3b18000000000000027d9add1c000000000000013dfa0aae92000000000000009f868407000000000000004faa93418000000000000027decc18c000000000000013e546b7648000000000000027b7bd3ec000000000000013e04ebbe000000000000009eaee04b0000000000000013db0a1c6000000000000009eb2ddd3000000000000004f42c2fda48000000000000009ef6618f000000000000004f5d002da000000000000009e75c803000000000000004f5296bb80000000000000279b5a4fc000000000000013ca622be9000000000000002785f6b3d0000000000000013e3071be000000000000009efa2113000000000000004f646457a0000000000000027a4a339c000000000000013cc4b75f2000000000000009ea8fd13000000000000004f47f4c380000000000000279e1ac1e4000000000000013d0027e6000000000000009e56f16f0000000000000013c7c76ee000000000000009e4fe473000000000000004f1f98cf800000000000002789c905d24000000000000004f2175a980000000000000278375aec000000000000013be4bcd68000000000000009dc3edc7924924,by decide +kernel⟩
theorem r0_2 : Covered 0 w0_2 := .branch w0_2 1 r0_3 r0_106.cover
def w0_107 := cut w0_1 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r0_107 : Block 0 w0_107 :=
  ⟨9,0x800000000000002b910ab6c000000000000015685857e00000000000000a99e09b700000000000000156280d7600000000000000ab4f418b00000000000000550e33f39000000000000002a201e37c0000000000000152d92f6600000000000000a8a3bd03200000000000000534e2b238000000000000029ce392ce400000000000000556abf9b800000000000002a90b779c000000000000015267b986800000000000000a995793700000000000000544a7d93a00000000000000a8cf28db0000000000000053ee3023a0000000000000029ff6bd4c000000000000014e98570600000000000000a6a1267f40000000000000053b7ddff8000000000000029641193c924,by decide +kernel⟩
theorem r0_1 : Covered 0 w0_1 := .branch w0_1 0 r0_2 r0_107.cover
theorem replay0 : Covered 0 (initial 0) := r0_1
def w1_1 := initial 1
def w1_2 := cut w1_1 1 false
def w1_3 := cut w1_2 2 false
def w1_4 := cut w1_3 1 false
def w1_5 := cut w1_4 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_5 : Block 1 w1_5 :=
  ⟨10,0x2240db6400000009661d7f711de62380000004ae3bf3988ef311c00000025511f9bc477988e000000129b1bf1f209036d900000002572f959c481b6c800000012ae7530e240db640000000951dfa97911de62380000004ab8d3a1887bb7dc0000002529631cc11de62380000004a897d9d887bb7dc00000025142979c8477988e00000012a2cb9b623bcc4700000009531c15b116543380000004a670541823bcc47000000094b5224f910f76fb80000004a26204d887bb7dc0000002519f52cc424cfc4000000127fe5eae087bb7dc00000024fb2d73e411de62380000004a61004588ef311c0000002524fecdc477988e0000001298b8d6e22ca8670000000946b07b32443ddbee00000012805262e21eedf7000000093d18f5310f76fb800000049d71c35c9209036d90000000255210a8c481b6c800000012a93d69e240db64000000094abfa930481b6c8000000129699376240db64000000094b6216b1206db200000004a349d7f89036d900000002508199fe4911de62380000004a4c011f887bb7dc00000024f78789c11de62380000004a285e8f88ef311c0000002524b2d0c45950ce0000001287561a608ef311c00000025163cf2c45950ce00000012806aef64887bb7dc00000024e6a795c43ddbee00000012706453621eedf700000009350b5eb90477988e0000001281c4b3623bcc470000000941897331165433800000049e2aaab823bcc47000000093d2067f1165433800000049c07edd9221eedf70000000935c38c310f76fb800000049b7c61f88499f8800000024c5d482c10f76fb80000004996b1e188499f8800000024b5d3d5c9249,by decide +kernel⟩
def w1_6 := cut w1_4 2 true
def w1_7 := cut w1_6 1 false
def w1_8 := cut w1_7 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_8 : Block 1 w1_8 :=
  ⟨14,0x4481b6c800000012cfde9b6240db64000000095a7cc771206db200000004ad4ebafc88ef311c000000257097fdc43ddbee0000001299ca65e08ef311c000000256c3e94c43ddbee000000129b31d86423bcc4700000009542572711de62380000004a99a36988b2a19c000000253ff9ccc45950ce00000012977b89e823bcc47000000095477fa3116543380000004a6a51db9221eedf7000000094c8f0bf10933f100000004a266a73821eedf7000000094673c67843ddbee0000001290c2bce21eedf70000000947f123b10c439b80000004a20c7f5821eedf700000009451cd63910933f100000004a04bd0f88499f8800000025068a56e10933f100000004a01aaaf88322c3400000024f9c97bc419161a000000127c7e5ee209b42e281f21713c462770419161a0000001279c45cf208499f88000000250532fbc419161a000000127ae2e6e4821eedf70000000945f05d310933f100000004a13e4eb88499f880000002508cbf2c419161a000000127cd560608499f8800000024fccee4e490477988e00000012a952b0623bcc470000000954fdb37116543380000004a71122b823bcc4700000009545527b116543380000004a6f1b499221eedf70000000947429fb10f76fb80000004a386a7588499f8800000024ff392fc10f76fb80000004a3a491188499f880000002501f9eec924,by decide +kernel⟩
def w1_9 := cut w1_7 2 true
def w1_10 := cut w1_9 0 false
def w1_11 := cut w1_10 1 false
def w1_12 := cut w1_11 2 false
def w1_13 := cut w1_12 0 false
def w1_14 := cut w1_13 1 false
def w1_15 := cut w1_14 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_15 : Block 1 w1_15 :=
  ⟨13,0x110f76fb80000004a4fee3b88621cdc00000025180863c10f76fb80000004a59953988621cdc000000251d2ccac843ddbee000000128f7ed0e21eedf7298a1041457a36310f76fb80000004a315a29c88621cdc000000250f03c5c4310e6e521a137286f612e2156ef128cdf8c14178cfb04310e6e524113628862d1e2156ef128e21b6142348bb2410f76fb80000004a48226b887bb7dc000000251b3d1cd10c439b80000004a28d3f988621cdc000000250b8bedc4310e6e000000128708c2f2488499f880000002507ea66c419161a51ea78c2804e9e620c8b0d289c93d13de74071064586945848e49f53a61c821267e200000009435845f1064586800000049faceed908499f88a35691a506f4d1c41ee2e0512c03127f6cea608499f88a3a5996501d1c2e10933f1144744a0a04c9fd88499f88a1aaa3c4fdce1ad107b8b814275d849f48db1883dc5c0a07cafe4f5acb6c41ee2e0505588527ba062f208499f88a28d3fa500d2afc41ee2e050c84e527ea7fce20f71702840b5693e31c8f491064586942b00c49ed658d8826d0b8a05690e4ee7fa2c1064586943584609f3808b8826d0b8a0ad40a4f1a2e7c8419161a501d1c32790e42620c8b0d27de91b93c65d9f1058eda93df10309dafe0f820c8b0d27ea7fd13ccc4031058eda93e51cdc9de3c5f92209b42e27c202d13b80b23104273413d0b7089d3cbfb8209b42e27ce02313ae1da78413685c4f3b2dc275da0ae209b42e278b4b593a58e4b44109cd04ef9ea7273cb3662084e6827642fd93951423104273413b5518c9cc37f1c8209b42e27a9dbb13ac2147104273413c4b2d49d2789f882139a09ddcda84e6ef64d241064586941250909ea76eb88322c349fd80884f0af81c419161a50023392791991f2209b42e27d995713b46bcf104da1713f25ed09dd4181c209b42e27b5b3a13b27ca3104273413cab4609d1178f8209b42e27c11fe13b8a0f7104273413d07fcc9d434ad924821267e200000009412508f10933f1145b3d34a07431f883dc5c0a1dfcd24fbab55c10933f100000004a0c7797883dc5c0a2289da4fe5a62c91064586943f388c9f92f678826d0b8a0fd65a4f48f93c1064586800000049ee8d7fc20c8b0d283910393e08fef1064586940b069c9e75271a209b42e27f9d1213c063d3104da1713e610c09df4769882139a09eb0ad24eb9b36c104da1713eb5cc49da1d15c820c8b0d284be3993d9b51b104da171406a2889e5c23f8826d0b89f83a424f27255c4109cd04f828af2773a3ae0826d0b89faac424efcd1be4924,by decide +kernel⟩
def w1_16 := cut w1_14 2 true
def w1_17 := cut w1_16 0 false
def w1_18 := cut w1_17 1 false
def w1_19 := cut w1_18 2 false
def w1_20 := cut w1_19 0 false
def w1_21 := cut w1_20 1 false
def w1_22 := cut w1_21 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_22 : Block 1 w1_22 :=
  ⟨9,0x88322c349fa92e44f2e7ebc4163b6a4f931f22776303608322c349fdb3aa4f07849e106458693e2b6e89dc74af882c76d49e929164ec6f3ec4163b6a4f16c582750b50e20b1db5279219013abd82790419161a4fa46d9277f7f3620b1db527b199a13b897ff1058eda93cf98d09d7a3c9a48826d0b89ea2ece4eaa107c4109cd04f0f9d02733c75e0826d0b89ed658e4ec58f5c4109cd04f29ab82741b45e4209b42e2783c2513a1254f104da1713b531949d00733882403509d676824e5efc9c104da1713b898009d1c8e3882403509d82c904e6d211c9104273413adfb149c84093882139a09d8b1ec4e5032ae104273413a4a5589c7b65f881e73a09cd4cbc4e1c5ccc40f39d04e716a42711c6af02084e6827502e49392fba3103ce74139fd2109c555f1920826d0b89e4390a4ea05c8c413685c4eefc17273d863e209b42e277e75693a22fc79104273413b4be809cbc4ef882139a09dc05924e6be37e104273413ab7ac89cb3e1b881e73a09d19db04e38c8dc104273413aed0589ccf749881e73a09d34b484e46a91c924,by decide +kernel⟩
def w1_23 := cut w1_21 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_23 : Block 1 w1_23 :=
  ⟨13,0x1106458693e7fc7c9dec863882c76d49ebb8e84eb36cec106458693eead089e25a5f882c76d49ef1c6a4ed0595c8419161a4f551aa276829fe20c8b0d2790b0d93b2ebb7105e9f313c0096c9d548eb820c8b0d2797c1993ae3d4b91058eda93c129f09d1adc9882c76d49e25a604e9c262e1058eda93b7b74c9d11a618829a1e49d7b1004e6751fc1058eda93bb4b349d2f30b8829a1e49d97dda4e762ebc90419161a4f706b72776966620c8b0d279eb5d93b1da4f106458693d2c6e89dab47dc882c76d49e5cfd84eaaa42c4163b6a4efb433275311de20a6879276d0e193a1345f04163b6a4f0920b27499d47248826d0b89e36d624e96547c413685c4ef5f0f2738320e882139a09db1ba64e5328bc4109cd04ea4f13271694462084e682759aa1938f064b90413685c4f36e172746d6c62084e68277a573139c2157104273413b05f709c959ef882139a09d9edc44e594bee48413685c4ec20002735f42e20900d427504c99392956f0413685c4ed0596273d5bd620900d4275784e13964f232104da1713a534609c8b8838826d0b89d384c64e4d459e104806a139cd5d49c6e869882403509cc0a464e34f85c4114f004e4f8e6271214b6220900d4273d5bd938fb1d7104806a1399eef49c576d7b0209b42e275552193952e1f104806a13a253409c8c797882403509cde2de4e33356c41201a84e76638271d52c724882139a09cfe4ba4e28b64c40f39d04e5da5d270d0e862079ce827255879381c2874104273413a36b649c6f695881e73a09cd889a4e16201c84109cd04e51d07270acfee2084e68271f63b1384d5d3103fac5138b7f489c0503d8882139a09cb27924e1d2fbc4109cd04e463cc270d7546207f58a271abc3938286cb1840f39d04e303cd270264ae2074480270fb72137cfbeb040f39d04e1969b26f8d4b62079ce8270e97e137d5eb3840e89004e0896226f066d6207448027062f9937928838440f39d04e37b4b27062f9620744802713760137ee2d7040f39d04e24b0f27016a5e2079ce8270d961937e5223440e89004e13e6426f8fffe207448027034e4137a1caf103a240138298209bd87f9c8c082139a09ccfd264e24b0ec4109cd04e4da392711378e207f58a271e7291384696b04109cd04e54fbe2714f28e207f58a272221a138648632440f39d04e3f1e027018c2e2079ce827233c61382a5af840f39d04e2c23827006c7e2074480270daf5937e646b103a240138477689be0123a081e73a09c670f04e085abc40e89004e22c8a26fbc8664920826d0b89dbcf2e4e67e92c413685c4eec607273b2dff0826d0b89d71d164e63729c41201a84e908202721038620900d4274bd45139256878104da1713b1bcfc9ce3e5d882403509d4b95c4e509eac9104273413a6feec9c8cf17881e73a09cf55424e24fb9c104273413aa84209caa059881e73a09d11abc4e339d0c84109cd04e6f29d2719c3be2084e68272e22d938823b344109cd04e765c02713f6cf081e73a09c9b8a04e12067c40f39d04e3add12707e6f620744802715120137fc2771103ce74139540b49c32cf7881e73a09c844824e17329c40e89004e3170d27033a36302084e6827424aa139089031042734139c73289c5e7bba2079ce82731a9993882e9b103ce74139257289c1ba0b881e73a09ca10da4e151dce4924,by decide +kernel⟩
theorem r1_21 : Covered 1 w1_21 := .branch w1_21 2 r1_22.cover r1_23.cover
def w1_24 := cut w1_20 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_24 : Block 1 w1_24 :=
  ⟨6,0x88322c34a09bd4e4f4a3dfc419161a4fea54c277f886e20c8b0d280244893c6dac39104da1713f2a1149d88e9d8826d0b89ecc0da4ebc26fc4109cd04f23961273c856e0826d0b89f01daa4e961d7e41064586941fa99c9e6dc2d8826d0b89ff93484efc8e9c413685c4f9af40275924f6209b42e27da0e813b364ab92,by decide +kernel⟩
theorem r1_20 : Covered 1 w1_20 := .branch w1_20 1 r1_21 r1_24.cover
def w1_25 := cut w1_19 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_25 : Block 1 w1_25 :=
  ⟨8,0x4424cfc4515274a280461d620f7170286847d93e113930424cfc45180864281ee12620f7170287ffa793eead07210933f11430032c9f7b2d788499f88a0b88b24fb41f4c421d53c501ac5827b8face08499f88a0ec5e44fcfcf8c421d53c503508427c700c64883dc5c0a0476544f38e6cc41ee2e0503dc2527aa8d4f083dc5c09fb22784f2f991c41bf88c4f973032789837e20dfc4627b8d3993bb426f4107b8b813fcec089e980278837f1189f644d04f09ce8c90424cfc450f03c627f9d80e21267e228479e493ea4ad310933f11429dc009f86ea7c883dc5c0a0de9a44f706b6c41ee2e0500d6e127b3c30620dfc4627e61eb13c96bb3041ee2e050264ff27c114ee20dfc4627f2bb893d02b3f249,by decide +kernel⟩
theorem r1_19 : Covered 1 w1_19 := .branch w1_19 0 r1_20 r1_25.cover
def w1_26 := cut w1_18 2 true
def w1_27 := cut w1_26 0 false
def w1_28 := cut w1_27 1 false
def w1_29 := cut w1_28 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_29 : Block 1 w1_29 :=
  ⟨11,0x4419161a4f67c6c275d368620b1db5279272693a753ef1058eda93bfb9e49cedb43a08322c349f089ca4ed8cc9c4163b6a4f41c89275de1be20b1db5278e0a493a5662b48419161a4f0cea32749f4d620c8b0d278de6d13a8d70b8419161a4ee69c52747877e20bd3e62762815139b52170419161a4ef5a49274f477620bd3e6276a114939f3813244163b6a4ec9ba22728231620b1db5276c6651397fa2384163b6a4ea35c32725ba5e20a68792740d46938a650304163b6a4eb293d272d925e20a687927487c2138e570f24106458693ca9dc49d6527988322c349e71cda4ec190fe106458693c11cac9d5ba7f882f4f989dc61064e8c3d3c106458693c4c1c09d79bd1882f4f989de367a4e9b5f7c91058eda93b9e9389d21f078829a1e49d8c5184e6f4fcc1058eda93bd90c89cfcf89c20b1db52760c88139aa663105343c93a622809c91d1f8829a1e49d401a24e50994e04163b6a4ed0540273ce9c620a6879275773c139ad7d3105343c93a6f8409cb075ba492209b42e2770e8393966677104da1713ab29c09c662718826d0b89d778704e42c03e44109cd04e9e897270ad83e2084e682734906137bc64f1042734139e1b249bfdec1c8209b42e277f887139e1b23104da1713b2a96c9ca46338826d0b89db29b84e61682e44109cd04ebc270271a714e2084e682743bed938c1ab7103ce74139975ac9c1d2e982084e68274b2a4138fee4b103ce74139d313c9c3bfab924209b42e27432b7138b983f104806a139924809c18dd78209b42e274acc5938f86db104806a139cfae49c3882b90826d0b89cbfd124e07a65c41201a84e3645a26f2d5ce20900d4271f0db937b6bd78104da17139bd3f49c55a9b8826d0b89cb84064e1786bd104806a139366a49c11ed1882403509c74cda4df5a42d244109cd04e42c0426f537c62079ce8271070d137218d304109cd04e5231a26fd2d262079ce827183571376199721042734138517e09b87477882139a09c3882c4dcbb3be103ce74137c9b1c9b431d9881e73a09bf4b4a4da9ab0e04109cd04e2bd8726f385a62084e6827086981374ed2b1042734138628249bb74d5c881e73a09c1412e4dc5130c40f39d04deef3d26d8dc162079ce826fb66b936e6d93924104da1713a928009c9b351882403509d0614e4e2bd86c104da1713acdb3c9cb9bd9882403509d23ddc4e3b347c8413685c4e76ed7271395c6209b42e273f3e2938bb9f3841201a84e554412702b08e20900d4272e6f6938817d7104806a13926f749c1a52bb0209b42e2746b7293926f73104da17139cba389c6d2a78826d0b89cf4c7c4e3e33fe441201a84e646af271407b620900d42735f43138bec2b841201a84e51533270a716620900d4272c6d0138b589710453c0139204109c391af924882139a09cc2d064e0a096c40f39d04e3fb9326fdb3162079ce827164f8137a0b6341042734139c19089c593df882139a09cbac144e197d5d103ce741393b32c9c15be3881e73a09c6872e4df7b96c40f39d04e3bc5426ffb48f242084e682719c6f137db35b1042734138817d89bc7139a2084e68271d9a4137fa60f1042734138a03dc9bd6bc1b081e73a09c2395a4dd4ed5c40f39d04dfe98426e94ca6207448026f6d7e9370695f1103ce7413865f589bb9885881e73a09c0ca864dda738c40e89004df571c26e4c2e6302084e6827216639381950b1042734139295709c1c02dc2084e682717d859381012f103fac51387b6ac9be646f82084e68271ba1a9382ed57103fac513899cd09bf5b41922079ce8271090993792307103ce74138a2d949bfa49d881d12009c2fc3a4dec454c840f39d04e0e01726f11f7e207448026fe927937455cf040f39d04e159fe26f4fdc62074480270264b1376467724924,by decide +kernel⟩
def w1_30 := cut w1_28 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_30 : Block 1 w1_30 :=
  ⟨9,0x88322c349e5804a4e7ae84c4163b6a4ee8645271b49ce08322c349e94b1e4e9b21cc4163b6a4f0719a273ef7f620b1db527706921395cba748419161a4edee0f2729e6b620c8b0d2754178138b2503106458693ae08cc9c7a369c882c76d49d3643a4e0f66fc4163b6a4e642e526f40dde20b1db5273a299137e351f90419161a4efdcc8273a298e20c8b0d2763edf9393598b106458693b5d6609cbaea3c882c76d49d55ca24e304ecc4163b6a4eba6d12720342f082c76d49d087844e2b61ec414d0f24e6258d2704a846082c76d49d27d364e3b894c414d0f24e721e7270cc826492209b42e275249793864a77104da17139f7bfc9be4147a2084e68273046f13751f6b1042734138e76789b5a97fa0826d0b89d874ea4e39d9dc413685c4e9d4fc270983a6882139a09d0003c4df58fbc4109cd04e49d7b26e755d62084e68272cccf1377c02792104da171391bfd09b959738826d0b89cae5d44ddb8f3e104da171387fe4c9b46dc58826d0b89c609da4dd69d3c41201a84e0e39026da2c564882139a09c054e24d85fb1c4109cd04e1307526cb783f082139a09bb71e84d81035c40f39d04db946826af4596082139a09bd82c24d9206dc40f39d04dc9e6026b7d3de48209b42e2733911937b0583104da17139db6889bf8c0fc209b42e27203431379cc7b104806a13879ac09b8a0c58209b42e2728231937de28f104806a138b98409baaee1922084e68271195b9372797f103ce74138047209b4f51782084e68271989c9376923b103ce74138447389b704879082139a09bf8c104da2cd2c40f39d04dda48f26c04376082139a09c18dd84db356bc40f39d04dea6f926d2554e2079ce826eb86c13644a4f4924,by decide +kernel⟩
theorem r1_28 : Covered 1 w1_28 := .branch w1_28 2 r1_29.cover r1_30.cover
def w1_31 := cut w1_27 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_31 : Block 1 w1_31 :=
  ⟨6,0x220c8b0d27e26e993b484cb106458693f883309de2fb3c20c8b0d27bc55d13a1242b106458693e59b949dd0c89882c76d49ea69ca4ea492ec9104da1713cf7bc89c92b158826d0b89eb7b044e69833e104da1713bc5f689c80555882139a09d5b3424dfb906c104da1713c3fef89cc11bb882139a09d98eda4e1c54fc90419161a5019bd62787fdee20c8b0d27d9a4e13c1c6671058eda93dc21889d874e9820c8b0d27e7a0393b8741b9104da1713de36489d117e18826d0b89f29e904ea70ebe104da1713cb64209d0003b882139a09dd4d184e3c293c104da1713d28f809d3d12d882139a09e0ee4a4e5b0f9c92,by decide +kernel⟩
theorem r1_27 : Covered 1 w1_27 := .branch w1_27 1 r1_28 r1_31.cover
def w1_32 := cut w1_26 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_32 : Block 1 w1_32 :=
  ⟨10,0x4424cfc450ec1f127f08eb621267e228507b213e50803441ee2e0506779827acff9e20f717027ff86e13c33013107b8b8140705b49e58049c821267e2289081693f40fab107b8b81427707c9f2cdc9883dc5c0a0a6f964f4a58ed210933f1140e1e1c9e8d56788499f88a0aab304fa8e6dc421d53c5012e5627b2e1ae421267e227f5eb693cf18cf108754f13ea39b89df17d7821267e22804a4413d6ec03108754f13f1ad909e7e4d18843aa789f40e584f186c1d2441ee2e04fb2a3d278179fe20dfc4627b7b6613afc21b041ee2e04fd03eb2791360620dfc4627c6b2a13b7b83b2107b8b813d970d89db7f79883dc5c09e7e4d24eb4e57d106fe2313c89b049d2ffe18837f1189df77de4e70d75d041ee2e04f83f0f277ddf7620f717027aecef13b53cfb441bf88c4f40f86275c119620dfc462785a3d13a451d7106fe2313c6a5609d424b5c9208499f88a0e2ad04f83f0ec424cfc4508c71c27d09b4f08499f88a04ba924f7a11fc421d53c4fe39ee27aeceee210ea9e27ded1e13cdcb57410933f114105f5c9f2f1718843aa789fff4664f5504fc9107b8b813fb3ccc9e81f0b8837f1189f54ec64efdcc7c107b8b8140230ec9ebd3718837f1189f8d43e4f1bcd9c841ee2e04fa136a278d4abe20f717027b641113bd053b107b8b813decb1c9e069a7c8837f1189ebd3724ed7597c41bf88c4f29a8e2758645620dfc46279c41093b8715b106a19613c5c66c9d8061592083dc5c09f7b2d84f38820c41ee2e04f97d4b278925968837f1189ef6b004ef5a48c41bf88c4f472162767aefe20dfc4627aac3913b7943b9249,by decide +kernel⟩
theorem r1_26 : Covered 1 w1_26 := .branch w1_26 0 r1_27 r1_32.cover
theorem r1_18 : Covered 1 w1_18 := .branch w1_18 2 r1_19 r1_26
def w1_33 := cut w1_17 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_33 : Block 1 w1_33 :=
  ⟨7,0x221267e22922654140fba4b10933f114604550a05b475883dc5c0a1f9bee4fa6c57c10933f1146cf2ac9fc4197c88322c34a217cd24f2fcc1c419161a513f21327b5d34708322c34a0efcc44f1f1b8c413685c4ff228a2771bb1e209b42e27d39e293a5a94b41064586942b56249eb7b038826d0b8a051fd64ed4db0c90424cfc4529be102856ac4621267e2290789294066f574419161a519b61f27d1f1e620c8b0d286fa9913e53d1f104da17141715049e1ecdf820c8b0d2886f3d93d1973b92,by decide +kernel⟩
theorem r1_17 : Covered 1 w1_17 := .branch w1_17 1 r1_18 r1_33.cover
def w1_34 := cut w1_16 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_34 : Block 1 w1_34 :=
  ⟨10,0x887bb7dca88e91451bd7f1c4310e6e534781b28a5738e2188737295b9eb942cedbb410f76fb80000004a44a76188621cdca733094512102cc843ddbee52f6f712892b44e21eedf7299334a14574c13843ddbee5261e20288812d621bb15628eff6c94362c3310dd8ab145e4f98a1170b7886ec558a3290ee50a8f76e410f76fb94a4da88a29161f886ec558a425a9850c5842c910c439b947cc5a0a140e6d8855bbc4a2dffba501ab0dc10c439b94894ec4a1b35378855bbc4a34700a5055597c84310e6e515d3052829bf4e2188737287ac9d141239df10b7c71942cdc5ca00c2a3821887372888c98940910d7910ab778942f602c9f9afa38855bbc4a1b35384febd6ce10ab778941c47009f861cb884fa530a05d2644f7fd31c10ab778942374e89fc3373884fa530a0974f24f9ebfec904310e6e519179d2846e9ce2188737289658c1410629b10c439b9451bc54a0bbd93c8855bbc4a21eb1e5009487c42adde250a9a7f27ffa03e213e94c2833ebc13ef30c3042adde250c49b627ecef8724821eedf729bdb5794645e7310f76fb94b065b0a2fb76b886ec558a484b0850fbf8ac10f76fb94bb1e30a35eae1886ec558a4dd128512ef5cc910c439b9494ffa0a118e3788621cdca4fee3c50c00cae10c439b947095d0a0f2d8d8855bbc4a28326e50417d6c42adde250deb0427fb0b2e2156ef1287bf4714045ad3904310e6e51efda22856e7262156ef128b835a140af817249,by decide +kernel⟩
theorem r1_16 : Covered 1 w1_16 := .branch w1_16 0 r1_17 r1_34.cover
theorem r1_14 : Covered 1 w1_14 := .branch w1_14 2 r1_15.cover r1_16
def w1_35 := cut w1_13 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_35 : Block 1 w1_35 :=
  ⟨6,0x221eedf7000000094c160d710f76fb80000004a3c085f887bb7dc00000025244ca7e4424cfc400000012877e1ee21267e229b0ba894354b4f106458694974fc49f8e0f1821267e20000000944fc84b106458694ac40e4a06d06392087bb7dc000000253b047bc43ddbee0000001294df07e88499f88000000251aefacc424cfc40000001284c032621267e20000000943b07e792,by decide +kernel⟩
theorem r1_13 : Covered 1 w1_13 := .branch w1_13 1 r1_14 r1_35.cover
def w1_36 := cut w1_12 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_36 : Block 1 w1_36 :=
  ⟨10,0x111de62380000004abdc84988b2a19c0000002550f80bc45950ce000000129f6a766823bcc47000000095a0533b116543380000004a9289ad908ef311c000000254c80abc477988e00000012a8fd78f08ef311c00000025499e23c468129400000012a193606234094a2ac362214e6c7fb411de62380000004a9e849788d02528000000253fac8dc9116543380000004a78f4b588968684aa8840852c422dc116543380000004a8491eb8896868400000025326693c845950ce551faf22998a11622ca8672a30f1994a649db116543395238368a59add9c88968684a8491ec522cecec44b43425363720290b7aee2223dd0297186f9464fd5f044b43425392455292652e62223dd029899d19472c45b24116543380000004a7248a988b2a19c000000252fe4eed112d0d080000004a526d4388968684a77b9a251feb51c44b434253e61972917794724823bcc470000000955aa1d711de62380000004ab52181c23bcc4700000009550625f11a04a500000004a89ab05823bcc4700000009560a29f11a04a500000004a9269879222ca867000000094dedabb116543380000004a787525c22ca867000000094d5878b112d0d080000004a5d8f17889686840000002525bdb0d045950ce000000129d08c2e225a1a1000000094aafbe3249,by decide +kernel⟩
theorem r1_12 : Covered 1 w1_12 := .branch w1_12 0 r1_13 r1_36.cover
def w1_37 := cut w1_11 2 true
def w1_38 := cut w1_37 0 false
def w1_39 := cut w1_38 1 false
def w1_40 := cut w1_39 2 false
def w1_41 := cut w1_40 0 false
def w1_42 := cut w1_41 1 false
def w1_43 := cut w1_42 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_43 : Block 1 w1_43 :=
  ⟨11,0x110933f1141deddc9e21895883dc5c09fe059e4ed5f8cc41ee2e04fa27cd2743293e821267e22859db793e89f3310933f11419dbb09ea8a75a20f71702816d1d93c677c3107b8b813f090d49d96dfd883dc5c09fc23ae4eec905e48424cfc44fbbda4276076d621267e227ee32313b8f27f8424cfc44f6ce6227384d7e21267e227c703a93b63853108754f13d27db49d2826f9220f7170279982e938d8bcb107b8b813d514ec9cb3acdc20f71702771e50138acc13106fe2313a7bad09bcb1cf820f71702782d899393c3cf106fe2313b04d909c13a8b9208499f889ff800c4f05b12c424cfc4501ab0e2793530708499f889f5c71a4efafe7c421d53c4f6a89c275b4a8e08499f889f9afa44f1c28ec421d53c4f8a2e3276c114e4883dc5c09ee961c4e7c85dc41ee2e04f94201277146ce20dfc4627a845113a790132107b8b813c9a9849ce3ebb8837f1189dc51b44e2d209c107b8b813d1aad09d27ce18837f1189e05e804e4f75fc924419161a4f67d3a27257d6620c8b0d277c330937ec1e3106458693c677c49c3db85c8826d0b89dbd5504dbf255c413685c4e6e30826b7716e209b42e274837a9364e12f90419161a4fa6c58274837a620c8b0d279d33493906dff106458693d67fd09cc73bdc8826d0b89dfeb5c4e062ccc413685c4f1f1b927141e5f0826d0b89d637404db72b0c413685c4ed2133270f6ade2084e682746e7e9376762b248419161a4ea95c326d54ace20c8b0d2765b7f938522db1058eda93a1aba09b9e145908322c349cb3ace4d9fb53c4163b6a4e148b726acd24608322c349cf90bc4dc462bc4163b6a4e379fe26bf5d1e48826d0b89c3db864d64765c4109cd04dd94b7268f0ff60826d0b89c837004d89528c4109cd04dfc8c426a1b21e4209b42e26e78519344d70f1042734136254a499eb1c3882139a09ac24d04cccdc0d0413685c4df284326b0933e209b42e26e55db134e36af44109cd04dad32a268d920e2084e6826c2ab5933cb103490419161a4eec906271bcfee20b1db5275418b937ca10b0419161a4f0cc05272cdeee20b1db52764614138541972106458693a790149bd02a3882c76d49cb37bc4dcabb5c4163b6a4e3255f26d169b6820c8b0d275f843938c957b106458693a5ffc49c159e9a20b1db5273d742937b63071058eda9390cc089b8be5f882c76d49ca79ae4dd7260e49104da171398e77c9b5a653882139a09c3dab84d67ab1c104da1713a1242c9ba0333882139a09c805564d8af76c8413685c4e1506626c2ab56209b42e26ee215935756d3104da17137b63089ade7a7c882139a09ba03344d3fbbac4109cd04d9710d268bd6462084e6826d4466134a707f90413685c4e3693a26d4465e209b42e26ff4c193603833104da171383d9c09b248cbc882139a09bc26124d6357ac4109cd04df20a426ba6427082139a09b7395e4d3b989c4109cd04dcacba26b7e12e2079ce826d435093534c3b24924,by decide +kernel⟩
def w1_44 := cut w1_42 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_44 : Block 1 w1_44 :=
  ⟨8,0x4424cfc44ff4a1c273f036e20f717027b5057137c15970424cfc450380c92764aea620f717027d7808938f546b210933f113d523309c5761788499f889e0791a4dd8da5d107b8b813b257549b3b53d883dc5c09ca4fbe4d4a7b6c41ee2e04e784a826b962c7208499f889f34bec4e784a7c424cfc44f27c9a27135cee21267e227a569393930a2f9107b8b813bb635c9bd7db5883dc5c09e218964e118d3e107b8b813a7465c9b34141883dc5c09d81db64dc04c0e49106458693b7a7209ac38658826d0b89ca4aa84d25276c413685c4e019f2266925ee820c8b0d2792914138067c7106458693b57e349b60d0fa209b42e274d37e135d0ae3104da171389b2d49a454118826d0b89c95f5a4d49427e48419161a4e3d51b26875ee620c8b0d26e2a6d132ecd1f1064586937afb6c99c8b4fc8826d0b89b133044c7eeafc413685c4db0688265421e70826d0b89a6e7564c2b041c413685c4d5eb0e264e674e2084e68268bdf093154237241064586939893fc9abd61b88322c349d0ca504d85237e1064586938463509aa6ba9882c76d49b96e824d0c77bc1064586938d8bcc9af4137882c76d49be0fba4d338f6c9104da1713758dd499a12578826d0b89bf60f24cf7db1e104da17136148e0998ab29882139a09a7d3684c7e019c104da17136aa56899d9b99882139a09ac8ecc4ca5f19c924,by decide +kernel⟩
theorem r1_42 : Covered 1 w1_42 := .branch w1_42 2 r1_43.cover r1_44.cover
def w1_45 := cut w1_41 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_45 : Block 1 w1_45 :=
  ⟨6,0x4424cfc4512f09e279afeb621267e228b6de313df7b778424cfc45092caa274a158e21267e22869eac13da82b7107b8b81412d4bc9dbd38f9220c8b0d280da469386a7d3106458694173c949ccb80bc20c8b0d27bef6f13819107104da1713bc906c9aeefc5820c8b0d27e100c9394954f104da1713cdf8149b8a6859208499f88a35191c4fc2018c424cfc451e04302801272f08499f88a2225b44faf010c41ee2e0508a2362792913e08499f88a295ce44ff02cec41ee2e050c54ba27b3e9ce488322c34a135c4a4eacee6c419161a50d52d427bcd6c6209b42e28273e513bc101b21064586940093989d34df78826d0b89ef35b24e0ee7dc1064586940fba4c9dbd54f8826d0b89f6f7da4e54b0ac92,by decide +kernel⟩
theorem r1_41 : Covered 1 w1_41 := .branch w1_41 1 r1_42 r1_45.cover
def w1_46 := cut w1_40 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_46 : Block 1 w1_46 :=
  ⟨10,0x221eedf729c2ee09458a61f10f76fb94acac20a186569887bb7dca5dbb4251074cee44310e6e527b5de2826fc0e218873728d22f413eb585f10c439b94789c409fe9437c821eedf729f6a7694789c3f10f76fb94d6661ca28f5b9a218873729742689434f55f10c439b94873904a07019188621cdca4a795c5077b76e4843ddbee5216a5a2810eb5621eedf7292a066943c3f5310dd8ab1473914ca0d0b759087bb7dca2f18e25009665c43762ac50f0fd527bf4be6087bb7dca370e565050bb9c43762ac51322c627e3c426488621cdca20e99e4f96c5bc42adde2507e62127856b1e08621cdca28f5ba4fdee11c42adde250c045d27aa465e4218873728342dd93bcb9c710ab77893f7b8489d71a7d8855bbc49f1cd364e66532d04310e6e50ab12527c734d62188737282e09693cf5deb442adde250232392781e4662156ef127d8cf513aca22b10ab77893f4f79c9dae4ddc92087bb7dca51bb5c51322c5c43762ac520984d28558926087bb7dca58845c516fac3c43762ac5241355287507e6421eedf728fa3c61438dc1b10f76fb9469c738a1287e3a21bb15628b7d62141704b310dd8ab144884c4a01938ba087bb7dca459d9e5122130c43ddbee51e0a98286a031e886ec558a35321e509c375c43762ac51400692826f4ee21bb15628ae8a2141b4b2f9244310e6e5184629281191c62156ef1287f39d93e697d704310e6e51bd7f22831d15e2156ef1289c7fe93f71917210c439b943a83f49fa7bcd88621cdca0f93784f8420cc4310e6e509c37627d302c722156ef12831d1613d2b49b10ab77893fd4ae89df596d8855bbc4a02b1204f1d78ee410c439b94495a28a02b11f88621cdca175d064fc6f8cc4310e6e50d8b0d27f37e8f22156ef128413fd13e381d310ab77894281cdc9f5c719c2156ef1281a7c993cfcc8f10ab7789414dfa89f472c1884fa530a0212fc4f5ffa1c9249,by decide +kernel⟩
theorem r1_40 : Covered 1 w1_40 := .branch w1_40 0 r1_41 r1_46.cover
def w1_47 := cut w1_39 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_47 : Block 1 w1_47 :=
  ⟨10,0x887bb7dca5189344f8b62ac4310e6e5175f6d2789904e21887372869ced939a0e77410f76fb94c418a8a1a73b5887bb7dca4e7cd0502f4f4d10c439b948008349f7148b88621cdca23a1444f1305ac4310e6e516298827b11a9f2421eedf7287dbaf13b7fa9b10f76fb945203e49e6d1f7c21eedf72829fed938c986710f76fb9428c4dc9e3730b886ec558a02d01a4e8bb24c910c439b93f7d9c89b766e988621cdca05e9ea4e156f0e10c439b93cda3f09b3f6f78855bbc49d4ced24d0c13bc10c439b93e242149bf5b438855bbc49df55124d690dfc9043ddbee5190bc027c4842621eedf728eac8c93f5db4f843ddbee50ee2d127b7763e21bb15628319ed13b83143043ddbee513561927df148e21bb156285605293cc6cff244310e6e507b3392735b00e2188737286195a93d2aeaf10ab778940e2cd49d7a497908621cdc9faeda84e51b13c42adde24f4abac26e0d7ae08621cdca043ad64ea457bc42adde24f96c5c270b098649221267e2282e1ff137b719310933f113d9fd2c9a829d988499f889f7148c4d9c62fe4419161a4f3f1b9266258be20c8b0d27230ba9305a467106458693a68a9898eaa4dc821267e228764ea13a68a9710933f1140152109be64ed88499f88a09bf044e45b6ee4419161a4f8c74026bc121620c8b0d27eae861372dcdf8419161a4eea1982667d3c620c8b0d279afeb936d890b104da1713aa2ed89a4b5a592421267e2275fdd39324aaab10933f113c4c16c99e11b1c21267e2270ab78931ddccf107b8b81360ddd497c3a83821267e22735b01133592f7107b8b81376cb48988523b9220c8b0d26ce31812ff3b5b104da17134254b096cc665820c8b0d26f993b93172be7104da1713587720978fb71908322c3499e11b24b4b33ac413685c4c5cafa2586953e209b42e2602c6692ace3e7410645869352838c975bbaf8826d0b899700284b704b7c413685c4c6246c258c16569208499f889ec46a84ddb2d1c41ee2e04ed466b26a5071608499f889f5ac304e2ea9bc41ee2e04f2134726cfa426421267e2275e926134c2f5f107b8b8138baa70993db41821267e227856b21376c20f10933f113ae34fc9b0dc83a20f7170273f0371352d2cb107b8b8138aec3099ed92da488322c349c8b6de4cb8013c413685c4db62432612824608322c349d285644d0efebc413685c4e06442263ee5b6420c8b0d26cfa42931891af10645869352d2cc9818059a209b42e26877f612f3b8c3104da171323bfbc96f06b98826d0b899754684ba68c7e41064586937c1598997546788322c349ae9ff04c65c11c419161a4d9da9f264881372209b42e26b0e19930a43af104da1713394dc497a792b8826d0b89a1d7ba4bfff01e4924,by decide +kernel⟩
theorem r1_39 : Covered 1 w1_39 := .branch w1_39 2 r1_40 r1_47.cover
def w1_48 := cut w1_38 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_48 : Block 1 w1_48 :=
  ⟨7,0x110f76fb953f831ca20eb7f887bb7dcaadffbe519d7b1e10f76fb94f23b54a1b866f88621cdca569aa44fbbf05c10f76fb9510f5f0a2ebed988621cdca66b17a505c3fdc910933f114b5b3f89d83a9388499f88a6a7e804f64e30e10933f114675ec89d302d388322c34a105b004d7098ec10933f1148907509e7e37188322c34a21f0d64e1e7f4c9043ddbee562abd329120e9e21eedf72a5841a9480083310c439b94e9eec0a1d93a7821eedf72a87c06149ed77710c439b9502fe4ca2db78b9221267e229e15421443e1ab106458694ad64789fef835821267e22a11c06141eca4f8424cfc4529bebd27eae85e20c8b0d28c689093d6af671064586943d7dc89d77667a08499f88a60b06c505cf24c419161a51fc1d427f1863e20c8b0d28b4c9b93d23e6f492,by decide +kernel⟩
theorem r1_38 : Covered 1 w1_38 := .branch w1_38 1 r1_39 r1_48.cover
def w1_49 := cut w1_37 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_49 : Block 1 w1_49 :=
  ⟨10,0x223bcc472cc2011955a603b11de62395fe4b34a84fca388ef311cb0bbf5654aee1de445950ce577ffd0299f93ee22ca8672af3b85147e3b0311654339595c634a518933c823bcc4700000009595c63311de62380000004aa4e6e7a22ca86700000009510f5ef116543395ae4274a620c5388b2a19c00000025385dc0e48477988e56c43c329f9bb2e234094a2add9a114b7b5c30477988e57313fe2a3eba96234094a2b16e9a14dbc697211de623956219d8a69aaeb88ef311ca9cfc8252a5606d11a04a5151f5d4ca46efd388d02528a72d158518e415c468129453dbecb28ee902f208ef311cabfb9b653dbecac477988e552683d299c4dce23bcc472ab0c6e94df1ffb911a04a5153e2d24a598f8f88d02528a83b24652280a3c4681294545b8f829378acf2488b2a19ca95dc3c51c6a56c44b4342539f40528556bde08b2a19caa4e6e8525d504c44b4342541d68628a407c6422ca86729b78d314478043116543394a0fc38a0e6d4388b2a19ca598f9050c5aeae444b4342525d505280069e6225a1a128b6e2893d533af112d0d0946e63109f551c1c822ca86729f8281146e630f116543394c44de4a227ce588b2a19ca6a46e4515e2b3e444b434252a2d72285189b6225a1a129724dd143b8b43844b434252016da27fe1486225a1a12922bfa143518db1111ee8146f7760a09370f924823bcc472bc85c4953e2d2311a04a515a4a9b8a7e0a03823bcc470000000955973c711a04a515ba8dcca8c6327908ef311caccaa76545b8f7c477988e559914b29de57b623bcc472ae695414fe4f8b911a04a5155973c8a6a46e388d02528a92bf0252b2583c468129454ccdea29baff0e2304d1b2a25c0a94bc79bb2411de62395afe0e0a999bd388ef311cabfbc1654323f4c477988e562b47f2a33e2af2234094a2ae2aa114f254fb11a04a515401550a65bab588d02528aa60da8536637ce49116543395645f64a5c937388968684a91a75a5273e67c44b434253f615528eac8c6822ca8672af721294d74bc3112d0d0953bd2a4a4a8199908b2a19ca856f1652457f3c45950ce54631942942eb1708b2a19ca71f1ec522be32c452346a530b1d228d248be08b2a19ca792a7e526cf79c452346a534655d28f397de488968684a64564c5135618c44b4342535d2f128bc638708968684a50bac6511c620c4447ba051ffb9b2849aa0e08968684a5850d851608e4c4447ba0523de5d286c894e4822ca8672a6405614b0a1af116543394ffe5dca554c5588a468d4a6fc09852261aec1165433950c9b04a5c870188a468d4a76478a5261670c9112d0d094e50930a370e5588968684a78f4b651f478be112d0d094bee920a341faf8888f740a4f0ebe511b09dc112d0d094cc508ca3bb8838888f740a55efa451594ecc9249,by decide +kernel⟩
theorem r1_37 : Covered 1 w1_37 := .branch w1_37 0 r1_38 r1_49.cover
theorem r1_11 : Covered 1 w1_11 := .branch w1_11 2 r1_12 r1_37
def w1_50 := cut w1_10 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_50 : Block 1 w1_50 :=
  ⟨7,0x223bcc47000000095b8e7af11de62380000004af64ff5c23bcc47000000095a8eeeb116543380000004a8fb459823bcc47000000095dfff3f116543380000004aadffbd9221eedf7000000094a08cf710f76fb80000004a6f7d23c21eedf72bd93fd9492a6f710933f1156736f0a29505f88499f88a8f85fe500a6cad043ddbee000000129a9f9fe21267e20000000944af0a72411de62380000004b098b3788ef311c000000258b4f12e11de62380000004b04d45f88b2a19c0000002562abd2c11de62380000004b1371ad88b2a19c000000256b2087c910f76fb80000004a879155887bb7dc000000254c86e0e10f76fb80000004a84701788499f8800000025210e7cc10f76fb80000004a97b76d88499f88000000252beb24c92,by decide +kernel⟩
theorem r1_10 : Covered 1 w1_10 := .branch w1_10 1 r1_11 r1_50.cover
def w1_51 := cut w1_9 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_51 : Block 1 w1_51 :=
  ⟨11,0x89036d9000000025cc9d79c481b6c800000012d8a7ba6240db640000000962f444341206db200000004bbac07789036d9000000025c31681c481b6c800000012d0b9786240db640000000969e8dcb921206db200000004b4c633f89036d90000000257e274ec481b6c800000012c5ec6372240db640000000961734331206db200000004ac9240d8240db64000000095cc4ff78481b6c800000012aea6796240db642c663e61541230b1206db2164ba4e4ab10cebc240db642bca130953227af1206db215a3fd88a771a3b8240db642bff15a1553ca271206db215bfe7b8a9cfc8189036d90acc86c45445a36d241206db200000004ad8e9ed89036d90000000255fdcdac481b6c8585ad072ae3933e240db642bb0d481530e74f0481b6c800000012a99ae07248240db64000000096ea33ef1206db200000004b2c785b89036d90000000259d8e56e4481b6c800000012bf194ce240db6400000009618b6038481b6c800000012bc17d56240db64000000095afe0df1206db200000004ab2ae2589036d90000000255ea63ce41206db200000004b017ca989036d900000002574ddaec481b6c800000012b19590e240db640000000959bb47b9249,by decide +kernel⟩
theorem r1_9 : Covered 1 w1_9 := .branch w1_9 0 r1_10 r1_51.cover
theorem r1_7 : Covered 1 w1_7 := .branch w1_7 2 r1_8.cover r1_9
def w1_52 := cut w1_6 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_52 : Block 1 w1_52 :=
  ⟨8,0x4481b6c8000000130ba8da6240db640000000986a2f078481b6c8000000130a4e606240db64000000097543e1f0481b6c800000012f18ce17223bcc470000000975817ff10f76fb80000004b247d33823bcc470000000978046b710f76fb80000004b41549f908ef311c00000025b54deec477988e00000012c95a5c6887bb7dc0000002570e8d4c43ddbee00000012a6c5ea6823bcc470000000970eee0b11de62380000004b4a428988ef311c00000025a9cca3e443ddbee00000012c1cc36621eedf70000000959285f3490481b6c800000012e79352e23bcc4700000009590a9732,by decide +kernel⟩
theorem r1_6 : Covered 1 w1_6 := .branch w1_6 1 r1_7 r1_52.cover
theorem r1_4 : Covered 1 w1_4 := .branch w1_4 2 r1_5.cover r1_6
def w1_53 := cut w1_3 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_53 : Block 1 w1_53 :=
  ⟨7,0x4481b6c8000000136114246240db6400000009a3887d34477988e000000134cc5f5e23bcc4700000009a093733443ddbee000000132b4d78621eedf70000000990267ef411de62380000004ccc3b5d887bb7dc000000262578c5c11de62380000004c23da9fc8240db640000000992199d711de62380000004c02dc6988ef311c00000025f54f19e11de62380000004c238f71887bb7dc00000025ced555c11de62380000004ba094bbc8240db64000000096a9c10f9,by decide +kernel⟩
theorem r1_3 : Covered 1 w1_3 := .branch w1_3 1 r1_4 r1_53.cover
def w1_54 := cut w1_2 2 true
def w1_55 := cut w1_54 1 false
def w1_56 := cut w1_55 2 false
def w1_57 := cut w1_56 1 false
def w1_58 := cut w1_57 2 false
def w1_59 := cut w1_58 0 false
def w1_60 := cut w1_59 1 false
def w1_61 := cut w1_60 2 false
def w1_62 := cut w1_61 0 false
def w1_63 := cut w1_62 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_63 : Block 1 w1_63 :=
  ⟨9,0x443ddbee4fdbe742625271e21887372754d5a92f28c8f10c439b937c6158960e249a087bb7dca1430d64df1855c43ddbee4ff0f2d269b87fe88621cdc9eedc724cb92bac4310e6e4ec4a0025fe518e9087bb7dc9cda48e4b8707fc43ddbee4d3fa7c2560a00e21eedf726d931092d0331b910c439b9330cd809482c4988621cdc9a6e2004ac22f6e10c439b9300ce5092f22dd88621cdc98f486c49fd620e410f76fb93b6010c98f486b887bb7dc9e7c77c4cec4b8e10f76fb93880f7497762e5887bb7dc9d12b8a4c3046de44310e6e4da6001259ed6c62188737270813f12ed00fb84310e6e4cec4b9253e20d6218873726acba792bd77af924424cfc44d734ff254255e621267e2265c95d926fc5cb4419161a4c38bed249d346e20c8b0d25819ac921c8e5f106458692df1f9891f2157c821267e227242c812df1f9710933f113651334957b86ba20c8b0d268aea4128ed8a3106458692fc2b3492f4a7188322c3498bfca849f63e8e48424cfc44b8474b247b6c0e21267e225fe519125f1abf8424cfc44ac22f72415f0fe21267e2259ed6c922d460b91064586929046e88f4e86588322c34957b86c4831c90e1064586925f1ac08f06ac98826d0b891af70046d977dc1064586927f2100901e2778826d0b892b45c04767c90c90424cfc44c6fc3724fe41fe21267e2266efcc129dd33b8424cfc44bb403f24ed8a4620f7170258b1c0124e2d770424cfc44c2557d252b7b4620f717025c4d6e126db9af24419161a4b35367245b538620c8b0d25d3cd7124d82778419161a4a774cf244a907e209b42e24eb9f691fc145f0419161a4aeced6248ad58e209b42e2527898921ccfef249043ddbee515596b270813ee218873728190de9365133310c439b93e15adc99bbf2fa087bb7dca3f1d824ed69e3c4310e6e50dc338272e514e2188737281a678136b0b374843ddbee4f9fea126acba7621eedf727fe95e13707837843ddbee4eeddd12650401621eedf727a6ef29342f96f910c439b939d69f0984aaf988621cdc9dad3c84c91cc8e10c439b93707838980bf7d8855bbc49a54b5e4b6a601c10c439b93896bcc98e6dfb8855bbc49b203424bd9ea7c9043ddbee50561cd2712d79621eedf728556be13a13f83843ddbee4fa97cc26b94c3e21eedf7280069e93752df3910c439b93ccca2899f307588621cdc9f16c564d5c9d2e10c439b93a13f8499b84118855bbc49be295c4c44a0bc10c439b93b7fa9c9a805c98855bbc49c9c1604caaa3fc924424cfc44f0aeac262ff29e21267e226fd60a92e9e6b710933f1139728a8982a293c88322c349bbfe924b27531c419161a4cca4a525367a0620c8b0d2697fe792b7a69390424cfc44fbbf062697fe7621267e2275d072131f717310933f113c4c82899c39ddc88322c349d302d44bff684c419161a4d911c525a5aaae20c8b0d26f6e3292ecd1e79210933f11351d9cc95d9dab88499f889b5859c4b5d8abe10933f113247324959b527883dc5c097f06564a2fd40c10933f1133e60ec967ea4d883dc5c098c3d2a4aa3a4dc9106458693054528949e2618826d0b896f4bba49b01b7c1064586931f71749583a2d8826d0b897ca2004a2503cc8419161a4b5d8ac24c86e66209b42e2560e8b923c2ff30419161a4bc948925036f1e209b42e2597cf4125a3ecf2410933f113831a54979291188499f889cd073c4c30488e10933f11357274c97582c3883dc5c0998de4e4b127e1c10933f1136ecdd498282c7883dc5c09a4eda64b7c82bc91064586933873bc965f3cf8826d0b898961404a94e85c1064586935053b497313998826d0b89958d724affecdc8419161a4c30489253beab6209b42e25cc4e6927706530419161a4c92aab2571f346209b42e25fe76b92928fbf2492,by decide +kernel⟩
def w1_64 := cut w1_62 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_64 : Block 1 w1_64 :=
  ⟨6,0x887bb7dca53e2be4e04967c43ddbee534edbb277045a7087bb7dca283a624dc97d2c4310e6e501324e2645663e087bb7dca3f8b464ea9ab4c4310e6e50d4e4926b9a7f6488499f88a0891e44cc5dbdc419161a4f11a1b25c165d608499f88a20480a4da9f33c419161a4fd69042637a3c6421267e2277045a92d1e8671064586936a7cd093ffbcb821267e227d4db0930e2fb31064586939eafc895f3bdd92087bb7dca7dc42e4fa9b60c43ddbee547da2d283083e7087bb7dca54bbd24f76e38c4310e6e518539627242c7e087bb7dca67e4fc50321bcc4310e6e5224f452785755e488499f88a35d55a4e7abf1c419161a5089cc826a3f74608499f88a49537c4e0dccae10933f1141841f49a2ba8f88322c349e727b24bdf41bc10933f11441d7009bbfe9188322c349fccaa44cb128ac92,by decide +kernel⟩
theorem r1_62 : Covered 1 w1_62 := .branch w1_62 1 r1_63.cover r1_64.cover
def w1_65 := cut w1_61 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_65 : Block 1 w1_65 :=
  ⟨9,0x111de62395ef8d94a5ac0b588ef311cabad24e516bb44c477988e5675f27291a2777222ca8672a7571f141d5bc7116543395635a6ca283a61c22ca86729c9d77940e7677112d0d0949b29ac9e079db822ca8672a2027c13f6f9cf90477988e58bd1112a2027be23bcc472b82df314bad57311de62395e1a788a723391c88b2a19cad4777651fc5a2c45950ce54dcae02850c35622ca8672ab4c07945565ab9211de623951f4414a2542b988d02528a6b539e4ff8b62c11de62395498d50a3ec5e188d02528a8153b050cc9fbc8477988e531bb712837993e23bcc47293407e13ec88d74468129451f62f1279df33e234094a28a0731939f35ef411de62394f3ba3ca281cc588ef311ca640ca250898a7d11a04a514ac241ca02b3b188d02528a4012e44f5c772d2445950ce52344ef2761827e225a1a128850be13623abf045950ce52eb55d27cf7bf6225a1a128e4294939b491b21165433943327f09c0859588b2a19c9f564164d4300ac45950ce50159d926dcc3772225a1a127cf7bf9331faf7112d0d0939de5c4980905d889686849dcc4624c7f794e41165433946397e89dcc46188b2a19ca0f6f904e2b179c45950ce50dcdb7274bea872225a1a12834245136c9883112d0d093d3fc7499eaaa9889686849f6a4584d663b4e490477988e55bf54d29584836234094a2a551ed946397e70477988e564920729ad0896234094a2a9d1b7948fb5f7211de623951c66f8a4012e388ef311ca78ff6c514ea10d11a04a514d6844ca1b9b6d88d02528a55e47850294acd0477988e55048c3295791de23bcc472a2fca7148093434468129453f376628c944fe234094a29a6abb1439112f49116543394e46724a0d091388968684a4ead0a4f3e3bdc11654339509f948a23fc9d88968684a6244864ffd2bbc845950ce523ed7e27da915e22ca867289ceb713bff7f711654339464a2809ec6ae7c88968684a23fc9e4e895c4c44b43425015d4026e926ee225a1a12839111138e6b739045950ce52ded712839110e22ca86728f387813f096331165433948ddfa8a03a017c88968684a38d4ae4f4dde4c44b434250ca287274e3d26225a1a1288f00893beb44b9249,by decide +kernel⟩
theorem r1_61 : Covered 1 w1_61 := .branch w1_61 0 r1_62 r1_65.cover
def w1_66 := cut w1_60 2 true
def w1_67 := cut w1_66 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_67 : Block 1 w1_67 :=
  ⟨9,0x887bb7dc9e53a8249c2430c43ddbee5024656257a8087087bb7dc9b36784497412bc4310e6e4c4aa182406bc16087bb7dc9d467404aabf9cc4310e6e4d5bf9f24a84156488499f88991c1f4485c96bc419161a4b38f3c23788c9608499f889b352dc499a318c419161a4c4eeea241d02d6421267e2257a80891a8365b106458692668c648a5bebb821267e2260804b91fbe027106458692afd1a48d117cb92087bb7dca2158b04c10096c43ddbee51de03d268a66c7087bb7dc9f2c7da4bcbe36c4310e6e4e57b92253d5c7e087bb7dca0eade44cd549ac4310e6e4f3f15225c6d7be488499f889d237d44abf468c419161a4d4ee3924b4c5c608499f889ee96ca4bcd5fec419161a4e3a1452540a88e421267e2268a66c92491afb106458692f357fc8f91a03821267e227024b41290532f1064586933176f891dff9d92421eedf726010b111ee66d310c439b92aafe748c97c59821eedf7268c09812407a9f10c439b92f2f8dc8f403539087bb7dc94bc01046d79d4c43ddbee4987b9522f92bce88621cdc9203d504566180c4310e6e4828758223e6c7e821eedf725c14f8920a1d5f10f76fb92acfae08e97ebda218873725188b391b0d0ef10c439b9257e2dc8bc6783a488499f8892a105644d7ae0c419161a47ef80a21ae586e08499f8894f5720471584cc424cfc449abe89231c2c3e88322c349248d7e45ab3e9c419161a4852a8f226532be908499f888f4035443edd47c424cfc446c343c21802ab688322c348c70b10426e7fcc419161a4557e7520be396e821267e2246d2011155f9d310933f112016c2488e8367a20c8b0d23bef6b90f98703106458691a98a2485fc931a4821eedf7270c1e2928c459b10c439b9335526c9357d1188621cdc982098a48da401d043ddbee4f03cee25a45eb6218873726e4be992b18d6b10c439b9342c73893f81ffa421eedf726483d41257e2db10f76fb92d04cec911654b887bb7dc9791b3c49216dbe44310e6e4b48bd72402d846218873724f8fbc11cb8a6f10c439b929fa4708f93e17c821eedf726c4758129fa46f10f76fb9312c26493637a7887bb7dc998fd7c4a3c496e44310e6e4c4a4e4249798ee21887372582c451217e36f10c439b92e1c20091de69bc9221267e225c6d7c1214aa3b10933f112b18d6c8efbdada20c8b0d2520a6611bcfad71064586925dcc188c37d57a08499f8899159904977305c424cfc44bca324245525d688322c34968f434482314dc419161a4a84abd23a9a2ce908499f8893f820046a6288c424cfc4489d73d22e5a40e21267e2249798f119b338b910645869205c9f88a8176b88322c34915497645e3d99e106458691d0deb488c491588322c348fb52104509cefe410933f112a115088fb520f88499f88960e24a486b9eee10933f1126ec71c8e0fdfb88499f889482c4a479ce4fe4419161a49378b823403fb620c8b0d24df8b991c5b9838419161a486b9ef22d558b620c8b0d247b6c111914b0f9249,by decide +kernel⟩
def w1_68 := cut w1_66 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_68 : Block 1 w1_68 :=
  ⟨9,0x111de623950abca49e458bd88ef311caa098f6502def1e11de62394ab862c9b0be0b88ef311ca7271c04e9ee61e445950ce51b32c6263e7f7e22ca867294e7231366cf07845950ce502def226180eae225a1a127737ac12b538cb045950ce51241ff26a98146225a1a127f2f41130085872411de62395a0a9bca2483fd88ef311ca8cc5e24fa20cbc477988e5526e8928484f07222ca86729b9bb293a8ce7f1165433950df5a89f2c7d9c22ca86729033d59397dad3112d0d094341dec9a3025f822ca867296b02d93d5a937112d0d09469ee449c3078992423bcc4728940dd934d240f11a04a513f978fc97bcc43823bcc47290cce51394717b11a04a5143805189a0b85f908ef311c9f317984b87ecbc46812944e51c5f2515d7ae08ef311ca12d7ec4d83f83c477988e4fd1e5f2659ce5688d025289eb1e684c354bfc46812944e91d8025b115de9222ca867274f73112a0a843112d0d09354c0a49242377822ca86727d106612ed23b3112d0d09397dad494bc00f908b2a19c9a0b86049a78cec45950ce4c354c02464bf768896868497691da4842ae4c44b43424ae145d23b090e6822ca867270b34c92b85173116543393533ac094166b7a225a1a1266781c1261ee53112d0d09300bf6c915d15ba4823bcc47297bd0413d63ccf11a04a5147190009c2cd31823bcc4729e19271412d62711a04a514a65c849e23549908ef311ca3011c04e91d7fc477988e50c1c4126e42a0688d02528a096b144d4ceafc46812944f8a87b264075be823bcc47292b9c793e2a1eb11de623946789e09d8edd1a234094a28950ae9393ad2f11a04a5141bcca09b12c29a488b2a19ca1213c24ccf037c44b43424f56a4e25c14f8608b2a19ca2d768a4dd369ac44b43425039d9e26483d3e422ca8672788d529300bf6b11654339393ad309668b9ba225a1a126e9b4d92acfadf112d0d093438be893c500fa08b2a19c9ff16c64d0e2f9c45950ce4f3be6826234046889686849d860a04bc8d9dc44b43424d8bc12257f55ae225a1a1270216592e112f39249,by decide +kernel⟩
theorem r1_66 : Covered 1 w1_66 := .branch w1_66 0 r1_67.cover r1_68.cover
theorem r1_60 : Covered 1 w1_60 := .branch w1_60 2 r1_61 r1_66
def w1_69 := cut w1_59 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_69 : Block 1 w1_69 :=
  ⟨8,0x4477988e5a75ab129de31fe22ca8672c13704144ce5cf0477988e5ba377c2ab9adbe22ca8672cb65f594c276af211de62395f37060a16a81b88b2a19caae6b704fabf9ac45950ce540c929270cf23e823bcc472c9142c94a73917116543395b8a280a337b7988b2a19cab229a85024655d2443ddbee55ca3f0274ca0b621267e229afb6092fb1dc7043ddbee572945f28485ede21267e22a6c6ba9381d92b210f76fb94c276b09a0f61b887bb7dca15c65e4b6ad63c43ddbee519bdbd264707cf221267e228485ee1293f14f10933f113870618914da7b88499f889e3572e49ded43e410f76fb952531289e3572d887bb7dca67b7a44d9a96dd10933f1148e388c9910de588499f88a0099804afe9bec424cfc450db68c2603d5c724823bcc472e4add79525312711de62380000004abb6c55c23bcc472d1c4b3150df5a7116543396041710a3bc079823bcc472d8a7ba95635a6b116543396409038a69db759221eedf72c23ef7148e388b10933f11583c0f49f9cf35821eedf72c95a5c94e65e5310933f115c1e9aca294bf19087bb7dcabb6c5650db68bc43ddbee54992b027ba5b2688499f88a732f2a4e69d27c424cfc4519f8d7267dac8621267e229291049376b5939043ddbee56e39ec2881202621267e22a5c7d813ff535f10933f114bcfd1c9d4e6d188499f88a70b93a4f61729e492,by decide +kernel⟩
theorem r1_59 : Covered 1 w1_59 := .branch w1_59 1 r1_60 r1_69.cover
def w1_70 := cut w1_58 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_70 : Block 1 w1_70 :=
  ⟨10,0x4481b6c800000012c0d420e240db642ff59de958d19ff1206db21715b12ca67be4389036d90baf41de5504c7ae41206db200000004b5d94f589036d9000000025922858c481b6c800000012b415376909036d90be3c2a4551f9e7c481b6c85b4d48d2a3add06240db642c8c7589480935b0481b6c85c855fd29f2491f2240db642cd272394aa917b1206db215d72828a36995189036d90abe45e0502205ad0481b6c85aeca7b2a3fc546240db642c5f69e94e4e37f1206db215da2260a433393a4240db642b6a3c91445d3ff1206db2152121e49ef5beb89036d90aac10ea50886a5e4481b6c8539ea852742abfe240db642a3fc5493e62f2f8481b6c852180722717ac3e240db64286d64313379abf0481b6c8530489e27a34b96240db6428e7f4a137feceb241206db21610a9e8a60913b89036d90adc58485180fd5d1206db215537a20a12d7eb89036d90ac154ea51808dfe1206db214f779a8a0907cd89036d90a562c224f0aba5c1206db215294494a26b04589036d90a7006445000c5fc9241206db200000004b0854f389036d90bb040a8557b7a4c481b6c800000012b670f8f2240db642dfbb0a1582a9d31206db216785eb8a78649b8240db642e64ebd15d49f071206db216b26fdcaa4c6a7909036d90b2e0daa54a5124c481b6c85822b83299bd55e89036d90ad6d310525738ec481b6c857527c2298ddb8709036d90aab5d86520f780c481b6c8543d46e28717e1609036d90ac0081052d71b0c481b6c854e975528d932e648240db642d318d01529b0eb1206db215f7c0c4a79dd1d89036d90b0b9a1a54719bde1206db215a572a4a71a9f389036d90ab0b030526ff32c1206db215c70dcca865ccf89036d90ac243f4531c7f1c9249,by decide +kernel⟩
theorem r1_58 : Covered 1 w1_58 := .branch w1_58 0 r1_59 r1_70.cover
def w1_71 := cut w1_57 2 true
def w1_72 := cut w1_71 0 false
def w1_73 := cut w1_72 1 false
def w1_74 := cut w1_73 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_74 : Block 1 w1_74 :=
  ⟨8,0x88ef311c9ff1c384a08bd5c477988e512623425bb07df08ef311c9c8bc424829d05c477988e4f8202a24d4cda7222ca867269af6391c183c31165433939e007c911b273c22ca86725bb07e114556db1165433933215b88d62a91c823bcc47291e5d5133215b711de62394cf7c889c02c21c23bcc47285341b12c33bf711de623946d32a498ab98fc88b2a19c9f43ee049f7e2ec45950ce50b540e25a38aa708b2a19c9c02c22482e67dc45950ce4f22c5f24c7755f2423bcc472643b0a918f216311de6239374c65892939e788d0252898e5e7e47cfec0c8477988e4abcdd822e8cc16234094a24a4e7a110ffdef0477988e4c18fb023b5595e234094a2559220117a115f2445950ce49a99b5218a482622ca867258677f1193b95f112d0d092683568898cc77908b2a19c8f9fd8242a5c77c44b4342464ee58208143b608b2a19c928a8b0445e1cec44b434247d1bed2165e89e4823bcc47278311b12ac90ff11a04a5136c2c6c928a8af823bcc47281102d92fffae311a04a513b5a198953d90f908ef311c9ab680448e5523c46812944bffeb923b85dde08ef311c9d0ab004a43bcec46812944d34904246de9be488b2a19c98ab99047d1becc44b43424af545d232bb3de08b2a19c9b0be0c4937a13c44b43424c301d623e51d2e422ca867254f644117d46f7112d0d0924de85088e43b5822ca86725ef31111db5dbb112d0d092a0a8448bf0c2d924887bb7dc94b7dd843e5f33c43ddbee4bb483022c528ff087bb7dc911b27441e0db7c43ddbee49f7e2f21ce095f221267e223b48e110294bc710933f112368a3c84d351dc21267e222c52900fa21d8710933f111c3ba4080cd6e7c821eedf72679a3891c3ba3f10f76fb9386792090ec5d1c21eedf725a38aa91ad587310c439b927863dc8a6aee3821eedf7263e7f81208a09f10c439b92c895548d5f9c99221267e22517b711102d00310933f112dab5908b19c9fc21267e2243b17490eb947b106458691c12dac843f23b821267e224e1218914da1ef1064586921725b0876cbff92421eedf72358aa48ff2625310f76fb920b99f8866c08388621cdc8d6ac3a419d57dc843ddbee44c663c1faad2de2188737219b0210f679f37043ddbee465767c209876962188737226af7d8fe33b0f24424cfc4439c12c1e2b67c621267e2229abb90ffef83f106458690eb947c7ca2219908499f88833aafc3a0e3cdc424cfc4434cfc61eef9b9e20c8b0d20de13f8f09c84b2410f76fb9263bab089abdf588621cdc9045050434cfc5c10f76fb92b538cc8caca2988621cdc92e825844db9c2c843ddbee47ca3a62173b0e62188737232b28a90551f57043ddbee49211bc223e2276218873723dccda90be328f24424cfc446afce520de13f620c8b0d229b43e1008bfe70424cfc4480d78321ace3fe20c8b0d23506cb90741ddf210933f11136e70c7f71edb88322c3486b39003e14449c10933f11192f8b482db1dd88322c3489af5c23fda241c924,by decide +kernel⟩
def w1_75 := cut w1_73 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_75 : Block 1 w1_75 :=
  ⟨8,0x88ef311c97b37564316737c477988e4846345206cf14623bcc4724f974690b9af2b91165433923353247f196b388b2a19c8a1060e3d981f0c45950ce46d46231fb525a7208ef311c9aa8d4c46d4622c477988e4eb3846243f276f08ef311c97007ce44cb488c477988e4cf08e42345a19f222ca867253149890e553b7116543392f684688abdd2dc22ca867243f277105d56b3116543392822f5886af889c908ef311c8c767e63e879b9c477988e47fda1a2058fe9708ef311c883ec043d64013c477988e45f8ffd1f342017222ca8672265a448ee067cb0477988e499ec2821586cd623bcc472590a0c1122201f8477988e47af39b2041dd4623bcc4724a280d1105d75b11a04a511f1205884e9dbb9222ca8672345a1a0fd065931165433920a7418827db3bc22ca86722444040f3e0dfb1165433918f21647e257a7c9221eedf722d17890f1c796f10f76fb90e553b87757cbba21267e2212bb440e9030bb043ddbee47557d62018e81e21eedf72473d311087bacb843ddbee455ee971efb9a6621eedf72383078900022b7910933f1110aa09c7949cdd88499f888bb427e3eba552e10933f11087bacc749585b88499f8887cbe683c80c80e4843ddbee41755ad1c5f168621eedf721abe228ee966a310f76fb914556dc7b9b9dfc21eedf7209f6cf0e6944fb10f76fb90c524147709a91c88499f88800115c3905f8cc424cfc441e0db81d17c51708499f887f9312a37ce5f9d24,by decide +kernel⟩
theorem r1_73 : Covered 1 w1_73 := .branch w1_73 2 r1_74.cover r1_75.cover
def w1_76 := cut w1_72 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_76 : Block 1 w1_76 :=
  ⟨8,0x111de62394bc997c92b4a6b88b2a19ca0418dc4619f4cc11de623955367ec9924b7d88b2a19ca546f2c498c1b4c8477988e4f7efa823aaa58e23bcc4726d96e7914fc5b7445950ce4c925bf21ff738e22ca867255b815107417ab411de62394859eac956e05388ef311ca0d557648cd4c8d116543393d5a0a88f3f08d88b2a19c9b3cef045a2f11d2443ddbee4d38de7226b918e21eedf725b4d0510adca9f4424cfc44a38faf20b4199e21267e2242cab70fcb5eff410f76fb93f9835c90b2adb887bb7dc9c732b24669e46d10933f113450c5c8a597cf88499f8896b54684328cd2d210f76fb926306d48105375887bb7dc8f3f08e3e37a53d10933f1119a791c79b600588499f8888d34763bc358cd043ddbee4c80bca2234d1d621eedf7249e4349095da1f10f76fb92aebde4885504dc88499f8893272424111e93c424cfc44624a321f73469621267e223df2809037927f92411de62395d461cc9ead05388b2a19ca9936304c80bc9c11de6239641c53ca36bd7b88b2a19cad3ae404f096adc8477988e544f78a26cf3bbe23bcc47295fecd92f68467445950ce51b5ebe255d7bc622ca867280e3359239e987411de623958d1a00a038cd588ef311ca97b7c64e7801ed116543394ef19009ac9b6188b2a19ca47b6644bb482fd2443ddbee5230df724c9c90621267e227c321e12190c3710933f1137b5f088d1a1a9a087bb7dca8492d04c48dd7c424cfc4519bf7925922ade21267e2280ff3e925cbb3b4843ddbee4f096ae23df280621eedf7260e8ba917684fb10f76fb935936c48ed2383c88499f8895f767044a632fc424cfc44c48dd8231e43ef08499f889272a3442aea24c424cfc44a97efe222d9caf2087bb7dca2672e84a97efdc43ddbee4e93fa5246d147621eedf727d5fcd928bdb87910933f1135f36d08f6827988499f889d3282e490f279e10933f112f7098c8bce3a588499f889a0f61c4754e73e492,by decide +kernel⟩
theorem r1_72 : Covered 1 w1_72 := .branch w1_72 1 r1_73 r1_76.cover
def w1_77 := cut w1_71 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_77 : Block 1 w1_77 :=
  ⟨10,0x11206db217d18b08a4d8d0189036d90b4a3b504ebc14ec481b6c85c52ea028d151072240db642c2c066931ef1271206db2169aeffc9efdf4fc240db642a893d992ec5da71206db21494f5f49111a598240db642bacf8b93b2b4231206db215307bf897b37559209036d90c439d02542233dc481b6c85c30bbc290b3d56240db642ed72d01513de278481b6c8594d1eb28bae026240db642b6b7ae93ace1170481b6c85af468b2893119f24240db642b867299379b10b1206db21518b78c95ae3698240db642c9f1bf938151578481b6c853a12aa24f6d10e240db64286fda79233c17b1206db213c359388d6ea11a09036d90ac0d4104d2f429c481b6c8536f59826121f76240db6428dda38128d8a03491206db21468a8848f4efbd89036d909d95a124677660c481b6c84cf3ee3222a438e8240db642a1119f12c400831206db2145d701493e5d1989036d909cce6d647fda19c481b6c84fbf90024cf613f24240db642702a2b116290df1206db213090fbc86b6977a240db6424b62669087b6cf1206db212c40084883ec03c240db6423b2f260ff5319f1206db2124795c483e299fc8240db642861221924795c31206db2136845608e3c37789036d909e04aba48ca732e4481b6c84c9532422fc7fe6240db6426ff0be91ebce6b8481b6c84ab680121f1fbc6240db6426186d6116c32379241206db216c78a74a18488589036d90b9692c8531c983e1206db216052e709ff9d8189036d90ab44b7e4d372ecc1206db216751e38a4cb99789036d90af05a0e4fcc0f1c91206db21591bb749bfc2f989036d90a7803a64cf08e3c481b6c850febdf2590a0be240db64291327e1321d85390481b6c8581a842284144ee240db642ada67293e080a71206db2150d01a09ba632ba4240db64298e4c2130c36af1206db21412765094ae92d89036d90a2f281c4bc7014e4481b6c84f4ca3824a280ce240db64284144f12af375f8481b6c84d8f8c723ad8d16240db64276a3a4129670ab1206db2135e691891cb8239209036d90aa3f3d04ed4747c481b6c85291ff0268dd606240db6429caaf21395c62b91206db2146853509831f5f89036d90a5548be4d5b401e1206db214004e44977513f89036d909d61ec24a532b1c1206db21445d4009a0254789036d909fa1c244ba571dc9249,by decide +kernel⟩
theorem r1_71 : Covered 1 w1_71 := .branch w1_71 0 r1_72 r1_77.cover
theorem r1_57 : Covered 1 w1_57 := .branch w1_57 2 r1_58 r1_71
def w1_78 := cut w1_56 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_78 : Block 1 w1_78 :=
  ⟨9,0x11206db21a75ad04ae1a9b189036d9000000025b42720e1206db219331eb8abd973989036d90c04816853b9304c481b6c85d59594281a5d0e8240db643389907155367eb911de62398281a0ca2c8067887bb7dcb7738fa4eef6adc43ddbee5708f9f25b28bbe21eedf72c81be59392c1ef90477988e630030a2b125a9e21eedf72f38fea143191e3211de6239654835c9bb84ef88ef311cb684e4250af269e11de623958df28c9a6a0a788b2a19ca6fa9084a1af4dc11de6239616e6c09a71bcdc887bb7dca7e6cba4ac99b0c424cfc45128f5123ce19de087bb7dcac496a84ad2c63e10f76fb942bc9a88dc815f88499f889b984ee438d27cc10f76fb94c6eb6c9471f5d88499f88a0c2146471f054c90477988e5e45bf2298dd6d623bcc472d1713713f9835b11de62396edce6ca461bedc887bb7dcb0043524d934a8c43ddbee5993d9227f6b2bf087bb7dcaa5b6fe4d14316c424cfc45295e2125163c36087bb7dcadddb3c4f8643bc424cfc454756ae266471ee49209036d9000000025e45bf1c481b6c800000012c838a76240db64000000096e8ddef911de62380000004b327b23887bb7dc000000254ada6fc11de62380000004b7dd60b887bb7dc00000025766854c8477988e00000012b776cee23bcc472f02fad9509259f443ddbee5beeb0628f69bae21eedf72c3373b93c0ba9310f76fb966718eca1cbec7c823bcc470000000966718eb11de62380000004ae528bda21eedf700000009540b66310f76fb96a533c0a4f6579887bb7dc000000253ca055e492,by decide +kernel⟩
theorem r1_56 : Covered 1 w1_56 := .branch w1_56 1 r1_57 r1_78.cover
def w1_79 := cut w1_55 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_79 : Block 1 w1_79 :=
  ⟨11,0x89036d90bca55664a95e58c477988e5220f9a21fb956e09036d90c6ca668509b5e2c481b6c85e1203525e5066609036d90ce51724515bb7be1206db21740aa84970a23b89036d90aeb7ee2484f8c8c1206db21860b0409fc06f389036d90b8d56244d78de0c481b6c856b02aa24aa8fae240db642ca04a793419e5b924477988e58776cf2436813e21eedf72946f749143fe0f0477988e5d3067327706bd623bcc472be6b8992bd0a8b11de623968d0f089cd38cdc887bb7dcaacdc8448548fcc43ddbee57d9e5c25f14ec7087bb7dca407c28441050fc43ddbee54b75f52401da572423bcc4728addbe114681cf10f76fb92bd0a8c83c903d823bcc472a350ad11b00b0311de62395c3536495269a9c23bcc472869f839100f1af11de62394ee4c14939fe5f88b2a19ca1ac28c4679661c910f76fb939a719c84d50db887bb7dca2c80684747961c424cfc44e7007021ed58be421eedf72549a6a9036cb5f10f76fb937709e085fe1eb88499f8895933623fd1d8fc9248481b6c84ed548821b46efe23bcc471ffcb478f5b4c0b0481b6c855f5a4d23f18656240db6427f01bd113543130481b6c858d3c6b25e64eee240db642da77be93d6ae478481b6c85547baa23bb44be240db642bfe19a12d7bd0391206db214c7b0d88aec41989036d90abd973a48fbaf3e1206db213d6ae48877fc3389036d90a4d8d02481795fc481b6c84f810d92255bdae4909036d909c47f14415a8c1c481b6c8518d64b227bf176240db642a404d6929d0aa71206db2146ac8908e49593909036d909b40ee0432e30cc481b6c850d92cf2311f4be240db6426f3621913b55b71206db212fc4a2085455a3a489036d9096bde824209a25c481b6c84ebc14f21d6f6fe240db6425d8bb5109981831206db2126d0d6481f6f11a4240db6423925651014d8cb1206db212b5c6d4816794389036d908f4efbe3f4c3a3c924477988e49551f61f5c85ce23bcc4726833cb90983e9b11de623940d2e888b34a6188b2a19c9a6a0a842126ddc8477988e48fbaf4205f171623bcc47263de2510d8b17711de62392a27cf08260071a22ca86724ad29b0fed54132443ddbee46796621fa5ea0621eedf7250d7a70ff3499310933f111b902c07c91c2b9087bb7dc8c33e9a3cbfe9bd211de6239008fa80771b2ab88ef311c8956f6c3f1b61dc477988e4888d2d1fc52b7622ca867229f8b70f864d53211de623911521c878fa34ba21eedf720e82f58e6b7e9f249,by decide +kernel⟩
theorem r1_55 : Covered 1 w1_55 := .branch w1_55 2 r1_56 r1_79.cover
def w1_80 := cut w1_54 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_80 : Block 1 w1_80 :=
  ⟨10,0x2240db643a6a47197219e1f1206db21c080440b1dfe97a23bcc47337120b15b89a6711de6239aba5330b5ff031887bb7dccb6203c54c11d8c8477988e60f2d5829c1f29e23bcc4732eb191953f629b10f76fb9818b0e4a2164059209036d90000000265d6322c481b6c8000000130077d0688ef311c00000026062c38c43ddbee68d7c742d5b65ee08ef311c00000025f15f9ae11de6239a5a35bcb49ba89887bb7dcc8ac4fa5444fa3c11de62380000004b350007c909036d90d5a5d9e51c2ed1c477988e600efa126e3116e23bcc472cc2bc612a0496341206db200000004b30af1789036d90d2598ca5220f99c481b6c86c47fc22c3bb677223bcc473236e2b94d73d5b10f76fb97c99a3899aa939823bcc4733c9e2194db476b8477988e5ecbe1425dffede21eedf72c9f79b920edba30477988e62af56c2946f74621eedf72ecb73b13129e1b2491206db200000004d7c46a189036d9000000026793c42d11de62380000004c45a5d188ef311c000000268df29bc43ddbee00000013218da8e423bcc4700000009764cfef11de62380000004c099047c8240db6400000009b8655cb1206db200000004e2c1ecf89036d9000000026e5854bc481b6c8000000136b547c6909036d9000000026aeede8d11de62380000004d389073887bb7dc00000026549e8ec11de62380000004d56e9a788ef311c00000026a3bb24e11de62380000004d2a9fa7a21eedf70000000998083bf10f76fb80000004ca43ed5a423bcc4700000009880fecf11de62380000004ce39413887bb7dc000000262dcd4dc921206db200000004ba60ce588ef311c000000258489c1c477988e656f5a42becf2de21eedf73058e039490337f0477988e00000012b4f1a8f209036d9000000026738c1ec481b6c800000013180184e88ef311c00000025e2842bc477988e00000012cdba18e23bcc47000000096f11193926,by decide +kernel⟩
theorem r1_54 : Covered 1 w1_54 := .branch w1_54 1 r1_55 r1_80.cover
theorem r1_2 : Covered 1 w1_2 := .branch w1_2 2 r1_3 r1_54
def w1_81 := cut w1_1 1 true
def w1_82 := cut w1_81 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_82 : Block 1 w1_82 :=
  ⟨11,0x4481b6c8000000138aa4f3e240db6400000009d0fef838481b6c800000013669a186240db6400000009c209bd3911de62380000004d8281e9887bb7dc000000268d4931c43ddbee00000013355bdde823bcc4700000009bcf7a6310f76fb80000004d7a908b887bb7dc00000026a1a1d0d211de62380000004ceb3e17887bb7dc0000002644a7b7c43ddbee6d6454730d820f6823bcc4700000009ad69f0f10f76fb80000004d058cc7887bb7dc0000002660b1ddd241206db200000004ec379f189036d900000002770a0a0e1206db200000004e6172b389036d9000000027932291c481b6c800000013a4b6c56488ef311c000000271492afc43ddbee0000001362c261608ef311c0000002725a8d0c43ddbee000000136c783de423bcc4700000009b885e6310f76fb80000004d59e209887bb7dc00000026915835d0477988e000000137ee0df621eedf700000009b18140b10f76fb80000004d605f21a4909036d900000002678a958c481b6c8000000130b7b81688ef311ce104dea622eb22c43ddbee6b5a7c42fa75a4621eedf734900d01767dc97411de62380000004cd69215887bb7dc0000002612add2c8477988e6c0f18c2f53162e21eedf7335a48596903b7f0477988e6f4f9da30a2cabe21eedf7352218b96dba36f241206db200000004de9f3b389036d900000002717d87ee1206db200000004d5d2997a23bcc4700000009a910c5b10f76fb80000004ca238ed823bcc4700000009b2bcd7b10f76fb80000004cf7e0eb908ef311c000000265b101dc43ddbee000000130253efe08ef311c000000268d7c73c43ddbee000000131e2f606492240db6400000009d9f4d9f1206db200000004f30984d89036d9000000027525cd2c1206db200000004f13f52789036d90000000274536d2c911de62380000004e3efefd887bb7dc00000026d57ebec11de62380000004e153c0d887bb7dc00000026bf8b26c11de62380000004dfd47f1887bb7dc00000026b65bb3c90481b6c80000001395e915e240db6400000009dc68bdf1206db200000004e755aad89036d90000000272da1c4d21206db200000004df36d5d89036d9000000027093da3e4477988e000000137bcffae23bcc4700000009b879a57443ddbee000000135616a8e21eedf700000009a5840a7411de62380000004de9092788ef311c00000026e7c73ed10f76fb80000004d594525887bb7dc00000026a02cbbd211de62380000004d5d98f7887bb7dc0000002661c25ec11de62380000004d82a261887bb7dc000000267773b5c90481b6c800000013baf39ae240db6400000009d827de74481b6c80000001399109d6240db6400000009c9c33331206db200000004e3bce9dc8240db6400000009d18929f1206db200000004e24975989036d90000000270451a0d0481b6c800000013a515ade240db6400000009cca493f4481b6c80000001394cded6240db6400000009c2243430481b6c8000000137e38bee240db6400000009bc8941b924477988e0000001376436f623bcc4700000009b8792ef11de62380000004db2aa0bc887bb7dc00000026a53236c43ddbee000000134d7f31621eedf700000009a4c0c9790477988e000000136a5bb7623bcc4700000009bc1e747116543380000004d9c6783908ef311c00000026c09996d10f76fb80000004d1c42bd887bb7dc00000026885814e10f76fb80000004cf62dafa08ef311c00000026e70db5c45950ce00000013628af9608ef311c00000026db3017c45950ce000000135cbc78608ef311c00000026d135ffc45950ce0000001357e85a64887bb7dc00000026a2acddc424cfc4000000133feae16087bb7dc0000002674b6b7c43ddbee0000001346fc45e21267e2000000099aec38724926,by decide +kernel⟩
def w1_83 := cut w1_81 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r1_83 : Block 1 w1_83 :=
  ⟨7,0x11206db200000004f4870dd88ef311c00000027069b68c1206db200000004f01e42f89036d9000000027513555d11de62380000004dc0ce4188ef311c00000026fcd755e11de62380000004dffc1f3887bb7dc00000026ac692bc11de62380000004dab70d3c8240db6400000009e771c771206db200000004f0ae899a23bcc4700000009c183c1b11de62380000004ddaf98388ef311c00000026f0290ee49,by decide +kernel⟩
theorem r1_81 : Covered 1 w1_81 := .branch w1_81 1 r1_82.cover r1_83.cover
theorem r1_1 : Covered 1 w1_1 := .branch w1_1 1 r1_2 r1_81
theorem replay1 : Covered 1 (initial 1) := r1_1
def w2_1 := initial 2
def w2_2 := cut w2_1 1 false
def w2_3 := cut w2_2 2 false
def w2_4 := cut w2_3 1 false
def w2_5 := cut w2_4 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_5 : Block 2 w2_5 :=
  ⟨14,0x227ac84c0000000978cad5713d642600000004b7dff3989eb2130000000259fbc93e44f5909800000012df67a46262a44200000009651f07704f5909800000012d0fed16262a442000000095e7dfcf213d642600000004b4d7e3189eb213000000025ab4a41c4ed5e6e00000012cb6b6ae09eb213000000025a10e90c4ed5e6e00000012c6aa5564898a9108000000257d016ec4c5488400000012c0e5fee250d686000000095b0b5ef04c5488400000012bc81ab6250d686000000095907a6b2413d642600000004b18246389eb21300000002594fb25c4ed5e6e00000012c0f8f4e09eb21300000002587279fc4ed5e6e00000012c04bcfe276af37000000095d31beb49131522100000004ac9a3db898a9108000000256e50b1c4a1ad0c00000012ad0de06098a91080000002561cd4cc4a1ad0c00000012a71f87649227ac84c00000009692351f13d642600000004afd5911a262a44200000009562dd1304f5909800000012be1a6fe27ac84c000000095ab0ebf84f5909800000012bbd4fb6276af37000000095c4ece313b579b80000004adb1b2d89dabcdc0000002565ea87e413d642600000004ae34e2b89eb2130000000256696aed13b579b80000004ac08d9b89dabcdc000000255de064c4ed5e6e00000012af0c06e26c59e100000009555c6bf249131522100000004aac3663898a91080000002545c214e131522100000004aa7211789435a180000002540a0acc131522100000004a87605d89435a1800000025315703c904f5909800000012b472c56276af370000000955f462704f5909800000012af4fb3627ac84c00000009575ebef13d642600000004aa801fdc89dabcdc000000255739adc4ed5e6e00000012a6e6d9709dabcdc000000255521edc4d8b3c200000012a6506ae09dabcdc000000254bccc6c4d8b3c200000012a1b81964827ac84c0000000955246cb13d642600000004aa4234989eb2130000000254a2aefc13d642600000004a8f7bb189eb2130000000254a4ebdc4f5909800000012a28f07627ac84c000000094ffebdb9244ed5e6e00000012a2028c6276af37000000095086b631362cf080000004a73c4178276af3700000009508fcaf13b579b80000004a7a3f8b89dabcdc00000025380e52e44d8b3c20000001297fc4c6492262a442000000094cf69db131522100000004a64810589435a18000000252076f3c131522100000004a65b379898a91080000002528f8ecc4c54884000000128faa45f2250d686000000094384ffb2499,by decide +kernel⟩
def w2_6 := cut w2_4 2 true
def w2_7 := cut w2_6 1 false
def w2_8 := cut w2_7 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_8 : Block 2 w2_8 :=
  ⟨9,0x227ac84c00000009788b08f131522100000004b64b767827ac84c00000009751d913131522100000004b4f1d55909eb213000000025c547acc4f5909800000012df8184e276af37000000096dbf15f13b579b80000004b4c8ac589dabcdc00000025a767c6e413d642600000004b7bca4589dabcdc00000025a70614c9131522100000004b284997898a91080000002595a1a6e131522100000004b3b4d8f898a9108000000258ce59ed1286b4300000004b0768df89435a180000002572e57cd04c5488400000012c7c02fe250d686000000095d9fe072413d642600000004b742d5989eb213000000025b9d262c4ed5e6e00000012d1e6c3e09eb213000000025b394bcc4ed5e6e00000012cf2f01e4898a9108000000258d9189c4c5488400000012c697b1e250d686000000095d7ec6b04c5488400000012c447a36250d686000000095c8aff3249,by decide +kernel⟩
def w2_9 := cut w2_7 2 true
def w2_10 := cut w2_9 1 false
def w2_11 := cut w2_10 2 false
def w2_12 := cut w2_11 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_12 : Block 2 w2_12 :=
  ⟨12,0x898a910800000025b579a0c4c5488400000012dc563bf098a910800000025b18beac4b2fa8200000012d1e6186098a910800000025b4e7f9c4b2fa8200000012d3b6ab6489435a1800000025999acac4a1ad0c00000012c3e8c96250d6860000000962ffd8b904c5488400000012dd945be262a442000000096de31b712cbea080000004b54a8918262a442000000096b21d1791286b4300000004b40a6f189435a18000000258f6d85c4a1ad0c00000012c9114b724262a4420000000967e298f12cbea080000004b23796b8262a4420000000968d4f2f12cbea080000004b2b9ba99098a910800000025966591c4c5488400000012cc3efef098a91080000002598a6a1c4c5488400000012ca0392e8977ff84000000258d28bdc131522100000004b2c522b8977ff84000000258f5d4bc912cbea080000004b11208d8965f504000000258acd98e12cbea080000004b0c7efb89546aa4000000257f4b66c12cbea080000004b110d8f89546aa40000002581a58cc904c5488400000012cd3323e262a442000000096707d1784c5488400000012cc0d5de25dffe10000000964584d304c5488400000012ccee79e25dffe10000000964cd553244b2fa8200000012c66d06e2597d410000000963ada1384b2fa8200000012c54e8762551aa90000000960f393f04b2fa8200000012c6419962551aa9000000096171a472491286b4300000004b0789af89228f840000002575a2d4c1286b4300000004b103d2189228f84000000257a4619c84a1ad0c00000012bd481be250d686000000095f3cba384a1ad0c00000012bc263be24caf62000000095d7b24712657b100000004ae28563a09435a18000000257ab999c4995ec400000012b9e1786489228f84000000256c6569c49147c200000012b776fe709228f84000000256eda42c49147c200000012b5170a68912cb100000002567bd31c489658857022da2b187506244b2c400000009591a1fb9049147c200000012b660c8e244b2c400000009596d5ff241286b4300000004afe47f989435a18000000257cf4f5c4995ec400000012bb0882e09435a18000000257eff73c4995ec400000012bc16ede489228f840000002571442ac49147c200000012b7913fe244b2c4000000095a0a597049147c200000012b8a8e5e244b2c4000000095a9ad2324904c5488400000012d330f5e2597d410000000966483bf04c5488400000012d45d8b62597d410000000966ef22f2131522100000004b3b5397898a9108000000259f06a3e131522100000004b36e11f8977ff840000002594da82c131522100000004b39acb98977ff840000002596518ec912cbea080000004b20c7ab8965f504000000258e3a0bc4aa355200000012c3c79860965f504000000258fc26dc4aa355200000012c49480e48262a44200000009680da4f131522100000004b3c1e438977ff8400000025979b41c131522100000004b3170bdc8965f50400000025933446c4b2fa8200000012c88e92e2551aa90000000962a535304b2fa8200000012c5e9b8f2489435a18000000258bb772c49147c200000012bf12cbe09435a18000000258e9630c49147c200000012c0a41ae4250d6860000000960bd3731286b4300000004b01b3e38932bd88000000257a1a55c1286b4300000004b050a978932bd88000000257bd750c912451f080000004aeaba0389228f840000002573505ec489658800000012b63e07e09228f8400000025751f16c489658800000012b72e50648250d6860000000961826bf1286b4300000004b0804a38932bd88000000257d65a2c1286b4300000004afd8c33c89228f840000002578b6fdc49147c200000012b806eae248a3e1000000095c642139249,by decide +kernel⟩
def w2_13 := cut w2_11 0 true
def w2_14 := cut w2_13 1 false
def w2_15 := cut w2_14 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_15 : Block 2 w2_15 :=
  ⟨11,0x89eb213000000025d9cd61c4f5909800000012eae308627ac84c00000009734c0b713d642600000004b9c20c5c827ac84c0000000973b175b84f5909800000012e89235e27ac84c0000000972196c313d642600000004b9f0d1f89eb213000000025c95528c913d642600000004b95b2fb89eb213000000025c4841dc13d642600000004b97830189eb213000000025c57c94c84f5909800000012e33e04627ac84c00000009708646b44f5909800000012e012e5627ac84c00000009702b65384f5909800000012df776c62795fd2000000096ef07d304f5909800000012dfbc4862795fd2000000096f13f872413d642600000004b8ee02d89eb213000000025c3193dd13d642600000004b8254e389eb213000000025c19c79e13d642600000004b7feeb189e57f4800000025bcd2d4c13d642600000004b80d68d89e57f4800000025bd4ae6c92413d642600000004b94334f89eb213000000025c649e8c4f5909800000012dedc15e27ac84c000000096f9cab79244ed5e6e00000012e4816a6276af3700000009701a6e713b579b80000004b82d4fdc89b1678400000025bc1703c4d8b3c200000012d9bd1ee8276af3700000009708ffd71362cf080000004b6b2345909dabcdc00000025be244fc4e2dec800000012dbdd0de09dabcdc00000025bf2d4ec4e2dec800000012dc69db64276af37000000096e7144313b579b80000004b7124d789d0276400000025b56042c13b579b80000004b72492189d0276400000025b5f6a1c9138b7b200000004b66b3c389c5bd9000000025aef40dc4e2dec800000012d7c974f209dabcdc00000025bada64c4ed5e6e00000012ddaa53709dabcdc00000025b9abb2c4e813b200000012db40fae09dabcdc00000025ba27e9c4e813b200000012db8129e489c5bd9000000025b47ff5c4e2dec800000012d8135362716f64000000096c2bd6f9244d8b3c200000012d8a2c3e2676c3e000000096ab1a6f04d8b3c200000012d937e962676c3e000000096b006ab21362cf080000004b59c88789b1678400000025a87d59d133b61f00000004b43f85d826c59e1000000096b86cb71362cf080000004b5381dba2676c3e0000000968d43532413b579b80000004b73833789dabcdc00000025b777d4c4e2dec800000012d89690609dabcdc00000025b20834e44d8b3c200000012d68836e26c59e1000000096ab605b133b61f00000004b48f181826c59e100000009695d2cb924,by decide +kernel⟩
def w2_16 := cut w2_14 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_16 : Block 2 w2_16 :=
  ⟨11,0x113d642600000004baa334d89eb213000000025d0f001c4f5909800000012e3faca627ac84c000000097261fe7904f5909800000012ebe613627ac84c0000000974ed01313d642600000004b95d96789eb213000000025cc2485e484f5909800000012e606ece27ac84c0000000970bae7f13d642600000004b891c87c89eb213000000025c57e77c4f5909800000012df7226e09eb213000000025c71928c4f5909800000012e04853e427ac84c00000009703baff13d642600000004b78b2c5a27ac84c000000096e94c7713d642600000004b72185789e57f4800000025b5bc3bc13d642600000004b73e18b89e57f4800000025b6a55ac904f5909800000012df06f3e27ac84c000000096f0320f13d642600000004b75935789e57f4800000025b782bac13d642600000004b772def89e57f4800000025b85477c92413d642600000004b9de53589eb213000000025c602fac4f5909800000012e3a5457227ac84c00000009722183313d642600000004b841dc9827ac84c0000000972717a713d642600000004b86bf97909eb213000000025bf942ec4f5909800000012decbc9e27ac84c000000096f1630f13cafe900000004b723553827ac84c000000096f43c9b13cafe900000004b73aad19209eb213000000025c55c35c4f5909800000012e0767fe89eb213000000025bef514c4f5909800000012dedd1de2795fd2000000096ea133f04f5909800000012df2d0ce2795fd2000000096eca3db249244ed5e6e00000012e1d37a6276af37000000096ea9bb313b579b80000004b78b899c89b1678400000025b633fac4d8b3c200000012d696e9e8276af370000000971abc4f13b579b80000004b7bc6bf89dabcdc00000025bf3ceee44d8b3c200000012dcc075e26c59e1000000096c2c16f484ed5e6e00000012dc1fae62716f64000000096c63ea704ed5e6e00000012dcfebc62716f64000000096cd7e83213b579b80000004b67594589dabcdc00000025b2698fc4e813b200000012d78a15e09dabcdc00000025b35737c4e813b200000012d8032fe489c5bd9000000025acfb56c4e2dec800000012d5de06e26edf80000000096a184e304e2dec800000012d4ae46f209dabcdc00000025b577f4c4ed5e6e00000012da1c8ae27409d9000000096c3b2ff04ed5e6e00000012da87a2e27409d9000000096c71d97244e2dec800000012d76c55e2716f64000000096a92fe7138b7b200000004b565f2dc9226c59e1000000096ab54e3133b61f00000004b48201d826c59e1000000096b2dc93133b61f00000004b4c0813909b1678400000025a63f3ac4d8b3c200000012d0d1b2626c59e10000000968a9fa79133b61f00000004b3ef0a7899db0f8000000259adab3d04d8b3c200000012d41757626c59e10000000968e81bb44ced87c00000012d0bd0062676c3e00000009673a88b4904ed5e6e00000012ddc69262716f64000000096d4034f04ed5e6e00000012de7795e2716f64000000096d9d043213b579b80000004b6e293589dabcdc00000025b5d9e0c4e813b200000012d94b36609dabcdc00000025b698ffc4e813b200000012d9acf66489c5bd9000000025b08701c4e2dec800000012d603bf62716f64000000096b34f2f904ed5e6e00000012dc41b16276af37000000096dd32eb13a04ec80000004b6824018276af37000000096dfd4b313a04ec80000004b697d7f922716f64000000096c81c97138b7b200000004b5b292d89c5bd9000000025ae49f9e491362cf080000004b5cd3ef899db0f800000025a7c894c1362cf080000004b5fdcff899db0f800000025a95e81c84d8b3c200000012d4f765e26c59e100000009695b79344ced87c00000012cf64d1609b1678400000025ab8064c4d8b3c200000012d3864c6899db0f800000025a07a0cc924,by decide +kernel⟩
theorem r2_14 : Covered 2 w2_14 := .branch w2_14 2 r2_15.cover r2_16.cover
def w2_17 := cut w2_13 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_17 : Block 2 w2_17 :=
  ⟨6,0x44f5909800000012f5aacee27ac84c000000097674e2313d642600000004bb8c98dc89dabcdc00000025d0b845c4ed5e6e00000012e9b359709dabcdc00000025cc8fb7c4d8b3c200000012df913be09dabcdc00000025cf63ddc4d8b3c200000012e11d1ae4827ac84c000000097bc072713d642600000004bbc8b61a276af37000000097558d9713b579b80000004bad6823c276af3700000009746155f1362cf080000004b8939b38276af3700000009719414392,by decide +kernel⟩
theorem r2_13 : Covered 2 w2_13 := .branch w2_13 1 r2_14 r2_17.cover
theorem r2_11 : Covered 2 w2_11 := .branch w2_11 0 r2_12.cover r2_13
def w2_18 := cut w2_10 2 true
def w2_19 := cut w2_18 0 false
def w2_20 := cut w2_19 1 false
def w2_21 := cut w2_20 2 false
def w2_22 := cut w2_21 0 false
def w2_23 := cut w2_22 1 false
def w2_24 := cut w2_23 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_24 : Block 2 w2_24 :=
  ⟨9,0x89435a18000000257c5e50c4995ec400000012ba991fe09435a18000000257f137fc4995ec400000012bbfd7de4250d686000000095de7b7b1286b43160084f4aecdb1d893afda8af92b7c572d91ec1286b431605cca4aefb1b3893afda8afbd9105744964c912657b115fc4e00ae0e0818932bd88af20f0656f41e4c4954c8257576882b5d3f1e0932bd88af4c65e570b72bc4954c82576d71b2b69118648250d686000000095e98cbb1286b4300000004aeb594389435a18000000257702f2e44995ec400000012b9a427624caf622bdd90195ba3d5b12657b100000004adfdeefc92248a3e12c0a6ba95b7ecdf122596215e8bb3cacd72718248a3e1000000095c35e93122596200000004ad352f9909228f84aed3a3a5693697c49147c2577fafc2b55993f09228f84ae3c5a25680b19c48d503256e4c5b2b235c4609228f84ae6909e5698a70c48d503256fb6c82b2f7f6e48912cb10adedff8561f1e1c4896588570d7a52b1bc41f0912cb10ad566505633034c489658856852572b064976890b0ef4ace2e6a55f8bc5c485877a564b5bc2ae920568244b2c42b6114495894a9f12161de95a22e40abd65399209228f84000000256c2288c49147c2574a0da2b57e496246a8192b88a1b159d9c47049147c2575ec922b46889f2244b2c42b9c0141593c773122596215b61374ac79da1890b0ef4ad3e59e56033d0c122596215bb690caca7b95890b0ef4ad69a26561a7c6c924,by decide +kernel⟩
def w2_25 := cut w2_23 2 true
def w2_26 := cut w2_25 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_26 : Block 2 w2_26 :=
  ⟨10,0x112451f095ef13c4ad9011f89228f84aeaeaf4567a28bc49147c257700342b4a68272244b2c42ba3fa095946267122596215b88bd4ac06f0d8912cb10adf6fa0561ec6de412451f095fa8c94ad5d3bb8912cb10aeee2605686462c4896588572b96a2b1c9cb6909228f84ae144d256670bec48d503256cf91d2b15ef8609228f84ae46a0c5681e19c48d503256e90d52b23843e4248a3e12b5e46d958ff2fb12451f095a2151cac30e3589228f84ad2b34a5626390e448d50325681e1a2b024946246a8192b26b9595774aef123540c9596b898abd63afc8248a3e12b6b1b39596b89712451f095a8aa6cac6792389228f84ad5f058565e74fc48f4a58569255e2b2091264891aa064ad37b9e561ffd3c48d503256681b62b0b2b0e245aca32b2561a957e35ef048d503256751dd2b11e21e245aca32b2bed3958196bb249122596215a53414abe1093890b0ef4acb3c4055b4fc9c122596215aba778ac18045890b0ef4ace803e55d0ce9c8489658856470882ae495be244b2c42b0931c95686df712259621587ff50ab5fa87c890b0ef4ac18046558d969c485877a55d726e2ab30b06242c3bd2af2755955d174b904896588566156a2af27556244b2c42b16aff9576d37f121dd3c9583fc50ab7b71b8244b2c42b1d45f157a398b121dd3c95874c80ab96cc392242c3bd2b0cb72156a6aaf12161de9589a8dcab6ec2dc242c3bd2af93ba95680617120e74595753c80ab04d8b8242c3bd2affe67956b76af120e74595789724ab2087f9248248a3e12b9dd2195a6f73b123540c95c06c7cacc2ad38248a3e12ba9920159eb2e3849147c256ef07e2b3a8ee6248a3e12b5e12f1593913312451f095b224d0acb661dc891aa064ad69ffe563a8bdc48d50325681ea02b187dce245aca32b325da9584e9c7048d5032568e8052b105e5f209228f84ae0e082568e804c49147c256e0cde2b33f376891aa064ad9a99c565440ac48d5032569ae0e2b16cdfe246a8192b53860158e914b924489658856c79392b1351b6242c3bd2b46a48157af0db0489658856dfb382b203556242c3bd2b52dcc1581774b21225962159eb2e4abff99d8912cb10ac8f02c55f6475c48774f2562a3c42aec6e1e0912cb10aca8816560371cc48774f256371022af30dc64890b0ef4ac6744655c4e0ec485877a56406ab2ae914bf090b0ef4ac19d7c55bb65dc4839d1655ef9052acef20e090b0ef4ac33a8e55c8b9fc4839d1655fc8d82ad5a69e48244b2c42b49b4c1586751b122596215983288abe64858912cb10acda3bc55fff69e4485877a565959f2aef9dae242c3bd2b13436957575df120e7459582551cab70fef8242c3bd2b1981a95715ecf9249,by decide +kernel⟩
def w2_27 := cut w2_25 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_27 : Block 2 w2_27 :=
  ⟨10,0x44a1ad0c58a2f7e2bb2b5f624caf622c17fd795cf754b12657b115f8f644ade0491a09435a18b19cd505797511c4995ec4585ca4d2b91a82e4250d6862bf95d015d47e531275fb515ee360cae2f0438250d6862c0550195dae0c71275fb515f443b4ae62bcd909435a18af4af5e572ae94c4a1ad0c577214f2b81dfce250d6862bbf5a995c437b791275fb515dae0c8ade0ccb893afda8ae6fd1c56c930cc49d7ed45744b242b6b3cef209435a18af7bb9a5744b23c4a1ad0c578b1fe2b8ee3ee250d6862bcbaa915ca9eb791275fb515e10d94ae15047893afda8aea28bc56e38c5c49d7ed4575da3e2b783457248932bd88aefd93656dcdd6c4954c8257448e72b5105be0932bd88af2ea2456f70c8c4954c82575d66f2b5e46d6424caf622b98af395ad6d7312657b115bf63e0ad1ce878932bd88ae15048569be72e44954c8256f70c92b3d6bde24aa6412b618451594e27b125532095b40938acc24dfc824caf622ba531915b4093712657b115c5cfbcad8cbaf892ea7dcadf454e56a9235c12657b115c8f174ad6c525c892a9904ae20c6456959a4c4954c8256dd0ad2b37468624aa6412b74dd615a63e1b124d21e15b32918acf778d9248250d6862c10d9e95d298c71286b43160dfdb8aec5247c250d6862beab5715cdbe071275fb515e70530ae478b9893afda8aeeb80656fd0efd04a1ad0c57ec2732ba7a93e24ebf6a2bd990515c56eb3244995ec457af0442b6b1b3624caf622be2f2895bbc1f784995ec457629242b74dd5e24caf622b980b915b0be2b12657b115cf0cccad9f24bc892a9904ae51c6856af82bc4954c8256f634e2b445aae24aa6412b813cc15a55e0b904995ec45779edf2b6dfb2624aa6412ba047895a88143249,by decide +kernel⟩
theorem r2_25 : Covered 2 w2_25 := .branch w2_25 0 r2_26.cover r2_27.cover
theorem r2_23 : Covered 2 w2_23 := .branch w2_23 2 r2_24.cover r2_25
def w2_28 := cut w2_22 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_28 : Block 2 w2_28 :=
  ⟨6,0x11286b4300000004b048eb389435a18b273772578b1d8c4a1ad0c00000012bde27872248a3e1000000095ce4fb712451f09614ec78ae2aff98912cb10afbf54a569f305c12451f0961fea60ada5d3bc8250d686000000095fa8c9312451f080000004af32b6389228f840000002570346dd2,by decide +kernel⟩
theorem r2_22 : Covered 2 w2_22 := .branch w2_22 1 r2_23 r2_28.cover
def w2_29 := cut w2_21 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_29 : Block 2 w2_29 :=
  ⟨12,0x1131522100000004b3e5639898a91080000002595aa66c4c5488400000012cc3726f22597d41000000096433c3f12cbea080000004b0e888f8965f504000000258a2f7de4131522100000004b48894f898a9108000000259afefad12cbea080000004b19cd4f9098a910800000025933822c4bbffc200000012c608516098a91080000002596064ac4bbffc200000012c7794ee4262a4422cddc0b1647d51713026de1660c124b1cc8eb8262a4420000000963f662784c54884596ee5c2c7c4e06262a4422c9e8b6163472c3131522116521cccb1bb43fc898136f0b26cab258bf84ac4c09b78590454d2c4c54962604dbc2c87ec996292a27904c548845984c832c74a2262604dbc2ca6437962c1ccf244bbffc2594a5b32c56868625bba752c88c29161ce96704bbffc2596064b2c45cbe70977ff84b1fb31458863fcc4bbffc258cb65c2c2facd625dffe12c6b892161ae06f912ddd3a96312ba8b0999b5896ee9d4b12492c5825dcbc4b774ea589e1e22c1916cf20977ff84b228326587774dc4b774ea58db7eb2c1f24a648262a44200000009645064b131522100000004b1ffd91898136f0b2c3d4e58c76b7c131522100000004b22b8b7898136f0000000258dd93cc912efff080000004b1456f58977ff84b253962588ebd5c4b774ea58f17f42c2af1260977ff84000000258a5351c4b774ea5906b232c3654e64922597d412cc3727161377a312a8d5496455170afb3fe782597d410000000961f4f6b12a8d5480000004b01540590965f504b1b1052583a10dc4ae901a589f5352c0027760965f504b1de53c5818e33e12cbea09622e5f4b0265c18965f504b0b1ffc57ec321c4b2fa825864fd02bfc55f72257480d2c292a015f6584312ba4069607e240af64b3d895d2034b0575d657befcee412cbea09628adecb009e0d895d2034b0d387c57f2334c4ae901a58435b82be5b526922551aa92c32fbc95f197eb1297a70960b1bc8af1886582551aa92c3e9ed95e95ebb84aa35525818e342bcfb34e2551aa92bf2f2795de150b12a8d5495fc8cd4af0a40dc894bd384afbe8b457653ebc4a5e9c257ac1392b9f1066252f4e12bdc45695d2c59f904aa35525830a392bdc45662551aa92c0518715e46db744a5e9c257f75682bbf5a96252f4e12be266615d5f5831297a7095f4365caec8bfdc920965f50400000025830a38c4b2fa8258b90722c0e6d1e257480d2c4031515f8e95304b2fa8258ce8832c19f8d6257480d2c4b19095fec33f244aa35525893b2f2bdeee662551aa92c54acb15f55ab784aa3552584791c2bd521a6252f4e12c074a415dc2d1304aa3552585dafe2be0fdc6252f4e12c1280d15e22f5b24904c5488400000012cc5087625dffe100000009646832f04c5488400000012cd84b0625dffe100000009650708b2131522100000004b27d603898a91080000002592ad1cc4c09b7800000012c797716098a9108000000259077c8e44bbffc200000012c67441625dffe10000000962eb78712ddd3a80000004b105435825dffe100000009625f2fb904c5488400000012cb30dbe262a44200000009646d033131522100000004b25c799c8977ff84000000258f726cc4bbffc200000012c56153625dffe10000000962fefcb9244b2fa8200000012c54acae2551aa90000000960dfdb704b2fa8200000012c6920962551aa90000000961884cb212cbea080000004b0bb5fb8965f5040000002584a38bc4ae901a58ab3442c08d1be0965f504000000258276a9e44aa355200000012bf613962551aa92c397ff95f6386f1297a70960ea7f0af3fe7382551aa9000000095ed9637904b2fa8200000012c43c1e62597d410000000960f191f12cbea080000004b0a125dc89546aa400000025817328c4aa355200000012be5f78e2551aa9000000095f82e179249,by decide +kernel⟩
theorem r2_21 : Covered 2 w2_21 := .branch w2_21 0 r2_22 r2_29.cover
def w2_30 := cut w2_20 2 true
def w2_31 := cut w2_30 0 false
def w2_32 := cut w2_31 1 false
def w2_33 := cut w2_32 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_33 : Block 2 w2_33 :=
  ⟨10,0x44a1ad0c58424062ba378e6250d6862bfa2ae15bddaa344995ec457ccc0b2b679dc624caf622bbf538959fdfd741286b43161d1120aefd4e189435a18b01c824573024dc4a1ad0c58275502ba59adf224caf622c0004d95c210c712657b115e64ddcad731ed8932bd88af65dce56d5482e484a1ad0c578abe72b53bc96250d6862bd301c95c00f7b1275fb515dacac0ad89937909435a18ae7707a569302ec49d7ed457003df2b2b8ebe09435a18aeae93a56d86c9c4a1ad0c572fc602b58408e893afda8ae38b1c569ceb6c49d7ed456f4c8a2b3a79669224caf622b8a1ba158bd5fb12657b115cc0938ad124e3892a9904ade9e1e564d561c84995ec456c4c9c2b0d846624aa6412b449391577b13f04995ec456e13a02b309dc624caf622b5cce9958e4d6344954c8256a5ecf2b12ae9624aa6412b3f21b157f52674904a1ad0c57c06dd2b8e2c6e24ebf6a2bc2f4315b84e7f04a1ad0c57d9ff42b9bcb4624ebf6a2bcfe6095bf32ff21286b4315dc8ce4ade991389435a18ae7aecc56cd1e6c4a1ad0c574aefc2b6d8cbf224ebf6a2b9bcb495ae674b1275fb515c411b4ad23cc7a09435a18af18866571046cc4a1ad0c57583282b746e96250d6862bb29f615bd9a7391275fb515d47e54adaae01893afda8ae3b66c56adfa2c49d7ed4572ae952b5dd887248932bd88ae966b856a5ecec4954c82571055a2b3538f60932bd88aecad7e56c1d39c4954c82572adec2b4356ce424caf622b7e660159f90d712657b115b55c04acacff1a24aa6412b60e9d1590aed7125532095a69ad8ac35d4fa0932bd88ae2f044569a6b5c4995ec456e306b2b39747e24caf622b7833315a0328f9125532095b7375cacbe719892a9904ad505865637a9cc4954c8256b5b5d2b22dacf2492248a3e12bab4691595b33b12451f095c210c8ac0db49a244b2c42b6fd2b157769671225962159d1b00ab1af5d8912cb10ad2253255ac4f6e412451f095e2c764ad2253189228f84ae46f38564242dc49147c2573dd532b2f527f2244b2c42b8abfe95865687122596215ab41f0ab947df8912cb10ad9012055e74bde4849147c2569cf7e2adb3d8e248a3e12b5cc7b9584559f123540c959f8000abaa50d909228f84ac9aac455a251cc48d503256115682ab2d7ae09228f84acd4e3e55e94ffc49147c25642bb62ae0975e891aa064ac5d91455ad141c48d503256070502ac2727692244b2c42b12800955e719712161de957a2fb8aa79c518244b2c42b21217156632ef12161de958195f8aab880d90912cb10abaa50e5528dd8c485877a5598cbc2a8a368e242c3bd2ab854c153af71341225962157cbc54aae152f8912cb10ab9640a55486c2d12161de956dbaecaa681fd890b0ef4ab1e1a6550bc44d2412451f095b5520cac5d913891aa064ad341aa55f2f14c12451f095bc0924ac96b35891aa064ad6a7a6560fd80c849147c25686ada2b03827e248a3e12b288b09577c9b312451f09597ce34abdb9b7c891aa064ac96b3655cb204c48d503256158ab2ad19a4e246a8192b11ec2156c81bf9049147c256a20b82b11ec1e248a3e12b36920157f0f1712451f0959eb5f0ac14e5dc891aa064acce17e55e849ac48d50325631ede2ae0505e246a8192b1fe5f9573c08f9244896588565ea502adb75d6242c3bd2b1187a155eadf304896588567a28c2aea1446242c3bd2b1f739956612c7212259621583f604ab1e1a58912cb10abb3a26556713cc489658855e849b2abb08e72242c3bd2aea1449554b2e312161de95677a60aa5588b890b0ef4ab591a25539ee1e41225962158af7c4ab591a18912cb10abed1425584d6ec489658856049292ac9b1c72242c3bd2af8425155c289712161de956ebe14aa91bd9890b0ef4ab92570555796ae4924,by decide +kernel⟩
def w2_34 := cut w2_32 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_34 : Block 2 w2_34 :=
  ⟨8,0x2250d6862bea01795b33d831286b4315e10498acf6a77a24caf622badf1a9594a0db12657b115c2ef3cac0149ba09435a18b019b5e570bbcec4a1ad0c57bdf002b5d95868932bd88af2c1e25692ac9c4995ec45746f1d2b20f116909435a18ae29e0a5629442c4a1ad0c5733b772b2516df09435a18ad874905614136c49d7ed456870102aeb638e09435a18adc5e4056352c5c49d7ed456a6a772afc1da648932bd88ad3767255ae57dc4995ec456bb2b12ae7fbb70932bd88ac945b8559949fc4954c82560d2a92aadce060932bd88acd45b055bb19ec4954c82562d8402abee41648250d6862ba8cd5159a8b5f1286b4315dba70cad128bbc250d6862b80ad1959556bb1275fb515b159e4ac318858250d6862b8f6fb159d286b1275fb515b8d0e4ac70c819224caf622b6cde5157c2abb12657b115bddaa4ac20e9fc24caf622b44a2f1576ff57125532095933d40ab3e0d5824caf622b53bc9957efdb71255320959adff8ab7eb4392489228f84adc614a55d7524c49147c25692aca2ac29aee8912cb10acd2ef2555b622c48965885618e0e2a84830e8248a3e12b8f4659586383712451f095b3cee4ab8fb8ba244b2c42b5329b1567965b12259621595b33caa9a325a4248a3e12b10dc6154caa6b12451f09590788caaaa019c248a3e12ae7fbb95476f4b123540c9564a508a9bf5ad8248a3e12af855795501177123540c956ce88caa0526192244b2c42ad37fb953d226b12161de955a56cca96c7218244b2c42ae3ee31536526384896588555500d2a50b646242c3bd2a8b9ea9518bea304896588557669d2a6257d6242c3bd2a9c80d1521a6e32412451f0959848e8aaecd3989228f84acfefec5596e70e12451f095841d40aac3bf9891aa064aba78b4552488ec12451f0958bd5fcab051b3891aa064abe601e5545918c912259621579f3cca9f6d338912cb10ac0db4a551c9bbe12259621565b9c4a9ce039890b0ef4aab3b2454a94a6c1225962156d9ec8aa10cb3890b0ef4aaf38cc54cb09dc924,by decide +kernel⟩
theorem r2_32 : Covered 2 w2_32 := .branch w2_32 2 r2_33.cover r2_34.cover
def w2_35 := cut w2_31 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_35 : Block 2 w2_35 :=
  ⟨6,0x44a1ad0c59447002ba2c50e250d6862c3952e15c78ad312657b115febb94ad47e738250d6862c54bb515d6f8d312657b1160cc30cadc614992248a3e12c2bd239593f48b12451f095e0a020ac51fe38912cb10ae12b8055ad4d4c12451f095eefb80acd2ef18912cb10ae8837e55ef2a9c904a1ad0c59a40532bddf6fe250d6862c6e6fb95e583c312657b11619eea4ae3d1958250d6862c8678815f3302b12657b1162642acaead1a392248a3e12c5e16b15b2e56b12451f095fc7928ad4ca6b8912cb10aef6ba8562d62dc12451f096091d68adbf4ab8912cb10af5e6365668094c92,by decide +kernel⟩
theorem r2_31 : Covered 2 w2_31 := .branch w2_31 1 r2_32 r2_35.cover
def w2_36 := cut w2_30 0 true
def w2_37 := cut w2_36 1 false
def w2_38 := cut w2_37 2 false
def w2_39 := cut w2_38 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_39 : Block 2 w2_39 :=
  ⟨9,0x22597d412c95927160d0d9b12cbea096310634afca2918965f504b1bb28258008dbe44aa355258b70c52bdef7fe2551aa92c34a7a15dba70b412cbea09656a99cb0d29e78965f504b21c14e581b2bbd12a8d549639f37cafe8ab789546aa4b1052de57a6038c4aa3552589b08e2be036e7242597d412c3ad2d15f426a712ba406960ecc28af2b15982597d412c47cee15fb0fdf12ba40696155ee0af6308f90965f504b04d98a57a8bb5c4b2fa8257ff3942bc0612e895d2034afd87f0576d9edc4ae901a57c4a052ba2cc7e82597d412c20a0f95f1281312cbea096032bb8af39cf18965f504b033dbc57aaa72e44ae901a580708b2bc4ec8e257480d2befd4815d884fb4912a8d5496002370aeb498b894bd384af8b7a2571edf5c12a8d549606caf0aeed369894bd384afc15ce573b83cc84aa355257b18482b852056252f4e12bbb4da95b3ae5704aa355257cca1a2ba771b62551aa92bd29b095c9c46b44a5e9c257920cb2b89dfa6252f4e12bb54a915baf8334904b2fa8258a8be92c038456257480d2c3777195f3286704b2fa8258c10a32c107c36257480d2c43c5615f9b91b212cbea09616b7c0afbf51f8965f504b04ded457b82fcc4b2fa825833c952be2c0df2257480d2c107c395e94d8312ba40695fb36d8aefb61d895d2034aff3af0578b2cde412cbea0961ce968aff3aef8965f504b080cc857d29d3c4b2fa82584ccdb2befc14f2257480d2c1d08715efedff12ba4069601a768af30e45895d2034b0265c257a5811e4912a8d54960d3c28af24195894bd384aff58bc575749cc12a8d54961377a4af59459894bd384b0280ac5772338c84aa355257e6e472bb54a8e2551aa92bd949295d0c0ef12a8d5495efee00aea153dc894bd384af5945a572fc5fc4a5e9c257781b52b841426252f4e12bc2b5695c57e37904aa355258004ef2bc2b5662551aa92be653c95d7864b12a8d5495f65844aed6a3bc894bd384af8cbf6574aefbc4a5e9c2579283d2b91c91e252f4e12bcfb3515cc3d339249,by decide +kernel⟩
def w2_40 := cut w2_38 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_40 : Block 2 w2_40 :=
  ⟨10,0x44c548845a113c12c8f4eae262a4422cd5e4a9633f6cb13152211670ffecb1d40c7c8977ff84b33d14258a9c57c4bbffc259384bf2c2d6a1625dffe12ca8921161d6967904c548845a3e4462ca8920e262a4422cf8fb59640d66f44bbffc259cccde2c6eca0625dffe12cc02cd9623e76f484c54884595dafc2c5d847e2604dbc2c91f8e96202cc704c5488459765fe2c6aaede2604dbc2c9e79c1626d6db213152211643cc84b126b57898a9108b1b591e586b932c4c5488458e7cda2c3c8baf22604dbc2c6aaee16163e3b13026de16282fe4b0624a7898136f0b15bdbc583ed3be41315221164a1720b15bdbb898a9108b1e938c588664ec4c5488459013572c49be1f22604dbc2c776d4161cf7ff13026de162eb988b09896b898136f0b18f50e58598c7e4912efff0963a8190b08c5d7896ee9d4b15fd9a580b7bfc12efff09640d670b0c255b896ee9d4b19324e5826cc4c84bbffc2589b5b72c0f342e25dffe12c39f0015fda21b44b774ea58612ae2bf1d49e25bba752c1cd1e15eeef37412efff0962d4ab4b0734778977ff84b10203c5812033c4bbffc2588deda2c0fb72f225bba752c3da6a15ffce4f12ddd3a9611bbdcafaf195896ee9d4b0a809657e521fe4904c54884598e3c32c776d3e2604dbc2caa903962d4ab304c5488459a546b2c83c0ae2604dbc2cb63d6963388db21315221164d286cb18f50d898a9108b28163c58d4351e131522116436644b17a5e58985df94b1e1d9a58a05d6c1315221164671e4b1938bf8985df94b1fa5f658ad08dc913026de1641e058b11bdb3898136f0b1a86a45866974c4c09b7858e08c82c48201e25f25bd2c61eee961cdb0b24131522116560d14b1c118f898a9108b24b82658d6275c4c2efca59093da2c5cbf66098a9108b2630c658c5bf6e44c09b78591f5462c5391e62604dbc2c76575962732af12f92de9634051cb10016782604dbc2c7c4e096231d339244bbffc2591bd7b2c3da69e25bba752c7130d9610507b04bbffc259338232c4a4bf625bba752c7d2e49616b7bf212efff0963388dcb0a80958977ff84b135470582ca2fc4bbffc258a723d2c1cd0af225bba752c4a4bf96067b7712ddd3a961838fcafe500f896ee9d4b0db1ac57ffa89e412efff0963991d8b0db1ab8977ff84b166dd85863402c4b9b8405896bdb2c2334de0977ff84b17f0965852fc6e44b774ea58ad0d12c19e4a625bba752c3d00a1603269f12ddd3a96218ff4b06c5e5896a6b5cb0d318e5819566c9249,by decide +kernel⟩
theorem r2_38 : Covered 2 w2_38 := .branch w2_38 0 r2_39.cover r2_40.cover
def w2_41 := cut w2_37 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_41 : Block 2 w2_41 :=
  ⟨9,0x11315221166b52a0b15eb2d898a9108b2bc448585e97fd12efff0964e0340b06fb7d8977ff84b1d169c57e6e49d04c5488459e0ee22c745a6e262a4422cc95f296263d6b44bbffc2596cf9e2c3946f625dffe12c8f4eb1608a713484c5488458f28012c248dae2604dbc2c5bb9816035b7f04c54884590e9422c3372c62604dbc2c69ee1960ae3df2131522116288314b040d97898a9108b0f357c57f7a41d13026de1619b964afc9635898136f0b07cf0257bbdb3d04c5488458be9fe2c1f3c06262a4422c4b3fb16057c2f44c09b785883cf22c018a5e2604dbc2c2dd1015f6a0034912efff0961f0dc0afa3215896ee9d4b08197a5795838c12efff096263d6cafe013b896ee9d4b0bbc0c57b454dc84bbffc2582b8f82bd4633e25dffe12c018a615dff88344b774ea57f009e2ba1dc560977ff84b0919ec57c781bc4bbffc258209582bcf6fb6896ee9d4b01b41057630f0c904c548845929cc02c41e78e2604dbc2c77b42961233d704c54884594429d2c4fed162604dbc2c850cc16194bf72131522116369578b0b743f898a9108b164e9658335b4d13026de1627f68cb0412af898136f0b0efd9a57f841cd04c5488458f53092c3bf666262a4422c66c709613f98344c09b7858bb0902c1e9b0e2604dbc2c49ad6160548b34912efff0962d3598afa484f8977ff84b19fb66582a56ac4b774ea58956eb2bf7a766425dffe12c3297f15ef3e3312ddd3a960a95acaf03009825dffe12c405991600941712efff096163e3cafb460ba25bba752c2317615e7c3b324912cbea0963085dcaf7f4398965f504b0e51be576e730d12a8d549612da60ae8d55589546aa4aff75a656f542fd04b2fa8258f85012bfdd6962597d412c54e2c15eae1eb44aa35525882f082bc2092e2551aa92c1a1b395cceddb484b2fa8258053192b8e6cb62597d412c114e295cf16fb84b2fa8257b454e2b83af76257480d2bbc38195b2b53304b2fa8257d24282b938746257480d2bcb5aa15bab78b244aa3552578d6f72b51b7962551aa92bd5c3d95b0e91f84aa3552573c5bf2b470d1e252f4e12b800c095944bcb04aa3552575af8d2b573ede252f4e12b8f868959c7b4b2412cbea0960fc9c8aeb5f198965f504b0b5a865778b24e12cbea095fbd3b4ae8bb05895d2034af682fe570a006c12cbea09602df00aec77bf895d2034afa135457283dec912a8d5495f22f7cadc5e3f89546aa4afca29257015a2e12a8d5495de2c94ad9bf21894bd384ae7a3b85691c1ec12a8d5495e562b4add91d3894bd384aeb498c56b0afec924,by decide +kernel⟩
theorem r2_37 : Covered 2 w2_37 := .branch w2_37 2 r2_38 r2_41.cover
def w2_42 := cut w2_36 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_42 : Block 2 w2_42 :=
  ⟨6,0x1131522116c56fd8b250925898a9108b494d2858ffb26c4bbffc259d588a2c4434d6098a9108b4f83fc59380cfc4bbffc25a088212c610bb648965f504b45cf1258385b6c4b2fa82595ff292c0832ee2551aa92c74d3815e5e9a304b2fa8259943162c25b4be2551aa92c8f96c95f500bb24131522100000004b32862b898a9108b55514e596cf9dc4bbffc25a3828b2c7c2806098a91080000002592b24de44b2fa8200000012c54bb4e2597d412ce28b29620bc1f12a8d54965454d0b019b5d82597d412cf958e9610901792,by decide +kernel⟩
theorem r2_36 : Covered 2 w2_36 := .branch w2_36 1 r2_37 r2_42.cover
theorem r2_30 : Covered 2 w2_30 := .branch w2_30 0 r2_31 r2_36
theorem r2_20 : Covered 2 w2_20 := .branch w2_20 2 r2_21 r2_30
def w2_43 := cut w2_19 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_43 : Block 2 w2_43 :=
  ⟨6,0x1131522100000004b420da3898a910800000025a757e0e131522100000004b38d0838965f504b6bc74458d762bc131522100000004b45cf118965f504000000259446ffc91286b4300000004b059c7589435a180000002589bfa9e1286b43169d5f84afcad3789228f84b31427856f0967c1286b4300000004b0af48d89228f84b3cd7a85768147c904c5488400000012d66b286262a442000000096c6275384c5488400000012d44963e2597d4100000009669014b04c5488400000012d6b8e6e2597d410000000967da8d3244a1ad0c00000012c7ebc2e250d6860000000962f0b5712451f080000004afa34938250d6860000000960b742b92,by decide +kernel⟩
theorem r2_19 : Covered 2 w2_19 := .branch w2_19 1 r2_20 r2_43.cover
def w2_44 := cut w2_18 0 true
def w2_45 := cut w2_44 1 false
def w2_46 := cut w2_45 2 false
def w2_47 := cut w2_46 0 false
def w2_48 := cut w2_47 1 false
def w2_49 := cut w2_48 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_49 : Block 2 w2_49 :=
  ⟨8,0x2276af37000000096d0d24b138b7b200000004b5ac0438276af37000000096d94807138b7b200000004b5f2039909dabcdc00000025af86b3c4ed5e6e00000012d8512e709dabcdc00000025ae3afec4e813b200000012d5697de09dabcdc00000025af58d7c4e813b200000012d5fac6e489c5bd9000000025a8b053c4e2dec800000012d3b417e26edf800000000968fea7704e2dec800000012d447bee26edf80000000096949ab32413b579b80000004b6363ab89dabcdc00000025b2b539e13b579b80000004b60d4f589d0276400000025ad0bddc13b579b80000004b62e00989d0276400000025ae1609c9138b7b200000004b55dc5989c5bd9000000025a9aa7fc4ddbf0000000012d32331e09c5bd9000000025aab951c4ddbf0000000012d3acef649226c59e10000000969a02e7133b61f00000004b3f2cbd826c59e1000000096a30d7b133b61f00000004b43d795909b1678400000025a1cee9c4d8b3c200000012d04521e269de38000000096745c9304d8b3c200000012d0dd8be269de38000000096793303244ced87c00000012cd713ce2676c3e0000000966684f713281d680000004b2c512382676c3e0000000965d9f2b904d8b3c200000012d20fcc626c59e10000000967dd7b31362cf080000004b412587c899db0f8000000259d461cc4ced87c00000012cc4d3d62676c3e0000000966702fb924,by decide +kernel⟩
def w2_50 := cut w2_48 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_50 : Block 2 w2_50 :=
  ⟨11,0x2276af37000000096d0a82f13b579b80000004b5ecbf5a2716f64000000096a1ad5704ed5e6e00000012d8f31862716f64000000096abfb5b213b579b80000004b5c2c5589d0276400000025aa9befc13b579b80000004b5ebdad89d0276400000025abe978c84ed5e6e00000012d5d7bc6276af37000000096ac0fab13aad9280000004b528e958276af37000000096aeb0b713aad9280000004b53e1919227409d9000000096a0d2af13a04ec80000004b4f13eb89caed1c00000025a5cbeac13a04ec80000004b50695d89caed1c00000025a677dec904ed5e6e00000012d67dd9e276af37000000096b1450f13aad9280000004b552e2f8276af37000000096ace8f7913a04ec80000004b530b9589d0276400000025a720a0c4e813b200000012d3e31b72489c5bd9000000025a71ee0c4ddbf0000000012d1cf7fe09c5bd9000000025a8714bc4ddbf0000000012d27b29642716f6400000009692dc23138b7b200000004b481a4f89c0989000000025a24db1c138b7b200000004b45f83bc89bb7e0000000025a13691c4ddbf005a563a52cf6650e26edf800000000967df627904e2dec800000012d30687e2716f640000000968e9d57138b7b200000004b489ebbc89bb7e0000000025a29184c4ddbf0000000012d0159c69209dabcdc00000025b09ae9c4e813b200000012d6952f609dabcdc00000025ae5ebde13b579b80000004b5c769d89dabcdc00000025abda3bc4ed5e6e00000012d63b8bf227409d9000000096ab28f313a04ec80000004b50d145a09dabcdc00000025af6e66c4ed5e6e00000012d6886a689d0276400000025a9a40bc9138b7b200000004b4c81cf89c5bd9000000025a77edee138b7b200000004b49e87189bb7e0000000025a17d01c138b7b200000004b4c68ef89bb7e0000000025a2c218c9244d8b3c200000012d0b2bd62676c3e0000000966951ab04d8b3c200000012d2063362676c3e000000096743b8f21362cf080000004b40389789a778e0000000259c96c6c1362cf080000004b3befe5c26c59e100000009676cd131362cf096879698b36917589b16784b45230a59bfc1ee44d3bc705a178892cd1691e269de382cf3269965f07ef134ef1c167c4ca4b30efbfc826c59e10000000967c4ca31362cf080000004b39588fa269de3800000009664aa13244ced87c00000012cc8737626503ad2cf9e8c96560d1304ced87c00000012cb772df099db0f8b3befe6596a42dc4ced87c59ae12f2ca1c32e2676c3e2cdc8fe9653c32b913281d69669d23cb2630c589940eb4b2eb56e590abf8c4ca075a5980e002c8b37072099db0f80000002595a5edc4ca075a59bcdcb2c90f41e4826c59e10000000967d31231362cf080000004b4127cbc26c59e1000000096780be7134ef1c00000004b350c47826c59e10000000967d33b7134ef1c00000004b37a9f3922676c3e00000009661320b133b61f00000004b2e0cff89940eb40000002593840cc133b61f00000004b30b47589940eb40000002594dcb1c924,by decide +kernel⟩
theorem r2_48 : Covered 2 w2_48 := .branch w2_48 2 r2_49.cover r2_50.cover
def w2_51 := cut w2_47 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_51 : Block 2 w2_51 :=
  ⟨6,0x113b579b80000004b76c0ab89dabcdc00000025b8e821c4e2dec800000012d8f8f3609dabcdc00000025bb4c17c4e2dec800000012da34666489b1678400000025ad5b8ac4d8b3c200000012d1f222e26c59e10000000969a05a7904ed5e6e00000012dff21fe276af37000000096dab80f13b579b80000004b7184e1c89b1678400000025b229c8c4d8b3c200000012d4760ee26c59e1000000096ac952b92,by decide +kernel⟩
theorem r2_47 : Covered 2 w2_47 := .branch w2_47 1 r2_48 r2_51.cover
def w2_52 := cut w2_46 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_52 : Block 2 w2_52 :=
  ⟨13,0x89eb213000000025cd886ac4f5909800000012e49cbde27ac84c000000096ff4d3313d642600000004b8448e1c827ac84c00000009746bf7713d642600000004b9ae7f189eb213000000025c444a1c4f5909800000012e31a5df2427ac84c000000097104a7f13d642600000004b82aec389eb213000000025ba8590c13d642600000004b79d02dc89eb213000000025bd399fc4f5909800000012dd8ba8e27ac84c000000096d955a7413d642600000004b7f273f89eb213000000025bd7661c4f5909800000012dc613a6909eb213000000025b873efc4f5909800000012d9d430e27ac84c000000096d3a627913d642600000004b6a045789e57f4800000025b18d95c13d642600000004b6c824d89e57f4800000025b2d166c84f5909800000012d94e4ae27ac84c000000096c7bd3b13d5e3a80000004b606b0d827ac84c000000096ca4ab713d5e3a80000004b61b43b922795fd2000000096bc9dc713cafe900000004b5f9969c2795fd2000000096b9ec2313c030b80000004b597fab82795fd2000000096bc836313c030b80000004b5acdbd9209eb213000000025b3df14c4f5909800000012d8bdc6627ac84c000000096c8675f913cafe900000004b60dd9b89e57f4800000025afc37ec4f00c2e00000012d7055e609e57f4800000025b062ffc4f00c2e00000012d755b9e49209eb213000000025badbcdc4f5909800000012db0f16e27ac84c000000096dd19ab913d642600000004b68115989eb213000000025b53383e13d642600000004b6a2a1989eb213000000025b2b502d13cafe900000004b63532989e57f4800000025b0ff5ec4f00c2e00000012d7a483e09e57f4800000025afe37be413d642600000004b67c40989e57f4800000025b2d7e5c4f2bfa400000012d83d6962795fd2000000096c43c47924904f5909800000012e43803627ac84c000000096fc657713d642600000004b823485c89eb213000000025c1bc86c4f5909800000012dd7f05609eb213000000025c3b531c4f5909800000012de84856427ac84c000000096f4494713d642600000004b70c4b9a27ac84c000000096d9482713d642600000004b6ec8b5c27ac84c000000096d40ac313cafe900000004b67f3b789e57f4800000025b1a03bd04f5909800000012db0b90e2795fd2000000096cae57f2413d642600000004b7e30b389eb213000000025ba75cfd13d642600000004b70d52189eb213000000025b964c8e13d642600000004b6e3ee989e57f4800000025b3c658c13d642600000004b70378989e57f4800000025b4c743c9249,by decide +kernel⟩
theorem r2_46 : Covered 2 w2_46 := .branch w2_46 0 r2_47 r2_52.cover
def w2_53 := cut w2_45 2 true
def w2_54 := cut w2_53 0 false
def w2_55 := cut w2_54 1 false
def w2_56 := cut w2_55 2 false
def w2_57 := cut w2_56 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_57 : Block 2 w2_57 :=
  ⟨10,0x89b16784b5e90d65a06286c4d8b3c25a90a362cdbe01e26c59e12d53ccd1674288f9133b61f16a0ceb8b3257c9899db0f8b43d222594429cc4ced87c5a3626c2caed7df209b1678400000025a3626bc4d8b3c200000012cf45816899db0f8000000259c3ffac4ced87c5a62e172cbb2fee909b16784b485bc459a290bc4d3bc705a09d702cb47a2e09b16784b4b496059bb9a6c4d3bc705a219442cc12826426c59e12cf43ab165ec4231362cf0967d2da8b30f9d3c26c59e12ce08f4965c0feb1358d6916691f18b2a6ef5826c59e12ce6bf0165f41e31358d69166c3c10b2c0a8792269de382cddcd396505a3b134ef1c1661f3a8b26d47f89a29028b2d62aa5919c49c134ef1c166515c8b2872ab89a29028b2ef64c5926cadc904d8b3c25a00c302cca2b8e26c59e12d064d596682a9784d8b3c259d9a862cc4ccde26b1ad22cde978965b3ecb04d8b3c259e59de2ccafb5e26b1ad22ce49c7965e5b2b244d3bc7059c7cf82cad810e269de382ce9e7d9659df9784d3bc7059a0aa62ca8287e268a40a2cc20d1164ce6cb04d3bc7059acc892cae6b86268a40a2cc826596500d7b249133b61f16742890b25e53389940eb4b32e7fc58f5308c133b61f167a2c0cb291b0789940eb4b35f3d8590f320c84ced87c59825052c83c95e2676c3e2ca72839637f8b7133b61f1656c088b1da25dc89940eb4b291b0858cd8e0c4ca075a5914a3e2c52e93626503ad2c90bf8162ccb1f904ced87c598eae42c90bf7e2676c3e2ccd6b8164b891784ced87c59677e62c8b6ce626636cd2ca56b9963e833704ced87c5973c562c91c49626636cd2cab9951641b43b244ca075a5961b0a2c73e6ce26503ad2c971231630140713281d6964ea518b1d41a3898f4b58b23bd5458cd3dbc9241362cf0969c39dcb3a79f589a778e0b471006599ad6fc1362cf080000004b3d664d89a778e0b49d39c59b28a5c84d8b3c25a183e02cd6644626c59e12d11d69966e2c7f84d8b3c259f15ef2cd10f4626b1ad22cea87116616a3f04d8b3c259fceba2cd708d626b1ad22cf057796646c17244d3bc7059df9b42cb9e2ae269de382cf5993965ff5db84d3bc7059b8b202cb493ee268a40a2cce253965326cf04d3bc7059c466f2cbaa1d6268a40a2cd409c965632db241362cf0968e7c00b388cdd89b16784b41088a59b9d02c4d635a459ec1ba2ccec18e09b16784b426d2459c55a6c4d635a459f75452cd490be489a778e0b403898598bb4bc4d3bc7059cfe7a2cc09556268a40a2cd9d42965931af04d3bc7059db3452cc66e96268a40a2cdf847965c235b249133b61f167ffb00b2c361389940eb4b38e55459285c7c133b61f168595ecb2f369b89940eb4b3bbcb45940b1dc84ced87c59a6cb02c9d4a2e2676c3e2cd94531651b3c784ced87c597fd772c98018626636cd2cb1ac81644d7db04ced87c598bb4c2c9e23de26636cd2cb7a549647ee23244ca075a596dcd22c809ab626503ad2cbcda71643664384ca075a5946cf22c7b581e263d2d62c951ce96367d5f04ca075a5952d502c818eee263d2d62c9b2a016399def24133b61f16725b1cb2a5a9f899db0f8b32ebb45948575c4cc6d9a597b0792c95ee46099db0f8b345a485937cbce44ca075a5990e6f2c8ce3c626503ad2caf5319643d593131e96b16508e58b1e5893826503ad2cb5217163fb71f9249,by decide +kernel⟩
def w2_58 := cut w2_56 0 true
def w2_59 := cut w2_58 1 false
def w2_60 := cut w2_59 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_60 : Block 2 w2_60 :=
  ⟨11,0x89dabcdc00000025ab5e96c4e813b200000012d3ed3c609dabcdc00000025acc0cac4e813b200000012d4a0d264276af372d7c80b16aac7d313aad9296b74430b51e1538276af37000000096ad94f713aad9280000004b534a65909dabcdcb5997ec5a97a95c4ed5e6e5ab95322d491aee27604d42d55a9d16a10b5b113b579b96b4924cb53aa2b89dabcdcb57dc865a97e02c4ec09a85ab0e9c2d44ee5e309d56c94b5618025a7b923c4eab64a5a9d5162d3b1106274b2272d47a62969a04f7113aad9296ad94f8b50288989d56c94b545d905a6dcd2d813b579b96b74d98b545d8f89dabcdcb588d0e5a8f7f1c4ed5e6e5ac9dfc2d4a8a3f22755b252d60aa696a1ba5713aad9296aa1ea8b4e6f3189d56c94b55bf7c5a7918fe4913a04ec96b04534b4e5d4f89caed1cb54a1b05a56beec13a04ec96b3032cb4c45efc27409d92d4a5ab1697dbeb13a04ec96a05114b497dd7a27409d92d4d29996946c8b84e5768e5a789f42d21a0c6272bb472d3295e168bef8b44e5768e5a7e4712d1ac5d7027409d92d52b40169ab6b313a04ec96a4832cb4aed11a272bb472d44b7e168ed3072413b579b80000004b54acff89dabcdc00000025ab0495e13b579b80000004b53539f89dabcdc00000025aa018ae13aad9280000004b4fd56d8276af37000000096a961df13aad9280000004b5135379227409d90000000969b5b0713a04ec80000004b4f0ea3c27409d92d5824b1698ab9b1395da396a5193cb48d4bf827409d90000000969b70271395da380000004b4a398392489c5bd90b5c25cc5a4537ec4ddbf005aa92172d064d5609c5bd9000000025a5bfa5c4ddbf0000000012d11d69642716f642d447d696879153138b7b216a50694b453bbfc2716f642d2e3ee1684e083138b7b216988be0b432b33c27026242d20285167dce9b13813121691831cb3fa383c09c5bd90b4dad845a1f241c4e04c485a515d12d01785e489bb7e00b4a166659e59ddc4ddbf005a5bfa62cf8af7709bb7e00b44830659dae75c4ddbf005a29de02cf0699709b66db4b41b48659be88bc1376fc0168d50a8b3cd63b89b66db4b43239a59ca678c904e2dec800000012d1aa14e2716f642d3c3a9168aa483138131216971e7cb41ce5782716f642d41a56168d730713813121699d8d0b4338199226edf802d38f70967f3ae71376fc016901cd8b3e490189b66db4b448c3059d611dc1376fc01692dc24b3fb54389b66db4b45ee5059e187fc924,by decide +kernel⟩
def w2_61 := cut w2_59 2 true
def w2_62 := cut w2_61 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_62 : Block 2 w2_62 :=
  ⟨9,0x44e2dec85ab46342d1e48162716f642d46b8196854fab44ddbf005a7bb782d01ad9626edf802d2a5d21676ffbb4138b7b216b2cc10b4a974789c5bd90b548efe5a2da4ad1376fc016a4b510b3e96d3909c5bd90b4b4ea05a0a687c4e04c485a3e0652cf6ea4609c5bd90b4ccc9c5a16bf8c4e04c485a4a0a82cfd201642716f642d168c71678bad7138b7b2168ccce0b3d2591c27026242d0b5fc9671947b04e2dec85a3f4132d01898e2716f642d12cf4967bd81f138b7b2168ae990b3eb0e3c89c09890b445c3459e690fc4e04c485a0f4422ce96dd69226edf802d10c61966d22771376fc0168b692cb3823d1c26edf802cfd201966a6b37136cdb696776d4cb319f85826edf802d033b5166d92d3136cdb6967a8004b3335e79209c5bd90b4e440c5a22e19c4e04c485a55da22d033b4e09c5bd90b4fb4f25a2ecefc4e04c485a617572d093c1e42716f642d229a2967ee81b138b7b21692c690b42a91989c5bd90b46f1c65a01ac9d84e04c485a28dee2cef981627026242d17678167951a38138b7b21695afbcb43680989c5bd90b47adce5a07ab8c4e2dec85a434192d06ceaf227026242d1d43e967fb9bf138131216884aacb3d69f589c09890b44e0fe59f14b9e491376fc0168e6224b3d400189b66db4b43a57059cd7dfc1376fc016914dfcb3ec2c189b66db4b451de059d9a85c84ddbf005a0c7e12ce15a2626edf802d093c21672353b84db36da59f61612cd3166e09bb7e00b43c8aa59e2823c4ddbf005a04db92ce7741e26edf802d0561796753b9b9136cdb696807dd4b38c23b89b66db4b3dce4c59b2754d249,by decide +kernel⟩
def w2_63 := cut w2_61 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_63 : Block 2 w2_63 :=
  ⟨11,0x113b579b96c94c78b55cdfd89dabcdcb5e5a185a87338c4ed5e6e5afe5292d4997c7227409d92d7670a969d65c713a04ec96ae9394b49ca0989d02764b58bf085a5a74fe413b579b96ced800b58bf0789dabcdcb6134125a9ef70c4ed5e6e5b14bad2d55451f227409d92d81af616a35c0b13a04ec96b72c04b4ccc9ba4276af372d65de1969f111713aad9296abdee8b4bfbd98276af372d6bada96a6f96713b579b96b0f5a4b510935a2755b252d5d977169afe23213b579b96a7a75cb4d126f89dabcdcb515ed45a630dac4ec09a85a7cced2d2a6e4e2276af372d5247b169ba90b13b579b96a43bfcb4d241589d81350b5059a85a5af4bc613aad9296a09368b49856b89d56c94b4dd4865a3871cd13aad9296a2126cb4a48c789d56c94b4e94f65a4cc5ec4e9644e5a667f42d1f4a1630276af372d553a1969d29eb13b579b96ac12f8b4f53bfc276af372d4b6e1169bc99f13b026a16a22fa0b4c1ff38276af372d4e5d9969d47c713b026a16a3a8a8b4cdfab922755b252d471c5169614fb13aad9296a5069cb4bca8dc2755b252d3d4f01694b57b13a5913969b1eacb48952982755b252d404399696362f13a5913969c9a3cb49562592489d02764b5265f25a436dac4e5768e5a76d812d13787609d02764b53dee25a4f9bcc4e5768e5a82b3c2d1999be427409d92d32f929686fed313a04ec969afe24b46bb9589d02764b4b0a7e5a2227ed84e5768e5a498b62cffbc96272bb472d27cde96816c07813a04ec969df764b477e9389d02764b4bca8e5a28474c4e813b25a6447d2d1e435e27362392d2b11e168b965b244e5768e5a5b9522d0fc4d6272bb472d20ffa9682f66f1395da39691ff34b423ec3c9209dabcdcb5c58ce5a941a6c4eab64a5ac6ae12d3beec609dabcdcb5dbfb65a9fb6ec4eab64a5ad1f942d41c7164276af372d5b0b496a3a8a713b026a16aa0114b5010e58276af372d4fd2e969ec2a713b579b96a8a34cb4fbf6dc27604d42d4a3cd969b3b7b113b579b96aef510b50cc6989dabcdcb550a445a8ab20c4ed5e6e5a9e8ed2d40747e89d81350b5348765a72d16c613aad9296a67bd0b4c88f989d56c94b50cc6a5a5ece5c4e9644e5a784a22d2855f622755b252d4fdb7969a8b7f13aad9296a30c98b4c96dd89d2c89cb4fc3c65a56998c604ed5e6e5ac184e2d46192e276af372d6394496a47d1784ed5e6e5aae0a22d435d2627604d42d50005169e29f304ed5e6e5ab3b512d463f4e27604d42d52d85169f9c47244eab64a5aab1f52d38038e2755b252d48fa3169aa49713a591396a0f950b4b8f4182755b252d4bd4b169c182f13a591396a267d0b4c49af92489d02764b5551485a5b951c4e5768e5a8e5b12d1fa09609d02764b56bd2e5a6759fc4e5768e5a99ce32d258d1e427409d92d3ede39691ff3313a04ec969a8b80b4850d389cd88e4b4b81e25a345e5c44e813b25a838e32d26f69627409d92d3803916921e53139b11c96987b50b474ac58c272bb472d30bf1168ae98f1395da396937b4cb4300a7a272bb472d33ad0168c68331395da39694f41cb45860389c85400b48b6185a1e073c604e813b25a8f0aa2d29e83627409d92d3ae99969397b7139b11c9699ef94b480819827409d92d3dc9216950dd3139b11c969b6098b48c3c992272bb472d39754168de38b1395da3969669a4b4643f989c85400b49717e5a23fbfc1395da39697dbecb47004d89c85400b4a2b425a29e39c9249,by decide +kernel⟩
theorem r2_61 : Covered 2 w2_61 := .branch w2_61 0 r2_62.cover r2_63.cover
theorem r2_59 : Covered 2 w2_59 := .branch w2_59 2 r2_60.cover r2_61
def w2_64 := cut w2_58 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_64 : Block 2 w2_64 :=
  ⟨6,0x89dabcdc00000025aead8fc4ed5e6e5b72a812d6ac9fe27409d92d9d35696a7316304ed5e6e00000012d7670a627409d9000000096ad18cf244e2dec800000012d3c6df62716f642d810031698f2471376fc016b25a20b4553d982716f642d8c2c19690b787904ed5e6e00000012d8c2c16276af37000000096b2cc0f13b579b80000004b5c25cbc89c5bd9000000025aa7999c4e2dec800000012d2d257e2716f640000000969c39db92,by decide +kernel⟩
theorem r2_58 : Covered 2 w2_58 := .branch w2_58 1 r2_59 r2_64.cover
theorem r2_56 : Covered 2 w2_56 := .branch w2_56 0 r2_57.cover r2_58
def w2_65 := cut w2_55 2 true
def w2_66 := cut w2_65 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_66 : Block 2 w2_66 :=
  ⟨10,0x226c59e12d4acef166707fb1362cf0968b228cb2978b789b16784b48da2c59680cfe44ced87c5a21d002c930d562676c3e2cdbf4596356367133b61f1674b594b1e5001c826c59e12d635b29674b5931362cf096981054b306ef589b16784b4f1b7e599e081e44ced87c5a542ce2caf111e2676c3e2cf67571643a507133b61f16818a1cb25397fc909b16784b3b9bc85935f3bc4d3bc7059a28d02c7d829609b16784b3ef41e5952642c4d3bc7059bda392c8be5c6426c59e12cc666d16435e7b1362cf09655a398b204b1d89ac6b48b27287e58e4e6ac1362cf0965927e0b221adb89ac6b48b28ed5058f37a4c9134ef1c1654990cb1a4fcd89a778e0b237db658a9de1c4d3bc70592a29c2c5c4e9f209b16784b350190592a29bc4d8b3c259727992c8f8e8e26b1ad22caaacf1640758304d8b3c259801cc2c9695ee26b1ad22cb18921643fe93244d3bc70596df7c2c77c24e269de382c9c1739631c913134ef1c16517f00b1aae71c922676c3e2cb4068162ff9bb13281d6964b5780b10932182676c3e2cc1bbd963740e713281d696524750b1441899099db0f8b22f9725897531c4ced87c58e11d82c3752c62676c3e2c77c25161f6417913281d6963740e8b0b7efd89940eb4b14c3b458333cec4ca075a58b4b002c2129cf2099db0f8b26768258b4affc4ced87c58fdb422c46216e2676c3e2c85d629626af57913281d6963e505cb0f357b89940eb4b186150585131bc4ca075a58d12d72c2febc724826c59e12d08c59165b7def134ef1c1675f82cb267681826c59e12d154f696622c23134ef1c167c51a0b29d81d909b16784b384e325945fbfc4d8b3c2598d8952c9d81be26b1ad22cb849f164779cf04d8b3c2599abf72c95ce972269de382cc45849642eb13134ef1c1654e4b0b1c716989a778e0b2c1e5e58f16bce41362cf09676ffbcb2c1e5d89b16784b34f7f259391c6c4d8b3c259b489e2cb1a10626b1ad22ccbe9816519947244d3bc7059a290c2c937bd6269de382cb70e6963fc557134ef1c165ec424b219105c922676c3e2ccf041163e505b13281d69659004cb17d3fb82676c3e2cdbe02164528af13281d6965f8304b1b4abb9099db0f8b29d81e58d12d6c4ced87c59196d72c5480062676c3e2c937bd962dc2d3913281d6964528b0b12cfeb89940eb4b1d99b4586e456d04ced87c5968f462c7666ce2676c3e2c9a25b963137d3133b61f16505a3cb1a4f8dc89940eb4b25e53458b274ac4ca075a58fa4b72c453d1e26503ad2c83c96162610739249,by decide +kernel⟩
def w2_67 := cut w2_65 0 true
def w2_68 := cut w2_67 1 false
def w2_69 := cut w2_68 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_69 : Block 2 w2_69 :=
  ⟨11,0x113b579b96bd9990b4f9cb989dabcdcb5857a65a55315c4ed5e6e5acf1132d3100ff227409d92d5eba61690da3f13a04ec96a58548b437529a09dabcdcb61c6925a96151c4ed5e6e5adb3052d374e86276af372d738d5969ec0b3913a04ec96b56500b4b9d5789d02764b55cdfe5a3567cd213b579b96a6cc7cb49438b89d56c94b4fd3f85a2d643c13b579b96a9e8f4b4adecf89d56c94b5164c65a3a532c84ed5e6e5a6d3232d1b17b6276af372d2ca7d16888f1744ed5e6e5a738e22d1e5566276af372d2fd99168a2fd3613aad9296942408b40afd189d56c94b4aded05a0c0bfe04ed5e6e5a801e02d218c56276af372d3304a168bcd2f13b579b969b1480b46b399c89d56c94b4c73605a26729c4eab64a5a4fcc42d0945ee9227409d92d310101684281b1395da396915624b3e7a19827409d92d374e896803a5b84e813b25a33e272cf45a7e27409d92d1d299967bd33784e5768e5a1da432ce5efce09d02764b48e18c59f5d73c4e5768e5a2a7222cec8b6e48276af372d59f059698e6bf13aad9296a5dde0b48e18b8276af372d5ff45969c028b13aad9296a8e4f8b4a7205909dabcdcb50ca405a4fcc3c4ed5e6e5a728d72d1dfbb689dabcdcb518f165a56120c4ed5e6e5a78bba2d212256c2755b252d34eca1687d8d313aad92969c028cb44b75fc09dabcdcb5313cc5a5c4a7c4ed5e6e5a7edc82d24424e276af372d4278116973b5b13b026a169db0d0b49d6e7922755b252d3e223168ff36f13aad9296989d68b4580a789d56c94b4d12705a32422e4913a04ec969ec0b4b41b98589d02764b50e6725a370a8c4e5768e5a6ac7c2d0d3c9e427409d92d29c819680b0e31395da3968dc2a4b3cc2ff827409d92d2fef69688d15b13a04ec96930ad8b41ef43a272bb472d21b6d967cb8d7249138b7b216a11548b3c3e4989bb7e00b4960e659a80c7c138b7b216a73164b3f807d89bb7e00b4c792459c2718c84e2dec85a28a372cdd071e2716f642d1ab3e9671d42f84e2dec85a00e972cd77f2e27026242cf21179664845704e2dec85a0dcc32cde254e27026242cf88d39667dcab244ddbf0059ef1622cc00e5e26edf802cfe01f9663625384ddbf0059c750c2cba8c4626d9b6d2cd5397165604ff04ddbf0059d45d22cc1477e26d9b6d2cdbca1165967e324138b7b216907dacb3a8ba389c5bd90b49ca0a59e133ae138b7b216869e50b392c1589c09890b3fbb8859ac9dac138b7b21689bc3cb3ac81b89c09890b414d1059b992ac91376fc016822f04b3357ed89bb7e00b42a7d659a7bf8e1376fc016784cecb31f9df89b66db4b388fee5972f48c1376fc0167b7524b339b1b89b66db4b3a26a05980135c924,by decide +kernel⟩
def w2_70 := cut w2_68 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_70 : Block 2 w2_70 :=
  ⟨10,0x2276af372d622739692005f13b579b96a3d5c0b43fa5189dabcdcb5390265a2d7bde44e813b25a8ab892d06ee9627409d92d316ff9679688b413b579b96b77138b4c5bfd89dabcdcb552eae5a3aee9c4ed5e6e5ab63402d24157f227409d92d5240d168a43f313a04ec969f3974b402259a4276af372d33a95168525bf13aad9296929b48b3ef1518276af372d3a4da9688927f13aad929695f2b4b40aa5b909dabcdcb470dac5a006cbc4ed5e6e5a244dd2cf61e1e89dabcdcb47e6ae5a0754cc4ed5e6e5a2b1d92cf99606c2755b252d0dbbb1673ca6b13aad9296889280b3ac487c09dabcdcb4993965a0e2f2c4ed5e6e5a31dfb2cfd0716276af372d1c4a1968038a3913aad92968bf198b3e26a189d56c94b429f7c59dd10fc4eab64a5a1bbaf2cf1f8072489d02764b45af7c59da723c4e5768e5a107ed2cdea6fe09d02764b475dd459e84fcc4e5768e5a1e06a2ce5a06e427409d92cff3ac966c82cf13a04ec968154b8b37220fc272bb472cf427e9665383304e813b25a12e462cea177e27409d92cff6b0167001fb44e5768e59f5f682cd1797648276af372d40d6f968bf19713aad9296993c94b425c8b8276af372d47455968f431b13aad92969c78f8b4407ed909dabcdcb4a67805a1bbaec4ed5e6e5a3f3b22d03d4a689dabcdcb4b39b85a226c6c4ed5e6e5a45d472d073136c2755b252d1b381967ab05713aad92968f431cb3e30a3c09dabcdcb4cd91a5a29104c4ed5e6e5a4c6052d0a86fe276af372d296f59686eafb913aad9296928718b41880b89d56c94b46c5ee59f83b2d244e813b25a482b02cfafb3e272bb472d15ac016763f3304e813b25a553162d01b34e272bb472d1c3999679a083213a04ec9686662cb39b9b389d02764b4407ee59d49bee1395da39680d9a8b3619bd827409d92d16b22167bd92b13a04ec96865d20b3b6b91a272bb472d08503966f9c83249138b7b216943d00b35684589bb7e00b42e0105970b2cc138b7b2169ac3fcb38e0f989bb7e00b462df6598ccd9c84e2dec859f375f2cc170d62716f642d0089696643fd784e2dec859cb40e2cbbd52627026242cd7130165699ff04e2dec859d8fcd2cc2e8f627026242cddfb9965a2947244ddbf0059b94082ca422d626edf802ce383e9655a39784ddbf005990ff62c9e8cce26d9b6d2cb9e669647efd304ddbf00599ee5d2ca5b62626d9b6d2cc0e45164b89e724138b7b216839e50b33dcb989c5bd90b43752a59ac955e138b7b21679a084b32784989c09890b3932325976aadc138b7b2167cf434b342f7589c09890b3adeac5984798c91376fc016752614b2c93ef89bb7e00b3c3e4a5972798e1376fc0166b2558b2b30ef89b66db4b31f1ac593c584c1376fc0166e8390b2ced7189b66db4b33a36c594a51ac924,by decide +kernel⟩
theorem r2_68 : Covered 2 w2_68 := .branch w2_68 2 r2_69.cover r2_70.cover
def w2_71 := cut w2_67 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_71 : Block 2 w2_71 :=
  ⟨6,0x113b579b96d8a334b50befb89dabcdcb6f62645aa0717e13b579b96c4e7bcb4e02f189d02764b5b43ee5a35ff2c13b579b96cb2740b51571189d02764b5e6dea5a50f3fc9138b7b216c22d0cb422d3189c5bd90b540e3059c140dc4e2dec85aba1392cee6f1f209dabcdcb7258d85aba138c4ed5e6e5ba9a9c2d69700709dabcdcb6898e85aa4819c4e813b25b0bea92d3587f609dabcdcb6b83f25abd74bc4e813b25b239312d422a8e489c5bd90b6711545a46d15c4e2dec85ad2e012cfbd0762716f642d756c8168462c792,by decide +kernel⟩
theorem r2_67 : Covered 2 w2_67 := .branch w2_67 1 r2_68 r2_71.cover
theorem r2_65 : Covered 2 w2_65 := .branch w2_65 0 r2_66.cover r2_67
theorem r2_55 : Covered 2 w2_55 := .branch w2_55 2 r2_56 r2_65
def w2_72 := cut w2_54 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_72 : Block 2 w2_72 :=
  ⟨6,0x113b579b80000004b5ff09789dabcdc00000025b320b2e13b579b9705b660b5ab18b89c5bd90b7499985a612d1c13b579b80000004b61168589c5bd90b7a59125a959ddc91362cf096f33a54b42aacb89b1678400000025a4a693e1362cf096cc82ccb3d8279899db0f8b57d2965976406c1362cf096d850c0b4439ff899db0f8b5de15859ad4a7c904ed5e6e00000012db0a17e276af37000000096e34eff84ed5e6e00000012d9c454e2716f64000000096b1ad9304ed5e6e00000012db28fbe2716f64000000096bd21ab244d8b3c200000012d3e0fee26c59e1000000096950b37133b61f16c70edcb3c1dc3826c59e1000000096844f0392,by decide +kernel⟩
theorem r2_54 : Covered 2 w2_54 := .branch w2_54 1 r2_55 r2_72.cover
def w2_73 := cut w2_53 0 true
def w2_74 := cut w2_73 1 false
def w2_75 := cut w2_74 2 false
def w2_76 := cut w2_75 0 false
def w2_77 := cut w2_76 1 false
def w2_78 := cut w2_77 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_78 : Block 2 w2_78 :=
  ⟨12,0x89eb213000000025b5d9cfc4f5909800000012da3cf4e27ac84c000000096cdb6b313d642600000004b62001da09eb213000000025b5cf7fc4f5909800000012d92d4be489eb213000000025b25e42c4f2bfa400000012d8a5d662795fd2000000096bb7f6b413d642600000004b676d2989e57f4800000025b03d1bc84f5909800000012d7f8c4e27ac84c000000096c2845f84f5909800000012d7a106627ac84c000000096be6a0b84f578ea5b207862d75d4ee27abc752d852a616b98b1b13d5e3a96c344d0b5d1e87c27a0dc62d7f92896b60d4f113d5e3a80000004b5e267f89eaf1d4b6250d05aebb8cc4f41b8c5b049d52d6ee3463027ac84c000000096bfc8a713d5e3a80000004b5ed62589eaf1d400000025af1383c4f41b8c00000012d71a57609eaf1d400000025af6aacc4f41b8c00000012d74613e4922795fd2000000096b8c99313c030b80000004b58e51182795fd2000000096bb8cc313c030b80000004b5a4925909e57f48b6093705acfb53c4f2bfa45af13402d651d8e278b2992d71a0096af0f8b113cafe916c28460b5aa92789e57f48b5ed6265acfd16c4f165325ae8c242d60ecb6309e0185cb5d16645ab3b50c4f00c2e5ad54942d571f262775a4c2d63a7d16a80ee3113c030b96bb8cc4b572a6389e0185cb5b5a0e5ab3de9c4eeb4985accdbc2d52f06e302795fd2000000096b6b41b13cafe916bf0864b5aab5989e2ca64b5dc6f25ac767cc13cafe900000004b5b5ae989e2ca6400000025acce94c913c030b80000004b57dc8589e0185cb5c09565ab971ec4eeb4985ad25b02d55bc9e09e0185cb5cb7045ab104ae4904f5909800000012d8a6b8627ac84c000000096c27c4313d5e3a80000004b6030a389eaf1d400000025afc108c4f41b8c00000012d77169e227abc75000000096c1b6fb13d5e3a80000004b5e7165b027ac84c000000096c5231b13d5e3a80000004b6184bd89eaf1d400000025af8dc4c4f578ea00000012d7f105f2489e57f4800000025af90c6c4f00c2e00000012d6e9b2e09e57f4800000025ae7f03e13cafe900000004b5cb70389e57f4800000025ad25ded13cafe900000004b5af8b7c2780617000000096ada0cf13c030b80000004b577e9fc09e57f4800000025af06cac4f2bfa400000012d6e906689e0185c00000025ac159dc924,by decide +kernel⟩
def w2_79 := cut w2_77 2 true
def w2_80 := cut w2_79 0 false
def w2_81 := cut w2_80 1 false
def w2_82 := cut w2_81 2 false
def w2_83 := cut w2_82 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_83 : Block 2 w2_83 :=
  ⟨10,0x113cafe916c6b52cb5bff3d89e57f48b60ec6c5acc71bd13c030b96bfb4d4b56097b82795fd22d92f2196b5f97b13c030b96c27da8b577a87909e57f48b5dc8545ac6f35c4f165325ae03bf2d5c71be09e57f48b5afc1c5abd2a8c4f2bfa45ace1a92d5d33ee279091e2d638ab16acd817113cafe916b6af8cb5801ef89e57f48b5a1f365abd4d4c4f2123c5ac9f5c2d5b238e309e2ca64b593ace5aaf1a1c4f165325ac00f82d562c162785c412d5c84716a953d3113c594c96b32d90b56403189e2ca64b585e245aaf402c4f0b8825abbebd2d541c463089e57f48b5e7d865accb63c4f165325ae5ea82d5f55b609e57f48b5c0de05ac2f11c4f2bfa45ad3d592d6017c6279091e2d6669716ae4aa704f2bfa45ad6ae32d61873e279091e2d67d6616af02b3244f165325ad26c22d5a72d6278b2992d62e7c16ac893b13c2e2096afb2dcb5563d18278b2992d6455516ab80539184f00c2e5ad23262d5568662775a4c2d6212f16a72ecb04f00c2e5abbc922d50835e27806172d5900c96a5ced344f00c2e5abeab72d51f85627806172d5a72d96a84c0b13bd80d96ab77bcb5344e38c2775a4c2d56dc796a2491b13bad2616ac2770b518257c227806172d6bf2f96ac276f13bad2616b277a0b5451a5827806172d6233316a9b5d713c030b96adf1a8b53a1f389e0185cb5754885a9ff4de44eeb4985ab65db2d4c63162775a4c2d54dd696a3bf7313bad2616ab26c0b523cb1c8c09e57f48b5f311c5ad26c1c4f165325aeb8c32d62332e09e57f48b5fe3145aca143e13cafe916b984bcb59155389e57f48b5b30725abee7bc4f2bfa45adc55b2d60e0bf2278b2992d6c0a816aea90f13c594c96b2e0a4b561c1789e2ca64b59cae65ab3bcfe413cafe916baea78b59cae589e57f48b5c3e085ac497ed13c594c96b76c40b56d2bd9227806172d6ec6516aa148713c030b96b8c994b55c143c27806172d650a216ab26bf13c030b96b01574b545adba2775a4c2d5e08516a5328304f00c2e5acfb542d5448862775a4c2d60db496a6a253249,by decide +kernel⟩
def w2_84 := cut w2_82 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_84 : Block 2 w2_84 :=
  ⟨12,0x113d642616d4ad4cb60935989eaf1d4b66d9565afc11bc4f578ea5b1dc362d7445fe27abc752d91ade16bb90a7904f5909800000012d87f37627abc752da0e3296bcfb0b213d642616c99028b5e223189eb2130b6258225aeb87cc4f590985b01eee2d73a54e27ac84c2d7c15316b7609344f590985b04c4a2d7030bf089eb2130b657ac65af6c55c4f590985b185de2d789eee27ac84c2d8533396bb408313d642616c029dcb5c67aba309eaf1d4b6148ec5ae30a5c4f41b8c5afc4672d6a802609eaf1d4b5e7da25ae0471c4f4ca0c5aeceb22d6ca16609eaf1d4b5d17385adb62fc4f578ea5ae3d632d6b3f3689eaf1d4b5d45005ad7ef1e13d328316b86db4b59ef3b89e99418b5c64b65ad0eb2e113d5e3a96bdb158b5b845589eaf1d4b5d72ae5ad95edc4f578ea5aed0212d6d66ef09e99418b5cc0225ad25b8c613d06e316b97a1cb59670389e83718b5b56665ac8749c4f41b8c5adc22b2d64f33f09e6dad4b5aa3e05ac16e8c44f41b8c5ae8c332d670d4627a0dc62d6f7fa96b2d5e313cdb5a96b5ff38b588a598c227abc752d87f3796ba30cb13d06e316c07ac0b5b57c5827abc752d7ccd396b7bfd313d5e3a96bf1b0cb5c3b15c27abc752d77ec796b70f0313d328316ba364cb5aa73f827abc752d7956496b7c57f13d328316baeb80b5b02a59227a0dc62d7737896b43e6b13d06e316b8762cb59c6e789e6dad4b5b5af05ac733bc13d06e316b92bb4b5a227589e6dad4b5bb5da5aca116c91813d642616cdb6b4b5f8d8589eb2130b63bdb85ae8eb7c4f590985b2370d2d77464f227abc752d8abcd16bb9bc313d06e316c1e0acb5c0ddf827abc752d8d7fb96bd037b13d06e316c3435cb5cc25d909eaf1d4b6040c45ae4aecc4f578ea5af57cf2d70f65627a65062d773fd96b6bb4704f578ea5af84a12d72600e27a65062d78a7096b77073244f41b8c5af40df2d6b571627a0dc62d73c0d96b4fb3713cdb5a96b820c0b599d7b827a0dc62d7528a96b3f0c3904f578ea5b079312d7528a627abc752d7d8a016b824cf13d5e3a96bf76acb5c6c2fc89e83718b5f33fe5adc55ac4f41b8c5aed1dc2d694b8627a0dc62d77f3716b559ef9249,by decide +kernel⟩
theorem r2_82 : Covered 2 w2_82 := .branch w2_82 0 r2_83.cover r2_84.cover
def w2_85 := cut w2_81 2 true
def w2_86 := cut w2_85 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_86 : Block 2 w2_86 :=
  ⟨10,0x113cafe916c106a4b59124789e57f48b5d56bc5ab4ecac4f2bfa45af08c32d5d70cf227806172d73f8916ab119f13c030b96b51810b5313cba09e57f48b61f2325ad4603c4f2bfa45af65582d6064ae2795fd22d7e08e16b1a903913c030b96bcdf0cb57051789e0185cb5b46745aa48f5c4f00c2e5adff9f2d553a17242795fd22d6b8d196abd94b13c594c96b23fd8b54282182795fd22d6040916a6ed3313cafe916b0de20b53d6b7c278b2992d5aae316a363db113cafe916b73df8b56ab8b89e2ca64b59dc425aa73d5c13cafe916b25760b55711389e57f48b57936c5aa1b36c4f2bfa45abf8e12d5256e72278b2992d5da3416a75a3b13c594c96ac5d98b527263a309e0185cb575c345a84f01c4f00c2e5aa73d62d3fb38e2775a4c2d4c8db969c4ef7113c030b96b03258b515ed389e0185cb55a5905a856fdc4eeb4985a9f0fb2d3ba4de302795fd22d7164396aed19f13c594c96b52decb55a58f82795fd22d7446016b048db13c594c96b6a014b5661d1909e57f48b59e6ae5ab1765c4f2bfa45ac27d82d53d26e2795fd22d62b4d16ac68fb13c848f16af982cb55531392278b2992d6091b96a8d6f313c594c96ad1a14b53313389e2ca64b56eae05a9c7fee413cafe916b48720b56eadf89e57f48b5aa00a5aba426e13cafe916b214a4b56926389e42478b58295c5aad892c13cafe916b2ce08b56efe389e42478b5886385ab0766c913c594c96b1bcd8b55282f89e2ca64b57484e5a9f72fc4f165325abd2a92d54b67e2785c412d5b11596a898b324913c030b96b1a904b53e1f589dd6930b5711b25a90efec13c030b96b31c70b549ed789dd6930b57cc085a96dc1c84f00c2e5ab30e92d4a9f2627806172d54a0c16a2dadf44eeb4985aa4f6c2d3ea53e09e0185cb571c705a9b290c4f00c2e5aac2f72d48acf627806172d578d116a51313913bad2616aab434b51a1b789dd6930b5420d85a833dfd249,by decide +kernel⟩
def w2_87 := cut w2_85 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_87 : Block 2 w2_87 :=
  ⟨12,0x227ac84c2d9e25796bb59a313d5e3a96c80e20b5c9a4d89eaf1d4b60dc0c5ad12f6c4f578ea5b0caca2d6b8d17209eb2130b68f33c5af91abc4f578ea5b2b9b72d78461627abc752d8935e96bac2af13d06e316c11888b5b9efb827abc752d8c0f096b8b21b9213d642616c3da28b5b380189eb2130b5f79805ad42d5c4f590985aedbb82d6309ce227ac84c2d8a99116b7ea0313d642616c06730b5b42f389eb2130b5e722a5ad5d62c4f590985ae9c3c2d6601768c27abc752d79a3996b2e92b13d06e316b94c88b57b0cb827abc752d6e5ae16b0739f13d5e3a96b4b880b56fedda27abc752d6fd4096b1321f13d5e3a96b5758cb58400589e99418b59d9625abaf2bc613d06e316b3a738b553ae989e83718b5a32385ab6ac1c4f41b8c5ac7bf42d566adec227abc752d7c8d616b4646f13d06e316bac2b0b586f0f827abc752d714b916b1efcf13d5e3a96b960bcb595655c27abc752d6c63916b13ddf13d328316b46f50b57bd69827abc752d6dda616b1fadf13d328316b52b08b581c139227a0dc62d6bb8d96ae695713d06e316b2acacb55fa1989e83718b59b45c5ab9d4fc4f36d6a5ac698d2d59644e48c09eb2130b635dd25ae582ec4f590985b209e12d75a85f09eb2130b60ec105adff4bc4f590985af95a12d6dda5e27ac84c2d7655c96b4794713d642616bbe408b5a9a29c827ac84c2d868ba16b9713313d642616bfc574b5c30c589eb2130b5e4e305ad7ba3c4f590985af54f92d70d22627ac84c2d7726b96b6a7fb24913d5e3a96bfb854b5c27dd89eaf1d4b5ea3385ad771ad13d06e316bc3594b592baf827abc752d824d696b9c38713d5e3a96beb5b8b5ba891a27a0dc62d7b4a716b3cd5b213d5e3a96ba1ae0b59b45b89eaf1d4b5d6a185ad08fbe13d5e3a96b7a7c8b595b8589e99418b5af2fa5ac3d29c13d5e3a96b8618cb59b93589e99418b5b50045ac6c14c913d06e316b69730b57f1c189e83718b5ba8925ac27d7e13d06e316b423f0b57990789e6dad4b5930e05ab5bd2c13d06e316b4de58b57f70789e6dad4b598e3c5ab8ae6c904f578ea5aee32d2d6d400e27a65062d7397296b4de5704f578ea5af11192d6eb29e27a65062d7507296b597ef213d5e3a96b8be24b5a167b89eaf1d4b5c8d425ad227be13d328316b75950b593597827abc752d73a5516b6200f13d5e3a96b83d94b5a735989eaf1d4b5c4cd65ad50d0e44f4ca0c5ae04722d68bd4627a65062d6db1816b3253f4913d06e316b80a48b58ad3389e83718b5c614c5ac8528e13d06e316b597f0b58549d89e6dad4b59eb305abb9c6c13d06e316b650b4b58b1cd89e6dad4b5a47bc5abe871c9249,by decide +kernel⟩
theorem r2_85 : Covered 2 w2_85 := .branch w2_85 0 r2_86.cover r2_87.cover
theorem r2_81 : Covered 2 w2_81 := .branch w2_81 2 r2_82 r2_85
def w2_88 := cut w2_80 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_88 : Block 2 w2_88 :=
  ⟨6,0x44f590985b9549d2d8fcbae27ac84c2db1a5e16be1bdf13d642616db9f70b608351c89e57f48b6baa945ae71aac4f2bfa45b2b2532d6e18ee27806172d8780596affa2b04f2bfa45b367f12d73f88e27806172d8d37496b2ef0b2413d642600000004b61f23189e57f4800000025afe528c4f2bfa45b41a532d6bada62795fd2000000096b8b19b92,by decide +kernel⟩
theorem r2_80 : Covered 2 w2_80 := .branch w2_80 1 r2_81 r2_88.cover
def w2_89 := cut w2_79 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_89 : Block 2 w2_89 :=
  ⟨8,0x227ac84c000000096cc320313d642600000004b68f33bc27ac84c000000096c6a0a713d642616dfdd0cb61324389eb2130b69a7c45afe693c4f590985b2b7e82d71221e27ac84c2d989ef16ba0a57813d642616d62080b61424589eb2130b6792ba5aee016c904f5909800000012d98bc0e27ac84c000000096c8278313d642616d8e490b5f314f89eb213000000025b04df8e49,by decide +kernel⟩
theorem r2_79 : Covered 2 w2_79 := .branch w2_79 0 r2_80 r2_89.cover
theorem r2_77 : Covered 2 w2_77 := .branch w2_77 2 r2_78.cover r2_79
def w2_90 := cut w2_76 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_90 : Block 2 w2_90 :=
  ⟨6,0x227ac84c000000096dfbaf713d642600000004b6b83f189eb213000000025b46a72c4f2bfa400000012d871a4609eb213000000025b2531de413d642600000004b755b4789eb213000000025b88627c4f5909800000012d9daffe27ac84c000000096d4303b92,by decide +kernel⟩
theorem r2_76 : Covered 2 w2_76 := .branch w2_76 1 r2_77 r2_90.cover
def w2_91 := cut w2_75 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_91 : Block 2 w2_91 :=
  ⟨5,0x89eb213000000025beeebac4f5909800000012e0ccf8709eb213000000025bc226bc4f5909800000012dd0774e27ac84c000000096d4a4a3413d642600000004b7dac7b89eb213000000025b7f0e5c9,by decide +kernel⟩
theorem r2_75 : Covered 2 w2_75 := .branch w2_75 0 r2_76 r2_91.cover
def w2_92 := cut w2_74 2 true
def w2_93 := cut w2_92 0 false
def w2_94 := cut w2_93 1 false
def w2_95 := cut w2_94 2 false
def w2_96 := cut w2_95 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_96 : Block 2 w2_96 :=
  ⟨12,0x89eb2130b6cf7d25aef537c4f590985b347ba2d63da8e27ac84c2da03f116b50cc7913cafe916cbca60b56c67f89e57f48b5f76745a8e8aac4f2bfa45b07ded2d4d98f7209eb2130b6fdd7c5b07decc4f590985b4c4c32d703dfe27ac84c2dabf2f96bb2403913cafe916d1a9ccb59e22589e57f48b627aaa5aa7a3cc4f2bfa45b1f9762d681f0e27806172d81af696acf82b2484f590985b0d05b2d5e43ae27abc752d7851196acf72b13d5e3a96b736dcb53ffc7a09eb2130b6324b65ac90e9c4f578ea5afcd6a2d6034ce27abc752d748f596ab268b484f590985adf44c2d5452c627ac84c2d65b6916a52f6b44f590985ae57762d577bae27ac84c2d68d3a16a6c5bb613d5e3a96b0b46cb51833589eaf1d4b55deec5a8677cc4f41b8c5aa0b812d3c1786227abc752d6487516a49d7713d5e3a96ad4ef4b519ac989e83718b54e0365a7e92bc604f590985af1b502d5a9de627ac84c2d6bea096a858b713d642616b77ce8b54f42dc89eaf1d4b59e7ca5a98c49c4f578ea5ad560c2d4f830709eaf1d4b576e5e5a93275c4f41b8c5aad3df2d42747e09eaf1d4b5833985a996b1c4f41b8c5ab36cf2d4598ee4922795fd22d6a19916a0da5713c030b96adee18b4cd91982795fd22d703e016a4067f13c030b96b10570b4e71c3909e57f48b54ca5c5a6f820c4f2bfa45a9275e2d34f1a6278b2992d421859696e527113cafe916ab268cb4ebd1389e57f48b5318945a704c2c4f165325a8a84a2d310156309e0185cb51390c5a52deac4f00c2e5a75e8a2d26a17e2775a4c2d33cec968fbb9b113c030b96a40680b4b29f389e0185cb4f88385a53b64c4eeb4985a6dfbe2d22b376302795fd22d596a1169f106f13cafe916ae4034b5051afc2795fd22d4f830969da9e713c594c96a432d0b4d0c6b82795fd22d529d1969f3d6f13c594c96a5c120b4dd6d39227806172d4e4aa1697ecc713c030b96a0a360b4b438389dd6930b4e899a5a4bd1fc13c030b96a232fcb4c0e9189dd6930b4f520e5a522f9c92413d642616c94444b5aac1789eaf1d4b611acc5accc15c4f578ea5af52d22d5c8066827ac84c2d9864096b85f7f13d5e3a96c52864b5b1c8789eaf1d4b5f64145ac5327c4f578ea5b010702d659bc72427ac84c2d7be0016b0672f13d642616b90184b55ba57a27ac84c2d7edee96b1ee5713d642616ba82d0b567ed7b09eaf1d4b5b6ec05aa53a2c4f578ea5ac7b962d4fd0c627a0dc62d5cc7596a45b5f113d5e3a96b85f80b556c2189eaf1d4b59b91a5aa5cabc4f41b8c5abfa332d4bcde63027ac84c2d84c9116b3723313d642616bc00d0b5741b189eb2130b5ebdc65ace360c4f590985ae7d892d600b96489eaf1d4b5cef1a5abfa32c4f41b8c5ad959a2d58bd5609eaf1d4b5dacd25ac5aa8c4f41b8c5adf4c72d5bc38e427abc752d69e5816ad716b13d5e3a96b27c74b557cd5a27a0dc62d62d5496a76f3704f578ea5ad9c012d5de85627abc752d6677e96ac7d5713d5e3a96b3faa4b569ef9c89e83718b5974965aadac9c4f41b8c5ac1ce82d51e85692489e57f48b5d92025a9c953c4f00c2e5ad03e22d400efe09e57f48b5f0df05abc8fbc4f2bfa45ae4d272d546db689e0185cb5b863c5a8c78ac84f2bfa45abf2052d4465f62795fd22d55b0896a0cd9f13c594c96a74c24b4e9f91889e57f48b58a6505a8efd1c4f2bfa45ab17ab2d44b4f6278b2992d51a7a969ecd4b184f00c2e5aa2bef2d3628fe27806172d477e91699afeb13bad2616a031b0b4b0ffb889e0185cb551b6e5a728d6c4f00c2e5a952102d367eb62775a4c2d4377e1697b0b31813cafe916b2cde4b52a41f89e57f48b5a25ee5a9b379e13cafe916ade1c8b51f20389e2ca64b552c1a5a81607c13cafe916af6198b52b52189e2ca64b55eca65a877e8c913c030b96abbaa8b4f177389e0185cb569d965a7edc7e13c030b96a6cde8b4e65bd89dd6930b51a1705a64f86c13c030b96a85044b4f2a2389dd6930b5263425a6b20cc9249,by decide +kernel⟩
def w2_97 := cut w2_95 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_97 : Block 2 w2_97 :=
  ⟨7,0x89eb2130b7b0bc65b00b0bc4f590985beeebb2d8c92d709eb2130b713db45aea22dc4f590985b51a0e2d6c825e27ac84c2d8f12e96ac502313d642616ca8ea0b57ba1fc827ac84c2dd077516c0af0b13d642616da3c9cb5e369f89eb2130b66c3545aca2c3c4f590985b41c672d7945f627ac84c2d92d9096b594a7249,by decide +kernel⟩
theorem r2_95 : Covered 2 w2_95 := .branch w2_95 0 r2_96.cover r2_97.cover
def w2_98 := cut w2_94 2 true
def w2_99 := cut w2_98 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_99 : Block 2 w2_99 :=
  ⟨11,0x113d642616cdbb6cb57778b89eb2130b604bf65a93a50c4f590985b0f36a2d507cff22795fd22d7edab96a07da713cafe916b23cb8b4b3a7189e57f48b5abe6c5a67529e413d642616d3eff4b5abe6b89eb2130b637b045aae18cc4f590985b284462d5d80e722795fd22d8b6cc96a7204b13cafe916b8af8cb4e936989e57f48b5dea705a81adee484f590985ada7222d4428de27abc752d5ede0169fe40313d5e3a96aa6e48b4d6e9da09eb2130b5cece85a95b02c4f578ea5acac5f2d467a1e27abc752d5b691969e3a1b484f590985aabce22d3a19ae27ac84c2d4bdd2969803b744f590985ab26c12d3d788627ac84c2d4f2fe9699b50b613d5e3a96a3c1f0b4cb89f89e83718b5014045a57539c13d5e3a969de4fcb4a33df89eaf1d4b4f5e225a5505fe13d06e3169b21fcb486585889eaf1d4b52b6065a6c87ec4f41b8c5a874dc2d2f0dee09eaf1d4b5034225a58699c4f41b8c5a733d42d24fe063027ac84c2d5fbfa96a0684313d642616a93df0b4db17989eb2130b5570485a7435ee44f578ea5a9c4b02d399e9e27a0dc62d46f6f1699359b04f578ea5aa2d862d3cf27627a0dc62d4a404169ae0db213d5e3a96a210e4b4be4d189e83718b4f3c9e5a50be4c13d5e3a96a3b61cb4cbabb89e83718b500fe45a5772ec9244f2bfa45aa0fa02d27461627806172d42162168c65e704f2bfa45aae18d2d2e0a6e27806172d48aff968fcd5b213cafe9169c8d60b474cfd89e57f48b4bc37c5a34b64c4f165325a4facd2d131ebe22795fd22d3c74396904eb313cafe91699359cb47717189e2ca64b4acd965a2d17fc613c030b969555d8b43ae0989e0185cb48275a5a17c1ac4eeb4985a32c5c2d04a16e227806172d2e0a71689137313c030b9691fffcb43d42f89dd6930b4732085a10280c604f2bfa45a7f8dd2d23fff62795fd22d4312d1693addf84f2bfa45a6b8372d212986278b2992d2e8f7968cf93704f2bfa45a7222e2d24867e278b2992d31e1d168ea903244f00c2e5a696712d158ec627806172d275bc16895ceb13bad2616901344b42dfef827806172d2ab0b968b0e0b13bad261691bf10b43b929924827ac84c2d7a13596a8b61713d5e3a96b5e688b53444789eaf1d4b5876ae5a86259d04f590985b00b0c2d57e55627abc752d721c616a9c69313d5e3a96b418c4b526599a427ac84c2d62fa696a3b61b13d642616ac7fd0b4f5a4da27ac84c2d662e696a557fb13d642616ae1bb0b502c2db09eaf1d4b552b085a807f1c4f41b8c5a9b05a2d39116e09eaf1d4b52abfe5a6c77ac4f41b8c5a870bd2d2f0cf6227abc752d57e55969e2d3313d5e3a96a6f678b4e617d89e83718b51b1605a64b37c604f590985ad904c2d4decee27ac84c2d5f68796a1f8bf13d642616b1496cb51cae1c89eaf1d4b56c5f85a7f392c4f578ea5abc8762d42d81709eaf1d4b5448ce5a7992ac4f41b8c5a93fcc2d359fbe09eaf1d4b5514b25a800bfc4f41b8c5a9a6122d38defe4922795fd22d5d80e969a59c313c030b96a79770b49939582795fd22d63da9169da0cb13c030b96aac970b4b39b7909e57f48b5196005a55616c4f2bfa45a78b4d2d27dca6278b2992d352d696905567113cafe916a4cb34b4b7fbb89e57f48b4fe7265a56580c4f165325a70e472d23fcd6309e0185cb4dff7c5a38942c4f00c2e5a5bfde2d1977862775a4c2d26cef9689215b113c030b969da0ccb47e76389e0185cb4c51985a39984c4eeb4985a543212d159a06302795fd22d4cce21698a32f13cafe916a7ff90b4d21c3c2795fd22d42d8196973a5313c594c969dd828b49d20582795fd22d460cd9698db4313c594c969f73d8b4aa3239227806172d41b4b1691751b13c030b969a4388b48068189dd6930b4b57165a31d4fc13c030b969be084b48d84989dd6930b4c263a5a38687c9249,by decide +kernel⟩
def w2_100 := cut w2_98 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_100 : Block 2 w2_100 :=
  ⟨7,0x113d642616ea3484b59a8e389eb2130b7820205ae7673e13d642616d65dbcb56cdef89eb2130b6410d25aa522ac4f590985aebc042d4cd84627ac84c2d678e0969f396b04f590985af8a9c2d53819e27ac84c2d6e0d396a2935f2413d642616dc86ecb5a169589eb2130b672fb25abf7f4c4f590985b055db2d5a0fde27ac84c2d7471916a5dfbf04f590985b11dc42d60833e27ac84c2d7abb316a91ea7249,by decide +kernel⟩
theorem r2_98 : Covered 2 w2_98 := .branch w2_98 0 r2_99.cover r2_100.cover
theorem r2_94 : Covered 2 w2_94 := .branch w2_94 2 r2_95 r2_98
def w2_101 := cut w2_93 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_101 : Block 2 w2_101 :=
  ⟨6,0x44f590985c5dab02d8ea31627ac84c2df65d596be72bf13d642616e184a0b5c776189e57f48b699dfe5aaa00dc13d642616e79b70b5fb6ad89e57f48b6cb38e5ac44e6c904f5909800000012da7dfe627ac84c000000096cb273f13d642616ed7db8b62db3189e57f48b6faec05addc4dc13d642616f32bf0b65e52f89e57f48b728fce5af6663c92,by decide +kernel⟩
theorem r2_93 : Covered 2 w2_93 := .branch w2_93 1 r2_94 r2_101.cover
def w2_102 := cut w2_92 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_102 : Block 2 w2_102 :=
  ⟨6,0x113d642600000004b71f9ed89eb213000000025bc100fe13d642617285588b6c3ddd89eb2130b86310e5b3ffd3c4f590985bcaca72d77e4d627ac84c2df165d96c26ebf904f5909800000012dc9d7ce27ac84c000000096dc86eb13d642616fe7eecb645ac789eb213000000025b3b1d6e49,by decide +kernel⟩
theorem r2_92 : Covered 2 w2_92 := .branch w2_92 0 r2_93 r2_102.cover
theorem r2_74 : Covered 2 w2_74 := .branch w2_74 2 r2_75 r2_92
def w2_103 := cut w2_73 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_103 : Block 2 w2_103 :=
  ⟨5,0x44f5909800000012e1727ee27ac84c000000096f9b58713d642600000004b69263989eb213000000025b7b131e413d642600000004b91390f89eb213000000025c439b6c4f5909800000012dd4d4de27ac84c000000096f5414f92,by decide +kernel⟩
theorem r2_73 : Covered 2 w2_73 := .branch w2_73 1 r2_74 r2_103.cover
theorem r2_53 : Covered 2 w2_53 := .branch w2_53 0 r2_54 r2_73
theorem r2_45 : Covered 2 w2_45 := .branch w2_45 2 r2_46 r2_53
def w2_104 := cut w2_44 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_104 : Block 2 w2_104 :=
  ⟨6,0x113d642600000004bb6cf4789eb213000000025c82ee2c4f5909800000012e6e04d72276af37000000096fa3c6713b579b80000004b888911c276af37000000096e7121b1362cf080000004b565a038276af37000000096fe913f1362cf080000004b62b7eb9209eb213000000025e4dd90c4f5909800000012e943f8e27ac84c0000000975a3017913b579b80000004b925b9189dabcdc00000025cd5219e13b579b80000004b896d3f89b1678400000025b6ba38c13b579b80000004b92059789b1678400000025bb4f5cc92,by decide +kernel⟩
theorem r2_44 : Covered 2 w2_44 := .branch w2_44 1 r2_45 r2_104.cover
theorem r2_18 : Covered 2 w2_18 := .branch w2_18 0 r2_19 r2_44
theorem r2_10 : Covered 2 w2_10 := .branch w2_10 2 r2_11 r2_18
def w2_105 := cut w2_9 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_105 : Block 2 w2_105 :=
  ⟨7,0x89eb213000000025f64d51c4f59098000000130cd060e276af37000000097f8dfbb213d642600000004bdc7ac789dabcdc00000025e41f44c4ed5e6e00000012e8c5406827ac84c000000097db4f6f13b579b80000004bd9d9f389dabcdc00000025db3ecbd244c5488400000012ec9cad6250d686000000096ee0f6f04c5488400000012f119ad6250d6860000000971650a72131522100000004b68598389435a18000000259623f5c131522100000004b7e0c8589435a1800000025a22ae9c904f59098000000130ed74ae276af370000000980cee7704f590980000001302a261709eb213000000025fc7b44c4ed5e6e00000012f962b96276af3700000009787bb23413d642600000004bcb9a5bc898a910800000025e831cac4a1ad0c00000012e649696098a910800000025d0b3f0e131522100000004b8d895d89435a1800000025aafe4cc131522100000004b973b4589435a1800000025b0d6f1c92,by decide +kernel⟩
theorem r2_9 : Covered 2 w2_9 := .branch w2_9 1 r2_10 r2_105.cover
theorem r2_7 : Covered 2 w2_7 := .branch w2_7 2 r2_8.cover r2_9
def w2_106 := cut w2_6 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_106 : Block 2 w2_106 :=
  ⟨7,0x113d642600000004cb5c31d898a91080000002621495bc13d642600000004c46f15dc27ac84c000000098ebf2af13d642600000004c32e8bb89eb2130000000261fa21fe44c5488400000013008c246262a4420000000977cab67131522100000004bcea96dc827ac84c00000009888291b131522100000004c13f0d9898a910800000025ec8b46c4c5488400000012f76ca772489eb213000000025d71e70e,by decide +kernel⟩
theorem r2_6 : Covered 2 w2_6 := .branch w2_6 1 r2_7 r2_106.cover
theorem r2_4 : Covered 2 w2_4 := .branch w2_4 2 r2_5.cover r2_6
def w2_107 := cut w2_3 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_107 : Block 2 w2_107 :=
  ⟨6,0x44f59098000000138f5a30627ac84c00000009c132e1344c54884000000137254c0e262a44200000009b2fceeb413d642600000004dcc8089898a910800000026ae7ac6c13d642600000004d2eff69c89eb2130000000267845b2c4f590980000001349295d6262a4420000000996f342704f590980000001328b61ff227ac84c0000000988bf60b9,by decide +kernel⟩
theorem r2_3 : Covered 2 w2_3 := .branch w2_3 1 r2_4 r2_107.cover
def w2_108 := cut w2_2 2 true
def w2_109 := cut w2_108 1 false
def w2_110 := cut w2_109 2 false
def w2_111 := cut w2_110 1 false
def w2_112 := cut w2_111 2 false
def w2_113 := cut w2_112 1 false
def w2_114 := cut w2_113 2 false
def w2_115 := cut w2_114 0 false
def w2_116 := cut w2_115 1 false
def w2_117 := cut w2_116 2 false
def w2_118 := cut w2_117 0 false
def w2_119 := cut w2_118 1 false
def w2_120 := cut w2_119 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_120 : Block 2 w2_120 :=
  ⟨9,0x89435a18aeaf6685644651c4a1ad0c5705a652af847be8932bd88adb9a8455c713ec4995ec45667f002ab97d2624caf622b454509565f457904a1ad0c5797a692b454506250d6862ba3555958df44f44995ec4571e2b52b07564e24caf622b667b0956eecef484a1ad0c5690bd32aed759e24ebf6a2b2965f1567124704a1ad0c56b32be2aff9b4e24ebf6a2b3acb695703cd321286b43158f5220ab615db89435a18ac26c925586567d1275fb5157fcda8aae3f6f893afda8abaa846554791ad04a1ad0c566043b2ad598ee24ebf6a2b11479155b333b244995ec45614a992aaeba6e24aa6412aeb2b095479b9f04995ec45637d142ac13f2e24aa6412afced71550f5ef212657b115703cd4aa662b78932bd88ab2ddc455089a3d125532095609f98a9e7fb5892a9904aab0d0654c9703d04995ec455e4a982a971ae624aa6412ad349515466c171255320955f3124a9ded93a48250d6862b6a5679588a3c71275fb515a5dcc8abc952f8250d6862b7aa181581db8f84a1ad0c56824fc2ae78c6624ebf6a2b227ba9564449f04a1ad0c56a36f32af906de24ebf6a2b3338e156d1943244995ec4565a0922ad3494e24aa6412b0e376155a12a704995ec4567b53c2ac5e4e70932bd88ac0edc85552da8c4954c8255c9b462a8a38760932bd88ac5288655768b0c4954c8255ebe632a9c3fee492248a3e12b309ab95523f5b12451f0957ad674a9e93bb89228f84ac1d594551a33ce4489658855e4d6a2a651066244b2c42ab7000951d5e63122596215648354a937a05c8248a3e12b51f9d1564835312451f09594a0dcaa7da53a244b2c42b147f915452ae71225962156d49f8a9825ab8912cb10abaea4a54e593ce4849147c25597d162a6f9ae6246a8192aac8da1527f2b3049147c255bbb3c2a827f9e246a8192abeadd15317d3f212451f09550f5f0a96965f89228f84aa3360c548a136d123540c95413fd0a8ea6b9891aa064a9b58ce544a83dd049147c255684aa2a6d6336248a3e12a9f35e952c1c47448d50325529d132a4dd53e246a8192a7ff0b951c50d349122596215468cf4a8c05ab890b0ef4a9b635a54205d4c1225962154fb4a8a90d717890b0ef4aa0031254474a5c8489658854c5f502a1ac2f6244b2c42a4dd541502b0574485877a5486b8c29fad196242c3bd2a2e2e294f2b2ef41225962153ac998a8b8b898912cb10a9824b05431e30d12161de952b1284a839b79890b0ef4a9046fa53f2503d2412451f09577a904aa53a25891aa064ab4151a54eb265c12451f095802938aa9b5c5891aa064ab860ac550f61bc849147c2558bc9d2a6aeabe246a8192aa6d719530495f123540c954901b0a92e107a09228f84ab5cafc54fa434c48d503255709902a5deaae48912cb10aac4fa454ac4a0c485877a552420d2a369e0e0912cb10ab0a6bc54d0e42c485877a55473622a491abe4244b2c42a87b0e15208df3122596215396a68a8b011fa242c3bd2a687219510c61312161de9529c6d0a831af3a0912cb10aa65536547d35ec485877a54f489b2a342db6242c3bd2a65849950f99334924,by decide +kernel⟩
def w2_121 := cut w2_119 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_121 : Block 2 w2_121 :=
  ⟨10,0x89435a18ad9974c55ac9d4c4a1ad0c5652cbf2aab3cee250d6862b3c3c5955f9e17912657b11593be58aa589098932bd88aba80b854d5d85c4995ec455fa72b2a7f4ed7209435a18ae282bc55fa72ac4a1ad0c569d2f12ad2bcce250d6862b6078d9572e01b912657b115a5f290aaf748f8932bd88ac3fcde5526633c4995ec456446522aa695e724250d6862afec38155002d31275fb5156f8648a9ffc378250d6862b11e2f955a0f4b1275fb515792e3caa50ee9909435a18ab4f9f85514a6ac4a1ad0c557cc922a74927e893afda8aad07a654d469ac49d7ed4553d2402a546a368250d6862ae750f154f48ff1286b431568f94caa23dbda24ebf6a2ac7b8a953f52cf1275fb5155928a4a9a4047a48932bd88aafcf0c54bf83fc4954c82553ea492a3f791e0932bd88ab4af3454e87ddc4954c82556607c2a54286e424caf622a943ba9524fe1712657b1153f52d0a8d09e7a24aa6412a743ef1514d4ab1255320952f4faca84f2afa0932bd88aaa01bc54bd3eac4995ec455252ce2a48f12e892a9904aa20eec547cfe5c4954c8254e583d2a28c73e9209435a18ac9219a558f714c49d7ed4560a5f92aa806ee09435a18acdabca55b5aa5c49d7ed4562f0fa2abb541e4250d6862afa3d1955928a31286b43157281a8aa736e9a24ebf6a2adad5315494b371275fb51562c950a9f45e3a09435a18ac32b70558b253c4a1ad0c55ef3032ab041ee893afda8abb5d68554c114c49d7ed455b0aee2a90aefe9224caf622ae5c0395441dd7125532095631bcca9a15bb824caf622af847c154ddcdb1255320956c776ca9f018390932bd88aaed50854e583cc4995ec4554c1152a5d39a6892a9904aa6ee6e54a5a77c4954c82550cca92a3d4206824caf622ace249154332a312657b1155c7ee0a9c409fa24aa6412aaeba71533543f1255320954cc570a944f1fa492248a3e12ae838f952ac98f12451f095551d58a8a8cfb89228f84aaf7490547df5fe4489658855512352a149b1e244b2c42a6a0d014f489cf1225962153f034ca7f900dc8248a3e12b0d5de153f034b12451f09568761ca94d03989228f84ab8e27e54ce0e1e44896588559ce9c2a3dd5f6244b2c42a9181595097523122596215523f5ca89c4d3c909228f84a9fd3b6543e2c1c48d503254be63829fe98d609228f84aa4cc685467f00c48d503254e68bf2a13adb64248a3e12a5428715049e1712451f0951f3f98a7cd4dba246a8192a33f8094f45a63123540c950f227ca74b06ba09228f84a9a15bc543c89ec49147c254a5a782a088326891aa064a92162053fbe17c48d5032546597a29e824e692244b2c42a3efb014ef00ab12161de950f5544a6f53df8244b2c42a5340e94f9a4b312161de95199130a74b2bf90912cb10a84eb6e539025dc489658853e6c6629b21566244b2c429fdf0c14de78bb912161de94f9a4b4a69d5a5890b0ef4a74b6ca53229cec485877a53bb04c299c44a720912cb10a8a101c53bb04bc4896588542554329c7ac5e890b0ef4a8203aa5379f38c485877a53d011929a7197e242c3bd29f26e894d8e69f92412451f095534af4a92161f891aa064aa1b6c4545080dc12451f0955cbe94a970e3f891aa064aa67ca05478a50c849147c254f80c22a32cbce248a3e12a66a88150e983b448d503254b87202a12aa16246a8192a46d2294fe827f412451f095479ba0a91b48989228f84a9e7fb65462b9ad123540c9537cd74a89b895891aa064a9696605422c70d24489658854ce0e22a080ea6242c3bd2a4719d94f3e1830489658854f49de2a1c5296242c3bd2a5a92614fe1c8b21225962151e2944a7c9ba18912cb10a89b89653b97f1d12161de950e294ca74863f890b0ef4a81b63a5378c01d04896588549fcad2a06d8e6244b2c42a3a9ae94f8a8434485877a54602d629e6b5c6242c3bd2a1ac2f94e891d74924,by decide +kernel⟩
theorem r2_119 : Covered 2 w2_119 := .branch w2_119 2 r2_120.cover r2_121.cover
def w2_122 := cut w2_118 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_122 : Block 2 w2_122 :=
  ⟨6,0x44a1ad0c58195c82b166b3e250d6862c2e299959e2cb384a1ad0c5773ebe2b01262e24caf622b7b5869560909704a1ad0c57b91192b277cae24caf622b9ea2015741c7b2449147c2571f2852a95c7c6248a3e12bb2771155e9adf849147c25678b2d2a80b6a6244b2c42afcf8a951ff313049147c256c0b702aa891a6244b2c42b21b4f9534432b241286b431626e914ad816df89435a18b1aec585704f80e1286b4315fea164ad2f9478932bd88af0039e561abbbc1286b43160e16dcadb9a838932bd88af7e9ec5661356c912451f095e9bf5cab8ab8789228f84afcad38560c777e12451f095c13e04ab39d378912cb10ad122cc551e537c12451f095d16288abc9ad38912cb10ad961665567b72c92,by decide +kernel⟩
theorem r2_118 : Covered 2 w2_118 := .branch w2_118 1 r2_119 r2_122.cover
def w2_123 := cut w2_117 0 true
def w2_124 := cut w2_123 1 false
def w2_125 := cut w2_124 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_125 : Block 2 w2_125 :=
  ⟨10,0x44c54884593bbec2c1900fe262a4422c65bfa15f7cac31315221163aa584b000c4bc8977ff84b187b1657b7bf7c4bbffc25852b1c2bb255b625dffe12c393ca95e1a63b904c5488459764072c393ca6262a4422c8464916082bff1315221164986acb0802cdc8977ff84b1ff64e57f99d5c4bbffc258af5972bd3cd4e9098a9108b0f2d3257c8fd4c4c09b78583cfe32bc5f43e098a9108b13209457ea618c4c09b78585cf262bd6d40e4262a4422c1375115e7d0c3131522115fb3e70aeeadbf898a9108affb058578681de44c09b7857ea6192bb10f562604dbc2bd81a595ce0e7f13026de15f03ad4ae92f85c8262a4422c2385295f03ad3131522116037454af2eb4f898a9108b03bcb657a7f83e44c09b78580adbb2bc211662604dbc2bf0d4595d6a0b34912efff096001898ae9d445896ee9d4af872bc57112a7c12efff096082c00aee17b3896ee9d4afc87ac5733a22c84bbffc257ada822b92645625dffe12bc211695beb50344b774ea5770bda2b73a08625bba752ba394915af4f17412efff095f39f28ae8e5238977ff84af4a762571d79ad12ddd3a95e47b3cae13fc7896ee9d4aed139456e03f3d241315221162deea4b015b75898136f0b0f800a57ce7c9c131522116356368b054dc5898136f0b13454e57ee686c84c54884586643d2bf0d456262a4422c16e0295ee16d71315221160f5854af91087c898136f0b054dc657a53b0c4c09b7858017dc2bbdef7e8262a4422c424c896005f6f131522116133248afb0e63898a9108b0b7efe57e8285e44c09b7858491b62be2b4ee2604dbc2c1036615e7143f4912efff09610059caf23d9d896ee9d4b007f9457552cac12efff09617a600af6464f896ee9d4b045ac05775cc4c84bbffc257ee6872bb44e4e25dffe12be2b4f15cfcc6744b774ea57b23282b95e6ae25bba752bc492c95c094cf412efff096035b80af124b18977ff84afc9636575ffe3d12ddd3a95f4642cae9961b896ee9d4af518d057237add24912cbea09612cd40ae797458965f504afb247256e9675c4b2fa8257f99d62b86065722551aa92be8e9b15b03c6b12a8d5495e00074acdabc9a0965f504b110d36578001cc4b2fa825837dbf2b96e20689546aa4b020cbc5705a64c4aa355257bfa1d2b5995ee90965f504af0d31e56d3812c4ae901a57496b22b4ad32e0965f504af4f35456f6558c4ae901a576ac782b5c6be642597d412b99d1195aa61e712cbea095c27f90acfee53a257480d2b7b2ac959ae71712ba40695b3287cac82edda0965f504aeaa59656cca1ec4b2fa82572bcd62b51698e895d2034ae30772568f144c4ae901a56eecd12b329ab6922551aa92b860659595e6731297a7095b39f58ac32b6f82551aa92b96e20959eca331297a7095bc240cac7a90f909546aa4ad71afa562d7f4c4aa3552568f1452b01a486894bd384acf651a55ef302c4a5e9c256515532ae2747e82551aa92b6d8ce9594554b12a8d5495ac66fcac4ecc3a252f4e12b4ee3a157a593f2412cbea095f1ecc4ae30771895d2034af1673056db19cc12cbea095f9b928ae726b7895d2034af5587256fc6edc84b2fa825775cc52b7766862597d412ba658715b150e744ae901a573935c2b4401760965f504af2b07256e6c6bc4ae901a57594672b54f0ee489546aa4ae9d202569dc73c4a5e9c25711b692b3021d609546aa4aedce6256824fbe12a8d5495bf1bb8ac9521d894bd384ad7eef2560ced9c12a8d5495c7365cacd9985894bd384adc078c562f857c924,by decide +kernel⟩
def w2_126 := cut w2_124 2 true
def w2_127 := cut w2_126 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_127 : Block 2 w2_127 :=
  ⟨8,0x44b2fa8257c5ebf2b5571de2597d412ba6fe8959554df12cbea095dc8bb4acf7949c89546aa4ae936b4562c262c4aa355256d0c8c2aeb26a62551aa92b7adb8957f61bf904b2fa82580a66e2b7adb862597d412bcab7615a8523312cbea095edefe0ad8ba33c89546aa4af1f3e4567878ac4aa35525719b162b11e2f62551aa92b9e5d1959243339212cbea095be50d8ac7d581895d2034ad7540255ff514c12cbea095c780d0accaa7f895d2034adbf7e056265afc84b2fa8256a41a12b09c9462597d412b3cadc157a172b44ae901a56655402aea12ae257480d2b1d41d956a373b412cbea095b25a40ac750758965f504ad3de4a560f975d12ba40695a2c0c0abf6f1b895d2034acc0f6455d07a6d244aa3552567bca52adfe186252f4e12b1e6101560004704aa355256a148d2af39776252f4e12b315041569f3ef212a8d54958996c0ab2908f89546aa4abf6f1c5569292d1297a709579cbbcaaa95f3894bd384ab787565529414d04aa3552564c6a92ade1d562551aa92b10e8b15644a7f44a5e9c2560d9f92abe648e252f4e12af17a6155469774904b2fa825741cfc2b45817e257480d2b81f4b95931aa304b2fa825764ab72b57ddee257480d2b9390f959c60b3212cbea095bb70bcacc0f638965f504ad872685635d76d12ba40695abeef8ac43a2b895d2034ad0af7255f71c0d04b2fa8257112a82b42bdc62597d412b73a089596c7e744ae901a56d38132b2398ce257480d2b54c3d1587312b4912a8d5495b17468ac1b3f1894bd384ad0f10455cea1dc12a8d5495ba59d8ac662f3894bd384ad56f7055f47a2c84aa3552567182d2af17a5e2551aa92b2398d156e0b6b44a5e9c2563317a2ad1f296252f4e12b045ab155e430b412a8d5495a56998ac116ab89546aa4acd738c55de372d1297a709595e674ab940d3894bd384ac5afea559f76ed249,by decide +kernel⟩
def w2_128 := cut w2_126 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_128 : Block 2 w2_128 :=
  ⟨9,0x44c5488458bc0c12bd30056262a4422c2307795d43f031315221161a3328aeebe59c8977ff84b082bbc5728d6fc4bbffc257ca69a2b69c6be25dffe12bf6f0395be50d7904c5488458fdb372bf6f036262a4422c454e795e67d731315221162ae094af7a0f7c8977ff84b108dae57722ecc4bbffc2581067c2b8f019e25dffe12c1901015d073ef92131522115fc7654ae742bd898136f0af67fe256fb884c131522116054850aebe76f898136f0afaf48c57210dbc84c54884579d36c2b87a1d6262a4422bb02a595b91573131522115dcaf1cadee9d9c898136f0aebe77056d0a49c4c09b78572218e2b52d2862604dbc2b9a58395ae33ab904c5488457c109c2b9a5836262a4422bc273a15c2827f131522115e5b558ae390f7c898136f0af06d9a56f671bc4c09b7857470ad2b65dd162604dbc2bac94195b799fb9244bbffc25775f2d2b5e63b625bba752b9bda1959f74df04bbffc25799f5d2b71569e25bba752bae0ab95a90683212efff095c84370ad23a418977ff84adc75445666c09c4bbffc256f671c2b3d0d8f225bba752b7156a1594b30712ddd3a95a94208ac4f513896ee9d4ad70002563b341e412efff095d16774ad700018977ff84ae11f7c568d371c4bbffc2571b48b2b500a8f225bba752b83ce4959e56df12ddd3a95b74db0ac9d01da48262a4422c1bbd215e0db3313026de15fe9668ae8b3b98262a4422c2c73715e9ab2713026de16070858aed27679098a9108afc7d8a5759282c4c5488457a88732b976426262a4422bdcfe895d0330b913026de15e9ab28ae36915898136f0aed612056f0d83c4c09b78577cad82b8185bf2098a9108b00bc20577cad7c4c5488457cb3732ba949be262a4422bee1b015d907ab913026de15f23f54ae7e585898136f0af1c2c4571501fc4c09b78579f4312b935e07248977ff84af7a0f857079c8c4b774ea577f8462b64b47e0977ff84afbe562572b97fc4b774ea57a203c2b76e176425dffe12bb49da15b74daf12efff095cb5630ad656ab8977ff84ae7e58656c5184e44b774ea572b9802b4f792625bba752b80bc6159d17f7412efff095e2fa20ae02f178977ff84aec43d656d73e2d12ddd3a95d3a88cad87267896ee9d4ae499165699481d249,by decide +kernel⟩
theorem r2_126 : Covered 2 w2_126 := .branch w2_126 0 r2_127.cover r2_128.cover
theorem r2_124 : Covered 2 w2_124 := .branch w2_124 2 r2_125.cover r2_126
def w2_129 := cut w2_123 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_129 : Block 2 w2_129 :=
  ⟨6,0x44c548845a04d6c2c1309b6262a4422d212a3161b06ff84c5488459614812bfd4b2e25dffe12c7389295df6c1304c5488459a0d792c20aeee25dffe12c9401595f17afb244b2fa8259109542b9580362597d412ca864b15dcfaf784b2fa82586c1c02b80013e2551aa92bf832595a0630704b2fa8258ae7052ba4dace2551aa92c1a10115b32e97241315221169f1310b15ce09898a9108b565a0458ed23ce131522116773590b108dad8977ff84b2cab4c580a66dc131522116855598b187b158977ff84b33e578584b34fc912cbea096635a10af722318965f504b38d08457fa858e12cbea0963b48f4af1f3e389546aa4b0e864a571415dc12cbea0964a124cafa3a6b89546aa4b1615d05757b33c92,by decide +kernel⟩
theorem r2_123 : Covered 2 w2_123 := .branch w2_123 1 r2_124 r2_129.cover
theorem r2_117 : Covered 2 w2_117 := .branch w2_117 0 r2_118 r2_123
def w2_130 := cut w2_116 2 true
def w2_131 := cut w2_130 0 false
def w2_132 := cut w2_131 1 false
def w2_133 := cut w2_132 2 false
def w2_134 := cut w2_133 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_134 : Block 2 w2_134 :=
  ⟨9,0x2248a3e12a980b594ff45a712451f0952b6c0ca747b5b89228f84a9b1d1653d190ee4489658854adb1029bbf436244b2c42a1515314c794a3122596215158c60a699bddc8248a3e12ac121315158c5f12451f09540c698a7fc70b89228f84aa5890a5429d44e4489658855016d529e953fe244b2c42a4097914de966b1225962152ac990a74d8c1c909228f84a8aad88538cc23c48d5032541399529a5114e09228f84a90285653bab07c48d5032543fd8029bc3e264248a3e129fe57594d7f38312451f094ee567ca66575b89228f84a7a0442534a262e448d503253bab08298e8bc6246a81929bb88294bbfb53123540c94e3837ca60f1e5c8248a3e12a1492194e3837b12451f094f9a9a4a6c299789228f84a7f9cf453782eee448d503253e78f729a5e1c6246a81929d263d14c7baf7123540c94eecf60a66c07dc92244b2c429e8c8794c1d30312161de94e3d4b8a5887cf8244b2c429ff1c314cd847312161de94ef18eca5e6e1d90912cb10a6f0f8a52da29dc4896588533490029567426244b2c429a5e1c94b1303f912161de94cd8474a52e09b890b0ef4a5e3b1c5269ab8c485877a53094292940ddbf20912cb10a74b8a85309428c48965885362b2b296e2a16244b2c429bcaee14bce893912161de94d8f158a58d15b890b0ef4a640cf05299856c485877a533747f295884ff248248a3e12a5608314f9e3db123540c951ac320a74b8a78248a3e12a6aec31504d893123540c95254e80a7a4015909228f84a8a91e253bb3d7c49147c25428a1729c76696891aa064a826c4a53795dbc48d503253d170329a66bc6246a81929f3aff94d8d9d79049147c2547ef2429f3aff6248a3e12a29a9594eecfdf448d5032543e2c229d2f4a6246a8192a093c314de6ceb491225962150a7514a6c78ab890b0ef4a7d0cf253218f9c1225962151519f8a720d3d890b0ef4a826c34534e9dec8489658853d200b299ba3f6244b2c429c7e2994c2aaeb122596214e97a54a642e1bc890b0ef4a720d3e52f4fc0c485877a534de47296424b6242c3bd29b21ea94b7d10f90489658853fd31b29b21ea6244b2c429dde5594cdfc8b122596214f45a64a69c5ffc890b0ef4a77805653225bbc485877a537a530297afd66242c3bd29c812f14c31b679249,by decide +kernel⟩
def w2_135 := cut w2_133 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_135 : Block 2 w2_135 :=
  ⟨9,0x2250d6862b193ac15413bdb1286b43156c90a8a958c2589435a18abb7c8c54d871ee44995ec455b1ad32a40b6ee24caf622a98314950a227f12657b11556b3a8a8aad87c8250d6862b40c611556b3a71286b4315812128aa06f3389435a18ac584c6552d7b3e44995ec456024c62a6c745624caf622ac21b4952050ab12657b1156b2754a95820bc909435a18aab546454951f7c49d7ed45519a4f2a29acd609435a18ab09bc854c165dc49d7ed455444622a4004964250d6862a81469951a20f31286b4315359564a87793fa24ebf6a2a60b2f1509aa171275fb51525465ca7f3b13a09435a18aa5ac585495196c4a1ad0c550178d2a34578e893afda8a9d94545453a7ac49d7ed454c0a472a1393fe9224caf622a6c38f9504576712553209525c26ca79e567824caf622a81bcd150f9db3125532095309e1ca7f95d590932bd88a90012653e4963c4995ec45453a7b29dbd826892a9904a87ceda53a24d9c4954c8253fb6d029baa89624aa6412a08fff14e32193904995ec454abadb2a08ffee24caf622a3fcd794f95aa744954c82546a83829e8110624aa6412a1f2e014e8ddbf4904a1ad0c55ae1602a76514e24ebf6a2ab6f14952aeb6b04a1ad0c55d64d52a8b6c5e24ebf6a2acb3ea1535928721286b431555ccc4a98148d89435a18aa572ba5494889d1275fb51545b630a8ff35d893afda8a9d64fa54536a5d04a1ad0c55800122a7593e6250d6862aaa57d152fd663449d7ed455400b52a55429e24ebf6a2a8a535951fa8b74912657b1154b5ed0a8d506f892a9904a9d9bfc5429242c12657b115559e78a92b0db892a9904aa2c85e54548f0c84995ec454d64a22a1f2dfe24caf622a5542a1504859b44954c82549586e29fe73ce24aa6412a34d6e94f42333412657b1153ff870a8d35b98932bd88a9a8d36543db6ed1255320952fe100a85142d892a9904a927f0c53fc95ed249,by decide +kernel⟩
theorem r2_133 : Covered 2 w2_133 := .branch w2_133 0 r2_134.cover r2_135.cover
def w2_136 := cut w2_132 2 true
def w2_137 := cut w2_136 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_137 : Block 2 w2_137 :=
  ⟨9,0x449147c2547f6c4299f040e248a3e129fb26114b88b5f12451f095096fc4a6287f1c8912cb10a7f389252b56cec4896588536f6f3292c96d6244b2c429cfde294a308979049147c254d9d7729cfde26248a3e12a2a0f494d14d5f12451f095205b78a6ea259c8912cb10a8abacc5318ddbc489658853cef30295efbde244b2c429fe8b514bbac539212451f094e6df00a5945b7891aa064a6aff385285d0fc12451f094f2e548a5f8f53891aa064a71101e52b88f7c849147c253402d3294df3fe248a3e1297cb09949b607b12451f094c49580a50e457c891aa064a5f8f54525771cc48d503252b55d8291478fe246a81929674581490b31f9049147c25370edd2967457e248a3e1299581f14a81ed312451f094d0dabca573183c891aa064a65b556528a870c48d503252e7710292e2f2e246a819298007f949d6a07924489658853143f929209d5e242c3bd2968269947f1aab048965885345358293a35c6242c3bd2980d94148c03a72122596214ae23e0a4258358912cb10a4e241451e427cc4896588528a87128ff1e372242c3bd293a35c947375e312161de948b2a90a33e467890b0ef4a48c94051b9724e4122596214ba8be8a48c93f8912cb10a5474b6521807ec489658852bc7cc2918c5772242c3bd29533e3148074e312161de9497e860a3a6ef9890b0ef4a4f162451ed345e49049147c253fa98b2996d556246a81929dbf8894ba8be7049147c254288a029aee0ae246a81929f326b94c6ad33212451f094e825b0a6001fd89228f84a6b717e52d2558c49147c2537367129756c172246a81929aee0b14af1f2f123540c94c61a18a51d53f891aa064a660f5052a764ae412451f094f3cad0a660f4f89228f84a715f9a5303143c49147c253a24da298d852f2246a81929c661214bb559b123540c94d211c0a57fb0f891aa064a6bf9c252d805ee49122596214dd44b4a54cf8b890b0ef4a663fb4526290cc122596214e8f6b8a5aee17890b0ef4a6c263e5293f4ec84896588531ab4d293c588e244b2c4296a8679492b16b122596214bb559ca4c7719c890b0ef4a5aee185234acbc485877a529179529035426242c3bd2954fd49487f50b904896588534a22a2954fd46244b2c42982acf149f1927122596214c745e4a529933c890b0ef4a60e9825266669c485877a52c2355291c5c2e242c3bd296d14f149455579249,by decide +kernel⟩
def w2_138 := cut w2_136 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_138 : Block 2 w2_138 :=
  ⟨9,0x89435a18ab10688544c9d3c4a1ad0c550170c29f8c21e250d6862a979b495087643912657b115410eeca78b84d8932bd88a8f8986536a49dc4995ec454aae7629cdbdff209435a18abbec0054aae75c4a1ad0c555beec2a288bf6250d6862ac3ce3951fd10f912657b11557413ca84b7e18932bd88a9b0e4253cb951c4995ec45504ef729fd4c5724250d6862a53ac294f659731275fb515192d14a72bda18250d6862a6adfb95027caf1275fb51524e1c0a78dd21909435a18a89989853ab82dc4a1ad0c541f4c829bec03e893afda8a813e585367f1ec49d7ed453dc635299ceb8e8250d6862a3de7214f718d31286b431513a9f0a75d695a24ebf6a2a1cb4994e6507f1275fb515030b00a6d6f71a48932bd88a843b2253523b8c4954c8253dec652987289e0932bd88a8a22fe5383a72c4954c82540e72029a01696424caf6229e374894c909f712657b114e02f58a5ebe898932bd88a732840530f22be44954c825383a732970125624aa641299e95d14ac7603125532094d57a10a5967efc824caf6229fb66714d57a0f12657b114ec6018a6501358932bd88a792f1a5340a9be44954c8253b3f9229892afe24aa64129b72f194b917c3125532094e1a374a5fa6ebc9209435a18aa062da5439692c49d7ed454c148829fb666e09435a18aa5ec365467cc4c49d7ed454edfc22a12cdfe4250d6862a54e3095030aff1286b43151f3c0ca7bda01a24ebf6a2a33e6294f25e331275fb5150eb81ca7380b5a09435a18a9ad5ea543ae06c4a1ad0c54aa2912a06eb06893afda8a92a3f053f899cc49d7ed4546883d29e5bc769224caf622a3fa2214ecfe471255320950f4268a6e1db9824caf622a5630994f8cd331255320951aa41ca7412d790932bd88a84b38053868dcc4995ec453e12be29ac819e24caf6229fc4ce94dc45a79125532094f8cd34a686d5d892a9904a73cef45315c89c4954c8253b61c0299709bf20932bd88a8a6b3653b61bfc4995ec45426a8629c47226892a9904a822bb45373670c4954c8253cd7b729a30c1624aa64129f24b214d775d39249,by decide +kernel⟩
theorem r2_136 : Covered 2 w2_136 := .branch w2_136 0 r2_137.cover r2_138.cover
theorem r2_132 : Covered 2 w2_132 := .branch w2_132 2 r2_133 r2_136
def w2_139 := cut w2_131 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_139 : Block 2 w2_139 :=
  ⟨6,0x44a1ad0c56e77512a6a98f6250d6862b9ce74154c548b84a1ad0c5638c502a539c4624caf622adaba715082ee704a1ad0c568d8342a821dd624caf622b05e3c151fdb0f2449147c255e14af29e38d46248a3e12b1b5fa9509a417849147c2553152329ccb0c6244b2c42a562dd94c44a3f049147c255893d629fce246244b2c42a82f1f94dcd0df241286b4315e20bc0ab127ab89435a18afa559255dd0c3e1286b4315b78e8caaba09d8932bd88acbc10c54d9d76c1286b4315cac01cab635a58932bd88ad589d6553016ac912451f095a209a0a90374389228f84adab2f054d8b19e12451f095774310a8abacb8912cb10aab68a053d100ac12451f0958b35a0a95b61f8912cb10ab592e2542a7b1c92,by decide +kernel⟩
theorem r2_131 : Covered 2 w2_131 := .branch w2_131 1 r2_132 r2_139.cover
def w2_140 := cut w2_130 0 true
def w2_141 := cut w2_140 1 false
def w2_142 := cut w2_141 2 false
def w2_143 := cut w2_142 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_143 : Block 2 w2_143 :=
  ⟨9,0x22597d412b98cfa15825d7b12cbea095ace3f8ab631918965f504adb746455dc00ee44aa355256b27082ac3ce362551aa92b19a8a954bd86b12a8d5495970ab4aab5463c82597d412bbed8295970ab312cbea095c0ae7cac0ae338965f504ae51ae0562de17e44aa355257000282aedf22e2551aa92b4202b1561378f12a8d5495aab8f0ab5c2bfc90965f504acb9194559a1b8c4ae901a561c60f2aac968e0965f504ad0a69e55c4c32c4ae901a56456d32ac21dce42597d412b028af155b750312cbea09571023caa82de38965f504abb25e2555730ee44ae901a55c4c332a96687e257480d2ac1b79154015cf12ba40695663224aa2c9a7c82597d412b172a19566322312cbea0957b8510aad96198965f504ac057185581ef1e44ae901a55ee6682aac1676257480d2ad6f05954b003b12ba4069570adf4aa82e59c922551aa92aee007954602471297a709566db18a9ad5e982551aa92b02b8d1550dfbf1297a7095715084aa051a5909546aa4ab0877454eb980c4aa355255582cf2a5f8496894bd384aa86fe054aa290c4a5e9c255175c02a3ec26e82551aa92ad72241545d6ff12a8d549560a094a9d636fa252f4e12ab6f70153595631297a7095508604a954009a482597d412b566f7957b999f12ba406959b5e78ab5c88f82597d412b69c6c1585c21f12ba40695a5227cabae95990965f504acad24e55c2b7cc4b2fa8256171d12acb76262597d412b15a0c156aea2b912ba4069585c220ab05049895d2034abd749c5556a31d04b2fa82567dd382af5d26e2597d412b296611570092744ae901a563eac12ad5ea16257480d2b09c94956010334912a8d54958b7860aadbdbf894bd384abdc2b4552d62bc12a8d54959554e0ab2eb1f894bd384ac2bd405557330c84aa355255d74ad2aa10c062551aa92ad5ea19545893744a5e9c255975902a80bc66252f4e12ab5e7995355c5b412a8d54957fd454aad79e589546aa4aba84ac5540287d1297a70956ff0c4aa572b9894bd384ab2909054ffdb6d249,by decide +kernel⟩
def w2_144 := cut w2_142 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_144 : Block 2 w2_144 :=
  ⟨9,0x44c54884582d9b22b85599e262a4422bd8cff15acd9a3131522115f60b24adb88dfc8977ff84af60052568a7d3c4bbffc25732ff12b19719e25dffe12bad27115972327904c548845876b552bad270e262a4422bfee0c15c10a3b13152211608985cae561dfc8977ff84aff52cc56dba31c4bbffc25780a312b429a7625dffe12bd300595ab37bb92131522115d6cc44ad37801898136f0ae37ac0565ba6bc131522115e093a4ad89a2d898136f0ae86aae56851cdc84c54884570451a2b37e436262a4422b622df9590ed0b131522115b62ddcacb14ffc898136f0ad89a2e562f9b7c4c09b78568496b2b01b9be2604dbc2b4c92415862697904c54884572c00d2b4c923e262a4422b7669b159b56c7131522115c02bf8ad039c3c898136f0add9c7656595cdc4c09b7856ad7252b16c0262604dbc2b60c041590896f9244bbffc256dc4702b0dac1e25bba752b4e41f1576b52704bbffc2570428f2b2299d625bba752b6264595814577212efff095a14738abde7258977ff84ac8939255c2fd1c4bbffc256595ce2aec2baf225bba752b2299d956ba85b12ddd3a95811b54ab04a21896ee9d4ac32c0c5597defe412efff095ab64a8ac32c0b8977ff84acdbb9e55ed705c4bbffc256821cf2b01243f225bba752b3706b95764bc312ddd3a958b84b8ab5a567896ee9d4ac850a055c2365e4904c5488457a872a2b7671d62604dbc2bb4ed215ab64a704c5488457cda002b89fcc62604dbc2bc7b3a15b542b72131522115d4ad38ad8300f898a9108ae289b05696012c4c548845727ac62b54fa5f22604dbc2b89fcc95a0873b13026de15b553d8acad15d898136f0add1bea566ab05e4131522115de1c28add1be9898a9108ae759a056bda91c4c54884574dafb2b688f5f22604dbc2b9d0af95aa77a313026de15bf0c28acfd2c7898136f0ae1e87656923d0e4912efff095cac3c0acdc1ad896ee9d4add8212562e542c12efff095d43f04ad2bd0d896ee9d4ae24bc45656926c84bbffc256d50ae2b21427e25dffe12b4b0eb9585b80712efff095aa77a4ac566f1c896ee9d4ad2bd0e5602b8bc4b774ea5656b752aeb804e25bba752b3554f957ae29b904bbffc256fb8852b3554f625dffe12b5eb07158fd3cf12efff095b42928aca64efc896ee9d4ad798ee562b417c4b774ea567e5d72affea0e25bba752b48e909584f7839249,by decide +kernel⟩
theorem r2_142 : Covered 2 w2_142 := .branch w2_142 0 r2_143.cover r2_144.cover
def w2_145 := cut w2_141 2 true
def w2_146 := cut w2_145 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_146 : Block 2 w2_146 :=
  ⟨9,0x22597d412b46d2b1555ee8712cbea095824b1ca9fab298965f504ac6a9d0552bfb0e44aa3552560b5702a694cfe2551aa92ac2dd8151df79312a8d54956cab74a94eb09c82597d412b70d19156cab7312cbea095981a1caab31958965f504ad14fa85586117e44aa35525660e9b2a979b462551aa92aef4ae95356fdb12a8d5495825d7caa062d9c90965f504ab5f85854e5158c4ae901a556dfa22a513ede0965f504abb902a5513ecdc4ae901a559b2202a68e0c642597d412aaaf09152de42312cbea0954461e4a913d9f8965f504aa5186454a1cc3e44ae901a5513ece2a3a70de257480d2a67a391511c9b712ba4069539ae30a8be7a7c82597d412ac19ea9539ae2f12cbea0954feeaca972ccb8965f504aaacdd254d0bbde44ae901a5541b382a523b86257480d2a7ef30951dc38312ba406954533d0a91d33bc922551aa92a95fd89517eb7f1297a70953a7148a8394c382551aa92aacc659523d7b71297a709545f050a899897909546aa4a9a38325431fa9c4aa3552548ccf02a02141e2551aa92a523b895071d7b91297a709523d7b8a7ddb63894bd384a8c3fb653c0f0dd04aa355254fff342a30fed62551aa92a5ded2950d1f6f12a8d549534be4ca898805c894bd384a97bf86541f4c7c4a5e9c2547997429f8dab6252f4e12a4876095026baf92412cbea095820d70aa8366f895d2034ab8e7ca54fff33c12cbea0958cb8d0aadcd95895d2034abe4a4a552d160c84b2fa8255af8d72a8a679e2597d412ab66fa1539f34312cbea09560c340a9fd34dc895d2034aadcd9654d2f92c4ae901a552b74f2a52f076257480d2aa0eba952f38f7904b2fa8255dad4a2aa0eba62597d412acc7c29545490f12cbea0956ba85caa56d61c895d2034ab3437255006b6c4ae901a5557f6f2a69d176257480d2ab6ea0953a87a79244aa355255861182a5efe16252f4e12aa2578951ef38f04aa355255b18c92a75c49e252f4e12ab848e152a7183212a8d54954b4584a921d8189546aa4a9d3a845463bd8c4aa355255006b72a3d7b2f2252f4e12a75c4a1513a9ef1297a70952fb248a842c55a09546aa4aab25a454bec91c4aa35525516bfa2a48f5762551aa92a96688152a26f391297a7095460248a8f9e05894bd384a9d7302544ffc0d249,by decide +kernel⟩
def w2_147 := cut w2_145 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_147 : Block 2 w2_147 :=
  ⟨9,0x44c54884578fc8b2b2fb50e262a4422b86c4a15816e17131522115ce0418ac65611c8977ff84ae1e40855dbff1c4bbffc2568bc622ac0fb7625dffe12b5b8cd956bf0af904c5488457e0a8d2b5b8cd6262a4422bb0ca51597a78f131522115e28634ad13091c8977ff84aec31a656354e7c4bbffc256e167b2aee40a625dffe12b8559a15820d6f92131522115ad316cabda91b898136f0ace7ac255ab8f2c131522115b7f92cac34e83898136f0ad3eb8655d9248c84c54884565b8d42ae00e96262a4422b0c2f69564b4eb1315221158bb144ab53b39c898136f0ac34e84557e4d8c4c09b7855d6fbc2aa876fe2604dbc2af6cb7955a0a7b904c5488456874552af6cb76262a4422b227459570270b13152211596b280abae36dc898136f0ac8d28c55ac320c4c09b785603ef22abf90e62604dbc2b0d0259565758b9244bbffc25632b092ab4cf0e25bba752af8aa61549dd6b04bbffc2565e9e42acbcf1e25bba752b0ed5515557847212efff095764924aa788c98977ff84ab2ac36550ed05c4bbffc255ac3212a932137225bba752acbcf2153e81db12ddd3a9554e414a998f59896ee9d4aad52c454e4234e412efff095816b64aad52c38977ff84ab857e2553d701c4bbffc255d90922aaa2cef225bba752ae2484954a30c712ddd3a95605610a9f70e1896ee9d4ab2fae25512a68e4904c548845709ff02b234a2e2604dbc2b64ee215816b6304c5488457331782b38d6562604dbc2b79ac9958c4b532131522115ac7db0ac34095898a9108ace0d3055ed57bc4c548845685c772b01a8cf22604dbc2b38d659576424713026de158bf600ab588e9898136f0ac8ad3055c2759e4131522115b6e924ac8ad2f898a9108ad35c885619095c4c5488456afc042b173fbf22604dbc2b4de009581357b13026de1596ae64abb0c2f898136f0acdf90e55ee0b4e4912efff095a26124ab89211896ee9d4ac91ef855833d4c12efff095acd9a4abe0f05896ee9d4ace67e655af8d6c84bbffc256312d52acbeb8625dffe12af7885155ac00312efff09581357cab02c63c896ee9d4abe0f0655566e8c4b774ea55ae1312a94c10e25bba752ae20639550068b904bbffc2565ba6c2ae2063625dffe12b0d2cb9565e0d712efff0958be6e0ab5ac27c896ee9d4ac36b0855830cfc4b774ea55d9c3b2aab378625bba752af79c9955b204f9249,by decide +kernel⟩
theorem r2_145 : Covered 2 w2_145 := .branch w2_145 0 r2_146.cover r2_147.cover
theorem r2_141 : Covered 2 w2_141 := .branch w2_141 2 r2_142 r2_145
def w2_148 := cut w2_140 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_148 : Block 2 w2_148 :=
  ⟨6,0x44c5488458ea2f12b73a2be262a4422c9b40b95cf3c6b84c54884583de092b5c525e25dffe12bdee83158d63a704c54884588c7602b87901e25dffe12c06f5195a36957244b2fa8257ea6942aeff3ce2597d412c1cdbd958e313f84b2fa82573cf1b2ad8d0562551aa92b5da1c154b367304b2fa82578e93b2b05ab7e2551aa92b8738d15620d0f241315221165fc02caf1d275898a9108b38782657dc424e13152211635caccaec31a58977ff84b0b434a56e1a31c131522116478548af600518977ff84b144ec457319f3c912cbea09621481cad1b0678965f504b19971a56de3a2e12cbea095f71094acc1d3589546aa4aebb45055df5ffc12cbea0960984dcad64e0f89546aa4af51d8c5632757c92,by decide +kernel⟩
theorem r2_140 : Covered 2 w2_140 := .branch w2_140 1 r2_141 r2_148.cover
theorem r2_130 : Covered 2 w2_130 := .branch w2_130 0 r2_131 r2_140
theorem r2_116 : Covered 2 w2_116 := .branch w2_116 2 r2_117 r2_130
def w2_149 := cut w2_115 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_149 : Block 2 w2_149 :=
  ⟨7,0x1131522116f35150b1e28d18965f504b5a8ef657eda41c131522117126228b3154718965f504b6ac0f0588ce81c84c548845a855b72c228f36262a4422cef66a15e5c7c344b2fa82598aa392ba024a62597d412c7188c95a442e74131522116c2810cb0736f58965f504b429a365739ce7c91286b4316763024adcdb5989228f84b1b437055dce31c1286b431697ecf8af1847989228f84b2cd158568850cc84a1ad0c588ce822b1c1ed6250d6862bf22251561ec53449147c2578c23d2a96799e248a3e12b71304151ec1c741286b4316472d38adc4c0f89435a18b0f12585636bf4d12451f096086a78abbabd589228f84aef90fc553082ed241315221172df474b23969b898a91080000002599dae7e131522116e01714b1997198965f504b520dea57d2ac8c131522116fa3c68b2a192b8965f504b5fc1e6585c532c91286b4316b60c8cae4758989435a18b68598457afa6be1286b4316676ba0adab2ef89228f84b1502ea55d5740c1286b4316841b48aec9dc389228f84b24013a566a963c92,by decide +kernel⟩
theorem r2_115 : Covered 2 w2_115 := .branch w2_115 1 r2_116 r2_149.cover
def w2_150 := cut w2_114 0 true
def w2_151 := cut w2_150 1 false
def w2_152 := cut w2_151 2 false
def w2_153 := cut w2_152 0 false
def w2_154 := cut w2_153 1 false
def w2_155 := cut w2_154 2 false
def w2_156 := cut w2_155 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_156 : Block 2 w2_156 :=
  ⟨10,0x44d8b3c25a295362c92206626c59e12cdd6d0163477cf1362cf0967624ecb1e35dbc899db0f8b365cee58ab824c4ced87c59438c82c2c736e2676c3e2cb0fa0161e5a63904d8b3c25a612d22cb0f9fe26c59e12cfab6c1644263b1362cf096845a64b25d3f9c899db0f8b3d827a58ea960c4ced87c597f79c2c4c824e2676c3e2cce0ff962deea3921362cf0965a4cbcb176c8d89a778e0b25b120587f146c1362cf09661db5cb1b6bdb89a778e0b298362589f68ac84d8b3c2590770c2c48f30e26c59e12c8b9239628885b84d8b3c258de21e2c4338ee26b1ad22c6013e161a136704d8b3c258edf662c4b5bde26b1ad22c68095161e2a8f244d3bc7058db5ee2c2ac3b6269de382c5110b961287431345205162103b8b057c018269de382c591161616a4171345205162509a8b078d459209b16784b24d3de58b222bc4d8b3c25935e072c60f53709b16784b1fb22e58a6c39c4d635a458dfc3f2c44664e09b16784b219e6c58b695bc4d635a458ef3c12c4c5a9e489a778e0b1f4e6c58761e5c4d3bc7058c1ea72c265cee269de382c68bc5961733db9244ced87c58f1aee2c2149a626503ad2c5ad231601783f04ced87c591098f2c31a0e626503ad2c6a7369609ba872133b61f1627da2cb031eeb899db0f8b0cbe0057ef410c4ced87c58761e62bfffc6f226503ad2c31a0e95f70d7f13281d6960a635caf64e0b89940eb4b073d2057c3561e4133b61f162fb584b073d1f899db0f8b10c25a581075fc4ced87c5895cd92c105c5f226503ad2c4184315ff60af13281d69612829cafa801b89940eb4b0b3e3e57e4710e4904d8b3c259a4c6a2c7d39ae269de382cb4e57962fb58304d8b3c259c140e2c8c521e269de382cc34d7163757af21362cf09654ee74b1a2f1589b16784b23839058c62e7c4d635a458fe7b32c54321e09b16784b2561a258d58e1c4d635a4590d81b2c5becfe489a778e0b2314885895cd8c4d3bc7058e0cdf2c365596269de382c77f52961f135f904d8b3c25970b2d2c77f52626c59e12c9ce2b16392d331358d69164713f0b18e2d9826c59e12ca422d963ce8c31358d69164ab970b1ac35d92269de382c9af9e162d25df134ef1c163fb390b1176cf89a778e0b21af3e589ae6ae49133b61f164ba7f4b10610b89940eb4b1e68a058470a4c133b61f1652f170b143d2989940eb4b22182a586643cc84ced87c58dd5ec2c2cf8f62676c3e2c52a78960c305b133b61f162d25e0b08120dc89940eb4b143d2a581de5ac4ca075a58699fe2bfa536e26503ad2c3c8a4960128ab904ced87c58fb0532c3c8a462676c3e2c61d3a16140977133b61f16349f9cb0bf045c89940eb4b17fcde583d614c4ca075a58885032c0a325e26503ad2c4ba991608fb5b9249,by decide +kernel⟩
def w2_157 := cut w2_155 0 true
def w2_158 := cut w2_157 1 false
def w2_159 := cut w2_158 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_159 : Block 2 w2_159 :=
  ⟨10,0x89dabcdcb51db465a0fb23c4ed5e6e5a588db2cf38316276af372d33491967d631f913a04ec9695271cb3a9c5789d02764b45890a59ac29cd04ed5e6e5aaa00e2d162426276af372d3a2fe9680f6c713b579b96a07da8b423e4dc89d02764b4e02f259f1cedc4e813b25a480182ce4aa9e909dabcdcb4601b659dba35c4eab64a5a12d312cdf205e09dabcdcb47c62c59ea338c4eab64a5a210c32ce673564276af372d001f19671ce9b13b579b967af818b365965a276af372d03ba41673a45b13b579b967cc7a0b374543b09d56c94b3c5e4e5995621c4eab64a59ea3392cce65f70276af372d0adbb1675769b13b579b967e93b0b382f5f89dabcdcb402e2259c8bdee44eab64a59f88c12cdc452e2755b252cee8ac166909ef13aad92967910a8b356eafc9227409d92cfac64166834871395da396760e80b306aeb827409d92d01ed9166be3731395da39679a78cb32451b909d02764b38b3585977ecdc4e813b259cce6b2cbfb0d709caed1cb35f1ba595a6b8c13a04ec9676d530b3365c789d02764b38e1065986c85d1395da3966f8460b2d2b9d9209dabcdcb4983be59f88c0c4eab64a5a2f0e12cedaa5e09dabcdcb4b3a725a06ad1c4eab64a5a3cd8f2cf4c5a64276af372d0e621167910a713b579b96822168b39fe5da276af372d11e18967ad87713b579b9683e314b3ae33fb09d56c94b3ff47059b2b54c4eab64a5a06ad22cdcf39f0276af372d18cbd167c9cd313b579b9685a14cb3bc66789dabcdcb43ae0a59e53e9e44eab64a5a149702ceaa7362755b252cfcbb7167042cf13aad9296801b30b39042bc9227409d92d08f93966f845f1395da3967d32b8b341847827409d92d0fe94967317631395da39680b014b35e47b909d02764b3c4ee059956bbc4e813b259e98b52cce543f09caed1cb398bb25978160c13a04ec967de2a4b3703b189d02764b3c6ba859a3d73d1395da396769c90b30d2e992489c5bd90b4345ea5999e33c4e2dec859f1cee2cb88e9689bb7e00b3bf2565935e06c138b7b2168d7fccb31d3ed89bb7e00b3f76f25953b9cc84e2dec859badb82ca41ebe2716f642ce4aaa1655ceaf84e2dec8599228e2c9e6efe27026242cba5be9647d11704e2dec859a0c242ca5f2a627026242cc1b37964b986b244ddbf00597ffa62c8679ae26edf802cc74fb9647071f84ddbf0059573ac2c80cf4626d9b6d2c9cd8d9638fb2b04ddbf005965ffa2c8868fe26d9b6d2ca4463163ccd8724138b7b21675e5d8b2cbff389c5bd90b3cb44659748c8e138b7b2166bc8f8b2b568989c09890b323bc6593d468c138b7b2166f5380b2d296789c09890b3403b8594bf33c91376fc016674328b2561a189bb7e00b3568465939c55e1376fc0165d2324b23f99789b66db4b2ae5de590246dc1376fc01660b86cb25d1e789b66db4b2cb33459111f2c924,by decide +kernel⟩
def w2_160 := cut w2_158 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_160 : Block 2 w2_160 :=
  ⟨10,0x113b579b96957e24b3a7cd589dabcdcb43ca0459aabacc4ed5e6e5a2d3362cdd1147227409d92d0d87a96661a0f13a04ec9678cb8cb2de5d389d02764b3e47a4597ec2ae413b579b969cb608b3e47a389dabcdcb477bd259c9517c4ed5e6e5a4a51e2cec23ff227409d92d1c228966dc5a713a04ec9683ec90b31c3b7a4276af372cfaa8f1667cbf713aad929675f010b302ea78276af372d022a7166ba86f13aad929679b650b321fa9909dabcdcb38926a598a86fc4ed5e6e59aff5f2cbaebd689dabcdcb39874259924f1c4ed5e6e59b7a4b2cbed3eec2755b252cd377f9656058313aad92966ba870b2bfe2dc09dabcdcb3b6ba0599a08ec4ed5e6e59bf4532cc2b4e6276af372ce36bd1663475b913aad92966f76acb2f8c2389d56c94b3436925967be7c4eab64a59a95202cb7be9f2489d02764b3744525963ae5c4e5768e599c78c2ca2ed9609d02764b392a3059734c9c4e5768e59abbdb2caac7de427409d92cc4a03964e920b13a04ec96643f54b2845d7c272bb472cb5c2596471b7f1395da3965cd328b248bf7c09d02764b34098c595eacfc4e813b2598bc042ca5037689caed1cb30563a592c432c904ed5e6e5a131fb2cdeed562755b252cfadce9668131704ed5e6e5a21b282ce66d962755b252d02312966bd8af213b579b9678b654b352a3f89dabcdcb39cb7c5994c2dd13b579b967a91e4b361c2789dabcdcb3aba42599c5a2d84eab64a59c56202cbb96de2755b252ce66d9965fb407813b579b967e3e7cb370c4b89dabcdcb3ba74659a3e33c4ed5e6e59e49442cd5af1f22755b252cedd1b1666b9ab13aad92966ff55cb30cc8789d56c94b38e74e598dea3e4913a04ec96761200b30563989caed1cb37594259650b1c13a04ec9679c18cb323bc789caed1cb3933c059744d8c84e813b259a7dea2cacc63627409d92cd7b1616584e7784e5768e5991de42c9def7609d02764b37c818597d5ecc4e813b259a9d4a2cb46c8689caed1cb341a44594b41ac9244e2dec859dff612cae5c862716f642cdb8b5164cdc5f44ddbf0059a4ac92c7bc1be09c5bd90b3fb04c597bbfbc4e2dec859d4e2c2ca95ca689bb7e00b3851f85917246c84e2dec8597ec2b2c8507f62716f642cc70ee16467c4f84e2dec859558fc2c7f43ae27026242c9be349638251f04e2dec859650b22c87397e27026242ca3ac1163c25a7244ddbf0059433212c6709d626edf802ca95ca9637887784ddbf005919f142c614aa626d9b6d2c7e07d9629227304ddbf0059299912c6956fe26d9b6d2c85e6e962d2e4324138b7b216675000b25332189c5bd90b35853a593907be138b7b2165d1364b23c4a389c09890b2ad61659005f1c138b7b21660d5d8b25b3bf89c09890b2cba0e590fee3c91376fc0165881e8b1dbecb89bb7e00b2e23a658fd916e1376fc0164e41f0b1c519b89b66db4b236a5658c4ae6c1376fc016520f60b1e464989b66db4b2553d058d46a2c924,by decide +kernel⟩
theorem r2_158 : Covered 2 w2_158 := .branch w2_158 2 r2_159.cover r2_160.cover
def w2_161 := cut w2_157 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_161 : Block 2 w2_161 :=
  ⟨6,0x113b579b96be0414b426f5389dabcdcb627eb65a31680e13b579b96a9cdc0b3f9f1d89d02764b4d8cec59c1881c13b579b96b0e648b4361e989d02764b5123dc59dff60c9138b7b216a7c0acb3387c389c5bd90b462d025985e6bc4ddbf0059f638e2ca50a7609c5bd90b49ceaa59a4ac8c4ddbf005a139c32cb4997648276af372d9780116939d5313b579b96d24c74b4d548fc276af372d6f8f8968e114313a04ec96a93e54b3fb04b8276af372d7ce581695271b13a04ec96affe30b4345e9922716f642d6ac63167624eb138b7b2169aa920b3851f789bb7e00b46041059876d6c138b7b216a17df8b3bf25589bb7e00b49790259a4c69c92,by decide +kernel⟩
theorem r2_157 : Covered 2 w2_157 := .branch w2_157 1 r2_158 r2_161.cover
theorem r2_155 : Covered 2 w2_155 := .branch w2_155 0 r2_156.cover r2_157
def w2_162 := cut w2_154 2 true
def w2_163 := cut w2_162 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_163 : Block 2 w2_163 :=
  ⟨10,0x226c59e12cd78f996277e7b1362cf0964ec1a8b092f3b89b16784b2b8ada586cf78e44ced87c5935f6f2c1130b62676c3e2c6076e15f367ff133b61f1638bcf8afe3b29c826c59e12cf6ffb1638bcf71362cf0965f2f78b11f0c189b16784b3387c458b127ce44ced87c59763942c34664e2676c3e2c820761605484f133b61f16491034b06ef47c909b16784b1ce9c858324f3c4d3bc7058aa3bd2bfa469609b16784b2124a05855f99c4d3bc7058cc6e32c0c4ad6426c59e12c40d189601f02b1362cf09624cad8b033ad5c26c59e12c2ba3a95fefd671358d69160e2554afba2e1826c59e12c3478f160385ab1358d69161295d4afde9fd92269de382c2221495f27b7f134ef1c16157e68afb866fc269de382c0ceb595ef8aef134520515fec2dcaf3e6758269de382c15d8215f41f1b134520516033f20af633879209b16784b148f02582bb03c4d8b3c258b58962c1ea6d709b16784b0f4c16581ffb2c4d635a4585bdd72c00a60609b16784b11727c5831a39c4d635a4586d27d2c0985fe489a778e0b0f168857ee3c2c4d3bc70583d4db2bf14826268a40a2c0f58b95f0f1f304d3bc70584eaf52bfa33d6268a40a2c1815295f56db3249133b61f161b3de4af6d30989940eb4b05f02e5778709c133b61f1623e184afb5feb89940eb4b0a4d8e579d36bc84ced87c581895b2bc5f42e2676c3e2bee19c15d84743133b61f15fb8f0caee76b1c89940eb4afb5fec574dafac4ca075a579e5d82b91699626503ad2bd84ad15cd66f3904ced87c583bad62bd84ace2676c3e2c0004495e1842f133b61f16046634af305e5c89940eb4affce925772bc6c4ca075a57c29122ba4136e26503ad2bea28195d69d379241362cf0964a8444b0f168789a778e0b1db69c583bad5c1362cf09652853cb13503589a778e0b21c24c585dd6cc84d8b3c258c65fc2c2757a626c59e12c6b7da9617f55f84d8b3c2589c8be2c21880e26b1ad22c3f1b7160923f304d8b3c258ad4902c2a208e26b1ad22c47857160d7603244d3bc70589a81b2c08cc66269de382c2feac160180bf1345205161059e8afced318269de382c386039605d89b134520516149a68aff1c0b9209b16784b1ceb905870c06c4d8b3c258f78382c40b84709b16784b17b970586536cc4d635a4589fa432c23726e09b16784b19c2765875f1ac4d635a458b00302c2bdb4e489a778e0b176c8e5834065c4d3bc7058817092c14432e268a40a2c31985160286df04d3bc705891e622c1cb796268a40a2c39de79606c6d3249133b61f162c49f4affce9189940eb4b0e8d3457c109bc133b61f163477d0b041f4b89940eb4b12af6e57e3ec4c84ced87c585dd6d2bea28162676c3e2c1176a95ea843b133b61f160d0198af776d1c89940eb4b041f4c5796d55c4ca075a57e5d342bb642f626503ad2bfb8d515df96a3904ced87c587f1472bfb8d4e2676c3e2c2272295f3480b133b61f161561dcafbc9c7c89940eb4b08526a57b9fd0c4ca075a58082692bc7f97626503ad2c0c7bb15e853db9249,by decide +kernel⟩
def w2_164 := cut w2_162 0 true
def w2_165 := cut w2_164 1 false
def w2_166 := cut w2_165 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_166 : Block 2 w2_166 :=
  ⟨10,0x113b579b96866610b32919789dabcdcb3c1196596ade4c4ed5e6e59f05322cbd9607227409d92ceeffd965616db13a04ec96692e68b25d3cb89d02764b369596593f196e413b579b968e0e58b36959589dabcdcb3ffc0a598b3fdc4ed5e6e5a0f3492ccd8d07227409d92cfe7c7965e355313a04ec96711990b29eb4989d02764b3a7cd6595f614e484ed5e6e59b70d72caf953e2755b252ccc9171650456f04ed5e6e59c6f452cb7c1462755b252cd490196546123213b579b966156b4b29480389dabcdcb2e0f8c59354f4d13b579b96635d10b2a4f7789dabcdcb2f13c0593d932d84eab64a59675dd2c8b999e2755b252cb7c149647e09f813b579b96675ef0b2b551589dabcdcb3016265945c86c4ed5e6e5988b5e2ca6f78722755b252cbfd04964f29c313aad929658b1ccb24f86389d56c94b2d5ae4592ff52e4913a04ec965ecb04b245e9389caed1cb2ba51e5904c6fc13a04ec9662cff8b266f4589caed1cb2daa685915635c84e813b259495472c7c855627409d92ca8c249640595784e5768e592b3eb2c6d6ac6272bb472c99bd19638ceef813a04ec96586e4cb23d32189d02764b299d865909b16d1395da39650f158b200fd189caed1cb25de9a58eb933d2413b579b9675a878b2ff41189d56c94b371c825961b92c13b579b96798590b31f09d89d56c94b390dd45971b3fc84ed5e6e59a569f2cb56b8e276af372cc8561965581cf44ed5e6e59ad49c2cb96c56276af372ccc4a09657843f613aad929661e680b27031589d56c94b31f09e59402dae04ed5e6e59bcde62cbd65e6276af372cd036d1659830f13b579b966a0e38b2dbf23c89d56c94b33e5fc595cf75c4eab64a5982b092ca41a1e2755b252cc543816540b179244e813b2599b1a12ca1e2ae272bb472cbea1e9649714f04e813b259aabad2ca9eb5e272bb472cc67d7164d7b47213a04ec965a6f74b2343b589d02764b2e368059223e0e1395da39652f554b1f82c989caed1cb2a7ad8590441fe04e813b259817542c9f8b3e27409d92cb6647164a93f744e5768e5963ae62c9094ae272bb472ca77f4164317c749244e2dec859a23662c8dfc4e2716f642cbc6aa963c8b2b44ddbf0059663c22c5ac4ae09c5bd90b383104593ccccc4e2dec859986842c89a1b689bb7e00b30bcd858d6fb4c84e2dec8593f1972c64232e2716f642ca7ad29636441b84e2dec859156362c5e49ee27026242c7ba009627916f04e2dec85925c542c66b43e27026242c83dc5962bcc5b244ddbf005902d552c45c9ee26edf802c89a1b962722f784ddbf0058d91072c3ff58e26d9b6d2c5d6a3161860fb04ddbf0058e99fd2c4876e626d9b6d2c65bd5161ca76f24138b7b21657d854b1d33f989c5bd90b2de5d458f9f4ee138b7b2164d7b48b1bc04d89c09890b22fee458bfe22c138b7b2165176ccb1dcc3d89c09890b24ff7658d0587c91376fc01648dddcb15a91f89bb7e00b266e3058bdcb7e1376fc0163e7d3cb1436b189b66db4b1b7ccc58837c6c1376fc0164283fcb16485389b66db4b1d82fe5894205c924,by decide +kernel⟩
def w2_167 := cut w2_165 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_167 : Block 2 w2_167 :=
  ⟨10,0x44ed5e6e59d9a722ca8c8e6276af372ccf9881649d77713b579b966bf7ccb2712cdc89d02764b33ab6a5914a97c4e813b25962a8b2c7532fe27409d92cb9c25163ef33b904ed5e6e59fa1302cb9c24e276af372ce0298965264f313b579b96742330b2b4acbc89d02764b37c4285936f84c4e813b2598425e2c867c3627409d92cca46616477a339213b579b965d4b78b23700789d56c94b2add0c58fd0f6c13b579b96617f54b25986989d56c94b2cf9d8590e69bc84ed5e6e594281e2c832986276af372c96b08163c47cf44ed5e6e594b1072c87823e276af372c9afbf963e7647613aad9296490a50b1a54d189d56c94b25986a58db6c1e04ed5e6e595c0132c8bd37e276af372c9f4009640a10313b579b9651be5cb216405c89d56c94b27b96658f9498c4eab64a59203ab2c72115e2755b252c945fd163b329f9244e813b259389672c6f48f6272bb472c8d1bf963001f304e813b2594993d2c7801c6272bb472c95a631634642f213a04ec96417100b16842589d02764b21cd3858bcf27e1395da39639d48cb12b1e389caed1cb1e0072589e6c1e04e813b2591f88b2c6d6fb627409d92c853ca96316d2f44e5768e590139a2c5e345e272bb472c761339629ce874904ed5e6e59969232c9ee5962755b252cbc3d39647e22b04ed5e6e59a6ecd2ca74c0e2755b252cc475d964c1b27213b579b965918e4b2517f389dabcdcb29ec845913ad7d13b579b965b2dd0b2626b989dabcdcb2af802591c2c0d84eab64a59463902c7ab1ae2755b252ca74c1163f7b5f813b579b965f4cb4b2733a789dabcdcb2c01ae59249bcc4ed5e6e59684c32c967e7722755b252caf9541646db7b13aad9296507d80b20cd1789d56c94b294804590ed55e4913a04ec96569598b20273389caed1cb2784ba58e2ddfc13a04ec965ab794b22469189caed1cb29989258f3f00c84e813b259280202c6b864e27409d92c983651637e89384e5768e5909be82c5c54a6272bb472c891a4963052a7813a04ec96504570b1fa64589d02764b2584f858e8292d1395da39648bd28b1bdd3989caed1cb21c05e58c9dd0d249138b7b21658377cb1af1db89c5bd90b26df0a58ad3b9d1376fc016490bbcb13484189bb7e00b1f4744586fdebd04e2dec85981fe72c7d1d0e2716f642cac2db96340ab744ddbf005945aa52c5ea50e26edf802c8dfc51624cad7484e2dec858fbccf2c4166be2716f642c867c39625214f84e2dec858d190c2c3b781e27026242c5988a1616112b04e2dec858e2de02c44595e27026242c623ae961a87b3244ddbf0058bed122c22b03e26edf802c681571615d1d384ddbf0058948542c1cc63626d9b6d2c3af651606b1db04ddbf0058a60112c25bf0e26d9b6d2c43bfe160b343324138b7b216477a34b14c02189c5bd90b25d3cc58b7415e138b7b2163cfc04b13472989c09890b1ab3de587bbcbc138b7b2164131c0b15708789c09890b1cd19c588d1efc91376fc016385258b0d1e3b89bb7e00b1e4596587a60ae1376fc0162dd058b0ba67189b66db4b131ae8583e9dbc1376fc016321198b0dd5a589b66db4b153e6c58502ebc924,by decide +kernel⟩
theorem r2_165 : Covered 2 w2_165 := .branch w2_165 2 r2_166.cover r2_167.cover
def w2_168 := cut w2_164 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_168 : Block 2 w2_168 :=
  ⟨6,0x89dabcdcb4ff8505992d4ec4ed5e6e5a9f2942cda2d1709dabcdcb459d1a597bab6c4e813b259f0ba12c9f694609dabcdcb499a38599d5b4c4e813b25a10fc32cb06ef6489c5bd90b40eda85918caec4e2dec85a278522c9d834f09c5bd90b368b465901c77c4ddbf005977c902c62453e09c5bd90b3a9ec059242eec4ddbf005998bed2c73a71e48276af372d5ed6296753d7f13b579b96b6d37cb3e9555c276af372d35eac966f884f13a04ec968c1614b303fcd8276af372d44fb496777feb13a04ec9693b424b3446cb922716f642d32831165715b3138b7b2167d2aacb28b54989bb7e00b371990590924fc138b7b21684dea8b2cc78389bb7e00b3afe8e592a110c92,by decide +kernel⟩
theorem r2_164 : Covered 2 w2_164 := .branch w2_164 1 r2_165 r2_168.cover
theorem r2_162 : Covered 2 w2_162 := .branch w2_162 0 r2_163.cover r2_164
theorem r2_154 : Covered 2 w2_154 := .branch w2_154 2 r2_155 r2_162
def w2_169 := cut w2_153 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_169 : Block 2 w2_169 :=
  ⟨6,0x44ed5e6e5be48152d09850e276af372e0e5989694dcfb84ed5e6e5b42a312cf336ae2716f642d65b57165b280b04ed5e6e5b7ccb92d13c28e2716f642d83748166bc7cb244d8b3c25af62472c8f0a8e26c59e12d987b61658520384d8b3c25a5373f2c7906ce2676c3e2ced5ee161dad5304d8b3c25a904a52c9afb762676c3e2d0c77a162f03032413b579b97145f20b52094989dabcdcb905dc65ac99f6e13b579b96ece068b4ca0c389c5bd90b67ddaa59edff5c13b579b96f9b588b53e05589c5bd90b6e71205a29535c91362cf096da1498b341af189b16784b73890e59dcd63e1362cf096b267dcb2ec727899db0f8b4a72fa58fdb36c1362cf096bfe130b365ced899db0f8b515928593bbebc92,by decide +kernel⟩
theorem r2_153 : Covered 2 w2_153 := .branch w2_153 1 r2_154 r2_169.cover
def w2_170 := cut w2_152 0 true
def w2_171 := cut w2_170 1 false
def w2_172 := cut w2_171 2 false
def w2_173 := cut w2_172 0 false
def w2_174 := cut w2_173 1 false
def w2_175 := cut w2_174 2 false
def w2_176 := cut w2_175 0 false
def w2_177 := cut w2_176 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_177 : Block 2 w2_177 :=
  ⟨10,0x44f590985aa48012d285a8627abc752d43bab9691f6f313d5e3a969ccd4cb467057a09eb2130b5649ca5a5eeecc4f578ea5a955902d2b0dbe27abc752d4094216907483484f590985a74f462d1e2c7627ac84c2d305191689fd9f44f590985a7bffa2d21c24627ac84c2d33db1168bca7b613d5e3a9695f638b45b7f589e83718b4928d45a1f236c13d5e3a968ffc1cb432b7589eaf1d4b4870925a1cf9de13d06e3168d3c2cb4157bb889eaf1d4b4bddda5a34f0ac4f41b8c5a5061f2d132cee09eaf1d4b4954485a2ac35c4f578ea5a4079a2d104a4689e83718b47827a5a11fc1c604f590985a89ecb2d25511e27ac84c2d375da168d93db13d6426169d6ca8b47ace3c89eaf1d4b4cbee05a3c13cc4f41b8c5a576f72d16c12e09eaf1d4b4d9e2c5a43291c4f41b8c5a5e6f32d1a4e86427abc752d28d91968c7a9713d5e3a9691e358b44f7eda27a0dc62d2194916864b1b04f578ea5a58b442d1c81c627abc752d2749b168bb71f44f41b8c5a4a3092d1027764922795fd22d352f69685911713c030b96934f10b3f1f3d82795fd22d3c2bd96892a5313c030b9696d2a0b40ee8f909e57f48b47562c5a01e1dc4f2bfa45a2659e2cfe0e7e278b2992d0be00167b5e47113cafe916907484b41246589e57f48b45b04c5a0360ac4f165325a1eedf2cfa611e309e0185cb43afba59e4943c4f00c2e5a092332cef69162775a4c2cfd41a16740a0f113c030b96892a54b3d7c0b89e0185cb420ad059e620bc4eeb4985a01bc02cebbe1e302795fd22d247279684159f13cafe91693fa80b42ef7dc2795fd22d1a4e89682a59b13c594c96898380b3f7fab82795fd22d1dd4f16846f9313c594c968b480cb4065539227806172d196b5967cc79f13c030b9685defcb3dac2b89dd6930b411cda59dec24c13c030b9687a4e0b3e927f89dd6930b42007a59e5fa5c92413d642616aff97cb4d9e2b89eaf1d4b5460ba5a6423ec4f578ea5a8ee462d27f4fe827ac84c2d66a39169eaf3b13d5e3a96ac1f00b4e3eab89eaf1d4b538d3e5a5dcadd213d642616a433acb4b168789eb2130b4f938a5a4470ed13d642616a5e8c0b4bf51389eb2130b506f0a5a4b6d0d84f578ea5a73de02d25184627a0dc62d32b09968eea7704f578ea5a5c3032d1af5de27abc752d2fd45168e5b8b84f41b8c5a512a42d13b1be227abc752d3d5e796944a8f13d06e3169b1158b48551d827abc752d3347a1691c31f13d5e3a96971d84b479da5a27a0dc62d2c0b1968b9a931813d642616a948acb4cd1e789eb2130b5148d45a525b5c4f590985a910742d2c9dff227abc752d40c711696058b13d06e3169cc6fcb493345827abc752d4428e1697bd1b13d06e3169e7934b4a0fb7909eaf1d4b4dad045a4dfc3c4f578ea5a6352d2d21f06e89e83718b4bde8e5a35634c13d5e3a969d0cd8b4a9bcb89eaf1d4b4d443c5a4ac6cd13d06e316997140b4789d392489e57f48b50c3385a32d6ac4f00c2e5a6921c2d0adbae09e57f48b5274a25a40ccec4f00c2e5a76c242d11e18642795fd22d2b70a9687a4df13cafe91690aa3cb431b0789e2ca64b4684945a0a49fc44f2bfa45a5dcae2d12ce9e2795fd22d24cd19687f91b13c594c968ec6ccb422b718c27806172d1cec596805c4313c030b96896750b3f771789dd6930b42e25e59ed247c44f00c2e5a40ccf2d0442ce27806172d164ca1680b3ef13bad2616878510b3e881b8c09e57f48b4c94d85a2c993c4f2bfa45a6b74f2d19c3b709e57f48b4a0fb85a26e2cc4f165325a420422d0c2fa609e57f48b4aea745a2dd36c4f165325a48df42d0faa9e489e0185cb49d1865a0f8c4c4f00c2e5a338772d04ec662775a4c2d1283e967ed3d304f00c2e5a3a67f2d086a0e2775a4c2d15f6d168093ff2492,by decide +kernel⟩
def w2_178 := cut w2_176 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_178 : Block 2 w2_178 :=
  ⟨5,0x44f590985b02c752d4260be27ac84c2d6673d16970bab13d642616b6a5c8b4d4bd9c89e57f48b591d0e5a4a51dc4f2bfa45a92d282d10d93e2795fd22d50563968c036b904f590985b1d4632d50563627ac84c2d74081969e15eb13d642616bd54bcb50c337c89e57f48b5c77625a66922c4f2bfa45aae4fb2d1f18ae2795fd22d5dde31693077b92,by decide +kernel⟩
theorem r2_176 : Covered 2 w2_176 := .branch w2_176 1 r2_177.cover r2_178.cover
def w2_179 := cut w2_175 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_179 : Block 2 w2_179 :=
  ⟨7,0x113d642616dd7dc8b52cf5789eb2130b71f9ee5ab24e4e13d642616c96b28b4feafb89eb2130b5d82a85a6ddb4c4f590985ab5fd12d3121be27ac84c2d4c823169148c304f590985ac3bf92d38389e27ac84c2d536e11694d9972413d642616cfff50b536a2789eb2130b60d73a5a89ecac4f590985ad14b62d3f33e627ac84c2d5a3e996985c9b04f590985adea0e2d4613be27ac84c2d60f3d969bd1db249,by decide +kernel⟩
theorem r2_175 : Covered 2 w2_175 := .branch w2_175 0 r2_176 r2_179.cover
def w2_180 := cut w2_174 2 true
def w2_181 := cut w2_180 0 false
def w2_182 := cut w2_181 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_182 : Block 2 w2_182 :=
  ⟨10,0x44f590985a6b1e82d0ad00e27abc752d26dec96832baf13d5e3a968e4facb3f02cda09eb2130b4f39485a24b99c4f578ea5a5c7f12d0de72627abc752d240801681d17b484f590985a3aa662d00826627ac84c2d130b3167b18cb44f590985a422122d04504e27ac84c2d16cc8167d01bb613d5e3a96874cfcb3e47f989e83718b41cec459e377bc13d5e3a96813520b3bb38f89eaf1d4b41141459e172ee13d06e3167e7848b39da57889eaf1d4b44973459f9e11c4f41b8c5a160152cf58f4e09eaf1d4b4205c859ef943c4f578ea5a05e622cf2a2e689e83718b402e8859d6819c604f590985a50ec62d08171e27ac84c2d1a86c967ee71f13d6426168f1d00b40647fc89eaf1d4b4586265a01743c4f41b8c5a1d7e62cf95b9e09eaf1d4b4673585a08f93c4f41b8c5a24ed62cfd20de427abc752d0bd6e167dcad313d5e3a96835a68b3d9c1da27a0dc62d047ca1677888f04f578ea5a1f1f32cff5a2627abc752d0a6f8167d1b7744f41b8c5a107032cf2da564922795fd22d182839676a01f13c030b9684b5d0b379bcb82795fd22d1f93e167a718713c030b96887118b398741909e57f48b3ff6aa59c5de7c4f2bfa459eb1ea2ce002f6278b2992cee2c8966c4d83113cafe91681d17cb39b20b89e57f48b3e56e859c7ba4c4f1653259e3f732cdc77fe309e0185cb3c454e59a838dc4f00c2e59cd9062cd131862775a4c2cdf6259664e343113c030b967a7188b35febd89e0185cb3aa68259aa228c4eeb49859c66de2ccda90e302795fd22d0764416754d0313cafe916858f40b3b9931c2795fd22cfd20e1673d81f13c594c967ae1ccb38137582795fd22d00df11675be1b13c594c967cc244b3907259227806172cfc698966de92b13c030b96773264b363a7989dd6930b39c11e59a308dc13c030b9679143cb372edb89dd6930b3ab2ba59aab16c92413d642616a20f94b46735789eaf1d4b4d61185a2ab57c4f578ea5a56a962d0b1e7e827ac84c2d4b3d6169090f313d5e3a969e56b0b472c9189eaf1d4b4ca1605a24fbcd213d642616960f40b43e3e589eb2130b4879925a0a9d4d13d64261697dfecb44d05389eb2130b4962e25a12089d84f578ea5a3af642d08381627a0dc62d1627316806f8704f578ea5a22d2a2cfdf65627abc752d13415167fe9b784f41b8c5a17d912cf69c7e227abc752d2121e9685f64313d06e3168ce854b41258f827abc752d16ec0168366ff13d5e3a9688e7ecb406bafa27a0dc62d0f99f967d2bd31813d6426169b76d4b45baff89eb2130b4a4a745a1965dc4f590985a598252d105a97227abc752d24c1b1687ccfb13d06e3168eb994b421199827abc752d285a89689a02f13d06e31690875cb42fbe3909eaf1d4b46a3ee5a14facc4f578ea5a2aeb12d05601689e83718b44d01859fc177c13d5e3a968f163cb43897389eaf1d4b46450e5a1214ed13d06e3168b6fecb406e3592489e57f48b49b8e459f8d30c4f00c2e5a307972cedae7e09e57f48b4b85d65a07a7bc4f00c2e5a3ef6a2cf523c642795fd22d0ed1b9679143b13cafe916824b20b3bd04989e2ca64b3f4f9e59cfc88c44f2bfa45a24fbd2cf5e51e2795fd22d0846696797f8313c594c968078acb3ae9398c27806172d002239671b5e713c030b967af290b38217589dd6930b3ba29459b24bdc44f00c2e5a07a7c2ce72dee27806172cf99ac1672249f13bad2616792154b373b038c09e57f48b4588c859f3357c4f2bfa45a3382c2cfd495709e57f48b42fbe459ed6bbc4f165325a093a72cef5e7609e57f48b43e46e59f4cb5c4f165325a108432cf310fe489e0185cb42c88c59d5d20c4f00c2e59fa92b2ce8058e2775a4c2cf5f3f9670558f04f00c2e5a01e1e2cebbad62775a4c2cf99e49672318f2492,by decide +kernel⟩
def w2_183 := cut w2_181 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_183 : Block 2 w2_183 :=
  ⟨6,0x227ac84c2d659d69692946b13d642616a500a8b44281989eb2130b5451e05a30506e44f2bfa45a90b1b2d079a462795fd22d2ca0c9680ec6713c030b968ef3bcb3cc2c782795fd22d33fca967d5477904f590985ae76ee2d33fca627ac84c2d5871e968fc9ef13d642616afc050b49b8e3c89e57f48b55a76a5a2d335c4f2bfa45a767932d022a6e2795fd22d4260c1684c7eb92,by decide +kernel⟩
theorem r2_181 : Covered 2 w2_181 := .branch w2_181 1 r2_182.cover r2_183.cover
def w2_184 := cut w2_180 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_184 : Block 2 w2_184 :=
  ⟨7,0x89eb2130b67f7a25a9703bc4f590985b0593e2d2e1d4e09eb2130b6b68e05a79ca3e13d642616bb9f94b48995b89eb2130b56878c5a331d8c4f590985a7ccb82d13af9e27ac84c2d2fbe3168279d704f590985a8b6b32d1b363627ac84c2d3718e968642a72413d642616c2a0c0b4c502389eb2130b5a12dc5a50ec5c4f590985a99d332d22a0ae27ac84c2d3e57c1689fd5b04f590985aa803b2d29ef2627ac84c2d457ac968daa0b249,by decide +kernel⟩
theorem r2_180 : Covered 2 w2_180 := .branch w2_180 0 r2_181 r2_184.cover
theorem r2_174 : Covered 2 w2_174 := .branch w2_174 2 r2_175 r2_180
def w2_185 := cut w2_173 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_185 : Block 2 w2_185 :=
  ⟨6,0x44f590985bfba772d7fd92627ac84c2dd5d4416ab8a3744f590985b6cef52d44fb4627ac84c2dc416396a9cdbf84f590985b1c4722d39a4a62795fd22d70eb7168e0e5704f590985b37ff62d4858d62795fd22d7ef1f96957e232413d6426170b93f8b66ffeb89eb2130b7be80a5ae76edd13d642616e8a424b58732389eb2130b7783b25adf1f0e13d642616d4b754b55a76989e57f48b6322b85a72d81c13d642616db38c0b591d0d89e57f48b666dcc5a8eda2c92,by decide +kernel⟩
theorem r2_173 : Covered 2 w2_173 := .branch w2_173 1 r2_174 r2_185.cover
def w2_186 := cut w2_172 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_186 : Block 2 w2_186 :=
  ⟨6,0x113d642617381a94b646ae589eb2130ba2110a5b5b46fe13d642617102f08b5e89f389eb2130b79cc165ad19c4c4f590985b627132d3fbeb627ac84c2dbee5b16a7370b904f590985c72ade2d966a3627ac84c2e00ce516c2a0bf13d642616e61314b572b8b89eb2130b763ebe5ad5002e49,by decide +kernel⟩
theorem r2_172 : Covered 2 w2_172 := .branch w2_172 0 r2_173 r2_186.cover
def w2_187 := cut w2_171 2 true
def w2_188 := cut w2_187 0 false
def w2_189 := cut w2_188 1 false
def w2_190 := cut w2_189 2 false
def w2_191 := cut w2_190 0 false
def w2_192 := cut w2_191 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_192 : Block 2 w2_192 :=
  ⟨10,0x227ac84c2d171df9675c04313d5e3a968420b4b39bedf89eaf1d4b3f787e59b91e0d04f590985a3dc9a2cf37f6627abc752d1013616777ebf13d5e3a9682de00b392649a427ac84c2cfe6941670894f13d6426167a0098b35a85fa27ac84c2d025f796728cdf13d6426167bfdb8b36ab2bb09eaf1d4b3be0e459b3337c4f41b8c59d01cd2cd21f5609eaf1d4b394670599e4f6c4f41b8c59bb4762cc7ac66227abc752cf37f6966ed1d713d06e316760688b358b05827abc752ce919a16699adf13d06e31670d330b32ef4f8c09eb2130b428d9859d2333c4f5909859f7dd02cdeb09e27ac84c2cffda7167156af913d5e3a967bba04b38699789e83718b3c012059b4633c13d5e3a967db0c0b39687789e83718b3cfd3059bc5fcc84f578ea59da24a2cd73c8627a0dc62ce5a1e1667e36b04f578ea59e207a2cdb3c0e27a0dc62ce99631669e49b24913cafe9167caf54b3365d389e0185cb3a9d70597d32cc13cafe916809de0b356b2d89e0185cb3c9782598d743c84f2bfa459c12f72cc325ce2795fd22cd62c1966017c313c594c96675978b2e2c43889e57f48b39264a598e707c4f2bfa459b46342cc44336278b2992cd2bb4965e63cf184f00c2e59a34b52cb4261627806172cc73841658988713bad26165fde00b2a6bdf889e0185cb356b2e59707c5c4f00c2e599686d2cb54a6e2775a4c2cc3c9f9656e5df1813cafe9167449b4b32d0d989e57f48b3b219e599e8eae13cafe9166f17f4b3213e789e2ca64b35af1a5981adbc13cafe916711384b33153589e2ca64b36ad945989bdbc913c030b966cd64cb2f13bf89e0185cb3769505980b12e13c030b9667a3acb2e572189dd6930b31f4305963c14c13c030b9669a208b2f59d789dd6930b32f412596bdcac92413d64261693479cb3ed85f89eaf1d4b45f23459edc55c4f578ea5a1af302cec8676827ac84c2d2e1d51681938313d5e3a968fb0f4b3faad189eaf1d4b4546a259e8ae2d213d642616870b94b3c40f389eb2130b40efce59cd45dd13d64261688f864b3d3b8989eb2130b41e73659d5229d84f578ea59fe8fb2ce9962e27a0dc62cf7dde1671138304f578ea59e9dc52cdf346e27a0dc62ced835966be233113d5e3a96819384b3b60d589e83718b3eeff659cc2dec13d5e3a967c68b0b3a153789eaf1d4b3ce95659c64b3d13d06e31678b4a8b36ee178c09eb2130b4663b259f1a2bc4f590985a16e6c2cee788627ac84c2d0f42d16792c4f913d5e3a96837f8cb3c5a5389e83718b3fe6aa59d3ff7c13d5e3a96856808b3d520b89e83718b40db9a59dbc2bc84f578ea59f95ae2cec3cde27abc752cf7836967387cf44f41b8c59ea9062cdfa52e09eaf1d4b40209a59e03b6c4f578ea59f6b4c2ceaf27e89e83718b3e47fa59c715ac9244f2bfa45a11f8a2cdda53e27806172cfa29b16675eef04f2bfa45a2140d2ce5810e27806172d01d8d166b526f213cafe916783930b34d10389e57f48b3985be59a0a59c4f1653259bd5222cc8dfae22795fd22cf4571966b9ccf13cafe91674ffe0b35126789e2ca64b38a5285999b28c613c030b9670cb60b3116bb89e0185cb35ce685982d5fc4eeb498599f9142cb9f4c6227806172ce581116642b0b13c030b966d93fcb3159d989dd6930b34ee72597be7fc604f2bfa459f06972cdb27f62795fd22cfc0b3966f879784f2bfa459dbc2c2cd83936278b2992ce6790966865d704f2bfa459e377c2cdc21a6278b2992cea565166a5b77244f00c2e59d2c872ccc4a0627806172ced40416681b6784f00c2e59be1e62cc95c9e2775a4c2cd7a3c9660f60304f00c2e59c5de82ccd4aa62775a4c2cdb8699662ee6b2492,by decide +kernel⟩
def w2_193 := cut w2_191 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_193 : Block 2 w2_193 :=
  ⟨6,0x44f590985a903702d062dae27ac84c2d2bcfb1678b26713d64261699c340b3e57a9c89e57f48b4aa00059d08cbc4f2bfa45a1c2e92ce270ae27806172cff31e9669bb3304f2bfa45a2bc882cea75be27806172d0709f966dc35b2413d642616ab8a38b45790f89eb2130b4ec83e5a02777c4f590985a853e52d08fc4f22795fd22d39a4a967c14c713cafe9168eca5cb3c978189e0185cb43b16059c6f44c13cafe91692946cb3e8a6b89e0185cb45992659d6a1dc92,by decide +kernel⟩
theorem r2_191 : Covered 2 w2_191 := .branch w2_191 1 r2_192.cover r2_193.cover
def w2_194 := cut w2_190 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_194 : Block 2 w2_194 :=
  ⟨7,0x113d642616c184c8b4b3ddf89eb2130b5967ac5a1e74fc13d642616c8d5ccb4f1d5589eb2130b5d1b045a3dc99c84f590985ab3dae2d182fce27ac84c2d454c79681adb744f590985a78eab2cfa6bce27ac84c2d200d0967a3c7f13d642616889cacb396417827ac84c2d27cdb167e38cb13d6426168c8290b3b650d9209eb2130b5a338a5a4f9b5c4f590985aa89952d13196e89eb2130b52e0785a146cbc4f590985a5ee3f2d044d6e27ac84c2d20b47167abda304f590985a6df3d2d0c0cbe27ac84c2d28476967ea2db249,by decide +kernel⟩
theorem r2_190 : Covered 2 w2_190 := .branch w2_190 0 r2_191 r2_194.cover
def w2_195 := cut w2_189 2 true
def w2_196 := cut w2_195 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_196 : Block 2 w2_196 :=
  ⟨10,0x44f590985a51aa42ce5660e27ac84c2d0bd5e96682dab13d64261689ffccb363261c89e57f48b42b82e598e480c4f2bfa459db8752cc139ae27806172cdeb13165908df04f2bfa459ec0812cc9b35e27806172ce6fce965d4b772413d6426169c58b8b3d810189eb2130b47031859c234cc4f590985a47f8b2ce94e1f22795fd22d1ae9b966bf7cb13cafe9167f13a8b3483e989e0185cb3bcae25985fd4c13cafe9168316d8b3693ad89e0185cb3dcf485996922c9213d6426167b7190b3298ab89eaf1d4b39f65e598ba20c4f578ea59bab2b2cbb4386827ac84c2cff1d416696b0313d5e3a96780f78b3391e389eaf1d4b3969c4598784bd213d6426166ed994b2ff4f389eb2130b34ca94596a834d13d64261670f1b4b31055389eb2130b35d7ac59730ead84f578ea599d4012cb0b2b627abc752cc41551656d87713d06e3165e4438b2987a9889eaf1d4b34b5825969f3fc4f578ea59909ee2cb1f98627a0dc62cc0c579655350f1813d6426167516f8b3213db89eb2130b36e2f0597b8b3c4f5909859bf62f2cc1fc87227abc752cd704a966062bb13d06e31667bf3cb2e4e79827abc752cdb2c016627d8f13d06e31669d454b2f5c9b909eaf1d4b33208e596c755c4f41b8c5989f642caeae2e09eaf1d4b342b6c5974e8fc4f41b8c599252e2cb2eade4922795fd22cd8c9896560f0313c030b9664d9b0b273c8f82795fd22ce11a6965a543713c030b966907d4b29620d909e57f48b2fe1a85943169c4f2bfa45969f402c9e8ac6278b2992cad6a0164b7aab113cafe91661e130b29761989e57f48b2e4e7a5945b24c4f1653259635992c9b469e309e0185cb2c19bc5924bb3c4f00c2e594bb0d2c8f5e462775a4c2c9e4541643e2d7113c030b965a5438b25ac1f89e0185cb2a8786592764fc4eeb49859451ba2c8c1cc6302795fd22cc7f6c16550f0b13cafe9166611e4b2b9717c2795fd22cbd7271653900f13c594c965af418b27e41d82795fd22cc1a3a1655afd713c594c965d0e20b28f4bb9227806172cb8e29164d7dfb13c030b965e8aa8b27d001c27806172cae5c6164bff9f13bad2616536780b241b1b827806172cb2935164e224b13bad2616558464b252d2b924827ac84c2d073a5966d95ff13d5e3a967c23acb35a82b89eaf1d4b3b75ea5998478d04f590985a1e7502ce364c627abc752d0052c166f6e5313d5e3a967af59cb3519fda427ac84c2cee485166856d713d64261671e7f8b318b07a27ac84c2cf25b6166a68eb13d64261673f38cb32951bb09eaf1d4b37d302599252dc4f41b8c59af9722cc1a39e09eaf1d4b353476597d4dec4f41b8c599aa0f2cb72036227abc752ce364c9666a83b13d06e3166df394b31735f827abc752cd8eeb9661690f13d06e31668b814b2ed38f8c09eb2130b3e9af459b1dd6c4f5909859d7ee12cce756627ac84c2cefffb16694787913d5e3a9673bb24b345c0989e83718b37fede5993e01c13d5e3a9675c044b35622589e83718b390224599c16ac84f578ea59ba0892cc6f5ee27a0dc62cd5889965fba7304f578ea59c22542ccb127627a0dc62cd999c1661ca2724913cafe91674a710b2f455389e0185cb3693ae595c012c13cafe91678b268b31593989e0185cb389c2c596cb73c84f2bfa459a09312cb2934e2795fd22cc5cd81657cbf313c594c965f2480b2a0381889e57f48b3519fe596d85cc4f2bfa45993e022cb3c8ce278b2992cc26e6965620e3184f00c2e59828192ca37cb627806172cb6c2e9650414713bad2616579da4b263d63889e0185cb31593a594f641c4f00c2e5975d662ca4b9362775a4c2cb3666964e97871813cafe9166c3f90b2ebacb89e57f48b3723c2597e183e13cafe9166705acb2dfc9589e2ca64b31a3205960dc5c13cafe916690facb2f052389e2ca64b32a8d65969268c913c030b9664c0e0b2af80189e0185cb3365d459600d6e13c030b965f8610b2a3a1d89dd6930b2de28e5942c26c13c030b966192e8b2b441b89dd6930b2ee9ae594b180c9249,by decide +kernel⟩
def w2_197 := cut w2_195 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_197 : Block 2 w2_197 :=
  ⟨7,0x113d642616b239f4b4328cf89eb2130b51ac3659dd17ac13d642616b9fbb4b4741cb89eb2130b55982a59fe3a7c84f590985a75b0a2cf79a6627ac84c2d25f759671425744f590985a3a0e62cd97b8e27ac84c2cffeb59669ba5313d642616787540b311793827ac84c2d081f1966df0c713d6426167c94d4b3335af9209eb2130b52a6f65a103e2c4f590985a6bb622cf32a3689eb2130b4b3de059d45bdc4f590985a206bd2ce4311e27ac84c2d014bc166a98e304f590985a305fa2cec639627ac84c2d0950e966eb7cf249,by decide +kernel⟩
theorem r2_195 : Covered 2 w2_195 := .branch w2_195 0 r2_196.cover r2_197.cover
theorem r2_189 : Covered 2 w2_189 := .branch w2_189 2 r2_190 r2_195
def w2_198 := cut w2_188 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_198 : Block 2 w2_198 :=
  ⟨6,0x44f590985b8c2d62d424afe27ac84c2d9d205168c42af44f590985af754c2d060c3e27ac84c2d8b05e968b3a3384f590985aa4b2f2cfa63be2795fd22d34733966e149b04f590985ac3ea72d0ae0b62795fd22d443b3967669c72413d642616f16860b587d4d89eb2130b6e95c85a7162dd13d642616ccf848b499a3789eb2130b6a1adc5a6bd58e13d642616b88fb4b46ba6d89e57f48b54e44c59fa12fc13d642616bfec94b4a9fff89e57f48b589d8e5a19983c92,by decide +kernel⟩
theorem r2_188 : Covered 2 w2_188 := .branch w2_188 1 r2_189 r2_198.cover
def w2_199 := cut w2_187 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_199 : Block 2 w2_199 :=
  ⟨6,0x113d6426171d8b94b551f7f89eb2130b959f8c5ae7eece13d642616f4aee8b4f181f89eb2130b6bb6de5a55433c4f590985aec6012d0091d627ac84c2d859a9168884d7904f590985c0b70e2d5c278627ac84c2dcbe2396a54deb13d642616ca4a0cb48436989eb2130b68c7705a613dee49,by decide +kernel⟩
theorem r2_187 : Covered 2 w2_187 := .branch w2_187 0 r2_188 r2_199.cover
theorem r2_171 : Covered 2 w2_171 := .branch w2_171 2 r2_172 r2_187
def w2_200 := cut w2_170 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_200 : Block 2 w2_200 :=
  ⟨6,0x44f590985deb7f12da79cce27ac84c2e82c5596c13da313d6426170bb600b5af73389eb2130b7723945a5f75bc13d64261719974cb62c17989eb2130b7e3e445a9f293c904f5909800000012de2d0be27ac84c000000096df32e313d642617269f8cb6a1adb89eb2130b84eb8e5adb4dec13d64261732d2d4b71058d89eb2130b8b2d865b13f5ac92,by decide +kernel⟩
theorem r2_170 : Covered 2 w2_170 := .branch w2_170 1 r2_171 r2_200.cover
theorem r2_152 : Covered 2 w2_152 := .branch w2_152 0 r2_153 r2_170
def w2_201 := cut w2_151 2 true
def w2_202 := cut w2_201 0 false
def w2_203 := cut w2_202 1 false
def w2_204 := cut w2_203 2 false
def w2_205 := cut w2_204 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_205 : Block 2 w2_205 :=
  ⟨10,0x44d8b3c259266f22c04576e26c59e12c563cc15fc4623134ef1c161b83f0af63ee1826c59e12c68c37160602d7134ef1c1624df14afb2973922676c3e2c5534e15e28633133b61f160bdcc4ae662ef899db0f8b0aa7e6575b310e41362cf0965b280cb0aa7e589b16784b1eb426583e059c4d3bc7058b7f4a2bffd33e09b16784b23195e58630a0c4d3bc7058db7b52c12852e4899db0f8b1e41b457d82c8c4ced87c587a15f2bc127462676c3e2c4efcf95ea1ca7921362cf09615a5e8af342a389a778e0b03016c575acedc1362cf0961f0c70af8330989a778e0b07c0b45782b4dc84d8b3c257ecd6b2bb734b626c59e12c0023e15e09bb784d8b3c257c16182bb121de26b1ad22bd0f7595d0a87304d8b3c257d4f672bbb2a5626b1ad22bdace215d5b2ef244d3bc7057adf632b978846269de382be0cc295d0d1f384d3bc7057826ee2b91794e268a40a2bb170f95c0cd8b04d3bc7057963522b9b9ac6268a40a2bbb60795c5e48b241362cf09604dea8af2c6a389b16784b04cdf257a9bcae1362cf095fa1344af144cf89ac6b48af9216a576ab64c1362cf095fed95caf3b72d89ac6b48afb8780577e61dc9134ef1c15f53ef8aeae7f389a778e0afd0428576af85e134ef1c15ea6f2cae9671f89a29028af14c22572bae7c134ef1c15ef4170aebdfa989a29028af3b852573f8b9c9244ced87c57d94ba2b8daa0626503ad2bcd2c215b6e92304ced87c57ffa682ba1ceae26503ad2be08a195c114672133b61f15e0ad38addf05b899db0f8ae868fa56c3956c4ced87c57573fa2b6c11e7226503ad2ba1ceb15abf00f13281d695c0fb10ad077f189940eb4ae302ba5698807e4133b61f15ea67dcae302b9899db0f8aed5f0c56ec722c4ced87c577e7262b80407f226503ad2bb575015b62ddb13281d695cb0000ad5a02389940eb4ae7f56456c141de4904d8b3c258a0d732bf4109e269de382c3185095ea67db04d8b3c258c48a82c06d956269de382c438da15f3e45321362cf0960e49bcaf7a0b789b16784b09742057d010ce1362cf096039008af621bb89ac6b48afde5da5791cecc1362cf096083750af8848789ac6b48b003c8057a4fd7c9134ef1c15fec230aefce4b89a778e0b01b6565791ae0e134ef1c15f40434aee505989a29028af61cbc575329bc134ef1c15f8b784af0b93b89a29028af879685766893c904d8b3c2585dde42bf16f0626c59e12c37ef615fd5b7b84d8b3c258333d52beb7e5626b1ad22c0a2df95edfb8b04d8b3c258456082bf4cbde26b1ad22c134b795f2a853244d3bc7058201f72bd255ce269de382c1927a15eddadf84d3bc7057f56df2bcc6966268a40a2beb39915de6aa304d3bc705807c0b2bd5cefe268a40a2bf46ed95e3237b249133b61f16094298aed5d3f89940eb4afcdafc572c00cc133b61f16125e78af2279789940eb4b0174c45752b4dc84ced87c57cf9152b9fd58e2676c3e2bc8d7095c5141f133b61f15e92ae8ae4fc23c89940eb4af227985700afdc4ca075a575317a2b6aa18626503ad2bb322e15ba4143904ced87c57f48d32bb322de2676c3e2bdbb5c15cecccb133b61f15f27b80ae9c8e3c89940eb4af6d30a5727ac5c4ca075a577935f2b7e440e26503ad2bc5f4315c3f32f9249,by decide +kernel⟩
def w2_206 := cut w2_204 0 true
def w2_207 := cut w2_206 1 false
def w2_208 := cut w2_207 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_208 : Block 2 w2_208 :=
  ⟨10,0x44ed5e6e59961282c857136276af372cad1501638097b13b579b965af138b1e49c7c89d02764b2b21e658cd3edc4e813b2591ce852c5138ee27409d92c9758f962d3267904ed5e6e59b85272c9758f6276af372cbe92116410e8713b579b96639204b22bd3bc89d02764b2f756e58f16c7c4e813b259403fb2c63725627409d92ca8c8e963630d79213b579b964be800b1a83b389d56c94b221fae58b54e8c13b579b96505738b1cca1589d56c94b245a3858c7995c84ed5e6e58fbf542c5f5606276af372c73483162a4cef44ed5e6e5904fb52c63eae6276af372c77cf8962c998b613aad9296374fb0b114b8989d56c94b1cca1658939aae04ed5e6e5916da52c68782e276af372c7c4f5162ee25313b579b964063c8b1893a9c89d56c94b1f08e858b234ec4eab64a58d9fbc2c4e64de2755b252c717c096297a6b9244e813b258f24e42c4b3946272bb472c69c92961de26f04e813b259043a22c546a9e272bb472c72cae16228113213a04ec962f9ee4b0d6efd89d02764b18f32c5874c24e1395da39627eae4b0990d589caed1cb151aa85855dd0e04e813b258d9a792c49b65627409d92c622a2961f7f5744e5768e58bafb22c3a4bc6272bb472c52d1e9617c9074904ed5e6e5952ddf2c7c239e2755b252c9a351963669e304ed5e6e59642382c8500d62755b252ca2e37963ade5f213b579b9647ecd0b1c5f0189dabcdcb214e1458cda22d13b579b964a1f50b1d7ca989dabcdcb22686258d697fd84eab64a59012c02c577d362755b252c8500d962dff03813b579b964e7920b1e987189dabcdcb2380d458df7ebc4ed5e6e5924bb42c742b3f22755b252c8dc0216358dd713aad92963f64b0b181dd389d56c94b20ca6258c9d20e4913a04ec96457a78b175f6389caed1cb1eeb9e589c41ec13a04ec9649d778b199c9389caed1cb211d0858ae42fc84e813b258e29812c4822e627409d92c75bcc162654d384e5768e58c3f762c38c236272bb472c66725161ea773813a04ec963f43dcb16f3cf89d02764b1cfbca58a251ad1395da39637a47cb131f1b89caed1cb192b9c5883a7fd249138b7b21646f66cb11ed0389c5bd90b1e2d9058648a5d1376fc016379c6cb0a2bc789bb7e00b167e8c58266f8d04e2dec8593ed292c59fa2e2716f642c8a54c1622570f44ddbf005901c782c3b24ce26edf802c6bc771612e83f484e2dec858b4c9a2c1cc8ae2716f642c6372596130ef384e2dec8588a0452c16c42e27026242c3593396039f4b04e2dec8589c41f2c201eee27026242c3ebdf160852b7244ddbf00587711d2bfdb2b626edf802c44ae21603900784ddbf00584c3bd2bf7b28e26d9b6d2c16a2315f4100304ddbf00585ea922c01257626d9b6d2c1fe4c95f8cf8324138b7b2163630d8b0bd52389c5bd90b1d4cc05870d98e138b7b2162b90c0b0a56c389c09890b11f2945833db0c138b7b2163001f4b0c9e2f89c09890b142e1e58462e3c91376fc01626da88b041ba789bb7e00b15a77458333d4e1376fc0161c3664b029e6589b66db4b0a423a57f5fe6c1376fc01620b360b04ebc789b66db4b0c83ac5808816c924,by decide +kernel⟩
def w2_209 := cut w2_207 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_209 : Block 2 w2_209 :=
  ⟨10,0x44ed5e6e594ec6c2c60353e276af372c88b1f9625489313b579b9648fc1cb1507efc89d02764b2220fa5882072c4e813b258d36472c2b56b627409d92c73107161a7ecf904ed5e6e5972e4c2c73106e276af372c9b201162ec7bb13b579b965214c8b19b81fc89d02764b26b08658a81dec4e813b258f8a022c3e857e27409d92c857139623f7479213b579b96399400b111dcb89d56c94b18e9c65869bebc13b579b963e3fd4b1382d189d56c94b1b42b0587cff3c84ed5e6e58b1a0c2c399b5e276af372c4dfb296175e1744ed5e6e58bb20f2c3e6db6276af372c52bfa9619c977613aad929624a290b07c7fb89d56c94b1382d25847f9ae04ed5e6e58cdf322c43384e276af372c577c6961c30f713b579b962e18c0b0f4a49c89d56c94b15e01c586754ec4eab64a588ff642c28d1ee2755b252c4cb641616cf9f9244e813b258a83f82c2540fe272bb472c4491f160ace0b04e813b258bb1ef2c2eed76272bb472c4e0db960faa63213a04ec961cd9b0b03df4789d02764b0f9fe85828c04e1395da396150d90afff4ed89caed1cb0bbb5e580979de04e813b2589001d2c24161e27409d92c3d349160c9daf44e5768e5870f5c2c147b3e272bb472c2dac61604cf234904ed5e6e590b7192c57806e2755b252c764fd1624007304ed5e6e591da702c60d6ee2755b252c7f7669628b1b3213b579b9635d150b132d8f89dabcdcb1837ba5883d15d13b579b96382204b145a6b89dabcdcb19612a588d40fd84eab64a58b85f12c3264d62755b252c60d6f161b915b813b579b963cb800b15855b89dabcdcb1a88b25896a13c4ed5e6e58dd7292c4ff90f22755b252c6a0ed16234fe713aad92962d5cc8b0ef63789d56c94b17d58258810eae4913a04ec96337040b0e1eb789caed1cb15dab05851dcac13a04ec9638097cb107a5b89caed1cb182a4a5864d1fc84e813b258996c02c22da7e27409d92c516369613cf3784e5768e587a6c02c13499e272bb472c41e97160c09d3813a04ec962d53a4b0dc8ed89d02764b13fb1a5858b54d1395da396259ca4b09e84989caed1cb101f145839abdd249138b7b21634c570b086df789c5bd90b1503be5818044d1376fc016253c14b00948b89bb7e00b0d3cee57d926ed04e2dec858f7f0f2c34f3b62716f642c669f7160fb0cf44ddbf0058ba2ad2c15beb626edf802c47b41160011ef484e2dec85869fb42bf63e8e2716f642c3e858160007e784e2dec8583ea992bf023b627026242c0fb5895f0369304e2dec85851dcb2bf9fa9627026242c195b495f52833244ddbf00582b82f2bd6c6ce26edf802c1f61a15f0585f84ddbf0058001fa2bd0b00626d9b6d2bf063895e0762304ddbf0058138392bda9fa626d9b6d2bfa21c15e5742724138b7b21623f748b02707189c5bd90b144e3c5826a95e138b7b216193480b00ec8b89c09890b08b88457e8288c138b7b2161de270b0352a989c09890b0b127e57fb71ec91376fc016147168afa9ecd89bb7e00b0c914c57e84d0e1376fc01609aa58af91bf389b66db4b00f03657a9899c1376fc0160e6458afb882f89b66db4b03503c57bd03fc924,by decide +kernel⟩
theorem r2_207 : Covered 2 w2_207 := .branch w2_207 2 r2_208.cover r2_209.cover
def w2_210 := cut w2_206 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_210 : Block 2 w2_210 :=
  ⟨6,0x44ed5e6e59f913b2c81b7fe276af372d0e106164a2cf784ed5e6e59a422d2c75cbc627409d92cb3425962b515f04ed5e6e59c7b7f2c8883e627409d92cc53b99634c56f244e2dec8597de582c433b2e2716f642cd0d5f962b1e5f84e2dec85928b3e2c375fd626edf802c75580960c018704e2dec8594d0442c4a782626edf802c87af61615a5e72413b579b968f9028b29a08789dabcdcb4beeb8597063be13b579b967a9794b26b08589d02764b35af4058f7f0ec13b579b96830620b2b21e589d02764b39f1ee591bd9ac9138b7b2167120c4b1a30db89c5bd90b3ccdac58f5a12e138b7b2165c18f0b17455989bb7e00b26636e587c31bc138b7b21664b53cb1bce3589bb7e00b2abd1858a0d72c92,by decide +kernel⟩
theorem r2_206 : Covered 2 w2_206 := .branch w2_206 1 r2_207 r2_210.cover
theorem r2_204 : Covered 2 w2_204 := .branch w2_204 0 r2_205.cover r2_206
def w2_211 := cut w2_203 2 true
def w2_212 := cut w2_211 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_212 : Block 2 w2_212 :=
  ⟨10,0x226c59e12c3322015d8edaf1362cf09623a978af1ced7c26c59e12c0747f15d2d827134ef1c15f3a774ae15571826c59e12c1bc2295dd9457134ef1c15fdfd88ae6c063922676c3e2c07cfc15b87f13133b61f15e39db0ad113db899db0f8af7067256b4c5ae41362cf0962d82e8af7067189b16784b1b8f0057e0effe1362cf09617deb8af407cb89a778e0b0409ec5760559c1362cf096219d98af9254f89a778e0b08f58c5789a5fc9133b61f1617bdb0ae7020b899db0f8afc1e0056dfe4ac4ced87c5808aee2b84ff7f2426c59e12bdb35195c7b0ef1362cf095e28b28ade4141a269de382bbb28b15ac4afb04d8b3c257dff232ba5001626c59e12bd9ff615c7649344d3bc7057a03e62b6e8e0e426c59e12ba431715b14ccf1362cf095d774a8adb67cfc26c59e12b8de3495ae2baf1358d6915bee250ad307ed826c59e12b98adf95b3b1831358d6915c44e24ad5ce1f92269de382b83f7915a11013134ef1c15c76494ad34ffdc269de382b6d9f4159df093134520515aeb984acae6ef8269de382b7883d95a3838f134520515b43250acdb3b79209b16784aee602856f107ac4d8b3c25787ef32b83479f09b16784ae8d60256e49b4c4d635a45726a662b62302609b16784aeb786656fa2edc4d635a4573bd312b6d06de489a778e0ae65e8656b07d3c4d3bc7057481502b631c4709a778e0ae0d1e856a417ac4d1481456e66ab2b41e0b609a778e0ae37ab256b9df1c4d1481456fbcaa2b4cd1764922676c3e2b9b019159c05cb13281d695bd5fd0ac5d97182676c3e2bb02ad15a71bf313281d695c80df4acb71a79099db0f8adba3845643166c4ced87c569a7ff2b0afc262676c3e2b583ea158b24e7913281d695a71bf4ac036ad89940eb4acb315a55d481cc4ca075a566fbc72af5a92f2099db0f8ae100ae566fbc6c4ced87c56c63892b2175f62676c3e2b6dd929596406b913281d695b1f010ac5d8a189940eb4ad0b5785601df8c4ca075a569b5922b0c14f724826c59e12c043d495dd0df71362cf095f7341cae9029fa269de382be495415c2015b04d8b3c258300622bb8ca76269de382bf88c495cc7aab21362cf095e72734ae37ab189b16784af6214c5730dafe1362cf095dc2574ae1f01f89ac6b48aea17e056ef79ac1362cf095e14a08ae4924789ac6b48aecad525704a47c9134ef1c15d73d48adb764989a778e0aee329e56f0eace134ef1c15cc36c0ad9ec9b89a29028ae21d3256af428c134ef1c15d167f8adc952b89a29028ae4b8fa56c4a0bc904d8b3c257c53852ba2cfee26c59e12bec93795d6892384d8b3c257997aa2b9cb16e26b1ad22bbceb195c663a304d8b3c257ad8da2ba6f99e26b1ad22bc701095cb8e0b244d3bc705785f4e2b82f136269de382bcd0a915c6a66384d3bc70575a2492b7cd66e268a40a2b9d32d95b66f7304d3bc70576e6972b8737ee268a40a2ba761d15bba68b249133b61f15e26980ad8f80789940eb4ae93d9c5687454c133b61f15ec7dc4ade416989940eb4aee542c56b1f6bc84ced87c5731eab2b4dac8e2676c3e2b78756959bb54f133b61f15c1789cad08ce1c89940eb4ade416a565ac9fc4ca075a56b0c502b1718de26503ad2b62f7d9590fddb904ced87c575acee2b62f7d62676c3e2b8d4cc95a66ddb133b61f15cbc424ad5d8d9c89940eb4ae36a825685c76c4ca075a56dad982b2cbdae26503ad2b77c17159baf7f9249,by decide +kernel⟩
def w2_213 := cut w2_211 0 true
def w2_214 := cut w2_213 1 false
def w2_215 := cut w2_214 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_215 : Block 2 w2_215 :=
  ⟨10,0x2276af372c81d7f161c854713b579b9631328cb08c7bb89dabcdcb1b09b4585a553e44e813b258c530c2c1976a627409d92c430439601c0df13a04ec96266f34b036995c8276af372c94db016266f3313b579b963ae4b4b0dc5b189dabcdcb1fd3445881c71e44e813b258eb9792c2d7bee27409d92c56996960bd59f13a04ec96301aa0b086429c909dabcdcb1325225839dd4c4eab64a5879c5b2c0d255e09dabcdcb159a04584dffec4eab64a588d8552c1743264276af372c31b7b9608f77f13b579b96135f74b01baf9a276af372c36b63160b801313b579b9615e0f0b030065b09d56c94b087ed257ee3bdc4eab64a584dfff2bfc39e70276af372c409b9160e04af13b579b96185e7cb0443d389dabcdcb0d6c0c582c2a3e44eab64a5861e372c0c4a462755b252c210ab1600a6f313aad929613020cb01967dc9227409d92c2d2aa15feaab71395da3960eb5e4afb5fb5827409d92c3716c9603bfdf1395da39613b228afded6b909d02764b048e1057ce929c4e813b2582e8652bec6b8f09caed1cb01dff057aedbec13a04ec9610a0a8aff212189d02764b05945c57e30bad1395da39608c528af86dc59209dabcdcb1807165861e36c4eab64a58a10672c21414e09dabcdcb1a6c665875881c4eab64a58b44942c2b1ffe4276af372c458281613020b13b579b961d4dccb06c4c1a276af372c4a61a16157ad313b579b961fbf94b080245b09d56c94b0d77b45816bc2c4eab64a58758822c105a570276af372c540889617efaf13b579b96222d78b093dd189dabcdcb124bba5853bb3e44eab64a5888ee62c20390e2755b252c34c14960aa75b13aad92961ccdb0b068ecfc9227409d92c40e391608c5271395da396189eb4b00732b827409d92c4a912960dbaab1395da3961d7b98b02f107909d02764b098d2657f7450c4e813b258564002c00a4ff09caed1cb06dd5657d7c09c13a04ec961a6fb0b04230b89d02764b0a8056580b3f1d1395da39612a080b00362b89caed1cb06983257ebd39d249138b7b216219f64afe720f89c5bd90b0b5efc57c793ed1376fc01611e58caf67fd789bb7e00b037fcc5787ef2d04e2dec858ad4582c0dff2e2716f642c4103995fc12af44ddbf00586ebfb2bee683626edf802c21b7e15ec4297484e2dec8581b4cb2bcdbd8e2716f642c17ab415ec06c784e2dec857ef6b62bc78bde27026242be7e4f15dbd18f04e2dec858039962bd1e1a627026242bf208715e102c7244ddbf0057dc0f32bade19626edf802bf825615dc257384ddbf0057b01b22ba7b3a626d9b6d2bc82f915cbdebb04ddbf0057c47b42bb222ce26d9b6d2bd26c295d11cab24138b7b21610c854af88f6789c5bd90b0ad5ae57d89bce138b7b21605e210af705d989c09890aff031257988fcc138b7b2160ace0caf98b5989c09890b017c2457acd4cc91376fc0160111c4af0a50389bb7e00b03008a57997a9e1376fc015f626f4aef1c7189b66db4af7223a575929ec1376fc015fb1f48af1a83389b66db4af9a17e576da11c924,by decide +kernel⟩
def w2_216 := cut w2_214 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_216 : Block 2 w2_216 :=
  ⟨10,0x113b579b962d2e2cb03f98b89dabcdcb0e88f057f3629c4ed5e6e5888c732c043ce7227409d92c3aba595f7f6cf13a04ec960d2fa8af66bbb89d02764b092e1257c8a81e413b579b96372c6cb092e1189dabcdcb13a0ec581d507c4ed5e6e58b10832c18f387227409d92c4ee859602792b13a04ec961778a8afbb63189d02764b0e42a457f27a8e484ed5e6e584815d2bf36a362755b252c1427415f1b71f04ed5e6e585cba02bfdfb8e2755b252c1e85f15f70633213b579b960452e4af7477d89dabcdcb03790257c4e7fe13aad9295fc5b78af3474389d56c94aff7ee457a4f30e04ed5e6e583090d2bf2e076276af372c0806295f3e0ef13b579b96069c74afb41e9c89d56c94b021b2857c5ddbc4eab64a57fab572bd7cdce9227409d92c043ce95e9b5bf1395da395fa25ecaf0d87d827409d92c0ea8415ef0b3b1395da395ff61f0af38671909d02764afa3058577a2aac4e813b257dc18d2bc2783f09caed1caf7859e575a0d9c13a04ec95fc4514af4bd9f89d02764afb5d78578fa5fd1395da395f4507caedf4579209dabcdcb0e23cc5810d93c4eab64a58518952bf88a2609dabcdcb10a86858257b2c4eab64a5865c722c02e7c64276af372c1d6e995f922ab13b579b96114664afddec1c2755b252c0d99215f12f0b13aad9296095eccaf9e687c09dabcdcb0b2c54580f69bc4ed5e6e58394262bfca8a6276af372c21b401600e71f913aad92960e7754afdf72989d56c94b047bc057d99c1d244e813b25831e712be8a0f6272bb472c091bc15ec588704e813b258463de2bf30b3e272bb472c1353a95f19403213a04ec95fede80af49c0389d02764b00b9f257af64ee1395da395f985a0af09ed1827409d92c0d25615f3fee313a04ec960111b4af73b31a272bb472bfd55715e68263249138b7b2160d7ef0af3f68389c5bd90b013c96577322dd1376fc015fd9364aebeae189bb7e00af9446c5732b1ad04e2dec8585ebb42be511ae2716f642c1976a95e7773b44ddbf00581f7112bc5164e26edf802bf9c8415d774a7484e2dec857c8a822ba33a762716f642beed8c95d7060784e2dec8579c3392b9cf15e27026242bbe16515c66a9304e2dec857b16222ba7c8e627026242bc8ba615cbdcd7244ddbf005788a082b82f7b626edf802bceee795c6f1a384ddbf00575c1822b7cb21626d9b6d2b9dfb115b6441704ddbf0057717a02b87a39e26d9b6d2ba8b8e15bbc36324138b7b215fc9ea4aee2f3f89c5bd90b00e07057869ade138b7b215f19404aec9feb89c09890af4cf845744fabc138b7b215f6bf6caef457d89c09890af76862575a40ec91376fc015ecb628ae62b7d89bb7e00af8f27e5746b00e1376fc015e1a6b8ae49d1189b66db4aecd5865704c8bc1376fc015e6dec8ae7490d89b66db4aef74bc571a427c924,by decide +kernel⟩
theorem r2_214 : Covered 2 w2_214 := .branch w2_214 2 r2_215.cover r2_216.cover
def w2_217 := cut w2_213 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_217 : Block 2 w2_217 :=
  ⟨6,0x44ed5e6e59636922c325496276af372cc52221623755b84ed5e6e590c4852c260cfe27409d92c6694916030f0f04ed5e6e5933b1e2c3aba5627409d92c7a7a5960d7eef244e2dec858e53f02bf24d5e2716f642c866e49603a3f784e2dec8588dd572be6146626edf802c2726815e2f7eb04e2dec858b60382bfb26c626edf802c3b6f015ed9a8b2413b579b966c0a00b16c06f89dabcdcb3aa2de58dd361e13b579b9656889cb13ba1589d02764b2378c2585ebb3c13b579b965fe720b18a61789d02764b2833fa58867d8c9138b7b2164ce018b06f08989c5bd90b2b25a4585f7ade138b7b216374d88b03ee2189bb7e00b13ce4c57dff22c138b7b21640dc00b08f2c589bb7e00b18a19a58087a8c92,by decide +kernel⟩
theorem r2_213 : Covered 2 w2_213 := .branch w2_213 1 r2_214 r2_217.cover
theorem r2_211 : Covered 2 w2_211 := .branch w2_211 0 r2_212.cover r2_213
theorem r2_203 : Covered 2 w2_203 := .branch w2_203 2 r2_204 r2_211
def w2_218 := cut w2_202 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_218 : Block 2 w2_218 :=
  ⟨7,0x89dabcdcb5c090c596b4a3c4e2dec85a63ee92c760eee09dabcdcb64d98e59b9423c4e2dec85aabe142c9dcc564276af372d1b10416450bf313b579b96781a44b17949da2716f642cdca12160f38cf04ed5e6e5a7ec882cb1a35e276af372d1512c9643372344e2dec85a036072c4752ee489b16784b3cd99a57eb54ec4d8b3c25a303162c1ef04709b16784b27731657bc4dec4ced87c58bd2302b9d721609b16784b30e60c580f9f7c4ced87c590a37c2bc7e45648276af372db4d009680d81b138b7b216bc06c4b30e60b8276af372dd46b216926e5b138b7b216cc2bd8b39df43909dabcdcb58768059ae7d2c4ed5e6e5a701f62cac968e89c5bd90b49372e58dc77fc13b579b96c13da4b34357d89c5bd90b518c2659266f1c91362cf0969d751cb118ebf89b16784b56f93a58d72b2e1362cf09673be88b0bded7899db0f8b2a6eb057e0a8cc1362cf09684c288b154d37899db0f8b331e1c582d9b1c92,by decide +kernel⟩
theorem r2_202 : Covered 2 w2_202 := .branch w2_202 1 r2_203 r2_218.cover
def w2_219 := cut w2_201 0 true
def w2_220 := cut w2_219 1 false
def w2_221 := cut w2_220 2 false
def w2_222 := cut w2_221 0 false
def w2_223 := cut w2_222 1 false
def w2_224 := cut w2_223 2 false
def w2_225 := cut w2_224 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_225 : Block 2 w2_225 :=
  ⟨10,0x227ac84c2d07c101661643713d642616750548b2b5e9789eb2130b3caa64596cbebe44f2bfa459d2e362ca4298e2795fd22ccb9c7164f150f13c030b965e2df0b23b4df82795fd22cd452996538d6f13c030b96628ed4b25f3ff9209eb2130b46215859a8a52c4f5909859f65612cbf266627ac84c2d038f11663e7d7913cafe9167d31e0b2d789b89e57f48b373ac6595fdb2c4f00c2e599b8372ca0ae6e09e57f48b395984597144fc4f00c2e59ac9052ca96ef64909eb2130b353556594ed9dc4f578ea598b3b12ca2ce5627abc752cbafbf964c0f83413d6426166ec28cb2c15c989eaf1d4b33963a595777ac4f578ea59877f92ca11506909eb2130b2ec9da5939789c4f590985960fa22c92085e89eb2130b2fe4ba594272dc4f590985969d982c9689c6c27abc752cabe5d1646b62f13d5e3a96509cb8b22980b89e83718b26655059056ccc44f578ea5960ae52c91ef6e27abc752ca5af09647724713d06e3164f06e4b21cf6f8c09eb2130b3214de594b5e0c4f590985972aa02c9b039e27ac84c2cbdb5c164fbafb913d5e3a965a6084b259abb89eaf1d4b2e48da5935bdce13d5e3a96550e90b24d85789e83718b289fb459177afc13d5e3a965741e0b25f5a989e83718b29ba1859206b7c9244f2bfa4596cbec2c88cab627806172ca71ae163cb7ff04f2bfa4597e4cd2c91cc8627806172cafed996413ed3213cafe9164e4ee8b1f858189e57f48b247bdc58f6160c4f1653259149012c735e0622795fd22ca115096414f8313cafe9164b3578b1fe55589e2ca64b23b19e58efd69c613c030b9646a7b4b1bae5189e0185cb20a7c258d75ecc4eeb49858f5e8d2c63ff2e227806172c91cc89639a41713c030b96439038b1c0fe989dd6930b1fde3258d124dc604f2bfa4594b0992c87206e2795fd22ca9ed01645cd2784f2bfa45935bdd2c84180e278b2992c933d6963e387f04f2bfa4593e96c2c88933e278b2992c97acd1640778f244f00c2e59356082c77cf8627806172c8b9a5163a642713bad261641faccb1b4783827806172c900ca963ca4b713bad2616443574b1c6887924827ac84c2ce6173965c91b313d5e3a966b7b4cb2d22d589eaf1d4b3319765953d9fd04f5909859dd17b2cc1d1de27abc752cdf76b965e9e8313d5e3a966a7728b2ca9c7a427ac84c2ccca89965741df13d64261661078cb28f833a27ac84c2cd0f651659717313d64261663307cb2a110bb09eaf1d4b2f5f98593e96bc4f578ea5965c5d2c9c446e27a0dc62cab4a7964a533b113d5e3a9660e8f0b28ec1989eaf1d4b2dcea85941557c4f41b8c595f4a32c990fb63027ac84c2cd97b9165b9d4f13d6426166555bcb2b280589eb2130b33bba45961e92e44f578ea598c3bf2ca80dee27abc752cca62b1656320384f578ea597715d2ca5099627a0dc62cb3f84964eb8bb04f578ea597fa7a2ca960f627a0dc62cb84411650e5e324913cafe91663e7d8b26ac0f89e0185cb2e28a05916da4c13cafe916682dacb28dd8389e0185cb304e6c59287d3c84f2bfa4595c9ba2c900ca62795fd22ca3b069646837313c594c964e0a60b21596f889e57f48b2ca9c85928ef0c4f2bfa459501be2c917316278b2992ca07539644ea6f184f00c2e593e2dd2c80c78e27806172c94778963ee17f13bad2616466c5cb1d87a7889e0185cb28dd84590a709c4f00c2e5931b5d2c82350e2775a4c2c913f0963d49d31813cafe9165b7c84b2636b989e57f48b2ed0e2593a6dae13cafe916563204b2575f189e2ca64b29338e591c78fc13cafe91658595cb268d3f89e2ca64b2a47f45925393c913c030b9653e6e0b22686189e0185cb2b0782591c069e13c030b964e9b6cb21a7e589dd6930b25677858fe023c13c030b9650c5a8b22c0ab89dd6930b267d505906ce3c9249,by decide +kernel⟩
def w2_226 := cut w2_224 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_226 : Block 2 w2_226 :=
  ⟨7,0x44f590985a882902cea7ba627ac84c2d25f74166603df04f590985aa8fc02cfbca7627ac84c2d368e1966ec28b213d6426168cfb54b354c0d89eb2130b413512597faf5d13d6426167998f4b2dad1989eb2130b3ef29e597f25ce13d6426166efba0b2c263f89eb2130b33b2105942a7cc13d642616735044b2e5f2989eb2130b35df4a595486ac904f590985a554342ce6a08627ac84c2d15a029668b4cb44f590985a088b12cc8537627ac84c2d0ca3416687b2784f5909859de5862cc2425627ac84c2ce014696598a6304f5909859ef34d2ccaea4e27ac84c2ce88e2165de42f249,by decide +kernel⟩
theorem r2_224 : Covered 2 w2_224 := .branch w2_224 0 r2_225.cover r2_226.cover
def w2_227 := cut w2_223 2 true
def w2_228 := cut w2_227 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_228 : Block 2 w2_228 :=
  ⟨10,0x89eb2130b393568593c95dc4f59098598cc812c88b7fe27ac84c2ccf7ac16490b27913cafe9166314a0b1fd34389e57f48b29e5f658f2701c4f00c2e59305042c69b19609e57f48b2c3194590544bc4f00c2e5942c4f2c7327fe4827ac84c2cf686d9658632713d6426166c39a8b26d57f89eb2130b3853785948eeae44f2bfa459b01282c91f8362795fd22cb9d671645f70313c030b96553f38b1f1fe982795fd22cc2c87164a8d9f13c030b9659be18b216e3192427ac84c2cb0eac96414aa313d5e3a9650c1e0b1f7a5b89eaf1d4b25b00058e62f0d04f5909859742552c8bf8ee27abc752caab789643a83713d5e3a964ffe34b1f21cfa427ac84c2c96bc2163675d313d6426164db210b1f1f0b89eb2130b2426f258e3540d84f578ea590e95e2c68423e27abc752c7c7c3163295b713d06e3163a6008b175a67889eaf1d4b22fe3c58da04ac4f578ea59025d02c69ecde27a0dc62c797571631170b1813d642616524e98b204b9f89eb2130b25501c58ecc16c4f590985933bb02c7b0fb7227abc752c909f41638dd5b13d5e3a964a9efcb1d9ad9c27abc752c85d929637534b13d06e3163f118cb19bab3827abc752c8a7c31639ac4b13d06e316416490b1ae7f792489e57f48b24859458c7268c4f00c2e590544c2c54088609e57f48b26d58058da1e2c4f00c2e5917dc12c5d907642795fd22c77d34162c5deb13cafe91636812cb15698789e2ca64b1950c0589bc20c44f2bfa458f90e82c5d82062795fd22c71bab962d36d313c594c9634ff34b14aae58c27806172c685511624977313c030b962ec104b0f9479a27806172c6d0f19626fd9313c030b96312038b10c8a3b02795fd22c813399631203713cafe91642ec28b19bdc9c2795fd22c766b6962f96b313c594c9637590cb15db9982795fd22c7b1471631f2bf13c594c9639af10b170a5f9227806172c766c296295fd313c030b96337b94b11fadb89e0185cb1ae98e5899592e4904f5909859863892c953df627abc752cb3cd016484c6713d5e3a96548d38b217613a09eb2130b3301f0593cc92c4f578ea59798882c99c2b627abc752cb21a39647856b484f5909859525cb2c8a7c2e27ac84c2c9e72f163fdb8b44f59098595b6fd2c8f179e27ac84c2ca300c96422b67613d5e3a964cea8cb1ec51b89eaf1d4b23c5e858f005ec4f41b8c590ecf12c704d36227abc752c9e649963fdaeb13d5e3a9649d5b8b1f296d89e83718b22ff9458e9e5ec604f59098596d68d2c93ab6e27ac84c2ca78711644777713d6426165602e8b235fdbc89eaf1d4b28bb2259089f3c4f578ea594ed9e2c88e1c709eaf1d4b260dea5902819c4f41b8c59211b12c79910e09eaf1d4b272f14590ba88c4f41b8c592a2a52c7e27864922795fd22ca4775963b361313c030b964a8da0b19be6382795fd22cad7a6163fd55313c030b964f1510b1c1101909e57f48b229d5858d74c6c4f2bfa458ff6bb2c6895de278b2992c7802896306e6f113cafe91647856cb1c136789e57f48b2113e858da7d3c4f1653258f93ea2c6588a6309e0185cb1ec3ce58b862fc4f00c2e58e09b42c5922462775a4c2c689711628b307113c030b963fd554b1837b989e0185cb1d3b5858bba21c4eeb49858da73a2c5617d6302795fd22c9398b963a76af13cafe9164c0f84b1e615fc2795fd22c88e1c9638efd713c594c96409a38b1a8b2d82795fd22c8d6c6163b3c9313c594c9642e100b1bb24b9227806172c88cab9632c25313c030b963cc2c0b189e0789dd6930b1c753c58b583dc13c030b963f0b04b19c5e589dd6930b1d9a1e58bec8bc9249,by decide +kernel⟩
def w2_229 := cut w2_227 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_229 : Block 2 w2_229 :=
  ⟨7,0x44f590985a43c3f2cc676fe27ac84c2d036881653d23704f590985a666c72cd8b59627ac84c2d14eb2165d0953213d6426167b9f74b2c39d989eb2130b38766a5936950d13d64261667d2b8b24831f89eb2130b362d665936c83e13d6426165d1388b22f70589eb2130b2ab23458f8ce3c13d64261661a424b254e3f89eb2130b2cfd7e590ba03c904f590985a11ac52cc3484627ac84c2cf39289656e6e344f5909859c34f42ca49d2e27ac84c2cea7ba9656dbf384f5909859989692c9e775627ac84c2cbd04d16478d3b04f5909859aa6072ca7974e27ac84c2cc5f58964c232b249,by decide +kernel⟩
theorem r2_227 : Covered 2 w2_227 := .branch w2_227 0 r2_228.cover r2_229.cover
theorem r2_223 : Covered 2 w2_223 := .branch w2_223 2 r2_224 r2_227
def w2_230 := cut w2_222 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_230 : Block 2 w2_230 :=
  ⟨6,0x227ac84c2d875a3167ebf1f13d642616a62844b34ab0789eb2130b57588e59c9ab3e44f590985a7378b2cbfce3e27ac84c2d4ae70166908b384f590985a1ec702cb3d06e2795fd22cf0c71964a6d7f04f590985a41a272cc6293e2795fd22d026321653b1af2413d642616d3ce68b48344d89eb2130b5f89c459ed0dad13d642616adce08b38f6fd89eb2130b5af73459ea5e4e13d64261698e454b36024f89e57f48b44e2165972e4bc13d642616a12580b3a5c6b89e57f48b490dfe5996127c92,by decide +kernel⟩
theorem r2_222 : Covered 2 w2_222 := .branch w2_222 1 r2_223 r2_230.cover
def w2_231 := cut w2_221 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_231 : Block 2 w2_231 :=
  ⟨6,0x113d642616ff8b84b44059f89eb2130b877dea5a666c6e13d642616d5b360b3dd61f89eb2130b5be03259ca5f6c4f590985a680972cba13e627ac84c2d453ee1666339f904f590985b968b22d1ac95627ac84c2d9013596846b1313d642616ab01acb37907789eb2130b5994d659df49ee49,by decide +kernel⟩
theorem r2_221 : Covered 2 w2_221 := .branch w2_221 0 r2_222 r2_231.cover
def w2_232 := cut w2_220 2 true
def w2_233 := cut w2_232 0 false
def w2_234 := cut w2_233 1 false
def w2_235 := cut w2_234 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_235 : Block 2 w2_235 :=
  ⟨11,0x89eb2130b3f74a45941162c4f5909859bdf572c8157a609eb2130b4405a059677d2c4f5909859e2dc42c94bbe6427ac84c2cd2a7496455ae313d6426165e7ec8b1d34bba27ac84c2caa3451635bcb713d64261659df4cb1d5335c27ac84c2c94709963299cf13d642616427100b156369827ac84c2c9e0c61637863313d6426164744fcb17dcb39209eb2130b394bee593c18bc4f59098599f50e2c884cb689eb2130b2f4a8858fe020c4f59098598cee02c88962f09eb2130b29e25058f18bec4f5909859302602c6938a609eb2130b2c39da5904c0fc4f590985942fa72c72df5e49227ac84c2cc0090963bf1a313d642616506c18b18827589eb2130b2a9a4c58d7c82e44f2bfa45941faf2c5884162795fd22c81abb962150cf13cafe91645aa84b170fe589e0185cb1ef04c5899290c904f5909859a55842c8b550627ac84c2cb3db6963acf8713d6426165e977cb1fcebfc89e57f48b2cf41c58d84d9c4f2bfa45929bec2c6606ce27806172c8557a962b340704f2bfa4593c95e2c6faeee27806172c8ecf396300e2b2484f59098591632a2c5bd15e27abc752c7b820162b8bf713d5e3a96384d9cb1308a9a09eb2130b252efa58cb621c4f578ea590a6182c60fb1627abc752c7a52d162b075b484f5909858e0ce22c45e10627ac84c2c754cd96256edf84f578ea58c18a52c4129e627abc752c55d32961f041b13d06e31626ff4cb0d8b6f889eaf1d4b196c44588c50bc4f578ea58b58712c43080627a0dc62c52f21161d98571813d6426163f8084b16b0e189eb2130b1bd0fa589fa51c4f5909858e83d12c54bf8f227abc752c6a95316258f7713d5e3a9637b8c0b140369c27abc752c5fac19623fffb13d06e3162beed8b100aed827abc752c648cd1626780713d06e3162e60c0b1147b992489e57f48b1af9065878da9c4f00c2e58b87f32c2cb14e09e57f48b1d67c4588ccb7c4f00c2e58cc0da2c36b62e42795fd22c511ca1618b92313cafe916231430b0b946789e2ca64b0f9420584ce79c44f2bfa458ac1d72c3676f62795fd22c4b1ef1619abd313c594c9621a514b0adf3f8c27806172c416d79610d9ff13c030b961b3b7cb05accda27806172c4665c16135f7313c030b961db9dcb06f0a9b02795fd22c5af90161db9db13cafe9162fedb8b101a27c2795fd22c500da961c2ae713c594c96241dfcb0c1f8f82795fd22c54f48961ea60b13c594c962692f8b0d5de79227806172c503ec9615e0ef13c030b96203450b08328789e0185cb11556a584b936e4904f59098593c7f22c6f717e27abc752c8ec0896355f7713d5e3a9641f5b0b17f6dba09eb2130b29e91c58f225bc4f578ea593062f2c7463a627abc752c8d6509634c47f484f5909859079ef2c59a4be27ac84c2c88963162f410f84f578ea58e88c22c54f48627abc752c6965c9628ec2713d06e31630cec4b12828d889eaf1d4b1e44b858b3a73c4f578ea58dc6df2c56b8c627a0dc62c6671c962776e31813d642616490640b1b8dbd89eb2130b209ff658c6af6c4f59098590e7702c68258f227abc752c7dd7f162f557713d5e3a96414aa4b18de9dc27abc752c73007162dc8b713d06e316359f20b14f25f827abc752c77c229630312713d06e316380184b16275b92489e57f48b1fcec058a07d8c4f00c2e58df5de2c409b8e09e57f48b222e0058b3f12c4f00c2e58f27022c4a619e42795fd22c64b621622aad313cafe9162ce9d0b108e9f89e2ca64b1482065874d23c44f2bfa458d31202c4a3ae62795fd22c5eaaf1623908f13c594c962b713cb0fd4b38c27806172c551f9961ad81713c030b96251d74b0ab059a27806172c59f89961d4dcb13c030b96278c2cb0bec51b02795fd22c6e54216278c2b13cafe916398bc4b14fb7dc2795fd22c637a79625fff313c594c962dda84b110d2b82795fd22c6842416286b7313c594c96303ff0b1243af9227806172c63934961fbf9313c030b9629f6fcb0d265189e0185cb162ef65872f2fe4924,by decide +kernel⟩
def w2_236 := cut w2_234 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_236 : Block 2 w2_236 :=
  ⟨11,0x89eb2130b35f70a58f15acc4f5909859714762c5916ae09eb2130b3ac5385919b64c4f5909859981a02c6d765e427ac84c2cac2571631485713d6426164b1ad4b13198da27ac84c2c82d419621784713d642616466d94b13509dc27ac84c2c6cc96961e4a6313d6426162e84a4b0b2f25827ac84c2c76e259623761713d64261633975cb0dc82b9209eb2130b2fe91258edc4ac4f590985953af82c60dbe689eb2130b25b0b258aee8dc4f5909859411632c6186b709eb2130b2036f258a2475c4f5909858e26922c4164be09eb2130b22ad7258b676dc4f5909858f635e2c4b890649227ac84c2c9950f9627c36313d6426163cae44b0e594989eb2130b20daa058877c1e44f2bfa458f3c7c2c2fc3ee2795fd22c59cd7960ccc5b13cafe91631fa28b0902b9c827ac84c2caceb19631fa2713d64261646ac80b137dbf89eb2130b25ca0a58b0206e44f2bfa4591b5e22c4463962795fd22c6dfb896172e7f13cafe9163bf1a4b0e23cbc909eb2130b18d59c58662ccc4f578ea58a71b32c23357e09eb2130b1b5d98587ae9dc4f578ea58bb7402c38b11627abc752c52b871616d057484f5909858903b12c1cdda627ac84c2c4d42796110d0784f578ea58709362c18187627abc752c2d33a160a75cf13d06e31612a300b033dfb889eaf1d4b0f5d3c583aad4c4f578ea5864c6d2c1a2b3e27a0dc62c2a78f96091d5b1813d6426162bba38b0c98d989eb2130b11d532584e9cdc4f590985898dca2c2c7ac7227abc752c429831611466713d5e3a9623d9bcb09eeb9c27abc752c378b3960fb16313d06e31617d1f4b05dd5b827abc752c3cab09612492313d06e3161a6370b072a0792489e57f48b10ef8458269bac4f00c2e5867cfb2c035f6e09e57f48b137dc0583b8b6c4f00c2e587c5ab2c0de40642795fd22c286f21604173313cafe9160eab54aff42d9a2795fd22c2da0b1606b97b13cafe916114668b009525b09e0185cb06237457f07b0c4f00c2e581ae5f2bed181e89e0185cb07716e57fb10fc4f00c2e58255ef2bf267b6c09e57f48b0dfaf458255eec4f2bfa4584f75d2c0795ae2795fd22c2ce10960a5e1f13c594c96127cc0b0333ad9227806172c281d7960165af13c030b960bf1f4afdebcb89e0185cb07441457f9dd2e4904f5909858eeed72c47b37627abc752c67c6c9621798f13d5e3a962e671cb0dfaf3a09eb2130b2055ea58a3a46c4f578ea58e36812c4d155627abc752c66c4696210b87484f5909858b90312c319f1e27ac84c2c6186b961b5dc384f578ea58998da2c2ce10627abc752c41c2e9614dce313d06e3161cf0f0b0874b1889eaf1d4b14748e5863fe5c4f578ea588da5a2c2ed95627a0dc62c3ef4e96137abb1813d64261635bcb8b11b4b389eb2130b16e2d858779fdc4f5909858c10a82c40dc6f227abc752c56d5b961b8aab13d5e3a962de8b0b0f08e5c27abc752c4bdad1619f87313d06e316220004b0b040b827abc752c50dae961c803f13d06e3162481a0b0c48bb92489e57f48b16040e58503aec4f00c2e5890a612c18486609e57f48b1882765864aa8c4f00c2e58a4b212c228cc642795fd22c3d057160e882713cafe91618ff98b067a8589e2ca64b0a86b45823ff6c44f2bfa458842e22c2234c62795fd22c37155960f87f713c594c96179a10b05ca2d8c27806172c2d3d596069c7313c030b96111a64b00897ba27806172c32554960931d313c030b9613a89cb01d54fb02795fd22c4720d1613a89b13cafe916261154b0b196dc2795fd22c3c239961216e313c594c961a22c0b07126d82795fd22c4129e9614a1d313c594c961ca778b0858af9227806172c3c6d5160bc33313c030b961632dcb031f2389e0185cb0c5c92582337be4924,by decide +kernel⟩
theorem r2_234 : Covered 2 w2_234 := .branch w2_234 2 r2_235.cover r2_236.cover
def w2_237 := cut w2_233 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_237 : Block 2 w2_237 :=
  ⟨6,0x113d642616a0aa70b2c491d89eb2130b40d72a590a727c4f590985a2c9f72c9950f7227ac84c2cf06199638f8bb13d64261681b770b218909c27ac84c2cc4f4a9632cd4313cafe91652ccc0b117847827ac84c2cd8482163cf1ef13cafe9165c8ec0b1697159209eb2130b59515a59b0903c4f590985a519112caceb1627ac84c2d3ac8616600483913d6426168b00c4b26763b89eb2130b4a06be595a226e13d64261675901cb236bc389e57f48b33096458dcb1ac13d6426167ebf20b283f5d89e57f48b37acc05903afdc92,by decide +kernel⟩
theorem r2_233 : Covered 2 w2_233 := .branch w2_233 1 r2_234 r2_237.cover
def w2_238 := cut w2_232 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_238 : Block 2 w2_238 :=
  ⟨6,0x113d642616ddf6f8b3109c389eb2130b779b0e59d629be13d642616b3182cb2ab04f89eb2130b4a35a2593052bc4f5909859d4d512c6bf4d627ac84c2cfd87d96401c27904f590985b137072cd203ee27ac84c2d4d1a7165fd22313d64261688153cb24ff6f89eb2130b4894ec594e8cfe49,by decide +kernel⟩
theorem r2_232 : Covered 2 w2_232 := .branch w2_232 0 r2_233 r2_238.cover
theorem r2_220 : Covered 2 w2_220 := .branch w2_220 2 r2_221 r2_232
def w2_239 := cut w2_219 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_239 : Block 2 w2_239 :=
  ⟨7,0x113d64261742b508b5c7f1189eb2130b8c947e5a36fcfd13d642616f5a99cb3d34f589eb2130b834ada5a36207e13d642616cb5f5cb37361d89eb2130b56467e5992d55c4f590985a5cbee2c9dc9ee827ac84c2db9a179681b76f13d642616be5a48b3c0d2189eb2130b54a098598a443d2413d642617608150b6e685d89eb2130b9bf84e5aca8acd13d6426171699bcb4fd90f89eb2130b92dd285ac3b3fe13d642616ed5730b4a06bd89eb2130b679d4859d516ec13d642616fcf770b52b9bf89eb2130b6f99525a1c20bc92,by decide +kernel⟩
theorem r2_219 : Covered 2 w2_219 := .branch w2_219 1 r2_220 r2_239.cover
theorem r2_201 : Covered 2 w2_201 := .branch w2_201 0 r2_202 r2_219
theorem r2_151 : Covered 2 w2_151 := .branch w2_151 2 r2_152 r2_201
def w2_240 := cut w2_150 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_240 : Block 2 w2_240 :=
  ⟨7,0x44f590985ffb7722df4c30627ac84c2f2933316e3d0af13d64261758e5acb52bffd827ac84c2f60ee1170695b313d642617760e68b64d98d92276af372edb18196bbcc7b1362cf09730cb18b3e39278276af372f140da16df45031362cf0974e8e50b50ab6d909dabcdcb8e3a305a4542dc4ed5e6e5bcd2452cccc91e89b16784b6fa2825946c4cc4d8b3c25ad77cb2c4cfa168276af372e75daf96b5df2b13b579b9712c56cb46062ba26c59e12dfe27b1677b34f1362cf096d6b820b26d02da4827ac84c0000000973aed7b13d642600000004b751ac789eb213000000025c1cb30e44ed5e6e00000012dfe27ae26c59e12ed1c2e16c2810b04ed5e6e00000012dc02e2709dabcdcbaaf83c5b5ae07c4ed5e6e5cbb0502d5be4e689b16784b8daeea59c3c12c13b579b80000004b661ed789b16784b9a22a45a42545c92,by decide +kernel⟩
theorem r2_150 : Covered 2 w2_150 := .branch w2_150 1 r2_151 r2_240.cover
theorem r2_114 : Covered 2 w2_114 := .branch w2_114 0 r2_115 r2_150
def w2_241 := cut w2_113 2 true
def w2_242 := cut w2_241 0 false
def w2_243 := cut w2_242 1 false
def w2_244 := cut w2_243 2 false
def w2_245 := cut w2_244 0 false
def w2_246 := cut w2_245 1 false
def w2_247 := cut w2_246 2 false
def w2_248 := cut w2_247 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_248 : Block 2 w2_248 :=
  ⟨9,0x89228f84a77b55e526d224c49147c2532d7a0290741de248a3e129b0ae714914aa79122596214c01e38a3c1cc58912cb10a6692445217c5ce122596214a8c524a303aef8912cb10a5afbd051b96ece412451f095082ee8a5afbcf89228f84a7283d0527aa6bc49147c253c5c2729577ddf2244b2c429b3c4914935e63122596214e65864a5040abc244b2c42985c1e147bf5eb122596214cf8208a44a2bfc909228f84a59ff4e51f5916c48d5032528aafe28d7ae9609228f84a609196522c761c48d503252bfb6b28f35d2e4248a3e12938fb4147179d312451f09490b0a8a32c367a246a81929163b1145fe5a7123540c947f49c0a29f5bba09228f84a54e73251fd26fc49147c252785eb28e6db26891aa064a4c45e651b74f8c48d5032521855c28c3e17e246a81929199ce1468d6d3924489658852452aa28b4762e242c3bd28ffb5314488fb304896588527aa6c28d0616e242c3bd291aae39456a3d7212259621479ae98a2721218912cb10a3373265109034c489658851b74f92892b8e72242c3bd28d0617143c8f9712161de9455523ca184367890b0ef4a2e278250dec7be4122596214873a8ca2e27818912cb10a3a574a5141933c489658851edd9d28aeb4272242c3bd28ebb51944abb0f12161de946338cca1f64d9890b0ef4a3507d2511738ee49049147c25337fb429311796246a8192979cc114873a8b049147c2536a49e294b603e246a81929932c014947c1b212451f094b6d5a8a46673789228f84a5257ba5204232c49147c252acd38290f74c72246a819294b604147b7673123540c949374e4a37d501891aa064a4d047051d9a9de412451f094c39450a4d046f89228f84a58d40c523965cc49147c252e024b2929cc372246a819296516e1488ce53123540c94a08a90a3e8c23891aa064a537d00520ece5e49122596214abbef0a3aed45890b0ef4a4d44ba5191aeec122596214b88b60a419cc5890b0ef4a53b94451c7a16c848965885251f0728d41f46244b2c42904575945e3c5312259621488ce54a3285ddc890b0ef4a419cc6516267bc485877a51c34ee28997f4e242c3bd28ef0a414539e1b9048965885285d1028ef0a3e244b2c4291ebd1946bc86312259621495dc74a393935c890b0ef4a4827585198b4dc485877a51f88ff28b4d366242c3bd290960d9461228f9249,by decide +kernel⟩
def w2_249 := cut w2_247 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_249 : Block 2 w2_249 :=
  ⟨9,0x2250d6862a669b994e0b5df1286b43150fe3eca64a21389435a18a8e359c5359dfee44995ec45445e17297c391624caf6229db7be94a6903312657b114fa7da0a59ff4dc8250d6862a966ce94fa7d9f1286b431528abcca71b16589435a18a9a534053c0161e44995ec454a738929b0ae6e24caf622a0deb914c1232b12657b115132750a66ff67c909435a18a7c5b9e530c0aac49d7ed4539e7b6296362f609435a18a82b482534114dc49d7ed453d1b43297e22ce4250d68629c2d4d94b733a31286b4314d5b7e8a55ae31a24ebf6a29a08a714a5dbb31275fb514c48c38a4cfed1a09435a18a772382531230dc4a1ad0c538aa8329719626893afda8a6e9f4c52cd474c49d7ed453466d4294f141e9224caf6229aceff94a05163125532094c54294a477131824caf6229c6c5994adcedf125532094d24a2ca4e3ecf90932bd88a5f88b45251d31c4995ec452cd47529111fa6892a9904a56e770520bfb6c4954c82528822a28ee25d6824caf6229984f794a208a712657b114c07e10a4b1d15a24aa641297604b1490b0a7125532094af5230a426dafa48250d6862a23a7014dd3e971275fb51500f394a6613dd8250d6862a3bef294e9efb71275fb5150d334ca6c7ab1909435a18a7d6de253466d3c4a1ad0c53bd503298bdff6893afda8a74f7dc5301f83c49d7ed453798762969988e8250d6862a0e53114de61d71286b4314fbb6c8a696603a24ebf6a29ecb2e94cd614b1275fb514eae0b8a60e299a48932bd88a7802c452ec095c4954c82537c25229539cc60932bd88a7e3088531fb2cc4954c8253ae032296dab4e424caf6229b1eac94af522f12657b114cd614ca51cceda24aa641298fd96949e17ab125532094bc5250a492c5da0932bd88a72bda252f1493c4995ec45367f1f29615fb6892a9904a6a477252acd37c4954c82530adca293f17ee24aa641299213f14a60a179249,by decide +kernel⟩
theorem r2_247 : Covered 2 w2_247 := .branch w2_247 0 r2_248.cover r2_249.cover
def w2_250 := cut w2_246 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_250 : Block 2 w2_250 :=
  ⟨9,0x44a1ad0c5400ada29535dae250d68629b5e36149187ef1286b4314e89cd4a4ff4a3c8932bd88a6eb924521894fc4995ec452df87b28dbc16e24caf62298b91a147c8043904a1ad0c546931c298b919e250d68629ebfb494adfdc71286b4315031508a5de333c8932bd88a7c0364528ae48c4995ec4534d91e2915a40624caf6229c16bc1498d6ff921286b4314c31530a4584c9893afda8a58c36a51e4f9bc1286b4314d0ed34a4cbd39893afda8a5fbe7e521f39ec84a1ad0c52ac5c328fdbe96250d686293e1691472ac5f449d7ed45265e9d28da194624ebf6a291acef1460d22341286b4314b91c54a46b3bb89435a18a5693ae52052fdd1275fb514a79e40a3dda19893afda8a4dd12051be453d244995ec4527fa5228cec72e24aa641291c78e1455790b04995ec452b7f7228ec260e24aa6412938def14644813212657b11487ce7ca2d95198932bd88a3dda1a513ba01d125532094761308a249bf7892a9904a34f8ac50f3b7fd04995ec4525844028d3e2ae24caf6229141bc145dc6fb44954c825211d1e28b03dc624aa64128f0d44144becf74904a1ad0c5379e90294f3c7e24ebf6a299a4f7949610ff04a1ad0c53aef53296aebfe24ebf6a29b510194a406ff21286b4314c6d604a4dd11f89435a18a5d7bc0523e774d1275fb514b57600a4506ef893afda8a54c85251f8090d04a1ad0c535114429532146250d6862990f96949da2f7449d7ed4530c0ab2930356e24ebf6a296e674948c260b4912657b114bbc668a423a3b892a9904a552b1651cb227c12657b114c94428a494473892a9904a5bf8c65203eedc84995ec452901c028f0d43e24caf622930357146c573f44954c82524a23a28cd6df624aa641290d2b3945a9cbb412657b114b1b17ca434acd8932bd88a52edda51ea675d125532094a05164a3a80a7892a9904a4a3a6451a3f97d24912451f094ac88c4a312ef589228f84a5d3f1851c4329e12451f0949495c4a24fd7d89228f84a515c925163664e44896588522472e287cb086244b2c4292e9d5944d46178489658851c432a284bac56244b2c428fedab1434f4ab9049147c25320a0928fedaae248a3e129ab0f3148d80f7849147c252c241a28ced2ce248a3e1297c3919475ab839122596214a53440a2df2718912cb10a59673851a8d6be1225962148d80f8a21e1b38912cb10a4da44a51490dce4849147c251f20112886fd46246a81928d56951431745b049147c2522b48128a4daf6246a81928f24ab1440833b212451f094644814a1b9add89228f84a2c0f7250ab8fad123540c94526d7ca1291c7891aa064a231e5a5063270d049147c251cb228288c7966248a3e128cd6df943a031b448d5032518435728689586246a81928a9e8a942809674912259621458d994a0fad0b890b0ef4a2377785034bf1c122596214676968a17449d890b0ef4a2acf0e5071fd9c8489658851020cf28260296244b2c4286895894069f6f4485877a50ba24f28019dbe242c3bd284491f13f464d341225962144f42a8a11247b8912cb10a2191125057ff0d12161de943d6868a081b9f890b0ef4a18a026500f983d2412451f09498d700a3086ad891aa064a43a464513d0a9c12451f094a69034a37afa7891aa064a4a90005176ce9c849147c25203eee28a9e8a6248a3e128ea02a1448d29b448d503251bd7d428864446246a81928c6bb61436f8db412451f0948ee264a31aed789228f84a417f6e515d4dfd123540c947d645ca28d55f891aa064a38bcea511664bd24489658851d6ae1287ad0ce242c3bd28c7fe3142b7e8b04896588520e83c2897f156242c3bd28e425d143a2e4721225962145db3a8a18a0258912cb10a28d56050943d7d12161de944bf8aca0fa761890b0ef4a1ff430504c583d0489658851af5d3287fd0be244b2c428bfcb51433cf5f4485877a5168ec6285c2d06242c3bd289c8489421f5f34924,by decide +kernel⟩
theorem r2_246 : Covered 2 w2_246 := .branch w2_246 2 r2_247 r2_250.cover
def w2_251 := cut w2_245 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_251 : Block 2 w2_251 :=
  ⟨7,0x2250d6862aba3cf14f1562712657b1153acc20a67111d8250d6862aebd3d150c614312657b1155405aca74d169909435a18a9773065306cd7c4995ec45431851293c8dbe09435a18aa42d745375c91c4995ec454991b72974fc5e489228f84a8c20b652aacafc489658853d5f7b290e0e6609228f84a98f52e531aa93c4896588543e5e62946ee8e4248a3e129d345a947a9d5f122596214c6aa50a3778458912cb10a5786cc515ad93d049147c2540fea2292e9d56244b2c429c2eb1148bbe9b122596214ca32b4a39f19ba48250d6862b1b3d1152646db12657b1156c2564a81fd438250d6862b4885d151d30bb84a1ad0c5582d2729f00d8e24caf622a7e1c594d5879704a1ad0c55dfe7a2a22f0b624caf622aad7c314ef6abb2449147c25529d9929c2eb0e244b2c42a5122694beb773049147c25587b1529f637de244b2c42a80e3694d8cf6f212451f0951d30bca5967378912cb10a7d8df8523f6b8c12451f095354c7ca6692438912cb10a89d26452aa956c92,by decide +kernel⟩
theorem r2_245 : Covered 2 w2_245 := .branch w2_245 1 r2_246 r2_251.cover
def w2_252 := cut w2_244 0 true
def w2_253 := cut w2_252 1 false
def w2_254 := cut w2_253 2 false
def w2_255 := cut w2_254 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_255 : Block 2 w2_255 :=
  ⟨9,0x44b2fa8255d94662a4a74d62597d412aa70a2150dfc0312cbea0955f9d90a8d5e63c89546aa4aaa75b4540c541c4aa355254c743429d77a962551aa92a7c40d14f8b73b904b2fa8256358ea2a7c40ce2597d412ad6e1b9527362f12cbea09576ffc8a99b48bc89546aa4ab634165471acdc4aa35525528a822a0ad2062551aa92aabdd11511d37f9212cbea0953c8914a83d9eb895d2034a95d50853da764c12cbea09548cac4a8a4155895d2034a9c03c2540e244c84b2fa825495b7829f7fdee2597d412a26f3794f0421f12cbea09519d480a7b63fdc895d2034a8a415653ab892c4ae901a54238c929be3dee82597d412a63b221508e32312cbea095201d68a7e9dd98965f504a932a48540e758e44ae901a548427e29efc696257480d2a1e74794ec358f12ba40695157f78a7952cbc922551aa92a3579914e578ab1297a709509c134a6a228782551aa92a4e6c614f281031297a70951656b4a70b535909546aa4a81c48a5366db8c4aa355253df8d3299bd9fe894bd384a7940825321f2cc4a5e9c2539b53a2979585682551aa92a2059494e6d4e712a8d5495049c10a6d9063a252f4e129fe82094d5b7e71297a7094f3aa44a64fea7a482597d412aa98d6952109f712ba40695441edca88165182597d412ac0fb7952d4a9712ba406954ff0eca8e449190965f504a9efefa5455fddc4b2fa8254b1e852a13da4e2597d412a651c215102b1f912ba406952d4a98a824e07895d2034a8dd97e53e40e6c4ae901a548753629fe9f7720965f504aa4eeb65487535c4b2fa8254e24282a2caebe2597d412a7d03b951c720f912ba40695394564a8886bd895d2034a93f29a5416282c4ae901a54b79092a1765572489546aa4a99b48c53fd040c4a5e9c2548a95429dc8e0609546aa4a9fab2a542ee62c4a5e9c254bab7a29f5b78642551aa92a3912494f3aa4312a8d5495110d7ca7405cda252f4e12a1773194e2aa0b1297a70950037e4a6b828ba09546aa4a944fb85400df8c4aa3552545caee29e95cce2551aa92a3a70e14fae51391297a709517eb80a77aa05894bd384a863f54538f11bd249,by decide +kernel⟩
def w2_256 := cut w2_254 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_256 : Block 2 w2_256 :=
  ⟨9,0x44c5488456e1e3e2ad1b356262a4422b2c8a09551cc0f131522115a1f134aaf0e3dc8977ff84acbc056551c9a0c4bbffc255d40412a60019e25dffe12b01c62153c8913904c54884573ae432b01c61e262a4422b5ab34156a2713131522115b87f14abaf655c8977ff84ad71498557e763c4bbffc256320282a91958625dffe12b2fb511554c6b3921315221157f775caa5bdc1898136f0ab7687a54ea7d4c1315221158b4b7caabecab898136f0abd601e551c649c84c5488455a22d52a7fbf0e262a4422aadced95343bc71315221155d09e0a9d4423c898136f0aabecac54bbf4dc4c09b7855188672a46a69e2604dbc2a98a409529ae07904c5488455d21ed2a98a406262a4422ac635b9540c303131522115691a78aa37611c898136f0ab1f89854ee2f8c4c09b785549c382a5fedc62604dbc2ab0fc815362e079244bbffc2557871f2a53694e25bba752a9ab3b9518bb8704bbffc255a89c52a6c954e25bba752ab2ffd95256ddf212efff095471928a8f06318977ff84a9aa6ba544970fc4bbffc254ee2f92a318a7f225bba752a6c955150d0cff12ddd3a95246ad4a80ab45896ee9d4a955bb0541f37be412efff095534ca0a955baf8977ff84aa0dc58547c713c4bbffc2551f4fa2a4ac31f225bba752a8533d1519d47f12ddd3a9530f230a8719a3896ee9d4a9b8dac54521ace4904c54884565b6d62ac7e25e2604dbc2b0cd5c95534c9f04c5488456889ee2adf87be2604dbc2b23a37155f3a8f2131522115803f48aac3f1f898a9108ab7846c55340eec4c5488455d39822aa613cf22604dbc2adf87c1547d3e713026de155e7a4ca9e29c5898136f0ab2328855099e2e41315221158bb2e4ab23287898a9108abd59185563fafc4c548845601b572abdc4cf22604dbc2af6a471553d61f13026de156a3eb4aa43511898136f0ab803a655396dae4912efff09575ecacaa14cf3896ee9d4ab2b04e54c7643c12efff095816e18aa7519f896ee9d4ab87e6254f7f7cc84bbffc2557cea42a6e36ae25dffe12a9bbb6152b951312efff09553d620a98db7dc896ee9d4aa751a05499523c4b774ea54f4cbd2a35909e25bba752a867241520f833904bbffc255ab8f32a86723e25dffe12ab37aa9537c75f12efff0955f9364a9ee331c896ee9d4aad33c454ca383c4b774ea5524b7e2a4e2cfe25bba752a9e232952d234b9249,by decide +kernel⟩
theorem r2_254 : Covered 2 w2_254 := .branch w2_254 0 r2_255.cover r2_256.cover
def w2_257 := cut w2_253 2 true
def w2_258 := cut w2_257 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_258 : Block 2 w2_258 :=
  ⟨8,0x44b2fa825513ba629e015d62597d412a40bbe94d81d1312cbea0952d93d8a730239c89546aa4a9155025333ecec4aa355253f71612969e26e2551aa92a166b594c3152f904b2fa825578b332a166b562597d412a7502214f3a0c312cbea095472684a80797bc89546aa4a9e2c7c53a2734c4aa3552546171629a1da662551aa92a4a74d94de7a3f9212cbea09508b7a8a68cd6f895d2034a7bb2c2530036dc12cbea0951618fca6fc883895d2034a8272225338890c84b2fa8253c3c2d298b1b5e2597d4129ca01e14b9782344ae901a537e4422967f2c6257480d29a734c94a7dca3412cbea094fe7de0a69cd318965f504a795212531e6dfd12ba40694ed3bf4a611255895d2034a70adc652d87afd244aa3552539811d295ce256252f4e129a928b949cc52704aa355253ce8312979488e252f4e129c49ce14ab170b212a8d5494ce2244a512acd89546aa4a6112565258c63d1297a7094bca448a485123894bd384a584fd45211db5d04aa3552536fac729613f4e2551aa929a007d94a4929f44a5e9c2532a2d0293e168e252f4e1297d3a71492f70f4904b2fa82548cc4529da77e6257480d2a2432a14dbeb1b04b2fa8254c003429f53926257480d2a3e0b394e9693b212cbea0950bc12ca70adc58965f504a7ffe985355cbdd12ba40694fa9c94a6801f5895d2034a77690a5310520d04b2fa825462ee229dda4262597d412a1a1a014e2ff8344ae901a541ecf629bb304e257480d29f7fdf14d1beef4912a8d549500f2f8a65459f894bd384a77defc52e4714c12a8d54950dfc04a6c1387894bd384a7e71f6531b580c84aa355253a5a4f297d3a6e2551aa929bb30514b2a6e344a5e9c253609c4295a4eb6252f4e129989ea14a12a07412a8d5494f69d94a6627a789546aa4a7571265301bd6d1297a7094e578aca5d7bbf894bd384a6cdb7252bc42ed249,by decide +kernel⟩
def w2_259 := cut w2_257 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_259 : Block 2 w2_259 :=
  ⟨9,0x2262a4422af86319535765313152211588cb38aa15db5c262a4422ac9bcb151dbec713152211571a1c8a95979bc8977ff84ab37cc4544b79dc4bbffc2550aedb29f6183625dffe12a9f6f79508b7a7904c548845684af52a9f6f76262a4422afc3c49538564f1315221158a5444aa29a79c8977ff84abfe42654b64f5c4bbffc25571b0d2a2c31f625dffe12ad1b3595233113921315221154d6b9ca8b9b77898136f0a9e2a6254179acc1315221155a5924a925ab9898136f0aa4af80544e0b6c84c5488454d764c2a168ad6262a4422a46a3c94ff4bc71315221152a0404a83151fc898136f0a925aba53e7b98c4c09b78544863929dbdbd62604dbc2a31b3894f4db6f904c54884550bc4a2a31b386262a4422a61479950cf60f131522115373158a89d7abc898136f0a98f53a541e823c4c09b78547e20d29f76c562604dbc2a4c48995027e4b9244bbffc254acbce29e90e9e25bba752a33f5b14e318bb04bbffc254e15942a04828e25bba752a4e7df14f0f0b3212efff0951382dca74440f8977ff84a83d048537202dd12ddd3a95024148a6b894b896ee9d4a7b2c24532c109d04bbffc2548354429ecb08e25dffe12a1cbb794ea672312efff095150878a789f17c896ee9d4a87d870539403bc4b774ea540f77029b211e692098a9108ab37f8454c7a9cc4c09b78555884c2a41aa1e098a9108ab9af1454fb5b5c4c09b78558a70e2a5bbc7e4262a4422a9f81d1526244b1315221153dacc4a8d2b17898a9108aa20b145483ab0e44c09b7854fb5b62a2a10ee2604dbc2a595c5150933df13026de153325e8a87eb87c8262a4422ab892b153325e71315221154a6daca93b68f898a9108aa859b054b775be44c09b78552dee12a444e162604dbc2a73175951667ef13026de153fdf88a8e7355c9225dffe12a8a69e950fb0df12ddd3a95343a40a7f3eef825dffe12aa3982151cd70712ddd3a9540ed98a85e09590977ff84a96ef20540f76fc4bbffc2546e83829f0052625dffe12a444e194feb477912ddd3a951cd708a795211896ee9d4a888cbe539b093d04bbffc254ea7d52a2232f625dffe12a51364950553f712efff0952efd38a85f097c896ee9d4a94da5453fff4bc4b774ea545e6ff29e8625e25bba752a3c18c94facd039249,by decide +kernel⟩
theorem r2_257 : Covered 2 w2_257 := .branch w2_257 0 r2_258.cover r2_259.cover
theorem r2_253 : Covered 2 w2_253 := .branch w2_253 2 r2_254 r2_257
def w2_260 := cut w2_252 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_260 : Block 2 w2_260 :=
  ⟨6,0x44c548845790ee92af7b6fe25dffe12b858e21559913304c5488457ed6b92b2a3d7625dffe12bb49f3157344632131522115b6c108aa686c38977ff84aca8f5e54aa3ffc131522115ce7fc0ab37cc38977ff84ad6a4925513ba5c912cbea095a11b90a9b869389546aa4abf9c6854513bec12cbea095b90e88aa898cd89546aa4acbcbb254bb982c84b2fa8255cd1192a0faed62551aa92aa263394e4e36704b2fa82562f6ec2a4554062551aa92ad46e195002b6724131522116116eb0ac5edd7898a9108b133e86568d776e131522115e52f14abfe4258977ff84ae230aa5578b32c131522115fad53cacbc0558977ff84aed36d055d9465c912cbea095cff080aa42d738965f504af2e3e25582d26e12cbea095a35ddca9e2c7b89546aa4ac11232546931bc12cbea095b9d160aaa75b389546aa4acc801c54cd372c92,by decide +kernel⟩
theorem r2_252 : Covered 2 w2_252 := .branch w2_252 1 r2_253 r2_260.cover
theorem r2_244 : Covered 2 w2_244 := .branch w2_244 0 r2_245 r2_252
def w2_261 := cut w2_243 2 true
def w2_262 := cut w2_261 0 false
def w2_263 := cut w2_262 1 false
def w2_264 := cut w2_263 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_264 : Block 2 w2_264 :=
  ⟨9,0x89435a18a64366451b74fac4a1ad0c528528328a9d9f6250d686296050d94648c4f912657b114a4c244a24a5778932bd88a3ea11450c10c3c4995ec4523180028804937209435a18a7271b452317ffc4a1ad0c52fae1f28e7b4fe250d6862999f679482d8af912657b114c1b360a342c5b8932bd88a4d9746513ecfdc4995ec452a6bb628bde49f24250d686291166f944e2e771275fb51476a7e8a1df0d18250d686292f82c945dde271275fb51485d5dca25d943909435a18a37fcc850d43cdc49d7ed4517778a2845633e09435a18a3f9bbc5145af5c4a1ad0c51cb9552889e10e893afda8a369e4250cad24c912657b114648c50a14c21b892a9904a293046505c589c12657b11473da80a1cbb43892a9904a30e79c509ca88c84995ec4512eca22820866624aa6412872ed113fdc3ef04995ec4516cc632840d00e24aa64128922ce940e0adf241286b4314a6804ca369e41893afda8a4a5a24516cc62c1286b4314b4f138a3e254f893afda8a51a22251a97f3c84a1ad0c523896928c1c51e250d6862903d6a14547fbf449d7ed451f12a8289d9f5624ebf6a28e0116144264df41286b43149cc528a38045789435a18a485124518ef7fd1275fb5148b0994a2f0b15893afda8a3f6fa651470ecd244995ec4520b62c28922ce624aa64128e1dac1436eb2f04995ec452461fc28b0ca2e24aa64128ff78314465a6f212657b1146a5fd0a1e56478932bd88a2f0b1650c0e6ad125532094586518a153c95892a9904a2609d25077f85d04995ec451e4f9c2898274624caf6228da194943fb94b44954c82519d8e62874022624aa64128b6546942d9ebf492449147c252036692849014e248a3e128b1f51140b56fb12451f0946858b8a0dbdd9c8912cb10a26a2404ffdd18c48965885172c96281f530f0912cb10a1a39464f98a02c4896588511047d27ed21df209228f84a47dbc2511047cc49147c252791b828a6c01709228f84a3bb34c50ad34ac49147c252189502875991f2244b2c428d79f3941f8b1f1225962147a9d60a178d27c244b2c428a6c019406a573122596214625deca0b3367c909228f84a20124e50125d2c48d503250b761527e40f4609228f84a27d9fc505334cc48d503250f62292804bf664248a3e1284e54493eb33a7123540c9414cd349ec49298248a3e1286dd6613fb9cf7123540c9424afa09fae1d5891aa064a0c1ab24fa4791d244896588506deed27bece06242c3bd28121d313ccb55b0489658850ad34b27dfc306242c3bd283202f13dd52872122596214025fb49e2efe9890b0ef49f7f0c24ecc702c1225962141263bc9f19e678912cb10a02f0964f5a3a9d12161de940007649e85285890b0ef49f9be324f0fb81d2412451f0945ef250a1257cf891aa064a2673b050498eec12451f0946de0b8a1a1fdb891aa064a2dfad85088538c849147c2511969c28306ac6248a3e12874022940bb1ff448d503250d0fee280bc256246a819284fbcb13f9555b412451f09455790ca13ef2b89228f84a249bf8506dcfad123540c94437ea4a0ad5b3891aa064a1b9ade5024e32d24489658850eb32428000ec6242c3bd285143793ed9a83048965885127ebf281fb3b6242c3bd286fe1093fd8e8721225962142214e49f9be318912cb10a0ad5b44f9ba03d12161de940fd9dc9f0837b890b0ef4a01b4144f51a80d0489658850c5d172806d04e244b2c4284a47213f6ed3f4485877a507d68627e228fe242c3bd282602993e491334924,by decide +kernel⟩
def w2_265 := cut w2_263 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_265 : Block 2 w2_265 :=
  ⟨8,0x44a1ad0c522f4cb2859c0a6250d68628c557214132d471286b431472ce28a120e61c8932bd88a339406501d1c2c4995ec450f66e527dadebe24caf62289c03913fea593904a1ad0c52aafe1289c038e250d68629053c09434b6631286b4314921c44a227db3c8932bd88a434b5a50a3cb8c4995ec4517850b281f098624caf6228dba7d94200e2b921286b4314494f889fca9dd89435a18a2cd2505074aecc49d7ed4511cd782814effe4250d686285f9c613f23d2b1275fb5141d2bb49efa9b18250d6862880aca140372db1275fb5142dd66c9f8567f9224caf62284839893d3707f12657b11434b6649fbd979892a9904a1113044f9371ec84995ec45029e002798af6e24aa64127ef65e93b94a1b04995ec4506d16527bbab1624aa641281147493caec6f241286b431469a634a16eb35893afda8a2bac86506d164c1286b4314795574a1f1621893afda8a3394ac50aef6dc84a1ad0c51422882828a32e24ebf6a287c5889401af0f04a1ad0c5181ab52849b54624ebf6a289c5cf14125adb244995ec45113eda2811474624aa64128651a413f5f08f04995ec45153b3f28327c9e24aa64128854079406ae07212657b1142bbdb89f77d99892a9904a0c9f284f70d7dc12657b1143be1a49ffe501892a9904a14c21c4fb4a02c92449147c25108ecf27c2d0d6248a3e1283090213c76b2712451f09428f2e49ec7495c8912cb10a0e86084eed0e6c48965884fcac1027423f86244b2c4280741793b2e6bf9049147c25188b8428074176248a3e1287291913ea0ef712451f094494af09fd6ee7c8912cb10a1ec2784f782a4c48965885050ec82788a876244b2c4284901513d5698f9212451f093fea5949d6a2fb89228f84a07c2624f47d1bc48d50324ff349b277df5864248a3e127c9b8f93a62a67123540c93d1f4709c97c438248a3e127ebe1213b7f183123540c93e32c2c9d2725b92244b2c427b1d259386d33f122596213ea0ef89d5f7ab890b0ef49eb9d224e63482c848965884efbeb126ff68ae242c3bd2757deb136c5db7048965884f4159c27238bce242c3bd277ade7937e94f32412451f094200e2c9f19615891aa064a06bf364f4159bc12451f0943043109fa0659891aa064a0eeaa84f85692c849147c2501ab822792be66246a81927e819693b676d7049147c2505c58a27b4e9a6246a81928092e993c7b0472448965884feb774277ade76242c3bd27d058713aa766f04896588502d5bf279d2d5e242c3bd27f18fd93bbc1c32122596213e15a4c9d1be61890b0ef49e74b584e41c35c122596213f207a49da6d25890b0ef49efb3824e87cafc924,by decide +kernel⟩
theorem r2_263 : Covered 2 w2_263 := .branch w2_263 2 r2_264.cover r2_265.cover
def w2_266 := cut w2_262 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_266 : Block 2 w2_266 :=
  ⟨7,0x44a1ad0c53b9fc528f22b0e24caf622994a5d9453e61704a1ad0c542fb5829320c6624caf6229d07a194745bb721286b4314bd70b0a2336998932bd88a4c831a5083df6c1286b4314db9c3ca3394058932bd88a5bd8625108ecec912451f094a5e854a173a058912cb10a409f585022faac12451f094c44feca27b8458912cb10a5012bc50a9101c849147c251d16ee27f67c36244b2c4289ee1193ef12bb12259621436513c9ea9f93a09228f84a49c3845074303c489658851bc79b28220456244b2c428acc8393f799c74904a1ad0c54a09e2296f618624caf622a09dea1493870704a1ad0c550cd5929aa3bee24caf622a40e3914b1710321286b4314f88e4ca434b598932bd88a6a8efc5188b83c1286b4315144efca5261218932bd88a78ab145203668c912451f094e17be0a378f358912cb10a5ee65c5129d95c12451f094fd746ca46c3718912cb10a6d1e6c51a57c3c849147c252c5c41287b09de244b2c4291b0dc94319b43122596214752e94a0c4d59a09228f84a67111e5172c95c489658852aacb028a1cf56244b2c4292573294384bc3492,by decide +kernel⟩
theorem r2_262 : Covered 2 w2_262 := .branch w2_262 1 r2_263 r2_266.cover
def w2_267 := cut w2_261 0 true
def w2_268 := cut w2_267 1 false
def w2_269 := cut w2_268 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_269 : Block 2 w2_269 :=
  ⟨10,0x44c548845552d2929faef76262a4422a5df0094e50c8b1315221153ce0bca79d5f7c8977ff84a98fe985367b63c4bbffc2542fa502982c93625dffe12a341c694d042af904c5488455889ca2a341c66262a4422adea0f9527e79384c548845529faf2a03fc36262a4422aafa5f1510040f912efff0954d0d88a7b7f7b8977ff84a93f3ca537b4a7c4bbffc254d5d9529da2adf24262a4422a2dae094de4a7313026de15054934a663fa18262a4422a49d8694ecf8af13026de15137cc8a6da6779098a9108a7f4a6a5347f9ec4c5488453c99cd298b53f6898136f0a767c585300aefc4c09b7853830f529679f468262a4422a19adc94e0c3d313152211500bfdca6a4345a2604dbc29f6b3094cf10b713026de14ef3b6ca616603a48977ff84a79d5f852ea906c4b774ea5387fc7295171f60977ff84a80ff0e532645ac4b774ea53c1c04296f8c46425dffe129b699e14ae48f312efff094cf10b8a50f291a25bba75299322d949c561712ddd3a94bd4dc4a47f53ba0977ff84a74e65c52f5370c4bbffc253769de2962031e896ee9d4a6c183052adebcc4b774ea53300f8293e4e4692098a9108a995b0853ed660c4c09b78548592629d3996e098a9108aa01ac85425b7bc4c09b7854bc06729efff464262a4422a3599f94ef3b6b1315221150ecc38a718a81a2604dbc2a12dbe14dda77713026de14fd664ca68bceba098a9108a943c0e53f5992c4c548845456d8729e2acde262a4422a391a994f85a8f913026de151736f0a75f883898136f0a85a2b6537f688d244bbffc2544010429b060be25bba7529fd28b14c6847304bbffc25476fb229cd03fe25bba752a18d9e94d4f4fb212efff094f7ffa4a6601ef8977ff84a75f88452ff3bbd12ddd3a94e68200a5d284f896ee9d4a6d362a52b8511d04bbffc254179ad29b4d8a625dffe129f3dcc94ce4e4f44b774ea53d21d42991b04e25bba7529d110414bcb2ef49244b2fa82543c26d296c492e2597d4129d13a0949d7d1712cbea094f6fef8a564d5bc89546aa4a75ecde5248710c4aa355253144b228f2aae62551aa929a76519488b37b904b2fa8254aa40029a765162597d412a0a28f14bb693b12cbea09512de78a64f4d5c89546aa4a83ebb652c0a1ac4aa3552538813b292f82c62551aa929e015d94a6804b9212cbea094d042b0a4b5edd895d2034a5f3b485212c97c12cbea094ded2a0a52f57b895d2034a6692d8524fff7c84b2fa8252df1892914a6062597d412956f5e947ddf7b44ae901a5297abe28f07f66257480d2933304946bc42b412cbea094c68474a4ccc118965f504a5d28505234f28d12ba40694b4c8dca43d2a9895d2034a5446cc51ed080d244aa355252b26ae28e52d7e252f4e129355e194606ad304aa355252eda4f29040986252f4e129533a5146ff98f212a8d549493ffe0a2ccc35894bd384a410262511d708c12a8d5494a2fd90a3ad13189546aa4a4b5d6251a4dcbd1297a7094912274a31c7a1894bd384a426c04515c703d2412cbea094ed1570a5a646d895d2034a6dc39c528bf63c12cbea094fb0c1ca61ac3d895d2034a74ce1452c6b1ec84b2fa825353d3f29511b2e2597d412991b05149c49bf44ae901a530d61f292d7586257480d296e68d948a6f53412cbea094e318bca5b9a358965f504a6b894c52ac1f9d12ba40694d19ae0a52c08b895d2034a62c6d8526534ad244aa35525327a6b292244e6252f4e12970797147f377704aa35525360745293fe1ce252f4e1298d1d9148e25a3212a8d5494b1ac7ca426c0389546aa4a52c08c51e2139d1297a70949ff0e8a3972a9894bd384a49df0c519a29ad04aa3552530036e29277c2e2551aa92967f2c948782ab44a5e9c252b9c4b2903d69e252f4e12944ab39475a84f4924,by decide +kernel⟩
def w2_270 := cut w2_268 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_270 : Block 2 w2_270 :=
  ⟨9,0x898a9108a8dfe0453027dec4c5488453d15a1294eebd6262a4422a06e7d94b754b3912efff094f85124a4e09f38977ff84a6826cc520b251c4bbffc2537eabd2925d5872098a9108a9c7830537eabcc4c5488454490a7298dc3fe262a4422a4187494d61eeb912efff09515c100a5dd1098977ff84a775c52528ae6ec4bbffc253f5def29646e9f24262a44229b6fa214a0764b13026de14c97108a4714378262a44229d593294b064c713026de14d8ddd4a4f1c2d9098a9108a61405c521c55ec4c09b7852c193228e96d8e098a9108a68fe68528f459c4c54884531625c292e6a4e898136f0a6000ca5213e15c912efff094b754b4a3de4db896ee9d4a5293fc51a5686c12efff094c6e200a45fda7896ee9d4a5a6afe51e6b67c84bbffc25278e1728c48e0625bba752917f6a144fc62304bbffc252b7d8428e5555e25bba752937b4514604c2b24131522114f9c6b8a6000c9898136f0a73fd6052b7d83c131522115087584a67a6e1898136f0a7b646e52f58a9c84c548845384a3529670cae262a44229a99a194a7025f44c09b78533d3712942e5c62604dbc2985d4b1494e6e74131522114f005d0a61752b898a9108a71e0a452d9f92d13026de14de4a74a587bbf898136f0a68ff3e52920e7d244bbffc253587bb2937b44e25bba7529886641489add304bbffc253943232956cec625bba7529a680f14995be7212efff094bd62a8a415d69896ee9d4a55b3b251c1f86c12efff094cc7f44a4f7a2f8977ff84a6015e05249e25d12ddd3a94baa41ca467079896ee9d4a57247a520174ad24912cbea094d46714a3ba2ff8965f504a5601f0517765bc4b2fa8252ee88528dc7d2f22551aa929607a99452350f12a8d54948778c0a1c52db89546aa4a4bac5851253e1e412cbea094f25414a4bac578965f504a6577ce51f9409c4b2fa825367b64291c1e8f22551aa9299d5231472ce2712a8d5494a6e6eca2cd24f89546aa4a5b124c51a698ce484b2fa82524bab128adb2e6257480d29013a0144447b704b2fa82528ae6f28ce9e3e257480d29211a49454dfc7212cbea09479ada0a1e99ff895d2034a33a79050aa422c12cbea09489add4a26ee4f895d2034a3bb87a50ed702c912a8d54946e3e98a18d263894bd384a2de7bc507bc22c12a8d54947e5028a212fc1894bd384a36015650bf38bc84aa355251537f2282fb756252f4e12884bf09405153f04aa355251948de28519496252f4e128a58a9141627472412cbea094b23750a3bb879895d2034a5015b051948ddc12cbea094c1649ca43a00d895d2034a57bc6851d44fbc84b2fa8252656fa28bc6146257480d290e803944bd25b04b2fa8252a2e3f28dc6266257480d292d7b7945bf4ab244aa355252383d228a58a8e252f4e128f7c5d9440564f04aa35525275f4628c5ae9e252f4e12916e2a94508a1f212a8d54947513f0a1cb193894bd384a316ba8509b8bbc12a8d549484b260a24d3bb894bd384a394b6050dd25fc924,by decide +kernel⟩
theorem r2_268 : Covered 2 w2_268 := .branch w2_268 2 r2_269.cover r2_270.cover
def w2_271 := cut w2_267 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_271 : Block 2 w2_271 :=
  ⟨6,0x44c5488455f32992a168e1e25dffe12ab325014e71b2f04c5488456616442a526c2625dffe12aeb2da9505880321315221154ca674a6cd2ad8977ff84a949b0a52d4e91c13152211568e668a7c28918977ff84aa2f74a53519c4c912cbea095361e50a6157b189546aa4a8936aa52780c4c12cbea0955299c4a70cddd89546aa4a97b0b852f5c2bc84b2fa82541620129211b562551aa929c3377946b9ee304b2fa82548aea729607a962551aa929fe93f948bd32b24131522115b2c170aa2f7498977ff84ac838c4548aea6c131522115cc0ab0ab0bc438977ff84ad514f854faec4c84c54884560fed22a2b81fe25dffe12ac2f1114f2541304c548845677b1e2a63fa5e25dffe12af7b70150f09b3244b2fa8255b7a0c29fe93f62551aa92a9649f94db9c3b04b2fa8256204442a3784f62551aa92acb7f594f88e4b212cbea0953ebb14a67548b89546aa4a8de13e52aafe0c12cbea095599134a75ecdd89546aa4a9b86945321b31c92,by decide +kernel⟩
theorem r2_267 : Covered 2 w2_267 := .branch w2_267 1 r2_268 r2_271.cover
theorem r2_261 : Covered 2 w2_261 := .branch w2_261 0 r2_262 r2_267
theorem r2_243 : Covered 2 w2_243 := .branch w2_243 2 r2_244 r2_261
def w2_272 := cut w2_242 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_272 : Block 2 w2_272 :=
  ⟨8,0x1131522116511b18abcb7fb8965f504b06748054c7188c1315221167fae78ad863eb8965f504b1e8d0455abcd9c84c5488457d6e5d2a926896262a4422b58d2b15186def131522115c749aca9b0f27c8965f504ad863ec5404531c4b2fa825598ae4299fa8be2597d412b03e6214ee7f13904c54884589b4852b03e61e262a4422bc210a155299c3131522115f9ac38ab6f417c8965f504af1c8c054eed25c4b2fa8256724982a17dabe2597d412b6c219152827879244a1ad0c571f75f29d25406248a3e12b03eb5149f972b04a1ad0c57e6d552a48716e248a3e12b6afc094dc942b21286b43156af368a5bfe8589435a18a8f80165218f1ac4a1ad0c54eed26294bd0a72248a3e12a48717146de84f12451f094d6e31ca1dd07389228f84a7a454c5171557e41286b43159f7820a7a454b89435a18aab9d0253113fac4a1ad0c55c660229c2f7bf2248a3e12ab506594ac711b12451f09510fbe0a3dde9189228f84a961f765267854e4904c548845aa88062bc722fe2597d412cd2284959f781f04c548845b427692c2407ee2597d412d220db15cf8dcf213152211653aa3cadb0863898a9108b089e045620443c4c54884589ef872b42371f22597d412c2407f1571980712cbea095ce7538aa19ab18965f504af2e328557479de41315221167c7250af2e327898a9108b28d89a56e43a1d12cbea0963c51a4ad17d438965f504b08a3ce55d7a79d244a1ad0c589d0042ab50656248a3e12bc94409514afab04a1ad0c5942bcb2b188b0e248a3e12c1f2a6154828bf21286b4315cf8dd0a961f7589435a18ac56af253f5d1ac4a1ad0c568bea22a3082d72248a3e12b188b114e6023f12451f095465b50a5b654d89228f84aafac26534a04ee41286b4315fb6908aafac2589435a18add064854c7a96c4a1ad0c57404952a94ecc72248a3e12b736d6951add0b12451f095773ccca76868389228f84ac707b65419d5fe492,by decide +kernel⟩
theorem r2_242 : Covered 2 w2_242 := .branch w2_242 1 r2_243 r2_272.cover
def w2_273 := cut w2_241 0 true
def w2_274 := cut w2_273 1 false
def w2_275 := cut w2_274 2 false
def w2_276 := cut w2_275 0 false
def w2_277 := cut w2_276 1 false
def w2_278 := cut w2_277 2 false
def w2_279 := cut w2_278 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_279 : Block 2 w2_279 :=
  ⟨10,0x11362cf095eeaaa0ad5cb4f89b16784afce32c56dd458e1362cf095d82680ad2a77189a778e0ae3e16a5652ddbc1362cf095e368b0ad88b3589a778e0ae98fa85682682c9133b61f15cdeae4ac52a21899db0f8aec9d605659140e133b61f15b75164ac208ef89940eb4ad3691255cd789c133b61f15c2c84cac807d989940eb4ad931ce55fddd6c904d8b3c2581280a2b85909626c59e12c1e71a15cdfc2384d8b3c257b9a202b7933e6269de382bbc72215ac384b04d8b3c257e49ac2b8fb486269de382bd221b95b792fb244ced87c57912022b43e2662676c3e2bde26f95ad599f84ced87c5737f092b1696f62676c3e2bb1db61596db57921362cf095c184e8ac72e6f89a778e0ad88b3655f6e7dc1362cf095cceddcad2da8789b16784ae0d2ba566930fd134ef1c15bc99f4ac4e25d909b16784ad27220560b622c4d8b3c256ab1702b11c5cf09b16784accb7d055fe7a4c4d635a45644ac22aee995609b16784acfad845616b06c4d635a4565c7502afac23e489a778e0aca2e9855c8bf4c4d3bc7056693102af08fff09a778e0ac47174559a786c4d3bc70563b6fd2ad980e7209b16784ad84b1c563b6fcc4d8b3c256d956f2b2987a709b16784ad29aac562ea13c4d635a45673f952b06c86609b16784ad57f5456464d4c4d635a4568b3972b12ac0e489a778e0ad0151a55f93b1c4d3bc705697dc82b08888f09a778e0aca61ea55cb454c4d3bc70566a6a72b022a6e268a40a2b24c6b9578d0db249133b61f15a09a0cab6846789940eb4ac807da5571255c133b61f15ac384cabc978b89940eb4acde46855a22d4c84ced87c562712f2ac2f1962676c3e2af09001555e11f133b61f157e4ec8aae08b9c89940eb4abc978c5542cd7c4ca075a559e7b72a8a2b6e26503ad2adb66e154b5413904ced87c56562a72adb66de2676c3e2b0888915623033133b61f158a2898ab41ec3c89940eb4ac288145574277c4ca075a55ceda92aa3018e26503ad2af351215579bf79241362cf095d813f0ad8a61b89b16784ae66f645697dc7d134ef1c15c7da44acac54d826c59e12bc5efd95bc9feb1362cf095d7d5c4ad8af23a269de382ba5b0515a10c6f21362cf095bc0470acd4d4d89b16784ae0d1305681819e1362cf095b0b714acbb69989ac6b48ad446ba563cdacc1362cf095b65eacace9b0b89ac6b48ad71dda5654194c9134ef1c15abb320ac5144b89a778e0ad8af24563fef5e134ef1c15a06068ac37e5789a29028acc17ee55fafc8c134ef1c15a6154cac6698789a29028acef5b65612712c904d8b3c2571cbec2b4c2a9626c59e12b9958d95abb96784d8b3c256efd652b45dc1e26b1ad22b67b26959ac4fb04d8b3c25705ef72b512a7626b1ad22b72cc115a072cf244d3bc7056dbe2e2b2b7c2e269de382b79050959b6f7b84d3bc7056aee5a2b2530de268a40a2b472c5958a686304d3bc7056c53342b3099ce268a40a2b526051590238f249133b61f15b792fcac2881389940eb4ad39f0255d21ecc133b61f15c2aae4ac8566389940eb4ad9380c5600fd1c84ced87c568431c2af3511e2676c3e2b1ff7b156e397f133b61f1595be18aba121fc89940eb4ac8566455a469dc4ca075a55fe2562abb4b6e26503ad2b0ab2115639e23904ced87c56b12bf2b0ab20e2676c3e2b36def9579fddb133b61f15a11014abfe337c89940eb4ace02e655d3981c4ca075a562c5f02ad30aa626503ad2b218b3956f5b679249,by decide +kernel⟩
def w2_280 := cut w2_278 0 true
def w2_281 := cut w2_280 1 false
def w2_282 := cut w2_281 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_282 : Block 2 w2_282 :=
  ⟨10,0x89dabcdcb0c397057c979ac4ed5e6e581fc5a2bce3ce6276af372c1aa3a15eca5a3913a04ec96086f6caf1174189d02764afbee12575ba57c4e813b257f525c2bb8fb4f209dabcdcb11784857f525bc4ed5e6e584a87f2be438ae276af372c2fc3f15f782a7913a04ec96130680af699bf89d02764b0153325788057c4e813b2581fcc62bcee93f24276af372bf97fe95e3ef3713aad9295f4b480aedeb9f8276af372c0453695e9795b13aad9295fa24b8af0b3f9909dabcdcaf763d057628dbc4ed5e6e57c61d72bb6deaf09d56c94af35b2e5742236c4eab64a57a5e572ba6b01f0276af372bedf4f95e3d91b13b579b95f16038aef1b89a2755b252bdde5f95dbc66b13aad9295e95778aeb118ba489d02764af652d2574eef4c4e5768e57924d82b9739de09d02764af90e2c57654c6c4e5768e57a84242ba2759e427409d92bc2cfe95c86acb1395da395d9531cae024a1827409d92bcdd0315ce0ba71395da395ded9c8ae2f85f9209dabcdcb03c19457bbcbec4eab64a57fe1262bcdd02e09dabcdcb06662e57d170cc4eab64a581350c2bd8af964276af372bf35bd15e3ba2713b579b95fc5d40af33ac1c2755b252be353515dbacb713aad9295f45c34aef35abc09dabcdcb00d7dc57bb157c4ed5e6e57e5d502bd25986276af372bf83d895ebdfeb913aad9295f9b51caf35fd989d56c94afa11765784975d244e813b257de0aa2bbdb38e272bb472bdefaa95d6c80704e813b257f362a2bc89fee272bb472be9b3815dc44bb213a04ec95e9a200ae9cdeb89d02764af62be6575976ee1395da395e44ff8ae5c3c3827409d92be36e415deb69f13a04ec95ec23b8aec8dbfa272bb472bd36b815d10db7249138b7b215f85e7cae8f86d89c5bd90af699c0571a99dd1376fc015e83ffcae0d2b989bb7e00aee87fa56d956ed04e2dec8580c3c42bba1fe62716f642befeda15d1d8b744ddbf0057cc28d2b99bd8e26edf802bcfda115c1a25f484e2dec85771f6a2b76a9762716f642bc402c15c0ffd784e2dec85744eb42b70487627026242b923e195affbb704e2dec8575b2022b7ba4b627026242b9d65b15b5b083244ddbf0057311fb2b55fd4e26edf802ba3b1715b0b71384ddbf005703ff62b4f9f7626d9b6d2b71ba6159fa03b04ddbf00571a68e2b5b166626d9b6d2b7cfc595a5626724138b7b215e774a0ae34d1b89c5bd90af66bbc57308ffe138b7b215dc44bcae1b7dd89c09890aea1b0856ed520c138b7b215e1b0fcae47e3f89c09890aecd46657039f5c91376fc015d758f4adb2f5589bb7e00aee645c56efd64e1376fc015cc2400ad99aeb89b66db4ae2074056ac4ecc1376fc015d19d3cadc67e189b66db4ae4c72056c2d0ec924,by decide +kernel⟩
def w2_283 := cut w2_281 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_283 : Block 2 w2_283 :=
  ⟨9,0x89dabcdcb015a2c576f055c4ed5e6e57c72d62ba0b5c6276af372beedb695d624ff913a04ec95f27d2cae5ae3f89d02764af0c0e056ffc23c4e813b2579cc542b8b9037209dabcdcb06da30579cc53c4ed5e6e57f3fdd2bb7bc6e276af372c0501495e186af913a04ec95fd9738aeb738d89d02764af66818572e3abc4e813b257c979b2ba288d724276af372bcce7e15cd1faf13aad9295de4e34ae276878276af372bd83fc15d2eccf13aad9295e400c4ae56075909dabcdcaec1a125706b51c4ed5e6e576c54f2b8935b709d56c94ae9766856e5df9c13b579b95e0cac8ae69cb389dabcdcaed8ec6571e109d13aad9295d8a90cae2861389d56c94ae97d3c56fd562d244e813b257589402b796dce272bb472b9bf0a15b47d3704e813b2576f78e2b852306272bb472ba770695ba5e97213a04ec95cac0ecad89f7b89caed1cae148c256a409ec13a04ec95d083d4adb91b189caed1cae42d9056bbb6dc904ed5e6e57c6ec82bb152162755b252bd345415d083d304ed5e6e57dd1722bbca8f62755b252bde67a95d635eb213b579b95e39f48ae6a50989dabcdcaf337ce57409ade13aad9295db80dcae2911589d56c94aef2a3e5720089e04ed5e6e57b00f02bb1556e276af372bccc0215d2ff2344eab64a578fbce2ba115a62755b252bbc94715caddeb4913a04ec95e186b0ae42d8f89caed1caecb3a45700bbac13a04ec95e71e74ae709ef89caed1caef82d05717b96c84e813b25758d7b2b79ed86272bb472b9c27c15b4c7d704e813b2576f5d02b85726e272bb472ba777a95ba9103249138b7b215e23840add74cd89c5bd90aeb738e56bde08d1376fc015d1e57cad5345789bb7e00ae34782567bc66d04e2dec857b5b1d2b8d1e062716f642bc45d095bb313344ddbf005774d002b6c520626edf802ba3e1b95aac5bf484e2dec857172072b47fe662716f642b971d615a9ee2784e2dec856e97a62b4184d627026242b6450415987ed304e2dec85700bbb2b4d68f627026242b6ffe6959e77b7244ddbf0056d574d2b26e5fe26edf802b7662695996f9f84ddbf0056a7b8a2b206f4e26d9b6d2b436151587eceb04ddbf0056bf3002b2c6ece26d9b6d2b4f2a8958df38b24138b7b215d1446cad7e5ff89c5bd90aeb74b056d6634e138b7b215c5ee5cad64ab189c09890adee2aa56917dac138b7b215cb9cf0ad932a389c09890ae1bd4856a8d83c91376fc015c0f444acfad8389bb7e00ae3533c5694d55e1376fc015b598d4ace12f789b66db4ad6b46c564fa39c1376fc015bb54bcad101ab89b66db4ad995b85667346c924,by decide +kernel⟩
theorem r2_281 : Covered 2 w2_281 := .branch w2_281 2 r2_282.cover r2_283.cover
def w2_284 := cut w2_280 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_284 : Block 2 w2_284 :=
  ⟨6,0x44ed5e6e58be1bf2bdae82e276af372c7478115f8c49b84ed5e6e5864b012bce40fe27409d92c11fe415d6c10f04ed5e6e589019b2be4fa5627409d92c27e6915e2383f244e2dec8583ccf92b9942462716f642c3438115d8267f84e2dec857e31272b8ca75626edf802bd0f8c95b5d84f04e2dec8580f4a92ba3caf626edf802be748e95c184e72413b579b9644b074b01e95189dabcdcb27727c583a7bce13b579b962e9fc0afecb9b89d02764b0f530457b5b1cc13b579b9638f8bcb0437b589d02764b148c1257e179ec9138b7b21624c2e4af1b45789c5bd90b17949e57b9a1fe138b7b2160e9ef4aee99ff89bb7e00aff45385733b76c138b7b216192a4caf41ffd89bb7e00b04979257604fbc92,by decide +kernel⟩
theorem r2_280 : Covered 2 w2_280 := .branch w2_280 1 r2_281 r2_284.cover
theorem r2_278 : Covered 2 w2_278 := .branch w2_278 0 r2_279.cover r2_280
def w2_285 := cut w2_277 2 true
def w2_286 := cut w2_285 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_286 : Block 2 w2_286 :=
  ⟨10,0x44d8b3c256fe64e2af3e98e26c59e12b9788a9586c72384d8b3c256a1d8e2ae6f0be269de382b2f4bb956270df04d8b3c256d32742b00b04e269de382b482a5956f6d3b244ced87c567807c2aafa5ee2676c3e2b54c809564de5784ced87c561b1c92a806b1e2676c3e2b26a4a954d6b9b904d8b3c2575ea992b26a4a626c59e12bc6987959f973784d8b3c257035f72b19e12e269de382b607d2157c21df04d8b3c257328492b32851e269de382b7845b15888fa7244ced87c56da0152ae3438e2676c3e2b84af5957e1e2384ced87c567e5ce2ab4b2462676c3e2b572d41577ce7f13281d6959afc74ab37f8392426c59e12b22691955be1a3134ef1c15805828aa566b1826c59e12b3b61e9568eb6b134ef1c158cf098aabfa0b909b16784ab9b348554029bc4d8b3c255e75052aad45f709b16784ab3d0225510ad7c4d8b3c255b860f2a959d1f2269de382ad1d6d953eefbb134ef1c1556a2fca99851389a778e0aae94ae54e6f01e41362cf095802fbcaae94ad89b16784ac33cce558e76ce1362cf095747e44aa8afc189b16784abd693a555f796e44d3bc7055d6b542a98577e269de382ac73b695405b8f134ef1c156a0018aa37471c922676c3e2adeda79539aa3b13281d6955e73c0a943c0d82676c3e2af843c1546ee0713281d6956b44c0a9aec979099db0f8aabfa0c54b7181c4ced87c55165b82a43b3b62676c3e2a9857815289a7f913281d69546ee08a8e46a589940eb4a9a3df0544269bc4ca075a54ec7d42a2ed3df2099db0f8ab2694254ec7d3c4ced87c554ab9f2a5e91662676c3e2ab23e59535e497913281d69553e924a95020189940eb4aa0d84454789b8c4ca075a5520be72a49a2df24826c59e12b53ce89575ad4f134ef1c15994290ab26941826c59e12b6bb0a1582282b134ef1c15a54ee4ab8b4c1909b16784ac658ea55a8005c4d8b3c2564b6202ae0a15f09b16784ac08a7655792cbc4d8b3c2561d1702ada1a2626b1ad22afdd8e1564a623244d3bc705608a0b2ab23e56269de382ae0a16154d6417134ef1c15768f8caa9e6a7c826c59e12b31db795768f8b1362cf0959ef19cabe5e65c26c59e12b1aca315734f271358d69158512b8ab577a3826c59e12b26e6015797fa31358d69158b278cab8936192269de382b1cb9c1565caeb134ef1c157cbcccaad125189a778e0ac16c465581a8de49133b61f15888fa8aa9f49189940eb4abbe740550bc49c133b61f1594b770ab04e3789940eb4ac208f0553f039c84ced87c55c5a612a905f362676c3e2abefbe953c6e43133b61f1565caecaa172ebc89940eb4ab04e3854dcc55c4ca075a553a72b2a56d34e26503ad2aa9efa1531efaf904ced87c55f6e7e2aa9ef9e2676c3e2ad80c595494b6f133b61f15722fd4aa7cf95c89940eb4ab684685510589c4ca075a556d04a2a70c73e26503ad2ac2f19953ec59b9249,by decide +kernel⟩
def w2_287 := cut w2_285 0 true
def w2_288 := cut w2_287 1 false
def w2_289 := cut w2_288 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_289 : Block 2 w2_289 :=
  ⟨9,0x113b579b95ebecb0ae20adb89dabcdcaed4cd456e21f1c4ed5e6e5781fe02b7d2cbf227409d92bb700e15b37a7f13a04ec95d00dc0ad3f365a09dabcdcafbb904574036fc4ed5e6e57995162b892756276af372bd830815ca7fd3913a04ec95e72080adfc6f189d02764aeaf80856d038cc4e813b2576f0562b740fef24276af372b9e36a15b5404f13aad9295c6da9cad679278276af372baa15f95bb51ff13aad9295ccd118ad98575909dabcdcae1cac456a6991c4eab64a56ed4802b42aabe09dabcdcae4c78856d62bac4ed5e6e570f3972b5f83ee89d56c94ae0a932569de00c913a04ec95be9660ace25c189d02764ae249d65689c7ee13a04ec95b30aecacc806b89caed1cad560205642a2bc13a04ec95b91228acf953989caed1cad86730565b651c904ed5e6e576ba652b82a4c62755b252ba56ce95b9122704ed5e6e5782dcc2b8e832e2755b252bb115915bf082f213b579b95cc856cadae62589dabcdcae7bbbc56e32bee13aad9295c74198ad6c49d8276af372baa9da15c1846713b579b95cf97e8adde2afa2755b252b9a3f615b3892b244e813b25729ff52b510e0627409d92ba0b5c95ae8abb84e813b256fc20c2b4a852e272bb472b6d967959cf85f04e813b25713b442b5692ce272bb472b796dd15a30613249138b7b215cb0628ad1687b89c5bd90adfc6f2565cdd9d1376fc015ba7dc4ac90c8989bb7e00ad77fee5619e66d04e2dec8575b0442b5dffb62716f642b96b9015a37a7b44ddbf0057194eb2b3cc74626edf802b75d339592d87f484e2dec856b80cc2b172c6e2716f642b681c69591caa784e2dec85689c7f2b1099be27026242b34403957fed6f04e2dec856a21c12b1d08ee27026242b4078215862c13244ddbf00567586b2af5a4e626edf802b46f4f958114eb84ddbf0056472aa2aef14b626d9b6d2b12e33156f23a304ddbf00565fb632afba01626d9b6d2b1f36e9575706324138b7b215ba07f8acbf6c589c5bd90adff8485677fc1e138b7b215ae8abcaca554389c09890ad323545631646c138b7b215b47d38acd5f9189c09890ad61ffc5649d29c91376fc015a981f0ac3a2df89bb7e00ad7bc125635945e1376fc0159dff08ac2020989b66db4acad9ec55eeadbc1376fc015a3ff34ac5134b89b66db4acddd70560753ac924,by decide +kernel⟩
def w2_290 := cut w2_288 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_290 : Block 2 w2_290 :=
  ⟨8,0x2276af372ba82b615ab551313b579b95c25608acfcf4d89dabcdcae4407c5697cd5e44e813b2570dcbe2b35041627409d92b6fb0e158ec57b413b579b95e02380adbec3789dabcdcae74d3e56b0d96c4ed5e6e57528ab2b64cf9f227409d92b9f38615a7217f13a04ec95c415b8acdbcbfa4276af372b6d5f79593e07713b579b95bce4c0ad1513d89d56c94ada47ae5668fddc84ed5e6e56ac0772b210fb62755b252b4544f95881aab04ed5e6e56c50402b2dd40e2755b252b51d15158e83fb244e813b25697cd62b06026627409d92b586cb95896e7384e813b25668fde2aff5396272bb472b23b199577353304e813b2568232d2b0c3486272bb472b305a3157dacdb2413b579b95c3084cad4745389d56c94add5cec568232cc13b579b95c91a70ad78e9d89d56c94ae06972569b211c84ed5e6e56ddba72b3a74ce2755b252b5e3a79594db7704ed5e6e56f62af2b46f2462755b252b6a80a159b213b244e813b256c99f42b1f93b627409d92b710f91596137f84e813b2569b2122b18f1b6272bb472b3cdf71584129304e813b256b3c942b258b5e272bb472b49417158a667b249138b7b215b2c1e8ac4d02d89c5bd90ad390c055f7768d1376fc015a20270abc580189bb7e00acb2e0a55b39c2d04e2dec856fc1ad2b2cb8262716f642b66f50158aae1344ddbf0056b98be2b0b104e26edf802b45a1f1579d413484e2dec85654a192ae4263e2716f642b36f3015788eb784e2dec85625b9d2add79be27026242b0200d956640d704e2dec8563f2772aea777627026242b0ec5d956cc6ef244ddbf0056113b32ac22c7626edf802b155c29567a04384ddbf0055e23ae2abb822e26d9b6d2ae032b15553d9b04ddbf0055fbe172ac89cd626d9b6d2aed144155bd23324138b7b215a1b8f0abf7c2d89c5bd90ad3f366561540ae138b7b215961380abdd44d89c09890ac6d9d255ccebdc138b7b2159c4b84ac101cf89c09890ac9f95455e6746c91376fc01590fb94ab70c1d89bb7e00acb9bb455d1f90e1376fc01585502cab564d389b66db4abe74865589529c1376fc0158b9638ab8997989b66db4ac19b1255a3146c924,by decide +kernel⟩
theorem r2_288 : Covered 2 w2_288 := .branch w2_288 2 r2_289.cover r2_290.cover
def w2_291 := cut w2_287 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_291 : Block 2 w2_291 :=
  ⟨6,0x44ed5e6e58087732b7b1356276af372c1bb9815c9ebef84ed5e6e57aca2b2b6e07d627409d92bb522c95a636ef04ed5e6e57dc3ba2b86e5ee27409d92bcd25815b2c1e7244e2dec85783def2b37b86e2716f642bd9d8f15a8763784e2dec85727afc2b2ab6b626edf802b727071584713304e2dec857582242b4404de26edf802b8ae081591348b2413b579b96195818aeb044789dabcdcb12484a5787815e13b579b9602b104ae7ce1789d02764af927d056fc1acc13b579b960e0fccaedc03789d02764afee46a572c189c9138b7b215f89ce4ada64e789c5bd90b0204e257035f6e138b7b215e1e058ad7317b89bb7e00ae8b18a5676c3cc138b7b215ed7418add3ee189bb7e00aee88c456a79d0c92,by decide +kernel⟩
theorem r2_287 : Covered 2 w2_287 := .branch w2_287 1 r2_288 r2_291.cover
theorem r2_285 : Covered 2 w2_285 := .branch w2_285 0 r2_286.cover r2_287
theorem r2_277 : Covered 2 w2_277 := .branch w2_277 2 r2_278 r2_285
def w2_292 := cut w2_276 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_292 : Block 2 w2_292 :=
  ⟨7,0x44ed5e6e599fbb72c05960e2716f642c8ea5e15e163db04ed5e6e59f5cf52c34b5d62716f642cba79d15f95ecb213b579b963b2044af5e9cb89dabcdcb1246965752f76d138b7b2161a5aecae52ab589c5bd90b01d94656cca0fd04ed5e6e5944ee62c076516276af372c75e8f95ecec7744e2dec858c375d2bc541362716f642c3504615cbc453491362cf096268148adfe239899db0f8b02bccc5677b1dc1362cf0963cd148aec15cb899db0f8b0e185656db041c84d8b3c257e57b32b22b2762676c3e2bb0573156f507b04d8b3c258412672b54c8062676c3e2bdeff99588cb372413b579b9691f7b0b186eb989c5bd90b3911a45841266c13b579b96a57ffcb232c5d89c5bd90b4305da5898aa0c84ed5e6e59994902c35045e276af372ca0aa8960409c344e2dec8591962f2bf3b35e2716f642c6091615e34c3b413b579b967a69ecb18245789dabcdcb325aac5868701d138b7b2165ad290b08037589c5bd90b2285fa57e7195d244d8b3c259486c72bdeff962676c3e2c63bdf95ce7fbf04d8b3c259999242c0b8ebe2676c3e2c8d14d15e52f1321362cf096262a84ae12bd5899db0f8b02e3b05684af4c1362cf0963b0778aec9d5f899db0f8b0d843656e1e3dc92,by decide +kernel⟩
theorem r2_276 : Covered 2 w2_276 := .branch w2_276 1 r2_277 r2_292.cover
def w2_293 := cut w2_275 0 true
def w2_294 := cut w2_293 1 false
def w2_295 := cut w2_294 2 false
def w2_296 := cut w2_295 0 false
def w2_297 := cut w2_296 1 false
def w2_298 := cut w2_297 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_298 : Block 2 w2_298 :=
  ⟨11,0x113d64261657fa20b13b4bb89eb2130b241634585dacfc13d642616621388b19001d89eb2130b292f5a58886e6c84f5909859075d82c386d0e27ac84c2c6d7739610fc9744f5909858c800f2c1866ae27ac84c2c432679600f46313d64261626dfb4b0333a9c827ac84c2c982961626dfb313d642616410af8b0ddc1ba27ac84c2c78ad69616f63b13d6426162c1c0cb09e16189eb2130b1217b0582f277c13d642616314858b0c875389eb2130b14b100584470bc9244f5909858e14552c252a5627ac84c2c4fe6396075f5f13d6426162d39f4b066649c89e57f48b143468580a028c4f2bfa4585fe432bee8b8e2795fd22c3a99495fcbff3904f59098590a7282c3a994627ac84c2c64e169612296f13d642616379770b0bbb09c89e57f48b1966a25835473c4f2bfa4588a4042c0453662795fd22c4f86c960783279213d6426161ccb90b02164d89eaf1d4b0a66e257f089bc13d642616221b9cb04ce5789eaf1d4b0d121c580663fc84f59098583ba8d2bf1d63e27ac84c2c2339e95fba9e784f578ea581b9ad2bed029627abc752c0292615f4e52f13d06e315fd4584af86f31889eaf1d4b04ce5857e503fc4f578ea58100602bef4b3627a0dc62bfffef15f3a06f1813d64261616f63cb0200bf89eb2130b08b07857f9923d13d5e3a960c4e94afdfe4789eaf1d4b077e3457fad01e13d5e3a9606b5bcafd30f189e83718b015aa857d9796c13d5e3a960965e0afe8d0989e83718b02b38857e460ac9244f2bfa458333252be8299e27806172c098ff15ec03bf04f2bfa45848a5c2bf323c627806172c1456895f1875b213cafe915fedfc8af7393389e57f48afca08057a338dd13cafe916019900af89aaf89e57f48afdfe4857ae4e1d84f00c2e57db55b2bc1751e27806172bf323c95e3832f813cafe91606ff2caf9fa1989e57f48aff5a0457b952dc4f2bfa458059da2be2238f227806172bfdfd115ebe86313c030b95f6aee8af323d189e0185cafcb2c257a41fde4904f59098589d6e12c1df8ce27abc752c3ed4f9606ff2b04f5909858b22d62c2897c627abc752c49414960c5513213d642616199cd0b01e6cb89eb2130b0e1faa5819efee13d5e3a9611a630b00b3b389eaf1d4b0608fc57ff389c4f41b8c58205312bf79bbe227abc752c2897c960416b713d5e3a960eb9fcb013f1589e83718b055f3257f9fdfc604f590985885e122c1d73f627ac84c2c37d859609264f44f578ea585bb642c0d83de27abc752c331669609691b84f578ea584577d2c0a543627a0dc62c1ac7e96012d0b04f578ea584ff792c0fa3f627a0dc62c200af9603d68724913cafe916177614aff7f4389e0185cb07bf2857dbe9ec13cafe9161cb294b022d6d89e0185cb0a609457f174fc84f2bfa45826b0a2bf2cb062795fd22c082d715f3cabb44f2bfa458315452bf830162795fd22c0d83e15f67f9b613c030b9601aebcaf8b01b89e0185cafe0c0657af10ad13c030b96045adcafa0afd89e0185caff634057b9f11d813cafe916119ac0aff633f89e57f48b04b48e57e4c17c4f2bfa4583030f2bf7ba27227806172c134dd95f6c7a713c030b960170e0af8982589e0185cb020b9a57cf80ce4924,by decide +kernel⟩
def w2_299 := cut w2_297 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_299 : Block 2 w2_299 :=
  ⟨10,0x89eb2130b2183f85845e07c4f5909858cc1e12c028b8609eb2130b26d094587246ac4f5909858f6e902c18f316427ac84c2c5938216061fb313d642616215b8cafd6011a27ac84c2c3923595f5e81713d6426160bbe38af5419d89eb2130b08a61057c0e21e413d642616375a10b08a60f89eb2130b1616065817fded13d642616276978b00977189eb2130b0b64c457d7745c4f590985870da22bf6e2072489eb2130b117cbc57f184ac4f590985848d3b2be20aee27ac84c2c2f7a215f6b4e7913cafe91612ddc4af60c1f89e57f48b0103865782dcbc4f2bfa4581e7112bcce7df209eb2130b16e2ec581e710c4f590985874d302bf8a73e27ac84c2c453821601e1c3913cafe9161dc3e4afbb6d989e57f48b06907a57b07f7c4f2bfa4584a54b2be3763f2427ac84c2c0dcff15edc70713d5e3a95fed02caf2d13b827ac84c2c18f3195f3796b13d5e3a96046850af5adc1909eb2130afc600857897dfc4f5909857ee4f52bca7f2f09eaf1d4af8512a577fb90c4f578ea57abc782bb4707e89eaf1d4af9bcb6578b3d3c4f578ea57b72d72bba3766c09eb2130b00977257b72d6c4f5909857ee1b82bd036f689eaf1d4afc8d885796b07c4f578ea57c28292bbff5d627abc752be6e3895e2d5f39244f2bfa457dad3a2bbaf4ce27806172bdd2c515d54ecf04f2bfa457f14e82bc6743e27806172be876f95db153b213cafe915e8811cae906bb89e57f48af5adc2576aa4ec4f2bfa45796b082ba9e88ec27806172bc0b8c15c9df2713c030b95e33a20ae664abc09e57f48af881e45776259c4f2bfa457a21302bafadb62795fd22bd6b2595dab537913c030b95e8e908aeab19589e0185caf032ac573ebd1c4f00c2e578cf472ba521f724827ac84c2c23f5415f91b0f13d5e3a9609efe8af881e3827ac84c2c2ed6815feac1b13d5e3a960f6704afb4db3909eb2130b01fb1a57b71aac4f59098581ae572be12c0709eaf1d4afdf2d657ad64ac4f578ea57d8faf2bcb598689eaf1d4aff560e57b8a5cc4f578ea57e41e32bd0fed6c09eb2130b0619ac57e41e2c4f59098581a5302be6c26689eaf1d4b02164e57c3d62c4f578ea57ef30e2bd69bce27abc752bfd19815ee18379244f2bfa458078712bd1d20e27806172bf3a0595e0cac704f2bfa4581d7d82bdd0e7627806172bfea8995e66f9b213cafe915f3d1acaf19e8d89e57f48af714ba57763d7d13cafe915f69b68af3085789e57f48af87ac65781956d84f00c2e57aee8e2baadcf627806172bdd0e795d847cb813cafe915fc2270af4700989e57f48af9dec0578cdc8c4f2bfa457da0532bcc097f227806172be829a15e0c72313c030b95ebab50aed8e7189e0185caf739345777b73e4924,by decide +kernel⟩
theorem r2_297 : Covered 2 w2_297 := .branch w2_297 2 r2_298.cover r2_299.cover
def w2_300 := cut w2_296 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_300 : Block 2 w2_300 :=
  ⟨6,0x113d64261679dbf0b173a3f89eb2130b2cabde585fadec4f59098598f31b2c45f2ef227ac84c2c9f483160e0fcb13d6426165a2694b0c9601c27ac84c2c72b9e9607b5af13cafe916294b48afbb903827ac84c2c880881612ddc313cafe916340c10b015a2b9209eb2130b46dfa0591010fc4f5909859b80532c5b8bae27ac84c2cefee116385153913d64261664690cb12033589eb2130b37361e58ba7efe13d6426164e6b1cb0ee1f189e57f48b1f460c5836d17c13d64261658923cb14346789e57f48b24660c5861cb7c92,by decide +kernel⟩
theorem r2_296 : Covered 2 w2_296 := .branch w2_296 1 r2_297 r2_300.cover
def w2_301 := cut w2_295 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_301 : Block 2 w2_301 :=
  ⟨6,0x44f590985ae29f92cb0721627ac84c2d32b8a16382dbb04f590985b2f2502cda8d1627ac84c2d59bc6964da127213d6426168cb634b15917389eb2130b36a3465886727c4f5909859321e82c15de1e27ac84c2cae24e961613ff904f590985a818a52c81859e27ac84c2d02aae96375a0f13d642616615d34b107b8789eb2130b35b44a58ae63ce49,by decide +kernel⟩
theorem r2_295 : Covered 2 w2_295 := .branch w2_295 0 r2_296 r2_301.cover
def w2_302 := cut w2_294 2 true
def w2_303 := cut w2_302 0 false
def w2_304 := cut w2_303 1 false
def w2_305 := cut w2_304 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_305 : Block 2 w2_305 :=
  ⟨10,0x227ac84c2c5a23a95fa7cbb13d6426161cdd6caf50a6d827ac84c2c705b796061c0f13d64261628137cafae78f909eb2130b0b2d8057bbf77c4f59098582bd342bc6ef6e89eb2130b030e08577a41cc4f5909857d37ed2ba6096e27ac84c2bf561195d8fdf3904f5909858867282bf5611627ac84c2c2c92c95ef3dcf44f590985845e082bd4bc6e27ac84c2c00e1115dee60713d642616061fb4af25e8dc9227ac84c2c1936415e5215f13d642615fb6dccaeccf6389eb2130b009c60577e47fe44f2bfa457f12b92ba945562795fd22bd615915c91a6f13cafe915f0e324ae78da7c827ac84c2c2fd6f95f0e32313d64261606f2dcaf2ba0d89eb2130b064e1a57ad14ee44f2bfa4581ed6c2bc0fefe2795fd22bed55295d50afb13cafe915fc612caed74c9c909eb2130af7fd405759518c4f578ea579f2012b9c298609eb2130afae79057712a7c4f578ea57b68d82ba823a6427ac84c2bc8ffc15cac5d313d5e3a95d951acae141ad89eaf1d4aee2550571623fe04f5909857a978e2ba18bd627abc752bc45f795ce4eff13d5e3a95d98054ae4452789eaf1d4aee3998572e1d4e4913cafe915df9200ae2e8c589e0185caebac3656f62aec13cafe915e5741cae5eabb89e0185caeea0a8570e561c84f2bfa4574455d2b747a8e2795fd22ba823a95bd465f84f00c2e572356b2b63e72e27806172b97aaf15b50027813cafe915d9fdbcae3089b89e57f48ae8a4c657012c7c4f2bfa45750ff32b86971f227806172ba390595bdcfdf13c030b95cc08dcadc042da4827ac84c2bf725b95e22fbb13d5e3a95f36dccaecfedd827ac84c2c028b895e803d713d5e3a95f9275caefec4b909eb2130af815cc575ad33c4f578ea57946fb2ba87f9627abc752bbec3a15ce800b44f578ea57a00f62bae639e27abc752bc498515d1747b604f5909857d7a062bc4984e27ac84c2be06d215dc92a744f578ea57b71c22bb43f0e27abc752bca64915d464a713d5e3a95e8142caeba849c922795fd22bd68a795d1c82b13c030b95e3192cae4c78782795fd22be20af15d7a9cb13c030b95e8e014ae7bbbb909e57f48aee76a657191ecc4f2bfa4577f6262b927f1f09e0185caea5d9056f82f2c4f00c2e575ea732b820e1f02795fd22bcb44f15d1ef5f13cafe915dd0904ae6198f89e57f48aeff722573c89ae44f00c2e5775e9a2b93775627806172baf89b15c3fe074924,by decide +kernel⟩
def w2_306 := cut w2_304 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_306 : Block 2 w2_306 :=
  ⟨10,0x227ac84c2c2c23b95e2710b13d64261605a820ae8e921827ac84c2c4366f15ee995313d642616116490aef0b17909eb2130aff8716572c73fc4f5909857ba6552b8c4c3627ac84c2bb9e3015ba727713d642615e306e0ae0589fc827ac84c2c15ace15e306df13d642615ff5d10aebb685a27ac84c2bf4f9795d27e0713d642615e90af8ae36f3b89eb2130af77ef05733e90e4913d642615f53038ae667bd89eb2130af1cbca570493dc4f5909857a69b92b8ebb2722795fd22bc954315bc198f13cafe915d2fe04ad8348d89e57f48aec8d8c56dabeee413d6426160107a0aec8d8b89eb2130af7d27c573612ac4f5909857d647a2ba734bf22795fd22be139415c880f713cafe915df26dcade725f89e57f48af290b0570c212e484f59098575ff3c2b6ae5c627ac84c2bbc2c615bbb59b84f5909857316b42b642f6627abc752b81dcc95a9b94313d5e3a95c40a08ad670f5c09eb2130ae93f0456e1760c4f578ea5728d0d2b6bbda627abc752b88c7d15b006234913cafe915c75d94ad689e589e0185cadf843c5692c41c13cafe915cd84acad9aec789e0185cae29b4256ac076c84f2bfa456e259e2b42ae4e2795fd22b776b395a4835b84f00c2e56cd7642b31e2b609e57f48ae0f36056b6151c4f2bfa456f05402b4f563689e0185cadccad8567d31ac904f5909857907882b83cd7e27ac84c2bd429b95d04cf713d5e3a95e1db98ae40337909eb2130aec47f256fa46ec4f578ea57350b12b6c82be27abc752ba099f15b9586b813d642615de9074ae25a3d89eaf1d4aeb2a325708e6cc4f578ea57362802b78d62627abc752ba11c115bf79639244f2bfa4574e6982b732b5e27806172b96a6495b140ff04f2bfa457667b22b7f78a627806172ba2bcc95b76e9b213cafe915c4f8c8ad6f6af89e57f48ae4033856c41fae13c030b95bcab34ad2cadd89e0185cadfde2a56a2cf1e04f2bfa457385312b73dc3e2795fd22b9099f95b41e0f44f00c2e57174632b633de627806172b8010b15abcd6b4924,by decide +kernel⟩
theorem r2_304 : Covered 2 w2_304 := .branch w2_304 2 r2_305.cover r2_306.cover
def w2_307 := cut w2_303 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_307 : Block 2 w2_307 :=
  ⟨6,0x113d6426164f16f4b001c0589eb2130b167c3257a4505c4f5909858e1ce62bea606f227ac84c2c4617715defd7f13d6426162e9578af59455c27ac84c2c1859615d8727713cafe915fbb1bcae3e137827ac84c2c2fba415e4aa1713cafe916077d00aea0ad79209eb2130b327d86585f747c4f59098590eb032c020f3e27ac84c2c9d450960c9b1f913d64261639dc48afb877389eb2130b227074580ac40e13d642616234a24af84e4f89e57f48b09824057808dfc13d6426162e7480afe257189e57f48b0f248057afb2bc92,by decide +kernel⟩
theorem r2_303 : Covered 2 w2_303 := .branch w2_303 1 r2_304 r2_307.cover
def w2_308 := cut w2_302 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_308 : Block 2 w2_308 :=
  ⟨6,0x113d6426168f7530b1585a189eb2130b37b0b85828b10c13d642616a48db0b2113a189eb2130b426f9e5886cddc84f5909859898d42c27ed8e27ac84c2c9760695fcc51b44f5909859089d12be602c627ac84c2c3f9a095dbb8ef13d6426162b5f74af3f697c827ac84c2cf01b4962b5f7313d64261661a434b0a3d85a27ac84c2cb0721960ad66f13d64261636aee0af9ee3789eb2130b20de0257fe1dce49,by decide +kernel⟩
theorem r2_302 : Covered 2 w2_302 := .branch w2_302 0 r2_303 r2_308.cover
theorem r2_294 : Covered 2 w2_294 := .branch w2_294 2 r2_295 r2_302
def w2_309 := cut w2_293 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_309 : Block 2 w2_309 :=
  ⟨7,0x227ac84c2df88909665b23f13d642616bc1728b1c14dd89eb2130b684fe4593c5bce44f590985aa219b2c47f49627ac84c2d7a88b163b204384f5909859f01ec2c2e7c7e27ac84c2cb75e2960d194f13d6426164530c0afb0d35a09eb2130b48abda58ba55dc4f5909859c59102c491a5627ac84c2cb6619960ddcbf4904f590985c855fd2d22af6627ac84c2ded8b21664fb0b44f590985b4417f2ca2772e27ac84c2dc7a161666523f84f590985a96a012c89c1ce27ac84c2d0c2e8163af47b13d642616702ce0b124849a09eb2130b5c7f1259689a4c4f590985a6736d2ca0aa8627ac84c2d08556963a3c07492,by decide +kernel⟩
theorem r2_293 : Covered 2 w2_293 := .branch w2_293 1 r2_294 r2_309.cover
theorem r2_275 : Covered 2 w2_275 := .branch w2_275 0 r2_276 r2_293
def w2_310 := cut w2_274 2 true
def w2_311 := cut w2_310 0 false
def w2_312 := cut w2_311 1 false
def w2_313 := cut w2_312 2 false
def w2_314 := cut w2_313 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_314 : Block 2 w2_314 :=
  ⟨9,0x89b16784ac614cc550f473c4d8b3c25665c532aa3939f09b16784aba2f9254f4780c4d3bc70558c7002a57400609b16784ac0e8ca552c908c4d3bc7055c2aee2a7388ce4899db0f8ab4d75a54830e8c4ced87c55dcc212a5df007099db0f8aa8e4e85421d60c4ced87c557ddc12a2dae07209b16784ad33848557ddc0c4d8b3c256cca102ad9b4bf09b16784ac77d7c55637d1c4d3bc7055f7c812a8f3ac609b16784acdee1c5599418c4d3bc70562bbf12aaa57c64899db0f8ac2348854f382ec4ced87c564564f2a94fd77099db0f8ab66d305493b0cc4ced87c55e7d322a656c1f2426c59e12ab8e959524d953134ef1c154b2424a89a695826c59e12ad424595330bdb134ef1c1558df48a90cf29909b16784aa235025462aa5c4d8b3c254c533a2a18e73e26c59e12a70b111513acdf9134ef1c15330bdca838ba189a778e0a8fec4c53eb642c4d3bc70549bcdf2a0443b7209b16784aa91978549bcdec4d8b3c254fd4542a35a5e626c59e12a8c6ea1521e5f79134ef1c1540f2c8a8abf7989a778e0a96fdb254255d7c4d3bc7054d3c1c2a20f36f24899db0f8a9ce2345406c55c4ca075a54a155929e00b9e099db0f8aa3ceb25440855c4ca075a54d931829fd29a642676c3e2a433ca94f5742b133b61f150e54b8a74974f899db0f8a8abf7a53c21c6e44ca075a544085629c7828e26503ad2a07f5c94d7744f4133b61f152fa370a81fd71899db0f8a8e4b0e53df30ac4ced87c548e69229fdfbe7226503ad2a3c89a94f2673313281d6950b2164a73189f89940eb4a891a6453b5ca3e4904d8b3c255dd9832a81e58e269de382acca0c952fa36f04d8b3c25611c4d2a9d1e1e269de382ae6f0c153d5d7b21362cf0955fb1a4a9a783789b16784aa6855a54a3981c4d8b3c2554f2e42a5fa6972269de382a9d1e215239a47134ef1c153bd2c0a8bc48189a778e0aa15138547a158e41362cf0956ce70caa1513789b16784aad3d0654dab76c4d8b3c2558458f2a7aebb72269de382ab7c3495316a3b134ef1c15495fa4a92b77989a778e0aa8053854b1175e49133b61f15552be4a8f226989940eb4aa1fc3c54335b8c133b61f156270e0a960e6789940eb4aa8ad50546b33ec84ced87c54f575f2a24698e2676c3e2a5517415061c8b133b61f15316a3ca869411c89940eb4a960e685402ff6c4ca075a5464d4f29e9412626503ad2a4045b14fbbb77904ced87c552b3592a4045ae2676c3e2a706c7951420cb133b61f153eefbca8d8355c89940eb4a9cd51e543b30dc4ca075a549bf702a05869e26503ad2a5b8c11509b8439249,by decide +kernel⟩
def w2_315 := cut w2_313 0 true
def w2_316 := cut w2_315 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_316 : Block 2 w2_316 :=
  ⟨9,0x89dabcdcad08fd055d9e67c4ed5e6e5654e272ad4dd7e89d02764ac805b85594c8dc4e813b2561077e2ab241268276af372b5c90895841df713b579b95a27640abc1451a27409d92b3aa211572f44313a04ec959178b8ab37c2ba4276af372b0509e955e5bdb13b579b958949ccab2a679c276af372aed072155ae91313aad92956dea28aa920798276af372afaa631561dd8713aad929574c120aac9e799227409d92ae2aa0154d06d713a04ec957828a4aaa0383c27409d92aca99e954994f31395da3955cabe8aa07287827409d92ad856c155098831395da3956391d0aa3f81b9209dabcdcac7fe2455b0ad7c4ed5e6e565a7202ae5ee7f09dabcdcac2081a55a2fd0c4eab64a55ee1672ac04c5e09dabcdcac55d7c55be39cc4eab64a5608ded2acdf9a6489d02764abf74ea556bd1ac4e813b256166292ac39e5709d02764ab97ba0555e251c4e5768e55a99472a9dd10e09d02764abcd85a55799d7c4e5768e55c497b2aab9c3e4922716f642afdd089547c2f71376fc0156db604a9b2af582716f642b1895f9561bb67138b7b215806c50aaadc65a26edf802af66c115446a032138b7b2156015d0a9dd12989c5bd90ab37c2c550ac6be138b7b215540708a97bcc789c5bd90aad7a3654da4ffe44ddbf005556e332a545c8e26edf802a85636151dfe731376fc01549ae24a92941fc82716f642adb90a1549ae23138b7b2157485ccaa84bedc2716f642ac39e5953d9b77138b7b215689764aa6988189c09890ab002845512406c91376fc0156363e8a9c2c4389bb7e00aa84bee54b0fbdc4ddbf00555dbbb2a66857f248276af372b7651d959178b713b579b95af6b9cac2cc51a27409d92b549c795806c4f13a04ec959e8accaba42e5a09dabcdcae3e138567a2b2c4ed5e6e56d72dd2b257f4e276af372b7833215993817913a04ec95b703ecac6cda389d02764ad5aa8a5607278d213b579b959d2a98abcd85989dabcdcad1d35256015f5e13b579b95915388abb259589d56c94ac46bc655b703bc13b579b9597d9fcabe7ac989d56c94ac7b29c55d1caac913a04ec958c3538ab44bb189d02764ac95fd455bd34be13a04ec958057d8ab2997389caed1cabbea325572845c13a04ec9586ecc4ab5f60189caed1cabf384a558d864c904ed5e6e56a84332b0dd986276af372b60d23958d6f9b84ed5e6e567939d2b071b762755b252b2bc1c157b121f04ed5e6e5692c422b1427962755b252b3895295819f6f244e813b25664e062aebe15627409d92b3f3d3957c81fb84e813b25635be72ae5258e272bb472b09f55156a0fab04e813b2564f81e2af24eae272bb472b16e559570ab83249138b7b2159964ecab7a87589c5bd90ac6cda4558d8f9d1376fc015886cd8aa9197782716f642b4c6de157c9cef138b7b2159a820cab86299a26edf802b2ab6b955fb1a32138b7b2157b30f8aabb77589c5bd90ac0e4f25578cdee138b7b2156f4d30aaa05b789c09890ab3611a552dc80c138b7b21575f0acaad69ab89c09890ab6b6805549054c91376fc0156a1dbcaa31ba789bb7e00ab8629a55342ace1376fc0155e337ca9d19d989bb7e00ab272ce550447be4138b7b2158850b4ab272cd89c5bd90ac762be55ae15de138b7b2157c81fcab0c46389c09890aba02c85563f89c138b7b215830134ab415f789c09890abd4600557ea28c91376fc015775a7caa9e5c789bb7e00abeeed25569e82e1376fc0156b8578aa3eecb89bb7e00ab90990553a5b1e492,by decide +kernel⟩
def w2_317 := cut w2_315 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_317 : Block 2 w2_317 :=
  ⟨6,0x44ed5e6e5741b682b126dfe276af372bba8659596b87384ed5e6e56e358c2b04f90e27409d92b4f9d795713bd304ed5e6e57175472b2016de27409d92b69d49157ee843244e2dec856b9a462acd45862716f642b76eec95745f2384e2dec8565ae1d2abfd7b626edf802b0b268954e8ca304e2dec8568fc332adb6c0626edf802b25d12155c74ab2413b579b95e9d1d0ad1f86589dabcdcafb0d3656c3839e13b579b95d28c98acea88389d02764ae0df0056312bec13b579b95defd80ad5271d89d02764ae72562566593ac9138b7b215c83e04ac0e8c989c5bd90aea5eee563bebde138b7b215b0e0e8abd9b0389bb7e00acffa9e55a848ac138b7b215bd89acac4366b89bb7e00ad65d1455dd982c92,by decide +kernel⟩
theorem r2_315 : Covered 2 w2_315 := .branch w2_315 1 r2_316.cover r2_317.cover
theorem r2_313 : Covered 2 w2_313 := .branch w2_313 0 r2_314.cover r2_315
def w2_318 := cut w2_312 2 true
def w2_319 := cut w2_318 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_319 : Block 2 w2_319 :=
  ⟨9,0x44d8b3c255508f12a11e46626c59e12ac52d215181f3f84d8b3c254eea1b29e010b626c59e12a9490c94ff646f9133b61f1530b7f8a7274af899db0f8a9fb42853d15a0e133b61f15181f40a65f009899db0f8a937ec4536df43e41362cf09570bd28a937ec389b16784abf4c4254d6381e1362cf095589b80a87388589b16784ab351625474bcee44ced87c55372e42a06e7d62676c3e2ab7c569512429b84ced87c54d638229d593262676c3e2a87a3a14f9c6b7921362cf095230b84a74838f89a778e0a889ffc535bef0c1362cf09531d90ca7c391389a778e0a901678539a1d3c84d8b3c2542933429b8f75626c59e129fbc1794cfe78b44d3bc7053e1c8a2994d0ae269de3829d7fcd14bdcc2b41362cf095194854a75ff3389b16784a82b9fa537e084c4d8b3c25433cd929ce62472269de382a0f1b014da0bcb134ef1c14fb3118a66c3d3a4899db0f8a7fb23853137f8c4ca075a53b5e35296566de099db0f8a873886535230cc4ca075a53f29532985016e42676c3e29cd0ea14b84467133b61f14da0bcca55d00ba26503ad29a918694a60fc713281d694c808d4a4cb19da099db0f8a7ae1585320234c4ced87c53a57ae2976f97e89940eb4a71f3ea52d7d58c4ca075a535df0d2952c28e9209b16784aa02c8a541e35fc4d3bc7054bb2fd29eb855e09b16784aa74652545968cc4d3bc7054f47812a095de6426c59e12a4feb694fb31171362cf095145f3ca77661d89b16784a8ddbca53d94dfe44d3bc70545968d29d2bd6e269de382a1429a14dcf23b41362cf0953655eca850a6789b16784a917e4653f71c3c4d8b3c254a8b922a0a4e1f2269de382a49b2a94f8622f134ef1c15116964a76067f89a778e0a8c554c53cdf33e49133b61f151d2f3ca71f3e989940eb4a85c16c5347f33c133b61f152ba004a7979ed89940eb4a8d09465384a34c84ced87c5412bbd29aef8662676c3e29f0c4614cb07fb44ca075a53cbcf7298b12de26503ad29cd3f414b90d674133b61f15134d2ca734fcf899db0f8a838ba253690bad13281d69501b158a6a668589940eb4a7aba165321a2dd249,by decide +kernel⟩
def w2_320 := cut w2_318 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_320 : Block 2 w2_320 :=
  ⟨10,0x2276af372b3481c9550432b13b579b95a83adcaaf7945c276af372b03fc59549512713a04ec95708020a9bcaf98276af372b2047b95580eb313a04ec957ec418aa33967922716f642aeea27952cba9b138b7b215858740a9dd435c2716f642abde519525cabb1376fc0154d5554a89f7bb82716f642adaaa01534c7131376fc0155bd66ca9185c19209dabcdcadaf52e55b553fc4ed5e6e570d4142af6d6f709dabcdcaceff3a5599fc7c4e813b25632f242aaa041e09dabcdcad5c77655d28d9c4e813b25669a9d2ac6897e489c5bd90ac9b8f85529218c4e2dec8568448f2ab136ff09c5bd90abdb5be550dd57c4ddbf0055a82c92a63b21609c5bd90ac49b8055475a8c4ddbf0055dfd1c2a80b2264909dabcdcab4cd7054f3d56c4ed5e6e557573d2a61226e89d02764aac075a547b1c4c13b579b9577eca8aa5e4cd89dabcdcab5e27654fdf11d13a04ec95667f20a96e8e7909dabcdcaa4dd665490929c4ed5e6e55445b62a575eef09dabcdca9eb08e545ebecc4ed5e6e551321f2a3e8c1f227409d92a7ef89151252ef13a04ec952baf78a82eb2989d02764a99934e5435f31e413b579b95585f94a99934d89dabcdcaafca8c54ea28fe13b579b954c1c74a93645389dabcdcaa9ae9054b8deae44e813b255386632a42e98627409d92a7514815150f5b13a04ec9541da74a8e471bc922716f642a8ce5a150cecb71376fc01534c714a7d810d82716f642aaa042151c17531376fc015437560a852667909c5bd90a96e8e85401c38c4e2dec85467b7029e7d9162716f642a42e9894fba33391376fc0151c1754a773f4189bb7e00a840de85387c94c4ddbf00543ecb429d37297209c5bd90a9e4726543ecb3c4e2dec854a3a0a2a068bb62716f642a60900950ad4af91376fc0152af33ca7ef05d89bb7e00a8b9b0853c5b08c4ddbf00547a96a29f2160f248276af372b0be57955a506713b579b9579e0e0aa70cc5a27409d92ae946d1548cc4713a04ec95688ac0a9e4725a09dabcdcac9d70a55a22afc4ed5e6e561ec732ab8d41689d02764ac13e44555c94cc4e813b255d9e682a95fb16909dabcdcab35bc6550769cc4ed5e6e55b71c22a922ed709dabcdcaad455254f9683c4eab64a55474bf2a6b265609dabcdcab0d290551669cc4eab64a5563d462a79b6ae489d02764aaaa5aa54c1200c4e813b25571a832a6f28ff09d02764aa48bb6548fe5dc4e813b2554104d2a56a287209dabcdcaba61d8554104cc4ed5e6e55eeb672aaeaff709dabcdcab4565855331eac4eab64a55801112a88208e09dabcdcab7d0ba554f875c4eab64a559c0242a966436489d02764ab1bae854fb36cc4e813b255a9bb02a8be79709d02764aababfe54ca56cc4e813b255796f72a84fcf6272bb472aab6691539c6ef249138b7b2156344c0a95799d89bb7e00aa8eb525465214c138b7b215713bd4a9cc0b789bb7e00aaff5ee549fd6cc84e2dec8552bf632a3d4b4e2716f642a6f29015124fc7138b7b2153ecdb4a8cdba5c89bb7e00a9cc0b85433cd8c4ddbf0054980722a012c1e26edf802a5a95015080d67904e2dec855648252a5a94fe2716f642a8be7995210b53138b7b2154d06d8a942607c89bb7e00aa3e17c546ede4c4ddbf0054d1fff2a1ee24e26edf802a7744a9516c1779249,by decide +kernel⟩
theorem r2_318 : Covered 2 w2_318 := .branch w2_318 0 r2_319.cover r2_320.cover
theorem r2_312 : Covered 2 w2_312 := .branch w2_312 2 r2_313 r2_318
def w2_321 := cut w2_311 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_321 : Block 2 w2_321 :=
  ⟨7,0x44ed5e6e581d6172b3305ae2716f642bca1a1157650f704ed5e6e588478b2b6b14e62716f642bfe8629592d023213b579b95d80904ac09cb789dabcdcae018ee55a33bbd138b7b215b58a74aaef59589c5bd90acecc8255158f1d04ed5e6e57c9d532b3b3206276af372bb5e4c9585873f44e2dec85741a652af5877e2716f642b719b71562968f491362cf095c28734aa970b1899db0f8acfe33c54bcce7c1362cf095dd2ec8ab7eccf899db0f8add7072553299cc84d8b3c2564b4092a74bcfe26c59e12af58781521b98344ced87c55bf66829fb9f2609b16784ad711bc555ec66c4d8b3c25659b812a7ed09e899db0f8ac5d146546ff01c904ed5e6e58e728d2ba0d3262716f642c30b8a95ae237704ed5e6e59458c02bd44eee2716f642c60bef15c85257213b579b960bc378adc66db89dabcdcafa494a568448ed138b7b215ea2778acb370189c5bd90ae96f7255fa620d04ed5e6e588fe932ba5bdc6276af372c1a32a15bb776344e2dec8580b2c22b61e3062716f642bd7a731599714b491362cf095f6b674ac5d145899db0f8aea6c2255a3999c1362cf0960f251cad321dd899db0f8af6d9ce560fed1c84d8b3c257214962ae7a5c626c59e12b61e30955be2b344ced87c56990ef2a71e0be09b16784af0b1ee563b281c4d8b3c2572955b2aee6106899db0f8adfe23a5552d28c92,by decide +kernel⟩
theorem r2_311 : Covered 2 w2_311 := .branch w2_311 1 r2_312 r2_321.cover
def w2_322 := cut w2_310 0 true
def w2_323 := cut w2_322 1 false
def w2_324 := cut w2_323 2 false
def w2_325 := cut w2_324 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_325 : Block 2 w2_325 :=
  ⟨11,0x44f590985880b512b9b55f627ac84c2bf8c0e95b5e3cf13d64261608ee84ae18d93c89eb2130af91bc856ae3bac4f5909857fb53f2b71ac5f09eb2130aed5c5a569341ec4f2bfa457273b42b275c2609eb2130af3bf7056c8935c4f2bfa4575ac522b423f3e4827ac84c2c7053795e77edf13d6426161536a4ae8053389eb2130b109cd65772c9ae44f59098582cb122b8baa3627ac84c2c2e7c815d28c9784f5909857cff982b7e61662795fd22bc699695ae484304f590985800e032b97e9e62795fd22bdf43d15bb28eb2484f5909857936d42b5e1d3e27ac84c2ba8054159dfd7b04f5909857c64742b78a57e27ac84c2bc1aad15ab5ec7213d642615cd37c8acb8b0389eb2130ade29605647fa3c4f5909856a72f82b0befa627ac84c2b60de9158cc6db904f5909857685c22b49083e27ac84c2b929d3959f74fb13d642615b70090ac9c1b789eb2130adebfe65668b6ee4913d642615c31b28acc6d5f89eb2130adba0685633749d13cafe915b224d8ac3d8e589e57f48acfcc5255eeb66c4f2bfa4569910d2b0509e7209eb2130ae80534569910cc4f59098571112e2b34b79e89e57f48adf985a5654e26c4f2bfa456b37662b1293962795fd22b66c9c958ffc479213d642615a4b748ac06bd589eb2130ad5af64561eab7e13d64261598c2f4abeb17d89eaf1d4ac81c6855d3292c13d6426159f74fcac21cb989eaf1d4acb791855eea0dc913cafe91593a5b0ab7d0b989e57f48acd2de855da0e3e13cafe91587aae0ab616df89e0185cabf8c90558e356c13cafe9158e6b9cab9899389e0185cac2f0a055a9e91c904f5909856c7d092b1cd73627ac84c2b70eed95951a0384f5909856985322b15fad627abc752b3b3291582739b04f5909856b289d2b235e1627abc752b485c615892c97244f2bfa45683fed2afaa62e2795fd22b4f22d158c96ff13c030b959f18d4ac20819909e57f48aca8d0255e797ec4f00c2e56325c02ae2a91609e57f48acddb185602995c4f00c2e564ce9d2af0389e49209eb2130aff00ec57253a6c4f5909857b58572b70eed609eb2130b05162257580c5c4f5909857e69d52b8a9096427ac84c2bcd5e915b1a96313d642615d60318ad6513989eb2130ae1f6925683174c4f59098572922b2b4e97af209eb2130af980b256fa1aec4f590985789c432b730fbe27ac84c2ba125095adbfdf13d642615d6cac0ada1105c9227ac84c2bb964d95b364e313d642615d10120ad3c8b3a2795fd22b97e9e95a2763f13cafe915b9da3cacb4e3f89e57f48ae01ed85674aa5e413d642615e91418ae01ed789eb2130aeebb7456d1fb4d13cafe915d87278ad7b5cd89e57f48ae347b6568e9a8c4f2bfa457333df2b5421972427ac84c2b7dd19959bb62f13d642615c5484cad12021c27ac84c2b663c415984e6b13d5e3a95a771e0ac7e9a189eaf1d4ad55886564c7f2e04f5909856e61f82b3db75627abc752b6243e159c54fb13d5e3a95ab3d60acb33e1a489e57f48ad7088c564ce9cc4f00c2e56967ed2b1575ee09e57f48ada3f6a56672f0c4f00c2e56b05252b22a70e42795fd22b448089587545713c030b9599cbc4abf68d382795fd22b5170a958df01f13c030b95a04b00ac2ba5d9209eb2130ae5cb0e56a2e14c4f5909857474912b5e3cff09eb2130adfefec56955b8c4f578ea56d14ed2b39d45e27abc752b6f02095a024ab813d642615c6261cad5e01989eaf1d4adee72a56a4f61c4f578ea56dfcfd2b46b54e922795fd22b75b5895a04aff13c030b95b2779cacbecfd82795fd22b8249f15a6b85313c030b95b8c8dcacf2739909e57f48ad78f405651e71c4f00c2e569ae152b180b4609e57f48adab9725683574c4f2bfa456be5c22b35e2d689e0185cad689e6564a11ec9249,by decide +kernel⟩
def w2_326 := cut w2_324 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_326 : Block 2 w2_326 :=
  ⟨6,0x113d642616623270afccdc389eb2130b20a628575f75fc13d6426167958bcb096f6b89eb2130b2c6e9057c6473c84f5909858cfc762bc3cf2e27ac84c2c394b715ca153344f59098584b7b62b80215627ac84c2bddaa595a824f713d642615fb7bacadabadbc827ac84c2c9762d15fb7bab13d64261634b2c4af1fd5ba27ac84c2c5616895da170713d64261607dbf0ae13f0589eb2130b09fb64573cfb5e49,by decide +kernel⟩
theorem r2_324 : Covered 2 w2_324 := .branch w2_324 0 r2_325.cover r2_326.cover
def w2_327 := cut w2_323 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_327 : Block 2 w2_327 :=
  ⟨11,0x89eb2130b1857ba570ed3bc4f59098583baef2b4216c609eb2130b24fe14577cea5c4f5909858a2a2d2b7a10de427ac84c2c0260515ab58b313d642615e942ccac96e4fa27ac84c2bbe7531588938b13d642615b96b84ab7fdaf89eb2130ae399d455f9dc2e413d6426161b1e4cae399d389eb2130b01c15056bc366d13d642615f99b88ad273a589eb2130aea590656329a3c4f5909857879e62b3515c72489eb2130af67656565a5b8c4f59098571d6f42afc46be27ac84c2baa146158c8437913d642615bcf330ab9c63789eb2130ae558ec5607f8ae13d642615a4cbc0ab64be789e57f48ac9b656556bf1ac13d642615b2b56cabd8bad89e57f48ad0ba2255a66b7c904f59098581c6c92b656ad627ac84c2bc4de5159a994313d642615ef8b9cad431bdc89eb2130aec136e56408f6c4f5909857954c92b3bfce709eb2130ae02a6e56252aac4f2bfa456bcc4d2aefd94e09eb2130ae6d57e565ccaec4f2bfa456f291a2b0be5764909eb2130ad797b055963cec4f5909856f421c2ae838e709eb2130acb71985579cb3c4f5909856161e92ab271ae27ac84c2af29d3954cda43413d642615a4e74cab686c789eb2130ac9d500559f719c4f59098561e1b42ab7287e9227ac84c2b190871553f53f13cafe9157b175caa753fd89e57f48ab7704255092d0d04f59098566a6512addc10627ac84c2b1cfe81562a18b44f2bfa456252ab2abab9e62795fd22afa53b155116d7484f5909855d071d2a8f2f1e27ac84c2ac1289153b319b13d64261567dc68aa1540bc89e57f48aadaa8a54d798bc4f2bfa4558a8632a7ac23709e57f48aa7815854c95cdc4f00c2e5518cfa2a52f18e09e57f48aab2d3054e7567c4f00c2e55364db2a61fe4e4827ac84c2af68cb15565a5f13d642615825d40aaecf65c27ac84c2ade22b154a0b0b13d642615763338aa8ad53c89e57f48ab4ed68551321ec4f2bfa455c403e2a9838e709e57f48aaecf66550501dc4f00c2e55537e62a70e3c609e57f48ab2680255225f7c4f00c2e55706222a7fa24649209eb2130ae54bc2560974fc4f59098575f7602b4302ae27ac84c2b8dd041590529b213d642615b2a0d0abdadd789eb2130ad0c0ac55d8ccdc4f590985655ced2ad4025e827ac84c2b8021595895e2f13d642615af0ea0ac21f2589eb2130ace271a55e0883c4f59098568c58e2afe2c8f2489eb2130ad431be55f4a75c4f5909856717bf2ae201ee89e57f48acb995e55af13ac4f2bfa4562c9e62abf2a2e827ac84c2b6bc7a158b279713d642615a9f48cabf8a43a2795fd22b49a0f9579e0df13cafe91598dac0ab6e383a427ac84c2b12c2a1564d00313d64261590529cab5f719c27ac84c2afa845955896fb13d642615843e4cab437cb89eaf1d4abdcee8557f00cc913cafe915781430aa9ae8f89e57f48abf8a44556a2a8e13cafe9156bee34aa7edfb89e0185cab19f30551c740c13cafe91572f974aab867189e0185cab5289e5539569c904f59098565cc542ae5f2e627ac84c2b3bfaf9579f1e784f59098562c9ef2adefc5627abc752b051d79566d66704f590985647fa42aecf3de27abc752b12da1156dd9bb244f2bfa4561808a2ac34a3e2795fd22b19ba51568acaf84f2bfa455e7c7a2abc557627806172ae2a2795557b2b04f2bfa456035eb2aca6b4e27806172af07cf955c8db324924,by decide +kernel⟩
theorem r2_323 : Covered 2 w2_323 := .branch w2_323 2 r2_324 r2_327.cover
def w2_328 := cut w2_322 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_328 : Block 2 w2_328 :=
  ⟨7,0x113d642616a65544b00d58989eb2130b2fdae257466b5c4f5909859e18e02bd9d957227ac84c2c9682095bc778313d642616642a20aec0481c27ac84c2c38a8f95aee9f713d642615fa4c34ad224e789eb2130af1475c562fedfd04f5909858d77c12b9563ae27ac84c2c288df15c031db13d642615fcdc6cad41d6da4827ac84c2da6a469635df0313d6426168ffee0b038d9189eb2130b53470c5880b50e44f5909859effcf2be4ea9627ac84c2d258d5160bc37784f59098593945c2bcaa64627ac84c2c5a4d515daf26313d642616160ce0ae1a827a09eb2130b32d92057fb53ec4f590985913c7b2be9252627ac84c2c5c4db15dd432b492,by decide +kernel⟩
theorem r2_322 : Covered 2 w2_322 := .branch w2_322 1 r2_323 r2_328.cover
theorem r2_310 : Covered 2 w2_310 := .branch w2_310 0 r2_311 r2_322
theorem r2_274 : Covered 2 w2_274 := .branch w2_274 2 r2_275 r2_310
def w2_329 := cut w2_273 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_329 : Block 2 w2_329 :=
  ⟨8,0x113d642617599464b25735b89eb2130bc1016459f3ff5e13d64261700db5cb189ea989eb2130b5face8586faf7c4f590985a47f5b2bd8e3be827ac84c2e5712a96642a1f13d642616eb960cb27a60389eb2130b5fb3d8588478ad244ed5e6e5b5bf3b2c0bf97626c59e12d28ec995c02b9b04ed5e6e5c09b982c73965e26c59e12d82e9415f5b973213b579b967cffd8aeb4e0389dabcdcb1b150c569ae23c4ed5e6e593d3022b850e67226c59e12c73966159060131362cf095f1bd14ab006f389b16784b05ddd455f3298e413b579b96aad248b05ddd389dabcdcb33ac2c5774bb1c4ed5e6e59f95592bed6ce7226c59e12cd278895c749ab1362cf096249eb8acc2c8789b16784b1e367856cb05be4904f590985e9a6d22d55a48e27ac84c2f8f0a916d48e9784f590985d491f82d258d4e27ac84c2e279fd967e556313d642616e8c194b28b17fa09eb2130bbaa03c5af5115c4f590985ce0ca12cfae7a6489dabcdcb94f2d459a4f10c4d8b3c25ba995c2c4da42609dabcdcba6c6925a520a1c4d8b3c25c3dd2e2ca754764276af372da91d3163c6cef13b579b96944950b07928d89dabcdcb549cfa589a051e44d8b3c25a520a22bf3586e26c59e12ca659595cc0aaf1362cf09668e404af21dd1c8276af372df4c309668e40313b579b96bd2cf0b1e68a389dabcdcb6813da59486c6e44d8b3c25aef31f2c4f7c3626c59e12d22a1715fb5ae3492,by decide +kernel⟩
theorem r2_273 : Covered 2 w2_273 := .branch w2_273 1 r2_274 r2_329.cover
theorem r2_241 : Covered 2 w2_241 := .branch w2_241 0 r2_242 r2_273
theorem r2_113 : Covered 2 w2_113 := .branch w2_113 2 r2_114 r2_241
def w2_330 := cut w2_112 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_330 : Block 2 w2_330 :=
  ⟨8,0x44f59098632b0522da85bde27ac84c0000000972bbf9384f5909860a72ce2d4ec6e6276af372f58811967a323b13b579b972f1bf0b0f1a2d89dabcdcbac1e3259446c5e413d642618672a8cb81372f89dabcdcbf7669e5b5a99bc4ed5e6e5df5f3b2cff5cee276af372f3e0b596aa20179244c548845f419b62c95176e250d6862e9e11315bd9a1704c54884603eabe2d507ee6250d6862f26c6e1621b47f21315221172bbf94af78b13898a9108b55432056460a4c4c548845b5a99c2b8fbaf72250d6862d507ee956085671286b431622b5e0a8099c589435a18b28fab254ecb9be413152211773a590b28fab1898a9108b7f60d057e6d54c4c548845c8c0c12c4e801f2250d6862deb5f395ca1adf1286b43167d0768ab838cd89435a18b520d4c5684dfee4904f5909800000012ee74b1e27ac84c000000097ad1c3f84f5909800000012e9b1a46276af3700000009723030313b579b97d78290b684ed1a09eb213000000025e281b3c4ed5e6e00000012ec12af6276af3700000009712622749131522100000004b7ad7cd89435a18000000259d3953c131522100000004b9a181589435a1800000025ae26cdc84c548845eb47102d48352e262a4422ec12af9650af2b44a1ad0c5cd0c0b2c44888e250d6862dcdda795cdb7574131522100000004b4bf67b89435a180000002586a88fc92,by decide +kernel⟩
theorem r2_112 : Covered 2 w2_112 := .branch w2_112 1 r2_113 r2_330.cover
def w2_331 := cut w2_111 2 true
def w2_332 := cut w2_331 1 false
def w2_333 := cut w2_332 2 false
def w2_334 := cut w2_333 0 false
def w2_335 := cut w2_334 1 false
def w2_336 := cut w2_335 2 false
def w2_337 := cut w2_336 0 false
def w2_338 := cut w2_337 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_338 : Block 2 w2_338 :=
  ⟨9,0x2250d6862805e4b939a75371286b4313e846049bf7fb9a24caf6227b821c13727ff712657b113c13b789ab6e67a09435a18a139c4e4f04eddc4a1ad0c5033ed5274c787e8932bd88a0076044e67959c4995ec44f9a1f326fd7666909435a189dd28be4d8d783c4a1ad0c4f35c2b26eed2ff09435a189cf8c3c4d1e424c4a1ad0c4ec9c7c26b7b297224caf6227259cb933b0d1f12657b113a63c409a7b5adc24caf6226eed30131f106f12657b1138b12d4999d699c8250d68627c0639138b12d31286b4313f296489cf2dcfc250d686278ad8a936fbec71286b4313d8091c9cb74e9893afda89e2584c4e0d0abc912657b113b94aa49b1b2f78932bd889e5fd864ddbf9ee12657b1139e5ba09a3f2978932bd889d8a2b64d6ee81e4912451f093b4e5009a51daf89228f849ccf2b44cb9a65d1225962138d6dac990d3218912cb109b921644c16922d049147c24f695dd26e4858e248a3e1277f9679356ec67448965884ecde7c2694a4fe244b2c42731896132ecec34849147c24dabf512624d4a6248a3e126fd76693271cd7849147c24d3dad725ec7a2e248a3e126c6cbe130b2f7b912259621342dd0c974ba2f8912cb109ab76344bf9f2ee122596213271cd89668a9d8912cb1099db50e4b897b4e412451f09392182c99db50d89228f849d28ae04d3d4f2e12451f09376fe7c98fddb589228f849c51b4c4ccf8a8e448965884daa65426263c56244b2c426fbcab93275a73848965884d3d4f325ee808e244b2c426c5b71930bbb5b9241286b43144a19549f343e589435a18a0f66f04f2fec2c4a1ad0c50c11de27bc9dd7224caf622848b9213bfcb3b12657b113f8a3e49d28adf8932bd88a0532e44eded5ae41286b43146b9ee4a0532e389435a18a20b4ba4fc11ebc4a1ad0c5148d442803cd5f224caf62288cda693e43d5f12657b1141bced49e4fc538932bd88a16702a4f6f835e484a1ad0c50127e427628ad6250d686282c9e093c3d1b784a1ad0c4fa92702753ccee24ebf6a27ae2dc9396668b04a1ad0c4ff0be827790a8e24ebf6a27d243993a92be3244995ec44f793bb27146d2e24caf6227e08f6139d0fc784995ec44f0f46e2705a70e24aa6412760f41136f2d5b04995ec44f5807c272b7f7624aa64127859fc138240bb241286b431427a5f89eb00f789435a18a1c52dc4f9f5dee1286b43140dbc209e763dd893afda89fd69564eee50cc1286b43141ef08c9f0579f893afda8a0615704f36839c912657b11401e6b09d7c5c38932bd88a0996a44f06ad3e12657b113e7d77c9d42719892a99049ea65324e53d6ac12657b113f953bc9dd4031892a99049f3357c4e9d369c92449147c24ff96842731895e248a3e127a4641937de55b12451f093e43d609c8690bc8912cb109ec087c4dc5cc9c48965884eadddd26acd1b6244b2c4277b9ac1369a3f39049147c25083df7277b9abe248a3e127ebdd313a360ff12451f09407470c9dac9c5c8912cb109fd9f0e4e5c538c48965884f3f1fa26f8ff9e244b2c427c2d0d938efdeb9212451f093b7b56c9b16dc589228f849e4fc544dd80bae12451f0939d0fc89adb9e7891aa0649c4c9624d1e9b3c12451f093af8b889b75757891aa0649ce1a604d6c261c912259621390d21899d999b8912cb109d1b0804d3aa88e1225962137602ec999e317890b0ef49b1300c4c7f472c12259621388cb789a3a88d890b0ef49baa7c24cce150c9049147c24f6f836271196ee248a3e127dadec139b36ab849147c24f06ad4270314d6246a819275cf43136e0c63049147c24f4dc2027281106246a8192780c861380b0e32448965884ed64e326c38186244b2c4278ed65137478a3848965884e6cdab26b4f6d6242c3bd270fc1c9346d75b048965884eb517e26da8d4e242c3bd27342b69359c9ab2492,by decide +kernel⟩
def w2_339 := cut w2_337 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_339 : Block 2 w2_339 :=
  ⟨6,0x44a1ad0c51b043027d7aa1e24caf62288b98093c462c704a1ad0c523a9a528227fa624caf6228d1dd593ea65e321286b431437d1749dadfe58932bd88a089fea4e37dc2c1286b43145b3d349ee086f8932bd88a1a9e2c4ed393fc912451f0941f40f89ce52598912cb109fc37604dd2670c12451f09442f2a09e1a1598912cb10a0e58d24e6f553c849147c24fa997926cbc05e244b2c42786856933d7a0b049147c2503bd5e271adb56244b2c427d0cf69365a9df241286b4314afe494a1a9e2b8932bd88a455a70503bd5dc1286b4314cfd460a2beabd8932bd88a55944050c872ac84a1ad0c51f529a2801d80e24caf6228afaaf93da577304a1ad0c52780c52848b91e24caf6228f22b113fe5a0f2449147c251950c427d0cf66244b2c4287f1cc93c1922b049147c25218f1b28183e5e244b2c428c21ee13e5dc3b212451f094321cac9d9bcf78912cb10a060f984e314a2c12451f09453e6189ec087b8912cb10a173a064ec6019c92,by decide +kernel⟩
theorem r2_337 : Covered 2 w2_337 := .branch w2_337 1 r2_338.cover r2_339.cover
def w2_340 := cut w2_336 0 true
def w2_341 := cut w2_340 1 false
def w2_342 := cut w2_341 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_342 : Block 2 w2_342 :=
  ⟨8,0x1131522114de6294a3f5463898a9108a5a5c2e5192d33c4c5488453146db28ebca5f225dffe129736a194590aef12efff0948fa558a1f791f8977ff84a5026425141a74e4131522114fdcf94a502641898a9108a6a95b0521afd5c4c548845393a58292e890f225dffe129b34ab947b3a0b12efff094b09f80a30c5018977ff84a604fbe51c9505e484c54884526c6c6289535c6262a4422957607946eb50b13026de14994048a2dffcb9098a9108a40ac84510d19fc4c09b7851bad432860b556098a9108a4910625152efbc4c09b7851fe7e82883e88648977ff84a3af2985092cb8c4bbffc2521afd6286cbf8f0977ff84a2dffcc507572cc4b774ea5124e22281499160977ff84a3686a250bc6afc4b774ea5169a6328385ea648262a4422977e30947f9f9f13026de14a9a364a3686a18262a4422997c02949034f713026de14b9b340a3ee2919098a9108a5149ec5197684c4c09b785240d3e28a66bf6098a9108a5959b851da88bc4c09b785281d9328c8422648977ff84a4ba2445169a62c4b774ea5213531288f68de0977ff84a53baf651ad10cc4b774ea52549fc28b1643e425dffe128fb8a49440804b12ddd3a946b4434a16dc7d825dffe1291c50e14518e9f12ddd3a947bc9b8a1f75699248965f504a4a626650cc9aec4b2fa8251a93712831d0b62597d4128f6741942aa837912a8d54946f9120a067da989546aa4a22586e4fca591c4aa355251578d228093f1f20965f504a5a9d2451578d1c4b2fa82522f44228781efe2597d41293827d144d1f7b912a8d5494908daca1823bb89546aa4a335fa050593c0c4aa355251dd180284f4bef242597d4128a0d3a93fe829712cbea094618a04a083c63c2597d41286cbf913f72a0b12ba406942375389f1fa8f82597d41288f68e140931d312ba4069434edc49fb111b922551aa9285550713d8091b12a8d54943c0f809f524dfc2551aa92820f1913d0ada31297a7093fd6a549dea9bb82551aa928442af93e300571297a70940f2b789e7e609920965f504a392a0c508855ec4b2fa82520b252288c1d7e257480d28e0b3994335a07212cbea09458b220a0d6fef895d2034a230760501fd3ac12cbea094695a1ca161abf895d2034a2b6cba5065ba5c912a8d54944d1f7c9fe17cf89546aa4a2eecb85036f07e12a8d5494335a089fa7bff894bd384a1049ee4f87a3ec12a8d54944447b8a034aff894bd384a18d2644fceae5c924,by decide +kernel⟩
def w2_343 := cut w2_341 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_343 : Block 2 w2_343 :=
  ⟨8,0x2262a442293745d9437474b1315221146fd51ca0e3dbb898a9108a40c85450bc469e44bbffc251d78732821089625dffe128934c513f58fa312efff0945baa78a043909c8262a442297b584945baa7713152211492f434a20a62f898a9108a520084514cb3ee44bbffc25261dc3286af91e25dffe128daab2941af7bb12efff0947ea8c8a1690ffc9098a9108a2ab3ac50061d2c4c54884519d6122828aad7098a9108a1d694c4fe7b51c4c09b78509e75327ccd4d6098a9108a267cc0503334fc4c09b7850e7a5e27f2e24648977ff84a1788d44f69c76c4bbffc2510531827db1aaf0977ff84a0a2ab64efcaa5c4bbffc2509b1c927cc03fe25bba75282724b93d27fc72413152211478f05ca136391898a9108a45187050e3775e1315221145ec6aca0fa83f898136f0a25eda2503069dc131522114703b6ca18bc3b898136f0a2eba0250799f5c912efff094532cfca0025878977ff84a325a68504ab1be12efff09438ddd89fc68db896ee9d4a12e7204f95d8bc12efff0944a9ae4a05a267896ee9d4a1bd7ee4fe03d2c9244b2fa82513f67927d2ec8e2597d41286af9213ce57b744aa355250a6297278438962551aa9281e0c193a6d2b7412cbea09472fd48a0783058965f504a23b8284fd165ec4b2fa8251642bc280d9d1f22551aa9289a7c213e8460312a8d54942143949e6b85589546aa4a19935e4f80c71e484b2fa825021c8527661e7e2597d412835ef793c6795b84b2fa824fb6356272f38de2597d41280096213ab4167912a8d5493e187b09c5af2f89546aa49fa2cbe4e7c61de12a8d5493c6795c9b7df6b89546aa49ecc2284e0ed3de412cbea0942d22009ecc2278965f504a1f79204fb0c64e12cbea09412ac709e903d7895d20349ffbc1e4efa18ac12cbea09424b2e49f26391895d2034a08d1ea4f45b0fc912a8d549406ce909d938f789546aa4a0c742e4f15b14e12a8d5493ec31949d578b9894bd3849ec6c284e5d259c12a8d5493fe82989deff3f894bd3849f5a7884ea9f6ec924,by decide +kernel⟩
theorem r2_341 : Covered 2 w2_341 := .branch w2_341 2 r2_342.cover r2_343.cover
def w2_344 := cut w2_340 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_344 : Block 2 w2_344 :=
  ⟨6,0x44c548845409d36290d789625dffe129ba82a14606f4304c54884548bae72953ba9e25dffe129fc79e14841f532131522114cf565ca28f5938977ff84a54eea850ad40cc131522114f0945ca3af0e58977ff84a65d1d8513f678c912cbea094b7ca98a1ced2989546aa4a4907fe504bf25c12cbea094d94cfca2f0dd189546aa4a5a0d8c50df45cc84b2fa8252107d52808d69e2551aa928bc37493dd3b8b04b2fa825299c06285314b62551aa92901f1a9402f25b24131522115421bbca65d1d78977ff84a8ef6e85299c05c131522115600de8a760c998977ff84a9e2e6c531dae2c84c5488454421722930ee1625dffe129d83269472fd4704c5488454bcce829736a1625dffe12a168e21494c4cb244b2fa8253e60192901f1a62551aa929a9a5b145b3d3304b2fa825461b7c2944f8562551aa929e8814147d4a67212cbea094c76b8ca269f0789546aa4a513e16509ce26c12cbea094e71b30a37c88f89546aa4a6157b25128654c92,by decide +kernel⟩
theorem r2_340 : Covered 2 w2_340 := .branch w2_340 1 r2_341 r2_344.cover
theorem r2_336 : Covered 2 w2_336 := .branch w2_336 0 r2_337 r2_340
def w2_345 := cut w2_335 2 true
def w2_346 := cut w2_345 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_346 : Block 2 w2_346 :=
  ⟨9,0x89435a189e9bb764c7369fc4a1ad0c4fef5ed269253e709435a189cdca124c33915c4995ec44dca22b25c4d15609435a189e275124ce6343c4995ec44e72185261f910e489228f849c0e6e04b1ec30c49147c24eadd8b25eada7709228f849a494fa4ade477c48965884c7dda72518bc8609228f849b9e8e44b96b1fc48965884d2b30325766ee648250d686284568b1373d1c71286b43144818e89e278458932bd88a10a13a4e73810c84a1ad0c4fb2cdc26c9161624caf622789e11933b766704a1ad0c504bf26271bd98e24caf6227d7aa21365813b2449147c24f4e39d2642e71e248a3e127f446c13748177122596213d2bab49a5e97d909228f849ce70224c48367c48965884dd205e25d09ea609228f849e231644cf312bc48965884e7292d26276bbe4909435a189b17dca4b48641c4995ec44ce6344254e5a5e09435a189c6a6744bff4e5c4995ec44d922c325ab4a0e4250d686265352712b467eb1286b43130cb90894b41d1a24caf6225ffa731289422f12657b112e2ae449359165a09435a189aa7e2a4b8ab90c4a1ad0c4ce23e5258aaf7e8932bd88995ec744ae1241c4995ec44c3ce782535756692248a3e1261f911127be2eb122596212e5ac809281c378248a3e12676ecd12ab1bef122596213120da09401b51909228f8496ad2844976f15c49147c24ae1242247ec01e8912cb109558df8484ce5bc12451f093025ff8946c3d589228f84972c6a049beff6d122596212d8901093134398912cb1095dc416491195dd241286b4313b608849a4248f89435a189cd39224caf639d12657b1138decc898f81698932bd889b914644c097fdd04a1ad0c4f74ee326e4518e250d68627843899356381f44995ec44ed6ff326931c8624caf622734ea7132d6da7484a1ad0c4dfac10261e73be250d686269bb8d12f26b7f1286b431362c200984291fc8932bd889ab1c104b9634fc4995ec44c937a32591143624caf62267434992decbd7904a1ad0c4e4bcb526743496250d686274da57134eeedf84a1ad0c4ddd086263b9d9e250d6862716bcc1332e2fb912657b1137eff749888f758932bd889a777704bd2862c4995ec44d8d78426141a472489228f849b2c09e4bd59c0c49147c24d2639125b1201e8912cb1099e62584ab99ebc12451f0938df70c99050b589228f849b93ffc4c113e2d12259621365e03097bb0798912cb109a51db04b6b71ad212451f0932d6da895dc41589228f849888f764a793b0d122596213044f8c948948d8912cb10973e74649cedf4d049147c24d5b73425cf9d16248a3e1264c93212cb1ddb12451f0933b0d20970713fc8912cb1099734cc4af89ecc48965884bf543525428476244b2c42624d4a92b761ab9249,by decide +kernel⟩
def w2_347 := cut w2_345 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_347 : Block 2 w2_347 :=
  ⟨9,0x44c5488451cc63627863216262a442293215813ecb66f84c5488450f26a72766c5fe25dffe128299f7138a446304c54884518dbd227baa16e25dffe1287881613b4dc13244b2fa82508f89026e1480e2597d4128960ce939b942384b2fa824fb2d9c26c1a1562551aa927889b41337067f04b2fa82505319527182ae62551aa927d9fe59362fb9324131522114bd8e50a1e20578977ff84a4ba1dc5053194c131522114e0ae4ca311b318977ff84a5d78c450ed554c84c548845223387280b5c8e25dffe128c46cc93dddd4f04c5488452b3091285910d625dffe1290d7899405553b244b2fa8251c2c722789d4462597d412929df2941429ff12a8d54946ea7a49f659b790965f504a1daaaa4ed6f4ec4aa35525050a80271a99ce0965f504a3037a24f77566c4aa355250e7695276c110649098a9108a02ba4c4de8e84c4bbffc24f7542e26a16e56098a9108a16989e4f053ffc4c548845047515274a465e8977ff84a02d7244e62b14c4bbffc24fa897e26f89f269098a91089e6d1c04d75826c4c548844e714132680b0de262a4422762f379356832f912efff093a52330999d5058977ff849c464ea4c59b4ad04c548844fd9368271193a6262a442278c7aa936c436f131522113da9cc09c0cd7dc8977ff849e739864d7f154c4bbffc24e7789526861a1e25dffe127652a29358bc679244b2fa824ed3705264db8be2551aa927182ae92fca83704b2fa824f7775426df6ac62597d41278450e9353275f44aa35524ed6f4f2653526e42597d4126f89f293099a2312cbea0935fc5549761385a2551aa926a64ec12df2f5312a8d5493366adc960c239a0965f5049d3240c4cd9ab6c4b2fa824dd4d112632fea62597d41271477a132f881b912a8d54937dcb9c9865c8389546aa49b0c7e04bbe630d241315221145370309f512fb898a9108a1c429e4f39cc2d12efff0942c886c9e114398977ff84a08ba284e99205d04c5488451e0f452822e89e262a44228bb80893f636f344bbffc25147aca27d42dc625dffe1286e8e993ceae77484c5488450283ec27652a26262a442283ae3a13c6e3bb84c548844fba668272d173e262a44228046b193ab170b912efff093e285b09c51de78977ff849fb1b7a4e7b76ce12efff093c6e3bc9b701918977ff849ed67fa4e0b8c2e41315221143075809ed67f9898a9108a218e1a4fb96d2e1315221141572089df9f75898a9108a1428484f4c136e44bbffc250262182766372e25dffe12838f6f13c6f71f84bbffc24fb96d3272ebb9e25dffe128030e993ab75239244b2fa82501554f2733b5362597d4127d42dc937dcb9b44aa35524f7756726e2768e2551aa92784d7c9354fc53412cbea0942b50349e135f18965f504a0842264e9b5d1d12a8d5494046b509cd392189546aa49f4bb244dfac0fd212cbea093ceae789b0c7df8965f5049cf6eda4d149a2c4b2fa824ecc6e626b4b8e722551aa9274dae913388f9312a8d549376865498dfa3d89546aa49c58baa4cc607fe412cbea093e24ef09c58ba98965f5049fac7d24e7d11ae12cbea093c6f7209b795cb8965f5049ed38ee4e0e56ce44aa35524eeb20726c583fe2551aa9279caf71377421784aa35524e7d11b268d4e162551aa927661e8135b656b9249,by decide +kernel⟩
theorem r2_345 : Covered 2 w2_345 := .branch w2_345 0 r2_346.cover r2_347.cover
theorem r2_335 : Covered 2 w2_335 := .branch w2_335 2 r2_336 r2_345
def w2_348 := cut w2_334 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_348 : Block 2 w2_348 :=
  ⟨8,0x2262a4422ad2a8094696a0b12cbea0951da8e0a0c914b8262a4422b551e194b5982b12cbea09560ee78a33d8999098a9108a81327650caa12c4c5488452a3c9627f67236262a442299c0cd9423e23f912cbea094b5982c9f0d70d8965f504a2d31764ea614cc4b2fa82520283227a6edd72098a9108aa361fe5202831c4c5488453c6cd728960ce6262a4422a2806f1470b1c7912cbea094fc1e18a190c7d8965f504a52b6b44fef5ecc4b2fa8253234ee284568af2489435a18a68791a4ffc786c4a1ad0c52728d6278f4a8689228f84a4194ea4eb4829c49147c25138f7f26e9d18e8250d6862a2ca2b1418a8d712451f094cab28c9ff5c0989228f84a4bc0744f21dd6d21286b431467b1349c7ba3389435a18a0553d24d5a1e4c4a1ad0c50c863f27039b7f2248a3e1283151b133bf12712451f093b9b8149811ab189228f849f133ac4cbb738e41286b4314b06ea09f133ab89435a18a2c07304eadd8ac4a1ad0c51f24d727a71ce72248a3e1287dcbb9391838312451f09463af949dcf42fc248a3e128131e79359d8e312451f0942f3bfc9c19befc92098a9108af3620c53f0785c4b2fa82567c39f2960dd3e098a9108b0f1a2e54f5361c4b2fa82576135529e762464262a4422b0bddd14c8d3b713152211535008ca4a77c9898a9108aaa59ee52df2a5e44b2fa8254f536228f926b62597d4129d5bc1144818e712cbea0950b9620a36085fc8262a4422b80573950b961f131522115732640a6ca67d898a9108ac8300a53e6018e44b2fa8255e5bfe2982ee4e2597d412a560a9148ea69312cbea09549344ca57f249c92250d6862aacd311463af9312451f0950cd0f0a25231989228f84a6d9f4050576a0d04a1ad0c56460a529522986248a3e12a93a12945d730b21286b4314f3b124a179dfd89435a18a4fd96e4fe88d7c4a1ad0c5305dca283e81ef2248a3e1295229893e0c69f12451f0945379209d583bb89228f84a3b28c84f4551ce41286b431531c624a3b28c789435a18a70f504510bca7c4a1ad0c540453228ca861f2248a3e129d2540942a1f9b12451f09497cfa09fb157189228f84a5bfe865066587e492,by decide +kernel⟩
theorem r2_334 : Covered 2 w2_334 := .branch w2_334 1 r2_335 r2_348.cover
def w2_349 := cut w2_333 0 true
def w2_350 := cut w2_349 1 false
def w2_351 := cut w2_350 2 false
def w2_352 := cut w2_351 0 false
def w2_353 := cut w2_352 1 false
def w2_354 := cut w2_353 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_354 : Block 2 w2_354 :=
  ⟨10,0x89dabcdcaafae7e5449bf0c4ed5e6e55ba2a42a44ba7709dabcdcaa33284542d0bfc4e813b254d1a5429f20b9609dabcdcaaae072546cfddc4e813b2550f9532a124706489c5bd90a9dba1a53b78f2c4e2dec8552b85d29fc273709c5bd90a912e9e5351626c4e2dec854c7e6429c97317209dabcdcabeb4dc54c7e63c4ed5e6e562fee02a828bb709dabcdcab266d854abaa5c4e813b2554c46f2a31debe09dabcdcab9c63854e915cc4e813b25587beb2a50d4fe489c5bd90aacffac5437c51c4e2dec855a33bc2a3afbd709c5bd90aa0a2ee53d31e3c4e2dec855410cb2a0907af24276af372a5a95c14f1c62b13a04ec951b3f78a6fbc2f8276af372a79aaf1501f2ef13a04ec952aea98a77e369909dabcdca8a07285393e9ec4ed5e6e53fd6e929b04be6276af372a0ec6194e05f27913a04ec9501f2f0a69522389d02764a7a9fca53171d0d04ed5e6e548f20429ea7f26276af372a1eabf14e8837b13b579b9517348ca78498fc89d02764a88e6d0538c2d0c4e813b253f50c929ac8dce27409d92a0a64714de67679244e2dec854248e1299a32e626edf8029ededc94baa96304e2dec85463bd829bb139e26edf802a0dc7714cb3be72138b7b214efc6d4a601e6d89c5bd90a7185a252cd5ced1376fc014dd89d0a56e21389bb7e00a6862fc5283575d04e2dec853ff0ab29a18bee2716f6429e63e914c3f93b44ddbf0053b69c4297cdf4e26edf8029c1f7314b19a734904ed5e6e55304132a239b3e27409d92a748ae94ffc2ab04ed5e6e556bf1b2a42aeb627409d92a92a25150f6d0f213b579b9533315ca82991b89dabcdca8f7f7853e238cc4ed5e6e549ad4f2a00e9b7227409d92a42aeb94f31f4713a04ec950d0d00a73399989d02764a8a69c653b9a9de413b579b95424b44a8a69c589dabcdca972bd054211cec4ed5e6e54d798c2a200af7227409d92a612271502e17713a04ec951c8614a7b26a789d02764a92125453f86f8e49138b7b215286a80a76d38789bb7e00a8b3fa6536deb0c138b7b2153795f4a7eb92789bb7e00a92e55e53ad9c7c84e2dec8543db4429c1f72e2716f642a05c2f14d4475b44ddbf0053f5c94299d8e3626edf8029e1bdb94c20a9b4138b7b2151ec714a786f6d89c5bd90a85521e53910afc4e2dec854494bc29d8438f226edf802a19d9714decbaf1376fc0150070e4a6913c3a49226c59e12a4df0494c9146f1362cf094fe139ca57b39989b16784a86f8a45300312e44ced87c540b3832948020e2676c3e29b30f1948a30df133b61f14e9a770a4d8d8bc826c59e12a6cab314e9a76f1362cf0954563c8a7cbaa3c26c59e12a3afbd94d05d671362cf0952cba9ca702ddbc899db0f8a90dcc253146dac4ced87c53e5d52295760762676c3e2a11e4694bbf183921362cf094e4b98ca54140189a778e0a6935ae5256553c1362cf094f4c790a5c6e7789a778e0a714d685299b37c84d8b3c2532cefa291c85de269de382971b9e147b9e7704d8b3c2536deb12958105626c59e1299d8e3949f2a6344d3bc705324f69291952064899db0f8a600626520bc48c4ca075a52b670f28e076d6099db0f8a682eb4524fae6c4ca075a52f83cf2902b20e42676c3e294cd9c1468e84f13281d69493eb9ca2b102d82676c3e296ddf5947a163713281d694a490c0a33b8f39209b16784a8241ec5324f68c4d3bc7053c9dff296ddf5609b16784a89f7bc53652d4c4d3bc705408101298e3dd6426c59e129d6ce414bc81b31362cf094decbb0a57de6ba269de3829b296a94aa2b57134ef1c14cca7d0a4eaf01a09b16784a7d810e53329f3c4d8b3c253b9fa1297ff70689a778e0a74839052e9ccec4d3bc705371eeb295b7d56922676c3e29c0b7714a490bf13281d694ce2ee8a49106182676c3e29e010b94b4e1c713281d694ddfc68a5149eb9099db0f8a638f76522bb80c4ca075a52d387228f0d97e099db0f8a6b7de252a0b73c4ced87c5329a162936e1ce89940eb4a626ff25224486c924,by decide +kernel⟩
def w2_355 := cut w2_353 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_355 : Block 2 w2_355 :=
  ⟨9,0x44ed5e6e547e05c299eefbe276af372a5fe6a14e0b54f84ed5e6e541724c296a8a6e276af372a2cd8794c6b6039138b7b2150b458ca54ebd789c5bd90a705aa8523e00ac4e2dec853c673e2942714f209dabcdcaa0093a53c673dc4ed5e6e553f7fe2a04601f09dabcdca935de6535f40ec4ed5e6e54dae4229d12a2f22716f642a374eb94cc891b138b7b2152bb68ca6eb057c2716f642a0460214b29963138b7b215126fc4a61d1cfc909dabcdca75f67252b71c6c4e813b2536568d2935da2609dabcdca7e60cc52fd1f8c4e813b253a9462295923864276af3729a3d8914935beb13a04ec94bf47e4a4037938276af3729c5e6514b230e313b579b94d5fe68a528855a27409d929a0e3b1492484b244e2dec8531ad81291001c626edf8029680061475028304e2dec8535f40f2933938e26edf80298a7b11486efdb2138b7b214ac91c4a36b7fd89bb7e00a4ce4e45169798c138b7b214bddf10a3fb6e789bb7e00a559d5451b204ac904ed5e6e543508429a0e3ae27409d929f5e8294bddf0f04ed5e6e5475bdc29c28c6627409d92a1686014ced62f213b579b94f3a500a61ba2b89dabcdca73649052d9b70d13a04ec94e14634a586c5b89d02764a6a30e8528f24bd04ed5e6e54100c029a8c39e276af3729ee7f394c7746f44e813b253c718b2983d25627409d929c9f4f94b4f31749138b7b214e89518a559d5389bb7e00a6b127a5262126c138b7b214f905cca5e2a6789bb7e00a735bd652a7081c84e2dec8533b58c2922258626edf802978a9a147e4a7704e2dec8537de18295ebe162716f6429a548914a2602744ddbf00533465d291f773649226c59e129cca811483f0131362cf094bb5bdca34b96389b16784a66448e51edd01e44ced87c530478428bb80862676c3e292b78194431c33133b61f14a72fe8a2ab3abc826c59e12a0e96614a72fe71362cf094dd60b0a468e2989b16784a76f1e65279b3de44ced87c538a7512903214e2676c3e297099f14675847133b61f14c91470a3c782dc909b16784a509c54513b3a8c4d8b3c252ca65928c20b7f09b16784a4377ee511ce8ac4d3bc7051d00f82868069609b16784a4c424e516608cc4d3bc705216f30288ce1b64899db0f8a3dba0450a1423c4ced87c52347152875a52f099db0f8a3082e05082e66c4ca075a5137d57281ab9fe099db0f8a39718250cd33fc4ca075a517fdd428402d064826c59e129874741485bcbf134ef1c14b110fca397181826c59e129a8b1394971db3134ef1c14c1e878a4233e3909b16784a54e10451adc07c4d3bc70525c76d28b1075e09b16784a5d54b251f4150c4d3bc7052a0a0128d47a364899db0f8a4f367c5133e5fc4ced87c52bd9cd28e3404626503ad2939a97145ec6ab2133b61f148467c8a22c28189940eb4a38d01250c9cffc133b61f14959550a2bb17f89940eb4a4178925111db4c924,by decide +kernel⟩
theorem r2_353 : Covered 2 w2_353 := .branch w2_353 2 r2_354.cover r2_355.cover
def w2_356 := cut w2_352 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_356 : Block 2 w2_356 :=
  ⟨7,0x44ed5e6e5652c332a3a63be2716f642ae106894f7fc4704ed5e6e56cc9732a7c567e2716f642b1eec595197c9b213b579b956297c0a81b6f789dabcdcaa4ab8a53a6156d138b7b2153e2b40a6204ab8276af372b038db9524ca3713b579b9568e484a85a2c5a2716f642abbb6d14fffa73138b7b21544da58a732a03a489b16784aa60a96534a07ec4ced87c549d9792959848609b16784ab5c3d053d22ccc4ced87c551d668299eacb6426c59e12a32f93949e46d7133b61f14f48b34a3c1e89826c59e12a735f214c11e0f133b61f151542c0a4dd1759209dabcdcae831c455776d9c4e2dec856b4b872a735f1e09dabcdcaf638f055f12c9c4e2dec85726cca2ab13c4e4276af372b3f72c9544da5713b579b958732a8a95db45a2716f642af896515208f07138b7b21563a73ca83a597a09dabcdcade3bc2558e9cec4ed5e6e56912742a95c2e689c5bd90accc16c54ff716c4e2dec85604e5c2a4df0469226c59e12b1376a951542bf133b61f15660ab4a784a2d826c59e12b4d7121534b1df133b61f158381a4a8842e3909b16784aac4f14538a750c4ced87c54d2c78297b584609b16784abb287c546f45cc4d8b3c25577acb2a059c16899db0f8aa970b253798a4c92,by decide +kernel⟩
theorem r2_352 : Covered 2 w2_352 := .branch w2_352 1 r2_353 r2_356.cover
def w2_357 := cut w2_351 0 true
def w2_358 := cut w2_357 1 false
def w2_359 := cut w2_358 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_359 : Block 2 w2_359 :=
  ⟨10,0x44f5909857eadeb2b123b1e27ac84c2bb014295657ab304f5909858591682b4e065e27ac84c2be81d31583decb213d642615c9e814ab807a389eb2130ad8a83e555b7e3d13d642615a70330aa626e589eb2130abfab4654cbfbbc4f5909856393cd2a856abf209eb2130af3103e56393ccc4f5909857377cd2aeaf53e89eb2130ae1da7855ac36ec4f590985673e902aa4371e27ac84c2b56b169561328b9244f5909856d47962ab5805627ac84c2b391de1541962f44f59098560c1522a6d720e27ac84c2b23e7f9546650784f5909855a8ae52a3adede27ac84c2af28fa153f45bf13cafe915678c5ca96a56f9209eb2130ae8cd6c55e51f3c4f5909856ac7c92ac0f4c627ac84c2b72c63956f75c7913d642615a09538aaae07189eb2130ad774fc559336be13d6426158815ecaa7580389e57f48abb3cdc54f355dc13d6426159696e4aaee58389e57f48ac28cbe5530412c9213d64261574d434a9424f389eb2130ac1ef6654e04bfe13d6426155bd590a907ab789eb2130aa4fe40543b6c5c13d6426156b0dbca98666d89eb2130aacaa60547b4ecc913d642615513038a8b176f89e57f48a9fa2e054100bfc13d642615607a64a930c7989e57f48aa758045450393c84f5909854e04c02a12e75e27ac84c2a4722d14fcafcb13d6426152b779ca82638dc89e57f48a930c7a53dcfe6c4f2bfa45445fbc29d4e6e62795fd22a32eb614f29ba3904f59098551e2e22a32eb5e27ac84c2a66933950cc9cf13d6426153b0780a8a5c0bc89e57f48a9ad900541d8c2c4f2bfa4548560629f55e362795fd22a524c89502ae0392413d642615929b88aa3c5c389eb2130ad085b2555ad26e13d64261579f764aa029c189eb2130ab42f0254ec1dfc4f59098556fe172a5cf60e827ac84c2b11271954f8a7b13d64261577194caa523c789eb2130ab5651054f748cd244f5909855bdd722a6b63fe2795fd22abb9611530530313cafe915516738a91e407a09eb2130abf11b05513ec4c4f2bfa455b25f42a7f4a0e2795fd22ac09549533315b484f59098555ad272a524c8627ac84c2a8562e151c920b13d6426154a4790a922bedc89e57f48a9eb03c545cd22c4f2bfa45513ec52a3dfddf09e57f48a987030542a61dc4f2bfa454e21a22a24dd4f209eb2130ab2c79e54e21a1c4f59098554727f2a58133e27ac84c2ab271b1533a77f913cafe9154c81f8a935a9d89e57f48aa9faa054b95e7e13cafe9154018e4a8d185589e57f48aa3cbc854877aae4924,by decide +kernel⟩
def w2_360 := cut w2_358 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_360 : Block 2 w2_360 :=
  ⟨10,0x44f59098570046e2a932b9e27ac84c2b38d929524ea4304f590985777f912ad3f7e627ac84c2b75ad61545d6c7213d6426158dde5ca8aee1989eb2130ab4fdfa542bf49c4f5909855015c829e1d86627ac84c2aa12149501eeeb904f5909856b1fd72a6e061627ac84c2b123b2152c4b3b13d642615607854a894e6989eb2130ab807a4548bdc7e4913d642615788630a8cf29789eb2130aaf9fd853ffe5dd13d642615442ee4a7a68bb89eb2130aaa2efa541724be13d6426152a982ca6d615b89eb2130a9d7bc853afb38e413d642615976f78a9d7bc789eb2130abf42ee5485b8cd13d642615643b54a8b361d89eb2130ab9e40a549aef2e13d6426154b0488a7e60cb89eb2130aad60165435083e484f5909854d628a29cbd32627ac84c2a8bad914f7002b84f59098546f38e29bcb33627ac84c2a12dfb94cbb53704f5909854b12cf29defed627ac84c2a341df94dcfe5b244f59098544378129a68a862795fd229fcdc414c08f2704f590985485b8d29c8fdfe2795fd22a1e40e94d1ec47213d642614f7002ca5c7f6f89e57f48a723f8052cd9ddc4f2bfa4535de76294c6cf6827ac84c2a0f83414d779d713d642614fade0ca6535cfa2795fd229eac6194c4de4313cafe914e876f0a5be38ba4827ac84c2aaba281507c19f13d642615657ab4a8c1793c27ac84c2a78eac95004fdf13d6426152a5ab8a76f8cb827ac84c2a989b99510cc2713d6426153a542ca7f480d9227ac84c2a6356714f5630b13cafe9151f7f14a717993827ac84c2a832c61505f29b13cafe9152f8b20a79d27f909eb2130a8c179453a1dbbc4f59098542d90129b703be89e57f48a82f94e5357f99c4f2bfa453e47ca29920146827ac84c2a5093d14f91f2713d6426151b96d0a76216fa2795fd22a2c5dc14e6c91f13cafe9150153d0a6cf22d89e57f48a84b9d85388d9ae4924,by decide +kernel⟩
theorem r2_358 : Covered 2 w2_358 := .branch w2_358 2 r2_359.cover r2_360.cover
def w2_361 := cut w2_357 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_361 : Block 2 w2_361 :=
  ⟨7,0x113d6426163f796cac59eb989eb2130af8e04a5561681c4f59098583bef52af10c5f227ac84c2bb898e1542237f13d642615f9ca68ab14bdfc27ac84c2b5559b1533acfb13d64261586c2bca9440cb89eb2130ab6d0ce543aeead04f5909857237b72aa8bbe627ac84c2b4ae4f9549571313d6426158cae1ca97f9a7a4827ac84c2cea3c715c8dedb13d6426162b08e4acbb7bb89eb2130b22f79456d4795e44f59098585860d2b038db627ac84c2c627aa959fb96384f5909857976eb2ae7902627ac84c2b85d2c9568e48313d642615aa7f20aa7effba09eb2130b00d58a5647cfec4f59098577cbdb2b0e654e27ac84c2b8e398156e8a8f492,by decide +kernel⟩
theorem r2_357 : Covered 2 w2_357 := .branch w2_357 1 r2_358 r2_361.cover
theorem r2_351 : Covered 2 w2_351 := .branch w2_351 0 r2_352 r2_357
def w2_362 := cut w2_350 2 true
def w2_363 := cut w2_362 0 false
def w2_364 := cut w2_363 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_364 : Block 2 w2_364 :=
  ⟨9,0x89dabcdca51796450e381fc4ed5e6e521f2d82839e51e89c5bd90a3e03725043737c4e2dec85182d9127e982f68276af3729908b19460b64313b579b949ad998a229e7589dabcdca56c5b05163441e44e2dec85287c1d2872a7462716f64290e1e5141daf2f484ed5e6e51635d52801b44e276af3728d8f8194156bbb84ed5e6e50f499927c92dae276af3728a208d13f964ab9138b7b2143148a09ec3d5d89c5bd90a229e764fb57fde138b7b214156bbc9de041989c5bd90a14cd404f44abae413b579b947fc1f4a14cd3f89dabcdca49553e50f5a01e13b579b946482a4a10d1af89d02764a287f8850373a5c13b579b9477a288a1ac14f89d02764a3222e2508758ec9138b7b21458d108a00f06b89c5bd90a3603345057fbfe138b7b2143d68089f2f41589c5bd90a286aee503857ac4ddbf0050f54a827f4833649226c59e128a99d293e887f31362cf0943953a49e61eefa2676c3e285a91a93bfe08f133b61f1411a2749d1b343a09b16784a3da8aa504689cc4d8b3c251811f827eba37e899db0f8a2a339e4fa6868c4ced87c50e4d26279b46fe909b16784a0ed7984ebf1e2c4d8b3c24fb57fe272648f626c59e12803c1b13a89d9f9133b61f13f5d1c09c35fa7899db0f89e280f24da7a98c4ced87c4f6759426ff7707209b16784a18c9624f67593c4d8b3c2511458f27dc8cef09b16784a0aff804ef6be9c4d8b3c250a6f0127a4b8a722676c3e28140c513b179bb133b61f141dd8f89e31ea9c2676c3e27dc8cf139523db133b61f140254009d51299c9209dabcdca7617da521c3c9c4ed5e6e52ff88928d80cce276af3729a3be6947ede839138b7b214c66c60a3023ef89c5bd90a4cd834511458ec4e2dec852afdae28b0761f209dabcdca875dd652afdadc4ed5e6e538e0f92922b58e276af3729e9a2f14a37c939138b7b214e9855ca42e2bd89c5bd90a5ef1b851ac0aec4e2dec8533ddf828fadd4724276af37294a6e29450d5db13b579b94b7691ca31f2b7c276af372914cb2144901db13a04ec94772eeca1abe918276af3729399a3945c229313a04ec9489bbf4a24626b922716f6428fdbd09429bc03138b7b214915ac8a1e8cb3c2716f6428c7cae1421e4d31376fc0145088f8a071c6d82716f6428ed308143553cf1376fc0146361d8a10e7b99209dabcdca64a0f25226efcc4e813b252d9a0f28ed307e09dabcdca6d615c526fb8ec4e813b253203362911df564276af37295db51146ee63b13a04ec949bee3ca2dd7658276af3729811e514814e3713a04ec94adc71ca371e37922716f642946f92945018ab138b7b214b54538a315d9dc2716f642911df59448645f1376fc01475deb0a1a837782716f642935da2945b17f71376fc0148800e4a23f06392489b16784a50309e50e4d25c4d8b3c2521715f283bb1ee899db0f8a3d06ba5047514c4ced87c517d2a727ec9b3e826c59e1298812b145f4a9b1362cf09497fb54a22300589b16784a54ebd8515c5cfe44ced87c52791b628710a762676c3e28e3957141d71cf133b61f1483f014a183abfc909b16784a2c1d8850094ffc4d8b3c251ac0af282c00ef09b16784a1e8cb44f9a950c4d8b3c2514062b281c6f26269de38287979193fa8c17244ced87c50c52f227b5397e2676c3e2888c0193ee999f84ced87c505801e277d827e2676c3e28529ad93d2f9ab904d8b3c251f5ba928529ad626c59e1291f005943c3c5384d8b3c2518aecf28432c96269de38289f0a4940e125b04d8b3c251d40a128692d56269de3828c3e391421399b244ced87c515c5d028046b162676c3e28d2e591415720784ced87c50f0f1527f4f5fe26503ad2851c1593e6d00f04ced87c513b3a9281b92de26503ad287731e13fa45ff2492,by decide +kernel⟩
def w2_365 := cut w2_363 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_365 : Block 2 w2_365 :=
  ⟨7,0x2276af372a1c0fb148baf97138b7b214e7b98ca3217a78276af372a6362594b22f7f138b7b2150bf1b4a45a4bd909dabcdca6c65945152917c4e2dec852c8be028599ab609dabcdca7ea37a51f01b8c4e2dec8535cf8228a99d26489b16784a60916e50f184dc4ced87c52690bb2828887e09b16784a72f602519060ac4ced87c52fe7d328793536426c59e1291692f9404a63b133b61f1464182c9ee16ef826c59e12961da0942d48d3133b61f148a5310a02ba4b9209dabcdcaa9ffb6535cf81c4e2dec854bb28d2961da0609dabcdcaba7e1e53eb983c4e2dec8554133b29aa4a2e4276af372a40c2214a1f073138b7b214fae610a3da8a98276af372a8447014e0bc0f13b579b95288198a63362fa2716f642a3a63c14a0613b244d8b3c254254312914a61e2676c3e29c724c14636f4704d8b3c254ad6d1295e3abe2676c3e2a0c4d39488ce1b21362cf094d52518a2a339d899db0f8a578eb050b4c4ec1362cf094f7fc48a3d06b9899db0f8a6940fe514dc0bc92,by decide +kernel⟩
theorem r2_363 : Covered 2 w2_363 := .branch w2_363 1 r2_364.cover r2_365.cover
def w2_366 := cut w2_362 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_366 : Block 2 w2_366 :=
  ⟨10,0x89eb2130ae2ffb254019e3c4f5909855c18e12994a72627ac84c2b2553314efe907913d64261559ce94a59718989eb2130abe303053632c9e13d6426152526eca51b33789eb2130a7f8eaa51f0b18c13d6426154883c0a64c99589eb2130a91844c528bcb1c904f590985814b9c2a91077e27ac84c2b673fa9514151313d642615d34f4ca9b710dc89eb2130acecff653f51bcc4f5909856f65982a40c21f09eb2130ab5440c53b945cc4f5909855165b529908b1609eb2130ac59eba5446b00c4f59098559b47229d85f664909eb2130a9ddc4c52ea528c4f590985457d4f2927448e09eb2130aaf63445381af2c4f5909854e644b297424fe427ac84c2a0cf4b1483976713d642614e06bcca3c06df89eb2130a62b70c5171434d04f5909854a950f295493f627ac84c2a09aee949eed2f13d642614ea4340a41d05fa489eb2130a77f48451b1874c4f5909853264cb28c127ee27ac84c295d27e9444d24f413d642615141514a5749f989eb2130a7cd322524db62d13d642614ee5174a43e5af89eb2130a60ab2251b1f02c4f59098534ef5c28ff83e72427ac84c29742501450a27f13d6426148bacbca1a5cf989eb2130a4f76985123894e44f5909852005ca2851ce0627ac84c2926db1943d266384f5909851924402819a36627ac84c28f03f394214c17904f59098537c48728f03f3627ac84c2963a12945ca9c713d642614c4584ca3808ebc89eb2130a5333405144119c4f5909852e40da28c9054709eb2130a45a7e85124435c4f2bfa451dfcb5286ac83609eb2130a4f11825172813c4f2bfa4522bb0f2892369649209eb2130ac03f4454135dcc4f59098556f4ae29be243609eb2130ad074fc549f887c4f5909855f30df2a0557e6427ac84c2a99a3994cf89c313d64261527e220a622c2589eb2130a86da0452a5e21d04f5909855b7f3129e6c36e27ac84c2a932ba14e85a2313d6426151ee9fca66f1bb89eb2130a97e54e537e4dde4913d64261536e21ca69deb789eb2130a8e6c9852e40d9d13d64261511ac04a56c5af89eb2130a72e56a524aa9ec4f5909853ddff0294a6e27209eb2130aac2d0453ddfefc4f5909854facf429ba5d0e89eb2130a99d67e53477ccc4f59098542375d296ed23627ac84c2a33ca614c941e39213d642614f10b18a4f118189eb2130a8155fa52c26aae13d642614d685b8a418dfb89eb2130a742d125257266e44f59098532d16928ef450e27ac84c29ba5d1148a658f84f5909852c26ab28dfa2562795fd2293b12d945c732f04f59098530ae06290549b62795fd2295f978946f6d3b2413d64261513f5f0a615c0b89eb2130a9275225351f28e13d642614f9d6e0a540e0f89eb2130a857e9452e8538e44f5909853bafd9295f97862795fd229b8132149ccd1b04f5909853ffe5e2983693e2795fd229dacdc94aeda87213d642614d47ca4a4a8e6589e57f48a60da5052082b8c13d642614e5e994a539d2d89e57f48a69a2a25251360c9249,by decide +kernel⟩
theorem r2_362 : Covered 2 w2_362 := .branch w2_362 0 r2_363 r2_366.cover
theorem r2_350 : Covered 2 w2_350 := .branch w2_350 2 r2_351 r2_362
def w2_367 := cut w2_349 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_367 : Block 2 w2_367 :=
  ⟨8,0x89eb2130b46faca567c344c4f5909859191612aa69de609eb2130b63c53a566323ce13d6426162b0a94a9af06b89eb2130af135c65479c6dc4f59098563789029d1f28e27ac84c2b5f5a0150e07d7904f59098599d80d2af8c0be27ac84c2c415ee9565867313d642615d02b78a98d89589eb2130af7b340554ffdae4913b579b95fd9d78a833c6789b16784ad9fc9652e210dc13b579b963aeca0aa70eed89b16784af99bd6540993ac84ed5e6e566323d29a20436276af372a8556b149aea8b13b579b95658674a60916dc89b16784aa70eee5209b0bc4d8b3c253d975e28975a7e26c59e12a34a1b147318d7904ed5e6e57641fe2a34a1ae276af372b0e19b14e5ec0313b579b95a747cca84a861c89b16784ac832ce533819ac4d8b3c254f39a32932157e26c59e12abc50c14bd8e4f92413d642616fc8844aec83fb89eb2130b9692c85851482e13d6426169ef9b0adecb2f89eb2130b2d0dc8569d1f2c4f5909858a8ce22ae9f876827ac84c2da422195f9ca6713d6426168eec90af1ff2f89eb2130b30296656cc972d244ed5e6e59cdc082b20cb3626c59e12c5b1c41546c3fb04ed5e6e5a9d8dd2b9b336626c59e12cc67589585eee7213b579b9614520caaf142f89dabcdcae3201654ad6d0c4ed5e6e578ff982a982a57226c59e12b9b336951403771362cf0957e1fa0a70572589b16784ace6a905409d35e413b579b964ae6b8ace6a8f89dabcdcb00453255ae1e7c4ed5e6e586faf82b1376a7226c59e12c0bf979554b3db1362cf095ba5144a9175cd89b16784aeb4e0455086eee492,by decide +kernel⟩
theorem r2_349 : Covered 2 w2_349 := .branch w2_349 1 r2_350 r2_367.cover
theorem r2_333 : Covered 2 w2_333 := .branch w2_333 0 r2_334 r2_349
def w2_368 := cut w2_332 2 true
def w2_369 := cut w2_368 0 false
def w2_370 := cut w2_369 1 false
def w2_371 := cut w2_370 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_371 : Block 2 w2_371 :=
  ⟨9,0x898a91089e60a044c300f1c4c548844fe0e022678cbc7098a91089c8daa44b3b7abc4c548844efb7d9265759b625dffe1272a366130065e7244b2fa824dde708256765c62597d41274a48312e5a3db84b2fa824cf197924eb244e2597d4126d5ff012a8b653904c54884508aefa26d5fefe262a44228975a81397e0cf84c548844fa97e926b53ffe25dffe1278294b133018bb04c548845051110270faf2625dffe127d7ae8135e083f244b2fa824f43f91262b773e2597d4127f672393440b9784b2fa824e5f834260a6ad62551aa926dc43692d9f46704b2fa824f0c6432667c0ee2551aa9273410c93095ec32484c548844d5a569257adcce25dffe1265759b9290e1d704c548844e1333625dea8e625dffe126b540012c396eb21315221131ab07093f8b5d8977ff84977aa3a49481c2c13152211349fc2495916418977ff8498fb1304a17cd4c912cbea0930065e891b47498965f5049980c5e4a5dd7bc4aa35524c14d5b24d5df0e42597d4125872dd92248b5712a8d54929775f08fb509d82597d4125e8d61925952ef12a8d5492c91474916249b92098a91089d8a7fa4c7d897c4bbffc24e1f5e525e8d616098a91089ee16f04d36a60c4bbffc24ecd8c02646e06e4262a44226ef11e9301791f1315221135a5f68971aeb5a25dffe1269b53092b7f15704c548844e8d9a2266095be262a442270d7ea1312bbb744bbffc24de8e85260bb5ee25dffe126bac1392e814134912cbea0935e08409648a3989546aa4999f03c4a75730c12cbea0938a446497c6dbb89546aa49b068564b37a69c84b2fa824c8dc0e2518450e2551aa925f1b6f125fef0704b2fa824d42dcb25b61c162597d41266754192bd0dcb44aa35524c9b718255fc4ce2551aa926133449291a71b49244a1ad0c4c86f7e24b39fa6250d68626a16f7128d60fb84a1ad0c4b968f7243547de250d686262b774124f778f912451f092ca6c748ff24b989228f8497d737a48ce36de12451f0928d60fc8df00b389228f8495f837247d2631e41286b43137df4f895f837189435a189d4c29a4bbb50ee1286b4313440b9894128f789435a189b852044b7a05cc4995ec44d1baa325668dae489228f84994ca92499b4c8c49147c24d5a1e525305bc709228f849776a1e48a4882c49147c24c736a0250f5a56244b2c425e4e4e125bb2972484a1ad0c4aa2d9523b51206250d68625b3e8d123e018312657b112ae53dc90854d5909435a1893577c44721186c4995ec448f80612332eeb609435a1894eae6247fb4f3c4995ec449c508223a1e0ae489228f84927bbc845f2f3dc49147c24a0947c2369662f09228f8490854d644e9cddc49147c2491308e23453876244b2c4242fb681173d4d3241286b4313095ec4938a1038932bd8896f40ba491308dc1286b43133706809514c7b8932bd88986722c49db9e5c84a1ad0c4b37a6a2466a96624caf62254531f1206516304a1ad0c4bf2a0e24cbbc1e24caf6225a43211239b0b32449147c24acd1b6242fb67e244b2c4250f5a591ea8adf049147c24b89a2b2495a72e244b2c4256f23c121e5afb212451f09276e7988ec71658912cb1092569cc46ac1a0c12451f092a72d309068e7b8912cb1093df1764780828c924,by decide +kernel⟩
def w2_372 := cut w2_370 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_372 : Block 2 w2_372 :=
  ⟨8,0x2262a4422614239123735e71315221133d516c937badbc262a442259654711f4f167131522112ff9ea0917481dc8965f5049722898475f981c4b2fa8249bdd6e2328c22e2597d41254b3e311cff3a7904c548844dbac2f254b3e2e262a442273c82d92d9c7bf84c548844cc896d24cc10ae262a44226c5a44129b70bb912cbea0931743d0924fc7f8965f5049a42b7049ff57ee12cbea092d9c7c0904a37f8965f50498601e44901d09e484c548844a2d7e32363531e262a442258224b91ecb3cb84c54884492aaba22daaa36262a44225034cd11a9d80f912cbea0922e903c8a7e4918965f504933042c46336f5e12cbea091ecb3cc88509e18965f504912c2fc4522d59e4131522112f4ca18912c2fb898a91089934d344970e1de131522112b698348f20833898a9108974ca8e492821ac4bbffc24af5b9a2438303648965f50494db85e471e710c4b2fa824b3b7ac24004a070965f50492e1c3c4613c14c4b2fa824a43876237dc1d72489435a18944dd0845dab60c4a1ad0c4927e402263a44689228f84916bd46444dc9ec49147c247b2656219a50968250d686257ca3211ec99571286b4312f0f72c9121f99c250d68624ffabf91aab9bb1286b4312b3b2e48f1e0d7c89228f8494c09f04635acac49147c24890fcd22949366248a3e124b39fa918544c3921286b4311cff3a8875e92f89435a18904a38044ac28de1286b43118cdbd8852513389435a188e3ce224396072e449147c246aae6f210b4c9e248a3e122cfa5d103cdf1f41286b43124074288b3e97389435a1893ac9144689266e1286b4312002504891edb389435a1891b474a457f39ae449147c2478f06c220c2216248a3e1243547e11428fe3849147c2468926721816cee248a3e123b512090fec837924,by decide +kernel⟩
theorem r2_370 : Covered 2 w2_370 := .branch w2_370 2 r2_371.cover r2_372.cover
def w2_373 := cut w2_369 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_373 : Block 2 w2_373 :=
  ⟨8,0x898a9108a16063c4be105bc4b2fa824f5a97a2538be46098a9108a4242fe4d7c835c4b2fa8250c753c260d0ba64262a442276c83012b8d64f1315221137a309493c3fc7a2597d4126be41b125bdc8312cbea09322251890d30c5a098a9108a096cd84c88945c4c548844f63b4725c8a25e8965f5049df4e0c4b2245bc4b2fa824e0f7552513741e92250d68626ffbc7123ecd6b12451f09327a88c8efbc1b8250d68627bbba092ac617f12451f09388938c92851b7909435a1898342ea47f4863c4a1ad0c4b2245c2374dea689228f8495630c046723e7c49147c249b595b22b122568250d68626d203a926d656b1286b43132d64f8916bd45a248a3e12623fd012108f4712451f092d576b48e7bfa9a48262a44229ad48293be9c1712cbea09486757c9b480e98262a4422a459609417384f12cbea094d4f1fc9e230f79098a9108a3465ba4e0f754c4c548845016d942690adbe262a4422861b5a13779c1f912cbea094173850996b27b8965f5049d906ba4bc3dcac4b2fa824f7a2bf26437bef2098a9108a5c421c4f7a2bec4c548845169a1c274a482e262a4422904d8613d0fe43912cbea094696a0c9c576cf8965f504a04b2544d42dedc4b2fa8250caa1326fbe9ef2489435a18a1a8b504c47f9fc49147c24f89fa925ec4b3e248a3e127537dc12b9849341286b431485fc549d4df6f89435a18a27f31c4dc0f80d12451f09435e2a09aa8bb189228f849ff8f0e4c6b057d21286b4313c461f096abb5989435a189ae850a4a604f7c4a1ad0c4e2bb682594d8e72248a3e126e07c0927c03df12451f093069ffc91ece9189228f8499afbd049c664be41286b431419229899afbcf89435a189db8fb24beb9bcc4a1ad0c4f86b8726532a472248a3e1278f4a892df9ce712451f093638e84951d25b89228f849c7ba344b4f4b6e492,by decide +kernel⟩
theorem r2_369 : Covered 2 w2_369 := .branch w2_369 1 r2_370 r2_373.cover
def w2_374 := cut w2_368 0 true
def w2_375 := cut w2_374 1 false
def w2_376 := cut w2_375 2 false
def w2_377 := cut w2_376 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_377 : Block 2 w2_377 :=
  ⟨9,0x89dabcdca387fae4ee0af9c4ed5e6e526a03027cb3d7709dabcdca1c16f84e9d94ec4e2dec8503c43c26f9a8e609dabcdca3150584f54ad3c4e2dec850e8b392756a696489b16784a0f98c04d8b487c4d8b3c25127f9327236a8f09b167849f2cf5e4d479aec4ced87c4eef57e264d34ce09b16784a08b3724e04878c4ced87c4fa135f26ad2b4648276af372984f56941166e313b579b94e8f948a31d96389c5bd90a610ba050ee4a8c84ed5e6e522e0e3280287762716f6428c765913d81d4304ed5e6e52cb8c5285779ce2716f6429175f31403414b244d8b3c251ccded277dbec626c59e12935d5193ea5fa384d8b3c250ee4a9275d41862676c3e282643f1384ccd704d8b3c25190bd427b4e5762676c3e2878c2713b14ff32484ed5e6e4ffaadb26d772e62716f6427aa56a1340b8c304ed5e6e50a855e273519b62716f64280287793704aef213b579b93c474009a6cd1189dabcdc9d389984cbd244d138b7b2139a8cdc9912fe189c5bd909be7b7e4c0f4f4d04ed5e6e4fc36e726f9edf6276af3727a7f81135f314344e2dec84f1ea1126a4fd062716f6427552ce93348123491362cf093ab534c98aabf3899db0f89c090f24ba6546c1362cf093d81d449a2d655899db0f89d750624c6ac1bc84d8b3c24dc12bc25aff5fe2676c3e268b59592abbcab04d8b3c24e78762264f504626c59e12701b031309717f44ced87c4dd0e7f25bc013648276af3728a7cd813e48c8713b579b9437d9409e3d421a2716f64285779d139e1d8704ed5e6e51f0b19281f032e276af3728c127f13f31ac744e2dec8515291827cdadde2716f642871c1013ca402b484ed5e6e506e84827552ce6276af3727d3a1e938d568f13b579b93ff3df49d1e28fc89c5bd909f98d644e03605c4e2dec84f5a20026c6c7168276af372860d6e13d687ff13b579b9444d2509f5f211c276af37282889813b9c8cf13b579b9428e7049e7b1bbc89c5bd90a0e79484eb5f1fc4e2dec84faf909272116e62716f642801b4513a67e4f9244d8b3c2500d05326e873f62676c3e27b4e579349fc2304d8b3c250b3357277bb01626c59e12821b9c13a10fff44ced87c501298f26ef11e6426c59e127948059356bf771362cf093ad7c8099c8a63a2676c3e2742200132c4b0b133b61f13841a1c9873453a09b167849fa60be4e10686c4d8b3c24f0cbe026cdeb9e26c59e127b0f57937d427f9133b61f13cc3de09ad2fb3899db0f89d7e3c64cf419bd249,by decide +kernel⟩
def w2_378 := cut w2_376 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_378 : Block 2 w2_378 :=
  ⟨9,0x113d64261537dd30a2f59db89eb2130a6cb35e5093e57c4f59098540542828a152af227ac84c29830eb940c1def13d642614e9c850a1c16f7c27ac84c2912dac13d19aa313d642614b29650a13ea7b89eb2130a4561b84ffaadac904f590985606a0829652c9e27ac84c2a4f82b147abfbf13d6426154cc41ca51a4d9c89eb2130a884682518a82bc4f5909854d78362917071709eb2130a6d1d8a514a4edc4f5909852cc17d28542aee09eb2130a8033c851eeffcc4f5909853672af28a7cd7e4909eb2130a50abba4faa2d3c4f590985328967282e6f9f09eb2130a3450c64f65789c4f5909851005d2275ecafe09eb2130a492ca850195d2c4f5909851a9da227ba2a26489eb2130a2854ac4f02846c4f59098509f53e272cb76609eb2130a3d5fe04fb8074c4f59098514a4ee2788e7fe427ac84c282e6fa1385102b13d642613ee01d49bc3a3b89eb21309e86a504d69726d04f59098510905d27a1a93e27ac84c284b84c13b379a744f590985066e38274e265e27ac84c27fa146938983934904f5909853c5cb6288482e627ac84c2a2e95b146bb5fb84f5909852ea2022863557e27ac84c29268da1409181304f590985384e7928b6ccd627ac84c2975294944fae4713d6426149f29d4a19be69a489eb2130a51a4da5066e37c4f5909851eeffd281b1d2e27ac84c28bfbe313f0db9b413d642614ca5394a21ea3989eb2130a51b33850df64fc4f59098521fe172837423e909eb2130a35dafe4ff428cc4f59098513eb9227c05ebe89eb2130a21ea3a4f4ff01c4f59098504a204276ddeb627ac84c284f3f413cd03e3904f59098524e892284f3f3e27ac84c28f01b8140b402b44f59098516130727fe7be627ac84c28d8c3a941444bf84f5909850f14a427c55e8e27ac84c28a145013f7f34f9249,by decide +kernel⟩
theorem r2_376 : Covered 2 w2_376 := .branch w2_376 0 r2_377.cover r2_378.cover
def w2_379 := cut w2_375 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_379 : Block 2 w2_379 :=
  ⟨8,0x113d6426149292989d1868789eb2130a2c2bee4d94502d13d64261410ac7c9a5471589eb2130a1faf5c4df6ad7e13d642613d49850985cd3989eb2130a022bf04cff972e413d642614e84aa8a022bef89eb2130a427ba84f224fbc4f5909852bfdf527ef43bf227ac84c28d8bf893aeec5713d64261497be1c9ef313bc27ac84c2864b7e9372484f13d6426145eb3b89d16a1fc909eb21309f709484c99245c4f590985075a0126b43b1709eb21309d8acc84b9a995c4f590984f86fbf2637593f227ac84c272f7f592cbca1b13d642613c893f0980a66dc27ac84c26b43b1928b168b13d6426138c0e549777c8789eb21309b052a64b076a6c904f59098512c18d27181ca627ac84c28edf8113bc2d5b84f5909850418a3269d847627ac84c287aa7c13aab08713d642614141bc49bffcff9227ac84c27ef43c1360a54b13d642613cd68f499a6cb7827ac84c2849f2c139187a713d642613fb76309b34189909eb21309de16ae4c8b85cc4f590984e461ea25ed34ae09eb21309f545a84d538c5c4f590984f028472652d41e492276af37277546392f0763713b579b93eaca9c9929b35c276af3726fb56c12b078a313b579b93aeec589733af7c89b167849b18f764a52d18c4d8b3c24e5329d2596546f09b167849929b36494e71ac4d8b3c24d602232516bf17209dabcdca0c992a4d60222c4ed5e6e5117a712711fe7f09dabcdc9ef313c4c69ddbc4ed5e6e503077c26efc42e2716f6427c4a24934c90db244d8b3c24f129a425ff3d3e26c59e127e5878133225b384d8b3c24e23fd0258224b626c59e1277057d12f4ca179213b579b933fe5cc937c95b89dabcdc9b924284b511efc4e2dec84d1a45c254dae864276af37260299b925ca453138b7b212d447c0916de8f8276af372669b2e12944ef7138b7b21308a8d493329e79226c59e125ccebe12118f3b1362cf0931a77709255573c26c59e1254dae891ce84a31362cf092dc1188904826bc8276af372745a881308a8d3138b7b21377e21896e08c38276af3727a3354933b1ddf138b7b213a7653c987ab21909dabcdc9b3418a4b27ab4c4e2dec84cec7782539a18e09dabcdc9cb2dda4bf633fc4e2dec84daee5d25a293fe489b167849a6486e4a06999c4d8b3c24df351d25c654b62676c3e26a3cd792b6983321362cf0930f5644937a4f9899db0f8971952e49054ffc1362cf09340b8c49524f81899db0f898aabf449de27bc924,by decide +kernel⟩
theorem r2_375 : Covered 2 w2_375 := .branch w2_375 2 r2_376 r2_379.cover
def w2_380 := cut w2_374 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_380 : Block 2 w2_380 :=
  ⟨8,0x89eb2130aba59b45161055c4f5909854919ed2804f0ae09eb2130ae19ca652cd16ec4f5909855d52ee28c09086427ac84c2a09efa13e0399b13d642614b345bc9e2fbd189eb2130a3cd6584e22ad5d04f59098555c080287ebd6e27ac84c2a0fa209425e7c713d642614d01c1c9f5654da489dabcdca6971a64eacf9ec4d8b3c2520075926a50cee09dabcdca931c7e502fd4cc4d8b3c25357e6e276c82fe4276af3728c0908936dd30b13b579b9425e7c8997c91fa26c59e12817ea69314229b1362cf093d0c26496a6f61a09dabcdca5bb5364f43098c4ed5e6e514d209272994e6276af3728fe04113c4a68f91362cf09465c5b49bd184989b167849ffc5c44cf545ac4d8b3c250b281626dd617724827ac84c2c182411507d10313d642615c05afca5bb535827ac84c2c9f1bf95564a3b13d64261605ea34a842625909eb2130ad192c4525ef86c4f59098555928f28fe040e27ac84c2a40b169445e9c3413d642615e9b918a74e42789eb2130acf868a5346e3bc4f59098551908b2935017e27ac84c2ad583d14c27ab39244ed5e6e55ce3f528cb8b6626c59e12a4b54d1412d9af04ed5e6e56ed0522972492e26c59e12adf1c19468cb73213b579b95084c4ca16502b89dabcdca5491a64fcb0efc4ed5e6e5346e3c283e62ff226c59e1297249313d8ed1b1362cf094580f909cf20b589b16784a40f3884f30501e413b579b95534ef4a40f38789dabcdca7c679c5127f92c4ed5e6e5479c6e28e66f67226c59e12a0cf1a1430dacf1362cf094aa33d49fc1c0389b16784a68810e508aef9e492,by decide +kernel⟩
theorem r2_374 : Covered 2 w2_374 := .branch w2_374 1 r2_375 r2_380.cover
theorem r2_368 : Covered 2 w2_368 := .branch w2_368 0 r2_369 r2_374
theorem r2_332 : Covered 2 w2_332 := .branch w2_332 2 r2_333 r2_368
def w2_381 := cut w2_331 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_381 : Block 2 w2_381 :=
  ⟨9,0x89eb2130bae44ae55771d9c4ed5e6e5b210db2a51606e276af372c34f7894b7b75713b579b96636198a876011c827ac84c2fa316115fc201f13b579b97446564ae4901d89dabcdcb72b39a557e416d213d6426169476a0a76727f89eb2130af0eedc51e4a95c4f5909858b413829a5c6972276af372b5fc941443c9bf13b579b95fc2020a4f6b5fc276af372a8572d1423aadb1362cf094f163e89e663158276af372b24dc994801d631362cf095437b3ca16063b9209eb2130b8a5d405649b92c4f5909859cacee2a4c71f627ac84c2d6669f15738fd3913b579b9642cf5ca79b25989dabcdcb421f9255076d4e13b579b95dc601ca6afcdb89b16784ac7d356521217ec13b579b9620e198a92d53389b16784aeb1ebe535a904c9244c5488458c0a2d29015b6e262a4422af7c8d140c948b131522115c9203ca347137c89435a18aca09ee4f4e6a5c4a1ad0c53635cd26b81056250d6862a555da13be034b904c548845acf1c22a555d9e262a4422ca60b414be951b44a1ad0c587e59d290fb2a6250d6862aed2d99418f2171286b4315bce6cca36a701c9098a9108a8760124e5517cc4c54884557e41727ebe02f098a9108a4f6b604dd1be4c4b2fa82512c23226353246098a9108a79b25a4f5a979c4b2fa8252888c126ffbc6e489435a18a3471384b83d20c4a1ad0c52fa547268f630f09435a189faf80c4afccd9c49147c24e7e06b24c45aa609435a18a27d6fa4c9ea22c49147c24feff15259bedde48262a4422b550ec144fadf3131522115effa4ca517a6bc262a4422a83b6a9431d4ef12cbea094f2f7ac9eeee818262a4422b152db1486757b12cbea0953de85ca1a8b4f92250d6862a1c2f593a7042f1286b431557c9309ffb933c250d6862945e9b1388938b12451f09451cb2c998f6798250d68629e058993e27ea312451f094a15c449c751f3924827ac84c30692fc96843f2313b579b97add2bcaf7fd25827ac84c310e74096f86f5713b579b980635f8b35bf41909eb2130bc0f7005883865c4f590985bbb30e2b76828e27ac84c2e4b6dd15fd9d77913b579b96c0b4d0ac54b6b89dabcdcb7c37ac5737a70e13b579b96603d34ab7c70589b16784b0bc6fc548b2c0c13b579b969ab648ad9fc9589b16784b29ef6455a5500c904f590985f773122d356c8e27ac84c2f0cc46163aec9f44ed5e6e5d6a4ee2c183c7e276af372da113f95aa8f0b13b579b9701f024af3620bc92262a4422e47bae95bce6cb131522116c8bb04aabe497a250d6862d2d4ec1522e6b71286b431639f150a5dc0f9a098a9108bc11dca576c0f9c4a1ad0c5bed0352a8dc5c64262a4422c606b514f02c4b1315221166b7e84a9bd829c262a4422b9bd3894d4f1fb12cbea095834c20a42fe298262a4422c183c8151da8df12cbea095c37108a68791992250d6862b37fd09451715f1286b4315db03e8a4eb43dc250d6862a6f60a9435e29f12451f094eb11049f24e6f8250d6862af3a66148329d312451f0952f4044a1a248992098a9108b5109c855e74cbc4c548845b50b7c2b6dbdaf098a9108b22bbb85583b9dc4b2fa8257fa75f2a2ca2ae098a9108b3d191e5559a61e44a1ad0c585478b29c7670e250d6862c951771524a49784a1ad0c56db7b629956516248a3e12adc6fb147e0c8304a1ad0c57bc58a2a19a1de248a3e12b507be94c2401f2492,by decide +kernel⟩
theorem r2_331 : Covered 2 w2_331 := .branch w2_331 1 r2_332 r2_381.cover
theorem r2_111 : Covered 2 w2_111 := .branch w2_111 2 r2_112 r2_331
def w2_382 := cut w2_110 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_382 : Block 2 w2_382 :=
  ⟨8,0x44f5909869d6b412e6974d6262a44232d815d95fa213304f5909800000013041937e262a4420000000970259cb213d642619331eb8b3577d789eb2130c0dec6e565b45bc4f59098621917b2c6051672262a4422f688b11526e22b13152211820c9c0ae1c12fc262a4422dedd1214f1b4f31286b43165f1410a23eba58262a4422edd380959413db1286b4316dde698a79ec0b9209eb2130ce2641c5dba700c4f59098637ed632d678e0e27ac84c32531211723dd739131522118c73e48b24ea37898a9108be9fa2e587e59cc4a1ad0c5d2655b2b0f69a6098a9108c1445f458186f3e4913d642600000004c639f23898a910800000025efccc9c13d642600000004c996845898a9108000000260f46c0c84f5909800000012f047726262a4420000000971c59cf1315221186dbeecb389c57898a910800000025b2b58ce413d642600000004c525c7189eb21300000002603eabdd131522100000004bd64151898a910800000025c51d5cd26,by decide +kernel⟩
theorem r2_110 : Covered 2 w2_110 := .branch w2_110 1 r2_111 r2_382.cover
def w2_383 := cut w2_109 2 true
def w2_384 := cut w2_383 1 false
def w2_385 := cut w2_384 2 false
def w2_386 := cut w2_385 1 false
def w2_387 := cut w2_386 2 false
def w2_388 := cut w2_387 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_388 : Block 2 w2_388 :=
  ⟨9,0x44c548844a02dab22a327de262a44225ef76f9190c91312cbea09298ae9c89737699098a9108939ab6643d89b7d1286b431237d2cc84fd86f8262a44226cc63f1211d7af12cbea0930aa7ac8d7301d8262a44227998c59289648312cbea093746f94914f4379098a91089738cf6461ab92c4b2fa824a259212240ae26098a91089a9433c491d3c4c4c548844c508a724086dbe8965f50497c20b8479a5d2c4b2fa824ae35942344686692250d686255af2d9148d50712451f0924e94588708bb18250d686263532491c88f6f12451f092bf33688b2a071909435a18914f43842deda9c49147c247223dc20fb5f7e09435a1894e2f9244f8a26c49147c248fb35b21afed4e49098a91088f56e9442165bdc4a1ad0c44815c52062bd7e098a9108932257a44fd824c4c548844885aff21edba268965f5049021b70426e803c131522112d4dec48e00977898a910894a5a3245eb664d12cbea092787f908ae5a898965f50491b9af444583bdd2131522111dd8764846c8978965f5048bd6cca418f2cdc131522112539c6c89a401d898a91088eb1d8443b3edcc4c5488448463cf225cd66f22597d4123e9e2d10ce35eb12cbea091b1a9908428e75a489435a188d11a1a411bde0c4a1ad0c486986321ee6b46250d68623afcc110af0813449147c246e9bd5211ee8be248a3e122ed5b09045a18b484a1ad0c44583be20207e8e250d6862328c23106592631286b43114fc92480d62d7a248a3e12263a448fef1fcf249,by decide +kernel⟩
def w2_389 := cut w2_387 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_389 : Block 2 w2_389 :=
  ⟨9,0x44f590984fe894e247b16be27ac84c28c6b25931b78f313d6426140accd895ddd39909eb21309bcb5144852c7fc4f590984c6de3d238e4d2609eb21309f3b23e4a530f8c4f590984e33a8524650636489dabcdc9a0755c46a76fec4ed5e6e4ec2e3924b431be26c59e126aa1c091f67c1f213b579b92bbba748b7ffdb89dabcdc99865984738d1ec4d8b3c24b4bd7e22cf76ae4827ac84c298a5d0938cea1313d6426146f9a309986597827ac84c2a404d693f64f2713d642614cd501c9cebf17909eb2130a26cf124c2e2bbc4f590984fd93ca25deefce27ac84c2770f0792ad32e3413d642614aca5b89bce75989eb2130a2c20ac4d7abc2c4f5909850727b2263e05ae92276af37283139412d2f5f71362cf093c02928939ab658276af3728f254b13431c7b1362cf09423aadc9738cf5909dabcdc9cebf184a41ebcc4ed5e6e4d7abc3249a015e89b167849a18e3e48be842c4d8b3c24c0d19c23d5ba4e8276af372804f0b1303466f13b579b93c5f7a496143f3a26c59e127567cf92a62cef1362cf0936dd30c9322579a4909eb213097a88444630a47c4f590984da07702413f97e27ac84c261715e11ec4e3313d642612c97c388d27d73a427ac84c24d9bb411512bab13d642612e554ac8e17d6f89eb2130951471245eb5a9d13d6426128679988ae3ef789eb21309213d7a44b81d8d244ed5e6e48ca0c7226c46e6276af37255a65c91868f8f13b579b9269f45889ef0c9a26c59e1249a01611133607213b579b91a4fae887e239789dabcdc912d9ec43673cae413d642613d2fca4964be1b89eb21309ca3c9c4a19e65d13d64261379ceb4934fa2b89eb213099d26684896cf5d04f5909850d92cf2674999e27ac84c27f404692f9ec6744f590984f80e6725bce65e27ac84c26df498929cf92b13d642613a30d1096aa951c909eb21309aa910a4909ebcc4f590984c53c5223faef1e89eb213097cf6344781a14c4f5909849fab7f23340fce27ac84c25714db91d9cbcf904f590984e2804e25714db627ac84c2779ebf12f07dc784f590984d2c15024ecea0627ac84c26fe43392af9b17913d642613307ed892d46b589eb21309b28a064a50f1ae13d642612f07dc890b93f389eb2130993248c4948e0de4913b579b931f02d89043f3789dabcdc96f3998470baafd1362cf092c287e88d280a789b167849406cde45780b4d04ed5e6e4d534662501b376276af37271156b12b9b3df84ed5e6e4c56088247c687e276af3726951c592786a6391362cf0932f9240910b5fd89b1678495cd9f047761d8c4d8b3c24bc1d8e243363ff24276af372539f25917c3b5f13b579b921ea4d489a329789dabcdc92d46b645d9999e44d8b3c248f8d10222bac3e26c59e123f51e490cc6e8f413b579b92d552a48fd479189dabcdc985cd3a48d8b5ce13b579b92943c6c8daf0b389dabcdc965e50e47cbd3ae44d8b3c249e1a992331279e26c59e12560f1491d63b0784d8b3c248d8b5d22a50e4e26c59e124df2571191b97b9249,by decide +kernel⟩
theorem r2_387 : Covered 2 w2_387 := .branch w2_387 0 r2_388.cover r2_389.cover
def w2_390 := cut w2_386 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_390 : Block 2 w2_390 :=
  ⟨5,0x227ac84c251812b91da283f13d64261388fe288f59d2389dabcdc9644314464d8a3c84f5909849e473e223d7e66898a91089002cf041ce76ac,by decide +kernel⟩
theorem r2_386 : Covered 2 w2_386 := .branch w2_386 2 r2_387 r2_390.cover
def w2_391 := cut w2_385 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_391 : Block 2 w2_391 :=
  ⟨9,0x44f5909852a6c82258e349e27ac84c2afad269366f66f13d64261505407496e604fa276af37299a8d212b6faf713b579b9451832893e54a3a427ac84c2745abf1250a14713d64261489e78094eccdf89eb2130a059b104988925d13b579b93d2443890402f592262a442265317a120b66f31315221141770bc91021d589435a189adbbe6470f782c84c548844c5039422a7912e827ac84c2c69e359451832713d642615c4d3fc9e9221ba276af372b1ee3e9397a9d313b579b94ba9ef498a072789dabcdca8e33e44e2330ae413d642616d3bdf4a8e33e389eb2130b3550ec5299748d13b579b96376d2ca3763d989dabcdcabbae424fd4ffec4ed5e6e572fb3628b4152f2427ac84c29e3075934f584713d64261551eea89e12991c27ac84c28eee8c92c8862713d642614dc25b49a0755bc89dabcdca2015144a31834c4ed5e6e5299749260d755709dabcdc9e129924995cb2c4d8b3c24d957942400b3be09dabcdca1697f04b86e76c4d8b3c24f4e0ad25016d564827ac84c2b57460942d2fdf13d642615ff0cd0a484487c27ac84c2a73a1513b0b8e313d64261590eb3ca0c4e4fc89dabcdca82b46a4de12fdc4ed5e6e55771da27c3906709dabcdca4844884d54380c4d8b3c250e776725ef76f609dabcdca7672804f00a49c4d8b3c25263fb626cc63ee492262a44229ca19e92d731af13152211407259c927562f898a9108a3763da4b2baeae44a1ad0c4f31dcb241ef476250d686286aeaf128d8ec784a1ad0c4d368582340332e250d68627773459205ee2f904c54884565b45c27773456262a442299e422933e2f0b13152211528b0389d498e5c89435a18a78da7a4c09cb0c4a1ad0c50870db2501571e250d68629015b712f275c79213152211388cc2c8e1850d898a91089fa9ffe49105d7e13152211306baac8c52783898a91089bc25fc4877291c4b2fa824c6def02371b696489435a1896575d645a1fecc4a1ad0c4cf8bc322f3658f09435a1895e804244380c0d04c5488451682a6257a0106262a442296f6eb132d298784c548844f8720d25315d362597d4127107749237d2cb04c54884510f27026154f562597d4127da75892ad796b244a1ad0c4ea4c7323f57176250d6862819291927232cf84a1ad0c4cb4a6223aa21e6248a3e125a103991704f6704a1ad0c4e5517d249d28ae248a3e12677bc111ede3a72492,by decide +kernel⟩
theorem r2_385 : Covered 2 w2_385 := .branch w2_385 1 r2_386 r2_391.cover
def w2_392 := cut w2_384 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_392 : Block 2 w2_392 :=
  ⟨2,0x113d642613b552208efa9df89eb21308b2c47043e06e0d,by decide +kernel⟩
theorem r2_384 : Covered 2 w2_384 := .branch w2_384 2 r2_385 r2_392.cover
def w2_393 := cut w2_383 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_393 : Block 2 w2_393 :=
  ⟨9,0x113d642615e705e4a23b50189eb2130bca556651e9ddac4c5488458e24a9275b886e427ac84c27857b71359247713d642615c0749c9c4ed03898a9108a23eff04b1a2fec913d642618d94cd0aa3c7f789eb2130bb6f2da511f7f7c4f5909860481522a5a755f2262a4422df1e8813d2ca1b1315221179fba7ca58e2ffc262a4422c32f529360f153131522116cf8a009db2f7dc827ac84c33945c915f3fe53131522118ab3b38abe25c1898a9108bb688305251f22c4c548845fd2cb42aa8df272427ac84c2d1c27693b40c5f13d64261740aa84a198a23c27ac84c2b44aef933d935713d64261664b22c9f682e789dabcdcadd809e4ec161ec4ed5e6e5516e5b2653179e92262a4422a5a75612ef1887131522115f3fe549b915f789435a18aa35dc04aa9647c84c5488450cc51224fa7f7e262a4422a189b29292a0131286b4314584468919f9c19209eb2130bedae965431364c4f590986182c102b90ba7709eb2130b869ac053351a3c4ed5e6e59b3e2f282ee17609eb2130bcf6732563dc7cc4ed5e6e5c1b3f829ca19e64898a9108b5010765161119c4a1ad0c57f1bde273d03e6098a9108b9a5d36547ca5ac4a1ad0c5a654d028e230b64262a4422b90ba793dbc07b1315221155834309adbbe5a250d6862a3e52d931dbe5b1286b4314abed9894c69a3a098a9108b3577d850d5d5dc4a1ad0c572c17127f4eb86250d6862abf92913804e774926,by decide +kernel⟩
theorem r2_383 : Covered 2 w2_383 := .branch w2_383 1 r2_384 r2_393.cover
theorem r2_109 : Covered 2 w2_109 := .branch w2_109 2 r2_110 r2_383
def w2_394 := cut w2_108 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_394 : Block 2 w2_394 :=
  ⟨10,0x89eb2130e2f6042600200cc4f5909874d48e330ed350709eb2130d8290485c48ea9c4f5909870201102d93be97227ac84c000000099aacc2b13d642600000004d45f25fc27ac84c0000000983bbd93613d64261ab4bb3cabe1a5789eb2130be6e32254d6be3c4f5909864e77092929f8e7227ac84c0000000969cf90f13d64261a4b3194b1c4951898a9108c90296e5322c53c13d64261b11ff08b2b8bb7cc89eb213000000026c9db1ac4f590980000001370e69a709eb21300000002685424cd13d642600000004e4fc869898a910800000026ebe918c13d642600000004e673f3b89eb2130000000272a4a89e13d642600000004e35d915a262a44200000009be0f607131522100000004e1a55c789435a1800000026ef9f08c84c54884000000137058376909eb213000000026b9b2f9c4f59098000000137b09066262a44200000009af1e0ef2613d642600000004c6ec9e589eb213000000025e0018ac4f59098000000130afd42f227ac84c000000099f9d5d713d642600000004c7648f589eb21300000002651fc04e66,by decide +kernel⟩
theorem r2_108 : Covered 2 w2_108 := .branch w2_108 1 r2_109 r2_394.cover
theorem r2_2 : Covered 2 w2_2 := .branch w2_2 2 r2_3 r2_108
def w2_395 := cut w2_1 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2_395 : Block 2 w2_395 :=
  ⟨14,0x44f5909800000013d81d54627ac84c00000009e34a06313d642600000004ebb6c5d89eb2130000000278072d3e44f5909800000013d4abb1e27ac84c00000009e4ddd6f13d642600000004f21a643cc89eb2130000000276d2075c4c54884000000139117bee09eb21300000002797f261c4c5488400000013a826346427ac84c00000009ca18bdf131522100000004db53a39827ac84c00000009d797253131522100000004e299f7d9227ac84c00000009ecaf73f131522100000004edb38cd827ac84c00000009efd70ab131522100000004ef85615909eb2130000000278316fec4c54884000000139e6758e09eb21300000002798cdcdc4c5488400000013aa887864c27ac84c00000009a1aee8713d642600000004d9c1de1c27ac84c3b1e87718eec5bf13d642600000004cf7b1d5c89eb213000000027015bd2c4f5909800000013b42a6a6262a44200000009c8ea13b213d642600000004d76bb7589eb213000000026e8401be644f5909800000013d9e7c8e262a44200000009dcbd72f04f5909800000013ced6b96262a44200000009d759c3b04f5909800000013d116d7627ac84c00000009e3d11e344c5488400000013b110036262a44200000009d4049274913d642600000004f1ce1dd89eb2130000000277948ffd131522100000004e991c51898a910800000027372f1ed04f5909800000013c5726e627ac84c00000009e11114b84f5909800000013bdd0ab627ac84c00000009e55f5f713b579b80000004eedba8192262a44200000009d2ded23131522100000004e8aefcbc262a44200000009cf19ba7131522100000004eafa4c789435a1800000027385f87c9213d642600000004e901883898a91080000002705370cc13d642600000004ea90a37898a910800000027144a27c913d642600000004f33474989dabcdc000000277b1d0fc13d642600000004f1baed589dabcdc000000276f88e6c13d642600000004f1db9d589eb21300000002783c7ecd13b579b80000004ee1297589dabcdc0000002765c002d244c54884000000139e6ab7e262a44200000009d433f331286b4300000004e635d998262a44200000009d1d34371286b4300000004e50e38f9209eb213000000027619f3ac4f5909800000013bef038e27ac84c00000009ddd9eaf44ed5e6e00000013b25c046276af3700000009d7fdf3f84ed5e6e00000013accddbe909eb2130000000274b32d8d131522100000004e483855898a9108000000273b63cdc4a1ad0c000000138e6154e4262a44200000009c3ae42b413d642600000004ef0cb5389eb2130000000277258d5c4f5909800000013bda733e27ac84c00000009dca5f6f13d642600000004ed96e2da489dabcdc000000275a9fe3c4ed5e6e00000013aa59a5e276af3700000009d8f4e2b13b579b80000004ebc07dfa26c59e100000009d3cd5472413d642600000004ebf8cf389dabcdc000000274924c7c4ed5e6e00000013a142436827ac84c00000009d51e2b313b579b80000004e87026d89dabcdc00000027378475d244c54884000000139e372f6262a44200000009cda865f131522100000004e628e23c89435a18000000271dd3dbc4a1ad0c0000001389778f68262a44200000009c9354771286b4300000004e0d76198262a44200000009c97603b131522100000004e344469a250d68600000009bf1530324999,by decide +kernel⟩
theorem r2_1 : Covered 2 w2_1 := .branch w2_1 1 r2_2 r2_395.cover
theorem replay2 : Covered 2 (initial 2) := r2_1
def w3_1 := initial 3
def w3_2 := cut w3_1 2 false
def w3_3 := cut w3_2 2 false
def w3_4 := cut w3_3 2 false
def w3_5 := cut w3_4 0 false
def w3_6 := cut w3_5 1 false
def w3_7 := cut w3_6 2 false
def w3_8 := cut w3_7 0 false
def w3_9 := cut w3_8 1 false
def w3_10 := cut w3_9 2 false
def w3_11 := cut w3_10 0 false
def w3_12 := cut w3_11 1 false
def w3_13 := cut w3_12 2 false
def w3_14 := cut w3_13 0 false
def w3_15 := cut w3_14 1 false
def w3_16 := cut w3_15 2 false
def w3_17 := cut w3_16 0 false
def w3_18 := cut w3_17 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_18 : Block 3 w3_18 :=
  ⟨12,0x8826d0b8000000243d11f9c41201a8000000121deddc620900d4000000090ea96d34104da170000000487986db8826d0b8000000243c746ce104806a000000048767e0988240350000000243a5802c41201a8000000121d9fa06208a780000000090e8276b2484109cd0000000121d526262084e68000000090e5bbf7440f39d0000000121c1bc9e082139a0000000243a08eac4109cd0000000121c69fee881e73a00000002438d21dc40f39d0000000121bceb769082139a0000000243884e3c4109cd0000000121c1c417081e73a000000024370155c40f39d0000000121b0af462079ce8000000090d7298f904109cd0000000121bf5d5e2084e68000000090e350eb103fac50000000486f3cbd9081e73a00000002436b4ebc40f39d0000000121b3405f081e73a00000002436b527c40e8900000000121abf346081e73a000000024366847c40e8900000000121a98fb64920826d0b8000000243d5979c412b4c6000000121e127ae0826d0b8000000243d0922c412b4c6000000121dea856420900d4000000090ebbfeb104806a0000000487540f7c20900d4000000090ebc0db10453c000000004873767b820900d4000000090ea82e310453c000000004872d857920826d0b8000000243cb856c412b4c6000000121dc25560826d0b8000000243c6716c412b4c6000000121de6b762095a63000000090eccf5b4841201a8000000121d7557e208a780000000090e9421f041201a8000000121d4d08e208a780000000090e8007f2104806a00000004874a18988229e000000002439b6acc4114f00000000121c8e526820900d4000000090e8017310453c000000004872ccf588229e000000002438cca8d2484109cd0000000121cb59ce2084e68000000090e21737104273400000004871a381881fd62800000024383728c9103ce74000000048706a8b881e73a000000024370172d04109cd0000000121c8dd962084e68000000090e59807103fac500000004871976d9082139a00000002438826fc40feb14000000121bf406e082139a00000002438cc6bc4109cd0000000121c1954e881fd6280000002437987dc9103ce740000000486f2d35881e73a00000002436b2c3c40f39d0000000121b7f12e2074480000000090d98e832484109cd0000000121c4304e207f58a000000090dd426f04109cd0000000121c1bb26207f58a000000090dc098b2103ce740000000486c356b881e73a0000000243667bdc40e8900000000121ae675642079ce8000000090d86bc7103a24000000004869ca1b82079ce8000000090d7349b103a2400000000486a64c7881d1200000000243497afd2410427340000000486fd093881fd62800000024374df7c40feb14000000121b59dae82084e68000000090df024310427340000000486f3175c207f58a000000090dbfa7b103fac50000000486d1865881fd62800000024366492e4840f39d0000000121b0ca2e2074480000000090d5faa7040f39d0000000121b322ae2079ce8000000090d72967440e8900000000121a97f9e42079ce8000000090d5fb97103a24000000004869c8b3881d1200000000243449dbd040f39d0000000121aabcce2079ce8000000090d4c0bf840e8900000000121a4aece2074480000000090d08b17103a240000000048692bcf881c61880000002433fb92c92492,by decide +kernel⟩
def w3_19 := cut w3_17 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_19 : Block 3 w3_19 :=
  ⟨9,0x1104da170000000487ef31b8826d0b800000024400ca4c413685c000000121f6d25ec2084e68000000090f1afbf0413685c000000121f23c3e20900d4000000090f444230413685c000000121f6e90e209b42e000000090f6a483441201a8000000121e39bd642084e68000000090ef675f103ce740000000487543e982084e68000000090ecf48b103ce74000000048740c2f908826d0b8000000243f6ab5c413685c000000121fb741620900d4000000090f8e4d71104da170000000487ff75b88240350000000243ec6f6c104da170000000487d958b88240350000000243d964fc6104273400000004877990f882139a0000000243c5b73c4109cd0000000121d95a66c0826d0b8000000243e3c0dc413685c000000121eac9ee209b42e000000090f423979104806a0000000487a0e0388240350000000243bd418d0413685c000000121ef56ae209b42e000000090f664a78413685c000000121ea903e2095a63000000090f2e06b0413685c000000121e804962095a63000000090f19b672441201a8000000121e3279e20900d4000000090ee0ee3104806a0000000487665c7c9082139a0000000243a9e97c40f39d0000000121cb432e082139a0000000243b300bc4109cd0000000121cff1d6881e73a00000002438c8dfc86,by decide +kernel⟩
theorem r3_17 : Covered 3 w3_17 := .branch w3_17 1 r3_18.cover r3_19.cover
def w3_20 := cut w3_16 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_20 : Block 3 w3_20 :=
  ⟨10,0x110645868000000488d73cb882f4f9800000024458576c417a7cc000000122228a3e820c8b0d00000009118565f105e9f300000004889c3ff882f4f980000002443aea7d21058eda800000048863503882c76d400000024431c65c414d0f20000001220f3686220b1db50000000910eb6d3105343c80000004884f16f820b1db500000009109ea77105343c800000048828bbd8c20b1db5000000091079f0b105343c8000000488164d78829a1e4000000243f7d52d04163b6a0000001220cbc2620b1db5000000091051b478414d0f200000012200929620a6879000000090fcb7b7105343c8000000487dbc27c9208322c340000002445c2c2c419161a000000122350e2e20c2f5a00000009115bdeb2105e9f3000000048887971882f4f9800000024435ca9c417a7cc00000012221e7ae20b78af0000000910c28df2410645868000000488c9b3f8830bd6800000024451bbec10645868000000488bf20d8830bd680000002444c790c8417a7cc0000001221f4b3e20bd3e600000009110b8db105e9f3000000048872b49b082f4f980000002443e9a5c416f15e00000012215ba96082f4f98000000244395e1c416f15e000000122131fce49082c76d400000024430943c414d0f20000001220ea8de082c76d40000002441d703c414d0f20000001220518e6220b1db5000000091098c13105343c800000048825f65820b1db50000000910612271058eda8000000488395c1882b0be00000002441319bc8414d0f2000000121fff44e3082c76d40000002440f5aac4163b6a0000001220eba0620ac2f800000009102903f2105343c8000000487f832f8829a1e4000000243f7068e105343c8000000487f83a9882838d4000000243e8dc4c105343c8000000487ee14b882838d4000000243e3d00c904163b6a0000001220c263620ac2f800000009101480304163b6a000000122098ec620ac2f8000000090fffdfb2105343c8000000487e3d898829a1e4000000243f662cc4141c6a000000121f6656e420a6879000000090fc7c07105071a8000000487bd793820a6879000000090fb33ab105071a8000000487c66f7882838d4000000243d9a1dd2492,by decide +kernel⟩
theorem r3_16 : Covered 3 w3_16 := .branch w3_16 0 r3_17 r3_20.cover
def w3_21 := cut w3_15 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_21 : Block 3 w3_21 :=
  ⟨9,0x110645868000000488d930d88322c3400000024489be7c417a7cc0000001223171be420b1db50000000910efaab1058eda80000004883cfe5882c76d40000002443bf9ac414d0f20000001220a80864820c8b0d0000000911ff43f105e9f30000000488b2223820c8b0d0000000911d718f105e9f300000004889e42d9082c76d400000024432337c4163b6a0000001221dd3ce20b1db50000000910a17bb61058eda8000000488648518829a1e40000002440b652c1058eda800000048850dbf8829a1e400000024401abec92104da170000000488298a7882139a0000000243ed734c104da170000000487ee9a78826d0b8000000243edea8e104273400000004878d4ed88826d0b8000000244016fcc4109cd0000000121ed2a0e0826d0b8000000243e46a1c413685c000000121f720ce20900d4000000090f6b3032104273400000004877a84b882139a0000000243b3bf9e18413685c000000121fbae0e20900d4000000090f40a7f0413685c000000121f6fcb620900d4000000090f1b8b721042734000000048751b3d882139a00000002439fae7e1042734000000048751d15881e73a000000024381982c104273400000004873f7a9881e73a000000024378888c90413685c000000121f23c8620900d4000000090ef5f7f0413685c000000121ed6d8620900d4000000090f1da57104806a000000048767f6da42084e68000000090ea7dc7103ce7400000004872cca382084e68000000090e82093103ce74000000048719fbf9082139a00000002439673fc40f39d0000000121b7ad76082139a00000002438d0cec40f39d0000000121bcc62e2079ce8000000090d983df4924,by decide +kernel⟩
theorem r3_15 : Covered 3 w3_15 := .branch w3_15 2 r3_16 r3_21.cover
def w3_22 := cut w3_14 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_22 : Block 3 w3_22 :=
  ⟨11,0x4419161a0000001226b601620b1db50000000912be64b0419161a000000122612d9620b1db500000009126da5b210645868000000489609cd88322c3400000024489af7d1058eda8000000488c54ed820c8b0d0000000912707f310645868000000488ff83d88322c3400000024475b71e44163b6a0000001223a9eee20b1db500000009113b94349104da170000000488c18d38826d0b80000002444d014e104da17000000048876e5b882139a00000002441411fc104da1700000004884fccb882139a000000024400bb6c90419161a00000012269ad3620c8b0d0000000912b609b44163b6a0000001224362be08322c34000000244bdd8fc419161a00000012251756620c8b0d000000091260da791058eda80000004892e7fb882c76d400000024471ae3d21064586800000048923b9988322c34000000244877cee10645868000000488fdb43882f4f980000002446b8f3c10645868000000488e90f9882f4f98000000244614a4c91058eda8000000488c1a09882c76d400000024444d7ec4163b6a0000001222700ce20a68790000000910eab6f241064586800000048920713882f4f980000002447d003c106458680000004890b23f882f4f980000002447266cc8419161a0000001223e971e20c8b0d0000000911a86274417a7cc0000001222b743608322c340000002447294fc419161a000000122326b1e20c8b0d00000009117e32b9105e9f30000000488bedbd882f4f980000002444c69bd244163b6a0000001222b370620b1db500000009112fbc384163b6a00000012221d68620a68790000000910c19a304163b6a0000001221c9dd620a687900000009109809f249104da170000000488bcdc98826d0b800000024438c70d104da1700000004889312b8826d0b80000002444af98c4109cd0000000122120c6630826d0b800000024439f73c413685c00000012209f256882139a0000000243ecef3c104da1700000004884a95b8826d0b800000024409b81c413685c000000122095f0e20900d4000000090ffdba7244109cd0000000121ff3d362084e68000000090f62b9b492,by decide +kernel⟩
theorem r3_14 : Covered 3 w3_14 := .branch w3_14 1 r3_15 r3_22.cover
def w3_23 := cut w3_13 0 true
def w3_24 := cut w3_23 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_24 : Block 3 w3_24 :=
  ⟨11,0x221267e2000000091677a5f108d45e000000048aefa37821267e200000009164b423108d45e000000048ad9a5f90843aa78000000245519c6c421d53c000000122acd606210ea9e00000009151adff6108754f000000048aa357b8840b6180000002452b77ec108754f000000048a8d8ed8840b61800000024520addc90424cfc4000000122c3cdae211a8bc0000000915d29df108d45e000000048ac36fda08499f8800000024581f63c424cfc4000000122be25070846a2f000000024569632c4235178000000122ae0fe6211a8bc00000009155a02b92108754f000000048a9d3bf8843aa780000002454ebd1c4205b0c0000001229ddb862210ea9e000000091559c4310816c3000000048a86e758210ea9e00000009150e4bb10816c3000000048a6133b8c210ea9e0000000914ef1a710816c3000000048a5189b8840b61800000024515c74d0421d53c0000001229b1dc6210ea9e0000000914c2a5f84205b0c0000001228eda662102d8600000009144125b10816c3000000048a3b715883f3d6c0000002450ac46c924841ee2e000000012290380620dfc460000000913e7ee3041ee2e00000001228c2a6620eb65c00000009141499b041ee2e000000012286cbf620eb65c0000000913e9db32106fe230000000489bd5058837f118000000244d412ee1107b8b8000000048a2b12b883dc5c00000002451d576c41ee2e000000012285431ec20dfc460000000913bcbbb106fe230000000489c88bdc083dc5c000000024502be8c41d6cb800000012277d54e083dc5c00000002450ab4dc41ee2e00000001227be466883ad970000000244e4c1ec841bf88c0000001226e45b620d432c000000091325843041bf88c00000012268d7ee20d432c0000000912fa4a721841ee2e0000000122829ae620eb65c00000009137b95b041ee2e00000001227d431e20eb65c00000009139da4f1075b2e0000000489a8a0da420dfc4600000009132ed07106a196000000048970ef1820dfc46000000091304b17106a19600000004895bfa390837f118000000244b886cc41a8658000000122490cee0837f118000000244ae0c6c41a86580000001224d709e20d432c00000009121ee8b49041ee2e000000012277dd0620eb65c000000091372a931075b2e00000004899df63883ad970000000244c99ebe4107b8b80000000489d4929883dc5c0000000244f7ccac41e278c0000001227268b6420eb65c0000000913473b31075b2e000000048988765883ad970000000244d1d2ac41cb2620000001225f683e490837f118000000244c98f4c41bf88c0000001225b43f688350cb0000000244a365dc106fe2300000004897d81f8837f118000000244b12aec41bf88c00000012255e36f220d432c0000000912ae9ff106a196000000048931641a420dfc460000000912a311b106fe23000000048946ea7c20d432c0000000912415d7106a196000000048904fef88350cb00000002447d3d9e4106fe230000000489625d988367e680000002449e1eec106fe2300000004895795788367e6800000024498c17c841a86580000001224583d620d432c000000091216c37841a86580000001224585c620ce6fe0000000911dfd27041a865800000012242da5620ce6fe0000000911ca91724924,by decide +kernel⟩
def w3_25 := cut w3_23 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_25 : Block 3 w3_25 :=
  ⟨8,0x221267e200000009168abd310933f1000000048b3045dc210ea9e0000000915c6797108754f000000048aab0238843aa780000002454b2a0e410933f1000000048b1af3988499f88000000245a8e61c4235178000000122c15a064210ea9e00000009157191b108754f000000048ace3e38840b61800000024540b61c108754f000000048ab8e798840b61800000024536255c92107b8b8000000048a95d9f8837f118000000245240f0c107b8b8000000048a4911b8837f118000000244fdbacc441ee2e00000001229af3f620dfc4600000009143cfb7041ee2e00000001228d17c620f717000000009143ee57841bf88c00000012274904e3083dc5c00000002450818ec41ee2e00000001227efbc70837f118000000244d7395c41bf88c0000001225d3b1620dfc460000000912c22bb9041ee2e00000001228d1f6620eb65c0000000913cee47041ee2e000000012287e45e20eb65c0000000913a576f2106fe2300000004899a2b98837f118000000244c2d52e106fe2300000004899a49f88350cb0000000244a6824c106fe23000000048985c8b88350cb00000002449c5c9c924,by decide +kernel⟩
theorem r3_23 : Covered 3 w3_23 := .branch w3_23 2 r3_24.cover r3_25.cover
theorem r3_13 : Covered 3 w3_13 := .branch w3_13 0 r3_14 r3_23
def w3_26 := cut w3_12 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_26 : Block 3 w3_26 :=
  ⟨11,0x88499f88000000245e9584c421d53c000000122cd57ee08499f88000000245d5ba5c421d53c000000122c3bf6e420f717000000009152e3eb107b8b8000000048a7197fc20f717000000009152f2bb106fe230000000489f9521820f71700000000914e41e7106fe230000000489d4a839208499f88000000245c1a6ec421d53c000000122b9ebd608499f88000000245ad1edc421d53c000000122c33286210ea9e00000009157eec74841ee2e0000000122a6294620f7170000000091496457441ee2e00000001229c359e20f71700000000914e3913106fe23000000048a23c158c20f7170000000091497357106fe230000000489af0f1820f7170000000091448743106fe230000000489d651d8837f118000000244c4442d248419161a00000012274b35e20c8b0d0000000912b43bb1064586800000048985a97882c76d40000002449b28bc9104da17000000048932a158826d0b80000002444b4b6d0419161a0000001226b4c5e20c8b0d00000009130d4fb8419161a000000122581f9620b1db500000009122328b0419161a0000001224e993e20b1db50000000911d7d0724413685c0000001223a0b1e209b42e0000000910e56b7104da1700000004889d129882139a000000024426f21c92106458680000004895a92f882c76d40000002445dabfc1064586800000048936c77882c76d40000002444c360c8413685c00000012206caee209b42e00000009109011b104da170000000487f9207b0826d0b80000002440dcfdc4109cd0000000121deda3e0826d0b8000000243fcca8c4109cd0000000121d6904e4820c8b0d00000009122415f1058eda8000000488c33e1882c76d40000002443a46fd0419161a0000001223b17e620b1db500000009113c0171058eda800000048862449882c76d400000024427dfae48413685c00000012209262e209b42e00000009104b08710427340000000487d621388826d0b800000024427a44c4109cd0000000122000dd60826d0b800000024400922c4109cd0000000121ec8c0e30826d0b8000000243eb4b5c4109cd0000000121e1d3e62084e68000000090e704834104da170000000487c4bc98826d0b8000000243d9532e1042734000000048763ceb882139a0000000243935d0c4109cd0000000121d8fb0e2079ce8000000090e2a26f24924,by decide +kernel⟩
theorem r3_12 : Covered 3 w3_12 := .branch w3_12 2 r3_13 r3_26.cover
def w3_27 := cut w3_11 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_27 : Block 3 w3_27 :=
  ⟨13,0x88499f880000002466b8ccc424cfc400000012337adee20f717000000009187fc3b110933f1000000048c8266d88499f88000000246450e3c41ee2e0000000122fb399e308322c340000002457f0f8c419161a000000122d0b7fe20c8b0d00000009155cc6360424cfc400000012311641e21267e20000000917a471b10933f1000000048baafc5c883dc5c0000000245d39bcc41ee2e0000000122c34786821267e20000000918391f310933f1000000048bf2a6bc21267e20000000917a1a5b108754f000000048b82d4b821267e200000009174eaef108754f000000048b59c3b9220f71700000000916abe6b107b8b8000000048ae5ccd883dc5c00000002455ec85e48419161a0000001229b7766209b42e00000009139a7b30419161a000000122adf7ee20c8b0d00000009143ff6b4413685c00000012260419e4221267e200000009198c8bf107b8b8000000048c2a1ff821267e2000000091863da7107b8b8000000048b9651b888499f8800000024634742c41ee2e0000000122f3948e08499f8800000024602411c424cfc400000012308ad76210ea9e0000000917ac6e72107b8b8000000048b3c30f8c20c8b0d0000000915db8431064586800000048af957d8826d0b80000002452d814c4419161a000000122cc97ce209b42e00000009152a2530419161a000000122a832fe209b42e0000000914081671810933f1000000048bc7d7788499f88000000245f4941c421d53c000000122e708ee421267e20000000916f9e9f108754f000000048b2fcb1821267e200000009173b30710933f1000000048b51ad5a210ea9e000000091609d932441ee2e0000000122cafd3e20f717000000009160220f841ee2e0000000122b891fe20dfc46000000091528d77041ee2e0000000122adf49e20dfc460000000914d4beb2410933f1000000048bbc2a58843aa78000000245b7c67c10933f1000000048bd8ae988499f88000000245c725ed108754f000000048b4214d908499f88000000245b881cc424cfc4000000122ceed0621267e2000000091697193108d45e000000048b2582192210ea9e00000009164911f108754f000000048ad929da08499f88000000245ad325c424cfc4000000122d0e36f08499f880000002459a840c4235178000000122c3c5e608499f88000000245a1f5fc424cfc4000000122c792d68846a2f00000002457c3a6c9108754f000000048af77a38843aa780000002456179ac421d53c000000122b4a1f62102d8600000009155908f249107b8b8000000048ad547b883dc5c0000000245794a6c41ee2e0000000122aa2716c20f7170000000091518f07106fe23000000048a3f6d7820f71700000000915561af107b8b8000000048a603a7a20dfc460000000914272ef248419161a00000012299272e20c8b0d0000000913ef53710645868000000489ce6f7c8826d0b8000000244e365bc413685c0000001224c47f6820c8b0d00000009147343b1064586800000048a0dc31c20c8b0d0000000913e413b1058eda8000000489a44e1820c8b0d00000009138d3771058eda80000004897947992209b42e0000000912e317b104da17000000048907cf18826d0b80000002446ecbde486,by decide +kernel⟩
theorem r3_11 : Covered 3 w3_11 := .branch w3_11 1 r3_12 r3_27.cover
def w3_28 := cut w3_10 0 true
def w3_29 := cut w3_28 2 false
def w3_30 := cut w3_29 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_30 : Block 3 w3_30 :=
  ⟨11,0x44310e6e0000001238a591e2188737000000091c8d3b710b7c71800000048dfa71390855bbc4000000246b0865c10c439b800000048ddf6b7885be38c000000246c9903c10c439b800000048dfbed588621cdc000000246d870ed10b7c71800000048d64fd590855bbc40000002467cbebc42adde200000012345b2062156ef10000000919984ef6110c439b800000048e1667f885be38c000000246e5500c10c439b800000048de5567885be38c000000246ccf94c842adde20000001234c81262156ef1000000091a966b710ab778800000048d021edb02188737000000091b983cf10c439b800000048d9949788621cdc000000246c0bcde442df1c6000000123601ed6216f8e3000000091a6bf67410c439b800000048d9b73388621cdc000000246c77b5c42f7efe0000001235a5ca608621cdc000000246bb4fac42f7efe000000123544d264885be38c000000246a81a6c42df1c60000001234789be216f8e3000000091a0c36f9210ab778800000048ce828d8855bbc400000024675116c427d298000000123277c3e22156ef1000000091a09397109f4a6000000048cb8ab582156ef100000009197550b109f4a6000000048c6edbb8c308621cdc000000246c9cedc42df1c600000012351dd66216f8e30000000919f6e07410c439b800000048d7ca8788621cdc000000246b2bdae10b7c71800000048d19ba9885be38c00000024672716c42df1c6000000123338747242156ef100000009195c2fb10ab778800000048caf109884fa530000000246312b7c442adde20000001233367ee213e94c000000091902563042adde2000000123208956213e94c00000009186ba771842adde200000012318b4c6213e94c00000009182c76b109f4a6000000048bc9c55a0855bbc400000024626570c42adde200000012320912e214ab9600000009186ca0f2109f4a6000000048bea215884fa530000000245da04ac427d298000000122fa901e213281100000009173c28f24904310e6e000000123665a46217bf7f000000091a9c2cf04310e6e000000123606656217bf7f000000091a6cf3f210b7c71800000048d0288f885be38c000000246758fee10b7c71800000048d02a898858cd7c0000002465b8fac10b7c71800000048ceb3f78858cd7c0000002464ff4dc904310e6e0000001235a649e217bf7f000000091a3d4bf04310e6e00000012354551e217bf7f000000091a57e6310bdfbf800000048d069afa4216f8e30000000919f1bc710b7c71800000048cd37efa216f8e30000000919c1d8f10b7c71800000048ce12c38858cd7c0000002465dd36c610b7c71800000048cd39eb8858cd7c000000246443e1c10b7c71800000048cbbc698858cd7c0000002464b253c42c66be0000001231c35d69242156ef100000009193ed6f109f4a6000000048c535d782156ef10000000918d6b6710ab778800000048c54593c213e94c000000091810dd3110ab778800000048c87fdb8855bbc4000000246382c3e109f4a6000000048c24b0582156ef10000000918c5b1f10a55cb000000048c3d1f182156ef10000000918969b710a55cb000000048c25ad79084fa530000000245f8b3fc427d298000000122f68a670c2156ef10000000918d6f5310a55cb000000048c1fba582156ef10000000918a8f1310a55cb000000048c08ec39084fa530000000245e9df9c427d298000000122ef493f084fa530000000245e9ef3c4265022000000122e1f9b6084fa530000000245dea21c4265022000000122dc6026482156ef100000009187a7d710a55cb000000048bf1e5f82156ef100000009184b9a710a55cb000000048c0035f8852ae58000000245ed53ed2109f4a6000000048bcc275884ca044000000245d3292c109f4a6000000048bb5031884ca044000000245c7a3ec8427d298000000122e99c6e21328110000000917014b31099408800000048b5ae21a084fa530000000245c7b3ac4265022000000122da6d3e213281100000009168816f49249,by decide +kernel⟩
def w3_31 := cut w3_29 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_31 : Block 3 w3_31 :=
  ⟨9,0x110f76fb800000048ff00758875352c000000247d25ccc43a9a96000000123d6641e821eedf7000000091f7d68f10ea6a5800000048f73cb78875352c000000247a0b3dc43a9a96000000123ca41ff2421bb156000000091e1c19310d0d00800000048ec22e7821bb156000000091dbbd2f10d0d00800000048e9270b9086ec55800000024761567c43434020000001239dbcb621a1a01000000091c56b8f410dd8ab000000048eaaea1886ec5580000002474977fe10d0d00800000048e479bd886868040000002470a000c43434020000001237f1b0f24821eedf7000000091f4b72310f76fb800000048fd6d1788787424000000247c643ac843a9a96000000123d080a621d4d4b000000091e20e2710ea6a5800000048f4222d8871faec0000002477bd1fc9043ddbee000000123ef4de621e1d09000000091ee63eb043ddbee000000123e8d9fe21e1d09000000091eb302b210ea6a5800000048f28cc78875352c0000002479a1d9c43a9a96000000123c3d80ec21d4d4b000000091e51d9b10e3f5d800000048edea01821d4d4b000000091e1f01710e3f5d800000048ec565f92421bb156000000091dee46310dd8ab000000048eacea5a21a1a01000000091cc3ac7043762ac000000123b1391621bb156000000091d2831310dd8ab000000048ea0469886b94600000002473d884c910d0d00800000048e7a0e38868680400000024718305d210dd8ab000000048e7abe9886ec55800000024756852c435ca30000000123989596421a1a01000000091c5f3a710d0d00800000048e17679c21a1a01000000091c5f7a310ca806000000048de4a0b821a1a01000000091c2f0f310ca806000000048dcc9df92086ec5580000002474a1c5c435ca30000000123926dc6086ec5580000002473d985c435ca300000001238c385e421a1a01000000091bfdf5f10d0d00800000048e0b67788686804000000246f32bcd843434020000001237fc6be219500c000000091b68c8704343402000000123799dee219500c000000091b37e6f2492,by decide +kernel⟩
theorem r3_29 : Covered 3 w3_29 := .branch w3_29 0 r3_30.cover r3_31.cover
def w3_32 := cut w3_28 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_32 : Block 3 w3_32 :=
  ⟨8,0x221eedf700000009202601b10f76fb80000004907ed2f8875352c000000247f2fadc843762ac000000123d30afe21bb156000000091dbca5710dd8ab000000048f4ca83886868040000002475974fc9043ddbee00000012414060e21d4d4b000000091f7011f043ddbee000000124081f9e21d4d4b000000091f12783210dd8ab000000048f1f0db886ec5580000002479ea90c4343402000000123bc437e421bb156000000091e3f15710d0d00800000048e869cf821bb156000000091de317710d0d00800000048e596d39242188737000000091d61f5b10ab778800000048e1465982188737000000091c307d710ab778800000048d7c2cf888621cdc0000002472bbc1c42adde20000001236f1f7e08621cdc000000246f6615c4310e6e00000012383453e216f8e3000000091b80c57210ab778800000048d25f198c2188737000000091c869eb10b7c71800000048da7d8182188737000000091c3173710b7c71800000048d7e16f90855bbc400000024685b96c42adde200000012338a1a70855bbc400000024685f5fc427d2980000001231be2760855bbc400000024671803c427d29800000012311dd5e482188737000000091bda7cf10b7c71800000048d536eb82188737000000091b81be710b7c71800000048d27e1590855bbc40000002465c590c42adde20000001233688762156ef100000009191bee3610ab778800000048cb92cb884fa5300000002460f3bbc10ab778800000048c8e725884fa530000000245fa48cc924,by decide +kernel⟩
theorem r3_28 : Covered 3 w3_28 := .branch w3_28 2 r3_29 r3_32.cover
theorem r3_10 : Covered 3 w3_10 := .branch w3_10 0 r3_11 r3_28
def w3_33 := cut w3_9 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_33 : Block 3 w3_33 :=
  ⟨11,0x110f76fb800000049135131886ec558000000247fa551c10f76fb8000000490e6c47886ec558000000247d4e19c84310e6e000000123ac1ede2188737000000091e0cbe710c439b800000048e6901db08621cdc00000024759272c42adde20000001235b7dae08621cdc000000247356d2c42adde20000001234a806e4821eedf70000000921298e310dd8ab000000048ff7b65886ec558000000247ad912d043ddbee0000001240fca1e21bb156000000091f477b710dd8ab000000048f32709886ec558000000247846abe484310e6e000000123ae58f62188737000000091d7a4b310ab778800000048e1dc2d888621cdc00000024783761c42adde20000001239a2dae08621cdc00000024736420c42adde200000012373b326308621cdc0000002470fd08c42adde2000000123602d1e2156ef10000000919c4773410c439b800000048df89ef88621cdc000000246e8585e10ab778800000048d3374f8855bbc40000002465e774c42adde200000012325acb724908499f8800000024691599c419161a000000122f5bb3e08499f88000000246654b6c41ee2e000000012309745e08499f8800000024644322c41ee2e0000000122f95876420c8b0d0000000915b040b1064586800000048a9b37bc221267e20000000919b5ac710933f1000000048d282af88499f88000000246479b2d8419161a000000122d28a3e08499f88000000246212d5c41ee2e0000000122e8453e08499f880000002464a69cc424cfc4000000122fe2226883dc5c0000000245ac7ccc8419161a00000012296993620c8b0d000000091570103104da17000000048a15b7390c21267e200000009184f343107b8b8000000048adf2f9821267e20000000917ce607107b8b8000000048b44949883dc5c0000000245512ebd21064586800000048a39c158826d0b8000000244c976fc10645868000000489febe98826d0b8000000244acdd7c8419161a000000122652b1e209b42e0000000910900df0419161a00000012256dfce209b42e00000009116db0f104da170000000488128c1a4821267e2000000091745d23107b8b8000000048b02101883dc5c000000024530d0bd0424cfc4000000122dfd5ce21267e20000000916b5a6f841ee2e0000000122aeedbe20f717000000009147fa0f107b8b8000000048abc2cd8837f1180000002450e855c921064586800000048a5fd2388322c34000000244dfe5cd104da1700000004891c913820c8b0d0000000914366bb106458680000004897cf77a209b42e0000000912f2a5f104da170000000488db801a420c8b0d00000009127ad63106458680000004891e5b1c209b42e0000000910f707b104da170000000487f64c18826d0b8000000243ec867e4106458680000004899f507882c76d40000002447f28ac106458680000004897d6bf882c76d40000002446ea7dc8413685c0000001221717d6209b42e00000009107882b8413685c0000001221734762084e68000000090f75a170413685c0000001220f2d262084e68000000090f3732f24924,by decide +kernel⟩
theorem r3_9 : Covered 3 w3_9 := .branch w3_9 2 r3_10 r3_33.cover
def w3_34 := cut w3_8 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_34 : Block 3 w3_34 :=
  ⟨15,0x110f76fb800000049349d9d88621cdc00000024901b2ac10f76fb8000000493b79fd887bb7dc0000002494a5bcd10c439b8000000491547659087bb7dc0000002490d231c43ddbee0000001244ccd8621eedf70000000923082eb10dd8ab0000000490e4e1b9221887370000000921ab95310c439b800000048fa24c5a087bb7dc000000248e26ffc43ddbee0000001245af8af087bb7dc00000024898371c43762ac00000012424b79e087bb7dc0000002486c949c43762ac0000001240f4e86488621cdc00000024816e31c4310e6e000000123d4e51e2188737000000091e0260b924424cfc4000000123d9a13e21267e2000000091fc0d0310933f1000000048ec3f67b08499f880000002472d1ddc419161a00000012343315e08499f88000000247751efc424cfc40000001236fea9688322c340000002463c5f4c9043ddbee000000124bb77b621eedf7000000092469bf710f76fb8000000491d193dc88621cdc000000248d8a34c4310e6e00000012425d73e821eedf7000000092507d4310f76fb800000049216a21c21eedf7000000092408e8f10dd8ab00000004916ae05821eedf7000000092331db710dd8ab000000049100d119221887370000000921bf85b10c439b8000000490339fd88621cdc000000247e63eae4843ddbee0000001246ab27621bb15600000009221eb73043ddbee000000124524e6e21bb15600000009215eae3210f76fb80000004911547b887bb7dc0000002483f2aad10dd8ab000000048fe4019821eedf700000009216aa9f10f76fb80000004904f99d887bb7dc0000002480fffbe443762ac00000012407017e21bb156000000091f0e83f4910c439b800000048fd45ed88621cdc000000247bbb7fe10c439b800000048f484898855bbc40000002475596bc10c439b800000048eed1ed8855bbc400000024728cc9c9043ddbee0000001245d453e21eedf70000000921c87b3443762ac00000012412f86e087bb7dc0000002488591ec43ddbee0000001242c1eb621eedf70000000920f7c2f910dd8ab000000049073a9b886ec558000000247f283cd210f76fb800000049084107887bb7dc00000024828f8be10f76fb80000004903afa78875352c000000247f7c3cc10f76fb8000000490094298875352c000000247df19fc910dd8ab000000048fba2e7886ec558000000247abc9bc43762ac000000123c9c1f72087bb7dc00000024834f8fc43a9a9600000012407be56087bb7dc0000002481ae03c43a9a96000000123faca5e421eedf7000000092040fef10f76fb800000048fd6b11a21d4d4b000000091f180bf043ddbee000000123fb2c7621eedf7000000091f7a2e710f76fb800000048fc849788787424000000247d1a3bc910ea6a5800000048fa24278875352c000000247ac7fad2443762ac000000123e1fea621bb156000000091ea9dbb843762ac000000123d0401621a1a01000000091deb41b043762ac000000123c3972621a1a01000000091d86bfb24910c439b800000048fb22378855bbc40000002478b831c10c439b800000048f4ccad8855bbc400000024759971c84310e6e000000123c841d62188737000000091d1ceb7442adde20000001237d201608621cdc0000002475ea6ac4310e6e00000012397754e2188737000000091c58b37910ab778800000048e244b38855bbc4000000246c9f7dd24910933f1000000048f2839b88499f88000000247abe32c419161a00000012384b9ce221267e2000000091f4719f1064586800000048e62181821267e2000000091d2589f1064586800000048d53bf78c21267e2000000091c7433f10933f1000000048d6cdc188499f880000002468b38de4419161a0000001233ddb0e20c8b0d0000000917abc4f410933f1000000048ddcb9d88499f88000000246bdf0ae10933f1000000048d592ad883dc5c00000002465e3c1c10933f1000000048cfa251883dc5c00000002462f7e5c91064586800000048c3f38b88322c34000000245bf837c419161a000000122f09e66209b42e0000000916493d72492,by decide +kernel⟩
theorem r3_8 : Covered 3 w3_8 := .branch w3_8 1 r3_9 r3_34.cover
def w3_35 := cut w3_7 0 true
def w3_36 := cut w3_35 2 false
def w3_37 := cut w3_36 0 false
def w3_38 := cut w3_37 1 false
def w3_39 := cut w3_38 2 false
def w3_40 := cut w3_39 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_40 : Block 3 w3_40 :=
  ⟨10,0x1112d0d08000000492d80dd88968684000000249516ace112d0d080000004928fd49888fb4b40000002492299ec112d0d080000004925b015888fb4b400000024908612c91111ee800000004920ca898888f740000000248d7711c4447ba00000001245ecd0f2089686840000002495b7bdc447da5a0000001249b3226089686840000002493fdc1c447da5a0000001248d7a264225a1a10000000924dcacf112d0d080000004922558da223ed2d0000000923b6f67044b43420000001248dde2e225a1a10000000924146a3112d0d08000000491eedcbc888fb4b4000000248f6e94c447da5a0000001246957f6922223dd00000000923aeb6b1111ee80000000491a139fc2223dd000000009232285311049b8800000049146af782223dd00000000922b70ff11049b8800000049111555924225a1a100000009248b6c7111f6968000000491b0e958225a1a10000000924228af111f6968000000491c72e3888fb4b4000000248be9f3d21111ee80000000491653818888f7400000002488d98fd1111ee8000000049131eeb8888f7400000002489979ac44126e20000001243a134e30888f7400000002488dd99c44126e20000001242184b60888f74000000024874678c44126e20000001242793ee22093710000000920a7ed749044b43420000001247daf36225a1a100000009244af3b11263610000000491dbff19088fb4b4000000248c924ec447da5a00000012458c616223ed2d000000092324d571118a6e800000049148bcb9208968684000000249052b1c4498d8400000012470430e08968684000000248f77eec4498d8400000012469791e4223ed2d0000000922ef0f7111f69680000004915c909c223ed2d0000000922ef5171118a6e80000004912e2bb8223ed2d0000000922b96371118a6e8000000491136599242223dd000000009229072b11049b88000000490fdce182223dd00000000921fda8311049b88000000490b490588888f7400000002488970bc44126e20000001243235d60888f740000000248723a0c4447ba00000001243277bf08824dc40000002483ffe8c61111ee80000000490cf0bf8888f7400000002487f7a6c442d0040000001242d44c6422093710000000920d5ed711049b880000004903a97388824dc4000000248358bac43f8032000000124084066482223dd00000000921c929f110b40100000004909ae4782223dd0000000092193ffb110b401000000049080809908824dc4000000248287ccc44126e200000012416ebc621fc01900000009206d8db211049b88000000490511a3887f0064000000248039afc11049b8800000049036e79887f0064000000247f69a6c9249,by decide +kernel⟩
def w3_41 := cut w3_39 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_41 : Block 3 w3_41 :=
  ⟨9,0x11165433800000049494d9388ab7a3000000024a00d59c116543380000004945d5c988ab7a3000000024a0a08bc455bd18000000124f2bbf6908a468d4000000249db624c452346a000000124db64ae88a468d4000000249c0345c452346a000000124e05c962275b4600000009266f32318452346a000000124db859e2275b460000000925b434f0452346a000000124ce07662275b460000000925dcda7113ada30000000492a4e51a4822ca8670000000928829f3116543380000004946dbf388af0b1c00000024a12873c8455bd18000000124f708d622ade8c00000009275e8671156f460000000493dc44d88a7eec8000000249c9b11c9045950ce00000012514469622bc2c700000009281132b045950ce0000001250d107e22bc2c70000000927d7e1321156f460000000493bfddf88ab7a30000000249d1b25e1156f460000000493bfff988a7eec8000000249bba66c1156f460000000493a386788a7eec8000000249ad81bc921148d1a800000049392dc5889d6d18000000249a49cec1148d1a80000004934a44f889d6d1800000024980660c4452346a000000124d69f362275b4600000009262272b0452346a000000124cb97e62291a350000000926248c3844eb68c000000124b24b36308a468d40000002498e68ec452346a000000124d299962283a12000000092602a2b2113ada30000000492b801b889d6d1800000024944fd4c44eb68c000000124ae08be2267dcc0000000924ddb67241148d1a80000004932e81188a0e84800000024972ce1c1148d1a80000004931267b88a0e84800000024964d96c844eb68c000000124a71f362275b46000000092501877844eb68c000000124a7278e2267dcc0000000924a70df044eb68c000000124a039462267dcc00000009246ffc72492,by decide +kernel⟩
theorem r3_39 : Covered 3 w3_39 := .branch w3_39 0 r3_40.cover r3_41.cover
def w3_42 := cut w3_38 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_42 : Block 3 w3_42 :=
  ⟨8,0x111654338000000494d443588b2a19c00000024a9b2c6c455bd1800000012528380e42291a35000000092814f7f1148d1a8000000493a684588a468d400000024a057ebc44eb68c000000124dd2c064822ca867000000092a02b1b1156f4600000004946ca4b822ca8670000000929970631156f46000000049437929908a468d4000000249eb82cc452346a000000124e8add708a468d4000000249ebc3ec44eb68c000000124d0805e08a468d4000000249d19d2c44eb68c000000124c39e6e4908968684000000249b9564c44b4342000000124b75dc68888f7400000002492269fc112d0d080000004930c7018896868400000024955c7cc44b43420000001249e338722223dd00000000924e98071111ee80000000491e1b7ba4225a1a10000000924ee25f112d0d08000000492ddf73888fb4b400000024923692c84447ba00000001246bb0662223dd000000009228bd2b1111ee80000000491af40988824dc40000002488ba08c9044b4342000000124ab041e223ed2d00000009242b69b044b43420000001249e53ee223ed2d0000000923c777f21111ee800000004917e6db8888f740000000248a69eae1111ee800000004917eed788824dc400000024873dcbc1111ee800000004914dbdd88824dc40000002485baa1c924,by decide +kernel⟩
theorem r3_38 : Covered 3 w3_38 := .branch w3_38 2 r3_39 r3_42.cover
def w3_43 := cut w3_37 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_43 : Block 3 w3_43 :=
  ⟨11,0x1116543380000004965329d88b2a19c00000024ae198dd11654338000000495e524988b2a19c00000024af6bedc452346a00000012555af7e30896868400000024a12875c11654338000000495c95ab88b2a19c00000024a9aeb1d1148d1a80000004949ed7b822ca867000000092ab9f1f1165433800000049500d5588b2a19c00000024a657f7e4452346a00000012531b72e2291a3500000009286b0874844b4342000000125019bf62223dd00000000926d9443044b4342000000124e7a7d62223dd000000009260ca77211165433800000049573d6d88b2a19c00000024abe240c452346a00000012539bf5e222ca867000000092b27aa31148d1a8000000494ff4b9822ca867000000092a84eb71165433800000049507d55c2291a350000000928e7f731844b4342000000124ee0d6e225a1a10000000927a4113112d0d0800000049348129b022ca867000000092a4b15711654338000000494ed4a9c22ca8670000000929bc5171156f46000000049494545822ca86700000009294c9731156f4600000004945cd6d922291a350000000928b15131148d1a8000000493ff99b88a468d4000000249e46dbe411654338000000494fda5188ab7a3000000024a5a1d1c11654338000000494c368588ab7a3000000024a3d2d7c845950ce0000001252d73f622ca8670000000928db3b34455bd1800000012509220608b2a19c00000024a3df96c45950ce000000125143e2622ca86700000009286840391156f4600000004943310d88ab7a30000000249f5b4ad24452346a0000001250814ee2291a350000000927ce5db8452346a000000124f6c5be2275b460000000927229570452346a000000124e895b62275b460000000926b1d1f24844b4342000000124ccdd462223dd00000000925394e3044b4342000000124d4a62e225a1a10000000925f943f112d0d08000000492c4fcbc8888f74000000024917d3fc86,by decide +kernel⟩
theorem r3_37 : Covered 3 w3_37 := .branch w3_37 1 r3_38 r3_43.cover
def w3_44 := cut w3_36 0 true
def w3_45 := cut w3_44 2 false
def w3_46 := cut w3_45 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_46 : Block 3 w3_46 :=
  ⟨10,0x111a04a500000004976cb0d88d0252800000024b98bcde118268d80000004969e58b8234094a000000092e4c41f11914198000000496dd13f8234094a000000092dd695711914198000000496a29b7908c1346c00000024b24f31c4609a36000000125840a27088d0252800000024b9f10cc4645066000000125bd5d9e08d0252800000024b807bfc4645066000000125ae2a0e42304d1b000000092cc619b118268d800000049626f51c08d0252800000024b7b89cc4681294000000125abe9f688c8a0cc00000024b33aacc11a04a50000000496ba47988d0252800000024b48c4fc4681294000000125a5c45e23317fc000000092ce672f2446450660000001259c89462322833000000092c5687f484609a360000001258720fe2304d1b000000092bab39744609a360000001257832ee2304d1b000000092bc5e3f1173bf080000004959a43f8c308d0252800000024b6ecdbc464506600000012593007608d0252800000024b603c9c4681294000000125a8c8e708c8a0cc00000024b2d4fec46450660000001258491ce908c1346c00000024b00f04c4609a360000001256e5f6e88c1346c00000024ae441ac4609a3600000012572648622e77e1000000092b01017184609a360000001256e80fe22e77e1000000092a4f42f04609a360000001256041ee22e77e1000000092a7041b1173bf08000000494ef647a48234094a000000092d0b35711a04a50000000496afca188cc5ff000000024b33ef4c8464506600000012587ee262322833000000092bea393119141980000004961fdad88c4e7a400000024aebdf3c904681294000000125a46b1623317fc000000092c93df3046812940000001259cd6fe23317fc000000092c579b721191419800000049601f8388c8a0cc00000024b03d80c464506600000012579013ec2322833000000092c0434f1189cf48000000495ba2d182322833000000092bc84eb1189cf480000004959c68d9242304d1b000000092bae6bf1173bf080000004958e57582304d1b000000092b1ecf31173bf0800000049546b45888c1346c00000024acdefcc45cefc200000012554d77608c1346c00000024ab9029c4609a360000001255e1df622f61c4000000092aa8df721173bf080000004950c1a18c2304d1b000000092ac8777118268d80000004958f89988bd871000000024aa39e1c845cefc20000001253fad0622e77e10000000929a5ef71173bf08000000494fed5f88b63db800000024a5b2b8c904609a360000001255c89d622f61c4000000092a5412304609a3600000012555247e22f61c4000000092a1945721173bf08000000494e1b0388b9df8400000024a623c7e1173bf08000000494e1d2388b63db800000024a4cc15c1173bf08000000494c49b188b63db800000024a3e3d6c9249,by decide +kernel⟩
def w3_47 := cut w3_45 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_47 : Block 3 w3_47 :=
  ⟨9,0x88ef311c00000024c90121c473a3b40000001263601a6239d1da0000000931202af411de6238000000499018bf88ef311c00000024c7160ae11ce8ed00000004989b00188e7476800000024c38ed0c473a3b400000012614daff24237ddfa00000009308f8e311af8400000000497ff1bf8237ddfa000000093016f4b11af8400000000497c32bd908df77e800000024bffd25c46be100000000125edc956235f080000000092edda37411beefd0000000497e1c6788df77e800000024be1dabe11af84000000004977b93788d7c20000000024ba8a89c46be100000000125cce76724823bcc4700000009321639711d671e8000000498c3c43823bcc470000000931d77f711d671e8000000498a4951908e7476800000024c3e187c473a3b4000000126174bef08e7476800000024c3e29dc471ae360000001260d32ce08e7476800000024c2ea94c471ae36000000126057e064823bcc4700000009319861b11d671e80000004988533d823bcc47000000093158e0711d671e80000004988902b88eb38f400000024c32d06d211ce8ed0000000498615dd88e7476800000024c1efe1d11ce8ed000000049841e1788e7476800000024c2113cc471ae3600000012607a5b6308e7476800000024c1f0f9c471ae36000000125fdbcae08e7476800000024c0f5cfc471ae36000000125fecd36238d71b000000092faf76749211beefd0000000498156cf88df77e800000024bf683ec46fbbf4000000125f398b72235f080000000092f0ce13046fbbf4000000125f5cbd6237ddfa000000092f5f16f11beefd0000000497b42a388db99cc00000024bc840ec911af84000000004978f6af88d7c20000000024ba475ad211beefd0000000497ed2a588db99cc00000024bd2b8bc11beefd0000000497ce85788db99cc00000024bc37d6c846be100000000125cfcd6e235f080000000092ebb40b11a7e0f800000049715b6f8235f080000000092e7eb0711a7e0f8000000496f79d59208df77e800000024bd7d70c46dcce6000000125da146e08df77e800000024bc8525c46dcce6000000125d25d9e4235f080000000092e4175b11af84000000004972588388d7c20000000024b8106cd846be100000000125c8375e234fc1f000000092db2a23046be100000000125c08c16234fc1f000000092d75a472492,by decide +kernel⟩
theorem r3_45 : Covered 3 w3_45 := .branch w3_45 0 r3_46.cover r3_47.cover
def w3_48 := cut w3_44 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_48 : Block 3 w3_48 :=
  ⟨8,0x4477988e0000001265eae8e23bcc470000000933a70f311ce8ed000000049941471908df77e800000024c570d8c46fbbf400000012614e30e237ddfa00000009315d43311af84000000004981b96b9208ef311c00000024ccc445c473a3b400000012641c11e08ef311c00000024cae5e3c473a3b400000012632fcde4237ddfa0000000930e929f11beefd00000004988347b88d7c20000000024c1d1fbc846fbbf40000001261d4706235f080000000092fc59f3046fbbf40000001260eb1d6235f080000000092f527032484681294000000126065fbe2304d1b000000092f06ec304681294000000125e1e81e2304d1b000000092de476f111a04a50000000497a71a588c1346c00000024b8943bc11a04a500000004974f97d88d0252800000024b8b5efe118268d800000049682d418c234094a000000092e5583711a04a500000004978825b88c8a0cc00000024b7a270c84609a3600000012597e2ce2304d1b000000092c00ac3118268d8000000496600f388b9df8400000024ae5b43c904681294000000125d407762322833000000092d7a0d304681294000000125c5d1262322833000000092d09d972118268d80000004962904588c1346c00000024af8d50e118268d80000004962989388b9df8400000024acad26c118268d8000000495f22f988b9df8400000024aaf865c924,by decide +kernel⟩
theorem r3_44 : Covered 3 w3_44 := .branch w3_44 2 r3_45 r3_48.cover
theorem r3_36 : Covered 3 w3_36 := .branch w3_36 0 r3_37 r3_44
def w3_49 := cut w3_35 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_49 : Block 3 w3_49 :=
  ⟨9,0x4477988e000000126bd6cce237ddfa000000093387b470477988e000000126a36766237ddfa0000000932bdb7b211a04a500000004988e4b188d0252800000024c16338e11a04a500000004989046188c1346c00000024bad787c11a04a500000004982e67f88c1346c00000024b7e1e4c90477988e0000001268889d6237ddfa0000000931ece7f0477988e0000001267acaee23bcc47000000093366b87846fbbf400000012647acfe237ddfa0000000931155cf48468129400000012616d98e234094a000000092f8e21344681294000000125fc465e234094a000000092fea6ff118268d80000004975e5378c234094a000000092f922eb118268d80000004969a0c38234094a000000092ec0c07118268d8000000496ca18b88c1346c00000024b1a361d24845950ce000000125bd1326225a1a1000000092b6d483045950ce0000001258878de22ca867000000092b8cb8b844b434200000012522b79e222ca867000000092d2409f116543380000004962c4d5c225a1a10000000929e9683045950ce0000001258058de2291a35000000092ace9fb045950ce00000012567543e2291a35000000092a099472112d0d080000004942ef3b88968684000000249e7c30e1845950ce00000012588f51e2291a350000000929d5d4b045950ce0000001257214ce2291a350000000929254c72112d0d08000000493ae44588968684000000249aca0de112d0d08000000493b02b58888f74000000024939c87c112d0d080000004935b2e78888f74000000024910f2dc9045950ce0000001255a531e2291a3500000009286da57045950ce00000012541b32e2291a350000000928ddb631148d1a8000000493d77c9a4225a1a1000000092738e131111ee8000000049300a598225a1a100000009267d62b1111ee80000000492a47cb908968684000000249814c0c4447ba00000001247325ae08968684000000249533a9c4447ba00000001248333662223dd00000000922e76174924,by decide +kernel⟩
theorem r3_35 : Covered 3 w3_35 := .branch w3_35 2 r3_36 r3_49.cover
theorem r3_7 : Covered 3 w3_7 := .branch w3_7 0 r3_8 r3_35
def w3_50 := cut w3_6 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_50 : Block 3 w3_50 :=
  ⟨11,0x223bcc470000000938467f311a04a500000004998c217823bcc4700000009370ff6f11a04a5000000049a4256388d0252800000024c7f3d2d2116543380000004982d62188b2a19c00000024b72d25d11654338000000497a648388b2a19c00000024bda77bc44b43420000001259972be308b2a19c00000024b765c1c44b4342000000125112eee08b2a19c00000024b36853c44b434200000012547de76225a1a10000000927a6d43490477988e000000126cd30ee23bcc470000000935bbc938468129400000012667b32e234094a000000093163e0b11a04a5000000049861a9fc823bcc47000000093506d5f11de623800000049b5a5c988df77e800000024d12b1ac846812940000001263b2c16234094a00000009301b68f11a04a50000000498eea5788c1346c00000024bdb0e9c92116543380000004970fd6988b2a19c00000024b8f6bbc44b4342000000125759ae6222ca867000000092f5cb73112d0d080000004966a7c5822ca867000000092cf3b0b112d0d0800000049537f878c22ca867000000092c4eb5311654338000000495ddd7fc225a1a100000009292e5ab112d0d0800000049394c3388968684000000249a918fe4116543380000004959090788b2a19c00000024b3de1cc452346a0000001254fe4864225a1a10000000927ff407112d0d080000004930bc4f8896868400000024a00c0bc4447ba0000000124b062a6492421eedf700000009285212310f76fb8000000493b7079c21eedf70000000925d76f710c439b80000004918d185821eedf700000009250360310c439b80000004912a6019221267e20000000921e5a1310933f1000000048ebf4f788499f8800000024735a51e410f76fb8000000493351d5887bb7dc000000249f84a0c4310e6e000000124a8f056421eedf700000009240f1db10c439b8000000490b758f821eedf700000009257431b10f76fb80000004917dcdda2188737000000092068fff24424cfc4000000123fe895e21267e2000000091ec34931064586800000048e06859821267e2000000091dcb6c31064586800000048d9184f92421eedf7000000092327b9710c439b80000004903651588621cdc0000002476ce22d043ddbee0000001244c540e2188737000000091fb68c710c439b800000048e866d7a421267e2000000091ad4e1710933f1000000048d7782b88322c3400000024607ceac4424cfc4000000123479fde21267e2000000091a57d131064586800000048bcbc998c21267e200000009182c2431064586800000048aaee6388322c34000000244a42dad0424cfc4000000122fd9b5621267e20000000917a4d378419161a0000001229cce9e20c8b0d000000091261beb1064586800000048914e39c92087bb7dc0000002487cf24c43ddbee0000001242f9d5f08621cdc000000247b7db1c4310e6e000000123959cb62188737000000091c44b339043ddbee000000124719b2621bb1560000000920fe23f043ddbee0000001245fe94621bb15600000009207792b210c439b800000048ef421388621cdc0000002479ad60c42adde20000001237a8c7e08621cdc0000002477af73c42adde20000001236b82f64908499f880000002470db28c419161a00000012330656e08499f8800000024667ab6c419161a000000122ddb05e221267e2000000091b4dd571064586800000048c543a1821267e2000000091935b7310933f1000000048c62547c20c8b0d0000000916221f318424cfc4000000122ea865621267e20000000919a21db107b8b8000000048b7d8d9908322c34000000245130e2c419161a000000122941e3e209b42e0000000911e8f6b0419161a00000012289f286209b42e00000009119f71b2410933f1000000048c9c991883dc5c0000000245a66bdc10933f1000000048c64179883dc5c00000002458c041c8419161a0000001227e4bc620c8b0d0000000913903438419161a0000001227eb89e209b42e00000009114d5cb0419161a0000001227274be209b42e0000000910f2dab24924,by decide +kernel⟩
theorem r3_6 : Covered 3 w3_6 := .branch w3_6 2 r3_7 r3_50.cover
def w3_51 := cut w3_5 1 true
def w3_52 := cut w3_51 2 false
def w3_53 := cut w3_52 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_53 : Block 3 w3_53 :=
  ⟨7,0x443ddbee000000125eec99e21267e2000000092a1dce7043ddbee000000125ed182621eedf7000000092bc38374424cfc4000000124d25276421eedf7000000092b6489310f76fb80000004944c90d887bb7dc000000249c7e0ee4424cfc4000000124c3f7e621267e20000000921ed37b410f76fb8000000494d9e5b887bb7dc000000249fa239e10f76fb8000000494041e188621cdc00000024962895c10f76fb8000000493265fb88621cdc000000248f671dc910933f1000000049166f8d88499f880000002481ba4bc424cfc40000001242b879e20c8b0d000000091ed44ef249,by decide +kernel⟩
def w3_54 := cut w3_52 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_54 : Block 3 w3_54 :=
  ⟨16,0x223bcc47000000093db579f11de623800000049dc431f88ef311c00000024e6b343e445950ce00000012713192622ca8670000000934a671b411de623800000049dd36e788ef311c00000024e5feb9e11de623800000049d102a188d0252800000024dede82c11de623800000049c0407188d0252800000024d6a5e2c91165433800000049a4485388b2a19c00000024cb1721c45950ce0000001261974672423bcc470000000939a6c4b11a04a5000000049b99afb823bcc470000000937d97fb11a04a5000000049ab8ac9908ef311c00000024dd9394c477988e000000126bceb8623bcc47000000093517253911a04a5000000049a7b39f88d0252800000024cab61fd0477988e000000126d0f7be23bcc470000000935a3fcf8477988e000000126adb79e237ddfa0000000934402cf0477988e00000012691a47e237ddfa0000000933628ab24468129400000012668236e234094a0000000931dc89311a04a5000000049882673c9222ca86700000009322be6f11654338000000498401b7c22ca867000000093038bd3112d0d08000000496dc7a5822ca867000000092e9bd97112d0d0800000049613edd9208ef311c00000024e03e5bc477988e000000126dd248e23bcc470000000935f26a3911a04a50000000499ca9fd823bcc4700000009360360f11de623800000049a7ab3388ef311c00000024d45c9ec46fbbf40000001267e45b6488d0252800000024ceabbac468129400000012633f7de908ef311c00000024d79054c46fbbf400000012697370e08ef311c00000024d3c243c46fbbf40000001267920c6423bcc470000000934c684311de6238000000499d2fffa237ddfa00000009327e54b0477988e0000001267abece23bcc4700000009333000711de6238000000499a4d9b88e7476800000024cae198c911beefd000000049957e8188df77e800000024c64e84d2446812940000001262e2e16234094a000000093153ccf118268d8000000498133798234094a00000009306bfd7118268d8000000497a0c0d9208ef311c00000024d42da1c477988e0000001267ed77e88df77e800000024cb47edc11de623800000049a0436d88ef311c00000024cddde7c477988e0000001265ed56f2237ddfa0000000931d4ad7211de6238000000499ada6988ef311c00000024cb7c41e11de623800000049967e4788e7476800000024c8fcd0c11de6238000000499712ad88ef311c00000024c95128d11ce8ed0000000498e236792237ddfa0000000931bbbe711beefd00000004988def988df77e800000024c28a17e411de62380000004997891788e7476800000024c9850cc11de6238000000499388a388e7476800000024c7879dc8477988e0000001264c919e23bcc47000000093215f3f11de6238000000498eb9cdc88e7476800000024c5204cc11de62380000004991289788ef311c00000024c794d7e11de6238000000498ef9db88eb38f400000024c6606ec11de6238000000498cfc6588eb38f400000024c56268c911ce8ed0000000498ab33988e7476800000024c4253fc473a3b40000001261945272488df77e800000024c4fd60c46fbbf4000000126182c3f08df77e800000024c2e0c8c46be10000000012604f2fe08df77e800000024c0ebf5c46be100000000125f56306492234094a00000009307ff3711a04a5000000049857e9988c1346c00000024be208cc84681294000000125efb7be2304d1b000000092e561bf04681294000000125f3bf96234094a000000092f043af11a04a5000000049744921c88c1346c00000024b5914fc92445950ce00000012618c81622ca867000000092eb9e6b445950ce000000125db233622ca867000000092f422c3112d0d080000004966cd3f8c22ca867000000092f0eaf311654338000000496720d5a225a1a1000000092a7b9df045950ce000000125a60b6e22ca867000000092bfe627116543380000004961e56988a468d400000024ac48dcc9112d0d0800000049566c458896868400000024a2d3d4d249,by decide +kernel⟩
theorem r3_52 : Covered 3 w3_52 := .branch w3_52 0 r3_53.cover r3_54.cover
def w3_55 := cut w3_51 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_55 : Block 3 w3_55 :=
  ⟨9,0x4477988e0000001280f52e622ca867000000093b1c7ef0477988e00000012830cf4e23bcc47000000093d49adf445950ce0000001270313ae423bcc47000000093bd5e2b11de623800000049d69e9d88d0252800000024e0deeec11de623800000049cc7ed388d0252800000024dc0369c91165433800000049b43ebb88b2a19c00000024c706ded0477988e0000001274ccc1e23bcc47000000093b5989b11a04a5000000049c6d4fd908ef311c00000024e0ba37c4681294000000126b58a4e08ef311c00000024e42c2fc477988e000000126d6175688d0252800000024d0ebcfc911654338000000499de1ed88b2a19c00000024c21abcc45950ce00000012637412e225a1a1000000092f2e28b24910f76fb8000000497f3025887bb7dc00000024caf899c424cfc4000000125a77476421eedf7000000092c5780710933f1000000049361bc5821eedf7000000092e739f710f76fb8000000494fb1bba21267e20000000924947cb24,by decide +kernel⟩
theorem r3_51 : Covered 3 w3_51 := .branch w3_51 2 r3_52 r3_55.cover
theorem r3_5 : Covered 3 w3_5 := .branch w3_5 1 r3_6 r3_51
def w3_56 := cut w3_4 0 true
def w3_57 := cut w3_56 2 false
def w3_58 := cut w3_57 0 false
def w3_59 := cut w3_58 1 false
def w3_60 := cut w3_59 2 false
def w3_61 := cut w3_60 0 false
def w3_62 := cut w3_61 1 false
def w3_63 := cut w3_62 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_63 : Block 3 w3_63 :=
  ⟨13,0x2240db640000000939874ff1206db2000000049ba9d098240db640000000938795931206db2000000049bb0c2789036d9000000024d92ce8d21206db2000000049ba798389036d9000000024dae051c481b6c8000000126c6f2af223fd55d00000009362ebe311feaae800000049acbda588ff557400000024d6a1d8c47b9aca000000126a3138648240db64000000093646bcf1206db2000000049b219e389036d9000000024d6d62cc1206db2000000049adf7bd89036d9000000024d6f2e9c481b6c8000000126a63f0e9223fd55d0000000935aca7b11feaae800000049a94843c23fd55d0000000935271e711ee6b2800000049a4bfb5823fd55d00000009352e9e711feaae800000049a521e9a23dcd65000000093415c6b248481b6c8000000126d725ae240db6400000009359c14b0481b6c8000000126c715fe240db640000000935aaaa71206db2000000049a8e813a423fd55d00000009350acbf11feaae800000049a867d588f7359400000024d1f496c447faaba000000126a37d1e23dcd6500000009348c6c7047faaba00000012691d3c623dcd650000000933ff7eb1847faaba000000126978f1623fd55d00000009347e3c7847b9aca0000001267dd84e23dcd6500000009335fa37411feaae800000049a1fcdd88ff557400000024d23b91c47da1060000001268012de423dcd65000000093371d3f11ee6b2800000049990dd388f7359400000024cdc867c47997fa0000001265c6d9e49209036d9000000024d6da9dc481b6c8000000126a52ab6240db640000000934dce431206db2000000049a94ce589036d9000000024d2718cc90481b6c8000000126a662c6240db640000000934e817b1206db2000000049a7627d89036d9000000024d299ded8481b6c80000001269d0bde240db640000000934a1e331206db2000000049a3dfeb89036d9000000024d16dfde41206db2000000049a535f789036d9000000024d181c0c481b6c8000000126875d16240db6400000009346081f1202c39000000049a0d1cb924908ff557400000024d26d1fc47b9aca000000126818fde08ff557400000024d13b6ac47faaba0000001268ab46623ed08300000009340eb3f211ee6b28000000499c0247888ff557400000024d1698dc47faaba0000001268bd89623fd55d0000000934191cb611ee6b28000000499c5831823fd55d000000093414ec711f68418000000499e7151823fd55d000000093419f2311feaae8000000499e9e9ba23ed08300000009338d3e3211ee6b28000000499a00cb88f7359400000024cbfe1be1847faaba00000012689e42623ed0830000000933c12eb047faaba00000012681df5623ed08300000009338162f211ee6b280000004999963388f7359400000024cbcd56e11ee6b280000004999986588f32ff400000024ca92ecc11ee6b2800000049979cdf88f32ff400000024c99696c9047faaba00000012679ce2623ed083000000093387c6b11f68418000000499a099fa08ff557400000024ceb81dc47faaba0000001267a7ca623f52b800000009338d853211f68418000000499a383f88fb420c00000024cc83ddc47da10600000012660144f2423dcd650000000932fa72311e65fe800000049959c0b823dcd650000000932ba0db11e65fe800000049939a51908f7359400000024cacf1fc47997fa00000012644c58e08f7359400000024ca4ee2c47b9aca0000001264e721f08f32ff400000024c8b392c47997fa00000012640c95e23ccbfd0000000931e6507924924,by decide +kernel⟩
def w3_64 := cut w3_62 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_64 : Block 3 w3_64 :=
  ⟨8,0x11206db2000000049ca8f5389036d9000000024e1578ae1206db2000000049c181a388ff557400000024dc2e57c1206db2000000049b9b82b88ff557400000024dcb91cc47faaba000000126c2a7ae909036d9000000024dc3f8ec47faaba000000126bd94de23fd55d00000009366508b11ee6b2800000049aa0509823fd55d0000000935edb8f11ee6b2800000049a656419209036d9000000024da561fc481b6c8000000126c332ef08ff557400000024d5cef0c47faaba000000126b0f35e23fd55d0000000934f93af611feaae800000049aba67f88f7359400000024d14d4ec11feaae800000049a7d28188f7359400000024cf6919c924,by decide +kernel⟩
theorem r3_62 : Covered 3 w3_62 := .branch w3_62 2 r3_63.cover r3_64.cover
def w3_65 := cut w3_61 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_65 : Block 3 w3_65 :=
  ⟨7,0x11206db2000000049d33a5f89036d9000000024ea2b05c481b6c800000012728113e240db6400000009384451784481b6c8000000127524aee240db6400000009395efcb1206db2000000049c284a9c09036d9000000024e60b55c481b6c80000001270e9a3f09036d9000000024e18f34c47faaba000000126e83bce09036d9000000024dd6201c47faaba000000126e8ced623fd55d000000093639457486,by decide +kernel⟩
theorem r3_61 : Covered 3 w3_61 := .branch w3_61 1 r3_62 r3_65.cover
def w3_66 := cut w3_60 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_66 : Block 3 w3_66 :=
  ⟨3,0x89036d9000000024f31619c481b6c8000000127de5646240db64000000093aa49df2,by decide +kernel⟩
theorem r3_60 : Covered 3 w3_60 := .branch w3_60 0 r3_61 r3_66.cover
def w3_67 := cut w3_59 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_67 : Block 3 w3_67 :=
  ⟨10,0x11206db2000000049f66fd189036d9000000024f92804c481b6c800000012781e0c689036d9000000024f19544c481b6c800000012791005e240db64000000093a3673b18481b6c800000012783fac6240db640000000939c81671206db2000000049c25d6b89036d9000000024e73100c47faaba000000126eeacae48240db64000000093a47a3b1206db2000000049c728bf89036d9000000024e48c34c47faaba000000126ff720e4240db640000000938e94d711feaae800000049be01c388ff557400000024da61b5d0481b6c8000000126fffa4623fd55d0000000936d9ad311feaae800000049b13bb588ff557400000024d6d371e4924,by decide +kernel⟩
theorem r3_59 : Covered 3 w3_59 := .branch w3_59 2 r3_60 r3_67.cover
def w3_68 := cut w3_58 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_68 : Block 3 w3_68 :=
  ⟨6,0x2240db640000000943365031206db200000004a153d2589036d9000000024fa1fcbd0481b6c80000001285d3f0e240db64000000093ee019f4481b6c8000000127c965ae240db64000000093c7df631206db2000000049e51c9589036d9000000024e96df5c92,by decide +kernel⟩
theorem r3_58 : Covered 3 w3_58 := .branch w3_58 1 r3_59 r3_68.cover
def w3_69 := cut w3_57 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_69 : Block 3 w3_69 :=
  ⟨3,0x89036d90000000251ed94cc481b6c8000000129735d86240db64000000094335a8f2,by decide +kernel⟩
theorem r3_57 : Covered 3 w3_57 := .branch w3_57 0 r3_58 r3_69.cover
def w3_70 := cut w3_56 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_70 : Block 3 w3_70 :=
  ⟨10,0x2240db64000000094bd620f1206db200000004a2d714989036d90000000251ca7b4c481b6c800000012849fdfe4240db640000000945ee4c31206db200000004a07c40589036d9000000024f592a0c481b6c800000012782728f209036d90000000250a4be3c481b6c8000000127ee1856240db64000000093dcd5bf8481b6c8000000127f01aee240db64000000093aa57e70481b6c8000000127bbb9b6240db64000000093b7a1f31206db2000000049cf1e8b89036d9000000024e46cb9e4924,by decide +kernel⟩
theorem r3_56 : Covered 3 w3_56 := .branch w3_56 2 r3_57 r3_70.cover
theorem r3_4 : Covered 3 w3_4 := .branch w3_4 0 r3_5 r3_56
def w3_71 := cut w3_3 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_71 : Block 3 w3_71 :=
  ⟨12,0x11206db200000004ac1202f89036d9000000025344c6ac481b6c800000012864dd8e240db64000000094d4b0671206db200000004a1149539209036d90000000254b7bd2c481b6c8000000129139dee240db64000000094b50b7b1206db200000004a050c2b8240db640000000948da4271206db200000004a1d8fc989036d9000000024fa5fa5d248477988e0000001284b5af623bcc47000000094152b3b8477988e000000127a5aad622ca8670000000936ea6270477988e0000001278dc9b622ca86700000009368648b2443ddbee0000001269d71be21eedf700000009298942710f76fb8000000498390b188499f8800000024a8c16bc90477988e000000127f80e7623bcc47000000094339a931165433800000049ed5fd7908ef311c0000002501a545c477988e00000012764393e88b2a19c00000024d5d582c11de623800000049f2e7fd88ef311c00000024e9246dc477988e0000001272a039f222ca8670000000933dbdff2443ddbee00000012642cb9e21eedf7000000092f9d65b10933f10000000494cd719821eedf7000000092e3c6c710933f100000004943975d92423bcc470000000937186f711de623800000049b9b383c22ca8670000000930aa7b3116543380000004951c03b88b2a19c00000024c3f5e0c44b434200000012554bf464823bcc4700000009370ab0711de623800000049e3db1f88d0252800000024dae5cec845950ce0000001261ac25622ca8670000000931128c3112d0d0800000049574a4b822ca8670000000930e28f7112d0d080000004957aebb92421eedf7000000092a0c61f10f76fb8000000491c9b83a21267e2000000091cbcf8f043ddbee00000012557634e21eedf700000009249206f4424cfc4000000123c15bc6421eedf700000009239e0ab10c439b800000048e7314f821eedf7000000092433b4710c439b800000048ed29d9908499f8800000024581294c424cfc4000000122ddd51708499f8800000024583a83c419161a000000121e2ae5608499f88000000245be3d6c419161a00000012205a30e4821eedf700000009249d43b10c439b800000048f1b4cd821eedf70000000924dc4eb10c439b800000048f4dfcd908499f88000000245ea4e9c424cfc400000012306c60708499f88000000245ecf63c419161a000000122226c4e08499f8800000024610483c419161a0000001223949a649208ef311c00000024ef9a6dc4681294000000126c87d0608ef311c00000024ecbe23c4681294000000126b5658e422ca867000000093006a1711654338000000498469ed8896868400000024ab073fc1165433800000049809e2f8896868400000024a9a268c90477988e0000001274ae5fe234094a0000000934f051b0477988e0000001272bd10e234094a0000000934145bb211654338000000497b4e6f88b2a19c00000024baac11e11654338000000497bba3d8896868400000024a7ad98c116543380000004975c6a18896868400000024a52d52c9210f76fb80000004951a9db887bb7dc0000002493521ec43ddbee000000124938a47221267e2000000092437f9710933f1000000048f515cba087bb7dc00000024a4552bc43ddbee00000012487e27621eedf700000009268a4bf10c439b8000000491defeb9221267e200000009235451310933f1000000048f020bba421eedf70000000924e0bbf10c439b800000048f6b79f821eedf70000000924a8da310c439b800000048f69d13908499f8800000024625d06c424cfc400000012319c13f08499f8800000024628a13c419161a0000001224a764e08499f8800000024636680c419161a00000012256298e4821eedf700000009244bf0710c439b800000048f4c0b3821eedf70000000923cb2ff10c439b800000048f1bd3f908499f88000000246e6957c424cfc400000012318565688499f88000000246d26dcc424cfc4000000123106ac6c21267e20000000918cef0f10645868000000489725cf821267e200000009188fe9b1064586800000048ad889b88322c34000000244b4c2dd24924,by decide +kernel⟩
theorem r3_3 : Covered 3 w3_3 := .branch w3_3 2 r3_4 r3_71.cover
def w3_72 := cut w3_2 2 true
def w3_73 := cut w3_72 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_73 : Block 3 w3_73 :=
  ⟨14,0x11206db200000004ad94e7f89036d90000000253417b3c481b6c8000000127d63c46240db640000000940fdbf790481b6c800000012b6e41ce240db64000000094f7ad731206db200000004a14472d89036d90000000250d83f0e48477988e000000127c2f28623bcc47000000094059a7f8477988e000000126e69ba622ca867000000092f800e70477988e0000001273b523622ca867000000093282b132443ddbee000000125cbc55621eedf7000000092792cf310933f1138eb5bc8fb6181821eedf7000000092af5e7f10933f1000000049199e439208ef311c00000025076be1c477988e000000127770f2622ca8670000000934b5c5f0477988e0000001279ba75e22ca86700000009362913b2443ddbee0000001266d883621eedf7000000092619e8310f76fb8000000494188a3c908ef311c9ff86a44dcf8c8c46812944f1400a25f485e608ef311c00000024e2ad4dc46812944f5caf626283836422ca867273b523927d8a37116543393141c1c93f0ae38896868496be3b447fcb9bc1165433932a949894d8f0f88968684977df70487e4b0c90477988e00000012655292e23bcc470000000933dcf7b845950ce00000012568167e22ca867267b9ef92b4a0bb112d0d09304682c91e2417822ca867000000092cac3b3112d0d09315e53492abc3392421eedf7265056291fd141b10f76fb929a8d9c8be6bf1887bb7dc95a05a04683158e4424cfc44abd7a022f1971e21267e224740bb10f66a1f410f76fb8000000491d02eb887bb7dc96514a24703587c43ddbee4b742c123ba6fc7221267e225b01dc11bc78ff10933f11268dfac8a0d217a421eedf7243f258917d594b10c439b91e0a7a087c2d91821eedf7247890611a14bdf10c439b91ff05f48900a5f908499f888d062b242ce183c424cfc44583c3d2168f27e20c8b0d223f26d106f7863110933f111c0d62086e97a588499f888c164364378b32c419161a450cde621366916308499f888865eae41bfbd2c424cfc44480530210cba1708322c3486f166640a8eabc419161a42197432054af66209b42e20c861f0fe3c5af0419161a426ec292083b26e209b42e20f411c0ffc653b2410933f11143be0884dd85188322c34881d9e64160670c419161a42bfc6b2027b21620c8b0d21864eb902a29b392410f76fb925578688e0b0cf88621cdc90ce560450ef81c10f76fb926b49e88eee43788621cdc9188f22458e26bc8424cfc44774df92205582621267e22341b4890c2a6234424cfc447d8536224863b621267e22376a5490e605ab610933f1116389b086193ad88322c34892a1e24206389c419161a439a301207ebeb6821267e222ff4c390e68c03106458691430d7485369d988322c348830900419a60ad2490477988e0000001269bdac623bcc470000000935b0cbf845950ce000000125ba160622ca867000000092ddaa67112d0d080000004935a4f3822ca867000000092ed75af112d0d08000000493ef0239208ef311c00000024d9527dc477988e000000126d97f6708b2a19c00000024be66b1c45950ce0000001251ab94622ca86700000009299ddc79210f76fb800000049346fd5887bb7dc000000247d8535d10933f1000000048beb1e7821eedf70000000928aca7710f76fb8000000490eec4da21267e2000000091ab0d7b210f76fb927de0488fb553188621cdc92292d245fe986c10f76fb80000004906172988621cdc92b01ae4660f75c8424cfc4482e4f2220b0d1e21267e2243bb13912157b38424cfc44660f76220c23fe20c8b0d22ba7b11089bcd70424cfc446b5e082243d06e20c8b0d22e7fa110a9017f2410f76fb8000000490f3c1788621cdc000000246b5e07c10f76fb80000004916d4a588621cdc000000246fde4ac8424cfc400000012273484e21267e20000000914e937f8424cfc446fde4b2274737620c8b0d230ee3b10c495a70424cfc447398a8229e5c4e20c8b0d232f7df90dca4df24924,by decide +kernel⟩
def w3_74 := cut w3_72 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_74 : Block 3 w3_74 :=
  ⟨14,0x2240db64000000094f69d0f1206db2000000049f26acf89036d90a9cf52e4f9b209c481b6c852e6ad72593625e09036d90ab77c8250df2f3c481b6c853d315a2763f5ce240db6428f2a63932a14a3490481b6c800000012addf206240db6400000009477125f1206db200000004a55213bc240db6400000009479531b1206db215223b109bcb97b8240db64000000094aca9ef1206db2000000049dcad9b92423bcc472a61d2b12c285b711de62395655e349d6f6c388b2a19ca7364f64c89201c8477988e50d6c7f246a2a0e22ca867275bdb1119b7fff0477988e51dc498265043e623bcc4727f4667929de12f445950ce4fd75d6241a75364887bb7dca126b8e4639cd5c43ddbee5193fd623fdc167087bb7dc9912404416104bc43ddbee4dc41ef22efe25621267e225d124410ddc9732411de623800000049b883dd88ef311c000000250bbdb5c45950ce00000012760a5a6423bcc47295484f137758a711de6239433a0b097a5f8da22ca867285dedb126bff430477988e0000001276e334e23bcc4728bef05133b6847445950ce516a01f257373764887bb7dc000000249717e9c43ddbee4ec14b523be27de21267e2265c9ac914dd54f043ddbee4f85e512468782621267e226ca8d191aad5bb248477988e4ca8529233a407e22ca867253bc2610ffc0bf1165433920f047082f086ba08ef311c9a9e4ee483c11bc477988e4de5cbe248171c708b2a19c97a5f8e45ed6bfc45950ce49b7c6d21c88db69087bb7dc9069d4e3ed7faec424cfc445dfc4b1e0df756087bb7dc935ffa2411ec2dc424cfc4477c4fc1f4a6f96421eedf721c88db8f083ec710933f11047b0b8729527b88499f887d354783655449d043ddbee4553eb51f4d51de21267e2218494a8eff14db10933f10fec4790728cb9f88499f888160d0a3a90b3fe490477988e4e6cfe224dbe36623bcc472772b67131a884b11a04a5137ad83094b748f908b2a19c99db424478b411c45950ce4a5ba4822a9f5a622ca8672577a8591860d1390477988e4f4fb942677e786234094a272df2312bbd42b0477988e4fac78926b35e5e234094a275f4a292dce34b2116543393591ec891c24af88b2a19c9b9a6ea49735f0e116543392dce34c91c65798896868494eac5846ca7dec116543392fa42f492eaf2b8896868495e2e96476bb75c9210f76fb92b9b9bc8a998f3887bb7dc91c24b04309294d10933f112343c148153e7f821eedf725f001d11b0ad8710f76fb925cd7c48944ca3887bb7dc93ec51c4661aeec4310e6e48f720022a9b6fe488499f8893c967a44937afc424cfc447639e92134154e21267e223fa28390ca7d139210f76fb91860d148160d09887bb7dc8d94fbe419a048e10933f110f7d4987c8269788499f888944ca43f3fbfee10933f1106681247c8575788322c3480df29e3bbfa1bc10933f1109bd2387e82b7b88322c34829cd383cd53c8c9043ddbee476bb76225220ee21887372330d77909bd237043ddbee47fcb9c22aaafa62188737237d08311112bdb10c439b917d594c8662cbba421267e222a9b701052bc2310933f111112bdc829cd3788322c34865f13440287e5c4424cfc445f35f92197c4ce20c8b0d22744bf9085756b0424cfc444ec8ed210cbc6e20c8b0d21efbdd903f333718424cfc4433165e201517e620c8b0d210cbc70fc02b6710645869025b6dc7ba6a6b88322c3481fd2703e4a0d9e410933f110e2e70481fd26f88499f8887c2d9241617d7e1064586909dfc987fbd74788322c3485a3ca040463abe106458690585f607fbe5218826d0b881a8ef83ebb7a9c1064586906fef4c808d5858826d0b88269d5e3f27c56c924924,by decide +kernel⟩
theorem r3_72 : Covered 3 w3_72 := .branch w3_72 2 r3_73.cover r3_74.cover
theorem r3_2 : Covered 3 w3_2 := .branch w3_2 2 r3_3 r3_72
def w3_75 := cut w3_1 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3_75 : Block 3 w3_75 :=
  ⟨10,0x11206db20eb72a8c66d29e989036d909a041863a233f3c477988e3fd4d5b18233efe4240db6429552318ff813331206db2134dcea8757dc2f89036d908eda29e383fd54d0481b6c856d604223b68a76240db6427e60d1904808671206db2148095f0892be93c240db6425340288e8ebecb1206db2133d7f787c9df1bc908ef311c8eb64da35c0c90c43ddbee410295219a0de6e08ef311c94a66da3a2fe68c477988e4cde75e1f20332f08ef311c892be9434d9ce1c477988e478ac711d76a9ae22ca8672256a5f0dd67c4b2443ddbee47612d519de011e21eedf720d90908c624ec348477988e3a3afb3175a8aa623bcc4720e1e700c6928e310f76fb8edc6d9c5a475959209036d90b3a49ac4cf5fddc481b6c853e49c023c56386240db642abdc1c9284694f8481b6c84f24ea320e1e6fe240db64287fda51285e0e71206db213a9836c896ac8b9209036d90b7a6bb850ffb49c481b6c856ce27e261c76f6240db642bf13ea1382f57b8481b6c8528f259261fba76240db64282b22f91cdec330481b6c853da74427098026240db6428df77c12566837248477988e4f0ac4920d9090623bcc47287182e91282e3b8477988e4a11a541f5710be22ca86723b2d9b0edc6d9b0477988e4c38edf20eeaed622ca86724dbb128fb979ab2443ddbee4c048cf1daa70a621eedf722505c78d1b357310f76fb91c80fc87112fa5c823bcc472937fe191c80fc711de62394ee369c927f0cdc23bcc472705eaf9124c8f7116543392ebcbf883a881b823bcc4727c9ab411b8411f11654339355cf0c88a38899221eedf727aa6bc906ac30310f76fb924fe19c77fad8b887bb7dc96142dc3ee888de48477988e44b56461dbaa64622ca86720eeaed8d1dd3e70477988e4737b0d1f75252622ca867224991f0e25e717210f76fb8fb979ac5d07f27887bb7dc83a881c3188d2ee10f76fb8e25e71858b5f0b887bb7dc781da08318b563c424cfc438f633415c921fe4823bcc4724acd07107658a7116543391b84120781da07823bcc4725936261115e6631165433923515087df9e139087bb7dc88a388a35b3247c43ddbee466e0001e1325ae21267e221f95798e4b7c1b210f76fb8fbf3c286b6d2ef88499f88784c96c2e98cb0c10f76fb905e10d8726471988499f887daff5e32d2c7dc924a,by decide +kernel⟩
theorem r3_1 : Covered 3 w3_1 := .branch w3_1 2 r3_2 r3_75.cover
theorem replay3 : Covered 3 (initial 3) := r3_1
def w4_1 := initial 4
def w4_2 := cut w4_1 2 false
def w4_3 := cut w4_2 2 false
def w4_4 := cut w4_3 2 false
def w4_5 := cut w4_4 2 false
def w4_6 := cut w4_5 0 false
def w4_7 := cut w4_6 1 false
def w4_8 := cut w4_7 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_8 : Block 4 w4_8 :=
  ⟨10,0x2262a4420000000945f8bab12efff080000004a1f9ccf8262a44200000009456ba63131522100000004a26e8a3c25dffe10000000943dc56f12efff080000004a1b48338977ff84000000250b73c9e484b2fa820000001285cef4e2597d410000000941e82d744b2fa820000001283a67ce2597d410000000941dafff12a8d5480000004a06b4278c2597d410000000941ebff712a8d54800000049ff0f2f82597d410000000940da61712a8d54800000049feb9bf89546aa400000024fb5574d24131522100000004a2a57ad898136f000000025113420c131522100000004a25c1b7898136f0000000250eee0cc84bbffc200000012857a74e25dffe100000009424f60b12efff080000004a15f1b9896ee9d40000002507014dc904c548840000001288480662604dbc00000009432887f04c5488400000012871cba62604dbc00000009429418b212efff080000004a115bbd8977ff84000000250660fde12efff080000004a1163ad896ee9d40000002504bf33c12efff080000004a0cc9f7896ee9d40000002502773ec9212cbea080000004a05c8258965f5040000002503036ec4aa3552000000127f7db1622597d41000000094099d5712a8d54800000049fcc70182597d41000000093fa0ccb12a8d54800000049f509df8c2597d4100000009404f4ff12cbea0800000049fe15ffc2551aa9000000093ec216b12a8d54800000049f2668d89546aa400000024f70b11e412cbea080000004a019461895d203400000024fcd2cfc12cbea0800000049fd0e4f895d203400000024fa94b7c84aa3552000000127b4dfde2551aa9000000093d3738312a8d54800000049ed3fd3894bd38400000024f2a8bbc92484a1ad0c000000127d8c126250d686000000093dd184b1286b43000000049ee87cd8932bd8800000024f3284ac912451f0800000049e55d4b89228f8400000024ead33ed04a1ad0c000000127b668be250d686000000093c9a85b84a1ad0c000000127981cde24caf62000000093bbc83b04a1ad0c000000127755a2624caf62000000093aa8eb72449147c2000000127513afe248a3e10000000939ac41312451f0800000049c4ece1c909435a1800000024f7551cc4995ec400000012778c3c609435a1800000024f3377ec4995ec4000000127587c764248a3e10000000939b0b2312451f0800000049cdac1389228f8400000024e2ce9bd849147c2000000127368c96244b2c40000000937a014f049147c200000012716ec76244b2c40000000936a85a3241286b43000000049e23eff89435a1800000024ef016ce12657b1000000049d5ea398932bd8800000024e6edfdd04a1ad0c00000012766ea8e250d686000000093babcab1275fb5000000049d5666b90932bd8800000024e6b0fbc4995ec400000012726a07624caf620000000938ad04f9212451f0800000049c57cd789228f8400000024e2dcc7c4896588000000126f60c7e2248a3e10000000937a396b12451f0800000049bd5a178912cb1000000024da9bf7c612451f0800000049bda15b8912cb1000000024daba87c4896588000000126b54b468248a3e100000009373040f12451f0800000049b5567fc244b2c40000000935a7d7f1225962000000049a948358912cb1000000024d298a6e4924,by decide +kernel⟩
def w4_9 := cut w4_7 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_9 : Block 4 w4_9 :=
  ⟨8,0x2262a442000000094a2aa3312efff080000004a40885d8262a4420000000949276a312efff080000004a38981f90965f5040000002513e133c4b2fa82000000128be99462551aa90000000943d5d8b04b2fa820000001289f7ffe2551aa90000000942e258b24131522100000004a40efc58977ff8400000025183ad9c131522100000004a3873138977ff84000000251410dcc84b2fa820000001287f24a62597d410000000942f3beb84b2fa820000001287f9c4e2551aa90000000941e877b04b2fa820000001285ef0ce2551aa90000000940e84ab2484a1ad0c0000001285a7556250d6860000000940c2637449147c2000000127d312be09435a1800000025036529c4a1ad0c000000127f9b836250d686000000093ed2c5f912451f0800000049e59acb909435a180000002506d0bec4995ec4000000127f1f92609435a180000002503181bc4995ec4000000127d4e09e4248a3e1000000093c81b8312451f0800000049eb44ef8912cb1000000024ecfa9cc12451f0800000049e42a5f8912cb1000000024e98353c904a1ad0c000000127fa2dee24caf62000000093db7c3b04a1ad0c000000127dacfbe24caf62000000093cc21a3212451f0800000049dcbe7f89228f8400000024ea9dc6e12451f0800000049dcdb6f8912cb1000000024e5f19fc12451f0800000049d558cd8912cb1000000024e245d8c924,by decide +kernel⟩
theorem r4_7 : Covered 4 w4_7 := .branch w4_7 2 r4_8.cover r4_9.cover
def w4_10 := cut w4_6 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_10 : Block 4 w4_10 :=
  ⟨11,0x2262a442000000094afc88f131522100000004a57c0c18965f5040000002523603ec84c548840000001296541ae262a442000000094a26eab131522100000004a491d3bc8965f504000000251c105fc131522100000004a483475898a9108000000252068adc4c5488400000012902320e25dffe100000009470a8ab244b2fa820000001289e9f06489435a180000002511eb8ec4a1ad0c00000012854f3a6250d6860000000940ac45f904c548840000001291647762597d4100000009469b7bb04c54884000000128caa1562597d410000000944476232131522100000004a3657cb898a9108000000251be594c4bbffc2000000128be9b0e098a910800000025176d05c4bbffc20000001289b24f648965f5040000002512e700c4b2fa8200000012859abe68262a4420000000945a4557131522100000004a2bc0478977ff840000002511df8ec84c54884000000128b60a86262a4420000000944b738344bbffc200000012876f176098a91080000002512100bc4c54884000000128846066262a44200000009438d5bf912efff080000004a1480b3922597d4100000009427002712cbea080000004a0d84ab8965f5040000002502379ae491286b4300000004a12853789435a18000000250039f8e1286b4300000004a05bce389228f8400000024fa6024c1286b43000000049f40d4189228f8400000024f1ae15c92,by decide +kernel⟩
theorem r4_6 : Covered 4 w4_6 := .branch w4_6 1 r4_7 r4_10.cover
def w4_11 := cut w4_5 0 true
def w4_12 := cut w4_11 2 false
def w4_13 := cut w4_12 0 false
def w4_14 := cut w4_13 1 false
def w4_15 := cut w4_14 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_15 : Block 4 w4_15 :=
  ⟨11,0x113b579b80000004a6f7b9989d56c940000002535cb0bc13b579b80000004a6d0c0589d56c9400000025349471c84e813b2000000129950a3627409d9000000094c78f2b13a04ec80000004a615f23c8276af37000000094d5333313aad9280000004a66b8d38276af37000000094d048b313aad9280000004a6445f1909d027640000002530322ac4e813b20000001298b5b9e272bb47000000094bde7a704e813b2000000129819986272bb47000000094b90b5b2484e2dec800000012975d9ee26edf80000000094b3113b04e2dec800000012962870e26edf80000000094a971472138b7b200000004a5990b989bb7e000000002528ded2c138b7b200000004a572a2d89c5bd90000000252a6063e1376fc000000004a50da9389bb7e0000000025267ba2d2413b579b80000004a65ac4789d56c940000002530e81cc13b579b80000004a63316589d56c94000000252fabd8c84e813b200000012977c3e627409d9000000094b6f59784e813b200000012977cc1e272bb47000000094b4295f04e813b20000001296df366272bb47000000094af41bb2413b579b80000004a61f2e589dabcdc00000025314f7ac4ec09a800000012982cece42755b25000000094bd8f4b13aad9280000004a5cdc59a09dabcdc0000002530af3dc4ec09a80000001297dcf3e09dabcdc00000025300ea7c4ec09a800000012978cce642755b25000000094b890ab13aad9280000004a5b9da189d56c94000000252e246dc4e9644e0000001296978d64909d02764000000252d75cbc4e813b200000012964072e89d02764000000252c374ec4e813b200000012961cb06272bb47000000094ad0bfb184e813b2000000129640f6e272bb47000000094aa547304e813b20000001295f193e27409d9000000094ad101f84e5768e0000001294ac31e4909c5bd90000000252bcc51c4e2dec80000001294f06be89bb7e000000002527eea1c138b7b200000004a52a88189c5bd900000002528a6b2c4e2dec80000001293b5937226edf8000000009495ed272138b7b200000004a56352d89c0989000000025292a44c138b7b200000004a53c3bb89c098900000002527f2bac84ddbf00000000129300ff626edf80000000094951f931376fc000000004a482577c82716f64000000094a29ee7138131200000004a4d738982716f640000000949db0b7138131200000004a4afecf909bb7e0000000025239108c4ddbf000000001292659f626d9b6d0000000948b709704ddbf000000001291c907e26d9b6d00000009486909724921362cf080000004a4cd6c9899db0f800000025227027c1362cf080000004a49ddd789b167840000002524875ec4d3bc7000000012914841642676c3e0000000947a6c1f11362cf080000004a4804cf89b16784000000252193bbe133b61f00000004a3b43a3826c59e1000000094888367134ef1c00000004a4058bb826c59e10000000947ed28b134ef1c00000004a3b85099099db0f80000002519d67cc61362cf080000004a49e5e189a778e0000000252104b6c1362cf080000004a45291b89a778e0000000251eab24c84ced87c000000128e8810e2676c3e0000000946aed8b84ced87c000000128e8a0fe26503ad0000000946484af04ced87c000000128d5fb3626503ad0000000945b453b241362cf080000004a4060db89a778e0000000251c4bd1c1362cf080000004a3df87389b16784000000251fb5a7c4d635a4000000128ee34ce4269de380000000946f57cf134ef1c00000004a36340389a778e00000002519e6c5e484ced87c000000128c306de2676c3e0000000945fb367133b61f00000004a2fe9f589940eb400000025160096c6133b61f00000004a30c9c989940eb400000025147ba4c133b61f00000004a2c094989940eb400000025122035c924,by decide +kernel⟩
def w4_16 := cut w4_14 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_16 : Block 4 w4_16 :=
  ⟨8,0x89dabcdc000000253e211fc4e813b2000000129d1489609dabcdc000000253bc69ac4e813b2000000129be9b0642716f64000000094cf6717138b7b200000004a6c5d3589bb7e00000000253231bac138b7b200000004a67bb8589bb7e00000000252fe5c0c904ed5e6e000000129cb325627409d9000000094d5df7f04ed5e6e000000129c19fce276af37000000094dc00eb84e813b2000000129a8557e27409d9000000094cc5a5f484e2dec80000001298c188e2716f64000000094bc9a4784e2dec80000001298c38a626edf80000000094b64fab04e2dec80000001297954ce26edf80000000094acf10f2484d8b3c20000001295e3d8e26c59e1000000094af9d83133b61f00000004a4fbd77889b16784000000252b2c30c4ced87c000000129393c5609b1678400000025299a63c4d8b3c20000001293a3c77099db0f80000002523488ac61362cf080000004a54616189b16784000000252beb55c4d3bc700000001293f741642676c3e0000000948fad5b133b61f00000004a444bc7899db0f8000000251fed97e41362cf080000004a533cbb89a778e00000002525a66ec1362cf080000004a4e971d89a778e00000002523587cc84ced87c000000128faf8862676c3e00000009476bd67133b61f00000004a3ec61189940eb4000000251b6b32c924,by decide +kernel⟩
theorem r4_14 : Covered 4 w4_14 := .branch w4_14 2 r4_15.cover r4_16.cover
def w4_17 := cut w4_13 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_17 : Block 4 w4_17 :=
  ⟨14,0x113b579b80000004a8702e589c5bd90000000253f76d7c13b579b80000004a7d4f4589c5bd90000000253aa63dc84ed5e6e000000129fd3a66276af37000000094f8747f13b579b80000004a77852bc89c5bd900000002537c359c13b579b80000004a75ae6b89dabcdc000000253b5b9bc4e813b2000000129cb120609dabcdc0000002538f327c4e813b2000000129b7e156489c5bd9000000025330664c91362cf080000004a65099989b16784000000252fa622c4d8b3c200000012957dfcf209dabcdc0000002539b71ac4e2dec8000000129adf6b609dabcdc0000002538628cc4ed5e6e000000129a580fe89c5bd900000002530c0e6c84ed5e6e000000129c334c6276af37000000094d7c14384ed5e6e000000129c3972e276af37000000094da13f344e813b2000000129a482de09dabcdc0000002535fcaec4ed5e6e000000129aa5e36276af37000000094d04497913a04ec80000004a643dbb922716f64000000094c7f807138b7b200000004a5c64f1a09dabcdc0000002535675ac4e813b20000001299ba33e09dabcdc0000002532e38bc4e813b20000001298797264276af37000000094ce035b13b579b80000004a67995d89d56c940000002532d51bc13b579b80000004a651d4d89d56c94000000253197aac913a04ec80000004a5f4f718276af37000000094c9033f13b579b80000004a61fec9c276af37000000094c53ce313aad9280000004a60b1a38276af37000000094c40a0f13b579b80000004a615df789dabcdc00000025300e65e44eab64a00000012978c496489d02764000000252f1042c4e813b20000001296957a6922716f64000000094b42703138b7b200000004a577ff789c5bd90000000252b3ab5c4ddbf000000001294a3ed649226c59e1000000094a30e1b1362cf080000004a54776b899db0f800000025263aabc1362cf080000004a4ab4ad899db0f80000002521627fc92,by decide +kernel⟩
theorem r4_13 : Covered 4 w4_13 := .branch w4_13 1 r4_14 r4_17.cover
def w4_18 := cut w4_12 0 true
def w4_19 := cut w4_18 2 false
def w4_20 := cut w4_19 0 false
def w4_21 := cut w4_20 1 false
def w4_22 := cut w4_21 2 false
def w4_23 := cut w4_22 0 false
def w4_24 := cut w4_23 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_24 : Block 4 w4_24 :=
  ⟨11,0x227ac84c000000094ea222713d5e3a80000004a74657189eaf1d40000002539927ae13d5e3a80000004a7465f589e8371800000025393cbec13d5e3a80000004a73257989e8371800000025389ccbc904f59098000000129ca335e27abc75000000094e3c78b13d5e3a80000004a71978789e83718000000253850f0c84f578ea000000129c7912627a0dc6000000094dff1f704f578ea000000129c2899e27a0dc6000000094dd6f5f2484f2bfa4000000129bd33962780617000000094dabdc704f2bfa4000000129bad66e2795fd2000000094dc19c313cafe900000004a6ccc29c89e0185c00000025356fa8c84f2bfa4000000129ba7ec62795fd2000000094de9ad713c594c80000004a6d60f5909e0185c0000002535b9d9c4f00c2e000000129a61cc682795fd2000000094dc1acb13c594c80000004a6c218782795fd2000000094d9995b13c594c80000004a6ae165909e0185c00000025347aa6c4f00c2e000000129a123be2780617000000094d1eba713bad2600000004a6709f7924827ac84c000000094e2935b13d642600000004a7005d1c27abc75000000094e0a94f13d06e300000004a6f5f4b827abc75000000094e00a9713d5e3a80000004a6f1115a27a0dc6000000094dc380b213d5e3a80000004a70013389eaf1d40000002537afe8e13d06e300000004a6d75ad827abc75000000094df662b13d328300000004a6ebe43827abc75000000094de226f13d328300000004a6e1c8b909e83718000000253693d5c4f41b8c000000129b351ae27a0dc6000000094d865fb92413d642600000004a70a9ad89eb2130000000253760a1c13d642600000004a6f63db89eb2130000000253737ebc4f59098000000129b5f016909eaf1d40000002537605ec4f578ea000000129b9bc2627abc75000000094db99a7913d06e300000004a6cd80d827abc75000000094daf6ff13d5e3a80000004a6da49f89e9941800000025369536c13d5e3a80000004a6d01fd89e99418000000253643efc913d06e300000004a6b9363909eaf1d400000025373795c4f4ca0c000000129b5ea8e09eaf1d40000002536e679c4f4ca0c000000129b3624e427a0dc6000000094d7c7fb13d06e300000004a6c860b89e6dad40000002535c8afc13d06e300000004a6be41f89e6dad4000000253577ccc904f578ea000000129b4aa3e27a6506000000094d86ca704f578ea000000129b3653627abc75000000094d90fff84f4ca0c000000129ae4fa6427a0dc6000000094d683c713d06e300000004a6a9f9dc27a0dc6000000094d6840713cdb5a80000004a6a4da3827a0dc6000000094d53f7f13cdb5a80000004a69ab83924909e57f4800000025361873c4f2bfa4000000129ae2af62795fd2000000094d67bf313c594c80000004a6a48a1922780617000000094d0b9e304f2bfa4000000129abb6062795fd2000000094d352d784f2bfa4000000129a7eb7e278b299000000094d20ba304f2bfa4000000129a6abf62795fd2000000094d16e2b44f165320000001299f0946489e0185c0000002532ebe5c84f2bfa4000000129ae2d0e278b299000000094d3411f04f2bfa4000000129a92496278b299000000094d0be0f213c030b80000004a67b50d89e0185c00000025333a0de13c030b80000004a67b59189dd69300000002532e526c13c030b80000004a66749f89dd6930000000253244f7c904f2bfa4000000129a69f4e2795fd2000000094d20caf84f165320000001299c733609e57f4800000025343255c4f2bfa4000000129a2dcd6279091e000000094cf85ab213c594c80000004a66ce4389e2ca6400000025333db6c4f16532000000129976787242780617000000094ca64eb13c030b80000004a64e52989dd69300000002531f80fc84f00c2e00000012994cbee2775a4c000000094c691c304f00c2e0000001298fc28e2775a4c000000094c40e3f2492,by decide +kernel⟩
def w4_25 := cut w4_23 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_25 : Block 4 w4_25 :=
  ⟨9,0x44f59098000000129d9620e2795fd2000000094e4f42f04f59098000000129d43bfe27ac84c000000094e8ecf313d5e3a80000004a728ac1909e57f48000000253898a4c4f2bfa4000000129babd77089eb21300000002539e792c4f59098000000129c50c0f09e57f480000002536b495c13d642600000004a71ee4989eaf1d40000002538f50dc4f578ea000000129c51e5e27abc75000000094e00777904f59098000000129c5253e27ac84c000000094dec6ab44f578ea000000129bd7c8e27abc75000000094dd7e5b13d5e3a80000004a6e6ecb89e837180000002536bcf6c9213cafe900000004a6e17d989e0185c00000025361552c13cafe900000004a6b8f3389e0185c0000002534d193c86,by decide +kernel⟩
theorem r4_23 : Covered 4 w4_23 := .branch w4_23 1 r4_24.cover r4_25.cover
def w4_26 := cut w4_22 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_26 : Block 4 w4_26 :=
  ⟨5,0x113d642600000004a7e058789eb2130000000253b306ec13d642600000004a78e6d189eb2130000000253a8bc9c4f59098000000129cf5e1627ac84c000000094e296d392,by decide +kernel⟩
theorem r4_22 : Covered 4 w4_22 := .branch w4_22 0 r4_23 r4_26.cover
def w4_27 := cut w4_21 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_27 : Block 4 w4_27 :=
  ⟨10,0x227ac84c00000009500d4bb13d642600000004a7b6b35c27ac84c000000094f8f4e313d642600000004a7c8af189e57f48000000253c5320c44f59098000000129ed8b9e2795fd2000000094eeffbb04f59098000000129e83c6627ac84c000000094ef20e784f2bfa4000000129cec1b6309eb2130000000253d9293c4f59098000000129f2340627abc75000000094f15cfb213cafe900000004a77411589e57f48000000253a6662e13cafe900000004a77432189e0185c0000002539aff9c13cafe900000004a74ced389e0185c00000025387700c904f59098000000129e844ae27abc75000000094f0456b13d5e3a80000004a77721989eaf1d4000000253b1a7fe413d642600000004a77928589eaf1d4000000253ad29ec4f578ea000000129d3dcce27abc75000000094eb4b8313d06e300000004a73b8b39242795fd2000000094e88bf313c030b80000004a72559f82795fd2000000094e395af13c030b80000004a6fdbab909e57f4800000025392bd7c4f00c2e000000129b9e4e609e57f4800000025388d87c4f2bfa4000000129bf76ef09e0185c000000253600cfc924,by decide +kernel⟩
theorem r4_21 : Covered 4 w4_21 := .branch w4_21 2 r4_22 r4_27.cover
def w4_28 := cut w4_20 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_28 : Block 4 w4_28 :=
  ⟨7,0x44f5909800000012a0b387627ac84c0000000950621a713d642600000004a80494f89eb2130000000253da4fde113d642600000004a805bf189eb2130000000253c4d7fc13d642600000004a78de6789eb2130000000253cffbcc4f59098000000129d8fdde89eb2130000000253a728ec4f59098000000129d41b062795fd2000000094e253af186,by decide +kernel⟩
theorem r4_20 : Covered 4 w4_20 := .branch w4_20 1 r4_21 r4_28.cover
def w4_29 := cut w4_19 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_29 : Block 4 w4_29 :=
  ⟨3,0x89eb213000000025456149c4f5909800000012a3e793627ac84c00000009500fb8b2,by decide +kernel⟩
theorem r4_19 : Covered 4 w4_19 := .branch w4_19 0 r4_20 r4_29.cover
def w4_30 := cut w4_18 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_30 : Block 4 w4_30 :=
  ⟨11,0x113d642600000004a94daf789eb2130000000254781c4c4f5909800000012a33529e27ac84c0000000951a2d5b13d642600000004a853d658c27ac84c0000000951e482b13d642600000004a8c0c0589eb21300000002543a1e0e13d642600000004a8c141589e57f48000000254216c7c13d642600000004a874bdb89e57f480000002541adf9c4f2bfa4000000129fdbba69209eb21300000002542af23c4f5909800000012a1936e627ac84c00000009504dffb44f5909800000012a05a70627ac84c00000009502f45313cafe900000004a7d90cd8c27ac84c00000009504f04713cafe900000004a7e8cfb89e57f48000000253e859fc4f2bfa4000000129ea92df209eb2130000000254004fec4f59098000000129f663ff09e57f48000000253cd948c4f2bfa4000000129f08cf62780617000000094f076a304f2bfa4000000129e6d26e2780617000000094eb9e1f24924,by decide +kernel⟩
theorem r4_18 : Covered 4 w4_18 := .branch w4_18 2 r4_19 r4_30.cover
theorem r4_12 : Covered 4 w4_12 := .branch w4_12 0 r4_13 r4_18
def w4_31 := cut w4_11 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_31 : Block 4 w4_31 :=
  ⟨10,0x89eb2130000000255dbadbc4f5909800000012aad038e27ac84c00000009568d75713d642600000004aa41b35827ac84c00000009556c0df13d642600000004aa3468389eb2130000000254d9baad2413d642600000004aa8846389eb2130000000255102ebc4f5909800000012a626f7f09eb2130000000255112dbc4f5909800000012a687cae27ac84c0000000952d66d313d642600000004a92239bc827ac84c00000009531782713d642600000004a90c8b989eb2130000000254ac0e3c4f2bfa400000012a361fee09eb21300000002548685fc4f2bfa400000012a23826e4924276af3700000009535742b13b579b80000004a9be3a789c5bd900000002549cbd8c13b579b80000004a93137f89c5bd9000000025456d98c91362cf080000004a7a2dc78276af37000000095234a1713b579b80000004a8860b9c276af370000000951426a3138b7b200000004a81ee778276af3700000009511814713b579b80000004a80e3afa2716f64000000094f1a43b244d8b3c2000000129df512626c59e1000000094d0e377484ed5e6e00000012a4ed9be2716f64000000095067a6304ed5e6e00000012a3d799e276af3700000009515f48384e2dec8000000129eaa446426c59e1000000094e5222b1362cf080000004a6a250bc26c59e1000000094e55ea7133b61f00000004a620cb3826c59e1000000094d4873b133b61f00000004a59c9c39209dabcdc00000025434505c4ed5e6e00000012a286cc627409d9000000095041bbb2138b7b200000004a79f3c589c5bd90000000253b265fc4e2dec8000000129c79167209dabcdc0000002542c4a7c4e813b2000000129f6170e09dabcdc000000254075d1c4e813b2000000129e3c75642716f64000000094e1d68b138b7b200000004a6d6ff589c5bd9000000025387995c4ddbf00000000129a3be8e4909b167840000002534c12bc4d8b3c200000012986202689b1678400000025305055c4d8b3c2000000129837d762676c3e000000094b1754b184d8b3c2000000129869bb62676c3e000000094a2aaef04d8b3c20000001297519a626c59e1000000094b1b3bf84ced87c00000012942ff562676c3e0000000949160cf4924,by decide +kernel⟩
theorem r4_11 : Covered 4 w4_11 := .branch w4_11 2 r4_12 r4_31.cover
theorem r4_5 : Covered 4 w4_5 := .branch w4_5 0 r4_6 r4_11
def w4_32 := cut w4_4 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_32 : Block 4 w4_32 :=
  ⟨10,0x113d642600000004adce86189eb21300000002577e601c4f5909800000012b36b07e4276af37000000095968c3b1362cf080000004ab954898276af3700000009578bbbb1362cf080000004aaabfe3909dabcdc00000025605f55c4ed5e6e00000012ae7170f09b167840000002553fab6c4d8b3c200000012a59167e8276af3700000009588123f138b7b200000004ab2972b8276af3700000009578f60b138b7b200000004aab338f909b16784000000254cdc71c4d8b3c200000012a3db8be26c59e100000009510c1a792413d642600000004adf1e2f89eb213000000025672631c4f5909800000012af68786827ac84c0000000959b550713d642600000004abd27f189eb2130000000255aa88ac4f5909800000012ab33aa724276af370000000957a538b13b579b80000004aaca5eba26c59e100000009536b39304ed5e6e00000012ab15006276af3700000009548fb5313b579b80000004a9c2361c89b16784000000254593b5c84ed5e6e00000012ad2e3fe2716f6400000009547373704ed5e6e00000012ab30ece2716f64000000095379feb21362cf080000004a8aa92b89b1678400000025408f1bc4d8b3c200000012a2b19de2676c3e000000094f34e172413b579b80000004aa49bc389c5bd900000002549e89fc13b579b80000004a9c41cd89c5bd900000002545d00fc84d8b3c2000000129eb2e1e26c59e100000009505e2c3133b61f00000004a71fbf9826c59e1000000094f5d2eb133b61f00000004a6a1da59249098a910800000025434ccac4c5488400000012a1119462597d41000000094e3f15f04c54884000000129dae39e2597d41000000094c984b3244a1ad0c000000128ffb7f6098a9108000000253beaf1c4c54884000000129a1099f098a910800000025342a55c4b2fa820000001295acd16098a9108000000252c8f83c4b2fa820000001291f43de489435a18000000252214bbc4a1ad0c000000128912d669098a910800000025393310c4b2fa8200000012938954e098a91080000002532991bc4b2fa820000001294d70be2597d41000000094834beb484a1ad0c000000128ef147e248a3e1000000094522ed704a1ad0c000000128be8366248a3e10000000943a9c0b21286b4300000004a29811189228f8400000025023b84c1286b4300000004a1dba1189228f840000002505c26bc49147c2000000127e5b1be92098a9108000000252f2352c4c548840000001295c96670965f5040000002522d36ac4b2fa82000000128ec4cbe2597d410000000946893f7904c5488400000012983c34e25dffe10000000949f9f8704c5488400000012964f1ee25dffe1000000094908b97212cbea080000004a371c6f8965f5040000002516a586c4b2fa82000000128dce5962551aa90000000944c2e2b2484a1ad0c0000001288a77b6248a3e10000000942147c304a1ad0c00000012853089e248a3e1000000094063dbf21286b4300000004a11125b89228f8400000024ff9c09c49147c2000000127b5f3368250d68600000009414d82b1286b4300000004a038fd3c248a3e1000000093e41ce712451f0800000049e7310389228f8400000024f0571fe4924,by decide +kernel⟩
theorem r4_4 : Covered 4 w4_4 := .branch w4_4 2 r4_5 r4_32.cover
def w4_33 := cut w4_3 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_33 : Block 4 w4_33 :=
  ⟨9,0x113d642600000004b2f39a989dabcdc0000002586ebdac4ed5e6e00000012c1a848f09dabcdc00000025871b3ec4d8b3c200000012b92cd7609dabcdc00000025838110c4d8b3c200000012b7941064827ac84c000000096388eaf13b579b80000004afe682989dabcdc000000257a99e3e13b579b80000004afecb6189b16784000000256b72b7c13b579b80000004af5993f89b1678400000025673d14c92131522100000004adcd373898a9108000000255a61b5d1286b4300000004a8a01f18262a44200000009599d6ef131522100000004aa6857da250d686000000094fabb672131522100000004abaad458965f50400000025481032c131522100000004ab520c58965f5040000002545b815c84a1ad0c000000129838376250d686000000094ca110312451f080000004a39610f8250d686000000094c2751f12451f080000004a367bc792098a910800000025574376c4b2fa8200000012a16b286098a9108000000255373a5c4b2fa82000000129fb76c64250d686000000094abf7e31286b4300000004a5c52fd89228f8400000025193b16c1286b4300000004a565a0f89228f840000002516ac72c92413d642600000004b05944f89dabcdc00000025758556c4ed5e6e00000012bcbac2e26c59e1000000095bfe6a7213b579b80000004aeb727189b1678400000025628ab5c13b579b80000004ae05d6789b16784000000255d5ef1c904f5909800000012be387c627ac84c000000095d6a2e384ed5e6e00000012b9a490e26c59e1000000095a7e7d304ed5e6e00000012b65659e26c59e10000000958e24cb213b579b80000004ad4605589b167840000002557bcffc13b579b80000004ace0ca989dabcdc0000002563c099e1362cf080000004aa34fed924262a4420000000957239b7131522100000004a9de511898a9108000000254a2685e44a1ad0c000000129b2a53e098a91080000002550ce08c4c5488400000012a27104e262a44200000009521ee9312cbea080000004a7e509192250d686000000094b03abb2131522100000004a9e49258965f504000000253b8572c131522100000004a94b3698965f50400000025371dbbc84a1ad0c0000001293bdd1e250d6860000000948de14784a1ad0c0000001293d5e96248a3e10000000944e585b04a1ad0c0000001291d4d1e248a3e10000000943fefc324131522100000004a8a2cc58965f50400000025323b2bc131522100000004a7ebb9f8965f504000000252ce115c84a1ad0c000000128f7bcde250d68600000009467f3df84a1ad0c000000128f950ae248a3e10000000942f870704a1ad0c000000128d184de248a3e10000000941d2c8b2492,by decide +kernel⟩
theorem r4_3 : Covered 4 w4_3 := .branch w4_3 2 r4_4 r4_33.cover
def w4_34 := cut w4_2 2 true
def w4_35 := cut w4_34 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_35 : Block 4 w4_35 :=
  ⟨12,0x89eb213000000025a6e0f0c4ed5e6e00000012cd4814e26c59e100000009638557704ed5e6e00000012cdfc1b626c59e10000000963efe23213b579b80000004b35337d89c5bd90000000258e3b40c13b579b80000004b1e4cadc26c59e100000009606eea31362cf080000004b038a07899db0f800000025753692c1362cf080000004aeccda5c8276af370000000963f99cb13b579b80000004b20f893c26c59e10000000960eaa631362cf080000004aeed5d5a4827ac84c0000000969ec8c313b579b80000004b3972ad89b167840000002590c097c13b579b80000004b21b937c276af3700000009643a2271362cf080000004af1e3278276af37000000096441a8f1362cf080000004af3a06f924262a442000000095d28a1b131522100000004ad10c8f8965f504000000255baaf0c131522100000004ad6016b8965f504000000255e6c2ec91286b4300000004a82e7358262a442000000095e15527131522100000004ac0f5a5898a91080000002561dcdce44a1ad0c00000012a3af14e4262a442000000095a23dab12efff080000004ab79e178262a442000000095751b9384b2fa8200000012a7760062597d410000000953bd3a312a8d5480000004a8400eb82597d410000000950f0a1b904c5488400000012af48a862597d4100000009547db8712cbea080000004a8aab99a4250d686000000094d3a18f12451f080000004a4f47b38250d686000000094e2244312451f080000004a572193909435a180000002534f113c4995ec40000001293e312609435a180000002536d94cc4995ec40000001294eaa164248a3e100000009469da2b12451f080000004a34fdff8912cb10000000250d1af4c12451f080000004a396b8d8912cb10000000250f7a32c904a1ad0c0000001295da0e6250d686000000094b58e5b849147c2000000128f59666248a3e10000000947aee0b122596200000004a234f2b8248a3e10000000944e903f924131522100000004ac141fb8965f5040000002547f346c131522100000004ac408218965f5040000002549df3cc84a1ad0c000000129db78b6248a3e1000000094bb00bb04a1ad0c00000012989c63709435a18000000252ee48ac49147c200000012911740e248a3e100000009455c22712451f080000004a2e1bcfc8250d686000000094c578b312451f080000004a30fa05924827ac84c00000009692086b13b579b80000004b2002ff89dabcdc000000258e9131e13b579b80000004b20592b89b167840000002579aaa3c13b579b80000004b1d7aad89b167840000002578b052c904f5909800000012cf8d9ae276af3700000009632404313b579b80000004b140495c276af3700000009632f51f1362cf080000004aee43b18276af3700000009628c25b1362cf080000004aea0729924262a442000000095e00d0b131522100000004ac45cd3a250d6860000000952a08e704c5488400000012ba26f76262a4420000000957d970744a1ad0c00000012a4960de4262a4420000000958b00cb12cbea080000004a963f538262a44200000009589630f12cbea080000004a976867909435a18000000253300e9c4a1ad0c000000129a0f47f09435a180000002533275ac49147c2000000128d69de609435a180000002534460dc49147c2000000128e3d86648262a44200000009584fc4f12cbea080000004a9625698262a4420000000957e48ff12cbea080000004a93b509909435a180000002533af68c4a1ad0c000000129a4d1de248a3e100000009475e3a704a1ad0c0000001299ed0b6248a3e10000000947639e72492,by decide +kernel⟩
def w4_36 := cut w4_34 2 true
def w4_37 := cut w4_36 2 false
def w4_38 := cut w4_37 0 false
def w4_39 := cut w4_38 1 false
def w4_40 := cut w4_39 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_40 : Block 4 w4_40 :=
  ⟨8,0x898a9108000000256170a2c4bbffc200000012ad6312625dffe100000009550636f4131522100000004ac6ff278977ff8400000025564ebec84b2fa8200000012a6a79f62597d410000000951a702f44b2fa8200000012a7cc4ce2597d4100000009523e607612cbea080000004a8d48e189546aa4000000253912b3c12cbea080000004a92041189546aa4000000253b98ccc904c5488400000012b2af39e25dffe1000000095614f4304c5488400000012b3870f625dffe100000009568a3db212cbea080000004aa361818965f504000000254b2561d12cbea080000004a9a412bc2597d410000000952cb82312a8d5480000004a7bd8fd82597d4100000009534a57712a8d5480000004a801d7d924250d686000000094e3c62f1286b4300000004a6479198932bd88a847bec52b5abac1286b4300000004a5c140fc89228f84000000251d740ec1286b4300000004a7b949f89435a1800000025308617c4a1ad0c000000129967f2f2248a3e10000000948bc8af21286b4314ee6334a56c5cf8932bd88a69ae5851d944ac1286b4300000004a5c24a98932bd88a6e7df85206deac849147c252e0a0828b47976248a3e1293a0ed943e787b449147c2530861828cbefa6248a3e1294e949144a8ae7612451f09481b7aca1f4c1f8912cb10a331c6c501975fc12451f0948c4dbca2555958912cb10a38915c504c828c904a1ad0c00000012984742e24caf620000000948c4dbb04a1ad0c00000012996c3a624caf62000000094961767212451f080000004a2ae49b89228f8400000025180de7e12451f094961768a2af4ff8912cb10a3d9f3a507c2f7c12451f080000004a302c758912cb10a42480650a88e1c924,by decide +kernel⟩
def w4_41 := cut w4_39 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_41 : Block 4 w4_41 :=
  ⟨9,0x898a9108accf8a655e340bc4c09b785630cc12aba100e098a9108acf9acc55f9c53c4c09b7856462ef2ac5a5e6425dffe12b07ac91541188f12efff09562d2f4aa0904b896ee9d4aaa7b185494664c12efff095686990a959cb3c8262a4422b488de1583de8f13026de1596b144ab434c78262a4420000000956dcc6384bbffc256385c12a999bfe25dffe12adb98c9531240b12efff09572fbe8a9b6d01c90965f504ab4244c5422ac1c4b2fa8255333802a11d5262551aa92a6207114ec8b7f112cbea09572da6ca8a85118965f504aabd94054552adc4aa355254f0eb329f283ee30965f504a959cb453b2ac1c4b2fa8254c490329e6432f09546aa4a8aa55c5340eb7c4aa355253cc866296772262551aa929f2c4094ba883f904b2fa8254db68129f2c4062597d412a78b7a94ff6ce384aa3552548359829ba92c62551aa929fed9c94c1205712a8d54950542b4a63c0f5c92098a9108000000255cbef9c4c5488400000012aeff1370977ff840000002555ec9fc4bbffc255dfe272a78b7a625dffe100000009541a9fb904c5488400000012af985ee262a442000000095815b7384bbffc200000012ac3942625dffe100000009546c4fb484b2fa8200000012a41298e2597d412ac39429520d65f12a8d549546a370a82911188965f504000000254ad3c3c4b2fa8200000012a57235e2551aa900000009510302f184b2fa82551b13f2a0a85662551aa92a5723614e97fbb12a8d5495105144a66d6c1a0965f50400000025441450c4aa355254d602929b2c9de4909435a18a9debda52ccf29c4a1ad0c53e507e292e0bee24caf6229ba136947a217704a1ad0c541488929498d6e24caf6229d27e094883c6f2449147c2541075c28f258a6248a3e1299a59f943fc3bf41286b4300000004a66967d89435a18a88181852c6ad9c4995ec453d281b292af2b609435a18a8d381852f6e1ec4995ec453fcc822943b976489228f84a8cb1a45251efec49147c2538f18c28b90a26909435a18a5d442051e9006c4a1ad0c53048162902d3c70932bd88a52635c517520fc4995ec45205a79288078d624caf622910b731447c2e7904a1ad0c5336b612910b72e24caf62296356d146bbf3b12657b114959904a27881fa4248a3e1291078e1422c1ff12451f0946bbf3ca117eed8912cb10a2778c85016319c449147c25255e572863e4de248a3e128f2ac494322f531225962145ce2aca0a8e2d8c248a3e1289e2081405aa17122596214322f549f411638912cb10a0a9d484f2a13dd049147c25174078282a751e244b2c42880f8f13f8132312259621423e4889ed6b4fa48250d68629b2c9e1495990312657b114bdb87ca3cab118932bd88a50fe765174077d04a1ad0c53912b42943f9d624caf622991e46946a1603212451f094a1dcbca201f4589228f84a4308c65101f1dc489658851a7d9328478b9e2248a3e1295ad5d944dab1b12451f09491f5e0a18c6cfb09228f84a350b02508f921c48965885137a85280e3586244b2c4286359b93ea3d43412451f09476512ca18d66d8912cb10a2d3e5c4fe2f7bc924,by decide +kernel⟩
theorem r4_39 : Covered 4 w4_39 := .branch w4_39 2 r4_40.cover r4_41.cover
def w4_42 := cut w4_38 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_42 : Block 4 w4_42 :=
  ⟨9,0x44c5488400000012b9489762597d41000000095926aab04c5488400000012bbb4d5e2597d41000000095a706a32131522100000004ac9fae9898a9108000000255e3202c4bbffc256e88cd2ab9cf1e098a91080000002560f591c4bbffc200000012ad0912e48965f5040000002556f8f0c4b2fa8200000012a49330e8262a442000000095a89e03131522100000004ac70b818977ff84000000255cb69ac131522100000004acbc70d8977ff84000000255f283dc912cbea080000004ab8e73b8965f504000000254ef5ecd244a1ad0c00000012a4130be250d686000000094eb8efb12451f0956fb658a58e3ad8250d686000000095041d6f12451f080000004a65d5af92098a9108000000257b7d28c4b2fa8200000012b71046e098a9108000000257ed2a8c4b2fa8200000012b8df4ae4262a442000000095ba25d3131522100000004ad01fa18977ff8400000025616801c131522100000004ad4170f8977ff84000000256376d1c912cbea080000004aa7ed9b8262a442000000095c8aa33131522100000004ad7af158977ff8400000025655591c131522100000004ace0a37c8965f50400000025650e7ec4b2fa8200000012ac185e692250d6860000000954b989f1286b4300000004a8cb1a389228f8400000025388e0fc1286b4300000004a95c03789228f84000000253d63bfc92,by decide +kernel⟩
theorem r4_38 : Covered 4 w4_38 := .branch w4_38 1 r4_39 r4_42.cover
def w4_43 := cut w4_37 0 true
def w4_44 := cut w4_43 2 false
def w4_45 := cut w4_44 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_45 : Block 4 w4_45 :=
  ⟨10,0x2276af37000000096a368cb138b7b200000004b44d5b78276af37000000096a87c2f138b7b200000004b47820d909dabcdc00000025a28668c4ed5e6e00000012cfae7c627409d9000000096709e8304ed5e6e00000012d0092fe27409d90000000967385e7244e2dec800000012cada65e09dabcdc00000025a3dcf5c4ed5e6e00000012d05e3be27409d9000000096763fdf04ed5e6e00000012d0adabe27409d900000009678ccd3244e2dec800000012cb9771e489b1678400000025956c33c4d8b3c200000012c4574de26c59e10000000962931ff904ed5e6e00000012d2753ce276af37000000096979fc784ed5e6e00000012d28364e276af3700000009687bc5f13a04ec80000004b3d968f8276af370000000967d61279138b7b200000004b30f7498276af37000000096666f4791362cf080000004b30620789b16784000000258bbc66d213b579b80000004b3853cf89d027640000002595bddec13b579b80000004b39c78989d02764000000259680b1c84e2dec800000012c7a49362716f6400000009640540784e2dec800000012c7a5b3626edf800000000962349d304e2dec800000012c80ba2e26edf80000000096269dcf2413b579b80000004b3b248f89dabcdc000000259de54ee13a04ec80000004b2e702f8276af3700000009678d61f13b579b80000004b3d05efc27409d90000000965f909b2138b7b200000004b21aab389c5bd9000000025918a46e138b7b200000004b21af4389bb7e00000000258a70dac138b7b200000004b23192589bb7e00000000258b2ec1c921362cf080000004b1192fd899db0f800000025823eeac1362cf080000004b04a173899db0f8000000257bc3f9c44d8b3c200000012c533e1e2676c3e0000000960fbd6f04d8b3c200000012c200b5e2676c3e000000095f61c4b184d8b3c200000012c129796269de38000000095ef334b04d8b3c200000012c198936269de38000000095f2d1472133b61f00000004aea7b9d899db0f8000000256eac6bc4ced87c00000012b7d360f209b16784000000258403acc4d3bc7000000012bec806609b167840000002584ca9ec4d3bc7000000012bf300e642676c3e000000095dc4eab133b61f00000004ae12a4d899db0f8000000257177b4e4904ed5e6e00000012cf66cfe276af370000000967c560b84e813b200000012cdd4bc627409d90000000966213e3413b579b80000004b3eb54b89d0276400000025991aa5c84e2dec800000012c919f162716f640000000964b491b84e2dec800000012c91b19626edf800000000962f850f04e2dec800000012c96a4d626edf800000000963221e32413b579b80000004b334a8d89c5bd90000000258d2479c84d8b3c200000012c5ec05e2676c3e00000009615c5eb04d8b3c200000012c2c1e662676c3e000000095fc6e1311362cf080000004b01043bc26c59e1000000096161857134ef1c00000004afe493d826c59e100000009618d8b3134ef1c00000004affbb539099db0f80000002578ba86c4ced87c00000012b9274462676c3e000000095cc66ef904d8b3c200000012c045ac62676c3e000000095cf659f249,by decide +kernel⟩
def w4_46 := cut w4_44 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_46 : Block 4 w4_46 :=
  ⟨12,0x227ac84c000000096efa00713d642600000004b79f2c7c27ac84c000000096d6186b13d642600000004b6b319789eb213000000025af3edac44f5909800000012db5426e27ac84c000000096daecff13d642600000004b60e4ed8c27ac84c000000096bd209313d642600000004b582e4189eb213000000025ac1bc2c4f2bfa400000012d476566227ac84c000000096b2eb8313d642600000004b597f1589e57f4800000025a994d2c613d642600000004b51ddf989e57f4800000025a5bf7fc4f2bfa400000012d2e009627806170000000968a3e6304f2bfa400000012d30be1e27806170000000968ba5ff2413d642600000004b532e4d89e57f4800000025a66c0dc4f2bfa400000012d33651627806170000000968d024b04f2bfa400000012d35f58e27806170000000968e534f24904f5909800000012d83df0627ac84c000000096b54de313d642600000004b5ab05589e57f4800000025aa31c6c44f5909800000012d6f07fe27ac84c000000096b796e713cafe900000004b55873f8c27ac84c000000096a8d07713d642600000004b54fcddc2795fd20000000969c357f13cafe900000004b4e1beb89e0185c00000025a3e645c13cafe900000004b4eb4df89e0185c00000025a434ecc904f5909800000012d562fd627ac84c000000096ac2b1b84f2bfa400000012d3d1c6e2795fd20000000969e909313c030b80000004b49019782795fd20000000969fac5713c030b80000004b4993c99249209eb213000000025bddf3bc4f5909800000012d8bcf9e27ac84c000000096c60dfb13d642600000004b5cc71989eb213000000025ab4a75d13d642600000004b578cbfc27ac84c000000096ad335313cafe900000004b505d5f89e57f4800000025a82f46c4f00c2e00000012d2881d609e57f4800000025a553d1e413d642600000004b4b2957c827ac84c0000000969838d792,by decide +kernel⟩
theorem r4_44 : Covered 4 w4_44 := .branch w4_44 0 r4_45.cover r4_46.cover
def w4_47 := cut w4_43 2 true
def w4_48 := cut w4_47 0 false
def w4_49 := cut w4_48 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_49 : Block 4 w4_49 :=
  ⟨9,0x2276af3700000009652d8fb13b579b80000004b2a87e1c27409d9000000096456cbf13a04ec80000004b1bfedfa09dabcdc0000002595ce94c4ed5e6e00000012cb2b16709d02764000000258f216dc84e2dec800000012c39fb162716f6400000009621ac7384e2dec800000012c3a0c0e26edf8000000009601f19b04e2dec800000012c4369fe26edf8000000009606c7ef2413b579b80000004b2db57989d0276400000025903726c13b579b80000004b2fb5a589d02764000000259140b6c84e2dec800000012c4c53ce2716f640000000962a765784e2dec800000012c4c650626edf800000000960b6c7304e2dec800000012c54fe0626edf800000000960fdf8f2484d8b3c200000012c039f8e2676c3e000000095e6747b04d8b3c200000012bcd6f4e26c59e1000000095ebb5b384ced87c00000012b969f76226c59e10000000960b4a1f133b61f00000004af81ea7826c59e1000000095f0817f133b61f00000004aeab48b8c26c59e1000000095e6c00b134ef1c00000004ae5b88b826c59e1000000095ebbe23134ef1c00000004ae84bab9099db0f8000000256bff05c4ced87c57425d62b6008be26503ad2b85edb9594798b04ced87c00000012b6aa65626503ad00000009599f14b241362cf080000004af844ff89a778e0000000257562bcc1362cf080000004afa920d89a778e00000002576931ac84ced87c00000012b74cd062676c3e000000095ba6eef13281d680000004acf9acb82676c3e000000095bf582313281d680000004ad223779248276af37000000096633bcb13a04ec80000004b247c738276af3700000009666dcdf13a04ec80000004b265f93909c5bd90000000258ba48cc4e2dec800000012c64fbdf09c5bd90000000258ba6bcc4ddbf0000000012c28437609c5bd90000000258ca1afc4ddbf0000000012c3066d648276af370000000966a4eeb13a04ec80000004b282b098276af370000000966d925f13a04ec80000004b29df05909c5bd90000000258d8e7ec4e2dec800000012c738d7709c5bd90000000258d90b5c4ddbf0000000012c382a1609c5bd90000000258e73e9c4ddbf0000000012c3f8e164909b167840000002584ffb9c4ced87c00000012bf27e1e09b16784000000257e6110c4ced87c00000012bbd739e226c59e10000000961bf1b3133b61f00000004b00beab826c59e100000009601c38f133b61f00000004af3a2c78c26c59e1000000095f98ce3134ef1c00000004aef6e17826c59e1000000095fdc4cf134ef1c00000004af19d599099db0f8000000257101adc4ced87c00000012b881e7e26503ad000000095a925cb04ced87c00000012b5ba547209b1678400000025807313c4d3bc7000000012bced0de09b16784000000258168f4c4d3bc7000000012bd6cba642676c3e000000095cce067133b61f00000004ad926f5899db0f8000000256da607e492,by decide +kernel⟩
def w4_50 := cut w4_48 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_50 : Block 4 w4_50 :=
  ⟨9,0x113b579b80000004b43f66589c5bd90000000259b4350c13b579b80000004b47f2fd89c5bd90000000259d5442c84ed5e6e00000012cdaeac6276af370000000966039df13a04ec80000004b29682f8276af3700000009664880713a04ec80000004b2b98d3922716f6400000009637db7b04ed5e6e00000012ceb755e276af3700000009668a5a313a04ec80000004b2db11b8276af370000000966c932713a04ec80000004b2fb141922716f6400000009640b9d7244d8b3c200000012c6d92ae26c59e1000000096016a571362cf080000004b057193c8276af370000000969720db138b7b200000004b3e6a8d8276af370000000969da0bb138b7b200000004b41ce69909dabcdc000000259f5010c4ed5e6e00000012ce0a1fe27409d90000000966332ef04ed5e6e00000012ce7bf2627409d900000009666d3f3244e2dec800000012c91ab3e09dabcdc00000025a1025fc4ed5e6e00000012cee7e9e27409d90000000966a45ef04ed5e6e00000012cf4e13e27409d90000000966d8953244e2dec800000012ca06496489b167840000002591eed7c4d8b3c200000012c272cd626c59e10000000961b87b392,by decide +kernel⟩
theorem r4_48 : Covered 4 w4_48 := .branch w4_48 1 r4_49.cover r4_50.cover
def w4_51 := cut w4_47 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_51 : Block 4 w4_51 :=
  ⟨12,0x44f5909800000012daf023e27ac84c000000096bce00b13d642600000004b5e935f89eb213000000025a8a7fdc44f5909800000012d8888ae27ac84c000000096c48c1313d642600000004b5527818c27ac84c000000096a2c31713d642600000004b4ab77989eb213000000025a5601dc4f2bfa400000012d106546227ac84c00000009699712713d642600000004b4cc16589e57f4800000025a311efc613d642600000004b441daf89e57f48000000259ebac1c4f2bfa400000012cf5da6627806170000000966d981b04f2bfa400000012cfa0e9627806170000000966fbbb72413d642600000004b46284389e57f48000000259fc4c5c4f2bfa400000012cfe2a8e278061700000009671d32f04f2bfa400000012d022e76278061700000009673de8f24904f5909800000012d54e54627ac84c0000000969d438313d642600000004b4eaaa589e57f4800000025a40b35c44f5909800000012d41ccf627ac84c000000096a0f86313cafe900000004b49f12f8c27ac84c0000000969035b313cafe900000004b41857b89e57f4800000025a0c34bc4f00c2e00000012cebbbce09e57f4800000025a13dccc4f00c2e00000012cefa28e4827ac84c00000009693eb4b13cafe900000004b43698d89e57f4800000025a1b554c4f00c2e00000012cf3716609e57f4800000025a229e8c4f00c2e00000012cf728864924827ac84c000000096e4fed713d642600000004b65768589eb213000000025b2cd72c4f5909800000012d628236227ac84c000000096d0dd5f13d642600000004b68938f89eb213000000025adde61c613d642600000004b58b29f89eb213000000025a9169dc4f5909800000012d48d8f62795fd20000000969768bb113d642600000004b53cfed89eb213000000025a9ec80c4f2bfa400000012d3580b6309eb213000000025a5dc6dc4f2bfa400000012d14d7ce2795fd20000000968a6e2713c030b80000004b3eb1ff82795fd20000000968c28ef13c030b80000004b3f93fb9209eb213000000025a6b259c4f2bfa400000012d1bab962795fd200000009680e03713cafe900000004b414665c9209eb213000000025ade78ac4f5909800000012d556e1e27ac84c000000096aac95713cafe900000004b4ef4cf889eb213000000025ab681ec4f5909800000012d5b65c62795fd2000000096a0e4ef184f5909800000012d3be5762795fd200000009691112b13cafe900000004b4889b989e0185c00000025a10b6fc13cafe900000004b494fe989e0185c00000025a170c8c904f5909800000012d41dc3e2795fd2000000096941e7313cafe900000004b4a105d89e0185c00000025a1d340c13cafe900000004b4acb1989e0185c00000025a232d9c92492,by decide +kernel⟩
theorem r4_47 : Covered 4 w4_47 := .branch w4_47 0 r4_48 r4_51.cover
theorem r4_43 : Covered 4 w4_43 := .branch w4_43 2 r4_44 r4_47
theorem r4_37 : Covered 4 w4_37 := .branch w4_37 0 r4_38 r4_43
def w4_52 := cut w4_36 2 true
def w4_53 := cut w4_52 0 false
def w4_54 := cut w4_53 1 false
def w4_55 := cut w4_54 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_55 : Block 4 w4_55 :=
  ⟨9,0x2262a4422ad0d0215443d9713026de1559fe9ca938b3b8262a4422adeac9954b908f13026de15610310a974b8190977ff84aa951ce542712cc4bbffc254ba5c129d8bd0625dffe12a6bbdc94f43bc3904c5488455d835d2aa556be2604dbc2acfa059535dee304c5488455f23822ab31d362604dbc2adcccf953ceeaf212efff0955986c4a8c74558977ff84ab01974548095de12efff0953ceeb0a8c7829896ee9d4a97481c53ef7d2c12efff09543c6f8a901697896ee9d4a9abf5a540d26ec9212cbea09535bff4a6744eb8965f504a8c7456533b152c4aa355253ef0352961f1de22597d412a874f114fbc0d312a8d549526ebd0a6f339f82597d412a4e54814dea3bb12a8d54950a5ca8a609aed8c2597d4129f7be994b1166b12a8d5494dea3bca4999df89546aa4a60a9ee51d4e87d04b2fa82540d26f2982a7b62597d412a14f7494c91afb84aa355253b66e72947a2162551aa929a1511948638af4904c54884560b6272ac0759e2604dbc2ae98d21543c6f704c548845623b6e2acd610e2604dbc2af5e1e154a684f212efff0956ce84ca93951f8977ff84aa53428549cc81c4b774ea54f0d802a14f7460977ff84aa8699e54b7fdcc4b774ea550adaa2a22eb3e48262a4422b1d9bb956cf04f13026de1580e620aa8699d8262a4422b28f319572fab313026de1586a6a8aab842590977ff84abc640654d2384c4bbffc2555c2132a692bf625bba752a920271518383b04bbffc255742022a75ec5e25bba752a9e2c7151ec40b2484b2fa825542cd22a14b94e2551aa92a689d394ed5e1704b2fa8254d238529db37362551aa92a3031794d08a07112cbea0955ce790a7db9938965f504aa08c4853eec6bc4aa35525493e6429bdf4b630965f504a88bad053b68d1c4ae901a540c88f29a151160965f504a8c1c1e53d3293c4ae901a5427ec329affa4e42551aa929f763614b3836312a8d5494d7fd28a4b250389546aa4a6f8cb05277ed4e412cbea0951ec40ca7ddcbd895d2034a884e68537c657c12cbea095251994a8138ad895d2034a8b840a5397f73c84aa35525423aa529849f762551aa929cbfba14a5733312a8d5494ecab08a56591fc924250d68629f6cac9474c5ef1286b431509ffb0a42e137c250d68629826bb94570bd312657b114a39578a1c544f8250d68629a114114686c8f12657b114b346c8a25364192248a3e1299f2b79437c40712451f09495d1b49fda157a09435a18a8bdd1e525746cc4a1ad0c54926622949f1a709435a18a6f7d2e51e3770c4995ec4530848628b67cee09435a18a7645c05221924c4995ec4533ff0d28d64786489228f84a75c77e5169464c49147c25293e35283ecc1e248a3e1296679514300af3921286b43148638b0a1c62998932bd88a3436484feecc3c1286b4314964a08a2544cb8932bd88a3c6ee2503908fc849147c25129b21277bc676248a3e128b67cf13d141e7849147c25039090277bfda6244b2c427dfb9e937fa353049147c2507f6a627a2bc0e244b2c42803b3e1393d807241286b4314a57334a2dae098932bd88a44324a50f69acc4995ec451ad079283fb52e8250d6862959648146b41e31286b4314b3b914a396ed1c24caf62292e0bf144dec6312657b1147a401ca1840c7a4248a3e128d64789401a02712451f0944dec649f1d245a248a3e128f442f1412a84b12451f0945d4840a09718f8912cb10a200f204fd4438c612451f0943081909f1e0998912cb10a0971904e9c2d0c12451f094403c6c9fa97078912cb10a117eee4ee50bfc924,by decide +kernel⟩
def w4_56 := cut w4_54 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_56 : Block 4 w4_56 :=
  ⟨8,0x113152211531ad24a71685d8977ff84a89c3f052942a4c13152211542725ca7aa5a78977ff84a92567a52e13f3c84b2fa8253d4b9b28cd0b3e2597d412a0d687947a9a2b84b2fa8252e13f428cd42162551aa929331ff94278f1b04b2fa82532a6fc28f56c362551aa92958816143c796b241315221154a7cb8a8368d1898a9108aa9268a543ceb7e12efff09534e550a74612f8977ff84a8bb480532a6fbd04c5488455679012a2ed1fe262a4422ac2845153cb1df13026de1552c240a8fae5390977ff84aa21af853e6e65c4bbffc2547d72a29b7e8ce25dffe12a4e2cf14e446ef9212cbea095174b18a5603a58965f504a7cdccc5236c1dd12cbea09526f808a5ee0738965f504a84e25a52f7ed5c4aa355253b1023293f9c7630965f504a6dfa34523733ac4aa355252f7ed628a0c02e0965f504a762f42527faccc4aa3552533b15328c6922e4909435a18a651418509c8cdc4a1ad0c5236c1e27cf697e89228f84a4666524e9bceec1286b4314ebe6a8a27f80589435a18a4fe71e5048d3dc4a1ad0c52c3e3c284bdab72248a3e1296019b93d32cd721286b43143c796c9d3addb89435a18a28300c4ff6520c4995ec450c5980277c04064248a3e1282469f136614ef12451f093be0204992206989228f849e9cc864cf2f29e41286b4314634918a09283f8932bd88a225b164f4e642c1286b4314753a20a1304b38932bd88a2b85ea4fa09d3c849147c250e2a282728335e248a3e127d04ea13541c4f12451f093fbb3109d4ced18912cb109ee73484da99bbc924,by decide +kernel⟩
theorem r4_54 : Covered 4 w4_54 := .branch w4_54 2 r4_55.cover r4_56.cover
def w4_57 := cut w4_53 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_57 : Block 4 w4_57 :=
  ⟨11,0x44c5488458a5da92ab6fc562597d412bdde28151e2acf04c54884590ac772b6c30b6262a4422c16fa8157c713744b2fa825825e4b2a8128d64262a4422b50775151f84f7131522115b789c8a989bd9c262a4422adab78950170eb12efff0954f6334a715a2d8262a4422afac7a151387df12efff0955fc864a7a9735922597d412af8e2714e1d15312cbea09541fae0a524d79a098a9108ae2fae05507eb7c4c54884574e1052aa3a717098a9108ac642d25492b3cc4bbffc255bd1502a0d6876098a9108acd62f45548baac4c5488455f87312a69ca9e8977ff84abeef46545d2c5c912cbea09599cb28a82e47b8965f504aa8e9c65328a0bc4b2fa8255831a629b6fd372489435a18ad9d8325284753c4a1ad0c573e28c298d12f709435a18aa04a365196a85c49147c2540fc90284bbf2609435a18aafa9f05233328c49147c2549075d289d3fce48262a44200000009599cb2712cbea09620aa5caafa9ef8262a442000000095b3b0e312cbea080000004abd47b99098a9108af01c9655f77a2c4bbffc2570f24c2ac18d2e098a9108af60c9c55bb62ce131522115a8292cab0919f898a9108ac28b045510d7bc4c54884562f6082a9711b7225dffe12b1731c1526f80704c5488456d2cf22ade6dc6262a4422b24c729552a39b13152211598b8f4aacc361c8977ff84acc3c5a54d6ffcc912cbea095b3b0e4a9302498965f504ab76c5a53af9a9c4b2fa8255f039929f6cac72098a9108afb942655f0398c4c5488400000012b10d80f098a9108ae034f855f1b86c4c54884567b6322ac065ce262a4422b498729566a88f912efff095a4824caa1d3c38262a4422b969f79588cd47131522115affc18ab67425a25dffe12b5f7399550b347244b2fa82572912f2a8557c62597d412b10d811509ffaf12cbea09593f5d4a8bdd1dc92250d686000000094e827071286b43157a8f74a58066d89228f84aa05a3651cda56c1286b4315926aaca67cadd89228f84aacedfc5251a2fc92,by decide +kernel⟩
theorem r4_53 : Covered 4 w4_53 := .branch w4_53 1 r4_54 r4_57.cover
def w4_58 := cut w4_52 0 true
def w4_59 := cut w4_58 2 false
def w4_60 := cut w4_59 0 false
def w4_61 := cut w4_60 1 false
def w4_62 := cut w4_61 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_62 : Block 4 w4_62 :=
  ⟨9,0x89dabcdc00000025934547c4eab64a00000012c7ec6f609dabcdc0000002593e974c4eab64a00000012c83fc5e427409d900000009631a85713a04ec80000004b18d53789caed1cb1d938a588fa7ac13a04ec80000004b1a279589caed1c0000002589a62fc904ed5e6e00000012ca453c62755b25000000096448c2f04ed5e6e00000012ca942be2755b25000000096470d8f213a04ec80000004b1b728989d02764000000258a4eb2c4e813b200000012c57a037242716f64000000096161fd31376fc000000004b04250982716f640000000961b84eb1376fc000000004b06e1bb909c5bd90b134c605821494c4e2dec858a4eb32c162aff09bb7e00b0dc27657e9e47c4ddbf0058372f12bd938d682716f640000000960dcbc31376fc000000004af91f6b9209dabcdc0000002595c314c4eab64a00000012c9304b609dabcdc00000025965ab3c4eab64a00000012c97d54e427409d90000000963bef0f13a04ec80000004b172c5f89d02764000000258c3531e413b579b80000004b27233b89dabcdc00000025942579e13a04ec80000004b20636789d02764000000258cd10fd2138b7b200000004b105b7189bb7e000000002584c261c138b7b200000004b12db1989bb7e000000002586072dc84e2dec800000012c2623c626edf80000000095f7ad8704e2dec800000012c304a4e26edf80000000095fce8f32484d8b3c200000012bd8f73e2676c3e2c258ce95d07e8304d8b3c258370de2bbd67d6269de382bffecd95d0bfa704d8b3c2584c2622bad16cf099db0f8afbc61c56d2cf1c44d8b3c200000012bef186e2676c3e000000095dbe0d704d8b3c200000012bb845fe26c59e1000000095e186eb84ced87c00000012b80d3de309b16784af91f6c57431f1c4d3bc705791abe2b69a83609b16784afbd6c4575a4e5c4d3bc7057a7b852b75937e42676c3e2bad16d1598b8f3133b61f15dc2300acf6c63c2676c3e2b759381598c0fb13281d695acd730abe470382676c3e2b81159159ee0df13281d695b2ad10ac16c4d9209b16784afe747a5770acfc4d3bc7057bcf6e2b81158e09b16784000000257863cec4d3bc7000000012b8c2f7642676c3e2bcd6f515a4c393133b61f15c617bcad265dd89940eb4adc27505623b6dc133b61f15cb7118ad5410789940eb4adede34563b376c924,by decide +kernel⟩
def w4_63 := cut w4_61 2 true
def w4_64 := cut w4_63 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_64 : Block 4 w4_64 :=
  ⟨8,0x44d8b3c2586232e2ba7c6de2676c3e2bf8f4a15b73da704d8b3c257da9412b8b8c0e269de382bd10a895b77cc304d8b3c257f2ed72b98a3f6269de382bdd61315be1e4f2133b61f15e09a0cacd62f3889b16784b11e4565782682c4ced87c58202022b8892fe09b16784b014e70574a9fbc4d3bc7057d29ba2b89133e09b16784b04250a5763219c4d3bc7057e9a2b2b957e7642676c3e2bd8f7415a8292b184d8b3c2575d14e2b6f094626c59e12bb4f3595badc3f84d3bc70573147f2b526e2e269de382b7c4c8159ae53741362cf095dda0b4adf131f89b16784af05d2c57058abe134ef1c15d2a7f0ad7f73989a778e0ae0b1585686c9cc4d3bc7057124682b4a090f242676c3e2b7c3ca158c777f133b61f15afee74abf0e61a2676c3e2b8913415935a93133b61f15b66f54ac28b03b099db0f8ad0d93a55f8922c4ca075a564da952ac2844e099db0f8ad424805614777c4ca075a56685a62ad0d01e4826c59e12bc78d595c4919f1362cf095e6c5c0ae3d991c269de382bb190d15b66f53134ef1c15cac74cad4247fa09b16784af64e36572b1d2c4d3bc70577acfb2b5d52b642676c3e2b957e7959a06b7133b61f15bcba48ac5ec0fa2676c3e2ba17f51592639384ced87c56baa572b17c00626503ad2b4118f156f564b04ced87c56d35072b24d71626503ad2b4d98f95760d73249,by decide +kernel⟩
def w4_65 := cut w4_63 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_65 : Block 4 w4_65 :=
  ⟨9,0x44ed5e6e5918d592c7b800e27604d42c8570b1636c13b04ed5e6e591eaa52c7e762627604d42c885da96383edf213aad929640b25cb17dffd89d56c94b1c1f7058a2f72c4eab64a58e6e4f2c54814f209dabcdcb248e3e58e6e4ec4ed5e6e592a2c92c76609709d56c94b21cc0858caf4ac4eab64a58f29062c578066909d02764b1cdb9a5886d25c4e813b258caf4b2c437146272bb472c577c5961ab087113a04ec963ca210b125e1989d02764b1ad69c5876f57d84e813b258af00d2c356516272bb472c49809160c9f6b04e813b258bad5b2c3b7ece272bb472c4f756160fb6cb2413b579b964d5eb4b1e520b89d56c94b23385e58bad5ac13b579b9650254cb1fc0f389d56c94b249e3858c6761c84e813b258fdff82c4179fe27409d92c84a159623af7384e813b258c67622c417e16272bb472c554ff1612c0e304e813b258d1e262c4762fe272bb472c5b1051615bdbf2484e2dec858bab512c192eae2716f642c3b7ac15fe8257138b7b21620bd00b00d225c89bb7e00b10565a57c1655c138b7b216347060b095c5f89c5bd90b134a665812e37d1376fc016268460afb5281909c5bd90b07db6657fa115c4e04c485822bc22be0c2a609c5bd90b0960725806991c4e04c48582ef972be71bce426edf802c0971c15e2344f1376fc015f38de8af11b2789b66db4af63f1e57500cec1376fc015f6ad10af2b6c789b66db4af7d15a575d14dc904e2dec85856f702c0975c627026242c1d80e95f6ad0f04e2dec85862b5d2c0f846e27026242c236ab15f9bee721376fc0160aba4caf44aab89bb7e00afcdf7457a25d5c4db36da57cae742bb4f35609bb7e00afe61bc57aecefc4db36da57d70e82bbb416649209dabcdcb296f8459094adc4eab64a592fece2c68f12e09dabcdcb2ac5f459145a4c4eab64a593ab492c6e8d4e427409d92c8f970162694cb13a04ec963746a8b134b6d89caed1cb182dac5862b5cc13a04ec963a07c8b14b79389caed1cb1990c8586e403c904ed5e6e00000012c8f9b1e2755b252ca2a49163a07c704ed5e6e00000012c94ef762755b250000000963cbc0b213a04ec80000004b161c3589d02764b1e5e0658b0e9ec4e5768e58d76b82c3ccb4609d02764b1fb1be58bbe38c4e5768e58e21d72c425c764909c5bd90b1cffc0582ae92c4ddbf0058b09f72bf976b609c5bd90b1fad9258421c6c4ddbf0058c65eb2c0539be42716f642c37202160abc4f138131216149d20afe61bb82716f642c3ccb4960da9471381312161777d4affdd6b909bb7e00b08438e57bb032c4ddbf0057feeb62bdd85a626d9b6d2bf180695e0ba5704ddbf00580a9442bc78d57209c5bd90b10971e5842248c4e04c4858691632c054a1e09c5bd90b11f4f6584d6ffc4e04c4858741942c0b0466426edf802c2c3fa95f4b73b1376fc016058234af362df89bb7e00b04292a57a6de9e492,by decide +kernel⟩
theorem r4_63 : Covered 4 w4_63 := .branch w4_63 0 r4_64.cover r4_65.cover
theorem r4_61 : Covered 4 w4_61 := .branch w4_61 2 r4_62.cover r4_63
def w4_66 := cut w4_60 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_66 : Block 4 w4_66 :=
  ⟨12,0x113b579b80000004b30298589c5bd9000000025910e8ac13b579b80000004b35b45989c5bd900000002593e820c84ed5e6e5a06e7c2ca53cbe27409d92ce7bd216449c3704ed5e6e00000012cb0afce27409d90000000964a6a2f213b579b96663a00b225a5d89dabcdcb2ac91258f6fe1c4eab64a593a6ed2c6d7e6e09dabcdcb2c34385902c96c4eab64a5945dc72c736e66489d02764b2c2bf458a2d6cc13b579b966bab84b25417189dabcdcb2d98e6590e603c4eab64a59511632c79441e09dabcdcb2ef7205919c2ec4eab64a595c1c42c7effbe489d02764b2eeeca58bab50c9138b7b2166b68b4b143a6189c5bd90b2535185831fcbc4e2dec859401062c2540c7209dabcdc00000025940105c4ed5e6e00000012caad4e709dabcdc0000002594073ec4ed5e6e59827772c9278de2755b252cb3776964250ab04ed5e6e00000012c8a2907227409d900000009634705f04ed5e6e00000012cab070e276af3700000009647cb7f13b579b80000004b253ad3c89d02764000000258e7fdfc9138b7b200000004b1a173389c5bd900000002586232dd244d8b3c200000012c16fa7e26c59e12c9f41095f0194f133b61f1633aa88ae9c209826c59e1000000095fc7a4f133b61f163e9244af01c959209dabcdc000000259d6c6dc4e2dec800000012cb4714609dabcdc000000259fcc77c4e2dec800000012cc80ca64276af370000000965a9db713b579b80000004b2fcf31c276af370000000965ab6ff13b579b80000004b268985a27409d90000000963f5b2304ed5e6e00000012ca44f9627409d90000000964483c7244e2dec800000012c47915609dabcdc00000025991b3ac4ed5e6e00000012cae146e27409d90000000964979e304ed5e6e00000012cb7757e27409d90000000964e3def244e2dec800000012c5c6df6489b167840000002588afa7c4d8b3c200000012bd8326e26c59e1000000095f7284b92,by decide +kernel⟩
theorem r4_60 : Covered 4 w4_60 := .branch w4_60 1 r4_61 r4_66.cover
def w4_67 := cut w4_59 0 true
def w4_68 := cut w4_67 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_68 : Block 4 w4_68 :=
  ⟨11,0x89eb213000000025b1c349c4f5909800000012d57ae9627ac84c000000096ac1bfb13d642600000004b487ec1889eb213000000025ad2f34c4f5909800000012d6a050e27ac84c0000000969a309f184f5909800000012d223f4627ac84c000000096837f4b13d642600000004b41c82789e57f48000000259d7d63c44f5909800000012d108a3e27ac84c00000009688564313cafe900000004b3d67818c27ac84c00000009683926f13d5e3a80000004b3e644d89eaf1d4000000259d7f81d04f5909800000012d0bf74e27abc7500000009678710b213cafe900000004b34302189e57f48000000259ab747e13cafe900000004b34312f89e0185c0000002596afdbc13cafe900000004b356f9f89e0185c0000002597518cc904f5909800000012d10b0ce27abc750000000967ad78f04f5909800000012cfa634709e57f48000000259b535ac4f2bfa400000012cdf627f09e57f48000000259b53e3c4f00c2e00000012cbf80b609e57f48000000259becd8c4f00c2e00000012cc45bfe49209eb213000000025a694cfc4f5909800000012d19b2be27ac84c0000000968ceaa313cafe900000004b3fbb5b889eb213000000025a44f1fc4f5909800000012d229bce2795fd200000009683ed1b184f5909800000012cfefea627ac84c00000009681c0af84f2bfa400000012ce411462795fd2000000096720ac713c030b80000004b32479182795fd20000000967455cf13c030b80000004b3371ef9209eb213000000025a0fd71c4f5909800000012d0c3d4f09e57f48000000259da496c4f2bfa400000012ced29062780617000000096692c3f04f2bfa400000012cf18dee27806170000000966b684f24924,by decide +kernel⟩
def w4_69 := cut w4_67 2 true
def w4_70 := cut w4_69 0 false
def w4_71 := cut w4_70 1 false
def w4_72 := cut w4_71 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_72 : Block 4 w4_72 :=
  ⟨10,0x113d642600000004b43925589eb213000000025a30ed2e13d642600000004b438e2189e57f48000000259e5747c13d642600000004b3cb6ef89e57f48000000259aeae0c44f5909800000012cfd0ee627ac84c0000000967e985713cafe900000004b3874ef8c27ac84c000000096796ff713d5e3a80000004b39492989eaf1d4000000259ca4b5c4f41b8c00000012cd767be09eaf1d4000000259cf92ec4f41b8c00000012cda10864827ac84c0000000967c0b8f13d5e3a80000004b3a997389eaf1d4000000259d4cdac4f41b8c00000012cdcb2e609eaf1d4000000259be9dce484f2bfa400000012cc9a50627806170000000965dee3f04f2bfa400000012ccefa362780617000000096609ddb213cafe9166d0844b2ef82989e57f480000002597d26fe13c030b96677d1cb2b859d89e0185cb304ffa5940952d04f2bfa400000012cc13fe62795fd200000009661f2f784f00c2e00000012ca5be0e4827ac84c0000000967e9a7313d5e3a80000004b3be36189eaf1d4000000259c3c92c4f578ea00000012ce473ef209eb213000000025a0472ec4f578ea00000012cf49bf627abc75000000096737e77484f2bfa400000012cd435de27806170000000966340b304f2bfa400000012cd95826278061700000009665d6cf213cafe900000004b31a16589e0185c000000259562f9c13cafe900000004b32ec7589e0185c00000025960b01c924,by decide +kernel⟩
def w4_73 := cut w4_71 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_73 : Block 4 w4_73 :=
  ⟨11,0x227ac84c0000000967c5eab13d642600000004b40eda5c27ac84c0000000967c566313cafe900000004b37378d827ac84c2d19d959675709b13d5e3a96860558b373fcd827ac84c000000096714e7f84f2bfa459fc6c72cc129b62795fd22d03a5e96636deb844f5909800000012d03a5e62795fd200000009673ffd304f5909800000012ce820ee27ac84c00000009676c59384f2bfa400000012ccc73fe309eb2130b3f91b659ba06ac4f578ea59db5c82cd6123627a0dc62ce6c0896678fcf04f578ea59e0e9b2cd8e6e627a0dc62ce989a9668fb6f213d5e3a966f36a0b33c82989eaf1d4b37f56059a11a2e13d06e3166c7374b304e89827abc752ce2a129668fbf313d06e3166dda8cb3105a19209eb2130b40eda659c5424c4f578ea59e669f2cdbb51627a0dc62cec4c5166a63cf04f578ea59ebdd52cd791df09eaf1d4b39599659a9914c4f41b8c59bcf9b2cc6ec5609eaf1d4b3a094659af25cc4f41b8c59c27c42cc9bbb64909e57f48b38a74059826c1c4f2bfa459a3edc2cb34ece2795fd22cd4c7a165b1827913c030b966a5facb29576582795fd22ce820f1663741b13cafe9166d2ad8b2e42cfa27806172cda4d616559223213cafe916620b44b2cd3f589e2ca64b2f490a594ac35c13cafe91663762cb2d8c5389e2ca64b2fff225950909c84f00c2e59721682c976eae27806172ca8485164bb7db13bad261650a910b225e75827806172cab286164d2dbb13bad2616521a60b231ab19209e57f48b326eee5972188c4f1653259859ce2cab285e09e57f48b3321265977c16c4f16532598b33c2cae01ee427806172cbeada964e9fd313c030b965700f8b27502b89dd6930b29c438591eaa4c13c030b96586a84b2807d789dd6930b2a79a0592471ec92413d642600000004b3a094589eaf1d4b3e287c59b4ab5c4f578ea59f69db2cdd130f09eaf1d4b3ab75a59b4ad6c4f41b8c59c7f1f2ccc849609eaf1d4b3b63d459ba282c4f41b8c59cd5ac2ccf47064827ac84c00000009676c7a713d5e3a80000004b37f27f89eaf1d4b3c0eb459bf960c4f41b8c59d2b6d2cd2030609eaf1d4000000259c4f71c4f41b8c59d80612cd4b8964909e57f48b3b62ca597d5b4c4f00c2e59bf8352cb0d0de09e57f48000000259886c6c4f00c2e59ca3892cb6639642795fd22ccf470965f575713c594c96642f6cb2c354182795fd22cd20309660bb1b13c594c96658eacb2ce867909e0185cb310d8e5945ed0c4f00c2e59674342ca2f78e2775a4c2cacb5a964a8b2304f00c2e596ccf82c97ed17209e57f48b352e2659886e7c4f16532599baae2cb667be09e57f48b35d9f0598de3bc4f1653259a10e42cb92766427806172cc9a50965449b713c030b965c93b4b26af5989e0185cb2ef82a593b0e7e4924,by decide +kernel⟩
theorem r4_71 : Covered 4 w4_71 := .branch w4_71 2 r4_72.cover r4_73.cover
def w4_74 := cut w4_70 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_74 : Block 4 w4_74 :=
  ⟨5,0x44f5909800000012d2f6e1627ac84c00000009697f9b713d642600000004b3e1ec789eb213000000025a06e7be113d642600000004b5115f389eb213000000025a89be5c4f5909800000012d0e061e27ac84c0000000968c196f86,by decide +kernel⟩
theorem r4_70 : Covered 4 w4_70 := .branch w4_70 1 r4_71 r4_74.cover
def w4_75 := cut w4_69 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_75 : Block 4 w4_75 :=
  ⟨2,0x113d642600000004b59c3c789eb213000000025af6b94e,by decide +kernel⟩
theorem r4_69 : Covered 4 w4_69 := .branch w4_69 0 r4_70 r4_75.cover
theorem r4_67 : Covered 4 w4_67 := .branch w4_67 2 r4_68.cover r4_69
theorem r4_59 : Covered 4 w4_59 := .branch w4_59 0 r4_60 r4_67
def w4_76 := cut w4_58 2 true
def w4_77 := cut w4_76 0 false
def w4_78 := cut w4_77 1 false
def w4_79 := cut w4_78 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_79 : Block 4 w4_79 :=
  ⟨11,0x89dabcdcb1765085874841c4eab64a589e9ef2c1d90be09dabcdcb190a7e5882116c4eab64a58abe012c246d16427409d92c47b021600657713a04ec9612368cb0033b789caed1cb05860857c7f8ac13a04ec96159704b01f04189caed1cb0738fa57d608ec904ed5e6e58d549a2c47b40e2755b252c5c7589615970304ed5e6e58e20972c4e443e2755b252c62e011618e9d7213a04ec96272028b03a4ed89d02764b152d5e582a9dee13a04ec9618e9d8b03a5eb89caed1cb08e51657e3e1cc13a04ec961c2f1cb0554bb89caed1cb0a8a6657f183bc92138b7b216158f1caf1c54989bb7e00b039d0857542adc138b7b2161c2724af54d6b89bb7e00b06f3c85770c42c84e2dec857d608f2baa24e62716f642bf1f0e95d8ac9f84ddbf0057aa6b62b7009b609c5bd90afe30785770e35c4e2dec857feeef2bbf6e6709bb7e00af8b9ee57372a6c4ddbf00578c9f02b7eafae9209dabcdcb1d0aa858a972dc4ed5e6e58ee93c2c57e9ef09d56c94b1a4bf0588d199c4eab64a58b62772c385e368276af372c7a6271634985b13b026a1639ac5cb16c4ed8276af372c7d7459636274313b026a163b36a0b178db1909d56c94b1bd92e5899e36c4eab64a58c2a672c3ecdbe909d02764b16c3ee5837ddec4e813b258c29e72c309bc627409d92c533bc961139eb613a04ec961f66e0b06fcbb89caed1cb0c28f257feeeec13a04ec96229134b089df589caed1cb0dc0c2580c23ac904ed5e6e5900ff42c6f65ae27604d42c797b29630a99b04ed5e6e590708a2c72763627604d42c7c8271632347b213aad92963abf90b14cef189d56c94b191a3e588a44cc4eab64a58cef032c4842af209dabcdcb21a09858eb003c4ec09a858ff0632c67781609dabcdcb225e7658f106bc4ec09a85904fa62c6a809642755b252c7b7f1162cb59313aad929635404cb165b0989d2c89cb18df5e5896b89c13aad929636c13cb139bd1c909d02764b19dd06586df5fc4e813b258b2d652c370306272bb472c4b58496146edb113a04ec9636bf38b0f4fdb89d02764b17dffe587a8efc4e5768e58a2ef12c2f2cbe309d02764b12d7145851c36c4e5768e587a8f02c0c911609d02764b145ee6585e618c4e5768e5886e292c12f55e4909c5bd90b11449657fecf1c4e2dec85851bb72be2e7b689bb7e00b0a2f68578c7f9c138b7b21628b5b4b03204389c5bd90b0bcb3057e058bc4e2dec8586ac222bf6a607226edf802c3540b15e9d7cf2138b7b2160308ecaf8bae989c09890afdf5f0578c9efc138b7b21606488cafa66e589c09890aff986e579a2a4c84ddbf0057e058c2ba99ef626edf802bcd15295c672db1376fc015e9dfbcae4f5c7c82716f642c12f5615f81827138131216026858af4efdd82716f642c193ed95fb54fb138131216059260af693a5909bb7e00aff412c576e74dc4ddbf0057b49d32b9aacee26edf802be0c2a95def18b136cdb695e94c54ae859d5924909b16784affce0056df984c4ced87c578b8392b35205609b16784aee1886566b34fc4d8b3c2578c7fa2b61b16e269de382ba97f995a24d3f2133b61f15c65394abeb1e7889b16784b03144857194e4c4d8b3c25831fcc2b9a6ddf099db0f8af80ca856a55acc1362cf095e9d7d0adc04f989a778e0aedc6b256a6532c1362cf095f05958adf81c389a778e0af1122e56c291bc84ced87c574f8dc2b190b46309b16784adfabec566b537c4d3bc7056c362e2afb043e09b16784ae3396e568953bc4d3bc7056e027d2b0a5f8642676c3e2b5329995600493133b61f15852fc4ab0060d89940eb4abb47245509c96c133b61f158ca470ab3f3eb89940eb4abf0cd65529f2dc904d8b3c2573559e2b53390e269de382b7e071158ca46f04d8b3c257500cf2b61587e269de382b8b8c11593e0bb2133b61f15b0a470ab7c139899db0f8adbbe6255dbaf0e133b61f1593e0bcab7c50d89940eb4ac2b6365549344c133b61f159ae538abb79bd89940eb4ac643905567900c924,by decide +kernel⟩
def w4_80 := cut w4_78 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_80 : Block 4 w4_80 :=
  ⟨8,0x89dabcdcb0941da58004c1c4eab64a582cd5c2be2c2c609dabcdcb0b1ea0580f97fc4eab64a583bd252bea7f5e427409d92c0f51b15e2a51b13a04ec95f90fb8ae9f1e5a09dabcdcb0cf45e581eaafc4eab64a584a9682bf21f6e09dabcdcb0ec31a582d857c4eab64a58592292bf9a31e427409d92c1e10115ea6a2713a04ec95fcd190aeddfdd89d02764b0042a4577e60ae484e2dec857e42042b8a2ba626edf802bd4b5b95b63b3704e2dec85801f642b9a117626edf802be3cd895be452f2138b7b215dbbfbcadb215989bb7e00ae6845e5661f6cc138b7b215e36260adf265d89bb7e00aea610c5682d96c904ed5e6e58845712c1e13e62755b252c33bb69600854704ed5e6e58925dd2c25490e2755b252c3ac9c16042af3213a04ec96162f40af8fb1789d02764b02157a578d897c4e813b2581f0a92bce3ccf209dabcdcb1405ae5858c4bc4eab64a588378e2c0f854609dabcdcb15b8c45866c00c4eab64a58912742c1698de427409d92c3a3e315f949c313a04ec960b4c70af5662b89d02764b07643057b9b0ee484e2dec8581eeb72ba9842e26edf802bf274715c6155f04e2dec8583b0222bb8850e26edf802c00aba15cdac5b2138b7b215eacc58ae30e7b89bb7e00aee214456a2d2cc138b7b215f1fe2cae6da0189bb7e00af1c54a56c1e55c921362cf095e343a8acc2ff7899db0f8ae2ec3255e9474c1362cf095be4530abd466f89b16784ae30ab0560bd27e133b61f15a89670aae344b889b16784af8ef7a56a259bc4ced87c575332e2b15caf609b16784ae6d62e562c862c4d8b3c257542ae2b26286f099db0f8adbf30a55b56f0c61362cf095a0b65cabd4a1d89a778e0ac8edee5572177c1362cf095a8b4b4ac17e0789a778e0accf8b8559475ac84ced87c562c8632a7c95a62676c3e2aca3ad951ff857133b61f156d7990a947881c826c59e12b60f2b158b2907134ef1c15a1cd08ab6bcc7826c59e12b7009b95931bc3134ef1c15a96f44abacd759099db0f8acd66a0553e796c4ced87c55d66bb2a635a462676c3e2afb044153a2d5f924,by decide +kernel⟩
theorem r4_78 : Covered 4 w4_78 := .branch w4_78 2 r4_79.cover r4_80.cover
def w4_81 := cut w4_77 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_81 : Block 4 w4_81 :=
  ⟨13,0x2276af372d1f7b496488d7713b579b9673794cb15d743a2716f642ce5f3e160e415704ed5e6e5a7143e2cad4a46276af372d00c36163a1edb44e2dec859ff8142c3a12fe4276af372ca0262160e9d5313b579b965703fcb0b0f27c276af372c6681b960eb45313b579b9624c53cb000891a27409d92c496b695f159cb04ed5e6e58e97692c2c6afe276af372c57f021607a8d744e813b258afa1a2bf2101e489c5bd90b1d0f6e57c4739c4e2dec858759c12ba78b2e8276af372cbb7c4961d670313b579b9664420cb1971cf89d02764b2b00085891dffc84ed5e6e59050cb2c3afcc6276af372c65e6d160f080744e813b258cb8e82c00fb1e09dabcdcb23f90058923e4c4ed5e6e58d971d2c2c5e7e276af372c736fa9619ae0f913a04ec9639a7e8b03dd6d922716f642c8f64696003fa7138b7b2162b51d4af1a1d3a489b16784b31a088574b4f7c4d8b3c258742602b6bfe7e2676c3e2bff87c159806af04d8b3c258abcb42b8bb0c62676c3e2c1c07995a83ba72413b579b96a810e0b31f0d789dabcdcb463a78591ec8cd138b7b2168bf188b1579678276af37000000096546ce3138b7b2169731a0b1c00cf909dabcdcb35481e58e69f9c4e813b259718cc2c56a3a609dabcdcb38549a5900d73c4e813b2598a43a2c63ea164276af372c9cd55962b699713b579b963d059cb0e8f8b89dabcdcb2022ec589e9eec4eab64a58e4aba2c4104ce489d02764b201ae8583b021c13b579b9654adb0b19067d89dabcdcb21bc5058abe00c4eab64a58f18bf2c47b01e09dabcdcb234f0058b8eb0c4eab64a58fe3682c4e404e489d02764b2346ec58563c6c9138b7b216546ce4b0740cd89c5bd90b18fa8657c77bcc4e2dec858e188a2bf1b1f7209dabcdcb3b46be591a375c4e813b259a226d2c70c44e09dabcdcb3e1ec85932c21c4e813b259b93862c7d336e4276af372caf76816387a4b13b579b965abb98b1dce69c276af372c936c19631700713aad929642aaecb152d5d8276af372c9981a963ba2e313b579b9645befcb1a4befa2755b252c8b75d162d87db244e813b25932c222c54955e27409d92c7d641961c2723413b579b965daec4b1f590589dabcdcb304a6e5906e7ee13b579b964fbe64b1f5c0f89dabcdcb2460e058dec96d13aad929648bda8b1853cd8276af372ca55d9963abf8f13aad92964bb33cb19dd059227409d92ca53cc1622892b244e2dec859814c32c37ce662716f642c7d33715ff9bff138b7b216449c38b031447c9226c59e12cf669015f0e51f1362cf0963801a0aea665b899db0f8b0db3b056de271c1362cf096443a2caf17071899db0f8b13f9745717d6fc92,by decide +kernel⟩
theorem r4_77 : Covered 4 w4_77 := .branch w4_77 1 r4_78 r4_81.cover
def w4_82 := cut w4_76 0 true
def w4_83 := cut w4_82 2 false
def w4_84 := cut w4_83 0 false
def w4_85 := cut w4_84 1 false
def w4_86 := cut w4_85 2 false
def w4_87 := cut w4_86 0 false
def w4_88 := cut w4_87 1 false
def w4_89 := cut w4_88 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_89 : Block 4 w4_89 :=
  ⟨10,0x44f5909859e07d42cd179c627ac84c2cf31a0166a32fb84f578ea59c4a662cd178c627abc752cd9e9596653f3313d5e3a966daea8b32fda7c89e83718b36d6d25987031c13d5e3a967299d8b35193d89eaf1d4b37901a599ada5d13d06e3166f1f2cb319cb9909eaf1d4b34bc2e5994fd4c4f4ca0c599ee7b2cc3828e09eaf1d4b35197e5997edbc4f4ca0c59a1d382cc4fc0e427a0dc62ccd6d3165e42a313d06e316627e08b2f216189e6dad4b305f90596b0efc13d06e3166339f4b2f801389e6dad4b30bdb0596e071c904f578ea59abb342ccd6d6e27a65062cd25e1166339f304f578ea59ae9742ccee25627a65062cd3d0b1663f50f213d06e316682ab0b2fde4b89e83718b31fa88597ef2dc4f36d6a5988db32cb87dfe09e83718b3257ac5981e1dc4f36d6a598bc5a2cb9f6c649209eb2130b3e2f5659ae973c4f578ea59d01b62cd0555e27a0dc62ce11ae9664aed304f578ea59d5c272cd3370e27a0dc62ce3f0f966620f3213d5e3a966c5e00b34156789e99418b35506e5992bd5c13d5e3a966d1560b3471d389e99418b35ac465995a34c84f41b8c59a66e22cc2668627a0dc62ccad1a965db6f713d06e316662178b2f38dbc827abc752cdb97e16699ba713d3283166c0f6cb3310bb827abc752cdd0359666d94f84f41b8c59ac2472cc54d5627a0dc62ccf20a965f2ba749213cafe9166ba3c0b2d60d989e57f48b319cba595d107c4f16532597eee42ca7878609e57f48b32576a596302ac4f165325984c902caa8336489e0185cb32555e5933034c13cafe9166e7f9cb2eda7589e57f48b33107a5968e7ac4f16532598a96a2cad784e09e57f48b33c7e8596ebf9c4f1653259905732cb066d6489e0185cb33c5da593ef98c84f2bfa4596e0722ca788862795fd22cb87e01654839b84f16532596302b2ca0875e278b2992caa843964cc2db413cafe9165cfb64b2aa10d89e57f48b2edb7c5957ff2e13c594c965a39ecb2721a5909e0185cb2aa0ce5925051c4eeb49859470732c8b7df609e0185cb2b5e14591d080e13c030b964e434cb22dfbd89dd6930b25618458fae8ac13c030b964fc06cb23a14389dd6930b2620ba5900ff3c904f2bfa4597caea2cad794e278b2992cb75fd164fc06b04f2bfa459827452cb067de278b2992cba45396513a47213c030b9658336cb2460df89e0185cb2cd3b45928f8be13c030b96513a48b24612189dd6930b26de4e5907089c13c030b9652b0d8b251f5989dd6930b279a3c590d04bc924,by decide +kernel⟩
def w4_90 := cut w4_88 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_90 : Block 4 w4_90 :=
  ⟨10,0x113d6426167247e0b34e3dd89eb2130b37641e598b0ecc13d64261673c2a4b35a42f89eb2130b382226599f1f1c4f5909859b316f2cc88de6909eaf1d4b35a3f0598b0ccc4f578ea599c1ce2cbe81a627abc752ccf8f916600383913d06e31667c6c4b2dde9b827abc752cd98a71664466f13d5e3a96688784b3062af89eaf1d4b34a336598d1bdc4f4ca0c599e19f2cc30cce489e83718b34a2b459750c3c84f578ea598e16f2cbe81e627a65062cc3897165bbdbb04f578ea59911bd2cc0074627a65062cc50c8165c810f213d06e31660c560b2c1cef89e83718b2e40885952d72c4f41b8c59750e52caaf4df209eaf1d4b3283aa598315fc4f4ca0c598d1be2cba872609eaf1d4b32e37259861a1c4f4ca0c59901b62cbc0a7e427a0dc62cc48d39659c10713d06e3165e0540b2ce09389e6dad4b2e22345958f8fc13d06e3165ec61cb2d41bd89e6dad4b2e82ca595c04ec92413d642616753a20b3662dd89eb2130b38de8a59971b8c13d64261676ae58b33a1c3c27abc752cdc7e91665c65f13d5e3a966a0484b32036b89e99418b34227459891a6c13d5e3a966ac1c8b3262f389e99418b348140598c17fc913d06e3166ac0c0b2f62cb827abc752cdf6c21667430313d5e3a966b7e3cb32c21189e99418b34dfa2598f122c13d5e3a966c39dcb324125c89e83718b361c6a5981134c84f578ea599a1682cc48d7627a65062cc98bd165ec61b04f578ea599d0e22cc60c3e27a65062ccb084965f8623213d06e316630600b2da26d89e83718b31e2465970162e13d06e3165f8624b2da27d89e6dad4b2ee2f8595f0d7c13d06e316604558b2e02d589e6dad4b2f42ba596212dc904f578ea59a00282cc7895e27a65062ccc8319660455704f578ea59a2f392cc904d627a65062ccdfc4966103bb213d06e316653f34b2e62b189e83718b3081de5973160c4f36d6a597d10b2cb28a6e09e83718b30e0a45976123c4f36d6a59800832cb409c649242795fd22ccb89b1654b3c313cafe9165d4310b28987b89e2ca64b2ce0025936ad8c13cafe9165ec598b295d5b89e2ca64b2da1ec593cd9cc913c030b965ec188b234eff82795fd22cd175b1657c15713cafe9166044d4b2a209389e2ca64b2e62305942f8cc13cafe91661c0c8b2ae22589e2ca64b2f20ce59490a8c913c030b9661bcb0b24db05909e57f48b2b1f205936af8c4f16532594aeae2c8d400e09e57f48b2be1b0593cdbdc4f16532595104a2c905b6e427806172c9e6ce963f91af13c030b9650be34b2090ffc27806172c905b7163f922f13bad261644a83cb1c412d827806172c937029641227f13bad26164633e8b1d0aa79209e57f48b2c425c5942facc4f2bfa4596514e2ca302af09e2ca64b2ae2265934ee0c4f1653259490c92c93702682795fd22cb409c9655c46b13c848f165844dcb29219182795fd22cb5878165684bf13c848f16590408b29820f909e2ca64b2ba210593b04fc4f16532594f1112c967e3e909e0185cb292152590abbec4f00c2e594f0f12c8f787e2775a4c2ca0855164438a3213c030b964b3f20b2157bd89dd6930b23de2058ee93bc13c030b964cc2dcb221c9189dd6930b24a0a458f4c4dc924,by decide +kernel⟩
theorem r4_88 : Covered 4 w4_88 := .branch w4_88 2 r4_89.cover r4_90.cover
def w4_91 := cut w4_87 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_91 : Block 4 w4_91 :=
  ⟨9,0x227ac84c2d24e421670c1a713cafe916848598b3158b5827ac84c2d036941669c73713d5e3a967ab900b34e19389eaf1d4b3922ea5999133c4f41b8c59bb14b2cc5835609eaf1d4b39e04c599f1b0c4f41b8c59c104f2cc889ce4827ac84c2d092c2966cc53713d5e3a967d9f90b36608f89eaf1d4b3a9c0a59a5159c4f41b8c59c6e802ccb89ae09eaf1d4b3b5626599d05ee484f2bfa459cee9d2cb7724e27806172cd971e9654adaf04f2bfa459da9882cbd830e27806172cdf5389657bb3f2113d64261697f9b8b3b530f89e57f48b4510b859a2a9dc13d642616876a88b37db0789eaf1d4b403c8c59bec7dc4f578ea59e07502cd175ae27abc752cf315e166a30ef904f590985a28c822ce533ae27abc752d068b5967295bb13d5e3a967c5c9cb35d1dfa42795fd22cf30981661bcaf13c030b96728d80b2d5dcb82795fd22cf8acc965daec386,by decide +kernel⟩
theorem r4_87 : Covered 4 w4_87 := .branch w4_87 1 r4_88 r4_91.cover
def w4_92 := cut w4_86 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_92 : Block 4 w4_92 :=
  ⟨4,0x227ac84c2d5c501168cbecb13d642616a052dcb3f630d89eb2130b493d2859c3273d04f5909800000012d24f49e27ac84c00000009676ae572,by decide +kernel⟩
theorem r4_86 : Covered 4 w4_86 := .branch w4_86 0 r4_87 r4_92.cover
def w4_93 := cut w4_85 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_93 : Block 4 w4_93 :=
  ⟨12,0x113d642616a2ce58b40553589eb2130b4a684059ca20ec4f590985a1b3c02cc8c446827ac84c2d512a41686ceff13d6426169aabb8b3c60d589eb2130b44e6bc59aac24c4f590985a32fb32cdb879f2427ac84c2d0d8dc16645a1b13cafe91678b174b2b1007827ac84c2ceb573965d4a9b13d5e3a966e9b48b2b1809827ac84c2cf183596607dcb13d5e3a9671b690b303ce189eaf1d4b3557485965a22d213cafe9166787fcb23f8ff89e57f48b35543e592cd44e113d64261689c54cb35543d89eb2130b465b4e59b6eece13cafe9167eb5c4b2e41b9827ac84c2cf794f9663a39313d5e3a9674c490b31cfc389eaf1d4b36e0e459724e4d04f5909859fb1872ccd780e27abc752cef8ab9666b7fb13d5e3a966f4670b2fd8a389eaf1d4b3863e45984ec7e484f2bfa459b6eed2cab013627806172ccd5fc164e6aab04f2bfa459c306a2cb1471627806172cd3760965192db2184f59098599e4032cac642627abc752cbdcbc164f168713d5e3a96607dccb285b8dc27abc752cafa00164f170713d06e3165443ecb23fcfb827abc752cb2d519650b79b13d06e31655dfd0b24ce9b9209eb2130b35584a5965aa2c4f578ea59884962ca4a89e27abc752cc74729657785313d06e316601bf4b29f713909eaf1d4b2d80e05949533c4f41b8c595de152c967a2609eaf1d4b2e4acc594fba9c4f41b8c59643602c99b3264909e57f48b2cb4465903699c4f00c2e59494132c736fa609e57f48b2e49ca592cec4c4f2bfa459561292c8845ae89e0185cb2ac04e58f4166c84f2bfa4592674e2c73739e2795fd22c967a2963b626784f00c2e59108b62c56e30e09e57f48b266cca59108d5c4f16532592538a2c7a0f2e09e57f48b27395a591709fc4f16532592ba272c7d52ce427806172c8ebb91635e95713c030b964047d8b176507a4827ac84c2cd877b965c959713d6426166dc3d0b2f130fc27abc752cca62f16590d7f13d06e31661ab28b2ac251827abc752ccd781165a9f5313d06e316633708b2b8be5909eaf1d4b2f13105956148c4f41b8c596a7d52c9ce56609eaf1d4b2fd9a6595c612c4f41b8c5970b742ca010f64827ac84c2cde90f165fb34b13d64261670c9d0b309e93c27abc752cd0869165c2dcf13d06e31664bf94b2c53cb827abc752cd38e716613ca713d5e3a966645d4b2edc7da27a0dc62ccc89a165a340f213d5e3a966078a8b2c540b89eaf1d4b309e945965bafe13d06e3165db8fcb28cd75827abc752cc401b165db91b13d328316603f30b2d1a49827abc752cc5876965e7d7313d32831661025cb2d7cc7909e83718b2fa06a595abdac4f41b8c596ef6f2ca654069242795fd22cbf629164e70b313cafe9165717ccb23aee389e57f48b2c53cc5923d8ce44f00c2e59628e32c808bae09e57f48b3160d65946639c4f2bfa45968d042c9516862795fd22cb77a7164fa3df13c594c965838dcb260e7f9227806172cb77251643789f213cafe91650087cb23af2389e2ca64b263fdc59011f5c13cafe916519aecb247b5989e2ca64b2709bc59078bac84f00c2e592a2d12c725dd627806172c83c5d963214fb13c030b96437aa4b19dab1c82795fd22ca6540964a8bc713c594c964fa3e0b21bd5182795fd22ca96b9964c1d7f13c594c965130f8b22877f909e0185cb26d5b258f19c0c4f00c2e59143c02c78cf062775a4c2c830dc9635526704f00c2e591a8022c7bfd0e2775a4c2c863271636ec0f24924,by decide +kernel⟩
theorem r4_85 : Covered 4 w4_85 := .branch w4_85 2 r4_86 r4_93.cover
def w4_94 := cut w4_84 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_94 : Block 4 w4_94 :=
  ⟨7,0x89eb213000000025a0186bc4f590985b111322d0144b627ac84c2d455b1167257e713d64261694c024b393c1189e57f48b4357365991082c44f590985aa1d042cf121ee27ac84c2d353679678b17313cafe9168c9df8b35481d8c227ac84c0000000968c74ef13d642600000004b465b4d89eb2130b57035c59fa541c4f590985a810912cfd6b862795fd22d24b279670a933113d642600000004b42324d89eb2130000000259da35ed86,by decide +kernel⟩
theorem r4_84 : Covered 4 w4_84 := .branch w4_84 1 r4_85 r4_94.cover
def w4_95 := cut w4_83 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_95 : Block 4 w4_95 :=
  ⟨2,0x113d642600000004b4e699b89eb213000000025aa2547e,by decide +kernel⟩
theorem r4_83 : Covered 4 w4_83 := .branch w4_83 0 r4_84 r4_95.cover
def w4_96 := cut w4_82 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_96 : Block 4 w4_96 :=
  ⟨13,0x227ac84c2e01ea69682d0fb13d642600000004b481eedc27ac84c2d916f29682b16b13d642616ac5228b32dbcd827ac84c2d592571665f63f13d6426168982d0b2babb389eb2130b3da0825923ab3d13d642616901dccb2f34cf89eb2130b40f8b859404c3d844f590985b529a92d203b9627ac84c2d712621673794b04f590985ae35282ce771e627ac84c2d2d05d166544c313d642616886bc0b2b81fda27ac84c2d39655166be95713d6426168eb07cb2edf11b0c27ac84c2d134541665fe0f13d6426167b50dcb2484f1827ac84c2d207bb966cfae713d642616820168b281933909eb2130b3679845924087c4f2bfa4597a2472c74e38609eb2130b2d8b3858ea050c4f59098597a6342c7c4ef709e57f48b28154858afb12c44f5909859cee3d2ca0551e2795fd22ccac8f9641b01f04f59098598835c2c837f7e27ac84c2ccae8a96454a2384f2bfa4595c6ec2c6681b6309eb2130b26528e58ea0ccc4f578ea59159f52c66785e27abc752c7c52e162bf403413d642616503268b1f14b789eaf1d4b247d4e58db9fdc4f578ea58ffdd42c5f4aae27abc752c83836963178bf9213cafe9163e277cb12545f89e0185cb1b720a5875698c13cafe91641bfc0b142fd189e0185cb1d40ec58845b6c84f2bfa458be9562c3ab89e27806172c50bf4960ebc0304f2bfa458cd22a2c42318e27806172c5810f961283b32413d64261653b1e0b20e0d989eaf1d4b263fc458ea16ec4f578ea590e2292c66914e27abc752c8a98316351513904f59098595c8e52c8a982e27abc752c9fed5163e159b13d5e3a96470c18b1b6f0189eaf1d4b24645458e28dee484f2bfa459152892c5810f627806172c7c2361624c53b04f2bfa459231ac2c5f46b627806172c832761628659f213cafe91636de04b12639789e0185cb17d1ae5858f4fc13cafe9163a657cb1433c989e0185cb1998265867a2ec92413d64261696a338b39e07189eb2130b443dec595c8e4c13d6426169cd338b3d284789eb2130b47605a597777ec84f5909859e92242cae375e2795fd22cd812a9648b6ef04f5909859a33662c918d5e27ac84c2cd8329964c357f84f2bfa459775812c74bb46227ac84c2d0144b965dd60313cafe916727824b27c35d827ac84c2cdeaef964f969b13d64261672883cb29750fc2795fd22cc8b439641432b184f59098596a1e72c91914e27abc752ca6c021641979b13d5e3a964a81c8b1d32bd89eaf1d4b261bbc58f0902e413d6426165dddfcb261bbb89eaf1d4b2b5de859142f5c4f578ea5937a702c7bbe4e27abc752c9f313163f96d39213cafe9164c3580b19982589e0185cb2283f458afe03c13cafe9164f969cb1b57b589e0185cb24373458bdf28c84f2bfa458f77ca2c57f40627806172c6d5ed961d863304f2bfa459052c52c5efd3627806172c74418962115c32413d6426166126d0b27cc4b89eaf1d4b2d04fc5921c96c4f578ea59451042c82962627abc752ca5d839642fbeb904f5909859918892ca5d83627abc752cba953964bcb3b13d5e3a965490c8b25e5dd89e83718b2881085912a55c13d5e3a96563214b26b98989e83718b29525659194d6c9213cafe91652ea20b1d106189e0185cb25e3a258cbcd9c13cafe916563014b1ec23389e0185cb27894458d971cc84f2bfa45912a562c65eabe27806172c7b08d1624977304f2bfa4591fe7e2c6cbcde27806172c81b4d16280b5b24924,by decide +kernel⟩
theorem r4_82 : Covered 4 w4_82 := .branch w4_82 2 r4_83 r4_96.cover
theorem r4_76 : Covered 4 w4_76 := .branch w4_76 0 r4_77 r4_82
theorem r4_58 : Covered 4 w4_58 := .branch w4_58 2 r4_59 r4_76
theorem r4_52 : Covered 4 w4_52 := .branch w4_52 0 r4_53 r4_58
theorem r4_36 : Covered 4 w4_36 := .branch w4_36 2 r4_37 r4_52
theorem r4_34 : Covered 4 w4_34 := .branch w4_34 2 r4_35.cover r4_36
theorem r4_2 : Covered 4 w4_2 := .branch w4_2 2 r4_3 r4_34
def w4_97 := cut w4_1 2 true
def w4_98 := cut w4_97 2 false
def w4_99 := cut w4_98 2 false
def w4_100 := cut w4_99 2 false
def w4_101 := cut w4_100 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_101 : Block 4 w4_101 :=
  ⟨10,0x2262a4422b41e4414b067a312cbea095609688a3636a38262a4422b916df94e16fc312cbea09589ec5ca4fa0f19098a9108a915cd251b655ec4c54884532919028538ab6262a44229c482e1444bbff912cbea094e16fc49f24a198262a4422a9b93814a076b7131522114f9294ca3fe93d8977ff84a6c67fa517a2cbc1315221150f0450a4c06eb8977ff84a778b7851dce96c912cbea0950e2a54a2ee0918965f504a6778d6506d1a4d244a1ad0c547d8e027c33a7e250d6862a94a5114182d7784a1ad0c527d079273cc00e248a3e128b859c935723bf04a1ad0c5336c1327ae17e6248a3e12918b251391d71f24131522115ec9e3ca8715298965f504ad7a89e5336c12c1315221160cd150a9b651b8965f504ae8782253dfb6cc84c54884558733a299de356262a4422ae9a8f94e4999384c54884548f62d295e66ee25dffe12a08a91148ed0a304c5488454deb1d298a93e625dffe12a311db14a554d3244b2fa8254db28e291bfc662597d4129f2770144d5d1f413152211586e5fca7c9dbf898a9108acc03585433758e1315221154a8540a6d2bd58977ff84a95e5d852eb359c1315221155c6898a77315b8977ff84a9f0858533d025c912cbea0955b7e2ca5cf9518965f504a8fc27c51ec48ad244a1ad0c55c4f1a2894446e250d6862b289bd1477b5c784a1ad0c53dfb6d2815fe16248a3e1297079e13c7b2ff04a1ad0c5478ab42874ed0e248a3e129c016293f8f7af2484c54884521fed02853bb1625dffe128ccf4c93e4f2fb04c54884528376b2889a97625dffe128ffa4f9400e5a7212cbea0945e8b309cf8cd98965f504a0072d44d623c6c4b2fa82506ea6826ed21672098a9108a5c534c517a91bc4bbffc252603762837533e098a9108a67ae6651dd508c4bbffc252bccde286a8d6e42597d4128ee74b93d7ce3712cbea0948ed0a49f92f95c2597d41286a8d7139353cb12cbea0944dc4689f93bf989546aa4a16728c4ebb845c921286b43141b46949ac1a2189435a189ebe71c4c43ba5d12451f093d70bf496418ef8250d686289aba41392f49f1286b43140bc9d09a6e93fa248a3e12815fe19307451721286b43139353cc964444789228f849a6e94048d2441c1286b4313aee118983d01989435a189e4a0664c94f4ee12451f09385be109602bf189228f849a0ce6649e1285d24131522114e506c8a4775798977ff84a62a4fa5137119c131522114f9aac4a52b7d38977ff84a6d2bd65194a71c84b2fa8252955352817939e2597d4129759ad1424159f84b2fa825194a722817c6462551aa928897a093c940cb04b2fa8251edf6928485eee2551aa928b700b93e27abf241315221150d4eb8a5d745f8977ff84a77315c51edf68c1315221151ff858a67ae398977ff84a80b876524319fc84b2fa82533d0262876936e2597d4129c568b94516ce384b2fa8252431a02876c82e2551aa928e26b913fa966b04b2fa8252942a528a30f8e2551aa9290bc7414119aef2484a1ad0c51ec48b2791baae250d68628769371385be0f449147c250e9da226827aae09435a18a524d7a4fe8baec4a1ad0c519a1682771ea1689228f84a32d50c4dd9884c84a1ad0c4f89eb026833996250d68627f52cd935cc793849147c24ee3d4325f8e96e248a3e126ed8ba12b69bdf41286b4314119af09bb62e789435a18a13c78e4e3e7d7e12451f093e7b4c0999ce8b89228f849d3addc4bbf58ed249,by decide +kernel⟩
def w4_102 := cut w4_100 0 true
def w4_103 := cut w4_102 2 false
def w4_104 := cut w4_103 0 false
def w4_105 := cut w4_104 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_105 : Block 4 w4_105 :=
  ⟨9,0x44ed5e6e573cd552b575566276af372ba7b4415b077af84e813b257122aa2b1959b609dabcdcaec37d456d4d47c4ed5e6e5773d7d2b73c64f09d02764ae6df685659a54c84e2dec856d4b7f2adb00062716f642b7cf5395776f1384e2dec85659a552adb0df626edf802b0de5d154e388f04e2dec8567f9dd2aeeec3626edf802b2113e95585af72413b579b95e16d20adf40e789dabcdcaf2eaa0570c44ce13a04ec95d6b62cacff3b98276af372bd45cd95c7916313b579b95ee78b0ae6013dc27409d92bbee2c15b85f8f13a04ec95d0648cad493f1a42716f642b8f14415811f2b138b7b215d05d34ac5487dc2716f642b524fc958126431376fc01599e304ab11ee182716f642b6456a158a98231376fc015a2fec8ab5f0d792426c59e12b3f958954e1cdb133b61f1580e644a974191826c59e12b023e5952eba13133b61f1562218ca878227889b16784ad907105588862c4ced87c564e2d12a85dcc609b16784ac9e29a550c996c4ced87c55d4aab2a47b166309b16784aac2d7c543c7e1c4d8b3c25588f712a3354df099db0f8aa1932e53bd33cc4ced87c548fd1c299eb996826c59e12ad7c361523f46f1362cf095754768a96ff25c2676c3e2aad29195048b93133b61f1537c8b4a728363a48276af372be568495d0648b13b579b95f6e0dcaea5bd3c27409d92bcfe2215c14ac313a04ec95d8fbe4ad915a7a09dabcdcafd7f765763ef8c4ed5e6e57fc39a2bba62af09d02764af81aec5727e78c4e813b257856052b75e4c6909c5bd90aec7a40564f14cc4e2dec857854272b57bbce26edf802ba4bd5959cbc7b2138b7b215baf264ac9e63589bb7e00ad5eef455d51d9c138b7b215c37dc0ace61e189bb7e00ada408455f9be6c904ed5e6e580c3d92bc2b026276af372c0e03d95f4443313aad9295ffa2b0af2b815909d02764afc202a5749b64c4e813b257a5e6d2b86fb7e8276af372c15cc395f8423313aad9296038c90af4bcd98276af372c1d78095fc31cb13aad9296076820af6ba61909d02764b000892576a99cc4e813b257c58592b979c06909c5bd90af4b91856d2041c4ddbf00576a5da2b4aeefe09c5bd90af8ace656f3a33c4ddbf00578a57c2b5bedb642716f642b979c095a57ed71376fc015bce8d0ac3ad7982716f642ba7c7995adfe471376fc015c515d4ac8050d92426c59e12b86c0195752aab133b61f15a53c8caab2dc7826c59e12b4aef01556948b133b61f15873db4a9bd639889b16784ae9e2cc561cf6cc4ced87c56d7fd02ad1a07e09b16784adb1d9c55a4290c4ced87c56617fc2a950a7e309b16784abf37ce555a6e9c4d3bc7055bcd5c2a6f916609b16784ac3ad7a557fd52c4d3bc7055e0e482a82a8be42676c3e2ad21489518c6eb133b61f154aa204a7cd561a09b16784ac8050e55a445fc4d3bc7056040152a95440609b16784acc3eda55c7c3ac4d3bc7056262ec2aa7649642676c3e2af519c152c04cf133b61f1553b24ca86a75b899db0f8aae42f0545b09de492,by decide +kernel⟩
def w4_106 := cut w4_104 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_106 : Block 4 w4_106 :=
  ⟨10,0x89dabcdcb2a6cf257a3bedc4e2dec858dade22b941d2e09dabcdcb3272ae57ec08fc4e2dec8591c7672bb902be4276af372c2128a95ca647b13b579b96194fe4ae9de9bc276af372be4a3015bb190713a04ec95e30de0ad5d1cf8276af372bf679f15c48aa713a04ec95ec1158ada96fd922716f642bf604815ab6acb138b7b215dcd8ccac64857a09dabcdcb10e8045773632c4ed5e6e58a85592bcb6faf09dabcdcb01f6405736fb3c4e813b257d36252b7cf53609dabcdcb063056575ad8ac4e813b257f590d2b8f143e489c5bd90b06127856f9030c4e2dec857b96c12b3f95869226c59e12c52492158baf4b1362cf095dc8160aa6e4df89b16784af701085603990c4ced87c573eb2a2ac399ce48276af372ce81849629bb1313b579b9657184cb061277a2716f642cad39f15ee020f04ed5e6e5a094b12c732c96276af372ccb6f3961c5cc344e2dec85994e912bfd2b864276af372c6441195ee5b0313b579b9639f220afb6177c276af372c2934515ee713f13b579b9605c3e0aefb8afa27409d92c0b69b15d05d3304ed5e6e58726612bedb2b6276af372c1bb4915e7f10f44e813b258372c82bb1e8fe489c5bd90b0e2e625740895c4e2dec857fbc0f2b641c3e8276af372c8315615fef03b13b579b9648ead0b0371bfc276af372c48bec15ff06d713b579b9615b6ecaf81aeba27409d92c2b4f495e1509b04ed5e6e58afb132c0df496276af372c3ab4c95f8405344e813b258752be2bd2e45e489c5bd90b15d744578452ec4e2dec8583a7552b86c0169226c59e12c8fe3c95b1248f1362cf095fe95c4ac9c5a1899db0f8af04e8055d351ec1362cf0960e4158ad29e45899db0f8af85194561b97ec92,by decide +kernel⟩
theorem r4_104 : Covered 4 w4_104 := .branch w4_104 1 r4_105.cover r4_106.cover
def w4_107 := cut w4_103 0 true
def w4_108 := cut w4_107 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_108 : Block 4 w4_108 :=
  ⟨11,0x227ac84c2dcfc9e16655f8713d642616f4d770b3a4429c27ac84c2d5cb25966540fb13d642616914ad8b23cb73827ac84c2d2312c9647d38713d6426166cf170b1c6e4389eb2130b2f2bd058a8558d13d642616746948b20685789eb2130b32f2ea58c8822d844f590985aefd1e2ce8d28e27ac84c2d3e76f1657184b04f590985a7dec22caeabde27ac84c2cf752316488b7f13d6426166d3bc0b1cf90fa27ac84c2d0562d96500d8b13d6426167459f8b20c557b0c27ac84c2cda2079647db1713d6426165e66f8b1519bb827ac84c2ce910a964fb8e713d64261665f54cb191f6f909eb2130b27d8a458a8afbc4f2bfa45903bc92c3682d609eb2130b207f2e586d41ac4f2bfa458c8dd32c18c156227ac84c2caeabe1632374b13cafe91648aa38b11b1d9827ac84c2c91731962372cf13cafe9163a090cb0a4d138c27ac84c2c5c80d161b524b13d5e3a9626d63cb063411827ac84c2c647dc161f6ac313d5e3a962ada6cb08461b909e57f48b0fb47257f5cc6c4f2bfa4588dcb42c0345a709e57f48b08461c57f5d3dc4f00c2e58246472bdcf15e09e57f48b0a50d8580692cc4f00c2e5834d172be568464827ac84c2c6c5de962374b313d5e3a962ed030b0e05e989eaf1d4b13b818585286bd04f5909858e842d2c4ee05e27abc752c656f316200d0713d5e3a962b5d44b0c544fa42795fd22c4edc99605c3df13cafe9162b5b5cb04eb2bc2795fd22c315141605c5bf13c030b96114110afb706d82795fd22c394239609d83b13c030b96153f44afd7f75924827ac84c2cf790c96575d9f13d6426166d4b5cb1d0859827ac84c2d05a1f965ec9cf13d6426167469b0b20d4c1909eb2130b2f610a58e8242c4f2bfa45940b212c56983e09eb2130b2640ea58ad6d6c4f590985940eff2c5e744709e57f48b20d0e85872660c44f590985997d902c83439e2795fd22caeed41632fb4704f59098594fa062c66154e27ac84c2caf0c71636cd0384f2bfa459240882c48bebe309eb2130b1ef21a58ad750c4f578ea58da42f2c47ff9e27abc752c5e781961ca11b413d64261641a984b179e0589eaf1d4b1d2dd2589f90fc4f578ea58cc3252c411676909e57f48b179d125837691c4f2bfa458cc2aa2c239f9709e57f48b10459e583770ac4f00c2e5864bc52bfe1cce09e57f48b123384584746bc4f00c2e58744232c061ec64827ac84c2c8ac1796330c9313d5e3a963e186cb15dd3389eaf1d4b1b677858919c1d04f5909859242792c6d9dde27abc752c838e4162f825b13d5e3a963a8334b141a4da42795fd22c6d9a09615b6eb13cafe9163a8144b1071df89e0185cb199c2a58663f0c84f2bfa458a0d272c2b71a627806172c41c78160701eb04f2bfa458afd012c33235e27806172c49518160ae61b24924,by decide +kernel⟩
def w4_109 := cut w4_107 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_109 : Block 4 w4_109 :=
  ⟨11,0x113d642616cb7138b222d8d89eb2130b6d0cce5955481e13d6426169088f0b221ec989eb2130b39652858976cbc13d6426167306d8b130ae589eb2130b266b22581e72dc4f590985954d002c2128a7089eb2130b4ff0ba5954cffc4f590985a09efc2c6e5d9e09eb2130b415cbe58dda9ac4f5909859755d82c329fc627ac84c2cca81f9621d0078613d6426164cf40cb03dce389eb2130b2aa9045842c68e13d6426162edddcb03d94189e57f48b0fdfc257e1a6ac13d6426161fce38afc3c1589e57f48b08552857a4a5ac44f5909858dda9b2c21549e2795fd22c50c711601797704f5909858a1c972c0310262795fd22c32cc215f2517f184f590985830f512bd2614627ac84c2c2163495edcc5384f2bfa457f41ed2bb3b7d62795fd22c0310295de83cf84f2bfa457b73152bb3bb6e27806172bcc53715ca812304f2bfa457c96322bbd0b3e27806172bd578715cf35532413d642616151704b00c4f389eaf1d4b06c4e857c9631c13d642616196d74b02fd9989eaf1d4b08f31657db585c84f2bfa45817e582bc638c62795fd22c14b7595e7a5c384f2bfa457db5862bc63c6627806172bde7f215d3da1f04f2bfa457ed1142bcf4f2e27806172be767915d86fa724904f590985975d6a2c32dae627ac84c2ccabf11621eddb84f5909858fef072c32cc1e2795fd22c6198c960a4ceb04f5909858c36d72c14b7562795fd22c43ccc95fb3cf7113d64261647d388b10f33189e57f48b1c7d5e584b92cc13d6426163909d0b0979c989e57f48b1515f8580fb1fc613d6426161db50cb052ebf89eaf1d4b0b19d457ed113c13d64261621eddcb07587189eaf1d4b0d392857fe8e3c84f2bfa4583abc32bd83ff62795fd22c25e7295f08b2784f2bfa457fe8e42bd8439e27806172bf031f95dcf5f304f2bfa4580fcf92be119fe27806172bf8de795e16d1f2413d6426162617f8b097ab789eaf1d4b0f5120580fcf8c13d6426162a3378b0b959989eaf1d4b1161c45820d59c84f2bfa4585ca562be9ceae2795fd22c36a0d95f934a384f2bfa45820d5a2be9d25e27806172c016d415e5d53f04f2bfa45831a092bf26cfe27806172c09de715ea2e6b24924,by decide +kernel⟩
theorem r4_107 : Covered 4 w4_107 := .branch w4_107 2 r4_108.cover r4_109.cover
theorem r4_103 : Covered 4 w4_103 := .branch w4_103 0 r4_104 r4_107
def w4_110 := cut w4_102 2 true
def w4_111 := cut w4_110 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_111 : Block 4 w4_111 :=
  ⟨10,0x113b579b960b5bd8acb6e2389c5bd90af5dc9e55d986dc13b579b961f2b2cad6721589c5bd90afff60c56334f6c84ed5e6e57083b62aed62de276af372b997ae15820cbb84ed5e6e5688ddd2acd272e27409d92b2452395564cc704ed5e6e56b46b42ae414b627409d92b3a4dd1561dee7244e2dec856b390b2a6b279e09dabcdcaeb959a5634948c4ed5e6e57856392b2ff6c709dabcdcadbde5855f4f77c4e813b2569f8bb2ada5ad609dabcdcae10eec5620bb9c4e813b256c97772af07236489c5bd90ae0f3165533883c91362cf095e0785ca9a617789b16784ac669ee53cdcd8c4d8b3c25688f5d2a1740ff209dabcdcb1900e4570798ac4e2dec8584c8f72b447ae609dabcdcb21f2805757a09c4e2dec8589597c2b6d48e64276af372bd68e695a2904313b579b95f4f6d4ad6723fc276af372b987df9592de3713a04ec95bc9880ac1815f8276af372bac41b159d4c9313a04ec95c69384ac6c58b922716f642babd051563222f04ed5e6e57f9a1c2b6df19e276af372c0f39715c0cde784ed5e6e577f1062b4ef55e27409d92ba09f41597d2df04ed5e6e57a4a5b2b62d28627409d92bb39b115a1dacf244e2dec857a3bee2b2f36262716f642b94c8f95785a67491362cf09606b408ab1248189b16784adb523a548ae68c4d8b3c257283a62a718a9f24276af372b044f31556535713a04ec95720a5ca9ad6f58276af372b1a8081561e58713a04ec957d3de0aa0bbbb909c5bd90ab0ef745453522c4e2dec855b4b5b2a41ac3f09c5bd90aa0bbbc54536bec4ddbf0054c4b8329e7b3ce09c5bd90aa67e585483728c4ddbf0054f33b62a0028d648276af372b302d8956d341b13a04ec95882ee8aa67e578276af372b4557c95783fdf13a04ec9592de38aac1f2f909c5bd90abc1c8e54b24a8c4e2dec8560c0b02a7015cf09c5bd90aac1f3054b264dc4ddbf005520af02a18122e09c5bd90ab19eaa54e0462c4ddbf00554d1632a2f71964909b16784aa671085349c2ec4d8b3c254b24a929a546fe2676c3e2a17dde14b130ef11362cf095632230a7588a189b16784aa19fdc53ad145c4ced87c548c26a29948c7e309b16784a86048c52c5284c4ced87c53ad14628dbf06e09b16784a8bdc6653297f9c4d8b3c2548c91529ad0137099db0f8a8167d6521fecfc904ed5e6e56b40182b06132627409d92b3a99295633d5304ed5e6e56dc53d2b1b23f627409d92b4ef56156dfa4b2138b7b2158d8b18aa19fdb89c5bd90acbe9705538c78e138b7b2156dfa4caa1a33589bb7e00aaf0e86548c914c138b7b215787610aa71c5389bb7e00ab4598054b931ec904ed5e6e5703a932b2fb3a627409d92b62d289578760f04ed5e6e572a0492b43c3a627409d92b763211582b1572138b7b215a1dad0aac711389c5bd90ad5d1d0558d451e138b7b21582b158aac747d89bb7e00ab9841254e4c84c138b7b2158cacdcab1ac1789bb7e00abe8e9a550f575c921362cf095785a68a9184d3899db0f8aac55a6540a6b3c1362cf09558e228a8167d5899db0f8a9c8b70538905bc44d8b3c2563242c2a722dbe2676c3e2ada904951913fb04d8b3c255b60012a3293be2676c3e2a9c39b94f9294b184d8b3c254b931f29c4b73e26c59e12a7264294edf1cf84ced87c546527829835a5e2676c3e29f288014a0ddab41362cf09543d5d8a7ca1ff89b16784aa71c4854114bde133b61f152eba14a6c8277899db0f8a878fc452e29a5d249,by decide +kernel⟩
def w4_112 := cut w4_110 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_112 : Block 4 w4_112 :=
  ⟨12,0x89eb2130b43e93c57dbf12c4f590985a687342c1797b709eb2130b25008e57db832c4f5909858ab2432bade58609eb2130b1580c4575ca51c4f590985805a1d2b6e3d6627ac84c2c175fb95c20ed7844f59098597430a2c175fb627ac84c2c7c6b915ec285b04f5909858f9bd12bd8bfce27ac84c2c2b6f695ccbd6f13d6426161f80b4aeb9599c309eb2130b00c21c56dce6dc4f59098582f2f72b84543f09eb2130af0f284569c7d9c4f5909857483a12b4e59b62795fd22b84469959711e3113d642615ec5fe8ad9151789eb2130aee51a856c8df1c4f2bfa457334852b446ee6309eb2130ae11510565c625c4f2bfa456c8df22b0dec362795fd22b396779576cc0713cafe915a23e38abe411dc827ac84c2b99b1f15a23e3713cafe915bd00d0ac91b4d89e57f48ad3dc1656089e5c4f2bfa456b48692b0f787724827ac84c2c2ba7f15ccd8f713d6426161f9d38aeba37fc27ac84c2bed35315bcf31713d642615e6f79cade806789e57f48aeba00656b46b3c44f5909858025752b8ef5ae27ac84c2be218495c788b313cafe915e16decadbde578c27ac84c2ba430115ad21a313d642615d74700ad93d5fc2795fd22b8f116959d348713cafe915b27ac0ac6a01f89e57f48adbe1ca564aceee413d642615dc65f0adbe1c989eb2130af0ba7856f3f0fe13cafe915d1d030ad3f85589e57f48ade7e2056605b0c4f2bfa457089332b3ad2e7249209eb2130b55bbbc587e74dc4f590985aef9d72c64ebbf09eb2130b37918e587e02cc4f590985942b082c00ba8609eb2130b2873525802574c4f5909858a42e22bc2b1c627ac84c2c64b1b15eb4733844f590985a012c42c64b1ae27ac84c2cc462a1613971304f590985989b352c27a14e27ac84c2c76d2a15f4f6d313d642616443d94aff3437c309eb2130b1494265785d3bc4f5909858c9d782bd6c6ff09eb2130b052924574708cc4f5909857eb8652ba3a05e2795fd22bd6b8d95c21dd7113d64261613d0a8af5ae3589e57f48b02352a576f277c13d6426160478a8aedebfb89e57f48afa861e5730fbec613d642615e67418ae1126589eb2130af5b1c0571cf57e13cafe915dbd7f8ad935df89e57f48ae39eb0568aaf8c4f2bfa457311812b4fbc57209eb2130af8219e5731180c4f5909857d44d82ba27daf09e57f48af2d06456f299fc4f2bfa45744fb62b79507e27806172b92ee395ad005f04f2bfa457589fc2b835b7e27806172b9cccf15b2129b24904f5909858ee1a62bea26be27ac84c2c88b6395fe853f84f5909858744672bea18762795fd22c1b87215e5928b04f5909858374812bcb418e2795fd22bfcfc195d620d7113d6426162615ccaff3f0589e57f48b0b6fde57bc73bc13d64261616ee50af795a389e57f48b03d942577f105c613d642615f9d408aeb13f789eb2130aff42a0576c057e13cafe915ef2b48ae350d389e57f48aed80b0571a8dac4f00c2e574d18a2b6e29e609e57f48aefe5a0572e257c4f00c2e576058f2b780ef64827ac84c2c064e515dfcb3f13d64261607b9c8af242d1c2795fd22bf0f0595d05de313cafe915e485a4ae82fd589e0185caee6b665703a92c13cafe915e930a4aea933789e0185caf0c3f65716f5fc92492,by decide +kernel⟩
theorem r4_110 : Covered 4 w4_110 := .branch w4_110 0 r4_111.cover r4_112.cover
theorem r4_102 : Covered 4 w4_102 := .branch w4_102 2 r4_103 r4_110
theorem r4_100 : Covered 4 w4_100 := .branch w4_100 0 r4_101.cover r4_102
def w4_113 := cut w4_99 2 true
def w4_114 := cut w4_113 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_114 : Block 4 w4_114 :=
  ⟨9,0x1131522114d776d09de47af8965f504a47f6804dc0c62c131522115109cdca009a9d8965f504a65834e4edc94fc84c548845128b5b26e24b0e262a4422803c9b13247dab44b2fa825004d4f25ac8386098a9108a43b5404ee09a5c4c548845088e4626dbdaa6262a442288285d939083f3912cbea094408aa4991182592250d686288ebd692d3d8971286b431484795098fd15fc250d686276e4a81235d98f1286b4313f8a2849438577c8262a4422a8a30294408aa312cbea0950158f09fc51418262a4422aea458147ada4b12cbea095332104a1a7c199098a9108a5fe0e24fe6c3fc4c54884517c2d927637b36262a44228f736493d1a46b912cbea0947ada4c9b42a118262a44229e6e6c9436139f13152211496fa649f820ff898a9108a58987850367dbe44b2fa8252c19e927520b7e489435a18a5e574a4d968b8c4a1ad0c53c0fa4274c62c709435a18a1a7c1a4b48469c4a1ad0c51b1b5226c16f5e248a3e1284f010131751af2484c548844e56b7025ad1da6262a4422770f8c92fd47a784b2fa824db7b55250e9e562597d41264503d9236fc8f4131522113d9ed7c99140f5898a91089fd05944d19269e12cbea093b1bd9c96aee1d8965f5049b4551c4a21024d21286b431322304c8f29ee189228f8496a9e92464815dc1286b431368542491ca9a189228f8498ee3fc47a4250c84a1ad0c4a2102523249346248a3e12472a6890e7e96304a1ad0c4b4d66223d2a476248a3e1250e10511453e972413152211418df009d8e9d18977ff849fab1ea4da2a8dc13152211436721c9e8dd7f8977ff84a09bda04e26b96c84b2fa824fc1080263ce01e2597d4127135cb92d3598712cbea093a9603897b5ac9c8262a44228a59a393f0591f12efff0943056989d4b01b8262a44228dbf07140db71712efff0944bfe509e3e4b190965f504a14e2ae4d85a29c4b2fa824f1f259263156e62597d4127c9e5f933945e7921286b4313a905c0943841389228f849b05bd848e5cb0c1286b4313e49434967639189228f849cf30044a0ed08c84a1ad0c4c62add247380ce248a3e1259d8e4919b774304a1ad0c4d623c725080cb6248a3e12621dd311eb1717249,by decide +kernel⟩
def w4_115 := cut w4_113 0 true
def w4_116 := cut w4_115 2 false
def w4_117 := cut w4_116 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_117 : Block 4 w4_117 :=
  ⟨10,0x2276af372b63ebe953403df138b7b21590ab0ca88e1618276af372b93c2f954e6303138b7b215a904d4a964c21909dabcdcab7f8f6544830ec4ed5e6e550627729dfaaee276af372a9d2b094fda2fb9138b7b2154e6304a66a3818276af372b117ea952ce34f13b579b955b5930a8592f589dabcdcab3eae054617cee44e2dec8559e88e29d223a6489b16784ac3f7a253321bbc4d8b3c254b2611290ed4fe26c59e12a8c95214a42eb3904ed5e6e5782f382acf446e2716f642b8097295464a8f04ed5e6e57da3952aff90d62716f642bad0b5955ee0c7213b579b95a076c0aa34b9789dabcdcaba060a54953f4c4ed5e6e55fff402a85276627409d92adf3a69531f89f244e2dec855ff21b2a07654e09dabcdcadb8f5a557cbbcc4ed5e6e562ea552a9db22627409d92af6ca1953e5a7704ed5e6e565c4792ab5b18627409d92b0dd18154a763b244e2dec8565b7122a3a61e6489b16784adb2330540ba88c4d8b3c2557b832297f838626c59e12aecc3714da2b839213b579b951fb568a77edbf89d02764a8759fa53357c0c13b579b952cfc58a7ed48989d02764a8e0c68536da9ac84e2dec8542c97b295550c62716f6429b6d4d9487c88f138b7b214e92a5ca4b292fc8276af372a73f4f950b2c1713a04ec95293470a74952d8276af372a8d6179518657713a04ec953607c8a7b4fe7909c5bd90a92a7ea531bc0ac4e2dec853da7f429491dc62716f642a0797714b27f23921362cf094e911d4a323c3389b16784a63781651050bad1362cf09503b2a8a40deef89b16784a7105365207b5ec4ced87c53002e028be16c6309b16784a524772510567ac4ced87c5207b5f27f4164e09b16784a60120a517c8bac4ced87c5277fc92831bdfe48276af372aa63ff1525562313a04ec954293b4a81e5db8276af372abe9211531fefb13a04ec954ed914a88577d909c5bd90a9f2d3c538829ac4e2dec85442bbf298048262716f642a3a95114cd7eb3904ed5e6e55acb322a7cc1ce27409d92ab5b18951d4a8704ed5e6e55db3022a94f97627409d92acd27315299f372138b7b215564cc8a7dff6589c5bd90a94cf9c536a3fbc4e2dec854d6b7b2a1126de26edf802a4a91214e758b32484d8b3c25474c3d293b9cf626c59e129f7fd9949dff23133b61f14da76d4a3dcd91889b16784a9ac9e852e2c8dc4d8b3c254535232971c7de2676c3e29e78089496fa63184d8b3c2536a3fc28f7666e2676c3e2971c7e1436721b04d8b3c253cf67a292e25fe2676c3e29a54701452cd1b249,by decide +kernel⟩
def w4_118 := cut w4_116 0 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_118 : Block 4 w4_118 :=
  ⟨11,0x44f5909858d38cc2b32b2ee27ac84c2c9642b15b25dbf84f5909857cf7b22aef38ce27ac84c2ba676e1577cec713d642615a5e52caab03df89eb2130ad921e6558c837e113d6426160af160ac888f789eb2130af55d7a5645156c4f5909856f97302adfe3d627ac84c2b9461c157c7bcb8613d642615a5fedcaab105789eb2130ad92ee0558ce83e13d64261584adb4aa2932189eb2130ab9fdb654d0d54d13d64261591455caa92e8189eb2130ac057ea5506276d84f59098558ce842a6877062795fd22aa4d32151224bf04f5909855c02d92a8320362795fd22abeaff151fb5672413d642615be76f8ab805b189eb2130ae525ac55f2560e13d6426159d9694aafa5a389eb2130ac68eb6553a560d13d642615a9a23cab5f8fb89eb2130acca288556d64bd84f5909855f25612a9d37a62795fd22ad7fd9153dd08f13cafe9155b5f90a967e2ba09eb2130ac46ca8556d7e3c4f2bfa455e17b92a9562be2795fd22acfb869539fa7b492413d642616605a24ae525ab89eb2130b3a49ac5784a31e13d64261620f958ad4b6e389eb2130b00968e56a688ec4f59098575703e2b117ea627ac84c2bc21b99594bd5f844f5909858d7f2b2bc21b9627ac84c2c2cc1215c0b69b04f59098585a6012b81d82e27ac84c2bd830515a076bf13d642615f6e0ccad5f621c309eb2130aeaedd85623653c4f590985784a322b29af3709eb2130adab49255e147bc4f5909856949e62af0bdc62795fd22b29a219567d5bf113d642615c0ec18ac2360589eb2130ad862e85611e47c4f2bfa456822a82ae81826309eb2130aca6bce559f70cc4f2bfa45611e482aae95662795fd22ae82531546b0bb413d642615a09140aba094b89e57f48ac8272a558e759c4f2bfa456000e42aa63fee9209eb2130af619b4568244fc4f5909857dbf132b580e0f09eb2130ae615f05641047c4f5909856f08222b209ca62795fd22b5800a957ffcff113d642615d72948acde8fb89eb2130ae39c42566f7d3c4f2bfa456dccbe2b1752a6309eb2130ad6038456000e3c4f2bfa4566f7d42adf549e2795fd22b175ff155f4907413d642615b739b8ac5d7fb89e57f48ad3966e55edc91c4f2bfa45645b2d2ad6598e2795fd22b2e313157104eb92492,by decide +kernel⟩
theorem r4_116 : Covered 4 w4_116 := .branch w4_116 0 r4_117.cover r4_118.cover
def w4_119 := cut w4_115 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_119 : Block 4 w4_119 :=
  ⟨10,0x113d642615d1393ca94ec4d89eb2130af5e5b0551dfbae13d6426158ca90ca831a9b89eb2130ab519f054198d7c4f59098551d9c429c5574e227ac84c2b504ed95245a7713d642615862b88a9244d789eb2130ab1ec7c54054e8c613d642615477eeca71613b89eb2130a8acefe52fb77dc4f59098549226c299d394f09eb2130a791f5852fb8e7c4f2bfa45381d832935971609eb2130a80b57e533a897c4f2bfa453bf0bf29559bc64827ac84c2ac7e2b15016afb13d64261533277ca6f053789eb2130aa0bc3453b4a18e13d642615104874a6f081b89e57f48a7f604c52e9f92c13d6426151ed820a76971f89e57f48a86b7f65327777c92413d642616053e98ab1f8ab89eb2130b0eccd855fcdece13d642615c28078aa0a41189eb2130ad07d445505e19c4f5909855fc7b32a3d8076227ac84c2bb776a155d063b13d642615baa830aae9bc789eb2130acca00454ebe6ac613d6426157f37b4a8f6c0f89eb2130aa7beb853efde6c4f590985574de42a14f23709eb2130a968d8053eff61c4f2bfa4546f48129b1db7609eb2130a9d890a5429fc5c4f2bfa454a79f729cf5dd64827ac84c2b32b2f153b121313d6426156aa7b4a8c56f389eb2130abbe76454de988c4f59098559bfd62a4d2df6c27ac84c2a917ca9518b3f313cafe91537b270a7b113d827ac84c2aac41615269d1b13cafe9154532b0a8224b5924909dabcdcaa38fc052fac31c4e2dec8548feff2934e43609dabcdcab1c7ea537770ac4e2dec855039e2297445664276af372a02a74949ab52b13b579b94de0a70a3b39cfa2716f6429bbb859451d58304ed5e6e547b00f2974cebe276af3729da50c9496ae8713b579b94fbf79ca53284dc89c5bd90a7de42251ca69fc91362cf0951e00f0a28935189b16784a5d115a501f0e9c4d8b3c25362400285345b7209dabcdcabf6a0c53ef210c4e2dec855728e229b11ffe09dabcdcacc79e25461f5fc4e2dec855dcde729eb85364276af372a75f3594d8d64713b579b950a791ca5ad0fb89dabcdca8c56f453128ebe44e2dec85461f602924278609dabcdcaab03e053d829fc4ed5e6e549a5bf29a6ad9e276af372a686aa94e1bc679138b7b2153403e0a5825319226c59e12aaa80094915c371362cf094f5c29ca2516b589b16784a88e16251a5b3ce484ed5e6e52ab37928a3d6be276af372974fc99462782f84e2dec8525aba2285a374e2716f6428e561c9408190b413b579b94c9dde0a39587189dabcdca6c76de520a5abe138b7b214b5a1f8a2736e789c5bd90a49155a50a7e9bd21362cf094729a809de9b1389b16784a4909e25014515c4d8b3c251b9bf627c0791ec26c59e12853f4e13bd4afb133b61f14053fa09b8bb6f826c59e128950e613e051ef133b61f142659189cad6df9209dabcdca73d77652d69efc4e813b25358c5d2924556609dabcdca7b113e5312a60c4e813b2539312c2942dc1e42716f6429a6ada146e6fd7138b7b214b061dca254397a09dabcdca8224b6534d72dc4e813b253cc2b72960c3b609dabcdca8912605387097c4e813b2540413d297e0e5642716f6429dfaaf148d2b17138b7b214bf072ca34e46f89c5bd90a66af8251e3c1ae484d8b3c252c1299284c596e26c59e1291a5631401e4d744d8b3c253351c1288beb4626c59e1295550c9422391761362cf09469c8e0a00fd5f899db0f8a23118a4ee1f18c1362cf09487c890a1127c7899db0f8a3253784f67b5ec924,by decide +kernel⟩
theorem r4_115 : Covered 4 w4_115 := .branch w4_115 2 r4_116 r4_119.cover
theorem r4_113 : Covered 4 w4_113 := .branch w4_113 0 r4_114.cover r4_115
theorem r4_99 : Covered 4 w4_99 := .branch w4_99 2 r4_100 r4_113
def w4_120 := cut w4_98 2 true
def w4_121 := cut w4_120 2 false
def w4_122 := cut w4_121 0 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_122 : Block 4 w4_122 :=
  ⟨8,0x1131522113bec418936d72f8965f5049b703044858ad4c1315221140d5fc0965a2ef8965f5049df96b049db91ec84c548844c78d8f237cde262597d4125968bc1163faa304c548844dc896524ef5d3e262a44226451f692228ae744b2fa824c87ec523971896489435a189b7e0d44588b36c4a1ad0c49db91f2153006e250d68625a0f5f9118819b904c5488451588c22643f6262597d4128149e812d07afb04c54884526597426e48b8e2597d41289f91813236f332131522113bfde64968a9b5898a91089b971ca49fcf61d12cbea0937245c8915b4618262a442280f8751324558f131522113bd362896a887fa2597d4127791ec128424e3244a1ad0c50145f924529606250d6862646de6917f20ab1286b431370318c8ef0607c9098a910893bf9024590d11c4b2fa82488a2ba2154a5b6098a9108968cdca472f2c0c4b2fa8249fcf622232d2ce4250d68623971898fe868b31286b43122b68c482feb4dc250d6862232d2d0f1de0e71286b4311801cd87cf616dc8262a442264944b922bac6712cbea092d511008c00e6b8262a442269798d92846d4f1315221137176e09572549c2597d412648fb592325eab12cbea092d68ed48ef8df7a4250d686250849c90ce0fd31286b4312d641c48c526fd89228f849435ca644cf929c84a1ad0c477c6fc219c93ee248a3e123149bf90156dff04a1ad0c48dbf24226847ce248a3e123ca7b89082df3f249,by decide +kernel⟩
def w4_123 := cut w4_121 0 true
def w4_124 := cut w4_123 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_124 : Block 4 w4_124 :=
  ⟨10,0x113d6426155b277ca5346e789eb2130abd40185325687e13d642615129f74a4062c389eb2130a771014516c19bd13d642615330184a5210db89eb2130a87855851fbdb8d84f59098532568828b6361e27ac84c29489941434fafb13d6426146d4050a07512189eb2130a3f860a508580ee413d642614eacf10a3f860989eb2130a6326f6516607dc4f590985241fea2867844627ac84c294338b1445c95f92413d642615989b48a75678789eb2130adac084542bd8be13d642615521e1ca6310f789eb2130a9755d6531937ac4f59098542b7da29430d2e227ac84c2adffbc94e6cfff13d6426154d0beca737e8989eb2130a94e0a4530afeac613d6426150af630a50ce2b89eb2130a737e8a51f28d3c4f5909852c98d728aeee9627ac84c2985abe9468cd37904f5909854a76272985abe627ac84c29edb18949e695f13d642615066360a5766a1c27ac84c29a5ea8949e6ee313cafe914c0e9e0a3ce633827ac84c29c584f14aed2d713cafe914d0d8b8a453b0d924909dabcdca6481a650d348ac4e2dec8528f2f6281ca33e09dabcdca753b085165602c4e2dec853172792866de864276af3728fdedc93e7fb37138b7b21459580c9e082678276af3729430d31433ad6713b579b947ca350a06db35a2716f6428f8f0913e75ddf244d8b3c2528361f2780cf6e26c59e128ae44713722593413b579b950a9b0ca3e3c2389c5bd90a733ae4515c88dc13b579b95297b50a4f1e9f89c5bd90a82ec7051e5d47c84ed5e6e530afeb28aec406276af37293cd2c143201ab44e2dec85278f502818832e09dabcdca7155d451e6da3c4ed5e6e52fb77e28a9cfe689c5bd90a5f586450beecfc91362cf094e1f4e4a05cdc389b16784a3cba904eff798c4d8b3c25269c8727c90b7724276af37286784493c11873138b7b2140db66c9b938ff8276af3728aeee993e77213138b7b2143201ac9cd0883909b167849f3aef04c8a3ecc4d8b3c250310662697002709b167849cd08844b466e4c4d8b3c24f00bd6269726662676c3e273362512fbebf32413b579b9468cd38a062b2b89dabcdca3ce6345079001e138b7b21454e7f49e017ab8276af372914ec3942fd08b13b579b949acb8ca20849dc2716f6428ece7413e4d8e721362cf0942fbb409b971c989b16784a28eac24e631bbe1362cf093e4d8e89b97ba3899db0f89df7b2c4c92896c1362cf09408190c9cc6d99899db0f89f1666a4d2f31ac924,by decide +kernel⟩
def w4_125 := cut w4_123 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_125 : Block 4 w4_125 :=
  ⟨8,0x227ac84c29a1527140d203f13d642614f55348a1ada71c27ac84c290747113bc9e5313d642614a97b44a070f3189eb2130a41a3ae4f9a0b5d84f5909850d6d392779616627ac84c281c89a936b0b3704f59098517318b27cd2b9627ac84c286bed713be931b13d6426140eeb8c9cb26f9a4827ac84c2a3134b945cc62b13d6426153a8894a413005c27ac84c299bcc59435cf2713d642614a84894a076c03a27ac84c29e1ddb945c02fb13d642614cbe2b8a1ad549b09eb2130a413006503bae2c4f590985170aec27cf1f0e27ac84c286b7d513bff483413d642614a68dd0a1adf5389eb2130a4077aa503c0d7c4f59098516c6c427d018be924276af37286acdd936ac3bb13b579b945c75f49cb0211c276af3727cd05b1341bb57138b7b213be6db098c07f98276af37281db01136db203138b7b213e768f49a25ef99226c59e1281c775931785631362cf093bfa864961d01da09dabcdca4106ce4efea18c4ed5e6e5298e4b27cf7bf709dabcdca1ad54a4e6016ec4e2dec8503b6eb26df83f609dabcdca2d83384f0311bc4e2dec850d348b273254d6489b16784a2d308e4dbcb82c4d8b3c25039468263c6c76909dabcdc9cb26fa4c60850c4e2dec84db6c812587c67e09dabcdc9dffa424d133f7c4e2dec84e6016f25e41a1e426c59e126df83f926e2fef1362cf092f20d1090b929d89b1678498f3f004921e30e413b579b93e80c609b7ea3b89c5bd909e062384c79f7fc13b579b940ea2449cc9ebd89c5bd909f3fd9c4d2515fc84d8b3c24e64a9b2597a22e26c59e1278209a12f804db84d8b3c24d2516024efe40626c59e126e4e4012a5a2c3924,by decide +kernel⟩
theorem r4_123 : Covered 4 w4_123 := .branch w4_123 2 r4_124.cover r4_125.cover
theorem r4_121 : Covered 4 w4_121 := .branch w4_121 0 r4_122.cover r4_123
def w4_126 := cut w4_120 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_126 : Block 4 w4_126 :=
  ⟨9,0x44f590984e956de2516a47627ac84c269d8ac122e2c7713d642612f6daf48e7ab11a09eb2130a017f564bdb6bcc4f590984dfff46253a949627ac84c275ed1112d1c87784f590984ca6b44248474b627ac84c26b544012787a6f9213b579b92f69d888e7914d89dabcdc94ea52645b9f9ed1362cf0929cd404885c52b8276af3726b4bf61242019313b579b930457288f2aceba26c59e12607ade118692b3213b579b92423a5c885dc4f89b167848f2acec40fdc5dc13b579b92787a708c3633d89dabcdc9565b9247033bae1362cf092536f48861d2979209eb2130a2cf5c64d6a87fc4f590984f746042608ae4e27ac84c28123601335094384f590984e272d325596e4627ac84c276e72c92df04df904f59098520c03e276e72c627ac84c295523193e2fb9384f5909850cdfed26c7e0ce27ac84c28b8a7513911cf784f590984f8bee526c8032e27ac84c2774708130f769304f59098503481027225d8627ac84c27ca136933e1ddf2484ed5e6e4edbc952558f296276af37266a12892536f4713b579b9363f068943b545c89b167849b1b34847e1b62c13b579b93e2b23498799eb89dabcdca066a484cf762fe13b579b93911cf895cbba789dabcdc9de4f2a4ba6a23e44d8b3c24ef02c72571ecc626c59e126d58779261e3bb484ed5e6e4b7c13823f14d2e276af37261eed2922e658384d8b3c24ae5dd42338160626c59e124c443b113dba13413b579b933e1de095cc3b589c5bd9098a09684988875c13b579b936b0b38974dca189c5bd909a0ddac4a4fc04c84d8b3c24c603fd241245be26c59e12587c6811aea14749213152211241574c81f6707898a9108955dfec430baa9e1315221118692b47c28957898a91088fc36c63fde7bae44a1ad0c47da9201e2c2a76098a910898735da44f3a61c4c548844da7b55241156862597d41262ce0511adbbab213152211261e3bc86eb0958965f50490455a241eb8f2c131522112c3a03c8a925178965f504936d73043d01a0c91286b4312c1877c83cb62d89435a1890b15aa3ebbd99d2131522110c3a53079bc0b9898a910889edd0a3c87668e1286b43107ae3cc73fa41b8262a442235d429107b12a312cbea091524a307d7cdd98262a442242e4a790f43adf12cbea091be6f148190589909435a1887a03423b674cfc4a1ad0c458fea91ecd996f09435a18855296e39080f7d24,by decide +kernel⟩
theorem r4_120 : Covered 4 w4_120 := .branch w4_120 2 r4_121 r4_126.cover
theorem r4_98 : Covered 4 w4_98 := .branch w4_98 2 r4_99 r4_120
def w4_127 := cut w4_97 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r4_127 : Block 4 w4_127 :=
  ⟨10,0x200000001d6e5518000000313d642611582d1483d06b5898a91087ce9ca63cdc54ec13d6426125ed4e486db2df89dabcdc8cd05c240ded24c13d642612d3e3c88cd1c9389eb213093b3c3444d2fb7c4f59098485d79e219a26be827ac84c268106192175e7713d642612e6a9988db231589eb2130945a91e454d0b6d213b579b92172b5c833783189dabcdc9458cee454c533c4ed5e6e48b8b1e21dc067e89b16784916e040421995ec84ed5e6e454d0b7202d104e276af37239eac490868dff1362cf0916e7e7c7faaddd924262a4422198e4a8f959887131522111ce88147aaeb6fc262a442207ee2f0ebc8c8f4a,by decide +kernel⟩
theorem r4_97 : Covered 4 w4_97 := .branch w4_97 2 r4_98 r4_127.cover
theorem r4_1 : Covered 4 w4_1 := .branch w4_1 2 r4_2 r4_97
theorem replay4 : Covered 4 (initial 4) := r4_1

end Cap

namespace Cap

lemma ordered_claim (u : ℝ) (hu : 61697/181416 ≤ u) (hu' : u ≤ d/2)
    (i j k : ℕ) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    Claim u i j k a b c := by
  intro _ _ _ ha hb hc h1 h2 h3 hp
  obtain ⟨hr,he⟩ := rootfacts a b c ha.1 hb.1 hc.1 hp
  have sum : angle a b c + angle b c a + angle c a b =
      Real.pi + 2 * small (a^2) (b^2) (c^2) (root a b c) :=
    excess _ _ _ _ (pow_pos ha.1 2) (pow_pos hb.1 2) (pow_pos hc.1 2)
      (sqcap a ha.1 ha.2) (sqcap b hb.1 hb.2) (sqcap c hc.1 hc.2) hr he
  rcases le_or_gt d a with h | h
  · have hm : Mark 0 false a u := by simp [Mark]
    exact label_all _ _ _ _ _ _ _ hu hu' sum
      (cover_tree _ _ _ _ _ _ _ (certified_leaf _ _ _ _ _ _ hm hp) _
        (begin_zero _ _ _ hab hbc hc.2 h) replay0)
  apply pole_cases _ _ _ _ _ _ _ hu hu' h hbc h1 h2 h3 sum
  intro m atB hm hd hbb ht
  have hw := begin_short _ _ _ _ _ _ hm hab hbc hc.2 ha.1 h hd hbb ht
  refine cover_tree _ _ _ _ _ _ _ (certified_leaf _ _ _ _ _ _ ht hp) _ hw ?_
  rcases hm with rfl | rfl | rfl | rfl
  · exact replay1
  · exact replay2
  · exact replay3
  · exact replay4

end Cap

theorem OMA.solution : OMA.R_oeis_a084829_R1_H2_R1_H2_R1.H2 := by
  change ∀ u : ℝ, 61697/181416 ≤ u → u ≤ Cap.d/2 →
    ∀ (i j k : ℕ) (a b c : ℝ), Cap.Claim u i j k a b c
  intro u hu hu'
  exact Cap.labels_ordered u (Cap.ordered_claim u hu hu')
