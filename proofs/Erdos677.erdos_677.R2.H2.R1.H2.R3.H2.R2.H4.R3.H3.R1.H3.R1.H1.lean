import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Basic
-- Credit: @KoukiHama
/-
Proof of the simultaneous tangent divisor bounds for the ratio-four branch of Erdos 677.
The auxiliary polynomial argument follows Wang, Erdos 677 Partial Results (44),(48)-(49).
The projective variable is the folded direction from Julsgaard, aiXiv 2612.03214, section 10.
We work at three simple points and one double point. The exact tangent identity ties
the three common divisors together. The upper bounds for two of them give a lower
bound for the third. The proof does not use a continued fraction computation.
-/

/-
A tangent to the length-seven product curve. This file contains no height assumption.
All integer parameters are signed. In applications h = gcd(X,Y), t = (bX-aY)/h.
-/
namespace SevenTangent

def F (z : ℤ) : ℤ := z^7 - 14*z^5 + 49*z^3 - 36*z
def c (a b : ℤ) : ℤ := a^2 + a*b + b^2
def U (a z X : ℤ) : ℤ := z*X^2 - 7*a^2
def L (a b z p q : ℤ) : ℤ := (4*z-7*a^2)*p - (4*z-7*b^2)*q
def K (a b : ℤ) : ℤ := a^7*b*(4*(b^2-a^2))^3
def J (a z : ℤ) : ℤ := z^7 -14*a^2*z^5+49*a^4*z^3-36*a^6*z

set_option maxHeartbeats 1800000 in
theorem scale (a X : ℤ) : J a (a*X) = a^7 * F X := by
  unfold J F
  ring

set_option maxHeartbeats 1800000 in
theorem tangent (a b X : ℤ) :
    J a (b*X) - a^6*b*F X =
    b*(b^2-a^2)*X^3*U a (c a b) X*U a (c a (-b)) X := by
  unfold J F U c
  ring

set_option maxHeartbeats 1800000 in
theorem hit {a b X Y : ℤ} (e : a * F Y = b * F X) :
    b*X-a*Y ∣ b*(b^2-a^2)*X^3*U a (c a b) X*U a (c a (-b)) X := by
  have u : a*Y ≡ b*X [ZMOD b*X-a*Y] := Int.modEq_iff_dvd.mpr (dvd_refl _)
  have j : J a (a*Y) ≡ J a (b*X) [ZMOD b*X-a*Y] :=
    (((u.pow 7).sub ((u.pow 5).mul_left _)).add ((u.pow 3).mul_left _)).sub (u.mul_left _)
  rw [← tangent, mul_assoc (a^6) b (F X), ← e, show a^6*(a*F Y) = J a (a*Y) from by rw [scale]; ring]
  exact Int.modEq_iff_dvd.mp j

set_option maxHeartbeats 1800000 in
theorem folded {a b X Y p q g : ℤ} (eq : g*q = X^2-4) (ep : g*p = Y^2-4) (z : ℤ) :
    a^2*g*L a b z p q ≡ 4*(b^2-a^2)*U a z X [ZMOD b*X-a*Y] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(4*z-7*a^2)*(b*X+a*Y), ?_⟩
  unfold L U
  linear_combination a^2*(4*z-7*b^2)*eq - a^2*(4*z-7*a^2)*ep

set_option maxHeartbeats 1800000 in
theorem middle {a b X Y p q g : ℤ} (eq : g*q = X^2-4) (ep : g*p = Y^2-4) :
    a^2*g*(p-q) ≡ (b^2-a^2)*X^2 [ZMOD b*X-a*Y] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨b*X+a*Y, ?_⟩
  linear_combination a^2*eq - a^2*ep

set_option maxHeartbeats 1800000 in
theorem removeG {a b X Y p q g : ℤ} (eq : g*q = X^2-4) (ep : g*p = Y^2-4) :
    g*(a^2*p-b^2*q) ≡ 4*(b^2-a^2) [ZMOD b*X-a*Y] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨b*X+a*Y, ?_⟩
  linear_combination b^2*eq - a^2*ep

end SevenTangent

namespace SevenTangent

def G (x d : ℤ) : ℤ := Int.gcd x d

set_option maxHeartbeats 1800000 in
theorem keep {d x : ℤ} (hx : d ∣ x) (y : ℤ) : d ∣ x*y := by
  obtain ⟨z,rfl⟩ := hx
  exact ⟨z*y, mul_assoc _ _ _⟩

set_option maxHeartbeats 1800000 in
theorem extract {d x y : ℤ} (hy : d ∣ x*y) : d ∣ G x d * y := by
  unfold G
  rw [Int.gcd_eq_gcd_ab, add_mul]
  apply Int.dvd_add
  · rw [mul_right_comm]
    exact keep hy _
  · exact keep (Int.dvd_mul_right _ _) _

set_option maxHeartbeats 1800000 in
theorem beforeCancel {a b X Y g p q : ℤ}
    (e : a * F Y = b * F X) (eq : g*q = X^2-4) (ep : g*p = Y^2-4) :
    b*X-a*Y ∣ X * (a^6*b*(4*(b^2-a^2))^3 *
      ((p-q)*L a b (c a b) p q*L a b (c a (-b)) p q)) := by
  have v := (((middle (a:=a) (b:=b) eq ep).mul (folded eq ep (c a b))).mul
    (folded eq ep (c a (-b)))).mul_left (b*X)
  have w := v.dvd_iff.mpr (by
    convert keep (hit e) (16*(b^2-a^2)^2) using 1; ring)
  have r := ((removeG (a:=a) (b:=b) eq ep).pow 3).mul_left
    (X*(a^6*b*((p-q)*L a b (c a b) p q*L a b (c a (-b)) p q)))
  convert r.dvd_iff.mp (by
    convert keep w ((a^2*p-b^2*q)^3) using 1; ring) using 1; ring

set_option maxHeartbeats 1800000 in
theorem cancelCentre {a b X Y t V : ℤ}
    (hr : G X Y ≠ 0) (ht : G X Y*t = b*X-a*Y)
    (he : b*X-a*Y ∣ X*V) : t ∣ a*V := by
  have hf : b*X-a*Y ∣ Y*(a*V) := by
    convert Int.dvd_sub (keep he b) (Int.dvd_mul_right (b*X-a*Y) V) using 1; ring
  have hd : b*X-a*Y ∣ G X Y*(a*V) := by
    unfold G
    rw [Int.gcd_eq_gcd_ab, add_mul]
    apply Int.dvd_add
    · convert keep he (Int.gcdA X Y*a) using 1; ring
    · convert keep hf (Int.gcdB X Y) using 1; ring
  rw [← ht] at hd
  exact (mul_dvd_mul_iff_left hr).mp hd

set_option maxHeartbeats 1800000 in
theorem triple {t u v w k : ℤ} (h : t ∣ k*(u*v*w)) :
    t ∣ k*(G u t*G v t*G w t) := by
  have h1 := extract (x:=u) (y:=v*w*k) (d:=t) (by convert h using 1; ring)
  have h2 := extract (x:=v) (y:=w*k*G u t) (d:=t) (by convert h1 using 1; ring)
  have h3 := extract (x:=w) (y:=k*G u t*G v t) (d:=t) (by convert h2 using 1; ring)
  convert h3 using 1; ring

/- Necessary condition for all ratios. No divisibility by an unknown large gcd remains. -/
set_option maxHeartbeats 1800000 in
theorem transfer {a b X Y g p q t : ℤ}
    (e : a * F Y = b * F X) (eq : g*q = X^2-4) (ep : g*p = Y^2-4)
    (hr : G X Y ≠ 0) (ht : G X Y*t = b*X-a*Y) :
    t ∣ K a b*(G (p-q) t*G (L a b (c a b) p q) t*G (L a b (c a (-b)) p q) t) := by
  apply triple
  unfold K
  convert cancelCentre hr ht (beforeCancel e eq ep) using 1; ring


end SevenTangent

namespace SevenTangent

set_option maxHeartbeats 1800000 in
theorem both {d a b k : ℤ} (ha : d ∣ k*a) (hb : d ∣ k*b) : d ∣ k*G a b := by
  unfold G
  rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
  exact Int.dvd_add (keep ha _) (keep hb _)

set_option maxHeartbeats 1800000 in
theorem gl (x y : ℤ) : G x y ∣ x := Int.gcd_dvd_left _ _
set_option maxHeartbeats 1800000 in
theorem gr (x y : ℤ) : G x y ∣ y := Int.gcd_dvd_right _ _

set_option maxHeartbeats 1800000 in
theorem fromCong {d m x y : ℤ} (dx : d ∣ x) (dm : d ∣ m)
    (h : x ≡ y [ZMOD m]) : d ∣ y := by
  have hz := Int.dvd_trans dm (Int.modEq_iff_dvd.mp h)
  simpa only [sub_add_cancel] using Int.dvd_add hz dx

set_option maxHeartbeats 1800000 in
theorem overLine {a b X Y z t : ℤ} (ht : G X Y*t = b*X-a*Y) :
    G z t ∣ b*X-a*Y := by
  rw [← ht,mul_comm]
  exact keep (gr z t) _

set_option maxHeartbeats 1800000 in
theorem folded' {a b X Y p q g : ℤ} (eq : g*q = X^2-4) (ep : g*p = Y^2-4) (z : ℤ) :
    b^2*g*L a b z p q ≡ 4*(b^2-a^2)*U b z Y [ZMOD b*X-a*Y] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(4*z-7*b^2)*(b*X+a*Y), ?_⟩
  unfold L U
  linear_combination b^2*(4*z-7*b^2)*eq - b^2*(4*z-7*a^2)*ep

set_option maxHeartbeats 1800000 in
theorem upperWings {a b X Y g p q t : ℤ}
    (eq : g*q = X^2-4) (ep : g*p = Y^2-4)
    (ht : G X Y*t = b*X-a*Y) (z : ℤ) :
    G (L a b z p q) t ∣ 4*(b^2-a^2)*G (U a z X) (U b z Y) := by
  apply both
  · apply fromCong _ (overLine ht) (folded eq ep z)
    rw [mul_comm]
    exact keep (gl _ _) _
  · apply fromCong _ (overLine ht) (folded' eq ep z)
    rw [mul_comm]
    exact keep (gl _ _) _

set_option maxHeartbeats 1800000 in
theorem centreDiv {a b X Y k d : ℤ} (ht : d ∣ b*X-a*Y) (hx : d ∣ k*X) :
    d ∣ k*a*G X Y := by
  apply both
  · convert keep hx a using 1; ring
  · convert Int.dvd_sub (keep hx b) (keep ht k) using 1; ring

set_option maxHeartbeats 1800000 in
theorem upperZero {a b X Y g p q t : ℤ}
    (eq : g*q = X^2-4) (ep : g*p = Y^2-4) (ht : G X Y*t = b*X-a*Y) :
    G (p-q) t ∣ (b^2-a^2)*a^2*G X Y^2 := by
  have u := overLine (z:=p-q) ht
  have v := fromCong (by rw [mul_comm]; exact keep (gl _ _) _) u (middle eq ep)
  have w := centreDiv (k:=(b^2-a^2)*X) u (by convert v using 1; ring)
  convert centreDiv (k:=(b^2-a^2)*a*G X Y) u (by convert w using 1; ring) using 1; ring

set_option maxHeartbeats 1800000 in
theorem detDvd {d A B C D p q : ℤ} (cop : G p q = 1)
    (e : d ∣ A*p+B*q) (f : d ∣ C*p+D*q) : d ∣ A*D-B*C := by
  rw [← mul_one (A*D-B*C), ← cop]
  apply both
  · convert Int.dvd_sub (keep e D) (keep f B) using 1; ring
  · convert Int.dvd_sub (keep f A) (keep e C) using 1; ring

set_option maxHeartbeats 1800000 in
theorem disjointZero {a b p q : ℤ} (cop : G p q = 1) (z t : ℤ) :
    G (G (p-q) t) (G (L a b z p q) t) ∣ 7*(b^2-a^2) := by
  let d := G (G (p-q) t) (G (L a b z p q) t)
  have e : d ∣ p-q := Int.dvd_trans (gl _ _) (gl _ _)
  have f : d ∣ L a b z p q := Int.dvd_trans (gr _ _) (gl _ _)
  convert detDvd (d:=d) (A:=1) (B:= -1) (C:=4*z-7*a^2) (D:= -(4*z-7*b^2)) cop
    (by convert e using 1; ring) (by unfold L at f; convert f using 1; ring) using 1; ring

set_option maxHeartbeats 1800000 in
theorem disjointWings {a b p q : ℤ} (cop : G p q = 1) (t : ℤ) :
    G (G (L a b (c a b) p q) t) (G (L a b (c a (-b)) p q) t) ∣ 56*a*b*(b^2-a^2) := by
  let u := c a b
  let v := c a (-b)
  let d := G (G (L a b u p q) t) (G (L a b v p q) t)
  have e : d ∣ L a b u p q := Int.dvd_trans (gl _ _) (gl _ _)
  have f : d ∣ L a b v p q := Int.dvd_trans (gr _ _) (gl _ _)
  convert detDvd (d:=d) (A:=4*u-7*a^2) (B:= -(4*u-7*b^2))
    (C:=4*v-7*a^2) (D:= -(4*v-7*b^2)) cop
    (by unfold L at e; convert e using 1; ring) (by unfold L at f; convert f using 1; ring)
    using 1
  unfold u v c
  ring

end SevenTangent

/-
# Both heights of the folded septics for length seven

The first construction uses a band of vanishing rows, giving an upper bound
on the reduced denominator of W/Z. The second construction keeps a rectangle
of the product of an auxiliary polynomial with the defining equation. Its
evaluation is divisible by a high power of the common factor. The total degree
at the origin starts at two. This controls the common factor in the other
direction. Both arguments use the same nonsingular matrix on the leading form.

Background: Julsgaard, aiXiv 2612.03214, section 10,
and Wang, Erdős 677 Partial Results, equations (48)-(49) and section 6.6.
The only numerical inputs here are integer inequalities checked in Lean.
The primitive rational obstruction is a separate remaining step.
-/

/-
A height estimate for every one of the 22 folded septic equations.
Adapted from the verified center proof by @KoukiHama in PR 414713.
For the change of variable and the auxiliary polynomial see Julsgaard section 10
and Wang section 6.6, with a different matrix bound and new parameters.
Here Z=X^2-4 and W=Y^2-4, with no upper cutoff on either of them.
-/

namespace FoldHeight
open Finset Matrix

/- A twisted cyclic matrix for the degree seven leading form. A prime
   with exponent two or four in b certifies that it is nonsingular. -/
def slot (k j : Fin 7) : Fin 7 :=
  ⟨if k.val ≤ j.val then j.val - k.val else j.val + 7 - k.val, by split <;> omega⟩

def rot (a b : ℤ) (C : Fin 7 → ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun k j => (if k.val ≤ j.val then b else a) * C (slot k j)

set_option maxHeartbeats 1800000 in
theorem slot_surj (i j : Fin 7) : ∃ k, slot k j = i := by
  let k : Fin 7 := ⟨if i.val ≤ j.val then j.val-i.val else j.val+7-i.val, by split <;> omega⟩
  refine ⟨k, Fin.ext ?_⟩
  simp only [slot, k]
  split_ifs <;> omega

set_option maxHeartbeats 1800000 in
theorem leastWt (C : Fin 7 → ℤ) (h : C ≠ 0) (w : Fin 7 → ℕ) :
    ∃ i, C i ≠ 0 ∧ ∀ j, C j ≠ 0 → w i ≤ w j := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp h
  change C l ≠ 0 at hl
  let s := univ.filter fun i => C i ≠ 0
  obtain ⟨i,hi,hw⟩ := exists_min_image s w ⟨l, mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => hw j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

set_option maxHeartbeats 1800000 in
theorem singleMin {p : ℕ} [Fact p.Prime] (v : Fin 7 → ℤ) (j : Fin 7)
    (hj : v j ≠ 0)
    (hh : ∀ i, i ≠ j → v i ≠ 0 → padicValInt p (v j) < padicValInt p (v i)) :
    ∑ i, v i ≠ 0 := by
  intro eq
  let D := (p:ℤ) ^ (padicValInt p (v j) + 1)
  have hd : D ∣ (∑ i ∈ univ.erase j, v i) := by
    refine Finset.dvd_sum fun i hi => ?_
    unfold D
    rw [padicValInt_dvd_iff]
    by_cases he : v i = 0
    · exact Or.inl he
    · exact Or.inr (hh i (mem_erase.mp hi).1 he)
  have hz : D ∣ v j := by
    have hf := sum_erase_add _ v (mem_univ j)
    rw [eq] at hf
    apply (dvd_add_right hd).mp
    rw [hf]
    exact dvd_zero D
  exact (Nat.not_succ_le_self _) (((padicValInt_dvd_iff _ _).mp hz).resolve_left hj)

def wc (p t : ℕ) (C : Fin 7 → ℤ) (i : Fin 7) :=
  7 * padicValInt p (C i) + t * (6-i.val)

def wz (p t : ℕ) (z : Fin 7 → ℤ) (j : Fin 7) :=
  7 * padicValInt p (z j) + t * j.val

set_option maxHeartbeats 1800000 in
theorem rot_term {p t : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (va : padicValInt p a = 0) (vb : padicValInt p b = t)
    (ht : t = 2 ∨ t = 4)
    {C z : Fin 7 → ℤ} (k j : Fin 7) (hc : C (slot k j) ≠ 0) (hz : z j ≠ 0) :
    7*padicValInt p (rot a b C k j * z j) + t * k.val =
      wc p t C (slot k j) + wz p t z j + t := by
  simp only [rot, Matrix.of_apply, wc, wz]
  have hw : (if k.val ≤ j.val then b else a) ≠ 0 := by split <;> assumption
  rw [padicValInt.mul (mul_ne_zero hw hc) hz, padicValInt.mul hw hc]
  have ix : (slot k j).val = (if k.val ≤ j.val then j.val-k.val else j.val+7-k.val) := rfl
  split_ifs at * <;> rcases ht with rfl|rfl <;> omega

set_option maxHeartbeats 1000000 in
theorem rot_regular {p t : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (va : padicValInt p a = 0) (vb : padicValInt p b = t)
    (ht : t = 2 ∨ t = 4)
    {C : Fin 7 → ℤ} (hc : C ≠ 0) : (rot a b C).det ≠ 0 := by
  intro hd
  obtain ⟨z,hz,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi,hmin⟩ := leastWt C hc (wc p t C)
  obtain ⟨j,hj,hmin'⟩ := leastWt z hz (wz p t z)
  obtain ⟨k,hk⟩ := slot_surj i j
  subst i
  have hav : ∀ l, rot a b C k l * z l ≠ 0 ↔ C (slot k l) ≠ 0 ∧ z l ≠ 0 := by
    intro l
    simp only [rot, Matrix.of_apply, mul_ne_zero_iff]
    split <;> simp [ha,hb]
  have hn := singleMin (p:=p) (fun l => rot a b C k l * z l) j ((hav j).mpr ⟨hi,hj⟩)
  refine hn ?_ (congrFun he k)
  intro l hlj hne
  obtain ⟨hu,hv⟩ := (hav l).mp hne
  have hlt : wz p t z j < wz p t z l := by
    apply lt_of_le_of_ne (hmin' l hv)
    unfold wz
    rcases ht with rfl | rfl <;> omega
  have e1 := rot_term ha hb va vb ht k j hi hj
  have e2 := rot_term ha hb va vb ht k l hu hv
  have e3 := hmin (slot k l) hu
  omega

end FoldHeight

namespace FoldHeight
open Finset Matrix

set_option maxHeartbeats 1800000 in
theorem sumBound {α : Type} (s : Finset α) (f : α → ℤ) (B : ℤ)
    (hb : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ (s.card:ℤ)*B := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, B := Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1800000 in
theorem detBound (A : Matrix (Fin 6) (Fin 6) ℤ)
    {B : ℤ} (h : ∀ i j, |A i j| ≤ B) : |A.det| ≤ 720*B^6 := by
  rw [Matrix.det_apply']
  have hprod (σ : Equiv.Perm (Fin 6)) : |∏ i, A (σ i) i| ≤ B^6 := by
    rw [abs_prod]
    calc
      _ ≤ ∏ _ : Fin 6, B := Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h _ _)
      _ = _ := by simp
  have cnt : ((Finset.univ : Finset (Equiv.Perm (Fin 6))).card:ℤ) = 720 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← cnt]
  apply sumBound
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using hprod σ

set_option maxHeartbeats 1800000 in
theorem adjBound (A : Matrix (Fin 7) (Fin 7) ℤ)
    {B : ℤ} (h : ∀ i j, |A i j| ≤ B) (i j : Fin 7) :
    |A.adjugate i j| ≤ 720*B^6 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow]
  simpa using detBound (A.submatrix j.succAbove i.succAbove) (fun _ _ => h _ _)

set_option maxHeartbeats 1800000 in
theorem matrixLower (A : Matrix (Fin 7) (Fin 7) ℤ) (z : Fin 7 → ℤ)
    {B W : ℤ} (ha : ∀ i j, |A i j| ≤ B) (hd : A.det ≠ 0)
    (hz : ∀ i, |(A *ᵥ z) i| ≤ W) : z 0 ≤ 7*(720*B^6*W) := by
  have eq : (A.adjugate *ᵥ (A *ᵥ z)) 0 = A.det * z 0 := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  calc
    _ ≤ |z 0| := le_abs_self _
    _ ≤ |A.det| * |z 0| :=
      le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr hd; omega)
    _ = |(A.adjugate *ᵥ (A *ᵥ z)) 0| := by rw [eq, abs_mul]
    _ ≤ _ := by
      rw [mulVec, dotProduct]
      have hcard : ((univ : Finset (Fin 7)).card : ℤ) = 7 := by simp
      conv_rhs => lhs; rw [← hcard]
      refine sumBound _ _ _ (fun i hi => ?_)
      rw [abs_mul]
      exact mul_le_mul (adjBound _ ha _ _) (hz i) (abs_nonneg _) (by positivity)

end FoldHeight

namespace FoldHeight
open Finset Matrix

def mon (x y : ℤ) (j : Fin 7) := x^j.val*y^(6-j.val)

set_option maxHeartbeats 1800000 in
theorem rot_zero (a b x y : ℤ) (C : Fin 7 → ℤ) :
    (rot a b C *ᵥ mon x y) 0 = b * (∑ j, C j * mon x y j) := by
  simp only [mulVec, dotProduct, rot, Matrix.of_apply, Fin.val_zero, Nat.zero_le, if_true,
    mul_sum, mul_assoc]
  apply sum_congr rfl
  intro j _
  have e : slot 0 j = j := by ext; simp [slot]
  rw [e]

set_option maxHeartbeats 1800000 in
theorem rot_next (a b x y : ℤ) (C : Fin 7 → ℤ) (k : Fin 6) :
    y * (rot a b C *ᵥ mon x y) k.succ =
      x * (rot a b C *ᵥ mon x y) k.castSucc +
        (a*y^7-b*x^7)*C ⟨6-k.val,by omega⟩ := by
  have eq (j : Fin 6) : rot a b C k.succ j.succ = rot a b C k.castSucc j.castSucc := by
    have hs : slot k.succ j.succ = slot k.castSucc j.castSucc := by
      apply Fin.ext
      simp only [slot,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> omega
    simp only [rot, Matrix.of_apply, hs, Fin.val_succ, Fin.val_castSucc, Nat.add_le_add_iff_right]
  have h₁ : rot a b C k.succ 0 = a * C ⟨6-k.val, by omega⟩ := by
    have hsl : slot k.succ 0 = ⟨6-k.val, by omega⟩ := by
      apply Fin.ext
      simp only [slot,Fin.val_succ,Fin.val_zero]
      split_ifs <;> omega
    simp [rot,hsl]
  have h₂ : rot a b C k.castSucc (Fin.last 6) = b * C ⟨6-k.val, by omega⟩ := by
    have hsl : slot k.castSucc (Fin.last 6) = ⟨6-k.val,by omega⟩ := by
      apply Fin.ext
      simp only [slot,Fin.val_castSucc,Fin.val_last]
      split_ifs <;> omega
    simp only [rot, Matrix.of_apply,hsl,Fin.val_last,Fin.val_castSucc,if_pos (by omega : k.val ≤ 6)]
  have mid (j : Fin 6) : y * (rot a b C k.succ j.succ * mon x y j.succ) =
      x * (rot a b C k.castSucc j.castSucc * mon x y j.castSucc) := by
    rw [eq]
    simp only [mon, Fin.val_succ, Fin.val_castSucc]
    rw [show 6-j.val=6-(j.val+1)+1 by omega, pow_succ x, pow_succ y]
    ring
  change y * (∑ j, rot a b C k.succ j * mon x y j) =
    x * (∑ j, rot a b C k.castSucc j * mon x y j) + _
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => rot a b C k.castSucc j * mon x y j),
      h₁,h₂, mul_add,mul_add, Finset.mul_sum, Finset.mul_sum]
  simp_rw [mid]
  rw [show mon x y 0 = y^6 by simp [mon], show mon x y (Fin.last 6) = x^6 by simp [mon]]
  ring

set_option maxHeartbeats 1800000 in
theorem rot_control {a b x y B L E : ℤ} (hx : 0 < x) (hy : x ≤ y)
    (_hB : 0 ≤ B) (_hL : 0 ≤ L) (hE : 0 ≤ E) {C : Fin 7 → ℤ}
    (hc : ∀ j, |C j| ≤ B) (he : |a*y^7-b*x^7| ≤ E * y)
    (hp : |b * (∑ j, C j * mon x y j)| ≤ L) :
    ∀ k, |(rot a b C *ᵥ mon x y) k| ≤ L + (k.val:ℤ)*E*B := by
  intro k
  induction k using Fin.induction with
  | zero => simpa only [rot_zero, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] using hp
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le hx hy)
    calc
      _ = |y * (rot a b C *ᵥ mon x y) i.succ| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hx hy)]
      _ ≤ |x * (rot a b C *ᵥ mon x y) i.castSucc| + |(a*y^7-b*x^7) * C ⟨6-i.val,by omega⟩| := by
        rw [rot_next]; exact abs_add_le _ _
      _ ≤ y * (L + ((i.castSucc.val:ℕ):ℤ)*E*B) + (E*y)*B := by
        rw [abs_mul, abs_mul, abs_of_pos hx]
        exact add_le_add (mul_le_mul hy ih (abs_nonneg _) (by omega))
          (mul_le_mul he (hc _) (abs_nonneg _) (mul_nonneg hE (by omega)))
      _ = _ := by simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

end FoldHeight

namespace FoldHeight
open Finset

/- Reverse exponents: the pair (i,j) stands for X^(N-1-i) Y^(N-1-j). -/
def tri (N : ℕ) : Finset (ℕ × ℕ) := (range N).biUnion fun i => antidiagonal i

set_option maxHeartbeats 1800000 in
theorem mem_tri {N i j : ℕ} : (i,j) ∈ tri N ↔ i+j < N := by
  simp [tri]

set_option maxHeartbeats 1800000 in
theorem tri_size (N : ℕ) : (tri N).card = N*(N+1)/2 := by
  have he : (tri N).card = ∑ i ∈ range N, (i+1) := by
    unfold tri
    rw [card_biUnion]
    · exact sum_congr rfl (fun i _ => Finset.Nat.card_antidiagonal i)
    intro i _ j _ h
    rw [Function.onFun, disjoint_left]
    rintro ⟨u,v⟩ hi hj
    exact h ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  rw [he]
  clear he
  have hx : 2*(∑ i ∈ range N, (i+1)) = N*(N+1) := by
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  omega

def band (N L : ℕ) : Finset (ℕ × ℕ) := tri N \ tri L

set_option maxHeartbeats 1800000 in
theorem mem_band {N L i j : ℕ} : (i,j) ∈ band N L ↔ L ≤ i+j ∧ i+j < N := by
  simp [band, mem_tri, and_comm]

set_option maxHeartbeats 1800000 in
theorem card_band {N L : ℕ} (h : L ≤ N) :
    (band N L).card = N*(N+1)/2 - L*(L+1)/2 := by
  have hs : tri L ⊆ tri N := by
    rintro ⟨i,j⟩ h'
    exact mem_tri.mpr (lt_of_lt_of_le (mem_tri.mp h') h)
  rw [band, card_sdiff_of_subset hs, tri_size, tri_size]

abbrev Table := ℕ → ℕ → ℤ

def sh (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  f (i+7) - 42 * f (i+5) - 44 * f (i+4) + 465 * f (i+3) + 900 * f (i+2)

def row (a b : ℤ) (T : Table) (i j : ℕ) : ℤ :=
  a * sh (T i) j - b * sh (fun u => T u j) i

set_option maxHeartbeats 1800000 in
theorem sh_bound {f : ℕ → ℤ} {B : ℤ} (h : ∀ j, |f j| ≤ B) (i : ℕ) :
    |sh f i| ≤ 1452 * B := by
  have e2 := abs_le.mp (h (i+2))
  have e4 := abs_le.mp (h (i+4))
  have e3 := abs_le.mp (h (i+3))
  have e5 := abs_le.mp (h (i+5))
  have e7 := abs_le.mp (h (i+7))
  unfold sh
  apply abs_le.mpr
  constructor <;> omega

set_option maxHeartbeats 1800000 in
theorem row_bound {a b B : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    {T : Table} (hT : ∀ i j, |T i j| ≤ B) (i j : ℕ) :
    |row a b T i j| ≤ 6000000 * B := by
  have hB := (abs_nonneg _).trans (hT 0 0)
  unfold row
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ a*(1452*B) + b*(1452*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sh_bound (hT i) j) ha.le)
        (mul_le_mul_of_nonneg_left (sh_bound (fun u => hT u j) i) hb.le)
    _ ≤ 6000000 * B := by nlinarith [mul_le_mul_of_nonneg_right hab hB]

def digit (r : ℤ) (d : ℕ) : ℕ := (r+6000000*(2:ℤ)^d).toNat

set_option maxHeartbeats 1800000 in
theorem digit_lt {d : ℕ} {r : ℤ} (h : |r| ≤ 6000000 * 2^d) :
    digit r d < 2^(d+24) := by
  rw [pow_add]
  have hc : ((2:ℤ)^d:ℤ) = (↑((2:ℕ)^d) : ℤ) := by norm_cast
  rw [hc] at h
  have hlim := (le_abs_self r).trans h
  have hp : 0 < (2:ℕ)^d := by positivity
  unfold digit
  rw [hc]
  norm_num
  omega

end FoldHeight

namespace FoldHeight
open Finset

def extendT {N L B : ℕ} (u : ↥(band N L) → Fin (B+1)) : Table :=
  fun i j => if h : (i,j) ∈ band N L then (u ⟨(i,j),h⟩).val else 0

set_option maxHeartbeats 1800000 in
theorem extend_bounds {N L B : ℕ} (u : ↥(band N L) → Fin (B+1)) (i j : ℕ) :
    0 ≤ extendT u i j ∧ extendT u i j ≤ (B:ℤ) := by
  unfold extendT
  split
  · rename_i h
    have h' := (u ⟨(i,j),h⟩).isLt
    omega
  · omega

set_option maxHeartbeats 1800000 in
theorem tall {n m d : ℕ} (hm : 0 < m) (hs : (d+24)*n ≤ d*m) :
    (2^(d+24):ℕ)^n < (2^d+1)^m := by
  calc
    _ = (2:ℕ)^((d+24)*n) := (pow_mul _ _ _).symm
    _ ≤ 2^(d*m) := Nat.pow_le_pow_right (by decide) hs
    _ = (2^d)^m := pow_mul _ _ _
    _ < (2^d+1)^m := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hm.ne'

def matrixCode {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (N s d : ℕ) (u : ↥(band N (s+5)) → Fin (2^d+1))
    (r : ↥(band (N-2) (s-2))) : Fin (2^(d+24)) :=
  ⟨digit (row a b (extendT u) r.val.1 r.val.2) d, digit_lt (row_bound ha hb hab (by
      intro i j
      obtain ⟨h₀,h₁⟩ := extend_bounds u i j
      rw [abs_of_nonneg h₀]
      exact_mod_cast h₁) _ _)⟩

set_option maxHeartbeats 1800000 in
theorem row_sub (a b : ℤ) (T S : Table) (i j : ℕ) :
    row a b (fun x y => T x y - S x y) i j = row a b T i j - row a b S i j := by
  unfold row sh
  ring

structure Good (a b : ℤ) (N s d : ℕ) (T : Table) : Prop where
  small : ∀ i j, |T i j| ≤ 2^d
  supp : ∀ i j, T i j ≠ 0 → s+5 ≤ i+j ∧ i+j < N
  nonzero : ∃ i j, T i j ≠ 0
  vanish : ∀ i j, row a b T i j = 0

set_option maxHeartbeats 1500000 in
theorem kernel_exists {N s d : ℕ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (hn : 0 < (band N (s+5)).card)
    (hs : (d+24)*(band (N-2) (s-2)).card ≤ d*(band N (s+5)).card) :
    ∃ T, Good a b N s d T := by
  obtain ⟨u,v,huv,heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (matrixCode ha hb hab N s d) (by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact tall hn hs)
  let T : Table := fun i j => extendT u i j - extendT v i j
  have hsupp (i j : ℕ) (h : T i j ≠ 0) : s+5 ≤ i+j ∧ i+j < N := by
    by_contra hm
    have hw := mt mem_band.mp hm
    simp only [T, extendT, dif_neg hw, sub_self, ne_eq, not_true_eq_false] at h
  refine ⟨T, ?_, hsupp, ?_, ?_⟩
  · intro i j
    obtain ⟨hu,hu'⟩ := extend_bounds u i j
    obtain ⟨hv,hv'⟩ := extend_bounds v i j
    have ec : ((↑((2:ℕ)^d)):ℤ) = 2^d := by norm_cast
    change |extendT u i j - extendT v i j| ≤ _
    rw [← ec,abs_le]
    omega
  · obtain ⟨⟨⟨i,j⟩,h⟩,hne⟩ := Function.ne_iff.mp huv
    refine ⟨i,j,?_⟩
    simp only [T, extendT, dif_pos h, ne_eq, sub_eq_zero, Nat.cast_inj]
    exact fun h' => hne (Fin.ext h')
  · intro i j
    by_cases hm : (i,j) ∈ band (N-2) (s-2)
    · have hh := congrArg Fin.val (congrFun heq ⟨(i,j), hm⟩)
      change digit (row a b (extendT u) i j) d = digit (row a b (extendT v) i j) d at hh
      have lim (w : ↥(band N (s+5)) → Fin (2^d+1)) :
          |row a b (extendT w) i j| ≤ 6000000 * 2^d := by
        refine row_bound ha hb hab ?_ i j
        intro x y
        obtain ⟨hw,hw'⟩ := extend_bounds w x y
        rw [abs_of_nonneg hw]
        exact_mod_cast hw'
      have l₁ := (abs_le.mp (lim u)).1
      have l₂ := (abs_le.mp (lim v)).1
      unfold T
      rw [row_sub]
      unfold digit at hh
      omega
    · rw [mem_band] at hm
      have hx (k : ℕ) (h₁ : 2 ≤ k) (h₂ : k ≤ 7) : T (i+k) j = 0 := by
        by_contra h; have := hsupp _ _ h; omega
      have hy (k : ℕ) (h₁ : 2 ≤ k) (h₂ : k ≤ 7) : T i (j+k) = 0 := by
        by_contra h; have := hsupp _ _ h; omega
      simp [row, sh, hx 2, hx 3, hx 4, hx 5, hx 7, hy 2, hy 3, hy 4, hy 5, hy 7]

end FoldHeight

namespace FoldHeight
open Finset

def valRow (N : ℕ) (f : ℕ → ℤ) (x : ℤ) : ℤ :=
  ∑ i ∈ range N, f i * x^(N-1-i)

def pol (x : ℤ) := x^7 - 42*x^5 - 44*x^4 + 465*x^3 + 900*x^2

def smulRow (N : ℕ) (T : Table) (x y : ℤ) :=
  ∑ i ∈ range N, valRow N (T i) y * x^(N-1-i)

def flipT (T : Table) : Table := fun i j => T j i

def cut (N r : ℕ) (T : Table) (x y : ℤ) : ℤ :=
  ∑ i ∈ range N, valRow r (T i) y * x^(N-1-i)

def part (N : ℕ) (T : Table) (x y : ℤ) : ℤ :=
  cut N 7 T x y - 42 * cut N 5 T x y - 44 * cut N 4 T x y + 465 * cut N 3 T x y + 900 * cut N 2 T x y

def stepT (T : Table) : Table := fun i j => sh (T i) j

set_option maxHeartbeats 1800000 in
theorem valRow_end (N : ℕ) (f : ℕ → ℤ) (x : ℤ) :
    valRow (N+1) f x = x * valRow N f x + f N := by
  unfold valRow
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [show N-i=N-1-i+1 by omega,pow_succ]
  ring

set_option maxHeartbeats 1800000 in
theorem valRow_step (N : ℕ) (f : ℕ → ℤ) (x : ℤ) (h : f N = 0) :
    x * valRow N f x = x^N * f 0 + valRow N (fun i => f (i+1)) x := by
  have hs := valRow_end N f x
  rw [h,add_zero] at hs
  rw [← hs]
  unfold valRow
  rw [sum_range_succ', add_comm]
  congr 1
  · simp [mul_comm]
  · refine sum_congr rfl ?_
    intro i _
    rw [show N+1-1-(i+1)=N-1-i by omega]

set_option maxHeartbeats 1800000 in
theorem split_row (N r : ℕ) (f : ℕ → ℤ) (y : ℤ) (h : ∀ i, N ≤ i → f i = 0) :
    y^r * valRow N f y =
      y^N * valRow r f y + valRow N (fun i => f (i+r)) y := by
  induction r with
  | zero => simp [valRow]
  | succ r ih =>
    have hw := valRow_step N (fun i => f (i+r)) y (h _ (by omega))
    simp only [Nat.add_assoc, Nat.add_comm 1] at hw
    rw [pow_succ',mul_assoc,ih,valRow_end,mul_add,hw]
    ring

set_option maxHeartbeats 1800000 in
theorem split_pol (N : ℕ) (f : ℕ → ℤ) (y : ℤ) (h : ∀ i, N ≤ i → f i = 0) :
    pol y * valRow N f y =
      y^N * (valRow 7 f y - 42*valRow 5 f y - 44*valRow 4 f y + 465*valRow 3 f y + 900*valRow 2 f y) +
      valRow N (sh f) y := by
  have hh : valRow N (sh f) y =
      valRow N (fun i => f (i+7)) y - 42 * valRow N (fun i => f (i+5)) y -
      44 * valRow N (fun i => f (i+4)) y + 465 * valRow N (fun i => f (i+3)) y +
      900 * valRow N (fun i => f (i+2)) y := by
    simp only [valRow, sh, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [pol,hh]
  linear_combination split_row N 7 f y h - 42 * split_row N 5 f y h -
    44 * split_row N 4 f y h + 465 * split_row N 3 f y h + 900 * split_row N 2 f y h

set_option maxHeartbeats 1800000 in
theorem split_T (N : ℕ) (T : Table) (x y : ℤ) (h : ∀ i j, N ≤ j → T i j = 0) :
    pol y * smulRow N T x y =
    y^N * part N T x y + smulRow N (stepT T) x y := by
  unfold stepT
  simp only [smulRow, part, cut, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination x^(N-1-i) * split_pol N (T i) y (h i)

set_option maxHeartbeats 1800000 in
theorem smul_flip (N : ℕ) (T : Table) (x y : ℤ) :
    smulRow N (flipT T) y x = smulRow N T x y := by
  simp only [smulRow, valRow, flipT, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1800000 in
theorem relation {N s d : ℕ} {a b : ℤ} {T : Table} (ht : Good a b N s d T)
    (x y : ℤ) (eq : a * pol y = b * pol x) :
    y^N * (a * part N T x y) = x^N * (b * part N (flipT T) y x) := by
  have hy := split_T N T x y (by
    intro i j h; by_contra hn; have := ht.supp _ _ hn; omega)
  have hx := split_T N (flipT T) y x (by
    intro i j h; unfold flipT; by_contra hn;have := ht.supp _ _ hn; omega)
  rw [smul_flip] at hx
  have ec : a * smulRow N (stepT T) x y = b * smulRow N (stepT (flipT T)) y x := by
    rw [← smul_flip N (stepT (flipT T)) y x]
    unfold stepT flipT
    simp only [smulRow, valRow, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e := ht.vanish i j
    unfold row at e
    linear_combination x^(N-1-i) * y^(N-1-j) * e
  linear_combination (smulRow N T x y) * eq - a * hy + b * hx - ec

end FoldHeight

namespace FoldHeight
open Finset

def lead (T : Table) (l : ℕ) (v : Fin 7) := T (l-v.val) v.val

set_option maxHeartbeats 1800000 in
theorem leading_row {N s d : ℕ} {a b : ℤ} (ha : 0 < a)
    {T : Table} (ht : Good a b N s d T) (hs : 1 ≤ s) :
    ∃ l, s+5 ≤ l ∧ l < N ∧ 6 ≤ l ∧
      (∀ i j, i+j < l → T i j = 0) ∧ lead T l ≠ 0 := by
  classical
  have hex : ∃ l, ∃ v, ∃ u, u+v=l ∧ T u v ≠ 0 := by
    obtain ⟨i,j,h⟩ := ht.nonzero
    exact ⟨i+j,j,i,rfl,h⟩
  let l := Nat.find hex
  have hv : ∃ v, ∃ u, u+v=l ∧ T u v ≠ 0 := Nat.find_spec hex
  let v := Nat.find hv
  obtain ⟨u,he,hn⟩ := show ∃ u, u+v=l ∧ T u v ≠ 0 from Nat.find_spec hv
  have lo (i j : ℕ) (hij : i+j < l) : T i j = 0 := by
    by_contra h
    exact Nat.find_min hex hij ⟨j,i,rfl,h⟩
  have hv7 : v < 7 := by
    by_contra! h
    let w := v - 7
    have hw : w + 7 = v := by unfold w; omega
    have vz : T (u+7) w = 0 := by
      by_contra h'
      have hwl : w < v := by omega
      exact Nat.find_min hv hwl ⟨u+7,by omega,h'⟩
    have eq := ht.vanish u w
    unfold row sh at eq
    simp only [hw, vz, lo u (w+5) (by omega), lo u (w+3) (by omega),
      lo u (w+4) (by omega), lo u (w+2) (by omega), lo (u+5) w (by omega), lo (u+3) w (by omega),
      lo (u+4) w (by omega), lo (u+2) w (by omega), mul_zero, sub_zero, add_zero] at eq
    exact (mul_ne_zero ha.ne' hn) eq
  have lb := ht.supp _ _ hn
  refine ⟨l,by omega,by omega,by omega,lo,?_⟩
  intro heq
  have h0 := congrFun heq ⟨v,hv7⟩
  change T (l-v) v = 0 at h0
  rw [show l-v=u by omega] at h0
  exact hn h0

set_option maxHeartbeats 1800000 in
theorem cut_bound {T : Table} {N r m : ℕ} {B x y : ℤ}
    (hb : 0 ≤ B) (hx : 0 < x) (hxy : x ≤ y)
    (ht : ∀ i j, |T i j| ≤ B)
    (deg : ∀ i j, i < N → j < r → T i j ≠ 0 → N-1-i+(r-1-j) ≤ m) :
    |cut N r T x y| ≤ (N:ℤ) * (r * (B * y^m)) := by
  have hy : 1 ≤ y := by omega
  have aux (i : ℕ) (hi : i ∈ range N) :
      |valRow r (T i) y * x^(N-1-i)| ≤ (r:ℤ) * (B * y^m) := by
    rw [valRow, sum_mul]
    have e := sumBound (range r) (fun j => T i j * y^(r-1-j) * x^(N-1-i)) (B*y^m)
    rw [card_range] at e
    apply e
    intro j hj
    by_cases hz : T i j = 0
    · rw [hz,zero_mul,zero_mul,abs_zero]
      exact mul_nonneg hb (pow_nonneg (by omega) _)
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hx, abs_of_pos (lt_of_lt_of_le hx hxy)]
    calc
      _ ≤ B * y^(r-1-j) * y^(N-1-i) := by
        gcongr
        exact ht i j
      _ = B * y^(N-1-i+(r-1-j)) := by rw [pow_add]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hy (deg i j (mem_range.mp hi) (mem_range.mp hj) hz)) hb
  unfold cut
  simpa only [card_range] using sumBound (range N)
    (fun i => valRow r (T i) y * x^(N-1-i)) (r * (B * y^m)) aux

set_option maxHeartbeats 1800000 in
theorem part_bound {N s d : ℕ} {a b x y : ℤ} (hx : 0 < x) (hxy : x ≤ y)
    {T : Table} (ht : Good a b N s d T) :
    |part N T x y| ≤ 11000 * N * (2:ℤ)^d * y^(N-s) := by
  have hi (r : ℕ) (hr : r ≤ 7) :=
    cut_bound (N:=N) (r:=r) (m:=N-s) (by positivity : (0:ℤ) ≤ 2^d)
      hx hxy ht.small (by
        intro i j hin hjr h
        have := ht.supp i j h
        omega)
  have e7 := abs_le.mp (hi 7 (by decide))
  have e5 := abs_le.mp (hi 5 (by decide))
  have e3 := abs_le.mp (hi 3 (by decide))
  have e2 := abs_le.mp (hi 2 (by decide))
  have e4 := abs_le.mp (hi 4 (by decide))
  have hy : 0 < y := by omega
  have hh : 0 ≤ (N:ℤ)*2^d*y^(N-s) := by positivity
  unfold part
  rw [abs_le]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at e7 e5 e4 e3 e2
  constructor <;> linarith only [e7.1,e7.2,e5.1,e5.2,e3.1,e3.2,e2.1,e2.2,e4.1,e4.2,hh]

end FoldHeight

namespace FoldHeight
open Finset

def diagT (T : Table) (l : ℕ) : Table := fun i j => if i+j=l then T i j else 0
def remT (T : Table) (l : ℕ) : Table := fun i j => if i+j=l then 0 else T i j

set_option maxHeartbeats 1800000 in
theorem cut_add (N r l : ℕ) (T : Table) (x y : ℤ) :
    cut N r T x y = cut N r (diagT T l) x y + cut N r (remT T l) x y := by
  simp only [cut, valRow, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold diagT remT
  split <;> simp

set_option maxHeartbeats 1800000 in
theorem cut_lead {N l : ℕ} (hl : l < N) (h₆ : 6 ≤ l) (T : Table) (x y : ℤ) :
    cut N 7 (diagT T l) x y = x^(N-1-l)*(∑ j, lead T l j * mon x y j) := by
  simp only [cut, valRow, sum_mul]
  rw [sum_comm]
  have eq : (∑ j, lead T l j * mon x y j) =
      ∑ j ∈ range 7, T (l-j) j * (x^j*y^(6-j)) := by
    exact Fin.sum_univ_eq_sum_range (fun j => T (l-j) j * (x^j*y^(6-j))) 7
  rw [eq, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [sum_eq_single_of_mem (l-j) (mem_range.mpr (by omega))]
  · rw [diagT,if_pos (by omega), show N-1-(l-j)=N-1-l+j by omega, pow_add]
    change T (l-j) j * y^(6-j) * (x^(N-1-l) * x^j) = _
    ring
  · intro i _ h
    rw [diagT,if_neg (by omega),zero_mul,zero_mul]

set_option maxHeartbeats 700000 in
theorem head_ineq {N s d l : ℕ} {a b x y : ℤ} (hx : 0 < x) (hy : x ≤ y)
    {T : Table} (ht : Good a b N s d T) (hl : l < N) (h₆ : 6 ≤ l)
    (hlo : ∀ i j, i+j < l → T i j = 0) (hz : part N T x y = 0) :
    x^(N-1-l) * |∑ j, lead T l j * mon x y j| ≤
      11000 * N * (2:ℤ)^d * y^((N-1-l)+5) := by
  have hi (r : ℕ) (hr : r ≤ 5) :=
    cut_bound (N:=N) (r:=r) (m:=(N-1-l)+5) (by positivity : (0:ℤ) ≤ 2^d)
      hx hy ht.small (by
        intro i j hin hjr h
        have : l ≤ i+j := le_of_not_gt fun h' => h (hlo i j h')
        omega)
  have hb (i j : ℕ) : |remT T l i j| ≤ 2^d := by
    unfold remT
    split
    · rw [abs_zero]; positivity
    · exact ht.small i j
  have hr := cut_bound (N:=N) (r:=7) (m:=(N-1-l)+5) (by positivity : (0:ℤ) ≤ 2^d)
    hx hy hb (by
      intro i j hin hjr h
      have : l < i+j := by
        by_contra! h'
        rcases lt_or_eq_of_le h' with h0|h0
        · exact h (by simp [remT,hlo i j h0])
        · exact h (by simp [remT,h0])
      omega)
  have hc := abs_le.mp hr
  have e5 := abs_le.mp (hi 5 (by decide))
  have e3 := abs_le.mp (hi 3 (by decide))
  have e2 := abs_le.mp (hi 2 (by decide))
  have e4 := abs_le.mp (hi 4 (by decide))
  have hp : 0 < y := by omega
  have hh : 0 ≤ (N:ℤ)*2^d*y^((N-1-l)+5) := by positivity
  unfold part at hz
  rw [cut_add N 7 l,cut_lead hl h₆] at hz
  rw [← abs_of_pos (pow_pos hx (N-1-l)), ← abs_mul, abs_le]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hc e5 e4 e3 e2
  constructor <;> linarith only [hc.1,hc.2,e5.1,e5.2,e3.1,e3.2,e2.1,e2.2,e4.1,e4.2,hh,hz]

set_option maxHeartbeats 1800000 in
theorem head_bound {N s d l : ℕ} {a b x y : ℤ} (hx : 0 < x) (hy : x ≤ y)
    (hy' : y ≤ 8*x) {T : Table} (ht : Good a b N s d T) (hl : l < N) (h₆ : 6 ≤ l)
    (hlo : ∀ i j, i+j < l → T i j = 0) (hz : part N T x y = 0) :
    |∑ j, lead T l j * mon x y j| ≤ 11000 * N * (2:ℤ)^d * 2^(3*N) * y^5 := by
  have h := head_ineq hx hy ht hl h₆ hlo hz
  have hy₀ : 0 < y := by omega
  apply le_of_mul_le_mul_left _ (pow_pos hx (N-1-l))
  refine h.trans ?_
  rw [pow_add]
  have hpow : y^(N-1-l) ≤ 2^(3*N) * x^(N-1-l) := by
    calc
      _ ≤ (8*x)^(N-1-l) := pow_le_pow_left₀ hy₀.le hy' _
      _ ≤ _ := by
        rw [mul_pow, show (8:ℤ)=(2:ℤ)^3 by norm_num, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  calc
    _ ≤ 11000*N*2^d*((2^(3*N)*x^(N-1-l))*y^5) := by gcongr
    _ = _ := by ring

end FoldHeight

namespace FoldHeight
open Matrix Finset

set_option maxHeartbeats 1800000 in
theorem lower_pol {x y : ℤ} (hx : 0 < x) (hy : x ≤ y) :
    |x^7-pol x| ≤ 1451*y^5 := by
  have h1 : 1 ≤ x := by omega
  have h2 : x^2 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h3 : x^3 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h4 : x^4 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h5 : x^5 ≤ y^5 := pow_le_pow_left₀ hx.le hy _
  unfold pol
  rw [abs_le]
  constructor <;> linarith [pow_pos hx 2,pow_pos hx 3,pow_pos hx 4]

set_option maxHeartbeats 1800000 in
theorem near_pol {x y a b : ℤ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b ≤ 3601) (eq : a * pol y = b * pol x) :
    |a*y^7-b*x^7| ≤ 6000000*y^4*y := by
  have h0 : 0 < y := by omega
  have h₁ := lower_pol hx hy
  have h₂ := lower_pol h0 le_rfl
  have he : a*y^7-b*x^7 = a*(y^7-pol y)-b*(x^7-pol x) := by
    linear_combination eq
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have h := mul_le_mul_of_nonneg_left h₂ ha.le
  have h' := mul_le_mul_of_nonneg_left h₁ hb.le
  linarith only [h,h',mul_le_mul_of_nonneg_right hab (pow_pos h0 5).le,pow_pos h0 5]

set_option maxHeartbeats 1800000 in
theorem uniform {y B : ℤ} (hy : 0 < y) (hb : 0 ≤ B)
    {N : ℕ} (hn : N ≤ 8100) (i : Fin 7) :
    39600000*N*B*2^(3*N)*y^5 + (i.val:ℤ)*(6000000*y^4)*B ≤
      500000000000*B*2^(3*N)*y^5 := by
  have hn' : (N:ℤ) ≤ 8100 := by exact_mod_cast hn
  have hi : (i.val:ℤ) ≤ 6 := by omega
  have h0 : 0 < (2:ℤ)^(3*N) := by positivity
  have he := mul_le_mul_of_nonneg_right hn' (show 0 ≤ B*2^(3*N)*y^5 by positivity)
  have he' := mul_le_mul_of_nonneg_right hi (show 0 ≤ B*y^4 by positivity)
  have hp : B*y^4 ≤ B*2^(3*N)*y^5 := by
    have h1 : 1 ≤ 2^(3*N)*y := by have := mul_pos h0 hy; omega
    calc
      _ ≤ B*y^4 * (2^(3*N)*y) := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  linarith only [he,he',hp,show 0 ≤ B*2^(3*N)*y^5 by positivity]

set_option maxHeartbeats 1800000 in
theorem heightBound {N d : ℕ} {y : ℤ} (hy : 0 < y)
    (h : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(500000000000*2^d*2^(3*N)*y^5))) :
    y ≤ (2:ℤ)^(7*d+3*N+130) := by
  have hh : (7:ℤ)*720*3600^6*500000000000 ≤ 2^130 := by norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hy 5)
  rw [show y * y^5 = y^6 by ring]
  refine h.trans ?_
  rw [pow_add, pow_add, show 7*d = d*7 by omega, pow_mul (2:ℤ) d 7]
  calc
    _ = 7*720*3600^6*500000000000 * (((2:ℤ)^d)^7*2^(3*N)*y^5) := by ring
    _ ≤ 2^130 * (((2:ℤ)^d)^7*2^(3*N)*y^5) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem nonvanishing {N s d : ℕ} {a b x y : ℤ} {p t : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (va : padicValInt p a = 0) (vb : padicValInt p b = t) (ht : t = 2 ∨ t = 4)
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x) (eq : a * pol y = b * pol x)
    (hn : N ≤ 8100) (hs : 1 ≤ s) (hlg : 2^(7*d+3*N+130) < x)
    {T : Table} (hT : Good a b N s d T) : part N T x y ≠ 0 := by
  intro hz
  obtain ⟨l,_,hl,h₆,hlo,hc⟩ := leading_row ha hT hs
  have hp := head_bound hx hy hy' hT hl h₆ hlo hz
  have h0 : 0 < y := by omega
  let C := lead T l
  have hc' (j : Fin 7) : |C j| ≤ 2^d := hT.small _ _
  have hmatrix (i j : Fin 7) : |rot a b C i j| ≤ 3600 * 2^d := by
    simp only [rot, Matrix.of_apply, abs_mul]
    refine mul_le_mul ?_ (hc' _) (abs_nonneg _) (by norm_num)
    split <;> rw [abs_le] <;> omega
  have hpb : |b * (∑ j, C j * mon x y j)| ≤ 39600000*N*2^d*2^(3*N)*y^5 := by
    rw [abs_mul, abs_of_pos hb]
    refine (mul_le_mul (show b ≤ 3600 by omega) hp (abs_nonneg _) (by norm_num)).trans ?_
    apply le_of_eq;ring
  have hz' (i : Fin 7) : |(rot a b C *ᵥ mon x y) i| ≤
      500000000000*2^d*2^(3*N)*y^5 := by
    exact (rot_control hx hy (by positivity) (by positivity) (by positivity) hc'
      (near_pol hx hy ha hb hab eq) hpb i).trans (uniform h0 (by positivity) hn i)
  have nd := rot_regular ha.ne' hb.ne' va vb ht hc
  have hh := matrixLower _ _ hmatrix nd hz'
  have h6 : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(500000000000*2^d*2^(3*N)*y^5)) := by
    simpa only [mon, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul] using hh
  exact (not_lt_of_ge (hy.trans (heightBound h0 h6))) hlg

end FoldHeight

namespace FoldHeight
open Finset

def Regular (a b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬p ∣ a ∧ ((p^2 ∣ b ∧ ¬p^3 ∣ b) ∨ (p^4 ∣ b ∧ ¬p^5 ∣ b))

set_option maxHeartbeats 1800000 in
theorem val_spec {a b : ℕ} (hr : Regular a b) :
    ∃ p : ℕ, p.Prime ∧ padicValInt p a = 0 ∧
      (padicValInt p b = 2 ∨ padicValInt p b = 4) := by
  obtain ⟨p,hp,ha,hb⟩ := hr
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,padicValInt.eq_zero_of_not_dvd (by exact_mod_cast ha),?_⟩
  rcases hb with ⟨lo,hi⟩|⟨lo,hi⟩
  · have h2 : (p:ℤ)^2 ∣ (b:ℤ) := by exact_mod_cast lo
    have h3 : ¬(p:ℤ)^3 ∣ (b:ℤ) := by exact_mod_cast hi
    rw [padicValInt_dvd_iff] at h2 h3
    omega
  · have h4 : (p:ℤ)^4 ∣ (b:ℤ) := by exact_mod_cast lo
    have h5 : ¬(p:ℤ)^5 ∣ (b:ℤ) := by exact_mod_cast hi
    rw [padicValInt_dvd_iff] at h4 h5
    omega

set_option maxHeartbeats 1800000 in
theorem recover {N s c : ℕ} {X Y : ℕ} {r u : ℤ}
    (hr : r ≠ 0) (hb : |r| ≤ (2:ℤ)^c * (Y:ℤ)^(N-s))
    (he : (Y:ℤ)^N*r = (X:ℤ)^N*u) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^c * Y^(N-s) ∧ Y^N * R = X^N * U := by
  refine ⟨r.natAbs, u.natAbs, Int.natAbs_pos.mpr hr, ?_, ?_⟩
  · have hh : (r.natAbs:ℤ) ≤ 2^c*(Y:ℤ)^(N-s) := by simpa using hb
    exact_mod_cast hh
  · have hv := congrArg Int.natAbs he
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hv

set_option maxHeartbeats 1800000 in
theorem height_size {a : ℤ} {N s d c : ℕ} {r y : ℤ} (hy : 0 < y)
    (ha : |a| ≤ 3600) (hb : 39600000*N ≤ 2^c)
    (hr : |r| ≤ 11000*N*(2:ℤ)^d*y^(N-s)) :
    |a*r| ≤ (2:ℤ)^(d+c)*y^(N-s) := by
  rw [abs_mul, pow_add]
  have h : 39600000*(N:ℤ) ≤ 2^c := by exact_mod_cast hb
  calc
    _ ≤ 3600*(11000*N*2^d*y^(N-s)) := mul_le_mul ha hr (abs_nonneg _) (by norm_num)
    _ = (39600000*N)*(2^d*y^(N-s)) := by ring
    _ ≤ 2^c*(2^d*y^(N-s)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem witness {N s d c L a b X Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601) (hr : Regular a b)
    (hx : 4 ≤ X) (hy : X ≤ Y) (hy' : Y ≤ 8*X)
    (h : (a:ℤ) * pol Y = (b:ℤ) * pol X) (hL : 2^L ≤ X)
    (hn : N ≤ 8100) (hs : 1 ≤ s) (hd : 7*d+3*N+130 < L)
    (hc : 39600000*N ≤ 2^c)
    (hm : 0 < (band N (s+5)).card)
    (hk : (d+24)*(band (N-2) (s-2)).card ≤ d*(band N (s+5)).card) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^(d+c) * Y^(N-s) ∧ Y^N * R = X^N * U := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hab' : (a:ℤ)+b ≤ 3601 := by exact_mod_cast hab
  have hx' : (0:ℤ) < X := by omega
  have hxy : (X:ℤ) ≤ Y := by exact_mod_cast hy
  have hxy' : (Y:ℤ) ≤ 8*X := by exact_mod_cast hy'
  obtain ⟨p,hp,va,vb⟩ := val_spec hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hT⟩ := kernel_exists ha' hb' hab' hm hk
  have hbig : (2:ℤ)^(7*d+3*N+130) < X := by
    exact_mod_cast (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hd) hL)
  have he := h
  have hnz := nonvanishing ha' hb' hab' va rfl vb hx' hxy hxy' he hn hs hbig hT
  refine recover (mul_ne_zero ha'.ne' hnz) ?_ (relation hT _ _ he)
  exact height_size (lt_of_lt_of_le hx' hxy) (by rw [abs_le]; omega) hc (part_bound hx' hxy hT)

end FoldHeight
namespace FoldHeight
def rs : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]

set_option maxHeartbeats 1800000 in
theorem adjust {N s X Y u v : ℕ} (hn : u=v)
    (h : ∃ R U : ℕ, 0 < R ∧ R ≤ 2^u * Y^(N-s) ∧ Y^N * R = X^N * U) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^v * Y^(N-s) ∧ Y^N * R = X^N * U := by
  subst v
  exact h

set_option maxHeartbeats 1600000 in
theorem select_prime {a b : ℕ} (h : (a,b) ∈ rs) :
    0 < a^2 ∧ 0 < b^2 ∧ a^2+b^2 ≤ 3601 ∧ Regular (a^2) (b^2) := by
  have rows : ∀ q ∈ rs, 0 < q.1^2 ∧ 0 < q.2^2 ∧ q.1^2+q.2^2 ≤ 3601 ∧
      ∃ p ∈ [2,3,5], Nat.Prime p ∧ ¬p ∣ q.1^2 ∧
        ((p^2 ∣ q.2^2 ∧ ¬p^3 ∣ q.2^2) ∨ (p^4 ∣ q.2^2 ∧ ¬p^5 ∣ q.2^2)) := by decide
  obtain ⟨ha,hb,hab,p,_,hp⟩ := rows (a,b) h
  exact ⟨ha,hb,hab,p,hp⟩

set_option maxHeartbeats 1200000 in
theorem folded {a b X Y : ℕ} (h : (a,b) ∈ rs) (hx : 4 ≤ X) (hy : X ≤ Y)
    (hy' : Y ≤ 8*X) (hrel : ((a^2:ℕ):ℤ)*pol Y = ((b^2:ℕ):ℤ)*pol X)
    (hL : 2^503679999 ≤ X) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^71947299 * Y^(8080-2305) ∧ Y^8080 * R = X^8080 * U := by
  obtain ⟨ha,hb,hab,hr⟩ := select_prime h
  refine adjust (N:=8080) (s:=2305) (X:=X) (Y:=Y) (by decide : 71947260+39=71947299) ?_
  refine witness (L:=503679999) (N:=8080) (s:=2305) (d:=71947260) (c:=39) ha hb hab hr hx hy hy' hrel hL
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · rw [card_band (by decide)]; decide
  · rw [card_band (by decide),card_band (by decide)] <;> decide

end FoldHeight

/-
# An auxiliary polynomial at the double zero of the folded septic

The upper-bound construction in Wang, Erdős 677 Partial Results,
equations (48)-(49), assumes a simple zero. Here the order is two.
We use the product with the auxiliary table itself as a code. Among
degrees below N, all coefficients outside a narrow rectangle cancel.
Its seven rows make the leading form suitable for the existing
nonvanishing estimate. No division in a power-series ring is needed.
-/

namespace DoubleZero
open FoldHeight Finset
noncomputable section

def box (R : ℕ) : Finset (ℕ × ℕ) := range R ×ˢ range 7

set_option maxHeartbeats 1800000 in
theorem in_box {i j R : ℕ} : (i,j) ∈ box R ↔ i < R ∧ j < 7 := by simp [box]

set_option maxHeartbeats 1800000 in
theorem bsub {R N : ℕ} (h : R+6 ≤ N) : box R ⊆ tri N := by
  rintro ⟨i,j⟩ hij
  rw [mem_tri]
  have hi := in_box.mp hij
  omega

set_option maxHeartbeats 1800000 in
theorem box_count (R : ℕ) : (box R).card = R*7 := by simp [box]

def fringe (N R : ℕ) := tri N \ box R

set_option maxHeartbeats 1800000 in
theorem row_count {N R : ℕ} (h : R+6 ≤ N) :
    (fringe N R).card = N*(N+1)/2-R*7 := by
  rw [fringe, card_sdiff_of_subset (bsub h),box_count,tri_size]

def pull (f : ℕ → ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n then f (n-k) else 0

def action (f : ℕ → ℤ) (n : ℕ) := sh (pull f n) 0

def coeff (a b : ℤ) (T : Table) (i j : ℕ) :=
  a * action (T i) j - b * action (fun k => T k j) i

set_option maxHeartbeats 1800000 in
theorem pull_bound {f : ℕ → ℤ} {B : ℤ} (h : ∀ i, |f i| ≤ B) (i j : ℕ) :
    |pull f i j| ≤ B := by
  unfold pull
  split
  · exact h _
  · simpa using (abs_nonneg (f 0)).trans (h 0)

set_option maxHeartbeats 1800000 in
theorem coeff_bound {a b B : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    {T : Table} (ht : ∀ i j, |T i j| ≤ B) (i j : ℕ) :
    |coeff a b T i j| ≤ 6000000 * B := by
  have nt := (abs_nonneg _).trans (ht 0 0)
  have r := sh_bound (pull_bound (ht i) j) 0
  have s := sh_bound (pull_bound (fun u => ht u j) i) 0
  unfold coeff action
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ a*(1452*B)+b*(1452*B) := add_le_add (mul_le_mul_of_nonneg_left r ha.le)
      (mul_le_mul_of_nonneg_left s hb.le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hab nt]

set_option maxHeartbeats 1800000 in
theorem pull_diff (f g : ℕ → ℤ) (n k : ℕ) :
    pull (fun i => f i - g i) n k = pull f n k - pull g n k := by
  unfold pull
  split <;> simp

set_option maxHeartbeats 1800000 in
theorem sub_coeff (a b : ℤ) (T U : Table) (i j : ℕ) :
    coeff a b (fun i j => T i j - U i j) i j =
      coeff a b T i j - coeff a b U i j := by
  simp only [coeff,action,sh,pull_diff]
  ring

def emb {m w : ℕ} (u : ↥(tri m) → Fin (w+1)) : Table :=
  fun i j => if h : (i,j) ∈ tri m then (u ⟨(i,j),h⟩).val else 0

set_option maxHeartbeats 1800000 in
theorem emb_range {m w : ℕ} (u : ↥(tri m) → Fin (w+1)) (i j : ℕ) :
    0 ≤ emb u i j ∧ emb u i j ≤ (w : ℤ) := by
  unfold emb
  split
  · rename_i h
    have := (u ⟨(i,j),h⟩).isLt
    omega
  · omega

set_option maxHeartbeats 1800000 in
theorem small_entry {m d : ℕ} (u : ↥(tri m) → Fin (2^d+1)) (i j : ℕ) :
    |emb u i j| ≤ (2 : ℤ)^d := by
  obtain ⟨hu,hw⟩ := emb_range u i j
  rw [abs_of_nonneg hu]
  exact_mod_cast hw

def encode {a b : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (N R d : ℕ) (u : ↥(tri (N-2)) → Fin (2^d+1))
    (z : ↥(fringe N R)) : Fin (2^(d+24)) :=
  ⟨digit (coeff a b (emb u) z.val.1 z.val.2) d,
    digit_lt (coeff_bound ha hb hab (small_entry u) _ _)⟩

structure Kernel (a b : ℤ) (N R d : ℕ) (T : Table) : Prop where
  bound : ∀ i j, |T i j| ≤ 2^d
  supp : ∀ i j, T i j ≠ 0 → i+j < N-2
  nz : ∃ i j, T i j ≠ 0
  flat : ∀ i j, (i,j) ∈ fringe N R → coeff a b T i j = 0

set_option maxHeartbeats 1500000 in
theorem exists_table {N R d : ℕ} {a b : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (hn : 0 < (tri (N-2)).card)
    (hs : (d+24)*(fringe N R).card ≤ d*(tri (N-2)).card) :
    ∃ T, Kernel a b N R d T := by
  obtain ⟨u,v,huv,heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (encode ha hb hab N R d) (by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact tall hn hs)
  let T : Table := fun i j => emb u i j - emb v i j
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i j
    obtain ⟨hu,hu'⟩ := emb_range u i j
    obtain ⟨hv,hv'⟩ := emb_range v i j
    have ec : ((↑((2:ℕ)^d)):ℤ) = 2^d := by norm_cast
    change |emb u i j - emb v i j| ≤ _
    rw [← ec,abs_le]
    omega
  · intro i j h
    by_contra h'
    have hw := mt mem_tri.mp h'
    simp only [T,emb,dif_neg hw,sub_self,ne_eq,not_true_eq_false] at h
  · obtain ⟨⟨⟨i,j⟩,h⟩,hne⟩ := Function.ne_iff.mp huv
    refine ⟨i,j,?_⟩
    simp only [T,emb,dif_pos h,ne_eq,sub_eq_zero,Nat.cast_inj]
    exact fun he => hne (Fin.ext he)
  · intro i j h
    have he := congrArg Fin.val (congrFun heq ⟨(i,j),h⟩)
    change digit (coeff a b (emb u) i j) d = digit (coeff a b (emb v) i j) d at he
    have lu := (abs_le.mp (coeff_bound ha hb hab (small_entry u) i j)).1
    have lv := (abs_le.mp (coeff_bound ha hb hab (small_entry v) i j)).1
    unfold T
    rw [sub_coeff]
    unfold digit at he
    omega

set_option maxHeartbeats 1800000 in
theorem lowest {T : Table} (nz : ∃ i j, T i j ≠ 0) :
    ∃ i j, T i j ≠ 0 ∧
      ∀ k l, k+l < i+j ∨ (k+l=i+j ∧ k < i) → T k l=0 := by
  classical
  have some : ∃ n, ∃ i j, i+j=n ∧ T i j ≠ 0 := by
    obtain ⟨i,j,h⟩ := nz
    exact ⟨_,i,j,rfl,h⟩
  let n := Nat.find some
  have sn : ∃ i j, i+j=n ∧ T i j ≠ 0 := Nat.find_spec some
  let i := Nat.find sn
  obtain ⟨j,hj,ne⟩ := Nat.find_spec sn
  refine ⟨i,j,ne,?_⟩
  intro k l h
  by_contra hk
  have u : n ≤ k+l := Nat.find_min' some ⟨k,l,rfl,hk⟩
  have defn : i+j=n := hj
  have v : i ≤ k := Nat.find_min' sn ⟨l,by omega,hk⟩
  omega

set_option maxHeartbeats 900000 in
theorem box_ne {a b : ℤ} {N R d : ℕ} {T : Table}
    (ha : 0 < a) (h : Kernel a b N R d T) :
    ∃ i j, (i,j) ∈ box R ∧ coeff a b T i j ≠ 0 := by
  obtain ⟨i,j,nz,early⟩ := lowest h.nz
  have s := h.supp i j nz
  have xt (k : ℕ) (hk : 2 ≤ k) :
      pull (fun u => T u (j+2)) i k = 0 := by
    unfold pull
    split
    · apply early; omega
    · rfl
  have yt (k : ℕ) (hk : 2 < k) : pull (T i) (j+2) k = 0 := by
    unfold pull
    split
    · apply early; omega
    · rfl
  have yc : pull (T i) (j+2) 2 = T i j := by
    simp [pull]
  have key : coeff a b T i (j+2) ≠ 0 := by
    simp only [coeff,action,sh,Nat.zero_add,xt 7 (by decide),xt 5 (by decide),
      xt 4 (by decide),xt 3 (by decide),xt 2 (by decide),yt 7 (by decide),
      yt 5 (by decide),yt 4 (by decide),yt 3 (by decide),yc]
    simp [nz,ha.ne']
  refine ⟨i,j+2,?_,key⟩
  by_contra outside
  exact key (h.flat _ _ (mem_sdiff.mpr ⟨mem_tri.mpr (by omega),outside⟩))

end
end DoubleZero

/- The retained rectangle evaluates to a multiple of the Nth power of
every common divisor. All terms discarded with total degree less than N
vanish by construction. The full convolution vanishes on the curve. -/
namespace DoubleZero
open FoldHeight Finset
noncomputable section

def val (s : Finset (ℕ × ℕ)) (T : Table) (x y : ℤ) : ℤ :=
  ∑ w ∈ s, T w.1 w.2 * x^w.1 * y^w.2

def square (n : ℕ) := range n ×ˢ range n
def actT (T : Table) : Table := fun i => action (T i)

set_option maxHeartbeats 1800000 in
theorem shifted {N k : ℕ} (hk : k ≤ 7) (f : ℕ → ℤ) (z : ℤ)
    (hs : ∀ j, N ≤ j → f j = 0) :
    (∑ j ∈ range (N+7), pull f j k * z^j) =
       (∑ j ∈ range (N+7), f j * z^j)*z^k := by
  have z0 : (∑ j ∈ range k, pull f j k * z^j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [pull,not_le.mpr (mem_range.mp hj)]
  have crop : (∑ j ∈ range (N+7-k), f j*z^j) = ∑ j ∈ range (N+7), f j*z^j := by
    apply sum_subset (range_mono (Nat.sub_le _ _))
    intro j _ hn
    rw [hs j (by simp only [mem_range] at hn; omega),zero_mul]
  conv_lhs => rw [show N+7=k+(N+7-k) by omega,sum_range_add,z0,zero_add]
  rw [← crop,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pull,if_pos (by omega),Nat.add_sub_cancel_left,pow_add]
  ring

set_option maxHeartbeats 900000 in
theorem convolve {N : ℕ} (f : ℕ → ℤ) (z : ℤ) (hs : ∀ j, N ≤ j → f j = 0) :
    (∑ j ∈ range (N+7), action f j * z^j) =
      (∑ j ∈ range (N+7), f j * z^j)*pol z := by
  have e (k : ℕ) (hk : k ≤ 7) := shifted hk f z hs
  simp only [action,sh,Nat.zero_add,sub_mul,add_mul,mul_assoc,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [e 7 (by decide),e 5 (by decide),e 4 (by decide),e 3 (by decide),e 2 (by decide)]
  unfold pol
  ring

set_option maxHeartbeats 1800000 in
theorem eval_act {N : ℕ} {T : Table} (x y : ℤ)
    (hs : ∀ i j, N ≤ j → T i j=0) :
    val (square (N+7)) (actT T) x y = val (square (N+7)) T x y * pol y := by
  simp only [val,square,sum_product,actT]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (fun z : ℤ => z * x^i) (convolve (T i) y (hs i))
  simp only [sum_mul] at e ⊢
  convert e using 1
  · apply sum_congr rfl
    intro j _
    ring
  · apply sum_congr rfl
    intro j _
    ring

set_option maxHeartbeats 1800000 in
theorem eval_flip {n : ℕ} (T : Table) (x y : ℤ) :
    val (square n) (flipT T) x y = val (square n) T y x := by
  simp only [val,square,sum_product,flipT]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 1800000 in
theorem eval_zero {N R d : ℕ} {T : Table} {a b x y : ℤ}
    (h : Kernel a b N R d T) (eq : a * pol y = b * pol x) :
    val (square (N+7)) (coeff a b T) x y = 0 := by
  have sy (i j : ℕ) (hj : N ≤ j) : T i j = 0 := by
    by_contra hh
    have := h.supp _ _ hh
    omega
  have sx (i j : ℕ) (hj : N ≤ j) : flipT T i j = 0 := by
    unfold flipT
    by_contra hh
    have := h.supp _ _ hh
    omega
  have lin : val (square (N+7)) (coeff a b T) x y =
      a * val (square (N+7)) (actT T) x y -
      b * val (square (N+7)) (flipT (actT (flipT T))) x y := by
    simp only [val,coeff,actT,flipT,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [show flipT T j.2 = (fun k => T k j.2) from rfl]
    ring
  rw [lin,eval_flip,eval_act _ _ sy,eval_act _ _ sx,eval_flip]
  linear_combination val (square (N+7)) T x y * eq

set_option maxHeartbeats 1800000 in
theorem mon_dvd {g x y : ℤ} {i j N : ℕ} (z : ℤ)
    (hx : g ∣ x) (hy : g ∣ y) (hn : N ≤ i+j) :
    g^N ∣ z * x^i * y^j := by
  refine dvd_trans (pow_dvd_pow g hn) ?_
  rw [pow_add,mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)) _

set_option maxHeartbeats 1800000 in
theorem box_dvd {N R d : ℕ} {T : Table} {a b x y g : ℤ}
    (h : Kernel a b N R d T) (hr : R+6 ≤ N)
    (eq : a * pol y = b * pol x) (hx : g ∣ x) (hy : g ∣ y) :
    g^N ∣ val (box R) (coeff a b T) x y := by
  have sub : box R ⊆ square (N+7) := by
    rintro ⟨i,j⟩ hh
    obtain ⟨h₁,h₂⟩ := in_box.mp hh
    simp only [square,mem_product,mem_range]
    omega
  have part : val (square (N+7) \ box R) (coeff a b T) x y +
      val (box R) (coeff a b T) x y = 0 := by
    rw [← eval_zero h eq]
    exact sum_sdiff sub
  rw [show val (box R) (coeff a b T) x y = -val (square (N+7) \ box R) (coeff a b T) x y
      from eq_neg_of_add_eq_zero_right part, dvd_neg]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hh
  by_cases hn : N ≤ i+j
  · exact mon_dvd _ hx hy hn
  · have he := h.flat i j (mem_sdiff.mpr
      ⟨mem_tri.mpr (lt_of_not_ge hn),(mem_sdiff.mp hh).2⟩)
    simp only [he,zero_mul,dvd_zero]

end
end DoubleZero

/- Nonvanishing of an arbitrary small-height rectangle on the folded curve.
The bound only uses the degree-six leading form, even if the largest
nonzero total degree is below six. -/
namespace DoubleZero
open FoldHeight Finset Matrix
noncomputable section

def edge (R l : ℕ) (T : Table) (j : ℕ) : ℤ :=
  if j ≤ l ∧ l-j < R then T (l-j) j else 0

def row7 (R l : ℕ) (T : Table) (v : Fin 7) : ℤ := edge R l T (6-v.val)

set_option maxHeartbeats 1800000 in
theorem leading {R : ℕ} {T : Table} (ne : ∃ i j, (i,j) ∈ box R ∧ T i j ≠ 0) :
    ∃ l : ℕ, l ≤ R+5 ∧ row7 R l T ≠ 0 ∧
      ∀ i j, (i,j) ∈ box R → T i j ≠ 0 → i+j ≤ l := by
  classical
  obtain ⟨u,v,h,nz⟩ := ne
  let s := (box R).filter fun z => T z.1 z.2 ≠ 0
  have mem : (u,v) ∈ s := mem_filter.mpr ⟨h,nz⟩
  obtain ⟨⟨i,j⟩,hs,top⟩ := exists_max_image s (fun z => z.1+z.2) ⟨_,mem⟩
  obtain ⟨hb,hne⟩ := mem_filter.mp hs
  obtain ⟨hi,hj⟩ := in_box.mp hb
  refine ⟨i+j,by omega,?_,fun x y xy hn => top (x,y) (mem_filter.mpr ⟨xy,hn⟩)⟩
  intro h0
  have e := congrFun h0 ⟨6-j,by omega⟩
  change edge R (i+j) T (6-(6-j)) = 0 at e
  rw [show 6-(6-j)=j by omega,edge, if_pos (by omega),Nat.add_sub_cancel] at e
  exact hne e

set_option maxHeartbeats 1800000 in
theorem coefs {R l d : ℕ} {T : Table} (hs : ∀ i j, |T i j| ≤ 2^d)
    (j : Fin 7) : |row7 R l T j| ≤ 2^d := by
  unfold row7 edge
  split
  · exact hs _ _
  · simp only [abs_zero]; positivity

set_option maxHeartbeats 1800000 in
theorem row_sum (R l : ℕ) (T : Table) (x y : ℤ) :
    (∑ j, row7 R l T j * mon x y j) =
    ∑ j ∈ range 7, edge R l T j * x^(6-j) * y^j := by
  let f := fun j : ℕ => edge R l T (6-j) * (x^j * y^(6-j))
  rw [show (∑ j, row7 R l T j * mon x y j) = ∑ j ∈ range 7, f j from
    Fin.sum_univ_eq_sum_range f 7,← sum_range_reflect f 7]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  change edge R l T (6-(6-j)) * (x^(6-j) * y^(6-(6-j))) = _
  rw [show 6-(6-j)=j by omega,mul_assoc]

set_option maxHeartbeats 1100000 in
theorem homogenize (R l : ℕ) (T : Table) (x y : ℤ) :
    x^6 * val (box R) (diagT T l) x y =
      x^l * (∑ j, row7 R l T j * mon x y j) := by
  simp only [val,box,sum_product,row_sum]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h := mem_range.mp hj
  by_cases ok : j ≤ l ∧ l-j < R
  · rw [edge,if_pos ok,sum_eq_single_of_mem (l-j) (mem_range.mpr ok.2)]
    · rw [diagT,if_pos (by omega)]
      have e : x^6*x^(l-j)=x^l*x^(6-j) := by
        rw [← pow_add,← pow_add,show 6+(l-j)=l+(6-j) by omega]
      calc
        _ = (x^6 * x^(l-j))*(T (l-j) j * y^j) := by ring
        _ = _ := by rw [e];ring
    · intro i _ hi
      rw [diagT,if_neg (by omega),zero_mul,zero_mul]
  · have hz : (∑ i ∈ range R, diagT T l i j * x^i * y^j) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [diagT,if_neg (by omega),zero_mul,zero_mul]
    rw [edge,if_neg ok,hz]
    ring

set_option maxHeartbeats 1800000 in
theorem rectangle_bound {R m k : ℕ} {B x y : ℤ} {T : Table}
    (hb : 0 ≤ B) (hx : 0 < x) (hy : x ≤ y)
    (ht : ∀ i j, |T i j| ≤ B)
    (degree : ∀ i j, (i,j) ∈ box R → T i j ≠ 0 → k+i+j ≤ m) :
    x^k * |val (box R) T x y| ≤ (R:ℤ)*7*B*y^m := by
  have h0 : 0 < y := by omega
  rw [← abs_of_pos (pow_pos hx k),← abs_mul,val,mul_sum]
  have e := sumBound (box R) (fun w => x^k * (T w.1 w.2 * x^w.1 * y^w.2)) (B*y^m)
  rw [box_count,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc] at e
  apply e
  rintro ⟨i,j⟩ h
  change |x^k*(T i j*x^i*y^j)| ≤ _
  by_cases nz : T i j = 0
  · simp only [nz,zero_mul,mul_zero,abs_zero]; positivity
  simp only [abs_mul,abs_pow,abs_of_pos hx,abs_of_pos h0]
  calc
    _ ≤ y^k * (B*y^i*y^j) := by gcongr; exact ht i j
    _ = B*y^(k+i+j) := by rw [pow_add,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (degree i j h nz)) hb

set_option maxHeartbeats 850000 in
theorem top_bound {R N l d : ℕ} {T : Table} {x y : ℤ}
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (ht : ∀ i j, |T i j| ≤ 2^d) (hr : R ≤ N) (hl : l ≤ N)
    (high : ∀ i j, (i,j) ∈ box R → T i j ≠ 0 → i+j ≤ l)
    (hz : val (box R) T x y = 0) :
    |∑ j, row7 R l T j * mon x y j| ≤ 11000*N*(2:ℤ)^d*2^(3*N)*y^5 := by
  have hy₀ : 0 < y := by omega
  have rmall (i j : ℕ) : |remT T l i j| ≤ 2^d := by
    unfold remT
    split
    · rw [abs_zero];positivity
    · exact ht i j
  have degree (i j : ℕ) (h : (i,j) ∈ box R) (nz : remT T l i j ≠ 0) : 6+i+j ≤ l+5 := by
    unfold remT at nz
    split at nz
    · contradiction
    have := high i j h nz
    omega
  have hb := rectangle_bound (by positivity) hx hy rmall degree
  have sep : val (box R) (diagT T l) x y + val (box R) (remT T l) x y = 0 := by
    rw [← hz]
    simp only [val,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold diagT remT
    split <;> simp
  have hd : val (box R) (diagT T l) x y = -val (box R) (remT T l) x y :=
    eq_neg_of_add_eq_zero_left sep
  have hpow : y^l ≤ 2^(3*N)*x^l := by
    calc
      _ ≤ (8*x)^l := pow_le_pow_left₀ hy₀.le hy' _
      _ ≤ _ := by
        rw [mul_pow,show (8:ℤ)=(2:ℤ)^3 by norm_num,← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hn : (R:ℤ)*7 ≤ 11000*N := by omega
  apply le_of_mul_le_mul_left _ (pow_pos hx l)
  rw [← abs_of_pos (pow_pos hx l),← abs_mul,← homogenize,hd,abs_mul,
    abs_of_pos (pow_pos hx 6),abs_neg,abs_of_pos (pow_pos hx l)]
  refine hb.trans ?_
  rw [pow_add]
  calc
    _ ≤ 11000*N*2^d*((2^(3*N)*x^l)*y^5) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem box_nonzero {R N d : ℕ} {a b x y : ℤ} {p t : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (va : padicValInt p a = 0) (vb : padicValInt p b = t) (ht : t = 2 ∨ t = 4)
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x) (eq : a * pol y = b * pol x)
    (hn : N ≤ 8100) (hs : R+5 ≤ N) (hlg : 2^(7*d+3*N+130) < x)
    {T : Table} (hT : ∀ i j, |T i j| ≤ 2^d) (nz : ∃ i j, (i,j) ∈ box R ∧ T i j ≠ 0) :
    val (box R) T x y ≠ 0 := by
  intro hz
  obtain ⟨l,hl,hc,hhi⟩ := leading nz
  have hp := top_bound hx hy hy' hT (by omega : R ≤ N) (hl.trans hs) hhi hz
  have h0 : 0 < y := by omega
  let C := row7 R l T
  have hc' (j : Fin 7) : |C j| ≤ 2^d := coefs hT j
  have hmatrix (i j : Fin 7) : |rot a b C i j| ≤ 3600 * 2^d := by
    simp only [rot, Matrix.of_apply, abs_mul]
    refine mul_le_mul ?_ (hc' _) (abs_nonneg _) (by norm_num)
    split <;> rw [abs_le] <;> omega
  have hpb : |b * (∑ j, C j * mon x y j)| ≤ 39600000*N*2^d*2^(3*N)*y^5 := by
    rw [abs_mul, abs_of_pos hb]
    refine (mul_le_mul (show b ≤ 3600 by omega) hp (abs_nonneg _) (by norm_num)).trans ?_
    apply le_of_eq;ring
  have hz' (i : Fin 7) : |(rot a b C *ᵥ mon x y) i| ≤
      500000000000*2^d*2^(3*N)*y^5 := by
    exact (rot_control hx hy (by positivity) (by positivity) (by positivity) hc'
      (near_pol hx hy ha hb hab eq) hpb i).trans (uniform h0 (by positivity) hn i)
  have nd := rot_regular ha.ne' hb.ne' va vb ht hc
  have hh := matrixLower _ _ hmatrix nd hz'
  have h6 : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(500000000000*2^d*2^(3*N)*y^5)) := by
    simpa only [mon, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul] using hh
  exact (not_lt_of_ge (hy.trans (heightBound h0 h6))) hlg

end
end DoubleZero

/- A uniform lower bound on the denominator of the folded ratio.
The inequalities here are symbolic in the large exponents. -/
namespace DoubleZero
open FoldHeight Finset
noncomputable section

set_option maxHeartbeats 1800000 in
theorem height_small {d h : ℕ} {a b : ℤ} {T : Table}
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (ht : ∀ i j, |T i j| ≤ 2^d) (e : d+23=h) (i j : ℕ) :
    |coeff a b T i j| ≤ 2^h := by
  refine (coeff_bound ha hb hab ht i j).trans ?_
  rw [← e,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

set_option maxHeartbeats 1800000 in
theorem scale {R D h C H : ℕ} {x y : ℤ} {T : Table}
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (ht : ∀ i j, |T i j| ≤ 2^h)
    (hr : R+5 ≤ D) (hc : R*7 ≤ 2^C) (hh : h+C+3*D=H) :
    |val (box R) T x y| ≤ 2^H*x^D := by
  have deg (i j : ℕ) (h : (i,j) ∈ box R) (_ : T i j ≠ 0) : 0+i+j ≤ D := by
    obtain ⟨_,_⟩ := in_box.mp h
    omega
  have z := rectangle_bound (by positivity) hx hy ht deg
  rw [pow_zero,one_mul] at z
  have hy₀ : 0 < y := by omega
  have hcr : (R:ℤ)*7 ≤ 2^C := by exact_mod_cast hc
  calc
    _ ≤ R*7*2^h*y^D := z
    _ ≤ 2^C*2^h*(8*x)^D := by gcongr
    _ = _ := by
      rw [← hh,pow_add,pow_add,mul_pow,show (8:ℤ)=2^3 by norm_num,← pow_mul]
      ring

set_option maxHeartbeats 1800000 in
theorem recover_div {N H D g x : ℕ} {v : ℤ}
    (h : (g:ℤ)^N ∣ v) (hne : v ≠ 0) (hb : |v| ≤ 2^H*(x:ℤ)^D) :
    g^N ≤ 2^H*x^D := by
  have ub : (v.natAbs:ℤ) ≤ 2^H*(x:ℤ)^D := by simpa using hb
  have ub' : v.natAbs ≤ 2^H*x^D := by exact_mod_cast ub
  obtain ⟨r,hr⟩ := h
  have factor : g^N ∣ v.natAbs := by
    refine ⟨r.natAbs,?_⟩
    rw [hr,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) factor) ub'

set_option maxHeartbeats 1500000 in
theorem common_bound {N R d h C D H L : ℕ} {a b x y g : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601) (hr : Regular a b)
    (hx : 0<x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (eq : (a:ℤ)*pol y=(b:ℤ)*pol x) (hl : 2^L ≤ x)
    (gx : g ∣ x) (gy : g ∣ y) (hn : R+6 ≤ N)
    (nt : 0 < (tri (N-2)).card) (card : (d+24)*(fringe N R).card ≤ d*(tri (N-2)).card)
    (hd : d+23=h) (dr : R+5 ≤ D) (dd : D ≤ 8100)
    (hc : R*7 ≤ 2^C) (hh : h+C+3*D=H) (ll : 7*h+3*D+130 < L) :
    g^N ≤ 2^H*x^D := by
  have ha' : (0:ℤ)<a := by exact_mod_cast ha
  have hb' : (0:ℤ)<b := by exact_mod_cast hb
  have hab' : (a:ℤ)+b ≤ 3601 := by exact_mod_cast hab
  have hx' : (0:ℤ)<x := by exact_mod_cast hx
  have hy₁ : (x:ℤ) ≤ y := by exact_mod_cast hy
  have hy₂ : (y:ℤ) ≤ 8*x := by exact_mod_cast hy'
  obtain ⟨T,ht⟩ := exists_table ha' hb' hab' nt card
  obtain ⟨p,hp,va,vb⟩ := val_spec hr
  have : Fact p.Prime := ⟨hp⟩
  have ceiling : (2:ℤ)^(7*h+3*D+130) < x := by
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℤ)<2) ll) (by exact_mod_cast hl)
  have size := height_small ha' hb' hab' ht.bound hd
  refine recover_div (box_dvd ht hn eq (by exact_mod_cast gx) (by exact_mod_cast gy)) ?_
    (scale hx' hy₁ hy₂ size dr hc hh)
  exact box_nonzero ha' hb' hab' va rfl vb hx' hy₁ hy₂ eq dd dr ceiling size (box_ne ha' ht)


end
end DoubleZero

/- An auxiliary polynomial for separated septics whose two linear terms are nonzero.
    Adapted from the author's GridBox, GridDiv and the FoldHeight matrix lemma.
    Bounds have to allow large translations even for the smaller of the two coordinates. -/
namespace WingHeight
open FoldHeight DoubleZero Finset
noncomputable section

structure Profile where
  data : Fin 8 → ℤ
  zero : data 0 = 0
  linear : data 1 ≠ 0
  monic : data 7 = 1
  size : ∀ i, |data i| ≤ 2^98

def c (r : Profile) (k : ℕ) := if hk : k < 8 then r.data ⟨k,hk⟩ else 0

def f (r : Profile) (x : ℤ) := ∑ k ∈ range 8, c r k*x^k

def lin (r : Profile) (u : ℕ → ℤ) (i : ℕ) :=
  ∑ k ∈ range 8, c r k * pull u i k

def entry (r s : Profile) (a b : ℤ) (T : Table) (i j : ℕ) :=
  a*lin s (T i) j - b*lin r (fun k => T k j) i

set_option maxHeartbeats 1800000 in
theorem digits (r : Profile) :
    c r 0 = 0 ∧ c r 1 ≠ 0 ∧ c r 7 = 1 := ⟨r.zero,r.linear,r.monic⟩

set_option maxHeartbeats 1800000 in
theorem small (r : Profile) {k : ℕ} (hk : k < 8) : |c r k| ≤ 316912650057057350374175801344 := by
  rw [c,dif_pos hk]
  exact r.size ⟨k,hk⟩

def digit (r : ℤ) (d : ℕ) : ℕ := (r+20769187434139310514121985316880384*(2:ℤ)^d).toNat

set_option maxHeartbeats 1800000 in
theorem digit_lt {d : ℕ} {r : ℤ} (h : |r| ≤ 20769187434139310514121985316880384 * 2^d) :
    digit r d < 2^(d+116) := by
  rw [pow_add]
  have hc : ((2:ℤ)^d:ℤ) = (↑((2:ℕ)^d) : ℤ) := by norm_cast
  rw [hc] at h
  have hlim := (le_abs_self r).trans h
  have hp : 0 < (2:ℕ)^d := by positivity
  unfold digit
  rw [hc]
  norm_num
  omega

set_option maxHeartbeats 1800000 in
theorem tall {n m d : ℕ} (hm : 0 < m) (hs : (d+116)*n ≤ d*m) :
    (2^(d+116):ℕ)^n < (2^d+1)^m := by
  calc
    _ = (2:ℕ)^((d+116)*n) := (pow_mul _ _ _).symm
    _ ≤ 2^(d*m) := Nat.pow_le_pow_right (by decide) hs
    _ = (2^d)^m := pow_mul _ _ _
    _ < (2^d+1)^m := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hm.ne'

set_option maxHeartbeats 1800000 in
theorem shifted_lin (r : Profile) {B : ℤ} {u : ℕ → ℤ}
    (h : ∀ i, |u i| ≤ B) (j : ℕ) : |lin r u j| ≤ 2535301200456458802993406410752*B := by
  refine (sumBound (range 8) _ (316912650057057350374175801344*B) ?_).trans ?_
  · intro k hk
    rw [abs_mul]
    exact mul_le_mul (small r (mem_range.mp hk)) (pull_bound h j k)
        (abs_nonneg _) (by decide)
  · rw [card_range]
    norm_num
    linarith

set_option maxHeartbeats 1800000 in
theorem entry_bound (r s : Profile) {a b B : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    {T : Table} (ht : ∀ i j, |T i j| ≤ B) (i j : ℕ) :
    |entry r s a b T i j| ≤ 20769187434139310514121985316880384 * B := by
  have nt := (abs_nonneg _).trans (ht 0 0)
  have h₁ := shifted_lin s (ht i) j
  have h₂ := shifted_lin r (fun u => ht u j) i
  unfold entry
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ a*(2535301200456458802993406410752*B)+b*(2535301200456458802993406410752*B) := add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le)
      (mul_le_mul_of_nonneg_left h₂ hb.le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hab nt]

set_option maxHeartbeats 1800000 in
theorem sub_entry (r s : Profile) (a b : ℤ) (T U : Table) (i j : ℕ) :
    entry r s a b (fun i j => T i j - U i j) i j =
      entry r s a b T i j - entry r s a b U i j := by
  simp only [entry,lin,pull_diff,mul_sub,sum_sub_distrib]
  ring

def sEncode (r s : Profile) {a b : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (N R d : ℕ) (u : ↥(tri (N-1)) → Fin (2^d+1))
    (z : ↥(fringe N R)) : Fin (2^(d+116)) :=
  ⟨digit (entry r s a b (emb u) z.val.1 z.val.2) d,
    digit_lt (entry_bound r s ha hb hab (small_entry u) _ _)⟩

structure STable (r s : Profile) (a b : ℤ) (N R d : ℕ) (T : Table) : Prop where
  bound : ∀ i j, |T i j| ≤ 2^d
  supp : ∀ i j, T i j ≠ 0 → i+j < N-1
  nz : ∃ i j, T i j ≠ 0
  flat : ∀ i j, (i,j) ∈ fringe N R → entry r s a b T i j = 0

set_option maxHeartbeats 1500000 in
theorem exists_sTable (r s : Profile) {N R d : ℕ} {a b : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (hn : 0 < (tri (N-1)).card)
    (hs : (d+116)*(fringe N R).card ≤ d*(tri (N-1)).card) :
    ∃ T, STable r s a b N R d T := by
  obtain ⟨u,v,huv,heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (sEncode r s ha hb hab N R d) (by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact tall hn hs)
  let T : Table := fun i j => emb u i j - emb v i j
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i j
    obtain ⟨hu,hu'⟩ := emb_range u i j
    obtain ⟨hv,hv'⟩ := emb_range v i j
    have ec : ((↑((2:ℕ)^d)):ℤ) = 2^d := by norm_cast
    change |emb u i j - emb v i j| ≤ _
    rw [← ec,abs_le]
    omega
  · intro i j h
    by_contra h'
    have hw := mt mem_tri.mp h'
    simp only [T,emb,dif_neg hw,sub_self,ne_eq,not_true_eq_false] at h
  · obtain ⟨⟨⟨i,j⟩,h⟩,hne⟩ := Function.ne_iff.mp huv
    refine ⟨i,j,?_⟩
    simp only [T,emb,dif_pos h,ne_eq,sub_eq_zero,Nat.cast_inj]
    exact fun he => hne (Fin.ext he)
  · intro i j h
    have he := congrArg Fin.val (congrFun heq ⟨(i,j),h⟩)
    change digit (entry r s a b (emb u) i j) d = digit (entry r s a b (emb v) i j) d at he
    have lu := (abs_le.mp (entry_bound r s ha hb hab (small_entry u) i j)).1
    have lv := (abs_le.mp (entry_bound r s ha hb hab (small_entry v) i j)).1
    unfold T
    rw [sub_entry]
    unfold digit at he
    omega


set_option maxHeartbeats 1000000 in
theorem first_entry {r s : Profile} {a b : ℤ} {N R d : ℕ} {T : Table}
    (ha : 0 < a) (h : STable r s a b N R d T) :
    ∃ i j, (i,j) ∈ box R ∧ entry r s a b T i j ≠ 0 := by
  obtain ⟨i,j,nz,early⟩ := lowest h.nz
  have su := h.supp i j nz
  have xt : lin r (fun u => T u (j+1)) i = 0 := by
    apply sum_eq_zero
    intro k _
    by_cases hz : k=0
    · rw [hz,(digits r).1,zero_mul]
    have hh : pull (fun u => T u (j+1)) i k = 0 := by
      unfold pull
      split
      · apply early; omega
      · rfl
    rw [hh,mul_zero]
  have yt : lin s (T i) (j+1) = c s 1*T i j := by
    unfold lin
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by decide : 1 < 8))]
    · simp [pull]
    · intro k _ hk
      by_cases hz : k=0
      · rw [hz,(digits s).1,zero_mul]
      have hh : pull (T i) (j+1) k = 0 := by
        unfold pull
        split
        · apply early; omega
        · rfl
      rw [hh,mul_zero]
  have key : entry r s a b T i (j+1) ≠ 0 := by
    rw [entry,xt,yt,mul_zero,sub_zero]
    exact mul_ne_zero ha.ne' (mul_ne_zero (digits s).2.1 nz)
  refine ⟨i,j+1,?_,key⟩
  by_contra outside
  exact key (h.flat _ _ (mem_sdiff.mpr ⟨mem_tri.mpr (by omega),outside⟩))

end
end WingHeight

namespace WingHeight
open FoldHeight DoubleZero Finset
noncomputable section

def along (r : Profile) (T : Table) : Table := fun i => lin r (T i)

set_option maxHeartbeats 1800000 in
theorem convolve_at (r : Profile) {N : ℕ} (u : ℕ → ℤ) (z : ℤ)
    (hs : ∀ j, N ≤ j → u j = 0) :
    (∑ j ∈ range (N+7), lin r u j * z^j) =
      (∑ j ∈ range (N+7), u j * z^j)*f r z := by
  unfold f lin
  conv_lhs => simp only [sum_mul]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  simp only [mul_assoc,←mul_sum]
  rw [shifted (show k ≤ 7 from Nat.le_of_lt_succ (mem_range.mp hk)) u z hs]
  ring

set_option maxHeartbeats 1800000 in
theorem eval_along (r : Profile) {N : ℕ} {T : Table} (x y : ℤ)
    (hs : ∀ i j, N ≤ j → T i j=0) :
    val (square (N+7)) (along r T) x y = val (square (N+7)) T x y * f r y := by
  simp only [DoubleZero.val,square,sum_product,along]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (fun z : ℤ => z * x^i) (convolve_at r (T i) y (hs i))
  simp only [sum_mul] at e ⊢
  convert e using 1
  · apply sum_congr rfl
    intro j _
    ring
  · apply sum_congr rfl
    intro j _
    ring

set_option maxHeartbeats 1800000 in
theorem eval_zero_at {r s : Profile} {N R d : ℕ} {T : Table} {a b x y : ℤ}
    (h : STable r s a b N R d T) (eq : a * f s y = b * f r x) :
    val (square (N+7)) (entry r s a b T) x y = 0 := by
  have sy (i j : ℕ) (hj : N ≤ j) : T i j = 0 := by
    by_contra hh
    have := h.supp _ _ hh
    omega
  have sx (i j : ℕ) (hj : N ≤ j) : flipT T i j = 0 := by
    unfold flipT
    by_contra hh
    have := h.supp _ _ hh
    omega
  have lin : val (square (N+7)) (entry r s a b T) x y =
      a * val (square (N+7)) (along s T) x y -
      b * val (square (N+7)) (flipT (along r (flipT T))) x y := by
    simp only [DoubleZero.val,entry,along,flipT,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [show flipT T j.2 = (fun k => T k j.2) from rfl]
    ring
  rw [lin,eval_flip,eval_along s _ _ sy, eval_along r _ _ sx,eval_flip]
  linear_combination val (square (N+7)) T x y * eq

set_option maxHeartbeats 1800000 in
theorem rect_dvd {r s : Profile} {N R d : ℕ} {T : Table} {a b x y g : ℤ}
    (h : STable r s a b N R d T) (hr : R+6 ≤ N)
    (eq : a * f s y = b * f r x) (hx : g ∣ x) (hy : g ∣ y) :
    g^N ∣ val (box R) (entry r s a b T) x y := by
  have sub : box R ⊆ square (N+7) := by
    rintro ⟨i,j⟩ hh
    obtain ⟨h₁,h₂⟩ := in_box.mp hh
    simp only [square,mem_product,mem_range]
    omega
  have part : val (square (N+7) \ box R) (entry r s a b T) x y +
      val (box R) (entry r s a b T) x y = 0 := by
    rw [← eval_zero_at h eq]
    exact sum_sdiff sub
  rw [show val (box R) (entry r s a b T) x y = -val (square (N+7) \ box R) (entry r s a b T) x y
      from eq_neg_of_add_eq_zero_right part, dvd_neg]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hh
  by_cases hn : N ≤ i+j
  · exact mon_dvd _ hx hy hn
  · have he := h.flat i j (mem_sdiff.mpr
      ⟨mem_tri.mpr (lt_of_not_ge hn),(mem_sdiff.mp hh).2⟩)
    simp only [he,zero_mul,dvd_zero]


end
end WingHeight

namespace WingHeight
open FoldHeight DoubleZero Finset Matrix
noncomputable section

set_option maxHeartbeats 1800000 in
theorem approx (r : Profile) {x y : ℤ} (hx : 0 < x) (hy : x ≤ y) :
    |x^7-f r x| ≤ 2218388550399401452619230609408*y^6 := by
  have h₁ : 1 ≤ y := by omega
  have h₂ : 0 < y := by omega
  have q := sumBound (range 7) (fun k => c r k*x^k) (316912650057057350374175801344*y^6) (by
    intro k hk
    have le : k ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [abs_mul,abs_of_pos (pow_pos hx _)]
    exact mul_le_mul (small r (by omega)) ((pow_le_pow_left₀ hx.le hy k).trans
      (pow_le_pow_right₀ h₁ le)) (by positivity) (by decide))
  rw [card_range] at q
  unfold f
  rw [sum_range_succ, (digits r).2.2, one_mul, add_comm _ (x^7), ← sub_sub, sub_self, zero_sub, abs_neg]
  norm_num at q
  linarith

set_option maxHeartbeats 1800000 in
theorem near_entry {r s : Profile} {x y a b : ℤ} (hx : 0 < x) (hy : x ≤ y)
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (eq : a*f s y=b*f r x) :
    |a*y^7-b*x^7| ≤ 20769187434139310514121985316880384*y^5*y := by
  have h0 : 0 < y := by omega
  have h₁ := approx r hx hy
  have h₂ := approx s h0 le_rfl
  have he : a*y^7-b*x^7 = a*(y^7-f s y)-b*(x^7-f r x) := by
    linear_combination eq
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  linarith only [mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_left h₁ hb.le,
    mul_le_mul_of_nonneg_right hab (show (0:ℤ) ≤ y^6 by positivity),
    show (0:ℤ) ≤ y^6 by positivity]

set_option maxHeartbeats 1800000 in
theorem uniform_new {y B : ℤ} (hy : 0 < y) (hb : 0 ≤ B)
    {N : ℕ} (hn : N ≤ 8100) (i : Fin 7) :
    39600000*N*B*2^(3*N)*y^5 + (i.val:ℤ)*(20769187434139310514121985316880384*y^5)*B ≤
      2658455991569831745807614120560689152*B*2^(3*N)*y^5 := by
  have hn' : (N:ℤ) ≤ 8100 := by exact_mod_cast hn
  have hi : (i.val:ℤ) ≤ 6 := by omega
  have h0 : 0 < (2:ℤ)^(3*N) := by positivity
  have he := mul_le_mul_of_nonneg_right hn' (show 0 ≤ B*2^(3*N)*y^5 by positivity)
  have he' := mul_le_mul_of_nonneg_right hi (show 0 ≤ B*y^5 by positivity)
  have hp : B*y^5 ≤ B*2^(3*N)*y^5 := by
    have h1 : (1:ℤ) ≤ 2^(3*N) := by omega
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb h1) (by positivity)
  linarith only [he,he',hp,show 0 ≤ B*2^(3*N)*y^5 by positivity]

set_option maxHeartbeats 1800000 in
theorem largeBound {N d : ℕ} {y : ℤ} (hy : 0 < y)
    (h : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(2658455991569831745807614120560689152*2^d*2^(3*N)*y^5))) :
    y ≤ (2:ℤ)^(7*d+3*N+215) := by
  have hh : (7:ℤ)*720*3600^6*2658455991569831745807614120560689152 ≤ 2^215 := by norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hy 5)
  rw [show y * y^5 = y^6 by ring]
  refine h.trans ?_
  rw [pow_add, pow_add, show 7*d = d*7 by omega, pow_mul (2:ℤ) d 7]
  calc
    _ = 7*720*3600^6*2658455991569831745807614120560689152 * (((2:ℤ)^d)^7*2^(3*N)*y^5) := by ring
    _ ≤ 2^215 * (((2:ℤ)^d)^7*2^(3*N)*y^5) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem sep_box {r s : Profile} {R N d : ℕ} {a b x y : ℤ} {p t : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (va : padicValInt p a = 0) (vb : padicValInt p b = t) (ht : t = 2 ∨ t = 4)
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x) (eq : a * f s y = b * f r x)
    (hn : N ≤ 8100) (hs : R+5 ≤ N) (hlg : 2^(7*d+3*N+215) < x)
    {T : Table} (hT : ∀ i j, |T i j| ≤ 2^d) (nz : ∃ i j, (i,j) ∈ box R ∧ T i j ≠ 0) :
    val (box R) T x y ≠ 0 := by
  intro hz
  obtain ⟨l,hl,hc,hhi⟩ := leading nz
  have hp := top_bound hx hy hy' hT (by omega : R ≤ N) (hl.trans hs) hhi hz
  have h0 : 0 < y := by omega
  let C := row7 R l T
  have hc' (j : Fin 7) : |C j| ≤ 2^d := coefs hT j
  have hmatrix (i j : Fin 7) : |rot a b C i j| ≤ 3600 * 2^d := by
    simp only [rot, Matrix.of_apply, abs_mul]
    refine mul_le_mul ?_ (hc' _) (abs_nonneg _) (by norm_num)
    split <;> rw [abs_le] <;> omega
  have hpb : |b * (∑ j, C j * mon x y j)| ≤ 39600000*N*2^d*2^(3*N)*y^5 := by
    rw [abs_mul, abs_of_pos hb]
    refine (mul_le_mul (show b ≤ 3600 by omega) hp (abs_nonneg _) (by norm_num)).trans ?_
    apply le_of_eq;ring
  have hz' (i : Fin 7) : |(rot a b C *ᵥ mon x y) i| ≤
      2658455991569831745807614120560689152*2^d*2^(3*N)*y^5 := by
    exact (rot_control hx hy (by positivity) (by positivity) (by positivity) hc'
      (near_entry hx hy ha hb hab eq) hpb i).trans (uniform_new h0 (by positivity) hn i)
  have nd := rot_regular ha.ne' hb.ne' va vb ht hc
  have hh := matrixLower _ _ hmatrix nd hz'
  have h6 : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(2658455991569831745807614120560689152*2^d*2^(3*N)*y^5)) := by
    simpa only [mon, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul] using hh
  exact (not_lt_of_ge (hy.trans (largeBound h0 h6))) hlg


set_option maxHeartbeats 1800000 in
theorem entry_small (r s : Profile) {d h : ℕ} {a b : ℤ} {T : Table}
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (ht : ∀ i j, |T i j| ≤ 2^d) (e : d+114=h) (i j : ℕ) :
    |entry r s a b T i j| ≤ 2^h := by
  refine (entry_bound r s ha hb hab ht i j).trans ?_
  rw [← e,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

set_option maxHeartbeats 1500000 in
theorem common_grid {r s : Profile} {N R d h C D H L : ℕ} {a b x y g : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601) (hr : Regular a b)
    (hx : 0<x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (eq : (a:ℤ)*f s y=(b:ℤ)*f r x) (hl : 2^L ≤ x)
    (gx : g ∣ x) (gy : g ∣ y) (hn : R+6 ≤ N)
    (nt : 0 < (tri (N-1)).card) (card : (d+116)*(fringe N R).card ≤ d*(tri (N-1)).card)
    (hd : d+114=h) (dr : R+5 ≤ D) (dd : D ≤ 8100)
    (hc : R*7 ≤ 2^C) (hh : h+C+3*D=H) (ll : 7*h+3*D+215 < L) :
    g^N ≤ 2^H*x^D := by
  have ha' : (0:ℤ)<a := by exact_mod_cast ha
  have hb' : (0:ℤ)<b := by exact_mod_cast hb
  have hab' : (a:ℤ)+b ≤ 3601 := by exact_mod_cast hab
  have hx' : (0:ℤ)<x := by exact_mod_cast hx
  have hy₁ : (x:ℤ) ≤ y := by exact_mod_cast hy
  have hy₂ : (y:ℤ) ≤ 8*x := by exact_mod_cast hy'
  obtain ⟨T,ht⟩ := exists_sTable r s ha' hb' hab' nt card
  obtain ⟨p,hp,va,vb⟩ := val_spec hr
  have : Fact p.Prime := ⟨hp⟩
  have ceiling : (2:ℤ)^(7*h+3*D+215) < x := by
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℤ)<2) ll) (by exact_mod_cast hl)
  have size := entry_small r s ha' hb' hab' ht.bound hd
  refine recover_div (rect_dvd ht hn eq (by exact_mod_cast gx) (by exact_mod_cast gy)) ?_
    (scale hx' hy₁ hy₂ size dr hc hh)
  exact sep_box ha' hb' hab' va rfl vb hx' hy₁ hy₂ eq dd dr ceiling size (first_entry ha' ht)


end
end WingHeight

namespace WingHeight
open FoldHeight DoubleZero Finset SevenTangent
noncomputable section

def coef (z u : ℤ) : Fin 8 → ℤ :=
  ![0,1296*z^6-7056*u*z^5+10227*u^2*z^4-5776*u^3*z^3+1470*u^4*z^2-168*u^5*z+7*u^6,
   -3528*z^5+10227*u*z^4-8664*u^2*z^3+2940*u^3*z^2-420*u^4*z+21*u^5,
   3409*z^4-5776*u*z^3+2940*u^2*z^2-560*u^3*z+35*u^4,
   -1444*z^3+1470*u*z^2-420*u^2*z+35*u^3, 294*z^2-168*u*z+21*u^2,
   -28*z+7*u,1]
def con (z u : ℤ) := u*(u-z)^2*(u-4*z)^2*(u-9*z)^2

def fits (z u : ℤ) : Bool :=
   decide (coef z u 1 ≠ 0 ∧ ∀ k : Fin 8, |coef z u k| ≤ 2^98)

def makeP (z u : ℤ) (h : fits z u = true) : Profile :=
  ⟨coef z u,rfl,(of_decide_eq_true h).1,rfl,(of_decide_eq_true h).2⟩

def centre : Profile :=
  ⟨![0,-36,0,49,0,-14,0,1],rfl, by decide,rfl,by decide⟩

set_option maxHeartbeats 1800000 in
theorem f_centre (x : ℤ) : f centre x=F x := by
  simp [f,Finset.sum_range_succ,centre,c,SevenTangent.F]
  <;> ring

set_option maxHeartbeats 1600000 in
theorem f_make (z u x : ℤ) (h : fits z u = true) :
    f (makeP z u h) (z*x^2-u) = z^7*(F x)^2-con z u := by
  simp [f,Finset.sum_range_succ,makeP,c,coef,con,SevenTangent.F]
  <;> ring

def ok (a b z : ℤ) : Bool :=
  fits z (7*a^2) && fits z (7*b^2) &&
  decide (a^2*con z (7*b^2)=b^2*con z (7*a^2) ∧
    2 ≤ z ∧ z ≤ 4096 ∧ 0 < a ∧ a < b ∧ b ≤ 60)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1600000 in
theorem listFits : rs.all (fun r =>
    let a : ℤ := r.1
    let b : ℤ := r.2
    [SevenTangent.c a b,SevenTangent.c a (-b)].all fun z => z == 7 || ok a b z)
    = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem getFits {a b : ℕ} {z : ℤ} (hr : (a,b) ∈ rs)
    (hs : z = SevenTangent.c a b ∨ z = SevenTangent.c a (-(b:ℤ))) (ne : z ≠ 7) :
    ok a b z = true := by
  have h := List.all_eq_true.mp listFits (a,b) hr
  have mem : z ∈ [SevenTangent.c a b, SevenTangent.c a (-(b:ℤ))] := by simp [hs]
  have k := List.all_eq_true.mp h z mem
  simp only [Bool.or_eq_true,beq_iff_eq] at k
  exact k.resolve_left ne

set_option maxHeartbeats 1800000 in
theorem changeVar {a b z X Y : ℤ} (v : ok a b z = true) (he : a*F Y=b*F X) :
    ∃ r s : Profile, a^2 * f s (U b z Y)=b^2 * f r (U a z X) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_iff] at v
  refine ⟨makeP z _ v.1.1, makeP z _ v.1.2, ?_⟩
  unfold U
  rw [f_make,f_make]
  linear_combination z^7*(a*F Y+b*F X)*he - v.2.1

end
end WingHeight

namespace WingHeight
open FoldHeight DoubleZero SevenTangent
noncomputable section

def rawBound (m : Bool) (L N D H : ℕ) : Prop :=
  ∀ {a b x y g : ℕ}, 0<a → 0<b → a+b ≤ 3601 → Regular a b →
      0<x → x ≤ y → y ≤ 8*x →
      (if m then ((a:ℤ)*pol y=(b:ℤ)*pol x)
       else (∃ r s : Profile, (a:ℤ)*f s y=(b:ℤ)*f r x)) →
      2^L ≤ x → g ∣ x → g ∣ y → g^N ≤ 2^H*x^D

set_option maxHeartbeats 1800000 in
theorem midA : rawBound false 1213419 328 57 172980 := by
  intro a b x y g ha hb hab hr hx hy hy' he hl gx gy
  simp only [Bool.false_eq_true, if_false] at he
  obtain ⟨r,s,he⟩ := he
  refine common_grid (R:=52) (d:=172686) (h:=172800) (C:=9) (L:=1213419)
    ha hb hab hr hx hy hy' he hl gx gy (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size]; decide
  · rw [row_count (by decide),tri_size]; decide

set_option maxHeartbeats 1800000 in
theorem midB : rawBound false 251840000 4724 685 35948295 := by
  intro a b x y g ha hb hab hr hx hy hy' he hl gx gy
  simp only [Bool.false_eq_true, if_false] at he
  obtain ⟨r,s,he⟩ := he
  refine common_grid (R:=680) (d:=35946113) (h:=35946227) (C:=13) (L:=251840000)
    ha hb hab hr hx hy hy' he hl gx gy (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size]; decide
  · rw [row_count (by decide),tri_size]; decide

set_option maxHeartbeats 1800000 in
theorem wingA : rawBound false 2426838 437 72 345563 := by
  intro a b x y g ha hb hab hr hx hy hy' he hl gx gy
  simp only [Bool.false_eq_true, if_false] at he
  obtain ⟨r,s,he⟩ := he
  refine common_grid (R:=67) (d:=345224) (h:=345338) (C:=9) (L:=2426838)
    ha hb hab hr hx hy hy' he hl gx gy (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size]; decide
  · rw [row_count (by decide),tri_size]; decide

set_option maxHeartbeats 1800000 in
theorem wingB : rawBound false 503680000 6774 978 71923419 := by
  intro a b x y g ha hb hab hr hx hy hy' he hl gx gy
  simp only [Bool.false_eq_true, if_false] at he
  obtain ⟨r,s,he⟩ := he
  refine common_grid (R:=973) (d:=71920358) (h:=71920472) (C:=13) (L:=503680000)
    ha hb hab hr hx hy hy' he hl gx gy (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size]; decide
  · rw [row_count (by decide),tri_size]; decide

set_option maxHeartbeats 1800000 in
theorem foldA : rawBound true 2426837 1049 310 347443 := by
  intro a b x y g ha hb hab hr hx hy hy' he hl gx gy
  simp only [if_true] at he
  refine common_bound (R:=305) (d:=346478) (h:=346501) (C:=12) (L:=2426837)
    ha hb hab hr hx hy hy' he hl gx gy (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size]; decide
  · rw [row_count (by decide),tri_size]; decide

set_option maxHeartbeats 1800000 in
theorem foldB : rawBound true 503679999 4014 1153 21470346 := by
  intro a b x y g ha hb hab hr hx hy hy' he hl gx gy
  simp only [if_true] at he
  refine common_bound (R:=1148) (d:=21466851) (h:=21466874) (C:=13) (L:=503679999)
    ha hb hab hr hx hy hy' he hl gx gy (by decide) ?_ ?_ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size]; decide
  · rw [row_count (by decide),tri_size]; decide

set_option maxHeartbeats 1800000 in
theorem intBound {m : Bool} {L N D H a b : ℕ} {x y g : ℤ} (h : rawBound m L N D H)
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601) (hr : Regular a b)
    (hx : 0<x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (he : if m then ((a:ℤ)*pol y=(b:ℤ)*pol x)
       else (∃ r s : Profile, (a:ℤ)*f s y=(b:ℤ)*f r x))
    (hl : 2^L ≤ x) (hg : 0 ≤ g) (gx : g ∣ x) (gy : g ∣ y) :
    g^N ≤ 2^H*x^D := by
  lift x to ℕ using hx.le
  lift y to ℕ using (hx.le.trans hy)
  lift g to ℕ using hg
  have v := h (x:=x) (y:=y) (g:=g) ha hb hab hr
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hy') he
    (by exact_mod_cast hl) (by exact_mod_cast gx) (by exact_mod_cast gy)
  exact_mod_cast v

set_option maxHeartbeats 1800000 in
theorem toPower {G X : ℤ} {E N H D L M : ℕ}
    (hg : 0 ≤ G) (hx : 2^E ≤ X) (hb : G^N ≤ 2^H * X^D)
    (_hN : 0 < N) (ds : D*1000+M=L*N)
    (s : (H+64*N)*1000 < E*M) :
    (2^64*G)^1000 < X^L := by
  have hx0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have h' : (2^64*G)^N ≤ 2^(H+64*N) * X^D := by
    rw [mul_pow,←pow_mul,pow_add]
    rw [mul_comm ((2:ℤ)^H), mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  apply lt_of_pow_lt_pow_left₀ N (by positivity)
  calc
    _ = ((2^64*G)^N)^1000 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 1000]
    _ ≤ (2^(H+64*N) * X^D)^1000 := pow_le_pow_left₀ (by positivity) h' _
    _ = X^(D*1000) * 2^((H+64*N)*1000) := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm]
    _ < X^(D*1000) * (2^E)^M := by
      rw [← pow_mul]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) s) (by positivity)
    _ ≤ X^(D*1000) * X^M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)
    _ = _ := by rw [←pow_add,ds,pow_mul]

end
end WingHeight

namespace WingHeight
open FoldHeight DoubleZero SevenTangent
noncomputable section

set_option maxHeartbeats 1800000 in
theorem big {E : ℕ} {X : ℤ} (e : 15 ≤ E) (x : 2^E ≤ X) : 32768 ≤ X := by
  exact (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) e).trans x

set_option maxHeartbeats 1800000 in
theorem nonneg (x y : ℤ) : 0 ≤ G x y := by unfold G; omega

set_option maxHeartbeats 1800000 in
theorem sizeU {a b z X Y : ℤ} (v : ok a b z = true)
    (h : 32768 ≤ X) (h' : X < Y) (up : Y ≤ 2*X) :
    X^2 ≤ U a z X ∧ U a z X ≤ U b z Y ∧ U b z Y ≤ 8 * U a z X ∧
      U a z X ≤ 2^12 * X^2 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_iff] at v
  obtain ⟨_,_,hz,hz',ha,hb,hb'⟩ := v
  have h₀ : X ≤ X^2 := by nlinarith
  have h₁ : X ≤ Y^2-X^2 := by nlinarith
  have h₂ : Y^2 ≤ 4*X^2 := by nlinarith
  have h₃ : 7*b^2 ≤ 25200 := by nlinarith
  have h₄ : 7*a^2 ≤ 25200 := by nlinarith
  have h₅ := mul_le_mul_of_nonneg_right hz (sq_nonneg X)
  have h₆ := mul_le_mul_of_nonneg_right hz (show 0 ≤ Y^2-X^2 by omega)
  have h₇ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ z by omega)
  have h₈ := mul_le_mul_of_nonneg_right hz' (sq_nonneg X)
  unfold U
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

set_option maxHeartbeats 1800000 in
theorem grow {E N H D L M : ℕ} {g x X : ℤ}
    (hx : 2^E ≤ X) (h : g^N ≤ 2^H*x^D) (gx : 0 ≤ g)
    (sx : 0 ≤ x) (ub : x ≤ 2^12*X^2)
    (hn : 0<N) (de : (2*D)*1000+M=L*N)
    (hs : (H+12*D+64*N)*1000 < E*M) :
    (2^64*g)^1000 < X^L := by
  apply toPower gx hx _ hn de hs
  refine h.trans ?_
  rw [pow_add (2:ℤ) H, pow_mul (2:ℤ) 12 D,pow_mul X 2 D,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sx ub _) (by positivity)

set_option maxHeartbeats 1800000 in
theorem wingPower {E N H D L M a b : ℕ} {X Y z : ℤ}
    (h : rawBound false (E*2) N D H)
    (e : 15 ≤ E) (hx : 2^E ≤ X) (hy : X < Y) (hu : Y ≤ 2*X)
    (hr : (a,b) ∈ rs) (he : (a:ℤ)*F Y=b*F X) (v : ok a b z = true)
    (hn : 0<N) (de : (2*D)*1000+M=L*N)
    (hs : (H+12*D+64*N)*1000 < E*M) :
    (2^64*G (U a z X) (U b z Y))^1000 < X^L := by
  have hp := big e hx
  obtain ⟨ha,hb,hab,hspec⟩ := select_prime hr
  obtain ⟨s,t,w,ub⟩ := sizeU v hp hy hu
  have pos : 0 < U a z X := lt_of_lt_of_le (by nlinarith : 0 < X^2) s
  have hx' : 2^(E*2) ≤ U a z X := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hx 2).trans s
  have j := intBound h ha hb hab hspec pos t w (by
    simp only [Bool.false_eq_true, if_false,Nat.cast_pow]
    exact changeVar v he) hx' (nonneg _ _) (gl _ _) (gr _ _)
  exact grow hx j (nonneg _ _) pos.le ub hn de hs

set_option maxHeartbeats 1800000 in
theorem centrePower {E N H D L M : ℕ} {X Y : ℤ}
    (h : rawBound false E N D H) (hx : 2^E ≤ X) (hy : X < Y) (hu : Y ≤ 2*X)
    (he : F Y=4*F X)
    (hn : 0<N) (de : D*1000+M=L*N)
    (hs : (H+64*N)*1000 < E*M) :
    (2^64*G X Y)^1000 < X^L := by
  have pos : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hr : Regular 1 4 := ⟨2,by decide⟩
  have j := intBound h (by decide) (by decide) (by decide) hr pos hy.le (by omega)
    (by simp only [Bool.false_eq_true, if_false]; exact ⟨centre,centre,by rw [f_centre,f_centre]; norm_num [he]⟩)
    hx (nonneg _ _) (gl _ _) (gr _ _)
  exact toPower (nonneg _ _) hx j hn de hs

set_option maxHeartbeats 1800000 in
theorem polSq (X : ℤ) : pol (X^2-4) = (F X)^2 := by
  unfold pol F
  ring

set_option maxHeartbeats 1800000 in
theorem foldPower {E N H D L M a b : ℕ} {X Y : ℤ}
    (h : rawBound true (E*2-1) N D H)
    (e : 15 ≤ E) (hx : 2^E ≤ X) (hy : X < Y) (hu : Y ≤ 2*X)
    (hr : (a,b) ∈ rs) (he : (a:ℤ)*F Y=b*F X)
    (hn : 0<N) (de : (2*D)*1000+M=L*N)
    (hs : (H+12*D+64*N)*1000 < E*M) :
    (2^64*G (X^2-4) (Y^2-4))^1000 < X^L := by
  obtain ⟨ha,hb,hab,hspec⟩ := select_prime hr
  have hp := big e hx
  have hl : 2^(E*2-1) ≤ X^2-4 := by
    have hh := pow_le_pow_left₀ (by positivity) hx 2
    rw [←pow_mul,show E*2=E*2-1+1 by omega,pow_succ] at hh
    nlinarith
  have pos : 0 < X^2-4 := by nlinarith
  have j := intBound (x:=X^2-4) (y:=Y^2-4) h ha hb hab hspec pos (by nlinarith)
    (by nlinarith) (by
      simp only [if_true,polSq,Nat.cast_pow,← mul_pow,he]) hl (nonneg _ _) (gl _ _) (gr _ _)
  exact grow hx j (nonneg _ _) pos.le (by nlinarith) hn de hs

end
end WingHeight

namespace WingHeight
open SevenTangent
noncomputable section

set_option maxHeartbeats 1800000 in
theorem fProd (x : ℤ) : F x = x*(x^2-1)*(x^2-4)*(x^2-9) := by
  unfold F; ring

set_option maxHeartbeats 1800000 in
theorem belowTwo {X Y : ℤ} (hx : 4 ≤ X) (he : F Y=4*F X) : Y ≤ 2*X := by
  by_contra! hn
  have hp : 0 < X := by omega
  have hs : 9 < X^2 := by nlinarith
  have hy : 4*X^2 < Y^2 := by nlinarith
  have h1 : X^2-1 ≤ Y^2-1 := by omega
  have h2 : X^2-4 ≤ Y^2-4 := by omega
  have h3 : 4*(X^2-9) ≤ Y^2-9 := by omega
  have t1 : 0 < X^2-1 := by omega
  have t2 : 0 < X^2-4 := by omega
  have t3 : 0 < X^2-9 := by omega
  have v : 4*F X < F Y := by
    rw [fProd,fProd,show 4*(X*(X^2-1)*(X^2-4)*(X^2-9)) =
      X*(X^2-1)*(X^2-4)*(4*(X^2-9)) by ring]
    apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    all_goals first | positivity | omega | gcongr <;> omega
  exact (ne_of_lt v) he.symm

def Rates (X Y : ℤ) (r s : ℕ) : Prop :=
  (2^64*G X Y)^1000 < X^r ∧
  (2^64*G (X^2-4) (Y^2-4))^1000 < X^s ∧
  (2^64*G (U 1 21 X) (U 4 21 Y))^1000 < X^(r+r) ∧
  (2^64*G (U 1 13 X) (U 4 13 Y))^1000 < X^(r+r)

set_option maxHeartbeats 1800000 in
theorem ratesA {X Y : ℤ} (hx : 2^1213419 ≤ X) (hy : X < Y) (he : F Y=4*F X) :
    Rates X Y 175 592 := by
  have h0 := big (by decide) hx
  have hu := belowTwo (le_trans (by decide : (4:ℤ) ≤ 32768) h0) he
  have h4 : ((1:ℕ),(4:ℕ)) ∈ FoldHeight.rs := by decide
  have e : ((1:ℕ):ℤ)*F Y=((4:ℕ):ℤ)*F X := by norm_num [he]
  refine ⟨centrePower (M:=400) midA hx hy hu he (by decide) (by decide) (by decide),
    foldPower (M:=1008) (E:=1213419) foldA (by decide) hx hy hu h4 e
      (by decide) (by decide) (by decide),?_,?_⟩
  · exact wingPower (z:=21) (M:=8950) (E:=1213419) wingA (by decide) hx hy hu h4 e
      (by decide) (by decide) (by decide) (by decide)
  · exact wingPower (z:=13) (M:=8950) (E:=1213419) wingA (by decide) hx hy hu h4 e
      (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1800000 in
theorem largeRates {X Y : ℤ} {E : ℕ}
    (m : rawBound false E 4724 685 35948295)
    (w : rawBound false (E*2) 6774 978 71923419)
    (f : rawBound true (E*2-1) 4014 1153 21470346)
    (eq : E=251840000) (hx : 2^E ≤ X) (hy : X < Y) (he : F Y=4*F X) :
    Rates X Y 146 575 := by
  have h0 := big (by omega) hx
  have hu := belowTwo (le_trans (by decide : (4:ℤ) ≤ 32768) h0) he
  have h4 : ((1:ℕ),(4:ℕ)) ∈ FoldHeight.rs := by decide
  have e : ((1:ℕ):ℤ)*F Y=((4:ℕ):ℤ)*F X := by norm_num [he]
  refine ⟨centrePower (M:=4704) m hx hy hu he (by decide) (by decide) (by rw [eq];decide),
    foldPower (M:=2050) (E:=E) f (by omega) hx hy hu h4 e
      (by decide) (by decide) (by rw [eq];decide),?_,?_⟩
  · exact wingPower (z:=21) (M:=22008) (E:=E) w (by omega) hx hy hu h4 e
      (by decide) (by decide) (by decide) (by rw [eq];decide)
  · exact wingPower (z:=13) (M:=22008) (E:=E) w (by omega) hx hy hu h4 e
      (by decide) (by decide) (by decide) (by rw [eq];decide)


end
end WingHeight

namespace WingHeight
open SevenTangent

def Short (X d : ℤ) (lo hi : ℕ) : Prop :=
  0 < d ∧ X^lo < d^1000 ∧ d^1000 < X^hi

set_option maxHeartbeats 1800000 in
theorem gpos {x y : ℤ} (h : 0 < x) : 0 < G x y := by
  unfold G
  exact_mod_cast Int.gcd_pos_of_ne_zero_left y h.ne'

set_option maxHeartbeats 1800000 in
theorem lower3 {X H D E J : ℤ} {r l : ℕ} (hx : 0<X) (hp : 0<H)
    (hd : 0<D) (he : 0<E) (hj : 0<J)
    (inv : X ≤ H*(864000*(D*E*J)))
    (ch : (2^64*H)^1000 < X^r)
    (ce : E^1000 < X^(r+r)) (cj : J^1000 < X^(r+r))
    (idx : r+(r+r)+(r+r)+l=1000) : X^l < D^1000 := by
  by_contra! lim
  have a : X ≤ 2^64*H*E*J*D := calc
    _ ≤ H*(864000*(D*E*J)) := inv
    _ = 864000*(H*E*J*D) := by ring
    _ ≤ (2:ℤ)^64*(H*E*J*D) :=
      mul_le_mul_of_nonneg_right (by decide) (by positivity)
    _ = _ := by ring
  have b := pow_le_pow_left₀ hx.le a 1000
  rw [mul_pow,mul_pow,mul_pow] at b
  have h1 := mul_lt_mul_of_pos_right ch (pow_pos he 1000)
  have h2 := lt_trans h1 (mul_lt_mul_of_pos_left ce (pow_pos hx r))
  have h3 := lt_trans (mul_lt_mul_of_pos_right h2 (pow_pos hj 1000))
    (mul_lt_mul_of_pos_left cj (by positivity))
  have h4 := lt_of_lt_of_le (mul_lt_mul_of_pos_right h3 (pow_pos hd 1000))
    (mul_le_mul_of_nonneg_left lim (by positivity))
  rw [←pow_add,←pow_add,←pow_add,idx] at h4
  exact not_lt_of_ge b h4

set_option maxHeartbeats 1800000 in
theorem upper3 {X D C : ℤ} {r : ℕ} (hd : 0<D) (hc : 0<C)
    (div : D ∣ 60*C) (up : (2^64*C)^1000 < X^(r+r)) :
    D^1000 < X^(r+r) := by
  have e := Int.le_of_dvd (by positivity) div
  have f : D ≤ 2^64*C := e.trans (mul_le_mul_of_nonneg_right (by decide) hc.le)
  exact lt_of_le_of_lt (pow_le_pow_left₀ hd.le f _) up

set_option maxHeartbeats 1800000 in
theorem central3 {X D C : ℤ} {r : ℕ} (hd : 0<D) (hc : 0<C)
    (div : D ∣ 15*C^2) (up : (2^64*C)^1000 < X^r) :
    D^1000 < X^(r+r) := by
  have e := Int.le_of_dvd (by positivity) div
  have f : D ≤ (2^64*C)*(2^64*C) := by
    rw [←sq,mul_pow]
    exact e.trans (mul_le_mul_of_nonneg_right (by decide) (by positivity))
  rw [pow_add]
  have v := pow_le_pow_left₀ hd.le f 1000
  rw [mul_pow] at v
  exact lt_of_le_of_lt v
    ((mul_lt_mul_of_pos_right up (by positivity)).trans
      (mul_lt_mul_of_pos_left up ((by positivity : (0:ℤ)<(2^64*C)^1000).trans up)))

set_option maxHeartbeats 1800000 in
theorem tallOther {X g C d e : ℤ} {s u v : ℕ} (hx : 0<X) (hg : 0<g)
    (hd : 0<d) (he : 0<e) (hc : X ≤ g*C) (f : C=d*e)
    (bg : (2^64*g)^1000 < X^s) (bd : d^1000 < X^u)
    (idx : s+u+v=1000) : X^v < e^1000 := by
  have bg' : g^1000 < X^s :=
    lt_of_le_of_lt (pow_le_pow_left₀ hg.le
      (le_mul_of_one_le_left hg.le (by decide : (1:ℤ)≤2^64)) _) bg
  rw [f,←mul_assoc] at hc
  have b := pow_le_pow_left₀ hx.le hc 1000
  rw [mul_pow,mul_pow] at b
  by_contra! lim
  have h := (mul_lt_mul_of_pos_right bg' (pow_pos hd 1000)).trans
    (mul_lt_mul_of_pos_left bd (pow_pos hx s))
  have z := lt_of_lt_of_le (mul_lt_mul_of_pos_right h (pow_pos he 1000))
    (mul_le_mul_of_nonneg_left lim (by positivity))
  rw [←pow_add,←pow_add,idx] at z
  exact not_lt_of_ge b z
end WingHeight

namespace WingHeight
open SevenTangent
set_option maxHeartbeats 1800000 in
theorem specializeM {E : ℕ} (eq : E=251840000) : rawBound false E 4724 685 35948295 := by
  subst E
  exact midB

set_option maxHeartbeats 1800000 in
theorem specializeW {E : ℕ} (eq : E=251840000) : rawBound false (E*2) 6774 978 71923419 := by
  have hi : 503680000 = E*2 := by omega
  rw [← hi]
  exact @wingB

set_option maxHeartbeats 1800000 in
theorem specializeF {E : ℕ} (eq : E=251840000) : rawBound true (E*2-1) 4014 1153 21470346 := by
  have hi : 503679999 = E*2-1 := by omega
  rw [← hi]
  exact @foldB

set_option maxHeartbeats 1800000 in
theorem ratesB {X Y : ℤ} {E : ℕ} (eq : E = 251840000) :
    2^E ≤ X → X < Y → F Y=4*F X → Rates X Y 146 575 :=
  largeRates (specializeM eq) (specializeW eq) (specializeF eq) eq
end WingHeight

namespace WingHeight
open SevenTangent

def C₁ (p q : ℤ) := L 1 4 21 p q
def C₂ (p q : ℤ) := L 1 4 13 p q

set_option maxHeartbeats 1800000 in
theorem c_one (p q : ℤ) : C₁ p q = (11*p+4*q)*7 := by unfold C₁ L; ring
set_option maxHeartbeats 1800000 in
theorem c_two (p q : ℤ) : C₂ p q = (3*p+4*q)*15 := by unfold C₂ L; ring

set_option maxHeartbeats 1800000 in
theorem ranges {X Y p q t : ℤ} {r s l : ℕ}
    (hx : 32768 ≤ X) (hy : X < Y) (he : F Y = 4*F X)
    (hq : G (X^2-4) (Y^2-4)*q=X^2-4) (hp : G (X^2-4) (Y^2-4)*p=Y^2-4)
    (ht : G X Y*t=4*X-Y) (rates : Rates X Y r s)
    (idx : r+(r+r)+(r+r)+l=1000) :
    Short X (G (p-q) t) l (r+r) ∧
    Short X (G (C₁ p q) t) l (r+r) ∧ Short X (G (C₂ p q) t) l (r+r) := by
  have hu := belowTwo (by omega : 4 ≤ X) he
  have hx0 : 0 < X := by omega
  have h := gpos (y:=Y) hx0
  have line : G X Y*t=4*X-1*Y := by rw [one_mul,ht]
  have tp : 0<t := by nlinarith
  have pg (z : ℤ) : 0<G z t := by
    unfold G
    exact_mod_cast Int.gcd_pos_of_ne_zero_right z tp.ne'
  have pv (z : ℤ) (z1 : 1 ≤ z) : 0<G (U 1 z X) (U 4 z Y) := by
    apply gpos
    unfold U
    nlinarith [mul_le_mul_of_nonneg_right z1 (sq_nonneg X)]
  obtain ⟨rh,_,r1,r2⟩ := rates
  have m0 := upperZero hq hp line
  have m1 := upperWings hq hp line 21
  have m2 := upperWings hq hp line 13
  norm_num only [show ((4:ℤ)^2-1^2)*1^2=15 by decide,show 4*((4:ℤ)^2-1^2)=60 by decide]
    at m0 m1 m2
  have b0 := central3 (pg (p-q)) h m0 rh
  have b1 := upper3 (r:=r) (pg (C₁ p q)) (pv 21 (by decide)) m1 r1
  have b2 := upper3 (r:=r) (pg (C₂ p q)) (pv 13 (by decide)) m2 r2
  have tr : t ∣ 864000*(G (p-q) t * G (C₁ p q) t * G (C₂ p q) t) := by
    have tr0 := transfer (by rw [one_mul,he] : 1*F Y = 4*F X) hq hp h.ne' line
    rw [show K 1 4=864000 by decide,show SevenTangent.c 1 4=21 by decide,
      show SevenTangent.c 1 (-4)=13 by decide] at tr0
    exact tr0
  have inv := lt_of_lt_of_le (show X < G X Y*t by omega)
    (mul_le_mul_of_nonneg_left (Int.le_of_dvd
      (by have pd0 := pg (p-q); have pd1 := pg (C₁ p q); have pd2 := pg (C₂ p q); positivity) tr) h.le)
  refine ⟨⟨pg _,lower3 hx0 h (pg _) (pg _) (pg _) inv.le rh b1 b2 idx,b0⟩,
    ⟨pg _,lower3 hx0 h (pg _) (pg _) (pg _) ?_ rh b0 b2 idx,b1⟩,
    ⟨pg _,lower3 hx0 h (pg _) (pg _) (pg _) ?_ rh b0 b1 idx,b2⟩⟩
  · apply le_trans inv.le; exact le_of_eq (by ring)
  · apply le_trans inv.le; exact le_of_eq (by ring)
end WingHeight

namespace WingHeight
open SevenTangent

def fZ (x : ℕ) := x^2-4
def fQ (x : ℕ) := x*(x^2-1)*(x^2-9)

set_option maxHeartbeats 1800000 in
theorem frac {p q x y : ℕ} (c : Nat.gcd q p=1)
    (e : x*p=y*q) (h : 0<x) :
    Nat.gcd x y*q=x ∧ Nat.gcd x y*p=y := by
  have cp : Nat.Coprime q p := c
  have v : q ∣ x := cp.dvd_of_dvd_mul_right (by rw [e]; exact Nat.dvd_mul_left _ _)
  obtain ⟨g,eg⟩ := v
  have q0 : 0<q := Nat.pos_of_dvd_of_pos (show q ∣ x from ⟨g,eg⟩) h
  have gy : y=g*p := by
    apply Nat.eq_of_mul_eq_mul_left q0
    rw [mul_comm q y,←e,eg,Nat.mul_assoc]
  rw [show x=g*q by rw [eg,mul_comm],gy,Nat.gcd_mul_left,c,mul_one]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1800000 in
theorem castZ {x : ℕ} (h : 4 ≤ x) : (fZ x : ℤ)=(x:ℤ)^2-4 := by
  unfold fZ
  have h4 : 4 ≤ x^2 := by nlinarith
  rw [Nat.cast_sub h4,Nat.cast_pow];norm_num

set_option maxHeartbeats 1800000 in
theorem castF {x : ℕ} (h : 4 ≤ x) : ((fQ x*fZ x:ℕ) : ℤ) = F x := by
  have h1 : 1 ≤ x^2 := by nlinarith
  have h9 : 9 ≤ x^2 := by nlinarith
  rw [Nat.cast_mul,castZ h]
  unfold fQ
  push_cast [Nat.cast_sub h1,Nat.cast_sub h9]
  rw [fProd]
  ring

set_option maxHeartbeats 1800000 in
theorem bridge {x y p q : ℕ} (hx : 4≤x) (hy : x+7≤y) (cop : Nat.gcd q p=1)
    (hz : fZ x*p=fZ y*q) (he : fQ y*p=4*fQ x*q) :
    F y=4*F x ∧ G ((x:ℤ)^2-4) ((y:ℤ)^2-4)*q=(x:ℤ)^2-4 ∧
      G ((x:ℤ)^2-4) ((y:ℤ)^2-4)*p=(y:ℤ)^2-4 := by
  have x4 : 4<x^2 := by nlinarith
  obtain ⟨r,s⟩ := frac cop hz (by unfold fZ; omega)
  have hy' : 4≤y := by omega
  have u : fQ y*fZ y = 4*(fQ x*fZ x) := by
    calc
      _ = fQ y*p*Nat.gcd (fZ x) (fZ y) := by rw [mul_assoc,mul_comm p,s]
      _ = _ := by rw [he,mul_assoc _ q,mul_comm q,r,mul_assoc]
  have gc (a b : ℕ) : G a b = (Nat.gcd a b:ℤ) := by rfl
  refine ⟨?_,?_⟩
  · rw [←castF hx,←castF hy']
    exact_mod_cast u
  · rw [←castZ hx,←castZ hy',gc]
    exact_mod_cast And.intro r s

set_option maxHeartbeats 1800000 in
theorem line4 {X Y : ℤ} (hx : 4≤X) (e : F Y=4*F X) :
    ∃ t : ℤ, 0<t ∧ G X Y*t=4*X-Y := by
  have hu := belowTwo hx e
  have gp := gpos (y:=Y) (by omega : 0<X)
  have v : G X Y ∣ 4*X-Y := Int.dvd_sub (by rw [mul_comm]; exact keep (gl _ _) _) (gr _ _)
  obtain ⟨t,ht⟩ := v
  exact ⟨t,by nlinarith,ht.symm⟩

set_option maxHeartbeats 1800000 in
theorem cases4 {X Y p q n r : ℤ}
    (hq : G (X^2-4) (Y^2-4)*q=X^2-4) (hp : G (X^2-4) (Y^2-4)*p=Y^2-4)
    (hx : 4 ≤ X) (hy : X<Y)
    (hn : (n=p-q ∧ r=1) ∨ (n=11*p+4*q ∧ r=7) ∨ (n=3*p+4*q ∧ r=15)) :
    0<n*r ∧ X ≤ G (X^2-4) (Y^2-4)*(n*r) ∧
    (n*r=p-q ∨ n*r=C₁ p q ∨ n*r=C₂ p q) := by
  have hg := gpos (y:=Y^2-4) (by nlinarith : 0<X^2-4)
  have gap : X ≤ G (X^2-4) (Y^2-4)*(p-q) := by rw [mul_sub,hp,hq];nlinarith
  have hh : 0<p-q := by nlinarith
  have hq' : 0<q := by nlinarith
  have te : p-q ≤ n*r := by rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨hh.trans_le te,gap.trans (mul_le_mul_of_nonneg_left te hg.le),?_⟩
  rw [c_one,c_two]
  rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end WingHeight

namespace WingHeight
open SevenTangent

set_option maxHeartbeats 1800000 in
theorem proveSizes :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1.H1 := by
  intro E ei x y p q hx hy cop hz he lim
  obtain ⟨f,eq,ep⟩ := bridge hx hy cop hz he
  have hE : 15 ≤ E := by omega
  have big0 : (2:ℤ)^E ≤ (x:ℤ) := by
    have ln : 2^E ≤ x := Nat.le_trans (Nat.le_add_right _ 4) lim.le
    exact_mod_cast ln
  have h0 := big hE big0
  have h1 : (4:ℤ)≤x := by omega
  have h2 : (x:ℤ)<y := by omega
  obtain ⟨t,tp,ht⟩ := line4 h1 f
  refine ⟨t,tp,ht,?_⟩
  intro n r hnr
  obtain ⟨hc,hg,htype⟩ := cases4 eq ep h1 h2 hnr
  have rates := ratesB ei big0 h2 f
  obtain ⟨r0,r1,r2⟩ := ranges (l:=270) h0 h2 f eq ep ht rates (by decide)
  have sh : Short x (G (n*r) t) 270 292 := by
    rcases htype with u|u|u
    · rw [u]; exact r0
    · rw [u]; exact r1
    · rw [u]; exact r2
  obtain ⟨v,hv⟩ := gl (n*r) t
  have vp : 0<v := by
    have v0 : 0<G (n*r) t*v := hv ▸ hc
    exact pos_of_mul_pos_right v0 sh.1.le
  have gg : 0<G ((x:ℤ)^2-4) ((y:ℤ)^2-4) := gpos (by nlinarith)
  have htail := tallOther (s:=575) (u:=292) (v:=133) (by omega : 0<(x:ℤ)) gg sh.1 vp
    hg hv rates.2.1 sh.2.2 (by decide)
  exact ⟨_,v,rfl,hv,sh.1,sh.2.1,sh.2.2,vp,htail⟩

end WingHeight

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1.H1 := by
  exact WingHeight.proveSizes
