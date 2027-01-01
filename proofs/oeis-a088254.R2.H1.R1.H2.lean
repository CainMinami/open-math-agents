import OMAReductions.R_oeis_a088254_R2_H1_R1
import Mathlib

/-!
For a cube, write the root as x+d. Since x is large compared to the
coefficients, the coefficients of (x+d)^3 are the base x digits of the
given value. Thus the cubic has the integer root -d. For higher powers
the gap between consecutive powers exceeds the variation on the interval.
-/

open Finset

private def P (a b c x : ℕ) := x^3+a*x^2+b*x+c

private def D (a b x d : ℕ) := 3*x^2+3*x*d+d^2+2*a*x+a*d+b

private theorem variation {K a b x d : ℕ}
    (ha : a ≤ K) (hb : b ≤ K) (hd : d ≤ K) (hx : K ≤ x) :
    D a b x d ≤ 11*x^2 := by
  have ha' := ha.trans hx
  have hb' := hb.trans hx
  have hd' := hd.trans hx
  unfold D
  calc
    _ ≤ 3*x^2+3*x*x+x^2+2*x*x+x*x+x := by gcongr
    _ ≤ 11*x^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]

private theorem size88 {K x : ℕ} (hk : 1000 ≤ K) (hl : K^8 ≤ x) :
    K < x ∧ 3*K^2 < x ∧ K^3 < x ∧ 11^4*K^4 < x := by
  have gt : 11^4*K^4 < x := by
    calc
      11^4*K^4 < K^4*K^4 := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
      _ = K^8 := by ring
      _ ≤ x := hl
  have h1 : K ≤ K^4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ 4)
  have h2 := Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 2 ≤ 4)
  have h3 := Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 3 ≤ 4)
  norm_num at gt
  exact ⟨by omega,by omega,by omega,gt⟩

private theorem noCube {K x a b c u : ℕ} (hk : 1000 ≤ K)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (hl : K^8 ≤ x)
    (root : ∀ z : ℤ, z^3 + a*z^2 + b*z + c ≠ 0)
    (hit : u^3 = P a b c x) : False := by
  obtain ⟨kx,h2,h3,_⟩ := size88 hk hl
  have xp : 0 < x := by omega
  unfold P at hit
  have xu : x ≤ u := by
    by_contra! lt
    have := Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xu
  have dk : d ≤ K := by
    apply Nat.le_of_mul_le_mul_right (c := 3*x^2) _ (by positivity)
    have up : a*x^2 + b*x + c ≤ K*x^2 + K*x^2 + K*x^2 := by
      have one : 1 ≤ x^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have le : x ≤ x^2 := by simpa using Nat.pow_le_pow_right xp (by decide : 1 ≤ 2)
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha)
        (Nat.mul_le_mul hb le)) (hc.trans (by simpa using Nat.mul_le_mul_left K one))
    nlinarith only [up,hit,Nat.zero_le (x*d^2),Nat.zero_le (d^3)]
  have he : (3*d*x+3*d^2)*x + d^3 = (a*x+b)*x + c := by nlinarith only [hit]
  have ed : d^3 = c := by
    have l := Nat.pow_le_pow_left dk 3
    have hmod := congrArg (fun v => v % x) he
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.mul_mod_right, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : d^3 < x),Nat.mod_eq_of_lt (by omega : c < x)] using hmod
  rw [ed] at he
  have he' := Nat.eq_of_mul_eq_mul_right xp (Nat.add_right_cancel he)
  have eb : 3*d^2 = b := by
    have l := Nat.pow_le_pow_left dk 2
    have hmod := congrArg (fun v => v % x) he'
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.mul_mod_right, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 3*d^2 < x),Nat.mod_eq_of_lt (by omega : b < x)] using hmod
  rw [eb] at he'
  have ea := Nat.eq_of_mul_eq_mul_right xp (Nat.add_right_cancel he')
  apply root (-(d:ℤ))
  rw [← ea,← eb,← ed]
  push_cast
  ring

private theorem gap {u v e : ℕ} (he : 2 ≤ e) (lt : u^e < v^e) :
    u^e + u^(e-1) ≤ v^e := by
  have uv : u < v := by exact (Nat.pow_lt_pow_iff_left (by omega : e ≠ 0)).mp lt
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left uv.le (e-1)) (show u+1 ≤ v from uv)
  rw [Nat.mul_add,Nat.mul_one,← pow_succ,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ e)] at h
  exact h

private theorem linear {K x y h u v e : ℕ} (hk : 1000 ≤ K)
    (hl : K^8 ≤ x) (he : 2 ≤ e) (xy : x < y) (top : y ≤ x+K)
    (hu : u^e = x+h) (hv : v^e = y+h) : False := by
  have bound := gap he (show u^e < v^e by omega)
  have small : u^(e-1) ≤ K := by omega
  have h2 := (size88 hk hl).2.1
  have hpos : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega,zero_pow (by omega)] at hu
    omega
  have big := Nat.pow_le_pow_right hpos (show e ≤ (e-1)*2 by omega)
  rw [pow_mul] at big
  have := Nat.pow_le_pow_left small 2
  omega

private theorem high {K a b c x y u v e : ℕ} (hk : 1000 ≤ K) (ha : a ≤ K)
    (hb : b ≤ K) (hl : K^8 ≤ x) (he : 4 ≤ e) (xy : x < y) (top : y ≤ x+K)
    (hu : u^e = P a b c x) (hv : v^e = P a b c y) : False := by
  obtain ⟨kx,_,_,cap⟩ := size88 hk hl
  have xp : 0 < x := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xy.le
  have dx : 0 < d := by omega
  have dk : d ≤ K := by omega
  have dif : v^e = u^e + d*D a b x d := by rw [hu,hv]; unfold P D; ring
  have up := Nat.mul_le_mul dk (variation ha hb dk kx.le)
  have pos : 0 < d*D a b x d := by unfold D; positivity
  have g := gap (show 2 ≤ e by omega) (show u^e < v^e by omega)
  have small : u^(e-1) ≤ K*(11*x^2) := by omega
  have init : x^3 ≤ u^e := by rw [hu]; unfold P; omega
  have hp : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega,zero_pow (by omega)] at init
    have : 0 < x^3 := by positivity
    omega
  have bnd := Nat.pow_le_pow_right hp (show e*3 ≤ (e-1)*4 by omega)
  rw [pow_mul,pow_mul] at bnd
  have eq := (Nat.pow_le_pow_left init 3).trans (bnd.trans (Nat.pow_le_pow_left small 4))
  nlinarith only [eq,Nat.mul_lt_mul_of_pos_right cap (by positivity : 0 < x^8)]

theorem OMA.solution : OMA.R_oeis_a088254_R2_H1_R1.H2 := by
  intro K h a b c L hk ha hb hc hL root i e he alt T sub hit
  have impossible (x y : ℕ) (hx : x ∈ T) (hy : y ∈ T) (lt : x < y) : False := by
    obtain ⟨u,hu⟩ := hit x hx
    obtain ⟨v,hv⟩ := hit y hy
    have lb := (mem_Icc.mp (sub hx)).1
    have ub := (mem_Icc.mp (sub hy)).2
    have xl := hL.trans lb
    have top : y ≤ x+K := by omega
    by_cases z : i = 0
    · simp only [if_pos z] at hu hv
      exact linear (h := 0) hk xl he lt top hu hv
    by_cases o : i = 1
    · simp only [if_neg z,if_pos o] at hu hv
      exact linear hk xl he lt top hu hv
    simp only [if_neg z,if_neg o] at hu hv
    by_cases three : e = 3
    · rw [three] at hu
      exact noCube hk ha hb hc xl root hu
    exact high (a := a) (b := b) (c := c) (e := e) hk ha hb xl (by omega) lt top hu hv
  apply card_le_one.mpr
  intro x hx y hy
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (impossible x y hx hy lt).elim
  · exact eq
  · exact (impossible y x hy hx gt).elim
