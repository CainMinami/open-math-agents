import OMAReductions.R_oeis_a088254_R2_H1_R1
import Mathlib

/-!
Take the point with least abscissa x in the interval. For two other
points write the displacements as (d,f) and (e,g). The small interval
forces e*f = d*g by comparing two integers whose difference is a
multiple of twice the initial ordinate. The cubic then determines e
uniquely once the displacement (d,f) is fixed.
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

private theorem displaced {K a b c x d u v : ℕ}
    (ha : a ≤ K) (hb : b ≤ K) (hd : d ≤ K) (hx : K ≤ x) (xp : 0 < x)
    (hu : u^2 = P a b c x) (hv : v^2 = P a b c (x+d)) :
    ∃ f, 2*u*f + f^2 = d*D a b x d ∧ f^2 ≤ 121*K^2*x := by
  have id : v^2 = u^2 + d*D a b x d := by
    rw [hu,hv]
    unfold P D
    ring
  have uv : u ≤ v := by
    by_contra! lt
    have := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
    omega
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le uv
  have dif : 2*u*f+f^2 = d*D a b x d := by nlinarith only [id]
  refine ⟨f,dif,?_⟩
  have bound : u*f ≤ K*(11*x^2) := by
    apply le_trans _ (Nat.mul_le_mul hd (variation ha hb hd hx))
    nlinarith only [dif,Nat.zero_le (u*f),Nat.zero_le (f^2)]
  have init : x^3 ≤ u^2 := by rw [hu]; unfold P; omega
  apply Nat.le_of_mul_le_mul_right (c := x^3) _ (by positivity)
  nlinarith only [Nat.pow_le_pow_left bound 2,Nat.mul_le_mul_left (f^2) init]

private theorem small_term {K a x d e u f : ℕ}
    (hK : 1000 ≤ K) (hx : K ≤ x) (large : K^8 ≤ x)
    (ha : a ≤ K) (hd : d ≤ K) (he : e ≤ K)
    (init : x^3 ≤ u^2) (hf : f^2 ≤ 121*K^2*x) :
    e*f^2 + d*e*e*(3*x+d+e+a) < u := by
  have xp : 0 < x := by omega
  have du : 127*K^3*x < u := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    have s : 127^2*K^6 < x := by
      calc
        127^2*K^6 < K^2*K^6 := Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
        _ = K^8 := by ring
        _ ≤ x := large
    nlinarith only [Nat.mul_lt_mul_of_pos_right s (by positivity : 0 < x^2),init]
  apply lt_of_le_of_lt _ du
  calc
    _ ≤ K*(121*K^2*x) + K*K*K*(3*x+x+x+x) := by
      have : d ≤ x := by omega
      have : e ≤ x := by omega
      have : a ≤ x := by omega
      gcongr
    _ = 127*K^3*x := by ring

set_option maxHeartbeats 1200000 in
private theorem third {K a b x d e u f g : ℕ}
    (hK : 1000 ≤ K) (hx : K ≤ x) (large : K^8 ≤ x)
    (ha : a ≤ K) (hd : d ≤ K) (he : e ≤ K) (ep : 0 < e) (ne : d ≠ e)
    (init : x^3 ≤ u^2)
    (hf : 2*u*f+f^2 = d*D a b x d) (sf : f^2 ≤ 121*K^2*x)
    (hg : 2*u*g+g^2 = e*D a b x e) (sg : g^2 ≤ 121*K^2*x) :
    f^2 = d^2*(3*x+d+e+a) := by
  have l := small_term hK hx large ha hd he init sf
  have r := small_term hK hx large ha he hd init sg
  have eq : 2*u*(e*f) + (e*f^2 + d*e*e*(3*x+d+e+a)) =
      2*u*(d*g) + (d*g^2 + e*d*d*(3*x+e+d+a)) := by
    unfold D at hf hg
    nlinarith only [congrArg (fun t => e*t) hf,congrArg (fun t => d*t) hg]
  have col : e*f = d*g := by
    rcases lt_trichotomy (e*f) (d*g) with lt|same|lt
    · have hh := Nat.mul_le_mul_left (2*u) (show e*f+1 ≤ d*g from lt)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    · exact same
    · have hh := Nat.mul_le_mul_left (2*u) (show d*g+1 ≤ e*f from lt)
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
  have rr : e*f^2 + d*d*d*(3*x+d+e+a) = d*f^2 + d*d*e*(3*x+d+e+a) := by
    apply Nat.eq_of_mul_eq_mul_left ep
    have sq := congrArg (fun z => z^2) col
    have up := congrArg (fun z => d*e*z) hf
    have vp := congrArg (fun z => d*d*z) hg
    have cc := congrArg (fun z => 2*u*d*z) col
    unfold D at up vp
    nlinarith only [sq,up,vp,cc]
  rcases lt_or_gt_of_ne ne with de|ed
  · apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt de)
    nlinarith only [rr,congrArg (fun z => z*f^2) (Nat.sub_add_cancel de.le),
      congrArg (fun z => z*(d^2*(3*x+d+e+a))) (Nat.sub_add_cancel de.le)]
  · apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt ed)
    nlinarith only [rr,congrArg (fun z => z*f^2) (Nat.sub_add_cancel ed.le),
      congrArg (fun z => z*(d^2*(3*x+d+e+a))) (Nat.sub_add_cancel ed.le)]

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a088254_R2_H1_R1.H1 := by
  intro K a b c L hK ha hb _hc hL T sub hit
  by_contra! many
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' nonempty
  have xt : x ∈ T := min'_mem _ _
  have low := (mem_Icc.mp (sub xt)).1
  have large := hL.trans low
  have hx : K ≤ x := le_trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ 8)) large
  obtain ⟨u,hu⟩ := hit x xt
  have init : x^3 ≤ u^2 := by rw [hu]; omega
  have rest : 2 < (T.erase x).card := by rw [card_erase_of_mem xt]; omega
  obtain ⟨y,hy,z,hz,w,hw,yz,yw,zw⟩ := two_lt_card.mp rest
  have aux (v : ℕ) (hv : v ∈ T.erase x) :
      ∃ d f : ℕ, v = x+d ∧ 0 < d ∧ d ≤ K ∧
        2*u*f+f^2 = d*D a b x d ∧ f^2 ≤ 121*K^2*x := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    have ge : x ≤ v := min'_le _ _ mem
    have top := (mem_Icc.mp (sub mem)).2
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain ⟨V,hV⟩ := hit _ mem
    have dk : d ≤ K := by omega
    obtain ⟨f,ok⟩ := displaced ha hb dk hx (by omega) (u := u) (v := V) (c := c) hu hV
    exact ⟨d,f,rfl,by omega,dk,ok⟩
  obtain ⟨d,f,rfl,dp,hd,ef,sf⟩ := aux y hy
  obtain ⟨e,g,rfl,ep,he,eg,sg⟩ := aux z hz
  obtain ⟨i,j,rfl,ip,hi,ej,sj⟩ := aux w hw
  have one := third hK hx large ha hd he ep (by omega) init ef sf eg sg
  have two := third hK hx large ha hd hi ip (by omega) init ef sf ej sj
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d^2) (one.symm.trans two)
  omega
