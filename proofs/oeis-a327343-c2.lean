import OMAStatements.S_oeis_a327343_c2

open OMA.S_oeis_a327343_c2

private theorem descend (x y m : ℕ) (h : ordered x y m) :
    x.Coprime y ∧ x.Coprime m ∧ y.Coprime m := by
  obtain ⟨hx, hxy, hym, he⟩ := h
  have hy : 0 < y := by omega
  have hm : 0 < m := by omega
  have hb : 3*y^2 ≤ 3*x*y*y := by
    nlinarith [Nat.mul_le_mul_right (y*y) hx]
  by_cases e : y = m
  · subst m
    have e1 : x = y := by nlinarith
    subst y
    have e2 : x = 1 := by
      by_contra! hn
      nlinarith [Nat.mul_le_mul_right (x*x) (show 2 ≤ x by omega)]
    subst x
    simp
  have lt : y < m := by omega
  have le : m ≤ 3*x*y := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith
  let z := 3*x*y - m
  have hz : z + m = 3*x*y := Nat.sub_add_cancel le
  have hp : m*z = x^2 + y^2 := by nlinarith
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left (by rw [hp]; positivity : 0 < m*z)
  have hzy : z ≤ y := by
    by_contra! hyz
    nlinarith
  have eq : x^2 + z^2 + y^2 = 3*x*z*y := by nlinarith
  have recp : x.Coprime y ∧ x.Coprime z ∧ y.Coprime z := by
    rcases le_total x z with h | h
    · obtain ⟨p,q,r⟩ := descend x z y ⟨hx,h,hzy,eq⟩
      exact ⟨q,p,r.symm⟩
    · obtain ⟨p,q,r⟩ := descend z x y ⟨hz0,h,hxy,by nlinarith⟩
      exact ⟨r,p.symm,q.symm⟩
  have transfer (d : ℕ) (hd : d ∣ 3*x*y) (hc : d.Coprime z) : d.Coprime m := by
    have g := Nat.gcd_dvd_left d m
    have f := Nat.gcd_dvd_right d m
    have gz : d.gcd m ∣ z := by
      rw [← hz] at hd
      exact (Nat.dvd_add_iff_left f).mpr (g.trans hd)
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd g gz : d.gcd m ∣ 1)
  exact ⟨recp.1, transfer x (by use 3*y; ring) recp.2.1,
    transfer y (by use 3*x; ring) recp.2.2⟩
termination_by m

private theorem labelFor {x y m : ℕ} (hm : 0 < m) (hc : x.Coprime m)
    (he : x^2 + y^2 + m^2 = 3*x*y*m) :
    ∃ r : ZMod (m^2), representative m r ∧ (x : ZMod (m^2))*r = (y : ZMod (m^2)) := by
  have : NeZero (m^2) := ⟨by positivity⟩
  have hu := (ZMod.isUnit_iff_coprime x (m^2)).mpr (hc.pow_right 2)
  obtain ⟨r, hr⟩ : ∃ r : ZMod (m^2), (x : ZMod (m^2))*r = (y : ZMod (m^2)) := by
    obtain ⟨w,hw⟩ := hu
    refine ⟨↑w⁻¹ * y, ?_⟩
    rw [← hw, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let t : ℤ := r.val
  have ht : (t : ZMod (m^2)) = r := by simp [t]
  have dq : (↑(m^2 : ℕ) : ℤ) ∣ (x : ℤ)*t-y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht, hr, sub_self]
  obtain ⟨q,hq⟩ := dq
  push_cast at hq
  have ei : (x:ℤ)^2 + (y:ℤ)^2 + (m:ℤ)^2 = 3*x*y*m := by exact_mod_cast he
  have ident : (x:ℤ)^2 * (t^2 - 3*m*t + 1) =
      (m:ℤ)^2 * (-1 + q*x*(2*t-3*m) - (m:ℤ)^2*q^2) := by
    linear_combination ei + (x*t + y - 3*m*x - (m:ℤ)^2*q) * hq
  have dk : (↑(m^2 : ℕ) : ℤ) ∣ t^2 - 3*m*t + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply (hu.pow 2).mul_right_inj.mp
    rw [mul_zero, ← Int.cast_natCast (R := ZMod (m^2)) x, ← Int.cast_pow, ← Int.cast_mul,
      ident, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  obtain ⟨k,hk⟩ := dk
  push_cast at hk
  refine ⟨r, ⟨t,k,ht,hk,-q^2,q*x,(x:ℤ)^2 * (-1),?_⟩, hr⟩
  rw [hk, mul_left_comm] at ident
  have hh := mul_left_cancel₀ (by positivity : (m:ℤ)^2 ≠ 0) ident
  linear_combination -hh

private theorem crossEq {m x y u v : ℕ} {r : ZMod (m^2)}
    (hx : x < m) (hy : y < m) (hu : u < m) (hv : v < m)
    (h : (x : ZMod (m^2))*r = (y : ZMod (m^2))) (g : (u : ZMod (m^2))*r = (v : ZMod (m^2))) :
    x*v = u*y := by
  have e : ((x*v : ℕ) : ZMod (m^2)) = ↑(u*y : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_mul, ← h, ← g]
    ring
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by
    rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hx hv),
    Nat.mod_eq_of_lt (by rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hu hy)] at e
  exact e

private theorem bounds {x y m : ℕ} (h : ordered x y m) (hm : 2 < m) :
    x < y ∧ y < m := by
  obtain ⟨p,_,q⟩ := descend x y m h
  obtain ⟨hx, hxy, hym, he⟩ := h
  constructor
  · apply lt_of_le_of_ne hxy
    rintro rfl
    have ex : x = 1 := by simpa [Nat.Coprime] using p
    subst x
    nlinarith
  · apply lt_of_le_of_ne hym
    rintro rfl
    have ey : y = 1 := by simpa [Nat.Coprime] using q
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a327343_c2.main := by
  intro m x y h ha u v g
  obtain ⟨p,px,py⟩ := descend x y m h
  have pu := (descend u v m g).1
  obtain ⟨hx,hxy,hym,he⟩ := h
  obtain ⟨hu,huv,hvm,ge⟩ := g
  by_cases small : m ≤ 2
  · have pv := (descend u v m ⟨hu,huv,hvm,ge⟩).2.2
    have yl : y ≤ 1 := by
      by_contra! hn
      rw [show y = 2 by omega, show m = 2 by omega] at py
      exact absurd py (by decide)
    have vl : v ≤ 1 := by
      by_contra! hn
      rw [show v = 2 by omega, show m = 2 by omega] at pv
      exact absurd pv (by decide)
    omega
  have hm : 0 < m := by omega
  have : NeZero (m^2) := ⟨by positivity⟩
  obtain ⟨xy,ym⟩ := bounds (x := x) (y := y) (m := m) ⟨hx,hxy,hym,he⟩ (by omega)
  obtain ⟨uv,vm⟩ := bounds (x := u) (y := v) (m := m) ⟨hu,huv,hvm,ge⟩ (by omega)
  obtain ⟨r,hr,er⟩ := labelFor hm px he
  obtain ⟨s,hs,es⟩ := labelFor (y := x) hm py (by nlinarith)
  obtain ⟨t,ht,et⟩ := labelFor hm (descend u v m ⟨hu,huv,hvm,ge⟩).2.1 ge
  have rs : r ≠ s := by
    rintro rfl
    exact (Nat.mul_lt_mul_of_lt_of_lt xy xy).ne (crossEq (xy.trans ym) ym ym (xy.trans ym) er es)
  have st : s ≠ t := by
    rintro rfl
    exact (Nat.mul_lt_mul_of_lt_of_lt uv xy).ne (by
      simpa only [mul_comm v y] using (crossEq ym (xy.trans ym) (uv.trans vm) vm es et).symm)
  have rt : r = t := by
    by_contra ne
    have sub : ({r,s,t} : Set (ZMod (m^2))) ⊆ {i | representative m i} := by
      intro i hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    have low := Set.ncard_le_ncard sub
    rw [Set.ncard_insert_of_notMem (by simp [rs,ne]),
        Set.ncard_insert_of_notMem (by simp [st]), Set.ncard_singleton] at low
    unfold a at ha
    omega
  subst t
  have eq := crossEq (xy.trans ym) ym (uv.trans vm) vm er et
  have xu : x = u := Nat.dvd_antisymm
    (p.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _))
    (pu.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _))
  subst u
  exact ⟨rfl, mul_left_cancel₀ hx.ne' eq.symm⟩
