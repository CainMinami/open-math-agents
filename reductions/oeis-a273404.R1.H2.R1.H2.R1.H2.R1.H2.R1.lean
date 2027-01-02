import OMAReductions.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a273404

private lemma SSfinite (m : ℕ) : (({t : ℕ×ℕ×ℕ×ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2})).Finite := by
  apply (Set.finite_Iic (m,m,m,m)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,h⟩
  change x^2+y^2+z^2+w^2=m at h
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  have aux (b : ℕ) : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have := aux x
  have := aux y
  have := aux z
  have := aux w
  omega

private lemma ord_le (u v:ℤ) : ((min (u).natAbs (v).natAbs, max (u).natAbs (v).natAbs)).1 ≤ ((min (u).natAbs (v).natAbs, max (u).natAbs (v).natAbs)).2 :=
  le_trans (min_le_left _ _) (le_max_left _ _)
private lemma ord_norm (u v:ℤ) : (((min (u).natAbs (v).natAbs, max (u).natAbs (v).natAbs)).1:ℤ)^2+(((min (u).natAbs (v).natAbs, max (u).natAbs (v).natAbs)).2:ℤ)^2=u^2+v^2 := by
  rcases le_total u.natAbs v.natAbs with h|h
  · simp only [min_eq_left h,max_eq_right h,Int.natAbs_sq]
  · simp only [min_eq_right h,max_eq_left h,Int.natAbs_sq,add_comm]
private lemma ord_prod_sq (u v:ℤ) : (((min (u).natAbs (v).natAbs, max (u).natAbs (v).natAbs)).1:ℤ)^2*(((min (u).natAbs (v).natAbs, max (u).natAbs (v).natAbs)).2:ℤ)^2=(u*v)^2 := by
  rcases le_total u.natAbs v.natAbs with h|h
  · simp only [min_eq_left h,max_eq_right h,Int.natAbs_sq,mul_pow]
  · simp only [min_eq_right h,max_eq_left h,Int.natAbs_sq,mul_pow,mul_comm]
private lemma rp_norm (q z w:ℕ)(C D:ℤ)(hN:C^2+D^2=(q:ℤ)^4) :
    ((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2=q^4*(z^2+w^2) := by
  have e : (((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1:ℤ)^2+(((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2:ℤ)^2=(q:ℤ)^4*((z:ℤ)^2+(w:ℤ)^2) := by
    rw [ord_norm]
    calc (C*(z:ℤ)-D*(w:ℤ))^2+(D*(z:ℤ)+C*(w:ℤ))^2 = (C^2+D^2)*((z:ℤ)^2+(w:ℤ)^2) := by ring
      _ = _ := by rw [hN]
  exact_mod_cast e
private lemma rm_norm (q z w:ℕ)(C D:ℤ)(hN:C^2+D^2=(q:ℤ)^4) :
    ((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2=q^4*(z^2+w^2) := by
  have e : (((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1:ℤ)^2+(((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2:ℤ)^2=(q:ℤ)^4*((z:ℤ)^2+(w:ℤ)^2) := by
    rw [ord_norm]
    calc (C*(z:ℤ)+D*(w:ℤ))^2+(-D*(z:ℤ)+C*(w:ℤ))^2 = (C^2+D^2)*((z:ℤ)^2+(w:ℤ)^2) := by ring
      _ = _ := by rw [hN]
  exact_mod_cast e

private lemma rot_choice (q z w:ℕ)(C D:ℤ) (hz:0<z)(hw:0<w)
    (hC:C≠0)(hD:D≠0)(hCD:C^2≠D^2)(hN:C^2+D^2=(q:ℤ)^4) :
    (min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs) ≠ (q^2*z,q^2*w) ∨ (min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs) ≠ (q^2*z,q^2*w) := by
  by_cases hp : (min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)=(q^2*z,q^2*w)
  · right
    intro hm
    let U : ℤ := (C^2-D^2)*(z:ℤ)*(w:ℤ)
    let V : ℤ := C*D*((z:ℤ)^2-(w:ℤ)^2)
    have h1 := congrArg (fun t:ℕ×ℕ => (t.1:ℤ)^2*(t.2:ℤ)^2) hp
    have h2 := congrArg (fun t:ℕ×ℕ => (t.1:ℤ)^2*(t.2:ℤ)^2) hm
    rw [ord_prod_sq] at h1
    rw [ord_prod_sq] at h2
    push_cast at h1 h2
    have eP : (U+V)^2=((q:ℤ)^4*(z:ℤ)*(w:ℤ))^2 := by
      calc (U+V)^2 = ((C*(z:ℤ)-D*(w:ℤ))*(D*(z:ℤ)+C*(w:ℤ)))^2 := by dsimp [U,V]; ring
        _ = (((q:ℤ)^2*(z:ℤ))^2)*(((q:ℤ)^2*(w:ℤ))^2) := h1
        _ = _ := by ring
    have eM : (U-V)^2=((q:ℤ)^4*(z:ℤ)*(w:ℤ))^2 := by
      calc (U-V)^2 = ((C*(z:ℤ)+D*(w:ℤ))*(-D*(z:ℤ)+C*(w:ℤ)))^2 := by dsimp [U,V]; ring
        _ = (((q:ℤ)^2*(z:ℤ))^2)*(((q:ℤ)^2*(w:ℤ))^2) := h2
        _ = _ := by ring
    have hUV4 : 4*(U*V)=0 := by linear_combination eP-eM
    have hUV : U*V=0 := by omega
    have hz' : (z:ℤ)≠0 := by exact_mod_cast hz.ne'
    have hw' : (w:ℤ)≠0 := by exact_mod_cast hw.ne'
    have hU : U≠0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hCD) hz') hw'
    have hV : V=0 := (mul_eq_zero.mp hUV).resolve_left hU
    have hEq : (C^2-D^2)^2*((z:ℤ)*(w:ℤ))^2=(C^2+D^2)^2*((z:ℤ)*(w:ℤ))^2 := by
      calc (C^2-D^2)^2*((z:ℤ)*(w:ℤ))^2 = U^2 := by dsimp [U]; ring
        _ = ((q:ℤ)^4*(z:ℤ)*(w:ℤ))^2 := by simpa [hV] using eP
        _ = _ := by rw [←hN]; ring
    have hnz : ((z:ℤ)*(w:ℤ))^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hz' hw')
    have hSq := mul_right_cancel₀ hnz hEq
    have hCD0 : 4*C^2*D^2=0 := by linear_combination -hSq
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℤ)≠0) (pow_ne_zero 2 hC)) (pow_ne_zero 2 hD)) hCD0
  · exact Or.inl hp

private theorem rotate_two (q m x y z w:ℕ)(C D:ℤ)
    (hP : P m x y z w) (hz:0<z)(hw:0<w)
    (hC:C≠0)(hD:D≠0)(hCD:C^2≠D^2)(hN:C^2+D^2=(q:ℤ)^4) :
    1 < a (q^4*m) := by
  change z≤w ∧ IsSquare (x+24*y) ∧ x^2+y^2+z^2+w^2=m at hP
  obtain ⟨hzw,hs,hn⟩ := hP
  obtain ⟨r,hr⟩ := hs
  have hs' : IsSquare (q^2*x+24*(q^2*y)) := by
    refine ⟨q*r,?_⟩
    calc q^2*x+24*(q^2*y)=q^2*(x+24*y) := by ring
      _=q^2*(r*r) := by rw [hr]
      _=(q*r)*(q*r) := by ring
  let base : ℕ×ℕ×ℕ×ℕ := (q^2*x,q^2*y,q^2*z,q^2*w)
  let plus : ℕ×ℕ×ℕ×ℕ := (q^2*x,q^2*y,((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1,((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2)
  let minus : ℕ×ℕ×ℕ×ℕ := (q^2*x,q^2*y,((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1,((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2)
  have hb : base ∈ ({t : ℕ×ℕ×ℕ×ℕ | P (q^4*m) t.1 t.2.1 t.2.2.1 t.2.2.2}) := by
    change q^2*z≤q^2*w ∧ IsSquare (q^2*x+24*(q^2*y)) ∧
      (q^2*x)^2+(q^2*y)^2+(q^2*z)^2+(q^2*w)^2=q^4*m
    refine ⟨Nat.mul_le_mul_left _ hzw,hs',?_⟩
    calc (q^2*x)^2+(q^2*y)^2+(q^2*z)^2+(q^2*w)^2 = q^4*(x^2+y^2+z^2+w^2) := by ring
      _ = _ := by rw [hn]
  have hp : plus ∈ ({t : ℕ×ℕ×ℕ×ℕ | P (q^4*m) t.1 t.2.1 t.2.2.1 t.2.2.2}) := by
    change ((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1≤((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2 ∧ IsSquare (q^2*x+24*(q^2*y)) ∧
      (q^2*x)^2+(q^2*y)^2+((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2=q^4*m
    refine ⟨ord_le _ _,hs',?_⟩
    calc (q^2*x)^2+(q^2*y)^2+((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2 =
        (q^2*x)^2+(q^2*y)^2+(((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)-D*(w:ℤ)).natAbs (D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2) := by ring
      _ = q^4*(x^2+y^2+z^2+w^2) := by rw [rp_norm q z w C D hN]; ring
      _ = _ := by rw [hn]
  have hm : minus ∈ ({t : ℕ×ℕ×ℕ×ℕ | P (q^4*m) t.1 t.2.1 t.2.2.1 t.2.2.2}) := by
    change ((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1≤((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2 ∧ IsSquare (q^2*x+24*(q^2*y)) ∧
      (q^2*x)^2+(q^2*y)^2+((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2=q^4*m
    refine ⟨ord_le _ _,hs',?_⟩
    calc (q^2*x)^2+(q^2*y)^2+((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2 =
        (q^2*x)^2+(q^2*y)^2+(((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).1^2+((min (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs, max (C*(z:ℤ)+D*(w:ℤ)).natAbs (-D*(z:ℤ)+C*(w:ℤ)).natAbs)).2^2) := by ring
      _ = q^4*(x^2+y^2+z^2+w^2) := by rw [rm_norm q z w C D hN]; ring
      _ = _ := by rw [hn]
  change 1 < (({t : ℕ×ℕ×ℕ×ℕ | P (q^4*m) t.1 t.2.1 t.2.2.1 t.2.2.2})).ncard
  apply (Set.one_lt_ncard_iff (SSfinite _)).2
  rcases rot_choice q z w C D hz hw hC hD hCD hN with h|h
  · refine ⟨base,plus,hb,hp,?_⟩
    intro e
    have ee := congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.2) e
    exact h ee.symm
  · refine ⟨base,minus,hb,hm,?_⟩
    intro e
    have ee := congrArg (fun t : ℕ×ℕ×ℕ×ℕ => t.2.2) e
    exact h ee.symm

private theorem norm_rotation (p q : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hd : p ∣ q) (hq : 0 < q) :
    ∃ C D : ℤ, C ≠ 0 ∧ D ≠ 0 ∧ C ^ 2 ≠ D ^ 2 ∧ C ^ 2 + D ^ 2 = (q : ℤ) ^ 4 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hp2 := hp.two_le
  have nonsq : ∀ s : ℕ, s ^ 2 ≠ p := by
    intro s hs
    have hsd : s ∣ p := by
      rw [← hs, pow_two]
      exact dvd_mul_right s s
    rcases (Nat.dvd_prime hp).mp hsd with h | h
    · subst s; norm_num at hs; omega
    · subst s
      have hh : 2*p ≤ p*p := Nat.mul_le_mul_right p hp2
      rw [pow_two] at hs
      omega
  have ha : a ≠ 0 := by
    intro h
    subst a
    norm_num at hab
    exact nonsq b hab
  have hb : b ≠ 0 := by
    intro h
    subst b
    norm_num at hab
    exact nonsq a hab
  have hne : a ≠ b := by
    intro h
    subst b
    omega
  let A : ℤ := a
  let B : ℤ := b
  have hA : 0 < A := by dsimp [A]; exact_mod_cast (Nat.pos_of_ne_zero ha)
  have hB : 0 < B := by dsimp [B]; exact_mod_cast (Nat.pos_of_ne_zero hb)
  have hAB : A ≠ B := by dsimp [A,B]; exact_mod_cast hne
  have hpab : A ^ 2 + B ^ 2 = (p : ℤ) := by dsimp [A,B]; exact_mod_cast hab
  have habsq : A ^ 2 ≠ B ^ 2 := by
    intro h
    have hz : (A-B)*(A+B)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact hAB (sub_eq_zero.mp h1)
    · omega
  let C0 := (p : ℤ)^2 - 8*A^2*B^2
  let D0 := 4*A*B*(A^2-B^2)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, p = 2*k+1 := ⟨p/2, by omega⟩
  have hkz : (p : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast hk
  let u : ℤ := 2*(k:ℤ)^2+2*(k:ℤ)-4*A^2*B^2
  let v : ℤ := 2*A*B*(A^2-B^2)
  have hc : C0 = 2*u+1 := by dsimp [C0,u]; rw [hkz]; ring
  have hc0 : C0 ≠ 0 := by omega
  have hd0 : D0 ≠ 0 := by
    dsimp [D0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hA)) (ne_of_gt hB)) (sub_ne_zero.mpr habsq)
  have hde : D0 = 2*v := by dsimp [D0,v]; ring
  have hcsq : C0^2=4*(u^2+u)+1 := by rw [hc]; ring
  have hdsq : D0^2=4*v^2 := by rw [hde]; ring
  have hcd : C0^2 ≠ D0^2 := by
    intro h
    omega
  have hnorm : C0^2 + D0^2 = (p:ℤ)^4 := by
    dsimp [C0,D0]
    rw [←hpab]
    ring
  obtain ⟨t,ht⟩ := hd
  have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at ht; omega
  have T0 : (t:ℤ) ≠ 0 := by exact_mod_cast ht0
  have htz : (q:ℤ)=(p:ℤ)*(t:ℤ) := by exact_mod_cast ht
  refine ⟨C0*(t:ℤ)^2,D0*(t:ℤ)^2,mul_ne_zero hc0 (pow_ne_zero 2 T0),mul_ne_zero hd0 (pow_ne_zero 2 T0),?_,?_⟩
  · intro h
    have hh : (C0^2-D0^2)*(t:ℤ)^4=0 := by
      calc (C0^2-D0^2)*(t:ℤ)^4 = (C0*(t:ℤ)^2)^2 - (D0*(t:ℤ)^2)^2 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hh with hh | hh
    · exact hcd (sub_eq_zero.mp hh)
    · exact (pow_ne_zero 4 T0) hh
  · calc
      (C0*(t:ℤ)^2)^2 + (D0*(t:ℤ)^2)^2 = (C0^2+D0^2)*(t:ℤ)^4 := by ring
      _ = (q:ℤ)^4 := by rw [hnorm,htz]; ring

private theorem prime_factor_case (q m x y z w p : ℕ) (hP : P m x y z w)
    (hz : 0<z) (hw : 0<w) (hq : 0<q) (hp : p.Prime)
    (hp4 : p%4=1) (hpd : p∣q) : 1 < a (q^4*m) := by
  obtain ⟨C,D,hC,hD,hCD,hN⟩ := norm_rotation p q hp hp4 hpd hq
  exact rotate_two q m x y z w C D hP hz hw hC hD hCD hN

private theorem scale_mono (q n : ℕ) (hq : 0 < q) : a n ≤ a (q^4*n) := by
  let f := fun t : ℕ×ℕ×ℕ×ℕ => (q^2*t.1,q^2*t.2.1,q^2*t.2.2.1,q^2*t.2.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1,h2,h3,h4⟩ := h
    have hq' : 0<q^2 := pow_pos hq 2
    have e1 := Nat.eq_of_mul_eq_mul_left hq' h1
    have e2 := Nat.eq_of_mul_eq_mul_left hq' h2
    have e3 := Nat.eq_of_mul_eq_mul_left hq' h3
    have e4 := Nat.eq_of_mul_eq_mul_left hq' h4
    simp [e1,e2,e3,e4]
  unfold a
  refine Set.ncard_le_ncard_of_injOn f ?_ hinj.injOn
    (SSfinite _)
  rintro ⟨x,y,z,w⟩ ht
  change z≤w ∧ IsSquare (x+24*y) ∧ x^2+y^2+z^2+w^2=n at ht
  obtain ⟨hzw,hs,hn⟩ := ht
  obtain ⟨r,hr⟩ := hs
  change q^2*z≤q^2*w ∧ IsSquare (q^2*x+24*(q^2*y)) ∧
    (q^2*x)^2+(q^2*y)^2+(q^2*z)^2+(q^2*w)^2=q^4*n
  refine ⟨Nat.mul_le_mul_left _ hzw,⟨q*r,?_⟩,?_⟩
  · calc q^2*x+24*(q^2*y) = q^2*(x+24*y) := by ring
      _ = q^2*(r*r) := by rw [hr]
      _ = (q*r)*(q*r) := by ring
  · calc (q^2*x)^2+(q^2*y)^2+(q^2*z)^2+(q^2*w)^2 = q^4*(x^2+y^2+z^2+w^2) := by ring
      _ = _ := by rw [hn]


private lemma two_reps (n:ℕ) (u v:ℕ×ℕ×ℕ×ℕ)
    (hu:P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hv:P n v.1 v.2.1 v.2.2.1 v.2.2.2) (hne:u≠v) : 1<a n :=
  (Set.one_lt_ncard_iff (SSfinite n)).mpr ⟨u,v,hu,hv,hne⟩

private lemma exception_witness (m : ℕ)
    (hm : m ∈ ({8,12,23,24,47,71,168,344,632} : Finset ℕ)) :
    ∃ x y z w : ℕ, P m x y z w ∧ 0<z ∧ 0<w := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,2,2, ⟨by decide, ⟨0,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨1,1,1,3, ⟨by decide, ⟨5,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨1,2,3,3, ⟨by decide, ⟨7,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨4,0,2,2, ⟨by decide, ⟨2,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨1,1,3,6, ⟨by decide, ⟨5,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨1,5,3,6, ⟨by decide, ⟨11,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨4,4,6,10, ⟨by decide, ⟨10,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨4,0,2,18, ⟨by decide, ⟨2,by decide⟩,by decide⟩,by decide,by decide⟩
  · exact ⟨0,6,14,20, ⟨by decide, ⟨12,by decide⟩,by decide⟩,by decide,by decide⟩

private lemma small_prime (m p:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) (hp:p.Prime)
    (hp3:p%4=3) (hp47:p≤47) : 1 < a (p^4*m) := by
  have choices : p=3 ∨ p=7 ∨ p=11 ∨ p=19 ∨ p=23 ∨ p=31 ∨ p=43 ∨ p=47 := by
    have h15 : p ≠ 15 := by intro h; subst p; exact (by decide : ¬ Nat.Prime 15) hp
    have h27 : p ≠ 27 := by intro h; subst p; exact (by decide : ¬ Nat.Prime 27) hp
    have h35 : p ≠ 35 := by intro h; subst p; exact (by decide : ¬ Nat.Prime 35) hp
    have h39 : p ≠ 39 := by intro h; subst p; exact (by decide : ¬ Nat.Prime 39) hp
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,18,18) (16,0,14,14) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (9,9,9,27) (1,1,3,31) ⟨by decide,⟨15,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (9,18,27,27) (1,1,30,31) ⟨by decide,⟨21,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36,0,18,18) (4,0,22,38) ⟨by decide,⟨6,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (9,9,27,54) (1,1,18,59) ⟨by decide,⟨15,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (9,45,27,54) (1,1,50,57) ⟨by decide,⟨33,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36,36,54,90) (16,0,46,106) ⟨by decide,⟨30,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36,0,18,162) (4,0,118,118) ⟨by decide,⟨6,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,54,126,180) (4,0,10,226) ⟨by decide,⟨36,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,98,98) (64,0,46,114) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49,49,49,147) (25,1,31,165) ⟨by decide,⟨35,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49,98,147,147) (57,1,113,198) ⟨by decide,⟨49,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196,0,98,98) (100,0,10,218) ⟨by decide,⟨14,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49,49,147,294) (25,1,114,315) ⟨by decide,⟨35,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49,245,147,294) (57,1,135,386) ⟨by decide,⟨77,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196,196,294,490) (16,0,34,634) ⟨by decide,⟨70,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196,0,98,882) (4,0,342,842) ⟨by decide,⟨14,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,294,686,980) (36,0,710,1006) ⟨by decide,⟨84,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,242,242) (144,0,146,274) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (121,121,121,363) (1,1,161,387) ⟨by decide,⟨55,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (121,242,363,363) (57,1,247,522) ⟨by decide,⟨77,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (484,0,242,242) (16,2,318,500) ⟨by decide,⟨22,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (121,121,363,726) (57,1,51,826) ⟨by decide,⟨55,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (121,605,363,726) (57,1,510,881) ⟨by decide,⟨121,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (484,484,726,1210) (16,0,326,1534) ⟨by decide,⟨110,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (484,0,242,2178) (4,0,342,2218) ⟨by decide,⟨22,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,726,1694,2420) (4,0,886,2910) ⟨by decide,⟨132,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,722,722) (16,0,174,1006) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (361,361,361,1083) (1,1,261,1223) ⟨by decide,⟨95,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (361,722,1083,1083) (25,1,441,1674) ⟨by decide,⟨133,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1444,0,722,722) (4,0,1078,1402) ⟨by decide,⟨38,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (361,361,1083,2166) (145,1,90,2469) ⟨by decide,⟨95,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (361,1805,1083,2166) (201,1,1130,2817) ⟨by decide,⟨209,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1444,1444,2166,3610) (16,0,986,4574) ⟨by decide,⟨190,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1444,0,722,6498) (196,0,378,6682) ⟨by decide,⟨38,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,2166,5054,7220) (196,0,2070,8834) ⟨by decide,⟨228,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,1058,1058) (16,0,174,1486) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (529,529,529,1587) (1,1,359,1797) ⟨by decide,⟨115,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (529,1058,1587,1587) (1,1,729,2430) ⟨by decide,⟨161,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2116,0,1058,1058) (4,0,922,2422) ⟨by decide,⟨46,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (529,529,1587,3174) (57,1,194,3621) ⟨by decide,⟨115,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (529,2645,1587,3174) (25,1,1062,4329) ⟨by decide,⟨253,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2116,2116,3174,5290) (256,0,1714,6634) ⟨by decide,⟨230,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2116,0,1058,9522) (36,0,3562,9142) ⟨by decide,⟨46,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,3174,7406,10580) (36,0,7970,10646) ⟨by decide,⟨276,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,1922,1922) (144,0,466,2674) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (961,961,961,2883) (1,1,3,3329) ⟨by decide,⟨155,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (961,1922,2883,2883) (417,1,2967,3502) ⟨by decide,⟨217,by decide⟩,by decide⟩ ⟨by decide,⟨21,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3844,0,1922,1922) (100,0,398,4690) ⟨by decide,⟨62,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (961,961,2883,5766) (57,1,2174,6219) ⟨by decide,⟨155,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (961,4805,2883,5766) (57,1,2279,7770) ⟨by decide,⟨341,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3844,3844,5766,9610) (16,0,2234,12254) ⟨by decide,⟨310,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3844,0,1922,17298) (324,0,4942,17122) ⟨by decide,⟨62,by decide⟩,by decide⟩ ⟨by decide,⟨18,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,5766,13454,19220) (100,0,2454,24034) ⟨by decide,⟨372,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,3698,3698) (16,0,814,5166) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1849,1849,1849,5547) (1,1,1893,6119) ⟨by decide,⟨215,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1849,3698,5547,5547) (201,1,3335,8214) ⟨by decide,⟨301,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (7396,0,3698,3698) (4,0,62,9058) ⟨by decide,⟨86,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1849,1849,5547,11094) (97,1,2334,12459) ⟨by decide,⟨215,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (1849,9245,5547,11094) (1,1,4713,14850) ⟨by decide,⟨473,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (7396,7396,11094,18490) (400,0,1082,23938) ⟨by decide,⟨430,by decide⟩,by decide⟩ ⟨by decide,⟨20,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (7396,0,3698,33282) (36,0,9338,32998) ⟨by decide,⟨86,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,11094,25886,36980) (36,0,12994,44630) ⟨by decide,⟨516,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,0,4418,4418) (400,0,978,6158) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨20,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2209,2209,2209,6627) (1,1,793,7611) ⟨by decide,⟨235,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2209,4418,6627,6627) (201,1,1530,10481) ⟨by decide,⟨329,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (8836,0,4418,4418) (4,0,718,10798) ⟨by decide,⟨94,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2209,2209,6627,13254) (201,1,2918,14859) ⟨by decide,⟨235,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (2209,11045,6627,13254) (705,1,1983,18494) ⟨by decide,⟨517,by decide⟩,by decide⟩ ⟨by decide,⟨27,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (8836,8836,13254,22090) (16,0,5954,28006) ⟨by decide,⟨470,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (8836,0,4418,39762) (4,0,11102,39438) ⟨by decide,⟨94,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,13254,30926,44180) (4,0,17590,52674) ⟨by decide,⟨564,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem p_list : ∀ p : Fin 501, 47 < p.val → p.val.Prime → p.val % 4 = 3 →
    p.val ∈ ({59,67,71,79,83,103,107,127,131,139,151,163,167,179,191,199,211,223,227,239,251,263,271,283,307,311,331,347,359,367,379,383,419,431,439,443,463,467,479,487,491,499} : Finset ℕ) := by decide

private theorem prime_59 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (59^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,6962,6962) (256,0,846,9806) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3481,3481,3481,10443) (25,1,291,12055) ⟨by decide,⟨295,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3481,6962,10443,10443) (57,1,2622,16487) ⟨by decide,⟨413,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (13924,0,6962,6962) (4,0,622,17042) ⟨by decide,⟨118,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3481,3481,10443,20886) (9,3,4886,23359) ⟨by decide,⟨295,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (3481,17405,10443,20886) (25,1,7569,28338) ⟨by decide,⟨649,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (13924,13924,20886,34810) (64,0,30494,33254) ⟨by decide,⟨590,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (13924,0,6962,62658) (4,0,798,64558) ⟨by decide,⟨118,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,20886,48734,69620) (48,4,5986,87306) ⟨by decide,⟨708,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_67 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (67^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,8978,8978) (256,0,3794,12114) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (4489,4489,4489,13467) (1,1,5743,14451) ⟨by decide,⟨335,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (4489,8978,13467,13467) (1,1,6834,20415) ⟨by decide,⟨469,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17956,0,8978,8978) (100,0,11998,18430) ⟨by decide,⟨134,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (4489,4489,13467,26934) (57,1,6531,30074) ⟨by decide,⟨335,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (4489,22445,13467,26934) (25,1,21567,31074) ⟨by decide,⟨737,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17956,17956,26934,44890) (16,2,39352,42858) ⟨by decide,⟨670,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17956,0,8978,80802) (52,2,26496,78930) ⟨by decide,⟨134,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,26934,62846,89780) (100,0,19086,111226) ⟨by decide,⟨804,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_71 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (71^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,10082,10082) (256,0,1326,14194) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (5041,5041,5041,15123) (1,1,3583,17091) ⟨by decide,⟨355,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (5041,10082,15123,15123) (1,2,10983,21537) ⟨by decide,⟨497,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (20164,0,10082,10082) (100,0,10462,22370) ⟨by decide,⟨142,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (5041,5041,15123,30246) (1,1,12522,32211) ⟨by decide,⟨355,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (5041,25205,15123,30246) (57,1,27626,32265) ⟨by decide,⟨781,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (20164,20164,30246,50410) (52,2,29246,58428) ⟨by decide,⟨710,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (20164,0,10082,90738) (100,0,39070,84942) ⟨by decide,⟨142,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,30246,70574,100820) (96,2,87044,92106) ⟨by decide,⟨852,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_79 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (79^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,12482,12482) (16,0,4846,16974) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6241,6241,6241,18723) (217,3,7135,20407) ⟨by decide,⟨395,by decide⟩,by decide⟩ ⟨by decide,⟨17,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6241,12482,18723,18723) (49,3,17133,24542) ⟨by decide,⟨553,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (24964,0,12482,12482) (4,0,6302,29918) ⟨by decide,⟨158,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6241,6241,18723,37446) (1,2,29679,30819) ⟨by decide,⟨395,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6241,31205,18723,37446) (33,2,5367,52313) ⟨by decide,⟨869,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (24964,24964,37446,62410) (16,2,47632,65382) ⟨by decide,⟨790,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (24964,0,12482,112338) (36,0,16702,114542) ⟨by decide,⟨158,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,37446,87374,124820) (4,0,54274,147210) ⟨by decide,⟨948,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_83 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (83^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,13778,13778) (148,2,2988,19254) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6889,6889,6889,20667) (1,1,11647,20829) ⟨by decide,⟨415,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6889,13778,20667,20667) (33,2,601,33033) ⟨by decide,⟨581,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27556,0,13778,13778) (100,0,10202,32170) ⟨by decide,⟨166,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6889,6889,20667,41334) (25,1,26394,39165) ⟨by decide,⟨415,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (6889,34445,20667,41334) (1,1,30510,49383) ⟨by decide,⟨913,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27556,27556,41334,68890) (64,0,2854,89246) ⟨by decide,⟨830,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27556,0,13778,124002) (48,4,47790,118498) ⟨by decide,⟨166,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,41334,96446,137780) (36,0,28474,170830) ⟨by decide,⟨996,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)

private theorem prime_103 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (103^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,21218,21218) (276,2,11222,27828) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨18,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (10609,10609,10609,31827) (16,2,21134,30066) ⟨by decide,⟨515,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (10609,21218,31827,31827) (1,1,15975,48306) ⟨by decide,⟨721,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (42436,0,21218,21218) (16,2,8770,51228) ⟨by decide,⟨206,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (10609,10609,31827,63654) (33,2,28217,67035) ⟨by decide,⟨515,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (10609,53045,31827,63654) (1,2,36255,81711) ⟨by decide,⟨1133,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (42436,42436,63654,106090) (16,0,48514,128666) ⟨by decide,⟨1030,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (42436,0,21218,190962) (16,2,105852,165870) ⟨by decide,⟨206,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,63654,148526,212180) (52,2,98022,248040) ⟨by decide,⟨1236,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_107 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (107^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,22898,22898) (64,0,2226,32306) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (11449,11449,11449,34347) (25,1,19705,34419) ⟨by decide,⟨535,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (11449,22898,34347,34347) (1,2,3783,54777) ⟨by decide,⟨749,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (45796,0,22898,22898) (16,2,21730,51708) ⟨by decide,⟨214,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (11449,11449,34347,68694) (9,3,1214,78481) ⟨by decide,⟨535,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (11449,57245,34347,68694) (33,2,37847,88737) ⟨by decide,⟨1177,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (45796,45796,68694,114490) (16,0,10186,148046) ⟨by decide,⟨1070,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (45796,0,22898,206082) (196,0,22442,211158) ⟨by decide,⟨214,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,68694,160286,228980) (48,4,197454,209414) ⟨by decide,⟨1284,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_127 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (127^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,32258,32258) (16,0,16306,42606) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (16129,16129,16129,48387) (16,2,28586,48006) ⟨by decide,⟨635,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (16129,32258,48387,48387) (33,2,53747,55629) ⟨by decide,⟨889,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (64516,0,32258,32258) (4,0,26938,74282) ⟨by decide,⟨254,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (16129,16129,48387,96774) (1,1,53586,96723) ⟨by decide,⟨635,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (16129,80645,48387,96774) (97,3,77958,111323) ⟨by decide,⟨1397,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (64516,64516,96774,161290) (16,0,9626,208834) ⟨by decide,⟨1270,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (64516,0,32258,290322) (148,2,163614,250440) ⟨by decide,⟨254,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,96774,225806,322580) (36,0,179846,363410) ⟨by decide,⟨1524,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)

private theorem prime_131 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (131^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,34322,34322) (96,2,17848,45138) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17161,17161,17161,51483) (208,2,9870,58622) ⟨by decide,⟨655,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17161,34322,51483,51483) (9,3,10198,81667) ⟨by decide,⟨917,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (68644,0,34322,34322) (4,0,9058,83582) ⟨by decide,⟨262,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17161,17161,51483,102966) (9,3,74126,91361) ⟨by decide,⟨655,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (17161,85805,51483,102966) (9,3,80674,120005) ⟨by decide,⟨1441,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (68644,68644,102966,171610) (64,0,29894,220414) ⟨by decide,⟨1310,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (68644,0,34322,308898) (36,0,111442,298142) ⟨by decide,⟨262,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,102966,240254,343220) (48,4,9954,431306) ⟨by decide,⟨1572,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_139 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (139^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,38642,38642) (16,0,21234,50354) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (19321,19321,19321,57963) (1,1,12601,65733) ⟨by decide,⟨695,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (19321,38642,57963,57963) (145,1,26994,88641) ⟨by decide,⟨973,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (77284,0,38642,38642) (4,0,13102,93742) ⟨by decide,⟨278,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (19321,19321,57963,115926) (57,1,62931,116554) ⟨by decide,⟨695,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (19321,96605,57963,115926) (9,3,103355,125786) ⟨by decide,⟨1529,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (77284,77284,115926,193210) (16,0,174406,179714) ⟨by decide,⟨1390,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (77284,0,38642,347778) (52,2,21360,357714) ⟨by decide,⟨278,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,115926,270494,386420) (16,2,170634,454764) ⟨by decide,⟨1668,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)

private theorem prime_151 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (151^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,45602,45602) (64,0,21006,60974) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (22801,22801,22801,68403) (1,1,793,78981) ⟨by decide,⟨755,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (22801,45602,68403,68403) (153,3,76859,77782) ⟨by decide,⟨1057,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (91204,0,45602,45602) (4,0,65918,90178) ⟨by decide,⟨302,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (22801,22801,68403,136806) (57,1,101054,119259) ⟨by decide,⟨755,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (22801,114005,68403,136806) (1,1,122370,148113) ⟨by decide,⟨1661,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (91204,91204,136806,228010) (64,0,10334,295354) ⟨by decide,⟨1510,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (91204,0,45602,410418) (4,0,256878,335938) ⟨by decide,⟨302,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,136806,319214,456020) (4,0,112530,562054) ⟨by decide,⟨1812,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_163 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (163^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,53138,53138) (16,0,22926,71566) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (26569,26569,26569,79707) (49,3,63271,66841) ⟨by decide,⟨815,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (26569,53138,79707,79707) (25,1,23046,125319) ⟨by decide,⟨1141,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (106276,0,53138,53138) (100,0,68642,110590) ⟨by decide,⟨326,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (26569,26569,79707,159414) (57,1,94339,155814) ⟨by decide,⟨815,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (26569,132845,79707,159414) (33,2,153957,162533) ⟨by decide,⟨1793,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (106276,106276,159414,265690) (16,0,3674,344354) ⟨by decide,⟨1630,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (106276,0,53138,478242) (36,0,24782,492158) ⟨by decide,⟨326,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,159414,371966,531380) (4,0,455794,488250) ⟨by decide,⟨1956,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_167 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (167^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,55778,55778) (16,0,38094,69074) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27889,27889,27889,83667) (1,1,64009,72363) ⟨by decide,⟨835,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27889,55778,83667,83667) (33,2,14679,132943) ⟨by decide,⟨1169,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (111556,0,55778,55778) (52,2,54960,125086) ⟨by decide,⟨334,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27889,27889,83667,167334) (57,1,132549,137794) ⟨by decide,⟨835,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (27889,139445,83667,167334) (25,1,116199,204258) ⟨by decide,⟨1837,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (111556,111556,167334,278890) (16,2,172022,317928) ⟨by decide,⟨1670,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (111556,0,55778,502002) (4,0,255358,449838) ⟨by decide,⟨334,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,167334,390446,557780) (96,2,274934,644964) ⟨by decide,⟨2004,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_179 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (179^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,64082,64082) (16,2,10002,90072) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (32041,32041,32041,96123) (97,1,44411,101721) ⟨by decide,⟨895,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (32041,64082,96123,96123) (9,3,21427,152162) ⟨by decide,⟨1253,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128164,0,64082,64082) (4,0,12842,156442) ⟨by decide,⟨358,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (32041,32041,96123,192246) (1,1,142629,167058) ⟨by decide,⟨895,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (32041,160205,96123,192246) (57,1,150305,224274) ⟨by decide,⟨1969,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128164,128164,192246,320410) (16,0,158134,384014) ⟨by decide,⟨1790,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128164,0,64082,576738) (4,0,297822,514258) ⟨by decide,⟨358,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,192246,448574,640820) (100,0,268174,759546) ⟨by decide,⟨2148,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_191 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (191^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,72962,72962) (64,0,63954,80974) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36481,36481,36481,109443) (1,1,51147,115561) ⟨by decide,⟨955,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36481,72962,109443,109443) (97,3,44742,169139) ⟨by decide,⟨1337,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (145924,0,72962,72962) (4,0,57838,169102) ⟨by decide,⟨382,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36481,36481,109443,218886) (57,1,254,250101) ⟨by decide,⟨955,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (36481,182405,109443,218886) (177,2,3263,307377) ⟨by decide,⟨2101,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (145924,145924,218886,364810) (16,0,8354,472774) ⟨by decide,⟨1910,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (145924,0,72962,656658) (36,0,444422,510202) ⟨by decide,⟨382,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,218886,510734,729620) (48,4,607686,686894) ⟨by decide,⟨2292,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_199 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (199^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,79202,79202) (64,0,29646,108014) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (39601,39601,39601,118803) (1,1,49347,127999) ⟨by decide,⟨995,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (39601,79202,118803,118803) (25,1,34014,186849) ⟨by decide,⟨1393,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (158404,0,79202,79202) (4,0,73462,179558) ⟨by decide,⟨398,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (39601,39601,118803,237606) (57,1,178379,204666) ⟨by decide,⟨995,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (39601,198005,118803,237606) (49,3,143094,301445) ⟨by decide,⟨2189,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (158404,158404,237606,396010) (16,2,167142,485312) ⟨by decide,⟨1990,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (158404,0,79202,712818) (36,0,29462,733898) ⟨by decide,⟨398,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,237606,554414,792020) (100,0,679326,727766) ⟨by decide,⟨2388,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_211 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (211^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,89042,89042) (16,0,47026,116814) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (44521,44521,44521,133563) (25,1,65479,139635) ⟨by decide,⟨1055,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (44521,89042,133563,133563) (33,2,75801,199607) ⟨by decide,⟨1477,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (178084,0,89042,89042) (4,0,53902,211342) ⟨by decide,⟨422,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (44521,44521,133563,267126) (57,1,124429,278706) ⟨by decide,⟨1055,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (44521,222605,133563,267126) (57,1,180294,328975) ⟨by decide,⟨2321,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (178084,178084,267126,445210) (4,4,8866,576990) ⟨by decide,⟨2110,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (178084,0,89042,801378) (4,0,238402,790578) ⟨by decide,⟨422,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,267126,623294,890420) (100,0,213926,1098606) ⟨by decide,⟨2532,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_223 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (223^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,99458,99458) (148,2,81162,114876) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49729,49729,49729,149187) (25,1,3585,172229) ⟨by decide,⟨1115,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49729,99458,149187,149187) (9,3,111803,210662) ⟨by decide,⟨1561,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (198916,0,99458,99458) (4,0,136162,202018) ⟨by decide,⟨446,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49729,49729,149187,298374) (33,2,103285,324903) ⟨by decide,⟨1115,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (49729,248645,149187,298374) (1,1,31278,417855) ⟨by decide,⟨2453,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (198916,198916,298374,497290) (64,0,237814,599086) ⟨by decide,⟨2230,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (198916,0,99458,895122) (4,0,52538,920838) ⟨by decide,⟨446,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,298374,696206,994580) (4,0,351330,1199786) ⟨by decide,⟨2676,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_227 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (227^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,103058,103058) (64,0,46,145746) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (51529,51529,51529,154587) (1,1,59427,168319) ⟨by decide,⟨1135,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (51529,103058,154587,154587) (49,3,171323,178098) ⟨by decide,⟨1589,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (206116,0,103058,103058) (4,0,138218,211238) ⟨by decide,⟨454,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (51529,51529,154587,309174) (1,2,106911,336699) ⟨by decide,⟨1135,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (51529,257645,154587,309174) (1,1,234297,365550) ⟨by decide,⟨2497,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (206116,206116,309174,515290) (64,0,367726,557546) ⟨by decide,⟨2270,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (206116,0,103058,927522) (4,0,72562,952962) ⟨by decide,⟨454,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,309174,721406,1030580) (4,0,911390,920586) ⟨by decide,⟨2724,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_239 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (239^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,114242,114242) (16,0,4974,161486) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (57121,57121,57121,171363) (1,1,127557,151271) ⟨by decide,⟨1195,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (57121,114242,171363,171363) (145,1,20706,273159) ⟨by decide,⟨1673,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (228484,0,114242,114242) (4,0,47102,275842) ⟨by decide,⟨478,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (57121,57121,171363,342726) (265,1,215610,326901) ⟨by decide,⟨1195,by decide⟩,by decide⟩ ⟨by decide,⟨17,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (57121,285605,171363,342726) (57,1,333015,347506) ⟨by decide,⟨2629,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (228484,228484,342726,571210) (16,0,448606,588986) ⟨by decide,⟨2390,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (228484,0,114242,1028178) (36,0,190778,1042118) ⟨by decide,⟨478,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,342726,799694,1142420) (16,2,953526,1073724) ⟨by decide,⟨2868,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)

private theorem prime_251 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (251^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,126002,126002) (16,0,97774,148974) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (63001,63001,63001,189003) (96,2,52286,211886) ⟨by decide,⟨1255,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (63001,126002,189003,189003) (33,2,7741,302043) ⟨by decide,⟨1757,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (252004,0,126002,126002) (16,2,100290,291892) ⟨by decide,⟨502,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (63001,63001,189003,378006) (177,2,293125,317217) ⟨by decide,⟨1255,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (63001,315005,189003,378006) (57,1,255930,465089) ⟨by decide,⟨2761,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (252004,252004,378006,630010) (16,2,153402,802048) ⟨by decide,⟨2510,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (252004,0,126002,1134018) (36,0,574658,1017422) ⟨by decide,⟨502,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,378006,882014,1260020) (100,0,696214,1422594) ⟨by decide,⟨3012,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_263 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (263^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,138338,138338) (144,0,9554,195406) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (69169,69169,69169,207507) (57,1,90821,221729) ⟨by decide,⟨1315,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (69169,138338,207507,207507) (9,3,89867,319318) ⟨by decide,⟨1841,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (276676,0,138338,138338) (4,0,114178,319042) ⟨by decide,⟨526,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (69169,69169,207507,415014) (1,2,54909,471009) ⟨by decide,⟨1315,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (69169,345845,207507,415014) (1,1,282927,509550) ⟨by decide,⟨2893,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (276676,276676,415014,691690) (64,0,473114,761534) ⟨by decide,⟨2630,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (276676,0,138338,1245042) (36,0,889258,924682) ⟨by decide,⟨526,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,415014,968366,1383380) (276,2,849464,1517274) ⟨by decide,⟨3156,by decide⟩,by decide⟩ ⟨by decide,⟨18,by decide⟩,by decide⟩ (by decide)

private theorem prime_271 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (271^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,146882,146882) (16,0,61486,198414) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (73441,73441,73441,220323) (16,2,55614,248254) ⟨by decide,⟨1355,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (73441,146882,220323,220323) (1,2,182523,301227) ⟨by decide,⟨1897,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (293764,0,146882,146882) (16,2,58428,355010) ⟨by decide,⟨542,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (73441,73441,220323,440646) (33,2,201705,461317) ⟨by decide,⟨1355,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (73441,367205,220323,440646) (241,2,50571,616755) ⟨by decide,⟨2981,by decide⟩,by decide⟩ ⟨by decide,⟨17,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (293764,293764,440646,734410) (16,0,333514,891566) ⟨by decide,⟨2710,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (293764,0,146882,1321938) (100,0,224558,1343490) ⟨by decide,⟨542,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,440646,1028174,1468820) (36,0,522890,1770686) ⟨by decide,⟨3252,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)

private theorem prime_283 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (283^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,160178,160178) (64,0,117426,193714) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (80089,80089,80089,240267) (49,3,159019,227341) ⟨by decide,⟨1415,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (80089,160178,240267,240267) (49,3,134853,359642) ⟨by decide,⟨1981,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (320356,0,160178,160178) (4,0,5342,392318) ⟨by decide,⟨566,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (80089,80089,240267,480534) (57,1,235526,495981) ⟨by decide,⟨1415,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (80089,400445,240267,480534) (25,1,96033,667974) ⟨by decide,⟨3113,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (320356,320356,480534,800890) (16,2,727968,740038) ⟨by decide,⟨2830,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (320356,0,160178,1441602) (36,0,991778,1105838) ⟨by decide,⟨566,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,480534,1121246,1601780) (4,0,504366,1949210) ⟨by decide,⟨3396,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_307 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (307^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,188498,188498) (16,0,120526,237774) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (94249,94249,94249,282747) (25,1,73769,318045) ⟨by decide,⟨1535,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (94249,188498,282747,282747) (25,1,105786,439449) ⟨by decide,⟨2149,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (376996,0,188498,188498) (4,0,155582,434722) ⟨by decide,⟨614,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (94249,94249,282747,565494) (57,1,270246,586909) ⟨by decide,⟨1535,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (94249,471245,282747,565494) (33,2,42147,793037) ⟨by decide,⟨3377,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (376996,376996,565494,942490) (64,0,863026,864586) ⟨by decide,⟨3070,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (376996,0,188498,1696482) (100,0,138162,1742590) ⟨by decide,⟨614,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,565494,1319486,1884980) (96,2,17834,2369316) ⟨by decide,⟨3684,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_311 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (311^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,193442,193442) (64,0,60626,266766) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (96721,96721,96721,290163) (96,2,165706,291206) ⟨by decide,⟨1555,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (96721,193442,290163,290163) (1,1,276729,372270) ⟨by decide,⟨2177,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (386884,0,193442,193442) (16,2,177282,439420) ⟨by decide,⟨622,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (96721,96721,290163,580326) (97,3,219647,625650) ⟨by decide,⟨1555,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (96721,483605,290163,580326) (25,1,449358,679911) ⟨by decide,⟨3421,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (386884,386884,580326,967210) (16,0,631334,1083074) ⟨by decide,⟨3110,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (386884,0,193442,1740978) (36,0,330082,1763278) ⟨by decide,⟨622,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,580326,1354094,1934420) (196,0,905870,2256486) ⟨by decide,⟨3732,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)

private theorem prime_331 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (331^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,219122,219122) (16,0,114354,288014) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (109561,109561,109561,328683) (57,1,144779,350831) ⟨by decide,⟨1655,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (109561,219122,328683,328683) (57,1,6327,525398) ⟨by decide,⟨2317,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (438244,0,219122,219122) (48,4,70022,532150) ⟨by decide,⟨662,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (109561,109561,328683,657366) (1,2,300621,688329) ⟨by decide,⟨1655,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (109561,547805,328683,657366) (9,3,403915,830126) ⟨by decide,⟨3641,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (438244,438244,657366,1095610) (16,0,100474,1416514) ⟨by decide,⟨3310,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (438244,0,219122,1972098) (100,0,1166650,1663782) ⟨by decide,⟨662,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,657366,1533854,2191220) (100,0,221326,2745414) ⟨by decide,⟨3972,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_347 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (347^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,240818,240818) (64,0,108846,322706) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (120409,120409,120409,361227) (25,1,75739,410175) ⟨by decide,⟨1735,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (120409,240818,361227,361227) (1,1,160290,554769) ⟨by decide,⟨2429,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (481636,0,240818,240818) (208,2,406900,427074) ⟨by decide,⟨694,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (120409,120409,361227,722454) (201,1,434658,701779) ⟨by decide,⟨1735,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (120409,602045,361227,722454) (57,1,486065,890574) ⟨by decide,⟨3817,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (481636,481636,722454,1204090) (64,0,540886,1463954) ⟨by decide,⟨3470,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (481636,0,240818,2167362) (52,2,1248066,1851960) ⟨by decide,⟨694,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,722454,1685726,2408180) (4,0,353274,3006350) ⟨by decide,⟨4164,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_359 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (359^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,257762,257762) (16,0,204014,302094) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128881,128881,128881,386643) (16,2,193606,402294) ⟨by decide,⟨1795,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128881,257762,386643,386643) (9,3,376123,490478) ⟨by decide,⟨2513,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (515524,0,257762,257762) (4,0,186482,603218) ⟨by decide,⟨718,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128881,128881,386643,773286) (1,1,376074,799533) ⟨by decide,⟨1795,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (128881,644405,386643,773286) (97,3,677653,848598) ⟨by decide,⟨3949,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (515524,515524,773286,1288810) (16,2,769968,1482458) ⟨by decide,⟨3590,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (515524,0,257762,2319858) (100,0,400350,2356622) ⟨by decide,⟨718,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,773286,1804334,2577620) (276,2,1922656,2607894) ⟨by decide,⟨4308,by decide⟩,by decide⟩ ⟨by decide,⟨18,by decide⟩,by decide⟩ (by decide)

private theorem prime_367 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (367^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,269378,269378) (64,0,12466,380754) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (134689,134689,134689,404067) (25,1,48955,464001) ⟨by decide,⟨1835,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (134689,269378,404067,404067) (57,1,338298,550273) ⟨by decide,⟨2569,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (538756,0,269378,269378) (4,0,198358,629318) ⟨by decide,⟨734,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (134689,134689,404067,808134) (57,1,497739,777746) ⟨by decide,⟨1835,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (134689,673445,404067,808134) (145,1,404862,1060239) ⟨by decide,⟨4037,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (538756,538756,808134,1346890) (148,2,803716,1549758) ⟨by decide,⟨3670,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (538756,0,269378,2424402) (4,0,186438,2491142) ⟨by decide,⟨734,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,808134,1885646,2693780) (4,0,943350,3251966) ⟨by decide,⟨4404,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_379 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (379^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,287282,287282) (16,0,209106,348334) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (143641,143641,143641,430923) (16,2,326846,375186) ⟨by decide,⟨1895,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (143641,287282,430923,430923) (1,2,134013,675717) ⟨by decide,⟨2653,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (574564,0,287282,287282) (100,0,308738,632350) ⟨by decide,⟨758,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (143641,143641,430923,861846) (33,2,162715,971217) ⟨by decide,⟨1895,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (143641,718205,430923,861846) (57,1,827150,883599) ⟨by decide,⟨4169,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (574564,574564,861846,1436410) (4,4,142874,1856310) ⟨by decide,⟨3790,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (574564,0,287282,2585538) (196,0,1833078,1933258) ⟨by decide,⟨758,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,861846,2010974,2872820) (36,0,707030,3541186) ⟨by decide,⟨4548,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)

private theorem prime_383 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (383^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,293378,293378) (96,2,274512,311102) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (146689,146689,146689,440067) (25,1,305249,406245) ⟨by decide,⟨1915,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (146689,293378,440067,440067) (1,1,190791,677130) ⟨by decide,⟨2681,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (586756,0,293378,293378) (4,0,44002,717278) ⟨by decide,⟨766,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (146689,146689,440067,880134) (49,3,423606,912079) ⟨by decide,⟨1915,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (146689,733445,440067,880134) (25,1,791334,949497) ⟨by decide,⟨4213,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (586756,586756,880134,1466890) (16,0,148406,1895506) ⟨by decide,⟨3830,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (586756,0,293378,2640402) (36,0,1125238,2477078) ⟨by decide,⟨766,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,880134,2053646,2933780) (4,0,903410,3575334) ⟨by decide,⟨4596,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_419 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (419^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,351122,351122) (144,0,137426,477166) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (175561,175561,175561,526683) (97,1,37579,606999) ⟨by decide,⟨2095,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (175561,351122,526683,526683) (33,2,545189,641613) ⟨by decide,⟨2933,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (702244,0,351122,351122) (4,0,166102,843878) ⟨by decide,⟨838,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (175561,175561,526683,1053366) (177,2,511423,1089525) ⟨by decide,⟨2095,by decide⟩,by decide⟩ ⟨by decide,⟨15,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (175561,877805,526683,1053366) (25,1,651534,1328097) ⟨by decide,⟨4609,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (702244,702244,1053366,1755610) (64,0,1258946,1895546) ⟨by decide,⟨4190,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (702244,0,351122,3160098) (100,0,505782,3216650) ⟨by decide,⟨838,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1053366,2457854,3511220) (52,2,27408,4413450) ⟨by decide,⟨5028,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_431 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (431^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,371522,371522) (96,2,21582,524968) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (185761,185761,185761,557283) (1,1,123713,631491) ⟨by decide,⟨2155,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (185761,371522,557283,557283) (25,1,580026,676191) ⟨by decide,⟨3017,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (743044,0,371522,371522) (4,0,50842,908618) ⟨by decide,⟨862,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (185761,185761,557283,1114566) (1,1,779811,1006842) ⟨by decide,⟨2155,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (185761,928805,557283,1114566) (57,1,531454,1472265) ⟨by decide,⟨4741,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (743044,743044,1114566,1857610) (16,0,77006,2406506) ⟨by decide,⟨4310,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (743044,0,371522,3343698) (100,0,752010,3362282) ⟨by decide,⟨862,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1114566,2600654,3715220) (4,0,2631666,3857830) ⟨by decide,⟨5172,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_439 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (439^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,385442,385442) (16,0,108814,534126) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (192721,192721,192721,578163) (16,2,88494,661714) ⟨by decide,⟨2195,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (192721,385442,578163,578163) (57,1,126657,915538) ⟨by decide,⟨3073,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (770884,0,385442,385442) (148,2,470370,818624) ⟨by decide,⟨878,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (192721,192721,578163,1156326) (1,2,419481,1252869) ⟨by decide,⟨2195,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (192721,963605,578163,1156326) (33,2,414657,1570063) ⟨by decide,⟨4829,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (770884,770884,1156326,1927210) (4,4,621534,2419390) ⟨by decide,⟨4390,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (770884,0,385442,3468978) (100,0,355398,3556730) ⟨by decide,⟨878,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1156326,2698094,3854420) (96,2,2132694,4350284) ⟨by decide,⟨5268,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_443 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (443^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,392498,392498) (16,0,158766,531886) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196249,196249,196249,588747) (1,1,432243,524719) ⟨by decide,⟨2215,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196249,392498,588747,588747) (97,3,448539,827422) ⟨by decide,⟨3101,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (784996,0,392498,392498) (4,0,268858,923062) ⟨by decide,⟨886,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196249,196249,588747,1177494) (57,1,644686,1180899) ⟨by decide,⟨2215,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (196249,981245,588747,1177494) (217,3,765093,1465982) ⟨by decide,⟨4873,by decide⟩,by decide⟩ ⟨by decide,⟨17,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (784996,784996,1177494,1962490) (16,0,826514,2405654) ⟨by decide,⟨4430,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (784996,0,392498,3532482) (4,0,1756958,3187758) ⟨by decide,⟨886,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1177494,2747486,3924980) (36,0,2020106,4501090) ⟨by decide,⟨5316,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)

private theorem prime_463 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (463^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,428738,428738) (16,0,42354,604846) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (214369,214369,214369,643107) (1,1,58083,740321) ⟨by decide,⟨2315,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (214369,428738,643107,643107) (33,2,41763,1027229) ⟨by decide,⟨3241,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (857476,0,428738,428738) (276,2,328990,997328) ⟨by decide,⟨926,by decide⟩,by decide⟩ ⟨by decide,⟨18,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (214369,214369,643107,1286214) (9,3,971399,1102826) ⟨by decide,⟨2315,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (214369,1071845,643107,1286214) (25,1,583353,1709514) ⟨by decide,⟨5093,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (857476,857476,1286214,2143690) (64,0,1815146,2103694) ⟨by decide,⟨4630,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (857476,0,428738,3858642) (4,0,2198562,3312782) ⟨by decide,⟨926,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1286214,3001166,4287380) (100,0,552606,5360746) ⟨by decide,⟨5556,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)

private theorem prime_467 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (467^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,436178,436178) (16,2,316818,529272) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (218089,218089,218089,654267) (16,2,387066,648794) ⟨by decide,⟨2335,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (218089,436178,654267,654267) (57,1,233337,1019558) ⟨by decide,⟨3269,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (872356,0,436178,436178) (4,0,462122,963302) ⟨by decide,⟨934,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (218089,218089,654267,1308534) (121,2,80781,1492959) ⟨by decide,⟨2335,by decide⟩,by decide⟩ ⟨by decide,⟨13,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (218089,1090445,654267,1308534) (33,2,722097,1689833) ⟨by decide,⟨5137,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (872356,872356,1308534,2180890) (16,0,62114,2826074) ⟨by decide,⟨4670,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (872356,0,436178,3925602) (36,0,2581738,3113878) ⟨by decide,⟨934,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1308534,3053246,4361780) (36,0,2980190,4601974) ⟨by decide,⟨5604,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)

private theorem prime_479 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (479^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,458882,458882) (256,0,338034,553966) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨16,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (229441,229441,229441,688323) (1,1,363933,706591) ⟨by decide,⟨2395,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (229441,458882,688323,688323) (57,1,420177,1016978) ⟨by decide,⟨3353,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (917764,0,458882,458882) (4,0,562418,973202) ⟨by decide,⟨958,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (229441,229441,688323,1376646) (49,3,934511,1265274) ⟨by decide,⟨2395,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (229441,1147205,688323,1376646) (9,3,1287085,1442594) ⟨by decide,⟨5269,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (917764,917764,1376646,2294410) (16,0,1090186,2766866) ⟨by decide,⟨4790,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (917764,0,458882,4129938) (36,0,2602438,3366982) ⟨by decide,⟨958,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1376646,3212174,4588820) (4,0,2937930,4963774) ⟨by decide,⟨5748,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_487 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (487^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,474338,474338) (16,0,151886,653394) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (237169,237169,237169,711507) (1,1,51481,819963) ⟨by decide,⟨2435,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (237169,474338,711507,711507) (73,2,312201,1093737) ⟨by decide,⟨3409,by decide⟩,by decide⟩ ⟨by decide,⟨11,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (948676,0,474338,474338) (100,0,80558,1159090) ⟨by decide,⟨974,by decide⟩,by decide⟩ ⟨by decide,⟨10,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (237169,237169,711507,1423014) (57,1,393794,1577541) ⟨by decide,⟨2435,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (237169,1185845,711507,1423014) (57,1,837066,1814665) ⟨by decide,⟨5357,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (948676,948676,1423014,2371690) (100,4,900186,2939306) ⟨by decide,⟨4870,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (948676,0,474338,4269042) (36,0,780802,4328978) ⟨by decide,⟨974,by decide⟩,by decide⟩ ⟨by decide,⟨6,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1423014,3320366,4743380) (4,0,1428306,5788730) ⟨by decide,⟨5844,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)

private theorem prime_491 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (491^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,482162,482162) (16,0,34514,681006) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (241081,241081,241081,723243) (25,1,336105,764509) ⟨by decide,⟨2455,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (241081,482162,723243,723243) (33,2,718167,906089) ⟨by decide,⟨3437,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (964324,0,482162,482162) (96,2,301988,1141790) ⟨by decide,⟨982,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (241081,241081,723243,1446486) (33,2,233035,1636257) ⟨by decide,⟨2455,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (241081,1205405,723243,1446486) (25,1,381702,1995201) ⟨by decide,⟨5401,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (964324,964324,1446486,2410810) (64,0,1742926,2593526) ⟨by decide,⟨4910,by decide⟩,by decide⟩ ⟨by decide,⟨8,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (964324,0,482162,4339458) (4,0,2051522,3972978) ⟨by decide,⟨982,by decide⟩,by decide⟩ ⟨by decide,⟨2,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1446486,3375134,4821620) (96,2,557724,6034966) ⟨by decide,⟨5892,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

private theorem prime_499 (m:ℕ) (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)) : 1<a (499^4*m) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_reps _ (0,0,498002,498002) (228,4,195642,676562) ⟨by decide,⟨0,by decide⟩,by decide⟩ ⟨by decide,⟨18,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (249001,249001,249001,747003) (1,1,405867,761111) ⟨by decide,⟨2495,by decide⟩,by decide⟩ ⟨by decide,⟨5,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (249001,498002,747003,747003) (57,1,298542,1156247) ⟨by decide,⟨3493,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (996004,0,498002,498002) (96,2,395198,1154060) ⟨by decide,⟨998,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (249001,249001,747003,1494006) (9,3,510559,1628926) ⟨by decide,⟨2495,by decide⟩,by decide⟩ ⟨by decide,⟨9,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (249001,1245005,747003,1494006) (25,1,1464591,1502358) ⟨by decide,⟨5489,by decide⟩,by decide⟩ ⟨by decide,⟨7,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (996004,996004,1494006,2490010) (16,0,373594,3205726) ⟨by decide,⟨4990,by decide⟩,by decide⟩ ⟨by decide,⟨4,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (996004,0,498002,4482018) (196,0,1170002,4467618) ⟨by decide,⟨998,by decide⟩,by decide⟩ ⟨by decide,⟨14,by decide⟩,by decide⟩ (by decide)
  · exact two_reps _ (0,1494006,3486014,4980020) (48,4,314274,6251894) ⟨by decide,⟨5988,by decide⟩,by decide⟩ ⟨by decide,⟨12,by decide⟩,by decide⟩ (by decide)

theorem expanded_prime (m p:ℕ)
    (hm:m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ))
    (hp:p.Prime) (hp3:p%4=3) (hpl:47<p) (hpu:p≤500) : 1<a (p^4*m) := by
  have hmem : p ∈ ({59,67,71,79,83,103,107,127,131,139,151,163,167,179,191,199,211,223,227,239,251,263,271,283,307,311,331,347,359,367,379,383,419,431,439,443,463,467,479,487,491,499} : Finset ℕ) := p_list ⟨p,by omega⟩ hpl hp hp3
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_59 m hm
  · exact prime_67 m hm
  · exact prime_71 m hm
  · exact prime_79 m hm
  · exact prime_83 m hm
  · exact prime_103 m hm
  · exact prime_107 m hm
  · exact prime_127 m hm
  · exact prime_131 m hm
  · exact prime_139 m hm
  · exact prime_151 m hm
  · exact prime_163 m hm
  · exact prime_167 m hm
  · exact prime_179 m hm
  · exact prime_191 m hm
  · exact prime_199 m hm
  · exact prime_211 m hm
  · exact prime_223 m hm
  · exact prime_227 m hm
  · exact prime_239 m hm
  · exact prime_251 m hm
  · exact prime_263 m hm
  · exact prime_271 m hm
  · exact prime_283 m hm
  · exact prime_307 m hm
  · exact prime_311 m hm
  · exact prime_331 m hm
  · exact prime_347 m hm
  · exact prime_359 m hm
  · exact prime_367 m hm
  · exact prime_379 m hm
  · exact prime_383 m hm
  · exact prime_419 m hm
  · exact prime_431 m hm
  · exact prime_439 m hm
  · exact prime_443 m hm
  · exact prime_463 m hm
  · exact prime_467 m hm
  · exact prime_479 m hm
  · exact prime_487 m hm
  · exact prime_491 m hm
  · exact prime_499 m hm


def H1 : Prop := ∀ m:ℕ, m ≤ 632 → 0 < m → ¬ 16 ∣ m → a m ≤ 1 →
  m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ)
def H2 : Prop := ∀ m:ℕ, m∈({8,23,24} : Finset ℕ) → ∀ p:ℕ, p.Prime → p%4=3 → 500 < p → 1 < a (p^4*m)
def H3 : Prop := ∀ m:ℕ, m∈({12,47,71,168,344,632} : Finset ℕ) → ∀ p:ℕ, p.Prime → p%4=3 → 500 < p → 1 < a (p^4*m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcore hdiag hoff m q hmle hmpos hm16 hac hq hlarge hn16
  have hm : m∈({8,12,23,24,47,71,168,344,632} : Finset ℕ) := hcore m hmle hmpos hm16 hac
  obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd (n := q) (by omega)
  obtain ⟨t,ht⟩ := hpq
  have htpos : 0 < t := by
    by_contra! hz
    have he : t=0 := by omega
    rw [he,mul_zero] at ht
    omega
  have hpne2 : p ≠ 2 := by
    intro he
    apply hn16
    refine ⟨t^4*m, ?_⟩
    rw [ht,he]
    ring
  have hpodd : p % 2 = 1 := by
    by_contra hc
    have h0 : p % 2 = 0 := by omega
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · exact hpne2 h.symm
  have hp4 : p%4=1 ∨ p%4=3 := by omega
  have hpp : 1 < a (p^4*m) := by
    rcases hp4 with h1 | h3
    · obtain ⟨x,y,z,w,hP,hz,hw⟩ := exception_witness m hm
      exact prime_factor_case p m x y z w p hP hz hw hp.pos hp h1 (dvd_refl p)
    · by_cases hs : p≤47
      · exact small_prime m p hm hp h3 hs
      · by_cases h500 : p≤500
        · exact expanded_prime m p hm hp h3 (by omega) h500
        · have hg : m∈({8,23,24} : Finset ℕ) ∨ m∈({12,47,71,168,344,632} : Finset ℕ) := by
            simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
            tauto
          rcases hg with hD|hO
          · exact hdiag m hD p hp h3 (by omega)
          · exact hoff m hO p hp h3 (by omega)
  have hmono : a (p^4*m) ≤ a (t^4*(p^4*m)) := scale_mono t (p^4*m) htpos
  have heq : t^4*(p^4*m)=q^4*m := by rw [ht]; ring
  rw [heq] at hmono
  exact lt_of_lt_of_le hpp hmono

end OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1_H2_R1

