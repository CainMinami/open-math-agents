import OMAReductions.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1

/-!
# A sextic square test for the five-term LCM height

-- Credit: @djinyus
-- Source: https://lefttosolve.com/p/is-19-the-least-possible-height-of-the-lcm-ratio-for-two-dis-p-0105
-- Source: https://github.com/T-Julsgaard/Erdos677 (related equal-LCM problem)

The product at center x is F(x) = x^5 - 5x^3 + 4x. A fourth difference
shows the product divided by the LCM divides 24. We discharge x ≤ 16
using an elementary size bound and a finite gcd calculation.

For the other centers write x = du, y = dv in primitive coordinates.
A F(x) = B F(y) gives C d^4 - 5 D d^2 + 4 E = 0. Its discriminant is
a homogeneous binary sextic square. The sign of E selects a positive
denominator, recovering d² as the quotient Q below. The two remaining
Diophantine tests are conjectural. They even allow nonsquare integral Q.
-/

namespace OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H2_R1
open OMA.S_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105 OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1

/-- A medium prime divides the first coefficient before correcting the LCM. -/
def H1 : Prop :=
  ∀ a b c e : ℕ, 1 ≤ a → a ≤ 18 → 1 ≤ b → b ≤ 18 →
    0 < c → c ∣ 24 → 0 < e → e ∣ 24 →
    (∃ p ∈ ({7,11,13,17} : Finset ℕ), p ∣ a) →
    ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
      let A : ℤ := a*c
      let B : ℤ := b*e
      let C := A*u^5 - B*v^5
      let D := A*u^3 - B*v^3
      let E := A*u - B*v
      ∀ s : ℤ, s^2 = 25*D^2 - 16*C*E →
        0 < 5*D-s → (5*D-s) ∣ 8*E →
        let Q := 8*E / (5*D-s)
        289 ≤ Q*u^2 → 25 ≤ Q*((v:ℤ)-u)^2 → False

/-- The corresponding test on the second coefficient. -/
def H2 : Prop :=
  ∀ a b c e : ℕ, 1 ≤ a → a ≤ 18 → 1 ≤ b → b ≤ 18 →
    0 < c → c ∣ 24 → 0 < e → e ∣ 24 →
    (∃ p ∈ ({7,11,13,17} : Finset ℕ), p ∣ b) →
    ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
      let A : ℤ := a*c
      let B : ℤ := b*e
      let C := A*u^5 - B*v^5
      let D := A*u^3 - B*v^3
      let E := A*u - B*v
      ∀ s : ℤ, s^2 = 25*D^2 - 16*C*E →
        0 < 5*D-s → (5*D-s) ∣ 8*E →
        let Q := 8*E / (5*D-s)
        289 ≤ Q*u^2 → 25 ≤ Q*((v:ℤ)-u)^2 → False

/-- The order-four difference of the five omitted-factor products is 24. -/
theorem correction (t : ℕ) :
    ∃ c : ℕ, 0 < c ∧ c ∣ 24 ∧
      (t+1)*(t+2)*(t+3)*(t+4)*(t+5) = L t*c := by
  let P := (t+1)*(t+2)*(t+3)*(t+4)*(t+5)
  have incl (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) : t+i ∣ L t := by
    exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
      (show t+1 ≤ t+i ∧ t+i ≤ t+5 by omega))
  have base : L t ∣ P := by
    apply Finset.lcm_dvd
    intro x h
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
    change x ∣ P
    have e : x = t+1 ∨ x = t+2 ∨ x = t+3 ∨ x = t+4 ∨ x = t+5 := by omega
    unfold P
    rcases e with rfl|rfl|rfl|rfl|rfl <;>
      repeat' first | exact dvd_refl _ | exact dvd_mul_left _ _ | apply dvd_mul_of_dvd_left
  have term (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) (q : ℤ)
      (hq : (P : ℤ) = ((t:ℤ)+i)*q) : (P : ℤ) ∣ (L t : ℤ)*q := by
    rw [hq]
    exact mul_dvd_mul_right (by exact_mod_cast incl i lo hi) q
  have one := term 1 (by decide) (by decide) (((t:ℤ)+2)*(t+3)*(t+4)*(t+5))
    (by unfold P; push_cast; ring)
  have h2 := term 2 (by decide) (by decide) (((t:ℤ)+1)*(t+3)*(t+4)*(t+5))
    (by unfold P; push_cast; ring)
  have h3 := term 3 (by decide) (by decide) (((t:ℤ)+1)*(t+2)*(t+4)*(t+5))
    (by unfold P; push_cast; ring)
  have h4 := term 4 (by decide) (by decide) (((t:ℤ)+1)*(t+2)*(t+3)*(t+5))
    (by unfold P; push_cast; ring)
  have h5 := term 5 (by decide) (by decide) (((t:ℤ)+1)*(t+2)*(t+3)*(t+4))
    (by unfold P; push_cast; ring)
  have d : P ∣ L t * 24 := by
    have z := dvd_add (dvd_sub (dvd_add (dvd_sub one (dvd_mul_of_dvd_right h2 (4:ℤ)))
      (dvd_mul_of_dvd_right h3 (6:ℤ))) (dvd_mul_of_dvd_right h4 (4:ℤ))) h5
    obtain ⟨k,hk⟩ := z
    have v : (P:ℤ) ∣ (L t : ℤ)*24 := ⟨k,by rw [← hk]; ring⟩
    exact_mod_cast v
  obtain ⟨c,hc⟩ := base
  rw [hc] at d
  refine ⟨c,?_,Nat.dvd_of_mul_dvd_mul_left (L_pos t) d,hc⟩
  have pos : 0 < P := by unfold P; positivity
  exact Nat.pos_of_ne_zero fun eq => by rw [hc,eq,mul_zero] at pos; omega

set_option maxHeartbeats 2500000 in
theorem tiny (n m : ℕ) (hn : 1 ≤ n) (hm : n+5 ≤ m) (h : n ≤ 13) (k : m < 64) :
    19 * Nat.gcd (L m) (L n) ≤ max (L m) (L n) := by
  have table : ∀ i : Fin 14, ∀ j : Fin 64, 1 ≤ i.val → i.val+5 ≤ j.val →
      19 * Nat.gcd (L j.val) (L i.val) ≤ max (L j.val) (L i.val) := by
    decide
  exact table ⟨n,by omega⟩ ⟨m,k⟩ hn hm

theorem large (n m a b c e : ℕ) (ha : a ≤ 18) (hb : 1 ≤ b) (hc : c ∣ 24)
    (he : 0 < e) (h : n ≤ 13)
    (eq : a*c*((n+1)*(n+2)*(n+3)*(n+4)*(n+5)) =
      b*e*((m+1)*(m+2)*(m+3)*(m+4)*(m+5))) : m < 64 := by
  by_contra! h64
  have hc' : c ≤ 24 := Nat.le_of_dvd (by decide) hc
  have high : b*e*((m+1)*(m+2)*(m+3)*(m+4)*(m+5)) ≥
      1*1*(64*64*64*64*64) := by
    change 1*1*(64*64*64*64*64) ≤ _
    gcongr <;> omega
  have low : a*c*((n+1)*(n+2)*(n+3)*(n+4)*(n+5)) ≤
      18*24*(18*18*18*18*18) := by gcongr <;> omega
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354959
-- Credit: @PaulClark4AWC
theorem reduced (x y p : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hne : x.factorization p ≠ y.factorization p)
    (small : height ((x : ℚ) / (y : ℚ)) < 19) :
    19 * Nat.gcd x y > max x y ∧
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 18 ∧ 1 ≤ b ∧ b ≤ 18 ∧
      (p ∣ a ∨ p ∣ b) ∧ x*b = y*a := by
  set g := Nat.gcd x y with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left x y
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right x y
  rw [← hg] at ha hb
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at ha; omega
    · exact h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := x) (n := y) hg0
    rw [← hg] at this
    have e1 : x / g = a := by rw [ha]; exact Nat.mul_div_cancel_left a hg0
    have e2 : y / g = b := by rw [hb]; exact Nat.mul_div_cancel_left b hg0
    rwa [e1, e2] at this
  have hq : ((x : ℚ) / (y : ℚ)) = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
    rw [ha, hb]
    push_cast
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    field_simp
  have hnum : ((x : ℚ) / (y : ℚ)).num = a := by
    rw [hq]
    exact Rat.num_div_eq_of_coprime (by exact_mod_cast hb0) (by simpa using hcop)
  have hden : (((x : ℚ) / (y : ℚ)).den : ℤ) = b := by
    rw [hq]
    exact Rat.den_div_eq_of_coprime (by exact_mod_cast hb0) (by simpa using hcop)
  have hden' : ((x : ℚ) / (y : ℚ)).den = b := by exact_mod_cast hden
  have hfx : x.factorization p = g.factorization p + a.factorization p := by
    rw [ha, Nat.factorization_mul hg0.ne' ha0.ne']
    rfl
  have hfy : y.factorization p = g.factorization p + b.factorization p := by
    rw [hb, Nat.factorization_mul hg0.ne' hb0.ne']
    rfl
  unfold height at small
  rw [hnum,hden'] at small
  simp only [Int.natAbs_natCast] at small
  have ha18 : a ≤ 18 := by omega
  have hb18 : b ≤ 18 := by omega
  constructor
  · rw [ha,hb]
    apply max_lt
    · rw [Nat.mul_comm 19]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hg0
    · rw [Nat.mul_comm 19]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hg0
  refine ⟨a,b,ha0,ha18,hb0,hb18,?_,by rw [ha,hb]; ring⟩
  by_contra! h
  rw [Nat.factorization_eq_zero_of_not_dvd h.1] at hfx
  rw [Nat.factorization_eq_zero_of_not_dvd h.2] at hfy
  omega

theorem sextic (A B : ℤ) (hB : 0 < B) (d u v : ℤ) (hd : 0 < d)
    (hu : 0 < u) (hv : u < v) (hx : 17 ≤ d*u) (gap : d*u+5 ≤ d*v)
    (eq : A*((d*u)^5 - 5*(d*u)^3 + 4*(d*u)) =
      B*((d*v)^5 - 5*(d*v)^3 + 4*(d*v))) :
    let C := A*u^5 - B*v^5
    let D := A*u^3 - B*v^3
    let E := A*u - B*v
    ∃ s : ℤ, s^2 = 25*D^2 - 16*C*E ∧
      0 < 5*D-s ∧ (5*D-s) ∣ 8*E ∧
      289 ≤ (8*E / (5*D-s))*u^2 ∧ 25 ≤ (8*E / (5*D-s))*(v-u)^2 := by
  intro C D E
  have quad : C*(d^2)^2 - 5*D*d^2 + 4*E = 0 := by
    apply mul_left_cancel₀ hd.ne'
    unfold C D E
    linear_combination eq
  have pos : 0 < E := by
    let f := fun z : ℤ => (z^2-1)*(z^2-4)
    have hxy : (d*u)^2 < (d*v)^2 := by
      exact pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    have h0 : 4 < (d*u)^2 := by nlinarith
    have hf : f (d*u) < f (d*v) := by
      unfold f
      apply lt_trans (b := ((d*v)^2-1)*((d*u)^2-4))
      · exact mul_lt_mul_of_pos_right (by omega) (by omega)
      · exact mul_lt_mul_of_pos_left (by omega) (by omega)
    have rel : A*u*f (d*u) = B*v*f (d*v) := by
      apply mul_left_cancel₀ hd.ne'
      unfold f
      linear_combination eq
    have hpos : 0 < f (d*u) := mul_pos (by omega) (by omega)
    have diff := mul_lt_mul_of_pos_left hf (show 0 < B*v from mul_pos hB (by omega))
    rw [← rel] at diff
    exact sub_pos.mpr (lt_of_mul_lt_mul_right diff hpos.le)
  let s := 2*C*d^2 - 5*D
  have ident : 8*E = (5*D-s)*d^2 := by
    unfold s
    linear_combination 2*quad
  have den : 0 < 5*D-s := by
    by_contra! h
    have le := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg d)
    omega
  refine ⟨s,?_,den,⟨d^2,ident⟩,?_⟩
  · unfold s
    linear_combination 4*C*quad
  rw [Int.ediv_eq_of_eq_mul_left den.ne' (ident.trans (mul_comm _ _))]
  rw [← mul_pow,← mul_pow,mul_sub]
  constructor <;> nlinarith

theorem main : H1 → H2 → OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1.H2 := by
  intro left right n m hn hm _ mid
  by_contra! h
  obtain ⟨p,hp,neq⟩ := mid
  obtain ⟨short,a,b,ha,ha',hb,hb',side,ratio⟩ :=
    reduced (L m) (L n) p (L_pos m) (L_pos n) neq h
  obtain ⟨c,hc,dc,mc⟩ := correction m
  obtain ⟨e,he,de,ne⟩ := correction n
  have eq : a*c*((n+1)*(n+2)*(n+3)*(n+4)*(n+5)) =
      b*e*((m+1)*(m+2)*(m+3)*(m+4)*(m+5)) := by
    rw [mc,ne]
    calc
      _ = c*e*(L n*a) := by ring
      _ = _ := by rw [← ratio]; ring
  by_cases low : n ≤ 13
  · have cut := large n m a b c e ha' hb dc he low eq
    exact (not_lt_of_ge (tiny n m hn hm low cut)) short
  let d := Nat.gcd (n+3) (m+3)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u,dx⟩ : d ∣ n+3 := Nat.gcd_dvd_left _ _
  obtain ⟨v,dy⟩ : d ∣ m+3 := Nat.gcd_dvd_right _ _
  have cop : u.Coprime v := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left,← dx,← dy,mul_one]
  have hu : 0 < u := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at dx; omega
  have hv : u < v := lt_of_mul_lt_mul_left (by omega : d*u < d*v) (Nat.zero_le _)
  have eq' : (a:ℤ)*c*(((d:ℤ)*u)^5 - 5*((d:ℤ)*u)^3 + 4*((d:ℤ)*u)) =
      (b:ℤ)*e*(((d:ℤ)*v)^5 - 5*((d:ℤ)*v)^3 + 4*((d:ℤ)*v)) := by
    have cast := congrArg (fun z : ℕ => (z:ℤ)) eq
    push_cast at cast
    rw [show (d:ℤ)*u = n+3 by exact_mod_cast dx.symm,
        show (d:ℤ)*v = m+3 by exact_mod_cast dy.symm]
    linear_combination cast
  obtain ⟨s,sq,pos,dvd,big,far⟩ := sextic ((a:ℤ)*c) ((b:ℤ)*e) (by positivity)
    d u v (by exact_mod_cast hd) (by exact_mod_cast hu) (by exact_mod_cast hv)
    (by exact_mod_cast (show 17 ≤ d*u by omega))
    (by exact_mod_cast (show d*u+5 ≤ d*v by omega)) eq'
  rcases side with haP|hbP
  · exact left a b c e ha ha' hb hb' hc dc he de ⟨p,hp,haP⟩ u v hu hv cop s sq pos dvd big far
  · exact right a b c e ha ha' hb hb' hc dc he de ⟨p,hp,hbP⟩ u v hu hv cop s sq pos dvd big far

end OMA.R_is_19_the_least_possible_height_of_the_lcm_ratio_for_two_dis_p_0105_R1_H2_R1
