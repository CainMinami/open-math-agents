import OMAStatements.S_mo_353388_c3
-- mo-353388-c3 2027-01-02T11:24:25Z a5036d6aee1c9f1a221e194b7dea859cb1c35129
-- Model: GPT-6
-- Adapted from proofs/mo-353388-c2.lean by kent234535
open OMA.S_mo_353388_c3
set_option maxHeartbeats 12000000 in
theorem OMA.solution : type_of% @OMA.S_mo_353388_c3.main := by
  have line (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s p q r : ℤ) :
      OnRulingLine a b s p q r ↔
      a*(r+q) = 3*b*(p+s) ∧ b*(r-q) = a*(p-s) := by
    constructor
    · rintro ⟨e,f⟩
      constructor
      · apply mul_left_cancel₀ (show (2:ℤ)*b ≠ 0 by positivity)
        linear_combination f + e
      · apply mul_left_cancel₀ (show (2:ℤ)*a ≠ 0 by positivity)
        linear_combination f - e
    · rintro ⟨e,f⟩
      constructor
      · linear_combination (b:ℤ)*e - (a:ℤ)*f
      · linear_combination (b:ℤ)*e + (a:ℤ)*f
  have quad (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s p q r : ℤ)
      (hs : s = 1 ∨ s = -1) (h : OnRulingLine a b s p q r) :
      3*p^2 + q^2 = r^2+3 := by
    obtain ⟨e,f⟩ := (line a b ha hb s p q r).mp h
    apply mul_left_cancel₀ (show (b:ℤ) ≠ 0 by positivity)
    rcases hs with rfl|rfl
    · linear_combination -(r+q)*f - (p-1)*e
    · linear_combination -(r+q)*f - (p+1)*e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨ha,hb,hc,hl⟩ s hs
    obtain ⟨g,c,u,hf,ag,gc,gu,gb,go,co⟩ :
        ∃ g c u : ℕ, rulingFactor a = (g,c,u) ∧ a = g*u ∧ g*c = 3 ∧
          u.Coprime c ∧ b.Coprime g ∧ g%2 = 1 ∧ c%2 = 1 := by
      by_cases h : 3 ∣ a
      · exact ⟨3,1,a/3,by simp [rulingFactor,h],(Nat.mul_div_cancel' h).symm,rfl,
          Nat.coprime_one_right _,(hc.of_dvd_left h).symm,rfl,rfl⟩
      · exact ⟨1,3,a,by simp [rulingFactor,h],by simp,rfl,
          ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm,
          Nat.coprime_one_right _,rfl,rfl⟩
    have hg : 0 < g := Nat.pos_of_ne_zero (by intro h; simp [h] at gc)
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at ag; omega)
    have ub := Nat.isCoprime_iff_coprime.mpr (hc.of_dvd_left (show u ∣ a by rw [ag]; exact dvd_mul_left _ _))
    have uc := Nat.isCoprime_iff_coprime.mpr gu
    have bg := Nat.isCoprime_iff_coprime.mpr gb
    have A : (a:ℤ) = g*(u:ℤ) := by exact_mod_cast ag
    have G : (g:ℤ)*c = 3 := by exact_mod_cast gc
    let B := (u:ℤ)*b
    let D := (c:ℤ)*b^2 - (g:ℤ)*u^2
    let E := (c:ℤ)*b^2 + (g:ℤ)*u^2
    have bp : 0 < B := by unfold B; positivity
    have dp : 0 < D := by
      apply pos_of_mul_pos_right _ (show (0:ℤ) ≤ g by positivity)
      have t : (a:ℤ)^2 < 3*(b:ℤ)^2 := by exact_mod_cast hl
      rw [A,← G] at t
      unfold D
      nlinarith only [t]
    have ep : 0 < E := by unfold E; positivity
    have cop : IsCoprime B D := by
      apply IsCoprime.mul_left
      · convert (uc.mul_right (ub.mul_right ub)).add_mul_left_right (-(g:ℤ)*u) using 1 <;> try rfl
        unfold D; ring
      · convert (bg.mul_right (ub.symm.mul_right ub.symm)).neg_right.add_mul_left_right ((c:ℤ)*b) using 1 <;> try rfl
        unfold D; ring
    have norm (p q r : ℤ) : OnRulingLine a b s p q r ↔
        2*B*q = D*p+s*E ∧ 2*B*r = E*p+s*D := by
      unfold OnRulingLine B D E
      rw [A,← G]
      constructor
      · rintro ⟨e,f⟩
        constructor
        · apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by positivity)
          linear_combination e
        · apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by positivity)
          linear_combination f
      · rintro ⟨e,f⟩
        constructor
        · linear_combination (g:ℤ)*e
        · linear_combination (g:ℤ)*f
    have parity : (u%2 = 1 ∧ b%2 = 1 → D%2 = 0 ∧ E%2 = 0) ∧
        (¬(u%2 = 1 ∧ b%2 = 1) → D%2 = 1) := by
      have oo : u%2 = 1 ∨ b%2 = 1 := by
        by_contra h
        have h1 : 2 ∣ u := by omega
        have h2 : 2 ∣ b := by omega
        have hh := Nat.dvd_gcd h1 h2
        rw [show u.gcd b = 1 from Nat.isCoprime_iff_coprime.mp ub] at hh
        omega
      have g1 : (g:ℤ)%2 = 1 := by omega
      have c1 : (c:ℤ)%2 = 1 := by omega
      unfold D E
      rw [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.mul_emod (g:ℤ),g1,c1,
        sq,sq,Int.mul_emod (b:ℤ),Int.mul_emod (u:ℤ)]
      rcases (show (u:ℤ)%2 = 0 ∨ (u:ℤ)%2 = 1 by omega) with h|h <;>
        rcases (show (b:ℤ)%2 = 0 ∨ (b:ℤ)%2 = 1 by omega) with k|k <;>
        rw [h,k] <;> norm_num <;> omega
    obtain ⟨x,y,z,sl,xp,yp,zp,ey,ez,div⟩ :
        ∃ x y z : ℤ, rulingSlope a b = (x,y,z) ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
        2*B*y = D*x ∧ 2*B*z = E*x ∧ ∀ t v : ℤ, 2*B*v = D*t → x ∣ t := by
      unfold rulingSlope
      rw [hf]
      by_cases h : u%2 = 1 ∧ b%2 = 1
      · obtain ⟨d,e⟩ := parity.1 h
        refine ⟨B,D/2,E/2,by simp [h,B,D,E],bp,by omega,by omega,?_,?_,?_⟩
        · have dd : 2*(D/2) = D := by omega
          linear_combination B * dd
        · have ee : 2*(E/2) = E := by omega
          linear_combination B * ee
        · intro t v eq
          apply cop.dvd_of_dvd_mul_left
          exact ⟨2*v,by rw [← eq]; ring⟩
      · refine ⟨2*B,D,E,by simp [h,B,D,E,mul_assoc],by positivity,dp,ep,by ring,by ring,?_⟩
        intro t v eq
        have odd := parity.2 h
        have cop2 : IsCoprime 2 D := ⟨-(D/2),1,by omega⟩
        exact (cop2.mul_left cop).dvd_of_dvd_mul_left ⟨v,eq.symm⟩
    rw [hf,sl]
    obtain ⟨i,j,ij⟩ := ub
    refine ⟨⟨i*s,-j*s,?_⟩,⟨xp,yp,zp⟩,?_⟩
    · dsimp
      linear_combination s*ij
    intro t k h
    change (u:ℤ)*t-b*k = s at h
    simp only [rulingLine, rulingBase, hf, sl]
    let P := (u:ℤ)*t+b*k
    let Q := (c:ℤ)*b*t-g*u*k
    let R := (c:ℤ)*b*t+g*u*k
    have family (n : ℤ) : OnRulingLine a b s (P+x*n) (Q+y*n) (R+z*n) := by
      rw [norm]
      constructor
      · unfold P Q B D E
        unfold B D at ey
        linear_combination n*ey + ((c:ℤ)*b^2+g*u^2)*h
      · unfold P R B D E
        unfold B E at ez
        linear_combination n*ez + ((c:ℤ)*b^2-g*u^2)*h
    constructor
    · intro n
      exact quad a b ha hb s _ _ _ hs (family n)
    intro p q r
    constructor
    · intro hh
      obtain ⟨e,f⟩ := (norm p q r).mp hh
      have base := (norm _ _ _).mp (family 0)
      simp only [mul_zero,add_zero] at base
      obtain ⟨n,hn⟩ := div (p-P) (q-Q) (by linear_combination e - base.1)
      have pn : P+x*n = p := by linarith
      obtain ⟨eq,er⟩ := (norm _ _ _).mp (family n)
      rw [pn] at eq er
      have nz : 2*B ≠ 0 := by positivity
      refine ⟨n,?_,?_⟩
      · exact Prod.ext pn (Prod.ext (mul_left_cancel₀ nz (eq.trans e.symm)) (mul_left_cancel₀ nz (er.trans f.symm)))
      · intro m hm
        have pm : P+x*m = p := congrArg Prod.fst hm
        exact mul_left_cancel₀ xp.ne' (add_left_cancel (pm.trans pn.symm))
    · rintro ⟨n,hn,_⟩
      change (P+x*n,Q+y*n,R+z*n) = (p,q,r) at hn
      simp only [Prod.mk.injEq] at hn
      rw [← hn.1,← hn.2.1,← hn.2.2]
      exact family n
  · intro p q r
    norm_num [OnRulingLine]
    omega
  · rintro a b ⟨ha,hb,hc,_⟩ hn s hs
    have ne : (a:ℤ) ≠ b := by
      intro h
      have : a = b := by omega
      subst b
      simp [Nat.Coprime] at hc
      exact hn (by simp [hc])
    have aux (p q r : ℕ) (hp : 2 ≤ p) (h : OnRulingLine a b s p q r)
        (k : IsKnownFamily p q r) :
        (b:ℤ)*(p+s) = a*(p-s:ℤ) ∧ (q:ℤ) = p-2*s ∧ (r:ℤ) = 2*p-s := by
      have e := ((line a b ha hb s p q r).mp h).2
      have t : (↑r-↑q:ℤ) ≠ ↑p-s := by
        intro he
        rw [he] at e
        exact ne (mul_right_cancel₀ (by omega : (p-s:ℤ) ≠ 0) e.symm)
      unfold IsKnownFamily at k
      rw [show (↑r-↑q:ℤ) = ↑p+s by omega] at e
      exact ⟨e,by omega,by omega⟩
    intro p q r x y z hp hx h k g j
    obtain ⟨e,u,v⟩ := aux p q r hp h k
    obtain ⟨f,w,t⟩ := aux x y z hx g j
    have : (p:ℤ) = x := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination f - e
    omega
  · intro p q r hp hq hr
    suffices H : ∀ s : ℤ, s = 1 ∨ s = -1 →
        (3*p^2 + q^2 = r^2+3 ↔ ∃! ab : ℕ × ℕ, ValidSlope ab.1 ab.2 ∧
          OnRulingLine ab.1 ab.2 s p q r) from ⟨H 1 (.inl rfl),H (-1) (.inr rfl)⟩
    intro s hs
    constructor
    · intro he
      have e : 3*(p:ℤ)^2 + (q:ℤ)^2 = (r:ℤ)^2+3 := by exact_mod_cast he
      have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
      have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq.two_le
      have hr' : (q:ℤ) < r := by nlinarith
      have hps : 0 < (p:ℤ)-s := by omega
      obtain ⟨a,b,ha,hb,hc,h⟩ : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
          (b:ℤ)*(↑r-↑q:ℤ) = a*(p-s:ℤ) := by
        let x := (↑r-↑q:ℤ).toNat
        let y := (p-s:ℤ).toNat
        have hx : (x:ℤ) = (r:ℤ)-q := Int.toNat_of_nonneg (by omega : 0 ≤ (r:ℤ)-q)
        have hy : (y:ℤ) = (p:ℤ)-s := Int.toNat_of_nonneg hps.le
        have xp : 0 < x := by omega
        have yp : 0 < y := by omega
        have hg := Nat.gcd_pos_of_pos_left y xp
        have dx := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
        have dy := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
        refine ⟨_,_,Nat.div_pos (Nat.le_of_dvd xp (Nat.gcd_dvd_left x y)) hg,
          Nat.div_pos (Nat.le_of_dvd yp (Nat.gcd_dvd_right x y)) hg,
          Nat.coprime_div_gcd_div_gcd hg,?_⟩
        rw [← hx,← hy]
        exact_mod_cast (show y / x.gcd y * x = x / x.gcd y * y by
          linear_combination (x / x.gcd y)*dy - (y / x.gcd y)*dx)
      have f : (a:ℤ)*(↑r+↑q:ℤ) = 3*b*(p+s:ℤ) := by
        apply mul_right_cancel₀ hps.ne'
        rcases hs with rfl|rfl <;> linear_combination -(↑r+↑q:ℤ)*h - (b:ℤ)*e
      have lt : (a:ℤ)^2 < 3*(b:ℤ)^2 := by
        have t : (↑r-↑q:ℤ)^2 < 3*(p-s:ℤ)^2 := by
          have t1 : (3:ℤ)*p < (↑r-↑q:ℤ)*q + 3 := by
            by_contra! hh
            have hh' : (↑r-↑q:ℤ)*q ≤ 3*(p-1:ℤ) := by linarith
            have w := mul_le_mul_of_nonneg_left hh' (show 0 ≤ (r:ℤ)+q by omega)
            have z : (p+1:ℤ)*q ≤ (↑r+↑q:ℤ) := by
              apply le_of_mul_le_mul_left _ (show (0:ℤ)<3*(p-1:ℤ) by omega)
              nlinarith [congrArg (fun x : ℤ => x*q) e]
            nlinarith [mul_self_le_mul_self (by positivity) (show (p:ℤ)*q ≤ r by linarith),
              mul_le_mul_of_nonneg_left (show (4:ℤ) ≤ (q:ℤ)^2 by nlinarith) (show 0 ≤ (p:ℤ)^2-1 by nlinarith)]
          rcases hs with rfl|rfl <;> nlinarith
        apply lt_of_mul_lt_mul_right _ (sq_nonneg (p-s:ℤ))
        rw [← mul_pow, ← h, mul_pow]
        nlinarith only [mul_lt_mul_of_pos_left t (show 0 < (b:ℤ)^2 by positivity)]
      refine ⟨(a,b),⟨⟨ha,hb,hc,by exact_mod_cast lt⟩,(line a b ha hb s p q r).mpr ⟨f,h⟩⟩,?_⟩
      rintro ⟨u,v⟩ ⟨⟨hu,hv,huv,_⟩,hh⟩
      have g := ((line u v hu hv s p q r).mp hh).2
      have eq : u*b = a*v := by
        suffices w : (u:ℤ)*b = (a:ℤ)*v by exact_mod_cast w
        apply mul_right_cancel₀ hps.ne'
        linear_combination (v:ℤ)*h - (b:ℤ)*g
      have ua : u = a := Nat.dvd_antisymm
        (huv.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right u b : u ∣ a*v))
        (hc.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right a v : a ∣ u*b))
      subst u
      exact Prod.ext rfl (mul_left_cancel₀ ha.ne' eq.symm)
    · rintro ⟨⟨a,b⟩,⟨⟨ha,hb,_,_⟩,hl⟩,_⟩
      exact_mod_cast quad a b ha hb s p q r hs hl
  · norm_num [IsNewPrimeInstance, ValidSlope, rulingLine, rulingBase, rulingSlope,
      rulingFactor, IsPrimeSolution, IsKnownFamily, Nat.Coprime, Nat.gcd]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro k m s (rfl|rfl) <;> ring
    · intro p q r
      constructor
      · rintro ⟨⟨hp,hq,hr,e⟩,rfl⟩
        have h : 3*p^2 = 4*q + 7 := by nlinarith
        rcases hp.eq_two_or_odd with h2 | hodd
        · rw [h2] at h
          norm_num at h
          omega
        obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 2*m + 1 := ⟨p/2, by omega⟩
        subst p
        have hmpos : 0 < m := by have := hp.two_le; omega
        exact ⟨m,hmpos,rfl,by nlinarith,by nlinarith,hp,hq,hr⟩
      · rintro ⟨m,hm,rfl,h,rfl,hp,hq,hr⟩
        exact ⟨⟨hp,hq,hr,by rw [← h]; nlinarith⟩,by omega⟩
    · norm_num [IsPrimeSolution]
    · intro p q r
      constructor
      · rintro ⟨⟨hp,hq,hr,e⟩,rfl⟩
        have h : 3*p^2 = 8*q + 19 := by nlinarith
        rcases hp.eq_two_or_odd with h2 | hodd
        · subst p; nlinarith
        obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 2*m + 1 := ⟨p/2, by omega⟩
        subst p
        have hmpos : 2 ≤ m := by
          by_contra! hlt
          interval_cases m <;> nlinarith [hq.two_le]
        exact ⟨m,hmpos,rfl,by nlinarith,rfl,hp,hq,hr⟩
      · rintro ⟨m,hm,rfl,h,rfl,hp,hq,hr⟩
        exact ⟨⟨hp,hq,hr,by nlinarith⟩,rfl⟩
    · norm_num [IsPrimeSolution, IsKnownFamily]
  · refine ⟨?_,rfl,by norm_num [IsPrimeSolution],by norm_num [IsKnownFamily]⟩
    intro n
    have inv : 0 < (pellPair n).1 ∧ 2*(pellPair n).1^2 = 5*(pellPair n).2^2+3 := by
      induction n with
      | zero => decide
      | succ n ih =>
        simp only [pellPair]
        constructor <;> nlinarith [ih.1, ih.2]
    simp only [pellTriple, pellPair, Nat.add_sub_cancel]
    refine ⟨by omega,by omega,by nlinarith [inv.2],by nlinarith [inv.2],by omega⟩
