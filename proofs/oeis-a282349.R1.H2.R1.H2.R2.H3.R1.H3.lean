import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Uniform bands in @yxchen-leo's Pollock reduction.
-- The elementary permutation argument is shared with our proof of H2 (#432179).

/-!
Cancel the common factor w symbolically. To compute the new numerator in
the naturals, replace subtraction by addition of 12 * 311040 - 1 copies.
It vanishes modulo three, and the band restrictions control its five low
bits. After dividing by twelve this gives exactly the low digits needed
to choose a representation with the first coordinate a unit. Vary that
coordinate alone to reach the required precision.
-/

namespace OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H3

/-- A quadratic with unit linear term and p-divisible quadratic term permutes
every prime-power ring. Use the divided difference to prove injectivity. -/
private theorem permute {p z a b : ℕ} (hp : p.Prime)
    (hz : ¬p ∣ z) (ha : ¬p ∣ a) (hb : p ∣ b)
    (n c v : ℕ) : ∃ x : ℕ, c + z*(x*(a+b*x)) ≡ v [MOD p^n] := by
  have pos := pow_pos hp.pos n
  let f : Fin (p^n) → Fin (p^n) := fun x =>
    ⟨(c + z*(x.val*(a+b*x.val))) % p^n, Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro x y h
    have e : c + z*(x.val*(a+b*x.val)) ≡ c + z*(y.val*(a+b*y.val)) [MOD p^n] :=
      congrArg Fin.val h
    have e' := Nat.ModEq.cancel_left_of_coprime (hp.coprime_pow_of_not_dvd hz).symm
      (Nat.ModEq.add_left_cancel' c e)
    have e'' : x.val*(a+b*(x.val+y.val)) ≡ y.val*(a+b*(x.val+y.val)) [MOD p^n] := by
      calc
        _ = x.val*(a+b*x.val) + b*x.val*y.val := by ring
        _ ≡ y.val*(a+b*y.val) + b*x.val*y.val [MOD p^n] := e'.add_right _
        _ = _ := by ring
    have nd : ¬p ∣ a + b*(x.val+y.val) := fun h' =>
      ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hb (x.val+y.val))).mpr h')
    have last := Nat.ModEq.cancel_right_of_coprime
      (hp.coprime_pow_of_not_dvd nd).symm e''
    exact Fin.ext ((Nat.mod_eq_of_lt x.isLt).symm.trans
      (Eq.trans last (Nat.mod_eq_of_lt y.isLt)))
  obtain ⟨x,h⟩ := Finite.surjective_of_injective inj ⟨v % p^n, Nat.mod_lt _ pos⟩
  exact ⟨x.val, congrArg Fin.val h⟩


private def admissible (i j v : ℕ) : Prop :=
  (i=2 ∧ (j%8=4 ∨ j%32=0 ∧ v%4=0)) ∨
    (v%2=0 ∧ ((i=1 ∧ (j%16=2 ∨ j%16=14)) ∨
    (i=4 ∧ j%16=8) ∨ (i=8 ∧ j%16=0)))

private def good (i d : ℕ) : Prop :=
    (i=2 ∧ (d%8=4 ∨ d%32=24)) ∨ (i=1 ∧ (d%16=12 ∨ d%16=8)) ∨
    ((i=4 ∨ i=8) ∧ d%16=12)

private def lhs (j w S X : ℕ) := j*(6*X^2+1)+2*j^3*w^2*S^2
private def rhs (i j v w S X E : ℕ) :=
    24*(v*E)+6*X*j^2*w*S+4*(2+i^3)*w^2*S^2+2*(2+i)
private def delta (i j v w S X E : ℕ) :=
    lhs j w S X + 3732479 * rhs i j v w S X E

private lemma three (i j v w S X E : ℕ) (hv : v*w=33554432) (hs : S%3 ≠ 0) :
    delta i j v w S X E % 3 = 0 := by
  have hw : w%3 ≠ 0 := by
    intro h
    have := congrArg (· % 3) hv
    rw [Nat.mul_mod, h, mul_zero] at this
    contradiction
  have sq (a : ℕ) (h : a%3 ≠ 0) : a^2 ≡ 1 [MOD 3] := by
    apply ((Nat.mod_modEq _ _).pow 2).symm.trans
    rcases (by omega : a%3=1 ∨ a%3=2) with h|h <;> rw [h] <;> decide
  have cube (a : ℕ) : a^3 ≡ a [MOD 3] := by
    apply ((Nat.mod_modEq _ _).pow 3).symm.trans
    refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _)
    rcases (by omega : a%3=0 ∨ a%3=1 ∨ a%3=2) with h|h|h <;> rw [h] <;> decide
  have e₁ : lhs j w S X ≡ j*(0+1)+2*j*1*1 [MOD 3] :=
    (((show 6 ≡ 0 [MOD 3] by decide).mul_right (X^2) |>.trans
      (by rw [zero_mul])).add_right 1 |>.mul_left j).add
        ((((cube j).mul_left 2).mul (sq w hw)).mul (sq S hs))
  have e₂ : rhs i j v w S X E ≡ 0+0+4*(2+i)*1*1+2*(2+i) [MOD 3] := by
    have h₁ := (show 24 ≡ 0 [MOD 3] by decide).mul_right (v*E)
    have h₂ := ((((show 6 ≡ 0 [MOD 3] by decide).mul_right X).mul_right (j^2)).mul_right w).mul_right S
    simp only [zero_mul] at h₁ h₂
    exact ((h₁.add h₂).add (((((cube i).add_left 2).mul_left 4).mul (sq w hw)).mul
      (sq S hs))).add_right _
  have both := e₁.add (e₂.mul_left 3732479)
  unfold delta
  rw [show _ = _ from (both : (_ : ℕ) % 3 = _)]
  omega

private lemma residue_check : ∀ j : Fin 32, ∀ i : Fin 9, ∀ a : Fin 4,
      admissible i.val j.val a.val → ∀ x : Fin 8,
        good i.val (j.val*(6*x.val^2+1)+31*(24*a.val+2*(2+i.val))) := by
    unfold admissible good
    decide +kernel

private lemma low (i j v w S X E : ℕ) (hw : 16 ∣ w) (ha : admissible i j v) :
    good i (delta i j v w S X E) := by
  have hsq : 32 ∣ w^2 := by obtain ⟨l,rfl⟩ := hw; exact ⟨8*l^2,by ring⟩
  have h₂ : 32 ∣ 6*X*j^2*w*S := by
    obtain ⟨l,rfl⟩ := hw
    exact ⟨3*X*j^2*l*S,by ring⟩
  have h₁ : lhs j w S X ≡ j*(6*X^2+1) [MOD 32] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsq _) _)
  have h₃ : rhs i j v w S X E ≡ 24*(v*E)+2*(2+i) [MOD 32] :=
    ((Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsq _) _)).trans
      (Nat.add_modEq_left_iff.mpr h₂)).add_right _
  have red : delta i j v w S X E ≡
      j%32*(6*(X%8)^2+1)+31*(24*(v*E%4)+2*(2+i)) [MOD 32] := by
    apply (h₁.add (h₃.mul_left 3732479)).trans
    have hx : 6*X^2 ≡ 6*(X%8)^2 [MOD 32] := by
      have hz := Nat.mod_add_div X 8
      generalize X%8 = r at *
      generalize X/8 = t at *
      rw [← hz]
      rw [show 6*(r+8*t)^2 = 6*r^2+32*(3*r*t+12*t^2) by ring]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    have hv : 24*(v*E) ≡ 24*(v*E%4) [MOD 32] :=
      ((Nat.mod_modEq (v*E) 4).symm.mul_left' 24).of_dvd (by decide)
    exact ((Nat.mod_modEq j 32).symm.mul (hx.add_right 1)).add
      ((show 3732479 ≡ 31 [MOD 32] by decide).mul (hv.add_right _))
  have hh : admissible i (j%32) (v*E%4) := by
    have h (d : ℕ) (hd : d ∣ v) : d ∣ v*E := dvd_mul_of_dvd_left hd E
    have h4 : v%4=0 → (v*E)%4=0 := fun h' => Nat.dvd_iff_mod_eq_zero.mp (h _ (Nat.dvd_of_mod_eq_zero h'))
    have h2 : v%2=0 → (v*E)%2=0 := fun h' => Nat.dvd_iff_mod_eq_zero.mp (h _ (Nat.dvd_of_mod_eq_zero h'))
    unfold admissible at *
    omega
  have hi : i<9 := by unfold admissible at ha; omega
  have ok := residue_check ⟨j%32,by omega⟩ ⟨i,hi⟩ ⟨v*E%4,by omega⟩ hh ⟨X%8,by omega⟩
  dsimp only at ok
  unfold good at ok ⊢
  rw [show delta i j v w S X E % 8 = _ from red.of_dvd (by decide : 8 ∣ 32),
      show delta i j v w S X E % 16 = _ from red.of_dvd (by decide : 16 ∣ 32),
      show delta i j v w S X E % 32 = _ from red]
  exact ok


private lemma cover {p n i t M : ℕ} (hp : p.Prime) (hM : M = if p=2 then 8 else p)
    (ht : t < p^n)
    (cert : ∃ x y z : Fin 3, ¬p ∣ x.val ∧ (x.val^2 + y.val^2 + i*z.val^2)%M = t%M) :
    ∃ x y z : ℕ, x < p^n ∧ y < p^n ∧ z < p^n ∧
      (1*(1*x^2+1*y^2+i*z^2))%(p^n)=t := by
  obtain ⟨x,y,z,hx,e⟩ := cert
  let q := fun X : ℕ => X^2 + y.val^2 + i*z.val^2
  obtain ⟨a,b,u,ha,hb,eq⟩ : ∃ a b u : ℕ, ¬p ∣ a ∧ p ∣ b ∧
      ∀ l : ℕ, q (x.val+u*l) = q x.val + M*(l*(a+b*l)) := by
    subst M
    by_cases h : p = 2
    · subst p
      exact ⟨x.val,2,4,hx,dvd_refl _,fun l => by simp only [q,if_true]; ring⟩
    · have nd : ¬p ∣ 2 := fun h' => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
      refine ⟨2*x.val,p,p,fun hd => (hp.dvd_mul.mp hd).elim nd hx,dvd_refl _,fun l => ?_⟩
      simp only [q,if_neg h]
      ring
  obtain ⟨l,h⟩ := permute hp (show ¬p ∣ 1 from hp.not_dvd_one) ha hb n (q x.val/M) (t/M)
  rw [one_mul] at h
  have out : q (x.val+u*l) ≡ t [MOD p^n] := by
    calc
      _ = q x.val%M + M*(q x.val/M+l*(a+b*l)) := by
        rw [eq, mul_add M, ← add_assoc, Nat.mod_add_div]
      _ ≡ t%M + M*(t/M) [MOD p^n] := by
        rw [show q x.val%M=t%M from e]
        exact (h.mul_left M).add_left _
      _ = t := Nat.mod_add_div _ _
  have pos := pow_pos hp.pos n
  refine ⟨(x.val+u*l)%p^n,y.val%p^n,z.val%p^n,Nat.mod_lt _ pos,Nat.mod_lt _ pos,Nat.mod_lt _ pos,?_⟩
  simp only [one_mul]
  have sq (r : ℕ) := (Nat.mod_modEq r (p^n)).pow 2
  exact Eq.trans ((((sq _).add (sq _)).add ((sq _).mul_left i)).trans out) (Nat.mod_eq_of_lt ht)

private lemma table (i d t m b : ℕ) (hg : good i d) (hd : d%3=0)
    (hm : (m,b) ∈ [(4096,256),(2187,243),(125,5)]) (ht : t < m)
    (hr : t%b=d/12%311040%b) :
    ∃ x y z : ℕ, x < m ∧ y < m ∧ z < m ∧ (1*(1*x^2+1*y^2+i*z^2))%m=t := by
  have hi : i<9 := by unfold good at hg; omega
  have ii : i=1 ∨ i=2 ∨ i=4 ∨ i=8 := by unfold good at hg; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hz : ∀ a : Fin 9, ∀ u : Fin 8, good a.val (12*u.val) →
        ∃ x y z : Fin 3, ¬2 ∣ x.val ∧ (x.val^2+y.val^2+a.val*z.val^2)%8 = u.val := by
      unfold good
      decide +kernel
    have hr' : good i (12*(t%8)) := by
      unfold good at hg ⊢
      omega
    exact cover (n:=12) Nat.prime_two (M:=8) rfl ht
      (hz ⟨i,hi⟩ ⟨t%8,by omega⟩ hr')
  · have hz : ∀ a : Fin 9, (a.val=1 ∨ a.val=2 ∨ a.val=4 ∨ a.val=8) →
        ∀ u : Fin 3, ∃ x y z : Fin 3, ¬3 ∣ x.val ∧ (x.val^2+y.val^2+a.val*z.val^2)%3 = u.val := by
      decide +kernel
    exact cover (n:=7) Nat.prime_three (M:=3) rfl ht
      (hz ⟨i,hi⟩ ii ⟨t%3,by omega⟩)
  · have hz : ∀ a : Fin 9, ∀ u : Fin 5,
        ∃ x y z : Fin 3, ¬5 ∣ x.val ∧ (x.val^2+y.val^2+a.val*z.val^2)%5 = u.val := by
      decide +kernel
    exact cover (n:=3) (by decide : Nat.Prime 5) (M:=5) rfl ht
      (hz ⟨i,hi⟩ ⟨t%5,by omega⟩)

theorem main : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H3 := by
  intro i j v w S X E hv hw hs ha
  let d := delta i j v w S X E
  have h := low i j v w S X E hw ha
  have h3 := three i j v w S X E hv hs
  have hd : 12*(d/12)=d := by
    unfold good at h
    dsimp [d]
    omega
  let r := d/12%311040
  refine ⟨r,Nat.mod_lt _ (by decide),?_,fun m b hm t ht hr => table i d t m b h h3 hm ht hr⟩
  have hr : d ≡ 12*r [MOD 12*311040] := by
    have u := (Nat.mod_modEq (d/12) 311040).symm.mul_left' 12
    rw [hd] at u
    exact u
  have eq : lhs j w S X ≡ rhs i j v w S X E + 12*r [MOD 12*311040] := by
    have hh := hr.add_left (rhs i j v w S X E)
    rw [show rhs i j v w S X E + d =
        lhs j w S X + 12*311040*rhs i j v w S X E by dsimp [d,delta]; ring] at hh
    exact Nat.add_modulus_mul_modEq_iff.mp hh
  have fin := eq.mul_left' w
  rw [show w*(12*311040) = 12*w*311040 by ring] at fin
  have big : 805306368 = 24*(v*w) := by rw [hv]
  rw [big]
  rw [show (j*w)*(6*X^2+1)+2*(j*w)^3*S^2 = w * lhs j w S X by unfold lhs; ring]
  rw [show 24*(v*w)*E+6*X*(j*w)^2*S+4*(1^3+1^3+i^3)*w^3*S^2+
      2*(1+1+i)*w+12*w*r = w*(rhs i j v w S X E + 12*r) by unfold rhs; ring]
  exact fin

end OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H3

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H3 :=
  OMA.P_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H3.main
