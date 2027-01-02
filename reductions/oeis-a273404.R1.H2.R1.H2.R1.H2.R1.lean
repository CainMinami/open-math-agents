import OMAReductions.R_oeis_a273404_R1_H2_R1_H2_R1

namespace OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a273404

/- Existing exact_scale and finite_reps, adapted with credit to the contributors of
https://github.com/lefttosolve2/open-math-agents/blob/5c13a43d956af0f63ddebeb8b0ad1ce910713e7a/reductions/oeis-a273404.R2.lean
The new lemma is scale_mono below; the existing descent is reused instead of claimed anew. -/
private lemma residues (x : ℕ) :
    (x % 2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  have b := Nat.mod_lt x (by decide : 0 < 8)
  generalize he : x % 8 = a at h b
  interval_cases a <;> norm_num at h <;> omega

private lemma halve {x y z w n : ℕ} (h : x^2+y^2+z^2+w^2 = 4*n)
    (e : n%2 = 0 ∨ x%2 = 0) :
    ∃ a b c d : ℕ, x=2*a ∧ y=2*b ∧ z=2*c ∧ w=2*d ∧ a^2+b^2+c^2+d^2=n := by
  have par : x%2=0 ∧ y%2=0 ∧ z%2=0 ∧ w%2=0 := by
    have := residues x
    have := residues y
    have := residues z
    have := residues w
    omega
  refine ⟨x/2,y/2,z/2,w/2, by omega,by omega,by omega,by omega,?_⟩
  have eq (a : ℕ) (ha : a%2=0) : a^2 = 4*(a/2)^2 := by
    calc
      _ = (2*(a/2))^2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  rw [eq x par.1,eq y par.2.1,eq z par.2.2.1,eq w par.2.2.2] at h
  omega

private lemma square4 (n : ℕ) : IsSquare (4*n) ↔ IsSquare n := by
  constructor
  · rintro ⟨v,hv⟩
    have h : v^2 = 4*n := by rw [sq,hv]
    have := residues v
    obtain ⟨k,hk⟩ : ∃ k, v = 2*k := ⟨v/2,by omega⟩
    rw [hk] at hv
    exact ⟨k,by nlinarith⟩
  · rintro ⟨v,rfl⟩
    exact ⟨2*v,by ring⟩

private theorem exact_scale (m : ℕ) : a (16*m) = a m := by
  let reps := fun n => {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let scale := fun t : ℕ × ℕ × ℕ × ℕ => (4*t.1,4*t.2.1,4*t.2.2.1,4*t.2.2.2)
  have im : scale '' reps m = reps (16*m) := by
    ext ⟨x,y,z,w⟩
    constructor
    · rintro ⟨⟨i,j,k,l⟩,⟨le,t,h⟩,eq⟩
      simp only [scale, Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      change i^2+j^2+k^2+l^2 = m at h
      refine ⟨Nat.mul_le_mul_left _ le,?_,?_⟩
      · convert (square4 (i+24*j)).mpr t using 1
        simp only; ring
      · simp only; rw [← h]; ring
    · rintro ⟨le,t,h⟩
      change x^2+y^2+z^2+w^2 = 16*m at h
      change IsSquare (x+24*y) at t
      obtain ⟨i,j,k,l,rfl,rfl,rfl,rfl,ha⟩ := halve (n:=4*m)
        (by omega : x^2+y^2+z^2+w^2 = 4*(4*m)) (Or.inl (by omega))
      have ei : i%2=0 := by
        obtain ⟨v,hv⟩ := t
        rw [← sq] at hv
        have := residues v
        omega
      obtain ⟨b,c,d,e,rfl,rfl,rfl,rfl,hi⟩ := halve ha (Or.inr ei)
      simp only at le
      refine ⟨(b,c,d,e),⟨?_,(square4 (b+24*c)).mp ?_,hi⟩,?_⟩
      · change d ≤ e; omega
      · convert t using 1; ring
      · simp only [scale, Prod.mk.injEq]; omega
  change (reps (16*m)).ncard = (reps m).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
  simp only [scale,Prod.mk.injEq] at *
  omega

private lemma finite_reps (m : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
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



/-! The exact factor-16 descent is already established in the root's R2.
Here we additionally prove monotonicity under arbitrary fourth powers,
so only fourth-power-free inputs and exceptional small cores remain. -/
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
    (finite_reps _)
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

def H1 : Prop := ∀ n : ℕ, 632 < n → ¬16∣n →
  (∀ q : ℕ, 2 ≤ q → ¬q^4∣n) → 1 < a n

def H2 : Prop := ∀ m q : ℕ, m ≤ 632 → 0 < m → ¬16∣m → a m ≤ 1 → 2 ≤ q →
  632 < q^4*m → ¬16∣q^4*m → 1 < a (q^4*m)

def H3 : Prop := ∀ n : ℕ, 0 < n → n ≤ 632 → ¬16∣n → a n = 1 →
  n ∈ ({8,12,23,24,47,71,168,344,632} : Finset ℕ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273404_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  have large : ∀ n : ℕ, 632 < n → ¬16∣n → 1 < a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn h16
      by_cases hfree : ∀ q : ℕ, 2 ≤ q → ¬q^4∣n
      · exact h1 n hn h16 hfree
      push Not at hfree
      obtain ⟨q,hq,⟨m,hm⟩⟩ := hfree
      have hm0 : 0 < m := by
        by_contra! h
        have e : m=0 := by omega
        rw [e,mul_zero] at hm
        omega
      have hq4 : 16 ≤ q^4 := by
        simpa using Nat.pow_le_pow_left hq 4
      have hlt : m < n := by
        have hmul := Nat.mul_le_mul_right m hq4
        omega
      have hm16 : ¬16∣m := by
        intro h
        apply h16
        rw [hm]
        exact dvd_mul_of_dvd_right h _
      have hscale : a m ≤ a (q^4*m) := scale_mono q m (by omega)
      by_cases hsmall : m ≤ 632
      · by_cases hcount : 1 < a m
        · rw [hm]
          exact hcount.trans_le hscale
        · have hnn : 632 < q^4*m := by simpa [←hm] using hn
          have hnd : ¬16∣q^4*m := by simpa [←hm] using h16
          rw [hm]
          exact h2 m q hsmall hm0 hm16 (by omega) hq hnn hnd
      · have hcount := ih m hlt (by omega) hm16
        rw [hm]
        exact hcount.trans_le hscale
  have all : ∀ n : ℕ, 0 < n → a n = 1 →
      ∃ k m : ℕ, m ∈ ({8,12,23,24,47,71,168,344,632} : Finset ℕ) ∧ n=16^k*m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn ha
      by_cases h16 : 16∣n
      · obtain ⟨q,rfl⟩ := h16
        rw [exact_scale] at ha
        obtain ⟨k,m,hm,he⟩ := ih q (by omega) (by omega) ha
        exact ⟨k+1,m,hm,by rw [pow_succ',mul_assoc,←he]⟩
      · by_cases hs : n≤632
        · exact ⟨0,n,h3 n hn hs h16 ha,by simp⟩
        · have := large n (by omega) h16
          omega
  intro n hn ha
  exact Or.inr (all n (by omega) ha)
end OMA.R_oeis_a273404_R1_H2_R1_H2_R1_H2_R1
