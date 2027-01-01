import OMAReductions.R_oeis_a331042_R1_H2_R1
import Mathlib

/-!
# A perimeter parametrization of rational inradius records

Credit: @ordinarybob. Based on the tangency lengths and the divisor
parametrization in the reductions by @para1lel and @kumagi.

At a reduced slope a/b the perimeter is bk and the product is ak.
Once x and k are fixed, the other lengths are the ordered roots of a
quadratic. Thus a finite table of discriminants suffices, and the outer
layer uses only the short rows xk ≤ 18K²/b. The smaller slopes are
controlled separately by combining perimeter and product counts.
-/

namespace OMA.R_oeis_a331042_R1_H2_R1_H2_R1

lemma decode {a b x d : ℕ} (_ha : 0 < a) (hb : 0 < b)
    (h : (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ (fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2) a b) :
    ∃ y z, (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z ∧ b*x*y = a+d := by
  simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
    Nat.mem_divisors] at h
  let e := a * (a+b*x*x) / d
  let y := (a+d)/(b*x)
  let z := (a+e)/(b*x)
  obtain ⟨⟨hx,_⟩,⟨hd,_⟩,h₁,h₂,hy,hz,hxy,hxz⟩ := h
  change b*x*y = a+d at h₁
  change b*x*z = a+e at h₂
  have hde : d*e = a*(a+b*x*x) := Nat.mul_div_cancel' hd
  have hdz : d*z = a*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < b*x)
    linarith only [congrArg (fun n : ℕ => n*d) h₂, congrArg (fun n : ℕ => n*a) h₁, hde]
  refine ⟨y,z,⟨hx,hy,hz,hxy,hxz,?_⟩,h₁⟩
  rw [← mul_assoc, h₁, Nat.add_mul, hdz]
  ring

lemma coverBy {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : Finset (ℕ × ℕ))
    (hs : ∀ x y z, (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z → (x,y) ∈ s) :
    ((fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2) a b).card ≤ s.card := by
  apply le_trans _ (Finset.card_image_le (f := fun p : ℕ × ℕ =>
    (⟨p.1,b*p.1*p.2-a⟩ : (_ : ℕ) × ℕ)) (s := s))
  apply Finset.card_le_card
  rintro ⟨x,d⟩ h
  obtain ⟨y,z,hg,hd⟩ := decode ha hb h
  exact Finset.mem_image.mpr ⟨(x,y),hs x y z hg,by simp [hd]⟩

lemma limits {a b x y z : ℕ} (ha : 0 < a) (h : (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z) :
    a < b*(x*y) ∧ b*(x*y) ≤ 3*a ∧ b*(x*y)*y ≤ a*(x+2*y) := by
  obtain ⟨hx,hy,hz,_,_,he⟩ := h
  have lo : a < b*(x*y) := Nat.lt_of_mul_lt_mul_right
    (by rw [he]; exact Nat.mul_lt_mul_of_pos_left (by omega) ha : a*z < b*(x*y)*z)
  refine ⟨lo, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < z)
    rw [he, show 3*a*z = a*(3*z) by ring]
    exact Nat.mul_le_mul_left a (by omega)
  · have hd : (b*(x*y)-a)*z = a*(x+y) := by
      rw [Nat.sub_mul, he, Nat.mul_add, Nat.add_sub_cancel]
    have hh := Nat.mul_le_mul_left (b*(x*y)-a) hz
    rw [hd,Nat.sub_mul] at hh
    rw [show a*(x+2*y) = a*(x+y)+a*y by ring]
    omega

lemma same_sum {a b x y z u v : ℕ} (hx : 0 < x) (hb : 0 < b)
    (hy : y ≤ z) (hu : u ≤ v) (hs : y+z = u+v)
    (he : b*(x*y)*z = a*(x+y+z)) (hf : b*(x*u)*v = a*(x+u+v)) :
    y=u := by
  have hp : y*z = u*v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b*x by positivity)
    rw [← mul_assoc, ← mul_assoc, mul_assoc b x y, mul_assoc b x u,
        he,hf,add_assoc x y z,add_assoc x u v,hs]
  rcases lt_trichotomy y u with h|h|h
  · nlinarith only [hp,congrArg (fun t : ℕ => t*y) hs,
      Nat.mul_lt_mul_of_pos_left (show y < v by omega) (show 0 < u-y by omega),
      Nat.sub_add_cancel h.le, congrArg (fun t : ℕ => t*v) (Nat.sub_add_cancel h.le),
      congrArg (fun t : ℕ => t*y) (Nat.sub_add_cancel h.le)]
  · exact h
  · nlinarith only [hp,congrArg (fun t : ℕ => t*u) hs,
      Nat.mul_lt_mul_of_pos_left (show u < z by omega) (show 0 < y-u by omega),
      congrArg (fun t : ℕ => t*z) (Nat.sub_add_cancel h.le),
      congrArg (fun t : ℕ => t*u) (Nat.sub_add_cancel h.le)]
lemma sizes {a b K x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hK : K = a/b+1)
    (h : (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z) :
    K ≤ x*y ∧ x*y ≤ 3*K ∧ x ≤ Nat.sqrt (3*K) ∧ x*y*y < K*(x+2*y) := by
  obtain ⟨hl,hh,hu⟩ := limits ha h
  obtain ⟨hx,hy,_,_,_,_⟩ := h
  have hk : a < K*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  have h1 := (Nat.div_lt_iff_lt_mul hb).mpr (show a < x*y*b by rwa [mul_comm])
  have h2 : x*y ≤ 3*K := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [show b*(3*K) = 3*(K*b) by ring]
    omega
  refine ⟨by omega,h2,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left x hy).trans h2),?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  rw [← mul_assoc b (x*y) y, ← mul_assoc b K, mul_comm b K]
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right hk (by omega))

lemma square_encode {a b x y z k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z) (hs : x+y+z=b*k) :
    (x,k) ∈ (fun a b : ℕ =>
    let K := a/b+1
    ((Finset.Icc 1 (Nat.sqrt (3*K))) ×ˢ (Finset.Icc 1 (18*K^2))).filter fun p =>
      let x := p.1
      let k := p.2
      let S := b*k-x
      let D := Nat.sqrt (S^2-4*(a*k/x))
      let y := (S-D)/2
      let z := (S+D)/2
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
        x+y+z=b*k ∧ x*y*z=a*k ∧ (K < x*y → x*k ≤ 18*K^2/b)) a b ∧
    (b*k-x-Nat.sqrt ((b*k-x)^2-4*(a*k/x)))/2=y ∧ (a/b+1 < x*y → (fun a b : ℕ => fun p : ℕ × ℕ =>
    let x := p.1
    let k := p.2
    let S := b*k-x
    let D := Nat.sqrt (S^2-4*(a*k/x))
    a/b+1 < x*((S-D)/2)) a b (x,k)) := by
  let K := a/b+1
  obtain ⟨hpk,hpu,hx',_⟩ := sizes ha hb (rfl : K=a/b+1) h
  have hlow := (limits ha h).1
  obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := h
  have hk : 0 < k := by
    by_contra! h0
    rw [show k=0 by omega,mul_zero] at hs
    omega
  have eq : x*y*z=a*k := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hs] at he
    linarith only [he]
  have hsum : b*k-x=y+z := by omega
  have hr : a*k/x=y*z := Nat.div_eq_of_eq_mul_right hx (by rw [← eq,mul_assoc])
  have hsq : Nat.sqrt ((b*k-x)^2 - 4*(a*k/x)) = z-y := by
    rw [hsum,hr,show (y+z)^2-4*(y*z)=(z-y)^2 by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hz
      rw [ht,Nat.add_sub_cancel_left]
      apply Nat.sub_eq_of_eq_add
      ring, Nat.sqrt_eq']
  have hprod : (b*(x*y)-a)*(x*k) = x*y*(x*y+x*x) := by
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    linarith only [congrArg (fun i => x*(x*y)*i) hs,congrArg (fun i => x*i) eq]
  have hu : x*y*(x*y+x*x) ≤ 18*K^2 := by
    have hv := (Nat.mul_le_mul_left x hy).trans hpu
    nlinarith only [Nat.mul_le_mul hpu (show x*y+x*x ≤ 6*K by omega)]
  have hk' : k ≤ 18*K^2 := (Nat.le_mul_of_pos_left k hx).trans
    ((Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hlow)).trans (hprod.le.trans hu))
  have off : K < x*y → x*k ≤ 18*K^2/b := by
    intro hgt
    have hk0 : a < K*b := (Nat.div_lt_iff_lt_mul hb).mp (by unfold K; omega)
    have hf := Nat.mul_le_mul_left b (show K+1 ≤ x*y by omega)
    rw [Nat.mul_succ, mul_comm b K] at hf
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (by omega : b ≤ b*(x*y)-a)).trans (hprod.le.trans hu)
  have ey : (b*k-x-Nat.sqrt ((b*k-x)^2-4*(a*k/x)))/2=y := by rw [hsq]; omega
  have ez : (b*k-x+Nat.sqrt ((b*k-x)^2-4*(a*k/x)))/2=z := by rw [hsq]; omega
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,ey,ez]
  exact ⟨⟨⟨⟨hx,hx'⟩,hk,hk'⟩,hy,hz,hxy,hxz,hs,eq,off⟩,trivial,id⟩

lemma square_cover {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ((fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2) a b).card ≤ ((fun a b : ℕ =>
    let K := a/b+1
    ((Finset.Icc 1 (Nat.sqrt (3*K))) ×ˢ (Finset.Icc 1 (18*K^2))).filter fun p =>
      let x := p.1
      let k := p.2
      let S := b*k-x
      let D := Nat.sqrt (S^2-4*(a*k/x))
      let y := (S-D)/2
      let z := (S+D)/2
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
        x+y+z=b*k ∧ x*y*z=a*k ∧ (K < x*y → x*k ≤ 18*K^2/b)) a b).card := by
  let f := fun p : ℕ × ℕ =>
    let x := p.1
    let k := p.2
    let S := b*k-x
    let D := Nat.sqrt (S^2-4*(a*k/x))
    (x,(S-D)/2)
  refine (coverBy ha hb (((fun a b : ℕ =>
    let K := a/b+1
    ((Finset.Icc 1 (Nat.sqrt (3*K))) ×ˢ (Finset.Icc 1 (18*K^2))).filter fun p =>
      let x := p.1
      let k := p.2
      let S := b*k-x
      let D := Nat.sqrt (S^2-4*(a*k/x))
      let y := (S-D)/2
      let z := (S+D)/2
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
        x+y+z=b*k ∧ x*y*z=a*k ∧ (K < x*y → x*k ≤ 18*K^2/b)) a b).image f) ?_).trans Finset.card_image_le
  intro x y z h
  have he := h.2.2.2.2.2
  have hd : b ∣ x+y+z :=
    hc.symm.dvd_of_dvd_mul_left ⟨x*y*z, by rw [← he]; ring⟩
  obtain ⟨k,hk⟩ := hd
  have hp := square_encode ha hb h hk
  exact Finset.mem_image.mpr ⟨(x,k),hp.1,Prod.ext rfl hp.2.1⟩

lemma square_off {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ((fun a b : ℕ =>
      {t : ℕ × ℕ × ℕ | (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b t.1 t.2.1 t.2.2 ∧ a/b+1 < t.1*t.2.1}) a b).ncard ≤ (((fun a b : ℕ =>
    let K := a/b+1
    ((Finset.Icc 1 (Nat.sqrt (3*K))) ×ˢ (Finset.Icc 1 (18*K^2))).filter fun p =>
      let x := p.1
      let k := p.2
      let S := b*k-x
      let D := Nat.sqrt (S^2-4*(a*k/x))
      let y := (S-D)/2
      let z := (S+D)/2
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
        x+y+z=b*k ∧ x*y*z=a*k ∧ (K < x*y → x*k ≤ 18*K^2/b)) a b).filter ((fun a b : ℕ => fun p : ℕ × ℕ =>
    let x := p.1
    let k := p.2
    let S := b*k-x
    let D := Nat.sqrt (S^2-4*(a*k/x))
    a/b+1 < x*((S-D)/2)) a b)).card := by
  rw [← Set.ncard_coe_finset]
  let f := fun t : ℕ × ℕ × ℕ => (t.1,(t.1+t.2.1+t.2.2)/b)
  have pack (x y z : ℕ) (hg : (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z) : x+y+z=b*((x+y+z)/b) := by
    have he := hg.2.2.2.2.2
    exact (Nat.mul_div_cancel' (hc.symm.dvd_of_dvd_mul_left
      (show b ∣ a*(x+y+z) from ⟨x*y*z,by rw [← he]; ring⟩))).symm
  apply Set.ncard_le_ncard_of_injOn f
  · rintro ⟨x,y,z⟩ ⟨h,ht⟩
    have hp := square_encode ha hb h (pack x y z h)
    exact Finset.mem_filter.mpr ⟨hp.1,hp.2.2 ht⟩
  · rintro ⟨x,y,z⟩ ⟨h,_⟩ ⟨r,u,v⟩ ⟨h',_⟩ eq
    have ex : x=r := congrArg Prod.fst eq
    subst r
    change (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z at h
    change (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x u v at h'
    have ek : (x+y+z)/b=(x+u+v)/b := congrArg Prod.snd eq
    have hs := pack x y z h
    have hs' := pack x u v h'
    rw [ek] at hs
    have ey := same_sum h.1 hb h.2.2.1 h'.2.2.1 (by omega) h.2.2.2.2.2 h'.2.2.2.2.2
    rw [ey,show z=v by omega]

/-- Absolute multiplicity bounds for all odd reduced fractions below 36. -/
def H1 : Prop :=
  let D := (fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3*a/b))).sigma fun x =>
    (a*(a+b*x*x)).divisors.filter fun d =>
      let e := a*(a+b*x*x)/d
      let y := (a+d)/(b*x)
      let z := (a+e)/(b*x)
      b*x*y = a+d ∧ b*x*z = a+e ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2).card)
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → a%2=1 → b%2=1 → a/b+1 ≤ 36 →
    D a b ≤ if a/b+1 ≤ 3 then 2 else if a/b+1 ≤ 7 then 3 else
      if a/b+1 ≤ 12 then 5 else if a/b+1 ≤ 15 then 6 else 13

/-- The remaining estimate on pairs of first length and perimeter
quotient. An outer-layer count alone also suffices when it is small. -/
def H2 : Prop :=
  let D := (fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3*a/b))).sigma fun x =>
    (a*(a+b*x*x)).divisors.filter fun d =>
      let e := a*(a+b*x*x)/d
      let y := (a+d)/(b*x)
      let z := (a+e)/(b*x)
      b*x*y = a+d ∧ b*x*z = a+e ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2).card)
  let C := (fun a b : ℕ =>
    let K := a/b+1
    ((Finset.Icc 1 (Nat.sqrt (3*K))) ×ˢ (Finset.Icc 1 (18*K^2))).filter fun p =>
      let x := p.1
      let k := p.2
      let S := b*k-x
      let D := Nat.sqrt (S^2-4*(a*k/x))
      let y := (S-D)/2
      let z := (S+D)/2
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
        x+y+z=b*k ∧ x*y*z=a*k ∧ (K < x*y → x*k ≤ 18*K^2/b))
  let F := (fun a b : ℕ => fun p : ℕ × ℕ =>
    let x := p.1
    let k := p.2
    let S := b*k-x
    let D := Nat.sqrt (S^2-4*(a*k/x))
    a/b+1 < x*((S-D)/2))
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → a%2=1 → b%2=1 →
    2*b ≤ (a/b+2)*(a/b+6) →
    let K := a/b+1
    let R := 18*K^2/b
    let L := min R (2*(K+R)^2/b)
    let N := min (C a b).card (3*((C a b).filter (F a b)).card - 1)
    36 < K → K ≤ 2*L^4 → (b < 90*K ∨ b^4 ≤ 162*K^7) → 13 < N →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ a/b ∧ N ≤ D m 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma integer_counts :
    let D := (fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3*a/b))).sigma fun x =>
    (a*(a+b*x*x)).divisors.filter fun d =>
      let e := a*(a+b*x*x)/d
      let y := (a+d)/(b*x)
      let z := (a+e)/(b*x)
      b*x*y = a+d ∧ b*x*z = a+e ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2).card)
    3 ≤ D 3 1 ∧ 5 ≤ D 7 1 ∧ 6 ≤ D 12 1 ∧ 13 ≤ D 15 1 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a331042_R1_H2_R1.H2 := by
  intro small high
  unfold OMA.R_oeis_a331042_R1_H2_R1.H2
  intro D U a b ha hb hc ho ho' hden hcases h3
  have hb0 : 0 < b := by omega
  let K := a/b+1
  rcases hcases with hl|⟨hpow,hbig,hout⟩
  · have h : D a b ≤ if a/b+1 ≤ 3 then 2 else if a/b+1 ≤ 7 then 3 else
        if a/b+1 ≤ 12 then 5 else if a/b+1 ≤ 15 then 6 else 13 :=
      small a b ha hb hc ho ho' hl
    split_ifs at h
    · omega
    · exact ⟨3,by decide,by omega,h.trans integer_counts.1⟩
    · exact ⟨7,by decide,by omega,h.trans integer_counts.2.1⟩
    · exact ⟨12,by decide,by omega,h.trans integer_counts.2.2.1⟩
    · exact ⟨15,by decide,by omega,h.trans integer_counts.2.2.2⟩
  · have hl : 36 < K := by
      by_contra! hn
      have h : D a b ≤ if a/b+1 ≤ 3 then 2 else if a/b+1 ≤ 7 then 3 else
          if a/b+1 ≤ 12 then 5 else if a/b+1 ≤ 15 then 6 else 13 :=
        small a b ha hb hc ho ho' hn
      split_ifs at h <;> omega
    let C := (fun a b : ℕ =>
    let K := a/b+1
    ((Finset.Icc 1 (Nat.sqrt (3*K))) ×ˢ (Finset.Icc 1 (18*K^2))).filter fun p =>
      let x := p.1
      let k := p.2
      let S := b*k-x
      let D := Nat.sqrt (S^2-4*(a*k/x))
      let y := (S-D)/2
      let z := (S+D)/2
      x ≤ y ∧ y ≤ z ∧ x%2=y%2 ∧ x%2=z%2 ∧
        x+y+z=b*k ∧ x*y*z=a*k ∧ (K < x*y → x*k ≤ 18*K^2/b))
    let F := (fun a b : ℕ => fun p : ℕ × ℕ =>
    let x := p.1
    let k := p.2
    let S := b*k-x
    let D := Nat.sqrt (S^2-4*(a*k/x))
    a/b+1 < x*((S-D)/2))
    have hu : D a b ≤ (C a b).card := square_cover ha hb0 hc
    have hf : {t ∈ U a b | K < t.1*t.2.1}.ncard ≤ ((C a b).filter (F a b)).card :=
      square_off ha hb0 hc
    have hle : D a b ≤ min (C a b).card (3*((C a b).filter (F a b)).card-1) :=
      le_min hu (Nat.le_sub_one_of_lt (hout.trans_le (Nat.mul_le_mul_left 3 hf)))
    have hs := OMA.R_oeis_a331042_R1_H2_R1.power_saving (by omega : 0 < K) hpow
    obtain ⟨m,hlo,hhi,hm⟩ := high a b ha hb hc ho ho' hden hl hpow hs (hbig.trans_le hle)
    exact ⟨m,hlo,hhi,hle.trans hm⟩

end OMA.R_oeis_a331042_R1_H2_R1_H2_R1

