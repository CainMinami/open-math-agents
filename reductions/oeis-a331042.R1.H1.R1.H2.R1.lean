import OMAReductions.R_oeis_a331042_R1_H1_R1
import Mathlib

/-!
# Counting pairs of half lengths for A331042

Credit: @ordinarybob. The tangency parametrization and parity argument
come from the parent reductions by @para1lel and @kumagi.

All three lengths here are even. Write them as 2i, 2j, 2k in increasing
order and put P = ij. The positive defect 4bP-a divides 4P(i+j), a
number independent of the slope. The inequality k ≥ j restricts the
admissible pairs further. Thus the remaining search needs only a table
of pairs and small divisors, without enumerating the third length.

The small counts give witnesses at the integer slopes 7 and 15.
Higher multiplicities must be sought at a/b ≥ 24, with at least four
different pairs strictly beyond the first possible product.
-/

namespace OMA.R_oeis_a331042_R1_H1_R1_H2_R1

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

lemma halve {a b x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) (hg : (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z) :
    ∃ i j, x = 2*i ∧ y = 2*j ∧ (i,j) ∈ (fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j)) a b := by
  obtain ⟨hl,hu,hy'⟩ := limits ha hg
  obtain ⟨hx,hy,_,hxy,hxz,he⟩ := hg
  have ev := (OMA.R_oeis_a331042_R1_H1_R1.scaled hb hc hp hxy hxz he).1
  obtain ⟨i,rfl⟩ := Nat.dvd_of_mod_eq_zero ev
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero (hxy.symm.trans ev)
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero (hxz.symm.trans ev)
  have hi : 0 < i := by omega
  have hij : i ≤ j := by omega
  have e : b*(2*i*(2*j)) = 4*b*(i*j) := by ring
  rw [e] at hl hu hy' he
  have heq : 4*b*(i*j)*k = a*(i+j+k) := by linarith only [he]
  have hd : 4*b*(i*j)-a ∣ 4*(i*j)*(i+j) := by
    have hcop : b.Coprime (4*b*(i*j)-a) := by
      have hab : b ∣ 4*b*(i*j) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hdiv : b.gcd (4*b*(i*j)-a) ∣ a := by
        have ht := Nat.dvd_sub ((Nat.gcd_dvd_left b (4*b*(i*j)-a)).trans hab)
          (Nat.gcd_dvd_right b (4*b*(i*j)-a))
        rwa [Nat.sub_sub_self hl.le] at ht
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one
        (by simpa [hc.symm.gcd_eq_one] using Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hdiv))
    apply hcop.symm.dvd_of_dvd_mul_left
    refine ⟨i+j+k, ?_⟩
    rw [Nat.sub_mul, ← heq, Nat.mul_add _ (i+j) k, Nat.add_sub_cancel]
    ring
  have bound : i*j ≤ 3*a/(4*b) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*b)).mpr
    rwa [mul_comm]
  refine ⟨i,j,rfl,rfl,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hi,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left i hij).trans bound)⟩,
    Finset.mem_Icc.mpr ⟨by omega,(Nat.le_mul_of_pos_left j hi).trans bound⟩⟩,hij,hl,?_,hd⟩⟩
  change 4*b*(i*j)*j ≤ a*(i+2*j)
  linarith only [hy']

lemma count_pairs {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) : ((fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2) a b).card ≤ ((fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j)) a b).card := by
  let f := fun p : ℕ × ℕ => (2*p.1,2*p.2)
  refine (coverBy ha hb (((fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j)) a b).image f) ?_).trans Finset.card_image_le
  intro x y z h
  obtain ⟨i,j,rfl,rfl,hm⟩ := halve ha hb hc hp h
  exact Finset.mem_image.mpr ⟨(i,j),hm,rfl⟩

lemma outer {a b J : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hp : a%2=0 ∨ b%2=0) :
    {t ∈ (fun a b : ℕ =>
      {t : ℕ × ℕ × ℕ | (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b t.1 t.2.1 t.2.2}) a b | 4*J < t.1*t.2.1}.ncard ≤
      (((fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j)) a b).filter fun p => J < p.1*p.2).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun t : ℕ × ℕ × ℕ => (t.1/2,t.2.1/2))
  · rintro ⟨x,y,z⟩ ⟨hg,ht⟩
    change (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z at hg
    change 4*J < x*y at ht
    obtain ⟨i,j,rfl,rfl,hm⟩ := halve ha hb hc hp hg
    rw [show 2*i*(2*j) = 4*(i*j) by ring] at ht
    simpa only [Finset.mem_coe, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using
      (show (i,j) ∈ (((fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j)) a b).filter fun p => J < p.1*p.2) from
        Finset.mem_filter.mpr ⟨hm,by change J < i*j; omega⟩)
  · rintro ⟨x,y,z⟩ ⟨h,_⟩ ⟨u,v,w⟩ ⟨h',_⟩ he
    change (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b x y z at h
    change (fun a b x y z : ℕ =>
      0 < x ∧ x ≤ y ∧ y ≤ z ∧ x%2 = y%2 ∧ x%2 = z%2 ∧
        b*(x*y)*z = a*(x+y+z)) a b u v w at h'
    have lo := (limits ha h).1
    obtain ⟨i,j,rfl,rfl,_⟩ := halve ha hb hc hp h
    obtain ⟨r,s,rfl,rfl,_⟩ := halve ha hb hc hp h'
    have eq : i=r ∧ j=s := by simpa using he
    obtain ⟨rfl,rfl⟩ := eq
    have he₁ := h.2.2.2.2.2
    have he₂ := h'.2.2.2.2.2
    have ez : z = w := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lo)
      rw [Nat.sub_mul,Nat.sub_mul,he₁,he₂,Nat.mul_add a (_+_) z,Nat.mul_add a (_+_) w]
      omega
    rw [ez]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma samples :
  let choices := (fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2)
  5 ≤ (choices 7 1).card ∧ 13 ≤ (choices 15 1).card := by decide +kernel

/-- Sharp enough absolute bounds at small slopes, independent of any
extra constraints on the denominator or the outer layer. -/
def H1 : Prop :=
  let choices := (fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2)
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → (a%2=0 ∨ b%2=0) →
  3 ≤ (choices a b).card →
  7 ≤ a/b ∧ (a/b < 15 → (choices a b).card ≤ 5) ∧ (a/b < 24 → (choices a b).card ≤ 13)

/-- A high incidence estimate. All candidate pairs are taken from one
finite table and tested against divisors of a slope-independent product. -/
def H2 : Prop :=
  let choices := (fun a b : ℕ =>
      (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
          (a * (a + b * x * x)).divisors.filter fun d =>
            let e := a * (a + b * x * x) / d
            let y := (a + d) / (b * x)
            let z := (a + e) / (b * x)
            b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
              x % 2 = y % 2 ∧ x % 2 = z % 2)
  let pairs := (fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j))
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → (a%2=0 ∨ b%2=0) →
  24 ≤ a/b →
  (if b % 2 = 0 then 16 else 4) * b ≤ (a / b + 2) * (a / b + 6) →
  (let J := a/b/4+1
   let B := 4*b / a.gcd (4*b)
   let R := 18*J^2/B
   let L := min R (2*(J+R)^2/B)
   J ≤ 2*L^4 ∧ (b < 90*J ∨ b^4 ≤ 162*J^7) ∧
     4 ≤ ((pairs a b).filter fun p => J < p.1*p.2).card) →
  13 < (pairs a b).card →
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ a/b ∧ (pairs a b).card ≤ (choices m 1).card

theorem main : H1 → H2 → OMA.R_oeis_a331042_R1_H1_R1.H2 := by
  intro small high
  unfold OMA.R_oeis_a331042_R1_H1_R1.H2
  intro choices U a b ha hb hc hp hs hJ h3
  let pairs := (fun a b : ℕ =>
      ((Finset.Icc 1 (Nat.sqrt (3*a/(4*b)))) ×ˢ (Finset.Icc 1 (3*a/(4*b)))).filter fun p =>
          let i := p.1
          let j := p.2
          i ≤ j ∧ a < 4*b*(i*j) ∧ 4*b*(i*j)*j ≤ a*(i+2*j) ∧
            4*b*(i*j)-a ∣ 4*(i*j)*(i+j))
  change 3 ≤ choices a b at h3
  change ∃ m : ℕ, 1 ≤ m ∧ m ≤ a/b ∧ choices a b ≤ choices m 1
  obtain ⟨h7,h15,h24⟩ := small a b ha hb hc hp h3
  by_cases hl : a/b < 15
  · exact ⟨7,by decide,h7,(h15 hl).trans samples.1⟩
  by_cases hm : choices a b ≤ 13
  · exact ⟨15,by decide,by omega,hm.trans samples.2⟩
  have hu : 24 ≤ a/b := le_of_not_gt (fun lt => hm (h24 lt))
  have h0 : 0 < b := by omega
  have hc' := count_pairs ha h0 hc hp
  let J := a/b/4+1
  have h7' : 7 ≤ J := by unfold J; omega
  rcases hJ with h | ⟨hpow,hout⟩
  · exact absurd h (not_lt_of_ge h7')
  have hd := OMA.R_oeis_a331042_R1_H1_R1.power_saving
    (by omega : 0 < J) h0 hc hpow
  have hf : 4 ≤ ((pairs a b).filter fun p => J < p.1*p.2).card :=
    hout.trans (outer (J := J) ha h0 hc hp)
  obtain ⟨m,h1,h2,h3'⟩ := high a b ha hb hc hp hu hs ⟨hpow,hd,hf⟩ (lt_of_lt_of_le (lt_of_not_ge hm) hc')
  exact ⟨m,h1,h2,hc'.trans h3'⟩

end OMA.R_oeis_a331042_R1_H1_R1_H2_R1

