import OMAReductions.R_oeis_a234308_R1_H4_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A234308 part (iv), odd input step of #261611.
-- A determinant-one parametrization and explicit infinite families.

namespace OMA.R_oeis_a234308_R1_H4_R1_H2_R1

open ArithmeticFunction

/-- Classification of the square condition, including its zero boundary. -/
def H1 : Prop := ∀ A B : ℕ, (∃ x : ℕ, A*B+1 = x^2) ↔
    ∃ r a b c d : ℕ, r ≤ 1 ∧ (a*d+1 = b*c ∨ b*c+1 = a*d) ∧
      A = a*(r*a+2*b) ∧ B = c*(r*c+2*d)

/-- Outside three explicit families, cover odd inputs by adding a divisor-sum preimage to a totient
preimage of two values of the same form on neighboring fractions. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n →
    (¬ ∃ p : ℕ, p.Prime ∧ 2 < p ∧
      (n = 3*p ∨ n = 3 + 2*p^2 ∨ ((p+4).Prime ∧ n = 3*p + 8))) →
    ∃ k l r a b c d : ℕ, 0 < k ∧ 0 < l ∧ k+l = n ∧
      r ≤ 1 ∧ (a*d+1 = b*c ∨ b*c+1 = a*d) ∧
      sigma 1 k = a*(r*a+2*b) ∧ l.totient = c*(r*c+2*d)

/-- For A ≤ B the smaller neighbor C is determined by A, B and x.
The third component decreases by exactly A. -/
lemma descend {A B x : ℕ} (pos : 0 < A) (le : A ≤ B) (eq : A*B+1 = x^2) :
    ∃ C y : ℕ, C < B ∧ A*C+1 = y^2 ∧ x = A+y ∧ B = A+C+2*y := by
  have ax : A < x := by nlinarith
  have gap : A+2 ≤ B := by
    by_contra! small
    nlinarith [Nat.mul_le_mul_left A (show B ≤ A+1 by omega)]
  have sum : 2*x ≤ A+B := by
    by_contra! bad
    nlinarith [Nat.mul_le_mul gap gap, sq_nonneg (B-(A+2)),
      Nat.mul_le_mul (show A+B+1 ≤ 2*x by omega) (show A+B+1 ≤ 2*x by omega)]
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le ax.le
  obtain ⟨C,hC⟩ := Nat.exists_eq_add_of_le (show A+2*y ≤ B by omega)
  refine ⟨C,y,by omega,?_,hy,by omega⟩
  rw [hy,hC] at eq
  nlinarith

lemma ordered {A B x : ℕ} (le : A ≤ B) (eq : A*B+1 = x^2)
    (ih : ∀ C y : ℕ, C < B → A*C+1 = y^2 →
      ∃ r a b c d : ℕ, r ≤ 1 ∧ (a*d+1 = b*c ∨ b*c+1 = a*d) ∧
        A = a*(r*a+2*b) ∧ C = c*(r*c+2*d) ∧ y = r*a*c+a*d+b*c) :
    ∃ r a b c d : ℕ, r ≤ 1 ∧ (a*d+1 = b*c ∨ b*c+1 = a*d) ∧
      A = a*(r*a+2*b) ∧ B = c*(r*c+2*d) ∧ x = r*a*c+a*d+b*c := by
  by_cases z : A = 0
  · subst A
    have xx : x = 1 := by nlinarith
    refine ⟨B%2,0,1,1,B/2,by omega,Or.inl (by simp),by simp,?_,by simp [xx]⟩
    simp only [one_mul,mul_one]
    omega
  obtain ⟨C,y,hC,e,hx,hB⟩ := descend (by omega : 0 < A) le eq
  obtain ⟨r,a,b,c,d,hr,det,ea,ec,ey⟩ := ih C y hC e
  refine ⟨r,a,b,a+c,b+d,hr,?_,ea,?_,?_⟩
  · rw [mul_add,mul_add b,mul_comm b a]
    omega
  · rw [hB,ea,ec,ey]
    ring
  rw [hx,ea,ey]
  ring

theorem parametrize (A B x : ℕ) (eq : A*B+1 = x^2) :
    ∃ r a b c d : ℕ, r ≤ 1 ∧ (a*d+1 = b*c ∨ b*c+1 = a*d) ∧
      A = a*(r*a+2*b) ∧ B = c*(r*c+2*d) ∧ x = r*a*c+a*d+b*c := by
  induction h : A+B using Nat.strong_induction_on generalizing A B x with
  | h n ih =>
    rcases le_total A B with le|le
    · apply ordered le eq
      exact fun C y lt e => ih (A+C) (by omega) A C y e rfl
    rw [mul_comm] at eq
    obtain ⟨r,a,b,c,d,hr,det,ea,eb,ex⟩ := ordered le eq
      (fun C y lt e => ih (B+C) (by omega) B C y e rfl)
    refine ⟨r,c,d,a,b,hr,?_,eb,ea,?_⟩
    · rw [mul_comm c b,mul_comm d a]
      exact det.symm
    rw [ex]
    ring

lemma identity (r a b c d : ℕ) (h : a*d+1 = b*c ∨ b*c+1 = a*d) :
    a*(r*a+2*b)*(c*(r*c+2*d))+1 = (r*a*c+a*d+b*c)^2 := by
  have extra : (a*d)^2+(b*c)^2 = 2*(a*d)*(b*c)+1 := by
    rcases h with e|e
    · rw [← e]; ring
    rw [← e]; ring
  nlinarith only [extra]

theorem classification : H1 := by
  intro A B
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨r,a,b,c,d,hr,h,ea,eb,_⟩ := parametrize A B x e
    exact ⟨r,a,b,c,d,hr,h,ea,eb⟩
  rintro ⟨r,a,b,c,d,_,h,rfl,rfl⟩
  exact ⟨_,identity r a b c d h⟩

/-- On the ray k : l = 1 : 2 with k an odd prime power,
a square occurs exactly at exponent one. -/
lemma rayFormula {p : ℕ} (hp : p.Prime) (gt : 2 < p) (j : ℕ) :
    sigma 1 (p^(j+1)) * (2*p^(j+1)).totient + p^j = (p^(j+1))^2 := by
  have odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  rw [Nat.totient_two_mul_of_odd (show Odd (p^(j+1)) from odd.pow),
    Nat.totient_prime_pow_succ hp,sigma_one_apply_prime_pow hp]
  have g := geom_sum_mul_add (p-1) (j+1+1)
  rw [Nat.sub_add_cancel (by omega)] at g
  calc
    _ = ((∑ i ∈ Finset.range (j+1+1), p^i) * (p-1) + 1) * p^j := by ring
    _ = _ := by rw [g]; ring

theorem primePowerRay {p : ℕ} (hp : p.Prime) (gt : 2 < p) (j : ℕ) :
    (∃ x : ℕ, sigma 1 (p^(j+1)) * (2*p^(j+1)).totient + 1 = x^2) ↔ j = 0 := by
  have e := rayFormula hp gt j
  constructor
  · rintro ⟨x,ex⟩
    by_contra ne
    have gap : 1 < p^j := one_lt_pow₀ (by omega) ne
    have sm : p^j ≤ p^(j+1) := Nat.pow_le_pow_right hp.pos (by omega)
    have small : x < p^(j+1) :=
      lt_of_not_ge (fun h => by have := Nat.pow_le_pow_left h 2; omega)
    have f := Nat.pow_le_pow_left (show x ≤ p^(j+1)-1 by omega) 2
    have u := Nat.sub_add_cancel (show 1 ≤ p^(j+1) by omega)
    generalize p^(j+1) = t at *
    nlinarith [congrArg (fun z : ℕ => z^2) u]
  rintro rfl
  exact ⟨p,by simpa using e⟩

theorem families {n p : ℕ} (hp : p.Prime) (gt : 2 < p)
    (shape : n = 3*p ∨ n = 3 + 2*p^2 ∨ ((p+4).Prime ∧ n = 3*p + 8)) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * (n-k).totient + 1 = x^2 := by
  have odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  rcases shape with rfl|rfl|⟨hq,rfl⟩
  · refine ⟨p,p,hp.pos,by omega,?_⟩
    rw [show 3*p-p = 2*p by omega]
    simpa using rayFormula hp gt 0
  · refine ⟨3,2*p-1,by decide,by nlinarith,?_⟩
    have three : sigma 1 3 = 4 := by
      simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) Nat.prime_three
    rw [Nat.add_sub_cancel_left,three,
      Nat.totient_two_mul_of_odd (show Odd (p^2) from odd.pow),
      Nat.totient_prime_pow_succ hp 1,pow_one]
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
    rw [ha,show 2*(1+a)-1 = 1+2*a by omega,Nat.add_sub_cancel_left]
    ring
  refine ⟨p,p+2,hp.pos,by omega,?_⟩
  have oq : Odd (p+4) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
  have sp : sigma 1 p = 1+p := by
    simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) hp
  rw [show 3*p+8-p = 2*(p+4) by omega,Nat.totient_two_mul_of_odd oq,
    Nat.totient_prime hq,sp,show p+4-1 = p+3 by omega]
  ring

/-- Already the two one-prime families supply this lower bound for
the number of distinct odd inputs solved up to X. The overlap at
3 + 2·3² = 3·7 is removed from the second family. -/
theorem countHits (X : ℕ) (S : Finset ℕ)
    (inc : ∀ n : ℕ, 7 ≤ n → n ≤ X → Odd n →
      (∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * (n-k).totient + 1 = x^2) → n ∈ S) :
    Nat.primeCounting (X/3) + Nat.primeCounting (Nat.sqrt ((X-3)/2)) ≤ S.card + 3 := by
  let P := Nat.primesLE (X/3)
  let Q := Nat.primesLE (Nat.sqrt ((X-3)/2))
  let U := (P.erase 2).image (fun p => 3*p)
  let V := ((Q.erase 2).erase 3).image (fun p => 3+2*p^2)
  have su : U ⊆ S := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ne,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    have := pr.two_le
    have h := pr.eq_two_or_odd
    exact inc _ (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
      (families pr (by omega) (Or.inl rfl))
  have sv : V ⊆ S := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨_,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨ne,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    have sq := Nat.le_sqrt.mp le
    rw [← pow_two] at sq
    have lo := pr.two_le
    have := Nat.pow_le_pow_left lo 2
    exact inc _ (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
      (families pr (by omega) (Or.inr (Or.inl rfl)))
  have disj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro n hu hv
    obtain ⟨p,_,ep⟩ := Finset.mem_image.mp hu
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hv
    obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hq
    have prime := (Nat.mem_primesLE.mp (Finset.mem_erase.mp hq).2).2
    have dvd : 3 ∣ q^2 := by
      have d : 3 ∣ 2*q^2 := ⟨p-1,by omega⟩
      exact (Nat.prime_three.dvd_mul.mp d).resolve_left (by decide)
    exact ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      (Nat.prime_three.dvd_of_dvd_pow dvd)).symm
  have high := Finset.card_le_card (Finset.union_subset su sv)
  rw [Finset.card_union_of_disjoint disj] at high
  have uc : U.card = (P.erase 2).card := Finset.card_image_of_injective _
    (by intro a b e; dsimp at e; omega)
  have vc : V.card = ((Q.erase 2).erase 3).card := Finset.card_image_of_injective _
    (by
      intro a b e
      dsimp at e
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by dsimp; omega))
  rw [uc,vc] at high
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  change P.card + Q.card ≤ _
  have remove (s : Finset ℕ) (i : ℕ) : s.card ≤ (s.erase i).card + 1 := by
    by_cases mem : i ∈ s
    · rw [Finset.card_erase_add_one mem]
    rw [Finset.erase_eq_of_notMem mem]
    omega
  have := remove P 2
  have := remove Q 2
  have := remove (Q.erase 2) 3
  omega

/-- For fixed orientation the gcds recover both first coordinates.
The content is two for the even form and one for the odd form. -/
lemma content {r a b c d : ℕ} (hr : r ≤ 1) (det : b*c+1 = a*d) :
    (r*a+2*b).gcd (r*c+2*d) = 2-r := by
  let g := (r*a+2*b).gcd (r*c+2*d)
  have u : g ∣ r*a+2*b := Nat.gcd_dvd_left _ _
  have v : g ∣ r*c+2*d := Nat.gcd_dvd_right _ _
  have left : g ∣ (r*a+2*b)*c := dvd_mul_of_dvd_left u _
  have right : g ∣ (r*c+2*d)*a := dvd_mul_of_dvd_left v _
  have eq : (r*c+2*d)*a = (r*a+2*b)*c+2 := by
    linear_combination 2*det.symm
  rw [eq] at right
  have dvd := (Nat.dvd_add_right left).mp right
  have cases := (Nat.dvd_prime Nat.prime_two).mp dvd
  change g = 2-r
  by_cases zr : r = 0
  · subst r
    have two : 2 ∣ g := by
      unfold g
      exact Nat.dvd_gcd (by simp) (by simp)
    omega
  · by_cases one : g = 1
    · omega
    have two : g = 2 := by omega
    rw [two,show r = 1 by omega,one_mul] at u v
    have da : 2 ∣ a := by omega
    have dc : 2 ∣ c := by omega
    have d1 := dvd_mul_of_dvd_left da d
    have d2 := dvd_mul_of_dvd_right dc b
    omega

theorem recover {r a b c d A B x : ℕ} (hr : r ≤ 1) (det : b*c+1 = a*d)
    (ha : A = a*(r*a+2*b)) (hb : B = c*(r*c+2*d)) (e : A*B+1 = x^2) :
    A.gcd (x+1) = a*(2-r) ∧ B.gcd (x-1) = c*(2-r) := by
  have sq := identity r a b c d (Or.inr det)
  rw [ha,hb] at e
  have ex : x = r*a*c+a*d+b*c :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) (e.symm.trans sq)
  have ep : x+1 = a*(r*c+2*d) := by rw [ex]; nlinarith
  have em : x-1 = c*(r*a+2*b) := by
    have : x = c*(r*a+2*b)+1 := by rw [ex]; nlinarith
    omega
  rw [ha,hb,em,ep,Nat.gcd_mul_left,Nat.gcd_mul_left,
    Nat.gcd_comm (r*c+2*d),content hr det]
  exact ⟨rfl,rfl⟩

/-- Two representations with positive form values and positive
orientation coincide, including their parity parameter. -/
theorem uniqueness {A B r a b c d s i j k l : ℕ} (pA : 0 < A) (pB : 0 < B)
    (hr : r ≤ 1) (det : b*c+1 = a*d)
    (ha : A = a*(r*a+2*b)) (hb : B = c*(r*c+2*d))
    (hs : s ≤ 1) (det' : j*k+1 = i*l)
    (hi : A = i*(s*i+2*j)) (hk : B = k*(s*k+2*l)) :
    r = s ∧ a = i ∧ b = j ∧ c = k ∧ d = l := by
  have parity {t u v w z : ℕ} (ht : t ≤ 1) (h : v*w+1 = u*z)
      (hu : A = u*(t*u+2*v)) (hw : B = w*(t*w+2*z)) :
      t = 0 ↔ 2 ∣ A ∧ 2 ∣ B := by
    constructor
    · rintro rfl
      simp only [hu,hw,zero_mul,zero_add]
      exact ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,
        dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
    rintro ⟨da,db⟩
    by_contra ne
    rw [hu,show t = 1 by omega,one_mul] at da
    rw [hw,show t = 1 by omega,one_mul] at db
    have du := Nat.prime_two.dvd_mul.mp da
    have dw := Nat.prime_two.dvd_mul.mp db
    have := dvd_mul_of_dvd_left (show 2 ∣ u by omega) z
    have := dvd_mul_of_dvd_right (show 2 ∣ w by omega) v
    omega
  have iff0 := (parity hr det ha hb).trans (parity hs det' hi hk).symm
  have eqrs : r = s := by omega
  subst s
  have ex : A*B+1 = (r*a*c+a*d+b*c)^2 := by
    rw [ha,hb]
    exact identity _ _ _ _ _ (Or.inr det)
  obtain ⟨u,v⟩ := recover hr det ha hb ex
  obtain ⟨w,z⟩ := recover hs det' hi hk ex
  have ai := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2-r) (u.symm.trans w)
  have ck := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2-r) (v.symm.trans z)
  subst i k
  have pa : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ha; omega)
  have pc : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hb; omega)
  have := Nat.eq_of_mul_eq_mul_left pa (ha.symm.trans hi)
  have := Nat.eq_of_mul_eq_mul_left pc (hb.symm.trans hk)
  exact ⟨rfl,rfl,by omega,rfl,by omega⟩

theorem necessary (h : OMA.R_oeis_a234308_R1_H4_R1.H2) : H2 := by
  intro n hn odd _
  obtain ⟨m,rfl⟩ := odd
  have u := h m (by omega)
  change ∃ k x : ℕ, 0 < k ∧ k < 2*m+1 ∧ sigma 1 k * (2*m+1-k).totient + 1 = x^2 at u
  obtain ⟨k,x,hk,lt,e⟩ := u
  obtain ⟨r,a,b,c,d,hv⟩ := (classification _ _).mp ⟨x,e⟩
  exact ⟨k,2*m+1-k,r,a,b,c,d,hk,by omega,by omega,hv⟩

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H4_R1.H2 := by
  intro h1 h2 m hm
  let n := 2*m+1
  change ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * (n-k).totient + 1 = x^2
  by_cases u : ∃ p : ℕ, p.Prime ∧ 2 < p ∧
      (n = 3*p ∨ n = 3 + 2*p^2 ∨ ((p+4).Prime ∧ n = 3*p + 8))
  · obtain ⟨p,hp,gt,shape⟩ := u
    exact families hp gt shape
  obtain ⟨k,l,r,a,b,c,d,hk,hl,e,rep⟩ := h2 n (by unfold n; omega) ⟨m,rfl⟩ u
  obtain ⟨x,eq⟩ := (h1 (sigma 1 k) l.totient).mpr ⟨r,a,b,c,d,rep⟩
  exact ⟨k,x,hk,by omega,by rwa [show n-k = l by omega]⟩

theorem equivalent : OMA.R_oeis_a234308_R1_H4_R1.H2 ↔ H2 :=
  ⟨necessary,main classification⟩

end OMA.R_oeis_a234308_R1_H4_R1_H2_R1

