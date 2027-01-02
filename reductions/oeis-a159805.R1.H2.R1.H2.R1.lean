import OMAReductions.R_oeis_a159805_R1_H2_R1

/-!
# Counting the strip by products, with one correction for repetitions

-- Credit: @djinyus
-- Source: https://oeis.org/A159805
-- Credit: @MonMothma1ABY for the strip reduction

For each product x write a = minFac x, y = x/a. Every nontrivial
divisor of x exceeds sqrt n, so four factors are impossible.

If y is prime, only a can index a row. If y is composite, write
y = bc with b its least prime factor. Only c or b can index a row,
and b is charged separately only when b³ ≥ n². Thus the main count
can forget both the row cut and any distinguished factor. The
correction counts a subset of the products with three prime factors.
Both one-dimensional bounds below are conjectural.
-/

namespace OMA.R_oeis_a159805_R1_H2_R1_H2_R1
open Finset

lemma triple {n x : ℕ} (hi : x < n^2) (rough : n.sqrt < x.minFac)
    (pos : 1 < x) (bad : ¬x.Prime) (comp : ¬(x/x.minFac).Prime) :
    let a := x.minFac
    let y := x/a
    let b := y.minFac
    a^3 < n^2 ∧ b.Prime ∧ (y/b).Prime := by
  intro a y b
  have ap : a.Prime := Nat.minFac_prime (by omega)
  have ay : a*y = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have ya : a ≤ y := Nat.minFac_le_div (by omega) bad
  have yp : 0 < y := ap.pos.trans_le ya
  have bp : b.Prime := Nat.minFac_prime (by have := ap.two_le; omega)
  let c := y/b
  have bc : b*c = y := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have cb : b ≤ c := Nat.minFac_le_div yp comp
  have ab : a ≤ b := Nat.minFac_le_of_dvd bp.two_le
    (dvd_trans (Nat.minFac_dvd y) (dvd_of_mul_left_eq _ ay))
  have abc : a*b*c = x := by rw [mul_assoc,bc,ay]
  have cube : a^3 ≤ x := by
    calc
      a^3 = a*a*a := by ring
      _ ≤ a*b*c := by exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ab) (ab.trans cb)
      _ = x := abc
  refine ⟨cube.trans_lt hi,bp,?_⟩
  change c.Prime
  by_contra hc
  have cp := bp.pos.trans_le cb
  have dc : c ∣ x := dvd_of_mul_left_eq _ abc
  have ad : a ≤ c.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by have := bp.two_le; omega : c ≠ 1)).two_le
    (dvd_trans (Nat.minFac_dvd c) dc)
  have ac : a^2 ≤ c := (Nat.pow_le_pow_left ad 2).trans (Nat.minFac_sq_le_self cp hc)
  have sq : n < a*a := lt_of_not_ge (fun h => rough.not_ge (Nat.le_sqrt.mpr h))
  have absurd : n^2 ≤ x := by
    calc
      n^2 ≤ (a*a)^2 := Nat.pow_le_pow_left sq.le 2
      _ = a*a*a^2 := by ring
      _ ≤ a*b*c := by gcongr
      _ = x := abc
  exact hi.not_ge absurd

theorem row_choice {n x p : ℕ} (hn : 2 ≤ n) (lo : n*(n-1) < x) (hi : x < n^2)
    (rough : n.sqrt < x.minFac) (hp : 2 ≤ p) (pn : p < n) (dv : p ∣ x)
    (cube : n^2 ≤ p^3) :
    let a := x.minFac
    let y := x/a
    let b := y.minFac
    ¬x.Prime ∧
      ((p = (if y.Prime then a else y/b) ∧ (n^2 ≤ a^3 ∨ ¬y.Prime)) ∨
       (p = b ∧ ¬y.Prime ∧ n^2 ≤ b^3)) := by
  intro a y b
  have nx := Nat.le_mul_of_pos_right n (by omega : 0 < n-1)
  have xp : 1 < x := by omega
  have bad : ¬x.Prime := by
    intro pr
    rcases pr.eq_one_or_self_of_dvd p dv with h|h <;> omega
  have ap : a.Prime := Nat.minFac_prime (by omega)
  have ay : a*y = x := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have le : a ≤ p := Nat.minFac_le_of_dvd hp dv
  have pr : p.Prime := by
    by_contra e
    have d : a ≤ p.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : p ≠ 1)).two_le (dvd_trans (Nat.minFac_dvd _) dv)
    have h := (Nat.pow_le_pow_left d 2).trans (Nat.minFac_sq_le_self (by omega) e)
    rw [sq] at h
    exact rough.not_ge (Nat.le_sqrt.mpr (h.trans pn.le))
  have big : n < y := by
    by_contra! h
    have h' := Nat.mul_le_mul (by omega : a ≤ n-1) h
    rw [ay,mul_comm (n-1)] at h'
    omega
  have cases' : p = a ∨ p ∣ y := by
    rw [← ay] at dv
    rcases pr.dvd_mul.mp dv with d|d
    · exact Or.inl ((ap.eq_one_or_self_of_dvd p d).resolve_left (by omega))
    exact Or.inr d
  refine ⟨bad,?_⟩
  by_cases e : y.Prime
  · rw [if_pos e]
    have pa := cases'.resolve_right (fun d => by
      rcases e.eq_one_or_self_of_dvd p d with h|h <;> omega)
    exact Or.inl ⟨pa,Or.inl (pa ▸ cube)⟩
  rw [if_neg e]
  obtain ⟨small,bp,cp⟩ := triple hi rough xp bad e
  change a^3 < n^2 at small
  have py : p ∣ y := cases'.resolve_left (fun h => by rw [h] at cube; omega)
  have bc : b*(y/b) = y := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  rw [← bc] at py
  rcases pr.dvd_mul.mp py with d|d
  · have pb : p = b := (bp.eq_one_or_self_of_dvd p d).resolve_left (by omega)
    exact Or.inr ⟨pb,e,pb ▸ cube⟩
  · have pc : p = y/b := (cp.eq_one_or_self_of_dvd p d).resolve_left (by omega)
    exact Or.inl ⟨pc,Or.inr e⟩

def H1 : Prop :=
  ∀ m : ℕ, 200 < m →
    let n := 2*m
    let A := (Ioo (n*(n-1)) (n^2)).filter fun x =>
      n.sqrt < x.minFac ∧ ¬x.Prime ∧ (n^2 ≤ x.minFac^3 ∨ ¬(x/x.minFac).Prime)
    10 * Nat.log 2 n * A.card ≤ 7*n

def H2 : Prop :=
  ∀ m : ℕ, 200 < m →
    let n := 2*m
    let B := (Ioo (n*(n-1)) (n^2)).filter fun x =>
      n.sqrt < x.minFac ∧ ¬x.Prime ∧ ¬(x/x.minFac).Prime ∧
        n^2 ≤ (x/x.minFac).minFac^3
    10 * Nat.log 2 n * B.card ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a159805_R1_H2_R1.H2 := by
  intro first repeats m hm
  let n := 2*m
  have hn : 402 ≤ n := by dsimp [n]; omega
  let P := (Icc 2 (n-n/128)).filter fun p => n^2 ≤ p^3
  let Q := fun p : ℕ => (Ioc (n*(n-1)/p) ((n^2-1)/p)).filter fun q =>
    (p*q).Coprime n.sqrt.factorial
  let A := (Ioo (n*(n-1)) (n^2)).filter fun x =>
    n.sqrt < x.minFac ∧ ¬x.Prime ∧ (n^2 ≤ x.minFac^3 ∨ ¬(x/x.minFac).Prime)
  let B := (Ioo (n*(n-1)) (n^2)).filter fun x =>
    n.sqrt < x.minFac ∧ ¬x.Prime ∧ ¬(x/x.minFac).Prime ∧
      n^2 ≤ (x/x.minFac).minFac^3
  let y := fun x : ℕ => x/x.minFac
  let f := fun x : ℕ => if (y x).Prime then x.minFac else y x/(y x).minFac
  let g := fun x : ℕ => (y x).minFac
  let row := fun a x : ℕ => (⟨a,x/a⟩ : Σ _ : ℕ, ℕ)
  let F := fun x => row (f x) x
  let G := fun x => row (g x) x
  have cover : P.sigma Q ⊆ A.image F ∪ B.image G := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_sigma.mp h
    change p ∈ P at hp
    change q ∈ Q p at hq
    obtain ⟨ip,cube⟩ := mem_filter.mp hp
    obtain ⟨lb,ub⟩ := mem_Icc.mp ip
    obtain ⟨iq,rough⟩ := mem_filter.mp hq
    obtain ⟨l,r⟩ := mem_Ioc.mp iq
    have pp : 0 < p := by omega
    have lo := (Nat.div_lt_iff_lt_mul pp).mp l
    have hi := (Nat.le_div_iff_mul_le pp).mp r
    rw [mul_comm q p] at lo hi
    have top : p*q < n^2 := by
      have : 0 < n^2 := by positivity
      omega
    have nx := Nat.le_mul_of_pos_right n (by omega : 0 < n-1)
    have big := (Nat.coprime_factorial_iff (by omega : p*q ≠ 1)).mp rough
    have choice := row_choice (by omega : 2 ≤ n) lo top big lb
      (by omega : p < n) (dvd_mul_right p q) cube
    have recover (a : ℕ) (e : p = a) : row a (p*q) = ⟨p,q⟩ := by
      rw [← e]
      simp only [row,Nat.mul_div_cancel_left q pp]
    obtain ⟨bad,left|right⟩ := choice
    · exact mem_union_left _ (mem_image.mpr ⟨p*q,
        mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,top⟩,big,bad,left.2⟩,recover _ left.1⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p*q,
        mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,top⟩,big,bad,right.2⟩,recover _ right.1⟩)
  have count : (P.sigma Q).card ≤ A.card + B.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have a : 10 * Nat.log 2 n * A.card ≤ 7*n := first m hm
  have b : 10 * Nat.log 2 n * B.card ≤ n := repeats m hm
  change 5 * Nat.log 2 n * (∑ p ∈ P, (Q p).card) ≤ 4*n
  rw [← card_sigma]
  linarith only [a,b,Nat.mul_le_mul_left (10 * Nat.log 2 n) count]

end OMA.R_oeis_a159805_R1_H2_R1_H2_R1
