import OMAReductions.R_OeisA280831_conjecture_R1_H2_R2

/-
Source: https://oeis.org/A280831
Credit: @djinyus. Uses @nixhound's complete_parametrization and positivity
lemma in the reduction of @JamesSlash's step.

A bounded product search for Sun's 1680 condition. Set g = gcd(x²,y).
After removing g, the half-difference and half-sum of the square root
and x² differ by a number coprime to y/g. Therefore the prime powers
in (y/g)³ can be allocated as whole cubes u³ and v³. The two cofactors
a,b satisfy ab = 420gz, giving the hyperbolic bound abuv ≤ 210n.

Conversely, from a,b,u,v and a divisor g of ab/420, both z and y are
determined. The difference g(bv³-au³) and the remaining summand need
only be checked for squareness. The quartic test disappears entirely.
-/

namespace OMA.R_OeisA280831_conjecture_R1_H2_R2_H1_R1

open OeisA280831 OMA.R_OeisA280831_conjecture_R1_H2_R2

private theorem whole_cubes {A B t Y : ℕ} (ht : B = A+t)
    (hc : Y.Coprime t) (hd : Y^3 ∣ A*B) :
    ∃ u v a b : ℕ, u*v = Y ∧ u.Coprime v ∧ A = a*u^3 ∧ B = b*v^3 := by
  obtain ⟨u,v,hu,hv,hy⟩ := Nat.dvd_mul.mp ((dvd_pow_self Y (by decide : 3 ≠ 0)).trans hd)
  have du : u ∣ Y := ⟨v,hy.symm⟩
  have dv : v ∣ Y := ⟨u,by rw [mul_comm,hy]⟩
  have cub (d : ℕ) (h : d ∣ Y) : d^3 ∣ A*B := (pow_dvd_pow_of_dvd h 3).trans hd
  have cop (d : ℕ) (h : d ∣ Y) (ha : d ∣ A) (hb : d ∣ B) : d = 1 := by
    have dt : d ∣ t := (Nat.dvd_add_iff_right ha).mpr (ht ▸ hb : d ∣ A+t)
    exact Nat.dvd_one.mp ((Nat.dvd_gcd h dt).trans (dvd_of_eq hc.gcd_eq_one))
  have cu : u.Coprime B := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    exact cop _ ((Nat.gcd_dvd_left u B).trans du)
      ((Nat.gcd_dvd_left u B).trans hu) (Nat.gcd_dvd_right u B)
  have cv : v.Coprime A := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    exact cop _ ((Nat.gcd_dvd_left v A).trans dv)
      (Nat.gcd_dvd_right v A) ((Nat.gcd_dvd_left v A).trans hv)
  obtain ⟨a,ha⟩ := (cu.pow_left 3).dvd_of_dvd_mul_right (cub u du)
  obtain ⟨b,hb⟩ := (cv.pow_left 3).dvd_of_dvd_mul_left (cub v dv)
  exact ⟨u,v,a,b,hy,cu.of_dvd_right hv,ha.trans (mul_comm _ _),hb.trans (mul_comm _ _)⟩

private theorem halves {t Y g z R : ℕ} (he : R^2 = t^2 + 1680*g*Y^3*z) :
    ∃ A B : ℕ, B = A+t ∧ A*B = Y^3*(420*g*z) := by
  have ht : t ≤ R := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  have heven : R%2 = t%2 := by
    have h : R^2%2 = t^2%2 := by rw [he, show 1680*g*Y^3*z = 1680*(g*Y^3*z) by ring]; omega
    rw [Nat.pow_mod, Nat.pow_mod t] at h
    have u : ∀ i j : Fin 2, i.val^2%2 = j.val^2%2 → i.val = j.val := by decide
    exact u ⟨_,Nat.mod_lt R (by decide : 0 < 2)⟩ ⟨_,Nat.mod_lt t (by decide : 0 < 2)⟩ h
  let A := (R-t)/2
  have hr : R = 2*A+t := by unfold A; omega
  refine ⟨A,A+t,rfl,?_⟩
  rw [hr] at he
  nlinarith only [he]

theorem decompose {x y z w n r : ℕ} (hy : 0 < y)
    (hs : n = x^2+y^2+z^2+w^2) (hr : x^4+1680*y^3*z = r*r) :
    ∃ a b u v g : ℕ, 0 < g ∧ u.Coprime v ∧ y = g*(u*v) ∧
      a*b = 420*g*z ∧ g*(b*v^3) = g*(a*u^3)+x^2 ∧ a*b*u*v ≤ 210*n := by
  let g := y.gcd (x^2)
  let Y := y/g
  let t := x^2/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hy
  have ey : g*Y = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ex : g*t = x^2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hy' : 0 < Y := Nat.pos_of_mul_pos_left (by rw [ey]; exact hy : 0 < g*Y)
  have h : Y.Coprime t := Nat.coprime_div_gcd_div_gcd hg
  have e : r^2 = g^2*(t^2+1680*g*Y^3*z) := by
    rw [sq r, ← hr, show x^4=(x^2)^2 by ring, ← ex, ← ey]
    ring
  obtain ⟨R,hR⟩ : g ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,e⟩
  rw [hR,mul_pow] at e
  obtain ⟨A,B,hB,hAB⟩ := halves (Nat.mul_left_cancel (pow_pos hg 2) e)
  obtain ⟨u,v,a,b,huv,hcop,ha,hb⟩ := whole_cubes hB h ⟨_,hAB⟩
  have ab : a*b = 420*g*z := by
    apply Nat.mul_left_cancel (pow_pos hy' 3)
    rw [← hAB, ha, hb, ← huv]
    ring
  refine ⟨a,b,u,v,g,hg,hcop,by rw [huv,ey],ab,?_,?_⟩
  · rw [← hb, ← ha, hB, mul_add, ex]
  · rw [ab, mul_assoc (420*g*z), huv, show 420*g*z*Y=420*(g*Y)*z by ring, ey]
    have yz : 2*y*z ≤ y^2+z^2 := by
      exact_mod_cast (show 2*(y:ℤ)*z ≤ (y:ℤ)^2+(z:ℤ)^2 by nlinarith [sq_nonneg ((y:ℤ)-z)])
    nlinarith only [hs, yz, Nat.zero_le (x^2), Nat.zero_le (w^2)]

theorem recover {n a b u v g x y z w : ℕ}
    (hy : y = g*(u*v)) (hab : a*b = 420*g*z)
    (hx : g*(b*v^3) = g*(a*u^3)+x^2)
    (hn : n = x^2+y^2+z^2+w^2) : A n := by
  refine ⟨x,y,z,w,hn,g*(b*v^3)+g*(a*u^3),?_⟩
  have h : g*(b*v^3)*(g*(a*u^3)) = 420*y^3*z := by
    rw [hy, show g*(b*v^3)*(g*(a*u^3)) = a*b*g^2*(u*v)^3 by ring, hab]
    ring
  rw [hx] at h ⊢
  nlinarith only [h]

/-- A finite certificate can cover the entire progression here, including
the composite inputs and the twelve catalogue forms. -/
def H1 : Prop :=
  ∀ i : ℕ, i < 1250 → A (8*i+7)

/-- Only a bounded product search, a divisor choice and two square tests
remain at a residual prime. The factorization is lossless by decompose. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n.Prime → n%8 = 7 →
    (∀ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ),
      ∀ s w : ℕ, n ≠ w^2+D*s^2) →
    ∃ a b u v g : ℕ, 0 < a*b*u*v ∧ a*b*u*v ≤ 210*n ∧ u.Coprime v ∧
      0 < g ∧ 420*g ∣ a*b ∧ a*u^3 < b*v^3 ∧
      let X := g*(b*v^3-a*u^3)
      let Y := g*(u*v)
      let Z := a*b/(420*g)
      X+Y^2+Z^2 ≤ n ∧ IsSquare X ∧ IsSquare (n-(X+Y^2+Z^2))

theorem main : H1 → H2 → OMA.R_OeisA280831_conjecture_R1_H2_R2.H1 := by
  intro small large n hp hn hc
  apply complete_parametrization hn
  by_cases h : n < 10000
  · have eq : n = 8*(n/8)+7 := by omega
    exact eq.symm ▸ small (n/8) (by omega)
  obtain ⟨a,b,u,v,g,_,_,_,_,hd,lt,hw⟩ := large n (by omega) hp hn hc
  dsimp only at hw
  obtain ⟨le,⟨x,hx⟩,⟨w,hw⟩⟩ := hw
  rw [← sq x, Nat.mul_sub] at hx
  rw [← sq w] at hw
  have he : a*b = 420*g*(a*b/(420*g)) := (Nat.mul_div_cancel' hd).symm
  have hx' : g*(b*v^3) = g*(a*u^3)+x^2 := by
    have := Nat.mul_le_mul_left g lt.le
    omega
  apply recover (y := g*(u*v)) (w := w) rfl he hx'
  rw [Nat.mul_sub] at hw le
  omega

end OMA.R_OeisA280831_conjecture_R1_H2_R2_H1_R1
