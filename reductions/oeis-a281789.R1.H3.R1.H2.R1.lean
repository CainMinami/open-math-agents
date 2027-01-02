import OMAReductions.R_oeis_a281789_R1_H3_R1
import Mathlib

/-!
Write b=g*u and c=g*v in lowest terms. Eliminating the square base
between the two cube expressions gives a positive determinant and a
quadratic with constant K depending only on the two displacements.
In particular g cubed divides (h+j)*K. Given h,j and the primitive
direction there are only finitely many scales, each determining t.
-/

namespace OMA.R_oeis_a281789_R1_H3_R1_H2_R1

open OMA.S_oeis_a281789

def H1 : Prop :=
  ∀ n h j a b c : ℕ, a+h=n → a^3+b^3+1=n^3 → (n+j)^3+1=n^3+c^3 →
    let R := 1+h*j*(3*n+j-h)
    let K := 1+h*j*h+h^2*j^2*(h^2+h*j+j^2)-h*j*j
    0 < R ∧ 0 < K ∧ h*c^3=j*b^3+(h+j)*R ∧
    R^2+K=3*h*j^2*b^3+(2+h*j*(2*j+h))*R

def H2 : Prop :=
  ∀ h j b c R K g : ℕ, g ∣ b → g ∣ c →
    h*c^3=j*b^3+(h+j)*R →
    R^2+K=3*h*j^2*b^3+(2+h*j*(2*j+h))*R →
    g^3 ∣ (h+j)*K

def H3 : Prop :=
  ∀ h j b c R : ℕ, 0 < h → 0 < b → 0 < R → h*c^3=j*b^3+(h+j)*R →
    let g := Nat.gcd b c
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ b=g*u ∧ c=g*v ∧
      j*u^3 < h*v^3 ∧
      (h*v^3-j*u^3)*g^3=(h+j)*R

def H4 : Prop :=
  ∀ h j : ℕ, 0 < h → 0 < j → h ≠ j →
    let K := 1+h*j*h+h^2*j^2*(h^2+h*j+j^2)-h*j*j
    ∀ g : ℕ, 0 < g → g^3 ∣ (h+j)*K →
    ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → j*u^3 < h*v^3 →
    let D := h*v^3-j*u^3
    let R := D*g^3/(h+j)
    let t := Nat.sqrt (((R-1)/(h*j)+h-j)/3)
    D*g^3=(h+j)*R → R=1+h*j*(3*t^2+j-h) →
    2 ≤ t → IsTerm (t^2) → g*u+h ≤ t^2 → h^2 < 3*t → j^2 < 3*t →
    2*(h:ℤ) < ((h:ℤ)^2-3*t)^2 → 2*(j:ℤ) < ((j:ℤ)^2-3*t)^2 →
    (∀ w : ℕ, w^3 ≠ 3*t*h) → (∀ w : ℕ, w^3 ≠ 3*t*j) →
    (∀ α β : ℕ, 0 < α → 0 < β → α^3*j=β^3*h → 6 < α+β) →
    j*(g*u+1-h)^3 ≠ h*(g*v-1-j)^3 →
    (Nat.gcd (g*u+1-h) (g*v-1-j))^3 < 27*t^4 →
    R^2+K ≠ 3*h*j^2*(g*u)^3+(2+h*j*(2*j+h))*R

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a281789_R1_H3_R1.H2 := by
  intro identities scale primitive test t h j a b c ht term bp ba hp ha sm jp df hj sh sj
    dh dj wh wj ratios cross cap
  let R := 1+h*j*(3*t^2+j-h)
  obtain ⟨rp,_,rel,poly⟩ := identities (t^2) h j a b c ha sm df
  let g := Nat.gcd b c
  have gp : 0 < g := Nat.gcd_pos_of_pos_left c bp
  have dg := scale h j b c R _ g (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_right b c) rel poly
  obtain ⟨u,v,up,vp,co,bu,cv,lt,e⟩ := primitive h j b c R hp bp rp rel
  have rex : (h*v^3-j*u^3)*g^3/(h+j)=R := by
    rw [e,Nat.mul_div_cancel_left _ (by positivity)]
  have tx : Nat.sqrt (((R-1)/(h*j)+h-j)/3)=t := by
    unfold R
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by positivity),
      show 3*t^2+j-h+h-j=3*t^2 by omega, Nat.mul_div_cancel_left _ (by decide),sq t,Nat.sqrt_eq]
  have bad := test h j hp jp hj g gp dg u v up vp co lt
  dsimp only at bad
  change b=g*u at bu
  change c=g*v at cv
  rw [rex,tx,← bu,← cv] at bad
  exact bad e rfl ht term (by omega) sh sj dh dj wh wj ratios cross cap poly

end OMA.R_oeis_a281789_R1_H3_R1_H2_R1
