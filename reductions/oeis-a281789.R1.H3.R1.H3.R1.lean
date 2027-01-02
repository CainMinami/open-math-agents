import OMAReductions.R_oeis_a281789_R1_H3_R1
import Mathlib

/-!
The ratio c/b in lowest terms determines a quadratic in the shifted
square base R. Its smaller root is impossible because R squared is
strictly larger than the product of the roots. Once a discriminant
passes the square test there is at most one candidate for t and the
only possible scale cubed is (h+j)*R/D.
-/

namespace OMA.R_oeis_a281789_R1_H3_R1_H3_R1

open OMA.S_oeis_a281789

def H1 : Prop :=
  ∀ n h j a b c : ℕ, 0 < h → 0 < j → a+h=n → a^3+b^3+1=n^3 → (n+j)^3+1=n^3+c^3 →
    let R := 1+h*j*(3*n+j-h)
    let K := 1+h*j*h+h^2*j^2*(h^2+h*j+j^2)-h*j*j
    0 < R ∧ 0 < K ∧ K < R^2 ∧ h*c^3=j*b^3+(h+j)*R ∧
    R^2+K=3*h*j^2*b^3+(2+h*j*(2*j+h))*R

def H2 : Prop :=
  ∀ h j b c R K : ℕ, 0 < h → 0 < b → 0 < R → h*c^3=j*b^3+(h+j)*R →
    R^2+K=3*h*j^2*b^3+(2+h*j*(2*j+h))*R →
    ∃ u v g : ℕ, 0 < u ∧ 0 < v ∧ 0 < g ∧ u.Coprime v ∧ b=g*u ∧
      let D := h*v^3-j*u^3
      let M := (2+h*j*(2*j+h))*D+3*h*j^2*(h+j)*u^3
      0 < D ∧ D*g^3=(h+j)*R ∧ D*(R^2+K)=M*R

def H3 : Prop :=
  ∀ D M K R : ℕ, 0 < D → K < R^2 → D*(R^2+K)=M*R →
    let s := Nat.sqrt (M^2-4*D^2*K)
    s^2+4*D^2*K=M^2 ∧ R=(M+s)/(2*D)

def H4 : Prop :=
  ∀ h j u v : ℕ, 0 < h → 0 < j → h ≠ j → 0 < u → 0 < v → u.Coprime v →
    let D := h*v^3-j*u^3
    let K := 1+h*j*h+h^2*j^2*(h^2+h*j+j^2)-h*j*j
    let M := (2+h*j*(2*j+h))*D+3*h*j^2*(h+j)*u^3
    let s := Nat.sqrt (M^2-4*D^2*K)
    let R := (M+s)/(2*D)
    let t := Nat.sqrt (((R-1)/(h*j)+h-j)/3)
    0 < D → s^2+4*D^2*K=M^2 → D*(R^2+K)=M*R →
    R=1+h*j*(3*t^2+j-h) → 2 ≤ t → IsTerm (t^2) →
    (3*t < h^2 ∨ 3*t < j^2) →
    2*(h:ℤ) < ((h:ℤ)^2-3*t)^2 → 2*(j:ℤ) < ((j:ℤ)^2-3*t)^2 →
    (∀ w : ℕ, w^3=3*t*h → 64*t^6 < h^5) →
    (∀ w : ℕ, w^3=3*t*j → 64*t^6 < j^5) →
    ¬ ∃ g : ℕ, 0 < g ∧ g*u+h ≤ t^2 ∧ D*g^3=(h+j)*R

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a281789_R1_H3_R1.H3 := by
  intro identities primitive roots test t h j a b c ht term bp ba hp ha sm jp df hj far
    dh dj wh wj
  let R := 1+h*j*(3*t^2+j-h)
  obtain ⟨rp,_,small,rel,poly⟩ := identities (t^2) h j a b c hp jp ha sm df
  obtain ⟨u,v,g,up,vp,gp,co,bu,dp,ex,q⟩ := primitive h j b c R _ hp bp rp rel poly
  obtain ⟨disc,formula⟩ := roots _ _ _ R dp small q
  have tx : Nat.sqrt (((R-1)/(h*j)+h-j)/3)=t := by
    unfold R
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by positivity),
      show 3*t^2+j-h+h-j=3*t^2 by omega, Nat.mul_div_cancel_left _ (by decide),sq t,Nat.sqrt_eq]
  have bad := test h j u v hp jp hj up vp co
  dsimp only at bad
  rw [← formula,tx] at bad
  exact bad dp disc q rfl ht term far dh dj wh wj ⟨g,gp,by omega,ex⟩

end OMA.R_oeis_a281789_R1_H3_R1_H3_R1
