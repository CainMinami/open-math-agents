import OMAReductions.R_oeis_a281789_R1_H4_R1

/-!
In the interior case the small divisor s is 1 modulo 6. Writing it as
300v²+1+6h converts the original divisor constraint into divisibility
of the product of the three displacements from the known solutions.
-/

namespace OMA.R_oeis_a281789_R1_H4_R1_H3_R1

open OMA.S_oeis_a281789

def H1 : Prop :=
  ∀ v : ℕ, 0 < v →
    let x := 300*v^2
    ∀ s k r : ℕ, s ∣ x^3+1 → (k=s ∨ k=(x-1)*s) →
      k*(k^2+3*r^2)+4 = 4*(x^2)^3 →
      k=(x-1)*s ∧ s%6=1 ∧ s < 500*v^2

def H2 : Prop :=
  ∀ v s : ℕ, s ∣ (300*v^2)^3+1 → s%6 = 1 →
    ∃ h : ℤ, (s:ℤ) = 300*(v:ℤ)^2+1+6*h ∧
      (s:ℤ) ∣ h*(h-5*v)*(h+5*v)

def H3 : Prop :=
  ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let x := 300*(v:ℤ)^2
    ∀ h : ℤ, let s := x+1+6*h
    let q := h*(h-5*v)*(h+5*v)
    1 < s → s < 500*(v:ℤ)^2 → q ≠ 0 → s ∣ q →
    let k := (x-1)*s
    ¬ IsSquare (12*k*(x^6-1)-3*k^4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281789_R1_H4_R1.H3 := by
  intro normalize cubic exclude v hv term u a b c d e _ hb hc hd _ ha he interior k w hk mid top bot r _ eq
  have hu : 10 ≤ u := by unfold u; omega
  have small : k < 2*(9*u^4) := by
    by_contra! le
    have cubes : (2*(9*u^4))^3 ≤ k^3 := Nat.pow_le_pow_left le 3
    nlinarith only [eq,cubes,Nat.zero_le (k*r^2),Nat.zero_le (u^12)]
  let s := b*c*d
  have hspos : 1 < s := by
    have hsp : 0 < s := by
      by_contra! hz
      have h0 : k = 0 := by
        rw [show k = a*s*e by unfold k s; ring, show s=0 by omega]
        simp
      omega
    have hh : ∀ t : ℕ, 1 < t → t ∣ s → 1 < s :=
      fun _ hl hdv => lt_of_lt_of_le hl (Nat.le_of_dvd hsp hdv)
    rcases interior with h|h|h
    · exact hh b h.1 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · exact hh c h.1 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · exact hh d h.1 (dvd_mul_left _ _)
  have he1 : e = 1 := by
    rcases he with h|h
    · exact h
    have hka : k = a*s*e := by unfold k s; ring
    have hsa : s ≤ a*s := by
      apply Nat.le_of_dvd _ (dvd_mul_left _ _)
      by_contra! h0
      rw [hka, show a*s = 0 by omega, zero_mul] at hk
      omega
    have hbig := Nat.mul_le_mul_right e (show 2 ≤ a*s by omega)
    omega
  let x := 300*v^2
  have hx : x = 3*u^2 := by unfold x u; ring
  have hs : s ∣ x^3+1 := by
    have hsub : 3*u ≤ 3*u^2+1 := by nlinarith
    rw [show x^3+1 = (3*u^2+1)*(3*u^2+1-3*u)*(3*u^2+1+3*u) by
      rw [hx]; zify [hsub]; ring]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hb hc) hd
  have hks : k=a*s := by unfold k s; rw [he1]; ring
  have casesK : k=s ∨ k=(x-1)*s := by
    rcases ha with h|h
    · left; rw [hks,h,one_mul]
    · right; rw [hks,show x-1=a by omega]
  rw [show 9*u^4 = x^2 by rw [hx]; ring] at eq
  obtain ⟨full,hr,hsize⟩ := normalize v hv s k r hs casesK eq
  obtain ⟨h,hshift,hdiv⟩ := cubic v s hs hr
  have hx1 : 1 ≤ 300*v^2 := by nlinarith
  have hki : (k:ℤ)=(300*(v:ℤ)^2-1)*s := by
    rw [full,Nat.cast_mul,Nat.cast_sub hx1]
    push_cast
    rfl
  have hw : w = 10*(v:ℤ) := by unfold w u; push_cast; rfl
  have hne : h*(h-5*v)*(h+5*v) ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with z|z
    · rcases mul_eq_zero.mp z with z|z
      · have h0 : (k:ℤ) = 9*w^4-1 := by rw [hki,hshift,hw,z]; ring
        rw [h0,sub_self,abs_zero] at mid
        nlinarith only [mid,show 0 ≤ w^8 from by positivity]
      · have h0 : (k:ℤ) = 9*w^4-3*w-(1-9*w^3) := by
          rw [hki,hshift,hw,sub_eq_zero.mp z]; ring
        rw [h0,sub_self,abs_zero] at top
        nlinarith only [top,sq_nonneg w]
    · have h0 : (k:ℤ) = 9*w^4+3*w-(1+9*w^3) := by
        rw [hki,hshift,hw,show h= -(5*(v:ℤ)) by omega]; ring
      rw [h0,sub_self,abs_zero] at bot
      nlinarith only [bot,sq_nonneg w]
  have hbad := exclude v hv term h
  dsimp only at hbad
  rw [← hshift, ← hki] at hbad
  apply hbad (by exact_mod_cast hspos) (by exact_mod_cast hsize) hne hdiv
  refine ⟨3*(k:ℤ)*r, ?_⟩
  unfold x at eq
  zify at eq
  linear_combination -3*(k:ℤ)*eq

end OMA.R_oeis_a281789_R1_H4_R1_H3_R1
