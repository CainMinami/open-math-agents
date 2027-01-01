import OMAStatements.S_mo_89054_c2

open OMA.S_mo_89054_c2

namespace Jagy


private def cross (a b c u v r s : ℤ) : ℤ :=
  2*a*u*r + b*(u*s+v*r) + 2*c*v*s

set_option maxHeartbeats 2000000 in
private theorem disc (a b c u v r s : ℤ) :
    cross a b c u v r s ^ 2 - 4 * form a b c u v * form a b c r s =
      (b^2 - 4*a*c) * (u*s-v*r)^2 := by
  unfold cross form
  ring

set_option maxHeartbeats 2000000 in
private theorem basis (a b c d e f u v : ℤ)
    (hd : b^2 - 4*a*c = e^2 - 4*d*f) (hu : form a b c u v = 1) :
    ∃ r s : ℤ, u*s-v*r = 1 ∧ ∀ x y : ℤ,
      form a b c (u*x+r*y) (v*x+s*y) = form 1 e (d*f) x y := by
  let r := -b*u-c*v
  let s := a*u
  have det : u*s-v*r = 1 := by
    rw [← hu]
    unfold r s form
    ring
  have h := disc a b c u v r s
  rw [hu, det, hd, one_pow, mul_one] at h
  let t := cross a b c u v r s
  have he : (2 : ℤ) ∣ (e-t)^2 := by
    refine ⟨2*d*f - 2*form a b c r s + t^2 - e*t, ?_⟩
    unfold t
    linear_combination -h
  obtain ⟨k, hk⟩ := Int.prime_two.dvd_of_dvd_pow he
  let R := r+k*u
  let S := s+k*v
  have det' : u*S-v*R = 1 := by
    unfold R S
    linear_combination det
  have ht : cross a b c u v R S = e := by
    unfold R S
    unfold t at hk
    unfold cross at hk ⊢
    unfold form at hu
    linear_combination 2*k*hu - hk
  have hc := disc a b c u v R S
  rw [hu, det', ht, hd, one_pow, mul_one] at hc
  have hf : form a b c R S = d*f := by linarith
  refine ⟨R, S, det', fun x y => ?_⟩
  calc
    _ = form a b c u v * x^2 + cross a b c u v R S * x*y +
        form a b c R S * y^2 := by unfold form cross; ring
    _ = _ := by rw [hu, ht, hf]; rfl

set_option maxHeartbeats 2000000 in
private theorem changeBasis (a b c d e f B u v r s : ℤ)
    (det : u*s-v*r = 1)
    (h : ∀ x y : ℤ, form a b c (u*x+r*y) (v*x+s*y) = form 1 e (d*f) x y)
    (n : ℤ) : represents a b c d e f B n ↔ represents 1 e (d*f) d e f B n := by
  constructor
  · rintro ⟨x,y,z,w,hn⟩
    refine ⟨s*x-r*y, u*y-v*x, z, w, ?_⟩
    have hx : u*(s*x-r*y)+r*(u*y-v*x) = x := by linear_combination x*det
    have hy : v*(s*x-r*y)+s*(u*y-v*x) = y := by linear_combination y*det
    rw [← h, hx, hy, hn]
  · rintro ⟨x,y,z,w,hn⟩
    exact ⟨u*x+r*y, v*x+s*y, z, w, by rw [h, hn]⟩

set_option maxHeartbeats 2000000 in
private theorem compose (d e f B m n : ℤ)
    (hm : represents 1 e (d*f) d e f B m)
    (hn : represents 1 e (d*f) d e f B n) :
    represents 1 e (d*f) d e f B (m*n) := by
  obtain ⟨x,y,z,w,rfl⟩ := hm
  obtain ⟨p,q,i,j,rfl⟩ := hn
  refine ⟨x*p-d*f*y*q-B*(d*z*i+e*z*j+f*w*j),
    x*q+y*p+e*y*q-B*(w*i-z*j),
    x*i-f*y*j+z*(p+e*q)+f*w*q,
    x*j+d*y*i+e*y*j+w*p-d*z*q, ?_⟩
  unfold form
  ring

end Jagy

theorem OMA.solution : type_of% @OMA.S_mo_89054_c2.main := by
  intro a b c d e f B _ _ hd _ h m n hm hn
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨r,s,det,hb⟩ := Jagy.basis a b c d e f u v hd hu
  have eqv := Jagy.changeBasis a b c d e f B u v r s det hb
  exact (eqv _).mpr (Jagy.compose d e f B m n ((eqv m).mp hm) ((eqv n).mp hn))
