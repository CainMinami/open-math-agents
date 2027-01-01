import OMAReductions.R_oeis_a257109_R1_H1_R2
import Mathlib

namespace RotateB

lemma rotate (x y z : ℕ) (hxy : x%2 = y%2) (hx : 3 ∣ x) (hy : ¬3 ∣ y) :
    ∃ u v w : ℕ, Nat.gcd 3 u = 1 ∧ 3*x^2+y^2+z^2 = 3*u^2+v^2+w^2 := by
  let u := (x+y)/2
  have eu : 2*u = x+y := by dsimp [u]; omega
  have hu : Nat.gcd 3 u = 1 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have eq : 4*u^2 = (x+y)^2 := by rw [← eu]; ring
  by_cases h : 3*x ≤ y
  · let v := (y-3*x)/2
    have ev : 2*v+3*x = y := by dsimp [v]; omega
    refine ⟨u,v,z,hu,?_⟩
    rw [← ev] at eq ⊢
    linarith only [eq]
  · let v := (3*x-y)/2
    have ev : 2*v+y = 3*x := by dsimp [v]; omega
    have es := congrArg (fun t : ℕ => t^2) ev
    have et := congrArg (fun t : ℕ => t*y) ev
    exact ⟨u,v,z,hu,by linarith only [eq,es,et]⟩

lemma mod3 (x : ℕ) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  rw [Nat.pow_mod x 2 3]
  exact (show ∀ i < 3, i^2 % 3 = 0 ∨ i^2 % 3 = 1 by decide) _ (Nat.mod_lt _ (by decide))

lemma mod4 (x : ℕ) : x^2 % 4 = x % 2 := by
  rw [Nat.pow_mod x 2 4]
  have := (show ∀ i < 4, i^2 % 4 = i % 2 by decide) (x%4) (Nat.mod_lt _ (by decide))
  omega

theorem lift (n x y z : ℕ) (hn : n%3 = 2) (he : n = 3*x^2 + y^2 + z^2)
    (h : n%4 = 1 ∨ ¬3 ∣ x) :
    ∃ u v w : ℕ, Nat.gcd 3 u = 1 ∧ n = 3*u^2+v^2+w^2 := by
  by_cases hx : 3 ∣ x
  · have yn : ¬ 3 ∣ y := by
      intro dy
      have : 3 ∣ y^2 := dvd_pow dy (by decide)
      have := mod3 z
      omega
    have zn : ¬ 3 ∣ z := by
      intro dz
      have : 3 ∣ z^2 := dvd_pow dz (by decide)
      have := mod3 y
      omega
    rw [he]
    by_cases hxy : x%2=y%2
    · exact rotate x y z hxy hx yn
    rw [add_right_comm]
    have e : (3*(x%2)+(y%2)+(z%2))%4 = 1 := by
      have hn4 := h.resolve_right (not_not.mpr hx)
      rw [he, Nat.add_mod, Nat.add_mod (3*x^2), Nat.mul_mod,mod4 x,mod4 y,mod4 z] at hn4
      simpa only [Nat.reduceMod, Nat.mod_add_mod] using hn4
    have parity : x%2 = z%2 := by
      by_cases x0 : x%2 = 0 <;> by_cases z0 : z%2 = 0 <;> omega
    exact rotate x z y parity hx zn
  exact ⟨x,y,z,Nat.prime_three.coprime_iff_not_dvd.mpr hx,he⟩

end RotateB

theorem OMA.solution : OMA.R_oeis_a257109_R1_H1_R2.H4 := RotateB.lift
