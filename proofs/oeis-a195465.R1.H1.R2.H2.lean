import OMAReductions.R_oeis_a195465_R1_H1_R2
import Mathlib
open Finset
namespace ScaledCover1

lemma admissible (k Q a : ℕ)
    (hc : ∀ i ≤ k*k.factorial, Nat.Coprime (a+i) Q)
    (p : ℕ) (hp : p.Prime) :
    ∃ z : ℕ, ∀ i : Fin k, ¬ p ∣ Q*z+(a+i.val*k.factorial) := by
  by_cases hd : p ∣ Q
  · refine ⟨0,fun i => ?_⟩
    rw [mul_zero,zero_add]
    intro hi
    have h := hc (i.val*k.factorial) (Nat.mul_le_mul_right _ i.isLt.le)
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hi hd)
  by_cases hpk : p ≤ k
  · have hfact : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
    have he : ∃ z : ℕ, ¬ p ∣ Q*z+a := by
      by_cases h : p ∣ a
      · refine ⟨1,fun hu => hd ?_⟩
        rw [mul_one] at hu
        exact (Nat.dvd_add_iff_left h).mpr hu
      · exact ⟨0,by simpa using h⟩
    obtain ⟨z,hz⟩ := he
    refine ⟨z,fun i hi => hz ?_⟩
    rw [← add_assoc] at hi
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hfact i.val)).mpr hi
  by_contra! h
  have bad (x : Fin p) : ∃ i : Fin k, p ∣ Q*x.val+(a+i.val*k.factorial) := h x.val
  choose f hf using bad
  have cancel (x y : Fin p) (he : f x = f y) : x.val ≤ y.val := by
    by_contra! hy
    have hx := hf x
    rw [he] at hx
    have hdiff := Nat.dvd_sub hx (hf y)
    rw [Nat.add_sub_add_right, ← Nat.mul_sub] at hdiff
    have he' := (hp.dvd_mul.mp hdiff).resolve_left hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hy) he'
    omega
  have hinj : Function.Injective f :=
    fun x y he => Fin.ext (le_antisymm (cancel x y he) (cancel y x he.symm))
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

end ScaledCover1

theorem OMA.solution : OMA.R_oeis_a195465_R1_H1_R2.H2 := ScaledCover1.admissible

