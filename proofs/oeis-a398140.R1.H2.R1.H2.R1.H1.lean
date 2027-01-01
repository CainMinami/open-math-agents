import OMAReductions.R_oeis_a398140_R1_H2_R1_H2_R1

namespace Near398140

private lemma side {p x y : ℕ} (cover : primorial p ∣ x*(x+1))
    (hy : y ∣ 8*x+5) (h3 : ¬ 3 ∣ y) (h5 : ¬ 5 ∣ y) : y.Coprime (primorial p) := by
  apply Nat.coprime_of_dvd
  intro q hq qy qp
  have hd := qy.trans hy
  rcases hq.dvd_mul.mp (qp.trans cover) with l | r
  · have hq5 : q ∣ 5 := (Nat.dvd_add_right (dvd_mul_of_dvd_right l 8)).mp hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp hq5 ▸ qy)
  · have hsum : q ∣ (8*x+5)+3 := by
      rw [show 8*x+5+3 = 8*(x+1) by ring]
      exact dvd_mul_of_dvd_right r 8
    have hq3 : q ∣ 3 := (Nat.dvd_add_right hd).mp hsum
    exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3 ▸ qy)

end Near398140

open Near398140

theorem OMA.solution : OMA.R_oeis_a398140_R1_H2_R1_H2_R1.H1 := by
  intro p x z cover large disc
  by_cases three : 3 ∣ z
  · have factor : (z-2)*(z+2) = 8*x+5 := by
      have back : z-2+2 = z := by omega
      have e : (z-2+2)^2 = 8*x+9 := by rw [back, disc]
      calc
        (z-2)*(z+2) = (z-2)*(z-2+4) := by rw [show z-2+4 = z+2 by omega]
        _ = 8*x+5 := by nlinarith only [e]
    by_cases five : 5 ∣ z-2
    · have dv : z+2 ∣ 8*x+5 := factor ▸ dvd_mul_left (z+2) (z-2)
      exact ⟨z+2, side cover dv (by omega) (by omega), Or.inr ⟨three, Or.inr rfl⟩⟩
    · have dv : z-2 ∣ 8*x+5 := factor ▸ dvd_mul_right (z-2) (z+2)
      exact ⟨z-2, side cover dv (by omega) five, Or.inr ⟨three, Or.inl (by omega)⟩⟩
  · refine ⟨z, ?_, Or.inl rfl⟩
    apply Nat.coprime_of_dvd
    intro q hq qz qp
    have eq := OMA.R_oeis_a398140_R1_H2_R1.root_prime hq qz (qp.trans cover) disc
    exact three (eq ▸ qz)
