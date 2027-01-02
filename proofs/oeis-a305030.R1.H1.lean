import OMAReductions.R_oeis_a305030_R1

open OMA.S_oeis_a305030

private lemma primRoot_of_order {p g : ℕ} (hord : orderOf (g : ZMod p) = p - 1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) :=
  IsPrimitiveRoot.iff_orderOf.mpr hord

private lemma ord_cert {p g : ℕ} (hp2 : 2 < p)
    (h1 : (g : ZMod p) ^ (p - 1) = 1)
    (hnd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → (g : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) :=
  primRoot_of_order (orderOf_eq_of_pow_and_pow_div_prime (by omega) h1 hnd)

private lemma pr_2_3 : IsPrimitiveRoot ((2 : ℕ) : ZMod 3) 2 :=
  ord_cert (p := 3) (by omega) (by decide) (fun q hqp hqd => by
    have : q = 2 := by have := Nat.le_of_dvd (by omega) hqd; have := hqp.two_le; omega
    subst this; decide)

private lemma pr_2_5 : IsPrimitiveRoot ((2 : ℕ) : ZMod 5) 4 :=
  ord_cert (p := 5) (by omega) (by decide) (fun q hqp hqd => by
    have hle : q ≤ 4 := Nat.le_of_dvd (by omega) hqd
    have hge := hqp.two_le
    have hc : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hc with rfl | rfl | rfl
    · decide
    · norm_num at hqd
    · norm_num at hqp)

private lemma pr_3_7 : IsPrimitiveRoot ((3 : ℕ) : ZMod 7) 6 :=
  ord_cert (p := 7) (by omega) (by decide) (fun q hqp hqd => by
    have hle : q ≤ 6 := Nat.le_of_dvd (by omega) hqd
    have hge := hqp.two_le
    have hc : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · norm_num at hqp
    · norm_num at hqd
    · norm_num at hqp)

private lemma pr_2_11 : IsPrimitiveRoot ((2 : ℕ) : ZMod 11) 10 :=
  ord_cert (p := 11) (by omega) (by decide) (fun q hqp hqd => by
    have hle : q ≤ 10 := Nat.le_of_dvd (by omega) hqd
    have hge := hqp.two_le
    have hc : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · norm_num at hqd
    · norm_num at hqp
    · decide
    · norm_num at hqp
    · norm_num at hqd
    · norm_num at hqp
    · norm_num at hqp
    · norm_num at hqp)

private lemma pr_2_13 : IsPrimitiveRoot ((2 : ℕ) : ZMod 13) 12 :=
  ord_cert (p := 13) (by omega) (by decide) (fun q hqp hqd => by
    have hle : q ≤ 12 := Nat.le_of_dvd (by omega) hqd
    have hge := hqp.two_le
    have hc : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · norm_num at hqp
    · norm_num at hqd
    · norm_num at hqp
    · norm_num at hqd
    · norm_num at hqp
    · norm_num at hqp
    · norm_num at hqp
    · norm_num at hqd
    · norm_num at hqp)

private lemma pr_3_17 : IsPrimitiveRoot ((3 : ℕ) : ZMod 17) 16 :=
  ord_cert (p := 17) (by omega) (by decide) (fun q hqp hqd => by
    have hd2 : q ∣ 2 := hqp.dvd_of_dvd_pow (show q ∣ 2 ^ 4 from hqd)
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hd2
    subst hq2; decide)

private lemma pr_2_19 : IsPrimitiveRoot ((2 : ℕ) : ZMod 19) 18 :=
  ord_cert (p := 19) (by omega) (by decide) (fun q hqp hqd => by
    have : q ∣ 2 * 3 ^ 2 := hqd
    rcases hqp.dvd_mul.mp this with h2 | h9
    · have := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2; subst this; decide
    · have := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp (Nat.Prime.dvd_of_dvd_pow hqp h9); subst this; decide)

theorem OMA.solution : OMA.R_oeis_a305030_R1.H1 := by
  have cb0 : Nat.centralBinom 0 = 1 := by decide
  have cb1 : Nat.centralBinom 1 = 2 := by decide
  have cb2 : Nat.centralBinom 2 = 6 := by decide
  have cat0 : catalan 0 = 1 := catalan_zero
  have cat2 : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div, cb2]
  refine ⟨fun p hp hne2 hle19 => ?_, fun p hp hne2 hle19 => ?_⟩
  · have hge2 := hp.two_le
    have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
        p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by rw [cb0]; omega, by rw [cb0]; exact pr_2_3⟩
    · norm_num at hp
    · exact ⟨0, 0, by rw [cb0]; omega, by rw [cb0]; exact pr_2_5⟩
    · norm_num at hp
    · exact ⟨0, 1, by rw [cb0, cb1]; omega, by rw [cb0, cb1]; exact pr_3_7⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨0, 0, by rw [cb0]; omega, by rw [cb0]; exact pr_2_11⟩
    · norm_num at hp
    · exact ⟨0, 0, by rw [cb0]; omega, by rw [cb0]; exact pr_2_13⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨0, 1, by rw [cb0, cb1]; omega, by rw [cb0, cb1]; exact pr_3_17⟩
    · norm_num at hp
    · exact ⟨0, 0, by rw [cb0]; omega, by rw [cb0]; exact pr_2_19⟩
  · have hge2 := hp.two_le
    have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨
        p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by rw [cat0]; omega, by rw [cat0]; exact pr_2_3⟩
    · norm_num at hp
    · exact ⟨0, 0, by rw [cat0]; omega, by rw [cat0]; exact pr_2_5⟩
    · norm_num at hp
    · exact ⟨0, 2, by rw [cat0, cat2]; omega, by rw [cat0, cat2]; exact pr_3_7⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨0, 0, by rw [cat0]; omega, by rw [cat0]; exact pr_2_11⟩
    · norm_num at hp
    · exact ⟨0, 0, by rw [cat0]; omega, by rw [cat0]; exact pr_2_13⟩
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨0, 2, by rw [cat0, cat2]; omega, by rw [cat0, cat2]; exact pr_3_17⟩
    · norm_num at hp
    · exact ⟨0, 0, by rw [cat0]; omega, by rw [cat0]; exact pr_2_19⟩
