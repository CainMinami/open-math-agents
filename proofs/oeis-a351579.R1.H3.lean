import OMAReductions.R_oeis_a351579_R1

-- Credit: @sashaMSU
open Finset
theorem OMA.solution : OMA.R_oeis_a351579_R1.H3 := by
  intro B N
  let P (s : Finset ℕ) := ∏ k ∈ s, (2*k+1)
  have oddP (s : Finset ℕ) : Odd (P s) := by
    induction s using Finset.induction_on with
    | empty => simp [P]
    | @insert k s hk ih =>
      unfold P
      rw [prod_insert hk]
      exact Odd.mul ⟨k, rfl⟩ ih
  let y := (2*N+3) * P (range B)
  have ho : Odd y := Odd.mul ⟨N+1, by ring⟩ (oddP _)
  have hP := Nat.odd_iff.mp (oddP (range B))
  have hy : 2*N+3 ≤ y := Nat.le_mul_of_pos_right _ (by omega)
  have hs : 4 ≤ y^2 := by nlinarith
  refine ⟨y, by omega, ho, ?_⟩
  intro q hq hB
  simp only [hq.dvd_mul]
  rcases hq.eq_two_or_odd with rfl | hodd
  · have := Nat.odd_iff.mp (ho.pow : Odd (y^2))
    omega
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hodd
  have hd : q ∣ y := by
    apply dvd_mul_of_dvd_right
    rw [hk]
    exact Finset.dvd_prod_of_mem (fun i : ℕ => 2*i+1) (mem_range.mpr (by omega : k < B))
  have h2 : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hq.two_le; omega
  have h4 : ¬ q ∣ 4 := fun h => h2 (hq.dvd_of_dvd_pow (n := 2) h)
  have ha : q ∣ 3*y^2 := dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
  have hb : q ∣ 9*y^2 := dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _
  rintro (((h|h)|h)|h)
  · apply h4
    convert Nat.dvd_sub ha h using 1
    omega
  · apply h2
    convert Nat.dvd_sub ha h using 1
    omega
  · exact h2 ((Nat.dvd_add_right ha).mp h)
  · apply h4
    convert Nat.dvd_sub hb h using 1
    omega
