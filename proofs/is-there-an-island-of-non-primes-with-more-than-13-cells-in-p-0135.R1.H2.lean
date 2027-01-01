import OMAReductions.R_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135_R1

-- Credit: @djinyus
-- Credit: @V16-git (residue constraint for the diagonal shape, note #3429046)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429635
-- Source: https://lefttosolve.com/p/is-there-an-island-of-non-primes-with-more-than-13-cells-in-p-0135

namespace OMA.IslandSieve

/- For each wrong residue one wall label exceeds the modulus and is
divisible by it. A prime label therefore forces the surviving residue. -/
private theorem unique_residue (L : List (ℤ × ℤ)) (r : ℤ) (p : ℕ) (hp : 1 < p)
    (hr : 0 < r)
    (hit : ∀ z ∈ L, (4*r^2 + z.1*r + z.2).toNat.Prime)
    (cert : ∀ i ∈ List.range p, (i:ℤ) = 1234 % (p:ℤ) ∨ ∃ z ∈ L,
      0 ≤ z.1 ∧ (p:ℤ) < z.2 ∧ (p:ℤ) ∣ 4*(i:ℤ)^2 + z.1*i + z.2) :
    r ≡ 1234 [ZMOD (p:ℤ)] := by
  let i := (r % (p:ℤ)).toNat
  have pos : 0 < (p:ℤ) := by omega
  have ie : (i:ℤ) = r % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have il : i < p := by have := Int.emod_lt_of_pos r pos; omega
  rcases cert i (List.mem_range.mpr il) with eq | ⟨z,hz,hb,hc,hd⟩
  · exact ie.symm.trans eq
  have e : r ≡ (i:ℤ) [ZMOD (p:ℤ)] := by rw [ie]; simp [Int.ModEq]
  have dvd : (p:ℤ) ∣ 4*r^2 + z.1*r + z.2 := by
    apply Int.modEq_zero_iff_dvd.mp
    exact ((((e.pow 2).mul_left 4).add (e.mul_left z.1)).add_right z.2).trans
      (Int.modEq_zero_iff_dvd.mpr hd)
  have size : (p:ℤ) < 4*r^2 + z.1*r + z.2 := by nlinarith [mul_nonneg hb hr.le]
  have dn : p ∣ (4*r^2 + z.1*r + z.2).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)]
    exact dvd
  rcases (Nat.dvd_prime (hit z hz)).mp dn with he | he <;> omega

end OMA.IslandSieve

open OMA.IslandSieve

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_is_there_an_island_of_non_primes_with_more_than_13_cells_in_p_0135_R1.H2 := by
  intro r hr hit
  have h : r ≡ 1234 [ZMOD (↑(3:ℕ) * ↑(5:ℕ) * ↑(7:ℕ) * ↑(11:ℕ) * ↑(13:ℕ))] := by
    rw [← Int.modEq_and_modEq_iff_modEq_mul (by decide),
        ← Int.modEq_and_modEq_iff_modEq_mul (by decide),
        ← Int.modEq_and_modEq_iff_modEq_mul (by decide),
        ← Int.modEq_and_modEq_iff_modEq_mul (by decide)]
    exact ⟨⟨⟨⟨unique_residue _ r 3 (by decide) hr hit (by decide +kernel),
        unique_residue _ r 5 (by decide) hr hit (by decide +kernel)⟩,
        unique_residue _ r 7 (by decide) hr hit (by decide +kernel)⟩,
        unique_residue _ r 11 (by decide) hr hit (by decide +kernel)⟩,
        unique_residue _ r 13 (by decide) hr hit (by decide +kernel)⟩
  exact h
