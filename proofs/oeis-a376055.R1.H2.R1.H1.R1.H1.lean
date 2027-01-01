import OMAReductions.R_oeis_a376055_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- For division by `u` the modulus need only lose the factor
`u / gcd u (2 * x)`: stepping `z` by a multiple of `M = u * s` changes
`z + z ^ 2 / u` by `M * t + s * t * (2 * z + M * t)`, a multiple of
`M / w = gcd u (2 * x) * s` whenever `gcd u (2 * x) ∣ 2 * z`. -/
theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H1
  intro M u x y hu huM hxy
  set g := Nat.gcd u (2 * x) with hg
  set w := u / g with hw
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u (2 * x)
  have hgx : g ∣ 2 * x := Nat.gcd_dvd_right u (2 * x)
  have hw_pos : 0 < w := Nat.div_pos (Nat.le_of_dvd hu hgu) hg_pos
  have hu_eq : u = g * w := (Nat.mul_div_cancel' hgu).symm
  have hwM : w ∣ M := dvd_trans (Nat.div_dvd_of_dvd hgu) huM
  have hgM : g ∣ M := dvd_trans hgu huM
  obtain ⟨s, hs⟩ := huM
  have hMw : M / w = g * s := by
    have h1 : g * w * s = w * (g * s) := by ring
    rw [hs, hu_eq, h1, Nat.mul_div_cancel_left _ hw_pos]
  refine ⟨hwM, ?_⟩
  have key : ∀ z t : ℕ, g ∣ 2 * z →
      z + z ^ 2 / u ≡ (z + M * t) + (z + M * t) ^ 2 / u [MOD M / w] := by
    intro z t hgz
    have hdiv : (z + M * t) ^ 2 / u = z ^ 2 / u + s * t * (2 * z + M * t) := by
      have hexp : (z + M * t) ^ 2 = z ^ 2 + u * (s * t * (2 * z + M * t)) := by
        rw [hs]
        ring
      rw [hexp, Nat.add_mul_div_left _ _ hu]
    have hsum : (z + M * t) + (z + M * t) ^ 2 / u
        = (z + z ^ 2 / u) + (M * t + s * t * (2 * z + M * t)) := by
      rw [hdiv]; ring
    rw [hsum, Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, hMw]
    have hg_dvd : g ∣ u + 2 * z + M * t :=
      dvd_add (dvd_add hgu hgz) (Dvd.dvd.mul_right hgM t)
    obtain ⟨k, hk⟩ := hg_dvd
    use t * k
    have hinc : M * t + s * t * (2 * z + M * t) = s * t * (u + 2 * z + M * t) := by
      rw [hs]; ring
    rw [hinc, hk]; ring
  rcases le_total x y with hle | hle
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hxy
    have hy : y = x + M * t := by omega
    rw [hy]
    exact key x t hgx
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hxy.symm
    have hx_eq : x = y + M * t := by omega
    have hgy : g ∣ 2 * y := by
      have h1 : g ∣ 2 * x - 2 * t * M :=
        Nat.dvd_sub hgx (Dvd.dvd.mul_left hgM (2 * t))
      have h2 : 2 * x - 2 * t * M = 2 * y := by
        rw [hx_eq]; ring_nf
        omega
      rwa [h2] at h1
    rw [hx_eq]
    exact (key y t hgy).symm
