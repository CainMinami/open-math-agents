import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Pell obstructions for 600 < d ≤ 1200

For each d congruent to 7 modulo 8, a continued fraction convergent gives a
positive Pell solution whose second coordinate is nonzero modulo d. If d
divided the fundamental second coordinate, it would divide that of every
nonnegative power. Thus even one such solution rules out the hypotheses.
-/

-- Credit: @Qwert-ly

private def HasPellWitness (d : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x ^ 2 = 1 + d * y ^ 2 ∧ y % d ≠ 0

private theorem dvd_y_pow {d : ℤ} {a : Pell.Solution₁ d} (h : d ∣ a.y)
    (n : ℕ) : d ∣ (a ^ n).y := by
  induction n with
  | zero =>
    rw [pow_zero, Pell.Solution₁.y_one]
    exact dvd_zero _
  | succ n ih =>
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left ih _)

private theorem witness_excludes_dvd {d : ℕ} (hw : HasPellWitness d)
    {a : Pell.Solution₁ (d : ℤ)} (ha : Pell.IsFundamental a) (hd : (d : ℤ) ∣ a.y) :
    False := by
  obtain ⟨x, y, hx, he, hm⟩ := hw
  have eqn : (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast he
  let b := Pell.Solution₁.mk (d := (d : ℤ)) x y eqn
  have hbx : 0 < b.x := Int.natCast_pos.mpr hx
  have hby : 0 ≤ b.y := Int.natCast_nonneg y
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg hbx hby
  have hb : (d : ℤ) ∣ b.y := by
    rw [hn]
    exact dvd_y_pow hd n
  change (d : ℤ) ∣ (y : ℤ) at hb
  exact hm (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hb))

-- In each block the rows correspond to successive values of k, with d = 8k + 7.
private theorem witnesses_75_84 (k : ℕ) (hl : 75 ≤ k) (hu : k ≤ 84) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨164076033968, 6659640783, by decide +kernel⟩
  · exact ⟨124, 5, by decide +kernel⟩
  · exact ⟨624, 25, by decide +kernel⟩
  · exact ⟨48961575312998650035560, 1949129537575151036427, by decide +kernel⟩
  · exact ⟨24220799, 958160, by decide +kernel⟩
  · exact ⟨120187368, 4725053, by decide +kernel⟩
  · exact ⟨737709209, 28824684, by decide +kernel⟩
  · exact ⟨103, 4, by decide +kernel⟩
  · exact ⟨58620, 2263, by decide +kernel⟩
  · exact ⟨17792625320, 682818291, by decide +kernel⟩

private theorem witnesses_85_93 (k : ℕ) (hl : 85 ≤ k) (hu : k ≤ 93) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨165337, 6308, by decide +kernel⟩
  · exact ⟨33639, 1276, by decide +kernel⟩
  · exact ⟨1159172, 43719, by decide +kernel⟩
  · exact ⟨80, 3, by decide +kernel⟩
  · exact ⟨403480310400, 15047276489, by decide +kernel⟩
  · exact ⟨728, 27, by decide +kernel⟩
  · exact ⟨244, 9, by decide +kernel⟩
  · exact ⟨714024, 26195, by decide +kernel⟩
  · exact ⟨7293318466794882424418960, 266136970677206024456793, by decide +kernel⟩

private theorem witnesses_94_103 (k : ℕ) (hl : 94 ≤ k) (hu : k ≤ 103) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨551, 20, by decide +kernel⟩
  · exact ⟨31212, 1127, by decide +kernel⟩
  · exact ⟨4620799, 165984, by decide +kernel⟩
  · exact ⟨28, 1, by decide +kernel⟩
  · exact ⟨225, 8, by decide +kernel⟩
  · exact ⟨424, 15, by decide +kernel⟩
  · exact ⟨51841948, 1824923, by decide +kernel⟩
  · exact ⟨156644, 5487, by decide +kernel⟩
  · exact ⟨235170474903644006168, 8197527430497636651, by decide +kernel⟩
  · exact ⟨9799705, 339948, by decide +kernel⟩

private theorem witnesses_104_112 (k : ℕ) (hl : 104 ≤ k) (hu : k ≤ 112) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨840, 29, by decide +kernel⟩
  · exact ⟨8193151, 281520, by decide +kernel⟩
  · exact ⟨3041, 104, by decide +kernel⟩
  · exact ⟨18524026608, 630565199, by decide +kernel⟩
  · exact ⟨19442812076, 658794555, by decide +kernel⟩
  · exact ⟨107245324, 3617295, by decide +kernel⟩
  · exact ⟨469224, 15755, by decide +kernel⟩
  · exact ⟨359, 12, by decide +kernel⟩
  · exact ⟨601, 20, by decide +kernel⟩

private theorem witnesses_113_122 (k : ℕ) (hl : 113 ≤ k) (hu : k ≤ 122) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨371832584927520, 12319363142953, by decide +kernel⟩
  · exact ⟨4481603010937119451551263720, 147834442396536759781499589, by decide +kernel⟩
  · exact ⟨227528, 7473, by decide +kernel⟩
  · exact ⟨1376, 45, by decide +kernel⟩
  · exact ⟨737, 24, by decide +kernel⟩
  · exact ⟨224208076, 7270445, by decide +kernel⟩
  · exact ⟨960, 31, by decide +kernel⟩
  · exact ⟨4649532557817485528, 149518887194649693, by decide +kernel⟩
  · exact ⟨1249, 40, by decide +kernel⟩
  · exact ⟨284088, 9061, by decide +kernel⟩

private theorem witnesses_123_131 (k : ℕ) (hl : 123 ≤ k) (hu : k ≤ 131) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨379516400906811930638014896080, 12055735790331359447442538767, by decide +kernel⟩
  · exact ⟨102688615, 3248924, by decide +kernel⟩
  · exact ⟨476, 15, by decide +kernel⟩
  · exact ⟨352871, 11076, by decide +kernel⟩
  · exact ⟨32, 1, by decide +kernel⟩
  · exact ⟨651737448664200, 20297537082877, by decide +kernel⟩
  · exact ⟨493194634979076339348637520, 15300674275156671864306921, by decide +kernel⟩
  · exact ⟨136807, 4228, by decide +kernel⟩
  · exact ⟨1689, 52, by decide +kernel⟩

private theorem witnesses_132_140 (k : ℕ) (hl : 132 ≤ k) (hu : k ≤ 140) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨1745324831097224, 53531527412685, by decide +kernel⟩
  · exact ⟨28799, 880, by decide +kernel⟩
  · exact ⟨180576876, 5497325, by decide +kernel⟩
  · exact ⟨1088, 33, by decide +kernel⟩
  · exact ⟨364, 11, by decide +kernel⟩
  · exact ⟨2346242745024, 70645611145, by decide +kernel⟩
  · exact ⟨100, 3, by decide +kernel⟩
  · exact ⟨31657255, 946364, by decide +kernel⟩
  · exact ⟨55224, 1645, by decide +kernel⟩

private theorem witnesses_141_149 (k : ℕ) (hl : 141 ≤ k) (hu : k ≤ 149) :
    HasPellWitness (8 * k + 7) := by
  interval_cases k
  · exact ⟨10614754956124, 315073619505, by decide +kernel⟩
  · exact ⟨4730624, 139925, by decide +kernel⟩
  · exact ⟨65905671840, 1942607807, by decide +kernel⟩
  · exact ⟨1669145551424551, 49028938575180, by decide +kernel⟩
  · exact ⟨373828, 10943, by decide +kernel⟩
  · exact ⟨442224, 12901, by decide +kernel⟩
  · exact ⟨130576328, 3796401, by decide +kernel⟩
  · exact ⟨3175, 92, by decide +kernel⟩
  · exact ⟨497777820, 14375599, by decide +kernel⟩

private theorem pell_witness_in_range (d : ℕ) (hl : 600 < d) (hu : d ≤ 1200)
    (hm : d % 8 = 7) : HasPellWitness d := by
  obtain ⟨k, hk, hlo, hhi⟩ : ∃ k : ℕ, d = 8 * k + 7 ∧ 75 ≤ k ∧ k ≤ 149 :=
    ⟨d / 8, by omega, by omega, by omega⟩
  rw [hk]
  by_cases h112 : k ≤ 112
  · by_cases h93 : k ≤ 93
    · by_cases h84 : k ≤ 84
      · exact witnesses_75_84 k hlo h84
      · exact witnesses_85_93 k (by omega) h93
    · by_cases h103 : k ≤ 103
      · exact witnesses_94_103 k (by omega) h103
      · exact witnesses_104_112 k (by omega) h112
  · by_cases h131 : k ≤ 131
    · by_cases h122 : k ≤ 122
      · exact witnesses_113_122 k (by omega) h122
      · exact witnesses_123_131 k (by omega) h131
    · by_cases h140 : k ≤ 140
      · exact witnesses_132_140 k (by omega) h140
      · exact witnesses_141_149 k (by omega) hhi

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d hl hu _ hm a ha hd
  exact False.elim (witness_excludes_dvd (pell_witness_in_range d hl hu hm) ha hd)
