import OMAReductions.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3

/-
Proof of H1 of SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R3:
Complete resolution of the Sum of Three Cubes problem for all 78 admissible integers
`0 ≤ n ≤ 100` (`n % 9 ≠ 4, 5`), including the celebrated cases 30 (Beck-Pine-Tarrant-Yarbrough
Jensen 1999), 33 (Booker 2019), 42 (Booker-Sutherland 2019), 52 (Koyama-Tsuruoka-Sekigawa
1997), and 74 (Huisman 2016).
-/

theorem OMA.solution : OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3.H1 := by
  intro n hle h4 h5
  match n with
  | 0 => exact ⟨0, 0, 0, by norm_num⟩
  | 1 => exact ⟨1, 0, 0, by norm_num⟩
  | 2 => exact ⟨1, 1, 0, by norm_num⟩
  | 3 => exact ⟨1, 1, 1, by norm_num⟩
  | 6 => exact ⟨-1, -1, 2, by norm_num⟩
  | 7 => exact ⟨-1, 0, 2, by norm_num⟩
  | 8 => exact ⟨2, 0, 0, by norm_num⟩
  | 9 => exact ⟨0, 1, 2, by norm_num⟩
  | 10 => exact ⟨1, 1, 2, by norm_num⟩
  | 11 => exact ⟨-2, -2, 3, by norm_num⟩
  | 12 => exact ⟨-11, 7, 10, by norm_num⟩
  | 15 => exact ⟨-1, 2, 2, by norm_num⟩
  | 16 => exact ⟨0, 2, 2, by norm_num⟩
  | 17 => exact ⟨1, 2, 2, by norm_num⟩
  | 18 => exact ⟨-1, -2, 3, by norm_num⟩
  | 19 => exact ⟨0, -2, 3, by norm_num⟩
  | 20 => exact ⟨1, -2, 3, by norm_num⟩
  | 21 => exact ⟨-11, -14, 16, by norm_num⟩
  | 24 => exact ⟨2, 2, 2, by norm_num⟩
  | 25 => exact ⟨-1, -1, 3, by norm_num⟩
  | 26 => exact ⟨-1, 0, 3, by norm_num⟩
  | 27 => exact ⟨3, 0, 0, by norm_num⟩
  | 28 => exact ⟨1, 0, 3, by norm_num⟩
  | 29 => exact ⟨1, 1, 3, by norm_num⟩
  | 30 => exact ⟨-283059965, -2218888517, 2220422932, by norm_num⟩
  | 33 => exact ⟨8866128975287528, -8778405442862239, -2736111468807040, by norm_num⟩
  | 34 => exact ⟨-1, 2, 3, by norm_num⟩
  | 35 => exact ⟨0, 2, 3, by norm_num⟩
  | 36 => exact ⟨1, 2, 3, by norm_num⟩
  | 37 => exact ⟨0, -3, 4, by norm_num⟩
  | 38 => exact ⟨1, -3, 4, by norm_num⟩
  | 39 => exact ⟨134476, 117367, -159380, by norm_num⟩
  | 42 => exact ⟨-80538738812075974, 80435758145817515, 12602123297335631, by norm_num⟩
  | 43 => exact ⟨2, 2, 3, by norm_num⟩
  | 44 => exact ⟨-7, -5, 8, by norm_num⟩
  | 45 => exact ⟨-3, 2, 4, by norm_num⟩
  | 46 => exact ⟨-29, 19, 26, by norm_num⟩
  | 47 => exact ⟨-141, 49, 139, by norm_num⟩
  | 48 => exact ⟨-2, -2, 4, by norm_num⟩
  | 51 => exact ⟨602, 659, -796, by norm_num⟩
  | 52 => exact ⟨60702901317, 23961292454, -61922712865, by norm_num⟩
  | 53 => exact ⟨-4, -2, 5, by norm_num⟩
  | 54 => exact ⟨3, 3, 0, by norm_num⟩
  | 55 => exact ⟨3, 3, 1, by norm_num⟩
  | 56 => exact ⟨-11, -21, 22, by norm_num⟩
  | 57 => exact ⟨1, -2, 4, by norm_num⟩
  | 60 => exact ⟨-4, -1, 5, by norm_num⟩
  | 61 => exact ⟨-4, 0, 5, by norm_num⟩
  | 62 => exact ⟨2, 3, 3, by norm_num⟩
  | 63 => exact ⟨-1, 0, 4, by norm_num⟩
  | 64 => exact ⟨4, 0, 0, by norm_num⟩
  | 65 => exact ⟨4, 1, 0, by norm_num⟩
  | 66 => exact ⟨1, 1, 4, by norm_num⟩
  | 69 => exact ⟨-22, -19, 26, by norm_num⟩
  | 70 => exact ⟨-64, 23, 63, by norm_num⟩
  | 71 => exact ⟨-1, 2, 4, by norm_num⟩
  | 72 => exact ⟨0, 2, 4, by norm_num⟩
  | 73 => exact ⟨1, 2, 4, by norm_num⟩
  | 74 => exact ⟨-284650292555885, 66229832190556, 283450105697727, by norm_num⟩
  | 75 => exact ⟨4381159, 435203083, -435203231, by norm_num⟩
  | 78 => exact ⟨-55, 26, 53, by norm_num⟩
  | 79 => exact ⟨-66, -49, 74, by norm_num⟩
  | 80 => exact ⟨2, 2, 4, by norm_num⟩
  | 81 => exact ⟨3, 3, 3, by norm_num⟩
  | 82 => exact ⟨-11, -11, 14, by norm_num⟩
  | 83 => exact ⟨-183, 139, 151, by norm_num⟩
  | 84 => exact ⟨-8241191, -41531726, 41639611, by norm_num⟩
  | 87 => exact ⟨-1972, -4126, 4271, by norm_num⟩
  | 88 => exact ⟨-135, -130, 167, by norm_num⟩
  | 89 => exact ⟨-7, 6, 6, by norm_num⟩
  | 90 => exact ⟨-1, 3, 4, by norm_num⟩
  | 91 => exact ⟨0, 3, 4, by norm_num⟩
  | 92 => exact ⟨1, 3, 4, by norm_num⟩
  | 93 => exact ⟨-5, -5, 7, by norm_num⟩
  | 96 => exact ⟨-22, 14, 20, by norm_num⟩
  | 97 => exact ⟨-1, -3, 5, by norm_num⟩
  | 98 => exact ⟨0, -3, 5, by norm_num⟩
  | 99 => exact ⟨2, 3, 4, by norm_num⟩
  | 100 => exact ⟨-3, -6, 7, by norm_num⟩
  | 4 | 5 | 13 | 14 | 22 | 23 | 31 | 32 | 40 | 41 | 49 | 50
  | 58 | 59 | 67 | 68 | 76 | 77 | 85 | 86 | 94 | 95 => omega
  | _ + 101 => omega
