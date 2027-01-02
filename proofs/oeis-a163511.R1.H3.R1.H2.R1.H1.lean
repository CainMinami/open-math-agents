import OMAReductions.R_oeis_a163511_R1_H3_R1_H2_R1

-- Step oeis-a163511.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a163511.R1.H3.R1.H2.R1
-- Credit: @damred


-- The two residue conditions leave only 1048935 and 1049409.
-- In both fifth powers the ten-bit window starting at bit 6 is forbidden.
private def residues : List ℕ :=
  [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,
    595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023]

private def blocks : List ℕ :=
  [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,
    263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem excluded : (List.range' 1048576 1001).all (fun n =>
    !([19,25,28].contains (n % 31)) || !(residues.contains (n % 1024)) ||
      [0,1,2,3,4].all (fun d => blocks.all fun q =>
        (n^5 / 2^6) % 1024 != (2^d * q) % 1024)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a163511_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi _ h31 h1024 _ windows
  have hn : n ∈ List.range' 1048576 1001 :=
    List.mem_range'.mpr ⟨n-1048576, by omega, by omega⟩
  have h := List.all_eq_true.mp excluded n hn
  change n % 1024 ∈ residues at h1024
  simp only [List.contains_iff_mem.mpr h31, List.contains_iff_mem.mpr h1024,
    Bool.not_true, Bool.false_or] at h
  obtain ⟨d, hd, q, hq, eq⟩ := windows 6
  have ne := List.all_eq_true.mp (List.all_eq_true.mp h d hd) q hq
  exact False.elim ((bne_iff_ne.mp ne) eq)
