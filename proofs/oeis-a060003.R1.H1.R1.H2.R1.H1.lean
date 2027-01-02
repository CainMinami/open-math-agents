import OMAReductions.R_oeis_a060003_R1_H1_R1_H2_R1

-- Step oeis-a060003.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a060003.R1.H1.R1.H2.R1
-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A060003 (Robert G. Wilson v)
-- Each odd candidate 2r+1 has an explicit representation with positive k.
-- Only this interval is covered, without assuming the conjecture beyond it.

namespace SternInterval

open OMA.S_oeis_a060003

private theorem block150 (r : ℕ) (hl : 150 ≤ r) (hu : r < 165) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨293, 2, by norm_num, by decide, rfl⟩
  · exact ⟨271, 4, by norm_num, by decide, rfl⟩
  · exact ⟨233, 6, by norm_num, by decide, rfl⟩
  · exact ⟨257, 5, by norm_num, by decide, rfl⟩
  · exact ⟨307, 1, by norm_num, by decide, rfl⟩
  · exact ⟨293, 3, by norm_num, by decide, rfl⟩
  · exact ⟨311, 1, by norm_num, by decide, rfl⟩
  · exact ⟨313, 1, by norm_num, by decide, rfl⟩
  · exact ⟨29, 12, by norm_num, by decide, rfl⟩
  · exact ⟨317, 1, by norm_num, by decide, rfl⟩
  · exact ⟨313, 2, by norm_num, by decide, rfl⟩
  · exact ⟨251, 6, by norm_num, by decide, rfl⟩
  · exact ⟨317, 2, by norm_num, by decide, rfl⟩
  · exact ⟨277, 5, by norm_num, by decide, rfl⟩
  · exact ⟨311, 3, by norm_num, by decide, rfl⟩

private theorem block165 (r : ℕ) (hl : 165 ≤ r) (hu : r < 180) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨313, 3, by norm_num, by decide, rfl⟩
  · exact ⟨331, 1, by norm_num, by decide, rfl⟩
  · exact ⟨317, 3, by norm_num, by decide, rfl⟩
  · exact ⟨239, 7, by norm_num, by decide, rfl⟩
  · exact ⟨337, 1, by norm_num, by decide, rfl⟩
  · exact ⟨269, 6, by norm_num, by decide, rfl⟩
  · exact ⟨311, 4, by norm_num, by decide, rfl⟩
  · exact ⟨337, 2, by norm_num, by decide, rfl⟩
  · exact ⟨59, 12, by norm_num, by decide, rfl⟩
  · exact ⟨347, 1, by norm_num, by decide, rfl⟩
  · exact ⟨349, 1, by norm_num, by decide, rfl⟩
  · exact ⟨281, 6, by norm_num, by decide, rfl⟩
  · exact ⟨353, 1, by norm_num, by decide, rfl⟩
  · exact ⟨349, 2, by norm_num, by decide, rfl⟩
  · exact ⟨197, 9, by norm_num, by decide, rfl⟩

private theorem block180 (r : ℕ) (hl : 180 ≤ r) (hu : r < 195) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨359, 1, by norm_num, by decide, rfl⟩
  · exact ⟨331, 4, by norm_num, by decide, rfl⟩
  · exact ⟨347, 3, by norm_num, by decide, rfl⟩
  · exact ⟨359, 2, by norm_num, by decide, rfl⟩
  · exact ⟨367, 1, by norm_num, by decide, rfl⟩
  · exact ⟨353, 3, by norm_num, by decide, rfl⟩
  · exact ⟨211, 9, by norm_num, by decide, rfl⟩
  · exact ⟨373, 1, by norm_num, by decide, rfl⟩
  · exact ⟨359, 3, by norm_num, by decide, rfl⟩
  · exact ⟨347, 4, by norm_num, by decide, rfl⟩
  · exact ⟨379, 1, by norm_num, by decide, rfl⟩
  · exact ⟨311, 6, by norm_num, by decide, rfl⟩
  · exact ⟨383, 1, by norm_num, by decide, rfl⟩
  · exact ⟨379, 2, by norm_num, by decide, rfl⟩
  · exact ⟨317, 6, by norm_num, by decide, rfl⟩

private theorem block195 (r : ℕ) (hl : 195 ≤ r) (hu : r < 210) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨389, 1, by norm_num, by decide, rfl⟩
  · exact ⟨193, 10, by norm_num, by decide, rfl⟩
  · exact ⟨233, 9, by norm_num, by decide, rfl⟩
  · exact ⟨389, 2, by norm_num, by decide, rfl⟩
  · exact ⟨397, 1, by norm_num, by decide, rfl⟩
  · exact ⟨383, 3, by norm_num, by decide, rfl⟩
  · exact ⟨401, 1, by norm_num, by decide, rfl⟩
  · exact ⟨397, 2, by norm_num, by decide, rfl⟩
  · exact ⟨389, 3, by norm_num, by decide, rfl⟩
  · exact ⟨401, 2, by norm_num, by decide, rfl⟩
  · exact ⟨409, 1, by norm_num, by decide, rfl⟩
  · exact ⟨251, 9, by norm_num, by decide, rfl⟩
  · exact ⟨397, 3, by norm_num, by decide, rfl⟩
  · exact ⟨409, 2, by norm_num, by decide, rfl⟩
  · exact ⟨401, 3, by norm_num, by decide, rfl⟩

private theorem block210 (r : ℕ) (hl : 210 ≤ r) (hu : r < 225) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨419, 1, by norm_num, by decide, rfl⟩
  · exact ⟨421, 1, by norm_num, by decide, rfl⟩
  · exact ⟨353, 6, by norm_num, by decide, rfl⟩
  · exact ⟨419, 2, by norm_num, by decide, rfl⟩
  · exact ⟨421, 2, by norm_num, by decide, rfl⟩
  · exact ⟨359, 6, by norm_num, by decide, rfl⟩
  · exact ⟨431, 1, by norm_num, by decide, rfl⟩
  · exact ⟨433, 1, by norm_num, by decide, rfl⟩
  · exact ⟨419, 3, by norm_num, by decide, rfl⟩
  · exact ⟨431, 2, by norm_num, by decide, rfl⟩
  · exact ⟨439, 1, by norm_num, by decide, rfl⟩
  · exact ⟨281, 9, by norm_num, by decide, rfl⟩
  · exact ⟨443, 1, by norm_num, by decide, rfl⟩
  · exact ⟨439, 2, by norm_num, by decide, rfl⟩
  · exact ⟨431, 3, by norm_num, by decide, rfl⟩

private theorem block225 (r : ℕ) (hl : 225 ≤ r) (hu : r < 240) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨449, 1, by norm_num, by decide, rfl⟩
  · exact ⟨421, 4, by norm_num, by decide, rfl⟩
  · exact ⟨383, 6, by norm_num, by decide, rfl⟩
  · exact ⟨449, 2, by norm_num, by decide, rfl⟩
  · exact ⟨457, 1, by norm_num, by decide, rfl⟩
  · exact ⟨443, 3, by norm_num, by decide, rfl⟩
  · exact ⟨461, 1, by norm_num, by decide, rfl⟩
  · exact ⟨463, 1, by norm_num, by decide, rfl⟩
  · exact ⟨449, 3, by norm_num, by decide, rfl⟩
  · exact ⟨467, 1, by norm_num, by decide, rfl⟩
  · exact ⟨463, 2, by norm_num, by decide, rfl⟩
  · exact ⟨401, 6, by norm_num, by decide, rfl⟩
  · exact ⟨467, 2, by norm_num, by decide, rfl⟩
  · exact ⟨379, 7, by norm_num, by decide, rfl⟩
  · exact ⟨461, 3, by norm_num, by decide, rfl⟩

private theorem block240 (r : ℕ) (hl : 240 ≤ r) (hu : r < 255) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨479, 1, by norm_num, by decide, rfl⟩
  · exact ⟨433, 5, by norm_num, by decide, rfl⟩
  · exact ⟨467, 3, by norm_num, by decide, rfl⟩
  · exact ⟨479, 2, by norm_num, by decide, rfl⟩
  · exact ⟨487, 1, by norm_num, by decide, rfl⟩
  · exact ⟨419, 6, by norm_num, by decide, rfl⟩
  · exact ⟨491, 1, by norm_num, by decide, rfl⟩
  · exact ⟨487, 2, by norm_num, by decide, rfl⟩
  · exact ⟨479, 3, by norm_num, by decide, rfl⟩
  · exact ⟨491, 2, by norm_num, by decide, rfl⟩
  · exact ⟨499, 1, by norm_num, by decide, rfl⟩
  · exact ⟨431, 6, by norm_num, by decide, rfl⟩
  · exact ⟨503, 1, by norm_num, by decide, rfl⟩
  · exact ⟨499, 2, by norm_num, by decide, rfl⟩
  · exact ⟨491, 3, by norm_num, by decide, rfl⟩

private theorem block255 (r : ℕ) (hl : 255 ≤ r) (hu : r < 270) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨509, 1, by norm_num, by decide, rfl⟩
  · exact ⟨463, 5, by norm_num, by decide, rfl⟩
  · exact ⟨443, 6, by norm_num, by decide, rfl⟩
  · exact ⟨509, 2, by norm_num, by decide, rfl⟩
  · exact ⟨487, 4, by norm_num, by decide, rfl⟩
  · exact ⟨503, 3, by norm_num, by decide, rfl⟩
  · exact ⟨521, 1, by norm_num, by decide, rfl⟩
  · exact ⟨523, 1, by norm_num, by decide, rfl⟩
  · exact ⟨509, 3, by norm_num, by decide, rfl⟩
  · exact ⟨521, 2, by norm_num, by decide, rfl⟩
  · exact ⟨523, 2, by norm_num, by decide, rfl⟩
  · exact ⟨461, 6, by norm_num, by decide, rfl⟩
  · exact ⟨503, 4, by norm_num, by decide, rfl⟩
  · exact ⟨487, 5, by norm_num, by decide, rfl⟩
  · exact ⟨521, 3, by norm_num, by decide, rfl⟩

private theorem block270 (r : ℕ) (hl : 270 ≤ r) (hu : r < 285) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨523, 3, by norm_num, by decide, rfl⟩
  · exact ⟨541, 1, by norm_num, by decide, rfl⟩
  · exact ⟨383, 9, by norm_num, by decide, rfl⟩
  · exact ⟨449, 7, by norm_num, by decide, rfl⟩
  · exact ⟨547, 1, by norm_num, by decide, rfl⟩
  · exact ⟨479, 6, by norm_num, by decide, rfl⟩
  · exact ⟨521, 4, by norm_num, by decide, rfl⟩
  · exact ⟨547, 2, by norm_num, by decide, rfl⟩
  · exact ⟨269, 12, by norm_num, by decide, rfl⟩
  · exact ⟨557, 1, by norm_num, by decide, rfl⟩
  · exact ⟨463, 7, by norm_num, by decide, rfl⟩
  · exact ⟨491, 6, by norm_num, by decide, rfl⟩
  · exact ⟨563, 1, by norm_num, by decide, rfl⟩
  · exact ⟨439, 8, by norm_num, by decide, rfl⟩
  · exact ⟨281, 12, by norm_num, by decide, rfl⟩

private theorem block285 (r : ℕ) (hl : 285 ≤ r) (hu : r < 300) :
    Rep (2 * r + 1) := by
  interval_cases r
  · exact ⟨569, 1, by norm_num, by decide, rfl⟩
  · exact ⟨571, 1, by norm_num, by decide, rfl⟩
  · exact ⟨557, 3, by norm_num, by decide, rfl⟩
  · exact ⟨569, 2, by norm_num, by decide, rfl⟩
  · exact ⟨577, 1, by norm_num, by decide, rfl⟩
  · exact ⟨563, 3, by norm_num, by decide, rfl⟩
  · exact ⟨421, 9, by norm_num, by decide, rfl⟩
  · exact ⟨577, 2, by norm_num, by decide, rfl⟩
  · exact ⟨569, 3, by norm_num, by decide, rfl⟩
  · exact ⟨587, 1, by norm_num, by decide, rfl⟩
  · exact ⟨541, 5, by norm_num, by decide, rfl⟩
  · exact ⟨521, 6, by norm_num, by decide, rfl⟩
  · exact ⟨593, 1, by norm_num, by decide, rfl⟩
  · exact ⟨547, 5, by norm_num, by decide, rfl⟩
  · exact ⟨311, 12, by norm_num, by decide, rfl⟩

end SternInterval

open SternInterval

theorem OMA.solution : OMA.R_oeis_a060003_R1_H1_R1_H2_R1.H1 := by
  rintro n lo hi ⟨⟨r, rfl⟩, h⟩
  exfalso
  apply h
  by_cases u150 : r < 165
  · exact block150 r (by omega) u150
  by_cases u165 : r < 180
  · exact block165 r (by omega) u165
  by_cases u180 : r < 195
  · exact block180 r (by omega) u180
  by_cases u195 : r < 210
  · exact block195 r (by omega) u195
  by_cases u210 : r < 225
  · exact block210 r (by omega) u210
  by_cases u225 : r < 240
  · exact block225 r (by omega) u225
  by_cases u240 : r < 255
  · exact block240 r (by omega) u240
  by_cases u255 : r < 270
  · exact block255 r (by omega) u255
  by_cases u270 : r < 285
  · exact block270 r (by omega) u270
  exact block285 r (by omega) (by omega)
