import OMAReductions.R_oeis_a002450_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Below `262144` the residue condition says that `n` itself lies in the listed set, and only
10 listed values fall in `(1204, 2408]`. For each of them an explicit number of Collatz
steps brings the trajectory below its start; the table `stop` records these stopping times
and one kernel check covers the whole list.
-/

open OMA.S_oeis_a002450

/-- Stopping time of each listed value in `(1204, 2408]`. -/
private def stop (m : ℕ) : ℕ :=
  if m = 1439 then 32 else if m = 1471 then 50 else if m = 1487 then 39 else if m = 1695 then 52 else if m = 1743 then 57 else if m = 1951 then 42 else if m = 1959 then 42 else if m = 2207 then 44 else if m = 2215 then 70 else if m = 2255 then 32 else 0

private theorem band : ∀ m ∈ ([159, 167, 223, 447, 667, 671, 703, 927, 959, 1439, 1471, 1487, 1695, 1743, 1951, 1959, 2207, 2215, 2255, 2463, 2511, 2715, 2751, 3007, 3231, 3279, 3519, 3739, 3751, 3791, 3999, 16551, 16607, 16799, 17051, 17087, 17343, 17823, 17855, 17871, 18075, 18127, 18335, 18591, 18599, 18847, 18879, 19103, 19391, 19615, 19647, 19903, 20123, 20135, 20159, 20175, 20415, 32927, 32935, 32991, 33215, 33435, 33439, 33471, 33727, 33951, 34207, 34239, 34459, 34463, 34511, 34719, 34727, 34975, 34983, 35263, 35483, 35519, 35775, 35999, 36007, 36031, 36047, 36255, 36287, 36303, 36507, 36559, 36767, 49319, 49375, 49819, 49823, 49855, 50079, 50111, 50335, 50591, 50623, 50639, 51111, 51359, 51367, 51615, 51647, 51879, 51919, 52135, 52159, 52383, 52639, 52671, 52891, 52895, 52903, 52943, 53151, 65703] : List ℕ),
    1204 < m → m ≤ 2408 → collatz^[stop m] m < m := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hmem
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at hmem
  exact ⟨stop n, band n hmem hlo hhi⟩
