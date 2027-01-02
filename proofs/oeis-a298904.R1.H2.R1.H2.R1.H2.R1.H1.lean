import OMAReductions.R_oeis_a298904_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from the merged proof of oeis-a298904.R1.H1.R1.H2.R1.H1
-- by @jmillertasirio: https://github.com/lefttosolve2/open-math-agents/pull/370165
-- That proof itself names:
--   Source: https://oeis.org/A298904
--   Credit: @PythonProgrammer77

/-!
# A298904: primes p with 600 < p <= 1200

The 172 primes in `nodes` are closed under q |-> prime factors of 2q - 1,
and every prime p with 600 < p <= 1200 is one of them (kernel-checked).
So every q reachable from such a p lies in `nodes`, hence q <= 4273.

Adapted from the closed-set argument of @PythonProgrammer77's proof in
proofs/oeis-a298904.R1.H1.R1.H1.R1.H1.lean (the p <= 300 step); the node
list here is new, for 600 < p <= 1200. Statement: Sudharsan Rajendiran,
https://oeis.org/A298904.
-/

namespace ReachBound
open OMA.S_oeis_a298904

private def nodes : List ℕ :=
  [  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 151, 157, 163, 167, 179, 191, 193, 197, 211, 229, 233, 251, 257, 269, 277,
  283, 293, 307, 311, 313, 353, 421, 431, 439, 449, 457, 461, 463, 467, 479, 547,
  571, 587, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677,
  683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907,
  911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117,
  1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1237, 1321, 1381, 1453, 1621,
  1657, 1709, 1753, 1873, 1933, 1993, 2017, 2137, 2341, 2473, 3313, 4273]

set_option maxRecDepth 16384 in
private theorem start : ∀ x ∈ List.range 1201, 600 < x → Nat.Prime x → x ∈ nodes := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem closed : ∀ x ∈ nodes, 0 < x ∧
    ∀ r ∈ (2*x-1).primeFactorsList, r ∈ nodes := by decide +kernel

set_option maxRecDepth 16384 in
private theorem maxle : ∀ x ∈ nodes, x ≤ 4273 := by decide

private theorem invariant {p q : ℕ} (hlo : 600 < p) (hu : p ≤ 1200) (hp : p.Prime)
    (hr : q ∈ Reach p) : q ∈ nodes := by
  have hstart := start p (List.mem_range.mpr (by omega)) hlo hp
  change Relation.ReflTransGen Step p q at hr
  induction hr with
  | refl => exact hstart
  | @tail x y _ step ih =>
    obtain ⟨hx, hs⟩ := closed x ih
    exact hs y (Nat.mem_primeFactorsList'.mpr ⟨step.1, step.2, by omega⟩)

end ReachBound

theorem OMA.solution : OMA.R_oeis_a298904_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hu hp
  refine ⟨4273, fun q hq _ _ _ => ?_⟩
  exact ReachBound.maxle q (ReachBound.invariant hlo hu hp hq)
