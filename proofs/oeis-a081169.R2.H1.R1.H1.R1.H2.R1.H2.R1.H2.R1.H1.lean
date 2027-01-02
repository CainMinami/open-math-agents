import OMAReductions.R_oeis_a081169_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a081169.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Adapted from the proof of oeis-a081169.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1 (band 42000 < n <= 84000)
-- Credit: @charlesbreeze
-- Credit: @bear20252026 (statement, map and list of cycles)
-- Source: https://oeis.org/A081169
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/174909
-- Credit: GPT-6 (quantitative check on the 19 indicated residues)
-- Related proof for the other residue classes, using strict descent:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410554
/-!
Same certificate as the sibling band, now for 84000 < n <= 168000: every n in the band with
n % 256 one of the 19 residues reaches loopEntries within 400 steps and never exceeds 9675843500
(kernel `decide +kernel` on rows of 5 values of q = n / 256, in batches).
-/

open OMA.S_oeis_a081169
namespace OrbitBound81169B

def residues : List ℕ :=
  [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]

-- Stop at the first entry to a known cycle. Test the height separately
-- before each transition, so no arithmetic bound on later iterates is assumed.
private def visit : ℕ → ℕ → Bool
  | 0, x => loopEntries.contains x
  | t + 1, x => Nat.ble x 9675843500 &&
      ((Nat.ble x 272 && loopEntries.contains x) || visit t (tmap x))

def Good (t x : ℕ) : Prop :=
  (∃ k ≤ t, (tmap^[k]) x ∈ loopEntries) ∧ ∀ j : ℕ, (tmap^[j]) x ≤ 9675843500

private theorem inside {x : ℕ} (hx : loopEntries.contains x = true) (t : ℕ) : Good t x := by
  have hmem : x ∈ loopEntries := List.contains_iff_mem.mp hx
  have closed : loopEntries.all (fun i => decide (i ≤ 272 ∧ tmap i ∈ loopEntries)) = true := by
    decide +kernel
  have step (i : ℕ) (hi : i ∈ loopEntries) : i ≤ 272 ∧ tmap i ∈ loopEntries :=
    of_decide_eq_true (List.all_eq_true.mp closed _ hi)
  have stays (j : ℕ) : (tmap^[j]) x ∈ loopEntries := by
    induction j with
    | zero => exact hmem
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (step _ ih).2
  exact ⟨⟨0, Nat.zero_le _, hmem⟩, fun j => le_trans (step _ (stays j)).1 (by decide)⟩

private theorem sound (t x : ℕ) (h : visit t x = true) : Good t x := by
  induction t generalizing x with
  | zero => exact inside h 0
  | succ t ih =>
    rw [visit, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hx, h | h⟩
    · exact inside h.2 _
    obtain ⟨⟨k, hkt, hk⟩, b⟩ := ih (tmap x) h
    refine ⟨⟨k+1, Nat.succ_le_succ hkt, ?_⟩, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hk
    rintro (_ | j)
    · exact Nat.le_of_ble_eq_true hx
    · rw [Function.iterate_succ_apply]
      exact b j

private def row (q : ℕ) : Bool :=
  residues.all fun r =>
    let x := r + 256*q
    Nat.ble x 84000 || Nat.ble 168001 x || visit 400 x

private def Band (l u : ℕ) := ∀ q : ℕ, l ≤ q → q < u → row q = true

private theorem batch (l u : ℕ) (h : (List.range' l (u-l)).all row = true) : Band l u := by
  intro q hl hu
  exact List.all_eq_true.mp h q (List.mem_range'_1.mpr (by omega))

private theorem join {l m u : ℕ} (a : Band l m) (b : Band m u) : Band l u := by
  intro q hl hu
  rcases lt_or_ge q m with hm | hm
  · exact a q hl hm
  · exact b q hm hu

set_option maxRecDepth 80000 in
set_option maxHeartbeats 40000000 in
private theorem rows : Band 328 657 := by
  have r328 := batch 328 333 (by decide +kernel)
  have r333 := batch 333 338 (by decide +kernel)
  have r338 := batch 338 343 (by decide +kernel)
  have r343 := batch 343 348 (by decide +kernel)
  have r348 := batch 348 353 (by decide +kernel)
  have r353 := batch 353 358 (by decide +kernel)
  have r358 := batch 358 363 (by decide +kernel)
  have r363 := batch 363 368 (by decide +kernel)
  have r368 := batch 368 373 (by decide +kernel)
  have r373 := batch 373 378 (by decide +kernel)
  have r378 := batch 378 383 (by decide +kernel)
  have r383 := batch 383 388 (by decide +kernel)
  have r388 := batch 388 393 (by decide +kernel)
  have r393 := batch 393 398 (by decide +kernel)
  have r398 := batch 398 403 (by decide +kernel)
  have r403 := batch 403 408 (by decide +kernel)
  have r408 := batch 408 413 (by decide +kernel)
  have r413 := batch 413 418 (by decide +kernel)
  have r418 := batch 418 423 (by decide +kernel)
  have r423 := batch 423 428 (by decide +kernel)
  have r428 := batch 428 433 (by decide +kernel)
  have r433 := batch 433 438 (by decide +kernel)
  have r438 := batch 438 443 (by decide +kernel)
  have r443 := batch 443 448 (by decide +kernel)
  have r448 := batch 448 453 (by decide +kernel)
  have r453 := batch 453 458 (by decide +kernel)
  have r458 := batch 458 463 (by decide +kernel)
  have r463 := batch 463 468 (by decide +kernel)
  have r468 := batch 468 473 (by decide +kernel)
  have r473 := batch 473 478 (by decide +kernel)
  have r478 := batch 478 483 (by decide +kernel)
  have r483 := batch 483 488 (by decide +kernel)
  have r488 := batch 488 493 (by decide +kernel)
  have r493 := batch 493 498 (by decide +kernel)
  have r498 := batch 498 503 (by decide +kernel)
  have r503 := batch 503 508 (by decide +kernel)
  have r508 := batch 508 513 (by decide +kernel)
  have r513 := batch 513 518 (by decide +kernel)
  have r518 := batch 518 523 (by decide +kernel)
  have r523 := batch 523 528 (by decide +kernel)
  have r528 := batch 528 533 (by decide +kernel)
  have r533 := batch 533 538 (by decide +kernel)
  have r538 := batch 538 543 (by decide +kernel)
  have r543 := batch 543 548 (by decide +kernel)
  have r548 := batch 548 553 (by decide +kernel)
  have r553 := batch 553 558 (by decide +kernel)
  have r558 := batch 558 563 (by decide +kernel)
  have r563 := batch 563 568 (by decide +kernel)
  have r568 := batch 568 573 (by decide +kernel)
  have r573 := batch 573 578 (by decide +kernel)
  have r578 := batch 578 583 (by decide +kernel)
  have r583 := batch 583 588 (by decide +kernel)
  have r588 := batch 588 593 (by decide +kernel)
  have r593 := batch 593 598 (by decide +kernel)
  have r598 := batch 598 603 (by decide +kernel)
  have r603 := batch 603 608 (by decide +kernel)
  have r608 := batch 608 613 (by decide +kernel)
  have r613 := batch 613 618 (by decide +kernel)
  have r618 := batch 618 623 (by decide +kernel)
  have r623 := batch 623 628 (by decide +kernel)
  have r628 := batch 628 633 (by decide +kernel)
  have r633 := batch 633 638 (by decide +kernel)
  have r638 := batch 638 643 (by decide +kernel)
  have r643 := batch 643 648 (by decide +kernel)
  have r648 := batch 648 653 (by decide +kernel)
  have r653 := batch 653 657 (by decide +kernel)
  exact join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join r328 r333) r338) r343) r348) r353) r358) r363) r368) r373) r378) r383) r388) r393) r398) r403) r408) r413) r418) r423) r428) r433) r438) r443) r448) r453) r458) r463) r468) r473) r478) r483) r488) r493) r498) r503) r508) r513) r518) r523) r528) r533) r538) r543) r548) r553) r558) r563) r568) r573) r578) r583) r588) r593) r598) r603) r608) r613) r618) r623) r628) r633) r638) r643) r648) r653

theorem height_and_time (n : ℕ) (hl : 84000 < n) (hu : n ≤ 168000)
    (hr : n % 256 ∈ residues) : Good 400 n := by
  have h := rows (n/256) (by omega) (by omega)
  unfold row at h
  have hx := List.all_eq_true.mp h _ hr
  dsimp only at hx
  rw [Nat.mod_add_div, Bool.or_eq_true, Bool.or_eq_true] at hx
  rcases hx with (h | h) | h
  · exact False.elim (not_le_of_gt hl (Nat.le_of_ble_eq_true h))
  · have := Nat.le_of_ble_eq_true h
    omega
  exact sound 400 n h

end OrbitBound81169B

theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  exact ⟨9675843500, (OrbitBound81169B.height_and_time n hl hu hr).2⟩
