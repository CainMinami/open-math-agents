import OMAReductions.R_OeisA77408_conjecture_R2_H3_R1_H2_R1

namespace A77408Upper

open OeisA77408

private def hasCarry3 (ds : List ℕ) : Bool :=
  let rev := ds.reverse
  (List.range ds.length).any fun i => decide (3 ≤ ds.getD i 0 + rev.getD i 0)

private def checkFrom : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur =>
    let ds := Nat.digits 3 cur
    let nxt := cur + Nat.ofDigits 3 ds.reverse
    let ds2 := Nat.digits 3 nxt
    (if ds2.length == ds.length then hasCarry3 ds else true) && checkFrom k nxt

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem checkFrom_true : checkFrom 601 103 = true := by
  decide +kernel

private theorem checkFrom_sound :
    ∀ (steps k : ℕ),
      checkFrom steps (a k) = true →
      ∀ (j : ℕ), j < steps →
        (Nat.digits 3 (a (k + j + 1))).length = (Nat.digits 3 (a (k + j))).length →
        ∃ i < (Nat.digits 3 (a (k + j))).length,
          3 ≤ (Nat.digits 3 (a (k + j))).getD i 0 +
            (Nat.digits 3 (a (k + j))).reverse.getD i 0 := by
  intro steps
  induction steps with
  | zero => intro _ _ j hj; omega
  | succ s ih =>
    intro k hchk j hj hlen
    unfold checkFrom at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrest⟩ := hchk
    have hnxt : a (k + 1) = a k + Nat.ofDigits 3 (Nat.digits 3 (a k)).reverse := rfl
    cases j with
    | zero =>
      simp only [add_zero] at hlen ⊢
      rw [← hnxt] at hok
      have hbeq : ((Nat.digits 3 (a (k + 1))).length == (Nat.digits 3 (a k)).length) = true :=
        beq_iff_eq.mpr hlen
      simp only [hbeq, ↓reduceIte] at hok
      unfold hasCarry3 at hok
      rw [List.any_eq_true] at hok
      obtain ⟨i, hi_mem, hi_ok⟩ := hok
      exact ⟨i, List.mem_range.mp hi_mem, decide_eq_true_eq.mp hi_ok⟩
    | succ j' =>
      rw [← hnxt] at hrest
      have hres := ih (k + 1) hrest j' (by omega)
        (by rwa [show k + 1 + j' = k + (j' + 1) by omega])
      simpa [show k + 1 + j' = k + (j' + 1) by omega] using hres

end A77408Upper

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro n _ hhi hlen
  have h := A77408Upper.checkFrom_sound 601 0
    A77408Upper.checkFrom_true n (by omega) (by simpa using hlen)
  simpa using h
