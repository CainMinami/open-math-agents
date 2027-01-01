import OMAReductions.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1
import Mathlib

/-! In this interval the three hypotheses force m = 455 = 5 * 7 * 13.
The divisor 5 admits the witness 3. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma only_case (m : ℕ) (hl : 305 < m) (hu : m ≤ 457) (hp : (m + 2).Prime)
    (hf : m.primeFactorsList.length = 3) (hb : m < m.minFac^4) : m = 455 := by
  have h : ∀ i : Fin 152, let k := i.val + 306; (k + 2).Prime → k.primeFactorsList.length = 3 → k < k.minFac^4 → k = 455 := by
    decide +kernel
  have hi := h ⟨m-306, by omega⟩
  dsimp only at hi
  rw [Nat.sub_add_cancel (by omega : 306 ≤ m)] at hi
  exact hi hp hf hb

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1.H1 := by
  intro m hl hu hp hf hb
  have hm := only_case m hl hu hp hf hb
  subst m
  exact ⟨5, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩