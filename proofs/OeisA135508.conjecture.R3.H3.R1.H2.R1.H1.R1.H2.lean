import OMAReductions.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Every eligible m here has a factor of 5 or 11. These two
divisors have witnesses 3 and 53 respectively. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma small_factor (m : ℕ) (hl : 457 < m) (hu : m ≤ 610) (hp : (m + 2).Prime)
    (hf : m.primeFactorsList.length = 3) (hb : m < m.minFac^4) : 5 ∣ m ∨ 11 ∣ m := by
  have h : ∀ i : Fin 153, let k := i.val + 458; (k + 2).Prime → k.primeFactorsList.length = 3 → k < k.minFac^4 → 5 ∣ k ∨ 11 ∣ k := by
    decide +kernel
  have hi := h ⟨m-458, by omega⟩
  dsimp only at hi
  rw [Nat.sub_add_cancel (by omega : 458 ≤ m)] at hi
  exact hi hp hf hb

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro m hl hu hp hf hb
  rcases small_factor m hl hu hp hf hb with h | h
  · exact ⟨5, 3, by decide, h, by decide, by omega, by decide, by decide⟩
  · exact ⟨11, 53, by decide, h, by decide, by omega, by decide, by decide⟩