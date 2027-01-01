import OMAReductions.R_oeis_a054978_R1_H1_R2
import Mathlib

namespace LuckyBlocks

variable (f : ℕ → ℕ → ℕ) (recf : ∀ r i, f (r+1) i =
  Int.natAbs ((f r (i+1) : ℤ) - f r i))

include recf in
lemma maximum (r i d M : ℕ) (h : ∀ j ≤ d, f r (i+j) ≤ M) :
    f (r+d) i ≤ M ∧ (f (r+d) i = M →
      (∀ j ≤ d, f r (i+j) = 0 ∨ f r (i+j) = M) ∧
      ∃ j ≤ d, f r (i+j) = M) := by
  induction d generalizing r with
  | zero =>
    refine ⟨h 0 le_rfl, fun he => ⟨?_,0,le_rfl,he⟩⟩
    intro j hj
    rw [show j = 0 by omega]
    exact Or.inr he
  | succ d ih =>
    have next (j : ℕ) (hj : j ≤ d) : f (r+1) (i+j) ≤ M := by
      rw [recf, Nat.add_assoc]
      have := h j (by omega)
      have := h (j+1) (by omega)
      omega
    rw [show r + (d+1) = r+1+d by omega]
    obtain ⟨le, eq⟩ := ih (r+1) next
    refine ⟨le, fun he => ?_⟩
    obtain ⟨binary, k, hk, heq⟩ := eq he
    rw [recf, Nat.add_assoc] at heq
    have hm := h k (by omega)
    have hn := h (k+1) (by omega)
    have link (j : ℕ) (hj : j ≤ d) :
        (f r (i+j) = 0 ∨ f r (i+j) = M) ↔
        (f r (i+(j+1)) = 0 ∨ f r (i+(j+1)) = M) := by
      have hb := binary j hj
      rw [recf, Nat.add_assoc] at hb
      have := h j (by omega)
      have := h (j+1) (by omega)
      omega
    have same (j : ℕ) (hj : j ≤ d+1) :
        (f r (i+j) = 0 ∨ f r (i+j) = M) ↔ (f r i = 0 ∨ f r i = M) := by
      induction j with
      | zero => rfl
      | succ j ih => exact (link j (by omega)).symm.trans (ih (by omega))
    refine ⟨fun j hj => (same j hj).mpr ((same k (by omega)).mp (by omega)), ?_⟩
    by_cases e : f r (i+k) = M
    · exact ⟨k, by omega, e⟩
    · exact ⟨k+1, by omega, by omega⟩

end LuckyBlocks

theorem OMA.solution : OMA.R_oeis_a054978_R1_H1_R2.H1 := by
  intro f recf even N b d hbd init blocks
  have stage (t : ℕ) (ht : t ≤ b) :
      ∀ i, t*d+i ≤ N → f (t*d) i ≤ 2*(b-t+1) := by
    induction t with
    | zero => simpa using init
    | succ t ih =>
      intro i hi
      have hb : t < b := ht
      let M := 2*(b-t+1)
      have hM : 2 < M := by unfold M; omega
      have input (j : ℕ) (hj : j ≤ d) : f (t*d) (i+j) ≤ M := by
        apply ih (by omega)
        rw [Nat.succ_mul] at hi
        omega
      have h := LuckyBlocks.maximum f recf (t*d) i d M input
      rw [← Nat.succ_mul] at h
      have drop : f ((t+1)*d) i ≠ M := by
        intro he
        obtain ⟨ha,j,hj,heq⟩ := h.2 he
        exact blocks t hb i hi M hM ha j hj heq
      have := even ((t+1)*d) i
      have bound : f ((t+1)*d) i ≤ M := h.1
      change f ((t+1)*d) i ≤ 2*(b-(t+1)+1)
      unfold M at bound drop
      omega
  have tail (j : ℕ) (hj : j ≤ N-b*d) : f (b*d) (0+j) ≤ 2 := by
    simpa using stage b le_rfl j (by omega)
  have h := (LuckyBlocks.maximum f recf (b*d) 0 (N-b*d) 2 tail).1
  rwa [Nat.add_sub_of_le hbd] at h
