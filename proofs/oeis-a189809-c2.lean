import OMAStatements.S_oeis_a189809_c2

open OMA.S_oeis_a189809_c2

namespace TriangleCount

def placements (l : List (ℕ × ℕ)) (n : ℕ) : ℤ :=
  ((l.map fun p => p.2 * (n+1-p.1)).sum : ℕ)

lemma step (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1 ≤ 17)
    (n : ℕ) (hn : 16 ≤ n) :
    placements l (n+1) = placements l n + ((l.map Prod.snd).sum : ℕ) := by
  induction l with
  | nil => simp [placements]
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    have e : n + 1 + 1 - p.1 = n + 1 - p.1 + 1 := by omega
    simp only [placements, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [e, Nat.mul_add, Nat.mul_one, Nat.cast_add, ih]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in

lemma large (n : ℕ) (hn : 18 < n) : coeff n = 0 := by
  have h : ∀ p ∈ oblique, p.1 ≤ 17 := by decide +kernel
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 19 ≤ n by omega)
  let k := 16 + m
  rw [show 19 + m = k + 3 by unfold k; omega]
  unfold coeff
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega]
  have eq (t : ℕ) : A189809 t = 5 * (t+1 : ℤ) * 4 * t + placements oblique t := rfl
  have hk : 16 ≤ k := by unfold k; omega
  simp only [eq]
  rw [step oblique h (k+2) (by omega), step oblique h (k+1) (by omega),
      step oblique h k hk]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma allCoeffs (n : ℕ) : coeff n = numerator[n]?.getD 0 := by
  by_cases h : n ≤ 18
  · interval_cases n <;> decide +kernel
  · rw [large n (by omega), List.getElem?_eq_none (by change 19 ≤ n; omega)]
    rfl

end TriangleCount

theorem OMA.solution : type_of% @OMA.S_oeis_a189809_c2.main := by
  refine ⟨TriangleCount.allCoeffs, ?_, ?_⟩
  · intro h
    have e := TriangleCount.allCoeffs 13
    rw [show numerator[13]?.getD 0 = 8 by decide] at e
    unfold coeff at e
    linarith only [e, h 13 (by decide)]
  · intro n hn
    have e := TriangleCount.large n hn
    unfold coeff at e
    linarith only [e]
