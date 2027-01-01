import OMAStatements.S_oeis_a072893_c2

open OMA.S_oeis_a072893_c2 Filter

namespace Orbit

private theorem liftSix (y : ℤ) : step^[6] (1, 4*y - 2) = (1, y) := by
  have a : step (1, 4*y-2) = (4*y-2, 4*y-3) := by
    simp only [step]; split <;> first | omega | congr 1 <;> omega
  have b : step (4*y-2, 4*y-3) = (4*y-3, -1) := by
    simp only [step]; split <;> first | omega | congr 1 <;> omega
  have d : step (4*y-3, -1) = (-1, 2*y-2) := by
    simp only [step]; split <;> first | omega | congr 1 <;> omega
  have e : step (-1, 2*y-2) = (2*y-2, 2*y-1) := by
    simp only [step]; split <;> first | omega | congr 1 <;> omega
  have f : step (2*y-2, 2*y-1) = (2*y-1, 1) := by
    simp only [step]; split <;> first | omega | congr 1 <;> omega
  have g : step (2*y-1, 1) = (1, y) := by
    simp only [step]; split <;> first | omega | congr 1 <;> omega
  change step (step (step (step (step (step (1, 4*y-2)))))) = _
  rw [a,b,d,e,f,g]

private theorem large (n : ℕ) :
    ∃ x : ℤ, (n : ℤ) + 3 ≤ x ∧ ∃ t : ℕ, step^[t] (1,x) = (-3,-2) := by
  induction n with
  | zero => exact ⟨3, by decide, 4, by decide⟩
  | succ n ih =>
    obtain ⟨y, hy, t, ht⟩ := ih
    exact ⟨4*y-2, by omega, t+6, by rw [Function.iterate_add_apply, liftSix, ht]⟩

private theorem repeats (n : ℕ) : step^[6*n] (-3,-2) = (-3,-2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, show step^[6] (-3,-2) = (-3,-2) by decide, ih]

theorem counter (n : ℕ) :
    ∃ x : ℤ, (n : ℤ) + 3 ≤ x ∧ ∀ N : ℕ, ∃ k ≥ N, c x k = -3 := by
  obtain ⟨x,hx,t,ht⟩ := large n
  refine ⟨x,hx,fun N => ⟨6*N+t+1, by omega, ?_⟩⟩
  simp only [c, Nat.add_sub_cancel, Function.iterate_add_apply, ht, repeats]

end Orbit

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072893_c2.main) := by
  intro h
  obtain ⟨x,hx,hc⟩ := Orbit.counter 218
  have hn : ¬ InSeq x := by
    intro hi
    obtain ⟨N,hN⟩ := eventually_atTop.1 hi.2
    obtain ⟨k,hk,he⟩ := hc N
    have := hN k hk
    omega
  obtain ⟨K,hK⟩ := h.2.2 x (by omega) hn
  obtain ⟨k,hk,he⟩ := hc K
  rcases hK with h1 | h2 | h3
  · have := h1 k hk
    omega
  · have H := h2 (k-K)
    rw [Nat.add_sub_of_le hk, he] at H
    exact (show ∀ i : Fin 4, (-3 : ℤ) ≠ [3,1,2,-1][i.val]'i.isLt by decide)
      ⟨_, Nat.mod_lt (k-K) (by decide)⟩ H
  · have H := h3 (k-K)
    rw [Nat.add_sub_of_le hk, he] at H
    exact (show ∀ i : Fin 6, (-3 : ℤ) ≠ [0,-1,1,0,1,-1][i.val]'i.isLt by decide)
      ⟨_, Nat.mod_lt (k-K) (by decide)⟩ H
