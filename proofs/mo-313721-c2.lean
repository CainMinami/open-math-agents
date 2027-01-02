import OMAStatements.S_mo_313721_c2

open OMA.S_mo_313721_c2

namespace PathPadding

private def step : Bool → Bool → Bool × List Bool
  | true, true => (true, [true, true])
  | _, b => (false, [b])

private theorem copyBits (s : List Bool) : run step false s = s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [run, step, ih]

private theorem doubleHeader (k : ℕ) (s : List Bool) :
    run step true (unary k ++ s) = unary (2 * k) ++ s := by
  unfold unary
  induction k with
  | zero => simp [run, step, copyBits]
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [List.replicate_succ, List.cons_append, run, step, ih, List.nil_append]

variable {n N : ℕ} {E : Edges}

private theorem bounds (h : Valid n E) {x y : ℕ} (e : Adj E x y) :
    x < n ∧ y < n := by
  rcases e with e | e
  · exact ⟨(h _ e).1, (h _ e).2.1⟩
  · exact ⟨(h _ e).2.1, (h _ e).1⟩

private theorem fromHead (h : Valid n E) (x : ℕ) (l : List ℕ)
    (hx : x < n) (hc : (x :: l).IsChain (Adj E)) :
    ∀ v ∈ x :: l, v < n := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons y l ih =>
    obtain ⟨e, tail⟩ := List.isChain_cons_cons.mp hc
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx
    · exact ih y (bounds h e).2 tail v hv

private theorem recover (h : Valid n E) (hn : 3 ≤ n)
    {P : List (List ℕ)} (hp : Cover (2*n-3) E P)
    (hs : 2*n-3 < 2 * score P) : HamiltonianPath n E := by
  have sub : P.flatten ⊆ List.range n := by
    intro v hv
    obtain ⟨p, hm, hv⟩ := List.mem_flatten.mp hv
    obtain ⟨hl, hc⟩ := hp.2.2 p hm
    rw [List.mem_range]
    match p with
    | [] => simp at hl
    | [_] => simp at hl
    | x :: y :: l =>
      exact fromHead h x (y :: l) (bounds h (List.isChain_cons_cons.mp hc).1).1 hc v hv
  have le := hp.1.length_le_of_subset sub
  rw [List.length_range] at le
  unfold score at hs
  have one : P.length ≤ 1 := by omega
  match P with
  | [] => simp at hs
  | p :: ps =>
    have hempty : ps = [] := by simpa using one
    subst ps
    have perm := (List.subperm_of_subset hp.1 sub).perm_of_length_le (by
      rw [List.length_range]
      simp only [List.length_cons, List.length_nil] at hs
      omega)
    exact ⟨p, by simpa using perm, (hp.2.2 p (by simp)).2⟩

private theorem witness (hle : n ≤ N) (hn : 3 ≤ n) (h : HamiltonianPath n E) :
    ∃ P, Cover N E P ∧ score P = n - 1 := by
  obtain ⟨p, perm, chain⟩ := h
  have len : p.length = n := by simpa using perm.length_eq
  refine ⟨[p], ⟨?_, ?_, ?_⟩, by simp [score, len]⟩
  · simpa using perm.nodup_iff.mpr (List.nodup_range)
  · intro v hv
    exact lt_of_lt_of_le (List.mem_range.mp (perm.subset (by simpa using hv))) hle
  · simpa using And.intro (show 2 ≤ p.length by omega) chain

end PathPadding

open PathPadding

theorem OMA.solution : type_of% @OMA.S_mo_313721_c2.main := by
  refine ⟨step, ?_, ?_⟩
  · intro q b
    cases q <;> cases b <;> decide
  intro n E hn h
  dsimp only
  have hle : n ≤ 2*n-3 := by omega
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨a, b, c⟩ := h e he
    exact ⟨a.trans_le hle, b.trans_le hle, c⟩
  · unfold encode
    rw [doubleHeader, show 2 * (n - 3) = 2*n-3-3 by omega]
  · intro hh
    obtain ⟨P, hp, eq⟩ := witness hle hn hh
    exact ⟨P, hp, by omega⟩
  · rintro ⟨P, hp, hs⟩
    exact recover h hn hp hs
  · intro P hp
    refine ⟨?_, recover h hn hp.1⟩
    intro hh
    obtain ⟨Q, hq, eq⟩ := witness hle hn hh
    have ha := hp.2 Q hq
    rw [eq, Nat.sub_mul, one_mul] at ha
    by_contra! bad
    have gap : score P + 1 ≤ n - 1 := by omega
    have mul := Nat.mul_le_mul_left (2*n-3) gap
    rw [Nat.mul_add, Nat.mul_one] at mul
    omega
