import OMAStatements.S_mo_301055_c2

open OMA.S_mo_301055_c2

theorem OMA.solution : type_of% @OMA.S_mo_301055_c2.main := by
  intro G _ _ h
  obtain ⟨k, hk⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · let f : G → G := fun a => a ^ (k + 1)
    have right (a : G) : f a ^ 2 = a := by
      unfold f
      rw [← pow_mul, show (k+1)*2 = 2*k+1+1 by omega, pow_succ, hk, one_mul]
    have left (a : G) : f (a ^ 2) = a := by
      unfold f
      rw [← pow_mul, Nat.mul_comm 2 (k+1), pow_mul]
      exact right a
    let M : Machine G Unit := ⟨(), fun _ a => ((), some (f a))⟩
    have trace (xs : List G) : run M () xs = (xs.map f, xs.length) := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        rw [run]
        simp [show M.step () a = ((), some (f a)) from rfl, ih]
    refine ⟨M, ?_⟩
    intro n x
    refine ⟨fun i => f (x i), ?_, ?_⟩
    · change run M () _ = _
      rw [trace, List.length_ofFn, List.map_ofFn]
      rfl
    · intro z
      constructor
      · intro hz
        subst x
        funext i
        exact (left (z i)).symm
      · rintro rfl
        funext i
        exact right (x i)
  · intro S _ M xs
    suffices ∀ s, (run M s xs).1.length ≤ (run M s xs).2 from this M.start
    induction xs with
    | nil => intro s; simp [run]
    | cons a xs ih =>
      intro s
      cases hb : M.step s a with | mk t b =>
        have ht := ih t
        cases b <;> simp [run, hb] <;> omega
  · intro n y time
    simp
