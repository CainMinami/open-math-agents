import OMAStatements.S_mo_358978_c2

open OMA.S_mo_358978_c2

theorem OMA.solution : type_of% @OMA.S_mo_358978_c2.main := by
  intro X Y _ _ s R hR net f A B C hf
  obtain ⟨ha, hb, hc, lip, onto⟩ := hf
  have a : 0 < A := by linarith
  let D := C + (A * R + B)
  have d : 0 ≤ D := by unfold D; positivity
  have hit (z : Y) : ∃ n, dist z (f (s n)) ≤ D := by
    obtain ⟨x, hx⟩ := onto z
    obtain ⟨n, hn⟩ := net x
    exact ⟨n, (dist_triangle z (f x) (f (s n))).trans
      (add_le_add hx ((lip x (s n)).2.trans
        (add_le_add (mul_le_mul_of_nonneg_left hn a.le) le_rfl)))⟩
  let g : Y → X := fun z => s (Nat.find (hit z))
  have close (z : Y) : dist z (f (g z)) ≤ D := Nat.find_spec (hit z)
  have back (x y : X) : dist x y ≤ A * (dist (f x) (f y) + B) := by
    have h := (lip x y).1
    rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ a] at h
    exact h.trans_eq (mul_comm _ _)
  have left (x : X) : dist x (g (f x)) ≤ A * (D + B) :=
    (back x _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (close (f x)) le_rfl) a.le)
  refine ⟨g, ?_, ⟨ha, by positivity, by positivity, ?_, fun x => ⟨f x, left x⟩⟩, close, left⟩
  · intro z x
    constructor
    · intro e
      exact ⟨Nat.find (hit z), e.symm, close z,
        fun m hm => lt_of_not_ge (Nat.find_min (hit z) hm)⟩
    · rintro ⟨n, rfl, hn, hmin⟩
      have eq : Nat.find (hit z) = n :=
        le_antisymm (Nat.find_min' (hit z) hn)
          (le_of_not_gt fun h => (hmin _ h).not_ge (Nat.find_spec (hit z)))
      exact congrArg s eq
  · intro z w
    have t (p q u v : Y) (hp : dist p u ≤ D) (hq : dist q v ≤ D) :
        dist p q ≤ dist u v + 2 * D := by
      rw [dist_comm q v] at hq
      linarith [dist_triangle p u q, dist_triangle u v q]
    constructor
    · rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ a]
      have h := t z w _ _ (close z) (close w)
      have e : B + 2 * D ≤ A * (B + 2 * D) :=
        le_mul_of_one_le_left (by positivity) ha
      have e' := le_mul_of_one_le_right (show 0 ≤ A * (B + 2 * D) by positivity) ha
      linarith [(lip (g z) (g w)).2]
    · have h := t (f (g z)) (f (g w)) z w
        (by rw [dist_comm]; exact close z) (by rw [dist_comm]; exact close w)
      linarith [back (g z) (g w), mul_le_mul_of_nonneg_left h a.le]
