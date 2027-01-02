import OMAStatements.S_mo_135946_c2

open OMA.S_mo_135946_c2

theorem OMA.solution : type_of% @OMA.S_mo_135946_c2.main := by
  intro d K hK hcompact hconv c hc hc1
  constructor
  · rintro f ⟨u, hu, hs⟩ hf
    obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hK hu
    refine ⟨x, hx, ?_⟩
    have h := hs x hx (f x) (hf hx)
    rw [dist_self] at h
    by_contra hn
    have hp := mul_pos (sub_pos.mpr hc1) (pow_pos (dist_pos.mpr (Ne.symm hn)) 2)
    have hm : u (f x) ≤ u x := hmax (hf hx)
    linarith only [hm, h, hp]
  · rintro ⟨a, ha, b, hb, hab⟩
    let f : E d → E d := fun x => if dist x a ≤ dist x b then a else b
    let u : E d → ℝ := fun x => -min (dist x a ^ 2) (dist x b ^ 2)
    have choices (x : E d) : f x = a ∨ f x = b := by
      unfold f
      split <;> simp
    have lower (x y : E d) : 0 ≤ u y + dist y (f x) ^ 2 := by
      rcases choices x with h | h
      · rw [h]
        rw [add_comm, ← sub_eq_add_neg]
        exact sub_nonneg.mpr (min_le_left _ _)
      · rw [h]
        rw [add_comm, ← sub_eq_add_neg]
        exact sub_nonneg.mpr (min_le_right _ _)
    refine ⟨f, ⟨u, by unfold u; fun_prop, ?_⟩, ?_, ?_⟩
    · intro x hx y hy
      have he : u x + dist x (f x) ^ 2 = 0 := by
        unfold f u
        split
        · rename_i h
          rw [min_eq_left (pow_le_pow_left₀ dist_nonneg h 2), neg_add_cancel]
        · rename_i h
          rw [min_eq_right (pow_le_pow_left₀ dist_nonneg (le_of_not_ge h) 2), neg_add_cancel]
      rw [he]
      exact add_nonneg (lower x y) (mul_nonneg hc (sq_nonneg _))
    · intro x hx
      rcases choices x with h | h <;> rw [h] <;> assumption
    · intro h
      have hp := dist_pos.mpr hab
      have fa : f a = a := if_pos (by rw [dist_self]; exact hp.le)
      have fb : f b = b := if_neg (by rw [dist_self, dist_comm]; exact not_le.mpr hp)
      have hg : ContinuousOn (fun x => dist a (f x)) K := (show Continuous (fun z : E d => dist a z) by fun_prop).comp_continuousOn h
      obtain ⟨x, _, hx⟩ := hconv.isPreconnected.intermediate_value ha hb hg
        (show dist a b / 2 ∈ Set.Icc (dist a (f a)) (dist a (f b)) by
          rw [fa, fb, dist_self]; constructor <;> linarith)
      change dist a (f x) = dist a b / 2 at hx
      rcases choices x with e | e
      · rw [e, dist_self] at hx
        linarith
      · rw [e] at hx
        linarith
