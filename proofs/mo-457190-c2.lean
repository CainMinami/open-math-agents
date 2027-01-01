import OMAStatements.S_mo_457190_c2

open OMA.S_mo_457190_c2

theorem OMA.solution : type_of% @OMA.S_mo_457190_c2.main := by
  intro f hm _hc
  constructor
  · rintro ⟨p, q, F, h⟩
    refine ⟨p 0, q 0, fun x y => ⟨F x y, h 0 x y⟩, ?_⟩
    intro a
    have ht (x y : ℝ) : table f (p 0) (q 0) a x y = f (p a) x * f (q a) y := by
      unfold table
      rw [← h 0 x y, Function.leftInverse_invFun (hm 0).injective (F x y), h]
    have nz (i : ℝ) : ∃ x, f i x ≠ 0 := by
      by_contra! he
      exact (hm i (show (0 : ℝ) < 1 by norm_num)).ne ((he 0).trans (he 1).symm)
    obtain ⟨u, hu⟩ := nz (p a)
    obtain ⟨v, hv⟩ := nz (q a)
    refine ⟨⟨?_, u, v, by rw [ht]; exact mul_ne_zero hu hv⟩, ?_⟩
    · intro x y z w
      rw [ht, ht, ht, ht]
      ring
    · intro z w _
      exact ⟨f (p a) z, f (q a) w, (ht z w).symm, ⟨p a, fun x => ht x w⟩,
        ⟨q a, fun y => ht z y⟩⟩
  · rintro ⟨b, c, _hr, h⟩
    have fac (a : ℝ) : ∃ d e, ∀ x y, table f b c a x y = f d x * f e y := by
      obtain ⟨⟨minor, u, v, hn⟩, hmch⟩ := h a
      obtain ⟨r, s, hrs, ⟨d, hd⟩, ⟨e, he⟩⟩ := hmch u v hn
      refine ⟨d, e, ?_⟩
      intro x y
      apply mul_right_cancel₀ hn
      rw [minor x y u v, hd x, he y, ← hrs]
      ring
    choose p q hp using fac
    exact ⟨p, q, fun x y => Function.invFun (f 0) (f b x * f c y), hp⟩
