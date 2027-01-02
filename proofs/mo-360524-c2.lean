import OMAStatements.S_mo_360524_c2

namespace OMA.S_mo_360524_c2
noncomputable section

private def c (r : ℝ) : Cut where
  L q := q < r
  R q := r < q
  sep _ _ h k := mod_cast h.trans k
  left _ := ⟨fun h => let ⟨b,h,k⟩ := exists_rat_btwn h
    ⟨b,mod_cast h,k⟩, fun ⟨_,h,k⟩ => lt_trans (mod_cast h) k⟩
  right _ := ⟨fun h => let ⟨b,h,k⟩ := exists_rat_btwn h
    ⟨b,mod_cast k,h⟩, fun ⟨_,h,k⟩ => k.trans (mod_cast h)⟩
  tight e he := by
    obtain ⟨a,h,k⟩ := exists_rat_btwn (sub_lt_self r (Rat.cast_pos.2 (half_pos he)))
    refine ⟨a,a+e/2,k,?_,by linarith⟩
    push_cast at h ⊢
    linarith

private theorem surj (x : Cut) : ∃ r, c r = x := by
  obtain ⟨a,b,ha,hb,-⟩ := x.tight 1 one_pos
  have hs b (hb : x.R b) : (b:ℝ) ∈ upperBounds ((↑) '' {a | x.L a}) :=
    Set.forall_mem_image.2 fun a ha => mod_cast (x.sep a b ha hb).le
  obtain ⟨r,h⟩ := Real.exists_isLUB (Set.Nonempty.image _ ⟨a,ha⟩) ⟨_,hs b hb⟩
  have l q : (c r).L q ↔ x.L q := ⟨fun hq => by
      obtain ⟨_,⟨s,hs,rfl⟩,k⟩ := (lt_isLUB_iff h).1 hq
      exact (x.left q).2 ⟨s,mod_cast k,hs⟩,
    fun hq => by
      obtain ⟨s,k,hs⟩ := (x.left q).1 hq
      exact (Rat.cast_lt.2 k).trans_le (h.1 ⟨s,hs,rfl⟩)⟩
  have m q : (c r).R q ↔ x.R q := ⟨fun hq => by
      obtain ⟨s,k,l⟩ := exists_rat_btwn hq
      obtain ⟨a,b,ha,hb,w⟩ := x.tight (q - s) (sub_pos.2 (mod_cast l))
      have : a < s := mod_cast (h.1 ⟨a,ha,rfl⟩).trans_lt k
      exact (x.right q).2 ⟨b,by linarith,hb⟩,
    fun hq => by
      obtain ⟨s,k,hs'⟩ := (x.right q).1 hq
      exact (h.2 (hs s hs')).trans_lt (Rat.cast_lt.2 k)⟩
  refine ⟨r,?_⟩
  cases x
  exact (Cut.mk.injEq ..).mpr ⟨funext fun q => propext (l q), funext fun q => propext (m q)⟩

private def E : ℝ ≃ Cut := .ofBijective c
  ⟨fun _ _ h => eq_of_forall_rat_lt_iff_lt fun q => iff_of_eq (congrArg (·.L q) h), surj⟩

private theorem sections (X Y : ℝ) (q : ℚ) :
    (q < X*Y ↔ ∃ a b : ℚ, (a < X ∧ b < Y ∨ X < a ∧ Y < b) ∧ q < a*Y + b*X - a*b) ∧
    (X*Y < q ↔ ∃ a b : ℚ, (a < X ∧ Y < b ∨ X < a ∧ b < Y) ∧ a*Y + b*X - a*b < q) := by
  have h (e : ℝ) (he : 0 < e) : ∃ a b c : ℚ, a < X ∧ b < Y ∧ Y < c ∧
      (X-a)*(Y-b) < e ∧ (X-a)*(c-Y) < e := by
    obtain ⟨a,h1,h2⟩ := exists_rat_btwn (sub_lt_self X one_pos)
    obtain ⟨b,h3,h4⟩ := exists_rat_btwn (sub_lt_self Y he)
    obtain ⟨c,h5,h6⟩ := exists_rat_btwn (lt_add_of_pos_right Y he)
    exact ⟨a,b,c,h2,h4,h5,by nlinarith,by nlinarith⟩
  refine ⟨⟨fun hq => ?_, ?_⟩, fun hq => ?_, ?_⟩
  · obtain ⟨a,b,_,ha,hb,_,k,_⟩ := h _ (sub_pos.2 hq)
    exact ⟨a,b,.inl ⟨ha,hb⟩,by linarith⟩
  · rintro ⟨a,b,⟨ha,hb⟩|⟨ha,hb⟩,k⟩ <;> nlinarith
  · obtain ⟨a,_,b,ha,_,hb,_,k⟩ := h _ (sub_pos.2 hq)
    exact ⟨a,b,.inl ⟨ha,hb⟩,by linarith⟩
  · rintro ⟨a,b,⟨ha,hb⟩|⟨ha,hb⟩,k⟩ <;> nlinarith

end
end OMA.S_mo_360524_c2

open OMA.S_mo_360524_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_360524_c2.main := by
  have rd (f : SeqQ) : Reads (E (Real.mk f)) f := ⟨fun _ => Real.mk_lt, fun _ => Real.mk_lt⟩
  have key x f (h : Reads x f) : x = E (Real.mk f) := by
    obtain ⟨r,rfl⟩ := E.surjective x
    exact congrArg E (eq_of_forall_rat_lt_iff_lt fun q => (h.1 q).trans Real.mk_lt.symm)
  refine ⟨fun x => ?_, fun a => E a, fun a x => E (a * E.symm x),
    fun x y => E (E.symm x + E.symm y), fun x y => E (E.symm x - E.symm y),
    fun x y => E (E.symm x * E.symm y), fun a => rd (rat a), fun a x f h => ?_,
    fun x y f g h k => ?_, fun x y z => ?_, fun a x => by simp, fun x y z => by simp [mul_assoc]⟩
  · obtain ⟨r,rfl⟩ := E.surjective x
    induction r using Real.ind_mk
    exact ⟨_,rd _⟩
  · obtain rfl := key x f h
    simpa [Real.mk_mul, Real.mk_const] using rd (rat a * f)
  · obtain rfl := key x f h
    obtain rfl := key y g k
    simpa [Real.mk_add, Real.mk_neg, sub_eq_add_neg] using And.intro (rd (f+g)) (rd (f-g))
  · obtain ⟨X,rfl⟩ := E.surjective x
    obtain ⟨Y,rfl⟩ := E.surjective y
    obtain ⟨Z,rfl⟩ := E.surjective z
    simp only [Represents, E.symm_apply_apply, Rat.cast_mul, E.injective.eq_iff]
    exact ⟨fun k => eq_of_forall_rat_lt_iff_lt fun q => (k q).1.trans (sections X Y q).1.symm,
      fun k => k ▸ sections X Y⟩
