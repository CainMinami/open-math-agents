import OMAStatements.S_mo_217402_c2

open OMA.S_mo_217402_c2

private theorem obstruct {A : Type} [CommRing A] {I J : Ideal A}
    {F : Set (A × A)} (hi : I.IsPrime)
    (bad : ∀ a b, (a,b) ∈ F → a ∈ I → b ∈ I → False)
    (ht : ClosedTree F J) : ¬ J ≤ I := by
  induction ht with
  | unit h =>
    intro le
    apply hi.ne_top
    apply top_unique
    intro x _
    simpa using I.mul_mem_left x (le h)
  | factors a b hf ha hb =>
    exact fun le => bad a b hf (le ha) (le hb)
  | split a b h _ _ l r =>
    intro le
    rcases hi.mem_or_mem (le h) with ha | hb
    · exact l (sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)))
    · exact r (sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)))

theorem OMA.solution : type_of% @OMA.S_mo_217402_c2.main := by
  intro K R _ _ n E P
  have bound (φ : MvPolynomial (Fin n) K →+* R) (he : ∀ e ∈ E, φ e = 0)
      (p : MvPolynomial (Fin n) K) :
      Ideal.span (insert p E) ≤ Ideal.comap φ (Ideal.span {φ p}) := by
    apply Ideal.span_le.mpr
    intro x hx
    change φ x ∈ Ideal.span {φ p}
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [he x hx]
      exact Ideal.zero_mem _
  constructor
  · intro φ he p _ g hg
    exact Ideal.mem_span_singleton.mp (show φ g ∈ Ideal.span {φ p} from bound φ he p hg)
  · rintro ⟨p, hp, ht⟩ ⟨φ, he, hP⟩
    have hi : (Ideal.span {φ p}).IsPrime :=
      (Ideal.span_singleton_prime (hP p hp).ne_zero).mpr (hP p hp)
    refine obstruct (hi.comap φ) ?_ ht (bound φ he p)
    intro a b hab ha hb
    obtain ⟨hd, hrel⟩ := hab
    letI : IsDomain R := hd
    have hk : Ideal.span E ≤ RingHom.ker φ := Ideal.span_le.mpr he
    have eq : φ (p - a * b) = 0 := hk hrel
    rw [map_sub, map_mul, sub_eq_zero] at eq
    have nonunit (x : MvPolynomial (Fin n) K)
        (hx : φ x ∈ Ideal.span {φ p}) : ¬ IsUnit (φ x) :=
      fun hu => (hP p hp).not_unit (isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp hx) hu)
    rcases (hP p hp).irreducible.isUnit_or_isUnit eq with ua | ub
    · exact nonunit a ha ua
    · exact nonunit b hb ub
