import OMAStatements.S_mo_228713_c2
open MvPolynomial OMA.S_mo_228713_c2

variable {E : Type} [Field E]

private theorem atPoint (z : Fin 2 → E) (P : MvPolynomial (Fin 2) E) :
    P ∈ pointIdeal z ↔ eval z P = 0 := by
  constructor
  · have h : pointIdeal z ≤ RingHom.ker (eval z) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    exact fun hp => RingHom.mem_ker.mp (h hp)
  · have h : P - C (eval z P) ∈ pointIdeal z := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        have hi : X i - C (z i) ∈ pointIdeal z := Ideal.subset_span ⟨i, rfl⟩
        rw [map_mul, eval_X, map_mul]
        convert Ideal.add_mem _ (Ideal.mul_mem_left _ (X i) hp)
          (Ideal.mul_mem_left _ (C (eval z p)) hi) using 1
        ring
    intro he
    simpa [he] using h

private theorem cop (x y : Fin 2 → E) (h : x ≠ y) :
    IsCoprime (pointIdeal x) (pointIdeal y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  let p : MvPolynomial (Fin 2) E := (X i - C (x i)) * C ((y i - x i)⁻¹)
  have hx : p ∈ pointIdeal x := (atPoint _ _).mpr (by simp [p])
  have hy : 1 - p ∈ pointIdeal y := (atPoint _ _).mpr (by
    simp [p, sub_ne_zero.mpr (Ne.symm hi)])
  exact Submodule.mem_sup.mpr ⟨p, hx, 1 - p, hy, by abel⟩

theorem OMA.solution : type_of% @OMA.S_mo_228713_c2.main := by
  intro K _ _ _ ε _ _
  constructor
  · intro f hf
    have inj : Set.InjOn (id : K → K) ↑(Finset.univ : Finset K) :=
      Function.injective_id.injOn
    constructor
    · rintro ⟨s, hs, h⟩
      refine ⟨s, hs, Quot.lift (fun x => f.eval x) ?_, ?_⟩
      · rintro x y ⟨hx, rfl⟩
        exact (h x hx).symm
      · exact Lagrange.eq_interpolate inj (by simpa using hf)
    · rintro ⟨t, ht, c, rfl⟩
      refine ⟨t, ht, fun x hx => ?_⟩
      have ev (a : K) := Lagrange.eval_interpolate_at_node
        (fun b => c (Quot.mk _ b)) inj (Finset.mem_univ a)
      exact (ev (2*x)).trans ((congrArg c (Quot.sound
        (show edge t x (2*x) from ⟨hx, rfl⟩))).symm.trans (ev x).symm)
  · intro L _ _ _ F _ G
    apply exists_congr
    intro s
    apply and_congr_right
    intro _
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := nodes s) (J := pointIdeal) (fun x _ y _ h => cop x y h)]
    simp only [Ideal.mem_iInf, atPoint, nodes, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h z hz
      rcases hz with (hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
      · exact (h z hz).1
      · exact (h w hw).2.1
      · exact (h w hw).2.2
    · intro h z hz
      exact ⟨h z (.inl (.inl hz)), h _ (.inl (.inr ⟨z, hz, rfl⟩)),
        h _ (.inr ⟨z, hz, rfl⟩)⟩
