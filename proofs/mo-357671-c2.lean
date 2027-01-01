import OMAStatements.S_mo_357671_c2

open OMA.S_mo_357671_c2

namespace WeylSupport

variable {I : Type} {q : ℂ}

/-- 若某个指数和只有一种分解，扭曲卷积中对应的系数就不会被抵消。 -/
private theorem survives [Add I] (hq : q ≠ 0) (B : I → I → ℤ)
    {x y : I →₀ ℂ} {a b : I} (ha : a ∈ x.support) (hb : b ∈ y.support)
    (hu : ∀ i ∈ x.support, ∀ j ∈ y.support, i + j = a + b → i = a ∧ j = b) :
    twistedMul q B x y (a+b) ≠ 0 := by
  classical
  simp only [twistedMul, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [Finset.sum_eq_single_of_mem b hb]
    · rw [Finsupp.single_eq_same]
      exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp ha)
        (Finsupp.mem_support_iff.mp hb)) (zpow_ne_zero _ hq)
    · intro j hj hne
      exact Finsupp.single_eq_of_ne (fun e => hne (hu a ha j hj e.symm).2)
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    exact Finsupp.single_eq_of_ne (fun e => hne (hu i hi j hj e.symm).1)

private theorem eq_of_bounds [AddCommMonoid I] [LinearOrder I] [IsOrderedCancelAddMonoid I]
    {a b i j : I} (hi : a ≤ i) (hj : b ≤ j) (he : i+j = a+b) : i = a ∧ j = b := by
  have h : i = a := (hi.eq_or_lt.resolve_right fun hlt =>
    (add_lt_add_of_lt_of_le hlt hj).ne he.symm).symm
  exact ⟨h, add_left_cancel (h ▸ he : a + j = a + b)⟩

/-- 相乘时，支撑集的最小指数和最大指数分别相加。若乘积只有一项，两因子也各只有一项。 -/
theorem factors [AddCommMonoid I] [LinearOrder I] [IsOrderedCancelAddMonoid I]
    (hq : q ≠ 0) {B : I → I → ℤ} {x y : I →₀ ℂ} {k : I} {r : ℂ}
    (hr : r ≠ 0) (h : twistedMul q B x y = Finsupp.single k r) :
    x.support.card ≤ 1 ∧ y.support.card ≤ 1 := by
  have hp : twistedMul q B x y ≠ 0 := h ▸ Finsupp.single_ne_zero.mpr hr
  have hx : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    rintro rfl
    simp [twistedMul] at hp)
  have hy : y.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    rintro rfl
    simp [twistedMul] at hp)
  have hmin : x.support.min' hx + y.support.min' hy = k := by
    have hn := survives hq B (x.support.min'_mem hx) (y.support.min'_mem hy)
      (fun i hi j hj => eq_of_bounds (Finset.min'_le _ i hi) (Finset.min'_le _ j hj))
    rw [h] at hn
    exact (Finsupp.single_apply_ne_zero.mp hn).1
  have hmax : x.support.max' hx + y.support.max' hy = k := by
    have hn := survives hq B (x.support.max'_mem hx) (y.support.max'_mem hy) (by
      intro i hi j hj he
      obtain ⟨h₁, h₂⟩ := eq_of_bounds (Finset.le_max' _ i hi) (Finset.le_max' _ j hj) he.symm
      exact ⟨h₁.symm, h₂.symm⟩)
    rw [h] at hn
    exact (Finsupp.single_apply_ne_zero.mp hn).1
  have all : ∀ i ∈ x.support, ∀ j ∈ y.support, i + j = k := by
    intro i hi j hj
    apply le_antisymm
    · exact (add_le_add (Finset.le_max' _ i hi) (Finset.le_max' _ j hj)).trans_eq hmax
    · exact hmin.symm.trans_le (add_le_add (Finset.min'_le _ i hi) (Finset.min'_le _ j hj))
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  constructor
  · exact Finset.card_le_one.mpr fun i hi j hj =>
      add_right_cancel ((all i hi b hb).trans (all j hj b hb).symm)
  · exact Finset.card_le_one.mpr fun i hi j hj =>
      add_left_cancel ((all a ha i hi).trans (all a ha j hj).symm)

theorem four {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ ((X a + X b) + (X c + X d)).support.card := by
  classical
  have hs : ({a,b,c,d} : Finset I) ⊆ ((X a + X b) + (X c + X d)).support := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [Finsupp.mem_support_iff, X, hab, hac, had, hbc, hbd, hcd,
        hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  simpa [hab, hac, had, hbc, hbd, hcd] using Finset.card_le_card hs

theorem images {l : Bool} (hq : q ≠ 0)
    {Δ : (lattice l →₀ ℂ) →ₗ[ℂ] (DoubleIndex l →₀ ℂ)}
    (hm : ∀ x y, Δ (twistedMul q form x y) = twistedMul q doubleForm (Δ x) (Δ y))
    {a b : lattice l} {k : DoubleIndex l} (hg : Δ (X (a+b)) = X k) :
    (Δ (X a)).support.card ≤ 1 ∧ (Δ (X b)).support.card ≤ 1 := by
  have he : twistedMul q form (X a) (X b) = (q ^ form a b) • X (a+b) := by
    simp only [twistedMul, X, Finsupp.sum, Finsupp.support_single _ one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, one_mul, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  apply factors hq (B := doubleForm) (k := k) (zpow_ne_zero (form a b) hq)
  rw [← hm, he, map_smul, hg]
  simp [X, Finsupp.smul_single]

end WeylSupport

open WeylSupport

theorem OMA.solution : type_of% @OMA.S_mo_357671_c2.main := by
  intro q hq l a b c d k k' T
  rintro ⟨Δ, hm, hk, hk', he, _⟩
  have hb := (images hq hm (a := b) (b := c) hk).1
  have ha := (images hq hm (a := d) (b := a) hk').2
  have hsmall : (Δ (X a + X b)).support.card ≤ 2 := by
    rw [map_add]
    exact (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
  have hab : a ≠ b := by
    intro h
    have e := congrArg (fun z : lattice l => ofLex z.val 0) h
    norm_num [a, b, axis] at e
  have ha0 : (0 : lattice l) ≠ a := by
    intro h
    have e := congrArg (fun z : lattice l => ofLex z.val 0) h
    exact zero_ne_one (show (0 : ℤ) = 1 from e)
  have hb0 : (0 : lattice l) ≠ b := by
    intro h
    have e := congrArg (fun z : lattice l => ofLex z.val 1) h
    exact zero_ne_one (show (0 : ℤ) = 1 from e)
  have hlarge : 4 ≤ (Δ (X a + X b)).support.card := by
    rw [he]
    apply four <;> simp [hab, ha0, hb0]
  omega
