import OMAStatements.S_mo_427684_c2

open OMA.S_mo_427684_c2 Polynomial
open scoped BigOperators

/-!
取 n − 1 个代数独立的实数，使它们与 n 个有理极点交错，并让第一个根落在 (0,1)。
用 Lagrange 插值将这些根确定的首一多项式转成 Kelly 方程的分子。
交错性保证各留数为正，首项系数保证它们的和为 1，因而可用作概率。
根的任意置换都固定输入域。若某个根可用根式表示，其最小多项式的 Galois 群
可解，但它的一个子群却满射到不可解的对称群 Sₙ₋₁。
-/

namespace Kelly

noncomputable section

private theorem independent_in_intervals (n : ℕ) (l u : Fin n → ℝ) (h : ∀ i, l i < u i) :
    ∃ x : Fin n → ℝ, AlgebraicIndependent ℚ x ∧ ∀ i, x i ∈ Set.Ioo (l i) (u i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, algebraicIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y, hy, hy'⟩ := ih (l ∘ Fin.succ) (u ∘ Fin.succ) (fun i => h i.succ)
    let A := Algebra.adjoin ℚ (Set.range y)
    have : Countable (MvPolynomial (Fin n) ℚ) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      exact MvPolynomial.cardinalMk_le_max.trans (by simp)
    have : Countable A := hy.aevalEquiv.symm.injective.countable
    have hex : ∃ a ∈ Set.Ioo (l 0) (u 0), Transcendental A a := by
      by_contra! hall
      exact (h 0).not_ge (Cardinal.Real.Ioo_countable_iff.mp
        ((Algebraic.countable A ℝ).mono fun a ha => not_not.mp (hall a ha)))
    obtain ⟨a, ha, ht⟩ := hex
    refine ⟨(fun o : Option (Fin n) => o.elim a y) ∘ finSuccEquiv n,
      ((hy.option_iff_transcendental a).mpr ht).comp _ (finSuccEquiv n).injective, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hy' j

/-- 超越基上的置换先作用在有理函数域上，再延拓到复数域。 -/
private theorem permute_basis {F ι : Type} [Field F] [Algebra F ℂ] {x : ι → ℂ}
    (hx : IsTranscendenceBasis F x) (σ : Equiv.Perm ι) : ∃ e : ℂ ≃+* ℂ, ∀ i, e (x i) = x (σ i) := by
  let K := IntermediateField.adjoin F (Set.range x)
  have : IsAlgClosure K ℂ := ⟨inferInstance, hx.isAlgebraic_field⟩
  have hy := hx.1.comp σ σ.injective
  have hK : IntermediateField.adjoin F (Set.range (x ∘ σ)) = K := by
    rw [EquivLike.range_comp]
  let e : K ≃ₐ[F] K := hx.1.aevalEquivField.symm.trans
    (hy.aevalEquivField.trans (IntermediateField.equivOfEq hK))
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e.toRingEquiv, fun i => ?_⟩
  let z := algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)
  have hxi : algebraMap K ℂ (hx.1.aevalEquivField z) = x i :=
    (hx.1.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)
  rw [← hxi, IsAlgClosure.equivOfEquiv_algebraMap]
  change (↑(IntermediateField.equivOfEq hK (hy.aevalEquivField
    (hx.1.aevalEquivField.symm (hx.1.aevalEquivField z)))) : ℂ) = _
  rw [AlgEquiv.symm_apply_apply]
  exact (hy.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)

private theorem permute_independent {m : ℕ} {x : Fin m → ℂ}
    (hx : AlgebraicIndependent ℚ x) (σ : Equiv.Perm (Fin m)) :
    ∃ e : ℂ ≃+* ℂ, ∀ i, e (x i) = x (σ i) := by
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range x) from hx.to_subtype_range)
  let j : Fin m ↪ s := ⟨fun i => ⟨x i, hs (Set.mem_range_self i)⟩,
    fun _ _ h => hx.injective (congrArg Subtype.val h)⟩
  obtain ⟨e, he⟩ := permute_basis hb (σ.viaEmbedding j)
  refine ⟨e, fun i => ?_⟩
  have hij := he (j i)
  rw [Equiv.Perm.viaEmbedding_apply] at hij
  exact hij

/-- 若一个群能在一族互异元素上实现所有置换，则对称群是其某个子群的商。 -/
private theorem perm_solvable {G X ι : Type} [Group G] [MulAction G X]
    [Group.IsSolvable G] (y : ι → X) (hy : Function.Injective y)
    (act : ∀ σ : Equiv.Perm ι, ∃ g : G, ∀ i, g • y i = y (σ i)) :
    Group.IsSolvable (Equiv.Perm ι) := by
  let H : Subgroup (G × Equiv.Perm ι) :=
    { carrier := {a | ∀ i, a.1 • y i = y (a.2 i)}
      one_mem' := fun i => one_smul _ _
      mul_mem' := by
        intro a b ha hb i
        change (a.1 * b.1) • y i = y (a.2 (b.2 i))
        rw [mul_smul, hb i, ha]
      inv_mem' := by
        intro a ha i
        change a.1⁻¹ • y i = y (a.2⁻¹ i)
        rw [inv_smul_eq_iff, ha]
        exact congrArg y (a.2.apply_symm_apply i).symm }
  let fst := (MonoidHom.fst G (Equiv.Perm ι)).comp H.subtype
  let snd := (MonoidHom.snd G (Equiv.Perm ι)).comp H.subtype
  have hf : Function.Injective fst := by
    intro a b hab
    change a.val.1 = b.val.1 at hab
    refine Subtype.ext (Prod.ext hab (Equiv.ext fun i => hy ?_))
    exact (a.property i).symm.trans ((congrArg (fun g : G => g • y i) hab).trans (b.property i))
  have : Group.IsSolvable H := Group.isSolvable_of_isSolvable_injective hf
  apply Group.isSolvable_of_surjective (f := snd)
  intro σ
  obtain ⟨g, hg⟩ := act σ
  exact ⟨⟨(g, σ), hg⟩, rfl⟩

/-- 根式可解性迫使最小多项式的 Galois 群可解，与其在这些根上的作用矛盾。 -/
private theorem no_radicals {m : ℕ} (hm : 5 ≤ m) (K : IntermediateField ℚ ℂ)
    (x : Fin m → ℂ) (hx : Function.Injective x)
    (act : ∀ σ : Equiv.Perm (Fin m), ∃ e : ℂ ≃ₐ[K] ℂ, ∀ i, e (x i) = x (σ i))
    (j : Fin m) : x j ∉ solvableByRad K ℂ := by
  intro h
  let q := minpoly K (x j)
  have : Group.IsSolvable q.Gal := isSolvable_gal_minpoly h
  have : Fact ((q.map (algebraMap K ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hroot (i : Fin m) : x i ∈ q.rootSet ℂ := by
    obtain ⟨e, he⟩ := act (Equiv.swap j i)
    refine mem_rootSet.mpr ⟨minpoly.ne_zero (isIntegral_of_mem_solvableByRad h), ?_⟩
    have hji : e (x j) = x i := by rw [he, Equiv.swap_apply_left]
    rw [← hji, aeval_algHom_apply, minpoly.aeval, map_zero]
  let y : Fin m → q.rootSet ℂ := fun i => ⟨x i, hroot i⟩
  have hy : Function.Injective y := fun _ _ he => hx (congrArg Subtype.val he)
  apply Equiv.Perm.not_isSolvable (Fin m) (by rw [Cardinal.mk_fin]; exact_mod_cast hm)
  apply perm_solvable (G := q.Gal) y hy
  intro σ
  obtain ⟨e, he⟩ := act σ
  exact ⟨Gal.restrict q ℂ e, fun i => Subtype.ext ((Gal.restrict_smul e (y i)).trans (he i))⟩

private theorem fixed_inputs {n : ℕ} {p b : Fin n → ℝ} (e : ℂ ≃+* ℂ)
    (hp : ∀ i, e (p i) = (p i : ℂ)) (hb : ∀ i, e (b i) = (b i : ℂ)) :
    ∀ z : inputs p b, e (algebraMap (inputs p b) ℂ z) = algebraMap (inputs p b) ℂ z := by
  rintro ⟨z, hz⟩
  refine IntermediateField.adjoin_induction ℚ (p := fun w _ => e w = w) ?_ ?_ ?_ ?_ ?_ hz
  · rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hp i
    · exact hb i
  · intro r
    simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, ha, hb]

variable {m : ℕ}

private def pole {n : ℕ} (i : Fin n) : ℝ := 1 - 2 * (i.val : ℝ)

private theorem decreasing {n : ℕ} : StrictAnti (@pole n) := by
  intro i j hij
  have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
  unfold pole
  linarith

private theorem pole_sign {n : ℕ} (i : Fin n) : pole i = 1 ∨ pole i < 0 := by
  by_cases h : i.val = 0
  · left
    simp [pole, h]
  · right
    have h1 : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    unfold pole
    linarith

private theorem pole_ne {n : ℕ} (i : Fin n) : pole i ≠ 0 := by
  rcases pole_sign i with h | h
  · exact h ▸ one_ne_zero
  · exact h.ne

private def payout {n : ℕ} (i : Fin n) : ℝ := -(pole i)⁻¹

private theorem payout_ne {n : ℕ} (i : Fin n) : payout i ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (pole_ne i))

private theorem payout_solvent {n : ℕ} {f : ℝ} (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    solvent (@payout n) f := by
  intro i
  unfold payout
  rcases pole_sign i with h | h
  · rw [h, inv_one, neg_one_mul]
    linarith [hf.2]
  · exact add_pos one_pos (mul_pos (by rw [← inv_neg]; exact inv_pos.mpr (neg_pos.mpr h)) hf.1)

/-- 在极点 aᵢ 处取 P(X) / ∏ⱼ (X - aⱼ) 的留数，其中 P(X) = ∏ₖ (X - xₖ)。 -/
private def weights (x : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  (∏ k, (pole i - x k)) / ∏ j ∈ Finset.univ.erase i, (pole i - pole j)

private theorem weights_pos {x : Fin m → ℝ}
    (hx : ∀ k, pole k.succ < x k ∧ x k < pole k.castSucc)
    (i : Fin (m + 1)) : 0 < weights x i := by
  unfold weights
  rw [Fin.univ_succAbove m i, Finset.erase_cons, Finset.prod_map,
    Fin.coe_succAboveEmb, ← Finset.prod_div_distrib]
  apply Finset.prod_pos
  intro k _
  rcases lt_or_ge k.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr ((decreasing.antitone (Fin.castSucc_lt_iff_succ_le.mp h)).trans_lt (hx k).1))
      (sub_neg.mpr (decreasing h))
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    exact div_pos (sub_pos.mpr ((hx k).2.trans_le (decreasing.antitone h)))
      (sub_pos.mpr (decreasing (Fin.le_castSucc_iff.mp h)))

private theorem weights_sum (x : Fin m → ℝ) : (∑ i, weights x i) = 1 := by
  have h := Lagrange.leadingCoeff_eq_sum
    (s := Finset.univ) (v := @pole (m + 1)) decreasing.injective.injOn
    (P := Lagrange.nodal Finset.univ x) (by simp)
  rw [Lagrange.nodal_monic.leadingCoeff] at h
  simpa only [Lagrange.eval_nodal, weights] using h.symm

private theorem weights_score (x : Fin m → ℝ) (k : Fin m)
    (hk : ∀ i : Fin (m + 1), x k ≠ pole i) : score (weights x) payout (x k) = 0 := by
  let s : Finset (Fin (m + 1)) := Finset.univ
  let P := Lagrange.nodal Finset.univ x
  have hx : ∀ i ∈ s, x k ≠ pole i := fun i _ => hk i
  have hP : P.degree < (s.card : WithBot ℕ) := by
    simp only [P, s, Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self m
  have hint := Lagrange.eq_interpolate decreasing.injective.injOn
    (v := @pole (m + 1)) hP
  have hev : eval (x k) P = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ k)
  rw [hint, Lagrange.eval_interpolate_not_at_node _ hx] at hev
  have hz := (mul_eq_zero.mp hev).resolve_left (Lagrange.eval_nodal_not_at_node hx)
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  have he : 1 + payout i * x k = (x k - pole i) * payout i := by
    unfold payout
    have hi := pole_ne i
    field_simp
    ring
  rw [he, mul_div_mul_right _ _ (payout_ne i)]
  simp only [weights, P, Lagrange.eval_nodal, Lagrange.nodalWeight,
    Finset.prod_inv_distrib, div_eq_mul_inv, s]
  ring

/-- 输入只涉及根的对称式。每个置换都保持全部概率和赔率不变。 -/
private theorem weights_not_radical (hm : 5 ≤ m) (x : Fin m → ℝ)
    (hx : AlgebraicIndependent ℚ x) (k : Fin m) :
    (x k : ℂ) ∉ solvableByRad (inputs (weights x) payout) ℂ := by
  have hx' : AlgebraicIndependent ℚ (fun i => (x i : ℂ)) :=
    hx.map' (f := Complex.ofRealHom.toRatAlgHom) Complex.ofReal_injective
  apply no_radicals hm _ _ hx'.injective _ k
  intro σ
  obtain ⟨e, he⟩ := permute_independent hx' σ
  have ha (i : Fin (m + 1)) : e (pole i) = (pole i : ℂ) := by
    simp [pole, map_ofNat]
  have hp (i : Fin (m + 1)) : e (weights x i) = (weights x i : ℂ) := by
    simp only [weights, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_sub,
      map_div₀, map_prod, map_sub, ha, he]
    rw [Equiv.prod_comp σ (fun j => (pole i : ℂ) - (x j : ℂ))]
  have hb (i : Fin (m + 1)) : e (payout i) = (payout i : ℂ) := by
    simp only [payout, Complex.ofReal_neg, Complex.ofReal_inv, map_neg, map_inv₀, ha]
  exact ⟨{ e with commutes' := fixed_inputs e hp hb }, he⟩

/-- 对两个财富因子的比值应用严格对数不等式，得到全局严格最优性。 -/
private theorem optimal {n : ℕ} [NeZero n] {p b : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hb : ∀ i, b i ≠ 0)
    {f g : ℝ} (hf : solvent b f) (hg : solvent b g) (hne : g ≠ f)
    (hz : score p b f = 0) : growth p b g < growth p b f := by
  have hterm (i : Fin n) :
      p i * Real.log (1 + b i * g) - p i * Real.log (1 + b i * f) <
        p i * b i / (1 + b i * f) * (g - f) := by
    have hdiv : (1 + b i * g) / (1 + b i * f) ≠ 1 := by
      intro he
      exact hne (mul_left_cancel₀ (hb i) (add_left_cancel ((div_eq_one_iff_eq (hf i).ne').mp he)))
    rw [← mul_sub, ← Real.log_div (hg i).ne' (hf i).ne']
    refine (mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos (hg i) (hf i)) hdiv) (hp i)).trans_eq ?_
    have hden := (hf i).ne'
    field_simp
    ring
  apply sub_neg.mp
  calc
    growth p b g - growth p b f =
        ∑ i, (p i * Real.log (1 + b i * g) - p i * Real.log (1 + b i * f)) :=
      by simp only [growth, Finset.sum_sub_distrib]
    _ < ∑ i, p i * b i / (1 + b i * f) * (g - f) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
    _ = 0 := by rw [← Finset.sum_mul, ← score, hz, zero_mul]

end
end Kelly

open Kelly

theorem OMA.solution : type_of% @OMA.S_mo_427684_c2.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    have hm : 5 ≤ m := by omega
    have : NeZero m := ⟨by omega⟩
    obtain ⟨x, hx, hloc⟩ := independent_in_intervals m
      (fun i => pole i.castSucc - 1) (fun i => pole i.castSucc) (fun _ => sub_lt_self _ one_pos)
    have hsep (i : Fin m) : pole i.succ < x i ∧ x i < pole i.castSucc := by
      refine ⟨lt_trans ?_ (hloc i).1, (hloc i).2⟩
      simp only [pole, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      linarith
    have hf : x 0 ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [pole] using hloc 0
    have hne (i : Fin (m + 1)) : x 0 ≠ pole i := by
      rcases pole_sign i with h | h
      · exact hf.2.ne.trans_eq h.symm
      · exact (h.trans hf.1).ne'
    have hs : solvent (@payout (m + 1)) (x 0) := payout_solvent hf
    have hz := weights_score x 0 hne
    refine ⟨weights x, payout, weights_pos hsep, weights_sum x, ?_, ?_, x 0, hf, hs,
      hz, ?_, weights_not_radical hm x hx 0⟩
    · intro i
      rw [payout, pole, one_div, ← inv_neg, neg_sub]
    · intro i j h
      exact decreasing.injective (inv_injective (neg_injective h))
    · intro g hg hgf
      have hlt := optimal (weights_pos hsep) payout_ne hs hg hgf hz
      exact ⟨fun he => hlt.not_ge (optimal (weights_pos hsep) payout_ne hg hs hgf.symm he).le,
        hlt⟩
