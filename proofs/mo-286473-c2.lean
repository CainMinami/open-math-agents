import OMAStatements.S_mo_286473_c2

open MvPolynomial Module
namespace OMA.S_mo_286473_c2

variable {n : ℕ}

private noncomputable def G (f : (MvPolynomial (Fin n) ℝ)) (i : Fin n) := pderiv i f
private noncomputable def D (f : (MvPolynomial (Fin n) ℝ)) := ∑ i, G f i

private theorem coeffG (f : (MvPolynomial (Fin n) ℝ)) (i : Fin n) (m : Fin n →₀ ℕ) :
    coeff m (G f i) = raised f i m := coeff_pderiv f m

private theorem coeffD (f : (MvPolynomial (Fin n) ℝ)) (m : Fin n →₀ ℕ) : coeff m (D f) = S f m := by
  simp only [D, coeff_sum, coeffG, S]

private theorem coeffE (f : (MvPolynomial (Fin n) ℝ)) (m : Fin n →₀ ℕ) : coeff m (E f) = T f m := by
  rw [E, coeff_sum, T]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul']
  split
  next h =>
    have hi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi),
      coeff_pderiv, raised, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hi]
    ring
  next h => simp [Finsupp.notMem_support_iff.mp h]

private noncomputable def L (f : (MvPolynomial (Fin n) ℝ)) :=
  (Fintype.linearCombination ℝ (G f)).coprod (LinearMap.toSpanSingleton ℝ (MvPolynomial (Fin n) ℝ) (E f))

private noncomputable def B (f : (MvPolynomial (Fin n) ℝ)) :=
  (LinearMap.toSpanSingleton ℝ (MvPolynomial (Fin n) ℝ) (D f)).coprod (LinearMap.toSpanSingleton ℝ (MvPolynomial (Fin n) ℝ) (E f))

private noncomputable def diagMap (n : ℕ) : (ℝ × ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) where
  toFun x := (fun _ => x.1, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem diag_apply (f : (MvPolynomial (Fin n) ℝ)) (x : ℝ × ℝ) : L f (diagMap n x) = B f x := by
  change (∑ i, x.1 • G f i) + x.2 • E f = x.1 • D f + x.2 • E f
  rw [D, Finset.smul_sum]

private theorem invariant (f : (MvPolynomial (Fin n) ℝ)) (hf : f.IsSymmetric) (e : Equiv.Perm (Fin n)) :
    rename e (E f) = E f := by
  unfold E
  rw [map_sum]
  simp_rw [map_mul, rename_X, ← pderiv_rename e.injective, hf e]
  exact Equiv.sum_comp e (fun i => X i * pderiv i (pderiv i f))

private theorem equal_weights (f : (MvPolynomial (Fin n) ℝ)) (hf : f.IsSymmetric)
    (x : (Fin n → ℝ) × ℝ) (hx : L f x = 0)
    (i j : Fin n) (hne : G f i ≠ G f j) : x.1 i = x.1 j := by
  have hij : i ≠ j := fun h => hne (congrArg (G f) h)
  let e := Equiv.swap i j
  change (∑ k, x.1 k • G f k) + x.2 • E f = 0 at hx
  have hg (k : Fin n) : rename e (G f k) = G f (e k) := by
    rw [G, ← pderiv_rename e.injective, hf e, G]
  have hy := congrArg (rename e : (MvPolynomial (Fin n) ℝ) →ₐ[ℝ] (MvPolynomial (Fin n) ℝ)) hx
  simp only [map_add, map_sum, map_smul, hg, invariant f hf e, map_zero] at hy
  have hs : (∑ k, (x.1 k • G f k - x.1 k • G f (e k))) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact add_right_cancel (hx.trans hy.symm)
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n))) (by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [show e k = k from Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self])] at hs
  rw [Finset.sum_pair hij, show e i = j from Equiv.swap_apply_left i j,
    show e j = i from Equiv.swap_apply_right i j] at hs
  have hz : (x.1 i - x.1 j) • (G f i - G f j) = 0 := by
    rw [sub_smul, smul_sub, smul_sub, ← hs]
    abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne))

private theorem rank_varied (f : (MvPolynomial (Fin n) ℝ)) (hf : f.IsSymmetric)
    (i j : Fin n) (hne : G f i ≠ G f j) :
    finrank ℝ (L f).range = n - 1 + finrank ℝ (B f).range := by
  have hinj : Function.Injective (diagMap n) := by
    intro a b h
    exact Prod.ext (congrArg (fun z : (Fin n → ℝ) × ℝ => z.1 i) h) (congrArg (fun z : (Fin n → ℝ) × ℝ => z.2) h)
  have hk : (L f).ker = (B f).ker.map (diagMap n) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_map]
    constructor
    · intro hx
      have he : diagMap n (x.1 i, x.2) = x := by
        refine Prod.ext (funext fun k => ?_) rfl
        change x.1 i = x.1 k
        by_cases h : G f i = G f k
        · exact (equal_weights f hf x hx i j hne).trans
            (equal_weights f hf x hx k j (h ▸ hne)).symm
        exact equal_weights f hf x hx i k h
      exact ⟨_, LinearMap.mem_ker.mpr (by rw [← diag_apply, he, hx]), he⟩
    · rintro ⟨a, ha, rfl⟩
      rw [diag_apply]
      exact ha
  have hl := (L f).finrank_range_add_finrank_ker
  have hb := (B f).finrank_range_add_finrank_ker
  rw [hk, ← (Submodule.equivMapOfInjective _ hinj (B f).ker).finrank_eq] at hl
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hl hb
  have := i.isLt
  omega

private theorem rank_flat (f : (MvPolynomial (Fin n) ℝ)) (hn : 0 < n) (h : ∀ i j, G f i = G f j) :
    (L f).range = (B f).range := by
  let i : Fin n := ⟨0, hn⟩
  have hd : D f = (n : ℝ) • G f i := by
    unfold D
    calc
      _ = ∑ _k : Fin n, G f i := Finset.sum_congr rfl (fun k _ => h k i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨((∑ k, x.1 k) / n, x.2), ?_⟩
    change ((∑ k, x.1 k) / n) • D f + x.2 • E f =
      (∑ k, x.1 k • G f k) + x.2 • E f
    rw [hd, smul_smul, div_mul_cancel₀ _ (by exact_mod_cast hn.ne'), Finset.sum_smul]
    exact congrArg (· + x.2 • E f) (Finset.sum_congr rfl fun k _ => by rw [h k i])
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, diag_apply f x⟩

open Classical in
private theorem rank_pair (f : (MvPolynomial (Fin n) ℝ)) :
    finrank ℝ (B f).range =
      (if (∀ m, S f m = 0) ∧ (∀ m, T f m = 0) then 0
       else if ∀ m k, S f m * T f k = S f k * T f m then 1 else 2) := by
  have hd : (∀ m, S f m = 0) ↔ D f = 0 := by
    rw [MvPolynomial.eq_zero_iff]; simp only [coeffD]
  have he : (∀ m, T f m = 0) ↔ E f = 0 := by
    rw [MvPolynomial.eq_zero_iff]; simp only [coeffE]
  rw [B, LinearMap.range_coprod, LinearMap.range_toSpanSingleton,
    LinearMap.range_toSpanSingleton]
  by_cases h : D f = 0
  · have hz := hd.mpr h
    have hm : ∀ m k, S f m * T f k = S f k * T f m := by simp [hz]
    by_cases g : E f = 0
    · simp [hz, he.mpr g, h, g]
    · rw [if_neg (fun a => g (he.mp a.2)), if_pos hm, h,
        Submodule.span_singleton_eq_bot.mpr rfl, bot_sup_eq, finrank_span_singleton g]
  rw [if_neg (fun a => h (hd.mp a.1))]
  have hm : (∀ m k, S f m * T f k = S f k * T f m) ↔
      E f ∈ Submodule.span ℝ {D f} := by
    rw [Submodule.mem_span_singleton]
    constructor
    · intro eq
      obtain ⟨m, hne⟩ := not_forall.mp (mt hd.mp h)
      refine ⟨T f m / S f m, ?_⟩
      apply MvPolynomial.ext
      intro k
      rw [coeff_smul, coeffD, coeffE, smul_eq_mul, div_mul_eq_mul_div,
        div_eq_iff hne, mul_comm, ← eq m k, mul_comm]
    · rintro ⟨a, ha⟩
      have ht (m) : T f m = a * S f m := by
        rw [← coeffE, ← ha, coeff_smul, coeffD, smul_eq_mul]
      intro m k
      rw [ht, ht]
      ring
  split
  next hmin =>
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr (hm.mp hmin)),
      finrank_span_singleton h]
  next hmin =>
    have hn := mt hm.mpr hmin
    have he0 : E f ≠ 0 := fun heq => hn (by rw [heq]; exact Submodule.zero_mem _)
    have hr := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {D f}) (Submodule.span ℝ {E f})
    rw [(Submodule.disjoint_span_singleton_of_notMem hn).eq_bot,
      finrank_bot, add_zero, finrank_span_singleton h, finrank_span_singleton he0] at hr
    exact hr

end OMA.S_mo_286473_c2

open OMA.S_mo_286473_c2

theorem OMA.solution : type_of% @OMA.S_mo_286473_c2.main := by
  intro n d hn _hd f _hom hf
  have hr : (L f).range = Submodule.span ℝ (A f) := by
    rw [L, LinearMap.range_coprod, Fintype.range_linearCombination,
      LinearMap.range_toSpanSingleton, A, Submodule.span_union]
    rfl
  suffices h : finrank ℝ (L f).range = score f by rw [← hr, h]
  rw [score, ← rank_pair]
  split
  next h =>
    obtain ⟨i, j, m, hm⟩ := h
    apply rank_varied f hf i j
    intro he
    exact hm (by rw [← coeffG, ← coeffG, he])
  next h =>
    rw [zero_add, rank_flat f hn]
    intro i j
    apply MvPolynomial.ext
    intro m
    rw [coeffG, coeffG]
    exact by_contra fun hne => h ⟨i, j, m, hne⟩
