import OMAStatements.S_mo_317687_c2

open Polynomial IntermediateField OMA.S_mo_317687_c2

/-!
反例采用 Beals、Wetherell 和 Zieve 在《Polynomials with a common composite》
中使用的根重数方法。这里直接比较有理函数交叉相乘后的多项式。
-/
namespace Counterexample317687

private lemma good (f : Polynomial (ZMod 2)) (hd : derivative f ≠ 0) :
    SubFunctionField (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f⟯ ∧ Algebra.IsSeparable (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f⟯ (RatFunc (ZMod 2)) := by
  have hn : ¬ ∃ c, algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f = RatFunc.C c := by
    rintro ⟨c,h⟩
    rw [← RatFunc.algebraMap_C] at h
    exact hd (by rw [RatFunc.algebraMap_injective _ h, derivative_C])
  refine ⟨⟨IntermediateField.fg_adjoin_of_finite (Set.finite_singleton _), algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f,
    mem_adjoin_simple_self _ _, RatFunc.transcendental_of_ne_C _ hn⟩, ?_⟩
  let E := (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f⟯
  apply (IntermediateField.isSeparable_top E (RatFunc (ZMod 2))).mp
  rw [← RatFunc.IntermediateField.adjoin_X E,
    IntermediateField.isSeparable_adjoin_simple_iff_isSeparable]
  apply Polynomial.Separable.of_dvd _ (minpoly.dvd E _ (RatFunc.minpolyX_aeval_X (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f)))
  apply (separable_iff_derivative_ne_zero (RatFunc.irreducible_minpolyX _ hn)).mpr
  simpa [RatFunc.minpolyX, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    derivative_map] using (Polynomial.map_ne_zero (f := algebraMap (ZMod 2) E) hd)

private lemma factor (p : Polynomial (ZMod 2)) (hp : p ≠ 0) :
    ∃ u : Polynomial (ZMod 2), p = X ^ p.rootMultiplicity 0 * u ∧ u.eval 0 ≠ 0 := by
  obtain ⟨u,h,hu⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨u, by simpa using h, mt dvd_iff_isRoot.mpr hu⟩

private lemma compOrder (p f : Polynomial (ZMod 2)) (a : (ZMod 2)) (ha : f.eval a = 0)
    (h : p.comp f ≠ 0) :
    (p.comp f).rootMultiplicity a = p.rootMultiplicity 0 * f.rootMultiplicity a := by
  obtain ⟨u,hu,hu0⟩ := factor p (by intro e; simp [e] at h)
  have e : p.comp f = f ^ p.rootMultiplicity 0 * u.comp f := by
    conv => lhs; rw [hu, mul_comp, pow_comp, X_comp]
  rw [e] at h ⊢
  rw [rootMultiplicity_mul h, rootMultiplicity_eq_zero (p := u.comp f) (x := a)
    (by simp [IsRoot, eval_comp, ha, hu0]), add_zero]
  have hn := left_ne_zero_of_mul h
  clear h e hu
  generalize p.rootMultiplicity 0 = n at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hn ⊢
    rw [rootMultiplicity_mul hn, ih (left_ne_zero_of_mul hn), Nat.succ_mul]

private noncomputable def f : Polynomial (ZMod 2) := (X - C 0) * (X - C 1)
private noncomputable def g : Polynomial (ZMod 2) := (X - C 0) * f

private lemma reprOf (d : Polynomial (ZMod 2)) (z : (RatFunc (ZMod 2))) (hz : z ∈ (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) d⟯) :
    ∃ p q : Polynomial (ZMod 2), z = algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (p.comp d) / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (q.comp d) := by
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff (ZMod 2) z).mp hz
  refine ⟨p,q,?_⟩
  simpa only [← RatFunc.aeval_X_left_eq_algebraMap, aeval_comp] using h

/-- 在 0 和 1 处比较重数。两次比较中 f 的贡献相同，而 g 的贡献相差一倍。 -/
private lemma equalOrder (p q : Polynomial (ZMod 2)) (hn : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (p.comp f) / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (q.comp f) ≠ 0)
    (hz : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (p.comp f) / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (q.comp f) ∈ (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) g⟯) :
    p.rootMultiplicity 0 = q.rootMultiplicity 0 := by
  obtain ⟨r,s,he⟩ := reprOf g _ hz
  have hn' := he ▸ hn
  have nonzero (a b : Polynomial (ZMod 2)) (h : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) a / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> intro e <;> simp [e] at h
  obtain ⟨hp,hq⟩ := nonzero _ _ hn
  obtain ⟨hr,hs⟩ := nonzero _ _ hn'
  have eq : p.comp f * s.comp g = r.comp g * q.comp f := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero hq)
      (RatFunc.algebraMap_ne_zero hs)).mp he
  have h (a : (ZMod 2)) (ha : f.eval a = 0) :
      p.rootMultiplicity 0 * f.rootMultiplicity a + s.rootMultiplicity 0 * g.rootMultiplicity a =
      r.rootMultiplicity 0 * g.rootMultiplicity a + q.rootMultiplicity 0 * f.rootMultiplicity a := by
    have hb : g.eval a = 0 := by simp [g,ha]
    have e := congrArg (rootMultiplicity a) eq
    rwa [rootMultiplicity_mul (mul_ne_zero hp hs), rootMultiplicity_mul (mul_ne_zero hr hq),
      compOrder _ _ _ ha hp, compOrder _ _ _ ha hq, compOrder _ _ _ hb hr,
      compOrder _ _ _ hb hs] at e
  have h0 := h 0 (by simp [f])
  have h1 := h 1 (by simp [f])
  have hf : f ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hg : g ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hf
  have mf (a : (ZMod 2)) : f.rootMultiplicity a = (if a = 0 then 1 else 0) +
      (if a = 1 then 1 else 0) := by
    unfold f at *
    rw [rootMultiplicity_mul hf, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
  have mg (a : (ZMod 2)) : g.rootMultiplicity a = (if a = 0 then 1 else 0) + f.rootMultiplicity a := by
    unfold g at *
    rw [rootMultiplicity_mul hg, rootMultiplicity_X_sub_C]
  simp [mg,mf] at h0 h1
  omega

private lemma ambient : FiniteDimensional (ZMod 2)⟮(RatFunc.X : (RatFunc (ZMod 2)))⟯ (RatFunc (ZMod 2)) := by
  rw [RatFunc.adjoin_X]
  exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField (ZMod 2) (RatFunc (ZMod 2))) (RatFunc (ZMod 2)))
    (fun x => ⟨⟨x, trivial⟩,rfl⟩)

private lemma df : derivative f ≠ 0 := by
  intro h
  have e := congrArg (eval (1 : (ZMod 2))) h
  simp [f] at e

private lemma dg : derivative g ≠ 0 := by
  intro h
  have e := congrArg (eval (1 : (ZMod 2))) h
  simp [g,f] at e

private lemma noTrans (z : (RatFunc (ZMod 2))) (hz : z ∈ (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) f⟯ ⊓ (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) g⟯) (ht : Transcendental (ZMod 2) z) :
    False := by
  have hz0 : z ≠ 0 := by
    intro e
    exact ht (by rw [e]; exact isAlgebraic_zero)
  have hzG : z ∈ (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) g⟯ := hz.2
  obtain ⟨p,q,h⟩ := reprOf f z hz.1
  have hn := hz0
  rw [h] at hn
  have he := equalOrder p q hn (h ▸ hzG)
  obtain ⟨u,hu,hu0⟩ := factor p (by intro e; simp [e] at hn)
  obtain ⟨v,hv,hv0⟩ := factor q (by intro e; simp [e] at hn)
  rw [hu,hv,he, mul_comp,mul_comp,pow_comp,X_comp,map_mul,map_mul] at h
  have hfac : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (f ^ q.rootMultiplicity 0) ≠ 0 := by
    intro e
    simp [e] at h
    exact hz0 h
  rw [mul_div_mul_left _ _ hfac] at h
  have hvn : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (v.comp f) ≠ 0 := by
    intro e
    simp [e] at h
    exact hz0 h
  -- 消去共同幂后减去在 0 处的值，得到分子在 0 处消失而分母不消失的表示。
  let c := u.eval 0 / v.eval 0
  let w := u - C c * v
  have hw : w.eval 0 = 0 := by simp [w,c,div_mul_cancel₀ _ hv0]
  have hsub : z - algebraMap (ZMod 2) (RatFunc (ZMod 2)) c = algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (w.comp f) / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (v.comp f) := by
    rw [h, div_sub' hvn, mul_comm _ (algebraMap (ZMod 2) (RatFunc (ZMod 2)) c)]
    simp only [w, sub_comp, mul_comp, C_comp, map_sub, map_mul, RatFunc.algebraMap_C]
    rfl
  have hne : z - algebraMap (ZMod 2) (RatFunc (ZMod 2)) c ≠ 0 := by
    intro e
    exact ht (by rw [sub_eq_zero.mp e]; exact isAlgebraic_algebraMap c)
  have hm : z - algebraMap (ZMod 2) (RatFunc (ZMod 2)) c ∈ (ZMod 2)⟮algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) g⟯ :=
    sub_mem hzG (IntermediateField.algebraMap_mem _ _)
  rw [hsub] at hne hm
  have hzero := equalOrder w v hne hm
  rw [rootMultiplicity_eq_zero (p := v) hv0] at hzero
  have hwn : w ≠ 0 := by intro e; simp [e] at hne
  exact (Nat.ne_of_gt ((rootMultiplicity_pos hwn).mpr hw)) hzero

end Counterexample317687

open Counterexample317687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317687_c2.main) := by
  intro h
  obtain ⟨hf,sf⟩ := good f df
  obtain ⟨hg,sg⟩ := good g dg
  obtain ⟨_,z,hz,ht⟩ := h (ZMod 2) (RatFunc (ZMod 2))
    ⟨RatFunc.X, RatFunc.transcendental_X, ambient⟩ _ _ hf hg sf sg
  exact noTrans z hz ht
