import OMAStatements.S_mo_344092_c2

namespace OMA.S_mo_344092_c2

open MvPolynomial Equiv Finset
noncomputable section

variable {n k d : ℕ}

private theorem detAlgorithm (T : Cube k n) : cayley T = byDeterminants T := by
  simp only [cayley, byDeterminants, Matrix.det_apply', Matrix.of_apply, mul_sum, mul_assoc]

private theorem hitsAll (f : Fin n → Fin n)
    (h : (∑ i, Finsupp.single (f i) (1 : ℕ)) = ∑ i : Fin n, Finsupp.single i 1) :
    Function.Surjective f := by
  intro j
  by_contra hmiss
  have hzero : ∀ i, f i ≠ j := fun i hij => hmiss ⟨i, hij⟩
  have he := DFunLike.congr_fun h j
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hzero] at he

private theorem pickColumns (A : Slices n) :
    mixed A = ∑ σ : Perm (Fin n), (Matrix.of fun i j => A (σ j) i j).det := by
  have hp (τ : Perm (Fin n)) (f : Fin n → Fin n) :
      (∏ j, X (f j) * C (A (f j) (τ j) j)) =
        monomial (∑ j, Finsupp.single (f j) 1) (∏ j, A (f j) (τ j) j) := by
    rw [prod_mul_distrib, mul_comm, ← map_prod, monomial_sum_index]
    rfl
  unfold mixed
  simp only [Matrix.det_apply, Matrix.of_apply, coeff_sum, coeff_smul,
    prod_univ_sum, Fintype.piFinset_univ, hp, coeff_monomial]
  rw [sum_comm (s := univ) (t := univ) (f := fun σ τ : Perm (Fin n) =>
    Perm.sign τ • ∏ j, A (σ j) (τ j) j)]
  refine sum_congr rfl fun τ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  symm
  refine Fintype.sum_of_injective (fun σ : Perm (Fin n) => (σ : Fin n → Fin n))
    Equiv.coe_fn_injective _ _ ?_ ?_
  · intro f hf
    apply if_neg
    intro he
    exact hf ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp (hitsAll f he)), rfl⟩
  · intro σ
    rw [if_pos (Equiv.sum_comp σ fun i => Finsupp.single i (1 : ℕ))]

private theorem mixedEq (A : Slices n) : mixed A = cayley (asCube A) := by
  rw [pickColumns, detAlgorithm]
  unfold byDeterminants
  refine Fintype.sum_equiv ((Equiv.inv (Perm (Fin n))).trans
    (Equiv.funUnique (Fin 1) (Perm (Fin n))).symm) _ _ ?_
  intro σ
  change _ = (∏ _ : Fin 1, ((Perm.sign σ⁻¹ : ℤ) : ℂ)) *
    (Matrix.of fun i j => A j i (σ⁻¹ j)).det
  rw [Fin.prod_univ_one, Perm.sign_inv, ← Matrix.det_permute']
  congr 1
  ext i j
  simp [Matrix.submatrix_apply]

private theorem quad (A : Slices 2) :
    quartic A = mixed A ^ 2 - 4 * (A 0).det * (A 1).det := by
  have hu : (univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [pickColumns, hu, sum_insert (by decide), sum_singleton]
  simp [quartic, Matrix.det_fin_two]
  ring

private theorem diagMixed (n : ℕ) : mixed (diagonalSlices n) = 1 := by
  have h : (Matrix.of fun i j => ∑ l : Fin n, X l * C (diagonalSlices n l i j)) =
      Matrix.diagonal (fun i => (X i : MvPolynomial (Fin n) ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagonalSlices, apply_ite]
    · simp [diagonalSlices, hij, Matrix.diagonal_apply_ne]
  unfold mixed
  rw [h, Matrix.det_diagonal]
  have hp : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ)) =
      monomial (∑ i : Fin n, Finsupp.single i 1) (1 : ℂ) :=
    (monomial_sum_one _ _).symm
  rw [hp, coeff_monomial, if_pos rfl]

private theorem factorAt (p : Cell d n) (m : Off p) (i : Fin d) (hi : m.val i ≠ p i) :
    ∃ j ∈ factors p m, j.val = Function.update p i (m.val i) := by
  have hn : Function.update p i (m.val i) ≠ p := by
    intro h
    exact hi (by simpa using congrFun h i)
  refine ⟨⟨_, hn⟩, mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have he : (univ.filter fun k => Function.update p i (m.val i) k ≠ p k) = {i} := by
      ext k
      by_cases hk : k = i <;> simp [hk, hi]
    rw [he, card_singleton]
  · intro k
    by_cases hk : k = i <;> simp [hk]

private theorem diagDegenerate (hn : 3 ≤ n) : Degenerate (tensor (diagonalSlices n)) := by
  let p : Cell 3 n := Fin.castLE hn
  let T := tensor (diagonalSlices n)
  have hinj : Function.Injective p := by
    intro i j hij
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
  have many (m : Cell 3 n) (hm : T m ≠ 0) :
      ∃ i k, i ≠ k ∧ m i ≠ p i ∧ m k ≠ p k := by
    have he : m 1 = m 2 ∧ m 0 = m 2 := by
      by_contra h
      exact hm (by simp [T, tensor, diagonalSlices, h])
    have h01 : m 0 = p 0 → m 1 ≠ p 1 := fun h h' =>
      (by decide : (0 : Fin 3) ≠ 1) (hinj (h.symm.trans (he.2.trans (he.1.symm.trans h'))))
    by_cases h : m 0 = p 0
    · exact ⟨1, 2, by decide, h01 h, fun h' =>
        (by decide : (0 : Fin 3) ≠ 2) (hinj (h.symm.trans (he.2.trans h')))⟩
    by_cases h' : m 1 = p 1
    · exact ⟨0, 2, by decide, h, fun h'' =>
        (by decide : (1 : Fin 3) ≠ 2) (hinj (h'.symm.trans (he.1.trans h'')))⟩
    exact ⟨0, 1, by decide, h, h'⟩
  have hfac (m : Off p) (hm : T m.val ≠ 0) : 1 < (factors p m).card := by
    obtain ⟨i,k,hik,hi,hk⟩ := many _ hm
    obtain ⟨u,hu,eu⟩ := factorAt p m i hi
    obtain ⟨v,hv,ev⟩ := factorAt p m k hk
    refine one_lt_card.mpr ⟨u,hu,v,hv,?_⟩
    intro huv
    apply hi
    simpa [hik] using congrFun (eu.symm.trans ((congrArg Subtype.val huv).trans ev)) i
  change Degenerate T
  refine ⟨p, 0, ?_, ?_⟩
  · have hz : T p = 0 := by
      by_contra h
      obtain ⟨i,_,_,hi,_⟩ := many p h
      exact hi rfl
    rw [hz, zero_add]
    refine sum_eq_zero fun m _ => ?_
    by_cases hm : T m.val = 0
    · exact mul_eq_zero_of_left hm _
    obtain ⟨j,hj⟩ := card_pos.mp (lt_trans Nat.zero_lt_one (hfac m hm))
    rw [prod_eq_zero hj (by rfl : (0 : Off p → ℂ) j = 0), mul_zero]
  · intro j hj
    have hz : T j.val = 0 := by
      by_contra h
      obtain ⟨i,k,hik,hi,hk⟩ := many _ h
      have hc := (mem_filter.mp hj).2
      have hlt : 1 < (univ.filter fun l => j.val l ≠ p l).card := one_lt_card.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _, hi⟩,k,mem_filter.mpr ⟨mem_univ _, hk⟩,hik⟩
      exact (ne_of_gt hlt) hc
    rw [hz, zero_add]
    refine sum_eq_zero fun m hm => ?_
    by_cases ht : T m.val = 0
    · exact mul_eq_zero_of_left ht _
    have hc : 0 < ((factors p m).erase j).card := by
      rw [card_erase_of_mem (mem_filter.mp hm).2.2]
      exact Nat.sub_pos_of_lt (hfac m ht)
    obtain ⟨l,hl⟩ := card_pos.mp hc
    rw [prod_eq_zero hl (by rfl : (0 : Off p → ℂ) l = 0), mul_zero]

private theorem offChart {R : Type} [CommRing R] (p : Cell d n) (z : Off p → R)
    (j : Off p) : chart p z j.val = fill p z j := by
  simp [chart, j.property]

private theorem partialCongr (p : Cell d n) (a x z : Off p → ℂ)
    (ha : ∀ j, j ∉ singles p → a j = z j) (hx : ∀ j ∈ singles p, x j = z j)
    (j : Off p) : higherPartial p a x j = higherPartial p z z j := by
  refine sum_congr rfl fun m hm => ?_
  rw [ha m (mem_filter.mp hm).2.1]
  congr 1
  exact prod_congr rfl fun l hl => hx l (mem_filter.mp (mem_of_mem_erase hl)).1

private theorem chartDegenerate (p : Cell d n) (z : Off p → ℂ) :
    Degenerate (chart p z) := by
  refine ⟨p, z, ?_, ?_⟩
  · simp only [offChart]
    rw [chart, dif_neg (not_not.mpr rfl), neg_add_cancel]
  · intro j hj
    simp only [offChart]
    rw [partialCongr p (fill p z) z z (fun m hm => if_neg hm) (fun _ _ => rfl),
      fill, if_pos hj, neg_add_cancel]

private theorem cover {T : Cell d n → ℂ} (h : Degenerate T) :
    ∃ (p : Cell d n) (z : Off p → ℂ), T = chart p z := by
  obtain ⟨p, x, hval, hder⟩ := h
  let z : Off p → ℂ := fun j => if j ∈ singles p then x j else T j.val
  have hx : ∀ j ∈ singles p, x j = z j := fun j hj => (if_pos hj).symm
  have ha : ∀ j, j ∉ singles p → T j.val = z j := fun j hj => (if_neg hj).symm
  have he : (fun j : Off p => T j.val) = fill p z := by
    funext j
    unfold fill
    split
    · rename_i hj
      rw [← partialCongr p (fun m => T m.val) x z ha hx]
      exact eq_neg_of_add_eq_zero_left (hder j hj)
    · exact ha _ ‹_›
  refine ⟨p, z, ?_⟩
  funext m
  by_cases hm : m ≠ p
  · rw [chart, dif_pos hm, ← he]
  · have : m = p := not_ne_iff.mp hm
    subst m
    rw [chart, dif_neg (not_not.mpr rfl), ← he]
    refine (eq_neg_of_add_eq_zero_left hval).trans (congrArg Neg.neg ?_)
    refine sum_congr rfl fun j _ => ?_
    congr 1
    exact prod_congr rfl fun l hl => hx l (mem_filter.mp hl).1

private theorem chartEval (p : Cell d n) (z : Off p → ℂ) (m : Cell d n) :
    aeval z (chart p (X : Off p → MvPolynomial (Off p) ℚ) m) = chart p z m := by
  by_cases h : m ≠ p
  · by_cases hj : (⟨m, h⟩ : Off p) ∈ singles p <;>
      simp [chart, h, fill, hj, higherPartial, map_prod, map_sum]
  · simp [chart, h, fill, higherPartial, nonconstant, apply_ite, map_prod, map_sum]

private theorem substitution (P : Equation d n) (p : Cell d n) (z : Off p → ℂ) :
    aeval z (aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ)) P) =
      aeval (chart p z) P := by
  rw [comp_aeval_apply]
  simp only [chartEval]

private theorem exactSystem {b : ℕ} (P : restrictTotalDegree (Cell d n) ℚ b) :
    system d n b P = 0 ↔ Vanishes P.val := by
  constructor
  · intro h T hT
    obtain ⟨p, z, rfl⟩ := cover hT
    have hp : aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ)) P.val = 0 :=
      congrFun h p
    rw [← substitution, hp, map_zero]
  · intro h
    funext p
    change aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ)) P.val = 0
    apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    apply MvPolynomial.funext
    intro z
    rw [map_zero, map_zero, eval_map, ← aeval_def, substitution]
    exact h _ (chartDegenerate p z)

private theorem supportLe {b : ℕ} (P : restrictTotalDegree (Cell d n) ℚ b) :
    P.val.support ⊆ powers d n b := by
  intro e he
  have h := (mem_restrictDegree _ _ _).mp
    (restrictTotalDegree_le_restrictDegree _ _ b P.property) e he
  refine mem_filter.mpr ⟨?_, ((mem_restrictSupport_iff ℚ).mp P.property) he⟩
  refine mem_image.mpr ⟨fun i => ⟨e i, Nat.lt_succ_of_le (h i)⟩, mem_univ _, ?_⟩
  exact Finsupp.equivFunOnFinite.symm_apply_apply e

private theorem expandInPowers {b : ℕ} (P : restrictTotalDegree (Cell d n) ℚ b) :
    P.val = ∑ e : powers d n b, coordinates d n b P e • monomial e.val (1 : ℚ) := by
  simp only [coordinates, smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [sum_coe_sort (powers d n b) (fun e => monomial e (coeff e P.val))]
  refine P.val.as_sum.trans (sum_subset (f := fun e => monomial e (coeff e P.val)) (supportLe P) ?_)
  intro e _ he
  rw [notMem_support_iff.mp he, map_zero]

private theorem coordsBij (d n b : ℕ) : Function.Bijective (coordinates d n b) := by
  constructor
  · intro P Q h
    apply Subtype.ext
    rw [expandInPowers P, expandInPowers Q, h]
  · intro v
    let P : Equation d n := ∑ e : powers d n b, monomial e.val (v e)
    have hp : P ∈ restrictTotalDegree (Cell d n) ℚ b := by
      apply Submodule.sum_mem
      intro e _
      exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl (mem_filter.mp e.property).2)
    refine ⟨⟨P, hp⟩, ?_⟩
    funext j
    change coeff j.val P = v j
    simp [P, coeff_sum, coeff_monomial]

private theorem systemCoeff {b : ℕ} (P : restrictTotalDegree (Cell d n) ℚ b)
    (p : Cell d n) (r : Off p →₀ ℕ) :
    coeff r (system d n b P p) =
      ∑ e : powers d n b, coeff r (columnPoly p e.val) * coordinates d n b P e := by
  change coeff r (aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ)) P.val) = _
  rw [expandInPowers P, map_sum, coeff_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rfl

private theorem finiteSystem {b : ℕ} (P : restrictTotalDegree (Cell d n) ℚ b) :
    (elimination d n b).mulVec (coordinates d n b P) = 0 ↔ system d n b P = 0 := by
  constructor
  · intro h
    funext p
    apply MvPolynomial.ext
    intro r
    change coeff r (system d n b P p) = coeff r 0
    rw [coeff_zero, systemCoeff]
    by_cases hr : r ∈ rows p b
    · exact congrFun h ⟨p, ⟨r, hr⟩⟩
    · apply sum_eq_zero
      intro e _
      have hn : r ∉ (columnPoly p e.val).support :=
        fun he => hr (mem_biUnion.mpr ⟨e.val, e.property, he⟩)
      rw [notMem_support_iff.mp hn, zero_mul]
  · intro h
    funext r
    have hc := systemCoeff P r.1 r.2.val
    rw [h, Pi.zero_apply, coeff_zero] at hc
    exact hc.symm

/- 每个图只有 N-1 个参数，故 N 个坐标多项式代数相关。 -/
private theorem chartRelation (p : Cell d n) :
    ∃ P : Equation d n, P ≠ 0 ∧
      aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ)) P = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent ℚ (chart p (X : Off p → MvPolynomial (Off p) ℚ)) :=
    algebraicIndependent_iff.mpr fun P hP => by
      by_contra hn
      exact h P hn hP
  have hc := hi.cardinalMk_le_trdeg
  have hlt : Fintype.card (Off p) < Fintype.card (Cell d n) :=
    Fintype.card_subtype_lt (p := fun m => m ≠ p) (x := p) (not_not.mpr rfl)
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Cardinal.mk_fintype, Nat.cast_le] at hc
  exact (not_lt_of_ge hc) hlt

private theorem hasRelation (d n : ℕ) :
    ∃ Q : Equation d n, Q ≠ 0 ∧ Vanishes Q := by
  choose P hn he using (chartRelation (d := d) (n := n))
  refine ⟨∏ p, P p, prod_ne_zero_iff.mpr fun p _ => hn p, ?_⟩
  intro T hT
  obtain ⟨p, z, rfl⟩ := cover hT
  rw [map_prod]
  apply prod_eq_zero (mem_univ p)
  rw [← substitution, he, map_zero]

private theorem terminates (d n : ℕ) :
    ∃ (b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b), FirstKernel b P := by
  classical
  have ex : ∃ b : ℕ, ∃ P : restrictTotalDegree (Cell d n) ℚ b,
      P ≠ 0 ∧ system d n b P = 0 := by
    obtain ⟨Q, hn, hv⟩ := hasRelation d n
    let P : restrictTotalDegree (Cell d n) ℚ Q.totalDegree :=
      ⟨Q, (mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
    exact ⟨_, P, fun h => hn (congrArg Subtype.val h), (exactSystem P).mpr hv⟩
  obtain ⟨P, hn, he⟩ := Nat.find_spec ex
  refine ⟨_, P, hn, he, fun a ha => LinearMap.ker_eq_bot'.mpr ?_⟩
  intro Q hQ
  by_contra hnQ
  exact Nat.find_min ex ha ⟨Q, hnQ, hQ⟩

private theorem leastDegree {b : ℕ} {P : restrictTotalDegree (Cell d n) ℚ b}
    (hf : FirstKernel b P) (Q : Equation d n) (hn : Q ≠ 0) (hv : Vanishes Q) :
    b ≤ Q.totalDegree := by
  by_contra! h
  let q : restrictTotalDegree (Cell d n) ℚ Q.totalDegree :=
    ⟨Q, (mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  have hq := LinearMap.ker_eq_bot'.mp (hf.2.2 _ h) q ((exactSystem q).mpr hv)
  exact hn (congrArg Subtype.val hq)

private theorem identifies {b : ℕ} {P : restrictTotalDegree (Cell d n) ℚ b}
    (hf : FirstKernel b P) (H : Equation d n) (hg : IsGKZ H) :
    ∃ c : ℚ, c ≠ 0 ∧ P.val = C c * H := by
  have hd := leastDegree hf H hg.1 ((hg.2 H).mpr dvd_rfl)
  have he := (mem_restrictTotalDegree _ _ _).mp P.property
  obtain ⟨Q, hQ⟩ := (hg.2 P.val).mp ((exactSystem P).mp hf.2.1)
  have hn : Q ≠ 0 := by
    intro hz
    apply hf.1
    apply Subtype.ext
    rw [hQ, hz, mul_zero]
    rfl
  rw [hQ, totalDegree_mul_of_isDomain hg.1 hn] at he
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro hz
    exact hn (hc.trans (by rw [hz, map_zero]))
  · rw [hQ, ← hc, mul_comm]

end
end OMA.S_mo_344092_c2

open OMA.S_mo_344092_c2

theorem OMA.solution : type_of% @OMA.S_mo_344092_c2.main := by
  refine ⟨fun _ A => mixedEq A, fun _ _ T => detAlgorithm T, quad,
    fun n hn => ⟨diagMixed n, diagDegenerate hn⟩, ?_⟩
  intro d n _ _
  refine ⟨coordsBij d n, fun _ P => finiteSystem P, fun _ P => exactSystem P, terminates d n, ?_⟩
  intro b P hf
  exact ⟨(exactSystem P).mp hf.2.1, leastDegree hf, identifies hf⟩
