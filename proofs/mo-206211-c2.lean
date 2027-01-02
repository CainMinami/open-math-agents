import OMAStatements.S_mo_206211_c2

open Module OMA.S_mo_206211_c2

namespace BunnityProof

variable {n d : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem attainable_le [FiniteDimensional K V]
    (f : MultilinearMap K (fun _ : Fin n => V) K) (U : Fin n → Submodule K V)
    (hU : ∀ i, U i ≠ ⊥) (hz : ∀ v : Fin n → V, (∀ i, v i ∈ U i) → f v = 0) :
    ∑ i, finrank K (U i) ≤ bunnity f := by
  unfold bunnity
  refine le_csSup ?_ ⟨U, hU, hz, rfl⟩
  refine ⟨∑ _ : Fin n, finrank K V, ?_⟩
  rintro m ⟨W, _, _, rfl⟩
  exact Finset.sum_le_sum fun i _ => (W i).finrank_le

section Formula

variable (b : Basis (Fin d) K V) (f : MultilinearMap K (fun _ : Fin n => V) K)

private theorem expand (x : Fin n → Fin d → K) :
    f (fun i => ∑ k, x i k • b k) =
      ∑ a : Fin n → Fin d, (∏ i, x i (a i)) * coefficients b f a := by
  rw [f.map_sum (fun i k => x i k • b k)]
  apply Finset.sum_congr rfl
  intro a _
  rw [f.map_smul_univ, smul_eq_mul]
  rfl

private theorem to_equations (U : Fin n → Submodule K V)
    (hz : ∀ v : Fin n → V, (∀ i, v i ∈ U i) → f v = 0)
    (r : Fin n → Fin (d+1)) (B : ∀ i, Basis (Fin (r i).val) K (U i)) :
    equations (coefficients b f) r := by
  choose g hg using fun i j => ((B i).coord j).exists_extend
  let x := fun i j => fun k => b.repr ((B i j : U i) : V) k
  refine ⟨x, fun i j k => g i j (b k), ?_, ?_⟩
  · intro i j l
    have h := LinearMap.congr_fun (hg i j) (B i l)
    change g i j (B i l : V) = (B i).coord j (B i l) at h
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h
    rw [← h]
    conv_rhs => rw [← b.sum_repr (B i l : V)]
    simp only [map_sum, map_smul, smul_eq_mul, x]
  · intro t
    rw [← expand b f (fun i => x i (t i))]
    apply hz
    intro i
    simp only [x, Basis.sum_repr]
    exact (B i (t i)).property

private theorem from_equations [FiniteDimensional K V]
    (r : Fin n → Fin (d+1)) (hr : ∀ i, 0 < (r i).val)
    (he : equations (coefficients b f) r) :
    ∑ i, (r i).val ≤ bunnity f := by
  obtain ⟨x, y, hxy, hx⟩ := he
  let v := fun i l => ∑ k, x i l k • b k
  have hi (i : Fin n) : LinearIndependent K (v i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    let g : V →ₗ[K] K := b.constr K (y i j)
    have h (l) : g (v i l) = if l = j then 1 else 0 := by
      simp only [v, map_sum, map_smul, smul_eq_mul, g, Basis.constr_basis, hxy]
    have e := congrArg g hc
    simpa [map_sum, h] using e
  let U := fun i => Submodule.span K (Set.range (v i))
  let B : ∀ i, Basis (Fin (r i).val) K (U i) := fun i => Basis.span (hi i)
  have hdim (i) : finrank K (U i) = (r i).val := by
    rw [finrank_eq_card_basis (B i), Fintype.card_fin]
  simp_rw [← hdim]
  apply attainable_le f U
  · intro i
    apply Submodule.nontrivial_iff_ne_bot.mp
    exact Module.nontrivial_of_finrank_pos (by rw [hdim]; exact hr i : 0 < finrank K (U i))
  · have hzero : f.compLinearMap (fun i => (U i).subtype) = 0 := by
      apply Basis.ext_multilinear B
      intro t
      change f (fun i => (B i (t i) : V)) = 0
      rw [show (fun i => (B i (t i) : V)) = (fun i => v i (t i)) from
        funext fun i => Basis.coe_span_apply (hi i) (t i)]
      exact (expand b f (fun i => x i (t i))).trans (hx t)
    intro z hz
    exact DFunLike.congr_fun hzero (fun i => ⟨z i, hz i⟩)

private theorem formula_eq [FiniteDimensional K V] :
    bunnity f = formula (coefficients b f) := by
  classical
  unfold formula search
  apply le_antisymm
  · unfold bunnity
    apply csSup_le'
    rintro m ⟨U, hu, hz, rfl⟩
    have hd : finrank K V = d := by rw [finrank_eq_card_basis b, Fintype.card_fin]
    let r : Fin n → Fin (d+1) := fun i =>
      ⟨finrank K (U i), Nat.lt_succ_of_le ((U i).finrank_le.trans_eq hd)⟩
    have hr (i) : 0 < (r i).val := by
      let := Submodule.nontrivial_iff_ne_bot.mpr (hu i)
      exact Module.finrank_pos (R := K) (M := U i)
    have he := to_equations b f U hz r (fun i => Module.finBasis K (U i))
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ r))
    rw [if_pos ⟨hr, decide_eq_true he⟩]
  · apply Finset.sup_le
    intro r _
    split
    · next h => exact from_equations b f r h.1 (of_decide_eq_true h.2)
    · exact Nat.zero_le _

end Formula

/- 在二次代数 K[T]/(T²+1) 上取乘积的常数项。 -/
private abbrev Plane (K : Type) [Field K] := QuadraticAlgebra K (-1) 0

private def form (K : Type) [Field K] (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => Plane K) K :=
  (QuadraticAlgebra.reₗ (-1) 0).compMultilinearMap
    (MultilinearMap.mkPiAlgebra K (Fin n) (Plane K))

private theorem form_apply (v : Fin n → Plane K) :
    form K n v = (∏ i, v i).re := rfl

local instance nonsplit : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r => by nlinarith [sq_nonneg r]⟩

/- 在有理数上，若某一槽是整个平面，其他槽的非零向量之积可逆。 -/
private theorem rational_bound (n : ℕ) : bunnity (form ℚ n) ≤ n := by
  unfold bunnity
  apply csSup_le'
  rintro m ⟨U, hu, hz, rfl⟩
  choose x hx hne using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hu i)
  have hproper (i) : U i ≠ ⊤ := by
    intro hi
    let p := ∏ j ∈ Finset.univ \ {i}, x j
    have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne j
    have h := hz (Function.update x i p⁻¹) (by
      intro j
      by_cases hji : j = i
      · subst j
        rw [hi]
        exact Submodule.mem_top
      · rw [Function.update_of_ne hji]
        exact hx j)
    rw [form_apply, Finset.prod_update_of_mem (Finset.mem_univ i), inv_mul_cancel₀ hp] at h
    exact one_ne_zero (α := ℚ) h
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by
      have h := Submodule.finrank_lt (hproper i)
      rw [QuadraticAlgebra.finrank_eq_two] at h
      omega
    _ = n := by simp

/- 若 -1 有平方根，两个非零的零因子给出两条直线，其余槽可任取。 -/
private theorem split_bound (hn : 3 ≤ n) (z : K) (hz : z ^ 2 = -1) :
    n < bunnity (form K n) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hca : c ≠ a := by simp [c, a]
  have hcb : c ≠ b := by simp [c, b]
  let u : Plane K := ⟨z, 1⟩
  let v : Plane K := ⟨-z, 1⟩
  have hu : u ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : K) = 0)
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : K) = 0)
  have huv : u * v = 0 := by
    apply QuadraticAlgebra.ext
    · simp [u, v, ← pow_two, hz]
    · simp [u, v]
  let U : Fin n → Submodule K (Plane K) := fun i =>
    if i = a then K ∙ u else if i = b then K ∙ v else ⊤
  have hU (i) : U i ≠ ⊥ := by
    unfold U
    split_ifs <;> simp [hu, hv]
  have hzero (x : Fin n → Plane K) (hx : ∀ i, x i ∈ U i) : form K n x = 0 := by
    have ha := hx a
    have hb := hx b
    simp only [U, if_pos rfl, if_neg hab.symm] at ha hb
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hb
    have hpair : x a * x b = 0 := by rw [← hr, ← hs, smul_mul_assoc, mul_smul_comm, huv,
      smul_zero, smul_zero]
    rw [form_apply, ← Finset.prod_sdiff (Finset.subset_univ {a, b}), Finset.prod_pair hab,
      hpair, mul_zero, QuadraticAlgebra.re_zero]
  apply lt_of_lt_of_le _ (attainable_le _ U hU hzero)
  calc
    n = ∑ _ : Fin n, 1 := by simp
    _ < ∑ i, finrank K (U i) := by
      apply Finset.sum_lt_sum
      · intro i _
        have := Submodule.nontrivial_iff_ne_bot.mpr (hU i)
        exact Module.finrank_pos
      · exact ⟨c, Finset.mem_univ _, by
          rw [show U c = ⊤ by simp [U, hca, hcb], finrank_top K (Plane K),
            QuadraticAlgebra.finrank_eq_two]
          exact Nat.lt_succ_self 1⟩

private noncomputable def std (K : Type) [Field K] : Basis (Fin 2) K (Plane K) :=
  QuadraticAlgebra.basis (-1) 0

/- 扩张标量时，所选基下的每个张量系数都按同一域嵌入映射。 -/
private def liftPlane {L : Type} [Field L] (φ : K →+* L) : Plane K →* Plane L where
  toFun w := ⟨φ w.re, φ w.im⟩
  map_one' := QuadraticAlgebra.ext (map_one φ) (map_zero φ)
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp

private theorem coeff_map {L : Type} [Field L] (φ : K →+* L) (a : Fin n → Fin 2) :
    φ (coefficients (std K) (form K n) a) = coefficients (std L) (form L n) a := by
  have h (j : Fin 2) : liftPlane φ (std K j) = std L j := by
    apply QuadraticAlgebra.ext <;>
      simp [std, QuadraticAlgebra.basis, liftPlane, Pi.single_apply, apply_ite φ]
  change (liftPlane φ (∏ i, std K (a i))).re = (∏ i, std L (a i)).re
  rw [map_prod]
  simp only [h]

/- 对每条查询保留输入及输出的编号。 -/
private def inputs : Query → Finset ℕ
  | .zero | .one => ∅
  | .neg a | .inv a => {a}
  | .add a b | .mul a b => {a, b}

private theorem same_table {L : Type} [Field L] (φ : K →+* L)
    (e : K ≃ ℕ) (g : L ≃ ℕ) (q : Query)
    (hi : ∀ i ∈ inputs q, g.symm i = φ (e.symm i))
    (ho : g.symm (table e q) = φ (e.symm (table e q))) :
    table g q = table e q := by
  apply g.symm.injective
  rw [ho]
  cases q with
  | zero | one => simp [table]
  | neg a | inv a =>
    have ha := hi a (by simp [inputs])
    simp [table, ha]
  | add a b | mul a b =>
    have ha := hi a (by simp [inputs])
    have hb := hi b (by simp [inputs])
    simp [table, ha, hb]

private theorem renumber {L : Type} [Field L] (φ : K →+* L)
    (e : K ≃ ℕ) (g : L ≃ ℕ) (s : Finset Query) (c : (Fin n → Fin 2) → K) :
    ∃ e' : L ≃ ℕ, (∀ q ∈ s, table e' q = table e q) ∧
      (∀ a, e' (φ (c a)) = e (c a)) := by
  let t := (s.biUnion inputs ∪ s.image (table e)) ∪ Finset.univ.image (e ∘ c)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : t => g.symm i) (fun i : t => φ (e.symm i))
    (g.symm.injective.comp Subtype.val_injective)
    (φ.injective.comp (e.symm.injective.comp Subtype.val_injective))
  let e' := (g.symm.trans σ).symm
  have h (i) (hi : i ∈ t) : e'.symm i = φ (e.symm i) := hσ ⟨i, hi⟩
  refine ⟨e', ?_, ?_⟩
  · intro q hq
    apply same_table φ e e' q
    · intro i hi
      exact h i (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨q, hq, hi⟩)))
    · exact h _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hq)))
  · intro a
    have ha : e (c a) ∈ t := Finset.mem_union_right _
      (Finset.mem_image_of_mem (e ∘ c) (Finset.mem_univ a))
    apply e'.symm.injective
    rw [e'.symm_apply_apply, h _ ha, e.symm_apply_apply]

private theorem impossible (hn : 3 ≤ n) : ¬ uniformSolver n := by
  rintro ⟨A, hA⟩
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℚ ≃ ℕ))
  obtain ⟨p⟩ := (inferInstance : Nonempty ((ℚ × ℚ) ≃ ℕ))
  let g : Plane ℚ ≃ ℕ := (QuadraticAlgebra.equivProd (-1) 0).trans p
  let φ := algebraMap ℚ (Plane ℚ)
  obtain ⟨s, hs⟩ := hA ℚ (Plane ℚ) 2 e (std ℚ) (form ℚ n)
  obtain ⟨e', ht, hc⟩ := renumber φ e g s (coefficients (std ℚ) (form ℚ n))
  obtain ⟨_, hs'⟩ := hA (Plane ℚ) (Plane (Plane ℚ)) 2 e' (std (Plane ℚ)) (form (Plane ℚ) n)
  have hsame : e' ∘ coefficients (std (Plane ℚ)) (form (Plane ℚ) n) =
      e ∘ coefficients (std ℚ) (form ℚ n) := by
    funext a
    simp only [Function.comp_apply, ← coeff_map φ a, hc]
  have hval := hs' (table e') (fun _ _ => rfl)
  rw [hsame, hs _ ht] at hval
  have hsquare : (QuadraticAlgebra.omega : Plane ℚ) ^ 2 = -1 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hlt := split_bound hn _ hsquare
  rw [← hval] at hlt
  exact (rational_bound n).not_gt hlt

end BunnityProof

theorem OMA.solution : type_of% @OMA.S_mo_206211_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ n d b f
    exact BunnityProof.formula_eq b f
  · intro K _ _ _ n d c
    unfold finiteSearch formula
    apply congrArg search
    funext r
    exact congrArg (@decide (equations c r)) (Subsingleton.elim _ _)
  · intro n hn
    exact BunnityProof.impossible hn

