import OMAStatements.S_mo_499359_c2
import Mathlib

/-!
Proof of mo-499359-c2. Source of the argument: the answer of Jeffrey Adams, https://mathoverflow.net/a/499549, and
J. Adams, O. Taibi, Galois and Cartan cohomology of real groups, https://arxiv.org/abs/1611.05956 (the comparison of
the two cohomology sets goes back to E. Cartan: polar decomposition with respect to a compact real form).

Plan. (1) Real powers of a positive automorphism of `L` lie in the adjoint group (its logarithm is an inner
derivation). (2) Hence every involution, linear or conjugate-linear, is conjugate under the adjoint group to one that
commutes with the compact conjugation `t`, and two such involutions that are conjugate are conjugate by an element
commuting with `t`. (3) So `g s ↦ g s t` compares the two cohomology sets. (4) The compact conjugation attached to a
pinning exists by the isomorphism theorem for `L` and the conjugate Lie algebra, and the Hermitian Killing form is
positive by induction on roots.
-/

open OMA.S_mo_499359_c2

namespace P499359

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- additive, bracket-preserving, linear or conjugate-linear -/
structure Semi (f : L → L) : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  lie : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆
  smul : (∀ (c : ℂ) x, f (c • x) = c • f x) ∨ (∀ (c : ℂ) x, f (c • x) = (starRingEnd ℂ) c • f x)

theorem Semi.comp {f g : L → L} (hf : Semi f) (hg : Semi g) : Semi (fun x => f (g x)) where
  add x y := by rw [hg.add, hf.add]
  lie x y := by rw [hg.lie, hf.lie]
  smul := by
    rcases hf.smul with h | h <;> rcases hg.smul with h' | h'
    · left; intro c x; rw [h', h]
    · right; intro c x; rw [h', h]
    · right; intro c x; rw [h', h]
    · left; intro c x; rw [h', h]; simp

theorem Semi.zero {f : L → L} (hf : Semi f) : f 0 = 0 := by
  have := hf.add 0 0
  simpa using this

theorem Semi.real {f : L → L} (hf : Semi f) (r : ℝ) (x : L) : f ((r : ℂ) • x) = (r : ℂ) • f x := by
  rcases hf.smul with h | h
  · rw [h]
  · rw [h]; simp

theorem Semi.sum {f : L → L} (hf : Semi f) {κ : Type*} (s : Finset κ) (u : κ → L) :
    f (∑ i ∈ s, u i) = ∑ i ∈ s, f (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hf.add, ih]

theorem semi_of_mem {φ : L ≃ₗ[ℂ] L} (h : φ ∈ LieAut L) : Semi (fun x => φ x) where
  add := map_add φ
  lie := h
  smul := Or.inl (map_smul φ)

theorem semi_real (σ : RealForm L) : Semi σ.conj :=
  ⟨σ.map_add', σ.map_lie', Or.inr σ.map_smul'⟩

theorem adjointGroup_le : adjointGroup L ≤ LieAut L := by
  unfold adjointGroup
  rw [Subgroup.closure_le]
  exact fun φ h => h.1

/-- the linear equivalence `f ∘ φ ∘ f'`. -/
def twist (f f' : L → L) (hf : Semi f) (hf' : Semi f') (h1 : ∀ x, f (f' x) = x) (h2 : ∀ x, f' (f x) = x)
    (φ : L ≃ₗ[ℂ] L) : L ≃ₗ[ℂ] L where
  toFun x := f (φ (f' x))
  invFun x := f (φ.symm (f' x))
  left_inv x := by simp [h2, h1]
  right_inv x := by simp [h2, h1]
  map_add' x y := by rw [hf'.add, map_add, hf.add]
  map_smul' c x := by
    have h3 : f' (c • x) = f' (c • f (f' x)) := by rw [h1]
    rcases hf.smul with h | h
    · rw [h3, ← h, h2, map_smul, h]; rfl
    · have h4 : c • f (f' x) = f ((starRingEnd ℂ) c • f' x) := by rw [h]; simp
      rw [h3, h4, h2, map_smul, h]; simp


theorem twist_mem (f f' : L → L) (hf : Semi f) (hf' : Semi f') (h1 : ∀ x, f (f' x) = x) (h2 : ∀ x, f' (f x) = x)
    (φ : L ≃ₗ[ℂ] L) (hφ : φ ∈ adjointGroup L) : twist f f' hf hf' h1 h2 φ ∈ adjointGroup L := by
  unfold adjointGroup at hφ
  induction hφ using Subgroup.closure_induction with
  | mem φ h =>
    obtain ⟨h, x, hx⟩ := h
    apply Subgroup.subset_closure
    refine ⟨?_, f x, ?_⟩
    · intro u v
      change f (φ (f' ⁅u, v⁆)) = ⁅f (φ (f' u)), f (φ (f' v))⁆
      rw [hf'.lie, h, hf.lie]
    · have hpow : ∀ (n : ℕ) (y : L), ((LieAlgebra.ad ℂ L (f x)) ^ n) y = f (((LieAlgebra.ad ℂ L x) ^ n) (f' y)) := by
        intro n
        induction n with
        | zero => intro y; simp [h1]
        | succ n ih =>
          intro y
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, LieAlgebra.ad_apply,
            LieAlgebra.ad_apply, hf.lie]
      intro l y
      change HasSum _ (l (f (φ (f' y))))
      simp only [hpow]
      rcases hf.smul with hs | hs
      · let l' : L →ₗ[ℂ] ℂ :=
          { toFun := fun z => l (f z)
            map_add' := fun a b => by rw [hf.add, map_add]
            map_smul' := fun c a => by rw [hs, map_smul]; rfl }
        exact hx l' (f' y)
      · let l' : L →ₗ[ℂ] ℂ :=
          { toFun := fun z => (starRingEnd ℂ) (l (f z))
            map_add' := fun a b => by rw [hf.add, map_add, map_add]
            map_smul' := fun c a => by rw [hs, map_smul, smul_eq_mul, map_mul]; simp }
        have := (hx l' (f' y)).map (starRingEnd ℂ) Complex.continuous_conj
        convert this using 1
        · ext n
          simp [l']
        · simp [l']
  | one =>
    convert one_mem (adjointGroup L) using 1
    ext x
    exact h1 x
  | mul φ ψ _ _ ih1 ih2 =>
    convert mul_mem ih1 ih2 using 1
    ext x
    change f (φ (ψ (f' x))) = f (φ (f' (f (ψ (f' x)))))
    rw [h2]
  | inv φ _ ih =>
    convert inv_mem ih using 1
    ext x
    rfl

theorem _root_.HasSum.congr_fun_eq {f g : ℕ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ n, g n = f n) : HasSum g a := by
  have : g = f := funext e
  rw [this]; exact h

section Spectral

variable [FiniteDimensional ℂ L]

open Module

/-- an operator given by a real function on an eigenbasis -/
noncomputable def op {n : ℕ} (v : Basis (Fin n) ℂ L) (ev : Fin n → ℝ) (F : ℝ → ℝ) : L →ₗ[ℂ] L :=
  v.constr ℂ (fun i => ((F (ev i) : ℝ) : ℂ) • v i)

theorem op_eig {n : ℕ} (v : Basis (Fin n) ℂ L) (ev : Fin n → ℝ) (q : L →ₗ[ℂ] L)
    (hq : ∀ i, q (v i) = ((ev i : ℝ) : ℂ) • v i) (F : ℝ → ℝ) (μ : ℝ) (x : L) (hx : q x = (μ : ℂ) • x) :
    op v ev F x = ((F μ : ℝ) : ℂ) • x := by
  have h1 : ∀ i, v.repr (q x) i = (ev i : ℂ) * v.repr x i := by
    intro i
    have : q x = ∑ j, ((ev j : ℂ) * v.repr x j) • v j := by
      conv_lhs => rw [← v.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hq, smul_smul, mul_comm]
    rw [this, v.repr_sum_self]
  have h2 : ∀ i, v.repr (op v ev F x) i = (F (ev i) : ℂ) * v.repr x i := by
    intro i
    have : op v ev F x = ∑ j, ((F (ev j) : ℂ) * v.repr x j) • v j := by
      conv_lhs => rw [← v.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, op, v.constr_basis, smul_smul, mul_comm]
    rw [this, v.repr_sum_self]
  apply v.repr.injective
  ext i
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h3 := h1 i
  rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
  by_cases h4 : v.repr x i = 0
  · rw [h4]; simp
  · have h5 := mul_right_cancel₀ h4 h3
    rw [Complex.ofReal_inj.mp h5]

theorem op_basis {n : ℕ} (v : Basis (Fin n) ℂ L) (ev : Fin n → ℝ) (F : ℝ → ℝ) (i : Fin n) :
    op v ev F (v i) = ((F (ev i) : ℝ) : ℂ) • v i := by simp [op]

/-- Real powers of a positive automorphism. -/
theorem powers [LieAlgebra.IsKilling ℂ L] {n : ℕ} (v : Basis (Fin n) ℂ L) (ev : Fin n → ℝ) (hev : ∀ i, 0 < ev i)
    (q : L ≃ₗ[ℂ] L) (hqL : q ∈ LieAut L) (hq : ∀ i, q (v i) = ((ev i : ℝ) : ℂ) • v i) :
    ∃ P : ℝ → (L ≃ₗ[ℂ] L), (∀ t, P t ∈ adjointGroup L) ∧ (∀ x, P 1 x = q x) ∧
      (∀ s t x, P s (P t x) = P (s + t) x) ∧
      (∀ f : L → L, Semi f → (∀ x, f (q x) = q (f x)) → ∀ t x, f (P t x) = P t (f x)) ∧
      (∀ f : L → L, Semi f → (∀ x, q (f (q x)) = f x) → ∀ t x, f (P t x) = P (-t) (f x)) := by
  have hq' : ∀ i, (q : L →ₗ[ℂ] L) (v i) = ((ev i : ℝ) : ℂ) • v i := hq
  have hbr : ∀ i j, (q : L →ₗ[ℂ] L) ⁅v i, v j⁆ = ((ev i * ev j : ℝ) : ℂ) • ⁅v i, v j⁆ := by
    intro i j
    have := hqL (v i) (v j)
    change q _ = _
    rw [this, hq, hq, smul_lie, lie_smul, smul_smul]; push_cast; rfl
  have hE := op_eig v ev (q : L →ₗ[ℂ] L) hq'
  have hcomp : ∀ (s t : ℝ) x, op v ev (fun r => r ^ s) (op v ev (fun r => r ^ t) x) = op v ev (fun r => r ^ (s + t)) x := by
    intro s t x
    have : op v ev (fun r => r ^ s) ∘ₗ op v ev (fun r => r ^ t) = op v ev (fun r => r ^ (s + t)) := by
      apply v.ext
      intro i
      rw [LinearMap.comp_apply, op_basis, map_smul, op_basis, op_basis, smul_smul, Real.rpow_add (hev i)]
      push_cast; rw [mul_comm]
    exact LinearMap.congr_fun this x
  have h0 : ∀ x, op v ev (fun r => r ^ (0 : ℝ)) x = x := by
    intro x
    have : op v ev (fun r => r ^ (0 : ℝ)) = LinearMap.id := by
      apply v.ext
      intro i
      rw [op_basis]; simp
    exact LinearMap.congr_fun this x
  let P : ℝ → (L ≃ₗ[ℂ] L) := fun t =>
    LinearEquiv.ofLinearMap (op v ev (fun r => r ^ t)) (op v ev (fun r => r ^ (-t)))
      (LinearMap.ext fun x => by rw [LinearMap.comp_apply, hcomp, add_neg_cancel, h0]; rfl)
      (LinearMap.ext fun x => by rw [LinearMap.comp_apply, hcomp, neg_add_cancel, h0]; rfl)
  have hP : ∀ t x, P t x = op v ev (fun r => r ^ t) x := fun t x => rfl
  have hPE : ∀ (t μ : ℝ) (x : L), q x = (μ : ℂ) • x → P t x = ((μ ^ t : ℝ) : ℂ) • x :=
    fun t μ x hx => hE (fun r => r ^ t) μ x hx
  have bil : ∀ (B C : L →ₗ[ℂ] L →ₗ[ℂ] L), (∀ i j, B (v i) (v j) = C (v i) (v j)) → ∀ x y, B x y = C x y := by
    intro B C h x y
    have : B = C := v.ext fun i => v.ext fun j => h i j
    rw [this]
  -- logarithm
  let D := op v ev Real.log
  have hD : ∀ x y, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆ := by
    have := bil ((LieModule.toEnd ℂ L L : L →ₗ[ℂ] L →ₗ[ℂ] L).compr₂ D)
      (((LieModule.toEnd ℂ L L : L →ₗ[ℂ] L →ₗ[ℂ] L).compl₂ D) -
        (((LieModule.toEnd ℂ L L : L →ₗ[ℂ] L →ₗ[ℂ] L).compl₂ D).flip)) ?_
    · intro x y; exact this x y
    · intro i j
      change D ⁅v i, v j⁆ = ⁅v i, D (v j)⁆ - ⁅v j, D (v i)⁆
      rw [hE Real.log _ _ (hbr i j), op_basis, op_basis, lie_smul, lie_smul, ← lie_skew (v i) (v j),
        Real.log_mul (hev i).ne' (hev j).ne']
      push_cast
      module
  let D' : LieDerivation ℂ L L := ⟨D, hD⟩
  obtain ⟨x0, hx0⟩ := LieDerivation.IsKilling.exists_eq_ad D'
  have hx0' : ∀ y, ⁅x0, y⁆ = D y := by
    intro y
    have := LieDerivation.congr_fun hx0 y
    exact (by simpa using this : ⁅x0, y⁆ = D' y)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    apply Subgroup.subset_closure
    refine ⟨?_, (t : ℂ) • x0, ?_⟩
    · have := bil ((LieModule.toEnd ℂ L L : L →ₗ[ℂ] L →ₗ[ℂ] L).compr₂ (op v ev (fun r => r ^ t)))
        ((LieModule.toEnd ℂ L L : L →ₗ[ℂ] L →ₗ[ℂ] L).compl₁₂ (op v ev (fun r => r ^ t)) (op v ev (fun r => r ^ t))) ?_
      · intro x y; exact this x y
      · intro i j
        change op v ev (fun r => r ^ t) ⁅v i, v j⁆ = ⁅op v ev (fun r => r ^ t) (v i), op v ev (fun r => r ^ t) (v j)⁆
        rw [hE (fun r => r ^ t) _ _ (hbr i j), op_basis, op_basis, lie_smul, smul_lie, smul_smul,
          Real.mul_rpow (hev i).le (hev j).le]
        push_cast; rw [mul_comm]
    · intro l y
      have hy : y ∈ Submodule.span ℂ (Set.range v) := by rw [v.span_eq]; trivial
      induction hy using Submodule.span_induction with
      | mem y h =>
        obtain ⟨i, rfl⟩ := h
        have hpow : ∀ m : ℕ, ((LieAlgebra.ad ℂ L ((t : ℂ) • x0)) ^ m) (v i)
            = (((t * Real.log (ev i) : ℝ) : ℂ) ^ m) • v i := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, LieAlgebra.ad_apply, smul_lie, hx0', op_basis,
              smul_smul, smul_smul, pow_succ]
            push_cast; ring_nf
        have h3 : P t (v i) = Complex.exp ((t * Real.log (ev i) : ℝ) : ℂ) • v i := by
          rw [hPE t (ev i) _ (hq i), Real.rpow_def_of_pos (hev i), mul_comm]
          push_cast; rfl
        rw [h3]
        simp only [hpow]
        simp only [map_smul, smul_eq_mul]
        have h4 := (NormedSpace.expSeries_div_hasSum_exp ((t * Real.log (ev i) : ℝ) : ℂ)).mul_right (l (v i))
        rw [← Complex.exp_eq_exp_ℂ] at h4
        refine h4.congr_fun_eq ?_
        intro m
        ring
      | zero => simpa using hasSum_zero
      | add x y _ _ hx hy =>
        simp only [map_add, mul_add]
        exact hx.add hy
      | smul c x _ hx =>
        have := hx.mul_left c
        have e1 : ∀ m : ℕ, l (((LieAlgebra.ad ℂ L ((t : ℂ) • x0)) ^ m) (c • x))
            = c * l (((LieAlgebra.ad ℂ L ((t : ℂ) • x0)) ^ m) x) := by
          intro m
          rw [LinearMap.map_smul ((LieAlgebra.ad ℂ L ((t : ℂ) • x0)) ^ m) c x, l.map_smul, smul_eq_mul]
        rw [LinearEquiv.map_smul, l.map_smul, smul_eq_mul]
        refine this.congr_fun_eq ?_
        intro m; rw [e1]; ring
  · intro x
    have : op v ev (fun r => r ^ (1 : ℝ)) = (q : L →ₗ[ℂ] L) := by
      apply v.ext
      intro i
      rw [op_basis, hq']; simp
    exact LinearMap.congr_fun this x
  · exact hcomp
  · intro f hf hfq t x
    rw [← v.sum_repr x]
    simp only [map_sum, hf.sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : q (f (v i)) = (ev i : ℂ) • f (v i) := by rw [← hfq, hq, hf.real]
    rw [hPE t _ _ (hq i)]
    rcases hf.smul with h | h
    · simp only [h, map_smul]; rw [hPE t _ _ h5]
    · simp only [h, map_smul, Complex.conj_ofReal]; rw [hPE t _ _ h5]
  · intro f hf hfq t x
    rw [← v.sum_repr x]
    simp only [map_sum, hf.sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : q (f (v i)) = (((ev i)⁻¹ : ℝ) : ℂ) • f (v i) := by
      have h7 := hfq (v i)
      rw [hq, hf.real, map_smul] at h7
      have h8 : (ev i : ℂ) ≠ 0 := by exact_mod_cast (hev i).ne'
      conv_rhs => rw [← h7, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ h8, one_smul]
    have h6 : (ev i)⁻¹ ^ (-t) = ev i ^ t := by
      rw [Real.inv_rpow (hev i).le, Real.rpow_neg (hev i).le, inv_inv]
    rw [hPE t _ _ (hq i)]
    rcases hf.smul with h | h
    · simp only [h, map_smul]; rw [hPE (-t) _ _ h5, h6]
    · simp only [h, map_smul, Complex.conj_ofReal]; rw [hPE (-t) _ _ h5, h6]

end Spectral


section Form

variable [FiniteDimensional ℂ L]

theorem trace_semi (f f' : L → L) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsm : ∀ (c : ℂ) x, f (c • x) = (starRingEnd ℂ) c • f x)
    (h1 : ∀ x, f (f' x) = x) (h2 : ∀ x, f' (f x) = x) (T T' : L →ₗ[ℂ] L) (hT : ∀ z, T' z = f (T (f' z))) :
    LinearMap.trace ℂ L T' = (starRingEnd ℂ) (LinearMap.trace ℂ L T) := by
  classical
  have hadd' : ∀ x y, f' (x + y) = f' x + f' y := by
    intro x y
    conv_lhs => rw [← h1 x, ← h1 y, ← hadd, h2]
  have hsm' : ∀ (c : ℂ) x, f' (c • x) = (starRingEnd ℂ) c • f' x := by
    intro c x
    have : c • x = f ((starRingEnd ℂ) c • f' x) := by rw [hsm, h1]; simp
    rw [this, h2]
  let b := Module.finBasis ℂ L
  let E : L ≃ₗ[ℂ] (Fin (Module.finrank ℂ L) → ℂ) :=
    { toFun := fun z i => (starRingEnd ℂ) (b.equivFun (f' z) i)
      invFun := fun w => f (b.equivFun.symm (fun i => (starRingEnd ℂ) (w i)))
      left_inv := fun z => by simp [h1]
      right_inv := fun w => by ext i; simp only [h2]; rw [LinearEquiv.apply_symm_apply]; simp
      map_add' := fun x y => by ext i; simp [hadd']
      map_smul' := fun c x => by ext i; simp [hsm'] }
  let b' := Module.Basis.ofEquivFun E
  have hb' : ∀ i, f' (b' i) = b i := by
    intro i
    have : b' i = f (b i) := by
      rw [show b' i = E.symm (Pi.single i 1) by rw [Module.Basis.coe_ofEquivFun]]
      rw [LinearEquiv.symm_apply_eq]
      ext j
      change _ = (starRingEnd ℂ) (b.equivFun (f' (f (b i))) j)
      rw [h2]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Finsupp.single_apply, Ne.symm hij]
    rw [this, h2]
  rw [LinearMap.trace_eq_matrix_trace ℂ b', LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hT, hb']
  change (starRingEnd ℂ) (b.equivFun (f' (f (T (b i)))) i) = _
  rw [h2]; rfl

theorem kf_conj (f f' : L → L) (hf : Semi f) (hsm : ∀ (c : ℂ) x, f (c • x) = (starRingEnd ℂ) c • f x)
    (h1 : ∀ x, f (f' x) = x) (h2 : ∀ x, f' (f x) = x) (x y : L) :
    killingForm ℂ L (f x) (f y) = (starRingEnd ℂ) (killingForm ℂ L x y) := by
  rw [killingForm_apply_apply, killingForm_apply_apply]
  refine trace_semi f f' hf.add hsm h1 h2 _ _ fun z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply, hf.lie, hf.lie, h1]

theorem kf_aut (φ : L ≃ₗ[ℂ] L) (h : φ ∈ LieAut L) (x y : L) :
    killingForm ℂ L (φ x) (φ y) = killingForm ℂ L x y := by
  let e : L ≃ₗ⁅ℂ⁆ L := { φ with map_lie' := fun {x y} => h x y }
  exact LieAlgebra.killingForm_of_equiv_apply e x y

theorem kf_re (f f' : L → L) (hf : Semi f) (h1 : ∀ x, f (f' x) = x) (h2 : ∀ x, f' (f x) = x) (x y : L) :
    (killingForm ℂ L (f x) (f y)).re = (killingForm ℂ L x y).re := by
  rcases hf.smul with h | h
  · let φ : L ≃ₗ[ℂ] L :=
      { toFun := f, invFun := f', left_inv := h2, right_inv := h1, map_add' := hf.add, map_smul' := h }
    have := kf_aut φ hf.lie x y
    exact congrArg Complex.re this
  · rw [kf_conj f f' hf h h1 h2]; simp

/-- Diagonalisation of positive automorphisms, and their real powers. -/
theorem polar_powers [LieAlgebra.IsKilling ℂ L] (τ : RealForm L)
    (hτ : ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj x) x)).re)
    (q : L ≃ₗ[ℂ] L) (hqL : q ∈ LieAut L) (hqτ : ∀ x, q (τ.conj (q x)) = τ.conj x)
    (hqpos : ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj (q x)) x)).re) :
    ∃ P : ℝ → (L ≃ₗ[ℂ] L), (∀ t, P t ∈ adjointGroup L) ∧ (∀ x, P 1 x = q x) ∧
      (∀ s t x, P s (P t x) = P (s + t) x) ∧
      (∀ f : L → L, Semi f → (∀ x, f (q x) = q (f x)) → ∀ t x, f (P t x) = P t (f x)) ∧
      (∀ f : L → L, Semi f → (∀ x, q (f (q x)) = f x) → ∀ t x, f (P t x) = P (-t) (f x)) := by
  let core : InnerProductSpace.Core ℂ L :=
    { inner := fun x y => -(killingForm ℂ L (τ.conj x) y)
      conj_inner_symm := fun x y => by
        rw [map_neg, ← kf_conj τ.conj τ.conj (semi_real τ) τ.map_smul' τ.conj_conj' τ.conj_conj', τ.conj_conj',
          LieModule.traceForm_comm]
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · subst hx; simp
        · exact (hτ x hx).le
      add_left := fun x y z => by
        rw [τ.map_add', map_add, LinearMap.add_apply]; ring
      smul_left := fun x y r => by
        rw [τ.map_smul', map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      definite := fun x h => by
        by_contra hx
        have := hτ x hx
        rw [h] at this
        simp at this }
  letI : NormedAddCommGroup L := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ L := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y : L, inner ℂ x y = -(killingForm ℂ L (τ.conj x) y) := fun x y => rfl
  have hS : (q : L →ₗ[ℂ] L).IsSymmetric := by
    intro x y
    rw [hinner, hinner]
    change -(killingForm ℂ L (τ.conj (q x)) y) = -(killingForm ℂ L (τ.conj x) (q y))
    rw [← hqτ x, kf_aut q hqL]
  let v := hS.eigenvectorBasis rfl
  have hv : ∀ i, q (v i) = ((hS.eigenvalues rfl i : ℝ) : ℂ) • v i := fun i => hS.apply_eigenvectorBasis rfl i
  have hpos : ∀ i, 0 < hS.eigenvalues rfl i := by
    intro i
    have hne : v i ≠ 0 := v.toBasis.ne_zero i |> fun h => by simpa using h
    have h1 := hqpos _ hne
    have h2 := hτ _ hne
    rw [hv i, τ.map_smul', Complex.conj_ofReal, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg,
      Complex.re_ofReal_mul] at h1
    exact (mul_pos_iff_of_pos_right h2).mp h1
  exact powers v.toBasis (fun i => hS.eigenvalues rfl i) hpos q hqL (fun i => by simpa using hv i)

/-- Every involution is conjugate to one that commutes with the compact conjugation. -/
theorem conj_to_compact [LieAlgebra.IsKilling ℂ L] (τ : RealForm L)
    (hτ : ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj x) x)).re)
    (α : L → L) (hα : Semi α) (haa : ∀ x, α (α x) = x) :
    ∃ φ ∈ adjointGroup L, ∀ x, τ.conj (φ⁻¹ (α (φ x))) = φ⁻¹ (α (φ (τ.conj x))) := by
  have ht := semi_real τ
  have tt := τ.conj_conj'
  have hS : Semi (fun x => τ.conj (α (τ.conj (α x)))) := ht.comp (hα.comp (ht.comp hα))
  have hlin : ∀ (c : ℂ) x, τ.conj (α (τ.conj (α (c • x)))) = c • τ.conj (α (τ.conj (α x))) := by
    intro c x
    rcases hα.smul with h | h
    · rw [h, τ.map_smul', h, τ.map_smul']; simp
    · rw [h, τ.map_smul', h, τ.map_smul']; simp
  let q : L ≃ₗ[ℂ] L :=
    { toFun := fun x => τ.conj (α (τ.conj (α x)))
      invFun := fun x => α (τ.conj (α (τ.conj x)))
      left_inv := fun x => by simp only [tt, haa]
      right_inv := fun x => by simp only [tt, haa]
      map_add' := hS.add
      map_smul' := hlin }
  have hq : ∀ x, q x = τ.conj (α (τ.conj (α x))) := fun x => rfl
  obtain ⟨P, hP1, hP2, hP3, -, hP5⟩ := polar_powers τ hτ q hS.lie (fun x => by simp only [hq, tt, haa]) (by
    intro x hx
    have hne : α x ≠ 0 := by
      intro h
      apply hx
      rw [← haa x, h, hα.zero]
    have h1 := hτ _ hne
    rw [Complex.neg_re] at h1 ⊢
    rw [hq, tt]
    have h2 := kf_re α α hα haa haa (τ.conj (α x)) (α x)
    rw [haa] at h2
    rw [h2]; exact h1)
  have ha := hP5 α hα (fun x => by simp only [hq, tt, haa])
  have hT := hP5 τ.conj ht (fun x => by simp only [hq, tt, haa])
  have hinv : ∀ x, (P (-(1 / 4)))⁻¹ x = P (1 / 4) x := by
    intro x
    change (P (-(1 / 4))).symm x = _
    rw [LinearEquiv.symm_apply_eq, hP3]
    have h0 : ∀ y, P 0 y = y := by
      intro y
      apply (P 1).injective
      rw [hP3, add_zero]
    norm_num [h0]
  refine ⟨P (-(1 / 4)), hP1 _, fun x => ?_⟩
  have key : τ.conj (α x) = P 1 (α (τ.conj x)) := by rw [hP2]; simp only [hq, tt, haa]
  rw [hinv, hinv, ha, ha, hP3, hP3, hT, key, hP3]
  norm_num

/-- Two automorphisms that commute with the compact conjugation and are conjugate, are so under the compact group. -/
theorem conj_by_compact [LieAlgebra.IsKilling ℂ L] (τ : RealForm L)
    (hτ : ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj x) x)).re)
    (α α' : L → L) (hα : Semi α) (h1 : ∀ x, τ.conj (α x) = α (τ.conj x)) (h2 : ∀ x, τ.conj (α' x) = α' (τ.conj x))
    (g : L ≃ₗ[ℂ] L) (hg : g ∈ adjointGroup L) (h3 : ∀ x, α' (g x) = g (α x)) :
    ∃ k ∈ adjointGroup L, (∀ x, τ.conj (k x) = k (τ.conj x)) ∧ ∀ x, α' (k x) = k (α x) := by
  have ht := semi_real τ
  have tt := τ.conj_conj'
  have g1 : ∀ x, g (g⁻¹ x) = x := fun x => LinearEquiv.apply_symm_apply g x
  have g2 : ∀ x, g⁻¹ (g x) = x := fun x => LinearEquiv.symm_apply_apply g x
  have h4 : ∀ x, g⁻¹ (α' x) = α (g⁻¹ x) := by
    intro x
    apply g.injective
    rw [g1, ← h3, g1]
  let q : L ≃ₗ[ℂ] L := twist τ.conj τ.conj ht ht tt tt g⁻¹ * g
  have hq : ∀ x, q x = τ.conj (g⁻¹ (τ.conj (g x))) := fun x => rfl
  have hqG : q ∈ adjointGroup L := mul_mem (twist_mem _ _ _ _ _ _ _ (inv_mem hg)) hg
  obtain ⟨P, hP1, hP2, hP3, hP4, hP5⟩ := polar_powers τ hτ q (adjointGroup_le hqG)
    (fun x => by simp only [hq, tt, g1, g2]) (by
    intro x hx
    have hne : g x ≠ 0 := by simpa using hx
    have h1 := hτ _ hne
    rw [Complex.neg_re] at h1 ⊢
    rw [hq, tt, ← kf_aut g (adjointGroup_le hg), g1]
    exact h1)
  have ha := hP4 α hα (fun x => by
    simp only [hq]
    rw [← h1, ← h4, ← h2, h3])
  have hT := hP5 τ.conj ht (fun x => by simp only [hq, tt, g1, g2])
  refine ⟨g * P (-(1 / 2)), mul_mem hg (hP1 _), fun x => ?_, fun x => ?_⟩
  · change τ.conj (g (P (-(1 / 2)) x)) = g (P (-(1 / 2)) (τ.conj x))
    have h5 : ∀ y, g y = τ.conj (g (τ.conj (P 1 y))) := by
      intro y
      rw [hP2, hq, tt, g1, tt]
    rw [h5 (P (-(1 / 2)) (τ.conj x)), hP3, hT, tt]
    norm_num
  · change α' (g (P (-(1 / 2)) x)) = g (P (-(1 / 2)) (α x))
    rw [h3, ha]

end Form

end P499359

namespace P499359

open LieAlgebra LieModule LieAlgebra.IsKilling

theorem eqv_spec {ι₁ ι₂ L₁ L₂ : Type*} [Finite ι₁] [Finite ι₂] (eι : ι₁ ≃ ι₂) [LieRing L₁] [LieRing L₂]
    [LieAlgebra ℂ L₁] [FiniteDimensional ℂ L₁] {H₁ : LieSubalgebra ℂ L₁} (b₁ : LieAlgebra.Basis ι₁ H₁)
    [LieAlgebra ℂ L₂] [FiniteDimensional ℂ L₂] {H₂ : LieSubalgebra ℂ L₂} (b₂ : LieAlgebra.Basis ι₂ H₂)
    (hA : b₁.A.reindex eι eι = b₂.A) [IsSimple ℂ L₁] [IsSimple ℂ L₂] (i : ι₁) :
    LieAlgebra.Basis.equivOfReindex eι b₁ b₂ hA (b₁.e i) = b₂.e (eι i) ∧
    LieAlgebra.Basis.equivOfReindex eι b₁ b₂ hA (b₁.f i) = b₂.f (eι i) := by
  have key : ∀ (S : LieSubalgebra ℂ (L₁ × L₂)) (p : S ≃ₗ⁅ℂ⁆ L₁) (r : S ≃ₗ⁅ℂ⁆ L₂)
      (_ : ∀ x, p x = (x : L₁ × L₂).1) (_ : ∀ x, r x = (x : L₁ × L₂).2) (u : L₁) (v : L₂) (_ : (u, v) ∈ S),
      r (p.symm u) = v := by
    intro S p r hp hr u v h
    have : p.symm u = ⟨(u, v), h⟩ := by
      rw [LieEquiv.symm_apply_eq, hp]
    rw [this, hr]
  unfold LieAlgebra.Basis.equivOfReindex
  constructor
  · rw [LieEquiv.trans_apply]
    refine key _ _ _ (fun x => rfl) (fun x => rfl) _ _ ?_
    exact LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩))
  · rw [LieEquiv.trans_apply]
    refine key _ _ _ (fun x => rfl) (fun x => rfl) _ _ ?_
    exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)

theorem gen_ind {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis ι H) (p : L → Prop) (he : ∀ i, p (b.e i)) (hf : ∀ i, p (b.f i)) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsm : ∀ (c : ℂ) x, p x → p (c • x))
    (hlie : ∀ x y, p x → p y → p ⁅x, y⁆) (x : L) : p x := by
  let S : LieSubalgebra ℂ L :=
    { carrier := {x | p x}
      add_mem' := fun {x y} hx hy => hadd x y hx hy
      zero_mem' := h0
      smul_mem' := fun c x hx => hsm c x hx
      lie_mem' := fun {x y} hx hy => hlie x y hx hy }
  have : LieSubalgebra.lieSpan ℂ L (Set.range b.e ∪ Set.range b.f) ≤ S := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact he i
    · exact hf i
  rw [b.span_ef] at this
  exact this (LieSubalgebra.mem_top x)

/-- The conjugate Lie algebra. -/
def Bar (L : Type*) := L

section Bar

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

instance : LieRing (Bar L) := inferInstanceAs (LieRing L)

instance : Module ℂ (Bar L) := Module.compHom L (starRingEnd ℂ)

theorem bar_smul (c : ℂ) (x : L) : (c • (show Bar L from x) : Bar L) = (show Bar L from (starRingEnd ℂ) c • x) := rfl

instance : LieAlgebra ℂ (Bar L) where
  lie_smul c x y := lie_smul ((starRingEnd ℂ) c) (show L from x) (show L from y)

/-- the identity, conjugate-linear. -/
def toBar : L →ₛₗ[starRingEnd ℂ] Bar L where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' c x := by
    change (show Bar L from c • x) = (show Bar L from (starRingEnd ℂ) ((starRingEnd ℂ) c) • x)
    rw [Complex.conj_conj]

instance [FiniteDimensional ℂ L] : FiniteDimensional ℂ (Bar L) :=
  Module.Finite.of_surjective (toBar (L := L)) (fun x => ⟨x, rfl⟩)

instance [IsSimple ℂ L] : IsSimple ℂ (Bar L) where
  non_abelian := fun h => IsSimple.non_abelian (R := ℂ) (L := L) ⟨fun x y => h.trivial (show Bar L from x) (show Bar L from y)⟩
  eq_bot_or_eq_top I := by
    let J : LieIdeal ℂ L :=
      { carrier := {x | (show Bar L from x) ∈ I}
        add_mem' := fun {x y} hx hy => I.add_mem hx hy
        zero_mem' := I.zero_mem
        smul_mem' := fun c x hx => by
          have h1 : (show Bar L from (starRingEnd ℂ) ((starRingEnd ℂ) c) • x) ∈ I :=
            I.smul_mem ((starRingEnd ℂ) c) hx
          rw [Complex.conj_conj] at h1
          exact h1
        lie_mem := fun {x y} hy => I.lie_mem (x := (show Bar L from x)) hy }
    rcases IsSimple.eq_bot_or_eq_top (R := ℂ) J with h | h
    · left
      rw [LieSubmodule.eq_bot_iff]
      intro x hx
      have : (show L from x) ∈ J := hx
      rw [h] at this
      have h' : (show L from x) = 0 := (LieSubmodule.mem_bot (R := ℂ) (L := L) (M := L) (show L from x)).mp this
      exact h'
    · right
      rw [eq_top_iff]
      intro x _
      have : (show L from x) ∈ J := by rw [h]; trivial
      exact this

/-- The Chevalley generators `-f i`, `-e i` of the conjugate Lie algebra. -/
noncomputable def barBasis {ι : Type*} [Finite ι] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H) :
    LieAlgebra.Basis ι (LieSubalgebra.lieSpan ℂ (Bar L) (Set.range (fun i => (show Bar L from -b.h i)))) where
  A := b.A
  h := fun i => (show Bar L from -b.h i)
  e := fun i => (show Bar L from -b.f i)
  f := fun i => (show Bar L from -b.e i)
  cartan_eq_lieSpan := rfl
  span_ef := by
    rw [eq_top_iff]
    rintro x -
    refine gen_ind b (fun x => (show Bar L from x) ∈ LieSubalgebra.lieSpan ℂ (Bar L)
      (Set.range (fun i => (show Bar L from -b.f i)) ∪ Set.range (fun i => (show Bar L from -b.e i)))) ?_ ?_ ?_ ?_ ?_ ?_ x
    · intro i
      have := neg_mem (LieSubalgebra.subset_lieSpan (R := ℂ) (L := Bar L)
        (s := Set.range (fun i => (show Bar L from -b.f i)) ∪ Set.range (fun i => (show Bar L from -b.e i)))
        (Or.inr ⟨i, rfl⟩))
      convert this using 1
      exact (neg_neg (b.e i)).symm
    · intro i
      have := neg_mem (LieSubalgebra.subset_lieSpan (R := ℂ) (L := Bar L)
        (s := Set.range (fun i => (show Bar L from -b.f i)) ∪ Set.range (fun i => (show Bar L from -b.e i)))
        (Or.inl ⟨i, rfl⟩))
      convert this using 1
      exact (neg_neg (b.f i)).symm
    · exact zero_mem _
    · intro x y hx hy
      exact add_mem hx hy
    · intro c x hx
      have := LieSubalgebra.smul_mem _ ((starRingEnd ℂ) c) hx
      convert this using 1
      change c • x = (starRingEnd ℂ) ((starRingEnd ℂ) c) • x
      rw [Complex.conj_conj]
    · intro x y hx hy
      exact LieSubalgebra.lie_mem _ hx hy
  linInd := by
    have := Fintype.ofFinite ι
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := Fintype.linearIndependent_iff.mp b.linInd (fun i => -(starRingEnd ℂ) (g i)) (by
      have h2 : (∑ i, (show L from g i • (show Bar L from -b.h i))) = 0 := hg
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (starRingEnd ℂ) (g i) • (-b.h i)
      rw [smul_neg, neg_smul]) i
    simpa using h1
  nondegen := b.nondegen
  sl2 i :=
    { h_ne_zero := neg_ne_zero.mpr (b.sl2 i).h_ne_zero
      lie_e_f := by
        change ⁅-b.f i, -b.e i⁆ = -b.h i
        rw [neg_lie, lie_neg, neg_neg, ← lie_skew, (b.sl2 i).lie_e_f]
      lie_h_e_nsmul := by
        have key : (⁅-b.h i, -b.f i⁆ : L) = (2 : ℕ) • (-b.f i) := by
          rw [neg_lie, lie_neg, neg_neg, (b.sl2 i).lie_h_f_nsmul, smul_neg]
        exact key
      lie_h_f_nsmul := by
        have key : (⁅-b.h i, -b.e i⁆ : L) = -((2 : ℕ) • (-b.e i)) := by
          rw [neg_lie, lie_neg, neg_neg, (b.sl2 i).lie_h_e_nsmul, smul_neg, neg_neg]
        exact key }
  lie_h_h i j := by
    change ⁅-b.h i, -b.h j⁆ = 0
    rw [neg_lie, lie_neg, neg_neg, b.lie_h_h]
  lie_h_e i j := by
    change ⁅-b.h j, -b.f i⁆ = b.A i j • -b.f i
    rw [neg_lie, lie_neg, neg_neg, b.lie_h_f, neg_smul, smul_neg]
  lie_h_f i j := by
    change ⁅-b.h j, -b.e i⁆ = -b.A i j • -b.e i
    rw [neg_lie, lie_neg, neg_neg, b.lie_h_e, neg_smul, smul_neg, neg_neg]
  lie_e_f_ne i j hij := by
    change ⁅-b.f i, -b.e j⁆ = 0
    rw [neg_lie, lie_neg, neg_neg, ← lie_skew, b.lie_e_f_ne _ _ hij.symm, neg_zero]

/-- The compact conjugation attached to a pinning. -/
theorem exists_compact {ι : Type*} [Finite ι] [FiniteDimensional ℂ L] [IsSimple ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis ι H) :
    ∃ τ : RealForm L, (∀ i, τ.conj (b.e i) = -b.f i) ∧ (∀ i, τ.conj (b.f i) = -b.e i) := by
  let φ : L ≃ₗ⁅ℂ⁆ Bar L := LieAlgebra.Basis.equivOfReindex (Equiv.refl ι) b (barBasis b) (by ext i j; rfl)
  have he : ∀ i, φ (b.e i) = (show Bar L from -b.f i) := fun i => (eqv_spec (Equiv.refl ι) b (barBasis b) _ i).1
  have hf : ∀ i, φ (b.f i) = (show Bar L from -b.e i) := fun i => (eqv_spec (Equiv.refl ι) b (barBasis b) _ i).2
  let t : L → L := fun x => φ x
  have hadd : ∀ x y, t (x + y) = t x + t y := fun x y => map_add φ x y
  have hsm : ∀ (c : ℂ) x, t (c • x) = (starRingEnd ℂ) c • t x := fun c x => map_smul φ c x
  have hlie : ∀ x y, t ⁅x, y⁆ = ⁅t x, t y⁆ := fun x y => LieEquiv.map_lie φ x y
  have hneg : ∀ x, t (-x) = -t x := fun x => map_neg φ x
  have he' : ∀ i, t (b.e i) = -b.f i := he
  have hf' : ∀ i, t (b.f i) = -b.e i := hf
  refine ⟨⟨t, hadd, hsm, hlie, ?_⟩, he', hf'⟩
  refine gen_ind b _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; rw [he', hneg, hf', neg_neg]
  · intro i; rw [hf', hneg, he', neg_neg]
  · have : t 0 = 0 := map_zero φ
    rw [this, this]
  · intro x y hx hy; rw [hadd, hadd, hx, hy]
  · intro c x hx; rw [hsm, hsm, hx, Complex.conj_conj]
  · intro x y hx hy; rw [hlie, hlie, hx, hy]

/-- The pinned action of the diagram automorphisms. -/
theorem exists_pinned {ι : Type*} [Finite ι] [FiniteDimensional ℂ L] [IsSimple ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis ι H) : ∃ θ : Dyn b.A →* LieAut L, IsPinned b θ := by
  have h : ∀ p : Dyn b.A, ∃ φ : LieAut L, ∀ i, φ.1 (b.e i) = b.e (p.1 i) ∧ φ.1 (b.f i) = b.f (p.1 i) := by
    intro p
    have hA : b.A.reindex p.1 p.1 = b.A := by
      ext i j
      exact (p⁻¹).2 i j
    let φ := LieAlgebra.Basis.equivOfReindex p.1 b b hA
    exact ⟨⟨φ.toLinearEquiv, fun x y => LieEquiv.map_lie φ x y⟩, fun i => eqv_spec p.1 b b hA i⟩
  choose F hF using h
  have huniq : ∀ φ ψ : LieAut L, (∀ i, φ.1 (b.e i) = ψ.1 (b.e i)) → (∀ i, φ.1 (b.f i) = ψ.1 (b.f i)) → φ = ψ := by
    intro φ ψ h1 h2
    apply Subtype.ext
    apply LinearEquiv.ext
    refine gen_ind b _ h1 h2 ?_ ?_ ?_ ?_
    · rw [map_zero, map_zero]
    · intro x y hx hy; rw [map_add, map_add, hx, hy]
    · intro c x hx; rw [map_smul, map_smul, hx]
    · intro x y hx hy; rw [φ.2, ψ.2, hx, hy]
  refine ⟨⟨⟨F, ?_⟩, ?_⟩, hF⟩
  · refine huniq _ _ (fun i => ?_) (fun i => ?_)
    · exact (hF 1 i).1
    · exact (hF 1 i).2
  · intro p r
    refine huniq _ _ (fun i => ?_) (fun i => ?_)
    · rw [(hF (p * r) i).1]
      change _ = (F p).1 ((F r).1 (b.e i))
      rw [(hF r i).1, (hF p _).1]; rfl
    · rw [(hF (p * r) i).2]
      change _ = (F p).1 ((F r).1 (b.f i))
      rw [(hF r i).2, (hF p _).2]; rfl

theorem pinned_unique {ι : Type*} [Finite ι] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis ι H) (θ θ' : Dyn b.A →* LieAut L) (h : IsPinned b θ) (h' : IsPinned b θ') : θ' = θ := by
  ext1 p
  apply Subtype.ext
  apply LinearEquiv.ext
  refine gen_ind b _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; rw [(h p i).1, (h' p i).1]
  · intro i; rw [(h p i).2, (h' p i).2]
  · rw [map_zero, map_zero]
  · intro x y hx hy; rw [map_add, map_add, hx, hy]
  · intro c x hx; rw [map_smul, map_smul, hx]
  · intro x y hx hy; rw [(θ' p).2, (θ p).2, hx, hy]

end Bar

section Pos

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

theorem kf_symm (x y : L) : killingForm ℂ L x y = killingForm ℂ L y x := LieModule.traceForm_comm ℂ L L x y

theorem kf_inv (a x y : L) : killingForm ℂ L ⁅a, x⁆ y = -killingForm ℂ L x ⁅a, y⁆ := by
  rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]

/-- minus the Hermitian Killing form -/
noncomputable def N (τ : RealForm L) (x : L) : ℝ := (-(killingForm ℂ L (τ.conj x) x)).re

theorem N_smul (τ : RealForm L) (c : ℂ) (x : L) : N τ (c • x) = Complex.normSq c * N τ x := by
  unfold N
  rw [τ.map_smul', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm c,
    ← Complex.normSq_eq_conj_mul_self, ← mul_neg, Complex.re_ofReal_mul]

theorem N_zero (τ : RealForm L) : N τ 0 = 0 := by simp [N]

variable {ι : Type*} [Fintype ι] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsKilling ℂ L]
  (b : LieAlgebra.Basis ι H) (τ : RealForm L)
  (h1 : ∀ i, τ.conj (b.e i) = -b.f i) (h2 : ∀ i, τ.conj (b.f i) = -b.e i)

theorem neg_conj (x : L) : τ.conj (-x) = -τ.conj x := by
  have := τ.map_smul' (-1) x
  simpa using this

include h1 h2 in
theorem conj_h (i : ι) : τ.conj (b.h i) = -b.h i := by
  rw [← (b.sl2 i).lie_e_f, τ.map_lie', h1, h2, neg_lie, lie_neg, neg_neg, ← lie_skew]

/-- the values of a weight on the coroots are integers -/
theorem weight_int (χ : Weight ℂ H L) (i : ι) : ∃ n : ℤ, χ (b.h' i) = n := by
  rw [← b.coroot_eq_h' i]
  exact ⟨_, apply_coroot_eq_cast _ χ⟩

include h1 h2 in
/-- the conjugation on the Cartan subalgebra -/
theorem conj_cartan (x : H) : ∃ x' : H, (x' : L) = -τ.conj x ∧ ∀ χ : Weight ℂ H L, χ x' = (starRingEnd ℂ) (χ x) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Submodule.span ℂ (Set.range b.h) := by
    rwa [← LieSubalgebra.mem_toSubmodule, b.coe_cartan_eq_span] at hx
  have main : ∀ x ∈ Submodule.span ℂ (Set.range b.h), ∃ (hx : x ∈ H) (x' : H), (x' : L) = -τ.conj x ∧
      ∀ χ : Weight ℂ H L, χ x' = (starRingEnd ℂ) (χ ⟨x, hx⟩) := by
    intro x hx'
    induction hx' using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      refine ⟨(b.h' j).2, b.h' j, ?_, fun χ => ?_⟩
      · rw [conj_h b τ h1 h2, neg_neg]; rfl
      · obtain ⟨n, hn⟩ := weight_int b χ j
        change χ (b.h' j) = (starRingEnd ℂ) (χ (b.h' j))
        rw [hn]; simp
    | zero =>
      refine ⟨H.zero_mem, 0, ?_, fun χ => ?_⟩
      · rw [(semi_real τ).zero]; simp
      · have : χ (0 : H) = 0 := χ.toLinear.map_zero
        rw [this]
        change 0 = (starRingEnd ℂ) (χ (0 : H))
        rw [this]; simp
    | add u v _ _ hu hv =>
      obtain ⟨hu, u', hu1, hu2⟩ := hu
      obtain ⟨hv, v', hv1, hv2⟩ := hv
      refine ⟨H.add_mem hu hv, u' + v', ?_, fun χ => ?_⟩
      · rw [τ.map_add', show ((u' + v' : H) : L) = (u' : L) + (v' : L) from rfl, hu1, hv1]; abel
      · have e1 : χ (u' + v') = χ u' + χ v' := χ.toLinear.map_add _ _
        have e2 : χ (⟨u, hu⟩ + ⟨v, hv⟩ : H) = χ ⟨u, hu⟩ + χ ⟨v, hv⟩ := χ.toLinear.map_add _ _
        change _ = (starRingEnd ℂ) (χ (⟨u, hu⟩ + ⟨v, hv⟩ : H))
        rw [e1, e2, hu2, hv2, map_add]
    | smul c u _ hu =>
      obtain ⟨hu, u', hu1, hu2⟩ := hu
      refine ⟨H.smul_mem c hu, (starRingEnd ℂ) c • u', ?_, fun χ => ?_⟩
      · rw [τ.map_smul', show (((starRingEnd ℂ) c • u' : H) : L) = (starRingEnd ℂ) c • (u' : L) from rfl, hu1, smul_neg]
      · have e1 : χ ((starRingEnd ℂ) c • u') = (starRingEnd ℂ) c * χ u' := χ.toLinear.map_smul _ _
        have e2 : χ (c • ⟨u, hu⟩ : H) = c * χ ⟨u, hu⟩ := χ.toLinear.map_smul _ _
        change _ = (starRingEnd ℂ) (χ (c • ⟨u, hu⟩ : H))
        rw [e1, e2, hu2, map_mul]
  obtain ⟨_, x', h3, h4⟩ := main x hx'
  exact ⟨x', h3, h4⟩

include h1 h2 in
/-- the conjugation exchanges opposite root spaces -/
theorem conj_root (χ : Weight ℂ H L) (x : L) (hx : x ∈ rootSpace H χ) : τ.conj x ∈ rootSpace H (-χ) := by
  refine (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, ?_⟩
  obtain ⟨h', h3, h4⟩ := conj_cartan b τ h1 h2 h
  have h5 : (h : L) = -τ.conj h' := by rw [h3, neg_conj, τ.conj_conj', neg_neg]
  have h6 : ⁅(h' : L), x⁆ = χ h' • x := lie_eq_smul_of_mem_rootSpace hx h'
  have h7 : ⁅(h : L), τ.conj x⁆ = -(χ h • τ.conj x) := by
    rw [h5, neg_lie, ← τ.map_lie', h6, τ.map_smul', h4, Complex.conj_conj]
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
  change ⁅(h : L), τ.conj x⁆ - (-χ h) • τ.conj x = 0
  rw [h7, neg_smul, sub_self]

include h1 h2 in
theorem orth (χ ψ : Weight ℂ H L) (hne : χ ≠ ψ) (x y : L) (hx : x ∈ rootSpace H χ) (hy : y ∈ rootSpace H ψ) :
    killingForm ℂ L (τ.conj x) y = 0 := by
  refine LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ L H (conj_root b τ h1 h2 χ x hx) hy ?_
  intro h
  apply hne
  ext z
  have := congrFun h z
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
  linear_combination -this

include h1 h2 in
/-- positivity on the Cartan subalgebra -/
theorem pos_cartan (x : H) (hx : (x : L) ≠ 0) : 0 < N τ x := by
  obtain ⟨x', h3, h4⟩ := conj_cartan b τ h1 h2 x
  have h5 : N τ x = ∑ χ : Weight ℂ H L, (Module.finrank ℂ (genWeightSpace L χ) : ℝ) * Complex.normSq (χ x) := by
    have h6 : -(killingForm ℂ L (τ.conj x) x) = LieModule.traceForm ℂ H L x' x := by
      rw [← LinearMap.neg_apply, ← map_neg, ← h3]; rfl
    unfold N
    rw [h6, LieModule.traceForm_eq_sum_finrank_nsmul]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    change (Module.finrank ℂ (genWeightSpace L χ) • (χ x' • χ x)).re = _
    rw [h4, smul_eq_mul, ← Complex.normSq_eq_conj_mul_self, nsmul_eq_mul]
    simp
  rw [h5]
  have hnn : ∀ χ : Weight ℂ H L, 0 ≤ (Module.finrank ℂ (genWeightSpace L χ) : ℝ) * Complex.normSq (χ x) :=
    fun χ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
  obtain ⟨χ, hχ⟩ : ∃ χ : Weight ℂ H L, χ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    have h7 : x ∈ (⨅ χ : Weight ℂ H L, χ.ker) := by
      rw [Submodule.mem_iInf]
      intro χ
      exact hcon χ
    rw [iInf_ker_weight_eq_bot] at h7
    rw [(Submodule.mem_bot ℂ).mp h7]; rfl
  refine Finset.sum_pos' (fun χ _ => hnn χ) ⟨χ, Finset.mem_univ _, ?_⟩
  refine mul_pos ?_ (Complex.normSq_pos.mpr hχ)
  have : 0 < Module.finrank ℂ (genWeightSpace L χ) := by
    rw [Module.finrank_pos_iff]
    obtain ⟨y, hy, hy0⟩ := χ.exists_ne_zero
    exact ⟨⟨y, hy⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩
  exact_mod_cast this

/-- on a root space it is enough to test one vector -/
theorem pos_one (χ : Weight ℂ H L) (hχ : χ.IsNonZero) (u : L) (hu : u ∈ rootSpace H χ) (hN : 0 < N τ u) :
    ∀ y ∈ rootSpace H χ, y ≠ 0 → 0 < N τ y := by
  intro y hy hy0
  have hu0 : u ≠ 0 := by
    intro h; rw [h, N_zero] at hN; exact lt_irrefl _ hN
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k • u = y := by
    simpa using (finrank_eq_one_iff_of_nonzero' (⟨u, hu⟩ : rootSpace H χ) (by simpa using hu0)).mp
      (finrank_rootSpace_eq_one χ hχ) ⟨y, hy⟩
  rw [← hk, N_smul]
  refine mul_pos (Complex.normSq_pos.mpr ?_) hN
  rintro rfl
  apply hy0
  rw [← hk, zero_smul]

theorem N_conj (x : L) : N τ (τ.conj x) = N τ x := by
  unfold N
  rw [τ.conj_conj', kf_symm]

include h1 h2 in
theorem pos_root (i : H.root) : ∀ y ∈ rootSpace H (i : Weight ℂ H L), y ≠ 0 → 0 < N τ y := by
  have hnz : ∀ i : H.root, (i : Weight ℂ H L).IsNonZero := fun i => LieSubalgebra.isNonZero_coe_root i
  have hsimp : ∀ j ∈ b.base.support, ∃ k : ι, (b.baseSupportEquiv k : H.root) = j := by
    intro j hj
    obtain ⟨k, hk⟩ := b.baseSupportEquiv.surjective ⟨j, hj⟩
    exact ⟨k, by rw [hk]⟩
  have hfun : ∀ k : ι, ∀ z : H, ((b.baseSupportEquiv k : H.root) : Weight ℂ H L) z = b.baseSupp k z := fun k z => rfl
  have hek : ∀ k : ι, b.e k ∈ rootSpace H ((b.baseSupportEquiv k : H.root) : Weight ℂ H L) := by
    intro k
    refine (LieModule.mem_genWeightSpace _ _ _).mpr fun z => ⟨1, ?_⟩
    rw [hfun]; simp
  have hfk : ∀ k : ι, b.f k ∈ rootSpace H (-((b.baseSupportEquiv k : H.root) : Weight ℂ H L)) := by
    intro k
    refine (LieModule.mem_genWeightSpace _ _ _).mpr fun z => ⟨1, ?_⟩
    rw [Pi.neg_apply, hfun]; simp
    rw [← lie_skew, neg_add_cancel]
  refine b.base.induction_add i (p := fun i : H.root => ∀ y ∈ rootSpace H (i : Weight ℂ H L), y ≠ 0 → 0 < N τ y) ?_ ?_ ?_
  · intro i hi y hy hy0
    have h3 := conj_root b τ h1 h2 _ y hy
    rw [← N_conj]
    refine hi _ ?_ ?_
    · have h4 : (rootSystem H).root ((rootSystem H).reflectionPerm i i) = -(rootSystem H).root i := by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      convert h3 using 2
      funext z
      have h5 : ((rootSystem H).reflectionPerm i i : Weight ℂ H L) z = -(i : Weight ℂ H L) z := LinearMap.congr_fun h4 z
      rw [Pi.neg_apply, h5, neg_neg]
    · intro h
      apply hy0
      rw [← τ.conj_conj' y, h, (semi_real τ).zero]
  · intro j hj
    obtain ⟨k, rfl⟩ := hsimp j hj
    refine pos_one τ _ (hnz _) (b.e k) (hek k) ?_
    have h3 := pos_cartan b τ h1 h2 (b.h' k) (b.sl2 k).h_ne_zero
    have h4 : N τ (b.h' k) = 2 * N τ (b.e k) := by
      unfold N
      change (-(killingForm ℂ L (τ.conj (b.h k)) (b.h k))).re = _
      rw [conj_h b τ h1 h2, h1, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg, neg_neg]
      have h5 : killingForm ℂ L (b.h k) (b.h k) = 2 * killingForm ℂ L (b.f k) (b.e k) := by
        conv_lhs => rw [← (b.sl2 k).lie_e_f]
        rw [(b.sl2 k).lie_e_f, ← (b.sl2 k).lie_e_f, kf_inv, ← lie_skew, (b.sl2 k).lie_e_f,
          (b.sl2 k).lie_h_e_nsmul, map_neg, neg_neg, map_nsmul, nsmul_eq_mul]
        norm_num
      rw [h5]; simp
    rw [h4] at h3
    linarith
  · intro i j l hl hi hj
    obtain ⟨k, rfl⟩ := hsimp j hj
    set α : Weight ℂ H L := ((b.baseSupportEquiv k : H.root) : Weight ℂ H L) with hα
    set γ : Weight ℂ H L := (i : Weight ℂ H L) with hγ
    have hαnz : α.IsNonZero := hnz _
    have hl' : ((l : Weight ℂ H L) : H → ℂ) = α + γ := by
      funext z
      have := LinearMap.congr_fun hl z
      have h9 : (l : Weight ℂ H L) z = γ z + α z := this
      rw [h9, Pi.add_apply, add_comm]
    have hcoroot : coroot α = b.h' k := b.coroot_eq_h' k
    -- the chain
    obtain ⟨m, hm, hm0⟩ := (chainTop α γ).exists_ne_zero
    have prim : (b.sl2 k).HasPrimitiveVectorWith m (chainLength α γ : ℂ) := by
      have h3 := lie_mem_genWeightSpace_of_mem_genWeightSpace (hek k) hm
      refine ⟨hm0, ?_, ?_⟩
      · have := chainLength_smul α γ hm
        rw [hcoroot] at this
        exact this.symm
      · rw [← hα, genWeightSpace_add_chainTop _ _ hαnz] at h3
        exact (LieSubmodule.mem_bot _).mp h3
    have htop : 1 ≤ chainTopCoeff α γ := by
      have h3 := (rootSpace_zsmul_add_ne_bot_iff α γ hαnz 1).mp (by
        rw [one_smul, ← hl']
        exact (l : Weight ℂ H L).genWeightSpace_ne_bot)
      exact_mod_cast h3.1
    have hlen := chainTopCoeff_le_chainLength α γ
    obtain ⟨n, hn⟩ : ∃ n, chainTopCoeff α γ = n + 1 := ⟨chainTopCoeff α γ - 1, by omega⟩
    have hzmem : ((toEnd ℂ L L (b.f k)) ^ (n + 1)) m ∈ rootSpace H γ := by
      have h3 := toEnd_pow_apply_mem (hfk k) hm (n + 1)
      convert h3 using 2
      rw [coe_chainTop', ← hα, hn]
      funext z
      simp
    have hz0 : ((toEnd ℂ L L (b.f k)) ^ (n + 1)) m ≠ 0 := prim.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega)
    have hez := prim.lie_e_pow_succ_toEnd_f n
    set z := ((toEnd ℂ L L (b.f k)) ^ (n + 1)) m with hz
    have hfz : ⁅b.f k, ⁅b.e k, z⁆⁆ = (((n + 1) * (chainLength α γ - n) : ℝ) : ℂ) • z := by
      rw [hez, lie_smul, hz, pow_succ']
      push_cast; rfl
    have hc : (0 : ℝ) < (n + 1) * (chainLength α γ - n) := by
      have : (n : ℝ) + 1 ≤ chainLength α γ := by exact_mod_cast (by omega : n + 1 ≤ chainLength α γ)
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      apply mul_pos <;> linarith
    have hu : ⁅b.e k, z⁆ ∈ rootSpace H (l : Weight ℂ H L) := by
      have h3 := lie_mem_genWeightSpace_of_mem_genWeightSpace (hek k) hzmem
      rw [← hα, ← hl'] at h3
      exact h3
    refine pos_one τ _ (hnz l) _ hu ?_
    have h3 : N τ ⁅b.e k, z⁆ = ((n + 1) * (chainLength α γ - n)) * N τ z := by
      unfold N
      rw [τ.map_lie', h1, neg_lie, map_neg, LinearMap.neg_apply, kf_inv, neg_neg, hfz, map_smul, smul_eq_mul, ← mul_neg,
        Complex.re_ofReal_mul]
    rw [h3]
    exact mul_pos hc (hi z hzmem hz0)

include h1 h2 in
/-- The conjugation attached to a pinning is compact. -/
theorem pos_all (x : L) (hx : x ≠ 0) : 0 < N τ x := by
  have hw : ∀ (χ : Weight ℂ H L), ∀ y ∈ rootSpace H χ, y ≠ 0 → 0 < N τ y := by
    intro χ y hy hy0
    by_cases hχ : χ.IsZero
    · have h3 : y ∈ H := by
        rw [show (χ : H → ℂ) = 0 from hχ, rootSpace_zero_eq] at hy
        exact hy
      exact pos_cartan b τ h1 h2 ⟨y, h3⟩ hy0
    · exact pos_root b τ h1 h2 ⟨χ, by simpa using hχ⟩ y hy hy0
  have htop : x ∈ ⨆ χ : Weight ℂ H L, (genWeightSpace L χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top']
    trivial
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp htop
  have hx' : x = ∑ χ : Weight ℂ H L, f χ := by
    rw [← hsum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hN : N τ x = ∑ χ : Weight ℂ H L, N τ (f χ) := by
    unfold N
    conv_lhs => rw [hx']
    rw [(semi_real τ).sum, map_sum, ← Finset.sum_neg_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [map_sum (killingForm ℂ L), LinearMap.sum_apply, Finset.sum_eq_single χ]
    · intro ψ _ hne
      exact orth b τ h1 h2 ψ χ hne _ _ (hf ψ) (hf χ)
    · simp
  rw [hN]
  obtain ⟨χ, hχ⟩ : ∃ χ, f χ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    rw [hx']
    exact Finset.sum_eq_zero fun χ _ => hcon χ
  refine Finset.sum_pos' (fun ψ _ => ?_) ⟨χ, Finset.mem_univ _, hw χ _ (hf χ) hχ⟩
  by_cases h0 : f ψ = 0
  · rw [h0, N_zero]
  · exact (hw ψ _ (hf ψ) h0).le

end Pos

end P499359

namespace P499359

section Two

variable {Γ G : Type*} [Group Γ] [Group G] (a : Γ →* MulAut G)

theorem cocycle_one (c : Cocycle a) : c.toFun 1 = 1 := by
  have := c.map_mul' 1 1
  rw [mul_one, map_one] at this
  exact (left_eq_mul.mp this)

variable {a} {γ : Γ} (hγ : ∀ s : Γ, s = 1 ∨ s = γ) (hγ1 : γ ≠ 1) (hγ2 : γ * γ = 1)

include hγ2 in
theorem cocycle_gen (c : Cocycle a) : c.toFun γ * a γ (c.toFun γ) = 1 := by
  rw [← c.map_mul', hγ2, cocycle_one]

include hγ in
theorem coh_iff (c c' : Cocycle a) :
    Quotient.mk (cohomologous a) c = Quotient.mk (cohomologous a) c' ↔
      ∃ g : G, c'.toFun γ = g⁻¹ * c.toFun γ * a γ g := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg γ⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, fun s => ?_⟩
    rcases hγ s with rfl | rfl
    · rw [cocycle_one, cocycle_one, map_one]; simp
    · exact hg

include hγ hγ1 hγ2 in
theorem exists_cocycle (g : G) (hg : g * a γ g = 1) : ∃ c : Cocycle a, c.toFun γ = g := by
  classical
  refine ⟨⟨fun s => if s = 1 then 1 else g, ?_⟩, if_neg hγ1⟩
  intro s t
  rcases hγ s with rfl | rfl <;> rcases hγ t with rfl | rfl
  · simp
  · simp
  · simp
  · rw [hγ2, if_pos rfl, if_neg hγ1, hg]

end Two

section Main

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

theorem conj_mem (φ : L ≃ₗ[ℂ] L) (hφ : φ ∈ LieAut L) (g : L ≃ₗ[ℂ] L) (hg : g ∈ adjointGroup L) :
    φ * g * φ⁻¹ ∈ adjointGroup L :=
  twist_mem (fun x => φ x) (fun x => φ⁻¹ x) (semi_of_mem hφ) (semi_of_mem (inv_mem hφ))
    (fun x => LinearEquiv.apply_symm_apply φ x) (fun x => LinearEquiv.symm_apply_apply φ x) g hg

/-- conjugation by an automorphism -/
def conjAut (φ : LieAut L) : MulAut (adjointGroup L) where
  toFun g := ⟨φ.1 * g.1 * φ.1⁻¹, conj_mem φ.1 φ.2 g.1 g.2⟩
  invFun g := ⟨φ.1⁻¹ * g.1 * φ.1, by
    have := conj_mem φ.1⁻¹ (inv_mem φ.2) g.1 g.2
    rwa [inv_inv] at this⟩
  left_inv g := Subtype.ext (by simp [mul_assoc])
  right_inv g := Subtype.ext (by simp [mul_assoc])
  map_mul' g h := Subtype.ext (by simp [mul_assoc])

theorem exists_act {Γ : Type*} [Group Γ] (θ : Γ →* LieAut L) :
    ∃ a : Γ →* MulAut (adjointGroup L), ∀ (p : Γ) (g : adjointGroup L), (a p g).1 = (θ p).1 * g.1 * (θ p).1⁻¹ := by
  refine ⟨⟨⟨fun p => conjAut (θ p), ?_⟩, ?_⟩, fun p g => rfl⟩
  · ext1 g
    apply Subtype.ext
    change (θ 1).1 * g.1 * (θ 1).1⁻¹ = g.1
    rw [map_one]; simp
  · intro p q
    ext1 g
    apply Subtype.ext
    change (θ (p * q)).1 * g.1 * (θ (p * q)).1⁻¹ = (θ p).1 * ((θ q).1 * g.1 * (θ q).1⁻¹) * (θ p).1⁻¹
    rw [map_mul]
    simp [mul_assoc]

/-- conjugation by a real form -/
def conjReal (σ : RealForm L) : MulAut (adjointGroup L) where
  toFun g := ⟨twist σ.conj σ.conj (semi_real σ) (semi_real σ) σ.conj_conj' σ.conj_conj' g.1, twist_mem _ _ _ _ _ _ _ g.2⟩
  invFun g := ⟨twist σ.conj σ.conj (semi_real σ) (semi_real σ) σ.conj_conj' σ.conj_conj' g.1, twist_mem _ _ _ _ _ _ _ g.2⟩
  left_inv g := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change σ.conj (σ.conj (g.1 (σ.conj (σ.conj x)))) = g.1 x
    rw [σ.conj_conj', σ.conj_conj']
  right_inv g := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change σ.conj (σ.conj (g.1 (σ.conj (σ.conj x)))) = g.1 x
    rw [σ.conj_conj', σ.conj_conj']
  map_mul' g h := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change σ.conj (g.1 (h.1 (σ.conj x))) = σ.conj (g.1 (σ.conj (σ.conj (h.1 (σ.conj x)))))
    rw [σ.conj_conj']

theorem gal_cases (s : ℂ ≃ₐ[ℝ] ℂ) : s = 1 ∨ s = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj (s : ℂ →ₐ[ℝ] ℂ) with h | h
  · left; ext x; exact DFunLike.congr_fun h x
  · right; ext x; exact DFunLike.congr_fun h x

theorem gal_ne : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h Complex.I
  have h2 : (starRingEnd ℂ) Complex.I = Complex.I := this
  rw [Complex.conj_I] at h2
  have h3 := congrArg Complex.im h2
  norm_num at h3

theorem gal_sq : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 := by
  ext x; exact Complex.conj_conj x

theorem exists_act_real (σ : RealForm L) :
    ∃ a : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut (adjointGroup L), ∀ (g : adjointGroup L) (x : L),
      (a Complex.conjAe g).1 x = σ.conj (g.1 (σ.conj x)) := by
  classical
  refine ⟨⟨⟨fun s => if s = 1 then 1 else conjReal σ, if_pos rfl⟩, ?_⟩, fun g x => ?_⟩
  · intro s t
    change (if s * t = 1 then 1 else conjReal σ) = (if s = 1 then 1 else conjReal σ) * (if t = 1 then 1 else conjReal σ)
    rcases gal_cases s with rfl | rfl <;> rcases gal_cases t with rfl | rfl
    · simp
    · simp
    · simp
    · rw [gal_sq, if_pos rfl, if_neg gal_ne]
      ext1 g
      exact ((conjReal σ).left_inv g).symm
  · change ((if (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 1 then 1 else conjReal σ : MulAut (adjointGroup L)) g).1 x = _
    rw [if_neg gal_ne]; rfl

theorem inv_ap (g : L ≃ₗ[ℂ] L) (x : L) : g (g⁻¹ x) = x := LinearEquiv.apply_symm_apply g x
theorem ap_inv (g : L ≃ₗ[ℂ] L) (x : L) : g⁻¹ (g x) = x := LinearEquiv.symm_apply_apply g x

/-- An action of a two-element group by conjugation with `s`, in terms of maps of `L`. -/
theorem gen_iff {Γ : Type*} [Group Γ] {a : Γ →* MulAut (adjointGroup L)} {γ : Γ} (s : L → L) (hss : ∀ x, s (s x) = x)
    (ha : ∀ (g : adjointGroup L) x, (a γ g).1 x = s (g.1 (s x))) (g : adjointGroup L) :
    g * a γ g = 1 ↔ ∀ x, g.1 (s (g.1 (s x))) = x := by
  constructor
  · intro h x
    have h1 := congrArg (fun k : adjointGroup L => k.1 x) h
    change g.1 ((a γ g).1 x) = x at h1
    rwa [ha] at h1
  · intro h
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change g.1 ((a γ g).1 x) = x
    rw [ha, h]

theorem conj_iff {Γ : Type*} [Group Γ] {a : Γ →* MulAut (adjointGroup L)} {γ : Γ} (s : L → L) (hss : ∀ x, s (s x) = x)
    (ha : ∀ (g : adjointGroup L) x, (a γ g).1 x = s (g.1 (s x))) (g1 g2 h : adjointGroup L) :
    g2 = h⁻¹ * g1 * a γ h ↔ ∀ x, g1.1 (s (h.1 x)) = h.1 (g2.1 (s x)) := by
  constructor
  · intro e x
    rw [e]
    change _ = h.1 (h.1⁻¹ (g1.1 ((a γ h).1 (s x))))
    rw [inv_ap, ha, hss]
  · intro e
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change _ = h.1⁻¹ (g1.1 ((a γ h).1 x))
    have := e (s x)
    rw [hss] at this
    rw [ha, this, ap_inv]

variable [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]

theorem commute_tau (τ : RealForm L) (s s' : L → L) (hs' : ∀ x, s' x = s (τ.conj x))
    (g : L ≃ₗ[ℂ] L) (h : ∀ x, g (s (g (s x))) = x) (h' : ∀ x, g (s' (g (s' x))) = x) (x : L) :
    τ.conj (g (s x)) = g (s (τ.conj x)) := by
  have h1 := h' (τ.conj x)
  rw [hs', hs', τ.conj_conj'] at h1
  have h2 := congrArg (fun z => g (s z)) h1
  rw [h] at h2
  exact h2

theorem transfer (τ : RealForm L)
    (hτ : ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj x) x)).re) (s s' : L → L) (hs : Semi s)
    (hs' : ∀ x, s' x = s (τ.conj x))
    (g1 g2 : adjointGroup L) (h1 : ∀ x, g1.1 (s (g1.1 (s x))) = x) (h1' : ∀ x, g1.1 (s' (g1.1 (s' x))) = x)
    (h2 : ∀ x, g2.1 (s (g2.1 (s x))) = x) (h2' : ∀ x, g2.1 (s' (g2.1 (s' x))) = x)
    (hh : ∃ h : adjointGroup L, ∀ x, g1.1 (s (h.1 x)) = h.1 (g2.1 (s x))) :
    ∃ h : adjointGroup L, ∀ x, g1.1 (s' (h.1 x)) = h.1 (g2.1 (s' x)) := by
  obtain ⟨h, hh⟩ := hh
  obtain ⟨k, hk, hk1, hk2⟩ := conj_by_compact τ hτ (fun x => g2.1 (s x)) (fun x => g1.1 (s x))
    ((semi_of_mem (adjointGroup_le g2.2)).comp hs)
    (commute_tau τ s s' hs' g2.1 h2 h2') (commute_tau τ s s' hs' g1.1 h1 h1') h.1 h.2 hh
  refine ⟨⟨k, hk⟩, fun x => ?_⟩
  change g1.1 (s' (k x)) = k (g2.1 (s' x))
  rw [hs', hs', hk1]
  exact hk2 _

theorem rep_gen (τ : RealForm L)
    (hτ : ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj x) x)).re) {Γ : Type*} [Group Γ]
    {a : Γ →* MulAut (adjointGroup L)} {γ : Γ} (s s' : L → L) (hs : Semi s) (hss : ∀ x, s (s x) = x)
    (hs' : ∀ x, s' x = s (τ.conj x))
    (ha : ∀ (g : adjointGroup L) x, (a γ g).1 x = s (g.1 (s x)))
    (g0 : adjointGroup L) (h0 : ∀ x, g0.1 (s (g0.1 (s x))) = x) :
    ∃ g φ : adjointGroup L, g = φ⁻¹ * g0 * a γ φ ∧ (∀ x, g.1 (s (g.1 (s x))) = x) ∧
      ∀ x, g.1 (s' (g.1 (s' x))) = x := by
  obtain ⟨φ, hφ, h1⟩ := conj_to_compact τ hτ (fun x => g0.1 (s x)) ((semi_of_mem (adjointGroup_le g0.2)).comp hs) h0
  have h2 : ∀ x, (((⟨φ, hφ⟩ : adjointGroup L)⁻¹ * g0 * a γ ⟨φ, hφ⟩ : adjointGroup L)).1 (s x) = φ⁻¹ (g0.1 (s (φ x))) := by
    intro x
    change φ⁻¹ (g0.1 ((a γ ⟨φ, hφ⟩).1 (s x))) = _
    rw [ha, hss]
  refine ⟨_, ⟨φ, hφ⟩, rfl, fun x => ?_, fun x => ?_⟩
  · rw [h2, h2, inv_ap, h0, ap_inv]
  · rw [hs', hs', h2, h2, h1, inv_ap, τ.conj_conj', h0, ap_inv]

/-- The compact conjugation of a Cartan involution. -/
theorem compact_of_cartan (θ : LieAut L) (σ : RealForm L) (h : IsCartanInvolution θ σ) :
    ∃ τ : RealForm L, (∀ x, τ.conj x = θ.1 (σ.conj x)) ∧
      ∀ x : L, x ≠ 0 → 0 < (-(killingForm ℂ L (τ.conj x) x)).re := by
  obtain ⟨h1, h2, h3⟩ := h
  have hS := (semi_of_mem θ.2).comp (semi_real σ)
  let τ : RealForm L :=
    { conj := fun x => θ.1 (σ.conj x)
      map_add' := hS.add
      map_smul' := fun c x => by rw [σ.map_smul', map_smul]
      map_lie' := hS.lie
      conj_conj' := fun x => by rw [h2, h1, σ.conj_conj'] }
  refine ⟨τ, fun x => rfl, fun x hx => ?_⟩
  have h3' : ∀ x : L, τ.conj x = x → x ≠ 0 → (killingForm ℂ L x x).re < 0 := h3
  have hle : ∀ x : L, τ.conj x = x → (killingForm ℂ L x x).re ≤ 0 := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0]; simp
    · exact (h3' x hx h0).le
  have hI : ∀ z, τ.conj (Complex.I • z) = -(Complex.I • τ.conj z) := by
    intro z; rw [τ.map_smul', Complex.conj_I, neg_smul]
  have hn : ∀ z, τ.conj (-z) = -τ.conj z := fun z => neg_conj τ z
  have hu : τ.conj (x + τ.conj x) = x + τ.conj x := by rw [τ.map_add', τ.conj_conj', add_comm]
  have hv : τ.conj (Complex.I • (x - τ.conj x)) = Complex.I • (x - τ.conj x) := by
    rw [hI, sub_eq_add_neg, τ.map_add', hn, τ.conj_conj', ← smul_neg, neg_add, neg_neg, add_comm]
  have hsum : 4 * killingForm ℂ L (τ.conj x) x = killingForm ℂ L (x + τ.conj x) (x + τ.conj x)
      + killingForm ℂ L (Complex.I • (x - τ.conj x)) (Complex.I • (x - τ.conj x)) := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [kf_symm x (τ.conj x)]
    linear_combination (-(killingForm ℂ L x x) + 2 * killingForm ℂ L (τ.conj x) x
      - killingForm ℂ L (τ.conj x) (τ.conj x)) * Complex.I_sq
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, show (4 * killingForm ℂ L (τ.conj x) x).re = 4 * (killingForm ℂ L (τ.conj x) x).re by simp] at hre
  rw [Complex.neg_re]
  by_cases hu0 : x + τ.conj x = 0
  · have hv0 : Complex.I • (x - τ.conj x) ≠ 0 := by
      intro h
      rw [smul_eq_zero] at h
      rcases h with h | h
      · exact Complex.I_ne_zero h
      · apply hx
        have h5 : (2 : ℂ) • x = (x + τ.conj x) + (x - τ.conj x) := by module
        rw [hu0, h, add_zero, smul_eq_zero] at h5
        exact h5.resolve_left two_ne_zero
    have := h3' _ hv hv0
    have := hle _ hu
    linarith
  · have := h3' _ hu hu0
    have := hle _ hv
    linarith

/-- the real form `g σ` attached to a cocycle -/
def formOf (σ : RealForm L) (g : adjointGroup L) (h : ∀ x, g.1 (σ.conj (g.1 (σ.conj x))) = x) : InnerForm σ :=
  ⟨{ conj := fun x => g.1 (σ.conj x)
     map_add' := fun x y => by rw [σ.map_add', map_add]
     map_smul' := fun c x => by rw [σ.map_smul', map_smul]
     map_lie' := fun x y => by rw [σ.map_lie', adjointGroup_le g.2]
     conj_conj' := h }, g.1, g.2, fun _ => rfl⟩

theorem real_class (σ : RealForm L) (a' : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut (adjointGroup L))
    (ha' : ∀ (g : adjointGroup L) (x : L), (a' Complex.conjAe g).1 x = σ.conj (g.1 (σ.conj x))) :
    ∃ E : H1 a' ≃ InnerClass σ, ∀ (c' : Cocycle a') (s : InnerForm σ),
      (∀ x : L, s.1.conj x = (c'.toFun Complex.conjAe).1 (σ.conj x)) →
        E (Quotient.mk (cohomologous a') c') = Quotient.mk (innerConj σ) s := by
  have hc : ∀ c' : Cocycle a', ∀ x, (c'.toFun Complex.conjAe).1 (σ.conj ((c'.toFun Complex.conjAe).1 (σ.conj x))) = x :=
    fun c' => (gen_iff σ.conj σ.conj_conj' ha' _).mp (cocycle_gen gal_sq c')
  let f : Cocycle a' → InnerForm σ := fun c' => formOf σ _ (hc c')
  have hf : ∀ c' x, (f c').1.conj x = (c'.toFun Complex.conjAe).1 (σ.conj x) := fun _ _ => rfl
  have hiff : ∀ c c' : Cocycle a', Quotient.mk (cohomologous a') c = Quotient.mk (cohomologous a') c' ↔
      Quotient.mk (innerConj σ) (f c) = Quotient.mk (innerConj σ) (f c') := by
    intro c c'
    rw [coh_iff gal_cases, Quotient.eq]
    constructor
    · rintro ⟨g, hg⟩
      rw [conj_iff σ.conj σ.conj_conj' ha'] at hg
      refine ⟨g.1⁻¹, inv_mem g.2, fun x => ?_⟩
      have := hg (g.1⁻¹ x)
      rw [inv_ap] at this
      rw [hf, hf, this, ap_inv]
    · rintro ⟨g, hg, h⟩
      refine ⟨⟨g⁻¹, inv_mem hg⟩, ?_⟩
      rw [conj_iff σ.conj σ.conj_conj' ha']
      intro x
      have h3 := h (g⁻¹ x)
      rw [inv_ap, hf, hf] at h3
      change (c.toFun Complex.conjAe).1 (σ.conj (g⁻¹ x)) = g⁻¹ ((c'.toFun Complex.conjAe).1 (σ.conj x))
      rw [h3, ap_inv]
  let F : H1 a' → InnerClass σ := Quotient.lift (fun c => Quotient.mk (innerConj σ) (f c))
    (fun c c' h => (hiff c c').mp (Quotient.sound h))
  have hF : Function.Bijective F := by
    constructor
    · intro q q'
      induction q using Quotient.ind
      induction q' using Quotient.ind
      exact (hiff _ _).mpr
    · intro q
      induction q using Quotient.ind with
      | _ s =>
      obtain ⟨g, hg, h⟩ := s.2
      obtain ⟨c, hc1⟩ := exists_cocycle gal_cases gal_ne gal_sq (a := a') ⟨g, hg⟩
        ((gen_iff σ.conj σ.conj_conj' ha' _).mpr (fun x => by
          change g (σ.conj (g (σ.conj x))) = x
          rw [← h, ← h, s.1.conj_conj']))
      refine ⟨Quotient.mk _ c, ?_⟩
      refine Quotient.sound ⟨1, one_mem _, fun x => ?_⟩
      change s.1.conj x = (c.toFun Complex.conjAe).1 (σ.conj x)
      rw [hc1, h]
  refine ⟨Equiv.ofBijective F hF, fun c' s h => ?_⟩
  refine Quotient.sound ⟨1, one_mem _, fun x => ?_⟩
  change s.1.conj x = (c'.toFun Complex.conjAe).1 (σ.conj x)
  exact h x

theorem cartan_galois {Γ : Type*} [Group Γ] {γ : Γ} (hγ : ∀ s : Γ, s = 1 ∨ s = γ) (hγ1 : γ ≠ 1) (hγ2 : γ * γ = 1)
    (θ : LieAut L) (σ : RealForm L) (h : IsCartanInvolution θ σ) (a : Γ →* MulAut (adjointGroup L))
    (ha : ∀ (g : adjointGroup L) x, (a γ g).1 x = θ.1 (g.1 (θ.1 x)))
    (a' : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut (adjointGroup L))
    (ha' : ∀ (g : adjointGroup L) (x : L), (a' Complex.conjAe g).1 x = σ.conj (g.1 (σ.conj x))) :
    ∃ F : H1 a ≃ H1 a',
      (∀ (c : Cocycle a) (c' : Cocycle a'), c.toFun γ = c'.toFun Complex.conjAe →
        F (Quotient.mk (cohomologous a) c) = Quotient.mk (cohomologous a') c') ∧
      ∀ q : H1 a, ∃ (c : Cocycle a) (c' : Cocycle a'),
        Quotient.mk (cohomologous a) c = q ∧ c.toFun γ = c'.toFun Complex.conjAe := by
  obtain ⟨τ, ht, hτ⟩ := compact_of_cartan θ σ h
  obtain ⟨h1, h2, -⟩ := h
  have hθ : Semi (fun x => θ.1 x) := semi_of_mem θ.2
  have hσ := semi_real σ
  have e1 : ∀ x, σ.conj x = θ.1 (τ.conj x) := fun x => by rw [ht, h1]
  have e2 : ∀ x, θ.1 x = σ.conj (τ.conj x) := fun x => by rw [ht, h2, σ.conj_conj']
  have hc : ∀ c : Cocycle a, ∀ x, (c.toFun γ).1 (θ.1 ((c.toFun γ).1 (θ.1 x))) = x :=
    fun c => (gen_iff (fun x => θ.1 x) h1 ha _).mp (cocycle_gen hγ2 c)
  have hc' : ∀ c' : Cocycle a', ∀ x, (c'.toFun Complex.conjAe).1 (σ.conj ((c'.toFun Complex.conjAe).1 (σ.conj x))) = x :=
    fun c' => (gen_iff σ.conj σ.conj_conj' ha' _).mp (cocycle_gen gal_sq c')
  have hiff : ∀ (c₁ c₂ : Cocycle a) (c₁' c₂' : Cocycle a'), c₁.toFun γ = c₁'.toFun Complex.conjAe →
      c₂.toFun γ = c₂'.toFun Complex.conjAe →
      (Quotient.mk (cohomologous a) c₁ = Quotient.mk (cohomologous a) c₂ ↔
        Quotient.mk (cohomologous a') c₁' = Quotient.mk (cohomologous a') c₂') := by
    intro c₁ c₂ c₁' c₂' e₁ e₂
    rw [coh_iff hγ, coh_iff gal_cases]
    have k1 := hc c₁
    have k2 := hc c₂
    have k1' := hc' c₁'
    have k2' := hc' c₂'
    simp only [conj_iff (fun x => θ.1 x) h1 ha, conj_iff σ.conj σ.conj_conj' ha']
    rw [← e₁] at k1' ⊢
    rw [← e₂] at k2' ⊢
    constructor
    · exact transfer τ hτ (fun x => θ.1 x) σ.conj hθ e1 _ _ k1 k1' k2 k2'
    · exact transfer τ hτ σ.conj (fun x => θ.1 x) hσ e2 _ _ k1' k1 k2' k2
  have rep : ∀ q : H1 a, ∃ (c : Cocycle a) (c' : Cocycle a'),
      Quotient.mk (cohomologous a) c = q ∧ c.toFun γ = c'.toFun Complex.conjAe := by
    intro q
    induction q using Quotient.ind with
    | _ c0 =>
    obtain ⟨g, φ, hg, hg1, hg2⟩ := rep_gen τ hτ (fun x => θ.1 x) σ.conj hθ h1 e1 ha _ (hc c0)
    obtain ⟨c, hcg⟩ := exists_cocycle hγ hγ1 hγ2 (a := a) g ((gen_iff (fun x => θ.1 x) h1 ha _).mpr hg1)
    obtain ⟨c', hcg'⟩ := exists_cocycle gal_cases gal_ne gal_sq (a := a') g
      ((gen_iff σ.conj σ.conj_conj' ha' _).mpr hg2)
    refine ⟨c, c', ?_, by rw [hcg, hcg']⟩
    symm
    rw [coh_iff hγ]
    exact ⟨φ, by rw [hcg, hg]⟩
  have rep' : ∀ q : H1 a', ∃ (c : Cocycle a) (c' : Cocycle a'),
      Quotient.mk (cohomologous a') c' = q ∧ c.toFun γ = c'.toFun Complex.conjAe := by
    intro q
    induction q using Quotient.ind with
    | _ c0 =>
    obtain ⟨g, φ, hg, hg1, hg2⟩ := rep_gen τ hτ σ.conj (fun x => θ.1 x) hσ σ.conj_conj' e2 ha' _ (hc' c0)
    obtain ⟨c, hcg⟩ := exists_cocycle hγ hγ1 hγ2 (a := a) g ((gen_iff (fun x => θ.1 x) h1 ha _).mpr hg2)
    obtain ⟨c', hcg'⟩ := exists_cocycle gal_cases gal_ne gal_sq (a := a') g
      ((gen_iff σ.conj σ.conj_conj' ha' _).mpr hg1)
    refine ⟨c, c', ?_, by rw [hcg, hcg']⟩
    symm
    rw [coh_iff gal_cases]
    exact ⟨φ, by rw [hcg', hg]⟩
  choose C C' hC hCC using rep
  let F : H1 a → H1 a' := fun q => Quotient.mk (cohomologous a') (C' q)
  have hF : ∀ (c : Cocycle a) (c' : Cocycle a'), c.toFun γ = c'.toFun Complex.conjAe →
      F (Quotient.mk (cohomologous a) c) = Quotient.mk (cohomologous a') c' := by
    intro c c' e
    exact (hiff _ _ _ _ (hCC _) e).mp (hC _)
  have hbij : Function.Bijective F := by
    constructor
    · intro q q' e
      rw [← hC q, ← hC q']
      exact (hiff _ _ _ _ (hCC q) (hCC q')).mpr e
    · intro q'
      obtain ⟨c, c', e, e'⟩ := rep' q'
      exact ⟨Quotient.mk _ c, by rw [hF c c' e', e]⟩
  exact ⟨Equiv.ofBijective F hbij, hF, fun q => ⟨C q, C' q, hC q, hCC q⟩⟩

end Main

/-- The pinned involution is the Cartan involution of a real form. -/
theorem exists_real {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    (θ : Dyn b.A →* LieAut L) (hθ : IsPinned b θ) (p : Dyn b.A) (hp : p * p = 1) :
    ∃ σ : RealForm L, IsCartanInvolution (θ p) σ := by
  have := b.isCartanSubalgebra
  obtain ⟨τ, h1, h2⟩ := exists_compact b
  have hpp : ∀ x, (θ p).1 ((θ p).1 x) = x := by
    intro x
    have h3 : θ p * θ p = 1 := by rw [← map_mul, hp, map_one]
    exact congrArg (fun k : LieAut L => k.1 x) h3
  have hneg : ∀ x, τ.conj (-x) = -τ.conj x := fun x => neg_conj τ x
  have hcomm : ∀ x, (θ p).1 (τ.conj x) = τ.conj ((θ p).1 x) := by
    refine gen_ind b _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; rw [h1, map_neg, (hθ p i).2, (hθ p i).1, h1]
    · intro i; rw [h2, map_neg, (hθ p i).2, (hθ p i).1, h2]
    · rw [map_zero, (semi_real τ).zero, map_zero]
    · intro x y hx hy; rw [τ.map_add', map_add, map_add, τ.map_add', hx, hy]
    · intro c x hx; rw [τ.map_smul', map_smul, map_smul, τ.map_smul', hx]
    · intro x y hx hy; rw [τ.map_lie', (θ p).2, (θ p).2, τ.map_lie', hx, hy]
  have hS := (semi_of_mem (θ p).2).comp (semi_real τ)
  let σ : RealForm L :=
    { conj := fun x => (θ p).1 (τ.conj x)
      map_add' := hS.add
      map_smul' := fun c x => by rw [τ.map_smul', map_smul]
      map_lie' := hS.lie
      conj_conj' := fun x => by rw [← hcomm, hpp, τ.conj_conj'] }
  refine ⟨σ, hpp, fun x => ?_, fun x hx hx0 => ?_⟩
  · change (θ p).1 ((θ p).1 (τ.conj x)) = (θ p).1 (τ.conj ((θ p).1 x))
    rw [hcomm]
  · have h3 : τ.conj x = x := by
      have h4 : (θ p).1 ((θ p).1 (τ.conj x)) = x := hx
      rwa [hpp] at h4
    have h5 := pos_all b τ h1 h2 x hx0
    unfold N at h5
    rw [h3, Complex.neg_re] at h5
    linarith

end P499359

theorem OMA.solution : type_of% @OMA.S_mo_499359_c2.main := by
  intro ι L _ _ _ _ _ H b
  obtain ⟨θ, hθ⟩ := P499359.exists_pinned b
  obtain ⟨a, ha⟩ := P499359.exists_act θ
  refine ⟨θ, hθ, fun θ' h' => P499359.pinned_unique b θ θ' hθ h', a, ha, ?_, ?_⟩
  · intro h1
    obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.mp h1
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun q q' => ?_⟩, ⟨Quotient.mk _ ⟨fun _ => 1, fun s t => by simp⟩⟩⟩
    induction q using Quotient.ind with
    | _ c =>
    induction q' using Quotient.ind with
    | _ c' =>
    congr 1
    obtain ⟨f, hf⟩ := c
    obtain ⟨f', hf'⟩ := c'
    have : f = f' := by
      funext s
      rw [Subsingleton.elim s 1]
      exact (P499359.cocycle_one a ⟨f, hf⟩).trans (P499359.cocycle_one a ⟨f', hf'⟩).symm
    subst this
    rfl
  · intro h2 p hp
    have hcases : ∀ s : OMA.S_mo_499359_c2.Dyn b.A, s = 1 ∨ s = p := by
      intro s
      obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : OMA.S_mo_499359_c2.Dyn b.A)).mp h2
      by_cases hs : s = 1
      · exact Or.inl hs
      · exact Or.inr ((hy s hs).trans (hy p hp).symm)
    have hpp : p * p = 1 := by
      rcases hcases (p * p) with h | h
      · exact h
      · exact absurd (mul_eq_left.mp h) hp
    refine ⟨P499359.exists_real b θ hθ p hpp, fun σ hσ => ?_⟩
    obtain ⟨a', ha'⟩ := P499359.exists_act_real σ
    have hinv : ∀ x, (θ p).1⁻¹ x = (θ p).1 x := by
      intro x
      apply (θ p).1.injective
      rw [P499359.inv_ap, hσ.1]
    have ha2 : ∀ (g : OMA.S_mo_499359_c2.adjointGroup L) x, (a p g).1 x = (θ p).1 (g.1 ((θ p).1 x)) := by
      intro g x
      rw [ha]
      change (θ p).1 (g.1 ((θ p).1⁻¹ x)) = _
      rw [hinv]
    obtain ⟨F, hF⟩ := P499359.cartan_galois hcases hp hpp (θ p) σ hσ a ha2 a' ha'
    obtain ⟨E, hE⟩ := P499359.real_class σ a' ha'
    exact ⟨a', ha', ⟨F, hF⟩, ⟨E, hE⟩, Nat.card_congr (F.trans E)⟩
