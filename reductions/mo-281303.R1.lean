import OMAStatements.S_mo_281303
import Mathlib

-- Reduction mo-281303.R1 of Question on Han's conjecture
-- Credit: @MonMothma1ABY

/-!
The three hypotheses concern finite tables. For a bimodule V write c(V) for the
dimension of the span of av - va. In a projective presentation K ↪ P ↠ V the
defect c(P) - c(K) - c(V) measures failure of injectivity on coinvariants.
Start with dim A - c(A), then list these defects along a resolution of A.
A table through L imposes no conditions on entries above L.

We prove that vanishing in a positive degree is equivalent to zero defect in
that position. If the table ended in finitely many nonzero entries of total
mass s greater than its first entry z, tensor powers would give masses s^r
and initial values z^r. Convolution with the dual numbers makes every entry
positive and gives a constant stretch of height at least s^r, starting at an
index linear in r. We prove the dual number calculation below. The last
hypothesis bounds just the height of such a stretch.

We descend the structure constants to a countable field and build parallel
free resolutions there and over the original field. This preserves the entire
sequence and lets the hypotheses use small fields. The remaining transfers
use finite prefixes. Only after the required length has been
chosen do we specialize the input, so the finite field can vary with the length.
-/

namespace OMA.R_mo_281303_R1

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
universe u

/-- Specialize a finite diagram while preserving dimensions. A possible proof takes
a finite type subring with the matrix entries, splittings and inverses of nonzero
minors, then passes to a finite residue field. -/
def H1 : Prop :=
  let T := fun (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ) =>
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
      Module.Finite k A ∧
      (∃ t : A →ₗ[k] k, (∀ a b, t (a * b) = t (b * a)) ∧
        ∀ a, (∀ b, t (a * b) = 0) → a = 0) ∧ Module.finrank k A = D ∧
      letI := instModuleTensorProductMop k A
      let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
        letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
        Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
          ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
      ∃ S : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)),
        (S 0).X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧ h 0 + c (S 0).X₃ = D ∧
        ∀ i < L, (S i).ShortExact ∧ Projective (S i).X₂ ∧
          Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
          h (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂
  ∀ (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ), T k D L h →
      ∃ (l : Type) (_ : Field l), Finite l ∧ T l D L h

/-- Finite Künneth formula in terms of commutator ranks. The intended construction
is the total tensor product of two resolutions over their common field. -/
def H2 : Prop :=
  let T := fun (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ) =>
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
      Module.Finite k A ∧
      (∃ t : A →ₗ[k] k, (∀ a b, t (a * b) = t (b * a)) ∧
        ∀ a, (∀ b, t (a * b) = 0) → a = 0) ∧ Module.finrank k A = D ∧
      letI := instModuleTensorProductMop k A
      let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
        letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
        Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
          ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
      ∃ S : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)),
        (S 0).X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧ h 0 + c (S 0).X₃ = D ∧
        ∀ i < L, (S i).ShortExact ∧ Projective (S i).X₂ ∧
          Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
          h (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂
  ∀ (k : Type) [Field k] [Finite k] (D E L : ℕ) (f g : ℕ → ℕ),
      T k D L f → T k E L g →
      T k (D*E) L (fun i : ℕ => ∑ j ∈ Finset.range (i+1), f j * g (i-j))

/-- A uniform bound on a positive constant stretch. For each fixed exponent p
and all sufficiently large N, one test length L suffices for all dimensions at
most 2^N. Earlier values must be positive and at most twice the height. -/
def H3 : Prop :=
  let T := fun (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ) =>
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
      Module.Finite k A ∧
      (∃ t : A →ₗ[k] k, (∀ a b, t (a * b) = t (b * a)) ∧
        ∀ a, (∀ b, t (a * b) = 0) → a = 0) ∧ Module.finrank k A = D ∧
      letI := instModuleTensorProductMop k A
      let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
        letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
        Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
          ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
      ∃ S : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)),
        (S 0).X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧ h 0 + c (S 0).X₃ = D ∧
        ∀ i < L, (S i).ShortExact ∧ Projective (S i).X₂ ∧
          Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
          h (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂
  ∀ p : ℕ, 0 < p → ∃ M : ℕ, ∀ N ≥ M, ∃ L ≥ N,
      ∀ (k : Type) [Field k] [Finite k] (D : ℕ) (h : ℕ → ℕ), D ≤ 2^N →
      T k D L h → (∀ i ≤ L, 0 < h i ∧ h i ≤ 2 * h N) →
      (∀ i ≥ N, i ≤ L → h i = h N) → h N ^ p ≤ 2^N * h 0 ^ p

section
variable {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
lemma projVanish [Projective X] {n : ℕ} (hp : n > 0) :
    Subsingleton (Ext X Y n) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hp).elim
  | succ d =>
    constructor
    intro a b
    exact (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm

-- Dimension shifting is valid above degree zero. At degree zero we need the extension test.
lemma shiftZero {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) [Projective S.X₂] (n : ℕ) (hn : 0 < n) :
    Subsingleton (Ext S.X₃ Y (n+1)) ↔ Subsingleton (Ext S.X₁ Y n) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ m =>
    constructor
    · intro h
      have z (x : Ext S.X₁ Y (m+1)) : x = 0 := by
        obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hs Y x (add_comm 1 (m+1))
          (Subsingleton.elim _ _)
        rw [← hu, Ext.eq_zero_of_projective u, Ext.comp_zero]
      exact ⟨fun x y => (z x).trans (z y).symm⟩
    · intro h
      have z (x : Ext S.X₃ Y (m+1+1)) : x = 0 := by
        obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hs Y x
          (Ext.eq_zero_of_projective _) (add_comm 1 (m+1))
        rw [← hu, Subsingleton.elim u 0, Ext.comp_zero]
      exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma extend_iff {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) [Projective S.X₂] :
    Subsingleton (Ext S.X₃ Y 1) ↔ ∀ f : S.X₁ ⟶ Y, ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  constructor
  · intro h f
    obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ hs Y (Ext.mk₀ f) (add_comm 1 0)
      (Subsingleton.elim _ _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 u
    rw [Ext.mk₀_comp_mk₀] at hu
    exact ⟨g, (Ext.mk₀_bijective _ _).1 hu⟩
  · intro h
    have z (x : Ext S.X₃ Y 1) : x = 0 := by
      obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hs Y x
        (Ext.eq_zero_of_projective _) (add_comm 1 0)
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 u
      obtain ⟨g, rfl⟩ := h f
      rw [← hu, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) _ rfl,
        hs.extClass_comp, Ext.zero_comp]
    exact ⟨fun x y => (z x).trans (z y).symm⟩
end

section Duality
variable {k R M V W : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup V] [Module R V] [Module k V] [IsScalarTower k R V]
  [AddCommGroup W] [Module R W] [Module k W] [IsScalarTower k R W]

omit [Algebra k R] [IsScalarTower k R M] in
lemma sep_trace (t : M →ₗ[k] k)
    (nd : ∀ x : M, (∀ r : R, t (r • x) = 0) → x = 0)
    {a b : M} (h : ∀ r : R, t (r • a) = t (r • b)) : a = b := by
  apply sub_eq_zero.mp
  apply nd
  intro r
  rw [smul_sub, map_sub, h r, sub_self]

-- A scalar functional lifts to an R-linear map precisely when it kills the
-- span generated by operators invisible to the trace. Separate using the bidual of R.
lemma lift_trace [Module.Finite k R] (t : M →ₗ[k] k)
    (nd : ∀ x : M, (∀ r : R, t (r • x) = 0) → x = 0)
    (p : V →ₗ[k] k)
    (hp : (Submodule.span k {y : V | ∃ r : R, (∀ m : M, t (r • m) = 0) ∧ ∃ x : V, r • x = y}) ≤ LinearMap.ker p) :
    ∃ f : V →ₗ[R] M, ∀ x, t (f x) = p x := by
  let ev : M →ₗ[k] Module.Dual k R := {
    toFun := fun x => {
      toFun := fun r => t (r • x)
      map_add' := by intro a b; rw [add_smul, map_add]
      map_smul' := by intro a r; rw [smul_assoc, map_smul]; rfl }
    map_add' := by intro x y; ext r; simp [smul_add]
    map_smul' := by intro a x; ext r; simp [smul_comm r a] }
  have ex (x : V) : ∃ y : M, ∀ r : R, t (r • y) = p (r • x) := by
    let q : Module.Dual k R := {
      toFun := fun r => p (r • x)
      map_add' := by intro a b; rw [add_smul, map_add]
      map_smul' := by intro a r; rw [smul_assoc, map_smul]; rfl }
    have hq : q ∈ LinearMap.range ev := by
      by_contra bad
      obtain ⟨l, hl, hlq⟩ := LinearMap.exists_extend_of_notMem
        (0 : (LinearMap.range ev) →ₗ[k] k) bad 1
      obtain ⟨r, rfl⟩ := (Module.evalEquiv k R).surjective l
      have hr : ∀ m : M, t (r • m) = 0 := by
        intro m
        exact DFunLike.congr_fun hl ⟨ev m, m, rfl⟩
      have hzero : p (r • x) = 0 := hp (Submodule.subset_span ⟨r, hr, x, rfl⟩)
      exact zero_ne_one (hzero.symm.trans hlq)
    obtain ⟨y, hy⟩ := hq
    exact ⟨y, fun r => DFunLike.congr_fun hy r⟩
  choose f hf using ex
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    apply sep_trace t nd
    intro r
    rw [hf, smul_add, smul_add, map_add, map_add, hf, hf]
  · intro a x
    apply sep_trace t nd
    intro r
    rw [RingHom.id_apply, hf, ← mul_smul, ← mul_smul, hf]
  · intro x
    simpa using hf x 1

lemma factor_form {U : Type u} [AddCommGroup U] [Module k U] (i : V →ₗ[k] U)
    (p : V →ₗ[k] k) (h : LinearMap.ker i ≤ LinearMap.ker p) :
    ∃ q : U →ₗ[k] k, ∀ v, q (i v) = p v := by
  obtain ⟨q, hq⟩ := LinearMap.exists_extend
    (((LinearMap.ker i).liftQ p h).comp i.quotKerEquivRange.symm.toLinearMap)
  refine ⟨q, fun v => ?_⟩
  have z := DFunLike.congr_fun hq (i.quotKerEquivRange (Submodule.Quotient.mk v))
  change q _ = ((LinearMap.ker i).liftQ p h)
    (i.quotKerEquivRange.symm (i.quotKerEquivRange (Submodule.Quotient.mk v))) at z
  rw [LinearEquiv.symm_apply_apply] at z
  exact z

lemma kill_span (t : M →ₗ[k] k) (f : V →ₗ[R] M) :
    (Submodule.span k {y : V | ∃ r : R, (∀ m : M, t (r • m) = 0) ∧ ∃ x : V, r • x = y}) ≤
      LinearMap.ker (t.comp (f.restrictScalars k)) := by
  rw [Submodule.span_le]
  rintro _ ⟨r, hr, x, rfl⟩
  change t (f (r • x)) = 0
  rw [map_smul, hr]

-- Extension of module maps becomes extension of linear forms on a quotient.
lemma extension_test [Module.Finite k R] (t : M →ₗ[k] k)
    (nd : ∀ x : M, (∀ r : R, t (r • x) = 0) → x = 0)
    (i : V →ₗ[R] W) :
    (∀ f : V →ₗ[R] M, ∃ g : W →ₗ[R] M, ∀ x, g (i x) = f x) ↔
    ∀ v : V, i v ∈ (Submodule.span k {y : W | ∃ r : R, (∀ m : M, t (r • m) = 0) ∧ ∃ x : W, r • x = y}) →
      v ∈ (Submodule.span k {y : V | ∃ r : R, (∀ m : M, t (r • m) = 0) ∧ ∃ x : V, r • x = y}) := by
  let L := (Submodule.span k {y : V | ∃ r : R, (∀ m : M, t (r • m) = 0) ∧ ∃ x : V, r • x = y})
  let T := (Submodule.span k {y : W | ∃ r : R, (∀ m : M, t (r • m) = 0) ∧ ∃ x : W, r • x = y})
  constructor
  · intro hh v hv
    by_contra bad
    obtain ⟨p, hp, hpv⟩ := LinearMap.exists_extend_of_notMem (0 : L →ₗ[k] k) bad 1
    obtain ⟨f, hf⟩ := lift_trace t nd p
      (by intro x hx; exact DFunLike.congr_fun hp (⟨x, hx⟩ : L))
    obtain ⟨g, hg⟩ := hh f
    have z : t (g (i v)) = 0 := kill_span t g hv
    rw [hg, hf, hpv] at z
    exact one_ne_zero z
  · intro hh f
    let b := T.mkQ.comp (i.restrictScalars k)
    have hb : LinearMap.ker b ≤ L := by
      intro x hx
      exact hh x ((Submodule.Quotient.mk_eq_zero T).mp hx)
    obtain ⟨q, hq⟩ := factor_form b _ (hb.trans (kill_span t f))
    have hz : T ≤ LinearMap.ker (q.comp T.mkQ) := by
      intro x hx
      change q (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero T).mpr hx, map_zero]
    obtain ⟨g, hg⟩ := lift_trace t nd _ hz
    refine ⟨g, fun v => sep_trace t nd fun r => ?_⟩
    rw [← map_smul, ← map_smul, ← map_smul, hg]
    exact hq (r • v)
end Duality

section Bimodule
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {V : Type u} [AddCommGroup V] [Module (A ⊗[k] Aᵐᵒᵖ) V]
  [Module k V] [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) V]

lemma nd_envelope (t : A →ₗ[k] k)
    (nd : ∀ x, (∀ a : A, t (x * a) = 0) → x = 0) :
    letI := instModuleTensorProductMop k A
    ∀ x : A, (∀ r : A ⊗[k] Aᵐᵒᵖ, t (r • x) = 0) → x = 0 := by
  let := instModuleTensorProductMop k A
  intro x hx
  apply nd
  intro a
  have ha := hx ((1 : A) ⊗ₜ[k] MulOpposite.op a)
  rwa [TensorProduct.Algebra.smul_def, one_smul, op_smul_eq_mul] at ha

omit [IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) V] in
-- Move the right tensor factor around the trace. The invisible span is [A,V].
lemma comm_span (t : A →ₗ[k] k)
    (cyc : ∀ a b : A, t (a * b) = t (b * a))
    (nd : ∀ x, (∀ a : A, t (x * a) = 0) → x = 0) :
    letI := instModuleTensorProductMop k A
    (Submodule.span k {y : V | ∃ r : A ⊗[k] Aᵐᵒᵖ, (∀ m : A, t (r • m) = 0) ∧ ∃ x : V, r • x = y}) =
    (Submodule.span k {y : V | ∃ a : A, ∃ x : V,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}) := by
  let := instModuleTensorProductMop k A
  let C := (Submodule.span k {y : V | ∃ a : A, ∃ x : V,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y})
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, hr, x, rfl⟩
    have aux (s : A ⊗[k] Aᵐᵒᵖ) : ∃ d : A,
        (∀ m : A, t (s • m) = t (d * m)) ∧
        s • x - (d ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ C := by
      induction s using TensorProduct.induction_on with
      | zero => exact ⟨0, fun m => by rw [zero_smul (A ⊗[k] Aᵐᵒᵖ) m, zero_mul], by simp⟩
      | add a b ha hb =>
        obtain ⟨p, hp, hp'⟩ := ha
        obtain ⟨q, hq, hq'⟩ := hb
        refine ⟨p+q, fun m => by rw [add_smul, map_add, hp, hq, add_mul, map_add], ?_⟩
        rw [add_smul, TensorProduct.add_tmul, add_smul, add_sub_add_comm]
        exact C.add_mem hp' hq'
      | tmul a b =>
        refine ⟨b.unop * a, fun m => ?_, ?_⟩
        · rw [TensorProduct.Algebra.smul_def, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
            ← mul_assoc, cyc _ b.unop, mul_assoc]
        · apply C.neg_mem_iff.mp
          rw [neg_sub]
          apply Submodule.subset_span
          refine ⟨b.unop, (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x, ?_⟩
          rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one, MulOpposite.op_unop]
    obtain ⟨d, hd, hd'⟩ := aux r
    have zd := nd d fun m => (hd m).symm.trans (hr m)
    rw [zd, TensorProduct.zero_tmul, zero_smul (A ⊗[k] Aᵐᵒᵖ) x, sub_zero] at hd'
    exact hd'
  · rw [Submodule.span_le]
    rintro _ ⟨a, x, rfl⟩
    apply Submodule.subset_span
    refine ⟨(a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) - ((1 : A) ⊗ₜ[k] MulOpposite.op a), ?_, x, sub_smul _ _ _⟩
    intro m
    rw [sub_smul, map_sub, TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
      one_smul, one_smul, smul_eq_mul, op_smul_eq_mul, cyc, sub_self]

lemma tower_envelope : letI := instModuleTensorProductMop k A
                       IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A := by
  let := instModuleTensorProductMop k A
  constructor
  intro c r x
  induction r using TensorProduct.induction_on with
  | zero => rw [smul_zero, zero_smul (A ⊗[k] Aᵐᵒᵖ) x, smul_zero]
  | add a b ha hb => rw [smul_add, add_smul, add_smul, ha, hb, smul_add]
  | tmul a b =>
    rw [TensorProduct.smul_tmul', TensorProduct.Algebra.smul_def,
      TensorProduct.Algebra.smul_def, smul_assoc]

lemma ext_comm [Module.Finite k A] (t : A →ₗ[k] k)
    (cyc : ∀ a b : A, t (a * b) = t (b * a))
    (nd : ∀ x, (∀ a : A, t (x * a) = 0) → x = 0)
    {S : ShortComplex (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))}
    (hs : S.ShortExact) [Projective S.X₂] :
    letI := instModuleTensorProductMop k A
    let C := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
    Subsingleton (Ext S.X₃ (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) 1) ↔
    ∀ v : S.X₁, S.f v ∈ C S.X₂ → v ∈ C S.X₁ := by
  intro C
  let := instModuleTensorProductMop k A
  let := Module.compHom S.X₁ (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  let := Module.compHom S.X₂ (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) S.X₁
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) S.X₂
  have := tower_envelope (k := k) (A := A)
  have h := extension_test t (nd_envelope t nd) S.f.hom
  rw [comm_span t cyc nd, comm_span t cyc nd] at h
  rw [extend_iff hs]
  refine Iff.trans ?_ h
  constructor
  · intro he f
    obtain ⟨g, hg⟩ := he (ModuleCat.ofHom f)
    exact ⟨g.hom, fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) x⟩
  · intro he f
    obtain ⟨g, hg⟩ := he f.hom
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext hg)⟩
end Bimodule

section Dimensions
variable {k V W U : Type u} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  [Module.Finite k W]

lemma span_count (f : V →ₗ[k] W) (g : W →ₗ[k] U)
    (fi : Function.Injective f) (fg : LinearMap.range f = LinearMap.ker g)
    (D : Submodule k W) :
    Module.finrank k D = Module.finrank k (D.comap f) + Module.finrank k (D.map g) := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict D)
  rw [LinearMap.range_domRestrict] at h
  have h' : (LinearMap.ker (g.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker g := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_comm]
  have h'' : (D.comap f).map f = D ⊓ LinearMap.ker g := by
    rw [Submodule.map_comap_eq, fg, inf_comm]
  have hdim : Module.finrank k (LinearMap.ker (g.domRestrict D)) =
      Module.finrank k (D.comap f) := by
    have a := ((LinearMap.ker (g.domRestrict D)).equivMapOfInjective D.subtype D.injective_subtype).finrank_eq
    have b := ((D.comap f).equivMapOfInjective f fi).finrank_eq
    rw [h'] at a
    rw [h''] at b
    exact a.trans b.symm
  omega

end Dimensions

section Count
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
    {V W : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
lemma comm_image (f : V ⟶ W) :
    let C := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
    letI := Module.compHom V (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
    letI := Module.compHom W (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
    letI := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) V
    letI := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) W
    let F := f.hom.restrictScalars k
    (C V).map F ≤ C W ∧ (Function.Surjective f → (C V).map F = C W) := by
  intro C F
  let := Module.compHom V (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  let := Module.compHom W (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) V
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) W
  have le : (C V).map F ≤ C W := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, x, rfl⟩
    apply Submodule.subset_span
    refine ⟨a, f x, ?_⟩
    change _ = f.hom (_ - _)
    rw [map_sub, map_smul, map_smul]

  refine ⟨le, fun hs => le_antisymm le ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨a, y, rfl⟩
  obtain ⟨x, rfl⟩ := hs y
  refine ⟨_, Submodule.subset_span ⟨a, x, rfl⟩, ?_⟩
  change f.hom (_ - _) = _
  rw [map_sub, map_smul, map_smul]

end Count

-- Rank-nullity turns the injection criterion into an equality of three ranks.
lemma sum_comm {k A : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    (t : A →ₗ[k] k) (cyc : ∀ a b : A, t (a * b) = t (b * a))
    (nd : ∀ x, (∀ a : A, t (x * a) = 0) → x = 0)
    {S : ShortComplex (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))}
    (hs : S.ShortExact) [Projective S.X₂] (hP : Module.Finite (A ⊗[k] Aᵐᵒᵖ) S.X₂) :
    letI := instModuleTensorProductMop k A
    let c := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
    c S.X₁ + c S.X₃ ≤ c S.X₂ ∧
    (Subsingleton (Ext S.X₃ (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) 1) ↔
      c S.X₁ + c S.X₃ = c S.X₂) := by
  intro c
  let := instModuleTensorProductMop k A
  let C := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
  let := Module.compHom S.X₁ (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) S.X₁
  let := Module.compHom S.X₂ (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) S.X₂
  let := Module.compHom S.X₃ (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) S.X₃
  have : Module.Finite k S.X₂ := Module.Finite.trans (A ⊗[k] Aᵐᵒᵖ) S.X₂
  let f := S.f.hom.restrictScalars k
  let g := S.g.hom.restrictScalars k
  have fi : Function.Injective f := (ModuleCat.mono_iff_injective S.f).mp hs.mono_f
  have : Module.Finite k S.X₁ := Module.Finite.of_injective f fi
  have fg : LinearMap.range f = LinearMap.ker g := by
    ext y
    change y ∈ S.f.hom.range ↔ y ∈ S.g.hom.ker
    rw [(S.moduleCat_exact_iff_range_eq_ker).mp hs.exact]
  have h := span_count f g fi fg (C S.X₂)
  have eg : (C S.X₂).map g = C S.X₃ := (comm_image S.g).2
    ((ModuleCat.epi_iff_surjective S.g).mp hs.epi_g)
  rw [eg] at h
  have he : C S.X₁ ≤ (C S.X₂).comap f := Submodule.map_le_iff_le_comap.mp (comm_image S.f).1
  have hle := Submodule.finrank_mono he
  change c S.X₁ ≤ _ at hle
  change c S.X₂ = _ + c S.X₃ at h
  refine ⟨by omega, ?_⟩
  refine Iff.trans (ext_comm t cyc nd hs) ?_
  constructor
  · intro good
    have hge : (C S.X₂).comap f ≤ C S.X₁ := fun x hx => good x hx
    rw [le_antisymm hge he] at h
    exact h.symm
  · intro hc x hx
    have eq : C S.X₁ = (C S.X₂).comap f := Submodule.eq_of_le_of_finrank_eq he (by
      change c S.X₁ = _
      omega)
    change x ∈ C S.X₁
    rw [eq]
    exact hx

lemma along_res {R : Type u} [Ring R] (S : ℕ → ShortComplex (ModuleCat.{u} R))
    (h : ∀ i, (S i).ShortExact ∧ Projective (S i).X₂ ∧ Module.Finite R (S i).X₂ ∧
      (S i).X₁ = (S (i+1)).X₃) (M : ModuleCat.{u} R) (i n : ℕ) (hn : n > 0) :
    Subsingleton (Ext (S 0).X₃ M (i+n)) ↔ Subsingleton (Ext (S i).X₃ M n) := by
  induction i generalizing n with
  | zero => rw [zero_add]
  | succ i ih =>
    have := (h i).2.1
    rw [show i+1+n = i+(n+1) by omega, ih _ (by omega), shiftZero (h i).1 n hn, (h i).2.2.2]

lemma trace_pos {k A : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    [Nontrivial A]
    (t : A →ₗ[k] k) (cyc : ∀ a b : A, t (a * b) = t (b * a))
    (nd : ∀ x, (∀ a : A, t (x * a) = 0) → x = 0) :
    letI := instModuleTensorProductMop k A
    let c := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
    ∀ M : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ), (M ≃ₗ[A ⊗[k] Aᵐᵒᵖ] A) → c M < Module.finrank k A := by
  intro c M g
  let := instModuleTensorProductMop k A
  have := tower_envelope (k := k) (A := A)
  let := Module.compHom M (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) M
  let C := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
  let e := g.restrictScalars k
  have : Module.Finite k M := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have sub : C M ≤ LinearMap.ker (t.comp e.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, x, rfl⟩
    change t (g (_ - _)) = 0
    rw [map_sub, map_smul, map_smul, map_sub, TensorProduct.Algebra.smul_def,
      TensorProduct.Algebra.smul_def, one_smul, one_smul, smul_eq_mul, op_smul_eq_mul, cyc, sub_self]
  have hne : C M ≠ ⊤ := by
    intro h
    apply one_ne_zero (nd 1 ?_)
    intro a
    rw [one_mul]
    obtain ⟨x, rfl⟩ := e.surjective a
    exact sub (show x ∈ C M by rw [h]; trivial)
  exact (Submodule.finrank_lt hne).trans_eq e.finrank_eq

-- The field generated by a countable set embeds in the original field.
lemma small_field (k : Type u) [Field k] (s : Set k) (hs : s.Countable) :
    ∃ (l : Type) (_ : Field l) (i : l →+* k), s ⊆ Set.range i := by
  let nxt (t : Set k) := t ∪ (- ·) '' t ∪ (·⁻¹) '' t ∪ Set.image2 (· + ·) t t ∪
    Set.image2 (· * ·) t t
  let F : ℕ → Set k := Nat.rec (motive := fun _ => Set k) (insert 1 s) fun _ t => nxt t
  have step (n : ℕ) : F (n+1) = nxt (F n) := rfl
  have mon : Monotone F := monotone_nat_of_le_succ (by
    intro n x hx
    rw [step]
    exact Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have count : (⋃ n, F n).Countable := by
    apply Set.countable_iUnion
    intro n
    induction n with
    | zero => exact hs.insert 1
    | succ n ih =>
      rw [step]
      exact (((ih.union (ih.image _)).union (ih.image _)).union
        (ih.image2 ih _)).union (ih.image2 ih _)
  let K := Subfield.closure s
  have sub : (K : Set k) ⊆ ⋃ n, F n := by
    intro x hx
    rw [Set.mem_iUnion]
    induction hx using Subfield.closure_induction with
    | mem x h => exact ⟨0, Or.inr h⟩
    | one => exact ⟨0, Or.inl rfl⟩
    | neg x _ h =>
      obtain ⟨n,hn⟩ := h
      exact ⟨n+1, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩)))⟩
    | inv x _ h =>
      obtain ⟨n,hn⟩ := h
      exact ⟨n+1, Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩))⟩
    | add x y _ _ h g =>
      obtain ⟨n,hn⟩ := h
      obtain ⟨m,hm⟩ := g
      exact ⟨max n m + 1, Or.inl (Or.inr ⟨x, mon (le_max_left _ _) hn,
        y, mon (le_max_right _ _) hm, rfl⟩)⟩
    | mul x y _ _ h g =>
      obtain ⟨n,hn⟩ := h
      obtain ⟨m,hm⟩ := g
      exact ⟨max n m + 1, Or.inr ⟨x, mon (le_max_left _ _) hn,
        y, mon (le_max_right _ _) hm, rfl⟩⟩
  have : Countable K := Set.countable_coe_iff.mpr (count.mono sub)
  have : Small.{0} K := Countable.toSmall K
  let e := Shrink.ringEquiv.{0} K
  refine ⟨Shrink.{0} K, inferInstance, K.subtype.comp e.toRingHom, fun x hx => ?_⟩
  let a : K := ⟨x,Subfield.subset_closure hx⟩
  exact ⟨e.symm a, congrArg K.subtype (e.apply_symm_apply a)⟩

-- Include the coordinates of 1, the multiplication table, and the values of the trace.
-- The chosen basis remains independent over the smaller field.
lemma descent_data {k A : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    (t : A →ₗ[k] k) (cyc : ∀ a b : A, t (a*b) = t (b*a))
    (nd : ∀ x, (∀ y, t (x*y) = 0) → x = 0) :
    ∃ (l : Type) (_ : Field l) (_ : Algebra l k) (_ : Algebra l A) (_ : IsScalarTower l k A)
      (B : Type) (_ : Ring B) (_ : Algebra l B) (_ : Module.Finite l B) (g : B →ₐ[l] A),
      Module.finrank l B = Module.finrank k A ∧
      Submodule.span k (Set.range g) = ⊤ ∧
      ∃ p : B →ₗ[l] l, (∀ a b, p (a*b) = p (b*a)) ∧ ∀ a, (∀ b, p (a*b) = 0) → a = 0 := by
  classical
  let d := Module.finrank k A
  let b := Module.finBasis k A
  let s := Set.range (fun i => b.repr 1 i) ∪
    Set.range (fun p : Fin d × Fin d × Fin d => b.repr (b p.1 * b p.2.1) p.2.2) ∪
    Set.range (fun i => t (b i))
  obtain ⟨l, fl, i, hi⟩ := small_field k s
    (((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _))
  let := i.toAlgebra
  let := Algebra.compHom A i
  have : IsScalarTower l k A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let V := Submodule.span l (Set.range b)
  have inV (a : A) (ha : ∀ j, b.repr a j ∈ s) : a ∈ V := by
    rw [← b.sum_repr a]
    apply V.sum_mem
    intro j _
    obtain ⟨x, hx⟩ := hi (ha j)
    rw [← hx]
    change (algebraMap l k x) • b j ∈ V
    rw [IsScalarTower.algebraMap_smul k]
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hmul : V * V ≤ V := by
    unfold V
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a,rfl⟩, _, ⟨c,rfl⟩, rfl⟩
    exact inV _ fun j => Or.inl (Or.inr ⟨(a,c,j), rfl⟩)
  let C := V.toSubalgebra (inV _ fun j => Or.inl (Or.inl ⟨j, rfl⟩))
    (fun x y hx hy => Submodule.mul_le.mp hmul x hx y hy)
  have : Module.Finite l C := Module.Finite.span_of_finite l (Set.finite_range b)
  have : Small.{0} C := Module.Finite.small l C
  let B := Shrink.{0} C
  let e := Shrink.algEquiv.{0} l C
  let g := C.val.comp e.toAlgHom
  have fin : Module.Finite l B := Module.Finite.of_surjective
    e.symm.toLinearMap e.symm.surjective
  have hb (j : Fin d) : b j ∈ Set.range g := by
    let x : C := ⟨b j, Submodule.subset_span (Set.mem_range_self j)⟩
    exact ⟨e.symm x, congrArg C.val (e.apply_symm_apply x)⟩
  have span : Submodule.span k (Set.range g) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    exact Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact hb j)
  have hit (a : A) (ha : a ∈ V) : t a ∈ Set.range i := by
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hi (Or.inr ⟨j,rfl⟩)
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨c,hc⟩ := hy
      exact ⟨a+c, by rw [map_add, map_add, ha, hc]⟩
    | smul a x _ hx =>
      obtain ⟨c,hc⟩ := hx
      exact ⟨a*c, by rw [map_mul, hc, ← IsScalarTower.algebraMap_smul k a x, map_smul]; rfl⟩
  choose p hp using fun x : B => hit (g x) (e x).property
  let q : B →ₗ[l] l := {
    toFun := p
    map_add' := by intros; apply i.injective; rw [hp, map_add, map_add, map_add, hp, hp]
    map_smul' := by
      intro a x
      apply i.injective
      rw [hp, map_smul, ← IsScalarTower.algebraMap_smul k a (g x), map_smul,
        RingHom.id_apply, smul_eq_mul, smul_eq_mul, map_mul, hp]
      rfl }
  refine ⟨l, fl, inferInstance, inferInstance, inferInstance, B, inferInstance, inferInstance, fin,
    g, ?_, span, q, ?_, ?_⟩
  · refine e.toLinearEquiv.finrank_eq.trans ?_
    change Module.finrank l V = _
    rw [finrank_span_eq_card (b.linearIndependent.restrict_scalars' l), Fintype.card_fin]
  · intro a c
    apply i.injective
    exact (hp _).trans ((by rw [map_mul g, map_mul g, cyc] : t (g (a*c)) = t (g (c*a))).trans (hp _).symm)
  · intro x hx
    apply e.injective
    apply Subtype.ext
    change g x = g 0
    rw [map_zero]
    apply nd
    intro y
    have hy : y ∈ Submodule.span k (Set.range g) := by rw [span]; trivial
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨a,rfl⟩ := ha
      rw [← map_mul, ← hp, show p (x*a) = 0 from hx a, map_zero]
    | zero => rw [mul_zero, map_zero]
    | add a c _ _ ha hc => rw [mul_add, map_add, ha, hc, zero_add]
    | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]

section Fields
variable {l : Type} {k : Type u} [Field l] [Field k] [Algebra l k]
  {V : Type} [AddCommGroup V] [Module l V] [Module.Finite l V]
  {W : Type u} [AddCommGroup W] [Module k W] [Module.Finite k W]

-- Bounds on a subspace and a complement force equality after taking spans.
lemma field_span (f : V → W) (fa : ∀ x y, f (x+y) = f x + f y)
    (fs : ∀ (c : l) x, f (c • x) = algebraMap l k c • f x)
    (d : Module.finrank l V = Module.finrank k W)
    (sp : Submodule.span k (Set.range f) = ⊤)
    (P : Submodule l V) :
    Module.finrank k (Submodule.span k (f '' (P : Set V))) = Module.finrank l P := by
  let F := fun Q : Submodule l V => Submodule.span k (f '' (Q : Set V))
  have up (Q : Submodule l V) : Module.finrank k (F Q) ≤ Module.finrank l Q := by
    let b := Module.finBasis l Q
    let u := fun i => f (b i)
    have le : F Q ≤ Submodule.span k (Set.range u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      let s := Submodule.span k (Set.range u)
      have h : ∀ q : Q, f q ∈ s := by
        intro q
        have hq : q ∈ Submodule.span l (Set.range b) := by rw [b.span_eq]; trivial
        induction hq using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨i,rfl⟩ := hv
          exact Submodule.subset_span (Set.mem_range_self i (f := u))
        | zero =>
          have ez : f 0 = 0 := by simpa using fs 0 0
          change f 0 ∈ s
          rw [ez]
          exact s.zero_mem
        | add a b _ _ ha hb =>
          change f ((a:V) + (b:V)) ∈ s
          rw [fa]
          exact s.add_mem ha hb
        | smul r a _ ha =>
          change f (r • (a:V)) ∈ s
          rw [fs]
          exact s.smul_mem _ ha
      exact h ⟨x,hx⟩
    exact (Submodule.finrank_mono le).trans
      ((finrank_range_le_card (R := k) u).trans_eq (Fintype.card_fin _))
  obtain ⟨Q,hq⟩ := Submodule.exists_isCompl P
  have top : F P ⊔ F Q = ⊤ := by
    apply top_unique
    rw [← sp]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ P ⊔ Q := by rw [hq.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨f a,Submodule.subset_span ⟨a,ha,rfl⟩,
      f b,Submodule.subset_span ⟨b,hb,rfl⟩,(fa a b).symm⟩
  have a := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have b := Submodule.finrank_sup_add_finrank_inf_eq (F P) (F Q)
  rw [hq.sup_eq_top, hq.inf_eq_bot, finrank_top, finrank_bot] at a
  rw [top, finrank_top] at b
  change Module.finrank k (F P) = _
  have h := up P
  have g := up Q
  omega
end Fields

section Transfer
variable {l : Type} {k : Type u} [Field l] [Field k] [Algebra l k]
    {A : Type u} [Ring A] [Algebra k A] [Algebra l A] [IsScalarTower l k A]
    {B : Type} [Ring B] [Algebra l B]

-- The two inclusions induce a map of enveloping algebras across the field extension.
lemma envelope_change (g : B →ₐ[l] A) (hg : Submodule.span k (Set.range g) = ⊤) :
    ∃ i : (B ⊗[l] Bᵐᵒᵖ) →+* (A ⊗[k] Aᵐᵒᵖ),
      (∀ x y : B, i (x ⊗ₜ[l] MulOpposite.op y) = g x ⊗ₜ[k] MulOpposite.op (g y)) ∧
      (∀ a : l, i (algebraMap l (B ⊗[l] Bᵐᵒᵖ) a) =
        algebraMap k (A ⊗[k] Aᵐᵒᵖ) (algebraMap l k a)) ∧
      Submodule.span k (Set.range i) = ⊤ := by
  let a : A →ₐ[k] A ⊗[k] Aᵐᵒᵖ := Algebra.TensorProduct.includeLeft
  let b : Aᵐᵒᵖ →ₐ[k] A ⊗[k] Aᵐᵒᵖ := Algebra.TensorProduct.includeRight
  let F := (a.restrictScalars l).comp g
  let G := (b.restrictScalars l).comp (AlgHom.op g)
  have cm (x : B) (y : Bᵐᵒᵖ) : Commute (F x) (G y) := by
    change ((g x) ⊗ₜ[k] (1:Aᵐᵒᵖ)) * ((1:A) ⊗ₜ[k] _ ) =
      ((1:A) ⊗ₜ[k] _) * ((g x) ⊗ₜ[k] (1:Aᵐᵒᵖ))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, one_mul, mul_one]
  let I := Algebra.TensorProduct.lift F G cm
  let i := I.toRingHom
  have pure (x y : B) : i (x ⊗ₜ[l] MulOpposite.op y) = g x ⊗ₜ[k] MulOpposite.op (g y) := by
    change I _ = _
    unfold I
    rw [Algebra.TensorProduct.lift_tmul]
    change ((g x) ⊗ₜ[k] (1:Aᵐᵒᵖ)) * ((1:A) ⊗ₜ[k] MulOpposite.op (g y)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨i, pure, fun x => (I.commutes x).trans (IsScalarTower.algebraMap_apply l k _ x), ?_⟩
  let P := Submodule.span k (Set.range i)
  have all (x y : A) : x ⊗ₜ[k] MulOpposite.op y ∈ P := by
    have hx : x ∈ Submodule.span k (Set.range g) := by rw [hg]; trivial
    have hy : y ∈ Submodule.span k (Set.range g) := by rw [hg]; trivial
    induction hx using Submodule.span_induction with
    | zero => rw [TensorProduct.zero_tmul]; exact P.zero_mem
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact P.add_mem ha hb
    | smul c a _ ha => rw [← TensorProduct.smul_tmul']; exact P.smul_mem _ ha
    | mem a ha =>
      obtain ⟨z,rfl⟩ := ha
      induction hy using Submodule.span_induction with
      | zero => rw [MulOpposite.op_zero,TensorProduct.tmul_zero]; exact P.zero_mem
      | add a b _ _ ha hb =>
        rw [MulOpposite.op_add, TensorProduct.tmul_add]
        exact P.add_mem ha hb
      | smul c a _ ha =>
        change g z ⊗ₜ[k] (c • MulOpposite.op a) ∈ P
        rw [TensorProduct.tmul_smul]
        exact P.smul_mem _ ha
      | mem a ha =>
        obtain ⟨w,rfl⟩ := ha
        exact Submodule.subset_span ⟨_, pure z w⟩
  apply top_unique
  intro r hr
  clear hr
  induction r using TensorProduct.induction_on with
  | zero => exact P.zero_mem
  | add x y hx hy => exact P.add_mem hx hy
  | tmul x y => exact all x y.unop

omit [Algebra l k] [IsScalarTower l k A] in
lemma regular_change (g : B →ₐ[l] A) (hg : Submodule.span k (Set.range g) = ⊤)
    (hd : Module.finrank l B = Module.finrank k A)
    (i : (B ⊗[l] Bᵐᵒᵖ) →+* (A ⊗[k] Aᵐᵒᵖ))
    (pure : ∀ x y : B, i (x ⊗ₜ[l] MulOpposite.op y) = g x ⊗ₜ[k] MulOpposite.op (g y)) :
    letI := instModuleTensorProductMop l B
    letI := instModuleTensorProductMop k A
    ∃ f : B →ₛₗ[i] A, Submodule.span k (Set.range f) = ⊤ ∧
      Module.finrank l B = Module.finrank k A := by
  let := instModuleTensorProductMop l B
  let := instModuleTensorProductMop k A
  refine ⟨{ toFun := g, map_add' := map_add g, map_smul' := ?_ }, hg, hd⟩
  intro r x
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_smul (B ⊗[l] Bᵐᵒᵖ) x, map_zero, zero_smul (A ⊗[k] Aᵐᵒᵖ) (g x)]
  | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
  | tmul a b =>
    obtain ⟨b,rfl⟩ := MulOpposite.op_surjective b
    rw [pure, TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
      smul_eq_mul, op_smul_eq_mul, smul_eq_mul, op_smul_eq_mul, map_mul g, map_mul g]
end Transfer

-- Taking the span after scalar extension commutes with taking commutators.
lemma change_comm {l : Type} {k : Type u} [Field l] [Field k] [Algebra l k]
    {A : Type u} [Ring A] [Algebra k A] [Algebra l A] [IsScalarTower l k A]
    {B : Type} [Ring B] [Algebra l B]
    [Module.Finite l B] [Module.Finite k A]
    (g : B →ₐ[l] A) (hg : Submodule.span k (Set.range g) = ⊤)
    (i : (B ⊗[l] Bᵐᵒᵖ) →+* (A ⊗[k] Aᵐᵒᵖ))
    (pure : ∀ x y : B, i (x ⊗ₜ[l] MulOpposite.op y) = g x ⊗ₜ[k] MulOpposite.op (g y))
    (scale : ∀ a : l, i (algebraMap l (B ⊗[l] Bᵐᵒᵖ) a) =
        algebraMap k (A ⊗[k] Aᵐᵒᵖ) (algebraMap l k a))
    (V : ModuleCat.{0} (B ⊗[l] Bᵐᵒᵖ)) (W : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))
    [Module.Finite (B ⊗[l] Bᵐᵒᵖ) V] [Module.Finite (A ⊗[k] Aᵐᵒᵖ) W] (f : V →ₛₗ[i] W) :
    letI := Module.compHom V (algebraMap l (B ⊗[l] Bᵐᵒᵖ))
    letI := Module.compHom W (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
    let c := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
    let d := (fun (U : ModuleCat.{0} (B ⊗[l] Bᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap l (B ⊗[l] Bᵐᵒᵖ))
      Module.finrank l (Submodule.span l {y : U | ∃ a : B, ∃ x : U,
        ((a ⊗ₜ[l] (1 : Bᵐᵒᵖ)) • x - ((1 : B) ⊗ₜ[l] MulOpposite.op a) • x) = y}))
    Module.finrank l V = Module.finrank k W → Submodule.span k (Set.range f) = ⊤ →
    d V = c W := by
  intro c d hd hs
  let := Module.compHom V (algebraMap l (B ⊗[l] Bᵐᵒᵖ))
  let := Module.compHom W (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
  have := IsScalarTower.restrictScalars l (B ⊗[l] Bᵐᵒᵖ) V
  have := IsScalarTower.restrictScalars k (A ⊗[k] Aᵐᵒᵖ) W
  have : Module.Finite l V := Module.Finite.trans (B ⊗[l] Bᵐᵒᵖ) V
  have : Module.Finite k W := Module.Finite.trans (A ⊗[k] Aᵐᵒᵖ) W
  let D := (Submodule.span l {y : V | ∃ a : B, ∃ x : V,
        ((a ⊗ₜ[l] (1 : Bᵐᵒᵖ)) • x - ((1 : B) ⊗ₜ[l] MulOpposite.op a) • x) = y})
  let C := (Submodule.span k {y : W | ∃ a : A, ∃ x : W,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y})
  have fs (a : l) (x : V) : f (a • x) = algebraMap l k a • f x := by
    change f (algebraMap l (B ⊗[l] Bᵐᵒᵖ) a • x) = _
    rw [map_smulₛₗ, scale, IsScalarTower.algebraMap_smul]
  let P := Submodule.span k (f '' (D : Set V))
  have fc (a : B) (x : V) :
      f ((a ⊗ₜ[l] (1:Bᵐᵒᵖ)) • x - ((1:B) ⊗ₜ[l] MulOpposite.op a) • x) =
      (g a ⊗ₜ[k] (1:Aᵐᵒᵖ)) • f x - ((1:A) ⊗ₜ[k] MulOpposite.op (g a)) • f x := by
    rw [map_sub, map_smulₛₗ, map_smulₛₗ, pure, ← MulOpposite.op_one, pure, map_one]
    rfl
  have eq : P = C := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,w,rfl⟩ := hx
        exact Submodule.subset_span ⟨g a, f w, (fc _ _).symm⟩
      | zero => rw [map_zero]; exact C.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact C.add_mem ha hb
      | smul a x _ hx => rw [fs]; exact C.smul_mem _ hx
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,w,rfl⟩
      have ha : a ∈ Submodule.span k (Set.range g) := by rw [hg]; trivial
      induction ha using Submodule.span_induction with
      | zero => simp [P]
      | add a b _ _ ha hb =>
        rw [TensorProduct.add_tmul, MulOpposite.op_add, TensorProduct.tmul_add, add_smul,
          add_smul, add_sub_add_comm]
        exact P.add_mem ha hb
      | smul t a _ ha =>
        rw [← TensorProduct.smul_tmul', MulOpposite.op_smul, TensorProduct.tmul_smul,
          smul_assoc,smul_assoc,← smul_sub]
        exact P.smul_mem _ ha
      | mem a ha =>
        obtain ⟨x,rfl⟩ := ha
        have hw : w ∈ Submodule.span k (Set.range f) := by rw [hs]; trivial
        induction hw using Submodule.span_induction with
        | zero => simp [P]
        | add a b _ _ ha hb => rw [smul_add,smul_add,add_sub_add_comm]; exact P.add_mem ha hb
        | smul t a _ ha => rw [smul_comm _ t, smul_comm _ t, ← smul_sub]; exact P.smul_mem _ ha
        | mem a ha =>
          obtain ⟨y,rfl⟩ := ha
          exact Submodule.subset_span ⟨_,Submodule.subset_span ⟨x,y,rfl⟩,fc _ _⟩
  change Module.finrank l D = Module.finrank k C
  rw [← eq]
  exact (field_span f (map_add f) fs hd hs D).symm

section Parallel
variable {l : Type} {k : Type u} [Field l] [Field k] [Algebra l k]
  {R : Type} {S : Type u} [Ring R] [Ring S] [Algebra l R] [Algebra k S]
  [Module.Finite l R] [Module.Finite k S]
  {V P : ModuleCat.{0} R} {W Q : ModuleCat.{u} S}

-- Compare the kernels by rank-nullity, then prove the spanning condition for them.
lemma next_kernel (i : R →+* S)
    (scale : ∀ a : l, i (algebraMap l R a) = algebraMap k S (algebraMap l k a))
    (p : P ⟶ V) (q : Q ⟶ W)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (f : V →ₛₗ[i] W) (g : P →ₛₗ[i] Q) (comm : ∀ a : P, f (p a) = q (g a))
    [Module.Finite R V] [Module.Finite S W] [Module.Finite R P] [Module.Finite S Q] :
    letI := Module.compHom V (algebraMap l R)
    letI := Module.compHom W (algebraMap k S)
    letI := Module.compHom P (algebraMap l R)
    letI := Module.compHom Q (algebraMap k S)
    let Good := (fun (X : ModuleCat.{0} R) (Y : ModuleCat.{u} S) =>
      letI := Module.compHom X (algebraMap l R)
      letI := Module.compHom Y (algebraMap k S)
      Module.Finite R X ∧ Module.Finite S Y ∧
      Module.finrank l X = Module.finrank k Y ∧
      ∃ f : X →ₛₗ[i] Y, Submodule.span k (Set.range f) = ⊤)
    Module.finrank l V = Module.finrank k W → Module.finrank l P = Module.finrank k Q →
    Submodule.span k (Set.range g) = ⊤ →
    Good (ModuleCat.of R (LinearMap.ker p.hom)) (ModuleCat.of S (LinearMap.ker q.hom)) := by
  intro Good dv dp sg
  let := Module.compHom P (algebraMap l R)
  have := IsScalarTower.restrictScalars l R P
  let := Module.compHom V (algebraMap l R)
  have := IsScalarTower.restrictScalars l R V
  let := Module.compHom Q (algebraMap k S)
  have := IsScalarTower.restrictScalars k S Q
  let := Module.compHom W (algebraMap k S)
  have := IsScalarTower.restrictScalars k S W
  have : Module.Finite l P := Module.Finite.trans R P
  have : Module.Finite k Q := Module.Finite.trans S Q
  let a := p.hom.restrictScalars l
  let b := q.hom.restrictScalars k
  have da := LinearMap.finrank_range_add_finrank_ker a
  have db := LinearMap.finrank_range_add_finrank_ker b
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective a from hp),finrank_top] at da
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective b from hq),finrank_top] at db
  have dk : Module.finrank l a.ker = Module.finrank k b.ker := by omega
  have hf (c : l) (x : P) : g (c • x) = algebraMap l k c • g x := by
    change g (algebraMap l R c • x) = _
    rw [map_smulₛₗ,scale,IsScalarTower.algebraMap_smul]
  have sub (x : P) (hx : x ∈ a.ker) : g x ∈ b.ker := by
    change q (g x) = 0
    rw [← comm, show p x = 0 from hx, map_zero]
  have eq : Submodule.span k (g '' (a.ker : Set P)) = b.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact sub x hx
    · exact (field_span g (map_add g) hf dp sg a.ker).trans dk
  let z : p.hom.ker →ₛₗ[i] q.hom.ker := {
    toFun := fun x => ⟨g x, sub _ x.property⟩
    map_add' := fun x y => Subtype.ext (map_add g _ _)
    map_smul' := fun r x => Subtype.ext (map_smulₛₗ g r (x : P)) }
  have : IsNoetherianRing R := isNoetherianRing_iff.mpr (isNoetherian_of_tower l inferInstance)
  have : IsNoetherianRing S := isNoetherianRing_iff.mpr (isNoetherian_of_tower k inferInstance)
  refine ⟨show Module.Finite R p.hom.ker by infer_instance,
    show Module.Finite S q.hom.ker by infer_instance, ?_, z, ?_⟩
  · exact dk
  · change Submodule.span k (Set.range (show a.ker → b.ker from z)) = ⊤
    apply Submodule.map_injective_of_injective b.ker.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert eq using 2
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨z ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩

lemma scalar_view {l : Type*} {R : Type*} {P : Type*} [Field l] [Ring R] [Algebra l R]
    [AddCommGroup P] [Module R P] [Module l P] [IsScalarTower l R P] :
    Module.compHom P (algebraMap l R) = (inferInstance : Module l P) :=
  Module.ext' _ _ fun a x => IsScalarTower.algebraMap_smul R a x

omit [Algebra l k] [Module.Finite l R] [Module.Finite k S] in
lemma start_view (i : R →+* S) {X : Type} {Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module S Y]
    [Module l X] [Module k Y] [IsScalarTower l R X] [IsScalarTower k S Y]
    (mx : Module.Finite R X) (my : Module.Finite S Y) (f : X →ₛₗ[i] Y)
    (d : Module.finrank l X = Module.finrank k Y)
    (s : Submodule.span k (Set.range f) = ⊤) :
    let Good := (fun (X : ModuleCat.{0} R) (Y : ModuleCat.{u} S) =>
      letI := Module.compHom X (algebraMap l R)
      letI := Module.compHom Y (algebraMap k S)
      Module.Finite R X ∧ Module.Finite S Y ∧
      Module.finrank l X = Module.finrank k Y ∧
      ∃ f : X →ₛₗ[i] Y, Submodule.span k (Set.range f) = ⊤)
    Good (ModuleCat.of R X) (ModuleCat.of S Y) := by
  intro Good
  have a := scalar_view (P := X) (R := R) (l := l)
  have b := scalar_view (P := Y) (R := S) (l := k)
  refine ⟨mx,my,?_,f,?_⟩
  · change @Module.finrank l X _ _ (Module.compHom X (algebraMap l R)) = @Module.finrank k Y _ _ (Module.compHom Y (algebraMap k S))
    rw [a,b]
    exact d
  · change @Submodule.span k Y _ _ (Module.compHom Y (algebraMap k S)) (Set.range f) = ⊤
    rw [b]
    exact s

-- Use the same list of generators for both free presentations.
lemma parallel_step (i : R →+* S)
    (scale : ∀ a : l, i (algebraMap l R a) = algebraMap k S (algebraMap l k a))
    (d : Module.finrank l R = Module.finrank k S)
    (sp : Submodule.span k (Set.range i) = ⊤) (V : ModuleCat.{0} R) (W : ModuleCat.{u} S) :
    let Good := (fun (X : ModuleCat.{0} R) (Y : ModuleCat.{u} S) =>
      letI := Module.compHom X (algebraMap l R)
      letI := Module.compHom Y (algebraMap k S)
      Module.Finite R X ∧ Module.Finite S Y ∧
      Module.finrank l X = Module.finrank k Y ∧
      ∃ f : X →ₛₗ[i] Y, Submodule.span k (Set.range f) = ⊤)
    Good V W →
    ∃ (U : ShortComplex (ModuleCat.{0} R)) (Z : ShortComplex (ModuleCat.{u} S)),
      U.X₃ = V ∧ Z.X₃ = W ∧ U.ShortExact ∧ Z.ShortExact ∧
      Projective U.X₂ ∧ Projective Z.X₂ ∧ Good U.X₂ Z.X₂ ∧ Good U.X₁ Z.X₁ := by
  intro Good h
  obtain ⟨mv,mw,dv,f,hf⟩ := h
  let := Module.compHom V (algebraMap l R)
  have := IsScalarTower.restrictScalars l R V
  let := Module.compHom W (algebraMap k S)
  have := IsScalarTower.restrictScalars k S W
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R V
  let e := Pi.basisFun R (Fin n)
  let q : (Fin n → S) →ₗ[S] W := {
    toFun := fun v => ∑ j, v j • f (p (e j))
    map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [Finset.smul_sum,mul_smul] }
  let F : (Fin n → R) →ₛₗ[i] (Fin n → S) := {
    toFun := fun x j => i (x j)
    map_add' := fun x y => funext fun j => map_add i _ _
    map_smul' := fun a x => funext fun j => map_mul i _ _ }
  have comm (x : Fin n → R) : f (p x) = q (F x) := by
    have rep : ∑ j, x j • e j = x := e.sum_repr x
    calc
      f (p x) = f (p (∑ j, x j • e j)) := by rw [rep]
      _ = q (F x) := by rw [map_sum, map_sum]; simp only [map_smul, map_smulₛₗ]; rfl
  have hq : Function.Surjective q := by
    intro y
    have hy : y ∈ Submodule.span k (Set.range f) := by rw [hf]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x,rfl⟩ := hy
      obtain ⟨v,rfl⟩ := hp x
      exact ⟨F v, (comm v).symm⟩
    | zero => exact ⟨0, map_zero q⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add q _ _⟩
    | smul c y _ hy =>
      obtain ⟨x,rfl⟩ := hy
      exact ⟨algebraMap k S c • x, map_smul q _ _⟩
  let P := ModuleCat.of R (Fin n → R)
  let Q := ModuleCat.of S (Fin n → S)
  have dp : Module.finrank l (Fin n → R) = Module.finrank k (Fin n → S) := by
    rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype]
    simp [d]
  have sg : Submodule.span k (Set.range F) = ⊤ := by
    apply top_unique
    intro y _
    let T := Submodule.span k (Set.range F)
    have step (j : Fin n) (a : S) : Pi.single j a ∈ T := by
      have ha : a ∈ Submodule.span k (Set.range i) := by rw [sp]; trivial
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x,rfl⟩ := hx
        refine Submodule.subset_span ⟨Pi.single j x,?_⟩
        ext r
        change i ((Pi.single j x : Fin n → R) r) = _
        by_cases h : r = j <;> simp [h]
      | zero => simp [T]
      | add a b _ _ ha hb => rw [Pi.single_add]; exact T.add_mem ha hb
      | smul c a _ ha => rw [Pi.single_smul]; exact T.smul_mem _ ha
    have eq : ∑ j, Pi.single j (y j) = y := by
      ext j
      rw [Finset.sum_apply, Fintype.sum_pi_single]
    rw [← eq]
    exact T.sum_mem fun j _ => step j (y j)
  have mP : Module.Finite R P := show Module.Finite R (Fin n → R) by infer_instance
  have mQ : Module.Finite S Q := show Module.Finite S (Fin n → S) by infer_instance
  have mid : Good P Q := start_view i mP mQ F dp sg
  have dp' := mid.2.2.1
  refine ⟨p.shortComplexKer,q.shortComplexKer,rfl,rfl,LinearMap.shortExact_shortComplexKer hp,
    LinearMap.shortExact_shortComplexKer hq,ModuleCat.projective_of_free e,
    ModuleCat.projective_of_free (Pi.basisFun S (Fin n)),mid,?_⟩
  refine next_kernel i scale (P := P) (Q := Q) (V := V) (W := W)
    (ModuleCat.ofHom p) (ModuleCat.ofHom q) hp hq f F comm dv dp' ?_
  have b := scalar_view (P := Fin n → S) (R := S) (l := k)
  change @Submodule.span k (Fin n → S) _ _ (Module.compHom (Fin n → S) (algebraMap k S))
    (Set.range F) = ⊤
  rw [b]
  exact sg

lemma parallel_res (i : R →+* S)
    (scale : ∀ a : l, i (algebraMap l R a) = algebraMap k S (algebraMap l k a))
    (d : Module.finrank l R = Module.finrank k S)
    (sp : Submodule.span k (Set.range i) = ⊤)
    (V : ModuleCat.{0} R) (W : ModuleCat.{u} S) :
    let Good := (fun (X : ModuleCat.{0} R) (Y : ModuleCat.{u} S) =>
      letI := Module.compHom X (algebraMap l R)
      letI := Module.compHom Y (algebraMap k S)
      Module.Finite R X ∧ Module.Finite S Y ∧
      Module.finrank l X = Module.finrank k Y ∧
      ∃ f : X →ₛₗ[i] Y, Submodule.span k (Set.range f) = ⊤)
    Good V W →
    ∃ (U : ℕ → ShortComplex (ModuleCat.{0} R)) (Z : ℕ → ShortComplex (ModuleCat.{u} S)),
      (U 0).X₃ = V ∧ (Z 0).X₃ = W ∧
      ∀ n, (U n).ShortExact ∧ (Z n).ShortExact ∧
        Projective (U n).X₂ ∧ Projective (Z n).X₂ ∧
        (U n).X₁ = (U (n+1)).X₃ ∧ (Z n).X₁ = (Z (n+1)).X₃ ∧
        Good (U n).X₂ (Z n).X₂ ∧ Good (U n).X₁ (Z n).X₁ ∧ Good (U n).X₃ (Z n).X₃ := by
  intro Good h
  let P := {z : ModuleCat.{0} R × ModuleCat.{u} S // Good z.1 z.2}
  choose L H a using fun z : P => parallel_step i scale d sp z.val.1 z.val.2 z.property
  let seq : ℕ → P := Nat.rec (motive := fun _ => P) ⟨(V,W),h⟩
    fun _ z => ⟨((L z).X₁,(H z).X₁),(a z).2.2.2.2.2.2.2⟩
  refine ⟨fun n => L (seq n),fun n => H (seq n),(a (seq 0)).1,(a (seq 0)).2.1, ?_⟩
  intro n
  obtain ⟨u,v,w,x,y,z,s,t⟩ := a (seq n)
  refine ⟨w,x,y,z,(a (seq (n+1))).1.symm,(a (seq (n+1))).2.1.symm,s,t,?_⟩
  rw [u,v]
  exact (seq n).property

end Parallel

-- Read the numerical table on the small resolution and test vanishing on the large one.
set_option maxHeartbeats 1600000 in
lemma small_profile {k A : Type u} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    [Nontrivial A] (t : A →ₗ[k] k) (cyc : ∀ a b : A, t (a * b) = t (b * a))
    (nd : ∀ x, (∀ a : A, t (x * a) = 0) → x = 0) :
    let T := fun (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ) =>
      ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
        Module.Finite k A ∧
        (∃ t : A →ₗ[k] k, (∀ a b, t (a * b) = t (b * a)) ∧
          ∀ a, (∀ b, t (a * b) = 0) → a = 0) ∧ Module.finrank k A = D ∧
        letI := instModuleTensorProductMop k A
        let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
        letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
        Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
          ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
        ∃ S : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)),
          (S 0).X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧ h 0 + c (S 0).X₃ = D ∧
          ∀ i < L, (S i).ShortExact ∧ Projective (S i).X₂ ∧
            Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
            h (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂
    letI := instModuleTensorProductMop k A
    let M := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A
    ∃ (l : Type) (_ : Field l) (h : ℕ → ℕ), 0 < h 0 ∧
      (∀ n > 0, Subsingleton (Ext M M n) ↔ h n = 0) ∧
      ∀ L, T l (Module.finrank k A) L h := by
  intro T M
  let := instModuleTensorProductMop k A
  have := tower_envelope (k := k) (A := A)
  obtain ⟨l,fl,lk,la,tow,B,rb,ab,mb,g,dg,hg,tr⟩ := descent_data t cyc nd
  let := instModuleTensorProductMop l B
  have := tower_envelope (k := l) (A := B)
  let N := ModuleCat.of (B ⊗[l] Bᵐᵒᵖ) B
  obtain ⟨j,pure,scale,sp⟩ := envelope_change g hg
  have dj : Module.finrank l (B ⊗[l] Bᵐᵒᵖ) = Module.finrank k (A ⊗[k] Aᵐᵒᵖ) := by
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      ← (MulOpposite.opLinearEquiv l (M := B)).finrank_eq,
      ← (MulOpposite.opLinearEquiv k (M := A)).finrank_eq, dg]
  obtain ⟨a,ha,da⟩ := regular_change g hg dg j pure
  have ma := Module.Finite.of_restrictScalars_finite k (A ⊗[k] Aᵐᵒᵖ) A
  have mb' := Module.Finite.of_restrictScalars_finite l (B ⊗[l] Bᵐᵒᵖ) B
  have start := start_view j mb' ma a da ha
  obtain ⟨U,S,u0,h0,hh⟩ := parallel_res j scale dj sp N M start
  let c := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
  let d := (fun (U : ModuleCat.{0} (B ⊗[l] Bᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap l (B ⊗[l] Bᵐᵒᵖ))
      Module.finrank l (Submodule.span l {y : U | ∃ a : B, ∃ x : U,
        ((a ⊗ₜ[l] (1 : Bᵐᵒᵖ)) • x - ((1 : B) ⊗ₜ[l] MulOpposite.op a) • x) = y}))
  let Good := (fun (X : ModuleCat.{0} (B ⊗[l] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom X (algebraMap l (B ⊗[l] Bᵐᵒᵖ))
      letI := Module.compHom Y (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.Finite (B ⊗[l] Bᵐᵒᵖ) X ∧ Module.Finite (A ⊗[k] Aᵐᵒᵖ) Y ∧
      Module.finrank l X = Module.finrank k Y ∧
      ∃ f : X →ₛₗ[j] Y, Submodule.span k (Set.range f) = ⊤)
  have same {V W} (h : Good V W) : d V = c W := by
    obtain ⟨v,w,dv,f,hf⟩ := h
    exact change_comm g hg j pure scale V W f dv hf
  have hs (i : ℕ) : (S i).ShortExact ∧ Projective (S i).X₂ ∧
      Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ := by
    obtain ⟨_,ex,_,pr,_,link,m,_⟩ := hh i
    exact ⟨ex,pr,m.2.1,link⟩
  let h : ℕ → ℕ := fun
    | 0 => Module.finrank k A - c (S 0).X₃
    | i+1 => c (S i).X₂ - (c (S i).X₁ + c (S i).X₃)
  have cp : c (S 0).X₃ < Module.finrank k A := by
    rw [h0]
    exact trace_pos t cyc nd M (LinearEquiv.refl (A ⊗[k] Aᵐᵒᵖ) A)
  have counts (i : ℕ) : c (S i).X₁ + c (S i).X₃ ≤ c (S i).X₂ ∧
      (Subsingleton (Ext (S i).X₃ M 1) ↔ c (S i).X₁ + c (S i).X₃ = c (S i).X₂) := by
    have := (hs i).2.1
    exact sum_comm t cyc nd (hs i).1 (hs i).2.2.1
  refine ⟨l, fl, h, Nat.sub_pos_of_lt cp, ?_,
    fun L => ⟨B, rb, ab, mb, tr, dg, U, u0, ?_, ?_⟩⟩
  · intro n hn
    obtain _ | i := n
    · omega
    have sh := along_res S hs M i 1 (by decide)
    rw [h0] at sh
    refine sh.trans ((counts i).2.trans ?_)
    change _ ↔ c (S i).X₂ - (c (S i).X₁ + c (S i).X₃) = 0
    have := (counts i).1
    omega
  · obtain ⟨_,_,_,_,_,_,_,_,z⟩ := hh 0
    change h 0 + d (U 0).X₃ = _
    rw [same z]
    exact Nat.sub_add_cancel cp.le
  · intro i _
    obtain ⟨ex,_,pr,_,link,_,p,x,z⟩ := hh i
    refine ⟨ex,pr,p.1,link,?_⟩
    change h (i+1) + (d (U i).X₁ + d (U i).X₃) = d (U i).X₂
    rw [same x,same z,same p]
    exact Nat.sub_add_cancel (counts i).1

lemma through_range {R V W U : Type u} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
    (f : V →ₗ[R] W) (g : V →ₗ[R] U)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ j : W →ₗ[R] U, ∀ x, j (f x) = g x := by
  let e := f.quotKerEquivOfSurjective hf
  refine ⟨((LinearMap.ker f).liftQ g h).comp e.symm.toLinearMap, fun x => ?_⟩
  change ((LinearMap.ker f).liftQ g h) (e.symm (e (Submodule.Quotient.mk x))) = g x
  rw [LinearEquiv.symm_apply_apply]
  rfl

-- Two elements with mutually principal annihilators give a two-step resolution.
-- A nonextendible map out of the first kernel certifies a strictly positive defect.
lemma pair_cover {R V : Type u} [Ring R] [AddCommGroup V] [Module R V]
    (q : R →ₗ[R] V) (hq : Function.Surjective q)
    (x y : R) (u : V) (hu : u ≠ 0) (hkill : ∀ v : V, x • v = 0) (hy : y • u = 0)
    (h0 : ∀ r, q r = 0 ↔ ∃ s, s * x = r)
    (h1 : ∀ r, r * x = 0 ↔ ∃ s, s * y = r)
    (h2 : ∀ r, r * y = 0 ↔ q r = 0) :
    ∃ S U : ShortComplex (ModuleCat.{u} R), S.ShortExact ∧ U.ShortExact ∧
      S.X₂ = ModuleCat.of R R ∧ U.X₂ = S.X₂ ∧ S.X₃ = ModuleCat.of R V ∧
      S.X₁ = U.X₃ ∧ U.X₁ = S.X₃ ∧ ¬ Subsingleton (Ext S.X₃ S.X₃ 1) := by
  let X := LinearMap.ker q
  let p : R →ₗ[R] X := (LinearMap.toSpanSingleton R R x).codRestrict X
    (fun r => (h0 _).mpr ⟨r, rfl⟩)
  have hp : Function.Surjective p := by
    intro r
    obtain ⟨s, hs⟩ := (h0 _).mp r.property
    exact ⟨s, Subtype.ext hs⟩
  have zp (r : R) : p r = 0 ↔ r * x = 0 := by
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  obtain ⟨j, hj⟩ := through_range q (LinearMap.toSpanSingleton R R y) hq
    (by intro r hr; exact (h2 r).mpr hr)
  have hm (r : R) : j (q r) = r * y := hj r
  have inj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨r, rfl⟩ := hq v
    exact (h2 r).mp ((hm r).symm.trans hv)
  have im : LinearMap.range j = LinearMap.ker p := by
    ext r
    rw [LinearMap.mem_ker, zp, h1]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨s, rfl⟩ := hq v
      exact ⟨s, (hm s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨q s, hm s⟩
  have z : ModuleCat.ofHom j ≫ ModuleCat.ofHom p = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun v => show p (j v) = 0 from
      show j v ∈ LinearMap.ker p by rw [← im]; exact LinearMap.mem_range_self j v
  let U := ShortComplex.mk (ModuleCat.ofHom j) (ModuleCat.ofHom p) z
  have hs := LinearMap.shortExact_shortComplexKer hq
  refine ⟨q.shortComplexKer, U, hs, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact { exact := (U.moduleCat_exact_iff_range_eq_ker).mpr im
            mono_f := (ModuleCat.mono_iff_injective U.f).mpr inj
            epi_g := (ModuleCat.epi_iff_surjective U.g).mpr hp }
  · intro van
    have : Projective q.shortComplexKer.X₂ :=
      ModuleCat.projective_of_free (Module.Basis.singleton Unit R)
    obtain ⟨a, ha⟩ := through_range p (LinearMap.toSpanSingleton R V u) hp (by
      intro r hr
      obtain ⟨s, rfl⟩ := (h1 r).mp ((zp r).mp hr)
      change (s * y) • u = 0
      rw [mul_smul, hy, smul_zero])
    obtain ⟨g, hg⟩ := (extend_iff hs).mp van (ModuleCat.ofHom a)
    have hx : g.hom (1 * x : R) = a (p 1) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) (p 1)
    have hxu : a (p 1) = u := (ha 1).trans (one_smul _ u)
    let g' : R →ₗ[R] V := g.hom
    apply hu
    rw [← hxu, ← hx, one_mul]
    change g' x = 0
    exact (by simpa [smul_eq_mul] using (g'.map_smul x (1 : R)).trans (hkill (g' 1)))

lemma dual_ring (k : Type u) [Field k] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      Module.Finite k A ∧ Module.finrank k A = 2 ∧
      ∃ (t : A →ₗ[k] k) (u : A), t 1 = 0 ∧ t u = 1 ∧ u*u = 0 ∧
      (∀ a : A, ∃ x y : k, a = x • (1:A) + y • u) ∧
      (∀ x, (∀ a : A, t (x * a) = 0) → x = 0) := by
  let A := TrivSqZeroExt k k
  let t := TrivSqZeroExt.sndHom k k
  let u : A := TrivSqZeroExt.inr 1
  let e : A ≃ₗ[k] k × k := {
    toFun := fun x => (x.fst,x.snd)
    invFun := fun z => z
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have : Module.Finite k A := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  refine ⟨A, inferInstance, inferInstance, this, ?_, t, u, rfl, rfl, ?_, ?_, ?_⟩
  · rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · exact DualNumber.eps_mul_eps
  · intro a
    refine ⟨a.fst, a.snd, ?_⟩
    apply TrivSqZeroExt.ext
    · change a.fst = a.fst * 1 + a.snd * 0
      simp
    · change a.snd = a.fst * 0 + a.snd * 1
      simp
  · intro x h
    have h₁ := h u
    have h₂ := h 1
    rw [mul_one] at h₂
    apply TrivSqZeroExt.ext
    · change x.fst * 1 + x.snd * 0 = 0 at h₁
      simpa using h₁
    · exact h₂

lemma dual_decomp {k A : Type u} [Field k] [CommRing A] [Algebra k A] (u : A)
    (gen : ∀ a : A, ∃ x y : k, a = x • (1:A) + y • u) (r : A ⊗[k] Aᵐᵒᵖ) :
    ∃ a b : A, r = (a ⊗ₜ[k] (1:Aᵐᵒᵖ)) + (b ⊗ₜ[k] MulOpposite.op u) := by
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0,0,by simp⟩
  | tmul a b =>
    obtain ⟨x,y,h⟩ := gen b.unop
    have h' : b = x • (1:Aᵐᵒᵖ) + y • MulOpposite.op u := congrArg MulOpposite.op h
    refine ⟨x • a, y • a, ?_⟩
    rw [h', TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  | add r s hr hs =>
    obtain ⟨a,b,rfl⟩ := hr
    obtain ⟨c,d,rfl⟩ := hs
    exact ⟨a+c, b+d, by rw [TensorProduct.add_tmul, TensorProduct.add_tmul, add_add_add_comm]⟩

-- Use the difference and sum of the two copies of the square-zero generator.
-- Extracting the coefficient of the right generator works in characteristic two as well.
lemma dual_cover {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (t : A →ₗ[k] k) (u : A) (ht : t 1 = 0) (hu : t u = 1) (uu : u*u = 0)
    (gen : ∀ a : A, ∃ x y : k, a = x • (1:A) + y • u) :
    letI := instModuleTensorProductMop k A
    ∃ S U : ShortComplex (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)), S.ShortExact ∧ U.ShortExact ∧
      S.X₂ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ) ∧ U.X₂ = S.X₂ ∧
      S.X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧
      S.X₁ = U.X₃ ∧ U.X₁ = S.X₃ ∧ ¬ Subsingleton (Ext S.X₃ S.X₃ 1) := by
  let := instModuleTensorProductMop k A
  let I : A →ₐ[k] A ⊗[k] Aᵐᵒᵖ := Algebra.TensorProduct.includeLeft
  let v := (1:A) ⊗ₜ[k] MulOpposite.op u
  let x := I u - v
  let y := I u + v
  let q := LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) A (1:A)
  have qi (a : A) : q (I a) = a := by
    change (a ⊗ₜ[k] (1:Aᵐᵒᵖ)) • (1:A) = _
    rw [TensorProduct.Algebra.smul_def, one_smul, smul_eq_mul, mul_one]
  have qx (a : A) : x • a = 0 := by
    change ((u ⊗ₜ[k] (1:Aᵐᵒᵖ)) - ((1:A) ⊗ₜ[k] MulOpposite.op u)) • a = _
    rw [sub_smul, TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
      one_smul, one_smul, smul_eq_mul, op_smul_eq_mul, mul_comm, sub_self]
  have yx : y * x = 0 := by
    rw [show y * x = I u * I u - v*v by unfold y x; ring, ← map_mul, uu, map_zero]
    unfold v
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, uu,
      MulOpposite.op_zero, TensorProduct.tmul_zero, sub_zero]
  let p : Aᵐᵒᵖ →ₗ[k] k := {
    toFun := fun r => t r.unop
    map_add' := fun _ _ => map_add t _ _
    map_smul' := fun _ _ => map_smul t _ _ }
  let l : (A ⊗[k] Aᵐᵒᵖ) →ₗ[k] A := TensorProduct.lift {
    toFun := fun a => p.smulRight a
    map_add' := by intro a b; ext r; simp [smul_add]
    map_smul' := by intro c a; ext r; simp [smul_comm c] }

  have lv (a : A) : l (I a * v) = a := by
    change l ((a ⊗ₜ[k] (1:Aᵐᵒᵖ)) * ((1:A) ⊗ₜ[k] MulOpposite.op u)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    change t u • a = a
    rw [hu, one_smul]
  have li (a : A) : l (I a) = 0 := by
    change t 1 • a = 0
    rw [ht, zero_smul]
  have ix (a : A) : I a * x = 0 → a = 0 := by
    intro h
    have e := congrArg l h
    unfold x at e
    rw [mul_sub, ← map_mul, map_sub, li, lv, map_zero] at e
    exact neg_eq_zero.mp (by simpa only [zero_sub] using e)
  have iy (a : A) : I a * y = 0 → a = 0 := by
    intro h
    have e := congrArg l h
    unfold y at e
    rwa [mul_add, ← map_mul, map_add, li, lv, map_zero, zero_add] at e

  have decomp (r : A ⊗[k] Aᵐᵒᵖ) : ∃ a b : A, r = I a + I b * v := by
    obtain ⟨a, b, e⟩ := dual_decomp u gen r
    refine ⟨a, b, e.trans ?_⟩
    change _ = _ + (b ⊗ₜ[k] (1:Aᵐᵒᵖ)) * ((1:A) ⊗ₜ[k] MulOpposite.op u)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  have dx (r : A ⊗[k] Aᵐᵒᵖ) : ∃ a s, r = I a + s*x := by
    obtain ⟨a,b,rfl⟩ := decomp r
    refine ⟨a+b*u, -I b, ?_⟩
    rw [map_add, map_mul]
    unfold x
    ring
  have dy (r : A ⊗[k] Aᵐᵒᵖ) : ∃ a s, r = I a + s*y := by
    obtain ⟨a,b,rfl⟩ := decomp r
    refine ⟨a-b*u, I b, ?_⟩
    rw [map_sub, map_mul]
    unfold y
    ring
  have qmul (r : A ⊗[k] Aᵐᵒᵖ) : q (r*x) = 0 := by
    change (r*x) • (1:A) = 0
    rw [mul_smul, qx, smul_zero]
  refine pair_cover q (fun a => ⟨I a, qi a⟩) x y u ?_ qx ?_ ?_ ?_ ?_
  · intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  · change ((u ⊗ₜ[k] (1:Aᵐᵒᵖ)) + ((1:A) ⊗ₜ[k] MulOpposite.op u)) • u = _
    rw [add_smul, TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
      one_smul, one_smul, smul_eq_mul, op_smul_eq_mul, uu, add_zero]
  · intro r
    constructor
    · obtain ⟨a,s,rfl⟩ := dx r
      intro h
      rw [map_add, qi, qmul, add_zero] at h
      exact ⟨s, by rw [h, map_zero, zero_add]⟩
    · rintro ⟨s,rfl⟩
      exact qmul s
  · intro r
    constructor
    · obtain ⟨a,s,rfl⟩ := dy r
      intro h
      rw [add_mul, mul_assoc, yx, mul_zero, add_zero] at h
      exact ⟨s, by rw [ix _ h, map_zero, zero_add]⟩
    · rintro ⟨s,rfl⟩
      rw [mul_assoc, yx, mul_zero]
  · intro r
    obtain ⟨a,s,rfl⟩ := dx r
    rw [add_mul, mul_assoc, mul_comm x y, yx, mul_zero, add_zero,
      map_add, qi, qmul, add_zero]
    exact ⟨iy a, fun h => by rw [h, map_zero, zero_mul]⟩

lemma comm_zero {k A : Type u} [Field k] [CommRing A] [Algebra k A] :
    letI := instModuleTensorProductMop k A
    let c := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
    c (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) = 0 := by
  intro c
  let := instModuleTensorProductMop k A
  let C := (fun (U : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
  let M := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A
  have aux (V : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))
      (comm : ∀ (a : A) (x : V), (a ⊗ₜ[k] (1:Aᵐᵒᵖ)) • x =
        ((1:A) ⊗ₜ[k] MulOpposite.op a) • x) : c V = 0 := by
    let := Module.compHom V (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
    have eq : C V = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨a, x, rfl⟩
      rw [comm, sub_self]
      exact Submodule.zero_mem _
    change Module.finrank k (C V) = 0
    rw [eq, finrank_bot]
  apply aux M
  intro a x
  change (a ⊗ₜ[k] (1:Aᵐᵒᵖ)) • (x:A) = ((1:A) ⊗ₜ[k] MulOpposite.op a) • (x:A)
  rw [TensorProduct.Algebra.smul_def, TensorProduct.Algebra.smul_def,
    one_smul, one_smul, smul_eq_mul, op_smul_eq_mul, mul_comm]

-- The two presentations exchange their endpoints and have the same middle term.
-- Thus all positive defects coincide. Only their strict positivity will matter.
lemma dual_profile (k : Type) [Field k] (L : ℕ) :
    let T := fun (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ) =>
      ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
        Module.Finite k A ∧
        (∃ t : A →ₗ[k] k, (∀ a b, t (a * b) = t (b * a)) ∧
          ∀ a, (∀ b, t (a * b) = 0) → a = 0) ∧ Module.finrank k A = D ∧
        letI := instModuleTensorProductMop k A
        let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
          letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
          Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
            ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
        ∃ S : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)),
          (S 0).X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧ h 0 + c (S 0).X₃ = D ∧
          ∀ i < L, (S i).ShortExact ∧ Projective (S i).X₂ ∧
            Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
            h (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂
    ∃ b : ℕ, 0 < b ∧ T k 2 L (fun i => if i = 0 then 2 else b) := by
  intro T
  obtain ⟨A, ca, ak, fin, dim, t, u, ht, hu, uu, gen, nd⟩ := dual_ring k
  have cyc : ∀ a b : A, t (a*b) = t (b*a) := fun a b => congrArg t (mul_comm a b)
  let := instModuleTensorProductMop k A
  obtain ⟨S, U, hs, hu', ps, pu, s0, s1, u1, nz⟩ := dual_cover t u ht hu uu gen
  let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
      letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
      Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
        ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
  have pr : Projective S.X₂ := by
    rw [ps]
    exact ModuleCat.projective_of_free (Module.Basis.singleton Unit (A ⊗[k] Aᵐᵒᵖ))
  have fp : Module.Finite (A ⊗[k] Aᵐᵒᵖ) S.X₂ := by
    rw [ps]
    exact Module.Finite.self _
  have h : c S.X₁ + c S.X₃ < c S.X₂ := by
    obtain ⟨h, e⟩ := sum_comm t cyc nd hs fp
    refine lt_of_le_of_ne h (fun bad => nz ?_)
    have h' := e.mpr bad
    rw [s0] at h' ⊢
    exact h'
  let b := c S.X₂ - (c S.X₁ + c S.X₃)
  have eb : b + (c S.X₁ + c S.X₃) = c S.X₂ := Nat.sub_add_cancel h.le
  let X : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) := fun i =>
    if i % 2 = 0 then S else U
  refine ⟨b, Nat.sub_pos_of_lt h, A, inferInstance, ak, fin, ⟨t, cyc, nd⟩, dim, X, s0, ?_, ?_⟩
  · change 2 + c S.X₃ = 2
    rw [s0, show c (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) = 0 from comm_zero, add_zero]
  · intro i _
    change (X i).ShortExact ∧ Projective (X i).X₂ ∧
      Module.Finite (A ⊗[k] Aᵐᵒᵖ) (X i).X₂ ∧ (X i).X₁ = (X (i+1)).X₃ ∧
      b + (c (X i).X₁ + c (X i).X₃) = c (X i).X₂
    by_cases he : i % 2 = 0
    · rw [show X i = S from if_pos he, show X (i+1) = U from if_neg (by omega)]
      exact ⟨hs, pr, fp, s1, eb⟩
    · rw [show X i = U from if_neg he, show X (i+1) = S from if_pos (by omega)]
      rw [pu, u1, ← s1, add_comm (c S.X₃)]
      exact ⟨hu', pr, fp, rfl, eb⟩

lemma dual_convolution (f : ℕ → ℕ) (b i : ℕ) :
    (∑ j ∈ Finset.range (i+1), f j * (if i-j = 0 then 2 else b)) =
      2 * f i + b * ∑ j ∈ Finset.range i, f j := by
  rw [Finset.sum_range_succ, Nat.sub_self, if_pos rfl, add_comm, mul_comm (f i),
      Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [if_neg (show ¬ i-j = 0 by omega), mul_comm]

lemma sum_tail (f : ℕ → ℕ) {m n : ℕ} (hf : ∀ i ≥ m, f i = 0) (hm : m ≤ n) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_range_add_sum_Ico f hm,
    Finset.sum_eq_zero (s := Finset.Ico m n) (fun i hi => hf i (Finset.mem_Ico.mp hi).1),
    add_zero]

lemma mass_mul (f g : ℕ → ℕ) (m n : ℕ)
    (hf : ∀ i ≥ m, f i = 0) (hg : ∀ i ≥ n, g i = 0) :
    let c := (fun i : ℕ => ∑ j ∈ Finset.range (i+1), f j * g (i-j))
    (∀ i ≥ m+n, c i = 0) ∧ c 0 = f 0 * g 0 ∧
    ∑ i ∈ Finset.range (m+n), c i =
      (∑ i ∈ Finset.range m, f i) * (∑ i ∈ Finset.range n, g i) := by
  intro c
  refine ⟨?_, by simp [c], ?_⟩
  · intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    by_cases h : j ≥ m
    · rw [hf j h, zero_mul]
    · rw [hg (i-j) (by omega), mul_zero]
  · unfold c
    rw [Finset.sum_range_diag_flip _ (fun j l => f j * g l)]
    simp_rw [← Finset.mul_sum]
    rw [← sum_tail f hf (Nat.le_add_right m n), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : m ≤ i
    · simp only [hf i h, zero_mul]
    · rw [sum_tail g hg (show n ≤ m+n-i by omega)]

lemma boost {T z : ℕ} (hz : 0 < z) (h : z < T) (n : ℕ) :
    ∃ p : ℕ, 0 < p ∧ 2^(n+1) * z^p < T^p := by
  have hr : (1 : ℚ) < T / (z : ℚ) := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast h
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt ((2 : ℚ)^(n+1)) hr
  rw [div_pow, lt_div_iff₀ (by positivity)] at hp
  have hp' : 2^(n+1) * z^p < T^p := by exact_mod_cast hp
  refine ⟨p, ?_, hp'⟩
  by_contra! bad
  have : p = 0 := by omega
  subst p
  simp only [pow_zero, mul_one] at hp'
  have : 0 < (2:ℕ)^(n+1) := by positivity
  omega

lemma amplified {T z n p r : ℕ} (hr : 0 < r) (hp : p ≤ r)
    (hb : 2^(n+1) * z^p < T^p) :
    2^(r*n) * (z^r * 2)^p < (T^r)^p := by
  calc
    _ = 2^p * 2^(r*n) * (z^p)^r := by rw [mul_pow, ← pow_mul, ← pow_mul z p r, Nat.mul_comm p r]; ring
    _ ≤ 2^r * 2^(r*n) * (z^p)^r := by gcongr; norm_num
    _ = (2^(n+1) * z^p)^r := by rw [← pow_add, mul_pow, ← pow_mul (2:ℕ), show (n+1)*r = r+r*n by ring]
    _ < (T^p)^r := Nat.pow_lt_pow_left hb hr.ne'
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

-- Convolving with the preceding table replaces the final zeros by a positive constant.
lemma mark (f : ℕ → ℕ) {m b : ℕ} (hf : ∀ i ≥ m, f i = 0)
    (h0 : 0 < f 0) (hb : 0 < b) :
    let q := fun i => 2 * f i + b * ∑ j ∈ Finset.range i, f j
    q 0 = f 0 * 2 ∧ (∀ i, 0 < q i ∧ q i ≤ 2 * q m) ∧
    (∀ i ≥ m, q i = q m) ∧ (∑ i ∈ Finset.range m, f i) ≤ q m := by
  intro q
  have tail (i : ℕ) (hi : m ≤ i) : q i = b * ∑ j ∈ Finset.range m, f j := by
    simp only [q, hf i hi, mul_zero, zero_add, sum_tail f hf hi]
  have tot : (∑ i ∈ Finset.range m, f i) ≤ q m := by
    rw [tail m le_rfl]
    exact Nat.le_mul_of_pos_left _ hb
  refine ⟨by simp [q, Nat.mul_comm], fun i => ⟨?_, ?_⟩,
    fun i hi => (tail i hi).trans (tail m le_rfl).symm, tot⟩
  · by_cases hi : i = 0
    · subst i; simp [q, h0]
    have hi' : 0 < ∑ j ∈ Finset.range i, f j :=
      lt_of_lt_of_le h0 (Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi)))
    unfold q
    positivity
  · have he : b * (∑ j ∈ Finset.range i, f j) + f i ≤ q m := by
      rw [tail m le_rfl]
      have hx : ∑ j ∈ Finset.range i, f j + f i ≤ ∑ j ∈ Finset.range m, f j := by
        rw [← Finset.sum_range_succ]
        by_cases hi : m ≤ i+1
        · exact (sum_tail f hf hi).le
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hr := Nat.mul_le_mul_left b hx
      rw [mul_add] at hr
      exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hb) _) hr
    change 2*f i + b * _ ≤ _
    omega

lemma mass_pos {f : ℕ → ℕ} {d n : ℕ} (hd : 0 < d) (hn : d < n) (hf : 0 < f d) :
    f 0 < ∑ i ∈ Finset.range n, f i := by
  have hm := Finset.sum_le_sum_of_subset (f := f) (s := {0,d}) (t := Finset.range n)
    (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rw [Finset.mem_range]; omega)
  rw [Finset.sum_pair hd.ne] at hm
  omega

lemma table_power (T : ∀ (k : Type) [Field k], ℕ → ℕ → (ℕ → ℕ) → Prop)
    (prod : ∀ (k : Type) [Field k] [Finite k] (D E L : ℕ) (f g : ℕ → ℕ),
      T k D L f → T k E L g →
      T k (D*E) L (fun i : ℕ => ∑ j ∈ Finset.range (i+1), f j * g (i-j)))
    {k : Type} [Field k] [Finite k] {D L n : ℕ}
    (f : ℕ → ℕ) (ht : T k D L f) (hf : ∀ i ≥ n, f i = 0)
    (r : ℕ) (hr : 0 < r) :
    ∃ g, T k (D^r) L g ∧ (∀ i ≥ r*n, g i = 0) ∧ g 0 = f 0 ^ r ∧
      (∑ i ∈ Finset.range (r*n), g i) = (∑ i ∈ Finset.range n, f i)^r := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨f, by simpa, by simpa, by simp, by simp⟩
  | succ r hr ih =>
    obtain ⟨g, hg, htail, hfirst, hmass⟩ := ih
    obtain ⟨stop, start, mass⟩ := mass_mul g f (r*n) n htail hf
    rw [pow_succ, Nat.succ_mul]
    refine ⟨_, prod k _ _ _ g f hg ht, stop, ?_, ?_⟩
    · exact start.trans (by rw [hfirst, pow_succ])
    · rw [mass, hmass, pow_succ]

-- Choose the exponent first, then the tensor power and the length of the test.
-- This order is essential for specialization to finite fields.
lemma rule_out (T : ∀ (k : Type) [Field k], ℕ → ℕ → (ℕ → ℕ) → Prop)
    (spread : ∀ (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ), T k D L h →
      ∃ (l : Type) (_ : Field l), Finite l ∧ T l D L h)
    (prod : ∀ (k : Type) [Field k] [Finite k] (D E L : ℕ) (f g : ℕ → ℕ),
      T k D L f → T k E L g →
      T k (D*E) L (fun i : ℕ => ∑ j ∈ Finset.range (i+1), f j * g (i-j)))
    (dual : ∀ (k : Type) [Field k] (L : ℕ),
      ∃ b : ℕ, 0 < b ∧ T k 2 L (fun i => if i = 0 then 2 else b))
    (bound : ∀ p : ℕ, 0 < p → ∃ M : ℕ, ∀ N ≥ M, ∃ L ≥ N,
      ∀ (k : Type) [Field k] [Finite k] (D : ℕ) (h : ℕ → ℕ), D ≤ 2^N →
      T k D L h → (∀ i ≤ L, 0 < h i ∧ h i ≤ 2 * h N) →
      (∀ i ≥ N, i ≤ L → h i = h N) → h N ^ p ≤ 2^N * h 0 ^ p)
    {k : Type} [Field k] (D : ℕ) (f : ℕ → ℕ) (h0 : 0 < f 0)
    (hT : ∀ L, T k D L f) (a : ℕ) (ha : ∀ i ≥ a, f i = 0) :
    ∀ d > 0, f d = 0 := by
  intro d hd
  by_contra bad
  let n := a + d + D + 1
  have hn : 0 < n := by unfold n; omega
  have ht : ∀ i ≥ n, f i = 0 := fun i hi => ha i (by unfold n at hi; omega)
  have more := mass_pos hd (show d < n by unfold n; omega) (Nat.pos_of_ne_zero bad)
  obtain ⟨p, hp, bigger⟩ := boost h0 more n
  obtain ⟨M, hM⟩ := bound p hp
  let r := M + p
  have hr : 0 < r := by unfold r; omega
  have hrp : p ≤ r := by unfold r; omega
  have hMr : M ≤ r*n := le_trans (by unfold r; omega : M ≤ r) (Nat.le_mul_of_pos_right r hn)
  obtain ⟨L, _, hL⟩ := hM (r*n) hMr
  obtain ⟨l, fl, hl, h⟩ := spread k D L f (hT L)
  obtain ⟨g, hg, stop, first, mass⟩ := table_power T prod f h ht r hr
  obtain ⟨b, hb, hbtab⟩ := dual l L
  have hq := prod l _ _ L g _ hg hbtab
  simp only [dual_convolution] at hq
  obtain ⟨q0, pre, flat, height⟩ := mark g stop (by rw [first]; positivity) hb
  have dim : D^r * 2 ≤ 2^(r*n) := by
    calc
      D^r * 2 ≤ (2^D)^r * 2^r := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
      _ = 2^(D*r+r) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(r*n) := by
        apply Nat.pow_le_pow_right (by decide)
        unfold n
        nlinarith [Nat.zero_le (r*a), Nat.zero_le (r*d)]
  have small := hL l _ _ dim hq (fun i _ => pre i) (fun i hi _ => flat i hi)
  rw [mass] at height
  have hsmall := le_trans (Nat.pow_le_pow_left height p) small
  have z := amplified hr hrp bigger
  apply z.not_ge
  exact hsmall.trans_eq (congrArg (fun t : ℕ => 2 ^ (r*n) * t^p) (q0.trans (by rw [first])))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_281303.main := by
  intro spread prod bound k A hk ra ak fin symm tail d hd
  let := instModuleTensorProductMop k A
  let M := ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A
  change Subsingleton (Ext M M d)
  cases subsingleton_or_nontrivial A with
  | inl h =>
    have : Projective M := (ModuleCat.isZero_iff_subsingleton.mpr h).projective
    exact projVanish hd
  | inr h =>
    obtain ⟨t,cyc,nd⟩ := symm
    obtain ⟨l, fl, f, pos, vanish, tables⟩ := small_profile t cyc nd
    obtain ⟨a, ha⟩ := tail
    have stop (i : ℕ) (hi : i ≥ a+1) : f i = 0 :=
      (vanish i (by omega)).mp (ha i (by omega))
    let T := fun (k : Type) [Field k] (D L : ℕ) (h : ℕ → ℕ) =>
      ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
        Module.Finite k A ∧
        (∃ t : A →ₗ[k] k, (∀ a b, t (a * b) = t (b * a)) ∧
          ∀ a, (∀ b, t (a * b) = 0) → a = 0) ∧ Module.finrank k A = D ∧
        letI := instModuleTensorProductMop k A
        let c := (fun (U : ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)) =>
          letI := Module.compHom U (algebraMap k (A ⊗[k] Aᵐᵒᵖ))
          Module.finrank k (Submodule.span k {y : U | ∃ a : A, ∃ x : U,
            ((a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x - ((1 : A) ⊗ₜ[k] MulOpposite.op a) • x) = y}))
        ∃ S : ℕ → ShortComplex (ModuleCat.{0} (A ⊗[k] Aᵐᵒᵖ)),
          (S 0).X₃ = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A ∧ h 0 + c (S 0).X₃ = D ∧
          ∀ i < L, (S i).ShortExact ∧ Projective (S i).X₂ ∧
            Module.Finite (A ⊗[k] Aᵐᵒᵖ) (S i).X₂ ∧ (S i).X₁ = (S (i+1)).X₃ ∧
            h (i+1) + (c (S i).X₁ + c (S i).X₃) = c (S i).X₂
    exact (vanish d hd).mpr
      (rule_out T spread prod dual_profile bound (k := l) _ f pos tables (a+1) stop d hd)

end OMA.R_mo_281303_R1
