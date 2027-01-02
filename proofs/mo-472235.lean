import OMAStatements.S_mo_472235

/-! A construction in the derived category of modules. -/
noncomputable section
namespace OMA.P_mo_472235

universe u
open DerivedCategory (Q)

open DerivedCategory renaming quotientCompQhIso → quotIso
open Algebra renaming smul_def → smulD

open CategoryTheory Limits Module
open OMA.S_mo_472235

open _root_ renaming algebraMap → algM, dotProduct → dotP, congrFun → cgF, FiniteDimensional → finD

open OMA.S_mo_472235 renaming differentialMatrix → diffM, termRank → rkT
open Module renaming finrank → dimK
open LinearMap renaming range → ranL
open Matrix renaming toLin' → linM, toLin'_apply → linApply, mulVec → mvProd, mul_apply → prodAt
open Submodule.Quotient renaming mk → subMk
open HomotopyCategory renaming quotient → hQuot
open Finsupp renaming add_apply → sumAt
open LinearEquiv renaming finrank_eq → dimEq
open ComplexShape renaming up → shapeUp


abbrev restrictA (k : Type u) [Field k] (n : ℕ) :=
  ModuleCat.restrictScalars.{u} (algM k (A k n))

section

lemma x_pow_n_eq_zero (k : Type*) [Field k] (n : ℕ) :
    x k n ^ n = 0 := by
  simpa only [map_pow, AdjoinRoot.mk_X] using
    (AdjoinRoot.mk_self (f := (Polynomial.X : Polynomial k) ^ n))

def basisA (k : Type*) [Field k] (n : ℕ) :
    Basis (Fin n) k (A k n) :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow n)).basis.reindex
    (finCongr (Polynomial.natDegree_X_pow n))

lemma basisA_apply (k : Type*) [Field k] (n : ℕ) (i : Fin n) :
    basisA k n i = x k n ^ (i : ℕ) := by
  dsimp [basisA]
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

lemma finite_A (k : Type*) [Field k] (n : ℕ) :
    Module.Finite k (A k n) :=
  Module.Finite.of_basis (basisA k n)

lemma finrank_A (k : Type*) [Field k] (n : ℕ) :
    dimK k (A k n) = n := by
  rw [Module.finrank_eq_card_basis (basisA k n), Fintype.card_fin]

def aug (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    A k n →ₐ[k] k :=
  AdjoinRoot.liftAlgHom ((Polynomial.X : Polynomial k) ^ n) (Algebra.ofId k k) (0 : k)
    (by simp [zero_pow (show n ≠ 0 by omega)])

variable {k : Type u} [Field k] {n : ℕ}

lemma aug_algebraMap (hn : 3 ≤ n) (c : k) :
    aug k hn (algM k (A k n) c) = c :=
  (aug k hn).commutes c

lemma aug_x (hn : 3 ≤ n) :
    aug k hn (x k n) = 0 := by
  simp [aug, x]

lemma aug_eq_repr_zero (hn : 3 ≤ n)
    (u : A k n) :
    aug k hn u = (basisA k n).repr u ⟨0, by omega⟩ := by
  have hu : u = ∑ i : Fin n, (basisA k n).repr u i • basisA k n i :=
    ((basisA k n).sum_repr u).symm
  conv_lhs => rw [hu]
  rw [map_sum, Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [basisA_apply, pow_zero, smulD, mul_one, aug_algebraMap]
  · intro i _ hi
    have hi0 : (i : ℕ) ≠ 0 := λ h ↦ hi (Fin.ext h)
    rw [basisA_apply, smulD, map_mul, aug_algebraMap, map_pow, aug_x,
      zero_pow hi0, mul_zero]
  · simp

lemma repr_mul_x
    (u : A k n) (m : ℕ) (hm : m + 1 < n) :
    (basisA k n).repr (x k n * u) ⟨m + 1, hm⟩ =
      (basisA k n).repr u ⟨m, by omega⟩ := by
  have hu : u = ∑ i : Fin n, (basisA k n).repr u i • basisA k n i :=
    ((basisA k n).sum_repr u).symm
  have hxu : x k n * u =
      ∑ i : Fin n, if h : (i : ℕ) + 1 < n then
        (basisA k n).repr u i • basisA k n ⟨i + 1, h⟩
      else 0 := by
    conv_lhs => rw [hu, Finset.mul_sum]
    refine Finset.sum_congr rfl λ i _ ↦ ?_
    rw [mul_smul_comm, basisA_apply, ← pow_succ']
    by_cases hi : (i : ℕ) + 1 < n
    · rw [dif_pos hi, basisA_apply]
    · have hpow : (i : ℕ) + 1 = n := by omega
      rw [dif_neg hi, hpow, x_pow_n_eq_zero, smul_zero]
  rw [hxu, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ⟨m, by omega⟩]
  · simp [hm]
  · intro i _ hi
    by_cases h : (i : ℕ) + 1 < n
    · rw [dif_pos h, map_smul, Basis.repr_self, Finsupp.smul_apply]
      have hi' : (i : ℕ) ≠ m := λ h0 ↦ hi (Fin.ext h0)
      have hne : (⟨(i : ℕ) + 1, h⟩ : Fin n) ≠ ⟨m + 1, hm⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        omega
      rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · rw [dif_neg h, map_zero, Finsupp.zero_apply]
  · simp

lemma repr_one_mul_x (hn : 3 ≤ n)
    (u : A k n) :
    (basisA k n).repr (x k n * u) ⟨1, by omega⟩ = aug k hn u := by
  rw [repr_mul_x u 0 (by omega), aug_eq_repr_zero hn u]

lemma repr_last_mul_x (hn : 3 ≤ n)
    (u : A k n) :
    (basisA k n).repr (x k n * u) ⟨n - 1, by omega⟩ =
      (basisA k n).repr u ⟨n - 2, by omega⟩ := by
  have h := repr_mul_x u (n - 2) (by omega)
  convert h using 2
  ext
  dsimp
  omega

lemma mul_b_eq_smul (hn : 3 ≤ n)
    (u : A k n) :
    b k n * u = aug k hn u • b k n := by
  have hu : u = ∑ i : Fin n, (basisA k n).repr u i • basisA k n i :=
    ((basisA k n).sum_repr u).symm
  conv_lhs => rw [hu, Finset.mul_sum]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [basisA_apply, aug_eq_repr_zero hn]
  · intro i _ hi
    have hi0 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero λ h ↦ hi (Fin.ext h)
    rw [mul_smul_comm, basisA_apply]
    change (basisA k n).repr u i •
      (x k n ^ (n - 1) * x k n ^ (i : ℕ)) = 0
    rw [← pow_add, show n - 1 + (i : ℕ) = n + ((i : ℕ) - 1) by omega, pow_add,
      x_pow_n_eq_zero, zero_mul, smul_zero]
  · simp

lemma repr_mul_b (hn : 3 ≤ n)
    (u : A k n) (i : Fin n) :
    (basisA k n).repr (b k n * u) i =
      if (i : ℕ) = n - 1 then aug k hn u else 0 := by
  rw [mul_b_eq_smul hn u, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hb : b k n = basisA k n ⟨n - 1, by omega⟩ := by
    rw [basisA_apply]
  rw [hb, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2; have := congrArg Fin.val h1; exact this.symm
  · exfalso; apply h1; ext; exact h2.symm
  · simp

lemma repr_one_mul_b (hn : 3 ≤ n)
    (u : A k n) :
    (basisA k n).repr (b k n * u) ⟨1, by omega⟩ = 0 := by
  rw [repr_mul_b hn u ⟨1, by omega⟩]
  simp [show (1 : ℕ) ≠ n - 1 by omega]

lemma repr_last_mul_b (hn : 3 ≤ n)
    (u : A k n) :
    (basisA k n).repr (b k n * u) ⟨n - 1, by omega⟩ = aug k hn u := by
  rw [repr_mul_b hn u ⟨n - 1, by omega⟩]
  simp

lemma eq_zero_of_mul_x_eq_zero
    {u : A k n} (h : x k n * u = 0)
    (m : ℕ) (hm : m + 1 < n) :
    (basisA k n).repr u ⟨m, by omega⟩ = 0 := by
  rw [← repr_mul_x u m hm, h, map_zero, Finsupp.coe_zero, Pi.zero_apply]

lemma aug_eq_zero_of_mul_x_eq_zero (hn : 3 ≤ n)
    {u : A k n} (h : x k n * u = 0) :
    aug k hn u = 0 := by
  rw [aug_eq_repr_zero hn u]
  exact eq_zero_of_mul_x_eq_zero h 0 (by omega)

lemma repr_pred_last_eq_zero_of_mul_x_eq_zero
    (hn : 3 ≤ n) {u : A k n} (h : x k n * u = 0) :
    (basisA k n).repr u ⟨n - 2, by omega⟩ = 0 :=
  eq_zero_of_mul_x_eq_zero h (n - 2) (by omega)

lemma exists_x_mul_of_aug_eq_zero (hn : 3 ≤ n)
    {u : A k n} (hu : aug k hn u = 0) :
    ∃ v, x k n * v = u := by
  refine ⟨∑ i : Fin n, if _h : 0 < (i : ℕ) then
      (basisA k n).repr u i • x k n ^ ((i : ℕ) - 1) else 0, ?_⟩
  rw [Finset.mul_sum]
  have hsum : (∑ i : Fin n, x k n *
      if _h : 0 < (i : ℕ) then
        (basisA k n).repr u i • x k n ^ ((i : ℕ) - 1) else 0) =
      ∑ i : Fin n, (basisA k n).repr u i • basisA k n i := by
    refine Finset.sum_congr rfl λ i _ ↦ ?_
    by_cases hi : 0 < (i : ℕ)
    · rw [dif_pos hi, mul_smul_comm, ← pow_succ', show (i : ℕ) - 1 + 1 = (i : ℕ) by omega,
        basisA_apply]
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [dif_neg hi, mul_zero, hi0, ← aug_eq_repr_zero hn u, hu, zero_smul]
  rw [hsum, (basisA k n).sum_repr]

end

section

def restrictFinEquiv (k : Type u) [Field k] (n : ℕ) (r : ℕ) :
    (Fin r → A k n) ≃ₗ[k]
      (restrictA k n).obj
        (ModuleCat.of (A k n) (Fin r → A k n)) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    dsimp only [RingHom.id_apply, id_eq]
    let v' : (restrictA k n).obj
        (ModuleCat.of (A k n) (Fin r → A k n)) := v
    change (c • v : Fin r → A k n) = c • v'
    rw [ModuleCat.restrictScalars.smul_def (algM k (A k n)) c v']
    funext i
    simp only [Pi.smul_apply, smulD]
    rfl

variable {k : Type u} [Field k] {n : ℕ}

lemma finiteDimensional_X (hn : 3 ≤ n) (a : k) (j : ℤ) :
    finD k
      ((restrictA k n).obj
        ((P hn a).X j)) := by
  have hfin : Module.Finite k (Fin (rkT j) → A k n) :=
    @FiniteDimensional.finiteDimensional_pi' k _ (Fin (rkT j)) _
      (λ _ ↦ A k n) _ _ (λ _ ↦ finite_A k n)
  exact (Module.Finite.equiv_iff (restrictFinEquiv k n (rkT j))).mp hfin

lemma finrank_X (hn : 3 ≤ n) (a : k) (j : ℤ) :
    dimK k
      ((restrictA k n).obj
        ((P hn a).X j)) =
      rkT j * n := by
  have : Module.Finite k (A k n) := finite_A k n
  change dimK k
      ((restrictA k n).obj
        (ModuleCat.of (A k n)
          (Fin (rkT j) → A k n))) = _
  rw [← (restrictFinEquiv k n (rkT j)).finrank_eq]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_A]

lemma isZero_X (hn : 3 ≤ n) (a : k) (j : ℤ)
    (hj : j < 0 ∨ 5 < j) :
    Limits.IsZero ((P hn a).X j) := by
  have hr : rkT j = 0 := by
    simp only [rkT]
    split_ifs <;> omega
  have : Subsingleton ((P hn a).X j) := by
    change Subsingleton (Fin (rkT j) → A k n)
    rw [hr]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton _

end

section

def mulXMap (k : Type*) [Field k] (n : ℕ) :
    A k n →ₗ[k] A k n where
  toFun u := x k n * u
  map_add' u v := mul_add _ _ _
  map_smul' c u := by simp [smulD, mul_left_comm]

def mulBMap (k : Type*) [Field k] (n : ℕ) :
    A k n →ₗ[k] A k n where
  toFun u := b k n * u
  map_add' u v := mul_add _ _ _
  map_smul' c u := by simp [smulD, mul_left_comm]

lemma range_mulXMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    ranL (mulXMap k n) = LinearMap.ker (aug k hn).toLinearMap := by
  ext u
  simp only [LinearMap.mem_range, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  constructor
  · rintro ⟨v, rfl⟩
    change aug k hn (x k n * v) = 0
    rw [map_mul, aug_x, zero_mul]
  · intro hu
    exact exists_x_mul_of_aug_eq_zero hn hu

lemma finrank_range_mulXMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    dimK k (ranL (mulXMap k n)) = n - 1 := by
  rw [range_mulXMap k hn]
  have : finD k (A k n) := finite_A k n
  have hrk := LinearMap.finrank_range_add_finrank_ker (aug k hn).toLinearMap
  have hrange : ranL (aug k hn).toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨algM k (A k n) c, aug_algebraMap hn c⟩
  rw [hrange, finrank_top, Module.finrank_self, finrank_A] at hrk
  omega

lemma range_mulBMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    ranL (mulBMap k n) = Submodule.span k {b k n} := by
  ext u
  simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨aug k hn v, (mul_b_eq_smul hn v).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨algM k (A k n) c, ?_⟩
    change b k n * algM k (A k n) c =
      c • b k n
    rw [mul_comm, smulD]

lemma finrank_range_mulBMap (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    dimK k (ranL (mulBMap k n)) = 1 := by
  rw [range_mulBMap k hn]
  have hb : b k n ≠ 0 := by
    have h := (basisA k n).ne_zero ⟨n - 1, by omega⟩
    rwa [basisA_apply] at h
  exact finrank_span_singleton hb

variable {k : Type u} [Field k] {n : ℕ}

lemma finrank_homology_add_ranges
    (S : ShortComplex (ModuleCat.{u} (A k n)))
    [finD k ((restrictA k n).obj S.X₁)]
    [finD k ((restrictA k n).obj S.X₂)]
    [finD k ((restrictA k n).obj S.X₃)] :
    dimK k
        ((restrictA k n).obj S.homology) +
      dimK k
        (ranL ((restrictA k n).map S.f).hom) +
      dimK k
        (ranL ((restrictA k n).map S.g).hom) =
      dimK k
        ((restrictA k n).obj S.X₂) := by
  let res := restrictA k n
  let H₀ := S.moduleCatLeftHomologyData.H
  have eH : res.obj S.homology ≃ₗ[k] res.obj H₀ :=
    (res.mapIso S.moduleCatHomologyIso).toLinearEquiv
  rw [eH.finrank_eq]
  let gK : res.obj S.X₂ →ₗ[k] res.obj S.X₃ := (res.map S.g).hom
  let fK : res.obj S.X₁ →ₗ[k] res.obj S.X₂ := (res.map S.f).hom
  let K : Submodule k (res.obj S.X₂) := LinearMap.ker gK
  let φ : K →ₗ[k] res.obj H₀ :=
    { toFun := λ v ↦ subMk ⟨(v.1 : S.X₂), v.2⟩
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ c v ↦ by
        let x : LinearMap.ker S.g.hom := ⟨(v.1 : S.X₂), v.2⟩
        let y : LinearMap.ker S.g.hom := ⟨((c • v).1 : S.X₂), (c • v).2⟩
        have hsm : (y : S.X₂) =
            algM k (A k n) c • (x : S.X₂) :=
          ModuleCat.restrictScalars.smul_def
            (algM k (A k n)) c (v.1 : res.obj S.X₂)
        have h1 : y = algM k (A k n) c • x :=
          Subtype.ext hsm
        have h2 : (subMk y : H₀) =
            algM k (A k n) c •
              (subMk x : H₀) :=
          (congrArg (subMk : LinearMap.ker S.g.hom →
              H₀) h1).trans
            (Submodule.Quotient.mk_smul _ (algM k (A k n) c) x)
        let q : res.obj H₀ := subMk x
        have h3 : c • q =
            algM k (A k n) c •
              (subMk x : H₀) :=
          ModuleCat.restrictScalars.smul_def
            (algM k (A k n)) (M := H₀) c q
        exact h2.trans h3.symm }
  have hsurj : ranL φ = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | H v => exact ⟨⟨v.1, v.2⟩, rfl⟩
  have hker : LinearMap.ker φ ≃ₗ[k] ranL fK := by
    refine
      { toFun := λ ⟨⟨v, hv⟩, hmem⟩ ↦
          ⟨v, by
            rw [LinearMap.mem_ker] at hmem
            change (subMk ⟨v, hv⟩ : H₀) = 0 at hmem
            rw [Submodule.Quotient.mk_eq_zero] at hmem
            obtain ⟨u, hu⟩ := hmem
            exact ⟨u, congrArg Subtype.val hu⟩⟩
        invFun := λ ⟨v, hv⟩ ↦
          ⟨⟨v, by
            obtain ⟨u, rfl⟩ := hv
            change S.g (S.f u) = 0
            exact S.zero_apply u⟩, by
            rw [LinearMap.mem_ker]
            change (subMk _ : H₀) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            obtain ⟨u, rfl⟩ := hv
            exact ⟨u, rfl⟩⟩
        left_inv := λ ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := λ ⟨_, _⟩ ↦ rfl
        map_add' := λ _ _ ↦ rfl
        map_smul' := λ c ⟨⟨v, hv⟩, hmem⟩ ↦ by
          ext
          rfl }
  have hrk1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, hker.finrank_eq] at hrk1
  have hrk2 := LinearMap.finrank_range_add_finrank_ker gK
  change dimK k (ranL gK) + dimK k K = _ at hrk2
  calc
    dimK k (res.obj H₀) +
        dimK k (ranL fK) + dimK k (ranL gK)
      = dimK k K + dimK k (ranL gK) := by
          rw [hrk1]
    _ = dimK k (ranL gK) + dimK k K := Nat.add_comm _ _
    _ = dimK k (res.obj S.X₂) := hrk2

lemma finrank_restrict_range_matrix
    {r m : ℕ} (M : Matrix (Fin r) (Fin m) (A k n)) :
    dimK k
      (ranL
        ((restrictA k n).map
          (ModuleCat.ofHom (X := ModuleCat.of (A k n) (Fin m → A k n))
            (Y := ModuleCat.of (A k n) (Fin r → A k n))
            (linM M))).hom) =
      dimK k (ranL ((linM M).restrictScalars k)) := by
  let e := (ranL ((linM M).restrictScalars k)).equivMapOfInjective
    (restrictFinEquiv k n r).toLinearMap (restrictFinEquiv k n r).injective
  refine (dimEq ?_).symm
  refine e.trans (LinearEquiv.ofEq _ _ ?_)
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_restrictScalars, ModuleCat.restrictScalars.map_apply]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨(restrictFinEquiv k n m) v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨linM M ((restrictFinEquiv k n m).symm v), ⟨_, rfl⟩, rfl⟩

lemma finrank_range_d0 (hn : 3 ≤ n) (a : k) :
    dimK k (ranL ((linM (diffM (k := k) (n := n) a 0)).restrictScalars k)) = n - 1 := by
  let M : Matrix (Fin 2) (Fin 1) (A k n) :=
    diffM (k := k) (n := n) a 0
  have hM : M = !![x k n; 0] := by
    simp [M, diffM]
  change dimK k (ranL ((linM M).restrictScalars k)) = n - 1
  rw [hM, ← finrank_range_mulXMap k hn]
  refine dimEq ?_
  refine
    { toFun := λ ⟨y, hy⟩ ↦ ⟨y 0, by
        obtain ⟨v, rfl⟩ := hy
        refine ⟨v 0, ?_⟩
        simp [mulXMap, linApply, mvProd, dotP]⟩
      invFun := λ ⟨u, hu⟩ ↦ ⟨![u, 0], by
        obtain ⟨t, rfl⟩ := hu
        refine ⟨λ _ ↦ t, ?_⟩
        ext i
        fin_cases i <;>
          simp [mulXMap, linApply, mvProd, dotP]⟩
      left_inv := λ ⟨y, hy⟩ ↦ by
        obtain ⟨v, rfl⟩ := hy
        ext i
        fin_cases i <;>
          simp [linApply, mvProd, dotP]
      right_inv := λ ⟨u, hu⟩ ↦ by ext; simp
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl }

lemma finrank_range_d4 (hn : 3 ≤ n) (a : k) :
    dimK k (ranL ((linM (diffM (k := k) (n := n) a 4)).restrictScalars k)) = n - 1 := by
  let M : Matrix (Fin 1) (Fin 2) (A k n) :=
    diffM (k := k) (n := n) a 4
  have hM : M = !![0, x k n] := by
    simp [M, diffM]
  change dimK k (ranL ((linM M).restrictScalars k)) = n - 1
  rw [hM, ← finrank_range_mulXMap k hn]
  refine dimEq ?_
  refine
    { toFun := λ ⟨y, hy⟩ ↦ ⟨y 0, by
        obtain ⟨v, rfl⟩ := hy
        refine ⟨v 1, ?_⟩
        simp [mulXMap, linApply, mvProd, dotP]⟩
      invFun := λ ⟨u, hu⟩ ↦ ⟨![u], by
        obtain ⟨t, rfl⟩ := hu
        refine ⟨![0, t], ?_⟩
        ext i
        fin_cases i
        simp [mulXMap, linApply, mvProd, dotP]⟩
      left_inv := λ ⟨y, hy⟩ ↦ by
        ext i
        fin_cases i
        rfl
      right_inv := λ ⟨u, hu⟩ ↦ by ext; simp
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl }

lemma finrank_range_fin2_prod
    (M : Matrix (Fin 2) (Fin 2) (A k n))
    (S₁ S₂ : Submodule k (A k n))
    (hmem : ∀ v : Fin 2 → A k n,
      mvProd M v 0 ∈ S₁ ∧ mvProd M v 1 ∈ S₂)
    (hsurj : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∃ v : Fin 2 → A k n,
      mvProd M v 0 = u₁ ∧ mvProd M v 1 = u₂) :
    dimK k (ranL ((linM M).restrictScalars k)) =
      dimK k S₁ + dimK k S₂ := by
  have : finD k (A k n) := finite_A k n
  rw [← Module.finrank_prod]
  refine dimEq ?_
  refine
    { toFun := λ ⟨y, hy⟩ ↦
        ⟨⟨y 0, by obtain ⟨v, rfl⟩ := hy; exact (hmem v).1⟩,
         ⟨y 1, by obtain ⟨v, rfl⟩ := hy; exact (hmem v).2⟩⟩
      invFun := λ ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦
        ⟨![u₁, u₂], by
          obtain ⟨v, hv₁, hv₂⟩ := hsurj u₁ hu₁ u₂ hu₂
          refine ⟨v, ?_⟩
          ext i
          fin_cases i
          · exact hv₁
          · exact hv₂⟩
      left_inv := λ ⟨y, hy⟩ ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := λ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp
      map_add' := λ _ _ ↦ rfl
      map_smul' := λ _ _ ↦ rfl }

lemma finrank_range_d1 (hn : 3 ≤ n) (a : k) :
    dimK k (ranL ((linM (diffM (k := k) (n := n) a 1)).restrictScalars k)) = n := by
  let M : Matrix (Fin 2) (Fin 2) (A k n) :=
    diffM (k := k) (n := n) a 1
  have hM : M = !![0, x k n; b k n, 0] := by
    simp [M, diffM]
  change dimK k (ranL ((linM M).restrictScalars k)) = n
  rw [hM]
  have h := finrank_range_fin2_prod !![0, x k n; b k n, 0]
    (ranL (mulXMap k n)) (ranL (mulBMap k n))
    (λ v ↦ by
      simp [mvProd, dotP, mulXMap, mulBMap])
    (λ u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, rfl⟩ := hu₂
      refine ⟨![t₂, t₁], ?_⟩
      simp [mvProd, dotP, mulXMap, mulBMap])
  rw [h, finrank_range_mulXMap k hn, finrank_range_mulBMap k hn]
  omega

lemma finrank_range_d2 (hn : 3 ≤ n) (a : k) :
    dimK k (ranL ((linM (diffM (k := k) (n := n) a 2)).restrictScalars k)) = 2 := by
  let M : Matrix (Fin 2) (Fin 2) (A k n) :=
    diffM (k := k) (n := n) a 2
  have hM : M = !![b k n, 0; b k n, b k n] := by
    simp [M, diffM]
  change dimK k (ranL ((linM M).restrictScalars k)) = 2
  rw [hM]
  have h := finrank_range_fin2_prod
    !![b k n, 0; b k n, b k n]
    (ranL (mulBMap k n)) (ranL (mulBMap k n))
    (λ v ↦ by
      constructor
      · refine ⟨v 0, ?_⟩
        simp [mvProd, dotP, mulBMap]
      · refine ⟨v 0 + v 1, ?_⟩
        simp [mvProd, dotP, mulBMap, mul_add])
    (λ u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, rfl⟩ := hu₂
      refine ⟨![t₁, t₂ - t₁], ?_⟩
      simp [mvProd, dotP, mulBMap, mul_sub])
  rw [h, finrank_range_mulBMap k hn]

lemma finrank_range_d3 (hn : 3 ≤ n) (a : k) :
    dimK k (ranL ((linM (diffM (k := k) (n := n) a 3)).restrictScalars k)) = n := by
  let M : Matrix (Fin 2) (Fin 2) (A k n) :=
    diffM (k := k) (n := n) a 3
  have hM : M = !![0, x k n; b k n,
      algM k (A k n) a * b k n] := by
    simp [M, diffM]
  change dimK k (ranL ((linM M).restrictScalars k)) = n
  rw [hM]
  have h := finrank_range_fin2_prod
    !![0, x k n; b k n,
      algM k (A k n) a * b k n]
    (ranL (mulXMap k n)) (ranL (mulBMap k n))
    (λ v ↦ by
      constructor
      · refine ⟨v 1, ?_⟩
        simp [mvProd, dotP, mulXMap]
      · refine ⟨v 0 + algM k (A k n) a * v 1, ?_⟩
        simp [mvProd, dotP, mulBMap]
        ring)
    (λ u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨t₁, rfl⟩ := hu₁
      obtain ⟨t₂, rfl⟩ := hu₂
      refine ⟨![t₂ - algM k (A k n) a * t₁, t₁], ?_⟩
      constructor
      · simp [mvProd, dotP, mulXMap]
      · simp [mvProd, dotP, mulBMap]
        ring)
  rw [h, finrank_range_mulXMap k hn, finrank_range_mulBMap k hn]
  omega

lemma P_d_succ (hn : 3 ≤ n) (a : k) (j : ℤ) :
    (P hn a).d j (j + 1) =
      ModuleCat.ofHom (linM (diffM (k := k) (n := n) a j)) := by
  dsimp only [P]
  exact CochainComplex.of_d _ _ j

lemma finrank_restrict_range_P_d (hn : 3 ≤ n) (a : k) (j : ℤ) :
    dimK k
      (ranL
        ((restrictA k n).map
          ((P hn a).d j (j + 1))).hom) =
      dimK k (ranL ((linM (diffM (k := k) (n := n) a j)).restrictScalars k)) := by
  rw [P_d_succ hn a j]
  exact finrank_restrict_range_matrix _

lemma finrank_homology_step (hn : 3 ≤ n) (a : k)
    (i j l : ℤ) (hi : i + 1 = j) (hl : j + 1 = l) :
    dimK k
        ((restrictA k n).obj
          ((P hn a).homology j)) +
      dimK k (ranL ((linM (diffM (k := k) (n := n) a i)).restrictScalars k)) +
      dimK k (ranL ((linM (diffM (k := k) (n := n) a j)).restrictScalars k)) =
      rkT j * n := by
  subst hi
  subst hl
  let res := restrictA k n
  have hsc : ((P hn a).sc (i + 1)) ≅
      ((P hn a).sc' i (i + 1) (i + 1 + 1)) :=
    (P hn a).isoSc' i (i + 1) (i + 1 + 1)
      ((shapeUp ℤ).prev_eq' (show (shapeUp ℤ).Rel i (i + 1) from rfl))
      ((shapeUp ℤ).next_eq' (show (shapeUp ℤ).Rel (i + 1) (i + 1 + 1) from rfl))
  have eH : res.obj ((P hn a).homology (i + 1)) ≃ₗ[k]
      res.obj ((P hn a).sc' i (i + 1) (i + 1 + 1)).homology :=
    (res.mapIso (ShortComplex.homologyMapIso hsc)).toLinearEquiv
  have hd := @finrank_homology_add_ranges k _ n
    ((P hn a).sc' i (i + 1) (i + 1 + 1))
    (finiteDimensional_X hn a i)
    (finiteDimensional_X hn a (i + 1))
    (finiteDimensional_X hn a (i + 1 + 1))
  have hf'' : dimK k
      (ranL (res.map ((P hn a).sc' i (i + 1) (i + 1 + 1)).f).hom) =
      dimK k (ranL (res.map ((P hn a).d i (i + 1))).hom) :=
    rfl
  have hg'' : dimK k
      (ranL (res.map ((P hn a).sc' i (i + 1) (i + 1 + 1)).g).hom) =
      dimK k (ranL (res.map ((P hn a).d (i + 1) (i + 1 + 1))).hom) :=
    rfl
  have hx2'' : dimK k
      (res.obj ((P hn a).sc' i (i + 1) (i + 1 + 1)).X₂) =
      dimK k (res.obj ((P hn a).X (i + 1))) :=
    rfl
  change dimK k (res.obj ((P hn a).sc' i (i + 1) (i + 1 + 1)).homology) +
      dimK k (ranL (res.map ((P hn a).sc' i (i + 1) (i + 1 + 1)).f).hom) +
      dimK k (ranL (res.map ((P hn a).sc' i (i + 1) (i + 1 + 1)).g).hom) =
      dimK k (res.obj ((P hn a).sc' i (i + 1) (i + 1 + 1)).X₂) at hd
  rw [hf'', hg'', hx2''] at hd
  dsimp only [res] at hd eH
  rw [finrank_restrict_range_P_d hn a i, finrank_restrict_range_P_d hn a (i + 1),
    finrank_X hn a (i + 1), ← eH.finrank_eq] at hd
  exact hd

lemma finrank_homology_eq (hn : 3 ≤ n) (a : k) (j : ℤ) :
    dimK k
        ((restrictA k n).obj
          ((P hn a).homology j)) =
      if j = 2 ∨ j = 3 then n - 2 else if 0 ≤ j ∧ j ≤ 5 then 1 else 0 := by
  let res := restrictA k n
  by_cases hj : 0 ≤ j ∧ j ≤ 5
  · have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs := finrank_homology_step hn a (-1) 0 1 (by omega) (by omega)
      have hm1 : diffM (k := k) (n := n) a (-1) = 0 := by
        simp [diffM]
      rw [hm1, map_zero, LinearMap.restrictScalars_zero, LinearMap.range_zero, finrank_bot,
        finrank_range_d0 hn a] at hs
      simp [rkT] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 0 1 2 (by omega) (by omega)
      rw [finrank_range_d0 hn a, finrank_range_d1 hn a] at hs
      simp [rkT] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 1 2 3 (by omega) (by omega)
      rw [finrank_range_d1 hn a, finrank_range_d2 hn a] at hs
      simp [rkT] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 2 3 4 (by omega) (by omega)
      rw [finrank_range_d2 hn a, finrank_range_d3 hn a] at hs
      simp [rkT] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 3 4 5 (by omega) (by omega)
      rw [finrank_range_d3 hn a, finrank_range_d4 hn a] at hs
      simp [rkT] at hs ⊢
      omega
    · have hs := finrank_homology_step hn a 4 5 6 (by omega) (by omega)
      have h5 : diffM (k := k) (n := n) a 5 = 0 := by
        simp [diffM]
      rw [h5, map_zero, LinearMap.restrictScalars_zero, LinearMap.range_zero, finrank_bot,
        finrank_range_d4 hn a] at hs
      simp [rkT] at hs ⊢
      omega
  · have hzero : IsZero ((P hn a).X j) := isZero_X hn a j (by omega)
    have hsubX : Subsingleton ((P hn a).X j) :=
      ModuleCat.subsingleton_of_isZero hzero
    have hsubK : Subsingleton (LinearMap.ker ((P hn a).sc j).g.hom) :=
      ⟨λ x y ↦ Subtype.ext (hsubX.elim x.1 y.1)⟩
    have hsubH : Subsingleton (res.obj ((P hn a).sc j).moduleCatLeftHomologyData.H) :=
      ⟨λ x y ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H vx =>
          induction y using Submodule.Quotient.induction_on with
          | H vy =>
            have hv : vx = vy := hsubK.elim vx vy
            subst hv
            rfl⟩
    have eH : res.obj ((P hn a).homology j) ≃ₗ[k]
        res.obj ((P hn a).sc j).moduleCatLeftHomologyData.H :=
      (res.mapIso ((P hn a).sc j).moduleCatHomologyIso).toLinearEquiv
    rw [eH.finrank_eq]
    have : Subsingleton (res.obj ((P hn a).sc j).moduleCatLeftHomologyData.H) :=
      hsubH
    rw [Module.finrank_zero_of_subsingleton]
    split_ifs <;> omega

end

section

def idx0 {j : ℤ} (h : 0 < rkT j := by decide) :
    Fin (rkT j) := ⟨0, h⟩

def idx1 {j : ℤ} (h : 1 < rkT j := by decide) :
    Fin (rkT j) := ⟨1, h⟩

variable {k : Type u} [Field k] {n : ℕ}

lemma isKProjective_P (hn : 3 ≤ n) (a : k) :
    (P hn a).IsKProjective := by
  have : (P hn a).IsStrictlyLE 5 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact isZero_X hn a i (Or.inr hi)
  have : ∀ j : ℤ, Projective ((P hn a).X j) := λ j ↦
    ModuleCat.projective_of_free (Pi.basisFun (A k n) (Fin (rkT j)))
  exact CochainComplex.isKProjective_of_projective _ 5

lemma lift_derived_mor (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))]
    (α β : k)
    (φ : Q.obj (P hn α) ⟶
      Q.obj (P hn β)) :
    ∃ f : P hn α ⟶ P hn β,
      Q.map f = φ := by
  let C := ModuleCat.{u} (A k n)
  have : (P hn α).IsKProjective := isKProjective_P hn α
  let K := P hn α
  let L := P hn β
  let ψ : DerivedCategory.Qh.obj ((hQuot C (.up ℤ)).obj K) ⟶
      DerivedCategory.Qh.obj ((hQuot C (.up ℤ)).obj L) :=
    (quotIso C).hom.app K ≫ φ ≫
      (quotIso C).inv.app L
  obtain ⟨fh, hfh⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K _).surjective ψ
  obtain ⟨f, rfl⟩ := (hQuot C (.up ℤ)).map_surjective fh
  have hnat : ((quotIso C).hom.app K ≫ Q.map f) =
      DerivedCategory.Qh.map ((hQuot C (.up ℤ)).map f) ≫
        (quotIso C).hom.app L :=
    ((quotIso C).hom.naturality f).symm
  have hq : Q.map f = φ := by
    rw [← cancel_epi ((quotIso C).hom.app K), hnat, hfh]
    simp [ψ, L, Category.assoc]
  exact ⟨f, hq⟩

lemma homotopy_of_Q_map_eq (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))]
    (α β : k) {f g : P hn α ⟶ P hn β}
    (h : Q.map f = Q.map g) :
    Nonempty (Homotopy f g) := by
  let C := ModuleCat.{u} (A k n)
  have : (P hn α).IsKProjective := isKProjective_P hn α
  have hQh : DerivedCategory.Qh.map ((hQuot C (.up ℤ)).map f) =
      DerivedCategory.Qh.map ((hQuot C (.up ℤ)).map g) := by
    rw [← cancel_mono ((quotIso C).hom.app (P hn β))]
    simp [h]
  have hq := (CochainComplex.IsKProjective.Qh_map_bijective (P hn α) _).injective hQh
  exact ⟨HomotopyCategory.homotopyOfEq _ _ hq⟩

def augScalar (hn : 3 ≤ n)
    {α β : k} (f : P hn α ⟶ P hn β) : k :=
  aug k hn ((f.f 0 (λ _ ↦ 1)) idx0)

lemma augScalar_id (hn : 3 ≤ n) (a : k) :
    augScalar hn (𝟙 (P hn a)) = 1 := by
  unfold augScalar
  let v0 : (P hn a).X 0 := λ _ ↦ 1
  change aug k hn (((𝟙 ((P hn a).X 0)) v0) idx0) = 1
  rw [ModuleCat.id_apply]
  simp [v0]

lemma augScalar_zero (hn : 3 ≤ n) (α β : k) :
    augScalar hn (0 : P hn α ⟶ P hn β) = 0 := by
  unfold augScalar
  let v0 : (P hn α).X 0 := λ _ ↦ 1
  change aug k hn (((0 : (P hn α).X 0 ⟶
    (P hn β).X 0) v0) idx0) = 0
  simp
  exact map_zero (aug k hn)

lemma augScalar_comp (hn : 3 ≤ n)
    {α β γ : k}
    (f : P hn α ⟶ P hn β)
    (g : P hn β ⟶ P hn γ) :
    augScalar hn (f ≫ g) = augScalar hn f * augScalar hn g := by
  unfold augScalar
  let v0 : (P hn α).X 0 := λ _ ↦ 1
  let v0' : (P hn β).X 0 := λ _ ↦ 1
  have hv : f.f 0 v0 = ((f.f 0 v0) idx0) • v0' := by
    funext i
    have hi : (i : ℕ) = 0 := by
      have := i.isLt
      simp only [rkT] at this
      dsimp at this
      omega
    have hidx : i = idx0 := Fin.ext hi
    rw [hidx]
    change (f.f 0 v0) idx0 = (f.f 0 v0) idx0 * v0' idx0
    simp [v0']
  change aug k hn ((g.f 0 (f.f 0 v0)) idx0) = aug k hn ((f.f 0 v0) idx0) * aug k hn ((g.f 0 v0') idx0)
  conv_lhs => rw [hv, map_smul]
  have hsm : ((f.f 0 v0 idx0 • g.f 0 v0') :
      Fin (rkT 0) → A k n) idx0 =
      f.f 0 v0 idx0 * g.f 0 v0' idx0 := rfl
  rw [hsm, map_mul]

lemma augScalar_eq_of_homotopy (hn : 3 ≤ n)
    {α β : k} {f g : P hn α ⟶ P hn β}
    (h : Homotopy f g) :
    augScalar hn f = augScalar hn g := by
  unfold augScalar
  have hcomm := h.comm 0
  have h1 : dNext (0 : ℤ) h.hom =
      (P hn α).d 0 1 ≫ h.hom 1 0 :=
    dNext_eq h.hom (show (shapeUp ℤ).Rel 0 1 from rfl)
  have h2 : prevD (0 : ℤ) h.hom =
      h.hom 0 (-1) ≫ (P hn β).d (-1) 0 :=
    prevD_eq h.hom (show (shapeUp ℤ).Rel (-1) 0 from rfl)
  have hd0 : (P hn α).d 0 1 =
      ModuleCat.ofHom (linM (diffM (k := k) (n := n) α 0)) :=
    P_d_succ hn α 0
  have hdneg : (P hn β).d (-1) 0 = 0 := by
    dsimp only [P]
    simp [CochainComplex.of.d, diffM]
    rfl
  have hf0 : f.f 0 = ((P hn α).d 0 1 ≫ h.hom 1 0) + g.f 0 := by
    rw [hcomm, h1, h2, hdneg, comp_zero, add_zero]
  have happ := congrArg (λ (m : (P hn α).X 0 ⟶ (P hn β).X 0) =>
    (m (λ _ ↦ 1)) idx0) hf0
  change (f.f 0 (λ _ ↦ 1)) idx0 =
    ((h.hom 1 0) (((P hn α).d 0 1) (λ _ ↦ 1))) idx0 +
      (g.f 0 (λ _ ↦ 1)) idx0 at happ
  let e1 : (P hn α).X 1 := ![1, 0]
  have hv : ((P hn α).d 0 1) (λ _ ↦ 1) =
      x k n • e1 := by
    rw [hd0]
    funext i
    change (linM (diffM (k := k) (n := n) α 0)
      (λ _ ↦ 1)) i = _
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have := i.isLt
      simp only [rkT] at this
      dsimp at this
      omega
    rcases hi with hi0 | hi1
    · have : i = idx0 := Fin.ext hi0
      rw [this]
      change (linM (diffM (k := k) (n := n) α 0)
        (λ _ ↦ 1)) idx0 = x k n * 1
      simp [idx0, diffM, linApply, mvProd,
        dotP]
    · have : i = idx1 := Fin.ext hi1
      rw [this]
      change (linM (diffM (k := k) (n := n) α 0)
        (λ _ ↦ 1)) idx1 = x k n * 0
      simp [idx1, diffM, linApply, mvProd,
        dotP]
  rw [hv, map_smul] at happ
  have hsm : ((x k n • (h.hom 1 0) e1) :
      Fin (rkT 0) → A k n) idx0 =
      x k n * ((h.hom 1 0) e1) idx0 := rfl
  rw [hsm] at happ
  rw [happ, map_add, map_mul, aug_x, zero_mul, zero_add]

def basisVec {A : Type*} [Ring A] (r : ℕ) (l : Fin r) : Fin r → A :=
  λ t ↦ if l = t then 1 else 0

def matOf (hn : 3 ≤ n)
    {α β : k} (f : P hn α ⟶ P hn β) (j : ℤ) :
    Matrix (Fin (rkT j)) (Fin (rkT j))
      (A k n) :=
  Matrix.of λ i l ↦ ((f.f j).hom (basisVec (rkT j) l)) i

lemma matOf_id (hn : 3 ≤ n) (a : k) (j : ℤ) :
    matOf hn (𝟙 (P hn a)) j = 1 := by
  ext i l
  change basisVec (rkT j) l i = (1 : Matrix _ _ _) i l
  simp [basisVec, Matrix.one_apply, eq_comm]

lemma matOf_comp (hn : 3 ≤ n) {α β γ : k}
    (f : P hn α ⟶ P hn β)
    (g : P hn β ⟶ P hn γ) (j : ℤ) :
    matOf hn (f ≫ g) j = matOf hn g j * matOf hn f j := by
  ext i l
  let fL : (Fin (rkT j) → A k n) →ₗ[A k n]
      (Fin (rkT j) → A k n) := (f.f j).hom
  let gL : (Fin (rkT j) → A k n) →ₗ[A k n]
      (Fin (rkT j) → A k n) := (g.f j).hom
  change gL (fL (basisVec (rkT j) l)) i =
    (matOf hn g j * matOf hn f j) i l
  have hpi := cgF (LinearMap.pi_apply_eq_sum_univ gL (fL (basisVec (rkT j) l))) i
  rw [hpi, Finset.sum_apply]
  simp only [matOf, prodAt, Matrix.of_apply]
  refine Finset.sum_congr rfl λ m _ ↦ ?_
  change fL (basisVec _ l) m * gL (basisVec _ m) i = gL (basisVec _ m) i * fL (basisVec _ l) m
  exact mul_comm _ _

lemma hom_eq_zero_of_matOf_eq_zero (hn : 3 ≤ n) {a : k}
    {f : P hn a ⟶ P hn a} {j : ℤ}
    (h : matOf hn f j = 0) :
    f.f j = 0 := by
  apply ModuleCat.hom_ext
  let fL : (Fin (rkT j) → A k n) →ₗ[A k n]
      (Fin (rkT j) → A k n) := (f.f j).hom
  change fL = 0
  apply LinearMap.ext
  intro v
  funext i
  rw [LinearMap.pi_apply_eq_sum_univ fL v, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  have hl : fL (basisVec (rkT j) l) i = 0 :=
    cgF (cgF h i) l
  change v l * fL (basisVec (rkT j) l) i = 0
  rw [hl, mul_zero]

lemma matOf_comm (hn : 3 ≤ n)
    {α β : k} (f : P hn α ⟶ P hn β) (j : ℤ) :
    diffM (k := k) (n := n) β j * matOf hn f j =
      matOf hn f (j + 1) * diffM (k := k) (n := n) α j := by
  have hc := f.comm j (j + 1)
  rw [P_d_succ hn α j, P_d_succ hn β j] at hc
  ext i l
  let fL : (Fin (rkT j) → A k n) →ₗ[A k n]
      (Fin (rkT j) → A k n) := (f.f j).hom
  let fL' : (Fin (rkT (j + 1)) → A k n) →ₗ[A k n]
      (Fin (rkT (j + 1)) → A k n) := (f.f (j + 1)).hom
  let dα : (Fin (rkT j) → A k n) →ₗ[A k n]
      (Fin (rkT (j + 1)) → A k n) :=
    linM (diffM (k := k) (n := n) α j)
  let dβ : (Fin (rkT j) → A k n) →ₗ[A k n]
      (Fin (rkT (j + 1)) → A k n) :=
    linM (diffM (k := k) (n := n) β j)
  have hfc : dβ (fL (basisVec (rkT j) l)) i =
      fL' (dα (basisVec (rkT j) l)) i := by
    have hcomp := congrArg (λ (m : (P hn α).X j ⟶
        (P hn β).X (j + 1)) =>
      (m.hom (basisVec (rkT j) l)) i) hc
    exact hcomp
  have hL : (diffM (k := k) (n := n) β j * matOf hn f j) i l =
      dβ (fL (basisVec (rkT j) l)) i := by
    simp [matOf, dβ, fL, prodAt, linApply, mvProd, dotP]
    rfl
  have hR : (matOf hn f (j + 1) * diffM (k := k) (n := n) α j) i l =
      fL' (dα (basisVec (rkT j) l)) i := by
    have hvec : dα (basisVec (rkT j) l) =
        λ m ↦ diffM (k := k) (n := n) α j m l := by
      funext m
      simp [dα, linApply, mvProd, dotP, basisVec]
    have hpi := cgF (LinearMap.pi_apply_eq_sum_univ fL'
      (dα (basisVec (rkT j) l))) i
    rw [hpi, Finset.sum_apply, hvec]
    simp only [matOf, prodAt, Matrix.of_apply]
    refine Finset.sum_congr rfl λ m _ ↦ ?_
    change fL' (basisVec _ m) i * diffM α j m l =
      diffM α j m l * fL' (basisVec _ m) i
    exact mul_comm _ _
  rw [hL, hR, hfc]

lemma matrix_chase (hn : 3 ≤ n)
    {α β : k} (f : P hn α ⟶ P hn β) :
    let c := augScalar hn f
    (aug k hn (matOf hn f 0 idx0 idx0) = c) ∧
    (aug k hn (matOf hn f 1 idx0 idx0) = c ∧ aug k hn (matOf hn f 1 idx1 idx0) = 0 ∧
      aug k hn (matOf hn f 1 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 2 idx0 idx0) = c ∧ aug k hn (matOf hn f 2 idx0 idx1) = 0 ∧
      aug k hn (matOf hn f 2 idx1 idx0) = 0 ∧ aug k hn (matOf hn f 2 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 3 idx0 idx0) = c ∧ aug k hn (matOf hn f 3 idx0 idx1) = 0 ∧
      aug k hn (matOf hn f 3 idx1 idx0) = 0 ∧ aug k hn (matOf hn f 3 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 4 idx0 idx0) = c ∧ aug k hn (matOf hn f 4 idx1 idx0) = 0 ∧
      aug k hn (matOf hn f 4 idx1 idx1) = c) ∧
    (aug k hn (matOf hn f 5 idx0 idx0) = c) ∧
    (β * c = α * c) := by
  let M0 : Matrix (Fin 1) (Fin 1) (A k n) := matOf hn f 0
  let M1 : Matrix (Fin 2) (Fin 2) (A k n) := matOf hn f 1
  let M2 : Matrix (Fin 2) (Fin 2) (A k n) := matOf hn f 2
  let M3 : Matrix (Fin 2) (Fin 2) (A k n) := matOf hn f 3
  let M4 : Matrix (Fin 2) (Fin 2) (A k n) := matOf hn f 4
  let M5 : Matrix (Fin 1) (Fin 1) (A k n) := matOf hn f 5
  have hc0 : aug k hn (M0 0 0) = augScalar hn f := by
    change aug k hn (((f.f 0).hom (basisVec 1 0)) (0 : Fin 1)) =
      aug k hn ((f.f 0 (λ _ ↦ 1)) idx0)
    have h1 : (basisVec 1 (0 : Fin 1) : Fin 1 → A k n) = λ _ ↦ 1 := by
      ext i; fin_cases i; simp [basisVec]
    rw [h1]
    rfl
  let D0 (t : k) : Matrix (Fin 2) (Fin 1) (A k n) := diffM t 0
  let D1 (t : k) : Matrix (Fin 2) (Fin 2) (A k n) := diffM t 1
  let D2 (t : k) : Matrix (Fin 2) (Fin 2) (A k n) := diffM t 2
  let D3 (t : k) : Matrix (Fin 2) (Fin 2) (A k n) := diffM t 3
  let D4 (t : k) : Matrix (Fin 1) (Fin 2) (A k n) := diffM t 4
  have e0 : D0 β * M0 = M1 * D0 α := matOf_comm hn f 0
  have e1 : D1 β * M1 = M2 * D1 α := matOf_comm hn f 1
  have e2 : D2 β * M2 = M3 * D2 α := matOf_comm hn f 2
  have e3 : D3 β * M3 = M4 * D3 α := matOf_comm hn f 3
  have e4 : D4 β * M4 = M5 * D4 α := matOf_comm hn f 4
  have coeffOne {u v : A k n} (h : u = v) := congrArg (λ z ↦ (basisA k n).repr z ⟨1, by omega⟩) h
  have coeffLast {u v : A k n} (h : u = v) := congrArg (λ z ↦ (basisA k n).repr z ⟨n - 1, by omega⟩) h
  have e0_00 := cgF (cgF e0 0) 0
  have e0_10 := cgF (cgF e0 1) 0
  simp [D0, diffM, prodAt] at e0_00 e0_10
  have h_M1_10_x : x k n * M1 1 0 = 0 := by
    rw [mul_comm]; exact e0_10.symm
  have x_cancel {u v : A k n} (h : x k n * u = v * x k n) :
      aug k hn v = aug k hn u := by
    have hx : x k n * (v - u) = 0 := by rw [mul_sub, mul_comm _ v, ← h, sub_self]
    have ha := aug_eq_zero_of_mul_x_eq_zero hn hx
    rwa [map_sub, sub_eq_zero] at ha
  have ha_M1_00 := (x_cancel e0_00).trans hc0
  have ha_M1_10 : aug k hn (M1 1 0) = 0 :=
    aug_eq_zero_of_mul_x_eq_zero hn h_M1_10_x
  have e1_00 := cgF (cgF e1 0) 0
  have e1_01 := cgF (cgF e1 0) 1
  have e1_10 := cgF (cgF e1 1) 0
  have e1_11 := cgF (cgF e1 1) 1
  simp [D1, diffM, prodAt, Fin.sum_univ_two] at e1_00 e1_01 e1_10 e1_11
  have ha_M2_01 : aug k hn (M2 0 1) = 0 := by
    have hb : b k n * M2 0 1 = 0 := by
      rw [mul_comm, ← e1_00, h_M1_10_x]
    have hr := coeffLast hb
    simpa [repr_last_mul_b hn] using hr
  have ha_M2_00_M1_11 := x_cancel e1_01
  have ha_M2_11 : aug k hn (M2 1 1) = augScalar hn f := by
    have hr := coeffLast e1_10
    rw [mul_comm (M2 1 1), repr_last_mul_b hn, repr_last_mul_b hn, ha_M1_00] at hr
    exact hr.symm
  have ha_M2_10 : aug k hn (M2 1 0) = 0 := by
    have hr := coeffOne e1_11
    rw [mul_comm (M2 1 0), repr_one_mul_b hn, repr_one_mul_x hn] at hr
    exact hr.symm
  have e2_00 := cgF (cgF e2 0) 0
  have e2_01 := cgF (cgF e2 0) 1
  have e2_10 := cgF (cgF e2 1) 0
  have e2_11 := cgF (cgF e2 1) 1
  simp [D2, diffM, prodAt, Fin.sum_univ_two] at e2_00 e2_01 e2_10 e2_11
  rw [← add_mul] at e2_00
  rw [← mul_add, ← add_mul] at e2_10
  rw [← mul_add] at e2_11
  have ha_M3_01 : aug k hn (M3 0 1) = 0 := by
    have hr := coeffLast e2_01
    rw [mul_comm (M3 0 1), repr_last_mul_b hn, repr_last_mul_b hn, ha_M2_01] at hr
    exact hr.symm
  have ha_M3_00 : aug k hn (M3 0 0) = aug k hn (M2 0 0) := by
    have hr := coeffLast e2_00
    rw [mul_comm (M3 0 0 + M3 0 1), repr_last_mul_b hn, repr_last_mul_b hn, map_add,
      ha_M3_01, add_zero] at hr
    exact hr.symm
  have ha_M3_11 : aug k hn (M3 1 1) = augScalar hn f := by
    have hr := coeffLast e2_11
    rw [mul_comm (M3 1 1), repr_last_mul_b hn, repr_last_mul_b hn, map_add, ha_M2_01,
      ha_M2_11, zero_add] at hr
    exact hr.symm
  have ha_M3_10 : aug k hn (M3 1 0) + augScalar hn f = aug k hn (M2 0 0) := by
    have hr := coeffLast e2_10
    rw [mul_comm (M3 1 0 + M3 1 1), repr_last_mul_b hn, repr_last_mul_b hn, map_add, map_add,
      ha_M2_10, ha_M3_11, add_zero] at hr
    exact hr.symm
  have e3_00 := cgF (cgF e3 0) 0
  have e3_01 := cgF (cgF e3 0) 1
  have e3_10 := cgF (cgF e3 1) 0
  have e3_11 := cgF (cgF e3 1) 1
  simp [-AdjoinRoot.algebraMap_eq, D3, diffM, prodAt, Fin.sum_univ_two] at e3_00 e3_01 e3_10 e3_11
  have ha_M3_10_zero : aug k hn (M3 1 0) = 0 := by
    have hr := coeffOne e3_00
    rw [repr_one_mul_x hn, mul_comm (M4 0 1), repr_one_mul_b hn] at hr
    exact hr
  have ha_M2_00 : aug k hn (M2 0 0) = augScalar hn f := by
    rw [← ha_M3_10, ha_M3_10_zero, zero_add]
  have ha_M1_11 : aug k hn (M1 1 1) = augScalar hn f := by
    rw [← ha_M2_00_M1_11, ha_M2_00]
  have ha_M3_00' : aug k hn (M3 0 0) = augScalar hn f := by
    rw [ha_M3_00, ha_M2_00]
  have ha_M4_00 : aug k hn (M4 0 0) = augScalar hn f := by
    have hr := coeffOne e3_01
    rw [map_add, sumAt, repr_one_mul_x hn, mul_comm (M4 0 0), repr_one_mul_x hn,
      show M4 0 1 * (algM k (A k n) α * b k n) =
        b k n * (M4 0 1 * algM k (A k n) α) by ring,
      repr_one_mul_b hn, add_zero, ha_M3_11] at hr
    exact hr.symm
  have ha_M4_11 : aug k hn (M4 1 1) = augScalar hn f := by
    have hr := coeffLast e3_10
    rw [map_add, sumAt, repr_last_mul_b hn,
      show (algM k (A k n) β * b k n) * M3 1 0 =
        b k n * (algM k (A k n) β * M3 1 0) by ring,
      repr_last_mul_b hn, map_mul, ha_M3_10_zero, mul_zero, add_zero,
      mul_comm (M4 1 1), repr_last_mul_b hn, ha_M3_00'] at hr
    exact hr.symm
  have ha_M4_10 : aug k hn (M4 1 0) = 0 := by
    have hr := coeffOne e3_11
    rw [map_add, map_add, sumAt, sumAt, repr_one_mul_b hn,
      show (algM k (A k n) β * b k n) * M3 1 1 =
        b k n * (algM k (A k n) β * M3 1 1) by ring,
      repr_one_mul_b hn, zero_add,
      mul_comm (M4 1 0), repr_one_mul_x hn,
      show M4 1 1 * (algM k (A k n) α * b k n) =
        b k n * (M4 1 1 * algM k (A k n) α) by ring,
      repr_one_mul_b hn, add_zero] at hr
    exact hr.symm
  have e4_00 := cgF (cgF e4 0) 0
  have e4_01 := cgF (cgF e4 0) 1
  simp [D4, diffM, prodAt, Fin.sum_univ_two] at e4_00 e4_01
  have ha_M5_00 := (x_cancel e4_01).trans ha_M4_11
  have hscalar : β * augScalar hn f = α * augScalar hn f := by
    have hr := coeffLast e3_11
    rw [map_add, map_add, sumAt, sumAt, repr_last_mul_b hn,
      ha_M3_01, zero_add,
      show (algM k (A k n) β * b k n) * M3 1 1 =
        b k n * (algM k (A k n) β * M3 1 1) by ring,
      repr_last_mul_b hn, map_mul, aug_algebraMap, ha_M3_11,
      mul_comm (M4 1 0), repr_last_mul_x hn,
      repr_pred_last_eq_zero_of_mul_x_eq_zero hn e4_00, zero_add,
      show M4 1 1 * (algM k (A k n) α * b k n) =
        b k n * (M4 1 1 * algM k (A k n) α) by ring,
      repr_last_mul_b hn, map_mul, aug_algebraMap, ha_M4_11, mul_comm _ α] at hr
    exact hr
  exact ⟨hc0, ⟨ha_M1_00, ha_M1_10, ha_M1_11⟩,
    ⟨ha_M2_00, ha_M2_01, ha_M2_10, ha_M2_11⟩,
    ⟨ha_M3_00', ha_M3_01, ha_M3_10_zero, ha_M3_11⟩,
    ⟨ha_M4_00, ha_M4_10, ha_M4_11⟩, ha_M5_00, hscalar⟩

end

section

variable {k : Type u} [Field k] {n : ℕ}

lemma pairwise_non_iso (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))] :
    Pairwise (λ α β : k =>
      ¬ Nonempty (Q.obj (P hn α) ≅
        Q.obj (P hn β))) := by
  intro α β hne ⟨iso⟩
  obtain ⟨f, hf⟩ := lift_derived_mor hn α β iso.hom
  obtain ⟨g, hg⟩ := lift_derived_mor hn β α iso.inv
  have hfg : Q.map (f ≫ g) = Q.map (𝟙 (P hn α)) := by
    simp [hf, hg]
  obtain ⟨h⟩ := homotopy_of_Q_map_eq hn α α hfg
  have h1 := augScalar_eq_of_homotopy hn h
  rw [augScalar_comp, augScalar_id] at h1
  have hcf : augScalar hn f ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hsc := (matrix_chase hn f).2.2.2.2.2.2
  exact hne (mul_right_cancel₀ hcf hsc.symm)

def compPow {C : Type*} [Category* C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | m + 1 => compPow f m ≫ f

lemma compPow_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X : C} (f : X ⟶ X) (m : ℕ) :
    F.map (compPow f m) = compPow (F.map f) m := by
  induction m with
  | zero => simp [compPow]
  | succ m ih => simp [compPow, ih]

lemma compPow_idem {C : Type*} [Category* C] {X : C} (e : X ⟶ X)
    (he : (e ≫ e) = e) {m : ℕ} (hm : 1 ≤ m) :
    compPow e m = e := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [compPow]
    | succ m =>
      rw [compPow, ih (by omega), he]

lemma matOf_compPow (hn : 3 ≤ n) {a : k}
    (f : P hn a ⟶ P hn a) (j : ℤ) (m : ℕ) :
    matOf hn (compPow f m) j = (matOf hn f j) ^ m := by
  induction m with
  | zero =>
    exact matOf_id hn a j
  | succ m ih =>
    rw [compPow, matOf_comp, ih, pow_succ']

lemma matrix_pow_n_eq_zero_of_aug (hn : 3 ≤ n)
    {r : ℕ} (M : Matrix (Fin r) (Fin r) (A k n))
    (hM : ∀ i l, aug k hn (M i l) = 0) :
    M ^ n = 0 := by
  have hfac : ∃ N : Matrix (Fin r) (Fin r) (A k n),
      M = x k n • N := by
    choose N hN using λ i l ↦ exists_x_mul_of_aug_eq_zero hn (hM i l)
    refine ⟨Matrix.of N, ?_⟩
    ext i l
    exact (hN i l).symm
  obtain ⟨N, rfl⟩ := hfac
  rw [smul_pow, x_pow_n_eq_zero, zero_smul]

lemma end_eq_zero_of_idem_of_augScalar_zero (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))]
    (a : k) (e : Q.obj (P hn a) ⟶
      Q.obj (P hn a))
    (he : (e ≫ e) = e)
    (f : P hn a ⟶ P hn a)
    (hf : Q.map f = e)
    (hc : augScalar hn f = 0) :
    e = 0 := by
  have hcomp : compPow f (2 * n) = 0 := by
    apply HomologicalComplex.Hom.ext
    funext j
    by_cases hj : 0 ≤ j ∧ j ≤ 5
    · apply hom_eq_zero_of_matOf_eq_zero hn
      rw [matOf_compPow]
      have hchase := matrix_chase hn f
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : (matOf hn f 0) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          fin_cases i; fin_cases l
          have h00 := hchase.1
          rw [hc] at h00
          exact h00
        rw [show 2 * n = n + n by omega, pow_add, h0, zero_mul]
      · let M1 : Matrix (Fin 2) (Fin 2) (A k n) := matOf hn f 1
        have h1 : (M1 ^ 2) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.1
          rw [hc] at ha
          have ha00 : aug k hn (M1 0 0) = 0 := ha.1
          have ha10 : aug k hn (M1 1 0) = 0 := ha.2.1
          have ha11 : aug k hn (M1 1 1) = 0 := ha.2.2
          fin_cases i <;> fin_cases l <;>
            simp [pow_two, prodAt, ha00, ha10, ha11]
        rw [pow_mul]
        exact h1
      · have h2 : (matOf hn f 2) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.2.1
          rw [hc] at ha
          fin_cases i <;> fin_cases l
          · exact ha.1
          · exact ha.2.1
          · exact ha.2.2.1
          · exact ha.2.2.2
        rw [show 2 * n = n + n by omega, pow_add, h2, zero_mul]
      · have h3 : (matOf hn f 3) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.2.2.1
          rw [hc] at ha
          fin_cases i <;> fin_cases l
          · exact ha.1
          · exact ha.2.1
          · exact ha.2.2.1
          · exact ha.2.2.2
        rw [show 2 * n = n + n by omega, pow_add, h3, zero_mul]
      · let M4 : Matrix (Fin 2) (Fin 2) (A k n) := matOf hn f 4
        have h4 : (M4 ^ 2) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          have ha := hchase.2.2.2.2.1
          rw [hc] at ha
          have ha00 : aug k hn (M4 0 0) = 0 := ha.1
          have ha10 : aug k hn (M4 1 0) = 0 := ha.2.1
          have ha11 : aug k hn (M4 1 1) = 0 := ha.2.2
          fin_cases i <;> fin_cases l <;>
            simp [pow_two, prodAt, ha00, ha10, ha11]
        rw [pow_mul]
        exact h4
      · have h5 : (matOf hn f 5) ^ n = 0 := by
          apply matrix_pow_n_eq_zero_of_aug hn
          intro i l
          fin_cases i; fin_cases l
          have h55 := hchase.2.2.2.2.2.1
          rw [hc] at h55
          exact h55
        rw [show 2 * n = n + n by omega, pow_add, h5, zero_mul]
    · have hz := isZero_X hn a j (by omega)
      exact hz.eq_of_src _ _
  calc
    e = compPow e (2 * n) := (compPow_idem e he (by omega)).symm
    _ = Q.map (compPow f (2 * n)) := by rw [← hf, compPow_map]
    _ = Q.map 0 := by rw [hcomp]
    _ = 0 := by simp

lemma indecomposable_P (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))] (a : k) :
    Indecomposable (Q.obj (P hn a)) := by
  refine ⟨?_, ?_⟩
  · intro hz
    have hid : Q.map (𝟙 (P hn a)) =
        Q.map (0 : P hn a ⟶ P hn a) := by
      simpa using hz.eq_of_src _ _
    obtain ⟨h⟩ := homotopy_of_Q_map_eq hn a a hid
    have h1 := augScalar_eq_of_homotopy hn h
    rw [augScalar_id, augScalar_zero] at h1
    exact one_ne_zero h1
  · intro Y Z iso
    let X := Q.obj (P hn a)
    let e : X ⟶ X := iso.hom ≫ biprod.fst ≫ biprod.inl ≫ iso.inv
    have he : (e ≫ e) = e := by
      simp [e, Category.assoc]
    obtain ⟨f, hf⟩ := lift_derived_mor hn a a e
    have hff : Q.map (f ≫ f) = Q.map f := by
      simp [hf, he]
    obtain ⟨h⟩ := homotopy_of_Q_map_eq hn a a hff
    have hidem : augScalar hn f * augScalar hn f = augScalar hn f := by
      rw [← augScalar_comp, augScalar_eq_of_homotopy hn h]
    have h01 : augScalar hn f = 0 ∨ augScalar hn f = 1 := by
      have : augScalar hn f * (augScalar hn f - 1) = 0 := by
        rw [mul_sub, mul_one, hidem, sub_self]
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with hc0 | hc1
    · left
      have he0 : e = 0 := end_eq_zero_of_idem_of_augScalar_zero hn a e he f hf hc0
      have hfst : ((biprod.fst : Y ⊞ Z ⟶ Y) ≫ (biprod.inl : Y ⟶ Y ⊞ Z)) = 0 := by
        have := congrArg (λ p : X ⟶ X => iso.inv ≫ p ≫ iso.hom) he0
        simpa [e, Category.assoc] using this
      have hidY : (𝟙 Y : Y ⟶ Y) = 0 := by
        have h := congrArg (λ p : Y ⊞ Z ⟶ Y ⊞ Z ↦ (biprod.inl : Y ⟶ Y ⊞ Z) ≫ p ≫ biprod.fst) hfst
        simpa [← Category.assoc] using h
      exact (Limits.IsZero.iff_id_eq_zero Y).mpr hidY
    · right
      let e' : X ⟶ X := 𝟙 X - e
      have he' : (e' ≫ e') = e' := by
        simp [e', Preadditive.sub_comp, Preadditive.comp_sub, he]
      let f' : P hn a ⟶ P hn a :=
        𝟙 (P hn a) - f
      have hf' : Q.map f' = e' := by
        change Q.map (𝟙 (P hn a) - f) = 𝟙 X - e
        rw [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, hf]
      have hc' : augScalar hn f' = 0 := by
        unfold augScalar
        change aug k hn (((𝟙 ((P hn a).X 0) - f.f 0) (λ _ ↦ 1)) idx0) = 0
        have hsub : (((𝟙 ((P hn a).X 0) - f.f 0) (λ _ ↦ 1)) idx0) =
            1 - ((f.f 0 (λ _ ↦ 1)) idx0) := rfl
        rw [hsub, map_sub, map_one]
        change 1 - augScalar hn f = 0
        rw [hc1, sub_self]
      have he'0 : e' = 0 := end_eq_zero_of_idem_of_augScalar_zero hn a e' he' f' hf' hc'
      have he1 : e = 𝟙 X := (sub_eq_zero.mp he'0).symm
      have hfst : ((biprod.fst : Y ⊞ Z ⟶ Y) ≫ (biprod.inl : Y ⟶ Y ⊞ Z)) = 𝟙 (Y ⊞ Z) := by
        have := congrArg (λ p : X ⟶ X => iso.inv ≫ p ≫ iso.hom) he1
        simpa [e, X, Category.assoc] using this
      have hidZ : (𝟙 Z : Z ⟶ Z) = 0 := by
        calc
          𝟙 Z = biprod.inr ≫ 𝟙 (Y ⊞ Z) ≫ biprod.snd := by simp
          _ = biprod.inr ≫ (biprod.fst ≫ biprod.inl) ≫ biprod.snd := by rw [hfst]
          _ = 0 := by simp
      exact (Limits.IsZero.iff_id_eq_zero Z).mpr hidZ

end

end OMA.P_mo_472235
end

theorem OMA.solution : type_of% @OMA.S_mo_472235.main := by
  intro k _ _ n hn _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_472235.finiteDimensional_X hn
  · exact OMA.P_mo_472235.isZero_X hn
  · exact OMA.P_mo_472235.indecomposable_P hn
  · exact OMA.P_mo_472235.pairwise_non_iso hn
  · exact OMA.P_mo_472235.finrank_homology_eq hn
