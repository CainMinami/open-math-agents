-- corrects: mo-330105
import Mathlib

/-!
Does a morphism which induces an isomorphism between Hochschild homology also induce an isomorphism between cyclic
homology?, https://mathoverflow.net/questions/330105
Credit: @Harry-Jing

WHAT THE SOURCE ASKS. Let `k` be a commutative ring. For a scheme `X` over `k`, Hochschild and cyclic homology are the
hypercohomology of the sheafified Hochschild complex `C(O_X)` and of the sheafified cyclic complex `CC(O_X)`. Keller
(On the cyclic homology of ringed spaces and schemes, 1998, https://arxiv.org/abs/math/9802007, section 1.4, problem
(3)) asks: if a morphism of schemes induces an isomorphism in Hochschild homology, does it always induce an
isomorphism in cyclic homology? The question is whether there is progress on this problem.

WHAT THIS EDITION STATES. A PARTIAL ANSWER, about actual morphisms of `k`-schemes. (1) The answer is yes for every
morphism `f : X ⟶ Y` between `k`-schemes of finite cohomological dimension. This contains the case that Keller's
section 1.4 records as settled through the SBI sequence, by Beckmann and by Weibel and Geller (Etale descent for
Hochschild and cyclic homology, 1991): noetherian schemes of finite dimension, which have finite cohomological
dimension by a result of Grothendieck that is quoted here and not formalized. (2) For an arbitrary morphism of `k`-schemes, without any
hypothesis, `f` induces an isomorphism on cyclic homology in all degrees if and only if it induces an isomorphism on
Hochschild homology in all degrees and on cyclic homology in all sufficiently negative degrees. This is the same SBI
argument in general, in our formulation; it says exactly what is missing in problem (3).

WHAT IS NOT COVERED. Problem (3) for arbitrary schemes, where the cyclic homology in very negative degrees is not
controlled: this is the open part, and nothing is claimed about it. Also not covered: that quasi-compact separated
schemes satisfy the condition in (2) (Keller, Weibel), and the variants HN, HP and Keller's mixed cyclic homology.

WHAT THE EARLIER STATEMENT GOT WRONG. It contained no schemes: it was about abstract mixed complexes and an unbounded
example unrelated to any morphism of schemes. Here `X`, `Y` are schemes over `k`, `f` is a morphism over `k`, and the
homologies are defined from the structure sheaf.

CONVENTIONS. `k`-schemes are objects of `Over (Spec k)`. Hypercohomology is the derived functor one (Spaltenstein), as
in section 2 of Keller's paper, for unbounded complexes; Beckmann, Weibel and Geller use Cartan-Eilenberg resolutions.
It is computed on the big Zariski site of `k`-schemes as
`ℍ^n(X, L) = Hom(ℤ[X], L[n])` in the derived category of sheaves of abelian groups; this is the hypercohomology of the
restriction of `L` to the small Zariski site of `X`, and it makes the functoriality in `X` evident. Tensor powers are
over `k` and not derived. `CC` is the direct sum total complex of the `(b, B)`-bicomplex, with Connes' operator
`B = (1 - τ) s N`. `HH_n` and `HC_n` are `ℍ^{-n}`, for all integers `n` (they may be nonzero for negative `n`).
The derived category is any localization of complexes at quasi-isomorphisms (`HasDerivedCategory`). The
definitions below carry the proofs of the identities they need, such as `b² = 0` and `bB + Bb = 0`.
-/

open CategoryTheory Limits AlgebraicGeometry TensorProduct Opposite

universe w u
namespace OMA.S_mo_330105_c2

/-- The `j`-th coface `A → A^{⊗n}` (tensor product over `k`), `a ↦ 1 ⊗ ⋯ ⊗ a ⊗ ⋯ ⊗ 1` with `a` in position `j`. -/
noncomputable abbrev single (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] (n : ℕ)
    (j : Fin n) : A →ₐ[k] (⨂[k] _ : Fin n, A) :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => A) j

/-- Functoriality of the tensor powers `A^{⊗m}` (over `k`) of a commutative `k`-algebra, in the finite index set
and in the algebra: for `f : Fin m → Fin n` and `g : A → B` it is the `k`-algebra map `A^{⊗m} → B^{⊗n}` with
`a_0 ⊗ ⋯ ⊗ a_{m-1} ↦ ⨂_j ∏_{f i = j} g (a_i)` (an empty product is `1`). -/
noncomputable def tensorMap {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {m n : ℕ} (f : Fin m → Fin n) (g : A →ₐ[k] B) :
    (⨂[k] _ : Fin m, A) →ₐ[k] (⨂[k] _ : Fin n, B) :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin m) (⨂[k] _ : Fin n, B)).compLinearMap
      (fun i => ((single k B n (f i)).comp g).toLinearMap))
    (by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      exact Finset.prod_eq_one (fun i _ => map_one ((single k B n (f i)).comp g)))
    (by
      intro x y
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => map_mul ((single k B n (f i)).comp g) _ _))

/-- The category of the finite sets `{0, …, n-1}` and all maps between them. -/
structure FinMaps where
  /-- the number of elements -/
  card : ℕ

/-- Morphisms are all maps. -/
instance : Category FinMaps where
  Hom S S' := Fin S.card → Fin S'.card
  id _ := id
  comp f g := g ∘ f

/-- A ring homomorphism seen as a map of abelian groups, in the next universe. -/
noncomputable def up {V W : Type u} [CommRing V] [CommRing W] (φ : V →+* W) :
    AddCommGrpCat.of (ULift.{u+1} V) ⟶ AddCommGrpCat.of (ULift.{u+1} W) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    (φ.toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))
/-- The functor `({0, …, n-1}, A) ↦ A^{⊗n}` (tensor power over `k`, seen as an abelian group), for finite sets and
commutative `k`-algebras `A`. -/
noncomputable def tens (k : Type u) [CommRing k] :
    FinMaps × CommAlgCat.{u} k ⥤ AddCommGrpCat.{u+1} where
  obj P := AddCommGrpCat.of (ULift.{u+1} (⨂[k] _ : Fin P.1.card, P.2))
  map {P Q} h := up (tensorMap (k := k) (m := P.1.card) (n := Q.1.card) h.1 h.2.hom).toRingHom
  map_id P := by
    have key : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {m n : ℕ}
        (f : Fin m → Fin n) (g : A →ₐ[k] B) (i : Fin m),
        (tensorMap f g).comp (single k A m i) = (single k B n (f i)).comp g := by
      intro A B _ _ _ _ m n f g i
      apply AlgHom.ext
      intro a
      have h : (tensorMap f g) (PiTensorProduct.tprod k (Pi.mulSingle i a)) =
          ∏ l, ((single k B n (f l)).comp g) ((Pi.mulSingle i a : Fin m → A) l) := by
        change (PiTensorProduct.lift (R := k) (s := fun _ : Fin m => A) _)
          (PiTensorProduct.tprod k (s := fun _ : Fin m => A) _) = _
        rw [PiTensorProduct.lift.tprod]
        rfl
      have h2 : (tensorMap f g).comp (single k A m i) a =
          (tensorMap f g) (PiTensorProduct.tprod k (Pi.mulSingle i a)) := rfl
      rw [h2, h, Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro j _ hj
        rw [Pi.mulSingle_eq_of_ne hj, map_one]
      · simp
    have h : tensorMap (id : Fin P.1.card → Fin P.1.card) (AlgHom.id k P.2) = AlgHom.id k _ := by
      apply PiTensorProduct.algHom_ext
      intro i
      exact key _ _ _
    exact congrArg (fun z : _ →ₐ[k] _ => up z.toRingHom) h
  map_comp {P Q R} h h' := by
    have key : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {m n : ℕ}
        (f : Fin m → Fin n) (g : A →ₐ[k] B) (i : Fin m),
        (tensorMap f g).comp (single k A m i) = (single k B n (f i)).comp g := by
      intro A B _ _ _ _ m n f g i
      apply AlgHom.ext
      intro a
      have h : (tensorMap f g) (PiTensorProduct.tprod k (Pi.mulSingle i a)) =
          ∏ l, ((single k B n (f l)).comp g) ((Pi.mulSingle i a : Fin m → A) l) := by
        change (PiTensorProduct.lift (R := k) (s := fun _ : Fin m => A) _)
          (PiTensorProduct.tprod k (s := fun _ : Fin m => A) _) = _
        rw [PiTensorProduct.lift.tprod]
        rfl
      have h2 : (tensorMap f g).comp (single k A m i) a =
          (tensorMap f g) (PiTensorProduct.tprod k (Pi.mulSingle i a)) := rfl
      rw [h2, h, Finset.prod_eq_single i]
      · rw [Pi.mulSingle_eq_same]
      · intro j _ hj
        rw [Pi.mulSingle_eq_of_ne hj, map_one]
      · simp
    have h0 : ∀ {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
        [Algebra k C] {l m n : ℕ} (f : Fin l → Fin m) (f' : Fin m → Fin n) (g : A →ₐ[k] B) (g' : B →ₐ[k] C),
        tensorMap (f' ∘ f) (g'.comp g) = (tensorMap f' g').comp (tensorMap f g) := by
      intro A B C _ _ _ _ _ _ l m n f f' g g'
      apply PiTensorProduct.algHom_ext
      intro i
      rw [AlgHom.comp_assoc]
      have h1 := key f g i
      have h2 := key f' g' (f i)
      have h3 := key (f' ∘ f) (g'.comp g) i
      refine h3.trans (Eq.trans ?_ (congrArg (fun z => (tensorMap f' g').comp z) h1).symm)
      exact (congrArg (fun z => z.comp g) h2).symm
    exact congrArg (fun z : _ →ₐ[k] _ => up z.toRingHom) (h0 h.1 h'.1 h.2.hom h'.2.hom)

/-- The map of index sets behind the `i`-th Hochschild face `d_i : A^{⊗(n+2)} → A^{⊗(n+1)}`: the positions `i` and
`i+1` are merged for `i ≤ n`, and the last position is merged with position `0` for `i = n+1`. So
`d_i (a_0 ⊗ ⋯) = ⋯ ⊗ a_i a_{i+1} ⊗ ⋯` and `d_{n+1} (a_0 ⊗ ⋯ ⊗ a_{n+1}) = a_{n+1} a_0 ⊗ a_1 ⊗ ⋯ ⊗ a_n`. -/
def face (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 2)) : Fin (n + 1) :=
  ⟨if (j : ℕ) ≤ i then (if (j : ℕ) = n + 1 then 0 else j) else j - 1, by split_ifs <;> omega⟩
/-- The map of index sets behind the cyclic operator
`t (a_0 ⊗ ⋯ ⊗ a_n) = a_n ⊗ a_0 ⊗ ⋯ ⊗ a_{n-1}`: `j ↦ j + 1` modulo `n + 1`. -/
def rot (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if (j : ℕ) = n then 0 else j + 1, by split_ifs <;> omega⟩

/-- The part of a cyclic object that the Hochschild and cyclic complexes use: objects `X n`, faces `δ`, the cyclic
operator `t` and the extra degeneracy `s`, with the usual identities. -/
structure CyclicObject (𝒜 : Type*) [Category 𝒜] where
  X : ℕ → 𝒜
  δ (n : ℕ) (i : Fin (n + 2)) : X (n + 1) ⟶ X n
  t (n : ℕ) : X n ⟶ X n
  s (n : ℕ) : X n ⟶ X (n + 1)
  δ_comp_δ (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 2)) (h : i ≤ j) :
    δ (n + 1) j.succ ≫ δ n i = δ (n + 1) i.castSucc ≫ δ n j
  t_comp_δ_zero (n : ℕ) : t (n + 1) ≫ δ n 0 = δ n (Fin.last (n + 1))
  t_comp_δ_succ (n : ℕ) (i : Fin (n + 1)) : t (n + 1) ≫ δ n i.succ = δ n i.castSucc ≫ t n
  t_pow (n : ℕ) : (show End (X n) from t n) ^ (n + 1) = 1
  s_comp_δ_zero (n : ℕ) : s n ≫ δ n 0 = 𝟙 (X n)
  s_comp_δ_succ (n : ℕ) (i : Fin (n + 1)) :
    s (n + 1) ≫ δ (n + 1) i.castSucc.succ = δ n i.castSucc ≫ s n

/-- The cyclic set underlying the Hochschild complex of a commutative algebra (the simplicial circle): the set
`{0, …, n}` of positions in degree `n`, with the faces and the cyclic operator above, and the extra degeneracy
`j ↦ j + 1`, that is `s (a_0 ⊗ ⋯ ⊗ a_n) = 1 ⊗ a_0 ⊗ ⋯ ⊗ a_n`. -/
def circle : CyclicObject FinMaps where
  X n := ⟨n + 1⟩
  δ n i := face n i
  t n := rot n
  s n := (Fin.succ : Fin (n + 1) → Fin (n + 2))
  δ_comp_δ n i j h := by
    change face n i ∘ face (n + 1) j.succ = face n j ∘ face (n + 1) i.castSucc
    funext x; ext; have := x.2; have := j.2; rw [Fin.le_def] at h
    simp only [face, Function.comp, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  t_comp_δ_zero n := by
    change face n 0 ∘ rot (n + 1) = face n (Fin.last (n + 1))
    funext x; ext; have := x.2
    simp only [face, rot, Function.comp, Fin.val_zero, Fin.val_last]
    split_ifs <;> omega
  t_comp_δ_succ n i := by
    change face n i.succ ∘ rot (n + 1) = rot n ∘ face n i.castSucc
    funext x; ext; have := x.2; have := i.2
    simp only [face, rot, Function.comp, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  t_pow n := by
    have h1 : ∀ m : ℕ, (show End (FinMaps.mk (n + 1)) from rot n) ^ m = (rot n)^[m] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ, ih]; rfl
    have h2 : ∀ (m : ℕ) (_ : m ≤ n + 1) (j : Fin (n + 1)), (((rot n)^[m] j : Fin (n + 1)) : ℕ) =
        if (j : ℕ) + m ≤ n then j + m else j + m - (n + 1) := by
      intro m hm j
      have := j.2
      induction m with
      | zero => rw [if_pos (by omega)]; rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        simp only [rot, ih (by omega)]
        split_ifs <;> omega
    have h3 : (rot n)^[n + 1] = id := by
      funext j; ext; rw [h2 _ le_rfl]; have := j.2; simp only [id]; split_ifs <;> omega
    exact (h1 (n + 1)).trans h3
  s_comp_δ_zero n := by
    change face n 0 ∘ Fin.succ = id
    funext x; ext; have := x.2
    simp only [face, Function.comp, Fin.val_succ, Fin.val_zero, id]
    split_ifs <;> omega
  s_comp_δ_succ n i := by
    change face (n + 1) i.castSucc.succ ∘ Fin.succ = Fin.succ ∘ face n i.castSucc
    funext x; ext; have := x.2; have := i.2
    simp only [face, Function.comp, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega

/-- The image of a cyclic object under a functor. -/
def CyclicObject.map {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (M : CyclicObject 𝒜) (F : 𝒜 ⥤ ℬ) :
    CyclicObject ℬ where
  X n := F.obj (M.X n)
  δ n i := F.map (M.δ n i)
  t n := F.map (M.t n)
  s n := F.map (M.s n)
  δ_comp_δ n i j h := by rw [← F.map_comp, ← F.map_comp, M.δ_comp_δ n i j h]
  t_comp_δ_zero n := by rw [← F.map_comp, M.t_comp_δ_zero]
  t_comp_δ_succ n i := by rw [← F.map_comp, ← F.map_comp, M.t_comp_δ_succ]
  t_pow n := by
    have h := congrArg (F.mapEnd (M.X n)) (M.t_pow n)
    rw [map_pow, map_one] at h
    exact h
  s_comp_δ_zero n := by rw [← F.map_comp, M.s_comp_δ_zero, F.map_id]
  s_comp_δ_succ n i := by rw [← F.map_comp, ← F.map_comp, M.s_comp_δ_succ]

/-- A mixed complex in homological notation: a chain complex `(X, b)` with an operator `B` of degree `+1` such that
`B² = 0` and `bB + Bb = 0`. -/
structure MixedChain (𝒜 : Type*) [Category 𝒜] [Preadditive 𝒜] where
  /-- the objects -/
  X : ℕ → 𝒜
  /-- the differential -/
  b (n : ℕ) : X (n + 1) ⟶ X n
  /-- Connes' operator -/
  B (n : ℕ) : X n ⟶ X (n + 1)
  b_b (n : ℕ) : b (n + 1) ≫ b n = 0
  B_B (n : ℕ) : B n ≫ B (n + 1) = 0
  anticomm : B 0 ≫ b 0 = 0 ∧ ∀ n : ℕ, b n ≫ B n + B (n + 1) ≫ b (n + 1) = 0

namespace CyclicObject
variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] (M : CyclicObject 𝒜)

/-- The Hochschild differential `b = ∑_{i ≤ n+1} (-1)^i d_i`. -/
def b (n : ℕ) : M.X (n + 1) ⟶ M.X n := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • M.δ n i
/-- The signed cyclic operator `τ = (-1)^n t` in degree `n`. -/
def τ (n : ℕ) : M.X n ⟶ M.X n := (-1 : ℤ) ^ n • M.t n
/-- The norm operator `N = 1 + τ + ⋯ + τ^n` in degree `n`. -/
def N (n : ℕ) : M.X n ⟶ M.X n := ∑ j ∈ Finset.range (n + 1), (show End (M.X n) from M.τ n) ^ j
/-- Connes' operator `B = (1 - τ) s N` (first `N`, then `s`, then `1 - τ`). -/
def B (n : ℕ) : M.X n ⟶ M.X (n + 1) :=
  M.N n ≫ M.s n ≫ (𝟙 (M.X (n + 1)) - M.τ (n + 1))

/-- The mixed complex `(X, b, B)` of a cyclic object. -/
def mixedChain : MixedChain 𝒜 where
  X := M.X
  b := M.b
  B := M.B
  b_b n := by
    simp only [b, Preadditive.comp_sum, Preadditive.sum_comp, ← Finset.sum_product']
    let P := Fin (n + 2) × Fin (n + 3)
    let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
    rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
      ← Finset.sum_neg_distrib]
    let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
      (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
    apply Finset.sum_bij φ
    · intro ij hij
      simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
        Fin.val_castLT] at hij ⊢
      lia
    · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
      rw [Prod.mk_inj]
      exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
        by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
    · rintro ⟨i', j'⟩ hij'
      simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
      refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
      · rintro rfl
        simp only [Fin.val_zero, not_lt_zero] at hij'
      · simpa [S] using! Nat.le_sub_one_of_lt hij'
      · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
    · rintro ⟨i, j⟩ hij
      have hij2 : (j : ℕ) ≤ i := by simpa [S] using! hij
      have := M.δ_comp_δ n (Fin.castLT j (lt_of_le_of_lt hij2 (Fin.is_lt i))) i
        (by rw [Fin.le_def]; simpa using hij2)
      rw [Fin.castSucc_castLT] at this
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← neg_smul, φ, this]
      congr 1
      simp only [Fin.val_succ, pow_add, pow_one, mul_neg, mul_one, Fin.val_castLT]
      ring
  B_B := by
    let T : ∀ n : ℕ, End (M.X n) := fun n => M.τ n
    have τ_pow : ∀ (n : ℕ), T n ^ (n + 1) = 1 := by
      intro n
      have h := M.t_pow n
      have h2 : ∀ m : ℕ, (T n) ^ m = ((-1 : ℤ) ^ n) ^ m • (show End (M.X n) from M.t n) ^ m := by
        intro m
        exact smul_pow _ _ _
      rw [h2, h, ← pow_mul, Even.neg_one_pow (Nat.even_mul_succ_self n), one_smul]
    have τ_N : ∀ (n : ℕ), (𝟙 _ - M.τ n) ≫ M.N n = 0 := by
      intro n
      have h : (∑ j ∈ Finset.range (n + 1), T n ^ j) * (1 - T n) = 0 := by
        rw [geom_sum_mul_neg, τ_pow, sub_self]
      exact h
    have B_B : ∀ (n : ℕ), M.B n ≫ M.B (n + 1) = 0 := by
      intro n
      simp only [B, Category.assoc]
      rw [← Category.assoc (𝟙 _ - M.τ (n + 1)) (M.N (n + 1)), τ_N (n + 1)]
      simp
    exact B_B
  anticomm := by
    let T : ∀ n : ℕ, End (M.X n) := fun n => M.τ n
    let b' : ∀ n : ℕ, M.X (n + 1) ⟶ M.X n := fun n => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • M.δ n i.castSucc
    have hb' : ∀ n : ℕ, b' n = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • M.δ n i.castSucc := fun _ => rfl
    have b_eq : ∀ (n : ℕ), M.b n = b' n + M.τ (n + 1) ≫ M.δ n 0 := by
      intro n
      rw [b, hb', Fin.sum_univ_castSucc]
      simp [τ, M.t_comp_δ_zero]
    have τ_b : ∀ (n : ℕ), M.τ (n + 1) ≫ M.b n = M.τ (n + 1) ≫ M.δ n 0 + b' n ≫ M.τ n := by
      intro n
      rw [b, hb', Fin.sum_univ_succ]
      simp only [τ, Preadditive.zsmul_comp, Preadditive.comp_add, Preadditive.comp_zsmul,
        Preadditive.comp_sum, Preadditive.sum_comp, M.t_comp_δ_succ, Fin.val_zero, pow_zero, one_smul,
        Fin.val_succ, smul_smul, Finset.smul_sum, smul_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have one_sub_τ_b : ∀ (n : ℕ), (𝟙 _ - M.τ (n + 1)) ≫ M.b n = b' n ≫ (𝟙 _ - M.τ n) := by
      intro n
      rw [Preadditive.sub_comp, τ_b, b_eq, Preadditive.comp_sub]
      simp only [Category.id_comp, Category.comp_id]
      abel
    have s_b' : ∀ (n : ℕ), M.s (n + 1) ≫ b' (n + 1) = 𝟙 _ - b' n ≫ M.s n := by
      intro n
      rw [hb', hb', Fin.sum_univ_succ]
      simp only [Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.comp_sum,
        Preadditive.sum_comp, Preadditive.zsmul_comp, Fin.val_zero, pow_zero, one_smul, Fin.castSucc_zero,
        M.s_comp_δ_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← neg_smul, ← Fin.succ_castSucc,
        M.s_comp_δ_succ, Fin.val_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have τ_pow : ∀ (n : ℕ), T n ^ (n + 1) = 1 := by
      intro n
      have h := M.t_pow n
      have h2 : ∀ m : ℕ, (T n) ^ m = ((-1 : ℤ) ^ n) ^ m • (show End (M.X n) from M.t n) ^ m := by
        intro m
        exact smul_pow _ _ _
      rw [h2, h, ← pow_mul, Even.neg_one_pow (Nat.even_mul_succ_self n), one_smul]
    have N_τ : ∀ (n : ℕ), M.N n ≫ (𝟙 _ - M.τ n) = 0 := by
      intro n
      have h : (1 - T n) * (∑ j ∈ Finset.range (n + 1), T n ^ j) = 0 := by
        rw [mul_neg_geom_sum, τ_pow, sub_self]
      exact h
    have τ_N : ∀ (n : ℕ), (𝟙 _ - M.τ n) ≫ M.N n = 0 := by
      intro n
      have h : (∑ j ∈ Finset.range (n + 1), T n ^ j) * (1 - T n) = 0 := by
        rw [geom_sum_mul_neg, τ_pow, sub_self]
      exact h
    have T_N : ∀ (n i : ℕ), (show M.X n ⟶ M.X n from T n ^ i) ≫ M.N n = M.N n := by
      intro n i
      have h1 : (show End (M.X n) from M.N n) * T n = M.N n := by
        have := τ_N n
        rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at this
        exact this.symm
      have h : ∀ i : ℕ, (show End (M.X n) from M.N n) * T n ^ i = M.N n := by
        intro i
        induction i with
        | zero => exact mul_one _
        | succ i ih => rw [pow_succ, ← mul_assoc, ih]; exact h1
      exact h i
    have N_T : ∀ (n i : ℕ), M.N n ≫ (show M.X n ⟶ M.X n from T n ^ i) = M.N n := by
      intro n i
      have h1 : T n * (show End (M.X n) from M.N n) = M.N n := by
        have := N_τ n
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at this
        exact this.symm
      have h : ∀ i : ℕ, T n ^ i * (show End (M.X n) from M.N n) = M.N n := by
        intro i
        induction i with
        | zero => exact one_mul _
        | succ i ih => rw [pow_succ, mul_assoc, h1]; exact ih
      exact h i
    have T_δ : ∀ (n : ℕ) (i : ℕ) (h : i < n + 2), (show M.X (n + 1) ⟶ _ from T (n + 1) ^ i) ≫ ((-1 : ℤ) ^ i • M.δ n ⟨i, h⟩) =
          M.δ n 0 ≫ (show M.X n ⟶ _ from T n ^ i) := by
      intro n i h
      induction i with
      | zero =>
        have e1 : (show M.X (n + 1) ⟶ M.X (n + 1) from T (n + 1) ^ 0) = 𝟙 _ := rfl
        have e2 : (show M.X n ⟶ M.X n from T n ^ 0) = 𝟙 _ := rfl
        rw [e1, e2, Category.id_comp, Category.comp_id, pow_zero, one_smul]
        rfl
      | succ i ih =>
        have e1 : (show M.X (n + 1) ⟶ M.X (n + 1) from T (n + 1) ^ (i + 1)) =
          (show M.X (n + 1) ⟶ M.X (n + 1) from T (n + 1) ^ i) ≫ M.τ (n + 1) := pow_succ' (T (n + 1)) i
        have e2 : (show M.X n ⟶ M.X n from T n ^ (i + 1)) =
          (show M.X n ⟶ M.X n from T n ^ i) ≫ M.τ n := pow_succ' (T n) i
        have e3 : M.τ (n + 1) ≫ ((-1 : ℤ) ^ (i + 1) • M.δ n ⟨i + 1, h⟩) =
            ((-1 : ℤ) ^ i • M.δ n ⟨i, by omega⟩) ≫ M.τ n := by
          have := M.t_comp_δ_succ n ⟨i, by omega⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at this
          simp only [τ, Preadditive.zsmul_comp, Preadditive.comp_zsmul, this, smul_smul]
          congr 1
          ring
        rw [e1, e2, Category.assoc, e3, ← Category.assoc, ih, Category.assoc]
    have N_δ : ∀ (n : ℕ) (i : ℕ) (h : i < n + 2), M.N (n + 1) ≫ ((-1 : ℤ) ^ i • M.δ n ⟨i, h⟩) =
          M.N (n + 1) ≫ M.δ n 0 ≫ (show M.X n ⟶ _ from T n ^ i) := by
      intro n i h
      rw [← T_δ n i h, ← Category.assoc, N_T]
    have δ_N : ∀ (n : ℕ) (i : ℕ) (h : i < n + 2), ((-1 : ℤ) ^ i • M.δ n ⟨i, h⟩) ≫ M.N n =
          (show M.X (n + 1) ⟶ _ from T (n + 1) ^ (n + 2 - i)) ≫ M.δ n 0 ≫ M.N n := by
      intro n i h
      have e : (show M.X (n + 1) ⟶ _ from T (n + 1) ^ (n + 2 - i)) ≫
          (show M.X (n + 1) ⟶ _ from T (n + 1) ^ i) = 𝟙 _ := by
        have : T (n + 1) ^ i * T (n + 1) ^ (n + 2 - i) = 1 := by
          rw [← pow_add, show i + (n + 2 - i) = n + 1 + 1 by omega, τ_pow]
        exact this
      have h2 := T_δ n i h
      calc _ = ((show M.X (n + 1) ⟶ _ from T (n + 1) ^ (n + 2 - i)) ≫
          (show M.X (n + 1) ⟶ _ from T (n + 1) ^ i)) ≫
            ((-1 : ℤ) ^ i • M.δ n ⟨i, h⟩) ≫ M.N n := by rw [e, Category.id_comp]
        _ = _ := by
          rw [Category.assoc, ← Category.assoc _ _ (M.N n), h2, Category.assoc, T_N]
    have N_b' : ∀ (n : ℕ), M.N (n + 1) ≫ b' n = M.b n ≫ M.N n := by
      intro n
      have h1 : M.N (n + 1) ≫ b' n = M.N (n + 1) ≫ M.δ n 0 ≫ M.N n := by
        rw [hb', Preadditive.comp_sum]
        have : ∀ i : Fin (n + 1), M.N (n + 1) ≫ ((-1 : ℤ) ^ (i : ℕ) • M.δ n i.castSucc) =
          M.N (n + 1) ≫ M.δ n 0 ≫ (show M.X n ⟶ _ from T n ^ (i : ℕ)) :=
          fun i => N_δ n i (by omega)
        rw [Finset.sum_congr rfl (fun i _ => this i), ← Preadditive.comp_sum, ← Preadditive.comp_sum]
        congr 2
        exact Fin.sum_univ_eq_sum_range (fun i => T n ^ i) (n + 1)
      have h2 : M.b n ≫ M.N n = M.N (n + 1) ≫ M.δ n 0 ≫ M.N n := by
        rw [b, Preadditive.sum_comp]
        have : ∀ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) • M.δ n i) ≫ M.N n =
          (show M.X (n + 1) ⟶ _ from T (n + 1) ^ (n + 2 - i)) ≫ M.δ n 0 ≫ M.N n :=
          fun i => δ_N n i i.2
        rw [Finset.sum_congr rfl (fun i _ => this i), ← Preadditive.sum_comp]
        congr 1
        have e1 := Fin.sum_univ_eq_sum_range (fun i => T (n + 1) ^ (n + 2 - i)) (n + 2)
        have e2 : ∑ i ∈ Finset.range (n + 2), T (n + 1) ^ (n + 2 - i) =
            ∑ i ∈ Finset.range (n + 2), T (n + 1) ^ i := by
          rw [← Finset.sum_range_reflect]
          have : ∀ j ∈ Finset.range (n + 2), T (n + 1) ^ (n + 2 - (n + 2 - 1 - j)) =
              T (n + 1) ^ (j + 1) := by
            intro j hj
            rw [Finset.mem_range] at hj
            congr 1
            omega
          rw [Finset.sum_congr rfl this]
          have a := Finset.sum_range_succ' (fun i => T (n + 1) ^ i) (n + 2)
          have b := Finset.sum_range_succ (fun i => T (n + 1) ^ i) (n + 2)
          have c : T (n + 1) ^ (n + 2) = 1 := τ_pow (n + 1)
          rw [a, c, pow_zero] at b
          exact add_right_cancel b
        exact e1.trans e2
      rw [h1, h2]
    have b_B : ∀ (n : ℕ), M.b n ≫ M.B n + M.B (n + 1) ≫ M.b (n + 1) = 0 := by
      intro n
      simp only [B, Category.assoc]
      rw [one_sub_τ_b, ← Category.assoc (M.s (n + 1)), s_b', ← Category.assoc (M.b n), ← N_b',
        Preadditive.sub_comp _ _ (𝟙 _ - M.τ (n + 1)), Preadditive.comp_sub (M.N (n + 1)),
        Category.id_comp, N_τ]
      simp only [Category.assoc]
      abel
    have B_b_zero : M.B 0 ≫ M.b 0 = 0 := by
      have h : M.τ 0 = 𝟙 _ := by
        have := τ_pow 0
        rw [zero_add, pow_one] at this
        exact this
      simp only [B, Category.assoc]
      rw [one_sub_τ_b, h, sub_self]
      simp
    exact ⟨B_b_zero, b_B⟩

end CyclicObject

/-- A mixed complex in cochain notation: a complex `K` with differential `b` of degree `+1` and an operator `B` of
degree `-1` with `B² = 0` and `bB + Bb = 0`. -/
structure MixedComplex (𝒜 : Type*) [Category 𝒜] [Preadditive 𝒜] where
  K : CochainComplex 𝒜 ℤ
  B : ∀ i j : ℤ, K.X i ⟶ K.X j
  B_shape : ∀ i j : ℤ, j + 1 ≠ i → B i j = 0
  B_comp_B : ∀ i j l : ℤ, B i j ≫ B j l = 0
  d_B : ∀ i j l : ℤ, i + 1 = j → l + 1 = i → K.d i j ≫ B j i + B i l ≫ K.d l i = 0

namespace MixedComplex
variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasCoproductsOfShape ℕ 𝒜] (M : MixedComplex 𝒜)

/-- The term `⨁_{p ≥ 0} K^{i + 2p}` of the cyclic complex in cochain degree `i`. -/
noncomputable abbrev totX (i : ℤ) : 𝒜 := ∐ fun p : ℕ => M.K.X (i + 2 * (p : ℤ))
/-- The inclusion of the `p`-th summand. -/
noncomputable abbrev ι (i : ℤ) (p : ℕ) : M.K.X (i + 2 * (p : ℤ)) ⟶ M.totX i :=
  Sigma.ι (fun p : ℕ => M.K.X (i + 2 * (p : ℤ))) p
/-- `B` maps the summand of index `p` to the one of index `p - 1`, and is zero for `p = 0`. -/
noncomputable def totB (i j : ℤ) : ∀ p : ℕ, M.K.X (i + 2 * (p : ℤ)) ⟶ M.totX j
  | 0 => 0
  | q + 1 => M.B _ _ ≫ M.ι j q
/-- The total differential `b + B`. -/
noncomputable def totd (i j : ℤ) : M.totX i ⟶ M.totX j :=
  Sigma.desc fun p => M.K.d _ _ ≫ M.ι j p + M.totB i j p
/-- The cyclic complex of a mixed complex: the (direct sum) total complex of the `(b, B)`-bicomplex. For a complex
which in homological degree `n` is `C_n`, its term in homological degree `n` is `C_n ⊕ C_{n-2} ⊕ C_{n-4} ⊕ ⋯`. -/
noncomputable def tot : CochainComplex 𝒜 ℤ where
  X := M.totX
  d := M.totd
  shape i j h := by
    apply Sigma.hom_ext
    rintro (_ | q)
    · simp only [totd, Sigma.ι_desc, totB, comp_zero, add_zero]
      rw [M.K.shape _ _ (by simpa using h), zero_comp]
    · simp only [totd, Sigma.ι_desc, totB, comp_zero]
      have h1 : ¬ (i + 1 = j) := h
      rw [M.K.shape _ _ (by simp only [ComplexShape.up_Rel]; omega), zero_comp, M.B_shape _ _ (by push_cast; omega), zero_comp,
        zero_add]
  d_comp_d' i j l hij hjl := by
    have d_B' : ∀ (i j l i' : ℤ), i + 1 = j → l + 1 = i → i' = i →
        M.K.d i j ≫ M.B j i' + M.B i l ≫ M.K.d l i' = 0 := by
      intro i j l i' h1 h2 h
      subst h; exact M.d_B _ _ _ h1 h2
    have hij : i + 1 = j := hij
    have hjl : j + 1 = l := hjl
    apply Sigma.hom_ext
    rintro (_ | _ | q)
    · simp [totd, totB]
    · simp only [totd, Sigma.ι_desc_assoc, totB, comp_zero, Preadditive.add_comp, Category.assoc,
        Sigma.ι_desc, Preadditive.comp_add, add_zero, HomologicalComplex.d_comp_d_assoc, zero_comp,
        zero_add]
      rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
        d_B' _ _ _ _ (by omega) (by push_cast; omega) (by push_cast; omega), zero_comp]
    · simp only [totd, Sigma.ι_desc_assoc, totB, comp_zero, Preadditive.add_comp, Category.assoc,
        Sigma.ι_desc, Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, zero_comp, zero_add]
      rw [← Category.assoc (M.B _ _) (M.B _ _), M.B_comp_B, zero_comp, add_zero,
        ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
        d_B' _ _ _ _ (by omega) (by push_cast; omega) (by push_cast; omega), zero_comp]

end MixedComplex

namespace MixedChain
variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜] (M : MixedChain 𝒜)
open ComplexShape
/-- The Hochschild complex `(X n, b)` in cochain notation: `X n` in degree `-n`, and zero in positive degrees. -/
noncomputable def cochain : CochainComplex 𝒜 ℤ :=
  (ChainComplex.of M.X M.b M.b_b).extend embeddingDownNat
/-- The identification of the term of degree `-n` with `X n`. -/
noncomputable def cochainIso {i : ℤ} (n : ℕ) (h : embeddingDownNat.f n = i) :
    M.cochain.X i ≅ M.X n :=
  (ChainComplex.of M.X M.b M.b_b).extendXIso embeddingDownNat h

open scoped Classical in
/-- Connes' operator on the Hochschild complex in cochain notation. -/
noncomputable def BZ (i j : ℤ) : M.cochain.X i ⟶ M.cochain.X j :=
  if h : ∃ n : ℕ, embeddingDownNat.f n = i ∧ embeddingDownNat.f (n + 1) = j then
    (M.cochainIso _ h.choose_spec.1).hom ≫ M.B _ ≫ (M.cochainIso _ h.choose_spec.2).inv
  else 0

/-- The mixed complex `(X, b, B)`. -/
noncomputable def toMixedComplex : MixedComplex 𝒜 where
  K := M.cochain
  B := M.BZ
  B_shape i j h := by
    rw [BZ, dif_neg]
    rintro ⟨n, h1, h2⟩
    simp only [embeddingDownNat_f] at h1 h2
    push_cast at h2
    omega
  B_comp_B i j l := by
    have BZ_eq : ∀ {i j : ℤ} (n : ℕ) (hi : embeddingDownNat.f n = i) (hj : embeddingDownNat.f (n + 1) = j),
        M.BZ i j = (M.cochainIso n hi).hom ≫ M.B n ≫ (M.cochainIso (n + 1) hj).inv := by
      intro i j n hi hj
      have h : ∃ n : ℕ, embeddingDownNat.f n = i ∧ embeddingDownNat.f (n + 1) = j := ⟨n, hi, hj⟩
      have e : h.choose = n := embeddingDownNat.injective_f (h.choose_spec.1.trans hi.symm)
      have key : ∀ (m : ℕ) (h1 : embeddingDownNat.f m = i) (h2 : embeddingDownNat.f (m + 1) = j), m = n →
          (M.cochainIso m h1).hom ≫ M.B m ≫ (M.cochainIso (m + 1) h2).inv =
          (M.cochainIso n hi).hom ≫ M.B n ≫ (M.cochainIso (n + 1) hj).inv := by
        rintro m h1 h2 rfl
        rfl
      simp only [BZ, dif_pos h]
      exact key _ h.choose_spec.1 h.choose_spec.2 e
    by_cases h : ∃ n : ℕ, embeddingDownNat.f n = i ∧ embeddingDownNat.f (n + 1) = j
    · obtain ⟨n, h1, h2⟩ := h
      by_cases h' : embeddingDownNat.f (n + 1 + 1) = l
      · rw [BZ_eq n h1 h2, BZ_eq (n + 1) h2 h']
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (M.B n), M.B_B, zero_comp, comp_zero]
      · have : M.BZ j l = 0 := by
          rw [BZ, dif_neg]
          rintro ⟨m, h3, h4⟩
          have : m = n + 1 := embeddingDownNat.injective_f (h3.trans h2.symm)
          subst this
          exact h' h4
        rw [this, comp_zero]
    · have : M.BZ i j = 0 := by rw [BZ, dif_neg h]
      rw [this, zero_comp]
  d_B i j l h1 h2 := by
    have BZ_eq : ∀ {i j : ℤ} (n : ℕ) (hi : embeddingDownNat.f n = i) (hj : embeddingDownNat.f (n + 1) = j),
        M.BZ i j = (M.cochainIso n hi).hom ≫ M.B n ≫ (M.cochainIso (n + 1) hj).inv := by
      intro i j n hi hj
      have h : ∃ n : ℕ, embeddingDownNat.f n = i ∧ embeddingDownNat.f (n + 1) = j := ⟨n, hi, hj⟩
      have e : h.choose = n := embeddingDownNat.injective_f (h.choose_spec.1.trans hi.symm)
      have key : ∀ (m : ℕ) (h1 : embeddingDownNat.f m = i) (h2 : embeddingDownNat.f (m + 1) = j), m = n →
          (M.cochainIso m h1).hom ≫ M.B m ≫ (M.cochainIso (m + 1) h2).inv =
          (M.cochainIso n hi).hom ≫ M.B n ≫ (M.cochainIso (n + 1) hj).inv := by
        rintro m h1 h2 rfl
        rfl
      simp only [BZ, dif_pos h]
      exact key _ h.choose_spec.1 h.choose_spec.2 e
    have cochain_d : ∀ {i j : ℤ} (n : ℕ) (hi : embeddingDownNat.f (n + 1) = i) (hj : embeddingDownNat.f n = j),
        M.cochain.d i j = (M.cochainIso (n + 1) hi).hom ≫ M.b n ≫ (M.cochainIso n hj).inv := by
      intro i j n hi hj
      have := (ChainComplex.of M.X M.b M.b_b).extend_d_eq (e := embeddingDownNat) hi hj
      have e : (ChainComplex.of M.X M.b M.b_b).d (n + 1) n = M.b n := ChainComplex.of_d M.X M.b n
      rw [e] at this
      exact this
    by_cases h : ∃ n : ℕ, embeddingDownNat.f n = i
    · obtain ⟨n, hn⟩ := h
      have hl : embeddingDownNat.f (n + 1) = l := by
        simp only [embeddingDownNat_f] at hn ⊢; push_cast; omega
      rcases n with _ | n
      · have : M.BZ j i = 0 := by
          rw [BZ, dif_neg]
          rintro ⟨m, h3, h4⟩
          simp only [embeddingDownNat_f] at hn h3
          push_cast at hn
          omega
        rw [this, comp_zero, zero_add, BZ_eq 0 hn hl, cochain_d 0 hl hn]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (M.B 0), M.anticomm.1, zero_comp, comp_zero]
      · have hj : embeddingDownNat.f n = j := by
          simp only [embeddingDownNat_f] at hn ⊢; push_cast at hn; omega
        rw [BZ_eq (n + 1) hn hl, cochain_d (n + 1) hl hn, BZ_eq n hj hn, cochain_d n hn hj]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Preadditive.comp_add, ← Category.assoc (M.b n), ← Category.assoc (M.B (n + 1)),
          ← Preadditive.add_comp, M.anticomm.2, zero_comp, comp_zero]
    · apply IsZero.eq_of_src
      exact (ChainComplex.of M.X M.b M.b_b).isZero_extend_X _ _ (fun n hn => h ⟨n, hn⟩)
end MixedChain

/-- The ring `Γ(U, O_U)` of global functions of a scheme `U` over `k`. -/
def Fn {k : Type u} [CommRing k] (U : Over (Spec (.of k))) : Type u := Γ(U.left, ⊤)
/-- `Γ(U, O_U)` is a commutative ring. -/
noncomputable instance {k : Type u} [CommRing k] (U : Over (Spec (.of k))) : CommRing (Fn U) :=
  inferInstanceAs (CommRing Γ(U.left, ⊤))
/-- `Γ(U, O_U)` is a `k`-algebra through the structure morphism `U ⟶ Spec k`. -/
noncomputable instance {k : Type u} [CommRing k] (U : Over (Spec (.of k))) : Algebra k (Fn U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ U.hom.appTop).hom.toAlgebra

/-- Pullback of functions along a morphism of `k`-schemes. -/
noncomputable def resHom {k : Type u} [CommRing k] {U V : Over (Spec (.of k))} (g : V ⟶ U) :
    Fn U →ₐ[k] Fn V where
  toRingHom := g.left.appTop.hom
  commutes' r := by
    have h : U.hom.appTop ≫ g.left.appTop = V.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, Over.w]
    exact congrArg (fun f => ((Scheme.ΓSpecIso (.of k)).inv ≫ f).hom r) h
/-- The structure presheaf `U ↦ Γ(U, O_U)` of commutative `k`-algebras on the category of all `k`-schemes. -/
noncomputable def structureAlg (k : Type u) [CommRing k] : (Over (Spec (.of k)))ᵒᵖ ⥤ CommAlgCat.{u} k where
  obj U := CommAlgCat.of k (Fn U.unop)
  map {U V} g := CommAlgCat.ofHom (resHom g.unop)
  map_id U := by
    apply CommAlgCat.hom_ext; apply AlgHom.ext; intro x
    exact congrArg (fun f => f.hom x) (Scheme.Hom.id_appTop (X := U.unop.left))
  map_comp f g := by
    apply CommAlgCat.hom_ext; apply AlgHom.ext; intro x
    exact congrArg (fun h => h.hom x) (Scheme.Hom.comp_appTop g.unop.left f.unop.left)

/-- The (big) Zariski topology on the category of `k`-schemes. -/
noncomputable abbrev zar (k : Type u) [CommRing k] : GrothendieckTopology (Over (Spec (CommRingCat.of k))) :=
  Scheme.zariskiTopology.{u}.over (Spec (.of k))
/-- The category of sheaves of abelian groups on the big Zariski site of `k`-schemes. -/
noncomputable abbrev Sh (k : Type u) [CommRing k] := Sheaf (zar k) AddCommGrpCat.{u+1}
/-- The functor `({0, …, n-1}) ↦` the sheaf associated with the presheaf `U ↦ Γ(U, O_U)^{⊗n}` (tensor power over `k`). -/
noncomputable def tensorSheaf (k : Type u) [CommRing k] : FinMaps ⥤ Sh k :=
  Functor.curry.obj (tens k) ⋙ (Functor.whiskeringLeft _ _ _).obj (structureAlg k) ⋙ presheafToSheaf (zar k) _

/-- The sheaf `ℤ[X]` represented by a `k`-scheme `X`: the sheaf associated with the presheaf
`U ↦ free abelian group on Hom_k(U, X)`. Maps `ℤ[X] ⟶ F` are the sections of `F` over `X`. -/
noncomputable def ZX {k : Type u} [CommRing k] : Over (Spec (.of k)) ⥤ Sh k :=
  uliftYoneda.{u+1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf (zar k) _

/-- The sheafified Hochschild object of the structure sheaf `O`: `C_n(O)` is the sheaf associated with
`U ↦ Γ(U, O_U)^{⊗(n+1)}`, with the operators given by the cyclic set `circle`. -/
noncomputable def hochschild (k : Type u) [CommRing k] : CyclicObject (Sh k) :=
  circle.map (tensorSheaf k)

/-- The mixed complex `(C(O), b, B)` of sheaves on the big Zariski site of `k`-schemes. -/
noncomputable def mixedSheaf (k : Type u) [CommRing k] : MixedComplex (Sh k) :=
  (hochschild k).mixedChain.toMixedComplex

/-- Countable direct sums of sheaves exist. -/
noncomputable instance (k : Type u) [CommRing k] : HasCoproductsOfShape ℕ (Sh k) :=
  (inferInstance : HasColimitsOfSize.{0, 0} (Sh k)).has_colimits_of_shape _

section
variable {k : Type u} [CommRing k] [HasDerivedCategory.{w} (Sh k)]
open DerivedCategory

/-- The sheaf `ℤ[X]` in degree `0`, as an object of the derived category of sheaves. -/
noncomputable def cell (X : Over (Spec (.of k))) : DerivedCategory (Sh k) :=
  (singleFunctor (Sh k) 0).obj (ZX.obj X)

/-- The hypercohomology `ℍ^n(X, L) = H^n(RΓ(X, L))` of the scheme `X` with coefficients in an arbitrary (unbounded)
complex of sheaves `L`, in the sense of derived functors (Spaltenstein): `Hom(ℤ[X], L[n])` in the derived category. -/
def Hyper (L : DerivedCategory (Sh k)) (X : Over (Spec (.of k))) (n : ℤ) : Type w :=
  cell X ⟶ L⟦n⟧

/-- The map `ℍ^n(Y, L) → ℍ^n(X, L)` induced by a morphism of `k`-schemes `f : X ⟶ Y`. -/
noncomputable def Hyper.map (L : DerivedCategory (Sh k)) {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (n : ℤ) :
    Hyper L Y n → Hyper L X n :=
  fun x => (singleFunctor (Sh k) 0).map (ZX.map f) ≫ x

variable (k) in
/-- The sheafified Hochschild complex `C(O)`, as an object of the derived category. -/
noncomputable def hochschildComplex : DerivedCategory (Sh k) := Q.obj (mixedSheaf k).K
variable (k) in
/-- The sheafified cyclic complex `CC(O)`, as an object of the derived category. -/
noncomputable def cyclicComplex : DerivedCategory (Sh k) := Q.obj (mixedSheaf k).tot

/-- `f : X ⟶ Y` induces an isomorphism `HH_n(Y) → HH_n(X)`, where `HH_n(X) = ℍ^{-n}(X, C(O))`. -/
def InducesIsoHH {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (n : ℤ) : Prop :=
  Function.Bijective (Hyper.map (hochschildComplex k) f (-n))
/-- `f : X ⟶ Y` induces an isomorphism `HC_n(Y) → HC_n(X)`, where `HC_n(X) = ℍ^{-n}(X, CC(O))`. -/
def InducesIsoHC {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (n : ℤ) : Prop :=
  Function.Bijective (Hyper.map (cyclicComplex k) f (-n))
/-- `X` has finite cohomological dimension: for some `d`, `H^i(X, F) = 0` for all `i > d` and all sheaves of abelian
groups `F` (for instance `X` noetherian of finite Krull dimension, by Grothendieck). -/
def FiniteCohomologicalDimension (X : Over (Spec (.of k))) : Prop :=
  ∃ d : ℕ, ∀ (F : Sh k) (i : ℤ), (d : ℤ) < i →
    Subsingleton (Hyper ((singleFunctor (Sh k) 0).obj F) X i)
end

/-- (1) Problem (3) has a positive answer for morphisms of `k`-schemes of finite cohomological dimension.
(2) For every morphism of `k`-schemes: an isomorphism on all `HC_n` is the same as an isomorphism on all `HH_n`
together with an isomorphism on `HC_n` for all sufficiently negative `n`. -/
theorem main : ∀ (k : Type u) [CommRing k] [HasDerivedCategory.{w} (Sh k)]
    {X Y : Over (Spec (.of k))} (f : X ⟶ Y),
    (FiniteCohomologicalDimension X → FiniteCohomologicalDimension Y →
      (∀ n : ℤ, InducesIsoHH f n) → ∀ n : ℤ, InducesIsoHC f n) ∧
    ((∀ n : ℤ, InducesIsoHC f n) ↔
      (∀ n : ℤ, InducesIsoHH f n) ∧ ∃ N : ℤ, ∀ n ≤ N, InducesIsoHC f n) := by sorry
end OMA.S_mo_330105_c2
