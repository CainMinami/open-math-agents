import OMAStatements.S_grothendieck_serre_conjecture

-- Reduction grothendieck-serre-conjecture.R1 of Grothendieck–Serre conjecture on generically trivial torsors over regular local rings
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_grothendieck_serre_conjecture_R1

open scoped TensorProduct
open OMA.S_grothendieck_serre_conjecture
universe u

section
open Algebra.TensorProduct

-- A regular parameter with regular quotient and regular local rings off the divisor.
def H1 : Prop := ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsDomain S],
  ¬ IsField S → ∃ t : S, t ≠ 0 ∧ t ∈ IsLocalRing.maximalIdeal S ∧
    (Ideal.span ({t} : Set S)).IsPrime ∧
    IsRegularLocalRing (S ⧸ Ideal.span ({t} : Set S)) ∧
    ∀ (p : Ideal S) [p.IsPrime], t ∉ p → IsRegularLocalRing (Localization.AtPrime p)

-- A generically split torsor over a DVR has a point on the special fibre.
def H2 : Prop := ∀ (R : Type) [CommRing R] (H : Type) [CommRing H] [HopfAlgebra R H],
  IsReductiveGroupScheme R H →
  ∀ (A : Type) [CommRing A] [Algebra R A] (ρ : A →ₐ[R] A ⊗[R] H), IsTorsor ρ →
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V],
    Nonempty (A →ₐ[R] FractionRing V) → Nonempty (A →ₐ[R] IsLocalRing.ResidueField V)

-- A Zariski locally split torsor on the open D(t), split over the completed overlap.
def H3 : Prop := ∀ (R : Type) [CommRing R] (H : Type) [CommRing H] [HopfAlgebra R H],
  IsReductiveGroupScheme R H →
  ∀ (A : Type) [CommRing A] [Algebra R A] (ρ : A →ₐ[R] A ⊗[R] H), IsTorsor ρ →
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsDomain S] [Algebra R S]
    (t : S), t ≠ 0 → t ∈ IsLocalRing.maximalIdeal S →
    (Ideal.span ({t} : Set S)).IsPrime →
    IsRegularLocalRing (S ⧸ Ideal.span ({t} : Set S)) →
    ¬ IsLocalRing (Localization.Away t) →
    (∀ (p : Ideal S) [p.IsPrime], t ∉ p → Nonempty (A →ₐ[R] Localization.AtPrime p)) →
    Nonempty (A →ₐ[R] AdicCompletion (Ideal.span ({t} : Set S)) S) →
    Nonempty (A →ₐ[R] Localization.Away t)

-- Factorization on the overlap, solely in terms of the reductive group.
def H4 : Prop := ∀ (R : Type) [CommRing R] (H : Type) [CommRing H] [HopfAlgebra R H],
  IsReductiveGroupScheme R H →
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsDomain S] [Algebra R S]
    (t : S), t ≠ 0 → t ∈ IsLocalRing.maximalIdeal S →
    (Ideal.span ({t} : Set S)).IsPrime →
    IsRegularLocalRing (S ⧸ Ideal.span ({t} : Set S)) →
    let T := AdicCompletion (Ideal.span ({t} : Set S)) S
    let D := Localization.Away (algebraMap S T t)
    ∀ (i : Localization.Away t →ₐ[S] D) (g : H →ₐ[R] D),
      ∃ (b : H →ₐ[R] Localization.Away t) (c : H →ₐ[R] T),
        (WithConv.toConv g * WithConv.toConv ((IsScalarTower.toAlgHom R T D).comp c)).ofConv =
          (i.restrictScalars R).comp b

section
variable {R K H A : Type u} [CommRing R] [Field K] [Algebra R K]
  [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

-- A generic trivialization supplies a point by evaluation at the identity.
lemma pointOverField {ρ : A →ₐ[R] A ⊗[R] H} (hg : IsTrivialTorsor (baseChangeAction K ρ)) :
    Nonempty (A →ₐ[R] K) := by
  obtain ⟨e, _⟩ := hg
  exact ⟨((Bialgebra.counitAlgHom K (K ⊗[R] H)).comp e.toAlgHom |>.restrictScalars R).comp
    includeRight⟩

variable {B C D : Type u} [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]

lemma pair_tmul (x : A →ₐ[R] D) (y : B →ₐ[R] D) (a : A) (b : B) :
    productMap x y (a ⊗ₜ[R] b) = x a * y b := productMap_apply_tmul ..

lemma pair_left (x : A →ₐ[R] D) (y : B →ₐ[R] D) (a : A) :
    productMap x y (includeLeft (S := R) a) = x a := by
  change productMap x y (a ⊗ₜ[R] (1 : B)) = _
  rw [pair_tmul, map_one, mul_one]

lemma pair_right (x : A →ₐ[R] D) (y : B →ₐ[R] D) (b : B) :
    productMap x y (includeRight b) = y b := by
  change productMap x y ((1 : A) ⊗ₜ[R] b) = _
  rw [pair_tmul, map_one, one_mul]

lemma pair_unique (x : A →ₐ[R] D) (y : B →ₐ[R] D) (f : A ⊗[R] B →ₐ[R] D)
    (hl : ∀ a, f (includeLeft (S := R) a) = x a) (hr : ∀ b, f (includeRight b) = y b) :
    f = productMap x y := by
  apply Algebra.TensorProduct.ext
  · exact AlgHom.ext fun a => (hl a).trans (pair_left x y a).symm
  · exact AlgHom.ext fun b => (hr b).trans (pair_right x y b).symm

-- Evaluate the inverse of the canonical map at the pair of points (x,y).
set_option maxHeartbeats 600000 in
lemma exists_move {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ) (x y : A →ₐ[R] D) :
    ∃ g : H →ₐ[R] D, (productMap x g).comp ρ = y := by
  let e : A ⊗[R] A ≃ₐ[R] A ⊗[R] H := AlgEquiv.ofBijective _ ht.simplyTransitive
  let f := (productMap x y).comp e.symm.toAlgHom
  have hf (u : A ⊗[R] A) : f (productMap (includeLeft : A →ₐ[R] A ⊗[R] H) ρ u) = productMap x y u :=
    congrArg (productMap x y) (e.symm_apply_apply u)
  have hleft (a : A) : f (includeLeft (S := R) a) = x a := by
    have he := hf (includeLeft (S := R) a)
    rw [pair_left, pair_left] at he
    exact he
  have hright (a : A) : f (ρ a) = y a := by
    have he := hf (includeRight a)
    rw [pair_right, pair_right] at he
    exact he
  refine ⟨f.comp includeRight, ?_⟩
  have h := pair_unique x (f.comp includeRight) f hleft (fun _ => rfl)
  rw [← h]
  exact AlgHom.ext hright

lemma pair_comp (x : A →ₐ[R] D) (g : B →ₐ[R] D) (f : D →ₐ[R] C) :
    f.comp (productMap x g) = productMap (f.comp x) (f.comp g) := by
  apply pair_unique
  · intro a
    simp only [AlgHom.comp_apply, pair_left]
  · intro b
    simp only [AlgHom.comp_apply, pair_right]

lemma move_comp (ρ : A →ₐ[R] A ⊗[R] H) (x : A →ₐ[R] D) (g : H →ₐ[R] D)
    (f : D →ₐ[R] C) :
    f.comp ((productMap x g).comp ρ) = (productMap (f.comp x) (f.comp g)).comp ρ := by
  rw [← AlgHom.comp_assoc, pair_comp]

lemma move_inj {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ) (x : A →ₐ[R] D) :
    Function.Injective (fun g : H →ₐ[R] D => (productMap x g).comp ρ) := by
  intro g h eq
  let can := productMap (includeLeft : A →ₐ[R] A ⊗[R] H) ρ
  have sur : Function.Surjective can := ht.simplyTransitive.2
  have hep : (productMap x g).comp can = (productMap x h).comp can := by
    apply Algebra.TensorProduct.ext
    · ext a
      simp only [AlgHom.comp_apply, can, pair_left]
    · apply AlgHom.ext
      intro a
      change productMap x g (can (includeRight a)) = productMap x h (can (includeRight a))
      rw [show can (includeRight a) = ρ a from pair_right _ _ a]
      exact DFunLike.congr_fun eq a
  apply AlgHom.ext
  intro b
  obtain ⟨z, hz⟩ := sur (includeRight b)
  have he : productMap x g (can z) = productMap x h (can z) := DFunLike.congr_fun hep z
  rwa [hz, pair_right, pair_right] at he

lemma pair_assoc (x : A →ₐ[R] D) (g : H →ₐ[R] D) (h : H →ₐ[R] D)
    (z : A ⊗[R] H) (b : H) :
    productMap x (productMap g h) (TensorProduct.assoc R A H H (z ⊗ₜ[R] b)) =
      productMap x g z * h b := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a d => rw [TensorProduct.assoc_tmul, pair_tmul, pair_tmul, pair_tmul, mul_assoc]
  | add z₁ z₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂, map_add, add_mul]

-- The product of two translations agrees with convolution, by coassociativity.
set_option maxHeartbeats 600000 in
lemma move_assoc {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ)
    (x : A →ₐ[R] D) (g h : H →ₐ[R] D) :
    (productMap ((productMap x g).comp ρ) h).comp ρ =
      (productMap x ((productMap g h).comp (Bialgebra.comulAlgHom R H))).comp ρ := by
  have left (z : A ⊗[R] H) :
      productMap x (productMap g h) (TensorProduct.assoc R A H H (ρ.toLinearMap.rTensor H z)) =
        productMap ((productMap x g).comp ρ) h z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, pair_assoc, pair_tmul]
      rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  have right (z : A ⊗[R] H) :
      productMap x (productMap g h) ((Coalgebra.comul (R := R) (A := H)).lTensor A z) =
        productMap x ((productMap g h).comp (Bialgebra.comulAlgHom R H)) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, pair_tmul, pair_tmul]
      rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  apply AlgHom.ext
  intro a
  change productMap ((productMap x g).comp ρ) h (ρ a) =
      productMap x ((productMap g h).comp (Bialgebra.comulAlgHom R H)) (ρ a)
  rw [← left, ← right]
  exact congrArg (productMap x (productMap g h)) (DFunLike.congr_fun ht.action.coassoc a)

lemma scalar_comp (p : A →ₐ[R] R) (f : B →ₐ[R] C) :
    f.comp ((Algebra.ofId R B).comp p) = (Algebra.ofId R C).comp p := by
  exact AlgHom.ext fun a => f.commutes (p a)

lemma orbit_comp (ρ : A →ₐ[R] A ⊗[R] H) (p : A →ₐ[R] R) (f : H →ₐ[R] D) :
    f.comp ((productMap ((Algebra.ofId R H).comp p) (AlgHom.id R H)).comp ρ) =
      (productMap ((Algebra.ofId R D).comp p) f).comp ρ := by
  rw [move_comp, scalar_comp]
  rfl

-- Apply transitivity to the universal point and freeness to obtain both inverse identities.
lemma orbit_bij {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ) (p : A →ₐ[R] R) :
    Function.Bijective ((productMap ((Algebra.ofId R H).comp p) (AlgHom.id R H)).comp ρ) := by
  obtain ⟨g, hg⟩ := exists_move ht ((Algebra.ofId R A).comp p) (AlgHom.id R A)
  let e := (productMap ((Algebra.ofId R H).comp p) (AlgHom.id R H)).comp ρ
  have h1 : g.comp e = AlgHom.id R A := (orbit_comp ρ p g).trans hg
  have h2 : e.comp g = AlgHom.id R H := by
    apply move_inj ht ((Algebra.ofId R H).comp p)
    change (productMap ((Algebra.ofId R H).comp p) (e.comp g)).comp ρ =
      (productMap ((Algebra.ofId R H).comp p) (AlgHom.id R H)).comp ρ
    rw [← orbit_comp ρ p (e.comp g), AlgHom.comp_assoc e g e, h1]
    rfl
  exact ⟨Function.LeftInverse.injective (g := g) (fun a => DFunLike.congr_fun h1 a),
    Function.RightInverse.surjective (g := g) (fun b => DFunLike.congr_fun h2 b)⟩

lemma pair_id (R H : Type u) [CommRing R] [CommRing H] [Algebra R H] :
    productMap (includeLeft : H →ₐ[R] H ⊗[R] H) includeRight = AlgHom.id R _ :=
  (pair_unique _ _ _ (fun _ => rfl) (fun _ => rfl)).symm

set_option maxHeartbeats 600000 in
lemma trivial_of_point {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ) (p : A →ₐ[R] R) :
    IsTrivialTorsor ρ := by
  let e := (productMap ((Algebra.ofId R H).comp p) (AlgHom.id R H)).comp ρ
  let l : H →ₐ[R] H ⊗[R] H := includeLeft
  let r : H →ₐ[R] H ⊗[R] H := includeRight
  have hm : Algebra.TensorProduct.map e (AlgHom.id R H) = productMap (l.comp e) r := by
    apply pair_unique
    · intro a
      change Algebra.TensorProduct.map e (AlgHom.id R H) (a ⊗ₜ[R] (1 : H)) = e a ⊗ₜ[R] (1 : H)
      rw [map_tmul, AlgHom.id_apply]
    · intro b
      change Algebra.TensorProduct.map e (AlgHom.id R H) ((1 : A) ⊗ₜ[R] b) = (1 : H) ⊗ₜ[R] b
      rw [map_tmul, map_one, AlgHom.id_apply]
  refine ⟨AlgEquiv.ofBijective e (orbit_bij ht p), fun a => ?_⟩
  change Algebra.TensorProduct.map e (AlgHom.id R H) (ρ a) = Coalgebra.comul (R := R) (e a)
  rw [hm, show l.comp e = _ from orbit_comp ρ p l]
  have h := move_assoc ht ((Algebra.ofId R (H ⊗[R] H)).comp p) l r
  rw [← orbit_comp ρ p ((productMap l r).comp (Bialgebra.comulAlgHom R H))] at h
  have hh : productMap l r = AlgHom.id R _ := pair_id R H
  rw [hh] at h
  exact DFunLike.congr_fun h a

-- Over the faithfully flat torsor itself, the canonical map identifies it with the smooth group.
lemma smoothTorsor {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ) (hr : IsReductiveGroupScheme R H) :
    Algebra.Smooth R A := by
  have := ht.faithfullyFlat
  have := hr.1
  let e : A ⊗[R] A ≃ₐ[R] A ⊗[R] H := AlgEquiv.ofBijective _ ht.simplyTransitive
  let e' : A ⊗[R] A ≃ₐ[A] A ⊗[R] H :=
    { e.toRingEquiv with
      commutes' := fun a => by
        change productMap (includeLeft : A →ₐ[R] A ⊗[R] H) ρ (includeLeft (S := R) a) = _
        exact pair_left _ _ a }
  have : Algebra.Smooth A (A ⊗[R] A) := Algebra.Smooth.of_equiv e'.symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat A

end

section
variable {R K H A : Type} [CommRing R] [Field K] [Algebra R K]
  [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

variable {B C D : Type} [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]

-- If y = xg on the overlap, a factorization gc = b gives xb = yc.
lemma patchSections {ρ : A →ₐ[R] A ⊗[R] H} (ht : IsTorsor ρ)
    (x : A →ₐ[R] B) (y : A →ₐ[R] C) (i : B →ₐ[R] D) (j : C →ₐ[R] D)
    (fac : ∀ g : H →ₐ[R] D, ∃ (b : H →ₐ[R] B) (c : H →ₐ[R] C),
      (WithConv.toConv g * WithConv.toConv (j.comp c)).ofConv = i.comp b) :
    ∃ (x' : A →ₐ[R] B) (y' : A →ₐ[R] C), i.comp x' = j.comp y' := by
  obtain ⟨g, hg⟩ := exists_move ht (i.comp x) (j.comp y)
  obtain ⟨b, c, h⟩ := fac g
  have he : (productMap g (j.comp c)).comp (Bialgebra.comulAlgHom R H) = i.comp b := by
    rw [← h]
    apply AlgHom.ext
    intro z
    rw [AlgHom.convMul_apply]
    rfl
  refine ⟨(productMap x b).comp ρ, (productMap y c).comp ρ, ?_⟩
  rw [move_comp, move_comp, ← hg, move_assoc ht, he]

variable {S : Type} [CommRing S]

lemma adic_divisibility (t a : S) (n : ℕ)
    (h : algebraMap S (AdicCompletion (Ideal.span ({t} : Set S)) S) (t ^ n) ∣
      algebraMap S (AdicCompletion (Ideal.span ({t} : Set S)) S) a) : t ^ n ∣ a := by
  let I := Ideal.span ({t} : Set S)
  have he : (Ideal.Quotient.mk (I ^ n)) (t ^ n) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    dsimp [I]
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  have hh := map_dvd (AdicCompletion.evalₐ I n) h
  rw [AlgHom.commutes, AlgHom.commutes] at hh
  change (Ideal.Quotient.mk (I ^ n)) (t ^ n) ∣ (Ideal.Quotient.mk (I ^ n)) a at hh
  rw [he, zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem] at hh
  dsimp [I] at hh
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh

-- A fraction in S[1/t] agreeing with a formal section has no pole.
-- Test divisibility modulo a power large enough to absorb the localization equality.
set_option maxHeartbeats 800000 in
lemma open_intersection [IsDomain S] (t : S) (ht : t ≠ 0) :
    let T := AdicCompletion (Ideal.span ({t} : Set S)) S
    let D' := Localization.Away (algebraMap S T t)
    ∀ (i : Localization.Away t →ₐ[S] D') (x : Localization.Away t) (y : T),
      i x = algebraMap T D' y → ∃ s, algebraMap S (Localization.Away t) s = x := by
  intro T D' i x y eq
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
  have eq' : algebraMap T D' (algebraMap S T a) =
      algebraMap T D' (y * (algebraMap S T t) ^ n) := by
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply S T D',
      ← IsScalarTower.algebraMap_apply S T D', ← i.commutes, ← ha, map_mul,
      eq, map_pow, i.commutes]
  obtain ⟨⟨z, m, hm⟩, he⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap S T t)) D').mp eq'
  change z * algebraMap S T a = z * (y * (algebraMap S T t) ^ n) at he
  subst z
  have hd : t ^ (m + n) ∣ t ^ m * a := by
    apply adic_divisibility
    refine ⟨y, ?_⟩
    rw [map_mul, map_pow, he, pow_add, map_mul, map_pow, map_pow]
    ac_rfl
  obtain ⟨s, hs⟩ := hd
  rw [pow_add, mul_assoc] at hs
  have ha' := mul_left_cancel₀ (pow_ne_zero m ht) hs
  refine ⟨s, ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).pow n).mul_right_cancel
  rw [ha, ha', map_mul, map_pow, mul_comm]

lemma descend_range [Algebra R S] (u : S →ₐ[R] B) (hu : Function.Injective u)
    (x : A →ₐ[R] B) (hx : ∀ a, ∃ s, u s = x a) : Nonempty (A →ₐ[R] S) :=
  ⟨(AlgEquiv.ofInjective u hu).symm.toAlgHom.comp (x.codRestrict u.range hx)⟩

lemma generic_injection [Algebra R S] [IsDomain S] {U : Type} [CommRing U]
    [IsDomain U] [Algebra R U] (i : S →ₐ[R] U) (hi : Function.Injective i)
    (x : A →ₐ[R] FractionRing S) : Nonempty (A →ₐ[R] FractionRing U) := by
  let f : S →ₐ[R] FractionRing U := (IsScalarTower.toAlgHom R U (FractionRing U)).comp i
  have hf : Function.Injective f := (IsFractionRing.injective U (FractionRing U)).comp hi
  exact ⟨(IsFractionRing.liftAlgHom (K := FractionRing S) (g := f) hf).comp x⟩

lemma localGeneric [Algebra R S] [IsDomain S] (p : Ideal S) [p.IsPrime]
    (x : A →ₐ[R] FractionRing S) :
    Nonempty (A →ₐ[R] FractionRing (Localization.AtPrime p)) :=
  generic_injection (IsScalarTower.toAlgHom R S (Localization.AtPrime p))
    (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors) x

lemma point_field [Algebra R S] [IsDomain S] (hs : IsField S) (x : A →ₐ[R] FractionRing S) :
    Nonempty (A →ₐ[R] S) := by
  apply descend_range (IsScalarTower.toAlgHom R S (FractionRing S))
    (IsFractionRing.injective S (FractionRing S)) x
  exact fun a => IsFractionRing.surjective_iff_isField.mpr hs (x a)

lemma dvr_localization [IsDomain S] [IsNoetherianRing S] (t : S) (ht : t ≠ 0)
    [hp : (Ideal.span ({t} : Set S)).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({t} : Set S))) := by
  let I := Ideal.span ({t} : Set S)
  let V := Localization.AtPrime I
  have hm : IsLocalRing.maximalIdeal V = Ideal.span ({algebraMap S V t} : Set V) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I V]
    dsimp [I]
    rw [Ideal.map_span, Set.image_singleton]
  have hn : ¬ IsField V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    intro hz
    exact ht (IsLocalization.injective V I.primeCompl_le_nonZeroDivisors (hz.trans (map_zero _).symm))
  apply ((IsDiscreteValuationRing.TFAE V hn).out 0 4).mpr
  change (IsLocalRing.maximalIdeal V).IsPrincipal
  rw [hm]
  exact ⟨_, rfl⟩

lemma residue_point [Algebra R S] (I : Ideal S) [I.IsPrime]
    (x : A →ₐ[R] IsLocalRing.ResidueField (Localization.AtPrime I)) :
    Nonempty (A →ₐ[R] FractionRing (S ⧸ I)) := by
  have : IsFractionRing (S ⧸ I) I.ResidueField := inferInstance
  have : IsScalarTower R (S ⧸ I) I.ResidueField := inferInstance
  let f := IsScalarTower.toAlgHom R (S ⧸ I) (FractionRing (S ⧸ I))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  exact ⟨(IsFractionRing.liftAlgHom (K := I.ResidueField) (g := f) hf).comp x⟩

-- At the generic point of the divisor the local ring is a DVR.
lemma specialize_parameter {ρ : A →ₐ[R] A ⊗[R] H} (hr : IsReductiveGroupScheme R H)
    (ht : IsTorsor ρ) (h2 : H2) [Algebra R S] [IsDomain S] [IsNoetherianRing S]
    (t : S) (ht0 : t ≠ 0) [(Ideal.span ({t} : Set S)).IsPrime]
    (x : A →ₐ[R] FractionRing S) :
    Nonempty (A →ₐ[R] FractionRing (S ⧸ Ideal.span ({t} : Set S))) := by
  let I := Ideal.span ({t} : Set S)
  have := dvr_localization t ht0
  obtain ⟨y⟩ := h2 R H hr A ρ ht (Localization.AtPrime I) (localGeneric I x)
  exact residue_point I y

lemma slice_rank_lt [IsRegularLocalRing S] [IsDomain S] (t : S) (ht : t ≠ 0)
    [IsRegularLocalRing (S ⧸ Ideal.span ({t} : Set S))] :
    (IsLocalRing.maximalIdeal (S ⧸ Ideal.span ({t} : Set S))).spanFinrank <
      (IsLocalRing.maximalIdeal S).spanFinrank := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero ht)
  rw [← (isRegularLocalRing_iff S).mp inferInstance,
    ← (isRegularLocalRing_iff (S ⧸ Ideal.span ({t} : Set S))).mp inferInstance] at h
  exact_mod_cast h

lemma open_rank_lt [IsRegularLocalRing S] (p : Ideal S) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] (t : S)
    (hm : t ∈ IsLocalRing.maximalIdeal S) (hn : t ∉ p) :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)).spanFinrank <
      (IsLocalRing.maximalIdeal S).spanFinrank := by
  have hp : p < IsLocalRing.maximalIdeal S :=
    lt_of_le_not_ge (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
      (fun h => hn (h hm))
  have h : ringKrullDim (Localization.AtPrime p) < ringKrullDim S := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime_of_isPrime hp)
  rw [← (isRegularLocalRing_iff S).mp inferInstance,
    ← (isRegularLocalRing_iff (Localization.AtPrime p)).mp inferInstance] at h
  exact_mod_cast h

lemma section_local_open [Algebra R S] (t : S) [IsLocalRing (Localization.Away t)]
    (hv : ∀ (p : Ideal S) [p.IsPrime], t ∉ p → Nonempty (A →ₐ[R] Localization.AtPrime p)) :
    Nonempty (A →ₐ[R] Localization.Away t) := by
  let U := Localization.Away t
  let p := (IsLocalRing.maximalIdeal U).comap (algebraMap S U)
  have hp (a : S) : a ∉ p ↔ IsUnit (algebraMap S U a) := by
    simp only [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  have ht : t ∉ p := (hp t).mpr (IsLocalization.Away.algebraMap_isUnit t)
  have hu : ∀ z : p.primeCompl, IsUnit (Algebra.ofId S U z.val) :=
    fun z => (hp z.val).mp z.property
  let f : Localization.AtPrime p →ₐ[S] U :=
    IsLocalization.liftAlgHom (M := p.primeCompl) (f := Algebra.ofId S U) hu
  obtain ⟨x⟩ := hv p ht
  exact ⟨(f.restrictScalars R).comp x⟩

-- Keep the original coaction over R and vary the test algebra S. The induction
-- supplies a section on the divisor and one at every prime on its complement.
set_option maxHeartbeats 1400000 in
lemma section_by_induction {ρ : A →ₐ[R] A ⊗[R] H} (hr : IsReductiveGroupScheme R H)
    (ht : IsTorsor ρ) (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) : ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [Algebra R S], IsDomain S →
      (IsLocalRing.maximalIdeal S).spanFinrank = n → Nonempty (A →ₐ[R] FractionRing S) →
      Nonempty (A →ₐ[R] S) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S _ _ _ dom hn hx
    by_cases hf : IsField S
    · exact point_field hf hx.some
    obtain ⟨t, ht0, htm, hp, hrq, ho⟩ := h1 S hf
    let I := Ideal.span ({t} : Set S)
    have hdq := slice_rank_lt t ht0
    have hq : Nonempty (A →ₐ[R] S ⧸ I) :=
      ih _ (hdq.trans_eq hn) (S ⧸ I) inferInstance rfl (specialize_parameter hr ht h2 t ht0 hx.some)
    have hv : ∀ (p : Ideal S) [p.IsPrime], t ∉ p → Nonempty (A →ₐ[R] Localization.AtPrime p) := by
      intro p _ np
      have hu := ho p np
      have hdu := open_rank_lt p t htm np
      exact ih _ (hdu.trans_eq hn) (Localization.AtPrime p) inferInstance rfl (localGeneric p hx.some)
    have := smoothTorsor ht hr
    obtain ⟨y, _⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq hq.some
    have hxopen : Nonempty (A →ₐ[R] Localization.Away t) := by
      by_cases hu : IsLocalRing (Localization.Away t)
      · exact section_local_open t hv
      · exact h3 R H hr A ρ ht S t ht0 htm hp hrq hu hv ⟨y⟩
    obtain ⟨x⟩ := hxopen
    let T := AdicCompletion I S
    let U := Localization.Away t
    let V := Localization.Away (algebraMap S T t)
    have : IsLocalization.Away ((Algebra.ofId S T) t) V := by
      change IsLocalization.Away (algebraMap S T t) (Localization.Away (algebraMap S T t))
      infer_instance
    let i : U →ₐ[S] V := IsLocalization.Away.mapₐ U V (Algebra.ofId S T) t
    obtain ⟨x', y', eq⟩ := patchSections ht x y (i.restrictScalars R)
      (IsScalarTower.toAlgHom R T V) (h4 R H hr S t ht0 htm hp hrq i)
    refine descend_range (IsScalarTower.toAlgHom R S U)
      (IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)) x' ?_
    exact fun a => open_intersection t ht0 i (x' a) (y' a) (DFunLike.congr_fun eq a)

end

end

section
open scoped TensorProduct BigOperators
open OMA.S_grothendieck_serre_conjecture
namespace GSSmall

-- Size transfer. Put countably many coefficients, maximal ideal generators,
-- and elements separating a prime chain inside a small regular local ring.
-- Closing under generators of relation modules gives flatness.

variable {R : Type u} [CommRing R]
lemma close_small {X : Type u} (a : Set X) (ha : a.Countable)
    (F : (n : ℕ) → (Fin n → X) → Set X)
    (hf : ∀ n x, (F n x).Countable) :
    ∃ s : Set X, a ⊆ s ∧ s.Countable ∧
      ∀ n (x : Fin n → X), (∀ i, x i ∈ s) → F n x ⊆ s := by
  let step (b : Set X) := b ∪ ⋃ n, ⋃ x : Fin n → b, F n (Subtype.val ∘ x)
  have hc (b : Set X) (hb : b.Countable) : (step b).Countable := by
    have := hb.to_subtype
    exact hb.union (Set.countable_iUnion fun n => Set.countable_iUnion fun x => hf _ _)
  let r : ℕ → Set X := Nat.rec a (fun _ b => step b)
  have hr (k : ℕ) : (r k).Countable := by
    induction k with
    | zero => exact ha
    | succ k ih => exact hc _ ih
  have hm : Monotone r := monotone_nat_of_le_succ fun k => Set.subset_union_left
  refine ⟨⋃ k, r k, Set.subset_iUnion r 0, Set.countable_iUnion hr, ?_⟩
  intro n x hx
  choose j hj using fun i => Set.mem_iUnion.mp (hx i)
  let k := Finset.univ.sup j
  let y : Fin n → r k := fun i =>
    ⟨x i, (hm (Finset.le_sup (f := j) (Finset.mem_univ i))) (hj i)⟩
  intro z hz
  apply Set.mem_iUnion.mpr
  refine ⟨k+1, Or.inr (Set.mem_iUnion.mpr ⟨n, ?_⟩)⟩
  exact Set.mem_iUnion.mpr ⟨y, hz⟩

lemma relation_rows [IsNoetherianRing R] (n : ℕ) (f : Fin n → R) :
    ∃ k : ℕ, ∃ a : Fin k → Fin n → R,
      (∀ j, ∑ i, f i * a j i = 0) ∧
      ∀ x : Fin n → R, ∑ i, f i * x i = 0 → ∃ y : Fin k → R,
        ∀ i, x i = ∑ j, a j i * y j := by
  let l : (Fin n → R) →ₗ[R] R := ∑ i, f i • LinearMap.proj i
  have hl (x : Fin n → R) : l x = ∑ i, f i * x i := by
    simp [l, LinearMap.sum_apply]
  obtain ⟨k, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.ker l))
  refine ⟨k,a,fun j => ?_,fun x hx => ?_⟩
  · rw [← hl, ← LinearMap.mem_ker, ← ha]
    exact Submodule.subset_span (Set.mem_range_self j)
  · have hx' : x ∈ Submodule.span R (Set.range a) := by
      rwa [ha, LinearMap.mem_ker, hl]
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx'
    refine ⟨y, fun i => ?_⟩
    rw [← hy]
    simp [Finset.sum_apply, mul_comm]

lemma closed_subring (d : Set R) (hd : d.Countable)
    (F : (n : ℕ) → (Fin n → R) → Set R) (hf : ∀ n x, (F n x).Countable) :
    ∃ S : Subring R, d ⊆ S ∧ Countable S ∧
      (∀ x : S, IsUnit (x : R) → IsUnit x) ∧
      ∀ n (f : Fin n → S), F n (Subtype.val ∘ f) ⊆ S := by
  classical
  let inv (x : R) := if h : IsUnit x then ↑(h.unit⁻¹) else (0 : R)
  let G (n : ℕ) (x : Fin n → R) : Set R :=
    F n x ∪ ⋃ i, ⋃ j, ({x i + x j, x i * x j, -x i, inv (x i)} : Set R)
  have hg (n) (x) : (G n x).Countable :=
    (hf n x).union (Set.countable_iUnion fun i => Set.countable_iUnion fun j => by
      exact (by simp : ({x i + x j, x i * x j, -x i, inv (x i)} : Set R).Finite).countable)
  obtain ⟨s,hs,hc,hf'⟩ := close_small (insert 0 (insert 1 d)) ((hd.insert 1).insert 0) G hg
  have key (x y : R) (hx : x ∈ s) (hy : y ∈ s) :
      ({x+y, x*y, -x, inv x} : Set R) ⊆ s := by
    let f : Fin 2 → R := ![x,y]
    have h (i : Fin 2) : f i ∈ s := by
      fin_cases i
      · exact hx
      · exact hy
    intro z hz
    exact hf' 2 f h (Or.inr (Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨1,hz⟩⟩))
  let S : Subring R :=
    { carrier := s
      zero_mem' := hs (by simp)
      one_mem' := hs (by simp)
      add_mem' := fun {x y} hx hy => key x y hx hy (by simp)
      neg_mem' := fun {x} hx => key x x hx hx (by simp)
      mul_mem' := fun {x y} hx hy => key x y hx hy (by simp) }
  refine ⟨S, fun z hz => hs (by simp [hz]), hc.to_subtype, ?_, ?_⟩
  · intro x hx
    let y : S := ⟨inv x, key x x x.property x.property (by simp)⟩
    apply IsUnit.of_mul_eq_one y
    apply Subtype.ext
    change (x : R) * inv (x : R) = (1 : R)
    simp [inv, hx]
  · intro n f z hz
    exact hf' n (Subtype.val ∘ f) (fun i => (f i).property) (Or.inl hz)

lemma small_flat [IsNoetherianRing R] (d : Set R) (hd : d.Countable) :
    ∃ S : Subring R, d ⊆ S ∧ Countable S ∧ IsLocalHom (algebraMap S R) ∧ Module.Flat S R := by
  choose k a ha hx using relation_rows (R := R)
  let F (n : ℕ) (f : Fin n → R) := Set.range (fun z : Fin (k n f) × Fin n => a n f z.1 z.2)
  obtain ⟨S,hs,hc,hu,hF⟩ := closed_subring d hd F (fun n f => Set.countable_range _)
  refine ⟨S,hs,hc,⟨hu⟩, Module.Flat.iff_forall_isTrivialRelation.mpr ?_⟩
  intro n f x hx'
  let g : Fin n → R := Subtype.val ∘ f
  let b (i : Fin n) (j : Fin (k n g)) : S :=
    ⟨a n g j i, hF n f (Set.mem_range.mpr ⟨(j,i),rfl⟩)⟩
  obtain ⟨y,hy⟩ := hx n g x hx'
  refine ⟨k n g,b,y,hy,fun j => ?_⟩
  apply S.subtype_injective
  rw [map_sum, map_zero]
  exact ha n g j

lemma small_local [IsNoetherianRing R] [IsLocalRing R] (d : Set R) (hd : d.Countable) :
    ∃ S : Subring R, d ⊆ S ∧ Countable S ∧ IsLocalHom (algebraMap S R) ∧
      IsLocalRing S ∧ Module.FaithfullyFlat S R ∧ IsNoetherianRing S := by
  obtain ⟨S,hs,hc,hu,hf⟩ := small_flat d hd
  have hl : IsLocalRing S := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    have hx := IsLocalRing.isUnit_or_isUnit_one_sub_self (algebraMap S R x)
    rw [← map_one (algebraMap S R), ← map_sub] at hx
    exact hx.imp (hu.map_nonunit _) (hu.map_nonunit _)
  have hff : Module.FaithfullyFlat S R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨S,hs,hc,hu,hl,hff,?_⟩
  exact ⟨fun I => Ideal.FG.of_FG_map_of_faithfullyFlat (S := R) (IsNoetherian.noetherian _)⟩

open Order
lemma keep_dim [IsLocalRing R] [IsNoetherianRing R] :
    ∃ d : Set R, d.Countable ∧ ∀ S : Subring R, d ⊆ S → ringKrullDim R ≤ ringKrullDim S := by
  let p := LTSeries.longestOf (PrimeSpectrum R)
  have h (i : Fin p.length) : ∃ x : R, x ∈ (p i.succ).asIdeal ∧ x ∉ (p i.castSucc).asIdeal :=
    Set.not_subset.mp ((p.step i).not_ge)
  choose f hf using h
  refine ⟨Set.range f, Set.countable_range _, fun S hs => ?_⟩
  let q : LTSeries (PrimeSpectrum S) :=
    { length := p.length
      toFun := fun i => PrimeSpectrum.comap S.subtype (p i)
      step := fun i => by
        change (p i.castSucc).asIdeal.comap S.subtype < (p i.succ).asIdeal.comap S.subtype
        apply lt_of_le_not_ge
        · exact Ideal.comap_mono (show (p i.castSucc).asIdeal ≤ (p i.succ).asIdeal from (p.step i).le)
        · intro he
          have ht : (⟨f i,hs (Set.mem_range_self i)⟩ : S) ∈
              (p i.succ).asIdeal.comap S.subtype := (hf i).1
          exact (hf i).2 (he ht) }
  rw [ringKrullDim, krullDim_eq_length_of_finiteDimensionalOrder]
  exact LTSeries.length_le_krullDim q

open IsLocalRing
lemma small_regular [IsRegularLocalRing R] (d : Set R) (hd : d.Countable) :
    ∃ S : Subring R, d ⊆ S ∧ Countable S ∧ IsLocalHom (algebraMap S R) ∧
      IsRegularLocalRing S ∧ Module.FaithfullyFlat S R := by
  obtain ⟨b,hb',hb⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  obtain ⟨c,hc,hc'⟩ := keep_dim (R := R)
  obtain ⟨S,hs,hct,hlo,hl,ff,hn⟩ := small_local (d ∪ c ∪ (b : Set R))
    ((hd.union hc).union b.finite_toSet.countable)
  have hdim := hc' S (fun x hx => hs (Or.inl (Or.inr hx)))
  let g : b → S := fun z => ⟨z,hs (Or.inr z.property)⟩
  have hg : algebraMap S R '' (Set.range g) = (b : Set R) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z,rfl⟩, rfl⟩
      exact z.property
    · intro hx
      exact ⟨g ⟨x,hx⟩,Set.mem_range_self _,rfl⟩
  have hm : Ideal.span (Set.range g) = maximalIdeal S := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := R) (Ideal.span (Set.range g)),
        Ideal.map_span,hg,← Ideal.submodule_span_eq, hb, maximalIdeal_comap]
  refine ⟨S,fun x hx => hs (Or.inl (Or.inl hx)),hct,hlo,?_,ff⟩
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  refine le_trans ?_ hdim
  rw [← (isRegularLocalRing_iff R).mp inferInstance, ← hm, ← hb', Nat.cast_le]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range g)).trans
    (by rw [← Set.ncard_image_of_injective (Set.range g) S.subtype_injective]
        change (algebraMap S R '' Set.range g).ncard ≤ _
        rw [hg, Set.ncard_coe_finset])

lemma factorThrough {T S : Type*} [CommRing T] [CommRing S]
    (f : T →+* R) (g : S →+* R) (hg : Function.Injective g)
    (h : Set.range f ⊆ Set.range g) :
    ∃ j : T →+* S, ∀ x, g (j x) = f x := by
  choose j hj using fun x => h (Set.mem_range_self x)
  exact ⟨{ toFun := j
           map_zero' := hg (by rw [hj, map_zero, map_zero])
           map_one' := hg (by rw [hj, map_one, map_one])
           map_add' := fun x y => hg (by rw [hj,map_add,map_add,hj,hj])
           map_mul' := fun x y => hg (by rw [hj,map_mul,map_mul,hj,hj]) }, hj⟩

lemma modelOver {T : Type*} [CommRing T] [Algebra T R] (U : Type*) [CommRing U]
    [Algebra T U] [Algebra.Smooth T U] (S : Type) [CommRing S] [Algebra S R]
    (hi : Function.Injective (algebraMap S R))
    (h : Set.range (algebraMap T R) ⊆ Set.range (algebraMap S R)) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra S V), Algebra.Smooth S V ∧
      Nonempty ((R ⊗[T] U) ≃ₐ[R] R ⊗[S] V) := by
  obtain ⟨j, hj⟩ := factorThrough _ _ hi h
  let : Algebra T S := j.toAlgebra
  have : IsScalarTower T S R := IsScalarTower.of_algebraMap_eq fun x => (hj x).symm
  let V := S ⊗[T] U
  have hs : Algebra.Smooth S V := inferInstance
  have hsmall : Small.{0} V := Algebra.FiniteType.small (R := S) (S := V)
  let e : V ≃ₐ[S] Shrink.{0} V := (Shrink.algEquiv S V).symm
  refine ⟨Shrink.{0} V, inferInstance, inferInstance, Algebra.Smooth.of_equiv e, ?_⟩
  exact ⟨(Algebra.TensorProduct.cancelBaseChange T S R R U).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e)⟩

lemma ctFiniteType (T : Type*) [CommRing T] [Algebra.FiniteType ℤ T] :
    Countable T := by
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := T)).mp inferInstance
  have : Countable (MvPolynomial (Fin n) ℤ) := by
    cases n with
    | zero => exact (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).injective.countable
    | succ n =>
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [MvPolynomial.cardinalMk_eq_max]
      exact sup_le (sup_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
        (Cardinal.mk_le_aleph0_iff.mpr inferInstance)) le_rfl
  exact hf.countable

lemma smoothSmall (B : Type*) [CommRing B] [Algebra R B] [Algebra.Smooth R B] :
    ∃ d : Set R, d.Countable ∧ ∀ (S : Type) [CommRing S] [Algebra S R],
      Function.Injective (algebraMap S R) → d ⊆ Set.range (algebraMap S R) →
      ∃ (V : Type) (_ : CommRing V) (_ : Algebra S V), Algebra.Smooth S V ∧
        Nonempty (B ≃ₐ[R] R ⊗[S] V) := by
  obtain ⟨T,U,_,_,ht,hu,⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  have : Algebra.FiniteType ℤ T := (Subalgebra.fg_iff_finiteType T).mp ht
  have := ctFiniteType T
  refine ⟨Set.range (algebraMap T R), Set.countable_range _, ?_⟩
  intro S _ _ hi hh
  obtain ⟨V,_,_,hs,⟨e'⟩⟩ := modelOver U S hi hh
  exact ⟨V,_,_,hs,⟨e.trans e'⟩⟩

lemma small_base [IsRegularLocalRing R] (d : Set R) (hd : d.Countable) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra S R),
      Countable S ∧ IsRegularLocalRing S ∧ Module.FaithfullyFlat S R ∧
      Function.Injective (algebraMap S R) ∧ d ⊆ Set.range (algebraMap S R) := by
  obtain ⟨T,hsub,hc,hl,hr,ff⟩ := small_regular d hd
  have : Small.{0} T := Countable.toSmall T
  let S := Shrink.{0} T
  let e : S ≃+* T := Shrink.ringEquiv T
  let : Algebra S T := e.toRingHom.toAlgebra
  let : Algebra S R := (T.subtype.comp e.toRingHom).toAlgebra
  have : IsScalarTower S (↥T) R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : Function.Bijective (algebraMap S T) := e.bijective
  let e' : S ≃ₐ[S] T := AlgEquiv.ofBijective (Algebra.ofId S T) he
  have : Module.FaithfullyFlat S T := Module.FaithfullyFlat.of_linearEquiv S S e'.symm.toLinearEquiv
  refine ⟨S,_,_,e.injective.countable,IsRegularLocalRing.of_ringEquiv e.symm,
    Module.FaithfullyFlat.trans S T R, T.subtype_injective.comp e.injective,?_⟩
  intro x hx
  exact ⟨e.symm ⟨x,hsub hx⟩, congrArg T.subtype (e.apply_symm_apply _)⟩

-- Descend the two smooth affine schemes to a common small base.
lemma simultaneous_models [IsRegularLocalRing R] (A H : Type u) [CommRing A] [CommRing H]
    [Algebra R A] [Algebra R H] [Algebra.Smooth R A] [Algebra.Smooth R H] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra S R),
      Countable S ∧ IsRegularLocalRing S ∧ Module.FaithfullyFlat S R ∧
      Function.Injective (algebraMap S R) ∧
      ∃ (V W : Type) (_ : CommRing V) (_ : CommRing W) (_ : Algebra S V) (_ : Algebra S W),
      Algebra.Smooth S V ∧ Algebra.Smooth S W ∧ Nonempty (A ≃ₐ[R] R ⊗[S] V) ∧
      Nonempty (H ≃ₐ[R] R ⊗[S] W) := by
  obtain ⟨d,hd,ha⟩ := smoothSmall (R := R) A
  obtain ⟨b,hb,hh⟩ := smoothSmall (R := R) H
  obtain ⟨S,_,_,ct,reg,ff,hi,hs⟩ := small_base _ (hd.union hb)
  obtain ⟨V,_,_,sv,ev⟩ := ha S hi (fun _ h => hs (Or.inl h))
  obtain ⟨W,_,_,sw,ew⟩ := hh S hi (fun _ h => hs (Or.inr h))
  exact ⟨S,_,_,ct,reg,ff,hi,V,W,_,_,_,_,sv,sw,ev,ew⟩

lemma fraction_data {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Type*} [Countable X] (f : X → K) :
    ∃ d : Set R, d.Countable ∧ ∀ (S : Type) [CommRing S] [IsDomain S] [Algebra S R]
      [Algebra S K] [IsScalarTower S R K], d ⊆ Set.range (algebraMap S R) →
      ∀ (i : FractionRing S →ₐ[S] K) (x : X), ∃ y, i y = f x := by
  choose a b hb h using fun x => IsFractionRing.div_surjective R (f x)
  refine ⟨Set.range a ∪ Set.range b, (Set.countable_range _).union (Set.countable_range _), ?_⟩
  intro S _ _ _ _ _ hs i x
  obtain ⟨r,hr⟩ := hs (Or.inl (Set.mem_range_self x))
  obtain ⟨s,hs'⟩ := hs (Or.inr (Set.mem_range_self x))
  refine ⟨algebraMap S (FractionRing S) r / algebraMap S (FractionRing S) s,?_⟩
  rw [map_div₀, i.commutes, i.commutes, IsScalarTower.algebraMap_apply S R K,
    IsScalarTower.algebraMap_apply S R K, hr, hs']
  exact h x

lemma small_fraction {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {S A : Type} [CommRing S] [CommRing A] [Algebra S A] [Countable A] [Algebra S R]
    [Algebra S K] [IsScalarTower S R K] (x : A →ₐ[S] K) :
    ∃ d : Set R, d.Countable ∧ ∀ T : Type, ∀ [CommRing T] [IsDomain T] [Algebra S T]
      [Algebra T R] [IsScalarTower S T R],
      Function.Injective (algebraMap T R) → d ⊆ Set.range (algebraMap T R) →
      Nonempty (T ⊗[S] A →ₐ[T] FractionRing T) := by
  obtain ⟨d,hd,h⟩ := fraction_data (R := R) x
  refine ⟨d,hd,?_⟩
  intro T _ _ _ _ _ hi hs
  let : Algebra T K := ((algebraMap R K).comp (algebraMap T R)).toAlgebra
  have : IsScalarTower T R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S T K := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply S R K, IsScalarTower.algebraMap_apply S T R]
    rfl
  have hinj : Function.Injective (Algebra.ofId T K) := (IsFractionRing.injective R K).comp hi
  let i : FractionRing T →ₐ[T] K := IsFractionRing.liftAlgHom hinj
  let j := i.restrictScalars S
  let y := (AlgEquiv.ofInjective j i.injective).symm.toAlgHom.comp (x.codRestrict j.range (h T hs i))
  exact ⟨Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId T (FractionRing T)) y⟩

lemma ct_of_fg {S : Type} [CommRing S] [Countable S] [Nontrivial S] (T : Type) [CommRing T] [Algebra S T] [Algebra.FiniteType S T] :
    Countable T := by
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := S) (S := T)).mp inferInstance
  have : Countable (MvPolynomial (Fin n) S) := by
    cases n with
    | zero => exact (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).injective.countable
    | succ n =>
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [MvPolynomial.cardinalMk_eq_max]
      exact sup_le (sup_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
        (Cardinal.mk_le_aleph0_iff.mpr inferInstance)) le_rfl
  exact hf.countable

lemma increase_base [IsRegularLocalRing R] (S : Type) [CommRing S] [Countable S]
    [Algebra S R] (d : Set R) (hd : d.Countable) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra T R) (_ : Algebra S T),
      IsScalarTower S T R ∧ Countable T ∧ IsRegularLocalRing T ∧ Module.FaithfullyFlat T R ∧
      Function.Injective (algebraMap T R) ∧ d ⊆ Set.range (algebraMap T R) := by
  obtain ⟨T,_,_,ct,reg,ff,hi,h⟩ := small_base _ (hd.union (Set.countable_range (algebraMap S R)))
  obtain ⟨j,hj⟩ := factorThrough (algebraMap S R) (algebraMap T R) hi (fun _ h' => h (Or.inr h'))
  let : Algebra S T := j.toAlgebra
  have st : IsScalarTower S T R := IsScalarTower.of_algebraMap_eq (fun x => (hj x).symm)
  exact ⟨T,_,_,_,st,ct,reg,ff,hi,fun _ h' => h (Or.inl h')⟩

open Algebra.TensorProduct
variable {S U V : Type} [CommRing S] [CommRing U] [CommRing V] [Algebra S U] [Algebra S V] [Algebra S R]

-- An algebra map between such models uses only countably many coefficients.
lemma tensor_data (z : R ⊗[S] U) :
    ∃ d : Set R, d.Countable ∧ ∀ (T : Type) [CommRing T] [Algebra S T] [Algebra T R]
      [IsScalarTower S T R], d ⊆ Set.range (algebraMap T R) →
      ∃ y : T ⊗[S] U, Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R)
        (AlgHom.id S U) y = z := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, Set.countable_empty, ?_⟩
    intro T _ _ _ _ _
    exact ⟨0,map_zero _⟩
  | tmul r u =>
    refine ⟨{r}, Set.countable_singleton r, ?_⟩
    intro T _ _ _ _ hd
    obtain ⟨t,ht⟩ := hd (Set.mem_singleton r)
    refine ⟨t ⊗ₜ[S] u, ?_⟩
    rw [map_tmul, IsScalarTower.toAlgHom_apply, ht, AlgHom.id_apply]
  | add a b ha hb =>
    obtain ⟨d,hd,ha⟩ := ha
    obtain ⟨e,he,hb⟩ := hb
    refine ⟨d ∪ e,hd.union he,?_⟩
    intro T _ _ _ _ h
    obtain ⟨x,hx⟩ := ha T (fun _ hx => h (Or.inl hx))
    obtain ⟨y,hy⟩ := hb T (fun _ hy => h (Or.inr hy))
    exact ⟨x+y, by rw [map_add, hx, hy]⟩

lemma tensor_family {X : Type*} [Countable X] (f : X → R ⊗[S] U) :
    ∃ d : Set R, d.Countable ∧ ∀ (T : Type) [CommRing T] [Algebra S T] [Algebra T R]
      [IsScalarTower S T R], d ⊆ Set.range (algebraMap T R) →
      ∀ x, ∃ y : T ⊗[S] U, Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R)
        (AlgHom.id S U) y = f x := by
  choose d hd he using fun x => tensor_data (f x)
  refine ⟨⋃ x, d x, Set.countable_iUnion hd, ?_⟩
  intro T _ _ _ _ h x
  exact he x T ((Set.subset_iUnion d x).trans h)

lemma tensor_inj (T : Type) [CommRing T] [Algebra S T] [Algebra T R] [IsScalarTower S T R]
    [Module.Flat S U] (hi : Function.Injective (algebraMap T R)) :
    Function.Injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R) (AlgHom.id S U)) := by
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := U)
    (IsScalarTower.toAlgHom S T R).toLinearMap hi
  exact h

lemma tensor_descend [Countable V] [Module.Flat S U] (f : V →ₐ[S] R ⊗[S] U) :
    ∃ d : Set R, d.Countable ∧ ∀ (T : Type) [CommRing T] [Algebra S T] [Algebra T R]
      [IsScalarTower S T R], Function.Injective (algebraMap T R) →
      d ⊆ Set.range (algebraMap T R) →
      ∃ f' : V →ₐ[S] T ⊗[S] U, (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R)
        (AlgHom.id S U)).comp f' = f := by
  obtain ⟨d,hd,h⟩ := tensor_family f
  refine ⟨d,hd,?_⟩
  intro T _ _ _ _ hi hs
  let j := Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R) (AlgHom.id S U)
  let e := AlgEquiv.ofInjective j (tensor_inj T hi)
  let g := f.codRestrict j.range (h T hs)
  refine ⟨e.symm.toAlgHom.comp g, ?_⟩
  exact AlgHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply (g a))

section
variable {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
variable {T : Type} [CommRing T] [Algebra S T] [Algebra T R] [IsScalarTower S T R]

lemma divideTensor_tmul (r : R) (a : U) (b : V) :
    ((Algebra.TensorProduct.assoc S S R R U V).symm.trans (cancelBaseChange S R R (R ⊗[S] U) V).symm) (r ⊗ₜ[S] (a ⊗ₜ[S] b)) =
      (r ⊗ₜ[S] a) ⊗ₜ[R] ((1 : R) ⊗ₜ[S] b) := by
  rw [AlgEquiv.trans_apply,assoc_symm_tmul,cancelBaseChange_symm_tmul]

lemma enter_eq (e : R ⊗[S] U ≃ₐ[R] X) (z : T ⊗[S] U) :
    (((cancelBaseChange S T R R _).trans e) ((1 : R) ⊗ₜ[T] z)) = e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R) (AlgHom.id S U) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t u =>
    rw [AlgEquiv.trans_apply,cancelBaseChange_tmul, Algebra.smul_def,mul_one,
      map_tmul, IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
  | add a b ha hb =>
    rw [TensorProduct.tmul_add,map_add,ha,hb,map_add,map_add]

lemma enter_tmul (e : R ⊗[S] U ≃ₐ[R] X) (t : T) (a : U) :
    (((cancelBaseChange S T R R _).trans e) ((1 : R) ⊗ₜ[T] (t ⊗ₜ[S] a))) = e (algebraMap T R t ⊗ₜ[S] a) := by
  rw [enter_eq, map_tmul, IsScalarTower.toAlgHom_apply, AlgHom.id_apply]

set_option maxHeartbeats 600000 in
lemma morphism_descent [Countable V] [Module.Flat S U] (e : R ⊗[S] V ≃ₐ[R] X)
    (d : R ⊗[S] U ≃ₐ[R] Y) (f : X →ₐ[R] Y) :
    ∃ s : Set R, s.Countable ∧ ∀ (T : Type) [CommRing T] [Algebra S T] [Algebra T R]
      [IsScalarTower S T R], Function.Injective (algebraMap T R) →
      s ⊆ Set.range (algebraMap T R) →
      ∃ g : T ⊗[S] V →ₐ[T] T ⊗[S] U, ∀ z, (((cancelBaseChange S T R R _).trans d) ((1 : R) ⊗ₜ[T] (g z))) = f (((cancelBaseChange S T R R _).trans e) ((1 : R) ⊗ₜ[T] z)) := by
  let k := ((d.symm.toAlgHom.comp (f.comp e.toAlgHom)).restrictScalars S).comp includeRight
  obtain ⟨s,hs,h⟩ := tensor_descend k
  refine ⟨s,hs,?_⟩
  intro T _ _ _ _ hi hsub
  obtain ⟨k',hk⟩ := h T hi hsub
  let g := productLeftAlgHom (Algebra.ofId T (T ⊗[S] U)) k'
  refine ⟨g, fun z => ?_⟩
  simp only [enter_eq]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add,map_add,map_add]
  | tmul t v =>
    have hg : g (t ⊗ₜ[S] v) = t • k' v := by
      rw [Algebra.smul_def]
      exact lift_tmul ..
    have hk' : Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R) (AlgHom.id S U)
        (k' v) = d.symm (f (e (1 ⊗ₜ[S] v))) := DFunLike.congr_fun hk v
    rw [hg, Algebra.smul_def, map_mul,hk', map_mul, d.apply_symm_apply, map_tmul,
      IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
    change d (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S T R) (AlgHom.id S U)
      (t ⊗ₜ[S] 1)) * _ = _
    rw [map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply]
    have hs : (algebraMap T R t ⊗ₜ[S] v) =
        algebraMap R (R ⊗[S] V) (algebraMap T R t) * (1 ⊗ₜ[S] v) := by
      change _ = (algebraMap T R t ⊗ₜ[S] (1 : V)) * _
      rw [tmul_mul_tmul,mul_one,one_mul]
    rw [hs, map_mul, map_mul, e.commutes, f.commutes]
    change d (algebraMap R (R ⊗[S] U) (algebraMap T R t)) * _ = _
    rw [d.commutes]

-- Canonical identification of a scalar extension of a tensor product.
lemma pair_exists (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y) :
    ∃ p : R ⊗[S] (U ⊗[S] V) ≃ₐ[R] X ⊗[R] Y, ∀ (r : R) (a : U) (b : V),
      p (r ⊗ₜ[S] (a ⊗ₜ[S] b)) = e (r ⊗ₜ[S] a) ⊗ₜ[R] d (1 ⊗ₜ[S] b) := by
  refine ⟨((Algebra.TensorProduct.assoc S S R R U V).symm.trans (cancelBaseChange S R R (R ⊗[S] U) V).symm).trans (Algebra.TensorProduct.congr e d), ?_⟩
  intro r a b
  rw [AlgEquiv.trans_apply, divideTensor_tmul]
  rfl

lemma paired_tmul (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y) (r : R) (a : U) (b : V) :
    (Classical.choose (pair_exists e d)) (r ⊗ₜ[S] (a ⊗ₜ[S] b)) = e (r ⊗ₜ[S] a) ⊗ₜ[R] d (1 ⊗ₜ[S] b) :=
  (Classical.choose_spec (pair_exists e d)) r a b

lemma onModel_inj [Module.Flat S U] (e : R ⊗[S] U ≃ₐ[R] X)
    (h : Function.Injective (algebraMap S R)) : Function.Injective (fun u => (e (1 ⊗ₜ[_] u))) :=
  e.injective.comp (includeRight_injective h)

lemma onModel_tmul (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y) (a : U) (b : V) :
    ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (a ⊗ₜ[S] b))) = (e (1 ⊗ₜ[_] a)) ⊗ₜ[R] (d (1 ⊗ₜ[_] b)) :=
  paired_tmul e d 1 a b

lemma onModel_add (e : R ⊗[S] U ≃ₐ[R] X) (a b : U) :
    (e (1 ⊗ₜ[_] (a+b))) = (e (1 ⊗ₜ[_] a)) + (e (1 ⊗ₜ[_] b)) := by simp [TensorProduct.tmul_add]
lemma onModel_zero (e : R ⊗[S] U ≃ₐ[R] X) : (e (1 ⊗ₜ[_] 0)) = 0 := by simp

lemma grow_paired (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y)
    (z : T ⊗[S] (U ⊗[S] V)) :
    ((Classical.choose (pair_exists ((cancelBaseChange S T R R _).trans e) ((cancelBaseChange S T R R _).trans d))) (1 ⊗ₜ[_] (((Algebra.TensorProduct.assoc S S T T U V).symm.trans (cancelBaseChange S T T (T ⊗[S] U) V).symm) z))) =
      (((cancelBaseChange S T R R _).trans (Classical.choose (pair_exists e d))) ((1 : R) ⊗ₜ[T] z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, onModel_zero]
  | add _ _ ha hb => rw [map_add,onModel_add,onModel_add,ha,hb]
  | tmul t x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add _ _ ha hb => rw [TensorProduct.tmul_add,map_add,onModel_add,onModel_add,ha,hb]
    | tmul a b =>
      rw [divideTensor_tmul,onModel_tmul]
      change (((cancelBaseChange S T R R _).trans e) ((1 : R) ⊗ₜ[T] _)) ⊗ₜ[R] (((cancelBaseChange S T R R _).trans d) ((1 : R) ⊗ₜ[T] _)) = (((cancelBaseChange S T R R _).trans (Classical.choose (pair_exists e d))) ((1 : R) ⊗ₜ[T] _))
      rw [enter_tmul, enter_tmul, enter_tmul, map_one, paired_tmul]

lemma descend_binary {W : Type} [CommRing W] [Algebra S W] [Countable W]
    [Module.Flat S U] [Module.Flat S V] (c : R ⊗[S] W ≃ₐ[R] Z)
    (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y) (f : Z →ₐ[R] X ⊗[R] Y) :
    ∃ s : Set R, s.Countable ∧ ∀ (T : Type) [CommRing T] [Algebra S T] [Algebra T R]
      [IsScalarTower S T R], Function.Injective (algebraMap T R) →
      s ⊆ Set.range (algebraMap T R) →
      ∃ g : T ⊗[S] W →ₐ[T] (T ⊗[S] U) ⊗[T] (T ⊗[S] V), ∀ z,
        ((Classical.choose (pair_exists ((cancelBaseChange S T R R _).trans e) ((cancelBaseChange S T R R _).trans d))) (1 ⊗ₜ[_] (g z))) = f (((cancelBaseChange S T R R _).trans c) (1 ⊗ₜ[_] z)) := by
  obtain ⟨s,hs,h⟩ := morphism_descent c (Classical.choose (pair_exists e d)) f
  refine ⟨s,hs,?_⟩
  intro T _ _ _ _ hi hsub
  obtain ⟨g,hg⟩ := h T hi hsub
  exact ⟨((Algebra.TensorProduct.assoc S S T T U V).symm.trans (cancelBaseChange S T T (T ⊗[S] U) V).symm).toAlgHom.comp g, fun z =>
    (grow_paired e d (g z)).trans (hg z)⟩

lemma enter_ground (z : T ⊗[S] S) :
    (((cancelBaseChange S T R R _).trans (Algebra.TensorProduct.rid S R R)) ((1 : R) ⊗ₜ[T] z)) =
      algebraMap T R (Algebra.TensorProduct.rid S T T z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [TensorProduct.tmul_add,map_add,ha,hb,map_add,map_add]
  | tmul t s =>
    rw [enter_tmul,Algebra.TensorProduct.rid_tmul,Algebra.TensorProduct.rid_tmul,
      Algebra.smul_def,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply S T R]

lemma descend_scalar [Countable V] (e : R ⊗[S] V ≃ₐ[R] X) (f : X →ₐ[R] R) :
    ∃ s : Set R, s.Countable ∧ ∀ (T : Type) [CommRing T] [Algebra S T] [Algebra T R]
      [IsScalarTower S T R], Function.Injective (algebraMap T R) →
      s ⊆ Set.range (algebraMap T R) →
      ∃ g : T ⊗[S] V →ₐ[T] T, ∀ z, algebraMap T R (g z) = f (((cancelBaseChange S T R R _).trans e) (1 ⊗ₜ[_] z)) := by
  obtain ⟨s,hs,h⟩ := morphism_descent e (Algebra.TensorProduct.rid S R R) f
  refine ⟨s,hs,?_⟩
  intro T _ _ _ _ hi hsub
  obtain ⟨g,hg⟩ := h T hi hsub
  exact ⟨(Algebra.TensorProduct.rid S T T).toAlgHom.comp g, fun z =>
    (enter_ground (R := R) (g z)).symm.trans (hg z)⟩

variable {W L : Type} [CommRing W] [CommRing L] [Algebra S W] [Algebra S L]
variable {M : Type u} [CommRing M] [Algebra R M]

lemma onModel_map (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y)
    (p : R ⊗[S] W ≃ₐ[R] Z) (q : R ⊗[S] L ≃ₐ[R] M)
    (f : U →ₐ[S] W) (g : V →ₐ[S] L) (F : X →ₐ[R] Z) (G : Y →ₐ[R] M)
    (hf : ∀ a, (p (1 ⊗ₜ[_] (f a))) = F (e (1 ⊗ₜ[_] a)))
    (hg : ∀ a, (q (1 ⊗ₜ[_] (g a))) = G (d (1 ⊗ₜ[_] a))) (z : U ⊗[S] V) :
    ((Classical.choose (pair_exists p q)) (1 ⊗ₜ[_] (Algebra.TensorProduct.map f g z))) =
      Algebra.TensorProduct.map F G ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, onModel_zero]
  | add _ _ ha hb => rw [map_add,onModel_add,onModel_add,map_add,ha,hb]
  | tmul a b => rw [map_tmul,onModel_tmul,onModel_tmul,map_tmul,hf,hg]

lemma onModel_assoc (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y)
    (p : R ⊗[S] W ≃ₐ[R] Z) (z : (U ⊗[S] V) ⊗[S] W) :
    ((Classical.choose (pair_exists e (Classical.choose (pair_exists d p)))) (1 ⊗ₜ[_] (Algebra.TensorProduct.assoc S S S U V W z))) =
      Algebra.TensorProduct.assoc R R R X Y Z ((Classical.choose (pair_exists (Classical.choose (pair_exists e d)) p)) (1 ⊗ₜ[_] z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, onModel_zero]
  | add _ _ ha hb => rw [map_add,onModel_add,onModel_add,map_add,ha,hb]
  | tmul x w =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero,onModel_zero]
    | add _ _ ha hb =>
      rw [TensorProduct.add_tmul,map_add,onModel_add,onModel_add,map_add,ha,hb]
    | tmul u v => simp only [assoc_tmul,onModel_tmul]

set_option maxHeartbeats 900000 in
lemma reflect_coassoc [Module.Flat S U] [Module.Flat S V]
    (hi : Function.Injective (algebraMap S R))
    (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y)
    (a : U →ₐ[S] U ⊗[S] V) (m : V →ₐ[S] V ⊗[S] V)
    (A : X →ₐ[R] X ⊗[R] Y) (M' : Y →ₐ[R] Y ⊗[R] Y)
    (ha : ∀ z, ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (a z))) = A (e (1 ⊗ₜ[_] z)))
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (m z))) = M' (d (1 ⊗ₜ[_] z)))
    (h : ∀ x, Algebra.TensorProduct.assoc R R R X Y Y
      (Algebra.TensorProduct.map A (AlgHom.id R Y) (A x)) =
      Algebra.TensorProduct.map (AlgHom.id R X) M' (A x)) (z : U) :
    Algebra.TensorProduct.assoc S S S U V V (Algebra.TensorProduct.map a (AlgHom.id S V) (a z)) =
      Algebra.TensorProduct.map (AlgHom.id S U) m (a z) := by
  apply onModel_inj (Classical.choose (pair_exists e (Classical.choose (pair_exists d d)))) hi
  dsimp only
  rw [onModel_assoc, onModel_map e d (Classical.choose (pair_exists e d)) d _ _ A (AlgHom.id R Y) ha (fun _ => rfl),
    onModel_map e d e (Classical.choose (pair_exists d d)) _ _ (AlgHom.id R X) M' (fun _ => rfl) hm, ha, h]

lemma onModel_scalar (x : S) :
    ((Algebra.TensorProduct.rid S R R) (1 ⊗ₜ[_] x)) = algebraMap S R x := by
  rw [rid_tmul,Algebra.smul_def,mul_one]

lemma onModel_mul (e : R ⊗[S] U ≃ₐ[R] X) (a b : U) :
    (e (1 ⊗ₜ[_] (a*b))) = (e (1 ⊗ₜ[_] a)) * (e (1 ⊗ₜ[_] b)) := by
  rw [← map_mul, tmul_mul_tmul,one_mul]

lemma onModel_one (e : R ⊗[S] U ≃ₐ[R] X) :
    (e (1 ⊗ₜ[_] 1)) = 1 := e.map_one

lemma onModel_product (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y)
    (p : R ⊗[S] W ≃ₐ[R] Z)
    (f : U →ₐ[S] W) (g : V →ₐ[S] W) (F : X →ₐ[R] Z) (G : Y →ₐ[R] Z)
    (hf : ∀ a, (p (1 ⊗ₜ[_] (f a))) = F (e (1 ⊗ₜ[_] a)))
    (hg : ∀ a, (p (1 ⊗ₜ[_] (g a))) = G (d (1 ⊗ₜ[_] a))) (z : U ⊗[S] V) :
    (p (1 ⊗ₜ[_] (productMap f g z))) = productMap F G ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, onModel_zero]
  | add _ _ ha hb => rw [map_add,onModel_add,onModel_add,map_add,ha,hb]
  | tmul a b => rw [productMap_apply_tmul,onModel_tmul,productMap_apply_tmul,onModel_mul,hf,hg]

lemma reflect_counit [Module.Flat S U] [Module.Flat S V] (hi : Function.Injective (algebraMap S R))
    (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y)
    (a : U →ₐ[S] U ⊗[S] V) (ε : V →ₐ[S] S)
    (A : X →ₐ[R] X ⊗[R] Y) (E : Y →ₐ[R] R)
    (ha : ∀ z, ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (a z))) = A (e (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (ε z) = E (d (1 ⊗ₜ[_] z)))
    (h : ∀ x, Algebra.TensorProduct.map (AlgHom.id R X) E (A x) = x ⊗ₜ[R] 1) (z : U) :
    Algebra.TensorProduct.map (AlgHom.id S U) ε (a z) = z ⊗ₜ[S] 1 := by
  let r := Algebra.TensorProduct.rid S R R
  have hr (b : V) : (r (1 ⊗ₜ[_] (ε b))) = E (d (1 ⊗ₜ[_] b)) := (onModel_scalar _).trans (he b)
  apply onModel_inj (Classical.choose (pair_exists e r)) hi
  dsimp only
  rw [onModel_map e d e r _ _ (AlgHom.id R X) E (fun _ => rfl) hr, ha, h, onModel_tmul, onModel_one]

lemma reflect_counit_left [Module.Flat S V] (hi : Function.Injective (algebraMap S R))
    (d : R ⊗[S] V ≃ₐ[R] Y) (m : V →ₐ[S] V ⊗[S] V) (ε : V →ₐ[S] S)
    (M' : Y →ₐ[R] Y ⊗[R] Y) (E : Y →ₐ[R] R)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (m z))) = M' (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (ε z) = E (d (1 ⊗ₜ[_] z)))
    (h : ∀ y, Algebra.TensorProduct.map E (AlgHom.id R Y) (M' y) = 1 ⊗ₜ[R] y) (z : V) :
    Algebra.TensorProduct.map ε (AlgHom.id S V) (m z) = 1 ⊗ₜ[S] z := by
  let r := Algebra.TensorProduct.rid S R R
  have hr (b : V) : (r (1 ⊗ₜ[_] (ε b))) = E (d (1 ⊗ₜ[_] b)) := (onModel_scalar _).trans (he b)
  apply onModel_inj (Classical.choose (pair_exists r d)) hi
  dsimp only
  rw [onModel_map d d r d _ _ E (AlgHom.id R Y) hr (fun _ => rfl), hm, h, onModel_tmul, onModel_one]

variable {B : Type u} [CommRing B] [HopfAlgebra R B]

lemma productMap_mul (f g : Y →ₐ[R] Y) (z : Y ⊗[R] Y) :
    productMap f g z = LinearMap.mul' R Y (TensorProduct.map f.toLinearMap g.toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b => rw [productMap_apply_tmul,TensorProduct.map_tmul,LinearMap.mul'_apply]; rfl

lemma onModel_algebraMap (d : R ⊗[S] V ≃ₐ[R] Y) (b : S) :
    (d (1 ⊗ₜ[_] (algebraMap S V b))) = algebraMap R Y (algebraMap S R b) := by
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,mul_one]
  exact d.commutes _

lemma reflect_inverse [Module.Flat S V] (hi : Function.Injective (algebraMap S R))
    (d : R ⊗[S] V ≃ₐ[R] Y) (m : V →ₐ[S] V ⊗[S] V) (f g : V →ₐ[S] V)
    (e : V →ₐ[S] S) (M' : Y →ₐ[R] Y ⊗[R] Y) (E : Y →ₐ[R] R) (F G : Y →ₐ[R] Y)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (m z))) = M' (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (e z) = E (d (1 ⊗ₜ[_] z)))
    (hf : ∀ z, (d (1 ⊗ₜ[_] (f z))) = F (d (1 ⊗ₜ[_] z)))
    (hg : ∀ z, (d (1 ⊗ₜ[_] (g z))) = G (d (1 ⊗ₜ[_] z)))
    (h : ∀ y, LinearMap.mul' R Y (TensorProduct.map F.toLinearMap G.toLinearMap (M' y)) =
      algebraMap R Y (E y)) :
    (productMap f g).comp m = (Algebra.ofId S V).comp e := by
  apply AlgHom.ext
  intro v
  apply onModel_inj d hi
  change (d (1 ⊗ₜ[_] (productMap f g (m v)))) = (d (1 ⊗ₜ[_] (algebraMap S V (e v))))
  rw [onModel_product d d d _ _ F G hf hg, hm, productMap_mul, h, onModel_algebraMap, he]

set_option maxHeartbeats 1400000 in
lemma descend_hopf [Module.Flat S V] [Algebra.Smooth S V] (hi : Function.Injective (algebraMap S R))
    (d : R ⊗[S] V ≃ₐ[R] B) (m : V →ₐ[S] V ⊗[S] V) (ε : V →ₐ[S] S)
    (s : V →ₐ[S] V) (e : R ⊗[S] U ≃ₐ[R] X)
    (a : U →ₐ[S] U ⊗[S] V) (A : X →ₐ[R] X ⊗[R] B)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (m z))) = Coalgebra.comul (R := R) (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (ε z) = Coalgebra.counit (R := R) (d (1 ⊗ₜ[_] z)))
    (hs : ∀ z, (d (1 ⊗ₜ[_] (s z))) = HopfAlgebra.antipode R (d (1 ⊗ₜ[_] z)))
    (ha : ∀ z, ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (a z))) = A (e (1 ⊗ₜ[_] z))) :
    ∃ (V' : Type) (_ : CommRing V') (_ : HopfAlgebra S V'),
       ∃ d' : R ⊗[S] V' ≃ₐ[R] B, ∃ a' : U →ₐ[S] U ⊗[S] V',
      (∀ z, ((Classical.choose (pair_exists d' d')) (1 ⊗ₜ[_] (Coalgebra.comul (R := S) z))) = Coalgebra.comul (R := R) (d' (1 ⊗ₜ[_] z))) ∧
      (∀ z, algebraMap S R (Coalgebra.counit (R := S) z) = Coalgebra.counit (R := R) (d' (1 ⊗ₜ[_] z))) ∧
      (∀ z, ((Classical.choose (pair_exists e d')) (1 ⊗ₜ[_] (a' z))) = A (e (1 ⊗ₜ[_] z))) ∧ Algebra.Smooth S V' := by
  let M' := Bialgebra.comulAlgHom R B
  let E := Bialgebra.counitAlgHom R B
  let F := HopfAlgebra.antipodeAlgHom R B
  let _ := Bialgebra.ofAlgHom m ε
    (AlgHom.ext (reflect_coassoc hi d d m m M' M' hm hm (Coalgebra.coassoc_apply (R := R))))
    (AlgHom.ext (reflect_counit_left hi d m ε M' E hm he (Coalgebra.rTensor_counit_comul (R := R))))
    (AlgHom.ext (reflect_counit hi d d m ε M' E hm he (Coalgebra.lTensor_counit_comul (R := R))))
  let h := HopfAlgebra.ofAlgHom s
    (reflect_inverse hi d m s (AlgHom.id S V) ε M' E F (AlgHom.id R B) hm he hs (fun _ => rfl)
      (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R)))
    (reflect_inverse hi d m (AlgHom.id S V) s ε M' E (AlgHom.id R B) F hm he (fun _ => rfl) hs
      (HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R)))
  exact ⟨V, inferInstance, h, d, a, hm, he, ha, inferInstance⟩

lemma reflect_ff [Module.FaithfullyFlat S R] [Module.FaithfullyFlat R X] [Module.Flat S U]
    (e : R ⊗[S] U ≃ₐ[R] X) : Module.FaithfullyFlat S U := by
  let f := e.toAlgHom.toRingHom.comp (includeRight : U →ₐ[S] R ⊗[S] U).toRingHom
  have hf (s : S) : f (algebraMap S U s) = algebraMap R X (algebraMap S R s) :=
    onModel_algebraMap e s
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨q,rfl⟩ := (show Function.Surjective (PrimeSpectrum.comap (algebraMap S R)) from
    PrimeSpectrum.comap_surjective_of_faithfullyFlat) p
  obtain ⟨u,rfl⟩ := (show Function.Surjective (PrimeSpectrum.comap (algebraMap R X)) from
    PrimeSpectrum.comap_surjective_of_faithfullyFlat) q
  refine ⟨PrimeSpectrum.comap f u, ?_⟩
  apply PrimeSpectrum.ext
  ext s
  change f (algebraMap S U s) ∈ u.asIdeal ↔ algebraMap R X (algebraMap S R s) ∈ u.asIdeal
  rw [hf]

lemma scale_model (e : R ⊗[S] U ≃ₐ[R] X) (r : R) (u : U) :
    e (r ⊗ₜ[S] u) = r • (e (1 ⊗ₜ[_] u)) := by
  rw [← map_smul, TensorProduct.smul_tmul',smul_eq_mul,mul_one]

lemma reflect_bijective [Module.FaithfullyFlat S R]
    (e : R ⊗[S] U ≃ₐ[R] X) (d : R ⊗[S] V ≃ₐ[R] Y) (a : U →ₐ[S] V) (A : X →ₐ[R] Y)
    (ha : ∀ z, (d (1 ⊗ₜ[_] (a z))) = A (e (1 ⊗ₜ[_] z))) (hb : Function.Bijective A) :
    Function.Bijective a := by
  have ht : ⇑(a.toLinearMap.lTensor R) = d.symm ∘ A ∘ e := by
    funext z
    apply d.injective
    simp only [Function.comp_apply, AlgEquiv.apply_symm_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha' hb' => rw [map_add,map_add,map_add,map_add,ha',hb']
    | tmul r u =>
      change d (r ⊗ₜ[S] (a u)) = A (e (r ⊗ₜ[S] u))
      rw [scale_model d, scale_model e, ha, map_smul]
  have hb' : Function.Bijective (a.toLinearMap.lTensor R) := by
    rw [ht]
    exact d.symm.bijective.comp (hb.comp e.bijective)
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective S R a.toLinearMap).mp hb'

set_option maxHeartbeats 1400000 in
lemma descend_torsor {C : Type} [CommRing C] [HopfAlgebra S C]
    [Module.Flat S U] [Module.Flat S C] [Module.FaithfullyFlat S R]
    (hi : Function.Injective (algebraMap S R)) (d : R ⊗[S] C ≃ₐ[R] B)
    (e : R ⊗[S] U ≃ₐ[R] X) (a : U →ₐ[S] U ⊗[S] C) (A : X →ₐ[R] X ⊗[R] B)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := S) z))) = Coalgebra.comul (R := R) (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (Coalgebra.counit (R := S) z) = Coalgebra.counit (R := R) (d (1 ⊗ₜ[_] z)))
    (ha : ∀ z, ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (a z))) = A (e (1 ⊗ₜ[_] z)))
    (ht : IsTorsor A) : IsTorsor a := by
  have hf := ht.faithfullyFlat
  refine ⟨⟨?_,?_⟩, reflect_ff e, ?_⟩
  · exact LinearMap.ext (reflect_coassoc hi e d a (Bialgebra.comulAlgHom S C) A
      (Bialgebra.comulAlgHom R B) ha hm (DFunLike.congr_fun ht.action.coassoc))
  · apply LinearMap.ext
    intro z
    have hh (x : X) : Algebra.TensorProduct.map (AlgHom.id R X) (Bialgebra.counitAlgHom R B) (A x) =
        x ⊗ₜ[R] 1 := by
      apply (TensorProduct.rid R X).injective
      exact (DFunLike.congr_fun ht.action.counit x).trans (by simp)
    exact congrArg (TensorProduct.rid S U)
      (reflect_counit hi e d a (Bialgebra.counitAlgHom S C) A (Bialgebra.counitAlgHom R B) ha he hh z)
      |>.trans (by simp)
  · refine reflect_bijective (Classical.choose (pair_exists e e)) (Classical.choose (pair_exists e d)) _
      (productMap (includeLeft : X →ₐ[R] X ⊗[R] B) A) ?_ ht.simplyTransitive
    apply onModel_product e e (Classical.choose (pair_exists e d)) includeLeft a _ A _ ha
    intro z
    change ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (z ⊗ₜ[S] (1 : C)))) = (e (1 ⊗ₜ[_] z)) ⊗ₜ[R] (1 : B)
    rw [onModel_tmul, onModel_one]

set_option maxHeartbeats 3200000 in
lemma simultaneous_torsor [IsRegularLocalRing R] [Algebra.Smooth R X] [Algebra.Smooth R B]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (x : X →ₐ[R] K)
    (A : X →ₐ[R] X ⊗[R] B) (ht : IsTorsor A) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra T R),
      Countable T ∧ IsRegularLocalRing T ∧ IsDomain T ∧ Module.FaithfullyFlat T R ∧
      Function.Injective (algebraMap T R) ∧
      ∃ (P Q : Type) (_ : CommRing P) (_ : CommRing Q) (_ : Algebra T P) (_ : HopfAlgebra T Q)
        (e : R ⊗[T] P ≃ₐ[R] X) (d : R ⊗[T] Q ≃ₐ[R] B) (a : P →ₐ[T] P ⊗[T] Q),
        Algebra.Smooth T Q ∧ IsTorsor a ∧ Nonempty (P →ₐ[T] FractionRing T) ∧
        (∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := T) z))) = Coalgebra.comul (R := R) (d (1 ⊗ₜ[_] z))) ∧
        (∀ z, algebraMap T R (Coalgebra.counit (R := T) z) = Coalgebra.counit (R := R) (d (1 ⊗ₜ[_] z))) ∧
        (∀ z, ((Classical.choose (pair_exists e d)) (1 ⊗ₜ[_] (a z))) = A (e (1 ⊗ₜ[_] z))) := by
  obtain ⟨S,_,_,ct,reg,ff,hi,V,W,_,_,_,_,sv,sw,⟨ev⟩,⟨ew⟩⟩ :=
    simultaneous_models (R := R) X B
  let : Algebra S K := ((algebraMap R K).comp (algebraMap S R)).toAlgebra
  have : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Countable V := ct_of_fg (S := S) V
  have : Countable W := ct_of_fg (S := S) W
  let v := ((x.comp ev.symm.toAlgHom).restrictScalars S).comp includeRight
  obtain ⟨d₁,h₁,g₁⟩ := small_fraction (R := R) v
  obtain ⟨d₂,h₂,g₂⟩ := descend_binary ew.symm ew.symm ew.symm (Bialgebra.comulAlgHom R B)
  obtain ⟨d₃,h₃,g₃⟩ := descend_scalar ew.symm (Bialgebra.counitAlgHom R B)
  obtain ⟨d₄,h₄,g₄⟩ := morphism_descent ew.symm ew.symm (HopfAlgebra.antipodeAlgHom R B)
  obtain ⟨d₅,h₅,g₅⟩ := descend_binary ev.symm ev.symm ew.symm A
  obtain ⟨T,_,_,_,st,ct',reg',ff',hi',hs⟩ := increase_base S _
    ((h₁.union h₂).union (h₃.union (h₄.union h₅)))
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) (IsFractionRing.injective R K)
  have : IsDomain T := Function.Injective.isDomain (algebraMap T R) hi'
  obtain ⟨hl,hr⟩ := Set.union_subset_iff.mp hs
  obtain ⟨h₁',h₂'⟩ := Set.union_subset_iff.mp hl
  obtain ⟨h₃',hr⟩ := Set.union_subset_iff.mp hr
  obtain ⟨h₄',h₅'⟩ := Set.union_subset_iff.mp hr
  obtain ⟨m,hm⟩ := g₂ T hi' h₂'
  obtain ⟨ε,he⟩ := g₃ T hi' h₃'
  obtain ⟨s,hsp⟩ := g₄ T hi' h₄'
  obtain ⟨a,ha⟩ := g₅ T hi' h₅'
  let e := ((cancelBaseChange S T R R _).trans ev.symm)
  obtain ⟨Q,_,_,d,a',hm',he',ha',sm⟩ := descend_hopf hi' ((cancelBaseChange S T R R _).trans ew.symm)
    m ε s e a A hm he hsp ha
  have htor := descend_torsor hi' d e a' A hm' he' ha' ht
  exact ⟨T,_,_,ct',reg',inferInstance,ff',hi',T ⊗[S] V,Q,_,_,_,_,e,d,a',
    sm,htor,g₁ T hi' h₁',hm',he',ha'⟩

end
end GSSmall
end

section
namespace GSGeo

-- Connectedness survives a field extension of an algebraically closed field.
-- Specialize a putative idempotent over a finitely generated coefficient ring.
open scoped TensorProduct
open Algebra.TensorProduct

variable {k : Type} [Field k] {K : Type u} [Field K] [Algebra k K]
  {B : Type} [CommRing B] [Algebra k B]

lemma connected_test {A : Type*} [CommRing A] [Nontrivial A] :
    ConnectedSpace (PrimeSpectrum A) ↔ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h e he
    have hc : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
      PrimeSpectrum.isClopen_iff.mpr ⟨e,he,rfl⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace _ hc with h0|h1
    · left
      exact he.eq_zero_of_isNilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff e).mp
        (SetLike.coe_injective h0))
    · right
      suffices 1 - e = 0 from (sub_eq_zero.mp this).symm
      apply he.one_sub.eq_zero_of_isNilpotent
      apply (PrimeSpectrum.basicOpen_eq_bot_iff _).mp
      apply bot_unique
      intro p hp
      have he' : p ∈ PrimeSpectrum.basicOpen e := Set.eq_univ_iff_forall.mp h1 p
      have hm : e * (1 - e) ∈ p.asIdeal := by rw [mul_sub, mul_one, he.eq, sub_self]; exact zero_mem _
      exact False.elim ((p.isPrime.mem_or_mem hm).elim he' hp)
  · intro h
    suffices hp : PreconnectedSpace (PrimeSpectrum A) from
      { toPreconnectedSpace := hp, toNonempty := inferInstance }
    apply preconnectedSpace_iff_clopen.mpr
    intro s hs
    obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h e he with rfl|rfl
    · left; rw [PrimeSpectrum.basicOpen_zero]; rfl
    · right; rw [PrimeSpectrum.basicOpen_one]; rfl

lemma kpoint (k : Type) [Field k] [IsAlgClosed k] (A : Type*) [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

lemma tensor_finite (x : K ⊗[k] B) :
    ∃ d : Set K, d.Finite ∧ ∀ T : Subalgebra k K, d ⊆ T →
      ∃ y : T ⊗[k] B, Algebra.TensorProduct.map T.val (AlgHom.id k B) y = x := by
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ⟨∅, Set.finite_empty, fun _ _ => ⟨0, map_zero _⟩⟩
  | tmul r a =>
    exact ⟨{r},Set.finite_singleton _, fun _ h => ⟨⟨r,h (Set.mem_singleton r)⟩ ⊗ₜ[k] a, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨d,hd,hx⟩ := hx
    obtain ⟨e,he,hy⟩ := hy
    refine ⟨d ∪ e,hd.union he,fun T h => ?_⟩
    obtain ⟨u,hu⟩ := hx T (fun _ ha => h (Or.inl ha))
    obtain ⟨v,hv⟩ := hy T (fun _ hb => h (Or.inr hb))
    exact ⟨u+v,by rw [map_add,hu,hv]⟩

lemma point_idem (k : Type) [Field k] [IsAlgClosed k] {A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (e : A) (he : IsIdempotentElem e) (hne : e ≠ 0) :
    ∃ f : A →ₐ[k] k, f e = 1 := by
  let I := Ideal.span ({1 - e} : Set A)
  have hn : I ≠ ⊤ := by
    intro h
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (show (1 : A) ∈ I by rw [h]; exact Submodule.mem_top)
    apply hne
    calc
      e = e * 1 := (mul_one _).symm
      _ = e * ((1 - e) * b) := congrArg (e * ·) hb
      _ = 0 := by rw [← mul_assoc,mul_sub,mul_one,he.eq,sub_self,zero_mul]
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hn
  obtain ⟨f⟩ := kpoint k (A ⧸ I)
  let g := f.comp (Ideal.Quotient.mkₐ k I)
  have hg : g (1 - e) = 0 := by
    change f (Ideal.Quotient.mk I (1-e)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  rw [map_sub, map_one,sub_eq_zero] at hg
  exact ⟨g,hg.symm⟩

lemma evaluate_t {T : Type*} [CommRing T] [Algebra k T]
    (u : T →ₐ[k] k) (g : B →ₐ[k] k) (x : T ⊗[k] B) :
    g (productMap ((Algebra.ofId k B).comp u) (AlgHom.id k B) x) =
    u (productMap (AlgHom.id k T) ((Algebra.ofId k T).comp g) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul t b =>
    simp only [productMap_apply_tmul,map_mul,AlgHom.comp_apply,AlgHom.id_apply,
      Algebra.ofId_apply,AlgHom.commutes,Algebra.algebraMap_self_apply]

lemma recover_t {T : Type*} [CommRing T] [Algebra k T] (f : T ⊗[k] B →ₐ[k] k) (x : T ⊗[k] B) :
    (f.comp includeRight)
      (productMap ((Algebra.ofId k B).comp (f.comp includeLeft)) (AlgHom.id k B) x) = f x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul t b =>
    rw [productMap_apply_tmul,map_mul]
    change (f.comp includeRight) (algebraMap k B (f (t ⊗ₜ[k] 1))) * f (1 ⊗ₜ[k] b) = _
    rw [AlgHom.commutes,Algebra.algebraMap_self_apply, ← map_mul,tmul_mul_tmul,mul_one,one_mul]

variable [IsAlgClosed k]
lemma idem_base [Nontrivial B] [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)]
    {T : Type*} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] (g : B →ₐ[k] k)
    (y : T ⊗[k] B) (hy : IsIdempotentElem y)
    (hz : productMap (AlgHom.id k T) ((Algebra.ofId k T).comp g) y = 0) : y = 0 := by
  by_contra hn
  have : Algebra.FiniteType k (T ⊗[k] B) :=
    Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  obtain ⟨f,hf⟩ := point_idem k y hy hn
  let u : T →ₐ[k] k := f.comp includeLeft
  let j := productMap ((Algebra.ofId k B).comp u) (AlgHom.id k B)
  have hg : g (j y) = 0 := (evaluate_t u g y).trans (by rw [hz, map_zero])
  rcases connected_test.mp (inferInstance : ConnectedSpace (PrimeSpectrum B)) _ (hy.map j) with h|h
  · have hh : (f.comp includeRight) (j y) = 1 := (recover_t f y).trans hf
    rw [h,map_zero] at hh
    exact zero_ne_one hh
  · rw [h,map_one] at hg
    exact one_ne_zero hg

lemma conn_tensor [Nontrivial B] [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)]
    (g : B →ₐ[k] k) (K : Type u) [Field K] [Algebra k K] : ConnectedSpace (PrimeSpectrum (K ⊗[k] B)) := by
  apply connected_test.mpr
  intro x hx
  obtain ⟨d,hd,h⟩ := tensor_finite x
  let T := Algebra.adjoin k d
  have : Algebra.FiniteType k T := Algebra.FiniteType.adjoin_of_finite hd
  obtain ⟨y,rfl⟩ := h T Algebra.subset_adjoin
  let i := Algebra.TensorProduct.map T.val (AlgHom.id k B)
  have hi : Function.Injective i :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) T.val.toLinearMap Subtype.val_injective
  have hy : IsIdempotentElem y := by
    show y * y = y
    apply hi
    rw [map_mul]
    exact hx.eq
  let j := productMap (AlgHom.id k T) ((Algebra.ofId k T).comp g)
  have hh : j y * (1-j y) = 0 := by rw [mul_sub,mul_one,← map_mul,hy.eq,sub_self]
  rcases mul_eq_zero.mp hh with h0|h1
  · left
    rw [idem_base g y hy h0, map_zero]
  · right
    have hz : j (1-y) = 0 := by rw [map_sub,map_one,h1]
    rw [sub_eq_zero.mp (idem_base g _ hy.one_sub hz) |>.symm, map_one]

lemma conn_reflect {A : Type*} [CommRing A] [Nontrivial A] {C : Type*} [CommRing C]
    [Nontrivial C] [ConnectedSpace (PrimeSpectrum C)] (f : A →+* C) (hf : Function.Injective f) :
    ConnectedSpace (PrimeSpectrum A) := by
  apply connected_test.mpr
  intro x hx
  rcases connected_test.mp (inferInstance : ConnectedSpace (PrimeSpectrum C)) _ (hx.map f) with h|h
  · exact Or.inl (hf (h.trans (map_zero f).symm))
  · exact Or.inr (hf (h.trans (map_one f).symm))

lemma common_field {S : Type} [CommRing S] (R : Type u) [CommRing R] [Algebra S R]
    [Module.FaithfullyFlat S R] (k : Type) [Field k] [Algebra S k] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra k L) (_ : Algebra S L),
      IsAlgClosed L ∧ IsScalarTower S R L ∧ IsScalarTower S k L := by
  let D := R ⊗[S] k
  have : Nontrivial D := by unfold D; infer_instance
  obtain ⟨m,hm⟩ := Ideal.exists_maximal D
  let _ := Ideal.Quotient.field m
  let L := AlgebraicClosure (D ⧸ m)
  let g := (algebraMap (D ⧸ m) L).comp (Ideal.Quotient.mk m)
  let i : R →+* L := g.comp (includeLeft : R →ₐ[S] D).toRingHom
  let j : k →+* L := g.comp (includeRight : k →ₐ[S] D).toRingHom
  let a := g.comp (algebraMap S D)
  let _ := a.toAlgebra
  let _ := i.toAlgebra
  let _ := j.toAlgebra
  refine ⟨L,_,_,_,_,inferInstance,IsScalarTower.of_algebraMap_eq ?_, IsScalarTower.of_algebraMap_eq ?_⟩
  · intro s
    exact congrArg g ((includeLeft : R →ₐ[S] D).commutes s).symm
  · intro s
    exact congrArg g ((includeRight : k →ₐ[S] D).commutes s).symm

end GSGeo
end

section
open OMA.S_grothendieck_serre_conjecture
open scoped TensorProduct
namespace GSRep

-- A representation over the larger field can have a larger universe.
-- Restrict scalars and close one nonzero vector under the coaction coefficients.
-- The resulting subspace has a countable spanning set over the smaller field.

variable {k B : Type} [Field k] [CommRing B] [HopfAlgebra k B]
  {V : Type u} [AddCommGroup V] [Module k V]

lemma coef_set (x : V ⊗[k] B) :
    ∃ s : Set V, s.Countable ∧ ∀ P : Submodule k V, s ⊆ P →
      x ∈ LinearMap.range (P.subtype.rTensor B) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅,Set.countable_empty,fun _ _ => zero_mem _⟩
  | tmul v b => exact ⟨{v}, Set.countable_singleton _,fun P h => ⟨⟨v,h (Set.mem_singleton _)⟩ ⊗ₜ[k] b, rfl⟩⟩
  | add _ _ ha hb =>
    obtain ⟨s,hs,hx⟩ := ha
    obtain ⟨t,ht,hy⟩ := hb
    exact ⟨s ∪ t,hs.union ht,fun P h => add_mem (hx P (fun _ hz => h (.inl hz)))
      (hy P (fun _ hz => h (.inr hz)))⟩

lemma stable_space [Nontrivial V] (a : V →ₗ[k] V ⊗[k] B) :
    ∃ P : Submodule k V, Nontrivial P ∧ Small.{0} P ∧
      ∀ v : P, a v ∈ LinearMap.range (P.subtype.rTensor B) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  choose s hs h using fun v => coef_set (a v)
  let r : ℕ → Set V := Nat.rec {x} (fun _ u => ⋃ v ∈ u, s v)
  have hc (n : ℕ) : (r n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton x
    | succ n ih => exact Set.Countable.biUnion ih (fun v _ => hs v)
  let t := ⋃ n, r n
  have hx' : x ∈ t := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x⟩
  obtain ⟨f,hf⟩ := (Set.countable_iUnion hc).exists_eq_range ⟨x,hx'⟩
  let P := Submodule.span k t
  have hP : Nontrivial P := ⟨⟨⟨x, Submodule.subset_span hx'⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
  have hsm : Small.{0} P := by
    change Small.{0} ↥(Submodule.span k t)
    rw [show t = Set.range f from hf, ← Finsupp.range_linearCombination]
    exact small_of_surjective (LinearMap.surjective_rangeRestrict (Finsupp.linearCombination k f))
  refine ⟨P,hP,hsm,fun v => ?_⟩
  suffices hl : P ≤ (LinearMap.range (P.subtype.rTensor B)).comap a from hl v.property
  apply Submodule.span_le.mpr
  intro z hz
  apply h z P
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
  intro w hw
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion₂.mpr ⟨z,hn,hw⟩⟩)

lemma small_map [Nontrivial V] (a : V →ₗ[k] V ⊗[k] B) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : Nontrivial W)
      (j : W →ₗ[k] V) (b : W →ₗ[k] W ⊗[k] B), Function.Injective j ∧
      ∀ w, j.rTensor B (b w) = a (j w) := by
  obtain ⟨P,hp,hs,ha⟩ := stable_space a
  let W := Shrink.{0} P
  let e : W ≃ₗ[k] P := Shrink.linearEquiv k P
  let j := P.subtype.comp e.toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := B) j hj
  have hr (w : W) : (a.comp j) w ∈ (j.rTensor B).range := by
    obtain ⟨z,hz⟩ := ha (e w)
    refine ⟨e.symm.toLinearMap.rTensor B z,?_⟩
    refine Eq.trans ?_ hz
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ u v => rw [map_add,map_add,map_add,u,v]
    | tmul p b =>
      rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul]
      exact congrArg (fun t : P => (t : V) ⊗ₜ[k] b) (e.apply_symm_apply p)
  let f := LinearEquiv.ofInjective _ hi
  let g := (a.comp j).codRestrict _ hr
  exact ⟨W,_,_,e.toEquiv.nontrivial,j,f.symm.toLinearMap.comp g,hj,
    fun w => congrArg Subtype.val (f.apply_symm_apply (g w))⟩

open TensorProduct.AlgebraTensorModule
variable {K : Type u} [Field K] [Algebra k K] [Module K V] [IsScalarTower k K V]
  {W : Type} [AddCommGroup W] [Module k W]

section
lemma upV_tmul (j : W →ₗ[k] V) (w : W) (b : B) :
    ((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) (w ⊗ₜ[k] b) = j w ⊗ₜ[K] (1 ⊗ₜ[k] b) :=
  cancelBaseChange_symm_tmul k K K (j w) b

lemma upV_inj (j : W →ₗ[k] V) (hj : Function.Injective j) :
    Function.Injective ((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) :=
  (cancelBaseChange k K K V B).symm.injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ hj)

lemma upV_coact (j : W →ₗ[k] V) (b : W →ₗ[k] W ⊗[k] B)
    (a : V →ₗ[K] V ⊗[K] (K ⊗[k] B)) (hj : ∀ w, ((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) (b w) = a (j w))
    (z : W ⊗[k] B) :
    ((((cancelBaseChange k K K (V ⊗[K] (K ⊗[k] B)) B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B ((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)))) (b.rTensor B z) = a.rTensor (K ⊗[k] B) (((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul w c => rw [LinearMap.rTensor_tmul,upV_tmul,upV_tmul,LinearMap.rTensor_tmul,hj]

lemma upV_delta (j : W →ₗ[k] V) (w : W) (t : B ⊗[k] B) :
    ((((cancelBaseChange k K K (V ⊗[K] (K ⊗[k] B)) B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B ((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)))) ((TensorProduct.assoc k W B B).symm (w ⊗ₜ[k] t)) =
    (TensorProduct.assoc K V (K ⊗[k] B) (K ⊗[k] B)).symm
      (j w ⊗ₜ[K] tensorTensorTensorComm k K k K K K B B ((1 ⊗ₜ[K] 1) ⊗ₜ[k] t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
  | tmul x y =>
    rw [TensorProduct.assoc_symm_tmul,upV_tmul,upV_tmul,
      tensorTensorTensorComm_tmul,TensorProduct.assoc_symm_tmul]

lemma upV_comul (j : W →ₗ[k] V) (z : W ⊗[k] B) :
    ((((cancelBaseChange k K K (V ⊗[K] (K ⊗[k] B)) B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B ((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)))) ((TensorProduct.assoc k W B B).symm
      ((Coalgebra.comul (R := k) (A := B)).lTensor W z)) =
    (TensorProduct.assoc K V (K ⊗[k] B) (K ⊗[k] B)).symm
      ((Coalgebra.comul (R := K) (A := K ⊗[k] B)).lTensor V (((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul w b =>
    rw [LinearMap.lTensor_tmul,upV_tmul,LinearMap.lTensor_tmul,TensorProduct.comul_tmul,
      Bialgebra.comul_one]
    exact upV_delta (K := K) j w _

lemma upV_counit (j : W →ₗ[k] V) (z : W ⊗[k] B) :
    j (TensorProduct.rid k W ((Coalgebra.counit (R := k) (A := B)).lTensor W z)) =
    TensorProduct.rid K V
      ((Coalgebra.counit (R := K) (A := K ⊗[k] B)).lTensor V (((((cancelBaseChange k K K V B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul w b =>
    rw [LinearMap.lTensor_tmul,upV_tmul,LinearMap.lTensor_tmul,TensorProduct.counit_tmul,
      Bialgebra.counit_one,TensorProduct.rid_tmul,TensorProduct.rid_tmul,map_smul,smul_assoc,one_smul]

set_option maxHeartbeats 800000 in
lemma unip_tensor (hu : IsUnipotent k B) (L : Type u) [Field L] [Algebra k L] :
    IsUnipotent L (L ⊗[k] B) := by
  intro X _ _ _ a ha
  let _ := Module.compHom X (algebraMap k L)
  have : IsScalarTower k L X := IsScalarTower.restrictScalars k L X
  let f := ((cancelBaseChange k L L X B).toLinearMap.comp a).restrictScalars k
  obtain ⟨Y,_,_,_,j,b,hj,hb⟩ := small_map f
  have he (y : Y) : ((((cancelBaseChange k L L X B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) (b y) = a (j y) := by
    change (cancelBaseChange k L L X B).symm (j.rTensor B (b y)) = _
    rw [hb]
    exact (cancelBaseChange k L L X B).symm_apply_apply _
  have hact : IsCoaction b := by
    constructor
    · apply LinearMap.ext
      intro y
      apply (TensorProduct.assoc k Y B B).symm.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
      apply upV_inj (K := L) (B := B) ((((cancelBaseChange k L L X B).symm.toLinearMap).restrictScalars k).comp (LinearMap.rTensor B j)) (upV_inj (K := L) (B := B) j hj)
      rw [upV_coact j b a he,upV_comul,he]
      exact ((TensorProduct.assoc L X (L ⊗[k] B) (L ⊗[k] B)).eq_symm_apply).mpr
        (DFunLike.congr_fun ha.coassoc (j y))
    · apply LinearMap.ext
      intro y
      apply hj
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,LinearMap.id_apply]
      rw [upV_counit (K := L),he]
      exact DFunLike.congr_fun ha.counit (j y)
  obtain ⟨y,hy,hv⟩ := hu Y b hact
  refine ⟨j y, fun h => hy (hj (h.trans (map_zero j).symm)), ?_⟩
  rw [← he,hv,upV_tmul]
  rfl

end
end GSRep
end

section
open OMA.S_grothendieck_serre_conjecture
open scoped TensorProduct
open Algebra.TensorProduct
open GSSmall
namespace GSFiber

-- The universal pair of points tests normality even in larger universes.
-- Extend a subgroup to the common geometric fibre and reflect triviality.

variable {k A B : Type} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {K D : Type u} [Field K] [Algebra k K] [CommRing D] [HopfAlgebra K D]

lemma act_pair {S T : Type*} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (x y : A →ₐ[k] S) (f : S →ₐ[k] T) (t : A ⊗[k] A) :
    productMap (f.comp x) (f.comp y) t = f (productMap x y t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b => rw [productMap_apply_tmul,productMap_apply_tmul,map_mul]; rfl

lemma normal_large (π : A →ₐc[k] B) (h : IsNormalSubgroup π)
    {S : Type u} [CommRing S] [Algebra k S] (g : A →ₐ[k] S) (n : B →ₐ[k] S) :
    ∃ m : B →ₐ[k] S, ∀ a, productMap (m.comp (π : A →ₐ[k] B)) g
      (Coalgebra.comul (R := k) a) = productMap g (n.comp (π : A →ₐ[k] B))
      (Coalgebra.comul (R := k) a) := by
  let l : A →ₐ[k] A ⊗[k] B := includeLeft
  let r : B →ₐ[k] A ⊗[k] B := includeRight
  obtain ⟨m,hm⟩ := h _ l r
  let f := productMap g n
  have hl : f.comp l = g := by
    apply AlgHom.ext
    intro a
    change productMap g n (a ⊗ₜ[k] 1) = g a
    rw [productMap_apply_tmul,map_one,mul_one]
  have hr : f.comp r = n := by
    apply AlgHom.ext
    intro b
    change productMap g n (1 ⊗ₜ[k] b) = n b
    rw [productMap_apply_tmul,map_one,one_mul]
  refine ⟨f.comp m,fun a => ?_⟩
  have he : productMap (m.comp (π : A →ₐ[k] B)) l (Coalgebra.comul (R := k) a) =
      productMap l (r.comp (π : A →ₐ[k] B)) (Coalgebra.comul (R := k) a) :=
    by
      have ee := DFunLike.congr_fun (congrArg WithConv.ofConv hm) a
      rw [AlgHom.convMul_apply, AlgHom.convMul_apply] at ee
      exact ee
  rw [← hl, ← hr, AlgHom.comp_assoc, AlgHom.comp_assoc, act_pair,act_pair,he]

lemma scale_ext {R : Type u} [CommRing R] [Algebra k R] {X Y : Type u} [CommRing X] [CommRing Y]
    [Algebra R X] [Algebra R Y] (e : R ⊗[k] A ≃ₐ[R] X)
    {f g : X →ₐ[R] Y} (h : ∀ a, f (e (1 ⊗ₜ[_] a)) = g (e (1 ⊗ₜ[_] a))) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul r a =>
    have ht : r ⊗ₜ[k] a = r • ((1 : R) ⊗ₜ[k] a) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ht,map_smul,map_smul,map_smul]
    exact congrArg (r • ·) (h a)

lemma tensor_delta (R : Type u) [CommRing R] [Algebra k R] (b : B) :
    ((Classical.choose (pair_exists (AlgEquiv.refl : R ⊗[k] B ≃ₐ[R] R ⊗[k] B) (AlgEquiv.refl : R ⊗[k] B ≃ₐ[R] R ⊗[k] B))) (1 ⊗ₜ[_] (Coalgebra.comul (R := k) b))) = Coalgebra.comul (R := R) ((1 : R) ⊗ₜ[k] b) := by
  rw [TensorProduct.comul_tmul,Bialgebra.comul_one,Algebra.TensorProduct.one_def]
  generalize Coalgebra.comul (R := k) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero,map_zero]
  | add _ _ ha hb => rw [onModel_add,TensorProduct.tmul_add,map_add,ha,hb]
  | tmul a b =>
    rw [onModel_tmul,TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rfl

lemma tensor_eps (R : Type u) [CommRing R] [Algebra k R] (b : B) :
    algebraMap k R (Coalgebra.counit (R := k) b) =
      Coalgebra.counit (R := R) ((1 : R) ⊗ₜ[k] b) := by
  rw [TensorProduct.counit_tmul,Bialgebra.counit_one,Algebra.smul_def,mul_one]

lemma sub_base (d : K ⊗[k] A ≃ₐ[K] D)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := k) z))) = Coalgebra.comul (R := K) (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap k K (Coalgebra.counit (R := k) z) = Coalgebra.counit (R := K) (d (1 ⊗ₜ[_] z)))
    (π : A →ₐc[k] B) (hp : Function.Surjective π) :
    ∃ p : D →ₐc[K] (K ⊗[k] B), Function.Surjective p ∧
      ∀ z, p (d (1 ⊗ₜ[_] z)) = (1 : K) ⊗ₜ[k] π z := by
  let i := (π : A →ₐ[k] B)
  let f := Algebra.TensorProduct.map (AlgHom.id K K) i
  let p := f.comp d.symm.toAlgHom
  have hf : Function.Surjective f :=
    Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hp
  have h (z : A) : p (d (1 ⊗ₜ[_] z)) = (1 : K) ⊗ₜ[k] π z := by
    change f (d.symm (d (1 ⊗ₜ[k] z))) = _
    rw [d.symm_apply_apply]
    rfl
  have ec : (Bialgebra.counitAlgHom K (K ⊗[k] B)).comp p = Bialgebra.counitAlgHom K D := by
    apply scale_ext d
    intro z
    change Coalgebra.counit (R := K) (p (d (1 ⊗ₜ[_] z))) = Coalgebra.counit (R := K) (d (1 ⊗ₜ[_] z))
    rw [h, ← tensor_eps, ← he]
    exact congrArg (algebraMap k K) (DFunLike.congr_fun π.counitAlgHom_comp z)
  have mc : (Algebra.TensorProduct.map p p).comp (Bialgebra.comulAlgHom K D) =
      (Bialgebra.comulAlgHom K (K ⊗[k] B)).comp p := by
    apply scale_ext d
    intro z
    change Algebra.TensorProduct.map p p (Coalgebra.comul (R := K) (d (1 ⊗ₜ[_] z))) =
      Coalgebra.comul (R := K) (p (d (1 ⊗ₜ[_] z)))
    let r : K ⊗[k] B ≃ₐ[K] K ⊗[k] B := AlgEquiv.refl
    have h' (a : A) : (r (1 ⊗ₜ[_] (i a))) = p (d (1 ⊗ₜ[_] a)) := (h a).symm
    have hπ : Algebra.TensorProduct.map i i (Coalgebra.comul (R := k) z) =
        Coalgebra.comul (R := k) (π z) := DFunLike.congr_fun π.map_comp_comulAlgHom z
    rw [h, ← hm, ← onModel_map d d r r i i p p h' h', hπ]
    exact tensor_delta K (π z)
  exact ⟨BialgHom.ofAlgHom p ec mc, hf.comp d.symm.surjective, h⟩

lemma eval_product {X : Type u} [CommRing X] [Algebra K X] [Algebra k X] [IsScalarTower k K X]
    (d : K ⊗[k] A ≃ₐ[K] D) (f g : D →ₐ[K] X) (l r : A →ₐ[k] X)
    (hl : ∀ z, f (d (1 ⊗ₜ[_] z)) = l z) (hr : ∀ z, g (d (1 ⊗ₜ[_] z)) = r z)
    (t : A ⊗[k] A) :
    productMap f g ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] t)) = productMap l r t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [onModel_zero,map_zero]
  | add _ _ ha hb => rw [onModel_add,map_add,map_add,ha,hb]
  | tmul a b => rw [onModel_tmul,productMap_apply_tmul,productMap_apply_tmul,hl,hr]

set_option maxHeartbeats 1500000 in
lemma normal_base (d : K ⊗[k] A ≃ₐ[K] D)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := k) z))) = Coalgebra.comul (R := K) (d (1 ⊗ₜ[_] z)))
    (π : A →ₐc[k] B) (hπ : IsNormalSubgroup π) (p : D →ₐc[K] (K ⊗[k] B))
    (hp : ∀ z, p (d (1 ⊗ₜ[_] z)) = (1 : K) ⊗ₜ[k] π z) : IsNormalSubgroup p := by
  intro X _ _ g n
  let _ : Algebra k X := ((algebraMap K X).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K X := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let u := ((g.comp d.toAlgHom).restrictScalars k).comp (includeRight : A →ₐ[k] K ⊗[k] A)
  let v := (n.restrictScalars k).comp (includeRight : B →ₐ[k] K ⊗[k] B)
  obtain ⟨m,h⟩ := normal_large π hπ u v
  let M := productLeftAlgHom (Algebra.ofId K X) m
  let i := (π : A →ₐ[k] B)
  let j := (p : D →ₐ[K] K ⊗[k] B)
  have hg (z : A) : g (d (1 ⊗ₜ[_] z)) = u z := rfl
  have hv (z : A) : (n.comp j) (d (1 ⊗ₜ[_] z)) = (v.comp i) z := congrArg n (hp z)
  have hM (z : A) : (M.comp j) (d (1 ⊗ₜ[_] z)) = (m.comp i) z := by
    change M (p (d (1 ⊗ₜ[_] z))) = m (π z)
    rw [hp]
    change (Algebra.ofId K X) 1 * m (π z) = _
    rw [map_one,one_mul]
  refine ⟨M,?_⟩
  have ht : (productMap (M.comp j) g).comp (Bialgebra.comulAlgHom K D) =
      (productMap g (n.comp j)).comp (Bialgebra.comulAlgHom K D) := by
    apply scale_ext d
    intro z
    simp only [AlgHom.comp_apply]
    change productMap (M.comp j) g (Coalgebra.comul (R := K) (d (1 ⊗ₜ[_] z))) =
      productMap g (n.comp j) (Coalgebra.comul (R := K) (d (1 ⊗ₜ[_] z)))
    rw [← hm,eval_product d _ _ _ _ hM hg,eval_product d _ _ _ _ hg hv,h]
  apply WithConv.ext
  apply AlgHom.ext
  intro z
  rw [AlgHom.convMul_apply,AlgHom.convMul_apply]
  exact DFunLike.congr_fun ht z

lemma small_trivial (K : Type u) [Field K] [Algebra k K]
    (h : Function.Bijective (algebraMap K (K ⊗[k] B))) : Function.Bijective (algebraMap k B) := by
  let f := Bialgebra.counitAlgHom k B
  let g := Bialgebra.counitAlgHom K (K ⊗[k] B)
  refine ⟨fun a b he => ?_, fun b => ?_⟩
  · exact (f.commutes a).symm.trans ((congrArg f he).trans (f.commutes b))
  · obtain ⟨r,hr⟩ := h.2 (1 ⊗ₜ[k] b)
    have he : algebraMap k K (f b) = r :=
      (tensor_eps K b).trans ((congrArg g hr.symm).trans (g.commutes r))
    refine ⟨f b, ?_⟩
    apply (show Function.Injective (includeRight : B →ₐ[k] K ⊗[k] B) from
      includeRight_injective (algebraMap k K).injective)
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply k K (K ⊗[k] B),he]
    exact hr

set_option maxHeartbeats 1400000 in
lemma reflect_red [IsAlgClosed K] [IsAlgClosed k] [Algebra.Smooth k A]
    (d : K ⊗[k] A ≃ₐ[K] D)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := k) z))) = Coalgebra.comul (R := K) (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap k K (Coalgebra.counit (R := k) z) = Coalgebra.counit (R := K) (d (1 ⊗ₜ[_] z)))
    (hr : IsConnectedReductiveGroup K D) : IsConnectedReductiveGroup k A := by
  have hna : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  have hnd : Nontrivial D := (Bialgebra.counitAlgHom K D).toRingHom.domain_nontrivial
  have hc := hr.2.1
  refine ⟨inferInstance, ?_,?_⟩
  · let i := d.toAlgHom.toRingHom.comp (includeRight : A →ₐ[k] K ⊗[k] A).toRingHom
    exact GSGeo.conn_reflect i (onModel_inj d (algebraMap k K).injective)
  · intro C _ _ π hs sm co hnormal hu
    have hnc : Nontrivial C := (Bialgebra.counitAlgHom k C).toRingHom.domain_nontrivial
    obtain ⟨p,hp,h⟩ := sub_base d hm he π hs
    exact small_trivial K (hr.2.2 _ p hp inferInstance
      (GSGeo.conn_tensor (Bialgebra.counitAlgHom k C) K)
      (normal_base d hm π hnormal p h) (GSRep.unip_tensor hu K))

variable {S Q : Type} [CommRing S] [CommRing Q] [HopfAlgebra S Q]
  {R H L : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [Field L]
  [Algebra S R] [Algebra S k] [Algebra R L] [Algebra k L] [Algebra S L]
  [IsScalarTower S R L] [IsScalarTower S k L]

section
-- Compare the two descriptions of the same geometric fibre.
lemma fibre_exists (k : Type) [Field k] [Algebra S k] (L : Type u) [Field L] [Algebra R L] [Algebra k L]
    [Algebra S L] [IsScalarTower S R L] [IsScalarTower S k L] (d : R ⊗[S] Q ≃ₐ[R] H) :
    ∃ f : L ⊗[k] (k ⊗[S] Q) ≃ₐ[L] L ⊗[R] H, ∀ a : Q,
      (f (1 ⊗ₜ[_] ((1 : k) ⊗ₜ[S] a))) = 1 ⊗ₜ[R] (d (1 ⊗ₜ[_] a)) := by
  refine ⟨(cancelBaseChange S k L L Q).trans ((cancelBaseChange S R L L Q).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl d)), ?_⟩
  intro a
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, cancelBaseChange_tmul,
    one_smul, cancelBaseChange_symm_tmul]
  rfl

lemma fibre_eval (d : R ⊗[S] Q ≃ₐ[R] H) (a : Q) :
    ((Classical.choose (fibre_exists k L d)) (1 ⊗ₜ[_] ((1 : k) ⊗ₜ[S] a))) = 1 ⊗ₜ[R] (d (1 ⊗ₜ[_] a)) :=
  Classical.choose_spec (fibre_exists k L d) a

lemma fibre_delta (d : R ⊗[S] Q ≃ₐ[R] H) (a : Q)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := S) z))) = Coalgebra.comul (R := R) (d (1 ⊗ₜ[_] z))) :
    ((Classical.choose (pair_exists (Classical.choose (fibre_exists k L d)) (Classical.choose (fibre_exists k L d)))) (1 ⊗ₜ[_] (Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[S] a)))) =
    Coalgebra.comul (R := L) ((Classical.choose (fibre_exists k L d)) (1 ⊗ₜ[_] ((1 : k) ⊗ₜ[S] a))) := by
  rw [fibre_eval, TensorProduct.comul_tmul, TensorProduct.comul_tmul,
    Bialgebra.comul_one, Bialgebra.comul_one, ← hm,
    Algebra.TensorProduct.one_def,Algebra.TensorProduct.one_def]
  generalize Coalgebra.comul (R := S) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero,map_zero]
  | add _ _ hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,onModel_tmul,
      fibre_eval,fibre_eval,onModel_tmul,TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]

lemma fibre_epsilon (d : R ⊗[S] Q ≃ₐ[R] H) (a : Q)
    (he : ∀ z, algebraMap S R (Coalgebra.counit (R := S) z) = Coalgebra.counit (R := R) (d (1 ⊗ₜ[_] z))) :
    algebraMap k L (Coalgebra.counit (R := k) ((1 : k) ⊗ₜ[S] a)) =
    Coalgebra.counit (R := L) ((Classical.choose (fibre_exists k L d)) (1 ⊗ₜ[_] ((1 : k) ⊗ₜ[S] a))) := by
  rw [fibre_eval, TensorProduct.counit_tmul, TensorProduct.counit_tmul,
    Bialgebra.counit_one, Bialgebra.counit_one, ← he, Algebra.smul_def, Algebra.smul_def,
    mul_one,mul_one,← IsScalarTower.algebraMap_apply S R L,← IsScalarTower.algebraMap_apply S k L]

lemma onModel_smul {U : Type} [CommRing U] [Algebra k U]
    {X : Type u} [CommRing X] [Algebra L X] (e : L ⊗[k] U ≃ₐ[L] X) (r : k) (a : U) :
    (e (1 ⊗ₜ[_] (r • a))) = (algebraMap k L r) • (e (1 ⊗ₜ[_] a)) := by
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,
    ← map_smul, TensorProduct.smul_tmul',smul_eq_mul,mul_one]

set_option maxHeartbeats 1400000 in
lemma fibre_base [IsAlgClosed L] [IsAlgClosed k] [Algebra.Smooth S Q]
    (d : R ⊗[S] Q ≃ₐ[R] H)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := S) z))) = Coalgebra.comul (R := R) (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (Coalgebra.counit (R := S) z) = Coalgebra.counit (R := R) (d (1 ⊗ₜ[_] z)))
    (hr : IsConnectedReductiveGroup L (L ⊗[R] H)) :
    IsConnectedReductiveGroup k (k ⊗[S] Q) := by
  apply reflect_red (Classical.choose (fibre_exists k L d)) _ _ hr
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,onModel_zero]
    | add _ _ hx hy => simp only [map_add,onModel_add,hx,hy]
    | tmul c a =>
      have ht : c ⊗ₜ[S] a = c • ((1 : k) ⊗ₜ[S] a) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [ht,map_smul,onModel_smul,onModel_smul,map_smul,fibre_delta d a hm]
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,onModel_zero]
    | add _ _ hx hy => simp only [map_add,onModel_add,hx,hy]
    | tmul c a =>
      have ht : c ⊗ₜ[S] a = c • ((1 : k) ⊗ₜ[S] a) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [ht,map_smul,smul_eq_mul,map_mul,onModel_smul,map_smul,smul_eq_mul,fibre_epsilon d a he]

lemma reflect_scheme [Algebra.Smooth S Q] [Module.FaithfullyFlat S R]
    (d : R ⊗[S] Q ≃ₐ[R] H)
    (hm : ∀ z, ((Classical.choose (pair_exists d d)) (1 ⊗ₜ[_] (Coalgebra.comul (R := S) z))) = Coalgebra.comul (R := R) (d (1 ⊗ₜ[_] z)))
    (he : ∀ z, algebraMap S R (Coalgebra.counit (R := S) z) = Coalgebra.counit (R := R) (d (1 ⊗ₜ[_] z)))
    (hr : IsReductiveGroupScheme R H) :
    IsReductiveGroupScheme S Q := by
  refine ⟨inferInstance, ?_⟩
  intro F _ _ _
  obtain ⟨E,_,_,_,_,ha,st,st'⟩ := GSGeo.common_field (S := S) R F
  exact fibre_base d hm he (hr.2 E)

end
end GSFiber
end

open Algebra.TensorProduct

-- Solve the small model by induction, then extend the point to the given ring.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_grothendieck_serre_conjecture.main := by
  intro h1 h2 h3 h4 R _ _ K _ _ _ H _ _ hr A _ _ ρ ht hg
  obtain ⟨x⟩ := pointOverField hg
  have hs := hr.1
  have ha := smoothTorsor ht hr
  obtain ⟨T,_,_,ct,reg,dom,ff,hi,P,Q,_,_,_,_,e,d,a,sm,ht',hx,hm,he,_⟩ :=
    GSSmall.simultaneous_torsor K x ρ ht
  have hr' := GSFiber.reflect_scheme d hm he hr
  obtain ⟨p⟩ := section_by_induction hr' ht' h1 h2 h3 h4 _ T dom rfl hx
  let v := (Algebra.ofId T R).comp p
  exact trivial_of_point ht ((productLeftAlgHom (AlgHom.id R R) v).comp e.symm.toAlgHom)

end OMA.R_grothendieck_serre_conjecture_R1
