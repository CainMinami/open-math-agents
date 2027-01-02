import OMAStatements.S_mo_385743_c2
import Mathlib

/-!
The index of `A ℤ^n ⋊ W` in `ℤ^n ⋊ W` is the index of `A ℤ^n` in `ℤ^n`, which is `|det A|`. In the infinite dihedral
group an infinite subgroup contains a nontrivial rotation, so it has finite index, and the preimage of a reflection
subgroup under reduction modulo `k` is a self-copy of index `k`.
-/

namespace CoxIdx385743

open Matrix OMA.S_mo_385743_c2

/-- The index of the lattice `A ℤ^n`. -/
lemma lattice_index {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ (LinearMap.range A.mulVecLin)) = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hA (by simpa using hv)
  have h := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) (LinearEquiv.ofInjective A.mulVecLin hinj)
  have h2 : (LinearMap.range A.mulVecLin).subtype ∘ₗ
      ((LinearEquiv.ofInjective A.mulVecLin hinj : (Fin n → ℤ) ≃+ LinearMap.range A.mulVecLin) :
        (Fin n → ℤ) →+ LinearMap.range A.mulVecLin).toIntLinearMap = Matrix.toLin' A := by
    ext v i
    rfl
  rw [← LinearMap.det_toLin' A, ← h2]
  exact h.symm

lemma affine_part {n : ℕ} {W : Type} [Group W] (ρ : W →* MulAut (Multiplicative (Fin n → ℤ)))
    (A : Matrix (Fin n) (Fin n) ℤ) (α : W ≃* W) (hA : A.det ≠ 0)
    (h : ∀ (g : W) (v : Fin n → ℤ), A *ᵥ (ρ g (Multiplicative.ofAdd v)).toAdd =
        (ρ (α g) (Multiplicative.ofAdd (A *ᵥ v))).toAdd) :
    ∃ Φ : Affine ρ →* Affine ρ, Function.Injective Φ ∧
        (∀ x, Φ x = ⟨Multiplicative.ofAdd (A *ᵥ x.left.toAdd), α x.right⟩) ∧
        Φ.range.index = A.det.natAbs := by
  let fn : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ℤ) :=
    AddMonoidHom.toMultiplicative A.mulVecLin.toAddMonoidHom
  have hfn : ∀ v, fn v = Multiplicative.ofAdd (A *ᵥ v.toAdd) := fun v => rfl
  have hc : ∀ g : W, fn.comp (ρ g).toMonoidHom = (ρ (α.toMonoidHom g)).toMonoidHom.comp fn := by
    intro g
    refine MonoidHom.ext fun v => ?_
    apply Multiplicative.toAdd.injective
    exact h g v.toAdd
  let Φ : Affine ρ →* Affine ρ := SemidirectProduct.map fn α.toMonoidHom hc
  have hΦ : ∀ x, Φ x = ⟨Multiplicative.ofAdd (A *ᵥ x.left.toAdd), α x.right⟩ := fun x => rfl
  refine ⟨Φ, ?_, hΦ, ?_⟩
  · intro x y hxy
    have h1 := congrArg SemidirectProduct.left hxy
    have h2 := congrArg SemidirectProduct.right hxy
    rw [hΦ, hΦ] at h1 h2
    refine SemidirectProduct.ext ?_ (α.injective h2)
    apply Multiplicative.toAdd.injective
    have h3 : A *ᵥ (x.left.toAdd - y.left.toAdd) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact Multiplicative.ofAdd.injective h1
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hA h3)
  · rw [← lattice_index A hA, Subgroup.index_eq_card]
    symm
    have key : ∀ v w : Fin n → ℤ, (v - w ∈ LinearMap.range A.mulVecLin) ↔
        ((SemidirectProduct.inl (Multiplicative.ofAdd w) : Affine ρ)⁻¹ *
          SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ Φ.range) := by
      intro v w
      rw [← map_inv, ← map_mul, MonoidHom.mem_range]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd u), ?_⟩
        have hu' : A *ᵥ u = v - w := hu
        rw [hΦ]
        refine SemidirectProduct.ext ?_ (by simp)
        apply Multiplicative.toAdd.injective
        simp [hu', sub_eq_neg_add]
      · rintro ⟨x, hx⟩
        refine ⟨x.left.toAdd, ?_⟩
        rw [hΦ] at hx
        have h4 := congrArg (fun z : Affine ρ => z.left.toAdd) hx
        simpa [sub_eq_neg_add] using h4
    let F : (Fin n → ℤ) ⧸ (LinearMap.range A.mulVecLin) → Affine ρ ⧸ Φ.range :=
      Quotient.lift (s := Submodule.quotientRel _)
        (fun v => (QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd v)) : Affine ρ ⧸ Φ.range))
        (fun v w hvw => by
          exact (QuotientGroup.eq.mpr ((key v w).mp ((Submodule.quotientRel_def _).mp hvw))).symm)
    have hF : ∀ v, F (Submodule.Quotient.mk v) =
      (QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd v)) : Affine ρ ⧸ Φ.range) := fun v => rfl
    refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
    · intro a b
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      intro hab
      rw [hF, hF] at hab
      rw [Submodule.Quotient.eq, key]
      exact QuotientGroup.eq.mp hab.symm
    · intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨Submodule.Quotient.mk x.left.toAdd, ?_⟩
      rw [hF, QuotientGroup.eq]
      refine ⟨SemidirectProduct.inr (α.symm x.right), ?_⟩
      rw [hΦ]
      refine SemidirectProduct.ext ?_ ?_
      · simp
      · simp

lemma scaling_part {n : ℕ} {W : Type} [Group W] (ρ : W →* MulAut (Multiplicative (Fin n → ℤ))) (m : ℕ)
    (hm : 0 < m) : m ^ n ∈ selfIndices (Affine ρ) := by
  have hdet : (Matrix.diagonal (fun _ : Fin n => (m : ℤ))).det = (m : ℤ) ^ n := by simp
  have hs : ∀ v : Fin n → ℤ, Matrix.diagonal (fun _ : Fin n => (m : ℤ)) *ᵥ v = m • v := by
    intro v; ext i; simp [Matrix.mulVec_diagonal]
  obtain ⟨Φ, hinj, -, hidx⟩ := affine_part ρ (Matrix.diagonal (fun _ : Fin n => (m : ℤ))) (MulEquiv.refl W)
    (by rw [hdet]; positivity) (by
      intro g v
      rw [hs, hs]
      change m • (ρ g (Multiplicative.ofAdd v)).toAdd = (ρ g (Multiplicative.ofAdd (m • v))).toAdd
      rw [ofAdd_nsmul, map_pow, toAdd_pow])
  refine ⟨Φ.range, ⟨(MonoidHom.ofInjective hinj).symm⟩, ?_⟩
  rw [hidx, hdet, Int.natAbs_pow, Int.natAbs_natCast]

/-- The class of an integer modulo `k`. -/
def castk (k : ℕ) (i : ZMod 0) : ZMod k := Int.cast (R := ZMod k) i
/-- Integer multiplication. -/
def mulz (k : ℤ) (i : ZMod 0) : ZMod 0 := Int.mul k i

/-- Reduction of the infinite dihedral group modulo `k`. -/
def red (k : ℕ) : DihedralGroup 0 →* DihedralGroup k where
  toFun
    | .r i => .r (castk k i)
    | .sr i => .sr (castk k i)
  map_one' := by
    change DihedralGroup.r (((0 : ℤ)) : ZMod k) = 1
    rw [Int.cast_zero]; rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · exact congrArg DihedralGroup.r (Int.cast_add (R := ZMod k) i j)
    · exact congrArg DihedralGroup.sr (Int.cast_sub (R := ZMod k) j i)
    · exact congrArg DihedralGroup.sr (Int.cast_add (R := ZMod k) i j)
    · exact congrArg DihedralGroup.r (Int.cast_sub (R := ZMod k) j i)

lemma red_r (k : ℕ) (i : ZMod 0) : red k (.r i) = .r (castk k i) := rfl
lemma red_sr (k : ℕ) (i : ZMod 0) : red k (.sr i) = .sr (castk k i) := rfl
lemma castk_eq_zero (k : ℕ) (i : ZMod 0) : castk k i = 0 ↔ ∃ c : ZMod 0, i = mulz k c :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd i k)
lemma mulz_cancel {k : ℤ} {i j : ZMod 0} (hk : k ≠ 0) (h : mulz k i = mulz k j) : i = j :=
  mul_left_cancel₀ (M₀ := ℤ) hk h

/-- The scaling endomorphism of the infinite dihedral group. -/
def scale (k : ℤ) : DihedralGroup 0 →* DihedralGroup 0 where
  toFun
    | .r i => .r (mulz k i)
    | .sr i => .sr (mulz k i)
  map_one' := congrArg DihedralGroup.r (mul_zero k)
  map_mul' := by
    rintro (i | i) (j | j)
    · exact congrArg DihedralGroup.r (mul_add k i j)
    · exact congrArg DihedralGroup.sr (mul_sub k j i)
    · exact congrArg DihedralGroup.sr (mul_add k i j)
    · exact congrArg DihedralGroup.r (mul_sub k j i)

lemma scale_r (k : ℤ) (i : ZMod 0) : scale k (.r i) = .r (mulz k i) := rfl
lemma scale_sr (k : ℤ) (i : ZMod 0) : scale k (.sr i) = .sr (mulz k i) := rfl

lemma scale_inj (k : ℤ) (hk : k ≠ 0) : Function.Injective (scale k) := by
  rintro (i | i) (j | j) h
  · rw [scale_r, scale_r, DihedralGroup.r.injEq] at h
    exact congrArg _ (mulz_cancel hk h)
  · cases h
  · cases h
  · rw [scale_sr, scale_sr, DihedralGroup.sr.injEq] at h
    exact congrArg _ (mulz_cancel hk h)

lemma red_surj (k : ℕ) : Function.Surjective (red k) := by
  rintro (i | i)
  · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨.r z, rfl⟩
  · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨.sr z, rfl⟩

lemma mem_refl {k : ℕ} (x : DihedralGroup k) :
    x ∈ Subgroup.zpowers (DihedralGroup.sr (0 : ZMod k)) ↔ x = .r 0 ∨ x = .sr 0 := by
  constructor
  · rintro ⟨j, rfl⟩
    have h2 : (DihedralGroup.sr (0 : ZMod k)) ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, pow_two, DihedralGroup.sr_mul_self]
    rcases Int.even_or_odd' j with ⟨c, rfl | rfl⟩
    · left; change DihedralGroup.sr (0 : ZMod k) ^ (2 * c) = _
      rw [_root_.zpow_mul, h2, _root_.one_zpow]; rfl
    · right; change DihedralGroup.sr (0 : ZMod k) ^ (2 * c + 1) = _
      rw [_root_.zpow_add, _root_.zpow_mul, h2, _root_.one_zpow, _root_.zpow_one, one_mul]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

lemma scale_range (k : ℕ) :
    (scale k).range = (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod k))).comap (red k) := by
  ext x
  rw [Subgroup.mem_comap, mem_refl, MonoidHom.mem_range]
  constructor
  · rintro ⟨i | i, rfl⟩
    · left; rw [scale_r, red_r, (castk_eq_zero k _).mpr ⟨i, rfl⟩]
    · right; rw [scale_sr, red_sr, (castk_eq_zero k _).mpr ⟨i, rfl⟩]
  · rcases x with i | i
    · rintro (h | h)
      · rw [red_r, DihedralGroup.r.injEq, castk_eq_zero] at h
        obtain ⟨c, hc⟩ := h
        exact ⟨.r c, by rw [scale_r, ← hc]⟩
      · cases h
    · rintro (h | h)
      · cases h
      · rw [red_sr, DihedralGroup.sr.injEq, castk_eq_zero] at h
        obtain ⟨c, hc⟩ := h
        exact ⟨.sr c, by rw [scale_sr, ← hc]⟩

lemma dihedral_all (k : ℕ) (hk : 0 < k) : k ∈ selfIndices (DihedralGroup 0) := by
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨(scale k).range, ⟨(MonoidHom.ofInjective (scale_inj k hk')).symm⟩, ?_⟩
  rw [scale_range, Subgroup.index_comap_of_surjective _ (red_surj k)]
  have h := Subgroup.card_mul_index (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod k)))
  rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.nat_card] at h
  omega

lemma dihedral_finite (H : Subgroup (DihedralGroup 0)) (e : H ≃* DihedralGroup 0) : 0 < H.index := by
  have hinf : Infinite H := by
    have : Infinite (DihedralGroup 0) :=
      Infinite.of_injective (fun i : ℤ => (DihedralGroup.r i : DihedralGroup 0)) (fun i j h => by
        exact DihedralGroup.r.inj h)
    exact Infinite.of_injective e.symm e.symm.injective
  obtain ⟨k, hk, hkH⟩ : ∃ k : ℤ, k ≠ 0 ∧ (DihedralGroup.r k : DihedralGroup 0) ∈ H := by
    by_contra hno
    push Not at hno
    have h1 : ∀ i : ℤ, (DihedralGroup.r i : DihedralGroup 0) ∈ H → i = 0 := by
      intro i hi
      by_contra h0
      exact hno i h0 hi
    have : Function.Injective (fun x : H => (match x.1 with | .r _ => true | .sr _ => false : Bool)) := by
      rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩ h
      · have a := h1 i hi; have b := h1 j hj
        subst a; subst b; rfl
      · simp at h
      · simp at h
      · have h3 := H.mul_mem hi hj
        rw [DihedralGroup.sr_mul_sr] at h3
        have h4 : j = i := sub_eq_zero.mp (h1 _ h3)
        subst h4; rfl
    exact (Finite.of_injective _ this).false
  have hle : (red k.natAbs).ker ≤ H := by
    rintro (i | i) hi
    · rw [MonoidHom.mem_ker] at hi
      rw [red_r, ← DihedralGroup.r_zero, DihedralGroup.r.injEq] at hi
      obtain ⟨c, hc⟩ := Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd i k.natAbs).mp hi)
      have h5 := H.zpow_mem hkH c
      have h7 : (DihedralGroup.r k : DihedralGroup 0) ^ c = DihedralGroup.r (k * c : ℤ) :=
        DihedralGroup.r_zpow (n := 0) k c
      rw [h7] at h5
      have h6 : i = k * c := hc
      rw [h6]; exact h5
    · rw [MonoidHom.mem_ker] at hi
      cases hi
  have : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.mpr hk⟩
  have hfin : (red k.natAbs).ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  refine Nat.pos_of_ne_zero (fun h0 => hfin ?_)
  have h8 := Subgroup.index_dvd_of_le hle
  rw [h0] at h8
  exact Nat.eq_zero_of_zero_dvd h8

end CoxIdx385743

open CoxIdx385743 in
theorem OMA.solution : type_of% @OMA.S_mo_385743_c2.main := by
  refine ⟨fun n W _ ρ A α hA h => affine_part ρ A α hA h, fun n W _ ρ m hm => scaling_part ρ m hm, ?_⟩
  ext k
  constructor
  · rintro ⟨H, ⟨e⟩, rfl⟩
    exact dihedral_finite H e
  · exact fun hk => dihedral_all k hk
