import OMAStatements.S_mo_485976_c2

namespace OMA.S_mo_485976_c2
open MonoidAlgebra

variable {L K G : Type} [Field L] [Field K] [Group G]
variable {n m : ℕ} {d : Fin n → ℕ} {b : Fin m → ℕ}

private abbrev Mat (L : Type) (k : ℕ) := Matrix (Fin k) (Fin k) L

-- 满射到单个矩阵代数时，恰有一个源分量起作用。
private theorem factor (hd : ∀ i, NeZero (d i)) {k : ℕ} [NeZero k]
    (f : Blocks L d →ₐ[L] Mat L k) (hf : Function.Surjective f) :
    ∃ i, ∃ u : Mat L (d i) ≃ₐ[L] Mat L k, ∀ x, f x = u (x i) := by
  let P : Fin n → Blocks L d := fun i => Pi.single i 1
  have hp : ∑ i, P i = 1 := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j (1 : Blocks L d)
  obtain ⟨i, hi⟩ : ∃ i, f (P i) ≠ 0 := by
    by_contra! h
    have hh := congrArg f hp
    simp [map_sum, h] at hh
  have hc : f (P i) ∈ Set.range (Matrix.scalar (Fin k)) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro a b _
    obtain ⟨x, hx⟩ := hf (Matrix.single a b 1)
    rw [← hx]
    apply Commute.map
    show x * P i = P i * x
    unfold P
    rw [← Pi.single_mul_right, ← Pi.single_mul_left, mul_one, one_mul]
  obtain ⟨r, hr⟩ := hc
  have h1 : f (P i) = 1 := by
    have hrr : r * r = r := by
      apply (Matrix.scalar_inj (n := Fin k)).mp
      rw [map_mul, hr, ← map_mul]
      simp [P, ← Pi.single_mul]
    have : r = 1 := by
      by_contra h
      have hz := eq_zero_of_mul_eq_self_right h hrr
      exact hi (by rw [← hr, hz, map_zero])
    rw [← hr, this, map_one]
  have proj (x : Blocks L d) : f (Pi.single i (x i)) = f x := by
    have hx : Pi.single i (x i) = P i * x := by
      unfold P
      rw [← Pi.single_mul_left, one_mul]
    rw [hx, map_mul, h1, one_mul]
  let v : Mat L (d i) →ₐ[L] Mat L k :=
    { toFun := fun a => f (Pi.single i a)
      map_zero' := by simp
      map_one' := h1
      map_add' := by intros; rw [Pi.single_add, map_add]
      map_mul' := by intros; rw [Pi.single_mul, map_mul]
      commutes' := fun r => (proj (algebraMap L _ r)).trans (f.commutes r) }
  have := hd i
  have hv : Function.Bijective v := by
    refine ⟨v.toRingHom.injective, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x i, proj x⟩
  exact ⟨i, AlgEquiv.ofBijective v hv, fun x => (proj x).symm⟩

private theorem invariant (hd : ∀ i, NeZero (d i)) (hb : ∀ j, NeZero (b j))
    (F : Blocks L d ≃ₐ[L] Blocks L b) (x : Blocks L d) :
    ∑ j, Matrix.trace (F x j) = ∑ i, Matrix.trace (x i) := by
  have aux (j : Fin m) : ∃ i, ∃ u : Mat L (d i) ≃ₐ[L] Mat L (b j),
      ∀ y, F y j = u (y i) := by
    have := hb j
    apply factor hd ((Pi.evalAlgHom L (fun t => Mat L (b t)) j).comp F.toAlgHom)
    intro a
    refine ⟨F.symm (Pi.single j a), ?_⟩
    change F (F.symm _) j = a
    rw [F.apply_symm_apply, Pi.single_eq_same]
  choose p u hu using aux
  have inj : Function.Injective p := by
    intro j t h
    by_contra hj
    have := hb j
    let y := F.symm (Pi.single j 1)
    have hy : F y = Pi.single j 1 := F.apply_symm_apply _
    have ht : y (p t) = 0 := (u t).injective (by
      rw [map_zero, ← hu, hy, Pi.single_eq_of_ne (Ne.symm hj)])
    have hj' := hu j y
    rw [hy, Pi.single_eq_same, show y (p j) = 0 from by rw [h, ht], map_zero] at hj'
    exact one_ne_zero hj'
  have sur : Function.Surjective p := by
    intro i
    by_contra h
    have := hd i
    have he : (Pi.single i 1 : Blocks L d) = 0 := by
      apply F.injective
      funext j
      rw [hu, Pi.single_eq_of_ne (show p j ≠ i from fun e => h ⟨j, e⟩), map_zero, map_zero]
      rfl
    exact one_ne_zero (α := Mat L (d i)) (by simpa using congrFun he i)
  apply Fintype.sum_bijective p ⟨inj, sur⟩
  intro j
  rw [hu, Matrix.trace_map]

-- 同时扭转群代数和矩阵的系数，得到新的线性分解。
private theorem fixed (hd : ∀ i, NeZero (d i))
    (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (g : G) (σ : L ≃+* L) :
    σ (∑ i, Matrix.trace (e (single g 1) i)) = ∑ i, Matrix.trace (e (single g 1) i) := by
  let w : Blocks L d ≃+* Blocks L d :=
    RingEquiv.piCongrRight (fun i => σ.mapMatrix (m := Fin (d i)))
  let f := (mapRingEquiv G σ.symm).trans (e.toRingEquiv.trans w)
  have hf (r : L) : f (algebraMap L _ r) = algebraMap L _ r := by
    have h : mapRingEquiv G σ.symm (algebraMap L (MonoidAlgebra L G) r) =
        algebraMap L _ (σ.symm r) := by simp [coe_algebraMap]
    change w (e (mapRingEquiv G σ.symm _)) = _
    rw [h, e.commutes]
    funext i
    change (algebraMap L (Mat L (d i)) (σ.symm r)).map σ = algebraMap L _ r
    ext a b
    simp [Matrix.algebraMap_matrix_apply, apply_ite σ]
  let e' : MonoidAlgebra L G ≃ₐ[L] Blocks L d := AlgEquiv.ofRingEquiv hf
  have hi := invariant hd hd (e.symm.trans e') (e (single g 1))
  simp only [AlgEquiv.trans_apply, e.symm_apply_apply] at hi
  refine Eq.trans ?_ hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidHom.map_trace]
  change _ = Matrix.trace ((e (mapRingEquiv G σ.symm (single g 1)) i).map σ)
  rw [mapRingEquiv_single, map_one]

-- 正特征下，Frobenius 不变性使每个群基值都落在素域中。
private theorem descend (x : AlgebraicClosure K)
    (hx : ∀ σ : AlgebraicClosure K ≃+* AlgebraicClosure K, σ x = x) :
    ∃ a : K, algebraMap K (AlgebraicClosure K) a = x := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | rfl
  · have : Fact p.Prime := ⟨h⟩
    have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_ringHom (algebraMap K (AlgebraicClosure K)).injective p
    have hpow : x ^ p = x := hx (frobeniusEquiv _ p)
    obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p _).mp
      ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr hpow)
    exact ⟨z, by rw [map_intCast, hz]⟩
  · have := CharP.charP_to_charZero K
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).mpr
      (fun σ => hx σ.toRingEquiv)

private theorem card_ne (K G : Type) [Field K] [Group G] [Finite G]
    [IsSemisimpleRing (MonoidAlgebra K G)] : (Nat.card G : K) ≠ 0 := by
  classical
  let := Fintype.ofFinite G
  let t : MonoidAlgebra K G := ∑ g : G, single g 1
  have ht (g : G) : t.coeff g = 1 := by
    simp [t, coeff_sum, Finsupp.finsetSum_apply, coeff_single]
  have mul (g : G) : t * of K G g = t := by
    ext h
    simp [of_apply, ht]
  intro hz
  have htt : t * t = 0 := by
    calc
      t * t = ∑ g : G, t * of K G g := Finset.mul_sum _ _ _
      _ = 0 := by
        simp only [mul, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
          ← Nat.cast_smul_eq_nsmul K, hz, zero_smul]
  have htx (x : MonoidAlgebra K G) : t * (x * t) = 0 := by
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [← mul_assoc, mul, htt]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy, add_zero]
    | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero]
  obtain ⟨e, he, heq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {t})
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (show e ∈ Ideal.span {t} by rw [heq]; exact Ideal.subset_span (Set.mem_singleton e))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (show t ∈ Ideal.span {e} by rw [← heq]; exact Ideal.subset_span (Set.mem_singleton t))
  have hte := htx a
  rw [ha, ← hc, mul_assoc, he.eq, hc] at hte
  simpa [hte] using ht 1

private theorem trace_ext (x y : Blocks L d)
    (h : ∀ a : Blocks L d, ∑ i, Matrix.trace (a i * x i) =
      ∑ i, Matrix.trace (a i * y i)) : x = y := by
  funext i
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro a
  have aux (w : Blocks L d) :
      ∑ j, Matrix.trace (Pi.single (M := fun t => Mat L (d t)) i a j * w j) =
        Matrix.trace (a * w i) := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, zero_mul, Matrix.trace_zero]
    · simp
  exact (aux x).symm.trans ((h (Pi.single i a)).trans (aux y))

private theorem extend (z : MonoidAlgebra L G) (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d)
    (hz : ∀ g : G, z.coeff g = ∑ i, Matrix.trace (e (single g⁻¹ 1) i))
    (x : MonoidAlgebra L G) :
    (x * z).coeff 1 = ∑ i, Matrix.trace (e x i) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [hz]
  | add x y hx hy => simp [add_mul, hx, hy, Finset.sum_add_distrib]
  | smul r x hx => simp [hx, Matrix.trace_smul, Finset.mul_sum]

private theorem central (z : MonoidAlgebra K G)
    (T : MonoidAlgebra K G →ₗ[K] K) (ht : ∀ x, T x = (x * z).coeff 1)
    (h : ∀ x y, T (x * y) = T (y * x)) (x : MonoidAlgebra K G) : x * z = z * x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext t
    have hh := h (single g 1) (single t⁻¹ 1)
    simp only [ht, single_mul_single, one_mul, coeff_single_mul_apply, mul_one, mul_inv_rev,
      inv_inv] at hh
    simpa using hh.symm
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

private theorem regular (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d)
    (z : MonoidAlgebra L G)
    (h : ∀ x, (x * z).coeff 1 = ∑ i, Matrix.trace (e x i)) :
    Function.Injective (fun x => x * z) := by
  intro x y hxy
  apply e.injective
  apply trace_ext
  intro a
  obtain ⟨w, rfl⟩ := e.surjective a
  have ht : ((w * x) * z).coeff 1 = ((w * y) * z).coeff 1 := by
    change x * z = y * z at hxy
    rw [mul_assoc, mul_assoc, hxy]
  simpa only [h, map_mul, Pi.mul_apply] using ht

end OMA.S_mo_485976_c2

open OMA.S_mo_485976_c2 MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_485976_c2.main := by
  intro K G _ _ _ _
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let j := mapRingHom G ι
  have : NeZero (Nat.card G : L) := ⟨by
    rw [← map_natCast ι]
    exact (map_ne_zero_iff ι ι.injective).mpr (card_ne K G)⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed L (MonoidAlgebra L G)
  refine ⟨⟨n, d, hd, ⟨e⟩⟩, ?_⟩
  choose c hc using fun g : G => descend (K := K) _ (fixed hd e g)
  let z : MonoidAlgebra K G := ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => c g⁻¹))
  have hz (g : G) : z.coeff g = c g⁻¹ := by simp [z]
  have hL := extend (j z) e (fun g => by
    rw [show (j z).coeff g = ι (z.coeff g) from coeff_mapRingHom _ _ _, hz]
    exact hc g⁻¹)
  let T : MonoidAlgebra K G →ₗ[K] K :=
    { toFun := fun x => (x * z).coeff 1
      map_add' := by intros; simp [add_mul]
      map_smul' := by intros; simp }
  have ht (x : MonoidAlgebra K G) : ι (T x) = ∑ i, Matrix.trace (e (j x) i) := by
    change ι ((x * z).coeff 1) = _
    rw [← coeff_mapRingHom, map_mul]
    exact hL (j x)
  have comm (x y) : T (x * y) = T (y * x) := by
    apply ι.injective
    simp only [ht, map_mul, Pi.mul_apply]
    exact Finset.sum_congr rfl (fun i _ => Matrix.trace_mul_comm _ _)
  have hcent := central z T (fun _ => rfl) comm
  refine ⟨T, ?_, z, ?_, hcent, ?_, ?_, ?_⟩
  · intro m b hb f x
    refine (ht x).trans ?_
    simpa only [AlgEquiv.trans_apply, e.symm_apply_apply] using
      (invariant hd hb (e.symm.trans f) (e (j x))).symm
  · have inj : Function.Injective (LinearMap.mulRight K z) := by
      intro x y h
      change x * z = y * z at h
      have he := congrArg j h
      rw [map_mul, map_mul] at he
      have eq := regular e (j z) hL he
      ext g
      apply ι.injective
      simpa [j] using congrArg (fun a : MonoidAlgebra L G => a.coeff g) eq
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective inj 1
    change w * z = 1 at hw
    exact ⟨⟨z, w, (hcent w).symm.trans hw, hw⟩, rfl⟩
  · intro g
    change z.coeff g = (single g⁻¹ 1 * z).coeff 1
    simp
  · intro a b
    change (a * b * z).coeff 1 = _
    rw [mul_assoc]
  · intro w hw
    ext g
    have hh := hw (single g⁻¹ 1) 1
    change (single g⁻¹ 1 * 1 * z).coeff 1 = _ at hh
    simpa using hh.symm
