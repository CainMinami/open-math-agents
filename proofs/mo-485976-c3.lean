import OMAStatements.S_mo_485976_c3
import Mathlib
-- ID: mo-485976-c3
-- UTC: 2027-01-02T08:42:56Z
-- Source: 8e62223f372e793a427b509925fde7a27ecb92e5
-- Model: GPT-6
open OMA.S_mo_485976_c3 MonoidAlgebra

set_option maxHeartbeats 30000000 in
theorem OMA.solution : type_of% @OMA.S_mo_485976_c3.main := by
  have step_1 (K G : Type) [Field K] [Group G] [Finite G]
      [IsSemisimpleRing (MonoidAlgebra K G)] :
      (Nat.card G : K) ≠ 0 ∧
      ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
        Nonempty (MonoidAlgebra (AlgebraicClosure K) G ≃ₐ[AlgebraicClosure K] Blocks (AlgebraicClosure K) d) := by
    classical
    let := Fintype.ofFinite G
    let z : MonoidAlgebra K G := ∑ g : G, single g 1
    have cz (g : G) : z.coeff g = 1 := by simp [z, coeff_sum, coeff_single, Finsupp.single_apply]
    have az (x : MonoidAlgebra K G) : ∃ c : K, x * z = c • z := by
      induction x using MonoidAlgebra.induction_on with
      | of g => exact ⟨1, by ext t; simp [MonoidAlgebra.of_apply, cz]⟩
      | add x y hx hy =>
        obtain ⟨c,hc⟩ := hx
        obtain ⟨d,hd⟩ := hy
        exact ⟨c+d, by rw [add_mul, hc, hd, add_smul]⟩
      | smul r x hx =>
        obtain ⟨c,hc⟩ := hx
        exact ⟨r*c, by rw [smul_mul_assoc, hc, mul_smul]⟩
    have hn : (Nat.card G : K) ≠ 0 := by
      intro h
      have zz : z * z = 0 := by
        conv_lhs => lhs; unfold z
        rw [Finset.sum_mul]
        have h' (g : G) : single g (1 : K) * z = z := by ext; simp [cz]
        simp_rw [h']
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, Fintype.card_eq_nat_card, h, zero_smul]
      have hz : z ∈ Ideal.jacobson (⊥ : Ideal (MonoidAlgebra K G)) := by
        apply Ideal.mem_jacobson_iff.mpr
        intro y
        obtain ⟨c,hc⟩ := az y
        refine ⟨1-y*z, ?_⟩
        rw [mul_assoc, hc, sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, zz, smul_zero, smul_zero]
        simp
      rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, Ideal.mem_bot] at hz
      simpa [hz] using cz 1
    refine ⟨hn, ?_⟩
    let : NeZero (Nat.card G : AlgebraicClosure K) :=
      ⟨by simpa using (map_ne_zero_iff (algebraMap K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective).mpr hn⟩
    exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed (AlgebraicClosure K)
      (MonoidAlgebra (AlgebraicClosure K) G)

  have step_2 {L G : Type} [Field L] [Group G] [Finite G]
      {n : ℕ} {d : Fin n → ℕ} (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d)
      (i : Fin n) (M : Matrix (Fin (d i)) (Fin (d i)) L) :
      (Nat.card G : L) * (e.symm (Pi.single i M)).coeff 1 = (d i : L) * M.trace := by
    classical
    let := Fintype.ofFinite G
    let x := e.symm (Pi.single i M)
    have reg : LinearMap.trace L _ (LinearMap.mulLeft L x) = (Nat.card G : L) * x.coeff 1 := by
      rw [LinearMap.trace_eq_matrix_trace L (MonoidAlgebra.basis G L)]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, basis_apply, LinearMap.mulLeft_apply]
      change (∑ g : G, (x * single g 1).coeff g) = _
      simp
    let P (j : Fin (d i)) : MonoidAlgebra L G →ₗ[L] (Fin (d i) → L) :=
      { toFun := fun y a => e y i a j
        map_add' := by intros; simp; rfl
        map_smul' := by intros; simp; rfl }
    let Q (j : Fin (d i)) : (Fin (d i) → L) →ₗ[L] MonoidAlgebra L G :=
      { toFun := fun v => e.symm (Pi.single i (Matrix.of fun a b => if b = j then v a else 0))
        map_add' := by
          intro u v
          rw [← map_add, ← Pi.single_add]
          congr 2
          ext a b
          by_cases h : b = j <;> simp [h]
        map_smul' := by
          intro r v
          simp only [RingHom.id_apply, ← map_smul, ← Pi.single_smul]
          congr 2
          ext a b
          by_cases h : b = j <;> simp [h] }
    have pq (j : Fin (d i)) : (M.toLin'.comp (P j)).comp (Q j) = M.toLin' := by
      apply LinearMap.ext
      intro v
      change M.toLin' (P j (Q j v)) = _
      congr 1
      ext a
      simp [P,Q]
    have dec : LinearMap.mulLeft L x = ∑ j, (Q j).comp (M.toLin'.comp (P j)) := by
      apply LinearMap.ext
      intro y
      apply e.injective
      rw [LinearMap.mulLeft_apply, map_mul, LinearMap.sum_apply, map_sum]
      funext k
      by_cases hk : k = i
      · subst k
        ext a b
        simp [x, P, Q, Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      · simp [x, Q, Finset.sum_apply, Pi.single_eq_of_ne hk]
    rw [← reg, dec, map_sum]
    simp_rw [LinearMap.trace_comp_comm' (M.toLin'.comp (P _)) (Q _), pq, Matrix.trace_toLin'_eq]
    simp

  have step_3 {L G : Type} [Field L] [Group G] [Finite G]
      (hn : (Nat.card G : L) ≠ 0) {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, NeZero (d i))
      (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (i : Fin n) :
      (d i : L) ≠ 0 ∧ e.symm (Pi.single i 1) =
        ((d i : L) / (Nat.card G : L)) •
          ∑ᶠ g : G, Matrix.trace (e (single g⁻¹ (1 : L)) i) • single g (1 : L) := by
    classical
    let := Fintype.ofFinite G
    have hc (g : G) : (Nat.card G : L) * (e.symm (Pi.single i 1)).coeff g =
        (d i : L) * Matrix.trace (e (single g⁻¹ 1) i) := by
      have H := step_2 e i (e (single g⁻¹ 1) i)
      have he : e.symm (Pi.single i (e (single g⁻¹ 1) i)) =
          single g⁻¹ 1 * e.symm (Pi.single i 1) := by
        apply e.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ← Pi.single_mul_right, mul_one]
      rw [he] at H
      simpa using H
    constructor
    · intro h
      have hz : e.symm (Pi.single i 1) = 0 := by
        ext g
        simpa [h, hn, -Nat.card_eq_fintype_card] using hc g
      have hh := congrArg (fun x => e x i) hz
      let := hd i
      simp at hh
    · rw [finsum_eq_sum_of_fintype]
      ext g
      simp [-Nat.card_eq_fintype_card, coeff_sum, coeff_single, Finsupp.single_apply]
      have := hc g
      field_simp
      linear_combination this

  have step_4 {L G : Type} [Field L] [Group G]
      {n : ℕ} {d : Fin n → ℕ} (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d)
      (z : MonoidAlgebra L G) (hz : ∀ x, x * z = z * x) (i : Fin n) :
      ∃ c : L, e z i = c • 1 := by
    have hc : ∀ A : Matrix (Fin (d i)) (Fin (d i)) L, A * e z i = e z i * A := by
      intro A
      have H := congrArg (fun y => e y i) (hz (e.symm (Pi.single i A)))
      simpa using H
    obtain ⟨c,hc'⟩ := Matrix.mem_range_scalar_of_commute_single (M := e z i)
      (fun a b _ => hc _)
    refine ⟨c, hc'.symm.trans ?_⟩
    ext a b
    by_cases h : a = b <;> simp [Matrix.scalar_apply, h]

  have step_5 {L G : Type} [Field L] [Group G] [Finite G]
      (hn : (Nat.card G : L) ≠ 0) {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, NeZero (d i))
      (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) :
      (∑ i, ((Nat.card G : L) / (d i : L)) • e.symm (Pi.single i 1)) ^ 2 =
        ∑ᶠ x : G, ∑ᶠ y : G, single (x * y * x⁻¹ * y⁻¹) (1 : L) := by
    classical
    let := Fintype.ofFinite G
    let U := MonoidAlgebra.of L G
    let C (y : G) := ∑ x : G, U x * U y * U x⁻¹
    have cen (y : G) (a : MonoidAlgebra L G) : a * C y = C y * a := by
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        change U g * C y = C y * U g
        unfold C
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun x => ?_
        simp only [← map_mul]
        congr 1
        group
      | add a b ha hb => rw [add_mul, mul_add, ha, hb]
      | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, ha]
    apply e.injective
    funext i
    obtain ⟨hi, idemp⟩ := step_3 hn hd e i
    let r := (Nat.card G : L) / (d i : L)
    have avg (y : G) : e (C y) i = (r * (e (U y) i).trace) • 1 := by
      obtain ⟨c,hc⟩ := step_4 e (C y) (cen y) i
      have htr : (e (C y) i).trace = (Nat.card G : L) * (e (U y) i).trace := by
        unfold C
        rw [map_sum, Finset.sum_apply, Matrix.trace_sum]
        have ht (x : G) : (e (U x * U y * U x⁻¹) i).trace = (e (U y) i).trace := by
          rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, Matrix.trace_mul_cycle,
            ← Pi.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Pi.one_apply, one_mul]
        simp_rw [ht]
        simp
      rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
      rw [hc]
      congr 1
      unfold r
      field_simp
      rw [Fintype.card_fin] at htr
      linear_combination htr
    have proj : e (∑ j, ((Nat.card G : L) / (d j : L)) • e.symm (Pi.single j 1)) i = r • 1 := by
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [r]
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    have hsum : (∑ y : G, (e (U y⁻¹) i).trace • e (U y) i) = r • 1 := by
      rw [finsum_eq_sum_of_fintype] at idemp
      have hh := congrArg (fun a => e a i) idemp
      simp only [AlgEquiv.apply_symm_apply, Pi.single_eq_same, map_smul, map_sum,
        Pi.smul_apply, Finset.sum_apply] at hh
      conv_rhs => rw [hh, smul_smul]
      have hr : r * ((d i : L) / (Nat.card G : L)) = 1 := by unfold r; field_simp
      rw [hr, one_smul]
      rfl
    have hcomm : (∑ᶠ x : G, ∑ᶠ y : G, single (x*y*x⁻¹*y⁻¹) (1 : L)) =
        ∑ y : G, C y * U y⁻¹ := by
      simp_rw [finsum_eq_sum_of_fintype, C, Finset.sum_mul, ← map_mul]
      rw [Finset.sum_comm]
      rfl
    rw [hcomm, map_pow, Pi.pow_apply, proj, map_sum, Finset.sum_apply]
    simp_rw [map_mul, Pi.mul_apply, avg, smul_mul_assoc, one_mul, mul_smul, ← Finset.smul_sum]
    have hs : (∑ y : G, (e (U y) i).trace • e (U y⁻¹) i) = r • 1 := by
      refine Eq.trans ?_ hsum
      exact Fintype.sum_bijective Inv.inv inv_involutive.bijective _ _ (by intro y; simp)
    rw [hs, sq, smul_mul_assoc, one_mul]

  have step_6 {L G : Type} [Field L] [Group G] [Finite G]
      {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, NeZero (d i))
      (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) :
      n = Nat.card (ConjClasses G) := by
    classical
    let := Fintype.ofFinite (ConjClasses G)
    let Z : (ConjClasses G → L) →ₗ[L] MonoidAlgebra L G :=
      { toFun := fun f => ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => f (ConjClasses.mk g)))
        map_add' := by intros; ext; rfl
        map_smul' := by intros; ext; rfl }
    have cz (f : ConjClasses G → L) (g : G) : (Z f).coeff g = f (ConjClasses.mk g) := rfl
    have cen (f : ConjClasses G → L) (x : MonoidAlgebra L G) : x * Z f = Z f * x := by
      induction x using MonoidAlgebra.induction_on with
      | of g =>
        ext t
        simp only [of_apply, coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one, cz]
        exact congrArg f (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, by group⟩))
      | add a b ha hb => rw [add_mul, mul_add, ha, hb]
      | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, ha]
    let T : (ConjClasses G → L) →ₗ[L] (Fin n → L) :=
      { toFun := fun f i => e (Z f) i 0 0
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    have inj : Function.Injective T := by
      intro f g h
      have he : Z f = Z g := by
        apply e.injective
        funext i
        obtain ⟨a,ha⟩ := step_4 e (Z f) (cen f) i
        obtain ⟨b,hb⟩ := step_4 e (Z g) (cen g) i
        have hh : e (Z f) i 0 0 = e (Z g) i 0 0 := congrFun h i
        simp [ha,hb] at hh
        rw [ha,hb,hh]
      funext c
      obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective c
      exact congrArg (fun y => y.coeff g) he
    have sur : Function.Surjective T := by
      intro v
      let x := e.symm (fun i => v i • 1)
      have hx (g : G) : single g 1 * x = x * single g 1 := by
        apply e.injective
        funext i
        simp [x]
      have cc (a b : G) (hab : ConjClasses.mk a = ConjClasses.mk b) : x.coeff a = x.coeff b := by
        obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
        simpa using congrArg (fun y => y.coeff (g*a)) (hx g)
      choose rep hrep using (ConjClasses.mk_surjective (α := G))
      let f := fun c => x.coeff (rep c)
      have hf : Z f = x := by
        ext g
        exact cc _ _ (hrep _)
      refine ⟨f, ?_⟩
      funext i
      change e (Z f) i 0 0 = _
      simp [hf,x]
    simpa using (LinearEquiv.ofBijective T ⟨inj,sur⟩).finrank_eq.symm

  -- Reduction to a common integral character sum in every splitting.
  have step_7
      (H : ∀ (K G : Type) [Field K] [Group G] [Finite G]
        [IsSemisimpleRing (MonoidAlgebra K G)], ∃ m : G → ℤ,
          ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
            ∀ (e : MonoidAlgebra (AlgebraicClosure K) G ≃ₐ[AlgebraicClosure K] Blocks (AlgebraicClosure K) d)
              (g : G), (m g : AlgebraicClosure K) = ∑ i, Matrix.trace (e (single g 1) i)) :
      type_of% @OMA.S_mo_485976_c3.main := by
    classical
    intro K G _ _ _ _
    let L := AlgebraicClosure K
    let f := algebraMap K L
    let ι := mapRingHom G f
    have fi : Function.Injective f := f.injective
    have ii : Function.Injective ι := by
      intro x y he
      ext g
      apply fi
      exact congrArg (fun a => a.coeff g) he
    obtain ⟨hk,ex⟩ := step_1 K G
    have hn : (Nat.card G : L) ≠ 0 := by simpa using (map_ne_zero_iff f fi).mpr hk
    obtain ⟨m,hm⟩ := H K G
    let z : MonoidAlgebra K G := ofCoeff (Finsupp.equivFunOnFinite.symm (fun g : G => (m g⁻¹ : K)))
    have cz (g : G) : z.coeff g = (m g⁻¹ : K) := rfl
    let t : MonoidAlgebra K G →ₗ[K] K :=
      { toFun := fun a => (a * z).coeff 1
        map_add' := by intros; simp [add_mul]
        map_smul' := by intros; simp }
    have tg (g : G) : t (single g 1) = (m g : K) := by
      change (single g 1 * z).coeff 1 = _
      simp [cz]
    have zsum (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, NeZero (d i))
        (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) :
        ι z = ∑ᶠ g : G, (∑ i, Matrix.trace (e (single g⁻¹ 1) i)) • single g (1 : L) := by
      let := Fintype.ofFinite G
      rw [finsum_eq_sum_of_fintype]
      ext g
      simp [ι, coeff_mapRingHom, cz, coeff_sum, coeff_single, Finsupp.single_apply]
      exact hm n d hd e _
    have zw (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, NeZero (d i))
        (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) :
        ι z = ∑ i, ((Nat.card G : L) / (d i : L)) • e.symm (Pi.single i 1) := by
      let := Fintype.ofFinite G
      rw [zsum n d hd e, finsum_eq_sum_of_fintype]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hi,hp⟩ := step_3 hn hd e i
      rw [hp, finsum_eq_sum_of_fintype, smul_smul, show (Nat.card G : L) / d i * (d i / (Nat.card G : L)) = 1 by exact div_mul_div_cancel₀ hi |>.trans (div_self hn), one_smul]
    have zi (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, NeZero (d i))
        (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (i : Fin n) :
        e (ι z) i = ((Nat.card G : L) / (d i : L)) • 1 := by
      rw [zw n d hd e, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    have tall (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, NeZero (d i))
        (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (x : MonoidAlgebra K G) :
        f (t x) = ∑ i, Matrix.trace (e (ι x) i) := by
      induction x using MonoidAlgebra.induction_on with
      | of g =>
        rw [of_apply,tg,map_intCast]
        simpa only [ι,mapRingHom_single,map_one] using hm n d hd e g
      | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, Matrix.trace_add, Finset.sum_add_distrib]
      | smul r x hx =>
        have hs : ι (r • x) = f r • ι x := by
          ext g
          simp [ι,coeff_mapRingHom]
        rw [map_smul, smul_eq_mul, map_mul, hx, hs, map_smul, Finset.mul_sum]
        simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul]
    refine ⟨hk, ex, t, fun g => ⟨m g, tg g⟩, ?_, ?_⟩
    · intro n d hd e
      refine ⟨step_6 hd e, fun i => (step_3 hn hd e i).1, tall n d hd e, ?_⟩
      intro g
      rw [tg, map_intCast]
      exact hm n d hd e g
    obtain ⟨n,d,hd,⟨e⟩⟩ := ex
    have hz (x : MonoidAlgebra K G) : x * z = z * x := by
      apply ii
      apply e.injective
      funext i
      simp only [map_mul,Pi.mul_apply,zi n d hd e,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    have inj : Function.Injective (LinearMap.mulLeft K z) := by
      intro x y h
      change z * x = z * y at h
      apply ii
      apply e.injective
      funext i
      have hh := congrArg (fun a => e (ι a) i) h
      simp only [map_mul, Pi.mul_apply, zi n d hd e, smul_mul_assoc, one_mul] at hh
      exact smul_right_injective _ (div_ne_zero hn (step_3 hn hd e i).1) hh
    obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj 1
    change z * w = 1 at hw
    refine ⟨⟨z,w,hw,(hz w).trans hw⟩, hz, fun g => (tg g⁻¹).symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      change (a*b*z).coeff 1 = _
      rw [mul_assoc]
    · intro u hu
      ext g
      have hh := hu (single g⁻¹ 1) 1
      rw [mul_one,tg,one_mul] at hh
      simpa [cz] using hh.symm
    · apply ii
      change ι (z^2) = _
      rw [map_pow,zw n d hd e,step_5 hn hd e]
      let := Fintype.ofFinite G
      simp only [finsum_eq_sum_of_fintype, ι, map_sum, mapRingHom_single, map_one]
    · apply fi
      change f (t z) = _
      rw [tall n d hd e]
      have ht (i : Fin n) : (e (ι z) i).trace = (Nat.card G : L) := by
        rw [zi n d hd e, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
          div_mul_cancel₀ _ (step_3 hn hd e i).1]
      simp_rw [ht]
      simp [step_6 hd e, mul_comm]
    · intro k a ha E
      have wi (i : Fin k) : E (ι w) i = ((a i : L) / (Nat.card G : L)) • 1 := by
        have hh := congrArg (fun b => E (ι b) i) hw
        simp only [map_mul, Pi.mul_apply, zi k a ha E, smul_mul_assoc, one_mul, map_one, Pi.one_apply] at hh
        apply smul_right_injective _ (div_ne_zero hn (step_3 hn ha E i).1)
        dsimp only
        rw [hh, smul_smul, show (Nat.card G : L) / a i * (a i / (Nat.card G : L)) = 1 by
              exact (div_mul_div_cancel₀ (step_3 hn ha E i).1).trans (div_self hn), one_smul]
      refine ⟨zi k a ha E, wi, zw k a ha E, ?_, fun i => (step_3 hn ha E i).2, zsum k a ha E⟩
      apply E.injective
      funext i
      change E (ι w) i = _
      rw [wi, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp

  have step_8 {A L G : Type} [Field A] [Field L] [Group G] [Finite G]
      {n : ℕ} {d : Fin n → ℕ} (e : MonoidAlgebra A G ≃ₐ[A] Blocks A d) (f : A →+* L) :
      ∃ E : MonoidAlgebra L G ≃ₐ[L] Blocks L d,
        ∀ g : G, (∑ i, (E (single g 1) i).trace) = f (∑ i, (e (single g 1) i).trace) := by
    classical
    let := Fintype.ofFinite G
    let V : G →* Blocks L d :=
      { toFun := fun g i => f.mapMatrix (e (MonoidAlgebra.of A G g) i)
        map_one' := by funext i; simp only [map_one,Pi.one_apply]
        map_mul' := by intros; funext i; simp only [map_mul, Pi.mul_apply] }
    let T := MonoidAlgebra.lift L (Blocks L d) G V
    have ht (x : MonoidAlgebra A G) (i : Fin n) :
        T (mapRingHom G f x) i = f.mapMatrix (e x i) := by
      induction x using MonoidAlgebra.induction_on with
      | of g =>
        rw [of_apply,mapRingHom_single,map_one]
        change T (MonoidAlgebra.of L G g) i = _
        unfold T; rw [lift_of]
        rfl
      | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
      | smul a x hx =>
        have h : mapRingHom G f (a • x) = f a • mapRingHom G f x := by ext; simp [coeff_mapRingHom]
        rw [h,map_smul,Pi.smul_apply,hx,map_smul,Pi.smul_apply]
        ext b c
        change f a * f _ = f (a * _)
        rw [map_mul]
    have sur : Function.Surjective T := by
      intro y
      have mem (i : Fin n) (M : Matrix (Fin (d i)) (Fin (d i)) L) :
          (Pi.single i M : Blocks L d) ∈ T.toLinearMap.range := by
        induction M using Matrix.induction_on' with
        | h_zero => simp
        | h_add p q hp hq => rw [Pi.single_add]; exact Submodule.add_mem _ hp hq
        | h_std_basis a b x =>
          refine ⟨x • mapRingHom G f (e.symm (Pi.single i (Matrix.single a b 1))), ?_⟩
          funext j
          simp only [AlgHom.toLinearMap_apply,map_smul,Pi.smul_apply,ht,AlgEquiv.apply_symm_apply]
          by_cases h : j = i
          · subst j
            simp only [Pi.single_eq_same]
            ext c t
            simp [Matrix.single_apply, RingHom.mapMatrix_apply]
          · simp [Pi.single_eq_of_ne h]
      have hy : y = ∑ i, Pi.single i (y i) := by
        funext i
        rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
      change y ∈ T.toLinearMap.range
      rw [hy]
      exact Submodule.sum_mem _ fun i _ => mem i _
    have dim : Module.finrank L (MonoidAlgebra L G) = Module.finrank L (Blocks L d) := by
      have h := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G A)] at h
      rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G L)]
      simpa [Blocks, Module.finrank_pi_fintype, Module.finrank_matrix] using h
    refine ⟨AlgEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := T.toLinearMap)).mpr sur, sur⟩, ?_⟩
    intro g
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (T (MonoidAlgebra.of L G g) i).trace = _
    unfold T
    rw [lift_of]
    simp [V,Matrix.trace, RingHom.mapMatrix_apply,of_apply]

  have step_9 {L G : Type} [Field L] [Group G] [Finite G]
      (hn : (Nat.card G : L) ≠ 0) {n k : ℕ} {d : Fin n → ℕ} {a : Fin k → ℕ}
      (hd : ∀ i, NeZero (d i)) (ha : ∀ j, NeZero (a j))
      (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (E : MonoidAlgebra L G ≃ₐ[L] Blocks L a)
      (x : MonoidAlgebra L G) :
      (∑ i, (e x i).trace) = ∑ j, (E x j).trace := by
    classical
    let p (i : Fin n) := e.symm (Pi.single i 1)
    have pick (i : Fin n) : ∃ j, E (p i) j = 1 := by
      have cen (y : MonoidAlgebra L G) : y * p i = p i * y := by
        apply e.injective
        rw [map_mul,map_mul]
        simp only [p,AlgEquiv.apply_symm_apply,← Pi.single_mul_right,← Pi.single_mul_left,mul_one,one_mul]
      by_contra! h
      have he : E (p i) = 0 := by
        funext j
        obtain ⟨c,hc⟩ := step_4 E (p i) cen j
        have hh : p i * p i = p i := by
          apply e.injective
          simp [p,← Pi.single_mul]
        have hcc := congrArg (fun y => E y j 0 0) hh
        simp [hc] at hcc
        have h0 : c * (c-1) = 0 := by rw [mul_sub,mul_one,hcc,sub_self]
        rcases (mul_eq_zero.mp h0).imp_right sub_eq_zero.mp with h0|h1
        · simp [hc,h0]
        · exact (h j (by simp [hc,h1])).elim
      have hp : p i = 0 := E.injective (by rw [he,map_zero])
      have hh := congrArg (fun y => e y i) hp
      simp [p] at hh
    choose b hb using pick
    have bi : Function.Injective b := by
      intro i j hij
      by_contra h
      have ho : p i * p j = 0 := by
        apply e.injective
        simp [p, ← Pi.single_mul_right, Pi.single_eq_of_ne (Ne.symm h)]
      have hh := congrArg (fun y => E y (b j)) ho
      have hi := hb i
      rw [hij] at hi
      simp [hi,hb] at hh
    have bij : Function.Bijective b := (Fintype.bijective_iff_injective_and_card b).mpr
      ⟨bi, by simp [step_6 hd e, step_6 ha E]⟩
    have pe (i : Fin n) : E (p i) = Pi.single (b i) 1 := by
      funext j
      obtain ⟨l,rfl⟩ := bij.2 j
      by_cases h : i = l
      · subst l; simp [hb]
      have ho : p i * p l = 0 := by
        apply e.injective
        simp [p, ← Pi.single_mul_right, Pi.single_eq_of_ne (Ne.symm h)]
      have hh := congrArg (fun y => E y (b l)) ho
      simpa [hb, Pi.single_eq_of_ne (Ne.symm (bi.ne h))] using hh
    refine Fintype.sum_bijective b bij _ _ fun i => ?_
    have hdime : d i = a (b i) := by
      let T : Matrix (Fin (d i)) (Fin (d i)) L →ₗ[L] Matrix (Fin (a (b i))) (Fin (a (b i))) L :=
        { toFun := fun M => E (e.symm (Pi.single i M)) (b i)
          map_add' := by intros; simp [Pi.single_add]
          map_smul' := by intros; simp [Pi.single_smul] }
      have ht (y : MonoidAlgebra L G) : T (e y i) = E y (b i) := by
        have hy : e.symm (Pi.single i (e y i)) = y * p i := by
          apply e.injective
          simp [p, ← Pi.single_mul_right]
        simp [T,hy,hb]
      have hT : Function.Bijective T := by
        constructor
        · intro M N he
          have aux (A : Matrix (Fin (d i)) (Fin (d i)) L) :
              E (e.symm (Pi.single i A)) = Pi.single (b i) (T A) := by
            have hp : e.symm (Pi.single i A) * p i = e.symm (Pi.single i A) := by
              apply e.injective
              simp [p, ← Pi.single_mul]
            conv_lhs => rw [← hp,map_mul,pe,← Pi.single_mul_right,mul_one]
            rfl
          have h := E.injective ((aux M).trans (by rw [he,← aux]))
          simpa using congrFun (e.symm.injective h) i
        · intro B
          exact ⟨e (E.symm (Pi.single (b i) B)) i, by rw [ht]; simp⟩
      have hh := (LinearEquiv.ofBijective T hT).finrank_eq
      simp [Module.finrank_matrix] at hh
      nlinarith
    have h1 := step_2 e i (e x i)
    have h2 := step_2 E (b i) (E x (b i))
    have he : e.symm (Pi.single i (e x i)) = x * p i := by
      apply e.injective
      simp [p, ← Pi.single_mul_right]
    have hE : E.symm (Pi.single (b i) (E x (b i))) = x * p i := by
      apply E.injective
      simp [pe, ← Pi.single_mul_right]
    rw [he] at h1
    rw [hE,← (congrArg (Nat.cast : ℕ → L) hdime)] at h2
    exact mul_left_cancel₀ (step_3 hn hd e i).1 (h1.symm.trans h2)

  have step_10 {L G : Type} [Field L] [IsAlgClosed L] [Group G] [Finite G]
      {n : ℕ} {d : Fin n → ℕ} (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d)
      (g : G) : IsIntegral ℤ (∑ i, (e (single g 1) i).trace) := by
    apply IsIntegral.sum
    intro i _
    let M := e (MonoidAlgebra.of L G g) i
    have hp : M ^ orderOf g = 1 := by
      unfold M
      rw [← Pi.pow_apply, ← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one, Pi.one_apply]
    change IsIntegral ℤ M.trace
    rw [Matrix.trace_eq_sum_roots_charpoly]
    apply IsIntegral.multiset_sum
    intro u hu
    have hev : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' M) u := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
      change (Matrix.toLin' M).charpoly.IsRoot u
      rw [Matrix.charpoly_toLin']
      exact (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hu
    have h := hev.pow (orderOf g)
    rw [← map_pow, hp, map_one] at h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have hu1 : u ^ orderOf g = 1 := by
      apply smul_left_injective L hv.2
      dsimp only
      rw [← hv.apply_eq_smul, one_smul]
      rfl
    exact IsIntegral.of_pow (orderOf_pos g) (by rw [hu1]; exact isIntegral_one)

  have step_11 {L G : Type} [Field L] [IsAlgClosed L] [Group G] [Finite G]
      (hn : (Nat.card G : L) ≠ 0) (P : Type) [Field P] [PerfectField P] [Algebra P L]
      (hp : ∀ x : P, IsIntegral ℤ x → ∃ m : ℤ, (m : P) = x) :
      ∃ m : G → ℤ, ∀ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) →
        ∀ (e : MonoidAlgebra L G ≃ₐ[L] Blocks L d) (g : G),
          (m g : L) = ∑ i, Matrix.trace (e (single g 1) i) := by
    classical
    let A := AlgebraicClosure P
    let f : A →ₐ[P] L := IsAlgClosed.lift
    have hA : (Nat.card G : A) ≠ 0 := by
      intro h
      apply hn
      exact (map_natCast f (Nat.card G)).symm.trans ((congrArg f h).trans (map_zero f))
    let : NeZero (Nat.card G : A) := ⟨hA⟩
    obtain ⟨k,a,ha,⟨E⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed A (MonoidAlgebra A G)
    let t (g : G) := ∑ i, Matrix.trace (E (single g 1) i)
    have ht (g : G) : ∃ m : ℤ, (m : A) = t g := by
      have hfix : t g ∈ (⊥ : IntermediateField P A) := by
        apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
        intro σ
        obtain ⟨B,hB⟩ := step_8 E σ.toRingEquiv.toRingHom
        exact (hB g).symm.trans (step_9 hA ha ha B E (single g 1))
      obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hfix
      have hi : IsIntegral ℤ x := by
        rw [← isIntegral_algebraMap_iff (algebraMap P A).injective,hx]
        exact step_10 E g
      obtain ⟨m,rfl⟩ := hp x hi
      exact ⟨m, by simpa using hx⟩
    choose m hm using ht
    obtain ⟨B,hB⟩ := step_8 E f.toRingHom
    refine ⟨m, ?_⟩
    intro n d hd e g
    rw [← step_9 hn ha hd B e (single g 1), hB]
    change (m g : L) = f (t g)
    rw [← hm,map_intCast]

  apply step_7
  intro K G _ _ _ _
  let L := AlgebraicClosure K
  have hn : (Nat.card G : L) ≠ 0 := by
    simpa using (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (step_1 K G).1
  obtain ⟨p,hp⟩ := CharP.exists L
  rcases CharP.char_is_prime_or_zero L p with h|rfl
  · let : Fact p.Prime := ⟨h⟩
    let : Algebra (ZMod p) L := ZMod.algebra L p
    exact step_11 hn (ZMod p) (fun x _ => ZMod.intCast_surjective x)
  · let : CharZero L := CharP.charP_to_charZero L
    apply step_11 hn ℚ
    intro x hx
    obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
    exact ⟨m, by simpa using hm⟩
