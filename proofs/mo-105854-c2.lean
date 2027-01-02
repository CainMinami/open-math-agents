import OMAStatements.S_mo_105854_c2

namespace OMA.P_mo_105854_c2
open OMA.S_mo_105854_c2

section blocks
variable {m : ℕ} {d : Fin m → ℕ}

lemma trace_mulLeft_pi (a : Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ a) = ∑ i, (d i : ℂ) * (a i).trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basis fun i => Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i)))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type, Pi.basis_repr, Pi.basis_apply, LinearMap.mulLeft_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrepr : ∀ (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) (p : Fin (d i) × Fin (d i)),
      (Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))).repr M p = M p.1 p.2 := by
    intro M p
    simp [Matrix.stdBasis]
  simp only [hrepr, Matrix.stdBasis_eq_single]
  simp [Matrix.mul_apply, Matrix.single_apply, Finset.mul_sum]

variable {G : Type} [Group G] [Fintype G]

lemma trace_mulLeft_grp (z : MonoidAlgebra ℂ G) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ z) = (Fintype.card G : ℂ) * z.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply,
    MonoidAlgebra.basis_apply]
  change ∑ g, (z * MonoidAlgebra.single g 1).coeff g = _
  simp

lemma trace_formula (φ : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (z : MonoidAlgebra ℂ G) :
    (Fintype.card G : ℂ) * z.coeff 1 = ∑ i, (d i : ℂ) * (φ z i).trace := by
  rw [← trace_mulLeft_grp, ← trace_mulLeft_pi, ← LinearMap.trace_conj' _ φ.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [LinearEquiv.conj_apply]

end blocks

section cnt
variable {n : ℕ} {G : Type} [Group G] [Fintype G]

/-- The number of solutions of `w(x) = g`, as a natural number. -/
noncomputable def cnt (w : FreeGroup (Fin n)) (g : G) : ℕ :=
  Nat.card {x : Fin n → G // FreeGroup.lift x w = g}

lemma sum_fiber (w : FreeGroup (Fin n)) (f : G → ℂ) :
    ∑ x : Fin n → G, f (FreeGroup.lift x w) = ∑ g, (cnt w g : ℂ) * f g := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ (fun x : Fin n → G => FreeGroup.lift x w) f]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma sum_cnt (w : FreeGroup (Fin n)) : ∑ g : G, cnt w g = Fintype.card G ^ n := by
  have h := sum_fiber (G := G) w (fun _ => (1 : ℂ))
  simp at h
  exact_mod_cast h.symm

lemma cnt_bound (w : FreeGroup (Fin n)) :
    ∑ g : G, cnt w g * cnt w g⁻¹ ≤ (Fintype.card G ^ n) ^ 2 := by
  calc ∑ g : G, cnt w g * cnt w g⁻¹ ≤ ∑ g : G, cnt w g * (Fintype.card G ^ n) :=
        Finset.sum_le_sum fun g _ => Nat.mul_le_mul_left _ (by
          rw [← sum_cnt (G := G) w]
          exact Finset.single_le_sum (f := fun g => cnt w g) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ g⁻¹))
    _ = _ := by rw [← Finset.sum_mul, sum_cnt, sq]

lemma wordSum_eq (w : FreeGroup (Fin n)) :
    wordSum G w = ∑ x : Fin n → G, MonoidAlgebra.single (FreeGroup.lift x w)⁻¹ (1 : ℂ) := by
  simp [wordSum, MonoidAlgebra.of_apply]

lemma wordSum_coeff (w : FreeGroup (Fin n)) (h : G) :
    (wordSum G w).coeff h = cnt w h⁻¹ := by
  classical
  rw [wordSum_eq, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [sum_fiber w (fun g => if g⁻¹ = h then (1 : ℂ) else 0)]
  rw [Finset.sum_eq_single h⁻¹]
  · simp
  · intro g _ hg
    rw [if_neg (fun hh => hg (by rw [← hh, inv_inv])), mul_zero]
  · simp

omit [Fintype G] in
lemma lift_conj (w : FreeGroup (Fin n)) (k : G) (x : Fin n → G) :
    FreeGroup.lift (fun j => k * x j * k⁻¹) w = k * FreeGroup.lift x w * k⁻¹ := by
  have h : FreeGroup.lift (fun j => k * x j * k⁻¹) =
      (MulAut.conj k).toMonoidHom.comp (FreeGroup.lift x) := by
    ext j
    simp
  rw [h]
  simp

lemma wordSum_central (w : FreeGroup (Fin n)) (k : G) :
    wordSum G w * MonoidAlgebra.single k 1 = MonoidAlgebra.single k 1 * wordSum G w := by
  rw [wordSum_eq, Finset.sum_mul, Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  let e : (Fin n → G) ≃ (Fin n → G) :=
    ⟨fun x j => k * x j * k⁻¹, fun x j => k⁻¹ * x j * k,
      fun x => by funext j; simp [mul_assoc], fun x => by funext j; simp [mul_assoc]⟩
  have h := Equiv.sum_comp e
    (fun x => MonoidAlgebra.single ((FreeGroup.lift x w)⁻¹ * k) (1 : ℂ))
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  change MonoidAlgebra.single ((FreeGroup.lift (fun j => k * x j * k⁻¹) w)⁻¹ * k) 1 = _
  rw [lift_conj]
  simp [mul_assoc]

end cnt

section chars
variable {G : Type} [Group G]

/-- The representation attached to a matrix-valued homomorphism. -/
noncomputable def matRep {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) :
    Representation ℂ G (ι → ℂ) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' a b := by rw [map_mul, Matrix.toLin'_mul]; rfl

lemma matRep_char {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) (g : G) :
    (matRep ρ).character g = (ρ g).trace := by
  change LinearMap.trace ℂ _ (Matrix.toLin' (ρ g)) = _
  exact Matrix.trace_toLin'_eq _

/-- Characters of matrix representations. -/
def IsMatChar (f : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : G →* Matrix ι ι ℂ),
    f = fun g => (ρ g).trace

lemma IsMatChar.isCharacter {f : G → ℂ} (h : IsMatChar f) : IsCharacter f := by
  obtain ⟨ι, _, _, ρ, rfl⟩ := h
  exact ⟨ι → ℂ, inferInstance, inferInstance, inferInstance, matRep ρ,
    funext fun g => (matRep_char ρ g).symm⟩

lemma IsMatChar.zero : IsMatChar (0 : G → ℂ) :=
  ⟨PEmpty, inferInstance, inferInstance, 1, by funext g; simp⟩

lemma IsMatChar.add {f g : G → ℂ} (hf : IsMatChar f) (hg : IsMatChar g) :
    IsMatChar (f + g) := by
  obtain ⟨ι, _, _, ρ, rfl⟩ := hf
  obtain ⟨κ, _, _, σ, rfl⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, inferInstance,
    ⟨⟨fun x => Matrix.fromBlocks (ρ x) 0 0 (σ x), by simp [Matrix.fromBlocks_one]⟩,
      fun a b => by simp [Matrix.fromBlocks_multiply]⟩, ?_⟩
  funext x
  simp [Matrix.trace, Fintype.sum_sum_type]

lemma IsMatChar.nsmul {f : G → ℂ} (k : ℕ) (hf : IsMatChar f) : IsMatChar (k • f) := by
  induction k with
  | zero => simpa using IsMatChar.zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hf

lemma IsMatChar.sum {ι : Type} (s : Finset ι) (f : ι → G → ℂ)
    (h : ∀ i ∈ s, IsMatChar (f i)) : IsMatChar (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => IsMatChar.add) IsMatChar.zero h

end chars

section main
variable {m : ℕ} {d : Fin m → ℕ} [hdz : ∀ i, NeZero (d i)] {G : Type} [Group G] [Fintype G]
  (φ : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)

/-- The homomorphism of `G` into the `i`-th matrix block. -/
noncomputable def blockHom (i : Fin m) : G →* Matrix (Fin (d i)) (Fin (d i)) ℂ where
  toFun g := φ (MonoidAlgebra.single g 1) i
  map_one' := by rw [← MonoidAlgebra.one_def, map_one]; rfl
  map_mul' a b := by
    rw [← Pi.mul_apply, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]

/-- The character of the `i`-th block. -/
noncomputable def chi (i : Fin m) (g : G) : ℂ := (φ (MonoidAlgebra.single g 1) i).trace

omit hdz [Fintype G] in
lemma chi_isMatChar (i : Fin m) : IsMatChar (chi φ i) :=
  ⟨Fin (d i), inferInstance, inferInstance, blockHom φ i, rfl⟩

omit hdz [Fintype G] in
lemma central_of_single (z : MonoidAlgebra ℂ G)
    (hz : ∀ g : G, z * MonoidAlgebra.single g 1 = MonoidAlgebra.single g 1 * z) :
    ∀ y, z * y = y * z := by
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of g => simpa [MonoidAlgebra.of_apply] using hz g
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

lemma dne (i : Fin m) : (d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)

omit hdz in
lemma gne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [Fintype G] in
lemma central_scalar (z : MonoidAlgebra ℂ G) (hz : ∀ y, z * y = y * z) (i : Fin m) :
    φ z i = ((φ z i).trace / d i) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  classical
  have hc : φ z i ∈ Set.center (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    rw [Semigroup.mem_center_iff]
    intro M
    have h := congrArg (fun y => φ y i) (hz (φ.symm (Pi.single i M)))
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same] at h
    exact h.symm
  rw [Matrix.center_eq_range] at hc
  obtain ⟨c, hc⟩ := hc
  have hd := dne (d := d) i
  have h2 : φ z i = c • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    rw [← hc]
    simp [Matrix.smul_one_eq_diagonal]
  have h3 : (φ z i).trace = c * d i := by
    rw [h2]
    simp [Matrix.trace_smul, Matrix.trace_one]
  rw [h3, mul_div_assoc, div_self hd, mul_one]
  exact h2

omit hdz in
lemma coeff_formula (z : MonoidAlgebra ℂ G) (g : G) :
    (Fintype.card G : ℂ) * z.coeff g =
      ∑ i, (d i : ℂ) * (φ z i * φ (MonoidAlgebra.single g⁻¹ 1) i).trace := by
  have h := trace_formula φ (z * MonoidAlgebra.single g⁻¹ 1)
  simpa using h

omit hdz in
lemma eq_sum_coeff (z : MonoidAlgebra ℂ G) :
    z = ∑ g, z.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
  classical
  apply MonoidAlgebra.coeff_injective
  ext h
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single]

lemma phi_Z (i : Fin m) :
    φ (∑ h : G, chi φ i h • MonoidAlgebra.single h⁻¹ (1 : ℂ)) i
      = ((Fintype.card G : ℂ) / d i) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  classical
  have hd := dne (d := d) i
  have hφe : φ (φ.symm (Pi.single i 1)) = Pi.single i 1 := by simp
  generalize φ.symm (Pi.single i 1) = e at hφe
  have hcoef : ∀ g : G, (Fintype.card G : ℂ) * e.coeff g = d i * chi φ i g⁻¹ := by
    intro g
    rw [coeff_formula φ e g, hφe, Finset.sum_eq_single i]
    · simp [chi]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hZ : (∑ h : G, chi φ i h • MonoidAlgebra.single h⁻¹ (1 : ℂ))
      = ((Fintype.card G : ℂ) / d i) • e := by
    conv_rhs => rw [eq_sum_coeff e]
    rw [Finset.smul_sum]
    have h := Equiv.sum_comp (Equiv.inv G)
      (fun h => chi φ i h • MonoidAlgebra.single h⁻¹ (1 : ℂ))
    rw [← h]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.inv_apply, inv_inv, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, hcoef g, mul_div_cancel_left₀ _ hd]
  rw [hZ, map_smul, Pi.smul_apply, hφe, Pi.single_eq_same]

omit hdz in
lemma conjSum_central (h k : G) :
    (∑ g : G, MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ)) * MonoidAlgebra.single k 1
      = MonoidAlgebra.single k 1 * ∑ g : G, MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  have h2 := Equiv.sum_comp (Equiv.mulLeft k)
    (fun g => MonoidAlgebra.single (g * h * g⁻¹ * k) (1 : ℂ))
  rw [← h2]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [mul_assoc]

lemma phi_conjSum (i : Fin m) (h : G) :
    φ (∑ g : G, MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ)) i
      = ((Fintype.card G : ℂ) * chi φ i h / d i) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  rw [central_scalar φ _ (central_of_single _ (conjSum_central h)) i]
  congr 2
  rw [map_sum, Finset.sum_apply, Matrix.trace_sum]
  have h1 : ∀ g : G, (φ (MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ)) i).trace = chi φ i h := by
    intro g
    have e1 : MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ) =
        MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * MonoidAlgebra.single g⁻¹ 1) := by
      simp [MonoidAlgebra.single_mul_single, mul_assoc]
    have e2 : (MonoidAlgebra.single h 1 * MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single g 1
        = MonoidAlgebra.single h (1 : ℂ) := by
      simp [MonoidAlgebra.single_mul_single, mul_assoc]
    rw [e1, map_mul, Pi.mul_apply, Matrix.trace_mul_comm, ← Pi.mul_apply, ← map_mul, e2]
    rfl
  simp [h1]

lemma phi_comm (i : Fin m) :
    φ (commutatorSum G) i
      = (((Fintype.card G : ℂ) / d i) ^ 2) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  have hC : commutatorSum G = ∑ h : G,
      (∑ g : G, MonoidAlgebra.single (g * h * g⁻¹) (1 : ℂ)) * MonoidAlgebra.single h⁻¹ 1 := by
    unfold commutatorSum
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.of_apply]
  have hZ := phi_Z φ i
  rw [map_sum, Finset.sum_apply] at hZ
  simp only [map_smul, Pi.smul_apply] at hZ
  rw [hC, map_sum, Finset.sum_apply]
  simp only [map_mul, Pi.mul_apply, phi_conjSum]
  calc _ = ((Fintype.card G : ℂ) / d i) •
        ∑ h : G, chi φ i h • φ (MonoidAlgebra.single h⁻¹ 1) i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [smul_mul_assoc, one_mul, smul_smul]
        congr 1
        ring
    _ = _ := by rw [hZ, smul_smul, sq]

variable {n : ℕ}

/-- The trace of the word sum on the `i`-th block. -/
noncomputable def S (w : FreeGroup (Fin n)) (i : Fin m) : ℂ := (φ (wordSum G w) i).trace

lemma phi_W (w : FreeGroup (Fin n)) (i : Fin m) :
    φ (wordSum G w) i = (S φ w i / d i) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
  central_scalar φ _ (central_of_single _ (wordSum_central w)) i

omit hdz in
lemma S_eq (w : FreeGroup (Fin n)) (i : Fin m) :
    S φ w i = ∑ g, (cnt w g : ℂ) * chi φ i g⁻¹ := by
  unfold S
  rw [wordSum_eq, map_sum, Finset.sum_apply, Matrix.trace_sum]
  exact sum_fiber w (fun g => chi φ i g⁻¹)

lemma phi_factor (w : FreeGroup (Fin n)) (a : ℕ) (i : Fin m) :
    φ (wordSum G w ^ 2 - (a : ℂ) ^ 2 • commutatorSum G) i
      = ((S φ w i / d i) ^ 2 - (a : ℂ) ^ 2 * ((Fintype.card G : ℂ) / d i) ^ 2) •
        (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  rw [map_sub, map_pow, map_smul, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, phi_comm,
    phi_W φ w i, smul_pow, one_pow, smul_smul, ← sub_smul]

omit hdz in
lemma list_prod_smul_one (ι : Type) [Fintype ι] [DecidableEq ι] (l : List ℂ) :
    (l.map fun c => c • (1 : Matrix ι ι ℂ)).prod = l.prod • (1 : Matrix ι ι ℂ) := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih, smul_smul, mul_comm]

lemma hasIdentity_iff (w : FreeGroup (Fin n)) :
    hasIdentity G w ↔ ∀ i, ∃ a : ℕ, a ≤ Fintype.card G ^ n ∧
      S φ w i ^ 2 = ((a : ℂ) * Fintype.card G) ^ 2 := by
  classical
  have key : ∀ i, φ ((List.range (Fintype.card G ^ n + 1)).map fun (a : ℕ) =>
      wordSum G w ^ 2 - (a : ℂ) ^ 2 • commutatorSum G).prod i =
      ((List.range (Fintype.card G ^ n + 1)).map fun (a : ℕ) =>
        ((S φ w i / d i) ^ 2 - (a : ℂ) ^ 2 * ((Fintype.card G : ℂ) / d i) ^ 2)).prod •
        (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    intro i
    let ψ : MonoidAlgebra ℂ G →+* Matrix (Fin (d i)) (Fin (d i)) ℂ :=
      (Pi.evalRingHom (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) i).comp
        (φ : MonoidAlgebra ℂ G →+* _)
    change ψ _ = _
    rw [map_list_prod, ← list_prod_smul_one, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    exact phi_factor φ w a i
  unfold hasIdentity
  constructor
  · intro h i
    have hd := dne (d := d) i
    have h2 := key i
    rw [h] at h2
    simp only [map_zero, Pi.zero_apply] at h2
    have h3 := (smul_eq_zero.mp h2.symm).resolve_right one_ne_zero
    obtain ⟨a, ha, h0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h3)
    refine ⟨a, Nat.lt_succ_iff.mp (List.mem_range.mp ha), ?_⟩
    have h4 : S φ w i ^ 2 - ((a : ℂ) * Fintype.card G) ^ 2 =
        (d i : ℂ) ^ 2 * ((S φ w i / d i) ^ 2 - (a : ℂ) ^ 2 * ((Fintype.card G : ℂ) / d i) ^ 2) := by
      field_simp
    rw [h0, mul_zero] at h4
    exact sub_eq_zero.mp h4
  · intro h
    apply φ.injective
    rw [map_zero]
    funext i
    have hd := dne (d := d) i
    rw [key i]
    obtain ⟨a, ha, h0⟩ := h i
    rw [List.prod_eq_zero, zero_smul]
    · rfl
    · refine List.mem_map.mpr ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
      rw [div_pow, h0]
      field_simp
      ring

lemma cnt_decomp (w : FreeGroup (Fin n)) (g : G) :
    (Fintype.card G : ℂ) * cnt w g = ∑ i, S φ w i * chi φ i g := by
  have h := coeff_formula φ (wordSum G w) g⁻¹
  rw [wordSum_coeff, inv_inv] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := dne (d := d) i
  rw [phi_W φ w i, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  unfold chi
  field_simp

lemma sq_sum (w : FreeGroup (Fin n)) :
    (Fintype.card G : ℂ) * ∑ g : G, (cnt w g : ℂ) * cnt w g⁻¹ = ∑ i, S φ w i ^ 2 := by
  have h := trace_formula φ (wordSum G w * wordSum G w)
  have h1 : (wordSum G w * wordSum G w).coeff 1 = ∑ g : G, (cnt w g : ℂ) * cnt w g⁻¹ := by
    have e1 : wordSum G w * wordSum G w = ∑ x : Fin n → G,
        wordSum G w * MonoidAlgebra.single (FreeGroup.lift x w)⁻¹ (1 : ℂ) := by
      rw [← Finset.mul_sum, ← wordSum_eq]
    rw [e1, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [MonoidAlgebra.coeff_mul_single_apply, inv_inv, one_mul, mul_one, wordSum_coeff]
    rw [sum_fiber w (fun g => (cnt w g⁻¹ : ℂ))]
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := dne (d := d) i
  rw [map_mul, Pi.mul_apply, phi_W φ w i]
  simp only [smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    Fintype.card_fin]
  field_simp

omit hdz in
lemma sum_char_chi {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) (i : Fin m) :
    ∃ k : ℕ, ∑ g, σ.character g * chi φ i g⁻¹ = (Fintype.card G : ℂ) * k := by
  have hne : (Nat.card G : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact gne
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hne
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (matRep (blockHom φ i)) σ
  refine ⟨Module.finrank ℂ (Representation.IntertwiningMap (matRep (blockHom φ i)) σ), ?_⟩
  rw [← h, ← mul_assoc, ← Nat.card_eq_fintype_card, mul_inv_cancel₀ hne, one_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [matRep_char]
  rfl

lemma virtual_imp (w : FreeGroup (Fin n)) (hv : IsVirtual (wordCount w : G → ℂ)) (i : Fin m) :
    ∃ a : ℕ, a ≤ Fintype.card G ^ n ∧ S φ w i ^ 2 = ((a : ℂ) * Fintype.card G) ^ 2 := by
  have hG := gne (G := G)
  have hk : ∀ j, ∃ k : ℤ, S φ w j = (Fintype.card G : ℂ) * k := by
    intro j
    obtain ⟨χ, ψ, ⟨V, _, _, _, ρ, rfl⟩, ⟨U, _, _, _, σ, rfl⟩, hN⟩ := hv
    obtain ⟨a, ha⟩ := sum_char_chi φ ρ j
    obtain ⟨b, hb⟩ := sum_char_chi φ σ j
    refine ⟨(a : ℤ) - b, ?_⟩
    have hc : ∀ g, (cnt w g : ℂ) = ρ.character g - σ.character g := fun g => congrFun hN g
    rw [S_eq]
    simp only [hc, sub_mul, Finset.sum_sub_distrib, ha, hb]
    push_cast
    ring
  choose k hk using hk
  have hsum : ((∑ g : G, cnt w g * cnt w g⁻¹ : ℕ) : ℤ) = Fintype.card G * ∑ j, k j ^ 2 := by
    have h := sq_sum φ w
    simp only [hk] at h
    have h' : (((∑ g : G, cnt w g * cnt w g⁻¹ : ℕ) : ℤ) : ℂ) =
        ((Fintype.card G * ∑ j, k j ^ 2 : ℤ) : ℂ) := by
      push_cast
      apply mul_left_cancel₀ hG
      rw [h, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact_mod_cast h'
  have hb := cnt_bound (G := G) w
  have h1 : k i ^ 2 ≤ ∑ j, k j ^ 2 :=
    Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  have h0 : (0 : ℤ) ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (k j)
  have hc1 : (1 : ℤ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h2 : k i ^ 2 ≤ ((Fintype.card G ^ n : ℕ) : ℤ) ^ 2 := by
    have hb' : ((∑ g : G, cnt w g * cnt w g⁻¹ : ℕ) : ℤ) ≤ ((Fintype.card G ^ n : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast hb
    nlinarith
  have h3 : (k i).natAbs ≤ Fintype.card G ^ n := by
    have h4 : (((k i).natAbs : ℕ) : ℤ) ^ 2 ≤ ((Fintype.card G ^ n : ℕ) : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      exact h2
    by_contra hlt0
    have hlt := Nat.lt_of_not_le hlt0
    have hlt' : ((Fintype.card G ^ n : ℕ) : ℤ) < ((k i).natAbs : ℤ) := by exact_mod_cast hlt
    have hnn : (0 : ℤ) ≤ ((Fintype.card G ^ n : ℕ) : ℤ) := Int.natCast_nonneg _
    nlinarith
  refine ⟨(k i).natAbs, h3, ?_⟩
  have h5 : (((k i).natAbs : ℕ) : ℂ) ^ 2 = (k i : ℂ) ^ 2 := by
    have hz := congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_sq (k i))
    simp only [Int.cast_pow, Int.cast_natCast] at hz
    exact hz
  rw [hk i]
  linear_combination (-(Fintype.card G : ℂ) ^ 2) * h5

lemma identity_imp (w : FreeGroup (Fin n))
    (h : ∀ i, ∃ a : ℕ, a ≤ Fintype.card G ^ n ∧
      S φ w i ^ 2 = ((a : ℂ) * Fintype.card G) ^ 2) :
    IsVirtual (wordCount w : G → ℂ) := by
  have hG := gne (G := G)
  have hk : ∀ i, ∃ k : ℤ, S φ w i = (Fintype.card G : ℂ) * k := by
    intro i
    obtain ⟨a, -, ha⟩ := h i
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ha with h1 | h1
    · exact ⟨a, by rw [h1]; push_cast; ring⟩
    · exact ⟨-a, by rw [h1]; push_cast; ring⟩
  choose k hk using hk
  refine ⟨∑ i, (k i).toNat • chi φ i, ∑ i, (-k i).toNat • chi φ i,
    (IsMatChar.sum _ _ fun i _ => (chi_isMatChar φ i).nsmul _).isCharacter,
    (IsMatChar.sum _ _ fun i _ => (chi_isMatChar φ i).nsmul _).isCharacter, ?_⟩
  funext g
  have h := cnt_decomp φ w g
  simp only [hk] at h
  have h2 : (cnt w g : ℂ) = ∑ i, (k i : ℂ) * chi φ i g := by
    apply mul_left_cancel₀ hG
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (cnt w g : ℂ) = _
  rw [h2]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : (k i : ℂ) = ((k i).toNat : ℂ) - ((-k i).toNat : ℂ) := by
    have h3 := Int.toNat_sub_toNat_neg (k i)
    exact_mod_cast h3.symm
  rw [hz, nsmul_eq_mul, nsmul_eq_mul]
  ring

end main

end OMA.P_mo_105854_c2

/-- Wedderburn: `ℂ[G]` is a product of matrix algebras; the word sum `W` and the commutator sum `C` are
central, so they act on each block by scalars, which the regular trace formula computes as
`S/d` and `(|G|/d)^2` with `S = |G|⟨N_w, χ⟩`. The product vanishes iff every `⟨N_w, χ⟩` is an integer
of absolute value at most `|G|^n`, which holds iff `N_w` is a virtual character. -/
theorem OMA.solution : type_of% @OMA.S_mo_105854_c2.main := by
  intro n w
  have key : ∀ (H : Type) [Group H] [Fintype H],
      OMA.S_mo_105854_c2.IsVirtual (OMA.S_mo_105854_c2.wordCount w : H → ℂ) ↔
        OMA.S_mo_105854_c2.hasIdentity H w := by
    intro H _ _
    have : NeZero (Nat.card H : ℂ) :=
      ⟨by rw [Nat.card_eq_fintype_card]; exact OMA.P_mo_105854_c2.gne⟩
    obtain ⟨m, d, hd, ⟨φ⟩⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ H)
    rw [OMA.P_mo_105854_c2.hasIdentity_iff φ w]
    exact ⟨fun hv i => OMA.P_mo_105854_c2.virtual_imp φ w hv i,
      OMA.P_mo_105854_c2.identity_imp φ w⟩
  exact ⟨fun h H _ _ => (key H).mp (h H), fun h H _ _ => (key H).mpr (h H)⟩
