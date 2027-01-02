import OMAStatements.S_arxiv_2101_08771_c2
import Mathlib

namespace LawrenceG

open OMA.S_arxiv_2101_08771_c2 Matrix Pointwise

variable {n d : ℕ}

abbrev R (n : ℕ) := Fin n → ℝ

theorem uni_id : IsAffineUnimodular (fun x : R n => x) :=
  ⟨1, 0, by simp, fun x => by ext; simp⟩

theorem uni_comp {U V : R n → R n} (hU : IsAffineUnimodular U) (hV : IsAffineUnimodular V) :
    IsAffineUnimodular (fun x => U (V x)) := by
  obtain ⟨A, b, hA, hU⟩ := hU
  obtain ⟨B, c, hB, hV⟩ := hV
  refine ⟨A * B, A *ᵥ c + b, by rw [det_mul]; exact hA.mul hB, fun x => ?_⟩
  show U (V x) = _
  rw [hU, hV, mulVec_add, mulVec_mulVec]
  have h1 : (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [h1, add_assoc]
  congr 1
  ext r
  simp [mulVec, dotProduct]

theorem uni_inv {U : R n → R n} (hU : IsAffineUnimodular U) :
    ∃ V, IsAffineUnimodular V ∧ (∀ x, V (U x) = x) ∧ ∀ x, U (V x) = x := by
  obtain ⟨A, b, hA, hU⟩ := hU
  have h1 : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have h2 : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  have h1' : A⁻¹.map (Int.cast : ℤ → ℝ) * A.map (Int.cast : ℤ → ℝ) = 1 := by
    have := Matrix.map_mul (L := A⁻¹) (M := A) (f := Int.castRingHom ℝ)
    rw [h1] at this
    simpa using this.symm
  have h2' : A.map (Int.cast : ℤ → ℝ) * A⁻¹.map (Int.cast : ℤ → ℝ) = 1 := by
    have := Matrix.map_mul (L := A) (M := A⁻¹) (f := Int.castRingHom ℝ)
    rw [h2] at this
    simpa using this.symm
  have hc : (fun r => (((-(A⁻¹ *ᵥ b)) r : ℤ) : ℝ)) =
      -(A⁻¹.map (Int.cast : ℤ → ℝ) *ᵥ fun r => (b r : ℝ)) := by
    ext r
    simp [mulVec, dotProduct]
  refine ⟨fun x => A⁻¹.map (Int.cast : ℤ → ℝ) *ᵥ x + fun r => (((-(A⁻¹ *ᵥ b)) r : ℤ) : ℝ),
    ⟨A⁻¹, _, ?_, fun x => rfl⟩, fun x => ?_, fun x => ?_⟩
  · have := congrArg Matrix.det h1
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  · show A⁻¹.map (Int.cast : ℤ → ℝ) *ᵥ (U x) + _ = x
    rw [hU, hc, mulVec_add, mulVec_mulVec, h1', one_mulVec]; simp
  · show U _ = x
    rw [hU, hc, mulVec_add, mulVec_mulVec, h2', one_mulVec, mulVec_neg, mulVec_mulVec, h2', one_mulVec]
    simp

theorem uni_inj {U : R n → R n} (hU : IsAffineUnimodular U) : Function.Injective U := by
  obtain ⟨V, -, h, -⟩ := uni_inv hU
  exact Function.LeftInverse.injective h

/-- the map adding an integral affine function to one coordinate -/
theorem uni_trans (φ : Fin n → ℤ) (c : ℤ) (i : Fin n) (h : IsUnit (1 + φ i)) :
    IsAffineUnimodular (fun x : R n => x + Pi.single i (∑ k, (φ k : ℝ) * x k + c)) := by
  refine ⟨1 + replicateCol Unit (Pi.single i 1 : Fin n → ℤ) * replicateRow Unit φ, Pi.single i c, ?_, fun x => ?_⟩
  · rw [det_one_add_replicateCol_mul_replicateRow]
    simpa using h
  · ext r
    by_cases hr : r = i
    · subst hr
      simp [mulVec, dotProduct, Matrix.one_apply, add_mul, Finset.sum_add_distrib, Matrix.mul_apply, add_assoc]
    · simp [mulVec, dotProduct, Matrix.one_apply, add_mul, Finset.sum_add_distrib, Matrix.mul_apply, hr]

/-- images of relatively open simplices under affine maps -/
theorem rel_image (φ : R n →ᵃ[ℝ] R n) (hφ : Function.Injective φ) (F : Finset (R n)) :
    relOpen (F.image φ) = φ '' relOpen F := by
  have key : ∀ w : R n → ℝ, ∑ v ∈ F, w v = 1 → φ (∑ v ∈ F, w v • v) = ∑ v ∈ F, w v • φ v := by
    intro w hw
    have h1 := F.map_affineCombination (fun v => v) w hw φ
    rw [F.affineCombination_eq_linear_combination _ _ hw,
      F.affineCombination_eq_linear_combination _ _ hw] at h1
    simpa using h1
  ext x
  constructor
  · rintro ⟨w, h0, h1, h2⟩
    rw [Finset.sum_image (fun a _ b _ h => hφ h)] at h1 h2
    refine ⟨∑ v ∈ F, w (φ v) • v, ⟨fun v => w (φ v), fun v hv => h0 _ (Finset.mem_image_of_mem _ hv), h1, rfl⟩, ?_⟩
    rw [key (fun v => w (φ v)) h1, h2]
  · rintro ⟨_, ⟨w, h0, h1, rfl⟩, rfl⟩
    have hi : ∀ v, w (Function.invFun φ (φ v)) = w v := fun v => by
      rw [Function.leftInverse_invFun hφ v]
    refine ⟨fun y => w (Function.invFun φ y), ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      simpa [hi] using h0 u hu
    · rw [Finset.sum_image (fun a _ b _ h => hφ h)]; simpa [hi] using h1
    · rw [Finset.sum_image (fun a _ b _ h => hφ h), key w h1]; simp [hi]

theorem ind_image (φ : R n →ᵃ[ℝ] R n) (hφ : Function.Injective φ) (F : Finset (R n))
    (h : AffineIndependent ℝ ((↑) : F → R n)) :
    AffineIndependent ℝ (fun v : {v // v ∈ F.image φ} => (v : R n)) := by
  have h1 := (h.map' φ hφ).range
  refine h1.mono ?_
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact ⟨⟨u, hu⟩, rfl⟩

theorem uni_affine {U : R n → R n} (hU : IsAffineUnimodular U) : ∃ φ : R n →ᵃ[ℝ] R n, ∀ x, φ x = U x := by
  obtain ⟨A, b, hA, hU⟩ := hU
  refine ⟨(Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))).toAffineMap + AffineMap.const ℝ _ (fun r => (b r : ℝ)), fun x => ?_⟩
  rw [hU]; simp

theorem ind_uni {U : R n → R n} (hU : IsAffineUnimodular U) (F : Finset (R n))
    (h : AffineIndependent ℝ ((↑) : F → R n)) :
    AffineIndependent ℝ (fun v : {v // v ∈ F.image U} => (v : R n)) := by
  obtain ⟨φ, hφ⟩ := uni_affine hU
  have e : U = φ := (funext hφ).symm
  subst e
  exact ind_image φ (uni_inj hU) F h

theorem face_image {U : R n → R n} (hU : IsAffineUnimodular U) (F : Finset (R n)) (hF : IsUnimodularFace F) :
    IsUnimodularFace (F.image U) := by
  obtain ⟨A, b, hA, hU⟩ := hU
  obtain ⟨s, hs, h⟩ := hF
  refine ⟨fun i => A *ᵥ s i + b, ?_, ?_⟩
  · have : (Matrix.of fun r j : Fin n => (A *ᵥ s j.succ + b) r - (A *ᵥ s 0 + b) r) =
        A * Matrix.of fun r j : Fin n => s j.succ r - s 0 r := by
      ext r j
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [this, det_mul]
    exact hA.mul hs
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, rfl⟩ := h u hu
    refine ⟨i, ?_⟩
    rw [hU]
    ext r
    simp [mulVec, dotProduct]

/-- `P` is a disjoint union of unimodular images of the simplices `G k`. -/
def Has {κ : Type} (G : κ → Finset (R n)) (P : Set (R n)) : Prop :=
  ∃ W : κ → R n → R n, (∀ k, IsAffineUnimodular (W k)) ∧ (⋃ k, W k '' relOpen (G k) = P) ∧
    Pairwise (fun i j => Disjoint (W i '' relOpen (G i)) (W j '' relOpen (G j)))

theorem has_image {κ : Type} {G : κ → Finset (R n)} {P : Set (R n)} (h : Has G P) {U : R n → R n}
    (hU : IsAffineUnimodular U) : Has G (U '' P) := by
  obtain ⟨W, h1, h2, h3⟩ := h
  have e : ∀ k, (fun x => U (W k x)) '' relOpen (G k) = U '' (W k '' relOpen (G k)) := fun k => by
    rw [Set.image_image]
  refine ⟨fun k x => U (W k x), fun k => uni_comp hU (h1 k), ?_, ?_⟩
  · simp only [e]; rw [← Set.image_iUnion, h2]
  · intro i j hij
    simp only [e]
    exact (Set.disjoint_image_iff (uni_inj hU)).2 (h3 hij)

theorem equidec_of_has {κ : Type} [Fintype κ] {G : κ → Finset (R n)} {P Q : Set (R n)}
    (hG : ∀ k, (G k).Nonempty ∧ AffineIndependent ℝ ((↑) : G k → R n) ∧ IsUnimodularFace (G k))
    (hP : Has G P) (hQ : Has G Q) : EquidecomposableInto IsUnimodularFace P Q := by
  classical
  obtain ⟨W, h1, h2, h3⟩ := hP
  obtain ⟨W', h1', h2', h3'⟩ := hQ
  choose V hV hV1 hV2 using fun k => uni_inv (h1 k)
  let e := (Fintype.equivFin κ).symm
  have rel : ∀ k, relOpen ((G k).image (W k)) = W k '' relOpen (G k) := fun k => by
    obtain ⟨φ, hφ⟩ := uni_affine (h1 k)
    have : (φ : R n → R n) = W k := funext hφ
    rw [← this]
    exact rel_image φ (this ▸ uni_inj (h1 k)) _
  have rel' : ∀ k, (fun x => W' k (V k x)) '' relOpen ((G k).image (W k)) = W' k '' relOpen (G k) := fun k => by
    rw [rel, Set.image_image]; simp only [hV1]
  refine ⟨Fintype.card κ, fun i => (G (e i)).image (W (e i)), fun i x => W' (e i) (V (e i) x), fun i => ⟨?_, ?_, ?_⟩,
    fun i => uni_comp (h1' _) (hV _), ?_, ?_, ?_, ?_⟩
  · exact (hG _).1.image _
  · exact ind_uni (h1 (e i)) _ (hG (e i)).2.1
  · exact face_image (h1 _) _ (hG _).2.2
  · simp only [rel]; rw [← h2]
    exact e.surjective.iUnion_comp (fun k => W k '' relOpen (G k))
  · intro i j hij
    simp only [rel]
    exact h3 (fun h => hij (e.injective h))
  · simp only [rel']; rw [← h2']
    exact e.surjective.iUnion_comp (fun k => W' k '' relOpen (G k))
  · intro i j hij
    simp only [rel']
    exact h3' (fun h => hij (e.injective h))

theorem smul_uni {U : R n → R n} (hU : IsAffineUnimodular U) (k : ℕ) :
    ∃ V, IsAffineUnimodular V ∧ ∀ x, V ((k : ℝ) • x) = (k : ℝ) • U x := by
  obtain ⟨A, b, hA, hU⟩ := hU
  refine ⟨fun x => A.map (Int.cast : ℤ → ℝ) *ᵥ x + fun r => (((k : ℤ) * b r : ℤ) : ℝ),
    ⟨A, fun r => (k : ℤ) * b r, hA, fun x => rfl⟩, fun x => ?_⟩
  show A.map (Int.cast : ℤ → ℝ) *ᵥ ((k : ℝ) • x) + _ = _
  rw [hU, mulVec_smul, smul_add]
  congr 1
  ext r; simp

theorem dilate {good : Finset (R n) → Prop} {P Q : Set (R n)} (h : EquidecomposableInto good P Q) (k : ℕ) (hk : 1 ≤ k) :
    Equidecomposable ((k : ℝ) • P) ((k : ℝ) • Q) := by
  classical
  obtain ⟨r, F, U, h1, h2, h3, h4, h5, h6⟩ := h
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  choose V hV hV' using fun i => smul_uni (h2 i) k
  let φ : R n →ᵃ[ℝ] R n := ((k : ℝ) • LinearMap.id : R n →ₗ[ℝ] R n).toAffineMap
  have hφ : ∀ x, φ x = (k : ℝ) • x := fun x => by simp [φ]
  have hinj : Function.Injective φ := fun x y h => by
    rw [hφ, hφ] at h; exact smul_right_injective _ hk0 h
  have rel : ∀ i, relOpen ((F i).image φ) = (k : ℝ) • relOpen (F i) := fun i => by
    rw [rel_image φ hinj]; simp only [hφ]; rfl
  have rel' : ∀ i, V i '' relOpen ((F i).image φ) = (k : ℝ) • (U i '' relOpen (F i)) := fun i => by
    rw [rel_image φ hinj, Set.image_image]; simp only [hφ, hV']
    rw [← Set.image_smul, Set.image_image]
  refine ⟨r, fun i => (F i).image φ, V, fun i => ⟨(h1 i).1.image _, ind_image φ hinj _ (h1 i).2.1, trivial⟩, hV,
    ?_, ?_, ?_, ?_⟩
  · simp only [rel]; rw [← Set.smul_set_iUnion, h3]
  · intro i j hij; simp only [rel]
    exact (Set.disjoint_image_iff (smul_right_injective _ hk0)).2 (h4 hij)
  · simp only [rel']; rw [← Set.smul_set_iUnion, h5]
  · intro i j hij; simp only [rel']
    exact (Set.disjoint_image_iff (smul_right_injective _ hk0)).2 (h6 hij)

/-- lattice points -/
def Lat (P : Set (R n)) : Set (Fin n → ℤ) := {z | (fun r => (z r : ℝ)) ∈ P}

theorem uni_lat {U : R n → R n} (hU : IsAffineUnimodular U) (z : Fin n → ℤ) :
    ∃ z' : Fin n → ℤ, U (fun r => (z r : ℝ)) = fun r => (z' r : ℝ) := by
  obtain ⟨A, b, hA, hU⟩ := hU
  refine ⟨A *ᵥ z + b, ?_⟩
  rw [hU]; ext r; simp [mulVec, dotProduct]

/-- equidecomposable sets have equally many lattice points -/
theorem count_eq {good : Finset (R n) → Prop} {P Q : Set (R n)} (h : EquidecomposableInto good P Q) :
    (Lat P).ncard = (Lat Q).ncard := by
  classical
  obtain ⟨r, F, U, h1, h2, h3, h4, h5, h6⟩ := h
  choose f hf using fun i => uni_lat (h2 i)
  have cinj : ∀ z z' : Fin n → ℤ, (fun r => (z r : ℝ)) = (fun r => (z' r : ℝ)) → z = z' := fun z z' h => by
    ext r; exact_mod_cast congrFun h r
  have ex : ∀ z ∈ Lat P, ∃ i, (fun r => (z r : ℝ)) ∈ relOpen (F i) := fun z hz => by
    have : (fun r => (z r : ℝ)) ∈ ⋃ i, relOpen (F i) := h3 ▸ hz
    simpa using this
  choose c hc using ex
  refine Set.ncard_congr (fun z hz => f (c z hz) z) ?_ ?_ ?_
  · intro z hz
    show (fun r => (f (c z hz) z r : ℝ)) ∈ Q
    rw [← hf, ← h5]
    exact Set.mem_iUnion.2 ⟨c z hz, _, hc z hz, rfl⟩
  · intro z z' hz hz' he
    have he' : U (c z hz) (fun r => (z r : ℝ)) = U (c z' hz') (fun r => (z' r : ℝ)) := by
      rw [hf, hf]; rw [he]
    have hcc : c z hz = c z' hz' := by
      by_contra hne
      exact Set.disjoint_left.1 (h6 hne) ⟨_, hc z hz, rfl⟩ (he' ▸ ⟨_, hc z' hz', rfl⟩)
    rw [hcc] at he'
    exact cinj _ _ (uni_inj (h2 _) he')
  · intro z' hz'
    have : (fun r => (z' r : ℝ)) ∈ ⋃ i, U i '' relOpen (F i) := h5 ▸ hz'
    obtain ⟨i, x, hx, hxz⟩ := Set.mem_iUnion.1 this
    obtain ⟨V, hV, hV1, hV2⟩ := uni_inv (h2 i)
    obtain ⟨z, hz⟩ := uni_lat hV z'
    have hxz' : x = fun r => (z r : ℝ) := by rw [← hz, ← hxz, hV1]
    subst hxz'
    have hzP : z ∈ Lat P := by
      show _ ∈ P
      rw [← h3]; exact Set.mem_iUnion.2 ⟨i, hx⟩
    refine ⟨z, hzP, ?_⟩
    have : c z hzP = i := by
      by_contra hne
      exact Set.disjoint_left.1 (h4 hne) (hc z hzP) hx
    simp only [this]
    exact cinj _ _ (by rw [← hf, hxz])

theorem ehrhart_of_equidec {good : Finset (R n) → Prop} {P Q : Set (R n)} (h : EquidecomposableInto good P Q) :
    EhrhartEquivalent P Q := fun t ht => count_eq (dilate h t ht)

/-- barycentric coordinates of the base -/
def β (j : Fin (d + 1)) (x : R (d + 1)) : ℝ := if j = 0 then 1 - ∑ k ∈ Finset.univ.erase 0, x k else x j

theorem β_sum (x : R (d + 1)) : ∑ j, β j x = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have : ∑ j ∈ Finset.univ.erase 0, β j x = ∑ k ∈ Finset.univ.erase (0 : Fin (d+1)), x k :=
    Finset.sum_congr rfl fun j hj => by simp [β, Finset.ne_of_mem_erase hj]
  rw [this]; simp [β]

theorem β_vertex (j i : Fin (d + 1)) : β j (baseVertex i) = if j = i then 1 else 0 := by
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0 <;> simp [β, baseVertex, hj]
  · by_cases hj : j = 0
    · subst hj
      simp [β, baseVertex, hi, Ne.symm hi, Finset.sum_pi_single]
    · simp [β, baseVertex, hi, hj, Pi.single_apply]

theorem β_shear (j : Fin (d + 1)) (x : R (d + 1)) (y : ℝ) : β j (x + Pi.single 0 y) = β j x := by
  unfold β
  split_ifs with h
  · congr 1
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  · simp [h]

theorem β_affine (j : Fin (d + 1)) : ∃ φ : Fin (d + 1) → ℤ, ∃ c : ℤ, φ 0 = 0 ∧
    ∀ x : R (d + 1), β j x = ∑ k, (φ k : ℝ) * x k + c := by
  by_cases hj : j = 0
  · refine ⟨fun k => if k = 0 then 0 else -1, 1, by simp, fun x => ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have : ∑ k ∈ Finset.univ.erase (0 : Fin (d+1)), (((if k = 0 then 0 else -1 : ℤ)) : ℝ) * x k =
        ∑ k ∈ Finset.univ.erase (0 : Fin (d+1)), - x k :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [this]; simp [β, hj]; ring
  · exact ⟨Pi.single j 1, 0, by simp [Ne.symm hj], fun x => by simp [β, hj, Pi.single_apply]⟩

theorem base_zero (i : Fin (d + 1)) : (baseVertex i : R (d + 1)) 0 = 0 := by
  by_cases hi : i = 0
  · simp [baseVertex, hi]
  · simp [baseVertex, hi, Ne.symm hi]

theorem recon (x : R (d + 1)) : ∑ i, β i x • baseVertex i + Pi.single 0 (x 0) = x := by
  ext r
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hr : r = 0
  · subst hr
    simp [base_zero]
  · rw [Finset.sum_eq_single r]
    · simp [β, baseVertex, hr]
    · intro i _ hi
      by_cases h0 : i = 0 <;> simp [baseVertex, h0, Ne.symm hi]
    · simp

/-- inequalities of the standard prism -/
theorem mem_prism (h : Fin (d + 1) → ℕ) (x : R (d + 1)) :
    x ∈ stdPrism h ↔ (∀ j, 0 ≤ β j x) ∧ 0 ≤ x 0 ∧ x 0 ≤ ∑ j, (h j : ℝ) * β j x := by
  constructor
  · intro hx
    have hconv : Convex ℝ {x : R (d + 1) | (∀ j, 0 ≤ β j x) ∧ 0 ≤ x 0 ∧ x 0 ≤ ∑ j, (h j : ℝ) * β j x} := by
      have hβ : ∀ (j : Fin (d + 1)) (x y : R (d + 1)) (a b : ℝ), a + b = 1 →
          β j (a • x + b • y) = a * β j x + b * β j y := by
        intro j x y a b hab
        obtain ⟨φ, c, -, hφ⟩ := β_affine j
        rw [hφ, hφ, hφ, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        have : (c : ℝ) = a * c + b * c := by rw [← add_mul, hab, one_mul]
        rw [add_add_add_comm, ← this, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by simp; ring
      rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
      refine ⟨fun j => ?_, ?_, ?_⟩
      · rw [hβ j x y a b hab]
        exact add_nonneg (mul_nonneg ha (hx1 j)) (mul_nonneg hb (hy1 j))
      · simpa using add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)
      · have e : ∑ j, (h j : ℝ) * β j (a • x + b • y) =
            a * ∑ j, (h j : ℝ) * β j x + b * ∑ j, (h j : ℝ) * β j y := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [hβ j x y a b hab]; ring
        rw [e]
        simpa using add_le_add (mul_le_mul_of_nonneg_left hx3 ha) (mul_le_mul_of_nonneg_left hy3 hb)
    have bz := base_zero (d := d)
    refine convexHull_min ?_ hconv hx
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨fun j => ?_, by rw [bz], ?_⟩
      · rw [β_vertex]; split_ifs <;> norm_num
      · rw [bz]; simp [β_vertex]
    · refine ⟨fun j => ?_, by simp [bz], ?_⟩
      · rw [β_shear, β_vertex]; split_ifs <;> norm_num
      · simp [bz, β_shear, β_vertex]
  · rintro ⟨h1, h2, h3⟩
    set S := ∑ j, (h j : ℝ) * β j x with hS
    obtain ⟨θ, h0, h1', hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * S = x 0 := by
      rcases eq_or_lt_of_le (h2.trans h3) with h | h
      · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
      · exact ⟨x 0 / S, by positivity, (div_le_one h).2 h3, by field_simp⟩
    have hc := convex_convexHull ℝ (Set.range baseVertex ∪ Set.range fun i : Fin (d+1) => baseVertex i + Pi.single 0 (h i : ℝ))
    have hp : ∀ i, baseVertex i + Pi.single 0 (θ * h i) ∈ stdPrism h := by
      intro i
      have a : baseVertex i ∈ convexHull ℝ (Set.range baseVertex ∪ Set.range fun i : Fin (d+1) => baseVertex i + Pi.single 0 (h i : ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_union_left _ ⟨i, rfl⟩)
      have b : baseVertex i + Pi.single 0 (h i : ℝ) ∈ convexHull ℝ (Set.range baseVertex ∪ Set.range fun i : Fin (d+1) => baseVertex i + Pi.single 0 (h i : ℝ)) :=
        subset_convexHull ℝ _ (Set.mem_union_right _ ⟨i, rfl⟩)
      have := hc a b (sub_nonneg.2 h1') h0 (by ring)
      have e : baseVertex i + Pi.single 0 (θ * h i) =
          (1 - θ) • baseVertex i + θ • (baseVertex i + Pi.single 0 (h i : ℝ)) := by
        ext r
        by_cases hr : r = 0
        · subst hr; simp; ring
        · simp [hr]; ring
      rw [e]; exact this
    have := hc.sum_mem (t := Finset.univ) (w := fun i => β i x) (fun i _ => h1 i) (β_sum x) (fun i _ => hp i)
    have e : ∑ i, β i x • (baseVertex i + Pi.single 0 (θ * h i)) = x := by
      conv_rhs => rw [← recon x]
      simp only [smul_add, Finset.sum_add_distrib]
      congr 1
      ext r
      by_cases hr : r = 0
      · subst hr
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        rw [← hθ, hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp [hr]
    rw [← e]; exact this

/-- vertices of the standard unimodular simplex -/
def E : Fin (n + 1) → R n := Fin.cons 0 (fun k => Pi.single k 1)

def bb (x : R n) : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ k, x k) x

theorem E_inj : Function.Injective (E (n := n)) := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => have := congrFun h j; simp [E] at this
  | succ i =>
    induction j using Fin.cases with
    | zero => have := congrFun h i; simp [E] at this
    | succ j =>
      have := congrFun h i
      by_contra hne
      simp [E, Pi.single_apply, show i ≠ j from fun h => hne (by rw [h])] at this

theorem bb_sum (x : R n) : ∑ i, bb x i = 1 := by
  rw [Fin.sum_univ_succ]; simp [bb]

theorem bb_recon (x : R n) : ∑ i, bb x i • E i = x := by
  rw [Fin.sum_univ_succ]
  ext r
  simp [bb, E, Finset.sum_apply, Pi.single_apply]

theorem bb_of (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 1) : bb (∑ i, w i • E i) = w := by
  have h : ∀ k, (∑ i, w i • E i) k = w k.succ := fun k => by
    rw [Fin.sum_univ_succ]
    simp [E, Finset.sum_apply, Pi.single_apply]
  ext i
  induction i using Fin.cases with
  | zero => simp only [bb, Fin.cons_zero, h]; rw [← hw, Fin.sum_univ_succ]; ring
  | succ k => simp only [bb, Fin.cons_succ, h]

theorem mem_face (T : Finset (Fin (n + 1))) (x : R n) :
    x ∈ relOpen (T.image E) ↔ ∀ i, (i ∈ T → 0 < bb x i) ∧ (i ∉ T → bb x i = 0) := by
  constructor
  · rintro ⟨w, h0, h1, rfl⟩
    rw [Finset.sum_image (fun a _ b _ h => E_inj h)] at h1 ⊢
    have e1 : ∑ i, (if i ∈ T then w (E i) else 0) = 1 := by
      rw [← h1]; simp [Finset.sum_ite_mem]
    have e2 : ∑ i ∈ T, w (E i) • E i = ∑ i, (if i ∈ T then w (E i) else 0) • E i := by
      simp [ite_smul, Finset.sum_ite_mem]
    rw [e2, bb_of _ e1]
    intro i
    refine ⟨fun hi => ?_, fun hi => by simp [hi]⟩
    simpa [hi] using h0 _ (Finset.mem_image_of_mem _ hi)
  · intro h
    have hi : ∀ v, bb x (Function.invFun E (E v)) = bb x v := fun v => by
      rw [Function.leftInverse_invFun E_inj v]
    refine ⟨fun v => bb x (Function.invFun E v), ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      show 0 < bb x (Function.invFun E (E u))
      rw [hi]; exact (h u).1 hu
    · rw [Finset.sum_image (fun a _ b _ h => E_inj h)]
      simp only [hi]
      rw [← bb_sum x]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => (h i).2 hi
    · rw [Finset.sum_image (fun a _ b _ h => E_inj h)]
      simp only [hi]
      conv_rhs => rw [← bb_recon x]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [(h i).2 hi, zero_smul]

theorem E_ind (T : Finset (Fin (n + 1))) :
    AffineIndependent ℝ (fun v : {v // v ∈ T.image (E (n := n))} => (v : R n)) := by
  have h : AffineIndependent ℝ (E (n := n)) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
    have h2 : ∀ k : Fin n, w k.succ = 0 := fun k => by
      have := congrFun h k
      rw [Fin.sum_univ_succ] at this
      simpa [E, Finset.sum_apply, Pi.single_apply] using this
    induction i using Fin.cases with
    | zero => rw [Fin.sum_univ_succ] at hw; simpa [h2] using hw
    | succ k => exact h2 k
  refine h.range.mono ?_
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨u, rfl⟩

theorem E_face (T : Finset (Fin (n + 1))) : IsUnimodularFace (T.image (E (n := n))) := by
  refine ⟨Fin.cons 0 (fun k => Pi.single k 1), ?_, ?_⟩
  · have : (Matrix.of fun r j : Fin n => (Fin.cons 0 (fun k => Pi.single k 1) : Fin (n + 1) → Fin n → ℤ) j.succ r -
        (Fin.cons 0 (fun k => Pi.single k 1) : Fin (n + 1) → Fin n → ℤ) 0 r) = 1 := by
      ext r j
      simp [Matrix.one_apply, Pi.single_apply]
    rw [this]; simp
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨u, ?_⟩
    ext r
    induction u using Fin.cases with
    | zero => simp [E]
    | succ k => simp [E, Pi.single_apply]

theorem face_unique {T T' : Finset (Fin (n + 1))} {x : R n} (h : x ∈ relOpen (T.image E))
    (h' : x ∈ relOpen (T'.image E)) : T = T' := by
  rw [mem_face] at h h'
  ext i
  constructor
  · intro hi; by_contra hc
    exact ((h i).1 hi).ne' ((h' i).2 hc)
  · intro hi; by_contra hc
    exact ((h' i).1 hi).ne' ((h i).2 hc)

/-- the conditions defining the standard simplex -/
def Good (x : R (d + 1)) : Prop := (∀ j, 0 ≤ β j x) ∧ 0 ≤ x 0 ∧ x 0 ≤ β 0 x

theorem good_iff (x : R (d + 1)) : Good x ↔ ∀ i, 0 ≤ bb x i := by
  have e0 : bb x 0 = β 0 x - x 0 := by
    have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0)
    simp only [bb, β, Fin.cons_zero, if_true]; linarith
  have e1 : ∀ k : Fin (d+1), bb x k.succ = x k := fun k => rfl
  rw [Fin.forall_fin_succ, e0]
  simp only [e1]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, fun k => ?_⟩
    by_cases hk : k = 0
    · rw [hk]; exact h2
    · simpa [β, hk] using h1 k
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, h2 0, by linarith⟩
    by_cases hk : j = 0
    · rw [hk]; linarith [h2 0]
    · simpa [β, hk] using h2 j

theorem face_good {T : Finset (Fin (d + 1 + 1))} {x : R (d + 1)} (h : x ∈ relOpen (T.image E)) :
    Good x ∧ (1 ∈ T ↔ 0 < x 0) := by
  rw [mem_face] at h
  refine ⟨(good_iff x).2 fun i => ?_, ?_⟩
  · by_cases hi : i ∈ T
    · exact ((h i).1 hi).le
    · exact ((h i).2 hi).ge
  · have e1 : bb x 1 = x 0 := rfl
    rw [← e1]
    constructor
    · exact (h 1).1
    · intro h0; by_contra hc; exact h0.ne' ((h 1).2 hc)

theorem good_face {x : R (d + 1)} (h : Good x) : ∃ T : Finset (Fin (d + 1 + 1)), T.Nonempty ∧ x ∈ relOpen (T.image E) := by
  classical
  rw [good_iff] at h
  refine ⟨Finset.univ.filter fun i => 0 < bb x i, ?_, ?_⟩
  · by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have h0 : ∀ i, bb x i = 0 := fun i => by
      by_contra hi
      have : i ∈ Finset.univ.filter fun i => 0 < bb x i :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne (h i) (Ne.symm hi)⟩
      rw [hc] at this; simp at this
    have := bb_sum x
    simp [h0] at this
  · rw [mem_face]
    intro i
    refine ⟨fun hi => (Finset.mem_filter.1 hi).2, fun hi => ?_⟩
    by_contra h0
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne (h i) (Ne.symm h0)⟩)

/-- exchange of the barycentric coordinates 0 and i -/
def sw (i : Fin (d + 1)) (x : R (d + 1)) : R (d + 1) := x + Pi.single i (β 0 x - β i x)

theorem sw_zero (i : Fin (d + 1)) (x : R (d + 1)) : sw i x 0 = x 0 := by
  by_cases h : i = 0
  · subst h; simp [sw]
  · simp [sw, Ne.symm h]

theorem sw_β (i j : Fin (d + 1)) (x : R (d + 1)) : β j (sw i x) = β (Equiv.swap 0 i j) x := by
  by_cases h : i = 0
  · subst h; simp [sw]
  by_cases hj : j = 0
  · subst hj
    have h1 : ∑ k ∈ Finset.univ.erase 0, (Pi.single i (β 0 x - β i x) : R (d+1)) k = β 0 x - β i x := by
      rw [Finset.sum_eq_single_of_mem i (by simp [h]) (fun j _ hj => by simp [hj])]; simp
    rw [Equiv.swap_apply_left]
    have h2 : β 0 (sw i x) = β 0 x - (β 0 x - β i x) := by
      conv_lhs => rw [β, if_pos rfl]
      simp only [sw, Pi.add_apply, Finset.sum_add_distrib]
      rw [h1]
      conv_rhs => rw [β, if_pos rfl]
      simp only [β, if_true]; ring
    rw [h2]; ring
  · by_cases hi : j = i
    · subst hi
      rw [Equiv.swap_apply_right]
      conv_lhs => rw [β, if_neg hj]
      simp only [sw, Pi.add_apply, Pi.single_eq_same]
      have : β j x = x j := by simp [β, hj]
      rw [this]; ring
    · rw [Equiv.swap_apply_of_ne_of_ne hj hi]
      simp [β, hj, sw, hi]

theorem sw_uni (i : Fin (d + 1)) : IsAffineUnimodular (sw i) := by
  by_cases h : i = 0
  · subst h
    have : sw (0 : Fin (d+1)) = fun x => x := by ext x; simp [sw]
    rw [this]; exact uni_id
  · have := uni_trans (fun k => (if k = 0 then 0 else -1) - (if k = i then 1 else 0)) 1 i (by simp [h])
    convert this using 1
    ext x : 1
    simp only [sw]
    congr 2
    have e : ∑ k, (((if k = 0 then 0 else -1 : ℤ)) : ℝ) * x k = - ∑ k ∈ Finset.univ.erase (0 : Fin (d+1)), x k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← Finset.sum_neg_distrib]
      simp only [if_true, Int.cast_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have e' : ∑ k, (((if k = i then 1 else 0 : ℤ)) : ℝ) * x k = x i := by simp
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [e, e']
    simp [β, h]; ring

/-- partial sums of barycentric coordinates along a sequence of edges -/
def cc (l : ℕ → Fin (d + 1)) (m : ℕ) (x : R (d + 1)) : ℝ := ∑ i ∈ Finset.range m, β (l i) x

theorem cc_affine (l : ℕ → Fin (d + 1)) (m : ℕ) : ∃ φ : Fin (d + 1) → ℤ, ∃ c : ℤ, φ 0 = 0 ∧
    ∀ x : R (d + 1), cc l m x = ∑ k, (φ k : ℝ) * x k + c := by
  induction m with
  | zero => exact ⟨0, 0, rfl, fun x => by simp [cc]⟩
  | succ m ih =>
    obtain ⟨φ, c, h0, h⟩ := ih
    obtain ⟨φ', c', h0', h'⟩ := β_affine (l m)
    refine ⟨φ + φ', c + c', by simp [h0, h0'], fun x => ?_⟩
    rw [cc, Finset.sum_range_succ, h', ← cc, h]
    simp [add_mul, Finset.sum_add_distrib]; ring

/-- brings layer m of a prism to the standard position -/
def Z (l : ℕ → Fin (d + 1)) (m : ℕ) (x : R (d + 1)) : R (d + 1) := sw (l m) (x + Pi.single 0 (-cc l m x))

theorem Z_uni (l : ℕ → Fin (d + 1)) (m : ℕ) : IsAffineUnimodular (Z l m) := by
  suffices hs : IsAffineUnimodular (fun x : R (d + 1) => x + Pi.single 0 (-cc l m x)) by
    have q := uni_comp (sw_uni (l m)) hs
    exact q
  obtain ⟨φ, c, h0, h⟩ := cc_affine l m
  have := uni_trans (-φ) (-c) (0 : Fin (d+1)) (by simp [h0])
  convert this using 1
  ext x : 1
  rw [h]; congr 2
  simp; ring

theorem Z_good (l : ℕ → Fin (d + 1)) (m : ℕ) (x : R (d + 1)) :
    (Good (Z l m x) ∧ 0 < Z l m x 0) ↔ (∀ j, 0 ≤ β j x) ∧ cc l m x < x 0 ∧ x 0 ≤ cc l (m + 1) x := by
  have e0 : Z l m x 0 = x 0 - cc l m x := by rw [Z, sw_zero]; simp; ring
  have e1 : ∀ j, β j (Z l m x) = β (Equiv.swap 0 (l m) j) x := fun j => by rw [Z, sw_β, β_shear]
  have e2 : cc l (m + 1) x = cc l m x + β (l m) x := by rw [cc, Finset.sum_range_succ, ← cc]
  unfold Good
  simp only [e0, e1, e2, Equiv.swap_apply_left]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun j => ?_, by linarith, by linarith⟩
    simpa using h1 (Equiv.swap 0 (l m) j)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun j => h1 _, by linarith, by linarith⟩, by linarith⟩

abbrev K (d H : ℕ) : Type := {T : Finset (Fin (d + 1 + 1)) // T.Nonempty ∧ 1 ∉ T} ⊕
  ({T : Finset (Fin (d + 1 + 1)) // 1 ∈ T} × Fin H)

noncomputable def GG (d H : ℕ) : K d H → Finset (R (d + 1))
  | .inl T => T.1.image E
  | .inr T => T.1.1.image E

theorem GG_ok (d H : ℕ) (k : K d H) : (GG d H k).Nonempty ∧
    AffineIndependent ℝ ((↑) : GG d H k → R (d + 1)) ∧ IsUnimodularFace (GG d H k) := by
  rcases k with T | T
  · exact ⟨T.2.1.image _, E_ind _, E_face _⟩
  · exact ⟨Finset.Nonempty.image ⟨1, T.1.2⟩ _, E_ind _, E_face _⟩

theorem has_std (h : Fin (d + 1) → ℕ) (H : ℕ) (hH : ∑ i, h i = H) : Has (GG d H) (stdPrism h) := by
  classical
  have e : Nonempty (Fin H ≃ Σ i, Fin (h i)) := ⟨Fintype.equivOfCardEq (by simp [hH])⟩
  obtain ⟨e⟩ := e
  let l : ℕ → Fin (d + 1) := fun m => if hm : m < H then (e ⟨m, hm⟩).1 else 0
  have hsum : ∀ x, ∑ j, (h j : ℝ) * β j x = cc l H x := fun x => by
    rw [cc, Finset.sum_range]
    have : ∀ i : Fin H, β (l i) x = β (e i).1 x := fun i => by simp [l]
    simp only [this]
    rw [e.sum_comp (fun s => β s.1 x), Fintype.sum_sigma]
    simp
  have c0 : ∀ x, cc l 0 x = 0 := fun x => by simp [cc]
  have cm : ∀ x, (∀ j, 0 ≤ β j x) → Monotone fun m => cc l m x := fun x hx => by
    refine monotone_nat_of_le_succ fun m => ?_
    simp only [cc, Finset.sum_range_succ]; linarith [hx (l m)]
  choose V hV hV1 hV2 using fun m => uni_inv (Z_uni l m)
  have im : ∀ m (S : Set (R (d+1))) x, x ∈ V m '' S ↔ Z l m x ∈ S := fun m S x => by
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [hV2]; exact hy
    · intro hx; exact ⟨_, hx, hV1 _ _⟩
  let W : K d H → R (d + 1) → R (d + 1) := Sum.elim (fun _ x => x) (fun p => V p.2)
  have mem1 : ∀ T x, x ∈ W (.inl T) '' relOpen (GG d H (.inl T)) ↔ x ∈ relOpen (T.1.image E) := fun T x => by
    simp [W, GG]
  have mem2 : ∀ T x, x ∈ W (.inr T) '' relOpen (GG d H (.inr T)) ↔ Z l T.2 x ∈ relOpen (T.1.1.image E) := fun T x =>
    im _ _ _
  have f1 : ∀ T x, x ∈ W (.inl T) '' relOpen (GG d H (.inl T)) → (∀ j, 0 ≤ β j x) ∧ x 0 = 0 := fun T x hx => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := face_good ((mem1 T x).1 hx)
    exact ⟨h1, le_antisymm (not_lt.1 fun h => T.2.2 (h4.2 h)) h2⟩
  have f2 : ∀ T x, x ∈ W (.inr T) '' relOpen (GG d H (.inr T)) →
      (∀ j, 0 ≤ β j x) ∧ cc l T.2 x < x 0 ∧ x 0 ≤ cc l (T.2 + 1) x := fun T x hx => by
    obtain ⟨h1, h2⟩ := face_good ((mem2 T x).1 hx)
    exact (Z_good l _ x).1 ⟨h1, h2.1 T.1.2⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro (T | T)
    · exact uni_id
    · exact hV _
  · ext x
    rw [Set.mem_iUnion, mem_prism, hsum]
    constructor
    · rintro ⟨T | T, hx⟩
      · obtain ⟨h1, h2⟩ := f1 T x hx
        refine ⟨h1, h2.ge, ?_⟩
        rw [h2, ← c0 x]; exact cm x h1 (Nat.zero_le _)
      · obtain ⟨h1, h2, h3⟩ := f2 T x hx
        refine ⟨h1, ?_, h3.trans (cm x h1 T.2.2)⟩
        have := cm x h1 (Nat.zero_le (T.2 : ℕ))
        simp only [c0] at this; linarith
    · rintro ⟨h1, h2, h3⟩
      rcases h2.eq_or_lt with h0 | h0
      · obtain ⟨T, hT, hx⟩ := good_face (x := x) ⟨h1, h2, h0 ▸ h1 0⟩
        have : 1 ∉ T := fun hc => by
          have := (face_good hx).2.1 hc; linarith
        exact ⟨.inl ⟨T, hT, this⟩, (mem1 _ _).2 hx⟩
      · have ex : ∃ m, x 0 ≤ cc l m x := ⟨H, h3⟩
        obtain ⟨m, hm⟩ : ∃ m, Nat.find ex = m + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun hc => ?_
          have := Nat.find_spec ex
          rw [hc, c0] at this; linarith
        have a1 : cc l m x < x 0 := not_le.1 (Nat.find_min ex (by omega))
        have a2 : x 0 ≤ cc l (m + 1) x := hm ▸ Nat.find_spec ex
        have a3 : m < H := by have := Nat.find_min' ex h3; omega
        obtain ⟨b1, b2⟩ := (Z_good l m x).2 ⟨h1, a1, a2⟩
        obtain ⟨T, hT, hx⟩ := good_face b1
        exact ⟨.inr (⟨T, (face_good hx).2.2 b2⟩, ⟨m, a3⟩), (mem2 _ _).2 hx⟩
  · intro s t hst
    refine Set.disjoint_left.2 fun x hs ht => hst ?_
    rcases s with s | s <;> rcases t with t | t
    · have := face_unique ((mem1 _ _).1 hs) ((mem1 _ _).1 ht)
      rw [Subtype.ext this]
    · obtain ⟨-, h2⟩ := f1 _ _ hs
      obtain ⟨h1, h3, -⟩ := f2 _ _ ht
      have := cm x h1 (Nat.zero_le (t.2 : ℕ))
      simp only [c0] at this; linarith
    · obtain ⟨-, h2⟩ := f1 _ _ ht
      obtain ⟨h1, h3, -⟩ := f2 _ _ hs
      have := cm x h1 (Nat.zero_le (s.2 : ℕ))
      simp only [c0] at this; linarith
    · obtain ⟨h1, h2, h3⟩ := f2 _ _ hs
      obtain ⟨-, h2', h3'⟩ := f2 _ _ ht
      have hm : (s.2 : ℕ) = t.2 := by
        rcases lt_trichotomy (s.2 : ℕ) t.2 with h | h | h
        · have := cm x h1 (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; linarith
        · exact h
        · have := cm x h1 (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; linarith
      have hs' := (mem2 _ _).1 hs
      rw [hm] at hs'
      have := face_unique hs' ((mem2 _ _).1 ht)
      rw [show s = t from Prod.ext (Subtype.ext this) (Fin.ext hm)]

theorem has_prism {P : Set (R (d + 1))} {H : ℕ} (hP : IsLawrencePrism P H) : Has (GG d H) P := by
  obtain ⟨h, hH, U, hU, rfl⟩ := hP
  exact has_image (has_std h H hH) hU

theorem equidec_prism {P Q : Set (R (d + 1))} {H : ℕ} (hP : IsLawrencePrism P H) (hQ : IsLawrencePrism Q H) :
    EquidecomposableInto IsUnimodularFace P Q := by
  classical
  exact equidec_of_has (GG_ok d H) (has_prism hP) (has_prism hQ)

/-- a lattice point with nonnegative barycentric coordinates lies over a vertex of the base -/
theorem int_vertex (z : Fin (d + 1) → ℤ) (h : ∀ j, 0 ≤ β j (fun r => (z r : ℝ))) :
    ∃ i, ∀ j, β j (fun r => (z r : ℝ)) = if j = i then 1 else 0 := by
  have hb : ∀ j, ∃ b : ℤ, β j (fun r => (z r : ℝ)) = b := fun j => by
    obtain ⟨φ, c, -, hφ⟩ := β_affine j
    exact ⟨∑ k, φ k * z k + c, by rw [hφ]; push_cast; rfl⟩
  choose b hb using hb
  have h0 : ∀ j, 0 ≤ b j := fun j => by have := h j; rw [hb] at this; exact_mod_cast this
  have h1 : ∑ j, b j = 1 := by
    have := β_sum (fun r => (z r : ℝ)); simp only [hb] at this; exact_mod_cast this
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ b i := by
    by_contra hc
    push Not at hc
    have : ∑ j, b j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (by have := hc j; omega) (h0 j)
    omega
  have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ j ∈ Finset.univ.erase i, b j := Finset.sum_nonneg fun j _ => h0 j
  have h4 : ∑ j ∈ Finset.univ.erase i, b j = 0 := by omega
  refine ⟨i, fun j => ?_⟩
  rw [hb]
  split_ifs with hj
  · subst hj; have : b j = 1 := by omega
    rw [this]; simp
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).1 h4 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)
    rw [this]; simp

theorem count_std (h : Fin (d + 1) → ℕ) : (Lat (stdPrism h)).ncard = ∑ i, h i + (d + 1) := by
  let f : (Σ i, Fin (h i + 1)) → Fin (d + 1) → ℤ := fun s => (if s.1 = 0 then 0 else Pi.single s.1 1) + Pi.single 0 (s.2 : ℤ)
  have hf : ∀ s, (fun r => (f s r : ℝ)) = baseVertex s.1 + Pi.single 0 ((s.2 : ℕ) : ℝ) := fun s => by
    ext r
    by_cases h1 : s.1 = 0 <;> by_cases h2 : r = 0 <;> simp [f, baseVertex, h1, h2, Pi.single_apply]
  have hβ : ∀ s j, β j (fun r => (f s r : ℝ)) = if j = s.1 then 1 else 0 := fun s j => by
    rw [hf, β_shear, β_vertex]
  have h0 : ∀ s, (f s 0 : ℝ) = ((s.2 : ℕ) : ℝ) := fun s => by
    have := congrFun (hf s) 0; rw [this]; simp [base_zero]
  have hinj : Function.Injective f := by
    rintro ⟨i, m⟩ ⟨j, k⟩ he
    have h1 := hβ ⟨i, m⟩ i
    rw [he, hβ] at h1
    have hij : i = j := by by_contra hne; simp [hne] at h1
    subst hij
    have h2 := h0 ⟨i, m⟩
    rw [he, h0] at h2
    have : m = k := Fin.ext (by exact_mod_cast h2.symm)
    rw [this]
  have hr : Lat (stdPrism h) = Set.range f := by
    ext z
    constructor
    · intro hz
      obtain ⟨h1, h2, h3⟩ := (mem_prism h _).1 hz
      obtain ⟨i, hi⟩ := int_vertex z h1
      simp only [hi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
      have h2' : 0 ≤ z 0 := by exact_mod_cast h2
      have h3' : z 0 ≤ h i := by exact_mod_cast h3
      refine ⟨⟨i, ⟨(z 0).toNat, by omega⟩⟩, ?_⟩
      have h4 : (((z 0).toNat : ℕ) : ℝ) = z 0 := by
        have : (((z 0).toNat : ℕ) : ℤ) = z 0 := Int.toNat_of_nonneg h2'
        exact_mod_cast this
      have h5 := recon (fun r => (z r : ℝ))
      simp only [hi, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
      have h6 := hf ⟨i, ⟨(z 0).toNat, by omega⟩⟩
      simp only [h4] at h6
      rw [h5] at h6
      ext r; exact_mod_cast congrFun h6 r
    · rintro ⟨s, rfl⟩
      refine (mem_prism h _).2 ⟨fun j => ?_, ?_, ?_⟩
      · rw [hβ]; split_ifs <;> norm_num
      · rw [h0]; positivity
      · rw [h0]; simp only [hβ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have := s.2.2
        exact_mod_cast Nat.le_of_lt_succ this
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Finset.sum_add_distrib]

theorem count_prism {P : Set (R (d + 1))} {H : ℕ} (hP : IsLawrencePrism P H) : (Lat P).ncard = H + (d + 1) := by
  obtain ⟨h, hH, hU⟩ := id hP
  have hs : IsLawrencePrism (stdPrism h) H := ⟨h, hH, _, uni_id, by simp⟩
  rw [count_eq (equidec_prism hP hs), count_std, hH]

theorem height_eq {P Q : Set (R (d + 1))} {H H' : ℕ} (hP : IsLawrencePrism P H) (hQ : IsLawrencePrism Q H')
    (h : EhrhartEquivalent P Q) : H = H' := by
  have h1 := h 1 le_rfl
  have h2 : ∀ S : Set (R (d+1)), latticeCount S 1 = (Lat S).ncard := fun S => by simp [latticeCount, Lat]
  rw [h2, h2, count_prism hP, count_prism hQ] at h1
  omega

theorem not_equiv (d H : ℕ) (hd : 1 ≤ d) (hH : 2 ≤ H) : ∃ P Q : Set (R (d + 1)),
    IsLawrencePrism P H ∧ IsLawrencePrism Q H ∧ ¬ UnimodularlyEquivalent P Q := by
  have h01 : (0 : Fin (d + 1)) ≠ Fin.last d := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let h : Fin (d + 1) → ℕ := Pi.single 0 H
  let g : Fin (d + 1) → ℕ := Pi.single 0 (H - 1) + Pi.single (Fin.last d) 1
  have hg : ∀ i, g i ≤ H - 1 := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [g, h01]
    · by_cases hl : i = Fin.last d
      · subst hl; simp [g, hi]; omega
      · simp [g, hi, hl]
  refine ⟨stdPrism h, stdPrism g, ⟨h, by simp [h], _, uni_id, by simp⟩,
    ⟨g, by simp [g, Finset.sum_add_distrib]; omega, _, uni_id, by simp⟩, ?_⟩
  rintro ⟨U, ⟨A, b, hA, hU⟩, hPQ⟩
  have hinj := uni_inj ⟨A, b, hA, hU⟩
  have hp : ∀ m : ℕ, m ≤ H → (Pi.single 0 (m : ℝ) : R (d + 1)) ∈ stdPrism h := fun m hm => by
    have e : (Pi.single 0 (m : ℝ) : R (d + 1)) = baseVertex 0 + Pi.single 0 (m : ℝ) := by simp [baseVertex]
    rw [mem_prism, e]
    refine ⟨fun j => ?_, by simp [base_zero], ?_⟩
    · rw [β_shear, β_vertex]; split_ifs <;> norm_num
    · simp [β_shear, β_vertex, base_zero, h, hm]
  have hz : ∀ m : ℕ, U (Pi.single 0 (m : ℝ)) = fun r => ((A r 0 * m + b r : ℤ) : ℝ) := fun m => by
    rw [hU]; ext r; simp
  have hq : ∀ m : ℕ, m ≤ H → (fun r => ((A r 0 * m + b r : ℤ) : ℝ)) ∈ stdPrism g := fun m hm => by
    rw [← hz, ← hPQ]; exact ⟨_, hp m hm, rfl⟩
  have hv : ∀ m : ℕ, m ≤ H → ∃ i, ∀ j, β j (fun r => ((A r 0 * m + b r : ℤ) : ℝ)) = if j = i then 1 else 0 :=
    fun m hm => int_vertex _ ((mem_prism g _).1 (hq m hm)).1
  have hlin : ∀ j, ∃ δ a : ℤ, ∀ m : ℕ, β j (fun r => ((A r 0 * m + b r : ℤ) : ℝ)) = ((δ * m + a : ℤ) : ℝ) := fun j => by
    obtain ⟨φ, c, -, hφ⟩ := β_affine j
    refine ⟨∑ k, φ k * A k 0, ∑ k, φ k * b k + c, fun m => ?_⟩
    rw [hφ]; push_cast
    rw [Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  choose δ a hlin using hlin
  have hδ : ∀ j, δ j = 0 := fun j => by
    have h01 : ∀ m : ℕ, m ≤ H → 0 ≤ δ j * m + a j ∧ δ j * m + a j ≤ 1 := fun m hm => by
      obtain ⟨i, hi⟩ := hv m hm
      have := hi j
      rw [hlin] at this
      split_ifs at this
      · have : δ j * m + a j = 1 := by exact_mod_cast this
        omega
      · have : δ j * m + a j = 0 := by exact_mod_cast this
        omega
    have a0 := h01 0 (by omega)
    have a2 := h01 2 hH
    push_cast at a0 a2
    omega
  obtain ⟨i, hi⟩ := hv 0 (Nat.zero_le _)
  have hb : ∀ m : ℕ, m ≤ H → 0 ≤ A 0 0 * m + b 0 ∧ A 0 0 * m + b 0 ≤ g i := fun m hm => by
    obtain ⟨-, h2, h3⟩ := (mem_prism g _).1 (hq m hm)
    have e : ∀ j, β j (fun r => ((A r 0 * m + b r : ℤ) : ℝ)) = if j = i then 1 else 0 := fun j => by
      rw [← hi j, hlin, hlin, hδ]; simp
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hA0 : A 0 0 = 0 := by
    have b0 := hb 0 (Nat.zero_le _)
    have b1 := hb H le_rfl
    have := hg i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : A 0 0 * H ≤ -1 * H := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      push_cast at b0; omega
    · have : 1 * (H : ℤ) ≤ A 0 0 * H := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      push_cast at b0; omega
  have hsame : U (Pi.single 0 ((0 : ℕ) : ℝ)) = U (Pi.single 0 ((1 : ℕ) : ℝ)) := by
    rw [hz, hz, ← recon (fun r => ((A r 0 * (0 : ℕ) + b r : ℤ) : ℝ)), ← recon (fun r => ((A r 0 * (1 : ℕ) + b r : ℤ) : ℝ))]
    simp only [hlin, hδ, hA0]
    simp
  have := congrFun (hinj hsame) 0
  simp at this

end LawrenceG

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08771_c2.main := by
  refine ⟨fun d H H' P Q hP hQ => ?_, LawrenceG.not_equiv⟩
  have a : OMA.S_arxiv_2101_08771_c2.EhrhartEquivalent P Q →
      OMA.S_arxiv_2101_08771_c2.EquidecomposableInto OMA.S_arxiv_2101_08771_c2.IsUnimodularFace P Q := fun h => by
    have := LawrenceG.height_eq hP hQ h
    subst this
    exact LawrenceG.equidec_prism hP hQ
  refine ⟨⟨LawrenceG.height_eq hP hQ, fun h => ?_⟩, ⟨a, LawrenceG.ehrhart_of_equidec⟩, fun h k hk => LawrenceG.dilate (a h) k hk⟩
  subst h
  exact LawrenceG.ehrhart_of_equidec (LawrenceG.equidec_prism hP hQ)
