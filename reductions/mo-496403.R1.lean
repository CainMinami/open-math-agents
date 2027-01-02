import OMAStatements.S_mo_496403

-- Reduction mo-496403.R1 of Simplicial volume of singular 3-manifolds
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_496403_R1

open OMA.S_mo_496403
open scoped Classical Manifold ContDiff

-- H1 concerns a single topological filling and a signed tetrahedral cover.
-- Three sufficient certificates are allowed. Either the cover is small, or its
-- faces have finitely many compatible cone paths, or for each precision d
-- there is a finite integer inequality on a list of paths. In the second
-- case the paths can permute from face to face. In the third, only triangles
-- of the five-vertex arrays need to extend, so their interiors in dimensions
-- three and four are never requested. The three edges used are 01, 12, 23.
--
-- H2 is the smoothing question for a compact Hausdorff filling.
-- H3 is the local orientation criterion for the signed cover. At a point
-- interior to a tetrahedron, there is just one local sheet of weight ±1.
-- H4 is the edge version of the bounded cohomology mapping theorem
-- (Gromov, Volume and bounded cohomology, section 3). One can label paths
-- via a base point in each component. The five-term equation is the group
-- cocycle identity. The factor 1 + ε allows nonattainment of the seminorm.

def H1 : Prop :=
  ∀ (n : ℕ) (p : Face n → Face n) (v : Face n → Equiv.Perm (Fin 4)), 0 < n → Oriented p v →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (k : ℕ) (t : Fin k → Simplex X 3) (s : Fin k → ℤ),
      Filling p v X ∧
      (∀ x : X, ∃ i u, t i u = x) ∧
      (∀ i u l v', t i u = t l v' → (∀ j, 0 < u.val j) → i = l ∧ u = v') ∧
      (∀ i, |s i| = 1) ∧
      boundary (∑ i, Finsupp.single (t i) (s i)) = 0 ∧
      (k ≤ n ∨ (∃ (r : ℕ) (_ : 0 < r) (l : Simplex X 2 → Fin r → Simplex X 1),
        ∀ i, ∃ (b : Fin r → Fin 5 → Fin 5 → Simplex X 1) (q : Fin 4 → Equiv.Perm (Fin r)),
          ∀ j, (∀ x y z, x < y → y < z → ∃ τ : Simplex X 2,
            face τ 2 = b j x y ∧ face τ 0 = b j y z ∧ face τ 1 = b j x z) ∧
          b j 1 2 = face (face (t i) 3) 2 ∧ b j 2 3 = face (face (t i) 3) 0 ∧
          b j 3 4 = face (face (t i) 0) 0 ∧
          ∀ a : Fin 4, let u := a.succ.succAbove; let σ := face (t i) a
            b j (u 0) (u 1) = l σ (q a j) ∧ b j (u 1) (u 2) = face σ 2 ∧
            b j (u 2) (u 3) = face σ 0) ∨
      ∀ d : ℕ, 0 < d →
      ∃ (m D : ℕ) (e : Fin m → Simplex X 1) (a : Fin k → Fin 3 → Fin m)
        (B : Finset (Fin 5 → Fin 5 → Fin m)),
        0 < D ∧ d * k ≤ D ∧
        (∀ i, e (a i 0) = face (face (t i) 3) 2 ∧ e (a i 1) = face (face (t i) 3) 0 ∧
          e (a i 2) = face (face (t i) 0) 0) ∧
        (∀ b ∈ B, ∀ i j l, i < j → j < l → ∃ τ : Simplex X 2,
          face τ 2 = e (b i j) ∧ face τ 0 = e (b j l) ∧ face τ 1 = e (b i l)) ∧
        ∀ w : Fin m → Fin m → Fin m → ℤ, (∀ x y z, |w x y z| ≤ D) →
        (∀ b ∈ B, |∑ i : Fin 5, (-1 : ℤ)^i.val *
          (let u := i.succAbove; w (b (u 0) (u 1)) (b (u 1) (u 2)) (b (u 2) (u 3)))| ≤ 5) →
        (d : ℤ) * (∑ i, s i * w (a i 0) (a i 1) (a i 2)) ≤ ((n : ℤ) * d + 1) * D)

def H2 : Prop :=
  ∀ (n : ℕ) (p : Face n → Face n) (v : Face n → Equiv.Perm (Fin 4)), 0 < n → Oriented p v →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X], Filling p v X →
      ∃ _ : ChartedSpace V X, IsManifold 𝓘(ℝ, V) ∞ X

def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X],
    ∀ (k : ℕ) (t : Fin k → Simplex X 3) (s : Fin k → ℤ),
      (∀ x : X, ∃ i u, t i u = x) →
      (∀ i u l v', t i u = t l v' → (∀ j, 0 < u.val j) → i = l ∧ u = v') →
      (∀ i, |s i| = 1) →
      boundary (∑ i, Finsupp.single (t i) (s i)) = 0 →
      Fundamental (∑ i, Finsupp.single (t i) (s i))

def H4 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X],
    ∀ f : Chains ℝ X 3 →ₗ[ℝ] ℝ, (∀ b : Chains ℝ X 4, f (boundary b) = 0) →
    (∀ σ, |f (Finsupp.single σ 1)| ≤ 1) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (w : Simplex X 1 → Simplex X 1 → Simplex X 1 → ℝ) (g : Chains ℝ X 2 →ₗ[ℝ] ℝ),
        (∀ x y z, |w x y z| ≤ 1) ∧
        (∀ b : Fin 5 → Fin 5 → Simplex X 1,
          (∀ i j l, i < j → j < l → ∃ τ : Simplex X 2,
            face τ 2 = b i j ∧ face τ 0 = b j l ∧ face τ 1 = b i l) →
          ∑ i : Fin 5, (-1 : ℝ)^i.val *
            w (b (i.succAbove 0) (i.succAbove 1))
            (b (i.succAbove 1) (i.succAbove 2)) (b (i.succAbove 2) (i.succAbove 3)) = 0) ∧
        ∀ σ : Simplex X 3, f (Finsupp.single σ 1) =
          (1 + ε) * w (face (face σ 3) 2) (face (face σ 3) 0) (face (face σ 0) 0) +
          g (boundary (Finsupp.single σ 1))

lemma empty_case (p : Face 0 → Face 0) (v : Face 0 → Equiv.Perm (Fin 4)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
        (_ : CompactSpace M) (_ : ChartedSpace V M),
        IsManifold 𝓘(ℝ, V) ∞ M ∧ Filling p v M ∧ VolumeAtMost M 0 := by
  let _ : ChartedSpace V (Fin 0) := ⟨∅, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  refine ⟨Fin 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isManifold_of_contDiffOn _ _ _ (fun _ _ h => False.elim h), ?_, ?_⟩
  · let g : Fin 0 → ℕ := Fin.elim0
    let q : C(Fin 0 × Truncated, Fin 0) := ⟨Prod.fst, continuous_fst⟩
    let h : C(Caps g, Fin 0) := ⟨fun a => a.val.1, continuous_fst.comp continuous_subtype_val⟩
    refine ⟨q, 0, g, h, fun a => Fin.elim0 a.1, fun a => Fin.elim0 a.val.1, ?_, ?_, ?_⟩ <;>
      exact Set.ext (fun i => Fin.elim0 i)
  · refine ⟨0, ⟨map_zero _, fun x => Fin.elim0 x⟩, fun ε hε => ⟨0, ?_⟩⟩
    simpa using hε

lemma mass_scale {A : Type} (t : ℝ) (x : A →₀ ℝ) :
    (t • x).sum (fun _ a => |a|) = |t| * x.sum (fun _ a => |a|) := by
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul, Finsupp.sum, Finset.mul_sum]

lemma mass_add {A : Type} (x y : A →₀ ℝ) :
    (x + y).sum (fun _ a => |a|) ≤ x.sum (fun _ a => |a|) + y.sum (fun _ a => |a|) := by
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
      Finsupp.sum_of_support_subset x Finset.subset_union_left _ (by simp),
      Finsupp.sum_of_support_subset y Finset.subset_union_right _ (by simp), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

-- Descend a dominated functional along L and extend it by Hahn–Banach.
lemma separate_range {A B : Type} [AddCommGroup B] [Module ℝ B]
    (L : B →ₗ[ℝ] (A →₀ ℝ)) (u : B →ₗ[ℝ] ℝ)
    (h : ∀ b, u b ≤ (L b).sum (fun _ a => |a|)) :
    ∃ f : (A →₀ ℝ) →ₗ[ℝ] ℝ, (∀ b, f (L b) = u b) ∧
      ∀ a, |f (Finsupp.single a 1)| ≤ 1 := by
  have surj : Function.Surjective L.rangeRestrict := by
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  let _ : Module.Free ℝ L.range := Module.Free.of_divisionRing ℝ L.range
  let _ : Module.Projective ℝ L.range := Module.Projective.of_free
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  have sr (y : LinearMap.range L) : L (s y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs y)
  have hle (y : LinearMap.range L) : u (s y) ≤ y.val.sum (fun _ a => |a|) := by
    simpa only [sr] using h (s y)
  obtain ⟨f, hf, hmass⟩ := exists_extension_of_le_sublinear
    ⟨LinearMap.range L, u.comp s⟩ (fun x => x.sum (fun _ a => |a|))
    (fun c hc x => by rw [mass_scale, abs_of_pos hc]) mass_add hle
  refine ⟨f, ?_, ?_⟩
  · intro b
    let y := L.rangeRestrict b
    have hy : L (s y) = L b := sr y
    have h₁ := h (s y - b)
    have h₂ := h (b - s y)
    simp only [map_sub, hy, sub_self, Finsupp.sum_zero_index] at h₁ h₂
    exact (hf y).trans (le_antisymm (sub_nonpos.mp h₁) (sub_nonpos.mp h₂))
  · intro a
    have h₁ := hmass (Finsupp.single a 1)
    have h₂ := hmass (-(Finsupp.single a 1))
    rw [map_neg, ← Finsupp.single_neg] at h₂
    have ha (b : ℝ) : (Finsupp.single a b).sum (fun _ c => |c|) = |b| :=
      Finsupp.sum_single_index (h := fun _ c => |c|) abs_zero
    rw [ha, abs_one] at h₁
    rw [ha, abs_neg, abs_one] at h₂
    exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

-- Use (t,b) ↦ t • z + D b. A uniform lower bound on homologous chains
-- determines the functional t ↦ r * t, including when t is negative.
lemma separate_boundary {A B : Type} [AddCommGroup B] [Module ℝ B]
    (D : B →ₗ[ℝ] (A →₀ ℝ)) (z : A →₀ ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ b, r ≤ (z + D b).sum (fun _ a => |a|)) :
    ∃ f : (A →₀ ℝ) →ₗ[ℝ] ℝ, f z = r ∧ (∀ b, f (D b) = 0) ∧
      ∀ a, |f (Finsupp.single a 1)| ≤ 1 := by
  let L := (LinearMap.toSpanSingleton ℝ _ z).comp (LinearMap.fst ℝ ℝ B) +
    D.comp (LinearMap.snd ℝ ℝ B)
  let u := r • LinearMap.fst ℝ ℝ B
  have hle (x : ℝ × B) : u x ≤ (L x).sum (fun _ a => |a|) := by
    rcases x with ⟨t,b⟩
    change r * t ≤ (t • z + D b).sum (fun _ a => |a|)
    by_cases ht : t = 0
    · rw [ht, mul_zero]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have heq : t • z + D b = t • (z + D (t⁻¹ • b)) := by
      rw [smul_add, map_smul, smul_inv_smul₀ ht]
    rw [heq, mass_scale, mul_comm r]
    exact mul_le_mul (le_abs_self _) (h _) hr (abs_nonneg _)
  obtain ⟨f,hf,hf1⟩ := separate_range L u hle
  have heq (t : ℝ) (b : B) : f (t • z + D b) = r * t := hf (t,b)
  exact ⟨f, by simpa using heq 1 0, fun b => by simpa using heq 0 b, hf1⟩

lemma volume_from_dual {X : Type} [TopologicalSpace X] {z : Chains ℤ X 3}
    (hz : Fundamental z) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ f : Chains ℝ X 3 →ₗ[ℝ] ℝ,
      (∀ b : Chains ℝ X 4, f (boundary b) = 0) →
      (∀ σ, |f (Finsupp.single σ 1)| ≤ 1) →
      f (Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero z) ≤ r) :
    VolumeAtMost X r := by
  refine ⟨z, hz, ?_⟩
  intro ε hε
  by_contra! h
  obtain ⟨f, hf, h0, h1⟩ := separate_boundary
    (boundary : Chains ℝ X 4 →ₗ[ℝ] Chains ℝ X 3)
    (Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero z)
    (r + ε) (by positivity) (fun b => le_of_not_gt (h b))
  exact (not_lt_of_ge (hu f h0 h1)) (hf.symm ▸ lt_add_of_pos_right r hε)

lemma compact_pieces {X : Type} [TopologicalSpace X] {k : ℕ}
    (t : Fin k → Simplex X 3) (h : ∀ x : X, ∃ i u, t i u = x) :
    CompactSpace X := by
  let q : Fin k × ↥(stdSimplex ℝ (Fin 4)) → X := fun p => t p.1 p.2
  have hc : Continuous q := continuous_prod_of_discrete_left.mpr fun i => (t i).continuous
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨i,u,hu⟩ := h x
    exact ⟨(i,u),hu⟩
  exact ⟨by rw [← Set.range_eq_univ.mpr hs]; exact isCompact_range hc⟩

lemma evaluate_cast {A : Type} {k : ℕ} (t : Fin k → A) (s : Fin k → ℤ)
    (f : (A →₀ ℝ) →ₗ[ℝ] ℝ) :
    f (Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero
      (∑ i, Finsupp.single (t i) (s i))) =
    ∑ i, (s i : ℝ) * f (Finsupp.single (t i) 1) := by
  erw [Finsupp.mapRange_finsetSum (Int.castRingHom ℝ), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.mapRange_single, ← smul_eq_mul, ← map_smul, Finsupp.smul_single]
  simp

lemma floor_control {x : ℝ} (hx : |x| ≤ 1) (D : ℕ) :
    |⌊(D : ℝ) * x⌋| ≤ (D : ℤ) := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (Nat.cast_nonneg (α := ℝ) D)
  have g := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (Nat.cast_nonneg (α := ℝ) D)
  rw [mul_neg_one] at h
  rw [mul_one] at g
  exact abs_le.mpr ⟨Int.le_floor.mpr (by simpa), by
    exact_mod_cast (Int.floor_le _).trans g⟩

lemma floor_error (x : ℝ) : |x - (⌊x⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one x]

lemma floor_five (x : Fin 5 → ℝ) (D : ℕ)
    (hz : ∑ i, (-1 : ℝ)^i.val * x i = 0) :
    |∑ i, (-1 : ℤ)^i.val * ⌊(D : ℝ) * x i⌋| ≤ 5 := by
  have h : |∑ i, (-1 : ℝ)^i.val *
      ((D : ℝ) * x i - (⌊(D : ℝ) * x i⌋ : ℝ))| ≤ 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 5, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact floor_error _
      _ = 5 := by simp
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  have heq : ∑ i, (-1 : ℝ)^i.val * ((D : ℝ) * x i) = 0 := by
    simp_rw [mul_left_comm _ (D : ℝ), ← Finset.mul_sum, hz, mul_zero]
  rw [heq, zero_sub, abs_neg] at h
  exact_mod_cast h

-- The finite test loses 1/d and flooring loses at most k/D ≤ 1/d.
lemma round_estimate {k n d D : ℕ} (hd : 0 < d) (hD : 0 < D) (hsize : d * k ≤ D)
    {s : Fin k → ℤ} (hs : ∀ i, |s i| = 1) (x : Fin k → ℝ)
    (hu : (d : ℤ) * (∑ i, s i * ⌊(D : ℝ) * x i⌋) ≤ ((n : ℤ) * d + 1) * D) :
    (∑ i, (s i : ℝ) * x i) ≤ (n : ℝ) + 2 / d := by
  let y (i : Fin k) : ℝ := ⌊(D : ℝ) * x i⌋
  have h₁ : (d : ℝ) * (∑ i, (s i : ℝ) * y i) ≤ ((n : ℝ) * d + 1) * D := by
    unfold y
    exact_mod_cast hu
  have h₂ : (D : ℝ) * (∑ i, (s i : ℝ) * x i) - (∑ i, (s i : ℝ) * y i) ≤ k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : Fin k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_left_comm, ← mul_sub]
        have hsi : |(s i : ℝ)| = 1 := by exact_mod_cast hs i
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hsi, one_mul]
        exact floor_error _
      _ = k := by simp
  have h₃ : (d : ℝ) * k ≤ D := by exact_mod_cast hsize
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [← sub_le_iff_le_add', le_div_iff₀ hd']
  apply le_of_mul_le_mul_left _ hD'
  linarith [mul_le_mul_of_nonneg_left h₂ hd'.le]

lemma cast_boundary_zero {X : Type} [TopologicalSpace X] {k : ℕ}
    {t : Fin k → Simplex X 3} {s : Fin k → ℤ}
    (h : boundary (∑ i, Finsupp.single (t i) (s i)) = 0)
    (g : Chains ℝ X 2 →ₗ[ℝ] ℝ) :
    ∑ i, (s i : ℝ) * g (boundary (Finsupp.single (t i) 1)) = 0 := by
  let C : Chains ℤ X 2 →+ Chains ℝ X 2 :=
    Finsupp.mapRange.addMonoidHom (Int.castRingHom ℝ).toAddMonoidHom
  have he (σ : Simplex X 3) :
      C (boundary (Finsupp.single σ 1)) = boundary (Finsupp.single σ 1) := by
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero
      (Finsupp.single (face σ i) ((-1 : ℤ)^i.val)) = _
    simp [Finsupp.mapRange_single]
  have h' := congrArg (fun c => g (C c)) h
  simp only [map_sum, map_zero] at h'
  refine Eq.trans ?_ h'
  apply Finset.sum_congr rfl
  intro i _
  have hsi : Finsupp.single (t i) (s i) = s i • Finsupp.single (t i) (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsi, map_zsmul, map_zsmul, he, map_zsmul, zsmul_eq_mul]

-- Summing the five-term equation over the sheets makes each permutation
-- disappear. The resulting face cochain evaluates to zero on the boundary.
lemma edge_cones {X : Type} [TopologicalSpace X] {k : ℕ}
    {t : Fin k → Simplex X 3} {s : Fin k → ℤ}
    (hz : boundary (∑ i, Finsupp.single (t i) (s i)) = 0)
    (w : Simplex X 1 → Simplex X 1 → Simplex X 1 → ℝ)
    (hc : (∀ b : Fin 5 → Fin 5 → Simplex X 1,
        (∀ i j l, i < j → j < l → ∃ τ : Simplex X 2,
          face τ 2 = b i j ∧ face τ 0 = b j l ∧ face τ 1 = b i l) →
        ∑ i : Fin 5, (-1 : ℝ)^i.val *
          w (b (i.succAbove 0) (i.succAbove 1))
          (b (i.succAbove 1) (i.succAbove 2)) (b (i.succAbove 2) (i.succAbove 3)) = 0))
    (fan : ∃ (r : ℕ) (_ : 0 < r) (l : Simplex X 2 → Fin r → Simplex X 1),
      ∀ i, ∃ (b : Fin r → Fin 5 → Fin 5 → Simplex X 1) (q : Fin 4 → Equiv.Perm (Fin r)),
        ∀ j, (∀ x y z, x < y → y < z → ∃ τ : Simplex X 2,
          face τ 2 = b j x y ∧ face τ 0 = b j y z ∧ face τ 1 = b j x z) ∧
        b j 1 2 = face (face (t i) 3) 2 ∧ b j 2 3 = face (face (t i) 3) 0 ∧
        b j 3 4 = face (face (t i) 0) 0 ∧
        ∀ a : Fin 4, let u := a.succ.succAbove
                     let σ := face (t i) a
                     b j (u 0) (u 1) = l σ (q a j) ∧ b j (u 1) (u 2) = face σ 2 ∧
                     b j (u 2) (u 3) = face σ 0) :
    (∑ i, (s i : ℝ) * w (face (face (t i) 3) 2) (face (face (t i) 3) 0) (face (face (t i) 0) 0)) = 0 := by
  obtain ⟨r,hr,l,hfan⟩ := fan
  let p (σ : Simplex X 2) (j : Fin r) := w (l σ j) (face σ 2) (face σ 0)
  let g := Finsupp.linearCombination ℝ (fun σ => ∑ j, p σ j)
  have hcone (i : Fin k) :
      (r : ℝ) * w (face (face (t i) 3) 2) (face (face (t i) 3) 0) (face (face (t i) 0) 0) =
        g (boundary (Finsupp.single (t i) 1)) := by
    obtain ⟨b,q,hb⟩ := hfan i
    have hrow (j : Fin r) :
        w (face (face (t i) 3) 2) (face (face (t i) 3) 0) (face (face (t i) 0) 0) =
        ∑ a : Fin 4, (-1 : ℝ)^a.val * p (face (t i) a) (q a j) := by
      obtain ⟨ht,h₀,h₁,h₂,h₃⟩ := hb j
      have h := hc (b j) ht
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove, Fin.val_succ,
        pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg,
        sub_eq_zero] at h
      rw [← h₀, ← h₁, ← h₂]
      refine h.trans ?_
      apply Finset.sum_congr rfl
      intro a _
      obtain ⟨ha,hb',hc'⟩ := h₃ a
      rw [ha,hb',hc']
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin r)) = Finset.univ) (fun j _ => hrow j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_comm] at hsum
    rw [hsum]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, Equiv.sum_comp (q a)]
    simp [g, Finsupp.linearCombination_single]
  have hcancel := cast_boundary_zero hz g
  simp_rw [← hcone, mul_left_comm _ (r : ℝ), ← Finset.mul_sum] at hcancel
  exact (mul_eq_zero.mp hcancel).resolve_left (by positivity)

-- Test the restriction of a real cochain after rounding down at scale D.
lemma edge_bound {X : Type} [TopologicalSpace X] {k n : ℕ}
    (t : Fin k → Simplex X 3) {s : Fin k → ℤ} (hs : ∀ i, |s i| = 1)
    (tests : ∀ d : ℕ, 0 < d →
    ∃ (m D : ℕ) (e : Fin m → Simplex X 1) (a : Fin k → Fin 3 → Fin m)
      (B : Finset (Fin 5 → Fin 5 → Fin m)),
      0 < D ∧ d * k ≤ D ∧
      (∀ i, e (a i 0) = face (face (t i) 3) 2 ∧ e (a i 1) = face (face (t i) 3) 0 ∧
        e (a i 2) = face (face (t i) 0) 0) ∧
      (∀ b ∈ B, ∀ i j l, i < j → j < l → ∃ τ : Simplex X 2,
        face τ 2 = e (b i j) ∧ face τ 0 = e (b j l) ∧ face τ 1 = e (b i l)) ∧
      ∀ w : Fin m → Fin m → Fin m → ℤ, (∀ x y z, |w x y z| ≤ D) →
      (∀ b ∈ B, |∑ i : Fin 5, (-1 : ℤ)^i.val *
        w (b (i.succAbove 0) (i.succAbove 1))
          (b (i.succAbove 1) (i.succAbove 2)) (b (i.succAbove 2) (i.succAbove 3))| ≤ 5) →
      (d : ℤ) * (∑ i, s i * w (a i 0) (a i 1) (a i 2)) ≤ ((n : ℤ) * d + 1) * D)
    (w : Simplex X 1 → Simplex X 1 → Simplex X 1 → ℝ)
    (hw : (∀ x y z, |w x y z| ≤ 1)) (hc : (∀ b : Fin 5 → Fin 5 → Simplex X 1,
        (∀ i j l, i < j → j < l → ∃ τ : Simplex X 2,
          face τ 2 = b i j ∧ face τ 0 = b j l ∧ face τ 1 = b i l) →
        ∑ i : Fin 5, (-1 : ℝ)^i.val *
          w (b (i.succAbove 0) (i.succAbove 1))
          (b (i.succAbove 1) (i.succAbove 2)) (b (i.succAbove 2) (i.succAbove 3)) = 0)) :
    (∑ i, (s i : ℝ) * w (face (face (t i) 3) 2) (face (face (t i) 3) 0) (face (face (t i) 0) 0)) ≤ n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (2 / ε)
  have hd' : (0 : ℝ) < d := lt_trans (by positivity) hd
  have hd₀ : 0 < d := by exact_mod_cast hd'
  have hsmall : (2 : ℝ) / d ≤ ε := by
    rw [div_le_iff₀ hd', mul_comm]
    exact ((div_lt_iff₀ hε).mp hd).le
  obtain ⟨m,D,e,a,B,hD,hsize,ha,hB,hbound⟩ := tests d hd₀
  let W (x y z : Fin m) := ⌊(D : ℝ) * w (e x) (e y) (e z)⌋
  have hW (x y z : Fin m) : |W x y z| ≤ (D : ℤ) := floor_control (hw _ _ _) D
  have ht := hbound W hW (by
    intro b hb
    exact floor_five (fun i : Fin 5 =>
      w (e (b (i.succAbove 0) (i.succAbove 1)))
        (e (b (i.succAbove 1) (i.succAbove 2)))
        (e (b (i.succAbove 2) (i.succAbove 3)))) D
      (hc (fun i j => e (b i j)) (hB b hb)))
  have he := round_estimate (n := n) hd₀ hD hsize hs
    (fun i => w (e (a i 0)) (e (a i 1)) (e (a i 2))) ht
  simp_rw [fun i => (ha i).1, fun i => (ha i).2.1, fun i => (ha i).2.2] at he
  exact he.trans (add_le_add_right hsmall _)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_496403.main := by
  intro h1 h2 h3 h4 n p v ho
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    simpa using empty_case p v
  obtain ⟨X,T,hT,k,t,s,hf,hcov,hi,hs,hz,tests⟩ := h1 n p v hn ho
  let _ : CompactSpace X := compact_pieces t hcov
  obtain ⟨a,ha⟩ := h2 n p v hn ho X hf
  let _ := ChartedSpace.secondCountable_of_sigmaCompact V X
  have hfund := h3 X k t s hcov hi hs hz
  refine ⟨X, T, hT, inferInstance, inferInstance, a, ha, hf, ?_⟩
  apply volume_from_dual hfund (Nat.cast_nonneg n)
  intro f hf hf1
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨w,g,hw,hc,he⟩ := h4 X f hf hf1 δ hδ
  have h : (∑ i, (s i : ℝ) * w (face (face (t i) 3) 2) (face (face (t i) 3) 0) (face (face (t i) 0) 0)) ≤ n := by
    rcases tests with hk | hfans | hgrid
    · calc
        _ ≤ ∑ _ : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
          have hsi : |(s i : ℝ)| = 1 := by exact_mod_cast hs i
          rw [abs_mul, hsi, one_mul]
          exact hw _ _ _
        _ ≤ (n : ℝ) := by simpa using hk
    · rw [edge_cones hz w hc hfans]
      exact Nat.cast_nonneg _
    · exact edge_bound t hs hgrid w hw hc
  have hb := cast_boundary_zero (t := t) (s := s) hz g
  rw [evaluate_cast]
  simp_rw [he, mul_add, Finset.sum_add_distrib, hb, add_zero,
    mul_left_comm _ (1 + δ), ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + δ)).trans ?_
  have hd : δ * ((n : ℝ) + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end OMA.R_mo_496403_R1
