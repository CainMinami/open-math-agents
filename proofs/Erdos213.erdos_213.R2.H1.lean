import OMAReductions.R_Erdos213_erdos_213_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos213_erdos_213_R2.H1 := by
  let a : Fin 7 → ℤ := ![0, 49595290, 26127018, 32142553, 17615968, 7344908, 19079044]
  let b : Fin 7 → ℤ := ![0, 0, 932064, 411864, 238464, 411864, -54168]
  let d : Fin 7 → Fin 7 → ℕ :=
    ![![0, 22270, 22098, 16637, 9248, 8908, 8636],
      ![22270, 0, 21488, 11397, 15138, 20698, 13746],
      ![22098, 21488, 0, 10795, 14450, 13430, 20066],
      ![16637, 11397, 10795, 0, 7395, 11135, 11049],
      ![9248, 15138, 14450, 7395, 0, 5780, 5916],
      ![8908, 20698, 13430, 11135, 5780, 0, 10744],
      ![8636, 13746, 20066, 11049, 5916, 10744, 0]]
  have ha_inj : ∀ i j : Fin 7, a i = a j → i = j := by
    dsimp only [a]; decide
  have hdist_int : ∀ i j : Fin 7,
      (a i - a j) ^ 2 + 2002 * (b i - b j) ^ 2 = (2227 * (d i j : ℤ)) ^ 2 := by
    dsimp only [a, b, d]; decide
  have hcol_int : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      (a j - a i) * (b k - b i) - (b j - b i) * (a k - a i) ≠ 0 := by
    dsimp only [a, b]; decide
  have hcir_int : ∀ i j k l : Fin 7, i < j → j < k → k < l →
      let u : Fin 7 → ℤ := fun m => a m - a i
      let v : Fin 7 → ℤ := fun m => b m - b i
      let w : Fin 7 → ℤ := fun m => (a m ^ 2 + 2002 * b m ^ 2) - (a i ^ 2 + 2002 * b i ^ 2)
      w j * (u k * v l - u l * v k) - w k * (u j * v l - u l * v j) +
        w l * (u j * v k - u k * v j) ≠ 0 := by
    dsimp only [a, b]; decide
  let P : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun i =>
    WithLp.toLp 2 ![(a i : ℝ) / 2227, (b i : ℝ) * Real.sqrt 2002 / 2227]
  have hP0 : ∀ i, P i 0 = (a i : ℝ) / 2227 := fun _ => rfl
  have hP1 : ∀ i, P i 1 = (b i : ℝ) * Real.sqrt 2002 / 2227 := fun _ => rfl
  have hsq : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)
  have hP_inj : Function.Injective P := by
    intro i j hij
    apply ha_inj
    have h0 : P i 0 = P j 0 := congrArg (fun x => x 0) hij
    rw [hP0, hP0] at h0
    have h0' : (a i : ℝ) = (a j : ℝ) := by linarith
    exact Int.cast_injective h0'
  have hdist_sq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    intro x y
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hP_dist : ∀ i j : Fin 7, dist (P i) (P j) = (d i j : ℝ) := by
    intro i j
    have hdi : ((a i - a j : ℤ) : ℝ) ^ 2 + 2002 * ((b i - b j : ℤ) : ℝ) ^ 2 =
        (2227 * (d i j : ℝ)) ^ 2 := by
      exact_mod_cast hdist_int i j
    have hsq_eq : dist (P i) (P j) ^ 2 = (d i j : ℝ) ^ 2 := by
      rw [hdist_sq, hP0, hP0, hP1, hP1]
      have h1 : ((a i : ℝ) / 2227 - (a j : ℝ) / 2227) ^ 2 +
          ((b i : ℝ) * Real.sqrt 2002 / 2227 - (b j : ℝ) * Real.sqrt 2002 / 2227) ^ 2 =
          (((a i - a j : ℤ) : ℝ) ^ 2 +
            Real.sqrt 2002 ^ 2 * ((b i - b j : ℤ) : ℝ) ^ 2) / 2227 ^ 2 := by
        push_cast; ring
      rw [h1, hsq, hdi]
      ring
    nlinarith [dist_nonneg (x := P i) (y := P j), Nat.cast_nonneg (α := ℝ) (d i j)]
  have hNonTri : EuclideanGeometry.NonTrilinear (Set.range P) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik hcol
    have hij' : i ≠ j := fun h => hij (congrArg P h)
    have hjk' : j ≠ k := fun h => hjk (congrArg P h)
    have hik' : i ≠ k := fun h => hik (congrArg P h)
    rw [collinear_iff_of_mem (Set.mem_insert (P i) _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r, hr⟩ := hv (P j) (by simp)
    obtain ⟨s, hs⟩ := hv (P k) (by simp)
    have hr0 : P j 0 - P i 0 = r * v 0 := by
      have := congrArg (fun x => x 0) hr
      simp at this; linarith
    have hr1 : P j 1 - P i 1 = r * v 1 := by
      have := congrArg (fun x => x 1) hr
      simp at this; linarith
    have hs0 : P k 0 - P i 0 = s * v 0 := by
      have := congrArg (fun x => x 0) hs
      simp at this; linarith
    have hs1 : P k 1 - P i 1 = s * v 1 := by
      have := congrArg (fun x => x 1) hs
      simp at this; linarith
    have hdetR : (P j 0 - P i 0) * (P k 1 - P i 1) - (P j 1 - P i 1) * (P k 0 - P i 0) = 0 := by
      rw [hr0, hr1, hs0, hs1]; ring
    have hfac : (((a j - a i) * (b k - b i) - (b j - b i) * (a k - a i) : ℤ) : ℝ) *
        (Real.sqrt 2002 / 2227 ^ 2) = 0 := by
      rw [hP0, hP0, hP0, hP1, hP1, hP1] at hdetR
      push_cast
      linarith
    have hpos : (0 : ℝ) < Real.sqrt 2002 / 2227 ^ 2 := by positivity
    have hzeroR : (((a j - a i) * (b k - b i) - (b j - b i) * (a k - a i) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hpos.ne'
    exact hcol_int i j k hij' hjk' hik' (Int.cast_eq_zero.mp hzeroR)
  have hNoFour : ∀ Q : Set (EuclideanSpace ℝ (Fin 2)),
      Q ⊆ Set.range P ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q := by
    intro Q ⟨hQsub, hQcard⟩ ⟨c, r, hcr⟩
    classical
    let I : Finset (Fin 7) := Finset.univ.filter (fun m => P m ∈ Q)
    have hQeq : Q = P '' (I : Set (Fin 7)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨m, rfl⟩ := hQsub hx
        exact ⟨m, by simp [I, hx], rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact (Finset.mem_filter.mp hm).2
    have hIcard : I.card = 4 := by
      rw [hQeq, Set.ncard_image_of_injective _ hP_inj, Set.ncard_coe_finset] at hQcard
      exact hQcard
    let e := I.orderEmbOfFin hIcard
    let i := e 0
    let j := e 1
    let k := e 2
    let l := e 3
    have hij : i < j := e.strictMono (by decide : (0 : Fin 4) < 1)
    have hjk : j < k := e.strictMono (by decide : (1 : Fin 4) < 2)
    have hkl : k < l := e.strictMono (by decide : (2 : Fin 4) < 3)
    have hmem : ∀ m : Fin 4, P (e m) ∈ Q := fun m =>
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I hIcard m)).2
    let u : Fin 7 → ℤ := fun m => a m - a i
    let v : Fin 7 → ℤ := fun m => b m - b i
    let w : Fin 7 → ℤ := fun m => (a m ^ 2 + 2002 * b m ^ 2) - (a i ^ 2 + 2002 * b i ^ 2)
    have hlin : ∀ m : Fin 7, P m ∈ Q →
        (w m : ℝ) + (-2 * 2227 * c 0) * (u m : ℝ) +
          (-2 * 2227 * Real.sqrt 2002 * c 1) * (v m : ℝ) = 0 := by
      intro m hm
      have hmi : dist (P m) c ^ 2 = dist (P i) c ^ 2 := by
        rw [hcr (P m) hm, hcr (P i) (hmem 0)]
      rw [hdist_sq, hdist_sq, hP0, hP0, hP1, hP1] at hmi
      have h2227 : (2227 : ℝ) ^ 2 *
          (((a m : ℝ) / 2227 - c 0) ^ 2 + ((b m : ℝ) * Real.sqrt 2002 / 2227 - c 1) ^ 2 -
           (((a i : ℝ) / 2227 - c 0) ^ 2 + ((b i : ℝ) * Real.sqrt 2002 / 2227 - c 1) ^ 2)) = 0 := by
        rw [sub_eq_zero.mpr hmi, mul_zero]
      push_cast [u, v, w]
      linear_combination h2227 - ((b m : ℝ) ^ 2 - (b i : ℝ) ^ 2) * hsq
    have hj0 := hlin j (hmem 1)
    have hk0 := hlin k (hmem 2)
    have hl0 := hlin l (hmem 3)
    have hdet0 : ((w j * (u k * v l - u l * v k) - w k * (u j * v l - u l * v j) +
        w l * (u j * v k - u k * v j) : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination
        ((u k : ℝ) * (v l : ℝ) - (u l : ℝ) * (v k : ℝ)) * hj0 -
        ((u j : ℝ) * (v l : ℝ) - (u l : ℝ) * (v j : ℝ)) * hk0 +
        ((u j : ℝ) * (v k : ℝ) - (u k : ℝ) * (v j : ℝ)) * hl0
    exact hcir_int i j k l hij hjk hkl (Int.cast_eq_zero.mp hdet0)
  have hPairDist : (Set.range P).Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact ⟨(d i j : ℤ), by rw [hP_dist]; simp⟩
  intro n _ hn7
  let f : Fin n → EuclideanSpace ℝ (Fin 2) := fun i => P ⟨i.val, by omega⟩
  have hf_inj : Function.Injective f := fun i j h => Fin.ext (Fin.mk.inj (hP_inj h))
  have hsub : Set.range f ⊆ Set.range P := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  refine ⟨Set.range f, Set.finite_range f, ?_, hNonTri.mono hsub,
    fun Q ⟨hQsub, hQcard⟩ => hNoFour Q ⟨hQsub.trans hsub, hQcard⟩, hPairDist.mono hsub⟩
  rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
