import OMAStatements.S_mo_230766_c2

open scoped RealInnerProductSpace

namespace OMA.P_mo_230766_c2

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point `z` at distance one from a unit vector `a` satisfies `‖z‖ ^ 2 = 2 * ⟪z, a⟫`. -/
lemma sq_eq (z a : E3) (ha : ‖a‖ = 1) (h : ‖z - a‖ = 1) :
    ‖z‖ ^ 2 = 2 * ⟪z, a⟫ := by
  have h2 := norm_sub_sq_real z a
  rw [h, ha] at h2
  nlinarith [h2]

lemma inner_ne_one (a c : E3) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : a ≠ c) :
    ⟪a, c⟫ ≠ 1 := by
  intro hs
  apply hac
  have h1 : ‖a - c‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ha, hc, hs]; ring
  have h2 : ‖a - c‖ = 0 := by
    nlinarith [norm_nonneg (a - c), h1]
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

/-- Three distinct points of the unit sphere are not collinear. -/
lemma indep (a b c : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ ![a - b, a - c] := by
  have hs := inner_ne_one a c ha hc hac
  have h1s : (1 : ℝ) - ⟪a, c⟫ ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [linearIndependent_fin2]
  refine ⟨by simpa using sub_ne_zero.mpr hac, ?_⟩
  intro r hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hr
  have hbeq : b = a - r • (a - c) := by rw [hr]; abel
  have hnorm : ‖a - r • (a - c)‖ ^ 2 = 1 := by rw [← hbeq, hb]; norm_num
  have e1 : ⟪a, r • (a - c)⟫ = r * (1 - ⟪a, c⟫) := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, ha]
    ring
  have e2 : ‖r • (a - c)‖ ^ 2 = r ^ 2 * (2 - 2 * ⟪a, c⟫) := by
    have h := norm_sub_sq_real a c
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h, ha, hc]
    ring
  have key : (1 - ⟪a, c⟫) * (2 * (r * (r - 1))) = 0 := by
    have h := norm_sub_sq_real a (r • (a - c))
    rw [hnorm, ha, e1, e2] at h
    linarith [h]
  have hrr : r * (r - 1) = 0 := by
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h1s
    · linarith [h']
  rcases mul_eq_zero.mp hrr with h' | h'
  · exact hab (by rw [hbeq, h']; simp)
  · have hr1 : r = 1 := by linarith
    exact hbc (by rw [hbeq, hr1]; simp)

/-- The heart of Kionke's argument: at most two points of `R^3` lie at distance one from each of
three distinct points of the unit sphere, and `0` is one of them. -/
lemma core (a b c p q : E3) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : ‖p - a‖ = 1) (hpb : ‖p - b‖ = 1) (hpc : ‖p - c‖ = 1)
    (hqa : ‖q - a‖ = 1) (hqb : ‖q - b‖ = 1) (hqc : ‖q - c‖ = 1) :
    p = 0 ∨ q = 0 ∨ p = q := by
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  -- the two orthogonality relations
  have orth : ∀ z : E3, ‖z - a‖ = 1 → ‖z - b‖ = 1 → ‖z - c‖ = 1 →
      ⟪z, a - b⟫ = 0 ∧ ⟪z, a - c⟫ = 0 := by
    intro z hza hzb hzc
    have e1 := sq_eq z a ha hza
    have e2 := sq_eq z b hb hzb
    have e3 := sq_eq z c hc hzc
    constructor
    · rw [inner_sub_right]; linarith
    · rw [inner_sub_right]; linarith
  obtain ⟨hp1, hp2⟩ := orth p hpa hpb hpc
  obtain ⟨hq1, hq2⟩ := orth q hqa hqb hqc
  set K : Submodule ℝ E3 := Submodule.span ℝ (Set.range ![a - b, a - c]) with hK
  have hmem : ∀ z : E3, ⟪z, a - b⟫ = 0 → ⟪z, a - c⟫ = 0 → z ∈ Kᗮ := by
    intro z h1 h2
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem t ht =>
        obtain ⟨i, rfl⟩ := ht
        fin_cases i
        · simpa using h1
        · simpa using h2
    | zero => simp
    | add s t _ _ hs ht => simp [inner_add_right, hs, ht]
    | smul r t _ ht => simp [real_inner_smul_right, ht]
  have hrk2 : Module.finrank ℝ K = 2 := by
    rw [hK, finrank_span_eq_card (indep a b c ha hb hc hab hac hbc)]
    simp
  have hrk : Module.finrank ℝ (Kᗮ : Submodule ℝ E3) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    rw [hrk2] at h
    have h3 : Module.finrank ℝ E3 = 3 := by simp
    omega
  have hspan : Submodule.span ℝ {p} = (Kᗮ : Submodule ℝ E3) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hmem p hp1 hp2
    · rw [hrk, finrank_span_singleton hp0]
  have hq : q ∈ Submodule.span ℝ ({p} : Set E3) := by
    rw [hspan]; exact hmem q hq1 hq2
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hq
  have hpn : ‖p‖ ^ 2 ≠ 0 := by
    simpa [pow_eq_zero_iff] using hp0
  have ep := sq_eq p a ha hpa
  have eq2 := sq_eq q a ha hqa
  rw [← ht] at eq2
  rw [norm_smul, mul_pow, real_inner_smul_left, ep] at eq2
  have htt : t ^ 2 * ‖p‖ ^ 2 = t * ‖p‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs] at eq2
    linear_combination eq2 + (t ^ 2 - t) * ep
  have : t * (t - 1) = 0 := by
    have : (t ^ 2 - t) * ‖p‖ ^ 2 = 0 := by linarith [htt]
    rcases mul_eq_zero.mp this with h' | h'
    · linarith [h']
    · exact absurd h' hpn
  rcases mul_eq_zero.mp this with h' | h'
  · exact Or.inr (Or.inl (by rw [← ht, h']; simp))
  · have : t = 1 := by linarith
    exact Or.inr (Or.inr (by rw [← ht, this]; simp))

end OMA.P_mo_230766_c2

namespace OMA.P_mo_230766_c2

/-- Kionke's claim, part 1 of the target. -/
lemma kionke (u v w x y : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hvw : v ≠ w) (huv : u ≠ -v) (huw : u ≠ -w) (hxy : x ≠ y)
    (h1 : ‖u + v + x‖ = 1) (h2 : ‖u + v + y‖ = 1) (h3 : ‖u + w + x‖ = 1)
    (h4 : ‖u + w + y‖ = 1) :
    x = -u ∨ y = -u := by
  have hb : ‖(-v : EuclideanSpace ℝ (Fin 3))‖ = 1 := by rw [norm_neg]; exact hv
  have hc : ‖(-w : EuclideanSpace ℝ (Fin 3))‖ = 1 := by rw [norm_neg]; exact hw
  have hbc : (-v : EuclideanSpace ℝ (Fin 3)) ≠ -w := fun h => hvw (neg_injective h)
  have e1 : x + u - u = x := by abel
  have e2 : x + u - -v = u + v + x := by abel
  have e3 : x + u - -w = u + w + x := by abel
  have e4 : y + u - u = y := by abel
  have e5 : y + u - -v = u + v + y := by abel
  have e6 : y + u - -w = u + w + y := by abel
  have key := core u (-v) (-w) (x + u) (y + u) hu hb hc huv huw hbc
    (by rw [e1]; exact hx) (by rw [e2]; exact h1) (by rw [e3]; exact h3)
    (by rw [e4]; exact hy) (by rw [e5]; exact h2) (by rw [e6]; exact h4)
  rcases key with h | h | h
  · exact Or.inl (by linear_combination (norm := abel) h)
  · exact Or.inr (by linear_combination (norm := abel) h)
  · exact absurd (by linear_combination (norm := abel) h : x = y) hxy

lemma norm4 (a b c d : ℝ) :
    ‖(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

lemma eq4 (a b c d a' b' c' d' : ℝ) :
    (!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4)) = !₂[a', b', c', d'] ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [WithLp.ext_iff, funext_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    intro i
    rfl

lemma neg4 (a b c d : ℝ) :
    -(!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4)) = !₂[-a, -b, -c, -d] := by
  rw [WithLp.ext_iff, funext_iff]
  intro i
  fin_cases i <;> simp

lemma add4 (a b c d a' b' c' d' : ℝ) :
    (!₂[a, b, c, d] : EuclideanSpace ℝ (Fin 4)) + !₂[a', b', c', d']
      = !₂[a + a', b + b', c + c', d + d'] := by
  rw [WithLp.ext_iff, funext_iff]
  intro i
  fin_cases i <;> simp

/-- Kionke's example in dimension four, part 3 of the target. -/
lemma dim4 : OMA.S_mo_230766_c2.AdmitsNoAntipodal 4 := by
  refine ⟨!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0],
    !₂[-(1/2), -(1/2), -(1/2), 1/2], !₂[-(1/2), -(1/2), -(1/2), -(1/2)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [List.nodup_cons, eq4]
  · intro p hp q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [neg4, eq4]
  · rw [norm4]; norm_num
  · rw [norm4]; norm_num
  · rw [norm4]; norm_num
  · rw [norm4]; norm_num
  · rw [norm4]; norm_num
  · rw [add4, add4, norm4]; norm_num
  · rw [add4, add4, norm4]; norm_num
  · rw [add4, add4, norm4]; norm_num
  · rw [add4, add4, norm4]; norm_num


lemma inner_single_ne {d : ℕ} (i j : Fin d) (h : i ≠ j) (a b : ℝ) :
    ⟪(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j b⟫ = 0 := by
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, h]

lemma norm_single_sq {d : ℕ} (i : Fin d) (a : ℝ) :
    ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d))‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs]

lemma norm_sq_three {d : ℕ} (i j k : Fin d) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ℝ) :
    ‖(EuclideanSpace.single i a + EuclideanSpace.single j b + EuclideanSpace.single k c :
      EuclideanSpace ℝ (Fin d))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h2 : ‖(EuclideanSpace.single i a + EuclideanSpace.single j b :
      EuclideanSpace ℝ (Fin d))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, inner_single_ne i j hij, norm_single_sq, norm_single_sq]
    ring
  rw [norm_add_sq_real, h2, norm_single_sq, inner_add_left, inner_single_ne i k hik,
    inner_single_ne j k hjk]
  ring

lemma ne_of_coord {d : ℕ} {p q : EuclideanSpace ℝ (Fin d)} (t : Fin d) (h : p t ≠ q t) :
    p ≠ q := by
  intro e
  exact h (by rw [e])

/-- The parent statement's conjunct, on Kionke's antipodal example placed in three coordinates. -/
lemma admits_of_indices {d : ℕ} (i j k : Fin d) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    OMA.S_mo_230766_c2.Admits d := by
  have hji : j ≠ i := Ne.symm hij
  have hki : k ≠ i := Ne.symm hik
  have hkj : k ≠ j := Ne.symm hjk
  have hr : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  set A : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 with hA
  set B : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1 with hB
  set Y : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single i (-(1/2)) + EuclideanSpace.single j (-(1/2))
      + EuclideanSpace.single k (Real.sqrt 2 / 2) with hY
  have cAi : A i = 1 := by simp [hA, EuclideanSpace.single_apply]
  have cAj : A j = 0 := by simp [hA, EuclideanSpace.single_apply, hji]
  have cBi : B i = 0 := by simp [hB, EuclideanSpace.single_apply, hij]
  have cBj : B j = 1 := by simp [hB, EuclideanSpace.single_apply]
  have cYi : Y i = -(1/2) := by
    simp [hY, EuclideanSpace.single_apply, hij, hik, PiLp.add_apply]
  have cYj : Y j = -(1/2) := by
    simp [hY, EuclideanSpace.single_apply, hji, hjk, PiLp.add_apply]
  have nA : ‖A‖ = 1 := by rw [hA, EuclideanSpace.norm_single]; norm_num
  have nB : ‖B‖ = 1 := by rw [hB, EuclideanSpace.norm_single]; norm_num
  have nY : ‖Y‖ = 1 := by
    have h := norm_sq_three i j k hij hik hjk (-(1/2)) (-(1/2)) (Real.sqrt 2 / 2)
    rw [← hY, hr] at h
    nlinarith [norm_nonneg Y, h]
  have hsum : A + B + Y = EuclideanSpace.single i (1/2) + EuclideanSpace.single j (1/2)
      + EuclideanSpace.single k (Real.sqrt 2 / 2) := by
    rw [WithLp.ext_iff, funext_iff]
    intro t
    by_cases hti : t = i
    · subst hti
      simp [hA, hB, hY, EuclideanSpace.single_apply, hij, hik, PiLp.add_apply]
      ring
    · by_cases htj : t = j
      · subst htj
        simp [hA, hB, hY, EuclideanSpace.single_apply, hji, hjk, PiLp.add_apply]
        ring
      · simp [hA, hB, hY, EuclideanSpace.single_apply, hti, htj, PiLp.add_apply]
  refine ⟨A, -A, B, -B, Y, ?_, nA, by rw [norm_neg]; exact nA, nB,
    by rw [norm_neg]; exact nB, nY, ?_, ?_, ?_, ?_⟩
  · have e1 : A ≠ -A := ne_of_coord i (by rw [cAi, PiLp.neg_apply, cAi]; norm_num)
    have e2 : A ≠ B := ne_of_coord i (by rw [cAi, cBi]; norm_num)
    have e3 : A ≠ -B := ne_of_coord i (by rw [cAi, PiLp.neg_apply, cBi]; norm_num)
    have e4 : A ≠ Y := ne_of_coord i (by rw [cAi, cYi]; norm_num)
    have e5 : -A ≠ B := ne_of_coord i (by rw [PiLp.neg_apply, cAi, cBi]; norm_num)
    have e6 : -A ≠ -B := ne_of_coord i (by rw [PiLp.neg_apply, cAi, PiLp.neg_apply, cBi]; norm_num)
    have e7 : -A ≠ Y := ne_of_coord i (by rw [PiLp.neg_apply, cAi, cYi]; norm_num)
    have e8 : B ≠ -B := ne_of_coord j (by rw [cBj, PiLp.neg_apply, cBj]; norm_num)
    have e9 : B ≠ Y := ne_of_coord j (by rw [cBj, cYj]; norm_num)
    have e10 : -B ≠ Y := ne_of_coord j (by rw [PiLp.neg_apply, cBj, cYj]; norm_num)
    simp [List.nodup_cons, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  · have h : A + -A + -B = -B := by abel
    rw [h, norm_neg]
    exact nB
  · have h : A + -A + Y = Y := by abel
    rw [h]
    exact nY
  · have h : A + B + -B = A := by abel
    rw [h]
    exact nA
  · rw [hsum]
    have h := norm_sq_three i j k hij hik hjk (1/2 : ℝ) (1/2 : ℝ) (Real.sqrt 2 / 2)
    rw [hr] at h
    nlinarith [norm_nonneg (EuclideanSpace.single i (1/2 : ℝ) + EuclideanSpace.single j (1/2 : ℝ)
      + EuclideanSpace.single k (Real.sqrt 2 / 2) : EuclideanSpace ℝ (Fin d)), h]

lemma admits_of_three_le {d : ℕ} (hd : 3 ≤ d) : OMA.S_mo_230766_c2.Admits d :=
  admits_of_indices ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by intro h; simpa using congrArg Fin.val h)
    (by intro h; simpa using congrArg Fin.val h)
    (by intro h; simpa using congrArg Fin.val h)

end OMA.P_mo_230766_c2

theorem OMA.solution : type_of% @OMA.S_mo_230766_c2.main := by
  refine ⟨fun u v w x y hu hv hw hx hy hvw huv huw hxy h1 h2 h3 h4 =>
    OMA.P_mo_230766_c2.kionke u v w x y hu hv hw hx hy hvw huv huw hxy h1 h2 h3 h4, ?_,
    OMA.P_mo_230766_c2.dim4,
    OMA.P_mo_230766_c2.admits_of_three_le (le_refl 3),
    fun d hd => OMA.P_mo_230766_c2.admits_of_three_le (by omega)⟩
  rintro ⟨u, v, w, x, y, hnd, hanti, hu, hv, hw, hx, hy, h1, h2, h3, h4⟩
  have hvw : v ≠ w := by rintro rfl; simp at hnd
  have hxy : x ≠ y := by rintro rfl; simp at hnd
  have huv : u ≠ -v := hanti u (by simp) v (by simp)
  have huw : u ≠ -w := hanti u (by simp) w (by simp)
  have hxu : x ≠ -u := hanti x (by simp) u (by simp)
  have hyu : y ≠ -u := hanti y (by simp) u (by simp)
  rcases OMA.P_mo_230766_c2.kionke u v w x y hu hv hw hx hy hvw huv huw hxy h1 h2 h3 h4 with h | h
  · exact hxu h
  · exact hyu h
