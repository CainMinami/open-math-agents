import OMAStatements.S_mo_234251_c2

open OMA.S_mo_234251_c2

private theorem levels (n : ℕ) : ∃ t : Fin n → I, Function.Injective t := by
  let _ : Infinite I := (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).to_subtype
  exact ⟨fun i => Infinite.natEmbedding I i.val,
    fun _ _ h => Fin.ext ((Infinite.natEmbedding I).injective h)⟩

private theorem bounds {X : Type} (f : X → I) (A : Set X) :
    BddAbove ((fun x => (f x).val) '' A) ∧ BddBelow ((fun x => (f x).val) '' A) := by
  constructor
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact (f x).property.2
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact (f x).property.1

private theorem intervalExample (V : ℝ) :
    ∃ (ε : ℝ) (n : ℕ) (c : I → Fin n),
      0 < ε ∧ 0 < n ∧ diameterPartition c ε ∧ V < variation (fun x => x.val) c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * V))
  have hp : 0 < n := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hn
  let _ : NeZero n := ⟨hp.ne'⟩
  obtain ⟨t, ht⟩ := levels n
  -- Fold the interval so that each selected level has two distant preimages.
  let c : I → Fin n := fun x =>
    Function.invFun (fun i => (t i).val) (4 * min x.val (1 - x.val))
  have hinj : Function.Injective (fun i => (t i).val) :=
    fun _ _ h => ht (Subtype.ext h)
  let a : Fin n → I := fun i => ⟨(t i).val / 4, by
    constructor <;> linarith [(t i).property.1, (t i).property.2]⟩
  let b : Fin n → I := fun i => ⟨1 - (t i).val / 4, by
    constructor <;> linarith [(t i).property.1, (t i).property.2]⟩
  have ha (i) : c (a i) = i := by
    unfold c
    rw [min_eq_left (by dsimp [a]; linarith [(t i).property.2]),
      show 4 * (a i).val = (t i).val by dsimp [a]; ring]
    exact Function.leftInverse_invFun hinj i
  have hb (i) : c (b i) = i := by
    unfold c
    rw [min_eq_right (by dsimp [b]; linarith [(t i).property.2]),
      show 4 * (1 - (b i).val) = (t i).val by dsimp [b]; ring]
    exact Function.leftInverse_invFun hinj i
  refine ⟨1, n, c, zero_lt_one, hp, ⟨fun i => ⟨a i, ha i⟩, ?_⟩, ?_⟩
  · intro x y _
    change dist x.val y.val ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]
  · unfold variation
    apply lt_of_lt_of_le (b := ∑ _i : Fin n, (1 / 2 : ℝ))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [lt_of_le_of_lt (le_max_right _ _) hn]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hu, hl⟩ := bounds (fun x : I => x) {x | c x = i}
    apply le_trans _ (sub_le_sub (le_csSup hu ⟨b i, hb i, rfl⟩)
      (csInf_le hl ⟨a i, ha i, rfl⟩))
    dsimp [a, b]
    linarith [(t i).property.2]

theorem OMA.solution : type_of% @OMA.S_mo_234251_c2.main := by
  refine ⟨?_, intervalExample, ?_, ?_⟩
  · apply MonotoneOn.boundedVariationOn (C := 1)
    · exact fun _ _ _ _ h => h
    · intro x hx
      rw [abs_of_nonneg hx.1]
      exact hx.2
  · intro p q
    unfold euclid
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t, ht⟩ := levels n
  let z : I := ⟨0, le_rfl, zero_le_one⟩
  let u : I := ⟨1, zero_le_one, le_rfl⟩
  let s : Fin n → Square := fun i => (z, t i)
  -- The whole horizontal segment through a site is strictly closest to it.
  have row (c : Square → Fin n)
      (hc : ∀ p j, euclid p (s (c p)) ≤ euclid p (s j)) (x : I) (i : Fin n) :
      c (x, t i) = i := by
    have h := hc (x, t i) i
    unfold euclid at h
    rw [Real.sqrt_le_sqrt_iff (by positivity)] at h
    dsimp [s] at h
    apply ht
    apply Subtype.ext
    have he : ((t i).val - (t (c (x, t i))).val)^2 ≤ 0 := by linarith
    nlinarith
  refine ⟨s, ?_, ?_⟩
  · have hmin (p : Square) : ∃ i, ∀ j, euclid p (s i) ≤ euclid p (s j) := by
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
        (fun j => euclid p (s j)) Finset.univ_nonempty
      exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
    choose c hc using hmin
    exact ⟨c, fun _ _ h => ht (congrArg Prod.snd h),
      fun i => ⟨(z, t i), row c hc z i⟩, hc⟩
  · intro c hc
    unfold variation
    trans ∑ _i : Fin n, (1 : ℝ)
    · apply Finset.sum_congr rfl
      intro i _
      let A := (fun p : Square => p.1.val) '' {p | c p = i}
      have h0 : (0 : ℝ) ∈ A := ⟨(z, t i), row c hc.2.2 z i, rfl⟩
      have h1 : (1 : ℝ) ∈ A := ⟨(u, t i), row c hc.2.2 u i, rfl⟩
      obtain ⟨hu, hl⟩ := bounds (fun p : Square => p.1) {p | c p = i}
      have hsup : sSup A = 1 := by
        refine le_antisymm (csSup_le ⟨1, h1⟩ ?_) (le_csSup hu h1)
        rintro _ ⟨p, _, rfl⟩
        exact p.1.property.2
      have hinf : sInf A = 0 := by
        refine le_antisymm (csInf_le hl h0) (le_csInf ⟨0, h0⟩ ?_)
        rintro _ ⟨p, _, rfl⟩
        exact p.1.property.1
      change sSup A - sInf A = 1
      rw [hsup, hinf, sub_zero]
    · simp
