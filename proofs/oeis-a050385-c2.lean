import OMAStatements.S_oeis_a050385_c2

namespace OMA.S_oeis_a050385_c2

private instance instDecidableResidueClassMem (c : ResidueClass) (x : ℤ) :
    Decidable (c.mem x) :=
  inferInstanceAs (Decidable (x % (c.m : ℤ) = (c.r : ℤ)))

/-! ### Part 1: Exact covering systems satisfy the Egyptian fraction identity and are finite -/

private lemma residueClass_mem_iff (c : ResidueClass) (x : ℤ) :
    c.mem x ↔ ∃ q : ℤ, x = q * (c.m : ℤ) + (c.r : ℤ) := by
  unfold ResidueClass.mem
  constructor
  · intro h
    refine ⟨x / (c.m : ℤ), ?_⟩
    have hdiv := Int.mul_ediv_add_emod x (c.m : ℤ)
    linarith
  · rintro ⟨q, rfl⟩
    have hr0 : (0 : ℤ) ≤ (c.r : ℤ) := Int.natCast_nonneg c.r
    have hrm : (c.r : ℤ) < (c.m : ℤ) := Int.ofNat_lt.mpr c.hr
    rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, Int.emod_eq_of_lt hr0 hrm]

private lemma card_filter_mem_range (c : ResidueClass) (L : ℕ) (hdvd : c.m ∣ L) :
    ((Finset.range L).filter fun x : ℕ => c.mem (x : ℤ)).card = L / c.m := by
  rcases hdvd with ⟨q, rfl⟩
  have hbij : ((Finset.range (c.m * q)).filter fun x : ℕ => c.mem (x : ℤ)) =
      (Finset.range q).image (fun k => k * c.m + c.r) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hmod⟩
      unfold ResidueClass.mem at hmod
      have hmod' : x % c.m = c.r := by exact_mod_cast hmod
      refine ⟨x / c.m, Finset.mem_range.mpr ?_, ?_⟩
      · have hmul : c.m * (x / c.m) ≤ x := Nat.mul_div_le x c.m
        have hlt : c.m * (x / c.m) < c.m * q := lt_of_le_of_lt hmul hx
        exact Nat.lt_of_mul_lt_mul_left hlt
      · have := Nat.div_add_mod x c.m
        rw [hmod'] at this
        linarith
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine ⟨?_, ?_⟩
      · have h1 : k + 1 ≤ q := hk
        have h2 : (k + 1) * c.m ≤ q * c.m := Nat.mul_le_mul_right c.m h1
        have h3 : k * c.m + c.r < (k + 1) * c.m := by
          have := c.hr; nlinarith
        nlinarith
      · unfold ResidueClass.mem
        have hmod : (k * c.m + c.r) % c.m = c.r := by
          simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt c.hr]
        exact_mod_cast hmod
  rw [hbij, Finset.card_image_of_injective]
  · simp [Nat.mul_div_cancel_left q c.hm]
  · intro a b hab
    dsimp only at hab
    have hcm : 0 < c.m := c.hm
    have : a * c.m = b * c.m := by omega
    exact Nat.eq_of_mul_eq_mul_right hcm this

private lemma exactCovering_sum_inv_eq_one {S : Finset ResidueClass} (hS : IsExactCovering S) :
    ∑ c ∈ S, (1 : ℚ) / (c.m : ℚ) = 1 := by
  let L : ℕ := S.lcm fun c => c.m
  have hLpos : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨c, _, hcm⟩
    exact absurd hcm (Nat.ne_of_gt c.hm)
  have hpart : (Finset.range L).card =
      ∑ c ∈ S, ((Finset.range L).filter fun x : ℕ => c.mem (x : ℤ)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx
        rcases hS (x : ℤ) with ⟨c, ⟨hcS, hcx⟩, _⟩
        exact ⟨c, hcS, hx, hcx⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    · intro c₁ hc₁ c₂ hc₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      rcases hS (x : ℤ) with ⟨c, _, huniq⟩
      have h1 := huniq c₁ ⟨hc₁, hx₁.2⟩
      have h2 := huniq c₂ ⟨hc₂, hx₂.2⟩
      exact hne (h1.trans h2.symm)
  have hsum_nat : L = ∑ c ∈ S, L / c.m := by
    calc L = (Finset.range L).card := (Finset.card_range L).symm
      _ = ∑ c ∈ S, ((Finset.range L).filter fun x : ℕ => c.mem (x : ℤ)).card := hpart
      _ = ∑ c ∈ S, L / c.m := Finset.sum_congr rfl fun c hc =>
            card_filter_mem_range c L (Finset.dvd_lcm hc)
  have hLq : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hLpos)
  have hsum_q : (L : ℚ) = ∑ c ∈ S, (L : ℚ) / (c.m : ℚ) := by
    calc (L : ℚ) = ∑ c ∈ S, ((L / c.m : ℕ) : ℚ) := by exact_mod_cast hsum_nat
      _ = ∑ c ∈ S, (L : ℚ) / (c.m : ℚ) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hdvd : c.m ∣ L := Finset.dvd_lcm hc
        have hcmq : (c.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt c.hm)
        exact Nat.cast_div hdvd hcmq
  have h2 : (L : ℚ) = (L : ℚ) * ∑ c ∈ S, (1 : ℚ) / (c.m : ℚ) := by
    calc (L : ℚ) = ∑ c ∈ S, (L : ℚ) / (c.m : ℚ) := hsum_q
      _ = ∑ c ∈ S, (L : ℚ) * ((1 : ℚ) / (c.m : ℚ)) :=
        Finset.sum_congr rfl fun c _ => by ring
      _ = (L : ℚ) * ∑ c ∈ S, (1 : ℚ) / (c.m : ℚ) := by rw [Finset.mul_sum]
  have h3 : (L : ℚ) * (∑ c ∈ S, (1 : ℚ) / (c.m : ℚ)) = (L : ℚ) * 1 := by linarith
  exact mul_left_cancel₀ hLq h3

private def invSum (l : List ℕ) : ℚ :=
  (l.map fun m : ℕ => (1 : ℚ) / (m : ℚ)).sum

private lemma invSum_nil : invSum [] = 0 := rfl

private lemma invSum_cons (a : ℕ) (l : List ℕ) :
    invSum (a :: l) = (1 : ℚ) / (a : ℚ) + invSum l := rfl

private lemma invSum_append (l₁ l₂ : List ℕ) :
    invSum (l₁ ++ l₂) = invSum l₁ + invSum l₂ := by
  simp [invSum]

private lemma invSum_nonneg (l : List ℕ) : 0 ≤ invSum l := by
  induction l with
  | nil => simp [invSum_nil]
  | cons a l ih =>
    rw [invSum_cons]
    have ha : (0 : ℚ) ≤ (1 : ℚ) / (a : ℚ) := by positivity
    linarith

private lemma egyptian_bound :
    ∀ (k : ℕ) (q : ℚ), 0 < q →
      ∃ B : ℕ, ∀ (l : List ℕ), l.length = k → (∀ m ∈ l, 0 < m) →
        invSum l = q → ∀ m ∈ l, m ≤ B := by
  intro k
  induction k with
  | zero =>
    intro q hq
    refine ⟨0, ?_⟩
    intro l hl _ hsum
    have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    rw [invSum_nil] at hsum
    linarith
  | succ k ih =>
    intro q hq
    let M : ℕ := Nat.floor ((k + 1 : ℚ) / q)
    have hbound_each : ∀ a ∈ Finset.Icc 1 M,
        ∃ B : ℕ, ∀ (l : List ℕ), l.length = k → (∀ m ∈ l, 0 < m) →
          invSum l = q - (1 : ℚ) / (a : ℚ) → ∀ m ∈ l, m ≤ B := by
      intro a _
      by_cases hpos : 0 < q - (1 : ℚ) / (a : ℚ)
      · exact ih (q - (1 : ℚ) / (a : ℚ)) hpos
      · refine ⟨0, ?_⟩
        intro l hl hposl hsum
        by_cases hk0 : k = 0
        · subst hk0
          have : l = [] := List.eq_nil_of_length_eq_zero hl
          subst this; intro m hm; simp at hm
        · have hne : l ≠ [] := by intro h; subst h; simp at hl; exact hk0 hl.symm
          rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, rfl⟩
          have hhd0 : (0 : ℚ) < (hd : ℚ) := by exact_mod_cast hposl hd (by simp)
          have hhd : (0 : ℚ) < (1 : ℚ) / (hd : ℚ) := one_div_pos.mpr hhd0
          have htl : 0 ≤ invSum tl := invSum_nonneg tl
          rw [invSum_cons] at hsum
          linarith
    choose f hf using hbound_each
    let B : ℕ := max M ((Finset.Icc 1 M).attach.sup fun a => f a.1 a.2)
    refine ⟨B, ?_⟩
    intro l hl hposl hsum
    have hne : l ≠ [] := by intro h; subst h; simp at hl
    let a : ℕ := l.foldr min (l.head hne)
    have ha_mem : a ∈ l := by
      have hfold : ∀ (xs : List ℕ) (init : ℕ), init ∈ l → (∀ x ∈ xs, x ∈ l) →
          xs.foldr min init ∈ l := by
        intro xs init hinit hxs
        induction xs with
        | nil => exact hinit
        | cons x xs ihxs =>
          simp only [List.foldr_cons]
          rcases min_cases x (xs.foldr min init) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact hxs x (by simp)
          · rw [h]; exact ihxs (fun y hy => hxs y (by simp [hy]))
      exact hfold l (l.head hne) (List.head_mem hne) (fun _ h => h)
    have ha_le : ∀ m ∈ l, a ≤ m := by
      have hfold : ∀ (xs : List ℕ) (init : ℕ), ∀ m ∈ xs, xs.foldr min init ≤ m := by
        intro xs init
        induction xs with
        | nil => intro m hm; simp at hm
        | cons x xs ihxs =>
          intro m hm
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ihxs m hm')
      exact hfold l (l.head hne)
    have ha_pos : 0 < a := hposl a ha_mem
    have ha_le_M : a ≤ M := by
      have hinv_le : ∀ xs : List ℕ, (∀ m ∈ xs, a ≤ m) →
          invSum xs ≤ (xs.length : ℚ) * ((1 : ℚ) / (a : ℚ)) := by
        intro xs hxs
        induction xs with
        | nil => simp [invSum_nil]
        | cons x xs ihxs =>
          rw [invSum_cons, List.length_cons, Nat.cast_succ]
          have hax : a ≤ x := hxs x (by simp)
          have hinv : (1 : ℚ) / (x : ℚ) ≤ (1 : ℚ) / (a : ℚ) :=
            one_div_le_one_div_of_le (by exact_mod_cast ha_pos) (by exact_mod_cast hax)
          have iht := ihxs (fun y hy => hxs y (by simp [hy]))
          linarith
      have hle : q ≤ (k + 1 : ℚ) / (a : ℚ) := by
        have h1 := hinv_le l ha_le
        rw [hsum, hl] at h1
        have h2 : (((k + 1 : ℕ) : ℚ)) * ((1 : ℚ) / (a : ℚ)) = (k + 1 : ℚ) / (a : ℚ) := by
          push_cast; ring
        linarith
      have haq : (a : ℚ) ≤ (k + 1 : ℚ) / q := by
        have haq0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
        rw [le_div_iff₀ hq]
        rw [le_div_iff₀ haq0] at hle
        linarith
      exact Nat.le_floor haq
    have ha_icc : a ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨ha_pos, ha_le_M⟩
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem ha_mem
    let l' := l₁ ++ l₂
    have hl'_len : l'.length = k := by
      have hlen : (l₁ ++ a :: l₂).length = k + 1 := hl_eq ▸ hl
      simp only [l', List.length_append, List.length_cons] at hlen ⊢
      omega
    have hl'_pos : ∀ m ∈ l', 0 < m := fun m hm => by
      apply hposl m
      rw [hl_eq]
      simp only [l', List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    have hl'_sum : invSum l' = q - (1 : ℚ) / (a : ℚ) := by
      have hsum' : invSum (l₁ ++ a :: l₂) = q := hl_eq ▸ hsum
      rw [invSum_append, invSum_cons] at hsum'
      rw [invSum_append]
      linarith
    intro m hm
    rw [hl_eq] at hm
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with h1 | rfl | h2
    · have hmle := hf a ha_icc l' hl'_len hl'_pos hl'_sum m (List.mem_append.mpr (Or.inl h1))
      have hsup : f a ha_icc ≤ (Finset.Icc 1 M).attach.sup fun x => f x.1 x.2 :=
        Finset.le_sup (f := fun x : { x // x ∈ Finset.Icc 1 M } => f x.1 x.2)
          (Finset.mem_attach _ ⟨a, ha_icc⟩)
      exact le_trans hmle (le_trans hsup (le_max_right _ _))
    · exact le_trans ha_le_M (le_max_left _ _)
    · have hmle := hf a ha_icc l' hl'_len hl'_pos hl'_sum m (List.mem_append.mpr (Or.inr h2))
      have hsup : f a ha_icc ≤ (Finset.Icc 1 M).attach.sup fun x => f x.1 x.2 :=
        Finset.le_sup (f := fun x : { x // x ∈ Finset.Icc 1 M } => f x.1 x.2)
          (Finset.mem_attach _ ⟨a, ha_icc⟩)
      exact le_trans hmle (le_trans hsup (le_max_right _ _))

private instance finite_exactCoveringSystem (n : ℕ) : Finite (ExactCoveringSystem n) := by
  rcases egyptian_bound n 1 zero_lt_one with ⟨B, hB⟩
  let pool : Finset ResidueClass :=
    ((Finset.Icc 1 B).product (Finset.range (B + 1))).attach.filterMap
      (fun p => if h : 0 < p.1.1 ∧ p.1.2 < p.1.1 then some ⟨p.1.1, p.1.2, h.1, h.2⟩ else none)
      (by
        intro a b c ha hb
        simp only [Option.mem_def] at ha hb
        split_ifs at ha hb with h1 h2
        · injection ha with ha'; injection hb with hb'
          have h12 : (⟨a.1.1, a.1.2, h1.1, h1.2⟩ : ResidueClass) = ⟨b.1.1, b.1.2, h2.1, h2.2⟩ :=
            ha'.trans hb'.symm
          apply Subtype.ext
          ext
          · exact congrArg ResidueClass.m h12
          · exact congrArg ResidueClass.r h12)
  have hsub : ∀ S : ExactCoveringSystem n, S.1 ⊆ pool := by
    intro ⟨S, hcard, hcov⟩ c hc
    have hsum := exactCovering_sum_inv_eq_one hcov
    let l : List ℕ := S.toList.map ResidueClass.m
    have hllen : l.length = n := by simp [l, hcard]
    have hlpos : ∀ m ∈ l, 0 < m := by
      intro m hm
      rcases List.mem_map.mp hm with ⟨c', _, rfl⟩
      exact c'.hm
    have hlsum : invSum l = 1 := by
      calc invSum l = (S.toList.map fun c' : ResidueClass => (1 : ℚ) / (c'.m : ℚ)).sum := by
            simp [invSum, l, List.map_map, Function.comp_def]
        _ = ∑ c' ∈ S, (1 : ℚ) / (c'.m : ℚ) := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        _ = 1 := hsum
    have hcm_le : c.m ≤ B :=
      hB l hllen hlpos hlsum c.m (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)
    dsimp only [pool]
    rw [Finset.mem_filterMap]
    have hmem_prod : (c.m, c.r) ∈ (Finset.Icc 1 B).product (Finset.range (B + 1)) :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨c.hm, hcm_le⟩,
        Finset.mem_range.mpr (lt_of_lt_of_le c.hr (Nat.le_succ_of_le hcm_le))⟩
    refine ⟨⟨(c.m, c.r), hmem_prod⟩, Finset.mem_attach _ _, ?_⟩
    exact dif_pos ⟨c.hm, c.hr⟩
  have hinj : Function.Injective (fun S : ExactCoveringSystem n =>
      (⟨S.1, Finset.mem_powerset.mpr (hsub S)⟩ : { T // T ∈ pool.powerset })) := by
    rintro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ h
    have heq : S₁ = S₂ := congrArg (Subtype.val : { T // T ∈ pool.powerset } → _) h
    subst heq; rfl
  exact Finite.of_injective _ hinj

/-! ### Part 2: Natural exact covering systems and the Splitting Invariance Lemma -/

private def liftClass (r : ℕ) (hr : 0 < r) (j : Fin r) (c : ResidueClass) : ResidueClass :=
  ⟨r * c.m, r * c.r + j.1, Nat.mul_pos hr c.hm, by
    have h1 : c.r + 1 ≤ c.m := c.hr
    have h2 : j.1 < r := j.2
    nlinarith⟩

private def liftSystem (r : ℕ) (hr : 0 < r) (T : Fin r → Finset ResidueClass) :
    Finset ResidueClass :=
  Finset.univ.biUnion fun j => (T j).image (liftClass r hr j)

private inductive IsNatural : Finset ResidueClass → Prop
  | base : IsNatural {⟨1, 0, zero_lt_one, zero_lt_one⟩}
  | split (r : ℕ) (hr : 2 ≤ r) (T : Fin r → Finset ResidueClass)
      (hT : ∀ j : Fin r, IsNatural (T j)) :
      IsNatural (liftSystem r (by omega) T)

private lemma liftClass_inj (r : ℕ) (hr : 0 < r) :
    Function.Injective (fun p : Fin r × ResidueClass => liftClass r hr p.1 p.2) := by
  rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h
  have hm : r * c₁.m = r * c₂.m := congrArg ResidueClass.m h
  have hrm : c₁.m = c₂.m := Nat.eq_of_mul_eq_mul_left hr hm
  have hrem : r * c₁.r + j₁.1 = r * c₂.r + j₂.1 := congrArg ResidueClass.r h
  have hj : j₁.1 = j₂.1 := by
    have h1 := congrArg (· % r) hrem
    simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at h1
    exact h1
  have hcr : c₁.r = c₂.r := by
    have : r * c₁.r = r * c₂.r := by omega
    exact Nat.eq_of_mul_eq_mul_left hr this
  have hj' : j₁ = j₂ := Fin.ext hj
  have hc' : c₁ = c₂ := by cases c₁; cases c₂; simp_all
  exact Prod.ext hj' hc'

private lemma liftClass_mem_iff (r : ℕ) (hr : 0 < r) (j : Fin r) (c : ResidueClass) (x : ℤ) :
    (liftClass r hr j c).mem x ↔ x % (r : ℤ) = (j.1 : ℤ) ∧ c.mem (x / (r : ℤ)) := by
  rw [residueClass_mem_iff, residueClass_mem_iff]
  have hr0 : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
  have hj0 : (0 : ℤ) ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
  have hjr : (j.1 : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr j.2
  constructor
  · rintro ⟨q, rfl⟩
    dsimp only [liftClass]
    have hx : q * ((r * c.m : ℕ) : ℤ) + ((r * c.r + j.1 : ℕ) : ℤ) =
        (r : ℤ) * (q * (c.m : ℤ) + (c.r : ℤ)) + (j.1 : ℤ) := by push_cast; ring
    rw [hx]
    refine ⟨?_, q, ?_⟩
    · rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod, Int.emod_eq_of_lt hj0 hjr]
    · rw [Int.mul_add_ediv_left _ _ (ne_of_gt hr0), Int.ediv_eq_zero_of_lt hj0 hjr, add_zero]
  · rintro ⟨hmod, q, hq⟩
    refine ⟨q, ?_⟩
    have hdiv := Int.mul_ediv_add_emod x (r : ℤ)
    rw [hmod, hq] at hdiv
    push_cast [liftClass]
    linarith

private lemma liftSystem_card (r : ℕ) (hr : 0 < r) (T : Fin r → Finset ResidueClass) :
    (liftSystem r hr T).card = ∑ j : Fin r, (T j).card := by
  unfold liftSystem
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.card_image_of_injective _ fun c₁ c₂ h =>
      congrArg Prod.snd (liftClass_inj r hr (a₁ := (j, c₁)) (a₂ := (j, c₂)) h)
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨c₂, _, h2⟩
    exact hne (congrArg Prod.fst (liftClass_inj r hr (a₁ := (j₁, c₁)) (a₂ := (j₂, c₂)) h2.symm))

private lemma liftSystem_isExactCovering (r : ℕ) (hr : 0 < r)
    (T : Fin r → Finset ResidueClass) (hT : ∀ j, IsExactCovering (T j)) :
    IsExactCovering (liftSystem r hr T) := by
  intro x
  have hr0 : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
  have hmod_nn : 0 ≤ x % (r : ℤ) := Int.emod_nonneg x (ne_of_gt hr0)
  have hmod_lt : x % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos x hr0
  let j₀ : Fin r := ⟨(x % (r : ℤ)).toNat, by omega⟩
  have hj₀ : (j₀.1 : ℤ) = x % (r : ℤ) := Int.toNat_of_nonneg hmod_nn
  rcases hT j₀ (x / (r : ℤ)) with ⟨c₀, ⟨hc₀T, hc₀mem⟩, hc₀uniq⟩
  refine ⟨liftClass r hr j₀ c₀, ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, Finset.mem_image.mpr ⟨c₀, hc₀T, rfl⟩⟩
  · rw [liftClass_mem_iff]; exact ⟨hj₀.symm, hc₀mem⟩
  · rintro c ⟨hcS, hcx⟩
    rcases Finset.mem_biUnion.mp hcS with ⟨j, _, hcj⟩
    rcases Finset.mem_image.mp hcj with ⟨c', hc'T, rfl⟩
    rw [liftClass_mem_iff] at hcx
    have hj_eq : j = j₀ := by
      apply Fin.ext
      have : (j.1 : ℤ) = (j₀.1 : ℤ) := by linarith [hcx.1, hj₀]
      exact_mod_cast this
    subst hj_eq
    have hc_eq : c' = c₀ := hc₀uniq c' ⟨hc'T, hcx.2⟩
    rw [hc_eq]

private lemma isNatural_isExactCovering {S : Finset ResidueClass} (hS : IsNatural S) :
    IsExactCovering S := by
  induction hS with
  | base =>
    intro x
    refine ⟨⟨1, 0, zero_lt_one, zero_lt_one⟩, ⟨by simp, by simp [ResidueClass.mem]⟩, ?_⟩
    rintro c ⟨hc, _⟩
    exact Finset.mem_singleton.mp hc
  | split r hr T _ ih =>
    exact liftSystem_isExactCovering r (by omega) T ih

private lemma isNatural_card_pos {S : Finset ResidueClass} (hS : IsNatural S) : 0 < S.card := by
  induction hS with
  | base => simp
  | split r hr T _ ih =>
    rw [liftSystem_card]
    let j0 : Fin r := ⟨0, by omega⟩
    exact lt_of_lt_of_le (ih j0)
      (Finset.single_le_sum (f := fun j => (T j).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))

private lemma isNatural_card_eq_one_iff {S : Finset ResidueClass} (hS : IsNatural S) :
    S.card = 1 ↔ S = {⟨1, 0, zero_lt_one, zero_lt_one⟩} := by
  constructor
  · intro hcard
    cases hS with
    | base => rfl
    | split r hr T hT =>
      rw [liftSystem_card] at hcard
      have hge : r ≤ ∑ j : Fin r, (T j).card := by
        calc r = ∑ _j : Fin r, 1 := by simp
          _ ≤ ∑ j : Fin r, (T j).card :=
            Finset.sum_le_sum fun j _ => isNatural_card_pos (hT j)
      omega
  · rintro rfl; simp

private lemma isNatural_dvd_of_card_gt_one {S : Finset ResidueClass} (hS : IsNatural S)
    (hcard : 1 < S.card) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ c ∈ S, r ∣ c.m := by
  cases hS with
  | base => simp at hcard
  | split r hr T _ =>
    refine ⟨r, hr, ?_⟩
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
    rcases Finset.mem_image.mp hcj with ⟨c', _, rfl⟩
    exact dvd_mul_right r c'.m

/-- Restriction of a system `S` (whose moduli are all divisible by `k > 0`) to residue `j mod k`. -/
private def restrictSystem (k : ℕ) (hk : 0 < k) (j : Fin k) (S : Finset ResidueClass) :
    Finset ResidueClass :=
  S.filterMap
    (fun c =>
      if h : k ∣ c.m ∧ c.r % k = j.1 then
        some ⟨c.m / k, c.r / k, Nat.div_pos (Nat.le_of_dvd c.hm h.1) hk,
          Nat.div_lt_div_of_lt_of_dvd h.1 c.hr⟩
      else none)
    (by
      intro c₁ c₂ c h₁ h₂
      simp only [Option.mem_def] at h₁ h₂
      split_ifs at h₁ h₂ with hc₁ hc₂
      · injection h₁ with h₁'; injection h₂ with h₂'
        have heq : (⟨c₁.m / k, c₁.r / k, _, _⟩ : ResidueClass) = ⟨c₂.m / k, c₂.r / k, _, _⟩ :=
          h₁'.trans h₂'.symm
        have hmdiv : c₁.m / k = c₂.m / k := congrArg ResidueClass.m heq
        have hrdiv : c₁.r / k = c₂.r / k := congrArg ResidueClass.r heq
        have hm : c₁.m = c₂.m := by
          rw [← Nat.mul_div_cancel' hc₁.1, ← Nat.mul_div_cancel' hc₂.1, hmdiv]
        have hr : c₁.r = c₂.r := by
          have e1 := Nat.div_add_mod c₁.r k
          have e2 := Nat.div_add_mod c₂.r k
          rw [hc₁.2] at e1; rw [hc₂.2] at e2; rw [hrdiv] at e1
          linarith
        cases c₁; cases c₂; simp_all)

private lemma mem_restrictSystem_iff (k : ℕ) (hk : 0 < k) (j : Fin k)
    (S : Finset ResidueClass) (c : ResidueClass) :
    c ∈ restrictSystem k hk j S ↔ liftClass k hk j c ∈ S := by
  unfold restrictSystem
  simp only [Finset.mem_filterMap]
  constructor
  · rintro ⟨c', hc'S, hsome⟩
    split_ifs at hsome with h
    injection hsome with h'
    have hm : c'.m / k = c.m := congrArg ResidueClass.m h'
    have hr : c'.r / k = c.r := congrArg ResidueClass.r h'
    have heq : liftClass k hk j c = c' := by
      cases c' with | mk m' r' hm' hr' =>
      cases c with | mk m r hmc hrc =>
      simp only [liftClass, ResidueClass.mk.injEq] at hm hr h ⊢
      refine ⟨?_, ?_⟩
      · rw [← hm, Nat.mul_div_cancel' h.1]
      · have e := Nat.div_add_mod r' k
        rw [h.2, hr] at e
        exact e
    rwa [heq]
  · intro hmem
    refine ⟨liftClass k hk j c, hmem, ?_⟩
    have hdvd : k ∣ (liftClass k hk j c).m := dvd_mul_right k c.m
    have hmod : (liftClass k hk j c).r % k = j.1 := by
      simp [liftClass, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt j.2]
    rw [dif_pos ⟨hdvd, hmod⟩]
    congr 1
    cases c with | mk m r hmc hrc =>
    simp only [liftClass, ResidueClass.mk.injEq]
    exact ⟨Nat.mul_div_cancel_left m hk, by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]⟩

private lemma liftSystem_restrictSystem (k : ℕ) (hk : 0 < k) (S : Finset ResidueClass)
    (hdvd : ∀ c ∈ S, k ∣ c.m) :
    liftSystem k hk (fun j => restrictSystem k hk j S) = S := by
  ext c
  simp only [liftSystem, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    mem_restrictSystem_iff]
  constructor
  · rintro ⟨j, c', hc', rfl⟩
    exact hc'
  · intro hcS
    let j : Fin k := ⟨c.r % k, Nat.mod_lt _ hk⟩
    let c' : ResidueClass :=
      ⟨c.m / k, c.r / k, Nat.div_pos (Nat.le_of_dvd c.hm (hdvd c hcS)) hk,
        Nat.div_lt_div_of_lt_of_dvd (hdvd c hcS) c.hr⟩
    have heq : liftClass k hk j c' = c := by
      cases c with | mk m r hmc hrc =>
      simp only [liftClass, c', j, ResidueClass.mk.injEq]
      exact ⟨Nat.mul_div_cancel' (hdvd _ hcS), Nat.div_add_mod r k⟩
    exact ⟨j, c', by rwa [heq], heq⟩

private lemma restrictSystem_liftSystem (k : ℕ) (hk : 0 < k) (T : Fin k → Finset ResidueClass)
    (j : Fin k) :
    restrictSystem k hk j (liftSystem k hk T) = T j := by
  ext c
  rw [mem_restrictSystem_iff]
  simp only [liftSystem, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j', c', hc', heq⟩
    have hp := liftClass_inj k hk (a₁ := (j', c')) (a₂ := (j, c)) heq
    have hj : j' = j := congrArg Prod.fst hp
    have hc : c' = c := congrArg Prod.snd hp
    subst hj; subst hc; exact hc'
  · intro hc
    exact ⟨j, c, hc, rfl⟩

private lemma restrictSystem_prime_isNatural {S : Finset ResidueClass} (hS : IsNatural S) :
    ∀ (p : ℕ) (hp : Nat.Prime p), (∀ c ∈ S, p ∣ c.m) →
      ∀ j : Fin p, IsNatural (restrictSystem p hp.pos j S) := by
  induction hS with
  | base =>
    intro p hp hdvd
    have h1 : p ∣ 1 := hdvd ⟨1, 0, zero_lt_one, zero_lt_one⟩ (by simp)
    exact absurd (Nat.dvd_one.mp h1) hp.ne_one
  | split r hr T hT ih =>
    intro p hp hdvd j
    by_cases hpr : p ∣ r
    · rcases hpr with ⟨r', rfl⟩
      have hr'pos : 0 < r' := by
        by_contra h0
        have : r' = 0 := by omega
        subst this; simp at hr
      by_cases hr'1 : r' = 1
      · subst hr'1
        have heq : restrictSystem p hp.pos j (liftSystem (p * 1) (by omega) T) =
            T ⟨j.1, by omega⟩ := by
          ext c
          rw [mem_restrictSystem_iff]
          simp only [liftSystem, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨j', c', hc', hlift⟩
            have hm : p * 1 * c'.m = p * c.m := congrArg ResidueClass.m hlift
            have hcm : c'.m = c.m := by
              have : p * c'.m = p * c.m := by linarith
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            have hrem : p * 1 * c'.r + j'.1 = p * c.r + j.1 := congrArg ResidueClass.r hlift
            have hj' : j'.1 = j.1 := by
              have hmod := congrArg (· % p) hrem
              have hj'lt : j'.1 < p := by have := j'.2; omega
              simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hj'lt, Nat.mod_eq_of_lt j.2] at hmod
              exact hmod
            have hcr : c'.r = c.r := by
              have : p * c'.r = p * c.r := by linarith
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            have hc_eq : c' = c := by cases c'; cases c; simp_all
            have hj_eq : j' = ⟨j.1, by omega⟩ := Fin.ext hj'
            rw [hc_eq, hj_eq] at hc'
            exact hc'
          · intro hc
            refine ⟨⟨j.1, by omega⟩, c, hc, ?_⟩
            cases c; simp [liftClass]
        rw [heq]
        exact hT ⟨j.1, by omega⟩
      · have hr'2 : 2 ≤ r' := by omega
        let T' : Fin r' → Finset ResidueClass := fun b =>
          T ⟨p * b.1 + j.1, by have := b.2; have := j.2; nlinarith⟩
        have heq : restrictSystem p hp.pos j (liftSystem (p * r') (by omega) T) =
            liftSystem r' hr'pos T' := by
          ext c
          rw [mem_restrictSystem_iff]
          simp only [liftSystem, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, T']
          constructor
          · rintro ⟨a, c', hc', hlift⟩
            have hm : p * r' * c'.m = p * c.m := congrArg ResidueClass.m hlift
            have hcm : r' * c'.m = c.m := by
              have : p * (r' * c'.m) = p * c.m := by linarith [mul_assoc p r' c'.m]
              exact Nat.eq_of_mul_eq_mul_left hp.pos this
            have hrem : p * r' * c'.r + a.1 = p * c.r + j.1 := congrArg ResidueClass.r hlift
            have hamod : a.1 % p = j.1 := by
              have hmod := congrArg (· % p) hrem
              have hmul : p * r' * c'.r % p = 0 := by
                rw [mul_assoc]; exact Nat.mul_mod_right p _
              simp [Nat.add_mod, hmul, Nat.mul_mod_right, Nat.mod_eq_of_lt j.2] at hmod
              exact hmod
            let b : Fin r' := ⟨a.1 / p, Nat.div_lt_of_lt_mul a.2⟩
            have ha_eq : a = ⟨p * b.1 + j.1, by have := b.2; have := j.2; nlinarith⟩ := by
              apply Fin.ext
              have := Nat.div_add_mod a.1 p
              rw [hamod] at this
              exact this.symm
            have hcr : r' * c'.r + b.1 = c.r := by
              have hadiv : p * b.1 + j.1 = a.1 := by
                have := Nat.div_add_mod a.1 p; rw [hamod] at this; exact this
              have h1 : p * (r' * c'.r + b.1) + j.1 = p * c.r + j.1 := by
                calc p * (r' * c'.r + b.1) + j.1 = p * r' * c'.r + (p * b.1 + j.1) := by ring
                  _ = p * r' * c'.r + a.1 := by rw [hadiv]
                  _ = p * c.r + j.1 := hrem
              have h2 : p * (r' * c'.r + b.1) = p * c.r := by omega
              exact Nat.eq_of_mul_eq_mul_left hp.pos h2
            refine ⟨b, c', by rwa [← ha_eq], ?_⟩
            cases c; cases c'
            simp only [liftClass, ResidueClass.mk.injEq] at hcm hcr ⊢
            exact ⟨hcm, hcr⟩
          · rintro ⟨b, c', hc', rfl⟩
            refine ⟨⟨p * b.1 + j.1, by have := b.2; have := j.2; nlinarith⟩, c', hc', ?_⟩
            cases c'
            simp only [liftClass, ResidueClass.mk.injEq]
            exact ⟨by ring, by ring⟩
        rw [heq]
        exact IsNatural.split r' hr'2 T' (fun b => hT _)
    · -- Case 2: p does not divide r
      have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hpr
      have hT_dvd : ∀ (a : Fin r) (c : ResidueClass), c ∈ T a → p ∣ c.m := by
        intro a c hc
        have hmem : liftClass r (by omega) a c ∈ liftSystem r (by omega) T :=
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
        have hmul : p ∣ r * c.m := hdvd _ hmem
        exact hcop.dvd_of_dvd_mul_left hmul
      let aOf (s : Fin r) : Fin r := ⟨(p * s.1 + j.1) % r, Nat.mod_lt _ (by omega)⟩
      let bOf (s : Fin r) : Fin p := ⟨(p * s.1 + j.1) / r, by
        have h1 : p * s.1 + j.1 < r * p := by
          have hs := s.2; have hj := j.2; nlinarith
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      have hab_eq : ∀ s : Fin r, r * (bOf s).1 + (aOf s).1 = p * s.1 + j.1 := fun s =>
        Nat.div_add_mod (p * s.1 + j.1) r
      let T' : Fin r → Finset ResidueClass := fun s =>
        restrictSystem p hp.pos (bOf s) (T (aOf s))
      have heq : restrictSystem p hp.pos j (liftSystem r (by omega) T) =
          liftSystem r (by omega) T' := by
        ext c
        rw [mem_restrictSystem_iff]
        simp only [liftSystem, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, T',
          mem_restrictSystem_iff]
        constructor
        · rintro ⟨a, c', hc', hlift⟩
          have hm : r * c'.m = p * c.m := congrArg ResidueClass.m hlift
          have hpcm' : p ∣ c'.m := hT_dvd a c' hc'
          have hcm_eq : r * (c'.m / p) = c.m := by
            have h1 : p * (r * (c'.m / p)) = p * c.m := by
              calc p * (r * (c'.m / p)) = r * (p * (c'.m / p)) := by ring
                _ = r * c'.m := by rw [Nat.mul_div_cancel' hpcm']
                _ = p * c.m := hm
            exact Nat.eq_of_mul_eq_mul_left hp.pos h1
          have hrem : r * c'.r + a.1 = p * c.r + j.1 := congrArg ResidueClass.r hlift
          let s : Fin r := ⟨c.r % r, Nat.mod_lt _ (by omega)⟩
          let q : ℕ := c.r / r
          have hq_lt : q < c'.m / p := by
            have h1 : r * q ≤ c.r := Nat.mul_div_le c.r r
            have h2 : c.r < r * (c'.m / p) := by rw [hcm_eq]; exact c.hr
            exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
          have hkey : r * c'.r + a.1 = r * (p * q + (bOf s).1) + (aOf s).1 := by
            have hcr_div : r * q + s.1 = c.r := Nat.div_add_mod c.r r
            calc r * c'.r + a.1 = p * c.r + j.1 := hrem
              _ = p * (r * q + s.1) + j.1 := by rw [hcr_div]
              _ = r * (p * q) + (p * s.1 + j.1) := by ring
              _ = r * (p * q) + (r * (bOf s).1 + (aOf s).1) := by rw [hab_eq s]
              _ = r * (p * q + (bOf s).1) + (aOf s).1 := by ring
          have ha_eq : a = aOf s := by
            apply Fin.ext
            have hmod := congrArg (· % r) hkey
            simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt a.2,
              Nat.mod_eq_of_lt (aOf s).2] at hmod
            exact hmod
          let d : ResidueClass := ⟨c'.m / p, q, Nat.div_pos (Nat.le_of_dvd c'.hm hpcm') hp.pos, hq_lt⟩
          have hd_liftp : liftClass p hp.pos (bOf s) d = c' := by
            have hcr' : p * q + (bOf s).1 = c'.r := by
              have ha1 : a.1 = (aOf s).1 := congrArg Fin.val ha_eq
              have : r * (p * q + (bOf s).1) = r * c'.r := by omega
              exact Nat.eq_of_mul_eq_mul_left (by omega) this
            cases c'
            simp only [liftClass, d, ResidueClass.mk.injEq] at hcr' ⊢
            exact ⟨Nat.mul_div_cancel' hpcm', hcr'⟩
          have hd_liftr : liftClass r (by omega) s d = c := by
            cases c with | mk cm cr hcm hcr =>
            simp only [liftClass, d, s, q, ResidueClass.mk.injEq] at hcm_eq ⊢
            exact ⟨hcm_eq, Nat.div_add_mod cr r⟩
          refine ⟨s, d, ?_, hd_liftr⟩
          rw [hd_liftp, ← ha_eq]
          exact hc'
        · rintro ⟨s, d, hd, rfl⟩
          refine ⟨aOf s, liftClass p hp.pos (bOf s) d, hd, ?_⟩
          cases d
          simp only [liftClass, ResidueClass.mk.injEq]
          refine ⟨by ring, ?_⟩
          have := hab_eq s
          linarith
      rw [heq]
      exact IsNatural.split r hr T' (fun s => ih (aOf s) p hp (hT_dvd (aOf s)) (bOf s))

private lemma restrictSystem_isNatural (k : ℕ) (hk : 0 < k) :
    ∀ (S : Finset ResidueClass), IsNatural S → (∀ c ∈ S, k ∣ c.m) →
      ∀ j : Fin k, IsNatural (restrictSystem k hk j S) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hS hdvd j
    by_cases hk1 : k = 1
    · subst hk1
      have heq : restrictSystem 1 zero_lt_one j S = S := by
        ext c
        rw [mem_restrictSystem_iff]
        have hl : liftClass 1 zero_lt_one j c = c := by
          cases c; simp [liftClass]
        rw [hl]
      rw [heq]; exact hS
    · let p := k.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpk : p ∣ k := Nat.minFac_dvd k
      let k' := k / p
      have hk'_eq : p * k' = k := Nat.mul_div_cancel' hpk
      have hk'pos : 0 < k' := Nat.div_pos (Nat.le_of_dvd hk hpk) hp.pos
      have hk'lt : k' < k := Nat.div_lt_self hk hp.one_lt
      let jp : Fin p := ⟨j.1 % p, Nat.mod_lt _ hp.pos⟩
      let jk' : Fin k' := ⟨j.1 / p, by
        have : j.1 < p * k' := by rw [hk'_eq]; exact j.2
        exact Nat.div_lt_of_lt_mul this⟩
      have hS_p : IsNatural (restrictSystem p hp.pos jp S) :=
        restrictSystem_prime_isNatural hS p hp (fun c hc => dvd_trans hpk (hdvd c hc)) jp
      have hS_p_dvd : ∀ c ∈ restrictSystem p hp.pos jp S, k' ∣ c.m := by
        intro c hc
        rw [mem_restrictSystem_iff] at hc
        have h1 : p * k' ∣ p * c.m := by rw [hk'_eq]; exact hdvd _ hc
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
      have heq : restrictSystem k hk j S =
          restrictSystem k' hk'pos jk' (restrictSystem p hp.pos jp S) := by
        ext c
        rw [mem_restrictSystem_iff, mem_restrictSystem_iff, mem_restrictSystem_iff]
        have hl : liftClass p hp.pos jp (liftClass k' hk'pos jk' c) = liftClass k hk j c := by
          cases c with | mk cm cr hcm hcr =>
          simp only [liftClass, ResidueClass.mk.injEq]
          refine ⟨by rw [← mul_assoc, hk'_eq], ?_⟩
          have hjdiv : p * jk'.1 + jp.1 = j.1 := Nat.div_add_mod j.1 p
          calc p * (k' * cr + jk'.1) + jp.1 = (p * k') * cr + (p * jk'.1 + jp.1) := by ring
            _ = k * cr + j.1 := by rw [hk'_eq, hjdiv]
        rw [hl]
      rw [heq]
      exact ih k' hk'lt hk'pos (restrictSystem p hp.pos jp S) hS_p hS_p_dvd jk'

/-! ### Part 3: Generating series of natural exact covering systems satisfies M(F(x)) = x -/

private def NaturalSystem (n : ℕ) : Type :=
  { S : Finset ResidueClass // S.card = n ∧ IsNatural S }

private instance finite_naturalSystem (n : ℕ) : Finite (NaturalSystem n) := by
  have hinj : Function.Injective (fun S : NaturalSystem n =>
      (⟨S.1, S.2.1, isNatural_isExactCovering S.2.2⟩ : ExactCoveringSystem n)) := by
    rintro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ h
    have heq : S₁ = S₂ := congrArg (Subtype.val : ExactCoveringSystem n → _) h
    subst heq; rfl
  exact @Finite.of_injective _ _ (finite_exactCoveringSystem n) _ hinj

private noncomputable def natCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card (NaturalSystem n)

private noncomputable def naturalSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (natCount n : ℤ)

private lemma natCount_zero : natCount 0 = 0 := by simp [natCount]

private lemma natCount_one : natCount 1 = 1 := by
  simp only [natCount, one_ne_zero, ↓reduceIte]
  let S0 : Finset ResidueClass := {⟨1, 0, zero_lt_one, zero_lt_one⟩}
  have hequiv : NaturalSystem 1 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨S0, by simp [S0], IsNatural.base⟩
      left_inv := fun ⟨S, hcard, hnat⟩ => by
        apply Subtype.ext
        exact ((isNatural_card_eq_one_iff hnat).mp hcard).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hequiv]
  simp

private lemma coeff_naturalSeries_pow_clean (k n : ℕ) :
    PowerSeries.coeff n (naturalSeries ^ k) =
      ((Nat.card { T : Fin k → Finset ResidueClass //
        (∀ j, IsNatural (T j)) ∧ ∑ j : Fin k, (T j).card = n } : ℕ) : ℤ) := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      have huniq : Unique { T : Fin 0 → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j : Fin 0, (T j).card = 0 } :=
        ⟨⟨⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩⟩, fun ⟨T, _⟩ => by
          apply Subtype.ext; funext j; exact Fin.elim0 j⟩
      rw [Nat.card_unique]; norm_num
    · simp only [if_neg hn]
      have hemp : IsEmpty { T : Fin 0 → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j : Fin 0, (T j).card = n } :=
        ⟨fun ⟨_, _, hsum⟩ => by simp at hsum; exact hn hsum.symm⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
      norm_num
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hbij :
        { T : Fin (k + 1) → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j : Fin (k + 1), (T j).card = n } ≃
        Σ p : Finset.HasAntidiagonal.antidiagonal n,
          { T : Fin k → Finset ResidueClass // (∀ j, IsNatural (T j)) ∧ ∑ j, (T j).card = p.1.1 } ×
          NaturalSystem p.1.2 :=
      { toFun := fun ⟨T, hnat, hsum⟩ =>
          let U₁ : Fin k → Finset ResidueClass := fun j => T (Fin.castSucc j)
          let U₂ : Finset ResidueClass := T (Fin.last k)
          let a := ∑ j : Fin k, (U₁ j).card
          let b := U₂.card
          have hab : a + b = n :=
            (Fin.sum_univ_castSucc (fun j : Fin (k + 1) => (T j).card)).symm.trans hsum
          ⟨⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr hab⟩,
            ⟨U₁, fun j => hnat (Fin.castSucc j), rfl⟩,
            ⟨U₂, rfl, hnat (Fin.last k)⟩⟩
        invFun := fun ⟨⟨(a, b), hab⟩, ⟨T₁, hnat₁, hsum₁⟩, ⟨S₂, hcard₂, hnat₂⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => Finset ResidueClass) T₁ S₂,
            fun j => by
              refine Fin.lastCases ?_ ?_ j
              · simpa using hnat₂
              · intro i; simpa using hnat₁ i,
            by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              rw [hsum₁, hcard₂]
              exact Finset.HasAntidiagonal.mem_antidiagonal.mp hab⟩
        left_inv := fun ⟨T, _, _⟩ => by
          apply Subtype.ext
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨⟨(a, b), hab⟩, ⟨T₁, hnat₁, hsum₁⟩, ⟨S₂, hcard₂, hnat₂⟩⟩ => by
          dsimp only at hsum₁ hcard₂ ⊢
          subst hsum₁; subst hcard₂
          have hT1 : (fun j : Fin k => Fin.snoc (α := fun _ => Finset ResidueClass) T₁ S₂ (Fin.castSucc j)) = T₁ :=
            funext fun j => by simp
          have hS2 : Fin.snoc (α := fun _ => Finset ResidueClass) T₁ S₂ (Fin.last k) = S₂ := by
            simp
          have hsum_eq : (∑ j : Fin k, (Fin.snoc (α := fun _ => Finset ResidueClass) T₁ S₂ (Fin.castSucc j)).card) =
              ∑ j : Fin k, (T₁ j).card := by simp
          generalize_proofs pf1 pf2 pf3
          revert pf1 pf2 pf3
          rw [hT1, hS2, hsum_eq]
          intro pf1 pf2 pf3
          rfl }
    have hfin_left : ∀ m : ℕ,
        Finite { T : Fin k → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j : Fin k, (T j).card = m } := by
      intro m
      have hcard_le : ∀ (T : { T : Fin k → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j : Fin k, (T j).card = m }) (j : Fin k),
          (T.1 j).card ≤ m := fun T j =>
        calc (T.1 j).card ≤ ∑ i : Fin k, (T.1 i).card :=
              Finset.single_le_sum (f := fun i => (T.1 i).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          _ = m := T.2.2
      have hinj : Function.Injective (fun (T : { T : Fin k → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j : Fin k, (T j).card = m }) =>
          (fun j : Fin k => (⟨⟨(T.1 j).card, Nat.lt_succ_of_le (hcard_le T j)⟩,
            ⟨T.1 j, rfl, T.2.1 j⟩⟩ : Σ a : Fin (m + 1), NaturalSystem a.1))) := by
        intro T₁ T₂ h
        apply Subtype.ext
        funext j
        have hj := congrFun h j
        exact congrArg (fun x : Σ a : Fin (m + 1), NaturalSystem a.1 => x.2.1) hj
      exact Finite.of_injective _ hinj
    have : ∀ p : Finset.HasAntidiagonal.antidiagonal n,
        Finite ({ T : Fin k → Finset ResidueClass //
          (∀ j, IsNatural (T j)) ∧ ∑ j, (T j).card = p.1.1 } × NaturalSystem p.1.2) :=
      fun p => by
        have := hfin_left p.1.1
        have := finite_naturalSystem p.1.2
        infer_instance
    rw [Nat.card_congr hbij, Nat.card_sigma]
    push_cast
    rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.card_prod, Nat.cast_mul, ih p.1.1]
    congr 1
    simp only [naturalSeries, PowerSeries.coeff_mk, natCount]
    by_cases h0 : p.1.2 = 0
    · simp only [h0, ↓reduceIte]
      have hemp : IsEmpty (NaturalSystem 0) := ⟨fun ⟨S, hcard, hnat⟩ => by
        have := isNatural_card_pos hnat; omega⟩
      simp
    · simp [h0]

private lemma card_natural_dvd_eq_coeff (k n : ℕ) (hk : 0 < k) :
    (Nat.card { S : NaturalSystem n // ∀ c ∈ S.1, k ∣ c.m } : ℤ) =
      PowerSeries.coeff n (naturalSeries ^ k) := by
  rw [coeff_naturalSeries_pow_clean]
  congr 1
  have hequiv :
      { S : NaturalSystem n // ∀ c ∈ S.1, k ∣ c.m } ≃
      { T : Fin k → Finset ResidueClass // (∀ j, IsNatural (T j)) ∧ ∑ j : Fin k, (T j).card = n } :=
    { toFun := fun ⟨⟨S, hcard, hnat⟩, hdvd⟩ =>
        ⟨fun j => restrictSystem k hk j S,
          fun j => restrictSystem_isNatural k hk S hnat hdvd j,
          by
            rw [← liftSystem_card k hk, liftSystem_restrictSystem k hk S hdvd, hcard]⟩
      invFun := fun ⟨T, hnat, hsum⟩ =>
        ⟨⟨liftSystem k hk T,
          by rw [liftSystem_card, hsum],
          by
            by_cases hk1 : k = 1
            · subst hk1
              have heq : liftSystem 1 zero_lt_one T = T 0 := by
                ext c
                simp only [liftSystem, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · rintro ⟨j, c', hc', rfl⟩
                  have hj0 : j = 0 := Fin.ext (by omega)
                  subst hj0
                  have : liftClass 1 zero_lt_one 0 c' = c' := by cases c'; simp [liftClass]
                  rwa [this]
                · intro hc
                  refine ⟨0, c, hc, ?_⟩
                  cases c; simp [liftClass]
              rw [heq]; exact hnat 0
            · exact IsNatural.split k (by omega) T hnat⟩,
          fun c hc => by
            rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
            rcases Finset.mem_image.mp hcj with ⟨c', _, rfl⟩
            exact dvd_mul_right k c'.m⟩
      left_inv := fun ⟨⟨S, _, _⟩, hdvd⟩ => by
        apply Subtype.ext; apply Subtype.ext
        exact liftSystem_restrictSystem k hk S hdvd
      right_inv := fun ⟨T, _, _⟩ => by
        apply Subtype.ext; funext j
        exact restrictSystem_liftSystem k hk T j }
  exact Nat.card_congr hequiv

private lemma naturalSeries_reversion :
    ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n,
        (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (naturalSeries ^ k) =
      if n = 1 then 1 else 0 := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    simp [natCount_one, naturalSeries]
  · simp only [if_neg hn1]
    let _ : Fintype (NaturalSystem n) := Fintype.ofFinite (NaturalSystem n)
    have hD : ∀ S : NaturalSystem n,
        let D := S.1.gcd fun c => c.m
        2 ≤ D ∧ D ≤ n ∧ ∀ k : ℕ, (k ∣ D ↔ ∀ c ∈ S.1, k ∣ c.m) := by
      intro ⟨S, hcard, hnat⟩
      dsimp only
      have hcard2 : 1 < S.card := by omega
      rcases isNatural_dvd_of_card_gt_one hnat hcard2 with ⟨r, hr2, hrdvd⟩
      have hdvd_iff : ∀ k : ℕ, k ∣ (S.gcd fun c => c.m) ↔ ∀ c ∈ S, k ∣ c.m :=
        fun k => Finset.dvd_gcd_iff
      have hrD : r ∣ S.gcd fun c => c.m := (hdvd_iff r).mpr hrdvd
      have hDne : S.gcd (fun c => c.m) ≠ 0 := by
        intro h0
        have hSnon : S.Nonempty := Finset.card_pos.mp (isNatural_card_pos hnat)
        rcases hSnon with ⟨c, hc⟩
        have hcm0 : c.m = 0 := Nat.zero_dvd.mp (h0 ▸ Finset.gcd_dvd hc)
        exact absurd hcm0 (Nat.ne_of_gt c.hm)
      have hDpos : 0 < S.gcd fun c => c.m := Nat.pos_of_ne_zero hDne
      have hD2 : 2 ≤ S.gcd fun c => c.m := le_trans hr2 (Nat.le_of_dvd hDpos hrD)
      have hDle : S.gcd (fun c => c.m) ≤ n := by
        have hsum := exactCovering_sum_inv_eq_one (isNatural_isExactCovering hnat)
        have hle : ∑ c ∈ S, (1 : ℚ) / (c.m : ℚ) ≤
            ∑ _c ∈ S, (1 : ℚ) / ((S.gcd fun c => c.m : ℕ) : ℚ) := by
          apply Finset.sum_le_sum
          intro c hc
          have hDc : S.gcd (fun c => c.m) ≤ c.m := Nat.le_of_dvd c.hm (Finset.gcd_dvd hc)
          exact one_div_le_one_div_of_le (by exact_mod_cast hDpos) (by exact_mod_cast hDc)
        rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard] at hle
        have hDq : (0 : ℚ) < ((S.gcd fun c => c.m : ℕ) : ℚ) := by exact_mod_cast hDpos
        have h1 : (1 : ℚ) ≤ (n : ℚ) / ((S.gcd fun c => c.m : ℕ) : ℚ) := by
          simpa [div_eq_mul_inv] using hle
        rw [le_div_iff₀ hDq] at h1
        exact_mod_cast (by linarith : ((S.gcd fun c => c.m : ℕ) : ℚ) ≤ (n : ℚ))
      exact ⟨hD2, hDle, hdvd_iff⟩
    have hzero :
        ∑ S : NaturalSystem n,
          ∑ k ∈ (S.1.gcd fun c => c.m).divisors, (ArithmeticFunction.moebius k : ℤ) = 0 := by
      apply Finset.sum_eq_zero
      intro S _
      have hD2 : 2 ≤ S.1.gcd fun c => c.m := (hD S).1
      have hne1 : S.1.gcd (fun c => c.m) ≠ 1 := by omega
      have hmz := congrArg (fun f => f (S.1.gcd fun c => c.m)) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply] at hmz
      have h1 : (1 : ArithmeticFunction ℤ) (S.1.gcd fun c => c.m) = 0 := by
        simp [hne1]
      rw [h1] at hmz
      exact hmz
    have hswap :
        ∑ S : NaturalSystem n,
          ∑ k ∈ (S.1.gcd fun c => c.m).divisors, (ArithmeticFunction.moebius k : ℤ) =
        ∑ k ∈ Finset.Icc 1 n,
          (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (naturalSeries ^ k) := by
      have h1 :
          ∑ S : NaturalSystem n,
            ∑ k ∈ (S.1.gcd fun c => c.m).divisors, (ArithmeticFunction.moebius k : ℤ) =
          ∑ S : NaturalSystem n,
            ∑ k ∈ Finset.Icc 1 n,
              if ∀ c ∈ S.1, k ∣ c.m then (ArithmeticFunction.moebius k : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        rcases hD S with ⟨hD2, hDle, hdvd_iff⟩
        rw [hdvd_iff]
        constructor
        · rintro ⟨hk, _⟩
          have hkpos : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            subst hk0
            have hSnon : S.1.Nonempty := Finset.card_pos.mp (isNatural_card_pos S.2.2)
            rcases hSnon with ⟨c, hc⟩
            have := Nat.zero_dvd.mp (hk c hc)
            exact absurd this (Nat.ne_of_gt c.hm)
          have hkle : k ≤ n := le_trans (Nat.le_of_dvd (by omega) ((hdvd_iff k).mpr hk)) hDle
          exact ⟨⟨hkpos, hkle⟩, hk⟩
        · rintro ⟨_, hk⟩
          exact ⟨hk, by omega⟩
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
      rw [← card_natural_dvd_eq_coeff k n hkpos]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hcard_eq : (Finset.univ.filter fun S : NaturalSystem n => ∀ c ∈ S.1, k ∣ c.m).card =
          Nat.card { S : NaturalSystem n // ∀ c ∈ S.1, k ∣ c.m } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hcard_eq
    rw [← hswap, hzero]

/-! ### Part 4: Uniqueness of series reversion -/

private lemma coeff_pow_eq_zero_of_lt {P : PowerSeries ℤ} (h0 : PowerSeries.coeff 0 P = 0)
    (k m : ℕ) (h : m < k) : PowerSeries.coeff m (P ^ k) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, h0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_pow_congr_of_lt {A B : PowerSeries ℤ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hB0 : PowerSeries.coeff 0 B = 0)
    (k n : ℕ) (hk : 2 ≤ k)
    (heq : ∀ m < n, PowerSeries.coeff m A = PowerSeries.coeff m B) :
    PowerSeries.coeff n (A ^ k) = PowerSeries.coeff n (B ^ k) := by
  have hgen : ∀ (r m : ℕ), 1 ≤ r →
      (∀ i, i + r ≤ m + 1 → PowerSeries.coeff i A = PowerSeries.coeff i B) →
      PowerSeries.coeff m (A ^ r) = PowerSeries.coeff m (B ^ r) := by
    intro r
    induction r with
    | zero => intro _ hr; omega
    | succ r ih =>
      intro m _ hle
      by_cases hr0 : r = 0
      · subst hr0; rw [pow_one, pow_one]; exact hle m (by omega)
      · rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hA0, hB0, mul_zero, mul_zero]
        · by_cases hp1 : p.1 < r
          · rw [coeff_pow_eq_zero_of_lt hA0 r p.1 hp1, coeff_pow_eq_zero_of_lt hB0 r p.1 hp1,
              zero_mul, zero_mul]
          · have h1 : PowerSeries.coeff p.1 (A ^ r) = PowerSeries.coeff p.1 (B ^ r) :=
              ih p.1 (by omega) (fun i hi => hle i (by omega))
            have h2 : PowerSeries.coeff p.2 A = PowerSeries.coeff p.2 B :=
              hle p.2 (by omega)
            rw [h1, h2]
  exact hgen k n (by omega) (fun i hi => heq i (by omega))

private lemma reversion_unique {A B : PowerSeries ℤ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hB0 : PowerSeries.coeff 0 B = 0)
    (hA : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (A ^ k) =
      if n = 1 then 1 else 0)
    (hB : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (B ^ k) =
      if n = 1 then 1 else 0) :
    ∀ n : ℕ, PowerSeries.coeff n A = PowerSeries.coeff n B := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [hA0, hB0]
    · by_cases hn1 : n = 1
      · subst hn1
        have ha := hA 1 le_rfl
        have hb := hB 1 le_rfl
        simp at ha hb
        linarith
      · have hn2 : 2 ≤ n := by omega
        have ha := hA n (by omega)
        have hb := hB n (by omega)
        have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1not : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
        rw [hsplit, Finset.sum_insert h1not] at ha hb
        simp only [ArithmeticFunction.moebius_apply_one, pow_one, one_mul] at ha hb
        have hrest :
            ∑ k ∈ Finset.Icc 2 n, (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (A ^ k) =
            ∑ k ∈ Finset.Icc 2 n, (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (B ^ k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [coeff_pow_congr_of_lt hA0 hB0 k n (Finset.mem_Icc.mp hk).1 ih]
        linarith

/-! ### Part 5: Porubský-Korec non-natural exact covering system of cardinality 13 -/

private def mkRC (m r : ℕ) (hm : 0 < m := by decide) (hr : r < m := by decide) : ResidueClass :=
  ⟨m, r, hm, hr⟩

private def porubsky13 : Finset ResidueClass :=
  { mkRC 6 0, mkRC 6 4,
    mkRC 10 1, mkRC 10 3, mkRC 10 5, mkRC 10 9,
    mkRC 15 2,
    mkRC 30 7, mkRC 30 8, mkRC 30 14, mkRC 30 20, mkRC 30 26, mkRC 30 27 }

private lemma porubsky13_card : porubsky13.card = 13 := by decide

private lemma porubsky13_isExactCovering : IsExactCovering porubsky13 := by
  intro x
  have hmem_mod : ∀ c ∈ porubsky13, c.mem x ↔ c.mem (x % 30) := by
    intro c hc
    have hdvd : (c.m : ℤ) ∣ 30 := by
      revert hc
      simp only [porubsky13, mkRC, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num
    unfold ResidueClass.mem
    rw [Int.emod_emod_of_dvd x hdvd]
  have hr_nn : 0 ≤ x % 30 := Int.emod_nonneg x (by norm_num)
  have hr_lt : x % 30 < 30 := Int.emod_lt_of_pos x (by norm_num)
  let t : Fin 30 := ⟨(x % 30).toNat, by omega⟩
  have ht : (t.1 : ℤ) = x % 30 := Int.toNat_of_nonneg hr_nn
  have hfin : ∀ u : Fin 30, ∃! c ∈ porubsky13, c.mem (u.1 : ℤ) := by
    intro u
    have hcard1 : (porubsky13.filter fun c => c.mem (u.1 : ℤ)).card = 1 := by
      fin_cases u <;> decide
    rcases Finset.card_eq_one.mp hcard1 with ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · have hmem : c ∈ porubsky13.filter (fun c => c.mem (u.1 : ℤ)) := by
        rw [hc]; simp
      exact Finset.mem_filter.mp hmem
    · intro c' ⟨hc'S, hc'm⟩
      have hmem : c' ∈ porubsky13.filter (fun c => c.mem (u.1 : ℤ)) :=
        Finset.mem_filter.mpr ⟨hc'S, hc'm⟩
      rw [hc] at hmem
      exact Finset.mem_singleton.mp hmem
  rcases hfin t with ⟨c, ⟨hcS, hcm⟩, huniq⟩
  refine ⟨c, ⟨hcS, (hmem_mod c hcS).mpr (ht ▸ hcm)⟩, ?_⟩
  intro c' ⟨hc'S, hc'm⟩
  exact huniq c' ⟨hc'S, ht.symm ▸ (hmem_mod c' hc'S).mp hc'm⟩

private lemma porubsky13_not_natural : ¬ IsNatural porubsky13 := by
  intro hnat
  have hcard : 1 < porubsky13.card := by rw [porubsky13_card]; omega
  rcases isNatural_dvd_of_card_gt_one hnat hcard with ⟨r, hr2, hrdvd⟩
  have h6 : r ∣ 6 := hrdvd (mkRC 6 0) (by simp [porubsky13])
  have h10 : r ∣ 10 := hrdvd (mkRC 10 1) (by simp [porubsky13])
  have h15 : r ∣ 15 := hrdvd (mkRC 15 2) (by simp [porubsky13])
  have h2 : r ∣ Nat.gcd 6 10 := Nat.dvd_gcd h6 h10
  have h1 : r ∣ Nat.gcd (Nat.gcd 6 10) 15 := Nat.dvd_gcd h2 h15
  have hgcd : Nat.gcd (Nat.gcd 6 10) 15 = 1 := by decide
  rw [hgcd] at h1
  have hr1 := Nat.dvd_one.mp h1
  omega

end OMA.S_oeis_a050385_c2

open OMA.S_oeis_a050385_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a050385_c2.main) := by
  intro hmain
  have hE0 : PowerSeries.coeff 0 exactCoveringSeries = 0 := by
    simp [exactCoveringSeries]
  have hN0 : PowerSeries.coeff 0 naturalSeries = 0 := by
    simp [naturalSeries, natCount_zero]
  have heq := reversion_unique hE0 hN0 hmain naturalSeries_reversion 13
  simp only [exactCoveringSeries, naturalSeries, PowerSeries.coeff_mk, natCount,
    show (13 : ℕ) ≠ 0 by decide, ↓reduceIte] at heq
  have hcard_eq : Nat.card (ExactCoveringSystem 13) = Nat.card (NaturalSystem 13) := by
    exact_mod_cast heq
  let _ : Fintype (ExactCoveringSystem 13) := Fintype.ofFinite (ExactCoveringSystem 13)
  let _ : Fintype (NaturalSystem 13) := Fintype.ofFinite (NaturalSystem 13)
  let emb : NaturalSystem 13 ↪ ExactCoveringSystem 13 :=
    ⟨fun S => ⟨S.1, S.2.1, isNatural_isExactCovering S.2.2⟩,
      fun ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ h => by
        have hv : S₁ = S₂ := congrArg (Subtype.val : ExactCoveringSystem 13 → _) h
        subst hv; rfl⟩
  let p13 : ExactCoveringSystem 13 := ⟨porubsky13, porubsky13_card, porubsky13_isExactCovering⟩
  have hnot_mem : p13 ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro S hS
    have hval : S.1 = porubsky13 := congrArg (Subtype.val : ExactCoveringSystem 13 → _) hS
    exact porubsky13_not_natural (hval ▸ S.2.2)
  have hlt : (Finset.univ.map emb).card < (Finset.univ : Finset (ExactCoveringSystem 13)).card :=
    Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => hnot_mem (hsub (Finset.mem_univ p13))⟩
  rw [Finset.card_map, Finset.card_univ, Finset.card_univ] at hlt
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
  omega
