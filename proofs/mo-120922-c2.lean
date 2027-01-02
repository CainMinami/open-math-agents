import OMAStatements.S_mo_120922_c2

namespace OMA.P_120922

open Cardinal Ordinal

private lemma erdos_rado_continuum {X : Type} (hX : (2 : Cardinal.{0}) ^ aleph0 < #X)
    (c : X → X → ℕ) (hsym : ∀ x y, c x y = c y x) :
    ∃ (A : Set X) (k : ℕ), A.Infinite ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y = k := by
  classical
  have hXne : Nonempty X := Cardinal.mk_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt zero_le hX))
  let step : Set X → Set X := fun M =>
    M ∪ Set.range (fun p : (ℕ → Option M) × (ℕ → ℕ) =>
      if h : ∃ x : X, ∀ n : ℕ, ∀ m : M, p.1 n = some m → x ≠ m.1 ∧ c m.1 x = p.2 n
      then Classical.choose h
      else Classical.choice hXne)
  have hstep_sub : ∀ M : Set X, M ⊆ step M := fun _ => Set.subset_union_left
  have hstep_card : ∀ M : Set X, #M ≤ 𝔠 → #(step M) ≤ 𝔠 := by
    intro M hM
    have hopt : #(Option M) ≤ 𝔠 := by
      have : #(Option M) = #M + 1 := Cardinal.mk_option
      rw [this]
      calc #M + 1 ≤ 𝔠 + 𝔠 := add_le_add hM (one_le_aleph0.trans aleph0_lt_continuum.le)
        _ = 𝔠 := Cardinal.add_eq_self aleph0_lt_continuum.le
    have hfn1 : #(ℕ → Option M) ≤ 𝔠 := by
      rw [Cardinal.mk_pi]
      calc Cardinal.prod (fun _ : ℕ => #(Option M))
          ≤ Cardinal.prod (fun _ : ℕ => 𝔠) := Cardinal.prod_le_prod _ _ fun _ => hopt
        _ = 𝔠 ^ #ℕ := by simpa only [Cardinal.lift_id] using Cardinal.prod_const.{0, 0} ℕ 𝔠
        _ = 𝔠 ^ aleph0 := by rw [Cardinal.mk_nat]
        _ = 𝔠 := Cardinal.continuum_power_aleph0
    have hfn2 : #(ℕ → ℕ) ≤ 𝔠 := by
      calc #(ℕ → ℕ) = aleph0 ^ aleph0 := by
            rw [Cardinal.mk_pi]
            simpa only [Cardinal.lift_id, Cardinal.mk_nat] using Cardinal.prod_const.{0, 0} ℕ (#ℕ)
        _ ≤ 𝔠 ^ aleph0 := Cardinal.power_le_power_right aleph0_lt_continuum.le
        _ = 𝔠 := Cardinal.continuum_power_aleph0
    have hdom : #((ℕ → Option M) × (ℕ → ℕ)) ≤ 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      calc #(ℕ → Option M) * #(ℕ → ℕ) ≤ 𝔠 * 𝔠 := mul_le_mul' hfn1 hfn2
        _ = 𝔠 := Cardinal.mul_eq_self aleph0_lt_continuum.le
    have hrng : #(Set.range (fun p : (ℕ → Option M) × (ℕ → ℕ) =>
        if h : ∃ x : X, ∀ n : ℕ, ∀ m : M, p.1 n = some m → x ≠ m.1 ∧ c m.1 x = p.2 n
        then Classical.choose h
        else Classical.choice hXne)) ≤ #((ℕ → Option M) × (ℕ → ℕ)) :=
      Cardinal.mk_range_le
    dsimp only [step]
    calc #((M ∪ Set.range (fun p : (ℕ → Option M) × (ℕ → ℕ) =>
            if h : ∃ x : X, ∀ n : ℕ, ∀ m : M, p.1 n = some m → x ≠ m.1 ∧ c m.1 x = p.2 n
            then Classical.choose h
            else Classical.choice hXne)) : Set X)
        ≤ #M + #(Set.range (fun p : (ℕ → Option M) × (ℕ → ℕ) =>
            if h : ∃ x : X, ∀ n : ℕ, ∀ m : M, p.1 n = some m → x ≠ m.1 ∧ c m.1 x = p.2 n
            then Classical.choose h
            else Classical.choice hXne)) := Cardinal.mk_union_le _ _
      _ ≤ 𝔠 + 𝔠 := add_le_add hM (hrng.trans hdom)
      _ = 𝔠 := Cardinal.add_eq_self aleph0_lt_continuum.le
  let w1 : Ordinal.{0} := (aleph 1).ord
  have hcof_eq : w1.cof = ℵ₁ := by
    change (aleph 1).ord.cof = ℵ₁
    rw [show aleph 1 = ℵ₁ from rfl]
    exact Cardinal.isRegular_aleph_one.cof_ord
  have hstep_mem : ∀ (M : Set X) (g : ℕ → Option X) (φ : ℕ → ℕ),
      (∀ n m, g n = some m → m ∈ M) →
      (∃ x : X, ∀ n m, g n = some m → x ≠ m ∧ c m x = φ n) →
      ∃ x ∈ step M, ∀ n m, g n = some m → x ≠ m ∧ c m x = φ n := by
    intro M g φ hg hex
    let g' : ℕ → Option M := fun n =>
      if h : ∃ m, g n = some m then some ⟨Classical.choose h, hg n _ (Classical.choose_spec h)⟩
      else none
    have hg'_eq : ∀ n m (hm : m ∈ M), g n = some m → g' n = some ⟨m, hm⟩ := by
      intro n m hm hgn
      have hexm : ∃ m', g n = some m' := ⟨m, hgn⟩
      dsimp only [g']
      rw [dif_pos hexm]
      have heqm : Classical.choose hexm = m := Option.some.inj ((Classical.choose_spec hexm).symm.trans hgn)
      congr 1; exact Subtype.ext heqm
    have hex' : ∃ x : X, ∀ n : ℕ, ∀ m : M, g' n = some m → x ≠ m.1 ∧ c m.1 x = φ n := by
      obtain ⟨x, hx⟩ := hex
      refine ⟨x, fun n m hm => ?_⟩
      dsimp only [g'] at hm
      split_ifs at hm with hexm
      · have heq : m.1 = Classical.choose hexm := congrArg Subtype.val (Option.some.inj hm).symm
        rw [heq]
        exact hx n _ (Classical.choose_spec hexm)
    refine ⟨Classical.choose hex', Set.mem_union_right M ⟨(g', φ), ?_⟩, ?_⟩
    · dsimp only
      exact dif_pos hex'
    · intro n m hgn
      exact Classical.choose_spec hex' n ⟨m, hg n m hgn⟩ (hg'_eq n m (hg n m hgn) hgn)
  -- Build transfinite chain M : Ordinal.{0} → Set X
  let M : Ordinal.{0} → Set X := fun o =>
    Ordinal.limitRecOn o (∅ : Set X) (fun _ S => step S) (fun l _ ih => ⋃ b : Set.Iio l, ih b.1 b.2)
  have hM_zero : M 0 = ∅ := Ordinal.limitRecOn_zero _ _ _
  have hM_succ : ∀ o, M (o + 1) = step (M o) := fun o => Ordinal.limitRecOn_add_one o _ _ _
  have hM_limit : ∀ l, Order.IsSuccLimit l → M l = ⋃ b : Set.Iio l, M b.1 :=
    fun l hl => Ordinal.limitRecOn_limit l _ _ _ hl
  have hM_mono : Monotone M := by
    intro a b hab
    refine Ordinal.limitRecOn b (fun h => by rw [le_antisymm h zero_le])
      (fun o ih h => by
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact Set.Subset.rfl
        · rw [hM_succ]
          have hle : a ≤ o := Order.le_of_lt_succ (by rwa [← Order.succ_eq_add_one] at hlt)
          exact (ih hle).trans (hstep_sub (M o)))
      (fun l hl _ h => by
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact Set.Subset.rfl
        · rw [hM_limit l hl]
          exact fun x hx => Set.mem_iUnion.mpr ⟨⟨a, hlt⟩, hx⟩) hab
  have h_aleph1_le_c : ℵ₁ ≤ 𝔠 := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt Cardinal.aleph0_lt_continuum
  have hM_card : ∀ o : Ordinal.{0}, o < w1 → #(M o) ≤ 𝔠 := by
    intro o ho
    refine Ordinal.limitRecOn o (fun _ => by rw [hM_zero]; simp)
      (fun a ih ha => by
        rw [hM_succ]
        exact hstep_card (M a) (ih (lt_trans (lt_of_lt_of_le (Order.lt_succ a) (by rw [Order.succ_eq_add_one])) ha)))
      (fun l hl ih hlt => by
        rw [hM_limit l hl]
        have heq_u : (⋃ b : Set.Iio l, M b.1) = ⋃ i : l.ToType, M (Ordinal.ToType.toOrd i).1 := by
          ext x; constructor
          · intro hx
            obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
            exact Set.mem_iUnion.mpr ⟨Ordinal.ToType.mk b, by simpa [Ordinal.ToType.toOrd] using hb⟩
          · intro hx
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
            exact Set.mem_iUnion.mpr ⟨Ordinal.ToType.toOrd i, hi⟩
        rw [heq_u]
        have hIio : #(l.ToType) ≤ 𝔠 := by
          rw [Cardinal.mk_toType]
          exact (le_of_lt (Cardinal.lt_ord.mp hlt)).trans h_aleph1_le_c
        calc #(⋃ i : l.ToType, M (Ordinal.ToType.toOrd i).1)
            ≤ Cardinal.sum (fun i : l.ToType => #(M (Ordinal.ToType.toOrd i).1)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : l.ToType => 𝔠) :=
              Cardinal.sum_le_sum _ _ fun i => ih (Ordinal.ToType.toOrd i).1
                (Ordinal.ToType.toOrd i).2 ((Ordinal.ToType.toOrd i).2.trans hlt)
          _ = #(l.ToType) * 𝔠 := by simpa only [Cardinal.lift_id] using Cardinal.sum_const.{0, 0} l.ToType 𝔠
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' hIio le_rfl
          _ = 𝔠 := Cardinal.mul_eq_self aleph0_lt_continuum.le) ho
  let Minf : Set X := ⋃ i : w1.ToType, M (Ordinal.ToType.toOrd i).1
  have hmem_Minf : ∀ x, x ∈ Minf ↔ ∃ o < w1, x ∈ M o := by
    intro x; constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨(Ordinal.ToType.toOrd i).1, (Ordinal.ToType.toOrd i).2, hi⟩
    · rintro ⟨o, ho, hxo⟩
      exact Set.mem_iUnion.mpr ⟨Ordinal.ToType.mk ⟨o, ho⟩, by simpa [Ordinal.ToType.toOrd] using hxo⟩
  have hMinf_card : #Minf ≤ 𝔠 := by
    have hω₁_card : #(w1.ToType) ≤ 𝔠 := by
      rw [Cardinal.mk_toType, show w1.card = ℵ₁ from Cardinal.card_ord _]
      exact h_aleph1_le_c
    calc #Minf
        ≤ Cardinal.sum (fun i : w1.ToType => #(M (Ordinal.ToType.toOrd i).1)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : w1.ToType => 𝔠) :=
          Cardinal.sum_le_sum _ _ fun i => hM_card (Ordinal.ToType.toOrd i).1 (Ordinal.ToType.toOrd i).2
      _ = #(w1.ToType) * 𝔠 := by simpa only [Cardinal.lift_id] using Cardinal.sum_const.{0, 0} w1.ToType 𝔠
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' hω₁_card le_rfl
      _ = 𝔠 := Cardinal.mul_eq_self aleph0_lt_continuum.le
  have hex_p : ∃ p : X, p ∉ Minf := by
    by_contra hall
    push Not at hall
    have : Minf = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hle : #X ≤ #Minf := by rw [this, Cardinal.mk_univ]
    exact not_lt_of_ge (hle.trans hMinf_card) hX
  obtain ⟨p, hp⟩ := hex_p
  -- Transfinite recursion h : (o : Ordinal.{0}) → o < w1 → Minf
  have hstep_rec : ∀ (o : Ordinal.{0}) (ho : o < w1)
      (ih : ∀ b < o, X),
      (∀ b (hb : b < o), ih b hb ∈ Minf) →
      ∃ x ∈ Minf, ∀ b (hb : b < o), x ≠ ih b hb ∧ c (ih b hb) x = c (ih b hb) p := by
    intro o ho ih hih
    have : Countable o.ToType := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
      have : o.card < ℵ₁ := Cardinal.lt_ord.mp ho
      rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at this
    by_cases hem : IsEmpty o.ToType
    · have h1 : (0 : Ordinal.{0}) + 1 < w1 := by
        rw [zero_add, Cardinal.lt_ord, Ordinal.card_one]
        exact Cardinal.one_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one
      obtain ⟨x, hx, _⟩ := hstep_mem (M 0) (fun _ => none) (fun _ => 0) (by simp) ⟨p, by simp⟩
      exact ⟨x, (hmem_Minf x).mpr ⟨0 + 1, h1, by rwa [hM_succ]⟩,
        fun b hb => (hem.false (Ordinal.ToType.mk ⟨b, hb⟩)).elim⟩
    · have : Nonempty o.ToType := not_isEmpty_iff.mp hem
      obtain ⟨e, he⟩ := exists_surjective_nat o.ToType
      have hr : ∀ n : ℕ, ∃ α < w1, ih (Ordinal.ToType.toOrd (e n)).1 (Ordinal.ToType.toOrd (e n)).2 ∈ M α := by
        intro n
        exact (hmem_Minf _).mp (hih (Ordinal.ToType.toOrd (e n)).1 (Ordinal.ToType.toOrd (e n)).2)
      choose α hα_lt hα_mem using hr
      have hγ_ex : ∃ γ < w1, ∀ n : ℕ, α n ≤ γ := by
        have hsup : ⨆ n : ℕ, α n < w1 := by
          refine Ordinal.iSup_lt_of_lt_cof ?_ hα_lt
          rw [hcof_eq, Cardinal.mk_nat]
          exact Cardinal.aleph0_lt_aleph_one
        exact ⟨⨆ n, α n, hsup, fun n => Ordinal.le_iSup α n⟩
      obtain ⟨γ, hγ_lt, hγ_le⟩ := hγ_ex
      have hγ1 : γ + 1 < w1 := by
        rw [Cardinal.lt_ord, Ordinal.card_add_one]
        have hle : γ.card ≤ ℵ₀ := by
          have : γ.card < ℵ₁ := Cardinal.lt_ord.mp hγ_lt
          rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at this
        calc γ.card + 1 ≤ ℵ₀ + ℵ₀ := add_le_add hle one_le_aleph0
          _ = ℵ₀ := Cardinal.add_eq_self le_rfl
          _ < ℵ₁ := Cardinal.aleph0_lt_aleph_one
      let g : ℕ → Option X := fun n => some (ih (Ordinal.ToType.toOrd (e n)).1 (Ordinal.ToType.toOrd (e n)).2)
      let φ : ℕ → ℕ := fun n => c (ih (Ordinal.ToType.toOrd (e n)).1 (Ordinal.ToType.toOrd (e n)).2) p
      have hgM : ∀ n m, g n = some m → m ∈ M γ := by
        intro n m hm
        simp [g] at hm
        rw [← hm]
        exact hM_mono (hγ_le n) (hα_mem n)
      have hexp : ∃ x : X, ∀ n m, g n = some m → x ≠ m ∧ c m x = φ n := by
        refine ⟨p, fun n m hm => ?_⟩
        simp [g] at hm
        rw [← hm]
        refine ⟨fun heq => hp (heq ▸ hih (Ordinal.ToType.toOrd (e n)).1 (Ordinal.ToType.toOrd (e n)).2), rfl⟩
      obtain ⟨x, hx_mem, hx_spec⟩ := hstep_mem (M γ) g φ hgM hexp
      refine ⟨x, (hmem_Minf x).mpr ⟨γ + 1, hγ1, by rwa [hM_succ]⟩, fun b hb => ?_⟩
      obtain ⟨n, hn⟩ := he (Ordinal.ToType.mk ⟨b, hb⟩)
      have hord : Ordinal.ToType.toOrd (e n) = ⟨b, hb⟩ := by
        rw [hn]; simp [Ordinal.ToType.toOrd]
      have hgn : g n = some (ih b hb) := by simp [g, hord]
      simpa [φ, hord] using hx_spec n (ih b hb) hgn
  -- Build h : Ordinal.{0} → X using WellFounded.fix
  let f : Ordinal.{0} → X :=
    WellFounded.fix (wellFounded_lt (α := Ordinal.{0})) fun o ih =>
      if ho : o < w1 then
        if hprev : ∀ b (hb : b < o), ih b hb ∈ Minf then
          Classical.choose (hstep_rec o ho ih hprev)
        else p
      else p
  have hf_eq : ∀ o (ho : o < w1),
      f o ∈ Minf ∧ ∀ b, b < o → f o ≠ f b ∧ c (f b) (f o) = c (f b) p :=
    fun o => wellFounded_lt.induction
      (C := fun o => o < w1 → f o ∈ Minf ∧ ∀ b, b < o → f o ≠ f b ∧ c (f b) (f o) = c (f b) p)
      o fun o ih ho => by
        have hprev : ∀ b (hb : b < o), f b ∈ Minf := fun b hb => (ih b hb (hb.trans ho)).1
        have hspec : f o = Classical.choose (hstep_rec o ho (fun b _ => f b) hprev) := by
          change WellFounded.fix (wellFounded_lt (α := Ordinal.{0})) _ o = _
          rw [WellFounded.fix_eq, dif_pos ho, dif_pos hprev]
        rw [hspec]
        exact Classical.choose_spec (hstep_rec o ho (fun b _ => f b) hprev)
  have hf_inj : Function.Injective (fun i : w1.ToType => f (Ordinal.ToType.toOrd i).1) := by
    intro a b hab
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    rcases lt_trichotomy (Ordinal.ToType.toOrd a).1 (Ordinal.ToType.toOrd b).1 with hlt | heq | hgt
    · exact absurd hab.symm ((hf_eq _ (Ordinal.ToType.toOrd b).2).2 _ hlt).1
    · exact heq
    · exact absurd hab ((hf_eq _ (Ordinal.ToType.toOrd a).2).2 _ hgt).1
  have hunc : Uncountable w1.ToType := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_toType, Cardinal.card_ord]
    exact Cardinal.aleph0_lt_aleph_one
  have hfib : ∃ k : ℕ, ({i : w1.ToType | c (f (Ordinal.ToType.toOrd i).1) p = k}).Infinite := by
    by_contra hall
    push Not at hall
    have : (Set.univ : Set w1.ToType) = ⋃ k : ℕ, {i : w1.ToType | c (f (Ordinal.ToType.toOrd i).1) p = k} := by
      ext i; simp
    have hcnt : (Set.univ : Set w1.ToType).Countable := by
      rw [this]
      exact Set.countable_iUnion fun k => (hall k).countable
    exact not_countable (Set.countable_univ_iff.mp hcnt)
  obtain ⟨k, hk⟩ := hfib
  refine ⟨(fun i : w1.ToType => f (Ordinal.ToType.toOrd i).1) ''
      {i : w1.ToType | c (f (Ordinal.ToType.toOrd i).1) p = k}, k,
    hk.image (hf_inj.injOn), ?_⟩
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hne
  have hab : (Ordinal.ToType.toOrd a).1 ≠ (Ordinal.ToType.toOrd b).1 := fun h =>
    hne (by rw [show a = b from Ordinal.ToType.mk.symm.injective (Subtype.ext h)])
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [((hf_eq _ (Ordinal.ToType.toOrd b).2).2 _ hlt).2, ha]
  · rw [hsym, ((hf_eq _ (Ordinal.ToType.toOrd a).2).2 _ hgt).2, hb]

private lemma starCompact_of_compact {X : Type} [TopologicalSpace X] [CompactSpace X] :
    OMA.S_mo_120922_c2.StarCompact X := by
  intro 𝒰 hopen hcov
  refine ⟨Set.univ, isCompact_univ, fun x => ?_⟩
  have hx : x ∈ ⋃₀ 𝒰 := hcov.symm ▸ Set.mem_univ x
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
  exact ⟨U, hU, hxU, ⟨x, hxU, Set.mem_univ x⟩⟩

private lemma parent_main :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T35Space X],
      OMA.S_mo_120922_c2.StarCompact X → IsGδ (Set.diagonal X) →
        Cardinal.mk X < 2 ^ Cardinal.aleph0 := by
  intro h
  have hdiag : IsGδ (Set.diagonal (ℕ → Bool)) := by
    let U : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun n => {p | p.1 n = p.2 n}
    have hUopen : ∀ n, IsOpen (U n) := fun n => by
      have : U n = (fun p : (ℕ → Bool) × (ℕ → Bool) => (p.1 n, p.2 n)) ⁻¹'
          ({(false, false), (true, true)} : Set (Bool × Bool)) := by
        ext ⟨f, g⟩; cases hf : f n <;> cases hg : g n <;> simp [U, hf, hg]
      rw [this]
      exact (isOpen_discrete _).preimage
        (((continuous_apply n).comp continuous_fst).prodMk
          ((continuous_apply n).comp continuous_snd))
    have hEq : Set.diagonal (ℕ → Bool) = ⋂ n, U n := by
      ext ⟨f, g⟩; simp [U, Set.diagonal, funext_iff]
    rw [hEq]
    exact isGδ_iff_eq_iInter_nat.mpr ⟨U, hUopen, rfl⟩
  have hlt := h (ℕ → Bool) starCompact_of_compact hdiag
  have hcard : Cardinal.mk (ℕ → Bool) = 2 ^ Cardinal.aleph0 := by
    simp [Cardinal.mk_pi, Cardinal.prod_const]
  exact lt_irrefl _ (hcard ▸ hlt)

private lemma metric_starCompact_le_continuum (X : Type) [MetricSpace X]
    (hSC : OMA.S_mo_120922_c2.StarCompact X) : #X ≤ 2 ^ aleph0 := by
  classical
  by_contra hgt
  rw [not_le] at hgt
  let c : X → X → ℕ := fun x y =>
    if h : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < dist x y then Nat.find h else 0
  have hsym : ∀ x y, c x y = c y x := fun x y => by
    simp only [c, dist_comm x y]
  obtain ⟨A, k, hAinf, hAmono⟩ := erdos_rado_continuum hgt c hsym
  have hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 / ((k : ℝ) + 1) < dist a b := by
    intro a ha b hb hne
    have hex : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < dist a b := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact ⟨n, hn⟩
    have hfk : Nat.find hex = k := by
      have := hAmono a ha b hb hne
      simp only [c, hex, ↓reduceDIte] at this
      exact this
    rw [← hfk]
    exact Nat.find_spec hex
  let r : ℝ := 1 / (6 * ((k : ℝ) + 1))
  have hrpos : 0 < r := by positivity
  have h6r : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 6 * r < dist a b := by
    intro a ha b hb hne
    have h1 := hsep a ha b hb hne
    have h2 : 6 * r = 1 / ((k : ℝ) + 1) := by dsimp [r]; field_simp
    rwa [h2]
  have hclosed_union : IsClosed (⋃ a ∈ A, Metric.closedBall a r) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hx
    by_cases hhit : ∃ a ∈ A, dist x a < 2 * r
    · obtain ⟨a₀, ha₀, hxa₀⟩ := hhit
      refine ⟨min (r) (dist x a₀ - r), lt_min hrpos (sub_pos.mpr (hx a₀ ha₀)), ?_⟩
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
      intro a ha
      by_cases haa : a = a₀
      · subst haa
        have hyd : dist y x < dist x a - r := lt_of_lt_of_le hy (min_le_right _ _)
        have htri : dist x a ≤ dist x y + dist y a := dist_triangle x y a
        rw [dist_comm x y] at htri
        linarith
      · have hdist := h6r a ha a₀ ha₀ haa
        have hyd : dist y x < r := lt_of_lt_of_le hy (min_le_left _ _)
        linarith [dist_triangle a y a₀, dist_triangle y x a₀, dist_comm a y]
    · push Not at hhit
      refine ⟨r, hrpos, ?_⟩
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le]
      intro a ha
      have htri : dist x a ≤ dist x y + dist y a := dist_triangle x y a
      rw [dist_comm x y] at htri
      linarith [hhit a ha, show dist y x < r from hy]
  let W : Set X := (⋃ a ∈ A, Metric.closedBall a r)ᶜ
  let 𝒰 : Set (Set X) := {W} ∪ ((fun a => Metric.ball a (2 * r)) '' A)
  have hUopen : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | ⟨a, _, rfl⟩)
    · exact hclosed_union.isOpen_compl
    · exact Metric.isOpen_ball
  have hUcov : ⋃₀ 𝒰 = Set.univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ a ∈ A, Metric.closedBall a r
    · obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp hx
      refine ⟨Metric.ball a (2 * r), Set.mem_union_right _ ⟨a, ha, rfl⟩, ?_⟩
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hax
      linarith
    · exact ⟨W, Set.mem_union_left _ rfl, hx⟩
  obtain ⟨K, hKcomp, hKcov⟩ := hSC 𝒰 hUopen hUcov
  obtain ⟨F, hFcov⟩ := hKcomp.elim_finite_subcover (fun y : K => Metric.ball y.1 r)
    (fun _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self hrpos⟩)
  have hmap : ∀ a ∈ A, ∃ y : F, (Metric.ball a (2 * r) ∩ Metric.ball y.1.1 r).Nonempty := by
    intro a ha
    obtain ⟨U, hUmem, haU, z, hzU, hzK⟩ := hKcov a
    rcases hUmem with rfl | ⟨a', ha', rfl⟩
    · exfalso
      apply haU
      exact Set.mem_iUnion₂.mpr ⟨a, ha, Metric.mem_closedBall_self hrpos.le⟩
    · have haeq : a = a' := by
        by_contra hne
        have h1 := h6r a ha a' ha' hne
        rw [Metric.mem_ball] at haU
        linarith
      subst haeq
      obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hFcov hzK)
      exact ⟨⟨y, hyF⟩, z, hzU, hzy⟩
  choose g hg using fun a : A => hmap a.1 a.2
  have hg_inj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    obtain ⟨z₁, hz₁a, hz₁y⟩ := hg a
    obtain ⟨z₂, hz₂b, hz₂y⟩ := hg b
    rw [hab] at hz₁y
    have h1 := h6r a.1 a.2 b.1 b.2 hne
    rw [Metric.mem_ball] at hz₁a hz₁y hz₂b hz₂y
    linarith [dist_triangle a.1 z₁ b.1, dist_triangle z₁ (g b).1.1 b.1,
      dist_triangle (g b).1.1 z₂ b.1, dist_comm a.1 z₁, dist_comm (g b).1.1 z₂]
  have : Finite A := Finite.of_injective g hg_inj
  exact hAinf (Set.toFinite A)

private lemma t1_of_isGδ_diagonal_clean {X : Type} [TopologicalSpace X]
    (hdiag : IsGδ (Set.diagonal X)) : T1Space X := by
  obtain ⟨U, hUopen, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hdiag
  refine ⟨fun y => ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hne : y ≠ x := Ne.symm hx
  have hnot : (y, x) ∉ ⋂ n, U n := by rw [← hUeq]; exact hne
  obtain ⟨n, hn⟩ := not_forall.mp fun hall => hnot (Set.mem_iInter.mpr hall)
  have hxx : (x, x) ∈ U n := Set.mem_iInter.mp (by rw [← hUeq]; rfl) n
  refine ⟨(fun z : X => (z, x)) ⁻¹' U n, ?_,
    (hUopen n).preimage (continuous_id.prodMk continuous_const), hxx⟩
  intro z hz hzy
  have : z = y := hzy
  subst this
  exact hn hz

private lemma countablyCompact_isGδ_diagonal (X : Type) [TopologicalSpace X]
    (hCC : OMA.S_mo_120922_c2.CountablyCompact X) (hdiag : IsGδ (Set.diagonal X)) :
    OMA.S_mo_120922_c2.StarCompact X ∧ #X ≤ 2 ^ aleph0 := by
  classical
  have : T1Space X := t1_of_isGδ_diagonal_clean hdiag
  constructor
  · intro 𝒰 hopen hcov
    by_cases hXne : Nonempty X
    swap
    · exact ⟨∅, isCompact_empty, fun x => (hXne ⟨x⟩).elim⟩
    by_contra hno
    push Not at hno
    have hfin_fail : ∀ F : Finset X, ∃ x : X, ∀ U ∈ 𝒰, x ∈ U → ∀ y ∈ F, y ∉ U := by
      intro F
      have hne := hno (F : Set X) F.finite_toSet.isCompact
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, fun U hU hxU y hyF hyU =>
        (Set.eq_empty_iff_forall_notMem.mp (hx U hU hxU)) y ⟨hyU, hyF⟩⟩
    let xseq : ℕ → X :=
      WellFounded.fix Nat.lt_wfRel.wf fun k ih =>
        Classical.choose (hfin_fail (Finset.univ.image fun i : Fin k => ih i.1 i.2))
    have hxseq_spec : ∀ k : ℕ, ∀ U ∈ 𝒰, xseq k ∈ U → ∀ i < k, xseq i ∉ U := by
      intro k U hU hxk i hi
      have hstep : xseq k = Classical.choose
          (hfin_fail (Finset.univ.image fun j : Fin k => xseq j.1)) := by
        dsimp only [xseq]
        rw [WellFounded.fix_eq]
      rw [hstep] at hxk
      exact Classical.choose_spec (hfin_fail (Finset.univ.image fun j : Fin k => xseq j.1))
        U hU hxk (xseq i) (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
    let A : Set X := Set.range xseq
    have hA_inj : Function.Injective xseq := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exfalso
        obtain ⟨U, hU, hjU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (xseq j))
        exact hxseq_spec j U hU hjU i hlt (hij ▸ hjU)
      · exact heq
      · exfalso
        obtain ⟨U, hU, hiU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (xseq i))
        exact hxseq_spec i U hU hiU j hgt (hij.symm ▸ hiU)
    have hA_closed : IsClosed A := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨U, hU, hyU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ y)
      by_cases hhit : ∃ i : ℕ, xseq i ∈ U
      · obtain ⟨i, hiU⟩ := hhit
        refine ⟨U \ {xseq i}, ?_, (hopen U hU).sdiff isClosed_singleton,
          ⟨hyU, fun heq => hy ⟨i, heq.symm⟩⟩⟩
        rintro z ⟨hzU, hzne⟩ ⟨j, hj⟩
        subst hj
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hxseq_spec j U hU hzU i hlt hiU
        · exact hzne rfl
        · exact hxseq_spec i U hU hiU j hgt hzU
      · push Not at hhit
        refine ⟨U, fun z hz ⟨j, hj⟩ => hhit j (hj ▸ hz), hopen U hU, hyU⟩
    let Uchoose : ℕ → Set X := fun n =>
      Classical.choose (Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (xseq n)))
    have hUc_spec : ∀ n, Uchoose n ∈ 𝒰 ∧ xseq n ∈ Uchoose n := fun n =>
      Classical.choose_spec (Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (xseq n)))
    let 𝒱 : ℕ → Set X := fun n => match n with
      | 0 => Aᶜ
      | k + 1 => Uchoose k
    have hVo : ∀ n, IsOpen (𝒱 n) := fun n => by
      cases n with
      | zero => exact hA_closed.isOpen_compl
      | succ k => exact hopen _ (hUc_spec k).1
    have hVcov : ⋃ n, 𝒱 n = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hy : y ∈ A
      · obtain ⟨k, rfl⟩ := hy
        exact ⟨k + 1, (hUc_spec k).2⟩
      · exact ⟨0, hy⟩
    obtain ⟨F, hF⟩ := hCC 𝒱 hVo hVcov
    let m : ℕ := (F.sup id) + 1
    have hm_not : m ∉ F := fun hm => by
      have := Finset.le_sup (f := id) hm; dsimp [id, m] at this; omega
    have hmem : xseq (m - 1) ∈ ⋃ n ∈ F, 𝒱 n := hF.symm ▸ Set.mem_univ _
    obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp hmem
    cases n with
    | zero => exact hxn ⟨m - 1, rfl⟩
    | succ k =>
      have hne : k ≠ m - 1 := by
        intro heq
        have : k + 1 = m := by dsimp [m] at heq ⊢; omega
        exact hm_not (this ▸ hnF)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxseq_spec (m - 1) (Uchoose k) (hUc_spec k).1 hxn k hlt (hUc_spec k).2
      · exact hxseq_spec k (Uchoose k) (hUc_spec k).1 (hUc_spec k).2 (m - 1) hgt hxn
  · by_contra hgt
    rw [not_le] at hgt
    obtain ⟨U, hUopen, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hdiag
    let c : X → X → ℕ := fun x y =>
      if h : ∃ n : ℕ, ¬ ((x, y) ∈ U n ∧ (y, x) ∈ U n) then Nat.find h else 0
    have hsym : ∀ x y, c x y = c y x := fun x y => by
      simp only [c, and_comm]
    obtain ⟨A, k, hAinf, hAmono⟩ := erdos_rado_continuum hgt c hsym
    have hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ ((a, b) ∈ U k ∧ (b, a) ∈ U k) := by
      intro a ha b hb hne
      have hex : ∃ n : ℕ, ¬ ((a, b) ∈ U n ∧ (b, a) ∈ U n) := by
        have hnot : (a, b) ∉ ⋂ n, U n := by rw [← hUeq]; exact hne
        obtain ⟨n, hn⟩ := not_forall.mp fun hall => hnot (Set.mem_iInter.mpr hall)
        exact ⟨n, fun h => hn h.1⟩
      have hfk : Nat.find hex = k := by
        have := hAmono a ha b hb hne
        simp only [c, hex, ↓reduceDIte] at this
        exact this
      rw [← hfk]
      exact Nat.find_spec hex
    have hnbhd : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ×ˢ V ⊆ U k := by
      intro x
      have hxx : (x, x) ∈ U k := Set.mem_iInter.mp (by rw [← hUeq]; rfl) k
      obtain ⟨V₁, V₂, h1, h2, hx1, hx2, hsub⟩ := isOpen_prod_iff.mp (hUopen k) x x hxx
      exact ⟨V₁ ∩ V₂, h1.inter h2, ⟨hx1, hx2⟩,
        fun p hp => hsub ⟨hp.1.1, hp.2.2⟩⟩
    choose V hVo hxV hVsub using hnbhd
    have hV_atmost : ∀ x a b, a ∈ A → b ∈ A → a ∈ V x → b ∈ V x → a = b := by
      intro x a b ha hb haV hbV
      by_contra hne
      exact hsep a ha b hb hne ⟨hVsub x ⟨haV, hbV⟩, hVsub x ⟨hbV, haV⟩⟩
    let f := hAinf.natEmbedding A
    have hf_inj : Function.Injective f := f.injective
    let B : Set X := Set.range (fun n => (f n).1)
    have hBA : B ⊆ A := by rintro _ ⟨n, rfl⟩; exact (f n).2
    have hB_closed : IsClosed B := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro y hy
      by_cases hhit : ∃ n : ℕ, (f n).1 ∈ V y
      · obtain ⟨n, hn⟩ := hhit
        refine ⟨V y \ {(f n).1}, ?_, (hVo y).sdiff isClosed_singleton,
          ⟨hxV y, fun heq => hy ⟨n, heq.symm⟩⟩⟩
        rintro z ⟨hzV, hzne⟩ ⟨m, hm⟩
        subst hm
        exact hzne (hV_atmost y (f m).1 (f n).1 (f m).2 (f n).2 hzV hn)
      · push Not at hhit
        exact ⟨V y, fun z hz ⟨m, hm⟩ => hhit m (by dsimp only at hm; rwa [hm]), hVo y, hxV y⟩
    let 𝒱 : ℕ → Set X := fun n => match n with
      | 0 => Bᶜ
      | m + 1 => V (f m).1
    have h𝒱o : ∀ n, IsOpen (𝒱 n) := fun n => by
      cases n with
      | zero => exact hB_closed.isOpen_compl
      | succ m => exact hVo (f m).1
    have h𝒱cov : ⋃ n, 𝒱 n = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hy : y ∈ B
      · obtain ⟨m, rfl⟩ := hy
        exact ⟨m + 1, hxV (f m).1⟩
      · exact ⟨0, hy⟩
    obtain ⟨F, hF⟩ := hCC 𝒱 h𝒱o h𝒱cov
    let m : ℕ := (F.sup id) + 1
    have hm_not : m ∉ F := fun hm => by
      have := Finset.le_sup (f := id) hm; dsimp [id, m] at this; omega
    obtain ⟨n, hnF, hfn⟩ := Set.mem_iUnion₂.mp (hF.symm ▸ Set.mem_univ (f (m - 1)).1)
    cases n with
    | zero => exact hfn ⟨m - 1, rfl⟩
    | succ j =>
      have heq := hV_atmost (f j).1 (f (m - 1)).1 (f j).1 (f (m - 1)).2 (f j).2 hfn (hxV (f j).1)
      have hj : m - 1 = j := hf_inj (Subtype.ext heq)
      have : j + 1 = m := by dsimp [m] at hj ⊢; omega
      exact hm_not (this ▸ hnF)

private lemma schneider_compact_t2_isGδ_diagonal (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hdiag : IsGδ (Set.diagonal X)) :
    SecondCountableTopology X ∧ #X ≤ 2 ^ aleph0 := by
  classical
  obtain ⟨U, hUopen, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hdiag
  have hnbhd : ∀ (n : ℕ) (x : X), ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ×ˢ closure W ⊆ U n := by
    intro n x
    have hxx : (x, x) ∈ U n := Set.mem_iInter.mp (by rw [← hUeq]; rfl) n
    obtain ⟨V₁, V₂, h1, h2, hx1, hx2, hsub⟩ := isOpen_prod_iff.mp (hUopen n) x x hxx
    obtain ⟨F, hFnhds, hFcl, hFV⟩ := exists_mem_nhds_isClosed_subset
      ((h1.inter h2).mem_nhds ⟨hx1, hx2⟩)
    refine ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.mpr hFnhds, ?_⟩
    have hcl : closure (interior F) ⊆ V₁ ∩ V₂ :=
      (closure_minimal interior_subset hFcl).trans hFV
    exact fun p hp => hsub ⟨(hcl hp.1).1, (hcl hp.2).2⟩
  choose W hWo hxW hWcl using hnbhd
  have hsubcov : ∀ n : ℕ, ∃ F : Finset X, ⋃ x ∈ F, W n x = Set.univ := fun n =>
    let ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (W n) (hWo n)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW n x⟩)
    ⟨F, Set.eq_univ_of_univ_subset hF⟩
  choose F hFcov using hsubcov
  let 𝒮 : Set (Set X) := ⋃ n : ℕ, ((W n) '' (F n : Set X))
  have h𝒮_cnt : 𝒮.Countable :=
    Set.countable_iUnion fun n => (F n).countable_toSet.image (W n)
  let ℬ : Set (Set X) := {s | ∃ L : List (Set X), (∀ t ∈ L, t ∈ 𝒮) ∧ s = ⋂ t ∈ L, t}
  have hℬ_cnt : ℬ.Countable := by
    have : Countable 𝒮 := h𝒮_cnt.to_subtype
    have hlist : Countable (List 𝒮) := inferInstance
    let φ : List 𝒮 → Set X := fun L => ⋂ t ∈ L, t.1
    refine (Set.countable_range φ).mono ?_
    rintro s ⟨L, hL, rfl⟩
    let L' : List 𝒮 := L.pmap (fun t ht => ⟨t, ht⟩) hL
    refine ⟨L', ?_⟩
    ext x
    simp only [φ, L', Set.mem_iInter, List.mem_pmap]
    exact ⟨fun h i hi => h ⟨i, hL i hi⟩ (by exact ⟨i, hi, rfl⟩),
      fun h i ⟨a, ha, heq⟩ => by subst heq; exact h a ha⟩
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro s ⟨L, hL, rfl⟩
      induction L with
      | nil => simp
      | cons t ts ih =>
        have htS : t ∈ 𝒮 := hL t (List.mem_cons_self ..)
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htS
        obtain ⟨y, _, rfl⟩ := hn
        have hrest : IsOpen (⋂ u ∈ ts, u) := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
        have heq : (⋂ u ∈ (W n y :: ts), u) = W n y ∩ ⋂ u ∈ ts, u := by
          ext x; simp
        rw [heq]
        exact (hWo n y).inter hrest
    · intro x O hxO hOopen
      have hcov_compl : Oᶜ ⊆ ⋃ p : {p : ℕ × X // p.2 ∈ F p.1 ∧ x ∈ W p.1 p.2},
          (closure (W p.1.1 p.1.2))ᶜ := by
        intro y hy
        have hne : x ≠ y := fun heq => hy (heq ▸ hxO)
        have hnot : (x, y) ∉ ⋂ n, U n := by rw [← hUeq]; exact hne
        obtain ⟨n, hn⟩ := not_forall.mp fun hall => hnot (Set.mem_iInter.mpr hall)
        obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp ((hFcov n).symm ▸ Set.mem_univ x)
        refine Set.mem_iUnion.mpr ⟨⟨(n, z), hzF, hxz⟩, fun hycl => ?_⟩
        exact hn (hWcl n z ⟨subset_closure hxz, hycl⟩)
      obtain ⟨G, hG⟩ := hOopen.isClosed_compl.isCompact.elim_finite_subcover
        (fun p : {p : ℕ × X // p.2 ∈ F p.1 ∧ x ∈ W p.1 p.2} => (closure (W p.1.1 p.1.2))ᶜ)
        (fun _ => isClosed_closure.isOpen_compl) hcov_compl
      let L : List (Set X) := G.toList.map fun p => W p.1.1 p.1.2
      refine ⟨⋂ t ∈ L, t, ⟨L, ?_, rfl⟩, ?_, ?_⟩
      · intro t ht
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
        exact Set.mem_iUnion.mpr ⟨p.1.1, p.1.2, p.2.1, rfl⟩
      · simp only [Set.mem_iInter]
        intro t ht
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
        exact p.2.2
      · intro y hy
        by_contra hyO
        obtain ⟨p, hpG, hyp⟩ := Set.mem_iUnion₂.mp (hG hyO)
        have htL : W p.1.1 p.1.2 ∈ L :=
          List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpG, rfl⟩
        exact hyp (subset_closure (Set.mem_iInter₂.mp hy _ htL))
  have hSC : SecondCountableTopology X := ⟨⟨ℬ, hℬ_cnt, hℬ_basis.eq_generateFrom⟩⟩
  refine ⟨hSC, ?_⟩
  have hinj : Function.Injective (fun x : X => {B : ℬ | x ∈ B.1}) := by
    intro x y hxy
    by_contra hne
    obtain ⟨O, V, hOopen, _, hxO, hyV, hdisj⟩ := t2_separation hne
    obtain ⟨B, hBℬ, hxB, hBO⟩ := hℬ_basis.exists_subset_of_mem_open hxO hOopen
    have hyB : y ∈ B := by
      have hmem : (⟨B, hBℬ⟩ : ℬ) ∈ (fun z : X => {B : ℬ | z ∈ B.1}) y := by
        rw [← hxy]; exact hxB
      exact hmem
    exact Set.disjoint_left.mp hdisj (hBO hyB) hyV
  have hBcard : #ℬ ≤ aleph0 := Cardinal.mk_le_aleph0_iff.mpr hℬ_cnt.to_subtype
  calc #X ≤ #(Set ℬ) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ #ℬ := by rw [Cardinal.mk_set]
    _ ≤ 2 ^ aleph0 := Cardinal.power_le_power_left (by norm_num) hBcard

private lemma pseudocompact_of_starCompact (X : Type) [TopologicalSpace X]
    (hSC : OMA.S_mo_120922_c2.StarCompact X) (f : X → ℝ) (hf : Continuous f) :
    ∃ M : ℝ, ∀ x : X, |f x| ≤ M := by
  let 𝒰 : Set (Set X) := Set.range fun n : ℤ => f ⁻¹' Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1)
  have hUo : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨n, rfl⟩
    exact isOpen_Ioo.preimage hf
  have hUcov : ⋃₀ 𝒰 = Set.univ := by
    ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    refine ⟨f ⁻¹' Set.Ioo ((⌊f x⌋ : ℝ) - 1) ((⌊f x⌋ : ℝ) + 1), ⟨⌊f x⌋, rfl⟩, ?_⟩
    exact ⟨by linarith [Int.floor_le (f x)], by linarith [Int.lt_floor_add_one (f x)]⟩
  obtain ⟨K, hKcomp, hKcov⟩ := hSC 𝒰 hUo hUcov
  obtain ⟨R, hR⟩ := (hKcomp.image hf).isBounded.subset_closedBall 0
  refine ⟨max R 0 + 2, fun x => ?_⟩
  obtain ⟨U, ⟨n, rfl⟩, hxU, z, hzU, hzK⟩ := hKcov x
  have hfz : |f z| ≤ R := by
    have := hR ⟨z, hzK, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using this
  have hdiff : |f x - f z| ≤ 2 := by
    rw [abs_le]
    have hx1 : (n : ℝ) - 1 < f x := hxU.1
    have hx2 : f x < (n : ℝ) + 1 := hxU.2
    have hz1 : (n : ℝ) - 1 < f z := hzU.1
    have hz2 : f z < (n : ℝ) + 1 := hzU.2
    constructor <;> linarith
  have htri : |f x| ≤ |f x - f z| + |f z| := by
    calc |f x| = |(f x - f z) + f z| := by ring_nf
      _ ≤ |f x - f z| + |f z| := abs_add_le _ _
  linarith [le_max_left R 0]

end OMA.P_120922

theorem OMA.solution : type_of% @OMA.S_mo_120922_c2.main :=
  ⟨OMA.P_120922.parent_main,
   OMA.P_120922.metric_starCompact_le_continuum,
   OMA.P_120922.countablyCompact_isGδ_diagonal,
   OMA.P_120922.schneider_compact_t2_isGδ_diagonal,
   OMA.P_120922.pseudocompact_of_starCompact⟩
