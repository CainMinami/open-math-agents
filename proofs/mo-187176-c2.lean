import OMAStatements.S_mo_187176_c2

namespace OMA.P_187176

abbrev Cantor := ℕ → Bool
abbrev X0 := Cantor ⊕ Unit

private def cantorSumSelf : Cantor ≃ₜ (Cantor ⊕ Cantor) where
  toFun f := if f 0 then Sum.inr (fun n => f (n + 1)) else Sum.inl (fun n => f (n + 1))
  invFun s := match s with
    | Sum.inl g => fun n => Nat.casesOn n false g
    | Sum.inr g => fun n => Nat.casesOn n true g
  left_inv f := by
    funext n
    cases h0 : f 0 <;> cases n <;> simp [h0]
  right_inv s := by
    cases s <;> simp
  continuous_toFun := by
    have h0 : Continuous (fun f : Cantor => f 0) := continuous_apply 0
    have htail : Continuous (fun f : Cantor => fun n : ℕ => f (n + 1)) :=
      continuous_pi fun n => continuous_apply (n + 1)
    rw [continuous_def]
    intro U hU
    rw [isOpen_sum_iff] at hU
    have hpre : (fun f : Cantor =>
        if f 0 then Sum.inr (fun n => f (n + 1)) else Sum.inl (fun n => f (n + 1))) ⁻¹' U =
        ({f : Cantor | f 0 = false} ∩ (fun f : Cantor => fun n => f (n + 1)) ⁻¹' (Sum.inl ⁻¹' U)) ∪
        ({f : Cantor | f 0 = true} ∩ (fun f : Cantor => fun n => f (n + 1)) ⁻¹' (Sum.inr ⁻¹' U)) := by
      ext f; cases h : f 0 <;> simp [h]
    rw [hpre]
    exact (((isOpen_discrete {false}).preimage h0).inter (hU.1.preimage htail)).union
      (((isOpen_discrete {true}).preimage h0).inter (hU.2.preimage htail))
  continuous_invFun := by
    refine continuous_sum_dom.mpr ⟨continuous_pi fun n => ?_, continuous_pi fun n => ?_⟩
    · cases n with
      | zero => exact continuous_const
      | succ n => exact continuous_apply n
    · cases n with
      | zero => exact continuous_const
      | succ n => exact continuous_apply n

private def cantorProdSelf : Cantor ≃ₜ (Cantor × Cantor) where
  toFun f := (fun n => f (2 * n), fun n => f (2 * n + 1))
  invFun p n := if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)
  left_inv f := by
    funext n
    by_cases h : n % 2 = 0
    · simp [h, show 2 * (n / 2) = n by omega]
    · simp [h, show 2 * (n / 2) + 1 = n by omega]
  right_inv p := by
    ext n <;> simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega,
      show (2 * n + 1) / 2 = n by omega]
  continuous_toFun :=
    (continuous_pi fun n => continuous_apply (2 * n)).prodMk
      (continuous_pi fun n => continuous_apply (2 * n + 1))
  continuous_invFun := by
    refine continuous_pi fun n => ?_
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]
      exact (continuous_apply (n / 2)).comp continuous_fst
    · simp only [h, ↓reduceIte]
      exact (continuous_apply (n / 2)).comp continuous_snd

private def X0ProdSelf : X0 ≃ₜ (X0 × X0) := by
  let e1 : (X0 × X0) ≃ₜ (((Cantor × Cantor) ⊕ Cantor) ⊕ (Cantor ⊕ Unit)) :=
    { toFun := fun p => match p with
        | (Sum.inl a, Sum.inl b) => Sum.inl (Sum.inl (a, b))
        | (Sum.inl a, Sum.inr ()) => Sum.inl (Sum.inr a)
        | (Sum.inr (), Sum.inl b) => Sum.inr (Sum.inl b)
        | (Sum.inr (), Sum.inr ()) => Sum.inr (Sum.inr ())
      invFun := Sum.elim
        (Sum.elim (fun p => (Sum.inl p.1, Sum.inl p.2))
                  (fun a => (Sum.inl a, Sum.inr ())))
        (Sum.elim (fun b => (Sum.inr (), Sum.inl b))
                  (fun _ => (Sum.inr (), Sum.inr ())))
      left_inv := fun p => by rcases p with ⟨a | ⟨⟩, b | ⟨⟩⟩ <;> rfl
      right_inv := fun s => by rcases s with (⟨a, b⟩ | a) | (b | ⟨⟩) <;> rfl
      continuous_toFun := by
        rw [continuous_def]
        intro U hU
        have hopen_l : IsOpen {p : X0 × X0 | ∃ a b, p = (Sum.inl a, Sum.inl b) ∧ Sum.inl (Sum.inl (a, b)) ∈ U} := by
          have hll : IsOpen (Sum.inl ⁻¹' (Sum.inl ⁻¹' U) : Set (Cantor × Cantor)) :=
            (isOpen_sum_iff.mp (isOpen_sum_iff.mp hU).1).1
          have h1 : IsOpen (Prod.map (Sum.inl : Cantor → X0) (Sum.inl : Cantor → X0) ''
              (Sum.inl ⁻¹' (Sum.inl ⁻¹' U))) :=
            (isOpenMap_inl.prodMap isOpenMap_inl) _ hll
          convert h1 using 1; ext ⟨x, y⟩; cases x <;> cases y <;> simp
        have hopen_lr : IsOpen {p : X0 × X0 | ∃ a, p = (Sum.inl a, Sum.inr ()) ∧ Sum.inl (Sum.inr a) ∈ U} := by
          have hlr : IsOpen (Sum.inr ⁻¹' (Sum.inl ⁻¹' U) : Set Cantor) :=
            (isOpen_sum_iff.mp (isOpen_sum_iff.mp hU).1).2
          have h1 : IsOpen (((Sum.inl : Cantor → X0) '' (Sum.inr ⁻¹' (Sum.inl ⁻¹' U))) ×ˢ
              ((Sum.inr : Unit → X0) '' (Set.univ : Set Unit))) :=
            (isOpenMap_inl _ hlr).prod (isOpenMap_inr _ isOpen_univ)
          convert h1 using 1; ext ⟨x, y⟩; cases x <;> cases y <;> simp
        have hopen_rl : IsOpen {p : X0 × X0 | ∃ b, p = (Sum.inr (), Sum.inl b) ∧ Sum.inr (Sum.inl b) ∈ U} := by
          have := (isOpen_sum_iff.mp (isOpen_sum_iff.mp hU).2).1
          have h1 : IsOpen (((Sum.inr : Unit → X0) '' (Set.univ : Set Unit)) ×ˢ
              ((Sum.inl : Cantor → X0) '' (Sum.inl ⁻¹' (Sum.inr ⁻¹' U)))) :=
            (isOpenMap_inr _ isOpen_univ).prod (isOpenMap_inl _ this)
          convert h1 using 1; ext ⟨x, y⟩; cases x <;> cases y <;> simp
        have hopen_rr : IsOpen {p : X0 × X0 | p = (Sum.inr (), Sum.inr ()) ∧ Sum.inr (Sum.inr ()) ∈ U} := by
          by_cases hm : Sum.inr (Sum.inr ()) ∈ U
          · have h1 : IsOpen ((Sum.inr '' (Set.univ : Set Unit) : Set X0) ×ˢ (Sum.inr '' (Set.univ : Set Unit) : Set X0)) :=
              (isOpenMap_inr _ isOpen_univ).prod (isOpenMap_inr _ isOpen_univ)
            convert h1 using 1; ext ⟨x, y⟩; cases x <;> cases y <;> simp [hm]
          · convert isOpen_empty using 1; ext ⟨x, y⟩; simp [hm]
        convert ((hopen_l.union hopen_lr).union hopen_rl).union hopen_rr using 1
        ext ⟨x, y⟩; rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> simp
      continuous_invFun := continuous_sum_dom.mpr
        ⟨continuous_sum_dom.mpr
          ⟨(continuous_inl.comp continuous_fst).prodMk (continuous_inl.comp continuous_snd),
           continuous_inl.prodMk continuous_const⟩,
         continuous_sum_dom.mpr
          ⟨continuous_const.prodMk continuous_inl,
           continuous_const⟩⟩ }
  let e2 : (((Cantor × Cantor) ⊕ Cantor) ⊕ (Cantor ⊕ Unit)) ≃ₜ X0 :=
    ((((cantorProdSelf.symm.sumCongr (Homeomorph.refl Cantor)).trans cantorSumSelf.symm).sumCongr
      (Homeomorph.refl (Cantor ⊕ Unit))).trans
        (Homeomorph.sumAssoc Cantor Cantor Unit).symm).trans
          (cantorSumSelf.symm.sumCongr (Homeomorph.refl Unit))
  exact (e1.trans e2).symm

private def X0PowFin (n : ℕ) : X0 ≃ₜ (Fin (n + 1) → X0) := by
  induction n with
  | zero =>
    exact (Homeomorph.funUnique (Fin 1) X0).symm
  | succ n ih =>
    let econs : (X0 × (Fin (n + 1) → X0)) ≃ₜ (Fin (n + 2) → X0) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by funext i; exact Fin.cases (by simp) (fun j => by simp) i
        continuous_toFun := continuous_pi fun i =>
          Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
        continuous_invFun := (continuous_apply 0).prodMk
          (continuous_pi fun j => continuous_apply j.succ) }
    exact X0ProdSelf.trans (((Homeomorph.refl X0).prodCongr ih).trans econs)

private lemma X0_pow_fintype (I : Type) [Fintype I] [Nonempty I] :
    Nonempty (X0 ≃ₜ (I → X0)) := by
  have hpos : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 := ⟨Fintype.card I - 1, by omega⟩
  let e : I ≃ Fin (n + 1) := (Fintype.equivFin I).trans (finCongr hn)
  let ef : (Fin (n + 1) → X0) ≃ₜ (I → X0) :=
    { toFun := fun f i => f (e i)
      invFun := fun g j => g (e.symm j)
      left_inv := fun f => by funext j; simp
      right_inv := fun g => by funext i; simp
      continuous_toFun := continuous_pi fun i => continuous_apply (e i)
      continuous_invFun := continuous_pi fun j => continuous_apply (e.symm j) }
  exact ⟨(X0PowFin n).trans ef⟩

private lemma exists_countable_separating_clopen (B : Type)
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [SecondCountableTopology B]
    [TotallyDisconnectedSpace B] [Nontrivial B] :
    ∃ c : ℕ → Set B, (∀ n, IsClopen (c n)) ∧
      ∀ x y : B, x ≠ y → ∃ n, x ∈ c n ∧ y ∉ c n := by
  obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis B
  let S : Set (Set B × Set B) :=
    {p | p.1 ∈ ℬ ∧ p.2 ∈ ℬ ∧ ∃ C : Set B, IsClopen C ∧ p.1 ⊆ C ∧ C ⊆ p.2}
  have hS_cnt : S.Countable :=
    (hℬ_cnt.prod hℬ_cnt).mono fun p hp => Set.mem_prod.mpr ⟨hp.1, hp.2.1⟩
  have hsep_cl : ∀ x y : B, x ≠ y → ∃ U₁ U₂ C : Set B,
      U₁ ∈ ℬ ∧ U₂ ∈ ℬ ∧ IsClopen C ∧ U₁ ⊆ C ∧ C ⊆ U₂ ∧ x ∈ U₁ ∧ y ∉ U₂ := by
    intro x y hxy
    obtain ⟨V, hVcl, hxV, hyV⟩ := totallySeparatedSpace_iff_exists_isClopen.mp inferInstance hxy
    obtain ⟨U₂, hU₂B, hxU₂, hU₂V⟩ := hℬ_basis.exists_subset_of_mem_open hxV hVcl.isOpen
    obtain ⟨F, hFnhds, hFcl, hFU₂⟩ := exists_mem_nhds_isClosed_subset
      ((hℬ_basis.isOpen hU₂B).mem_nhds hxU₂)
    have hWopen : IsOpen (interior F) := isOpen_interior
    have hxW : x ∈ interior F := mem_interior_iff_mem_nhds.mpr hFnhds
    obtain ⟨U₁, hU₁B, hxU₁, hU₁W⟩ := hℬ_basis.exists_subset_of_mem_open hxW hWopen
    have hcl_sub : closure U₁ ⊆ U₂ :=
      (closure_minimal (hU₁W.trans interior_subset) hFcl).trans hFU₂
    obtain ⟨C, hCcl, hUC, hCU⟩ := exists_clopen_of_closed_subset_open isClosed_closure
      (hℬ_basis.isOpen hU₂B) hcl_sub
    exact ⟨U₁, U₂, C, hU₁B, hU₂B, hCcl, subset_closure.trans hUC, hCU, hxU₁,
      fun hy => hyV (hU₂V hy)⟩
  obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne B
  obtain ⟨U₁₀, U₂₀, C₀, h1₀, h2₀, hC₀, hlo₀, hhi₀, _, _⟩ := hsep_cl x₀ y₀ hne₀
  have hSne : S.Nonempty := ⟨(U₁₀, U₂₀), h1₀, h2₀, C₀, hC₀, hlo₀, hhi₀⟩
  obtain ⟨e, he⟩ := hS_cnt.exists_eq_range hSne
  have hch : ∀ n : ℕ, ∃ C : Set B, IsClopen C ∧ (e n).1 ⊆ C ∧ C ⊆ (e n).2 := by
    intro n
    have hmem : e n ∈ S := by rw [he]; exact Set.mem_range_self n
    exact hmem.2.2
  choose c hc_cl hc_lo hc_hi using hch
  refine ⟨c, hc_cl, fun x y hxy => ?_⟩
  obtain ⟨U₁, U₂, C, hU₁B, hU₂B, hCcl, hUC, hCU, hxU₁, hyU₂⟩ := hsep_cl x y hxy
  have hpS : (U₁, U₂) ∈ S := ⟨hU₁B, hU₂B, C, hCcl, hUC, hCU⟩
  rw [he] at hpS
  obtain ⟨n, hn⟩ := hpS
  exact ⟨n, hc_lo n (by rw [hn]; exact hxU₁), fun hy => hyU₂ (by
    have hy2 : y ∈ (e n).2 := hc_hi n hy
    rw [hn] at hy2; exact hy2)⟩

private lemma split_clopen {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TotallyDisconnectedSpace B] (hnoiso : ∀ b : B, ¬IsOpen ({b} : Set B))
    (c : Set B) (hc : IsClopen c) (U : Set B) (hU : IsClopen U ∧ U.Nonempty) :
    ∃ U₀ U₁ : Set B,
      IsClopen U₀ ∧ U₀.Nonempty ∧ IsClopen U₁ ∧ U₁.Nonempty ∧
      Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = U ∧
      ((U ∩ c).Nonempty → (U \ c).Nonempty → U₀ = U \ c ∧ U₁ = U ∩ c) := by
  by_cases h : (U ∩ c).Nonempty ∧ (U \ c).Nonempty
  · refine ⟨U \ c, U ∩ c, hU.1.diff hc, h.2, hU.1.inter hc, h.1, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    · exact Set.disjoint_left.mpr fun _ hx1 hx2 => hx1.2 hx2.2
    · ext x; by_cases hxc : x ∈ c <;> simp
  · obtain ⟨x, hxU⟩ := hU.2
    have hne_ex : ∃ y ∈ U, y ≠ x := by
      by_contra hall
      push Not at hall
      have hsub : U = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hxU, hall⟩
      exact hnoiso x (hsub ▸ hU.1.isOpen)
    obtain ⟨y, hyU, hyx⟩ := hne_ex
    obtain ⟨V, hVcl, hxV, hyV⟩ := totallySeparatedSpace_iff_exists_isClopen.mp inferInstance hyx.symm
    refine ⟨U \ V, U ∩ V, hU.1.diff hVcl, ⟨y, hyU, hyV⟩, hU.1.inter hVcl, ⟨x, hxU, hxV⟩,
      Set.disjoint_left.mpr fun _ hx1 hx2 => hx1.2 hx2.2,
      by ext z; by_cases hzv : z ∈ V <;> simp,
      fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

private lemma cantor_homeo_of_compact_t2_tot_disc (B : Type)
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [SecondCountableTopology B]
    [TotallyDisconnectedSpace B] [Nonempty B]
    (hnoiso : ∀ b : B, ¬IsOpen ({b} : Set B)) :
    Nonempty (B ≃ₜ Cantor) := by
  have : Nontrivial B := by
    obtain ⟨x⟩ := ‹Nonempty B›
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : ({x} : Set B) = Set.univ := by ext y; simp [Subsingleton.elim y x]
    exact hnoiso x (this ▸ isOpen_univ)
  obtain ⟨c, hc_cl, hc_sep⟩ := exists_countable_separating_clopen B
  -- Build clopen partition P n : (Fin n → Bool) → Set B recursively
  let step : (n : ℕ) → (U : {S : Set B // IsClopen S ∧ S.Nonempty}) →
      {S : Set B // IsClopen S ∧ S.Nonempty} × {S : Set B // IsClopen S ∧ S.Nonempty} :=
    fun n U =>
      let h := split_clopen hnoiso (c n) (hc_cl n) U.1 U.2
      let U₀ := Classical.choose h
      let h' := Classical.choose_spec h
      let U₁ := Classical.choose h'
      let hs := Classical.choose_spec h'
      (⟨U₀, hs.1, hs.2.1⟩, ⟨U₁, hs.2.2.1, hs.2.2.2.1⟩)
  have hstep_spec : ∀ n U,
      Disjoint (step n U).1.1 (step n U).2.1 ∧
      (step n U).1.1 ∪ (step n U).2.1 = U.1 ∧
      ((U.1 ∩ c n).Nonempty → (U.1 \ c n).Nonempty →
        (step n U).1.1 = U.1 \ c n ∧ (step n U).2.1 = U.1 ∩ c n) := by
    intro n U
    dsimp only [step]
    exact (Classical.choose_spec (Classical.choose_spec (split_clopen hnoiso (c n) (hc_cl n) U.1 U.2))).2.2.2.2
  let P : (n : ℕ) → (Fin n → Bool) → {S : Set B // IsClopen S ∧ S.Nonempty} :=
    Nat.rec
      (fun _ => ⟨Set.univ, isClopen_univ, Set.univ_nonempty⟩)
      (fun n Pn w =>
        let p := step n (Pn (Fin.init w))
        if w (Fin.last n) then p.2 else p.1)
  have hP_sub : ∀ n (w : Fin (n + 1) → Bool), (P (n + 1) w).1 ⊆ (P n (Fin.init w)).1 := by
    intro n w
    have hs := (hstep_spec n (P n (Fin.init w))).2.1
    dsimp only [P]
    split_ifs
    · rw [← hs]; exact Set.subset_union_right
    · rw [← hs]; exact Set.subset_union_left
  have hP_cover : ∀ n (b : B), ∃ w : Fin n → Bool, b ∈ (P n w).1 := by
    intro n b
    induction n with
    | zero => exact ⟨Fin.elim0, Set.mem_univ b⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      have hs := (hstep_spec n (P n w)).2.1
      rw [← hs] at hw
      rcases hw with h0 | h1
      · let wf : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) w false
        have hinit : Fin.init wf = w := by funext i; simp [wf, Fin.init_def]
        have hlast : wf (Fin.last n) = false := by simp [wf]
        refine ⟨wf, ?_⟩
        change b ∈ (if wf (Fin.last n) then (step n (P n (Fin.init wf))).2
          else (step n (P n (Fin.init wf))).1).1
        rw [hlast, hinit]; exact h0
      · let wt : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) w true
        have hinit : Fin.init wt = w := by funext i; simp [wt, Fin.init_def]
        have hlast : wt (Fin.last n) = true := by simp [wt]
        refine ⟨wt, ?_⟩
        change b ∈ (if wt (Fin.last n) then (step n (P n (Fin.init wt))).2
          else (step n (P n (Fin.init wt))).1).1
        rw [hlast, hinit]; exact h1
  have hP_disj : ∀ n (w₁ w₂ : Fin n → Bool), w₁ ≠ w₂ →
      Disjoint (P n w₁).1 (P n w₂).1 := by
    intro n
    induction n with
    | zero => intro w₁ w₂ hne; exact absurd (Subsingleton.elim w₁ w₂) hne
    | succ n ih =>
      intro w₁ w₂ hne
      by_cases hi : Fin.init w₁ = Fin.init w₂
      · have hlast : w₁ (Fin.last n) ≠ w₂ (Fin.last n) := by
          intro hl; apply hne
          funext i
          refine Fin.lastCases hl (fun j => ?_) i
          exact congrFun hi j
        have hd := (hstep_spec n (P n (Fin.init w₁))).1
        change Disjoint
          (if w₁ (Fin.last n) then (step n (P n (Fin.init w₁))).2
            else (step n (P n (Fin.init w₁))).1).1
          (if w₂ (Fin.last n) then (step n (P n (Fin.init w₂))).2
            else (step n (P n (Fin.init w₂))).1).1
        rw [← hi]
        cases h1 : w₁ (Fin.last n) <;> cases h2 : w₂ (Fin.last n)
        · exact absurd (h1.trans h2.symm) hlast
        · exact hd
        · exact hd.symm
        · exact absurd (h1.trans h2.symm) hlast
      · exact (ih _ _ hi).mono (hP_sub n w₁) (hP_sub n w₂)
  have hP_uniq : ∀ n (b : B) (w₁ w₂ : Fin n → Bool),
      b ∈ (P n w₁).1 → b ∈ (P n w₂).1 → w₁ = w₂ := by
    intro n b w₁ w₂ h1 h2
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj n w₁ w₂ hne) h1 h2
  let φ : B → Cantor := fun b n =>
    have := hP_cover (n + 1) b
    (Classical.choose this) (Fin.last n)
  have hφ_mem : ∀ (b : B) (n : ℕ), b ∈ (P n (fun i => φ b i)).1 := by
    intro b n
    induction n with
    | zero => exact Set.mem_univ b
    | succ n ih =>
      let w := Classical.choose (hP_cover (n + 1) b)
      have hw : b ∈ (P (n + 1) w).1 := Classical.choose_spec (hP_cover (n + 1) b)
      have hinit : Fin.init w = (fun i : Fin n => φ b i) :=
        hP_uniq n b (Fin.init w) (fun i => φ b i) (hP_sub n w hw) ih
      have hweq : w = (fun i : Fin (n + 1) => φ b i) := by
        funext i
        refine Fin.lastCases rfl (fun j => ?_) i
        exact congrFun hinit j
      rw [← hweq]
      exact hw
  have hφ_eq_of_mem : ∀ (b : B) (σ : Cantor), (∀ n, b ∈ (P n (fun i => σ i)).1) → φ b = σ := by
    intro b σ hmem
    funext n
    have h := hP_uniq (n + 1) b (fun i => φ b i) (fun i => σ i) (hφ_mem b (n + 1)) (hmem (n + 1))
    exact congrFun h (Fin.last n)
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun n => ?_
    have hpre_true : (fun b : B => φ b n) ⁻¹' {true} =
        ⋃ (w : Fin (n + 1) → Bool) (_ : w (Fin.last n) = true), (P (n + 1) w).1 := by
      ext b
      constructor
      · intro hb
        refine Set.mem_iUnion.mpr ⟨fun i => φ b i, Set.mem_iUnion.mpr ⟨hb, hφ_mem b (n + 1)⟩⟩
      · intro hb
        obtain ⟨w, hb'⟩ := Set.mem_iUnion.mp hb
        obtain ⟨hwl, hbw⟩ := Set.mem_iUnion.mp hb'
        have heq := hP_uniq (n + 1) b (fun i => φ b i) w (hφ_mem b (n + 1)) hbw
        change φ b n = true
        rw [show φ b n = (fun i : Fin (n + 1) => φ b i) (Fin.last n) from rfl, heq, hwl]
    have hpre_false : (fun b : B => φ b n) ⁻¹' {false} =
        ⋃ (w : Fin (n + 1) → Bool) (_ : w (Fin.last n) = false), (P (n + 1) w).1 := by
      ext b
      constructor
      · intro hb
        refine Set.mem_iUnion.mpr ⟨fun i => φ b i, Set.mem_iUnion.mpr ⟨hb, hφ_mem b (n + 1)⟩⟩
      · intro hb
        obtain ⟨w, hb'⟩ := Set.mem_iUnion.mp hb
        obtain ⟨hwl, hbw⟩ := Set.mem_iUnion.mp hb'
        have heq := hP_uniq (n + 1) b (fun i => φ b i) w (hφ_mem b (n + 1)) hbw
        change φ b n = false
        rw [show φ b n = (fun i : Fin (n + 1) => φ b i) (Fin.last n) from rfl, heq, hwl]
    rw [continuous_def]
    intro U _
    have hopen_t : IsOpen ((fun b : B => φ b n) ⁻¹' {true}) := by
      rw [hpre_true]
      exact isOpen_iUnion fun w => isOpen_iUnion fun _ => (P (n + 1) w).2.1.isOpen
    have hopen_f : IsOpen ((fun b : B => φ b n) ⁻¹' {false}) := by
      rw [hpre_false]
      exact isOpen_iUnion fun w => isOpen_iUnion fun _ => (P (n + 1) w).2.1.isOpen
    have hU : U = ∅ ∨ U = {true} ∨ U = {false} ∨ U = Set.univ := by
      by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
      · right; right; right; ext x; cases x <;> simp [ht, hf]
      · right; left; ext x; cases x <;> simp [ht, hf]
      · right; right; left; ext x; cases x <;> simp [ht, hf]
      · left; ext x; cases x <;> simp [ht, hf]
    rcases hU with rfl | rfl | rfl | rfl
    · exact isOpen_empty
    · exact hopen_t
    · exact hopen_f
    · exact isOpen_univ
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨n, hxc, hyc⟩ := hc_sep x y hne
    have hxU : x ∈ (P n (fun i => φ x i)).1 := hφ_mem x n
    have hyU : y ∈ (P n (fun i => φ x i)).1 := by rw [hxy]; exact hφ_mem y n
    have hs := (hstep_spec n (P n (fun i => φ x i))).2.2 ⟨x, hxU, hxc⟩ ⟨y, hyU, hyc⟩
    have hx1 : x ∈ (P (n + 1) (fun i => φ x i)).1 := hφ_mem x (n + 1)
    have hy1 : y ∈ (P (n + 1) (fun i => φ x i)).1 := by rw [hxy]; exact hφ_mem y (n + 1)
    have hinit : Fin.init (fun i : Fin (n + 1) => φ x i) = fun i : Fin n => φ x i := rfl
    change x ∈ (if φ x n then (step n (P n (fun i => φ x i))).2
      else (step n (P n (fun i => φ x i))).1).1 at hx1
    change y ∈ (if φ x n then (step n (P n (fun i => φ x i))).2
      else (step n (P n (fun i => φ x i))).1).1 at hy1
    cases hbit : φ x n
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, hs.1] at hx1
      exact hx1.2 hxc
    · simp only [hbit, ↓reduceIte, hs.2] at hy1
      exact hyc hy1.2
  have hφ_surj : Function.Surjective φ := by
    intro σ
    have hanti : Antitone (fun n => (P n (fun i => σ i)).1) :=
      antitone_nat_of_succ_le fun n => hP_sub n (fun i => σ i)
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (P n (fun i => σ i)).1)
      (fun n => hP_sub n (fun i => σ i))
      (fun n => (P n (fun i => σ i)).2.2)
      ((P 0 (fun i => σ i)).2.1.isClosed.isCompact)
      (fun n => (P n (fun i => σ i)).2.1.isClosed)
    exact ⟨b, hφ_eq_of_mem b σ (Set.mem_iInter.mp hb)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩) hφ_cont⟩

private lemma isolated_unique_X0 :
    ∀ x : X0, IsOpen ({x} : Set X0) → x = Sum.inr () := by
  intro x hx
  cases x with
  | inr u => cases u; rfl
  | inl f =>
    have hopen : IsOpen ({f} : Set Cantor) := by
      have : Sum.inl ⁻¹' ({Sum.inl f} : Set X0) = {f} := by ext g; simp
      rw [← this]
      exact hx.preimage continuous_inl
    rw [isOpen_pi_iff] at hopen
    obtain ⟨S, U, hU, hsub⟩ := hopen f (Set.mem_singleton f)
    let k : ℕ := (S.sup id) + 1
    have hk : k ∉ S := fun hm => by
      have := Finset.le_sup (f := id) hm
      dsimp only [id, k] at this; omega
    let g : Cantor := Function.update f k (!(f k))
    have hg : g ∈ Set.pi (S : Set ℕ) U := by
      intro i hi
      have hne : i ≠ k := fun heq => hk (heq ▸ hi)
      simp only [g, Function.update_of_ne hne]
      exact (hU i hi).2
    have heq : g = f := hsub hg
    have hfk : g k = f k := congrFun heq k
    simp only [g, Function.update_self] at hfk
    cases h : f k <;> simp [h] at hfk

private lemma X0_no_atomic_base (A : Type) [TopologicalSpace A] (J : Type)
    (he : Nonempty (X0 ≃ₜ (J → A))) :
    Nonempty (A ≃ₜ X0) ∧ Nonempty (A ≃ₜ (Fin 2 → A)) := by
  classical
  obtain ⟨e⟩ := he
  have hJne : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton (J → A) := inferInstance
    have : Subsingleton X0 := e.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton X0
  obtain ⟨j₀⟩ := hJne
  have hA_ret : Function.LeftInverse (fun g : J → A => g j₀) (fun a : A => fun _ : J => a) :=
    fun _ => rfl
  have hc_cont : Continuous (fun a : A => fun _ : J => a) := continuous_pi fun _ => continuous_id
  have hev_cont : Continuous (fun g : J → A => g j₀) := continuous_apply j₀
  have hc_ind : Topology.IsInducing (fun a : A => fun _ : J => a) := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp hc_cont) ?_⟩
    intro U hU
    refine ⟨(fun g : J → A => g j₀) ⁻¹' U, hU.preimage hev_cont, rfl⟩
  have : CompactSpace (J → A) := e.compactSpace
  have : T2Space (J → A) := e.t2Space
  have : SecondCountableTopology (J → A) := e.symm.isInducing.secondCountableTopology
  have : TotallyDisconnectedSpace (J → A) :=
    ⟨fun s _ hs => by
      have him : IsPreconnected (e.symm '' s) := hs.image e.symm e.symm.continuous.continuousOn
      have hsub : (e.symm '' s).Subsingleton :=
        TotallyDisconnectedSpace.isTotallyDisconnected_univ (e.symm '' s) (Set.subset_univ _) him
      intro x hx y hy
      exact e.symm.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩
  have : CompactSpace A := ⟨by
    have : (fun g : J → A => g j₀) '' Set.univ = Set.univ := by
      ext a; exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨fun _ => a, Set.mem_univ _, rfl⟩⟩
    rw [← this]
    exact isCompact_univ.image hev_cont⟩
  have : T2Space A := T2Space.of_injective_continuous hA_ret.injective hc_cont
  have : SecondCountableTopology A := hc_ind.secondCountableTopology
  have : TotallyDisconnectedSpace A :=
    ⟨fun s _ hs => by
      have him : IsPreconnected ((fun a : A => fun _ : J => a) '' s) :=
        hs.image _ hc_cont.continuousOn
      have hsub : ((fun a : A => fun _ : J => a) '' s).Subsingleton :=
        TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) him
      intro x hx y hy
      exact hA_ret.injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (J → A) := inferInstance
    have : Subsingleton X0 := e.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton X0
  have hAX : Nonempty (A ≃ₜ X0) := by
    by_cases hJ : Subsingleton J
    · let : Unique J := uniqueOfSubsingleton j₀
      exact ⟨(Homeomorph.funUnique J A).symm.trans e.symm⟩
    · have hJnt : Nontrivial J := not_subsingleton_iff_nontrivial.mp hJ
      let f₀ : J → A := e (Sum.inr ())
      have hf₀_open : IsOpen ({f₀} : Set (J → A)) := by
        have hopen_x : IsOpen ({Sum.inr ()} : Set X0) :=
          isOpen_sum_iff.mpr ⟨by
            have : Sum.inl ⁻¹' ({Sum.inr ()} : Set X0) = (∅ : Set Cantor) := by
              ext f; simp
            rw [this]; exact isOpen_empty, isOpen_discrete _⟩
        have : e.symm ⁻¹' ({Sum.inr ()} : Set X0) = {f₀} := by
          ext g; constructor
          · intro hg; exact e.symm.injective (by simpa [f₀] using hg)
          · intro hg; rw [hg]; simp [f₀]
        rw [← this]
        exact hopen_x.preimage e.symm.continuous
      rw [isOpen_pi_iff] at hf₀_open
      obtain ⟨S, U, hU, hsub⟩ := hf₀_open f₀ (Set.mem_singleton f₀)
      have hallS : ∀ j : J, j ∈ S := by
        intro j
        by_contra hnot
        obtain ⟨a, ha⟩ := exists_ne (f₀ j)
        let g : J → A := Function.update f₀ j a
        have hg : g ∈ Set.pi (S : Set J) U := by
          intro i hi
          have hne : i ≠ j := fun heq => hnot (heq ▸ hi)
          simp only [g, Function.update_of_ne hne]
          exact (hU i hi).2
        exact ha (by simpa [g] using congrFun (hsub hg) j)
      let : Fintype J := ⟨S, hallS⟩
      have hiso_f0 : ∀ j : J, IsOpen ({f₀ j} : Set A) := by
        intro j
        have hUeq : U j = {f₀ j} := by
          ext a
          constructor
          · intro ha
            let g : J → A := Function.update f₀ j a
            have hg : g ∈ Set.pi (S : Set J) U := by
              intro i hi
              by_cases hij : i = j
              · subst hij; simpa [g] using ha
              · simp only [g, Function.update_of_ne hij]; exact (hU i hi).2
            simpa [g] using congrFun (hsub hg) j
          · intro ha; rw [ha]; exact (hU j (hallS j)).2
        rw [← hUeq]
        exact (hU j (hallS j)).1
      let a₀ : A := f₀ j₀
      have ha₀_iso : IsOpen ({a₀} : Set A) := hiso_f0 j₀
      have huniq_iso : ∀ a : A, IsOpen ({a} : Set A) → a = a₀ := by
        intro a ha
        have hconst_open : IsOpen ({fun _ : J => a} : Set (J → A)) := by
          have : ({fun _ : J => a} : Set (J → A)) = ⋂ j : J, (fun g : J → A => g j) ⁻¹' {a} := by
            ext g; simp [funext_iff]
          rw [this]
          exact isOpen_iInter_of_finite fun j => ha.preimage (continuous_apply j)
        have hx_open : IsOpen ({e.symm (fun _ : J => a)} : Set X0) := by
          have : e ⁻¹' ({fun _ : J => a} : Set (J → A)) = {e.symm (fun _ : J => a)} := by
            ext x; constructor
            · intro hx; exact e.injective (by simpa using hx)
            · intro hx; rw [hx]; simp
          rw [← this]
          exact hconst_open.preimage e.continuous
        have hx_eq : e.symm (fun _ : J => a) = Sum.inr () := isolated_unique_X0 _ hx_open
        have hfeq : (fun _ : J => a) = f₀ := by
          have := congrArg e hx_eq
          simpa [f₀] using this
        exact congrFun hfeq j₀
      let B := {a : A // a ≠ a₀}
      have : Nonempty B := by
        obtain ⟨a, ha⟩ := exists_ne a₀
        exact ⟨⟨a, ha⟩⟩
      have hB_closed : IsClosed ({a₀}ᶜ : Set A) := ha₀_iso.isClosed_compl
      have : CompactSpace B := isCompact_iff_compactSpace.mp hB_closed.isCompact
      have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
      have hB_open : IsOpen ({a₀}ᶜ : Set A) := isClosed_singleton.isOpen_compl
      have hB_noiso : ∀ b : B, ¬IsOpen ({b} : Set B) := by
        intro b hb
        have hopenA : IsOpen ({b.1} : Set A) := by
          have := IsOpen.isOpenMap_subtype_val hB_open _ hb
          have heq : (Subtype.val '' ({b} : Set B) : Set A) = {b.1} := by
            ext x; simp
          exact heq ▸ this
        exact b.2 (huniq_iso b.1 hopenA)
      obtain ⟨eB⟩ := cantor_homeo_of_compact_t2_tot_disc B hB_noiso
      let eAB : A ≃ₜ (B ⊕ Unit) :=
        { toFun := fun a =>
            if h : a = a₀ then Sum.inr () else Sum.inl ⟨a, h⟩
          invFun := fun s => match s with
            | Sum.inl b => b.1
            | Sum.inr () => a₀
          left_inv := fun a => by by_cases h : a = a₀ <;> simp [h]
          right_inv := fun s => by cases s with
            | inl b => simp [b.2]
            | inr u => cases u; simp
          continuous_toFun := by
            rw [continuous_def]
            intro W hW
            rw [isOpen_sum_iff] at hW
            have hpre : (fun a : A => if h : a = a₀ then Sum.inr () else Sum.inl ⟨a, h⟩) ⁻¹' W =
                (Subtype.val '' (Sum.inl ⁻¹' W)) ∪
                (if Sum.inr () ∈ W then {a₀} else ∅) := by
              ext a
              by_cases ha : a = a₀
              · subst ha
                constructor
                · intro h; right
                  have hm : Sum.inr () ∈ W := by simpa using h
                  simp [hm]
                · rintro (⟨b, _, hb⟩ | h)
                  · exact absurd hb b.2
                  · by_cases hm : Sum.inr () ∈ W <;> simp [hm] at h ⊢
              · constructor
                · intro h; left; refine ⟨⟨a, ha⟩, ?_, rfl⟩; simpa [ha] using h
                · rintro (⟨b, hb, hba⟩ | h)
                  · have : b = ⟨a, ha⟩ := Subtype.ext hba
                    subst this; simpa [ha] using hb
                  · by_cases hm : Sum.inr () ∈ W <;> simp [hm, ha] at h
            rw [hpre]
            refine (IsOpen.isOpenMap_subtype_val hB_open _ hW.1).union ?_
            split_ifs
            · exact ha₀_iso
            · exact isOpen_empty
          continuous_invFun := continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_const⟩ }
      exact ⟨eAB.trans (eB.sumCongr (Homeomorph.refl Unit))⟩
  obtain ⟨eAX⟩ := hAX
  have hFin2 : Nonempty (A ≃ₜ (Fin 2 → A)) := by
    let e2 : (X0 × X0) ≃ₜ (Fin 2 → X0) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by funext i; fin_cases i <;> rfl
        continuous_toFun := continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_snd
        continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
    exact ⟨eAX.trans (X0ProdSelf.trans (e2.trans (Homeomorph.piCongrRight fun _ => eAX.symm)))⟩
  exact ⟨⟨eAX⟩, hFin2⟩

end OMA.P_187176

theorem OMA.solution : type_of% @OMA.S_mo_187176_c2.main := by
  refine ⟨?_, inferInstance, inferInstance, inferInstance,
    fun I _ _ => OMA.P_187176.X0_pow_fintype I,
    OMA.P_187176.X0_no_atomic_base⟩
  intro hAll
  obtain ⟨e2⟩ := OMA.P_187176.X0_pow_fintype (Fin 2)
  obtain ⟨A, _, ⟨J, hXJ⟩, hnot⟩ := hAll OMA.P_187176.X0 ⟨Fin 2, inferInstance, ⟨e2⟩⟩
  obtain ⟨_, hA2⟩ := OMA.P_187176.X0_no_atomic_base A J hXJ
  exact hnot ⟨A, inferInstance, Fin 2, inferInstance, hA2⟩
