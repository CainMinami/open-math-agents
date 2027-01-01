import OMAStatements.S_arxiv_2105_09797_c2

namespace OMA.P_arxiv_2105_09797_c2

open OMA.S_arxiv_2105_09797_c2

section Helpers

variable {V W : Type}

private lemma isMinimalDom_iff_pn [DecidableEq V] (G : SimpleGraph V) (D : Finset V) :
    IsMinimalDominating G D ↔
      IsDominating G D ∧
        ∀ u ∈ D, (∀ w ∈ D, w ≠ u → ¬ G.Adj u w) ∨
          (∃ v : V, v ∉ D ∧ G.Adj u v ∧ ∀ w ∈ D, w ≠ u → ¬ G.Adj w v) := by
  constructor
  · rintro ⟨hdom, hmin⟩
    refine ⟨hdom, fun u hu => ?_⟩
    have hnot : ¬ IsDominating G (D.erase u) := hmin (D.erase u) (Finset.erase_ssubset hu)
    unfold IsDominating at hnot
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    obtain ⟨y, hyD, hxy⟩ := hdom x
    by_cases hyu : y = u
    · subst hyu
      rcases hxy with rfl | hadj
      · left
        intro w hw hwu hwa
        exact (hx w (Finset.mem_erase.mpr ⟨hwu, hw⟩)).2 hwa.symm
      · right
        refine ⟨x, ?_, hadj, ?_⟩
        · intro hxD
          exact (hx x (Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl _ (h ▸ hadj), hxD⟩)).1 rfl
        · intro w hw hwu hwa
          exact (hx w (Finset.mem_erase.mpr ⟨hwu, hw⟩)).2 hwa
    · rcases hxy with rfl | hadj
      · exact False.elim ((hx x (Finset.mem_erase.mpr ⟨hyu, hyD⟩)).1 rfl)
      · exact False.elim ((hx y (Finset.mem_erase.mpr ⟨hyu, hyD⟩)).2 hadj)
  · rintro ⟨hdom, hpn⟩
    refine ⟨hdom, fun D' hsub hdom' => ?_⟩
    obtain ⟨u, huD, huD'⟩ := Finset.exists_of_ssubset hsub
    rcases hpn u huD with hiso | ⟨v, hvD, huv, huniq⟩
    · obtain ⟨w, hwD', huw⟩ := hdom' u
      have hwD : w ∈ D := hsub.subset hwD'
      have hwu : w ≠ u := fun h => huD' (h ▸ hwD')
      rcases huw with rfl | hadj
      · exact hwu rfl
      · exact hiso w hwD hwu hadj.symm
    · obtain ⟨w, hwD', hvw⟩ := hdom' v
      have hwD : w ∈ D := hsub.subset hwD'
      have hwu : w ≠ u := fun h => huD' (h ▸ hwD')
      rcases hvw with rfl | hadj
      · exact hvD hwD
      · exact huniq w hwD hwu hadj

private lemma exists_minDomSet [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset V, IsMinDomSet G D := by
  classical
  have hex : ∃ n : ℕ, ∃ D : Finset V, IsDominating G D ∧ D.card = n :=
    ⟨Finset.univ.card, Finset.univ, fun v => ⟨v, Finset.mem_univ v, Or.inl rfl⟩, rfl⟩
  let n := Nat.find hex
  obtain ⟨D, hdom, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hdom, fun D' hdom' => ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨D', hdom', rfl⟩

private lemma isMinDomSet_minimal [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
    (h : IsMinDomSet G D) : IsMinimalDominating G D :=
  ⟨h.1, fun D' hsub hdom' => not_le_of_gt (Finset.card_lt_card hsub) (h.2 D' hdom')⟩

private lemma exists_minimalDom_subset [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
    (hdom : IsDominating G D) : ∃ D' : Finset V, D' ⊆ D ∧ IsMinimalDominating G D' := by
  have aux : ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n → IsDominating G S →
      ∃ D' : Finset V, D' ⊆ S ∧ IsMinimalDominating G D' := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard hSdom
      by_cases hmin : IsMinimalDominating G S
      · exact ⟨S, Finset.Subset.rfl, hmin⟩
      · have hnot : ¬ ∀ D' : Finset V, D' ⊂ S → ¬ IsDominating G D' := fun h => hmin ⟨hSdom, h⟩
        push Not at hnot
        obtain ⟨S', hssub, hS'dom⟩ := hnot
        have hlt : S'.card < n := lt_of_lt_of_le (Finset.card_lt_card hssub) hcard
        obtain ⟨D', hsub', hD'min⟩ := ih S'.card hlt S' le_rfl hS'dom
        exact ⟨D', hsub'.trans hssub.subset, hD'min⟩
  exact aux D.card D le_rfl hdom

private lemma exists_maxIndep_superset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) (hI : IsIndependent G I) :
    ∃ M : Finset V, I ⊆ M ∧ IsMaximalIndependent G M := by
  have aux : ∀ n : ℕ, ∀ S : Finset V, Fintype.card V - S.card ≤ n → IsIndependent G S →
      ∃ M : Finset V, S ⊆ M ∧ IsMaximalIndependent G M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hbound hSind
      by_cases hmax : ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v
      · exact ⟨S, Finset.Subset.rfl, hSind, hmax⟩
      · push Not at hmax
        obtain ⟨v, hvS, hno⟩ := hmax
        have hind' : IsIndependent G (insert v S) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haS <;>
          rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact G.loopless.irrefl _ hab
          · exact hno b hbS hab.symm
          · exact hno a haS hab
          · exact hSind a haS b hbS hab
        have hlt_card : S.card < (insert v S).card := by simp [hvS]
        have hle_univ : (insert v S).card ≤ Fintype.card V := Finset.card_le_univ _
        have hlt : Fintype.card V - (insert v S).card < n := by omega
        obtain ⟨M, hsub, hMmax⟩ := ih _ hlt (insert v S) le_rfl hind'
        exact ⟨M, (Finset.subset_insert v S).trans hsub, hMmax⟩
  exact aux (Fintype.card V - I.card) I le_rfl hI

private lemma isMaxIndep_isMinDom [DecidableEq V] {G : SimpleGraph V} {M : Finset V}
    (h : IsMaximalIndependent G M) : IsMinimalDominating G M := by
  refine (isMinimalDom_iff_pn G M).mpr ⟨?_, fun u hu => Or.inl (fun w hw _ => h.1 u hu w hw)⟩
  intro v
  by_cases hv : v ∈ M
  · exact ⟨v, hv, Or.inl rfl⟩
  · obtain ⟨u, hu, hadj⟩ := h.2 v hv
    exact ⟨u, hu, Or.inr hadj⟩

private lemma exists_neighbor_of_conn_ge2 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    ∃ u : V, G.Adj u v := by
  have hne : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have : Fintype.card V ≤ 1 := by
      have hsub : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨w, hwv⟩ := hne
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact absurd rfl hwv
  | cons hadj _ => exact ⟨_, hadj.symm⟩

private lemma exists_non_support_clean [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ x : V, ∀ y : V, G.Adj x y → ∃ z : V, z ≠ x ∧ G.Adj y z := by
  by_cases hleaf : ∃ x : V, ∃ y : V, G.Adj x y ∧ ∀ z : V, G.Adj x z → z = y
  · obtain ⟨x, y, hxy, huniq⟩ := hleaf
    refine ⟨x, fun y' hy' => ?_⟩
    have hy_eq : y' = y := huniq y' hy'
    subst hy_eq
    by_contra hno
    push Not at hno
    have hex : ∃ w : V, w ≠ x ∧ w ≠ y' := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {x, y'} := by
        intro w _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h : w = x
        · exact Or.inl h
        · exact Or.inr (hall w h)
      have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
      simp only [Finset.card_univ] at hc
      omega
    obtain ⟨w, hwx, hwy⟩ := hex
    obtain ⟨p⟩ := hconn.preconnected x w
    have hmem_walk : ∀ {a b : V} (q : G.Walk a b), a = x ∨ a = y' → b ≠ x → b ≠ y' → False := by
      intro a b q
      induction q with
      | nil => intro ha hbx hby; rcases ha with rfl | rfl <;> contradiction
      | @cons a c b hac q ih =>
        intro ha hbx hby
        rcases ha with rfl | rfl
        · have hcy := huniq c hac
          exact ih (Or.inr hcy) hbx hby
        · have hcx : c = x := by by_contra h; exact hno c h hac
          exact ih (Or.inl hcx) hbx hby
    exact hmem_walk p (Or.inl rfl) hwx hwy
  · push Not at hleaf
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    refine ⟨x, fun y hxy => ?_⟩
    obtain ⟨z, hyz, hzx⟩ := hleaf y x hxy.symm
    exact ⟨z, hzx, hyz⟩

-- (0) Strong product results
private lemma prop_strongdomination [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D₁ : Finset V) (D₂ : Finset W) :
    (IsDominating G D₁ → IsDominating H D₂ → IsDominating (strongProd G H) (D₁ ×ˢ D₂)) ∧
    (IsMinimalDominating G D₁ → IsMinimalDominating H D₂ →
      IsMinimalDominating (strongProd G H) (D₁ ×ˢ D₂)) := by
  have hdom_fn : IsDominating G D₁ → IsDominating H D₂ →
      IsDominating (strongProd G H) (D₁ ×ˢ D₂) := by
    intro h1 h2 ⟨v, w⟩
    obtain ⟨u₁, hu₁, hv⟩ := h1 v
    obtain ⟨u₂, hu₂, hw⟩ := h2 w
    refine ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, ?_⟩
    by_cases heq : (v, w) = (u₁, u₂)
    · exact Or.inl heq
    · refine Or.inr ⟨Ne.symm heq, ?_, ?_⟩
      · exact hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)
      · exact hw.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)
  refine ⟨hdom_fn, fun hm1 hm2 => ?_⟩
  obtain ⟨h1, hp1⟩ := (isMinimalDom_iff_pn G D₁).mp hm1
  obtain ⟨h2, hp2⟩ := (isMinimalDom_iff_pn H D₂).mp hm2
  refine (isMinimalDom_iff_pn (strongProd G H) (D₁ ×ˢ D₂)).mpr ⟨hdom_fn h1 h2, ?_⟩
  intro ⟨u₁, u₂⟩ hu
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
  rcases hp1 u₁ hu₁ with hi1 | ⟨p₁, hp₁D, hap₁, hup₁⟩ <;>
  rcases hp2 u₂ hu₂ with hi2 | ⟨p₂, hp₂D, hap₂, hup₂⟩
  · left
    rintro ⟨w₁, w₂⟩ hw hne ⟨_, ha1, ha2⟩
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hw
    have e1 : w₁ = u₁ := by
      rcases ha1 with h | h
      · exact h.symm
      · by_contra hne1; exact absurd h (hi1 w₁ hw₁ hne1)
    have e2 : w₂ = u₂ := by
      rcases ha2 with h | h
      · exact h.symm
      · by_contra hne2; exact absurd h (hi2 w₂ hw₂ hne2)
    exact hne (Prod.ext e1 e2)
  · right
    refine ⟨(u₁, p₂), fun h => hp₂D (Finset.mem_product.mp h).2,
      ⟨fun h => H.loopless.irrefl _ ((Prod.mk.inj h).2 ▸ hap₂), Or.inl rfl, Or.inr hap₂⟩, ?_⟩
    rintro ⟨w₁, w₂⟩ hw hne ⟨_, ha1, ha2⟩
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hw
    have e1 : w₁ = u₁ := by
      rcases ha1 with h | h
      · exact h
      · by_contra hne1; exact absurd h.symm (hi1 w₁ hw₁ hne1)
    have e2 : w₂ = u₂ := by
      rcases ha2 with h | h
      · dsimp only at h; exact absurd (h ▸ hw₂) hp₂D
      · by_contra hne2; exact absurd h (hup₂ w₂ hw₂ hne2)
    exact hne (Prod.ext e1 e2)
  · right
    refine ⟨(p₁, u₂), fun h => hp₁D (Finset.mem_product.mp h).1,
      ⟨fun h => G.loopless.irrefl _ ((Prod.mk.inj h).1 ▸ hap₁), Or.inr hap₁, Or.inl rfl⟩, ?_⟩
    rintro ⟨w₁, w₂⟩ hw hne ⟨_, ha1, ha2⟩
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hw
    have e1 : w₁ = u₁ := by
      rcases ha1 with h | h
      · dsimp only at h; exact absurd (h ▸ hw₁) hp₁D
      · by_contra hne1; exact absurd h (hup₁ w₁ hw₁ hne1)
    have e2 : w₂ = u₂ := by
      rcases ha2 with h | h
      · exact h
      · by_contra hne2; exact absurd h.symm (hi2 w₂ hw₂ hne2)
    exact hne (Prod.ext e1 e2)
  · right
    refine ⟨(p₁, p₂), fun h => hp₁D (Finset.mem_product.mp h).1,
      ⟨fun h => G.loopless.irrefl _ ((Prod.mk.inj h).1 ▸ hap₁), Or.inr hap₁, Or.inr hap₂⟩, ?_⟩
    rintro ⟨w₁, w₂⟩ hw hne ⟨_, ha1, ha2⟩
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hw
    have e1 : w₁ = u₁ := by
      rcases ha1 with h | h
      · dsimp only at h; exact absurd (h ▸ hw₁) hp₁D
      · by_contra hne1; exact absurd h (hup₁ w₁ hw₁ hne1)
    have e2 : w₂ = u₂ := by
      rcases ha2 with h | h
      · dsimp only at h; exact absurd (h ▸ hw₂) hp₂D
      · by_contra hne2; exact absurd h (hup₂ w₂ hw₂ hne2)
    exact hne (Prod.ext e1 e2)

private lemma lem_strongprojection [Nonempty V] [Nonempty W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hD : IsDominating (strongProd G H) D) :
    (∃ A : Finset V, IsDominating G A ∧ A.card ≤ D.card) ∧
    (∃ B : Finset W, IsDominating H B ∧ B.card ≤ D.card) := by
  constructor
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
    refine ⟨D.image Prod.fst, ?_, Finset.card_image_le⟩
    intro v
    obtain ⟨⟨u₁, u₂⟩, hu, hdom⟩ := hD (v, w₀)
    refine ⟨u₁, Finset.mem_image.mpr ⟨(u₁, u₂), hu, rfl⟩, ?_⟩
    rcases hdom with heq | ⟨_, ha1, _⟩
    · exact Or.inl (congrArg Prod.fst heq)
    · exact ha1.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)
  · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    refine ⟨D.image Prod.snd, ?_, Finset.card_image_le⟩
    intro w
    obtain ⟨⟨u₁, u₂⟩, hu, hdom⟩ := hD (v₀, w)
    refine ⟨u₂, Finset.mem_image.mpr ⟨(u₁, u₂), hu, rfl⟩, ?_⟩
    rcases hdom with heq | ⟨_, _, ha2⟩
    · exact Or.inl (congrArg Prod.snd heq)
    · exact ha2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)

private lemma cor_strong_factors [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hwd : WellDominated (strongProd G H)) :
    WellDominated G ∧ WellDominated H := by
  constructor
  · intro D₁ hmin₁ D₁' hdom₁'
    obtain ⟨D₂, hD₂⟩ := exists_minDomSet H
    have hD₂min := isMinDomSet_minimal hD₂
    have hcard_le : (D₁ ×ˢ D₂).card ≤ (D₁' ×ˢ D₂).card :=
      hwd _ ((prop_strongdomination G H D₁ D₂).2 hmin₁ hD₂min) _
        ((prop_strongdomination G H D₁' D₂).1 hdom₁' hD₂.1)
    simp only [Finset.card_product] at hcard_le
    have hD₂pos : 0 < D₂.card := by
      obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
      obtain ⟨u, hu, _⟩ := hD₂.1 w₀
      exact Finset.card_pos.mpr ⟨u, hu⟩
    exact Nat.le_of_mul_le_mul_right hcard_le hD₂pos
  · intro D₂ hmin₂ D₂' hdom₂'
    obtain ⟨D₁, hD₁⟩ := exists_minDomSet G
    have hD₁min := isMinDomSet_minimal hD₁
    have hcard_le : (D₁ ×ˢ D₂).card ≤ (D₁ ×ˢ D₂').card :=
      hwd _ ((prop_strongdomination G H D₁ D₂).2 hD₁min hmin₂) _
        ((prop_strongdomination G H D₁ D₂').1 hD₁.1 hdom₂')
    simp only [Finset.card_product] at hcard_le
    have hD₁pos : 0 < D₁.card := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      obtain ⟨u, hu, _⟩ := hD₁.1 v₀
      exact Finset.card_pos.mpr ⟨u, hu⟩
    exact Nat.le_of_mul_le_mul_left hcard_le hD₁pos

private lemma thm_strongcomplete_suff (n : ℕ) (hn : 0 < n) [Fintype W] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph W) (hwd : WellDominated H) :
    WellDominated (strongProd (⊤ : SimpleGraph (Fin n)) H) := by
  intro D hmin D' hdom'
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S := D.image Prod.snd
  have hSdom : IsDominating H S := by
    intro w
    obtain ⟨⟨i, u⟩, hiu, hd⟩ := hmin.1 (⟨0, hn⟩, w)
    refine ⟨u, Finset.mem_image.mpr ⟨(i, u), hiu, rfl⟩, ?_⟩
    rcases hd with heq | ⟨_, _, ha2⟩
    · exact Or.inl (congrArg Prod.snd heq)
    · exact ha2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)
  have hp := (isMinimalDom_iff_pn (strongProd (⊤ : SimpleGraph (Fin n)) H) D).mp hmin
  have hS_inj : Set.InjOn Prod.snd (D : Set (Fin n × W)) := by
    rintro ⟨i₁, u₁⟩ h1 ⟨i₂, u₂⟩ h2 heq
    dsimp only at heq
    subst heq
    by_contra hne
    have hi_ne : i₁ ≠ i₂ := fun h => hne (Prod.ext h rfl)
    have hadj : (strongProd (⊤ : SimpleGraph (Fin n)) H).Adj (i₁, u₁) (i₂, u₁) :=
      ⟨hne, Or.inr hi_ne, Or.inl rfl⟩
    rcases hp.2 (i₁, u₁) h1 with hiso | ⟨⟨j, x⟩, hjxD, ha1, hu1⟩
    · exact hiso (i₂, u₁) h2 (Ne.symm hne) hadj
    · apply hu1 (i₂, u₁) h2 (Ne.symm hne)
      refine ⟨fun h => hjxD (h ▸ h2), ?_, ha1.2.2⟩
      by_cases hji : i₂ = j
      · exact Or.inl hji
      · exact Or.inr hji
  have hScard : S.card = D.card := Finset.card_image_of_injOn hS_inj
  have hSmin : IsMinimalDominating H S := by
    refine (isMinimalDom_iff_pn H S).mpr ⟨hSdom, fun u hu => ?_⟩
    obtain ⟨⟨i, u'⟩, hiu, heq⟩ := Finset.mem_image.mp hu
    dsimp only at heq; subst heq
    rcases hp.2 (i, u') hiu with hiso | ⟨⟨j, x⟩, hjxD, ha, hun⟩
    · left
      intro w hw hwu hwa
      obtain ⟨⟨j, w'⟩, hjw, heq'⟩ := Finset.mem_image.mp hw
      dsimp only at heq'; subst heq'
      have hne : (i, u') ≠ (j, w') := fun h => hwu (congrArg Prod.snd h).symm
      refine hiso (j, w') hjw (Ne.symm hne) ⟨hne, ?_, Or.inr hwa⟩
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr hij
    · by_cases hxu : x = u'
      · subst hxu
        left
        intro w hw hwu hwa
        obtain ⟨⟨k, w'⟩, hkw, heq'⟩ := Finset.mem_image.mp hw
        dsimp only at heq'; subst heq'
        have hne_ki : (k, w') ≠ (i, x) := fun h => hwu (congrArg Prod.snd h)
        refine hun (k, w') hkw hne_ki ⟨fun h => ha.1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact absurd hkw hjxD),
          by by_cases h : k = j; exact Or.inl h; exact Or.inr h, Or.inr hwa.symm⟩
      · right
        have hux : H.Adj u' x := ha.2.2.resolve_left (Ne.symm hxu)
        have haux_x : x ∉ S := by
          intro hx
          obtain ⟨⟨k, x'⟩, hkx, heq'⟩ := Finset.mem_image.mp hx
          dsimp only at heq'; subst heq'
          have hki : (k, x') ≠ (i, u') := fun h => hxu (Prod.mk.inj h).2
          exact hun (k, x') hkx hki ⟨fun h => hjxD (h ▸ hkx),
            by by_cases h : k = j; exact Or.inl h; exact Or.inr h, Or.inl rfl⟩
        refine ⟨x, haux_x, hux, fun w hw hwu hwa => ?_⟩
        obtain ⟨⟨k, w'⟩, hkw, heq'⟩ := Finset.mem_image.mp hw
        dsimp only at heq'; subst heq'
        have hne_ki : (k, w') ≠ (i, u') := fun h => hwu (congrArg Prod.snd h)
        refine hun (k, w') hkw hne_ki ⟨fun h => haux_x (Finset.mem_image.mpr ⟨(k, w'), hkw, congrArg Prod.snd h⟩), ?_, Or.inr hwa⟩
        by_cases hkj : k = j
        · exact Or.inl hkj
        · exact Or.inr hkj
  obtain ⟨B, hBdom, hBcard⟩ := (lem_strongprojection (⊤ : SimpleGraph (Fin n)) H D' hdom').2
  calc D.card = S.card := hScard.symm
    _ ≤ B.card := hwd S hSmin B hBdom
    _ ≤ D'.card := hBcard

-- (1) Observation 5
private lemma ob_hereditary [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Finset V) (hwd : WellDominated G) (hM : IsIndependent G M) :
    WellDominated (deleteClosedNbhd G M) := by
  intro D hmin D' hdom'
  let sub_pred : V → Prop := fun v => v ∉ M ∧ ∀ u ∈ M, ¬ G.Adj u v
  let lift : Finset { v : V // sub_pred v } → Finset V := fun S => S.image Subtype.val
  have hdisj : ∀ S : Finset { v : V // sub_pred v }, Disjoint (lift S) M := by
    intro S
    rw [Finset.disjoint_left]
    intro x hx hxM
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hx
    exact hv.1 hxM
  have hdom_lift : ∀ S : Finset { v : V // sub_pred v },
      IsDominating (deleteClosedNbhd G M) S → IsDominating G (lift S ∪ M) := by
    intro S hS v
    by_cases hvM : v ∈ M
    · exact ⟨v, Finset.mem_union_right _ hvM, Or.inl rfl⟩
    · by_cases hadj : ∃ u ∈ M, G.Adj u v
      · obtain ⟨u, huM, huv⟩ := hadj
        exact ⟨u, Finset.mem_union_right _ huM, Or.inr huv⟩
      · push Not at hadj
        obtain ⟨⟨w, hw⟩, hwS, hvw⟩ := hS ⟨v, hvM, hadj⟩
        refine ⟨w, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, hw⟩, hwS, rfl⟩), ?_⟩
        rcases hvw with heq | ha
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr ha
  have hmin_lift : IsMinimalDominating G (lift D ∪ M) := by
    obtain ⟨hdomD, hpD⟩ := (isMinimalDom_iff_pn (deleteClosedNbhd G M) D).mp hmin
    refine (isMinimalDom_iff_pn G (lift D ∪ M)).mpr ⟨hdom_lift D hdomD, ?_⟩
    intro u hu
    rcases Finset.mem_union.mp hu with huL | huM
    · obtain ⟨⟨a, ha⟩, haD, rfl⟩ := Finset.mem_image.mp huL
      rcases hpD ⟨a, ha⟩ haD with hiso | ⟨⟨p, hp⟩, hpD_not, hap, hup⟩
      · left
        intro w hw hwa haw
        rcases Finset.mem_union.mp hw with hwL | hwM
        · obtain ⟨⟨b, hb⟩, hbD, rfl⟩ := Finset.mem_image.mp hwL
          exact hiso ⟨b, hb⟩ hbD (fun h => hwa (congrArg Subtype.val h)) haw
        · exact ha.2 w hwM haw.symm
      · right
        refine ⟨p, ?_, hap, ?_⟩
        · intro hpU
          rcases Finset.mem_union.mp hpU with hpL | hpM
          · obtain ⟨⟨b, hb⟩, hbD, hbp⟩ := Finset.mem_image.mp hpL
            have : (⟨b, hb⟩ : { v : V // sub_pred v }) = ⟨p, hp⟩ := Subtype.ext hbp
            exact hpD_not (this ▸ hbD)
          · exact hp.1 hpM
        · intro w hw hwa hwp
          rcases Finset.mem_union.mp hw with hwL | hwM
          · obtain ⟨⟨b, hb⟩, hbD, rfl⟩ := Finset.mem_image.mp hwL
            exact hup ⟨b, hb⟩ hbD (fun h => hwa (congrArg Subtype.val h)) hwp
          · exact hp.2 w hwM hwp
    · left
      intro w hw hwu huw
      rcases Finset.mem_union.mp hw with hwL | hwM
      · obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp hwL
        exact hb.2 u huM huw
      · exact hM u huM w hwM huw
  have hle := hwd (lift D ∪ M) hmin_lift (lift D' ∪ M) (hdom_lift D' hdom')
  rw [Finset.card_union_of_disjoint (hdisj D), Finset.card_union_of_disjoint (hdisj D')] at hle
  have hcardD : (lift D).card = D.card := Finset.card_image_of_injective D Subtype.val_injective
  have hcardD' : (lift D').card = D'.card := Finset.card_image_of_injective D' Subtype.val_injective
  omega

-- (2d) C_5 ⊠ C_5 counterexample
private lemma cycle5_wellDominated : WellDominated cycle5 := by
  have hdom_ge2 : ∀ D : Finset (Fin 5), IsDominating cycle5 D → 2 ≤ D.card := by
    intro D hdom
    by_contra hlt
    have hcard : D.card = 0 ∨ D.card = 1 := by omega
    rcases hcard with h0 | h1
    · obtain ⟨u, hu, _⟩ := hdom 0
      rw [Finset.card_eq_zero.mp h0] at hu
      simp at hu
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hbad := hdom ⟨(a.val + 2) % 5, by omega⟩
      rcases hbad with ⟨u, hu, hv⟩
      rw [Finset.mem_singleton.mp hu] at hv
      rcases hv with heq | hadj
      · have hv_eq := congrArg Fin.val heq; dsimp only at hv_eq; omega
      · unfold cycle5 at hadj; dsimp only at hadj; omega
  have hmin_le2 : ∀ D : Finset (Fin 5), IsMinimalDominating cycle5 D → D.card ≤ 2 := by
    intro D hmin
    obtain ⟨hdom, hpn⟩ := (isMinimalDom_iff_pn cycle5 D).mp hmin
    by_contra hgt
    have hge3 : 3 ≤ D.card := by omega
    have hpair : ∀ a ∈ D, ∃ b ∈ D, b ≠ a ∧ cycle5.Adj a b := by
      intro a ha
      by_contra hno
      push Not at hno
      have hsub : D ⊆ {a, ⟨(a.val + 2) % 5, by omega⟩, ⟨(a.val + 3) % 5, by omega⟩} := by
        intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · have hna : ¬ cycle5.Adj a x := hno x hx hxa
          unfold cycle5 at hna; dsimp only at hna
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
      have hc : D.card = 3 := by
        have hle3 : D.card ≤ 3 := (Finset.card_le_card hsub).trans (by
          refine (Finset.card_insert_le _ _).trans ?_
          have := Finset.card_le_two (a := (⟨(a.val + 2) % 5, by omega⟩ : Fin 5))
            (b := ⟨(a.val + 3) % 5, by omega⟩)
          omega)
        omega
      -- If a is isolated in D and |D| = 3, the other two vertices are a+2 and a+3, which are adjacent!
      have heq_set : D = {a, ⟨(a.val + 2) % 5, by omega⟩, ⟨(a.val + 3) % 5, by omega⟩} := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        have h3 : ({a, ⟨(a.val + 2) % 5, by omega⟩, ⟨(a.val + 3) % 5, by omega⟩} : Finset (Fin 5)).card ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          have := Finset.card_le_two (a := (⟨(a.val + 2) % 5, by omega⟩ : Fin 5))
            (b := ⟨(a.val + 3) % 5, by omega⟩)
          omega
        omega
      -- Remove a+2: a dominates a+1, a+4; a+3 dominates a+2, a+3, a+4!
      have hdom2 : IsDominating cycle5 {a, ⟨(a.val + 3) % 5, by omega⟩} := by
        intro v
        by_cases h1 : v = a ∨ cycle5.Adj a v
        · exact ⟨a, by simp, h1⟩
        · refine ⟨⟨(a.val + 3) % 5, by omega⟩, by simp, ?_⟩
          unfold cycle5 at h1 ⊢; dsimp only at h1 ⊢
          rcases h1 with _
          have : v.val = (a.val + 2) % 5 ∨ v.val = (a.val + 3) % 5 ∨ v.val = (a.val + 4) % 5 := by
            push Not at h1; omega
          rcases this with hv | hv | hv
          · right; omega
          · left; exact Fin.ext hv
          · right; omega
      have hssub : ({a, ⟨(a.val + 3) % 5, by omega⟩} : Finset (Fin 5)) ⊂ D := by
        rw [heq_set]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        · intro heq'
          have hmem : (⟨(a.val + 2) % 5, by omega⟩ : Fin 5) ∈ ({a, ⟨(a.val + 3) % 5, by omega⟩} : Finset (Fin 5)) := by
            rw [heq']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
          omega
      exact hmin.2 _ hssub hdom2
    -- Every vertex of D has a neighbor in D, so every vertex of D has an external private neighbor in Fin 5 \ D!
    have hepn : ∀ u ∈ D, ∃ v : Fin 5, v ∉ D ∧ cycle5.Adj u v ∧ ∀ w ∈ D, w ≠ u → ¬ cycle5.Adj w v := by
      intro u hu
      rcases hpn u hu with hiso | h
      · obtain ⟨b, hb, hbu, hab⟩ := hpair u hu
        exact absurd hab (hiso b hb hbu)
      · exact h
    have hinj : ∀ u ∈ D, ∀ w ∈ D, ∀ v, v ∉ D → cycle5.Adj u v →
        (∀ x ∈ D, x ≠ u → ¬ cycle5.Adj x v) → cycle5.Adj w v → w = u := by
      intro u _ w hw v _ _ hu hwv
      by_contra hne; exact hu w hw hne hwv
    have hcard_compl : 3 ≤ (Finset.univ \ D).card := by
      classical
      choose f hf using fun u (hu : u ∈ D) => hepn u hu
      let img := D.attach.image fun u => f u.1 u.2
      have hsub : img ⊆ Finset.univ \ D := by
        intro x hx
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hf u hu).1⟩
      have hcard_img : img.card = D.card := by
        rw [Finset.card_image_of_injOn]
        · exact Finset.card_attach
        · intro ⟨u, hu⟩ _ ⟨w, hw⟩ _ heq
          apply Subtype.ext
          dsimp only at heq
          exact (hinj u hu w hw (f u hu) (hf u hu).1 (hf u hu).2.1 (hf u hu).2.2 (heq ▸ (hf w hw).2.1)).symm
      exact hge3.trans (hcard_img.symm.trans_le (Finset.card_le_card hsub))
    have htot : (Finset.univ \ D).card + D.card = 5 := by
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
      simpa [Finset.card_univ, Fintype.card_fin] using hsub
    omega
  intro D hmin D' hdom'
  exact (hmin_le2 D hmin).trans (hdom_ge2 D' hdom')

private lemma cycle5_strong_ce :
    WellDominated cycle5 ∧
      (∃ D : Finset (Fin 5 × Fin 5), IsDominating (strongProd cycle5 cycle5) D ∧ D.card = 4) ∧
      (∃ D : Finset (Fin 5 × Fin 5),
        IsMinimalDominating (strongProd cycle5 cycle5) D ∧ D.card = 5) ∧
      ¬ WellDominated (strongProd cycle5 cycle5) := by
  let D4 : Finset (Fin 5 × Fin 5) := {(0, 0), (0, 2), (2, 0), (2, 2)}
  have hD4_card : D4.card = 4 := by decide
  have hD4_dom : IsDominating (strongProd cycle5 cycle5) D4 := by
    intro ⟨a, b⟩
    have h1 : ∃ u ∈ ({0, 2} : Finset (Fin 5)), a = u ∨ cycle5.Adj u a := by
      fin_cases a
      · exact ⟨0, by decide, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr (by unfold cycle5; decide)⟩
      · exact ⟨2, by decide, Or.inl rfl⟩
      · exact ⟨2, by decide, Or.inr (by unfold cycle5; decide)⟩
      · exact ⟨0, by decide, Or.inr (by unfold cycle5; decide)⟩
    have h2 : ∃ w ∈ ({0, 2} : Finset (Fin 5)), b = w ∨ cycle5.Adj w b := by
      fin_cases b
      · exact ⟨0, by decide, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr (by unfold cycle5; decide)⟩
      · exact ⟨2, by decide, Or.inl rfl⟩
      · exact ⟨2, by decide, Or.inr (by unfold cycle5; decide)⟩
      · exact ⟨0, by decide, Or.inr (by unfold cycle5; decide)⟩
    obtain ⟨u, hu, hau⟩ := h1
    obtain ⟨w, hw, hbw⟩ := h2
    refine ⟨(u, w), ?_, ?_⟩
    · simp only [D4, Finset.mem_insert, Finset.mem_singleton] at hu hw ⊢
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
    · by_cases heq : (a, b) = (u, w)
      · exact Or.inl heq
      · exact Or.inr ⟨Ne.symm heq,
          hau.elim (fun h => Or.inl h.symm) Or.inr,
          hbw.elim (fun h => Or.inl h.symm) Or.inr⟩
  let D5 : Finset (Fin 5 × Fin 5) := {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)}
  have hD5_card : D5.card = 5 := by decide
  have hD5_ind : IsIndependent (strongProd cycle5 cycle5) D5 := by
    intro x hx y hy hxy
    simp only [D5, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    simp [strongProd, cycle5] at hxy
  have hD5_max : IsMaximalIndependent (strongProd cycle5 cycle5) D5 := by
    refine ⟨hD5_ind, fun ⟨a, b⟩ hnot => ?_⟩
    fin_cases a <;> fin_cases b <;>
      first
      | (exfalso; apply hnot; decide)
      | (exact ⟨(0, 0), by decide, by unfold strongProd cycle5; simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]; decide⟩)
      | (exact ⟨(1, 2), by decide, by unfold strongProd cycle5; simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]; decide⟩)
      | (exact ⟨(2, 4), by decide, by unfold strongProd cycle5; simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]; decide⟩)
      | (exact ⟨(3, 1), by decide, by unfold strongProd cycle5; simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]; decide⟩)
  have hD5_min : IsMinimalDominating (strongProd cycle5 cycle5) D5 := isMaxIndep_isMinDom hD5_max
  refine ⟨cycle5_wellDominated, ⟨D4, hD4_dom, hD4_card⟩, ⟨D5, hD5_min, hD5_card⟩, ?_⟩
  intro hwd
  have := hwd D5 hD5_min D4 hD4_dom
  omega

-- (3) Direct product results
private lemma directProd_dom_of_dom [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hHnoiso : ∀ w : W, ∃ z : W, H.Adj z w)
    (D : Finset V) (hD : IsDominating G D) :
    IsDominating (directProd G H) (D ×ˢ (Finset.univ : Finset W)) := by
  intro ⟨v, w⟩
  by_cases hv : v ∈ D
  · exact ⟨(v, w), Finset.mem_product.mpr ⟨hv, Finset.mem_univ w⟩, Or.inl rfl⟩
  · obtain ⟨u, hu, hvu⟩ := hD v
    have hadj : G.Adj u v := hvu.resolve_left (fun h => hv (h ▸ hu))
    obtain ⟨z, hzw⟩ := hHnoiso w
    exact ⟨(u, z), Finset.mem_product.mpr ⟨hu, Finset.mem_univ z⟩, Or.inr ⟨hadj, hzw⟩⟩

private lemma directProd_maxIndep_of_maxIndep [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hHnoiso : ∀ w : W, ∃ z : W, H.Adj z w)
    (M : Finset V) (hM : IsMaximalIndependent G M) :
    IsMaximalIndependent (directProd G H) (M ×ˢ (Finset.univ : Finset W)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 ⟨hG, _⟩
    exact hM.1 u₁ (Finset.mem_product.mp h1).1 u₂ (Finset.mem_product.mp h2).1 hG
  · intro ⟨v, w⟩ hnot
    have hv : v ∉ M := fun h => hnot (Finset.mem_product.mpr ⟨h, Finset.mem_univ w⟩)
    obtain ⟨u, hu, huv⟩ := hM.2 v hv
    obtain ⟨z, hzw⟩ := hHnoiso w
    exact ⟨(u, z), Finset.mem_product.mpr ⟨hu, Finset.mem_univ z⟩, huv, hzw⟩

private def directProd_swap_iso (G : SimpleGraph V) (H : SimpleGraph W) :
    directProd G H ≃g directProd H G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by intro x y; exact and_comm

private lemma lem_directwell_left [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : 3 ≤ Fintype.card V) (hW : 3 ≤ Fintype.card W)
    (hGc : G.Connected) (hHc : H.Connected)
    (hwd : WellDominated (directProd G H))
    (D : Finset V) (hD : IsMinDomSet G D) :
    IsMinDomSet (directProd G H) (D ×ˢ (Finset.univ : Finset W)) ∧
    (∃ M : Finset V, IsMaximalIndependent G M ∧ M.card = D.card) := by
  have hHnoiso := exists_neighbor_of_conn_ge2 hHc (by omega)
  have hGnoiso := exists_neighbor_of_conn_ge2 hGc (by omega)
  have hDprod := directProd_dom_of_dom G H hHnoiso D hD.1
  obtain ⟨M, _, hMmax⟩ := exists_maxIndep_superset G ∅ (by intro u hu; simp at hu)
  have hMprod_min := isMaxIndep_isMinDom (directProd_maxIndep_of_maxIndep G H hHnoiso M hMmax)
  have hM_le_D : M.card * Fintype.card W ≤ D.card * Fintype.card W := by
    have := hwd _ hMprod_min _ hDprod
    simpa [Finset.card_product] using this
  have hM_le_D' : M.card ≤ D.card := Nat.le_of_mul_le_mul_right hM_le_D (by omega)
  have hD_le_M : D.card ≤ M.card := hD.2 M (isMaxIndep_isMinDom hMmax).1
  have hMeq : M.card = D.card := le_antisymm hM_le_D' hD_le_M
  refine ⟨⟨hDprod, fun D' hD' => ?_⟩, M, hMmax, hMeq⟩
  have := hwd _ hMprod_min D' hD'
  simpa [Finset.card_product, hMeq] using this

private lemma wellDom_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : WellDominated G) : WellDominated H := by
  classical
  intro D hmin D' hdom'
  let f := e.symm.toEquiv
  have hdom_pre : ∀ S : Finset W, IsDominating H S → IsDominating G (S.image f) := by
    intro S hS v
    obtain ⟨u, hu, huv⟩ := hS (e v)
    refine ⟨f u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    rcases huv with heq | hadj
    · exact Or.inl (by rw [← heq]; simp [f])
    · exact Or.inr (by
        change G.Adj (e.symm u) v
        have := e.symm.map_rel_iff.mpr hadj
        simpa using this)
  have hmin_pre : IsMinimalDominating G (D.image f) := by
    refine ⟨hdom_pre D hmin.1, fun S hsub hS => ?_⟩
    have hsub' : S.image e ⊂ D := by
      have hss : S.image e ⊆ D := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨u, hu, hfu⟩ := Finset.mem_image.mp (hsub.subset hv)
        have : e v = u := by
          have := congrArg e hfu
          simpa [f] using this.symm
        exact this ▸ hu
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hss, fun heq => ?_⟩
      have hcard1 : (S.image e).card = S.card := Finset.card_image_of_injective S e.injective
      have hcard2 : (D.image f).card = D.card := Finset.card_image_of_injective D f.injective
      have := Finset.card_lt_card hsub
      rw [hcard2, ← heq, hcard1] at this
      omega
    refine hmin.2 (S.image e) hsub' ?_
    intro w
    obtain ⟨v, hv, hvw⟩ := hS (f w)
    refine ⟨e v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
    rcases hvw with heq | hadj
    · exact Or.inl (by have := congrArg e heq; simpa [f] using this)
    · exact Or.inr (by have := e.map_rel_iff.mpr hadj; simpa [f] using this)
  have hle := hG (D.image f) hmin_pre (D'.image f) (hdom_pre D' hdom')
  rwa [Finset.card_image_of_injective D f.injective, Finset.card_image_of_injective D' f.injective] at hle

private lemma lem_allgammasetsindependent [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V)
    (_hV : 3 ≤ Fintype.card V) (hW : 3 ≤ Fintype.card W)
    (_hGc : G.Connected) (hHc : H.Connected)
    (hDmin : IsMinimalDominating G D) :
    IsMinimalDominating (directProd G H) (D ×ˢ (Finset.univ : Finset W)) ↔ IsIndependent G D := by
  have hHnoiso := exists_neighbor_of_conn_ge2 hHc (by omega)
  constructor
  · intro hmin u hu v hv huv
    obtain ⟨x, hx⟩ := exists_non_support_clean hHc hW
    obtain ⟨_, hp⟩ := (isMinimalDom_iff_pn (directProd G H) (D ×ˢ Finset.univ)).mp hmin
    rcases hp (u, x) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ x⟩) with hiso | ⟨⟨a, y⟩, hnotD, ⟨hau, hxy⟩, hun⟩
    · obtain ⟨y, hyx⟩ := hHnoiso x
      exact hiso (v, y) (Finset.mem_product.mpr ⟨hv, Finset.mem_univ y⟩)
        (fun h => G.loopless.irrefl _ ((Prod.mk.inj h).1 ▸ huv))
        ⟨huv, hyx.symm⟩
    · obtain ⟨z, hzx, hyz⟩ := hx y hxy
      exact hun (u, z) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ z⟩)
        (fun h => hzx (congrArg Prod.snd h))
        ⟨hau, hyz.symm⟩
  · intro hind
    have hmax : IsMaximalIndependent G D := ⟨hind, fun v hv => by
      obtain ⟨u, hu, hvu⟩ := hDmin.1 v
      exact ⟨u, hu, hvu.resolve_left (fun h => hv (h ▸ hu))⟩⟩
    exact isMaxIndep_isMinDom (directProd_maxIndep_of_maxIndep G H hHnoiso D hmax)

-- (4) Cartesian product results
private lemma cartProd_dom_of_dom [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V) (hD : IsDominating G D) :
    IsDominating (cartProd G H) (D ×ˢ (Finset.univ : Finset W)) := by
  intro ⟨v, w⟩
  obtain ⟨u, hu, hv⟩ := hD v
  refine ⟨(u, w), Finset.mem_product.mpr ⟨hu, Finset.mem_univ w⟩, ?_⟩
  rcases hv with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, hadj⟩)

private def cartProd_swap_iso (G : SimpleGraph V) (H : SimpleGraph W) :
    cartProd G H ≃g cartProd H G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by intro x y; exact or_comm

private lemma lem_minimalconstruction [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V)
    (hdom : IsDominating G D) (hoir : IsOpenIrredundant G D) :
    IsOpenIrredundant (cartProd G H) (D ×ˢ (Finset.univ : Finset W)) ∧
    IsMinimalDominating (cartProd G H) (D ×ˢ (Finset.univ : Finset W)) := by
  have hcp_oir : IsOpenIrredundant (cartProd G H) (D ×ˢ (Finset.univ : Finset W)) := by
    rintro ⟨u, h⟩ hu
    obtain ⟨u', hu'D, huu', huniq⟩ := hoir u (Finset.mem_product.mp hu).1
    refine ⟨(u', h), fun hmem => hu'D (Finset.mem_product.mp hmem).1,
      Or.inr ⟨rfl, huu'⟩, ?_⟩
    rintro ⟨w, k⟩ hw hne hadj
    have hwD : w ∈ D := (Finset.mem_product.mp hw).1
    rcases hadj with ⟨hwu', _⟩ | ⟨hkh, hwu'⟩
    · dsimp only at hwu'; exact hu'D (hwu' ▸ hwD)
    · dsimp only at hkh hwu'
      have : w = u := by
        by_contra hwu; exact huniq w hwD hwu hwu'
      subst this
      exact hne (Prod.ext rfl hkh)
  refine ⟨hcp_oir, (isMinimalDom_iff_pn (cartProd G H) (D ×ˢ Finset.univ)).mpr ⟨cartProd_dom_of_dom G H D hdom, ?_⟩⟩
  intro x hx
  exact Or.inr (hcp_oir x hx)

private lemma prop_openirredundant [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hnoiso : ∀ v : V, ∃ u : V, G.Adj u v) :
    ∃ D : Finset V, IsMinDomSet G D ∧ IsOpenIrredundant G D := by
  classical
  let internalEdges : Finset V → ℕ := fun D =>
    ((D ×ˢ D).filter (fun p : V × V => G.Adj p.1 p.2)).card
  obtain ⟨D0, hD0⟩ := exists_minDomSet G
  let minDoms : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter (fun D => IsDominating G D ∧ D.card = D0.card)
  have hne : minDoms.Nonempty := ⟨D0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD0.1, rfl⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image minDoms internalEdges hne
  have hDdom : IsDominating G D := (Finset.mem_filter.mp hDmem).2.1
  have hDcard : D.card = D0.card := (Finset.mem_filter.mp hDmem).2.2
  have hDmin : IsMinDomSet G D := ⟨hDdom, fun D' hD' => hDcard.symm ▸ hD0.2 D' hD'⟩
  refine ⟨D, hDmin, ?_⟩
  intro x hx
  by_contra hno_epn
  push Not at hno_epn
  have hepn : ∀ v : V, v ∉ D → G.Adj x v → ∃ w ∈ D, w ≠ x ∧ G.Adj w v := fun v hv hadj =>
    hno_epn v hv hadj
  have hiso : ∀ w ∈ D, w ≠ x → ¬ G.Adj x w := by
    intro w hw hwx hxw
    have hdom' : IsDominating G (D.erase x) := by
      intro v
      by_cases hvx : v = x
      · subst hvx; exact ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩, Or.inr hxw.symm⟩
      · obtain ⟨u, huD, hvu⟩ := hDdom v
        by_cases hux : u = x
        · subst hux
          have hadj : G.Adj u v := hvu.resolve_left hvx
          by_cases hvD : v ∈ D
          · exact ⟨v, Finset.mem_erase.mpr ⟨hvx, hvD⟩, Or.inl rfl⟩
          · obtain ⟨z, hzD, hzx, hzv⟩ := hepn v hvD hadj
            exact ⟨z, Finset.mem_erase.mpr ⟨hzx, hzD⟩, Or.inr hzv⟩
        · exact ⟨u, Finset.mem_erase.mpr ⟨hux, huD⟩, hvu⟩
    exact isMinDomSet_minimal hDmin |>.2 (D.erase x) (Finset.erase_ssubset hx) hdom'
  obtain ⟨y, hyx⟩ := hnoiso x
  have hyD : y ∉ D := fun h => hiso y h (fun h' => G.loopless.irrefl _ (h' ▸ hyx)) hyx.symm
  obtain ⟨z, hzD, hzx, hzy⟩ := hepn y hyD hyx.symm
  let D' : Finset V := insert y (D.erase x)
  have hD'_card : D'.card = D0.card := by
    rw [Finset.card_insert_of_notMem (fun h => hyD (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx, ← hDcard]
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have hD'_dom : IsDominating G D' := by
    intro v
    by_cases hvx : v = x
    · subst hvx; exact ⟨y, Finset.mem_insert_self y _, Or.inr hyx⟩
    · obtain ⟨u, huD, hvu⟩ := hDdom v
      by_cases hux : u = x
      · subst hux
        have hadj : G.Adj u v := hvu.resolve_left hvx
        by_cases hvD : v ∈ D
        · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvx, hvD⟩), Or.inl rfl⟩
        · obtain ⟨w, hwD, hwx, hwv⟩ := hepn v hvD hadj
          exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwx, hwD⟩), Or.inr hwv⟩
      · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hux, huD⟩), hvu⟩
  have hsub_edges :
      ((D ×ˢ D).filter (fun p : V × V => G.Adj p.1 p.2)) ⊂
      ((D' ×ˢ D').filter (fun p : V × V => G.Adj p.1 p.2)) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hp
      obtain ⟨hprod, hab⟩ := Finset.mem_filter.mp hp
      obtain ⟨haD, hbD⟩ := Finset.mem_product.mp hprod
      have hax : a ≠ x := fun h => hiso b hbD (fun hb => G.loopless.irrefl _ (h ▸ hb ▸ hab)) (h ▸ hab)
      have hbx : b ≠ x := fun h => hiso a haD (fun ha => G.loopless.irrefl _ (h ▸ ha ▸ hab)) (h ▸ hab.symm)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hax, haD⟩),
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbx, hbD⟩)⟩, hab⟩
    · intro heq
      have hmem : (y, z) ∈ (D' ×ˢ D').filter (fun p : V × V => G.Adj p.1 p.2) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_self y _,
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzD⟩)⟩, hzy.symm⟩
      rw [← heq] at hmem
      exact hyD (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  have hlt_edges : internalEdges D < internalEdges D' := Finset.card_lt_card hsub_edges
  have hle_edges : internalEdges D' ≤ internalEdges D :=
    hDmax D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'_dom, hD'_card⟩)
  omega

private lemma prop_foundational [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (hGc : G.Connected) (hHc : H.Connected)
    (hwd : WellDominated (cartProd G H))
    (D₁ : Finset V) (D₂ : Finset W) (hD₁ : IsMinDomSet G D₁) (hD₂ : IsMinDomSet H D₂) :
    IsMinDomSet (cartProd G H) (D₁ ×ˢ (Finset.univ : Finset W)) ∧
    IsMinDomSet (cartProd G H) ((Finset.univ : Finset V) ×ˢ D₂) ∧
    D₁.card * Fintype.card W = D₂.card * Fintype.card V := by
  obtain ⟨E₁, hE₁min, hE₁oir⟩ := prop_openirredundant G (exists_neighbor_of_conn_ge2 hGc hV)
  obtain ⟨E₂, hE₂min, hE₂oir⟩ := prop_openirredundant H (exists_neighbor_of_conn_ge2 hHc hW)
  have hE₁card : E₁.card = D₁.card := le_antisymm (hE₁min.2 D₁ hD₁.1) (hD₁.2 E₁ hE₁min.1)
  have hE₂card : E₂.card = D₂.card := le_antisymm (hE₂min.2 D₂ hD₂.1) (hD₂.2 E₂ hE₂min.1)
  have hP₁min := (lem_minimalconstruction G H E₁ hE₁min.1 hE₁oir).2
  have hP₂min_swap := (lem_minimalconstruction H G E₂ hE₂min.1 hE₂oir).2
  have hP₂min : IsMinimalDominating (cartProd G H) ((Finset.univ : Finset V) ×ˢ E₂) := by
    let e := cartProd_swap_iso H G
    refine ⟨?_, ?_⟩
    · intro ⟨v, w⟩
      obtain ⟨⟨u, y⟩, huy, hdom⟩ := hP₂min_swap.1 (w, v)
      refine ⟨(y, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp huy).1⟩, ?_⟩
      rcases hdom with heq | hadj
      · exact Or.inl (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only at h1 h2; exact Or.inr (Or.inr ⟨h1, h2⟩)
        · dsimp only at h1 h2; exact Or.inr (Or.inl ⟨h1, h2⟩)
    · intro S hsub hSdom
      refine hP₂min_swap.2 (S.image Prod.swap) ?_ ?_
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · rintro ⟨w, v⟩ hw
          obtain ⟨⟨v', w'⟩, hmem, heq⟩ := Finset.mem_image.mp hw
          have hv' : w' = w ∧ v' = v := Prod.ext_iff.mp heq
          rcases hv' with ⟨rfl, rfl⟩
          exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub.subset hmem)).2, Finset.mem_univ _⟩
        · intro heq
          have := Finset.card_lt_card hsub
          have hc : (S.image Prod.swap).card = S.card :=
            Finset.card_image_of_injective S Prod.swap_injective
          rw [heq] at hc
          simp only [Finset.card_product, Finset.card_univ] at this hc
          rw [mul_comm] at hc
          omega
      · intro ⟨w, v⟩
        obtain ⟨⟨y, u⟩, hyu, hdom⟩ := hSdom (v, w)
        refine ⟨(u, y), Finset.mem_image.mpr ⟨(y, u), hyu, rfl⟩, ?_⟩
        rcases hdom with heq | hadj
        · exact Or.inl (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        · exact Or.inr (hadj.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩))
  have hD₁dom := cartProd_dom_of_dom G H D₁ hD₁.1
  have hD₂dom : IsDominating (cartProd G H) ((Finset.univ : Finset V) ×ˢ D₂) := by
    intro ⟨v, w⟩
    obtain ⟨u, hu, hwu⟩ := hD₂.1 w
    refine ⟨(v, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
    rcases hwu with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
  have h1_min : IsMinDomSet (cartProd G H) (D₁ ×ˢ Finset.univ) := ⟨hD₁dom, fun S hS => by
    have := hwd _ hP₁min S hS
    simpa [Finset.card_product, hE₁card] using this⟩
  have h2_min : IsMinDomSet (cartProd G H) (Finset.univ ×ˢ D₂) := ⟨hD₂dom, fun S hS => by
    have := hwd _ hP₂min S hS
    simpa [Finset.card_product, hE₂card] using this⟩
  have heq : D₁.card * Fintype.card W = D₂.card * Fintype.card V := by
    have hle1 := h1_min.2 _ hD₂dom
    have hle2 := h2_min.2 _ hD₁dom
    simp only [Finset.card_product, Finset.card_univ] at hle1 hle2
    linarith
  exact ⟨h1_min, h2_min, heq⟩

private lemma lem_cd_construction [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset V) (S : Finset W) (u : V)
    (hDmin : IsMinimalDominating G D) (hSmin : IsMinimalDominating H S) (hu : InCD G D u) :
    let A : Finset (V × W) := ({u} ×ˢ S) ∪ ((D.erase u) ×ˢ (Finset.univ : Finset W))
    IsDominating (cartProd G H) A ∧
    ((∀ w : V, InCD G D w → w = u) → IsMinimalDominating (cartProd G H) A) := by
  intro A
  have hdom : IsDominating (cartProd G H) A := by
    intro ⟨x, y⟩
    by_cases hxD : x ∈ D
    · by_cases hxu : x = u
      · subst hxu
        obtain ⟨s, hs, hys⟩ := hSmin.1 y
        refine ⟨(x, s), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hs⟩), ?_⟩
        rcases hys with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨rfl, hadj⟩)
      · exact ⟨(x, y), Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hxu, hxD⟩, Finset.mem_univ _⟩), Or.inl rfl⟩
    · obtain ⟨w, hwD, hxw⟩ := hDmin.1 x
      have hadj : G.Adj w x := hxw.resolve_left (fun h => hxD (h ▸ hwD))
      by_cases hwu : w = u
      · subst hwu
        obtain ⟨z, hzD, hzu, hzx⟩ := hu.2.2 x hxD hadj
        exact ⟨(z, y), Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hzu, hzD⟩, Finset.mem_univ _⟩), Or.inr (Or.inr ⟨rfl, hzx⟩)⟩
      · exact ⟨(w, y), Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hwu, hwD⟩, Finset.mem_univ _⟩), Or.inr (Or.inr ⟨rfl, hadj⟩)⟩
  refine ⟨hdom, fun huniq => ?_⟩
  obtain ⟨_, hpD⟩ := (isMinimalDom_iff_pn G D).mp hDmin
  obtain ⟨_, hpS⟩ := (isMinimalDom_iff_pn H S).mp hSmin
  refine (isMinimalDom_iff_pn (cartProd G H) A).mpr ⟨hdom, ?_⟩
  rintro ⟨a, b⟩ hab
  rcases Finset.mem_union.mp hab with h1 | h2
  · have ha : a = u := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    have hb : b ∈ S := (Finset.mem_product.mp h1).2
    subst ha
    rcases hpS b hb with hiso | ⟨b', hb'S, hbb', huniqS⟩
    · left
      rintro ⟨c, d⟩ hcd hne hadj
      rcases Finset.mem_union.mp hcd with hc1 | hc2
      · have hcu : c = a := Finset.mem_singleton.mp (Finset.mem_product.mp hc1).1
        have hdS : d ∈ S := (Finset.mem_product.mp hc1).2
        subst hcu
        rcases hadj with ⟨_, hbd⟩ | ⟨_, hbad⟩
        · exact hiso d hdS (fun h => hne (Prod.ext rfl h)) hbd
        · exact G.loopless.irrefl _ hbad
      · have hce : c ∈ D.erase a := (Finset.mem_product.mp hc2).1
        rcases hadj with ⟨huc, _⟩ | ⟨_, huc⟩
        · exact (Finset.mem_erase.mp hce).1 huc.symm
        · exact hu.2.1 c (Finset.mem_erase.mp hce).2 (Finset.mem_erase.mp hce).1 huc
    · right
      refine ⟨(a, b'), ?_, Or.inl ⟨rfl, hbb'⟩, ?_⟩
      · intro hmem
        rcases Finset.mem_union.mp hmem with hm1 | hm2
        · exact hb'S (Finset.mem_product.mp hm1).2
        · exact (Finset.mem_erase.mp (Finset.mem_product.mp hm2).1).1 rfl
      · rintro ⟨c, d⟩ hcd hne hadj
        rcases Finset.mem_union.mp hcd with hc1 | hc2
        · have hcu : c = a := Finset.mem_singleton.mp (Finset.mem_product.mp hc1).1
          have hdS : d ∈ S := (Finset.mem_product.mp hc1).2
          subst hcu
          rcases hadj with ⟨_, hdb'⟩ | ⟨_, huu⟩
          · exact huniqS d hdS (fun h => hne (Prod.ext rfl h)) hdb'
          · exact G.loopless.irrefl _ huu
        · have hce : c ∈ D.erase a := (Finset.mem_product.mp hc2).1
          rcases hadj with ⟨hcu, _⟩ | ⟨_, hcu⟩
          · exact (Finset.mem_erase.mp hce).1 hcu
          · exact hu.2.1 c (Finset.mem_erase.mp hce).2 (Finset.mem_erase.mp hce).1 hcu.symm
  · obtain ⟨ha_erase, _⟩ := Finset.mem_product.mp h2
    have hau : a ≠ u := (Finset.mem_erase.mp ha_erase).1
    have haD : a ∈ D := (Finset.mem_erase.mp ha_erase).2
    have hepn_a' : ∃ a' : V, a' ∉ D ∧ G.Adj a a' ∧ ∀ w ∈ D, w ≠ a → ¬ G.Adj w a' := by
      by_contra hno
      push Not at hno
      rcases hpD a haD with hiso | ⟨a', ha'D, haa', huniq_a⟩
      · exact hau (huniq a ⟨haD, hiso, hno⟩)
      · exact hno a' ha'D haa' |> fun ⟨w, hwD, hwa, hwa'⟩ => huniq_a w hwD hwa hwa'
    obtain ⟨a', ha'D, haa', huniq_a⟩ := hepn_a'
    right
    refine ⟨(a', b), ?_, Or.inr ⟨rfl, haa'⟩, ?_⟩
    · intro hmem
      rcases Finset.mem_union.mp hmem with hm1 | hm2
      · have hmem : (a', b) ∈ ({u} ×ˢ S) := hm1
        have heq : a' = u := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
        exact ha'D (heq ▸ hu.1)
      · exact ha'D (Finset.mem_erase.mp (Finset.mem_product.mp hm2).1).2
    · rintro ⟨c, d⟩ hcd hne hadj
      rcases Finset.mem_union.mp hcd with hc1 | hc2
      · have hcu : c = u := Finset.mem_singleton.mp (Finset.mem_product.mp hc1).1
        subst hcu
        rcases hadj with ⟨hua', _⟩ | ⟨_, hua'⟩
        · dsimp only at hua'; exact ha'D (hua' ▸ hu.1)
        · dsimp only at hua'; exact huniq_a c hu.1 hau.symm hua'
      · have hcD : c ∈ D := (Finset.mem_erase.mp (Finset.mem_product.mp hc2).1).2
        rcases hadj with ⟨hca', _⟩ | ⟨hdb, hca'⟩
        · dsimp only at hca'; exact ha'D (hca' ▸ hcD)
        · have hca : c = a := by
            by_contra hne_ca; exact huniq_a c hcD hne_ca hca'
          exact hne (Prod.ext hca hdb)

private lemma prop_noWellDom [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (hGc : G.Connected) (hHc : H.Connected)
    (hcd : ∃ (D : Finset V) (u : V), IsMinDomSet G D ∧ InCD G D u) :
    ¬ WellDominated (cartProd G H) := by
  intro hwd
  obtain ⟨D, u, hDmin, hu⟩ := hcd
  obtain ⟨S, hSmin⟩ := exists_minDomSet H
  have hS_lt : S.card < Fintype.card W := by
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    obtain ⟨w₁, hw₁⟩ := exists_neighbor_of_conn_ge2 hHc hW w₀
    have hdom' : IsDominating H (Finset.univ.erase w₀) := by
      intro w
      by_cases hw : w = w₀
      · subst hw
        exact ⟨w₁, Finset.mem_erase.mpr ⟨fun h => H.loopless.irrefl _ (h ▸ hw₁), Finset.mem_univ _⟩,
          Or.inr hw₁⟩
      · exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩, Or.inl rfl⟩
    have hle := hSmin.2 _ hdom'
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ] at hle
    omega
  have hAdom := (lem_cd_construction G H D S u (isMinDomSet_minimal hDmin)
    (isMinDomSet_minimal hSmin) hu).1
  have hP := (prop_foundational G H hV hW hGc hHc hwd D S hDmin hSmin).1
  have hle := hP.2 _ hAdom
  have hAcard : (({u} ×ˢ S) ∪ ((D.erase u) ×ˢ (Finset.univ : Finset W))).card ≤
      S.card + (D.card - 1) * Fintype.card W := by
    refine (Finset.card_union_le _ _).trans ?_
    simp [Finset.card_product, Finset.card_erase_of_mem hu.1]
  simp only [Finset.card_product, Finset.card_univ] at hle
  have hDpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨u, hu.1⟩
  have hcalc : (D.card - 1) * Fintype.card W + Fintype.card W = D.card * Fintype.card W := by
    zify [hDpos]; ring
  omega

private lemma cor_noisolatables [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (hGc : G.Connected) (hHc : H.Connected)
    (hGwd : WellDominated G) (hiso : ∃ x : V, IsIsolatable G x) :
    ¬ WellDominated (cartProd G H) := by
  obtain ⟨x, I, hIind, hxI, hnoIx, hdomN⟩ := hiso
  let J : Finset V := insert x I
  have hJind : IsIndependent G J := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haI <;>
    rcases Finset.mem_insert.mp hb with rfl | hbI
    · exact G.loopless.irrefl _ hab
    · exact hnoIx b hbI hab.symm
    · exact hnoIx a haI hab
    · exact hIind a haI b hbI hab
  obtain ⟨M, hJM, hMmax⟩ := exists_maxIndep_superset G J hJind
  have hMmin_dom : IsMinimalDominating G M := isMaxIndep_isMinDom hMmax
  have hMmin : IsMinDomSet G M := ⟨hMmin_dom.1, hGwd M hMmin_dom⟩
  have hxCD : InCD G M x := by
    refine ⟨hJM (Finset.mem_insert_self x I), fun w hw _ => hMmax.1 x (hJM (Finset.mem_insert_self x I)) w hw, ?_⟩
    intro v _ hxv
    obtain ⟨u, huI, huv⟩ := hdomN v hxv
    exact ⟨u, hJM (Finset.mem_insert_of_mem huI), fun h => hxI (h ▸ huI), huv⟩
  exact prop_noWellDom G H hV hW hGc hHc ⟨M, x, hMmin, hxCD⟩

private lemma cor_noleaves [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : 3 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W)
    (hGc : G.Connected) (hHc : H.Connected)
    (hGwd : WellDominated G) (hwd : WellDominated (cartProd G H))
    (v : V) : ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ := by
  by_contra hle1
  push Not at hle1
  obtain ⟨y, hyv⟩ := exists_neighbor_of_conn_ge2 hGc (by omega) v
  have huniq : ∀ u : V, G.Adj v u → u = y := fun u huv => by
    by_contra hne; exact absurd (hle1 u y hne huv) (not_not.mpr hyv.symm)
  have hz_ex : ∃ z : V, z ≠ v ∧ G.Adj y z := by
    by_contra hno; push Not at hno
    have hex : ∃ t : V, t ≠ v ∧ t ≠ y := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {v, y} := fun t _ => by
        by_cases h : t = v; exact Finset.mem_insert.mpr (Or.inl h)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hall t h)))
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      simp only [Finset.card_univ] at this; omega
    obtain ⟨t, htv, hty⟩ := hex
    obtain ⟨p⟩ := hGc.preconnected v t
    have hmem_walk : ∀ {a b : V} (q : G.Walk a b), a = v ∨ a = y → b ≠ v → b ≠ y → False := by
      intro a b q
      induction q with
      | nil => intro ha hbv hby; rcases ha with rfl | rfl <;> contradiction
      | @cons a c b hac q ih =>
        intro ha hbv hby
        rcases ha with rfl | rfl
        · exact ih (Or.inr (huniq c hac)) hbv hby
        · exact ih (Or.inl (by by_contra hne; exact hno c hne hac)) hbv hby
    exact hmem_walk p (Or.inl rfl) htv hty
  obtain ⟨z, hzv, hyz⟩ := hz_ex
  have hiso : IsIsolatable G v := by
    refine ⟨{z}, fun a ha b hb hab => ?_, fun h => hzv (Finset.mem_singleton.mp h).symm, ?_, ?_⟩
    · simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact G.loopless.irrefl _ hab
    · intro u hu; simp only [Finset.mem_singleton] at hu; subst hu
      intro hzv_adj
      exact G.loopless.irrefl _ (huniq u hzv_adj.symm ▸ hyz)
    · intro u hvu; exact ⟨z, Finset.mem_singleton_self z, by rw [huniq u hvu]; exact hyz.symm⟩
  exact cor_noisolatables G H (by omega) hW hGc hHc hGwd ⟨v, hiso⟩ hwd

-- (5) Theorem 3 (thm:Cartesiancharacterization) helpers
private lemma cartProd_complete_wellDom (m : ℕ) (_hm : 2 ≤ m) :
    WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin m))) := by
  let K := (⊤ : SimpleGraph (Fin m))
  have hdom_ge : ∀ D : Finset (Fin m × Fin m), IsDominating (cartProd K K) D → m ≤ D.card := by
    intro D hdom
    by_cases hrow : ∀ i : Fin m, ∃ j : Fin m, (i, j) ∈ D
    · have hsub : (Finset.univ : Finset (Fin m)) ⊆ D.image Prod.fst := fun i _ =>
        let ⟨j, hj⟩ := hrow i; Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ ≤ (D.image Prod.fst).card := Finset.card_le_card hsub
        _ ≤ D.card := Finset.card_image_le
    · push Not at hrow
      obtain ⟨i₀, hi₀⟩ := hrow
      have hcol : ∀ j : Fin m, ∃ i : Fin m, (i, j) ∈ D := by
        intro j
        obtain ⟨⟨i, j'⟩, hij, hd⟩ := hdom (i₀, j)
        rcases hd with heq | ⟨hi, _⟩ | ⟨hj, _⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hij (hi₀ j)
        · dsimp only at hi; subst hi; exact absurd hij (hi₀ j')
        · dsimp only at hj; subst hj; exact ⟨i, hij⟩
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ D.image Prod.snd := fun j _ =>
        let ⟨i, hi⟩ := hcol j; Finset.mem_image.mpr ⟨(i, j), hi, rfl⟩
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ ≤ (D.image Prod.snd).card := Finset.card_le_card hsub
        _ ≤ D.card := Finset.card_image_le
  have hmin_le : ∀ D : Finset (Fin m × Fin m), IsMinimalDominating (cartProd K K) D → D.card ≤ m := by
    intro D hmin
    by_cases hrow : ∀ i : Fin m, ∃ j : Fin m, (i, j) ∈ D
    · by_cases hcol : ∀ j : Fin m, ∃ i : Fin m, (i, j) ∈ D
      · have hinj : Set.InjOn Prod.fst (D : Set (Fin m × Fin m)) := by
          rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
          dsimp only at heq; subst heq
          by_contra hne
          have hj_ne : j₁ ≠ j₂ := fun h => hne (Prod.ext rfl h)
          obtain ⟨i', hi'⟩ := hcol j₁
          have hdom' : IsDominating (cartProd K K) (D.erase (i₁, j₁)) := by
            rintro ⟨a, b⟩
            by_cases ha : a = i₁
            · subst ha
              by_cases hb : b = j₂
              · subst hb
                exact ⟨(a, b), Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩, Or.inl rfl⟩
              · exact ⟨(a, j₂), Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩, Or.inr (Or.inl ⟨rfl, Ne.symm hb⟩)⟩
            · by_cases hb : b = j₁
              · subst hb
                by_cases hai : i' = i₁
                · obtain ⟨j', hj'⟩ := hrow a
                  by_cases hj'b : j' = b
                  · subst hj'b
                    exact ⟨(a, j'), Finset.mem_erase.mpr ⟨fun h => ha (congrArg Prod.fst h), hj'⟩, Or.inl rfl⟩
                  · exact ⟨(a, j'), Finset.mem_erase.mpr ⟨fun h => ha (congrArg Prod.fst h), hj'⟩,
                      Or.inr (Or.inl ⟨rfl, hj'b⟩)⟩
                · refine ⟨(i', b), Finset.mem_erase.mpr ⟨fun h => hai (Prod.mk.inj h).1, hi'⟩, ?_⟩
                  by_cases hia : a = i'
                  · exact Or.inl (Prod.ext hia rfl)
                  · exact Or.inr (Or.inr ⟨rfl, Ne.symm hia⟩)
              · obtain ⟨j', hj'⟩ := hrow a
                refine ⟨(a, j'), Finset.mem_erase.mpr ⟨fun h => ha (congrArg Prod.fst h), hj'⟩, ?_⟩
                by_cases hbj : b = j'
                · exact Or.inl (Prod.ext rfl hbj)
                · exact Or.inr (Or.inl ⟨rfl, Ne.symm hbj⟩)
          exact hmin.2 _ (Finset.erase_ssubset h1) hdom'
        calc D.card = (D.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := by simp
      · push Not at hcol
        obtain ⟨j₀, hj₀⟩ := hcol
        have hinj : Set.InjOn Prod.fst (D : Set (Fin m × Fin m)) := by
          rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
          dsimp only at heq; subst heq
          by_contra hne
          have hdom' : IsDominating (cartProd K K) (D.erase (i₁, j₁)) := by
            rintro ⟨a, b⟩
            by_cases ha : a = i₁
            · subst ha
              refine ⟨(a, j₂), Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩, ?_⟩
              by_cases hb : b = j₂
              · exact Or.inl (Prod.ext rfl hb)
              · exact Or.inr (Or.inl ⟨rfl, Ne.symm hb⟩)
            · obtain ⟨j', hj'⟩ := hrow a
              refine ⟨(a, j'), Finset.mem_erase.mpr ⟨fun h => ha (congrArg Prod.fst h), hj'⟩, ?_⟩
              by_cases hb : b = j'
              · exact Or.inl (Prod.ext rfl hb)
              · exact Or.inr (Or.inl ⟨rfl, Ne.symm hb⟩)
          exact hmin.2 _ (Finset.erase_ssubset h1) hdom'
        calc D.card = (D.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := by simp
    · push Not at hrow
      obtain ⟨i₀, hi₀⟩ := hrow
      have hcol : ∀ j : Fin m, ∃ i : Fin m, (i, j) ∈ D := by
        intro j
        obtain ⟨⟨i, j'⟩, hij, hd⟩ := hmin.1 (i₀, j)
        rcases hd with heq | ⟨hi, _⟩ | ⟨hj, _⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hij (hi₀ j)
        · dsimp only at hi; subst hi; exact absurd hij (hi₀ j')
        · dsimp only at hj; subst hj; exact ⟨i, hij⟩
      have hinj : Set.InjOn Prod.snd (D : Set (Fin m × Fin m)) := by
        rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        dsimp only at heq; subst heq
        by_contra hne
        have hdom' : IsDominating (cartProd K K) (D.erase (i₁, j₁)) := by
          rintro ⟨a, b⟩
          by_cases hb : b = j₁
          · subst hb
            refine ⟨(i₂, b), Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩, ?_⟩
            by_cases ha : a = i₂
            · exact Or.inl (Prod.ext ha rfl)
            · exact Or.inr (Or.inr ⟨rfl, Ne.symm ha⟩)
          · obtain ⟨i', hi'⟩ := hcol b
            refine ⟨(i', b), Finset.mem_erase.mpr ⟨fun h => hb (congrArg Prod.snd h), hi'⟩, ?_⟩
            by_cases ha : a = i'
            · exact Or.inl (Prod.ext ha rfl)
            · exact Or.inr (Or.inr ⟨rfl, Ne.symm ha⟩)
        exact hmin.2 _ (Finset.erase_ssubset h1) hdom'
      calc D.card = (D.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp
  intro D hmin D' hdom'
  exact (hmin_le D hmin).trans (hdom_ge D' hdom')

private lemma cartProd_K3_P3_wellDom :
    WellDominated (cartProd (⊤ : SimpleGraph (Fin 3)) (pathGraph 3)) := by
  let K3 := (⊤ : SimpleGraph (Fin 3))
  let P3 := pathGraph 3
  have hdom_ge3 : ∀ D : Finset (Fin 3 × Fin 3), IsDominating (cartProd K3 P3) D → 3 ≤ D.card := by
    intro D hdom
    by_contra hlt
    have hex_row : ∃ i : Fin 3, ∀ j : Fin 3, (i, j) ∉ D := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ D.image Prod.fst := fun i _ =>
        let ⟨j, hj⟩ := hall i; Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp at this; omega
    obtain ⟨i₀, hi₀⟩ := hex_row
    have hcol : ∀ j : Fin 3, ∃ i : Fin 3, (i, j) ∈ D := by
      intro j
      obtain ⟨⟨i, j'⟩, hij, hd⟩ := hdom (i₀, j)
      rcases hd with heq | ⟨hi, _⟩ | ⟨hj, _⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hij (hi₀ j)
      · dsimp only at hi; subst hi; exact absurd hij (hi₀ j')
      · dsimp only at hj; subst hj; exact ⟨i, hij⟩
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ D.image Prod.snd := fun j _ =>
      let ⟨i, hi⟩ := hcol j; Finset.mem_image.mpr ⟨(i, j), hi, rfl⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at this; omega
  have hmin_le3 : ∀ D : Finset (Fin 3 × Fin 3), IsMinimalDominating (cartProd K3 P3) D → D.card ≤ 3 := by
    intro D hmin
    let col : Fin 3 → Finset (Fin 3 × Fin 3) := fun j => D.filter (fun p => p.2 = j)
    have hsum : D.card = (col 0).card + (col 1).card + (col 2).card := by
      have hpart : D = col 0 ∪ col 1 ∪ col 2 := by
        ext ⟨i, j⟩
        simp only [col, Finset.mem_union, Finset.mem_filter]
        fin_cases j <;> simp
      have d01 : Disjoint (col 0) (col 1) := by
        rw [Finset.disjoint_left]; intro p h0 h1
        have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
        rw [e0] at e1; exact absurd e1 (by decide)
      have d012 : Disjoint (col 0 ∪ col 1) (col 2) := by
        rw [Finset.disjoint_left]; intro p h01 h2
        have e2 := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h01 with h0 | h1
        · have e0 := (Finset.mem_filter.mp h0).2; rw [e0] at e2; exact absurd e2 (by decide)
        · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; exact absurd e2 (by decide)
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint d012, Finset.card_union_of_disjoint d01]
    have hne_col : ∀ j : Fin 3, (col j).card = 0 → ∀ i : Fin 3, (i, j) ∉ D := fun j hc i hi => by
      have : (i, j) ∈ col j := Finset.mem_filter.mpr ⟨hi, rfl⟩
      rw [Finset.card_eq_zero.mp hc] at this; simp at this
    by_cases h0 : (col 0).card = 0
    · have hc1 : ∀ i : Fin 3, (i, 1) ∈ D := by
        intro i
        obtain ⟨⟨a, b⟩, hab, hd⟩ := hmin.1 (i, 0)
        rcases hd with heq | ⟨ha, hb⟩ | ⟨hb, _⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hab (hne_col 0 h0 i)
        · dsimp only at ha hb
          have hb1 : b = 1 := by fin_cases b <;> simp [P3, pathGraph] at hb ⊢
          subst ha; subst hb1; exact hab
        · dsimp only at hb; subst hb; exact absurd hab (hne_col 0 h0 a)
      have hdom1 : IsDominating (cartProd K3 P3) (col 1) := by
        rintro ⟨a, b⟩
        refine ⟨(a, 1), Finset.mem_filter.mpr ⟨hc1 a, rfl⟩, ?_⟩
        fin_cases b
        · exact Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)
      have hcard1 : (col 1).card ≤ 3 := by
        have hsub : col 1 ⊆ Finset.univ.image (fun i : Fin 3 => (i, (1 : Fin 3))) := fun ⟨a, b⟩ h =>
          Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Prod.ext rfl (Finset.mem_filter.mp h).2.symm⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have heq1 : col 1 = D := by
        by_contra hne
        exact hmin.2 (col 1) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩) hdom1
      rw [← heq1]; exact hcard1
    · by_cases h2 : (col 2).card = 0
      · have hc1 : ∀ i : Fin 3, (i, 1) ∈ D := by
          intro i
          obtain ⟨⟨a, b⟩, hab, hd⟩ := hmin.1 (i, 2)
          rcases hd with heq | ⟨ha, hb⟩ | ⟨hb, _⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hab (hne_col 2 h2 i)
          · dsimp only at ha hb
            have hb1 : b = 1 := by fin_cases b <;> simp [P3, pathGraph] at hb ⊢
            subst ha; subst hb1; exact hab
          · dsimp only at hb; subst hb; exact absurd hab (hne_col 2 h2 a)
        have hdom1 : IsDominating (cartProd K3 P3) (col 1) := by
          rintro ⟨a, b⟩
          refine ⟨(a, 1), Finset.mem_filter.mpr ⟨hc1 a, rfl⟩, ?_⟩
          fin_cases b
          · exact Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)
        have hcard1 : (col 1).card ≤ 3 := by
          have hsub : col 1 ⊆ Finset.univ.image (fun i : Fin 3 => (i, (1 : Fin 3))) := fun ⟨a, b⟩ h =>
            Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Prod.ext rfl (Finset.mem_filter.mp h).2.symm⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have heq1 : col 1 = D := by
          by_contra hne
          exact hmin.2 (col 1) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩) hdom1
        rw [← heq1]; exact hcard1
      · by_cases h1 : (col 1).card = 0
        · -- c0 ≥ 1, c2 ≥ 1, c1 = 0: every row has (i,0) or (i,2) in D; if both and that col has ≥2, drop!
          have hrow : ∀ i : Fin 3, (i, 0) ∈ D ∨ (i, 2) ∈ D := by
            intro i
            obtain ⟨⟨a, b⟩, hab, hd⟩ := hmin.1 (i, 1)
            rcases hd with heq | ⟨ha, hb⟩ | ⟨hb, _⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact absurd hab (hne_col 1 h1 i)
            · dsimp only at ha hb; subst ha
              fin_cases b
              · exact Or.inl hab
              · simp [P3, pathGraph] at hb
              · exact Or.inr hab
            · dsimp only at hb; subst hb; exact absurd hab (hne_col 1 h1 a)
          have hno_both : ∀ i : Fin 3, (i, 0) ∈ D → (i, 2) ∈ D → (col 0).card = 1 ∨ (col 2).card = 1 := by
            intro i hi0 hi2
            by_contra hbig
            push Not at hbig
            have h0_ge2 : 2 ≤ (col 0).card := by omega
            have hother : ∃ a : Fin 3, a ≠ i ∧ (a, 0) ∈ D := by
              obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_mem_ne h0_ge2 (i, 0)
              have hb0 : b = 0 := (Finset.mem_filter.mp hab).2
              exact ⟨a, fun h => hne (Prod.ext h hb0), hb0 ▸ (Finset.mem_filter.mp hab).1⟩
            obtain ⟨a, hai, ha0⟩ := hother
            have hdom' : IsDominating (cartProd K3 P3) (D.erase (i, 0)) := by
              rintro ⟨r, c⟩
              fin_cases c
              · refine ⟨(a, 0), Finset.mem_erase.mpr ⟨fun h => hai (congrArg Prod.fst h), ha0⟩, ?_⟩
                by_cases hr : r = a; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
              · by_cases hr : r = i
                · subst hr; exact ⟨(r, 2), Finset.mem_erase.mpr ⟨by simp, hi2⟩, Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
                · rcases hrow r with h0' | h2'
                  · exact ⟨(r, 0), Finset.mem_erase.mpr ⟨fun h => hr (congrArg Prod.fst h), h0'⟩,
                      Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
                  · exact ⟨(r, 2), Finset.mem_erase.mpr ⟨by intro h; simp at h, h2'⟩,
                      Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
              · obtain ⟨⟨p, q⟩, hpq⟩ := Finset.card_pos.mp (by omega : 0 < (col 2).card)
                have hq2 : q = 2 := (Finset.mem_filter.mp hpq).2
                have hp2 : (p, 2) ∈ D := hq2 ▸ (Finset.mem_filter.mp hpq).1
                refine ⟨(p, 2), Finset.mem_erase.mpr ⟨by intro h; simp at h, hp2⟩, ?_⟩
                by_cases hr : r = p; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
            exact hmin.2 _ (Finset.erase_ssubset hi0) hdom'
          have hle_col : ∀ j : Fin 3, (col j).card ≤ 3 := fun j => by
            have hsub : col j ⊆ Finset.univ.image (fun i : Fin 3 => (i, j)) := fun ⟨a, b⟩ h =>
              Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Prod.ext rfl (Finset.mem_filter.mp h).2.symm⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          have h0le := hle_col 0; have h2le := hle_col 2
          by_cases hc01 : (col 0).card = 1
          · by_cases hc2_le2 : (col 2).card ≤ 2
            · omega
            · -- col 2 has all 3 rows, so col 0 has some row i which is also in col 2, so col 2 \ {(i,2)}? No, col 2 = 3 dominates EVERYTHING!
              have hfull2 : ∀ r : Fin 3, (r, 2) ∈ D := by
                have hsub : (Finset.univ : Finset (Fin 3)) ⊆ (col 2).image Prod.fst :=
                  Finset.eq_univ_of_card _ (by
                    have hinj : Set.InjOn Prod.fst (col 2 : Set (Fin 3 × Fin 3)) := by
                      rintro ⟨a, b⟩ ha ⟨c, d⟩ hc heq
                      exact Prod.ext heq ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
                    rw [Finset.card_image_of_injOn hinj]; simp; omega) |>.symm.subset
                intro r
                obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp (hsub (Finset.mem_univ r))
                dsimp only at ha
                have hb2 : b = 2 := (Finset.mem_filter.mp hab).2
                exact ha ▸ hb2 ▸ (Finset.mem_filter.mp hab).1
              -- Drop any (i, 2) where (i, 0) ∈ D! Wait: then (i, 2) is hit vertically by other col 2, and (i, 1) by (i, 0)!
              obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (by omega : 0 < (col 0).card)
              have hj0 : j = 0 := (Finset.mem_filter.mp hij).2
              have hi0 : (i, 0) ∈ D := hj0 ▸ (Finset.mem_filter.mp hij).1
              have hdom' : IsDominating (cartProd K3 P3) (D.erase (i, 2)) := by
                rintro ⟨r, c⟩
                fin_cases c
                · refine ⟨(i, 0), Finset.mem_erase.mpr ⟨by simp, hi0⟩, ?_⟩
                  by_cases hr : r = i; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
                · by_cases hr : r = i
                  · subst hr; exact ⟨(r, 0), Finset.mem_erase.mpr ⟨by simp, hi0⟩, Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
                  · exact ⟨(r, 2), Finset.mem_erase.mpr ⟨fun h => hr (congrArg Prod.fst h), hfull2 r⟩,
                      Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
                · obtain ⟨a, hai⟩ : ∃ a : Fin 3, a ≠ i := by fin_cases i <;> decide
                  refine ⟨(a, 2), Finset.mem_erase.mpr ⟨fun h => hai (congrArg Prod.fst h), hfull2 a⟩, ?_⟩
                  by_cases hr : r = a; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
              exact absurd (hmin.2 _ (Finset.erase_ssubset (hfull2 i)) hdom') id
          · by_cases hc21 : (col 2).card = 1
            · by_cases hc0_le2 : (col 0).card ≤ 2
              · omega
              · have hfull0 : ∀ r : Fin 3, (r, 0) ∈ D := by
                  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ (col 0).image Prod.fst :=
                    Finset.eq_univ_of_card _ (by
                      have hinj : Set.InjOn Prod.fst (col 0 : Set (Fin 3 × Fin 3)) := by
                        rintro ⟨a, b⟩ ha ⟨c, d⟩ hc heq
                        exact Prod.ext heq ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
                      rw [Finset.card_image_of_injOn hinj]; simp; omega) |>.symm.subset
                  intro r
                  obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp (hsub (Finset.mem_univ r))
                  dsimp only at ha
                  have hb0 : b = 0 := (Finset.mem_filter.mp hab).2
                  exact ha ▸ hb0 ▸ (Finset.mem_filter.mp hab).1
                obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (by omega : 0 < (col 2).card)
                have hj2 : j = 2 := (Finset.mem_filter.mp hij).2
                have hi2 : (i, 2) ∈ D := hj2 ▸ (Finset.mem_filter.mp hij).1
                have hdom' : IsDominating (cartProd K3 P3) (D.erase (i, 0)) := by
                  rintro ⟨r, c⟩
                  fin_cases c
                  · obtain ⟨a, hai⟩ : ∃ a : Fin 3, a ≠ i := by fin_cases i <;> decide
                    refine ⟨(a, 0), Finset.mem_erase.mpr ⟨fun h => hai (congrArg Prod.fst h), hfull0 a⟩, ?_⟩
                    by_cases hr : r = a; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
                  · by_cases hr : r = i
                    · subst hr; exact ⟨(r, 2), Finset.mem_erase.mpr ⟨by simp, hi2⟩, Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
                    · exact ⟨(r, 0), Finset.mem_erase.mpr ⟨fun h => hr (congrArg Prod.fst h), hfull0 r⟩,
                        Or.inr (Or.inl ⟨rfl, by simp [P3, pathGraph]⟩)⟩
                  · refine ⟨(i, 2), Finset.mem_erase.mpr ⟨by simp, hi2⟩, ?_⟩
                    by_cases hr : r = i; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
                exact False.elim (hmin.2 _ (Finset.erase_ssubset (hfull0 i)) hdom')
            · -- Both col 0 and col 2 have card ≥ 2, so by pigeonhole some row i has both!
              have hboth : ∃ i : Fin 3, (i, 0) ∈ D ∧ (i, 2) ∈ D := by
                have h1' : 2 ≤ ((col 0).image Prod.fst).card := by
                  rw [Finset.card_image_of_injOn]
                  · omega
                  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc heq
                    exact Prod.ext heq ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
                have h2' : 2 ≤ ((col 2).image Prod.fst).card := by
                  rw [Finset.card_image_of_injOn]
                  · omega
                  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc heq
                    exact Prod.ext heq ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
                have hnd : ¬ Disjoint ((col 0).image Prod.fst) ((col 2).image Prod.fst) := by
                  intro hdisj
                  have := Finset.card_union_of_disjoint hdisj
                  have hle3 : ((col 0).image Prod.fst ∪ (col 2).image Prod.fst).card ≤ 3 := by
                    have h := Finset.card_le_univ ((col 0).image Prod.fst ∪ (col 2).image Prod.fst)
                    rwa [Fintype.card_fin] at h
                  omega
                obtain ⟨i, hi0, hi2⟩ := Finset.not_disjoint_iff.mp hnd
                obtain ⟨⟨a, b⟩, hab, ha⟩ := Finset.mem_image.mp hi0
                obtain ⟨⟨c, d⟩, hcd, hc⟩ := Finset.mem_image.mp hi2
                exact ⟨i, (ha ▸ (Finset.mem_filter.mp hab).2 ▸ (Finset.mem_filter.mp hab).1),
                  (hc ▸ (Finset.mem_filter.mp hcd).2 ▸ (Finset.mem_filter.mp hcd).1)⟩
              obtain ⟨i, hi0, hi2⟩ := hboth
              rcases hno_both i hi0 hi2 with h | h <;> contradiction
        · -- All three columns nonempty! So if any col has card ≥ 2, deleting one vertex leaves ALL 3 columns nonempty — still dominating!
          have hcol_le1 : ∀ j : Fin 3, (col j).card ≤ 1 := by
            intro j
            by_contra hgt1
            have hge2 : 2 ≤ (col j).card := by omega
            obtain ⟨⟨i, j'⟩, hij⟩ := Finset.card_pos.mp (by omega : 0 < (col j).card)
            have hj' : j' = j := (Finset.mem_filter.mp hij).2
            subst hj'
            have hiD : (i, j') ∈ D := (Finset.mem_filter.mp hij).1
            have hdom' : IsDominating (cartProd K3 P3) (D.erase (i, j')) := by
              rintro ⟨r, c⟩
              have hne_c : ∃ p ∈ col c, p ≠ (i, j') := by
                by_cases hcj : c = j'
                · subst hcj; obtain ⟨p, hp, hne⟩ := Finset.exists_mem_ne hge2 (i, c); exact ⟨p, hp, hne⟩
                · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by
                    have h0p : 0 < (col 0).card := by omega
                    have h1p : 0 < (col 1).card := by omega
                    have h2p : 0 < (col 2).card := by omega
                    fin_cases c
                    · exact h0p
                    · exact h1p
                    · exact h2p : 0 < (col c).card)
                  exact ⟨p, hp, fun h => hcj ((Finset.mem_filter.mp hp).2.symm.trans (congrArg Prod.snd h))⟩
              obtain ⟨⟨a, b⟩, hab, hne⟩ := hne_c
              have hb : b = c := (Finset.mem_filter.mp hab).2
              subst hb
              refine ⟨(a, b), Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hab).1⟩, ?_⟩
              by_cases hr : r = a; exact Or.inl (Prod.ext hr rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hr⟩)
            exact hmin.2 _ (Finset.erase_ssubset hiD) hdom'
          have := hcol_le1 0; have := hcol_le1 1; have := hcol_le1 2
          omega
  intro D hmin D' hdom'
  exact (hmin_le3 D hmin).trans (hdom_ge3 D' hdom')

private lemma not_wd_K3_spanP4_clean [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 4) (h0 h1 h2 h3 : W)
    (hnd : [h0, h1, h2, h3].Nodup)
    (hΔ : ∀ v : W, ∀ a b c : W, [a, b, c].Nodup → H.Adj v a → H.Adj v b → ¬ H.Adj v c)
    (e01 : H.Adj h0 h1) (e12 : H.Adj h1 h2) (e23 : H.Adj h2 h3) :
    ¬ WellDominated (cartProd (⊤ : SimpleGraph (Fin 3)) H) := by
  intro hwd
  have hne := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hne
  have hcov : ∀ w : W, w = h0 ∨ w = h1 ∨ w = h2 ∨ w = h3 := by
    have hsub : ({h0, h1, h2, h3} : Finset W) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hne]
    intro w
    have := hsub.symm ▸ Finset.mem_univ w
    simpa [or_assoc] using this
  have hno02 : ¬ H.Adj h0 h2 := fun h => hΔ h2 h1 h3 h0
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hne.2.1.2, Ne.symm hne.1.1⟩, Ne.symm hne.1.2.2, id⟩)
    e12.symm e23 h.symm
  have hno13 : ¬ H.Adj h1 h3 := fun h => hΔ h1 h0 h2 h3
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hne.1.2.1, hne.1.2.2⟩, hne.2.2.1, id⟩)
    e01.symm e12 h
  let D4 : Finset (Fin 3 × W) := {(0, h0), (1, h1), (2, h2), (0, h3)}
  have hD4_dom : IsDominating (cartProd (⊤ : SimpleGraph (Fin 3)) H) D4 := by
    rintro ⟨i, w⟩
    rcases hcov w with hw | hw | hw | hw <;> subst hw
    · exact ⟨(0, w), by simp [D4], if hi : i = 0 then Or.inl (Prod.ext hi rfl) else Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)⟩
    · exact ⟨(1, w), by simp [D4], if hi : i = 1 then Or.inl (Prod.ext hi rfl) else Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)⟩
    · exact ⟨(2, w), by simp [D4], if hi : i = 2 then Or.inl (Prod.ext hi rfl) else Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)⟩
    · exact ⟨(0, w), by simp [D4], if hi : i = 0 then Or.inl (Prod.ext hi rfl) else Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)⟩
  let D6 : Finset (Fin 3 × W) := (Finset.univ : Finset (Fin 3)) ×ˢ {h1, h2}
  have hD6_min : IsMinimalDominating (cartProd (⊤ : SimpleGraph (Fin 3)) H) D6 := by
    refine (isMinimalDom_iff_pn _ D6).mpr ⟨?_, ?_⟩
    · rintro ⟨i, w⟩
      rcases hcov w with hw | hw | hw | hw <;> subst hw
      · exact ⟨(i, h1), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, Or.inr (Or.inl ⟨rfl, e01.symm⟩)⟩
      · exact ⟨(i, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, Or.inl rfl⟩
      · exact ⟨(i, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, Or.inl rfl⟩
      · exact ⟨(i, h2), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp⟩, Or.inr (Or.inl ⟨rfl, e23⟩)⟩
    · rintro ⟨i, w⟩ hiw
      have hw : w = h1 ∨ w = h2 := by simpa [D6] using hiw
      rcases hw with hw | hw <;> subst hw
      · right
        refine ⟨(i, h0), by simp [D6, hne.1.1, hne.1.2.1], Or.inl ⟨rfl, e01.symm⟩, ?_⟩
        rintro ⟨j, x⟩ hjx hne_jx hadj
        have hx : x = w ∨ x = h2 := by simpa [D6] using hjx
        rcases hadj with ⟨hji, hx0⟩ | ⟨hx0, _⟩
        · dsimp only at hji hx0; subst hji
          rcases hx with rfl | rfl
          · exact hne_jx rfl
          · exact hno02 hx0.symm
        · dsimp only at hx0; rcases hx with rfl | rfl
          · exact hne.1.1 hx0.symm
          · exact hne.1.2.1 hx0.symm
      · right
        refine ⟨(i, h3), by simp [D6, Ne.symm hne.2.1.2, Ne.symm hne.2.2.1], Or.inl ⟨rfl, e23⟩, ?_⟩
        rintro ⟨j, x⟩ hjx hne_jx hadj
        have hx : x = h1 ∨ x = w := by simpa [D6] using hjx
        rcases hadj with ⟨hji, hx3⟩ | ⟨hx3, _⟩
        · dsimp only at hji hx3; subst hji
          rcases hx with rfl | rfl
          · exact hno13 hx3
          · exact hne_jx rfl
        · dsimp only at hx3; rcases hx with rfl | rfl
          · exact hne.2.1.2 hx3
          · exact hne.2.2.1 hx3
  have hle := hwd D6 hD6_min D4 hD4_dom
  have c6 : D6.card = 6 := by
    simp [D6, Finset.card_product, hne.2.1.1]
  have c4 : D4.card ≤ 4 := by
    have h1' : ({(2, h2), (0, h3)} : Finset (Fin 3 × W)).card ≤ 2 := Finset.card_le_two
    have h2' : ({(1, h1), (2, h2), (0, h3)} : Finset (Fin 3 × W)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by omega)
    exact (Finset.card_insert_le _ _).trans (by omega)
  omega

private lemma exists_max_simple_path [Fintype W] (H : SimpleGraph W) (hW : 1 ≤ Fintype.card W) :
    ∃ p : List W, p.Nodup ∧ p.IsChain H.Adj ∧ 1 ≤ p.length ∧
      ∀ q : List W, q.Nodup → q.IsChain H.Adj → q.length ≤ p.length := by
  classical
  let ok : List W → Prop := fun p => p.Nodup ∧ p.IsChain H.Adj
  have hbound : ∀ p : List W, p.Nodup → p.length ≤ Fintype.card W := fun p hp => hp.length_le_card
  have hex : ∃ k : ℕ, k ≤ Fintype.card W ∧ ∃ p : List W, ok p ∧ p.length = k := by
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    exact ⟨1, hW, [w₀], ⟨List.nodup_singleton w₀, List.isChain_singleton w₀⟩, rfl⟩
  let S := (Finset.range (Fintype.card W + 1)).filter (fun k => ∃ p : List W, ok p ∧ p.length = k)
  have hSne : S.Nonempty := by
    obtain ⟨k, hkle, hp⟩ := hex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩⟩
  let M := S.max' hSne
  have hMmem := Finset.max'_mem S hSne
  obtain ⟨p, ⟨hnd, hch⟩, hlen⟩ := (Finset.mem_filter.mp hMmem).2
  have hMge1 : 1 ≤ M := by
    obtain ⟨k, hkle, hp⟩ := hex
    have h1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      let ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      ⟨[w₀], ⟨List.nodup_singleton w₀, List.isChain_singleton w₀⟩, rfl⟩⟩
    exact Finset.le_max' S 1 h1
  refine ⟨p, hnd, hch, by omega, fun q hqnd hqch => ?_⟩
  have hqS : q.length ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound q hqnd; omega), q, ⟨hqnd, hqch⟩, rfl⟩
  have := Finset.le_max' S q.length hqS
  omega

private lemma deg_ge_three_of_mid_and_ext [DecidableEq W] (H : SimpleGraph W)
    (p : List W) (hnd : p.Nodup) (hch : p.IsChain H.Adj)
    (v : W) (hv : v ∉ p) (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < p.length)
    (hadj : H.Adj p[i] v) :
    ∃ a b c : W, [a, b, c].Nodup ∧ H.Adj p[i] a ∧ H.Adj p[i] b ∧ H.Adj p[i] c := by
  let a := p[i - 1]'(by omega)
  let b := p[i + 1]'hi2
  have hab : a ≠ b := fun h => by
    have heq := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, hi2⟩) h
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  have hav : a ≠ v := fun h => hv (h ▸ List.getElem_mem _)
  have hbv : b ≠ v := fun h => hv (h ▸ List.getElem_mem _)
  have hpa : H.Adj p[i] a := by
    have h := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    simpa [a, hidx] using h.symm
  have hpb : H.Adj p[i] b := List.isChain_iff_getElem.mp hch i (by omega)
  exact ⟨a, b, v, by simp [hab, hav, hbv], hpa, hpb, hadj⟩

private lemma prop_completefactor (m : ℕ) (hm : 2 ≤ m) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hW : 2 ≤ Fintype.card W) (hWm : Fintype.card W ≤ m)
    (hHc : H.Connected) (hwd : WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) H)) :
    (m ≠ 3 ∧ Nonempty (H ≃g (⊤ : SimpleGraph (Fin m)))) ∨
    (m = 3 ∧ (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) ∨ Nonempty (H ≃g pathGraph 3))) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hKm_conn : (⊤ : SimpleGraph (Fin m)).Connected :=
    ⟨fun a b => by
      by_cases h : a = b; subst h; exact SimpleGraph.Reachable.refl a
      exact SimpleGraph.Adj.reachable h⟩
  obtain ⟨D₁, hD₁⟩ := exists_minDomSet (⊤ : SimpleGraph (Fin m))
  obtain ⟨D₂, hD₂⟩ := exists_minDomSet H
  have hD₁card : D₁.card = 1 := by
    have h1 : D₁.card ≤ 1 := hD₁.2 {⟨0, by omega⟩} fun i =>
      ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, if h : i = ⟨0, by omega⟩ then Or.inl h else Or.inr (Ne.symm h)⟩
    have hpos : 0 < D₁.card := let ⟨u, hu, _⟩ := hD₁.1 ⟨0, by omega⟩; Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have heq := (prop_foundational (⊤ : SimpleGraph (Fin m)) H (by simp; omega) hW hKm_conn hHc hwd D₁ D₂ hD₁ hD₂).2.2
  rw [hD₁card, one_mul, Fintype.card_fin] at heq
  have hD₂pos : 1 ≤ D₂.card := by
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    obtain ⟨u, hu, _⟩ := hD₂.1 w₀; exact Finset.card_pos.mpr ⟨u, hu⟩
  have hW_eq_m : Fintype.card W = m := by nlinarith
  have hD₂_eq_1 : D₂.card = 1 := by nlinarith
  by_cases hcomp : ∀ u v : W, u ≠ v → H.Adj u v
  · have e := Fintype.equivFinOfCardEq hW_eq_m
    have hiso : H ≃g (⊤ : SimpleGraph (Fin m)) :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.top_adj]
          constructor
          · intro hne; exact hcomp a b (fun h => hne (congrArg e h))
          · intro hab heq; exact H.loopless.irrefl _ (e.injective heq ▸ hab) }
    by_cases hm3 : m = 3
    · subst hm3; exact Or.inr ⟨rfl, Or.inl ⟨hiso⟩⟩
    · exact Or.inl ⟨hm3, ⟨hiso⟩⟩
  · push Not at hcomp
    obtain ⟨x₀, y₀, hxy_ne, hxy_nadj⟩ := hcomp
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt
      have hm2 : m = 2 := by omega
      have hW2 : Fintype.card W = 2 := by omega
      obtain ⟨u, hu, hvu⟩ := hD₂.1 x₀
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hD₂_eq_1
      subst hw
      have h1 := hD₂.1 x₀; have h2 := hD₂.1 y₀
      simp only [Finset.mem_singleton, exists_eq_left] at h1 h2
      rcases h1 with rfl | hx <;> rcases h2 with rfl | hy
      · exact hxy_ne rfl
      · exact hxy_nadj hy
      · exact hxy_nadj hx.symm
      · have hsub : ({x₀, y₀} : Finset W) = Finset.univ := Finset.eq_univ_of_card _ (by simp [hxy_ne, hW2])
        have : w ∈ ({x₀, y₀} : Finset W) := hsub.symm ▸ Finset.mem_univ w
        rcases Finset.mem_insert.mp this with rfl | h
        · exact H.loopless.irrefl _ hx
        · exact H.loopless.irrefl _ ((Finset.mem_singleton.mp h) ▸ hy)
    by_cases hm3 : m = 3
    · subst hm3
      obtain ⟨h1, hD₂eq⟩ := Finset.card_eq_one.mp hD₂_eq_1
      have h1dom : ∀ w : W, w = h1 ∨ H.Adj h1 w := fun w => by
        obtain ⟨u, hu, hd⟩ := hD₂.1 w; rw [hD₂eq, Finset.mem_singleton] at hu; subst hu; exact hd
      have hh0_ne : x₀ ≠ h1 := fun h => hxy_nadj (by rcases h1dom y₀ with hy | ha; exact absurd (h.trans hy.symm) hxy_ne; exact h ▸ ha)
      have hh2_ne : y₀ ≠ h1 := fun h => hxy_nadj (by rcases h1dom x₀ with hx | ha; exact absurd (hx.trans h.symm) hxy_ne; exact (h ▸ ha).symm)
      have e01 : H.Adj x₀ h1 := (h1dom x₀ |>.resolve_left hh0_ne).symm
      have e12 : H.Adj h1 y₀ := h1dom y₀ |>.resolve_left hh2_ne
      let fn : Fin 3 → W := fun i => match i with | 0 => x₀ | 1 => h1 | 2 => y₀
      have hfn_inj : Function.Injective fn := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp [fn] at hab <;>
          first | rfl | exact absurd hab hh0_ne | exact absurd hab.symm hh0_ne
                | exact absurd hab hxy_ne | exact absurd hab.symm hxy_ne
                | exact absurd hab hh2_ne | exact absurd hab.symm hh2_ne
      have hfn_bij : Function.Bijective fn := (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, by rw [Fintype.card_fin]; omega⟩
      let e := Equiv.ofBijective fn hfn_bij
      have hiso : pathGraph 3 ≃g H :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            have hnyx : ¬ H.Adj y₀ x₀ := fun h => hxy_nadj h.symm
            fin_cases a <;> fin_cases b <;> dsimp [e, fn, pathGraph] <;>
              simp [e01, e01.symm, e12, e12.symm, hxy_nadj, hnyx] }
      exact Or.inr ⟨rfl, Or.inr ⟨hiso.symm⟩⟩
    · -- m ≥ 4, non-complete, γ(H) = 1: reproduce Rall's exact proof of Prop 20(3)!
      exfalso
      have hm4 : 4 ≤ m := by omega
      obtain ⟨h1, hD₂eq⟩ := Finset.card_eq_one.mp hD₂_eq_1
      have h1dom : ∀ w : W, w = h1 ∨ H.Adj h1 w := fun w => by
        obtain ⟨u, hu, hd⟩ := hD₂.1 w; rw [hD₂eq, Finset.mem_singleton] at hu; subst hu; exact hd
      obtain ⟨A, hsubA, hAmax⟩ := exists_maxIndep_superset H {x₀, y₀} (by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact H.loopless.irrefl _ hab
        · exact hxy_nadj hab
        · exact hxy_nadj hab.symm
        · exact H.loopless.irrefl _ hab)
      have hA_ge2 : 2 ≤ A.card := by
        have h2 : ({x₀, y₀} : Finset W).card = 2 := by simp [hxy_ne]
        exact h2 ▸ Finset.card_le_card hsubA
      have hh1_notA : h1 ∉ A := by
        intro hmem
        have hxA : x₀ ∈ A := hsubA (by simp)
        have hne : x₀ ≠ h1 := fun h => by
          have hyA : y₀ ∈ A := hsubA (by simp)
          rcases h1dom y₀ with rfl | ha
          · exact hxy_ne h
          · exact hAmax.1 h1 hmem y₀ hyA ha
        exact hAmax.1 h1 hmem x₀ hxA (h1dom x₀ |>.resolve_left hne)
      have hP1 := (prop_foundational (⊤ : SimpleGraph (Fin m)) H (by simp; omega) hW hKm_conn hHc hwd D₁ D₂ hD₁ hD₂).1
      let last : Fin m := ⟨m - 1, by omega⟩
      by_cases hA_full : A.card = m - 1
      · obtain ⟨hm_v, hm_A⟩ : ∃ hm_v, hm_v ∈ A := Finset.card_pos.mp (by omega)
        let S : Finset (Fin m × W) :=
          ((Finset.univ.erase last) ×ˢ {hm_v}) ∪ ({last} ×ˢ (A.erase hm_v))
        have hSdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) S := by
          rintro ⟨i, w⟩
          by_cases hw1 : w = h1
          · rw [hw1]
            by_cases hi : i = last
            · subst hi
              obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hm_A]; omega : 0 < (A.erase hm_v).card)
              have haA : a ∈ A := Finset.mem_of_mem_erase ha
              have hne : a ≠ h1 := fun h => hh1_notA (h ▸ haA)
              exact ⟨(last, a), Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ha⟩),
                Or.inr (Or.inl ⟨rfl, (h1dom a |>.resolve_left hne).symm⟩)⟩
            · exact ⟨(i, hm_v), Finset.mem_union_left _ (Finset.mem_product.mpr
                ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, Finset.mem_singleton_self _⟩),
                Or.inr (Or.inl ⟨rfl, (h1dom hm_v |>.resolve_left (fun h => hh1_notA (h ▸ hm_A))).symm⟩)⟩
          · have hwA : w ∈ A := by
              have hsub : A ⊆ Finset.univ.erase h1 := fun a ha => Finset.mem_erase.mpr ⟨fun h => hh1_notA (h ▸ ha), Finset.mem_univ _⟩
              have heqA : A = Finset.univ.erase h1 := Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_erase_of_mem (Finset.mem_univ h1), Finset.card_univ, hW_eq_m, hA_full])
              rw [heqA]; exact Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ _⟩
            by_cases hwm : w = hm_v
            · subst hwm
              by_cases hi : i = last
              · exact ⟨(⟨0, by omega⟩, w), Finset.mem_union_left _ (Finset.mem_product.mpr
                  ⟨Finset.mem_erase.mpr ⟨by simp [last]; omega, Finset.mem_univ _⟩, Finset.mem_singleton_self _⟩),
                  Or.inr (Or.inr ⟨rfl, by simp [hi, last]; omega⟩)⟩
              · exact ⟨(i, w), Finset.mem_union_left _ (Finset.mem_product.mpr
                  ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
            · refine ⟨(last, w), Finset.mem_union_right _ (Finset.mem_product.mpr
                ⟨Finset.mem_singleton_self _, Finset.mem_erase.mpr ⟨hwm, hwA⟩⟩), ?_⟩
              by_cases hi : i = last
              · exact Or.inl (Prod.ext hi rfl)
              · exact Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)
        have hSmin : IsMinimalDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) S := by
          refine (isMinimalDom_iff_pn _ S).mpr ⟨hSdom, ?_⟩
          rintro ⟨i, w⟩ hiw
          rcases Finset.mem_union.mp hiw with hL | hR
          · have hi_ne : i ≠ last := (Finset.mem_erase.mp (Finset.mem_product.mp hL).1).1
            have hw_eq : w = hm_v := Finset.mem_singleton.mp (Finset.mem_product.mp hL).2
            rw [hw_eq]
            right
            refine ⟨(i, h1), ?_, Or.inl ⟨rfl, (h1dom hm_v |>.resolve_left (fun h => hh1_notA (h ▸ hm_A))).symm⟩, ?_⟩
            · intro hmem
              rcases Finset.mem_union.mp hmem with hm1 | hm2
              · have hheq : h1 = hm_v := Finset.mem_singleton.mp (Finset.mem_product.mp hm1).2
                exact hh1_notA (hheq ▸ hm_A)
              · exact hi_ne (Finset.mem_singleton.mp (Finset.mem_product.mp hm2).1)
            · rintro ⟨j, x⟩ hjx hne hadj
              rcases Finset.mem_union.mp hjx with hjL | hjR
              · have hx : x = hm_v := Finset.mem_singleton.mp (Finset.mem_product.mp hjL).2
                subst hx
                rcases hadj with ⟨hji, _⟩ | ⟨hji, _⟩
                · dsimp only at hji; exact hne (Prod.ext hji rfl)
                · dsimp only at hji; exact hh1_notA (hji.symm ▸ hm_A)
              · have hj_eq : j = last := Finset.mem_singleton.mp (Finset.mem_product.mp hjR).1
                have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_product.mp hjR).2
                subst hj_eq
                rcases hadj with ⟨hli, _⟩ | ⟨hxh, _⟩
                · dsimp only at hli; exact hi_ne hli.symm
                · dsimp only at hxh; exact hh1_notA (hxh ▸ hxA)
          · have hi_eq : i = last := Finset.mem_singleton.mp (Finset.mem_product.mp hR).1
            have hw_er : w ∈ A.erase hm_v := (Finset.mem_product.mp hR).2
            subst hi_eq
            left
            rintro ⟨j, x⟩ hjx hne hadj
            rcases Finset.mem_union.mp hjx with hjL | hjR
            · have hj_ne : j ≠ last := (Finset.mem_erase.mp (Finset.mem_product.mp hjL).1).1
              have hx : x = hm_v := Finset.mem_singleton.mp (Finset.mem_product.mp hjL).2
              subst hx
              rcases hadj with ⟨hlj, _⟩ | ⟨hwm, _⟩
              · exact hj_ne hlj.symm
              · exact (Finset.mem_erase.mp hw_er).1 hwm
            · have hj_eq : j = last := Finset.mem_singleton.mp (Finset.mem_product.mp hjR).1
              have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_product.mp hjR).2
              subst hj_eq
              rcases hadj with ⟨_, hwx⟩ | ⟨_, hll⟩
              · exact hAmax.1 w (Finset.mem_of_mem_erase hw_er) x hxA hwx
              · exact hll rfl
        have hScard : S.card = 2 * m - 3 := by
          rw [Finset.card_union_of_disjoint]
          · simp only [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ last),
              Finset.card_univ, Fintype.card_fin, Finset.card_singleton, mul_one, one_mul,
              Finset.card_erase_of_mem hm_A, hA_full]
            omega
          · rw [Finset.disjoint_left]; intro ⟨i, w⟩ hL hR
            exact (Finset.mem_erase.mp (Finset.mem_product.mp hL).1).1
              (Finset.mem_singleton.mp (Finset.mem_product.mp hR).1)
        have hle := hwd S hSmin (D₁ ×ˢ Finset.univ) hP1.1
        simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul, hW_eq_m] at hle
        omega
      · have hA_lt : A.card < m - 1 := by
          have hsub : A ⊆ Finset.univ.erase h1 := fun a ha => Finset.mem_erase.mpr ⟨fun h => hh1_notA (h ▸ ha), Finset.mem_univ _⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ h1), Finset.card_univ, hW_eq_m] at hle
          omega
        have h2_ex : ∃ h2 : W, h2 ∉ insert h1 A := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ : Finset W) ⊆ insert h1 A := fun w _ => hall w
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hh1_notA, Finset.card_univ, hW_eq_m] at hle
          omega
        obtain ⟨h2, hh2⟩ := h2_ex
        have hh2_ne1 : h2 ≠ h1 := fun h => hh2 (by simp [h])
        have hh2_nA : h2 ∉ A := fun h => hh2 (by simp [h])
        let R : Finset (Fin m × W) := ((Finset.univ.erase last) ×ˢ {h1}) ∪ ({last} ×ˢ A)
        have hRdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) R := by
          rintro ⟨i, w⟩
          by_cases hw1 : w = h1
          · rw [hw1]
            by_cases hi : i = last
            · exact ⟨(⟨0, by omega⟩, h1), Finset.mem_union_left _ (Finset.mem_product.mpr
                ⟨Finset.mem_erase.mpr ⟨by simp [last]; omega, Finset.mem_univ _⟩, Finset.mem_singleton_self _⟩),
                Or.inr (Or.inr ⟨rfl, by simp [hi, last]; omega⟩)⟩
            · exact ⟨(i, h1), Finset.mem_union_left _ (Finset.mem_product.mpr
                ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
          · by_cases hi : i = last
            · subst hi
              by_cases hwA : w ∈ A
              · exact ⟨(last, w), Finset.mem_union_right _ (Finset.mem_product.mpr
                  ⟨Finset.mem_singleton_self _, hwA⟩), Or.inl rfl⟩
              · obtain ⟨a, haA, haw⟩ := hAmax.2 w hwA
                exact ⟨(last, a), Finset.mem_union_right _ (Finset.mem_product.mpr
                  ⟨Finset.mem_singleton_self _, haA⟩), Or.inr (Or.inl ⟨rfl, haw⟩)⟩
            · exact ⟨(i, h1), Finset.mem_union_left _ (Finset.mem_product.mpr
                ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, Finset.mem_singleton_self _⟩),
                Or.inr (Or.inl ⟨rfl, h1dom w |>.resolve_left hw1⟩)⟩
        have hRmin : IsMinimalDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) R := by
          refine (isMinimalDom_iff_pn _ R).mpr ⟨hRdom, ?_⟩
          rintro ⟨i, w⟩ hiw
          rcases Finset.mem_union.mp hiw with hL | hR
          · have hi_ne : i ≠ last := (Finset.mem_erase.mp (Finset.mem_product.mp hL).1).1
            have hw1 : w = h1 := Finset.mem_singleton.mp (Finset.mem_product.mp hL).2
            rw [hw1]
            right
            refine ⟨(i, h2), ?_, Or.inl ⟨rfl, h1dom h2 |>.resolve_left hh2_ne1⟩, ?_⟩
            · intro hmem
              rcases Finset.mem_union.mp hmem with hm1 | hm2
              · exact hh2_ne1 (Finset.mem_singleton.mp (Finset.mem_product.mp hm1).2)
              · exact hi_ne (Finset.mem_singleton.mp (Finset.mem_product.mp hm2).1)
            · rintro ⟨j, x⟩ hjx hne hadj
              rcases Finset.mem_union.mp hjx with hjL | hjR
              · have hx : x = h1 := Finset.mem_singleton.mp (Finset.mem_product.mp hjL).2
                subst hx
                rcases hadj with ⟨hji, _⟩ | ⟨hh, _⟩
                · dsimp only at hji; exact hne (Prod.ext hji rfl)
                · dsimp only at hh; exact hh2_ne1 hh.symm
              · have hj_eq : j = last := Finset.mem_singleton.mp (Finset.mem_product.mp hjR).1
                have hxA : x ∈ A := (Finset.mem_product.mp hjR).2
                subst hj_eq
                rcases hadj with ⟨hli, _⟩ | ⟨hh, _⟩
                · dsimp only at hli; exact hi_ne hli.symm
                · dsimp only at hh; exact hh2_nA (hh ▸ hxA)
          · have hi_eq : i = last := Finset.mem_singleton.mp (Finset.mem_product.mp hR).1
            have hwA : w ∈ A := (Finset.mem_product.mp hR).2
            subst hi_eq
            left
            rintro ⟨j, x⟩ hjx hne hadj
            rcases Finset.mem_union.mp hjx with hjL | hjR
            · have hj_ne : j ≠ last := (Finset.mem_erase.mp (Finset.mem_product.mp hjL).1).1
              have hx : x = h1 := Finset.mem_singleton.mp (Finset.mem_product.mp hjL).2
              subst hx
              rcases hadj with ⟨hlj, _⟩ | ⟨hw1, _⟩
              · dsimp only at hlj; exact hj_ne hlj.symm
              · dsimp only at hw1; exact hh1_notA (hw1 ▸ hwA)
            · have hj_eq : j = last := Finset.mem_singleton.mp (Finset.mem_product.mp hjR).1
              have hxA : x ∈ A := (Finset.mem_product.mp hjR).2
              subst hj_eq
              rcases hadj with ⟨_, hwx⟩ | ⟨_, hll⟩
              · exact hAmax.1 w hwA x hxA hwx
              · exact hll rfl
        have hRcard : R.card = m - 1 + A.card := by
          rw [Finset.card_union_of_disjoint]
          · simp
          · rw [Finset.disjoint_left]; intro ⟨i, w⟩ hL hR
            exact (Finset.mem_erase.mp (Finset.mem_product.mp hL).1).1
              (Finset.mem_singleton.mp (Finset.mem_product.mp hR).1)
        have hle := hwd R hRmin (D₁ ×ˢ Finset.univ) hP1.1
        simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul, hW_eq_m] at hle
        omega

private lemma prop_connectedm2 [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hW : 3 ≤ Fintype.card W) (hHc : H.Connected) :
    ¬ WellDominated (cartProd (⊤ : SimpleGraph (Fin 2)) H) := by
  intro hwd
  have hK2_conn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    ⟨fun a b => if h : a = b then h ▸ SimpleGraph.Reachable.refl a else SimpleGraph.Adj.reachable h⟩
  obtain ⟨D₁, hD₁⟩ := exists_minDomSet (⊤ : SimpleGraph (Fin 2))
  obtain ⟨D₂, hD₂⟩ := exists_minDomSet H
  have hD₁card : D₁.card = 1 := by
    have h1 : D₁.card ≤ 1 := hD₁.2 {0} fun i => ⟨0, Finset.mem_singleton_self _, if h : i = 0 then Or.inl h else Or.inr (Ne.symm h)⟩
    have hpos : 0 < D₁.card := let ⟨u, hu, _⟩ := hD₁.1 0; Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hP1 := (prop_foundational (⊤ : SimpleGraph (Fin 2)) H (by simp) (by omega) hK2_conn hHc hwd D₁ D₂ hD₁ hD₂).1
  obtain ⟨h, a, b, hab, ha, hb⟩ : ∃ h a b : W, a ≠ b ∧ H.Adj h a ∧ H.Adj h b := by
    by_contra hno; push Not at hno
    obtain ⟨p, hnd, hch, hlen, hmax⟩ := exists_max_simple_path H (by omega)
    have hlen_le2 : p.length ≤ 2 := by
      by_contra hgt
      have hi : 0 + 1 < p.length := by omega
      have h1 := (List.isChain_iff_getElem.mp hch 0 (by omega)).symm
      have h2 := List.isChain_iff_getElem.mp hch 1 (by omega)
      have hne : p[0]'(by omega) ≠ p[2]'(by omega) := fun e => by
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) e
        simp at this
      exact absurd h2 (hno (p[1]'(by omega)) (p[0]'(by omega)) (p[2]'(by omega)) hne h1)
    have hall : ∀ v : W, v ∈ p := by
      intro v; by_contra hv
      obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ∈ p := List.exists_mem_of_length_pos (by omega)
      obtain ⟨q⟩ := hHc.preconnected w₀ v
      have hstep : ∀ {x y : W} (r : H.Walk x y), x ∈ p → y ∉ p → ∃ u ∈ p, ∃ z ∉ p, H.Adj u z := by
        intro x y r
        induction r with
        | nil => intro hx hy; exact absurd hx hy
        | @cons x z y hxz r ih =>
          intro hx hy
          by_cases hz : z ∈ p
          · exact ih hz hy
          · exact ⟨x, hx, z, hz, hxz⟩
      obtain ⟨u, hu, z, hz, huz⟩ := hstep q hw₀ hv
      have hlen_eq : p.length = 2 := by
        have : p.length = 1 ∨ p.length = 2 := by omega
        rcases this with h1 | h2
        · have : p.length < (z :: p).length := by simp
          have hnd' : (z :: p).Nodup := List.nodup_cons.mpr ⟨hz, hnd⟩
          have hch' : (z :: p).IsChain H.Adj := by
            match p, h1, hu with
            | [w], _, hu' => simp at hu'; subst hu'; exact List.IsChain.cons_cons huz.symm (List.isChain_singleton _)
          exact absurd (hmax (z :: p) hnd' hch') (by omega)
        · exact h2
      match p, hlen_eq, hnd, hch, hu with
      | [x, y], _, hnd', hch', hu' =>
        have hxy : H.Adj x y := List.isChain_cons_cons.mp hch' |>.1
        have hx_ne_y : x ≠ y := by simp at hnd'; exact hnd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl
        · have hz_ne_y : z ≠ y := fun h => hz (by simp [h])
          exact absurd huz (hno u y z hz_ne_y.symm hxy)
        · have hz_ne_x : z ≠ x := fun h => hz (by simp [h])
          exact absurd huz (hno u x z hz_ne_x.symm hxy.symm)
    have hcard_le : Fintype.card W ≤ p.length := by
      have hsub : (Finset.univ : Finset W) ⊆ p.toFinset := fun v _ => List.mem_toFinset.mpr (hall v)
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le p)
    omega
  let N : Finset W := {h, a, b}
  let S : Finset (Fin 2 × W) := (Finset.univ ×ˢ {h}) ∪ (({0} : Finset (Fin 2)) ×ˢ (Finset.univ \ N))
  have hSdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin 2)) H) S := by
    rintro ⟨i, w⟩
    by_cases hwN : w ∈ N
    · simp only [N, Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with rfl | rfl | rfl
      · exact ⟨(i, w), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
      · exact ⟨(i, h), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, ha⟩)⟩
      · exact ⟨(i, h), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, hb⟩)⟩
    · refine ⟨(0, w), Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩), ?_⟩
      by_cases hi : i = 0; exact Or.inl (Prod.ext hi rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)
  have hNcard : N.card = 3 := by
    have hha : h ≠ a := fun e => H.loopless.irrefl _ (e ▸ ha)
    have hhb : h ≠ b := fun e => H.loopless.irrefl _ (e ▸ hb)
    simp [N, hha, hhb, hab]
  have hScard : S.card ≤ Fintype.card W - 1 := by
    refine (Finset.card_union_le _ _).trans ?_
    have hsd : (Finset.univ \ N).card + N.card = Fintype.card W := by
      simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
    simp only [Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one, one_mul, Fintype.card_fin]
    omega
  have hle := hP1.2 S hSdom
  simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul] at hle
  omega

private lemma prop_connectedm3 [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hW : 4 ≤ Fintype.card W) (hHc : H.Connected) :
    ¬ WellDominated (cartProd (⊤ : SimpleGraph (Fin 3)) H) := by
  intro hwd
  have hK3_conn : (⊤ : SimpleGraph (Fin 3)).Connected :=
    ⟨fun a b => if h : a = b then h ▸ SimpleGraph.Reachable.refl a else SimpleGraph.Adj.reachable h⟩
  obtain ⟨D₁, hD₁⟩ := exists_minDomSet (⊤ : SimpleGraph (Fin 3))
  obtain ⟨D₂, hD₂⟩ := exists_minDomSet H
  have hD₁card : D₁.card = 1 := by
    have h1 : D₁.card ≤ 1 := hD₁.2 {0} fun i => ⟨0, Finset.mem_singleton_self _, if h : i = 0 then Or.inl h else Or.inr (Ne.symm h)⟩
    have hpos : 0 < D₁.card := let ⟨u, hu, _⟩ := hD₁.1 0; Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hP1 := (prop_foundational (⊤ : SimpleGraph (Fin 3)) H (by simp) (by omega) hK3_conn hHc hwd D₁ D₂ hD₁ hD₂).1
  by_cases hdeg3 : ∃ h a b c : W, [a, b, c].Nodup ∧ H.Adj h a ∧ H.Adj h b ∧ H.Adj h c
  · obtain ⟨h, a, b, c, hnd, ha, hb, hc⟩ := hdeg3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    let N : Finset W := {h, a, b, c}
    let S : Finset (Fin 3 × W) := (Finset.univ ×ˢ {h}) ∪ (({0} : Finset (Fin 3)) ×ˢ (Finset.univ \ N))
    have hSdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin 3)) H) S := by
      rintro ⟨i, w⟩
      by_cases hwN : w ∈ N
      · simp only [N, Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl | rfl | rfl
        · exact ⟨(i, w), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
        · exact ⟨(i, h), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, ha⟩)⟩
        · exact ⟨(i, h), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, hb⟩)⟩
        · exact ⟨(i, h), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, hc⟩)⟩
      · refine ⟨(0, w), Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩⟩), ?_⟩
        by_cases hi : i = 0; exact Or.inl (Prod.ext hi rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)
    have hNcard : N.card = 4 := by
      have hha : h ≠ a := fun e => H.loopless.irrefl _ (e ▸ ha)
      have hhb : h ≠ b := fun e => H.loopless.irrefl _ (e ▸ hb)
      have hhc : h ≠ c := fun e => H.loopless.irrefl _ (e ▸ hc)
      simp [N, hha, hhb, hhc, hnd]
    have hScard : S.card ≤ Fintype.card W - 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have hsd : (Finset.univ \ N).card + N.card = Fintype.card W := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      simp only [Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one, one_mul, Fintype.card_fin]
      omega
    have hle := hP1.2 S hSdom
    simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul] at hle
    omega
  · push Not at hdeg3
    obtain ⟨p, hnd, hch, hlen, hmax⟩ := exists_max_simple_path H (by omega)
    by_cases h5 : 5 ≤ p.length
    · let h0 := p[0]'(by omega)
      let h1 := p[1]'(by omega)
      let h2 := p[2]'(by omega)
      let h3 := p[3]'(by omega)
      let h4 := p[4]'(by omega)
      have e01 : H.Adj h0 h1 := List.isChain_iff_getElem.mp hch 0 (by omega)
      have e12 : H.Adj h1 h2 := List.isChain_iff_getElem.mp hch 1 (by omega)
      have e23 : H.Adj h2 h3 := List.isChain_iff_getElem.mp hch 2 (by omega)
      have e34 : H.Adj h3 h4 := List.isChain_iff_getElem.mp hch 3 (by omega)
      have hne_idx : ∀ i j (hi : i < p.length) (hj : j < p.length), i ≠ j → p[i]'hi ≠ p[j]'hj :=
        fun i j hi hj hij e => hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e))
      let M : Finset W := {h1, h2, h3}
      have hMcard : M.card = 3 := by
        have h12' : h1 ≠ h2 := hne_idx 1 2 (by omega) (by omega) (by omega)
        have h13' : h1 ≠ h3 := hne_idx 1 3 (by omega) (by omega) (by omega)
        have h23' : h2 ≠ h3 := hne_idx 2 3 (by omega) (by omega) (by omega)
        simp [M, h12', h13', h23']
      have h0M : h0 ∉ M := by
        have h01' : h0 ≠ h1 := hne_idx 0 1 (by omega) (by omega) (by omega)
        have h02' : h0 ≠ h2 := hne_idx 0 2 (by omega) (by omega) (by omega)
        have h03' : h0 ≠ h3 := hne_idx 0 3 (by omega) (by omega) (by omega)
        simp [M, h01', h02', h03']
      have h4M : h4 ∉ M := by
        have h41' : h4 ≠ h1 := hne_idx 4 1 (by omega) (by omega) (by omega)
        have h42' : h4 ≠ h2 := hne_idx 4 2 (by omega) (by omega) (by omega)
        have h43' : h4 ≠ h3 := hne_idx 4 3 (by omega) (by omega) (by omega)
        simp [M, h41', h42', h43']
      let A : Finset (Fin 3 × W) := (({1, 2} : Finset (Fin 3)) ×ˢ {h2}) ∪ (({0} : Finset (Fin 3)) ×ˢ (Finset.univ \ M))
      have hAdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin 3)) H) A := by
        rintro ⟨i, w⟩
        by_cases hwM : w ∈ M
        · simp only [M, Finset.mem_insert, Finset.mem_singleton] at hwM
          have h1_mem : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
          have h2_mem : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
          fin_cases i
          · rcases hwM with rfl | rfl | rfl
            · exact ⟨(0, h0), Finset.mem_union_right _ (Finset.mem_product.mpr
                ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0M⟩⟩), Or.inr (Or.inl ⟨rfl, e01⟩)⟩
            · exact ⟨(1, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1_mem, Finset.mem_singleton_self _⟩),
                Or.inr (Or.inr ⟨rfl, by simp⟩)⟩
            · exact ⟨(0, h4), Finset.mem_union_right _ (Finset.mem_product.mpr
                ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h4M⟩⟩), Or.inr (Or.inl ⟨rfl, e34.symm⟩)⟩
          · rcases hwM with rfl | rfl | rfl
            · exact ⟨(1, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1_mem, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, e12.symm⟩)⟩
            · exact ⟨(1, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1_mem, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
            · exact ⟨(1, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1_mem, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, e23⟩)⟩
          · rcases hwM with rfl | rfl | rfl
            · exact ⟨(2, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h2_mem, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, e12.symm⟩)⟩
            · exact ⟨(2, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h2_mem, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
            · exact ⟨(2, h2), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h2_mem, Finset.mem_singleton_self _⟩), Or.inr (Or.inl ⟨rfl, e23⟩)⟩
        · refine ⟨(0, w), Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwM⟩⟩), ?_⟩
          by_cases hi : i = 0; exact Or.inl (Prod.ext hi rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)
      have hAcard : A.card ≤ Fintype.card W - 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
        have hsd : (Finset.univ \ M).card + M.card = Fintype.card W := by
          simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
        simp only [Finset.card_product, Finset.card_singleton, mul_one, one_mul, h12]
        omega
      have hle := hP1.2 A hAdom
      simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul] at hle
      omega
    · have hlen_le4 : p.length ≤ 4 := by omega
      have hall : ∀ v : W, v ∈ p := by
        intro v; by_contra hv
        obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ∈ p := List.exists_mem_of_length_pos (by omega)
        obtain ⟨q⟩ := hHc.preconnected w₀ v
        have hstep : ∀ {x y : W} (r : H.Walk x y), x ∈ p → y ∉ p → ∃ u ∈ p, ∃ z ∉ p, H.Adj u z := by
          intro x y r
          induction r with
          | nil => intro hx hy; exact absurd hx hy
          | @cons x z y hxz r ih =>
            intro hx hy
            by_cases hz : z ∈ p; exact ih hz hy
            exact ⟨x, hx, z, hz, hxz⟩
        obtain ⟨u, hu, z, hz, huz⟩ := hstep q hw₀ hv
        obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp hu
        by_cases hi0 : i = 0
        · subst hi0
          have hch' : (z :: p).IsChain H.Adj := by
            cases p with
            | nil => simp at hi
            | cons a t => simp at huz ⊢; exact ⟨huz.symm, hch⟩
          have := hmax (z :: p) (List.nodup_cons.mpr ⟨hz, hnd⟩) hch'
          simp at this
        · by_cases hil : i + 1 = p.length
          · have hch' : (p ++ [z]).IsChain H.Adj := by
              refine List.IsChain.append hch (List.isChain_singleton z) ?_
              intro x hx y hy
              have hne_p : p ≠ [] := List.ne_nil_of_length_pos (by omega)
              rw [List.getLast?_eq_getLast_of_ne_nil hne_p] at hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              have hxe : x = p[i]'hi := by
                rw [← hx, List.getLast_eq_getElem]
                congr 1; omega
              rw [hxe, ← hy]; exact huz
            have hnd' : (p ++ [z]).Nodup := by
              rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton z, fun a ha b hb e => by
                rw [List.mem_singleton.mp hb] at e; exact hz (e ▸ ha)⟩
            have := hmax (p ++ [z]) hnd' hch'
            simp at this
          · obtain ⟨a, b, c, hnd3, ha, hb, hc⟩ := deg_ge_three_of_mid_and_ext H p hnd hch z hz i (by omega) (by omega) huz
            exact hdeg3 (p[i]'hi) a b c hnd3 ha hb hc
      have hcard_le : Fintype.card W ≤ p.length := by
        have hsub : (Finset.univ : Finset W) ⊆ p.toFinset := fun v _ => List.mem_toFinset.mpr (hall v)
        exact (Finset.card_le_card hsub).trans (List.toFinset_card_le p)
      have hlen4 : p.length = 4 := by omega
      have hW4 : Fintype.card W = 4 := by omega
      have h01 : H.Adj (p[0]'(by omega)) (p[1]'(by omega)) := List.isChain_iff_getElem.mp hch 0 (by omega)
      have h12 : H.Adj (p[1]'(by omega)) (p[2]'(by omega)) := List.isChain_iff_getElem.mp hch 1 (by omega)
      have h23 : H.Adj (p[2]'(by omega)) (p[3]'(by omega)) := List.isChain_iff_getElem.mp hch 2 (by omega)
      have hnd4 : [p[0]'(by omega), p[1]'(by omega), p[2]'(by omega), p[3]'(by omega)].Nodup := by
        match p, hlen4, hnd with | [_, _, _, _], _, hn => exact hn
      exact not_wd_K3_spanP4_clean H hW4 _ _ _ _ hnd4 hdeg3 h01 h12 h23 hwd

private lemma induced_cart_wellDom_ind [Fintype W] [DecidableEq W]
    (m : ℕ) (hm : 2 ≤ m) (H : SimpleGraph W) (D : Finset W)
    (hdom : IsDominating H D) (hDind : IsIndependent H D)
    (hwd : WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) H)) :
    WellDominated (cartProd (⊤ : SimpleGraph (Fin (m - 1))) (H.induce { v : W | v ∉ D })) := by
  classical
  let last : Fin m := ⟨m - 1, by omega⟩
  let M : Finset (Fin m × W) := {last} ×ˢ D
  have hMind : IsIndependent (cartProd (⊤ : SimpleGraph (Fin m)) H) M := by
    rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hadj
    have hi : i = last := Finset.mem_singleton.mp (Finset.mem_product.mp hu).1
    have hj : j = last := Finset.mem_singleton.mp (Finset.mem_product.mp hv).1
    have huD : u ∈ D := (Finset.mem_product.mp hu).2
    have hvD : v ∈ D := (Finset.mem_product.mp hv).2
    subst hi; subst hj
    rcases hadj with ⟨_, huv⟩ | ⟨_, hll⟩
    · exact hDind u huD v hvD huv
    · exact hll rfl
  have hdel := ob_hereditary (cartProd (⊤ : SimpleGraph (Fin m)) H) M hwd hMind
  let f : (Fin (m - 1) × { v : W // v ∉ D }) → { p : Fin m × W // p ∉ M ∧ ∀ q ∈ M, ¬ (cartProd (⊤ : SimpleGraph (Fin m)) H).Adj q p } :=
    fun ⟨i, ⟨v, hvD⟩⟩ => ⟨(⟨i.val, by omega⟩, v),
      ⟨fun h => hvD (Finset.mem_product.mp h).2, by
        rintro ⟨j, u⟩ hq hadj
        have hj : j = last := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
        have huD : u ∈ D := (Finset.mem_product.mp hq).2
        subst hj
        rcases hadj with ⟨hli, _⟩ | ⟨huv, _⟩
        · have := congrArg Fin.val hli; simp [last] at this; omega
        · dsimp only at huv; exact hvD (huv ▸ huD)⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨i₁, ⟨v₁, _⟩⟩ ⟨i₂, ⟨v₂, _⟩⟩ heq
      have h1 := congrArg (fun x => x.val.1.val) heq
      have h2 := congrArg (fun x => x.val.2) heq
      exact Prod.ext (Fin.ext h1) (Subtype.ext h2)
    · rintro ⟨⟨j, v⟩, hnotM, hnoAdj⟩
      have hvD : v ∉ D := by
        intro hv
        by_cases hjl : j = last
        · exact hnotM (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hjl, hv⟩)
        · exact hnoAdj (last, v) (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hv⟩)
            (Or.inr ⟨rfl, Ne.symm hjl⟩)
      have hj_lt : j.val < m - 1 := by
        by_contra hge
        have hjl : j = last := Fin.ext (by simp [last]; omega)
        subst hjl
        obtain ⟨u, huD, hvu⟩ := hdom v
        rcases hvu with rfl | huv
        · exact hvD huD
        · exact hnoAdj (last, u) (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, huD⟩)
            (Or.inl ⟨rfl, huv⟩)
      exact ⟨(⟨j.val, hj_lt⟩, ⟨v, hvD⟩), Subtype.ext rfl⟩
  let e : cartProd (⊤ : SimpleGraph (Fin (m - 1))) (H.induce { v : W | v ∉ D }) ≃g
      deleteClosedNbhd (cartProd (⊤ : SimpleGraph (Fin m)) H) M :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := by
        rintro ⟨i₁, ⟨v₁, _⟩⟩ ⟨i₂, ⟨v₂, _⟩⟩
        change (cartProd (⊤ : SimpleGraph (Fin m)) H).Adj (⟨i₁.val, by omega⟩, v₁) (⟨i₂.val, by omega⟩, v₂) ↔
          (cartProd (⊤ : SimpleGraph (Fin (m - 1))) (H.induce { v : W | v ∉ D })).Adj (i₁, ⟨v₁, _⟩) (i₂, ⟨v₂, _⟩)
        simp only [cartProd, SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Fin.ext_iff, Subtype.mk.injEq] }
  exact wellDom_of_iso e.symm hdel

private lemma wellDom_comp_of_wellDom_cart [Fintype W] [DecidableEq W]
    (m : ℕ) (F : SimpleGraph W) (C : F.ConnectedComponent)
    (hwd : WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) F)) :
    WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) (F.induce C.supp)) := by
  classical
  let G := cartProd (⊤ : SimpleGraph (Fin m)) F
  let Gc := cartProd (⊤ : SimpleGraph (Fin m)) (F.induce C.supp)
  have hcomp_sep : ∀ (i j : Fin m) (u v : W), u ∈ C.supp → v ∉ C.supp → ¬ G.Adj (i, u) (j, v) := by
    rintro i j u v hu hv (⟨_, huv⟩ | ⟨huv, _⟩)
    · exact hv (by
        change F.connectedComponentMk v = C
        have h1 : F.connectedComponentMk u = C := hu
        rw [← h1]; exact (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable))
    · dsimp only at huv; exact hv (huv ▸ hu)
  intro D hmin D' hdom'
  let liftD : Finset (Fin m × C.supp) → Finset (Fin m × W) := fun S => S.image (fun p => (p.1, p.2.val))
  obtain ⟨R0, hR0_min⟩ := exists_minDomSet (cartProd (⊤ : SimpleGraph (Fin m)) (F.induce { v : W | v ∉ C.supp }))
  let R0' : Finset (Fin m × W) := R0.image (fun p => (p.1, p.2.val))
  have hdisjR : ∀ S : Finset (Fin m × C.supp), Disjoint (liftD S) R0' := by
    intro S; rw [Finset.disjoint_left]; intro ⟨i, w⟩ h1 h2
    obtain ⟨⟨_, ⟨u, hu⟩⟩, _, e1⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨_, ⟨v, hv⟩⟩, _, e2⟩ := Finset.mem_image.mp h2
    have he1 : u = w := (Prod.mk.inj e1).2
    have he2 : v = w := (Prod.mk.inj e2).2
    exact hv (he2.symm ▸ he1.symm ▸ hu)
  have hdom_u : ∀ S : Finset (Fin m × C.supp), IsDominating Gc S → IsDominating G (liftD S ∪ R0') := by
    intro S hS ⟨i, w⟩
    by_cases hw : w ∈ C.supp
    · obtain ⟨⟨j, ⟨u, hu⟩⟩, hju, hd⟩ := hS (i, ⟨w, hw⟩)
      refine ⟨(j, u), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, ⟨u, hu⟩), hju, rfl⟩), ?_⟩
      rcases hd with heq | ha
      · exact Or.inl (Prod.ext (Prod.mk.inj heq).1 (congrArg Subtype.val (Prod.mk.inj heq).2))
      · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨congrArg Subtype.val h1, h2⟩)
    · obtain ⟨⟨j, ⟨u, hu⟩⟩, hju, hd⟩ := hR0_min.1 (i, ⟨w, hw⟩)
      refine ⟨(j, u), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, ⟨u, hu⟩), hju, rfl⟩), ?_⟩
      rcases hd with heq | ha
      · exact Or.inl (Prod.ext (Prod.mk.inj heq).1 (congrArg Subtype.val (Prod.mk.inj heq).2))
      · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨congrArg Subtype.val h1, h2⟩)
  have hmin_u : IsMinimalDominating G (liftD D ∪ R0') := by
    obtain ⟨hdomD, hpD⟩ := (isMinimalDom_iff_pn Gc D).mp hmin
    obtain ⟨_, hpR⟩ := (isMinimalDom_iff_pn _ R0).mp (isMinDomSet_minimal hR0_min)
    refine (isMinimalDom_iff_pn G (liftD D ∪ R0')).mpr ⟨hdom_u D hdomD, ?_⟩
    rintro ⟨i, w⟩ hw
    rcases Finset.mem_union.mp hw with hL | hR
    · obtain ⟨⟨i', ⟨w', hw'⟩⟩, hiwD, e⟩ := Finset.mem_image.mp hL
      obtain ⟨ei, ew⟩ := Prod.mk.inj e; dsimp only at ei ew; subst ei; subst ew
      rcases hpD (i', ⟨w', hw'⟩) hiwD with hiso | ⟨⟨p, ⟨q, hq⟩⟩, hnotD, hap, hup⟩
      · left; rintro ⟨j, u⟩ hju hne hadj
        rcases Finset.mem_union.mp hju with h1 | h2
        · obtain ⟨⟨j', ⟨u', hu'⟩⟩, hjuD, e'⟩ := Finset.mem_image.mp h1
          obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
          have hadj' : Gc.Adj (i', ⟨w', hw'⟩) (j', ⟨u', hu'⟩) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨Subtype.ext h1, h2⟩
          exact hiso (j', ⟨u', hu'⟩) hjuD (fun h => hne (Prod.ext (Prod.mk.inj h).1 (congrArg Subtype.val (Prod.mk.inj h).2))) hadj'
        · obtain ⟨⟨j', ⟨u', hu'⟩⟩, _, e'⟩ := Finset.mem_image.mp h2
          obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
          exact hcomp_sep i' j' w' u' hw' hu' hadj
      · have hap' : G.Adj (i', w') (p, q) := by
          rcases hap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
        right; refine ⟨(p, q), ?_, hap', ?_⟩
        · intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, hjuD, e'⟩ := Finset.mem_image.mp h1
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            exact hnotD hjuD
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, _, e'⟩ := Finset.mem_image.mp h2
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            exact hu' hq
        · rintro ⟨j, u⟩ hju hne hadj
          rcases Finset.mem_union.mp hju with h1 | h2
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, hjuD, e'⟩ := Finset.mem_image.mp h1
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            have hadj' : Gc.Adj (j', ⟨u', hu'⟩) (p, ⟨q, hq⟩) := by
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨Subtype.ext h1, h2⟩
            exact hup (j', ⟨u', hu'⟩) hjuD (fun h => hne (Prod.ext (Prod.mk.inj h).1 (congrArg Subtype.val (Prod.mk.inj h).2))) hadj'
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, _, e'⟩ := Finset.mem_image.mp h2
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            exact hcomp_sep p j' q u' hq hu' hadj.symm
    · obtain ⟨⟨i', ⟨w', hw'⟩⟩, hiwR, e⟩ := Finset.mem_image.mp hR
      obtain ⟨ei, ew⟩ := Prod.mk.inj e; dsimp only at ei ew; subst ei; subst ew
      rcases hpR (i', ⟨w', hw'⟩) hiwR with hiso | ⟨⟨p, ⟨q, hq⟩⟩, hnotR, hap, hup⟩
      · left; rintro ⟨j, u⟩ hju hne hadj
        rcases Finset.mem_union.mp hju with h1 | h2
        · obtain ⟨⟨j', ⟨u', hu'⟩⟩, _, e'⟩ := Finset.mem_image.mp h1
          obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
          exact hcomp_sep j' i' u' w' hu' hw' hadj.symm
        · obtain ⟨⟨j', ⟨u', hu'⟩⟩, hjuR, e'⟩ := Finset.mem_image.mp h2
          obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
          have hadj' : (cartProd (⊤ : SimpleGraph (Fin m)) (F.induce { v : W | v ∉ C.supp })).Adj (i', ⟨w', hw'⟩) (j', ⟨u', hu'⟩) := by
            rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨Subtype.ext h1, h2⟩
          exact hiso (j', ⟨u', hu'⟩) hjuR (fun h => hne (Prod.ext (Prod.mk.inj h).1 (congrArg Subtype.val (Prod.mk.inj h).2))) hadj'
      · have hap' : G.Adj (i', w') (p, q) := by
          rcases hap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
        right; refine ⟨(p, q), ?_, hap', ?_⟩
        · intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, _, e'⟩ := Finset.mem_image.mp h1
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            exact hq hu'
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, hjuR, e'⟩ := Finset.mem_image.mp h2
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            exact hnotR hjuR
        · rintro ⟨j, u⟩ hju hne hadj
          rcases Finset.mem_union.mp hju with h1 | h2
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, _, e'⟩ := Finset.mem_image.mp h1
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            exact hcomp_sep j' p u' q hu' hq hadj
          · obtain ⟨⟨j', ⟨u', hu'⟩⟩, hjuR, e'⟩ := Finset.mem_image.mp h2
            obtain ⟨ej, eu⟩ := Prod.mk.inj e'; dsimp only at ej eu; subst ej; subst eu
            have hadj' : (cartProd (⊤ : SimpleGraph (Fin m)) (F.induce { v : W | v ∉ C.supp })).Adj (j', ⟨u', hu'⟩) (p, ⟨q, hq⟩) := by
              rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨Subtype.ext h1, h2⟩
            exact hup (j', ⟨u', hu'⟩) hjuR (fun h => hne (Prod.ext (Prod.mk.inj h).1 (congrArg Subtype.val (Prod.mk.inj h).2))) hadj'
  have hle := hwd (liftD D ∪ R0') hmin_u (liftD D' ∪ R0') (hdom_u D' hdom')
  rw [Finset.card_union_of_disjoint (hdisjR D), Finset.card_union_of_disjoint (hdisjR D')] at hle
  have hinj : Function.Injective (fun p : Fin m × C.supp => (p.1, p.2.val)) :=
    fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ e => Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)
  rw [Finset.card_image_of_injective D hinj, Finset.card_image_of_injective D' hinj] at hle
  omega

private lemma arith_mk (m r k : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (hrk : r ≤ k) :
    (r - 1) + (r - 1) * (m - 1) + (m - 1) + m * (k - r) = m * k - 1 := by
  have hmk : 1 ≤ m * k := Nat.mul_pos hm (lt_of_lt_of_le (Nat.zero_lt_of_lt (Nat.lt_of_succ_le hr)) hrk)
  zify [hm, hr, hrk, hmk]
  ring

private lemma step_m_ge5 (m : ℕ) (hm5 : 5 ≤ m) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (D : Finset W) (Nof : W → Finset W)
    (hNof_mem : ∀ h w, w ∈ Nof h ↔ H.Adj h w)
    (hdeg_D : ∀ h ∈ D, (Nof h).card = m - 1)
    (hN_disj : ∀ h₁ ∈ D, ∀ h₂ ∈ D, h₁ ≠ h₂ → Disjoint (Nof h₁) (Nof h₂))
    (hN_cov : ∀ u : W, u ∉ D → ∃ h ∈ D, u ∈ Nof h)
    (hP1_bound : ∀ S : Finset (Fin m × W),
      IsDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) S → m * D.card ≤ S.card)
    (Cvals : Finset W) (hC_clique : ∀ a ∈ Cvals, ∀ b ∈ Cvals, a ≠ b → H.Adj a b)
    (hC_sz : Cvals.card = m - 1) (hC_notD : ∀ c ∈ Cvals, c ∉ D)
    (I : Finset W) (hI_sub_D : I ⊆ D) (hI_ge2 : 2 ≤ I.card)
    (hI_def : ∀ h, h ∈ I ↔ h ∈ D ∧ ∃ c ∈ Cvals, c ∈ Nof h) : False := by
  classical
  set k := D.card with hk_def
  set r := I.card with hr_def
  obtain ⟨h_r, hh_rI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hh_rD : h_r ∈ D := hI_sub_D hh_rI
  let I' : Finset W := I.erase h_r
  let W_r : Finset W := Cvals ∩ Nof h_r
  have hWr_pos : 1 ≤ W_r.card := by
    obtain ⟨c, hcC, hcN⟩ := ((hI_def h_r).mp hh_rI).2
    exact Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hcC, hcN⟩⟩
  have hWr_le : W_r.card ≤ m - 2 := by
    obtain ⟨h_o, hh_oI, hh_one⟩ := Finset.exists_mem_ne hI_ge2 h_r
    obtain ⟨c', hc'C, hc'N⟩ := ((hI_def h_o).mp hh_oI).2
    have hc'_not : c' ∉ W_r := fun h =>
      Finset.disjoint_left.mp (hN_disj h_o (hI_sub_D hh_oI) h_r hh_rD hh_one) hc'N (Finset.mem_inter.mp h).2
    have hsub : W_r ⊆ Cvals.erase c' := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => hc'_not (e ▸ hx), (Finset.mem_inter.mp hx).1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hc'C, hC_sz] at this
    omega
  let b := W_r.card
  let eWr : Fin b ≃ W_r := (Fintype.equivFinOfCardEq (Fintype.card_coe W_r)).symm
  let fRow : Fin (m - 1) → W := fun j => (eWr ⟨min j.val (b - 1), by omega⟩).val
  have hfRow_mem : ∀ j : Fin (m - 1), fRow j ∈ W_r := fun j => (eWr _).property
  have hfRow_surj : ∀ w ∈ W_r, ∃ j : Fin (m - 1), fRow j = w := by
    intro w hw
    let t := eWr.symm ⟨w, hw⟩
    refine ⟨⟨t.val, by omega⟩, ?_⟩
    dsimp only [fRow]
    have hmin : min t.val (b - 1) = t.val := min_eq_left (by omega)
    simp [hmin, t]
  let z0 : Fin m := ⟨0, by omega⟩
  let S_I' : Finset (Fin m × W) := {z0} ×ˢ I'
  let S_rem : Finset (Fin m × W) := {z0} ×ˢ (I.biUnion (fun h => Nof h \ Cvals))
  let S_rows' : Finset (Fin m × W) :=
    (Finset.univ : Finset (Fin (m - 1))).image (fun j => (⟨j.val + 1, by omega⟩, fRow j))
  let S_out : Finset (Fin m × W) := Finset.univ ×ˢ (D \ I)
  let S : Finset (Fin m × W) := S_I' ∪ S_rem ∪ S_rows' ∪ S_out
  have hSdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) S := by
    rintro ⟨i, t⟩
    by_cases htI : t ∈ I
    · by_cases htr : t = h_r
      · rw [htr]
        by_cases hi0 : i = z0
        · subst hi0
          have hne_rem : (Nof h_r \ Cvals).Nonempty := by
            have hcard_lt : (Cvals ∩ Nof h_r).card < (Nof h_r).card := by
              rw [hdeg_D h_r hh_rD]; exact lt_of_le_of_lt hWr_le (by omega)
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have : Cvals ∩ Nof h_r = Nof h_r := Finset.inter_eq_right.mpr hemp
            rw [this] at hcard_lt; exact lt_irrefl _ hcard_lt
          obtain ⟨u, hu⟩ := hne_rem
          exact ⟨(z0, u), Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_biUnion.mpr ⟨h_r, hh_rI, hu⟩⟩))),
            Or.inr (Or.inl ⟨rfl, ((hNof_mem h_r u).mp (Finset.mem_sdiff.mp hu).1).symm⟩)⟩
        · have hi_pos : 1 ≤ i.val := by
            by_contra h0; exact hi0 (Fin.ext (by simp [z0]; omega))
          let j : Fin (m - 1) := ⟨i.val - 1, by omega⟩
          have hj_eq : (⟨j.val + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [j]; omega)
          refine ⟨(i, fRow j), Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext hj_eq rfl⟩)), ?_⟩
          exact Or.inr (Or.inl ⟨rfl, ((hNof_mem h_r (fRow j)).mp (Finset.mem_inter.mp (hfRow_mem j)).2).symm⟩)
      · refine ⟨(z0, t), Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_erase.mpr ⟨htr, htI⟩⟩))), ?_⟩
        by_cases hi0 : i = z0; exact Or.inl (Prod.ext hi0 rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hi0⟩)
    · by_cases htD : t ∈ D
      · exact ⟨(i, t), Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨htD, htI⟩⟩), Or.inl rfl⟩
      · obtain ⟨h, hhD, hth⟩ := hN_cov t htD
        by_cases hhI : h ∈ I
        · by_cases htC : t ∈ Cvals
          · by_cases hi0 : i = z0
            · subst hi0
              by_cases hhr : h = h_r
              · subst hhr
                obtain ⟨j, hj⟩ := hfRow_surj t (Finset.mem_inter.mpr ⟨htC, hth⟩)
                exact ⟨(⟨j.val + 1, by omega⟩, t), Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext rfl hj⟩)),
                  Or.inr (Or.inr ⟨rfl, by simp [z0]⟩)⟩
              · exact ⟨(z0, h), Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_erase.mpr ⟨hhr, hhI⟩⟩))),
                  Or.inr (Or.inl ⟨rfl, (hNof_mem h t).mp hth⟩)⟩
            · have hi_pos : 1 ≤ i.val := by
                by_contra h0; exact hi0 (Fin.ext (by simp [z0]; omega))
              let j : Fin (m - 1) := ⟨i.val - 1, by omega⟩
              have hj_eq : (⟨j.val + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp [j]; omega)
              refine ⟨(i, fRow j), Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext hj_eq rfl⟩)), ?_⟩
              by_cases heq_f : t = fRow j
              · exact Or.inl (Prod.ext rfl heq_f)
              · exact Or.inr (Or.inl ⟨rfl, hC_clique (fRow j) (Finset.mem_inter.mp (hfRow_mem j)).1 t htC (Ne.symm heq_f)⟩)
          · refine ⟨(z0, t), Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
                Finset.mem_biUnion.mpr ⟨h, hhI, Finset.mem_sdiff.mpr ⟨hth, htC⟩⟩⟩))), ?_⟩
            by_cases hi0 : i = z0; exact Or.inl (Prod.ext hi0 rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hi0⟩)
        · exact ⟨(i, h), Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hhD, hhI⟩⟩),
            Or.inr (Or.inl ⟨rfl, (hNof_mem h t).mp hth⟩)⟩
  have hrem_card : (I.biUnion (fun h => Nof h \ Cvals)).card = (r - 1) * (m - 1) := by
    have hcovC : Cvals ⊆ I.biUnion Nof := fun c hc => by
      obtain ⟨h, hhD, hch⟩ := hN_cov c (hC_notD c hc)
      exact Finset.mem_biUnion.mpr ⟨h, (hI_def h).mpr ⟨hhD, c, hc, hch⟩, hch⟩
    have hpart : I.biUnion (fun h => Nof h \ Cvals) = (I.biUnion Nof) \ Cvals := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
      constructor
      · rintro ⟨h, hh, hxN, hxC⟩; exact ⟨⟨h, hh, hxN⟩, hxC⟩
      · rintro ⟨⟨h, hh, hxN⟩, hxC⟩; exact ⟨h, hh, hxN, hxC⟩
    have hsd : ((I.biUnion Nof) \ Cvals).card + Cvals.card = (I.biUnion Nof).card :=
      Finset.card_sdiff_add_card_eq_card hcovC
    have hsumN : ∑ h ∈ I, (Nof h).card = r * (m - 1) := by
      calc ∑ h ∈ I, (Nof h).card = ∑ _h ∈ I, (m - 1) := Finset.sum_congr rfl fun h hh => hdeg_D h (hI_sub_D hh)
        _ = r * (m - 1) := by simp [hr_def]
    have hbu_eq : (I.biUnion Nof).card = r * (m - 1) := by
      rw [Finset.card_biUnion (fun h₁ hh₁ h₂ hh₂ hne => hN_disj h₁ (hI_sub_D hh₁) h₂ (hI_sub_D hh₂) hne), hsumN]
    rw [hpart]
    rw [hbu_eq, hC_sz] at hsd
    zify [show 1 ≤ r by omega, show 1 ≤ m by omega] at hsd ⊢; linarith
  have h1 : S_I'.card = r - 1 := by
    simp only [S_I', I', Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem hh_rI, ← hr_def]
  have h2 : S_rem.card = (r - 1) * (m - 1) := by
    simp only [S_rem, Finset.card_product, Finset.card_singleton, one_mul, hrem_card]
  have h3 : S_rows'.card ≤ m - 1 := by
    calc S_rows'.card ≤ (Finset.univ : Finset (Fin (m - 1))).card := Finset.card_image_le
      _ = m - 1 := by rw [Finset.card_univ, Fintype.card_fin]
  have h4 : S_out.card = m * (k - r) := by
    have hsd : (D \ I).card + I.card = D.card := Finset.card_sdiff_add_card_eq_card hI_sub_D
    simp only [S_out, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have : (D \ I).card = k - r := by omega
    rw [this]
  have hle1 : S.card ≤ (S_I' ∪ S_rem ∪ S_rows').card + S_out.card := Finset.card_union_le _ _
  have hle2 : (S_I' ∪ S_rem ∪ S_rows').card ≤ (S_I' ∪ S_rem).card + S_rows'.card := Finset.card_union_le _ _
  have hle3 : (S_I' ∪ S_rem).card ≤ S_I'.card + S_rem.card := Finset.card_union_le _ _
  have hsum_eq' : (r - 1) + (r - 1) * (m - 1) + (m - 1) + m * (k - r) = m * k - 1 :=
    arith_mk m r k (by omega) (by omega) (Finset.card_le_card hI_sub_D)
  have hScard : S.card ≤ m * k - 1 := by omega
  have hle := hP1_bound S hSdom
  have hmk_pos : 1 ≤ m * k := Nat.mul_pos (by omega) (by omega)
  omega

private lemma prop_gammalarger1 :
    ∀ (m : ℕ), 4 ≤ m → ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      m < Fintype.card W → H.Connected →
      ¬ WellDominated (cartProd (⊤ : SimpleGraph (Fin m)) H) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ _ H hW hHc hwd
    classical
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hKm_conn : (⊤ : SimpleGraph (Fin m)).Connected :=
      ⟨fun a b => if h : a = b then h ▸ SimpleGraph.Reachable.refl a else SimpleGraph.Adj.reachable h⟩
    obtain ⟨D₁, hD₁⟩ := exists_minDomSet (⊤ : SimpleGraph (Fin m))
    obtain ⟨D, hD⟩ := exists_minDomSet H
    have hD₁card : D₁.card = 1 := by
      have h1 : D₁.card ≤ 1 := hD₁.2 {⟨0, by omega⟩} fun i =>
        ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, if h : i = ⟨0, by omega⟩ then Or.inl h else Or.inr (Ne.symm h)⟩
      have hpos : 0 < D₁.card := let ⟨u, hu, _⟩ := hD₁.1 ⟨0, by omega⟩; Finset.card_pos.mpr ⟨u, hu⟩
      omega
    obtain ⟨hP1, _, heq⟩ := prop_foundational (⊤ : SimpleGraph (Fin m)) H (by simp; omega) (by omega) hKm_conn hHc hwd D₁ D hD₁ hD
    rw [hD₁card, one_mul, Fintype.card_fin] at heq
    set k := D.card with hk_def
    have hW_eq : Fintype.card W = m * k := by linarith
    have hk_ge2 : 2 ≤ k := by nlinarith
    -- Step 1: Δ(H) ≤ m - 1
    let Nof : W → Finset W := fun x => Finset.univ.filter (fun u => H.Adj x u)
    have hΔ : ∀ x : W, (Nof x).card ≤ m - 1 := by
      intro x
      by_contra hgt
      have hge_m : m ≤ (Nof x).card := by omega
      let Nx : Finset W := insert x (Nof x)
      have hNx_card : m + 1 ≤ Nx.card := by
        rw [Finset.card_insert_of_notMem (by simp [Nof])]
        omega
      let S : Finset (Fin m × W) := (Finset.univ ×ˢ {x}) ∪ (({⟨0, by omega⟩} : Finset (Fin m)) ×ˢ (Finset.univ \ Nx))
      have hSdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin m)) H) S := by
        rintro ⟨i, w⟩
        by_cases hw : w ∈ Nx
        · rcases Finset.mem_insert.mp hw with rfl | hwa
          · exact ⟨(i, w), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩), Or.inl rfl⟩
          · exact ⟨(i, x), Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩),
              Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hwa).2⟩)⟩
        · refine ⟨(⟨0, by omega⟩, w), Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_singleton_self _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩), ?_⟩
          by_cases hi : i = ⟨0, by omega⟩; exact Or.inl (Prod.ext hi rfl); exact Or.inr (Or.inr ⟨rfl, Ne.symm hi⟩)
      have hScard : S.card ≤ m * k - 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        have hsd : (Finset.univ \ Nx).card + Nx.card = Fintype.card W := by
          simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Nx)
        simp only [Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one, one_mul, Fintype.card_fin]
        omega
      have hle := hP1.2 S hSdom
      simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul, hW_eq] at hle
      omega
    -- Step 2: N[h] for h ∈ D partition V(H), each deg(h) = m - 1, and D is independent!
    have hcov_D : (Finset.univ : Finset W) = D.biUnion (fun h => insert h (Nof h)) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_insert, Nof, Finset.mem_filter, true_iff]
      obtain ⟨h, hh, hwh⟩ := hD.1 w
      exact ⟨h, hh, hwh.elim Or.inl (fun ha => Or.inr ⟨trivial, ha⟩)⟩
    have hsum_le : (D.biUnion (fun h => insert h (Nof h))).card ≤ k * m := by
      calc (D.biUnion (fun h => insert h (Nof h))).card
          ≤ ∑ h ∈ D, (insert h (Nof h)).card := Finset.card_biUnion_le
        _ ≤ ∑ _h ∈ D, m := Finset.sum_le_sum fun h _ => by
            rw [Finset.card_insert_of_notMem (by simp [Nof])]; have := hΔ h; omega
        _ = k * m := by simp [hk_def]
    have hsum_eq : ∑ h ∈ D, (insert h (Nof h)).card = k * m := by
      have hge : k * m ≤ ∑ h ∈ D, (insert h (Nof h)).card := by
        calc k * m = (Finset.univ : Finset W).card := by simp [hW_eq, mul_comm]
          _ = (D.biUnion (fun h => insert h (Nof h))).card := by rw [← hcov_D]
          _ ≤ ∑ h ∈ D, (insert h (Nof h)).card := Finset.card_biUnion_le
      have hterm : ∀ h : W, (insert h (Nof h)).card ≤ m := fun h => by
        rw [Finset.card_insert_of_notMem (by simp [Nof])]; have := hΔ h; omega
      have hle : ∑ h ∈ D, (insert h (Nof h)).card ≤ k * m :=
        (Finset.sum_le_sum fun h _ => hterm h).trans (by simp [hk_def])
      omega
    have hpw_disj : Set.PairwiseDisjoint (D : Set W) (fun h => insert h (Nof h)) := by
      intro h₁ hh₁ h₂ hh₂ hne
      change Disjoint (insert h₁ (Nof h₁)) (insert h₂ (Nof h₂))
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hsub_u : D.biUnion (fun h => insert h (Nof h)) =
          insert h₁ (Nof h₁) ∪ (D.erase h₁).biUnion (fun h => insert h (Nof h)) := by
        ext t; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨h, hh, ht⟩
          by_cases he : h = h₁
          · exact Or.inl (he ▸ ht)
          · exact Or.inr ⟨h, ⟨he, hh⟩, ht⟩
        · rintro (ht | ⟨h, ⟨_, hh⟩, ht⟩)
          · exact ⟨h₁, hh₁, ht⟩
          · exact ⟨h, hh, ht⟩
      have hx_in_rest : x ∈ (D.erase h₁).biUnion (fun h => insert h (Nof h)) :=
        Finset.mem_biUnion.mpr ⟨h₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hh₂⟩, hx2⟩
      have hinter_pos : 1 ≤ (insert h₁ (Nof h₁) ∩ (D.erase h₁).biUnion (fun h => insert h (Nof h))).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx_in_rest⟩⟩
      have hcu := Finset.card_union_add_card_inter (insert h₁ (Nof h₁)) ((D.erase h₁).biUnion (fun h => insert h (Nof h)))
      have hrest_le : ((D.erase h₁).biUnion (fun h => insert h (Nof h))).card ≤
          ∑ h ∈ D.erase h₁, (insert h (Nof h)).card := Finset.card_biUnion_le
      have hsum_split : (insert h₁ (Nof h₁)).card + ∑ h ∈ D.erase h₁, (insert h (Nof h)).card =
          ∑ h ∈ D, (insert h (Nof h)).card := Finset.add_sum_erase D (fun h => (insert h (Nof h)).card) hh₁
      rw [← hsub_u, ← hcov_D, Finset.card_univ, hW_eq] at hcu
      have hcomm : m * k = k * m := mul_comm m k
      omega
    have hdeg_D : ∀ h ∈ D, (Nof h).card = m - 1 := by
      intro h hh
      by_contra hne
      have hlt_h : (insert h (Nof h)).card < m := by
        rw [Finset.card_insert_of_notMem (by simp [Nof])]; have := hΔ h; omega
      have hlt_sum : ∑ x ∈ D, (insert x (Nof x)).card < ∑ _x ∈ D, m :=
        Finset.sum_lt_sum (fun x _ => by
          rw [Finset.card_insert_of_notMem (by simp [Nof])]; have := hΔ x; omega) ⟨h, hh, hlt_h⟩
      simp only [Finset.sum_const, smul_eq_mul, ← hk_def] at hlt_sum
      omega
    have hDind : IsIndependent H D := fun h₁ hh₁ h₂ hh₂ hadj => by
      have hne : h₁ ≠ h₂ := fun e => H.loopless.irrefl _ (e ▸ hadj)
      have hmem1 : h₂ ∈ insert h₁ (Nof h₁) := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      have hmem2 : h₂ ∈ insert h₂ (Nof h₂) := Finset.mem_insert_self _ _
      exact Finset.disjoint_left.mp (hpw_disj hh₁ hh₂ hne) hmem1 hmem2
    have hN_sub : ∀ h ∈ D, ∀ u ∈ Nof h, u ∉ D := fun h hh u hu huD => by
      have hne : h ≠ u := fun e => H.loopless.irrefl _ (e ▸ (Finset.mem_filter.mp hu).2)
      exact Finset.disjoint_left.mp (hpw_disj hh huD hne) (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self _ _)
    have hN_disj : ∀ h₁ ∈ D, ∀ h₂ ∈ D, h₁ ≠ h₂ → Disjoint (Nof h₁) (Nof h₂) := fun h₁ hh₁ h₂ hh₂ hne =>
      (hpw_disj hh₁ hh₂ hne).mono (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    have hN_cov : ∀ u : W, u ∉ D → ∃ h ∈ D, u ∈ Nof h := fun u huD => by
      have := hcov_D.symm ▸ Finset.mem_univ u
      obtain ⟨h, hh, hmem⟩ := Finset.mem_biUnion.mp this
      rcases Finset.mem_insert.mp hmem with rfl | huN
      · exact absurd hh huD
      · exact ⟨h, hh, huN⟩
    -- Step 3: F = H[V \ D] paired with K_{m-1} is well-dominated
    let F := H.induce { v : W | v ∉ D }
    have hF_wd : WellDominated (cartProd (⊤ : SimpleGraph (Fin (m - 1))) F) :=
      induced_cart_wellDom_ind m (by omega) H D hD.1 hDind hwd
    -- Helper: F has a nontrivial connected component C (otherwise N[h] are disconnected!)
    have hex_nontriv : ∃ C : F.ConnectedComponent, 2 ≤ Fintype.card C.supp := by
      by_contra hall; push Not at hall
      obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      obtain ⟨h₁, hh₁, hh₁₀⟩ := Finset.exists_mem_ne (by omega : 2 ≤ D.card) h₀
      obtain ⟨p⟩ := hHc.preconnected h₀ h₁
      have hwalk_in : ∀ {a b : W} (q : H.Walk a b), a ∈ insert h₀ (Nof h₀) → b ∈ insert h₀ (Nof h₀) := by
        intro a b q
        induction q with
        | nil => intro ha; exact ha
        | @cons a c b hac q ih =>
          intro ha
          apply ih
          rcases Finset.mem_insert.mp ha with rfl | haN
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩)
          · have haD : a ∉ D := hN_sub h₀ hh₀ a haN
            by_cases hcD : c ∈ D
            · by_cases hc0 : c = h₀
              · exact hc0 ▸ Finset.mem_insert_self _ _
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm⟩)
                  (Finset.disjoint_left.mp (hN_disj h₀ hh₀ c hcD (Ne.symm hc0)) haN)
            · have hsame : F.connectedComponentMk ⟨a, haD⟩ = F.connectedComponentMk ⟨c, hcD⟩ :=
                SimpleGraph.ConnectedComponent.eq.mpr (show F.Adj ⟨a, haD⟩ ⟨c, hcD⟩ from hac).reachable
              let C := F.connectedComponentMk ⟨a, haD⟩
              have hle1 : Fintype.card C.supp ≤ 1 := by have := hall C; omega
              have heq_sub : (⟨⟨a, haD⟩, rfl⟩ : C.supp) = ⟨⟨c, hcD⟩, hsame.symm⟩ := by
                have hsub : Subsingleton C.supp := Fintype.card_le_one_iff_subsingleton.mp hle1
                exact Subsingleton.elim _ _
              have heq_w : a = c := congrArg (fun z => z.val.val) heq_sub
              exact absurd (heq_w ▸ hac) (H.loopless.irrefl c)
      have hh₁_in : h₁ ∈ insert h₀ (Nof h₀) := hwalk_in p (Finset.mem_insert_self _ _)
      exact Finset.disjoint_left.mp (hpw_disj hh₁ hh₀ hh₁₀) (Finset.mem_insert_self _ _) hh₁_in
    obtain ⟨C, hC_ge2⟩ := hex_nontriv
    have hC_wd : WellDominated (cartProd (⊤ : SimpleGraph (Fin (m - 1))) (F.induce C.supp)) :=
      wellDom_comp_of_wellDom_cart (m - 1) F C hF_wd
    have hC_conn : (F.induce C.supp).Connected := by
      have : Nonempty C.supp := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C.supp)
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      have hreach : F.Reachable a b := SimpleGraph.ConnectedComponent.eq.mp (ha.trans hb.symm)
      obtain ⟨q⟩ := hreach
      have lift_q : ∀ {x y : { v : W // v ∉ D }} (r : F.Walk x y) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
          (F.induce C.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y r
        induction r with
        | nil => intro hx _; exact SimpleGraph.Reachable.refl _
        | @cons x z y hxz r ih =>
          intro hx hy
          have hz : z ∈ C.supp := by
            have : F.connectedComponentMk z = F.connectedComponentMk x :=
              SimpleGraph.ConnectedComponent.eq.mpr hxz.symm.reachable
            exact this.trans hx
          exact (show (F.induce C.supp).Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz).reachable.trans (ih hz hy)
      exact lift_q q ha hb
    -- Step 4: Every nontrivial component C of F has size ≤ m - 1 (by IH!)
    have hC_le : Fintype.card C.supp ≤ m - 1 := by
      by_cases hm4 : m = 4
      · subst hm4
        by_contra hgt
        exact prop_connectedm3 (F.induce C.supp) (by omega) hC_conn hC_wd
      · by_contra hgt
        exact ih (m - 1) (by omega) (by omega) C.supp (F.induce C.supp) (by omega) hC_conn hC_wd
    have hC_char := prop_completefactor (m - 1) (by omega) (F.induce C.supp) hC_ge2 hC_le hC_conn hC_wd
    -- Step 5: C hits at least 2 distinct sets Nof h (else C ∪ {h} is a component of size ≤ m < mk!)
    let Cvals : Finset W := (Finset.univ : Finset C.supp).image (fun x => x.val.val)
    have hCvals_card : Cvals.card = Fintype.card C.supp := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b e; exact Subtype.ext (Subtype.ext e)
    let I : Finset W := D.filter (fun h => ∃ c ∈ Cvals, c ∈ Nof h)
    have hI_ge2 : 2 ≤ I.card := by
      by_contra hlt2
      have hneI : I.Nonempty := by
        obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C.supp)
        obtain ⟨h, hh, hch⟩ := hN_cov c.val.val c.val.property
        exact ⟨h, Finset.mem_filter.mpr ⟨hh, c.val.val, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hch⟩⟩
      obtain ⟨h₀, hIeq⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hneI; omega : I.card = 1)
      have hh₀ : h₀ ∈ D := (Finset.mem_filter.mp (hIeq ▸ Finset.mem_singleton_self h₀)).1
      have hCsub : Cvals ⊆ Nof h₀ := by
        intro c hc
        have hcD : c ∉ D := by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc; exact x.val.property
        obtain ⟨h, hh, hch⟩ := hN_cov c hcD
        have hmemI : h ∈ I := Finset.mem_filter.mpr ⟨hh, c, hc, hch⟩
        rw [hIeq, Finset.mem_singleton] at hmemI
        exact hmemI ▸ hch
      have hCeq_N : Cvals = Nof h₀ := by
        have hC_sz : Cvals.card = m - 1 := by
          rcases hC_char with ⟨_, ⟨e⟩⟩ | ⟨heq3, hOr⟩
          · rw [hCvals_card, Fintype.card_congr e.toEquiv, Fintype.card_fin]
          · rcases hOr with h1 | h2
            · obtain ⟨e⟩ := h1; rw [hCvals_card, Fintype.card_congr e.toEquiv, Fintype.card_fin, heq3]
            · obtain ⟨e⟩ := h2; rw [hCvals_card, Fintype.card_congr e.toEquiv, Fintype.card_fin, heq3]
        exact Finset.eq_of_subset_of_card_le hCsub (by rw [hdeg_D h₀ hh₀, hC_sz])
      -- Cvals = Nof h₀, so insert h₀ Cvals is closed under H.Adj, contradicting connectedness!
      obtain ⟨h₁, hh₁, hh₁₀⟩ := Finset.exists_mem_ne (by omega : 2 ≤ D.card) h₀
      obtain ⟨q⟩ := hHc.preconnected h₀ h₁
      have hclosed : ∀ {a b : W} (r : H.Walk a b), a ∈ insert h₀ Cvals → b ∈ insert h₀ Cvals := by
        intro a b r
        induction r with
        | nil => intro ha; exact ha
        | @cons a c b hac r ih =>
          intro ha; apply ih
          rcases Finset.mem_insert.mp ha with rfl | haC
          · exact Finset.mem_insert_of_mem (hCeq_N.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp haC
            by_cases hcD : c ∈ D
            · have hc0 : c = h₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (hN_disj h₀ hh₀ c hcD (Ne.symm hne))
                  (hCsub haC) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm⟩)
              exact hc0 ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨⟨c, hcD⟩, ?_⟩, Finset.mem_univ _, rfl⟩)
              have h1 : F.connectedComponentMk x.val = C := x.property
              rw [← h1]
              exact SimpleGraph.ConnectedComponent.eq.mpr (show F.Adj ⟨c, hcD⟩ x.val from hac.symm).reachable
      have hh₁in := hclosed q (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hh₁in with rfl | hc
      · exact hh₁₀ rfl
      · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc; exact x.val.property (hx ▸ hh₁)
    -- Step 6: Split m = 4 vs m ≥ 5!
    by_cases hm4 : m = 4
    · -- Base case m = 4! Every nontrivial component has size 3 (since K_3 □ K_2 isn't well-dominated).
      subst hm4
      have hC_card3 : Fintype.card C.supp = 3 := by
        rcases hC_char with ⟨hne, _⟩ | ⟨_, hOr⟩
        · exact absurd rfl hne
        · rcases hOr with h1 | h2
          · obtain ⟨e⟩ := h1; have := Fintype.card_congr e.toEquiv; simpa using this
          · obtain ⟨e⟩ := h2; have := Fintype.card_congr e.toEquiv; simpa using this
      -- Extract a P_3 path (u - v - w) in C
      obtain ⟨u, v, w, huv_ne, hvw_ne, huw_ne, huC, hvC, hwC, euv, evw⟩ :
          ∃ u v w : W, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ u ∈ Cvals ∧ v ∈ Cvals ∧ w ∈ Cvals ∧ H.Adj u v ∧ H.Adj v w := by
        rcases hC_char with ⟨hne, _⟩ | ⟨_, hOr⟩
        · exact absurd rfl hne
        · rcases hOr with h1 | h2
          · obtain ⟨e⟩ := h1
            let a := e.symm 0; let b := e.symm 1; let c := e.symm 2
            refine ⟨a.val.val, b.val.val, c.val.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro h; have := e.symm.injective (Subtype.ext (Subtype.ext h)); simp at this
            · intro h; have := e.symm.injective (Subtype.ext (Subtype.ext h)); simp at this
            · intro h; have := e.symm.injective (Subtype.ext (Subtype.ext h)); simp at this
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
            · exact e.symm.map_rel_iff.mpr (by decide)
            · exact e.symm.map_rel_iff.mpr (by decide)
          · obtain ⟨e⟩ := h2
            let a := e.symm 0; let b := e.symm 1; let c := e.symm 2
            refine ⟨a.val.val, b.val.val, c.val.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro h; have := e.symm.injective (Subtype.ext (Subtype.ext h)); simp at this
            · intro h; have := e.symm.injective (Subtype.ext (Subtype.ext h)); simp at this
            · intro h; have := e.symm.injective (Subtype.ext (Subtype.ext h)); simp at this
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
            · exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
            · exact e.symm.map_rel_iff.mpr (by unfold pathGraph; simp)
            · exact e.symm.map_rel_iff.mpr (by unfold pathGraph; simp)
      -- Helper to cover K_4 □ H with card ≤ 4k - 1 from any subset B covering I × (⋃_{h∈I} N[h])
      have hv_notD : v ∉ D := by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvC; exact x.val.property
      have hu_notD : u ∉ D := by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huC; exact x.val.property
      have hw_notD : w ∉ D := by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwC; exact x.val.property
      have hCeq_uvw : Cvals = {u, v, w} := (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          have : x ∈ Cvals := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact this)
        (by rw [hCvals_card, hC_card3]; simp [huv_ne, hvw_ne, huw_ne])).symm
      obtain ⟨hu_h, hhu_D, hhu_N⟩ := hN_cov u hu_notD
      obtain ⟨hv_h, hhv_D, hhv_N⟩ := hN_cov v hv_notD
      obtain ⟨hw_h, hhw_D, hhw_N⟩ := hN_cov w hw_notD
      have hdom_finish : ∀ (J : Finset W) (B : Finset (Fin 4 × W)),
          J ⊆ D → B.card + 4 * (k - J.card) ≤ 4 * k - 1 →
          (∀ (i : Fin 4) (t : W), t ∈ J.biUnion (fun h => insert h (Nof h)) →
            ∃ p ∈ B, (i, t) = p ∨ (cartProd (⊤ : SimpleGraph (Fin 4)) H).Adj p (i, t)) →
          False := by
        intro J B hJD hBcard hBdom
        let S : Finset (Fin 4 × W) := B ∪ (Finset.univ ×ˢ (D \ J))
        have hSdom : IsDominating (cartProd (⊤ : SimpleGraph (Fin 4)) H) S := by
          rintro ⟨i, t⟩
          by_cases ht : t ∈ J.biUnion (fun h => insert h (Nof h))
          · obtain ⟨p, hp, hd⟩ := hBdom i t ht
            exact ⟨p, Finset.mem_union_left _ hp, hd⟩
          · obtain ⟨h, hh, hth⟩ : ∃ h ∈ D, t ∈ insert h (Nof h) := by
              have := hcov_D.symm ▸ Finset.mem_univ t
              exact Finset.mem_biUnion.mp this
            have hhJ : h ∉ J := fun hj => ht (Finset.mem_biUnion.mpr ⟨h, hj, hth⟩)
            refine ⟨(i, h), Finset.mem_union_right _ (Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hh, hhJ⟩⟩), ?_⟩
            rcases Finset.mem_insert.mp hth with rfl | htn
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp htn).2⟩)
        have hScard : S.card ≤ 4 * k - 1 := by
          refine (Finset.card_union_le _ _).trans ?_
          have hsd : (D \ J).card + J.card = D.card := Finset.card_sdiff_add_card_eq_card hJD
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, hk_def]
          omega
        have hle := hP1.2 S hSdom
        simp only [Finset.card_product, Finset.card_univ, hD₁card, one_mul, hW_eq] at hle
        omega
      -- Helper to pick distinct elements in Nof h of size 3
      have hpick1 : ∀ h ∈ D, ∀ a ∈ Nof h, ∃ x y : W, x ≠ y ∧ x ≠ a ∧ y ≠ a ∧ Nof h = {a, x, y} := by
        intro h hh a ha
        have hcard2 : ((Nof h).erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hdeg_D h hh]
        obtain ⟨x, y, hxy, heq2⟩ := Finset.card_eq_two.mp hcard2
        have hx : x ∈ (Nof h).erase a := by rw [heq2]; simp
        have hy : y ∈ (Nof h).erase a := by rw [heq2]; simp
        refine ⟨x, y, hxy, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1, ?_⟩
        ext t
        by_cases hta : t = a
        · subst hta; simp [ha]
        · have ht := Finset.ext_iff.mp heq2 t
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hta, ne_eq, not_false_eq_true, true_and, false_or] at ht ⊢
          exact ht
      have hpick2 : ∀ h ∈ D, ∀ a b : W, a ≠ b → a ∈ Nof h → b ∈ Nof h →
          ∃ x : W, x ≠ a ∧ x ≠ b ∧ Nof h = {a, b, x} := by
        intro h hh a b hab ha hb
        have hb' : b ∈ (Nof h).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have hcard1 : (((Nof h).erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hdeg_D h hh]
        obtain ⟨x, heq1⟩ := Finset.card_eq_one.mp hcard1
        have hx : x ∈ ((Nof h).erase a).erase b := by rw [heq1]; simp
        refine ⟨x, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1, (Finset.mem_erase.mp hx).1, ?_⟩
        ext t
        by_cases hta : t = a
        · subst hta; simp [ha]
        · by_cases htb : t = b
          · subst htb; simp [hb]
          · have ht := Finset.ext_iff.mp heq1 t
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hta, htb, ne_eq, not_false_eq_true, true_and, false_or] at ht ⊢
            exact ht
      -- Split on whether {hu_h, hv_h, hw_h} has size 2 or 3! (Size 1 impossible by hI_ge2!)
      have hI_eq_3 : I = {hu_h, hv_h, hw_h} := by
        ext h; simp only [I, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hh, c, hc, hch⟩
          rw [hCeq_uvw] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · left; by_contra hne; exact Finset.disjoint_left.mp (hN_disj h hh hu_h hhu_D hne) hch hhu_N
          · right; left; by_contra hne; exact Finset.disjoint_left.mp (hN_disj h hh hv_h hhv_D hne) hch hhv_N
          · right; right; by_contra hne; exact Finset.disjoint_left.mp (hN_disj h hh hw_h hhw_D hne) hch hhw_N
        · rintro (rfl | rfl | rfl)
          · exact ⟨hhu_D, u, by rw [hCeq_uvw]; simp, hhu_N⟩
          · exact ⟨hhv_D, v, by rw [hCeq_uvw]; simp, hhv_N⟩
          · exact ⟨hhw_D, w, by rw [hCeq_uvw]; simp, hhw_N⟩
      have hnot_all_eq : ¬ (hu_h = hv_h ∧ hw_h = hv_h) := by
        rintro ⟨e1, e2⟩
        rw [hI_eq_3, e1, e2] at hI_ge2
        simp at hI_ge2
      have hrow_vert : ∀ (B : Finset (Fin 4 × W)) (i j : Fin 4) (t : W), (j, t) ∈ B →
          ∃ p ∈ B, (i, t) = p ∨ (cartProd (⊤ : SimpleGraph (Fin 4)) H).Adj p (i, t) :=
        fun B i j t hjt => ⟨(j, t), hjt, if h : i = j then Or.inl (Prod.ext h rfl) else Or.inr (Or.inr ⟨rfl, Ne.symm h⟩)⟩
      by_cases huv_h : hu_h = hw_h
      · -- Case A: u, w ∈ Nof hw_h, v ∈ Nof hv_h, hv_h ≠ hw_h
        have hne_vh : hv_h ≠ hw_h := fun e => hnot_all_eq ⟨huv_h.trans e.symm, e.symm⟩
        have hu_in_w : u ∈ Nof hw_h := huv_h ▸ hhu_N
        obtain ⟨x11, x12, _, _, _, hNv⟩ := hpick1 hv_h hhv_D v hhv_N
        obtain ⟨x23, _, _, hNw⟩ := hpick2 hw_h hhw_D u w huw_ne hu_in_w hhw_N
        let J : Finset W := {hv_h, hw_h}
        let B : Finset (Fin 4 × W) :=
          {(0, hv_h), (0, x11), (0, x12), (0, x23), (1, u), (2, u), (3, w)}
        have hBcard : B.card ≤ 7 := by
          have heqB : B = ([(0, hv_h), (0, x11), (0, x12), (0, x23), (1, u), (2, u), (3, w)] : List (Fin 4 × W)).toFinset := by
            ext p; simp [B]
          rw [heqB]
          exact List.toFinset_card_le _
        have hJcard : J.card = 2 := by simp [J, hne_vh]
        have hJsub : J ⊆ D := by intro x hx; simp [J] at hx; rcases hx with rfl | rfl <;> assumption
        have hJle : 2 ≤ k := by rw [← hJcard]; exact Finset.card_le_card hJsub
        refine hdom_finish J B hJsub (by omega) fun i t ht => ?_
        simp only [J, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ⟨h, hh | hh, ht_eq | htN⟩
        · rw [ht_eq, hh]; exact hrow_vert B i 0 hv_h (by simp [B])
        · rw [hh, hNv] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
          rcases htN with h1 | h2 | h3
          · rw [h1]; fin_cases i
            · exact ⟨(0, hv_h), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hhv_N).2⟩)⟩
            · exact ⟨(1, u), by simp [B], Or.inr (Or.inl ⟨rfl, euv⟩)⟩
            · exact ⟨(2, u), by simp [B], Or.inr (Or.inl ⟨rfl, euv⟩)⟩
            · exact ⟨(3, w), by simp [B], Or.inr (Or.inl ⟨rfl, evw.symm⟩)⟩
          · rw [h2]; exact hrow_vert B i 0 x11 (by simp [B])
          · rw [h3]; exact hrow_vert B i 0 x12 (by simp [B])
        · rw [ht_eq, hh]; fin_cases i
          · exact ⟨(0, x23), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp (hNw.symm ▸ by simp : x23 ∈ Nof hw_h)).2.symm⟩)⟩
          · exact ⟨(1, u), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hu_in_w).2.symm⟩)⟩
          · exact ⟨(2, u), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hu_in_w).2.symm⟩)⟩
          · exact ⟨(3, w), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hhw_N).2.symm⟩)⟩
        · rw [hh, hNw] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
          rcases htN with h1 | h2 | h3
          · rw [h1]; exact hrow_vert B i 1 u (by simp [B])
          · rw [h2]; exact hrow_vert B i 3 w (by simp [B])
          · rw [h3]; exact hrow_vert B i 0 x23 (by simp [B])
      · by_cases h_one : hu_h = hv_h ∨ hw_h = hv_h
        · -- Case B: one neighbor in Nof hv_h, one in Nof h_other! Symmetric via wlog!
          have hcaseB : ∀ (a b c : W) (ha_h hb_h : W),
              a ≠ b → b ≠ c → a ≠ c → H.Adj a b → H.Adj b c →
              ha_h ∈ D → hb_h ∈ D → ha_h ≠ hb_h →
              a ∈ Nof ha_h → b ∈ Nof ha_h → c ∈ Nof hb_h → False := by
            intro a b c ha_h hb_h hab hbc hac eab ebc haD hbD hne_ab haN hbN hcN
            obtain ⟨x11, _, _, hNa⟩ := hpick2 ha_h haD a b hab haN hbN
            obtain ⟨x22, x23, _, _, _, hNb⟩ := hpick1 hb_h hbD c hcN
            let J : Finset W := {ha_h, hb_h}
            let B : Finset (Fin 4 × W) :=
              {(0, ha_h), (0, x11), (0, x22), (1, a), (1, x23), (2, c), (3, c)}
            have hBcard : B.card ≤ 7 := by
              have heqB : B = ([(0, ha_h), (0, x11), (0, x22), (1, a), (1, x23), (2, c), (3, c)] : List (Fin 4 × W)).toFinset := by
                ext p; simp [B]
              rw [heqB]
              exact List.toFinset_card_le _
            have hJcard : J.card = 2 := by simp [J, hne_ab]
            have hJsub : J ⊆ D := by intro x hx; simp [J] at hx; rcases hx with rfl | rfl <;> assumption
            have hJle : 2 ≤ k := by rw [← hJcard]; exact Finset.card_le_card hJsub
            refine hdom_finish J B hJsub (by omega) fun i t ht => ?_
            simp only [J, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with ⟨h, hh | hh, ht_eq | htN⟩
            · rw [ht_eq, hh]; exact hrow_vert B i 0 ha_h (by simp [B])
            · rw [hh, hNa] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
              rcases htN with h1 | h2 | h3
              · rw [h1]; exact hrow_vert B i 1 a (by simp [B])
              · rw [h2]; fin_cases i
                · exact ⟨(0, ha_h), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hbN).2⟩)⟩
                · exact ⟨(1, a), by simp [B], Or.inr (Or.inl ⟨rfl, eab⟩)⟩
                · exact ⟨(2, c), by simp [B], Or.inr (Or.inl ⟨rfl, ebc.symm⟩)⟩
                · exact ⟨(3, c), by simp [B], Or.inr (Or.inl ⟨rfl, ebc.symm⟩)⟩
              · rw [h3]; exact hrow_vert B i 0 x11 (by simp [B])
            · rw [ht_eq, hh]; fin_cases i
              · exact ⟨(0, x22), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp (hNb.symm ▸ by simp : x22 ∈ Nof hb_h)).2.symm⟩)⟩
              · exact ⟨(1, x23), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp (hNb.symm ▸ by simp : x23 ∈ Nof hb_h)).2.symm⟩)⟩
              · exact ⟨(2, c), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hcN).2.symm⟩)⟩
              · exact ⟨(3, c), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hcN).2.symm⟩)⟩
            · rw [hh, hNb] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
              rcases htN with h1 | h2 | h3
              · rw [h1]; exact hrow_vert B i 2 c (by simp [B])
              · rw [h2]; exact hrow_vert B i 0 x22 (by simp [B])
              · rw [h3]; exact hrow_vert B i 1 x23 (by simp [B])
          rcases h_one with e | e
          · exact hcaseB u v w hv_h hw_h huv_ne hvw_ne huw_ne euv evw hhv_D hhw_D
              (fun e' => huv_h (e.trans e')) (e ▸ hhu_N) hhv_N hhw_N
          · exact hcaseB w v u hv_h hu_h hvw_ne.symm huv_ne.symm huw_ne.symm evw.symm euv.symm hhv_D hhu_D
              (fun e' => huv_h (e'.symm.trans e.symm)) (e ▸ hhw_N) hhv_N hhu_N
        · -- Case C: hu_h, hv_h, hw_h pairwise distinct!
          push Not at h_one
          obtain ⟨x12, x13, _, _, _, hNu⟩ := hpick1 hu_h hhu_D u hhu_N
          obtain ⟨x22, x23, _, _, _, hNv⟩ := hpick1 hv_h hhv_D v hhv_N
          obtain ⟨x32, x33, _, _, _, hNw⟩ := hpick1 hw_h hhw_D w hhw_N
          let J : Finset W := {hu_h, hv_h, hw_h}
          let B : Finset (Fin 4 × W) :=
            {(0, hu_h), (0, hv_h), (0, x12), (0, x13), (0, x22), (0, x23), (0, x32),
              (1, u), (1, x33), (2, w), (3, w)}
          have hBcard : B.card ≤ 11 := by
            have heqB : B = ([(0, hu_h), (0, hv_h), (0, x12), (0, x13), (0, x22), (0, x23), (0, x32), (1, u), (1, x33), (2, w), (3, w)] : List (Fin 4 × W)).toFinset := by
              ext p; simp [B]
            rw [heqB]
            exact List.toFinset_card_le _
          have hJcard : J.card = 3 := by simp [J, h_one.1, huv_h, h_one.2.symm]
          have hJsub : J ⊆ D := by intro x hx; simp [J] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hJle : 3 ≤ k := by rw [← hJcard]; exact Finset.card_le_card hJsub
          refine hdom_finish J B hJsub (by omega) fun i t ht => ?_
          simp only [J, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ⟨h, hh | hh | hh, ht_eq | htN⟩
          · rw [ht_eq, hh]; exact hrow_vert B i 0 hu_h (by simp [B])
          · rw [hh, hNu] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
            rcases htN with h1 | h2 | h3
            · rw [h1]; exact hrow_vert B i 1 u (by simp [B])
            · rw [h2]; exact hrow_vert B i 0 x12 (by simp [B])
            · rw [h3]; exact hrow_vert B i 0 x13 (by simp [B])
          · rw [ht_eq, hh]; exact hrow_vert B i 0 hv_h (by simp [B])
          · rw [hh, hNv] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
            rcases htN with h1 | h2 | h3
            · rw [h1]; fin_cases i
              · exact ⟨(0, hv_h), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hhv_N).2⟩)⟩
              · exact ⟨(1, u), by simp [B], Or.inr (Or.inl ⟨rfl, euv⟩)⟩
              · exact ⟨(2, w), by simp [B], Or.inr (Or.inl ⟨rfl, evw.symm⟩)⟩
              · exact ⟨(3, w), by simp [B], Or.inr (Or.inl ⟨rfl, evw.symm⟩)⟩
            · rw [h2]; exact hrow_vert B i 0 x22 (by simp [B])
            · rw [h3]; exact hrow_vert B i 0 x23 (by simp [B])
          · rw [ht_eq, hh]; fin_cases i
            · exact ⟨(0, x32), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp (hNw.symm ▸ by simp : x32 ∈ Nof hw_h)).2.symm⟩)⟩
            · exact ⟨(1, x33), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp (hNw.symm ▸ by simp : x33 ∈ Nof hw_h)).2.symm⟩)⟩
            · exact ⟨(2, w), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hhw_N).2.symm⟩)⟩
            · exact ⟨(3, w), by simp [B], Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hhw_N).2.symm⟩)⟩
          · rw [hh, hNw] at htN; simp only [Finset.mem_insert, Finset.mem_singleton] at htN
            rcases htN with h1 | h2 | h3
            · rw [h1]; exact hrow_vert B i 2 w (by simp [B])
            · rw [h2]; exact hrow_vert B i 0 x32 (by simp [B])
            · rw [h3]; exact hrow_vert B i 1 x33 (by simp [B])
    · -- Inductive step m ≥ 5! Every nontrivial component C of F is K_{m-1}; apply surjective row-partition S_C''!
      have hm5 : 5 ≤ m := by omega
      have hC_clique : ∀ a ∈ Cvals, ∀ b ∈ Cvals, a ≠ b → H.Adj a b := by
        have hiso_top : Nonempty (F.induce C.supp ≃g (⊤ : SimpleGraph (Fin (m - 1)))) := by
          rcases hC_char with ⟨_, h⟩ | ⟨heq3, _⟩
          · exact h
          · omega
        obtain ⟨e⟩ := hiso_top
        intro a ha b hb hne
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
        have hxy : e x ≠ e y := fun h => hne (congrArg (fun z => z.val.val) (e.injective h))
        exact e.map_rel_iff.mp hxy
      have hC_sz : Cvals.card = m - 1 := by
        have hiso_top : Nonempty (F.induce C.supp ≃g (⊤ : SimpleGraph (Fin (m - 1)))) := by
          rcases hC_char with ⟨_, h⟩ | ⟨heq3, _⟩
          · exact h
          · omega
        obtain ⟨e⟩ := hiso_top
        rw [hCvals_card, Fintype.card_congr e.toEquiv, Fintype.card_fin]
      exact step_m_ge5 m hm5 H D Nof
        (fun h w => by simp [Nof]) hdeg_D hN_disj hN_cov
        (fun S hS => by
          have := hP1.2 S hS
          simpa [Finset.card_product, Finset.card_univ, hD₁card, one_mul, hW_eq] using this)
        Cvals hC_clique hC_sz
        (fun c hc => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc; exact x.val.property)
        I (Finset.filter_subset _ _) hI_ge2 (fun h => by simp [I])

end Helpers

end OMA.P_arxiv_2105_09797_c2

open OMA.S_arxiv_2105_09797_c2 OMA.P_arxiv_2105_09797_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_09797_c2.main := by
  refine ⟨⟨fun V W _ _ _ _ _ _ G H h => cor_strong_factors G H h,
      fun n hn W _ _ _ H h => thm_strongcomplete_suff n hn H h⟩,
    fun V _ _ G M hwd hM => ob_hereditary G M hwd hM,
    fun V W _ _ G H D₁ D₂ => prop_strongdomination G H D₁ D₂,
    fun V W _ _ _ _ G H D hD => lem_strongprojection G H D hD,
    fun n hn W _ _ _ H =>
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      ⟨fun h => (cor_strong_factors (⊤ : SimpleGraph (Fin n)) H h).2,
       fun h => thm_strongcomplete_suff n hn H h⟩,
    cycle5_strong_ce,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V W _ _ _ _ G H hV hW hGc hHc hwd
    refine ⟨fun D hD => lem_directwell_left G H hV hW hGc hHc hwd D hD, fun D hD => ?_⟩
    have hwd' : WellDominated (directProd H G) := wellDom_of_iso (directProd_swap_iso G H) hwd
    obtain ⟨hmin', hM⟩ := lem_directwell_left H G hW hV hHc hGc hwd' D hD
    refine ⟨⟨?_, ?_⟩, hM⟩
    · intro ⟨v, w⟩
      obtain ⟨⟨u, y⟩, huy, hd⟩ := hmin'.1 (w, v)
      refine ⟨(y, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp huy).1⟩, ?_⟩
      rcases hd with heq | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      · exact Or.inr ⟨h2, h1⟩
    · intro D' hD'
      have hD's : IsDominating (directProd H G) (D'.image Prod.swap) := by
        intro ⟨w, v⟩
        obtain ⟨⟨y, u⟩, hyu, hd⟩ := hD' (v, w)
        refine ⟨(u, y), Finset.mem_image.mpr ⟨(y, u), hyu, rfl⟩, ?_⟩
        rcases hd with heq | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        · exact Or.inr ⟨h2, h1⟩
      have hle := hmin'.2 (D'.image Prod.swap) hD's
      have hc : (D'.image Prod.swap).card = D'.card := Finset.card_image_of_injective D' Prod.swap_injective
      simpa [Finset.card_product, Finset.card_univ, hc, mul_comm] using hle
  · exact fun V W _ _ _ _ G H D hV hW hGc hHc hD => lem_allgammasetsindependent G H D hV hW hGc hHc hD
  · intro V W _ _ _ _ G H hV hW hGc hHc hwd
    constructor
    · intro D hD
      have hmin := (lem_directwell_left G H hV hW hGc hHc hwd D hD).1
      exact (lem_allgammasetsindependent G H D hV hW hGc hHc (isMinDomSet_minimal hD)).mp (isMinDomSet_minimal hmin)
    · intro D hD
      have hwd' : WellDominated (directProd H G) := wellDom_of_iso (directProd_swap_iso G H) hwd
      have hmin := (lem_directwell_left H G hW hV hHc hGc hwd' D hD).1
      exact (lem_allgammasetsindependent H G D hW hV hHc hGc (isMinDomSet_minimal hD)).mp (isMinDomSet_minimal hmin)
  · exact fun V W _ _ _ G H D hdom hoir => lem_minimalconstruction G H D hdom hoir
  · exact fun V _ _ G hno => prop_openirredundant G hno
  · exact fun V W _ _ _ _ G H hV hW hGc hHc hwd D₁ D₂ hD₁ hD₂ =>
      prop_foundational G H hV hW hGc hHc hwd D₁ D₂ hD₁ hD₂
  · exact fun V W _ _ _ G H D S u hD hS hu => lem_cd_construction G H D S u hD hS hu
  · exact ⟨fun V W _ _ _ _ G H hV hW hGc hHc hcd => prop_noWellDom G H hV hW hGc hHc hcd,
      fun V W _ _ _ _ G H hV hW hGc hHc hGwd hiso => cor_noisolatables G H hV hW hGc hHc hGwd hiso,
      fun V W _ _ _ _ G H hV hW hGc hHc hGwd hwd v => cor_noleaves G H hV hW hGc hHc hGwd hwd v⟩
  · intro m hm W _ _ H hW hHc
    constructor
    · intro hwd
      by_cases hWm : Fintype.card W ≤ m
      · exact prop_completefactor m hm H hW hWm hHc hwd
      · exfalso
        by_cases hm2 : m = 2
        · subst hm2; exact prop_connectedm2 H (by omega) hHc hwd
        · by_cases hm3 : m = 3
          · subst hm3; exact prop_connectedm3 H (by omega) hHc hwd
          · exact prop_gammalarger1 m (by omega) W H (by omega) hHc hwd
    · rintro (⟨_, ⟨e⟩⟩ | ⟨rfl, hOr⟩)
      · exact wellDom_of_iso { toEquiv := Equiv.prodCongr (Equiv.refl (Fin m)) e.symm.toEquiv
                               map_rel_iff' := by intro x y; simp [cartProd, e.symm.map_rel_iff] }
          (cartProd_complete_wellDom m hm)
      · rcases hOr with h1 | h2
        · obtain ⟨e⟩ := h1
          exact wellDom_of_iso { toEquiv := Equiv.prodCongr (Equiv.refl (Fin 3)) e.symm.toEquiv
                                 map_rel_iff' := by intro x y; simp [cartProd, e.symm.map_rel_iff] }
            (cartProd_complete_wellDom 3 (by omega))
        · obtain ⟨e⟩ := h2
          exact wellDom_of_iso { toEquiv := Equiv.prodCongr (Equiv.refl (Fin 3)) e.symm.toEquiv
                                 map_rel_iff' := by intro x y; simp [cartProd, e.symm.map_rel_iff] }
            cartProd_K3_P3_wellDom
