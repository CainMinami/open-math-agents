import OMAStatements.S_arxiv_2510_01110

/-!
Proof of Theorem 3 of arXiv:2510.01110, following Lemma 10 and Theorem 9 of the source.

* A matching is handled through its partner function `f` (a fixed-point-free involution of
  `Fin n`), and `R d f` says that some graph with degrees `d` contains every edge `{v, f v}`.
* `switch4`: removing the edges `u₁u₂`, `u₃u₄` and adding the non-edges `u₂u₃`, `u₄u₁` keeps
  every degree.
* `switch_real` (Lemma 10(b)): if `f` pairs `p`–`q` and `r`–`s`, `d r ≤ d q` and `d s ≤ d p`,
  then realizing `f` lets one realize the matching pairing `p`–`r` and `q`–`s` instead (the
  conjugate of `f` by the transposition of `q` and `r`). The proof follows the case analysis
  of the source: if exactly one of the new edges is present, a vertex `t` adjacent to `q` but
  not to `r` exists by the degree condition, and one alternating 4-cycle is switched.
* `induct_diff`: induction over the vertices where `f` differs from a target matching `t`;
  the first such vertex `K` is fixed by conjugating `f` with the transposition of `f K`, `t K`.
* `toMinus`: this turns any realizable matching into `M⁻`.
* `fromPlus`: run backwards with target `M⁺`, it turns `M⁺` into any perfect matching.
-/

section

open OMA.S_arxiv_2510_01110

variable {n m : ℕ}

lemma switch4 (G : SimpleGraph (Fin n)) (u1 u2 u3 u4 : Fin n)
    (d13 : u1 ≠ u3) (d24 : u2 ≠ u4) (d23 : u2 ≠ u3) (d41 : u4 ≠ u1)
    (h12 : G.Adj u1 u2) (h34 : G.Adj u3 u4) (n23 : ¬ G.Adj u2 u3) (n41 : ¬ G.Adj u4 u1) :
    ∃ H : SimpleGraph (Fin n), (∀ v, (H.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      H.Adj u2 u3 ∧ H.Adj u4 u1 ∧
      ∀ a b, G.Adj a b → s(a, b) ≠ s(u1, u2) → s(a, b) ≠ s(u3, u4) → H.Adj a b := by
  let H := G.deleteEdges {s(u1, u2), s(u3, u4)} ⊔ SimpleGraph.fromEdgeSet {s(u2, u3), s(u4, u1)}
  refine ⟨H, fun v => ?_, Or.inr ⟨Or.inl rfl, d23⟩, Or.inr ⟨Or.inr rfl, d41⟩,
    fun a b h h1 h2 => Or.inl ⟨h, fun h' => h'.1.elim h1 h2⟩⟩
  have key : ∀ x y, G.Adj v x → ¬ G.Adj v y → (∀ w, H.Adj v w ↔ w = y ∨ G.Adj v w ∧ w ≠ x) →
      (H.neighborSet v).ncard = (G.neighborSet v).ncard := fun x y hx hy h => by
    rw [show H.neighborSet v = insert y (G.neighborSet v \ {x}) from Set.ext h,
      Set.ncard_exchange (s := G.neighborSet v) hy hx]
  have := h12.ne
  have := h34.ne
  obtain e | e | e | e | e : v = u1 ∨ v = u2 ∨ v = u3 ∨ v = u4 ∨
      v ≠ u1 ∧ v ≠ u2 ∧ v ≠ u3 ∧ v ≠ u4 := by tauto
  on_goal 1 => refine key u2 u4 (e ▸ h12) (e ▸ fun h => n41 h.symm) fun w => ?_
  on_goal 2 => refine key u1 u3 (e ▸ h12.symm) (e ▸ n23) fun w => ?_
  on_goal 3 => refine key u4 u2 (e ▸ h34) (e ▸ fun h => n23 h.symm) fun w => ?_
  on_goal 4 => refine key u3 u1 (e ▸ h34.symm) (e ▸ n41) fun w => ?_
  on_goal 5 => refine congrArg Set.ncard (Set.ext fun w => ?_)
  all_goals
    simp [H, SimpleGraph.deleteEdges_adj]
    grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]

/-- Realization of the matching with partner function `f`. -/
def R (d : Fin n → ℕ) (f : Fin n → Fin n) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard = d v) ∧ ∀ v, G.Adj v (f v)

lemma exists_t (G : SimpleGraph (Fin n)) (q r s : Fin n) (hqs : q ≠ s) (hrs : G.Adj r s)
    (nqs : ¬ G.Adj q s) (hdeg : (G.neighborSet r).ncard ≤ (G.neighborSet q).ncard) :
    ∃ t, G.Adj q t ∧ t ≠ r ∧ ¬ G.Adj r t := by
  by_contra! h
  rw [← Set.ncard_image_of_injective _ (Equiv.swap q r).injective] at hdeg
  refine nqs ((Set.eq_of_subset_of_ncard_le (s := G.neighborSet q) (t := Equiv.swap q r '' _) (fun t (ht : G.Adj q t) =>
    ⟨Equiv.swap q r t, ?_, Equiv.swap_apply_self q r t⟩) hdeg).ge
    ⟨s, hrs, Equiv.swap_apply_of_ne_of_ne hqs.symm hrs.ne'⟩)
  obtain rfl | htr := eq_or_ne t r
  · rw [Equiv.swap_apply_right]; exact ht.symm
  · rw [Equiv.swap_apply_of_ne_of_ne ht.ne' htr]; exact h t ht htr

/-- The case of Lemma 10(b) where `pr` is an edge and `qs` is not. -/
lemma caseC (G : SimpleGraph (Fin n)) (g : Fin n → Fin n) (hg : ∀ v, g (g v) = v)
    (hall : ∀ v, G.Adj v (g v)) (p q r s : Fin n) (dpr : p ≠ r) (dps : p ≠ s) (dqr : q ≠ r)
    (dqs : q ≠ s) (hp : g p = q) (hr : g r = s)
    (hdeg : (G.neighborSet r).ncard ≤ (G.neighborSet q).ncard)
    (hpr : G.Adj p r) (nqs : ¬ G.Adj q s) :
    ∃ G' : SimpleGraph (Fin n), (∀ v, (G'.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      G'.Adj p r ∧ G'.Adj q s ∧
      ∀ v, v ≠ p → v ≠ q → v ≠ r → v ≠ s → G'.Adj v (g v) := by
  have hrs : G.Adj r s := hr ▸ hall r
  obtain ⟨t, hqt, htr, nrt⟩ := exists_t G q r s dqs hrs nqs hdeg
  obtain ⟨H, hdeg', -, hsq, hkeep⟩ := switch4 G q t r s dqr (fun h => nqs (h ▸ hqt)) htr dqs.symm
    hqt hrs (fun h => nrt h.symm) (fun h => nqs h.symm)
  refine ⟨H, hdeg', hkeep p r hpr (by simp [htr.symm, dqr.symm]) (by simp [dpr, dps]), hsq.symm,
    fun v hvp hvq hvr hvs => ?_⟩
  have : g v ≠ q := fun h => hvp (by rw [← hg v, h, ← hp, hg])
  exact hkeep v (g v) (hall v) (by simp [*]) (by simp [*])

/-- Lemma 10(b) of the source, for partner functions. -/
lemma switch_real (d : Fin n → ℕ) (g : Fin n → Fin n) (hg : ∀ v, g (g v) = v)
    (p q r s : Fin n) (dpr : p ≠ r) (dps : p ≠ s) (dqr : q ≠ r) (dqs : q ≠ s)
    (hp : g p = q) (hr : g r = s) (hd1 : d r ≤ d q) (hd2 : d s ≤ d p) (hR : R d g) :
    R d (fun v => Equiv.swap q r (g (Equiv.swap q r v))) := by
  obtain ⟨G, hG, hall⟩ := hR
  have hq : g q = p := hp ▸ hg p
  have hs : g s = r := hr ▸ hg r
  have dpq : p ≠ q := hp ▸ (hall p).ne
  have drs : r ≠ s := hr ▸ (hall r).ne
  obtain ⟨G', hdeg', hpr', hqs', hrest⟩ : ∃ G' : SimpleGraph (Fin n),
      (∀ v, (G'.neighborSet v).ncard = (G.neighborSet v).ncard) ∧
      G'.Adj p r ∧ G'.Adj q s ∧
      ∀ v, v ≠ p → v ≠ q → v ≠ r → v ≠ s → G'.Adj v (g v) := by
    by_cases hpr : G.Adj p r
    · by_cases hqs : G.Adj q s
      · exact ⟨G, fun _ => rfl, hpr, hqs, fun v _ _ _ _ => hall v⟩
      · exact caseC G g hg hall p q r s dpr dps dqr dqs hp hr (by rwa [hG, hG]) hpr hqs
    · by_cases hqs : G.Adj q s
      · obtain ⟨G', h1, h2, h3, h4⟩ := caseC G g hg hall q p s r dqs dqr dps dpr hq hs
          (by rwa [hG, hG]) hqs hpr
        exact ⟨G', h1, h3, h2, fun v a b c e => h4 v b a e c⟩
      · obtain ⟨H, hdeg', hqs', hrp', hkeep⟩ := switch4 G p q s r dps dqr dqs dpr.symm
          (hp ▸ hall p) (hr ▸ hall r).symm hqs (fun h => hpr h.symm)
        exact ⟨H, hdeg', hrp'.symm, hqs', fun v _ _ _ _ =>
          hkeep v (g v) (hall v) (by simp [*]) (by simp [*])⟩
  refine ⟨G', fun v => (hdeg' v).trans (hG v), fun v => ?_⟩
  by_cases h : v = p ∨ v = q ∨ v = r ∨ v = s
  · rcases h with rfl | rfl | rfl | rfl <;>
      simp [Equiv.swap_apply_of_ne_of_ne, dqs.symm, drs.symm, hpr'.symm, hqs'.symm, *]
  simp only [not_or] at h
  obtain ⟨hvp, hvq, hvr, hvs⟩ := h
  have h1 : g v ≠ q := fun h => hvp (by rw [← hg v, h, hq])
  have h2 : g v ≠ r := fun h => hvs (by rw [← hg v, h, hr])
  simp [Equiv.swap_apply_of_ne_of_ne, *]

/-- Induction on the vertices where `f` differs from `t`, fixing the first one. -/
lemma induct_diff (t : Fin n → Fin n) (ht : ∀ v, t (t v) = v) (ht' : ∀ v, t v ≠ v)
    (P : (Fin n → Fin n) → Prop) (h0 : P t)
    (step : ∀ f : Fin n → Fin n, (∀ v, f (f v) = v) → (∀ v, f v ≠ v) → ∀ K, f K ≠ t K →
      K ≤ f K → K ≤ t (f K) → K < f (t K) →
      P (fun v => Equiv.swap (f K) (t K) (f (Equiv.swap (f K) (t K) v))) → P f)
    (f : Fin n → Fin n) (hf : ∀ v, f (f v) = v) (hf' : ∀ v, f v ≠ v) : P f := by
  induction hD : Finset.univ.filter (fun i => f i ≠ t i) using Finset.strongInduction
    generalizing f with
  | H D ih =>
    subst hD
    by_cases h : ∀ i, f i = t i
    · exact funext h ▸ h0
    obtain ⟨K, hK, hmin⟩ := wellFounded_lt.has_min {i | f i ≠ t i} (not_forall.1 h)
    replace hK : f K ≠ t K := hK
    have le : ∀ i, f i ≠ t i → K ≤ i := fun i h => le_of_not_gt (hmin i h)
    have ct : ∀ i, f i ≠ t i → f (t i) ≠ t (t i) := fun i h e =>
      h ((congrArg f (e.trans (ht i))).symm.trans (hf _))
    have cf : ∀ i, f i ≠ t i → f (f i) ≠ t (f i) := fun i h e =>
      h ((congrArg t ((hf i).symm.trans e)).trans (ht _)).symm
    have h1 := cf K hK
    have h2 := ct K hK
    refine step f hf hf' K hK (le _ h1) (le _ (ct _ h1))
      ((le _ (cf _ h2)).lt_of_ne fun e => hK ((congrArg f e).trans (hf _)))
      (ih _ ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨K, by simpa, ?_⟩) _
        (fun v => by simp [hf])
        (fun v e => hf' (Equiv.swap (f K) (t K) v)
          (by simpa using congrArg (Equiv.swap (f K) (t K)) e)) rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro e
      have ne : ∀ a b, f a = t a → f b ≠ t b → a ≠ b := fun a b h1 h2 h => h2 (h ▸ h1)
      have e' : f (t i) = t (t i) := by rw [← e, hf, e, ht]
      exact hi (by rw [Equiv.swap_apply_of_ne_of_ne (ne _ _ e h1) (ne _ _ e h2), e,
        Equiv.swap_apply_of_ne_of_ne (ne _ _ e' h1) (ne _ _ e' h2)])
    · simp [Equiv.swap_apply_of_ne_of_ne (hf' K).symm (ht' K).symm]

/-- Every realizable perfect matching yields a realization of `M⁻` (Theorem 9, `M⁻ ⪯ M`). -/
lemma toMinus (d : Fin (2 * m) → ℕ) (hd : Antitone d) (f : Fin (2 * m) → Fin (2 * m))
    (hf : ∀ v, f (f v) = v) (hf' : ∀ v, f v ≠ v) : R d f → R d Fin.rev := by
  have ht : ∀ v : Fin (2 * m), Fin.rev v ≠ v := fun v h => by
    have := congrArg Fin.val h
    have := v.isLt
    rw [Fin.val_rev] at *
    omega
  exact induct_diff Fin.rev Fin.rev_rev ht (fun g => R d g → R d Fin.rev) id
    (fun f hf _ K hK _ h2 h4 ih hR => ih (switch_real d f hf K (f K) (Fin.rev K) (f (Fin.rev K))
      (ht K).symm h4.ne hK ((Function.Involutive.injective hf).ne (ht K).symm) rfl rfl
      (hd (Fin.le_rev_iff.1 h2)) (hd h4.le) hR)) f hf hf'

/-- The partner function of `M⁺`. -/
def fplus (v : Fin (2 * m)) : Fin (2 * m) :=
  ⟨v.val + 1 - 2 * (v.val % 2), by have := v.isLt; omega⟩

lemma partner (M : SimpleGraph (Fin n)) (hM : IsPerfectMatching M) :
    ∃ f : Fin n → Fin n, ∀ v w, M.Adj v w ↔ w = f v := by
  choose f h1 h2 using hM
  exact ⟨f, fun v w => ⟨h2 v w, fun h => h ▸ h1 v⟩⟩

lemma props (M : SimpleGraph (Fin n)) (f : Fin n → Fin n) (hf : ∀ v w, M.Adj v w ↔ w = f v) :
    (∀ v, f (f v) = v) ∧ ∀ v, f v ≠ v :=
  ⟨fun v => ((hf _ _).1 ((hf v _).2 rfl).symm).symm, fun v => ((hf v _).2 rfl).ne'⟩

lemma pm_of (M : SimpleGraph (Fin n)) (f : Fin n → Fin n) (hf : ∀ v w, M.Adj v w ↔ w = f v) :
    IsPerfectMatching M :=
  fun v => ⟨f v, (hf v _).2 rfl, fun w => (hf v w).1⟩

lemma realizes_iff (d : Fin n → ℕ) (M : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ v w, M.Adj v w ↔ w = f v) : Realizes d M ↔ R d f :=
  exists_congr fun _ => and_congr_right'
    ⟨fun h v => h ((hf v _).2 rfl), fun h v w e => (hf v w).1 e ▸ h v⟩

lemma minus_adj (v w : Fin (2 * m)) : (Mminus (2 * m)).Adj v w ↔ w = Fin.rev v := by
  have := v.isLt
  simp only [Mminus, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, Fin.val_rev]
  omega

lemma plus_adj (v w : Fin (2 * m)) : (Mplus (2 * m)).Adj v w ↔ w = fplus v := by
  simp only [Mplus, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, fplus]
  omega

/-- A realization of `M⁺` yields one of every perfect matching (Theorem 9, `M ⪯ M⁺`). -/
lemma fromPlus (d : Fin (2 * m) → ℕ) (hd : Antitone d) (hR : R d fplus)
    (f : Fin (2 * m) → Fin (2 * m)) (hf : ∀ v, f (f v) = v) (hf' : ∀ v, f v ≠ v) : R d f := by
  obtain ⟨ht, ht'⟩ := props _ (fplus (m := m)) plus_adj
  refine induct_diff fplus ht ht' (R d) hR (fun f hf hf' K hK h1 _ h4 ih => ?_) f hf hf'
  have h3 : (fplus K).val ≤ (f K).val := by
    have : K.val < (f K).val := h1.lt_of_ne (hf' K).symm
    simp only [fplus]
    omega
  have := switch_real d _ (fun v => by simp [hf]) K (fplus K) (f K) (f (fplus K)) (hf' K).symm h4.ne
    hK.symm (hf' _).symm
    (by simp [Equiv.swap_apply_of_ne_of_ne (hf' K).symm (ht' K).symm])
    (by simp [Equiv.swap_apply_of_ne_of_ne ((Function.Involutive.injective hf).ne (ht' K)) (hf' _)])
    (hd h3) (hd h4.le) ih
  simpa [Equiv.swap_comm (fplus K)] using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_01110.main := by
  intro m d hd
  refine ⟨⟨fun ⟨M, hM, hR⟩ => ?_, fun h => ⟨_, pm_of _ _ minus_adj, h⟩⟩,
    fun h => h _ (pm_of _ _ plus_adj), fun h M hM => ?_⟩
  all_goals
    obtain ⟨f, hf⟩ := partner M hM
    obtain ⟨hi, hfp⟩ := props M f hf
  · exact (realizes_iff d _ _ minus_adj).2 (toMinus d hd f hi hfp ((realizes_iff d M f hf).1 hR))
  · exact (realizes_iff d M f hf).2 (fromPlus d hd ((realizes_iff d _ _ plus_adj).1 h) f hi hfp)

end
