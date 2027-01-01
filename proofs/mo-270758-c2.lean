import OMAStatements.S_mo_270758_c2

open Filter Topology Finset
namespace OMA.S_mo_270758_c2
variable {G : Type} [Group G] [DecidableEq G] (S B : Finset G)

private lemma nonneg (k : ℕ) (x f : G) : 0 ≤ tailProb S B k x f := by
  induction k generalizing x f with
  | zero => simp [tailProb]
  | succ k ih =>
    rw [tailProb]
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun s _ => ite_nonneg (ih _ _) le_rfl

private lemma decreasing (k : ℕ) (x f : G) :
    tailProb S B (k+1) x f ≤ tailProb S B k x f := by
  induction k generalizing x f with
  | zero =>
    rw [tailProb, tailProb]
    refine le_trans (div_le_div_of_nonneg_right
      (sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by positivity)) ?_
    · intro s _
      split <;> simp [tailProb]
    · simp only [sum_const, nsmul_eq_mul, mul_one]
      exact div_self_le_one _
  | succ k ih =>
    rw [tailProb]
    conv_rhs => rw [tailProb]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro s _
    split
    · exact ih _ _
    · exact le_rfl

private noncomputable def L (x f : G) : ℝ := ⨅ k, tailProb S B k x f

private lemma conv (x f : G) :
    Tendsto (fun k => tailProb S B k x f) atTop (𝓝 (L S B x f)) := by
  apply tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k => decreasing S B k x f)
  exact ⟨0, by rintro _ ⟨k, rfl⟩; exact nonneg S B k x f⟩

private lemma fixed (x f : G) :
    L S B x f =
    (∑ s ∈ S.erase f, if x*s ∈ B then L S B (x*s) s⁻¹ else 0) /
      ((S.erase f).card : ℝ) := by
  apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (conv S B x f))
  simp only [tailProb]
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro s _
  by_cases h : x*s ∈ B
  · simpa only [if_pos h] using (show Tendsto
      (fun k => tailProb S B k (x*s) s⁻¹) atTop _ from conv S B _ _)
  · simp only [if_neg h]
    exact tendsto_const_nhds

variable [Fintype G]

private lemma vanish (hd : 2 ≤ S.card) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (hb : B.card < Fintype.card G)
    (u v : G) : L S B u v = 0 := by
  have hn (x f : G) : 0 ≤ L S B x f :=
    ge_of_tendsto (conv S B x f) (Eventually.of_forall fun k => nonneg S B k x f)
  obtain ⟨⟨a,b⟩, _, hmax⟩ := exists_max_image (univ : Finset (G × G))
    (fun p => L S B p.1 p.2) univ_nonempty
  let M := L S B a b
  have upper (x f : G) : L S B x f ≤ M := hmax (x,f) (mem_univ _)
  by_contra h
  have hp : 0 < M := lt_of_lt_of_le (lt_of_le_of_ne (hn u v) (Ne.symm h)) (upper u v)
  -- 若极限的最大值为正，从最大值状态出发的每个合法转移都必须保持最大值。
  have step (x f : G) (hx : L S B x f = M) (s : G) (hs' : s ∈ S) (ne : s ≠ f) :
      x*s ∈ B ∧ L S B (x*s) s⁻¹ = M := by
    let F := fun t => if x*t ∈ B then L S B (x*t) t⁻¹ else 0
    have bound (t : G) (_ : t ∈ S.erase f) : F t ≤ M := by
      unfold F
      split
      · exact upper _ _
      · exact hp.le
    have hm := mem_erase.mpr ⟨ne, hs'⟩
    have he : F s = M := by
      by_contra he
      have hl := sum_lt_sum bound ⟨s, hm, lt_of_le_of_ne (bound s hm) he⟩
      have hd' : 0 < ((S.erase f).card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨s, hm⟩
      have eq : (∑ t ∈ S.erase f, F t) / ((S.erase f).card : ℝ) = M :=
        (fixed S B x f).symm.trans hx
      rw [(div_eq_iff hd'.ne').mp eq, sum_const, nsmul_eq_mul, mul_comm M] at hl
      exact lt_irrefl _ hl
    unfold F at he
    split at he
    · exact ⟨by assumption, he⟩
    · exact (hp.ne he).elim
  let P := fun x => ∃ f, L S B x f = M
  have spread (x : G) (hx : P x) (t : G) (ht : t ∈ S) : x*t ∈ B ∧ P (x*t) := by
    obtain ⟨f,hf⟩ := hx
    by_cases e : t = f
    · subst t
      obtain ⟨s, hse⟩ := card_pos.mp (show 0 < (S.erase f).card by
        rw [card_erase_of_mem ht]; omega)
      obtain ⟨hne, hsm⟩ := mem_erase.mp hse
      -- 重复走 s 和 f⁻¹ 直至返回，倒数第二个顶点恰为 x*f。
      let g := s * f⁻¹
      have cycle (n : ℕ) : L S B (x * g^n) f = M := by
        induction n with
        | zero => simpa using hf
        | succ n ih =>
          have h₁ := step _ _ ih s hsm hne
          have h₂ := step _ _ h₁.2 f⁻¹ (hs f ht) (inv_injective.ne hne.symm)
          simpa only [inv_inv, pow_succ, g, mul_assoc] using h₂.2
      have h₃ := step _ _ (cycle (orderOf g - 1)) s hsm hne
      have eq : x * g^(orderOf g - 1) * s = x*f := by
        apply mul_right_cancel (b := f⁻¹)
        rw [mul_assoc, mul_inv_cancel_right]
        change x * g^(orderOf g - 1) * g = x
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, mul_one]
      rw [eq] at h₃
      exact ⟨h₃.1, s⁻¹, h₃.2⟩
    · have hh := step _ _ hf t ht e
      exact ⟨hh.1, t⁻¹, hh.2⟩
  have allP (y : G) : P y := by
    have mem : a⁻¹*y ∈ Subgroup.closure (S : Set G) := by simp [hg]
    have aux : P (a * (a⁻¹*y)) := by
      refine Subgroup.closure_induction_right (p := fun z _ => P (a*z)) ?_ ?_ ?_ mem
      · rw [mul_one]; exact ⟨b,rfl⟩
      · intro z _ t ht hz
        rw [← mul_assoc]
        exact (spread _ hz t ht).2
      · intro z _ t ht hz
        rw [← mul_assoc]
        exact (spread _ hz _ (hs t ht)).2
    simpa using aux
  obtain ⟨s,hs'⟩ := card_pos.mp (show 0 < S.card by omega)
  have sub : univ ⊆ B := by
    intro y _
    simpa using (spread _ (allP (y*s⁻¹)) s hs').1
  exact hb.not_ge (by simpa using card_le_card sub)

private lemma trapped_conv (hd : 2 ≤ S.card) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (hb : B.card < Fintype.card G) :
    Tendsto (trapped S B) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h : Tendsto (fun k => ∑ s ∈ S, if s ∈ B then tailProb S B k s s⁻¹ else 0)
      atTop (𝓝 (∑ _s ∈ S, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro s _
    by_cases hmem : s ∈ B
    · simp only [if_pos hmem]
      simpa only [vanish S B hd hs hg hb] using conv S B s s⁻¹
    · simp only [if_neg hmem]
      exact tendsto_const_nhds
  simpa only [trapped, sum_const_zero, zero_div] using h.div_const (S.card : ℝ)

omit [Fintype G] in
private lemma trapped_mono (C : Finset G) (h : B ⊆ C) (k : ℕ) :
    trapped S B k ≤ trapped S C k := by
  have aux (n : ℕ) (x f : G) : tailProb S B n x f ≤ tailProb S C n x f := by
    induction n generalizing x f with
    | zero => simp [tailProb]
    | succ n ih =>
      rw [tailProb, tailProb]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro s _
      by_cases hx : x*s ∈ B
      · rw [if_pos hx, if_pos (h hx)]
        exact ih _ _
      · rw [if_neg hx]
        exact ite_nonneg (nonneg S C _ _ _) le_rfl
  cases k with
  | zero => simp [trapped]
  | succ k =>
    rw [trapped, trapped]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro s _
    by_cases hx : s ∈ B
    · rw [if_pos hx, if_pos (h hx)]
      exact aux _ _ _
    · rw [if_neg hx]
      exact ite_nonneg (nonneg S C _ _ _) le_rfl

end OMA.S_mo_270758_c2

open OMA.S_mo_270758_c2

theorem OMA.solution : type_of% @OMA.S_mo_270758_c2.main := by
  intro G _ _ _ S hd hs hg m hm
  let A := (univ : Finset (Finset G)).filter fun B => B.card ≤ m
  have ha (B : Finset G) : B ∈ A ↔ B.card ≤ m := by simp [A]
  have an : A.Nonempty := ⟨∅, (ha _).mpr (by simp)⟩
  have opt (k : ℕ) : ∃ C : Finset G, C.card = m ∧
      ∀ B : Finset G, B.card ≤ m → trapped S B k ≤ trapped S C k := by
    obtain ⟨D,hD,hmax⟩ := exists_max_image A (fun B => trapped S B k) an
    obtain ⟨C,hDC,_,hc⟩ := exists_subsuperset_card_eq (subset_univ D)
      ((ha D).mp hD) (by simpa using hm.le)
    exact ⟨C,hc,fun B hB => (hmax B ((ha B).mpr hB)).trans (trapped_mono S D C hDC k)⟩
  choose best hbest using opt
  refine ⟨best,hbest,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : ∀ᶠ k in atTop, ∀ B ∈ A, dist (trapped S B k) 0 < ε := by
    apply (A.eventually_all).mpr
    intro B hB
    exact Metric.tendsto_nhds.mp (trapped_conv S B hd hs hg
      (lt_of_le_of_lt ((ha B).mp hB) hm)) ε hε
  exact h.mono fun k hk => hk (best k) ((ha _).mpr (hbest k).1.le)
