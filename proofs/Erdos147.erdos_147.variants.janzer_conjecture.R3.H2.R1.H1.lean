import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1

-- Proof of Erdos147.erdos_147.variants.janzer_conjecture.R3.H2.R1.H1:
-- For every even r >= 4 and epsilon > 0, the t-blowup C_{2k}[t] (t = r/2) of a long even cycle
-- is r-regular, bipartite, and satisfies ex(n, C_{2k}[t]) = O(n^(2 - 2/r + epsilon)).
-- Proof via double-counting + potential pruning on the K_{t,t}-auxiliary graph + Janzer's
-- random-walk conflict-free even-cycle lemma.

namespace OMA.Erdos147H1

open Filter Topology Asymptotics Finset SimpleGraph Matrix

/- ============================================================================
   SECTION 1: Blow-up of Even Cycle C_{2k}[t]
   ============================================================================ -/

private def blowupCycle (k t : ℕ) : SimpleGraph (Fin (2 * k * t)) where
  Adj u v :=
    (u.val / t + 1) % (2 * k) = v.val / t ∨ (v.val / t + 1) % (2 * k) = u.val / t
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by
    have hmod : (u.val / t + 1) % (2 * k) = u.val / t := h.elim id id
    by_cases hk0 : k = 0
    · subst hk0; exact absurd u.isLt (by simp)
    · by_cases ht0 : t = 0
      · subst ht0; exact absurd u.isLt (by simp)
      · have hlt : u.val / t < 2 * k := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero ht0)).mpr u.isLt
        by_cases h1 : u.val / t + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt h1] at hmod; omega
        · have heq : u.val / t + 1 = 2 * k := by omega
          rw [heq, Nat.mod_self] at hmod; omega⟩

private lemma blowupCycle_regular {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : (blowupCycle k t).LocallyFinite) :
    @SimpleGraph.IsRegularOfDegree _ (blowupCycle k t) inst (2 * t) := by
  let _ : (blowupCycle k t).LocallyFinite := inst
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have htpos : 0 < t := by omega
  have h2k : 4 ≤ 2 * k := by omega
  let p := u.val / t
  have hp : p < 2 * k := (Nat.div_lt_iff_lt_mul htpos).mpr u.isLt
  let p₁ := (p + 1) % (2 * k)
  let p₂ := (p + (2 * k - 1)) % (2 * k)
  have hp₁ : p₁ < 2 * k := Nat.mod_lt _ (by omega)
  have hp₂ : p₂ < 2 * k := Nat.mod_lt _ (by omega)
  have hp₁_ne_p₂ : p₁ ≠ p₂ := by
    intro heq
    have h1 : (p₁ + 1) % (2 * k) = (p + 2) % (2 * k) := by
      dsimp only [p₁]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (p₂ + 1) % (2 * k) = p := by
      dsimp only [p₂]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [show p + (2 * k - 1) + 1 = p + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    rw [heq, h2] at h1
    rcases lt_or_ge (p + 2) (2 * k) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have : (p + 2) % (2 * k) = p + 2 - 2 * k := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1; omega
  have hadj_iff : ∀ v : Fin (2 * k * t),
      (blowupCycle k t).Adj u v ↔ v.val / t = p₁ ∨ v.val / t = p₂ := by
    intro v
    have hv : v.val / t < 2 * k := (Nat.div_lt_iff_lt_mul htpos).mpr v.isLt
    change p₁ = v.val / t ∨ (v.val / t + 1) % (2 * k) = p ↔ v.val / t = p₁ ∨ v.val / t = p₂
    constructor
    · rintro (h | h)
      · left; exact h.symm
      · right
        have hstep : (v.val / t + 1 + (2 * k - 1)) % (2 * k) = p₂ := by
          dsimp only [p₂]
          rw [← h]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [show v.val / t + 1 + (2 * k - 1) = v.val / t + 2 * k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hv] at hstep
        exact hstep
    · rintro (h | h)
      · left; exact h.symm
      · right
        rw [h]
        dsimp only [p₂]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [show p + (2 * k - 1) + 1 = p + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  let f : Fin (2 * t) → Fin (2 * k * t) := fun j =>
    if hj : j.val < t then
      ⟨p₁ * t + j.val, by
        have : p₁ * t + t ≤ 2 * k * t := by
          have := Nat.mul_le_mul_right t (show p₁ + 1 ≤ 2 * k by omega)
          simpa [Nat.add_mul] using this
        omega⟩
    else
      ⟨p₂ * t + (j.val - t), by
        have : p₂ * t + t ≤ 2 * k * t := by
          have := Nat.mul_le_mul_right t (show p₂ + 1 ≤ 2 * k by omega)
          simpa [Nat.add_mul] using this
        omega⟩
  have hf_div_lt : ∀ j : Fin (2 * t), (hj : j.val < t) →
      (f j).val / t = p₁ ∧ (f j).val % t = j.val := by
    intro j hj
    simp only [f, dif_pos hj]
    constructor
    · rw [mul_comm p₁ t, Nat.mul_add_div htpos, Nat.div_eq_of_lt hj, add_zero]
    · rw [mul_comm p₁ t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hf_div_ge : ∀ j : Fin (2 * t), (hj : ¬ j.val < t) →
      (f j).val / t = p₂ ∧ (f j).val % t = j.val - t := by
    intro j hj
    simp only [f, dif_neg hj]
    have hlt : j.val - t < t := by omega
    constructor
    · rw [mul_comm p₂ t, Nat.mul_add_div htpos, Nat.div_eq_of_lt hlt, add_zero]
    · rw [mul_comm p₂ t, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val < t <;> by_cases hj : j.val < t
    · have h1 := (hf_div_lt i hi).2
      have h2 := (hf_div_lt j hj).2
      rw [hij] at h1
      exact Fin.ext (h1.symm.trans h2)
    · have h1 := (hf_div_lt i hi).1
      have h2 := (hf_div_ge j hj).1
      rw [hij] at h1
      exact absurd (h1.symm.trans h2) hp₁_ne_p₂
    · have h1 := (hf_div_ge i hi).1
      have h2 := (hf_div_lt j hj).1
      rw [hij] at h1
      exact absurd (h2.symm.trans h1) hp₁_ne_p₂
    · have h1 := (hf_div_ge i hi).2
      have h2 := (hf_div_ge j hj).2
      rw [hij] at h1
      exact Fin.ext (by omega)
  have himg : Finset.univ.image f = (blowupCycle k t).neighborFinset u := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, hadj_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.val < t
      · left; exact (hf_div_lt j hj).1
      · right; exact (hf_div_ge j hj).1
    · rintro (hv | hv)
      · refine ⟨⟨v.val % t, lt_trans (Nat.mod_lt _ htpos) (by omega)⟩, ?_⟩
        apply Fin.ext
        simp only [f, dif_pos (Nat.mod_lt _ htpos)]
        rw [← hv, mul_comm (v.val / t) t, Nat.div_add_mod]
      · refine ⟨⟨t + v.val % t, by have := Nat.mod_lt v.val htpos; omega⟩, ?_⟩
        apply Fin.ext
        simp only [f, dif_neg (show ¬ (t + v.val % t < t) by omega), Nat.add_sub_cancel_left]
        rw [← hv, mul_comm (v.val / t) t, Nat.div_add_mod]
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma blowupCycle_bipartite {k t : ℕ} (ht : 1 ≤ t) :
    ∃ A B : Set (Fin (2 * k * t)), (blowupCycle k t).IsBipartiteWith A B := by
  let A : Set (Fin (2 * k * t)) := {u | (u.val / t) % 2 = 0}
  let B : Set (Fin (2 * k * t)) := {u | (u.val / t) % 2 = 1}
  refine ⟨A, B, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u huA huB
    change (u.val / t) % 2 = 0 at huA
    change (u.val / t) % 2 = 1 at huB
    omega
  · intro u v hadj
    have htpos : 0 < t := by omega
    have hstep : ∀ a b : ℕ, a < 2 * k → (a + 1) % (2 * k) = b → b % 2 = (a + 1) % 2 := by
      intro a b ha hmod
      rcases lt_or_ge (a + 1) (2 * k) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hmod; rw [← hmod]
      · have heq : a + 1 = 2 * k := by omega
        rw [heq, Nat.mod_self] at hmod
        rw [← hmod, heq]; omega
    have hu : u.val / t < 2 * k := (Nat.div_lt_iff_lt_mul htpos).mpr u.isLt
    have hv : v.val / t < 2 * k := (Nat.div_lt_iff_lt_mul htpos).mpr v.isLt
    have hpar : (v.val / t) % 2 ≠ (u.val / t) % 2 := by
      rcases hadj with h | h
      · have := hstep (u.val / t) (v.val / t) hu h; omega
      · have := hstep (v.val / t) (u.val / t) hv h; omega
    by_cases h0 : (u.val / t) % 2 = 0
    · left; exact ⟨h0, by change (v.val / t) % 2 = 1; omega⟩
    · right; exact ⟨by change (u.val / t) % 2 = 1; omega, by change (v.val / t) % 2 = 0; omega⟩

private lemma blowupCycle_isContained_of_cycle {n k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin n)) (A : Fin (2 * k) → Finset (Fin n))
    (hcard : ∀ i, (A i).card = t)
    (hadj : ∀ i : Fin (2 * k), ∀ a ∈ A i, ∀ b ∈ A ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩,
      G.Adj a b)
    (hdisj : ∀ i j : Fin (2 * k), i ≠ j → Disjoint (A i) (A j)) :
    blowupCycle k t ⊑ G := by
  have htpos : 0 < t := by omega
  let emb : ∀ i : Fin (2 * k), Fin t ↪o Fin n := fun i =>
    ((A i).orderIsoOfFin (hcard i)).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hemb_mem : ∀ (i : Fin (2 * k)) (a : Fin t), emb i a ∈ A i := fun i a =>
    ((A i).orderIsoOfFin (hcard i) a).2
  let f : Fin (2 * k * t) → Fin n := fun u =>
    emb ⟨u.val / t, (Nat.div_lt_iff_lt_mul htpos).mpr u.isLt⟩ ⟨u.val % t, Nat.mod_lt _ htpos⟩
  have hfinj : Function.Injective f := by
    intro u v huv
    let iu : Fin (2 * k) := ⟨u.val / t, (Nat.div_lt_iff_lt_mul htpos).mpr u.isLt⟩
    let iv : Fin (2 * k) := ⟨v.val / t, (Nat.div_lt_iff_lt_mul htpos).mpr v.isLt⟩
    have hi_eq : iu = iv := by
      by_contra hne
      have h1 : f u ∈ A iu := hemb_mem iu _
      have h2 : f u ∈ A iv := huv ▸ hemb_mem iv _
      exact Finset.disjoint_left.mp (hdisj iu iv hne) h1 h2
    have hdiv : u.val / t = v.val / t := congrArg Fin.val hi_eq
    have hmod : u.val % t = v.val % t := by
      have h1 : emb iu ⟨u.val % t, Nat.mod_lt _ htpos⟩ = emb iu ⟨v.val % t, Nat.mod_lt _ htpos⟩ := by
        simpa only [f, iu, iv, hi_eq] using huv
      exact congrArg Fin.val ((emb iu).injective h1)
    apply Fin.ext
    rw [← Nat.div_add_mod u.val t, ← Nat.div_add_mod v.val t, hdiv, hmod]
  have hfadj : ∀ {u v : Fin (2 * k * t)}, (blowupCycle k t).Adj u v → G.Adj (f u) (f v) := by
    intro u v h
    let iu : Fin (2 * k) := ⟨u.val / t, (Nat.div_lt_iff_lt_mul htpos).mpr u.isLt⟩
    let iv : Fin (2 * k) := ⟨v.val / t, (Nat.div_lt_iff_lt_mul htpos).mpr v.isLt⟩
    rcases h with h1 | h2
    · have hiv : iv = ⟨(iu.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      exact hadj iu (f u) (hemb_mem iu _) (f v) (hiv ▸ hemb_mem iv _)
    · have hiu : iu = ⟨(iv.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
      exact (hadj iv (f v) (hemb_mem iv _) (f u) (hiu ▸ hemb_mem iu _)).symm
  exact ⟨⟨⟨f, hfadj⟩, hfinj⟩⟩

private lemma bigO_of_eventually_contains {W : Type*} (H : SimpleGraph W) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ∀ [DecidableRel G.Adj], (n : ℝ) ^ a ≤ (G.edgeFinset.card : ℝ) → H ⊑ G) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ b := by
  classical
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ a := Real.rpow_nonneg (by positivity) a
  have hex : (extremalNumber n H : ℝ) ≤ (n : ℝ) ^ a := by
    have key := (extremalNumber_le_iff_of_nonneg (V := Fin n) H hpos).2
    rw [Fintype.card_fin] at key
    apply key
    intro G inst hfree
    by_contra hlt
    exact hfree (@hn G inst (le_of_lt (not_le.mp hlt)))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) b),
    one_mul]
  exact hex.trans (Real.rpow_le_rpow_of_exponent_le hn1' hab)

/- ============================================================================
   SECTION 2: Elementary Power-Mean and Binomial Lower Bounds
   ============================================================================ -/

private lemma choose_ge_pow_div {t x : ℕ} (hx : 2 * t ≤ x) :
    (x : ℝ) ^ t / ((2 : ℝ) ^ t * (t.factorial : ℝ)) ≤ (Nat.choose x t : ℝ) := by
  have hdesc : x ^ t ≤ 2 ^ t * x.descFactorial t := by
    rw [Nat.descFactorial_eq_prod_range]
    have h1 : x ^ t = ∏ _i ∈ Finset.range t, x := by simp
    have h2 : 2 ^ t = ∏ _i ∈ Finset.range t, 2 := by simp
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun i hi => ?_
    have hit : i < t := Finset.mem_range.mp hi
    omega
  have hnat : x ^ t ≤ 2 ^ t * t.factorial * Nat.choose x t := by
    calc x ^ t ≤ 2 ^ t * x.descFactorial t := hdesc
      _ = 2 ^ t * (t.factorial * Nat.choose x t) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = 2 ^ t * t.factorial * Nat.choose x t := by ring
  have hreal : (x : ℝ) ^ t ≤ ((2 : ℝ) ^ t * (t.factorial : ℝ)) * (Nat.choose x t : ℝ) := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < (2 : ℝ) ^ t * (t.factorial : ℝ) := by positivity
  exact (div_le_iff₀ hden).mpr (by linarith)

private lemma pow_sum_le_card_mul_sum_pow_real {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) (t : ℕ) (ht : 1 ≤ t) :
    (∑ a ∈ S, f a) ^ t ≤ (S.card : ℝ) ^ (t - 1) * ∑ a ∈ S, (f a) ^ t := by
  by_cases hS : S.Nonempty
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    have hmean := Real.rpow_arith_mean_le_arith_mean_rpow S
      (fun _ => ((S.card : ℝ))⁻¹) f
      (fun _ _ => by positivity)
      (by simp [hcard_pos.ne'])
      hf
      (by exact_mod_cast ht : (1 : ℝ) ≤ (t : ℝ))
    simp only [Real.rpow_natCast] at hmean
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hmean
    have hmul := mul_le_mul_of_nonneg_left hmean (pow_nonneg hcard_pos.le t)
    have hlhs : (S.card : ℝ) ^ t * (((S.card : ℝ) ^ t)⁻¹ * (∑ a ∈ S, f a) ^ t) =
        (∑ a ∈ S, f a) ^ t := by
      field_simp [hcard_pos.ne']
    have hrhs : (S.card : ℝ) ^ t * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, f a ^ t) =
        (S.card : ℝ) ^ (t - 1) * ∑ a ∈ S, f a ^ t := by
      have hpow : (S.card : ℝ) ^ t = (S.card : ℝ) ^ (t - 1) * (S.card : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      field_simp [hcard_pos.ne']
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp [show t ≠ 0 by omega]

private lemma sum_choose_ge_of_sum_ge {α : Type*} (S : Finset α) (hSne : S.Nonempty)
    (d : α → ℕ) (t : ℕ) (ht : 1 ≤ t) (μ : ℝ) (hμ : (4 * t : ℝ) ≤ μ)
    (hsum : (S.card : ℝ) * μ ≤ ∑ a ∈ S, (d a : ℝ)) :
    (S.card : ℝ) * μ ^ t / ((4 : ℝ) ^ t * (t.factorial : ℝ)) ≤
      ∑ a ∈ S, (Nat.choose (d a) t : ℝ) := by
  classical
  let Shi := S.filter (fun a => 2 * t ≤ d a)
  let Slo := S.filter (fun a => ¬ (2 * t ≤ d a))
  have hsplit : ∑ a ∈ S, (d a : ℝ) = ∑ a ∈ Shi, (d a : ℝ) + ∑ a ∈ Slo, (d a : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not S (fun a => 2 * t ≤ d a) (fun a => (d a : ℝ))).symm
  have hlo : ∑ a ∈ Slo, (d a : ℝ) ≤ (S.card : ℝ) * (2 * (t : ℝ)) := by
    calc ∑ a ∈ Slo, (d a : ℝ)
        ≤ ∑ _a ∈ Slo, (2 * (t : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hlt : d a < 2 * t := not_le.mp (Finset.mem_filter.mp ha).2
          exact_mod_cast le_of_lt hlt
      _ = (Slo.card : ℝ) * (2 * (t : ℝ)) := by simp
      _ ≤ (S.card : ℝ) * (2 * (t : ℝ)) := by
          have hle : (Slo.card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          nlinarith
  have hhi_sum : (S.card : ℝ) * (μ / 2) ≤ ∑ a ∈ Shi, (d a : ℝ) := by
    have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
    nlinarith
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  have hμ_pos : (0 : ℝ) < μ := by linarith [show (0 : ℝ) < 4 * t by positivity]
  have hpow : ((S.card : ℝ) * (μ / 2)) ^ t ≤ (S.card : ℝ) ^ (t - 1) * ∑ a ∈ Shi, (d a : ℝ) ^ t := by
    have h1 := pow_le_pow_left₀ (by positivity) hhi_sum t
    have h2 := pow_sum_le_card_mul_sum_pow_real Shi (fun a => (d a : ℝ)) (fun _ _ => by positivity) t ht
    have h3 : (Shi.card : ℝ) ^ (t - 1) ≤ (S.card : ℝ) ^ (t - 1) := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => by positivity)))
  have hsum_pow_ge : (S.card : ℝ) * (μ / 2) ^ t ≤ ∑ a ∈ Shi, (d a : ℝ) ^ t := by
    have hcard_pow : (S.card : ℝ) ^ t = (S.card : ℝ) ^ (t - 1) * (S.card : ℝ) := by
      rw [← pow_succ]; congr 1; omega
    have hpos_pow : (0 : ℝ) < (S.card : ℝ) ^ (t - 1) := by positivity
    rw [mul_pow, hcard_pow, mul_assoc] at hpow
    exact le_of_mul_le_mul_left hpow hpos_pow
  have hchoose_hi : (∑ a ∈ Shi, (d a : ℝ) ^ t) / ((2 : ℝ) ^ t * (t.factorial : ℝ)) ≤
      ∑ a ∈ Shi, (Nat.choose (d a) t : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => choose_ge_pow_div (Finset.mem_filter.mp ha).2
  have hsub_sum : ∑ a ∈ Shi, (Nat.choose (d a) t : ℝ) ≤ ∑ a ∈ S, (Nat.choose (d a) t : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have hden : (0 : ℝ) < (2 : ℝ) ^ t * (t.factorial : ℝ) := by positivity
  calc (S.card : ℝ) * μ ^ t / ((4 : ℝ) ^ t * (t.factorial : ℝ))
      = (S.card : ℝ) * (μ / 2) ^ t / ((2 : ℝ) ^ t * (t.factorial : ℝ)) := by
        rw [div_pow, show (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t by rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ (∑ a ∈ Shi, (d a : ℝ) ^ t) / ((2 : ℝ) ^ t * (t.factorial : ℝ)) :=
        div_le_div_of_nonneg_right hsum_pow_ge hden.le
    _ ≤ ∑ a ∈ Shi, (Nat.choose (d a) t : ℝ) := hchoose_hi
    _ ≤ ∑ a ∈ S, (Nat.choose (d a) t : ℝ) := hsub_sum

/- ============================================================================
   SECTION 3: Potential Pruning Lemma on Ordered Adjacent Pairs
   ============================================================================ -/

private lemma potential_prune {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (Z₀ : Finset W)
    (hZ₀ : 4 * (∑ u ∈ Z₀, H.degree u) < ∑ u : W, H.degree u) :
    ∃ Z : Finset W, Z₀ ⊆ Z ∧
      (∃ u v : W, u ∉ Z ∧ v ∉ Z ∧ H.Adj u v) ∧
      ∀ u : W, u ∉ Z → H.degree u ≤ 3 * ((H.neighborFinset u).filter (fun v => v ∉ Z)).card := by
  classical
  let Edir : Finset (W × W) := (Finset.univ ×ˢ Finset.univ).filter (fun p => H.Adj p.1 p.2)
  let actSet (Z : Finset W) : Finset (W × W) := Edir.filter (fun p => p.1 ∉ Z ∧ p.2 ∉ Z)
  let crsSet (Z : Finset W) : Finset (W × W) :=
    Edir.filter (fun p => (p.1 ∈ Z ∧ p.2 ∉ Z) ∨ (p.1 ∉ Z ∧ p.2 ∈ Z))
  let Φ (Z : Finset W) : ℤ := ((actSet Z).card : ℤ) - ((crsSet Z).card : ℤ)
  have hEdir_card : Edir.card = ∑ u : W, H.degree u := by
    rw [← Finset.sum_congr rfl (fun u _ => SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := u))]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset] at huv
      exact ⟨(u, v), by simp [Edir, huv], rfl⟩
  have hΦ_init : 0 < Φ Z₀ := by
    have hbad_sub : Edir \ actSet Z₀ ⊆
        Edir.filter (fun p => p.1 ∈ Z₀) ∪ Edir.filter (fun p => p.2 ∈ Z₀) := by
      intro p hp
      simp only [actSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union] at hp ⊢
      by_cases h1 : p.1 ∈ Z₀
      · left; exact ⟨hp.1, h1⟩
      · right; exact ⟨hp.1, by by_contra h2; exact hp.2 ⟨hp.1, h1, h2⟩⟩
    have hleft_card : (Edir.filter (fun p => p.1 ∈ Z₀)).card = ∑ u ∈ Z₀, H.degree u := by
      rw [← Finset.sum_congr rfl (fun u _ => SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := u))]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_sigma, SimpleGraph.mem_neighborFinset]
        exact ⟨hp.2, hp.1⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
      · intro ⟨u, v⟩ huv
        simp only [Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at huv
        exact ⟨(u, v), by simp [Edir, huv.1, huv.2], rfl⟩
    have hright_card : (Edir.filter (fun p => p.2 ∈ Z₀)).card = ∑ u ∈ Z₀, H.degree u := by
      rw [← hleft_card]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2⟩
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        simp only [Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by simp [Edir, hp.1.symm, hp.2], rfl⟩
    have hbad_le : (Edir \ actSet Z₀).card ≤ 2 * ∑ u ∈ Z₀, H.degree u := by
      calc (Edir \ actSet Z₀).card
          ≤ (Edir.filter (fun p => p.1 ∈ Z₀) ∪ Edir.filter (fun p => p.2 ∈ Z₀)).card :=
            Finset.card_le_card hbad_sub
        _ ≤ (Edir.filter (fun p => p.1 ∈ Z₀)).card + (Edir.filter (fun p => p.2 ∈ Z₀)).card :=
            Finset.card_union_le _ _
        _ = 2 * ∑ u ∈ Z₀, H.degree u := by rw [hleft_card, hright_card]; ring
    have hcrs_sub : crsSet Z₀ ⊆ Edir \ actSet Z₀ := by
      intro p hp
      simp only [crsSet, actSet, Finset.mem_sdiff, Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, fun h => ?_⟩
      rcases hp.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h.2.1 h1
      · exact h.2.2 h2
    have hcrs_le : (crsSet Z₀).card ≤ 2 * ∑ u ∈ Z₀, H.degree u :=
      (Finset.card_le_card hcrs_sub).trans hbad_le
    have hact_split : (Edir \ actSet Z₀).card + (actSet Z₀).card = Edir.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    dsimp only [Φ]
    omega
  have hstep : ∀ (Z : Finset W) (u : W), u ∉ Z →
      3 * ((H.neighborFinset u).filter (fun v => v ∉ Z)).card < H.degree u →
      Φ Z < Φ (insert u Z) := by
    intro Z u huZ hlow
    let Nout := (H.neighborFinset u).filter (fun v => v ∉ Z)
    let Nin := (H.neighborFinset u).filter (fun v => v ∈ Z)
    have hdeg_split : Nout.card + Nin.card = H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := H.neighborFinset u) (fun v => v ∈ Z)
    let outL := Nout.image (fun v => (u, v))
    let outR := Nout.image (fun v => (v, u))
    let inL := Nin.image (fun v => (u, v))
    let inR := Nin.image (fun v => (v, u))
    have houtL_c : outL.card = Nout.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have houtR_c : outR.card = Nout.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have hinL_c : inL.card = Nin.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hinR_c : inR.card = Nin.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have hout_disj : Disjoint outL outR := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hp2
      have hv1u : v₁ = u := (Prod.mk.inj heq).2.symm
      exact H.ne_of_adj ((H.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv₁).1) hv1u.symm
    have hin_disj : Disjoint inL inR := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hp2
      have hv1u : v₁ = u := (Prod.mk.inj heq).2.symm
      exact H.ne_of_adj ((H.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv₁).1) hv1u.symm
    have hact_eq : actSet Z = actSet (insert u Z) ∪ (outL ∪ outR) := by
      ext ⟨a, b⟩
      simp only [actSet, Edir, outL, outR, Nout, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, Prod.mk.injEq, not_or]
      constructor
      · rintro ⟨hab, haZ, hbZ⟩
        by_cases hau : a = u
        · right; left; exact ⟨b, ⟨hau ▸ hab, hbZ⟩, hau.symm, rfl⟩
        · by_cases hbu : b = u
          · right; right; exact ⟨a, ⟨(hbu ▸ hab).symm, haZ⟩, rfl, hbu.symm⟩
          · left; exact ⟨hab, ⟨hau, haZ⟩, ⟨hbu, hbZ⟩⟩
      · rintro (⟨hab, ⟨_, haZ⟩, ⟨_, hbZ⟩⟩ | ⟨v, ⟨huv, hvZ⟩, rfl, rfl⟩ | ⟨v, ⟨huv, hvZ⟩, rfl, rfl⟩)
        · exact ⟨hab, haZ, hbZ⟩
        · exact ⟨huv, huZ, hvZ⟩
        · exact ⟨huv.symm, hvZ, huZ⟩
    have hact_disj : Disjoint (actSet (insert u Z)) (outL ∪ outR) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hp1 hp2
      simp only [actSet, Finset.mem_filter, Finset.mem_insert, not_or] at hp1
      simp only [outL, outR, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hp2
      rcases hp2 with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩
      · exact hp1.2.1.1 rfl
      · exact hp1.2.2.1 rfl
    have hact_card : (actSet Z).card = (actSet (insert u Z)).card + 2 * Nout.card := by
      rw [hact_eq, Finset.card_union_of_disjoint hact_disj,
        Finset.card_union_of_disjoint hout_disj, houtL_c, houtR_c]; omega
    have hcrs_eq : crsSet (insert u Z) ∪ (inL ∪ inR) = crsSet Z ∪ (outL ∪ outR) := by
      ext ⟨a, b⟩
      simp only [crsSet, Edir, inL, inR, outL, outR, Nin, Nout, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, Prod.mk.injEq, not_or]
      constructor
      · rintro (⟨hab, (⟨rfl | haZ, hbu, hbZ⟩ | ⟨⟨hau, haZ⟩, rfl | hbZ⟩)⟩ |
          ⟨v, ⟨huv, hvZ⟩, rfl, rfl⟩ | ⟨v, ⟨huv, hvZ⟩, rfl, rfl⟩)
        · right; left; exact ⟨b, ⟨hab, hbZ⟩, rfl, rfl⟩
        · left; exact ⟨hab, Or.inl ⟨haZ, hbZ⟩⟩
        · right; right; exact ⟨a, ⟨hab.symm, haZ⟩, rfl, rfl⟩
        · left; exact ⟨hab, Or.inr ⟨haZ, hbZ⟩⟩
        · left; exact ⟨huv, Or.inr ⟨huZ, hvZ⟩⟩
        · left; exact ⟨huv.symm, Or.inl ⟨hvZ, huZ⟩⟩
      · rintro (⟨hab, (⟨haZ, hbZ⟩ | ⟨haZ, hbZ⟩)⟩ |
          ⟨v, ⟨huv, hvZ⟩, rfl, rfl⟩ | ⟨v, ⟨huv, hvZ⟩, rfl, rfl⟩)
        · by_cases hbu : b = u
          · subst hbu; right; right; exact ⟨a, ⟨hab.symm, haZ⟩, rfl, rfl⟩
          · left; exact ⟨hab, Or.inl ⟨Or.inr haZ, hbu, hbZ⟩⟩
        · by_cases hau : a = u
          · subst hau; right; left; exact ⟨b, ⟨hab, hbZ⟩, rfl, rfl⟩
          · left; exact ⟨hab, Or.inr ⟨⟨hau, haZ⟩, Or.inr hbZ⟩⟩
        · left; exact ⟨huv, Or.inl ⟨Or.inl rfl, (H.ne_of_adj huv).symm, hvZ⟩⟩
        · left; exact ⟨huv.symm, Or.inr ⟨⟨(H.ne_of_adj huv).symm, hvZ⟩, Or.inl rfl⟩⟩
    have hcrs_disj1 : Disjoint (crsSet (insert u Z)) (inL ∪ inR) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hp1 hp2
      simp only [crsSet, Finset.mem_filter, Finset.mem_insert, not_or] at hp1
      simp only [inL, inR, Nin, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp2
      rcases hp2 with ⟨v, ⟨_, hvZ⟩, rfl, rfl⟩ | ⟨v, ⟨_, hvZ⟩, rfl, rfl⟩
      · rcases hp1.2 with ⟨_, _, hvZ'⟩ | ⟨⟨h, _⟩, _⟩
        · exact hvZ' hvZ
        · exact h rfl
      · rcases hp1.2 with ⟨_, h, _⟩ | ⟨⟨_, hvZ'⟩, _⟩
        · exact h rfl
        · exact hvZ' hvZ
    have hcrs_disj2 : Disjoint (crsSet Z) (outL ∪ outR) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hp1 hp2
      simp only [crsSet, Finset.mem_filter] at hp1
      simp only [outL, outR, Nout, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp2
      rcases hp2 with ⟨v, ⟨_, hvZ⟩, rfl, rfl⟩ | ⟨v, ⟨_, hvZ⟩, rfl, rfl⟩
      · rcases hp1.2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact huZ h
        · exact hvZ h
      · rcases hp1.2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact hvZ h
        · exact huZ h
    have hcrs_card : (crsSet (insert u Z)).card + 2 * Nin.card =
        (crsSet Z).card + 2 * Nout.card := by
      have h := congrArg Finset.card hcrs_eq
      rw [Finset.card_union_of_disjoint hcrs_disj1, Finset.card_union_of_disjoint hin_disj,
        Finset.card_union_of_disjoint hcrs_disj2, Finset.card_union_of_disjoint hout_disj,
        hinL_c, hinR_c, houtL_c, houtR_c] at h
      omega
    change 3 * Nout.card < H.degree u at hlow
    dsimp only [Φ]
    omega
  suffices hrec : ∀ rem : ℕ, ∀ Z : Finset W, (Finset.univ \ Z).card = rem →
      Z₀ ⊆ Z → 0 < Φ Z →
      ∃ Z' : Finset W, Z₀ ⊆ Z' ∧ (∃ u v : W, u ∉ Z' ∧ v ∉ Z' ∧ H.Adj u v) ∧
        ∀ u : W, u ∉ Z' → H.degree u ≤ 3 * ((H.neighborFinset u).filter (fun v => v ∉ Z')).card by
    exact hrec (Finset.univ \ Z₀).card Z₀ rfl (Finset.Subset.refl _) hΦ_init
  intro rem
  induction rem with
  | zero =>
    intro Z hrem hsub hpos
    have hact_pos : 0 < (actSet Z).card := by dsimp only [Φ] at hpos; omega
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hact_pos
    simp only [actSet, Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv
    have hmem : u ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huv.2.1⟩
    have : 0 < (Finset.univ \ Z).card := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  | succ r ih =>
    intro Z hrem hsub hpos
    by_cases hgood : ∀ u : W, u ∉ Z →
        H.degree u ≤ 3 * ((H.neighborFinset u).filter (fun v => v ∉ Z)).card
    · have hact_pos : 0 < (actSet Z).card := by dsimp only [Φ] at hpos; omega
      obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hact_pos
      simp only [actSet, Edir, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv
      exact ⟨Z, hsub, ⟨u, v, huv.2.1, huv.2.2, huv.1⟩, hgood⟩
    · have hex : ∃ u : W, u ∉ Z ∧
          3 * ((H.neighborFinset u).filter (fun v => v ∉ Z)).card < H.degree u := by
        by_contra hno
        exact hgood fun u hu => not_lt.mp fun hlt => hno ⟨u, hu, hlt⟩
      obtain ⟨u, huZ, hlow⟩ := hex
      have hrem' : (Finset.univ \ insert u Z).card = r := by
        have heq : Finset.univ \ insert u Z = (Finset.univ \ Z).erase u := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huZ⟩), hrem]
        omega
      exact ih (insert u Z) hrem' (hsub.trans (Finset.subset_insert u Z))
        (lt_trans hpos (hstep Z u huZ hlow))

/- ============================================================================
   SECTION 4: Janzer's Random-Walk Conflict-Free 2k-Cycle Lemma
   ============================================================================ -/

private noncomputable def walkM {W : Type} [Fintype W] (G : SimpleGraph W) : Matrix W W ℝ := by
  classical
  exact fun u v => if G.Adj u v then ((G.degree u : ℝ))⁻¹ else 0

private lemma walkM_apply {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (u v : W) : walkM G u v = if G.Adj u v then ((G.degree u : ℝ))⁻¹ else 0 := by
  unfold walkM
  by_cases h : G.Adj u v
  · simp only [if_pos h]
    congr 2
    simp only [SimpleGraph.degree]
    exact congrArg Finset.card (by ext x; simp [SimpleGraph.mem_neighborFinset])
  · simp [h]

private noncomputable def cycW {W : Type} [Fintype W] (M : Matrix W W ℝ) {L : ℕ}
    (x : Fin L → W) : ℝ :=
  ∏ i : Fin L, M (x i) (x ⟨(i.val + 1) % L, Nat.mod_lt _ i.pos⟩)

private def extPath {W : Type} {n : ℕ} (x : Fin n → W) (z : W) (i : ℕ) : W :=
  if h : i < n then x ⟨i, h⟩ else z

private noncomputable def pathW {W : Type} [Fintype W] (M : Matrix W W ℝ)
    {n : ℕ} (x : Fin n → W) (z : W) : ℝ :=
  ∏ i : Fin n, M (extPath x z i) (extPath x z (i.val + 1))

private def dropPath {W : Type} (n : ℕ) {s : ℕ} (x : Fin (s + n) → W) : Fin s → W :=
  fun i => x ⟨n + i.val, by omega⟩

private lemma cons_val {W : Type} {n : ℕ} (a : W) (x : Fin n → W) (i : Fin (n + 1))
    (j : Fin n) (h : i.val = j.val + 1) : Fin.cons (α := fun _ => W) a x i = x j := by
  rw [show i = j.succ from Fin.ext h, Fin.cons_succ]

private lemma extPath_zero_cons {W : Type} {n : ℕ} (a z : W) (x : Fin n → W) :
    extPath (Fin.cons a x) z 0 = a := by simp [extPath]

private lemma extPath_succ_cons {W : Type} {n : ℕ} (a z : W) (x : Fin n → W) (i : ℕ) :
    extPath (Fin.cons a x) z (i + 1) = extPath x z i := by
  by_cases h : i < n
  · simp only [extPath, dif_pos (Nat.succ_lt_succ h), dif_pos h]
    exact cons_val a x _ _ rfl
  · simp [extPath, h]

private lemma pathW_cons {W : Type} [Fintype W] (M : Matrix W W ℝ)
    {n : ℕ} (a z : W) (x : Fin n → W) :
    pathW M (Fin.cons a x) z = M a (extPath x z 0) * pathW M x z := by
  simp [pathW, Fin.prod_univ_succ, extPath_zero_cons, extPath_succ_cons]

private lemma dropPath_cons {W : Type} (s n : ℕ) (a : W) (x : Fin (s + n) → W) :
    dropPath (n + 1) (Fin.cons a x) = dropPath n x := by
  funext i
  unfold dropPath
  exact cons_val a x _ _ (by dsimp; omega)

private lemma sum_fin_cons {W : Type} [Fintype W] {n : ℕ} (H : (Fin (n + 1) → W) → ℝ) :
    ∑ x, H x = ∑ a, ∑ x, H (Fin.cons a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => W)).sum_comp H, Fintype.sum_prod_type]
  rfl

private lemma cut_pathW {W : Type} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) (s n : ℕ) (z : W)
    (H : W → (Fin s → W) → ℝ) :
    ∑ x : Fin (s + n) → W, pathW M x z * H (extPath x z 0) (dropPath n x) =
      ∑ b, ∑ y : Fin s → W, pathW M y z * ((M ^ n) b (extPath y z 0) * H b y) := by
  induction n generalizing H with
  | zero =>
    rw [Finset.sum_comm]
    have hd : ∀ x : Fin s → W, dropPath 0 x = x := fun x => by funext i; simp [dropPath]
    simp [Matrix.one_apply, hd, mul_ite, ite_mul]
  | succ n ih =>
    refine (sum_fin_cons (n := s + n)
      (fun x => pathW M x z * H (extPath x z 0) (dropPath (n + 1) x))).trans ?_
    simp only [pathW_cons, extPath_zero_cons, dropPath_cons]
    apply Finset.sum_congr rfl
    intro b _
    calc _ = ∑ x : Fin (s + n) → W, pathW M x z *
            ((fun e y => M b e * H b y) (extPath x z 0) (dropPath n x)) := by
          apply Finset.sum_congr rfl; intros; ring
      _ = _ := ih (fun e y => M b e * H b y)
      _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [pow_succ', Matrix.mul_apply]
          simp only [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros; ring

private lemma cycW_eq_pathW {W : Type} [Fintype W] (M : Matrix W W ℝ) {n : ℕ}
    (x : Fin (n + 1) → W) : cycW M x = pathW M x (x 0) := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [extPath, dif_pos i.isLt]
  by_cases hi : i.val + 1 < n + 1
  · simp [hi, Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = n + 1 := by omega
    simp [he]

private lemma cyc_split_aux {W : Type} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ)
    (L j l n m s : ℕ) (hL : L = 0 + s + m + n + 1) (hj : j = n + 1)
    (hl : l = j + m) (hs : 0 < s) (F : W → W → W → W → ℝ) :
    ∑ x : Fin L → W, cycW M x *
        F (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨j, by omega⟩) (x ⟨l, by omega⟩) =
      ∑ a, ∑ b, ∑ e, ∑ c, M a b * (M ^ n) b e * (M ^ m) e c * (M ^ s) c a * F a b e c := by
  subst L l j
  rw [sum_fin_cons]
  apply Finset.sum_congr rfl
  intro a _
  let H := fun (b : W) (y : Fin (0 + s + m) → W) =>
    M a b * F a b (extPath y a 0) (extPath (dropPath m y) a 0)
  calc _ = ∑ x : Fin (0 + s + m + n) → W, pathW M x a * H (extPath x a 0) (dropPath n x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [cycW_eq_pathW]
        simp only [Fin.cons_zero, pathW_cons, H]
        have hpos : 0 < 0 + s + m + n := by omega
        have hpos' : 0 < 0 + s + m := by omega
        simp only [extPath, dif_pos hpos, dif_pos hpos', dif_pos (by omega : 0 < 0 + s), dropPath]
        simp only [Nat.add_zero]
        rw [cons_val a x ⟨1, by omega⟩ ⟨0, hpos⟩ rfl,
          cons_val a x ⟨n + 1, by omega⟩ ⟨n, by omega⟩ rfl,
          cons_val a x ⟨n + 1 + m, by omega⟩ ⟨n + m, by omega⟩ (by dsimp; omega)]
        rw [show (⟨0, by omega⟩ : Fin (0 + s + m + n + 1)) = 0 from rfl, Fin.cons_zero]
        ring
    _ = _ := cut_pathW M _ _ a H
    _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        change (∑ y : Fin (0 + s + m) → W, pathW M y a *
          ((fun e t => (M ^ n) b e * (M a b * F a b e (extPath t a 0)))
            (extPath y a 0) (dropPath m y))) = _
        rw [cut_pathW M (0 + s) m a (fun e t => (M ^ n) b e * (M a b * F a b e (extPath t a 0)))]
        apply Finset.sum_congr rfl
        intro e _
        change (∑ t : Fin (0 + s) → W, pathW M t a *
          ((fun c (_ : Fin 0 → W) => (M ^ m) e c * ((M ^ n) b e * (M a b * F a b e c)))
            (extPath t a 0) (dropPath s t))) = _
        rw [cut_pathW M 0 s a (fun c _ => (M ^ m) e c * ((M ^ n) b e * (M a b * F a b e c)))]
        apply Finset.sum_congr rfl
        intro c _
        simp [pathW, extPath]
        ring

private lemma cyc_split {W : Type} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) (k j : ℕ) (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (F : W → W → W → W → ℝ) :
    ∑ x : Fin (2 * k) → W, cycW M x *
        F (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨j, by omega⟩) (x ⟨k + 1, by omega⟩) =
      ∑ a, ∑ b, ∑ e, ∑ c, M a b * (M ^ (j - 1)) b e * (M ^ (k + 1 - j)) e c *
        (M ^ (k - 1)) c a * F a b e c :=
  cyc_split_aux M (2 * k) j (k + 1) (j - 1) (k + 1 - j) (k - 1)
    (by omega) (by omega) (by omega) (by omega) F

private lemma cyc_triple {W : Type} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) (k : ℕ) (hk : 2 ≤ k)
    (F : W → W → W → ℝ) :
    ∑ x : Fin (2 * k) → W, cycW M x * F (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨k + 1, by omega⟩) =
      ∑ a, ∑ b, ∑ c, M a b * (M ^ k) b c * (M ^ (k - 1)) c a * F a b c := by
  rw [cyc_split M k 1 hk (by omega) (by omega) (fun a b _ c => F a b c)]
  simp [Matrix.one_apply, mul_ite, ite_mul, Finset.sum_ite_irrel]

private lemma walkM_nonneg {W : Type} [Fintype W] (G : SimpleGraph W) (u v : W) :
    0 ≤ walkM G u v := by
  classical
  rw [walkM_apply]
  split_ifs <;> positivity

private lemma walkM_pow_nonneg {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (m : ℕ) (u v : W) :
    0 ≤ (walkM G ^ m) u v :=
  Matrix.pow_apply_nonneg (walkM_nonneg G) m u v

private lemma walkM_row_le_one {W : Type} [Fintype W] (G : SimpleGraph W) (a : W) :
    ∑ b, walkM G a b ≤ 1 := by
  classical
  simp_rw [walkM_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← G.neighborFinset_eq_filter,
    G.card_neighborFinset_eq_degree]
  by_cases h : (G.degree a : ℝ) = 0 <;> simp [h]

private lemma walkM_row_eq_one {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (m : ℕ) (u : W) (hu : 0 < G.degree u) : ∑ v, (walkM G ^ m) u v = 1 := by
  have hrow : ∀ z : W, 0 < G.degree z → ∑ v, walkM G z v = 1 := by
    intro z hz
    simp_rw [walkM_apply]
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hz' : (G.degree z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
    exact mul_inv_cancel₀ hz'
  induction m generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← hrow u hu]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : G.Adj u z
    · rw [ih z h.degree_pos_right, mul_one]
    · simp [walkM_apply, h]

private lemma walkM_iso {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (m : ℕ) (hm : 0 < m) (a b : W) (ha : G.degree a = 0) : (walkM G ^ m) a b = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ', Matrix.mul_apply]
  simp [walkM_apply, ha]

private lemma walkM_balance {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (w : W → ℝ) (hw : ∀ u, 0 < G.degree u → w u = G.degree u) (m : ℕ)
    (u v : W) :
    w u * (walkM G ^ m) u v = w v * (walkM G ^ m) v u := by
  have base : ∀ a b : W, w a * walkM G a b = w b * walkM G b a := by
    intro a b
    by_cases h : G.Adj a b
    · simp [walkM_apply, h, h.symm, hw a h.degree_pos_left, hw b h.degree_pos_right,
        h.degree_pos_left.ne', h.degree_pos_right.ne']
    · have h' : ¬ G.Adj b a := fun e => h e.symm
      simp [walkM_apply, h, h']
  induction m generalizing u v with
  | zero =>
    by_cases h : u = v <;> simp [h, Ne.symm]
  | succ m ih =>
    conv_lhs => rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    conv_rhs => rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    linear_combination (walkM G ^ m) z v * base u z + walkM G z u * ih z v

private lemma walkM_pow_rev {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (m : ℕ) (u v : W) :
    (G.degree u : ℝ) * (walkM G ^ m) u v = (G.degree v : ℝ) * (walkM G ^ m) v u :=
  walkM_balance G _ (fun _ _ => rfl) m u v

private lemma trace_split_walkM {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (a b : ℕ) :
    trace (walkM G ^ (a + b)) = ∑ p : W × W, (walkM G ^ a) p.1 p.2 * (walkM G ^ b) p.2 p.1 := by
  simp [pow_add, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma trace_walkM_logconvex {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (j : ℕ) (hj : 1 ≤ j) :
    trace (walkM G ^ (2 * j)) ^ 2 ≤
      trace (walkM G ^ (2 * (j - 1))) * trace (walkM G ^ (2 * (j + 1))) := by
  let w : W → ℝ := fun u => if G.degree u = 0 then 1 else (G.degree u : ℝ)
  have hw : ∀ u, 0 < G.degree u → w u = (G.degree u : ℝ) := fun u hu => by simp [w, hu.ne']
  have hw' : ∀ u, w u ≠ 0 := fun u => by unfold w; split_ifs with h <;> simp [h]
  let a := j - 1
  let b := j + 1
  rw [show 2 * j = a + b by dsimp [a, b]; omega, trace_split_walkM,
    show 2 * (j - 1) = a + a by dsimp [a]; omega, trace_split_walkM,
    show 2 * (j + 1) = b + b by dsimp [b]; omega, trace_split_walkM]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (walkM_pow_nonneg ..) (walkM_pow_nonneg ..)
  · exact fun _ _ => mul_nonneg (walkM_pow_nonneg ..) (walkM_pow_nonneg ..)
  · rintro ⟨u, v⟩ _
    dsimp only
    have he : (walkM G ^ a) u v * (walkM G ^ b) v u = (walkM G ^ a) v u * (walkM G ^ b) u v := by
      apply mul_left_cancel₀ (hw' u)
      linear_combination (walkM G ^ b) v u * walkM_balance G w hw a u v -
        (walkM G ^ a) v u * walkM_balance G w hw b u v
    apply le_of_eq
    linear_combination (walkM G ^ a) u v * (walkM G ^ b) v u * he

private lemma one_le_trace_walkM {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hG : G.edgeFinset.Nonempty) (k : ℕ) :
    1 ≤ trace (walkM G ^ (2 * k)) := by
  let d : W → ℝ := fun u => (G.degree u : ℝ)
  let P := walkM G ^ k
  have hsum : ∑ p : W × W, d p.1 * P p.1 p.2 = ∑ u, d u := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    change (∑ v, d u * P u v) = d u
    rw [← Finset.mul_sum]
    by_cases hu : 0 < G.degree u
    · rw [walkM_row_eq_one G k u hu, mul_one]
    · simp [d, Nat.eq_zero_of_not_pos hu]
  have hsq : ∑ p : W × W, d p.1 * d p.2 = (∑ u, d u) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hpos : 0 < ∑ u, d u := by
    have h : 0 < ∑ u, G.degree u := by
      rw [G.sum_degrees_eq_twice_card_edges]
      exact Nat.mul_pos (by decide) (Finset.card_pos.mpr hG)
    dsimp [d]
    exact_mod_cast h
  have hc : (∑ p : W × W, d p.1 * P p.1 p.2) ^ 2 ≤
      (∑ p : W × W, P p.1 p.2 * P p.2 p.1) * ∑ p : W × W, d p.1 * d p.2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => mul_nonneg (walkM_pow_nonneg ..) (walkM_pow_nonneg ..)
    · intro i _; dsimp [d]; positivity
    · rintro ⟨u, v⟩ _
      apply le_of_eq
      dsimp [d, P]
      linear_combination (G.degree u : ℝ) * (walkM G ^ k) u v * walkM_pow_rev G k u v
  rw [hsum, hsq, ← trace_split_walkM G k k] at hc
  rw [two_mul]
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hc :
    1 * (∑ u, d u) ^ 2 ≤ _ * _) (sq_pos_of_pos hpos)

private lemma trace_walkM_interp {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hG : G.edgeFinset.Nonempty) (k : ℕ) (hk : 1 ≤ k) :
    trace (walkM G ^ (2 * (k - 1))) ≤
      (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) * trace (walkM G ^ (2 * k)) ^ (1 - 1 / (k : ℝ)) := by
  let T : ℕ → ℝ := fun n => trace (walkM G ^ (2 * n))
  have pos : ∀ n, 0 < T n := fun n => lt_of_lt_of_le zero_lt_one (one_le_trace_walkM G hG n)
  let a : ℕ → ℝ := fun n => Real.log (T n)
  have step : ∀ n, a (n + 1) - a n ≤ a (n + 2) - a (n + 1) := by
    intro n
    have h : T (n + 1) ^ 2 ≤ T n * T (n + 2) := by
      simpa [T] using trace_walkM_logconvex G (n + 1) (by omega)
    have h' := Real.log_le_log (sq_pos_of_pos (pos _)) h
    rw [Real.log_pow, Real.log_mul (pos _).ne' (pos _).ne'] at h'
    dsimp [a]; norm_num at h'; linarith
  have bound : ∀ n, a n - a 0 ≤ (n : ℝ) * (a (n + 1) - a n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [mul_le_mul_of_nonneg_left (step n) (Nat.cast_nonneg (α := ℝ) n), step n]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hc : T 0 = (Fintype.card W : ℝ) := by simp [T]
  rw [← hc]
  change T (n + 1 - 1) ≤
    T 0 ^ (1 / ((n + 1 : ℕ) : ℝ)) * T (n + 1) ^ (1 - 1 / ((n + 1 : ℕ) : ℝ))
  rw [Nat.add_sub_cancel]
  apply (Real.log_le_log_iff (pos _)
    (mul_pos (Real.rpow_pos_of_pos (pos _) _) (Real.rpow_pos_of_pos (pos _) _))).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos (pos _) _).ne' (Real.rpow_pos_of_pos (pos _) _).ne',
    Real.log_rpow (pos _), Real.log_rpow (pos _)]
  change a n ≤ 1 / ((n + 1 : ℕ) : ℝ) * a 0 + (1 - 1 / ((n + 1 : ℕ) : ℝ)) * a (n + 1)
  push_cast
  field_simp
  linarith [bound n]

private lemma conflict_bound_pos0 {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (r : W → W → Prop) [DecidableRel r] (hr : ∀ u w, r u w → r w u)
    (α : ℝ) (hα : 0 ≤ α)
    (hrel : ∀ u v, ((G.neighborFinset v).filter (fun w => r u w)).card ≤ α * (G.degree v : ℝ))
    (k : ℕ) (hk : 2 ≤ k) :
    ∑ x : Fin (2 * k) → W,
        (if ∃ j : Fin (2 * k), 1 ≤ j.val ∧ j.val ≤ k ∧ r (x ⟨0, by omega⟩) (x j)
          then cycW (walkM G) x else 0) ≤
      Real.sqrt (k * α * trace (walkM G ^ (2 * (k - 1))) * trace (walkM G ^ (2 * k))) := by
  let X := Fin (2 * k) → W
  let M := walkM G
  let P := fun n : ℕ => M ^ n
  let a := fun x : X => x ⟨0, by omega⟩
  let b := fun x : X => x ⟨1, by omega⟩
  let c := fun x : X => x ⟨k + 1, by omega⟩
  let hit := fun x : X => ∃ j : Fin (2 * k), 1 ≤ j.val ∧ j.val ≤ k ∧ r (a x) (x j)
  let T := fun x : X => if hit x then cycW M x else 0
  let A := fun x : X => P (k - 1) (a x) (c x)
  let B := fun x : X => P k (b x) (c x)
  have hcw_nn : ∀ x : X, 0 ≤ cycW M x := fun x => Finset.prod_nonneg fun _ _ => walkM_nonneg G _ _
  have hA : ∀ x : X, 0 ≤ A x := fun x => walkM_pow_nonneg G _ _ _
  have hB : ∀ x : X, 0 ≤ B x := fun x => walkM_pow_nonneg G _ _ _
  have hT : ∀ x : X, 0 ≤ T x := fun x => by dsimp [T]; split_ifs; exact hcw_nn x; exact le_rfl
  have hf : ∀ x : X, 0 ≤ T x * (A x / B x) := fun x => mul_nonneg (hT x) (div_nonneg (hA x) (hB x))
  have hg : ∀ x : X, 0 ≤ T x * (B x / A x) := fun x => mul_nonneg (hT x) (div_nonneg (hB x) (hA x))
  have hsupp : ∀ x : X, cycW M x ≠ 0 → A x ≠ 0 ∧ B x ≠ 0 := by
    intro x hx
    classical
    let bad := fun u v w : W => if P (k - 1) u w = 0 ∨ P k v w = 0 then (1 : ℝ) else 0
    let term := fun y : X => cycW M y * bad (a y) (b y) (c y)
    have hzero : ∑ y, term y = 0 := by
      dsimp only [term]
      rw [cyc_triple M k hk bad]
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro w _
      by_cases hu : P (k - 1) u w = 0
      · have hw : P (k - 1) w u = 0 := by
          by_cases hd : G.degree w = 0
          · exact walkM_iso G (k - 1) (by omega) w u hd
          · have hrev := walkM_pow_rev G (k - 1) u w
            change _ * P (k - 1) u w = _ * P (k - 1) w u at hrev
            rw [hu, mul_zero] at hrev
            exact (mul_eq_zero.mp hrev.symm).resolve_left (by exact_mod_cast hd)
        change _ * P (k - 1) w u * _ = 0
        simp [hw]
      · by_cases hv : P k v w = 0
        · change _ * P k v w * _ * _ = 0
          simp [hv]
        · simp [bad, hu, hv]
    have htnn : ∀ y ∈ (Finset.univ : Finset X), 0 ≤ term y := fun y _ =>
      mul_nonneg (hcw_nn y) (by dsimp [bad]; split_ifs <;> norm_num)
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg htnn).mp hzero x (Finset.mem_univ x)
    dsimp only [term, bad] at hx0
    constructor
    · intro hA0
      have : A x = 0 ∨ B x = 0 := Or.inl hA0
      rw [if_pos this, mul_one] at hx0
      exact hx hx0
    · intro hB0
      have : A x = 0 ∨ B x = 0 := Or.inr hB0
      rw [if_pos this, mul_one] at hx0
      exact hx hx0
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset X)
    (fun x _ => hf x) (fun x _ => hg x) (r := T) (by
      intro x _
      by_cases h : cycW M x = 0
      · simp [T, h]
      · obtain ⟨h1, h2⟩ := hsupp x h
        apply le_of_eq
        field_simp [h1, h2])
  have hratio : ∀ {U V : ℝ}, 0 ≤ U → 0 ≤ V → V * (U / V) ≤ U := by
    intro U V hU _
    by_cases hV : V = 0
    · simp [hV, hU]
    · exact le_of_eq (by field_simp)
  have hfirst : ∑ x, T x * (A x / B x) ≤ trace (P (2 * (k - 1))) := by
    have h1 : ∑ x, T x * (A x / B x) ≤ ∑ x, cycW M x * (A x / B x) := by
      refine Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (by dsimp [T]; split_ifs; exact le_rfl; exact hcw_nn x)
          (div_nonneg (hA x) (hB x))
    refine h1.trans ?_
    rw [cyc_triple M k hk (fun u v w => P (k - 1) u w / P k v w), two_mul]
    simp only [P, pow_add, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro w _
    calc _ ≤ ∑ v, M u v * (P (k - 1) u w * P (k - 1) w u) := by
          apply Finset.sum_le_sum; intro v _
          have hh := mul_le_mul_of_nonneg_left
            (hratio (walkM_pow_nonneg G (k - 1) u w) (walkM_pow_nonneg G k v w))
            (mul_nonneg (walkM_nonneg G u v) (walkM_pow_nonneg G (k - 1) w u))
          dsimp [M, P] at *
          linarith only [hh]
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left
            (mul_nonneg (walkM_pow_nonneg G _ _ _) (walkM_pow_nonneg G _ _ _))
            (walkM_row_le_one G u)
  have hmass : ∀ (v e w : W),
      ∑ u, (if r u e then M u v * P (k - 1) w u / P (k - 1) u w else 0) ≤
        α * (G.degree v : ℝ) / (G.degree w : ℝ) := by
    intro v e w
    calc _ ≤ ∑ u, (if G.Adj v u ∧ r e u then (1 : ℝ) else 0) / (G.degree w : ℝ) := by
          apply Finset.sum_le_sum; intro u _
          by_cases hre : r u e
          · rw [if_pos hre]
            by_cases huv : G.Adj u v
            · rw [if_pos ⟨huv.symm, hr _ _ hre⟩]
              dsimp only [M, P]
              rw [walkM_apply, if_pos huv]
              by_cases hw : G.degree w = 0
              · rw [walkM_iso G (k - 1) (by omega) w u hw]; simp
              by_cases hp : (walkM G ^ (k - 1)) u w = 0
              · simp [hp]
              have hu' : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast huv.degree_pos_left.ne'
              have hw' : (G.degree w : ℝ) ≠ 0 := by exact_mod_cast hw
              apply le_of_eq
              field_simp [hu', hw', hp]
              have hrev := walkM_pow_rev G (k - 1) u w
              linarith [mul_comm (G.degree w : ℝ) ((walkM G ^ (k - 1)) w u), hrev]
            · have hvu : ¬ G.Adj v u := fun h => huv h.symm
              simp [M, walkM_apply, huv, hvu]
          · simp only [if_neg hre]; positivity
      _ = (((G.neighborFinset v).filter (fun u => r e u)).card : ℝ) / (G.degree w : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_boole]
          congr 1; norm_cast; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      _ ≤ _ := div_le_div_of_nonneg_right (by simpa using hrel e v) (by positivity)
  have hupper1 : ∀ j : ℕ, (hj : 1 ≤ j) → (hjk : j ≤ k) →
      ∑ x : X, cycW M x * (if r (a x) (x ⟨j, by omega⟩) then B x / A x else 0) ≤
        α * trace (P (2 * k)) := by
    intro j hj hjk
    let D : W → ℝ := fun u => (G.degree u : ℝ)
    rw [cyc_split M k j hk hj hjk (fun u v e w => if r u e then P k v w / P (k - 1) u w else 0),
      two_mul]
    simp only [P, pow_add, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro v _
    let f := fun u e w : W => M u v * P (j - 1) v e * P (k + 1 - j) e w *
      P (k - 1) w u * (if r u e then P k v w / P (k - 1) u w else 0)
    change (∑ u, ∑ e, ∑ w, f u e w) ≤ _
    have hperm : (∑ u, ∑ e, ∑ w, f u e w) = ∑ w, ∑ e, ∑ u, f u e w :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
    rw [hperm]
    apply Finset.sum_le_sum; intro w _
    have hrev_w : D v * P k v w / D w ≤ P k w v := by
      by_cases hdw : D w = 0
      · simpa [hdw] using walkM_pow_nonneg G k w v
      · apply le_of_eq
        apply (div_eq_iff hdw).mpr
        simpa [D, P, M, mul_comm] using walkM_pow_rev G k v w
    calc _ ≤ ∑ e, (α * D v / D w) * (P (j - 1) v e * P (k + 1 - j) e w * P k v w) := by
          apply Finset.sum_le_sum; intro e _
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hmass v e w)
            (mul_nonneg (mul_nonneg (walkM_pow_nonneg G _ _ _) (walkM_pow_nonneg G _ _ _))
              (walkM_pow_nonneg G _ _ _)))
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          dsimp [f, P, M]
          by_cases hre : r u e <;> simp [hre]
          ring
      _ = α * P k v w * (D v * P k v w / D w) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          have hp : (∑ e, P (j - 1) v e * P (k + 1 - j) e w) = P k v w := by
            change ((M ^ (j - 1)) * (M ^ (k + 1 - j))) v w = _
            rw [← pow_add, show j - 1 + (k + 1 - j) = k by omega]
          rw [hp]; ring
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hrev_w (mul_nonneg hα (walkM_pow_nonneg G _ _ _))
  let idx : Fin k → Fin (2 * k) := fun p => ⟨p.val + 1, by omega⟩
  let term := fun (x : X) (p : Fin k) =>
    cycW M x * (if r (a x) (x (idx p)) then B x / A x else 0)
  have hterm : ∀ x p, 0 ≤ term x p := fun x p =>
    mul_nonneg (hcw_nn x) (by split_ifs; exact div_nonneg (hB x) (hA x); exact le_rfl)
  have hsecond : ∑ x, T x * (B x / A x) ≤ (k : ℝ) * (α * trace (P (2 * k))) := by
    calc _ ≤ ∑ x, ∑ p, term x p := by
          apply Finset.sum_le_sum; intro x _
          by_cases hx : hit x
          · obtain ⟨j, hj1, hjk, hrj⟩ := hx
            let p : Fin k := ⟨j.val - 1, by omega⟩
            have he : idx p = j := Fin.ext (by dsimp [idx, p]; omega)
            calc _ = term x p := by
                  have hx' : hit x := ⟨j, hj1, hjk, hrj⟩
                  simp only [T, term, if_pos hx', he, if_pos hrj]
              _ ≤ _ := Finset.single_le_sum (fun q _ => hterm x q) (Finset.mem_univ p)
          · simpa [T, hx] using Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hterm x p
      _ = ∑ p, ∑ x, term x p := Finset.sum_comm
      _ ≤ ∑ _p : Fin k, α * trace (P (2 * k)) :=
          Finset.sum_le_sum fun p _ => hupper1 (p.val + 1) (by omega) (by omega)
      _ = _ := by simp [nsmul_eq_mul]
  apply Real.le_sqrt_of_sq_le
  change (∑ x, T x) ^ 2 ≤ _
  calc _ ≤ _ := cs
    _ ≤ _ := mul_le_mul hfirst hsecond (Finset.sum_nonneg fun x _ => hg x)
        (le_trans (Finset.sum_nonneg fun x _ => hf x) hfirst)
    _ = _ := by dsimp [P, M]; ring

private lemma bad_le_rot {W : Type} [Fintype W] (M : Matrix W W ℝ) (hM : ∀ u v, 0 ≤ M u v)
    (r : W → W → Prop) [DecidableRel r] (hr : ∀ u w, r u w → r w u) (k : ℕ) (hk : 2 ≤ k) :
    ∑ x : Fin (2 * k) → W,
        (if ∃ i j : Fin (2 * k), i ≠ j ∧ r (x i) (x j) then cycW M x else 0) ≤
      2 * (k : ℝ) * ∑ x : Fin (2 * k) → W,
        (if ∃ j : Fin (2 * k), 1 ≤ j.val ∧ j.val ≤ k ∧ r (x ⟨0, by omega⟩) (x j)
          then cycW M x else 0) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  let I := Fin (2 * k)
  let rot : I → (I → W) → (I → W) := fun s x i => x (i + s)
  let good : (I → W) → Prop := fun x => ∃ j : I, 1 ≤ j.val ∧ j.val ≤ k ∧ r (x 0) (x j)
  let B : (I → W) → ℝ := fun x => if good x then cycW M x else 0
  have hcyc_nn : ∀ x : I → W, 0 ≤ cycW M x := fun x => Finset.prod_nonneg fun _ _ => hM _ _
  have hB_nn : ∀ x : I → W, 0 ≤ B x := fun x => by dsimp [B]; split_ifs; exact hcyc_nn x; exact le_rfl
  let δ : I := ⟨1, by omega⟩
  have hcyc_rot : ∀ s x, cycW M (rot s x) = cycW M x := by
    intro s x
    change (∏ i : I, M (x (i + s)) (x ((i + δ) + s))) = ∏ i : I, M (x i) (x (i + δ))
    simp_rw [add_right_comm _ δ s]
    exact Equiv.prod_comp (Equiv.addRight s) (fun i : I => M (x i) (x (i + δ)))
  have hreindex : ∀ s : I, ∑ x : I → W, B (rot s x) = ∑ x : I → W, B x := fun s =>
    Equiv.sum_comp ((Equiv.addRight s).symm.arrowCongr (Equiv.refl W)) B
  have hordered : ∀ (x : I → W) (i j : I), i.val < j.val → r (x i) (x j) →
      ∃ s : I, good (rot s x) := by
    intro x i j hlt hij
    by_cases h : j.val - i.val ≤ k
    · let t : I := ⟨j.val - i.val, by have := j.isLt; omega⟩
      have ht : t + i = j := by
        apply Fin.ext
        rw [Fin.val_add_eq_ite]; dsimp [t]; split_ifs <;> have := j.isLt <;> omega
      exact ⟨i, t, by dsimp [t]; omega, h, by simpa [rot, ht] using hij⟩
    · let t : I := ⟨2 * k - j.val + i.val, by have := j.isLt; omega⟩
      have ht : t + j = i := by
        apply Fin.ext
        rw [Fin.val_add_eq_ite]; dsimp [t]; split_ifs <;> have := j.isLt <;> omega
      exact ⟨j, t, by dsimp [t]; have := j.isLt; omega, by dsimp [t]; omega,
        by simpa [rot, ht] using hr _ _ hij⟩
  calc _ ≤ ∑ x : I → W, ∑ s : I, B (rot s x) := by
        apply Finset.sum_le_sum; intro x _
        split_ifs with hx
        · obtain ⟨i, j, hne, hij⟩ := hx
          have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
          obtain ⟨s, hs⟩ := (lt_or_gt_of_ne hval).elim
            (fun h => hordered x i j h hij) (fun h => hordered x j i h (hr _ _ hij))
          calc cycW M x = B (rot s x) := by simp [B, hs, hcyc_rot]
            _ ≤ _ := Finset.single_le_sum (fun z _ => hB_nn (rot z x)) (Finset.mem_univ s)
        · exact Finset.sum_nonneg fun _ _ => hB_nn _
    _ = ∑ s : I, ∑ x : I → W, B (rot s x) := Finset.sum_comm
    _ = _ := by
          simp_rw [hreindex]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          congr 1

private lemma exists_conflict_free_cycle {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (r : W → W → Prop) [DecidableRel r] (hr : ∀ u w, r u w → r w u)
    (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 ≤ α)
    (hG : G.edgeFinset.Nonempty)
    (hrel : ∀ u v, ((G.neighborFinset v).filter (fun w => r u w)).card ≤ α * (G.degree v : ℝ))
    (hsmall : 4 * (k : ℝ) ^ 3 * α * (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) < 1) :
    ∃ x : Fin (2 * k) → W,
      (∀ i, G.Adj (x i) (x ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∧
      ∀ i j, i ≠ j → ¬ r (x i) (x j) := by
  let M := walkM G
  let bad := fun x : Fin (2 * k) → W => ∃ i j, i ≠ j ∧ r (x i) (x j)
  have ht : 1 ≤ trace (M ^ (2 * k)) := one_le_trace_walkM G hG k
  have hp : trace (M ^ (2 * (k - 1))) ≤
      (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) * trace (M ^ (2 * k)) ^ (1 - 1 / (k : ℝ)) :=
    trace_walkM_interp G hG k (by omega)
  have htot : ∑ x : Fin (2 * k) → W, cycW M x = trace (M ^ (2 * k)) := by
    calc _ = trace (M * (M ^ (1 - 1 : ℕ) * (M ^ (k + 1 - 1) * M ^ (k - 1)))) := by
          simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
            mul_one, mul_assoc] using cyc_split M k 1 hk le_rfl (by omega) (fun _ _ _ _ => 1)
      _ = _ := by
          simp only [← pow_add, ← pow_succ']
          congr 2; omega
  have hstrict :
      2 * (k : ℝ) * Real.sqrt ((k : ℝ) * α * trace (M ^ (2 * (k - 1))) * trace (M ^ (2 * k))) <
        trace (M ^ (2 * k)) := by
    set t := trace (M ^ (2 * k))
    set p := trace (M ^ (2 * (k - 1)))
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h2k : (0 : ℝ) < 2 * k := by positivity
    have hNnn : (0 : ℝ) ≤ (Fintype.card W : ℝ) := by positivity
    have hp' : p ≤ (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) * t := by
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNnn _))
      calc t ^ (1 - 1 / (k : ℝ)) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht (sub_le_self 1 (by positivity))
        _ = t := Real.rpow_one t
    rw [mul_comm (2 * (k : ℝ)), ← lt_div_iff₀ h2k, Real.sqrt_lt' (div_pos htpos h2k), div_pow,
      lt_div_iff₀ (sq_pos_of_pos h2k)]
    calc (k : ℝ) * α * p * t * (2 * (k : ℝ)) ^ 2
        ≤ (k : ℝ) * α * ((Fintype.card W : ℝ) ^ (1 / (k : ℝ)) * t) * t * (2 * (k : ℝ)) ^ 2 := by
          gcongr
      _ = (4 * (k : ℝ) ^ 3 * α * (Fintype.card W : ℝ) ^ (1 / (k : ℝ))) * t ^ 2 := by ring
      _ < 1 * t ^ 2 := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos htpos)
      _ = t ^ 2 := one_mul _
  have hbad : (∑ x : Fin (2 * k) → W, if bad x then cycW M x else 0) < trace (M ^ (2 * k)) :=
    (bad_le_rot M (walkM_nonneg G) r hr k hk).trans_lt
      ((mul_le_mul_of_nonneg_left (conflict_bound_pos0 G r hr α hα hrel k hk) (by positivity)).trans_lt
        hstrict)
  obtain ⟨x, hx, hnb⟩ : ∃ x : Fin (2 * k) → W, cycW M x ≠ 0 ∧ ¬ bad x := by
    by_contra hall
    apply not_le_of_gt hbad
    rw [← htot]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hb
    · exact le_rfl
    · by_cases hw : cycW M x = 0
      · rw [hw]
      · exact (hall ⟨x, hw, hb⟩).elim
  refine ⟨x, ?_, fun i j hij hr' => hnb ⟨i, j, hij, hr'⟩⟩
  intro i
  by_contra hadj
  apply hx
  unfold cycW
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, walkM_apply, hadj])

/- ============================================================================
   SECTION 5: K_{t,t}-Auxiliary Graph Assembly and Main Theorem
   ============================================================================ -/

private def commonNbrs {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : {S : Finset (Fin n) // S.card = t}) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => ∀ a ∈ A.1, G.Adj a v)

private def auxGraph {n t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) :
    SimpleGraph {S : Finset (Fin n) // S.card = t} where
  Adj A B := ∀ a ∈ A.1, ∀ b ∈ B.1, G.Adj a b
  symm := ⟨fun _ _ h b hb a ha => (h a ha b hb).symm⟩
  loopless := ⟨fun A h => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [A.2]; omega)
    exact G.ne_of_adj (h a ha a ha) rfl⟩

private lemma card_kSet (n t : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = t} = Nat.choose n t := by
  calc Fintype.card {S : Finset (Fin n) // S.card = t}
      = Fintype.card ((Finset.univ : Finset (Fin n)).powersetCard t) := by
        refine Fintype.card_congr
          { toFun := fun ⟨A, hA⟩ => ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
            invFun := fun ⟨A, hA⟩ => ⟨A, (Finset.mem_powersetCard.mp hA).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
    _ = ((Finset.univ : Finset (Fin n)).powersetCard t).card := Fintype.card_coe _
    _ = Nat.choose n t := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma aux_double_count {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ A : {S : Finset (Fin n) // S.card = t}, (commonNbrs G A).card =
      ∑ v : Fin n, Nat.choose (G.degree v) t := by
  have h1 : ∑ A : {S : Finset (Fin n) // S.card = t}, (commonNbrs G A).card =
      ((Finset.univ : Finset {S : Finset (Fin n) // S.card = t}).sigma
        (fun A => commonNbrs G A)).card := by
    rw [Finset.card_sigma]
  have h2 : ∑ v : Fin n, Nat.choose (G.degree v) t =
      ((Finset.univ : Finset (Fin n)).sigma (fun v => (G.neighborFinset v).powersetCard t)).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  rw [h1, h2]
  refine Finset.card_bij (fun p _ => ⟨p.2, p.1.1⟩) ?_ ?_ ?_
  · intro ⟨A, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, commonNbrs, Finset.mem_filter,
      Finset.mem_powersetCard] at hp ⊢
    refine ⟨fun a ha => (G.mem_neighborFinset _ _).mpr (hp a ha).symm, A.2⟩
  · intro ⟨A₁, v₁⟩ _ ⟨A₂, v₂⟩ _ heq
    have hv : v₁ = v₂ := congrArg Sigma.fst heq
    subst hv
    have hA : A₁.1 = A₂.1 := by simpa using heq
    exact Sigma.ext (Subtype.ext hA) (heq_of_eq rfl)
  · intro ⟨v, S⟩ hS
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hS
    refine ⟨⟨⟨S, hS.2⟩, v⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, commonNbrs, Finset.mem_filter]
    intro a ha
    exact ((G.mem_neighborFinset _ _).mp (hS.1 ha)).symm

private lemma auxGraph_degree {n t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel (auxGraph ht G).Adj] (A : {S : Finset (Fin n) // S.card = t}) :
    (auxGraph ht G).degree A = Nat.choose (commonNbrs G A).card t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_powersetCard t (commonNbrs G A)]
  refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
  · intro B hB
    rw [SimpleGraph.mem_neighborFinset] at hB
    simp only [Finset.mem_powersetCard]
    refine ⟨fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => hB a ha b hb⟩, B.2⟩
  · intro B₁ _ B₂ _ h; exact Subtype.ext h
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    refine ⟨⟨S, hS.2⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    intro a ha b hb
    exact (Finset.mem_filter.mp (hS.1 hb)).2 a ha

private def prunedGraph {W : Type} (H : SimpleGraph W) (Z : Finset W) : SimpleGraph W where
  Adj A B := A ∉ Z ∧ B ∉ Z ∧ H.Adj A B
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h3⟩ => H.ne_of_adj h3 rfl⟩

private lemma aux_conflict_bound {n t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Z : Finset {S : Finset (Fin n) // S.card = t})
    (s₀ : ℕ) (hs₀_pos : 0 < s₀)
    [DecidableRel (auxGraph (by omega : 1 ≤ t) G).Adj]
    [DecidableRel (prunedGraph (auxGraph (by omega : 1 ≤ t) G) Z).Adj]
    (hZlow : ∀ A, A ∉ Z → s₀ ≤ (commonNbrs G A).card)
    (hZdeg : ∀ A, A ∉ Z → (auxGraph (by omega : 1 ≤ t) G).degree A ≤
      3 * (((auxGraph (by omega : 1 ≤ t) G).neighborFinset A).filter (fun B => B ∉ Z)).card)
    (U A : {S : Finset (Fin n) // S.card = t}) :
    ((((prunedGraph (auxGraph (by omega : 1 ≤ t) G) Z).neighborFinset A).filter
        (fun B => ¬ Disjoint U.1 B.1)).card : ℝ) ≤
      (3 * (t : ℝ) ^ 2 / (s₀ : ℝ)) * ((prunedGraph (auxGraph (by omega : 1 ≤ t) G) Z).degree A : ℝ) := by
  let Haux := auxGraph (by omega : 1 ≤ t) G
  let H' := prunedGraph Haux Z
  by_cases hAZ : A ∈ Z
  · have hemp : (H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB
      exact absurd hAZ ((H'.mem_neighborFinset _ _).mp hB).1
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hsA_ge : s₀ ≤ (commonNbrs G A).card := hZlow A hAZ
    have hH'deg : Haux.degree A ≤ 3 * H'.degree A := by
      have h1 := hZdeg A hAZ
      have heq : (Haux.neighborFinset A).filter (fun B => B ∉ Z) = H'.neighborFinset A := by
        ext B
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hAZ, h2, h1⟩, fun ⟨_, h2, h3⟩ => ⟨h3, h2⟩⟩
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree] at h1
      exact h1
    have hconf_nat : ((H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1)).card ≤
        t * Nat.choose ((commonNbrs G A).card - 1) (t - 1) := by
      let Uc : Finset (Fin n) := U.1 ∩ commonNbrs G A
      let badSets : Finset (Finset (Fin n)) :=
        Uc.biUnion (fun u => ((commonNbrs G A).erase u).powersetCard (t - 1) |>.image (insert u))
      have hle1 : ((H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1)).card ≤
          badSets.card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro B hB
        simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hB
        have hAB : ∀ a ∈ A.1, ∀ b ∈ B.1, G.Adj a b := hB.1.2.2
        obtain ⟨u, huU, huB⟩ : ∃ u ∈ U.1, u ∈ B.1 := by
          by_contra hno
          apply hB.2
          rw [Finset.disjoint_left]
          intro u huU huB; exact hno ⟨u, huU, huB⟩
        have huC : u ∈ commonNbrs G A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => hAB a ha u huB⟩
        refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huU, huC⟩,
          Finset.mem_image.mpr ⟨B.1.erase u, ?_, Finset.insert_erase huB⟩⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem huB, B.2]⟩
        intro b hb
        have hbB := Finset.mem_of_mem_erase hb
        have hbu := (Finset.mem_erase.mp hb).1
        exact Finset.mem_erase.mpr ⟨hbu, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun a ha => hAB a ha b hbB⟩⟩
      have hle2 : badSets.card ≤ ∑ _u ∈ Uc, Nat.choose ((commonNbrs G A).card - 1) (t - 1) := by
        calc badSets.card
            ≤ ∑ u ∈ Uc, (((commonNbrs G A).erase u).powersetCard (t - 1) |>.image (insert u)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ u ∈ Uc, (((commonNbrs G A).erase u).powersetCard (t - 1)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ u ∈ Uc, Nat.choose ((commonNbrs G A).erase u).card (t - 1) :=
              Finset.sum_congr rfl fun _ _ => Finset.card_powersetCard _ _
          _ = ∑ _u ∈ Uc, Nat.choose ((commonNbrs G A).card - 1) (t - 1) :=
              Finset.sum_congr rfl fun u hu => by
                rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hu).2]
      have hUc_le : Uc.card ≤ t := by
        calc Uc.card ≤ U.1.card := Finset.card_le_card Finset.inter_subset_left
          _ = t := U.2
      calc ((H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1)).card
          ≤ badSets.card := hle1
        _ ≤ ∑ _u ∈ Uc, Nat.choose ((commonNbrs G A).card - 1) (t - 1) := hle2
        _ = Uc.card * Nat.choose ((commonNbrs G A).card - 1) (t - 1) := by simp
        _ ≤ t * Nat.choose ((commonNbrs G A).card - 1) (t - 1) := Nat.mul_le_mul_right _ hUc_le
    have hmul_id : (commonNbrs G A).card * Nat.choose ((commonNbrs G A).card - 1) (t - 1) =
        t * Nat.choose (commonNbrs G A).card t := by
      have h1 : (commonNbrs G A).card = ((commonNbrs G A).card - 1) + 1 := by omega
      have h2 : t = (t - 1) + 1 := by omega
      have hid := Nat.add_one_mul_choose_eq ((commonNbrs G A).card - 1) (t - 1)
      rw [← h1, ← h2] at hid
      linarith
    have hHaux_deg_eq : Haux.degree A = Nat.choose (commonNbrs G A).card t :=
      auxGraph_degree _ G A
    have hnat_bound : s₀ * ((H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1)).card ≤
        3 * t ^ 2 * H'.degree A := by
      calc s₀ * ((H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1)).card
          ≤ (commonNbrs G A).card * (t * Nat.choose ((commonNbrs G A).card - 1) (t - 1)) :=
            Nat.mul_le_mul hsA_ge hconf_nat
        _ = t * ((commonNbrs G A).card * Nat.choose ((commonNbrs G A).card - 1) (t - 1)) := by ring
        _ = t * (t * Nat.choose (commonNbrs G A).card t) := by rw [hmul_id]
        _ = t ^ 2 * Haux.degree A := by rw [hHaux_deg_eq]; ring
        _ ≤ t ^ 2 * (3 * H'.degree A) := Nat.mul_le_mul_left _ hH'deg
        _ = 3 * t ^ 2 * H'.degree A := by ring
    have hreal_bound : (s₀ : ℝ) *
        (((H'.neighborFinset A).filter (fun B => ¬ Disjoint U.1 B.1)).card : ℝ) ≤
        3 * (t : ℝ) ^ 2 * (H'.degree A : ℝ) := by exact_mod_cast hnat_bound
    have hs₀' : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hs₀', mul_comm]
    exact hreal_bound

private lemma blowupCycle_contained_of_bounds {n t k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hn : t + 1 ≤ n) {ε₀ : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hbig1 : 4 * (t : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (t : ℝ) + ε₀))
    (hbig2 : max (4 * (t : ℝ) * ((4 : ℝ) ^ t * (t.factorial : ℝ)))
      (2 * (16 * (t.factorial : ℝ) * ((4 : ℝ) ^ t * (t.factorial : ℝ)))) ≤
      (n : ℝ) ^ ((t : ℝ) * ε₀))
    (hbig3 : 12 * (k : ℝ) ^ 3 * (t : ℝ) ^ 2 *
      (16 * (t.factorial : ℝ) * ((4 : ℝ) ^ t * (t.factorial : ℝ))) <
      (n : ℝ) ^ ((t : ℝ) * ε₀ - (t : ℝ) / (k : ℝ)))
    (hedge : (n : ℝ) ^ (2 - 1 / (t : ℝ) + ε₀) ≤ (G.edgeFinset.card : ℝ)) :
    blowupCycle k t ⊑ G := by
  classical
  let c₁ : ℝ := (4 : ℝ) ^ t * (t.factorial : ℝ)
  have hc₁ : 0 < c₁ := by positivity
  let c₂ : ℝ := 16 * (t.factorial : ℝ) * c₁
  have hc₂ : 0 < c₂ := by positivity
  let δ : ℝ := (t : ℝ) * ε₀ - (t : ℝ) / (k : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let W := {S : Finset (Fin n) // S.card = t}
  have hWcard : Fintype.card W = Nat.choose n t := card_kSet n t
  have hWpos : 0 < Fintype.card W := by rw [hWcard]; exact Nat.choose_pos (by omega)
  have hWne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp (by simpa using hWpos)
  let s : W → ℕ := fun A => (commonNbrs G A).card
  let μ₁ : ℝ := (n : ℝ) ^ (1 - 1 / (t : ℝ) + ε₀)
  have hsum_deg : ((Finset.univ : Finset (Fin n)).card : ℝ) * μ₁ ≤
      ∑ v : Fin n, (G.degree v : ℝ) := by
    have htwice : ∑ v : Fin n, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [htwice, Finset.card_univ, Fintype.card_fin]
    have hmul : (n : ℝ) * μ₁ = (n : ℝ) ^ (2 - 1 / (t : ℝ) + ε₀) := by
      dsimp only [μ₁]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]
      congr 1; ring
    rw [hmul]
    linarith [Real.rpow_nonneg hnpos.le (2 - 1 / (t : ℝ) + ε₀)]
  have hsum_s_ge : (n : ℝ) ^ ((t : ℝ) + (t : ℝ) * ε₀) / c₁ ≤ ∑ A : W, (s A : ℝ) := by
    have h1 := sum_choose_ge_of_sum_ge (Finset.univ : Finset (Fin n))
      (Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega))
      (fun v => G.degree v) t (by omega) μ₁ hbig1 hsum_deg
    have hcast : ∑ A : W, (s A : ℝ) = ∑ v : Fin n, (Nat.choose (G.degree v) t : ℝ) := by
      exact_mod_cast aux_double_count (t := t) G
    rw [hcast]
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [μ₁, c₁]
    congr 1
    symm
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - 1 / (t : ℝ) + ε₀)), ← Real.rpow_mul hnpos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnpos]
    congr 1
    have htne : (t : ℝ) ≠ 0 := by positivity
    field_simp [htne]
    ring
  let μ₂ : ℝ := (n : ℝ) ^ ((t : ℝ) * ε₀) / c₁
  have hWle : (Fintype.card W : ℝ) ≤ (n : ℝ) ^ t := by
    rw [hWcard]; exact_mod_cast Nat.choose_le_pow n t
  have hW_μ₂ : ((Finset.univ : Finset W).card : ℝ) * μ₂ ≤ ∑ A : W, (s A : ℝ) := by
    rw [Finset.card_univ]
    refine le_trans ?_ hsum_s_ge
    dsimp only [μ₂]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hc₁.le
    calc (Fintype.card W : ℝ) * (n : ℝ) ^ ((t : ℝ) * ε₀)
        ≤ (n : ℝ) ^ t * (n : ℝ) ^ ((t : ℝ) * ε₀) :=
          mul_le_mul_of_nonneg_right hWle (Real.rpow_nonneg hnpos.le _)
      _ = (n : ℝ) ^ ((t : ℝ) + (t : ℝ) * ε₀) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
  let Haux : SimpleGraph W := auxGraph (by omega) G
  have hHaux_deg : ∀ A : W, Haux.degree A = Nat.choose (s A) t := fun A =>
    auxGraph_degree (by omega) G A
  have hμ₂_ge : (4 * t : ℝ) ≤ μ₂ := by
    dsimp only [μ₂]
    rw [le_div_iff₀ hc₁]
    exact le_trans (le_max_left _ _) hbig2
  have hsum_Haux : (Fintype.card W : ℝ) * μ₂ ^ t / c₁ ≤ ∑ A : W, (Haux.degree A : ℝ) := by
    have h1 := sum_choose_ge_of_sum_ge (Finset.univ : Finset W) hWne s t (by omega) μ₂ hμ₂_ge hW_μ₂
    rw [Finset.card_univ] at h1
    simpa only [hHaux_deg] using h1
  let s₀ : ℕ := Nat.floor (μ₂ / (8 * (t.factorial : ℝ)))
  let Z₀ : Finset W := Finset.univ.filter (fun A => s A < s₀)
  have hs₀_le : (s₀ : ℝ) ≤ μ₂ / (8 * (t.factorial : ℝ)) :=
    Nat.floor_le (by dsimp [μ₂]; positivity)
  have hμ₂_div_ge2 : (2 : ℝ) ≤ μ₂ / (8 * (t.factorial : ℝ)) := by
    have h1 : 2 * c₂ ≤ (n : ℝ) ^ ((t : ℝ) * ε₀) := le_trans (le_max_right _ _) hbig2
    dsimp only [μ₂, c₂] at *
    rw [le_div_iff₀ (by positivity), div_eq_mul_inv, ← mul_assoc, le_mul_inv_iff₀ hc₁]
    linarith
  have hs₀_ge : (n : ℝ) ^ ((t : ℝ) * ε₀) / c₂ ≤ (s₀ : ℝ) := by
    have hfl : μ₂ / (8 * (t.factorial : ℝ)) - 1 < (s₀ : ℝ) := Nat.sub_one_lt_floor _
    have heq2 : μ₂ / (16 * (t.factorial : ℝ)) = (μ₂ / (8 * (t.factorial : ℝ))) / 2 := by ring
    have hhalf : μ₂ / (16 * (t.factorial : ℝ)) ≤ (s₀ : ℝ) := by linarith
    have heq : μ₂ / (16 * (t.factorial : ℝ)) = (n : ℝ) ^ ((t : ℝ) * ε₀) / c₂ := by
      dsimp only [μ₂, c₂]; ring
    linarith
  have hs₀_pos : 0 < s₀ := by
    have : (1 : ℝ) ≤ (s₀ : ℝ) := by linarith [Nat.sub_one_lt_floor (μ₂ / (8 * (t.factorial : ℝ)))]
    exact_mod_cast (lt_of_lt_of_le zero_lt_one this)
  have hZ₀_small : 4 * (∑ A ∈ Z₀, Haux.degree A) < ∑ A : W, Haux.degree A := by
    suffices hreal : 4 * (∑ A ∈ Z₀, (Haux.degree A : ℝ)) < ∑ A : W, (Haux.degree A : ℝ) by
      exact_mod_cast hreal
    have hupper : 4 * (∑ A ∈ Z₀, (Haux.degree A : ℝ)) ≤
        4 * (Fintype.card W : ℝ) * (μ₂ / (8 * (t.factorial : ℝ))) ^ t := by
      have hterm : ∀ A ∈ Z₀, (Haux.degree A : ℝ) ≤ (μ₂ / (8 * (t.factorial : ℝ))) ^ t := by
        intro A hA
        have hsA : s A < s₀ := (Finset.mem_filter.mp hA).2
        have hch : (Haux.degree A : ℝ) ≤ (s A : ℝ) ^ t := by
          rw [hHaux_deg]; exact_mod_cast Nat.choose_le_pow (s A) t
        have hsA' : (s A : ℝ) ≤ μ₂ / (8 * (t.factorial : ℝ)) :=
          (show (s A : ℝ) ≤ (s₀ : ℝ) by exact_mod_cast le_of_lt hsA).trans hs₀_le
        exact hch.trans (pow_le_pow_left₀ (by positivity) hsA' t)
      calc 4 * (∑ A ∈ Z₀, (Haux.degree A : ℝ))
          ≤ 4 * (∑ _A ∈ Z₀, (μ₂ / (8 * (t.factorial : ℝ))) ^ t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
        _ = 4 * (Z₀.card : ℝ) * (μ₂ / (8 * (t.factorial : ℝ))) ^ t := by simp [mul_assoc]
        _ ≤ 4 * (Fintype.card W : ℝ) * (μ₂ / (8 * (t.factorial : ℝ))) ^ t := by
            have hle : (Z₀.card : ℝ) ≤ (Fintype.card W : ℝ) := by
              rw [← Finset.card_univ]; exact_mod_cast Finset.card_le_card (Finset.subset_univ _)
            gcongr
    refine hupper.trans_lt (lt_of_lt_of_le ?_ hsum_Haux)
    have hWpos' : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast hWpos
    have hμ₂_pos : (0 : ℝ) < μ₂ := by dsimp [μ₂]; positivity
    have hfac_lt : (4 : ℝ) * c₁ < (8 : ℝ) ^ t * ((t.factorial : ℝ)) ^ t := by
      have h4_le : (4 : ℝ) * (4 : ℝ) ^ t ≤ (8 : ℝ) ^ t := by
        have h1 : 4 * 4 ^ t ≤ 8 ^ t := by
          calc 4 * 4 ^ t = 2 ^ 2 * 4 ^ t := by norm_num
            _ ≤ 2 ^ t * 4 ^ t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) ht)
            _ = 8 ^ t := by rw [← Nat.mul_pow]
        exact_mod_cast h1
      have htf_ge2 : (2 : ℝ) ≤ (t.factorial : ℝ) := by
        have : 2 ≤ t.factorial := by
          calc 2 = Nat.factorial 2 := rfl
            _ ≤ t.factorial := Nat.factorial_le ht
        exact_mod_cast this
      have htf_lt : (t.factorial : ℝ) < ((t.factorial : ℝ)) ^ t := by
        calc (t.factorial : ℝ) = (t.factorial : ℝ) ^ 1 := (pow_one _).symm
          _ < (t.factorial : ℝ) ^ t := pow_lt_pow_right₀ (by linarith) (by omega)
      dsimp only [c₁]
      nlinarith [show (0 : ℝ) < (4 : ℝ) ^ t by positivity]
    rw [div_pow, mul_pow]
    have hlhs : 4 * (Fintype.card W : ℝ) * (μ₂ ^ t / ((8 : ℝ) ^ t * (t.factorial : ℝ) ^ t)) =
        (Fintype.card W : ℝ) * μ₂ ^ t * (4 / ((8 : ℝ) ^ t * (t.factorial : ℝ) ^ t)) := by ring
    have hrhs : (Fintype.card W : ℝ) * μ₂ ^ t / c₁ =
        (Fintype.card W : ℝ) * μ₂ ^ t * (1 / c₁) := by ring
    rw [hlhs, hrhs]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) hc₁]
    linarith
  obtain ⟨Z, hZ₀Z, ⟨u₀, v₀, hu₀Z, hv₀Z, huv₀⟩, hZdeg⟩ := potential_prune Haux Z₀ hZ₀_small
  let H' : SimpleGraph W := prunedGraph Haux Z
  have hH'ne : H'.edgeFinset.Nonempty :=
    ⟨s(u₀, v₀), SimpleGraph.mem_edgeFinset.mpr ⟨hu₀Z, hv₀Z, huv₀⟩⟩
  let rRel : W → W → Prop := fun A B => ¬ Disjoint A.1 B.1
  have hr_symm : ∀ A B, rRel A B → rRel B A := fun _ _ h hd => h hd.symm
  let α : ℝ := 3 * (t : ℝ) ^ 2 / (s₀ : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  have hZlow : ∀ A : W, A ∉ Z → s₀ ≤ (commonNbrs G A).card := fun A hAZ => by
    by_contra hlt
    exact hAZ (hZ₀Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩))
  have hrel : ∀ U A : W,
      (((H'.neighborFinset A).filter (fun B => rRel U B)).card : ℝ) ≤ α * (H'.degree A : ℝ) :=
    fun U A => aux_conflict_bound ht G Z s₀ hs₀_pos hZlow hZdeg U A
  have hsmall : 4 * (k : ℝ) ^ 3 * α * (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) < 1 := by
    have hW_rpow : (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) ^ ((t : ℝ) / (k : ℝ)) := by
      calc (Fintype.card W : ℝ) ^ (1 / (k : ℝ))
          ≤ ((n : ℝ) ^ t) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hWle (by positivity)
        _ = (n : ℝ) ^ ((t : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le, mul_one_div]
    have hα_le : α ≤ 3 * (t : ℝ) ^ 2 * c₂ / (n : ℝ) ^ ((t : ℝ) * ε₀) := by
      dsimp only [α]
      rw [div_le_iff₀ (by exact_mod_cast hs₀_pos), div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hnpos _)]
      have h1 := mul_le_mul_of_nonneg_left hs₀_ge (by positivity : (0 : ℝ) ≤ 3 * (t : ℝ) ^ 2 * c₂)
      have h2 : 3 * (t : ℝ) ^ 2 * c₂ * ((n : ℝ) ^ ((t : ℝ) * ε₀) / c₂) =
          3 * (t : ℝ) ^ 2 * (n : ℝ) ^ ((t : ℝ) * ε₀) := by field_simp [hc₂.ne']
      linarith
    have hprod_le : 4 * (k : ℝ) ^ 3 * α * (Fintype.card W : ℝ) ^ (1 / (k : ℝ)) ≤
        12 * (k : ℝ) ^ 3 * (t : ℝ) ^ 2 * c₂ / (n : ℝ) ^ δ := by
      calc 4 * (k : ℝ) ^ 3 * α * (Fintype.card W : ℝ) ^ (1 / (k : ℝ))
          ≤ 4 * (k : ℝ) ^ 3 * (3 * (t : ℝ) ^ 2 * c₂ / (n : ℝ) ^ ((t : ℝ) * ε₀)) *
              (n : ℝ) ^ ((t : ℝ) / (k : ℝ)) := by gcongr
        _ = 12 * (k : ℝ) ^ 3 * (t : ℝ) ^ 2 * c₂ *
              ((n : ℝ) ^ ((t : ℝ) / (k : ℝ)) / (n : ℝ) ^ ((t : ℝ) * ε₀)) := by ring
        _ = 12 * (k : ℝ) ^ 3 * (t : ℝ) ^ 2 * c₂ / (n : ℝ) ^ δ := by
            have hdiv : (n : ℝ) ^ ((t : ℝ) / (k : ℝ)) / (n : ℝ) ^ ((t : ℝ) * ε₀) =
                ((n : ℝ) ^ δ)⁻¹ := by
              rw [← Real.rpow_sub hnpos, ← Real.rpow_neg hnpos.le]
              congr 1; dsimp [δ]; ring
            rw [hdiv, div_eq_mul_inv]
    refine hprod_le.trans_lt ?_
    rw [div_lt_one (Real.rpow_pos_of_pos hnpos _)]
    exact hbig3
  obtain ⟨x, hx_adj, hx_disj⟩ :=
    exists_conflict_free_cycle H' rRel hr_symm k hk α hα_nn hH'ne hrel hsmall
  exact blowupCycle_isContained_of_cycle hk (by omega) G (fun i => (x i).1)
    (fun i => (x i).2)
    (fun i a ha b hb => (hx_adj i).2.2 a ha b hb)
    (fun i j hij => Classical.byContradiction (hx_disj i j hij))

private lemma blowupCycle_eventually_contained {t : ℕ} (ht : 2 ≤ t) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (k : ℕ) (hk : 2 ≤ k) (hkt : (t : ℝ) / (k : ℝ) < (t : ℝ) * ε₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (n : ℝ) ^ (2 - 1 / (t : ℝ) + ε₀) ≤ (G.edgeFinset.card : ℝ) →
        blowupCycle k t ⊑ G := by
  let c₁ : ℝ := (4 : ℝ) ^ t * (t.factorial : ℝ)
  let c₂ : ℝ := 16 * (t.factorial : ℝ) * c₁
  let δ : ℝ := (t : ℝ) * ε₀ - (t : ℝ) / (k : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 1 / (t : ℝ) + ε₀)) atTop atTop := by
    have hexp : (0 : ℝ) < 1 - 1 / (t : ℝ) + ε₀ := by
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have : 1 / (t : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht2
      linarith
    exact (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ((t : ℝ) * ε₀)) atTop atTop := by
    have hexp : (0 : ℝ) < (t : ℝ) * ε₀ := by positivity
    exact (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hlim3 : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (t + 1),
    hlim1.eventually_ge_atTop (4 * (t : ℝ)),
    hlim2.eventually_ge_atTop (max (4 * (t : ℝ) * c₁) (2 * c₂)),
    hlim3.eventually_gt_atTop (12 * (k : ℝ) ^ 3 * (t : ℝ) ^ 2 * c₂)]
    with n hn hbig1 hbig2 hbig3
  intro G _ hedge
  exact blowupCycle_contained_of_bounds ht hk hn G hbig1 hbig2 hbig3 hedge

private lemma h1_main :
    OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1.H1 := by
  intro r hr heven ε hε
  obtain ⟨t, rfl⟩ := heven
  have ht : 2 ≤ t := by omega
  have h2t : t + t = 2 * t := by ring
  rw [h2t]
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ε)
  let k' := max 2 k
  have hk'2 : 2 ≤ k' := le_max_left 2 k
  have hkt : (t : ℝ) / (k' : ℝ) < (t : ℝ) * ε := by
    have hk'pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (show 0 < k' by omega)
    have h1 : 1 / ε < (k' : ℝ) := lt_of_lt_of_le hk_gt (by exact_mod_cast le_max_right 2 k)
    have h2 : 1 / (k' : ℝ) < ε := (div_lt_iff₀ hk'pos).mpr (by
      have := (div_lt_iff₀ hε).mp h1; linarith)
    rw [div_eq_mul_inv, ← one_div]
    exact mul_lt_mul_of_pos_left h2 (by positivity)
  refine ⟨2 * k' * t, blowupCycle k' t, by positivity, ?_, blowupCycle_bipartite (by omega), ?_⟩
  · exact blowupCycle_regular hk'2 ht _
  · have hexp_eq : (2 : ℝ) - 1 / (t : ℝ) + ε = 2 - 2 / ((2 * t : ℕ) : ℝ) + ε := by
      push_cast; field_simp
    exact bigO_of_eventually_contains (blowupCycle k' t) (2 - 1 / (t : ℝ) + ε)
      (2 - 2 / ((2 * t : ℕ) : ℝ) + ε) (le_of_eq hexp_eq)
      (blowupCycle_eventually_contained ht hε k' hk'2 hkt)

end OMA.Erdos147H1

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3_H2_R1.H1 :=
  OMA.Erdos147H1.h1_main
