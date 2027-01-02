import OMAStatements.S_mo_358297_c2

open Finset Filter OMA.S_mo_358297_c2

namespace TuranCount

variable {r n ℓ m : ℕ}

lemma total (r n : ℕ) : Fintype.card (Edge r n) = n ^ (r + 1) := by
  simp [Edge, pow_succ]

lemma box_size {B : Finset (Edge r n)} (h : B ∈ boxes r n ℓ) :
    B.card = ℓ ^ (r + 1) := by
  obtain ⟨⟨A, C⟩, hp, rfl⟩ := mem_image.mp h
  obtain ⟨hA, hC⟩ := mem_product.mp hp
  have ha : ∀ i, (A i).card = ℓ := fun i =>
    (mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)).2
  have hc : C.card = ℓ := (mem_powersetCard.mp hC).2
  simp [ha, hc, pow_succ]

lemma num_boxes (r n ℓ : ℕ) : (boxes r n ℓ).card ≤ n ^ (ℓ * (r + 1)) := by
  unfold boxes
  refine card_image_le.trans ?_
  simpa only [card_product, Fintype.card_piFinset_const, card_powersetCard, card_univ,
    Fintype.card_fin, ← pow_succ, pow_mul] using
    Nat.pow_le_pow_left (Nat.choose_le_pow n ℓ) (r + 1)

/-- 所有 m 次抽取都落在 B 的补集中。 -/
def miss (m : ℕ) (B : Finset (Edge r n)) : Finset (Fin m → Edge r n) :=
  Fintype.piFinset fun _ => Bᶜ

lemma miss_size (m : ℕ) (B : Finset (Edge r n)) :
    (miss m B).card = (n ^ (r + 1) - B.card) ^ m := by
  rw [miss, Fintype.card_piFinset_const, card_compl, total]

lemma miss_iff (x : Fin m → Edge r n) (B : Finset (Edge r n)) :
    x ∈ miss m B ↔ B ⊆ (univ.image x)ᶜ := by
  simp only [miss, Fintype.mem_piFinset, mem_compl, subset_iff, mem_image, mem_univ,
    true_and]
  grind

def good (r n ℓ m : ℕ) : Finset (Fin m → Edge r n) :=
  (boxes r n ℓ).inf fun B => (miss m B)ᶜ

lemma good_iff (x : Fin m → Edge r n) :
    x ∈ good r n ℓ m ↔ Avoids ℓ (univ.image x)ᶜ := by
  simp only [good, mem_inf, mem_compl, miss_iff, Avoids]

lemma count_good (r n ℓ m : ℕ) : sieve r n ℓ m = (good r n ℓ m).card := by
  unfold good sieve
  rw [inclusion_exclusion_card_inf_compl (boxes r n ℓ) (miss m)]
  refine sum_congr rfl fun T _ => ?_
  have hi : T.inf (miss m) = miss m (T.biUnion id) := by
    ext x
    simp only [mem_inf, miss_iff, subset_iff, mem_biUnion, id_eq]
    grind
  rw [hi, miss_size, Nat.cast_pow]

lemma within {H : Finset (Edge r n)} (hH : Avoids ℓ H) : H.card ≤ answer r n ℓ := by
  let x : Fin (Hᶜ.card) → Edge r n := fun i => (Hᶜ.equivFin.symm i).val
  have hx : univ.image x = Hᶜ := by
    ext e
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (Hᶜ.equivFin.symm i).property
    · intro he
      refine mem_image.mpr ⟨Hᶜ.equivFin ⟨e, he⟩, mem_univ _, ?_⟩
      simp [x]
  have hp : 0 < sieve r n ℓ Hᶜ.card := by
    rw [count_good, Nat.cast_pos, card_pos]
    exact ⟨x, (good_iff x).mpr (by rwa [hx, compl_compl])⟩
  have hh := card_le_univ H
  rw [total] at hh
  have hm : Hᶜ.card ∈ range (n ^ (r + 1) + 1) := by
    rw [mem_range, card_compl, total]
    omega
  unfold answer
  refine le_trans ?_ (le_sup hm)
  rw [if_pos hp, card_compl, total]
  omega

lemma from_image (x : Fin m → Edge r n) :
    n ^ (r + 1) - m ≤ (univ.image x)ᶜ.card := by
  rw [card_compl, total]
  exact Nat.sub_le_sub_left (by simpa using (card_image_le (s := univ) (f := x))) _

lemma attained (r n : ℕ) (hl : 1 ≤ ℓ) :
    ∃ H : Finset (Edge r n), Avoids ℓ H ∧ H.card = answer r n ℓ := by
  unfold answer
  obtain ⟨m, _, hm⟩ := exists_mem_eq_sup (range (n ^ (r + 1) + 1))
    (by simp) (fun k => if 0 < sieve r n ℓ k then n ^ (r + 1) - k else 0)
  rw [hm]
  by_cases hp : 0 < sieve r n ℓ m
  · rw [if_pos hp]
    rw [count_good, Nat.cast_pos, card_pos] at hp
    obtain ⟨x, hx⟩ := hp
    have ha := (good_iff x).mp hx
    refine ⟨_, ha, le_antisymm ?_ (from_image x)⟩
    have hh := within ha
    unfold answer at hh
    rw [hm, if_pos (by rw [count_good, Nat.cast_pos, card_pos]; exact ⟨x, hx⟩)] at hh
    exact hh
  · rw [if_neg hp]
    refine ⟨∅, ?_, card_empty⟩
    intro B hB h
    have hc := card_le_card h
    rw [box_size hB, card_empty] at hc
    exact (Nat.not_lt_of_ge hc) (by positivity)

/-- 平移前 r 部中的固定盒子。每种平移在最后一部至多有 ℓ - 1 个公共邻点。 -/
lemma necessary {H : Finset (Edge r n)} (hH : Avoids ℓ H) (hl : 1 ≤ ℓ) (hn : ℓ ≤ n) :
    n ^ r * (n + 1 - ℓ) ≤ (n ^ (r + 1) - H.card) * ℓ ^ r := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq
    (show ℓ ≤ (univ : Finset (Fin n)).card by simpa using hn)
  let P := Fintype.piFinset fun _ : Fin r => A
  let D := (Hᶜ ×ˢ P).image fun p => (p.1.1 - p.2, p.1.2)
  have hd : D.card ≤ (n ^ (r + 1) - H.card) * ℓ ^ r := by
    refine card_image_le.trans ?_
    rw [card_product, card_compl, total, show P.card = ℓ ^ r by
      unfold P; rw [Fintype.card_piFinset_const, ha]]
  refine le_trans ?_ hd
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  have ht : (univ : Finset (Fin r → Fin n)).card = n ^ r := by simp
  rw [← ht, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t _
  let F := D.filter fun p => p.1 = t
  let U := F.image Prod.snd
  have hu : U.card ≤ F.card := card_image_le
  change n + 1 - ℓ ≤ F.card
  suffices h : Uᶜ.card < ℓ by
    rw [card_compl, Fintype.card_fin] at h
    omega
  by_contra! h
  obtain ⟨C, hc, hsize⟩ := exists_subset_card_eq h
  let W := fun i : Fin r => A.image (fun a => t i + a)
  have hw : ∀ i, (W i).card = ℓ := by
    intro i
    exact (card_image_of_injective _ (add_right_injective (t i))).trans ha
  apply hH (Fintype.piFinset W ×ˢ C)
  · refine mem_image.mpr ⟨(W, C), mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ⟨subset_univ _, hw i⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, hsize⟩
  · rintro ⟨x, j⟩ hx
    obtain ⟨hx, hj⟩ := mem_product.mp hx
    by_contra hmiss
    have hp : x - t ∈ P := by
      apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨a, ha', he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
      change t i + a = x i at he
      change x i - t i ∈ A
      rwa [← he, add_sub_cancel_left]
    apply mem_compl.mp (hc hj)
    refine mem_image.mpr ⟨(t, j), mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    refine mem_image.mpr ⟨((x, j), x - t), mem_product.mpr ⟨mem_compl.mpr hmiss, hp⟩, ?_⟩
    simp

/-- 若删 m 条边仍不够，每个有序抽样都漏掉至少一个盒子。 -/
lemma all_miss (hm : m < n ^ (r + 1) - answer r n ℓ) :
    (n ^ (r + 1)) ^ m ≤ n ^ (ℓ * (r + 1)) * (n ^ (r + 1) - ℓ ^ (r + 1)) ^ m := by
  have h : (univ : Finset (Fin m → Edge r n)) ⊆ (boxes r n ℓ).biUnion (miss m) := by
    intro x _
    by_contra hx
    have hg : x ∈ good r n ℓ m := by
      simp only [mem_biUnion, not_exists, not_and] at hx
      simpa only [good, mem_inf, mem_compl] using hx
    have := (from_image x).trans (within ((good_iff x).mp hg))
    omega
  have hc := card_le_card h
  rw [card_univ, Fintype.card_fun, total, Fintype.card_fin] at hc
  refine hc.trans ((card_biUnion_le_card_mul _ _ ((n ^ (r + 1) - ℓ ^ (r + 1)) ^ m)
    ?_).trans (Nat.mul_le_mul_right _ (num_boxes r n ℓ)))
  intro B hB
  rw [miss_size, box_size hB]

/-- 把抽样计数不等式转化成对抽样长度的限制。 -/
lemma log_bound {a N b : ℝ} {k m : ℕ} (ha : 0 < a) (hN : 0 < N) (hb : b ≤ N)
    (h : N ^ m ≤ a ^ k * (N - b) ^ m) :
    (m : ℝ) * b ≤ (k : ℝ) * Real.log a * N := by
  have hbase : (N - b) / N ≤ Real.exp (-(b / N)) := by
    rw [sub_div, div_self hN.ne', sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have he : Real.exp 0 ≤ Real.exp ((k : ℝ) * Real.log a + (m : ℝ) * (-(b / N))) := by
    rw [Real.exp_zero, Real.exp_add, Real.exp_nat_mul, Real.exp_log ha, Real.exp_nat_mul]
    calc
      1 ≤ a ^ k * ((N - b) / N) ^ m := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
        exact h
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hb) hN.le) hbase m) (by positivity)
  have hh := Real.exp_le_exp.mp he
  rw [mul_neg, ← sub_eq_add_neg, ← mul_div_assoc, sub_nonneg, div_le_iff₀ hN] at hh
  exact hh

lemma sufficient (r : ℕ) (hl : 1 ≤ ℓ) (hn : ℓ ≤ n) :
    (↑(n ^ (r + 1) - answer r n ℓ) : ℝ) * (ℓ : ℝ) ^ r ≤
      (n : ℝ) ^ (r + 1) * (((r : ℝ) + 1) * Real.log n + 1) := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hl.trans hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl0 : 0 < (ℓ : ℝ) := by positivity
  have hpow := Nat.pow_le_pow_left hn (r + 1)
  have hp : (ℓ : ℝ) ^ (r + 1) ≤ (n : ℝ) ^ (r + 1) := by exact_mod_cast hpow
  cases hd : n ^ (r + 1) - answer r n ℓ with
  | zero =>
    have := Real.log_nonneg hn1
    rw [Nat.cast_zero, zero_mul]
    positivity
  | succ m =>
    have hc := all_miss (r := r) (n := n) (ℓ := ℓ) (m := m) (by omega)
    have hc' : ((n : ℝ) ^ (r + 1)) ^ m ≤ (n : ℝ) ^ (ℓ * (r + 1)) *
        ((n : ℝ) ^ (r + 1) - (ℓ : ℝ) ^ (r + 1)) ^ m := by
      have hcast := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast [Nat.cast_sub hpow] at hcast
      exact hcast
    have hb := log_bound hn0 (by positivity) hp hc'
    push_cast at hb ⊢
    apply le_of_mul_le_mul_right _ hl0
    calc
      _ = (m : ℝ) * (ℓ : ℝ) ^ (r + 1) + (ℓ : ℝ) ^ (r + 1) := by ring
      _ ≤ _ := by
        have hl1 : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hl
        have hp' := hp.trans (le_mul_of_one_le_right (by positivity) hl1)
        exact (add_le_add hb hp').trans (le_of_eq (by ring))


lemma dense (hr : 1 ≤ r) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, (n : ℝ) ^ ε ≤ ℓ → ℓ ≤ n →
      (↑(n ^ (r + 1) - answer r n ℓ) : ℝ) ≤ δ * (n : ℝ) ^ (r + 1) := by
  have hpos : 0 < (r : ℝ) + 2 := by positivity
  have hsmall := (isLittleO_log_rpow_atTop he).bound (div_pos hd hpos)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hsmall,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n hs hg hn
  change 1 ≤ Real.log n at hg
  have hn0 : 0 < (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log n),
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ ε)] at hs
  intro ℓ hℓ hln
  have hl0 : 0 < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hℓ
  have hl : 1 ≤ ℓ := by exact_mod_cast (show 0 < ℓ by exact_mod_cast hl0)
  have hl1 : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hl
  have hlr : (n : ℝ) ^ ε ≤ (ℓ : ℝ) ^ r :=
    hℓ.trans (by simpa using pow_le_pow_right₀ hl1 hr)
  have hcoeff : ((r : ℝ) + 1) * Real.log n + 1 ≤ δ * (ℓ : ℝ) ^ r := by
    calc
      _ ≤ ((r : ℝ) + 2) * Real.log n := by linarith
      _ ≤ ((r : ℝ) + 2) * (δ / ((r : ℝ) + 2) * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hs hpos.le
      _ = δ * (n : ℝ) ^ ε := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlr hd.le
  apply le_of_mul_le_mul_right _ (pow_pos hl0 r)
  refine (sufficient r hl hln).trans ?_
  rw [mul_right_comm δ, mul_comm (δ * _)]
  exact mul_le_mul_of_nonneg_left hcoeff (by positivity)

end TuranCount

open TuranCount

theorem OMA.solution : type_of% @OMA.S_mo_358297_c2.main := by
  intro r
  refine ⟨?_, fun hr _ _ he hd => dense hr he hd⟩
  intro n ℓ hl
  obtain ⟨H, hH, ha⟩ := attained r n hl
  refine ⟨⟨⟨H, hH, ha⟩, ?_⟩, ?_⟩
  · rintro k ⟨G, hG, rfl⟩
    exact within hG
  by_cases hn : ℓ ≤ n
  · exact ⟨ha ▸ necessary hH hl hn, sufficient r hl hn⟩
  · have hv : Avoids ℓ (univ : Finset (Edge r n)) := by
      intro B hb
      obtain ⟨p, hp, _⟩ := mem_image.mp hb
      have hc := (mem_powersetCard.mp (mem_product.mp hp).2).2
      have hle := card_le_univ p.2
      rw [Fintype.card_fin, hc] at hle
      exact (hn hle).elim
    have hu := within hv
    rw [card_univ, total] at hu
    have hlog : 0 ≤ Real.log n := by
      rcases n with _ | n
      · simp
      · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    rw [Nat.sub_eq_zero_of_le hu, Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ ℓ),
      Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    exact ⟨le_rfl, by positivity⟩
