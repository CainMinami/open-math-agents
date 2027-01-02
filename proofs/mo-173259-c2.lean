import OMAStatements.S_mo_173259_c2

open OMA.S_mo_173259_c2 Finset Filter

namespace TutteRecovery

variable {n : ℕ} {D : Domain} {S : Samples} {G : Graph n} {B : ℕ}

/- 按活动度对生成森林分组，验证系数表确实给出全部真实测量值。 -/
private theorem grouping (hD : Covers D G) {R : Type} [CommSemiring R] (x y : R) :
    value (tutte D G) x y = tutteValue G x y := by
  classical
  unfold value tutteValue
  trans ∑ p : ↥D, ∑ T ∈ forests G,
    if activity G T = p.val then x ^ p.val.1 * y ^ p.val.2 else 0
  · refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
    rfl
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  let p : ↥D := ⟨_, hD T hT⟩
  rw [sum_eq_single_of_mem p (mem_univ p)]
  · exact if_pos rfl
  · intro q _ hq
    exact if_neg fun he => hq (Subtype.ext he.symm)

private theorem measured (hD : Covers D G) (S : Samples) :
    dataAt S (tutte D G) = observations S G :=
  funext fun z => grouping hD z.val.1 z.val.2

private def digits (f : ↥D → Fin (B + 1)) : Table D := fun p => (f p).val

/- 展开乘积。每选取一组幂次就得到一张系数表，其贡献向量恰为整张表的采样值。 -/
private theorem count_tables (hD : Covers D G) :
    sampleMultiplicity D S B G = 1 ↔
    ∃! f : ↥D → Fin (B + 1), dataAt S (digits f) = dataAt S (tutte D G) := by
  classical
  let good := fun f : ↥D → Fin (B + 1) => dataAt S (digits f) = dataAt S (tutte D G)
  have h : sampleMultiplicity D S B G = (univ.filter good).card := by
    have hcard : (univ.filter good).card = ∑ f, if good f then 1 else 0 := by
      rw [← sum_filter]
      simp
    unfold sampleMultiplicity productSeries
    rw [← measured hD S]
    rw [Fintype.prod_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, hcard]
    refine sum_congr rfl fun f _ => ?_
    rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [good, dataAt, digits, value, funext_iff, Finset.sum_apply]
  rw [h, card_eq_one_iff_existsUnique]
  simp only [mem_filter, mem_univ, true_and, good]

private theorem truncation (hD : Covers D G) (ht : ∀ p, tutte D G p ≤ B) :
    sampleMultiplicity D S B G = 1 ↔
    ∀ c : Table D, dataAt S c = dataAt S (tutte D G) → (∀ p, c p ≤ B) → c = tutte D G := by
  let t : ↥D → Fin (B + 1) := fun p => ⟨_, Nat.lt_succ_of_le (ht p)⟩
  rw [count_tables hD]
  constructor
  · intro h c hc hB
    let f : ↥D → Fin (B + 1) := fun p => ⟨_, Nat.lt_succ_of_le (hB p)⟩
    have hf : f = t := h.unique (y₁ := f) (y₂ := t) hc rfl
    exact congrArg digits hf
  · intro h
    refine ⟨t, rfl, fun f hf => ?_⟩
    have he := h (digits f) hf (fun p => Nat.le_of_lt_succ (f p).isLt)
    exact funext fun p => Fin.ext (congrFun he p)

private theorem unique_iff (hD : Covers D G) :
    UniqueL D S G ↔ ∀ c : Table D, dataAt S c = dataAt S (tutte D G) → c = tutte D G := by
  unfold UniqueL
  rw [← measured hD S]
  exact ⟨fun h _ hc => h.unique hc rfl, fun h => ⟨_, rfl, h⟩⟩

/- 非唯一时，截断只需覆盖真解和任意一个不同的解。 -/
private theorem stabilizes (D : Domain) (S : Samples) (G : Graph n) (hD : Covers D G) :
    ∀ᶠ B : ℕ in atTop, UniqueL D S G ↔ sampleMultiplicity D S B G = 1 := by
  have bound (c : Table D) : ∀ᶠ B : ℕ in atTop, ∀ p, c p ≤ B :=
    eventually_all.mpr fun p => eventually_ge_atTop (c p)
  by_cases h : UniqueL D S G
  · filter_upwards [bound (tutte D G)] with B ht
    rw [truncation hD ht]
    exact ⟨fun _ c hc _ => (unique_iff hD).mp h c hc, fun _ => h⟩
  · have bad := mt (unique_iff hD).mpr h
    push Not at bad
    obtain ⟨c, hc, hn⟩ := bad
    filter_upwards [bound (tutte D G), bound c] with B ht hb
    rw [truncation hD ht]
    exact ⟨fun hu => (h hu).elim, fun hu => (hn (hu c hc hb)).elim⟩

private theorem eval_real {c t : Table D} (h : dataAt S c = dataAt S t)
    {x y : ℝ} (hz : ((x : ℂ), (y : ℂ)) ∈ S) : value c x y = value t x y := by
  have he := congrFun h ⟨_, hz⟩
  apply Complex.ofReal_injective
  simpa [dataAt, value] using he

private theorem term_le (c : Table D) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ↥D) :
    (c p : ℝ) * x ^ p.val.1 * y ^ p.val.2 ≤ value c x y :=
  single_le_sum (f := fun q : ↥D => (c q : ℝ) * x ^ q.val.1 * y ^ q.val.2)
    (fun _ _ => by positivity) (mem_univ p)

private theorem entry_le (c : Table D) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (p : ↥D) :
    (c p : ℝ) ≤ value c x y := by
  have hx' : 0 ≤ x := by linarith
  refine le_trans ?_ (term_le c hx' (by linarith : 0 ≤ y) p)
  exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy))

private theorem exact_cutoff (D : Domain) (G : Graph n) (hD : Covers D G) {x y : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : ((x : ℂ), (y : ℂ)) ∈ S) :
    UniqueL D S G ↔ sampleMultiplicity D S ⌊tutteValue G x y⌋₊ G = 1 := by
  rw [← grouping hD, unique_iff hD, truncation hD (fun p => Nat.le_floor (entry_le (tutte D G) hx hy p))]
  constructor
  · exact fun h c hc _ => h c hc
  · intro h c hc
    apply h c hc
    intro p
    apply Nat.le_floor
    rw [← eval_real hc hz]
    exact entry_le c hx hy p

/- 连通单圈图的每棵生成树恰好漏掉一条边，故外活数至多为一。 -/
open Classical in
private theorem tree_bounds (hg : G.Connected) (hm : G.edgeFinset.card = n)
    {T : Graph n} (ht : T ∈ forests G) :
    (activity G T).1 + (activity G T).2 ≤ n ∧ (activity G T).2 ≤ 1 := by
  classical
  have hmax := (mem_filter.mp ht).2
  have hsub := SimpleGraph.edgeFinset_mono hmax.1.1
  have htree := (hg.maximal_le_isAcyclic_iff_isTree hmax.1.1).mp hmax
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  have hi : (activity G T).1 ≤ T.edgeFinset.card := by
    simp only [activity]
    apply card_le_card
    apply filter_subset
  have he : (activity G T).2 ≤ (G.edgeFinset \ T.edgeFinset).card := by
    simp only [activity]
    apply card_le_card
    apply filter_subset
  rw [card_sdiff_of_subset hsub, hm] at he
  omega

private def Low (c : Table D) : Prop := ∀ p : ↥D, c p ≠ 0 → p.val.2 ≤ 1

open Classical in
private theorem graph_low (D : Domain) (hg : G.Connected) (hm : G.edgeFinset.card = n) :
    Low (tutte D G) := by
  intro p hp
  obtain ⟨T, hT⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
  obtain ⟨ht, he⟩ := mem_filter.mp hT
  rw [← he]
  exact (tree_bounds hg hm ht).2

private def row (c : Table D) (b j : ℕ) : ℕ :=
  ∑ p : ↥D with p.val.2 = j, c p * b ^ p.val.1

private theorem row_inj {c t : Table D} {b j : ℕ} (hb : 0 < b)
    (hc : ∀ p, c p < b) (ht : ∀ p, t p < b) (he : row c b j = row t b j) :
    ∀ p : ↥D, p.val.2 = j → c p = t p := by
  classical
  let R := univ.filter (fun p : ↥D => p.val.2 = j)
  change (∑ p ∈ R, c p * b ^ p.val.1) = ∑ p ∈ R, t p * b ^ p.val.1 at he
  by_contra! h
  obtain ⟨q, hq, hne⟩ := h
  obtain ⟨p, hp, hmin⟩ := exists_min_image (R.filter fun p => c p ≠ t p)
    (fun p => p.val.1) ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ q, hq⟩, hne⟩⟩
  obtain ⟨hpR, hdiff⟩ := mem_filter.mp hp
  apply hdiff
  apply Nat.ModEq.eq_of_lt_of_lt _ (hc p) (ht p)
  apply Nat.ModEq.mul_right_cancel' (pow_ne_zero p.val.1 hb.ne')
  have hrest : (∑ r ∈ R.erase p, c r * b ^ r.val.1) ≡
      (∑ r ∈ R.erase p, t r * b ^ r.val.1) [MOD b * b ^ p.val.1] := by
    apply Nat.ModEq.sum
    intro r hr
    by_cases hsame : c r = t r
    · rw [hsame]
    obtain ⟨hne', hrR⟩ := mem_erase.mp hr
    have hle := hmin r (mem_filter.mpr ⟨hrR, hsame⟩)
    have hlt : p.val.1 < r.val.1 := lt_of_le_of_ne hle fun hEq =>
      hne' (Subtype.ext (Prod.ext hEq.symm
        ((mem_filter.mp hrR).2.trans (mem_filter.mp hpR).2.symm)))
    have hd : b * b ^ p.val.1 ∣ b ^ r.val.1 := by
      rw [← pow_succ']
      exact pow_dvd_pow b hlt
    exact (dvd_mul_of_dvd_right hd (c r)).modEq_zero_nat.trans
      (dvd_mul_of_dvd_right hd (t r)).zero_modEq_nat
  apply hrest.add_left_cancel
  rw [sum_erase_add _ _ hpR, sum_erase_add _ _ hpR, he]

private theorem as_real (c : Table D) (x y : ℕ) :
    (value c x y : ℕ) = value c (x : ℝ) (y : ℝ) := by
  simp [value]

private theorem force_low {c t : Table D} (ht : Low t) {x b : ℝ}
    (hx : 1 ≤ x) (hx' : x ≤ 2) (hb : 1 ≤ b)
    (hs : value t (2 : ℝ) 2 < b) (he : value c x b = value t x b) : Low c := by
  have hx0 : 0 ≤ x := by linarith
  have hb0 : 0 < b := by linarith
  have hupper : value t x b ≤ value t (2 : ℝ) 2 * b := by
    unfold value
    rw [sum_mul]
    refine sum_le_sum fun p _ => ?_
    by_cases hz : t p = 0
    · simp [hz]
    have hy : b ^ p.val.2 ≤ b := by
      simpa using pow_le_pow_right₀ hb (ht p hz)
    have hbase : (t p : ℝ) * x ^ p.val.1 ≤ (t p : ℝ) * 2 ^ p.val.1 := by gcongr
    exact mul_le_mul (hbase.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))) hy (by positivity) (by positivity)
  intro p hp
  by_contra! hbig
  have hc : (1 : ℝ) ≤ c p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hlow : b * b ≤ value c x b := by
    rw [← sq]
    refine le_trans (pow_le_pow_right₀ hb hbig) ?_
    exact le_trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hx))) (term_le c hx0 hb0.le p)
  rw [he] at hlow
  exact (not_lt_of_ge (hlow.trans hupper)) (mul_lt_mul_of_pos_right hs hb0)

private theorem linear_value {c : Table D} (hc : Low c) (b : ℕ) (y : ℝ) :
    value c (b : ℝ) y = (row c b 0 : ℝ) + (row c b 1 : ℝ) * y := by
  unfold value row
  simp only [sum_filter]
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : c p = 0
  · simp [h]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hc p h) with hj | hj <;> simp [hj]

private theorem recover {c t : Table D} {b : ℕ} (ht : Low t) (hb : 2 ≤ b)
    (hs : value t (2 : ℕ) 2 < b) (hz : probes b ⊆ S) (he : dataAt S c = dataAt S t) :
    c = t := by
  classical
  let u : ℝ := 1 + 1 / ((b : ℝ) - 1)
  let v : ℝ := 1 + 2 / ((b : ℝ) - 1)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd : (0 : ℝ) < b - 1 := by linarith
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hu' : u ≤ 2 := by
    have h : (1 : ℝ) / (b - 1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    unfold u
    linarith
  have huv : u < v := add_lt_add_right (div_lt_div_of_pos_right (by norm_num) hd) _
  have h22 : value c (2 : ℝ) 2 = value t 2 2 := by
    apply eval_real he
    apply hz
    simp [probes]
  have hub : value c u b = value t u b := by
    apply eval_real he
    apply hz
    simp [probes, u]
  have hbu : value c (b : ℝ) u = value t (b : ℝ) u := by
    apply eval_real he
    apply hz
    simp [probes, u]
  have hbv : value c (b : ℝ) v = value t (b : ℝ) v := by
    apply eval_real he
    apply hz
    simp [probes, v]
  have hs' : value t (2 : ℝ) 2 < (b : ℝ) := by
    have hcast := Nat.cast_lt (α := ℝ) |>.mpr hs
    rw [as_real] at hcast
    norm_num at hcast
    exact hcast
  have hc := force_low ht hu hu' (by linarith : (1 : ℝ) ≤ b) hs' hub
  have cb (p : ↥D) : c p < b := by
    have h := (entry_le c (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2) p).trans_lt
      (h22.trans_lt hs')
    exact_mod_cast h
  have tb (p : ↥D) : t p < b := by
    have h := (entry_le t (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2) p).trans_lt hs'
    exact_mod_cast h
  rw [linear_value hc, linear_value ht] at hbu hbv
  have e1 : (row c b 1 : ℝ) = row t b 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr huv.ne)
    linarith
  have e0 : (row c b 0 : ℝ) = row t b 0 := by
    rw [e1] at hbu
    exact add_right_cancel hbu
  have hb0 : 0 < b := by omega
  funext p
  by_cases h0 : p.val.2 = 0
  · exact row_inj hb0 cb tb (Nat.cast_injective e0) p h0
  by_cases h1 : p.val.2 = 1
  · exact row_inj hb0 cb tb (Nat.cast_injective e1) p h1
  have h2 : ¬p.val.2 ≤ 1 := by omega
  exact (not_ne_iff.mp (mt (hc p) h2)).trans (not_ne_iff.mp (mt (ht p) h2)).symm

private theorem prob_ext {Ω : Type} [Fintype Ω] (w : Ω → ℝ) {P Q : Ω → Prop}
    (h : ∀ a, P a ↔ Q a) : probability w P = probability w Q :=
  congrArg (probability w) (funext fun a => propext (h a))

end TutteRecovery

open TutteRecovery

theorem OMA.solution : type_of% @OMA.S_mo_173259_c2.main := by
  constructor
  · intro n Ω inst G w D S _ _ hD
    constructor
    · have h : ∀ᶠ B : ℕ in atTop, ∀ a,
          UniqueL D S (G a) ↔ sampleMultiplicity D S B (G a) = 1 :=
        eventually_all.mpr fun a => stabilizes D S (G a) (hD a)
      exact h.mono fun _ hB => prob_ext w hB
    · intro x y hx hy hz
      exact prob_ext w fun a => exact_cutoff D (G a) (hD a) hx hy hz
  · intro n G D S b hg hm hD hb hs hz
    have hcover : Covers D G := fun T hT => hD _ _ (tree_bounds hg hm hT).1
    rw [← grouping hcover] at hs
    exact ⟨hcover, (unique_iff hcover).mpr fun _ he => recover (graph_low D hg hm) hb hs hz he⟩
