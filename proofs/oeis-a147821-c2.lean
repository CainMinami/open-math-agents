import OMAStatements.S_oeis_a147821_c2

open Finset PowerSeries OMA.S_oeis_a147821_c2

/-!
把边集按终点集分组。设 V 为全部标签，T ⊆ V。若只要求终点落在 T 中，
可以独立选取 T 上的一致边集，以及从 V ∖ T 指向 T 的任意补充边集。
按实际终点集再分组，减去所有真子集的贡献，就得到终点集恰为 T 的计数。

这个递推能按 T 的大小归纳，因为非空的 T 上总有最小排名的顶点，
所以内部边的终点集必为 T 的真子集。五条边至多有五个终点，
因此只需验证 t ≤ 5 的多项式恒等式，标签总数 n 始终任意。
-/

namespace ArcCount

abbrev Vertices := Finset ℕ
abbrev Edges := Finset (ℕ × ℕ)

variable {V T : Vertices} {k : ℕ} {G : Edges}

def heads (G : Edges) : Vertices := G.image Prod.snd

noncomputable def within (V T : Vertices) (k : ℕ) :=
  (graphs V k).filter fun G => heads G ⊆ T

noncomputable def exactCount (V T : Vertices) (k : ℕ) : ℚ :=
  ((graphs V k).filter fun G => heads G = T).card

lemma graph_iff : G ∈ graphs V k ↔ G ⊆ V ×ˢ V ∧ G.card = k ∧ consistent G := by
  classical
  simp only [graphs, mem_filter, mem_powersetCard, and_assoc]

lemma within_iff (h : T ⊆ V) :
    G ∈ within V T k ↔ G ⊆ V ×ˢ T ∧ G.card = k ∧ consistent G := by
  rw [within, mem_filter, graph_iff]
  constructor
  · rintro ⟨⟨hg, hc, hr⟩, ht⟩
    exact ⟨fun e he => mem_product.mpr ⟨(mem_product.mp (hg he)).1,
      ht (mem_image_of_mem Prod.snd he)⟩, hc, hr⟩
  · rintro ⟨hg, hc, hr⟩
    refine ⟨⟨fun e he => ?_, hc, hr⟩, ?_⟩
    · obtain ⟨ha, hb⟩ := mem_product.mp (hg he)
      exact mem_product.mpr ⟨ha, h hb⟩
    · intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (hg he)).2

lemma parts (h : T ⊆ V) (hg : G ∈ within V T k) :
    G ∩ (T ×ˢ T) ∈ graphs T (G ∩ (T ×ˢ T)).card ∧
    G \ (T ×ˢ T) ∈ ((V \ T) ×ˢ T).powersetCard (k - (G ∩ (T ×ˢ T)).card) := by
  obtain ⟨hg, hc, r, hr⟩ := (within_iff h).mp hg
  refine ⟨graph_iff.mpr ⟨inter_subset_right, rfl, r, fun e he => hr e (mem_inter.mp he).1⟩,
    mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro e he
    obtain ⟨ha, hb⟩ := mem_sdiff.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp (hg ha)
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, fun ht => hb (mem_product.mpr ⟨ht, hy⟩)⟩, hy⟩
  · have eq : G \ (T ×ˢ T) = G \ (G ∩ (T ×ˢ T)) := by ext; simp
    rw [eq, card_sdiff_of_subset inter_subset_left, hc]

lemma joinParts (h : T ⊆ V) {i : ℕ} {A B : Edges} (hi : i ≤ k)
    (ha : A ∈ graphs T i) (hb : B ∈ ((V \ T) ×ˢ T).powersetCard (k-i)) :
    A ∪ B ∈ within V T k ∧ (A ∪ B) ∩ (T ×ˢ T) = A ∧ (A ∪ B) \ (T ×ˢ T) = B := by
  obtain ⟨asub, ac, r, hr⟩ := graph_iff.mp ha
  obtain ⟨bsub, bc⟩ := mem_powersetCard.mp hb
  have out : ∀ e ∈ B, e ∉ T ×ˢ T := fun e he ht =>
    (mem_sdiff.mp (mem_product.mp (bsub he)).1).2 (mem_product.mp ht).1
  have dis : Disjoint A B := disjoint_left.mpr fun e ea eb => out e eb (asub ea)
  refine ⟨(within_iff h).mpr ⟨?_, ?_, fun x => if x ∈ T then r x + 1 else 0, ?_⟩, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with ea | eb
    · obtain ⟨hx, hy⟩ := mem_product.mp (asub ea)
      exact mem_product.mpr ⟨h hx, hy⟩
    · obtain ⟨hx, hy⟩ := mem_product.mp (bsub eb)
      exact mem_product.mpr ⟨(mem_sdiff.mp hx).1, hy⟩
  · rw [card_union_of_disjoint dis, ac, bc, Nat.add_sub_of_le hi]
  · intro e he
    rcases mem_union.mp he with ea | eb
    · obtain ⟨hx, hy⟩ := mem_product.mp (asub ea)
      simpa [hx, hy] using hr e ea
    · obtain ⟨hx, hy⟩ := mem_product.mp (bsub eb)
      simp [(mem_sdiff.mp hx).2, hy]
  · ext e
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨he, ht⟩ => he.resolve_right fun eb => out e eb ht,
      fun ea => ⟨Or.inl ea, asub ea⟩⟩
  · ext e
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨he, ht⟩ => he.resolve_left fun ea => ht (asub ea),
      fun eb => ⟨Or.inr eb, out e eb⟩⟩

/-- Splitting off the edges from outside T leaves a consistent graph on T.
Conversely every such choice works by putting outside labels at rank zero. -/
lemma splitCount (h : T ⊆ V) (k : ℕ) :
    ((within V T k).card : ℚ) =
      ∑ i ∈ range (k+1), ((graphs T i).card : ℚ) *
        (((V.card - T.card) * T.card).choose (k-i) : ℚ) := by
  let S := (range (k+1)).sigma fun i =>
    graphs T i ×ˢ ((V \ T) ×ˢ T).powersetCard (k-i)
  have eq : (within V T k).card = S.card := by
    refine card_bij (fun G _ =>
      ⟨(G ∩ (T ×ˢ T)).card, G ∩ (T ×ˢ T), G \ (T ×ˢ T)⟩) ?_ ?_ ?_
    · intro G hg
      refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), mem_product.mpr (parts h hg)⟩
      exact (card_le_card inter_subset_left).trans (le_of_eq ((within_iff h).mp hg).2.1)
    · intro A _ B _ he
      have eq := congrArg (fun p : Σ _ : ℕ, Edges × Edges => p.2.1 ∪ p.2.2) he
      have recover (G : Edges) : G ∩ (T ×ˢ T) ∪ G \ (T ×ˢ T) = G := by
        ext e
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
      simpa only [recover] using eq
    · rintro ⟨i, A, B⟩ hp
      obtain ⟨hi, hab⟩ := mem_sigma.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      obtain ⟨hg, eq₁, eq₂⟩ := joinParts h (Nat.le_of_lt_succ (mem_range.mp hi)) ha hb
      refine ⟨A ∪ B, hg, ?_⟩
      dsimp at ha ⊢
      rw [eq₁, eq₂, (graph_iff.mp ha).2.1]
  rw [eq]
  simp only [S, card_sigma, card_product, card_powersetCard, card_sdiff_of_subset h,
    Nat.cast_sum, Nat.cast_mul]

noncomputable def layer (V T : Vertices) (k j : ℕ) : ℚ :=
  ∑ U ∈ T.powersetCard j, exactCount V U k

lemma groupHeads (V T : Vertices) (k : ℕ) :
    ((within V T k).card : ℚ) = ∑ j ∈ range (T.card+1), layer V T k j := by
  have hm : Set.MapsTo heads (↑(within V T k)) (↑T.powerset) :=
    fun G hg => mem_powerset.mpr (mem_filter.mp hg).2
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_powerset]
  refine sum_congr rfl fun j _ => sum_congr rfl fun U hu => ?_
  unfold exactCount
  have h := (mem_powersetCard.mp hu).1
  have eq : (within V T k).filter (fun G => heads G = U) =
      (graphs V k).filter (fun G => heads G = U) := by
    ext G
    simp only [within, mem_filter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.symm ▸ h⟩, hx.2⟩⟩
  rw [eq]

lemma grouped (V T : Vertices) (k : ℕ) :
    ((within V T k).card : ℚ) =
      (∑ j ∈ range T.card, layer V T k j) + exactCount V T k := by
  rw [groupHeads, sum_range_succ]
  simp [layer]

lemma selfWithin (V : Vertices) (k : ℕ) : within V V k = graphs V k := by
  ext G
  rw [within_iff (Subset.refl V), graph_iff]

/-- A minimum-rank vertex cannot be an arrowhead. -/
lemma noFull (h : V.Nonempty) (k : ℕ) : exactCount V V k = 0 := by
  have eq : (graphs V k).filter (fun G => heads G = V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro G hg
    obtain ⟨hg, hh⟩ := mem_filter.mp hg
    obtain ⟨hv, _, r, hr⟩ := graph_iff.mp hg
    obtain ⟨x, hx, hmin⟩ := exists_min_image V r h
    have hx' : x ∈ heads G := hh.symm ▸ hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx'
    exact (hr e he).not_ge (hmin e.1 (mem_product.mp (hv he)).1)
  simp [exactCount, eq]

lemma evalLayer {f : ℕ → ℚ} {j : ℕ}
    (hf : ∀ U ⊆ T, U.card = j → exactCount V U k = f j) :
    layer V T k j = (T.card.choose j : ℚ) * f j := by
  unfold layer
  rw [sum_congr rfl (g := fun _ => f j) (fun U hu =>
    hf U (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hu).2)]
  simp [card_powersetCard]

lemma fullCount (V : Vertices) (k : ℕ) :
    ((graphs V k).card : ℚ) = ∑ j ∈ range (k+1), layer V V k j := by
  have eq := groupHeads V V k
  rw [selfWithin] at eq
  rw [eq]
  have zero : ∀ j, V.card < j ∨ k < j → layer V V k j = 0 := by
    intro j hj
    unfold layer
    refine sum_eq_zero fun U hu => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
    have bound := card_le_card hs
    have eq : (graphs V k).filter (fun G => heads G = U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro G hg
      obtain ⟨hg, hh⟩ := mem_filter.mp hg
      have hm : U.card ≤ G.card := hh ▸ (show (heads G).card ≤ G.card from card_image_le)
      have := (graph_iff.mp hg).2.1
      omega
    simp [exactCount, eq]
  rcases le_total V.card k with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    exact zero j (Or.inl (by simp at hj; omega))
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    exact zero j (Or.inr (by simp at hj; omega))

/- Polynomial form of the binomial coefficients, valid also when n < k. -/
def bin (n : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => bin n k * (n - k) / (k + 1 : ℚ)

lemma chooseBin (n k : ℕ) : (n.choose k : ℚ) = bin n k := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    rw [bin, ← ih, eq_div_iff (by positivity)]
    by_cases h : k ≤ n
    · rw [← Nat.cast_sub h, ← Nat.cast_one (R := ℚ), ← Nat.cast_add,
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
    · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),
        Nat.choose_eq_zero_of_lt (show n < k by omega)]
      simp

/- Candidate counts on n labels for a prescribed set of t distinct heads.
The induction below verifies the entire table for k,t ≤ 5. -/
def F (t k : ℕ) (n : ℚ) : ℚ :=
  match t, k with
  | 0, 0 => 1
  | 1, 1 => n - 1
  | 1, 2 => (n ^ 2 - 3 * n + 2) / 2
  | 1, 3 => (n ^ 3 - 6 * n ^ 2 + 11 * n - 6) / 6
  | 1, 4 => (n ^ 4 - 10 * n ^ 3 + 35 * n ^ 2 - 50 * n + 24) / 24
  | 1, 5 => (n ^ 5 - 15 * n ^ 4 + 85 * n ^ 3 - 225 * n ^ 2 + 274 * n - 120) / 120
  | 2, 2 => n ^ 2 - 2 * n
  | 2, 3 => n ^ 3 - 4 * n ^ 2 + 3 * n + 2
  | 2, 4 => (7 * n ^ 4 - 46 * n ^ 3 + 83 * n ^ 2 + 4 * n - 84) / 12
  | 2, 5 => (3 * n ^ 5 - 29 * n ^ 4 + 91 * n ^ 3 - 67 * n ^ 2 - 142 * n + 192) / 12
  | 3, 3 => n ^ 3 - 3 * n ^ 2
  | 3, 4 => (3 * n ^ 4 - 15 * n ^ 3 + 12 * n ^ 2 + 12 * n + 18) / 2
  | 3, 5 => (5 * n ^ 5 - 37 * n ^ 4 + 67 * n ^ 3 + 25 * n ^ 2 + 12 * n - 288) / 4
  | 4, 4 => n ^ 4 - 4 * n ^ 3
  | 4, 5 => 2 * n ^ 5 - 12 * n ^ 4 + 10 * n ^ 3 + 12 * n ^ 2 + 36 * n + 48
  | 5, 5 => n ^ 5 - 5 * n ^ 4
  | _, _ => 0

def smaller (t k : ℕ) (n : ℚ) : ℚ :=
  ∑ j ∈ range t, bin t j * F j k n

set_option maxHeartbeats 4000000 in
lemma tableStep (t k : ℕ) (ht : 0 < t) (ht' : t ≤ 5) (hk : k ≤ 5) (n : ℚ) :
    (∑ i ∈ range (k+1), smaller t i t * bin ((n - t) * t) (k-i)) =
    smaller t k n + F t k n := by
  interval_cases t <;> interval_cases k <;>
    norm_num [smaller, sum_range_succ, F, bin] <;> ring

lemma emptyHeads (V : Vertices) (k : ℕ) :
    exactCount V ∅ k = F 0 k V.card := by
  have eq : (graphs V k).filter (fun G => heads G = ∅) =
      if k = 0 then {∅} else ∅ := by
    ext G
    have he : heads G = ∅ ↔ G = ∅ := by simp [heads]
    have hc : consistent ∅ := by exact ⟨id, by simp⟩
    by_cases hk : k = 0
    · simp [he, graph_iff, hk]
      rintro rfl
      simp [hc]
    · simp [he, graph_iff, hk]
      grind
  unfold exactCount
  rw [eq]
  cases k <;> simp [F]

lemma countInduction (t : ℕ) (ht : t ≤ 5) (V T : Vertices) (h : T ⊆ V)
    (hc : T.card = t) (k : ℕ) (hk : k ≤ 5) :
    exactCount V T k = F t k V.card := by
  induction t using Nat.strong_induction_on generalizing V T k with
  | h t ih =>
    by_cases ht0 : t = 0
    · rw [ht0] at hc ⊢
      rw [card_eq_zero.mp hc, emptyHeads]
    have low (W : Vertices) (hw : T ⊆ W) (i : ℕ) (hi : i ≤ 5) :
        (∑ j ∈ range T.card, layer W T i j) = smaller t i W.card := by
      rw [hc]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [evalLayer (f := fun j => F j i W.card) ?_, hc, chooseBin]
      intro U hu hcu
      exact ih j hj' (by omega) W U (hu.trans hw) hcu i hi
    have inner (i : ℕ) (hi : i ≤ 5) : ((graphs T i).card : ℚ) = smaller t i t := by
      have e := grouped T T i
      rw [selfWithin, noFull (card_pos.mp (by omega)), add_zero,
        low T (Subset.refl T) i hi, hc] at e
      exact e
    have e := grouped V T k
    rw [splitCount h, low V h k hk] at e
    have es : (∑ i ∈ range (k+1), ((graphs T i).card : ℚ) *
          (((V.card - T.card) * T.card).choose (k-i) : ℚ)) =
        ∑ i ∈ range (k+1), smaller t i t * bin (((V.card : ℚ) - t) * t) (k-i) := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [inner i (by omega), chooseBin, Nat.cast_mul, Nat.cast_sub (card_le_card h), hc]
    rw [es, tableStep t k (by omega) ht hk] at e
    exact (add_left_cancel e).symm

def P (x : ℚ) : ℚ :=
  (x - 3) * (x - 2) * (x - 1) * x *
    (x ^ 6 + x ^ 5 - 15 * x ^ 4 - 45 * x ^ 3 - 4 * x ^ 2 + 326 * x + 900) / 120

lemma closed (n : ℕ) : a n = P n := by
  unfold a
  rw [fullCount]
  trans ∑ j ∈ range (5+1), bin n j * F j 5 n
  · refine sum_congr rfl fun j hj => ?_
    rw [evalLayer (f := fun j => F j 5 n) ?_, card_range, chooseBin]
    intro U hu hc
    simpa only [card_range] using
      countInduction j (Nat.le_of_lt_succ (mem_range.mp hj)) (range n) U hu hc 5 le_rfl
  · norm_num [sum_range_succ, F, bin, P]
    ring

set_option maxHeartbeats 4000000 in
lemma difference (x : ℚ) :
    P x = 11 * P (x - 1) - 55 * P (x - 2) + 165 * P (x - 3)
       - 330 * P (x - 4) + 462 * P (x - 5) - 462 * P (x - 6)
       + 330 * P (x - 7) - 165 * P (x - 8) + 55 * P (x - 9)
       - 11 * P (x - 10) + P (x - 11) := by
  unfold P
  ring

lemma rec11 (n : ℕ) (hn : 11 ≤ n) :
    a n = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3)
       - 330 * a (n - 4) + 462 * a (n - 5) - 462 * a (n - 6)
       + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9)
       - 11 * a (n - 10) + a (n - 11) := by
  simp (disch := omega) only [closed, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat]
  exact difference n

lemma expandLeft (φ : ℚ⟦X⟧) :
    φ * (1 - X) ^ 11 =
    φ - 11 • (φ * X ^ 1) + 55 • (φ * X ^ 2) - 165 • (φ * X ^ 3)
       + 330 • (φ * X ^ 4) - 462 • (φ * X ^ 5) + 462 • (φ * X ^ 6)
       - 330 • (φ * X ^ 7) + 165 • (φ * X ^ 8) - 55 • (φ * X ^ 9)
       + 11 • (φ * X ^ 10) - (φ * X ^ 11) := by
  simp only [nsmul_eq_mul]
  push_cast
  ring

lemma expandRight :
    (12 * X ^ 4 * (9 + 416 * X + 1826 * X ^ 2 + 46 * X ^ 3 +
        291 * X ^ 4 - 78 * X ^ 5 + 10 * X ^ 6) : ℚ⟦X⟧) =
    108 • (X ^ 4) + 4992 • (X ^ 5) + 21912 • (X ^ 6)
       + 552 • (X ^ 7) + 3492 • (X ^ 8) - 936 • (X ^ 9)
       + 120 • (X ^ 10) := by
  simp only [nsmul_eq_mul]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
lemma gf :
    PowerSeries.mk a * (1 - X) ^ 11 =
      12 * X ^ 4 * (9 + 416 * X + 1826 * X ^ 2 + 46 * X ^ 3 +
        291 * X ^ 4 - 78 * X ^ 5 + 10 * X ^ 6) := by
  rw [expandLeft, expandRight]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hn : 11 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith only [rec11 n hn]
  · interval_cases n <;> norm_num [closed, P]

end ArcCount

theorem OMA.solution : type_of% @OMA.S_oeis_a147821_c2.main :=
  ⟨ArcCount.gf, fun n hn => ArcCount.rec11 n (by omega)⟩
