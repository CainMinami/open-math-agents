import OMAStatements.S_mo_107341_c2

namespace CoverProof

open Finset OMA.S_mo_107341_c2

/- 按顶点的出现次数重排双团中的费用。 -/
lemma incidence_sum {I T W : Type} [Fintype I] [DecidableEq I] [AddCommMonoid W]
    (F : Finset T) (side : T → Finset I) (c : I → W) :
    (∑ B ∈ F, ∑ i ∈ side B, c i) =
      ∑ i, (F.filter fun B => i ∈ side B).card • c i := by
  simp_rw [← sum_const]
  exact sum_comm' fun _ _ => by simp

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

lemma real_charge {W : Type} [Semiring W] (F : Finset (Biclique L R)) (a : W) (l : L → W)
    (r : R → W) :
    weight a l r F =
      F.card * a + (∑ i, ((F.filter fun B => i ∈ B.1).card : W) * l i) +
        ∑ j, ((F.filter fun B => j ∈ B.2).card : W) * r j := by
  simp [weight, charge, sum_add_distrib, incidence_sum F Prod.fst, incidence_sum F Prod.snd]

variable {n k : ℕ}

abbrev Tile (n k : ℕ) := Biclique (Option (Fin n)) (Fin (3 * k))

lemma budget_succ (n k a : ℕ) :
    budget n k a + 1 = (n + 1) * heavy n k a := by
  unfold budget heavy
  ring

/- 被选中的行附加公共顶点，右侧始终取完整三元组。 -/
def block (A : Matrix3 n k) (S : Finset (Fin n)) (i : Fin n) : Tile n k :=
  (insert (some i) (if i ∈ S then {none} else ∅), A i)

lemma block_weight (A : Matrix3 n k) (inj : Function.Injective A)
    (sz : ∀ i, (A i).card = 3) (S : Finset (Fin n)) (a : ℕ) :
    weight a (rowCost n k a) (fun _ => k + 1) (univ.image (block A S)) =
      n * (a + heavy n k a + 3 * (k + 1)) + S.card := by
  rw [weight, sum_image (Function.Injective.of_comp (f := Prod.snd) (g := block A S) inj).injOn]
  trans ∑ i, (a + heavy n k a + 3 * (k + 1) + if i ∈ S then 1 else 0)
  · refine sum_congr rfl fun i _ => ?_
    unfold charge block
    split <;> simp [rowCost, sz] <;> omega
  · simp [sum_add_distrib]

lemma build_cover (A : Matrix3 n k) (hk : 0 < k)
    (S : Finset (Fin n)) (hc : ∀ j, ∃ i ∈ S, j ∈ A i) :
    Covers (augmented A) (univ.image (block A S)) := by
  simp only [Covers, exists_mem_image, forall_mem_image, mem_univ, true_and, true_implies]
  refine ⟨?_, fun j => (hc j).imp fun _ => And.right, ?_, ?_⟩
  · rintro (_ | i)
    · obtain ⟨i, hi, _⟩ := hc ⟨0, by omega⟩
      exact ⟨i, by simp [block, hi]⟩
    · exact ⟨i, mem_insert_self _ _⟩
  · rintro (_ | i) j hj
    · obtain ⟨u, hu, hju⟩ := hc j
      exact ⟨u, by simp [block, hu], hju⟩
    · exact ⟨i, mem_insert_self _ _, hj⟩
  · rintro i (_ | u) hu
    · exact subset_univ _
    · obtain rfl : u = i := by simpa [block, mem_ite] using hu
      exact Subset.rfl

/- 原始行的总出现次数多一次就会超过整个预算。 -/
lemma unique_rows (A : Matrix3 n k) (a : ℕ) (F : Finset (Tile n k))
    (cov : Covers (augmented A) F)
    (low : weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a) :
    ∀ i : Fin n, ∃ B ∈ F, some i ∈ B.1 ∧ ∀ D ∈ F, some i ∈ D.1 → D = B := by
  let count (i : Fin n) := (F.filter fun B => some i ∈ B.1).card
  have pos (i : Fin n) : 1 ≤ count i := card_pos.mpr (filter_nonempty_iff.mpr (cov.1 _))
  have bound : (∑ i, count i) * heavy n k a ≤ budget n k a := by
    rw [real_charge, Fintype.sum_option] at low
    refine le_trans ?_ low
    simp [count, rowCost, sum_mul]
    exact le_add_right (le_add_left le_add_self)
  have cap := Nat.lt_of_mul_lt_mul_right
    ((Nat.lt_succ_of_le bound).trans_eq (budget_succ n k a))
  intro i
  have ce := (sum_eq_sum_iff_of_le fun j _ => pos j).mp
    ((sum_le_sum fun j _ => pos j).antisymm (by simpa using Nat.le_of_lt_succ cap)) i (mem_univ i)
  simpa [count, card_eq_one, eq_singleton_iff_unique_mem, and_assoc] using ce.symm

/- 每个原始行只出现一次，故该双团必须包含整行的邻域。
   邻域互异又保证它不能包含第二个原始行。 -/
lemma forced_blocks (A : Matrix3 n k) (inj : Function.Injective A)
    (a : ℕ) (F : Finset (Tile n k)) (cov : Covers (augmented A) F)
    (low : weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a) :
    ∃ S, univ.image (block A S) ⊆ F := by
  choose B hmem hself huniq using unique_rows A a F cov low
  have right (i : Fin n) : (B i).2 = A i := by
    refine Subset.antisymm (cov.2.2.2 _ (hmem i) _ (hself i)) fun j hj => ?_
    obtain ⟨D, hd, hi, hj'⟩ := cov.2.2.1 (some i) j hj
    rwa [huniq i D hd hi] at hj'
  have left (i u : Fin n) : some u ∈ (B i).1 ↔ u = i := by
    refine ⟨fun hu => inj ?_, fun h => h.symm ▸ hself i⟩
    rw [← right u, ← right i, huniq u _ (hmem i) hu]
  refine ⟨univ.filter fun i => none ∈ (B i).1, image_subset_iff.mpr fun i _ => ?_⟩
  convert hmem i
  refine Prod.ext ?_ (right i).symm
  ext (_ | u) <;> simp [block, mem_ite, left]

lemma extract_cover (A : Matrix3 n k) (inj : Function.Injective A)
    (sz : ∀ i, (A i).card = 3) (a : ℕ) (F : Finset (Tile n k))
    (cov : Covers (augmented A) F)
    (low : weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a) :
    X3C A := by
  obtain ⟨S, sub⟩ := forced_blocks A inj a F cov low
  have hw := block_weight A inj sz S a
  simp only [weight, budget] at hw low
  have allCols (j : Fin (3 * k)) : ∃ i ∈ S, j ∈ A i := by
    obtain ⟨D, hd, hn, hj⟩ := cov.2.2.1 none j (mem_univ _)
    have forced : D ∈ univ.image (block A S) := by
      by_contra extra
      have le := (sum_le_sum_of_subset (insert_subset hd sub)).trans low
      have pay : k + 1 ≤ charge a (rowCost n k a) (fun _ => k + 1) D :=
        Nat.le_add_left_of_le (single_le_sum (f := fun _ => k + 1) (fun _ _ => Nat.zero_le _) hj)
      rw [sum_insert extra, hw] at le
      omega
    obtain ⟨i, _, rfl⟩ := mem_image.mp forced
    exact ⟨i, by_contra fun hi => by simp [block, hi] at hn, hj⟩
  have h1 := (sum_le_sum_of_subset sub).trans low
  rw [hw] at h1
  have h2 := (card_le_card (show univ ⊆ S.biUnion A from
    fun j _ => mem_biUnion.mpr (allCols j))).trans card_biUnion_le
  simp [sz] at h2
  exact ⟨S, by omega, allCols⟩

lemma reduceX3C : X3CReduction := by
  intro n k a hk
  refine ⟨budget_succ n k a, by
    simp [fixedBits, unaryBits]
    ring, fun A inj sz =>
    ⟨by simp [decisionBits, fixedBits, augmented, rowCost, rowBits, List.ofFn_const], ?_,
      fun ⟨F, cov, low⟩ => extract_cover A inj sz a F cov low⟩⟩
  rintro ⟨S, hs, hc⟩
  exact ⟨_, build_cover A hk S hc, by
    rw [block_weight A inj sz, hs]
    rfl⟩

lemma of_mem {G : L → Finset R} {B} (h : B ∈ grouped G) :
    B = (∅, univ.filter fun j => transpose G j = ∅) ∨
      ∃ i, (univ.filter (fun u => G u = G i), G i) = B := by
  simpa [patterns] using (mem_erase.mp h).2

lemma grouped_covers (G : L → Finset R) : Covers G (grouped G) := by
  have row (i : L) : ∃ B ∈ grouped G, i ∈ B.1 ∧ B.2 = G i := by
    have hi : i ∈ univ.filter fun u => G u = G i := by simp
    exact ⟨(_, G i), mem_erase.mpr ⟨ne_of_apply_ne Prod.fst (ne_empty_of_mem hi),
      mem_insert_of_mem (mem_image_of_mem _ (mem_image_of_mem G (mem_univ i)))⟩, hi, rfl⟩
  refine ⟨fun i => let ⟨B, hb, h, _⟩ := row i; ⟨B, hb, h⟩, fun j => ?_,
    fun i j hj => let ⟨B, hb, h, e⟩ := row i; ⟨B, hb, h, e.symm ▸ hj⟩, fun B hb i hi => ?_⟩
  · by_cases hj : ∃ i, j ∈ G i
    · obtain ⟨i, hi⟩ := hj
      obtain ⟨B, hb, _, e⟩ := row i
      exact ⟨B, hb, e.symm ▸ hi⟩
    · have hm : j ∈ univ.filter fun v => transpose G v = ∅ := by
        simpa [transpose, filter_eq_empty_iff] using not_exists.mp hj
      exact ⟨(∅, _), mem_erase.mpr ⟨ne_of_apply_ne Prod.snd (ne_empty_of_mem hm),
        mem_insert_self _ _⟩, hm⟩
  · obtain rfl | ⟨u, rfl⟩ := of_mem hb
    · simp at hi
    · exact (mem_filter.mp hi).2.ge

lemma grouped_size (G : L → Finset R) :
    (grouped G).card ≤ (patterns G).card + 1 := by
  unfold grouped
  exact card_erase_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

omit [Fintype R] in
lemma swap_covers (G : L → Finset R) (F : Finset (Biclique R L))
    (h : Covers (transpose G) F) : Covers G (F.image Prod.swap) := by
  simp only [Covers, exists_mem_image, forall_mem_image]
  refine ⟨h.2.1, h.1, fun i j hj => ?_, fun D hd i hi j hj =>
    (mem_filter.mp (h.2.2.2 D hd j hj hi)).2⟩
  obtain ⟨B, hb, hv, hu⟩ := h.2.2.1 j i (mem_filter.mpr ⟨mem_univ _, hj⟩)
  exact ⟨B, hb, hu, hv⟩

lemma approx_valid (G : L → Finset R) :
    Covers G (approx G) ∧ (approx G).card ≤ width G + 1 := by
  unfold approx width
  split
  · rename_i h
    rw [min_eq_left h]
    exact ⟨grouped_covers G, grouped_size G⟩
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    exact ⟨swap_covers G _ (grouped_covers _), card_image_le.trans (grouped_size _)⟩

/- 一行的邻域就是含该行的双团的右侧之并。 -/
omit [Fintype R] in
lemma patterns_bound (G : L → Finset R) (F : Finset (Biclique L R)) (h : Covers G F) :
    (patterns G).card ≤ 2 ^ F.card := by
  have sub : patterns G ⊆ F.powerset.image fun S => S.biUnion Prod.snd := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    refine mem_image.mpr ⟨F.filter (fun B => i ∈ B.1), mem_powerset.mpr (filter_subset _ _),
      Subset.antisymm (biUnion_subset.mpr fun B hb => ?_) fun j hj => ?_⟩
    · obtain ⟨hf, hi⟩ := mem_filter.mp hb
      exact h.2.2.2 B hf i hi
    · obtain ⟨B, hb, hi, hB⟩ := h.2.2.1 i j hj
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hb, hi⟩, hB⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_powerset F).le)

/- 合并后每个中心只计费一次，非孤立的另一侧顶点至多按其度数计费。 -/
lemma left_once (G : L → Finset R) (i : L) :
    ((grouped G).filter fun B => i ∈ B.1).card ≤ 1 := by
  have eq (B) (hb : B ∈ (grouped G).filter fun C => i ∈ C.1) :
      B = (univ.filter (fun u => G u = G i), G i) := by
    obtain ⟨hf, hi⟩ := mem_filter.mp hb
    obtain rfl | ⟨u, rfl⟩ := of_mem hf
    · simp at hi
    · rw [(mem_filter.mp hi).2]
  exact card_le_one.mpr fun B hb D hd => (eq B hb).trans (eq D hd).symm

lemma right_degree (G : L → Finset R) (j : R) :
    ((grouped G).filter fun B => j ∈ B.2).card ≤ max 1 (transpose G j).card := by
  have sub : (grouped G).filter (fun B => j ∈ B.2) ⊆
      if transpose G j = ∅ then {(∅, univ.filter fun v => transpose G v = ∅)}
      else (transpose G j).image fun i => (univ.filter (fun u => G u = G i), G i) := by
    intro B hb
    obtain ⟨hf, hj⟩ := mem_filter.mp hb
    obtain rfl | ⟨i, rfl⟩ := of_mem hf
    · rw [if_pos (mem_filter.mp hj).2]
      exact mem_singleton_self _
    · have hi : i ∈ transpose G j := mem_filter.mpr ⟨mem_univ _, hj⟩
      rw [if_neg (ne_empty_of_mem hi)]
      exact mem_image_of_mem _ hi
  refine (card_le_card sub).trans ?_
  split
  · exact le_max_left _ _
  · exact card_image_le.trans (le_max_right _ _)

lemma grouped_bound (G : L → Finset R) (a : ℝ) (l : L → ℝ) (r : R → ℝ)
    (ha : 0 ≤ a) (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j) :
    weight a l r (grouped G) ≤ ((patterns G).card + 1 : ℝ) * a +
      (∑ i, (max 1 (G i).card : ℕ) * l i) +
      ∑ j, (max 1 (transpose G j).card : ℕ) * r j := by
  rw [real_charge]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast grouped_size G) ha
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hl i)
    exact Nat.cast_le.mpr ((left_once G i).trans (le_max_left _ _))
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hr j)
    exact Nat.cast_le.mpr (right_degree G j)

lemma by_degree (G : L → Finset R) (a : ℝ) (l : L → ℝ) (r : R → ℝ)
    (ha : 0 ≤ a) (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j) :
    weight a l r (approx G) ≤ degreeBound G a l r := by
  unfold approx degreeBound width
  split
  · rename_i h
    rw [min_eq_left h]
    exact grouped_bound G a l r ha hl hr
  · rename_i h
    have sw (F : Finset (Biclique R L)) :
        weight a l r (F.image Prod.swap) = weight a r l F := by
      rw [weight, sum_image Prod.swap_injective.injOn]
      exact sum_congr rfl fun B _ => add_right_comm _ _ _
    have tt : transpose (transpose G) = G := by
      ext
      simp [transpose]
    rw [sw, min_eq_right (le_of_not_ge h), add_right_comm]
    simpa only [tt] using grouped_bound (transpose G) a r l ha hr hl

lemma by_width (G : L → Finset R) (F : Finset (Biclique L R)) (h : Covers G F)
    (a : ℝ) (l : L → ℝ) (r : R → ℝ)
    (ha : 0 ≤ a) (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j) :
    weight a l r (approx G) ≤ ((width G : ℝ) + 1) * weight a l r F := by
  by_cases hf : F.Nonempty
  · have cmp (p q : ℕ) (hp : p ≤ (approx G).card) (hq : 0 < q)
        (x : ℝ) (hx : 0 ≤ x) :
        (p : ℝ) * x ≤ ((width G : ℝ) + 1) * (q * x) := by
      rw [← mul_assoc]
      gcongr
      exact_mod_cast (hp.trans (approx_valid G).2).trans (Nat.le_mul_of_pos_right _ hq)
    simp only [real_charge, mul_add, mul_sum]
    exact add_le_add (add_le_add (cmp _ _ le_rfl (card_pos.mpr hf) _ ha)
      (sum_le_sum fun i _ => cmp _ _ (card_filter_le _ _)
        (card_pos.mpr (filter_nonempty_iff.mpr (h.1 i))) _ (hl i)))
      (sum_le_sum fun j _ => cmp _ _ (card_filter_le _ _)
        (card_pos.mpr (filter_nonempty_iff.mpr (h.2.1 j))) _ (hr j))
  · obtain rfl := not_nonempty_iff_eq_empty.mp hf
    have : IsEmpty L := ⟨fun i => by simpa using h.1 i⟩
    have : IsEmpty R := ⟨fun j => by simpa using h.2.1 j⟩
    simp [approx, grouped, patterns, weight]

lemma guarantee (G : L → Finset R) : Guarantee G :=
  ⟨(approx_valid G).1, (approx_valid G).2, min_le_min card_image_le card_image_le,
    fun F h => ⟨by simp [weight, charge], (min_le_left _ _).trans (patterns_bound G F h),
      fun a l r ha hl hr => ⟨by_width G F h a l r ha hl hr, by_degree G a l r ha hl hr⟩⟩⟩

lemma optimum (G : L → Finset R) (W : Type) [AddCommMonoid W] [LinearOrder W]
    (a : W) (l : L → W) (r : R → W) :
    (minimizers G a l r).Nonempty ∧
    ∀ F, F ∈ minimizers G a l r ↔
      Covers G F ∧ ∀ H, Covers G H → weight a l r F ≤ weight a l r H := by
  obtain ⟨F, hf, hm⟩ := exists_min_image (univ.filter (Covers G)) (weight a l r)
    ⟨approx G, by simp [(approx_valid G).1]⟩
  exact ⟨⟨F, mem_filter.mpr ⟨hf, hm⟩⟩, fun H => by simp [minimizers]⟩

end CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_107341_c2.main := by
  refine ⟨CoverProof.reduceX3C, ?_⟩
  intro L R _ _ _ _ G
  exact ⟨CoverProof.guarantee G, CoverProof.optimum G⟩
