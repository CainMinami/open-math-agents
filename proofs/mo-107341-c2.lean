import OMAStatements.S_mo_107341_c2

open Finset OMA.S_mo_107341_c2

namespace CoverProof

/- 按顶点的出现次数重排双团中的费用。 -/
lemma incidence_sum {I T W : Type} [Fintype I] [DecidableEq I] [AddCommMonoid W]
    (F : Finset T) (side : T → Finset I) (c : I → W) :
    (∑ B ∈ F, ∑ i ∈ side B, c i) =
      ∑ i, (F.filter fun B => i ∈ side B).card • c i := by
  symm
  calc
    _ = ∑ i, ∑ B ∈ F, if i ∈ side B then c i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      rw [← sum_filter]
      simp

section Reduction
variable {n k : ℕ}

abbrev Tile (n k : ℕ) := Biclique (Option (Fin n)) (Fin (3 * k))

lemma budget_succ (n k a : ℕ) :
    budget n k a + 1 = (n + 1) * heavy n k a := by
  unfold budget heavy
  ring

/- 被选中的行附加公共顶点，右侧始终取完整三元组。 -/
def block (A : Matrix3 n k) (S : Finset (Fin n)) (i : Fin n) : Tile n k :=
  (if i ∈ S then {none, some i} else {some i}, A i)

lemma block_charge (A : Matrix3 n k) (sz : ∀ i, (A i).card = 3)
    (S : Finset (Fin n)) (a : ℕ) (i : Fin n) :
    charge a (rowCost n k a) (fun _ => k + 1) (block A S i) =
      a + heavy n k a + 3 * (k + 1) + if i ∈ S then 1 else 0 := by
  by_cases hi : i ∈ S <;> simp [block, charge, hi, rowCost, sz]
  omega

lemma block_weight (A : Matrix3 n k) (inj : Function.Injective A)
    (sz : ∀ i, (A i).card = 3) (S : Finset (Fin n)) (a : ℕ) :
    weight a (rowCost n k a) (fun _ => k + 1) (univ.image (block A S)) =
      n * (a + heavy n k a + 3 * (k + 1)) + S.card := by
  have hb : Function.Injective (block A S) := by
    intro i j h
    exact inj (congrArg Prod.snd h)
  unfold weight
  rw [sum_image hb.injOn]
  simp_rw [block_charge A sz S a]
  rw [sum_add_distrib, sum_const, sum_boole]
  simp

lemma build_cover (A : Matrix3 n k) (hk : 0 < k)
    (S : Finset (Fin n)) (hc : ∀ j, ∃ i ∈ S, j ∈ A i) :
    Covers (augmented A) (univ.image (block A S)) := by
  have mem (i : Fin n) : block A S i ∈ univ.image (block A S) :=
    mem_image_of_mem _ (mem_univ i)
  have self (i : Fin n) : some i ∈ (block A S i).1 := by
    unfold block
    split <;> simp
  have hub (i : Fin n) (hi : i ∈ S) : none ∈ (block A S i).1 := by
    simp [block, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · obtain ⟨i, hi, _⟩ := hc ⟨0, by omega⟩
      exact ⟨_, mem i, hub i hi⟩
    · exact ⟨_, mem i, self i⟩
  · intro j
    obtain ⟨i, _, hj⟩ := hc j
    exact ⟨_, mem i, hj⟩
  · rintro (_ | i) j hj
    · obtain ⟨u, hu, hju⟩ := hc j
      exact ⟨_, mem u, hub u hu, hju⟩
    · exact ⟨_, mem i, self i, hj⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    rintro (_ | u) hu
    · exact subset_univ _
    · have : u = i := by
        by_cases h : i ∈ S <;> simpa [block, h] using hu
      subst u
      exact Subset.rfl

/- 原始行的总出现次数多一次就会超过整个预算。 -/
lemma unique_rows (A : Matrix3 n k) (a : ℕ) (F : Finset (Tile n k))
    (cov : Covers (augmented A) F)
    (low : weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a) :
    ∀ i : Fin n, ∃ B ∈ F, some i ∈ B.1 ∧ ∀ D ∈ F, some i ∈ D.1 → D = B := by
  let count (i : Fin n) := (F.filter fun B => some i ∈ B.1).card
  have pos (i : Fin n) : 1 ≤ count i := by
    obtain ⟨B, hf, hi⟩ := cov.1 (some i)
    exact card_pos.mpr ⟨B, mem_filter.mpr ⟨hf, hi⟩⟩
  have bound : (∑ i, count i) * heavy n k a ≤ budget n k a := by
    refine le_trans ?_ low
    calc
      _ ≤ ∑ B ∈ F, ∑ u ∈ B.1, rowCost n k a u := by
        rw [incidence_sum F Prod.fst (rowCost n k a), Fintype.sum_option, sum_mul]
        apply Nat.le_add_left_of_le
        simp [count, rowCost]
      _ ≤ _ := by
        unfold weight
        refine sum_le_sum fun B _ => ?_
        unfold charge
        omega
  have cap : (∑ i, count i) ≤ n := by
    by_contra! ht
    have hu := Nat.mul_le_mul_right (heavy n k a) (show n + 1 ≤ ∑ i, count i from ht)
    rw [← budget_succ] at hu
    omega
  intro i
  have ce : count i = 1 := by
    by_contra he
    have hs : (∑ _i : Fin n, 1 : ℕ) < ∑ j, count j :=
      sum_lt_sum (fun j _ => pos j) ⟨i, mem_univ _, lt_of_le_of_ne (pos i) (Ne.symm he)⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    omega
  obtain ⟨B, hB⟩ := card_eq_one.mp ce
  have hm : B ∈ F.filter (fun D => some i ∈ D.1) := hB.symm ▸ mem_singleton_self B
  refine ⟨B, (mem_filter.mp hm).1, (mem_filter.mp hm).2, ?_⟩
  intro D hd hi
  have ht : D ∈ F.filter (fun C => some i ∈ C.1) := mem_filter.mpr ⟨hd, hi⟩
  rw [hB] at ht
  exact mem_singleton.mp ht

/- 每个原始行只出现一次，故该双团必须包含整行的邻域。
   邻域互异又保证它不能包含第二个原始行。 -/
lemma forced_blocks (A : Matrix3 n k) (inj : Function.Injective A)
    (a : ℕ) (F : Finset (Tile n k)) (cov : Covers (augmented A) F)
    (low : weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a) :
    ∃ S, univ.image (block A S) ⊆ F := by
  choose B hmem hself huniq using unique_rows A a F cov low
  have right (i : Fin n) : (B i).2 = A i := by
    refine Subset.antisymm (cov.2.2.2 _ (hmem i) _ (hself i)) ?_
    intro j hj
    obtain ⟨D, hd, hi, hj'⟩ := cov.2.2.1 (some i) j hj
    rwa [huniq i D hd hi] at hj'
  have left (i u : Fin n) : some u ∈ (B i).1 ↔ u = i := by
    refine ⟨fun hu => inj ?_, fun h => h.symm ▸ hself i⟩
    rw [← right u, ← right i, huniq u _ (hmem i) hu]
  let S := univ.filter fun i => none ∈ (B i).1
  have shape (i : Fin n) : block A S i = B i := by
    refine Prod.ext ?_ (right i).symm
    ext u
    cases u with
    | none =>
      have hs : i ∈ S ↔ none ∈ (B i).1 := by simp [S]
      by_cases h : i ∈ S <;> simp [block, h, ← hs]
    | some u =>
      by_cases h : i ∈ S <;> simp [block, h, left]
  refine ⟨S, ?_⟩
  intro D hd
  obtain ⟨i, _, rfl⟩ := mem_image.mp hd
  rw [shape]
  exact hmem i

lemma extract_cover (A : Matrix3 n k) (inj : Function.Injective A)
    (sz : ∀ i, (A i).card = 3) (a : ℕ) (F : Finset (Tile n k))
    (cov : Covers (augmented A) F)
    (low : weight a (rowCost n k a) (fun _ => k + 1) F ≤ budget n k a) :
    X3C A := by
  obtain ⟨S, sub⟩ := forced_blocks A inj a F cov low
  have hw := block_weight A inj sz S a
  have small : S.card ≤ k := by
    have le : weight a (rowCost n k a) (fun _ => k + 1) (univ.image (block A S)) ≤
        budget n k a := (sum_le_sum_of_subset sub).trans low
    rw [hw] at le
    unfold budget at le
    omega
  have allCols (j : Fin (3 * k)) : ∃ i ∈ S, j ∈ A i := by
    obtain ⟨D, hd, hn, hj⟩ := cov.2.2.1 none j (mem_univ _)
    have forced : D ∈ univ.image (block A S) := by
      by_contra extra
      have more : insert D (univ.image (block A S)) ⊆ F := insert_subset hd sub
      have le : weight a (rowCost n k a) (fun _ => k + 1)
          (insert D (univ.image (block A S))) ≤ budget n k a :=
        (sum_le_sum_of_subset more).trans low
      have pay : k + 1 ≤ charge a (rowCost n k a) (fun _ => k + 1) D := by
        unfold charge
        apply Nat.le_add_left_of_le
        exact single_le_sum (f := fun _ => k + 1) (fun _ _ => Nat.zero_le _) hj
      unfold weight at le hw
      rw [sum_insert extra, hw] at le
      unfold budget at le
      omega
    obtain ⟨i, _, rfl⟩ := mem_image.mp forced
    refine ⟨i, ?_, hj⟩
    by_contra hi
    simp [block, hi] at hn
  refine ⟨S, le_antisymm small ?_, allCols⟩
  have subU : univ ⊆ S.biUnion A := by
    intro j _
    exact mem_biUnion.mpr (allCols j)
  have le := (card_le_card subU).trans card_biUnion_le
  simp [sz] at le
  omega

lemma reduceX3C : X3CReduction := by
  intro n k a hk
  refine ⟨budget_succ n k a, ?_, ?_⟩
  · simp only [fixedBits, unaryBits, List.length_append, List.length_replicate,
      List.length_singleton, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
  intro A inj sz
  refine ⟨?_, ?_⟩
  · simp [decisionBits, fixedBits, augmented, rowCost, rowBits, List.ofFn_const]
  constructor
  · rintro ⟨S, hs, hc⟩
    refine ⟨_, build_cover A hk S hc, ?_⟩
    rw [block_weight A inj sz, hs]
    exact le_rfl
  · rintro ⟨F, cov, low⟩
    exact extract_cover A inj sz a F cov low

end Reduction

section Grouping
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

lemma grouped_covers (G : L → Finset R) : Covers G (grouped G) := by
  have row (i : L) : ∃ B ∈ grouped G, i ∈ B.1 ∧ B.2 = G i := by
    let s := univ.filter fun u => G u = G i
    have hi : i ∈ s := by simp [s]
    have hn : (s, G i) ≠ (∅, ∅) := by
      intro h
      have e : s = ∅ := congrArg Prod.fst h
      simp [e] at hi
    refine ⟨(s, G i), mem_erase.mpr ⟨hn, mem_insert_of_mem ?_⟩, hi, rfl⟩
    exact mem_image.mpr ⟨G i, mem_image_of_mem G (mem_univ i), rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨B, hb, hi, _⟩ := row i
    exact ⟨B, hb, hi⟩
  · intro j
    by_cases hj : ∃ i, j ∈ G i
    · obtain ⟨i, hi⟩ := hj
      obtain ⟨B, hb, _, he⟩ := row i
      exact ⟨B, hb, he.symm ▸ hi⟩
    · have e : transpose G j = ∅ := by
        ext i
        simp [transpose, show j ∉ G i from fun h => hj ⟨i, h⟩]
      let I := univ.filter fun v => transpose G v = ∅
      have hm : j ∈ I := mem_filter.mpr ⟨mem_univ _, e⟩
      refine ⟨(∅, I), mem_erase.mpr ⟨?_, mem_insert_self _ _⟩, hm⟩
      intro he
      have hem : I = ∅ := congrArg Prod.snd he
      simp [hem] at hm
  · intro i j hj
    obtain ⟨B, hb, hi, he⟩ := row i
    exact ⟨B, hb, hi, he.symm ▸ hj⟩
  · intro B hb i hi
    unfold grouped at hb
    rcases mem_insert.mp (mem_erase.mp hb).2 with rfl | h
    · simp at hi
    · obtain ⟨s, _, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2.ge

lemma grouped_size (G : L → Finset R) :
    (grouped G).card ≤ (patterns G).card + 1 := by
  unfold grouped
  exact card_erase_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

omit [Fintype R] in
lemma swap_covers (G : L → Finset R) (F : Finset (Biclique R L))
    (h : Covers (transpose G) F) : Covers G (F.image Prod.swap) := by
  have sw (B : Biclique R L) (hb : B ∈ F) : B.swap ∈ F.image Prod.swap :=
    mem_image_of_mem _ hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨B, hb, hi⟩ := h.2.1 i
    exact ⟨_, sw B hb, hi⟩
  · intro j
    obtain ⟨B, hb, hj⟩ := h.1 j
    exact ⟨_, sw B hb, hj⟩
  · intro i j hj
    obtain ⟨B, hb, hv, hu⟩ := h.2.2.1 j i (mem_filter.mpr ⟨mem_univ _, hj⟩)
    exact ⟨_, sw B hb, hu, hv⟩
  · intro B hb i hi j hj
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp (h.2.2.2 D hd j hj hi)).2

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
  let parts := fun S : Finset (Biclique L R) => S.biUnion Prod.snd
  have sub : patterns G ⊆ F.powerset.image parts := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    refine mem_image.mpr ⟨F.filter (fun B => i ∈ B.1),
      mem_powerset.mpr (filter_subset _ _), ?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨B, hb, hB⟩ := mem_biUnion.mp hj
      obtain ⟨hf, hi⟩ := mem_filter.mp hb
      exact h.2.2.2 B hf i hi hB
    · intro hj
      obtain ⟨B, hb, hi, hB⟩ := h.2.2.1 i j hj
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hb, hi⟩, hB⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_powerset F).le)

end Grouping

section Charges
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

lemma real_charge (F : Finset (Biclique L R)) (a : ℝ) (l : L → ℝ) (r : R → ℝ) :
    weight a l r F =
      F.card * a + (∑ i, ((F.filter fun B => i ∈ B.1).card : ℝ) * l i) +
        ∑ j, ((F.filter fun B => j ∈ B.2).card : ℝ) * r j := by
  unfold weight charge
  rw [sum_add_distrib, sum_add_distrib, sum_const, incidence_sum F Prod.fst l,
    incidence_sum F Prod.snd r]
  simp only [nsmul_eq_mul]

/- 合并后每个中心只计费一次，非孤立的另一侧顶点至多按其度数计费。 -/
lemma left_once (G : L → Finset R) (i : L) :
    ((grouped G).filter fun B => i ∈ B.1).card ≤ 1 := by
  let blockOf := fun s : Finset R => (univ.filter (fun u => G u = s), s)
  have eq (B : Biclique L R) (hb : B ∈ (grouped G).filter fun C => i ∈ C.1) :
      B = blockOf (G i) := by
    obtain ⟨hf, hi⟩ := mem_filter.mp hb
    unfold grouped at hf
    rcases mem_insert.mp (mem_erase.mp hf).2 with rfl | h
    · simp at hi
    · obtain ⟨s, _, rfl⟩ := mem_image.mp h
      exact congrArg blockOf (mem_filter.mp hi).2.symm
  exact card_le_one.mpr fun B hb D hd => (eq B hb).trans (eq D hd).symm

lemma right_degree (G : L → Finset R) (j : R) :
    ((grouped G).filter fun B => j ∈ B.2).card ≤ max 1 (transpose G j).card := by
  let I := univ.filter fun v => transpose G v = ∅
  let blockOf := fun s : Finset R => (univ.filter (fun u => G u = s), s)
  let pool : Finset (Biclique L R) :=
    if transpose G j = ∅ then {(∅, I)} else (transpose G j).image (fun i => blockOf (G i))
  have sub : (grouped G).filter (fun B => j ∈ B.2) ⊆ pool := by
    intro B hb
    obtain ⟨hf, hj⟩ := mem_filter.mp hb
    unfold grouped at hf
    rcases mem_insert.mp (mem_erase.mp hf).2 with rfl | h
    · have e : transpose G j = ∅ := (mem_filter.mp hj).2
      simp [pool, e, I]
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      have hi : i ∈ transpose G j := mem_filter.mpr ⟨mem_univ _, hj⟩
      have ne : transpose G j ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i, hi⟩
      unfold pool
      rw [if_neg ne]
      exact mem_image.mpr ⟨i, hi, rfl⟩
  apply (card_le_card sub).trans
  unfold pool
  split
  · rw [card_singleton]
    exact le_max_left _ _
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
      unfold weight
      rw [sum_image (show Function.Injective (@Prod.swap (Finset R) (Finset L)) from
        fun _ _ he => by simpa using congrArg Prod.swap he).injOn]
      refine sum_congr rfl fun B _ => ?_
      simp only [charge, Prod.fst_swap, Prod.snd_swap]
      exact add_right_comm _ _ _
    have tt : transpose (transpose G) = G := by
      funext i
      ext j
      simp [transpose]
    rw [sw, min_eq_right (le_of_not_ge h), add_right_comm]
    have ht := grouped_bound (transpose G) a r l ha hr hl
    rw [tt] at ht
    exact ht

lemma by_width (G : L → Finset R) (F : Finset (Biclique L R)) (h : Covers G F)
    (a : ℝ) (l : L → ℝ) (r : R → ℝ)
    (ha : 0 ≤ a) (hl : ∀ i, 0 ≤ l i) (hr : ∀ j, 0 ≤ r j) :
    weight a l r (approx G) ≤ ((width G : ℝ) + 1) * weight a l r F := by
  by_cases hf : F.Nonempty
  · have cmp (p q : ℕ) (hp : p ≤ (approx G).card) (hq : 0 < q)
        (x : ℝ) (hx : 0 ≤ x) :
        (p : ℝ) * x ≤ ((width G : ℝ) + 1) * (q * x) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hx
      have hnat : p ≤ (width G + 1) * q :=
        (hp.trans (approx_valid G).2).trans (Nat.le_mul_of_pos_right _ hq)
      exact_mod_cast hnat
    rw [real_charge, real_charge, mul_add, mul_add, mul_sum, mul_sum]
    refine add_le_add (add_le_add (cmp _ _ le_rfl (card_pos.mpr hf) _ ha) ?_) ?_
    · refine sum_le_sum fun i _ => cmp _ _ (card_filter_le _ _) ?_ _ (hl i)
      obtain ⟨B, hb, hi⟩ := h.1 i
      exact card_pos.mpr ⟨B, mem_filter.mpr ⟨hb, hi⟩⟩
    · refine sum_le_sum fun j _ => cmp _ _ (card_filter_le _ _) ?_ _ (hr j)
      obtain ⟨B, hb, hj⟩ := h.2.1 j
      exact card_pos.mpr ⟨B, mem_filter.mpr ⟨hb, hj⟩⟩
  · have : IsEmpty L := ⟨fun i => by
      obtain ⟨B, hb, _⟩ := h.1 i
      exact hf ⟨B, hb⟩⟩
    have : IsEmpty R := ⟨fun j => by
      obtain ⟨B, hb, _⟩ := h.2.1 j
      exact hf ⟨B, hb⟩⟩
    have he : F = ∅ := not_nonempty_iff_eq_empty.mp hf
    simp [he, approx, grouped, patterns, weight]

lemma guarantee (G : L → Finset R) : Guarantee G := by
  obtain ⟨valid, size⟩ := approx_valid G
  refine ⟨valid, size, ?_, ?_⟩
  · exact min_le_min (card_image_le.trans (card_univ.le)) (card_image_le.trans (card_univ.le))
  · intro F h
    refine ⟨?_, (min_le_left _ _).trans (patterns_bound G F h), ?_⟩
    · simp [weight, charge]
    · intro a l r ha hl hr
      exact ⟨by_width G F h a l r ha hl hr, by_degree G a l r ha hl hr⟩

lemma optimum (G : L → Finset R) (W : Type) [AddCommMonoid W] [LinearOrder W]
    (a : W) (l : L → W) (r : R → W) :
    (minimizers G a l r).Nonempty ∧
    ∀ F, F ∈ minimizers G a l r ↔
      Covers G F ∧ ∀ H, Covers G H → weight a l r F ≤ weight a l r H := by
  let pool := univ.filter (Covers G)
  have hp : pool.Nonempty :=
    ⟨approx G, mem_filter.mpr ⟨mem_univ _, (approx_valid G).1⟩⟩
  obtain ⟨F, hf, hm⟩ := exists_min_image pool (weight a l r) hp
  refine ⟨⟨F, mem_filter.mpr ⟨hf, hm⟩⟩, ?_⟩
  intro H
  simp [minimizers]

end Charges
end CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_107341_c2.main := by
  refine ⟨CoverProof.reduceX3C, ?_⟩
  intro L R _ _ _ _ G
  exact ⟨CoverProof.guarantee G, CoverProof.optimum G⟩
