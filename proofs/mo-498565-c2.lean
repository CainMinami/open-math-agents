import OMAStatements.S_mo_498565_c2

namespace OMA.S_mo_498565_c2
open Finset

variable {n d : ℕ} {B : Board n} {L : List (Row n)} {p : Row n}

def matchesOn (B : Board n) : Finset (Row n) :=
  univ.filter fun p => ∀ i, p i ∈ B i

@[simp] lemma mem_match : p ∈ matchesOn B ↔ ∀ i, p i ∈ B i := by
  simp [matchesOn]

/- 对缺失符号做容斥。 -/
lemma score_eq (B : Board n) : score B = (matchesOn B).card := by
  let bad := fun j : Fin n => (univ : Finset (Fin n → Fin n)).filter fun f => ∀ i, f i ≠ j
  let ok := fun f : Fin n → Fin n => ∀ i, f i ∈ B i
  let weight := fun f : Fin n → Fin n => if ok f then (1 : ℤ) else 0
  have sub (T : Finset (Fin n)) :
      ∑ f ∈ T.inf bad, weight f = ∏ i, ((B i \ T).card : ℤ) := by
    have he : (T.inf bad).filter ok = Fintype.piFinset (fun i => B i \ T) := by
      ext f
      simp only [mem_filter, mem_inf, bad, mem_univ, true_and, ok, Fintype.mem_piFinset,
        mem_sdiff]
      constructor
      · exact fun h i => ⟨h.2 i, fun hf => h.1 _ hf i rfl⟩
      · exact fun h => ⟨fun j hj i e => (h i).2 (e.symm ▸ hj), fun i => (h i).1⟩
    unfold weight
    rw [sum_boole, he, Fintype.card_piFinset, Nat.cast_prod]
  have he : (univ.inf fun j => (bad j)ᶜ).filter ok =
      (matchesOn B).image (fun p : Row n => (p : Fin n → Fin n)) := by
    ext f
    simp only [mem_filter, mem_inf, mem_compl, bad, mem_univ, true_and, not_forall,
      not_not, forall_true_left, mem_image, mem_match]
    constructor
    · rintro ⟨hs, hf⟩
      exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, hf, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.surjective, hp⟩
  have hinj : Function.Injective (fun p : Row n => (p : Fin n → Fin n)) :=
    fun _ _ h => Equiv.ext (congrFun h)
  unfold score
  have inc := inclusion_exclusion_sum_inf_compl univ bad weight
  simp only [zsmul_eq_mul, Int.cast_id, sub] at inc
  rw [← inc]
  unfold weight
  rw [sum_boole, he, card_image_of_injective _ hinj, Int.toNat_natCast]

def free (L : List (Row n)) : Board n :=
  fun i => univ.filter fun j => ∀ q ∈ L, j ≠ q i

def dropRow (B : Board n) (p : Row n) : Board n :=
  fun i => (B i).erase (p i)

lemma free_cons (p : Row n) (L : List (Row n)) : free (p :: L) = dropRow (free L) p := by
  funext i
  ext j
  simp [free, dropRow]

lemma fresh_iff : Fresh L p ↔ p ∈ matchesOn (free L) := by
  simp only [Fresh, mem_match, free, mem_filter, mem_univ, true_and]
  exact ⟨fun h i q hq => h q hq i, fun h q hq i => h i q hq⟩

lemma latin_cons : Latin (p :: L) ↔ Fresh L p ∧ Latin L := by
  simp [Latin, Fresh, List.pairwise_cons]

lemma ext_eq (L : List (Row n)) : extensions L = (matchesOn (free L)).card := by
  unfold extensions
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, ← fresh_iff]
  rfl

lemma board_iff : B ∈ boards n d ↔ (∀ i, (B i).card = d) ∧
    ∀ j, (univ.filter fun i => j ∈ B i).card = d := by
  simp [boards, Fintype.mem_piFinset]

def Hall (B : Board n) : Prop := ∀ s : Finset (Fin n), s.card ≤ (s.biUnion B).card

lemma Hall.exists_match (h : Hall B) : (matchesOn B).Nonempty := by
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp h
  exact ⟨Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩, mem_match.mpr hf⟩

lemma hall_of_board (h : B ∈ boards n d) (hd : 0 < d) : Hall B := by
  obtain ⟨hr, hc⟩ := board_iff.mp h
  intro s
  apply Nat.le_of_mul_le_mul_right _ hd
  apply card_mul_le_card_mul (fun i j => j ∈ B i)
  · intro i hi
    rw [← hr i]
    apply card_le_card
    exact fun j hj => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hj⟩, hj⟩
  · intro j _
    rw [← hc j]
    exact card_le_card (filter_subset_filter _ (subset_univ s))

lemma drop_board (h : B ∈ boards n d) (hp : p ∈ matchesOn B) :
    dropRow B p ∈ boards n (d-1) := by
  obtain ⟨hr, hc⟩ := board_iff.mp h
  apply board_iff.mpr
  constructor
  · intro i
    rw [dropRow, card_erase_of_mem (mem_match.mp hp i), hr]
  · intro j
    have eq : (univ.filter fun i => j ∈ dropRow B p i) =
        (univ.filter fun i => j ∈ B i).erase (p.symm j) := by
      ext i
      simp [dropRow, p.eq_symm_apply, ne_comm]
    rw [eq, card_erase_of_mem, hc]
    exact mem_filter.mpr ⟨mem_univ _, by simpa using mem_match.mp hp (p.symm j)⟩

lemma regular (h : Latin L) : free L ∈ boards n (n-L.length) := by
  induction L with
  | nil => simp [board_iff, free]
  | cons p L ih =>
    obtain ⟨hp, hl⟩ := latin_cons.mp h
    rw [free_cons, List.length_cons, ← Nat.sub_sub]
    exact drop_board (ih hl) (fresh_iff.mp hp)

lemma compl_board (h : B ∈ boards n d) : (fun i => (B i)ᶜ) ∈ boards n (n-d) := by
  obtain ⟨hr, hc⟩ := board_iff.mp h
  apply board_iff.mpr
  refine ⟨by simp [card_compl, hr], fun j => ?_⟩
  have e : (univ.filter fun i => j ∈ (B i)ᶜ) = (univ.filter fun i => j ∈ B i)ᶜ := by
    ext; simp
  rw [e, card_compl, hc, Fintype.card_fin]

/- 从补图逐次移去完美匹配，构造实现指定可用位置矩阵的拉丁矩形。 -/
set_option maxHeartbeats 600000 in
lemma realize {k : ℕ} (hk : k ≤ n) (h : B ∈ boards n (n-k)) :
    ∃ L : List (Row n), L.length = k ∧ Latin L ∧ free L = B := by
  induction k generalizing B with
  | zero =>
    refine ⟨[], rfl, by simp [Latin], ?_⟩
    funext i
    have hi := (board_iff.mp h).1 i
    rw [(card_eq_iff_eq_univ (B i)).mp (show (B i).card = Fintype.card (Fin n) by simpa using hi)]
    simp [free]
  | succ k ih =>
    let C := fun i => (B i)ᶜ
    have hc : C ∈ boards n (k+1) := by
      simpa only [Nat.sub_sub_self hk] using compl_board h
    obtain ⟨p, hp⟩ := (hall_of_board hc (by omega)).exists_match
    have hd : (fun i => (dropRow C p i)ᶜ) ∈ boards n (n-k) := by
      have hx := compl_board (drop_board hc hp)
      simpa only [Nat.add_sub_cancel] using hx
    obtain ⟨L, hl, ha, e⟩ := ih (by omega) hd
    refine ⟨p :: L, by simp [hl], latin_cons.mpr ⟨fresh_iff.mpr ?_, ha⟩, ?_⟩
    · rw [e]
      simp [mem_match, dropRow]
    · rw [free_cons, e]
      funext i
      ext j
      have hx : p i ∉ B i := mem_compl.mp (mem_match.mp hp i)
      by_cases hj : j = p i <;> simp [dropRow, C, hj, hx]

lemma child_iff {A : Board n} :
    A ∈ children (free L) ↔ ∃ p, Fresh L p ∧ free (p :: L) = A := by
  rw [children, mem_image]
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨hd, hs⟩ := mem_filter.mp hD
    obtain ⟨p, hp⟩ := (hall_of_board hd (by decide)).exists_match
    refine ⟨p, fresh_iff.mpr (mem_match.mpr fun i => hs i (mem_match.mp hp i)), ?_⟩
    rw [free_cons]
    funext i
    have e : D i = {p i} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp ((board_iff.mp hd).1 i)
      have hei : p i = a := by simpa [ha] using mem_match.mp hp i
      rw [ha, hei]
    ext j
    simp [dropRow, e, and_comm]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i => {p i}, mem_filter.mpr ⟨board_iff.mpr ⟨by simp, ?_⟩, ?_⟩, ?_⟩
    · intro j
      have e : (univ.filter fun i => j ∈ ({p i} : Finset (Fin n))) = {p.symm j} := by
        ext i
        simp [eq_comm (a := j), p.eq_symm_apply]
      rw [e, card_singleton]
    · intro i
      exact singleton_subset_iff.mpr (mem_match.mp (fresh_iff.mp hp) i)
    · rw [free_cons]
      funext i
      ext j
      simp [dropRow, and_comm]

lemma score_free (L : List (Row n)) : score (free L) = extensions L := by
  rw [score_eq, ext_eq]

variable {high : Bool} {A : Board n}

lemma win_iff : A ∈ winners high (free L) ↔
    ∃ p, Fresh L p ∧ free (p :: L) = A ∧
      ∀ q, Fresh L q → Better high (extensions (p :: L)) (extensions (q :: L)) := by
  rw [winners, mem_filter, child_iff]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ho⟩
    refine ⟨p, hp, rfl, fun q hq => ?_⟩
    simpa only [score_free, Better] using ho _ (child_iff.mpr ⟨q, hq, rfl⟩)
  · rintro ⟨p, hp, rfl, ho⟩
    refine ⟨⟨p, hp, rfl⟩, fun D hd => ?_⟩
    obtain ⟨q, hq, rfl⟩ := child_iff.mp hd
    simpa only [score_free, Better] using ho q hq

lemma initial (n : ℕ) : free ([1] : List (Row n)) = fun i => univ.erase i := by
  funext i
  ext j
  simp [free]

lemma Greedy.valid (g : Greedy high L) :
    Latin L ∧ 0 < L.length ∧ free L ∈ frontier n high (L.length-1) := by
  induction g with
  | start => simp [Latin, frontier, initial]
  | @step L p _ hp ho ih =>
    refine ⟨latin_cons.mpr ⟨hp, ih.1⟩, by simp, ?_⟩
    have h := ih.2.1
    rw [show (p :: L).length - 1 = (L.length - 1) + 1 by simp; omega, frontier]
    exact mem_biUnion.mpr ⟨_, ih.2.2, win_iff.mpr ⟨p, hp, rfl, ho⟩⟩

lemma from_frontier {t : ℕ} (ha : A ∈ frontier n high t) :
    ∃ L : List (Row n), L.length = t+1 ∧ Greedy high L ∧ free L = A := by
  induction t generalizing A with
  | zero =>
    rw [frontier, mem_singleton] at ha
    exact ⟨[1], rfl, .start, (initial n).trans ha.symm⟩
  | succ t ih =>
    rw [frontier] at ha
    obtain ⟨B, hb, hw⟩ := mem_biUnion.mp ha
    obtain ⟨L, hl, g, rfl⟩ := ih hb
    obtain ⟨p, hp, he, ho⟩ := win_iff.mp hw
    exact ⟨p :: L, by simp [hl], .step g hp ho, he⟩

lemma has_greedy (high : Bool) {t : ℕ} (ht : t+1 ≤ n) :
    ∃ L : List (Row n), L.length = t+1 ∧ Greedy high L := by
  induction t with
  | zero => exact ⟨[1], rfl, .start⟩
  | succ t ih =>
    obtain ⟨L, hl, g⟩ := ih (by omega)
    have hm := (hall_of_board (regular g.valid.1) (by omega)).exists_match
    let f : Row n → ℕ := fun p => extensions (p :: L)
    have pick : ∃ p ∈ matchesOn (free L), ∀ q ∈ matchesOn (free L), Better high (f p) (f q) := by
      cases high
      · exact exists_min_image _ f hm
      · exact exists_max_image _ f hm
    obtain ⟨p, hp, ho⟩ := pick
    exact ⟨p :: L, by simp [hl], .step g (fresh_iff.mpr hp) (fun q hq => ho q (fresh_iff.mp hq))⟩

lemma answers_of_eq {s : Set ℕ} {v : Finset ℕ} (e : s = ↑v) (hs : s.Nonempty) :
    Answers s v := by
  rw [e] at hs ⊢
  exact ⟨hs, rfl, v.isLeast_min' hs, v.isGreatest_max' hs⟩

lemma greedy_answers (high : Bool) {k : ℕ} (hk : k ≤ n) (hk0 : 0 < k) :
    Answers {m | ∃ L : List (Row n), L.length = k ∧ Latin L ∧
      Greedy high L ∧ extensions L = m} ((frontier n high (k-1)).image score) := by
  have he : k-1+1 = k := by omega
  apply answers_of_eq
  · ext m
    rw [mem_coe, mem_image]
    constructor
    · rintro ⟨L, rfl, _, g, rfl⟩
      exact ⟨_, g.valid.2.2, score_free L⟩
    · rintro ⟨A, ha, rfl⟩
      obtain ⟨L, hl, g, rfl⟩ := from_frontier ha
      exact ⟨L, hl.trans he, g.valid.1, g, (score_free L).symm⟩
  · obtain ⟨L, hl, g⟩ := has_greedy high (he.le.trans hk)
    exact ⟨_, L, hl.trans he, g.valid.1, g, rfl⟩

lemma all_answers {k : ℕ} (hk : k ≤ n) :
    Answers {m | ∃ L : List (Row n), L.length = k ∧ Latin L ∧ extensions L = m}
      ((boards n (n-k)).image score) := by
  apply answers_of_eq
  · ext m
    rw [mem_coe, mem_image]
    constructor
    · rintro ⟨L, rfl, h, rfl⟩
      exact ⟨_, regular h, score_free L⟩
    · rintro ⟨B, hb, rfl⟩
      obtain ⟨L, hl, h, rfl⟩ := realize hk hb
      exact ⟨L, hl, h, (score_free L).symm⟩
  · cases k with
    | zero => exact ⟨_, [], rfl, by simp [Latin], rfl⟩
    | succ k =>
      obtain ⟨L, hl, g⟩ := has_greedy true hk
      exact ⟨_, L, hl, g.valid.1, rfl⟩

/- 按指定列的符号分类，将计数归约到更小的匹配问题。 -/
def pin (B : Board n) (i j : Fin n) : Board n :=
  fun x => if x = i then {j} else (B x).erase j

variable {s : Finset (Fin n)} {i j : Fin n}

lemma split_count (B : Board n) (i : Fin n) :
    (matchesOn B).card = ∑ j ∈ B i, (matchesOn (pin B i j)).card := by
  have h : Set.MapsTo (fun p : Row n => p i) (matchesOn B) (B i) :=
    fun p hp => mem_match.mp hp i
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro j hj
  congr 1
  ext p
  rw [mem_filter, mem_match, mem_match]
  constructor
  · rintro ⟨hp, rfl⟩ x
    by_cases hx : x = i
    · simp [pin, hx]
    · simpa [pin, hx] using And.intro hx (hp x)
  · intro hp
    have e : p i = j := by simpa [pin] using hp i
    refine ⟨fun x => ?_, e⟩
    by_cases hx : x = i
    · rwa [hx, e]
    · have := hp x
      rw [pin, if_neg hx] at this
      exact mem_of_mem_erase this

lemma pin_size (hi : i ∈ s) (hj : j ∈ B i) (hs : (s.biUnion B).card ≤ s.card) :
    ((s.erase i).biUnion (pin B i j)).card ≤ (s.erase i).card := by
  have sub : (s.erase i).biUnion (pin B i j) ⊆ (s.biUnion B).erase j := by
    intro y hy
    obtain ⟨x, hx, h⟩ := mem_biUnion.mp hy
    obtain ⟨hne, hxs⟩ := mem_erase.mp hx
    rw [pin, if_neg hne, mem_erase] at h
    exact mem_erase.mpr ⟨h.1, mem_biUnion.mpr ⟨x, hxs, h.2⟩⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem (mem_biUnion.mpr ⟨i, hi, hj⟩), card_erase_of_mem hi]
  omega

lemma choices_le (hi : i ∈ s) (hs : (s.biUnion B).card ≤ s.card) :
    (B i).card ≤ s.card :=
  (card_le_card (show B i ⊆ s.biUnion B from
    fun _ hj => mem_biUnion.mpr ⟨i, hi, hj⟩)).trans hs

lemma upper (s : Finset (Fin n)) (B : Board n) (hs : (s.biUnion B).card ≤ s.card)
    (h : ∀ i ∈ s, (B i).card ≤ d) (hf : ∀ i ∉ s, (B i).card ≤ 1) :
    (matchesOn B).card ≤ ∏ r ∈ range s.card, min d (r+1) := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    simp only [card_empty, range_zero, prod_empty]
    apply card_le_one.mpr
    intro p hp q hq
    exact Equiv.ext fun x => card_le_one.mp (hf x (notMem_empty x))
      _ (mem_match.mp hp x) _ (mem_match.mp hq x)
  | @insert i s hi ih =>
    rw [split_count B i, card_insert_of_notMem hi, prod_range_succ, mul_comm]
    have hit := mem_insert_self i s
    have hc := choices_le hit hs
    rw [card_insert_of_notMem hi] at hc
    apply le_trans _ (Nat.mul_le_mul_right _ (le_min (h i hit) hc))
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    apply ih
    · simpa [hi] using pin_size hit hj hs
    · intro x hx
      have hn : x ≠ i := by rintro rfl; contradiction
      rw [pin, if_neg hn]
      exact card_erase_le.trans (h x (mem_insert_of_mem hx))
    · intro x hx
      by_cases hn : x = i
      · simp [pin, hn]
      rw [pin, if_neg hn]
      exact card_erase_le.trans (hf x (by simp [hn, hx]))

/- 两个紧集的交仍为紧集。若有共同邻点，则交非空。 -/
lemma tight_inter (hb : Hall B) {u v : Finset (Fin n)}
    (hu : (u.biUnion B).card ≤ u.card) (hv : (v.biUnion B).card ≤ v.card)
    (hju : j ∈ u.biUnion B) (hjv : j ∈ v.biUnion B) :
    (u ∩ v).Nonempty ∧ ((u ∩ v).biUnion B).card ≤ (u ∩ v).card := by
  have h := hb (u ∪ v)
  rw [union_biUnion] at h
  have h₁ := card_union_add_card_inter u v
  have h₂ := card_union_add_card_inter (u.biUnion B) (v.biUnion B)
  have h₃ : 0 < (u.biUnion B ∩ v.biUnion B).card :=
    card_pos.mpr ⟨j, mem_inter.mpr ⟨hju, hjv⟩⟩
  have sub : (u ∩ v).biUnion B ⊆ u.biUnion B ∩ v.biUnion B := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, hy⟩,
      mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, hy⟩⟩
  exact ⟨card_pos.mp (by omega), (card_le_card sub).trans (by omega)⟩

lemma branching (hb : Hall B) (hs : (s.biUnion B).card ≤ s.card) (hne : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ B i, Hall (pin B i j) := by
  let tight := s.powerset.filter fun u => u.Nonempty ∧ (u.biUnion B).card ≤ u.card
  have ht : s ∈ tight := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hne, hs⟩
  obtain ⟨u, hu, hmin⟩ := exists_min_image tight Finset.card ⟨_, ht⟩
  obtain ⟨hus, ⟨i, hi⟩, he⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hus
  refine ⟨i, hsub hi, fun j hj v => ?_⟩
  have sub (w : Finset (Fin n)) (hw : i ∉ w) :
      (w.biUnion B).erase j ⊆ w.biUnion (pin B i j) := by
    intro y hy
    obtain ⟨hyj, hy⟩ := mem_erase.mp hy
    obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
    have hx' : x ≠ i := by rintro rfl; contradiction
    exact mem_biUnion.mpr ⟨x, hx, by simp [pin, hx', hyj, hy]⟩
  have away (v : Finset (Fin n)) (hiv : i ∉ v) : v.card ≤ ((v.biUnion B).erase j).card := by
    by_cases hjv : j ∈ v.biUnion B
    · rw [card_erase_of_mem hjv]
      by_contra! bad
      have hv : (v.biUnion B).card ≤ v.card := by omega
      obtain ⟨hn, heq⟩ := tight_inter hb he hv (mem_biUnion.mpr ⟨i, hi, hj⟩) hjv
      have hlt : (u ∩ v).card < u.card := by
        apply card_lt_card
        exact ⟨inter_subset_left, fun h => hiv (mem_inter.mp (h hi)).2⟩
      exact hlt.not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr (inter_subset_left.trans hsub), hn, heq⟩))
    · rw [erase_eq_of_notMem hjv]
      exact hb v
  by_cases hiv : i ∈ v
  · have h := away (v.erase i) (notMem_erase _ _)
    have ss : insert j (((v.erase i).biUnion B).erase j) ⊆ v.biUnion (pin B i j) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_biUnion.mpr ⟨i, hiv, by simp [pin]⟩
      · obtain ⟨x, hx, hm⟩ := mem_biUnion.mp (sub _ (notMem_erase _ _) hy)
        exact mem_biUnion.mpr ⟨x, mem_of_mem_erase hx, hm⟩
    apply le_trans _ (card_le_card ss)
    rw [card_insert_of_notMem (notMem_erase _ _)]
    rw [card_erase_of_mem hiv] at h
    omega
  · exact (away v hiv).trans (card_le_card (sub v hiv))

lemma lower (s : Finset (Fin n)) (B : Board n) (hb : Hall B)
    (hs : (s.biUnion B).card ≤ s.card) (hd : d ≤ s.card)
    (h : ∀ i ∈ s, d ≤ (B i).card) : d.factorial ≤ (matchesOn B).card := by
  induction d generalizing s B with
  | zero => exact card_pos.mpr hb.exists_match
  | succ d ih =>
    obtain ⟨i, hi, hall⟩ := branching hb hs (card_pos.mp (by omega))
    rw [split_count B i, Nat.factorial_succ]
    apply (Nat.mul_le_mul_right _ (h i hi)).trans
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    refine ih (s.erase i) _ (hall j hj) (pin_size hi hj hs) ?_ ?_
    · rw [card_erase_of_mem hi]
      omega
    · intro x hx
      obtain ⟨hne, hxs⟩ := mem_erase.mp hx
      have := h x hxs
      rw [pin, if_neg hne]
      by_cases hmem : j ∈ B x
      · rw [card_erase_of_mem hmem]
        omega
      · rw [erase_eq_of_notMem hmem]
        omega

lemma bounds (hk : L.length < n) (hl : Latin L) :
    (n-L.length).factorial ≤ extensions L ∧
    extensions L ≤ ∏ r ∈ range n, min (n-L.length) (r+1) := by
  have hr := regular hl
  have hc := (board_iff.mp hr).1
  have hs : (univ.biUnion (free L)).card ≤ (univ : Finset (Fin n)).card :=
    card_le_card (subset_univ _)
  rw [ext_eq]
  refine ⟨lower univ _ (hall_of_board hr (by omega)) hs (by simp) (fun i _ => (hc i).ge), ?_⟩
  simpa using upper (d := n-L.length) univ (free L) hs (fun i _ => (hc i).le) (by simp)

end OMA.S_mo_498565_c2

open OMA.S_mo_498565_c2

theorem OMA.solution : type_of% @OMA.S_mo_498565_c2.main := by
  intro n k hk
  refine ⟨all_answers hk.le, ?_, fun hp high => greedy_answers high hk.le hp⟩
  rintro L rfl hl
  exact bounds hk hl
