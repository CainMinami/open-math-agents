import OMAStatements.S_mo_182266_c2

open Finset OMA.S_mo_182266_c2

namespace RunCounting

def occ (w : ℕ → Bool) (m : ℕ) (c : Bool) :=
  (range m).filter fun i => w i = c

def turns (w : ℕ → Bool) (m : ℕ) (c : Bool) :=
  (occ w m c).filter fun i => w (i+1) ≠ c

def code (w : ℕ → Bool) (m : ℕ) (c : Bool) :=
  (turns w m c).image fun i => (occ w i c).card

variable {w u : ℕ → Bool} {m i j : ℕ} {c : Bool}

lemma rank_lt (h : i < j) (hi : w i = c) :
    (occ w i c).card < (occ w j c).card := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono h.le), ?_⟩
  intro hs
  have := hs (show i ∈ occ w j c by simp [occ, h, hi])
  simp [occ] at this

lemma rank_inj (hi : w i = c) (hj : w j = c)
    (he : (occ w i c).card = (occ w j c).card) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((rank_lt h hi).ne he)
  · exact h
  · exact False.elim ((rank_lt h hj).ne he.symm)

lemma code_card : (code w m c).card = (turns w m c).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact rank_inj (mem_filter.mp (mem_filter.mp hi).1).2
    (mem_filter.mp (mem_filter.mp hj).1).2 he

lemma code_sub : code w m c ⊆ range (occ w m c).card := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  simp only [turns, occ, mem_filter, mem_range] at hi
  exact mem_range.mpr (rank_lt hi.1.1 hi.1.2)

lemma read_code (hi : i < m) (hc : w i = c) :
    (occ w i c).card ∈ code w m c ↔ w (i+1) ≠ c := by
  constructor
  · intro ha
    obtain ⟨j,hj,he⟩ := mem_image.mp ha
    simp only [turns, occ, mem_filter, mem_range] at hj
    obtain rfl := rank_inj hj.1.2 hc he
    exact hj.2
  · intro h
    exact mem_image_of_mem _ (show i ∈ turns w m c by simp [turns, occ, hi, hc, h])

lemma decode (h0 : w 0 = u 0) (he : ∀ b, code w m b = code u m b)
    (i : ℕ) (hi : i ≤ m) : w i = u i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact h0
    | succ j =>
      have hj := ih j (by omega) (by omega)
      have hr : occ w j (w j) = occ u j (w j) := by
        ext a
        simp only [occ, mem_filter, mem_range]
        by_cases ha : a < j
        · rw [ih a (by omega) (by omega)]
        · simp [ha]
      have hh := read_code (m := m) (i := j) (by omega) (show w j = w j from rfl)
      rw [hr, he, read_code (by omega) hj.symm] at hh
      revert hh
      cases w j <;> cases w (j+1) <;> cases u (j+1) <;> simp

lemma last_turn (hend : w m ≠ c) (hn : (turns w m c).card ≠ 0) :
    (occ w m c).card - 1 ∈ code w m c := by
  have hne : (occ w m c).Nonempty :=
    (card_pos.mp (Nat.pos_of_ne_zero hn)).mono (filter_subset _ _)
  let i := (occ w m c).max' hne
  have hi : i ∈ occ w m c := max'_mem _ _
  have hmax : ∀ a ∈ occ w m c, a ≤ i := fun a ha => le_max' _ a ha
  have him := mem_range.mp (mem_filter.mp hi).1
  have ht : w (i+1) ≠ c := by
    intro h
    by_cases he : i+1 = m
    · exact hend (he ▸ h)
    · have := hmax (i+1) (by simp [occ, show i+1 < m by omega, h])
      omega
  have he : occ w i c = (occ w m c).erase i := by
    ext a
    simp only [occ, mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨ha,hc⟩
      exact ⟨by omega, by omega, hc⟩
    · rintro ⟨ha,hm,hc⟩
      have := hmax a (by simp [occ, hm, hc])
      exact ⟨by omega,hc⟩
  apply mem_image.mpr
  exact ⟨i, mem_filter.mpr ⟨hi,ht⟩, by rw [he, card_erase_of_mem hi]⟩

def forced (k n : ℕ) :=
  ((range (k-1)).powersetCard (n-1)).image (insert (k-1))

lemma forced_card (k n : ℕ) : (forced k n).card ≤ (k-1).choose (n-1) := by
  unfold forced
  exact card_image_le.trans (by rw [card_powersetCard, card_range])

lemma forced_mem {k n : ℕ} (hk : (occ w m c).card = k)
    (hn : (turns w m c).card = n) (hp : n ≠ 0) (he : w m ≠ c) :
    code w m c ∈ forced k n := by
  subst k n
  have hl := last_turn he hp
  refine mem_image.mpr ⟨_, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase hl⟩
  · intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have := mem_range.mp (code_sub ha)
    exact mem_range.mpr (by omega)
  · rw [card_erase_of_mem hl, code_card]

variable {v n : ℕ} [NeZero v] {D : Finset (ZMod v)}

def word (D : Finset (ZMod v)) (i : ℕ) : Bool := decide ((i : ZMod v) ∈ D)

lemma card_nat (P : ZMod v → Prop) [DecidablePred P] :
    ((range v).filter fun i : ℕ => P (i : ZMod v)).card = (univ.filter P).card := by
  refine card_bij (fun i _ => (i : ZMod v)) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i hi j hj h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] using
      congrArg ZMod.val h
  · intro a ha
    exact ⟨a.val, mem_filter.mpr ⟨mem_range.mpr a.val_lt, by
      simpa using (mem_filter.mp ha).2⟩, ZMod.natCast_zmod_val a⟩

lemma ones (D : Finset (ZMod v)) : (occ (word D) v true).card = D.card := by
  simpa [occ, word] using card_nat (fun a => a ∈ D)

lemma zeros (D : Finset (ZMod v)) : (occ (word D) v false).card = v - D.card := by
  have h := card_filter_add_card_filter_not (s := range v) (fun i => word D i = true)
  rw [card_range] at h
  have ho := ones D
  simp only [occ, Bool.not_eq_true] at h ho ⊢
  omega

lemma exits (hD : D ∈ ofOrder v n) (b : ZMod v) (hb : b ≠ 0) :
    (D.filter fun a => a + b ∉ D).card = n := by
  obtain ⟨hle,h⟩ := (mem_filter.mp hD).2
  have hd := h b hb
  unfold differenceCount at hd
  have := card_filter_add_card_filter_not (s := D) (fun a => a + b ∈ D)
  omega

lemma turn_counts (hv : 1 < v) (hD : D ∈ ofOrder v n) :
    (turns (word D) v true).card = n ∧ (turns (word D) v false).card = n := by
  have : Fact (1 < v) := ⟨hv⟩
  constructor
  · have h := card_nat (fun a : ZMod v => a ∈ D ∧ a+1 ∉ D)
    rw [← exits hD 1 one_ne_zero]
    simp only [turns, occ, filter_filter, ne_eq, word, decide_eq_true_eq, Nat.cast_add, Nat.cast_one]
    rw [h]
    congr 1
    ext
    simp
  · have h := card_nat (fun a : ZMod v => a ∉ D ∧ a+1 ∈ D)
    rw [← exits hD (-1) (neg_ne_zero.mpr one_ne_zero)]
    simp only [turns, occ, filter_filter, ne_eq, word, decide_eq_false_iff_not,
      not_not, Nat.cast_add, Nat.cast_one]
    rw [h]
    refine card_bij (fun a _ => a+1) ?_ ?_ ?_
    · intro a ha
      obtain ⟨_,ha,hb⟩ := mem_filter.mp ha
      simp [ha,hb]
    · intro a _ b _ he
      exact add_right_cancel he
    · intro a ha
      obtain ⟨ha,hb⟩ := mem_filter.mp ha
      exact ⟨a + -1, by simp [ha,hb], by simp⟩

lemma feasible (hD : D ∈ ofOrder v n) :
    D.card * (v - D.card) = n * (v - 1) := by
  let f := fun b : ZMod v => (D.filter fun a => a + b ∉ D).card
  have hrow (a : ZMod v) : (univ.filter fun b => a + b ∉ D).card = v - D.card := by
    have he : (univ.filter fun b => a + b ∈ D).card = D.card := by
      refine card_bij (fun b _ => a + b) (fun b hb => (mem_filter.mp hb).2)
        (fun b _ d _ h => add_left_cancel h) ?_
      intro d hd
      exact ⟨d-a, by simp [hd], by simp⟩
    have h := card_filter_add_card_filter_not (s := univ) (fun b => a+b ∈ D)
    rw [card_univ, ZMod.card] at h
    omega
  calc
    _ = ∑ a ∈ D, (univ.filter fun b => a + b ∉ D).card := by simp [hrow]
    _ = ∑ b, f b := by
      simp only [f, card_filter]
      rw [sum_comm]
    _ = ∑ b : ZMod v, if b ≠ 0 then n else 0 := by
      apply sum_congr rfl
      intro b _
      by_cases hb : b = 0
      · subst b
        simp [f]
      · simpa [hb] using exits hD b hb
    _ = _ := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      have he : (univ.filter fun b : ZMod v => b ≠ 0) = univ.erase 0 := by ext; simp
      rw [he,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

def encode (D : Finset (ZMod v)) := (code (word D) v true, code (word D) v false)

lemma recover {E : Finset (ZMod v)} (h0 : word D 0 = word E 0)
    (he : encode D = encode E) : D = E := by
  have hh : ∀ b, code (word D) v b = code (word E) v b := by
    rintro (_|_)
    · exact congrArg Prod.snd he
    · exact congrArg Prod.fst he
  ext a
  simpa [word] using decode h0 hh a.val a.val_lt.le

lemma ordinary {k : ℕ} (hk : (occ w m c).card = k) (hn : (turns w m c).card = n) :
    code w m c ∈ (range k).powersetCard n := by
  subst k
  exact mem_powersetCard.mpr ⟨code_sub, code_card.trans hn⟩

lemma by_size (hv : 1 < v) (hn : n ≠ 0) (k : ℕ) :
    ((ofOrder v n).filter fun D => D.card = k).card ≤ runBound k (v-k) n := by
  let S := (ofOrder v n).filter fun D => D.card = k
  change S.card ≤ _
  rw [← card_filter_add_card_filter_not (s := S) (fun D => word D 0 = false)]
  unfold runBound
  apply Nat.add_le_add
  · refine (card_le_card_of_injOn (t := forced k n ×ˢ (range (v-k)).powersetCard n)
      encode ?_ ?_).trans ?_
    · intro D h
      obtain ⟨h,h0⟩ := mem_filter.mp h
      obtain ⟨hD,hk⟩ := mem_filter.mp h
      obtain ⟨ht,hf⟩ := turn_counts hv hD
      have he : word D v = word D 0 := by simp [word]
      exact mem_product.mpr ⟨forced_mem ((ones D).trans hk) ht hn (by simp [he,h0]),
        ordinary (by rw [zeros,hk]) hf⟩
    · intro D h E g he
      exact recover ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm) he
    · rw [card_product,card_powersetCard,card_range]
      exact Nat.mul_le_mul_right _ (forced_card _ _)
  · refine (card_le_card_of_injOn (t := (range k).powersetCard n ×ˢ forced (v-k) n)
      encode ?_ ?_).trans ?_
    · intro D h
      obtain ⟨h,h0⟩ := mem_filter.mp h
      obtain ⟨hD,hk⟩ := mem_filter.mp h
      obtain ⟨ht,hf⟩ := turn_counts hv hD
      have he : word D v = word D 0 := by simp [word]
      exact mem_product.mpr ⟨ordinary ((ones D).trans hk) ht,
        forced_mem (by rw [zeros,hk]) hf hn (he ▸ h0)⟩
    · intro D h E g he
      exact recover ((Bool.eq_true_of_not_eq_false (mem_filter.mp h).2).trans
        (Bool.eq_true_of_not_eq_false (mem_filter.mp g).2).symm) he
    · rw [card_product,card_powersetCard,card_range]
      exact Nat.mul_le_mul_left _ (forced_card _ _)

end RunCounting
open RunCounting

theorem OMA.solution : type_of% @OMA.S_mo_182266_c2.main := by
  intro v n inst
  split
  · rename_i h
    have hs : ofOrder v n ⊆ ({∅, univ} : Finset (Finset (ZMod v))) := by
      intro D hD
      have hc := card_le_univ D
      rw [ZMod.card] at hc
      have he := feasible hD
      have hz : D.card * (v - D.card) = 0 := by
        rw [he]
        rcases h with h|h <;> simp [h]
      simp only [mem_insert,mem_singleton]
      rcases Nat.mul_eq_zero.mp hz with hz|hz
      · exact Or.inl (card_eq_zero.mp hz)
      · right
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ,ZMod.card]
        omega
    exact (card_le_card hs).trans (by
      exact (card_insert_le _ _).trans (by simp))
  · rename_i h
    obtain ⟨hv,hn⟩ := not_or.mp h
    have hp := NeZero.ne v
    let K := (range (v+1)).filter fun k => k * (v-k) = n * (v-1)
    have hm : Set.MapsTo (@Finset.card (ZMod v)) (ofOrder v n : Set (Finset (ZMod v))) (K : Set ℕ) := by
      intro D hD
      have hc := card_le_univ D
      rw [ZMod.card] at hc
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), feasible hD⟩
    rw [card_eq_sum_card_fiberwise hm]
    exact sum_le_sum fun k _ => by_size (by omega) hn k
