import OMAStatements.S_mo_86884_c2

namespace OMA.S_mo_86884_c2
abbrev L (A B : Finset ℕ) := solve true 0 A B = true
abbrev C (i : ℕ) (A B : Finset ℕ) :=
  ∃ j ∈ A, i < j+1 ∧ f (j+1) B (A.erase j) = false

lemma leq (A B : Finset ℕ) : L A B ↔ B ≠ ∅ ∧ (A = ∅ ∨ C 0 A B) := by
  unfold L
  rw [solve]
  simp [C, f, Subtype.exists]

lemma feq (i : ℕ) (A B : Finset ℕ) :
    f i A B = true ↔ B ≠ ∅ ∧ (A = ∅ ∨ C i A B ∨ ¬ L B A) := by
  unfold f
  rw [solve]
  simp [C, f, L, Subtype.exists, or_assoc, and_left_comm]

lemma transfer (n : ℕ) (A B : Finset ℕ) (x : ℕ) (hx : x ∈ A)
    (ha : ∀ j ∈ A, x ≤ j) (hb : ∀ j ∈ B, x ≤ j) (size : A.card + B.card = n) :
    (L B (A.erase x) → L B A) ∧
    (∀ i, x < i → f i A B = true → f i (A.erase x) B = true) ∧
    (∀ i, f i B (A.erase x) = true → f i B A = true) := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have an := Finset.nonempty_iff_ne_empty.mp (show A.Nonempty from ⟨x,hx⟩)
    have right (i) : C i B (A.erase x) → C i B A := by
      rintro ⟨j,hj,hi,hf⟩
      refine ⟨j,hj,hi,?_⟩
      have lt := Finset.card_erase_lt_of_mem hj
      have t := ih _ (by show A.card + (B.erase j).card < n; omega)
        A (B.erase j) hx ha (fun k hk => hb k (Finset.mem_of_mem_erase hk)) rfl
      exact Bool.eq_false_iff.mpr fun hw => by
        have := t.2.1 _ (Nat.lt_succ_of_le (hb j hj)) hw
        simp [hf] at this
    have left (i) (j) (hj : j ∈ A) (hi : i < j+1)
        (hf : f (j+1) B (A.erase j) = false) (hne : j ≠ x) :
        C i (A.erase x) B := by
      refine ⟨j,Finset.mem_erase.mpr ⟨hne,hj⟩,hi,?_⟩
      rw [Finset.erase_right_comm]
      have lt := Finset.card_erase_lt_of_mem hj
      have t := ih _ (by show (A.erase j).card + B.card < n; omega)
        (A.erase j) B (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩)
        (fun k hk => ha k (Finset.mem_of_mem_erase hk)) hb rfl
      exact Bool.eq_false_iff.mpr fun hw => by
        have := t.2.2 _ hw
        simp [hf] at this
    have lr : L B (A.erase x) → L B A := by
      rw [leq,leq]
      exact fun h => ⟨an,h.2.imp_right (right _)⟩
    have ll : L A B → L (A.erase x) B := by
      rw [leq]
      rintro ⟨bn,he|⟨j,hj,hi,hf⟩⟩
      · contradiction
      by_cases e : j = x
      · subst j
        by_cases he : A.erase x = ∅
        · exact (leq _ _).mpr ⟨bn,.inl he⟩
        by_contra hn
        have hw := (feq (x+1) B (A.erase x)).mpr ⟨he,.inr (.inr hn)⟩
        simp [hf] at hw
      exact (leq _ _).mpr ⟨bn,.inr (left _ _ hj hi hf e)⟩
    refine ⟨lr,?_,?_⟩
    · intro i hi
      rw [feq,feq]
      rintro ⟨bn,he|⟨j,hj,hij,hf⟩|hp⟩
      · contradiction
      · exact ⟨bn,.inr (.inl (left _ _ hj hij hf (by omega)))⟩
      · exact ⟨bn,.inr (.inr (mt lr hp))⟩
    · intro i
      rw [feq,feq]
      exact fun h => ⟨an,h.2.imp_right (Or.imp (right _) (mt ll))⟩

lemma firstMin (A B : Finset ℕ) (x : ℕ) (hx : x ∈ A)
    (ha : ∀ j ∈ A, x ≤ j) (hb : ∀ j ∈ B, x ≤ j) (bn : B ≠ ∅)
    (smaller : L (A.erase x) B ∨ L B (A.erase x)) : L A B ∨ L B A := by
  have t := transfer _ A B x hx ha hb rfl
  by_cases h : L B A
  · exact .inr h
  have l := smaller.resolve_right (mt t.1 h)
  left
  refine (leq _ _).mpr ⟨bn,.inr ⟨x,hx,by omega,?_⟩⟩
  apply Bool.eq_false_iff.mpr
  intro hw
  obtain ⟨_,he|⟨j,hj,_,hf⟩|hp⟩ := (feq _ _ _).mp hw
  · contradiction
  · exact h (t.1 ((leq _ _).mpr ⟨((feq _ _ _).mp hw).1,.inr ⟨j,hj,by omega,hf⟩⟩))
  · exact hp l

lemma total (n : ℕ) (A B : Finset ℕ) (size : A.card + B.card = n)
    (someCard : (A ∪ B).Nonempty) : L A B ∨ L B A := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases a : A = ∅
    · exact .inl ((leq _ _).mpr ⟨by intro b; simp [a,b] at someCard,.inl a⟩)
    by_cases b : B = ∅
    · exact .inr ((leq _ _).mpr ⟨a,.inl b⟩)
    let x := (A ∪ B).min' someCard
    have ha : ∀ j ∈ A, x ≤ j := fun j hj => Finset.min'_le _ j (Finset.mem_union_left _ hj)
    have hb : ∀ j ∈ B, x ≤ j := fun j hj => Finset.min'_le _ j (Finset.mem_union_right _ hj)
    rcases Finset.mem_union.mp (Finset.min'_mem _ someCard) with hx|hx
    · change x ∈ A at hx
      apply firstMin A B x hx ha hb b
      have lt := Finset.card_erase_lt_of_mem hx
      exact ih _ (by show (A.erase x).card + B.card < n; omega) _ _ rfl
        ((Finset.nonempty_iff_ne_empty.mpr b).mono Finset.subset_union_right)
    · change x ∈ B at hx
      apply Or.symm
      apply firstMin B A x hx hb ha a
      have lt := Finset.card_erase_lt_of_mem hx
      exact ih _ (by show (B.erase x).card + A.card < n; omega) _ _ rfl
        ((Finset.nonempty_iff_ne_empty.mpr a).mono Finset.subset_union_right)

lemma zeroEq (A B : Finset ℕ) : f 0 A B = true ↔ L A B := by
  rw [feq]
  constructor
  · rintro ⟨bn,h|h|h⟩
    · exact (leq _ _).mpr ⟨bn,.inl h⟩
    · exact (leq _ _).mpr ⟨bn,.inr h⟩
    · exact (total _ A B rfl ((Finset.nonempty_iff_ne_empty.mpr bn).mono
        Finset.subset_union_right)).resolve_right h
  · intro h
    rw [leq] at h
    exact ⟨h.1,h.2.imp_right Or.inl⟩

end OMA.S_mo_86884_c2

open OMA.S_mo_86884_c2

theorem OMA.solution : type_of% @OMA.S_mo_86884_c2.main := by
  intro i A B
  have hc (k) : (cards k A B).Nonempty ↔ C k A B := by
    simp [Finset.Nonempty,cards,C]
  rw [hc,hc,feq,zeroEq,Bool.eq_false_iff]
  simp only [Ne, zeroEq]
  have he : A = ∅ → ¬ L B A := fun e h => ((leq _ _).mp h).1 e
  rw [leq A B]
  refine ⟨⟨?_,?_⟩,fun h ha => h.2.resolve_left ha⟩
  · rintro ⟨bn,ha|rest⟩
    · exact ⟨bn,.inr (he ha)⟩
    · exact ⟨bn,rest⟩
  · exact fun h => ⟨h.1,.inr h.2⟩
