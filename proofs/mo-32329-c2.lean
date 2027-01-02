import OMAStatements.S_mo_32329_c2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

open OMA.S_mo_32329_c2 Finset

private def pos (S : Finset ℕ) (x : ℕ) := (S.filter (· ≤ x)).card

private lemma posFirst {S : Finset ℕ} {x : ℕ} (hx : x ∈ S)
    (h : ∀ y ∈ S, x ≤ y) : pos S x = 1 := by
  have e : S.filter (· ≤ x) = {x} := by
    ext y
    rw [mem_filter, mem_singleton]
    exact ⟨fun p => le_antisymm p.2 (h y p.1), fun e => e.symm ▸ ⟨hx, le_rfl⟩⟩
  rw [pos, e, card_singleton]

private lemma posLast {S : Finset ℕ} {x : ℕ}
    (h : ∀ y ∈ S, y ≤ x) : pos S x = S.card := by
  rw [pos, filter_true_of_mem h]

private lemma posNext {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) (hlt : x < y)
    (h : ∀ z ∈ S, x < z → y ≤ z) : pos S y = pos S x + 1 := by
  have e : S.filter (· ≤ y) = insert y (S.filter (· ≤ x)) := by
    ext z
    rw [mem_filter, mem_insert, mem_filter]
    constructor
    · rintro ⟨hz,hle⟩
      rcases le_or_gt z x with he | he
      · exact Or.inr ⟨hz,he⟩
      · exact Or.inl (le_antisymm hle (h z hz he))
    · rintro (rfl | ⟨hz,hle⟩)
      · exact ⟨hy, le_rfl⟩
      · exact ⟨hz, le_trans hle hlt.le⟩
  have hn : y ∉ S.filter (· ≤ x) := fun p => hlt.not_ge (mem_filter.mp p).2
  rw [pos, e, card_insert_of_notMem hn, pos]

private lemma advance {m : ℕ} (hm : 0 < m) (n : ℕ) :
    color hm ((color hm n).val + 1) = color hm (n + 1) := by
  apply Fin.ext
  exact Nat.mod_add_mod n m 1

theorem OMA.solution : type_of% @OMA.S_mo_32329_c2.main := by
  intro m hm r S
  constructor
  · intro hr
    let C (i : Fin m) := S.filter (fun x => color hm (pos S x) = i)
    refine ⟨C, ⟨fun _ => filter_subset _ _, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact ⟨color hm (pos S x), mem_filter.mpr ⟨hx,rfl⟩,
        fun i hi => (mem_filter.mp hi).2.symm⟩
    · intro x hx h
      exact mem_filter.mpr ⟨hx, congrArg (color hm) (posFirst hx h)⟩
    · intro x hx y hy hlt h i hi
      have e : color hm (pos S x) = i := (mem_filter.mp hi).2
      subst i
      exact mem_filter.mpr ⟨hy, by rw [posNext hy hlt h, advance]⟩
    · rcases S.eq_empty_or_nonempty with h | h
      · exact Or.inl ⟨h, by simpa [h] using hr.symm⟩
      · have last : ∀ y ∈ S, y ≤ S.max' h := fun _ y => le_max' _ _ y
        exact Or.inr ⟨_, max'_mem S h, last,
          mem_filter.mpr ⟨max'_mem S h, by rw [posLast last]; exact Fin.ext hr⟩⟩
  · rintro ⟨C,⟨_,hu,hf,hn⟩,he⟩
    have atPos (x : ℕ) (hx : x ∈ S) : x ∈ C (color hm (pos S x)) := by
      induction x using Nat.strong_induction_on with
      | h x ih =>
        by_cases first : ∀ y ∈ S, x ≤ y
        · rw [posFirst hx first]
          exact hf x hx first
        · have ne : (S.filter (· < x)).Nonempty := by
            by_contra h
            exact first fun y hy => le_of_not_gt fun e => h ⟨y,mem_filter.mpr ⟨hy,e⟩⟩
          let y := (S.filter (· < x)).max' ne
          obtain ⟨hy,hl⟩ := mem_filter.mp (max'_mem _ ne)
          have next : ∀ z ∈ S, y < z → x ≤ z := by
            intro z hz hlt
            exact le_of_not_gt fun h => hlt.not_ge (le_max' _ z (mem_filter.mpr ⟨hz,h⟩))
          have a := hn y hy x hx hl next _ (ih y hl hy)
          rw [advance] at a
          rw [posNext hx hl next]
          exact a
    rcases he with ⟨rfl,h⟩ | ⟨x,hx,last,hr⟩
    · simp [h]
    · have e := (hu x hx).unique (atPos x hx) hr
      rw [posLast last] at e
      exact congrArg Fin.val e
