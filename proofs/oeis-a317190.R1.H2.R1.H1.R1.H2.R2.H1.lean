import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R2
import Mathlib

open Finset Filter OMA.S_oeis_a317190 OMA.R_oeis_a317190_R1

/-- In each earlier column there are at most three rows where v
is forbidden from a horizontal or diagonal direction. In all remaining
rows before the first v, only the v smaller labels can occur. -/
private lemma column_window {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c))
    (v c : ℕ) : ∃ r ≤ 3*c+v, a r c = v := by
  classical
  by_contra! h
  let pos := fun k => sInf {r | a r k = v}
  have found {j k : ℕ} (he : a j k = v) : pos k = j := by
    have hw : {r : ℕ | a r k = v}.Nonempty := ⟨j, he⟩
    have hp : a (pos k) k = v := Nat.sInf_mem hw
    exact col_inj ha (hp.trans he.symm)
  let S := range c
  let B := S.image pos ∪ S.image (fun k => pos k + (c-k)) ∪
    S.image (fun k => pos k - (c-k))
  have hB : B.card ≤ 3*c := by
    have hle := card_union_le (S.image pos ∪ S.image (fun k => pos k + (c-k)))
      (S.image (fun k => pos k - (c-k)))
    apply hle.trans
    have hS : S.card = c := card_range c
    rw [show 3*c = S.card + S.card + S.card by omega]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le
  let R := range (3*c+v+1)
  have hl : (R \ B).card ≤ v := by
    rw [← card_range v]
    apply card_le_card_of_injOn (fun r => a r c)
    · intro r hr
      obtain ⟨hm, hb⟩ := mem_sdiff.mp hr
      have hle : r ≤ 3*c+v := Nat.lt_succ_iff.mp (mem_range.mp hm)
      apply mem_range.mpr
      apply lt_of_le_of_ne _ (h r hle)
      apply (ha r c).2
      rintro (⟨j,hj,he⟩ | ⟨k,hk,he⟩ | ⟨d,hd,hr,hc,he⟩ | ⟨d,hd,hc,he⟩)
      · exact h j (by omega) he
      · exact hb (mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨k, mem_range.mpr hk, found he⟩)))
      · apply hb
        apply mem_union_left
        apply mem_union_right
        refine mem_image.mpr ⟨c-d, mem_range.mpr (by omega), ?_⟩
        rw [found he]
        omega
      · apply hb
        apply mem_union_right
        refine mem_image.mpr ⟨c-d, mem_range.mpr (by omega), ?_⟩
        rw [found he]
        omega
    · exact fun _ _ _ _ he => col_inj ha he
  have he := card_le_card (show R ⊆ (R \ B) ∪ B by
    intro r hr
    by_cases hb : r ∈ B
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hr,hb⟩))
  have hh := he.trans (card_union_le _ _)
  have hR : R.card = 3*c+v+1 := card_range _
  omega

theorem OMA.solution : OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro a ha v t
  let R := range (t+1)
  let A := (Icc 1 t).filter (fun n => ∃ r < n, a r n = v)
  let B := (Icc 1 t).filter (fun n => ∃ k < n, a n k = v)
  let D := R.filter (fun c => ∃ r ≤ 3*c+v, t < r ∧ a r c = v)
  let L := R.filter (fun c => ∃ r ≤ t, c < r ∧ a r c = v)
  let Y := R.filter (fun c => a c c = v)
  have hY : Y.card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc k hk
    exact main_diag_inj ha ((mem_filter.mp hc).2.trans (mem_filter.mp hk).2.symm)
  have hL : L.card ≤ B.card := by
    have pick : ∀ c ∈ L, ∃ r ≤ t, c < r ∧ a r c = v := fun _ hc => (mem_filter.mp hc).2
    choose! f hft hf using pick
    apply card_le_card_of_injOn f
    · intro c hc
      have hr := hft c hc
      obtain ⟨hcr, he⟩ := hf c hc
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hr⟩, c, hcr, he⟩
    · intro c hc k hk eq
      have he := (hf c hc).2
      rw [eq] at he
      exact row_inj ha (he.trans (hf k hk).2.symm)
  have sub : R ⊆ A ∪ L ∪ D ∪ Y := by
    intro c hc
    have hct : c ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hc)
    obtain ⟨r, hr, he⟩ := column_window ha v c
    by_cases hrt : t < r
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc, r, hr, hrt, he⟩))
    rcases lt_trichotomy r c with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hct⟩, r, h, he⟩)))
    · subst r
      exact mem_union_right _ (mem_filter.mpr ⟨hc, he⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hc, r, by omega, h, he⟩)))
  have hR : R.card = t + 1 := card_range _
  have h1 := card_le_card sub
  have h2 := card_union_le (A ∪ L ∪ D) Y
  have h3 := card_union_le (A ∪ L) D
  have h4 := card_union_le A L
  change t ≤ A.card + B.card + D.card
  omega
