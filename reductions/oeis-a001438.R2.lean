import OMAStatements.S_oeis_a001438
import Mathlib

/-!
# A001438: small even configurations in a hypothetical triple
An even configuration meets every line of the five parallel classes in
an even number of cells. We construct a size-30 configuration and study one of
minimum size among those of size 2 modulo 4.
-/
-- Credit: @kumagi
namespace OMA.R_oeis_a001438_R2
open OMA.S_oeis_a001438 Finset
open scoped symmDiff

variable {P : Type} [DecidableEq P]

lemma toggle (A B : Finset P) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h : Disjoint (A \ B) (B \ A) := by
    simp only [disjoint_left, mem_sdiff]
    grind
  change ((A \ B) ∪ (B \ A)).card + _ = _
  rw [card_union_of_disjoint h]
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h₂
  omega

lemma toggle_line (A B C : Finset P) :
    ((A ∆ B) ∩ C).card + 2 * ((A ∩ C) ∩ (B ∩ C)).card =
      (A ∩ C).card + (B ∩ C).card := by
  have h : (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) := by
    ext x
    simp only [mem_symmDiff, mem_inter]
    tauto
  rw [h]
  exact toggle _ _

/-- Toggle one line from each chosen class. When k classes are used,
each unused line contains at most k marked points, of parity k. -/
lemma select_lines (F : Fin 5 → Fin 10 → Finset P)
    (sz : ∀ i x, (F i x).card = 10)
    (par : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y))
    (meet : ∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1)
    (partition : ∀ i (S : Finset P), ∑ x, (S ∩ F i x).card = S.card)
    (J : Finset (Fin 5)) :
    ∃ S : Finset P, S.card + J.card * J.card = 11 * J.card ∧
      ∀ i x, ((S ∩ F i x).card + (if i ∈ J then 1 else 0)) % 2 = J.card % 2 ∧
        (i ∉ J → (S ∩ F i x).card ≤ J.card) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert j J hj ih =>
    obtain ⟨S, hS, hline⟩ := ih
    have hk : J.card ≤ 4 := by
      have h := card_le_univ (insert j J)
      rw [card_insert_of_notMem hj, Fintype.card_fin] at h
      omega
    have ex : ∃ y, (S ∩ F j y).card = J.card := by
      by_contra! hn
      have lt (y : Fin 10) : (S ∩ F j y).card + 2 ≤ J.card := by
        obtain ⟨ha, hb⟩ := hline j y
        rw [if_neg hj] at ha
        specialize hb hj
        have := hn y
        omega
      have t := sum_le_sum (s := univ) (fun y _ => lt y)
      rw [sum_add_distrib, partition j S] at t
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at t
      nlinarith
    obtain ⟨y, hy⟩ := ex
    refine ⟨S ∆ F j y, ?_, ?_⟩
    · have hv := toggle S (F j y)
      rw [hy, sz] at hv
      rw [card_insert_of_notMem hj]
      nlinarith
    · intro i x
      have ht := toggle_line S (F j y) (F i x)
      obtain ⟨ha, hb⟩ := hline i x
      rw [card_insert_of_notMem hj]
      by_cases h : i = j
      · subst i
        rw [if_pos (mem_insert_self ..)]
        rw [if_neg hj] at ha
        have hev : (F j y ∩ F j x).card % 2 = 0 := by
          by_cases he : y = x
          · subst y; rw [inter_self, sz]
          · rw [disjoint_iff_inter_eq_empty.mp (par j y x he), card_empty]
        exact ⟨by omega, fun hn => (hn (mem_insert_self ..)).elim⟩
      · rw [meet j i (Ne.symm h)] at ht
        simp only [mem_insert, h, false_or]
        exact ⟨by omega, fun hn => by have := hb hn; omega⟩

lemma even_weight (F : Fin 5 → Fin 10 → Finset P)
    (partition : ∀ i (S : Finset P), ∑ x, (S ∩ F i x).card = S.card)
    (S : Finset P) (h : ∀ i x, (S ∩ F i x).card % 2 = 0) :
    2 ∣ S.card := by
  rw [← partition 0 S]
  exact Finset.dvd_sum (fun x _ => Nat.dvd_of_mod_eq_zero (h 0 x))

lemma not_two (F : Fin 5 → Fin 10 → Finset P)
    (partition : ∀ i (S : Finset P), ∑ x, (S ∩ F i x).card = S.card)
    (S : Finset P) (h : ∀ i x, (S ∩ F i x).card % 2 = 0)
    (cross : ∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) : S.card ≠ 2 := by
  intro hs
  have sub (i : Fin 5) : ∃ x, S ⊆ F i x := by
    by_contra! hn
    have hz : ∑ x, (S ∩ F i x).card = 0 := by
      apply sum_eq_zero
      intro x _
      have hl : (S ∩ F i x).card < S.card := by
        apply card_lt_card
        exact ⟨inter_subset_left, fun he => hn x (he.trans inter_subset_right)⟩
      have := h i x
      omega
    rw [partition, hs] at hz
    omega
  obtain ⟨x, hx⟩ := sub 0
  obtain ⟨y, hy⟩ := sub 1
  have hle := card_le_card (subset_inter hx hy)
  rw [hs, cross 0 1 (by decide)] at hle
  omega

lemma circuit (F : Fin 5 → Fin 10 → Finset P)
    (partition : ∀ i (S : Finset P), ∑ x, (S ∩ F i x).card = S.card)
    (S : Finset P) (hw : S.card % 4 = 2)
    (he : ∀ i x, (S ∩ F i x).card % 2 = 0)
    (hm : ∀ T : Finset P, T.card % 4 = 2 → (∀ i x, (T ∩ F i x).card % 2 = 0) →
      S.card ≤ T.card) :
    ∀ T ⊂ S, T.Nonempty → ¬ (∀ i x, (T ∩ F i x).card % 2 = 0) := by
  intro T ht hpos h
  have hlt := card_lt_card ht
  have hd := even_weight F partition T h
  have ht0 := card_pos.mpr hpos
  have hs := card_sdiff_of_subset ht.1
  by_cases h₂ : T.card % 4 = 2
  · exact (not_le.mpr hlt) (hm T h₂ h)
  have hc : ∀ i x, ((S \ T) ∩ F i x).card % 2 = 0 := by
    intro i x
    have eq : (S \ T) ∩ F i x = (S ∩ F i x) \ (T ∩ F i x) := by
      ext p
      simp only [mem_inter, mem_sdiff]
      tauto
    rw [eq, card_sdiff_of_subset (inter_subset_inter ht.1 (Subset.refl _))]
    have := he i x
    have := h i x
    omega
  have := hm (S \ T) (by omega) hc
  omega

/-- Switching two parallel lines preserves all parities and the weight
modulo four. Minimality therefore bounds their combined intersection. -/
lemma switch_pair (F : Fin 5 → Fin 10 → Finset P)
    (sz : ∀ i x, (F i x).card = 10)
    (par : ∀ i x y, x ≠ y → Disjoint (F i x) (F i y))
    (meet : ∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1)
    (S : Finset P) (hw : S.card % 4 = 2)
    (he : ∀ i x, (S ∩ F i x).card % 2 = 0)
    (hm : ∀ T : Finset P, T.card % 4 = 2 → (∀ i x, (T ∩ F i x).card % 2 = 0) →
      S.card ≤ T.card) (i : Fin 5) (x y : Fin 10) (hne : x ≠ y) :
    (S ∩ F i x).card + (S ∩ F i y).card ≤ 10 := by
  let U := F i x ∪ F i y
  have hU : U.card = 20 := by
    unfold U
    rw [card_union_of_disjoint (par i x y hne), sz, sz]
  have hsplit (T : Finset P) :
      (T ∩ U).card = (T ∩ F i x).card + (T ∩ F i y).card := by
    unfold U
    rw [inter_union_distrib_left, card_union_of_disjoint]
    exact (par i x y hne).mono inter_subset_right inter_subset_right
  have ev (j : Fin 5) (z : Fin 10) : ((S ∆ U) ∩ F j z).card % 2 = 0 := by
    have ht := toggle_line S U (F j z)
    rw [inter_comm U, hsplit] at ht
    have hz := he j z
    by_cases hij : j = i
    · subst j
      have hh (w : Fin 10) : (F i z ∩ F i w).card % 2 = 0 := by
        by_cases heq : z = w
        · subst w; rw [inter_self, sz]
        · rw [disjoint_iff_inter_eq_empty.mp (par i z w heq), card_empty]
      have := hh x
      have := hh y
      omega
    · rw [meet j i hij, meet j i hij] at ht
      omega
  have h := toggle S U
  rw [hsplit, hU] at h
  have hx := he i x
  have hy := he i y
  have := hm _ (by omega : (S ∆ U).card % 4 = 2) ev
  omega

set_option maxHeartbeats 800000 in
lemma coordinates (h : HasMOLS 10 3) :
    ∃ f : Fin 5 → (Fin 10 × Fin 10) → Fin 10,
      ∀ i j, i ≠ j → Function.Bijective (fun p => (f i p, f j p)) := by
  obtain ⟨L,hl,ho⟩ := h
  let f : Fin 5 → (Fin 10 × Fin 10) → Fin 10 :=
    ![Prod.fst, Prod.snd, fun p => L 0 p.1 p.2, fun p => L 1 p.1 p.2, fun p => L 2 p.1 p.2]
  have row (u : Fin 3) {p q : Fin 10 × Fin 10}
      (h₁ : p.1 = q.1) (h₂ : L u p.1 p.2 = L u q.1 q.2) : p = q := by
    rw [h₁] at h₂
    exact Prod.ext h₁ ((hl u).1 q.1 |>.1 <| h₂)
  have col (u : Fin 3) {p q : Fin 10 × Fin 10}
      (h₁ : p.2 = q.2) (h₂ : L u p.1 p.2 = L u q.1 q.2) : p = q := by
    rw [h₁] at h₂
    exact Prod.ext (((hl u).2 q.2).1 h₂) h₁
  have sqs (u v : Fin 3) (huv : u ≠ v) {p q : Fin 10 × Fin 10}
      (h₁ : L u p.1 p.2 = L u q.1 q.2) (h₂ : L v p.1 p.2 = L v q.1 q.2) : p = q :=
    ho u v huv (Prod.ext h₁ h₂)
  refine ⟨f, fun i j hij => Finite.injective_iff_bijective.mp ?_⟩
  intro p q hpq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hpq
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp [f] at h₁ h₂
    first
    | exact Prod.ext h₁ h₂
    | exact Prod.ext h₂ h₁
    | exact row _ h₁ h₂
    | exact col _ h₁ h₂
    | exact row _ h₂ h₁
    | exact col _ h₂ h₁
    | exact sqs _ _ (by decide) h₁ h₂

lemma make_net (h : HasMOLS 10 3) :
    ∃ F : Fin 5 → Fin 10 → Finset (Fin 10 × Fin 10),
      (∀ i x, (F i x).card = 10) ∧
      (∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) ∧
      (∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) ∧
      (∀ i (S : Finset (Fin 10 × Fin 10)), ∑ x, (S ∩ F i x).card = S.card) := by
  obtain ⟨f, hf⟩ := coordinates h
  let L := fun i x => univ.filter fun p => f i p = x
  have mem (i x p) : p ∈ L i x ↔ f i p = x := by simp [L]
  have hc (i j : Fin 5) (hij : i ≠ j) (x y : Fin 10) : (L i x ∩ L j y).card = 1 := by
    obtain ⟨p,hp⟩ := (hf i j hij).2 (x,y)
    refine card_eq_one.mpr ⟨p, ?_⟩
    ext q
    rw [mem_inter, mem, mem, mem_singleton]
    exact ⟨fun he => (hf i j hij).1 ((Prod.ext he.1 he.2).trans hp.symm),
      by rintro rfl; exact Prod.mk.inj hp⟩
  have hs (i : Fin 5) (S : Finset (Fin 10 × Fin 10)) :
      ∑ x, (S ∩ L i x).card = S.card := by
    have eq (x : Fin 10) : S ∩ L i x = S.filter (fun p => f i p = x) := by
      ext p
      rw [mem_inter, mem, mem_filter]
    simp_rw [eq]
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  refine ⟨L, ?_, ?_, hc, hs⟩
  · intro i x
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← hs j (L i x)]
    simp [hc i j (Ne.symm hj)]
  · intro i x y hxy
    exact disjoint_left.mpr fun p hx hy =>
      hxy (((mem i x p).mp hx).symm.trans ((mem i y p).mp hy))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001438.R1.H1.lean
-- Credit: @ahmeterdempmk (PR #20839, explicit pair found by computer search).
set_option maxHeartbeats 1500000 in
lemma pair_exists : HasMOLS 10 2 := by
  let sqA : Fin 10 → Fin 10 → Fin 10 :=
    ![![1, 0, 2, 6, 8, 3, 7, 5, 4, 9],
      ![0, 8, 3, 5, 4, 2, 1, 9, 7, 6],
      ![9, 6, 4, 1, 5, 0, 2, 7, 3, 8],
      ![2, 5, 9, 8, 0, 4, 6, 3, 1, 7],
      ![3, 7, 0, 4, 6, 9, 8, 1, 5, 2],
      ![7, 3, 1, 9, 2, 6, 4, 0, 8, 5],
      ![4, 2, 6, 0, 1, 7, 5, 8, 9, 3],
      ![8, 4, 7, 2, 3, 5, 9, 6, 0, 1],
      ![5, 9, 8, 3, 7, 1, 0, 2, 6, 4],
      ![6, 1, 5, 7, 9, 8, 3, 4, 2, 0]]

  let sqB : Fin 10 → Fin 10 → Fin 10 :=
    ![![5, 6, 0, 1, 7, 3, 4, 2, 8, 9],
      ![8, 0, 2, 3, 9, 6, 1, 4, 7, 5],
      ![3, 8, 7, 4, 6, 9, 2, 0, 5, 1],
      ![1, 4, 6, 8, 2, 5, 0, 7, 9, 3],
      ![4, 5, 1, 2, 3, 8, 9, 6, 0, 7],
      ![9, 1, 3, 0, 4, 7, 6, 5, 2, 8],
      ![0, 9, 4, 7, 8, 2, 5, 3, 1, 6],
      ![6, 3, 8, 5, 0, 1, 7, 9, 4, 2],
      ![7, 2, 5, 9, 1, 0, 3, 8, 6, 4],
      ![2, 7, 9, 6, 5, 4, 8, 1, 3, 0]]
  refine ⟨![sqA, sqB], ?_, ?_⟩
  · unfold IsLatin sqA sqB
    decide +kernel
  · unfold Orthogonal sqA sqB
    decide +kernel

/-- Exclude minimum weights 6, 10, 14. -/
def H1 : Prop :=
  ∀ F : Fin 5 → Fin 10 → Finset (Fin 10 × Fin 10),
    (∀ i x, (F i x).card = 10) →
    (∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) →
    (∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) →
    (∀ i (U : Finset (Fin 10 × Fin 10)), ∑ x, (U ∩ F i x).card = U.card) →
    ∀ S : Finset (Fin 10 × Fin 10), (S.card = 6 ∨ S.card = 10 ∨ S.card = 14) →
    (∀ i x, (S ∩ F i x).card % 2 = 0) →
    (∀ T ⊂ S, T.Nonempty → ¬ (∀ i x, (T ∩ F i x).card % 2 = 0)) →
    (∀ i x y, x ≠ y → (S ∩ F i x).card + (S ∩ F i y).card ≤ 10) →
    (∀ T : Finset (Fin 10 × Fin 10), T.card % 4 = 2 →
      (∀ i x, (T ∩ F i x).card % 2 = 0) → S.card ≤ T.card) → False

/-- Exclude minimum weights 18, 22. -/
def H2 : Prop :=
  ∀ F : Fin 5 → Fin 10 → Finset (Fin 10 × Fin 10),
    (∀ i x, (F i x).card = 10) →
    (∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) →
    (∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) →
    (∀ i (U : Finset (Fin 10 × Fin 10)), ∑ x, (U ∩ F i x).card = U.card) →
    ∀ S : Finset (Fin 10 × Fin 10), (S.card = 18 ∨ S.card = 22) →
    (∀ i x, (S ∩ F i x).card % 2 = 0) →
    (∀ T ⊂ S, T.Nonempty → ¬ (∀ i x, (T ∩ F i x).card % 2 = 0)) →
    (∀ i x y, x ≠ y → (S ∩ F i x).card + (S ∩ F i y).card ≤ 10) →
    (∀ T : Finset (Fin 10 × Fin 10), T.card % 4 = 2 →
      (∀ i x, (T ∩ F i x).card % 2 = 0) → S.card ≤ T.card) → False

/-- Exclude minimum weights 26, 30. -/
def H3 : Prop :=
  ∀ F : Fin 5 → Fin 10 → Finset (Fin 10 × Fin 10),
    (∀ i x, (F i x).card = 10) →
    (∀ i x y, x ≠ y → Disjoint (F i x) (F i y)) →
    (∀ i j, i ≠ j → ∀ x y, (F i x ∩ F j y).card = 1) →
    (∀ i (U : Finset (Fin 10 × Fin 10)), ∑ x, (U ∩ F i x).card = U.card) →
    ∀ S : Finset (Fin 10 × Fin 10), (S.card = 26 ∨ S.card = 30) →
    (∀ i x, (S ∩ F i x).card % 2 = 0) →
    (∀ T ⊂ S, T.Nonempty → ¬ (∀ i x, (T ∩ F i x).card % 2 = 0)) →
    (∀ i x y, x ≠ y → (S ∩ F i x).card + (S ∩ F i y).card ≤ 10) →
    (∀ T : Finset (Fin 10 × Fin 10), T.card % 4 = 2 →
      (∀ i x, (T ∩ F i x).card % 2 = 0) → S.card ≤ T.card) → False

lemma no_triple (h₁ : H1) (h₂ : H2) (h₃ : H3) : ¬ HasMOLS 10 3 := by
  classical
  intro h
  obtain ⟨F, sz, par, meet, part⟩ := make_net h
  obtain ⟨A, ha, hl⟩ := select_lines F sz par meet part univ
  simp only [card_univ, Fintype.card_fin] at ha
  have h30 : A.card = 30 := by omega
  let C := (univ : Finset (Finset (Fin 10 × Fin 10))).filter fun U =>
    U.card % 4 = 2 ∧ ∀ i x, (U ∩ F i x).card % 2 = 0
  have hA : A ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
    intro i x
    have t := (hl i x).1
    simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at t
    omega
  obtain ⟨S, hs, hmin⟩ := exists_min_image C Finset.card ⟨A, hA⟩
  obtain ⟨hw, he⟩ := (mem_filter.mp hs).2
  have hm : ∀ T : Finset (Fin 10 × Fin 10), T.card % 4 = 2 →
      (∀ i x, (T ∩ F i x).card % 2 = 0) → S.card ≤ T.card :=
    fun T ht hv => hmin T (mem_filter.mpr ⟨mem_univ _, ht, hv⟩)
  have hu : S.card ≤ A.card := hmin A hA
  have hn := not_two F part S he meet
  have hc := circuit F part S hw he hm
  have hp := switch_pair F sz par meet S hw he hm
  by_cases hlo : S.card ≤ 14
  · exact h₁ F sz par meet part S (by omega) he hc hp hm
  by_cases hmid : S.card ≤ 22
  · exact h₂ F sz par meet part S (by omega) he hc hp hm
  exact h₃ F sz par meet part S (by omega) he hc hp hm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a001438.main := by
  intro h₁ h₂ h₃
  apply IsGreatest.csSup_eq
  refine ⟨pair_exists, ?_⟩
  intro k hk
  change k ≤ 2
  by_contra! h
  have hle : 3 ≤ k := by omega
  obtain ⟨L, hL, ho⟩ := (show HasMOLS 10 k from hk)
  apply no_triple h₁ h₂ h₃
  exact ⟨fun i => L (Fin.castLE hle i), fun i => hL _, fun i j hij =>
    ho _ _ (fun e => hij (Fin.castLE_injective hle e))⟩

end OMA.R_oeis_a001438_R2

