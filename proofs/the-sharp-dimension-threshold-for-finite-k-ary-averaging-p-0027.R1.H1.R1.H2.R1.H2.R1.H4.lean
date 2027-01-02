import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H2_R1

/-!
# Finite averaging in the coprime upper band

1. A maximal protected set of at least k nonbackground positions admits a
   short integral lift. The lift extends across changes of protection.
2. For a smaller set the prime count leaves room for a second descent
   argument. Keep rigid states with a small protected set out of the
   energy induction. Enter with two heavy values, and replace any move
   into an excluded state by studying the residues before and after it.
-/

namespace AveragingLift

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

open Finset
open scoped Pointwise

namespace Lift

private def Realizes {ι : Type} [DecidableEq ι] (f : ι → ℤ) (S : Finset ι) (A : Finset ℤ) : Prop :=
  A.Nonempty ∧
  (∀ x ∈ A, ∀ y ∈ A, ∃ T ⊆ S, ∑ i ∈ T, f i = x-y) ∧
  (∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x-y) → ∀ i ∈ S, d ∣ f i) ∧
  (∃ x ∈ A, ∃ y ∈ A, x-y = (∑ i ∈ S, (f i).toNat : ℕ))

private lemma initial_chain {ι : Type} [DecidableEq ι] (f : ι → ℤ) (S : Finset ι) :
    ∃ C : Finset (Finset ι),
      ∅ ∈ C ∧ S ∈ C ∧ (S.filter fun i => 0 < f i) ∈ C ∧
      (∀ X ∈ C, X ⊆ S) ∧ (∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X) ∧
      (∀ i ∈ S, ∃ X ∈ C, ∃ Y ∈ C, (∑ j ∈ X, f j) - (∑ j ∈ Y, f j) = f i) ∧
      C.card = S.card + 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image S f hn
      obtain ⟨C,h0,ht,hp,hsub,hcmp,hstep,hcard⟩ := ih (S.erase i) (erase_ssubset hi)
      have sub (X) (hx : X ∈ C) : X ⊆ S := (hsub X hx).trans (erase_subset _ _)
      have hSC : S ∉ C := fun h => notMem_erase _ _ (hsub _ h hi)
      refine ⟨insert S C, mem_insert_of_mem h0, mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h : 0 < f i
        · have hp' : (S.filter fun j => 0 < f j) = S :=
            filter_true_of_mem (fun j hj => h.trans_le (hmin j hj))
          rw [hp']
          exact mem_insert_self _ _
        · have hp' : (S.filter fun j => 0 < f j) = (S.erase i).filter fun j => 0 < f j := by
            ext j
            by_cases hj : j = i
            · subst j
              simp [h]
            · simp [hj]
          rw [hp']
          exact mem_insert_of_mem hp
      · intro X hX
        rcases mem_insert.mp hX with rfl | hX
        · exact Subset.rfl
        · exact sub _ hX
      · intro X hX Y hY
        rcases mem_insert.mp hX with ex | hx <;> rcases mem_insert.mp hY with ey | hy
        · rw [ex,ey]
          exact Or.inl Subset.rfl
        · rw [ex]
          exact Or.inr (sub _ hy)
        · rw [ey]
          exact Or.inl (sub _ hx)
        · exact hcmp _ hx _ hy
      · intro j hj
        by_cases e : j = i
        · subst j
          refine ⟨S,mem_insert_self _ _,S.erase i,mem_insert_of_mem ht,?_⟩
          rw [sum_erase_eq_sub hi]
          abel
        · obtain ⟨X,hX,Y,hY,hf⟩ := hstep j (mem_erase.mpr ⟨e,hj⟩)
          exact ⟨X,mem_insert_of_mem hX,Y,mem_insert_of_mem hY,hf⟩
      · rw [card_insert_of_notMem hSC, hcard, card_erase_add_one hi]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨{∅}, by simp⟩

/-- For a minimal zero packet the sums on the chain of prefixes are distinct,
except for the endpoints. A backwards difference is the sum on a complement. -/
theorem atom {ι : Type} [DecidableEq ι] (f : ι → ℤ) (S : Finset ι) (hn : S.Nonempty)
    (hs : ∑ i ∈ S, f i = 0)
    (hm : ∀ T : Finset ι, T ⊂ S → T.Nonempty → ∑ i ∈ T, f i ≠ 0) :
    ∃ A : Finset ℤ, Realizes f S A ∧ S.card ≤ A.card := by
  obtain ⟨C,h0,ht,hp,hsub,hcmp,hstep,hcard⟩ := initial_chain f S
  let val := fun T : Finset ι => ∑ i ∈ T, f i
  have hin (X) (hX : X ∈ C) : val X ∈ C.image val := mem_image_of_mem _ hX
  obtain ⟨i,hi⟩ := hn
  obtain ⟨U,hU,_⟩ := hstep i hi
  refine ⟨C.image val, ⟨⟨_,hin _ hU⟩,?_,?_,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    rcases hcmp X hX Y hY with h | h
    · have hdiff : Y \ X ⊆ S := sdiff_subset.trans (hsub _ hY)
      refine ⟨S \ (Y \ X), sdiff_subset, ?_⟩
      unfold val
      rw [sum_sdiff_eq_sub hdiff, sum_sdiff_eq_sub h, hs]
      abel
    · exact ⟨X \ Y, sdiff_subset.trans (hsub _ hX), sum_sdiff_eq_sub h⟩
  · intro d hd i hi
    obtain ⟨X,hX,Y,hY,hf⟩ := hstep i hi
    rw [← hf]
    exact hd _ (hin _ hX) _ (hin _ hY)
  · refine ⟨_,hin _ hp,_,hin _ h0,?_⟩
    unfold val
    rw [sum_empty,sub_zero,sum_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    split <;> omega
  · have mono (X Y : Finset ι) (hY : Y ∈ C.erase S) (h : X ⊆ Y) (e : val X = val Y) :
        X = Y := by
      by_contra hne
      have hlt : Y \ X ⊂ S := by
        have hproper := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub Y (mem_of_mem_erase hY),(mem_erase.mp hY).1⟩
        exact ⟨sdiff_subset.trans hproper.1,fun h' => hproper.2 (h'.trans sdiff_subset)⟩
      have hne' := sdiff_nonempty.mpr (show ¬ Y ⊆ X from
        fun h' => hne (Subset.antisymm h h'))
      apply hm _ hlt hne'
      rw [sum_sdiff_eq_sub h]
      exact sub_eq_zero.mpr e.symm
    have inj : Set.InjOn val ↑(C.erase S) := by
      intro X hX Y hY e
      rcases hcmp _ (mem_of_mem_erase hX) _ (mem_of_mem_erase hY) with h | h
      · exact mono _ _ hY h e
      · exact (mono _ _ hX h e.symm).symm
    have sub : (C.erase S).image val ⊆ C.image val := Finset.image_mono val (erase_subset _ _)
    have hc := card_le_card sub
    rw [card_image_of_injOn inj] at hc
    have := card_erase_add_one ht
    omega

end Lift

namespace Lift
open Finset
open scoped Pointwise

/-! Equality in the elementary integer sumset bound. Removing either
minimum deletes precisely the minimum of the sumset in the equality case. -/

private lemma drop_min_subset (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.erase (A.min' ha) + B ⊆ (A + B).erase (A.min' ha + B.min' hb) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  have := A.min'_le _ hx
  have := B.min'_le _ hy
  exact mem_erase.mpr ⟨by omega, add_mem_add hx hy⟩

private lemma drop_min_card (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    (A.erase (A.min' ha) + B).card + 1 ≤ (A+B).card := by
  have h := card_le_card (drop_min_subset A B ha hb)
  have he := card_erase_add_one (add_mem_add (A.min'_mem ha) (B.min'_mem hb))
  omega

theorem plus_lower (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + B.card ≤ (A+B).card + 1 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have he := card_erase_add_one (A.min'_mem ha)
    by_cases hn : (A.erase (A.min' ha)).Nonempty
    · have := ih _ (erase_ssubset (A.min'_mem ha)) hn
      have := drop_min_card A B ha hb
      omega
    · have : (A.erase (A.min' ha)).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
      have h : B.card ≤ (A+B).card := card_le_card_add_left ha
      omega

private lemma tail_live (A : Finset ℤ) (ha : A.Nonempty) (h : 2 ≤ A.card) :
    (A.erase (A.min' ha)).Nonempty := by
  have := card_erase_add_one (A.min'_mem ha)
  exact card_pos.mp (by omega)

private lemma drop_min_exact (A B : Finset ℤ) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : 2 ≤ A.card) (hc : (A+B).card < A.card + B.card) :
    A.erase (A.min' ha) + B = (A + B).erase (A.min' ha + B.min' hb) := by
  apply eq_of_subset_of_card_le (drop_min_subset A B ha hb)
  have := plus_lower _ B (tail_live A ha h) hb
  have := card_erase_add_one (A.min'_mem ha)
  have := card_erase_add_one (add_mem_add (A.min'_mem ha) (B.min'_mem hb))
  omega

private def firstJump (A : Finset ℤ) (ha : 2 ≤ A.card) : ℤ :=
  let h := card_pos.mp (show 0 < A.card by omega)
  (A.erase (A.min' h)).min' (tail_live A h ha) - A.min' h

private lemma firstJump_pos (A : Finset ℤ) (ha : 2 ≤ A.card) :
    0 < firstJump A ha := by
  have h := card_pos.mp (show 0 < A.card by omega)
  have hm := (A.erase (A.min' h)).min'_mem (tail_live A h ha)
  have := A.min'_le _ (mem_of_mem_erase hm)
  have := (mem_erase.mp hm).1
  unfold firstJump
  dsimp only
  omega

private lemma firstJump_le (A B : Finset ℤ) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hc : (A+B).card < A.card + B.card) :
    firstJump A ha ≤ firstJump B hb := by
  have h := card_pos.mp (show 0 < A.card by omega)
  have g := card_pos.mp (show 0 < B.card by omega)
  have hm := (B.erase (B.min' g)).min'_mem (tail_live B g hb)
  have hz := add_mem_add (A.min'_mem h) (mem_of_mem_erase hm)
  have he := mem_erase.mpr (And.intro (show A.min' h +
      (B.erase (B.min' g)).min' (tail_live B g hb) ≠ A.min' h + B.min' g from
    fun h' => (mem_erase.mp hm).1 (add_left_cancel h')) hz)
  rw [← drop_min_exact A B h g ha hc] at he
  obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp he
  have := (A.erase (A.min' h)).min'_le _ hx
  have := B.min'_le _ hy
  unfold firstJump
  dsimp only
  omega

private lemma firstJump_eq (A B : Finset ℤ) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hc : (A+B).card < A.card + B.card) :
    firstJump A ha = firstJump B hb :=
  le_antisymm (firstJump_le A B ha hb hc)
    (firstJump_le B A hb ha (by rwa [add_comm B A, Nat.add_comm B.card A.card]))

private lemma ladder (A B : Finset ℤ) (ha : A.Nonempty) (hb : 2 ≤ B.card)
    (hc : (A+B).card < A.card + B.card) :
    (∀ x ∈ A, firstJump B hb ∣ x - A.min' ha) ∧
    A.max' ha - A.min' ha = ((A.card : ℤ) - 1) * firstJump B hb := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : 2 ≤ A.card
    · let T := A.erase (A.min' ha)
      have ht : T.Nonempty := tail_live A ha h
      have he : T.card + 1 = A.card := card_erase_add_one (A.min'_mem ha)
      have htc : (T+B).card < T.card + B.card := by
        have hh : (T+B).card + 1 ≤ (A+B).card :=
          drop_min_card A B ha (card_pos.mp (by omega))
        omega
      obtain ⟨hdiv,hspan⟩ := ih T (erase_ssubset (A.min'_mem ha)) ht htc
      have hj : T.min' ht - A.min' ha = firstJump B hb := firstJump_eq A B h hb hc
      constructor
      · intro x hx
        by_cases hxm : x = A.min' ha
        · rw [hxm, sub_self]
          exact dvd_zero _
        have hdx := hdiv x (mem_erase.mpr ⟨hxm,hx⟩)
        rw [show x - A.min' ha = (x - T.min' ht) + firstJump B hb by omega]
        exact dvd_add hdx (dvd_refl _)
      · have hm : T.max' ht = A.max' ha := by
          have hmx := A.min'_lt_max'_of_card h
          exact le_antisymm (A.le_max' _ (mem_of_mem_erase (T.max'_mem ht)))
            (T.le_max' _ (mem_erase.mpr ⟨hmx.ne',A.max'_mem ha⟩))
        rw [← hm, ← he, Nat.cast_add, Nat.cast_one]
        linear_combination hspan + hj
    · have hpos := card_pos.mpr ha
      obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
      simp

theorem common_step (A B : Finset ℤ) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hc : (A+B).card < A.card + B.card) :
    ∃ d : ℤ, 0 < d ∧ (∀ x ∈ A, ∀ y ∈ A, d ∣ x-y) ∧
      (∀ x ∈ B, ∀ y ∈ B, d ∣ x-y) ∧
      A.max' (by exact card_pos.mp (by omega)) - A.min' (by exact card_pos.mp (by omega)) =
        ((A.card : ℤ)-1)*d ∧
      B.max' (by exact card_pos.mp (by omega)) - B.min' (by exact card_pos.mp (by omega)) =
        ((B.card : ℤ)-1)*d := by
  have hA := ladder A B (card_pos.mp (by omega)) hb hc
  have hB := ladder B A (card_pos.mp (by omega)) ha
    (by rwa [add_comm B A, Nat.add_comm B.card A.card])
  rw [firstJump_eq A B ha hb hc] at hB
  refine ⟨_,firstJump_pos B hb,?_,?_,hA.2,hB.2⟩
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hA.1 x hx) (hA.1 y hy)
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hB.1 x hx) (hB.1 y hy)

end Lift

open Finset
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

namespace Lift

-- Clearing and the gcd argument adapt the merged parent reduction
-- R1.H1.R1.H2.R1.H2.R1, following its use of @bigdegenenergy's method.

/-- At small positive mass, a modular zero subsum is a genuine zero subsum.
No assumption on the number of initially zero positions is needed. -/
private lemma weights_zero_subsum {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (w : Fin n → ℤ) (hsum : ∑ i, w i = 0) (hbound : ∑ i, (w i).toNat < k)
    (hnc : ∃ i, w i ≠ 0) :
    ∃ S : Finset (Fin n), S.card = k ∧ (∑ i ∈ S, w i) = 0 ∧ ∃ i ∈ S, w i ≠ 0 := by
  let T := Finset.univ.filter fun i => w i ≠ 0
  by_cases ht : T.card ≤ k
  · obtain ⟨S,hTS,_,hS⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) ht
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨i,hi⟩ := hnc
    refine ⟨S,hS,?_,i,hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),hi⟩
    rw [← hsum]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    by_contra h
    exact hj (hTS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨P,hPT,hP⟩ := Finset.exists_subset_card_eq (s := T) (n := k) (by omega)
  obtain ⟨U,hPU,_,hU⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ P)
    (n := 2*k-1) (by omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨S,hSU,hS,hd⟩ := Int.erdos_ginzburg_ziv w (s := U) (n := k) (by omega)
  have hupper (A : Finset (Fin n)) : ∑ i ∈ A, w i < (k : ℤ) := by
    calc
      ∑ i ∈ A, w i ≤ ∑ i ∈ A, ((w i).toNat : ℤ) :=
        Finset.sum_le_sum (fun i _ => by omega)
      _ ≤ ∑ i, ((w i).toNat : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => by positivity)
      _ < (k : ℤ) := by exact_mod_cast hbound
  refine ⟨S,hS,?_,?_⟩
  · have hu := hupper S
    have hl := hupper Sᶜ
    have he := Finset.sum_add_sum_compl S w
    rw [hsum] at he
    by_contra h
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have := Int.le_of_dvd (by omega : 0 < -(∑ i ∈ S, w i)) (dvd_neg.mpr hd)
      omega
    · have := Int.le_of_dvd hpos hd
      omega
  · by_contra h
    push Not at h
    have hdis : Disjoint P S := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (Finset.mem_filter.mp (hPT hi)).2 (h i hj)
    have hle := Finset.card_le_card (Finset.union_subset hPU hSU)
    rw [Finset.card_union_of_disjoint hdis, hP, hS, hU] at hle
    omega

/-- Successively clear nonempty zero subsums until the support is empty. -/
private lemma mixable_of_weight_bound {k n : ℕ} (hk : 3 ≤ k) (hn : 2*k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (δ : ℤ) (hδ : δ ≠ 0)
    (w : Fin n → ℤ) (hw : ∀ i, E i = w i * δ) (hbound : ∑ i, (w i).toNat < k) :
    Mixable k (fun i => (E i : ℚ)) := by
  have hws : ∑ i, w i = 0 := by
    have he : (∑ i, w i)*δ = 0 := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl (fun i _ => hw i), hsum]
    exact (mul_eq_zero.mp he).resolve_right hδ
  have aux (m : ℕ) : ∀ f : Fin n → ℤ, (∑ i, f i) = 0 → (∑ i, (f i).toNat) < k →
      (Finset.univ.filter fun i => f i ≠ 0).card ≤ m →
      Mixable k (fun i => ((f i * δ : ℤ) : ℚ)) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro f hf hb hm
      by_cases hc : ∃ i, f i ≠ 0
      · obtain ⟨S,hS,hs,i,hi,hfi⟩ := weights_zero_subsum hk hn f hf hb hc
        let g : Fin n → ℤ := fun j => if j ∈ S then 0 else f j
        have hg : ∑ j, g j = 0 := by
          rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (fun j hj => by simp [g,hj]),
            zero_add, Finset.sum_congr rfl (g := f) (fun j hj => by simp [g, Finset.mem_compl.mp hj])]
          rw [← Finset.sum_add_sum_compl S, hs, zero_add] at hf
          exact hf
        have hgb : ∑ j, (g j).toNat < k := by
          refine lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => ?_)) hb
          unfold g
          split_ifs <;> simp
        let T := Finset.univ.filter fun j => f j ≠ 0
        have ht : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
        have hlt : (Finset.univ.filter fun j => g j ≠ 0).card < m := by
          have hsub : (Finset.univ.filter fun j => g j ≠ 0) ⊆ T.erase i := by
            intro j hj
            have hne := (Finset.mem_filter.mp hj).2
            have hjS : j ∉ S := fun hh => hne (by simp [g,hh])
            exact Finset.mem_erase.mpr ⟨fun he => hjS (he.symm ▸ hi),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [g, hjS] using hne⟩⟩
          exact lt_of_le_of_lt (Finset.card_le_card hsub)
            (lt_of_lt_of_le (Finset.card_erase_lt_of_mem ht) hm)
        obtain ⟨u,hu,hu'⟩ := ih _ hlt g hg hgb le_rfl
        refine ⟨u,.head ?_ hu,hu'⟩
        refine ⟨S,hS,?_⟩
        have hz : ∑ j ∈ S, ((f j * δ : ℤ) : ℚ) = 0 := by
          exact_mod_cast (show ∑ j ∈ S, f j * δ = 0 by rw [← Finset.sum_mul,hs,zero_mul])
        funext j
        rw [hz]
        by_cases hj : j ∈ S <;> simp [g,hj]
      · push Not at hc
        exact ⟨_,.refl,fun i j => by simp [hc]⟩
  simpa only [hw] using aux _ w hws hbound le_rfl

/-- A short integral lift factors through the scale forced by legality.
Once its sum vanishes, either short side bounds the positive mass. -/
theorem conclude {k n : ℕ} (hk : 3 ≤ k) (hn : 3*k < n)
    (E : Fin n → ℤ) (b : ℤ) (hs : ∑ i, E i = 0)
    (hl : ∀ p ∈ n.primeFactors, ¬ p ∣ k → ∃ i j, ¬ (p:ℤ) ∣ E i - E j)
    (hco : k.Coprime n) (D : ℤ) (hD : 0 < D) (w : Fin n → ℤ)
    (hw : ∀ i, E i - b = w i * D)
    (hsmall : (∑ i, (w i).toNat) < 2*k ∧ (∑ i, (-w i).toNat) < 2*k)
    (hone : (∑ i, (w i).toNat) < k ∨ (∑ i, (-w i).toNat) < k) :
    Mixable k (fun i => (E i : ℚ)) := by
  have hc : IsCoprime (n : ℤ) D := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    by_contra hne
    obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpd : (p : ℤ) ∣ D := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left D n)
    have hpn : p ∣ n := hpg.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right D n))
    have hpk : ¬ p ∣ k := by
      intro h
      have h1 := Nat.dvd_gcd h hpn
      rw [hco.gcd_eq_one] at h1
      exact hp.ne_one (Nat.dvd_one.mp h1)
    obtain ⟨i,j,hij⟩ := hl p (Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩) hpk
    apply hij
    rw [show E i - E j = (E i - b) - (E j - b) by ring,hw,hw]
    exact dvd_sub (dvd_mul_of_dvd_right hpd _) (dvd_mul_of_dvd_right hpd _)
  have hsum : (∑ i, w i) * D = (n : ℤ) * (-b) := by
    rw [sum_mul, ← sum_congr rfl (fun i _ => hw i), sum_sub_distrib, hs,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub, mul_neg]
  have hd : (n : ℤ) ∣ ∑ i, w i := hc.dvd_of_dvd_mul_right ⟨-b,hsum⟩
  have he : ∑ i, w i = ((∑ i, (w i).toNat : ℕ):ℤ) - ((∑ i, (-w i).toNat : ℕ):ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by omega
  have hw0 : ∑ i, w i = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have := Int.le_of_dvd (by omega : 0 < -(∑ i, w i)) (dvd_neg.mpr hd)
      omega
    · have := Int.le_of_dvd h hd
      omega
  rw [hw0,zero_mul] at hsum
  have hb : b = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hsum.symm).resolve_left (by omega))
  exact mixable_of_weight_bound hk (by omega) E hs D hD.ne' w
    (fun i => by simpa only [hb,sub_zero] using hw i) (by omega)

end Lift

open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H2_R1
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open Finset
open scoped Pointwise
namespace Lift

variable {ι : Type} [DecidableEq ι]

private theorem join_parts (f : ι → ℤ) {S T : Finset ι} {A B : Finset ℤ}
    (h : Disjoint S T) (ha : Realizes f S A) (hb : Realizes f T B) :
    Realizes f (S ∪ T) (A+B) := by
  obtain ⟨⟨a,ha⟩,sa,da,x,hx,y,hy,ea⟩ := ha
  obtain ⟨⟨b,hb⟩,sb,db,u,hu,v,hv,eb⟩ := hb
  refine ⟨add_nonempty.mpr ⟨⟨_,ha⟩,⟨_,hb⟩⟩,?_,?_,x+u,mem_add.mpr ⟨_,hx,_,hu,rfl⟩,
    y+v,mem_add.mpr ⟨_,hy,_,hv,rfl⟩,?_⟩
  · intro r hr s hs
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hr
    obtain ⟨l,hl,m,hm,rfl⟩ := mem_add.mp hs
    obtain ⟨P,hP,eP⟩ := sa _ hi _ hl
    obtain ⟨Q,hQ,eQ⟩ := sb _ hj _ hm
    refine ⟨P ∪ Q,union_subset_union hP hQ,?_⟩
    rw [sum_union (Disjoint.mono hP hQ h),eP,eQ]
    ring
  · intro d hd i hi
    rcases mem_union.mp hi with hi | hi
    · refine da d (fun p hp q hq => ?_) i hi
      simpa only [add_sub_add_right_eq_sub] using
        hd (p+b) (mem_add.mpr ⟨_,hp,_,hb,rfl⟩) (q+b) (mem_add.mpr ⟨_,hq,_,hb,rfl⟩)
    · refine db d (fun p hp q hq => ?_) i hi
      simpa only [add_sub_add_left_eq_sub] using
        hd (a+p) (mem_add.mpr ⟨_,ha,_,hp,rfl⟩) (a+q) (mem_add.mpr ⟨_,ha,_,hq,rfl⟩)
  · rw [sum_union h, Nat.cast_add]
    omega

private theorem decompose (f : ι → ℤ) (S : Finset ι)
    (hs : ∑ i ∈ S, f i = 0) (hn : ∀ i ∈ S, f i ≠ 0) :
    ∃ L : List (Finset ℤ), Realizes f S L.sum ∧
      S.card ≤ (L.map Finset.card).sum ∧ ∀ A ∈ L, 2 ≤ A.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · by_cases hm : ∀ T : Finset ι, T ⊂ S → T.Nonempty → ∑ i ∈ T, f i ≠ 0
      · obtain ⟨A,hA,ha⟩ := atom f S h hs hm
        have htwo : 2 ≤ S.card := by
          have := card_pos.mpr h
          by_contra! hc
          obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
          exact hn i (mem_singleton_self _) (by simpa using hs)
        exact ⟨[A],by simpa using hA,by simpa using ha,by simpa using htwo.trans ha⟩
      push Not at hm
      obtain ⟨T,ht,htn,hz⟩ := hm
      have hd : S \ T ⊂ S := by
        obtain ⟨i,hi⟩ := htn
        exact ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh (ht.1 hi))).2 hi⟩
      obtain ⟨L,hl,cl,bl⟩ := ih T ht hz (fun i hi => hn i (ht.1 hi))
      obtain ⟨R,hr,cr,br⟩ := ih _ hd (by rw [sum_sdiff_eq_sub ht.1,hs,hz,sub_zero])
        (fun i hi => hn i (hd.1 hi))
      refine ⟨L ++ R,?_,?_,?_⟩
      · have he := join_parts f (disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)) hl hr
        rwa [union_sdiff_of_subset ht.1,← List.sum_append] at he
      · rw [List.map_append,List.sum_append]
        have := card_sdiff_add_card_eq_card ht.1
        omega
      · intro A hA
        exact (List.mem_append.mp hA).elim (bl A) (br A)
    · rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨[],?_,by simp,by simp⟩
      change Realizes f ∅ {0}
      simp [Realizes]

private def SmallSpan (d : ℤ) (A : Finset ℤ) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, d ∣ x-y ∧ x-y ≤ ((A.card : ℤ)-1)*d

private theorem sum_span (d : ℤ) (hd : 0 < d) (L : List (Finset ℤ))
    (h : ∀ A ∈ L, SmallSpan d A) : SmallSpan d L.sum := by
  induction L with
  | nil =>
    change SmallSpan d {0}
    simp [SmallSpan]
  | cons A L ih =>
    rw [List.sum_cons]
    obtain ⟨ha,ua⟩ := h _ List.mem_cons_self
    obtain ⟨hb,ub⟩ := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    refine ⟨add_nonempty.mpr ⟨ha,hb⟩,?_⟩
    intro x hx y hy
    obtain ⟨a,ma,b,mb,rfl⟩ := mem_add.mp hx
    obtain ⟨u,mu,v,mv,rfl⟩ := mem_add.mp hy
    obtain ⟨da,la⟩ := ua _ ma _ mu
    obtain ⟨db,lb⟩ := ub _ mb _ mv
    rw [add_sub_add_comm]
    refine ⟨dvd_add da db,(add_le_add la lb).trans ?_⟩
    rw [← add_mul]
    have := plus_lower A L.sum ha hb
    exact mul_le_mul_of_nonneg_right (by omega) hd.le

/-- Keep merging pairs as long as doing so costs no cardinality.
At termination the first summand pins the step of every other summand. -/
private theorem compress (L : List (Finset ℤ)) (hl : ∀ A ∈ L, 2 ≤ A.card)
    (hc : L.sum.card < (L.map Finset.card).sum) :
    ∃ d : ℤ, 0 < d ∧ SmallSpan d L.sum := by
  classical
  suffices aux : ∀ m : ℕ, ∀ R : List (Finset ℤ), R.length ≤ m →
      (∀ A ∈ R, 2 ≤ A.card) → R.sum.card < (R.map Finset.card).sum →
      ∃ d : ℤ, 0 < d ∧ SmallSpan d R.sum from aux _ L le_rfl hl hc
  intro m
  induction m with
  | zero =>
    intro R len _ hr
    have : R = [] := by simpa using len
    simp [this] at hr
  | succ m ih =>
    rintro (_ | ⟨A,R⟩) len hb hr
    · simp at hr
    have ha := hb _ List.mem_cons_self
    have ht (B) (hB : B ∈ R) := hb B (List.mem_cons_of_mem A hB)
    by_cases h : ∃ B ∈ R, A.card+B.card ≤ (A+B).card
    · obtain ⟨B,hB,hle⟩ := h
      have hp := List.perm_cons_erase hB
      have he : (A :: R).sum = ((A+B) :: R.erase B).sum := by
        rw [List.sum_cons,hp.sum_eq,List.sum_cons,List.sum_cons,add_assoc]
      rw [he]
      apply ih
      · have := hp.length_eq
        simp only [List.length_cons] at len this ⊢
        omega
      · intro C hC
        rcases List.mem_cons.mp hC with rfl | hC
        · omega
        exact ht C (hp.mem_iff.mpr (List.mem_cons_of_mem B hC))
      · rw [he] at hr
        simp only [List.map_cons,List.sum_cons,(hp.map Finset.card).sum_eq] at hr ⊢
        omega
    push Not at h
    obtain ⟨B,hB⟩ : ∃ B, B ∈ R := by
      cases R with
      | nil => simp at hr
      | cons B R => exact ⟨_,List.mem_cons_self⟩
    obtain ⟨d,hd,da,_,wa,_⟩ := common_step A B ha (ht _ hB) (h _ hB)
    refine ⟨d,hd,sum_span d hd _ ?_⟩
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · have hp : C.Nonempty := card_pos.mp (by omega)
      refine ⟨hp,fun x hx y hy => ⟨da _ hx _ hy,?_⟩⟩
      rw [← wa]
      exact sub_le_sub (le_max' _ _ hx) (min'_le _ _ hy)
    obtain ⟨e,_,_,dc,we,wc⟩ := common_step A C ha (ht _ hC) (h _ hC)
    have he : e = d := mul_left_cancel₀ (by omega : (A.card : ℤ)-1 ≠ 0) (we.symm.trans wa)
    subst e
    refine ⟨card_pos.mp (by have := ht _ hC; omega),fun x hx y hy => ⟨dc _ hx _ hy,?_⟩⟩
    rw [← wc]
    exact sub_le_sub (le_max' _ _ hx) (min'_le _ _ hy)

/-- Rectification for a zero-sum sequence. -/
private theorem balanced {k : ℕ} (hk : 3 ≤ k) (f : ι → ℤ) (S : Finset ι)
    (hc : k < S.card) (hs : ∑ i ∈ S, f i = 0) (hn : ∀ i ∈ S, f i ≠ 0)
    (hz : ∀ P ⊆ S, (k : ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0) :
    ∃ d : ℤ, 0 < d ∧ (∀ i ∈ S, d ∣ f i) ∧
      ((∑ i ∈ S, (f i).toNat : ℕ) : ℤ) < (k : ℤ)*d := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨L,⟨_,diff,dvd,top⟩,cl,bl⟩ := decompose f S hs hn
  have hi : L.sum.card ≤ k := by
    rw [← ZMod.card k, ← card_univ]
    apply card_le_card_of_injOn (fun x : ℤ => (x : ZMod k)) (fun _ _ => mem_univ _)
    intro x hx y hy e
    obtain ⟨T,ht,he⟩ := diff _ hy _ hx
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y k).mp e
    rw [← he] at hd
    exact (sub_eq_zero.mp (he.symm.trans (hz T ht hd))).symm
  obtain ⟨d,hd,_,step⟩ := compress L bl (by omega)
  refine ⟨d,hd,dvd d (fun x hx y hy => (step x hx y hy).1),?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := top
  rw [← hxy]
  exact lt_of_le_of_lt (step _ hx _ hy).2 (mul_lt_mul_of_pos_right (by omega) hd)

/-- A short signed lift, on just the indicated positions. -/
private def Short (k : ℕ) (f : ι → ℤ) (W : Finset ι) (d : ℤ) : Prop :=
  0 < d ∧ (∀ i ∈ W, d ∣ f i) ∧
    (∑ i ∈ W, (f i / d).toNat) < k ∧ (∑ i ∈ W, (-(f i / d)).toNat) < k

private theorem normalize {k : ℕ} (hk : 3 ≤ k) (f : ι → ℤ) (S : Finset ι)
    (hc : k < S.card) (hs : ∑ i ∈ S, f i = 0) (hn : ∀ i ∈ S, f i ≠ 0)
    (hz : ∀ P ⊆ S, (k : ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0) :
    ∃ d : ℤ, Short k f S d := by
  obtain ⟨d,hd,hdiv,hp⟩ := balanced hk f S hc hs hn hz
  let w := fun i => f i / d
  have hw (i) (hi : i ∈ S) : w i * d = f i := Int.ediv_mul_cancel (hdiv i hi)
  have hsum : ∑ i ∈ S, w i = 0 := by
    apply mul_right_cancel₀ hd.ne'
    rw [sum_mul,sum_congr rfl hw,hs,zero_mul]
  have he : ((∑ i ∈ S, (w i).toNat : ℕ) : ℤ) * d = ((∑ i ∈ S, (f i).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    by_cases h : 0 ≤ w i
    · rw [Int.toNat_of_nonneg h,hw i hi,Int.toNat_of_nonneg
        (by rw [← hw i hi]; exact mul_nonneg h hd.le)]
    · have h' : f i ≤ 0 := by
        rw [← hw i hi]
        exact mul_nonpos_of_nonpos_of_nonneg (by omega) hd.le
      rw [Int.toNat_of_nonpos (by omega : w i ≤ 0),Int.toNat_of_nonpos h']
      simp
  have hpos : (∑ i ∈ S, (w i).toNat) < k := by
    exact_mod_cast lt_of_mul_lt_mul_right (he.trans_lt hp) hd.le
  have hbal : ((∑ i ∈ S, (w i).toNat : ℕ) : ℤ) -
      ((∑ i ∈ S, (-w i).toNat : ℕ) : ℤ) = 0 := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,← hsum]
    exact sum_congr rfl (fun _ _ => by omega)
  exact ⟨d,hd,hdiv,hpos,show (∑ i ∈ S, (-w i).toNat) < k by omega⟩

/-- Adjoin the negative total. A packet containing it has an old packet
as its complement, so the lifting property survives. -/
private theorem rectify {k : ℕ} (hk : 3 ≤ k) (f : ι → ℤ) (W : Finset ι)
    (hc : k ≤ W.card) (hs : ∑ i ∈ W, f i ≠ 0) (hn : ∀ i ∈ W, f i ≠ 0)
    (hz : ∀ P ⊆ W, (k : ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0) :
    ∃ d : ℤ, Short k f W d := by
  let g : Option ι → ℤ := fun i => i.elim (-(∑ i ∈ W, f i)) f
  let S := insertNone W
  have hsum : ∑ i ∈ S, g i = 0 := by rw [sum_insertNone]; exact neg_add_cancel _
  have hg : ∀ i ∈ S, g i ≠ 0 := by
    rintro (_ | i) hi
    · exact neg_ne_zero.mpr hs
    exact hn i (by simpa [S] using hi)
  have old (P : Finset (Option ι)) (hp : P ⊆ S) (h : none ∉ P)
      (hd : (k : ℤ) ∣ ∑ i ∈ P, g i) : ∑ i ∈ P, g i = 0 := by
    let T := W.filter (fun i => some i ∈ P)
    have e : T.image some = P := by
      ext i
      cases i with
      | none => simp [h]
      | some i =>
        have hh (hi : some i ∈ P) : i ∈ W := by simpa [S] using hp hi
        simp [T,and_iff_right_of_imp hh]
    have he : ∑ i ∈ P, g i = ∑ i ∈ T, f i := by
      rw [← e,sum_image (by exact (Option.some_injective _).injOn)]
      rfl
    rw [he] at hd ⊢
    exact hz _ (filter_subset _ _) hd
  have good (P) (hp : P ⊆ S) (hd : (k : ℤ) ∣ ∑ i ∈ P, g i) : ∑ i ∈ P, g i = 0 := by
    by_cases h : none ∈ P
    · have e := old (S \ P) sdiff_subset (by simp [h])
        (by rw [sum_sdiff_eq_sub hp,hsum,zero_sub]; exact dvd_neg.mpr hd)
      rw [sum_sdiff_eq_sub hp,hsum,zero_sub,neg_eq_zero] at e
      exact e
    exact old P hp h hd
  obtain ⟨d,hd,hdiv,pa,na⟩ := normalize hk g S (by rw [card_insertNone]; omega) hsum hg good
  rw [sum_insertNone] at pa na
  exact ⟨d,hd,fun i hi => hdiv (some i) (by simpa [S] using hi),lt_of_le_of_lt (Nat.le_add_left _ _) pa,
    lt_of_le_of_lt (Nat.le_add_left _ _) na⟩

private theorem unit_outside {k : ℕ} {f : ι → ℤ} {S : Finset ι} {d : ℤ}
    (hs : Short k f S d) (hc : k ≤ S.card) (hn : ∀ i ∈ S, f i ≠ 0) (j : ι) :
    ∃ i ∈ S, i ≠ j ∧ (f i = d ∨ f i = -d) := by
  obtain ⟨_,hdiv,hp,hm⟩ := hs
  by_contra! h
  have hle : (∑ _i ∈ S, 2 : ℕ) ≤
      ∑ i ∈ S, ((f i / d).toNat + (-(f i / d)).toNat + (if i = j then 1 else 0)) := by
    refine sum_le_sum ?_
    intro i hi
    have he := Int.ediv_mul_cancel (hdiv i hi)
    have hz : f i / d ≠ 0 := fun hv => hn i hi (by rw [← he,hv,zero_mul])
    split
    · omega
    next hij =>
      have h1 : f i / d ≠ 1 := fun hv => (h i hi hij).1 (by rw [← he,hv,one_mul])
      have h2 : f i / d ≠ -1 := fun hv => (h i hi hij).2 (by rw [← he,hv,neg_one_mul])
      omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_ite_eq'] at hle
  split at hle <;> omega

variable {k n : ℕ}

private def Safe (Q : Finset ℕ) (f : Fin n → ℤ) (W : Finset (Fin n)) : Prop :=
  (∀ i ∈ W, f i ≠ 0) ∧ ∀ p ∈ Q, ∃ j ∉ W, ¬ (p:ℤ) ∣ f j

private def MaxSafe (Q : Finset ℕ) (f : Fin n → ℤ) (W : Finset (Fin n)) : Prop :=
  Safe Q f W ∧ ∀ T, Safe Q f T → T.card ≤ W.card

private theorem max_total {Q : Finset ℕ} {f : Fin n → ℤ} {W : Finset (Fin n)}
    (h : MaxSafe Q f W) (ht : ∀ p ∈ Q, (p : ℤ) ∣ ∑ i, f i)
    (j : Fin n) (hj : j ∉ W) (hn : f j ≠ 0) :
    ∑ i ∈ W, f i ≠ 0 := by
  intro hz
  have hs : Safe Q f (insert j W) := by
    refine ⟨?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hn
      exact h.1.1 i hi
    intro p hp
    by_contra! hn'
    have hd : (p:ℤ) ∣ ∑ i ∈ (insert j W)ᶜ, f i :=
      dvd_sum (fun i hi => hn' i (mem_compl.mp hi))
    have he := dvd_sub (ht p hp) hd
    rw [← sum_add_sum_compl (insert j W),add_sub_cancel_right,sum_insert hj,hz,add_zero] at he
    obtain ⟨i,hi,hnp⟩ := h.1.2 p hp
    exact hnp (if e : i = j then e.symm ▸ he else hn' i (by simp [hi,e]))
  have := h.2 _ hs
  rw [card_insert_of_notMem hj] at this
  omega

private theorem avoid_one {Q : Finset ℕ} {f : Fin n → ℤ}
    (h0 : Safe Q f ∅) (ht : ∀ p ∈ Q, (p : ℤ) ∣ ∑ i, f i) (j : Fin n) :
    ∀ p ∈ Q, ∃ i ≠ j, ¬ (p:ℤ) ∣ f i := by
  intro p hp
  by_contra! h
  have hd : (p:ℤ) ∣ ∑ i ∈ univ.erase j, f i :=
    dvd_sum fun i hi => h i (mem_erase.mp hi).1
  rw [sum_erase_eq_sub (mem_univ _)] at hd
  have he := dvd_sub (ht p hp) hd
  rw [sub_sub_cancel] at he
  obtain ⟨i,_,hi⟩ := h0.2 p hp
  exact hi (if e : i = j then e.symm ▸ he else h i e)

/-- Swap a unit for any excluded nonzero entry. Even if a prime has no
support inside W, it must have two witnesses outside. -/
private theorem swap_pool {Q : Finset ℕ} {f : Fin n → ℤ} {W : Finset (Fin n)}
    {d : ℤ} (h : MaxSafe Q f W) (ht : ∀ p ∈ Q, (p : ℤ) ∣ ∑ i, f i)
    (hd : ∀ i ∈ W, d ∣ f i) {u : Fin n} (hu : u ∈ W) (he : f u = d ∨ f u = -d)
    {j : Fin n} (hj : j ∉ W) (hn : f j ≠ 0) :
    MaxSafe Q f (insert j (W.erase u)) ∧ (insert j (W.erase u)).card = W.card := by
  have huj : u ≠ j := by rintro rfl; contradiction
  have hj' : j ∉ W.erase u := fun a => hj (mem_of_mem_erase a)
  have hc : (insert j (W.erase u)).card = W.card := by
    rw [card_insert_of_notMem hj',card_erase_add_one hu]
  refine ⟨⟨⟨?_,?_⟩,fun T hs => hc.symm ▸ h.2 T hs⟩,hc⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hn
    exact h.1.1 i (mem_of_mem_erase hi)
  intro p hp
  by_cases hv : (p:ℤ) ∣ d
  · have h0 : Safe Q f ∅ := ⟨by simp,fun p hp => by
      obtain ⟨i,_,hi⟩ := h.1.2 p hp
      exact ⟨i,by simp,hi⟩⟩
    obtain ⟨i,hi,hv'⟩ := avoid_one h0 ht j p hp
    refine ⟨i,fun a => hv' (hv.trans (hd i (mem_of_mem_erase ((mem_insert.mp a).resolve_left hi)))),hv'⟩
  exact ⟨u,by simp [huj],by rcases he with he | he <;> simpa [he] using hv⟩

private theorem short_max (hk : 3 ≤ k) {Q : Finset ℕ} {f : Fin n → ℤ}
    (ht : ∀ p ∈ Q, (p : ℤ) ∣ ∑ i, f i)
    (hz : ∀ P : Finset (Fin n), P.card ≤ k → Safe Q f P →
      (k : ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0)
    {W : Finset (Fin n)} (h : MaxSafe Q f W) (hc : k ≤ W.card)
    (j : Fin n) (hj : j ∉ W) (hn : f j ≠ 0) : ∃ d, Short k f W d := by
  refine rectify hk f W hc (max_total h ht j hj hn) h.1.1 (Rect.all_subsets hk f W ?_)
  intro P hP hp
  refine hz P hp ⟨fun i hi => h.1.1 _ (hP hi),?_⟩
  intro p hq
  obtain ⟨i,hi,he⟩ := h.1.2 p hq
  exact ⟨i,fun a => hi (hP a),he⟩

private theorem agree {f : Fin n → ℤ} {W : Finset (Fin n)} {u j : Fin n}
    {d e : ℤ} (h : Short k f W d) (he : Short k f (insert j (W.erase u)) e)
    (hc : k ≤ W.card) (hc' : k ≤ (insert j (W.erase u)).card)
    (hn : ∀ i ∈ W, f i ≠ 0) (hn' : ∀ i ∈ insert j (W.erase u), f i ≠ 0) :
    d = e := by
  obtain ⟨i,hi,hiu,hu⟩ := unit_outside h hc hn u
  obtain ⟨l,hl,hlj,hj⟩ := unit_outside he hc' hn' j
  have di := he.2.1 i (mem_insert_of_mem (mem_erase.mpr ⟨hiu,hi⟩))
  have dl := h.2.1 l (mem_of_mem_erase ((mem_insert.mp hl).resolve_left hlj))
  have de : d ∣ e := by rcases hj with a | a <;> simpa [a] using dl
  have ed : e ∣ d := by rcases hu with a | a <;> simpa [a] using di
  exact le_antisymm (Int.le_of_dvd he.1 de) (Int.le_of_dvd h.1 ed)

/-- Any safe set of size k suffices, even when the supports of the
dangerous primes have arbitrary intersections. -/
theorem large_safe (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (E : Fin n → ℤ) (b : ℤ) (hs : ∑ i, E i = 0)
    (hl : ∀ p ∈ n.primeFactors, ¬ p ∣ k → ∃ i j, ¬ (p:ℤ) ∣ E i - E j)
    (Q : Finset ℕ) (hq : ∀ p ∈ Q, p ∣ n) (hne : Q.Nonempty)
    (hz : ∀ P : Finset (Fin n), P.card ≤ k → Safe Q (fun i => E i - b) P →
      (k : ℤ) ∣ ∑ i ∈ P, (E i - b) → ∑ i ∈ P, (E i - b) = 0)
    (V : Finset (Fin n)) (hv : Safe Q (fun i => E i - b) V) (hv' : k ≤ V.card) :
    Mixable k (fun i => (E i : ℚ)) := by
  classical
  let f := fun i => E i - b
  let pools := (univ : Finset (Finset (Fin n))).filter (Safe Q f)
  obtain ⟨W,hW,hh⟩ := exists_max_image pools card
    ⟨V,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have h : MaxSafe Q f W := ⟨(mem_filter.mp hW).2,fun T hT =>
    hh T (mem_filter.mpr ⟨mem_univ _,hT⟩)⟩
  have hc := hv'.trans (h.2 _ hv)
  have ht (p) (hp : p ∈ Q) : (p : ℤ) ∣ ∑ i, f i := by
    unfold f
    rw [sum_sub_distrib,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hq p hp)) _)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨j,hj,hdiv⟩ := h.1.2 p hp
  have hjn : f j ≠ 0 := by intro e; apply hdiv; rw [e]; exact dvd_zero _
  obtain ⟨d,hd⟩ := short_max hk ht hz h hc j hj hjn
  obtain ⟨u,hu,_,eu⟩ := unit_outside hd hc h.1.1 j
  have sw (l : Fin n) (hlw : l ∉ W) (hnl : f l ≠ 0) :
      Short k f (insert l (W.erase u)) d := by
    obtain ⟨ht',hc'⟩ := swap_pool h ht hd.2.1 hu eu hlw hnl
    have hul : u ≠ l := fun e => hlw (e ▸ hu)
    have hcl := hc.trans hc'.ge
    obtain ⟨e,he⟩ := short_max hk ht hz ht' hcl u (by simp [hul]) (h.1.1 _ hu)
    rwa [agree hd he hc hcl h.1.1 ht'.1.1]
  have all_d (i : Fin n) : d ∣ f i := by
    by_cases hi : i ∈ W
    · exact hd.2.1 i hi
    by_cases hfi : f i = 0
    · rw [hfi]; exact dvd_zero _
    exact (sw _ hi hfi).2.1 i (mem_insert_self _ _)
  have hsafe : Safe Q f ((univ.filter (fun i => f i ≠ 0)).erase u) := by
    refine ⟨fun _ hi => (mem_filter.mp (mem_of_mem_erase hi)).2,?_⟩
    intro q hq'
    obtain ⟨l,_,hql⟩ := h.1.2 q hq'
    have hdq : ¬ (q:ℤ) ∣ d := fun a => hql (a.trans (all_d _))
    exact ⟨u,notMem_erase _ _,by rcases eu with e|e <;> simpa [e] using hdq⟩
  let U := univ.filter fun i => f i ≠ 0
  have heq : insert j W = U := by
    have sub : insert j W ⊆ U := by
      refine insert_subset (mem_filter.mpr ⟨mem_univ _,hjn⟩) ?_
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,h.1.1 _ hi⟩
    refine eq_of_subset_of_card_le sub ?_
    have hm := h.2 _ hsafe
    have hcu := card_erase_add_one (show u ∈ U from mem_filter.mpr ⟨mem_univ _,h.1.1 u hu⟩)
    rw [card_insert_of_notMem hj]
    exact hcu.ge.trans (Nat.add_le_add_right hm _)
  let w := fun i => f i / d
  have hw (i) : E i - b = w i * d := (Int.ediv_mul_cancel (all_d i)).symm
  have ep : (∑ i, (w i).toNat) = (w j).toNat + ∑ i ∈ W, (w i).toNat := by
    rw [← sum_insert (f := fun i => (w i).toNat) hj,heq]
    exact (sum_subset (subset_univ _) (fun i _ hi => by
      have : f i = 0 := by simpa [U] using hi
      simp [w,this])).symm
  have en : (∑ i, (-w i).toNat) = (-w j).toNat + ∑ i ∈ W, (-w i).toNat := by
    rw [← sum_insert (f := fun i => (-w i).toNat) hj,heq]
    exact (sum_subset (subset_univ _) (fun i _ hi => by
      have : f i = 0 := by simpa [U] using hi
      simp [w,this])).symm
  have hh' := sw j hj hjn
  have bp := hh'.2.2.1
  have bn := hh'.2.2.2
  have hj' : j ∉ W.erase u := fun a => hj (mem_of_mem_erase a)
  rw [sum_insert hj'] at bp bn
  have hpw := hd.2.2.1
  have hnw := hd.2.2.2
  refine conclude hk hn E b hs hl hco d hd.1 w hw ?_ ?_ <;>
    rw [ep,en] <;> unfold w <;> omega

/-- A transversal and a safe complement are dual. If there is no large
safe set, even a partially chosen transversal obeys the deficiency bound. -/
private theorem deficiency (f : Fin n → ℤ) (Q : Finset ℕ)
    (leg : ∀ p ∈ Q, ∃ i, ¬ (p:ℤ) ∣ f i)
    (small : ∀ W, Safe Q f W → W.card < k)
    (R : Finset (Fin n)) :
    (univ.filter fun i => f i ≠ 0).card + 1 ≤ k + R.card +
      (Q.filter fun p : ℕ => ∀ i ∈ R, (p:ℤ) ∣ f i).card := by
  classical
  let A := Q.filter fun p : ℕ => ∀ i ∈ R, (p:ℤ) ∣ f i
  have h (p : ↥A) : ∃ i, ¬ (p.val:ℤ) ∣ f i := leg _ (mem_filter.mp p.property).1
  choose a ha using h
  let T := univ.image a
  let U := univ.filter fun i => f i ≠ 0
  have hs : Safe Q f (U \ (R ∪ T)) := by
    refine ⟨fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2,?_⟩
    intro p hp
    by_cases hv : ∀ i ∈ R, (p:ℤ) ∣ f i
    · let q : ↥A := ⟨p,mem_filter.mpr ⟨hp,hv⟩⟩
      refine ⟨a q,fun hh => (mem_sdiff.mp hh).2 (mem_union_right _ ?_),ha q⟩
      exact mem_image_of_mem _ (mem_univ _)
    push Not at hv
    obtain ⟨i,hi,hp'⟩ := hv
    exact ⟨i,fun hh => (mem_sdiff.mp hh).2 (mem_union_left _ hi),hp'⟩
  have ht : T.card ≤ A.card := card_image_le.trans (by rw [card_univ,Fintype.card_coe])
  have hle := card_le_card (show U ⊆ (U \ (R ∪ T)) ∪ (R ∪ T) by
    intro i hi
    by_cases a : i ∈ R ∪ T
    · exact mem_union_right _ a
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,a⟩))
  have hb := hle.trans (card_union_le _ _)
  have hr := card_union_le R T
  have hw := small _ hs
  change U.card + 1 ≤ k + R.card + A.card
  omega

end Lift

namespace Lift
open Finset

private lemma small_p {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ 13 ≤ p := by
  by_cases h : 13 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have : p ≤ 12 := by omega
  interval_cases p <;> first | omega | (exfalso; revert hp; decide)

private lemma peel_factor (S U : Finset ℕ) (l : ℕ) (hc : U.card < S.card)
    (hl : ∀ p ∈ S, p ∉ U → l ≤ p) :
    ∃ T ⊆ S, T.card + 1 = S.card ∧ l * (∏ p ∈ T, p) ≤ ∏ p ∈ S, p := by
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨S.erase p, erase_subset _ _, card_erase_add_one hp, ?_⟩
  exact (Nat.mul_le_mul_right _ (hl p hp hn)).trans_eq (mul_prod_erase S id hp)

private lemma primes_three (S : Finset ℕ) (hs : 3 ≤ S.card)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 3) : 70 ≤ ∏ p ∈ S, p := by
  obtain ⟨T,ht,ct,pt⟩ := peel_factor S {2,5} 7 (by rw [show ({2,5} : Finset ℕ).card = 2 by decide]; omega) (by
    intro p h hn
    have h' := hp p h
    have := small_p h'.1
    simp only [mem_insert, mem_singleton] at hn
    omega)
  obtain ⟨U,hu,cu,pu⟩ := peel_factor T {2} 5 (by rw [card_singleton]; omega) (by
    intro p h hn
    have h' := hp p (ht h)
    have := small_p h'.1
    rw [mem_singleton] at hn
    omega)
  have h2 : 2 ^ U.card ≤ ∏ p ∈ U, p := by
    calc
      _ = ∏ _p ∈ U, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ U, p := prod_le_prod' fun p h => (hp p (ht (hu h))).1.two_le
  have : U.card < 2 ^ U.card := Nat.lt_two_pow_self
  omega

private lemma primes_five (S : Finset ℕ) (hs : 5 ≤ S.card)
    (hp : ∀ p ∈ S, p.Prime) : 910 + 32*S.card ≤ ∏ p ∈ S, p := by
  obtain ⟨T,ht,ct,pt⟩ := peel_factor S {2,3,5,7} 11
      (by rw [show ({2,3,5,7} : Finset ℕ).card = 4 by decide]; omega) (by
    intro p h hn
    have := small_p (hp p h)
    simp only [mem_insert, mem_singleton] at hn
    omega)
  obtain ⟨U,hu,cu,pu⟩ := peel_factor T {2,3,5} 7
      (by rw [show ({2,3,5} : Finset ℕ).card = 3 by decide]; omega) (by
    intro p h hn
    have := small_p (hp p (ht h))
    simp only [mem_insert, mem_singleton] at hn
    omega)
  obtain ⟨V,hv,cv,pv⟩ := peel_factor U {2,3} 5
      (by rw [show ({2,3} : Finset ℕ).card = 2 by decide]; omega) (by
    intro p h hn
    have := small_p (hp p (ht (hu h)))
    simp only [mem_insert, mem_singleton] at hn
    omega)
  have h2 : 2 ^ V.card ≤ ∏ p ∈ V, p := by
    calc
      _ = ∏ _p ∈ V, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ V, p := prod_le_prod' fun p h => (hp p (ht (hu (hv h)))).two_le
  have : V.card < 2 ^ V.card := Nat.lt_two_pow_self
  omega

theorem bounds {k n : ℕ} (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (hd : n + 1 < 3*k + n.primeFactors.card) :
    23 ≤ k ∧ (4 ≤ n.primeFactors.card → 303 ≤ k) := by
  have hp (p) (h : p ∈ n.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have hl := Nat.le_of_dvd (show 0 < n by omega) (Nat.prod_primeFactors_dvd n)
  by_cases h5 : 5 ≤ n.primeFactors.card
  · have := primes_five _ h5 hp
    omega
  have h3 (p) (h : p ∈ n.primeFactors) : p.Prime ∧ p ≠ 3 := by
    refine ⟨hp p h, ?_⟩
    have := (Nat.mem_primeFactors.mp h).2.1
    rintro rfl
    omega
  by_cases h4 : 4 ≤ n.primeFactors.card
  · let U : Finset ℕ := {2,5,7,11}
    by_cases hs : n.primeFactors ⊆ U
    · have hu : U.card = 4 := by decide
      have he := eq_of_subset_of_card_le hs (by omega)
      have hdv := Nat.prod_primeFactors_dvd n
      rw [he, show (∏ p ∈ U, p) = 770 by decide] at hdv
      by_cases h : n = 770
      · have hk' : k = 256 := by omega
        rw [h,hk'] at hco
        exact False.elim ((by decide : ¬ Nat.Coprime 256 770) hco)
      · omega
    obtain ⟨p,hp',hnp⟩ := not_subset.mp hs
    have he : 13 ≤ p := by
      have := small_p (hp p hp')
      have := (h3 p hp').2
      simp only [U,mem_insert,mem_singleton] at hnp
      omega
    have hT := card_erase_add_one hp'
    have h70 := primes_three (n.primeFactors.erase p) (by omega)
      (fun q h => h3 q (mem_of_mem_erase h))
    have h910 : 910 ≤ ∏ q ∈ n.primeFactors, q :=
      (Nat.mul_le_mul he h70).trans_eq (mul_prod_erase n.primeFactors id hp')
    omega
  have := primes_three _ (by omega : 3 ≤ n.primeFactors.card) h3
  omega

end Lift

namespace Lift
open Finset

private lemma drift_cross {n : ℕ} (A : Finset (Fin n)) (u : Fin n → ℤ)
    (l d : ℤ) (hl : 0 ≤ l) (ha : l < A.card) (hu : ∀ j ∈ A, 1 ≤ u j ∧ u j ≤ d) :
    ∃ T ⊆ A, (T.card : ℤ) ≤ l+1 ∧ l < ∑ j ∈ T, u j ∧ (∑ j ∈ T, u j) ≤ l+d := by
  have bound (T : Finset (Fin n)) (ht : T ⊆ A) : (T.card : ℤ) ≤ ∑ j ∈ T, u j := by
    simpa using sum_le_sum (s := T) (f := fun _ => (1:ℤ)) (g := u)
      (fun j hj => (hu j (ht hj)).1)
  let V := A.powerset.filter fun T => l < ∑ j ∈ T, u j
  have hV : A ∈ V := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ha.trans_le (bound A Subset.rfl)⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image V card ⟨A,hV⟩
  obtain ⟨ht,hlo⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp ht
  have hn : T.Nonempty := nonempty_iff_ne_empty.mpr (by
    intro he
    rw [he,sum_empty] at hlo
    omega)
  obtain ⟨i,hi⟩ := hn
  have sub' : T.erase i ⊆ A := (erase_subset _ _).trans sub
  have hh : ∑ j ∈ T.erase i, u j ≤ l := by
    by_contra! he
    have ht' : T.erase i ∈ V := mem_filter.mpr ⟨mem_powerset.mpr sub',he⟩
    exact (card_erase_lt_of_mem hi).not_ge (hmin _ ht')
  have hi' := (hu i (sub hi)).2
  have := add_sum_erase T u hi
  have := card_erase_add_one hi
  have := bound _ sub'
  exact ⟨T,sub,by omega,hlo,by omega⟩

set_option maxHeartbeats 800000 in
theorem drift {n k d p : ℕ} (hd : 3 ≤ d) (hk : 6*d ≤ k) (f r : Fin n → ℤ)
    (W : Finset (Fin n)) (hw : 5*d ≤ W.card) (hi : ∃ i ∈ W, ¬ (p:ℤ) ∣ f i)
    (hr : ∀ i ∈ W, 0 ≤ r i ∧ r i < k)
    (ban : ∀ T ⊆ W, ¬ (p:ℤ) ∣ ∑ i ∈ T, f i → ∀ s : ℤ,
      (k:ℤ) ∣ (∑ i ∈ T, r i) - s →
      (s = T.card ∨ (T.card ≤ s ∧ (d:ℤ) < s ∧ s ≤ k)) → False) : False := by
  obtain ⟨i,hiw,hif⟩ := hi
  let B := W.filter fun j => (p:ℤ) ∣ f j
  let A := W.filter fun j => ¬ (p:ℤ) ∣ f j
  have cBA : B.card + A.card = W.card :=
    card_filter_add_card_filter_not (s := W) (fun j => (p:ℤ) ∣ f j)
  have hiA : i ∈ A := mem_filter.mpr ⟨hiw,hif⟩
  have act (j) (hj : j ∈ A) : 2 ≤ r j ∧ r j ≤ d := by
    obtain ⟨hjw,hjf⟩ := mem_filter.mp hj
    have hjr := hr j hjw
    have no := ban {j} (singleton_subset_iff.mpr hjw) (by rwa [sum_singleton])
    simp only [sum_singleton,card_singleton,Nat.cast_one] at no
    by_cases hz : r j = 0
    · exact (no k (by rw [hz,zero_sub]; exact dvd_neg.mpr (dvd_refl _)) (Or.inr (by omega))).elim
    by_contra h
    exact no (r j) (by rw [sub_self]; exact dvd_zero _) (by omega)
  have hir := act _ hiA
  have cA : A.card ≤ d+1 := by
    by_contra! he
    have hc := card_erase_add_one hiA
    obtain ⟨T,hT,ct,htl,hth⟩ :=
      drift_cross (A.erase i) r d d (by omega) (by omega) (by
        intro j hj
        have := act j (mem_of_mem_erase hj)
        omega)
    have ht : T ⊆ W := hT.trans ((erase_subset _ _).trans (filter_subset _ _))
    by_cases hpf : (p:ℤ) ∣ ∑ j ∈ T, f j
    · have hit : i ∉ T := fun h => notMem_erase i A (hT h)
      have hp : ¬ (p:ℤ) ∣ ∑ j ∈ insert i T, f j := by
        rw [sum_insert hit]
        exact fun h => hif (by simpa using dvd_sub h hpf)
      apply ban (insert i T) (insert_subset hiw ht) hp (∑ j ∈ insert i T, r j)
      · rw [sub_self]
        exact dvd_zero _
      · rw [sum_insert hit,card_insert_of_notMem hit]
        right
        omega
    · exact ban T ht hpf (∑ j ∈ T, r j) (by rw [sub_self]; exact dvd_zero _) (Or.inr (by omega))
  have stop (T) (ht : T ⊆ B) (s : ℤ) (hs : (k:ℤ) ∣ r i + (∑ j ∈ T, r j) - s)
      (he : s = (T.card:ℤ)+1 ∨ ((T.card:ℤ)+1 ≤ s ∧ (d:ℤ) < s ∧ s ≤ k)) : False := by
    have hit : i ∉ T := fun h => hif (mem_filter.mp (ht h)).2
    have hp : ¬ (p:ℤ) ∣ ∑ j ∈ insert i T, f j := by
      rw [sum_insert hit]
      have hf : (p:ℤ) ∣ ∑ j ∈ T, f j := dvd_sum (fun j hj => (mem_filter.mp (ht hj)).2)
      exact fun h => hif (by simpa using dvd_sub h hf)
    apply ban (insert i T) (insert_subset hiw (ht.trans (filter_subset _ _))) hp s
    · rwa [sum_insert hit]
    · rwa [card_insert_of_notMem hit,Nat.cast_add,Nat.cast_one]
  let P := B.filter fun j => 0 < r j
  let Z := B.filter fun j => ¬ 0 < r j
  let L := P.filter fun j => r j ≤ (d:ℤ)
  let H := P.filter fun j => ¬ r j ≤ (d:ℤ)
  have cPZ : P.card + Z.card = B.card := card_filter_add_card_filter_not (s := B) (fun j => 0 < r j)
  have cLH : L.card + H.card = P.card :=
    card_filter_add_card_filter_not (s := P) (fun j => r j ≤ (d:ℤ))
  have subL : L ⊆ B := (filter_subset _ _).trans (filter_subset _ _)
  have subH : H ⊆ B := (filter_subset _ _).trans (filter_subset _ _)
  have cL : L.card ≤ d := by
    by_contra! h
    obtain ⟨T,hT,ct,htl,hth⟩ :=
      drift_cross L r d d (by omega) (by omega) (by
        intro j hj
        obtain ⟨hp,hrj⟩ := mem_filter.mp hj
        have := (mem_filter.mp hp).2
        omega)
    exact stop T (hT.trans subL) (r i + ∑ j ∈ T, r j)
      (by rw [sub_self]; exact dvd_zero _) (Or.inr (by omega))
  have cH : H.card ≤ d := by
    by_contra! h
    have step (j) (hj : j ∈ H) : 1 ≤ (k:ℤ) - r j ∧ (k:ℤ) - r j ≤ d := by
      have hlarge := (mem_filter.mp hj).2
      have hjb := subH hj
      have hjr := hr _ (mem_filter.mp hjb).1
      by_contra he
      apply stop {j} (singleton_subset_iff.mpr hjb) (r i + r j)
      · rw [sum_singleton,sub_self]
        exact dvd_zero _
      · rw [card_singleton]
        right
        omega
    obtain ⟨T,hT,ct,htl,hth⟩ :=
      drift_cross H (fun j => k - r j) (r i - 1) d (by omega) (by omega) step
    apply stop T (hT.trans subH) (r i - (∑ j ∈ T, ((k:ℤ) - r j)) + k)
    · rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      exact ⟨(T.card:ℤ)-1,by ring⟩
    · right
      omega
  have cZ : (r i).toNat - 1 ≤ Z.card := by omega
  obtain ⟨T,hT,ct⟩ := exists_subset_card_eq cZ
  have h0 : ∑ j ∈ T, r j = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨hb,hz⟩ := mem_filter.mp (hT hj)
    have := hr j (mem_filter.mp hb).1
    omega
  exact stop T (hT.trans (filter_subset _ _)) (r i)
    (by rw [h0,add_zero,sub_self]; exact dvd_zero _) (Or.inl (by omega))

end Lift

namespace Lift
open Finset

/-- Apart from the two distinguished values, there is room for at most
one more frequent value. If no common divisor covers this third value,
all its copies were overwritten, leaving many copies of the first value. -/
theorem focus {n k d : ℕ} (hk : 6*d ≤ k) (hd : 3 ≤ d) (hn : n < 3*k+d)
    (E F : Fin n → ℤ) (S : Finset (Fin n)) (b c : ℤ) (hbc : b ≠ c)
    (hb : k ≤ (univ.filter fun i => E i = b).card)
    (hc : k-d ≤ (univ.filter fun i => E i = c).card)
    (hf : ∀ i ∈ S, F i = c) (ho : ∀ i ∉ S, F i = E i)
    (hB : ∃ i, F i = b) (hs : S.card = k) (Q : Finset ℕ)
    (hco : ∀ p ∈ Q, IsCoprime (p:ℤ) k)
    (miss : ∀ i j, ∃ p ∈ Q, (p:ℤ) ∣ F i - c ∧ (p:ℤ) ∣ F j - c) :
    ∃ p ∈ Q, (p:ℤ) ∣ b-c ∧
      ((∀ m : ℤ, k-d ≤ (univ.filter fun i => E i = m).card → (p:ℤ) ∣ m-c) ∨
       ((k-d ≤ (univ.filter fun i => F i = b).card) ∧
        ∀ i, ∀ m : ℤ, k-d ≤ (univ.filter fun j => E j = m).card →
          ∀ a : ℤ, (k:ℤ)*(m-c) = F i - c + a*(b-c) → (p:ℤ) ∣ m-c)) := by
  let V (x : ℤ) := univ.filter fun i => E i = x
  change k ≤ (V b).card at hb
  change k-d ≤ (V c).card at hc
  have dis {x y : ℤ} (h : x ≠ y) : Disjoint (V x) (V y) :=
    disjoint_left.mpr fun _ hx hy => h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  obtain ⟨u,hu⟩ := hB
  obtain ⟨p,hp,hpb,_⟩ := miss u u
  rw [hu] at hpb
  by_cases he : ∃ t : ℤ, k-d ≤ (V t).card ∧ t ≠ b ∧ t ≠ c
  case neg =>
    refine ⟨p,hp,hpb,Or.inl ?_⟩
    intro m hm
    by_cases hmb : m = b
    · rwa [hmb]
    have hmc : m = c := Classical.byContradiction fun h => he ⟨m,hm,hmb,h⟩
    rw [hmc,sub_self]
    exact dvd_zero _
  obtain ⟨t,ht,htb,htc⟩ := he
  have only (m : ℤ) (hm : k-d ≤ (V m).card) : m = b ∨ m = c ∨ m = t := by
    by_contra! h
    have h₁ : Disjoint (V b ∪ V c) (V t) :=
      disjoint_union_left.mpr ⟨dis htb.symm,dis htc.symm⟩
    have h₂ : Disjoint (V b ∪ V c ∪ V t) (V m) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨dis h.1.symm,dis h.2.1.symm⟩,
        dis h.2.2.symm⟩
    have hle := card_le_univ (V b ∪ V c ∪ V t ∪ V m)
    rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁, card_union_of_disjoint (dis hbc),
      Fintype.card_fin] at hle
    omega
  by_cases hq : ∃ q ∈ Q, (q:ℤ) ∣ b-c ∧ (q:ℤ) ∣ t-c
  · obtain ⟨q,hq,hqb,hqt⟩ := hq
    refine ⟨q,hq,hqb,Or.inl ?_⟩
    intro m hm
    rcases only m hm with rfl | rfl | rfl
    · exact hqb
    · rw [sub_self]
      exact dvd_zero _
    · exact hqt
  have hts : V t ⊆ S := by
    intro i hi
    by_contra h
    obtain ⟨q,hq',hqb,hqi⟩ := miss u i
    rw [hu] at hqb
    rw [ho i h,(mem_filter.mp hi).2] at hqi
    exact hq ⟨q,hq',hqb,hqi⟩
  refine ⟨p,hp,hpb,Or.inr ⟨?_,?_⟩⟩
  · let W := univ.filter fun i => F i = b
    have hsub : V b ⊆ W ∪ (S \ V t) := by
      intro i hi
      by_cases hiS : i ∈ S
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hiS,disjoint_left.mp (dis htb.symm) hi⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (ho i hiS).trans (mem_filter.mp hi).2⟩)
    have hw : Disjoint W (S \ V t) := disjoint_left.mpr fun i hi hj =>
      hbc ((mem_filter.mp hi).2.symm.trans (hf i (mem_sdiff.mp hj).1))
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hw,card_sdiff_of_subset hts,hs] at hle
    change k-d ≤ W.card
    omega
  · intro i m hm a ha
    rcases only m hm with rfl | rfl | rfl
    · exact hpb
    · rw [sub_self]
      exact dvd_zero _
    · obtain ⟨q,hq',hqb,hqi⟩ := miss u i
      rw [hu] at hqb
      exfalso
      apply hq
      refine ⟨q,hq',hqb,(hco q hq').dvd_of_dvd_mul_left ?_⟩
      rw [ha]
      exact dvd_add hqi (dvd_mul_of_dvd_right hqb _)

end Lift

namespace Lift

open Finset

/-- Divisibility of the total rules out a unique exceptional coordinate. -/
theorem other {n : ℕ} (Q : Finset ℕ) (F : Fin n → ℤ) (c : ℤ)
    (ht : ∀ p ∈ Q, (p:ℤ) ∣ ∑ i, (F i - c))
    (hl : ∀ p ∈ Q, ∃ i, ¬ (p:ℤ) ∣ F i - c) (i : Fin n) :
    ∀ p ∈ Q, ∃ j ≠ i, ¬ (p:ℤ) ∣ F j - c := by
  intro p hp
  by_contra! h
  obtain ⟨j,hj⟩ := hl p hp
  by_cases he : j = i
  · subst j
    have hsum := ht p hp
    rw [← add_sum_erase _ _ (mem_univ i)] at hsum
    have hrest : (p:ℤ) ∣ ∑ j ∈ univ.erase i, (F j - c) :=
      dvd_sum fun j hj' => h j (mem_erase.mp hj').1
    exact hj (by simpa using dvd_sub hsum hrest)
  · exact hj (h j he)

private theorem reserve {n : ℕ} (Q : Finset ℕ) (F : Fin n → ℤ) (c : ℤ) (i : Fin n)
    (hw : ∀ q ∈ Q, ∃ j ≠ i, ¬ (q:ℤ) ∣ F j - c) :
    ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ Q.card ∧
      ∀ q ∈ Q, ∃ j ∈ R, ¬ (q:ℤ) ∣ F j - c := by
  have ex (q : ↥Q) : ∃ j ≠ i, ¬ (q.val:ℤ) ∣ F j - c := hw q.val q.property
  choose g hg using ex
  refine ⟨univ.image g,?_,card_image_le.trans (by rw [card_univ,Fintype.card_coe]),?_⟩
  · intro hi
    obtain ⟨q,_,hq⟩ := mem_image.mp hi
    exact (hg q).1 hq
  · intro q hq
    exact ⟨g ⟨q,hq⟩,mem_image_of_mem g (mem_univ _),(hg ⟨q,hq⟩).2⟩

/-- A specified nonbackground position can be included while preserving
a witness for every prime outside the chosen set. -/
theorem pool {n k d : ℕ} (hk : 6*d ≤ k) (Q : Finset ℕ) (hd : Q.card = d)
    (F : Fin n → ℤ) (c : ℤ) (hu : k ≤ (univ.filter fun i => F i ≠ c).card)
    (ht : ∀ p ∈ Q, (p:ℤ) ∣ ∑ i, (F i - c))
    (hl : ∀ p ∈ Q, ∃ i, ¬ (p:ℤ) ∣ F i - c) (i : Fin n) (hi : F i ≠ c) :
    ∃ W : Finset (Fin n), i ∈ W ∧ 5*d ≤ W.card ∧ (∀ j ∈ W, F j ≠ c) ∧
      ∀ p ∈ Q, ∃ j ∉ W, ¬ (p:ℤ) ∣ F j - c := by
  obtain ⟨R,hir,cr,hr⟩ := reserve Q F c i (other Q F c ht hl i)
  let A := univ.filter fun j => F j ≠ c
  refine ⟨A \ R,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,hir⟩,?_,?_,?_⟩
  · change k ≤ A.card at hu
    have h := card_le_card (show A ⊆ (A \ R) ∪ R from fun j hj => by
      by_cases hjr : j ∈ R
      · exact mem_union_right _ hjr
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hjr⟩))
    have := card_union_le (A \ R) R
    omega
  · exact fun j hj => (mem_filter.mp (mem_sdiff.mp hj).1).2
  · intro p hp
    obtain ⟨j,hj,hv⟩ := hr p hp
    exact ⟨j,fun h => (mem_sdiff.mp h).2 hj,hv⟩

/-- Pad a chosen position with exactly r-1 copies of b, avoiding the reserve. -/
theorem refill {n k d : ℕ} (hk : 6*d ≤ k) (Q : Finset ℕ) (hd : Q.card = d)
    (F : Fin n → ℤ) (b c : ℤ) (hb : k-d ≤ (univ.filter fun i => F i = b).card)
    (i : Fin n) (hib : F i ≠ b)
    (hw : ∀ q ∈ Q, ∃ j ≠ i, ¬ (q:ℤ) ∣ F j - c) (r : ℕ) (hr : 0 < r) (hr' : r ≤ d) :
    ∃ T : Finset (Fin n), i ∈ T ∧ (∀ j ∈ T, j ≠ i → F j = b) ∧ T.card ≤ k ∧
      (∀ q ∈ Q, ∃ j ∉ T, ¬ (q:ℤ) ∣ F j - c) ∧ T.card = r := by
  obtain ⟨R,hir,cr,hR⟩ := reserve Q F c i hw
  let B := univ.filter fun j => F j = b
  change k-d ≤ B.card at hb
  have hsize : r-1 ≤ (B \ R).card := by
    have h := card_le_card (show B ⊆ (B \ R) ∪ R from fun j hj => by
      by_cases hjr : j ∈ R
      · exact mem_union_right _ hjr
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,hjr⟩))
    have := card_union_le (B \ R) R
    omega
  obtain ⟨Z,hz,cz⟩ := exists_subset_card_eq hsize
  have hbz (j) (hj : j ∈ Z) : F j = b := (mem_filter.mp (mem_sdiff.mp (hz hj)).1).2
  have hiz : i ∉ Z := fun h => hib (hbz i h)
  have ct : (insert i Z).card = r := by rw [card_insert_of_notMem hiz,cz]; omega
  refine ⟨insert i Z,mem_insert_self _ _,?_,by omega,?_,ct⟩
  · exact fun j hj hji => hbz j ((mem_insert.mp hj).resolve_left hji)
  · intro q hq
    obtain ⟨j,hj,hv⟩ := hR q hq
    refine ⟨j,?_,hv⟩
    intro h
    rcases mem_insert.mp h with he | he
    · exact hir (he ▸ hj)
    · exact (mem_sdiff.mp (hz he)).2 hj

end Lift

namespace Lift

open Finset

/-- Keep one witness for each prime and a full block of the background.
One of two nested sets of remaining deviations has nonzero sum. -/
theorem pick {n k d : ℕ} (hk : 2*d+2 ≤ k) (hn : 3*k < n) (E : Fin n → ℤ) (b : ℤ)
    (hb : 2*k-d ≤ (univ.filter fun i => E i = b).card)
    (hu : (univ.filter fun i => E i = b).card < 2*k)
    (Q : Finset ℕ) (hc : Q.card ≤ d) (hl : ∀ p ∈ Q, ∃ i, ¬ (p:ℤ) ∣ E i - b) :
    ∃ S : Finset (Fin n), S.card = k ∧ (∑ i ∈ S, E i) ≠ (k:ℤ)*b ∧
      k ≤ ((univ.filter fun i => E i = b) \ S).card ∧
      ∀ p ∈ Q, ∃ j ∉ S, ¬ (p:ℤ) ∣ E j - b := by
  have ex (p : ↥Q) : ∃ i, ¬ (p.val:ℤ) ∣ E i - b := hl p.val p.property
  choose f hf using ex
  let B := univ.filter fun i => E i = b
  let R := univ.image f
  let U := (B ∪ R)ᶜ
  change 2*k-d ≤ B.card at hb
  change B.card < 2*k at hu
  have hr : R.card ≤ d := card_image_le.trans (by rw [card_univ,Fintype.card_coe]; exact hc)
  have cu : d < U.card := by
    have := card_union_le B R
    rw [show U = (B ∪ R)ᶜ from rfl, card_compl, Fintype.card_fin]
    omega
  have hnz (i : Fin n) (hi : i ∈ U) : E i - b ≠ 0 := by
    intro he
    exact mem_compl.mp hi (mem_union_left R (mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mp he⟩))
  obtain ⟨Z,hz,cz⟩ := exists_subset_card_eq cu.le
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < U.card by omega)
  obtain ⟨P,hp,cl,cr,hs⟩ : ∃ P ⊆ U, d ≤ P.card ∧ P.card ≤ k ∧
      (∑ i ∈ P, (E i - b)) ≠ 0 := by
    by_cases h : (∑ i ∈ Z, (E i - b)) = 0
    · refine ⟨insert a Z,insert_subset ha hz,?_,?_,?_⟩
      · rw [card_insert_of_notMem ha']; omega
      · rw [card_insert_of_notMem ha']; omega
      · rw [sum_insert ha',h,add_zero]
        exact hnz a ha
    · exact ⟨Z,hz,cz.ge,by omega,h⟩
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (show k-P.card ≤ B.card by omega)
  have hbt (i) (hi : i ∈ T) : E i = b := (mem_filter.mp (ht hi)).2
  have hpb (i) (hi : i ∈ P) : i ∉ B :=
    fun h => mem_compl.mp (hp hi) (mem_union_left R h)
  have dis : Disjoint P T := disjoint_left.mpr fun i hi hj => hpb i hi (ht hj)
  have cs : (P ∪ T).card = k := by rw [card_union_of_disjoint dis,ct]; omega
  refine ⟨P ∪ T,cs,?_,?_,?_⟩
  · intro he
    have he' : (∑ i ∈ P ∪ T, (E i - b)) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,cs,he,sub_self]
    rw [sum_union dis,sum_eq_zero (s := T) (fun i hi => sub_eq_zero.mpr (hbt i hi)),add_zero] at he'
    exact hs he'
  · have hsub : B \ T ⊆ B \ (P ∪ T) := by
      intro i hi
      obtain ⟨hiB,hiT⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hiB,fun h => hpb i ((mem_union.mp h).resolve_right hiT) hiB⟩
    apply le_trans _ (card_le_card hsub)
    rw [card_sdiff_of_subset ht]
    omega
  · intro p hq
    let j := f ⟨p,hq⟩
    have hj : ¬ (p:ℤ) ∣ E j - b := hf ⟨p,hq⟩
    refine ⟨j,?_,hj⟩
    intro h
    rcases mem_union.mp h with hi | hi
    · exact mem_compl.mp (hp hi) (mem_union_right B (mem_image_of_mem f (mem_univ _)))
    · exact hj (by rw [hbt j hi,sub_self]; exact dvd_zero _)

end Lift

namespace Descent
open BigOperators
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

/- The following energy machinery, up to and including descent_step,
is taken from the merged parent (its private lemmas are not exported).
The parent's affine and heavy-value arguments credit @bigdegenenergy. -/
private lemma move_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Move k x y) :
    Move k (fun i => a * x i + b) (fun i => a * y i + b) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨S, hS, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    field_simp
  · simp only [hi, ↓reduceIte]

private lemma reach_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) :
    Relation.ReflTransGen (Move k) (fun i => a * x i + b) (fun i => a * y i + b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (move_affine hk a b hm)

private lemma mixable_of_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) (x : Fin n → ℚ)
    (h : Mixable k (fun i => a * x i + b)) (ha : a ≠ 0) : Mixable k x := by
  obtain ⟨y, hxy, hy⟩ := h
  have hback := reach_affine hk a⁻¹ (-(a⁻¹ * b)) hxy
  have hx : (fun i => a⁻¹ * (a * x i + b) + -(a⁻¹ * b)) = x := by
    funext i; field_simp; ring
  rw [hx] at hback
  exact ⟨fun i => a⁻¹ * y i + -(a⁻¹ * b), hback, fun i j => by dsimp only; rw [hy i j]⟩

private def intAvg {n : ℕ} (k : ℕ) (E : Fin n → ℤ) (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i => if i ∈ S then (∑ j ∈ S, E j) / k else E i

private def energy {n : ℕ} (E : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (E i).natAbs ^ 2

private def mult {n : ℕ} (E : Fin n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun i => E i = v).card

private def heavy {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Finset ℤ :=
  (Finset.univ.image E).filter fun v => k ≤ mult E v

private lemma mem_heavy {n k : ℕ} {E : Fin n → ℤ} (hk : 0 < k) {v : ℤ} :
    v ∈ heavy k E ↔ k ≤ mult E v := by
  simp only [heavy, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (Finset.univ.filter fun i => E i = v).card := by unfold mult at h; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma intAvg_move {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j) :
    Move k (fun i => (E i : ℚ)) (fun i => (intAvg k E S i : ℚ)) := by
  refine ⟨S, hS, ?_⟩
  funext i
  simp only [intAvg]
  split_ifs
  · obtain ⟨m, hm⟩ := hdvd
    have hq : (∑ j ∈ S, E j) / (k : ℤ) = m := by
      rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
    rw [hq]
    have hsum : ∑ j ∈ S, (E j : ℚ) = (k : ℚ) * (m : ℚ) := by
      have : ((∑ j ∈ S, E j : ℤ) : ℚ) = ((k : ℤ) * m : ℤ) := by exact_mod_cast hm
      push_cast at this
      exact this
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [hsum]
    field_simp
  · rfl

private lemma intAvg_sum {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j) :
    ∑ i, intAvg k E S i = ∑ i, E i := by
  obtain ⟨m, hm⟩ := hdvd
  have hq : (∑ j ∈ S, E j) / (k : ℤ) = m := by
    rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := E)]
  have h1 : ∑ i ∈ S, intAvg k E S i = ∑ j ∈ S, E j := by
    rw [Finset.sum_congr rfl (g := fun _ => m) (fun i hi => by simp only [intAvg, hi, ↓reduceIte, hq]),
      Finset.sum_const, hS, nsmul_eq_mul, hm]
  have h2 : ∑ i ∈ Sᶜ, intAvg k E S i = ∑ i ∈ Sᶜ, E i :=
    Finset.sum_congr rfl (fun i hi => by simp only [intAvg, Finset.mem_compl.mp hi, ↓reduceIte])
  rw [h1, h2]

private lemma intAvg_energy_lt {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j)
    (hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k) :
    energy (intAvg k E S) < energy E := by
  set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
  have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  suffices hlt : ((energy (intAvg k E S) : ℕ) : ℤ) < ((energy E : ℕ) : ℤ) by exact_mod_cast hlt
  have hcast : ∀ f : Fin n → ℤ, ((energy f : ℕ) : ℤ) = ∑ i : Fin n, (f i) ^ 2 := by
    intro f
    unfold energy
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq (f i) with h | h
    · exact congrArg (· ^ 2) h.symm
    · have h' : (f i) ^ 2 = (-((f i).natAbs : ℤ)) ^ 2 := congrArg (· ^ 2) h
      rw [h']; ring
  rw [hcast, hcast, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := fun i => (E i) ^ 2)]
  have hcompl : ∑ i ∈ Sᶜ, (intAvg k E S i) ^ 2 = ∑ i ∈ Sᶜ, (E i) ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by simp only [intAvg, Finset.mem_compl.mp hi, ↓reduceIte])
  rw [hcompl]
  have hS_new : ∑ i ∈ S, (intAvg k E S i) ^ 2 = (k : ℤ) * m ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => m ^ 2)
      (fun i hi => by simp only [intAvg, hi, ↓reduceIte, hm_def]),
      Finset.sum_const, hS, nsmul_eq_mul]
  rw [hS_new]
  have hdiff : ∑ i ∈ S, (E i) ^ 2 - (k : ℤ) * m ^ 2 = ∑ i ∈ S, (E i - m) ^ 2 := by
    have h1 : ∑ i ∈ S, (E i - m) ^ 2 =
        ∑ i ∈ S, (E i) ^ 2 - 2 * m * (∑ i ∈ S, E i) + (k : ℤ) * m ^ 2 := by
      have : ∀ i ∈ S, (E i - m) ^ 2 = (E i) ^ 2 - 2 * m * E i + m ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    rw [h1, ← hkm]
    ring
  obtain ⟨i₀, hi₀, hne⟩ := hnc
  have hpos : (0 : ℤ) < ∑ i ∈ S, (E i - m) ^ 2 := by
    have hterm : (0 : ℤ) < (E i₀ - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hge := Finset.single_le_sum (f := fun i => (E i - m) ^ 2) (fun i _ => sq_nonneg _) hi₀
    linarith
  linarith

private lemma intAvg_mult_eq {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ)
    (hv : v = (∑ j ∈ S, E j) / k) :
    k ≤ S.card → k ≤ mult (intAvg k E S) v := by
  intro hS
  unfold mult
  have hsub : S ⊆ Finset.univ.filter fun i => intAvg k E S i = v := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, intAvg, hi, ↓reduceIte, hv]
  exact hS.trans (Finset.card_le_card hsub)

private lemma intAvg_mult_ge_sdiff {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ) :
    ((Finset.univ.filter fun i => E i = v) \ S).card ≤ mult (intAvg k E S) v := by
  unfold mult
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_filter] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [intAvg, hi.2, hi.1.2]⟩

private lemma intAvg_mult_ge_sub {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ) :
    mult E v - (S.filter fun i => E i = v).card ≤ mult (intAvg k E S) v := by
  have h1 := intAvg_mult_ge_sdiff (k := k) E S v
  have h2 : ((Finset.univ.filter fun i => E i = v) \ S).card =
      mult E v - (S.filter fun i => E i = v).card := by
    have heq : (Finset.univ.filter fun i => E i = v) ∩ S = S.filter fun i => E i = v := by
      ext i; simp [and_comm]
    have hcard := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun i => E i = v) S
    rw [heq] at hcard
    unfold mult
    omega
  omega

private lemma intAvg_mult_ge_of_disjoint {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ)
    (hdis : ∀ i ∈ S, E i ≠ v) :
    mult E v ≤ mult (intAvg k E S) v := by
  have h := intAvg_mult_ge_sub (k := k) E S v
  have h0 : (S.filter fun i => E i = v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hdis
  omega

/-! Part 2: Dangerous primes, legality, and safety lemmas -/

private def dangerPrimes (k n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => ¬ p ∣ k)

private def Legal (k n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ p ∈ dangerPrimes k n, ∃ i j : Fin n, ¬ (p : ℤ) ∣ E i - E j

/-- Rule S1: If two untouched entries are incongruent mod every dangerous prime, the move is safe. -/
private lemma legal_of_two_untouched {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n))
    (h : ∀ p ∈ dangerPrimes k n, ∃ i ∉ S, ∃ j ∉ S, ¬ (p : ℤ) ∣ E i - E j) :
    Legal k n (intAvg k E S) := by
  intro p hp
  obtain ⟨i, hi, j, hj, hndvd⟩ := h p hp
  exact ⟨i, j, by simpa [intAvg, hi, hj] using hndvd⟩

/-- Rule S2: If at most one entry of `S` lacks an equal untouched copy outside `S`, the move is safe. -/
private lemma legal_of_at_most_one_unique {k n : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ)
    (S : Finset (Fin n)) (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j)
    (hleg : Legal k n E)
    (huniq : ∃ i₀ : Fin n, ∀ i ∈ S, i ≠ i₀ → ∃ j ∉ S, E j = E i) :
    Legal k n (intAvg k E S) := by
  obtain ⟨i₀, hi₀⟩ := huniq
  set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
  have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  intro p hp
  by_contra hall
  push Not at hall
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hSne
  have hEa₀ : intAvg k E S a₀ = m := by simp only [intAvg, ha₀, ↓reduceIte, hm_def]
  have hall_m : ∀ a : Fin n, (p : ℤ) ∣ intAvg k E S a - m := fun a => hEa₀ ▸ hall a a₀
  have hout : ∀ j ∉ S, (p : ℤ) ∣ E j - m := fun j hj => by
    have := hall_m j
    simpa [intAvg, hj] using this
  have hin_ne : ∀ i ∈ S, i ≠ i₀ → (p : ℤ) ∣ E i - m := by
    intro i hi hne
    obtain ⟨j, hj, hji⟩ := hi₀ i hi hne
    rw [← hji]
    exact hout j hj
  have hallE : ∀ a : Fin n, (p : ℤ) ∣ E a - m := by
    intro a
    by_cases ha : a ∈ S
    · by_cases ha0 : a = i₀
      · subst ha0
        have hsum_zero : ∑ i ∈ S, (E i - m) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul, hkm, sub_self]
        have hsplit : (E a - m) + ∑ i ∈ S.erase a, (E i - m) = 0 := by
          rw [Finset.add_sum_erase S (fun i => E i - m) ha, hsum_zero]
        have hrest : (p : ℤ) ∣ ∑ i ∈ S.erase a, (E i - m) :=
          Finset.dvd_sum fun i hi => hin_ne i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
        have hneg : E a - m = -(∑ i ∈ S.erase a, (E i - m)) := by linarith
        rw [hneg]
        exact dvd_neg.mpr hrest
      · exact hin_ne a ha ha0
    · exact hout a ha
  obtain ⟨i, j, hij⟩ := hleg p hp
  apply hij
  have : E i - E j = (E i - m) - (E j - m) := by ring
  rw [this]
  exact dvd_sub (hallE i) (hallE j)

private def Ready {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Prop :=
  2 ≤ (heavy k E).card ∨ ∃ b, k ≤ mult E b ∧ mult E b < 2*k

private def Progress {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Prop :=
  Mixable k (fun i => (E i : ℚ)) ∨
    ∃ F : Fin n → ℤ, Move k (fun i => (E i : ℚ)) (fun i => (F i : ℚ)) ∧
      ∑ i, F i = 0 ∧ Legal k n F ∧ energy F < energy E ∧ Ready k F

private lemma mult_upper {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (m : ℤ)
    (hS : S.card = k) : mult (intAvg k E S) m ≤ mult E m + k := by
  have h : (Finset.univ.filter fun i => intAvg k E S i = m) ⊆
      (Finset.univ.filter fun i => E i = m) ∪ S := by
    intro i hi
    by_cases hiS : i ∈ S
    · exact Finset.mem_union_right _ hiS
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [intAvg,hiS] using (Finset.mem_filter.mp hi).2⟩)
  have := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rwa [hS] at this

private lemma fresh_ready {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) {m : ℤ}
    (hS : S.card = k) (hm : (∑ j ∈ S, E j) / (k : ℤ) = m) (hl : mult E m < k) :
    Ready k (intAvg k E S) := by
  have := mult_upper E S m hS
  exact Or.inr ⟨m, intAvg_mult_eq E S m hm.symm hS.ge, by omega⟩
/-- Helper A: Mix two heavy values whose difference shares a factor `g > 1` with `k`. -/
private lemma step_nonunit {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (hg : 1 < Int.gcd (a - b) k) :
    let g : ℕ := Int.gcd (a - b) k
    let c : ℤ := b + (a - b) / (g : ℤ)
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧
      c ≠ a ∧ c ≠ b ∧ k ≤ mult E' c ∧
      mult E b - (k - k / g) ≤ mult E' b ∧
      (∀ w : ℤ, w ≠ a → w ≠ b → mult E w ≤ mult E' w) ∧ mult E' c ≤ mult E c + k := by
  intro g c
  have hk0 : k ≠ 0 := by omega
  have hgk : g ∣ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a - b) k)
  have hgab : (g : ℤ) ∣ a - b := Int.gcd_dvd_left (a - b) k
  have hgpos : 0 < g := by omega
  have hgle : g ≤ k := Nat.le_of_dvd (by omega) hgk
  set t : ℕ := k / g with ht_def
  have htg : t * g = k := Nat.div_mul_cancel hgk
  have ht1 : 1 ≤ t := Nat.div_pos hgle hgpos
  have htk : t < k := by nlinarith
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = b) (n := k - t) (by unfold mult at hb; omega)
  have hdis : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro i hia hib
    exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
  let S : Finset (Fin n) := Sa ∪ Sb
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdis, hSa_card, hSb_card]; omega
  obtain ⟨q, hq⟩ := hgab
  have hq_div : (a - b) / (g : ℤ) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')]
  have hc_eq : c = b + q := by dsimp only [c]; rw [hq_div]
  have hsumS : ∑ i ∈ S, E i = (k : ℤ) * c := by
    rw [Finset.sum_union hdis]
    have h1 : ∑ i ∈ Sa, E i = (t : ℤ) * a := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSa_sub hi)).2),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sb, E i = ((k - t : ℕ) : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), hc_eq]
    have htg' : (t : ℤ) * (g : ℤ) = (k : ℤ) := by exact_mod_cast htg
    calc (t : ℤ) * a + ((k : ℤ) - t) * b = (k : ℤ) * b + (t : ℤ) * (a - b) := by ring
      _ = (k : ℤ) * b + (t : ℤ) * ((g : ℤ) * q) := by rw [hq]
      _ = (k : ℤ) * b + ((t : ℤ) * (g : ℤ)) * q := by ring
      _ = (k : ℤ) * (b + q) := by rw [htg']; ring
  have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨c, hsumS⟩
  have havg : (∑ i ∈ S, E i) / (k : ℤ) = c := by
    rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hqne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hab (sub_eq_zero.mp hq)
  have hcb : c ≠ b := by rw [hc_eq]; intro h; exact hqne (by linarith)
  have hca : c ≠ a := by
    rw [hc_eq]
    intro h
    have : a - b = q := by linarith
    rw [this] at hq
    have : ((g : ℤ) - 1) * q = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · omega
    · exact hqne h2
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hSa_card]; omega : 0 < Sa.card)
    refine ⟨i, Finset.mem_union_left _ hi, ?_⟩
    rw [havg, (Finset.mem_filter.mp (hSa_sub hi)).2]
    exact hca.symm
  have hleg' : Legal k n (intAvg k E S) := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, _⟩ := hSne
    refine legal_of_at_most_one_unique hk0 E S hS_card hdvd hleg ⟨i₀, fun i hi _ => ?_⟩
    rcases Finset.mem_union.mp hi with hia | hib
    · have hlt : Sa.card < (Finset.univ.filter fun j => E j = a).card := by
        unfold mult at ha; omega
      obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjS : j ∉ S := by
        intro hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact hj2 h1
        · exact hab ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2)).2)
      exact ⟨j, hjS, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hSa_sub hia)).2.symm⟩
    · have hlt : Sb.card < (Finset.univ.filter fun j => E j = b).card := by
        unfold mult at hb; omega
      obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjS : j ∉ S := by
        intro hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact hab ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans (Finset.mem_filter.mp hj1).2)
        · exact hj2 h2
      exact ⟨j, hjS, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hSb_sub hib)).2.symm⟩
  refine ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, hca, hcb,
    intAvg_mult_eq E S c havg.symm (by omega), ?_, ?_, ?_⟩
  · have hle := intAvg_mult_ge_sub (k := k) E S b
    have hfilt : (S.filter fun i => E i = b).card ≤ k - t := by
      have hsub : (S.filter fun i => E i = b) ⊆ Sb := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases Finset.mem_union.mp hi.1 with h1 | h2
        · exact absurd ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans hi.2) hab
        · exact h2
      exact (Finset.card_le_card hsub).trans hSb_card.le
    omega
  · intro w hwa hwb
    exact intAvg_mult_ge_of_disjoint E S w (fun i hi => by
      rcases Finset.mem_union.mp hi with h1 | h2
      · rw [(Finset.mem_filter.mp (hSa_sub h1)).2]; exact hwa.symm
      · rw [(Finset.mem_filter.mp (hSb_sub h2)).2]; exact hwb.symm)

  · exact mult_upper E S c hS_card

/-- Helper B: Given heavy `a ≠ b` with `gcd(a - b, k) = 1` and an entry `i₀` with `E i₀ ∉ {a, b}`,
form a safe integer move `(a^i, b^(k-1-i), E i₀)`. -/
private lemma step_unit_adj {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (hcop : Int.gcd (a - b) k = 1)
    (i₀ : Fin n) (hxa : E i₀ ≠ a) (hxb : E i₀ ≠ b) :
    ∃ (S : Finset (Fin n)) (i : ℕ) (m : ℤ),
      i < k ∧ S.card = k ∧
      Move k (fun j => (E j : ℚ)) (fun j => (intAvg k E S j : ℚ)) ∧
      ∑ j, intAvg k E S j = 0 ∧ Legal k n (intAvg k E S) ∧
      energy (intAvg k E S) < energy E ∧
      (∑ j ∈ S, E j) / (k : ℤ) = m ∧
      (k : ℤ) * m = ∑ j ∈ S, E j ∧
      (k : ℤ) * m = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) ∧
      k ≤ mult (intAvg k E S) m ∧
      mult E a - (k - 1) ≤ mult (intAvg k E S) a ∧
      mult E b - (k - 1) ≤ mult (intAvg k E S) b ∧
      (∀ w : ℤ, w ≠ a → w ≠ b → w ≠ E i₀ → mult E w ≤ mult (intAvg k E S) w) ∧
      (∀ j ∈ S, E j = a ∨ E j = b ∨ j = i₀) ∧
      i₀ ∈ S := by
  have hk0 : k ≠ 0 := by omega
  have hkz : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  let inv : ℤ := Int.gcdA (a - b) (k : ℤ)
  have hbez : (1 : ℤ) = (a - b) * inv + (k : ℤ) * Int.gcdB (a - b) (k : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (a - b) (k : ℤ)
    have hgcd : Int.gcd (a - b) (k : ℤ) = 1 := hcop
    rw [hgcd] at h
    exact_mod_cast h
  let i_int : ℤ := (-(E i₀ - b) * inv) % (k : ℤ)
  have hi_nn : 0 ≤ i_int := Int.emod_nonneg _ (ne_of_gt hkz)
  have hi_lt : i_int < k := Int.emod_lt_of_pos _ hkz
  let i : ℕ := i_int.toNat
  have hi_cast : (i : ℤ) = i_int := Int.toNat_of_nonneg hi_nn
  have hi_nat_lt : i < k := by omega
  have hdvd_num : (k : ℤ) ∣ (i : ℤ) * (a - b) + (E i₀ - b) := by
    have hmod : (k : ℤ) ∣ i_int - (-(E i₀ - b) * inv) := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      dsimp only [i_int]
      rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    obtain ⟨q1, hq1⟩ := hmod
    refine ⟨q1 * (a - b) + (E i₀ - b) * Int.gcdB (a - b) (k : ℤ), ?_⟩
    rw [hi_cast]
    have hi_eq : i_int = -(E i₀ - b) * inv + (k : ℤ) * q1 := by linarith
    rw [hi_eq]
    calc (-(E i₀ - b) * inv + (k : ℤ) * q1) * (a - b) + (E i₀ - b)
        = (E i₀ - b) * (1 - (a - b) * inv) + (k : ℤ) * (q1 * (a - b)) := by ring
      _ = (E i₀ - b) * ((k : ℤ) * Int.gcdB (a - b) (k : ℤ)) + (k : ℤ) * (q1 * (a - b)) := by
          rw [show 1 - (a - b) * inv = (k : ℤ) * Int.gcdB (a - b) (k : ℤ) by linarith]
      _ = (k : ℤ) * (q1 * (a - b) + (E i₀ - b) * Int.gcdB (a - b) (k : ℤ)) := by ring
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun j => E j = a) (n := i) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun j => E j = b) (n := k - 1 - i) (by unfold mult at hb; omega)
  have hdis_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact hab ((Finset.mem_filter.mp (hSa_sub hja)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hjb)).2)
  have hi₀Sa : i₀ ∉ Sa := fun h => hxa (Finset.mem_filter.mp (hSa_sub h)).2
  have hi₀Sb : i₀ ∉ Sb := fun h => hxb (Finset.mem_filter.mp (hSb_sub h)).2
  let S : Finset (Fin n) := insert i₀ (Sa ∪ Sb)
  have hi₀U : i₀ ∉ Sa ∪ Sb := fun h => (Finset.mem_union.mp h).elim hi₀Sa hi₀Sb
  have hS_card : S.card = k := by
    rw [Finset.card_insert_of_notMem hi₀U, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
    omega
  have hsumS : ∑ j ∈ S, E j = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) := by
    rw [Finset.sum_insert hi₀U, Finset.sum_union hdis_ab]
    have h1 : ∑ j ∈ Sa, E j = (i : ℤ) * a := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hSa_sub hj)).2),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h2 : ∑ j ∈ Sb, E j = ((k - 1 - i : ℕ) : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hSb_sub hj)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j := by
    rw [hsumS, add_assoc]
    exact dvd_add (dvd_mul_right _ _) hdvd_num
  set m : ℤ := (∑ j ∈ S, E j) / (k : ℤ) with hm_def
  have hkm_sum : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hkm : (k : ℤ) * m = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) := by
    rw [hkm_sum, hsumS]
  have hnc : ∃ j ∈ S, E j ≠ (∑ l ∈ S, E l) / k := by
    by_contra hall
    push Not at hall
    have hm_eq : m = E i₀ := (hall i₀ (Finset.mem_insert_self _ _)).symm
    by_cases hi0 : 0 < i
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hSa_card]; omega : 0 < Sa.card)
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)
      have := hall j hjS
      rw [(Finset.mem_filter.mp (hSa_sub hj)).2, ← hm_def, hm_eq] at this
      exact hxa this.symm
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hSb_card]; omega : 0 < Sb.card)
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
      have := hall j hjS
      rw [(Finset.mem_filter.mp (hSb_sub hj)).2, ← hm_def, hm_eq] at this
      exact hxb this.symm
  have hleg' : Legal k n (intAvg k E S) := by
    refine legal_of_at_most_one_unique hk0 E S hS_card hdvd hleg ⟨i₀, fun j hj hjne => ?_⟩
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hj).resolve_left hjne) with hja | hjb
    · have hlt : Sa.card < (Finset.univ.filter fun l => E l = a).card := by
        unfold mult at ha; omega
      obtain ⟨l, hl1, hl2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlS : l ∉ S := by
        intro hl
        rcases Finset.mem_insert.mp hl with rfl | hlU
        · exact hxa (Finset.mem_filter.mp hl1).2
        · rcases Finset.mem_union.mp hlU with h1 | h2
          · exact hl2 h1
          · exact hab ((Finset.mem_filter.mp hl1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2)).2)
      exact ⟨l, hlS, (Finset.mem_filter.mp hl1).2.trans (Finset.mem_filter.mp (hSa_sub hja)).2.symm⟩
    · have hlt : Sb.card < (Finset.univ.filter fun l => E l = b).card := by
        unfold mult at hb; omega
      obtain ⟨l, hl1, hl2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlS : l ∉ S := by
        intro hl
        rcases Finset.mem_insert.mp hl with rfl | hlU
        · exact hxb (Finset.mem_filter.mp hl1).2
        · rcases Finset.mem_union.mp hlU with h1 | h2
          · exact hab ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans (Finset.mem_filter.mp hl1).2)
          · exact hl2 h2
      exact ⟨l, hlS, (Finset.mem_filter.mp hl1).2.trans (Finset.mem_filter.mp (hSb_sub hjb)).2.symm⟩
  refine ⟨S, i, m, hi_nat_lt, hS_card, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, rfl, hkm_sum, hkm,
    intAvg_mult_eq E S m rfl (by omega), ?_, ?_, ?_, ?_, Finset.mem_insert_self _ _⟩
  · have hle := intAvg_mult_ge_sub (k := k) E S a
    have hfilt : (S.filter fun j => E j = a).card ≤ k - 1 := by
      have hsub : (S.filter fun j => E j = a) ⊆ Sa := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjU
        · exact absurd hj.2 hxa
        · rcases Finset.mem_union.mp hjU with h1 | h2
          · exact h1
          · exact absurd ((Finset.mem_filter.mp (hSb_sub h2)).2.symm.trans hj.2) hab.symm
      exact (Finset.card_le_card hsub).trans (by omega)
    omega
  · have hle := intAvg_mult_ge_sub (k := k) E S b
    have hfilt : (S.filter fun j => E j = b).card ≤ k - 1 := by
      have hsub : (S.filter fun j => E j = b) ⊆ Sb := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjU
        · exact absurd hj.2 hxb
        · rcases Finset.mem_union.mp hjU with h1 | h2
          · exact absurd ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans hj.2) hab
          · exact h2
      exact (Finset.card_le_card hsub).trans (by omega)
    omega
  · intro w hwa hwb hwx
    refine intAvg_mult_ge_of_disjoint E S w (fun j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact hwx.symm
    · rcases Finset.mem_union.mp hjU with h1 | h2
      · rw [(Finset.mem_filter.mp (hSa_sub h1)).2]; exact hwa.symm
      · rw [(Finset.mem_filter.mp (hSb_sub h2)).2]; exact hwb.symm
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact Or.inr (Or.inr rfl)
    · rcases Finset.mem_union.mp hjU with h1 | h2
      · exact Or.inl (Finset.mem_filter.mp (hSa_sub h1)).2
      · exact Or.inr (Or.inl (Finset.mem_filter.mp (hSb_sub h2)).2)

/-- Terminal symmetric triple: `A` copies of `δ`, `A` copies of `-δ`, and `≥ k - 2` copies of `0`
mix to all zeros in `A` moves. -/
private lemma mixable_symmetric_triple {k n : ℕ} (hk : 3 ≤ k) (δ : ℤ) (hδ : δ ≠ 0) :
    ∀ (A : ℕ) (E : Fin n → ℤ),
      (∀ i, E i = δ ∨ E i = -δ ∨ E i = 0) →
      mult E δ = A → mult E (-δ) = A → k - 2 ≤ mult E 0 →
      Mixable k (fun i => (E i : ℚ)) := by
  intro A
  induction A with
  | zero =>
    intro E hvals hpos hneg _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ l : Fin n, E l = 0 := by
      intro l
      rcases hvals l with h | h | h
      · have : 0 < mult E δ := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · have : 0 < mult E (-δ) := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · exact h
    dsimp only
    rw [h0 i, h0 j]
  | succ A ih =>
    intro E hvals hpos hneg hz
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by unfold mult at hpos; omega : 0 < (Finset.univ.filter fun i => E i = δ).card)
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by unfold mult at hneg; omega : 0 < (Finset.univ.filter fun i => E i = -δ).card)
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = 0) (n := k - 2) (by unfold mult at hz; omega)
    have hE1 : E i1 = δ := (Finset.mem_filter.mp hi1).2
    have hE2 : E i2 = -δ := (Finset.mem_filter.mp hi2).2
    have h12 : i1 ≠ i2 := fun h => hδ (by have := h ▸ hE1; linarith)
    have h1T : i1 ∉ T := fun h => hδ (hE1.symm.trans (Finset.mem_filter.mp (hT_sub h)).2)
    have h2T : i2 ∉ T := fun h => hδ (by have := hE2.symm.trans (Finset.mem_filter.mp (hT_sub h)).2; linarith)
    let S : Finset (Fin n) := insert i1 (insert i2 T)
    have hS_card : S.card = k := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h1T]),
        Finset.card_insert_of_notMem h2T, hT_card]
      omega
    have hsumS : ∑ i ∈ S, E i = 0 := by
      rw [Finset.sum_insert (by simp [h12, h1T]), Finset.sum_insert h2T, hE1, hE2,
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hT_sub hi)).2),
        Finset.sum_const_zero]
      ring
    have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := by rw [hsumS]; exact dvd_zero _
    have havg : (∑ i ∈ S, E i) / (k : ℤ) = 0 := by rw [hsumS, Int.zero_ediv]
    let E' := intAvg k E S
    have hmv : Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) :=
      intAvg_move (by omega) E S hS_card hdvd
    have hvals' : ∀ i, E' i = δ ∨ E' i = -δ ∨ E' i = 0 := by
      intro i
      by_cases hi : i ∈ S
      · exact Or.inr (Or.inr (by simp only [E', intAvg, hi, ↓reduceIte, havg]))
      · simp only [E', intAvg, hi, ↓reduceIte]; exact hvals i
    have hpos' : mult E' δ = A := by
      have heq : (Finset.univ.filter fun i => E' i = δ) = (Finset.univ.filter fun i => E i = δ).erase i1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, E', intAvg]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, havg, hδ.symm, false_iff, not_and]
          intro hne
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp hi' with rfl | hiT
            · rw [hE2]; intro h; exact hδ (by linarith)
            · rw [(Finset.mem_filter.mp (hT_sub hiT)).2]; exact hδ.symm
        · simp only [hi, ↓reduceIte]
          exact ⟨fun h => ⟨fun h1 => hi (h1 ▸ Finset.mem_insert_self _ _), h⟩, fun h => h.2⟩
      unfold mult
      rw [heq, Finset.card_erase_of_mem hi1]
      unfold mult at hpos; omega
    have hneg' : mult E' (-δ) = A := by
      have heq : (Finset.univ.filter fun i => E' i = -δ) = (Finset.univ.filter fun i => E i = -δ).erase i2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, E', intAvg]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, havg]
          constructor
          · intro h; exact absurd (by linarith) hδ
          · rintro ⟨hne, hE⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · rw [hE1] at hE; exact absurd (by linarith) hδ
            · rcases Finset.mem_insert.mp hi' with rfl | hiT
              · exact absurd rfl hne
              · rw [(Finset.mem_filter.mp (hT_sub hiT)).2] at hE; exact absurd (by linarith) hδ
        · simp only [hi, ↓reduceIte]
          exact ⟨fun h => ⟨fun h2 => hi (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩,
            fun h => h.2⟩
      unfold mult
      rw [heq, Finset.card_erase_of_mem hi2]
      unfold mult at hneg; omega
    have hz' : k - 2 ≤ mult E' 0 := by
      have hsub : (Finset.univ.filter fun i => E i = 0) ⊆ (Finset.univ.filter fun i => E' i = 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E', intAvg] at hi ⊢
        split_ifs
        · exact havg
        · exact hi
      exact hz.trans (Finset.card_le_card hsub)
    obtain ⟨y, hy, hconst⟩ := ih E' hvals' hpos' hneg' hz'
    exact ⟨y, Relation.ReflTransGen.head hmv hy, hconst⟩

/-! Part 5: Background lemma (Section 5) -/

private lemma list_sum_cons_head {α : Type} (w : α → ℕ) (l : List α) (hl : 0 < l.length) :
    (l.map w).sum = w l[0] + (l.tail.map w).sum := by
  cases l with
  | nil => simp at hl
  | cons a tl => simp

private lemma list_mul_le_sum (c : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, c ≤ a) → l.length * c ≤ l.sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a tl ih =>
    intro h
    have ha : c ≤ a := h a (List.mem_cons_self ..)
    have htl : tl.length * c ≤ tl.sum := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Greedy prefix packing: given a nonempty finite set `N` of indices with weights `w : Fin n → ℕ`
satisfying `1 ≤ w i < k`, `∃ i ∈ N, 2 ≤ w i`, and `k ≤ ∑ i ∈ N, w i`, there is a subset
`P ⊆ N` with `2 ≤ P.card ≤ k - 1`, `k ≤ ∑ i ∈ P, w i`, `∑ i ∈ P, w i + P.card ≤ 2 * k`,
`∑ i ∈ P, w i - k ≤ k - 2`, and `∃ i ∈ P, 2 ≤ w i`. -/
private lemma exists_prefix_pack {n k : ℕ} (hk : 3 ≤ k) (N : Finset (Fin n)) (w : Fin n → ℕ)
    (hw_lo : ∀ i ∈ N, 1 ≤ w i) (hw_hi : ∀ i ∈ N, w i < k)
    (hge2 : ∃ i ∈ N, 2 ≤ w i) (hsum : k ≤ ∑ i ∈ N, w i) :
    ∃ P ⊆ N, 2 ≤ P.card ∧ P.card ≤ k - 1 ∧
      k ≤ ∑ i ∈ P, w i ∧ ∑ i ∈ P, w i + P.card ≤ 2 * k ∧
      ∑ i ∈ P, w i - k ≤ k - 2 ∧ ∃ i ∈ P, 2 ≤ w i := by
  classical
  -- Sort `N` in non-increasing order of `w`.
  let L : List (Fin n) := N.toList.mergeSort (fun x y => decide (w y ≤ w x))
  have hperm : L.Perm N.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr N.nodup_toList
  have hmemL : ∀ x, x ∈ L ↔ x ∈ N := fun x => by rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : L.Pairwise (fun x y => w y ≤ w x) := by
    have h1 := List.pairwise_mergeSort' (r := fun x y : Fin n => w y ≤ w x) N.toList
    simpa [L] using h1
  have hsumL : (L.map w).sum = ∑ i ∈ N, w i := by
    rw [List.Perm.sum_eq (hperm.map w)]
    have h1 := List.sum_toFinset w N.nodup_toList
    simp
  -- Pick minimal `s ≤ L.length` with `k ≤ ((L.take s).map w).sum`.
  have hex_s : ∃ s, s ≤ L.length ∧ k ≤ ((L.take s).map w).sum := ⟨L.length, le_rfl, by simp [hsumL, hsum]⟩
  let s : ℕ := Nat.find hex_s
  have hs_spec : s ≤ L.length ∧ k ≤ ((L.take s).map w).sum := Nat.find_spec hex_s
  have hs_min : ∀ s' < s, ((L.take s').map w).sum < k := by
    intro s' hs'
    have hnot := Nat.find_min hex_s hs'
    push Not at hnot
    exact hnot (by omega)
  have hs_pos : 0 < s := by
    by_contra h
    have : s = 0 := by omega
    have hge := hs_spec.2
    rw [this] at hge
    simp at hge
    omega
  -- `L` is nonempty and its head has weight `≥ 2`.
  have hLne : 0 < L.length := by omega
  have h0_ge2 : 2 ≤ w L[0] := by
    obtain ⟨i2, hi2N, hwi2⟩ := hge2
    have hi2L : i2 ∈ L := (hmemL i2).mpr hi2N
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi2L
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact hwi2
    · have hrel := List.pairwise_iff_getElem.mp hsorted 0 idx hLne hidx hpos
      omega
  have hs_ge2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 1 := by omega
    have hge := hs_spec.2
    rw [hs1, List.take_one, List.head?_eq_getElem?] at hge
    have hget : L[0]? = some L[0] := List.getElem?_eq_getElem hLne
    rw [hget] at hge
    simp at hge
    have hlt := hw_hi L[0] ((hmemL _).mp (List.getElem_mem hLne))
    omega
  -- Let `prev := L.take (s - 1)` and `last := L[s - 1]`.
  let pref := L.take s
  let prev := L.take (s - 1)
  have hlast_lt : s - 1 < L.length := by omega
  let last := L[s - 1]
  have hpref_eq : pref = prev ++ [last] := by
    dsimp only [pref, prev, last]
    have h1 : s = (s - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_succ_eq_append_getElem hlast_lt]
  have hprev_sum : (prev.map w).sum < k := hs_min (s - 1) (by omega)
  have hpref_sum : (pref.map w).sum = (prev.map w).sum + w last := by
    rw [hpref_eq, List.map_append, List.sum_append]; simp
  have hprev_len : prev.length = s - 1 := by simp [prev]; omega
  have hpref_len : pref.length = s := by simp [pref]; omega
  -- Every element of `prev` has weight `≥ w last`.
  have hprev_ge_last : (s - 1) * w last ≤ (prev.map w).sum := by
    have h1 : ∀ x ∈ prev, w last ≤ w x := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hidx' : idx < s - 1 := by omega
      have hget : prev[idx] = L[idx] := List.getElem_take
      rw [hget]
      exact List.pairwise_iff_getElem.mp hsorted idx (s - 1) (by omega) hlast_lt hidx'
    have h2 : ∀ a ∈ prev.map w, w last ≤ a := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact h1 x hx
    calc (s - 1) * w last = (prev.map w).length * w last := by rw [List.length_map, hprev_len]
      _ ≤ (prev.map w).sum := list_mul_le_sum (w last) (prev.map w) h2
  -- Also `s ≤ (prev.map w).sum` because `L[0] ∈ prev` has weight `≥ 2` and the rest have weight `≥ 1`.
  have hs_le_prev : s ≤ (prev.map w).sum := by
    have hprev_pos : 0 < prev.length := by omega
    have h0eq : prev[0] = L[0] := List.getElem_take
    have htail_len : prev.tail.length = s - 2 := by rw [List.length_tail, hprev_len]; omega
    have htail_ge : s - 2 ≤ (prev.tail.map w).sum := by
      have h2 : ∀ a ∈ prev.tail.map w, 1 ≤ a := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hxL : x ∈ L := List.mem_of_mem_take (List.mem_of_mem_tail hx)
        exact hw_lo x ((hmemL x).mp hxL)
      have h3 := list_mul_le_sum 1 (prev.tail.map w) h2
      rw [List.length_map, htail_len, mul_one] at h3
      exact h3
    have hmap_split : (prev.map w).sum = w prev[0] + (prev.tail.map w).sum :=
      list_sum_cons_head w prev hprev_pos
    calc s = 2 + (s - 2) := by omega
      _ ≤ w L[0] + (prev.tail.map w).sum := by omega
      _ = w prev[0] + (prev.tail.map w).sum := by rw [h0eq]
      _ = (prev.map w).sum := hmap_split.symm
  have hs_le : s ≤ k - 1 := by omega
  -- Key arithmetic inequality: `w last + s ≤ k + 1`.
  have hlast_s : w last + s ≤ k + 1 := by
    have h1 : (s - 1) * (w last + s) ≤ (k - 1) + (s - 1) * s := by
      have : (s - 1) * w last ≤ k - 1 := by omega
      nlinarith
    have h2 : (k - 1) + (s - 1) * s ≤ (s - 1) * (k + 1) := by
      have : 0 ≤ (s - 2 : ℤ) * ((k : ℤ) - s) := mul_nonneg (by omega) (by omega)
      zify [show 1 ≤ k by omega, show 1 ≤ s by omega]
      linarith
    have h3 : (s - 1) * (w last + s) ≤ (s - 1) * (k + 1) := h1.trans h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- Convert `pref` into a `Finset`.
  let P : Finset (Fin n) := pref.toFinset
  have hP_nodup : pref.Nodup := hnodup.sublist (List.take_sublist s L)
  have hP_sub : P ⊆ N := fun x hx => (hmemL x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hP_card : P.card = s := by rw [List.toFinset_card_of_nodup hP_nodup, hpref_len]
  have hP_sum : ∑ i ∈ P, w i = (pref.map w).sum := by
    rw [List.sum_toFinset _ hP_nodup]
  have hlast_lt_k : w last < k := hw_hi last ((hmemL last).mp (List.getElem_mem hlast_lt))
  have h0_mem : L[0] ∈ P := by
    rw [List.mem_toFinset]
    have h0eq : pref[0] = L[0] := List.getElem_take
    rw [← h0eq]
    exact List.getElem_mem (by omega)
  refine ⟨P, hP_sub, by omega, by omega, by rw [hP_sum]; exact hs_spec.2, ?_, ?_, ⟨L[0], h0_mem, h0_ge2⟩⟩
  · rw [hP_sum, hP_card, hpref_sum]; omega
  · rw [hP_sum, hpref_sum]; omega

/-- Helper: if every `E i - b` is a multiple of `δ`, `Legal k n E`, and `gcd(δ, k) = 1`,
then `gcd(δ, n) = 1`. -/
private lemma gcd_delta_n_eq_one {k n : ℕ} (hn : 0 < n) (E : Fin n → ℤ) (hleg : Legal k n E)
    (b δ : ℤ) (hcop : Int.gcd δ k = 1) (hmult : ∀ i : Fin n, δ ∣ E i - b) :
    Int.gcd δ n = 1 := by
  by_contra hne
  have hpos : 0 < Int.gcd δ n := Nat.gcd_pos_of_pos_right _ hn
  have hge2 : 2 ≤ Int.gcd δ n := by omega
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd δ n ≠ 1)
  have hpd : (p : ℤ) ∣ δ := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left δ n)
  have hpn : p ∣ n := hpg.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right δ n))
  have hpk : ¬ p ∣ k := by
    intro h
    have h1 : p ∣ Int.gcd δ k := Nat.dvd_gcd (Int.natCast_dvd.mp hpd) h
    rw [hcop] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hpmem : p ∈ dangerPrimes k n :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hpk⟩
  obtain ⟨i, j, hij⟩ := hleg p hpmem
  apply hij
  have : E i - E j = (E i - b) - (E j - b) := by ring
  rw [this]
  exact dvd_sub (hpd.trans (hmult i)) (hpd.trans (hmult j))

/-- Descent Case 1 (Background Lemma): if some `b` has `mult E b ≥ 2 * k - 1` and `|heavy k E| ≥ 2`,
then either `E` is directly mixable (symmetric triple), or there is a safe energy-dropping step
preserving `|heavy k E'| ≥ 2`. -/
private lemma descent_background {k n : ℕ} (hk : 3 ≤ k) (hn : 2 * k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : 2 * k - 1 ≤ mult E b) :
    Mixable k (fun i => (E i : ℚ)) ∨
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧ 2 ≤ (heavy k E').card := by
  have hk0 : k ≠ 0 := by omega
  have hb_k : k ≤ mult E b := by omega
  -- Branch 1: `gcd(a - b, k) > 1`.
  by_cases hgcd : 1 < Int.gcd (a - b) k
  · right
    obtain ⟨E', hmv, hsum', hleg', hen', _, hcb, hmc, hmb, _⟩ :=
      step_nonunit hk E hsum hleg hab ha hb_k hgcd
    have hmb' : k ≤ mult E' b := by
      have : 1 ≤ k / Int.gcd (a - b) k :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))) (by omega)
      omega
    have h2h : 2 ≤ (heavy k E').card := by
      have hsub : ({b, b + (a - b) / (Int.gcd (a - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmc
      exact (Finset.card_pair hcb.symm) ▸ Finset.card_le_card hsub
    exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
  -- Now `δ = a - b` is coprime to `k`.
  set δ : ℤ := a - b with hδ_def
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hab
  have hcop : Int.gcd δ k = 1 := by
    have hpos : 0 < Int.gcd δ k := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  -- Branch 2: some `i₀` has `E i₀ ∉ {a, b}` and `E i₀` is not of the form `b - j * δ` (`1 ≤ j < k`).
  by_cases hbad : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b ∧
      ¬ (∃ j : ℕ, 1 ≤ j ∧ j < k ∧ E i₀ = b - (j : ℤ) * δ)
  · right
    obtain ⟨i₀, hxa, hxb, hnotform⟩ := hbad
    obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, hmb, _, _, _⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb_k hcop i₀ hxa hxb
    have hmb' : k ≤ mult (intAvg k E S) b := by omega
    have hmb_ne : m ≠ b := by
      intro h
      rw [h] at hkm
      have hEq : E i₀ = b - (i : ℤ) * δ := by linarith
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0] at hEq
        simp at hEq
        exact hxb hEq
      exact hnotform ⟨i, hi1, hilt, hEq⟩
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({b, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmm
      exact (Finset.card_pair hmb_ne.symm) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  push Not at hbad
  -- Now every `i` has `E i = b + δ`, `E i = b`, or `E i = b - j * δ` for some `1 ≤ j < k`.
  have hmult_δ : ∀ i : Fin n, δ ∣ E i - b := by
    intro i
    by_cases hia : E i = a
    · exact hia ▸ dvd_refl δ
    · by_cases hib : E i = b
      · rw [hib, sub_self]; exact dvd_zero δ
      · obtain ⟨j, _, _, hj⟩ := hbad i hia hib
        exact ⟨-(j : ℤ), by rw [hj]; ring⟩
  have hcop_n : Int.gcd δ n = 1 := gcd_delta_n_eq_one (by omega) E hleg b δ hcop hmult_δ
  -- Branch 3: `2 * k - 1 ≤ mult E a`.
  by_cases ha_big : 2 * k - 1 ≤ mult E a
  · right
    -- There must be a third value `i₀` (else `n ∣ mult E a`).
    have hex3 : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b := by
      by_contra hno
      push Not at hno
      have hsum_ab : ∑ i : Fin n, (E i - b) = (mult E a : ℤ) * δ := by
        have hpart : ∀ i : Fin n, E i - b = if E i = a then δ else 0 := by
          intro i
          by_cases hi : E i = a
          · rw [if_pos hi, hi, hδ_def]
          · rw [if_neg hi, hno i hi, sub_self]
        rw [Finset.sum_congr rfl (fun i _ => hpart i), Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hnb : (mult E a : ℤ) * δ = -(n : ℤ) * b := by
        rw [← hsum_ab, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hdvd_n : (n : ℤ) ∣ (mult E a : ℤ) * δ := ⟨-b, by linarith⟩
      have hcop' : Nat.Coprime n δ.natAbs := by
        rw [Nat.coprime_comm]
        exact hcop_n
      have hdvd_nat : n ∣ mult E a := hcop'.dvd_of_dvd_mul_right (by
        have := Int.natCast_dvd.mp hdvd_n
        simpa [Int.natAbs_mul] using this)
      have hlt_n : mult E a < n := by
        have hdis : Disjoint (Finset.univ.filter fun i => E i = a) (Finset.univ.filter fun i => E i = b) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hle := Finset.card_le_univ ((Finset.univ.filter fun i => E i = a) ∪ (Finset.univ.filter fun i => E i = b))
        rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at hle
        unfold mult at hb ⊢; omega
      have hle_n := Nat.le_of_dvd (by omega) hdvd_nat
      omega
    obtain ⟨i₀, hxa, hxb⟩ := hex3
    obtain ⟨S, _, _, _, _, hmv, hsum', hleg', hen', _, _, _, _, hma, hmb, _, _, _⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb_k hcop i₀ hxa hxb
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({a, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · omega
        · rw [Finset.mem_singleton.mp hv]; omega
      exact (Finset.card_pair hab) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  -- Branch 4: some third value `x ≠ a, b` has `2 * k - 1 ≤ mult E x`.
  by_cases hx_big : ∃ x : ℤ, x ≠ a ∧ x ≠ b ∧ 2 * k - 1 ≤ mult E x
  · right
    obtain ⟨x, hxa, hxb, hx_mult⟩ := hx_big
    by_cases hgx : 1 < Int.gcd (x - b) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, hcb, hmc, hmb, _⟩ :=
        step_nonunit hk E hsum hleg hxb (by omega) hb_k hgx
      have hmb' : k ≤ mult E' b := by
        have : 1 ≤ k / Int.gcd (x - b) k :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))) (by omega)
        omega
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({b, b + (x - b) / (Int.gcd (x - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmb'
          · rw [Finset.mem_singleton.mp hv]; exact hmc
        exact (Finset.card_pair hcb.symm) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
    · have hcopx : Int.gcd (x - b) k = 1 := by
        have hpos : 0 < Int.gcd (x - b) k := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      obtain ⟨ia, hia⟩ := Finset.card_pos.mp (by unfold mult at ha; omega : 0 < (Finset.univ.filter fun i => E i = a).card)
      have hEia : E ia = a := (Finset.mem_filter.mp hia).2
      obtain ⟨S, _, _, _, _, hmv, hsum', hleg', hen', _, _, _, _, hmx, hmb, _, _, _⟩ :=
        step_unit_adj hk E hsum hleg hxb (by omega) hb_k hcopx ia (by rw [hEia]; exact hxa.symm) (by rw [hEia]; exact hab)
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({x, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · omega
          · rw [Finset.mem_singleton.mp hv]; omega
        exact (Finset.card_pair hxb) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  push Not at hx_big
  -- Now `mult E a ≤ 2 * k - 2`, `mult E b ≥ 2 * k - 1`, and every `i` not equal to `a` or `b`
  -- has `E i = b - w i * δ` with `1 ≤ w i < k` and `mult E (E i) ≤ 2 * k - 2`.
  let N : Finset (Fin n) := Finset.univ.filter fun i => E i ≠ a ∧ E i ≠ b
  let w : Fin n → ℕ := fun i => ((b - E i) / δ).toNat
  have hw_eq : ∀ i ∈ N, 1 ≤ w i ∧ w i < k ∧ E i = b - (w i : ℤ) * δ := by
    intro i hi
    obtain ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj1, hjk, hj⟩ := hbad i hia hib
    have hdiv : (b - E i) / δ = (j : ℤ) := by
      have : b - E i = δ * (j : ℤ) := by rw [hj]; ring
      rw [this, Int.mul_ediv_cancel_left _ hδ0]
    have hwj : w i = j := by simp only [w, hdiv, Int.toNat_natCast]
    rw [hwj]
    exact ⟨hj1, hjk, hj⟩
  -- Compute `0 = ∑ E = n * b + (mult E a - ∑_{i ∈ N} w i) * δ`.
  have hzero_rel : (n : ℤ) * b + ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ = 0 := by
    have hsplit : ∑ i : Fin n, (E i - b) = ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ := by
      have h1 : ∀ i : Fin n, E i - b =
          (if E i = a then δ else 0) + (if i ∈ N then -((w i : ℤ) * δ) else 0) := by
        intro i
        by_cases hia : E i = a
        · have hiN : i ∉ N := fun h => (Finset.mem_filter.mp h).2.1 hia
          rw [if_pos hia, if_neg hiN, hia, hδ_def, add_zero]
        · by_cases hib : E i = b
          · have hiN : i ∉ N := fun h => (Finset.mem_filter.mp h).2.2 hib
            rw [if_neg hia, if_neg hiN, hib, sub_self, add_zero]
          · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩
            have heq := (hw_eq i hiN).2.2
            rw [if_neg hia, if_pos hiN, heq]
            ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin n, (if E i = a then δ else 0) = (mult E a : ℤ) * δ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
      have hs2 : ∑ i : Fin n, (if i ∈ N then -((w i : ℤ) * δ) else 0) = -(((∑ i ∈ N, w i : ℕ) : ℤ) * δ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, ← Finset.sum_mul]
        push_cast; rfl
      rw [hs1, hs2]; ring
    have h2 : ∑ i : Fin n, (E i - b) = -(n : ℤ) * b := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hdvd_diff : (n : ℤ) ∣ (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := by
    have hd1 : (n : ℤ) ∣ ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ := ⟨-b, by linarith⟩
    have hcop' : IsCoprime (n : ℤ) δ := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hcop_n
    exact hcop'.dvd_of_dvd_mul_right hd1
  have hSneg_ge : k ≤ ∑ i ∈ N, w i := by
    by_contra hlt
    have hpos : (0 : ℤ) < (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := by omega
    have hle_n : (n : ℤ) ≤ (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := Int.le_of_dvd hpos hdvd_diff
    omega
  -- Subcase 6a: some `i ∈ N` has `2 ≤ w i`.
  by_cases hge2 : ∃ i ∈ N, 2 ≤ w i
  · right
    obtain ⟨P, hPN, hP2, hPk1, hPT, hPTs, hPtk2, ⟨i2, hi2P, hwi2⟩⟩ :=
      exists_prefix_pack hk N w (fun i hi => (hw_eq i hi).1) (fun i hi => (hw_eq i hi).2.1) hge2 hSneg_ge
    set s : ℕ := P.card
    set T : ℕ := ∑ i ∈ P, w i
    set t : ℕ := T - k
    set z : ℕ := k - s - t
    have hstz : s + t + z = k := by omega
    obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
    obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = b) (n := z) (by unfold mult at hb; omega)
    have hdis_Pa : Disjoint P Sa := by
      rw [Finset.disjoint_left]; intro i hiP hia
      exact (Finset.mem_filter.mp (hPN hiP)).2.1 (Finset.mem_filter.mp (hSa_sub hia)).2
    have hdis_Pb : Disjoint P Sb := by
      rw [Finset.disjoint_left]; intro i hiP hib
      exact (Finset.mem_filter.mp (hPN hiP)).2.2 (Finset.mem_filter.mp (hSb_sub hib)).2
    have hdis_ab : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro i hia hib
      exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
    let S : Finset (Fin n) := P ∪ (Sa ∪ Sb)
    have hdis_PU : Disjoint P (Sa ∪ Sb) := Finset.disjoint_union_right.mpr ⟨hdis_Pa, hdis_Pb⟩
    have hS_card : S.card = k := by
      rw [Finset.card_union_of_disjoint hdis_PU, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
      omega
    have hsumS : ∑ i ∈ S, E i = (k : ℤ) * (b - δ) := by
      rw [Finset.sum_union hdis_PU, Finset.sum_union hdis_ab]
      have h1 : ∑ i ∈ P, E i = (s : ℤ) * b - (T : ℤ) * δ := by
        rw [Finset.sum_congr rfl (fun i hi => (hw_eq i (hPN hi)).2.2),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        have hTcast : (∑ i ∈ P, (w i : ℤ)) = (T : ℤ) := by dsimp only [T]; rw [Nat.cast_sum]
        rw [hTcast]
      have h2 : ∑ i ∈ Sa, E i = (t : ℤ) * (b + δ) := by
        rw [Finset.sum_congr rfl (g := fun _ => b + δ)
          (fun i hi => by rw [(Finset.mem_filter.mp (hSa_sub hi)).2, hδ_def]; ring),
          Finset.sum_const, hSa_card, nsmul_eq_mul]
      have h3 : ∑ i ∈ Sb, E i = (z : ℤ) * b := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
          Finset.sum_const, hSb_card, nsmul_eq_mul]
      rw [h1, h2, h3]
      have hstz' : (s : ℤ) + t + z = k := by exact_mod_cast hstz
      have htT' : (t : ℤ) = (T : ℤ) - k := by dsimp only [t]; omega
      calc (s : ℤ) * b - (T : ℤ) * δ + ((t : ℤ) * (b + δ) + (z : ℤ) * b)
          = ((s : ℤ) + t + z) * b + ((t : ℤ) - T) * δ := by ring
        _ = (k : ℤ) * b + (-(k : ℤ)) * δ := by rw [hstz', show (t : ℤ) - T = -(k : ℤ) by linarith]
        _ = (k : ℤ) * (b - δ) := by ring
    have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨b - δ, hsumS⟩
    have havg : (∑ i ∈ S, E i) / (k : ℤ) = b - δ := by
      rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
    have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
      refine ⟨i2, Finset.mem_union_left _ hi2P, ?_⟩
      rw [havg, (hw_eq i2 (hPN hi2P)).2.2]
      intro h
      have : ((w i2 : ℤ) - 1) * δ = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · exact hδ0 h2
    -- Untouched copies of `a` and `b` give safety via Rule S1 (since `gcd(δ, n) = 1`).
    have hleg' : Legal k n (intAvg k E S) := by
      have hlta : Sa.card < (Finset.univ.filter fun i => E i = a).card := by unfold mult at ha; omega
      obtain ⟨ia, hia1, hia2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlta
      have hiaS : ia ∉ S := by
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp (hPN h1)).2.1 (Finset.mem_filter.mp hia1).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact hia2 h2a
          · exact hab ((Finset.mem_filter.mp hia1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2b)).2)
      have hltb : Sb.card < (Finset.univ.filter fun i => E i = b).card := by unfold mult at hb; omega
      obtain ⟨ib, hib1, hib2⟩ := Finset.exists_mem_notMem_of_card_lt_card hltb
      have hibS : ib ∉ S := by
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp (hPN h1)).2.2 (Finset.mem_filter.mp hib1).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact hab ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans (Finset.mem_filter.mp hib1).2)
          · exact hib2 h2b
      refine legal_of_two_untouched E S (fun p hp => ⟨ia, hiaS, ib, hibS, ?_⟩)
      rw [(Finset.mem_filter.mp hia1).2, (Finset.mem_filter.mp hib1).2]
      intro hd
      have hp_mem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      have hp1 : p ∣ Int.gcd δ n := Nat.dvd_gcd (Int.natCast_dvd.mp hd) hp_mem.2.1
      rw [hcop_n] at hp1
      exact hp_mem.1.ne_one (Nat.dvd_one.mp hp1)
    have hmb' : k ≤ mult (intAvg k E S) b := by
      have hle := intAvg_mult_ge_sub (k := k) E S b
      have hfilt : (S.filter fun i => E i = b).card ≤ z := by
        have hsub : (S.filter fun i => E i = b) ⊆ Sb := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rcases Finset.mem_union.mp hi.1 with h1 | h2
          · exact absurd hi.2 (Finset.mem_filter.mp (hPN h1)).2.2
          · rcases Finset.mem_union.mp h2 with h2a | h2b
            · exact absurd ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans hi.2) hab
            · exact h2b
        exact (Finset.card_le_card hsub).trans hSb_card.le
      omega
    have hmd' : k ≤ mult (intAvg k E S) (b - δ) := intAvg_mult_eq E S (b - δ) havg.symm (by omega)
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({b, b - δ} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmd'
      have hne : b ≠ b - δ := fun h => hδ0 (by linarith)
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
      by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
      intAvg_energy_lt hk0 E S hS_card hdvd hnc, h2h⟩
  -- Subcase 6b: every `i ∈ N` has `w i = 1`, yielding the symmetric triple `(δ^A, (-δ)^A, 0^B)`.
  push Not at hge2
  left
  have hw1 : ∀ i ∈ N, w i = 1 := fun i hi => by
    have hlo := (hw_eq i hi).1
    have hhi := hge2 i hi
    omega
  have hN_eq : N = Finset.univ.filter fun i => E i = b - δ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have h := (hw_eq i hi).2.2
      rw [hw1 i hi, Nat.cast_one, one_mul] at h
      exact h
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hia => hδ0 (by rw [hia] at h; linarith),
        fun hib => hδ0 (by linarith)⟩
  have hsumN : ∑ i ∈ N, w i = mult E (b - δ) := by
    rw [Finset.sum_congr rfl (fun i hi => hw1 i hi), Finset.sum_const, smul_eq_mul, mul_one, hN_eq]
    rfl
  rw [hsumN] at hdvd_diff hzero_rel
  have hmc_lt : mult E (b - δ) < 2 * k - 1 := by
    have := hx_big (b - δ) (fun h => hδ0 (by linarith)) (fun h => hδ0 (by linarith))
    omega
  have hAc_eq : mult E a = mult E (b - δ) := by
    by_contra hne
    rcases lt_or_gt_of_ne (show (mult E a : ℤ) - (mult E (b - δ) : ℤ) ≠ 0 by omega) with hlt | hgt
    · have hle := Int.le_of_dvd (by omega : 0 < -((mult E a : ℤ) - (mult E (b - δ) : ℤ))) (dvd_neg.mpr hdvd_diff)
      omega
    · have hle := Int.le_of_dvd hgt hdvd_diff
      omega
  have hb0 : b = 0 := by
    rw [hAc_eq, sub_self, zero_mul, add_zero] at hzero_rel
    exact (mul_eq_zero.mp hzero_rel).resolve_left (by exact_mod_cast (show n ≠ 0 by omega))
  have ha_eq : a = δ := by rw [hδ_def, hb0, sub_zero]
  have hvals : ∀ i : Fin n, E i = δ ∨ E i = -δ ∨ E i = 0 := by
    intro i
    by_cases hia : E i = a
    · exact Or.inl (hia.trans ha_eq)
    · by_cases hib : E i = b
      · exact Or.inr (Or.inr (hib.trans hb0))
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩
        rw [hN_eq] at hiN
        have h := (Finset.mem_filter.mp hiN).2
        rw [hb0, zero_sub] at h
        exact Or.inr (Or.inl h)
  rw [hb0, zero_sub] at hAc_eq
  rw [ha_eq] at hAc_eq
  rw [hb0] at hb
  exact mixable_symmetric_triple hk δ hδ0 (mult E δ) E hvals rfl hAc_eq.symm (by omega)

/-! Part 6: Main descent across all heavy-set sizes and strong induction -/


set_option maxHeartbeats 800000 in
private lemma ray_pack {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (_hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (N : Finset (Fin n)) (w : Fin n → ℕ)
    (hw_eq : ∀ i ∈ N, 1 ≤ w i ∧ w i < k ∧ E i = b - (w i : ℤ) * (a - b))
    (hge2 : ∃ i ∈ N, 2 ≤ w i) (hSneg_ge : k ≤ ∑ i ∈ N, w i)
    (hcop_n : Int.gcd (a-b) n = 1) (hthin : mult E (b - (a-b)) < k) :
    Progress k E := by
  have hk0 : k ≠ 0 := by omega
  set δ := a - b with hδ_def
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hab
  have haway (i) (hi : i ∈ N) : E i ≠ a ∧ E i ≠ b := by
    obtain ⟨hl,_,he⟩ := hw_eq i hi
    have hh : (w i : ℤ) * δ ≠ 0 := mul_ne_zero (by omega) hδ0
    have hh' : ((w i : ℤ)+1) * δ ≠ 0 := mul_ne_zero (by omega) hδ0
    constructor <;> intro h
    · apply hh'; linarith
    · apply hh; linarith
  right
  obtain ⟨P, hPN, hP2, hPk1, hPT, hPTs, hPtk2, ⟨i2, hi2P, hwi2⟩⟩ :=
    exists_prefix_pack hk N w (fun i hi => (hw_eq i hi).1) (fun i hi => (hw_eq i hi).2.1) hge2 hSneg_ge
  set s : ℕ := P.card
  set T : ℕ := ∑ i ∈ P, w i
  set t : ℕ := T - k
  set z : ℕ := k - s - t
  have hstz : s + t + z = k := by omega
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = b) (n := z) (by unfold mult at hb; omega)
  have hdis_Pa : Disjoint P Sa := by
    rw [Finset.disjoint_left]; intro i hiP hia
    exact (haway i (hPN hiP)).1 (Finset.mem_filter.mp (hSa_sub hia)).2
  have hdis_Pb : Disjoint P Sb := by
    rw [Finset.disjoint_left]; intro i hiP hib
    exact (haway i (hPN hiP)).2 (Finset.mem_filter.mp (hSb_sub hib)).2
  have hdis_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]; intro i hia hib
    exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
  let S : Finset (Fin n) := P ∪ (Sa ∪ Sb)
  have hdis_PU : Disjoint P (Sa ∪ Sb) := Finset.disjoint_union_right.mpr ⟨hdis_Pa, hdis_Pb⟩
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdis_PU, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
    omega
  have hsumS : ∑ i ∈ S, E i = (k : ℤ) * (b - δ) := by
    rw [Finset.sum_union hdis_PU, Finset.sum_union hdis_ab]
    have h1 : ∑ i ∈ P, E i = (s : ℤ) * b - (T : ℤ) * δ := by
      rw [Finset.sum_congr rfl (fun i hi => (hw_eq i (hPN hi)).2.2),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      have hTcast : (∑ i ∈ P, (w i : ℤ)) = (T : ℤ) := by dsimp only [T]; rw [Nat.cast_sum]
      rw [hTcast]
    have h2 : ∑ i ∈ Sa, E i = (t : ℤ) * (b + δ) := by
      rw [Finset.sum_congr rfl (g := fun _ => b + δ)
        (fun i hi => by rw [(Finset.mem_filter.mp (hSa_sub hi)).2, hδ_def]; ring),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h3 : ∑ i ∈ Sb, E i = (z : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, h3]
    have hstz' : (s : ℤ) + t + z = k := by exact_mod_cast hstz
    have htT' : (t : ℤ) = (T : ℤ) - k := by dsimp only [t]; omega
    calc (s : ℤ) * b - (T : ℤ) * δ + ((t : ℤ) * (b + δ) + (z : ℤ) * b)
        = ((s : ℤ) + t + z) * b + ((t : ℤ) - T) * δ := by ring
      _ = (k : ℤ) * b + (-(k : ℤ)) * δ := by rw [hstz', show (t : ℤ) - T = -(k : ℤ) by linarith]
      _ = (k : ℤ) * (b - δ) := by ring
  have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨b - δ, hsumS⟩
  have havg : (∑ i ∈ S, E i) / (k : ℤ) = b - δ := by
    rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
    refine ⟨i2, Finset.mem_union_left _ hi2P, ?_⟩
    rw [havg, (hw_eq i2 (hPN hi2P)).2.2]
    intro h
    have : ((w i2 : ℤ) - 1) * δ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · omega
    · exact hδ0 h2
  -- Untouched copies of `a` and `b` give safety via Rule S1 (since `gcd(δ, n) = 1`).
  have hleg' : Legal k n (intAvg k E S) := by
    have hlta : Sa.card < (Finset.univ.filter fun i => E i = a).card := by unfold mult at ha; omega
    obtain ⟨ia, hia1, hia2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlta
    have hiaS : ia ∉ S := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (haway ia (hPN h1)).1 (Finset.mem_filter.mp hia1).2
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact hia2 h2a
        · exact hab ((Finset.mem_filter.mp hia1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2b)).2)
    have hltb : Sb.card < (Finset.univ.filter fun i => E i = b).card := by unfold mult at hb; omega
    obtain ⟨ib, hib1, hib2⟩ := Finset.exists_mem_notMem_of_card_lt_card hltb
    have hibS : ib ∉ S := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (haway ib (hPN h1)).2 (Finset.mem_filter.mp hib1).2
      · rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact hab ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans (Finset.mem_filter.mp hib1).2)
        · exact hib2 h2b
    refine legal_of_two_untouched E S (fun p hp => ⟨ia, hiaS, ib, hibS, ?_⟩)
    rw [(Finset.mem_filter.mp hia1).2, (Finset.mem_filter.mp hib1).2]
    intro hd
    have hp_mem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have hp1 : p ∣ Int.gcd δ n := Nat.dvd_gcd (Int.natCast_dvd.mp hd) hp_mem.2.1
    rw [hcop_n] at hp1
    exact hp_mem.1.ne_one (Nat.dvd_one.mp hp1)
  exact ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, fresh_ready E S hS_card havg hthin⟩

private lemma sum_coeff {k n : ℕ} (hn : 0 < n) (E : Fin n → ℤ) (hs : ∑ i, E i = 0)
    (hl : Legal k n E) (b d : ℤ) (hg : Int.gcd d k = 1) (w : Fin n → ℤ)
    (hw : ∀ i, E i = b + w i * d) :
    Int.gcd d n = 1 ∧ (n : ℤ) ∣ ∑ i, w i ∧ (n : ℤ) * b + (∑ i, w i) * d = 0 := by
  have hc := gcd_delta_n_eq_one hn E hl b d hg (fun i => ⟨w i, by rw [hw]; ring⟩)
  rw [Finset.sum_congr rfl (fun i _ => hw i), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at hs
  have h : IsCoprime (n : ℤ) d := by rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hc
  exact ⟨hc, h.dvd_of_dvd_mul_right ⟨-b, by linarith⟩, hs⟩

private lemma ray_mass {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (w : Fin n → ℤ) (hw : ∀ i, E i = b + w i * (a-b))
    (hlo : ∀ i, -(k:ℤ) < w i) (hs : ∑ i, w i ≤ 0)
    (hcop : Int.gcd (a-b) n = 1) (hthin : mult E (b - (a-b)) < k) : Progress k E := by
  let N := Finset.univ.filter fun i => w i < 0
  let u := fun i => (-w i).toNat
  have hu (i) (hi : i ∈ N) : 1 ≤ u i ∧ u i < k ∧ E i = b - (u i : ℤ) * (a - b) := by
    have hi' := (Finset.mem_filter.mp hi).2
    have hu' : (u i : ℤ) = -w i := Int.toNat_of_nonneg (by omega)
    have := hlo i
    exact ⟨by omega, by omega, by rw [hw,hu']; ring⟩
  have mass : k ≤ ∑ i ∈ N, u i := by
    have hh : (∑ i, if E i = a then (1 : ℤ) else 0) ≤
        ∑ i, (w i + if i ∈ N then (u i : ℤ) else 0) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : E i = a
      · have hwi : w i = 1 := by
          apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
          linarith [hw i]
        simp [hi,hwi]; split <;> omega
      · rw [if_neg hi]
        by_cases hiN : i ∈ N
        · rw [if_pos hiN]; dsimp [u]; omega
        · simp [N] at hiN
          split <;> omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Nat.cast_sum] at hh
    unfold mult at ha
    omega
  apply ray_pack hk E hsum hleg hab ha hb N u hu _ mass hcop hthin
  by_contra! hall
  have he : (∑ i ∈ N, u i) = N.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 1) (fun i hi => by
      have := hall i hi; have := (hu i hi).1; omega)]
    simp
  have hsub : N ⊆ Finset.univ.filter fun i => E i = b - (a - b) := by
    intro i hi
    obtain ⟨hl,_,heq⟩ := hu i hi
    have hu1 : u i = 1 := by have := hall i hi; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hu1] using heq⟩
  have := Finset.card_le_card hsub
  unfold mult at hthin
  omega

set_option maxHeartbeats 600000 in
private lemma three_exact {k n : ℕ} (hk : 3 ≤ k)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b c : ℤ} (hab : a < b) (hbc : b < c) (ha : mult E a = k) (hb : k ≤ mult E b)
    (hc : mult E c = k) (hcop : Int.gcd (a-b) k = 1)
    (htr : ∀ i, E i ≠ a → E i ≠ b → E i = c) : Progress k E := by
  let C := Finset.univ.filter fun i => E i = c
  have hC : C.card = k := hc
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hE := (Finset.mem_filter.mp hj).2
  obtain ⟨S,i,m,hik,hS,hmv,hs,hl,hen,havg,_,heq,_,_⟩ :=
    step_unit_adj hk E hsum hleg hab.ne ha.ge hb hcop j (by omega) (by omega)
  rw [hE] at heq
  by_cases he : m = b
  · have hci : c = b - (i : ℤ) * (a - b) := by rw [he] at heq; linarith
    have hi : 1 ≤ i := by
      by_contra! h
      rw [show i = 0 by omega] at hci
      simp at hci; omega
    have hn : 0 < n := Fin.pos j
    have hg := gcd_delta_n_eq_one hn E hleg b (a-b) hcop (by
      intro l
      by_cases h : E l = a
      · rw [h]
      by_cases h' : E l = b
      · rw [h',sub_self]; exact dvd_zero _
      rw [htr l h h',hci]
      exact ⟨-(i:ℤ), by ring⟩)
    by_cases hi1 : i = 1
    · have hec : c = b - (a - b) := by simpa [hi1] using hci
      have hv (l) : E l = (if E l = a then a-b else (0:ℤ)) +
          (if E l = c then -(a-b) else 0) + b := by
        have h := htr l
        split_ifs <;> omega
      have hac : (Finset.univ.filter fun l => E l = a).card = k := ha
      have hcc : (Finset.univ.filter fun l => E l = c).card = k := hc
      rw [Finset.sum_congr rfl (fun l _ => hv l), Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
        Finset.sum_const_zero, Finset.sum_const, Finset.sum_const, Finset.sum_const,
        hac, hcc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
        nsmul_eq_mul] at hsum
      have hb0 : b = 0 := (mul_eq_zero.mp (show (n:ℤ)*b = 0 by linarith)).resolve_left (by omega)
      have hca : c = -a := by omega
      subst hb0; subst hca
      exact Or.inl (mixable_symmetric_triple hk a (by omega) k E
        (fun l => by have := htr l; omega) ha hc (by omega))
    have hne : c ≠ b - (a-b) := by
      intro hec
      have hz : ((i:ℤ)-1) * (a-b) = 0 := by linarith
      rcases mul_eq_zero.mp hz with h|h <;> omega
    have hz : mult E (b - (a-b)) = 0 := by
      unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      have := htr l
      omega
    refine ray_pack hk E hsum hleg hab.ne ha.ge hb C (fun _ => i) ?_ ⟨j,hj,by omega⟩ ?_ hg (by omega)
    · intro l hl
      exact ⟨hi,hik,((Finset.mem_filter.mp hl).2).trans hci⟩
    · simp only [Finset.sum_const,hC,smul_eq_mul]; nlinarith
  · have hma : a < m := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℤ) by omega)
      nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-i by omega) (show 0 ≤ b-a by omega)]
    have hmc : m < c := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℤ) by omega)
      nlinarith [mul_nonneg (show 0 ≤ (i:ℤ) by omega) (show 0 ≤ b-a by omega)]
    have hz : mult E m = 0 := by
      unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      have := htr l
      omega
    exact Or.inr ⟨_,hmv,hs,hl,hen,fresh_ready E S hS havg (by omega)⟩
private lemma descent_step {k n : ℕ} (hk : 3 ≤ k) (hcap : 2 * k < n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E) (h2 : 2 ≤ (heavy k E).card) :
    Mixable k (fun i => (E i : ℚ)) ∨
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧ Ready k E' := by
  have hk0 : k ≠ 0 := by omega
  have h2k : 2 * k < n := by omega
  -- Case 1: some heavy value has multiplicity `≥ 2 * k - 1`.
  by_cases hbg : ∃ b ∈ heavy k E, 2 * k - 1 ≤ mult E b
  · obtain ⟨b, hbH, hb_big⟩ := hbg
    obtain ⟨a, haH, hab⟩ := Finset.exists_mem_ne (by omega : 1 < (heavy k E).card) b
    rcases descent_background hk (by omega) E hsum hleg hab ((mem_heavy (by omega)).mp haH) hb_big with h | ⟨F,m,s,l,e,t⟩
    · exact Or.inl h
    · exact Or.inr ⟨F,m,s,l,e,Or.inl t⟩
  push Not at hbg
  -- Now every `v ∈ heavy k E` satisfies `k ≤ mult E v ≤ 2 * k - 2`.
  -- Case 2: `4 ≤ (heavy k E).card`.
  by_cases h4 : 4 ≤ (heavy k E).card
  · right
    -- Extract 4 sorted heavy values `a1 < a2 < a3 < a4`.
    let L := (heavy k E).sort (· ≤ ·)
    have hLlen : 4 ≤ L.length := by rw [Finset.length_sort]; exact h4
    have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (heavy k E) (· ≤ ·)
    have hLnd : L.Nodup := Finset.sort_nodup (heavy k E) (· ≤ ·)
    set a1 := L[0]
    set a2 := L[1]
    set a3 := L[2]
    set a4 := L[3]
    have h12 : a1 < a2 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 0 1 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 0 1 (by omega) (by omega) (by omega))
    have h23 : a2 < a3 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 1 2 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 1 2 (by omega) (by omega) (by omega))
    have h34 : a3 < a4 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 2 3 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 2 3 (by omega) (by omega) (by omega))
    have hm1 : k ≤ mult E a1 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 0 < L.length by omega)))
    have hm2 : k ≤ mult E a2 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 1 < L.length by omega)))
    have hm3 : k ≤ mult E a3 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 2 < L.length by omega)))
    have hm4 : k ≤ mult E a4 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 3 < L.length by omega)))
    by_cases hg12 : 1 < Int.gcd (a1 - a2) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, _, _, _, hkeep, _⟩ :=
        step_nonunit hk E hsum hleg h12.ne hm1 hm2 hg12
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a3, a4} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hm3.trans (hkeep a3 (by omega) (by omega))
          · rw [Finset.mem_singleton.mp hv]; exact hm4.trans (hkeep a4 (by omega) (by omega))
        exact (Finset.card_pair h34.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', Or.inl h2h⟩
    · have hcop12 : Int.gcd (a1 - a2) k = 1 := by
        have hpos : 0 < Int.gcd (a1 - a2) k := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      obtain ⟨i3, hi3⟩ := Finset.card_pos.mp (by unfold mult at hm3; omega : 0 < (Finset.univ.filter fun i => E i = a3).card)
      have hEi3 : E i3 = a3 := (Finset.mem_filter.mp hi3).2
      obtain ⟨S, _, m, _, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg h12.ne hm1 hm2 hcop12 i3 (by rw [hEi3]; omega) (by rw [hEi3]; omega)
      have hm_lt : m < a4 := by
        have hsum_lt : ∑ j ∈ S, E j < (k : ℤ) * a4 := by
          calc ∑ j ∈ S, E j < ∑ _j ∈ S, a4 := by
                apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                intro j hj
                rcases hSin j hj with h | h | rfl
                · omega
                · omega
                · rw [hEi3]; exact h34
            _ = (k : ℤ) * a4 := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
        rw [← hkm_sum] at hsum_lt
        exact lt_of_mul_lt_mul_left hsum_lt (by omega)
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({m, a4} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmm
          · rw [Finset.mem_singleton.mp hv]
            exact hm4.trans (hkeep a4 (by omega) (by omega) (by rw [hEi3]; omega))
        exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
  -- Case 3: `(heavy k E).card = 3`.
  by_cases h3 : (heavy k E).card = 3
  · let L := (heavy k E).sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact h3
    have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (heavy k E) (· ≤ ·)
    have hLnd : L.Nodup := Finset.sort_nodup (heavy k E) (· ≤ ·)
    set a := L[0]
    set b := L[1]
    set c := L[2]
    have hab : a < b := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 0 1 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 0 1 (by omega) (by omega) (by omega))
    have hbc : b < c := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 1 2 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 1 2 (by omega) (by omega) (by omega))
    have hma : k ≤ mult E a := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 0 < L.length by omega)))
    have hmb : k ≤ mult E b := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 1 < L.length by omega)))
    have hmc : k ≤ mult E c := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 2 < L.length by omega)))
    -- Check if `gcd(b - a, k) > 1` or `gcd(c - b, k) > 1`.
    by_cases hgab : 1 < Int.gcd (b - a) k
    · right
      obtain ⟨E', hmv, hsum', hleg', hen', _, _, hmv', _, hkeep, _⟩ :=
        step_nonunit hk E hsum hleg hab.ne' hmb hma hgab
      have hlt_c : a + (b - a) / (Int.gcd (b - a) k : ℤ) < c := by
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left (b - a) k
        have hpos : (0 : ℤ) < (Int.gcd (b - a) k : ℤ) := by exact_mod_cast (by omega : 0 < Int.gcd (b - a) k)
        have hdiv : (b - a) / (Int.gcd (b - a) k : ℤ) = q := by
          conv_lhs => arg 1; rw [hq]
          exact Int.mul_ediv_cancel_left _ hpos.ne'
        rw [hdiv]
        have hge2 : (2 : ℤ) ≤ (Int.gcd (b - a) k : ℤ) := by exact_mod_cast (by omega : 2 ≤ Int.gcd (b - a) k)
        have hqpos : 0 ≤ q := by nlinarith only [hab, hq, hpos]
        nlinarith only [hab, hbc, hq, hge2, hqpos]
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a + (b - a) / (Int.gcd (b - a) k : ℤ), c} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmv'
          · rw [Finset.mem_singleton.mp hv]; exact hmc.trans (hkeep c (by omega) (by omega))
        exact (Finset.card_pair hlt_c.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', Or.inl h2h⟩
    by_cases hgbc : 1 < Int.gcd (c - b) k
    · right
      obtain ⟨E', hmv, hsum', hleg', hen', _, _, hmv', _, hkeep, _⟩ :=
        step_nonunit hk E hsum hleg hbc.ne' hmc hmb hgbc
      have hgt_a : a < b + (c - b) / (Int.gcd (c - b) k : ℤ) := by
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left (c - b) k
        have hpos : (0 : ℤ) < (Int.gcd (c - b) k : ℤ) := by exact_mod_cast (by omega : 0 < Int.gcd (c - b) k)
        have hdiv : (c - b) / (Int.gcd (c - b) k : ℤ) = q := by
          conv_lhs => arg 1; rw [hq]
          exact Int.mul_ediv_cancel_left _ hpos.ne'
        rw [hdiv]
        have hqpos : 0 ≤ q := by nlinarith only [hbc, hq, hpos]
        linarith only [hab, hqpos]
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a, b + (c - b) / (Int.gcd (c - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hma.trans (hkeep a (by omega) (by omega))
          · rw [Finset.mem_singleton.mp hv]; exact hmv'
        exact (Finset.card_pair hgt_a.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', Or.inl h2h⟩
    -- Now `gcd(a - b, k) = 1` and `gcd(b - c, k) = 1`.
    have hcop_ab : Int.gcd (a - b) k = 1 := by
      have heq : Int.gcd (a - b) k = Int.gcd (b - a) k := by
        unfold Int.gcd; rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
      have hpos : 0 < Int.gcd (b - a) k := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    have hcop_bc : Int.gcd (b - c) k = 1 := by
      have heq : Int.gcd (b - c) k = Int.gcd (c - b) k := by
        unfold Int.gcd; rw [show b - c = -(c - b) by ring, Int.natAbs_neg]
      have hpos : 0 < Int.gcd (c - b) k := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    -- Subcase 3a: some entry `i₀` has `E i₀ ∉ {a, b, c}`.
    by_cases hex_out : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b ∧ E i₀ ≠ c
    · right
      obtain ⟨i₀, hxa, hxb, hxc⟩ := hex_out
      by_cases hlt : E i₀ < c
      · obtain ⟨S, i, m, hilt, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
          step_unit_adj hk E hsum hleg hab.ne hma hmb hcop_ab i₀ hxa hxb
        have hm_lt : m < c := by
          have hsum_lt : ∑ j ∈ S, E j < (k : ℤ) * c := by
            calc ∑ j ∈ S, E j < ∑ _j ∈ S, c := by
                  apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                  intro j hj
                  rcases hSin j hj with h | h | rfl
                  · omega
                  · omega
                  · exact hlt
              _ = (k : ℤ) * c := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
          rw [← hkm_sum] at hsum_lt
          exact lt_of_mul_lt_mul_left hsum_lt (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({m, c} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hmm
            · rw [Finset.mem_singleton.mp hv]; exact hmc.trans (hkeep c (by omega) (by omega) hxc.symm)
          exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
      · have hgt : a < E i₀ := by omega
        obtain ⟨S, i, m, hilt, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
          step_unit_adj hk E hsum hleg hbc.ne hmb hmc hcop_bc i₀ hxb hxc
        have hm_gt : a < m := by
          have hsum_gt : (k : ℤ) * a < ∑ j ∈ S, E j := by
            calc (k : ℤ) * a = ∑ _j ∈ S, a := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
              _ < ∑ j ∈ S, E j := by
                  apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                  intro j hj
                  rcases hSin j hj with h | h | rfl
                  · omega
                  · omega
                  · exact hgt
          rw [← hkm_sum] at hsum_gt
          exact lt_of_mul_lt_mul_left hsum_gt (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hma.trans (hkeep a (by omega) (by omega) hxa.symm)
            · rw [Finset.mem_singleton.mp hv]; exact hmm
          exact (Finset.card_pair hm_gt.ne) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
    push Not at hex_out
    -- Subcase 3b: every entry is in `{a, b, c}`. Keep an extreme with surplus if possible;
    -- otherwise use both exact extreme multiplicities.
    have hsum_mult : mult E a + mult E b + mult E c = n := by
      have hunion : (Finset.univ.filter fun i => E i = a) ∪
          ((Finset.univ.filter fun i => E i = b) ∪ (Finset.univ.filter fun i => E i = c)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h1 : E i = a
        · exact Or.inl h1
        · by_cases h2 : E i = b
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hex_out i h1 h2))
      have hd1 : Disjoint (Finset.univ.filter fun i => E i = a)
          ((Finset.univ.filter fun i => E i = b) ∪ (Finset.univ.filter fun i => E i = c)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_union.mp h2 with h2b | h2c
        · exact hab.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2b).2)
        · exact (hab.trans hbc).ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2c).2)
      have hd2 : Disjoint (Finset.univ.filter fun i => E i = b) (Finset.univ.filter fun i => E i = c) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hbc.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_univ, Fintype.card_fin] at hcard
      unfold mult; omega
    have hmb_small : mult E b < 2 * k - 1 := hbg b ((mem_heavy (by omega)).mpr hmb)
    by_cases ha_gt : k + 1 ≤ mult E a
    · right
      obtain ⟨ia, hia⟩ := Finset.card_pos.mp (by unfold mult at ha_gt; omega : 0 < (Finset.univ.filter fun i => E i = a).card)
      have hEia : E ia = a := (Finset.mem_filter.mp hia).2
      obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, _, _, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg hbc.ne hmb hmc hcop_bc ia (by rw [hEia]; omega) (by rw [hEia]; omega)
      have hm_gt : a < m := by
        rw [hEia] at hkm
        have h1 : (i : ℤ) * (b - c) = -((i : ℤ) * (c - b)) := by ring
        have h2 : (k : ℤ) * m - (k : ℤ) * a = ((k - 1 - i : ℕ) : ℤ) * (c - a) + (i : ℤ) * (b - a) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have h3 : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - a) + (i : ℤ) * (b - a) := by
          have hge1 : (0 : ℤ) ≤ ((k - 1 - i : ℕ) : ℤ) * (c - a) := mul_nonneg (by positivity) (by omega)
          have hge2 : (0 : ℤ) ≤ (i : ℤ) * (b - a) := mul_nonneg (by positivity) (by omega)
          by_cases hi0 : i = 0
          · have hpos : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < k - 1 - i)
            have : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - a) := mul_pos hpos (by omega)
            linarith
          · have hpos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
            have : (0 : ℤ) < (i : ℤ) * (b - a) := mul_pos hpos (by omega)
            linarith
        exact lt_of_mul_lt_mul_left (by linarith only [h2, h3] : (k : ℤ) * a < (k : ℤ) * m) (by omega)
      have hma' : k ≤ mult (intAvg k E S) a := by
        have hle := intAvg_mult_ge_sub (k := k) E S a
        have hfilt : (S.filter fun j => E j = a).card ≤ 1 := by
          have hsub : (S.filter fun j => E j = a) ⊆ {ia} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hSin j hj.1 with h1 | h2 | rfl
            · omega
            · omega
            · exact Finset.mem_singleton_self _
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hma'
          · rw [Finset.mem_singleton.mp hv]; exact hmm
        exact (Finset.card_pair hm_gt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
    · by_cases hc_gt : k + 1 ≤ mult E c
      case neg =>
        exact three_exact hk E hsum hleg hab hbc (by omega) hmb (by omega) hcop_ab hex_out
      right
      obtain ⟨ic, hic⟩ := Finset.card_pos.mp (by unfold mult at hc_gt; omega : 0 < (Finset.univ.filter fun i => E i = c).card)
      have hEic : E ic = c := (Finset.mem_filter.mp hic).2
      obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, _, _, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg hab.ne hma hmb hcop_ab ic (by rw [hEic]; omega) (by rw [hEic]; omega)
      have hm_lt : m < c := by
        rw [hEic] at hkm
        have h2 : (k : ℤ) * c - (k : ℤ) * m = ((k - 1 - i : ℕ) : ℤ) * (c - b) + (i : ℤ) * (c - a) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have h3 : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - b) + (i : ℤ) * (c - a) := by
          have hge1 : (0 : ℤ) ≤ ((k - 1 - i : ℕ) : ℤ) * (c - b) := mul_nonneg (by positivity) (by omega)
          have hge2 : (0 : ℤ) ≤ (i : ℤ) * (c - a) := mul_nonneg (by positivity) (by omega)
          by_cases hi0 : i = 0
          · have hpos : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < k - 1 - i)
            have : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - b) := mul_pos hpos (by omega)
            linarith
          · have hpos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
            have : (0 : ℤ) < (i : ℤ) * (c - a) := mul_pos hpos (by omega)
            linarith
        exact lt_of_mul_lt_mul_left (by linarith only [h2, h3] : (k : ℤ) * m < (k : ℤ) * c) (by omega)
      have hmc' : k ≤ mult (intAvg k E S) c := by
        have hle := intAvg_mult_ge_sub (k := k) E S c
        have hfilt : (S.filter fun j => E j = c).card ≤ 1 := by
          have hsub : (S.filter fun j => E j = c) ⊆ {ic} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hSin j hj.1 with h1 | h2 | rfl
            · omega
            · omega
            · exact Finset.mem_singleton_self _
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({m, c} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmm
          · rw [Finset.mem_singleton.mp hv]; exact hmc'
        exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', Or.inl h2h⟩
  -- Two heavy values. An outsider either creates a fresh value, or lies
  -- on one of the two short integer rays through the heavy pair.
  obtain ⟨a,b,hab,hH⟩ := Finset.card_eq_two.mp (by omega : (heavy k E).card = 2)
  have ha : k ≤ mult E a := (mem_heavy (by omega)).mp (hH ▸ Finset.mem_insert_self _ _)
  have hb : k ≤ mult E b := (mem_heavy (by omega)).mp (hH ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have thin (m) (hma : m ≠ a) (hmb : m ≠ b) : mult E m < k := by
    by_contra! hl
    have := (mem_heavy (by omega : 0 < k)).mpr hl
    simp [hH,hma,hmb] at this
  by_cases hnon : 1 < Int.gcd (a-b) k
  · obtain ⟨F,hm,hs,hl,he,hca,hcb,hmul,_,_,hup⟩ :=
      step_nonunit hk E hsum hleg hab ha hb hnon
    have := thin _ hca hcb
    exact Or.inr ⟨F,hm,hs,hl,he,Or.inr ⟨_,hmul,by omega⟩⟩
  have hg : Int.gcd (a-b) k = 1 := by
    have : 0 < Int.gcd (a-b) k := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  change Progress k E
  by_contra hstop
  have rep (l : Fin n) : ∃ j : ℤ, E l = b + j * (a-b) ∧ -(k:ℤ) < j ∧ j ≤ k := by
    by_cases hla : E l = a
    · exact ⟨1, by omega, by omega, by omega⟩
    by_cases hlb : E l = b
    · exact ⟨0, by simp [hlb], by omega, by omega⟩
    obtain ⟨S,i,m,hik,hS,hmv,hs,hl,hen,havg,_,heq,_⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb hg l hla hlb
    by_cases hma : m = a
    · rw [hma] at heq
      exact ⟨(k:ℤ)-i,by linarith,by omega,by omega⟩
    by_cases hmb : m = b
    · rw [hmb] at heq
      exact ⟨-(i:ℤ),by linarith,by omega,by omega⟩
    exact (hstop (Or.inr ⟨_,hmv,hs,hl,hen,fresh_ready E S hS havg (thin m hma hmb)⟩)).elim
  choose w hw using rep
  obtain ⟨hgn,hd,_⟩ := sum_coeff (by omega) E hsum hleg b (a-b) hg w (fun i => (hw i).1)
  rcases le_or_gt (∑ i, w i) 0 with h | h
  · exact hstop (ray_mass hk E hsum hleg hab ha hb w (fun i => (hw i).1)
      (fun i => (hw i).2.1) h hgn (thin _ (by omega) (by omega)))
  · have hnw := Int.le_of_dvd h hd
    have hgn' : Int.gcd (b-a) n = 1 := by
      unfold Int.gcd at *; rw [show b-a = -(a-b) by ring, Int.natAbs_neg]; exact hgn
    refine hstop (ray_mass hk E hsum hleg hab.symm hb ha (fun i => 1 - w i)
      (fun i => by linarith [(hw i).1]) (fun i => by have := (hw i).2.2; omega) ?_
      hgn' (thin _ (by omega) (by omega)))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    omega

end Descent

open Finset
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open Lift

namespace Descent

variable {k n : ℕ}

private def Tight (k : ℕ) (F : Fin n → ℤ) (c : ℤ) : Prop :=
  (∀ i j, ∃ p ∈ n.primeFactors, (p:ℤ) ∣ F i - c ∧ (p:ℤ) ∣ F j - c) ∧
  ∀ P : Finset (Fin n), P.card ≤ k → Safe n.primeFactors (fun i => F i-c) P →
    (k:ℤ) ∣ ∑ i ∈ P, (F i-c) → ∑ i ∈ P, (F i-c) = 0

private def Thin (k : ℕ) (F : Fin n → ℤ) (c : ℤ) : Prop :=
  k ≤ mult F c ∧ mult F c < 2*k ∧
  (∀ b, b ≠ c → mult F b < k) ∧ n + 1 ≤ k + mult F c + n.primeFactors.card ∧
  Tight k F c

private def Live (k : ℕ) (E : Fin n → ℤ) : Prop :=
  Ready k E ∧ ¬ ∃ c, Thin k E c

private def Obstacle (k : ℕ) (E : Fin n → ℤ) (c : ℤ) : Prop :=
  ∃ (F : Fin n → ℤ) (S : Finset (Fin n)), Thin k F c ∧ Legal k n F ∧
    ∑ i, F i = 0 ∧ S.card = k ∧ (∀ i ∈ S, F i = c) ∧ (∀ i ∉ S, F i = E i) ∧
      ∃ i ∈ S, E i ≠ c

private def Stuck (k : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ F : Fin n → ℤ, Move k (fun i => (E i : ℚ)) (fun i => (F i : ℚ)) →
    ∑ i, F i = 0 → Legal k n F → energy F < energy E → Ready k F → ∃ c, Thin k F c

private lemma qok (hco : k.Coprime n) : dangerPrimes k n = n.primeFactors := by
  apply filter_true_of_mem
  intro p hp h
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  exact hpr.ne_one (Nat.dvd_one.mp (hco.gcd_eq_one ▸ Nat.dvd_gcd h hpn))

private lemma has_witness (hco : k.Coprime n) {E : Fin n → ℤ} (hl : Legal k n E)
    (c : ℤ) (p) (hp : p ∈ n.primeFactors) : ∃ i, ¬ (p:ℤ) ∣ E i - c := by
  obtain ⟨i,j,h⟩ := hl p (by rwa [qok hco])
  by_contra! h'
  exact h (by simpa using dvd_sub (h' i) (h' j))

private lemma total_mod {E : Fin n → ℤ} (hs : ∑ i, E i = 0) (b : ℤ) (p)
    (hp : p ∈ n.primeFactors) : (p:ℤ) ∣ ∑ i, (E i - b) := by
  rw [sum_sub_distrib,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
    (Nat.mem_primeFactors.mp hp).2.1) _)

private lemma fill (E : Fin n → ℤ) (b c : ℤ) (hbc : b ≠ c)
    (T : Finset (Fin n)) (ht : ∀ i ∈ T, E i ≠ b ∧ E i ≠ c)
    (z : ℕ) (hzc : z < mult E c) (hz : z + T.card ≤ k)
    (hzb : k - (z + T.card) < mult E b) :
    ∃ S : Finset (Fin n), S.card = k ∧ T ⊆ S ∧
      (∀ i ∈ S, i ∉ T → E i = b ∨ E i = c) ∧
      (∃ i ∉ S, E i = b) ∧ (∃ i ∉ S, E i = c) ∧
      (∑ i ∈ S, E i) = (k:ℤ)*b + ((∑ i ∈ T, (E i - b)) + (z:ℤ)*(c-b)) := by
  unfold mult at hzc hzb
  obtain ⟨C,hC,cc⟩ := exists_subset_card_eq hzc.le
  obtain ⟨B,hB,cb⟩ := exists_subset_card_eq hzb.le
  have ec (i) (hi : i ∈ C) := (mem_filter.mp (hC hi)).2
  have eb (i) (hi : i ∈ B) := (mem_filter.mp (hB hi)).2
  have dt : Disjoint T C := disjoint_left.mpr fun i hi hj => (ht i hi).2 (ec i hj)
  have db : Disjoint (T ∪ C) B := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    rcases mem_union.mp hi with h|h
    · exact (ht i h).1 (eb i hj)
    exact hbc ((eb i hj).symm.trans (ec i h))
  refine ⟨T ∪ C ∪ B,?_,subset_union_left.trans subset_union_left,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint db,card_union_of_disjoint dt]; omega
  · intro i hi hiT
    rcases mem_union.mp hi with h|h
    · exact Or.inr (ec i ((mem_union.mp h).resolve_left hiT))
    exact Or.inl (eb i h)
  · obtain ⟨i,hi,hiB⟩ := exists_mem_notMem_of_card_lt_card (cb.trans_lt hzb)
    have he := (mem_filter.mp hi).2
    refine ⟨i,fun h => ?_,he⟩
    rcases mem_union.mp ((mem_union.mp h).resolve_right hiB) with h|h
    · exact (ht i h).1 he
    exact hbc (he.symm.trans (ec i h))
  · obtain ⟨i,hi,hiC⟩ := exists_mem_notMem_of_card_lt_card (cc.trans_lt hzc)
    have he := (mem_filter.mp hi).2
    refine ⟨i,fun h => ?_,he⟩
    rcases mem_union.mp h with h|h
    · exact (ht i ((mem_union.mp h).resolve_right hiC)).2 he
    exact hbc ((eb i h).symm.trans he)
  · rw [sum_union db,sum_union dt,sum_congr rfl ec,sum_congr rfl eb,
      sum_sub_distrib,sum_const,sum_const,sum_const,cc,cb]
    simp only [nsmul_eq_mul,Nat.cast_sub hz,Nat.cast_add]
    ring

private lemma force (hk : 3 ≤ k) {E : Fin n → ℤ} (hs : ∑ i, E i = 0)
    (stop : Stuck k E) (S : Finset (Fin n)) (hc : S.card = k) (m : ℤ)
    (he : ∑ i ∈ S, E i = (k:ℤ)*m) (hne : ∃ i ∈ S, E i ≠ m)
    (hl : ∀ p ∈ dangerPrimes k n, ∃ i ∉ S, ∃ j ∉ S, ¬ (p:ℤ) ∣ E i - E j)
    (hm : ((univ.filter fun i => E i = m) \ S).card < k) :
    Obstacle k E m := by
  let F := intAvg k E S
  have hk0 : k ≠ 0 := by omega
  have hv : (∑ i ∈ S, E i) / (k:ℤ) = m := by rw [he,Int.mul_ediv_cancel_left _ (by omega)]
  have fi (i) (hi : i ∈ S) : F i = m := by simp [F,intAvg,hi,hv]
  have fo (i) (hi : i ∉ S) : F i = E i := by simp [F,intAvg,hi]
  have hd : (k:ℤ) ∣ ∑ i ∈ S, E i := ⟨_,he⟩
  have hf : ∑ i, F i = 0 := (intAvg_sum hk0 E S hc hd).trans hs
  have le : Legal k n F := legal_of_two_untouched E S hl
  have hm' : k ≤ mult F m := intAvg_mult_eq E S m hv.symm hc.ge
  have hu : mult F m < 2*k := by
    have sub : (univ.filter fun i => F i = m) ⊆ S ∪ ((univ.filter fun i => E i = m) \ S) := by
      intro i hi
      by_cases hx : i ∈ S
      · exact mem_union_left _ hx
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(fo _ hx).symm.trans (mem_filter.mp hi).2⟩,hx⟩)
    exact lt_of_le_of_lt ((card_le_card sub).trans (card_union_le _ _)) (by omega)
  obtain ⟨c,hc'⟩ := stop F (intAvg_move hk0 E S hc hd) hf le
    (intAvg_energy_lt hk0 E S hc hd (by rwa [hv])) (Or.inr ⟨m,hm',hu⟩)
  have em : m = c := Classical.byContradiction fun h => (hc'.2.2.1 m h).not_ge hm'
  subst c
  exact ⟨F,S,hc',le,hf,hc,fi,fo,hne⟩

private lemma near_unit (hk : 3 ≤ k) {E : Fin n → ℤ} (hs : ∑ i, E i = 0)
    (hl : Legal k n E) (stop : Stuck k E) {b c : ℤ} (hb : k ≤ mult E b)
    (hc : k < 2 * mult E c) (hbc : b ≠ c) (ob : Obstacle k E c)
    (best : ∀ x y, k ≤ mult E x → x ≠ y → Obstacle k E y → (c-b).natAbs ≤ (y-x).natAbs) :
    Int.gcd (c-b) k = 1 := by
  let g := Int.gcd (c-b) k
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  by_contra hn
  have hg2 : 2 ≤ g := by change g ≠ 1 at hn; omega
  have hd : g ∣ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (c-b) k)
  let z := k/g
  have hz : z*g = k := Nat.div_mul_cancel hd
  have hz0 : 0 < z := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hg
  have hzc : z < mult E c := by nlinarith
  obtain ⟨a,ha⟩ : (g:ℤ) ∣ c-b := Int.gcd_dvd_left (c-b) k
  have h0 : a ≠ 0 := by intro h; rw [h,mul_zero] at ha; omega
  let m := b+a
  have h1 : (m-b).natAbs < (c-b).natAbs := by
    rw [ha,Int.natAbs_mul,Int.natAbs_natCast,show m-b = a by dsimp [m]; ring]
    nlinarith [Int.natAbs_pos.mpr h0]
  have h2 : (c-m).natAbs < (c-b).natAbs := by
    have e : c-m = ((g:ℤ)-1)*a := by dsimp [m]; linarith
    rw [e,ha,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
      show ((g:ℤ)-1).natAbs = g-1 by omega]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Int.natAbs_pos.mpr h0)
  have hmc : m ≠ c := by intro e; rw [e] at h1; omega
  have hmb : b ≠ m := by dsimp [m]; omega
  have hmk : mult E m < k := lt_of_not_ge fun h => h2.not_ge (best m c h hmc ob)
  obtain ⟨S,cs,_,sub,⟨i,hi,ei⟩,⟨j,hj,ej⟩,es⟩ :=
    fill (k := k) E b c hbc ∅ (by simp) z hzc (by simp; nlinarith) (by simp; omega)
  have eq : ∑ i ∈ S, E i = (k:ℤ)*m := by
    have he : (z:ℤ)*g = (k:ℤ) := by exact_mod_cast hz
    rw [es,sum_empty,zero_add,ha,← mul_assoc,he]
    dsimp [m]
    ring
  have hne : ∃ l ∈ S, E l ≠ m := by
    obtain ⟨l,hl'⟩ := card_pos.mp (show 0 < S.card by omega)
    refine ⟨l,hl',?_⟩
    rcases sub _ hl' (notMem_empty _) with h|h <;> omega
  have legal (p) (hp : p ∈ dangerPrimes k n) : ∃ u ∉ S, ∃ v ∉ S, ¬ (p:ℤ) ∣ E u - E v := by
    have copy (l : Fin n) : ∃ t ∉ S, E t = E l := by
      by_cases ht : l ∈ S
      · rcases sub _ ht (notMem_empty _) with h|h
        · exact ⟨i,hi,ei.trans h.symm⟩
        exact ⟨j,hj,ej.trans h.symm⟩
      exact ⟨l,ht,rfl⟩
    obtain ⟨u,v,h⟩ := hl p hp
    obtain ⟨u',hu',eu⟩ := copy u
    obtain ⟨v',hv',ev⟩ := copy v
    exact ⟨u',hu',v',hv',by rwa [eu,ev]⟩
  have hf := force hk hs stop S cs m eq hne legal ((card_le_card sdiff_subset).trans_lt hmk)
  exact h1.not_ge (best b m hb hmb hf)

private lemma near {E : Fin n → ℤ} {m : ℤ}
    (h : Obstacle k E m) : n + 1 ≤ 2*k + mult E m + n.primeFactors.card := by
  obtain ⟨F,S,ht,_,_,hs,_,ho,_⟩ := h
  have sub : (univ.filter fun i => F i = m) ⊆ S ∪ (univ.filter fun i => E i = m) := by
    intro i hi
    by_cases h : i ∈ S
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(ho _ h).symm.trans (mem_filter.mp hi).2⟩)
  have le : mult F m ≤ k + mult E m :=
    ((card_le_card sub).trans (card_union_le _ _)).trans (by rw [hs]; exact le_rfl)
  have := ht.2.2.2.1
  omega

private lemma coords (hk : 3 ≤ k) (D : ℤ) (hg : Int.gcd D k = 1) (f : Fin n → ℤ) :
    ∃ r : Fin n → ℤ, (∀ i, 0 ≤ r i ∧ r i < k) ∧
      ∀ i, (k:ℤ) ∣ f i - r i*D := by
  obtain ⟨a,b,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
  refine ⟨fun i => a * f i % (k:ℤ),fun i =>
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,?_⟩
  intro i
  refine ⟨b * f i + (a * f i / (k:ℤ)) * D,?_⟩
  have he := Int.emod_add_mul_ediv (a * f i) (k:ℤ)
  dsimp only
  linear_combination -f i * h - D * he

private lemma packet_dvd {D s : ℤ} {r f : Fin n → ℤ}
    (hr : ∀ i, (k:ℤ) ∣ f i - r i*D) (T : Finset (Fin n))
    (h : (k:ℤ) ∣ (∑ i ∈ T, r i) - s) :
    (k:ℤ) ∣ (∑ i ∈ T, f i) - s*D := by
  have e := dvd_sum (s := T) (fun i _ => hr i)
  rw [sum_sub_distrib,← sum_mul] at e
  have := dvd_add e (dvd_mul_of_dvd_left h D)
  rwa [sub_mul,sub_add_sub_cancel] at this

private lemma post_ban {F : Fin n → ℤ} {c : ℤ} (ht : Tight k F c) (hk : 3 ≤ k)
    {p : ℕ} (T : Finset (Fin n)) (hs : Safe n.primeFactors (fun i => F i-c) T)
    (hd : ¬ (p:ℤ) ∣ ∑ i ∈ T, (F i-c)) (h : (k:ℤ) ∣ ∑ i ∈ T, (F i-c)) : False := by
  have h0 := Rect.all_subsets hk (fun i => F i-c) T (by
    intro P hP hc
    refine ht.2 P hc ⟨fun i hi => hs.1 i (hP hi),?_⟩
    intro q hq
    obtain ⟨j,hj,hv⟩ := hs.2 q hq
    exact ⟨j,fun a => hj (hP a),hv⟩) T Subset.rfl h
  exact hd (by rw [h0]; exact dvd_zero _)

/- A subset of untouched deviations can be completed in the old state
using z copies of c and the rest b. If the new mean is rare this gives
a live smaller state. A frequent mean is excluded by the chosen prime. -/
set_option maxHeartbeats 1000000 in
private lemma pre_ban (hk : 3 ≤ k) (hn : 3*k < n)
    {E F : Fin n → ℤ} {b c : ℤ} (hb : k ≤ mult E b) (hbc : b ≠ c)
    (hc : k - n.primeFactors.card ≤ mult E c)
    (hs : ∑ i, E i = 0) (stop : Stuck k E)
    (old : ∀ i, F i ≠ c → F i = E i)
    {p : ℕ} (hpb : (p:ℤ) ∣ b-c)
    (T : Finset (Fin n)) (safe : Safe n.primeFactors (fun i => F i-c) T)
    (hnp : ¬ (p:ℤ) ∣ ∑ i ∈ T, (F i-c))
    (focusM : ∀ m : ℤ, k - n.primeFactors.card ≤ mult E m →
      ∀ a : ℤ, (k:ℤ)*(m-c) = (∑ i ∈ T, (F i-c)) + a*(b-c) → (p:ℤ) ∣ m-c)
    (s : ℤ) (hsize : (T.card:ℤ) ≤ s) (hlo : (n.primeFactors.card:ℤ) < s) (hhi : s ≤ k)
    (hd : (k:ℤ) ∣ (∑ i ∈ T, (F i-b)) - s*(c-b)) : False := by
  let P := T.filter (fun i => F i ≠ b)
  have fi (i) (hi : i ∈ T) : F i = E i := old _ (sub_ne_zero.mp (safe.1 i hi))
  have ht (i) (hi : i ∈ P) : E i ≠ b ∧ E i ≠ c := by
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    rw [← fi i hi]
    exact ⟨h, sub_ne_zero.mp (safe.1 _ hi)⟩
  have he : (∑ i ∈ P, (E i-b)) = ∑ i ∈ T, (F i-b) := by
    rw [← sum_subset (show P ⊆ T from filter_subset _ _) (f := fun i => F i-b)
      (fun i hi h => sub_eq_zero.mpr (Classical.byContradiction
        fun he => h (mem_filter.mpr ⟨hi,he⟩)))]
    exact sum_congr rfl fun i hi => by rw [fi i (mem_filter.mp hi).1]
  have ep : P.Nonempty := by
    by_contra! h
    apply hnp
    refine dvd_sum ?_
    intro i hi
    have hh : F i = b := Classical.byContradiction fun a => by
      have h' : i ∈ P := mem_filter.mpr ⟨hi,a⟩
      simp [h] at h'
    rwa [hh]
  let z := k - s.toNat
  have ez : (z:ℤ) = k - s := by omega
  have cp := card_le_card (show P ⊆ T from filter_subset _ _)
  have cp' := card_pos.mpr ep
  obtain ⟨S,cs,hP,sub,⟨u,hu,eu⟩,⟨v,hv,ev⟩,es⟩ :=
    fill (k := k) E b c hbc P ht z (by omega) (by omega) (by omega)
  rw [he,ez] at es
  obtain ⟨w,hw⟩ := hd
  let m := b+w+c-b
  have eq : ∑ i ∈ S, E i = (k:ℤ)*m := by dsimp [m]; linear_combination es + hw
  have em : (k:ℤ)*(m-c) = (∑ i ∈ T, (F i-c)) + (s-T.card)*(b-c) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hw ⊢
    dsimp [m]
    linear_combination -hw
  have hnm : ¬ (p:ℤ) ∣ m-c := by
    intro h
    apply hnp
    have dh := dvd_mul_of_dvd_right h (k:ℤ)
    rw [em] at dh
    exact (dvd_add_left (dvd_mul_of_dvd_right hpb _)).mp dh
  have light : mult E m < k - n.primeFactors.card :=
    lt_of_not_ge fun h => hnm (focusM m h _ em)
  have hnc : ∃ i ∈ S, E i ≠ m := by
    by_contra! h
    have sub' : S ⊆ univ.filter fun i => E i = m := fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩
    have hlt : k ≤ mult E m := cs.ge.trans (card_le_card sub')
    omega
  have legal (q) (hq : q ∈ dangerPrimes k n) : ∃ x ∉ S, ∃ y ∉ S, ¬ (q:ℤ) ∣ E x-E y := by
    by_cases hq' : (q:ℤ) ∣ b-c
    · obtain ⟨j,hj,hv'⟩ := safe.2 q (mem_filter.mp hq).1
      have hj' : F j ≠ c := fun a => hv' (by dsimp only; rw [a,sub_self]; exact dvd_zero _)
      have ej := old j hj'
      change ¬ (q:ℤ) ∣ F j-c at hv'
      rw [ej] at hv' hj'
      refine ⟨j,?_,v,hv,by rwa [ev]⟩
      intro h
      rcases sub _ h (fun a => hj (mem_filter.mp a).1) with e|e
      · exact hv' (by rwa [e])
      exact hj' e
    exact ⟨u,hu,v,hv,by rwa [eu,ev]⟩
  have hf := force hk hs stop S cs m eq hnc legal
    ((card_le_card sdiff_subset).trans_lt (show mult E m < k by omega))
  have := near hf
  omega

set_option maxHeartbeats 1600000 in
private theorem no_obstacle (hk : 3 ≤ k) (hco : k.Coprime n)
    (hk' : 6*n.primeFactors.card ≤ k) (hn : 3*k < n)
    {E : Fin n → ℤ} (hs : ∑ i, E i = 0) (hl : Legal k n E)
    (stop : Stuck k E) (b₀ c₀ : ℤ) (hb₀ : k ≤ mult E b₀) (hne : b₀ ≠ c₀)
    (ho : Obstacle k E c₀) : False := by
  classical
  let R := fun t : ℕ => ∃ b c, k ≤ mult E b ∧ b ≠ c ∧ Obstacle k E c ∧ (c-b).natAbs = t
  have hex : ∃ t, R t := ⟨_,b₀,c₀,hb₀,hne,ho,rfl⟩
  obtain ⟨b,c,hb,hbc,ob,hdist⟩ := Nat.find_spec hex
  have best (x y) (h : k ≤ mult E x) (hxy : x ≠ y) (hy : Obstacle k E y) :
      (c-b).natAbs ≤ (y-x).natAbs := hdist.le.trans (Nat.find_min' hex ⟨x,y,h,hxy,hy,rfl⟩)
  obtain ⟨F,S,hf,hfl,hfs,cs,fi,fo,hw⟩ := ob
  obtain ⟨hfmin,hm,hfo,hd,sep⟩ := hf
  have sub : (univ.filter fun i => F i = c) ⊆ S ∪ (univ.filter fun i => E i = c) := by
    intro i hi
    by_cases h : i ∈ S
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(fo _ h).symm.trans (mem_filter.mp hi).2⟩)
  have le : mult F c ≤ k + mult E c :=
    ((card_le_card sub).trans (card_union_le _ _)).trans (by rw [cs]; exact le_rfl)
  have hg := near_unit hk hs hl stop hb (by omega) hbc
    ⟨F,S,⟨hfmin,hm,hfo,hd,sep⟩,hfl,hfs,cs,fi,fo,hw⟩ best
  have hit : ∃ i, F i = b := by
    by_contra! h
    have sb : (univ.filter fun i => E i = b) ⊆ S := by
      intro i hi
      by_contra he
      exact h i (by rw [fo i he,(mem_filter.mp hi).2])
    have eq := eq_of_subset_of_card_le sb (cs.le.trans hb)
    have hc : ∀ i ∈ S, E i = b := fun i hi => (mem_filter.mp (eq.ge hi)).2
    have e : (∑ i ∈ S, F i) = ∑ i ∈ S, E i := by
      have hv : ∑ i ∈ Sᶜ, F i = ∑ i ∈ Sᶜ, E i :=
        sum_congr rfl fun i hi => fo _ (mem_compl.mp hi)
      rw [← sum_add_sum_compl S] at hs hfs
      omega
    rw [sum_congr rfl fi,sum_congr rfl hc,sum_const,sum_const,cs,nsmul_eq_mul,nsmul_eq_mul] at e
    exact hbc (mul_left_cancel₀ (by omega : (k:ℤ) ≠ 0) e.symm)
  let Q := n.primeFactors
  let d := Q.card
  have hQ : 3 ≤ d := by change 3 ≤ n.primeFactors.card; omega
  have hk6 : 6*d ≤ k := hk'
  have hc : k-d ≤ mult E c := by change k-n.primeFactors.card ≤ _; omega
  have cope (p) (hp : p ∈ Q) : IsCoprime (p:ℤ) k := by
    have hh : p.Coprime k := hco.symm.coprime_dvd_left (Nat.mem_primeFactors.mp hp).2.1
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hh.gcd_eq_one
  obtain ⟨p,hp,hpb,hh⟩ := focus hk6 hQ (by change n < 3*k+n.primeFactors.card; omega)
    E F S b c hbc hb hc fi fo hit cs Q cope sep.1
  have hleg := has_witness hco hfl c
  have htot := total_mod hfs c
  obtain ⟨i,hi⟩ := hleg p hp
  have hic : F i ≠ c := fun h => hi (by rw [h,sub_self]; exact dvd_zero _)
  have hib : F i ≠ b := fun h => hi (by rwa [h])
  have old (j) (hj : F j ≠ c) : F j = E j := fo j fun h => hj (fi _ h)
  obtain ⟨r,hr,hcon⟩ := coords hk (c-b) hg (fun j => F j-b)
  rcases hh with hall | ⟨hbf,hsp⟩
  · have hU : k ≤ (univ.filter fun j => F j ≠ c).card := by
      have hsum : mult F c + (univ.filter fun j => F j ≠ c).card = n := by
        simpa only [mult,card_univ,Fintype.card_fin] using
          (card_filter_add_card_filter_not (s := univ) (fun j => F j = c))
      omega
    obtain ⟨W,hiW,hw,hW,sW⟩ := pool hk6 Q rfl F c hU htot hleg i hic
    refine drift (p := p) hQ hk6 (fun j => F j-c) r W hw ⟨i,hiW,hi⟩ (fun j _ => hr j) ?_
    intro T hT hpT s hres hcase
    have safe : Safe Q (fun j => F j-c) T := by
      refine ⟨fun j hj => sub_ne_zero.mpr (hW _ (hT hj)),?_⟩
      intro q hq
      obtain ⟨y,hy,he⟩ := sW q hq
      exact ⟨y,fun h => hy (hT h),he⟩
    have he := packet_dvd hcon T hres
    rcases hcase with heq | ⟨hlt,hlo,hhi⟩
    · apply post_ban sep hk T safe hpT
      rw [heq] at he
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at he ⊢
      convert he using 1
      ring
    exact pre_ban hk hn hb hbc hc hs stop old hpb T safe hpT
      (fun m hm _ _ => hall m hm) s hlt hlo hhi he
  · have hw := other Q F c htot hleg i
    have safe : Safe Q (fun j => F j-c) {i} := by
      refine ⟨by simpa using sub_ne_zero.mpr hic,?_⟩
      intro q hq
      obtain ⟨y,hy,he⟩ := hw q hq
      exact ⟨y,by simpa only [mem_singleton] using hy,he⟩
    have e := hcon i
    have bound : 0 < r i ∧ r i ≤ d := by
      obtain ⟨hlo,hhi⟩ := hr i
      by_contra hh'
      let s : ℤ := if r i = 0 then k else r i
      have he : (k:ℤ) ∣ (F i-b) - s*(c-b) := by
        unfold s
        split
        next hz =>
          rw [hz,zero_mul,sub_zero] at e
          exact dvd_sub e (dvd_mul_right _ _)
        exact e
      refine pre_ban hk hn hb hbc hc hs stop old hpb {i} safe
        (by simpa only [sum_singleton] using hi) ?_ s ?_ ?_ ?_ ?_
      · intro m hml a h
        rw [sum_singleton] at h
        exact hsp i m hml a h
      · rw [card_singleton]; unfold s; split <;> omega
      · change (d:ℤ) < s; unfold s; split <;> omega
      · unfold s; split <;> omega
      · rw [sum_singleton]; exact he
    obtain ⟨T,hit,hbg,_,hpool,ct⟩ := refill hk6 Q rfl F b c hbf i hib hw
      (r i).toNat (by omega) (by omega)
    have ht : Safe Q (fun j => F j-c) T := by
      refine ⟨?_,hpool⟩
      intro j hj
      by_cases h : j = i
      · subst j; exact sub_ne_zero.mpr hic
      exact sub_ne_zero.mpr ((hbg j hj h).symm ▸ hbc)
    have es : ∑ j ∈ T, (F j-c) = F i-b - r i*(c-b) := by
      have ee : ∑ j ∈ T, (F j-b) = F i-b := by
        rw [← add_sum_erase T (fun j => F j-b) hit]
        rw [sum_eq_zero (fun j hj => sub_eq_zero.mpr (hbg j (mem_of_mem_erase hj)
          (mem_erase.mp hj).1)), add_zero]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,ct,Int.toNat_of_nonneg bound.1.le] at ee ⊢
      linarith
    refine post_ban sep hk (p := p) T ht ?_ (by rw [es]; exact e)
    intro h
    rw [es] at h
    have gcdv : (p:ℤ) ∣ c-b := by rwa [← neg_sub,dvd_neg]
    have dh := dvd_add h (dvd_mul_of_dvd_right gcdv (r i))
    rw [sub_add_cancel] at dh
    exact hi (by simpa using dvd_add dh hpb)

private lemma rigid (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (hk' : 6*n.primeFactors.card ≤ k)
    {E : Fin n → ℤ} (hs : ∑ i, E i = 0) (hl : Legal k n E)
    (stop : Stuck k E) (b : ℤ) (hb : k ≤ mult E b)
    (ho : ∀ c, c ≠ b → mult E c < k)
    (P : Finset (Fin n)) (hc : P.card ≤ k)
    (safe : Safe n.primeFactors (fun i => E i-b) P)
    (hd : (k:ℤ) ∣ ∑ i ∈ P, (E i-b)) : ∑ i ∈ P, (E i-b) = 0 := by
  by_contra hbad
  obtain ⟨d, hd⟩ := hd
  have hd0 : d ≠ 0 := by intro h; rw [h,mul_zero] at hd; contradiction
  have hp : 0 < P.card := card_pos.mpr (nonempty_of_ne_empty (by
    intro h; rw [h,sum_empty] at hbad; contradiction))
  let B := univ.filter fun i => E i = b
  have cb : k ≤ B.card := hb
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (show k-P.card ≤ B.card by omega)
  have htB (i) (hi : i ∈ T) : E i = b := (mem_filter.mp (ht hi)).2
  have hpB (i) (hi : i ∈ P) : E i ≠ b := sub_ne_zero.mp (safe.1 i hi)
  have dis : Disjoint P T := disjoint_left.mpr fun i hi hj => hpB i hi (htB i hj)
  let S := P ∪ T
  have cs : S.card = k := by rw [card_union_of_disjoint dis,ct]; omega
  have eq : ∑ i ∈ S, E i = (k:ℤ)*(b+d) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
    rw [sum_union dis,sum_congr (show T = T from rfl) htB,sum_const,ct,nsmul_eq_mul,
      Nat.cast_sub hc]
    linarith
  obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card (by omega : T.card < B.card)
  have eu : E u = b := (mem_filter.mp hu).2
  have us : u ∉ S := fun h => hu' ((mem_union.mp h).resolve_left (fun h => hpB _ h eu))
  have hm := ho (b+d) (by omega)
  have hnc : ∃ i ∈ S, E i ≠ b+d := by
    by_contra! h
    have hsub : S ⊆ univ.filter fun i => E i = b+d :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩
    exact hm.not_ge (cs.ge.trans (card_le_card hsub))
  refine no_obstacle hk hco hk' hn hs hl stop b (b+d) hb (by omega)
    (force hk hs stop S cs _ eq hnc ?_ ((card_le_card sdiff_subset).trans_lt hm))
  intro p hq
  obtain ⟨j,hj,hv⟩ := safe.2 p (by rwa [← qok hco])
  have hjt : j ∉ T := by intro hj; apply hv; dsimp only; rw [htB j hj,sub_self]; exact dvd_zero _
  exact ⟨j,by simp [S,hj,hjt],u,us,by rwa [eu]⟩

private lemma two_values (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (hk' : 6*n.primeFactors.card ≤ k)
    {E : Fin n → ℤ} (hs : ∑ i, E i = 0) (hl : Legal k n E)
    (stop : Stuck k E) (h2 : 2 ≤ (heavy k E).card) :
    Mixable k (fun i => (E i : ℚ)) := by
  rcases descent_step hk (by omega) E hs hl h2 with h|⟨F,m,s,l,e,r⟩
  · exact h
  obtain ⟨c,hc⟩ := stop F m s l e r
  obtain ⟨b,hb,hbc⟩ := exists_mem_ne (by omega : 1 < (heavy k E).card) c
  exfalso
  refine no_obstacle hk hco hk' hn hs hl stop b c ((mem_heavy (by omega)).mp hb) hbc ?_
  obtain ⟨S,hS,hm⟩ := m
  have fi (i) (hi : i ∈ S) : F i = c := by
    by_contra hne
    have hu : S ⊆ univ.filter fun j => F j = F i := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have eq := congrFun hm j
      have eq' := congrFun hm i
      simp only [hi,hj,↓reduceIte] at eq eq'
      exact_mod_cast eq.trans eq'.symm
    exact (hc.2.2.1 _ hne).not_ge (hS.ge.trans (card_le_card hu))
  have fo (i) (hi : i ∉ S) : F i = E i := by
    have := congrFun hm i
    simp only [hi,↓reduceIte] at this
    exact_mod_cast this
  refine ⟨F,S,hc,l,s,hS,fi,fo,?_⟩
  by_contra! hh
  have eq : F = E := by
    funext i
    by_cases hi : i ∈ S
    · exact (fi i hi).trans (hh i hi).symm
    exact fo i hi
  exact e.ne (congrArg energy eq)

private lemma start_two (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (hk' : 2*n.primeFactors.card + 2 ≤ k)
    {E : Fin n → ℤ} (hs : ∑ i, E i = 0) (hl : Legal k n E)
    {b : ℤ} (hb : Thin k E b)
    (run : ∀ G : Fin n → ℤ, ∑ i, G i = 0 → Legal k n G → Live k G →
      Mixable k (fun i => (G i : ℚ))) : Mixable k (fun i => (E i : ℚ)) := by
  obtain ⟨_,hu,_,hc,_⟩ := hb
  obtain ⟨S,cs,he,hbS,hout⟩ := pick hk' hn E b (by change 2*k-_ ≤ mult E b; omega)
    hu n.primeFactors le_rfl (has_witness hco hl b)
  let G := fun i => (k:ℤ)*E i
  let F := intAvg k G S
  let m := ∑ i ∈ S, E i
  have hd : ∑ i ∈ S, G i = (k:ℤ)*m := (mul_sum S E (k:ℤ)).symm
  have hd' : (k:ℤ) ∣ ∑ i ∈ S, G i := ⟨m,hd⟩
  have hm : (∑ i ∈ S, G i)/(k:ℤ) = m := by rw [hd,Int.mul_ediv_cancel_left _ (by omega)]
  have hmf : k ≤ mult F m := intAvg_mult_eq G S _ hm.symm cs.ge
  have hbf : k ≤ mult F ((k:ℤ)*b) := by
    refine hbS.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_univ _,by simp [F,intAvg,hi',G,(mem_filter.mp hi).2]⟩
  have hv : Live k F := by
    constructor
    · left
      have sub : ({m,(k:ℤ)*b} : Finset ℤ) ⊆ heavy k F := by
        intro a ha
        rw [mem_heavy (by omega)]
        rcases mem_insert.mp ha with rfl|ha
        · exact hmf
        rw [mem_singleton.mp ha]; exact hbf
      exact (card_pair he).symm.le.trans (card_le_card sub)
    · rintro ⟨c,_,_,ho,_⟩
      have eq : m = c := Classical.byContradiction fun h => (ho m h).not_ge hmf
      exact (ho _ (show (k:ℤ)*b ≠ c from eq ▸ he.symm)).not_ge hbf
  have hleg : Legal k n F := by
    obtain ⟨u,hu⟩ := card_pos.mp ((show 0 < k by omega).trans_le hbS)
    have eu := (mem_filter.mp (mem_sdiff.mp hu).1).2
    refine legal_of_two_untouched G S ?_
    intro p hp
    obtain ⟨hp,hpk⟩ := mem_filter.mp hp
    obtain ⟨i,hi,nd⟩ := hout p hp
    refine ⟨i,hi,u,(mem_sdiff.mp hu).2,?_⟩
    unfold G
    rw [eu,← mul_sub]
    have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp (Nat.mem_primeFactors.mp hp).1
    exact fun a => (pr.dvd_or_dvd a).elim (fun d => hpk (Int.natCast_dvd_natCast.mp d)) nd
  have hf : ∑ i, F i = 0 := by
    rw [intAvg_sum (by omega) G S cs hd']
    unfold G
    rw [← mul_sum,hs,mul_zero]
  obtain ⟨y,hy,hc'⟩ := run F hf hleg hv
  have hG : Mixable k (fun i => (G i : ℚ)) :=
    ⟨y,.head (intAvg_move (by omega) G S cs hd') hy,hc'⟩
  apply mixable_of_affine (by omega) (k:ℚ) 0 _ _ (by exact_mod_cast (show k ≠ 0 by omega))
  simpa [G] using hG

set_option maxHeartbeats 800000 in
private theorem run_live (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (hk' : 6*n.primeFactors.card ≤ k) :
    ∀ E : Fin n → ℤ, ∑ i, E i = 0 → Legal k n E → Live k E →
      Mixable k (fun i => (E i : ℚ)) := by
  classical
  suffices aux : ∀ a : ℕ, ∀ E : Fin n → ℤ, energy E ≤ a → ∑ i, E i = 0 →
      Legal k n E → Live k E → Mixable k (fun i => (E i : ℚ)) from fun E => aux _ E le_rfl
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro E he hs hl hv
    by_contra hnm
    have stop : Stuck k E := by
      intro F hm hf hf' hlt hr
      by_contra bad
      obtain ⟨y,hy,hy'⟩ := ih _ (hlt.trans_le he) F le_rfl hf hf' ⟨hr,bad⟩
      exact hnm ⟨_,.head hm hy,hy'⟩
    by_cases h2 : 2 ≤ (heavy k E).card
    · exact hnm (two_values hk hn hco (by omega) hs hl stop h2)
    obtain ⟨b,hb,hu⟩ := hv.1.resolve_left h2
    have ho (c) (h : c ≠ b) : mult E c < k := by
      by_contra! hc
      have sub : ({c,b} : Finset ℤ) ⊆ heavy k E := by
        intro m hm
        rw [mem_heavy (by omega)]
        rcases mem_insert.mp hm with rfl|hm
        · exact hc
        rw [mem_singleton.mp hm]; exact hb
      exact h2 (by simpa [card_pair h] using card_le_card sub)
    let Q := n.primeFactors
    let f := fun i => E i-b
    have hz := rigid hk hn hco (by omega) hs hl stop b hb ho
    have hsmall (W : Finset (Fin n)) (hW : Safe Q f W) : W.card < k := by
      by_contra! hc
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      exact hnm (large_safe hk hn hco E b hs
        (fun p h np => hl p (mem_filter.mpr ⟨h,np⟩)) Q
        (fun _ hq => (Nat.mem_primeFactors.mp hq).2.1)
        ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩⟩ hz W hW hc)
    let U := univ.filter fun i => E i ≠ b
    have hcard : mult E b + U.card = n := by
      simpa only [mult,U,card_univ,Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := univ) (fun i => E i = b))
    have hleg := has_witness hco hl b
    have hbnd (R : Finset (Fin n)) :
        U.card + 1 ≤ k + R.card + (Q.filter fun p : ℕ => ∀ i ∈ R, (p:ℤ) ∣ f i).card := by
      simpa only [f,sub_ne_zero,U] using deficiency f Q hleg hsmall R
    have hc : U.card + 1 ≤ k + Q.card := by simpa using hbnd ∅
    have miss (i j) : ∃ p ∈ Q, (p:ℤ) ∣ E i-b ∧ (p:ℤ) ∣ E j-b := by
      by_contra! h
      have emp : (Q.filter fun p : ℕ => ∀ l ∈ ({i,j} : Finset (Fin n)), (p:ℤ) ∣ f l) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp hh
        exact h p hp (hh i (mem_insert_self _ _)) (hh j (mem_insert_of_mem (mem_singleton_self _)))
      have he := hbnd {i,j}
      rw [emp,card_empty] at he
      have hb2 := card_insert_le i ({j} : Finset (Fin n))
      rw [card_singleton] at hb2
      omega
    exact hv.2 ⟨b,hb,hu,ho,by change n+1 ≤ k + mult E b + Q.card; omega,miss,hz⟩

private theorem from_ready (hk : 3 ≤ k) (hn : 3*k < n) (hco : k.Coprime n)
    (hsz : 6*n.primeFactors.card ≤ k)
    (E : Fin n → ℤ) (b : ℤ) (hs : ∑ i, E i = 0) (hl : Legal k n E)
    (hb : k ≤ mult E b) (hu : mult E b < 2*k) :
    Mixable k (fun i => (E i : ℚ)) := by
  have run := run_live hk hn hco hsz
  by_cases bad : ∃ c, Thin k E c
  · obtain ⟨c,hc⟩ := bad
    have h := hc.2.2.2.1
    have h' := hc.2.1
    exact start_two hk hn hco (by omega) hs hl hc run
  exact run E hs hl ⟨Or.inr ⟨b,hb,hu⟩,bad⟩

end Descent

end AveragingLift

open Finset

open AveragingLift AveragingLift.Lift AveragingLift.Descent

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro k n hk hn hn4 hco E b hs hl hb hbt _ _ hz
  let Q := n.primeFactors
  let f := fun i => E i - b
  have hnq (p : ℕ) (hp : p ∈ Q) : ¬ p ∣ k := by
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    intro hpk
    exact hpr.ne_one (Nat.dvd_one.mp (hco.gcd_eq_one ▸ Nat.dvd_gcd hpk hpn))
  have hleg (p : ℕ) (hp : p ∈ Q) : ∃ i, ¬ (p:ℤ) ∣ f i := by
    obtain ⟨i,j,h⟩ := hl p hp (hnq p hp)
    by_contra! h'
    exact h (by simpa [f] using dvd_sub (h' i) (h' j))
  have hz' (P : Finset (Fin n)) (hc : P.card ≤ k) (hp : Safe Q f P) :
      (k:ℤ) ∣ ∑ i ∈ P, f i → ∑ i ∈ P, f i = 0 := by
    refine hz P hc (fun i hi => sub_ne_zero.mp (hp.1 i hi)) (fun p h _ => hp.2 p h)
  by_cases h : ∃ V : Finset (Fin n), Safe Q f V ∧ k ≤ V.card
  · obtain ⟨V,hv,hc⟩ := h
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact large_safe hk hn hco E b hs hl Q (fun _ hq => (Nat.mem_primeFactors.mp hq).2.1)
      ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩⟩ hz' V hv hc
  push Not at h
  let U := univ.filter fun i => E i ≠ b
  have hcard : (univ.filter fun i => E i = b).card + U.card = n := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := univ) (fun i => E i = b))
  have hbnd (R : Finset (Fin n)) :
      U.card + 1 ≤ k + R.card + (Q.filter fun p : ℕ => ∀ i ∈ R, (p:ℤ) ∣ f i).card := by
    simpa only [f,sub_ne_zero,U] using deficiency f Q hleg h R
  have hc : U.card + 1 ≤ k + Q.card := by simpa using hbnd ∅
  have hd : n + 1 < 3*k + n.primeFactors.card := by change n+1 < 3*k + Q.card; omega
  obtain ⟨h23,h303⟩ := bounds hk hn hco hd
  have hsz : 6*n.primeFactors.card ≤ k := by
    by_cases h5 : 5 ≤ n.primeFactors.card
    · have hp := primes_five _ h5 (fun p h => (Nat.mem_primeFactors.mp h).1)
      have := hp.trans (Nat.le_of_dvd (show 0 < n by omega) (Nat.prod_primeFactors_dvd n))
      omega
    by_cases h4 : 4 ≤ n.primeFactors.card
    · have := h303 h4
      omega
    omega
  exact from_ready hk hn hco hsz E b hs
    (fun p hp => hl p (mem_filter.mp hp).1 (mem_filter.mp hp).2) hb hbt
