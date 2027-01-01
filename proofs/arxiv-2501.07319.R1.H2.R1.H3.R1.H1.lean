import OMAReductions.R_arxiv_2501_07319_R1_H2_R1_H3_R1
-- Credit: @Qwert-ly

/-!
We compute the threshold recursively. A connected block contributes its order,
less one if bipartite (including singletons). Separated sums add thresholds.
Packings are built one edge at a time, with multiplicities implicit in the
construction. This lets us split witnesses without choosing an ordering.
-/

open OMA.S_arxiv_2501_07319 OMA.R_arxiv_2501_07319_R1_H2_R1_H3_R1
open Finset MvPolynomial
open Finsupp (single)
open scoped Classical

namespace PackingThreshold
noncomputable section

variable {n i j k l r s : ℕ} {K : Type} [Field K] {G : SimpleGraph (Fin n)}
  {a b d : Exponent n} {x y p : Fin n} {A B C D S T U : Support n}

private abbrev pt (x : Fin n) : Exponent n := single x 1
private def units (S : Support n) : Exponent n := ∑ x ∈ S, pt x

private lemma units_at (S : Support n) (x : Fin n) :
    units S x = if x ∈ S then 1 else 0 := by
  simp [units, pt, Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma units_mono (h : S ⊆ T) : units S ≤ units T := by
  intro x
  simp only [units_at]
  split_ifs <;> grind

private abbrev On (a : Exponent n) (S : Support n) := a.support ⊆ S

private lemma off (h : On a S) (hx : x ∉ S) : a x = 0 :=
  Classical.byContradiction fun ne => hx (h (Finsupp.mem_support_iff.mpr ne))

private lemma on_add (ha : On a S) (hb : On b S) : On (a+b) S := by
  unfold On
  rw [Finsupp.support_add_eq_union]
  exact union_subset ha hb

private lemma on_pt (hx : x ∈ S) : On (pt x) S := by
  simpa [On, pt] using hx

private lemma on_zero (S : Support n) : On 0 S := by simp [On]

private inductive Pack (G : SimpleGraph (Fin n)) : ℕ → Exponent n → Prop
  | nil : Pack G 0 0
  | step {k : ℕ} {a : Exponent n} {x y : Fin n} : Pack G k a → G.Adj x y →
      Pack G (k+1) (a + pt x + pt y)

private lemma pack_deg (h : Pack G k a) : a.degree = 2*k := by
  induction h with
  | nil => simp
  | step _ _ ih =>
    simp [pt, ih]
    omega

private lemma pack_add (h : Pack G k a) (g : Pack G l b) : Pack G (k+l) (a+b) := by
  induction g with
  | nil => simpa using h
  | @step _ b x y _ e ih =>
    rw [← add_assoc a (b + pt x) (pt y), ← add_assoc a b (pt x)]
    exact Pack.step ih e

private lemma edge_monomial (a : Exponent n) (x y : Fin n) :
    monomial (a + pt x + pt y) (1 : K) = monomial a 1 * (X x * X y) := by
  unfold pt
  rw [monomial_add_single, monomial_add_single, pow_one, pow_one, mul_assoc]

private lemma pack_span (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ) :
    edgeIdeal K G ^ k = Ideal.span ((fun a => monomial a (1 : K)) ''
      {a : Exponent n | Pack G k a}) := by
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, eq_comm, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, Pack.nil, by simp⟩
  | succ k ih =>
    rw [pow_succ, ih, edgeIdeal, Ideal.span_mul_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨x, y, e, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨a + pt x + pt y, Pack.step ha e, edge_monomial a x y⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change Pack G (k+1) a at ha
      cases ha with
      | step h e =>
        exact Ideal.subset_span ⟨_, ⟨_, h, rfl⟩, _, ⟨_, _, e, rfl⟩,
          (edge_monomial _ _ _).symm⟩

private def Fit (G : SimpleGraph (Fin n)) (a : Exponent n) (T : Support n) (k : ℕ) :=
  ∃ b, Pack G k b ∧ b + units T ≤ a

private lemma fit_sub (h : Fit G a T k) : T ⊆ a.support := by
  obtain ⟨b,_,le⟩ := h
  intro x hx
  have := le x
  simp only [Finsupp.add_apply, units_at, if_pos hx] at this
  exact Finsupp.mem_support_iff.mpr (by omega)

private lemma face_iff (K : Type) [Field K] :
    KoszulFace (edgeIdeal K G ^ k) a T ↔ Fit G a T k := by
  constructor
  · intro h
    have hm := h.2
    rw [pack_span, mem_ideal_span_monomial_image] at hm
    obtain ⟨b, hb, le⟩ := hm (a - units T) (by simp [units, pt, support_monomial])
    exact ⟨b, hb, (add_le_add le le_rfl).trans
      (tsub_add_cancel_of_le (units_le (face_sub h))).le⟩
  · intro h
    refine ⟨fun _ hx => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (fit_sub h hx)),?_⟩
    obtain ⟨b, hb, le⟩ := h
    rw [pack_span, mem_ideal_span_monomial_image]
    simp only [support_monomial, one_ne_zero, if_false, mem_singleton, forall_eq]
    refine ⟨b, hb, ?_⟩
    change b ≤ a - units T
    intro x
    have := le x
    simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢
    omega

private lemma fit_down (h : Fit G a T k) (hs : S ⊆ T) : Fit G a S k := by
  obtain ⟨b, hb, le⟩ := h
  exact ⟨b, hb, (add_le_add le_rfl (units_mono hs)).trans le⟩

private lemma fit_deg (h : Fit G a T k) : 2*k + T.card ≤ a.degree := by
  obtain ⟨b, hb, le⟩ := h
  have hd : (b + units T).degree ≤ a.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact sum_le_sum fun x _ => le x
  rwa [map_add, pack_deg hb, show (units T).degree = T.card from units_deg T] at hd

private lemma pack_trim (h : Pack G k a) (hl : l ≤ k) :
    ∃ b, Pack G l b ∧ b ≤ a := by
  induction h with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hl
    exact ⟨0, Pack.nil, le_rfl⟩
  | @step _ b x y g e ih =>
    rcases hl.eq_or_lt with rfl | lt
    · exact ⟨b + pt x + pt y, Pack.step g e, le_rfl⟩
    · obtain ⟨c, hc, le⟩ := ih (Nat.le_of_lt_succ lt)
      refine ⟨c, hc, ?_⟩
      intro p
      have := le p
      simp only [Finsupp.add_apply]
      omega

private lemma fit_lower (h : Fit G a T k) (hl : l ≤ k) : Fit G a T l := by
  obtain ⟨b, hb, le⟩ := h
  obtain ⟨c, hc, sub⟩ := pack_trim hb hl
  exact ⟨c, hc, (add_le_add sub le_rfl).trans le⟩

private lemma fit_add (h : Fit G a S k) (g : Fit G b T l) :
    Fit G (a+b) (S ∪ T) (k+l) := by
  obtain ⟨c, hc, lc⟩ := h
  obtain ⟨d, hd, ld⟩ := g
  refine ⟨c+d, pack_add hc hd, ?_⟩
  intro x
  have h₁ := lc x
  have h₂ := ld x
  simp only [Finsupp.add_apply, units_at, mem_union] at h₁ h₂ ⊢
  split_ifs at h₁ h₂ ⊢ <;> grind

private lemma fit_empty (a : Exponent n) (G : SimpleGraph (Fin n)) : Fit G a ∅ 0 :=
  ⟨0, Pack.nil, by
    rw [units, sum_empty, add_zero]
    exact fun _ => Nat.zero_le _⟩

private def Sep (G : SimpleGraph (Fin n)) (A B : Support n) :=
  Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y

private lemma sep_symm (h : Sep G A B) : Sep G B A :=
  ⟨h.1.symm, fun x hx y hy e => h.2 y hy x hx e.symm⟩

private lemma sep_sub (h : Sep G A B) (u : S ⊆ A) (v : T ⊆ B) : Sep G S T :=
  ⟨Disjoint.mono u v h.1, fun x hx y hy => h.2 x (u hx) y (v hy)⟩

private lemma pack_split (h : Sep G A B) (g : Pack G k d) (hd : On d (A ∪ B)) :
    ∃ i j a b, i+j = k ∧ a+b = d ∧ Pack G i a ∧ Pack G j b ∧ On a A ∧ On b B := by
  induction g with
  | nil => exact ⟨0, 0, 0, 0, rfl, add_zero _, .nil, .nil, on_zero _, on_zero _⟩
  | @step k d x y _ e ih =>
    simp only [On, Finsupp.support_add_eq_union, pt, Finsupp.support_single _ one_ne_zero,
      union_subset_iff, singleton_subset_iff] at hd
    obtain ⟨⟨hd, hx⟩, hy⟩ := hd
    obtain ⟨i, j, a, b, rfl, rfl, u, v, ha, hb⟩ := ih hd
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact ⟨i+1, j, a + pt x + pt y, b, by omega, by ac_rfl, .step u e, v,
        on_add (on_add ha (on_pt hx)) (on_pt hy), hb⟩
    · exact (h.2 x hx y hy e).elim
    · exact (h.2 y hy x hx e.symm).elim
    · exact ⟨i, j+1, a, b + pt x + pt y, by omega, by ac_rfl, u, .step v e,
        ha, on_add (on_add hb (on_pt hx)) (on_pt hy)⟩

private lemma fit_split (h : Sep G A B) (ha : On a A) (hb : On b B)
    (g : Fit G (a+b) T k) :
    ∃ i j, i+j = k ∧ Fit G a (T ∩ A) i ∧ Fit G b (T ∩ B) j := by
  obtain ⟨d, hd, le⟩ := g
  have sub : On d (A ∪ B) := by
    apply (Finsupp.support_mono (show d ≤ a+b from le_trans le_self_add le)).trans
    rw [Finsupp.support_add_eq_union]
    exact union_subset_union ha hb
  obtain ⟨i, j, c, f, eq, rfl, hc, hf, sc, sf⟩ := pack_split h hd sub
  refine ⟨i, j, eq, ⟨c, hc, ?_⟩, f, hf, ?_⟩
  · intro x
    have := le x
    simp only [Finsupp.add_apply, units_at, mem_inter] at this ⊢
    by_cases hx : x ∈ A
    · rw [off hb (disjoint_left.mp h.1 hx)] at this
      simpa [hx] using (show c x + (if x ∈ T then 1 else 0) ≤ a x by omega)
    · simp [hx, off sc hx]
  · intro x
    have := le x
    simp only [Finsupp.add_apply, units_at, mem_inter] at this ⊢
    by_cases hx : x ∈ B
    · rw [off ha (disjoint_left.mp h.1.symm hx)] at this
      simpa [hx] using (show f x + (if x ∈ T then 1 else 0) ≤ b x by omega)
    · simp [hx, off sf hx]

/- Weighted vertex covers and Hall's theorem. -/

private def Bip (G : SimpleGraph (Fin n)) (C : Support n) :=
  ∃ A D : Support n, A ∪ D = C ∧ Disjoint A D ∧
    ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → (x ∈ A ∧ y ∈ D) ∨ (y ∈ A ∧ x ∈ D)

private def Cover (G : SimpleGraph (Fin n)) (C U : Support n) :=
  ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → x ∈ U ∨ y ∈ U

private def cost (d : Exponent n) (U : Support n) := ∑ x ∈ U, d x

private lemma cost_pt (d : Exponent n) (x : Fin n) (U : Support n) :
    cost (d + pt x) U = cost d U + if x ∈ U then 1 else 0 := by
  unfold cost pt
  simp only [Finsupp.add_apply, Finsupp.single_apply, sum_add_distrib]
  exact congrArg (fun t => cost d U + t) (sum_ite_eq U x (fun _ => (1 : ℕ)))

private lemma cover_bound (hc : Cover G C U) (g : Pack G k d) (hd : On d C) :
    k ≤ cost d U := by
  induction g with
  | nil => exact Nat.zero_le _
  | @step k d x y _ e ih =>
    simp only [On, Finsupp.support_add_eq_union, pt, Finsupp.support_single _ one_ne_zero,
      union_subset_iff, singleton_subset_iff] at hd
    specialize ih hd.1.1
    have h := hc x hd.1.2 y hd.2 e
    rw [cost_pt, cost_pt]
    rcases h with hx | hy
    · rw [if_pos hx]
      omega
    · rw [if_pos hy]
      omega

private abbrev Copy (n : ℕ) := Σ _ : Fin n, ℕ

private def copies (d : Exponent n) (A : Support n) : Finset (Copy n) :=
  A.sigma fun x => range (d x)

private lemma copies_card (d : Exponent n) (A : Support n) :
    (copies d A).card = cost d A := by simp [copies, card_sigma, cost]

private lemma copy_bound {α : Type} (X : Finset α) (f : α → Copy n)
    (hf : Set.InjOn f X) (hs : X.image f ⊆ copies d A) (x : Fin n) :
    (∑ u ∈ X, pt (f u).1) x ≤ if x ∈ A then d x else 0 := by
  rw [Finsupp.finsetSum_apply]
  let g := fun v : Copy n => pt v.1 x
  calc
    _ = ∑ v ∈ X.image f, g v := (sum_image hf).symm
    _ ≤ ∑ v ∈ copies d A, g v := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [copies, sum_sigma]
      refine Eq.trans ?_ (sum_ite_eq' A x (fun y => d y))
      apply sum_congr rfl
      intro y _
      change (∑ _ ∈ range (d y), pt y x) = if y = x then d y else 0
      simp only [pt, Finsupp.single_apply]
      split_ifs <;> simp

private lemma pack_family {α : Type} (X : Finset α) (f g : α → Fin n)
    (he : ∀ u ∈ X, G.Adj (f u) (g u)) :
    Pack G X.card ((∑ u ∈ X, pt (f u)) + ∑ u ∈ X, pt (g u)) := by
  induction X using Finset.induction_on with
  | empty => simpa using (Pack.nil (G := G))
  | @insert u X hu ih =>
    rw [card_insert_of_notMem hu, sum_insert hu, sum_insert hu]
    have h := Pack.step (ih fun v hv => he v (mem_insert_of_mem hv)) (he u (mem_insert_self _ _))
    convert h using 1
    ac_rfl

private lemma project_matching (d : Exponent n) (dis : Disjoint A D) (left : k ≤ cost d A)
    (f : ↥(copies d A) → Copy n ⊕ ℕ) (inj : Function.Injective f)
    (hf : ∀ u, f u ∈ ((copies d D).filter fun v => G.Adj u.val.1 v.1).disjSum
      (range (cost d A - k))) : Fit G d ∅ k := by
  let X := univ.filter fun u => ∃ v, f u = Sum.inl v
  let g (u : ↥(copies d A)) : Copy n := (f u).elim id (fun _ => u.val)
  have good (u) (hu : u ∈ X) : f u = Sum.inl (g u) ∧ g u ∈ copies d D ∧ G.Adj u.val.1 (g u).1 := by
    obtain ⟨v,hv⟩ := (mem_filter.mp hu).2
    have h := hf u
    rw [hv] at h
    have gv : g u = v := by simp [g,hv]
    rw [gv]
    exact ⟨hv,mem_filter.mp (inl_mem_disjSum.mp h)⟩
  have size : k ≤ X.card := by
    let Y := (univ : Finset ↥(copies d A)) \ X
    have sub : Y.image f ⊆ (∅ : Finset (Copy n)).disjSum (range (cost d A - k)) := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      rcases mem_disjSum.mp (hf u) with ⟨w,_,eq⟩ | ⟨j,hj,eq⟩
      · exact ((mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _, w, eq.symm⟩)).elim
      · rw [← eq]
        exact inr_mem_disjSum.mpr hj
    have le := card_le_card sub
    rw [card_image_of_injective _ inj, card_disjSum, card_empty, card_range] at le
    have eq : Y.card + X.card = cost d A := by
      unfold Y
      rw [card_sdiff_add_card_eq_card (subset_univ _),
        card_univ, Fintype.card_coe, copies_card]
    omega
  refine fit_lower ?_ size
  refine ⟨(∑ u ∈ X, pt u.val.1) + ∑ u ∈ X, pt (g u).1,
    pack_family X (fun u => u.val.1) (fun u => (g u).1)
      (fun u hu => (good u hu).2.2), ?_⟩
  have gi : Set.InjOn g X := by
    intro u hu v hv eq
    apply inj
    rw [(good u hu).1, (good v hv).1, eq]
  intro x
  have hl := copy_bound (d := d) (A := A) X Subtype.val (Subtype.val_injective.injOn)
    (by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact u.property) x
  have hr := copy_bound (d := d) (A := D) X g gi (by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact (good u hu).2.1) x
  rw [Finsupp.add_apply, units_at, if_neg (notMem_empty x), add_zero, Finsupp.add_apply]
  refine (Nat.add_le_add hl hr).trans ?_
  by_cases hx : x ∈ A
  · rw [if_pos hx, if_neg (disjoint_left.mp dis hx), add_zero]
  · rw [if_neg hx, zero_add]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _

private lemma hall_pack (d : Exponent n) (h : Bip G C)
    (low : ∀ U, Cover G C U → k ≤ cost d U) : Fit G d ∅ k := by
  obtain ⟨A, D, rfl, dis, sides⟩ := h
  have left : k ≤ cost d A := by
    apply low
    intro x hx y hy e
    exact (sides x hx y hy e).imp And.left And.left
  let L := copies d A
  let R := copies d D
  let m := cost d A - k
  let t (u : ↥L) := (R.filter fun v => G.Adj u.val.1 v.1).disjSum (range m)
  have hall (X : Finset ↥L) : X.card ≤ (X.biUnion t).card := by
    rcases X.eq_empty_or_nonempty with rfl | hn
    · simp
    let P := X.image fun u => u.val.1
    let N := D.filter fun y => ∃ u ∈ X, G.Adj u.val.1 y
    have sub : P ⊆ A := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_image.mp hx
      exact (mem_sigma.mp u.property).1
    have bound : X.card ≤ cost d P := by
      rw [← copies_card, ← card_image_of_injective X (Subtype.val_injective (p := (· ∈ L)))]
      apply card_le_card
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hu, (mem_sigma.mp u.property).2⟩
    have side (x y : Fin n) (hx : x ∈ A) (hy : y ∈ D) (e : G.Adj x y) :
        x ∈ (A \ P) ∪ N ∨ y ∈ (A \ P) ∪ N := by
      by_cases hp : x ∈ P
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
        exact .inr (mem_union_right _ (mem_filter.mpr ⟨hy, u, hu, e⟩))
      · exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨hx, hp⟩))
    have c := low ((A \ P) ∪ N) (by
      intro x hx y hy e
      rcases sides x hx y hy e with ⟨u,v⟩ | ⟨u,v⟩
      · exact side x y u v e
      · exact (side y x u v e.symm).symm)
    have dj : Disjoint (A \ P) N := Disjoint.mono sdiff_subset (filter_subset _ _) dis
    have eq : cost d (A \ P) + cost d P = cost d A := sum_sdiff sub
    rw [show cost d ((A \ P) ∪ N) = cost d (A \ P) + cost d N from sum_union dj] at c
    have inc : (copies d N).disjSum (range m) ⊆ X.biUnion t := by
      intro v hv
      rcases mem_disjSum.mp hv with ⟨w, hw, rfl⟩ | ⟨j, hj, rfl⟩
      · obtain ⟨a,b⟩ := mem_sigma.mp hw
        obtain ⟨hy,u,hu,e⟩ := mem_filter.mp a
        exact mem_biUnion.mpr ⟨u, hu, inl_mem_disjSum.mpr
          (mem_filter.mpr ⟨mem_sigma.mpr ⟨hy,b⟩, e⟩)⟩
      · obtain ⟨u,hu⟩ := hn
        exact mem_biUnion.mpr ⟨u, hu, inr_mem_disjSum.mpr hj⟩
    refine le_trans ?_ (card_le_card inc)
    rw [card_disjSum, copies_card, card_range]
    unfold m
    omega
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact project_matching d dis left f inj hf

private lemma bip_pivot (h : Bip G C) (hn : C.Nonempty) (ha : a.support = C) :
    ∃ p ∈ C, ∀ k, Fit G a (C.erase p) k → Fit G a C k := by
  let d := a - units C
  have eq : d + units C = a := tsub_add_cancel_of_le (units_le ha.ge)
  let E := univ.filter fun U : Support n => Cover G C U
  obtain ⟨U, hu, opt⟩ := exists_min_image E (cost d)
    ⟨C, mem_filter.mpr ⟨mem_univ _, fun _ hx _ _ _ => .inl hx⟩⟩
  have base (V) (hv : Cover G C V) := opt V (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have pick : ∃ p ∈ C, ∃ V, Cover G C V ∧ p ∉ V ∧ cost d V ≤ cost d U := by
    by_cases sub : C ⊆ U
    · obtain ⟨p,hp⟩ := hn
      refine ⟨p, hp, C.erase p, ?_, notMem_erase _ _, ?_⟩
      · intro x hx y hy e
        by_cases he : x = p
        · subst x
          exact .inr (mem_erase.mpr ⟨e.ne.symm,hy⟩)
        · exact .inl (mem_erase.mpr ⟨he,hx⟩)
      · exact sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans sub) (fun _ _ _ => Nat.zero_le _)
    · obtain ⟨p,hp,ne⟩ := Finset.not_subset.mp sub
      exact ⟨p,hp,U,(mem_filter.mp hu).2,ne,le_rfl⟩
  obtain ⟨p,hp,V,hv,ne,le⟩ := pick
  refine ⟨p,hp,?_⟩
  rintro k ⟨b,hb,lb⟩
  have sb : On b C := (Finsupp.support_mono (le_trans le_self_add lb)).trans ha.le
  have bv : cost b V ≤ cost d V := by
    apply sum_le_sum
    intro x hx
    have he : x ≠ p := by rintro rfl; contradiction
    have l := lb x
    have e := DFunLike.congr_fun eq x
    have ex : x ∈ C.erase p ↔ x ∈ C := by simp [he]
    simp only [Finsupp.add_apply, units_at, ex] at l e
    omega
  have low (W) (hw : Cover G C W) : k ≤ cost d W :=
    (cover_bound (k := k) (d := b) hv hb sb).trans (bv.trans (le.trans (base W hw)))
  obtain ⟨c,hc,lc⟩ := hall_pack (k := k) d h low
  have cd : c ≤ d := le_trans le_self_add lc
  exact ⟨c,hc,(add_le_add cd (le_refl (units C))).trans eq.le⟩

/- Signed chains. The identity for a cone is needed also on noncycles. -/

private abbrev Ch (n : ℕ) (K : Type) := Support n → K
private def sig (K : Type) [Field K] (T : Support n) (x : Fin n) :=
  (-1 : K) ^ (T.filter fun v => v < x).card

private lemma sig_ne (T : Support n) (x : Fin n) : sig K T x ≠ 0 := by simp [sig]

private lemma sig_ins (T : Support n) (x y : Fin n) (hy : y ∉ T) :
    sig K (insert y T) x = if y < x then -sig K T x else sig K T x := by
  unfold sig
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h => hy (mem_filter.mp h).1),pow_succ,mul_neg_one]
  · rfl

private def cone (p : Fin n) (z : Ch n K) (T : Support n) :=
  if p ∈ T then sig K T p * z (T.erase p) else 0

private lemma cone_self (z : Ch n K) (hp : p ∉ T) :
    cone p z (insert p T) = sig K T p * z T := by simp [cone,sig,filter_insert,hp]

private lemma cone_id (p : Fin n) (z : Ch n K) (U : Support n) :
    boundary (cone p z) U = z U - cone p (boundary z) U := by
  have sq (S : Support n) : sig K S p * sig K S p = 1 := by
    unfold sig
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  by_cases hu : p ∈ U
  · let S := U.erase p
    have hp : p ∉ S := notMem_erase _ _
    have eq : U = insert p S := (insert_erase hu).symm
    rw [eq, cone_self _ hp]
    let L := univ.filter fun j => j ∉ S
    have mem : p ∈ L := mem_filter.mpr ⟨mem_univ _,hp⟩
    have cut : univ.filter (fun j => j ∉ insert p S) = L.erase p := by ext; simp [L]
    let f (j : Fin n) := sig K S j * z (insert j S)
    have de : boundary z S = f p + ∑ j ∈ L.erase p, f j := (add_sum_erase _ f mem).symm
    rw [de]
    unfold boundary
    rw [cut]
    calc
      _ = ∑ j ∈ L.erase p, -sig K S p * f j := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        have nj := (mem_filter.mp hj).2
        change sig K (insert p S) j * cone p z (insert j (insert p S)) = _
        rw [insert_comm j p, cone_self _ (by simp [hp,ne.symm]), sig_ins S j p hp,
          sig_ins S p j nj]
        unfold f
        rcases lt_or_gt_of_ne ne with lt|lt
        · rw [if_neg lt.not_gt,if_pos lt]; ring
        · rw [if_pos lt,if_neg lt.not_gt]; ring
      _ = _ := by
        have e : sig K S p * f p = z (insert p S) := by
          unfold f
          rw [← mul_assoc, sq, one_mul]
        rw [← mul_sum, mul_add, e]
        ring
  · unfold boundary
    rw [sum_eq_single_of_mem p (mem_filter.mpr ⟨mem_univ _,hu⟩)]
    · change sig K U p * cone p z (insert p U) = _
      rw [cone_self _ hu, ← mul_assoc, sq, one_mul]
      simp [cone,hu]
    · intro j _ ne
      simp [cone,hu,ne.symm]

private lemma bd_sq (z : Ch n K) (S : Support n) : boundary (boundary z) S = 0 := by
  let L := univ.filter fun x => x ∉ S
  let f (v : Fin n × Fin n) := if v.2 ≠ v.1 then
    sig K S v.1 * (sig K (insert v.1 S) v.2 * z (insert v.2 (insert v.1 S))) else 0
  have eq : boundary (boundary z) S = ∑ v ∈ L ×ˢ L, f v := by
    rw [sum_product]
    apply sum_congr rfl
    intro x _
    have cut : univ.filter (fun j => j ∉ insert x S) = L.filter (fun j => j ≠ x) := by
      ext j
      simp [L, and_comm]
    change sig K S x * boundary z (insert x S) = _
    unfold boundary
    rw [cut, mul_sum]
    exact sum_filter (s := L) (fun y => y ≠ x) _
  rw [eq]
  apply sum_involution (fun v : Fin n × Fin n => fun _ => v.swap)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    by_cases ne : y = x
    · subst y; simp [f]
    have neq : y ≠ x := ne
    simp only [f, Prod.swap, if_pos neq, if_pos neq.symm]
    rw [sig_ins S y x (mem_filter.mp hx).2, sig_ins S x y (mem_filter.mp hy).2,
      insert_comm y x]
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [if_neg lt.not_gt,if_pos lt]; ring
    · rw [if_pos lt,if_neg lt.not_gt]; ring
  · rintro ⟨x,y⟩ _ h e
    have : y = x := congrArg Prod.fst e
    simp [f,this] at h
  · intro v hv
    exact mem_product.mpr (mem_product.mp hv).symm
  · intro v _
    rfl

private lemma bd_sub (z w : Ch n K) :
    boundary (z-w) = boundary z - boundary w := by
  funext S
  simp [boundary,mul_sub,sum_sub_distrib]

private lemma bd_hit {z : Ch n K} (h : boundary z T ≠ 0) :
    ∃ p ∉ T, z (insert p T) ≠ 0 := by
  by_contra! bad
  apply h
  exact sum_eq_zero fun p hp => mul_eq_zero_of_right _ (bad p (mem_filter.mp hp).2)

private lemma bd_unique {z : Ch n K} (h : boundary z T = 0) (hp : p ∉ T)
    (only : ∀ j ∉ T, z (insert j T) ≠ 0 → j = p) : z (insert p T) = 0 := by
  unfold boundary at h
  rw [sum_eq_single_of_mem p (mem_filter.mpr ⟨mem_univ _,hp⟩)] at h
  · exact (mul_eq_zero.mp h).resolve_left (sig_ne T p)
  · intro j hj ne
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun nz => ne (only j (mem_filter.mp hj).2 nz))

private abbrev Family (n : ℕ) := Support n → Prop
private def Down (F : Family n) := ∀ ⦃T U⦄, U ⊆ T → F T → F U
private def InF (F : Family n) (z : Ch n K) := ∀ T, z T ≠ 0 → F T
private def Chain (V : Family n) (i : ℕ) (z : Ch n K) :=
  ∀ T, z T ≠ 0 → T.card = i ∧ V T

variable {V F H : Family n} {z w : Ch n K}

private lemma bd_chain (down : Down V) (h : Chain V (i+1) w) :
    Chain V i (boundary w) := by
  intro T nz
  obtain ⟨p,hp,e⟩ := bd_hit nz
  obtain ⟨sz,ok⟩ := h _ e
  rw [card_insert_of_notMem hp] at sz
  exact ⟨Nat.succ.inj sz, down (subset_insert _ _) ok⟩

private lemma sub_chain (h : Chain V i z) (g : Chain V i w) : Chain V i (z-w) := by
  intro T nz
  by_cases e : z T = 0
  · exact g _ fun a => nz (by simp [e,a])
  · exact h _ e

private lemma add_chain (h : Chain V i z) (g : Chain V i w) : Chain V i (z+w) := by
  intro T nz
  by_cases e : z T = 0
  · exact g _ fun a => nz (by simp [e,a])
  · exact h _ e

private lemma bd_same (z w : Ch n K) : boundary (z - boundary w) = boundary z := by
  rw [bd_sub]
  funext T
  simp [bd_sq]

-- A local extension test, transported to larger separated supports.
private def Easy (G : SimpleGraph (Fin n)) (a : Exponent n) (S : Support n)
    (V : Family n) :=
  ∀ T p, p ∈ S → (∀ k, Fit G a (T ∩ S) k → Fit G a (insert p T ∩ S) k) →
    V T → V (insert p T)

private def Reduce (G : SimpleGraph (Fin n)) (a : Exponent n) (S : Support n)
    (F : Family n) :=
  ∀ {K : Type} [Field K] {i : ℕ} {V : Family n} {z : Ch n K},
    Down V → Easy G a S V → Chain V i z → InF F (boundary z) →
      ∃ w, Chain V (i+1) w ∧ InF F (z - boundary w)

private lemma pivot_reduce (hp : p ∈ S)
    (pivot : ∀ k, Fit G a (S.erase p) k → Fit G a S k) :
    Reduce G a S (fun T => ¬ S.erase p ⊆ T) := by
  intro K inst i V z down easy chain db
  let q (T : Support n) := if S.erase p ⊆ T then z T else 0
  let w := cone p q
  have cw : Chain V (i+1) w := by
    intro U nz
    have hu : p ∈ U := by by_contra ne; simp [w,cone,ne] at nz
    have sub : S.erase p ⊆ U.erase p := by
      by_contra ne
      simp [w,cone,q,ne] at nz
    have e : z (U.erase p) ≠ 0 := by intro e; simp [w,cone,q,e] at nz
    obtain ⟨sz,v⟩ := chain _ e
    refine ⟨by rw [← sz, card_erase_add_one hu], ?_⟩
    have eq : U.erase p ∩ S = S.erase p := by grind
    have eq' : insert p (U.erase p) ∩ S = S := by grind
    have ok := easy (U.erase p) p hp (by rw [eq,eq']; exact pivot) v
    rwa [insert_erase hu] at ok
  refine ⟨w,cw,?_⟩
  let u := z - boundary w
  have paired (T) (hs : S.erase p ⊆ T) (ht : p ∉ T) : u T = 0 := by
    change z T - boundary (cone p q) T = 0
    rw [cone_id]
    simp [cone,q,ht,hs]
  intro U nz sub
  by_cases hu : p ∈ U
  · have hs : S.erase p ⊆ U.erase p := by grind
    have e : boundary u (U.erase p) = 0 := by
      rw [show boundary u = boundary z from bd_same _ _]
      exact Classical.byContradiction fun h => db _ h hs
    have v := bd_unique e (notMem_erase p U) (by
      intro j _ hj
      by_contra ne
      exact hj (paired _ (hs.trans (subset_insert _ _)) (by simp [Ne.symm ne])))
    rw [insert_erase hu] at v
    exact nz v
  · exact nz (paired _ sub hu)

private lemma easy_left (h : Sep G A B) (ha : On a A) (hb : On b B)
    (e : Easy G (a+b) (A ∪ B) V) : Easy G a A V := by
  intro T p hp test
  apply e T p (mem_union_left _ hp)
  intro k g
  obtain ⟨i,j,rfl,u,v⟩ := fit_split h ha hb g
  rw [show T ∩ (A ∪ B) ∩ A = T ∩ A by grind] at u
  rw [show T ∩ (A ∪ B) ∩ B = T ∩ B by grind] at v
  rw [show insert p T ∩ (A ∪ B) = (insert p T ∩ A) ∪ (T ∩ B) by grind]
  exact fit_add (test i u) v

private lemma easy_self (ha : On a S) : Easy G a S (fun T => Fit G a T k) := by
  intro T p hp test g
  have h : T ⊆ S := (fit_sub g).trans ha
  simpa only [inter_eq_left.mpr (insert_subset hp h)] using
    test k (by rwa [inter_eq_left.mpr h])

private structure Frame (G : SimpleGraph (Fin n)) (a : Exponent n)
    (S : Support n) (r : ℕ) (F : Family n) : Prop where
  onS : On a S
  down : Down F
  outside : ∀ T p, p ∉ S → F T → F (insert p T)
  reduce : Reduce G a S F
  bound : ∀ T, T ∩ S ⊆ a.support → F T → (T ∩ S).card ≤ r
  peak : 0 < r → ∃ p ∈ S, ∀ T, T ∩ S ⊆ a.support → F T → (T ∩ S).card = r → p ∈ T

private lemma frame_free (G : SimpleGraph (Fin n)) (ha : On a S)
    (le : a.support.card ≤ r) (hn : 0 < r → S.Nonempty) : Frame G a S r (fun _ => True) := by
  refine ⟨ha, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, ?_,
    fun _ h _ => (card_le_card h).trans le, ?_⟩
  · intro K inst i V z _ _ _ _
    exact ⟨0,fun _ ne => (ne rfl).elim, fun _ _ => trivial⟩
  · intro pos
    by_cases eq : a.support.card = r
    · obtain ⟨p,hp⟩ := card_pos.mp (eq.symm ▸ pos : 0 < a.support.card)
      refine ⟨p,ha hp,?_⟩
      intro T sub _ sz
      have e := eq_of_subset_of_card_le sub (by omega)
      exact (mem_inter.mp (e.symm ▸ hp : p ∈ T ∩ S)).1
    · obtain ⟨p,hp⟩ := hn pos
      refine ⟨p,hp,?_⟩
      intro T sub _ sz
      have := card_le_card sub
      omega

private lemma frame_pivot (ha : On a S) (hp : p ∈ S)
    (pivot : ∀ k, Fit G a (S.erase p) k → Fit G a S k) :
    Frame G a S (S.card-1) (fun T => ¬ S.erase p ⊆ T) := by
  refine ⟨ha,fun _ _ sub h bad => h (bad.trans sub),?_,pivot_reduce hp pivot,?_,?_⟩
  · intro T x hx h bad
    apply h
    grind
  · intro T _ h
    have sub : T ∩ S ⊂ S := ⟨inter_subset_right, by grind⟩
    have := card_lt_card sub
    omega
  · intro _
    refine ⟨p,hp,?_⟩
    intro T _ h size
    by_contra hn
    have sub : T ∩ S ⊆ S.erase p := by grind
    have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hp, size])
    exact h (eq ▸ (inter_subset_left : T ∩ S ⊆ T))

private lemma frame_join (h : Sep G A B) (u : Frame G a A r F) (v : Frame G b B s H) :
    Frame G (a+b) (A ∪ B) (r+s) (fun T => F T ∧ H T) := by
  have dis := h.1
  have size (T : Support n) : (T ∩ (A ∪ B)).card = (T ∩ A).card + (T ∩ B).card := by
    rw [show T ∩ (A ∪ B) = (T ∩ A) ∪ (T ∩ B) by grind, card_union_of_disjoint
      (Disjoint.mono inter_subset_right inter_subset_right dis)]
  have parts (T : Support n) (sub : T ∩ (A ∪ B) ⊆ (a+b).support) :
      T ∩ A ⊆ a.support ∧ T ∩ B ⊆ b.support := by
    rw [Finsupp.support_add_eq_union] at sub
    constructor
    · intro x hx
      obtain ⟨ht,ha⟩ := mem_inter.mp hx
      have hx' := sub (mem_inter.mpr ⟨ht,mem_union_left B ha⟩)
      exact (mem_union.mp hx').resolve_right fun hb => disjoint_left.mp dis ha (v.onS hb)
    · intro x hx
      obtain ⟨ht,hb⟩ := mem_inter.mp hx
      have hx' := sub (mem_inter.mpr ⟨ht,mem_union_right A hb⟩)
      exact (mem_union.mp hx').resolve_left fun ha => disjoint_left.mp dis (u.onS ha) hb
  refine ⟨?_,fun _ _ sub g => ⟨u.down sub g.1,v.down sub g.2⟩,?_,?_,?_,?_⟩
  · unfold On
    rw [Finsupp.support_add_eq_union]
    exact union_subset_union u.onS v.onS
  · intro T p hp g
    exact ⟨u.outside _ _ (fun e => hp (mem_union_left _ e)) g.1,
      v.outside _ _ (fun e => hp (mem_union_right _ e)) g.2⟩
  · intro K inst i V z down easy cz dz
    have ea := easy_left h u.onS v.onS easy
    have eb := easy_left (sep_symm h) v.onS u.onS (V := V)
      (by rw [add_comm,union_comm]; exact easy)
    obtain ⟨w,cw,fw⟩ := u.reduce down ea cz (fun T nz => (dz T nz).1)
    let W := fun T => V T ∧ F T
    have dw : Down W := fun _ _ sub g => ⟨down sub g.1,u.down sub g.2⟩
    have ew : Easy G b B W := fun T p hp test g =>
      ⟨eb T p hp test g.1,u.outside T p (disjoint_left.mp dis.symm hp) g.2⟩
    have c : Chain W i (z - boundary w) := by
      intro T nz
      obtain ⟨sz,ok⟩ := sub_chain cz (bd_chain down cw) T nz
      exact ⟨sz,ok,fw T nz⟩
    obtain ⟨q,cq,hq⟩ := v.reduce dw ew c (by
      rw [bd_same]
      exact fun T nz => (dz T nz).2)
    refine ⟨w+q,add_chain cw (fun T nz => ⟨(cq T nz).1,(cq T nz).2.1⟩),?_⟩
    have eq : boundary (w+q) = boundary w + boundary q := by
      funext T
      simp [boundary,mul_add,sum_add_distrib]
    rw [eq, ← sub_sub]
    exact fun T nz => ⟨(sub_chain c (bd_chain dw cq) T nz).2.2,hq T nz⟩
  · intro T sub g
    rw [size]
    exact Nat.add_le_add (u.bound T (parts T sub).1 g.1) (v.bound T (parts T sub).2 g.2)
  · intro pos
    by_cases hr : 0 < r
    · obtain ⟨p,hp,top⟩ := u.peak hr
      refine ⟨p, mem_union_left _ hp, ?_⟩
      intro T sub g eq
      obtain ⟨ta,tb⟩ := parts T sub
      have := u.bound T ta g.1
      have := v.bound T tb g.2
      rw [size] at eq
      exact top T ta g.1 (by omega)
    · obtain ⟨p,hp,top⟩ := v.peak (by omega)
      refine ⟨p,mem_union_right _ hp,?_⟩
      intro T sub g eq
      obtain ⟨ta,tb⟩ := parts T sub
      have := u.bound T ta g.1
      have := v.bound T tb g.2
      rw [size] at eq
      exact top T tb g.2 (by omega)

private lemma below_top (f : Frame G a S r F) (hi : 0 < i) (nz : ∃ T, z T ≠ 0)
    (cz : ∀ T, z T ≠ 0 → T.card = i ∧ T ⊆ a.support ∧ F T)
    (dz : ∀ T, boundary z T = 0) : i < r := by
  obtain ⟨T,ht⟩ := nz
  obtain ⟨sz,sub,g⟩ := cz T ht
  have le := f.bound T (inter_subset_left.trans sub) g
  rw [inter_eq_left.mpr (sub.trans f.onS), sz] at le
  by_contra! ge
  obtain ⟨p,_,top⟩ := f.peak (hi.trans_le le)
  have allp (U) (hu : z U ≠ 0) : p ∈ U := by
    obtain ⟨size,h,v⟩ := cz U hu
    exact top U (inter_subset_left.trans h) v (by rw [inter_eq_left.mpr (h.trans f.onS),size]; omega)
  have hp := allp _ ht
  have e := bd_unique (dz (T.erase p)) (notMem_erase _ _) (by
    intro j _ hj
    have := allp _ hj
    grind)
  rw [insert_erase hp] at e
  exact ht e

private lemma upper (f : Frame G a S r F) (hi : 0 < i)
    (h : HasKoszulHomology (edgeIdeal K G ^ k) a i) : i < r := by
  obtain ⟨z,cz,dz,nb⟩ := h
  let V := fun T => Fit G a T k
  have down : Down V := fun _ _ sub g => fit_down g sub
  have c : Chain V i z := fun T e => ⟨(cz T e).1,(face_iff K).mp (cz T e).2⟩
  obtain ⟨w,cw,fw⟩ := f.reduce down (easy_self f.onS) c
    (fun T e => (e (dz T)).elim)
  apply below_top f hi (z := z - boundary w)
  · by_contra! bad
    apply nb
    refine ⟨w,fun T e => ⟨(cw T e).1,(face_iff K).mpr (cw T e).2⟩,?_⟩
    intro T
    exact (sub_eq_zero.mp (bad T : z T - boundary w T = 0)).symm
  · intro T e
    obtain ⟨sz,g⟩ := sub_chain c (bd_chain down cw) T e
    exact ⟨sz,fit_sub g,fw T e⟩
  · rw [bd_same]
    exact dz

/- Joining a local chain to an arbitrary chain on disjoint vertices.
P controls the terms, Q controls those differentiated in this block.
This support formulation avoids an explicit shuffle sign. -/

private def Live (z : Ch n K) := ∃ T, z T ≠ 0
private def Away (S : Support n) (z : Ch n K) := ∀ T, z T ≠ 0 → Disjoint S T
private def Hole (S T : Support n) := ∃ x ∈ S, T = S.erase x
private def JoinF (P Q : Family n) (T : Support n) :=
  ∃ U V, P U ∧ Q V ∧ T = U ∪ V

private def Extends (K : Type) [Field K] (S : Support n) (P Q : Family n) :=
  ∀ z : Ch n K, Live z → Away S z → ∃ w : Ch n K, Live w ∧
    (∀ T, w T ≠ 0 → ∃ U V, P U ∧ z V ≠ 0 ∧ T = U ∪ V) ∧
    (∀ T, boundary w T ≠ 0 → ∃ U V, ((P U ∧ boundary z V ≠ 0) ∨
      (Q U ∧ z V ≠ 0)) ∧ T = U ∪ V)

variable {P Q P' Q' : Family n}

private lemma join_ext (dis : Disjoint A B) (u : Extends K A P Q)
    (v : Extends K B P' Q') (sub : ∀ T, P' T → T ⊆ B) :
    Extends K (A ∪ B) (JoinF P P') (fun T => JoinF Q P' T ∨ JoinF P Q' T) := by
  intro z nz az
  obtain ⟨w,nw,cw,dw⟩ := v z nz fun T e => (disjoint_union_left.mp (az T e)).2
  have aw : Away A w := by
    intro T e
    obtain ⟨U,V,h,g,rfl⟩ := cw T e
    exact disjoint_union_right.mpr ⟨Disjoint.mono_right (sub U h) dis,
      (disjoint_union_left.mp (az V g)).1⟩
  obtain ⟨q,nq,cq,dq⟩ := u w nw aw
  refine ⟨q,nq,?_,?_⟩
  · intro T e
    obtain ⟨X,Y,h,g,rfl⟩ := cq T e
    obtain ⟨U,V,h',g',rfl⟩ := cw Y g
    exact ⟨X ∪ U,V,⟨X,U,h,h',rfl⟩,g',(union_assoc _ _ _).symm⟩
  · intro T e
    obtain ⟨X,Y,g,rfl⟩ := dq T e
    rcases g with ⟨h,g⟩ | ⟨h,g⟩
    · obtain ⟨U,V,b,rfl⟩ := dw Y g
      refine ⟨X ∪ U,V,?_,(union_assoc _ _ _).symm⟩
      rcases b with ⟨b,c⟩ | ⟨b,c⟩
      · exact .inl ⟨⟨X,U,h,b,rfl⟩,c⟩
      · exact .inr ⟨.inr ⟨X,U,h,b,rfl⟩,c⟩
    · obtain ⟨U,V,b,c,rfl⟩ := cw Y g
      exact ⟨X ∪ U,V,.inr ⟨.inl ⟨X,U,h,b,rfl⟩,c⟩,(union_assoc _ _ _).symm⟩

private lemma cone_hit (h : cone x z T ≠ 0) : x ∈ T ∧ z (T.erase x) ≠ 0 := by
  constructor
  · by_contra e; simp [cone,e] at h
  · intro e; simp [cone,e] at h

private lemma fresh_cone (hx : ∀ T, z T ≠ 0 → x ∉ T) (nz : Live z) : Live (cone x z) := by
  obtain ⟨T,h⟩ := nz
  exact ⟨insert x T, by rw [cone_self z (hx T h)]; exact mul_ne_zero (sig_ne _ _) h⟩

private lemma restore {V : Support n} (ht : x ∈ T) (eq : T.erase x = U ∪ V) :
    T = insert x U ∪ V := by
  calc
    T = insert x (T.erase x) := (insert_erase ht).symm
    _ = insert x U ∪ V := by
      rw [eq]
      ext v
      simp only [mem_insert, mem_union, or_assoc]

private lemma delta_ext (K : Type) [Field K] (S : Support n) :
    Extends K S (fun T => T = S) (Hole S) := by
  induction S using Finset.induction_on with
  | empty =>
    intro z nz _
    exact ⟨z,nz,fun T e => ⟨∅,T,rfl,e,(empty_union _).symm⟩,
      fun T e => ⟨∅,T,.inl ⟨rfl,e⟩,(empty_union _).symm⟩⟩
  | @insert x S hx ih =>
    intro z nz az
    obtain ⟨w,nw,cw,dw⟩ := ih z nz fun T e => Disjoint.mono_left (subset_insert _ _) (az T e)
    have fresh (T) (e : w T ≠ 0) : x ∉ T := by
      obtain ⟨U,V,eq,g,rfl⟩ := cw T e
      have hv := disjoint_left.mp (az V g) (mem_insert_self _ _)
      simp [eq,hx,hv]
    refine ⟨cone x w,fresh_cone fresh nw,?_,?_⟩
    · intro T e
      obtain ⟨ht,g⟩ := cone_hit e
      obtain ⟨U,V,eq,c,h⟩ := cw _ g
      rw [eq] at h
      exact ⟨insert x S,V,rfl,c,restore ht h⟩
    · intro T e
      rw [cone_id] at e
      by_cases h : w T = 0
      · have ne : cone x (boundary w) T ≠ 0 := fun a => e (by rw [h,a,sub_zero])
        obtain ⟨ht,g⟩ := cone_hit ne
        obtain ⟨U,V,b,eq⟩ := dw _ g
        rcases b with ⟨b,c⟩ | ⟨⟨y,hy,b⟩,c⟩
        · rw [b] at eq
          exact ⟨insert x S,V,.inl ⟨rfl,c⟩,restore ht eq⟩
        · rw [b] at eq
          have nexy : x ≠ y := fun he => hx (he.symm ▸ hy)
          refine ⟨(insert x S).erase y,V,.inr ⟨⟨y,mem_insert_of_mem hy,rfl⟩,c⟩,?_⟩
          rw [erase_insert_of_ne nexy]
          exact restore ht eq
      · obtain ⟨U,V,eq,g,he⟩ := cw T h
        exact ⟨S,V,.inr ⟨⟨x,mem_insert_self _ _,by simp [hx]⟩,g⟩,by rw [← eq,he]⟩

private lemma cone_diff_hit (e : (cone x z - cone y z) T ≠ 0) :
    ∃ t, (t = x ∨ t = y) ∧ t ∈ T ∧ z (T.erase t) ≠ 0 := by
  by_cases h : cone x z T = 0
  · exact ⟨y,.inr rfl,cone_hit (show cone y z T ≠ 0 from fun a => e (by simp [h,a]))⟩
  · exact ⟨x,.inl rfl,cone_hit h⟩

private lemma hole_step {V : Support n} (hx : x ∉ S) (hy : y ∈ S) (h : Hole S U)
    (ht : p ∈ T) (hp : p = x ∨ p = y) (eq : T.erase p = U ∪ V) :
    ∃ W, Hole (insert x S) W ∧ T = W ∪ V := by
  obtain ⟨u,hu,rfl⟩ := h
  rcases hp with hp | hp
  · subst p
    have ne : x ≠ u := fun he => hx (he.symm ▸ hu)
    refine ⟨(insert x S).erase u,⟨u,mem_insert_of_mem hu,rfl⟩,?_⟩
    rw [erase_insert_of_ne ne]
    exact restore ht eq
  · subst p
    have ey : y = u := by
      by_contra ne
      apply notMem_erase y T
      rw [eq]
      exact mem_union_left V (mem_erase.mpr ⟨ne,hy⟩)
    rw [← ey] at eq
    refine ⟨S,⟨x,mem_insert_self _ _,(erase_insert hx).symm⟩,?_⟩
    have hT := restore ht eq
    rwa [insert_erase hy] at hT

private lemma holes_ext (K : Type) [Field K] (hn : S.Nonempty) :
    Extends K S (Hole S) (fun _ => False) := by
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert x S hx ih =>
    intro z nz az
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have hole : Hole (insert x (∅ : Support n)) ∅ := ⟨x,by simp,by simp⟩
      exact ⟨z,nz,fun T e => ⟨∅,T,hole,e,(empty_union _).symm⟩,
        fun T e => ⟨∅,T,.inl ⟨hole,e⟩,(empty_union _).symm⟩⟩
    obtain ⟨w,nw,cw,dw⟩ := ih hS z nz fun T e => Disjoint.mono_left (subset_insert _ _) (az T e)
    obtain ⟨y,hy⟩ := hS
    have out (T) (e : z T ≠ 0) := disjoint_left.mp (az T e) (mem_insert_self _ _)
    have fresh (T) (e : w T ≠ 0) : x ∉ T := by
      obtain ⟨U,V,⟨u,_,rfl⟩,g,rfl⟩ := cw T e
      simp [hx,out V g]
    refine ⟨cone x w - cone y w,?_,?_,?_⟩
    · obtain ⟨T,h⟩ := nw
      have zero : cone y w (insert x T) = 0 := by
        by_contra e
        exact fresh _ (cone_hit e).2 (mem_erase.mpr ⟨by grind,mem_insert_self _ _⟩)
      refine ⟨insert x T,?_⟩
      rw [Pi.sub_apply,zero,sub_zero,cone_self _ (fresh T h)]
      exact mul_ne_zero (sig_ne _ _) h
    · intro T e
      obtain ⟨p,hp,ht,g⟩ := cone_diff_hit e
      obtain ⟨U,V,b,c,eq⟩ := cw _ g
      obtain ⟨W,hw,h⟩ := hole_step hx hy b ht hp eq
      exact ⟨W,V,hw,c,h⟩
    · intro T e
      rw [bd_sub,Pi.sub_apply,cone_id,cone_id] at e
      have ne : (cone x (boundary w) - cone y (boundary w)) T ≠ 0 := by
        intro h
        exact e (by rw [sub_eq_zero.mp (show cone x (boundary w) T - cone y (boundary w) T = 0 from h),sub_self])
      obtain ⟨p,hp,ht,g⟩ := cone_diff_hit ne
      obtain ⟨U,V,b,eq⟩ := dw _ g
      rcases b with ⟨b,c⟩ | ⟨b,_⟩
      · obtain ⟨W,hw,h⟩ := hole_step hx hy b ht hp eq
        exact ⟨W,V,.inl ⟨hw,c⟩,h⟩
      · exact b.elim

private lemma realize (e : Extends K S P Q) :
    ∃ z : Ch n K, Live z ∧ InF P z ∧ InF Q (boundary z) := by
  let d (T : Support n) : K := if T = ∅ then 1 else 0
  have emp (T) (h : d T ≠ 0) : T = ∅ := by by_contra ne; simp [d,ne] at h
  obtain ⟨w,nw,cw,dw⟩ := e d ⟨∅,by simp [d]⟩ (fun T h => by simp [emp _ h])
  refine ⟨w,nw,?_,?_⟩
  · intro T h
    obtain ⟨U,V,g,b,rfl⟩ := cw T h
    simpa [emp _ b] using g
  · intro T h
    obtain ⟨U,V,g,rfl⟩ := dw T h
    rcases g with ⟨_,b⟩ | ⟨g,b⟩
    · obtain ⟨j,_,hj⟩ := bd_hit b
      have := emp _ hj
      simp at this
    · simpa [emp _ b] using g

/- A block with budget q has a formal top chain. Its terms fit q edges,
and the terms of its boundary fit one more. After normalization no top
face can fit that extra edge. -/

private structure Kit (K : Type) [Field K] (G : SimpleGraph (Fin n))
    (S : Support n) (r q : ℕ) (a : Exponent n) (F P Q : Family n) : Prop where
  frame : Frame G a S r F
  build : Extends K S P Q
  terms : ∀ T, P T → T.card = r ∧ F T ∧ Fit G a T q
  faces : ∀ T, Q T → Fit G a T (q+1)
  cap : ∀ T, F T → T.card = r → ∀ j, Fit G a T j → j ≤ q

private lemma enlarge (f : Frame G a S r F) (h : F T) (g : Disjoint S U) :
    F (T ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simpa using h
  | @insert x U _ ih =>
    rw [show T ∪ insert x U = insert x (T ∪ U) by grind]
    exact f.outside _ _ (disjoint_left.mp g.symm (mem_insert_self _ _))
      (ih (Disjoint.mono_right (subset_insert _ _) g))

private lemma kit_join (h : Sep G A B) (u : Kit K G A r i a F P Q)
    (v : Kit K G B s j b H P' Q') :
    Kit K G (A ∪ B) (r+s) (i+j) (a+b) (fun T => F T ∧ H T)
      (JoinF P P') (fun T => JoinF Q P' T ∨ JoinF P Q' T) := by
  have left (T) (e : P T) := (fit_sub (u.terms T e).2.2).trans u.frame.onS
  have right (T) (e : P' T) := (fit_sub (v.terms T e).2.2).trans v.frame.onS
  refine ⟨frame_join h u.frame v.frame,join_ext h.1 u.build v.build right,?_,?_,?_⟩
  · rintro _ ⟨X,Y,hx,hy,rfl⟩
    obtain ⟨sx,fx,gx⟩ := u.terms _ hx
    obtain ⟨sy,fy,gy⟩ := v.terms _ hy
    have dx := Disjoint.mono_left (left _ hx) h.1
    have dy := Disjoint.mono_right (right _ hy) h.1
    refine ⟨by rw [card_union_of_disjoint (Disjoint.mono_right (right _ hy) dx),sx,sy],
      ⟨enlarge u.frame fx dy,?_⟩,fit_add gx gy⟩
    rw [union_comm]
    exact enlarge v.frame fy dx.symm
  · rintro _ (⟨X,Y,hx,hy,rfl⟩ | ⟨X,Y,hx,hy,rfl⟩)
    · rw [show i+j+1 = i+1+j by omega]
      exact fit_add (u.faces X hx) (v.terms Y hy).2.2
    · rw [Nat.add_assoc]
      exact fit_add (u.terms X hx).2.2 (v.faces Y hy)
  · intro T ok sz k g
    have sub := (fit_sub g).trans (frame_join h u.frame v.frame).onS
    obtain ⟨l,m,rfl,ga,gb⟩ := fit_split h u.frame.onS v.frame.onS g
    have fa := u.frame.down (inter_subset_left : T ∩ A ⊆ T) ok.1
    have fb := v.frame.down (inter_subset_left : T ∩ B ⊆ T) ok.2
    have eq : (T ∩ A).card + (T ∩ B).card = T.card := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right h.1),
        show (T ∩ A) ∪ (T ∩ B) = T by grind]
    have la := u.frame.bound T (fit_sub ga) ok.1
    have lb := v.frame.bound T (fit_sub gb) ok.2
    exact Nat.add_le_add (u.cap _ fa (by omega) l ga) (v.cap _ fb (by omega) m gb)

private lemma kit_hom (u : Kit K G S (i+1) j a F P Q) :
    HasKoszulHomology (edgeIdeal K G ^ (j+1)) a i := by
  obtain ⟨w,nw,cw,dw⟩ := realize u.build
  have top (T) (e : w T ≠ 0) := u.terms _ (cw T e)
  have lower : Chain F i (boundary w) := bd_chain u.frame.down
    (fun T e => ⟨(top T e).1,(top T e).2.1⟩)
  refine ⟨boundary w,fun T e => ⟨(lower T e).1,(face_iff K).mpr (u.faces _ (dw T e))⟩,
    bd_sq w,?_⟩
  rintro ⟨z,cz,dz⟩
  let V := fun T => Fit G a T (j+1)
  have down : Down V := fun _ _ sub h => fit_down h sub
  have c : Chain V (i+1) z := fun T e => ⟨(cz T e).1,(face_iff K).mp (cz T e).2⟩
  obtain ⟨v,cv,fv⟩ := u.frame.reduce down (easy_self u.frame.onS) c
    (by rw [funext dz]; exact fun T e => (lower T e).2)
  have zero : z - boundary v = 0 := by
    funext T
    by_contra ne
    obtain ⟨size,g⟩ := sub_chain c (bd_chain down cv) T ne
    exact (Nat.not_succ_le_self j) (u.cap T (fv T ne) size _ g)
  have cyc (T) : boundary w T = 0 := by
    rw [← dz,← bd_same z v,zero]
    simp [boundary]
  exact (lt_irrefl _) (below_top u.frame (Nat.succ_pos i) nw (fun T e =>
    ⟨(top T e).1,fit_sub (top T e).2.2,(top T e).2.1⟩) cyc)

private def ExistsAt (K : Type) [Field K] (G : SimpleGraph (Fin n))
    (S : Support n) (i k : ℕ) :=
  ∃ a : Exponent n, HasKoszulHomology (edgeIdeal K G ^ k) a i ∧ a.support ⊆ S

private def Supply (K : Type) [Field K] (G : SimpleGraph (Fin n))
    (S : Support n) (r q : ℕ) :=
  ∃ B, B ⊆ S ∧ ∃ a F P Q, Kit K G B r q a F P Q

private structure Good (K : Type) [Field K] (G : SimpleGraph (Fin n))
    (S : Support n) (r : ℕ) : Prop where
  tight : ∀ i k, r = i+1 → i ≤ k → ExistsAt K G S i k
  supply : ∀ q, r ≤ q+1 → Supply K G S r q

private lemma good_mono (g : Good K G S r) (h : S ⊆ T) : Good K G T r := by
  constructor
  · intro i k e le
    obtain ⟨a,u,v⟩ := g.tight i k e le
    exact ⟨a,u,v.trans h⟩
  · intro q le
    obtain ⟨B,v,w⟩ := g.supply q le
    exact ⟨B,v.trans h,w⟩

private lemma combine (h : Sep G A B) (u : Good K G A r) (v : Good K G B s)
    (hr : 0 < r) (hs : 0 < s) (le : r+s ≤ k+2) : Supply K G (A ∪ B) (r+s) k := by
  obtain ⟨X,hx,a,F,P,Q,g⟩ := u.supply (r-1) (by omega)
  obtain ⟨Y,hy,b,H,P',Q',f⟩ := v.supply (k-(r-1)) (by omega)
  have t := kit_join (sep_sub h hx hy) g f
  rw [Nat.add_sub_of_le (show r-1 ≤ k by omega)] at t
  exact ⟨X ∪ Y,union_subset_union hx hy,a+b,_,_,_,t⟩

private lemma good_join (h : Sep G A B) (u : Good K G A r) (v : Good K G B s)
    (hr : 0 < r) (hs : 0 < s) : Good K G (A ∪ B) (r+s) := by
  constructor
  · intro i k eq le
    obtain ⟨X,hx,a,F,P,Q,g⟩ := combine h u v hr hs (k := k-1) (by omega)
    rw [eq] at g
    have hh := kit_hom g
    rw [show k-1+1 = k by omega] at hh
    exact ⟨a,hh,g.frame.onS.trans hx⟩
  · intro q le
    exact combine h u v hr hs (by omega)

private lemma tight_hom (e : Extends K S Q (fun _ => False))
    (deg : a.degree = 2*k+i) (g : ∀ T, Q T → T.card = i ∧ Fit G a T k) :
    HasKoszulHomology (edgeIdeal K G ^ k) a i := by
  obtain ⟨z,hn,c,dz⟩ := realize e
  refine ⟨z,fun T h => ⟨(g T (c T h)).1,(face_iff K).mpr (g T (c T h)).2⟩,
    fun T => Classical.byContradiction (dz T),?_⟩
  rintro ⟨w,cw,dw⟩
  obtain ⟨T,ht⟩ := hn
  rw [← dw] at ht
  obtain ⟨x,_,hx⟩ := bd_hit ht
  obtain ⟨size,h⟩ := cw _ hx
  have := fit_deg ((face_iff K).mp h)
  omega

private lemma padding (e : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) (k : ℕ) :
    ∃ d, On d S ∧ Pack G k d := by
  induction k with
  | zero => exact ⟨_,on_zero _,.nil⟩
  | succ k ih =>
    obtain ⟨d,h,g⟩ := ih
    exact ⟨_,on_add (on_add h (on_pt hx)) (on_pt hy),.step g e⟩

private lemma pad_fit (h : Fit G a T i) (g : Pack G k b) : Fit G (a+b) T (i+k) := by
  obtain ⟨d,hd,le⟩ := h
  exact ⟨d+b,pack_add hd g,by rw [add_right_comm]; exact add_le_add le le_rfl⟩

private lemma seed (e : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S)
    (ha : On a S) (hd : a.degree = 3*i)
    (small : S.card ≤ i+2)
    (cycle : Extends K S Q (fun _ => False))
    (terms : ∀ T, Q T → T.card = i ∧ Fit G a T i)
    (build : Extends K S P Q)
    (size : ∀ T, P T → T.card = i+1 ∧ T ⊆ S)
    (pivot : S.card = i+2 → ∃ p ∈ S, ∀ T, P T → ¬ S.erase p ⊆ T)
    (full : Fit G (a + (pt x + pt y)) S i) :
    Good K G S (i+1) := by
  constructor
  · intro j k eq le
    have eq' := Nat.succ.inj eq
    subst j
    obtain ⟨d,h,g⟩ := padding e hx hy (k-i)
    refine ⟨a+d,tight_hom cycle ?_ ?_,on_add ha h⟩
    · rw [map_add,hd,pack_deg (k := k-i) g]
      omega
    · intro T ht
      obtain ⟨sz,f⟩ := terms _ ht
      exact ⟨sz,by simpa only [Nat.add_sub_of_le le] using pad_fit (k := k-i) f g⟩
  · intro q le
    have iq : i ≤ q := by omega
    obtain ⟨d,h,g⟩ := padding e hx hy (q-i)
    let b := a + (pt x + pt y) + d
    have onB : On b S := on_add (on_add ha (on_add (on_pt hx) (on_pt hy))) h
    have deg : b.degree = 2*q+i+2 := by
      unfold b
      rw [map_add, map_add, hd, pack_deg (k := q-i) g]
      simp [pt]
      omega
    have fs : Fit G b S q := by
      simpa only [Nat.add_sub_of_le iq] using pad_fit (k := q-i) full g
    have cap (T : Support n) (sz : T.card = i+1) (l) (f : Fit G b T l) : l ≤ q := by
      have := fit_deg f
      omega
    have norm : ∃ F, Frame G b S (i+1) F ∧ ∀ T, P T → F T := by
      by_cases eq : S.card = i+2
      · obtain ⟨p,hp,hole⟩ := pivot eq
        have test (l) (f : Fit G b (S.erase p) l) : Fit G b S l :=
          fit_lower fs (cap _ ((card_erase_of_mem hp).trans
            ((congrArg (fun m : ℕ => m-1) eq).trans (Nat.add_sub_cancel (i+1) 1))) l f)
        exact ⟨_,by rw [show i+1 = S.card-1 by omega]; exact frame_pivot onB hp test,hole⟩
      · exact ⟨_,frame_free G onB ((card_le_card onB).trans (by omega))
          (fun _ => ⟨x,hx⟩), fun _ _ => trivial⟩
    obtain ⟨F,frame,ok⟩ := norm
    refine ⟨S,Subset.refl _,b,F,P,Q,frame,build,?_,?_,fun T _ sz => cap T sz⟩
    · intro T ht
      exact ⟨(size T ht).1,ok T ht,fit_down fs (size T ht).2⟩
    · intro T ht
      have edge : Pack G 1 (pt x + pt y) := by simpa using Pack.step Pack.nil e
      have t := pad_fit (pad_fit (terms T ht).2 edge) g
      rw [show i+1+(q-i) = q+1 by omega] at t
      exact t

/- A class grows by common-neighbor steps. The center may lie in the
other class. Rerooting at a hole just changes the last edge choice. -/

private inductive Grow (G : SimpleGraph (Fin n)) (S : Support n) : Support n → Prop
  | start {x : Fin n} : x ∈ S → Grow G S {x}
  | add {A : Support n} {x y p : Fin n} :
      Grow G S A → x ∈ S → x ∉ A → y ∈ A → p ∈ S →
      G.Adj x p → G.Adj y p → Grow G S (insert x A)

private lemma grow_sub (h : Grow G S A) : A ⊆ S := by
  induction h with
  | start hx => exact singleton_subset_iff.mpr hx
  | add _ hx _ _ _ _ _ ih => exact insert_subset hx ih

private lemma grow_mono (h : Grow G S A) (sub : S ⊆ T) : Grow G T A := by
  induction h with
  | start hx => exact .start (sub hx)
  | add _ hx ne hy hp e g ih => exact .add ih (sub hx) ne hy (sub hp) e g

private lemma record_fit (e : G.Adj x p) (y : Fin n) :
    Fit G (pt x + pt y + pt p) {y} 1 := by
  have pack : Pack G 1 (pt x + pt p) := by simpa using Pack.step Pack.nil e
  refine ⟨pt x + pt p,pack,?_⟩
  rw [show units {y} = pt y by simp [units],add_right_comm]

private lemma records (h : Grow G S A) :
    ∃ a : Exponent n, On a S ∧ a.degree = 3*(A.card-1) ∧
      ∀ T, Hole A T → Fit G a T (A.card-1) := by
  induction h with
  | @start x _ =>
    refine ⟨0,on_zero _,by simp,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain rfl := mem_singleton.mp hy
    simpa using fit_empty (0 : Exponent n) G
  | @add A x y p h hx ne hy hp e g ih =>
    obtain ⟨a,ha,hd,fit⟩ := ih
    have pos := card_pos.mpr (show A.Nonempty from ⟨y,hy⟩)
    have sz : (insert x A).card-1 = A.card-1+1 := by rw [card_insert_of_notMem ne]; omega
    refine ⟨a + (pt x + pt y + pt p),on_add ha
      (on_add (on_add (on_pt hx) (on_pt (grow_sub h hy))) (on_pt hp)),?_,?_⟩
    · rw [map_add,hd,sz]
      simp [pt]
      omega
    · rintro _ ⟨u,hu,rfl⟩
      rw [sz]
      rcases mem_insert.mp hu with he | hu
      · subst u
        have repl : (insert x A).erase x = A.erase y ∪ {y} :=
          (erase_insert ne).trans (erase_union_eq y A hy).symm
        rw [repl]
        exact fit_add (fit _ ⟨y,hy,rfl⟩) (record_fit e y)
      · have xu : x ≠ u := fun he => ne (he.symm ▸ hu)
        rw [erase_insert_of_ne xu, ← union_singleton, add_comm (pt x) (pt y)]
        exact fit_add (fit _ ⟨u,hu,rfl⟩) (record_fit g x)

private lemma fill (f : Fit G a T i) :
    Fit G (a + (pt x + pt y)) (T ∪ {x,y}) i := by
  obtain ⟨b,h,le⟩ := f
  refine ⟨b,h,?_⟩
  intro v
  have u := le v
  simp only [Finsupp.add_apply, units_at, mem_union, mem_insert, mem_singleton,pt,
    Finsupp.single_apply] at u ⊢
  split_ifs at * <;> grind

private lemma hole_sub (h : Hole A T) : T ⊆ A := by
  obtain ⟨_,_,rfl⟩ := h
  exact erase_subset _ _

private lemma one_class (K : Type) [Field K] (h : Grow G S S)
    (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) : Good K G S S.card := by
  obtain ⟨a,ha,hd,g⟩ := records h
  have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have sz : S.card-1+1 = S.card := by omega
  have full := fill (x := x) (y := y) (g _ ⟨x,hx,rfl⟩)
  rw [show S.erase x ∪ {x,y} = S by grind] at full
  have terms (T) (ht : Hole S T) : T.card = S.card-1 ∧ Fit G a T (S.card-1) := by
    refine ⟨?_,g _ ht⟩
    obtain ⟨u,hu,rfl⟩ := ht
    exact card_erase_of_mem hu
  have t := seed e hx hy ha hd (by omega) (holes_ext K ⟨x,hx⟩) terms
    (delta_ext K S) (by rintro _ rfl; exact ⟨sz.symm,Subset.refl _⟩) (by intro he; omega) full
  rwa [sz] at t

private lemma two_classes (K : Type) [Field K] (dis : Disjoint A D)
    (ga : Grow G (A ∪ D) A) (gd : Grow G (A ∪ D) D)
    (hx : x ∈ A) (hy : y ∈ D) (e : G.Adj x y) :
    Good K G (A ∪ D) ((A ∪ D).card-1) := by
  obtain ⟨a,ha,da,fa⟩ := records (S := A ∪ D) (A := A) ga
  obtain ⟨b,hb,db,fb⟩ := records (S := A ∪ D) (A := D) gd
  let i := A.card-1 + (D.card-1)
  have pa := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have pd := card_pos.mpr (show D.Nonempty from ⟨y,hy⟩)
  have sz : (A ∪ D).card = i+2 := by rw [card_union_of_disjoint dis]; unfold i; omega
  have deg : (a+b).degree = 3*i := by
    rw [map_add, da, db]
    exact (Nat.mul_add 3 (A.card-1) (D.card-1)).symm
  let P := JoinF (Hole A) (fun T => T = D)
  let Q := JoinF (Hole A) (Hole D)
  have cycle : Extends K (A ∪ D) Q (fun _ => False) := by
    intro z nz az
    obtain ⟨w,nw,cw,dw⟩ := join_ext dis (holes_ext K ⟨x,hx⟩)
      (holes_ext K ⟨y,hy⟩) (fun _ h => hole_sub h) z nz az
    refine ⟨w,nw,cw,?_⟩
    intro T h
    obtain ⟨U,V,g,rfl⟩ := dw T h
    refine ⟨U,V,?_,rfl⟩
    rcases g with g | ⟨g,_⟩
    · exact .inl g
    · rcases g with ⟨_,_,h,_⟩ | ⟨_,_,_,h,_⟩ <;> contradiction
  have build : Extends K (A ∪ D) P Q := by
    intro z nz az
    obtain ⟨w,nw,cw,dw⟩ := join_ext dis (holes_ext K ⟨x,hx⟩)
      (delta_ext K D) (fun T eq => (show T = D from eq).le) z nz az
    refine ⟨w,nw,cw,?_⟩
    intro T h
    obtain ⟨U,V,g,rfl⟩ := dw T h
    refine ⟨U,V,?_,rfl⟩
    rcases g with g | ⟨g,c⟩
    · exact .inl g
    · rcases g with ⟨_,_,h,_⟩ | g
      · contradiction
      · exact .inr ⟨g,c⟩
  have terms : ∀ T, Q T → T.card = i ∧ Fit G (a+b) T i := by
    rintro _ ⟨U,V,u,v,rfl⟩
    refine ⟨?_,fit_add (fa _ u) (fb _ v)⟩
    rw [card_union_of_disjoint (Disjoint.mono (hole_sub u) (hole_sub v) dis)]
    obtain ⟨l,hl,rfl⟩ := u
    obtain ⟨m,hm,rfl⟩ := v
    exact congrArg₂ (· + ·) (card_erase_of_mem hl) (card_erase_of_mem hm)
  have size : ∀ T, P T → T.card = i+1 ∧ T ⊆ A ∪ D := by
    rintro T ⟨U,V,u,hv,ht⟩
    rw [ht,hv]
    refine ⟨?_,union_subset_union (hole_sub u) (Subset.refl _)⟩
    rw [card_union_of_disjoint (Disjoint.mono_left (hole_sub u) dis)]
    obtain ⟨l,hl,rfl⟩ := u
    rw [card_erase_of_mem hl]
    unfold i
    omega
  have pivot : ∀ T, P T → ¬ (A ∪ D).erase y ⊆ T := by
    rintro T ⟨U,V,⟨l,hl,hu⟩,hv,ht⟩
    rw [ht,hu,hv]
    have out := disjoint_left.mp dis hl
    have ne : l ≠ y := fun he => out (he.symm ▸ hy)
    intro sub
    have hit := sub (mem_erase.mpr ⟨ne,mem_union_left D hl⟩)
    exact out ((mem_union.mp hit).resolve_left (notMem_erase l A))
  have full := fill (x := x) (y := y) (fit_add (fa _ ⟨x,hx,rfl⟩) (fb _ ⟨y,hy,rfl⟩))
  rw [show A.erase x ∪ D.erase y ∪ {x,y} = A ∪ D by grind] at full
  have t := seed e (mem_union_left D hx) (mem_union_right A hy) (on_add ha hb)
    deg sz.le cycle terms build size (fun _ => ⟨y,mem_union_right _ hy,pivot⟩) full
  rw [show (A ∪ D).card-1 = i+1 by omega]
  exact t

/- Connected blocks and their prefixes. -/

private def Conn (G : SimpleGraph (Fin n)) (S : Support n) :=
  ∀ A : Support n, A ⊆ S → A.Nonempty → A ≠ S →
    ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ G.Adj x y

private lemma first_edge (h : Conn G S) (sz : 1 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x,hx,y,hy,_,e⟩ := h {p} (singleton_subset_iff.mpr hp) (singleton_nonempty _)
    (by intro eq; rw [← eq,card_singleton] at sz; omega)
  exact ⟨x,singleton_subset_iff.mpr hp hx,y,hy,e⟩

private lemma closed_all (h : Conn G S) (sub : A ⊆ S) (hn : A.Nonempty)
    (closed : ∀ x ∈ A, ∀ y ∈ S, G.Adj x y → y ∈ A) : A = S := by
  by_contra ne
  obtain ⟨x,hx,y,hy,ny,e⟩ := h A sub hn ne
  exact ny (closed x hx y hy e)

private lemma odd_grow (h : Conn G S) (hn : S.Nonempty) (bad : ¬ Bip G S) :
    Grow G S S := by
  let p : Fin n := Classical.choose hn
  have hp : p ∈ S := Classical.choose_spec hn
  let E := univ.filter (Grow G S)
  have root : {p} ∈ E := mem_filter.mpr ⟨mem_univ _,Grow.start hp⟩
  obtain ⟨A,ha,maximal⟩ := exists_max_image E card ⟨{p},root⟩
  have ga : Grow G S A := (mem_filter.mp ha).2
  have sub := grow_sub ga
  have pos : A.Nonempty := card_pos.mp (lt_of_lt_of_le
    (card_pos.mpr (singleton_nonempty p)) (maximal {p} root))
  let N := S.filter fun y => ∃ x ∈ A, G.Adj x y
  have near (x) (hx : x ∈ A) (y) (hy : y ∈ S) (e : G.Adj x y) : y ∈ N :=
    mem_filter.mpr ⟨hy,x,hx,e⟩
  have back (y) (hy : y ∈ N) (x) (hx : x ∈ S) (e : G.Adj y x) : x ∈ A := by
    by_contra ne
    obtain ⟨ys,u,hu,g⟩ := mem_filter.mp hy
    have le := maximal (insert x A)
      (mem_filter.mpr ⟨mem_univ _,Grow.add ga hx ne hu ys e.symm g⟩)
    rw [card_insert_of_notMem ne] at le
    omega
  have cover : A ∪ N = S := by
    apply closed_all h (union_subset sub (filter_subset _ _)) (pos.mono subset_union_left)
    intro x hx y hy e
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_right _ (near _ hx _ hy e)
    · exact mem_union_left _ (back _ hx _ hy e)
  by_cases dj : Disjoint A N
  · exfalso
    apply bad
    refine ⟨A,N,cover,dj,?_⟩
    intro x hx y hy e
    rcases mem_union.mp (show x ∈ A ∪ N by rwa [cover]) with u|u
    · exact .inl ⟨u,near _ u _ hy e⟩
    · exact .inr ⟨back _ u _ hy e,u⟩
  · obtain ⟨x,hx,nx⟩ := not_disjoint_iff.mp dj
    have both : A ∩ N = S := by
      apply closed_all h (inter_subset_left.trans sub) ⟨x,mem_inter.mpr ⟨hx,nx⟩⟩
      intro u hu v hv e
      exact mem_inter.mpr ⟨back _ (mem_inter.mp hu).2 _ hv e,near _ (mem_inter.mp hu).1 _ hv e⟩
    have eq : A = S := Subset.antisymm sub (by rw [← both]; exact inter_subset_left)
    simpa only [eq] using ga

private structure Pairing (G : SimpleGraph (Fin n)) (A D : Support n) : Prop where
  dis : Disjoint A D
  left : Grow G (A ∪ D) A
  right : Grow G (A ∪ D) D
  neighbors : ∀ x ∈ A, ∃ y ∈ D, G.Adj x y
  reverse : ∀ y ∈ D, ∃ x ∈ A, G.Adj y x
  live : A.Nonempty
  other : D.Nonempty

private lemma swap_pair (h : Pairing G A D) : Pairing G D A :=
  ⟨h.dis.symm,by rw [union_comm]; exact h.right,by rw [union_comm]; exact h.left,
    h.reverse,h.neighbors,h.other,h.live⟩

private lemma extend_pair (h : Pairing G A D) (hx : x ∈ A) (ne : y ∉ A ∪ D)
    (e : G.Adj x y) : Pairing G A (insert y D) := by
  let v := Classical.choose (h.neighbors x hx)
  have hv : v ∈ D ∧ G.Adj x v := Classical.choose_spec (h.neighbors x hx)
  have sub : A ∪ D ⊆ A ∪ insert y D := union_subset_union (Subset.refl _) (subset_insert _ _)
  refine ⟨?_,grow_mono h.left sub,.add (grow_mono h.right sub) (by simp)
    (fun a => ne (mem_union_right _ a)) hv.1 (mem_union_left _ hx) e.symm hv.2.symm,
    ?_,?_,h.live,h.other.mono (subset_insert _ _)⟩
  · exact disjoint_insert_right.mpr ⟨fun hy => ne (mem_union_left D hy),h.dis⟩
  · intro u hu
    obtain ⟨w,hw,b⟩ := h.neighbors _ hu
    exact ⟨w,mem_insert_of_mem hw,b⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨x,hx,e.symm⟩
    · exact h.reverse _ hu

private lemma prefixes (h : Conn G S) (pos : 0 < r) (le : r < S.card) :
    ∃ A D, Pairing G A D ∧ A ∪ D ⊆ S ∧ (A ∪ D).card = r+1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases z : r = 0
    · subst r
      obtain ⟨x,hx,y,hy,e⟩ := first_edge h le
      have dis : Disjoint ({x} : Support n) {y} :=
        disjoint_singleton_left.mpr (notMem_singleton.mpr e.ne)
      refine ⟨{x},{y},?_,union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy),?_⟩
      · exact ⟨dis,.start (by simp),.start (by simp),
          by simpa using e,by simpa using e.symm,singleton_nonempty _,singleton_nonempty _⟩
      · rw [card_union_of_disjoint dis,card_singleton,card_singleton]
    obtain ⟨A,D,g,sub,sz⟩ := ih (by omega) (by omega)
    obtain ⟨x,hx,y,hy,ne,e⟩ := h _ sub (g.live.mono subset_union_left)
      (by intro eq; rw [eq] at sz; omega)
    have sub' := insert_subset hy sub
    have sz' := card_insert_of_notMem ne
    rcases mem_union.mp hx with hx|hx
    · refine ⟨A,insert y D,extend_pair g hx ne e,?_⟩
      rw [show A ∪ insert y D = insert y (A ∪ D) by grind,sz',sz]
      exact ⟨sub',rfl⟩
    · refine ⟨insert y A,D,swap_pair (extend_pair (swap_pair g) hx (by rwa [union_comm]) e),?_⟩
      rw [show insert y A ∪ D = insert y (A ∪ D) by grind,sz',sz]
      exact ⟨sub',rfl⟩

private def rank (G : SimpleGraph (Fin n)) (S : Support n) :=
  if Bip G S then S.card-1 else S.card

private lemma block_good (K : Type) [Field K] (h : Conn G S) (pos : 0 < r)
    (le : r ≤ rank G S) : Good K G S r := by
  by_cases small : r < S.card
  · obtain ⟨A,D,g,sub,sz⟩ := prefixes h pos small
    obtain ⟨x,hx⟩ := g.live
    obtain ⟨y,hy,e⟩ := g.neighbors _ hx
    have t := two_classes K g.dis g.left g.right hx hy e
    rw [sz,Nat.add_sub_cancel] at t
    exact good_mono t sub
  unfold rank at le
  split_ifs at le with bip
  · omega
  have sz : 1 < S.card := by
    by_contra! one
    apply bip
    refine ⟨S,∅,union_empty _,by simp,?_⟩
    intro x hx y hy e
    exact (e.ne (card_le_one.mp one x hx y hy)).elim
  obtain ⟨x,hx,y,hy,e⟩ := first_edge h sz
  rw [show r = S.card by omega]
  exact one_class K (odd_grow h ⟨x,hx⟩ bip) hx hy e

private lemma block_frame (hn : S.Nonempty) (ha : On a S) :
    ∃ F, Frame G a S (rank G S) F := by
  unfold rank
  split_ifs with bip
  · by_cases eq : a.support = S
    · obtain ⟨p,hp,test⟩ := bip_pivot bip hn eq
      exact ⟨_,frame_pivot ha hp test⟩
    · have lt := card_lt_card (show a.support ⊂ S from ⟨ha,fun e => eq (Subset.antisymm ha e)⟩)
      exact ⟨_,frame_free G ha (by omega) (fun _ => hn)⟩
  · exact ⟨_,frame_free G ha (card_le_card ha) (fun _ => hn)⟩

/- The recursive computation counts one less vertex for each bipartite
component, including isolated vertices whose contribution is zero. -/

private structure Threshold (K : Type) [Field K] (G : SimpleGraph (Fin n))
    (S : Support n) (r : ℕ) : Prop where
  upperFrame : ∀ a, On a S → ∃ F, Frame G a S r F
  lower : ∀ i, 0 < i → i ≤ r → Good K G S i

private lemma threshold_join (h : Sep G A B) (u : Threshold K G A r)
    (v : Threshold K G B s) : Threshold K G (A ∪ B) (r+s) := by
  constructor
  · intro a ha
    let b := a.filter (· ∈ A)
    let d := a.filter (· ∈ B)
    have hb : On b A := by
      intro x hx
      simp only [b,Finsupp.support_filter] at hx
      exact (mem_filter.mp hx).2
    have hd : On d B := by
      intro x hx
      simp only [d,Finsupp.support_filter] at hx
      exact (mem_filter.mp hx).2
    obtain ⟨F,f⟩ := u.upperFrame b hb
    obtain ⟨H,g⟩ := v.upperFrame d hd
    have eq : b+d = a := by
      ext x
      simp only [b,d,Finsupp.add_apply,Finsupp.filter_apply]
      by_cases hx : x ∈ A
      · simp [hx,disjoint_left.mp h.1 hx]
      · by_cases hy : x ∈ B
        · simp [hx,hy]
        · simp [hx,hy,off ha (show x ∉ A ∪ B by simp [hx,hy])]
    have fg := frame_join h f g
    rw [eq] at fg
    exact ⟨_,fg⟩
  · intro i pos le
    by_cases l : i ≤ r
    · exact good_mono (u.lower i pos l) subset_union_left
    by_cases z : r = 0
    · exact good_mono (v.lower i pos (by omega)) subset_union_right
    have g := good_join h (u.lower r (by omega) le_rfl)
      (v.lower (i-r) (by omega) (by omega)) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : r ≤ i)] at g

private lemma threshold (K : Type) [Field K] (G : SimpleGraph (Fin n)) (S : Support n) :
    ∃ r, Threshold K G S r := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · refine ⟨0,?_,by intro i pos le; omega⟩
      intro a ha
      exact ⟨_,frame_free G ha (by simpa using card_le_card ha) (by intro pos; omega)⟩
    by_cases conn : Conn G S
    · exact ⟨rank G S,fun _ ha => block_frame hn ha,fun _ pos le => block_good K conn pos le⟩
    unfold Conn at conn
    push Not at conn
    obtain ⟨A,sub,ne,proper,cut⟩ := conn
    have h : Sep G A (S \ A) := by
      refine ⟨disjoint_left.mpr (by grind),?_⟩
      intro x hx y hy
      exact cut x hx y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    obtain ⟨r,u⟩ := ih A ⟨sub,fun g => proper (Subset.antisymm sub g)⟩
    obtain ⟨s,v⟩ := ih (S \ A) ⟨sdiff_subset,by
      obtain ⟨x,hx⟩ := ne
      exact fun g => (mem_sdiff.mp (g (sub hx))).2 hx⟩
    have g := threshold_join h u v
    rw [show A ∪ (S \ A) = S by grind] at g
    exact ⟨_,g⟩

private lemma criterion (t : Threshold K G S r) (hi : 0 < i) (hk : i ≤ k) :
    ExistsAt K G S i k ↔ i < r := by
  constructor
  · rintro ⟨a,h,ha⟩
    obtain ⟨_,f⟩ := t.upperFrame a ha
    exact upper f hi h
  · intro lt
    exact (t.lower (i+1) (Nat.succ_pos _) lt).tight i k rfl hk

end
end PackingThreshold

open PackingThreshold in
theorem OMA.solution : OMA.R_arxiv_2501_07319_R1_H2_R1_H3_R1.H1 := by
  intro n K inst G i k _ hi _ hk _ S
  obtain ⟨_,t⟩ := threshold K G S
  exact (criterion t (by omega) hk).trans
    (criterion t (by omega) (hk.trans (Nat.le_succ k))).symm
