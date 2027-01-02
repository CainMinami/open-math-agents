-- Credit: @CainMinami
import OMAReductions.R_arxiv_2303_12046_R3_H2_R1

namespace OMA.Proof_arxiv_2303_12046_R3_H2_R1_H1

open SimpleGraph Filter Set OMA.S_arxiv_2303_12046 OMA.R_arxiv_2303_12046_R3_H2_R1
open scoped Topology

/-! ### Section 1: Probability and expectation toolkit for G(n,p) -/

private noncomputable def gWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeSet.ncard * (1 - p) ^ (n.choose 2 - G.edgeSet.ncard)

private noncomputable def gExpect (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), gWeight n p G * f G

private noncomputable def ind {α : Type*} (S : Set α) (x : α) : ℝ :=
  open Classical in if x ∈ S then 1 else 0

private noncomputable def topEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  open Classical in (⊤ : SimpleGraph (Fin n)).edgeFinset

private lemma gWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : SimpleGraph (Fin n)) : 0 ≤ gWeight n p G :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma sum_gWeight (n : ℕ) (p : ℝ) :
    ∑ G : SimpleGraph (Fin n), gWeight n p G = 1 := by
  have h := normalize n p
  unfold prob at h
  simpa [gWeight] using h

private lemma prob_eq_gExpect (n : ℕ) (p : ℝ) (S : Set (SimpleGraph (Fin n))) :
    prob n p S = gExpect n p (ind S) := by
  unfold prob gExpect gWeight ind
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  by_cases hG : G ∈ S <;> simp [hG]

private lemma gExpect_add (n : ℕ) (p : ℝ) (f g : SimpleGraph (Fin n) → ℝ) :
    gExpect n p (fun G => f G + g G) = gExpect n p f + gExpect n p g := by
  simp only [gExpect, mul_add, Finset.sum_add_distrib]

private lemma gExpect_sub (n : ℕ) (p : ℝ) (f g : SimpleGraph (Fin n) → ℝ) :
    gExpect n p (fun G => f G - g G) = gExpect n p f - gExpect n p g := by
  simp only [gExpect, mul_sub, Finset.sum_sub_distrib]

private lemma gExpect_const (n : ℕ) (p c : ℝ) :
    gExpect n p (fun _ => c) = c := by
  simp only [gExpect, ← Finset.sum_mul, sum_gWeight, one_mul]

private lemma gExpect_sum {ι : Type*} (n : ℕ) (p : ℝ) (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → ℝ) :
    gExpect n p (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, gExpect n p (f i) := by
  simp only [gExpect, Finset.mul_sum]
  exact Finset.sum_comm

private lemma gExpect_le_gExpect {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : SimpleGraph (Fin n) → ℝ} (h : ∀ G, f G ≤ g G) :
    gExpect n p f ≤ gExpect n p g :=
  Finset.sum_le_sum (fun G _ => mul_le_mul_of_nonneg_left (h G) (gWeight_nonneg hp0 hp1 G))

private lemma prob_compl (n : ℕ) (p : ℝ) (S : Set (SimpleGraph (Fin n))) :
    prob n p Sᶜ = 1 - prob n p S := by
  rw [prob_eq_gExpect, prob_eq_gExpect]
  have h1 : gExpect n p (ind Sᶜ) + gExpect n p (ind S) = 1 := by
    rw [← gExpect_add]
    have hfun : (fun G => ind Sᶜ G + ind S G) = (fun _ => (1 : ℝ)) := by
      ext G
      unfold ind
      by_cases hG : G ∈ S <;> simp [hG]
    rw [hfun, gExpect_const]
  linarith

private lemma prob_union_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S T : Set (SimpleGraph (Fin n))) :
    prob n p (S ∪ T) ≤ prob n p S + prob n p T := by
  rw [prob_eq_gExpect, prob_eq_gExpect, prob_eq_gExpect, ← gExpect_add]
  apply gExpect_le_gExpect hp0 hp1
  intro G
  unfold ind
  by_cases hS : G ∈ S <;> by_cases hT : G ∈ T <;> simp [hS, hT]

private lemma prob_biUnion_le {ι : Type*} {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (S : ι → Set (SimpleGraph (Fin n))) :
    prob n p (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, prob n p (S i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [prob]
  | insert a t ha ih =>
    have hset : (⋃ i ∈ insert a t, S i) = S a ∪ (⋃ i ∈ t, S i) := by
      ext G; simp
    rw [hset, Finset.sum_insert ha]
    exact (prob_union_le hp0 hp1 _ _).trans (add_le_add (le_refl _) ih)

private lemma prob_markov {n : ℕ} {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c)
    {S : Set (SimpleGraph (Fin n))} {f : SimpleGraph (Fin n) → ℝ}
    (hf : ∀ G, 0 ≤ f G) (hS : ∀ G ∈ S, c ≤ f G) :
    prob n p S ≤ gExpect n p f / c := by
  rw [le_div_iff₀ hc, prob_eq_gExpect]
  have h1 : gExpect n p (ind S) * c = gExpect n p (fun G => ind S G * c) := by
    simp only [gExpect, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun G _ => by ring)
  rw [h1]
  apply gExpect_le_gExpect hp0 hp1
  intro G
  unfold ind
  by_cases hG : G ∈ S
  · simp [hG, hS G hG]
  · simp [hG, hf G]

private lemma powerset_weight_sum {α : Type*} [DecidableEq α] (p : ℝ) (A : Finset α) :
    ∑ t ∈ A.powerset, p ^ t.card * (1 - p) ^ (A \ t).card = 1 := by
  simpa using (Finset.prod_add (fun _ => p) (fun _ => 1 - p) A).symm

private lemma powerset_split_sum {α : Type*} [DecidableEq α] (p : ℝ)
    {A B : Finset α} (hdis : Disjoint A B) (f : Finset α → Finset α → ℝ) :
    ∑ s ∈ (A ∪ B).powerset,
      p ^ s.card * (1 - p) ^ ((A ∪ B) \ s).card * f (s ∩ A) (s ∩ B) =
    ∑ t ∈ A.powerset, ∑ r ∈ B.powerset,
      (p ^ t.card * (1 - p) ^ (A \ t).card) *
      (p ^ r.card * (1 - p) ^ (B \ r).card) * f t r := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun tr _ => tr.1 ∪ tr.2) ?_ ?_ ?_ ?_
  · rintro ⟨t, r⟩ htr
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at htr
    exact Finset.mem_powerset.mpr (Finset.union_subset_union htr.1 htr.2)
  · rintro ⟨t₁, r₁⟩ h₁ ⟨t₂, r₂⟩ h₂ heq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at h₁ h₂
    have ht : t₁ = t₂ := by
      have h' := congrArg (· ∩ A) heq
      have h1 : (t₁ ∪ r₁) ∩ A = t₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁.1,
          (Finset.disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left h₁.2)), Finset.union_empty]
      have h2 : (t₂ ∪ r₂) ∩ A = t₂ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₂.1,
          (Finset.disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left h₂.2)), Finset.union_empty]
      rwa [h1, h2] at h'
    have hr : r₁ = r₂ := by
      have h' := congrArg (· ∩ B) heq
      have h1 : (t₁ ∪ r₁) ∩ B = r₁ := by
        rw [Finset.union_inter_distrib_right,
          (Finset.disjoint_iff_inter_eq_empty.mp (hdis.mono_left h₁.1)),
          Finset.inter_eq_left.mpr h₁.2, Finset.empty_union]
      have h2 : (t₂ ∪ r₂) ∩ B = r₂ := by
        rw [Finset.union_inter_distrib_right,
          (Finset.disjoint_iff_inter_eq_empty.mp (hdis.mono_left h₂.1)),
          Finset.inter_eq_left.mpr h₂.2, Finset.empty_union]
      rwa [h1, h2] at h'
    exact Prod.ext ht hr
  · intro s hs
    rw [Finset.mem_powerset] at hs
    refine ⟨(s ∩ A, s ∩ B), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hs]
  · rintro ⟨t, r⟩ htr
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at htr
    have htr_dis : Disjoint t r := hdis.mono htr.1 htr.2
    have hA_int : (t ∪ r) ∩ A = t := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr htr.1,
        (Finset.disjoint_iff_inter_eq_empty.mp (hdis.symm.mono_left htr.2)), Finset.union_empty]
    have hB_int : (t ∪ r) ∩ B = r := by
      rw [Finset.union_inter_distrib_right,
        (Finset.disjoint_iff_inter_eq_empty.mp (hdis.mono_left htr.1)),
        Finset.inter_eq_left.mpr htr.2, Finset.empty_union]
    have hdiff : (A ∪ B) \ (t ∪ r) = (A \ t) ∪ (B \ r) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hAB, hnot⟩
        push Not at hnot
        exact hAB.imp (fun hxA => ⟨hxA, hnot.1⟩) (fun hxB => ⟨hxB, hnot.2⟩)
      · rintro (⟨hxA, hxt⟩ | ⟨hxB, hxr⟩)
        · refine ⟨Or.inl hxA, ?_⟩
          rintro (h | h)
          · exact hxt h
          · exact Finset.disjoint_left.mp hdis hxA (htr.2 h)
        · refine ⟨Or.inr hxB, ?_⟩
          rintro (h | h)
          · exact Finset.disjoint_left.mp hdis (htr.1 h) hxB
          · exact hxr h
    have hdiff_dis : Disjoint (A \ t) (B \ r) :=
      hdis.mono Finset.sdiff_subset Finset.sdiff_subset
    rw [hA_int, hB_int, Finset.card_union_of_disjoint htr_dis,
      hdiff, Finset.card_union_of_disjoint hdiff_dis, pow_add, pow_add]
    ring

private lemma gExpect_edgeFinset (n : ℕ) (p : ℝ) (f : Finset (Sym2 (Fin n)) → ℝ) :
    open Classical in
    gExpect n p (fun G => f G.edgeFinset) =
    ∑ s ∈ (topEdges n).powerset,
      p ^ s.card * (1 - p) ^ (topEdges n \ s).card * f s := by
  classical
  have total : (topEdges n).card = n.choose 2 := by
    simp only [topEdges, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  unfold gExpect gWeight
  refine Finset.sum_bij (fun G _ => G.edgeFinset)
    (fun G _ => Finset.mem_powerset.mpr (edgeFinset_mono le_top)) ?_ ?_ ?_
  · exact fun _ _ _ _ he => edgeFinset_inj.mp he
  · intro t ht
    refine ⟨fromEdgeSet (↑t : Set (Sym2 (Fin n))), Finset.mem_univ _, ?_⟩
    have sub : (↑t : Set (Sym2 (Fin n))) ⊆ Sym2.diagSetᶜ := by
      rw [← edgeSet_top, ← coe_edgeFinset]
      exact Finset.coe_subset.mpr (Finset.mem_powerset.mp ht)
    apply Finset.coe_injective
    rw [coe_edgeFinset, edgeSet_fromEdgeSet]
    exact Set.ext fun _ => ⟨fun hh => hh.1, fun hh => ⟨hh, sub hh⟩⟩
  · intro G _
    have sub : G.edgeFinset ⊆ topEdges n := edgeFinset_mono le_top
    rw [Finset.card_sdiff_of_subset sub, total, edgeFinset_card, Set.fintypeCard_eq_ncard]

private lemma gExpect_marginal {n : ℕ} (p : ℝ) {A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ topEdges n) (f : Finset (Sym2 (Fin n)) → ℝ) :
    open Classical in
    gExpect n p (fun G => f (G.edgeFinset ∩ A)) =
    ∑ t ∈ A.powerset, p ^ t.card * (1 - p) ^ (A \ t).card * f t := by
  classical
  rw [gExpect_edgeFinset n p (fun s => f (s ∩ A))]
  have hunion : A ∪ (topEdges n \ A) = topEdges n := Finset.union_sdiff_of_subset hA
  have hdis : Disjoint A (topEdges n \ A) := Finset.disjoint_sdiff
  conv_lhs => rw [← hunion]
  have h := powerset_split_sum p hdis (fun t _ => f t)
  rw [h]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hfac : ∑ r ∈ (topEdges n \ A).powerset,
      (p ^ t.card * (1 - p) ^ (A \ t).card) *
      (p ^ r.card * (1 - p) ^ ((topEdges n \ A) \ r).card) * f t =
      (p ^ t.card * (1 - p) ^ (A \ t).card * f t) *
      ∑ r ∈ (topEdges n \ A).powerset,
        p ^ r.card * (1 - p) ^ ((topEdges n \ A) \ r).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hfac, powerset_weight_sum, mul_one]

private lemma gExpect_mul_disjoint {n : ℕ} (p : ℝ) {A B : Finset (Sym2 (Fin n))}
    (hA : A ⊆ topEdges n) (hB : B ⊆ topEdges n) (hdis : Disjoint A B)
    (f g : Finset (Sym2 (Fin n)) → ℝ) :
    open Classical in
    gExpect n p (fun G => f (G.edgeFinset ∩ A) * g (G.edgeFinset ∩ B)) =
    gExpect n p (fun G => f (G.edgeFinset ∩ A)) *
    gExpect n p (fun G => g (G.edgeFinset ∩ B)) := by
  classical
  have heq : (fun G : SimpleGraph (Fin n) => f (G.edgeFinset ∩ A) * g (G.edgeFinset ∩ B)) =
      (fun G => f ((G.edgeFinset ∩ (A ∪ B)) ∩ A) * g ((G.edgeFinset ∩ (A ∪ B)) ∩ B)) := by
    ext G
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
  rw [heq, gExpect_marginal p (Finset.union_subset hA hB) (fun s => f (s ∩ A) * g (s ∩ B)),
    powerset_split_sum p hdis (fun t r => f t * g r),
    gExpect_marginal p hA f, gExpect_marginal p hB g, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun r _ => by ring))

private lemma gExpect_prod_disjoint {n : ℕ} (p : ℝ) :
    ∀ (m : ℕ) (E : Fin m → Finset (Sym2 (Fin n)))
      (_hE : ∀ j, E j ⊆ topEdges n)
      (_hdis : Pairwise (fun i j => Disjoint (E i) (E j)))
      (h : Fin m → Finset (Sym2 (Fin n)) → ℝ),
      open Classical in
      gExpect n p (fun G => ∏ j : Fin m, h j (G.edgeFinset ∩ E j)) =
      ∏ j : Fin m, gExpect n p (fun G => h j (G.edgeFinset ∩ E j)) := by
  intro m
  induction m with
  | zero =>
    intro E _ _ h
    simp [gExpect_const]
  | succ m ih =>
    intro E hE hdis h
    classical
    let A : Finset (Sym2 (Fin n)) := Finset.univ.biUnion (fun j : Fin m => E j.castSucc)
    have hA : A ⊆ topEdges n := Finset.biUnion_subset.mpr (fun j _ => hE j.castSucc)
    have hB : E (Fin.last m) ⊆ topEdges n := hE (Fin.last m)
    have hAB : Disjoint A (E (Fin.last m)) := by
      rw [Finset.disjoint_biUnion_left]
      intro j _
      exact hdis (Fin.castSucc_ne_last j)
    have hprod : (fun G : SimpleGraph (Fin n) =>
        ∏ j : Fin (m + 1), h j (G.edgeFinset ∩ E j)) =
        (fun G => (∏ j : Fin m, h j.castSucc ((G.edgeFinset ∩ A) ∩ E j.castSucc)) *
          h (Fin.last m) (G.edgeFinset ∩ E (Fin.last m))) := by
      ext G
      rw [Fin.prod_univ_castSucc]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hsub : E j.castSucc ⊆ A :=
        Finset.subset_biUnion_of_mem (fun k : Fin m => E k.castSucc) (Finset.mem_univ j)
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
    rw [hprod, gExpect_mul_disjoint p hA hB hAB
      (fun s => ∏ j : Fin m, h j.castSucc (s ∩ E j.castSucc))
      (fun s => h (Fin.last m) s)]
    have hleft : (fun G : SimpleGraph (Fin n) =>
        ∏ j : Fin m, h j.castSucc ((G.edgeFinset ∩ A) ∩ E j.castSucc)) =
        (fun G => ∏ j : Fin m, h j.castSucc (G.edgeFinset ∩ E j.castSucc)) := by
      ext G
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have hsub : E j.castSucc ⊆ A :=
        Finset.subset_biUnion_of_mem (fun k : Fin m => E k.castSucc) (Finset.mem_univ j)
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
    rw [hleft, ih (fun j => E j.castSucc) (fun j => hE j.castSucc)
      (fun i j hij => hdis (Fin.castSucc_injective m |>.ne hij)) (fun j => h j.castSucc),
      Fin.prod_univ_castSucc]

private lemma gExpect_not_subset_indicator {n : ℕ} (p : ℝ) {A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ topEdges n) :
    open Classical in
    gExpect n p (fun G => if G.edgeFinset ∩ A = A then (0 : ℝ) else 1) = 1 - p ^ A.card := by
  classical
  have h1 : gExpect n p (fun G => if G.edgeFinset ∩ A = A then (1 : ℝ) else 0) = p ^ A.card := by
    rw [gExpect_marginal p hA (fun t => if t = A then (1 : ℝ) else 0)]
    rw [Finset.sum_eq_single A]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact (hnot (Finset.mem_powerset.mpr Subset.rfl)).elim
  have h2 : gExpect n p (fun G => if G.edgeFinset ∩ A = A then (0 : ℝ) else 1) +
      gExpect n p (fun G => if G.edgeFinset ∩ A = A then (1 : ℝ) else 0) = 1 := by
    rw [← gExpect_add]
    have hfun : (fun G : SimpleGraph (Fin n) =>
        (if G.edgeFinset ∩ A = A then (0 : ℝ) else 1) +
        (if G.edgeFinset ∩ A = A then (1 : ℝ) else 0)) = (fun _ => 1) := by
      ext G; split_ifs <;> ring
    rw [hfun, gExpect_const]
  linarith

/-! ### Section 2: Connected component minimum color class for bipartite F with 2-core -/

private noncomputable def minClass {d : ℕ} (F : SimpleGraph (Fin d))
    (C : F.ConnectedComponent) : ℕ :=
  sInf { k : ℕ | ∃ c : Fin d → Bool,
    (∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → c x ≠ c y) ∧
    {x ∈ C.supp | c x = true}.ncard = k }

private lemma exists_minClass_coloring {d : ℕ} {F : SimpleGraph (Fin d)}
    (hbip : ∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y)
    (C : F.ConnectedComponent) :
    ∃ c : Fin d → Bool, (∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → c x ≠ c y) ∧
      {x ∈ C.supp | c x = true}.ncard = minClass F C := by
  obtain ⟨c₀, hc₀⟩ := hbip
  have hne : { k : ℕ | ∃ c : Fin d → Bool,
      (∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → c x ≠ c y) ∧
      {x ∈ C.supp | c x = true}.ncard = k }.Nonempty :=
    ⟨_, c₀, fun x _ y _ hxy => hc₀ x y hxy, rfl⟩
  exact Nat.sInf_mem hne

private lemma minClass_le_true {d : ℕ} {F : SimpleGraph (Fin d)} {C : F.ConnectedComponent}
    {c : Fin d → Bool} (hc : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → c x ≠ c y) :
    minClass F C ≤ {x ∈ C.supp | c x = true}.ncard :=
  Nat.sInf_le ⟨c, hc, rfl⟩

private lemma minClass_le_false {d : ℕ} {F : SimpleGraph (Fin d)} {C : F.ConnectedComponent}
    {c : Fin d → Bool} (hc : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → c x ≠ c y) :
    minClass F C ≤ {x ∈ C.supp | c x = false}.ncard := by
  have hc' : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → (!c x) ≠ (!c y) := by
    intro x hx y hy hxy heq
    exact hc x hx y hy hxy (by cases h1 : c x <;> cases h2 : c y <;> simp_all)
  have h := minClass_le_true hc'
  have hset : {x ∈ C.supp | (!c x) = true} = {x ∈ C.supp | c x = false} := by
    ext x; cases hx : c x <;> simp [hx]
  rwa [hset] at h

private lemma exists_max_minClass {d : ℕ} {F : SimpleGraph (Fin d)}
    (hcore : ∃ T : Set (Fin d), T.Nonempty ∧
      ∀ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, F.Adj x y ∧ F.Adj x z ∧ y ≠ z)
    (hbip : ∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y) :
    ∃ C : F.ConnectedComponent,
      2 ≤ minClass F C ∧ (∀ D : F.ConnectedComponent, minClass F D ≤ minClass F C) ∧
      2 * minClass F C ≤ d := by
  classical
  obtain ⟨T, ⟨x₀, hx₀⟩, hT⟩ := hcore
  let C₀ : F.ConnectedComponent := F.connectedComponentMk x₀
  have hC₀ : 2 ≤ minClass F C₀ := by
    obtain ⟨c, hc, hcard⟩ := exists_minClass_coloring hbip C₀
    rw [← hcard]
    obtain ⟨y, hyT, z, hzT, hxy, hxz, hyz⟩ := hT x₀ hx₀
    obtain ⟨u, huT, v, hvT, hyu, hyv, huv⟩ := hT y hyT
    have hx₀C : x₀ ∈ C₀.supp := rfl
    have hyC : y ∈ C₀.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hxy.reachable.symm)
    have hzC : z ∈ C₀.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hxz.reachable.symm)
    have huC : u ∈ C₀.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (hxy.reachable.trans hyu.reachable).symm)
    have hvC : v ∈ C₀.supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (hxy.reachable.trans hyv.reachable).symm)
    have hcy : c x₀ ≠ c y := hc x₀ hx₀C y hyC hxy
    have hcz : c x₀ ≠ c z := hc x₀ hx₀C z hzC hxz
    have hcu : c y ≠ c u := hc y hyC u huC hyu
    have hcv : c y ≠ c v := hc y hyC v hvC hyv
    cases hcx : c x₀
    · have hyt : c y = true := by cases hy' : c y <;> simp_all
      have hzt : c z = true := by cases hz' : c z <;> simp_all
      have hsub : ({y, z} : Set (Fin d)) ⊆ {x ∈ C₀.supp | c x = true} := by
        intro w hw
        rcases hw with rfl | rfl
        · exact ⟨hyC, hyt⟩
        · exact ⟨hzC, hzt⟩
      have h2 : ({y, z} : Set (Fin d)).ncard = 2 := Set.ncard_pair hyz
      linarith [Set.ncard_le_ncard hsub]
    · have hyf : c y = false := by cases hy' : c y <;> simp_all
      have hut : c u = true := by cases hu' : c u <;> simp_all
      have hvt : c v = true := by cases hv' : c v <;> simp_all
      have hsub : ({u, v} : Set (Fin d)) ⊆ {x ∈ C₀.supp | c x = true} := by
        intro w hw
        rcases hw with rfl | rfl
        · exact ⟨huC, hut⟩
        · exact ⟨hvC, hvt⟩
      have h2 : ({u, v} : Set (Fin d)).ncard = 2 := Set.ncard_pair huv
      linarith [Set.ncard_le_ncard hsub]
  have hne : (Finset.univ : Finset F.ConnectedComponent).Nonempty := ⟨C₀, Finset.mem_univ _⟩
  obtain ⟨C, _, hCmax⟩ := Finset.exists_max_image Finset.univ (minClass F) hne
  refine ⟨C, hC₀.trans (hCmax C₀ (Finset.mem_univ _)), fun D => hCmax D (Finset.mem_univ _), ?_⟩
  obtain ⟨c, hc, hcard⟩ := exists_minClass_coloring hbip C
  have hfalse := minClass_le_false hc
  have hunion : {x ∈ C.supp | c x = true} ∪ {x ∈ C.supp | c x = false} = C.supp := by
    ext x
    cases hx : c x <;> simp [hx]
  have hdis : Disjoint {x ∈ C.supp | c x = true} {x ∈ C.supp | c x = false} := by
    rw [Set.disjoint_left]; intro x hx1 hx2; simp_all
  have hsum := Set.ncard_union_eq hdis
  rw [hunion, hcard] at hsum
  have hCd : C.supp.ncard ≤ d := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (subset_univ C.supp)
  omega

/-! ### Section 3: Deterministic partition, seed H₀, F-freeness, and saturation bound -/

private def Aset (d ℓ n τ : ℕ) (i : Fin τ) : Set (Fin n) :=
  { v : Fin n | d * τ + (ℓ - 1) * i.val ≤ v.val ∧ v.val < d * τ + (ℓ - 1) * (i.val + 1) }

private def Wset (d ℓ n τ : ℕ) : Set (Fin n) :=
  { v : Fin n | (d + (ℓ - 1)) * τ ≤ v.val }

private def blockVert (d ℓ n τ : ℕ) (hsize : (d + (ℓ - 1)) * τ ≤ n)
    (b : Fin τ) (x : Fin d) : Fin n :=
  ⟨d * b.val + x.val, by
    have h1 : d * b.val + x.val < d * (b.val + 1) := by nlinarith [x.isLt]
    have h2 : d * (b.val + 1) ≤ d * τ := Nat.mul_le_mul_left d b.isLt
    have h3 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
    omega⟩

private def blockInv (d n : ℕ) (hd : 0 < d) (v : Fin n) : Fin d :=
  ⟨v.val % d, Nat.mod_lt v.val hd⟩

private lemma blockInv_blockVert {d ℓ n τ : ℕ} (hd : 0 < d)
    (hsize : (d + (ℓ - 1)) * τ ≤ n) (b : Fin τ) (x : Fin d) :
    blockInv d n hd (blockVert d ℓ n τ hsize b x) = x := by
  apply Fin.ext
  simp only [blockInv, blockVert, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]

private lemma blockVert_lt {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n)
    (b : Fin τ) (x : Fin d) : (blockVert d ℓ n τ hsize b x).val < d * τ := by
  have h1 : d * b.val + x.val < d * (b.val + 1) := by nlinarith [x.isLt]
  have h2 : d * (b.val + 1) ≤ d * τ := Nat.mul_le_mul_left d b.isLt
  simpa [blockVert] using lt_of_lt_of_le h1 h2

private lemma blockVert_inj {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n) (b : Fin τ) :
    Function.Injective (blockVert d ℓ n τ hsize b) := by
  intro x y hxy
  have hv := congrArg Fin.val hxy
  simp only [blockVert] at hv
  exact Fin.ext (by omega)

private lemma blockVert_block_eq {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n)
    {b₁ b₂ : Fin τ} {x₁ x₂ : Fin d}
    (h : blockVert d ℓ n τ hsize b₁ x₁ = blockVert d ℓ n τ hsize b₂ x₂) : b₁ = b₂ := by
  have hv : d * b₁.val + x₁.val = d * b₂.val + x₂.val := congrArg Fin.val h
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : d * (b₁.val + 1) ≤ d * b₂.val := Nat.mul_le_mul_left d hlt
    nlinarith [x₁.isLt]
  · have : d * (b₂.val + 1) ≤ d * b₁.val := Nat.mul_le_mul_left d hgt
    nlinarith [x₂.isLt]

private lemma Aset_ncard {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n) (i : Fin τ) :
    (Aset d ℓ n τ i).ncard = ℓ - 1 := by
  let f : Fin (ℓ - 1) → Fin n := fun k =>
    ⟨d * τ + (ℓ - 1) * i.val + k.val, by
      have h1 : (ℓ - 1) * i.val + k.val < (ℓ - 1) * (i.val + 1) := by nlinarith [k.isLt]
      have h2 : (ℓ - 1) * (i.val + 1) ≤ (ℓ - 1) * τ := Nat.mul_le_mul_left _ i.isLt
      have h3 : d * τ + (ℓ - 1) * τ = (d + (ℓ - 1)) * τ := (Nat.add_mul d (ℓ - 1) τ).symm
      omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only [f] at hv
    exact Fin.ext (by omega)
  have hrange : f '' Set.univ = Aset d ℓ n τ i := by
    ext v
    simp only [Set.mem_image, Set.mem_univ, true_and, Aset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      simp only [f]
      have hk := k.isLt
      constructor <;> nlinarith
    · rintro ⟨hlo, hhi⟩
      have hmul : (ℓ - 1) * (i.val + 1) = (ℓ - 1) * i.val + (ℓ - 1) := by ring
      refine ⟨⟨v.val - (d * τ + (ℓ - 1) * i.val), by omega⟩, ?_⟩
      apply Fin.ext; simp only [f]; omega
  rw [← hrange, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma Aset_disjoint {d ℓ n τ : ℕ} {i j : Fin τ} (hij : i ≠ j) :
    Disjoint (Aset d ℓ n τ i) (Aset d ℓ n τ j) := by
  rw [Set.disjoint_left]
  intro v hi hj
  have hi1 := hi.1; have hi2 := hi.2; have hj1 := hj.1; have hj2 := hj.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have : (ℓ - 1) * (i.val + 1) ≤ (ℓ - 1) * j.val := Nat.mul_le_mul_left _ hlt
    omega
  · have : (ℓ - 1) * (j.val + 1) ≤ (ℓ - 1) * i.val := Nat.mul_le_mul_left _ hgt
    omega

private lemma Aset_lt_W {d ℓ n τ : ℕ} {i : Fin τ} {v : Fin n} (hv : v ∈ Aset d ℓ n τ i) :
    v.val < (d + (ℓ - 1)) * τ := by
  have h1 : (ℓ - 1) * (i.val + 1) ≤ (ℓ - 1) * τ := Nat.mul_le_mul_left _ i.isLt
  have h2 : d * τ + (ℓ - 1) * τ = (d + (ℓ - 1)) * τ := (Nat.add_mul d (ℓ - 1) τ).symm
  have h3 := hv.2
  omega

private def cov (d ℓ n τ : ℕ) (G : SimpleGraph (Fin n)) (i : Fin τ) (v : Fin n) : Prop :=
  ∀ a ∈ Aset d ℓ n τ i, G.Adj v a

private def Uset (d ℓ n τ : ℕ) (G : SimpleGraph (Fin n)) (i : Fin τ) : Set (Fin n) :=
  { v ∈ Wset d ℓ n τ | ∀ j : Fin τ, j.val < i.val → ¬ cov d ℓ n τ G j v }

private def Bset (d ℓ n τ : ℕ) (G : SimpleGraph (Fin n)) (i : Fin τ) : Set (Fin n) :=
  { v ∈ Uset d ℓ n τ G i | cov d ℓ n τ G i v }

private def Rset (d ℓ n τ : ℕ) (G : SimpleGraph (Fin n)) : Set (Fin n) :=
  { v ∈ Wset d ℓ n τ | ∀ j : Fin τ, ¬ cov d ℓ n τ G j v }

private lemma Bset_disjoint {d ℓ n τ : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin τ}
    (hij : i ≠ j) : Disjoint (Bset d ℓ n τ G i) (Bset d ℓ n τ G j) := by
  rw [Set.disjoint_left]
  intro v hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hj.1.2 i hlt hi.2
  · exact hi.1.2 j hgt hj.2

private lemma Bset_subset_Uset {d ℓ n τ : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin τ}
    (hij : i.val ≤ j.val) : Bset d ℓ n τ G j ⊆ Uset d ℓ n τ G i := by
  intro v hv
  exact ⟨hv.1.1, fun k hk => hv.1.2 k (lt_of_lt_of_le hk hij)⟩

private lemma exists_Bset_of_Rset_empty {d ℓ n τ : ℕ} (G : SimpleGraph (Fin n))
    (hR : Rset d ℓ n τ G = ∅) {v : Fin n} (hv : v ∈ Wset d ℓ n τ) :
    ∃ i : Fin τ, v ∈ Bset d ℓ n τ G i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < τ, cov d ℓ n τ G ⟨k, hk⟩ v := by
    by_contra hno
    push Not at hno
    have hvR : v ∈ Rset d ℓ n τ G := ⟨hv, fun j => hno j.val j.isLt⟩
    rw [hR] at hvR
    exact hvR
  let k := Nat.find hex
  obtain ⟨hk, hcov⟩ := Nat.find_spec hex
  refine ⟨⟨k, hk⟩, ⟨hv, ?_⟩, hcov⟩
  intro j hj hcovj
  exact Nat.find_min hex hj ⟨j.isLt, hcovj⟩

private def seedH0 {d ℓ n τ : ℕ} (F : SimpleGraph (Fin d)) (Cstar : F.ConnectedComponent)
    (hsize : (d + (ℓ - 1)) * τ ≤ n) (G : SimpleGraph (Fin n)) (b : Fin τ) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (∃ x y : Fin d, x ∉ Cstar.supp ∧ y ∉ Cstar.supp ∧ F.Adj x y ∧
      u = blockVert d ℓ n τ hsize b x ∧ v = blockVert d ℓ n τ hsize b y) ∨
    (∃ i : Fin τ, (u ∈ Aset d ℓ n τ i ∧ v ∈ Bset d ℓ n τ G i) ∨
      (u ∈ Bset d ℓ n τ G i ∧ v ∈ Aset d ℓ n τ i))
  symm := ⟨fun u v h => by
    rcases h with ⟨x, y, hx, hy, hxy, rfl, rfl⟩ | ⟨i, hAB | hBA⟩
    · exact Or.inl ⟨y, x, hy, hx, hxy.symm, rfl, rfl⟩
    · exact Or.inr ⟨i, Or.inr ⟨hAB.2, hAB.1⟩⟩
    · exact Or.inr ⟨i, Or.inl ⟨hBA.2, hBA.1⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨x, y, _, _, hxy, hu, hv⟩ | ⟨i, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩
    · exact hxy.ne (blockVert_inj hsize b (hu.symm.trans hv))
    · have h1 := Aset_lt_W hA
      have h2 : (d + (ℓ - 1)) * τ ≤ u.val := hB.1.1
      omega
    · have h1 := Aset_lt_W hA
      have h2 : (d + (ℓ - 1)) * τ ≤ u.val := hB.1.1
      omega⟩

private lemma seedH0_le {d ℓ n τ : ℕ} {F : SimpleGraph (Fin d)} {Cstar : F.ConnectedComponent}
    {hsize : (d + (ℓ - 1)) * τ ≤ n} {G : SimpleGraph (Fin n)} {b : Fin τ}
    (hb : ∀ x y : Fin d, x ≠ y → G.Adj (blockVert d ℓ n τ hsize b x) (blockVert d ℓ n τ hsize b y)) :
    seedH0 F Cstar hsize G b ≤ G := by
  intro u v h
  rcases h with ⟨x, y, _, _, hxy, rfl, rfl⟩ | ⟨i, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩
  · exact hb x y hxy.ne
  · exact (hB.2 u hA).symm
  · exact hB.2 v hA

private lemma walk_mem_closed {α β : Type*} {F : SimpleGraph α} {H : SimpleGraph β}
    (f : F.Copy H) {S : Set β} (hclosed : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    {x y : α} (w : F.Walk x y) (hx : f.toHom x ∈ S) : f.toHom y ∈ S := by
  induction w with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hclosed _ hx _ (f.toHom.map_rel hadj))

private lemma seedH0_free {d ℓ n τ : ℕ} {F : SimpleGraph (Fin d)} {Cstar : F.ConnectedComponent}
    (hbip : ∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y)
    (hℓ2 : 2 ≤ ℓ) (hℓ_eq : minClass F Cstar = ℓ)
    (hℓ_max : ∀ D : F.ConnectedComponent, minClass F D ≤ ℓ)
    (hd : 0 < d) (hsize : (d + (ℓ - 1)) * τ ≤ n)
    (G : SimpleGraph (Fin n)) (b : Fin τ) :
    ¬ F ⊑ seedH0 F Cstar hsize G b := by
  classical
  rintro ⟨f⟩
  let H0 := seedH0 F Cstar hsize G b
  let M : Finset F.ConnectedComponent := Finset.univ.filter (fun C => minClass F C = ℓ)
  have hCstar_mem : Cstar ∈ M := by simp [M, hℓ_eq]
  have hAB_closed : ∀ i : Fin τ, ∀ u ∈ Aset d ℓ n τ i ∪ Bset d ℓ n τ G i,
      ∀ v, H0.Adj u v → v ∈ Aset d ℓ n τ i ∪ Bset d ℓ n τ G i := by
    intro i u hu v huv
    have hu_ge : d * τ ≤ u.val := by
      rcases hu with hA | hB
      · exact le_trans (Nat.le_add_right _ _) hA.1
      · have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
        have h2 : (d + (ℓ - 1)) * τ ≤ u.val := hB.1.1
        omega
    rcases huv with ⟨x, _, _, _, _, rfl, _⟩ | ⟨j, ⟨hAj, hBj⟩ | ⟨hBj, hAj⟩⟩
    · exact absurd (blockVert_lt hsize b x) (by omega)
    · have hij : j = i := by
        by_contra hne
        rcases hu with hAi | hBi
        · exact Set.disjoint_left.mp (Aset_disjoint hne) hAj hAi
        · have h1 := Aset_lt_W hAj
          have h2 : (d + (ℓ - 1)) * τ ≤ u.val := hBi.1.1
          omega
      subst j; exact Or.inr hBj
    · have hij : j = i := by
        by_contra hne
        rcases hu with hAi | hBi
        · have h1 := Aset_lt_W hAi
          have h2 : (d + (ℓ - 1)) * τ ≤ u.val := hBj.1.1
          omega
        · exact Set.disjoint_left.mp (Bset_disjoint G hne) hBj hBi
      subst j; exact Or.inl hAj
  have hD_closed : ∀ D : F.ConnectedComponent, D ≠ Cstar →
      ∀ u ∈ blockVert d ℓ n τ hsize b '' D.supp,
      ∀ v, H0.Adj u v → v ∈ blockVert d ℓ n τ hsize b '' D.supp := by
    rintro D _ u ⟨a, haD, rfl⟩ v huv
    have ha_lt := blockVert_lt hsize b a
    rcases huv with ⟨x, y, _, _, hxy, hux, rfl⟩ | ⟨i, ⟨hAi, _⟩ | ⟨hBi, _⟩⟩
    · have hxa : x = a := (blockVert_inj hsize b hux).symm
      subst hxa
      have hyD : y ∈ D.supp := by
        rw [ConnectedComponent.mem_supp_iff] at haD ⊢
        rw [← haD]
        exact ConnectedComponent.eq.mpr hxy.reachable.symm
      exact ⟨y, hyD, rfl⟩
    · exact absurd hAi.1 (by omega)
    · have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
      have h2 : (d + (ℓ - 1)) * τ ≤ (blockVert d ℓ n τ hsize b a).val := hBi.1.1
      omega
  have hAB_contra : ∀ (C : F.ConnectedComponent), minClass F C = ℓ → ∀ (i : Fin τ),
      f.toHom '' C.supp ⊆ Aset d ℓ n τ i ∪ Bset d ℓ n τ G i → False := by
    intro C hCl i hsub
    let cC : Fin d → Bool := fun z => decide (f.toHom z ∈ Aset d ℓ n τ i)
    have hcC : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → cC x ≠ cC y := by
      intro x hx y hy hxy
      have hfx := hsub ⟨x, hx, rfl⟩
      have hfx_ge : d * τ ≤ (f.toHom x).val := by
        rcases hfx with hA | hB
        · exact le_trans (Nat.le_add_right _ _) hA.1
        · have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
          have h2 : (d + (ℓ - 1)) * τ ≤ (f.toHom x).val := hB.1.1
          omega
      rcases f.toHom.map_rel hxy with ⟨a, _, _, _, _, hfa, _⟩ | ⟨j, ⟨hAj, hBj⟩ | ⟨hBj, hAj⟩⟩
      · exact absurd (hfa ▸ blockVert_lt hsize b a) (by omega)
      · have hij : j = i := by
          by_contra hne
          rcases hfx with hAi | hBi
          · exact Set.disjoint_left.mp (Aset_disjoint hne) hAj hAi
          · have h1 := Aset_lt_W hAj
            have h2 : (d + (ℓ - 1)) * τ ≤ (f.toHom x).val := hBi.1.1
            omega
        rw [hij] at hAj hBj
        have hynot : f.toHom y ∉ Aset d ℓ n τ i := by
          intro hyA
          have h1 := Aset_lt_W hyA
          have h2 : (d + (ℓ - 1)) * τ ≤ (f.toHom y).val := hBj.1.1
          omega
        change decide (f.toHom x ∈ Aset d ℓ n τ i) ≠ decide (f.toHom y ∈ Aset d ℓ n τ i)
        rw [decide_eq_true hAj, decide_eq_false hynot]
        decide
      · have hij : j = i := by
          by_contra hne
          rcases hfx with hAi | hBi
          · have h1 := Aset_lt_W hAi
            have h2 : (d + (ℓ - 1)) * τ ≤ (f.toHom x).val := hBj.1.1
            omega
          · exact Set.disjoint_left.mp (Bset_disjoint G hne) hBj hBi
        rw [hij] at hAj hBj
        have hxnot : f.toHom x ∉ Aset d ℓ n τ i := by
          intro hxA
          have h1 := Aset_lt_W hxA
          have h2 : (d + (ℓ - 1)) * τ ≤ (f.toHom x).val := hBj.1.1
          omega
        change decide (f.toHom x ∈ Aset d ℓ n τ i) ≠ decide (f.toHom y ∈ Aset d ℓ n τ i)
        rw [decide_eq_false hxnot, decide_eq_true hAj]
        decide
    have hle := hCl ▸ minClass_le_true hcC
    have hsubA : f.toHom '' {z ∈ C.supp | cC z = true} ⊆ Aset d ℓ n τ i := by
      rintro _ ⟨z, ⟨_, hcz⟩, rfl⟩
      simpa [cC] using hcz
    have hcard : {z ∈ C.supp | cC z = true}.ncard ≤ ℓ - 1 := by
      rw [← Set.ncard_image_of_injective _ f.injective]
      exact (Set.ncard_le_ncard hsubA).trans (Aset_ncard hsize i).le
    omega
  have hmap : ∀ C ∈ M, ∃ D ∈ M.erase Cstar,
      f.toHom '' C.supp ⊆ blockVert d ℓ n τ hsize b '' D.supp := by
    intro C hCM
    have hCl : minClass F C = ℓ := (Finset.mem_filter.mp hCM).2
    have hedge : ∃ x₀ ∈ C.supp, ∃ y₀ ∈ C.supp, F.Adj x₀ y₀ := by
      by_contra hno
      push Not at hno
      have htriv : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → (fun _ : Fin d => false) x ≠ false := by
        intro x hx y hy hxy; exact (hno x hx y hy hxy).elim
      have hle := minClass_le_true htriv
      simp [hCl] at hle
      omega
    obtain ⟨x₀, hx₀C, y₀, hy₀C, hxy₀⟩ := hedge
    have hadj0 : H0.Adj (f.toHom x₀) (f.toHom y₀) := f.toHom.map_rel hxy₀
    rcases hadj0 with ⟨a₀, _, ha₀not, _, _, hfx₀, _⟩ | ⟨i, hAB | hBA⟩
    · let D := F.connectedComponentMk a₀
      have hDne : D ≠ Cstar := by
        intro heq
        exact ha₀not ((ConnectedComponent.mem_supp_iff Cstar a₀).mpr heq)
      have ha₀D : a₀ ∈ D.supp := rfl
      have hsub : f.toHom '' C.supp ⊆ blockVert d ℓ n τ hsize b '' D.supp := by
        rintro _ ⟨z, hzC, rfl⟩
        have hreach : F.Reachable x₀ z := by
          have hx' := (ConnectedComponent.mem_supp_iff C x₀).mp hx₀C
          have hz' := (ConnectedComponent.mem_supp_iff C z).mp hzC
          exact ConnectedComponent.eq.mp (hx'.trans hz'.symm)
        obtain ⟨w⟩ := hreach
        exact walk_mem_closed f (hD_closed D hDne) w (hfx₀ ▸ ⟨a₀, ha₀D, rfl⟩)
      obtain ⟨cD, hcD, hcDcard⟩ := exists_minClass_coloring hbip D
      let cC : Fin d → Bool := fun z => cD (blockInv d n hd (f.toHom z))
      have hψf_mem : ∀ z ∈ C.supp, blockInv d n hd (f.toHom z) ∈ D.supp := by
        intro z hzC
        obtain ⟨a, haD, hfa⟩ := hsub ⟨z, hzC, rfl⟩
        rwa [← hfa, blockInv_blockVert]
      have hψf_adj : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y →
          F.Adj (blockInv d n hd (f.toHom x)) (blockInv d n hd (f.toHom y)) := by
        intro x hxC y hyC hxy
        obtain ⟨ax, _, hax⟩ := hsub ⟨x, hxC, rfl⟩
        have hlt := blockVert_lt hsize b ax
        rcases f.toHom.map_rel hxy with ⟨x', y', _, _, hxy', hx', hy'⟩ | ⟨i, ⟨hA, _⟩ | ⟨hB, _⟩⟩
        · rw [hx', hy', blockInv_blockVert, blockInv_blockVert]; exact hxy'
        · rw [← hax] at hA; exact absurd hA.1 (by omega)
        · rw [← hax] at hB
          have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
          have h2 : (d + (ℓ - 1)) * τ ≤ (blockVert d ℓ n τ hsize b ax).val := hB.1.1
          omega
      have hcC : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → cC x ≠ cC y :=
        fun x hx y hy hxy => hcD _ (hψf_mem x hx) _ (hψf_mem y hy) (hψf_adj x hx y hy hxy)
      have hψf_inj : Set.InjOn (fun z => blockInv d n hd (f.toHom z)) C.supp := by
        intro x hx y hy heq
        obtain ⟨ax, _, hax⟩ := hsub ⟨x, hx, rfl⟩
        obtain ⟨ay, _, hay⟩ := hsub ⟨y, hy, rfl⟩
        have hax' : blockInv d n hd (f.toHom x) = ax := by rw [← hax, blockInv_blockVert]
        have hay' : blockInv d n hd (f.toHom y) = ay := by rw [← hay, blockInv_blockVert]
        have haeq : ax = ay := hax'.symm.trans (heq.trans hay')
        exact f.injective (hax.symm.trans (haeq ▸ hay))
      have himg_sub : (fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C.supp | cC z = true} ⊆
          {a ∈ D.supp | cD a = true} := by
        rintro _ ⟨z, ⟨hzC, hcz⟩, rfl⟩
        exact ⟨hψf_mem z hzC, hcz⟩
      have h1 : ℓ ≤ {z ∈ C.supp | cC z = true}.ncard := hCl ▸ minClass_le_true hcC
      have h2 : {z ∈ C.supp | cC z = true}.ncard =
          ((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C.supp | cC z = true}).ncard :=
        ((hψf_inj.mono (fun _ hz => hz.1)).ncard_image).symm
      have h3 : ((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C.supp | cC z = true}).ncard ≤
          minClass F D := by
        rw [← hcDcard]; exact Set.ncard_le_ncard himg_sub
      have hDl : minClass F D = ℓ := le_antisymm (hℓ_max D) (by omega)
      exact ⟨D, Finset.mem_erase.mpr ⟨hDne, by simp [M, hDl]⟩, hsub⟩
    · exfalso
      apply hAB_contra C hCl i
      rintro _ ⟨z, hzC, rfl⟩
      have hreach : F.Reachable x₀ z := by
        have hx' := (ConnectedComponent.mem_supp_iff C x₀).mp hx₀C
        have hz' := (ConnectedComponent.mem_supp_iff C z).mp hzC
        exact ConnectedComponent.eq.mp (hx'.trans hz'.symm)
      obtain ⟨w⟩ := hreach
      exact walk_mem_closed f (hAB_closed i) w (Or.inl hAB.1)
    · exfalso
      apply hAB_contra C hCl i
      rintro _ ⟨z, hzC, rfl⟩
      have hreach : F.Reachable x₀ z := by
        have hx' := (ConnectedComponent.mem_supp_iff C x₀).mp hx₀C
        have hz' := (ConnectedComponent.mem_supp_iff C z).mp hzC
        exact ConnectedComponent.eq.mp (hx'.trans hz'.symm)
      obtain ⟨w⟩ := hreach
      exact walk_mem_closed f (hAB_closed i) w (Or.inr hBA.1)
  let g : F.ConnectedComponent → F.ConnectedComponent := fun C =>
    if hC : C ∈ M then Classical.choose (hmap C hC) else Cstar
  have hg_mem : ∀ C ∈ M, g C ∈ M.erase Cstar := by
    intro C hC
    simp only [g, dif_pos hC]
    exact (Classical.choose_spec (hmap C hC)).1
  have hg_sub : ∀ C ∈ M, f.toHom '' C.supp ⊆ blockVert d ℓ n τ hsize b '' (g C).supp := by
    intro C hC
    simp only [g, dif_pos hC]
    exact (Classical.choose_spec (hmap C hC)).2
  have hg_inj : Set.InjOn g (M : Set F.ConnectedComponent) := by
    intro C₁ hC₁ C₂ hC₂ hgeq
    by_contra hne
    let D := g C₁
    have hDmem : D ∈ M.erase Cstar := hg_mem C₁ hC₁
    have hDl : minClass F D = ℓ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hDmem)).2
    have hsub₁ : f.toHom '' C₁.supp ⊆ blockVert d ℓ n τ hsize b '' D.supp := hg_sub C₁ hC₁
    have hsub₂ : f.toHom '' C₂.supp ⊆ blockVert d ℓ n τ hsize b '' D.supp := by
      simpa [D, hgeq] using hg_sub C₂ hC₂
    obtain ⟨cD, hcD, hcDcard⟩ := exists_minClass_coloring hbip D
    let cG : Fin d → Bool := fun z => cD (blockInv d n hd (f.toHom z))
    have hpart : ∀ C ∈ M, f.toHom '' C.supp ⊆ blockVert d ℓ n τ hsize b '' D.supp →
        ℓ ≤ ((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C.supp | cG z = true}).ncard ∧
        (fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C.supp | cG z = true} ⊆
          {a ∈ D.supp | cD a = true} := by
      intro C hCM hsub
      have hCl : minClass F C = ℓ := (Finset.mem_filter.mp hCM).2
      have hψ_mem : ∀ z ∈ C.supp, blockInv d n hd (f.toHom z) ∈ D.supp := by
        intro z hz; obtain ⟨a, haD, hfa⟩ := hsub ⟨z, hz, rfl⟩
        rwa [← hfa, blockInv_blockVert]
      have hcC : ∀ x ∈ C.supp, ∀ y ∈ C.supp, F.Adj x y → cG x ≠ cG y := by
        intro x hx y hy hxy
        obtain ⟨ax, _, hax⟩ := hsub ⟨x, hx, rfl⟩
        have hlt := blockVert_lt hsize b ax
        have hadj : F.Adj (blockInv d n hd (f.toHom x)) (blockInv d n hd (f.toHom y)) := by
          rcases f.toHom.map_rel hxy with ⟨x', y', _, _, hxy', hx', hy'⟩ | ⟨i, ⟨hA, _⟩ | ⟨hB, _⟩⟩
          · rw [hx', hy', blockInv_blockVert, blockInv_blockVert]; exact hxy'
          · rw [← hax] at hA; exact absurd hA.1 (by omega)
          · rw [← hax] at hB
            have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
            have h2 : (d + (ℓ - 1)) * τ ≤ (blockVert d ℓ n τ hsize b ax).val := hB.1.1
            omega
        exact hcD _ (hψ_mem x hx) _ (hψ_mem y hy) hadj
      have hψ_inj : Set.InjOn (fun z => blockInv d n hd (f.toHom z)) C.supp := by
        intro x hx y hy heq
        obtain ⟨ax, _, hax⟩ := hsub ⟨x, hx, rfl⟩
        obtain ⟨ay, _, hay⟩ := hsub ⟨y, hy, rfl⟩
        have haeq : ax = ay := by
          have h1 : blockInv d n hd (f.toHom x) = ax := by rw [← hax, blockInv_blockVert]
          have h2 : blockInv d n hd (f.toHom y) = ay := by rw [← hay, blockInv_blockVert]
          exact h1.symm.trans (heq.trans h2)
        exact f.injective (hax.symm.trans (haeq ▸ hay))
      refine ⟨?_, ?_⟩
      · rw [(hψ_inj.mono (fun _ hz => hz.1)).ncard_image]
        exact hCl ▸ minClass_le_true hcC
      · rintro _ ⟨z, ⟨hzC, hcz⟩, rfl⟩
        exact ⟨hψ_mem z hzC, hcz⟩
    obtain ⟨h1card, h1sub⟩ := hpart C₁ hC₁ hsub₁
    obtain ⟨h2card, h2sub⟩ := hpart C₂ hC₂ hsub₂
    have hdis : Disjoint
        ((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C₁.supp | cG z = true})
        ((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C₂.supp | cG z = true}) := by
      rw [Set.disjoint_left]
      rintro a ⟨x, ⟨hx₁, _⟩, hax⟩ ⟨y, ⟨hy₂, _⟩, hay⟩
      obtain ⟨ax', _, hfx'⟩ := hsub₁ ⟨x, hx₁, rfl⟩
      obtain ⟨ay', _, hfy'⟩ := hsub₂ ⟨y, hy₂, rfl⟩
      have h1 : ax' = a := by dsimp only at hax; rw [← hax, ← hfx', blockInv_blockVert]
      have h2 : ay' = a := by dsimp only at hay; rw [← hay, ← hfy', blockInv_blockVert]
      have hxy : x = y := f.injective (hfx'.symm.trans ((h1.trans h2.symm) ▸ hfy'))
      subst hxy
      exact hne (((ConnectedComponent.mem_supp_iff C₁ x).mp hx₁).symm.trans
        ((ConnectedComponent.mem_supp_iff C₂ x).mp hy₂))
    have hunion := Set.ncard_union_eq hdis
    have hunion_le : (((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C₁.supp | cG z = true}) ∪
        ((fun z => blockInv d n hd (f.toHom z)) '' {z ∈ C₂.supp | cG z = true})).ncard ≤
        minClass F D := by
      rw [← hcDcard]
      exact Set.ncard_le_ncard (Set.union_subset h1sub h2sub)
    omega
  have hcard_le : M.card ≤ (M.erase Cstar).card :=
    Finset.card_le_card_of_injOn g hg_mem hg_inj
  have herase : (M.erase Cstar).card = M.card - 1 := Finset.card_erase_of_mem hCstar_mem
  have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨Cstar, hCstar_mem⟩
  omega

private lemma deg_Bset_lt {d ℓ n τ : ℕ} {F : SimpleGraph (Fin d)} {Cstar : F.ConnectedComponent}
    {cstar : Fin d → Bool}
    (hℓ2 : 2 ≤ ℓ)
    (hcstar_prop : ∀ x ∈ Cstar.supp, ∀ y ∈ Cstar.supp, F.Adj x y → cstar x ≠ cstar y)
    (hcstar_card : {x ∈ Cstar.supp | cstar x = true}.ncard = ℓ)
    (hsize : (d + (ℓ - 1)) * τ ≤ n)
    {G H : SimpleGraph (Fin n)} {b : Fin τ}
    (hH0 : seedH0 F Cstar hsize G b ≤ H) (hfree : ¬ F ⊑ H)
    (i : Fin τ) {v : Fin n}
    (hvP : v ∉ blockVert d ℓ n τ hsize b '' Cstar.suppᶜ)
    (hvA : v ∉ Aset d ℓ n τ i) :
    { u ∈ Bset d ℓ n τ G i | H.Adj v u }.ncard < d := by
  classical
  by_contra hge
  push Not at hge
  let S : Set (Fin n) := { u ∈ Bset d ℓ n τ G i | H.Adj v u }
  let Lstar : Set (Fin d) := { x ∈ Cstar.supp | cstar x = true }
  let Rstar : Set (Fin d) := { x ∈ Cstar.supp | cstar x = false }
  let AiV : Set (Fin n) := insert v (Aset d ℓ n τ i)
  have hL_card : Fintype.card Lstar = Fintype.card AiV := by
    rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, hcstar_card,
      Set.ncard_insert_of_notMem hvA, Aset_ncard hsize i]
    omega
  have hR_le : Fintype.card Rstar ≤ Fintype.card S := by
    rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
    have hRd : Rstar.ncard ≤ d := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (subset_univ Rstar)
    exact hRd.trans hge
  let eL : Lstar ≃ AiV := Fintype.equivOfCardEq hL_card
  obtain ⟨eR⟩ : Nonempty (Rstar ↪ S) := Function.Embedding.nonempty_of_card_le hR_le
  let g : Fin d → Fin n := fun x =>
    if hx : x ∈ Cstar.supp then
      if hc : cstar x = true then (eL ⟨x, hx, hc⟩).val
      else (eR ⟨x, hx, by cases h : cstar x <;> simp_all⟩).val
    else blockVert d ℓ n τ hsize b x
  have hg_dis_LR : ∀ (a : AiV) (w : S), a.val ≠ w.val := by
    intro a w heq
    rcases a.property with hEqv | hA
    · rw [hEqv] at heq; exact w.property.2.ne heq
    · have h1 := Aset_lt_W hA
      have h2 : (d + (ℓ - 1)) * τ ≤ w.val.val := w.property.1.1.1
      omega
  have hg_dis_LP : ∀ (a : AiV) (y : Fin d), y ∉ Cstar.supp → a.val ≠ blockVert d ℓ n τ hsize b y := by
    intro a y hy heq
    rcases a.property with hEqv | hA
    · exact hvP ⟨y, hy, heq.symm.trans hEqv⟩
    · have hlt := blockVert_lt hsize b y
      rw [← heq] at hlt
      exact absurd hA.1 (by omega)
  have hg_dis_RP : ∀ (w : S) (y : Fin d), w.val ≠ blockVert d ℓ n τ hsize b y := by
    intro w y heq
    have hlt := blockVert_lt hsize b y
    have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
    have h2 : (d + (ℓ - 1)) * τ ≤ w.val.val := w.property.1.1.1
    rw [heq] at h2
    omega
  have hginj : Function.Injective g := by
    intro x y heq
    by_cases hx : x ∈ Cstar.supp <;> by_cases hy : y ∈ Cstar.supp
    · by_cases hcx : cstar x = true <;> by_cases hcy : cstar y = true
      · simp only [g, dif_pos hx, dif_pos hy, dif_pos hcx, dif_pos hcy] at heq
        exact congrArg Subtype.val (eL.injective (Subtype.ext heq))
      · simp only [g, dif_pos hx, dif_pos hy, dif_pos hcx, dif_neg hcy] at heq
        exact (hg_dis_LR _ _ heq).elim
      · simp only [g, dif_pos hx, dif_pos hy, dif_neg hcx, dif_pos hcy] at heq
        exact (hg_dis_LR _ _ heq.symm).elim
      · simp only [g, dif_pos hx, dif_pos hy, dif_neg hcx, dif_neg hcy] at heq
        exact congrArg Subtype.val (eR.injective (Subtype.ext heq))
    · by_cases hcx : cstar x = true
      · simp only [g, dif_pos hx, dif_neg hy, dif_pos hcx] at heq
        exact (hg_dis_LP _ y hy heq).elim
      · simp only [g, dif_pos hx, dif_neg hy, dif_neg hcx] at heq
        exact (hg_dis_RP _ y heq).elim
    · by_cases hcy : cstar y = true
      · simp only [g, dif_neg hx, dif_pos hy, dif_pos hcy] at heq
        exact (hg_dis_LP _ x hx heq.symm).elim
      · simp only [g, dif_neg hx, dif_pos hy, dif_neg hcy] at heq
        exact (hg_dis_RP _ x heq.symm).elim
    · simp only [g, dif_neg hx, dif_neg hy] at heq
      exact blockVert_inj hsize b heq
  have hgmap : ∀ {x y : Fin d}, F.Adj x y → H.Adj (g x) (g y) := by
    intro x y hxy
    have hiff : x ∈ Cstar.supp ↔ y ∈ Cstar.supp := by
      simp only [ConnectedComponent.mem_supp_iff]
      have hconn : F.connectedComponentMk x = F.connectedComponentMk y :=
        ConnectedComponent.eq.mpr hxy.reachable
      rw [hconn]
    by_cases hx : x ∈ Cstar.supp
    · have hy : y ∈ Cstar.supp := hiff.mp hx
      have hne : cstar x ≠ cstar y := hcstar_prop x hx y hy hxy
      have hLR : ∀ (a : AiV) (w : S), H.Adj a.val w.val := by
        intro a w
        rcases a.property with hEqv | hA
        · rw [hEqv]; exact w.property.2
        · exact hH0 (Or.inr ⟨i, Or.inl ⟨hA, w.property.1⟩⟩)
      by_cases hcx : cstar x = true
      · have hcy : ¬ cstar y = true := by intro h; exact hne (hcx.trans h.symm)
        simp only [g, dif_pos hx, dif_pos hy, dif_pos hcx, dif_neg hcy]
        exact hLR _ _
      · have hcy : cstar y = true := by cases h1 : cstar x <;> cases h2 : cstar y <;> simp_all
        simp only [g, dif_pos hx, dif_pos hy, dif_neg hcx, dif_pos hcy]
        exact (hLR _ _).symm
    · have hy : y ∉ Cstar.supp := fun h => hx (hiff.mpr h)
      simp only [g, dif_neg hx, dif_neg hy]
      exact hH0 (Or.inl ⟨x, y, hx, hy, hxy, rfl, rfl⟩)
  exact hfree ⟨⟨⟨g, hgmap⟩, hginj⟩⟩

private lemma edge_bound_of_seed {d ℓ n τ : ℕ} {F : SimpleGraph (Fin d)}
    {Cstar : F.ConnectedComponent} {cstar : Fin d → Bool}
    (hℓ2 : 2 ≤ ℓ) (h2ℓd : 2 * ℓ ≤ d)
    (hcstar_prop : ∀ x ∈ Cstar.supp, ∀ y ∈ Cstar.supp, F.Adj x y → cstar x ≠ cstar y)
    (hcstar_card : {x ∈ Cstar.supp | cstar x = true}.ncard = ℓ)
    (hsize : (d + (ℓ - 1)) * τ ≤ n)
    {G H : SimpleGraph (Fin n)} {b : Fin τ}
    (hH0 : seedH0 F Cstar hsize G b ≤ H) (hfree : ¬ F ⊑ H)
    (hR : Rset d ℓ n τ G = ∅) :
    H.edgeSet.ncard ≤ 2 * d * n + 6 * d * d * τ * τ + d * ∑ i : Fin τ, (Uset d ℓ n τ G i).ncard := by
  classical
  let P : Set (Fin n) := blockVert d ℓ n τ hsize b '' Cstar.suppᶜ
  let S₁ : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ∈ P)
  let S₂ : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p => p.1.val < (d + (ℓ - 1)) * τ ∧ p.2.val < (d + (ℓ - 1)) * τ)
  let S₃ : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p => ∃ i : Fin τ, p.1 ∈ Aset d ℓ n τ i ∧ p.2 ∈ Bset d ℓ n τ G i)
  let S₄ : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p => p.1.val < (d + (ℓ - 1)) * τ ∧ p.1 ∉ P ∧
      ∃ i : Fin τ, p.1 ∉ Aset d ℓ n τ i ∧ p.2 ∈ Bset d ℓ n τ G i ∧ H.Adj p.1 p.2)
  let S₅ : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun p => ∃ i : Fin τ, p.1 ∈ Uset d ℓ n τ G i ∧ p.2 ∈ Bset d ℓ n τ G i ∧ H.Adj p.1 p.2)
  let Sall : Finset (Fin n × Fin n) := S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅
  have hcover : H.edgeFinset ⊆ Sall.image (fun p => s(p.1, p.2)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := he
      simp only [Finset.mem_image]
      by_cases hxP : x ∈ P
      · exact ⟨(x, y), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [S₁, hxP])))), rfl⟩
      by_cases hyP : y ∈ P
      · exact ⟨(y, x), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [S₁, hyP])))), Sym2.eq_swap⟩
      by_cases hxW : x ∈ Wset d ℓ n τ
      · obtain ⟨i, hiB⟩ := exists_Bset_of_Rset_empty G hR hxW
        by_cases hyW : y ∈ Wset d ℓ n τ
        · obtain ⟨j, hjB⟩ := exists_Bset_of_Rset_empty G hR hyW
          rcases le_total i.val j.val with hij | hji
          · refine ⟨(y, x), Finset.mem_union_right _ ?_, Sym2.eq_swap⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,
              Bset_subset_Uset G hij hjB, hiB, hxy.symm⟩
          · refine ⟨(x, y), Finset.mem_union_right _ ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
              Bset_subset_Uset G hji hiB, hjB, hxy⟩
        · have hylt : y.val < (d + (ℓ - 1)) * τ := Nat.lt_of_not_ge hyW
          by_cases hyA : y ∈ Aset d ℓ n τ i
          · refine ⟨(y, x), Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ ?_)), Sym2.eq_swap⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hyA, hiB⟩
          · refine ⟨(y, x), Finset.mem_union_left _ (Finset.mem_union_right _ ?_), Sym2.eq_swap⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hylt, hyP, i, hyA, hiB, hxy.symm⟩
      · have hxlt : x.val < (d + (ℓ - 1)) * τ := Nat.lt_of_not_ge hxW
        by_cases hyW : y ∈ Wset d ℓ n τ
        · obtain ⟨j, hjB⟩ := exists_Bset_of_Rset_empty G hR hyW
          by_cases hxA : x ∈ Aset d ℓ n τ j
          · refine ⟨(x, y), Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ ?_)), rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hxA, hjB⟩
          · refine ⟨(x, y), Finset.mem_union_left _ (Finset.mem_union_right _ ?_), rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlt, hxP, j, hxA, hjB, hxy⟩
        · have hylt : y.val < (d + (ℓ - 1)) * τ := Nat.lt_of_not_ge hyW
          refine ⟨(x, y), Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))), rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlt, hylt⟩
  have hedge_le : H.edgeSet.ncard ≤ S₁.card + S₂.card + S₃.card + S₄.card + S₅.card := by
    have h1 : H.edgeSet.ncard = H.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
    rw [h1]
    have h2 : H.edgeFinset.card ≤ Sall.card :=
      (Finset.card_le_card hcover).trans Finset.card_image_le
    have h3 : Sall.card ≤ S₁.card + S₂.card + S₃.card + S₄.card + S₅.card := by
      dsimp only [Sall]
      have ha := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅
      have hb := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
      have hc := Finset.card_union_le (S₁ ∪ S₂) S₃
      have hd' := Finset.card_union_le S₁ S₂
      omega
    exact h2.trans h3
  have hS₁ : S₁.card ≤ d * n := by
    have hprod : S₁ = (Finset.univ.filter (fun x : Fin n => x ∈ P)) ×ˢ Finset.univ := by
      ext ⟨x, y⟩; simp [S₁]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hPcard : (Finset.univ.filter (fun x : Fin n => x ∈ P)).card ≤ d := by
      rw [show (Finset.univ.filter (fun x : Fin n => x ∈ P)).card = P.ncard by
        rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]]
      have h1 : P.ncard ≤ Cstar.suppᶜ.ncard := Set.ncard_image_le
      have h2 : Cstar.suppᶜ.ncard ≤ d := by
        simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (subset_univ Cstar.suppᶜ)
      exact h1.trans h2
    exact Nat.mul_le_mul_right n hPcard
  have hS₂ : S₂.card ≤ 4 * d * d * τ * τ := by
    let Q := Finset.univ.filter (fun x : Fin n => x.val < (d + (ℓ - 1)) * τ)
    have hprod : S₂ = Q ×ˢ Q := by ext ⟨x, y⟩; simp [S₂, Q]
    have hQ : Q.card ≤ 2 * d * τ := by
      have hQeq : Q.card ≤ (d + (ℓ - 1)) * τ := by
        have hinj : Set.InjOn (fun x : Fin n => x.val) (Q : Set (Fin n)) :=
          fun a _ b _ h => Fin.ext h
        have hsub : Finset.image (fun x : Fin n => x.val) Q ⊆
            Finset.range ((d + (ℓ - 1)) * τ) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        calc Q.card = (Q.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range ((d + (ℓ - 1)) * τ)).card := Finset.card_le_card hsub
          _ = (d + (ℓ - 1)) * τ := Finset.card_range _
      exact hQeq.trans (Nat.mul_le_mul_right τ (by omega))
    rw [hprod, Finset.card_product]
    nlinarith
  have hS₃ : S₃.card ≤ d * n := by
    have hsub : S₃ ⊆ Finset.univ.biUnion (fun i : Fin τ =>
        (Finset.univ.filter (fun x : Fin n => x ∈ Aset d ℓ n τ i)) ×ˢ
        (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i))) := by
      intro ⟨x, y⟩ hp
      obtain ⟨i, hx, hy⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩⟩
    have hle1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hA_eq : ∀ i : Fin τ,
        (Finset.univ.filter (fun x : Fin n => x ∈ Aset d ℓ n τ i)).card = ℓ - 1 := by
      intro i
      rw [show (Finset.univ.filter (fun x : Fin n => x ∈ Aset d ℓ n τ i)).card =
          (Aset d ℓ n τ i).ncard by
        rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]]
      exact Aset_ncard hsize i
    have hsum_B : ∑ i : Fin τ,
        (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i)).card ≤ n := by
      have hdisB : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin τ)))
          (fun i => Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i)) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hyi hyj
        exact Set.disjoint_left.mp (Bset_disjoint G hij)
          (Finset.mem_filter.mp hyi).2 (Finset.mem_filter.mp hyj).2
      rw [← Finset.card_biUnion hdisB]
      simpa [Fintype.card_fin] using Finset.card_le_univ
        (Finset.univ.biUnion
          (fun i : Fin τ => Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i)))
    have hstep : ∑ i : Fin τ,
        ((Finset.univ.filter (fun x : Fin n => x ∈ Aset d ℓ n τ i)) ×ˢ
         (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i))).card ≤ d * n := by
      calc ∑ i : Fin τ, _
          = ∑ i : Fin τ, (ℓ - 1) *
              (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i)).card := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.card_product, hA_eq i]
        _ = (ℓ - 1) * ∑ i : Fin τ,
              (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i)).card := by
            rw [Finset.mul_sum]
        _ ≤ d * n := Nat.mul_le_mul (by omega) hsum_B
    exact hle1.trans hstep
  have hS₄ : S₄.card ≤ 2 * d * d * τ * τ := by
    let Q := Finset.univ.filter (fun x : Fin n => x.val < (d + (ℓ - 1)) * τ)
    have hQ : Q.card ≤ 2 * d * τ := by
      have hQeq : Q.card ≤ (d + (ℓ - 1)) * τ := by
        have hinj : Set.InjOn (fun x : Fin n => x.val) (Q : Set (Fin n)) :=
          fun a _ b _ h => Fin.ext h
        have hsub : Finset.image (fun x : Fin n => x.val) Q ⊆
            Finset.range ((d + (ℓ - 1)) * τ) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        calc Q.card = (Q.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range ((d + (ℓ - 1)) * τ)).card := Finset.card_le_card hsub
          _ = (d + (ℓ - 1)) * τ := Finset.card_range _
      exact hQeq.trans (Nat.mul_le_mul_right τ (by omega))
    have hsub : S₄ ⊆ Finset.univ.biUnion (fun i : Fin τ =>
        (Q.filter (fun x => x ∉ P ∧ x ∉ Aset d ℓ n τ i)).biUnion (fun x =>
          (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).image
            (fun y => (x, y)))) := by
      intro ⟨x, y⟩ hp
      obtain ⟨hxlt, hxP, i, hxA, hyB, hxy⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlt⟩, hxP, hxA⟩,
         Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, hxy⟩, rfl⟩⟩⟩
    have hle1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hinner : ∀ i : Fin τ,
        ((Q.filter (fun x => x ∉ P ∧ x ∉ Aset d ℓ n τ i)).biUnion (fun x =>
          (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).image
            (fun y => (x, y)))).card ≤ Q.card * d := by
      intro i
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x ∈ Q.filter (fun x => x ∉ P ∧ x ∉ Aset d ℓ n τ i),
              ((Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).image
                (fun y => (x, y))).card
          ≤ ∑ _x ∈ Q.filter (fun x => x ∉ P ∧ x ∉ Aset d ℓ n τ i), d := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            obtain ⟨_, hxP, hxA⟩ := Finset.mem_filter.mp hx
            have hdeg := deg_Bset_lt hℓ2 hcstar_prop hcstar_card hsize hH0 hfree i hxP hxA
            have hcard_eq : (Finset.univ.filter (fun y : Fin n =>
                y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).card =
                { y ∈ Bset d ℓ n τ G i | H.Adj x y }.ncard := by
              rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]
            exact Finset.card_image_le.trans (hcard_eq ▸ hdeg.le)
        _ = (Q.filter (fun x => x ∉ P ∧ x ∉ Aset d ℓ n τ i)).card * d := by simp
        _ ≤ Q.card * d := Nat.mul_le_mul_right d (Finset.card_filter_le _ _)
    have hsum : ∑ i : Fin τ,
        ((Q.filter (fun x => x ∉ P ∧ x ∉ Aset d ℓ n τ i)).biUnion (fun x =>
          (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).image
            (fun y => (x, y)))).card ≤ τ * (Q.card * d) := by
      calc ∑ i : Fin τ, _ ≤ ∑ _i : Fin τ, (Q.card * d) :=
            Finset.sum_le_sum (fun i _ => hinner i)
        _ = τ * (Q.card * d) := by simp
    have hfin := hle1.trans hsum
    nlinarith
  have hS₅ : S₅.card ≤ d * ∑ i : Fin τ, (Uset d ℓ n τ G i).ncard := by
    have hsub : S₅ ⊆ Finset.univ.biUnion (fun i : Fin τ =>
        (Finset.univ.filter (fun x : Fin n => x ∈ Uset d ℓ n τ G i)).biUnion (fun x =>
          (Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).image
            (fun y => (x, y)))) := by
      intro ⟨x, y⟩ hp
      obtain ⟨i, hxU, hyB, hxy⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩,
         Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, hxy⟩, rfl⟩⟩⟩
    have hle1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.mul_sum]
    refine hle1.trans (Finset.sum_le_sum (fun i _ => ?_))
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∈ Uset d ℓ n τ G i),
            ((Finset.univ.filter (fun y : Fin n => y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).image
              (fun y => (x, y))).card
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n => x ∈ Uset d ℓ n τ G i), d := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hxU : x ∈ Uset d ℓ n τ G i := (Finset.mem_filter.mp hx).2
          have hxW : (d + (ℓ - 1)) * τ ≤ x.val := hxU.1
          have hxP : x ∉ P := by
            rintro ⟨a, _, rfl⟩
            have hlt := blockVert_lt hsize b a
            have h1 : d * τ ≤ (d + (ℓ - 1)) * τ := Nat.mul_le_mul_right τ (Nat.le_add_right d _)
            omega
          have hxA : x ∉ Aset d ℓ n τ i := fun hA => absurd (Aset_lt_W hA) (by omega)
          have hdeg := deg_Bset_lt hℓ2 hcstar_prop hcstar_card hsize hH0 hfree i hxP hxA
          have hcard_eq : (Finset.univ.filter (fun y : Fin n =>
              y ∈ Bset d ℓ n τ G i ∧ H.Adj x y)).card =
              { y ∈ Bset d ℓ n τ G i | H.Adj x y }.ncard := by
            rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]
          exact Finset.card_image_le.trans (hcard_eq ▸ hdeg.le)
      _ = (Finset.univ.filter (fun x : Fin n => x ∈ Uset d ℓ n τ G i)).card * d := by simp
      _ = d * (Uset d ℓ n τ G i).ncard := by
          rw [mul_comm, show (Finset.univ.filter (fun x : Fin n => x ∈ Uset d ℓ n τ G i)).card =
              (Uset d ℓ n τ G i).ncard by
            rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]]
  linarith

private lemma sat_le_of_good {d ℓ n τ : ℕ} {F : SimpleGraph (Fin d)}
    {Cstar : F.ConnectedComponent} {cstar : Fin d → Bool}
    (hbip : ∃ c : Fin d → Bool, ∀ x y, F.Adj x y → c x ≠ c y)
    (hℓ2 : 2 ≤ ℓ) (hℓ_eq : minClass F Cstar = ℓ)
    (hℓ_max : ∀ D : F.ConnectedComponent, minClass F D ≤ ℓ)
    (h2ℓd : 2 * ℓ ≤ d)
    (hcstar_prop : ∀ x ∈ Cstar.supp, ∀ y ∈ Cstar.supp, F.Adj x y → cstar x ≠ cstar y)
    (hcstar_card : {x ∈ Cstar.supp | cstar x = true}.ncard = ℓ)
    (hsize : (d + (ℓ - 1)) * τ ≤ n)
    {G : SimpleGraph (Fin n)} {b : Fin τ}
    (hb : ∀ x y : Fin d, x ≠ y → G.Adj (blockVert d ℓ n τ hsize b x) (blockVert d ℓ n τ hsize b y))
    (hR : Rset d ℓ n τ G = ∅) :
    sat F G ≤ 2 * d * n + 6 * d * d * τ * τ + d * ∑ i : Fin τ, (Uset d ℓ n τ G i).ncard := by
  have hd : 0 < d := by omega
  have hleG : seedH0 F Cstar hsize G b ≤ G := seedH0_le hb
  have hfree0 : ¬ F ⊑ seedH0 F Cstar hsize G b :=
    seedH0_free hbip hℓ2 hℓ_eq hℓ_max hd hsize G b
  obtain ⟨H, hH0, hHmax⟩ := Finite.exists_le_maximal
    (p := fun W : SimpleGraph (Fin n) => W ≤ G ∧ ¬ F ⊑ W) ⟨hleG, hfree0⟩
  have hsat : sat F G ≤ H.edgeSet.ncard := by
    refine Nat.sInf_le ?_
    exact ⟨H, hHmax.1.1, hHmax.1.2, fun U hu hHU hf => le_antisymm (hHmax.2 ⟨hu, hf⟩ hHU) hHU, rfl⟩
  exact hsat.trans (edge_bound_of_seed hℓ2 h2ℓd hcstar_prop hcstar_card hsize hH0 hHmax.1.2 hR)

/-! ### Section 4: Failure probability bounds and convergence to 1 -/

private def tau (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

private lemma tau_pow_four_le (n : ℕ) : (tau n) ^ 4 ≤ n := by
  have h1 : tau n * tau n ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  nlinarith

private lemma lt_succ_tau_pow_four (n : ℕ) : n < (tau n + 1) ^ 4 := by
  have h1 : Nat.sqrt n < (tau n + 1) * (tau n + 1) := Nat.lt_succ_sqrt (Nat.sqrt n)
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  nlinarith

private lemma tendsto_tau : Tendsto tau atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨M ^ 4, fun n hn => ?_⟩
  by_contra hlt
  have hle : tau n + 1 ≤ M := by omega
  have hpow : (tau n + 1) ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hle 4
  have hlt4 := lt_succ_tau_pow_four n
  omega

private noncomputable def blockEdges (d ℓ n τ : ℕ) (hsize : (d + (ℓ - 1)) * τ ≤ n)
    (b : Fin τ) : Finset (Sym2 (Fin n)) :=
  open Classical in
  ((⊤ : SimpleGraph (Fin d)).edgeFinset).image (Sym2.map (blockVert d ℓ n τ hsize b))

private lemma blockEdges_subset {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n) (b : Fin τ) :
    blockEdges d ℓ n τ hsize b ⊆ topEdges n := by
  classical
  intro e he
  simp only [blockEdges, Finset.mem_image, SimpleGraph.mem_edgeFinset] at he
  obtain ⟨e', he', rfl⟩ := he
  simp only [topEdges, SimpleGraph.mem_edgeFinset]
  induction e' using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk] at he' ⊢
    exact (blockVert_inj hsize b).ne he'

private lemma blockEdges_card {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n) (b : Fin τ) :
    (blockEdges d ℓ n τ hsize b).card = d.choose 2 := by
  classical
  unfold blockEdges
  rw [Finset.card_image_of_injective _ (Sym2.map.injective (blockVert_inj hsize b)),
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma blockEdges_disjoint {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n) :
    Pairwise (fun b₁ b₂ : Fin τ => Disjoint (blockEdges d ℓ n τ hsize b₁) (blockEdges d ℓ n τ hsize b₂)) := by
  classical
  intro b₁ b₂ hne
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [blockEdges, Finset.mem_image] at h1 h2
  obtain ⟨e₁, _, rfl⟩ := h1
  obtain ⟨e₂, _, heq⟩ := h2
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne (blockVert_block_eq hsize h).symm
      · exact hne (blockVert_block_eq hsize h).symm

private lemma blockEdges_inter_eq_iff {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n)
    (G : SimpleGraph (Fin n)) (b : Fin τ) :
    open Classical in
    (G.edgeFinset ∩ blockEdges d ℓ n τ hsize b = blockEdges d ℓ n τ hsize b) ↔
    (∀ x y : Fin d, x ≠ y → G.Adj (blockVert d ℓ n τ hsize b x) (blockVert d ℓ n τ hsize b y)) := by
  classical
  rw [Finset.inter_eq_right]
  constructor
  · intro hsub x y hxy
    have hmem : s(blockVert d ℓ n τ hsize b x, blockVert d ℓ n τ hsize b y) ∈
        blockEdges d ℓ n τ hsize b := by
      refine Finset.mem_image.mpr ⟨s(x, y), ?_, rfl⟩
      simp [hxy]
    exact (SimpleGraph.mem_edgeFinset.mp (hsub hmem))
  · intro hadj e he
    simp only [blockEdges, Finset.mem_image, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk]
      exact hadj x y he'

private lemma prob_bad1 {d ℓ n τ : ℕ} (p : ℝ) (hsize : (d + (ℓ - 1)) * τ ≤ n) :
    prob n p { G | ∀ b : Fin τ, ¬ (∀ x y : Fin d, x ≠ y →
      G.Adj (blockVert d ℓ n τ hsize b x) (blockVert d ℓ n τ hsize b y)) } =
    (1 - p ^ d.choose 2) ^ τ := by
  classical
  rw [prob_eq_gExpect]
  have hind : ind { G : SimpleGraph (Fin n) | ∀ b : Fin τ, ¬ (∀ x y : Fin d, x ≠ y →
      G.Adj (blockVert d ℓ n τ hsize b x) (blockVert d ℓ n τ hsize b y)) } =
      fun G => ∏ b : Fin τ,
        (if G.edgeFinset ∩ blockEdges d ℓ n τ hsize b = blockEdges d ℓ n τ hsize b then (0 : ℝ) else 1) := by
    ext G
    simp only [ind, Set.mem_ofPred_eq]
    by_cases hG : ∀ b : Fin τ, ¬ (∀ x y : Fin d, x ≠ y →
        G.Adj (blockVert d ℓ n τ hsize b x) (blockVert d ℓ n τ hsize b y))
    · rw [if_pos hG]
      symm
      apply Finset.prod_eq_one
      intro b _
      rw [if_neg]
      rw [blockEdges_inter_eq_iff hsize G b]
      exact hG b
    · rw [if_neg hG]
      push Not at hG
      obtain ⟨b, hb⟩ := hG
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      rw [if_pos ((blockEdges_inter_eq_iff hsize G b).mpr hb)]
  rw [hind, gExpect_prod_disjoint p τ (blockEdges d ℓ n τ hsize)
    (blockEdges_subset hsize) (blockEdges_disjoint hsize)
    (fun b s => if s = blockEdges d ℓ n τ hsize b then (0 : ℝ) else 1)]
  have hterm : ∀ b : Fin τ, gExpect n p (fun G =>
      if G.edgeFinset ∩ blockEdges d ℓ n τ hsize b = blockEdges d ℓ n τ hsize b then (0 : ℝ) else 1) =
      1 - p ^ d.choose 2 := by
    intro b
    rw [gExpect_not_subset_indicator p (blockEdges_subset hsize b), blockEdges_card hsize b]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def starEdges (d ℓ n τ : ℕ) (v : Fin n) (i : Fin τ) :
    Finset (Sym2 (Fin n)) :=
  open Classical in
  (Finset.univ.filter (fun a : Fin n => a ∈ Aset d ℓ n τ i)).image (fun a => s(v, a))

private lemma starEdges_subset {d ℓ n τ : ℕ} {v : Fin n} (hv : v ∈ Wset d ℓ n τ) (i : Fin τ) :
    starEdges d ℓ n τ v i ⊆ topEdges n := by
  classical
  intro e he
  simp only [starEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨a, ha, rfl⟩ := he
  rw [topEdges, SimpleGraph.mem_edgeFinset]
  change (⊤ : SimpleGraph (Fin n)).Adj v a
  rw [SimpleGraph.top_adj]
  have h1 := Aset_lt_W ha
  have h2 : (d + (ℓ - 1)) * τ ≤ v.val := hv
  exact Fin.ne_of_val_ne (by omega)

private lemma starEdges_card {d ℓ n τ : ℕ} (hsize : (d + (ℓ - 1)) * τ ≤ n)
    {v : Fin n} (hv : v ∈ Wset d ℓ n τ) (i : Fin τ) :
    (starEdges d ℓ n τ v i).card = ℓ - 1 := by
  classical
  unfold starEdges
  have hinj : Set.InjOn (fun a : Fin n => s(v, a))
      (Finset.univ.filter (fun a : Fin n => a ∈ Aset d ℓ n τ i) : Set (Fin n)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ ∈ Aset d ℓ n τ i := (Finset.mem_filter.mp ha₁).2
    have hv1 : v ≠ a₁ := Fin.ne_of_val_ne (by have := Aset_lt_W h1; have : (d + (ℓ - 1)) * τ ≤ v.val := hv; omega)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (hv1 h.symm).elim
  rw [Finset.card_image_of_injOn hinj]
  rw [show (Finset.univ.filter (fun a : Fin n => a ∈ Aset d ℓ n τ i)).card = (Aset d ℓ n τ i).ncard by
    rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]]
  exact Aset_ncard hsize i

private lemma starEdges_disjoint_idx {d ℓ n τ : ℕ} {v : Fin n} (hv : v ∈ Wset d ℓ n τ) :
    Pairwise (fun i j : Fin τ => Disjoint (starEdges d ℓ n τ v i) (starEdges d ℓ n τ v j)) := by
  classical
  intro i j hij
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [starEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨a₁, ha₁, rfl⟩ := h1
  obtain ⟨a₂, ha₂, heq⟩ := h2
  have hv1 : v ≠ a₁ := Fin.ne_of_val_ne (by have := Aset_lt_W ha₁; have : (d + (ℓ - 1)) * τ ≤ v.val := hv; omega)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h⟩ | ⟨h1', _⟩
  · subst h; exact Set.disjoint_left.mp (Aset_disjoint hij) ha₁ ha₂
  · exact hv1 h1'

private lemma starEdges_inter_eq_iff {d ℓ n τ : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (i : Fin τ) :
    open Classical in
    (G.edgeFinset ∩ starEdges d ℓ n τ v i = starEdges d ℓ n τ v i) ↔ cov d ℓ n τ G i v := by
  classical
  rw [Finset.inter_eq_right]
  constructor
  · intro hsub a ha
    have hmem : s(v, a) ∈ starEdges d ℓ n τ v i :=
      Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mp (hsub hmem)
  · intro hcov e he
    simp only [starEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact SimpleGraph.mem_edgeFinset.mpr (hcov a ha)

private lemma prob_survive {d ℓ n τ : ℕ} (p : ℝ) (hsize : (d + (ℓ - 1)) * τ ≤ n)
    {v : Fin n} (hv : v ∈ Wset d ℓ n τ) (k : ℕ) (hk : k ≤ τ) :
    prob n p { G | ∀ j : Fin τ, j.val < k → ¬ cov d ℓ n τ G j v } =
    (1 - p ^ (ℓ - 1)) ^ k := by
  classical
  rw [prob_eq_gExpect]
  let E : Fin k → Finset (Sym2 (Fin n)) := fun j =>
    starEdges d ℓ n τ v ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have hE : ∀ j : Fin k, E j ⊆ topEdges n := fun j => starEdges_subset hv _
  have hdis : Pairwise (fun i j : Fin k => Disjoint (E i) (E j)) := by
    intro i j hij
    exact starEdges_disjoint_idx hv (fun heq => hij (Fin.ext (congrArg (@Fin.val τ) heq)))
  have hind : ind { G : SimpleGraph (Fin n) | ∀ j : Fin τ, j.val < k → ¬ cov d ℓ n τ G j v } =
      fun G => ∏ j : Fin k, (if G.edgeFinset ∩ E j = E j then (0 : ℝ) else 1) := by
    ext G
    simp only [ind, Set.mem_ofPred_eq]
    by_cases hG : ∀ j : Fin τ, j.val < k → ¬ cov d ℓ n τ G j v
    · rw [if_pos hG]
      symm
      apply Finset.prod_eq_one
      intro j _
      rw [if_neg]
      rw [starEdges_inter_eq_iff G v _]
      exact hG ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ j.isLt
    · rw [if_neg hG]
      push Not at hG
      obtain ⟨j, hjlt, hjcov⟩ := hG
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨j.val, hjlt⟩ : Fin k)) ?_
      have hEj : E ⟨j.val, hjlt⟩ = starEdges d ℓ n τ v j := by rfl
      rw [hEj, if_pos ((starEdges_inter_eq_iff G v j).mpr hjcov)]
  rw [hind, gExpect_prod_disjoint p k E hE hdis (fun j s => if s = E j then (0 : ℝ) else 1)]
  have hterm : ∀ j : Fin k, gExpect n p (fun G => if G.edgeFinset ∩ E j = E j then (0 : ℝ) else 1) =
      1 - p ^ (ℓ - 1) := by
    intro j
    rw [gExpect_not_subset_indicator p (hE j), starEdges_card hsize hv _]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma prob_bad2 {d ℓ n τ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hsize : (d + (ℓ - 1)) * τ ≤ n) :
    prob n p { G | (Rset d ℓ n τ G).Nonempty } ≤ (n : ℝ) * (1 - p ^ (ℓ - 1)) ^ τ := by
  classical
  let Wfin := Finset.univ.filter (fun v : Fin n => v ∈ Wset d ℓ n τ)
  have hset : { G : SimpleGraph (Fin n) | (Rset d ℓ n τ G).Nonempty } =
      ⋃ v ∈ Wfin, { G : SimpleGraph (Fin n) | v ∈ Rset d ℓ n τ G } := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_iUnion, Wfin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩; exact ⟨v, hv.1, hv⟩
    · rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
  rw [hset]
  refine (prob_biUnion_le hp0 hp1 Wfin _).trans ?_
  have hterm : ∀ v ∈ Wfin, prob n p { G : SimpleGraph (Fin n) | v ∈ Rset d ℓ n τ G } =
      (1 - p ^ (ℓ - 1)) ^ τ := by
    intro v hv
    have hvW : v ∈ Wset d ℓ n τ := (Finset.mem_filter.mp hv).2
    have hEq : { G : SimpleGraph (Fin n) | v ∈ Rset d ℓ n τ G } =
        { G : SimpleGraph (Fin n) | ∀ j : Fin τ, j.val < τ → ¬ cov d ℓ n τ G j v } := by
      ext G
      simp only [Set.mem_ofPred_eq, Rset]
      exact ⟨fun h j _ => h.2 j, fun h => ⟨hvW, fun j => h j j.isLt⟩⟩
    rw [hEq, prob_survive p hsize hvW τ le_rfl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Wfin.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show Wfin.card ≤ n by
      simpa [Fintype.card_fin] using Finset.card_le_univ Wfin)
  have hq0 : 0 ≤ (1 - p ^ (ℓ - 1)) ^ τ := by
    apply pow_nonneg
    have hle : p ^ (ℓ - 1) ≤ 1 := pow_le_one₀ hp0 hp1
    linarith
  exact mul_le_mul_of_nonneg_right hcard hq0

private lemma prob_bad3 {d ℓ n τ : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hℓ2 : 2 ≤ ℓ) (hn : 1 ≤ n) (hsize : (d + (ℓ - 1)) * τ ≤ n) :
    prob n p { G | (2 / p ^ (ℓ - 1)) * (n : ℝ) < ∑ i : Fin τ, ((Uset d ℓ n τ G i).ncard : ℝ) } ≤
    (p ^ (ℓ - 1)) ^ 2 * ((τ : ℝ) ^ 2 / (n : ℝ)) := by
  classical
  let Wfin := Finset.univ.filter (fun v : Fin n => v ∈ Wset d ℓ n τ)
  let q : ℝ := 1 - p ^ (ℓ - 1)
  have hp_pow_pos : 0 < p ^ (ℓ - 1) := pow_pos hp0 _
  have hp_pow_lt1 : p ^ (ℓ - 1) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let μ₀ : ℝ := ∑ i : Fin τ, q ^ i.val
  have hμ₀_nonneg : 0 ≤ μ₀ := Finset.sum_nonneg (fun i _ => pow_nonneg hq0.le _)
  have hμ₀_le_tau : μ₀ ≤ (τ : ℝ) := by
    calc μ₀ ≤ ∑ _i : Fin τ, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => pow_le_one₀ hq0.le hq1.le)
      _ = (τ : ℝ) := by simp
  have hμ₀_le_inv : μ₀ ≤ 1 / p ^ (ℓ - 1) := by
    rw [le_div_iff₀ hp_pow_pos]
    have hsum_range : μ₀ = ∑ k ∈ Finset.range τ, q ^ k := by
      dsimp only [μ₀]; rw [Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ k ∈ Finset.range τ, q ^ k) * (1 - q) = 1 - q ^ τ := by
      have h := geom_sum_mul_neg q τ
      linarith
    have h1q : 1 - q = p ^ (ℓ - 1) := by dsimp only [q]; ring
    have hqτ : 0 ≤ q ^ τ := pow_nonneg hq0.le _
    rw [hsum_range, ← h1q, hgeom]
    linarith
  let allStar : Fin n → Finset (Sym2 (Fin n)) := fun v =>
    Finset.univ.biUnion (starEdges d ℓ n τ v)
  let Yfun : Fin n → Finset (Sym2 (Fin n)) → ℝ := fun v s =>
    ∑ i : Fin τ, if ∀ j : Fin τ, j.val < i.val →
      s ∩ starEdges d ℓ n τ v j ≠ starEdges d ℓ n τ v j then (1 : ℝ) else 0
  let Y : Fin n → SimpleGraph (Fin n) → ℝ := fun v G =>
    ∑ i : Fin τ, ind { G' : SimpleGraph (Fin n) | v ∈ Uset d ℓ n τ G' i } G
  let X : SimpleGraph (Fin n) → ℝ := fun G => ∑ v ∈ Wfin, Y v G
  have hX_eq : ∀ G : SimpleGraph (Fin n),
      X G = ∑ i : Fin τ, ((Uset d ℓ n τ G i).ncard : ℝ) := by
    intro G
    dsimp only [X, Y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsum : ∑ v ∈ Wfin, ind { G' : SimpleGraph (Fin n) | v ∈ Uset d ℓ n τ G' i } G =
        ((Wfin.filter (fun v => v ∈ Uset d ℓ n τ G i)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun v _ => ?_)
      unfold ind; by_cases hv : v ∈ Uset d ℓ n τ G i <;> simp [hv]
    rw [hsum]
    congr 1
    have hfilt : Wfin.filter (fun v => v ∈ Uset d ℓ n τ G i) =
        Finset.univ.filter (fun v => v ∈ Uset d ℓ n τ G i) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wfin]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    rw [hfilt, show (Finset.univ.filter (fun v => v ∈ Uset d ℓ n τ G i)).card =
        (Uset d ℓ n τ G i).ncard by
      rw [← Set.fintypeCard_eq_ncard]; simp [Fintype.card_subtype]]
  have hY_eq_fun : ∀ v ∈ Wfin, ∀ G : SimpleGraph (Fin n),
      Y v G = Yfun v (G.edgeFinset ∩ allStar v) := by
    intro v hv G
    have hvW : v ∈ Wset d ℓ n τ := (Finset.mem_filter.mp hv).2
    dsimp only [Y, Yfun]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold ind
    have hiff : v ∈ Uset d ℓ n τ G i ↔
        ∀ j : Fin τ, j.val < i.val →
          (G.edgeFinset ∩ allStar v) ∩ starEdges d ℓ n τ v j ≠ starEdges d ℓ n τ v j := by
      constructor
      · intro hU j hj
        have hsub : starEdges d ℓ n τ v j ⊆ allStar v :=
          Finset.subset_biUnion_of_mem (starEdges d ℓ n τ v) (Finset.mem_univ j)
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub, ne_eq, starEdges_inter_eq_iff]
        exact hU.2 j hj
      · intro h
        refine ⟨hvW, fun j hj => ?_⟩
        have hsub : starEdges d ℓ n τ v j ⊆ allStar v :=
          Finset.subset_biUnion_of_mem (starEdges d ℓ n τ v) (Finset.mem_univ j)
        have h' := h j hj
        rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub, ne_eq, starEdges_inter_eq_iff] at h'
    simp only [Set.mem_ofPred_eq]
    by_cases h1 : v ∈ Uset d ℓ n τ G i
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
  have hY_expect : ∀ v ∈ Wfin, gExpect n p (Y v) = μ₀ := by
    intro v hv
    have hvW : v ∈ Wset d ℓ n τ := (Finset.mem_filter.mp hv).2
    dsimp only [Y, μ₀]
    rw [gExpect_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← prob_eq_gExpect]
    have hEq : { G' : SimpleGraph (Fin n) | v ∈ Uset d ℓ n τ G' i } =
        { G' : SimpleGraph (Fin n) | ∀ j : Fin τ, j.val < i.val → ¬ cov d ℓ n τ G' j v } := by
      ext G'
      simp only [Set.mem_ofPred_eq, Uset]
      exact ⟨fun h => h.2, fun h => ⟨hvW, h⟩⟩
    rw [hEq, prob_survive p hsize hvW i.val i.isLt.le]
  have hY_bounds : ∀ v : Fin n, ∀ G : SimpleGraph (Fin n), 0 ≤ Y v G ∧ Y v G ≤ (τ : ℝ) := by
    intro v G
    constructor
    · apply Finset.sum_nonneg
      intro i _; unfold ind; split_ifs <;> norm_num
    · calc Y v G ≤ ∑ _i : Fin τ, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _; unfold ind; split_ifs <;> norm_num
        _ = (τ : ℝ) := by simp
  have hallStar_sub : ∀ v ∈ Wfin, allStar v ⊆ topEdges n := by
    intro v hv
    exact Finset.biUnion_subset.mpr (fun i _ => starEdges_subset (Finset.mem_filter.mp hv).2 i)
  have hallStar_dis : ∀ v ∈ Wfin, ∀ w ∈ Wfin, v ≠ w → Disjoint (allStar v) (allStar w) := by
    intro v hv w hw hvw
    have hvW : (d + (ℓ - 1)) * τ ≤ v.val := (Finset.mem_filter.mp hv).2
    have hwW : (d + (ℓ - 1)) * τ ≤ w.val := (Finset.mem_filter.mp hw).2
    rw [Finset.disjoint_left]
    intro e hev hew
    simp only [allStar, Finset.mem_biUnion, Finset.mem_univ, true_and,
      starEdges, Finset.mem_image, Finset.mem_filter] at hev hew
    obtain ⟨i, a₁, ha₁, rfl⟩ := hev
    obtain ⟨j, a₂, ha₂, heq⟩ := hew
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h2'⟩
    · exact hvw h.symm
    · have hlt := Aset_lt_W ha₂
      have hv_eq : v.val = a₂.val := congrArg Fin.val h2'.symm
      omega
  have hcov_zero : ∀ v ∈ Wfin, ∀ w ∈ Wfin, v ≠ w →
      gExpect n p (fun G => (Y v G - μ₀) * (Y w G - μ₀)) = 0 := by
    intro v hv w hw hvw
    have hfun : (fun G : SimpleGraph (Fin n) => (Y v G - μ₀) * (Y w G - μ₀)) =
        (fun G => (Yfun v (G.edgeFinset ∩ allStar v) - μ₀) *
          (Yfun w (G.edgeFinset ∩ allStar w) - μ₀)) := by
      ext G; rw [hY_eq_fun v hv G, hY_eq_fun w hw G]
    rw [hfun, gExpect_mul_disjoint p (hallStar_sub v hv) (hallStar_sub w hw) (hallStar_dis v hv w hw hvw)
      (fun s => Yfun v s - μ₀) (fun s => Yfun w s - μ₀)]
    have h1 : gExpect n p (fun G => Yfun v (G.edgeFinset ∩ allStar v) - μ₀) = 0 := by
      have h' : (fun G => Yfun v (G.edgeFinset ∩ allStar v) - μ₀) = (fun G => Y v G - μ₀) := by
        ext G; rw [hY_eq_fun v hv G]
      rw [h', gExpect_sub, hY_expect v hv, gExpect_const, sub_self]
    rw [h1, zero_mul]
  have hvar : gExpect n p (fun G => (X G - (Wfin.card : ℝ) * μ₀) ^ 2) ≤ (n : ℝ) * (τ : ℝ) ^ 2 := by
    have hdiff : ∀ G, X G - (Wfin.card : ℝ) * μ₀ = ∑ v ∈ Wfin, (Y v G - μ₀) := by
      intro G
      dsimp only [X]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsq : (fun G => (X G - (Wfin.card : ℝ) * μ₀) ^ 2) =
        (fun G => ∑ v ∈ Wfin, ∑ w ∈ Wfin, (Y v G - μ₀) * (Y w G - μ₀)) := by
      ext G
      rw [hdiff G, sq, Finset.sum_mul_sum]
    rw [hsq, gExpect_sum]
    have hinner : ∀ v ∈ Wfin,
        gExpect n p (fun G => ∑ w ∈ Wfin, (Y v G - μ₀) * (Y w G - μ₀)) ≤ (τ : ℝ) ^ 2 := by
      intro v hv
      rw [gExpect_sum, Finset.sum_eq_single v]
      · have hle : ∀ G, (Y v G - μ₀) * (Y v G - μ₀) ≤ (τ : ℝ) ^ 2 := by
          intro G
          obtain ⟨h0, htau⟩ := hY_bounds v G
          nlinarith
        exact (gExpect_le_gExpect hp0.le hp1.le hle).trans (by rw [gExpect_const])
      · intro w hw hne; exact hcov_zero v hv w hw hne.symm
      · intro hnot; exact (hnot hv).elim
    calc ∑ v ∈ Wfin, gExpect n p (fun G => ∑ w ∈ Wfin, (Y v G - μ₀) * (Y w G - μ₀))
        ≤ ∑ _v ∈ Wfin, (τ : ℝ) ^ 2 := Finset.sum_le_sum hinner
      _ = (Wfin.card : ℝ) * (τ : ℝ) ^ 2 := by simp
      _ ≤ (n : ℝ) * (τ : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast (show Wfin.card ≤ n by simpa [Fintype.card_fin] using Finset.card_le_univ Wfin)
  let c : ℝ := ((n : ℝ) / p ^ (ℓ - 1)) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos hn_pos hp_pow_pos)
  have hmark := prob_markov hp0.le hp1.le hc_pos
    (S := { G : SimpleGraph (Fin n) | (2 / p ^ (ℓ - 1)) * (n : ℝ) < ∑ i : Fin τ, ((Uset d ℓ n τ G i).ncard : ℝ) })
    (f := fun G => (X G - (Wfin.card : ℝ) * μ₀) ^ 2)
    (fun G => sq_nonneg _)
    (fun G hG => by
      have hXG : (2 / p ^ (ℓ - 1)) * (n : ℝ) < X G := by rwa [hX_eq G]
      have hWle : (Wfin.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Wfin.card ≤ n by simpa [Fintype.card_fin] using Finset.card_le_univ Wfin)
      have hmean : (Wfin.card : ℝ) * μ₀ ≤ (n : ℝ) / p ^ (ℓ - 1) := by
        calc (Wfin.card : ℝ) * μ₀ ≤ (n : ℝ) * (1 / p ^ (ℓ - 1)) :=
              mul_le_mul hWle hμ₀_le_inv hμ₀_nonneg hn_pos.le
          _ = (n : ℝ) / p ^ (ℓ - 1) := by ring
      have hgap : (n : ℝ) / p ^ (ℓ - 1) ≤ X G - (Wfin.card : ℝ) * μ₀ := by
        have h2 : (2 / p ^ (ℓ - 1)) * (n : ℝ) = 2 * ((n : ℝ) / p ^ (ℓ - 1)) := by ring
        linarith
      have hpos_rhs : 0 ≤ (n : ℝ) / p ^ (ℓ - 1) := div_nonneg hn_pos.le hp_pow_pos.le
      dsimp only [c]
      nlinarith)
  refine hmark.trans ?_
  calc gExpect n p (fun G => (X G - (Wfin.card : ℝ) * μ₀) ^ 2) / c
      ≤ ((n : ℝ) * (τ : ℝ) ^ 2) / c := div_le_div_of_nonneg_right hvar hc_pos.le
    _ = (p ^ (ℓ - 1)) ^ 2 * ((τ : ℝ) ^ 2 / (n : ℝ)) := by
        dsimp only [c]
        have hnp : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hpp : p ^ (ℓ - 1) ≠ 0 := hp_pow_pos.ne'
        field_simp

private lemma tendsto_poly4_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun k : ℕ => ((k + 1 : ℝ) ^ 4) * q ^ k) atTop (𝓝 0) := by
  by_cases hqz : q = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hqz, zero_pow (by omega), mul_zero]
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
    have hinv : 1 < q⁻¹ := one_lt_inv₀ hqpos |>.mpr hq1
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 4 hinv
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    have h3 := h2.mul_const q⁻¹
    rw [zero_mul] at h3
    refine h3.congr (fun k => ?_)
    dsimp only [Function.comp_apply]
    push_cast
    rw [pow_succ, inv_pow]
    have hqne : q ≠ 0 := hqpos.ne'
    field_simp
    ring

private lemma tendsto_one_div_sq :
    Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  exact tendsto_const_nhds.div_atTop h2

end OMA.Proof_arxiv_2303_12046_R3_H2_R1_H1

open OMA.Proof_arxiv_2303_12046_R3_H2_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2303_12046_R3_H2_R1.H1 := by
  intro d F hcore hbip p hp0 hp1
  obtain ⟨Cstar, hℓ2, hℓ_max, h2ℓd⟩ := exists_max_minClass hcore hbip
  set ℓ := minClass F Cstar with hℓ_def
  obtain ⟨cstar, hcstar_prop, hcstar_card⟩ := exists_minClass_coloring hbip Cstar
  let C : ℕ := 2 * d + 1 + d * Nat.ceil (2 / p ^ (ℓ - 1))
  refine ⟨C, ?_⟩
  let q1 : ℝ := 1 - p ^ d.choose 2
  let q2 : ℝ := 1 - p ^ (ℓ - 1)
  have hd4 : 4 ≤ d := by omega
  have hchoose_pos : 1 ≤ d.choose 2 := by
    have : 2 ≤ d := by omega
    have h := Nat.choose_pos this
    omega
  have hq1_0 : 0 ≤ q1 := by
    dsimp only [q1]
    have : p ^ d.choose 2 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    linarith
  have hq1_1 : q1 < 1 := by
    dsimp only [q1]
    have : 0 < p ^ d.choose 2 := pow_pos hp0 _
    linarith
  have hq2_0 : 0 ≤ q2 := by
    dsimp only [q2]
    have : p ^ (ℓ - 1) ≤ 1 := pow_le_one₀ hp0.le hp1.le
    linarith
  have hq2_1 : q2 < 1 := by
    dsimp only [q2]
    have : 0 < p ^ (ℓ - 1) := pow_pos hp0 _
    linarith
  let err : ℕ → ℝ := fun n =>
    1 - (q1 ^ tau n + ((tau n + 1 : ℝ) ^ 4) * q2 ^ tau n + 1 / (tau n : ℝ) ^ 2)
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 1) := by
    have ht1 : Filter.Tendsto (fun n => q1 ^ tau n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq1_0 hq1_1).comp tendsto_tau
    have ht2 : Filter.Tendsto (fun n => ((tau n + 1 : ℝ) ^ 4) * q2 ^ tau n) Filter.atTop (nhds 0) :=
      (tendsto_poly4_mul_pow hq2_0 hq2_1).comp tendsto_tau
    have ht3 : Filter.Tendsto (fun n => (1 : ℝ) / (tau n : ℝ) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_one_div_sq.comp tendsto_tau
    have hsum : Filter.Tendsto
        (fun n => q1 ^ tau n + ((tau n + 1 : ℝ) ^ 4) * q2 ^ tau n + 1 / (tau n : ℝ) ^ 2)
        Filter.atTop (nhds (0 + 0 + 0)) := (ht1.add ht2).add ht3
    simpa [err] using tendsto_const_nhds.sub hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop ((6 * d) ^ 4)] with n hn
    have htau_ge : 6 * d ≤ tau n := by
      by_contra hlt
      have hle : tau n + 1 ≤ 6 * d := by omega
      have hpow : (tau n + 1) ^ 4 ≤ (6 * d) ^ 4 := Nat.pow_le_pow_left hle 4
      have h4 := lt_succ_tau_pow_four n
      omega
    have htau1 : 1 ≤ tau n := by omega
    have h4le : (tau n) ^ 4 ≤ n := tau_pow_four_le n
    have hn1 : 1 ≤ n := le_trans (one_le_pow₀ htau1) h4le
    have hsize : (d + (ℓ - 1)) * tau n ≤ n := by
      have h1 : d + (ℓ - 1) ≤ 2 * d := by omega
      have h2 : (d + (ℓ - 1)) * tau n ≤ (tau n) ^ 2 := by nlinarith
      have h3 : (tau n) ^ 2 ≤ (tau n) ^ 4 := Nat.pow_le_pow_right htau1 (by norm_num)
      omega
    have hquad : 6 * d * d * tau n * tau n ≤ n := by
      have h1 : 6 * d * d ≤ (tau n) ^ 2 := by nlinarith
      have h2 : 6 * d * d * tau n * tau n ≤ (tau n) ^ 4 := by nlinarith
      omega
    let B1 : Set (SimpleGraph (Fin n)) := { G | ∀ b : Fin (tau n), ¬ (∀ x y : Fin d, x ≠ y →
      G.Adj (blockVert d ℓ n (tau n) hsize b x) (blockVert d ℓ n (tau n) hsize b y)) }
    let B2 : Set (SimpleGraph (Fin n)) := { G | (Rset d ℓ n (tau n) G).Nonempty }
    let B3 : Set (SimpleGraph (Fin n)) :=
      { G | (2 / p ^ (ℓ - 1)) * (n : ℝ) < ∑ i : Fin (tau n), ((Uset d ℓ n (tau n) G i).ncard : ℝ) }
    have hsub : (B1 ∪ B2 ∪ B3)ᶜ ⊆ { G : SimpleGraph (Fin n) | OMA.S_arxiv_2303_12046.sat F G ≤ C * n } := by
      intro G hG
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hG
      obtain ⟨⟨hG1, hG2⟩, hG3⟩ := hG
      dsimp only [B1, Set.mem_ofPred_eq] at hG1
      push Not at hG1
      obtain ⟨b, hb⟩ := hG1
      have hR : Rset d ℓ n (tau n) G = ∅ := Set.not_nonempty_iff_eq_empty.mp hG2
      have hU_real : (∑ i : Fin (tau n), ((Uset d ℓ n (tau n) G i).ncard : ℝ)) ≤
          (2 / p ^ (ℓ - 1)) * (n : ℝ) := le_of_not_gt hG3
      have hU_nat : ∑ i : Fin (tau n), (Uset d ℓ n (tau n) G i).ncard ≤
          Nat.ceil (2 / p ^ (ℓ - 1)) * n := by
        have hceil : 2 / p ^ (ℓ - 1) ≤ (Nat.ceil (2 / p ^ (ℓ - 1)) : ℝ) := Nat.le_ceil _
        have h1 : (∑ i : Fin (tau n), (Uset d ℓ n (tau n) G i).ncard : ℝ) ≤
            (Nat.ceil (2 / p ^ (ℓ - 1)) : ℝ) * (n : ℝ) := by
          calc (∑ i : Fin (tau n), (Uset d ℓ n (tau n) G i).ncard : ℝ)
              = ∑ i : Fin (tau n), ((Uset d ℓ n (tau n) G i).ncard : ℝ) := rfl
            _ ≤ (2 / p ^ (ℓ - 1)) * (n : ℝ) := hU_real
            _ ≤ (Nat.ceil (2 / p ^ (ℓ - 1)) : ℝ) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg n)
        exact_mod_cast h1
      have hsat := sat_le_of_good hbip hℓ2 hℓ_def.symm hℓ_max h2ℓd hcstar_prop hcstar_card hsize hb hR
      have hmul : d * ∑ i : Fin (tau n), (Uset d ℓ n (tau n) G i).ncard ≤
          d * (Nat.ceil (2 / p ^ (ℓ - 1)) * n) := Nat.mul_le_mul_left d hU_nat
      have hCeq : C * n = 2 * d * n + n + d * (Nat.ceil (2 / p ^ (ℓ - 1)) * n) := by
        dsimp only [C]; ring
      change OMA.S_arxiv_2303_12046.sat F G ≤ C * n
      omega
    have hpB1 : OMA.S_arxiv_2303_12046.prob n p B1 = q1 ^ tau n := prob_bad1 p hsize
    have hpB2 : OMA.S_arxiv_2303_12046.prob n p B2 ≤ ((tau n + 1 : ℝ) ^ 4) * q2 ^ tau n := by
      refine (prob_bad2 hp0.le hp1.le hsize).trans ?_
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq2_0 _)
      have h4 : (n : ℝ) ≤ ((tau n + 1 : ℝ) ^ 4) := by
        exact_mod_cast (lt_succ_tau_pow_four n).le
      exact h4
    have hpB3 : OMA.S_arxiv_2303_12046.prob n p B3 ≤ 1 / (tau n : ℝ) ^ 2 := by
      refine (prob_bad3 hp0 hp1 hℓ2 hn1 hsize).trans ?_
      have hτpos : (0 : ℝ) < (tau n : ℝ) := by exact_mod_cast htau1
      have hn_ge : (tau n : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast h4le
      have hpp : (p ^ (ℓ - 1)) ^ 2 ≤ 1 := by
        have h1 : p ^ (ℓ - 1) ≤ 1 := pow_le_one₀ hp0.le hp1.le
        have h0 : 0 ≤ p ^ (ℓ - 1) := pow_nonneg hp0.le _
        nlinarith
      have hdiv : (tau n : ℝ) ^ 2 / (n : ℝ) ≤ 1 / (tau n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hdiv0 : 0 ≤ (tau n : ℝ) ^ 2 / (n : ℝ) := by positivity
      calc (p ^ (ℓ - 1)) ^ 2 * ((tau n : ℝ) ^ 2 / (n : ℝ))
          ≤ 1 * ((tau n : ℝ) ^ 2 / (n : ℝ)) := mul_le_mul_of_nonneg_right hpp hdiv0
        _ = (tau n : ℝ) ^ 2 / (n : ℝ) := one_mul _
        _ ≤ 1 / (tau n : ℝ) ^ 2 := hdiv
    have hUnion : OMA.S_arxiv_2303_12046.prob n p (B1 ∪ B2 ∪ B3) ≤
        OMA.S_arxiv_2303_12046.prob n p B1 + OMA.S_arxiv_2303_12046.prob n p B2 +
        OMA.S_arxiv_2303_12046.prob n p B3 :=
      (prob_union_le hp0.le hp1.le (B1 ∪ B2) B3).trans
        (add_le_add (prob_union_le hp0.le hp1.le B1 B2) (le_refl _))
    have hmono := OMA.R_arxiv_2303_12046_R3_H2_R1.prob_mono hp0 hp1 hsub
    rw [prob_compl] at hmono
    dsimp only [err]
    linarith
  · filter_upwards with n
    exact (OMA.R_arxiv_2303_12046_R3_H2_R1.prob_mono hp0 hp1 (Set.subset_univ _)).trans
      (OMA.R_arxiv_2303_12046_R3_H2_R1.normalize n p).le
