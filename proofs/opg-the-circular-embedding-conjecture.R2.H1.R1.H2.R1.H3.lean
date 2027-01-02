import OMAReductions.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1

open SimpleGraph Set

namespace OMA.P_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1_H3

noncomputable section

variable {V : Type} [Fintype V]

private lemma one_le_ncard_of_nonempty {α : Type*} [Finite α] {s : Set α} (h : s.Nonempty) :
    1 ≤ s.ncard :=
  Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite s)).mpr h)

private def Base (S : Set V) (G : SimpleGraph V) : Prop :=
  4 ≤ S.ncard ∧ (∀ x y, G.Adj x y → x ∈ S) ∧
  (∀ a b (P : V → Prop),
    (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
  (∀ v ∈ S, (G.neighborSet v).ncard = 3)

private def Colorable (S : Set V) (G : SimpleGraph V) : Prop :=
  ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
    ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ

private def Cover (G : SimpleGraph V) : Prop :=
  ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

private def cutEdges (G : SimpleGraph V) (A : Set V) : Set (V × V) :=
  {e : V × V | e.1 ∈ A ∧ e.2 ∉ A ∧ G.Adj e.1 e.2}

private def ebetween (G : SimpleGraph V) (A B : Set V) : Set (V × V) :=
  {e : V × V | e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2}

private lemma adj_mem_right {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {x y : V} (h : G.Adj x y) : y ∈ S :=
  hB.2.1 y x h.symm

-- Handshaking lemma: a 3-regular graph has an even number of vertices.
private lemma even_card_of_cubic {S : Set V} {G : SimpleGraph V} (hB : Base S G) :
    Even S.ncard := by
  classical
  have hdeg : ∀ v ∈ S, (Finset.univ.filter (fun w => G.Adj v w)).card = 3 := by
    intro v hv
    have h1 := hB.2.2.2 v hv
    rw [Set.ncard_eq_toFinset_card'] at h1
    convert h1 using 1
    congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
  have hsum : ∑ v ∈ S.toFinset, (Finset.univ.filter (fun w => G.Adj v w)).card = 3 * S.ncard := by
    rw [Finset.sum_congr rfl (fun v hv => hdeg v (Set.mem_toFinset.mp hv)),
        Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card']
  have heven_all : Even (∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card) := by
    have h2 : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card =
        2 * (Finset.univ.filter (fun e : Sym2 V => e ∈ G.edgeSet)).card := by
      have hG := G.sum_degrees_eq_twice_card_edges
      have hl : ∑ v : V, G.degree v =
          ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
        congr 1; ext w; simp
      rw [← hl, hG]
      congr 1; congr 1; ext e; simp
    rw [h2]; exact ⟨_, two_mul _⟩
  have heq_sum : ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card =
      ∑ v ∈ S.toFinset, (Finset.univ.filter (fun w => G.Adj v w)).card := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hadj
    exact hv (Set.mem_toFinset.mpr (hB.2.1 v w hadj))
  rw [heq_sum, hsum] at heven_all
  rcases heven_all with ⟨k, hk⟩
  refine ⟨k - S.ncard, ?_⟩
  omega

private lemma ebetween_symm (G : SimpleGraph V) (A B : Set V) :
    (ebetween G A B).ncard = (ebetween G B A).ncard := by
  refine Set.ncard_congr (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩; exact ⟨hy, hx, hxy.symm⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ _ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · rintro ⟨y, x⟩ ⟨hy, hx, hyx⟩; exact ⟨(x, y), ⟨hx, hy, hyx.symm⟩, rfl⟩

private lemma cutEdges_eq_ebetween {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {A : Set V} : cutEdges G A = ebetween G A (S \ A) := by
  ext ⟨x, y⟩
  simp only [cutEdges, ebetween, mem_setOf_eq, mem_diff]
  exact ⟨fun ⟨hx, hy, hxy⟩ => ⟨hx, ⟨adj_mem_right hB hxy, hy⟩, hxy⟩,
         fun ⟨hx, ⟨_, hy⟩, hxy⟩ => ⟨hx, hy, hxy⟩⟩

private lemma cutEdges_compl {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {A : Set V} (hA : A ⊆ S) :
    (cutEdges G (S \ A)).ncard = (cutEdges G A).ncard := by
  rw [cutEdges_eq_ebetween hB, cutEdges_eq_ebetween hB, sdiff_sdiff_eq_self hA, ebetween_symm]

private lemma ebetween_singleton_left (G : SimpleGraph V) (u : V) (B : Set V) :
    (ebetween G {u} B).ncard = (G.neighborSet u ∩ B).ncard := by
  refine Set.ncard_congr (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rw [mem_singleton_iff] at hx; subst hx; exact ⟨hxy, hy⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨h1, _, _⟩ ⟨h2, _, _⟩ h
    rw [mem_singleton_iff] at h1 h2; exact Prod.ext (h1.trans h2.symm) h
  · intro y ⟨hyN, hyB⟩; exact ⟨(u, y), ⟨rfl, hyB, hyN⟩, rfl⟩

private lemma ebetween_union_left (G : SimpleGraph V) {A₁ A₂ B : Set V} (hdisj : Disjoint A₁ A₂) :
    (ebetween G (A₁ ∪ A₂) B).ncard = (ebetween G A₁ B).ncard + (ebetween G A₂ B).ncard := by
  have heq : ebetween G (A₁ ∪ A₂) B = ebetween G A₁ B ∪ ebetween G A₂ B := by
    ext ⟨x, y⟩; simp only [ebetween, mem_setOf_eq, mem_union]; tauto
  have hd : Disjoint (ebetween G A₁ B) (ebetween G A₂ B) := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2; exact Set.disjoint_left.mp hdisj h1.1 h2.1
  rw [heq, Set.ncard_union_eq hd]

private lemma ebetween_union_right (G : SimpleGraph V) {A B₁ B₂ : Set V} (hdisj : Disjoint B₁ B₂) :
    (ebetween G A (B₁ ∪ B₂)).ncard = (ebetween G A B₁).ncard + (ebetween G A B₂).ncard := by
  rw [ebetween_symm, ebetween_union_left G hdisj, ebetween_symm, ebetween_symm G B₂ A]

-- Any nonempty proper subset of S in a 3-connected cubic graph has at least 3 cut edges.
private lemma cutEdges_ge_three_of_nonempty {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) {A : Set V} (hA : A ⊆ S) (hAne : A.Nonempty) (hCne : (S \ A).Nonempty) :
    3 ≤ (cutEdges G A).ncard := by
  by_contra hlt
  push_neg at hlt
  have hle2 : (cutEdges G A).ncard ≤ 2 := by omega
  rcases hAne with ⟨x, hx⟩
  rcases hCne with ⟨y, hy⟩
  have hxy : x ≠ y := fun h => hy.2 (h ▸ hx)
  have hcase : (cutEdges G A).ncard = 0 ∨ (cutEdges G A).ncard = 1 ∨ (cutEdges G A).ncard = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · rw [ncard_eq_zero] at h0
    have hstep := hB.2.2.1 x x (fun z => z ∈ A) (by
      intro u v huv _ _ _ _
      exact ⟨fun hu => by
          by_contra hv
          have : (u, v) ∈ cutEdges G A := ⟨hu, hv, huv⟩
          rw [h0] at this; exact this,
        fun hv => by
          by_contra hu
          have : (v, u) ∈ cutEdges G A := ⟨hv, hu, huv.symm⟩
          rw [h0] at this; exact this⟩)
    have hA2 : 2 ≤ A.ncard ∨ A.ncard = 1 := by
      have := one_le_ncard_of_nonempty ⟨x, hx⟩; omega
    rcases hA2 with hA2 | hA1
    · obtain ⟨x', hx', hxx'⟩ : ∃ x' ∈ A, x' ≠ x := by
        by_contra hall
        push_neg at hall
        have hsub : A ⊆ {x} := fun z hz => mem_singleton_iff.mpr (hall z hz)
        have := Set.ncard_le_ncard hsub
        rw [ncard_singleton] at this; omega
      have := hstep x' (hA hx') y hy.1 hxx' hxx' hxy.symm hxy.symm
      exact hy.2 (this.mp hx')
    · rw [Set.ncard_eq_one] at hA1
      obtain ⟨w, rfl⟩ := hA1
      have h3 := hB.2.2.2 w (hA (mem_singleton w))
      have hne : (G.neighborSet w).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      obtain ⟨z, hz⟩ := hne
      have hzw : z ≠ w := (G.ne_of_adj hz).symm
      have : (w, z) ∈ cutEdges G {w} := ⟨mem_singleton w, fun h => hzw (mem_singleton_iff.mp h), hz⟩
      rw [h0] at this; exact this
  · rw [Set.ncard_eq_one] at h1
    obtain ⟨⟨a₁, b₁⟩, hcut⟩ := h1
    have hstep := hB.2.2.1 a₁ b₁ (fun z => z ∈ A) (by
      intro u v huv hua hub hva hvb
      exact ⟨fun hu => by
          by_contra hv
          have hm : (u, v) ∈ cutEdges G A := ⟨hu, hv, huv⟩
          rw [hcut, mem_singleton_iff, Prod.mk.injEq] at hm
          exact hua hm.1,
        fun hv => by
          by_contra hu
          have hm : (v, u) ∈ cutEdges G A := ⟨hv, hu, huv.symm⟩
          rw [hcut, mem_singleton_iff, Prod.mk.injEq] at hm
          exact hva hm.1⟩)
    have hA_ge2 : 2 ≤ A.ncard := by
      by_contra hlt2
      have hA1 : A.ncard = 1 := by have := one_le_ncard_of_nonempty ⟨x, hx⟩; omega
      rw [Set.ncard_eq_one] at hA1
      obtain ⟨w, rfl⟩ := hA1
      have hsub : (cutEdges G {w}).ncard = 3 := by
        rw [cutEdges_eq_ebetween hB, ebetween_singleton_left]
        have heq : G.neighborSet w ∩ (S \ {w}) = G.neighborSet w := by
          ext z; simp only [mem_inter_iff, mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
          intro hz; exact ⟨adj_mem_right hB hz, (G.ne_of_adj hz).symm⟩
        rw [heq, hB.2.2.2 w (hA (mem_singleton w))]
      rw [hcut, ncard_singleton] at hsub; omega
    have hC_ge2 : 2 ≤ (S \ A).ncard := by
      by_contra hlt2
      have hC1 : (S \ A).ncard = 1 := by have := one_le_ncard_of_nonempty ⟨y, hy⟩; omega
      rw [Set.ncard_eq_one] at hC1
      obtain ⟨w, hw⟩ := hC1
      have hsub : (cutEdges G (S \ A)).ncard = 3 := by
        rw [hw, cutEdges_eq_ebetween hB, ebetween_singleton_left]
        have heq : G.neighborSet w ∩ (S \ {w}) = G.neighborSet w := by
          ext z; simp only [mem_inter_iff, mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
          intro hz; exact ⟨adj_mem_right hB hz, (G.ne_of_adj hz).symm⟩
        rw [heq, hB.2.2.2 w (hw ▸ mem_singleton w : w ∈ S \ A).1]
      rw [cutEdges_compl hB hA, hcut, ncard_singleton] at hsub; omega
    have ha1A : a₁ ∈ A := (hcut ▸ mem_singleton _ : (a₁, b₁) ∈ cutEdges G A).1
    have hb1nA : b₁ ∉ A := (hcut ▸ mem_singleton _ : (a₁, b₁) ∈ cutEdges G A).2.1
    obtain ⟨u, huA, hua1⟩ : ∃ u ∈ A, u ≠ a₁ := by
      by_contra hall; push_neg at hall
      have := Set.ncard_le_ncard (fun z hz => mem_singleton_iff.mpr (hall z hz) : A ⊆ {a₁})
      rw [ncard_singleton] at this; omega
    obtain ⟨v, hvC, hvb1⟩ : ∃ v ∈ S \ A, v ≠ b₁ := by
      by_contra hall; push_neg at hall
      have := Set.ncard_le_ncard (fun z hz => mem_singleton_iff.mpr (hall z hz) : S \ A ⊆ {b₁})
      rw [ncard_singleton] at this; omega
    have hub1 : u ≠ b₁ := fun h => hb1nA (h ▸ huA)
    have hva1 : v ≠ a₁ := fun h => hvC.2 (h ▸ ha1A)
    exact hvC.2 ((hstep u (hA huA) v hvC.1 hua1 hub1 hva1 hvb1).mp huA)
  · rw [Set.ncard_eq_two] at h2
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, _, hcut⟩ := h2
    have ha1A : a₁ ∈ A := (hcut ▸ mem_insert _ _ : (a₁, b₁) ∈ cutEdges G A).1
    have hb1nA : b₁ ∉ A := (hcut ▸ mem_insert _ _ : (a₁, b₁) ∈ cutEdges G A).2.1
    have ha2A : a₂ ∈ A := (hcut ▸ mem_insert_of_mem _ (mem_singleton _) : (a₂, b₂) ∈ cutEdges G A).1
    have hb2nA : b₂ ∉ A := (hcut ▸ mem_insert_of_mem _ (mem_singleton _) : (a₂, b₂) ∈ cutEdges G A).2.1
    have hA_ge2 : 2 ≤ A.ncard := by
      by_contra hlt2
      have hA1 : A.ncard = 1 := by have := one_le_ncard_of_nonempty ⟨x, hx⟩; omega
      rw [Set.ncard_eq_one] at hA1
      obtain ⟨w, rfl⟩ := hA1
      have hsub : (cutEdges G {w}).ncard = 3 := by
        rw [cutEdges_eq_ebetween hB, ebetween_singleton_left]
        have heq : G.neighborSet w ∩ (S \ {w}) = G.neighborSet w := by
          ext z; simp only [mem_inter_iff, mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
          intro hz; exact ⟨adj_mem_right hB hz, (G.ne_of_adj hz).symm⟩
        rw [heq, hB.2.2.2 w (hA (mem_singleton w))]
      have hle : (cutEdges G {w}).ncard ≤ 2 := by
        rw [hcut]; exact (Set.ncard_insert_le _ _).trans (by simp)
      omega
    have hC_ge2 : 2 ≤ (S \ A).ncard := by
      by_contra hlt2
      have hC1 : (S \ A).ncard = 1 := by have := one_le_ncard_of_nonempty ⟨y, hy⟩; omega
      rw [Set.ncard_eq_one] at hC1
      obtain ⟨w, hw⟩ := hC1
      have hsub : (cutEdges G (S \ A)).ncard = 3 := by
        rw [hw, cutEdges_eq_ebetween hB, ebetween_singleton_left]
        have heq : G.neighborSet w ∩ (S \ {w}) = G.neighborSet w := by
          ext z; simp only [mem_inter_iff, mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
          intro hz; exact ⟨adj_mem_right hB hz, (G.ne_of_adj hz).symm⟩
        rw [heq, hB.2.2.2 w (hw ▸ mem_singleton w : w ∈ S \ A).1]
      rw [cutEdges_compl hB hA] at hsub
      have hle : (cutEdges G A).ncard ≤ 2 := by
        rw [hcut]; exact (Set.ncard_insert_le _ _).trans (by simp)
      omega
    have hstep := hB.2.2.1 a₁ b₂ (fun z => z ∈ A) (by
      intro u v huv hua1 hub2 hva1 hvb2
      exact ⟨fun hu => by
          by_contra hv
          have hm : (u, v) ∈ cutEdges G A := ⟨hu, hv, huv⟩
          rw [hcut, mem_insert_iff, mem_singleton_iff] at hm
          rcases hm with hm | hm
          · exact hua1 (Prod.mk.inj hm).1
          · exact hvb2 (Prod.mk.inj hm).2,
        fun hv => by
          by_contra hu
          have hm : (v, u) ∈ cutEdges G A := ⟨hv, hu, huv.symm⟩
          rw [hcut, mem_insert_iff, mem_singleton_iff] at hm
          rcases hm with hm | hm
          · exact hva1 (Prod.mk.inj hm).1
          · exact hub2 (Prod.mk.inj hm).2⟩)
    obtain ⟨u, huA, hua1⟩ : ∃ u ∈ A, u ≠ a₁ := by
      by_contra hall; push_neg at hall
      have := Set.ncard_le_ncard (fun z hz => mem_singleton_iff.mpr (hall z hz) : A ⊆ {a₁})
      rw [ncard_singleton] at this; omega
    obtain ⟨v, hvC, hvb2⟩ : ∃ v ∈ S \ A, v ≠ b₂ := by
      by_contra hall; push_neg at hall
      have := Set.ncard_le_ncard (fun z hz => mem_singleton_iff.mpr (hall z hz) : S \ A ⊆ {b₂})
      rw [ncard_singleton] at this; omega
    have hub2 : u ≠ b₂ := fun h => hb2nA (h ▸ huA)
    have hva1 : v ≠ a₁ := fun h => hvC.2 (h ▸ ha1A)
    exact hvC.2 ((hstep u (hA huA) v hvC.1 hua1 hub2 hva1 hvb2).mp huA)

-- K4 is 3-edge-colorable.
private lemma colorable_K4 {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {a b c d : V} (hS : S = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Colorable S G := by
  classical
  have hN : ∀ v ∈ S, G.neighborSet v = S \ {v} := by
    intro v hv
    apply Set.eq_of_subset_of_ncard_le
    · intro w hw; exact ⟨adj_mem_right hB hw, (G.ne_of_adj hw).symm⟩
    · have hScard : S.ncard = 4 := by
        rw [hS, ncard_insert_of_notMem (by simp [hab, hac, had]),
            ncard_insert_of_notMem (by simp [hbc, hbd]),
            ncard_insert_of_notMem (by simp [hcd]), ncard_singleton]
      rw [Set.ncard_diff (singleton_subset_iff.mpr hv), ncard_singleton, hScard, hB.2.2.2 v hv]
    · exact Set.toFinite _
  let idx : V → Fin 4 := fun v =>
    if v = a then 0 else if v = b then 1 else if v = c then 2 else 3
  let k4col : Fin 4 → Fin 4 → Fin 3 := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1
    else 2
  have hk4_sym : ∀ i j : Fin 4, k4col i j = k4col j i := by decide
  refine ⟨fun x y => k4col (idx x) (idx y), fun x y => hk4_sym (idx x) (idx y), ?_⟩
  have hi0 : idx a = 0 := by simp [idx]
  have hi1 : idx b = 1 := by simp [idx, hab.symm]
  have hi2 : idx c = 2 := by simp [idx, hac.symm, hbc.symm]
  have hi3 : idx d = 3 := by simp [idx, had.symm, hbd.symm, hcd.symm]
  have hbij3 : ∀ (v x y z : V),
      k4col (idx v) (idx x) = 0 → k4col (idx v) (idx y) = 1 → k4col (idx v) (idx z) = 2 →
      BijOn (fun w => k4col (idx v) (idx w)) ({x, y, z} : Set V) univ := by
    intro v x y z hx hy hz
    refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [mem_insert_iff, mem_singleton_iff] at hu₁ hu₂
      rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp [hx, hy, hz] at heq
    · intro k _
      fin_cases k
      · exact ⟨x, by simp, hx⟩
      · exact ⟨y, by simp, hy⟩
      · exact ⟨z, by simp, hz⟩
  intro v hv
  have hNv := hN v hv
  rw [hS] at hv hNv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with hv | hv | hv | hv
  · rw [hNv, hv, show ({a, b, c, d} : Set V) \ {a} = {b, c, d} from by
      ext u; simp only [mem_diff, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, h⟩; exact (h rfl).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl),
             by rintro (rfl | rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hab.symm⟩; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hac.symm⟩; exact ⟨Or.inr (Or.inr (Or.inr rfl)), had.symm⟩⟩]
    exact hbij3 a b c d (by rw [hi0, hi1]; decide) (by rw [hi0, hi2]; decide) (by rw [hi0, hi3]; decide)
  · rw [hNv, hv, show ({a, b, c, d} : Set V) \ {b} = {a, d, c} from by
      ext u; simp only [mem_diff, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, h⟩; exact Or.inl rfl; exact (h rfl).elim; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
             by rintro (rfl | rfl | rfl); exact ⟨Or.inl rfl, hab⟩; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hbd.symm⟩; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbc.symm⟩⟩]
    exact hbij3 b a d c (by rw [hi1, hi0]; decide) (by rw [hi1, hi3]; decide) (by rw [hi1, hi2]; decide)
  · rw [hNv, hv, show ({a, b, c, d} : Set V) \ {c} = {d, a, b} from by
      ext u; simp only [mem_diff, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, h⟩; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact (h rfl).elim; exact Or.inl rfl,
             by rintro (rfl | rfl | rfl); exact ⟨Or.inr (Or.inr (Or.inr rfl)), hcd.symm⟩; exact ⟨Or.inl rfl, hac⟩; exact ⟨Or.inr (Or.inl rfl), hbc⟩⟩]
    exact hbij3 c d a b (by rw [hi2, hi3]; decide) (by rw [hi2, hi0]; decide) (by rw [hi2, hi1]; decide)
  · rw [hNv, hv, show ({a, b, c, d} : Set V) \ {d} = {c, b, a} from by
      ext u; simp only [mem_diff, mem_insert_iff, mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, h⟩; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact (h rfl).elim,
             by rintro (rfl | rfl | rfl); exact ⟨Or.inr (Or.inr (Or.inl rfl)), hcd⟩; exact ⟨Or.inr (Or.inl rfl), hbd⟩; exact ⟨Or.inl rfl, had⟩⟩]
    exact hbij3 d c b a (by rw [hi3, hi2]; decide) (by rw [hi3, hi1]; decide) (by rw [hi3, hi0]; decide)

-- A triangle in an uncolorable 3-connected cubic graph yields a nontrivial 3-edge cut.
private lemma triangle_imp_cut {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hCol : ¬ Colorable S G)
    {T : Set V} (hT3 : T.ncard = 3) (hTadj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    ∃ A : Set V, A ⊆ S ∧ 2 ≤ A.ncard ∧ 2 ≤ (S \ A).ncard ∧ (cutEdges G A).ncard = 3 := by
  rw [Set.ncard_eq_three] at hT3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hT3
  have hab_adj : G.Adj a b := hTadj a (by simp) b (by simp) hab
  have hac_adj : G.Adj a c := hTadj a (by simp) c (by simp) hac
  have hbc_adj : G.Adj b c := hTadj b (by simp) c (by simp) hbc
  have hTS : ({a, b, c} : Set V) ⊆ S := by
    intro u hu; rcases hu with rfl | rfl | rfl
    · exact hB.2.1 _ _ hab_adj
    · exact hB.2.1 _ _ hbc_adj
    · exact hB.2.1 _ _ hac_adj.symm
  have hTcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hab, hac]), ncard_pair hbc]
  have hS_ge6 : 6 ≤ S.ncard := by
    have h4 := hB.1
    have hev := even_card_of_cubic hB
    by_contra hlt
    have hS4 : S.ncard = 4 := by rcases hev with ⟨k, hk⟩; omega
    have hdiff1 : (S \ {a, b, c}).ncard = 1 := by
      rw [Set.ncard_diff hTS, hS4, hTcard]
    rw [Set.ncard_eq_one] at hdiff1
    obtain ⟨d, hd⟩ := hdiff1
    have hdn : d ∉ ({a, b, c} : Set V) := (hd ▸ mem_singleton d : d ∈ S \ {a, b, c}).2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hdn
    have hSeq : S = {a, b, c, d} := by
      have h1 : S = {a, b, c} ∪ (S \ {a, b, c}) := (union_diff_cancel hTS).symm
      rw [h1, hd]; ext u; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
    exact hCol (colorable_K4 hB hSeq hab hac (Ne.symm hdn.1) hbc (Ne.symm hdn.2.1) (Ne.symm hdn.2.2))
  have hcut3 : (cutEdges G {a, b, c}).ncard = 3 := by
    rw [cutEdges_eq_ebetween hB]
    have hU : ({a, b, c} : Set V) = {a} ∪ ({b} ∪ {c}) := by
      ext u; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    rw [hU, ebetween_union_left G (by simp [hab, hac]),
        ebetween_union_left G (by simp [hbc]),
        ebetween_singleton_left, ebetween_singleton_left, ebetween_singleton_left]
    have hone : ∀ u ∈ ({a, b, c} : Set V),
        (G.neighborSet u ∩ (S \ ({a} ∪ ({b} ∪ {c})))).ncard = 1 := by
      intro u hu
      have hsub : ({a, b, c} \ {u} : Set V) ⊆ G.neighborSet u := by
        intro w ⟨hw, hwu⟩; exact hTadj u hu w hw (Ne.symm hwu)
      have heq : G.neighborSet u ∩ (S \ ({a} ∪ ({b} ∪ {c}))) =
          G.neighborSet u \ ({a, b, c} \ {u}) := by
        ext w; simp only [mem_inter_iff, mem_diff, mem_union, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hwN, _, hwn⟩; exact ⟨hwN, fun h => hwn h.1⟩
        · rintro ⟨hwN, hwn⟩
          refine ⟨hwN, adj_mem_right hB hwN, fun hwT => hwn ⟨hwT, (G.ne_of_adj hwN).symm⟩⟩
      rw [heq, Set.ncard_diff hsub, hB.2.2.2 u (hTS hu),
          Set.ncard_diff (singleton_subset_iff.mpr hu), hTcard, ncard_singleton]
    rw [hone a (by simp), hone b (by simp), hone c (by simp)]
  refine ⟨{a, b, c}, hTS, by omega, ?_, hcut3⟩
  rw [Set.ncard_diff hTS, hTcard]; omega

-- A 3-edge cut in a 3-connected cubic graph with both shores of size ≥ 2 is a matching.
private lemma cut3_is_matching {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {A : Set V} (hA : A ⊆ S) (hA2 : 2 ≤ A.ncard) (hB2 : 2 ≤ (S \ A).ncard)
    (hcut3 : (cutEdges G A).ncard = 3) :
    ∃ a₁ a₂ a₃ b₁ b₂ b₃ : V,
      a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧
      b₁ ∈ S \ A ∧ b₂ ∈ S \ A ∧ b₃ ∈ S \ A ∧
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ G.Adj a₃ b₃ ∧
      cutEdges G A = {(a₁, b₁), (a₂, b₂), (a₃, b₃)} := by
  have hno_dup_left : ∀ u ∈ A, (G.neighborSet u ∩ (S \ A)).ncard ≤ 1 := by
    intro u huA
    by_contra hgt
    push_neg at hgt
    have hA'S : A \ {u} ⊆ S := diff_subset.trans hA
    have hA'ne : (A \ {u}).Nonempty := by
      have h1 : 1 ≤ (A \ {u}).ncard := by
        rw [Set.ncard_diff (singleton_subset_iff.mpr huA), ncard_singleton]; omega
      exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hCA'ne : (S \ (A \ {u})).Nonempty := ⟨u, hA huA, fun h => h.2 rfl⟩
    have hge3 := cutEdges_ge_three_of_nonempty hB hA'S hA'ne hCA'ne
    have hAu : A = (A \ {u}) ∪ {u} := (diff_union_of_subset (singleton_subset_iff.mpr huA)).symm
    have hcutA : (cutEdges G A).ncard =
        (ebetween G (A \ {u}) (S \ A)).ncard + (G.neighborSet u ∩ (S \ A)).ncard := by
      have h1 := ebetween_union_left G (B := S \ A) (disjoint_singleton_right.mpr (fun h => h.2 rfl) : Disjoint (A \ {u}) {u})
      rw [← hAu, ← cutEdges_eq_ebetween hB] at h1
      rw [h1, ebetween_singleton_left]
    have hSA' : S \ (A \ {u}) = (S \ A) ∪ {u} := by
      ext z; simp only [mem_diff, mem_union, mem_singleton_iff]
      exact ⟨fun ⟨hzS, h⟩ => by by_cases hzA : z ∈ A
                                · right; by_contra hnu; exact h ⟨hzA, hnu⟩
                                · left; exact ⟨hzS, hzA⟩,
             fun h => h.elim (fun ⟨hzS, hzA⟩ => ⟨hzS, fun h => hzA h.1⟩)
                             (fun h => ⟨h ▸ hA huA, fun h' => h'.2 h⟩)⟩
    have hcutA' : (cutEdges G (A \ {u})).ncard =
        (ebetween G (A \ {u}) (S \ A)).ncard + (G.neighborSet u ∩ (A \ {u})).ncard := by
      rw [cutEdges_eq_ebetween hB, hSA',
          ebetween_union_right G (disjoint_singleton_right.mpr fun h => h.2 huA),
          ebetween_symm G (A \ {u}) {u}, ebetween_singleton_left]
    have hdeg_u : (G.neighborSet u ∩ (S \ A)).ncard + (G.neighborSet u ∩ (A \ {u})).ncard = 3 := by
      have hdisj : Disjoint (G.neighborSet u ∩ (S \ A)) (G.neighborSet u ∩ (A \ {u})) := by
        rw [Set.disjoint_left]; intro z h1 h2; exact h1.2.2 h2.2.1
      have hun : (G.neighborSet u ∩ (S \ A)) ∪ (G.neighborSet u ∩ (A \ {u})) = G.neighborSet u := by
        ext z; simp only [mem_union, mem_inter_iff, mem_diff, mem_singleton_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          by_cases hzA : z ∈ A
          · exact Or.inr ⟨hz, hzA, (G.ne_of_adj hz).symm⟩
          · exact Or.inl ⟨hz, adj_mem_right hB hz, hzA⟩
      rw [← Set.ncard_union_eq hdisj, hun, hB.2.2.2 u (hA huA)]
    omega
  have hno_dup_right : ∀ v ∈ S \ A, (G.neighborSet v ∩ A).ncard ≤ 1 := by
    intro v hv
    by_contra hgt
    push_neg at hgt
    have hB'S : (S \ A) \ {v} ⊆ S := diff_subset.trans diff_subset
    have hB'ne : ((S \ A) \ {v}).Nonempty := by
      have h1 : 1 ≤ ((S \ A) \ {v}).ncard := by
        rw [Set.ncard_diff (singleton_subset_iff.mpr hv), ncard_singleton]; omega
      exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hCB'ne : (S \ ((S \ A) \ {v})).Nonempty := ⟨v, hv.1, fun h => h.2 rfl⟩
    have hge3 := cutEdges_ge_three_of_nonempty hB hB'S hB'ne hCB'ne
    have hBv : S \ A = ((S \ A) \ {v}) ∪ {v} := (diff_union_of_subset (singleton_subset_iff.mpr hv)).symm
    have hcutB : (cutEdges G (S \ A)).ncard =
        (ebetween G ((S \ A) \ {v}) A).ncard + (G.neighborSet v ∩ A).ncard := by
      have h1 := ebetween_union_left G (B := A) (disjoint_singleton_right.mpr (fun h => h.2 rfl) : Disjoint ((S \ A) \ {v}) {v})
      rw [← hBv] at h1
      rw [cutEdges_eq_ebetween hB, sdiff_sdiff_eq_self hA, h1, ebetween_singleton_left]
    have hSB' : S \ ((S \ A) \ {v}) = A ∪ {v} := by
      ext z; simp only [mem_diff, mem_union, mem_singleton_iff]
      exact ⟨fun ⟨hzS, h⟩ => by by_cases hzA : z ∈ A
                                · exact Or.inl hzA
                                · right; by_contra hnv; exact h ⟨⟨hzS, hzA⟩, hnv⟩,
             fun h => h.elim (fun hzA => ⟨hA hzA, fun h => h.1.2 hzA⟩)
                             (fun h => ⟨h ▸ hv.1, fun h' => h'.2 h⟩)⟩
    have hcutB' : (cutEdges G ((S \ A) \ {v})).ncard =
        (ebetween G ((S \ A) \ {v}) A).ncard + (G.neighborSet v ∩ ((S \ A) \ {v})).ncard := by
      rw [cutEdges_eq_ebetween hB, hSB',
          ebetween_union_right G (disjoint_singleton_right.mpr hv.2),
          ebetween_symm G ((S \ A) \ {v}) {v}, ebetween_singleton_left]
    have hdeg_v : (G.neighborSet v ∩ A).ncard + (G.neighborSet v ∩ ((S \ A) \ {v})).ncard = 3 := by
      have hdisj : Disjoint (G.neighborSet v ∩ A) (G.neighborSet v ∩ ((S \ A) \ {v})) := by
        rw [Set.disjoint_left]; intro z h1 h2; exact h2.2.1.2 h1.2
      have hun : (G.neighborSet v ∩ A) ∪ (G.neighborSet v ∩ ((S \ A) \ {v})) = G.neighborSet v := by
        ext z; simp only [mem_union, mem_inter_iff, mem_diff, mem_singleton_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hz
          by_cases hzA : z ∈ A
          · exact Or.inl ⟨hz, hzA⟩
          · exact Or.inr ⟨hz, ⟨adj_mem_right hB hz, hzA⟩, (G.ne_of_adj hz).symm⟩
      rw [← Set.ncard_union_eq hdisj, hun, hB.2.2.2 v hv.1]
    rw [cutEdges_compl hB hA] at hcutB
    omega
  rw [Set.ncard_eq_three] at hcut3
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩, h12, h13, h23, hcut⟩ := hcut3
  have hm1 : (a₁, b₁) ∈ cutEdges G A := hcut ▸ mem_insert _ _
  have hm2 : (a₂, b₂) ∈ cutEdges G A := hcut ▸ mem_insert_of_mem _ (mem_insert _ _)
  have hm3 : (a₃, b₃) ∈ cutEdges G A := hcut ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
  have hneq_l : ∀ {u₁ v₁ u₂ v₂ : V},
      (u₁, v₁) ∈ cutEdges G A → (u₂, v₂) ∈ cutEdges G A → (u₁, v₁) ≠ (u₂, v₂) → u₁ ≠ u₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne heq
    subst heq
    have hvne : v₁ ≠ v₂ := fun hv => hne (Prod.ext rfl hv)
    have hsub : ({v₁, v₂} : Set V) ⊆ G.neighborSet u₁ ∩ (S \ A) := by
      intro z hz; rcases hz with rfl | rfl
      · exact ⟨h₁.2.2, adj_mem_right hB h₁.2.2, h₁.2.1⟩
      · exact ⟨h₂.2.2, adj_mem_right hB h₂.2.2, h₂.2.1⟩
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_pair hvne] at hle
    have := hno_dup_left u₁ h₁.1; omega
  have hneq_r : ∀ {u₁ v₁ u₂ v₂ : V},
      (u₁, v₁) ∈ cutEdges G A → (u₂, v₂) ∈ cutEdges G A → (u₁, v₁) ≠ (u₂, v₂) → v₁ ≠ v₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne heq
    subst heq
    have hune : u₁ ≠ u₂ := fun hu => hne (Prod.ext hu rfl)
    have hsub : ({u₁, u₂} : Set V) ⊆ G.neighborSet v₁ ∩ A := by
      intro z hz; rcases hz with rfl | rfl
      · exact ⟨h₁.2.2.symm, h₁.1⟩
      · exact ⟨h₂.2.2.symm, h₂.1⟩
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_pair hune] at hle
    have := hno_dup_right v₁ ⟨adj_mem_right hB h₁.2.2, h₁.2.1⟩; omega
  exact ⟨a₁, a₂, a₃, b₁, b₂, b₃,
    hm1.1, hm2.1, hm3.1,
    ⟨adj_mem_right hB hm1.2.2, hm1.2.1⟩,
    ⟨adj_mem_right hB hm2.2.2, hm2.2.1⟩,
    ⟨adj_mem_right hB hm3.2.2, hm3.2.1⟩,
    hneq_l hm1 hm2 h12, hneq_l hm1 hm3 h13, hneq_l hm2 hm3 h23,
    hneq_r hm1 hm2 h12, hneq_r hm1 hm3 h13, hneq_r hm2 hm3 h23,
    hm1.2.2, hm2.2.2, hm3.2.2, hcut⟩

-- Contracting the opposite shore S \ A into a single vertex w ∈ S \ A.
private def contractGraph (G : SimpleGraph V) (A : Set V) (a₁ a₂ a₃ w : V) : SimpleGraph V where
  Adj x y :=
    (x ∈ A ∧ y ∈ A ∧ G.Adj x y) ∨
    (x = w ∧ y ∈ ({a₁, a₂, a₃} : Set V) ∧ x ≠ y) ∨
    (y = w ∧ x ∈ ({a₁, a₂, a₃} : Set V) ∧ x ≠ y)
  symm := ⟨fun x y h => by
    rcases h with ⟨hx, hy, hxy⟩ | ⟨rfl, hy, hne⟩ | ⟨rfl, hx, hne⟩
    · exact Or.inl ⟨hy, hx, hxy.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, hy, hne.symm⟩)
    · exact Or.inr (Or.inl ⟨rfl, hx, hne.symm⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, _, hxx⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩
    · exact G.loopless.irrefl x hxx
    · exact hne rfl
    · exact hne rfl⟩

-- The contracted graph on A ∪ {b₁} is strictly smaller and satisfies Base.
private lemma contract_base {S A : Set V} {G : SimpleGraph V} (hB : Base S G)
    (hA : A ⊆ S) {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha1 : a₁ ∈ A) (ha2 : a₂ ∈ A) (ha3 : a₃ ∈ A)
    (hb1 : b₁ ∈ S \ A) (hb2 : b₂ ∈ S \ A) (hb3 : b₃ ∈ S \ A)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hcut : cutEdges G A = {(a₁, b₁), (a₂, b₂), (a₃, b₃)}) :
    (A ∪ {b₁}).ncard < S.ncard ∧
    Base (A ∪ {b₁}) (contractGraph G A a₁ a₂ a₃ b₁) ∧
    (contractGraph G A a₁ a₂ a₃ b₁).neighborSet b₁ = {a₁, a₂, a₃} := by
  classical
  let M := contractGraph G A a₁ a₂ a₃ b₁
  let U := A ∪ {b₁}
  have hAge3 : 3 ≤ A.ncard := by
    have hsub : ({a₁, a₂, a₃} : Set V) ⊆ A := by
      intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_insert_of_notMem (by simp [ha12, ha13]), ncard_pair ha23] at hle
    exact hle
  have hBge3 : 3 ≤ (S \ A).ncard := by
    have hsub : ({b₁, b₂, b₃} : Set V) ⊆ S \ A := by
      intro z hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_insert_of_notMem (by simp [hb12, hb13]), ncard_pair hb23] at hle
    exact hle
  have hUcard : U.ncard = A.ncard + 1 := by
    rw [Set.ncard_union_eq (disjoint_singleton_right.mpr hb1.2), ncard_singleton]
  have hScard : S.ncard = A.ncard + (S \ A).ncard := by
    have h1 : A ∪ (S \ A) = S := union_diff_cancel hA
    have h2 := Set.ncard_union_eq (disjoint_sdiff_self_right : Disjoint A (S \ A))
    rw [h1] at h2; exact h2
  have hUlt : U.ncard < S.ncard := by omega
  have hU4 : 4 ≤ U.ncard := by omega
  have hN_b1 : M.neighborSet b₁ = {a₁, a₂, a₃} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, M, contractGraph]
    constructor
    · rintro (⟨hb1A, _, _⟩ | ⟨_, hz, _⟩ | ⟨_, hb1in, _⟩)
      · exact (hb1.2 hb1A).elim
      · exact hz
      · rcases hb1in with h | h | h
        · exact (hb1.2 (h ▸ ha1)).elim
        · exact (hb1.2 (h ▸ ha2)).elim
        · exact (hb1.2 (h ▸ ha3)).elim
    · intro hz
      refine Or.inr (Or.inl ⟨trivial, hz, fun heq => ?_⟩)
      rcases hz with h | h | h
      · exact hb1.2 ((heq.trans h) ▸ ha1)
      · exact hb1.2 ((heq.trans h) ▸ ha2)
      · exact hb1.2 ((heq.trans h) ▸ ha3)
  have hAdjU : ∀ x y, M.Adj x y → x ∈ U := by
    intro x y hxy
    rcases hxy with ⟨hxA, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hxin, _⟩
    · exact Or.inl hxA
    · exact Or.inr rfl
    · rcases hxin with rfl | rfl | rfl
      · exact Or.inl ha1
      · exact Or.inl ha2
      · exact Or.inl ha3
  have hdegU : ∀ v ∈ U, (M.neighborSet v).ncard = 3 := by
    intro v hv
    rcases hv with hvA | rfl
    · by_cases hvin : v ∈ ({a₁, a₂, a₃} : Set V)
      · -- v = a_k has a unique outside neighbor b_k in G, replaced by b₁ in M
        have hex : ∃ b_v, (v, b_v) ∈ cutEdges G A ∧ ∀ y ∉ A, G.Adj v y → y = b_v := by
          rcases hvin with hv1 | hv2 | hv3
          · rw [hv1]; refine ⟨b₁, hcut ▸ mem_insert _ _, fun y hy hadj => ?_⟩
            have hm : (a₁, y) ∈ cutEdges G A := ⟨ha1, hy, hadj⟩
            rw [hcut, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
            rcases hm with h | h | h
            · exact (Prod.mk.inj h).2
            · exact (ha12 (Prod.mk.inj h).1).elim
            · exact (ha13 (Prod.mk.inj h).1).elim
          · rw [hv2]; refine ⟨b₂, hcut ▸ mem_insert_of_mem _ (mem_insert _ _), fun y hy hadj => ?_⟩
            have hm : (a₂, y) ∈ cutEdges G A := ⟨ha2, hy, hadj⟩
            rw [hcut, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
            rcases hm with h | h | h
            · exact (ha12.symm (Prod.mk.inj h).1).elim
            · exact (Prod.mk.inj h).2
            · exact (ha23 (Prod.mk.inj h).1).elim
          · rw [hv3]; refine ⟨b₃, hcut ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)), fun y hy hadj => ?_⟩
            have hm : (a₃, y) ∈ cutEdges G A := ⟨ha3, hy, hadj⟩
            rw [hcut, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
            rcases hm with h | h | h
            · exact (ha13.symm (Prod.mk.inj h).1).elim
            · exact (ha23.symm (Prod.mk.inj h).1).elim
            · exact (Prod.mk.inj h).2
        obtain ⟨b_v, hbv_cut, hbv_uniq⟩ := hex
        have hM_eq : M.neighborSet v = (G.neighborSet v ∩ A) ∪ {b₁} := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, mem_union, mem_inter_iff, mem_singleton_iff, M, contractGraph]
          constructor
          · rintro (⟨_, hyA, hvy⟩ | ⟨hvb1, _, _⟩ | ⟨rfl, _, _⟩)
            · exact Or.inl ⟨hvy, hyA⟩
            · exact (hb1.2 (hvb1 ▸ hvA)).elim
            · exact Or.inr rfl
          · rintro (⟨hvy, hyA⟩ | rfl)
            · exact Or.inl ⟨hvA, hyA, hvy⟩
            · exact Or.inr (Or.inr ⟨rfl, hvin, fun h => hb1.2 (h ▸ hvA)⟩)
        have hG_eq : G.neighborSet v = (G.neighborSet v ∩ A) ∪ {b_v} := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, mem_union, mem_inter_iff, mem_singleton_iff]
          constructor
          · intro hvy
            by_cases hyA : y ∈ A
            · exact Or.inl ⟨hvy, hyA⟩
            · exact Or.inr (hbv_uniq y hyA hvy)
          · rintro (⟨hvy, _⟩ | rfl)
            · exact hvy
            · exact hbv_cut.2.2
        have hd1 : Disjoint (G.neighborSet v ∩ A) {b₁} :=
          disjoint_singleton_right.mpr (fun h => hb1.2 h.2)
        have hd2 : Disjoint (G.neighborSet v ∩ A) {b_v} :=
          disjoint_singleton_right.mpr (fun h => hbv_cut.2.1 h.2)
        have h3 := hB.2.2.2 v (hA hvA)
        rw [hG_eq, Set.ncard_union_eq hd2, ncard_singleton] at h3
        rw [hM_eq, Set.ncard_union_eq hd1, ncard_singleton]
        exact h3
      · -- v ∈ A \ {a₁, a₂, a₃} has all neighbors in A
        have hM_eq : M.neighborSet v = G.neighborSet v := by
          ext y
          simp only [SimpleGraph.mem_neighborSet, M, contractGraph]
          constructor
          · rintro (⟨_, _, hvy⟩ | ⟨hvb1, _, _⟩ | ⟨_, hvin', _⟩)
            · exact hvy
            · exact (hb1.2 (hvb1 ▸ hvA)).elim
            · exact (hvin hvin').elim
          · intro hvy
            have hyA : y ∈ A := by
              by_contra hynA
              have hm : (v, y) ∈ cutEdges G A := ⟨hvA, hynA, hvy⟩
              rw [hcut, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
              rcases hm with h | h | h
              · exact hvin ((Prod.mk.inj h).1 ▸ mem_insert _ _)
              · exact hvin ((Prod.mk.inj h).1 ▸ mem_insert_of_mem _ (mem_insert _ _))
              · exact hvin ((Prod.mk.inj h).1 ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
            exact Or.inl ⟨hvA, hyA, hvy⟩
        rw [hM_eq, hB.2.2.2 v (hA hvA)]
    · rw [hN_b1, ncard_insert_of_notMem (by simp [ha12, ha13]), ncard_pair ha23]
  have h3conn : ∀ x y (P : V → Prop),
      (∀ p q, M.Adj p q → p ≠ x → p ≠ y → q ≠ x → q ≠ y → (P p ↔ P q)) →
      ∀ u ∈ U, ∀ v ∈ U, u ≠ x → u ≠ y → v ≠ x → v ≠ y → (P u ↔ P v) := by
    intro x y P hPinv u hu v hv hux huy hvx hvy
    by_cases hb1_sep : b₁ = x ∨ b₁ = y
    · -- Case 2: b₁ ∈ {x, y}. Let w be the other separator vertex.
      have hex_w : ∃ w : V, ∀ z, (z ≠ x ∧ z ≠ y) ↔ (z ≠ b₁ ∧ z ≠ w) := by
        rcases hb1_sep with rfl | rfl
        · exact ⟨y, fun _ => Iff.rfl⟩
        · exact ⟨x, fun _ => and_comm⟩
      obtain ⟨w, hw⟩ := hex_w
      have hub1 : u ≠ b₁ := ((hw u).mp ⟨hux, huy⟩).1
      have huw : u ≠ w := ((hw u).mp ⟨hux, huy⟩).2
      have hvb1 : v ≠ b₁ := ((hw v).mp ⟨hvx, hvy⟩).1
      have hvw : v ≠ w := ((hw v).mp ⟨hvx, hvy⟩).2
      have huA : u ∈ A := hu.elim id (fun h => (hub1 h).elim)
      have hvA : v ∈ A := hv.elim id (fun h => (hvb1 h).elim)
      by_contra hneP
      -- WLOG P u ∧ ¬ P v by working with X = {z ∈ A | z ≠ w ∧ P z} and Y = {z ∈ A | z ≠ w ∧ ¬ P z}
      have hdisjXY : Disjoint {z ∈ A | z ≠ w ∧ P z} {z ∈ A | z ≠ w ∧ ¬ P z} :=
        Set.disjoint_left.mpr (fun _ h1 h2 => h2.2.2 h1.2.2)
      have hsubA : {z ∈ A | z ≠ w ∧ P z} ∪ {z ∈ A | z ≠ w ∧ ¬ P z} ⊆ A := by
        rintro z (h | h) <;> exact h.1
      have hsum_le3 :
          (ebetween G {z ∈ A | z ≠ w ∧ P z} (S \ A)).ncard +
          (ebetween G {z ∈ A | z ≠ w ∧ ¬ P z} (S \ A)).ncard ≤ 3 := by
        rw [← ebetween_union_left G hdisjXY]
        have hsubE : ebetween G ({z ∈ A | z ≠ w ∧ P z} ∪ {z ∈ A | z ≠ w ∧ ¬ P z}) (S \ A) ⊆
            cutEdges G A := by
          rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩
          exact ⟨hsubA hp, hq.2, hpq⟩
        have hle := Set.ncard_le_ncard hsubE
        rw [hcut] at hle
        have h3 : ({(a₁, b₁), (a₂, b₂), (a₃, b₃)} : Set (V × V)).ncard ≤ 3 :=
          (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
        omega
      -- Clean version with Disjoint Z W:
      have hcontra' : ∀ (Z W : Set V),
          Z ⊆ A → W ⊆ A → Disjoint Z W → Z.Nonempty → W.Nonempty →
          (∀ z ∈ Z, z ≠ w) → (∀ z ∈ W, z ≠ w) →
          (∀ z ∈ A, z ≠ w → z ∈ Z ∨ z ∈ W) →
          (∀ p ∈ Z, ∀ q ∈ W, ¬ G.Adj p q) →
          (ebetween G Z (S \ A)).ncard ≤ 1 → False := by
        intro Z W hZA hWA hZW ⟨z₀, hz₀⟩ ⟨w₀, hw₀⟩ hZw hWw hZWcov hnoZW he1
        have hw₀nZ : w₀ ∉ Z := Set.disjoint_right.mp hZW hw₀
        by_cases he0 : (ebetween G Z (S \ A)).ncard = 0
        · rw [ncard_eq_zero] at he0
          have hstep := hB.2.2.1 w w (fun z => z ∈ Z) (by
            intro p q hpq hpw _ hqw _
            have imp : ∀ p q, G.Adj p q → p ∈ Z → q ≠ w → q ∈ Z := by
              intro p q hpq hpZ hqw
              by_cases hqA : q ∈ A
              · rcases hZWcov q hqA hqw with hqZ | hqW
                · exact hqZ
                · exact (hnoZW p hpZ q hqW hpq).elim
              · have hm : (p, q) ∈ ebetween G Z (S \ A) := ⟨hpZ, ⟨adj_mem_right hB hpq, hqA⟩, hpq⟩
                rw [he0] at hm; exact hm.elim
            exact ⟨fun hp => imp p q hpq hp hqw, fun hq => imp q p hpq.symm hq hpw⟩)
          exact hw₀nZ ((hstep z₀ (hA (hZA hz₀)) w₀ (hA (hWA hw₀)) (hZw z₀ hz₀) (hZw z₀ hz₀) (hWw w₀ hw₀) (hWw w₀ hw₀)).mp hz₀)
        · have heq1 : (ebetween G Z (S \ A)).ncard = 1 := by omega
          rw [Set.ncard_eq_one] at heq1
          obtain ⟨⟨a₀, b₀⟩, heq1⟩ := heq1
          have hb₀nA : b₀ ∉ A := (heq1 ▸ mem_singleton _ : (a₀, b₀) ∈ ebetween G Z (S \ A)).2.1.2
          have hstep := hB.2.2.1 w b₀ (fun z => z ∈ Z) (by
            intro p q hpq hpw hpb hqw hqb
            have imp : ∀ p q, G.Adj p q → p ∈ Z → q ≠ w → q ≠ b₀ → q ∈ Z := by
              intro p q hpq hpZ hqw hqb
              by_cases hqA : q ∈ A
              · rcases hZWcov q hqA hqw with hqZ | hqW
                · exact hqZ
                · exact (hnoZW p hpZ q hqW hpq).elim
              · have hm : (p, q) ∈ ebetween G Z (S \ A) := ⟨hpZ, ⟨adj_mem_right hB hpq, hqA⟩, hpq⟩
                rw [heq1, mem_singleton_iff, Prod.mk.injEq] at hm
                exact (hqb hm.2).elim
            exact ⟨fun hp => imp p q hpq hp hqw hqb, fun hq => imp q p hpq.symm hq hpw hpb⟩)
          have hz₀b : z₀ ≠ b₀ := fun h => hb₀nA (h ▸ hZA hz₀)
          have hw₀b : w₀ ≠ b₀ := fun h => hb₀nA (h ▸ hWA hw₀)
          exact hw₀nZ ((hstep z₀ (hA (hZA hz₀)) w₀ (hA (hWA hw₀)) (hZw z₀ hz₀) hz₀b (hWw w₀ hw₀) hw₀b).mp hz₀)
      have hne1 : {z ∈ A | z ≠ w ∧ P z}.Nonempty ∧ {z ∈ A | z ≠ w ∧ ¬ P z}.Nonempty := by
        by_cases hPu : P u
        · exact ⟨⟨u, huA, huw, hPu⟩, ⟨v, hvA, hvw, fun hPv => hneP (iff_of_true hPu hPv)⟩⟩
        · have hPv : P v := by by_contra hnPv; exact hneP (iff_of_false hPu hnPv)
          exact ⟨⟨v, hvA, hvw, hPv⟩, ⟨u, huA, huw, hPu⟩⟩
      have hno12 : ∀ p ∈ {z ∈ A | z ≠ w ∧ P z}, ∀ q ∈ {z ∈ A | z ≠ w ∧ ¬ P z}, ¬ G.Adj p q := by
        intro p hp q hq hpq
        have hM : M.Adj p q := Or.inl ⟨hp.1, hq.1, hpq⟩
        have hpxy := (hw p).mpr ⟨fun h => hb1.2 (h ▸ hp.1), hp.2.1⟩
        have hqxy := (hw q).mpr ⟨fun h => hb1.2 (h ▸ hq.1), hq.2.1⟩
        exact hq.2.2 ((hPinv p q hM hpxy.1 hpxy.2 hqxy.1 hqxy.2).mp hp.2.2)
      by_cases hle1 : (ebetween G {z ∈ A | z ≠ w ∧ P z} (S \ A)).ncard ≤ 1
      · exact hcontra' _ _ (fun _ h => h.1) (fun _ h => h.1) hdisjXY hne1.1 hne1.2
          (fun _ h => h.2.1) (fun _ h => h.2.1)
          (fun z hzA hzw => by by_cases hPz : P z; exact Or.inl ⟨hzA, hzw, hPz⟩; exact Or.inr ⟨hzA, hzw, hPz⟩)
          hno12 hle1
      · exact hcontra' _ _ (fun _ h => h.1) (fun _ h => h.1) hdisjXY.symm hne1.2 hne1.1
          (fun _ h => h.2.1) (fun _ h => h.2.1)
          (fun z hzA hzw => by by_cases hPz : P z; exact Or.inr ⟨hzA, hzw, hPz⟩; exact Or.inl ⟨hzA, hzw, hPz⟩)
          (fun p hp q hq hpq => hno12 q hq p hp hpq.symm) (by omega)
    · -- Case 1: b₁ ∉ {x, y}. Lift P to S by Q z := if z ∈ A then P z else P b₁.
      push_neg at hb1_sep
      let Q : V → Prop := fun z => if z ∈ A then P z else P b₁
      have hQinv : ∀ p q, G.Adj p q → p ≠ x → p ≠ y → q ≠ x → q ≠ y → (Q p ↔ Q q) := by
        intro p q hpq hpx hpy hqx hqy
        by_cases hpA : p ∈ A <;> by_cases hqA : q ∈ A
        · simp only [Q, if_pos hpA, if_pos hqA]
          exact hPinv p q (Or.inl ⟨hpA, hqA, hpq⟩) hpx hpy hqx hqy
        · simp only [Q, if_pos hpA, if_neg hqA]
          have hm : (p, q) ∈ cutEdges G A := ⟨hpA, hqA, hpq⟩
          rw [hcut, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
          have hpin : p ∈ ({a₁, a₂, a₃} : Set V) := by
            rcases hm with h | h | h
            · exact (Prod.mk.inj h).1 ▸ mem_insert _ _
            · exact (Prod.mk.inj h).1 ▸ mem_insert_of_mem _ (mem_insert _ _)
            · exact (Prod.mk.inj h).1 ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
          have hM : M.Adj p b₁ := Or.inr (Or.inr ⟨rfl, hpin, fun h => hb1.2 (h ▸ hpA)⟩)
          exact hPinv p b₁ hM hpx hpy hb1_sep.1 hb1_sep.2
        · simp only [Q, if_neg hpA, if_pos hqA]
          have hm : (q, p) ∈ cutEdges G A := ⟨hqA, hpA, hpq.symm⟩
          rw [hcut, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
          have hqin : q ∈ ({a₁, a₂, a₃} : Set V) := by
            rcases hm with h | h | h
            · exact (Prod.mk.inj h).1 ▸ mem_insert _ _
            · exact (Prod.mk.inj h).1 ▸ mem_insert_of_mem _ (mem_insert _ _)
            · exact (Prod.mk.inj h).1 ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
          have hM : M.Adj b₁ q := Or.inr (Or.inl ⟨rfl, hqin, fun h => hb1.2 (h ▸ hqA)⟩)
          exact hPinv b₁ q hM hb1_sep.1 hb1_sep.2 hqx hqy
        · simp only [Q, if_neg hpA, if_neg hqA]
      have huS : u ∈ S := hu.elim (fun h => hA h) (fun h => h ▸ hb1.1)
      have hvS : v ∈ S := hv.elim (fun h => hA h) (fun h => h ▸ hb1.1)
      have hQu : Q u ↔ P u := by
        rcases hu with huA | rfl
        · simp [Q, huA]
        · simp [Q, hb1.2]
      have hQv : Q v ↔ P v := by
        rcases hv with hvA | rfl
        · simp [Q, hvA]
        · simp [Q, hb1.2]
      exact hQu.symm.trans ((hB.2.2.1 x y Q hQinv u huS v hvS hux huy hvx hvy).trans hQv)
  exact ⟨hUlt, ⟨hU4, hAdjU, h3conn, hdegU⟩, hN_b1⟩

-- Every 3-edge-colorable cubic graph has a cycle double cover (using Fin 3).
private lemma cover_of_colorable {U : Set V} {M : SimpleGraph V}
    (hB : Base U M) (hCol : Colorable U M) : Cover M := by
  classical
  obtain ⟨c, hsym, hbij⟩ := hCol
  let F : V → V → Set (Fin 3) := fun x y => if M.Adj x y then {i : Fin 3 | i ≠ c x y} else ∅
  refine ⟨Fin 3, inferInstance, F, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : M.Adj x y
    · simp only [F, if_pos h, if_pos h.symm, hsym x y]
    · have h' : ¬ M.Adj y x := fun a => h a.symm
      simp only [F, if_neg h, if_neg h']
  · intro x y i hi
    by_contra hn
    simp only [F, if_neg hn, mem_empty_iff_false] at hi
  · intro x y hxy
    simp only [F, if_pos hxy]
    have heq : {i : Fin 3 | i ≠ c x y} = (univ : Set (Fin 3)) \ {c x y} := by
      ext i; simp
    rw [heq, Set.ncard_diff (subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin, ncard_singleton]
  · intro v i hne
    obtain ⟨x₀, hx₀⟩ := hne
    have hM0 : M.Adj v x₀ := by
      by_contra hn; simp only [F, mem_setOf_eq, if_neg hn, mem_empty_iff_false] at hx₀
    have hvU : v ∈ U := hB.2.1 v x₀ hM0
    obtain ⟨y, hyN, hcy⟩ := (hbij v hvU).2.2 (mem_univ i)
    have heq : {x | i ∈ F v x} = M.neighborSet v \ {y} := by
      ext x
      simp only [F, mem_setOf_eq, mem_diff, mem_singleton_iff, SimpleGraph.mem_neighborSet]
      constructor
      · intro hx
        by_cases hMx : M.Adj v x
        · simp only [if_pos hMx, mem_setOf_eq] at hx
          refine ⟨hMx, fun hxy => hx ?_⟩
          rw [hxy, hcy]
        · simp only [if_neg hMx, mem_empty_iff_false] at hx
      · rintro ⟨hMx, hxy⟩
        simp only [if_pos hMx, mem_setOf_eq]
        intro hic
        exact hxy ((hbij v hvU).2.1 hMx hyN (hic.symm.trans hcy.symm))
    rw [heq, Set.ncard_diff (singleton_subset_iff.mpr hyN), hB.2.2.2 v hvU, ncard_singleton]

-- At a degree-3 vertex w with neighbors {u₁, u₂, u₃} in a cycle double cover,
-- the 3 incident edges receive the 3 pairs of a 3-element color set {α₁, α₂, α₃}.
private lemma boundary_colors_of_cover {M : SimpleGraph V} {C : Type} [Finite C]
    {F : V → V → Set C}
    (hsupp : ∀ x y i, i ∈ F x y → M.Adj x y)
    (hcard2 : ∀ x y, M.Adj x y → (F x y).ncard = 2)
    (hdeg2 : ∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)
    {w u₁ u₂ u₃ : V} (hNw : M.neighborSet w = {u₁, u₂, u₃})
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    ∃ α₁ α₂ α₃ : C, α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
      F w u₁ = {α₂, α₃} ∧ F w u₂ = {α₁, α₃} ∧ F w u₃ = {α₁, α₂} := by
  have hadj1 : M.Adj w u₁ := by rw [← SimpleGraph.mem_neighborSet, hNw]; simp
  have hadj2 : M.Adj w u₂ := by rw [← SimpleGraph.mem_neighborSet, hNw]; simp
  have hadj3 : M.Adj w u₃ := by rw [← SimpleGraph.mem_neighborSet, hNw]; simp
  have h1c := hcard2 w u₁ hadj1
  have h2c := hcard2 w u₂ hadj2
  have h3c := hcard2 w u₃ hadj3
  rw [Set.ncard_eq_two] at h1c
  obtain ⟨p, q, hpq, hF1⟩ := h1c
  -- Any color c in F w u_k appears in exactly 2 of {u₁, u₂, u₃}.
  have hsub3 : ∀ c : C, {x | c ∈ F w x} ⊆ {u₁, u₂, u₃} := by
    intro c x hx; rw [← hNw]; exact hsupp w x c hx
  have hex_other : ∀ c : C, c ∈ F w u₁ → (c ∈ F w u₂ ∧ c ∉ F w u₃) ∨ (c ∈ F w u₃ ∧ c ∉ F w u₂) := by
    intro c hc1
    have h2 := hdeg2 w c ⟨u₁, hc1⟩
    by_cases hc2 : c ∈ F w u₂ <;> by_cases hc3 : c ∈ F w u₃
    · have heq : {x | c ∈ F w x} = {u₁, u₂, u₃} := by
        apply Subset.antisymm (hsub3 c)
        intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
      rw [heq, ncard_insert_of_notMem (by simp [h12, h13]), ncard_pair h23] at h2; omega
    · exact Or.inl ⟨hc2, hc3⟩
    · exact Or.inr ⟨hc3, hc2⟩
    · have hsub1 : {x | c ∈ F w x} ⊆ {u₁} := by
        intro x hx
        have hx3 := hsub3 c hx
        rcases hx3 with rfl | rfl | rfl
        · exact mem_singleton _
        · exact (hc2 hx).elim
        · exact (hc3 hx).elim
      have hle := Set.ncard_le_ncard hsub1
      rw [ncard_singleton] at hle; omega
  have hp_in : p ∈ F w u₁ := hF1 ▸ mem_insert _ _
  have hq_in : q ∈ F w u₁ := hF1 ▸ mem_insert_of_mem _ (mem_singleton _)
  -- p and q cannot go to the same second edge (else F w u_k = {p, q} leaves F w u_l with no partner).
  have hnot_same : ¬ (p ∈ F w u₂ ∧ q ∈ F w u₂) ∧ ¬ (p ∈ F w u₃ ∧ q ∈ F w u₃) := by
    constructor
    · rintro ⟨hp2, hq2⟩
      have hp3 : p ∉ F w u₃ := (hex_other p hp_in).elim (fun h => h.2) (fun h => (h.2 hp2).elim)
      have hq3 : q ∉ F w u₃ := (hex_other q hq_in).elim (fun h => h.2) (fun h => (h.2 hq2).elim)
      have hF2 : F w u₂ = {p, q} := by
        symm; apply Set.eq_of_subset_of_ncard_le
        · intro c hc; rcases hc with rfl | rfl <;> assumption
        · rw [ncard_pair hpq, h2c]
        · exact Set.toFinite _
      have hne3 : (F w u₃).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      obtain ⟨r, hr3⟩ := hne3
      have hr2 := hdeg2 w r ⟨u₃, hr3⟩
      have hrn1 : r ∉ F w u₁ := by
        intro hr1; rw [hF1] at hr1; rcases hr1 with rfl | rfl; exact hp3 hr3; exact hq3 hr3
      have hrn2 : r ∉ F w u₂ := by
        intro hr2'; rw [hF2] at hr2'; rcases hr2' with rfl | rfl; exact hp3 hr3; exact hq3 hr3
      have hsub : {x | r ∈ F w x} ⊆ {u₃} := by
        intro x hx; rcases hsub3 r hx with rfl | rfl | rfl
        · exact (hrn1 hx).elim
        · exact (hrn2 hx).elim
        · exact mem_singleton _
      have hle := Set.ncard_le_ncard hsub; rw [ncard_singleton] at hle; omega
    · rintro ⟨hp3, hq3⟩
      have hp2 : p ∉ F w u₂ := (hex_other p hp_in).elim (fun h => (h.2 hp3).elim) (fun h => h.2)
      have hq2 : q ∉ F w u₂ := (hex_other q hq_in).elim (fun h => (h.2 hq3).elim) (fun h => h.2)
      have hF3 : F w u₃ = {p, q} := by
        symm; apply Set.eq_of_subset_of_ncard_le
        · intro c hc; rcases hc with rfl | rfl <;> assumption
        · rw [ncard_pair hpq, h3c]
        · exact Set.toFinite _
      have hne2 : (F w u₂).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      obtain ⟨r, hr2⟩ := hne2
      have hr2' := hdeg2 w r ⟨u₂, hr2⟩
      have hrn1 : r ∉ F w u₁ := by
        intro hr1; rw [hF1] at hr1; rcases hr1 with rfl | rfl; exact hp2 hr2; exact hq2 hr2
      have hrn3 : r ∉ F w u₃ := by
        intro hr3'; rw [hF3] at hr3'; rcases hr3' with rfl | rfl; exact hp2 hr2; exact hq2 hr2
      have hsub : {x | r ∈ F w x} ⊆ {u₂} := by
        intro x hx; rcases hsub3 r hx with rfl | rfl | rfl
        · exact (hrn1 hx).elim
        · exact mem_singleton _
        · exact (hrn3 hx).elim
      have hle := Set.ncard_le_ncard hsub; rw [ncard_singleton] at hle; omega
  -- Pick α₂ ∈ F w u₁ ∩ F w u₃ and α₃ ∈ F w u₁ ∩ F w u₂.
  have hsplit : ∃ α₂ α₃ : C, α₂ ≠ α₃ ∧ F w u₁ = {α₂, α₃} ∧
      α₃ ∈ F w u₂ ∧ α₃ ∉ F w u₃ ∧ α₂ ∈ F w u₃ ∧ α₂ ∉ F w u₂ := by
    rcases hex_other p hp_in with ⟨hp2, hp3⟩ | ⟨hp3, hp2⟩
    · rcases hex_other q hq_in with ⟨hq2, _⟩ | ⟨hq3, hq2⟩
      · exact (hnot_same.1 ⟨hp2, hq2⟩).elim
      · exact ⟨q, p, hpq.symm, by rw [hF1, Set.pair_comm], hp2, hp3, hq3, hq2⟩
    · rcases hex_other q hq_in with ⟨hq2, hq3⟩ | ⟨hq3, _⟩
      · exact ⟨p, q, hpq, hF1, hq2, hq3, hp3, hp2⟩
      · exact (hnot_same.2 ⟨hp3, hq3⟩).elim
  obtain ⟨α₂, α₃, h23c, hF1', ha32, ha33, ha23, ha22⟩ := hsplit
  have hdiff2 : (F w u₂ \ {α₃}).ncard = 1 := by
    rw [Set.ncard_diff (singleton_subset_iff.mpr ha32), h2c, ncard_singleton]
  rw [Set.ncard_eq_one] at hdiff2
  obtain ⟨α₁, hα1⟩ := hdiff2
  have ha1_in2 : α₁ ∈ F w u₂ := (hα1 ▸ mem_singleton α₁ : α₁ ∈ F w u₂ \ {α₃}).1
  have ha13 : α₁ ≠ α₃ := (hα1 ▸ mem_singleton α₁ : α₁ ∈ F w u₂ \ {α₃}).2
  have ha12 : α₁ ≠ α₂ := fun h => ha22 (h ▸ ha1_in2)
  have hF2' : F w u₂ = {α₁, α₃} := by
    have h1 := (diff_union_of_subset (singleton_subset_iff.mpr ha32)).symm
    rw [h1, hα1]; ext c; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  have ha1_n1 : α₁ ∉ F w u₁ := by
    rw [hF1']; simp [ha12, ha13]
  have ha1_in3 : α₁ ∈ F w u₃ := by
    by_contra hn3
    have h2 := hdeg2 w α₁ ⟨u₂, ha1_in2⟩
    have hsub : {x | α₁ ∈ F w x} ⊆ {u₂} := by
      intro x hx; rcases hsub3 α₁ hx with rfl | rfl | rfl
      · exact (ha1_n1 hx).elim
      · exact mem_singleton _
      · exact (hn3 hx).elim
    have hle := Set.ncard_le_ncard hsub; rw [ncard_singleton] at hle; omega
  have hF3' : F w u₃ = {α₁, α₂} := by
    symm; apply Set.eq_of_subset_of_ncard_le
    · intro c hc; rcases hc with rfl | rfl <;> assumption
    · rw [ncard_pair ha12, h3c]
    · exact Set.toFinite _
  exact ⟨α₁, α₂, α₃, ha12, ha13, h23c, hF1', hF2', hF3'⟩

-- Gluing cycle double covers of the two contracted shores into a cycle double cover of G.
private lemma glue_covers {S A : Set V} {G : SimpleGraph V} (hB : Base S G)
    (hA : A ⊆ S) {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha1 : a₁ ∈ A) (ha2 : a₂ ∈ A) (ha3 : a₃ ∈ A)
    (hb1 : b₁ ∈ S \ A) (hb2 : b₂ ∈ S \ A) (hb3 : b₃ ∈ S \ A)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hcutA : cutEdges G A = {(a₁, b₁), (a₂, b₂), (a₃, b₃)})
    (hN_b1 : (contractGraph G A a₁ a₂ a₃ b₁).neighborSet b₁ = {a₁, a₂, a₃})
    (hN_a1 : (contractGraph G (S \ A) b₁ b₂ b₃ a₁).neighborSet a₁ = {b₁, b₂, b₃})
    (hCovA : Cover (contractGraph G A a₁ a₂ a₃ b₁))
    (hCovB : Cover (contractGraph G (S \ A) b₁ b₂ b₃ a₁)) :
    Cover G := by
  classical
  let M_A := contractGraph G A a₁ a₂ a₃ b₁
  let M_B := contractGraph G (S \ A) b₁ b₂ b₃ a₁
  obtain ⟨C_A, hFinA, F_A, hsymA, hsuppA, hcardA, hdegA⟩ := hCovA
  obtain ⟨C_B, hFinB, F_B, hsymB, hsuppB, hcardB, hdegB⟩ := hCovB
  obtain ⟨α₁, α₂, α₃, hα12, hα13, hα23, hFA1, hFA2, hFA3⟩ :=
    boundary_colors_of_cover hsuppA hcardA hdegA hN_b1 ha12 ha13 ha23
  obtain ⟨β₁, β₂, β₃, hβ12, hβ13, hβ23, hFB1, hFB2, hFB3⟩ :=
    boundary_colors_of_cover hsuppB hcardB hdegB hN_a1 hb12 hb13 hb23
  let C := Sum (Fin 3) (Sum C_A C_B)
  have hFinC : Finite C := inferInstance
  let φA : C_A → C := fun c =>
    if c = α₁ then Sum.inl 0 else if c = α₂ then Sum.inl 1 else if c = α₃ then Sum.inl 2
    else Sum.inr (Sum.inl c)
  let φB : C_B → C := fun c =>
    if c = β₁ then Sum.inl 0 else if c = β₂ then Sum.inl 1 else if c = β₃ then Sum.inl 2
    else Sum.inr (Sum.inr c)
  have hφA_inj : Function.Injective φA := by
    intro c₁ c₂ heq
    simp only [φA] at heq
    by_cases h1 : c₁ = α₁
    · rw [if_pos h1] at heq
      by_cases h4 : c₂ = α₁
      · exact h1.trans h4.symm
      · rw [if_neg h4] at heq; split_ifs at heq <;> cases heq
    · rw [if_neg h1] at heq
      by_cases h2 : c₁ = α₂
      · rw [if_pos h2] at heq
        by_cases h4 : c₂ = α₁
        · rw [if_pos h4] at heq; cases heq
        · rw [if_neg h4] at heq
          by_cases h5 : c₂ = α₂
          · exact h2.trans h5.symm
          · rw [if_neg h5] at heq; split_ifs at heq <;> cases heq
      · rw [if_neg h2] at heq
        by_cases h3 : c₁ = α₃
        · rw [if_pos h3] at heq
          by_cases h4 : c₂ = α₁
          · rw [if_pos h4] at heq; cases heq
          · rw [if_neg h4] at heq
            by_cases h5 : c₂ = α₂
            · rw [if_pos h5] at heq; cases heq
            · rw [if_neg h5] at heq
              by_cases h6 : c₂ = α₃
              · exact h3.trans h6.symm
              · rw [if_neg h6] at heq; cases heq
        · rw [if_neg h3] at heq
          split_ifs at heq <;> first | exact Sum.inl.inj (Sum.inr.inj heq) | cases heq
  have hφB_inj : Function.Injective φB := by
    intro c₁ c₂ heq
    simp only [φB] at heq
    by_cases h1 : c₁ = β₁
    · rw [if_pos h1] at heq
      by_cases h4 : c₂ = β₁
      · exact h1.trans h4.symm
      · rw [if_neg h4] at heq; split_ifs at heq <;> cases heq
    · rw [if_neg h1] at heq
      by_cases h2 : c₁ = β₂
      · rw [if_pos h2] at heq
        by_cases h4 : c₂ = β₁
        · rw [if_pos h4] at heq; cases heq
        · rw [if_neg h4] at heq
          by_cases h5 : c₂ = β₂
          · exact h2.trans h5.symm
          · rw [if_neg h5] at heq; split_ifs at heq <;> cases heq
      · rw [if_neg h2] at heq
        by_cases h3 : c₁ = β₃
        · rw [if_pos h3] at heq
          by_cases h4 : c₂ = β₁
          · rw [if_pos h4] at heq; cases heq
          · rw [if_neg h4] at heq
            by_cases h5 : c₂ = β₂
            · rw [if_pos h5] at heq; cases heq
            · rw [if_neg h5] at heq
              by_cases h6 : c₂ = β₃
              · exact h3.trans h6.symm
              · rw [if_neg h6] at heq; cases heq
        · rw [if_neg h3] at heq
          split_ifs at heq <;> first | exact Sum.inr.inj (Sum.inr.inj heq) | cases heq
  have hφA1 : φA '' F_A b₁ a₁ = {Sum.inl 1, Sum.inl 2} := by
    rw [hFA1, Set.image_pair]; simp [φA, hα12.symm, hα13.symm, hα23.symm]
  have hφA2 : φA '' F_A b₁ a₂ = {Sum.inl 0, Sum.inl 2} := by
    rw [hFA2, Set.image_pair]; simp [φA, hα13.symm, hα23.symm]
  have hφA3 : φA '' F_A b₁ a₃ = {Sum.inl 0, Sum.inl 1} := by
    rw [hFA3, Set.image_pair]; simp [φA, hα12.symm]
  have hφB1 : φB '' F_B a₁ b₁ = {Sum.inl 1, Sum.inl 2} := by
    rw [hFB1, Set.image_pair]; simp [φB, hβ12.symm, hβ13.symm, hβ23.symm]
  have hφB2 : φB '' F_B a₁ b₂ = {Sum.inl 0, Sum.inl 2} := by
    rw [hFB2, Set.image_pair]; simp [φB, hβ13.symm, hβ23.symm]
  have hφB3 : φB '' F_B a₁ b₃ = {Sum.inl 0, Sum.inl 1} := by
    rw [hFB3, Set.image_pair]; simp [φB, hβ12.symm]
  -- Cross-edge label
  let cross : V → V → Set C := fun x y =>
    if (x = a₁ ∧ y = b₁) ∨ (x = b₁ ∧ y = a₁) then {Sum.inl 1, Sum.inl 2}
    else if (x = a₂ ∧ y = b₂) ∨ (x = b₂ ∧ y = a₂) then {Sum.inl 0, Sum.inl 2}
    else if (x = a₃ ∧ y = b₃) ∨ (x = b₃ ∧ y = a₃) then {Sum.inl 0, Sum.inl 1}
    else ∅
  have hcross_sym : ∀ x y, cross x y = cross y x := by
    intro x y; simp only [cross]
    simp only [or_comm (a := x = a₁ ∧ y = b₁), or_comm (a := x = a₂ ∧ y = b₂), or_comm (a := x = a₃ ∧ y = b₃), and_comm]
  let F : V → V → Set C := fun x y =>
    if x ∈ A ∧ y ∈ A then φA '' F_A x y
    else if x ∈ S \ A ∧ y ∈ S \ A then φB '' F_B x y
    else cross x y
  have hAB_adj1 : G.Adj a₁ b₁ := (hcutA ▸ mem_insert _ _ : (a₁, b₁) ∈ cutEdges G A).2.2
  have hAB_adj2 : G.Adj a₂ b₂ := (hcutA ▸ mem_insert_of_mem _ (mem_insert _ _) : (a₂, b₂) ∈ cutEdges G A).2.2
  have hAB_adj3 : G.Adj a₃ b₃ := (hcutA ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)) : (a₃, b₃) ∈ cutEdges G A).2.2
  refine ⟨C, hFinC, F, ?_, ?_, ?_, ?_⟩
  · -- Symmetry
    intro x y
    by_cases hAA : x ∈ A ∧ y ∈ A
    · have hAA' : y ∈ A ∧ x ∈ A := ⟨hAA.2, hAA.1⟩
      simp only [F, if_pos hAA, if_pos hAA', hsymA x y]
    · have hAA' : ¬ (y ∈ A ∧ x ∈ A) := fun h => hAA ⟨h.2, h.1⟩
      by_cases hBB : x ∈ S \ A ∧ y ∈ S \ A
      · have hBB' : y ∈ S \ A ∧ x ∈ S \ A := ⟨hBB.2, hBB.1⟩
        simp only [F, if_neg hAA, if_neg hAA', if_pos hBB, if_pos hBB', hsymB x y]
      · have hBB' : ¬ (y ∈ S \ A ∧ x ∈ S \ A) := fun h => hBB ⟨h.2, h.1⟩
        simp only [F, if_neg hAA, if_neg hAA', if_neg hBB, if_neg hBB', hcross_sym x y]
  · -- Support on G.Adj
    intro x y i hi
    simp only [F] at hi
    split_ifs at hi with hAA hBB
    · obtain ⟨c, hc, _⟩ := hi
      have hMA := hsuppA x y c hc
      rcases hMA with ⟨_, _, hxy⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact hxy
      · exact (hb1.2 hAA.1).elim
      · exact (hb1.2 hAA.2).elim
    · obtain ⟨c, hc, _⟩ := hi
      have hMB := hsuppB x y c hc
      rcases hMB with ⟨_, _, hxy⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact hxy
      · exact (hBB.1.2 ha1).elim
      · exact (hBB.2.2 ha1).elim
    · simp only [cross] at hi
      split_ifs at hi with h1 h2 h3
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAB_adj1; exact hAB_adj1.symm
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAB_adj2; exact hAB_adj2.symm
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hAB_adj3; exact hAB_adj3.symm
      · exact hi.elim
  · -- Each edge of G gets 2 colors
    intro x y hxy
    have hxS : x ∈ S := hB.2.1 x y hxy
    have hyS : y ∈ S := adj_mem_right hB hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [F, if_pos (And.intro hxA hyA)]
      rw [Set.ncard_image_of_injective _ hφA_inj]
      exact hcardA x y (Or.inl ⟨hxA, hyA, hxy⟩)
    · have hnotAA : ¬ (x ∈ A ∧ y ∈ A) := fun h => hyA h.2
      have hnotBB : ¬ (x ∈ S \ A ∧ y ∈ S \ A) := fun h => h.1.2 hxA
      simp only [F, if_neg hnotAA, if_neg hnotBB, cross]
      have hm : (x, y) ∈ cutEdges G A := ⟨hxA, hyA, hxy⟩
      rw [hcutA, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [if_pos (Or.inl ⟨rfl, rfl⟩), ncard_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [if_neg (by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact ha12.symm h1; exact hb1.2 (h1 ▸ ha2)),
            if_pos (Or.inl ⟨rfl, rfl⟩), ncard_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [if_neg (by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact ha13.symm h1; exact hb1.2 (h1 ▸ ha3)),
            if_neg (by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact ha23.symm h1; exact hb2.2 (h1 ▸ ha3)),
            if_pos (Or.inl ⟨rfl, rfl⟩), ncard_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
    · have hnotAA : ¬ (x ∈ A ∧ y ∈ A) := fun h => hxA h.1
      have hnotBB : ¬ (x ∈ S \ A ∧ y ∈ S \ A) := fun h => h.2.2 hyA
      simp only [F, if_neg hnotAA, if_neg hnotBB, cross]
      have hm : (y, x) ∈ cutEdges G A := ⟨hyA, hxA, hxy.symm⟩
      rw [hcutA, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [if_pos (Or.inr ⟨rfl, rfl⟩), ncard_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [if_neg (by rintro (⟨_, h1⟩ | ⟨_, h1⟩); exact hb1.2 (h1 ▸ ha2); exact ha12.symm h1),
            if_pos (Or.inr ⟨rfl, rfl⟩), ncard_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [if_neg (by rintro (⟨_, h1⟩ | ⟨_, h1⟩); exact hb1.2 (h1 ▸ ha3); exact ha13.symm h1),
            if_neg (by rintro (⟨_, h1⟩ | ⟨_, h1⟩); exact hb2.2 (h1 ▸ ha3); exact ha23.symm h1),
            if_pos (Or.inr ⟨rfl, rfl⟩), ncard_pair (by intro h; injection h with h'; exact absurd h' (by decide))]
    · have hnotAA : ¬ (x ∈ A ∧ y ∈ A) := fun h => hxA h.1
      have hBB : x ∈ S \ A ∧ y ∈ S \ A := ⟨⟨hxS, hxA⟩, ⟨hyS, hyA⟩⟩
      simp only [F, if_neg hnotAA, if_pos hBB]
      rw [Set.ncard_image_of_injective _ hφB_inj]
      exact hcardB x y (Or.inl ⟨hBB.1, hBB.2, hxy⟩)
  · -- Degree-2 condition at every vertex v and every color i
    intro v i hne
    obtain ⟨x₀, hx₀⟩ := hne
    -- First deduce v ∈ S from hx₀
    have hvS : v ∈ S := by
      simp only [F, mem_setOf_eq] at hx₀
      split_ifs at hx₀ with hAA hBB
      · exact hA hAA.1
      · exact hBB.1.1
      · simp only [cross] at hx₀
        split_ifs at hx₀ with h1 h2 h3
        · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hA ha1; exact hb1.1
        · rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hA ha2; exact hb2.1
        · rcases h3 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hA ha3; exact hb3.1
        · exact hx₀.elim
    by_cases hvA : v ∈ A
    · -- v ∈ A: relate {x | i ∈ F v x} bijectively to {x | c ∈ F_A v x} for unique c with φA c = i
      -- Better direct characterization using F_A v b₁:
      have hcross_A' : ∀ x ∉ A, i ∈ F v x ↔
          ((v = a₁ ∧ x = b₁) ∨ (v = a₂ ∧ x = b₂) ∨ (v = a₃ ∧ x = b₃)) ∧ i ∈ φA '' F_A v b₁ := by
        intro x hxnA
        have hnotAA : ¬ (v ∈ A ∧ x ∈ A) := fun h => hxnA h.2
        have hnotBB : ¬ (v ∈ S \ A ∧ x ∈ S \ A) := fun h => h.1.2 hvA
        simp only [F, if_neg hnotAA, if_neg hnotBB, cross]
        by_cases hv1 : v = a₁
        · rw [hv1]
          by_cases hx1 : x = b₁
          · rw [hx1, if_pos (Or.inl ⟨rfl, rfl⟩), hsymA a₁ b₁, hφA1]; simp
          · rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hx1 h; exact hb1.2 (h ▸ ha1)),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha12 h; exact hb2.2 (h ▸ ha1)),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha13 h; exact hb3.2 (h ▸ ha1))]
            simp [hx1, ha12, ha13]
        · by_cases hv2 : v = a₂
          · rw [hv2]
            by_cases hx2 : x = b₂
            · rw [hx2, if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha12.symm h; exact hb1.2 (h ▸ ha2)),
                  if_pos (Or.inl ⟨rfl, rfl⟩), hsymA a₂ b₁, hφA2]; simp
            · rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha12.symm h; exact hb1.2 (h ▸ ha2)),
                  if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hx2 h; exact hb2.2 (h ▸ ha2)),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha23 h; exact hb3.2 (h ▸ ha2))]
              simp [hx2, ha12.symm, ha23]
          · by_cases hv3 : v = a₃
            · rw [hv3]
              by_cases hx3 : x = b₃
              · rw [hx3, if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha13.symm h; exact hb1.2 (h ▸ ha3)),
                    if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha23.symm h; exact hb2.2 (h ▸ ha3)),
                    if_pos (Or.inl ⟨rfl, rfl⟩), hsymA a₃ b₁, hφA3]; simp
              · rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha13.symm h; exact hb1.2 (h ▸ ha3)),
                    if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact ha23.symm h; exact hb2.2 (h ▸ ha3)),
                    if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩); exact hx3 h; exact hb3.2 (h ▸ ha3))]
                simp [hx3, ha13.symm, ha23.symm]
            · rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv1 h; exact hb1.2 (h ▸ hvA)),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv2 h; exact hb2.2 (h ▸ hvA)),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hv3 h; exact hb3.2 (h ▸ hvA))]
              simp [hv1, hv2, hv3]
      -- Find c ∈ C_A with φA c = i from hx₀
      have hex_c : ∃ c : C_A, φA c = i := by
        by_cases hx0A : x₀ ∈ A
        · have hx0' : i ∈ φA '' F_A v x₀ := by simpa only [mem_setOf_eq, F, if_pos (And.intro hvA hx0A)] using hx₀
          obtain ⟨c, _, rfl⟩ := hx0'; exact ⟨c, rfl⟩
        · have hx0' := (hcross_A' x₀ hx0A).mp hx₀
          obtain ⟨c, _, rfl⟩ := hx0'.2; exact ⟨c, rfl⟩
      obtain ⟨c, rfl⟩ := hex_c
      -- Bijection {x | φA c ∈ F v x} ≃ {x | c ∈ F_A v x} via x ↦ if x ∈ A then x else b₁
      have hcard_eq : {x | φA c ∈ F v x}.ncard = {x | c ∈ F_A v x}.ncard := by
        refine Set.ncard_congr (fun x _ => if x ∈ A then x else b₁) ?_ ?_ ?_
        · intro x hx
          by_cases hxA : x ∈ A
          · simp only [if_pos hxA, mem_setOf_eq]
            have hx' : φA c ∈ φA '' F_A v x := by simpa only [mem_setOf_eq, F, if_pos (And.intro hvA hxA)] using hx
            obtain ⟨c', hc', heq⟩ := hx'
            exact (hφA_inj heq) ▸ hc'
          · simp only [if_neg hxA, mem_setOf_eq]
            have hx' := (hcross_A' x hxA).mp hx
            obtain ⟨c', hc', heq⟩ := hx'.2
            exact (hφA_inj heq) ▸ hc'
        · intro x₁ x₂ hx₁ hx₂ heq
          by_cases h1A : x₁ ∈ A <;> by_cases h2A : x₂ ∈ A
          · simpa only [if_pos h1A, if_pos h2A] using heq
          · simp only [if_pos h1A, if_neg h2A] at heq; exact (hb1.2 (heq ▸ h1A)).elim
          · simp only [if_neg h1A, if_pos h2A] at heq; exact (hb1.2 (heq.symm ▸ h2A)).elim
          · have h1 := ((hcross_A' x₁ h1A).mp hx₁).1
            have h2 := ((hcross_A' x₂ h2A).mp hx₂).1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
            all_goals try rfl
            all_goals first | exact (ha12 h).elim | exact (ha13 h).elim | exact (ha23 h).elim
                            | exact (ha12.symm h).elim | exact (ha13.symm h).elim | exact (ha23.symm h).elim
        · intro y hy
          by_cases hyA : y ∈ A
          · refine ⟨y, ?_, by simp [hyA]⟩
            simp only [mem_setOf_eq, F, if_pos (And.intro hvA hyA)]
            exact ⟨c, hy, rfl⟩
          · have hMy : M_A.Adj v y := hsuppA v y c hy
            have hyb1 : y = b₁ := by
              rcases hMy with ⟨_, hyA', _⟩ | ⟨hvb1, _, _⟩ | ⟨rfl, _, _⟩
              · exact (hyA hyA').elim
              · exact (hb1.2 (hvb1 ▸ hvA)).elim
              · rfl
            subst y
            have hvin : v ∈ ({a₁, a₂, a₃} : Set V) := by
              rcases hMy with ⟨_, hb1A, _⟩ | ⟨hvb1, _, _⟩ | ⟨_, hvin, _⟩
              · exact (hb1.2 hb1A).elim
              · exact (hb1.2 (hvb1 ▸ hvA)).elim
              · exact hvin
            rcases hvin with rfl | rfl | rfl
            · exact ⟨b₁, (hcross_A' b₁ hb1.2).mpr ⟨Or.inl ⟨rfl, rfl⟩, ⟨c, hy, rfl⟩⟩, by simp [hb1.2]⟩
            · exact ⟨b₂, (hcross_A' b₂ hb2.2).mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ⟨c, hy, rfl⟩⟩, by simp [hb2.2]⟩
            · exact ⟨b₃, (hcross_A' b₃ hb3.2).mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ⟨c, hy, rfl⟩⟩, by simp [hb3.2]⟩
      have hneA : {x | c ∈ F_A v x}.Nonempty := by
        by_cases hx0A : x₀ ∈ A
        · have hx0' : φA c ∈ φA '' F_A v x₀ := by simpa only [mem_setOf_eq, F, if_pos (And.intro hvA hx0A)] using hx₀
          obtain ⟨c', hc', heq⟩ := hx0'
          exact ⟨x₀, (hφA_inj heq) ▸ hc'⟩
        · have hx0' := (hcross_A' x₀ hx0A).mp hx₀
          obtain ⟨c', hc', heq⟩ := hx0'.2
          exact ⟨b₁, (hφA_inj heq) ▸ hc'⟩
      rw [hcard_eq]
      exact hdegA v c hneA
    · -- v ∈ S \ A: symmetric with φB, F_B, a₁
      have hvB : v ∈ S \ A := ⟨hvS, hvA⟩
      have hcross_B' : ∀ x ∉ S \ A, i ∈ F v x ↔
          ((v = b₁ ∧ x = a₁) ∨ (v = b₂ ∧ x = a₂) ∨ (v = b₃ ∧ x = a₃)) ∧ i ∈ φB '' F_B v a₁ := by
        intro x hxnB
        have hnotAA : ¬ (v ∈ A ∧ x ∈ A) := fun h => hvA h.1
        have hnotBB : ¬ (v ∈ S \ A ∧ x ∈ S \ A) := fun h => hxnB h.2
        simp only [F, if_neg hnotAA, if_neg hnotBB, cross]
        by_cases hv1 : v = b₁
        · rw [hv1]
          by_cases hx1 : x = a₁
          · rw [hx1, if_pos (Or.inr ⟨rfl, rfl⟩), hsymB b₁ a₁, hφB1]; simp
          · rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hb1.2 (h ▸ ha1); exact hx1 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb1.2 (h ▸ ha2); exact hb12 h),
                if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb1.2 (h ▸ ha3); exact hb13 h)]
            simp [hx1, hb12, hb13]
        · by_cases hv2 : v = b₂
          · rw [hv2]
            by_cases hx2 : x = a₂
            · rw [hx2, if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb2.2 (h ▸ ha1); exact hb12.symm h),
                  if_pos (Or.inr ⟨rfl, rfl⟩), hsymB b₂ a₁, hφB2]; simp
            · rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb2.2 (h ▸ ha1); exact hb12.symm h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hb2.2 (h ▸ ha2); exact hx2 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb2.2 (h ▸ ha3); exact hb23 h)]
              simp [hx2, hb12.symm, hb23]
          · by_cases hv3 : v = b₃
            · rw [hv3]
              by_cases hx3 : x = a₃
              · rw [hx3, if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb3.2 (h ▸ ha1); exact hb13.symm h),
                    if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb3.2 (h ▸ ha2); exact hb23.symm h),
                    if_pos (Or.inr ⟨rfl, rfl⟩), hsymB b₃ a₁, hφB3]; simp
              · rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb3.2 (h ▸ ha1); exact hb13.symm h),
                    if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hb3.2 (h ▸ ha2); exact hb23.symm h),
                    if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩); exact hb3.2 (h ▸ ha3); exact hx3 h)]
                simp [hx3, hb13.symm, hb23.symm]
            · rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hvA (h ▸ ha1); exact hv1 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hvA (h ▸ ha2); exact hv2 h),
                  if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩); exact hvA (h ▸ ha3); exact hv3 h)]
              simp [hv1, hv2, hv3]
      have hex_c : ∃ c : C_B, φB c = i := by
        by_cases hx0B : x₀ ∈ S \ A
        · have hx0' : i ∈ φB '' F_B v x₀ := by
            have hnotAA : ¬ (v ∈ A ∧ x₀ ∈ A) := fun h => hvA h.1
            simpa only [mem_setOf_eq, F, if_neg hnotAA, if_pos (And.intro hvB hx0B)] using hx₀
          obtain ⟨c, _, rfl⟩ := hx0'; exact ⟨c, rfl⟩
        · have hx0' := (hcross_B' x₀ hx0B).mp hx₀
          obtain ⟨c, _, rfl⟩ := hx0'.2; exact ⟨c, rfl⟩
      obtain ⟨c, rfl⟩ := hex_c
      have hcard_eq : {x | φB c ∈ F v x}.ncard = {x | c ∈ F_B v x}.ncard := by
        refine Set.ncard_congr (fun x _ => if x ∈ S \ A then x else a₁) ?_ ?_ ?_
        · intro x hx
          by_cases hxB : x ∈ S \ A
          · simp only [if_pos hxB, mem_setOf_eq]
            have hnotAA : ¬ (v ∈ A ∧ x ∈ A) := fun h => hvA h.1
            have hx' : φB c ∈ φB '' F_B v x := by
              simpa only [mem_setOf_eq, F, if_neg hnotAA, if_pos (And.intro hvB hxB)] using hx
            obtain ⟨c', hc', heq⟩ := hx'
            exact (hφB_inj heq) ▸ hc'
          · simp only [if_neg hxB, mem_setOf_eq]
            have hx' := (hcross_B' x hxB).mp hx
            obtain ⟨c', hc', heq⟩ := hx'.2
            exact (hφB_inj heq) ▸ hc'
        · intro x₁ x₂ hx₁ hx₂ heq
          by_cases h1B : x₁ ∈ S \ A <;> by_cases h2B : x₂ ∈ S \ A
          · simpa only [if_pos h1B, if_pos h2B] using heq
          · simp only [if_pos h1B, if_neg h2B] at heq; exact (h1B.2 (heq ▸ ha1)).elim
          · simp only [if_neg h1B, if_pos h2B] at heq; exact (h2B.2 (heq.symm ▸ ha1)).elim
          · have h1 := ((hcross_B' x₁ h1B).mp hx₁).1
            have h2 := ((hcross_B' x₂ h2B).mp hx₂).1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
            all_goals try rfl
            all_goals first | exact (hb12 h).elim | exact (hb13 h).elim | exact (hb23 h).elim
                            | exact (hb12.symm h).elim | exact (hb13.symm h).elim | exact (hb23.symm h).elim
        · intro y hy
          by_cases hyB : y ∈ S \ A
          · refine ⟨y, ?_, by simp [hyB]⟩
            have hnotAA : ¬ (v ∈ A ∧ y ∈ A) := fun h => hvA h.1
            simp only [mem_setOf_eq, F, if_neg hnotAA, if_pos (And.intro hvB hyB)]
            exact ⟨c, hy, rfl⟩
          · have hMy : M_B.Adj v y := hsuppB v y c hy
            have hya1 : y = a₁ := by
              rcases hMy with ⟨_, hyB', _⟩ | ⟨hva1, _, _⟩ | ⟨rfl, _, _⟩
              · exact (hyB hyB').elim
              · exact (hvA (hva1 ▸ ha1)).elim
              · rfl
            subst y
            have hvin : v ∈ ({b₁, b₂, b₃} : Set V) := by
              rcases hMy with ⟨_, ha1B, _⟩ | ⟨hva1, _, _⟩ | ⟨_, hvin, _⟩
              · exact (ha1B.2 ha1).elim
              · exact (hvA (hva1 ▸ ha1)).elim
              · exact hvin
            have ha1nB : a₁ ∉ S \ A := fun h => h.2 ha1
            have ha2nB : a₂ ∉ S \ A := fun h => h.2 ha2
            have ha3nB : a₃ ∉ S \ A := fun h => h.2 ha3
            rcases hvin with rfl | rfl | rfl
            · exact ⟨a₁, (hcross_B' a₁ ha1nB).mpr ⟨Or.inl ⟨rfl, rfl⟩, ⟨c, hy, rfl⟩⟩, by simp [ha1nB]⟩
            · exact ⟨a₂, (hcross_B' a₂ ha2nB).mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ⟨c, hy, rfl⟩⟩, by simp [ha2nB]⟩
            · exact ⟨a₃, (hcross_B' a₃ ha3nB).mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ⟨c, hy, rfl⟩⟩, by simp [ha3nB]⟩
      have hneB : {x | c ∈ F_B v x}.Nonempty := by
        by_cases hx0B : x₀ ∈ S \ A
        · have hnotAA : ¬ (v ∈ A ∧ x₀ ∈ A) := fun h => hvA h.1
          have hx0' : φB c ∈ φB '' F_B v x₀ := by
            simpa only [mem_setOf_eq, F, if_neg hnotAA, if_pos (And.intro hvB hx0B)] using hx₀
          obtain ⟨c', hc', heq⟩ := hx0'
          exact ⟨x₀, (hφB_inj heq) ▸ hc'⟩
        · have hx0' := (hcross_B' x₀ hx0B).mp hx₀
          obtain ⟨c', hc', heq⟩ := hx0'.2
          exact ⟨a₁, (hφB_inj heq) ▸ hc'⟩
      rw [hcard_eq]
      exact hdegB v c hneB

theorem solve_H3 : OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro V _ S G hB hCol hTriOrCut ih
  -- Step 1: Obtain a nontrivial 3-edge cut A ⊆ S
  have hexCut : ∃ A : Set V, A ⊆ S ∧ 2 ≤ A.ncard ∧ 2 ≤ (S \ A).ncard ∧ (cutEdges G A).ncard = 3 := by
    rcases hTriOrCut with hTri | hCut
    · push_neg at hTri
      obtain ⟨T, hT3, hTadj⟩ := hTri
      exact triangle_imp_cut hB hCol hT3 hTadj
    · exact hCut
  obtain ⟨A, hAsub, hA2, hB2, hcut3⟩ := hexCut
  -- Step 2: The 3 cut edges form a matching {(a₁, b₁), (a₂, b₂), (a₃, b₃)}
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, ha1, ha2, ha3, hb1, hb2, hb3,
    ha12, ha13, ha23, hb12, hb13, hb23, _, _, _, hcutA⟩ :=
    cut3_is_matching hB hAsub hA2 hB2 hcut3
  -- Step 3: Contract opposite shores to get two strictly smaller 3-connected cubic graphs
  obtain ⟨hAlt, hBA, hN_b1⟩ :=
    contract_base hB hAsub ha1 ha2 ha3 hb1 hb2 hb3 ha12 ha13 ha23 hb12 hb13 hb23 hcutA
  have hcutB : cutEdges G (S \ A) = {(b₁, a₁), (b₂, a₂), (b₃, a₃)} := by
    ext ⟨x, y⟩
    have h1 : (x, y) ∈ cutEdges G (S \ A) ↔ (y, x) ∈ cutEdges G A := by
      simp only [cutEdges, mem_setOf_eq, mem_diff]
      exact ⟨fun ⟨⟨_, hxA⟩, hy, hxy⟩ => ⟨by by_contra hyA; exact hy ⟨adj_mem_right hB hxy, hyA⟩, hxA, hxy.symm⟩,
             fun ⟨hyA, hxA, hyx⟩ => ⟨⟨adj_mem_right hB hyx, hxA⟩, fun h => h.2 hyA, hyx.symm⟩⟩
    rw [h1, hcutA]
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have ha1' : a₁ ∈ S \ (S \ A) := by rw [sdiff_sdiff_eq_self hAsub]; exact ha1
  have ha2' : a₂ ∈ S \ (S \ A) := by rw [sdiff_sdiff_eq_self hAsub]; exact ha2
  have ha3' : a₃ ∈ S \ (S \ A) := by rw [sdiff_sdiff_eq_self hAsub]; exact ha3
  obtain ⟨hBlt, hBB, hN_a1⟩ :=
    contract_base hB diff_subset hb1 hb2 hb3 ha1' ha2' ha3' hb12 hb13 hb23 ha12 ha13 ha23 hcutB
  -- Step 4: Obtain cycle double covers on both contracted graphs (either colorable or via IH)
  have hCovA : Cover (contractGraph G A a₁ a₂ a₃ b₁) := by
    by_cases hc : Colorable (A ∪ {b₁}) (contractGraph G A a₁ a₂ a₃ b₁)
    · exact cover_of_colorable hBA hc
    · exact ih (A ∪ {b₁}) (contractGraph G A a₁ a₂ a₃ b₁) hAlt hBA hc
  have hCovB : Cover (contractGraph G (S \ A) b₁ b₂ b₃ a₁) := by
    by_cases hc : Colorable ((S \ A) ∪ {a₁}) (contractGraph G (S \ A) b₁ b₂ b₃ a₁)
    · exact cover_of_colorable hBB hc
    · exact ih ((S \ A) ∪ {a₁}) (contractGraph G (S \ A) b₁ b₂ b₃ a₁) hBlt hBB hc
  -- Step 5: Glue the two cycle double covers along the 3-edge cut
  exact glue_covers hB hAsub ha1 ha2 ha3 hb1 hb2 hb3 ha12 ha13 ha23 hb12 hb13 hb23
    hcutA hN_b1 hN_a1 hCovA hCovB

end

end OMA.P_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1.H3 :=
  OMA.P_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1_H3.solve_H3
