import OMAReductions.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1

namespace OMA.P_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1_H1

open SimpleGraph Set
open scoped Classical

section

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

private def Free (G : SimpleGraph V) : Prop :=
  ∀ T : Set V, ¬ (T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)

private def NoCut (S : Set V) (G : SimpleGraph V) : Prop :=
  ¬ ∃ A : Set V, A ⊆ S ∧ 2 ≤ A.ncard ∧ 2 ≤ (S \ A).ncard ∧
    {e : V × V | e.1 ∈ A ∧ e.2 ∉ A ∧ G.Adj e.1 e.2}.ncard = 3

private def ThreeConn (U : Set V) (M : SimpleGraph V) : Prop :=
  ∀ a b (P : V → Prop),
    (∀ x y, M.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ x ∈ U, ∀ y ∈ U, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)

private def cutEdges (G : SimpleGraph V) (A : Set V) : Set (V × V) :=
  {e : V × V | e.1 ∈ A ∧ e.2 ∉ A ∧ G.Adj e.1 e.2}

private def ebetween (G : SimpleGraph V) (A B : Set V) : Set (V × V) :=
  {e : V × V | e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2}

private lemma not_triangle {G : SimpleGraph V} (hf : Free G) {x y z : V}
    (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj x z) : False := by
  have hxy : x ≠ y := h1.ne
  have hyz : y ≠ z := h2.ne
  have hxz : x ≠ z := h3.ne
  apply hf {x, y, z}
  refine ⟨?_, ?_⟩
  · rw [ncard_insert_of_notMem (by simp [hxy, hxz]),
        ncard_insert_of_notMem (by simp [hyz]), ncard_singleton]
  · intro u hu v hv huv
    simp only [mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact (huv rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm

private lemma adj_mem_right {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {x y : V} (h : G.Adj x y) : y ∈ S :=
  hB.2.1 y x h.symm

private lemma neighborSet_ncard_eq_degree (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1

private lemma even_card_of_cubic {S : Set V} {G : SimpleGraph V} (hB : Base S G) :
    Even S.ncard := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, G.degree v = if v ∈ S then 3 else 0 := by
    intro v
    split_ifs with hv
    · rw [← neighborSet_ncard_eq_degree, hB.2.2.2 v hv]
    · rw [← neighborSet_ncard_eq_degree, ncard_eq_zero]
      ext w
      simp only [mem_neighborSet, mem_empty_iff_false, iff_false]
      exact fun h => hv (hB.2.1 v w h)
  have h1 : ∑ v : V, G.degree v = 3 * S.ncard := by
    simp only [hdeg, Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero,
      add_zero]
    rw [Set.ncard_eq_toFinset_card', mul_comm]
    have hfc : (Finset.univ.filter (fun v => v ∈ S)).card = S.toFinset.card := by
      congr 1; ext v; simp
    omega
  rw [h1] at hsum
  have hev : Even (3 * S.ncard) := ⟨G.edgeFinset.card, by omega⟩
  rw [Nat.even_mul] at hev
  exact hev.resolve_left (by decide)

private lemma ebetween_symm (G : SimpleGraph V) (A B : Set V) :
    (ebetween G A B).ncard = (ebetween G B A).ncard := by
  refine Set.ncard_congr (fun e _ => e.swap) ?_ ?_ ?_
  · rintro ⟨u, v⟩ ⟨hu, hv, hadj⟩
    exact ⟨hv, hu, hadj.symm⟩
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ _ _ h
    simp only [Prod.swap, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨v, u⟩ ⟨hv, hu, hadj⟩
    exact ⟨(u, v), ⟨hu, hv, hadj.symm⟩, rfl⟩

private lemma cutEdges_eq_ebetween {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {A : Set V} (hA : A ⊆ S) :
    cutEdges G A = ebetween G A (S \ A) := by
  ext ⟨u, v⟩
  simp only [cutEdges, ebetween, mem_setOf_eq, mem_diff]
  constructor
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hu, ⟨adj_mem_right hB hadj, hv⟩, hadj⟩
  · rintro ⟨hu, ⟨_, hv⟩, hadj⟩
    exact ⟨hu, hv, hadj⟩

private lemma cutEdges_compl {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {A : Set V} (hA : A ⊆ S) :
    (cutEdges G (S \ A)).ncard = (cutEdges G A).ncard := by
  rw [cutEdges_eq_ebetween hB diff_subset, cutEdges_eq_ebetween hB hA]
  have hss : S \ (S \ A) = A := by
    ext x
    simp only [mem_diff, not_and, not_not]
    exact ⟨fun ⟨hx, h⟩ => h hx, fun hx => ⟨hA hx, fun _ => hx⟩⟩
  rw [hss, ebetween_symm]

private lemma ebetween_singleton_left (G : SimpleGraph V) (u : V) (B : Set V) :
    (ebetween G {u} B).ncard = (G.neighborSet u ∩ B).ncard := by
  refine Set.ncard_congr (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨rfl, hy, hadj⟩
    exact ⟨hadj, hy⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨rfl, _, _⟩ ⟨rfl, _, _⟩ h
    simp only at h
    subst h
    rfl
  · intro y ⟨hadj, hy⟩
    exact ⟨(u, y), ⟨rfl, hy, hadj⟩, rfl⟩

private lemma ebetween_singleton_right (G : SimpleGraph V) (A : Set V) (v : V) :
    (ebetween G A {v}).ncard = (G.neighborSet v ∩ A).ncard := by
  rw [ebetween_symm, ebetween_singleton_left]

private lemma cutEdges_singleton {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {v : V} (hv : v ∈ S) :
    (cutEdges G {v}).ncard = 3 := by
  rw [cutEdges_eq_ebetween hB (singleton_subset_iff.mpr hv), ebetween_singleton_left]
  have hsub : G.neighborSet v ∩ (S \ {v}) = G.neighborSet v := by
    ext w
    simp only [mem_inter_iff, mem_neighborSet, mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
    intro hadj
    exact ⟨adj_mem_right hB hadj, hadj.ne'⟩
  rw [hsub, hB.2.2.2 v hv]

private lemma ebetween_union_left (G : SimpleGraph V) {A₁ A₂ B : Set V}
    (hdisj : Disjoint A₁ A₂) :
    (ebetween G (A₁ ∪ A₂) B).ncard = (ebetween G A₁ B).ncard + (ebetween G A₂ B).ncard := by
  have heq : ebetween G (A₁ ∪ A₂) B = ebetween G A₁ B ∪ ebetween G A₂ B := by
    ext ⟨u, v⟩
    simp only [ebetween, mem_setOf_eq, mem_union]
    tauto
  rw [heq, ncard_union_eq]
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨hu₁, _, _⟩ ⟨hu₂, _, _⟩
  exact Set.disjoint_left.mp hdisj hu₁ hu₂

private lemma ebetween_union_right (G : SimpleGraph V) {A B₁ B₂ : Set V}
    (hdisj : Disjoint B₁ B₂) :
    (ebetween G A (B₁ ∪ B₂)).ncard = (ebetween G A B₁).ncard + (ebetween G A B₂).ncard := by
  rw [ebetween_symm, ebetween_union_left G hdisj, ebetween_symm G B₁ A, ebetween_symm G B₂ A]

private lemma ebetween_le_of_subset (G : SimpleGraph V) {A₁ A₂ B₁ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    (ebetween G A₁ B₁).ncard ≤ (ebetween G A₂ B₂).ncard := by
  refine Set.ncard_le_ncard ?_
  rintro ⟨u, v⟩ ⟨hu, hv, hadj⟩
  exact ⟨hA hu, hB hv, hadj⟩

private lemma ebetween_pos_of_adj (G : SimpleGraph V) {A B : Set V} {u v : V}
    (hu : u ∈ A) (hv : v ∈ B) (hadj : G.Adj u v) :
    1 ≤ (ebetween G A B).ncard := by
  have hmem : (u, v) ∈ ebetween G A B := ⟨hu, hv, hadj⟩
  exact one_le_ncard_of_nonempty ⟨(u, v), hmem⟩

private lemma ebetween_insert_left (G : SimpleGraph V) {u : V} {A B : Set V} (hu : u ∉ A) :
    (ebetween G (insert u A) B).ncard = (G.neighborSet u ∩ B).ncard + (ebetween G A B).ncard := by
  rw [← singleton_union, ebetween_union_left G (disjoint_singleton_left.mpr hu),
      ebetween_singleton_left]

private lemma ebetween_sum_left (G : SimpleGraph V) (A B : Set V) :
    (ebetween G A B).ncard = ∑ u ∈ A.toFinset, (G.neighborSet u ∩ B).ncard := by
  have h : ∀ (F : Finset V), (ebetween G (F : Set V) B).ncard =
      ∑ u ∈ F, (G.neighborSet u ∩ B).ncard := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp [ebetween]
    | @insert u F hu ih =>
      rw [Finset.coe_insert, ebetween_insert_left G (by simpa using hu),
          Finset.sum_insert hu, ih]
  simpa [Set.coe_toFinset] using h A.toFinset

private lemma cutEdges_ge_three_of_nonempty {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) {A : Set V} (hA : A ⊆ S) (hAne : A.Nonempty) (hCne : (S \ A).Nonempty) :
    3 ≤ (cutEdges G A).ncard := by
  by_contra hlt
  push_neg at hlt
  have hle2 : (cutEdges G A).ncard ≤ 2 := by omega
  rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hempty : cutEdges G A = ∅ := (Set.ncard_eq_zero).mp h0
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨y, hy⟩ := hCne
      have hxy : x ≠ y := fun heq => hy.2 (heq ▸ hx)
      have hstep := hB.2.2.1 x x (fun z => z ∈ A) (by
        intro u v huv _ _ _ _
        constructor
        · intro hu
          by_contra hv
          have : (u, v) ∈ cutEdges G A := ⟨hu, hv, huv⟩
          rw [hempty] at this
          exact this
        · intro hv
          by_contra hu
          have : (v, u) ∈ cutEdges G A := ⟨hv, hu, huv.symm⟩
          rw [hempty] at this
          exact this)
      have hA2 : 2 ≤ A.ncard ∨ A.ncard = 1 := by
        have := one_le_ncard_of_nonempty ⟨x, hx⟩; omega
      rcases hA2 with hA2 | hA1
      · obtain ⟨x', hx', hxx'⟩ : ∃ x' ∈ A, x' ≠ x := by
          by_contra hall
          push_neg at hall
          have hsub : A ⊆ {x} := fun z hz => mem_singleton_iff.mpr (hall z hz)
          have := Set.ncard_le_ncard hsub
          rw [ncard_singleton] at this
          omega
        have := hstep x' (hA hx') y hy.1 hxx' hxx' hxy.symm hxy.symm
        exact hy.2 (this.mp hx')
      · rw [Set.ncard_eq_one] at hA1
        obtain ⟨u, rfl⟩ := hA1
        have := cutEdges_singleton hB (hA (mem_singleton u))
        omega
    · rw [Set.ncard_eq_one] at h1
      obtain ⟨⟨u, v⟩, huv⟩ := h1
      have hmem : (u, v) ∈ cutEdges G A := huv ▸ mem_singleton (u, v)
      have huA : u ∈ A := hmem.1
      have hvA : v ∉ A := hmem.2.1
      have hA1 : A.ncard = 1 ∨ 2 ≤ A.ncard := by
        have := one_le_ncard_of_nonempty hAne; omega
      rcases hA1 with hA1 | hA2
      · rw [Set.ncard_eq_one] at hA1
        obtain ⟨w, rfl⟩ := hA1
        have := cutEdges_singleton hB (hA (mem_singleton w))
        omega
      · have hC1 : (S \ A).ncard = 1 ∨ 2 ≤ (S \ A).ncard := by
          have := one_le_ncard_of_nonempty hCne; omega
        rcases hC1 with hC1 | hC2
        · rw [Set.ncard_eq_one] at hC1
          obtain ⟨w, hw⟩ := hC1
          have hc := cutEdges_compl hB hA
          rw [hw, cutEdges_singleton hB (diff_subset (hw ▸ mem_singleton w))] at hc
          omega
        · obtain ⟨x, hxA, hxu⟩ : ∃ x ∈ A, x ≠ u := by
            by_contra hall
            push_neg at hall
            have := Set.ncard_le_ncard (show A ⊆ {u} from fun z hz => hall z hz)
            rw [ncard_singleton] at this; omega
          obtain ⟨y, hyC, hyv⟩ : ∃ y ∈ S \ A, y ≠ v := by
            by_contra hall
            push_neg at hall
            have := Set.ncard_le_ncard (show S \ A ⊆ {v} from fun z hz => hall z hz)
            rw [ncard_singleton] at this; omega
          have hstep := hB.2.2.1 u v (fun z => z ∈ A) (by
            intro a b hab hau hav hbu hbv
            constructor
            · intro ha
              by_contra hb
              have hmem' : (a, b) ∈ cutEdges G A := ⟨ha, hb, hab⟩
              rw [huv, mem_singleton_iff, Prod.mk.injEq] at hmem'
              exact hau hmem'.1
            · intro hb
              by_contra ha
              have hmem' : (b, a) ∈ cutEdges G A := ⟨hb, ha, hab.symm⟩
              rw [huv, mem_singleton_iff, Prod.mk.injEq] at hmem'
              exact hbu hmem'.1)
          have hxv : x ≠ v := fun h => hvA (h ▸ hxA)
          have hyu : y ≠ u := fun h => hyC.2 (h ▸ huA)
          exact hyC.2 ((hstep x (hA hxA) y hyC.1 hxu hxv hyu hyv).mp hxA)
  · rw [Set.ncard_eq_two] at h2
    obtain ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩, hne, heq⟩ := h2
    have hmem1 : (u₁, v₁) ∈ cutEdges G A := heq ▸ mem_insert _ _
    have hmem2 : (u₂, v₂) ∈ cutEdges G A := heq ▸ mem_insert_of_mem _ (mem_singleton _)
    by_cases hsub : A ⊆ {u₁, u₂}
    · have hAcard : A.ncard ≤ 2 :=
        (Set.ncard_le_ncard hsub).trans (by
          by_cases hu : u₁ = u₂
          · subst hu; simp
          · rw [ncard_pair hu])
      rcases Nat.le_succ_iff.mp hAcard with hA1 | hA2
      · have hAeq1 : A.ncard = 1 := by
          have := one_le_ncard_of_nonempty hAne; omega
        rw [Set.ncard_eq_one] at hAeq1
        obtain ⟨w, rfl⟩ := hAeq1
        have := cutEdges_singleton hB (hA (mem_singleton w))
        omega
      · have hu12 : u₁ ≠ u₂ := by
          rintro rfl
          have := Set.ncard_le_ncard hsub
          rw [pair_eq_singleton, ncard_singleton] at this; omega
        have hAeq : A = {u₁, u₂} := by
          apply Set.eq_of_subset_of_ncard_le hsub
          rw [ncard_pair hu12, hA2]
        have hcut : (cutEdges G A).ncard =
            (G.neighborSet u₁ ∩ (S \ A)).ncard + (G.neighborSet u₂ ∩ (S \ A)).ncard := by
          rw [cutEdges_eq_ebetween hB hA, hAeq, ebetween_insert_left G (by simpa using hu12),
              ebetween_singleton_left]
        have hge2 : ∀ u ∈ A, 2 ≤ (G.neighborSet u ∩ (S \ A)).ncard := by
          intro u hu
          have h1 : G.neighborSet u = (G.neighborSet u ∩ A) ∪ (G.neighborSet u ∩ (S \ A)) := by
            ext w
            simp only [mem_union, mem_inter_iff, mem_diff, mem_neighborSet]
            exact ⟨fun h => by by_cases hw : w ∈ A <;> [exact Or.inl ⟨h, hw⟩; exact Or.inr ⟨h, adj_mem_right hB h, hw⟩],
                   fun h => h.elim And.left And.left⟩
          have hdisj : Disjoint (G.neighborSet u ∩ A) (G.neighborSet u ∩ (S \ A)) := by
            rw [Set.disjoint_left]
            rintro w ⟨_, hwA⟩ ⟨_, _, hwnA⟩
            exact hwnA hwA
          have h3 : (G.neighborSet u).ncard = 3 := hB.2.2.2 u (hA hu)
          rw [h1, ncard_union_eq hdisj] at h3
          have hle1 : (G.neighborSet u ∩ A).ncard ≤ 1 := by
            rw [hAeq] at hu ⊢
            rcases hu with rfl | rfl
            · refine (Set.ncard_le_ncard (t := {u₂}) ?_).trans (by simp)
              intro w ⟨hadj, hw⟩
              rcases hw with rfl | rfl
              · exact (G.ne_of_adj hadj rfl).elim
              · exact mem_singleton _
            · refine (Set.ncard_le_ncard (t := {u₁}) ?_).trans (by simp)
              intro w ⟨hadj, hw⟩
              rcases hw with rfl | rfl
              · exact mem_singleton _
              · exact (G.ne_of_adj hadj rfl).elim
          omega
        have := hge2 u₁ hmem1.1
        have := hge2 u₂ hmem2.1
        omega
    · obtain ⟨x, hxA, hxnot⟩ := Set.not_subset.mp hsub
      have hxu1 : x ≠ u₁ := fun h => hxnot (h ▸ mem_insert _ _)
      have hxu2 : x ≠ u₂ := fun h => hxnot (h ▸ mem_insert_of_mem _ (mem_singleton _))
      obtain ⟨y, hyC⟩ := hCne
      have hyu1 : y ≠ u₁ := fun h => hyC.2 (h ▸ hmem1.1)
      have hyu2 : y ≠ u₂ := fun h => hyC.2 (h ▸ hmem2.1)
      have hstep := hB.2.2.1 u₁ u₂ (fun z => z ∈ A) (by
        intro a b hab hau1 hau2 hbu1 hbu2
        constructor
        · intro ha
          by_contra hb
          have hmem' : (a, b) ∈ cutEdges G A := ⟨ha, hb, hab⟩
          rw [heq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hau1 rfl
          · exact hau2 rfl
        · intro hb
          by_contra ha
          have hmem' : (b, a) ∈ cutEdges G A := ⟨hb, ha, hab.symm⟩
          rw [heq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hbu1 rfl
          · exact hbu2 rfl)
      exact hyC.2 ((hstep x (hA hxA) y hyC.1 hxu1 hxu2 hyu1 hyu2).mp hxA)

private lemma cutEdges_ge_four {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hNC : NoCut S G) {A : Set V} (hA : A ⊆ S)
    (hA2 : 2 ≤ A.ncard) (hC2 : 2 ≤ (S \ A).ncard) :
    4 ≤ (cutEdges G A).ncard := by
  have h3 := cutEdges_ge_three_of_nonempty hB hA
    (Set.nonempty_of_ncard_ne_zero (by omega))
    (Set.nonempty_of_ncard_ne_zero (by omega))
  have hne3 : (cutEdges G A).ncard ≠ 3 := fun h => hNC ⟨A, hA, hA2, hC2, h⟩
  omega

-- 3-edge-colorability of K_{3,3}
private lemma colorable_K33 {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {a b c d w z : V}
    (hS : S = {a, b, c, d, w, z})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (haw : a ≠ w) (haz : a ≠ z)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbw : b ≠ w) (hbz : b ≠ z)
    (hcd : c ≠ d) (hcw : c ≠ w) (hcz : c ≠ z)
    (hdw : d ≠ w) (hdz : d ≠ z) (hwz : w ≠ z)
    (hGa : G.neighborSet a = {b, d, w})
    (hGc : G.neighborSet c = {b, d, w})
    (hGz : G.neighborSet z = {b, d, w})
    (hGb : G.neighborSet b = {a, c, z})
    (hGd : G.neighborSet d = {a, c, z})
    (hGw : G.neighborSet w = {a, c, z}) :
    Colorable S G := by
  let idx : V → Fin 3 := fun v =>
    if v = a ∨ v = b then 0 else if v = c ∨ v = d then 1 else 2
  refine ⟨fun u v => idx u + idx v, fun u v => add_comm _ _, ?_⟩
  have hidx_a : idx a = 0 := by simp [idx]
  have hidx_b : idx b = 0 := by simp [idx]
  have hidx_c : idx c = 1 := by simp [idx, hac.symm, hbc.symm]
  have hidx_d : idx d = 1 := by simp [idx, had.symm, hbd.symm]
  have hidx_w : idx w = 2 := by simp [idx, haw.symm, hbw.symm, hcw.symm, hdw.symm]
  have hidx_z : idx z = 2 := by simp [idx, haz.symm, hbz.symm, hcz.symm, hdz.symm]
  intro v hv
  rw [hS] at hv
  have hbij : ∀ (u₀ : Fin 3) (x y t : V),
      idx x = 0 → idx y = 1 → idx t = 2 →
      BijOn (fun q => u₀ + idx q) ({x, y, t} : Set V) univ := by
    intro u₀ x y t hx hy ht
    refine ⟨mapsTo_univ _ _, ?_, ?_⟩
    · intro p hp q hq heq
      simp only [mem_insert_iff, mem_singleton_iff] at hp hq
      have heq' : idx p = idx q := add_left_cancel heq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp [hx, hy, ht] at heq'
    · intro k _
      fin_cases u₀ <;> fin_cases k
      · exact ⟨x, by simp, by simp [hx]⟩
      · exact ⟨y, by simp, by simp [hy]⟩
      · exact ⟨t, by simp, by simp [ht]⟩
      · exact ⟨t, by simp, by simp [ht]⟩
      · exact ⟨x, by simp, by simp [hx]⟩
      · exact ⟨y, by simp, by simp [hy]⟩
      · exact ⟨y, by simp, by simp [hy]⟩
      · exact ⟨t, by simp, by simp [ht]⟩
      · exact ⟨x, by simp, by simp [hx]⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hGa]; simpa only [hidx_a] using hbij 0 b d w hidx_b hidx_d hidx_w
  · rw [hGb]; simpa only [hidx_b] using hbij 0 a c z hidx_a hidx_c hidx_z
  · rw [hGc]; simpa only [hidx_c] using hbij 1 b d w hidx_b hidx_d hidx_w
  · rw [hGd]; simpa only [hidx_d] using hbij 1 a c z hidx_a hidx_c hidx_z
  · rw [hGw]; simpa only [hidx_w] using hbij 2 a c z hidx_a hidx_c hidx_z
  · rw [hGz]; simpa only [hidx_z] using hbij 2 b d w hidx_b hidx_d hidx_w

-- 3-edge-colorability of the 3-cube Q_3
private def cubeCol : Fin 8 → Fin 8 → Fin 3 := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
     (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) then 0
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨
          (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨ (i = 7 ∧ j = 4) ∨ (i = 4 ∧ j = 7) then 1
  else 2

private lemma cubeCol_symm (i j : Fin 8) : cubeCol i j = cubeCol j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma colorable_Q3 {S : Set V} {G : SimpleGraph V}
    {a b c d a' b' c' d' : V}
    (hS : S = {a, b, c, d, a', b', c', d'})
    (hGa : G.neighborSet a = {b, d, a'})
    (hGb : G.neighborSet b = {a, c, b'})
    (hGc : G.neighborSet c = {b, d, c'})
    (hGd : G.neighborSet d = {a, c, d'})
    (hGa' : G.neighborSet a' = {b', d', a})
    (hGb' : G.neighborSet b' = {a', c', b})
    (hGc' : G.neighborSet c' = {b', d', c})
    (hGd' : G.neighborSet d' = {a', c', d})
    (hnd : [a, b, c, d, a', b', c', d'].Nodup) :
    Colorable S G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
    ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
    ⟨hcd, hca', hcb', hcc', hcd'⟩,
    ⟨hda', hdb', hdc', hdd'⟩,
    ⟨ha'b', ha'c', ha'd'⟩,
    ⟨hb'c', hb'd'⟩,
    hc'd'⟩
  let idx : V → Fin 8 := fun v =>
    if v = a then 0 else if v = b then 1 else if v = c then 2 else if v = d then 3
    else if v = a' then 4 else if v = b' then 5 else if v = c' then 6 else 7
  have hi0 : idx a = 0 := by simp [idx]
  have hi1 : idx b = 1 := by simp [idx, hab.symm]
  have hi2 : idx c = 2 := by simp [idx, hac.symm, hbc.symm]
  have hi3 : idx d = 3 := by simp [idx, had.symm, hbd.symm, hcd.symm]
  have hi4 : idx a' = 4 := by simp [idx, haa'.symm, hba'.symm, hca'.symm, hda'.symm]
  have hi5 : idx b' = 5 := by simp [idx, hab'.symm, hbb'.symm, hcb'.symm, hdb'.symm, ha'b'.symm]
  have hi6 : idx c' = 6 := by simp [idx, hac'.symm, hbc'.symm, hcc'.symm, hdc'.symm, ha'c'.symm, hb'c'.symm]
  have hi7 : idx d' = 7 := by simp [idx, had'.symm, hbd'.symm, hcd'.symm, hdd'.symm, ha'd'.symm, hb'd'.symm, hc'd'.symm]
  refine ⟨fun u v => cubeCol (idx u) (idx v), fun u v => cubeCol_symm _ _, ?_⟩
  have hbij3 : ∀ (u x y z : V),
      cubeCol (idx u) (idx x) = 0 → cubeCol (idx u) (idx y) = 1 → cubeCol (idx u) (idx z) = 2 →
      BijOn (fun w => cubeCol (idx u) (idx w)) ({x, y, z} : Set V) univ := by
    intro u x y z hx hy hz
    refine ⟨mapsTo_univ _ _, ?_, ?_⟩
    · intro p hp q hq heq
      simp only [mem_insert_iff, mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals try rfl
      all_goals simp [hx, hy, hz] at heq
    · intro k _
      fin_cases k
      · exact ⟨x, by simp, hx⟩
      · exact ⟨y, by simp, hy⟩
      · exact ⟨z, by simp, hz⟩
  intro v hv
  rw [hS] at hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv
  · rw [hv, hGa]; exact hbij3 a b d a' (by rw [hi0, hi1]; decide) (by rw [hi0, hi3]; decide) (by rw [hi0, hi4]; decide)
  · rw [hv, hGb]; exact hbij3 b a c b' (by rw [hi1, hi0]; decide) (by rw [hi1, hi2]; decide) (by rw [hi1, hi5]; decide)
  · rw [hv, show G.neighborSet c = {d, b, c'} from by rw [hGc]; ext u; constructor <;> rintro (rfl | rfl | rfl) <;> simp]
    exact hbij3 c d b c' (by rw [hi2, hi3]; decide) (by rw [hi2, hi1]; decide) (by rw [hi2, hi6]; decide)
  · rw [hv, show G.neighborSet d = {c, a, d'} from by rw [hGd]; ext u; constructor <;> rintro (rfl | rfl | rfl) <;> simp]
    exact hbij3 d c a d' (by rw [hi3, hi2]; decide) (by rw [hi3, hi0]; decide) (by rw [hi3, hi7]; decide)
  · rw [hv, hGa']; exact hbij3 a' b' d' a (by rw [hi4, hi5]; decide) (by rw [hi4, hi7]; decide) (by rw [hi4, hi0]; decide)
  · rw [hv, hGb']; exact hbij3 b' a' c' b (by rw [hi5, hi4]; decide) (by rw [hi5, hi6]; decide) (by rw [hi5, hi1]; decide)
  · rw [hv, show G.neighborSet c' = {d', b', c} from by rw [hGc']; ext u; constructor <;> rintro (rfl | rfl | rfl) <;> simp]
    exact hbij3 c' d' b' c (by rw [hi6, hi7]; decide) (by rw [hi6, hi5]; decide) (by rw [hi6, hi2]; decide)
  · rw [hv, show G.neighborSet d' = {c', a', d} from by rw [hGd']; ext u; constructor <;> rintro (rfl | rfl | rfl) <;> simp]
    exact hbij3 d' c' a' d (by rw [hi7, hi6]; decide) (by rw [hi7, hi4]; decide) (by rw [hi7, hi3]; decide)

-- Unique third neighbor of a vertex of degree 3 given two distinct neighbors
private lemma exists_third_neighbor {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {u x y : V} (hu : u ∈ S) (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ G.neighborSet u = {x, y, z} := by
  have hsub : ({x, y} : Set V) ⊆ G.neighborSet u := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hux
    · exact huy
  have hcard : (G.neighborSet u \ {x, y}).ncard = 1 := by
    have h1 := Set.ncard_diff hsub
    rw [hB.2.2.2 u hu, ncard_pair hxy] at h1
    omega
  rw [Set.ncard_eq_one] at hcard
  obtain ⟨z, hz⟩ := hcard
  have hzmem : z ∈ G.neighborSet u \ {x, y} := hz ▸ mem_singleton z
  have hzx : z ≠ x := fun h => hzmem.2 (h ▸ mem_insert _ _)
  have hzy : z ≠ y := fun h => hzmem.2 (h ▸ mem_insert_of_mem _ (mem_singleton _))
  refine ⟨z, hzx, hzy, ?_⟩
  ext w
  constructor
  · intro hw
    by_cases hwx : w = x
    · exact hwx ▸ mem_insert _ _
    · by_cases hwy : w = y
      · exact hwy ▸ mem_insert_of_mem _ (mem_insert _ _)
      · have : w ∈ G.neighborSet u \ {x, y} := ⟨hw, by simp [hwx, hwy]⟩
        rw [hz, mem_singleton_iff] at this
        exact this ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
  · intro hw
    rcases hw with rfl | rfl | rfl
    · exact hux
    · exact huy
    · exact hzmem.1

-- Four distinct vertices of a 4-cycle and their unique outside neighbors
private structure SqData (S : Set V) (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  d : V
  a' : V
  b' : V
  c' : V
  d' : V
  hab : G.Adj a b
  hbc : G.Adj b c
  hcd : G.Adj c d
  hda : G.Adj d a
  hGa : G.neighborSet a = {b, d, a'}
  hGb : G.neighborSet b = {a, c, b'}
  hGc : G.neighborSet c = {b, d, c'}
  hGd : G.neighborSet d = {a, c, d'}
  hnd : [a, b, c, d, a', b', c', d'].Nodup

private def sqData_rot {S : Set V} {G : SimpleGraph V} (D : SqData S G) :
    SqData S G :=
  { a := D.b, b := D.c, c := D.d, d := D.a
    a' := D.b', b' := D.c', c' := D.d', d' := D.a'
    hab := D.hbc, hbc := D.hcd, hcd := D.hda, hda := D.hab
    hGa := by rw [D.hGb]; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    hGb := D.hGc
    hGc := by rw [D.hGd]; ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    hGd := D.hGa
    hnd := by
      have hnd := D.hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
      rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
        ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
        ⟨hcd, hca', hcb', hcc', hcd'⟩,
        ⟨hda', hdb', hdc', hdd'⟩,
        ⟨ha'b', ha'c', ha'd'⟩,
        ⟨hb'c', hb'd'⟩,
        hc'd'⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hbc, hbd, hab.symm, hbb', hbc', hbd', hba'⟩,
        ⟨hcd, hac.symm, hcb', hcc', hcd', hca'⟩,
        ⟨had.symm, hdb', hdc', hdd', hda'⟩,
        ⟨hab', hac', had', haa'⟩,
        ⟨hb'c', hb'd', ha'b'.symm⟩,
        ⟨hc'd', ha'c'.symm⟩,
        ha'd'.symm⟩ }

private lemma neighborSet_eq_triple_of_subset {S : Set V} {G : SimpleGraph V} (hB : Base S G)
    {u x y z : V} (hu : u ∈ S) (hux : G.Adj u x) (huy : G.Adj u y) (huz : G.Adj u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.neighborSet u = {x, y, z} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
  · intro w hw
    rcases hw with rfl | rfl | rfl
    · exact hux
    · exact huy
    · exact huz
  · rw [hB.2.2.2 u hu, ncard_insert_of_notMem (by simp [hxy, hxz]),
        ncard_insert_of_notMem (by simp [hyz]), ncard_singleton]

private lemma exists_sqData {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hCol : ¬ Colorable S G) (hF : Free G) (hNC : NoCut S G)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    Nonempty (SqData S G) := by
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_da : d ≠ a := hda.ne
  have haS : a ∈ S := hB.2.1 a b hab
  have hbS : b ∈ S := hB.2.1 b c hbc
  have hcS : c ∈ S := hB.2.1 c d hcd
  have hdS : d ∈ S := hB.2.1 d a hda
  obtain ⟨a', ha'b, ha'd, hGa⟩ := exists_third_neighbor hB haS hab hda.symm hbd
  obtain ⟨b', hb'a, hb'c, hGb⟩ := exists_third_neighbor hB hbS hab.symm hbc hac
  obtain ⟨c', hc'b, hc'd, hGc⟩ := exists_third_neighbor hB hcS hbc.symm hcd hbd
  obtain ⟨d', hd'a, hd'c, hGd⟩ := exists_third_neighbor hB hdS hda hcd.symm hac
  have haa' : G.Adj a a' := by
    have : a' ∈ G.neighborSet a := by rw [hGa]; simp
    exact this
  have hbb' : G.Adj b b' := by
    have : b' ∈ G.neighborSet b := by rw [hGb]; simp
    exact this
  have hcc' : G.Adj c c' := by
    have : c' ∈ G.neighborSet c := by rw [hGc]; simp
    exact this
  have hdd' : G.Adj d d' := by
    have : d' ∈ G.neighborSet d := by rw [hGd]; simp
    exact this
  have hna'a : a' ≠ a := haa'.ne'
  have hnb'b : b' ≠ b := hbb'.ne'
  have hnc'c : c' ≠ c := hcc'.ne'
  have hnd'd : d' ≠ d := hdd'.ne'
  have hna'c : a' ≠ c := fun h => not_triangle hF hab hbc (h ▸ haa')
  have hnb'd : b' ≠ d := fun h => not_triangle hF hbc hcd (h ▸ hbb')
  have hnc'a : c' ≠ a := fun h => not_triangle hF hcd hda (h ▸ hcc')
  have hnd'b : d' ≠ b := fun h => not_triangle hF hda hab (h ▸ hdd')
  have ha'b' : a' ≠ b' := fun h => not_triangle hF hab (h ▸ hbb') haa'
  have hb'c' : b' ≠ c' := fun h => not_triangle hF hbc (h ▸ hcc') hbb'
  have hc'd' : c' ≠ d' := fun h => not_triangle hF hcd (h ▸ hdd') hcc'
  have hd'a' : d' ≠ a' := fun h => not_triangle hF hda (h ▸ haa') hdd'
  have opp_ne : ∀ (a₁ b₁ c₁ d₁ a₁' b₁' c₁' d₁' : V),
      G.Adj a₁ b₁ → G.Adj b₁ c₁ → G.Adj c₁ d₁ → G.Adj d₁ a₁ →
      G.neighborSet a₁ = {b₁, d₁, a₁'} →
      G.neighborSet b₁ = {a₁, c₁, b₁'} →
      G.neighborSet c₁ = {b₁, d₁, c₁'} →
      G.neighborSet d₁ = {a₁, c₁, d₁'} →
      a₁ ≠ c₁ → b₁ ≠ d₁ →
      a₁' ≠ a₁ → a₁' ≠ b₁ → a₁' ≠ c₁ → a₁' ≠ d₁ →
      b₁' ≠ a₁' → d₁' ≠ a₁' →
      a₁' ≠ c₁' := by
    intro a₁ b₁ c₁ d₁ a₁' b₁' c₁' d₁' h1 h2 h3 h4 hN1 hN2 hN3 hN4
      h13 h24 ha1a ha1b ha1c ha1d hb1a' hd1a' heq
    subst heq
    set A : Set V := {a₁, b₁, c₁, d₁, a₁'}
    have hAsub : A ⊆ S := by
      intro x hx
      simp only [A, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hx | hx | hx | hx | hx <;> rw [hx]
      · exact hB.2.1 _ _ h1
      · exact hB.2.1 _ _ h2
      · exact hB.2.1 _ _ h3
      · exact hB.2.1 _ _ h4
      · exact adj_mem_right hB (show G.Adj a₁ a₁' from by rw [← mem_neighborSet, hN1]; simp)
    have hAcard : A.ncard = 5 := by
      have h12 : a₁ ≠ b₁ := h1.ne
      have h23 : b₁ ≠ c₁ := h2.ne
      have h34 : c₁ ≠ d₁ := h3.ne
      have h41 : d₁ ≠ a₁ := h4.ne
      simp only [A]
      rw [ncard_insert_of_notMem (by simp [h12, h13, h41.symm, ha1a.symm]),
          ncard_insert_of_notMem (by simp [h23, h24, ha1b.symm]),
          ncard_insert_of_notMem (by simp [h34, ha1c.symm]),
          ncard_insert_of_notMem (by simp [ha1d.symm]),
          ncard_singleton]
    have hcut_le3 : (cutEdges G A).ncard ≤ 3 := by
      rw [cutEdges_eq_ebetween hB hAsub, ebetween_sum_left]
      rw [Finset.sum_congr (s₂ := ({a₁, b₁, c₁, d₁, a₁'} : Finset V)) (by ext x; simp [A]) (fun _ _ => rfl)]
      have h12 : a₁ ≠ b₁ := h1.ne
      have h23 : b₁ ≠ c₁ := h2.ne
      have h34 : c₁ ≠ d₁ := h3.ne
      have h41 : d₁ ≠ a₁ := h4.ne
      rw [Finset.sum_insert (by simp [h12, h13, h41.symm, ha1a.symm]),
          Finset.sum_insert (by simp [h23, h24, ha1b.symm]),
          Finset.sum_insert (by simp [h34, ha1c.symm]),
          Finset.sum_insert (by simp [ha1d.symm]),
          Finset.sum_singleton]
      have ha0 : (G.neighborSet a₁ ∩ (S \ A)).ncard = 0 := by
        rw [ncard_eq_zero, hN1]; ext x
        simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl | rfl, _, h⟩ <;> exact h (by simp [A])
      have hc0 : (G.neighborSet c₁ ∩ (S \ A)).ncard = 0 := by
        rw [ncard_eq_zero, hN3]; ext x
        simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl | rfl, _, h⟩ <;> exact h (by simp [A])
      have hb1 : (G.neighborSet b₁ ∩ (S \ A)).ncard ≤ 1 := by
        rw [hN2]
        refine (Set.ncard_le_ncard (t := {b₁'}) ?_).trans (by simp)
        intro x ⟨hx, _, hxnA⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hxnA (by simp [A])).elim
        · exact (hxnA (by simp [A])).elim
        · exact mem_singleton _
      have hd1 : (G.neighborSet d₁ ∩ (S \ A)).ncard ≤ 1 := by
        rw [hN4]
        refine (Set.ncard_le_ncard (t := {d₁'}) ?_).trans (by simp)
        intro x ⟨hx, _, hxnA⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hxnA (by simp [A])).elim
        · exact (hxnA (by simp [A])).elim
        · exact mem_singleton _
      have ha'1 : (G.neighborSet a₁' ∩ (S \ A)).ncard ≤ 1 := by
        have hsub' : ({a₁, c₁} : Set V) ⊆ G.neighborSet a₁' := by
          intro x hx
          rcases hx with hx | hx <;> rw [hx]
          · exact (show G.Adj a₁ a₁' from by rw [← mem_neighborSet, hN1]; simp).symm
          · exact (show G.Adj c₁ a₁' from by rw [← mem_neighborSet, hN3]; simp).symm
        have hsub2 : G.neighborSet a₁' ∩ (S \ A) ⊆ G.neighborSet a₁' \ {a₁, c₁} := by
          intro x ⟨hx, _, hxnA⟩
          refine ⟨hx, ?_⟩
          simp only [mem_insert_iff, mem_singleton_iff, not_or]
          exact ⟨fun h => hxnA (h ▸ by simp [A]), fun h => hxnA (h ▸ by simp [A])⟩
        have hle := Set.ncard_le_ncard hsub2
        rw [Set.ncard_diff hsub', hB.2.2.2 a₁' (hAsub (by simp [A])), ncard_pair h13] at hle
        omega
      omega
    have hCcard : (S \ A).ncard < 2 := by
      by_contra hge
      push_neg at hge
      have := cutEdges_ge_four hB hNC hAsub (by omega) hge
      omega
    have hSsum : S.ncard = A.ncard + (S \ A).ncard := by
      have := Set.ncard_diff_add_ncard_of_subset hAsub
      omega
    have hev := even_card_of_cubic hB
    have hCeq1 : (S \ A).ncard = 1 := by
      obtain ⟨k, hk⟩ := hev
      omega
    rw [Set.ncard_eq_one] at hCeq1
    obtain ⟨z, hz⟩ := hCeq1
    have hzS : z ∈ S := diff_subset (hz ▸ mem_singleton z)
    have hznA : z ∉ A := (hz ▸ mem_singleton z : z ∈ S \ A).2
    have hSeq : S = {a₁, b₁, c₁, d₁, a₁', z} := by
      have : S = A ∪ (S \ A) := (union_diff_cancel hAsub).symm
      rw [this, hz]
      ext x; simp only [A, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
    have hzb : G.Adj z b₁ := by
      have hnb : b₁' ∈ S \ A := by
        refine ⟨adj_mem_right hB (show G.Adj b₁ b₁' from by rw [← mem_neighborSet, hN2]; simp), ?_⟩
        simp only [A, mem_insert_iff, mem_singleton_iff, not_or]
        have hb'1 : G.Adj b₁ b₁' := by rw [← mem_neighborSet, hN2]; simp
        refine ⟨?_, hb'1.ne', ?_, fun h => not_triangle hF h2 h3 (h ▸ hb'1), hb1a'⟩
        · intro heq
          have : (G.neighborSet b₁).ncard ≤ 2 := by
            rw [hN2, heq]
            have : ({a₁, c₁, a₁} : Set V) = {a₁, c₁} := by
              ext x; constructor
              · rintro (rfl | rfl | rfl) <;> simp
              · rintro (rfl | rfl) <;> simp
            rw [this]; exact (ncard_pair h13).le
          have := hB.2.2.2 b₁ (hB.2.1 _ _ h2); omega
        · intro heq
          have : (G.neighborSet b₁).ncard ≤ 2 := by
            rw [hN2, heq]
            have : ({a₁, c₁, c₁} : Set V) = {a₁, c₁} := by
              ext x; constructor
              · rintro (rfl | rfl | rfl) <;> simp
              · rintro (rfl | rfl) <;> simp
            rw [this]; exact (ncard_pair h13).le
          have := hB.2.2.2 b₁ (hB.2.1 _ _ h2); omega
      rw [hz, mem_singleton_iff] at hnb
      rw [← hnb]
      exact (show G.Adj b₁ b₁' from by rw [← mem_neighborSet, hN2]; simp).symm
    have hzd : G.Adj z d₁ := by
      have hnd' : d₁' ∈ S \ A := by
        refine ⟨adj_mem_right hB (show G.Adj d₁ d₁' from by rw [← mem_neighborSet, hN4]; simp), ?_⟩
        simp only [A, mem_insert_iff, mem_singleton_iff, not_or]
        have hd'1 : G.Adj d₁ d₁' := by rw [← mem_neighborSet, hN4]; simp
        exact ⟨fun h => by
                 have := hN4
                 have hne : d₁' ≠ a₁ := by
                   intro heq
                   have : (G.neighborSet d₁).ncard ≤ 2 := by
                     rw [hN4, heq]
                     have : ({a₁, c₁, a₁} : Set V) = {a₁, c₁} := by
                       ext x; constructor
                       · rintro (rfl | rfl | rfl) <;> simp
                       · rintro (rfl | rfl) <;> simp
                     rw [this]; exact (ncard_pair h13).le
                   have := hB.2.2.2 d₁ (hB.2.1 _ _ h4)
                   omega
                 exact hne h,
               fun h => not_triangle hF h4 h1 (h ▸ hd'1),
               fun h => by
                 have hne : d₁' ≠ c₁ := by
                   intro heq
                   have : (G.neighborSet d₁).ncard ≤ 2 := by
                     rw [hN4, heq]
                     have : ({a₁, c₁, c₁} : Set V) = {a₁, c₁} := by
                       ext x; constructor
                       · rintro (rfl | rfl | rfl) <;> simp
                       · rintro (rfl | rfl) <;> simp
                     rw [this]; exact (ncard_pair h13).le
                   have := hB.2.2.2 d₁ (hB.2.1 _ _ h4)
                   omega
                 exact hne h,
               hd'1.ne', hd1a'⟩
      rw [hz, mem_singleton_iff] at hnd'
      rw [← hnd']
      exact (show G.Adj d₁ d₁' from by rw [← mem_neighborSet, hN4]; simp).symm
    have hza' : G.Adj z a₁' := by
      have hsub' : ({a₁, c₁} : Set V) ⊆ G.neighborSet a₁' := by
        intro x hx
        rcases hx with hx | hx <;> rw [hx]
        · exact (show G.Adj a₁ a₁' from by rw [← mem_neighborSet, hN1]; simp).symm
        · exact (show G.Adj c₁ a₁' from by rw [← mem_neighborSet, hN3]; simp).symm
      obtain ⟨w, hwa, hwc, hNw⟩ := exists_third_neighbor hB (hAsub (by simp [A]))
        (hsub' (mem_insert _ _)) (hsub' (mem_insert_of_mem _ (mem_singleton _))) h13
      have hwS : w ∈ S \ A := by
        refine ⟨adj_mem_right hB (show G.Adj a₁' w from by rw [← mem_neighborSet, hNw]; simp), ?_⟩
        simp only [A, mem_insert_iff, mem_singleton_iff, not_or]
        have ha'w : G.Adj a₁' w := by rw [← mem_neighborSet, hNw]; simp
        exact ⟨hwa,
               fun h => not_triangle hF h1 (h ▸ ha'w.symm) (show G.Adj a₁ a₁' from by rw [← mem_neighborSet, hN1]; simp),
               hwc,
               fun h => not_triangle hF h4.symm (h ▸ ha'w.symm) (show G.Adj a₁ a₁' from by rw [← mem_neighborSet, hN1]; simp),
               ha'w.ne'⟩
      rw [hz, mem_singleton_iff] at hwS
      rw [← hwS]
      exact (show G.Adj a₁' w from by rw [← mem_neighborSet, hNw]; simp).symm
    have hNz : G.neighborSet z = {b₁, d₁, a₁'} :=
      neighborSet_eq_triple_of_subset hB hzS hzb hzd hza' h24 ha1b.symm ha1d.symm
    have hNb' : G.neighborSet b₁ = {a₁, c₁, z} :=
      neighborSet_eq_triple_of_subset hB (hB.2.1 _ _ h2) h1.symm h2 hzb.symm h13
        (fun h => hznA (h ▸ by simp [A])) (fun h => hznA (h ▸ by simp [A]))
    have hNd' : G.neighborSet d₁ = {a₁, c₁, z} :=
      neighborSet_eq_triple_of_subset hB (hB.2.1 _ _ h4) h4 h3.symm hzd.symm h13
        (fun h => hznA (h ▸ by simp [A])) (fun h => hznA (h ▸ by simp [A]))
    have hNa' : G.neighborSet a₁' = {a₁, c₁, z} :=
      neighborSet_eq_triple_of_subset hB (hAsub (by simp [A]))
        (show G.Adj a₁ a₁' from by rw [← mem_neighborSet, hN1]; simp).symm
        (show G.Adj c₁ a₁' from by rw [← mem_neighborSet, hN3]; simp).symm
        hza'.symm h13
        (fun h => hznA (h ▸ by simp [A])) (fun h => hznA (h ▸ by simp [A]))
    exact hCol (colorable_K33 hB hSeq h1.ne h13 h4.ne' ha1a.symm
      (fun h => hznA (h ▸ by simp [A])) h2.ne h24 ha1b.symm
      (fun h => hznA (h ▸ by simp [A])) h3.ne ha1c.symm
      (fun h => hznA (h ▸ by simp [A])) ha1d.symm
      (fun h => hznA (h ▸ by simp [A])) (fun h => hznA (h ▸ by simp [A]))
      hN1 hN3 hNz hNb' hNd' hNa')
  have ha'c' : a' ≠ c' := opp_ne a b c d a' b' c' d' hab hbc hcd hda hGa hGb hGc hGd
    hac hbd hna'a ha'b hna'c ha'd ha'b'.symm hd'a'
  have hb'd' : b' ≠ d' := opp_ne b c d a b' c' d' a' hbc hcd hda hab
    (by rw [hGb]; ext x; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
    hGc
    (by rw [hGd]; ext x; constructor <;> rintro (rfl | rfl | rfl) <;> simp)
    hGa
    hbd hac.symm hnb'b hb'c hnb'd hb'a hb'c'.symm ha'b'
  refine ⟨
    { a := a, b := b, c := c, d := d, a' := a', b' := b', c' := c', d' := d'
      hab := hab, hbc := hbc, hcd := hcd, hda := hda
      hGa := hGa, hGb := hGb, hGc := hGc, hGd := hGd
      hnd := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne_ab, hac, hne_da.symm, hna'a.symm, hb'a.symm, hnc'a.symm, hd'a.symm⟩,
          ⟨hne_bc, hbd, ha'b.symm, hnb'b.symm, hc'b.symm, hnd'b.symm⟩,
          ⟨hne_cd, hna'c.symm, hb'c.symm, hnc'c.symm, hd'c.symm⟩,
          ⟨ha'd.symm, hnb'd.symm, hc'd.symm, hnd'd.symm⟩,
          ⟨ha'b', ha'c', hd'a'.symm⟩,
          ⟨hb'c', hb'd'⟩,
          hc'd'⟩ }⟩

private noncomputable def build_sqData {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hCol : ¬ Colorable S G) (hF : Free G) (hNC : NoCut S G)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    SqData S G :=
  Classical.choice (exists_sqData hB hCol hF hNC hac hbd hab hbc hcd hda)

-- Impossibility of two adjacent outside edges a'~b' and b'~c'
private lemma not_adj_adj_outside {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hCol : ¬ Colorable S G) (hF : Free G) (hNC : NoCut S G)
    (D : SqData S G) (h1 : G.Adj D.a' D.b') (h2 : G.Adj D.b' D.c') : False := by
  have hnd := D.hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
    ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
    ⟨hcd, hca', hcb', hcc', hcd'⟩,
    ⟨hda', hdb', hdc', hdd'⟩,
    ⟨ha'b', ha'c', ha'd'⟩,
    ⟨hb'c', hb'd'⟩,
    hc'd'⟩
  have haa'_adj : G.Adj D.a D.a' := by rw [← mem_neighborSet, D.hGa]; simp
  have hbb'_adj : G.Adj D.b D.b' := by rw [← mem_neighborSet, D.hGb]; simp
  have hcc'_adj : G.Adj D.c D.c' := by rw [← mem_neighborSet, D.hGc]; simp
  have hdd'_adj : G.Adj D.d D.d' := by rw [← mem_neighborSet, D.hGd]; simp
  have hNb' : G.neighborSet D.b' = {D.a', D.c', D.b} :=
    neighborSet_eq_triple_of_subset hB (adj_mem_right hB hbb'_adj) h1.symm h2 hbb'_adj.symm
      ha'c' hba'.symm hbc'.symm
  set A : Set V := {D.a, D.b, D.c, D.d, D.a', D.b', D.c'}
  have hAsub : A ⊆ S := by
    intro x hx
    simp only [A, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB.2.1 _ _ D.hab
    · exact hB.2.1 _ _ D.hbc
    · exact hB.2.1 _ _ D.hcd
    · exact hB.2.1 _ _ D.hda
    · exact adj_mem_right hB haa'_adj
    · exact adj_mem_right hB hbb'_adj
    · exact adj_mem_right hB hcc'_adj
  have hAcard : A.ncard = 7 := by
    simp only [A]
    rw [ncard_insert_of_notMem (by simp [hab, hac, had, haa', hab', hac']),
        ncard_insert_of_notMem (by simp [hbc, hbd, hba', hbb', hbc']),
        ncard_insert_of_notMem (by simp [hcd, hca', hcb', hcc']),
        ncard_insert_of_notMem (by simp [hda', hdb', hdc']),
        ncard_insert_of_notMem (by simp [ha'b', ha'c']),
        ncard_insert_of_notMem (by simp [hb'c']),
        ncard_singleton]
  have hcut_le3 : (cutEdges G A).ncard ≤ 3 := by
    rw [cutEdges_eq_ebetween hB hAsub, ebetween_sum_left]
    rw [Finset.sum_congr (s₂ := ({D.a, D.b, D.c, D.d, D.a', D.b', D.c'} : Finset V)) (by ext x; simp [A]) (fun _ _ => rfl)]
    rw [Finset.sum_insert (by simp [hab, hac, had, haa', hab', hac']),
        Finset.sum_insert (by simp [hbc, hbd, hba', hbb', hbc']),
        Finset.sum_insert (by simp [hcd, hca', hcb', hcc']),
        Finset.sum_insert (by simp [hda', hdb', hdc']),
        Finset.sum_insert (by simp [ha'b', ha'c']),
        Finset.sum_insert (by simp [hb'c']),
        Finset.sum_singleton]
    have h0a : (G.neighborSet D.a ∩ (S \ A)).ncard = 0 := by
      rw [ncard_eq_zero, D.hGa]; ext x
      simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl | rfl, _, h⟩ <;> exact h (by simp [A])
    have h0b : (G.neighborSet D.b ∩ (S \ A)).ncard = 0 := by
      rw [ncard_eq_zero, D.hGb]; ext x
      simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl | rfl, _, h⟩ <;> exact h (by simp [A])
    have h0c : (G.neighborSet D.c ∩ (S \ A)).ncard = 0 := by
      rw [ncard_eq_zero, D.hGc]; ext x
      simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl | rfl, _, h⟩ <;> exact h (by simp [A])
    have h0b' : (G.neighborSet D.b' ∩ (S \ A)).ncard = 0 := by
      rw [ncard_eq_zero, hNb']; ext x
      simp only [mem_inter_iff, mem_diff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl | rfl, _, h⟩ <;> exact h (by simp [A])
    have h1d : (G.neighborSet D.d ∩ (S \ A)).ncard ≤ 1 := by
      rw [D.hGd]
      refine (Set.ncard_le_ncard (t := {D.d'}) ?_).trans (by simp)
      intro x ⟨hx, _, hxnA⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hxnA (by simp [A])).elim
      · exact (hxnA (by simp [A])).elim
      · exact mem_singleton _
    have h1a' : (G.neighborSet D.a' ∩ (S \ A)).ncard ≤ 1 := by
      have hsub' : ({D.a, D.b'} : Set V) ⊆ G.neighborSet D.a' := by
        intro x hx; rcases hx with rfl | rfl; exact haa'_adj.symm; exact h1
      have hle := Set.ncard_le_ncard (show G.neighborSet D.a' ∩ (S \ A) ⊆ G.neighborSet D.a' \ {D.a, D.b'} from by
        intro x ⟨hx, _, hxnA⟩
        refine ⟨hx, ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun h => hxnA (h ▸ by simp [A]), fun h => hxnA (h ▸ by simp [A])⟩)
      rw [Set.ncard_diff hsub', hB.2.2.2 D.a' (adj_mem_right hB haa'_adj), ncard_pair hab'] at hle
      omega
    have h1c' : (G.neighborSet D.c' ∩ (S \ A)).ncard ≤ 1 := by
      have hsub' : ({D.c, D.b'} : Set V) ⊆ G.neighborSet D.c' := by
        intro x hx; rcases hx with rfl | rfl; exact hcc'_adj.symm; exact h2.symm
      have hle := Set.ncard_le_ncard (show G.neighborSet D.c' ∩ (S \ A) ⊆ G.neighborSet D.c' \ {D.c, D.b'} from by
        intro x ⟨hx, _, hxnA⟩
        refine ⟨hx, ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨fun h => hxnA (h ▸ by simp [A]), fun h => hxnA (h ▸ by simp [A])⟩)
      rw [Set.ncard_diff hsub', hB.2.2.2 D.c' (adj_mem_right hB hcc'_adj), ncard_pair hcb'] at hle
      omega
    omega
  have hCcard : (S \ A).ncard < 2 := by
    by_contra hge
    push_neg at hge
    have := cutEdges_ge_four hB hNC hAsub (by omega) hge
    omega
  have hSsum : S.ncard = A.ncard + (S \ A).ncard := by
    have := Set.ncard_diff_add_ncard_of_subset hAsub; omega
  have hev := even_card_of_cubic hB
  have hCeq1 : (S \ A).ncard = 1 := by obtain ⟨k, hk⟩ := hev; omega
  have hd'mem : D.d' ∈ S \ A := by
    refine ⟨adj_mem_right hB hdd'_adj, ?_⟩
    simp [A, had'.symm, hbd'.symm, hcd'.symm, hdd'.symm, ha'd'.symm, hb'd'.symm, hc'd'.symm]
  have hCeq : S \ A = {D.d'} := by
    rw [Set.ncard_eq_one] at hCeq1
    obtain ⟨z, hz⟩ := hCeq1
    rw [hz, mem_singleton_iff] at hd'mem
    rw [hz, hd'mem]
  have hSeq : S = {D.a, D.b, D.c, D.d, D.a', D.b', D.c', D.d'} := by
    conv_lhs => rw [← union_diff_cancel hAsub]
    rw [hCeq]
    ext x; simp only [A, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  -- Third neighbor of a' must be d', and third neighbor of c' must be d'
  obtain ⟨wa, hwa_a, hwa_b', hNa'⟩ := exists_third_neighbor hB (adj_mem_right hB haa'_adj)
    haa'_adj.symm h1 hab'
  have hwa_mem : wa ∈ S \ A := by
    have ha'wa : G.Adj D.a' wa := by rw [← mem_neighborSet, hNa']; simp
    refine ⟨adj_mem_right hB ha'wa, ?_⟩
    simp only [A, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨hwa_a,
      fun h => not_triangle hF D.hab (h ▸ ha'wa.symm) haa'_adj,
      fun h => by
        have hmem : D.a' ∈ G.neighborSet D.c := (h ▸ ha'wa).symm
        rw [D.hGc] at hmem
        rcases hmem with h' | h' | h'
        · exact hba' h'.symm
        · exact hda' h'.symm
        · exact ha'c' h',
      fun h => not_triangle hF D.hda.symm (h ▸ ha'wa.symm) haa'_adj,
      ha'wa.ne', hwa_b',
      fun h => not_triangle hF h1 h2 (h ▸ ha'wa)⟩
  rw [hCeq, mem_singleton_iff] at hwa_mem
  rw [hwa_mem] at hNa'
  obtain ⟨wc, hwc_c, hwc_b', hNc'⟩ := exists_third_neighbor hB (adj_mem_right hB hcc'_adj)
    hcc'_adj.symm h2.symm hcb'
  have hwc_mem : wc ∈ S \ A := by
    have hc'wc : G.Adj D.c' wc := by rw [← mem_neighborSet, hNc']; simp
    refine ⟨adj_mem_right hB hc'wc, ?_⟩
    simp only [A, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => by
        have hmem : D.c' ∈ G.neighborSet D.a := (h ▸ hc'wc).symm
        rw [D.hGa] at hmem
        rcases hmem with h' | h' | h'
        · exact hbc' h'.symm
        · exact hdc' h'.symm
        · exact ha'c' h'.symm,
      fun h => not_triangle hF D.hbc.symm (h ▸ hc'wc.symm) hcc'_adj,
      hwc_c,
      fun h => not_triangle hF D.hcd (h ▸ hc'wc.symm) hcc'_adj,
      fun h => not_triangle hF h1 h2 (h ▸ hc'wc.symm),
      hwc_b', hc'wc.ne'⟩
  rw [hCeq, mem_singleton_iff] at hwc_mem
  rw [hwc_mem] at hNc'
  have ha'd'_adj : G.Adj D.a' D.d' := by rw [← mem_neighborSet, hNa']; simp
  have hc'd'_adj : G.Adj D.c' D.d' := by rw [← mem_neighborSet, hNc']; simp
  have hNd' : G.neighborSet D.d' = {D.a', D.c', D.d} :=
    neighborSet_eq_triple_of_subset hB (adj_mem_right hB hdd'_adj) ha'd'_adj.symm hc'd'_adj.symm
      hdd'_adj.symm ha'c' hda'.symm hdc'.symm
  have hNa'_ord : G.neighborSet D.a' = {D.b', D.d', D.a} := by
    rw [hNa']; ext x; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hNc'_ord : G.neighborSet D.c' = {D.b', D.d', D.c} := by
    rw [hNc']; ext x; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  exact hCol (colorable_Q3 hSeq D.hGa D.hGb D.hGc D.hGd hNa'_ord hNb' hNc'_ord hNd' D.hnd)

-- Smoothing graph for pairing {a,b} / {c,d}
private def smoothGraph (G : SimpleGraph V) (D : SqData S G) : SimpleGraph V where
  Adj x y :=
    (x ∉ ({D.a, D.b, D.c, D.d} : Set V) ∧ y ∉ ({D.a, D.b, D.c, D.d} : Set V) ∧ G.Adj x y) ∨
    (x = D.a' ∧ y = D.b') ∨ (x = D.b' ∧ y = D.a') ∨
    (x = D.c' ∧ y = D.d') ∨ (x = D.d' ∧ y = D.c')
  symm := ⟨fun x y h => by
    rcases h with ⟨hx, hy, hxy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hy, hx, hxy.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  loopless := ⟨fun x h => by
    have hnd := D.hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
    rcases hnd with ⟨_, _, _, _, ⟨ha'b', _, _⟩, _, hc'd'⟩
    rcases h with ⟨_, _, hx⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact G.ne_of_adj hx rfl
    · exact ha'b' h
    · exact ha'b' h.symm
    · exact hc'd' h
    · exact hc'd' h.symm⟩

private lemma smooth_props {S : Set V} {G : SimpleGraph V} (hB : Base S G) (D : SqData S G)
    (h1 : ¬ G.Adj D.a' D.b') (h2 : ¬ G.Adj D.c' D.d')
    (h3c : ThreeConn (S \ {D.a, D.b, D.c, D.d}) (smoothGraph G D)) :
    ∃ (Q : Set V) (s : V → Bool) (l h : Bool → V) (r : V → V → V)
      (M : SimpleGraph V), Q ⊆ S ∧ Q.ncard = 4 ∧ (S \ Q).ncard < S.ncard ∧
      (let U := S \ Q
       4 ≤ U.ncard ∧ (∀ x y, M.Adj x y → x ∈ U) ∧
       (∀ a b (P : V → Prop),
         (∀ x y, M.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
         ∀ x ∈ U, ∀ y ∈ U, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
       (∀ v ∈ U, (M.neighborSet v).ncard = 3)) ∧
      (∀ i, M.Adj (l i) (h i)) ∧
      (∀ x ∉ Q, BijOn (r x) (G.neighborSet x) (M.neighborSet x)) ∧
      (∀ x ∉ Q, ∀ y ∉ Q, G.Adj x y → r x y = y) ∧
      (∀ u ∈ Q, ∀ x ∉ Q, G.Adj u x →
        (x = l (s u) ∧ r x u = h (s u)) ∨ (x = h (s u) ∧ r x u = l (s u))) ∧
      (∀ u ∈ Q, ∃ t v w, G.neighborSet u = {t, v, w} ∧
        t ∉ Q ∧ v ∈ Q ∧ w ∈ Q ∧ s u = s v ∧ s u ≠ s w) := by
  have hnd := D.hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
    ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
    ⟨hcd, hca', hcb', hcc', hcd'⟩,
    ⟨hda', hdb', hdc', hdd'⟩,
    ⟨ha'b', ha'c', ha'd'⟩,
    ⟨hb'c', hb'd'⟩,
    hc'd'⟩
  have haa'_adj : G.Adj D.a D.a' := by rw [← mem_neighborSet, D.hGa]; simp
  have hbb'_adj : G.Adj D.b D.b' := by rw [← mem_neighborSet, D.hGb]; simp
  have hcc'_adj : G.Adj D.c D.c' := by rw [← mem_neighborSet, D.hGc]; simp
  have hdd'_adj : G.Adj D.d D.d' := by rw [← mem_neighborSet, D.hGd]; simp
  set Q : Set V := {D.a, D.b, D.c, D.d}
  set M : SimpleGraph V := smoothGraph G D
  let s : V → Bool := fun u => decide (u = D.a ∨ u = D.b)
  let l : Bool → V := fun i => if i then D.a' else D.c'
  let h : Bool → V := fun i => if i then D.b' else D.d'
  let r : V → V → V := fun x y =>
    if x = D.a' ∧ y = D.a then D.b'
    else if x = D.b' ∧ y = D.b then D.a'
    else if x = D.c' ∧ y = D.c then D.d'
    else if x = D.d' ∧ y = D.d then D.c'
    else y
  have hQsub : Q ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hB.2.1 _ _ D.hab
    · exact hB.2.1 _ _ D.hbc
    · exact hB.2.1 _ _ D.hcd
    · exact hB.2.1 _ _ D.hda
  have hQcard : Q.ncard = 4 := by
    simp only [Q]
    rw [ncard_insert_of_notMem (by simp [hab, hac, had]),
        ncard_insert_of_notMem (by simp [hbc, hbd]),
        ncard_insert_of_notMem (by simp [hcd]), ncard_singleton]
  have ha'U : D.a' ∈ S \ Q := ⟨adj_mem_right hB haa'_adj, by simp [Q, haa'.symm, hba'.symm, hca'.symm, hda'.symm]⟩
  have hb'U : D.b' ∈ S \ Q := ⟨adj_mem_right hB hbb'_adj, by simp [Q, hab'.symm, hbb'.symm, hcb'.symm, hdb'.symm]⟩
  have hc'U : D.c' ∈ S \ Q := ⟨adj_mem_right hB hcc'_adj, by simp [Q, hac'.symm, hbc'.symm, hcc'.symm, hdc'.symm]⟩
  have hd'U : D.d' ∈ S \ Q := ⟨adj_mem_right hB hdd'_adj, by simp [Q, had'.symm, hbd'.symm, hcd'.symm, hdd'.symm]⟩
  have hU4 : 4 ≤ (S \ Q).ncard := by
    have hsub : ({D.a', D.b', D.c', D.d'} : Set V) ⊆ S \ Q := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({D.a', D.b', D.c', D.d'} : Set V).ncard = 4 := by
      rw [ncard_insert_of_notMem (by simp [ha'b', ha'c', ha'd']),
          ncard_insert_of_notMem (by simp [hb'c', hb'd']),
          ncard_insert_of_notMem (by simp [hc'd']), ncard_singleton]
    rw [← hc4]
    exact Set.ncard_le_ncard hsub
  have hUlt : (S \ Q).ncard < S.ncard := by
    have := Set.ncard_diff_add_ncard_of_subset hQsub; omega
  have hMadjS : ∀ x y, M.Adj x y → x ∈ S \ Q := by
    intro x y hxy
    rcases hxy with ⟨hx, _, hG⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hB.2.1 x y hG, hx⟩
    · exact ha'U
    · exact hb'U
    · exact hc'U
    · exact hd'U
  have hQ_adj_uniq : ∀ u ∈ Q, ∀ x ∉ Q, G.Adj u x →
      (u = D.a ∧ x = D.a') ∨ (u = D.b ∧ x = D.b') ∨
      (u = D.c ∧ x = D.c') ∨ (u = D.d ∧ x = D.d') := by
    intro u hu x hx hux
    rcases hu with rfl | rfl | rfl | rfl
    · have : x ∈ G.neighborSet D.a := hux
      rw [D.hGa] at this
      rcases this with rfl | rfl | rfl
      · exact (hx (by simp [Q])).elim
      · exact (hx (by simp [Q])).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · have : x ∈ G.neighborSet D.b := hux
      rw [D.hGb] at this
      rcases this with rfl | rfl | rfl
      · exact (hx (by simp [Q])).elim
      · exact (hx (by simp [Q])).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have : x ∈ G.neighborSet D.c := hux
      rw [D.hGc] at this
      rcases this with rfl | rfl | rfl
      · exact (hx (by simp [Q])).elim
      · exact (hx (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have : x ∈ G.neighborSet D.d := hux
      rw [D.hGd] at this
      rcases this with rfl | rfl | rfl
      · exact (hx (by simp [Q])).elim
      · exact (hx (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hBij : ∀ x ∉ Q, BijOn (r x) (G.neighborSet x) (M.neighborSet x) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      by_cases hyQ : y ∈ Q
      · rcases hQ_adj_uniq y hyQ x hx hy.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [r, M, smoothGraph]
        · simp [r, M, smoothGraph, ha'b'.symm]
        · simp [r, M, smoothGraph, ha'c'.symm, hb'c'.symm]
        · simp [r, M, smoothGraph, ha'd'.symm, hb'd'.symm, hc'd'.symm]
      · have hry : r x y = y := by
          simp only [r]
          split_ifs with h1' h2' h3' h4'
          · exact (hyQ (h1'.2 ▸ by simp [Q])).elim
          · exact (hyQ (h2'.2 ▸ by simp [Q])).elim
          · exact (hyQ (h3'.2 ▸ by simp [Q])).elim
          · exact (hyQ (h4'.2 ▸ by simp [Q])).elim
          · rfl
        rw [hry]
        exact Or.inl ⟨hx, hyQ, hy⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      by_cases h1Q : y₁ ∈ Q <;> by_cases h2Q : y₂ ∈ Q
      · rcases hQ_adj_uniq y₁ h1Q x hx hy₁.symm with ⟨rfl, hx1⟩ | ⟨rfl, hx1⟩ | ⟨rfl, hx1⟩ | ⟨rfl, hx1⟩ <;>
        rcases hQ_adj_uniq y₂ h2Q x hx hy₂.symm with ⟨rfl, hx2⟩ | ⟨rfl, hx2⟩ | ⟨rfl, hx2⟩ | ⟨rfl, hx2⟩
        all_goals
          have h' := hx1.symm.trans hx2
          first | rfl | exact (ha'b' h').elim | exact (ha'c' h').elim | exact (ha'd' h').elim |
            exact (ha'b' h'.symm).elim | exact (hb'c' h').elim | exact (hb'd' h').elim |
            exact (ha'c' h'.symm).elim | exact (hb'c' h'.symm).elim | exact (hc'd' h').elim |
            exact (ha'd' h'.symm).elim | exact (hb'd' h'.symm).elim | exact (hc'd' h'.symm).elim
      · have hr2 : r x y₂ = y₂ := by
          simp only [r]
          split_ifs with c1 c2 c3 c4
          · exact (h2Q (c1.2 ▸ by simp [Q])).elim
          · exact (h2Q (c2.2 ▸ by simp [Q])).elim
          · exact (h2Q (c3.2 ▸ by simp [Q])).elim
          · exact (h2Q (c4.2 ▸ by simp [Q])).elim
          · rfl
        rw [hr2] at heq
        rcases hQ_adj_uniq y₁ h1Q x hx hy₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [r, and_self, ↓reduceIte] at heq; exact (h1 (heq ▸ hy₂)).elim
        · simp only [r, ha'b'.symm, false_and, ↓reduceIte, and_self] at heq; exact (h1 (heq ▸ hy₂).symm).elim
        · simp only [r, ha'c'.symm, hb'c'.symm, false_and, ↓reduceIte, and_self] at heq; exact (h2 (heq ▸ hy₂)).elim
        · simp only [r, ha'd'.symm, hb'd'.symm, hc'd'.symm, false_and, ↓reduceIte, and_self] at heq; exact (h2 (heq ▸ hy₂).symm).elim
      · have hr1 : r x y₁ = y₁ := by
          simp only [r]
          split_ifs with c1 c2 c3 c4
          · exact (h1Q (c1.2 ▸ by simp [Q])).elim
          · exact (h1Q (c2.2 ▸ by simp [Q])).elim
          · exact (h1Q (c3.2 ▸ by simp [Q])).elim
          · exact (h1Q (c4.2 ▸ by simp [Q])).elim
          · rfl
        rw [hr1] at heq
        rcases hQ_adj_uniq y₂ h2Q x hx hy₂.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [r, and_self, ↓reduceIte] at heq; exact (h1 (heq.symm ▸ hy₁)).elim
        · simp only [r, ha'b'.symm, false_and, ↓reduceIte, and_self] at heq; exact (h1 (heq.symm ▸ hy₁).symm).elim
        · simp only [r, ha'c'.symm, hb'c'.symm, false_and, ↓reduceIte, and_self] at heq; exact (h2 (heq.symm ▸ hy₁)).elim
        · simp only [r, ha'd'.symm, hb'd'.symm, hc'd'.symm, false_and, ↓reduceIte, and_self] at heq; exact (h2 (heq.symm ▸ hy₁).symm).elim
      · have hr1 : r x y₁ = y₁ := by
          simp only [r]
          split_ifs with c1 c2 c3 c4
          · exact (h1Q (c1.2 ▸ by simp [Q])).elim
          · exact (h1Q (c2.2 ▸ by simp [Q])).elim
          · exact (h1Q (c3.2 ▸ by simp [Q])).elim
          · exact (h1Q (c4.2 ▸ by simp [Q])).elim
          · rfl
        have hr2 : r x y₂ = y₂ := by
          simp only [r]
          split_ifs with c1 c2 c3 c4
          · exact (h2Q (c1.2 ▸ by simp [Q])).elim
          · exact (h2Q (c2.2 ▸ by simp [Q])).elim
          · exact (h2Q (c3.2 ▸ by simp [Q])).elim
          · exact (h2Q (c4.2 ▸ by simp [Q])).elim
          · rfl
        rw [hr1, hr2] at heq; exact heq
    · intro z hz
      rcases hz with ⟨_, hzQ, hG⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨z, hG, ?_⟩
        simp only [r]
        split_ifs with c1 c2 c3 c4
        · exact (hzQ (c1.2 ▸ by simp [Q])).elim
        · exact (hzQ (c2.2 ▸ by simp [Q])).elim
        · exact (hzQ (c3.2 ▸ by simp [Q])).elim
        · exact (hzQ (c4.2 ▸ by simp [Q])).elim
        · rfl
      · exact ⟨D.a, haa'_adj.symm, by simp [r]⟩
      · exact ⟨D.b, hbb'_adj.symm, by simp [r, ha'b'.symm]⟩
      · exact ⟨D.c, hcc'_adj.symm, by simp [r, ha'c'.symm, hb'c'.symm]⟩
      · exact ⟨D.d, hdd'_adj.symm, by simp [r, ha'd'.symm, hb'd'.symm, hc'd'.symm]⟩
  refine ⟨Q, s, l, h, r, M, hQsub, hQcard, hUlt, ⟨hU4, hMadjS, h3c, ?_⟩, ?_, hBij, ?_, ?_, ?_⟩
  · intro v hv
    have hb := hBij v hv.2
    rw [← hb.ncard_eq, hB.2.2.2 v hv.1]
  · intro i
    cases i
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro x hx y hy _
    simp only [r]
    split_ifs with c1 c2 c3 c4
    · exact (hy (c1.2 ▸ by simp [Q])).elim
    · exact (hy (c2.2 ▸ by simp [Q])).elim
    · exact (hy (c3.2 ▸ by simp [Q])).elim
    · exact (hy (c4.2 ▸ by simp [Q])).elim
    · rfl
  · intro u hu x hx hux
    rcases hQ_adj_uniq u hu x hx hux with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp [s, l, h, r]
    · right; simp [s, l, h, r, ha'b'.symm]
    · left; simp [s, l, h, r, hac.symm, hbc.symm, ha'c'.symm, hb'c'.symm]
    · right; simp [s, l, h, r, had.symm, hbd.symm, ha'd'.symm, hb'd'.symm, hc'd'.symm]
  · intro u hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨D.a', D.b, D.d, by rw [D.hGa]; ext x; simp; tauto, ha'U.2, by simp [Q], by simp [Q],
        by simp [s], by simp [s, had.symm, hbd.symm]⟩
    · exact ⟨D.b', D.a, D.c, by rw [D.hGb]; ext x; simp; tauto, hb'U.2, by simp [Q], by simp [Q],
        by simp [s], by simp [s, hac.symm, hbc.symm]⟩
    · exact ⟨D.c', D.d, D.b, by rw [D.hGc]; ext x; simp; tauto, hc'U.2, by simp [Q], by simp [Q],
        by simp [s, hac.symm, hbc.symm, had.symm, hbd.symm], by simp [s, hac.symm, hbc.symm]⟩
    · exact ⟨D.d', D.c, D.a, by rw [D.hGd]; ext x; simp; tauto, hd'U.2, by simp [Q], by simp [Q],
        by simp [s, hac.symm, hbc.symm, had.symm, hbd.symm], by simp [s, had.symm, hbd.symm]⟩

-- Structure of a 2-separator of smoothGraph G D
private structure SepData (S : Set V) (G : SimpleGraph V) (D : SqData S G) where
  x : V
  y : V
  X : Set V
  Y : Set V
  hxy : x ≠ y
  hxU : x ∈ S \ {D.a, D.b, D.c, D.d}
  hyU : y ∈ S \ {D.a, D.b, D.c, D.d}
  hXsub : X ⊆ S \ {D.a, D.b, D.c, D.d}
  hYsub : Y ⊆ S \ {D.a, D.b, D.c, D.d}
  hXne : X.Nonempty
  hYne : Y.Nonempty
  hXY : Disjoint X Y
  hxX : x ∉ X
  hyX : y ∉ X
  hxY : x ∉ Y
  hyY : y ∉ Y
  hpart : S \ {D.a, D.b, D.c, D.d} = X ∪ Y ∪ {x, y}
  hnoXY : ∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v
  ha' : D.a' ∈ X ∪ {x, y}
  hb' : D.b' ∈ X ∪ {x, y}
  hab'X : D.a' ∈ X ∨ D.b' ∈ X
  hc' : D.c' ∈ Y ∪ {x, y}
  hd' : D.d' ∈ Y ∪ {x, y}
  hcd'Y : D.c' ∈ Y ∨ D.d' ∈ Y
  heX : 2 ≤ (ebetween G X {x, y}).ncard
  heY : 2 ≤ (ebetween G Y {x, y}).ncard

set_option maxHeartbeats 800000 in
private lemma exists_sepData {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hNC : NoCut S G) (D : SqData S G)
    (hnot : ¬ ThreeConn (S \ {D.a, D.b, D.c, D.d}) (smoothGraph G D)) :
    Nonempty (SepData S G D) := by
  have hnd := D.hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
    ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
    ⟨hcd, hca', hcb', hcc', hcd'⟩,
    ⟨hda', hdb', hdc', hdd'⟩,
    ⟨ha'b', ha'c', ha'd'⟩,
    ⟨hb'c', hb'd'⟩,
    hc'd'⟩
  have haa'_adj : G.Adj D.a D.a' := by rw [← mem_neighborSet, D.hGa]; simp
  have hbb'_adj : G.Adj D.b D.b' := by rw [← mem_neighborSet, D.hGb]; simp
  have hcc'_adj : G.Adj D.c D.c' := by rw [← mem_neighborSet, D.hGc]; simp
  have hdd'_adj : G.Adj D.d D.d' := by rw [← mem_neighborSet, D.hGd]; simp
  set Q : Set V := {D.a, D.b, D.c, D.d}
  set U : Set V := S \ Q
  have ha'U : D.a' ∈ U := ⟨adj_mem_right hB haa'_adj, by simp [Q, haa'.symm, hba'.symm, hca'.symm, hda'.symm]⟩
  have hb'U : D.b' ∈ U := ⟨adj_mem_right hB hbb'_adj, by simp [Q, hab'.symm, hbb'.symm, hcb'.symm, hdb'.symm]⟩
  have hc'U : D.c' ∈ U := ⟨adj_mem_right hB hcc'_adj, by simp [Q, hac'.symm, hbc'.symm, hcc'.symm, hdc'.symm]⟩
  have hd'U : D.d' ∈ U := ⟨adj_mem_right hB hdd'_adj, by simp [Q, had'.symm, hbd'.symm, hcd'.symm, hdd'.symm]⟩
  simp only [ThreeConn, not_forall] at hnot
  obtain ⟨x, y, P, hPinv, u₀, hu₀U, v₀, hv₀U, hu₀x, hu₀y, hv₀x, hv₀y, hneP⟩ := hnot
  have hEX : ∃ P' : V → Prop,
      (∀ u v, (smoothGraph G D).Adj u v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → (P' u ↔ P' v)) ∧
      (∃ u ∈ U, u ≠ x ∧ u ≠ y ∧ P' u) ∧
      (∃ v ∈ U, v ≠ x ∧ v ≠ y ∧ ¬ P' v) := by
    by_cases hp : P u₀
    · exact ⟨P, hPinv, ⟨u₀, hu₀U, hu₀x, hu₀y, hp⟩, ⟨v₀, hv₀U, hv₀x, hv₀y, fun hv => hneP (iff_of_true hp hv)⟩⟩
    · have hv : P v₀ := by by_contra hnv; exact hneP (iff_of_false hp hnv)
      exact ⟨fun z => ¬ P z, fun u v h ux uy vx vy => not_congr (hPinv u v h ux uy vx vy),
        ⟨u₀, hu₀U, hu₀x, hu₀y, hp⟩, ⟨v₀, hv₀U, hv₀x, hv₀y, not_not.mpr hv⟩⟩
  obtain ⟨P', hP'inv, ⟨u₁, hu₁U, hu₁x, hu₁y, hPu₁⟩, ⟨v₁, hv₁U, hv₁x, hv₁y, hPv₁⟩⟩ := hEX
  set X₀ : Set V := {u ∈ U | u ≠ x ∧ u ≠ y ∧ P' u}
  set Y₀ : Set V := {u ∈ U | u ≠ x ∧ u ≠ y ∧ ¬ P' u}
  have hno_edge : ∀ u ∈ X₀, ∀ v ∈ Y₀, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hM : (smoothGraph G D).Adj u v := Or.inl ⟨hu.1.2, hv.1.2, hadj⟩
    exact hv.2.2.2 ((hP'inv u v hM hu.2.1 hu.2.2.1 hv.2.1 hv.2.2.1).mp hu.2.2.2)
  have h_not_split : ∀ (p q : V), (smoothGraph G D).Adj p q →
      ¬ (p ∈ X₀ ∧ q ∈ Y₀) := by
    intro p q hM ⟨hp, hq⟩
    exact hq.2.2.2 ((hP'inv p q hM hp.2.1 hp.2.2.1 hq.2.1 hq.2.2.1).mp hp.2.2.2)
  have hM_ab : (smoothGraph G D).Adj D.a' D.b' := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hM_cd : (smoothGraph G D).Adj D.c' D.d' := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  -- Each of X₀ and Y₀ must meet {a', b', c', d'}
  have hmeet : ∀ Z : Set V, Z ⊆ U → Z.Nonempty → (∀ z ∈ Z, z ≠ x ∧ z ≠ y) →
      (∀ u ∈ Z, ∀ v ∈ U \ (Z ∪ {x, y}), ¬ G.Adj u v) →
      (U \ (Z ∪ {x, y})).Nonempty →
      D.a' ∈ Z ∨ D.b' ∈ Z ∨ D.c' ∈ Z ∨ D.d' ∈ Z := by
    intro Z hZU hZne hZxy hno hCne
    by_contra hnone
    push_neg at hnone
    rcases hnone with ⟨ha'Z, hb'Z, hc'Z, hd'Z⟩
    obtain ⟨z₀, hz₀⟩ := hZne
    obtain ⟨w₀, hw₀⟩ := hCne
    have hstep := hB.2.2.1 x y (fun z => z ∈ Z) (by
      intro u v huv hux huy hvx hvy
      have imp : ∀ u v, G.Adj u v → u ∈ Z → u ≠ x → u ≠ y → v ≠ x → v ≠ y → v ∈ Z := by
        intro u v huv hu _ _ hvx hvy
        have hvS : v ∈ S := adj_mem_right hB huv
        by_cases hvQ : v ∈ Q
        · rcases hvQ with rfl | rfl | rfl | rfl
          · have : u ∈ G.neighborSet D.a := huv.symm
            rw [D.hGa] at this
            rcases this with rfl | rfl | rfl
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact (ha'Z hu).elim
          · have : u ∈ G.neighborSet D.b := huv.symm
            rw [D.hGb] at this
            rcases this with rfl | rfl | rfl
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact (hb'Z hu).elim
          · have : u ∈ G.neighborSet D.c := huv.symm
            rw [D.hGc] at this
            rcases this with rfl | rfl | rfl
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact (hc'Z hu).elim
          · have : u ∈ G.neighborSet D.d := huv.symm
            rw [D.hGd] at this
            rcases this with rfl | rfl | rfl
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact ((hZU hu).2 (by simp [Q])).elim
            · exact (hd'Z hu).elim
        · by_contra hvZ
          exact hno u hu v ⟨⟨hvS, hvQ⟩, by simp [hvZ, hvx, hvy]⟩ huv
      exact ⟨fun hu => imp u v huv hu hux huy hvx hvy,
             fun hv => imp v u huv.symm hv hvx hvy hux huy⟩)
    have hw0x : w₀ ≠ x := fun h => hw₀.2 (Or.inr (h ▸ mem_insert _ _))
    have hw0y : w₀ ≠ y := fun h => hw₀.2 (Or.inr (h ▸ mem_insert_of_mem _ (mem_singleton _)))
    have hw0Z : w₀ ∉ Z := fun h => hw₀.2 (Or.inl h)
    exact hw0Z ((hstep z₀ (hZU hz₀).1 w₀ hw₀.1.1 (hZxy z₀ hz₀).1 (hZxy z₀ hz₀).2 hw0x hw0y).mp hz₀)
  have hX0meet : D.a' ∈ X₀ ∨ D.b' ∈ X₀ ∨ D.c' ∈ X₀ ∨ D.d' ∈ X₀ := by
    refine hmeet X₀ (fun _ h => h.1) ⟨u₁, hu₁U, hu₁x, hu₁y, hPu₁⟩ (fun _ h => ⟨h.2.1, h.2.2.1⟩)
      (fun u hu v hv => hno_edge u hu v ⟨hv.1, ?_, ?_, ?_⟩) ⟨v₁, hv₁U, ?_⟩
    · exact fun h => hv.2 (Or.inr (h ▸ mem_insert _ _))
    · exact fun h => hv.2 (Or.inr (h ▸ mem_insert_of_mem _ (mem_singleton _)))
    · intro hPv; exact hv.2 (Or.inl ⟨hv.1, fun h => hv.2 (Or.inr (h ▸ mem_insert _ _)),
        fun h => hv.2 (Or.inr (h ▸ mem_insert_of_mem _ (mem_singleton _))), hPv⟩)
    · simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => hPv₁ h.2.2.2, hv₁x, hv₁y⟩
  have hY0meet : D.a' ∈ Y₀ ∨ D.b' ∈ Y₀ ∨ D.c' ∈ Y₀ ∨ D.d' ∈ Y₀ := by
    refine hmeet Y₀ (fun _ h => h.1) ⟨v₁, hv₁U, hv₁x, hv₁y, hPv₁⟩ (fun _ h => ⟨h.2.1, h.2.2.1⟩)
      (fun u hu v hv hadj => hno_edge v ⟨hv.1, ?_, ?_, ?_⟩ u hu hadj.symm) ⟨u₁, hu₁U, ?_⟩
    · exact fun h => hv.2 (Or.inr (h ▸ mem_insert _ _))
    · exact fun h => hv.2 (Or.inr (h ▸ mem_insert_of_mem _ (mem_singleton _)))
    · by_contra hnv
      exact hv.2 (Or.inl ⟨hv.1, fun h => hv.2 (Or.inr (h ▸ mem_insert _ _)),
        fun h => hv.2 (Or.inr (h ▸ mem_insert_of_mem _ (mem_singleton _))), hnv⟩)
    · simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun h => h.2.2.2 hPu₁, hu₁x, hu₁y⟩
  -- Determine orientation: either {a',b'} meets X₀ and {c',d'} meets Y₀, or swapped
  have hdir : (∃ X Y : Set V, X ⊆ U ∧ Y ⊆ U ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
      x ∉ X ∧ y ∉ X ∧ x ∉ Y ∧ y ∉ Y ∧
      (∀ u ∈ U, u ∈ X ∨ u ∈ Y ∨ u = x ∨ u = y) ∧
      (∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v) ∧
      D.a' ∈ X ∪ {x, y} ∧ D.b' ∈ X ∪ {x, y} ∧ (D.a' ∈ X ∨ D.b' ∈ X) ∧
      D.c' ∈ Y ∪ {x, y} ∧ D.d' ∈ Y ∪ {x, y} ∧ (D.c' ∈ Y ∨ D.d' ∈ Y)) := by
    have hpart0 : ∀ u ∈ U, u ∈ X₀ ∨ u ∈ Y₀ ∨ u = x ∨ u = y := by
      intro u hu
      by_cases hux : u = x
      · exact Or.inr (Or.inr (Or.inl hux))
      · by_cases huy : u = y
        · exact Or.inr (Or.inr (Or.inr huy))
        · by_cases hp : P' u
          · exact Or.inl ⟨hu, hux, huy, hp⟩
          · exact Or.inr (Or.inl ⟨hu, hux, huy, hp⟩)
    have hmem_in : ∀ (p : V) (hpU : p ∈ U), p ∉ Y₀ → p ∈ X₀ ∪ {x, y} := by
      intro p hpU hpY
      rcases hpart0 p hpU with h | h | rfl | rfl
      · exact Or.inl h
      · exact (hpY h).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hmem_inY : ∀ (p : V) (hpU : p ∈ U), p ∉ X₀ → p ∈ Y₀ ∪ {x, y} := by
      intro p hpU hpX
      rcases hpart0 p hpU with h | h | rfl | rfl
      · exact (hpX h).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    by_cases habX : D.a' ∈ X₀ ∨ D.b' ∈ X₀
    · have ha'nY : D.a' ∉ Y₀ := by
        intro hY; rcases habX with hX | hX
        · exact hY.2.2.2 hX.2.2.2
        · exact h_not_split D.b' D.a' hM_ab.symm ⟨hX, hY⟩
      have hb'nY : D.b' ∉ Y₀ := by
        intro hY; rcases habX with hX | hX
        · exact h_not_split D.a' D.b' hM_ab ⟨hX, hY⟩
        · exact hY.2.2.2 hX.2.2.2
      have hcdY : D.c' ∈ Y₀ ∨ D.d' ∈ Y₀ := by
        rcases hY0meet with h | h | h | h
        · exact (ha'nY h).elim
        · exact (hb'nY h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hc'nX : D.c' ∉ X₀ := by
        intro hX; rcases hcdY with hY | hY
        · exact hY.2.2.2 hX.2.2.2
        · exact h_not_split D.c' D.d' hM_cd ⟨hX, hY⟩
      have hd'nX : D.d' ∉ X₀ := by
        intro hX; rcases hcdY with hY | hY
        · exact h_not_split D.d' D.c' hM_cd.symm ⟨hX, hY⟩
        · exact hY.2.2.2 hX.2.2.2
      refine ⟨X₀, Y₀, fun _ h => h.1, fun _ h => h.1, ⟨u₁, hu₁U, hu₁x, hu₁y, hPu₁⟩,
        ⟨v₁, hv₁U, hv₁x, hv₁y, hPv₁⟩, Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2.2 h1.2.2.2,
        fun h => h.2.1 rfl, fun h => h.2.2.1 rfl, fun h => h.2.1 rfl, fun h => h.2.2.1 rfl,
        hpart0, hno_edge, hmem_in _ ha'U ha'nY, hmem_in _ hb'U hb'nY, habX,
        hmem_inY _ hc'U hc'nX, hmem_inY _ hd'U hd'nX, hcdY⟩
    · push_neg at habX
      have hcdX : D.c' ∈ X₀ ∨ D.d' ∈ X₀ := by
        rcases hX0meet with h | h | h | h
        · exact (habX.1 h).elim
        · exact (habX.2 h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hc'nY : D.c' ∉ Y₀ := by
        intro hY; rcases hcdX with hX | hX
        · exact hY.2.2.2 hX.2.2.2
        · exact h_not_split D.d' D.c' hM_cd.symm ⟨hX, hY⟩
      have hd'nY : D.d' ∉ Y₀ := by
        intro hY; rcases hcdX with hX | hX
        · exact h_not_split D.c' D.d' hM_cd ⟨hX, hY⟩
        · exact hY.2.2.2 hX.2.2.2
      have habY : D.a' ∈ Y₀ ∨ D.b' ∈ Y₀ := by
        rcases hY0meet with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hc'nY h).elim
        · exact (hd'nY h).elim
      refine ⟨Y₀, X₀, fun _ h => h.1, fun _ h => h.1, ⟨v₁, hv₁U, hv₁x, hv₁y, hPv₁⟩,
        ⟨u₁, hu₁U, hu₁x, hu₁y, hPu₁⟩, Set.disjoint_left.mpr fun _ h1 h2 => h1.2.2.2 h2.2.2.2,
        fun h => h.2.1 rfl, fun h => h.2.2.1 rfl, fun h => h.2.1 rfl, fun h => h.2.2.1 rfl,
        fun u hu => by
          rcases hpart0 u hu with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h)),
        fun u hu v hv hadj => hno_edge v hv u hu hadj.symm,
        hmem_inY _ ha'U habX.1, hmem_inY _ hb'U habX.2, habY,
        hmem_in _ hc'U hc'nY, hmem_in _ hd'U hd'nY, hcdX⟩
  obtain ⟨X, Y, hXsub, hYsub, hXne, hYne, hXY, hxX, hyX, hxY, hyY, hpart_el, hnoXY,
    ha'm, hb'm, hab'X, hc'm, hd'm, hcd'Y⟩ := hdir
  -- Prove e(X, {x,y} ∩ U) ≥ 2 and e(Y, {x,y} ∩ U) ≥ 2
  set K : Set V := ({x, y} : Set V) ∩ U
  have he_ge2 : ∀ (Z W : Set V) (q₁ q₂ q₁' q₂' : V),
      Z ⊆ U → W ⊆ U → Z.Nonempty → W.Nonempty → Disjoint Z W →
      x ∉ Z → y ∉ Z →
      (∀ u ∈ U, u ∈ Z ∨ u ∈ W ∨ u = x ∨ u = y) →
      (∀ u ∈ Z, ∀ v ∈ W, ¬ G.Adj u v) →
      (∀ u ∈ Z, ∀ q ∈ Q, G.Adj u q → (q = q₁ ∧ u = q₁') ∨ (q = q₂ ∧ u = q₂')) →
      q₁' ≠ q₂' →
      2 ≤ (ebetween G Z K).ncard := by
    intro Z W q₁ q₂ q₁' q₂' hZU hWU hZne hWne hZW hxZ hyZ hpel hnoZW hZq hq12
    have hZS : Z ⊆ S := hZU.trans diff_subset
    have hcut_le : (cutEdges G Z).ncard ≤ (ebetween G Z K).ncard + (ebetween G Z Q).ncard := by
      rw [cutEdges_eq_ebetween hB hZS]
      have hsub : ebetween G Z (S \ Z) ⊆ ebetween G Z K ∪ ebetween G Z Q := by
        rintro ⟨u, v⟩ ⟨huZ, ⟨hvS, hvnZ⟩, huv⟩
        by_cases hvQ : v ∈ Q
        · exact Or.inr ⟨huZ, hvQ, huv⟩
        · have hvU : v ∈ U := ⟨hvS, hvQ⟩
          rcases hpel v hvU with h | h | rfl | rfl
          · exact (hvnZ h).elim
          · exact (hnoZW u huZ v h huv).elim
          · exact Or.inl ⟨huZ, ⟨Or.inl rfl, hvU⟩, huv⟩
          · exact Or.inl ⟨huZ, ⟨Or.inr rfl, hvU⟩, huv⟩
      exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have hZQ_le2 : (ebetween G Z Q).ncard ≤ 2 := by
      have hsub : ebetween G Z Q ⊆ {(q₁', q₁), (q₂', q₂)} := by
        rintro ⟨u, q⟩ ⟨huZ, hqQ, huq⟩
        rcases hZq u huZ q hqQ huq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_singleton _)
      exact (Set.ncard_le_ncard hsub).trans (by
        by_cases h : (q₁', q₁) = (q₂', q₂)
        · rw [h]; simp
        · rw [ncard_pair h])
    have hC2 : 2 ≤ (S \ Z).ncard := by
      have hQsub' : Q ⊆ S \ Z := by
        intro q hq
        refine ⟨?_, fun hqZ => (hZU hqZ).2 hq⟩
        rcases hq with rfl | rfl | rfl | rfl
        · exact hB.2.1 _ _ D.hab
        · exact hB.2.1 _ _ D.hbc
        · exact hB.2.1 _ _ D.hcd
        · exact hB.2.1 _ _ D.hda
      have hQ4 : Q.ncard = 4 := by
        simp only [Q]
        rw [ncard_insert_of_notMem (by simp [hab, hac, had]),
            ncard_insert_of_notMem (by simp [hbc, hbd]),
            ncard_insert_of_notMem (by simp [hcd]), ncard_singleton]
      have := Set.ncard_le_ncard hQsub'; omega
    by_cases hZ2 : 2 ≤ Z.ncard
    · have h4 := cutEdges_ge_four hB hNC hZS hZ2 hC2
      omega
    · have hZ1 : Z.ncard = 1 := by have := one_le_ncard_of_nonempty hZne; omega
      rw [Set.ncard_eq_one] at hZ1
      obtain ⟨u, rfl⟩ := hZ1
      have h3 := cutEdges_singleton hB (hZS (mem_singleton u))
      have hZQ_le1 : (ebetween G {u} Q).ncard ≤ 1 := by
        by_cases hu1 : u = q₁'
        · have hsub : ebetween G {u} Q ⊆ {(q₁', q₁)} := by
            rintro ⟨w, q⟩ ⟨hw, hqQ, hq⟩
            rw [mem_singleton_iff] at hw
            rcases hZq w (mem_singleton_iff.mpr hw) q hqQ hq with ⟨hq1, hw1⟩ | ⟨_, hw2⟩
            · rw [hw1, hq1]; exact mem_singleton _
            · exact (hq12 ((hw.trans hu1).symm.trans hw2)).elim
          exact (Set.ncard_le_ncard hsub).trans (by simp)
        · have hsub : ebetween G {u} Q ⊆ {(q₂', q₂)} := by
            rintro ⟨w, q⟩ ⟨hw, hqQ, hq⟩
            rw [mem_singleton_iff] at hw
            rcases hZq w (mem_singleton_iff.mpr hw) q hqQ hq with ⟨_, hw1⟩ | ⟨hq2, hw2⟩
            · exact (hu1 (hw.symm.trans hw1)).elim
            · rw [hw2, hq2]; exact mem_singleton _
          exact (Set.ncard_le_ncard hsub).trans (by simp)
      omega
  have hXq : ∀ u ∈ X, ∀ q ∈ Q, G.Adj u q → (q = D.a ∧ u = D.a') ∨ (q = D.b ∧ u = D.b') := by
    intro u hu q hq huq
    rcases hq with rfl | rfl | rfl | rfl
    · have : u ∈ G.neighborSet D.a := huq.symm
      rw [D.hGa] at this
      rcases this with rfl | rfl | rfl
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · have : u ∈ G.neighborSet D.b := huq.symm
      rw [D.hGb] at this
      rcases this with rfl | rfl | rfl
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · exact Or.inr ⟨rfl, rfl⟩
    · have : u ∈ G.neighborSet D.c := huq.symm
      rw [D.hGc] at this
      rcases this with rfl | rfl | rfl
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · rcases hc'm with hcY | hcx | hcy
        · exact (Set.disjoint_left.mp hXY hu hcY).elim
        · exact (hxX (hcx ▸ hu)).elim
        · exact (hyX (hcy ▸ hu)).elim
    · have : u ∈ G.neighborSet D.d := huq.symm
      rw [D.hGd] at this
      rcases this with rfl | rfl | rfl
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · exact ((hXsub hu).2 (by simp [Q])).elim
      · rcases hd'm with hdY | hdx | hdy
        · exact (Set.disjoint_left.mp hXY hu hdY).elim
        · exact (hxX (hdx ▸ hu)).elim
        · exact (hyX (hdy ▸ hu)).elim
  have hYq : ∀ u ∈ Y, ∀ q ∈ Q, G.Adj u q → (q = D.c ∧ u = D.c') ∨ (q = D.d ∧ u = D.d') := by
    intro u hu q hq huq
    rcases hq with rfl | rfl | rfl | rfl
    · have : u ∈ G.neighborSet D.a := huq.symm
      rw [D.hGa] at this
      rcases this with rfl | rfl | rfl
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · rcases ha'm with haX | hax | hay
        · exact (Set.disjoint_left.mp hXY haX hu).elim
        · exact (hxY (hax ▸ hu)).elim
        · exact (hyY (hay ▸ hu)).elim
    · have : u ∈ G.neighborSet D.b := huq.symm
      rw [D.hGb] at this
      rcases this with rfl | rfl | rfl
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · rcases hb'm with hbX | hbx | hby
        · exact (Set.disjoint_left.mp hXY hbX hu).elim
        · exact (hxY (hbx ▸ hu)).elim
        · exact (hyY (hby ▸ hu)).elim
    · have : u ∈ G.neighborSet D.c := huq.symm
      rw [D.hGc] at this
      rcases this with rfl | rfl | rfl
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · have : u ∈ G.neighborSet D.d := huq.symm
      rw [D.hGd] at this
      rcases this with rfl | rfl | rfl
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · exact ((hYsub hu).2 (by simp [Q])).elim
      · exact Or.inr ⟨rfl, rfl⟩
  have heXK := he_ge2 X Y D.a D.b D.a' D.b' hXsub hYsub hXne hYne hXY hxX hyX hpart_el hnoXY hXq ha'b'
  have heYK := he_ge2 Y X D.c D.d D.c' D.d' hYsub hXsub hYne hXne hXY.symm hxY hyY
    (fun u hu => by
      rcases hpart_el u hu with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    (fun u hu v hv hadj => hnoXY v hv u hu hadj.symm) hYq hc'd'
  have hKtot : 4 ≤ (ebetween G (X ∪ Y) K).ncard := by
    rw [ebetween_union_left G hXY]; omega
  have hKle : (ebetween G (X ∪ Y) K).ncard ≤ 3 * K.ncard := by
    rw [ebetween_symm, ebetween_sum_left, Set.ncard_eq_toFinset_card']
    refine (Finset.sum_le_sum (g := fun _ => 3) fun u hu => ?_).trans ?_
    · have huK : u ∈ K := by simpa using hu
      exact (Set.ncard_le_ncard inter_subset_left).trans (hB.2.2.2 u huK.2.1).le
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact le_of_eq (congrArg (3 * Finset.card ·) (by ext v; simp))
  have hKge2 : 2 ≤ K.ncard := by omega
  have hKsub : K ⊆ {x, y} := inter_subset_left
  have hxy_ne : x ≠ y := by
    rintro rfl
    have := Set.ncard_le_ncard hKsub
    rw [Set.pair_eq_singleton, ncard_singleton] at this; omega
  have hKeq : K = {x, y} := by
    apply Set.eq_of_subset_of_ncard_le hKsub
    rw [ncard_pair hxy_ne]; exact hKge2
  have hxU : x ∈ U := (hKeq ▸ mem_insert x {y} : x ∈ K).2
  have hyU : y ∈ U := (hKeq ▸ mem_insert_of_mem x (mem_singleton y) : y ∈ K).2
  rw [hKeq] at heXK heYK
  refine ⟨
    { x := x, y := y, X := X, Y := Y, hxy := hxy_ne, hxU := hxU, hyU := hyU
      hXsub := hXsub, hYsub := hYsub, hXne := hXne, hYne := hYne, hXY := hXY
      hxX := hxX, hyX := hyX, hxY := hxY, hyY := hyY
      hpart := by
        ext u
        simp only [mem_union, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun hu => by
                 rcases hpart_el u hu with h | h | h | h
                 · exact Or.inl (Or.inl h)
                 · exact Or.inl (Or.inr h)
                 · exact Or.inr (Or.inl h)
                 · exact Or.inr (Or.inr h),
               fun h => by rcases h with (h | h) | rfl | rfl
                           · exact hXsub h
                           · exact hYsub h
                           · exact hxU
                           · exact hyU⟩
      hnoXY := hnoXY, ha' := ha'm, hb' := hb'm, hab'X := hab'X
      hc' := hc'm, hd' := hd'm, hcd'Y := hcd'Y, heX := heXK, heY := heYK }⟩

private noncomputable def not_threeConn_imp_sep {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hNC : NoCut S G) (D : SqData S G)
    (hnot : ¬ ThreeConn (S \ {D.a, D.b, D.c, D.d}) (smoothGraph G D)) :
    SepData S G D :=
  Classical.choice (exists_sepData hB hNC D hnot)

-- Helper: a 2-separator of smoothGraph G D produces a 4-edge cut separating {a,b} from {c,d}
private lemma sep_imp_fourCut {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hNC : NoCut S G) (D : SqData S G) (sep : SepData S G D) :
    ∃ L : Set V, L ⊆ S ∧ D.a ∈ L ∧ D.b ∈ L ∧ D.c ∉ L ∧ D.d ∉ L ∧
      3 ≤ L.ncard ∧ 3 ≤ (S \ L).ncard ∧ (cutEdges G L).ncard = 4 := by
  have hnd := D.hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
    ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
    ⟨hcd, hca', hcb', hcc', hcd'⟩,
    ⟨hda', hdb', hdc', hdd'⟩,
    ⟨ha'b', ha'c', ha'd'⟩,
    ⟨hb'c', hb'd'⟩,
    hc'd'⟩
  set Q : Set V := {D.a, D.b, D.c, D.d}
  set L₀ : Set V := sep.X ∪ {D.a, D.b}
  set R₀ : Set V := sep.Y ∪ {D.c, D.d}
  have hL0S : L₀ ⊆ S := by
    intro u hu
    rcases hu with huX | rfl | rfl
    · exact (sep.hXsub huX).1
    · exact hB.2.1 _ _ D.hab
    · exact hB.2.1 _ _ D.hbc
  have hR0S : R₀ ⊆ S := by
    intro u hu
    rcases hu with huY | rfl | rfl
    · exact (sep.hYsub huY).1
    · exact hB.2.1 _ _ D.hcd
    · exact hB.2.1 _ _ D.hda
  have hL0R0 : Disjoint L₀ R₀ := by
    rw [Set.disjoint_left]
    intro u huL huR
    rcases huL with huX | rfl | rfl <;> rcases huR with huY | h | h
    · exact Set.disjoint_left.mp sep.hXY huX huY
    · exact (sep.hXsub huX).2 (h ▸ by simp [Q])
    · exact (sep.hXsub huX).2 (h ▸ by simp [Q])
    · exact (sep.hYsub huY).2 (by simp [Q])
    · exact hac h
    · exact had h
    · exact (sep.hYsub huY).2 (by simp [Q])
    · exact hbc h
    · exact hbd h
  have hxL0 : sep.x ∉ L₀ := by
    rintro (h | h | h)
    · exact sep.hxX h
    · exact sep.hxU.2 (h ▸ by simp [Q])
    · exact sep.hxU.2 (h ▸ by simp [Q])
  have hyL0 : sep.y ∉ L₀ := by
    rintro (h | h | h)
    · exact sep.hyX h
    · exact sep.hyU.2 (h ▸ by simp [Q])
    · exact sep.hyU.2 (h ▸ by simp [Q])
  have hxR0 : sep.x ∉ R₀ := by
    rintro (h | h | h)
    · exact sep.hxY h
    · exact sep.hxU.2 (h ▸ by simp [Q])
    · exact sep.hxU.2 (h ▸ by simp [Q])
  have hyR0 : sep.y ∉ R₀ := by
    rintro (h | h | h)
    · exact sep.hyY h
    · exact sep.hyU.2 (h ▸ by simp [Q])
    · exact sep.hyU.2 (h ▸ by simp [Q])
  have hSpart : S = L₀ ∪ R₀ ∪ {sep.x, sep.y} := by
    ext u
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, L₀, R₀]
    constructor
    · intro huS
      by_cases huQ : u ∈ Q
      · rcases huQ with rfl | rfl | rfl | rfl <;> tauto
      · have huU : u ∈ S \ Q := ⟨huS, huQ⟩
        rw [sep.hpart] at huU
        rcases huU with (h | h) | rfl | rfl <;> tauto
    · rintro (((h | h | h) | (h | h | h)) | rfl | rfl)
      · exact (sep.hXsub h).1
      · exact h ▸ hB.2.1 _ _ D.hab
      · exact h ▸ hB.2.1 _ _ D.hbc
      · exact (sep.hYsub h).1
      · exact h ▸ hB.2.1 _ _ D.hcd
      · exact h ▸ hB.2.1 _ _ D.hda
      · exact sep.hxU.1
      · exact sep.hyU.1
  have hL03 : 3 ≤ L₀.ncard := by
    have hdisj : Disjoint sep.X {D.a, D.b} := by
      rw [Set.disjoint_left]; intro u huX huQ
      rcases huQ with rfl | rfl
      · exact (sep.hXsub huX).2 (by simp [Q])
      · exact (sep.hXsub huX).2 (by simp [Q])
    rw [ncard_union_eq hdisj, ncard_pair hab]
    have := one_le_ncard_of_nonempty sep.hXne; omega
  have hR03 : 3 ≤ R₀.ncard := by
    have hdisj : Disjoint sep.Y {D.c, D.d} := by
      rw [Set.disjoint_left]; intro u huY huQ
      rcases huQ with rfl | rfl
      · exact (sep.hYsub huY).2 (by simp [Q])
      · exact (sep.hYsub huY).2 (by simp [Q])
    rw [ncard_union_eq hdisj, ncard_pair hcd]
    have := one_le_ncard_of_nonempty sep.hYne; omega
  -- Only 2 edges between L₀ and R₀: (a, d) and (b, c)
  have heL0R0 : (ebetween G L₀ R₀).ncard = 2 := by
    have heq : ebetween G L₀ R₀ = {(D.a, D.d), (D.b, D.c)} := by
      ext ⟨u, v⟩
      simp only [ebetween, mem_setOf_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hv, huv⟩
        rcases hu with huX | rfl | rfl
        · rcases hv with hvY | rfl | rfl
          · exact (sep.hnoXY u huX v hvY huv).elim
          · have : u ∈ G.neighborSet D.c := huv.symm
            rw [D.hGc] at this
            rcases this with rfl | rfl | rfl
            · exact ((sep.hXsub huX).2 (by simp [Q])).elim
            · exact ((sep.hXsub huX).2 (by simp [Q])).elim
            · rcases sep.hc' with hcY | hcx | hcy
              · exact (Set.disjoint_left.mp sep.hXY huX hcY).elim
              · exact (sep.hxX (hcx ▸ huX)).elim
              · exact (sep.hyX (hcy ▸ huX)).elim
          · have : u ∈ G.neighborSet D.d := huv.symm
            rw [D.hGd] at this
            rcases this with rfl | rfl | rfl
            · exact ((sep.hXsub huX).2 (by simp [Q])).elim
            · exact ((sep.hXsub huX).2 (by simp [Q])).elim
            · rcases sep.hd' with hdY | hdx | hdy
              · exact (Set.disjoint_left.mp sep.hXY huX hdY).elim
              · exact (sep.hxX (hdx ▸ huX)).elim
              · exact (sep.hyX (hdy ▸ huX)).elim
        · have : v ∈ G.neighborSet D.a := huv
          rw [D.hGa] at this
          rcases this with rfl | rfl | rfl
          · exact (Set.disjoint_left.mp hL0R0 (Or.inr (Or.inr rfl)) hv).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · rcases hv with hvY | h | h
            · rcases sep.ha' with haX | hax | hay
              · exact (Set.disjoint_left.mp sep.hXY haX hvY).elim
              · exact (sep.hxY (hax ▸ hvY)).elim
              · exact (sep.hyY (hay ▸ hvY)).elim
            · exact (hca' h.symm).elim
            · exact (hda' h.symm).elim
        · have : v ∈ G.neighborSet D.b := huv
          rw [D.hGb] at this
          rcases this with rfl | rfl | rfl
          · exact (Set.disjoint_left.mp hL0R0 (Or.inr (Or.inl rfl)) hv).elim
          · exact Or.inr ⟨rfl, rfl⟩
          · rcases hv with hvY | h | h
            · rcases sep.hb' with hbX | hbx | hby
              · exact (Set.disjoint_left.mp sep.hXY hbX hvY).elim
              · exact (sep.hxY (hbx ▸ hvY)).elim
              · exact (sep.hyY (hby ▸ hvY)).elim
            · exact (hcb' h.symm).elim
            · exact (hdb' h.symm).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), D.hda.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), D.hbc⟩
    rw [heq, ncard_pair (by intro h; exact hab (Prod.mk.inj h).1)]
  -- Case split on whether G.Adj sep.x sep.y
  by_cases hxy_adj : G.Adj sep.x sep.y
  · -- Put both x, y in L
    set L : Set V := L₀ ∪ {sep.x, sep.y}
    have hLS : L ⊆ S := union_subset hL0S (by intro u hu; rcases hu with rfl | rfl; exact sep.hxU.1; exact sep.hyU.1)
    have hSL : S \ L = R₀ := by
      ext u
      simp only [mem_diff, mem_union, mem_insert_iff, mem_singleton_iff, L]
      constructor
      · intro ⟨huS, huL⟩
        rw [hSpart] at huS
        rcases huS with (h | h) | rfl | rfl
        · exact (huL (Or.inl h)).elim
        · exact h
        · exact (huL (Or.inr (Or.inl rfl))).elim
        · exact (huL (Or.inr (Or.inr rfl))).elim
      · intro huR
        refine ⟨hR0S huR, ?_⟩
        rintro (huL0 | rfl | rfl)
        · exact Set.disjoint_left.mp hL0R0 huL0 huR
        · exact hxR0 huR
        · exact hyR0 huR
    have hL3 : 3 ≤ L.ncard := hL03.trans (Set.ncard_le_ncard subset_union_left)
    have hSL3 : 3 ≤ (S \ L).ncard := by rw [hSL]; exact hR03
    -- Since x ~ y, deg(x)+deg(y)=6, and 2 edges used by x~y, plus ≥2 to X, ≥2 to Y,
    -- so e({x,y}, R₀) = 2!
    have hdeg_xy : (ebetween G {sep.x, sep.y} L₀).ncard + (ebetween G {sep.x, sep.y} R₀).ncard + 2 = 6 := by
      have hpart_xy : ∀ u ∈ ({sep.x, sep.y} : Set V),
          (G.neighborSet u ∩ L₀).ncard + (G.neighborSet u ∩ R₀).ncard + 1 = 3 := by
        intro u hu
        have huS : u ∈ S := by rcases hu with rfl | rfl; exact sep.hxU.1; exact sep.hyU.1
        have hother : (if u = sep.x then sep.y else sep.x) ∈ G.neighborSet u := by
          rcases hu with rfl | rfl
          · simp [hxy_adj]
          · simp [sep.hxy.symm, hxy_adj.symm]
        set o := if u = sep.x then sep.y else sep.x
        have hdecomp : G.neighborSet u = (G.neighborSet u ∩ L₀) ∪ (G.neighborSet u ∩ R₀) ∪ {o} := by
          ext w
          simp only [mem_union, mem_inter_iff, mem_singleton_iff, mem_neighborSet]
          constructor
          · intro hw
            have hwS := adj_mem_right hB hw
            rw [hSpart] at hwS
            rcases hwS with (h | h) | rfl | rfl
            · exact Or.inl (Or.inl ⟨hw, h⟩)
            · exact Or.inl (Or.inr ⟨hw, h⟩)
            · rcases hu with rfl | rfl
              · exact (G.ne_of_adj hw rfl).elim
              · exact Or.inr (by simp [o, sep.hxy.symm])
            · rcases hu with rfl | rfl
              · exact Or.inr (by simp [o])
              · exact (G.ne_of_adj hw rfl).elim
          · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | rfl)
            · exact hw
            · exact hw
            · exact hother
        have h3 := hB.2.2.2 u huS
        have hd1 : Disjoint (G.neighborSet u ∩ L₀) (G.neighborSet u ∩ R₀) :=
          hL0R0.mono inter_subset_right inter_subset_right
        have hd2 : Disjoint ((G.neighborSet u ∩ L₀) ∪ (G.neighborSet u ∩ R₀)) {o} := by
          rw [disjoint_singleton_right]
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · rcases hu with rfl | rfl
            · exact hyL0 (by simpa [o] using h)
            · exact hxL0 (by simpa [o, sep.hxy.symm] using h)
          · rcases hu with rfl | rfl
            · exact hyR0 (by simpa [o] using h)
            · exact hxR0 (by simpa [o, sep.hxy.symm] using h)
        rw [hdecomp, ncard_union_eq hd2, ncard_union_eq hd1, ncard_singleton] at h3
        exact h3
      rw [ebetween_insert_left G (by simpa using sep.hxy), ebetween_singleton_left,
          ebetween_insert_left G (by simpa using sep.hxy), ebetween_singleton_left]
      have hx3 := hpart_xy sep.x (Or.inl rfl)
      have hy3 := hpart_xy sep.y (Or.inr rfl)
      omega
    have heL0_ge : 2 ≤ (ebetween G {sep.x, sep.y} L₀).ncard := by
      rw [ebetween_symm]
      exact sep.heX.trans (ebetween_le_of_subset G subset_union_left subset_rfl)
    have heR0_ge : 2 ≤ (ebetween G {sep.x, sep.y} R₀).ncard := by
      rw [ebetween_symm]
      exact sep.heY.trans (ebetween_le_of_subset G subset_union_left subset_rfl)
    have hcut4 : (cutEdges G L).ncard = 4 := by
      rw [cutEdges_eq_ebetween hB hLS, hSL]
      have hdisj : Disjoint L₀ {sep.x, sep.y} := by
        rw [Set.disjoint_right]; intro u hu; rcases hu with rfl | rfl; exact hxL0; exact hyL0
      rw [ebetween_union_left G hdisj, heL0R0]
      omega
    exact ⟨L, hLS, Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl)),
      fun h => (hSL ▸ Or.inr (Or.inl rfl) : D.c ∈ S \ L).2 h,
      fun h => (hSL ▸ Or.inr (Or.inr rfl) : D.d ∈ S \ L).2 h,
      hL3, hSL3, hcut4⟩
  · -- ¬ G.Adj sep.x sep.y: put each of x, y on its majority side
    have hdeg_split : ∀ u ∈ ({sep.x, sep.y} : Set V),
        (G.neighborSet u ∩ L₀).ncard + (G.neighborSet u ∩ R₀).ncard = 3 := by
      intro u hu
      have huS : u ∈ S := by rcases hu with rfl | rfl; exact sep.hxU.1; exact sep.hyU.1
      have hdecomp : G.neighborSet u = (G.neighborSet u ∩ L₀) ∪ (G.neighborSet u ∩ R₀) := by
        ext w
        simp only [mem_union, mem_inter_iff, mem_neighborSet]
        constructor
        · intro hw
          have hwS := adj_mem_right hB hw
          rw [hSpart] at hwS
          rcases hwS with (h | h) | rfl | rfl
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr ⟨hw, h⟩
          · rcases hu with rfl | rfl
            · exact (G.ne_of_adj hw rfl).elim
            · exact (hxy_adj hw.symm).elim
          · rcases hu with rfl | rfl
            · exact (hxy_adj hw).elim
            · exact (G.ne_of_adj hw rfl).elim
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have h3 := hB.2.2.2 u huS
      have hd1 : Disjoint (G.neighborSet u ∩ L₀) (G.neighborSet u ∩ R₀) :=
        hL0R0.mono inter_subset_right inter_subset_right
      rw [hdecomp, ncard_union_eq hd1] at h3
      exact h3
    set K_L : Set V := {u ∈ ({sep.x, sep.y} : Set V) | 2 ≤ (G.neighborSet u ∩ L₀).ncard}
    set K_R : Set V := {u ∈ ({sep.x, sep.y} : Set V) | (G.neighborSet u ∩ L₀).ncard < 2}
    set L : Set V := L₀ ∪ K_L
    have hLS : L ⊆ S := union_subset hL0S (fun u hu => by rcases hu.1 with rfl | rfl; exact sep.hxU.1; exact sep.hyU.1)
    have hSL : S \ L = R₀ ∪ K_R := by
      ext u
      simp only [mem_diff, mem_union, mem_setOf_eq, mem_insert_iff, mem_singleton_iff, L, K_L, K_R]
      constructor
      · intro ⟨huS, huL⟩
        rw [hSpart] at huS
        rcases huS with (h | h) | rfl | rfl
        · exact (huL (Or.inl h)).elim
        · exact Or.inl h
        · right; exact ⟨Or.inl rfl, by by_contra hge; push_neg at hge; exact huL (Or.inr ⟨Or.inl rfl, hge⟩)⟩
        · right; exact ⟨Or.inr rfl, by by_contra hge; push_neg at hge; exact huL (Or.inr ⟨Or.inr rfl, hge⟩)⟩
      · rintro (huR | ⟨huK, hlt⟩)
        · refine ⟨hR0S huR, ?_⟩
          rintro (huL0 | ⟨huK, _⟩)
          · exact Set.disjoint_left.mp hL0R0 huL0 huR
          · rcases huK with rfl | rfl; exact hxR0 huR; exact hyR0 huR
        · refine ⟨by rcases huK with rfl | rfl; exact sep.hxU.1; exact sep.hyU.1, ?_⟩
          rintro (huL0 | ⟨_, hge⟩)
          · rcases huK with rfl | rfl; exact hxL0 huL0; exact hyL0 huL0
          · omega
    have hL3 : 3 ≤ L.ncard := hL03.trans (Set.ncard_le_ncard subset_union_left)
    have hSL3 : 3 ≤ (S \ L).ncard := by rw [hSL]; exact hR03.trans (Set.ncard_le_ncard subset_union_left)
    have hcut_ge4 : 4 ≤ (cutEdges G L).ncard :=
      cutEdges_ge_four hB hNC hLS (by omega) (by omega)
    have hcut_le4 : (cutEdges G L).ncard ≤ 4 := by
      rw [cutEdges_eq_ebetween hB hLS, hSL]
      have hdL : Disjoint L₀ K_L := by
        rw [Set.disjoint_right]; intro u hu; rcases hu.1 with rfl | rfl; exact hxL0; exact hyL0
      have hdR : Disjoint R₀ K_R := by
        rw [Set.disjoint_right]; intro u hu; rcases hu.1 with rfl | rfl; exact hxR0; exact hyR0
      rw [ebetween_union_left G hdL, ebetween_union_right G hdR, ebetween_union_right G hdR, heL0R0]
      have hKLKR : (ebetween G K_L K_R).ncard = 0 := by
        rw [ncard_eq_zero]; ext ⟨u, v⟩
        simp only [ebetween, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro hu hv huv
        rcases hu.1 with rfl | rfl <;> rcases hv.1 with rfl | rfl
        · exact G.ne_of_adj huv rfl
        · exact hxy_adj huv
        · exact hxy_adj huv.symm
        · exact G.ne_of_adj huv rfl
      have hL0KR : (ebetween G L₀ K_R).ncard ≤ K_R.ncard := by
        rw [ebetween_symm, ebetween_sum_left, Set.ncard_eq_toFinset_card']
        refine (Finset.sum_le_sum (g := fun _ => 1) fun u hu => ?_).trans ?_
        · have hu' : u ∈ K_R := by simpa using hu
          have hlt := hu'.2; omega
        · rw [Finset.sum_const, smul_eq_mul, mul_one]; exact le_of_eq (congrArg Finset.card (by ext v; simp))
      have hKLR0 : (ebetween G K_L R₀).ncard ≤ K_L.ncard := by
        rw [ebetween_sum_left, Set.ncard_eq_toFinset_card']
        refine (Finset.sum_le_sum (g := fun _ => 1) fun u hu => ?_).trans ?_
        · have hm : u ∈ K_L := by simpa using hu
          have h3 := hdeg_split u hm.1
          have hge := hm.2
          omega
        · rw [Finset.sum_const, smul_eq_mul, mul_one]; exact le_of_eq (congrArg Finset.card (by ext v; simp))
      have hKsum : K_L.ncard + K_R.ncard = 2 := by
        have hdK : Disjoint K_L K_R := by
          rw [Set.disjoint_left]; intro u h1 h2; have := h1.2; have := h2.2; omega
        have huK : K_L ∪ K_R = {sep.x, sep.y} := by
          ext u; simp only [mem_union, mem_setOf_eq, K_L, K_R]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases h2 : 2 ≤ (G.neighborSet u ∩ L₀).ncard
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr ⟨h, by omega⟩
        rw [← ncard_union_eq hdK, huK, ncard_pair sep.hxy]
      omega
    exact ⟨L, hLS, Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl)),
      fun h => (hSL ▸ Or.inl (Or.inr (Or.inl rfl)) : D.c ∈ S \ L).2 h,
      fun h => (hSL ▸ Or.inl (Or.inr (Or.inr rfl)) : D.d ∈ S \ L).2 h,
      hL3, hSL3, by omega⟩

-- Case 2: M₁ has a 2-separator AND G.Adj D.b' D.c' is impossible
private lemma case2_impossible {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hCol : ¬ Colorable S G) (hF : Free G) (hNC : NoCut S G)
    (D : SqData S G) (sep : SepData S G D) (hbc' : G.Adj D.b' D.c') : False := by
  -- Helper handling the asymmetric case b' ∈ {x,y} and c' ∈ Y
  have core : ∀ (D : SqData S G) (sep : SepData S G D),
      G.Adj D.b' D.c' → D.b' = sep.x → D.c' ∈ sep.Y → False := by
    intro D sep hadj_b'c' hb'x hc'Y
    have hnd := D.hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
    rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
      ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
      ⟨hcd, hca', hcb', hcc', hcd'⟩,
      ⟨hda', hdb', hdc', hdd'⟩,
      ⟨ha'b', ha'c', ha'd'⟩,
      ⟨hb'c', hb'd'⟩,
      hc'd'⟩
    have haa'_adj : G.Adj D.a D.a' := by rw [← mem_neighborSet, D.hGa]; simp
    have hbb'_adj : G.Adj D.b D.b' := by rw [← mem_neighborSet, D.hGb]; simp
    have hcc'_adj : G.Adj D.c D.c' := by rw [← mem_neighborSet, D.hGc]; simp
    have hdd'_adj : G.Adj D.d D.d' := by rw [← mem_neighborSet, D.hGd]; simp
    set Q : Set V := {D.a, D.b, D.c, D.d}
    have ha'X : D.a' ∈ sep.X := by
      rcases sep.hab'X with h | h
      · exact h
      · exact (sep.hxX (hb'x ▸ h)).elim
    -- Check that x = b' is NOT adjacent to y:
    -- deg(x) + deg(y) = 6, e(X,{x,y}) ≥ 2, e(Y,{x,y}) ≥ 2, and b ~ x uses 1 edge!
    have hxy_nadj : ¬ G.Adj sep.x sep.y := by
      intro hxy
      have htot : (ebetween G {sep.x, sep.y} (sep.X ∪ sep.Y)).ncard +
          (ebetween G {sep.x, sep.y} Q).ncard + 2 ≤ 6 := by
        have hx_le : (G.neighborSet sep.x ∩ (sep.X ∪ sep.Y)).ncard +
            (G.neighborSet sep.x ∩ Q).ncard + 1 ≤ 3 := by
          have hsub : (G.neighborSet sep.x ∩ (sep.X ∪ sep.Y)) ∪ (G.neighborSet sep.x ∩ Q) ∪ {sep.y} ⊆
              G.neighborSet sep.x := by
            intro w hw
            rcases hw with (⟨hw, _⟩ | ⟨hw, _⟩) | rfl
            · exact hw
            · exact hw
            · exact hxy
          have hd1 : Disjoint (G.neighborSet sep.x ∩ (sep.X ∪ sep.Y)) (G.neighborSet sep.x ∩ Q) := by
            rw [Set.disjoint_left]; rintro w ⟨_, h1 | h1⟩ ⟨_, h2⟩
            · exact (sep.hXsub h1).2 h2
            · exact (sep.hYsub h1).2 h2
          have hd2 : Disjoint ((G.neighborSet sep.x ∩ (sep.X ∪ sep.Y)) ∪ (G.neighborSet sep.x ∩ Q)) {sep.y} := by
            rw [disjoint_singleton_right]
            rintro (⟨_, h | h⟩ | ⟨_, h⟩)
            · exact sep.hyX h
            · exact sep.hyY h
            · exact sep.hyU.2 h
          have hle := Set.ncard_le_ncard hsub
          rw [ncard_union_eq hd2, ncard_union_eq hd1, ncard_singleton, hB.2.2.2 sep.x sep.hxU.1] at hle
          exact hle
        have hy_le : (G.neighborSet sep.y ∩ (sep.X ∪ sep.Y)).ncard +
            (G.neighborSet sep.y ∩ Q).ncard + 1 ≤ 3 := by
          have hsub : (G.neighborSet sep.y ∩ (sep.X ∪ sep.Y)) ∪ (G.neighborSet sep.y ∩ Q) ∪ {sep.x} ⊆
              G.neighborSet sep.y := by
            intro w hw
            rcases hw with (⟨hw, _⟩ | ⟨hw, _⟩) | rfl
            · exact hw
            · exact hw
            · exact hxy.symm
          have hd1 : Disjoint (G.neighborSet sep.y ∩ (sep.X ∪ sep.Y)) (G.neighborSet sep.y ∩ Q) := by
            rw [Set.disjoint_left]; rintro w ⟨_, h1 | h1⟩ ⟨_, h2⟩
            · exact (sep.hXsub h1).2 h2
            · exact (sep.hYsub h1).2 h2
          have hd2 : Disjoint ((G.neighborSet sep.y ∩ (sep.X ∪ sep.Y)) ∪ (G.neighborSet sep.y ∩ Q)) {sep.x} := by
            rw [disjoint_singleton_right]
            rintro (⟨_, h | h⟩ | ⟨_, h⟩)
            · exact sep.hxX h
            · exact sep.hxY h
            · exact sep.hxU.2 h
          have hle := Set.ncard_le_ncard hsub
          rw [ncard_union_eq hd2, ncard_union_eq hd1, ncard_singleton, hB.2.2.2 sep.y sep.hyU.1] at hle
          exact hle
        rw [ebetween_insert_left G (by simpa using sep.hxy), ebetween_singleton_left,
            ebetween_insert_left G (by simpa using sep.hxy), ebetween_singleton_left]
        omega
      have hge4 : 4 ≤ (ebetween G {sep.x, sep.y} (sep.X ∪ sep.Y)).ncard := by
        rw [ebetween_union_right G sep.hXY, ebetween_symm G {sep.x, sep.y} sep.X,
            ebetween_symm G {sep.x, sep.y} sep.Y]
        have := sep.heX; have := sep.heY; omega
      have hQ1 : 1 ≤ (ebetween G {sep.x, sep.y} Q).ncard :=
        ebetween_pos_of_adj G (Or.inl rfl) (by simp [Q]) (hb'x ▸ hbb'_adj.symm)
      omega
    -- Find the third neighbor w of x = b' (besides b and c')
    obtain ⟨w, hwb, hwc', hNx⟩ := exists_third_neighbor hB sep.hxU.1
      (hb'x ▸ hbb'_adj.symm) (hb'x ▸ hadj_b'c') hbc'
    have hxw : G.Adj sep.x w := by rw [← mem_neighborSet, hNx]; simp
    have hw_ne_y : w ≠ sep.y := fun h => hxy_nadj (h ▸ hxw)
    have hw_notQ : w ∉ Q := by
      rintro (rfl | rfl | rfl | rfl)
      · exact not_triangle hF D.hab hbb'_adj (hb'x ▸ hxw.symm)
      · exact hwb rfl
      · exact not_triangle hF D.hbc.symm hbb'_adj (hb'x ▸ hxw.symm)
      · have : sep.x ∈ G.neighborSet D.d := hxw.symm
        rw [D.hGd] at this
        rcases this with h | h | h
        · exact sep.hxU.2 (h ▸ by simp [Q])
        · exact sep.hxU.2 (h ▸ by simp [Q])
        · exact hb'd' (hb'x.trans h)
    have hw_XY : w ∈ sep.X ∨ w ∈ sep.Y := by
      have hwU : w ∈ S \ Q := ⟨adj_mem_right hB hxw, hw_notQ⟩
      rw [sep.hpart] at hwU
      rcases hwU with (h | h) | rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact (G.ne_of_adj hxw rfl).elim
      · exact (hw_ne_y rfl).elim
    -- Prove w ∈ sep.X (if w ∈ sep.Y, then Z = X ∪ {a, y} has cut ≤ 3!)
    have hwX : w ∈ sep.X := by
      rcases hw_XY with h | hwY
      · exact h
      · have hxX0 : (G.neighborSet sep.x ∩ sep.X).ncard = 0 := by
          rw [ncard_eq_zero, hNx]; ext u
          simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl | rfl) huX
          · exact (sep.hXsub huX).2 (by simp [Q])
          · exact Set.disjoint_left.mp sep.hXY huX hc'Y
          · exact Set.disjoint_left.mp sep.hXY huX hwY
        have hyX2 : 2 ≤ (G.neighborSet sep.y ∩ sep.X).ncard := by
          have h1 := sep.heX
          rw [← singleton_union, ebetween_union_right G (disjoint_singleton_left.mpr (by simpa using sep.hxy)),
              ebetween_singleton_right, ebetween_singleton_right, hxX0] at h1
          omega
        set Z : Set V := sep.X ∪ {D.a, sep.y}
        have hZS : Z ⊆ S := by
          intro u hu; rcases hu with huX | rfl | rfl
          · exact (sep.hXsub huX).1
          · exact hB.2.1 _ _ D.hab
          · exact sep.hyU.1
        have hZ2 : 2 ≤ Z.ncard := by
          have hay : D.a ≠ sep.y := fun h => sep.hyU.2 (h ▸ by simp [Q])
          have hsub : ({D.a, sep.y} : Set V) ⊆ Z := fun u hu => by rcases hu with rfl | rfl <;> simp [Z]
          rw [← ncard_pair hay]; exact Set.ncard_le_ncard hsub
        have hSZ2 : 2 ≤ (S \ Z).ncard := by
          have hsub : ({D.c, D.d} : Set V) ⊆ S \ Z := by
            intro u hu; rcases hu with rfl | rfl
            · refine ⟨hB.2.1 _ _ D.hcd, ?_⟩
              rintro (h | h | h)
              · exact (sep.hXsub h).2 (by simp [Q])
              · exact hac h.symm
              · exact sep.hyU.2 (h ▸ by simp [Q])
            · refine ⟨hB.2.1 _ _ D.hda, ?_⟩
              rintro (h | h | h)
              · exact (sep.hXsub h).2 (by simp [Q])
              · exact had h.symm
              · exact sep.hyU.2 (h ▸ by simp [Q])
          rw [← ncard_pair hcd]; exact Set.ncard_le_ncard hsub
        have hy_out_le1 : (ebetween G {sep.y} (S \ Z)).ncard ≤ 1 := by
          rw [ebetween_singleton_left]
          have hsub : G.neighborSet sep.y ∩ (S \ Z) ⊆ G.neighborSet sep.y \ (G.neighborSet sep.y ∩ sep.X) := by
            intro u ⟨hu, _, hunZ⟩
            exact ⟨hu, fun h => hunZ (Or.inl h.2)⟩
          have hle := Set.ncard_le_ncard hsub
          rw [Set.ncard_diff inter_subset_left, hB.2.2.2 sep.y sep.hyU.1] at hle
          omega
        have hcut_le3 : (cutEdges G Z).ncard ≤ 3 := by
          have hsub : cutEdges G Z ⊆ {(D.a, D.b), (D.a, D.d)} ∪ ebetween G {sep.y} (S \ Z) := by
            rintro ⟨u, v⟩ ⟨huZ, hvnZ, huv⟩
            rcases huZ with huX | rfl | rfl
            · have hvS := adj_mem_right hB huv
              by_cases hvQ : v ∈ Q
              · rcases hvQ with rfl | rfl | rfl | rfl
                · exact (hvnZ (by simp [Z])).elim
                · have : u ∈ G.neighborSet D.b := huv.symm
                  rw [D.hGb] at this
                  rcases this with rfl | rfl | rfl
                  · exact ((sep.hXsub huX).2 (by simp [Q])).elim
                  · exact ((sep.hXsub huX).2 (by simp [Q])).elim
                  · exact (sep.hxX (hb'x ▸ huX)).elim
                · have : u ∈ G.neighborSet D.c := huv.symm
                  rw [D.hGc] at this
                  rcases this with rfl | rfl | rfl
                  · exact ((sep.hXsub huX).2 (by simp [Q])).elim
                  · exact ((sep.hXsub huX).2 (by simp [Q])).elim
                  · exact (Set.disjoint_left.mp sep.hXY huX hc'Y).elim
                · have : u ∈ G.neighborSet D.d := huv.symm
                  rw [D.hGd] at this
                  rcases this with rfl | rfl | rfl
                  · exact ((sep.hXsub huX).2 (by simp [Q])).elim
                  · exact ((sep.hXsub huX).2 (by simp [Q])).elim
                  · rcases sep.hd' with hdY | hdx | hdy
                    · exact (Set.disjoint_left.mp sep.hXY huX hdY).elim
                    · exact (sep.hxX (hdx ▸ huX)).elim
                    · exact (sep.hyX (hdy ▸ huX)).elim
              · have hvU : v ∈ S \ Q := ⟨hvS, hvQ⟩
                rw [sep.hpart] at hvU
                rcases hvU with (h | h) | rfl | rfl
                · exact (hvnZ (Or.inl h)).elim
                · exact (sep.hnoXY u huX v h huv).elim
                · have : u ∈ G.neighborSet sep.x ∩ sep.X := ⟨huv.symm, huX⟩
                  have hne0 : (G.neighborSet sep.x ∩ sep.X).ncard ≠ 0 := by
                    have := one_le_ncard_of_nonempty ⟨u, this⟩; omega
                  exact (hne0 hxX0).elim
                · exact (hvnZ (by simp [Z])).elim
            · have : v ∈ G.neighborSet D.a := huv
              rw [D.hGa] at this
              rcases this with rfl | rfl | rfl
              · exact Or.inl (mem_insert _ _)
              · exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
              · exact (hvnZ (Or.inl ha'X)).elim
            · exact Or.inr ⟨rfl, ⟨adj_mem_right hB huv, hvnZ⟩, huv⟩
          have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
          have hp2 : ({(D.a, D.b), (D.a, D.d)} : Set (V × V)).ncard = 2 :=
            ncard_pair (fun h => hbd (Prod.mk.inj h).2)
          omega
        have := cutEdges_ge_four hB hNC hZS hZ2 hSZ2
        omega

    -- Now w ∈ sep.X! So e(X, x) = 1 and e(Y, x) = 1.
    have hxX1 : (G.neighborSet sep.x ∩ sep.X).ncard = 1 := by
      have heq : G.neighborSet sep.x ∩ sep.X = {w} := by
        rw [hNx]; ext u
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, huX⟩
          · exact ((sep.hXsub huX).2 (by simp [Q])).elim
          · exact (Set.disjoint_left.mp sep.hXY huX hc'Y).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hwX⟩
      rw [heq, ncard_singleton]
    have hxY1 : (G.neighborSet sep.x ∩ sep.Y).ncard = 1 := by
      have heq : G.neighborSet sep.x ∩ sep.Y = {D.c'} := by
        rw [hNx]; ext u
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, huY⟩
          · exact ((sep.hYsub huY).2 (by simp [Q])).elim
          · rfl
          · exact (Set.disjoint_left.mp sep.hXY hwX huY).elim
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hc'Y⟩
      rw [heq, ncard_singleton]
    have hyX_ge1 : 1 ≤ (G.neighborSet sep.y ∩ sep.X).ncard := by
      have h1 := sep.heX
      rw [← singleton_union, ebetween_union_right G (disjoint_singleton_left.mpr (by simpa using sep.hxy)),
          ebetween_singleton_right, ebetween_singleton_right, hxX1] at h1
      omega
    have hyY_ge1 : 1 ≤ (G.neighborSet sep.y ∩ sep.Y).ncard := by
      have h1 := sep.heY
      rw [← singleton_union, ebetween_union_right G (disjoint_singleton_left.mpr (by simpa using sep.hxy)),
          ebetween_singleton_right, ebetween_singleton_right, hxY1] at h1
      omega
    have hy_sum : (G.neighborSet sep.y ∩ sep.X).ncard + (G.neighborSet sep.y ∩ sep.Y).ncard +
        (G.neighborSet sep.y ∩ Q).ncard ≤ 3 := by
      have hsub : (G.neighborSet sep.y ∩ sep.X) ∪ (G.neighborSet sep.y ∩ sep.Y) ∪
          (G.neighborSet sep.y ∩ Q) ⊆ G.neighborSet sep.y :=
        union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
      have hd1 : Disjoint (G.neighborSet sep.y ∩ sep.X) (G.neighborSet sep.y ∩ sep.Y) :=
        sep.hXY.mono inter_subset_right inter_subset_right
      have hd2 : Disjoint ((G.neighborSet sep.y ∩ sep.X) ∪ (G.neighborSet sep.y ∩ sep.Y))
          (G.neighborSet sep.y ∩ Q) := by
        rw [Set.disjoint_left]; rintro u (⟨_, h⟩ | ⟨_, h⟩) ⟨_, hq⟩
        · exact (sep.hXsub h).2 hq
        · exact (sep.hYsub h).2 hq
      have hle := Set.ncard_le_ncard hsub
      rw [ncard_union_eq hd2, ncard_union_eq hd1, hB.2.2.2 sep.y sep.hyU.1] at hle
      exact hle
    -- Split on e(X, y) = 1 vs e(X, y) = 2
    have hcase : (G.neighborSet sep.y ∩ sep.X).ncard = 1 ∨
        ((G.neighborSet sep.y ∩ sep.X).ncard = 2 ∧
         (G.neighborSet sep.y ∩ sep.Y).ncard = 1 ∧
         (G.neighborSet sep.y ∩ Q).ncard = 0) := by omega
    rcases hcase with hyX1 | ⟨hyX2, hyY1, hyQ0⟩
    · -- Subcase 2a: e(X, y) = 1 => |∂X| ≤ 3 => |X| = 1 => X = {a'} => w = a' => a' ~ b' ∧ b' ~ c'!
      have hXcut_le3 : (cutEdges G sep.X).ncard ≤ 3 := by
        have hsub : cutEdges G sep.X ⊆ {(D.a', D.a)} ∪ ebetween G sep.X {sep.x} ∪ ebetween G sep.X {sep.y} := by
          rintro ⟨u, v⟩ ⟨huX, hvnX, huv⟩
          have hvS := adj_mem_right hB huv
          by_cases hvQ : v ∈ Q
          · rcases hvQ with rfl | rfl | rfl | rfl
            · have : u ∈ G.neighborSet D.a := huv.symm
              rw [D.hGa] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact Or.inl (Or.inl (mem_singleton _))
            · have : u ∈ G.neighborSet D.b := huv.symm
              rw [D.hGb] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact (sep.hxX (hb'x ▸ huX)).elim
            · have : u ∈ G.neighborSet D.c := huv.symm
              rw [D.hGc] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact (Set.disjoint_left.mp sep.hXY huX hc'Y).elim
            · have : u ∈ G.neighborSet D.d := huv.symm
              rw [D.hGd] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · exact ((sep.hXsub huX).2 (by simp [Q])).elim
              · rcases sep.hd' with hdY | hdx | hdy
                · exact (Set.disjoint_left.mp sep.hXY huX hdY).elim
                · exact (sep.hxX (hdx ▸ huX)).elim
                · exact (sep.hyX (hdy ▸ huX)).elim
          · have hvU : v ∈ S \ Q := ⟨hvS, hvQ⟩
            rw [sep.hpart] at hvU
            rcases hvU with (h | h) | rfl | rfl
            · exact (hvnX h).elim
            · exact (sep.hnoXY u huX v h huv).elim
            · exact Or.inl (Or.inr ⟨huX, rfl, huv⟩)
            · exact Or.inr ⟨huX, rfl, huv⟩
        have hle := (Set.ncard_le_ncard hsub).trans
          ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
        rw [ncard_singleton, ebetween_singleton_right, ebetween_singleton_right, hxX1, hyX1] at hle
        exact hle
      have hX1 : sep.X.ncard = 1 := by
        have h1 := one_le_ncard_of_nonempty sep.hXne
        by_contra hne1
        have hX2 : 2 ≤ sep.X.ncard := by omega
        have hC2 : 2 ≤ (S \ sep.X).ncard := by
          have hsub : ({D.a, D.b} : Set V) ⊆ S \ sep.X := by
            intro u hu; rcases hu with rfl | rfl
            · exact ⟨hB.2.1 _ _ D.hab, fun h => (sep.hXsub h).2 (by simp [Q])⟩
            · exact ⟨hB.2.1 _ _ D.hbc, fun h => (sep.hXsub h).2 (by simp [Q])⟩
          rw [← ncard_pair hab]; exact Set.ncard_le_ncard hsub
        have := cutEdges_ge_four hB hNC (sep.hXsub.trans diff_subset) hX2 hC2
        omega
      rw [Set.ncard_eq_one] at hX1
      obtain ⟨u₀, hu₀⟩ := hX1
      have hwa' : w = D.a' := by
        have h1 : w = u₀ := by simpa [hu₀] using hwX
        have h2 : D.a' = u₀ := by simpa [hu₀] using ha'X
        exact h1.trans h2.symm
      exact not_adj_adj_outside hB hCol hF hNC D (hb'x ▸ hwa' ▸ hxw.symm) hadj_b'c'
    · -- Subcase 2b: e(X, y) = 2, e(Y, y) = 1, e(Q, y) = 0 => Z = Y \ {c'} has cut ≤ 3!
      have hd'Y : D.d' ∈ sep.Y := by
        rcases sep.hd' with h | h | h
        · exact h
        · exact (hb'd' (hb'x.trans h.symm)).elim
        · have : D.d ∈ G.neighborSet sep.y ∩ Q := ⟨h ▸ hdd'_adj.symm, by simp [Q]⟩
          have hne0 : (G.neighborSet sep.y ∩ Q).ncard ≠ 0 := by
            have := one_le_ncard_of_nonempty ⟨D.d, this⟩; omega
          exact (hne0 hyQ0).elim
      set Z : Set V := sep.Y \ {D.c'}
      have hd'Z : D.d' ∈ Z := ⟨hd'Y, hc'd'.symm⟩
      have hZS : Z ⊆ S := diff_subset.trans (sep.hYsub.trans diff_subset)
      -- c' already has neighbors c and x (both outside Z), so at most 1 neighbor in Z
      have hc'Z_le1 : (G.neighborSet D.c' ∩ Z).ncard ≤ 1 := by
        have hsub' : ({D.c, sep.x} : Set V) ⊆ G.neighborSet D.c' := by
          intro u hu; rcases hu with rfl | rfl; exact hcc'_adj.symm; exact (hb'x ▸ hadj_b'c').symm
        have hsub2 : G.neighborSet D.c' ∩ Z ⊆ G.neighborSet D.c' \ {D.c, sep.x} := by
          intro u ⟨hu, huZ⟩
          refine ⟨hu, ?_⟩
          rintro (rfl | rfl)
          · exact (sep.hYsub huZ.1).2 (by simp [Q])
          · exact sep.hxY huZ.1
        have hle := Set.ncard_le_ncard hsub2
        have hcx_ne : D.c ≠ sep.x := fun h => sep.hxU.2 (h ▸ by simp [Q])
        rw [Set.ncard_diff hsub', hB.2.2.2 D.c' (sep.hYsub hc'Y).1, ncard_pair hcx_ne] at hle
        omega
      have hZcut_le3 : (cutEdges G Z).ncard ≤ 3 := by
        have hsub : cutEdges G Z ⊆ {(D.d', D.d)} ∪ ebetween G Z {D.c'} ∪ ebetween G Z {sep.y} := by
          rintro ⟨u, v⟩ ⟨huZ, hvnZ, huv⟩
          have huY : u ∈ sep.Y := huZ.1
          have hvS := adj_mem_right hB huv
          by_cases hvQ : v ∈ Q
          · rcases hvQ with rfl | rfl | rfl | rfl
            · have : u ∈ G.neighborSet D.a := huv.symm
              rw [D.hGa] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact (Set.disjoint_left.mp sep.hXY ha'X huY).elim
            · have : u ∈ G.neighborSet D.b := huv.symm
              rw [D.hGb] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact (sep.hxY (hb'x ▸ huY)).elim
            · have : u ∈ G.neighborSet D.c := huv.symm
              rw [D.hGc] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact (huZ.2 rfl).elim
            · have : u ∈ G.neighborSet D.d := huv.symm
              rw [D.hGd] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact Or.inl (Or.inl (mem_singleton _))
          · have hvU : v ∈ S \ Q := ⟨hvS, hvQ⟩
            rw [sep.hpart] at hvU
            rcases hvU with (h | h) | rfl | rfl
            · exact (sep.hnoXY v h u huY huv.symm).elim
            · by_cases hvc' : v = D.c'
              · exact Or.inl (Or.inr ⟨huZ, hvc', huv⟩)
              · exact (hvnZ ⟨h, hvc'⟩).elim
            · have : u ∈ G.neighborSet sep.x := huv.symm
              rw [hNx] at this
              rcases this with rfl | rfl | rfl
              · exact ((sep.hYsub huY).2 (by simp [Q])).elim
              · exact (huZ.2 rfl).elim
              · exact (Set.disjoint_left.mp sep.hXY hwX huY).elim
            · exact Or.inr ⟨huZ, rfl, huv⟩
        have hle := (Set.ncard_le_ncard hsub).trans
          ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
        have hyZ_le1 : (ebetween G Z {sep.y}).ncard ≤ 1 := by
          rw [ebetween_singleton_right]
          exact (Set.ncard_le_ncard (inter_subset_inter_right _ diff_subset)).trans hyY1.le
        rw [ncard_singleton, ebetween_singleton_right] at hle
        omega
      have hZ1 : Z.ncard = 1 := by
        have h1 := one_le_ncard_of_nonempty ⟨D.d', hd'Z⟩
        by_contra hne1
        have hZ2 : 2 ≤ Z.ncard := by omega
        have hC2 : 2 ≤ (S \ Z).ncard := by
          have hsub : ({D.a, D.b} : Set V) ⊆ S \ Z := by
            intro u hu; rcases hu with rfl | rfl
            · exact ⟨hB.2.1 _ _ D.hab, fun h => (sep.hYsub h.1).2 (by simp [Q])⟩
            · exact ⟨hB.2.1 _ _ D.hbc, fun h => (sep.hYsub h.1).2 (by simp [Q])⟩
          rw [← ncard_pair hab]; exact Set.ncard_le_ncard hsub
        have := cutEdges_ge_four hB hNC hZS hZ2 hC2
        omega
      rw [Set.ncard_eq_one] at hZ1
      obtain ⟨u₀, hu₀⟩ := hZ1
      have hZeq : Z = {D.d'} := by
        have : D.d' = u₀ := by simpa [hu₀] using hd'Z
        rw [hu₀, ← this]
      -- d' has degree 3, and all its neighbors must be in {d, c', y} => d' ~ c'!
      have hd'c' : G.Adj D.d' D.c' := by
        by_contra hnadj
        have hsub : G.neighborSet D.d' ⊆ {D.d, sep.y} := by
          intro v hv
          have hvS := adj_mem_right hB hv
          by_cases hvQ : v ∈ Q
          · rcases hvQ with rfl | rfl | rfl | rfl
            · have : D.d' ∈ G.neighborSet D.a := hv.symm
              rw [D.hGa] at this
              rcases this with h | h | h
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact (ha'd' h.symm).elim
            · have : D.d' ∈ G.neighborSet D.b := hv.symm
              rw [D.hGb] at this
              rcases this with h | h | h
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact (hb'd' h.symm).elim
            · have : D.d' ∈ G.neighborSet D.c := hv.symm
              rw [D.hGc] at this
              rcases this with h | h | h
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact (hc'd' h.symm).elim
            · exact Or.inl rfl
          · have hvU : v ∈ S \ Q := ⟨hvS, hvQ⟩
            rw [sep.hpart] at hvU
            rcases hvU with (h | h) | rfl | rfl
            · exact (sep.hnoXY v h D.d' hd'Y hv.symm).elim
            · by_cases hvc' : v = D.c'
              · exact (hnadj (hvc' ▸ hv)).elim
              · have hvZ : v ∈ Z := ⟨h, hvc'⟩
                rw [hZeq, mem_singleton_iff] at hvZ
                exact (G.ne_of_adj (hvZ ▸ hv) rfl).elim
            · have : D.d' ∈ G.neighborSet sep.x := hv.symm
              rw [hNx] at this
              rcases this with h | h | h
              · exact ((sep.hYsub hd'Y).2 (h ▸ by simp [Q])).elim
              · exact (hc'd' h.symm).elim
              · exact (Set.disjoint_left.mp sep.hXY (h ▸ hwX) hd'Y).elim
            · exact Or.inr rfl
        have hle := Set.ncard_le_ncard hsub
        have hdy : D.d ≠ sep.y := fun h => sep.hyU.2 (h ▸ by simp [Q])
        rw [hB.2.2.2 D.d' (sep.hYsub hd'Y).1, ncard_pair hdy] at hle
        omega
      -- Now b' ~ c' and c' ~ d', contradicting not_adj_adj_outside on rot(D)!
      exact not_adj_adj_outside hB hCol hF hNC (sqData_rot D) hadj_b'c' hd'c'.symm
  -- Now reduce general case of b' ~ c' to core!
  -- At least one of b', c' is in {x, y} since no edges between X and Y.
  have hnot_both : ¬ (D.b' ∈ ({sep.x, sep.y} : Set V) ∧ D.c' ∈ ({sep.x, sep.y} : Set V)) := by
    rintro ⟨hbK, hcK⟩
    have hxy_adj : G.Adj sep.x sep.y := by
      rcases hbK with hbx | hby <;> rcases hcK with hcx | hcy
      · exact (G.ne_of_adj (hcx ▸ hbx ▸ hbc') rfl).elim
      · exact hbx ▸ hcy ▸ hbc'
      · exact (hby ▸ hcx ▸ hbc').symm
      · exact (G.ne_of_adj (hcy ▸ hby ▸ hbc') rfl).elim
    set Q : Set V := {D.a, D.b, D.c, D.d}
    have hbb'_adj : G.Adj D.b D.b' := by rw [← mem_neighborSet, D.hGb]; simp
    have hcc'_adj : G.Adj D.c D.c' := by rw [← mem_neighborSet, D.hGc]; simp
    have hQ1 : 1 ≤ (ebetween G {sep.x, sep.y} Q).ncard :=
      ebetween_pos_of_adj G hbK (by simp [Q]) hbb'_adj.symm
    have htot : (ebetween G {sep.x, sep.y} (sep.X ∪ sep.Y)).ncard +
        (ebetween G {sep.x, sep.y} Q).ncard + 2 ≤ 6 := by
      have h1 : ∀ u ∈ ({sep.x, sep.y} : Set V),
          (G.neighborSet u ∩ (sep.X ∪ sep.Y)).ncard + (G.neighborSet u ∩ Q).ncard + 1 ≤ 3 := by
        intro u hu
        set o := if u = sep.x then sep.y else sep.x
        have huo : G.Adj u o := by rcases hu with rfl | rfl; simp [o, hxy_adj]; simp [o, sep.hxy.symm, hxy_adj.symm]
        have hsub : (G.neighborSet u ∩ (sep.X ∪ sep.Y)) ∪ (G.neighborSet u ∩ Q) ∪ {o} ⊆ G.neighborSet u := by
          intro w hw; rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | rfl; exact h; exact h; exact huo
        have hd1 : Disjoint (G.neighborSet u ∩ (sep.X ∪ sep.Y)) (G.neighborSet u ∩ Q) := by
          rw [Set.disjoint_left]; rintro w ⟨_, h1 | h1⟩ ⟨_, h2⟩
          · exact (sep.hXsub h1).2 h2
          · exact (sep.hYsub h1).2 h2
        have hd2 : Disjoint ((G.neighborSet u ∩ (sep.X ∪ sep.Y)) ∪ (G.neighborSet u ∩ Q)) {o} := by
          rw [disjoint_singleton_right]
          rintro (⟨_, h | h⟩ | ⟨_, h⟩)
          · rcases hu with rfl | rfl; exact sep.hyX (by simpa [o] using h); exact sep.hxX (by simpa [o, sep.hxy.symm] using h)
          · rcases hu with rfl | rfl; exact sep.hyY (by simpa [o] using h); exact sep.hxY (by simpa [o, sep.hxy.symm] using h)
          · rcases hu with rfl | rfl; exact sep.hyU.2 (by simpa [o, Q] using h); exact sep.hxU.2 (by simpa [o, Q, sep.hxy.symm] using h)
        have hle := Set.ncard_le_ncard hsub
        have huS : u ∈ S := by rcases hu with rfl | rfl; exact sep.hxU.1; exact sep.hyU.1
        rw [ncard_union_eq hd2, ncard_union_eq hd1, ncard_singleton, hB.2.2.2 u huS] at hle
        exact hle
      rw [ebetween_insert_left G (by simpa using sep.hxy), ebetween_singleton_left,
          ebetween_insert_left G (by simpa using sep.hxy), ebetween_singleton_left]
      have hx3 := h1 sep.x (Or.inl rfl)
      have hy3 := h1 sep.y (Or.inr rfl)
      omega
    have hge4 : 4 ≤ (ebetween G {sep.x, sep.y} (sep.X ∪ sep.Y)).ncard := by
      rw [ebetween_union_right G sep.hXY, ebetween_symm G {sep.x, sep.y} sep.X,
          ebetween_symm G {sep.x, sep.y} sep.Y]
      have := sep.heX; have := sep.heY; omega
    omega
  -- Helper to swap x and y in SepData
  let swapXY (D : SqData S G) (sep : SepData S G D) : SepData S G D :=
    { x := sep.y, y := sep.x, X := sep.X, Y := sep.Y
      hxy := sep.hxy.symm, hxU := sep.hyU, hyU := sep.hxU
      hXsub := sep.hXsub, hYsub := sep.hYsub, hXne := sep.hXne, hYne := sep.hYne
      hXY := sep.hXY, hxX := sep.hyX, hyX := sep.hxX, hxY := sep.hyY, hyY := sep.hxY
      hpart := by rw [sep.hpart, pair_comm]
      hnoXY := sep.hnoXY
      ha' := by simpa [pair_comm] using sep.ha'
      hb' := by simpa [pair_comm] using sep.hb'
      hab'X := sep.hab'X
      hc' := by simpa [pair_comm] using sep.hc'
      hd' := by simpa [pair_comm] using sep.hd'
      hcd'Y := sep.hcd'Y
      heX := by simpa [pair_comm] using sep.heX
      heY := by simpa [pair_comm] using sep.heY }
  -- Helper to flip (a, b, c, d) -> (d, c, b, a) and swap X <-> Y
  let flipD (D : SqData S G) : SqData S G :=
    { a := D.d, b := D.c, c := D.b, d := D.a
      a' := D.d', b' := D.c', c' := D.b', d' := D.a'
      hab := D.hcd.symm, hbc := D.hbc.symm, hcd := D.hab.symm, hda := D.hda.symm
      hGa := by rw [D.hGd]; ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      hGb := by rw [D.hGc]; ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      hGc := by rw [D.hGb]; ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      hGd := by rw [D.hGa]; ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      hnd := by
        have hnd := D.hnd
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
        rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
          ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
          ⟨hcd, hca', hcb', hcc', hcd'⟩,
          ⟨hda', hdb', hdc', hdd'⟩,
          ⟨ha'b', ha'c', ha'd'⟩,
          ⟨hb'c', hb'd'⟩,
          hc'd'⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hcd.symm, hbd.symm, had.symm, hdd', hdc', hdb', hda'⟩,
          ⟨hbc.symm, hac.symm, hcd', hcc', hcb', hca'⟩,
          ⟨hab.symm, hbd', hbc', hbb', hba'⟩,
          ⟨had', hac', hab', haa'⟩,
          ⟨hc'd'.symm, hb'd'.symm, ha'd'.symm⟩,
          ⟨hb'c'.symm, ha'c'.symm⟩,
          ha'b'.symm⟩ }
  let flipSep (D : SqData S G) (sep : SepData S G D) : SepData S G (flipD D) := by
    have hQeq : ({(flipD D).a, (flipD D).b, (flipD D).c, (flipD D).d} : Set V) =
        {D.a, D.b, D.c, D.d} := by
      ext u; simp only [flipD, mem_insert_iff, mem_singleton_iff]; tauto
    exact
      { x := sep.x, y := sep.y, X := sep.Y, Y := sep.X
        hxy := sep.hxy
        hxU := hQeq.symm ▸ sep.hxU
        hyU := hQeq.symm ▸ sep.hyU
        hXsub := hQeq.symm ▸ sep.hYsub
        hYsub := hQeq.symm ▸ sep.hXsub
        hXne := sep.hYne, hYne := sep.hXne
        hXY := sep.hXY.symm
        hxX := sep.hxY, hyX := sep.hyY, hxY := sep.hxX, hyY := sep.hyX
        hpart := by rw [hQeq, sep.hpart, union_comm sep.Y sep.X]
        hnoXY := fun u hu v hv hadj => sep.hnoXY v hv u hu hadj.symm
        ha' := sep.hd', hb' := sep.hc'
        hab'X := sep.hcd'Y.symm
        hc' := sep.hb', hd' := sep.ha'
        hcd'Y := sep.hab'X.symm
        heX := sep.heY, heY := sep.heX }
  rcases sep.hb' with hbX | hbx | hby
  · rcases sep.hc' with hcY | hcx | hcy
    · exact sep.hnoXY D.b' hbX D.c' hcY hbc'
    · exact core (flipD D) (flipSep D sep) hbc'.symm hcx hbX
    · exact core (flipD D) (swapXY (flipD D) (flipSep D sep)) hbc'.symm hcy hbX
  · rcases sep.hc' with hcY | hcx | hcy
    · exact core D sep hbc' hbx hcY
    · exact hnot_both ⟨Or.inl hbx, Or.inl hcx⟩
    · exact hnot_both ⟨Or.inl hbx, Or.inr hcy⟩
  · rcases sep.hc' with hcY | hcx | hcy
    · exact core D (swapXY D sep) hbc' hby hcY
    · exact hnot_both ⟨Or.inr hby, Or.inl hcx⟩
    · exact hnot_both ⟨Or.inr hby, Or.inr hcy⟩

-- Case 3: Crossing 4-edge cuts separating {a,b}/{c,d} and {b,c}/{d,a} is impossible
private lemma case3_impossible {S : Set V} {G : SimpleGraph V}
    (hB : Base S G) (hCol : ¬ Colorable S G) (hF : Free G) (hNC : NoCut S G)
    (D : SqData S G)
    {L₁ L₂ : Set V}
    (hL1S : L₁ ⊆ S) (ha1 : D.a ∈ L₁) (hb1 : D.b ∈ L₁) (hc1 : D.c ∉ L₁) (hd1 : D.d ∉ L₁)
    (hL13 : 3 ≤ L₁.ncard) (hR13 : 3 ≤ (S \ L₁).ncard) (hcut1 : (cutEdges G L₁).ncard = 4)
    (hL2S : L₂ ⊆ S) (hb2 : D.b ∈ L₂) (hc2 : D.c ∈ L₂) (hd2 : D.d ∉ L₂) (ha2 : D.a ∉ L₂)
    (hL23 : 3 ≤ L₂.ncard) (hR23 : 3 ≤ (S \ L₂).ncard) (hcut2 : (cutEdges G L₂).ncard = 4) :
    False := by
  set A : Set V := L₁ ∩ L₂
  set B : Set V := L₁ \ L₂
  set C : Set V := L₂ \ L₁
  set E : Set V := S \ (L₁ ∪ L₂)
  have hbA : D.b ∈ A := ⟨hb1, hb2⟩
  have haB : D.a ∈ B := ⟨ha1, ha2⟩
  have hcC : D.c ∈ C := ⟨hc2, hc1⟩
  have hdE : D.d ∈ E := ⟨hB.2.1 _ _ D.hda, fun h => h.elim hd1 hd2⟩
  have hAS : A ⊆ S := inter_subset_left.trans hL1S
  have hBS : B ⊆ S := diff_subset.trans hL1S
  have hCS : C ⊆ S := diff_subset.trans hL2S
  have hES : E ⊆ S := diff_subset
  have hdAB : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hdAC : Disjoint A C := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
  have hdAE : Disjoint A E := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 (Or.inl h1.1)
  have hdBC : Disjoint B C := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
  have hdBE : Disjoint B E := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 (Or.inl h1.1)
  have hdCE : Disjoint C E := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 (Or.inr h1.1)
  have hL1eq : L₁ = A ∪ B := by ext u; simp only [A, B, mem_union, mem_inter_iff, mem_diff]; tauto
  have hR1eq : S \ L₁ = C ∪ E := by
    ext u; simp only [C, E, mem_union, mem_diff]
    exact ⟨fun ⟨huS, hu1⟩ => by by_cases hu2 : u ∈ L₂ <;> [exact Or.inl ⟨hu2, hu1⟩; exact Or.inr ⟨huS, fun h => h.elim hu1 hu2⟩],
           fun h => h.elim (fun ⟨hu2, hu1⟩ => ⟨hL2S hu2, hu1⟩) (fun ⟨huS, hu12⟩ => ⟨huS, fun hu1 => hu12 (Or.inl hu1)⟩)⟩
  have hL2eq : L₂ = A ∪ C := by ext u; simp only [A, C, mem_union, mem_inter_iff, mem_diff]; tauto
  have hR2eq : S \ L₂ = B ∪ E := by
    ext u; simp only [B, E, mem_union, mem_diff]
    exact ⟨fun ⟨huS, hu2⟩ => by by_cases hu1 : u ∈ L₁ <;> [exact Or.inl ⟨hu1, hu2⟩; exact Or.inr ⟨huS, fun h => h.elim hu1 hu2⟩],
           fun h => h.elim (fun ⟨hu1, hu2⟩ => ⟨hL1S hu1, hu2⟩) (fun ⟨huS, hu12⟩ => ⟨huS, fun hu2 => hu12 (Or.inr hu2)⟩)⟩
  have hSAeq : S \ A = B ∪ C ∪ E := by
    ext u; simp only [A, B, C, E, mem_union, mem_diff, mem_inter_iff]
    constructor
    · intro ⟨huS, h⟩
      by_cases h1 : u ∈ L₁ <;> by_cases h2 : u ∈ L₂
      · exact (h ⟨h1, h2⟩).elim
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · exact Or.inr ⟨huS, fun hu => hu.elim h1 h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | ⟨huS, h12⟩)
      · exact ⟨hL1S h1, fun h => h2 h.2⟩
      · exact ⟨hL2S h2, fun h => h1 h.1⟩
      · exact ⟨huS, fun h => h12 (Or.inl h.1)⟩
  have hSBeq : S \ B = A ∪ C ∪ E := by
    ext u; simp only [A, B, C, E, mem_union, mem_diff, mem_inter_iff]
    constructor
    · intro ⟨huS, h⟩
      by_cases h1 : u ∈ L₁ <;> by_cases h2 : u ∈ L₂
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact (h ⟨h1, h2⟩).elim
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · exact Or.inr ⟨huS, fun hu => hu.elim h1 h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | ⟨huS, h12⟩)
      · exact ⟨hL1S h1, fun h => h.2 h2⟩
      · exact ⟨hL2S h2, fun h => h1 h.1⟩
      · exact ⟨huS, fun h => h12 (Or.inl h.1)⟩
  have hSCeq : S \ C = A ∪ B ∪ E := by
    ext u; simp only [A, B, C, E, mem_union, mem_diff, mem_inter_iff]
    constructor
    · intro ⟨huS, h⟩
      by_cases h1 : u ∈ L₁ <;> by_cases h2 : u ∈ L₂
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact (h ⟨h2, h1⟩).elim
      · exact Or.inr ⟨huS, fun hu => hu.elim h1 h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨huS, h12⟩)
      · exact ⟨hL1S h1, fun h => h.2 h1⟩
      · exact ⟨hL1S h1, fun h => h.2 h1⟩
      · exact ⟨huS, fun h => h12 (Or.inr h.1)⟩
  have hSEeq : S \ E = A ∪ B ∪ C := by
    ext u; simp only [A, B, C, E, mem_union, mem_diff, mem_inter_iff]
    constructor
    · intro ⟨huS, h⟩
      by_cases h1 : u ∈ L₁ <;> by_cases h2 : u ∈ L₂
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨h2, h1⟩
      · exact (h ⟨huS, fun hu => hu.elim h1 h2⟩).elim
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h2, h1⟩)
      · exact ⟨hL1S h1, fun h => h.2 (Or.inl h1)⟩
      · exact ⟨hL1S h1, fun h => h.2 (Or.inl h1)⟩
      · exact ⟨hL2S h2, fun h => h.2 (Or.inr h2)⟩
  -- Edge counts between corners
  set eAB := (ebetween G A B).ncard
  set eAC := (ebetween G A C).ncard
  set eAE := (ebetween G A E).ncard
  set eBC := (ebetween G B C).ncard
  set eBE := (ebetween G B E).ncard
  set eCE := (ebetween G C E).ncard
  have heAB1 : 1 ≤ eAB := ebetween_pos_of_adj G hbA haB D.hab.symm
  have heAC1 : 1 ≤ eAC := ebetween_pos_of_adj G hbA hcC D.hbc
  have heBE1 : 1 ≤ eBE := ebetween_pos_of_adj G haB hdE D.hda.symm
  have heCE1 : 1 ≤ eCE := ebetween_pos_of_adj G hcC hdE D.hcd
  have hcut1_eq : eAC + eAE + eBC + eBE = 4 := by
    rw [← hcut1, cutEdges_eq_ebetween hB hL1S, hR1eq, hL1eq,
        ebetween_union_left G hdAB, ebetween_union_right G hdCE, ebetween_union_right G hdCE]
    omega
  have hcut2_eq : eAB + eAE + eBC + eCE = 4 := by
    rw [← hcut2, cutEdges_eq_ebetween hB hL2S, hR2eq, hL2eq,
        ebetween_union_left G hdAC, ebetween_union_right G hdBE, ebetween_union_right G hdBE,
        ebetween_symm G C B]
    omega
  have hfA : (cutEdges G A).ncard = eAB + eAC + eAE := by
    rw [cutEdges_eq_ebetween hB hAS, hSAeq,
        ebetween_union_right G (disjoint_union_left.mpr ⟨hdBE, hdCE⟩),
        ebetween_union_right G hdBC]
  have hfB : (cutEdges G B).ncard = eAB + eBC + eBE := by
    rw [cutEdges_eq_ebetween hB hBS, hSBeq,
        ebetween_union_right G (disjoint_union_left.mpr ⟨hdAE, hdCE⟩),
        ebetween_union_right G hdAC, ebetween_symm G B A]
  have hfC : (cutEdges G C).ncard = eAC + eBC + eCE := by
    rw [cutEdges_eq_ebetween hB hCS, hSCeq,
        ebetween_union_right G (disjoint_union_left.mpr ⟨hdAE, hdBE⟩),
        ebetween_union_right G hdAB, ebetween_symm G C A, ebetween_symm G C B]
  have hfE : (cutEdges G E).ncard = eAE + eBE + eCE := by
    rw [cutEdges_eq_ebetween hB hES, hSEeq,
        ebetween_union_right G (disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
        ebetween_union_right G hdAB, ebetween_symm G E A, ebetween_symm G E B, ebetween_symm G E C]
  have hfA3 : 3 ≤ (cutEdges G A).ncard := cutEdges_ge_three_of_nonempty hB hAS ⟨D.b, hbA⟩ ⟨D.d, hSAeq ▸ Or.inr hdE⟩
  have hfB3 : 3 ≤ (cutEdges G B).ncard := cutEdges_ge_three_of_nonempty hB hBS ⟨D.a, haB⟩ ⟨D.d, hSBeq ▸ Or.inr hdE⟩
  have hfC3 : 3 ≤ (cutEdges G C).ncard := cutEdges_ge_three_of_nonempty hB hCS ⟨D.c, hcC⟩ ⟨D.d, hSCeq ▸ Or.inr hdE⟩
  have hfE3 : 3 ≤ (cutEdges G E).ncard := cutEdges_ge_three_of_nonempty hB hES ⟨D.d, hdE⟩ ⟨D.b, hSEeq ▸ Or.inl (Or.inl hbA)⟩
  have hL1c : A.ncard + B.ncard = L₁.ncard := by rw [hL1eq, ncard_union_eq hdAB]
  have hR1c : C.ncard + E.ncard = (S \ L₁).ncard := by rw [hR1eq, ncard_union_eq hdCE]
  have hL2c : A.ncard + C.ncard = L₂.ncard := by rw [hL2eq, ncard_union_eq hdAC]
  have hR2c : B.ncard + E.ncard = (S \ L₂).ncard := by rw [hR2eq, ncard_union_eq hdBE]
  have hSA2 : 2 ≤ (S \ A).ncard := by
    have : S \ L₁ ⊆ S \ A := diff_subset_diff_right inter_subset_left
    exact (by omega : 2 ≤ (S \ L₁).ncard).trans (Set.ncard_le_ncard this)
  have hSB2 : 2 ≤ (S \ B).ncard := by
    have : S \ L₁ ⊆ S \ B := diff_subset_diff_right diff_subset
    exact (by omega : 2 ≤ (S \ L₁).ncard).trans (Set.ncard_le_ncard this)
  have hSC2 : 2 ≤ (S \ C).ncard := by
    have : S \ L₂ ⊆ S \ C := diff_subset_diff_right diff_subset
    exact (by omega : 2 ≤ (S \ L₂).ncard).trans (Set.ncard_le_ncard this)
  have hSE2 : 2 ≤ (S \ E).ncard := by
    have : L₁ ⊆ S \ E := fun u hu => ⟨hL1S hu, fun h => h.2 (Or.inl hu)⟩
    exact (by omega : 2 ≤ L₁.ncard).trans (Set.ncard_le_ncard this)
  have hfA4 : 2 ≤ A.ncard → 4 ≤ eAB + eAC + eAE := fun h => hfA ▸ cutEdges_ge_four hB hNC hAS h hSA2
  have hfB4 : 2 ≤ B.ncard → 4 ≤ eAB + eBC + eBE := fun h => hfB ▸ cutEdges_ge_four hB hNC hBS h hSB2
  have hfC4 : 2 ≤ C.ncard → 4 ≤ eAC + eBC + eCE := fun h => hfC ▸ cutEdges_ge_four hB hNC hCS h hSC2
  have hfE4 : 2 ≤ E.ncard → 4 ≤ eAE + eBE + eCE := fun h => hfE ▸ cutEdges_ge_four hB hNC hES h hSE2
  -- Show eAE = 0 and eBC = 0
  have heBC0 : eBC = 0 := by
    by_contra hne
    have hBC1 : 1 ≤ eBC := by omega
    have hAE_f : eAB + eAC + eAE = 3 ∧ eAE + eBE + eCE = 3 := by omega
    have hA1 : A.ncard = 1 := by
      have := one_le_ncard_of_nonempty ⟨D.b, hbA⟩
      by_contra h; exact absurd (hfA4 (by omega)) (by omega)
    have hE1 : E.ncard = 1 := by
      have := one_le_ncard_of_nonempty ⟨D.d, hdE⟩
      by_contra h; exact absurd (hfE4 (by omega)) (by omega)
    have hAeq : A = {D.b} := by
      rw [Set.ncard_eq_one] at hA1; obtain ⟨u, hu⟩ := hA1
      have : D.b = u := by simpa [hu] using hbA
      rw [hu, ← this]
    have hEeq : E = {D.d} := by
      rw [Set.ncard_eq_one] at hE1; obtain ⟨u, hu⟩ := hE1
      have : D.d = u := by simpa [hu] using hdE
      rw [hu, ← this]
    have heAE0 : eAE = 0 := by
      change (ebetween G A E).ncard = 0
      rw [hAeq, hEeq, ncard_eq_zero]
      ext ⟨u, v⟩
      simp only [ebetween, mem_setOf_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl rfl hadj
      exact not_triangle hF D.hab D.hbc (by exact (not_triangle hF D.hbc D.hcd hadj).elim)
    have hB2 : 2 ≤ B.ncard := by omega
    have hC2 : 2 ≤ C.ncard := by omega
    have := hfB4 hB2
    have := hfC4 hC2
    omega
  have heAE0 : eAE = 0 := by
    by_contra hne
    have hAE1 : 1 ≤ eAE := by omega
    have hBC_f : eAB + eBC + eBE = 3 ∧ eAC + eBC + eCE = 3 := by omega
    have hB1 : B.ncard = 1 := by
      have := one_le_ncard_of_nonempty ⟨D.a, haB⟩
      by_contra h; exact absurd (hfB4 (by omega)) (by omega)
    have hC1 : C.ncard = 1 := by
      have := one_le_ncard_of_nonempty ⟨D.c, hcC⟩
      by_contra h; exact absurd (hfC4 (by omega)) (by omega)
    have hA2 : 2 ≤ A.ncard := by omega
    have hE2 : 2 ≤ E.ncard := by omega
    have := hfA4 hA2
    have := hfE4 hE2
    omega
  -- Now eAE = 0, eBC = 0, eAB + eCE = 4, eAC + eBE = 4.
  -- Check that eAB = eAC = eBE = eCE = 2!
  have hall2 : eAB = 2 ∧ eAC = 2 ∧ eBE = 2 ∧ eCE = 2 := by
    by_cases hAB2 : eAB = 2
    · by_cases hAC2 : eAC = 2
      · omega
      · -- eAC = 1 => f(A) = 3 => A = {b}, f(C) = 3 => C = {c} => |L₂| = 2, contradiction!
        -- or eAC = 3 => eBE = 1 => f(B) = 3, f(E) = 3 => |R₂| = 2, contradiction!
        rcases (by omega : eAC = 1 ∨ eAC = 3) with h1 | h3
        · have hA1 : A.ncard = 1 := by
            have := one_le_ncard_of_nonempty ⟨D.b, hbA⟩
            by_contra h; exact absurd (hfA4 (by omega)) (by omega)
          have hC1 : C.ncard = 1 := by
            have := one_le_ncard_of_nonempty ⟨D.c, hcC⟩
            by_contra h; exact absurd (hfC4 (by omega)) (by omega)
          omega
        · have hB1 : B.ncard = 1 := by
            have := one_le_ncard_of_nonempty ⟨D.a, haB⟩
            by_contra h; exact absurd (hfB4 (by omega)) (by omega)
          have hE1 : E.ncard = 1 := by
            have := one_le_ncard_of_nonempty ⟨D.d, hdE⟩
            by_contra h; exact absurd (hfE4 (by omega)) (by omega)
          omega
    · rcases (by omega : eAB = 1 ∨ eAB = 3) with h1 | h3
      · have hA1 : A.ncard = 1 := by
          have := one_le_ncard_of_nonempty ⟨D.b, hbA⟩
          by_contra h; exact absurd (hfA4 (by omega)) (by omega)
        have hB1 : B.ncard = 1 := by
          have := one_le_ncard_of_nonempty ⟨D.a, haB⟩
          by_contra h; exact absurd (hfB4 (by omega)) (by omega)
        omega
      · have hC1 : C.ncard = 1 := by
          have := one_le_ncard_of_nonempty ⟨D.c, hcC⟩
          by_contra h; exact absurd (hfC4 (by omega)) (by omega)
        have hE1 : E.ncard = 1 := by
          have := one_le_ncard_of_nonempty ⟨D.d, hdE⟩
          by_contra h; exact absurd (hfE4 (by omega)) (by omega)
        omega
  rcases hall2 with ⟨heAB2, heAC2, heBE2, heCE2⟩
  -- Every corner has cut size 4, so every corner has size ≥ 2 (singletons have cut size 3)!
  have hA2 : 2 ≤ A.ncard := by
    have := one_le_ncard_of_nonempty ⟨D.b, hbA⟩
    by_contra h; have h1 : A.ncard = 1 := by omega
    rw [Set.ncard_eq_one] at h1; obtain ⟨u, hu⟩ := h1
    have h3 := cutEdges_singleton hB (hAS (hu ▸ mem_singleton u))
    rw [← hu] at h3; omega
  have hB2 : 2 ≤ B.ncard := by
    have := one_le_ncard_of_nonempty ⟨D.a, haB⟩
    by_contra h; have h1 : B.ncard = 1 := by omega
    rw [Set.ncard_eq_one] at h1; obtain ⟨u, hu⟩ := h1
    have h3 := cutEdges_singleton hB (hBS (hu ▸ mem_singleton u))
    rw [← hu] at h3; omega
  have hC2 : 2 ≤ C.ncard := by
    have := one_le_ncard_of_nonempty ⟨D.c, hcC⟩
    by_contra h; have h1 : C.ncard = 1 := by omega
    rw [Set.ncard_eq_one] at h1; obtain ⟨u, hu⟩ := h1
    have h3 := cutEdges_singleton hB (hCS (hu ▸ mem_singleton u))
    rw [← hu] at h3; omega
  -- Helper: if Z ∈ {A, B, C} contains q ∈ {b, a, c} whose 2 cycle neighbors are outside Z,
  -- and |∂Z| = 4, then q' ∈ Z and Z = {q, q'}!
  have corner_pair : ∀ (Z : Set V) (q q₁ q₂ q' : V),
      Z ⊆ S → 2 ≤ Z.ncard → 2 ≤ (S \ Z).ncard → (cutEdges G Z).ncard = 4 →
      q ∈ Z → q₁ ∉ Z → q₂ ∉ Z → G.neighborSet q = {q₁, q₂, q'} → q₁ ≠ q₂ →
      q' ∈ Z ∧ Z = {q, q'} := by
    intro Z q q₁ q₂ q' hZS hZ2 hSZ2 hcutZ hqZ hq1Z hq2Z hNq h12
    have hq1_adj : G.Adj q q₁ := by rw [← mem_neighborSet, hNq]; simp
    have hq2_adj : G.Adj q q₂ := by rw [← mem_neighborSet, hNq]; simp
    have hq'_adj : G.Adj q q' := by rw [← mem_neighborSet, hNq]; simp
    have hZ'ne : (Z \ {q}).Nonempty := by
      have h1 : (Z \ {q}).ncard = Z.ncard - 1 := by
        have := Set.ncard_diff (singleton_subset_iff.mpr hqZ)
        rw [ncard_singleton] at this; omega
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hZ'S : Z \ {q} ⊆ S := diff_subset.trans hZS
    have hSZ'2 : 2 ≤ (S \ (Z \ {q})).ncard :=
      hSZ2.trans (Set.ncard_le_ncard (diff_subset_diff_right diff_subset))
    -- Edges from Z \ {q} to S \ Z: at most (cutEdges G Z).ncard - (edges from q to S \ Z)
    have hdisj_q : Disjoint ({q} : Set V) (Z \ {q}) := disjoint_singleton_left.mpr (fun h => h.2 rfl)
    have hZeq : Z = {q} ∪ (Z \ {q}) := (union_diff_cancel (singleton_subset_iff.mpr hqZ)).symm
    have hsplit : (cutEdges G Z).ncard =
        (ebetween G {q} (S \ Z)).ncard + (ebetween G (Z \ {q}) (S \ Z)).ncard := by
      rw [cutEdges_eq_ebetween hB hZS,
          show ebetween G Z (S \ Z) = ebetween G ({q} ∪ (Z \ {q})) (S \ Z) from by rw [← hZeq],
          ebetween_union_left G hdisj_q]
    have hq_out_ge2 : 2 ≤ (ebetween G {q} (S \ Z)).ncard := by
      rw [ebetween_singleton_left]
      have hsub : ({q₁, q₂} : Set V) ⊆ G.neighborSet q ∩ (S \ Z) := by
        intro u hu; rcases hu with rfl | rfl
        · exact ⟨hq1_adj, adj_mem_right hB hq1_adj, hq1Z⟩
        · exact ⟨hq2_adj, adj_mem_right hB hq2_adj, hq2Z⟩
      rw [← ncard_pair h12]; exact Set.ncard_le_ncard hsub
    have hq'Z : q' ∈ Z := by
      by_contra hq'nZ
      have hq_out3 : (ebetween G {q} (S \ Z)).ncard = 3 := by
        rw [ebetween_singleton_left]
        have heq : G.neighborSet q ∩ (S \ Z) = G.neighborSet q := by
          ext u; simp only [mem_inter_iff, mem_diff, and_iff_left_iff_imp]
          intro hu; refine ⟨adj_mem_right hB hu, ?_⟩
          rw [hNq] at hu; rcases hu with rfl | rfl | rfl <;> assumption
        rw [heq, hB.2.2.2 q (hZS hqZ)]
      have hZ'_cut : (cutEdges G (Z \ {q})).ncard = (ebetween G (Z \ {q}) (S \ Z)).ncard := by
        rw [cutEdges_eq_ebetween hB hZ'S]
        have hSZ'eq : S \ (Z \ {q}) = (S \ Z) ∪ {q} := by
          ext u; simp only [mem_diff, mem_union, mem_singleton_iff]
          exact ⟨fun ⟨huS, h⟩ => by by_cases huZ : u ∈ Z
                                    · right; by_contra hnq; exact h ⟨huZ, hnq⟩
                                    · left; exact ⟨huS, huZ⟩,
                 fun h => h.elim (fun ⟨huS, huZ⟩ => ⟨huS, fun h => huZ h.1⟩)
                                 (fun h => ⟨h ▸ hZS hqZ, fun h' => h'.2 h⟩)⟩
        rw [hSZ'eq, ebetween_union_right G (disjoint_singleton_right.mpr (fun h => h.2 hqZ))]
        have hq0 : (ebetween G (Z \ {q}) {q}).ncard = 0 := by
          rw [ebetween_singleton_right, ncard_eq_zero]
          ext u; simp only [mem_inter_iff, mem_diff, mem_singleton_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hu, huZ, _⟩
          rw [hNq] at hu; rcases hu with rfl | rfl | rfl
          · exact hq1Z huZ
          · exact hq2Z huZ
          · exact hq'nZ huZ
        omega
      have h3 := cutEdges_ge_three_of_nonempty hB hZ'S hZ'ne ⟨q, hZS hqZ, fun h => h.2 rfl⟩
      omega
    -- Now q' ∈ Z, so e(Z \ {q}, S \ Z) ≤ 2 and e(Z \ {q}, {q}) = 1 => |∂(Z \ {q})| ≤ 3 => |Z \ {q}| = 1!
    have hZ'_cut_le3 : (cutEdges G (Z \ {q})).ncard ≤ 3 := by
      rw [cutEdges_eq_ebetween hB hZ'S]
      have hSZ'eq : S \ (Z \ {q}) = (S \ Z) ∪ {q} := by
        ext u; simp only [mem_diff, mem_union, mem_singleton_iff]
        exact ⟨fun ⟨huS, h⟩ => by by_cases huZ : u ∈ Z
                                  · right; by_contra hnq; exact h ⟨huZ, hnq⟩
                                  · left; exact ⟨huS, huZ⟩,
               fun h => h.elim (fun ⟨huS, huZ⟩ => ⟨huS, fun h => huZ h.1⟩)
                               (fun h => ⟨h ▸ hZS hqZ, fun h' => h'.2 h⟩)⟩
      rw [hSZ'eq, ebetween_union_right G (disjoint_singleton_right.mpr (fun h => h.2 hqZ))]
      have hq1 : (ebetween G (Z \ {q}) {q}).ncard ≤ 1 := by
        rw [ebetween_singleton_right]
        have hsub : G.neighborSet q ∩ (Z \ {q}) ⊆ {q'} := by
          intro u ⟨hu, huZ, _⟩
          rw [hNq] at hu; rcases hu with rfl | rfl | rfl
          · exact (hq1Z huZ).elim
          · exact (hq2Z huZ).elim
          · exact mem_singleton _
        exact (Set.ncard_le_ncard hsub).trans (by simp)
      omega
    have hZ'1 : (Z \ {q}).ncard = 1 := by
      have h1 := one_le_ncard_of_nonempty hZ'ne
      by_contra hne1
      have := cutEdges_ge_four hB hNC hZ'S (by omega) hSZ'2
      omega
    rw [Set.ncard_eq_one] at hZ'1
    obtain ⟨u, hu⟩ := hZ'1
    have hq'mem : q' ∈ Z \ {q} := ⟨hq'Z, hq'_adj.ne'⟩
    rw [hu, mem_singleton_iff] at hq'mem
    refine ⟨hq'Z, ?_⟩
    rw [← hq'mem] at hu
    rw [hZeq, hu]
    ext v; constructor <;> rintro (rfl | rfl) <;> simp
  have hnd := D.hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨hab, hac, had, haa', hab', hac', had'⟩,
    ⟨hbc, hbd, hba', hbb', hbc', hbd'⟩,
    ⟨hcd, hca', hcb', hcc', hcd'⟩,
    ⟨hda', hdb', hdc', hdd'⟩,
    ⟨ha'b', ha'c', ha'd'⟩,
    ⟨hb'c', hb'd'⟩,
    hc'd'⟩
  have ⟨hb'A, hAeq⟩ := corner_pair A D.b D.a D.c D.b' hAS hA2 hSA2 (by omega) hbA
    (fun h => ha2 h.2) (fun h => hc1 h.1) D.hGb hac
  have ⟨ha'B, hBeq⟩ := corner_pair B D.a D.b D.d D.a' hBS hB2 hSB2 (by omega) haB
    (fun h => h.2 hb2) (fun h => hd1 h.1) D.hGa hbd
  have ⟨hc'C, hCeq⟩ := corner_pair C D.c D.b D.d D.c' hCS hC2 hSC2 (by omega) hcC
    (fun h => h.2 hb1) (fun h => hd2 h.1) D.hGc hbd
  -- Since eAB = 2 and (b, a) is 1 edge, there must be another edge between {b, b'} and {a, a'}!
  -- Only possible other edge is (b', a') (since b ≁ a' and a ≁ b' by triangle-free)!
  have ha'b'_adj : G.Adj D.a' D.b' := by
    by_contra hnadj
    have hsub : ebetween G A B ⊆ {(D.b, D.a)} := by
      rintro ⟨u, v⟩ ⟨huA, hvB, huv⟩
      rw [hAeq] at huA; rw [hBeq] at hvB
      rcases huA with rfl | rfl <;> rcases hvB with rfl | rfl
      · exact mem_singleton _
      · exact (not_triangle hF D.hab huv (by rw [← mem_neighborSet, D.hGa]; simp)).elim
      · exact (not_triangle hF D.hab (by rw [← mem_neighborSet, D.hGb]; simp) huv.symm).elim
      · exact (hnadj huv.symm).elim
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_singleton] at hle
    omega
  have hb'c'_adj : G.Adj D.b' D.c' := by
    by_contra hnadj
    have hsub : ebetween G A C ⊆ {(D.b, D.c)} := by
      rintro ⟨u, v⟩ ⟨huA, hvC, huv⟩
      rw [hAeq] at huA; rw [hCeq] at hvC
      rcases huA with rfl | rfl <;> rcases hvC with rfl | rfl
      · exact mem_singleton _
      · exact (not_triangle hF D.hbc (by rw [← mem_neighborSet, D.hGc]; simp) huv).elim
      · exact (not_triangle hF D.hbc.symm (by rw [← mem_neighborSet, D.hGb]; simp) huv.symm).elim
      · exact (hnadj huv).elim
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_singleton] at hle
    omega
  exact not_adj_adj_outside hB hCol hF hNC D ha'b'_adj hb'c'_adj

private lemma sq_set_rot2 {V : Type} {S : Set V} {G : SimpleGraph V} (D : SqData S G) :
    ({(sqData_rot (sqData_rot D)).a, (sqData_rot (sqData_rot D)).b,
      (sqData_rot (sqData_rot D)).c, (sqData_rot (sqData_rot D)).d} : Set V) =
    {D.a, D.b, D.c, D.d} := by
  ext u; simp only [sqData_rot, mem_insert_iff, mem_singleton_iff]
  constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma smoothGraph_rot2 {V : Type} {S : Set V} {G : SimpleGraph V} (D : SqData S G) :
    smoothGraph G (sqData_rot (sqData_rot D)) = smoothGraph G D := by
  have hQ := sq_set_rot2 D
  ext u v
  change ((u ∉ ({(sqData_rot (sqData_rot D)).a, (sqData_rot (sqData_rot D)).b,
                 (sqData_rot (sqData_rot D)).c, (sqData_rot (sqData_rot D)).d} : Set V) ∧
           v ∉ ({(sqData_rot (sqData_rot D)).a, (sqData_rot (sqData_rot D)).b,
                 (sqData_rot (sqData_rot D)).c, (sqData_rot (sqData_rot D)).d} : Set V) ∧ G.Adj u v) ∨
          (u = D.c' ∧ v = D.d') ∨ (u = D.d' ∧ v = D.c') ∨
          (u = D.a' ∧ v = D.b') ∨ (u = D.b' ∧ v = D.a')) ↔
         ((u ∉ ({D.a, D.b, D.c, D.d} : Set V) ∧ v ∉ ({D.a, D.b, D.c, D.d} : Set V) ∧ G.Adj u v) ∨
          (u = D.a' ∧ v = D.b') ∨ (u = D.b' ∧ v = D.a') ∨
          (u = D.c' ∧ v = D.d') ∨ (u = D.d' ∧ v = D.c'))
  rw [hQ]
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

theorem solve_H1 : OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro V _ S G hB hCol hF hNC ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  let D1 := build_sqData hB hCol hF hNC hac hbd hab hbc hcd hda
  let D2 := sqData_rot D1
  let D3 := sqData_rot D2
  let D4 := sqData_rot D3
  by_cases hs1 : ¬ G.Adj D1.a' D1.b' ∧ ¬ G.Adj D1.c' D1.d'
  · by_cases hc1 : ThreeConn (S \ {D1.a, D1.b, D1.c, D1.d}) (smoothGraph G D1)
    · exact smooth_props hB D1 hs1.1 hs1.2 hc1
    · have sep1 := not_threeConn_imp_sep hB hNC D1 hc1
      by_cases hs2 : ¬ G.Adj D2.a' D2.b' ∧ ¬ G.Adj D2.c' D2.d'
      · by_cases hc2 : ThreeConn (S \ {D2.a, D2.b, D2.c, D2.d}) (smoothGraph G D2)
        · exact smooth_props hB D2 hs2.1 hs2.2 hc2
        · have sep2 := not_threeConn_imp_sep hB hNC D2 hc2
          obtain ⟨L₁, hL1S, ha1, hb1, hc1', hd1, hL13, hR13, hcut1⟩ := sep_imp_fourCut hB hNC D1 sep1
          obtain ⟨L₂, hL2S, hb2, hc2', hd2, ha2, hL23, hR23, hcut2⟩ := sep_imp_fourCut hB hNC D2 sep2
          exact (case3_impossible hB hCol hF hNC D1 hL1S ha1 hb1 hc1' hd1 hL13 hR13 hcut1
            hL2S hb2 hc2' hd2 ha2 hL23 hR23 hcut2).elim
      · push_neg at hs2
        by_cases hbc' : G.Adj D1.b' D1.c'
        · exact (case2_impossible hB hCol hF hNC D1 sep1 hbc').elim
        · have hda' : G.Adj D1.d' D1.a' := hs2 hbc'
          -- Rotate D1 by 2 to get D3 where D3.b' = D1.d' and D3.c' = D1.a'!
          have hQ13 : ({D3.a, D3.b, D3.c, D3.d} : Set V) = {D1.a, D1.b, D1.c, D1.d} := sq_set_rot2 D1
          have hM13 : smoothGraph G D3 = smoothGraph G D1 := smoothGraph_rot2 D1
          have hc3 : ¬ ThreeConn (S \ {D3.a, D3.b, D3.c, D3.d}) (smoothGraph G D3) := by
            rw [hQ13, hM13]; exact hc1
          have sep3 := not_threeConn_imp_sep hB hNC D3 hc3
          exact (case2_impossible hB hCol hF hNC D3 sep3 hda').elim
  · -- M₁ failed simplicity => M₂ MUST be simple (else two adjacent outside edges!)
    have hs2 : ¬ G.Adj D2.a' D2.b' ∧ ¬ G.Adj D2.c' D2.d' := by
      push_neg at hs1
      by_cases hab' : G.Adj D1.a' D1.b'
      · exact ⟨fun hbc' => not_adj_adj_outside hB hCol hF hNC D1 hab' hbc',
               fun hda' => not_adj_adj_outside hB hCol hF hNC D4 hda' hab'⟩
      · have hcd' : G.Adj D1.c' D1.d' := hs1 hab'
        exact ⟨fun hbc' => not_adj_adj_outside hB hCol hF hNC D2 hbc' hcd',
               fun hda' => not_adj_adj_outside hB hCol hF hNC D3 hcd' hda'⟩
    by_cases hc2 : ThreeConn (S \ {D2.a, D2.b, D2.c, D2.d}) (smoothGraph G D2)
    · exact smooth_props hB D2 hs2.1 hs2.2 hc2
    · have sep2 := not_threeConn_imp_sep hB hNC D2 hc2
      push_neg at hs1
      by_cases hab' : G.Adj D1.a' D1.b'
      · -- Rotate D2 by 2 to D4: D4.b' = D1.a', D4.c' = D1.b'!
        have hQ24 : ({D4.a, D4.b, D4.c, D4.d} : Set V) = {D2.a, D2.b, D2.c, D2.d} := sq_set_rot2 D2
        have hM24 : smoothGraph G D4 = smoothGraph G D2 := smoothGraph_rot2 D2
        have hc4 : ¬ ThreeConn (S \ {D4.a, D4.b, D4.c, D4.d}) (smoothGraph G D4) := by
          rw [hQ24, hM24]; exact hc2
        have sep4 := not_threeConn_imp_sep hB hNC D4 hc4
        exact (case2_impossible hB hCol hF hNC D4 sep4 hab').elim
      · have hcd' : G.Adj D1.c' D1.d' := hs1 hab'
        exact (case2_impossible hB hCol hF hNC D2 sep2 hcd').elim

end

end OMA.P_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1.H1 :=
  OMA.P_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1_H1.solve_H1
