import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

namespace GrahamH1Proof

private noncomputable def vdeg {V : Type} (H : SimpleGraph V) (x : V) : ℕ :=
  Nat.card (H.neighborSet x)

private lemma vdeg_eq_degree {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (x : V) :
    vdeg H x = H.degree x := by
  unfold vdeg
  rw [← H.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

private lemma lineStep_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    Finite (lineStep X).1 := by
  unfold lineStep
  infer_instance

private lemma lineStep_iter_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    ∀ k : ℕ, Finite ((lineStep^[k]) X).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have : Finite ((lineStep^[k]) X).1 := lineStep_iter_finite X k
    exact lineStep_finite _

private lemma card_edgeSet_incident {V : Type} [Fintype V] (H : SimpleGraph V) (u : V) :
    (univ.filter (fun e : H.edgeSet => u ∈ e.1)).card = vdeg H u := by
  rw [vdeg_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (e : H.edgeSet) (he : e ∈ univ.filter (fun e : H.edgeSet => u ∈ e.1)) =>
    Sym2.Mem.other (mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he
    have hu : u ∈ e.1 := (mem_filter.mp he).2
    rw [mem_neighborFinset]
    have hspec : s(u, Sym2.Mem.other hu) = e.1 := Sym2.other_spec hu
    have hm : s(u, Sym2.Mem.other hu) ∈ H.edgeSet := by rw [hspec]; exact e.2
    exact H.mem_edgeSet.mp hm
  · intro e₁ he₁ e₂ he₂ h
    have hu₁ : u ∈ e₁.1 := (mem_filter.mp he₁).2
    have hu₂ : u ∈ e₂.1 := (mem_filter.mp he₂).2
    apply Subtype.ext
    rw [← Sym2.other_spec hu₁, ← Sym2.other_spec hu₂, h]
  · intro y hy
    have hadj : H.Adj u y := (mem_neighborFinset H u y).mp hy
    refine ⟨⟨s(u, y), H.mem_edgeSet.mpr hadj⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, true_or]
    · have hspec := Sym2.other_spec (show u ∈ s(u, y) by simp)
      have hpair := Sym2.eq_iff.mp hspec
      rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso; exact hadj.ne h1

private lemma card_edgeSet_incident_pred {V : Type} [Fintype V] (H : SimpleGraph V)
    (P : V → Prop) (u : V) (hPu : P u) :
    (univ.filter (fun e : H.edgeSet => u ∈ e.1 ∧ ∀ z ∈ e.1, P z)).card =
      (univ.filter (fun y : V => H.Adj u y ∧ P y)).card := by
  refine Finset.card_bij
    (fun (e : H.edgeSet) (he : e ∈ univ.filter (fun e : H.edgeSet => u ∈ e.1 ∧ ∀ z ∈ e.1, P z)) =>
      Sym2.Mem.other (mem_filter.mp he).2.1) ?_ ?_ ?_
  · intro e he
    have ⟨hu, hP⟩ := (mem_filter.mp he).2
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · have hspec : s(u, Sym2.Mem.other hu) = e.1 := Sym2.other_spec hu
      have hm : s(u, Sym2.Mem.other hu) ∈ H.edgeSet := by rw [hspec]; exact e.2
      exact H.mem_edgeSet.mp hm
    · exact hP _ (Sym2.other_mem hu)
  · intro e₁ he₁ e₂ he₂ h
    have hu₁ : u ∈ e₁.1 := (mem_filter.mp he₁).2.1
    have hu₂ : u ∈ e₂.1 := (mem_filter.mp he₂).2.1
    apply Subtype.ext
    rw [← Sym2.other_spec hu₁, ← Sym2.other_spec hu₂, h]
  · intro y hy
    have ⟨hadj, hPy⟩ := (mem_filter.mp hy).2
    refine ⟨⟨s(u, y), H.mem_edgeSet.mpr hadj⟩, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, by simp, fun z hz => ?_⟩
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hPu
      · exact hPy
    · have hspec := Sym2.other_spec (show u ∈ s(u, y) by simp)
      have hpair := Sym2.eq_iff.mp hspec
      rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso; exact hadj.ne h1

private lemma lineGraph_adj_iff_mem {V : Type} (H : SimpleGraph V) (u v : V)
    (h : H.Adj u v) (e' : H.edgeSet) :
    H.lineGraph.Adj ⟨s(u, v), h⟩ e' ↔ e' ≠ ⟨s(u, v), h⟩ ∧ (u ∈ e'.1 ∨ v ∈ e'.1) := by
  change (⟨s(u, v), h⟩ : H.edgeSet) ≠ e' ∧ ((s(u, v) : Set V) ∩ (e'.1 : Set V)).Nonempty ↔ _
  constructor
  · rintro ⟨hne, ⟨z, hz₁, hz₂⟩⟩
    refine ⟨hne.symm, ?_⟩
    have hz : z ∈ s(u, v) := hz₁
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hz₂
    · exact Or.inr hz₂
  · rintro ⟨hne, hu | hv⟩
    · exact ⟨hne.symm, ⟨u, by simp, hu⟩⟩
    · exact ⟨hne.symm, ⟨v, by simp, hv⟩⟩

private lemma lineGraph_vdeg_add_two {V : Type} [Fintype V] (H : SimpleGraph V)
    (u v : V) (h : H.Adj u v) :
    vdeg H.lineGraph ⟨s(u, v), h⟩ + 2 = vdeg H u + vdeg H v := by
  rw [vdeg_eq_degree]
  let w : H.edgeSet := ⟨s(u, v), h⟩
  let A : Finset H.edgeSet := univ.filter (fun e' => u ∈ e'.1 ∧ e' ≠ w)
  let B : Finset H.edgeSet := univ.filter (fun e' => v ∈ e'.1 ∧ e' ≠ w)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e' heA heB
    have hu : u ∈ e'.1 := (mem_filter.mp heA).2.1
    have hv : v ∈ e'.1 := (mem_filter.mp heB).2.1
    have hne : e' ≠ w := (mem_filter.mp heA).2.2
    apply hne
    apply Subtype.ext
    exact (Sym2.mem_and_mem_iff h.ne).mp ⟨hu, hv⟩
  have hN : H.lineGraph.neighborFinset w = A ∪ B := by
    ext e'
    simp only [mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and, A, B, w]
    rw [lineGraph_adj_iff_mem]
    tauto
  have hA_card : A.card + 1 = vdeg H u := by
    rw [← card_edgeSet_incident H u]
    have hw : w ∈ univ.filter (fun e' : H.edgeSet => u ∈ e'.1) := by
      simp [w]
    have hA_eq : A = (univ.filter (fun e' : H.edgeSet => u ∈ e'.1)).erase w := by
      ext e'; simp [A, and_comm]
    rw [hA_eq, card_erase_add_one hw]
  have hB_card : B.card + 1 = vdeg H v := by
    rw [← card_edgeSet_incident H v]
    have hw : w ∈ univ.filter (fun e' : H.edgeSet => v ∈ e'.1) := by
      simp [w]
    have hB_eq : B = (univ.filter (fun e' : H.edgeSet => v ∈ e'.1)).erase w := by
      ext e'; simp [B, and_comm]
    rw [hB_eq, card_erase_add_one hw]
  rw [← H.lineGraph.card_neighborFinset_eq_degree, hN, card_union_of_disjoint hAB_disj]
  omega

private lemma lineGraph_internal_degree_add_two {V : Type} [Fintype V] (H : SimpleGraph V)
    (P : V → Prop) (u v : V) (h : H.Adj u v) (hPu : P u) (hPv : P v) :
    (univ.filter (fun e' : H.edgeSet =>
        H.lineGraph.Adj ⟨s(u, v), h⟩ e' ∧ ∀ z ∈ e'.1, P z)).card + 2 =
      (univ.filter (fun y : V => H.Adj u y ∧ P y)).card +
      (univ.filter (fun y : V => H.Adj v y ∧ P y)).card := by
  let w : H.edgeSet := ⟨s(u, v), h⟩
  let A : Finset H.edgeSet := univ.filter (fun e' => (u ∈ e'.1 ∧ ∀ z ∈ e'.1, P z) ∧ e' ≠ w)
  let B : Finset H.edgeSet := univ.filter (fun e' => (v ∈ e'.1 ∧ ∀ z ∈ e'.1, P z) ∧ e' ≠ w)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e' heA heB
    have hu : u ∈ e'.1 := (mem_filter.mp heA).2.1.1
    have hv : v ∈ e'.1 := (mem_filter.mp heB).2.1.1
    have hne : e' ≠ w := (mem_filter.mp heA).2.2
    apply hne
    apply Subtype.ext
    exact (Sym2.mem_and_mem_iff h.ne).mp ⟨hu, hv⟩
  have hN : univ.filter (fun e' : H.edgeSet => H.lineGraph.Adj w e' ∧ ∀ z ∈ e'.1, P z) = A ∪ B := by
    ext e'
    simp only [mem_union, mem_filter, mem_univ, true_and, A, B, w]
    rw [lineGraph_adj_iff_mem]
    tauto
  have hPw : ∀ z ∈ w.1, P z := by
    intro z hz
    have : z = u ∨ z = v := Sym2.mem_iff.mp hz
    rcases this with rfl | rfl <;> assumption
  have hA_card : A.card + 1 = (univ.filter (fun y : V => H.Adj u y ∧ P y)).card := by
    rw [← card_edgeSet_incident_pred H P u hPu]
    have hw : w ∈ univ.filter (fun e' : H.edgeSet => u ∈ e'.1 ∧ ∀ z ∈ e'.1, P z) := by
      simp [w, hPw]
    have hA_eq : A = (univ.filter (fun e' : H.edgeSet => u ∈ e'.1 ∧ ∀ z ∈ e'.1, P z)).erase w := by
      ext e'; simp [A, and_comm]
    rw [hA_eq, card_erase_add_one hw]
  have hB_card : B.card + 1 = (univ.filter (fun y : V => H.Adj v y ∧ P y)).card := by
    rw [← card_edgeSet_incident_pred H P v hPv]
    have hw : w ∈ univ.filter (fun e' : H.edgeSet => v ∈ e'.1 ∧ ∀ z ∈ e'.1, P z) := by
      simp [w, hPw]
    have hB_eq : B = (univ.filter (fun e' : H.edgeSet => v ∈ e'.1 ∧ ∀ z ∈ e'.1, P z)).erase w := by
      ext e'; simp [B, and_comm]
    rw [hB_eq, card_erase_add_one hw]
  rw [hN, card_union_of_disjoint hAB_disj]
  omega

private lemma sum_endpoints_eq {V : Type} [Fintype V] (H : SimpleGraph V) (f : V → ℝ)
    (u v : V) (h : H.Adj u v) :
    (∑ x ∈ univ.filter (fun x : V => x ∈ s(u, v)), f x) = f u + f v := by
  have hset : univ.filter (fun x : V => x ∈ s(u, v)) = {u, v} := by
    ext x
    simp [Sym2.mem_iff]
  rw [hset, sum_pair h.ne]

private lemma sum_edgeSet_restricted {V : Type} [Fintype V] (H : SimpleGraph V)
    (P : V → Prop) (f : V → ℝ) :
    ∑ e ∈ univ.filter (fun e : H.edgeSet => ∀ x ∈ e.1, P x),
      (∑ x ∈ univ.filter (fun x : V => x ∈ e.1), f x) =
    ∑ x ∈ univ.filter P, ((univ.filter (fun y : V => H.Adj x y ∧ P y)).card : ℝ) * f x := by
  trans (∑ e : H.edgeSet, ∑ x : V,
    if (∀ z ∈ e.1, P z) ∧ x ∈ e.1 then f x else 0)
  · rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hP : ∀ z ∈ e.1, P z
    · rw [if_pos hP, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ e.1
      · rw [if_pos hx, if_pos ⟨hP, hx⟩]
      · rw [if_neg hx, if_neg (fun ⟨_, b⟩ => hx b)]
    · rw [if_neg hP]
      symm
      refine sum_eq_zero fun x _ => ?_
      rw [if_neg (fun ⟨a, _⟩ => hP a)]
  · rw [sum_comm, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hPx : P x
    · rw [if_pos hPx]
      have hcard := card_edgeSet_incident_pred H P x hPx
      rw [← hcard, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : x ∈ e.1 ∧ ∀ z ∈ e.1, P z
      · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
      · have h' : ¬((∀ z ∈ e.1, P z) ∧ x ∈ e.1) := fun ⟨a, b⟩ => h ⟨b, a⟩
        rw [if_neg h', if_neg h]
    · rw [if_neg hPx]
      refine sum_eq_zero fun e _ => ?_
      have h' : ¬((∀ z ∈ e.1, P z) ∧ x ∈ e.1) := fun ⟨hP, hx⟩ => hPx (hP x hx)
      rw [if_neg h']

private lemma card_cross_edges {V : Type} [Fintype V] (H : SimpleGraph V) (P : V → Prop) :
    ((univ.filter (fun e : H.edgeSet => (∃ x ∈ e.1, P x) ∧ (∃ y ∈ e.1, ¬ P y))).card : ℝ) =
    ∑ x ∈ univ.filter P, ((univ.filter (fun y : V => H.Adj x y ∧ ¬ P y)).card : ℝ) := by
  have h1 : ∀ e : H.edgeSet,
      ((∃ x ∈ e.1, P x) ∧ (∃ y ∈ e.1, ¬ P y)) →
      (∑ x : V, if x ∈ e.1 ∧ P x then (1 : ℝ) else 0) = 1 := by
    intro e ⟨⟨x₀, hx₀, hPx₀⟩, ⟨y₀, hy₀, hPy₀⟩⟩
    have hne : x₀ ≠ y₀ := fun h => hPy₀ (h ▸ hPx₀)
    have heq : e.1 = s(x₀, y₀) := (Sym2.mem_and_mem_iff hne).mp ⟨hx₀, hy₀⟩
    rw [Finset.sum_eq_single x₀]
    · rw [if_pos ⟨hx₀, hPx₀⟩]
    · intro b _ hb
      by_cases hbm : b ∈ e.1
      · rw [heq, Sym2.mem_iff] at hbm
        rcases hbm with rfl | rfl
        · exact absurd rfl hb
        · rw [if_neg (fun ⟨_, hPb⟩ => hPy₀ hPb)]
      · rw [if_neg (fun ⟨h, _⟩ => hbm h)]
    · intro h; exact absurd (mem_univ x₀) h
  have hlhs : ((univ.filter (fun e : H.edgeSet => (∃ x ∈ e.1, P x) ∧ (∃ y ∈ e.1, ¬ P y))).card : ℝ) =
      ∑ e : H.edgeSet, ∑ x : V,
        if x ∈ e.1 ∧ P x ∧ ∃ y ∈ e.1, ¬ P y then (1 : ℝ) else 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : (∃ x ∈ e.1, P x) ∧ (∃ y ∈ e.1, ¬ P y)
    · calc (if (∃ x ∈ e.1, P x) ∧ (∃ y ∈ e.1, ¬ P y) then (1 : ℝ) else 0)
          = 1 := if_pos h
        _ = ∑ x : V, if x ∈ e.1 ∧ P x then (1 : ℝ) else 0 := (h1 e h).symm
        _ = ∑ x : V, if x ∈ e.1 ∧ P x ∧ ∃ y ∈ e.1, ¬ P y then (1 : ℝ) else 0 := by
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ e.1 ∧ P x
            · rw [if_pos hx, if_pos ⟨hx.1, hx.2, h.2⟩]
            · rw [if_neg hx, if_neg (fun ⟨a, b, _⟩ => hx ⟨a, b⟩)]
    · rw [if_neg h]
      symm
      refine sum_eq_zero fun x _ => ?_
      have hn : ¬(x ∈ e.1 ∧ P x ∧ ∃ y ∈ e.1, ¬ P y) := by
        rintro ⟨hx, hPx, hy⟩
        exact h ⟨⟨x, hx, hPx⟩, hy⟩
      rw [if_neg hn]
  rw [hlhs, sum_comm, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hPx : P x
  · rw [if_pos hPx]
    have hbij : (univ.filter (fun e : H.edgeSet => x ∈ e.1 ∧ ∃ y ∈ e.1, ¬ P y)).card =
        (univ.filter (fun y : V => H.Adj x y ∧ ¬ P y)).card := by
      refine Finset.card_bij
        (fun (e : H.edgeSet) (he : e ∈ univ.filter (fun e : H.edgeSet => x ∈ e.1 ∧ ∃ y ∈ e.1, ¬ P y)) =>
          Sym2.Mem.other (mem_filter.mp he).2.1) ?_ ?_ ?_
      · intro e he
        have ⟨hx, ⟨y, hy, hPy⟩⟩ := (mem_filter.mp he).2
        have hspec : s(x, Sym2.Mem.other hx) = e.1 := Sym2.other_spec hx
        have hne : x ≠ y := fun h => hPy (h ▸ hPx)
        have hy_mem : y ∈ s(x, Sym2.Mem.other hx) := hspec.symm ▸ hy
        rw [Sym2.mem_iff] at hy_mem
        have hy_eq : Sym2.Mem.other hx = y := by
          rcases hy_mem with hxy | hyo
          · exact absurd hxy.symm hne
          · exact hyo.symm
        rw [mem_filter]
        refine ⟨mem_univ _, ?_, hy_eq ▸ hPy⟩
        have hm : s(x, Sym2.Mem.other hx) ∈ H.edgeSet := by rw [hspec]; exact e.2
        exact H.mem_edgeSet.mp hm
      · intro e₁ he₁ e₂ he₂ h
        have hx₁ := (mem_filter.mp he₁).2.1
        have hx₂ := (mem_filter.mp he₂).2.1
        apply Subtype.ext
        rw [← Sym2.other_spec hx₁, ← Sym2.other_spec hx₂, h]
      · intro y hy
        have ⟨hadj, hPy⟩ := (mem_filter.mp hy).2
        refine ⟨⟨s(x, y), H.mem_edgeSet.mpr hadj⟩, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨mem_univ _, by simp, ⟨y, by simp, hPy⟩⟩
        · have hspec := Sym2.other_spec (show x ∈ s(x, y) by simp)
          have hpair := Sym2.eq_iff.mp hspec
          rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exfalso; exact hadj.ne h1
    rw [← hbij, card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : x ∈ e.1 ∧ ∃ y ∈ e.1, ¬ P y
    · rw [if_pos ⟨he.1, hPx, he.2⟩, if_pos he]
    · rw [if_neg (fun ⟨a, _, c⟩ => he ⟨a, c⟩), if_neg he]
  · rw [if_neg hPx]
    refine sum_eq_zero fun e _ => ?_
    rw [if_neg (fun ⟨_, b, _⟩ => hPx b)]

private lemma exp_am_gm (u x y : ℝ) :
    Real.exp (-u * (x + y)) ≤ (Real.exp (-(2 * u) * x) + Real.exp (-(2 * u) * y)) / 2 := by
  have hsq : 0 ≤ (Real.exp (-u * x) - Real.exp (-u * y)) ^ 2 := sq_nonneg _
  have h1 : Real.exp (-u * x) ^ 2 = Real.exp (-(2 * u) * x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-u * y) ^ 2 = Real.exp (-(2 * u) * y) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-u * x) * Real.exp (-u * y) = Real.exp (-u * (x + y)) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith

private lemma prod_pos (j : ℕ) : 0 < ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
  apply Finset.prod_pos
  intro i _
  positivity

private lemma exp_neg_le_one_eighth {u : ℝ} (hu : 3 ≤ u) : Real.exp (-u) ≤ 1 / 8 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h3eq : Real.exp 3 = Real.exp 1 ^ 3 := by
      have : (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 := by norm_num
      rw [this, Real.exp_nat_mul]
    rw [h3eq]
    have : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    linarith
  have hu' : (8 : ℝ) ≤ Real.exp u := h3.trans (Real.exp_le_exp.mpr hu)
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hu'

private def GoodLevel (X : Σ V : Type, SimpleGraph V) (j : ℕ) : Prop :=
  (∀ x : X.1, vdeg X.2 x ≤ 2 + 3 * 2 ^ j) ∧
  (∀ x : X.1, vdeg X.2 x = 2 + 3 * 2 ^ j →
    Nat.card {y : X.1 // X.2.Adj x y ∧ vdeg X.2 y = 2 + 3 * 2 ^ j} = 2 + 2 ^ j) ∧
  (Nat.card {x : X.1 // vdeg X.2 x = 2 + 3 * 2 ^ j} : ℝ) =
    4 * ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2)

private lemma card_subtype_eq_filter_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x : α // p x} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma goodLevel_zero
    (V : Type) [Fintype V] (G : SimpleGraph V) (e : V)
    (hge : vdeg G e = 4)
    (hgx : ∀ x, x ≠ e → vdeg G x ≤ 3)
    (hgn : ∀ x, G.Adj e x → vdeg G x = 3) :
    GoodLevel (lineStep ⟨V, G⟩) 0 := by
  dsimp only [GoodLevel, lineStep]
  have hdeg_char : ∀ w : G.edgeSet,
      vdeg G.lineGraph w ≤ 5 ∧ (vdeg G.lineGraph w = 5 ↔ e ∈ w.1) := by
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp hw
      have hdeg : vdeg G.lineGraph ⟨s(u, v), hw⟩ + 2 = vdeg G u + vdeg G v :=
        lineGraph_vdeg_add_two G u v hadj
      by_cases hu : u = e
      · have hdu : vdeg G u = 4 := hu ▸ hge
        have hdv : vdeg G v = 3 := hgn v (hu ▸ hadj)
        have hval : vdeg G.lineGraph ⟨s(u, v), hw⟩ = 5 := by omega
        exact ⟨by omega, ⟨fun _ => by simp [hu], fun _ => hval⟩⟩
      · by_cases hv : v = e
        · have hdv : vdeg G v = 4 := hv ▸ hge
          have hdu : vdeg G u = 3 := hgn u (hv ▸ hadj.symm)
          have hval : vdeg G.lineGraph ⟨s(u, v), hw⟩ = 5 := by omega
          exact ⟨by omega, ⟨fun _ => by simp [hv], fun _ => hval⟩⟩
        · have hdu := hgx u hu
          have hdv := hgx v hv
          have hval : vdeg G.lineGraph ⟨s(u, v), hw⟩ ≤ 4 := by omega
          have hne : e ∉ s(u, v) := by
            simp only [Sym2.mem_iff, not_or]
            exact ⟨Ne.symm hu, Ne.symm hv⟩
          exact ⟨by omega, ⟨fun h5 => by omega, fun he => absurd he hne⟩⟩
  have hS0 : univ.filter (fun w : G.edgeSet => vdeg G.lineGraph w = 5) =
      univ.filter (fun w : G.edgeSet => e ∈ w.1) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact (hdeg_char w).2
  have hS0_card : (univ.filter (fun w : G.edgeSet => vdeg G.lineGraph w = 5)).card = 4 := by
    rw [hS0, card_edgeSet_incident G e, hge]
  refine ⟨fun w => (hdeg_char w).1, ?_, ?_⟩
  · intro w hw
    rw [card_subtype_eq_filter_card]
    have hw5 : vdeg G.lineGraph w = 5 := by simpa using hw
    have hew : e ∈ w.1 := (hdeg_char w).2.mp hw5
    have hfilt : univ.filter (fun y : G.edgeSet => G.lineGraph.Adj w y ∧ vdeg G.lineGraph y = 5) =
        (univ.filter (fun y : G.edgeSet => vdeg G.lineGraph y = 5)).erase w := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨hadj, hy5⟩
        exact ⟨hadj.ne.symm, hy5⟩
      · rintro ⟨hne, hy5⟩
        refine ⟨?_, hy5⟩
        have hey : e ∈ y.1 := (hdeg_char y).2.mp hy5
        exact ⟨hne.symm, ⟨e, hew, hey⟩⟩
    have hw_mem : w ∈ univ.filter (fun y : G.edgeSet => vdeg G.lineGraph y = 5) :=
      mem_filter.mpr ⟨mem_univ _, hw5⟩
    have hgoal : (univ.filter (fun y : G.edgeSet => G.lineGraph.Adj w y ∧ vdeg G.lineGraph y = 5)).card = 3 := by
      rw [hfilt, card_erase_of_mem hw_mem, hS0_card]
    simpa using hgoal
  · rw [card_subtype_eq_filter_card]
    simp only [pow_zero, mul_one, range_zero, prod_empty]
    norm_num [hS0_card]

private lemma goodLevel_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    (hX : GoodLevel X j) :
    GoodLevel (lineStep X) (j + 1) := by
  let : Fintype X.1 := Fintype.ofFinite X.1
  obtain ⟨hle, hreg, hcard⟩ := hX
  dsimp only [GoodLevel, lineStep]
  let P : X.1 → Prop := fun x => vdeg X.2 x = 2 + 3 * 2 ^ j
  have hdeg_char : ∀ w : X.2.edgeSet,
      vdeg X.2.lineGraph w ≤ 2 + 3 * 2 ^ (j + 1) ∧
      (vdeg X.2.lineGraph w = 2 + 3 * 2 ^ (j + 1) ↔ ∀ x ∈ w.1, P x) := by
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : X.2.Adj u v := X.2.mem_edgeSet.mp hw
      have hdeg : vdeg X.2.lineGraph ⟨s(u, v), hw⟩ + 2 = vdeg X.2 u + vdeg X.2 v :=
        lineGraph_vdeg_add_two X.2 u v hadj
      have hdu := hle u
      have hdv := hle v
      have hD : 2 + 3 * 2 ^ (j + 1) + 2 = (2 + 3 * 2 ^ j) + (2 + 3 * 2 ^ j) := by ring
      constructor
      · omega
      · constructor
        · intro heq x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> dsimp [P] <;> omega
        · intro hP
          have hPu : vdeg X.2 u = 2 + 3 * 2 ^ j := hP u (by simp)
          have hPv : vdeg X.2 v = 2 + 3 * 2 ^ j := hP v (by simp)
          omega
  refine ⟨fun w => (hdeg_char w).1, ?_, ?_⟩
  · intro w hw
    rw [card_subtype_eq_filter_card]
    rcases w with ⟨ew, hwe⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : X.2.Adj u v := X.2.mem_edgeSet.mp hwe
      have hP : ∀ z ∈ s(u, v), P z := (hdeg_char ⟨s(u, v), hwe⟩).2.mp hw
      have hPu : P u := hP u (by simp)
      have hPv : P v := hP v (by simp)
      have hint := lineGraph_internal_degree_add_two X.2 P u v hadj hPu hPv
      have hcard_eq : (univ.filter (fun y : X.2.edgeSet =>
          X.2.lineGraph.Adj ⟨s(u, v), hwe⟩ y ∧ vdeg X.2.lineGraph y = 2 + 3 * 2 ^ (j + 1))).card =
        (univ.filter (fun y : X.2.edgeSet =>
          X.2.lineGraph.Adj ⟨s(u, v), hwe⟩ y ∧ ∀ z ∈ y.1, P z)).card := by
        congr 1
        ext y
        simp only [mem_filter, mem_univ, true_and]
        rw [(hdeg_char y).2]
      rw [hcard_eq]
      have hru : (univ.filter (fun y : X.1 => X.2.Adj u y ∧ P y)).card = 2 + 2 ^ j := by
        have := hreg u hPu
        rw [card_subtype_eq_filter_card] at this
        convert this
      have hrv : (univ.filter (fun y : X.1 => X.2.Adj v y ∧ P y)).card = 2 + 2 ^ j := by
        have := hreg v hPv
        rw [card_subtype_eq_filter_card] at this
        convert this
      have hint' : (univ.filter (fun y : X.2.edgeSet =>
          X.2.lineGraph.Adj ⟨s(u, v), hwe⟩ y ∧ ∀ z ∈ y.1, P z)).card + 2 =
          (2 + 2 ^ j) + (2 + 2 ^ j) := by
        convert hint using 1
        · congr 1; congr 1; ext y; simp
        · exact congrArg₂ (· + ·) (by convert hru.symm) (by convert hrv.symm)
      have hpow : 2 + 2 ^ (j + 1) + 2 = (2 + 2 ^ j) + (2 + 2 ^ j) := by ring
      omega
  · rw [card_subtype_eq_filter_card]
    have hS_card_eq : (univ.filter (fun w : X.2.edgeSet =>
        vdeg X.2.lineGraph w = 2 + 3 * 2 ^ (j + 1))).card =
      (univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, P x)).card := by
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact (hdeg_char w).2
    have hsum : (∑ w ∈ univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, P x),
        (∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), (1 : ℝ))) =
        ∑ x ∈ univ.filter P, ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ P y)).card : ℝ) * 1 := by
      convert sum_edgeSet_restricted X.2 P (fun _ => (1 : ℝ))
    have hlhs : ∑ w ∈ univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, P x),
        (∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), (1 : ℝ)) =
        2 * ((univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, P x)).card : ℝ) := by
      have h2 : ∀ w ∈ univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, P x),
          (∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), (1 : ℝ)) = 2 := by
        rintro ⟨ew, hwe⟩ _
        induction ew using Sym2.ind with
        | _ u v =>
          have hadj : X.2.Adj u v := X.2.mem_edgeSet.mp hwe
          rw [sum_endpoints_eq X.2 (fun _ => (1 : ℝ)) u v hadj]
          norm_num
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
      ring
    have hrhs : ∑ x ∈ univ.filter P,
        ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ P y)).card : ℝ) * 1 =
        ((univ.filter P).card : ℝ) * (2 + (2 : ℝ) ^ j) := by
      have hconst : ∀ x ∈ univ.filter P,
          ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ P y)).card : ℝ) * 1 = 2 + (2 : ℝ) ^ j := by
        intro x hx
        have hPx : P x := (mem_filter.mp hx).2
        have hrx : (univ.filter (fun y : X.1 => X.2.Adj x y ∧ P y)).card = 2 + 2 ^ j := by
          have := hreg x hPx
          rw [card_subtype_eq_filter_card] at this
          convert this
        rw [hrx, mul_one]
        push_cast
        ring
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hcard_eq : ((univ.filter P).card : ℝ) = 4 * ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
      rw [card_subtype_eq_filter_card] at hcard
      convert hcard
    have htarget : ((univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, P x)).card : ℝ) =
        4 * ∏ i ∈ range (j + 1), (1 + (2 : ℝ) ^ i / 2) := by
      rw [hlhs, hrhs, hcard_eq] at hsum
      rw [prod_range_succ]
      linarith
    convert htarget using 2

private noncomputable def Afun (X : Σ V : Type, SimpleGraph V) (j : ℕ) (v : ℝ) : ℝ :=
  (∑ᶠ x : X.1, Real.exp (-v * (2 + 3 * 2 ^ j - (vdeg X.2 x : ℝ)))) /
    (∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2))

private lemma Afun_eq_finset_sum (X : Σ V : Type, SimpleGraph V) [Fintype X.1] (j : ℕ) (v : ℝ) :
    Afun X j v =
    (∑ x : X.1, Real.exp (-v * ((2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ)))) /
      (∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2)) := by
  unfold Afun
  rw [finsum_eq_sum_of_fintype]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  push_cast
  ring_nf

private lemma Afun_lower (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) (v : ℝ)
    (hX : GoodLevel X j) :
    1 ≤ Afun X j v := by
  let : Fintype X.1 := Fintype.ofFinite X.1
  rw [Afun_eq_finset_sum, one_le_div (prod_pos j)]
  obtain ⟨_, _, hcard⟩ := hX
  let S : Finset X.1 := univ.filter (fun x => vdeg X.2 x = 2 + 3 * 2 ^ j)
  have hsum_ge : (S.card : ℝ) ≤
      ∑ x : X.1, Real.exp (-v * ((2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ))) := by
    calc (S.card : ℝ)
        = ∑ _x ∈ S, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ x ∈ S, Real.exp (-v * ((2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ))) := by
          refine sum_congr rfl fun x hx => ?_
          have hxdeg : vdeg X.2 x = 2 + 3 * 2 ^ j := (mem_filter.mp hx).2
          rw [hxdeg, sub_self, mul_zero, Real.exp_zero]
      _ ≤ ∑ x : X.1, Real.exp (-v * ((2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ))) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => (Real.exp_pos _).le
  have hPpos := prod_pos j
  rw [card_subtype_eq_filter_card] at hcard
  have hcard' : (S.card : ℝ) = 4 * ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
    convert hcard
  linarith

private lemma Afun_halve (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) (v : ℝ)
    (hle : ∀ x : X.1, vdeg X.2 x ≤ 2 + 3 * 2 ^ j) :
    Afun (lineStep X) (j + 1) v ≤ 3 * Afun X j (2 * v) := by
  let : Fintype X.1 := Fintype.ofFinite X.1
  change Afun ⟨X.2.edgeSet, X.2.lineGraph⟩ (j + 1) v ≤ 3 * Afun X j (2 * v)
  rw [Afun_eq_finset_sum ⟨X.2.edgeSet, X.2.lineGraph⟩, Afun_eq_finset_sum X]
  let P : ℕ → ℝ := fun k => ∏ i ∈ range k, (1 + (2 : ℝ) ^ i / 2)
  change (∑ w : X.2.edgeSet, Real.exp (-v * ((2 + 3 * 2 ^ (j + 1) : ℕ) - (vdeg X.2.lineGraph w : ℝ)))) /
      P (j + 1) ≤
    3 * ((∑ x : X.1, Real.exp (-(2 * v) * ((2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ)))) / P j)
  let g : X.1 → ℝ := fun x => (2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ)
  have hnum : ∑ w : X.2.edgeSet,
      Real.exp (-v * ((2 + 3 * 2 ^ (j + 1) : ℕ) - (vdeg X.2.lineGraph w : ℝ))) ≤
      ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * ∑ x : X.1, Real.exp (-(2 * v) * g x) := by
    have hstep1 : ∑ w : X.2.edgeSet,
        Real.exp (-v * ((2 + 3 * 2 ^ (j + 1) : ℕ) - (vdeg X.2.lineGraph w : ℝ))) ≤
        ∑ w : X.2.edgeSet, (∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), Real.exp (-(2 * v) * g x)) / 2 := by
      refine sum_le_sum fun w _ => ?_
      rcases w with ⟨ew, hw⟩
      induction ew using Sym2.ind with
      | _ x y =>
        have hadj : X.2.Adj x y := X.2.mem_edgeSet.mp hw
        have hdeg : vdeg X.2.lineGraph ⟨s(x, y), hw⟩ + 2 = vdeg X.2 x + vdeg X.2 y :=
          lineGraph_vdeg_add_two X.2 x y hadj
        have hgap : ((2 + 3 * 2 ^ (j + 1) : ℕ) : ℝ) - (vdeg X.2.lineGraph ⟨s(x, y), hw⟩ : ℝ) =
            g x + g y := by
          dsimp [g]
          have hdegR : (vdeg X.2.lineGraph ⟨s(x, y), hw⟩ : ℝ) + 2 =
              (vdeg X.2 x : ℝ) + (vdeg X.2 y : ℝ) := by exact_mod_cast hdeg
          have hpow : ((2 + 3 * 2 ^ (j + 1) : ℕ) : ℝ) + 2 =
              ((2 + 3 * 2 ^ j : ℕ) : ℝ) + ((2 + 3 * 2 ^ j : ℕ) : ℝ) := by
            push_cast; ring
          linarith
        rw [hgap, sum_endpoints_eq X.2 (fun z => Real.exp (-(2 * v) * g z)) x y hadj]
        exact exp_am_gm v (g x) (g y)
    have hsum_all : (∑ w : X.2.edgeSet, ∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1),
        Real.exp (-(2 * v) * g x)) =
        ∑ x : X.1, (vdeg X.2 x : ℝ) * Real.exp (-(2 * v) * g x) := by
      have h0 : (∑ w ∈ univ.filter (fun w : X.2.edgeSet => ∀ x ∈ w.1, True),
          ∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), Real.exp (-(2 * v) * g x)) =
          ∑ x ∈ univ.filter (fun _ : X.1 => True),
            ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ True)).card : ℝ) * Real.exp (-(2 * v) * g x) := by
        convert sum_edgeSet_restricted X.2 (fun _ => True) (fun x => Real.exp (-(2 * v) * g x))
      simp only [imp_true_iff, filter_true, and_true] at h0
      rw [h0]
      refine sum_congr rfl fun x _ => ?_
      have hc : (univ.filter (fun y : X.1 => X.2.Adj x y)).card = vdeg X.2 x := by
        rw [vdeg_eq_degree, ← X.2.card_neighborFinset_eq_degree]
        congr 1; ext y; simp [mem_neighborFinset]
      rw [hc]
    calc ∑ w : X.2.edgeSet,
          Real.exp (-v * ((2 + 3 * 2 ^ (j + 1) : ℕ) - (vdeg X.2.lineGraph w : ℝ)))
        ≤ (∑ w : X.2.edgeSet, ∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1),
            Real.exp (-(2 * v) * g x)) / 2 := by
          rw [sum_div]; exact hstep1
      _ = (∑ x : X.1, (vdeg X.2 x : ℝ) * Real.exp (-(2 * v) * g x)) / 2 := by
          rw [hsum_all]
      _ ≤ (∑ x : X.1, ((2 + 3 * 2 ^ j : ℕ) : ℝ) * Real.exp (-(2 * v) * g x)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          refine sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle x) (Real.exp_pos _).le
      _ = ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * ∑ x : X.1, Real.exp (-(2 * v) * g x) := by
          rw [← mul_sum]; ring
  have hPsucc : P (j + 1) = P j * (1 + (2 : ℝ) ^ j / 2) := by
    dsimp [P]; rw [prod_range_succ]
  rw [hPsucc]
  have hPpos : 0 < P j := prod_pos j
  have hfac_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ j / 2 := by positivity
  have hratio : ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 ≤ 3 * (1 + (2 : ℝ) ^ j / 2) := by
    push_cast; linarith
  have hsum_nonneg : 0 ≤ ∑ x : X.1, Real.exp (-(2 * v) * g x) :=
    sum_nonneg fun x _ => (Real.exp_pos _).le
  rw [div_le_iff₀ (mul_pos hPpos hfac_pos)]
  calc ∑ w : X.2.edgeSet,
        Real.exp (-v * ((2 + 3 * 2 ^ (j + 1) : ℕ) - (vdeg X.2.lineGraph w : ℝ)))
      ≤ ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * ∑ x : X.1, Real.exp (-(2 * v) * g x) := hnum
    _ ≤ 3 * (1 + (2 : ℝ) ^ j / 2) * ∑ x : X.1, Real.exp (-(2 * v) * g x) :=
        mul_le_mul_of_nonneg_right hratio hsum_nonneg
    _ = 3 * ((∑ x : X.1, Real.exp (-(2 * v) * g x)) / P j) * (P j * (1 + (2 : ℝ) ^ j / 2)) := by
        field_simp [hPpos.ne']

private lemma Afun_large_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    (v : ℝ) (hv : 3 ≤ v) (hX : GoodLevel X j) :
    Afun (lineStep X) (j + 1) v - 4 ≤ 16 + (Afun X j v - 4) / 2 := by
  let : Fintype X.1 := Fintype.ofFinite X.1
  have hX' : GoodLevel (lineStep X) (j + 1) := goodLevel_step X j hX
  obtain ⟨hle, hreg, hcard⟩ := hX
  obtain ⟨_, _, hcard'⟩ := hX'
  have hv_pos : 0 < v := by linarith
  have hexp_le : Real.exp (-v) ≤ 1 / 8 := exp_neg_le_one_eighth hv
  let P : ℕ → ℝ := fun k => ∏ i ∈ range k, (1 + (2 : ℝ) ^ i / 2)
  let g : X.1 → ℝ := fun x => (2 + 3 * 2 ^ j : ℕ) - (vdeg X.2 x : ℝ)
  let g' : X.2.edgeSet → ℝ := fun w => (2 + 3 * 2 ^ (j + 1) : ℕ) - (vdeg X.2.lineGraph w : ℝ)
  let Q : X.1 → Prop := fun x => vdeg X.2 x = 2 + 3 * 2 ^ j
  let S : Finset X.1 := univ.filter Q
  let T : Finset X.1 := univ.filter (fun x => ¬ Q x)
  let S' : Finset X.2.edgeSet := univ.filter (fun w => vdeg X.2.lineGraph w = 2 + 3 * 2 ^ (j + 1))
  let T' : Finset X.2.edgeSet := univ.filter (fun w => vdeg X.2.lineGraph w ≠ 2 + 3 * 2 ^ (j + 1))
  have hcard_S : (S.card : ℝ) = 4 * P j := by
    rw [card_subtype_eq_filter_card] at hcard
    convert hcard
  have hcard_S' : (S'.card : ℝ) = 4 * P (j + 1) := by
    dsimp only [lineStep] at hcard'
    rw [card_subtype_eq_filter_card] at hcard'
    convert hcard'
  have hB_eq : Afun X j v - 4 = (∑ x ∈ T, Real.exp (-v * g x)) / P j := by
    rw [Afun_eq_finset_sum X]
    have hsplit : ∑ x : X.1, Real.exp (-v * g x) =
        (∑ x ∈ S, Real.exp (-v * g x)) + ∑ x ∈ T, Real.exp (-v * g x) := by
      rw [← sum_filter_add_sum_filter_not univ Q]
    have hSsum : ∑ x ∈ S, Real.exp (-v * g x) = 4 * P j := by
      have h1 : ∀ x ∈ S, Real.exp (-v * g x) = 1 := by
        intro x hx
        have hxdeg : vdeg X.2 x = 2 + 3 * 2 ^ j := (mem_filter.mp hx).2
        dsimp [g]; rw [hxdeg, sub_self, mul_zero, Real.exp_zero]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      exact hcard_S
    have hPpos := prod_pos j
    change (∑ x : X.1, Real.exp (-v * g x)) / P j - 4 = _
    rw [hsplit, hSsum, add_div, mul_div_cancel_right₀ _ hPpos.ne']
    ring
  have hB'_eq : Afun (lineStep X) (j + 1) v - 4 = (∑ w ∈ T', Real.exp (-v * g' w)) / P (j + 1) := by
    change Afun ⟨X.2.edgeSet, X.2.lineGraph⟩ (j + 1) v - 4 = _
    rw [Afun_eq_finset_sum ⟨X.2.edgeSet, X.2.lineGraph⟩]
    have hsplit : ∑ w : X.2.edgeSet, Real.exp (-v * g' w) =
        (∑ w ∈ S', Real.exp (-v * g' w)) + ∑ w ∈ T', Real.exp (-v * g' w) := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun w : X.2.edgeSet => vdeg X.2.lineGraph w = 2 + 3 * 2 ^ (j + 1))]
    have hS'sum : ∑ w ∈ S', Real.exp (-v * g' w) = 4 * P (j + 1) := by
      have h1 : ∀ w ∈ S', Real.exp (-v * g' w) = 1 := by
        intro w hw
        have hwdeg : vdeg X.2.lineGraph w = 2 + 3 * 2 ^ (j + 1) := (mem_filter.mp hw).2
        dsimp [g']; rw [hwdeg, sub_self, mul_zero, Real.exp_zero]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      exact hcard_S'
    have hPpos := prod_pos (j + 1)
    change (∑ w : X.2.edgeSet, Real.exp (-v * g' w)) / P (j + 1) - 4 = _
    rw [hsplit, hS'sum, add_div, mul_div_cancel_right₀ _ hPpos.ne']
    ring
  let E_cross : Finset X.2.edgeSet :=
    univ.filter (fun w => (∃ x ∈ w.1, Q x) ∧ (∃ y ∈ w.1, ¬ Q y))
  let E_int : Finset X.2.edgeSet :=
    univ.filter (fun w => ∀ x ∈ w.1, ¬ Q x)
  have hdisj : Disjoint E_cross E_int := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨⟨x, hx, hQx⟩, _⟩ := (mem_filter.mp hw1).2
    exact (mem_filter.mp hw2).2 x hx hQx
  have hT'_sub : T' ⊆ E_cross ∪ E_int := by
    rintro ⟨ew, hwe⟩ hw
    induction ew using Sym2.ind with
    | _ x y =>
      have hne : vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ ≠ 2 + 3 * 2 ^ (j + 1) := (mem_filter.mp hw).2
      have hadj : X.2.Adj x y := X.2.mem_edgeSet.mp hwe
      have hdeg : vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ + 2 = vdeg X.2 x + vdeg X.2 y :=
        lineGraph_vdeg_add_two X.2 x y hadj
      have hD : 2 + 3 * 2 ^ (j + 1) + 2 = (2 + 3 * 2 ^ j) + (2 + 3 * 2 ^ j) := by ring
      have hnotboth : ¬(Q x ∧ Q y) := by
        rintro ⟨hQx, hQy⟩
        apply hne
        dsimp [Q] at hQx hQy
        omega
      rw [mem_union]
      by_cases hQx : Q x
      · left
        rw [mem_filter]
        refine ⟨mem_univ _, ⟨x, by simp, hQx⟩, ⟨y, by simp, fun hQy => hnotboth ⟨hQx, hQy⟩⟩⟩
      · by_cases hQy : Q y
        · left
          rw [mem_filter]
          refine ⟨mem_univ _, ⟨y, by simp, hQy⟩, ⟨x, by simp, hQx⟩⟩
        · right
          rw [mem_filter]
          refine ⟨mem_univ _, fun z hz => ?_⟩
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> assumption
  have hT'_sum_le : ∑ w ∈ T', Real.exp (-v * g' w) ≤
      (∑ w ∈ E_cross, Real.exp (-v * g' w)) + ∑ w ∈ E_int, Real.exp (-v * g' w) := by
    calc ∑ w ∈ T', Real.exp (-v * g' w)
        ≤ ∑ w ∈ E_cross ∪ E_int, Real.exp (-v * g' w) :=
          sum_le_sum_of_subset_of_nonneg hT'_sub fun _ _ _ => (Real.exp_pos _).le
      _ = (∑ w ∈ E_cross, Real.exp (-v * g' w)) + ∑ w ∈ E_int, Real.exp (-v * g' w) :=
          sum_union hdisj
  have hcross_bound : ∑ w ∈ E_cross, Real.exp (-v * g' w) ≤
      (4 * P j * (2 * (2 : ℝ) ^ j)) * Real.exp (-v) := by
    have hterm : ∀ w ∈ E_cross, Real.exp (-v * g' w) ≤ Real.exp (-v) := by
      rintro ⟨ew, hwe⟩ hw
      induction ew using Sym2.ind with
      | _ x y =>
        have hadj : X.2.Adj x y := X.2.mem_edgeSet.mp hwe
        have hdeg : vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ + 2 = vdeg X.2 x + vdeg X.2 y :=
          lineGraph_vdeg_add_two X.2 x y hadj
        have hD : 2 + 3 * 2 ^ (j + 1) + 2 = (2 + 3 * 2 ^ j) + (2 + 3 * 2 ^ j) := by ring
        have ⟨_, ⟨z, hz, hnotQz⟩⟩ := (mem_filter.mp hw).2
        have hdu := hle x
        have hdv := hle y
        have hlt : vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ + 1 ≤ 2 + 3 * 2 ^ (j + 1) := by
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> dsimp [Q] at hnotQz <;> omega
        have hg1 : 1 ≤ g' ⟨s(x, y), hwe⟩ := by
          dsimp [g']
          have : (vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ : ℝ) + 1 ≤ (2 + 3 * 2 ^ (j + 1) : ℕ) := by
            exact_mod_cast hlt
          linarith
        exact Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ w ∈ E_cross, Real.exp (-v * g' w)
        ≤ ∑ _w ∈ E_cross, Real.exp (-v) := sum_le_sum hterm
      _ = (E_cross.card : ℝ) * Real.exp (-v) := by rw [sum_const, nsmul_eq_mul]
      _ = (4 * P j * (2 * (2 : ℝ) ^ j)) * Real.exp (-v) := by
          congr 1
          have hcross_eq : (E_cross.card : ℝ) =
              ∑ x ∈ univ.filter Q, ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card : ℝ) := by
            convert card_cross_edges X.2 Q
          rw [hcross_eq]
          have hdeg_out : ∀ x ∈ univ.filter Q,
              ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card : ℝ) = 2 * (2 : ℝ) ^ j := by
            intro x hx
            have hQx : vdeg X.2 x = 2 + 3 * 2 ^ j := (mem_filter.mp hx).2
            have hin : (univ.filter (fun y : X.1 => X.2.Adj x y ∧ Q y)).card = 2 + 2 ^ j := by
              have := hreg x hQx
              rw [card_subtype_eq_filter_card] at this
              convert this
            have htot : (univ.filter (fun y : X.1 => X.2.Adj x y ∧ Q y)).card +
                (univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card = vdeg X.2 x := by
              rw [vdeg_eq_degree, ← X.2.card_neighborFinset_eq_degree]
              have hsplit := card_filter_add_card_filter_not (s := X.2.neighborFinset x) Q
              rw [← hsplit]
              congr 1 <;> (congr 1; ext y; simp [mem_neighborFinset])
            have hout : (univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card = 2 * 2 ^ j := by
              omega
            rw [hout]; push_cast; ring
          rw [sum_congr rfl hdeg_out, sum_const, nsmul_eq_mul]
          rw [hcard_S]
  have hint_bound : ∑ w ∈ E_int, Real.exp (-v * g' w) ≤
      ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * Real.exp (-v) * ∑ x ∈ T, Real.exp (-v * g x) := by
    have hstep1 : ∑ w ∈ E_int, Real.exp (-v * g' w) ≤
        (∑ w ∈ E_int, ∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), Real.exp (-(2 * v) * g x)) / 2 := by
      rw [sum_div]
      refine sum_le_sum fun w _ => ?_
      rcases w with ⟨ew, hwe⟩
      induction ew using Sym2.ind with
      | _ x y =>
        have hadj : X.2.Adj x y := X.2.mem_edgeSet.mp hwe
        have hdeg : vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ + 2 = vdeg X.2 x + vdeg X.2 y :=
          lineGraph_vdeg_add_two X.2 x y hadj
        have hgap : g' ⟨s(x, y), hwe⟩ = g x + g y := by
          dsimp [g, g']
          have hdegR : (vdeg X.2.lineGraph ⟨s(x, y), hwe⟩ : ℝ) + 2 =
              (vdeg X.2 x : ℝ) + (vdeg X.2 y : ℝ) := by exact_mod_cast hdeg
          have hpow : ((2 + 3 * 2 ^ (j + 1) : ℕ) : ℝ) + 2 =
              ((2 + 3 * 2 ^ j : ℕ) : ℝ) + ((2 + 3 * 2 ^ j : ℕ) : ℝ) := by
            push_cast; ring
          linarith
        rw [hgap, sum_endpoints_eq X.2 (fun z => Real.exp (-(2 * v) * g z)) x y hadj]
        exact exp_am_gm v (g x) (g y)
    have hsum_int : ∑ w ∈ E_int, ∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1), Real.exp (-(2 * v) * g x) =
        ∑ x ∈ T, ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card : ℝ) *
          Real.exp (-(2 * v) * g x) := by
      convert sum_edgeSet_restricted X.2 (fun x => ¬ Q x) (fun x => Real.exp (-(2 * v) * g x))
    calc ∑ w ∈ E_int, Real.exp (-v * g' w)
        ≤ (∑ x ∈ T, ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card : ℝ) *
            Real.exp (-(2 * v) * g x)) / 2 := by
          calc _ ≤ (∑ w ∈ E_int, ∑ x ∈ univ.filter (fun x : X.1 => x ∈ w.1),
                Real.exp (-(2 * v) * g x)) / 2 := hstep1
            _ = _ := by rw [hsum_int]
      _ ≤ (∑ x ∈ T, ((2 + 3 * 2 ^ j : ℕ) : ℝ) * (Real.exp (-v) * Real.exp (-v * g x))) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          refine sum_le_sum fun x hx => ?_
          have hne : vdeg X.2 x ≠ 2 + 3 * 2 ^ j := (mem_filter.mp hx).2
          have hle_x := hle x
          have hdeg_le : ((univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card : ℝ) ≤
              (2 + 3 * 2 ^ j : ℕ) := by
            have hsub : univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y) ⊆ X.2.neighborFinset x := by
              intro y hy; rw [mem_neighborFinset]; exact (mem_filter.mp hy).2.1
            have hc : (univ.filter (fun y : X.1 => X.2.Adj x y ∧ ¬ Q y)).card ≤ vdeg X.2 x := by
              rw [vdeg_eq_degree, ← X.2.card_neighborFinset_eq_degree]; exact card_le_card hsub
            exact_mod_cast hc.trans hle_x
          have hg1 : 1 ≤ g x := by
            dsimp [g]
            have : (vdeg X.2 x : ℝ) + 1 ≤ (2 + 3 * 2 ^ j : ℕ) := by
              exact_mod_cast (show vdeg X.2 x + 1 ≤ 2 + 3 * 2 ^ j by omega)
            linarith
          have hexp2 : Real.exp (-(2 * v) * g x) ≤ Real.exp (-v) * Real.exp (-v * g x) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul hdeg_le hexp2 (Real.exp_pos _).le (by positivity)
      _ = ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * Real.exp (-v) * ∑ x ∈ T, Real.exp (-v * g x) := by
          rw [← mul_sum, ← mul_sum]; ring
  rw [hB'_eq, hB_eq]
  have hPsucc : P (j + 1) = P j * (1 + (2 : ℝ) ^ j / 2) := by
    dsimp [P]; rw [prod_range_succ]
  rw [hPsucc]
  have hPpos : 0 < P j := prod_pos j
  have hfac_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ j / 2 := by positivity
  have hR_nonneg : 0 ≤ ∑ x ∈ T, Real.exp (-v * g x) :=
    sum_nonneg fun x _ => (Real.exp_pos _).le
  have h1_bound : (4 * P j * (2 * (2 : ℝ) ^ j)) * Real.exp (-v) ≤
      16 * (P j * (1 + (2 : ℝ) ^ j / 2)) := by
    have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    have h16 : (4 * (2 * (2 : ℝ) ^ j)) * Real.exp (-v) ≤ 16 * (1 + (2 : ℝ) ^ j / 2) := by
      calc (4 * (2 * (2 : ℝ) ^ j)) * Real.exp (-v)
          ≤ (4 * (2 * (2 : ℝ) ^ j)) * (1 / 8) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ 16 * (1 + (2 : ℝ) ^ j / 2) := by linarith
    have h16' := mul_le_mul_of_nonneg_left h16 hPpos.le
    linarith
  have h2_bound : ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * Real.exp (-v) ≤
      (1 + (2 : ℝ) ^ j / 2) / 2 := by
    have h3 : ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 ≤ 3 * (1 + (2 : ℝ) ^ j / 2) := by
      push_cast; linarith
    calc ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * Real.exp (-v)
        ≤ (3 * (1 + (2 : ℝ) ^ j / 2)) * (1 / 8) :=
          mul_le_mul h3 hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (1 + (2 : ℝ) ^ j / 2) / 2 := by linarith
  rw [div_le_iff₀ (mul_pos hPpos hfac_pos)]
  calc ∑ w ∈ T', Real.exp (-v * g' w)
      ≤ (4 * P j * (2 * (2 : ℝ) ^ j)) * Real.exp (-v) +
        ((2 + 3 * 2 ^ j : ℕ) : ℝ) / 2 * Real.exp (-v) * ∑ x ∈ T, Real.exp (-v * g x) :=
          hT'_sum_le.trans (add_le_add hcross_bound hint_bound)
    _ ≤ 16 * (P j * (1 + (2 : ℝ) ^ j / 2)) +
        ((1 + (2 : ℝ) ^ j / 2) / 2) * ∑ x ∈ T, Real.exp (-v * g x) :=
          add_le_add h1_bound (mul_le_mul_of_nonneg_right h2_bound hR_nonneg)
    _ = (16 + (∑ x ∈ T, Real.exp (-v * g x)) / P j / 2) * (P j * (1 + (2 : ℝ) ^ j / 2)) := by
          field_simp [hPpos.ne']

end GrahamH1Proof

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro V _ G _ e ge gx gn _ A u hu
  have hge : GrahamH1Proof.vdeg G e = 4 := by rw [GrahamH1Proof.vdeg_eq_degree]; exact ge
  have hgx : ∀ x, x ≠ e → GrahamH1Proof.vdeg G x ≤ 3 := by
    intro x hx; rw [GrahamH1Proof.vdeg_eq_degree]; rcases gx x hx with h | h <;> omega
  have hgn : ∀ x, G.Adj e x → GrahamH1Proof.vdeg G x = 3 := by
    intro x hx; rw [GrahamH1Proof.vdeg_eq_degree]; exact gn x hx
  have hgood : ∀ j : ℕ, GrahamH1Proof.GoodLevel ((lineStep^[j + 1]) ⟨V, G⟩) j := by
    intro j
    induction j with
    | zero => exact GrahamH1Proof.goodLevel_zero V G e hge hgx hgn
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have : Finite ((lineStep^[j + 1]) ⟨V, G⟩).1 :=
        GrahamH1Proof.lineStep_iter_finite ⟨V, G⟩ (j + 1)
      exact GrahamH1Proof.goodLevel_step _ j ih
  have hA_eq : ∀ (j : ℕ) (v : ℝ), A j v = GrahamH1Proof.Afun ((lineStep^[j + 1]) ⟨V, G⟩) j v := by
    intro j v; rfl
  have hlarge : ∀ (v : ℝ), 3 ≤ v → ∃ M : ℝ, ∀ j : ℕ, A j v ≤ M := by
    intro v hv
    refine ⟨4 + max (A 0 v - 4) 32, fun j => ?_⟩
    have hBj : A j v - 4 ≤ max (A 0 v - 4) 32 := by
      induction j with
      | zero => exact le_max_left _ _
      | succ j ih =>
        have hstep : A (j + 1) v - 4 ≤ 16 + (A j v - 4) / 2 := by
          rw [hA_eq (j + 1) v, hA_eq j v, Function.iterate_succ_apply']
          have : Finite ((lineStep^[j + 1]) ⟨V, G⟩).1 :=
            GrahamH1Proof.lineStep_iter_finite ⟨V, G⟩ (j + 1)
          exact GrahamH1Proof.Afun_large_step _ j v hv (hgood j)
        have h32 : (32 : ℝ) ≤ max (A 0 v - 4) 32 := le_max_right _ _
        linarith
    linarith
  have hbound : ∀ (k : ℕ) (v : ℝ), 0 < v → 3 ≤ (2 : ℝ) ^ k * v → ∃ M : ℝ, ∀ j : ℕ, A j v ≤ M := by
    intro k
    induction k with
    | zero =>
      intro v _ hv
      rw [pow_zero, one_mul] at hv
      exact hlarge v hv
    | succ k ih =>
      intro v hv hkv
      have h2v : 3 ≤ (2 : ℝ) ^ k * (2 * v) := by
        rw [pow_succ] at hkv; linarith
      obtain ⟨M, hM⟩ := ih (2 * v) (by positivity) h2v
      refine ⟨max (A 0 v) (3 * M), fun j => ?_⟩
      cases j with
      | zero => exact le_max_left _ _
      | succ j =>
        have hstep : A (j + 1) v ≤ 3 * A j (2 * v) := by
          rw [hA_eq (j + 1) v, hA_eq j (2 * v), Function.iterate_succ_apply']
          have : Finite ((lineStep^[j + 1]) ⟨V, G⟩).1 :=
            GrahamH1Proof.lineStep_iter_finite ⟨V, G⟩ (j + 1)
          exact GrahamH1Proof.Afun_halve _ j v (hgood j).1
        exact hstep.trans (le_trans (by linarith [hM j]) (le_max_right _ _))
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / u)
  have hpow_ge : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  have hku : 3 ≤ (2 : ℝ) ^ k * u := by
    have h1 : 3 < (k : ℝ) * u := (div_lt_iff₀ hu).mp hk
    have h2 : (k : ℝ) * u ≤ (2 : ℝ) ^ k * u := mul_le_mul_of_nonneg_right hpow_ge hu.le
    linarith
  obtain ⟨M, hM⟩ := hbound k u hu hku
  refine ⟨M, fun j => ⟨?_, hM j⟩⟩
  rw [hA_eq j u]
  have : Finite ((lineStep^[j + 1]) ⟨V, G⟩).1 :=
    GrahamH1Proof.lineStep_iter_finite ⟨V, G⟩ (j + 1)
  exact GrahamH1Proof.Afun_lower _ j u (hgood j)
