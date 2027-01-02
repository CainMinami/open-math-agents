import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

namespace GrahamH2Proof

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


private lemma H1_bound : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro V _ G _ e ge gx gn _ A u hu
  have hge : vdeg G e = 4 := by rw [vdeg_eq_degree]; exact ge
  have hgx : ∀ x, x ≠ e → vdeg G x ≤ 3 := by
    intro x hx; rw [vdeg_eq_degree]; rcases gx x hx with h | h <;> omega
  have hgn : ∀ x, G.Adj e x → vdeg G x = 3 := by
    intro x hx; rw [vdeg_eq_degree]; exact gn x hx
  have hgood : ∀ j : ℕ, GoodLevel ((lineStep^[j + 1]) ⟨V, G⟩) j := by
    intro j
    induction j with
    | zero => exact goodLevel_zero V G e hge hgx hgn
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have : Finite ((lineStep^[j + 1]) ⟨V, G⟩).1 :=
        lineStep_iter_finite ⟨V, G⟩ (j + 1)
      exact goodLevel_step _ j ih
  have hA_eq : ∀ (j : ℕ) (v : ℝ), A j v = Afun ((lineStep^[j + 1]) ⟨V, G⟩) j v := by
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
            lineStep_iter_finite ⟨V, G⟩ (j + 1)
          exact Afun_large_step _ j v hv (hgood j)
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
            lineStep_iter_finite ⟨V, G⟩ (j + 1)
          exact Afun_halve _ j v (hgood j).1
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
    lineStep_iter_finite ⟨V, G⟩ (j + 1)
  exact Afun_lower _ j u (hgood j)


-- ============================================================
-- H2 proof machinery
-- ============================================================

private def lineIter (X : Σ V : Type, SimpleGraph V) : ℕ → Σ V : Type, SimpleGraph V
  | 0 => X
  | k + 1 => lineStep (lineIter X k)

private lemma lineIter_eq (X : Σ V : Type, SimpleGraph V) :
    ∀ k : ℕ, lineIter X k = (lineStep^[k]) X
  | 0 => rfl
  | k + 1 => by
    simp only [lineIter, Function.iterate_succ_apply', lineIter_eq X k]

private lemma lineIter_add (X : Σ V : Type, SimpleGraph V) (a : ℕ) :
    ∀ b : ℕ, lineIter (lineIter X a) b = lineIter X (a + b)
  | 0 => rfl
  | b + 1 => by
    change lineStep (lineIter (lineIter X a) b) = lineStep (lineIter X (a + b))
    rw [lineIter_add X a b]

private lemma lineIter_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    ∀ k : ℕ, Finite (lineIter X k).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
    have : Finite (lineIter X k).1 := lineIter_finite X k
    exact lineStep_finite (lineIter X k)

private def Δ (i : ℕ) : ℝ := 2 + 3 * (2 : ℝ) ^ i

private lemma Δ_pos (i : ℕ) : 0 < Δ i := by
  unfold Δ; positivity

private lemma Δ_succ (i : ℕ) : Δ (i + 1) = 2 * Δ i - 2 := by
  unfold Δ; rw [pow_succ]; ring

private noncomputable def gap (X : Σ V : Type, SimpleGraph V) (i : ℕ) (x : X.1) : ℝ :=
  Δ i - (vdeg X.2 x : ℝ)

private lemma gap_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (i : ℕ)
    (u v : X.1) (hw : s(u, v) ∈ X.2.edgeSet) :
    gap (lineStep X) (i + 1) ⟨s(u, v), hw⟩ = gap X i u + gap X i v := by
  let : Fintype X.1 := Fintype.ofFinite X.1
  unfold gap
  have hd : vdeg X.2.lineGraph ⟨s(u, v), hw⟩ + 2 = vdeg X.2 u + vdeg X.2 v :=
    lineGraph_vdeg_add_two X.2 u v (X.2.mem_edgeSet.mp hw)
  have hd' : (vdeg X.2.lineGraph ⟨s(u, v), hw⟩ : ℝ) + 2 = (vdeg X.2 u : ℝ) + (vdeg X.2 v : ℝ) := by
    exact_mod_cast hd
  have hΔ := Δ_succ i
  change Δ (i + 1) - (vdeg X.2.lineGraph ⟨s(u, v), hw⟩ : ℝ) =
    (Δ i - (vdeg X.2 u : ℝ)) + (Δ i - (vdeg X.2 v : ℝ))
  linarith

-- General symmetric handshake identity on H.edgeSet
private lemma two_mul_sum_edgeSet_eq_sum_neighborFinset
    {V : Type} [Fintype V] (H : SimpleGraph V)
    (F : V → V → ℝ) (hsym : ∀ x y, F x y = F y x) :
    2 * ∑ e : H.edgeSet, Sym2.lift ⟨F, hsym⟩ e.1 =
      ∑ x : V, ∑ y ∈ H.neighborFinset x, F x y := by
  let P := {p : V × V // H.Adj p.1 p.2}
  let π : P → H.edgeSet := fun p => ⟨s(p.1.1, p.1.2), H.mem_edgeSet.mpr p.2⟩
  have hfib : ∑ p : P, F p.1.1 p.1.2 =
      ∑ e : H.edgeSet, ∑ p ∈ univ.filter (fun p : P => π p = e), F p.1.1 p.1.2 := by
    exact (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := π)
      (f := fun p : P => F p.1.1 p.1.2) (fun _ _ => mem_univ _)).symm
  have hfiber_val : ∀ e : H.edgeSet,
      ∑ p ∈ univ.filter (fun p : P => π p = e), F p.1.1 p.1.2 =
        2 * Sym2.lift ⟨F, hsym⟩ e.1 := by
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := H.mem_edgeSet.mp hw
      have hne : u ≠ v := hadj.ne
      let p1 : P := ⟨(u, v), hadj⟩
      let p2 : P := ⟨(v, u), hadj.symm⟩
      have hpne : p1 ≠ p2 := by
        intro h
        have := congrArg (fun p : P => p.1.1) h
        exact hne this
      have hset : univ.filter (fun p : P => π p = ⟨s(u, v), hw⟩) = {p1, p2} := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, p1, p2, π]
        constructor
        · intro heq
          have hval : s(a, b) = s(u, v) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rfl
          · right; rfl
        · rintro (h | h)
          · cases h; rfl
          · cases h; exact Subtype.ext Sym2.eq_swap
      rw [hset, sum_pair hpne]
      change F u v + F v u = 2 * F u v
      rw [hsym v u]; ring
  have hlhs : ∑ p : P, F p.1.1 p.1.2 = 2 * ∑ e : H.edgeSet, Sym2.lift ⟨F, hsym⟩ e.1 := by
    rw [hfib]
    simp_rw [hfiber_val]
    rw [← Finset.mul_sum]
  rw [← hlhs]
  -- Now equate ∑ p : P, F p.1.1 p.1.2 with ∑ x, ∑ y ∈ H.neighborFinset x, F x y
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1.1, p.1.2⟩) ?_ ?_ ?_ ?_
  · intro p _
    simp only [mem_sigma, mem_univ, mem_neighborFinset, true_and]
    exact p.2
  · rintro ⟨⟨a1, b1⟩, h1⟩ _ ⟨⟨a2, b2⟩, h2⟩ _ heq
    have ha : a1 = a2 := congrArg Sigma.fst heq
    subst ha
    have hb : b1 = b2 := by simpa using heq
    subst hb
    rfl
  · rintro ⟨x, y⟩ hmem
    simp only [mem_sigma, mem_univ, mem_neighborFinset, true_and] at hmem
    exact ⟨⟨(x, y), hmem⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma sum_edge_avg {V : Type} [Fintype V] (H : SimpleGraph V) (f : V → ℝ) :
    ∑ e : H.edgeSet, Sym2.lift ⟨fun x y => (f x + f y) / 2, fun x y => by ring⟩ e.1 =
      (1 / 2) * ∑ x : V, (vdeg H x : ℝ) * f x := by
  have h2 := two_mul_sum_edgeSet_eq_sum_neighborFinset H (fun x y => (f x + f y) / 2) (fun x y => by ring)
  have hrhs : ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x + f y) / 2 =
      ∑ x : V, (vdeg H x : ℝ) * f x := by
    have hsplit : ∑ x : V, ∑ y ∈ H.neighborFinset x, (f x + f y) / 2 =
        (∑ x : V, ∑ _y ∈ H.neighborFinset x, f x / 2) +
        (∑ x : V, ∑ y ∈ H.neighborFinset x, f y / 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => by ring
    have h1 : ∑ x : V, ∑ _y ∈ H.neighborFinset x, f x / 2 =
        (1 / 2) * ∑ x : V, (vdeg H x : ℝ) * f x := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree, ← vdeg_eq_degree]
      ring
    have h2' : ∑ x : V, ∑ y ∈ H.neighborFinset x, f y / 2 =
        (1 / 2) * ∑ x : V, (vdeg H x : ℝ) * f x := by
      have hswap : ∑ x : V, ∑ y ∈ H.neighborFinset x, f y / 2 =
          ∑ y : V, ∑ _x ∈ H.neighborFinset y, f y / 2 := by
        have hconv : ∀ x : V, H.neighborFinset x = univ.filter (fun y => H.Adj x y) := by
          intro x; ext y; simp [mem_neighborFinset]
        simp_rw [hconv, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        simp [H.adj_comm]
      rw [hswap]
      exact h1
    rw [hsplit, h1, h2']; ring
  linarith

-- ============================================================
-- Part 1: Upper bound via convexity (AM-GM + exp bound)
-- ============================================================

private lemma sum_fintype_irrel {α : Type} (f1 f2 : Fintype α) (g : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α f1) g = @Finset.sum α ℝ _ (@Finset.univ α f2) g := by
  cases Subsingleton.elim f1 f2; rfl

private lemma upper_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (i : ℕ) (α : ℝ) :
    (∑ᶠ e : (lineStep X).1, Real.exp (-α * gap (lineStep X) (i + 1) e)) ≤
      (Δ i / 2) * ∑ᶠ x : X.1, Real.exp (-(2 * α + 1 / Δ i) * gap X i x) := by
  have hfin1 : Finite (lineStep X).1 := lineStep_finite X
  let : Fintype X.1 := Fintype.ofFinite X.1
  let : Fintype (lineStep X).1 := Fintype.ofFinite (lineStep X).1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have h1 : ∑ e : (lineStep X).1, Real.exp (-α * gap (lineStep X) (i + 1) e) ≤
      ∑ e : (lineStep X).1, Sym2.lift ⟨fun x y =>
        (Real.exp (-2 * α * gap X i x) + Real.exp (-2 * α * gap X i y)) / 2,
        fun x y => by ring⟩ e.1 := by
    refine sum_le_sum fun e _ => ?_
    rcases e with ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      rw [gap_step X i u v hw]
      have ham := exp_am_gm α (gap X i u) (gap X i v)
      change Real.exp (-α * (gap X i u + gap X i v)) ≤
        (Real.exp (-2 * α * gap X i u) + Real.exp (-2 * α * gap X i v)) / 2
      have hrew1 : -(2 * α) * gap X i u = -2 * α * gap X i u := by ring
      have hrew2 : -(2 * α) * gap X i v = -2 * α * gap X i v := by ring
      rwa [hrew1, hrew2] at ham
  have h2 : ∑ e : (lineStep X).1, Sym2.lift ⟨fun x y =>
        (Real.exp (-2 * α * gap X i x) + Real.exp (-2 * α * gap X i y)) / 2,
        fun x y => by ring⟩ e.1 =
      (1 / 2) * ∑ x : X.1, (vdeg X.2 x : ℝ) * Real.exp (-2 * α * gap X i x) := by
    dsimp only [lineStep]
    exact (sum_fintype_irrel _ _ _).trans
      (sum_edge_avg X.2 (fun x => Real.exp (-2 * α * gap X i x)))
  have h3 : (1 / 2) * ∑ x : X.1, (vdeg X.2 x : ℝ) * Real.exp (-2 * α * gap X i x) ≤
      (Δ i / 2) * ∑ x : X.1, Real.exp (-(2 * α + 1 / Δ i) * gap X i x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hΔpos : 0 < Δ i := Δ_pos i
    have hv : (vdeg X.2 x : ℝ) = Δ i * (1 - gap X i x / Δ i) := by
      unfold gap; field_simp [hΔpos.ne']; ring
    have hexp : 1 - gap X i x / Δ i ≤ Real.exp (-gap X i x / Δ i) := by
      have := Real.add_one_le_exp (-gap X i x / Δ i)
      have hneg : -gap X i x / Δ i = -(gap X i x / Δ i) := neg_div _ _
      linarith
    have hmul : (vdeg X.2 x : ℝ) * Real.exp (-2 * α * gap X i x) ≤
        Δ i * Real.exp (-(2 * α + 1 / Δ i) * gap X i x) := by
      rw [hv]
      calc Δ i * (1 - gap X i x / Δ i) * Real.exp (-2 * α * gap X i x)
          ≤ Δ i * Real.exp (-gap X i x / Δ i) * Real.exp (-2 * α * gap X i x) := by
            have := mul_le_mul_of_nonneg_left hexp hΔpos.le
            exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = Δ i * Real.exp (-(2 * α + 1 / Δ i) * gap X i x) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
    linarith
  linarith

private noncomputable def alphaVal (j m : ℕ) : ℝ :=
  ∑ t ∈ range m, (2 : ℝ) ^ t / Δ (j + t)

private lemma alphaVal_zero (j : ℕ) : alphaVal j 0 = 0 := by
  simp [alphaVal]

private lemma alphaVal_succ (j m : ℕ) :
    alphaVal j (m + 1) = 2 * alphaVal (j + 1) m + 1 / Δ j := by
  unfold alphaVal
  rw [Finset.sum_range_succ', pow_zero, add_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pow_succ', show j + (t + 1) = j + 1 + t by omega]
  ring

private lemma upper_iter_bound :
    ∀ (m : ℕ) (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ),
      (Nat.card (lineIter X m).1 : ℝ) ≤
        (∏ t ∈ range m, (Δ (j + t) / 2)) *
          ∑ᶠ x : X.1, Real.exp (-alphaVal j m * gap X j x)
  | 0, X, hfin, j => by
    let : Fintype X.1 := Fintype.ofFinite X.1
    simp only [lineIter, range_zero, prod_empty, one_mul, alphaVal_zero, neg_zero, zero_mul,
      Real.exp_zero]
    rw [finsum_eq_sum_of_fintype, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  | m + 1, X, hfin, j => by
    have hfin1 : Finite (lineStep X).1 := lineStep_finite X
    have hih := upper_iter_bound m (lineStep X) (j + 1)
    have hcard : Nat.card (lineIter X (m + 1)).1 = Nat.card (lineIter (lineStep X) m).1 := by
      have heq : lineIter X (m + 1) = lineIter (lineStep X) m := by
        have := lineIter_add X 1 m
        rw [show 1 + m = m + 1 by omega] at this
        exact this.symm
      rw [heq]
    rw [hcard]
    have hstep := upper_step X j (alphaVal (j + 1) m)
    rw [← alphaVal_succ j m] at hstep
    have hprod_nonneg : 0 ≤ ∏ t ∈ range m, (Δ (j + 1 + t) / 2) :=
      Finset.prod_nonneg fun t _ => by have := Δ_pos (j + 1 + t); positivity
    calc (Nat.card (lineIter (lineStep X) m).1 : ℝ)
        ≤ (∏ t ∈ range m, (Δ (j + 1 + t) / 2)) *
            ∑ᶠ e : (lineStep X).1, Real.exp (-alphaVal (j + 1) m * gap (lineStep X) (j + 1) e) := hih
      _ ≤ (∏ t ∈ range m, (Δ (j + 1 + t) / 2)) *
            ((Δ j / 2) * ∑ᶠ x : X.1, Real.exp (-alphaVal j (m + 1) * gap X j x)) :=
          mul_le_mul_of_nonneg_left hstep hprod_nonneg
      _ = (∏ t ∈ range (m + 1), (Δ (j + t) / 2)) *
            ∑ᶠ x : X.1, Real.exp (-alphaVal j (m + 1) * gap X j x) := by
          rw [Finset.prod_range_succ']
          simp only [add_zero]
          have hcongr : ∏ t ∈ range m, (Δ (j + (t + 1)) / 2) =
              ∏ t ∈ range m, (Δ (j + 1 + t) / 2) :=
            Finset.prod_congr rfl fun t _ => by rw [show j + (t + 1) = j + 1 + t by omega]
          rw [hcongr]
          ring

private lemma geom_half_sum_le (m : ℕ) :
    ∑ t ∈ range m, ((1 / 2 : ℝ) ^ t) ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hclosed : ∑ t ∈ range m, ((1 / 2 : ℝ) ^ t) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      clear ih
      induction m with
      | zero => norm_num
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk, pow_succ]
        ring
    rw [Finset.sum_range_succ, hclosed]
    have : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith

private lemma alphaVal_lower (j m : ℕ) :
    (m : ℝ) / (3 * (2 : ℝ) ^ j) - 4 / (9 * ((2 : ℝ) ^ j) ^ 2) ≤ alphaVal j m := by
  unfold alphaVal
  have hterm : ∀ t : ℕ,
      1 / (3 * (2 : ℝ) ^ j) - (2 / (9 * ((2 : ℝ) ^ j) ^ 2)) * (1 / 2 : ℝ) ^ t ≤
        (2 : ℝ) ^ t / Δ (j + t) := by
    intro t
    unfold Δ
    have hpow : (2 : ℝ) ^ (j + t) = (2 : ℝ) ^ j * (2 : ℝ) ^ t := pow_add 2 j t
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hden : (0 : ℝ) < 2 + 3 * (2 : ℝ) ^ (j + t) := by positivity
    have hdiff : (2 : ℝ) ^ t / (2 + 3 * (2 : ℝ) ^ (j + t)) =
        1 / (3 * (2 : ℝ) ^ j) - 2 / (3 * (2 : ℝ) ^ j * (2 + 3 * (2 : ℝ) ^ (j + t))) := by
      rw [hpow]
      field_simp [h2j.ne', h2t.ne', hden.ne']
      ring
    rw [hdiff]
    have hbound : 2 / (3 * (2 : ℝ) ^ j * (2 + 3 * (2 : ℝ) ^ (j + t))) ≤
        (2 / (9 * ((2 : ℝ) ^ j) ^ 2)) * (1 / 2 : ℝ) ^ t := by
      have h1 : 3 * (2 : ℝ) ^ (j + t) ≤ 2 + 3 * (2 : ℝ) ^ (j + t) := by linarith
      have h2 : 9 * ((2 : ℝ) ^ j) ^ 2 * (2 : ℝ) ^ t ≤
          3 * (2 : ℝ) ^ j * (2 + 3 * (2 : ℝ) ^ (j + t)) := by
        rw [hpow]; nlinarith
      have hpos1 : (0 : ℝ) < 9 * ((2 : ℝ) ^ j) ^ 2 * (2 : ℝ) ^ t := by positivity
      have hpos2 : (0 : ℝ) < 3 * (2 : ℝ) ^ j * (2 + 3 * (2 : ℝ) ^ (j + t)) := by positivity
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) hpos1 h2
      calc 2 / (3 * (2 : ℝ) ^ j * (2 + 3 * (2 : ℝ) ^ (j + t)))
          ≤ 2 / (9 * ((2 : ℝ) ^ j) ^ 2 * (2 : ℝ) ^ t) := hdiv
        _ = (2 / (9 * ((2 : ℝ) ^ j) ^ 2)) * (1 / 2 : ℝ) ^ t := by
            rw [one_div_pow]; field_simp [h2j.ne', h2t.ne']
    linarith
  calc (m : ℝ) / (3 * (2 : ℝ) ^ j) - 4 / (9 * ((2 : ℝ) ^ j) ^ 2)
      ≤ (m : ℝ) / (3 * (2 : ℝ) ^ j) -
          (2 / (9 * ((2 : ℝ) ^ j) ^ 2)) * ∑ t ∈ range m, ((1 / 2 : ℝ) ^ t) := by
        have hg := geom_half_sum_le m
        have hpos : (0 : ℝ) ≤ 2 / (9 * ((2 : ℝ) ^ j) ^ 2) := by positivity
        have h4 : (4 : ℝ) / (9 * ((2 : ℝ) ^ j) ^ 2) = (2 / (9 * ((2 : ℝ) ^ j) ^ 2)) * 2 := by ring
        nlinarith
    _ = ∑ t ∈ range m, (1 / (3 * (2 : ℝ) ^ j) -
          (2 / (9 * ((2 : ℝ) ^ j) ^ 2)) * (1 / 2 : ℝ) ^ t) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ ∑ t ∈ range m, (2 : ℝ) ^ t / Δ (j + t) :=
        sum_le_sum fun t _ => hterm t

-- ============================================================
-- Part 2: Laplacian estimate and mass propagation (Lower bound)
-- ============================================================

private noncomputable def lap {V : Type} [Fintype V] (H : SimpleGraph V) (g : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ H.neighborFinset x, (g y - g x)

private lemma lap_fintype_irrel {V : Type} (H : SimpleGraph V) (f1 f2 : Fintype V) (g : V → ℝ) (x : V) :
    @lap V f1 H g x = @lap V f2 H g x := by
  cases Subsingleton.elim f1 f2; rfl

private lemma lap_lineStep {V : Type} [Fintype V] (H : SimpleGraph V) (Δ₀ : ℝ)
    (u v : V) (hw : s(u, v) ∈ H.edgeSet) :
    let g : V → ℝ := fun x => Δ₀ - (vdeg H x : ℝ)
    let g' : H.edgeSet → ℝ := fun e => Sym2.lift ⟨fun a b => g a + g b, fun _ _ => add_comm _ _⟩ e.1
    lap H.lineGraph g' ⟨s(u, v), hw⟩ = lap H g u + lap H g v - (g u - g v) ^ 2 := by
  intro g g'
  have hadj : H.Adj u v := H.mem_edgeSet.mp hw
  have huv : u ≠ v := hadj.ne
  unfold lap
  -- Partition H.lineGraph.neighborFinset ⟨s(u, v), hw⟩ into Su (incident to u) and Sv (incident to v)
  let N := H.lineGraph.neighborFinset ⟨s(u, v), hw⟩
  let Su := (H.neighborFinset u).erase v
  let Sv := (H.neighborFinset v).erase u
  let mapU : ∀ c ∈ Su, H.edgeSet := fun c hc =>
    ⟨s(u, c), H.mem_edgeSet.mpr ((H.mem_neighborFinset _ _).mp (mem_of_mem_erase hc))⟩
  let mapV : ∀ d ∈ Sv, H.edgeSet := fun d hd =>
    ⟨s(v, d), H.mem_edgeSet.mpr ((H.mem_neighborFinset _ _).mp (mem_of_mem_erase hd))⟩
  let imgU : Finset H.edgeSet := Su.attach.image (fun c => mapU c.1 c.2)
  let imgV : Finset H.edgeSet := Sv.attach.image (fun d => mapV d.1 d.2)
  have hdisj : Disjoint imgU imgV := by
    rw [Finset.disjoint_left]
    intro e heU heV
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := mem_image.mp heU
    obtain ⟨⟨d, hd⟩, _, hdeq⟩ := mem_image.mp heV
    have hval : s(v, d) = s(u, c) := congrArg Subtype.val hdeq
    rcases Sym2.eq_iff.mp hval with ⟨hvu, _⟩ | ⟨hvc, hdu⟩
    · exact huv hvu.symm
    · exact (ne_of_mem_erase hd) hdu
  have hunion : N = imgU ∪ imgV := by
    ext ⟨ew, hew⟩
    simp only [N, mem_neighborFinset, mem_union, imgU, imgV, mem_image, mem_attach, true_and, Subtype.exists]
    induction ew using Sym2.ind with
    | _ a b =>
      constructor
      · intro hlg
        obtain ⟨hne, ⟨z, hz1, hz2⟩⟩ := hlg
        rcases Sym2.mem_iff.mp hz1 with hzu | hzv
        · -- z = u ∈ s(a, b)
          subst hzu
          left
          rcases Sym2.mem_iff.mp hz2 with hza | hzb
          · subst hza
            have hbu : H.Adj z b := H.mem_edgeSet.mp hew
            have hbv : b ≠ v := fun h => hne (Subtype.ext (by change s(z, v) = s(z, b); rw [h]))
            refine ⟨b, mem_erase.mpr ⟨hbv, (H.mem_neighborFinset _ _).mpr hbu⟩, rfl⟩
          · subst hzb
            have hau : H.Adj z a := (H.mem_edgeSet.mp hew).symm
            have hav : a ≠ v := fun h => hne (Subtype.ext (by change s(z, v) = s(a, z); rw [h, Sym2.eq_swap]))
            refine ⟨a, mem_erase.mpr ⟨hav, (H.mem_neighborFinset _ _).mpr hau⟩, Subtype.ext Sym2.eq_swap⟩
        · -- z = v ∈ s(a, b)
          subst hzv
          right
          rcases Sym2.mem_iff.mp hz2 with hza | hzb
          · subst hza
            have hbv : H.Adj z b := H.mem_edgeSet.mp hew
            have hbu : b ≠ u := fun h => hne (Subtype.ext (by change s(u, z) = s(z, b); rw [h, Sym2.eq_swap]))
            refine ⟨b, mem_erase.mpr ⟨hbu, (H.mem_neighborFinset _ _).mpr hbv⟩, rfl⟩
          · subst hzb
            have hav : H.Adj z a := (H.mem_edgeSet.mp hew).symm
            have hau : a ≠ u := fun h => hne (Subtype.ext (by change s(u, z) = s(a, z); rw [h]))
            refine ⟨a, mem_erase.mpr ⟨hau, (H.mem_neighborFinset _ _).mpr hav⟩, Subtype.ext Sym2.eq_swap⟩
      · rintro (⟨c, hc, hce⟩ | ⟨d, hd, hde⟩)
        · have hne : (⟨s(u, v), hw⟩ : H.edgeSet) ≠ ⟨s(a, b), hew⟩ := by
            intro h
            have h1 : s(u, c) = s(u, v) := (congrArg Subtype.val hce).trans (congrArg Subtype.val h).symm
            rcases Sym2.eq_iff.mp h1 with ⟨_, hcv⟩ | ⟨huv', _⟩
            · exact (ne_of_mem_erase hc) hcv
            · exact huv huv'
          refine ⟨hne, ⟨u, by simp, ?_⟩⟩
          have hv : s(u, c) = s(a, b) := congrArg Subtype.val hce
          change u ∈ s(a, b); rw [← hv]; simp
        · have hne : (⟨s(u, v), hw⟩ : H.edgeSet) ≠ ⟨s(a, b), hew⟩ := by
            intro h
            have h1 : s(v, d) = s(u, v) := (congrArg Subtype.val hde).trans (congrArg Subtype.val h).symm
            rcases Sym2.eq_iff.mp h1 with ⟨hvu, _⟩ | ⟨_, hdu⟩
            · exact huv hvu.symm
            · exact (ne_of_mem_erase hd) hdu
          refine ⟨hne, ⟨v, by simp, ?_⟩⟩
          have hv : s(v, d) = s(a, b) := congrArg Subtype.val hde
          change v ∈ s(a, b); rw [← hv]; simp
  have hsumU : ∑ e ∈ imgU, (g' e - g' ⟨s(u, v), hw⟩) =
      ∑ c ∈ H.neighborFinset u, (g c - g v) := by
    have hinj : ∀ c1 ∈ Su.attach, ∀ c2 ∈ Su.attach,
        mapU c1.1 c1.2 = mapU c2.1 c2.2 → c1 = c2 := by
      rintro ⟨c1, hc1⟩ _ ⟨c2, hc2⟩ _ heq
      have hval : s(u, c1) = s(u, c2) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hval with ⟨_, h⟩ | ⟨_, h⟩
      · exact Subtype.ext h
      · exfalso; exact ((H.mem_neighborFinset _ _).mp (mem_of_mem_erase hc1)).ne h.symm
    rw [Finset.sum_image hinj]
    have h1 : ∑ c ∈ Su.attach, (g' (mapU c.1 c.2) - g' ⟨s(u, v), hw⟩) =
        ∑ c ∈ Su, (g c - g v) := by
      rw [← Finset.sum_attach (s := Su) (f := fun c => g c - g v)]
      refine sum_congr rfl fun c _ => ?_
      change (g u + g c.1) - (g u + g v) = g c.1 - g v
      ring
    rw [h1]
    have hvmem : v ∈ H.neighborFinset u := (H.mem_neighborFinset _ _).mpr hadj
    rw [← Finset.sum_erase_add _ (fun c => g c - g v) hvmem]
    ring
  have hsumV : ∑ e ∈ imgV, (g' e - g' ⟨s(u, v), hw⟩) =
      ∑ d ∈ H.neighborFinset v, (g d - g u) := by
    have hinj : ∀ d1 ∈ Sv.attach, ∀ d2 ∈ Sv.attach,
        mapV d1.1 d1.2 = mapV d2.1 d2.2 → d1 = d2 := by
      rintro ⟨d1, hd1⟩ _ ⟨d2, hd2⟩ _ heq
      have hval : s(v, d1) = s(v, d2) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hval with ⟨_, h⟩ | ⟨_, h⟩
      · exact Subtype.ext h
      · exfalso; exact ((H.mem_neighborFinset _ _).mp (mem_of_mem_erase hd1)).ne h.symm
    rw [Finset.sum_image hinj]
    have h1 : ∑ d ∈ Sv.attach, (g' (mapV d.1 d.2) - g' ⟨s(u, v), hw⟩) =
        ∑ d ∈ Sv, (g d - g u) := by
      rw [← Finset.sum_attach (s := Sv) (f := fun d => g d - g u)]
      refine sum_congr rfl fun d _ => ?_
      change (g v + g d.1) - (g u + g v) = g d.1 - g u
      ring
    rw [h1]
    have humem : u ∈ H.neighborFinset v := (H.mem_neighborFinset _ _).mpr hadj.symm
    rw [← Finset.sum_erase_add _ (fun d => g d - g u) humem]
    ring
  change ∑ e ∈ N, (g' e - g' ⟨s(u, v), hw⟩) = _
  rw [hunion, Finset.sum_union hdisj, hsumU, hsumV]
  have hA : ∑ c ∈ H.neighborFinset u, (g c - g v) =
      (∑ c ∈ H.neighborFinset u, (g c - g u)) + (vdeg H u : ℝ) * (g u - g v) := by
    have hcard : (H.neighborFinset u).card = vdeg H u := by
      rw [H.card_neighborFinset_eq_degree, ← vdeg_eq_degree]
    calc ∑ c ∈ H.neighborFinset u, (g c - g v)
        = ∑ c ∈ H.neighborFinset u, ((g c - g u) + (g u - g v)) :=
            sum_congr rfl fun _ _ => by ring
      _ = (∑ c ∈ H.neighborFinset u, (g c - g u)) +
            ∑ _c ∈ H.neighborFinset u, (g u - g v) := sum_add_distrib
      _ = (∑ c ∈ H.neighborFinset u, (g c - g u)) + (vdeg H u : ℝ) * (g u - g v) := by
            rw [sum_const, nsmul_eq_mul, hcard]
  have hB : ∑ d ∈ H.neighborFinset v, (g d - g u) =
      (∑ d ∈ H.neighborFinset v, (g d - g v)) + (vdeg H v : ℝ) * (g v - g u) := by
    have hcard : (H.neighborFinset v).card = vdeg H v := by
      rw [H.card_neighborFinset_eq_degree, ← vdeg_eq_degree]
    calc ∑ d ∈ H.neighborFinset v, (g d - g u)
        = ∑ d ∈ H.neighborFinset v, ((g d - g v) + (g v - g u)) :=
            sum_congr rfl fun _ _ => by ring
      _ = (∑ d ∈ H.neighborFinset v, (g d - g v)) +
            ∑ _d ∈ H.neighborFinset v, (g v - g u) := sum_add_distrib
      _ = (∑ d ∈ H.neighborFinset v, (g d - g v)) + (vdeg H v : ℝ) * (g v - g u) := by
            rw [sum_const, nsmul_eq_mul, hcard]
  rw [hA, hB]
  have hdeg_diff : (vdeg H u : ℝ) - (vdeg H v : ℝ) = -(g u - g v) := by
    dsimp only [g]; ring
  nlinarith

private lemma lap_gap_bound
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (ge : G.degree e = 4)
    (gx : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (gn : ∀ x, G.Adj e x → G.degree x = 3) :
    ∀ (i : ℕ),
      haveI : Finite (lineIter ⟨V, G⟩ (i + 1)).1 := lineIter_finite ⟨V, G⟩ (i + 1)
      letI : Fintype (lineIter ⟨V, G⟩ (i + 1)).1 := Fintype.ofFinite _
      ∀ x : (lineIter ⟨V, G⟩ (i + 1)).1,
        lap (lineIter ⟨V, G⟩ (i + 1)).2 (gap (lineIter ⟨V, G⟩ (i + 1)) i) x ≤ 15 * (2 : ℝ) ^ i := by
  intro i
  induction i with
  | zero =>
    haveI : Finite (lineIter ⟨V, G⟩ 1).1 := lineIter_finite ⟨V, G⟩ 1
    letI : Fintype (lineIter ⟨V, G⟩ 1).1 := Fintype.ofFinite _
    intro x
    have hge_v : vdeg G e = 4 := by rw [vdeg_eq_degree]; exact ge
    have hgx_v : ∀ z, z ≠ e → vdeg G z = 2 ∨ vdeg G z = 3 := by
      intro z hz; rw [vdeg_eq_degree]; exact gx z hz
    have hgn_v : ∀ z, G.Adj e z → vdeg G z = 3 := by
      intro z hz; rw [vdeg_eq_degree]; exact gn z hz
    have hdeg_range : ∀ w : (lineIter ⟨V, G⟩ 1).1, 2 ≤ vdeg (lineIter ⟨V, G⟩ 1).2 w ∧
        vdeg (lineIter ⟨V, G⟩ 1).2 w ≤ 5 := by
      rintro ⟨ew, hw⟩
      induction ew using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeSet.mp hw
        have hd : vdeg (lineIter ⟨V, G⟩ 1).2 ⟨s(a, b), hw⟩ + 2 = vdeg G a + vdeg G b :=
          lineGraph_vdeg_add_two G a b hab
        by_cases ha : a = e
        · subst ha; have := hgn_v b hab; omega
        · by_cases hb : b = e
          · subst hb; have := hgn_v a hab.symm; omega
          · rcases hgx_v a ha with ha2 | ha3 <;> rcases hgx_v b hb with hb2 | hb3 <;> omega
    unfold lap
    calc ∑ y ∈ (lineIter ⟨V, G⟩ 1).2.neighborFinset x,
          (gap (lineIter ⟨V, G⟩ 1) 0 y - gap (lineIter ⟨V, G⟩ 1) 0 x)
        ≤ ∑ _y ∈ (lineIter ⟨V, G⟩ 1).2.neighborFinset x, (3 : ℝ) := by
          refine sum_le_sum fun y _ => ?_
          unfold gap Δ
          have hx := hdeg_range x
          have hy := hdeg_range y
          have hx' : (2 : ℝ) ≤ vdeg (lineIter ⟨V, G⟩ 1).2 x ∧ (vdeg (lineIter ⟨V, G⟩ 1).2 x : ℝ) ≤ 5 := by
            exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
          have hy' : (2 : ℝ) ≤ vdeg (lineIter ⟨V, G⟩ 1).2 y ∧ (vdeg (lineIter ⟨V, G⟩ 1).2 y : ℝ) ≤ 5 := by
            exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
          norm_num; linarith
      _ = ((lineIter ⟨V, G⟩ 1).2.neighborFinset x).card * 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 15 * (2 : ℝ) ^ 0 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, ← vdeg_eq_degree]
          have hx5 : (vdeg (lineIter ⟨V, G⟩ 1).2 x : ℝ) ≤ 5 := by exact_mod_cast (hdeg_range x).2
          norm_num; linarith
  | succ i ih =>
    have hfin_i : Finite (lineIter ⟨V, G⟩ (i + 1)).1 := lineIter_finite ⟨V, G⟩ (i + 1)
    have hfin_s : Finite (lineIter ⟨V, G⟩ (i + 2)).1 := lineIter_finite ⟨V, G⟩ (i + 2)
    letI : Fintype (lineIter ⟨V, G⟩ (i + 1)).1 := Fintype.ofFinite _
    letI : Fintype (lineIter ⟨V, G⟩ (i + 2)).1 := Fintype.ofFinite _
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hstep := lap_lineStep (lineIter ⟨V, G⟩ (i + 1)).2 (Δ i) u v hw
      have hg_eq : (fun e : (lineIter ⟨V, G⟩ (i + 2)).1 =>
            Sym2.lift ⟨fun a b => gap (lineIter ⟨V, G⟩ (i + 1)) i a + gap (lineIter ⟨V, G⟩ (i + 1)) i b,
              fun _ _ => add_comm _ _⟩ e.1) =
          gap (lineIter ⟨V, G⟩ (i + 2)) (i + 1) := by
        funext ⟨ez, hz⟩
        induction ez using Sym2.ind with
        | _ a b => exact (gap_step (lineIter ⟨V, G⟩ (i + 1)) i a b hz).symm
      have hlap_eq : lap (lineIter ⟨V, G⟩ (i + 2)).2 (gap (lineIter ⟨V, G⟩ (i + 2)) (i + 1)) ⟨s(u, v), hw⟩ =
          lap (lineIter ⟨V, G⟩ (i + 1)).2 (gap (lineIter ⟨V, G⟩ (i + 1)) i) u +
          lap (lineIter ⟨V, G⟩ (i + 1)).2 (gap (lineIter ⟨V, G⟩ (i + 1)) i) v -
          (gap (lineIter ⟨V, G⟩ (i + 1)) i u - gap (lineIter ⟨V, G⟩ (i + 1)) i v) ^ 2 := by
        rw [← hg_eq]
        exact (lap_fintype_irrel (lineIter ⟨V, G⟩ (i + 1)).2.lineGraph _ _ _ _).trans hstep
      rw [hlap_eq]
      have hu := ih u
      have hv := ih v
      have hsq : 0 ≤ (gap (lineIter ⟨V, G⟩ (i + 1)) i u - gap (lineIter ⟨V, G⟩ (i + 1)) i v) ^ 2 := sq_nonneg _
      have hpow : (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ i * 2 := pow_succ 2 i
      linarith

-- Mass propagation operator
private noncomputable def pushW {X : Σ V : Type, SimpleGraph V} (w : X.1 → ℝ) : (lineStep X).1 → ℝ :=
  fun e => Sym2.lift ⟨fun x y => (w x + w y) / 2, fun _ _ => by ring⟩ e.1

private noncomputable def pushWIter (X : Σ V : Type, SimpleGraph V) (w : X.1 → ℝ) :
    ∀ m : ℕ, (lineIter X m).1 → ℝ
  | 0 => w
  | m + 1 => pushW (pushWIter X w m)

private lemma pushWIter_nonneg (X : Σ V : Type, SimpleGraph V) {w : X.1 → ℝ}
    (hw : ∀ x, 0 ≤ w x) : ∀ m x, 0 ≤ pushWIter X w m x
  | 0, x => hw x
  | m + 1, ⟨ew, hew⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change 0 ≤ (pushWIter X w m u + pushWIter X w m v) / 2
      linarith [pushWIter_nonneg X hw m u, pushWIter_nonneg X hw m v]

private lemma pushWIter_le_one (X : Σ V : Type, SimpleGraph V) {w : X.1 → ℝ}
    (hw : ∀ x, w x ≤ 1) : ∀ m x, pushWIter X w m x ≤ 1
  | 0, x => hw x
  | m + 1, ⟨ew, hew⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change (pushWIter X w m u + pushWIter X w m v) / 2 ≤ 1
      linarith [pushWIter_le_one X hw m u, pushWIter_le_one X hw m v]

private lemma pushWIter_sum {ι : Type} (s : Finset ι) (X : Σ V : Type, SimpleGraph V)
    (F : ι → X.1 → ℝ) :
    ∀ m x, pushWIter X (fun y => ∑ t ∈ s, F t y) m x = ∑ t ∈ s, pushWIter X (F t) m x
  | 0, _ => rfl
  | m + 1, ⟨ew, hew⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change (pushWIter X (fun y => ∑ t ∈ s, F t y) m u +
        pushWIter X (fun y => ∑ t ∈ s, F t y) m v) / 2 =
        ∑ t ∈ s, (pushWIter X (F t) m u + pushWIter X (F t) m v) / 2
      rw [pushWIter_sum s X F m u, pushWIter_sum s X F m v, ← sum_add_distrib, ← Finset.sum_div]

private lemma sum_pushW_eq (X : Σ V : Type, SimpleGraph V) [Fintype X.1] (i : ℕ) (w : X.1 → ℝ) :
    ∑ e : X.2.edgeSet, pushW (X := X) w e =
      (1 / 2) * (Δ i * ∑ x : X.1, w x - ∑ x : X.1, gap X i x * w x) := by
  have h := sum_edge_avg X.2 w
  change ∑ e : X.2.edgeSet, Sym2.lift ⟨fun x y => (w x + w y) / 2, _⟩ e.1 = _
  rw [h]
  congr 1
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gap; ring

private lemma sum_gap_pushW_eq (X : Σ V : Type, SimpleGraph V) [Fintype X.1] (i : ℕ) (w : X.1 → ℝ) :
    ∑ e : X.2.edgeSet, gap (lineStep X) (i + 1) e * pushW (X := X) w e =
      Δ i * (∑ x : X.1, gap X i x * w x) - (∑ x : X.1, (gap X i x) ^ 2 * w x) +
      (1 / 2) * (∑ x : X.1, lap X.2 (gap X i) x * w x) := by
  let g := gap X i
  have hsym : ∀ x y : X.1, (g x + g y) * ((w x + w y) / 2) = (g y + g x) * ((w y + w x) / 2) := by
    intro x y; ring
  have h2 := two_mul_sum_edgeSet_eq_sum_neighborFinset X.2
    (fun x y => (g x + g y) * ((w x + w y) / 2)) hsym
  have hlhs_eq : ∑ e : X.2.edgeSet, gap (lineStep X) (i + 1) e * pushW (X := X) w e =
      ∑ e : X.2.edgeSet, Sym2.lift ⟨fun x y => (g x + g y) * ((w x + w y) / 2), hsym⟩ e.1 := by
    refine sum_congr rfl fun ⟨ew, hw⟩ _ => ?_
    induction ew using Sym2.ind with
    | _ u v =>
      rw [gap_step X i u v hw]; rfl
  rw [hlhs_eq]
  have hswap : ∀ f : X.1 → X.1 → ℝ,
      ∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, f x y =
      ∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, f y x := by
    intro f
    have hconv : ∀ x : X.1, X.2.neighborFinset x = univ.filter (fun y => X.2.Adj x y) := by
      intro x; ext y; simp [mem_neighborFinset]
    simp_rw [hconv, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp [X.2.adj_comm]
  have hrhs : ∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g x + g y) * ((w x + w y) / 2) =
      ∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g x * w x + g y * w x) := by
    have h1 : ∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g x + g y) * ((w x + w y) / 2) =
        (∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g x * w x / 2 + g y * w x / 2)) +
        (∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g y * w y / 2 + g x * w y / 2)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => by ring
    rw [h1, hswap (fun x y => g y * w y / 2 + g x * w y / 2), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => by ring
  have hfinal : ∑ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g x * w x + g y * w x) =
      2 * (Δ i * (∑ x : X.1, g x * w x) - (∑ x : X.1, (g x) ^ 2 * w x) +
        (1 / 2) * (∑ x : X.1, lap X.2 g x * w x)) := by
    have hstep : ∀ x : X.1, ∑ y ∈ X.2.neighborFinset x, (g x * w x + g y * w x) =
        2 * ((vdeg X.2 x : ℝ) * g x * w x) + lap X.2 g x * w x := by
      intro x
      unfold lap
      rw [Finset.sum_mul]
      have hcard : (X.2.neighborFinset x).card = vdeg X.2 x := by
        rw [X.2.card_neighborFinset_eq_degree, ← vdeg_eq_degree]
      have hdeg_sum : 2 * ((vdeg X.2 x : ℝ) * g x * w x) =
          ∑ _y ∈ X.2.neighborFinset x, (2 * (g x * w x)) := by
        rw [sum_const, nsmul_eq_mul, hcard]; ring
      rw [hdeg_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => by ring
    simp_rw [hstep]
    rw [sum_add_distrib, ← Finset.mul_sum]
    have hv : ∑ x : X.1, (vdeg X.2 x : ℝ) * g x * w x =
        Δ i * (∑ x : X.1, g x * w x) - ∑ x : X.1, (g x) ^ 2 * w x := by
      rw [Finset.mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      dsimp only [g]; unfold gap; ring
    rw [hv]; ring
  linarith

private lemma cauchy_schwarz_weighted {α : Type} (s : Finset α) (g w : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, g x * w x) ^ 2 ≤ (∑ x ∈ s, w x) * (∑ x ∈ s, (g x) ^ 2 * w x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (w x)) (fun x => g x * Real.sqrt (w x))
  have h1 : ∑ x ∈ s, Real.sqrt (w x) * (g x * Real.sqrt (w x)) = ∑ x ∈ s, g x * w x := by
    refine sum_congr rfl fun x hx => ?_
    have hsq : Real.sqrt (w x) * Real.sqrt (w x) = w x := Real.mul_self_sqrt (hw x hx)
    calc Real.sqrt (w x) * (g x * Real.sqrt (w x))
        = g x * (Real.sqrt (w x) * Real.sqrt (w x)) := by ring
      _ = g x * w x := by rw [hsq]
  have h2 : ∑ x ∈ s, Real.sqrt (w x) ^ 2 = ∑ x ∈ s, w x := by
    refine sum_congr rfl fun x hx => Real.sq_sqrt (hw x hx)
  have h3 : ∑ x ∈ s, (g x * Real.sqrt (w x)) ^ 2 = ∑ x ∈ s, (g x) ^ 2 * w x := by
    refine sum_congr rfl fun x hx => by rw [mul_pow, Real.sq_sqrt (hw x hx)]
  rw [h1, h2, h3] at h
  exact h

private lemma seed_mass_lower
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (ge : G.degree e = 4)
    (gx : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (gn : ∀ x, G.Adj e x → G.degree x = 3)
    (j : ℕ) (x₀ : (lineIter ⟨V, G⟩ (j + 1)).1)
    (hgap_nn : 0 ≤ gap (lineIter ⟨V, G⟩ (j + 1)) j x₀)
    (hgap_le : gap (lineIter ⟨V, G⟩ (j + 1)) j x₀ + 10 ≤ (3 / 2) * (2 : ℝ) ^ j) :
    ∀ m : ℕ,
      let Xj := lineIter ⟨V, G⟩ (j + 1)
      let Xm := lineIter Xj m
      haveI : Finite Xj.1 := lineIter_finite ⟨V, G⟩ (j + 1)
      haveI : Finite Xm.1 := lineIter_finite Xj m
      letI : Fintype Xm.1 := Fintype.ofFinite _
      let w := pushWIter Xj (fun x => if x = x₀ then (1 : ℝ) else 0) m
      let M := ∑ x : Xm.1, w x
      let Gm := ∑ x : Xm.1, gap Xm (j + m) x * w x
      0 < M ∧
      Gm ≤ ((2 : ℝ) ^ m * (gap Xj j x₀ + 10) - 10) * M ∧
      (∏ t ∈ range m, (Δ (j + t) / 2)) * (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) ^ m ≤ M := by
  intro m
  induction m with
  | zero =>
    haveI : Finite (lineIter ⟨V, G⟩ (j + 1)).1 := lineIter_finite ⟨V, G⟩ (j + 1)
    letI : Fintype (lineIter ⟨V, G⟩ (j + 1)).1 := Fintype.ofFinite _
    have hM : ∑ x : (lineIter ⟨V, G⟩ (j + 1)).1, (if x = x₀ then (1 : ℝ) else 0) = 1 := by
      simp
    have hG : ∑ x : (lineIter ⟨V, G⟩ (j + 1)).1,
        gap (lineIter ⟨V, G⟩ (j + 1)) (j + 0) x * (if x = x₀ then (1 : ℝ) else 0) =
        gap (lineIter ⟨V, G⟩ (j + 1)) j x₀ := by
      simp
    refine ⟨?_, ?_, ?_⟩
    · change 0 < ∑ x : (lineIter ⟨V, G⟩ (j + 1)).1, (if x = x₀ then (1 : ℝ) else 0)
      linarith
    · change ∑ x : (lineIter ⟨V, G⟩ (j + 1)).1,
          gap (lineIter ⟨V, G⟩ (j + 1)) (j + 0) x * (if x = x₀ then (1 : ℝ) else 0) ≤
          ((2 : ℝ) ^ 0 * (gap (lineIter ⟨V, G⟩ (j + 1)) j x₀ + 10) - 10) *
            ∑ x : (lineIter ⟨V, G⟩ (j + 1)).1, (if x = x₀ then (1 : ℝ) else 0)
      rw [hM, hG]; norm_num
    · change (∏ t ∈ range 0, (Δ (j + t) / 2)) * _ ≤
          ∑ x : (lineIter ⟨V, G⟩ (j + 1)).1, (if x = x₀ then (1 : ℝ) else 0)
      rw [hM]; norm_num
  | succ m ih =>
    let Xj := lineIter ⟨V, G⟩ (j + 1)
    let Xm := lineIter Xj m
    haveI hfin_j : Finite Xj.1 := lineIter_finite ⟨V, G⟩ (j + 1)
    haveI hfin_m : Finite Xm.1 := lineIter_finite Xj m
    haveI hfin_s : Finite (lineStep Xm).1 := lineStep_finite Xm
    letI : Fintype Xm.1 := Fintype.ofFinite _
    letI : Fintype (lineStep Xm).1 := Fintype.ofFinite _
    let w := pushWIter Xj (fun x => if x = x₀ then (1 : ℝ) else 0) m
    let M := ∑ x : Xm.1, w x
    let Gm := ∑ x : Xm.1, gap Xm (j + m) x * w x
    let M' := ∑ e : (lineStep Xm).1, pushW (X := Xm) w e
    let G' := ∑ e : (lineStep Xm).1, gap (lineStep Xm) (j + m + 1) e * pushW (X := Xm) w e
    have hM_pos : 0 < M := ih.1
    have hG_le : Gm ≤ ((2 : ℝ) ^ m * (gap Xj j x₀ + 10) - 10) * M := ih.2.1
    have hprod_le : (∏ t ∈ range m, (Δ (j + t) / 2)) *
        (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) ^ m ≤ M := ih.2.2
    let B : ℝ := (2 : ℝ) ^ m * (gap Xj j x₀ + 10) - 10
    have hB_lt : B < Δ (j + m) / 2 := by
      dsimp only [B]; unfold Δ
      have hpow : (2 : ℝ) ^ (j + m) = (2 : ℝ) ^ j * (2 : ℝ) ^ m := pow_add 2 j m
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have := mul_le_mul_of_nonneg_left hgap_le h2m.le
      rw [hpow]; linarith
    have hM'_eq : M' = (1 / 2) * (Δ (j + m) * M - Gm) := by
      dsimp only [M', lineStep]
      exact (sum_fintype_irrel _ _ _).trans
        (sum_pushW_eq Xm (j + m) w)
    have hM'_ge_quarter : (Δ (j + m) / 4) * M ≤ M' := by
      rw [hM'_eq]
      have : Δ (j + m) * M - Gm ≥ (Δ (j + m) - B) * M := by linarith
      have : Δ (j + m) / 2 ≤ Δ (j + m) - B := by linarith
      nlinarith
    have hM'_pos : 0 < M' := by
      have hΔp := Δ_pos (j + m)
      nlinarith
    -- Nonnegativity of w
    have hw_nonneg : ∀ x : Xm.1, 0 ≤ w x :=
      pushWIter_nonneg Xj (fun x => by split_ifs <;> norm_num) m
    -- Laplacian bound on Xm = lineIter ⟨V, G⟩ (j + m + 1)
    have hlap_Xm : ∀ x : Xm.1, lap Xm.2 (gap Xm (j + m)) x ≤ 15 * (2 : ℝ) ^ (j + m) := by
      have heq : Xm = lineIter ⟨V, G⟩ (j + m + 1) := by
        dsimp only [Xm, Xj]
        rw [lineIter_add]
        congr 1; omega
      have htr : ∀ (A B : Σ V : Type, SimpleGraph V) (hAB : A = B) [Fintype A.1] [Fintype B.1],
          (∀ y : B.1, lap B.2 (gap B (j + m)) y ≤ 15 * (2 : ℝ) ^ (j + m)) →
          ∀ x : A.1, lap A.2 (gap A (j + m)) x ≤ 15 * (2 : ℝ) ^ (j + m) := by
        rintro A _ rfl _ _ hB x
        convert hB x
      haveI : Finite (lineIter ⟨V, G⟩ (j + m + 1)).1 := lineIter_finite ⟨V, G⟩ (j + m + 1)
      letI : Fintype (lineIter ⟨V, G⟩ (j + m + 1)).1 := Fintype.ofFinite _
      exact htr Xm (lineIter ⟨V, G⟩ (j + m + 1)) heq (lap_gap_bound G e ge gx gn (j + m))
    have hG'_eq : G' = Δ (j + m) * Gm - (∑ x : Xm.1, (gap Xm (j + m) x) ^ 2 * w x) +
        (1 / 2) * (∑ x : Xm.1, lap Xm.2 (gap Xm (j + m)) x * w x) := by
      dsimp only [G', lineStep]
      exact (sum_fintype_irrel _ _ _).trans
        (sum_gap_pushW_eq Xm (j + m) w)
    have hcs : Gm ^ 2 ≤ M * ∑ x : Xm.1, (gap Xm (j + m) x) ^ 2 * w x :=
      cauchy_schwarz_weighted univ (gap Xm (j + m)) w (fun x _ => hw_nonneg x)
    have hlap_sum : ∑ x : Xm.1, lap Xm.2 (gap Xm (j + m)) x * w x ≤
        15 * (2 : ℝ) ^ (j + m) * M := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hlap_Xm x) (hw_nonneg x)
    have hG'_le : G' ≤ ((2 : ℝ) ^ (m + 1) * (gap Xj j x₀ + 10) - 10) * M' := by
      have hcs_div : Gm ^ 2 / M ≤ ∑ x : Xm.1, (gap Xm (j + m) x) ^ 2 * w x :=
        (div_le_iff₀ hM_pos).mpr (by linarith)
      have h1 : G' ≤ Δ (j + m) * Gm - Gm ^ 2 / M + (15 / 2) * (2 : ℝ) ^ (j + m) * M := by
        linarith
      have h2 : Δ (j + m) * Gm - Gm ^ 2 / M = (Gm / M) * (2 * M') := by
        rw [hM'_eq]; field_simp [hM_pos.ne']
      have h3 : (Gm / M) * (2 * M') ≤ 2 * B * M' := by
        have hGmM : Gm / M ≤ B := (div_le_iff₀ hM_pos).mpr hG_le
        have := mul_le_mul_of_nonneg_right hGmM (show 0 ≤ 2 * M' by linarith)
        linarith
      have h4 : (15 / 2) * (2 : ℝ) ^ (j + m) * M ≤ 10 * M' := by
        have hΔge : 3 * (2 : ℝ) ^ (j + m) ≤ Δ (j + m) := by unfold Δ; linarith
        nlinarith
      have hBsucc : 2 * B + 10 = (2 : ℝ) ^ (m + 1) * (gap Xj j x₀ + 10) - 10 := by
        dsimp only [B]; rw [pow_succ']; ring
      nlinarith
    have hprod'_le : (∏ t ∈ range (m + 1), (Δ (j + t) / 2)) *
        (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) ^ (m + 1) ≤ M' := by
      have hΔp := Δ_pos (j + m)
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hfrac : B / Δ (j + m) ≤ (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j) := by
        rw [div_le_div_iff₀ hΔp (by positivity)]
        dsimp only [B]; unfold Δ
        rw [pow_add]
        have hpos_g : 0 ≤ gap Xj j x₀ + 10 := by linarith
        nlinarith
      have hM'_step : (Δ (j + m) / 2) * (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) * M ≤ M' := by
        rw [hM'_eq]
        have hsub : Δ (j + m) * (1 - B / Δ (j + m)) = Δ (j + m) - B := by
          field_simp [hΔp.ne']
        have hge : Δ (j + m) * (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) ≤ Δ (j + m) - B := by
          nlinarith
        nlinarith
      have hfac_nonneg : 0 ≤ (Δ (j + m) / 2) * (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) := by
        have : (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
      calc (∏ t ∈ range (m + 1), (Δ (j + t) / 2)) *
            (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) ^ (m + 1)
          = (Δ (j + m) / 2) * (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) *
              ((∏ t ∈ range m, (Δ (j + t) / 2)) *
                (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) ^ m) := by
            rw [Finset.prod_range_succ, pow_succ]; ring
        _ ≤ (Δ (j + m) / 2) * (1 - (gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) * M :=
            mul_le_mul_of_nonneg_left hprod_le hfac_nonneg
        _ ≤ M' := hM'_step
    exact ⟨hM'_pos, hG'_le, hprod'_le⟩

private lemma one_sub_ge_exp {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.exp (-z - 2 * z ^ 2) ≤ 1 - z := by
  have h1 : 1 ≤ (1 - z) * (1 + z + 2 * z ^ 2) := by
    have : (1 - z) * (1 + z + 2 * z ^ 2) - 1 = z ^ 2 * (1 - 2 * z) := by ring
    nlinarith [sq_nonneg z]
  have h2 : 1 + z + 2 * z ^ 2 ≤ Real.exp (z + 2 * z ^ 2) := by
    have := Real.add_one_le_exp (z + 2 * z ^ 2)
    linarith
  have h3 : 1 ≤ (1 - z) * Real.exp (z + 2 * z ^ 2) := by
    calc 1 ≤ (1 - z) * (1 + z + 2 * z ^ 2) := h1
      _ ≤ (1 - z) * Real.exp (z + 2 * z ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : Real.exp (-z - 2 * z ^ 2) = (Real.exp (z + 2 * z ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h4]
  exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)

private lemma D_mul_O_eq (X : Σ V : Type, SimpleGraph V) (j n : ℕ) (hjn : j ≤ n) :
    (∏ i ∈ range j, ((2 + 3 * (2 : ℝ) ^ i) / (2 + (2 : ℝ) ^ i))) *
      ((lineSeq X (n + 1) : ℝ) / ∏ i ∈ range n, (1 + 3 * (2 : ℝ) ^ i / 2)) =
    ((lineSeq X (n + 1) : ℝ) / ∏ t ∈ range (n - j), (Δ (j + t) / 2)) /
      ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
  have hD : ∏ i ∈ range j, ((2 + 3 * (2 : ℝ) ^ i) / (2 + (2 : ℝ) ^ i)) =
      (∏ i ∈ range j, (1 + 3 * (2 : ℝ) ^ i / 2)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpos1 : (0 : ℝ) < 2 + (2 : ℝ) ^ i := by positivity
    have hpos2 : (0 : ℝ) < 1 + (2 : ℝ) ^ i / 2 := by positivity
    field_simp [hpos1.ne', hpos2.ne']
  have hsplit : ∏ i ∈ range n, (1 + 3 * (2 : ℝ) ^ i / 2) =
      (∏ i ∈ range j, (1 + 3 * (2 : ℝ) ^ i / 2)) * ∏ t ∈ range (n - j), (Δ (j + t) / 2) := by
    have h1 : ∏ i ∈ range n, (1 + 3 * (2 : ℝ) ^ i / 2) =
        ∏ i ∈ range (j + (n - j)), (1 + 3 * (2 : ℝ) ^ i / 2) := by
      rw [Nat.add_sub_of_le hjn]
    rw [h1, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    unfold Δ; ring
  have hp1 : 0 < ∏ i ∈ range j, (1 + 3 * (2 : ℝ) ^ i / 2) :=
    Finset.prod_pos fun i _ => by positivity
  have hp2 : 0 < ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := prod_pos j
  have hp3 : 0 < ∏ t ∈ range (n - j), (Δ (j + t) / 2) :=
    Finset.prod_pos fun t _ => by have := Δ_pos (j + t); positivity
  rw [hD, hsplit]
  field_simp [hp1.ne', hp2.ne', hp3.ne']

private lemma exists_nat_two_pow_ge (B : ℝ) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → B ≤ (2 : ℝ) ^ j := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, fun j hj => ?_⟩
  have h1 : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := j))
  linarith

private lemma exists_nat_j_div_two_pow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ ε := by
  -- For j ≥ 4, 2^j ≥ j^2 / 2? Even simpler: 2^j ≥ j * (j - 1) / 2 for all j, or use j + 2 ≤ 2^(j/2)
  -- Simplest: for k ≥ 0, (k : ℝ) ≤ 2^k, and for j = 2*k, (j+2)/2^j ≤ (2k+2)/(2^k * 2^k) ≤ 4 / 2^k!
  obtain ⟨N0, hN0⟩ := exists_nat_two_pow_ge (8 / ε)
  refine ⟨max (2 * N0) 4, fun j hj => ?_⟩
  have hj2 : 2 * N0 ≤ j := le_trans (le_max_left _ _) hj
  have hj4 : 4 ≤ j := le_trans (le_max_right _ _) hj
  let k := j / 2
  have hk_ge : N0 ≤ k := by omega
  have h2k_le : 2 * k ≤ j := by omega
  have hj_le : j + 2 ≤ 2 * k + 3 := by omega
  have h2k_pow : ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ j := by
    rw [← pow_add, show k + k = 2 * k by omega]
    exact pow_le_pow_right₀ (by norm_num) h2k_le
  have hk_le_pow : (2 * k + 3 : ℝ) ≤ 8 * (2 : ℝ) ^ k := by
    have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have h8 : 8 / ε ≤ (2 : ℝ) ^ k := hN0 k hk_ge
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [div_le_iff₀ h2j_pos]
  have hstep1 : (j : ℝ) + 2 ≤ 8 * (2 : ℝ) ^ k := by
    have : (j : ℝ) + 2 ≤ 2 * (k : ℝ) + 3 := by exact_mod_cast hj_le
    linarith
  have hstep2 : 8 ≤ ε * (2 : ℝ) ^ k := by linarith [(div_le_iff₀ hε).mp h8]
  nlinarith

end GrahamH2Proof

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro V _ G _ e ge gx gn gc A O D
  refine ⟨1 / 1000000, by norm_num, fun u hu hu_le => ?_⟩
  -- H1 bounds for u and u/2
  obtain ⟨Mu, hMu⟩ := GrahamH2Proof.H1_bound V G e ge gx gn gc u hu
  obtain ⟨Mhalf, hMhalf⟩ := GrahamH2Proof.H1_bound V G e ge gx gn gc (u / 2) (by linarith)
  have hMhalf_pos : 0 < Mhalf := lt_of_lt_of_le (by norm_num) ((hMhalf 0).1.trans (hMhalf 0).2)
  -- GoodLevel for every j
  have hge_v : GrahamH2Proof.vdeg G e = 4 := by rw [GrahamH2Proof.vdeg_eq_degree]; exact ge
  have hgx_v : ∀ x, x ≠ e → GrahamH2Proof.vdeg G x ≤ 3 := by
    intro x hx; rw [GrahamH2Proof.vdeg_eq_degree]; rcases gx x hx with h | h <;> omega
  have hgn_v : ∀ x, G.Adj e x → GrahamH2Proof.vdeg G x = 3 := by
    intro x hx; rw [GrahamH2Proof.vdeg_eq_degree]; exact gn x hx
  have hgood : ∀ j : ℕ, GrahamH2Proof.GoodLevel (GrahamH2Proof.lineIter ⟨V, G⟩ (j + 1)) j := by
    intro j
    rw [GrahamH2Proof.lineIter_eq]
    induction j with
    | zero => exact GrahamH2Proof.goodLevel_zero V G e hge_v hgx_v hgn_v
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have : Finite ((lineStep^[j + 1]) ⟨V, G⟩).1 :=
        GrahamH2Proof.lineStep_iter_finite ⟨V, G⟩ (j + 1)
      exact GrahamH2Proof.goodLevel_step _ j ih
  -- Choose truncation threshold K ≥ 1 so exp(-(u/4)*K) * Mhalf ≤ 1/40000
  let K : ℝ := max 1 ((4 / u) * Real.log (40000 * Mhalf))
  have hK_pos : 1 ≤ K := le_max_left _ _
  have htail_quarter : Real.exp (-(u / 4) * K) * Mhalf ≤ 1 / 40000 := by
    have hK_ge : (4 / u) * Real.log (40000 * Mhalf) ≤ K := le_max_right _ _
    have hlog : Real.log (40000 * Mhalf) ≤ (u / 4) * K := by
      have := mul_le_mul_of_nonneg_left hK_ge (show 0 ≤ u / 4 by linarith)
      have hsimp : (u / 4) * ((4 / u) * Real.log (40000 * Mhalf)) = Real.log (40000 * Mhalf) := by
        field_simp [hu.ne']
      linarith
    have hexp : 40000 * Mhalf ≤ Real.exp ((u / 4) * K) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at this
    rw [show -(u / 4) * K = -((u / 4) * K) by ring, Real.exp_neg]
    have hpos_e : 0 < Real.exp ((u / 4) * K) := Real.exp_pos _
    rw [inv_mul_eq_div, div_le_iff₀ hpos_e]
    linarith
  have htail_half : Real.exp (-(u / 2) * K) * Mhalf ≤ 1 / 40000 := by
    have hle : -(u / 2) * K ≤ -(u / 4) * K := by nlinarith
    have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hMhalf_pos.le
    linarith
  -- Choose N large enough for all j ≥ N
  obtain ⟨N1, hN1⟩ := GrahamH2Proof.exists_nat_j_div_two_pow_le (show 0 < u / 4 by linarith)
  obtain ⟨N2, hN2⟩ := GrahamH2Proof.exists_nat_j_div_two_pow_le (show 0 < 1 / (100000 * K) by positivity)
  obtain ⟨N3, hN3⟩ := GrahamH2Proof.exists_nat_two_pow_ge (max (K + 10) (max (100000 * u * (K + 10) ^ 2) (1 / u)))
  refine ⟨max (max N1 N2) (max N3 4), fun j hj => ?_⟩
  have hj1 : N1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
  have hj2 : N2 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
  have hj3 : N3 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have hj4 : 4 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j_ge_K : K + 10 ≤ (2 : ℝ) ^ j := le_trans (le_max_left _ _) (hN3 j hj3)
  have h2j_ge_err : 100000 * u * (K + 10) ^ 2 ≤ (2 : ℝ) ^ j :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hN3 j hj3)
  have h2j_ge_u : 1 / u ≤ (2 : ℝ) ^ j :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hN3 j hj3)
  have hjn_real : (j : ℝ) + 1 ≤ 3 * u * (2 : ℝ) ^ j := by
    have h1 := hN1 j hj1
    have h2 : (j : ℝ) + 2 ≤ (u / 4) * (2 : ℝ) ^ j := (div_le_iff₀ h2j_pos).mp h1
    linarith
  let n : ℕ := ⌊3 * u * (2 : ℝ) ^ j⌋₊
  have hn_ge_j : j ≤ n := by
    have hlt : (j : ℝ) ≤ 3 * u * (2 : ℝ) ^ j := by linarith
    exact Nat.le_floor hlt
  have hn_gt : 3 * u * (2 : ℝ) ^ j - 1 < (n : ℝ) := by
    have := Nat.lt_floor_add_one (3 * u * (2 : ℝ) ^ j)
    linarith
  have hn_le : (n : ℝ) ≤ 3 * u * (2 : ℝ) ^ j := Nat.floor_le (by positivity)
  let m : ℕ := n - j
  have hjm : j + m = n := Nat.add_sub_of_le hn_ge_j
  let Xj := GrahamH2Proof.lineIter ⟨V, G⟩ (j + 1)
  haveI hfin_j : Finite Xj.1 := GrahamH2Proof.lineIter_finite ⟨V, G⟩ (j + 1)
  letI : Fintype Xj.1 := Fintype.ofFinite _
  have hgap_nonneg : ∀ x : Xj.1, 0 ≤ GrahamH2Proof.gap Xj j x := by
    intro x
    unfold GrahamH2Proof.gap GrahamH2Proof.Δ
    have hle := (hgood j).1 x
    have hle' : (GrahamH2Proof.vdeg Xj.2 x : ℝ) ≤ 2 + 3 * (2 : ℝ) ^ j := by exact_mod_cast hle
    linarith
  have hPpos : 0 < ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := GrahamH2Proof.prod_pos j
  have hProd_pos : 0 < ∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2) :=
    Finset.prod_pos fun t _ => by have := GrahamH2Proof.Δ_pos (j + t); positivity
  have hA_eq_sum : ∀ v : ℝ, A j v =
      (∑ x : Xj.1, Real.exp (-v * GrahamH2Proof.gap Xj j x)) /
        ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
    intro v
    dsimp only [A]
    congr 1
    have heq : (lineStep^[j + 1]) ⟨V, G⟩ = Xj := (GrahamH2Proof.lineIter_eq ⟨V, G⟩ (j + 1)).symm
    rw [heq, finsum_eq_sum_of_fintype]
    rfl
  have hDO_eq : D j * O n =
      ((lineSeq ⟨V, G⟩ (n + 1) : ℝ) / ∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2)) /
        ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) :=
    GrahamH2Proof.D_mul_O_eq ⟨V, G⟩ j n hn_ge_j
  have hA_ge_one : 1 ≤ A j u := (hMu j).1
  have hAhalf_le : A j (u / 2) ≤ Mhalf := (hMhalf j).2
  -- ============================================================
  -- Proof of BOTH bounds
  -- ============================================================
  constructor
  · -- LOWER BOUND: 9999 * A j u ≤ 10000 * (D j * O n)
    let S : Finset Xj.1 := univ.filter (fun x => GrahamH2Proof.gap Xj j x ≤ K)
    -- Step 1: Truncation loss ≤ 1/40000 * A j u
    have htrunc : (1 - 1 / 40000) * A j u ≤
        (∑ x ∈ S, Real.exp (-u * GrahamH2Proof.gap Xj j x)) /
          ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
      have hsplit : ∑ x : Xj.1, Real.exp (-u * GrahamH2Proof.gap Xj j x) =
          (∑ x ∈ S, Real.exp (-u * GrahamH2Proof.gap Xj j x)) +
          (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
            Real.exp (-u * GrahamH2Proof.gap Xj j x)) :=
        (sum_filter_add_sum_filter_not univ _ _).symm
      have htail_sum : ∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
            Real.exp (-u * GrahamH2Proof.gap Xj j x) ≤
          Real.exp (-(u / 2) * K) * ∑ x : Xj.1, Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x) := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
              Real.exp (-u * GrahamH2Proof.gap Xj j x)
            ≤ ∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
                Real.exp (-(u / 2) * K) * Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x) := by
              refine sum_le_sum fun x hx => ?_
              have hgt : K < GrahamH2Proof.gap Xj j x := not_le.mp (mem_filter.mp hx).2
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ ∑ x : Xj.1, Real.exp (-(u / 2) * K) * Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      have htail_div : (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
            Real.exp (-u * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) ≤
          1 / 40000 := by
        calc (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
              Real.exp (-u * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2)
            ≤ (Real.exp (-(u / 2) * K) * ∑ x : Xj.1, Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x)) /
                ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) :=
              div_le_div_of_nonneg_right htail_sum hPpos.le
          _ = Real.exp (-(u / 2) * K) * A j (u / 2) := by
              rw [hA_eq_sum (u / 2)]; ring
          _ ≤ Real.exp (-(u / 2) * K) * Mhalf :=
              mul_le_mul_of_nonneg_left hAhalf_le (Real.exp_pos _).le
          _ ≤ 1 / 40000 := htail_half
      have hA_split : A j u =
          (∑ x ∈ S, Real.exp (-u * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) +
          (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
            Real.exp (-u * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
        rw [hA_eq_sum u, hsplit, add_div]
      linarith
    -- Step 2: Mass propagation from seeds in S
    let Xn := GrahamH2Proof.lineIter Xj m
    haveI hfin_n : Finite Xn.1 := GrahamH2Proof.lineIter_finite Xj m
    letI : Fintype Xn.1 := Fintype.ofFinite _
    have hcard_Xn : (Nat.card Xn.1 : ℝ) = (lineSeq ⟨V, G⟩ (n + 1) : ℝ) := by
      have heq : Xn = (lineStep^[n + 1]) ⟨V, G⟩ := by
        dsimp only [Xn, Xj]
        rw [GrahamH2Proof.lineIter_add, GrahamH2Proof.lineIter_eq]
        congr 1; omega
      unfold lineSeq
      rw [heq]
    have hmass_le_card : ∑ x₀ ∈ S, ∑ y : Xn.1,
          GrahamH2Proof.pushWIter Xj (fun x => if x = x₀ then (1 : ℝ) else 0) m y ≤
        (lineSeq ⟨V, G⟩ (n + 1) : ℝ) := by
      rw [← hcard_Xn, Nat.card_eq_fintype_card, Finset.sum_comm]
      have hcard_sum : (Fintype.card Xn.1 : ℝ) = ∑ _y : Xn.1, (1 : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [hcard_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← GrahamH2Proof.pushWIter_sum S Xj (fun x₀ x => if x = x₀ then (1 : ℝ) else 0) m y]
      refine GrahamH2Proof.pushWIter_le_one Xj (fun x => ?_) m y
      by_cases hx : x ∈ S
      · have : ∑ x₀ ∈ S, (if x = x₀ then (1 : ℝ) else 0) = 1 := by simp [hx]
        linarith
      · have : ∑ x₀ ∈ S, (if x = x₀ then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x₀ hx₀ => ?_
          rw [if_neg]; rintro rfl; exact hx hx₀
        linarith
    -- Step 3: Per-seed lower bound
    have hseed_bound : ∀ x₀ ∈ S,
        (∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2)) *
          ((1 - 3 / 100000) * Real.exp (-u * GrahamH2Proof.gap Xj j x₀)) ≤
        ∑ y : Xn.1, GrahamH2Proof.pushWIter Xj (fun x => if x = x₀ then (1 : ℝ) else 0) m y := by
      intro x₀ hx₀
      have hgx₀_le : GrahamH2Proof.gap Xj j x₀ ≤ K := (mem_filter.mp hx₀).2
      have hgx₀_nn : 0 ≤ GrahamH2Proof.gap Xj j x₀ := hgap_nonneg x₀
      have hgap_cond : GrahamH2Proof.gap Xj j x₀ + 10 ≤ (3 / 2) * (2 : ℝ) ^ j := by linarith
      have hseed := (GrahamH2Proof.seed_mass_lower G e ge gx gn j x₀ hgx₀_nn hgap_cond m).2.2
      -- Convert (1 - z)^m ≥ (1 - 3/100000) * exp(-u * g)
      let z : ℝ := (GrahamH2Proof.gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)
      have hz0 : 0 ≤ z := by dsimp only [z]; positivity
      have hz1 : z ≤ 1 / 2 := by
        dsimp only [z]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hexp_z : Real.exp (-z - 2 * z ^ 2) ≤ 1 - z := GrahamH2Proof.one_sub_ge_exp hz0 hz1
      have hpow_z : Real.exp ((m : ℝ) * (-z - 2 * z ^ 2)) ≤ (1 - z) ^ m := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_z m
      have hm_le : (m : ℝ) ≤ 3 * u * (2 : ℝ) ^ j := by
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
        linarith
      have hexp_arg : -u * GrahamH2Proof.gap Xj j x₀ - 3 / 100000 ≤ (m : ℝ) * (-z - 2 * z ^ 2) := by
        have h1 : (m : ℝ) * z ≤ u * (GrahamH2Proof.gap Xj j x₀ + 10) := by
          dsimp only [z]
          calc (m : ℝ) * ((GrahamH2Proof.gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j))
              ≤ (3 * u * (2 : ℝ) ^ j) * ((GrahamH2Proof.gap Xj j x₀ + 10) / (3 * (2 : ℝ) ^ j)) :=
                mul_le_mul_of_nonneg_right hm_le (by positivity)
            _ = u * (GrahamH2Proof.gap Xj j x₀ + 10) := by field_simp [h2j_pos.ne']
        have h2 : (m : ℝ) * (2 * z ^ 2) ≤ 1 / 100000 := by
          have hz_le : z ≤ (K + 10) / (3 * (2 : ℝ) ^ j) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h2' : (m : ℝ) * (2 * z ^ 2) ≤
              (3 * u * (2 : ℝ) ^ j) * (2 * ((K + 10) / (3 * (2 : ℝ) ^ j)) ^ 2) := by
            have hzsq : z ^ 2 ≤ ((K + 10) / (3 * (2 : ℝ) ^ j)) ^ 2 :=
              pow_le_pow_left₀ hz0 hz_le 2
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hsimp : (3 * u * (2 : ℝ) ^ j) * (2 * ((K + 10) / (3 * (2 : ℝ) ^ j)) ^ 2) =
              (2 / 3) * (u * (K + 10) ^ 2 / (2 : ℝ) ^ j) := by
            field_simp [h2j_pos.ne']
          have hdiv : u * (K + 10) ^ 2 / (2 : ℝ) ^ j ≤ 1 / 100000 := by
            rw [div_le_iff₀ h2j_pos]; linarith
          linarith
        have h10u : 10 * u ≤ 1 / 100000 := by linarith
        linarith
      have hexp_split : (1 - 3 / 100000) * Real.exp (-u * GrahamH2Proof.gap Xj j x₀) ≤
          (1 - z) ^ m := by
        have h1 : 1 - 3 / 100000 ≤ Real.exp (-(3 / 100000 : ℝ)) := by
          have := Real.add_one_le_exp (-(3 / 100000 : ℝ))
          linarith
        calc (1 - 3 / 100000) * Real.exp (-u * GrahamH2Proof.gap Xj j x₀)
            ≤ Real.exp (-(3 / 100000 : ℝ)) * Real.exp (-u * GrahamH2Proof.gap Xj j x₀) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (-u * GrahamH2Proof.gap Xj j x₀ - 3 / 100000) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((m : ℝ) * (-z - 2 * z ^ 2)) := Real.exp_le_exp.mpr hexp_arg
          _ ≤ (1 - z) ^ m := hpow_z
      calc (∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2)) *
            ((1 - 3 / 100000) * Real.exp (-u * GrahamH2Proof.gap Xj j x₀))
          ≤ (∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2)) * (1 - z) ^ m :=
            mul_le_mul_of_nonneg_left hexp_split hProd_pos.le
        _ ≤ ∑ y : Xn.1, GrahamH2Proof.pushWIter Xj (fun x => if x = x₀ then (1 : ℝ) else 0) m y := by
            convert hseed
    have hsum_seeds : (1 - 3 / 100000) * (∑ x₀ ∈ S, Real.exp (-u * GrahamH2Proof.gap Xj j x₀)) ≤
        (lineSeq ⟨V, G⟩ (n + 1) : ℝ) / ∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2) := by
      rw [le_div_iff₀ hProd_pos]
      calc (1 - 3 / 100000) * (∑ x₀ ∈ S, Real.exp (-u * GrahamH2Proof.gap Xj j x₀)) *
            (∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2))
          = ∑ x₀ ∈ S, (∏ t ∈ range m, (GrahamH2Proof.Δ (j + t) / 2)) *
              ((1 - 3 / 100000) * Real.exp (-u * GrahamH2Proof.gap Xj j x₀)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ x₀ ∈ S, ∑ y : Xn.1,
              GrahamH2Proof.pushWIter Xj (fun x => if x = x₀ then (1 : ℝ) else 0) m y :=
            sum_le_sum hseed_bound
        _ ≤ (lineSeq ⟨V, G⟩ (n + 1) : ℝ) := hmass_le_card
    have hdiv_P : (1 - 3 / 100000) *
          ((∑ x₀ ∈ S, Real.exp (-u * GrahamH2Proof.gap Xj j x₀)) /
            ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2)) ≤ D j * O n := by
      rw [hDO_eq, mul_div_assoc']
      exact div_le_div_of_nonneg_right hsum_seeds hPpos.le
    nlinarith
  · -- UPPER BOUND: 10000 * (D j * O n) ≤ 10001 * A j u
    have hup := GrahamH2Proof.upper_iter_bound m Xj j
    have hcard_Xn : (Nat.card (GrahamH2Proof.lineIter Xj m).1 : ℝ) = (lineSeq ⟨V, G⟩ (n + 1) : ℝ) := by
      have heq : GrahamH2Proof.lineIter Xj m = (lineStep^[n + 1]) ⟨V, G⟩ := by
        dsimp only [Xj]
        rw [GrahamH2Proof.lineIter_add, GrahamH2Proof.lineIter_eq]
        congr 1; omega
      unfold lineSeq
      rw [heq]
    rw [hcard_Xn, finsum_eq_sum_of_fintype] at hup
    have hDO_le : D j * O n ≤
        (∑ x : Xj.1, Real.exp (-GrahamH2Proof.alphaVal j m * GrahamH2Proof.gap Xj j x)) /
          ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
      rw [hDO_eq]
      apply div_le_div_of_nonneg_right _ hPpos.le
      rw [div_le_iff₀ hProd_pos]
      linarith
    -- Lower bound on α = alphaVal j m
    let α := GrahamH2Proof.alphaVal j m
    have hα_lower : u - ((j : ℝ) + 2) / (3 * (2 : ℝ) ^ j) ≤ α := by
      have ha := GrahamH2Proof.alphaVal_lower j m
      have hm_gt : 3 * u * (2 : ℝ) ^ j - (j : ℝ) - 1 < (m : ℝ) := by
        have hjm' : (j : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hjm
        linarith
      have h1 : (3 * u * (2 : ℝ) ^ j - (j : ℝ) - 1) / (3 * (2 : ℝ) ^ j) ≤ (m : ℝ) / (3 * (2 : ℝ) ^ j) :=
        div_le_div_of_nonneg_right hm_gt.le (by positivity)
      have h2 : 4 / (9 * ((2 : ℝ) ^ j) ^ 2) ≤ 1 / (3 * (2 : ℝ) ^ j) := by
        have h2j_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ j := by
          have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj4
          norm_num at this; exact this
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h2j_ge16]
      have h3 : (3 * u * (2 : ℝ) ^ j - (j : ℝ) - 1) / (3 * (2 : ℝ) ^ j) =
          u - ((j : ℝ) + 1) / (3 * (2 : ℝ) ^ j) := by
        field_simp [h2j_pos.ne']; ring
      have h4 : ((j : ℝ) + 1) / (3 * (2 : ℝ) ^ j) + 1 / (3 * (2 : ℝ) ^ j) =
          ((j : ℝ) + 2) / (3 * (2 : ℝ) ^ j) := by ring
      linarith
    have hα_ge_34 : (3 / 4) * u ≤ α := by
      have h1 := hN1 j hj1
      have h2 : ((j : ℝ) + 2) / (3 * (2 : ℝ) ^ j) ≤ u / 4 := by
        have h3 : ((j : ℝ) + 2) / (3 * (2 : ℝ) ^ j) ≤ ((j : ℝ) + 2) / (2 : ℝ) ^ j :=
          div_le_div_of_nonneg_left (by positivity) h2j_pos (by linarith only [h2j_pos])
        linarith only [h1, h3]
      linarith only [hα_lower, h2]
    -- Split sum at gap ≤ K vs gap > K
    let S : Finset Xj.1 := univ.filter (fun x => GrahamH2Proof.gap Xj j x ≤ K)
    have hsplit : ∑ x : Xj.1, Real.exp (-α * GrahamH2Proof.gap Xj j x) =
        (∑ x ∈ S, Real.exp (-α * GrahamH2Proof.gap Xj j x)) +
        (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
          Real.exp (-α * GrahamH2Proof.gap Xj j x)) :=
      (sum_filter_add_sum_filter_not univ _ _).symm
    have hhead : ∑ x ∈ S, Real.exp (-α * GrahamH2Proof.gap Xj j x) ≤
        (1 + 1 / 20000) * ∑ x : Xj.1, Real.exp (-u * GrahamH2Proof.gap Xj j x) := by
      have hδK : (u - α) * K ≤ 1 / 100000 := by
        have h1 := hN2 j hj2
        have h2 : u - α ≤ ((j : ℝ) + 2) / (3 * (2 : ℝ) ^ j) := by linarith only [hα_lower]
        have h3 : ((j : ℝ) + 2) / (3 * (2 : ℝ) ^ j) ≤ ((j : ℝ) + 2) / (2 : ℝ) ^ j :=
          div_le_div_of_nonneg_left (by positivity) h2j_pos (by linarith only [h2j_pos])
        have h4 : u - α ≤ 1 / (100000 * K) := by linarith only [h1, h2, h3]
        have h5 := mul_le_mul_of_nonneg_right h4 (by linarith only [hK_pos] : 0 ≤ K)
        have h6 : 1 / (100000 * K) * K = 1 / 100000 := by
          field_simp [(by linarith only [hK_pos] : (0 : ℝ) < K).ne']
        linarith only [h5, h6]
      have hexp_δ : Real.exp ((u - α) * K) ≤ 1 + 1 / 20000 := by
        have h1 : Real.exp ((u - α) * K) ≤ Real.exp (1 / 100000) := Real.exp_le_exp.mpr hδK
        have h2 : Real.exp (1 / 100000 : ℝ) ≤ (1 - 1 / 100000)⁻¹ := by
          have hex := Real.add_one_le_exp (-(1 / 100000 : ℝ))
          rw [Real.exp_neg] at hex
          exact (le_inv_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith only [hex])
        have h3 : ((1 - 1 / 100000 : ℝ))⁻¹ ≤ 1 + 1 / 20000 := by norm_num
        linarith only [h1, h2, h3]
      rw [Finset.mul_sum]
      calc ∑ x ∈ S, Real.exp (-α * GrahamH2Proof.gap Xj j x)
          ≤ ∑ x ∈ S, (1 + 1 / 20000) * Real.exp (-u * GrahamH2Proof.gap Xj j x) := by
            refine sum_le_sum fun x hx => ?_
            have hgx_le : GrahamH2Proof.gap Xj j x ≤ K := (mem_filter.mp hx).2
            have hgx_nn : 0 ≤ GrahamH2Proof.gap Xj j x := hgap_nonneg x
            have hrewrite : Real.exp (-α * GrahamH2Proof.gap Xj j x) =
                Real.exp ((u - α) * GrahamH2Proof.gap Xj j x) * Real.exp (-u * GrahamH2Proof.gap Xj j x) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hrewrite]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hle_exp : (u - α) * GrahamH2Proof.gap Xj j x ≤ max 0 ((u - α) * K) := by
              by_cases hua : 0 ≤ u - α
              · exact le_trans (mul_le_mul_of_nonneg_left hgx_le hua) (le_max_right _ _)
              · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hua) hgx_nn) (le_max_left _ _)
            have hmax_le : Real.exp (max 0 ((u - α) * K)) ≤ 1 + 1 / 20000 := by
              rcases max_choice 0 ((u - α) * K) with hm | hm <;> rw [hm]
              · rw [Real.exp_zero]; norm_num
              · exact hexp_δ
            exact (Real.exp_le_exp.mpr hle_exp).trans hmax_le
        _ ≤ ∑ x : Xj.1, (1 + 1 / 20000) * Real.exp (-u * GrahamH2Proof.gap Xj j x) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have htail : (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
          Real.exp (-α * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) ≤
        1 / 40000 := by
      have hts : ∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
            Real.exp (-α * GrahamH2Proof.gap Xj j x) ≤
          Real.exp (-(u / 4) * K) * ∑ x : Xj.1, Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x) := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
              Real.exp (-α * GrahamH2Proof.gap Xj j x)
            ≤ ∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
                Real.exp (-(u / 4) * K) * Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x) := by
              refine sum_le_sum fun x hx => ?_
              have hgt : K < GrahamH2Proof.gap Xj j x := not_le.mp (mem_filter.mp hx).2
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith only [hgt, hα_ge_34, hu, hK_pos])
          _ ≤ ∑ x : Xj.1, Real.exp (-(u / 4) * K) * Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      calc (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
            Real.exp (-α * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2)
          ≤ (Real.exp (-(u / 4) * K) * ∑ x : Xj.1, Real.exp (-(u / 2) * GrahamH2Proof.gap Xj j x)) /
              ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) :=
            div_le_div_of_nonneg_right hts hPpos.le
        _ = Real.exp (-(u / 4) * K) * A j (u / 2) := by
            rw [hA_eq_sum (u / 2)]; ring
        _ ≤ Real.exp (-(u / 4) * K) * Mhalf :=
            mul_le_mul_of_nonneg_left hAhalf_le (Real.exp_pos _).le
        _ ≤ 1 / 40000 := htail_quarter
    have hhead_div : (∑ x ∈ S, Real.exp (-α * GrahamH2Proof.gap Xj j x)) /
          ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) ≤ (1 + 1 / 20000) * A j u := by
      rw [hA_eq_sum u, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hhead hPpos.le
    have hDO_split : D j * O n ≤
        (∑ x ∈ S, Real.exp (-α * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) +
        (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
          Real.exp (-α * GrahamH2Proof.gap Xj j x)) / ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
      calc D j * O n
          ≤ (∑ x : Xj.1, Real.exp (-α * GrahamH2Proof.gap Xj j x)) /
              ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := hDO_le
        _ = ((∑ x ∈ S, Real.exp (-α * GrahamH2Proof.gap Xj j x)) +
              (∑ x ∈ univ.filter (fun x : Xj.1 => ¬ GrahamH2Proof.gap Xj j x ≤ K),
                Real.exp (-α * GrahamH2Proof.gap Xj j x))) /
              ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by rw [hsplit]
        _ = _ := add_div _ _ _
    linarith only [hDO_split, hhead_div, htail, hA_ge_one]
