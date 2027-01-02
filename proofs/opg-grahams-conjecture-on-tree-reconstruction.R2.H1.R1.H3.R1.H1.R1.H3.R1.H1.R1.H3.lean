import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

namespace GrahamH3Proof

private noncomputable def vdeg {V : Type} (H : SimpleGraph V) (x : V) : ℕ :=
  Nat.card (H.neighborSet x)

private lemma vdeg_eq_degree {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (x : V) :
    vdeg H x = H.degree x := by
  unfold vdeg
  rw [← H.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

private def lineIter (X : Σ V : Type, SimpleGraph V) : ℕ → (Σ V : Type, SimpleGraph V)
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

private lemma lineStep_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    Finite (lineStep X).1 := by
  unfold lineStep
  infer_instance

private lemma lineIter_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    ∀ k : ℕ, Finite (lineIter X k).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
    have : Finite (lineIter X k).1 := lineIter_finite X k
    exact lineStep_finite (lineIter X k)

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
    have hw : w ∈ univ.filter (fun e' : H.edgeSet => u ∈ e'.1) := by simp [w]
    have hA_eq : A = (univ.filter (fun e' : H.edgeSet => u ∈ e'.1)).erase w := by
      ext e'; simp [A, and_comm]
    rw [hA_eq, card_erase_add_one hw]
  have hB_card : B.card + 1 = vdeg H v := by
    rw [← card_edgeSet_incident H v]
    have hw : w ∈ univ.filter (fun e' : H.edgeSet => v ∈ e'.1) := by simp [w]
    have hB_eq : B = (univ.filter (fun e' : H.edgeSet => v ∈ e'.1)).erase w := by
      ext e'; simp [B, and_comm]
    rw [hB_eq, card_erase_add_one hw]
  rw [← H.lineGraph.card_neighborFinset_eq_degree, hN, card_union_of_disjoint hAB_disj]
  omega

private noncomputable def gap (X : Σ V : Type, SimpleGraph V) (j : ℕ) (x : X.1) : ℝ :=
  2 + 3 * (2 : ℝ) ^ j - (vdeg X.2 x : ℝ)

private lemma gap_step (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    (u v : X.1) (hw : s(u, v) ∈ X.2.edgeSet) :
    gap (lineStep X) (j + 1) ⟨s(u, v), hw⟩ = gap X j u + gap X j v := by
  let : Fintype X.1 := Fintype.ofFinite X.1
  have hadj : X.2.Adj u v := X.2.mem_edgeSet.mp hw
  have hdeg : vdeg X.2.lineGraph ⟨s(u, v), hw⟩ + 2 = vdeg X.2 u + vdeg X.2 v :=
    lineGraph_vdeg_add_two X.2 u v hadj
  have hdegR : (vdeg X.2.lineGraph ⟨s(u, v), hw⟩ : ℝ) + 2 =
      (vdeg X.2 u : ℝ) + (vdeg X.2 v : ℝ) := by exact_mod_cast hdeg
  unfold gap lineStep
  dsimp only
  ring_nf at hdegR ⊢
  linarith

private lemma max_deg_bound {V : Type} [Fintype V] (G : SimpleGraph V) (e : V)
    (hge : vdeg G e = 4)
    (hgx : ∀ x, x ≠ e → vdeg G x ≤ 3)
    (hgn : ∀ x, G.Adj e x → vdeg G x = 3) :
    ∀ j : ℕ, ∀ x : (lineIter ⟨V, G⟩ (j + 1)).1,
      vdeg (lineIter ⟨V, G⟩ (j + 1)).2 x ≤ 2 + 3 * 2 ^ j := by
  intro j
  induction j with
  | zero =>
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp hw
      have hdeg : vdeg G.lineGraph ⟨s(u, v), hw⟩ + 2 = vdeg G u + vdeg G v :=
        lineGraph_vdeg_add_two G u v hadj
      by_cases hu : u = e
      · have hdu : vdeg G u = 4 := hu ▸ hge
        have hdv : vdeg G v = 3 := hgn v (hu ▸ hadj)
        change vdeg G.lineGraph ⟨s(u, v), hw⟩ ≤ 2 + 3 * 2 ^ 0
        omega
      · by_cases hv : v = e
        · have hdv : vdeg G v = 4 := hv ▸ hge
          have hdu : vdeg G u = 3 := hgn u (hv ▸ hadj.symm)
          change vdeg G.lineGraph ⟨s(u, v), hw⟩ ≤ 2 + 3 * 2 ^ 0
          omega
        · have hdu := hgx u hu
          have hdv := hgx v hv
          change vdeg G.lineGraph ⟨s(u, v), hw⟩ ≤ 2 + 3 * 2 ^ 0
          omega
  | succ j ih =>
    have hfin : Finite (lineIter ⟨V, G⟩ (j + 1)).1 := lineIter_finite ⟨V, G⟩ (j + 1)
    let : Fintype (lineIter ⟨V, G⟩ (j + 1)).1 := Fintype.ofFinite _
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj := (lineIter ⟨V, G⟩ (j + 1)).2.mem_edgeSet.mp hw
      have hdeg : vdeg (lineIter ⟨V, G⟩ (j + 1)).2.lineGraph ⟨s(u, v), hw⟩ + 2 =
          vdeg (lineIter ⟨V, G⟩ (j + 1)).2 u + vdeg (lineIter ⟨V, G⟩ (j + 1)).2 v :=
        lineGraph_vdeg_add_two (lineIter ⟨V, G⟩ (j + 1)).2 u v hadj
      have hdu := ih u
      have hdv := ih v
      have hD : 2 + 3 * 2 ^ (j + 1) + 2 = (2 + 3 * 2 ^ j) + (2 + 3 * 2 ^ j) := by ring
      change vdeg (lineIter ⟨V, G⟩ (j + 1)).2.lineGraph ⟨s(u, v), hw⟩ ≤ 2 + 3 * 2 ^ (j + 1)
      omega

-- Injective graph homomorphisms and their induced line-graph embeddings
private structure InjHom (X Y : Σ V : Type, SimpleGraph V) where
  toFun : X.1 → Y.1
  inj : Function.Injective toFun
  map_adj : ∀ {u v : X.1}, X.2.Adj u v → Y.2.Adj (toFun u) (toFun v)

private def lineMap {X Y : Σ V : Type, SimpleGraph V} (φ : InjHom X Y) :
    InjHom (lineStep X) (lineStep Y) where
  toFun w := ⟨Sym2.map φ.toFun w.1, by
    rcases w with ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      exact Y.2.mem_edgeSet.mpr (φ.map_adj (X.2.mem_edgeSet.mp hw))⟩
  inj := by
    intro w₁ w₂ h
    apply Subtype.ext
    have h' : Sym2.map φ.toFun w₁.1 = Sym2.map φ.toFun w₂.1 := congrArg Subtype.val h
    exact Sym2.map.injective φ.inj h'
  map_adj := by
    intro w₁ w₂ ⟨hne, ⟨z, hz₁, hz₂⟩⟩
    refine ⟨fun heq => hne (Subtype.ext (Sym2.map.injective φ.inj (congrArg Subtype.val heq))), ?_⟩
    exact ⟨φ.toFun z, Sym2.mem_map.mpr ⟨z, hz₁, rfl⟩, Sym2.mem_map.mpr ⟨z, hz₂, rfl⟩⟩

private lemma lineMap_adj_iff {X Y : Σ V : Type, SimpleGraph V} (φ : InjHom X Y)
    (w₁ w₂ : (lineStep X).1) :
    (lineStep Y).2.Adj (lineMap φ |>.toFun w₁) (lineMap φ |>.toFun w₂) ↔ (lineStep X).2.Adj w₁ w₂ := by
  constructor
  · rintro ⟨hne, ⟨b, hb₁, hb₂⟩⟩
    have hne' : w₁ ≠ w₂ := fun h => hne (by rw [h])
    obtain ⟨a₁, ha₁, rfl⟩ := Sym2.mem_map.mp hb₁
    obtain ⟨a₂, ha₂, hfeq⟩ := Sym2.mem_map.mp hb₂
    have haeq : a₂ = a₁ := φ.inj hfeq
    exact ⟨hne', ⟨a₁, ha₁, haeq ▸ ha₂⟩⟩
  · exact (lineMap φ).map_adj

private def lineMapIter {X Y : Σ V : Type, SimpleGraph V} (φ : InjHom X Y) :
    ∀ k : ℕ, InjHom (lineIter X k) (lineIter Y k)
  | 0 => φ
  | k + 1 => lineMap (lineMapIter φ k)

private def lineIso {X Y : Σ V : Type, SimpleGraph V} (σ : X.2 ≃g Y.2) :
    (lineStep X).2 ≃g (lineStep Y).2 where
  toFun w := ⟨Sym2.map σ w.1, by
    rcases w with ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v => exact Y.2.mem_edgeSet.mpr (σ.map_rel_iff.mpr (X.2.mem_edgeSet.mp hw))⟩
  invFun w := ⟨Sym2.map σ.symm w.1, by
    rcases w with ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v => exact X.2.mem_edgeSet.mpr (σ.symm.map_rel_iff.mpr (Y.2.mem_edgeSet.mp hw))⟩
  left_inv w := by
    apply Subtype.ext
    simp [Sym2.map_map]
  right_inv w := by
    apply Subtype.ext
    simp [Sym2.map_map]
  map_rel_iff' := by
    intro w₁ w₂
    constructor
    · rintro ⟨hne, ⟨b, hb₁, hb₂⟩⟩
      refine ⟨fun h => hne (by rw [h]), ?_⟩
      obtain ⟨a₁, ha₁, rfl⟩ := Sym2.mem_map.mp hb₁
      obtain ⟨a₂, ha₂, hfeq⟩ := Sym2.mem_map.mp hb₂
      exact ⟨a₁, ha₁, (σ.injective hfeq) ▸ ha₂⟩
    · rintro ⟨hne, ⟨a, ha₁, ha₂⟩⟩
      refine ⟨fun h => hne (Subtype.ext (Sym2.map.injective σ.injective (congrArg Subtype.val h))), ?_⟩
      exact ⟨σ a, Sym2.mem_map.mpr ⟨a, ha₁, rfl⟩, Sym2.mem_map.mpr ⟨a, ha₂, rfl⟩⟩

private def lineIsoIter {X Y : Σ V : Type, SimpleGraph V} (σ : X.2 ≃g Y.2) :
    ∀ k : ℕ, (lineIter X k).2 ≃g (lineIter Y k).2
  | 0 => σ
  | k + 1 => lineIso (lineIsoIter σ k)

-- Inherited additive labelings on lineIter X k
private def inherit {X : Σ V : Type, SimpleGraph V} (f : X.1 → ℝ) :
    ∀ k : ℕ, (lineIter X k).1 → ℝ
  | 0, x => f x
  | k + 1, w => Sym2.lift ⟨fun u v => inherit f k u + inherit f k v, fun _ _ => add_comm _ _⟩ w.1

private lemma inherit_step {X : Σ V : Type, SimpleGraph V} (f : X.1 → ℝ) (k : ℕ)
    (u v : (lineIter X k).1) (hw : s(u, v) ∈ (lineIter X k).2.edgeSet) :
    inherit f (k + 1) ⟨s(u, v), hw⟩ = inherit f k u + inherit f k v := rfl

private lemma inherit_mono {X : Σ V : Type, SimpleGraph V} {f g : X.1 → ℝ}
    (h : ∀ x, f x ≤ g x) : ∀ k x, inherit f k x ≤ inherit g k x
  | 0, x => h x
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      exact add_le_add (inherit_mono h k u) (inherit_mono h k v)

private lemma inherit_nonneg {X : Σ V : Type, SimpleGraph V} {f : X.1 → ℝ}
    (h : ∀ x, 0 ≤ f x) : ∀ k x, 0 ≤ inherit f k x
  | 0, x => h x
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      exact add_nonneg (inherit_nonneg h k u) (inherit_nonneg h k v)

private lemma inherit_sub {X : Σ V : Type, SimpleGraph V} (f g : X.1 → ℝ) :
    ∀ k x, inherit (fun y => f y - g y) k x = inherit f k x - inherit g k x
  | 0, _ => rfl
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change inherit (fun y => f y - g y) k u + inherit (fun y => f y - g y) k v =
        (inherit f k u + inherit f k v) - (inherit g k u + inherit g k v)
      rw [inherit_sub f g k u, inherit_sub f g k v]
      ring

private lemma inherit_const_mul {X : Σ V : Type, SimpleGraph V} (c : ℝ) (f : X.1 → ℝ) :
    ∀ k x, inherit (fun y => c * f y) k x = c * inherit f k x
  | 0, _ => rfl
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change inherit (fun y => c * f y) k u + inherit (fun y => c * f y) k v =
        c * (inherit f k u + inherit f k v)
      rw [inherit_const_mul c f k u, inherit_const_mul c f k v]
      ring

private lemma inherit_sum {X : Σ V : Type, SimpleGraph V} {ι : Type} (s : Finset ι)
    (F : ι → X.1 → ℝ) :
    ∀ k x, inherit (fun y => ∑ t ∈ s, F t y) k x = ∑ t ∈ s, inherit (F t) k x
  | 0, _ => rfl
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change inherit (fun y => ∑ t ∈ s, F t y) k u + inherit (fun y => ∑ t ∈ s, F t y) k v =
        ∑ t ∈ s, (inherit (F t) k u + inherit (F t) k v)
      rw [inherit_sum s F k u, inherit_sum s F k v, sum_add_distrib]

private lemma inherit_comp_iso {X Y : Σ V : Type, SimpleGraph V} (σ : X.2 ≃g Y.2) (f : Y.1 → ℝ) :
    ∀ k x, inherit f k (lineIsoIter σ k x) = inherit (fun y => f (σ y)) k x
  | 0, _ => rfl
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change inherit f k (lineIsoIter σ k u) + inherit f k (lineIsoIter σ k v) =
        inherit (fun y => f (σ y)) k u + inherit (fun y => f (σ y)) k v
      rw [inherit_comp_iso σ f k u, inherit_comp_iso σ f k v]

-- Fixed retained graph H0: K4 + 8 leaves
private abbrev V0 : Type := Fin 4 ⊕ (Fin 4 × Fin 2)

private def H0Adj : V0 → V0 → Prop
  | Sum.inl i, Sum.inl k => i ≠ k
  | Sum.inl i, Sum.inr (k, _) => i = k
  | Sum.inr (k, _), Sum.inl i => k = i
  | Sum.inr _, Sum.inr _ => False

private def H0 : SimpleGraph V0 where
  Adj := H0Adj
  symm := ⟨by
    rintro (i | ⟨i, b⟩) (k | ⟨k, c⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (i | ⟨i, b⟩) h
    · exact h rfl
    · exact h⟩

private abbrev X0 : Σ V : Type, SimpleGraph V := ⟨V0, H0⟩

private def H0Aut (c : Fin 4) (d : Fin 2) : H0 ≃g H0 where
  toFun
    | Sum.inl i => Sum.inl (i + c)
    | Sum.inr (i, b) => Sum.inr (i + c, b + d)
  invFun
    | Sum.inl i => Sum.inl (i - c)
    | Sum.inr (i, b) => Sum.inr (i - c, b - d)
  left_inv := by
    rintro (i | ⟨i, b⟩) <;> simp
  right_inv := by
    rintro (i | ⟨i, b⟩) <;> simp
  map_rel_iff' := by
    rintro (i | ⟨i, b⟩) (k | ⟨k, b'⟩) <;> simp [H0, H0Adj]

private def lamR : V0 → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

private def lamK (k : ℕ) : V0 → ℝ
  | Sum.inl _ => 0
  | Sum.inr (i, b) => if b = 0 ∨ i.val < k then 1 else 2

private lemma lam_pointwise {kJ kG : ℕ} (hk : kJ < kG) (v : V0) :
    0 ≤ lamR v ∧ lamR v ≤ lamK kG v ∧ lamK kG v ≤ lamK kJ v ∧ lamK kJ v ≤ 2 * lamR v := by
  cases v with
  | inl i => simp [lamR, lamK]
  | inr p =>
    rcases p with ⟨i, b⟩
    simp only [lamR, lamK]
    by_cases hJ : b = 0 ∨ i.val < kJ
    · have hG : b = 0 ∨ i.val < kG := by
        rcases hJ with h | h
        · exact Or.inl h
        · exact Or.inr (lt_trans h hk)
      simp [hJ, hG]
    · by_cases hG : b = 0 ∨ i.val < kG <;> simp [hJ, hG] <;> norm_num

private lemma lamR_aut (c : Fin 4) (d : Fin 2) (v : V0) :
    lamR (H0Aut c d v) = lamR v := by
  cases v <;> rfl

private lemma lam_avg_base {kJ kG : ℕ} (hk : kJ < kG) (hkG : kG ≤ 4) (v : V0) :
    lamR v ≤ ∑ p : Fin 4 × Fin 2, (lamK kJ (H0Aut p.1 p.2 v) - lamK kG (H0Aut p.1 p.2 v)) := by
  cases v with
  | inl i =>
    simp [lamR, H0Aut, lamK]
  | inr q =>
    rcases q with ⟨i, b⟩
    have hnonneg : ∀ p : Fin 4 × Fin 2,
        0 ≤ lamK kJ (H0Aut p.1 p.2 (Sum.inr (i, b))) - lamK kG (H0Aut p.1 p.2 (Sum.inr (i, b))) := by
      intro p
      have := (lam_pointwise hk (H0Aut p.1 p.2 (Sum.inr (i, b)))).2.2.1
      linarith
    have hkJ4 : kJ < 4 := lt_of_lt_of_le hk hkG
    let p0 : Fin 4 × Fin 2 := (⟨kJ, hkJ4⟩ - i, 1 - b)
    have hsingle : lamK kJ (H0Aut p0.1 p0.2 (Sum.inr (i, b))) -
        lamK kG (H0Aut p0.1 p0.2 (Sum.inr (i, b))) = 1 := by
      have h1 : i + (⟨kJ, hkJ4⟩ - i) = ⟨kJ, hkJ4⟩ := add_sub_cancel _ _
      have h2 : b + (1 - b) = (1 : Fin 2) := add_sub_cancel _ _
      change lamK kJ (Sum.inr (i + (⟨kJ, hkJ4⟩ - i), b + (1 - b))) -
        lamK kG (Sum.inr (i + (⟨kJ, hkJ4⟩ - i), b + (1 - b))) = 1
      rw [h1, h2]
      dsimp only [lamK]
      have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
      simp [h1ne0, hk]
      norm_num
    calc lamR (Sum.inr (i, b))
        = 1 := rfl
      _ = lamK kJ (H0Aut p0.1 p0.2 (Sum.inr (i, b))) -
          lamK kG (H0Aut p0.1 p0.2 (Sum.inr (i, b))) := hsingle.symm
      _ ≤ ∑ p : Fin 4 × Fin 2,
          (lamK kJ (H0Aut p.1 p.2 (Sum.inr (i, b))) - lamK kG (H0Aut p.1 p.2 (Sum.inr (i, b)))) :=
          Finset.single_le_sum (fun p _ => hnonneg p) (mem_univ p0)

private lemma inherit_avg_ineq {kJ kG : ℕ} (hk : kJ < kG) (hkG : kG ≤ 4) (j : ℕ)
    (h : ℝ → ℝ) (hh : ∀ x, 0 ≤ h x) :
    haveI : Finite (lineIter X0 j).1 := lineIter_finite X0 j
    letI : Fintype (lineIter X0 j).1 := Fintype.ofFinite _
    (∑ x : (lineIter X0 j).1, inherit (X := X0) lamR j x * h (inherit (X := X0) lamR j x)) ≤
    8 * ∑ x : (lineIter X0 j).1,
      (inherit (X := X0) (lamK kJ) j x - inherit (X := X0) (lamK kG) j x) *
        h (inherit (X := X0) lamR j x) := by
  have hfin : Finite (lineIter X0 j).1 := lineIter_finite X0 j
  letI : Fintype (lineIter X0 j).1 := Fintype.ofFinite _
  let r := inherit (X := X0) lamR j
  let a := inherit (X := X0) (lamK kG) j
  let b := inherit (X := X0) (lamK kJ) j
  have hr_le : ∀ x : (lineIter X0 j).1,
      r x ≤ ∑ p : Fin 4 × Fin 2, (b (lineIsoIter (H0Aut p.1 p.2) j x) -
        a (lineIsoIter (H0Aut p.1 p.2) j x)) := by
    intro x
    have h0 := inherit_mono (X := X0) (lam_avg_base hk hkG) j x
    rw [inherit_sum] at h0
    refine h0.trans_eq ?_
    refine sum_congr rfl fun p _ => ?_
    dsimp only [a, b]
    rw [inherit_sub]
    congr 1
    · exact (inherit_comp_iso (X := X0) (Y := X0) (H0Aut p.1 p.2) (lamK kJ) j x).symm
    · exact (inherit_comp_iso (X := X0) (Y := X0) (H0Aut p.1 p.2) (lamK kG) j x).symm
  have hr_inv : ∀ (p : Fin 4 × Fin 2) (x : (lineIter X0 j).1),
      r (lineIsoIter (H0Aut p.1 p.2) j x) = r x := by
    intro p x
    dsimp only [r]
    rw [inherit_comp_iso]
    have hfun : (fun y => lamR (H0Aut p.1 p.2 y)) = lamR := funext (lamR_aut p.1 p.2)
    rw [hfun]
  calc ∑ x : (lineIter X0 j).1, r x * h (r x)
      ≤ ∑ x : (lineIter X0 j).1,
          (∑ p : Fin 4 × Fin 2, (b (lineIsoIter (H0Aut p.1 p.2) j x) -
            a (lineIsoIter (H0Aut p.1 p.2) j x))) * h (r x) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hr_le x) (hh (r x))
    _ = ∑ p : Fin 4 × Fin 2, ∑ x : (lineIter X0 j).1,
          (b (lineIsoIter (H0Aut p.1 p.2) j x) - a (lineIsoIter (H0Aut p.1 p.2) j x)) * h (r x) := by
        simp_rw [sum_mul]
        rw [sum_comm]
    _ = ∑ _p : Fin 4 × Fin 2, ∑ y : (lineIter X0 j).1, (b y - a y) * h (r y) := by
        refine sum_congr rfl fun p _ => ?_
        have hrew : ∀ x : (lineIter X0 j).1,
            (b (lineIsoIter (H0Aut p.1 p.2) j x) - a (lineIsoIter (H0Aut p.1 p.2) j x)) * h (r x) =
            (b (lineIsoIter (H0Aut p.1 p.2) j x) - a (lineIsoIter (H0Aut p.1 p.2) j x)) *
              h (r (lineIsoIter (H0Aut p.1 p.2) j x)) := by
          intro x; rw [hr_inv p x]
        simp_rw [hrew]
        exact Equiv.sum_comp (lineIsoIter (X := X0) (Y := X0) (H0Aut p.1 p.2) j).toEquiv (fun y => (b y - a y) * h (r y))
    _ = 8 * ∑ y : (lineIter X0 j).1, (b y - a y) * h (r y) := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        norm_num

-- Local structure extraction around e in G
private lemma extract_local_structure
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (ge : G.degree e = 4)
    (gx : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (gn : ∀ x, G.Adj e x → G.degree x = 3)
    (gc : ∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) :
    ∃ (k : ℕ) (xG : Fin 4 → V) (yG : Fin 4 → Fin 2 → V),
      k ≤ 4 ∧
      Function.Injective xG ∧
      (∀ z : V, G.Adj e z ↔ ∃ i : Fin 4, xG i = z) ∧
      (∀ i b, G.Adj (xG i) (yG i b) ∧ yG i b ≠ e) ∧
      (∀ i, yG i 0 ≠ yG i 1) ∧
      (∀ i z, G.Adj (xG i) z → z ≠ e → z = yG i 0 ∨ z = yG i 1) ∧
      (∀ i, G.degree (yG i 0) = 3) ∧
      (∀ i, G.degree (yG i 1) = 3 ↔ i.val < k) ∧
      (univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card = 4 + k := by
  -- Step 1: pick y0, y1 for each neighbor x of e
  have hpair : ∀ x : V, G.Adj e x → ∃ y0 y1 : V,
      G.Adj x y0 ∧ y0 ≠ e ∧ G.degree y0 = 3 ∧
      G.Adj x y1 ∧ y1 ≠ e ∧ y0 ≠ y1 ∧
      ∀ z, G.Adj x z → z ≠ e → z = y0 ∨ z = y1 := by
    intro x hxe
    obtain ⟨y0, hxy0, hdy0⟩ := gc x hxe
    have hy0_ne : y0 ≠ e := by intro h; subst h; omega
    have hcard_er : ((G.neighborFinset x).erase e).card = 2 := by
      have he_mem : e ∈ G.neighborFinset x := (mem_neighborFinset G x e).mpr hxe.symm
      rw [card_erase_of_mem he_mem, G.card_neighborFinset_eq_degree, gn x hxe]
    have hy0_mem : y0 ∈ (G.neighborFinset x).erase e :=
      mem_erase.mpr ⟨hy0_ne, (mem_neighborFinset G x y0).mpr hxy0⟩
    have hcard_er2 : (((G.neighborFinset x).erase e).erase y0).card = 1 := by
      rw [card_erase_of_mem hy0_mem, hcard_er]
    obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hcard_er2
    have hy1_mem : y1 ∈ ((G.neighborFinset x).erase e).erase y0 := by rw [hy1_eq]; exact mem_singleton_self y1
    have hy1_ne_y0 : y1 ≠ y0 := (mem_erase.mp hy1_mem).1
    have hy1_mem' := (mem_erase.mp hy1_mem).2
    have hy1_ne_e : y1 ≠ e := (mem_erase.mp hy1_mem').1
    have hxy1 : G.Adj x y1 := (mem_neighborFinset G x y1).mp (mem_erase.mp hy1_mem').2
    refine ⟨y0, y1, hxy0, hy0_ne, hdy0, hxy1, hy1_ne_e, hy1_ne_y0.symm, ?_⟩
    intro z hxz hzne
    by_cases hzy0 : z = y0
    · exact Or.inl hzy0
    · right
      have hz_mem : z ∈ ((G.neighborFinset x).erase e).erase y0 :=
        mem_erase.mpr ⟨hzy0, mem_erase.mpr ⟨hzne, (mem_neighborFinset G x z).mpr hxz⟩⟩
      rw [hy1_eq, mem_singleton] at hz_mem
      exact hz_mem
  -- Step 2: partition G.neighborFinset e into good (both external neighbors deg 3) and bad
  let N := G.neighborFinset e
  let isGood : V → Prop := fun x => ∀ z, G.Adj x z → z ≠ e → G.degree z = 3
  let Ngood := N.filter isGood
  let Nbad := N.filter (fun x => ¬ isGood x)
  have hNcard : N.card = 4 := by rw [G.card_neighborFinset_eq_degree, ge]
  have hdisj : Disjoint Ngood Nbad := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Ngood ∪ Nbad = N := by
    ext x; simp only [Ngood, Nbad, mem_union, mem_filter]; tauto
  let k := Ngood.card
  have hk_le : k ≤ 4 := by
    have := card_le_card (filter_subset isGood N)
    rw [hNcard] at this
    exact this
  have hbad_card : Nbad.card = 4 - k := by
    have := card_union_of_disjoint hdisj
    rw [hunion, hNcard] at this
    omega
  -- Order N: first Ngood (indices < k), then Nbad (indices ≥ k)
  let eg : Fin k ≃ Ngood := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let eb : Fin (4 - k) ≃ Nbad := (Fintype.equivFinOfCardEq (by simp [hbad_card])).symm
  let xG : Fin 4 → V := fun i =>
    if h : i.val < k then (eg ⟨i.val, h⟩).1 else (eb ⟨i.val - k, by omega⟩).1
  have hxG_mem : ∀ i : Fin 4, xG i ∈ N := by
    intro i
    dsimp only [xG]
    split_ifs with h
    · exact (mem_filter.mp (eg ⟨i.val, h⟩).2).1
    · exact (mem_filter.mp (eb ⟨i.val - k, by omega⟩).2).1
  have hxG_adj : ∀ i : Fin 4, G.Adj e (xG i) := fun i => (mem_neighborFinset G e _).mp (hxG_mem i)
  have hxG_good : ∀ i : Fin 4, isGood (xG i) ↔ i.val < k := by
    intro i
    dsimp only [xG]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => (mem_filter.mp (eg ⟨i.val, h⟩).2).2⟩
    · exact ⟨fun hg => absurd hg (mem_filter.mp (eb ⟨i.val - k, by omega⟩).2).2, fun h' => absurd h' h⟩
  have hxG_inj : Function.Injective xG := by
    intro i₁ i₂ heq
    by_cases h1 : i₁.val < k
    · have h2 : i₂.val < k := by
        have hg1 : isGood (xG i₁) := (hxG_good i₁).mpr h1
        rw [heq] at hg1
        exact (hxG_good i₂).mp hg1
      dsimp only [xG] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      have hsub : eg ⟨i₁.val, h1⟩ = eg ⟨i₂.val, h2⟩ := Subtype.ext heq
      have hfin := eg.injective hsub
      exact Fin.ext (congrArg (fun x : Fin k => x.val) hfin)
    · have h2 : ¬ i₂.val < k := by
        intro h2
        have hg2 : isGood (xG i₂) := (hxG_good i₂).mpr h2
        rw [← heq] at hg2
        exact h1 ((hxG_good i₁).mp hg2)
      dsimp only [xG] at heq
      rw [dif_neg h1, dif_neg h2] at heq
      have hsub : eb ⟨i₁.val - k, by omega⟩ = eb ⟨i₂.val - k, by omega⟩ := Subtype.ext heq
      have hfin := eb.injective hsub
      have hval : i₁.val - k = i₂.val - k := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hxG_surj : ∀ z : V, G.Adj e z ↔ ∃ i : Fin 4, xG i = z := by
    intro z
    constructor
    · intro hze
      have hzN : z ∈ N := (mem_neighborFinset G e z).mpr hze
      by_cases hgz : isGood z
      · have hmem : z ∈ Ngood := mem_filter.mpr ⟨hzN, hgz⟩
        let p := eg.symm ⟨z, hmem⟩
        refine ⟨⟨p.val, lt_of_lt_of_le p.2 hk_le⟩, ?_⟩
        dsimp only [xG]
        rw [dif_pos p.2]
        have := congrArg Subtype.val (eg.apply_symm_apply ⟨z, hmem⟩)
        exact this
      · have hmem : z ∈ Nbad := mem_filter.mpr ⟨hzN, hgz⟩
        let p := eb.symm ⟨z, hmem⟩
        refine ⟨⟨k + p.val, by omega⟩, ?_⟩
        dsimp only [xG]
        rw [dif_neg (by omega)]
        have heq_idx : (⟨k + p.val - k, by omega⟩ : Fin (4 - k)) = p := Fin.ext (by simp)
        rw [heq_idx]
        exact congrArg Subtype.val (eb.apply_symm_apply ⟨z, hmem⟩)
    · rintro ⟨i, rfl⟩
      exact hxG_adj i
  -- Step 3: choose yG i 0, yG i 1 using Classical.choose on hpair
  let y0f : Fin 4 → V := fun i => Classical.choose (hpair (xG i) (hxG_adj i))
  let y1f : Fin 4 → V := fun i => Classical.choose (Classical.choose_spec (hpair (xG i) (hxG_adj i)))
  have hy_spec : ∀ i : Fin 4,
      G.Adj (xG i) (y0f i) ∧ y0f i ≠ e ∧ G.degree (y0f i) = 3 ∧
      G.Adj (xG i) (y1f i) ∧ y1f i ≠ e ∧ y0f i ≠ y1f i ∧
      ∀ z, G.Adj (xG i) z → z ≠ e → z = y0f i ∨ z = y1f i := fun i =>
    Classical.choose_spec (Classical.choose_spec (hpair (xG i) (hxG_adj i)))
  let yG : Fin 4 → Fin 2 → V := fun i b => if b = 0 then y0f i else y1f i
  have hyG_1_deg : ∀ i : Fin 4, G.degree (yG i 1) = 3 ↔ i.val < k := by
    intro i
    rw [← hxG_good i]
    have hsp := hy_spec i
    change G.degree (y1f i) = 3 ↔ ∀ z, G.Adj (xG i) z → z ≠ e → G.degree z = 3
    constructor
    · intro h3 z hxz hzne
      rcases hsp.2.2.2.2.2.2 z hxz hzne with rfl | rfl
      · exact hsp.2.2.1
      · exact h3
    · intro hg
      exact hg (y1f i) hsp.2.2.2.1 hsp.2.2.2.2.1
  -- Step 4: count degree-7 vertices in L(L(G))
  have hge_v : vdeg G e = 4 := by rw [vdeg_eq_degree]; exact ge
  have hgx_v : ∀ x, x ≠ e → vdeg G x ≤ 3 := by
    intro x hx; rw [vdeg_eq_degree]; rcases gx x hx with h | h <;> omega
  have hgn_v : ∀ x, G.Adj e x → vdeg G x = 3 := by
    intro x hx; rw [vdeg_eq_degree]; exact gn x hx
  have hdeg0_char : ∀ w : G.edgeSet,
      vdeg G.lineGraph w ≤ 5 ∧ (vdeg G.lineGraph w = 5 ↔ e ∈ w.1) := by
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp hw
      have hdeg : vdeg G.lineGraph ⟨s(u, v), hw⟩ + 2 = vdeg G u + vdeg G v :=
        lineGraph_vdeg_add_two G u v hadj
      by_cases hu : u = e
      · have hdu : vdeg G u = 4 := hu ▸ hge_v
        have hdv : vdeg G v = 3 := hgn_v v (hu ▸ hadj)
        exact ⟨by omega, ⟨fun _ => by simp [hu], fun _ => by omega⟩⟩
      · by_cases hv : v = e
        · have hdv : vdeg G v = 4 := hv ▸ hge_v
          have hdu : vdeg G u = 3 := hgn_v u (hv ▸ hadj.symm)
          exact ⟨by omega, ⟨fun _ => by simp [hv], fun _ => by omega⟩⟩
        · have hdu := hgx_v u hu
          have hdv := hgx_v v hv
          have hne : e ∉ s(u, v) := by
            simp only [Sym2.mem_iff, not_or]; exact ⟨Ne.symm hu, Ne.symm hv⟩
          exact ⟨by omega, ⟨fun h5 => by omega, fun he => absurd he hne⟩⟩
  let spoke : Fin 4 × Fin 2 → G.lineGraph.edgeSet := fun ⟨i, b⟩ =>
    ⟨s(⟨s(e, xG i), G.mem_edgeSet.mpr (hxG_adj i)⟩,
       ⟨s(xG i, yG i b), G.mem_edgeSet.mpr (by
         dsimp only [yG]; split_ifs
         · exact (hy_spec i).1
         · exact (hy_spec i).2.2.2.1)⟩), by
      refine ⟨?_, ⟨xG i, by simp, by simp⟩⟩
      intro heq
      have hval : s(e, xG i) = s(xG i, yG i b) := congrArg Subtype.val heq
      have he_mem : e ∈ s(xG i, yG i b) := hval ▸ (by simp)
      rw [Sym2.mem_iff] at he_mem
      rcases he_mem with h1 | h2
      · exact (hxG_adj i).ne h1
      · dsimp only [yG] at h2
        split_ifs at h2
        · exact (hy_spec i).2.1 h2.symm
        · exact (hy_spec i).2.2.2.2.1 h2.symm⟩
  have hdeg7_card : (univ.filter (fun w : G.lineGraph.edgeSet =>
      G.lineGraph.lineGraph.degree w = 7)).card = 4 + k := by
    let S7 := univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 0 ∨ p.1.val < k)
    have hS7_card : S7.card = 4 + k := by
      have hsplit : S7 = (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 0)) ∪
          (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 1 ∧ p.1.val < k)) := by
        ext ⟨i, b⟩
        simp only [S7, mem_union, mem_filter, mem_univ, true_and]
        fin_cases b <;> simp
      have hdisj7 : Disjoint (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 0))
          (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 1 ∧ p.1.val < k)) := by
        rw [Finset.disjoint_left]
        rintro ⟨i, b⟩ h1 h2
        have hb0 : b = 0 := (mem_filter.mp h1).2
        have hb1 : b = 1 := (mem_filter.mp h2).2.1
        rw [hb0] at hb1
        exact absurd hb1 (by decide)
      rw [hsplit, card_union_of_disjoint hdisj7]
      have hc1 : (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 0)).card = 4 := by
        have hbij : (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 0)).card = (univ : Finset (Fin 4)).card := by
          refine Finset.card_bij (fun p _ => p.1) (fun _ _ => mem_univ _) ?_ ?_
          · rintro ⟨i₁, b₁⟩ h1 ⟨i₂, b₂⟩ h2 heq
            have hb1 : b₁ = 0 := (mem_filter.mp h1).2
            have hb2 : b₂ = 0 := (mem_filter.mp h2).2
            exact Prod.ext heq (hb1.trans hb2.symm)
          · intro i _; exact ⟨(i, 0), by simp, rfl⟩
        rw [hbij, card_univ, Fintype.card_fin]
      have hc2 : (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 1 ∧ p.1.val < k)).card = k := by
        have hbij : (univ.filter (fun p : Fin 4 × Fin 2 => p.2 = 1 ∧ p.1.val < k)).card =
            (univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun p hp => ⟨p.1.val, (mem_filter.mp hp).2.2⟩) (fun _ _ => mem_univ _) ?_ ?_
          · rintro ⟨i₁, b₁⟩ h1 ⟨i₂, b₂⟩ h2 heq
            have hb1 : b₁ = 1 := (mem_filter.mp h1).2.1
            have hb2 : b₂ = 1 := (mem_filter.mp h2).2.1
            exact Prod.ext (Fin.ext (congrArg (fun x : Fin k => x.val) heq)) (hb1.trans hb2.symm)
          · intro i _
            exact ⟨(⟨i.val, lt_of_lt_of_le i.2 hk_le⟩, 1), by simp [i.2], Fin.ext rfl⟩
        rw [hbij, card_univ, Fintype.card_fin]
      rw [hc1, hc2]
    rw [← hS7_card]
    symm
    refine Finset.card_bij (fun p _ => spoke p) ?_ ?_ ?_
    · rintro ⟨i, b⟩ hp
      have hcond : b = 0 ∨ i.val < k := (mem_filter.mp hp).2
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← vdeg_eq_degree]
      have hadj_sp : G.lineGraph.Adj
          ⟨s(e, xG i), G.mem_edgeSet.mpr (hxG_adj i)⟩
          ⟨s(xG i, yG i b), G.mem_edgeSet.mpr (by
            dsimp only [yG]; split_ifs
            · exact (hy_spec i).1
            · exact (hy_spec i).2.2.2.1)⟩ := (spoke (i, b)).2
      have hdeg := lineGraph_vdeg_add_two G.lineGraph _ _ hadj_sp
      have hdeg_e : vdeg G.lineGraph ⟨s(e, xG i), G.mem_edgeSet.mpr (hxG_adj i)⟩ = 5 :=
        (hdeg0_char _).2.mpr (by simp)
      have hdeg_y : G.degree (yG i b) = 3 := by
        rcases hcond with rfl | hlt
        · dsimp only [yG]; simp [(hy_spec i).2.2.1]
        · fin_cases b
          · dsimp only [yG]; simp [(hy_spec i).2.2.1]
          · exact (hyG_1_deg i).mpr hlt
      have hdeg_s : vdeg G.lineGraph ⟨s(xG i, yG i b), G.mem_edgeSet.mpr (by
            dsimp only [yG]; split_ifs
            · exact (hy_spec i).1
            · exact (hy_spec i).2.2.2.1)⟩ = 4 := by
        have hxy : G.Adj (xG i) (yG i b) := by
          dsimp only [yG]; split_ifs
          · exact (hy_spec i).1
          · exact (hy_spec i).2.2.2.1
        have hd := lineGraph_vdeg_add_two G (xG i) (yG i b) hxy
        have hdx : vdeg G (xG i) = 3 := hgn_v (xG i) (hxG_adj i)
        have hdy : vdeg G (yG i b) = 3 := by rw [vdeg_eq_degree]; exact hdeg_y
        omega
      change vdeg G.lineGraph.lineGraph (spoke (i, b)) = 7
      dsimp only [spoke]
      omega
    · rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ heq
      have hval := congrArg Subtype.val heq
      dsimp only [spoke] at hval
      have hpair := Sym2.eq_iff.mp hval
      have hnot_e : ∀ (i : Fin 4) (b : Fin 2), e ∉ s(xG i, yG i b) := by
        intro i b hm
        rw [Sym2.mem_iff] at hm
        rcases hm with h1 | h2
        · exact (hxG_adj i).ne h1
        · dsimp only [yG] at h2
          split_ifs at h2
          · exact (hy_spec i).2.1 h2.symm
          · exact (hy_spec i).2.2.2.2.1 h2.symm
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have h1' : s(e, xG i₁) = s(e, xG i₂) := congrArg Subtype.val h1
        have hx_eq : xG i₁ = xG i₂ := by
          have hp := Sym2.eq_iff.mp h1'
          rcases hp with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exfalso; exact (hxG_adj i₁).ne h.symm
        have hi : i₁ = i₂ := hxG_inj hx_eq
        subst hi
        have h2' : s(xG i₁, yG i₁ b₁) = s(xG i₁, yG i₁ b₂) := congrArg Subtype.val h2
        have hy_eq : yG i₁ b₁ = yG i₁ b₂ := by
          have hp := Sym2.eq_iff.mp h2'
          rcases hp with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exfalso
            have hadj : G.Adj (xG i₁) (yG i₁ b₁) := by
              dsimp only [yG]; split_ifs
              · exact (hy_spec i₁).1
              · exact (hy_spec i₁).2.2.2.1
            exact hadj.ne h.symm
        have hb : b₁ = b₂ := by
          fin_cases b₁ <;> fin_cases b₂
          · rfl
          · exfalso; dsimp only [yG] at hy_eq; simp at hy_eq; exact (hy_spec i₁).2.2.2.2.2.1 hy_eq
          · exfalso; dsimp only [yG] at hy_eq; simp at hy_eq; exact (hy_spec i₁).2.2.2.2.2.1 hy_eq.symm
          · rfl
        exact Prod.ext rfl hb
      · exfalso
        have h1' : s(e, xG i₁) = s(xG i₂, yG i₂ b₂) := congrArg Subtype.val h1
        exact hnot_e i₂ b₂ (h1' ▸ (by simp))
    · rintro ⟨ew, hw⟩ hmem
      have hdeg7 : vdeg G.lineGraph.lineGraph ⟨ew, hw⟩ = 7 := by
        rw [vdeg_eq_degree]; exact (mem_filter.mp hmem).2
      induction ew using Sym2.ind with
      | _ u v =>
        have hadj : G.lineGraph.Adj u v := G.lineGraph.mem_edgeSet.mp hw
        have hdeg : vdeg G.lineGraph.lineGraph ⟨s(u, v), hw⟩ + 2 =
            vdeg G.lineGraph u + vdeg G.lineGraph v := lineGraph_vdeg_add_two G.lineGraph u v hadj
        have hdu := (hdeg0_char u).1
        have hdv := (hdeg0_char v).1
        -- One of u, v has degree 5 (contains e) and the other has degree 4 (does not contain e)
        have hor : (vdeg G.lineGraph u = 5 ∧ vdeg G.lineGraph v = 4) ∨
            (vdeg G.lineGraph v = 5 ∧ vdeg G.lineGraph u = 4) := by omega
        have hcase : ∀ (a b : G.edgeSet) (hab : G.lineGraph.Adj a b),
            vdeg G.lineGraph a = 5 → vdeg G.lineGraph b = 4 →
            ∃ p ∈ S7, spoke p = ⟨s(a, b), G.lineGraph.mem_edgeSet.mpr hab⟩ := by
          intro a b hab ha5 hb4
          have hea : e ∈ a.1 := (hdeg0_char a).2.mp ha5
          have heb : e ∉ b.1 := fun h => by have := (hdeg0_char b).2.mpr h; omega
          rcases a with ⟨ea, hae⟩
          induction ea using Sym2.ind with
          | _ a1 a2 =>
            have ha_adj : G.Adj a1 a2 := G.mem_edgeSet.mp hae
            have he_or : e = a1 ∨ e = a2 := Sym2.mem_iff.mp hea
            obtain ⟨x, hx_adj, ha_eq⟩ : ∃ x, G.Adj e x ∧ s(a1, a2) = s(e, x) := by
              rcases he_or with rfl | rfl
              · exact ⟨a2, ha_adj, rfl⟩
              · exact ⟨a1, ha_adj.symm, Sym2.eq_swap⟩
            obtain ⟨i, rfl⟩ := (hxG_surj x).mp hx_adj
            -- b shares a vertex with s(e, xG i), and e ∉ b.1, so xG i ∈ b.1
            obtain ⟨_, ⟨z, hza, hzb⟩⟩ := hab
            have hza' : z ∈ s(e, xG i) := ha_eq ▸ hza
            rw [Sym2.mem_iff] at hza'
            have hxb : xG i ∈ b.1 := by
              rcases hza' with rfl | rfl
              · exact absurd hzb heb
              · exact hzb
            rcases b with ⟨eb, hbe⟩
            induction eb using Sym2.ind with
            | _ b1 b2 =>
              have hb_adj : G.Adj b1 b2 := G.mem_edgeSet.mp hbe
              have hx_or : xG i = b1 ∨ xG i = b2 := Sym2.mem_iff.mp hxb
              obtain ⟨y, hy_adj, hb_eq⟩ : ∃ y, G.Adj (xG i) y ∧ s(b1, b2) = s(xG i, y) := by
                rcases hx_or with rfl | rfl
                · exact ⟨b2, hb_adj, rfl⟩
                · exact ⟨b1, hb_adj.symm, Sym2.eq_swap⟩
              have hyne : y ≠ e := fun h => heb (by change e ∈ s(b1, b2); rw [hb_eq, h]; simp)
              have hy_deg : G.degree y = 3 := by
                have hd := lineGraph_vdeg_add_two G b1 b2 hb_adj
                have hdy : vdeg G (xG i) + vdeg G y = 6 := by
                  have hswap : vdeg G b1 + vdeg G b2 = vdeg G (xG i) + vdeg G y := by
                    rcases hx_or with rfl | rfl
                    · have : b2 = y := by
                        have := Sym2.eq_iff.mp hb_eq
                        rcases this with ⟨_, h⟩ | ⟨_, h⟩
                        · exact h
                        · exact absurd h.symm hb_adj.ne
                      rw [this]
                    · have : b1 = y := by
                        have := Sym2.eq_iff.mp hb_eq
                        rcases this with ⟨h, _⟩ | ⟨h, _⟩
                        · exact absurd h hb_adj.ne
                        · exact h
                      rw [this, add_comm]
                  omega
                have hdx : vdeg G (xG i) = 3 := hgn_v (xG i) (hxG_adj i)
                rw [← vdeg_eq_degree]; omega
              rcases (hy_spec i).2.2.2.2.2.2 y hy_adj hyne with rfl | rfl
              · refine ⟨(i, 0), by simp [S7], ?_⟩
                apply Subtype.ext
                dsimp only [spoke, yG]
                simp only [if_true]
                congr 1
                · exact Subtype.ext ha_eq.symm
                · exact Subtype.ext hb_eq.symm
              · have hik : i.val < k := by
                  rw [← hyG_1_deg i]
                  change G.degree (y1f i) = 3
                  exact hy_deg
                refine ⟨(i, 1), by simp [S7, hik], ?_⟩
                apply Subtype.ext
                dsimp only [spoke, yG]
                simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
                congr 1
                · exact Subtype.ext ha_eq.symm
                · exact Subtype.ext hb_eq.symm
        rcases hor with ⟨hu5, hv4⟩ | ⟨hv5, hu4⟩
        · obtain ⟨p, hp, hsp⟩ := hcase u v hadj hu5 hv4
          exact ⟨p, hp, hsp⟩
        · obtain ⟨p, hp, hsp⟩ := hcase v u hadj.symm hv5 hu4
          refine ⟨p, hp, ?_⟩
          rw [hsp]
          apply Subtype.ext
          exact Sym2.eq_swap
  refine ⟨k, xG, yG, hk_le, hxG_inj, hxG_surj, ?_, ?_, ?_, ?_, hyG_1_deg, hdeg7_card⟩
  · intro i b
    dsimp only [yG]; split_ifs
    · exact ⟨(hy_spec i).1, (hy_spec i).2.1⟩
    · exact ⟨(hy_spec i).2.2.2.1, (hy_spec i).2.2.2.2.1⟩
  · intro i
    dsimp only [yG]; simp [(hy_spec i).2.2.2.2.2.1]
  · intro i z hxz hzne
    dsimp only [yG]; simp [(hy_spec i).2.2.2.2.2.2 z hxz hzne]
  · intro i
    dsimp only [yG]; simp [(hy_spec i).2.2.1]

-- Build the level-1 embedding φ₁ : lineStep X0 ↪ lineIter ⟨V, G⟩ 2 and verify gap + omitted properties
private lemma build_embedding
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (ge : G.degree e = 4)
    (gx : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (gn : ∀ x, G.Adj e x → G.degree x = 3)
    (k : ℕ) (xG : Fin 4 → V) (yG : Fin 4 → Fin 2 → V)
    (hxG_inj : Function.Injective xG)
    (hxG_surj : ∀ z : V, G.Adj e z ↔ ∃ i : Fin 4, xG i = z)
    (hyG_adj : ∀ i b, G.Adj (xG i) (yG i b) ∧ yG i b ≠ e)
    (hyG_ne : ∀ i, yG i 0 ≠ yG i 1)
    (hyG_cov : ∀ i z, G.Adj (xG i) z → z ≠ e → z = yG i 0 ∨ z = yG i 1)
    (hyG_0 : ∀ i, G.degree (yG i 0) = 3)
    (hyG_1 : ∀ i, G.degree (yG i 1) = 3 ↔ i.val < k) :
    ∃ φ₁ : InjHom (lineStep X0) (lineIter ⟨V, G⟩ 2),
      (∀ w : (lineStep X0).1,
        gap (lineIter ⟨V, G⟩ 2) 1 (φ₁.toFun w) = inherit (X := X0) (lamK k) 1 w) ∧
      (∀ z : (lineIter ⟨V, G⟩ 3).1,
        (∀ w : (lineIter (lineStep X0) 1).1, (lineMap φ₁).toFun w ≠ z) →
        2 ≤ gap (lineIter ⟨V, G⟩ 3) 2 z ∧
        ∀ u : (lineIter ⟨V, G⟩ 3).1, (lineIter ⟨V, G⟩ 3).2.Adj z u →
          1 ≤ gap (lineIter ⟨V, G⟩ 3) 2 u) := by
  have hxG_adj : ∀ i : Fin 4, G.Adj e (xG i) := fun i => (hxG_surj (xG i)).mpr ⟨i, rfl⟩
  let eV : Fin 4 → G.edgeSet := fun i => ⟨s(e, xG i), G.mem_edgeSet.mpr (hxG_adj i)⟩
  let sV : Fin 4 → Fin 2 → G.edgeSet := fun i b =>
    ⟨s(xG i, yG i b), G.mem_edgeSet.mpr (hyG_adj i b).1⟩
  have heV_mem : ∀ i, e ∈ (eV i).1 := fun i => by simp [eV]
  have hsV_not_mem : ∀ i b, e ∉ (sV i b).1 := by
    intro i b hm
    simp only [sV, Sym2.mem_iff] at hm
    rcases hm with h1 | h2
    · exact (hxG_adj i).ne h1
    · exact (hyG_adj i b).2 h2.symm
  have heV_inj : Function.Injective eV := by
    intro i₁ i₂ h
    have h' : s(e, xG i₁) = s(e, xG i₂) := congrArg Subtype.val h
    have hp := Sym2.eq_iff.mp h'
    rcases hp with ⟨_, hx⟩ | ⟨_, hx⟩
    · exact hxG_inj hx
    · exfalso; exact (hxG_adj i₁).ne hx.symm
  -- Vertex map f0 : V0 → G.edgeSet (not injective on leaves, but injective on edges!)
  let f0 : V0 → G.edgeSet := fun v =>
    match v with
    | Sum.inl i => eV i
    | Sum.inr (i, b) => sV i b
  have hf0_adj : ∀ {u v : V0}, H0.Adj u v → G.lineGraph.Adj (f0 u) (f0 v) := by
    rintro (i | ⟨i, b⟩) (j | ⟨j, c⟩) h
    · -- inl i, inl j with i ≠ j
      refine ⟨fun heq => h (heV_inj heq), ⟨e, heV_mem i, heV_mem j⟩⟩
    · -- inl i, inr (j, c) with i = j
      subst h
      refine ⟨fun heq => hsV_not_mem i c (by rw [← congrArg Subtype.val heq]; exact heV_mem i), ⟨xG i, by simp [f0, eV], by simp [f0, sV]⟩⟩
    · -- inr (i, b), inl j with i = j
      subst h
      refine ⟨fun heq => hsV_not_mem i b (by rw [congrArg Subtype.val heq]; exact heV_mem i), ⟨xG i, by simp [f0, sV], by simp [f0, eV]⟩⟩
    · exact h.elim
  let φ₁_fun : (lineStep X0).1 → (lineIter ⟨V, G⟩ 2).1 := fun w =>
    ⟨Sym2.map f0 w.1, by
      rcases w with ⟨ew, hw⟩
      induction ew using Sym2.ind with
      | _ u v => exact G.lineGraph.mem_edgeSet.mpr (hf0_adj (H0.mem_edgeSet.mp hw))⟩
  have hφ₁_inj : Function.Injective φ₁_fun := by
    rintro ⟨ew₁, hw₁⟩ ⟨ew₂, hw₂⟩ heq
    apply Subtype.ext
    have hval : Sym2.map f0 ew₁ = Sym2.map f0 ew₂ := congrArg Subtype.val heq
    induction ew₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction ew₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 : H0.Adj u₁ v₁ := H0.mem_edgeSet.mp hw₁
        have h2 : H0.Adj u₂ v₂ := H0.mem_edgeSet.mp hw₂
        have hp := Sym2.eq_iff.mp hval
        -- Helper: if f0 u = f0 v and one is inl, the other must be inl too
        have hinl_eq : ∀ (i : Fin 4) (z : V0), f0 (Sum.inl i) = f0 z → z = Sum.inl i := by
          intro i z hz
          cases z with
          | inl j => exact congrArg Sum.inl (heV_inj hz).symm
          | inr p => exfalso; exact hsV_not_mem p.1 p.2 (by rw [← congrArg Subtype.val hz]; exact heV_mem i)
        have hleaf_eq : ∀ (i : Fin 4) (b₁ b₂ : Fin 2), sV i b₁ = sV i b₂ → b₁ = b₂ := by
          intro i b₁ b₂ hs
          have hs' : s(xG i, yG i b₁) = s(xG i, yG i b₂) := congrArg Subtype.val hs
          have hsp := Sym2.eq_iff.mp hs'
          have hy : yG i b₁ = yG i b₂ := by
            rcases hsp with ⟨_, hy⟩ | ⟨_, hx⟩
            · exact hy
            · exfalso; exact (hyG_adj i b₁).1.ne hx.symm
          fin_cases b₁ <;> fin_cases b₂
          · rfl
          · exact absurd hy (hyG_ne i)
          · exact absurd hy.symm (hyG_ne i)
          · rfl
        cases u₁ with
        | inl i₁ =>
          cases v₁ with
          | inl j₁ =>
            rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hu₂ := hinl_eq i₁ u₂ ha
              have hv₂ := hinl_eq j₁ v₂ hb
              subst hu₂; subst hv₂; rfl
            · have hv₂ := hinl_eq i₁ v₂ ha
              have hu₂ := hinl_eq j₁ u₂ hb
              subst hu₂; subst hv₂; exact Sym2.eq_swap
          | inr p₁ =>
            rcases p₁ with ⟨j₁, b₁⟩
            have hij : i₁ = j₁ := h1
            subst hij
            rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hu₂ := hinl_eq i₁ u₂ ha
              subst hu₂
              cases v₂ with
              | inl j₂ => exfalso; exact hsV_not_mem i₁ b₁ (by rw [congrArg Subtype.val hb]; exact heV_mem j₂)
              | inr p₂ =>
                rcases p₂ with ⟨j₂, b₂⟩
                have hij₂ : i₁ = j₂ := h2
                subst hij₂
                have hb' := hleaf_eq i₁ b₁ b₂ hb
                rw [hb']
            · have hv₂ := hinl_eq i₁ v₂ ha
              subst hv₂
              cases u₂ with
              | inl j₂ => exfalso; exact hsV_not_mem i₁ b₁ (by rw [congrArg Subtype.val hb]; exact heV_mem j₂)
              | inr p₂ =>
                rcases p₂ with ⟨j₂, b₂⟩
                have hij₂ : j₂ = i₁ := h2
                subst hij₂
                have hb' := hleaf_eq j₂ b₁ b₂ hb
                rw [hb']; exact Sym2.eq_swap
        | inr p₁ =>
          rcases p₁ with ⟨j₁, b₁⟩
          cases v₁ with
          | inl i₁ =>
            have hij : j₁ = i₁ := h1
            subst hij
            rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hv₂ := hinl_eq j₁ v₂ hb
              subst hv₂
              cases u₂ with
              | inl j₂ => exfalso; exact hsV_not_mem j₁ b₁ (by rw [congrArg Subtype.val ha]; exact heV_mem j₂)
              | inr p₂ =>
                rcases p₂ with ⟨j₂, b₂⟩
                have hij₂ : j₂ = j₁ := h2
                subst hij₂
                have hb' := hleaf_eq j₂ b₁ b₂ ha
                rw [hb']
            · have hu₂ := hinl_eq j₁ u₂ hb
              subst hu₂
              cases v₂ with
              | inl j₂ => exfalso; exact hsV_not_mem j₁ b₁ (by rw [congrArg Subtype.val ha]; exact heV_mem j₂)
              | inr p₂ =>
                rcases p₂ with ⟨j₂, b₂⟩
                have hij₂ : j₁ = j₂ := h2
                subst hij₂
                have hb' := hleaf_eq j₁ b₁ b₂ ha
                rw [hb']; exact Sym2.eq_swap
          | inr _ => exact h1.elim
  let φ₁ : InjHom (lineStep X0) (lineIter ⟨V, G⟩ 2) := {
    toFun := φ₁_fun
    inj := hφ₁_inj
    map_adj := by
      intro w₁ w₂ ⟨hne, ⟨z, hz₁, hz₂⟩⟩
      refine ⟨fun h => hne (hφ₁_inj h), ⟨f0 z, Sym2.mem_map.mpr ⟨z, hz₁, rfl⟩, Sym2.mem_map.mpr ⟨z, hz₂, rfl⟩⟩⟩
  }
  have hge_v : vdeg G e = 4 := by rw [vdeg_eq_degree]; exact ge
  have hgn_v : ∀ x, G.Adj e x → vdeg G x = 3 := by intro x hx; rw [vdeg_eq_degree]; exact gn x hx
  have hgx_v : ∀ x, x ≠ e → vdeg G x ≤ 3 := by
    intro x hx; rw [vdeg_eq_degree]; rcases gx x hx with h | h <;> omega
  have hgap_f0 : ∀ v : V0, gap (lineIter ⟨V, G⟩ 1) 0 (f0 v) = lamK k v := by
    intro v
    cases v with
    | inl i =>
      unfold gap
      have hdeg := lineGraph_vdeg_add_two G e (xG i) (hxG_adj i)
      have hde : vdeg G e = 4 := hge_v
      have hdx : vdeg G (xG i) = 3 := hgn_v (xG i) (hxG_adj i)
      have hd5 : vdeg G.lineGraph (eV i) = 5 := by dsimp [eV]; omega
      change 2 + 3 * (2 : ℝ) ^ 0 - (vdeg G.lineGraph (eV i) : ℝ) = 0
      rw [hd5]; norm_num
    | inr p =>
      rcases p with ⟨i, b⟩
      unfold gap
      have hdeg := lineGraph_vdeg_add_two G (xG i) (yG i b) (hyG_adj i b).1
      have hdx : vdeg G (xG i) = 3 := hgn_v (xG i) (hxG_adj i)
      have hdy_cases : G.degree (yG i b) = 2 ∨ G.degree (yG i b) = 3 :=
        gx (yG i b) (hyG_adj i b).2
      have hdy_3 : G.degree (yG i b) = 3 ↔ b = 0 ∨ i.val < k := by
        fin_cases b
        · simp [hyG_0 i]
        · simp [hyG_1 i]
      dsimp only [lamK]
      by_cases hc : b = 0 ∨ i.val < k
      · rw [if_pos hc]
        have hdy : vdeg G (yG i b) = 3 := by rw [vdeg_eq_degree]; exact hdy_3.mpr hc
        have hd4 : vdeg G.lineGraph (sV i b) = 4 := by dsimp [sV]; omega
        change 2 + 3 * (2 : ℝ) ^ 0 - (vdeg G.lineGraph (sV i b) : ℝ) = 1
        rw [hd4]; norm_num
      · rw [if_neg hc]
        have hdy_ne3 : G.degree (yG i b) ≠ 3 := fun h => hc (hdy_3.mp h)
        have hdy : vdeg G (yG i b) = 2 := by
          rw [vdeg_eq_degree]; rcases hdy_cases with h | h
          · exact h
          · exact absurd h hdy_ne3
        have hd3 : vdeg G.lineGraph (sV i b) = 3 := by dsimp [sV]; omega
        change 2 + 3 * (2 : ℝ) ^ 0 - (vdeg G.lineGraph (sV i b) : ℝ) = 2
        rw [hd3]; norm_num
  -- Characterize maximizers at levels 0 and 1
  have hmax0 : ∀ w : (lineIter ⟨V, G⟩ 1).1, vdeg G.lineGraph w = 5 ↔ ∃ i : Fin 4, eV i = w := by
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp hw
      have hdeg := lineGraph_vdeg_add_two G u v hadj
      constructor
      · intro h5
        by_cases hu : u = e
        · subst hu
          obtain ⟨i, hi⟩ := (hxG_surj v).mp hadj
          exact ⟨i, Subtype.ext (by change s(u, xG i) = s(u, v); rw [hi])⟩
        · by_cases hv : v = e
          · subst hv
            obtain ⟨i, hi⟩ := (hxG_surj u).mp hadj.symm
            exact ⟨i, Subtype.ext (by change s(v, xG i) = s(u, v); rw [hi]; exact Sym2.eq_swap)⟩
          · have hdu := hgx_v u hu; have hdv := hgx_v v hv
            change vdeg G.lineGraph ⟨s(u, v), hw⟩ = 5 at h5
            omega
      · rintro ⟨i, hi⟩
        have hdi := lineGraph_vdeg_add_two G e (xG i) (hxG_adj i)
        have hdx := hgn_v (xG i) (hxG_adj i)
        rw [← hi]; dsimp [eV]; omega
  -- Every edge of L(G) containing eV i is in range φ₁
  have hinc_in_range : ∀ (i : Fin 4) (w : (lineIter ⟨V, G⟩ 2).1),
      eV i ∈ w.1 → ∃ u : (lineStep X0).1, φ₁.toFun u = w ∧ Sum.inl i ∈ u.1 := by
    intro i ⟨ew, hw⟩ hmem
    induction ew using Sym2.ind with
    | _ a b =>
      have hadj : G.lineGraph.Adj a b := G.lineGraph.mem_edgeSet.mp hw
      have hor : eV i = a ∨ eV i = b := Sym2.mem_iff.mp hmem
      obtain ⟨z, hz_adj, hab_eq⟩ : ∃ z : G.edgeSet, G.lineGraph.Adj (eV i) z ∧ s(a, b) = s(eV i, z) := by
        rcases hor with rfl | rfl
        · exact ⟨b, hadj, rfl⟩
        · exact ⟨a, hadj.symm, Sym2.eq_swap⟩
      -- z shares either e or xG i with eV i = s(e, xG i)
      obtain ⟨hz_ne, ⟨v, hve, hvz⟩⟩ := hz_adj
      have hve' : v = e ∨ v = xG i := Sym2.mem_iff.mp hve
      rcases hve' with rfl | rfl
      · -- e ∈ z.1, so z = eV j for some j ≠ i
        have hz5 : vdeg G.lineGraph z = 5 := by
          rcases z with ⟨ez, hze⟩
          induction ez using Sym2.ind with
          | _ z1 z2 =>
            have hza : G.Adj z1 z2 := G.mem_edgeSet.mp hze
            have hd := lineGraph_vdeg_add_two G z1 z2 hza
            rcases Sym2.mem_iff.mp hvz with rfl | rfl
            · have := hgn_v z2 hza; omega
            · have := hgn_v z1 hza.symm; omega
        obtain ⟨j, rfl⟩ := (hmax0 z).mp hz5
        have hji : i ≠ j := fun h => hz_ne (by rw [h])
        refine ⟨⟨s(Sum.inl i, Sum.inl j), H0.mem_edgeSet.mpr hji⟩, ?_, by simp⟩
        apply Subtype.ext
        exact hab_eq.symm
      · -- xG i ∈ z.1
        by_cases hez : e ∈ z.1
        · exfalso
          apply hz_ne
          apply Subtype.ext
          exact (Sym2.mem_and_mem_iff (hxG_adj i).ne).mp ⟨hez, hvz⟩ |>.symm
        · rcases z with ⟨ez, hze⟩
          induction ez using Sym2.ind with
          | _ z1 z2 =>
            have hza : G.Adj z1 z2 := G.mem_edgeSet.mp hze
            have hxz : xG i = z1 ∨ xG i = z2 := Sym2.mem_iff.mp hvz
            obtain ⟨y, hy_adj, hz_eq⟩ : ∃ y, G.Adj (xG i) y ∧ s(z1, z2) = s(xG i, y) := by
              rcases hxz with rfl | rfl
              · exact ⟨z2, hza, rfl⟩
              · exact ⟨z1, hza.symm, Sym2.eq_swap⟩
            have hyne : y ≠ e := fun h => hez (by change e ∈ s(z1, z2); rw [hz_eq, h]; simp)
            rcases hyG_cov i y hy_adj hyne with rfl | rfl
            · refine ⟨⟨s(Sum.inl i, Sum.inr (i, 0)), H0.mem_edgeSet.mpr rfl⟩, ?_, by simp⟩
              apply Subtype.ext
              change s(eV i, sV i 0) = s(a, b)
              rw [hab_eq]
              congr 1; apply Subtype.ext; exact hz_eq.symm
            · refine ⟨⟨s(Sum.inl i, Sum.inr (i, 1)), H0.mem_edgeSet.mpr rfl⟩, ?_, by simp⟩
              apply Subtype.ext
              change s(eV i, sV i 1) = s(a, b)
              rw [hab_eq]
              congr 1; apply Subtype.ext; exact hz_eq.symm
  refine ⟨φ₁, ?_, ?_⟩
  · haveI : Finite (lineIter ⟨V, G⟩ 1).1 := lineIter_finite ⟨V, G⟩ 1
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have h1 := gap_step (lineIter ⟨V, G⟩ 1) 0 (f0 u) (f0 v)
        (G.lineGraph.mem_edgeSet.mpr (hf0_adj (H0.mem_edgeSet.mp hw)))
      change gap (lineStep (lineIter ⟨V, G⟩ 1)) (0 + 1) ⟨s(f0 u, f0 v), _⟩ = lamK k u + lamK k v
      rw [h1, hgap_f0 u, hgap_f0 v]
  · -- Omitted vertices at level 2 (lineIter ⟨V, G⟩ 3)
    have hfin1 : Finite (lineIter ⟨V, G⟩ 1).1 := lineIter_finite ⟨V, G⟩ 1
    have hfin2 : Finite (lineIter ⟨V, G⟩ 2).1 := lineIter_finite ⟨V, G⟩ 2
    let : Fintype (lineIter ⟨V, G⟩ 1).1 := Fintype.ofFinite _
    let : Fintype (lineIter ⟨V, G⟩ 2).1 := Fintype.ofFinite _
    have hmax1_le : ∀ w : (lineIter ⟨V, G⟩ 2).1, vdeg (lineIter ⟨V, G⟩ 2).2 w ≤ 8 :=
      max_deg_bound G e hge_v hgx_v hgn_v 1
    have hmax2_le : ∀ w : (lineIter ⟨V, G⟩ 3).1, vdeg (lineIter ⟨V, G⟩ 3).2 w ≤ 14 :=
      max_deg_bound G e hge_v hgx_v hgn_v 2
    have hmax1_char : ∀ w : (lineIter ⟨V, G⟩ 2).1,
        vdeg (lineIter ⟨V, G⟩ 2).2 w = 8 → ∀ a ∈ w.1, ∃ i : Fin 4, eV i = a := by
      rintro ⟨ew, hw⟩ h8 a ha
      induction ew using Sym2.ind with
      | _ u v =>
        have hadj := G.lineGraph.mem_edgeSet.mp hw
        have hd := lineGraph_vdeg_add_two G.lineGraph u v hadj
        have hdu : vdeg G.lineGraph u ≤ 5 := max_deg_bound G e hge_v hgx_v hgn_v 0 u
        have hdv : vdeg G.lineGraph v ≤ 5 := max_deg_bound G e hge_v hgx_v hgn_v 0 v
        have h8' : vdeg G.lineGraph.lineGraph ⟨s(u, v), hw⟩ = 8 := h8
        rcases Sym2.mem_iff.mp ha with hau | hav
        · subst hau; exact (hmax0 a).mp (by omega)
        · subst hav; exact (hmax0 a).mp (by omega)
    rintro ⟨ez, hz⟩ hnot
    induction ez using Sym2.ind with
    | _ w₁ w₂ =>
      have hadj12 : (lineIter ⟨V, G⟩ 2).2.Adj w₁ w₂ := (lineIter ⟨V, G⟩ 2).2.mem_edgeSet.mp hz
      have hnot_max : vdeg (lineIter ⟨V, G⟩ 2).2 w₁ < 8 ∧ vdeg (lineIter ⟨V, G⟩ 2).2 w₂ < 8 := by
        have hle1 := hmax1_le w₁
        have hle2 := hmax1_le w₂
        have hne8 : ∀ (a b : (lineIter ⟨V, G⟩ 2).1),
            (lineIter ⟨V, G⟩ 2).2.Adj a b → s(a, b) = s(w₁, w₂) →
            vdeg (lineIter ⟨V, G⟩ 2).2 a ≠ 8 := by
          intro a b hab hseq ha8
          obtain ⟨hne_ab, ⟨c, hca, hcb⟩⟩ := hab
          obtain ⟨i, rfl⟩ := hmax1_char a ha8 c hca
          obtain ⟨u₁, hu₁, hi₁⟩ := hinc_in_range i a hca
          obtain ⟨u₂, hu₂, hi₂⟩ := hinc_in_range i b hcb
          have hu_ne : u₁ ≠ u₂ := fun h => hne_ab (by rw [← hu₁, ← hu₂, h])
          have hu_adj : (lineStep X0).2.Adj u₁ u₂ := ⟨hu_ne, ⟨Sum.inl i, hi₁, hi₂⟩⟩
          apply hnot ⟨s(u₁, u₂), (lineStep X0).2.mem_edgeSet.mpr hu_adj⟩
          apply Subtype.ext
          change s(φ₁.toFun u₁, φ₁.toFun u₂) = s(w₁, w₂)
          rw [hu₁, hu₂, hseq]
        exact ⟨by have := hne8 w₁ w₂ hadj12 rfl; omega,
               by have := hne8 w₂ w₁ hadj12.symm Sym2.eq_swap; omega⟩
      have hg1 : 1 ≤ gap (lineIter ⟨V, G⟩ 2) 1 w₁ := by
        unfold gap
        have : (vdeg (lineIter ⟨V, G⟩ 2).2 w₁ : ℝ) + 1 ≤ 8 := by exact_mod_cast hnot_max.1
        norm_num; linarith
      have hg2 : 1 ≤ gap (lineIter ⟨V, G⟩ 2) 1 w₂ := by
        unfold gap
        have : (vdeg (lineIter ⟨V, G⟩ 2).2 w₂ : ℝ) + 1 ≤ 8 := by exact_mod_cast hnot_max.2
        norm_num; linarith
      constructor
      · have hgs := gap_step (lineIter ⟨V, G⟩ 2) 1 w₁ w₂ hz
        change 2 ≤ gap (lineStep (lineIter ⟨V, G⟩ 2)) (1 + 1) ⟨s(w₁, w₂), hz⟩
        rw [hgs]
        linarith
      · rintro ⟨eu, hu⟩ hadj_zu
        induction eu using Sym2.ind with
        | _ u₁ u₂ =>
          obtain ⟨_, ⟨c, hcz, hcu⟩⟩ := hadj_zu
          have hc_lt : vdeg (lineIter ⟨V, G⟩ 2).2 c < 8 := by
            rcases Sym2.mem_iff.mp hcz with rfl | rfl
            · exact hnot_max.1
            · exact hnot_max.2
          have hadj_u := (lineIter ⟨V, G⟩ 2).2.mem_edgeSet.mp hu
          have hd_u : vdeg (lineIter ⟨V, G⟩ 3).2 ⟨s(u₁, u₂), hu⟩ + 2 =
              vdeg (lineIter ⟨V, G⟩ 2).2 u₁ + vdeg (lineIter ⟨V, G⟩ 2).2 u₂ :=
            lineGraph_vdeg_add_two (lineIter ⟨V, G⟩ 2).2 u₁ u₂ hadj_u
          have hdu1 := hmax1_le u₁
          have hdu2 := hmax1_le u₂
          have hlt14 : vdeg (lineIter ⟨V, G⟩ 3).2 ⟨s(u₁, u₂), hu⟩ + 1 ≤ 14 := by
            rcases Sym2.mem_iff.mp hcu with rfl | rfl <;> omega
          unfold gap
          have : (vdeg (lineIter ⟨V, G⟩ 3).2 ⟨s(u₁, u₂), hu⟩ : ℝ) + 1 ≤ 14 := by
            exact_mod_cast hlt14
          norm_num; linarith

-- Inductive propagation of omitted-vertex gap ≥ t + 2 and no-maximizer-neighbor
private lemma omitted_gap_propagate
    {V : Type} [Fintype V] (G : SimpleGraph V) (e : V)
    (hge : vdeg G e = 4)
    (hgx : ∀ x, x ≠ e → vdeg G x ≤ 3)
    (hgn : ∀ x, G.Adj e x → vdeg G x = 3)
    (φ₁ : InjHom (lineStep X0) (lineIter ⟨V, G⟩ 2))
    (hbase : ∀ z : (lineIter ⟨V, G⟩ 3).1,
      (∀ w : (lineIter (lineStep X0) 1).1, (lineMapIter φ₁ 1).toFun w ≠ z) →
      2 ≤ gap (lineIter ⟨V, G⟩ 3) 2 z ∧
      ∀ u : (lineIter ⟨V, G⟩ 3).1, (lineIter ⟨V, G⟩ 3).2.Adj z u →
        1 ≤ gap (lineIter ⟨V, G⟩ 3) 2 u) :
    ∀ t : ℕ, ∀ z : (lineIter (lineIter ⟨V, G⟩ 2) (t + 1)).1,
      (∀ w : (lineIter (lineStep X0) (t + 1)).1, (lineMapIter φ₁ (t + 1)).toFun w ≠ z) →
      ((t + 2 : ℕ) : ℝ) ≤ gap (lineIter (lineIter ⟨V, G⟩ 2) (t + 1)) (t + 2) z ∧
      ∀ u : (lineIter (lineIter ⟨V, G⟩ 2) (t + 1)).1,
        (lineIter (lineIter ⟨V, G⟩ 2) (t + 1)).2.Adj z u →
        1 ≤ gap (lineIter (lineIter ⟨V, G⟩ 2) (t + 1)) (t + 2) u := by
  intro t
  induction t with
  | zero =>
    intro z hz
    exact hbase z hz
  | succ t ih =>
    let Y := lineIter (lineIter ⟨V, G⟩ 2) (t + 1)
    have hfinY : Finite Y.1 := by
      have : Finite (lineIter ⟨V, G⟩ 2).1 := lineIter_finite ⟨V, G⟩ 2
      exact lineIter_finite _ (t + 1)
    have hY_le : ∀ x : Y.1, vdeg Y.2 x ≤ 2 + 3 * 2 ^ (t + 2) := by
      intro x
      have heq : Y = lineIter ⟨V, G⟩ ((t + 2) + 1) := by
        dsimp only [Y]; rw [lineIter_add]; congr 1; omega
      have hbd := max_deg_bound G e hge hgx hgn (t + 2)
      rw [← heq] at hbd
      exact hbd x
    have hY_nonneg : ∀ x : Y.1, 0 ≤ gap Y (t + 2) x := by
      intro x
      unfold gap
      have h1 : (vdeg Y.2 x : ℝ) ≤ 2 + 3 * (2 : ℝ) ^ (t + 2) := by exact_mod_cast hY_le x
      linarith
    rintro ⟨ez, hz⟩ hnot
    induction ez using Sym2.ind with
    | _ u v =>
      have hadj_uv : Y.2.Adj u v := Y.2.mem_edgeSet.mp hz
      -- At least one of u, v is not in range (lineMapIter φ₁ (t + 1))
      -- because lineMapIter φ₁ (t + 1) = lineMap (lineMapIter φ₁ t) is an INDUCED embedding!
      have hor : (∀ w, (lineMapIter φ₁ (t + 1)).toFun w ≠ u) ∨
          (∀ w, (lineMapIter φ₁ (t + 1)).toFun w ≠ v) := by
        by_contra hboth
        push_neg at hboth
        obtain ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩ := hboth
        have hw_adj : (lineIter (lineStep X0) (t + 1)).2.Adj w₁ w₂ :=
          (lineMap_adj_iff (lineMapIter φ₁ t) w₁ w₂).mp hadj_uv
        exact hnot ⟨s(w₁, w₂), (lineIter (lineStep X0) (t + 1)).2.mem_edgeSet.mpr hw_adj⟩ rfl
      have hgap_uv : ((t + 2 : ℕ) : ℝ) ≤ gap Y (t + 2) u ∧ 1 ≤ gap Y (t + 2) v ∨
          ((t + 2 : ℕ) : ℝ) ≤ gap Y (t + 2) v ∧ 1 ≤ gap Y (t + 2) u := by
        rcases hor with hu_out | hv_out
        · left
          obtain ⟨hgu, hnu⟩ := ih u hu_out
          exact ⟨hgu, hnu v hadj_uv⟩
        · right
          obtain ⟨hgv, hnv⟩ := ih v hv_out
          exact ⟨hgv, hnv u hadj_uv.symm⟩
      have hgu_pos : 1 ≤ gap Y (t + 2) u := by
        rcases hgap_uv with ⟨h1, _⟩ | ⟨_, h2⟩
        · have : (1 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (show 1 ≤ t + 2 by omega)
          linarith
        · exact h2
      have hgv_pos : 1 ≤ gap Y (t + 2) v := by
        rcases hgap_uv with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · have : (1 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (show 1 ≤ t + 2 by omega)
          linarith
      constructor
      · have hgs := gap_step Y (t + 2) u v hz
        change ((t + 1 + 2 : ℕ) : ℝ) ≤ gap (lineStep Y) ((t + 2) + 1) ⟨s(u, v), hz⟩
        rw [hgs]
        push_cast
        rcases hgap_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (push_cast at h1; linarith)
      · rintro ⟨eu, hu⟩ hadj_zu
        induction eu using Sym2.ind with
        | _ a b =>
          have hgs := gap_step Y (t + 2) a b hu
          change 1 ≤ gap (lineStep Y) ((t + 2) + 1) ⟨s(a, b), hu⟩
          rw [hgs]
          obtain ⟨_, ⟨c, hcz, hcu⟩⟩ := hadj_zu
          have hc_ge1 : 1 ≤ gap Y (t + 2) c := by
            rcases Sym2.mem_iff.mp hcz with rfl | rfl
            · exact hgu_pos
            · exact hgv_pos
          rcases Sym2.mem_iff.mp hcu with rfl | rfl
          · linarith [hY_nonneg b]
          · linarith [hY_nonneg a]

-- Gap preservation along lineMapIter φ₁
private lemma gap_comp_lineMapIter
    {V : Type} [Fintype V] (G : SimpleGraph V) (f₁ : (lineStep X0).1 → ℝ)
    (φ₁ : InjHom (lineStep X0) (lineIter ⟨V, G⟩ 2))
    (hbase : ∀ w : (lineStep X0).1, gap (lineIter ⟨V, G⟩ 2) 1 (φ₁.toFun w) = f₁ w) :
    ∀ k : ℕ, ∀ w : (lineIter (lineStep X0) k).1,
      gap (lineIter (lineIter ⟨V, G⟩ 2) k) (k + 1) ((lineMapIter φ₁ k).toFun w) =
        inherit (X := lineStep X0) f₁ k w := by
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    have hfin : Finite (lineIter (lineIter ⟨V, G⟩ 2) k).1 := by
      have : Finite (lineIter ⟨V, G⟩ 2).1 := lineIter_finite ⟨V, G⟩ 2
      exact lineIter_finite _ k
    rintro ⟨ew, hw⟩
    induction ew using Sym2.ind with
    | _ u v =>
      have hgs := gap_step (lineIter (lineIter ⟨V, G⟩ 2) k) (k + 1)
        ((lineMapIter φ₁ k).toFun u) ((lineMapIter φ₁ k).toFun v)
        ((lineIter (lineIter ⟨V, G⟩ 2) k).2.mem_edgeSet.mpr
          ((lineMapIter φ₁ k).map_adj ((lineIter (lineStep X0) k).2.mem_edgeSet.mp hw)))
      change gap (lineStep (lineIter (lineIter ⟨V, G⟩ 2) k)) ((k + 1) + 1)
          ⟨s((lineMapIter φ₁ k).toFun u, (lineMapIter φ₁ k).toFun v), _⟩ =
        inherit (X := lineStep X0) f₁ k u + inherit (X := lineStep X0) f₁ k v
      rw [hgs, ih u, ih v]

-- Relate lineIter X0 (k + 1) to lineIter (lineStep X0) k
private def lineIterShiftEquiv (X : Σ V : Type, SimpleGraph V) :
    ∀ k : ℕ, (lineIter X (k + 1)).2 ≃g (lineIter (lineStep X) k).2
  | 0 => SimpleGraph.Iso.refl
  | k + 1 => lineIso (lineIterShiftEquiv X k)

private lemma inherit_shift_equiv {X : Σ V : Type, SimpleGraph V} (f : X.1 → ℝ) :
    ∀ k : ℕ, ∀ x : (lineIter X (k + 1)).1,
      inherit (X := lineStep X) (inherit (X := X) f 1) k (lineIterShiftEquiv X k x) =
        inherit (X := X) f (k + 1) x
  | 0, _ => rfl
  | k + 1, ⟨ew, hw⟩ => by
    induction ew using Sym2.ind with
    | _ u v =>
      change inherit (X := lineStep X) (inherit (X := X) f 1) k (lineIterShiftEquiv X k u) +
          inherit (X := lineStep X) (inherit (X := X) f 1) k (lineIterShiftEquiv X k v) =
        inherit (X := X) f (k + 1) u + inherit (X := X) f (k + 1) v
      rw [inherit_shift_equiv f k u, inherit_shift_equiv f k v]

private lemma prod_pos (j : ℕ) : 0 < ∏ i ∈ range j, (1 + (2 : ℝ) ^ i / 2) := by
  apply Finset.prod_pos
  intro i _
  positivity

end GrahamH3Proof

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro V W _ _ G J _ _ e f ge gx gn gc jf jx jn jc hlt A B j hj
  obtain ⟨kG, xG, yG, hkG_le, hxG_inj, hxG_surj, hyG_adj, hyG_ne, hyG_cov, hyG_0, hyG_1, hcardG⟩ :=
    GrahamH3Proof.extract_local_structure G e ge gx gn gc
  obtain ⟨kJ, xJ, yJ, hkJ_le, hxJ_inj, hxJ_surj, hyJ_adj, hyJ_ne, hyJ_cov, hyJ_0, hyJ_1, hcardJ⟩ :=
    GrahamH3Proof.extract_local_structure J f jf jx jn jc
  have hk_lt : kJ < kG := by
    rw [hcardG, hcardJ] at hlt
    omega
  obtain ⟨φG, hφG_gap, _⟩ :=
    GrahamH3Proof.build_embedding G e ge gx gn kG xG yG hxG_inj hxG_surj hyG_adj hyG_ne hyG_cov hyG_0 hyG_1
  obtain ⟨φJ, hφJ_gap, hφJ_omit⟩ :=
    GrahamH3Proof.build_embedding J f jf jx jn kJ xJ yJ hxJ_inj hxJ_surj hyJ_adj hyJ_ne hyJ_cov hyJ_0 hyJ_1
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = t + 2 := ⟨j - 2, by omega⟩
  have hfinX : Finite (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1 :=
    GrahamH3Proof.lineIter_finite GrahamH3Proof.X0 (t + 2)
  letI : Fintype (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1 := Fintype.ofFinite _
  have hfinG : Finite (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)).1 := by
    have : Finite (GrahamH3Proof.lineIter ⟨V, G⟩ 2).1 := GrahamH3Proof.lineIter_finite ⟨V, G⟩ 2
    exact GrahamH3Proof.lineIter_finite _ (t + 1)
  letI : Fintype (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)).1 := Fintype.ofFinite _
  have hfinJ : Finite (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)).1 := by
    have : Finite (GrahamH3Proof.lineIter ⟨W, J⟩ 2).1 := GrahamH3Proof.lineIter_finite ⟨W, J⟩ 2
    exact GrahamH3Proof.lineIter_finite _ (t + 1)
  letI : Fintype (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)).1 := Fintype.ofFinite _
  -- Embedding from lineIter X0 (t + 2) to lineIter (lineIter ⟨V, G⟩ 2) (t + 1) and J
  let shift := GrahamH3Proof.lineIterShiftEquiv GrahamH3Proof.X0 (t + 1)
  let embG : (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1 →
      (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)).1 :=
    fun x => (GrahamH3Proof.lineMapIter φG (t + 1)).toFun (shift x)
  let embJ : (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1 →
      (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)).1 :=
    fun x => (GrahamH3Proof.lineMapIter φJ (t + 1)).toFun (shift x)
  have hembG_inj : Function.Injective embG :=
    (GrahamH3Proof.lineMapIter φG (t + 1)).inj.comp shift.injective
  have hembJ_inj : Function.Injective embJ :=
    (GrahamH3Proof.lineMapIter φJ (t + 1)).inj.comp shift.injective
  -- Reindex retained vertices as Fin n and omitted J-vertices as Fin m
  let en := Fintype.equivFin (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1
  let n := Fintype.card (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1
  let OmittedJ := {z : (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)).1 //
    ∀ x, embJ x ≠ z}
  let em := Fintype.equivFin OmittedJ
  let m := Fintype.card OmittedJ
  let a : Fin n → ℝ := fun i => GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kG) (t + 2) (en.symm i)
  let b : Fin n → ℝ := fun i => GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kJ) (t + 2) (en.symm i)
  let r : Fin n → ℝ := fun i => GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) (en.symm i)
  let d : Fin m → ℝ := fun i => GrahamH3Proof.gap (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)) (t + 2) (em.symm i).1
  let w : ℝ := (∏ i ∈ range (t + 2), (1 + (2 : ℝ) ^ i / 2))⁻¹
  refine ⟨n, m, a, b, r, d, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 ≤ w
    exact inv_nonneg.mpr (GrahamH3Proof.prod_pos (t + 2)).le
  · -- 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2 * r i
    intro i
    let x := en.symm i
    refine ⟨GrahamH3Proof.inherit_nonneg (fun v => (GrahamH3Proof.lam_pointwise hk_lt v).1) (t + 2) x,
      GrahamH3Proof.inherit_mono (fun v => (GrahamH3Proof.lam_pointwise hk_lt v).2.1) (t + 2) x,
      GrahamH3Proof.inherit_mono (fun v => (GrahamH3Proof.lam_pointwise hk_lt v).2.2.1) (t + 2) x, ?_⟩
    have h2 := GrahamH3Proof.inherit_mono (fun v => (GrahamH3Proof.lam_pointwise hk_lt v).2.2.2) (t + 2) x
    rw [GrahamH3Proof.inherit_const_mul] at h2
    exact h2
  · -- (t + 2 : ℝ) ≤ d i
    intro i
    have hjf_v : GrahamH3Proof.vdeg J f = 4 := by rw [GrahamH3Proof.vdeg_eq_degree]; exact jf
    have hjx_v : ∀ x, x ≠ f → GrahamH3Proof.vdeg J x ≤ 3 := by
      intro x hx; rw [GrahamH3Proof.vdeg_eq_degree]; rcases jx x hx with h | h <;> omega
    have hjn_v : ∀ x, J.Adj f x → GrahamH3Proof.vdeg J x = 3 := by
      intro x hx; rw [GrahamH3Proof.vdeg_eq_degree]; exact jn x hx
    have hprop := GrahamH3Proof.omitted_gap_propagate J f hjf_v hjx_v hjn_v φJ hφJ_omit t
    have hnot : ∀ w0 : (GrahamH3Proof.lineIter (lineStep GrahamH3Proof.X0) (t + 1)).1,
        (GrahamH3Proof.lineMapIter φJ (t + 1)).toFun w0 ≠ (em.symm i).1 := by
      intro w0
      have := (em.symm i).2 (shift.symm w0)
      simpa [embJ] using this
    exact (hprop (em.symm i).1 hnot).1
  · -- Averaging inequality
    intro h hh
    have havg := GrahamH3Proof.inherit_avg_ineq hk_lt hkG_le (t + 2) h hh
    have hlhs : (∑ i : Fin n, r i * h (r i)) =
        ∑ x : (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1,
          GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) x *
            h (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) x) :=
      Equiv.sum_comp en.symm (fun x =>
        GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) x *
          h (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) x))
    have hrhs : (∑ i : Fin n, (b i - a i) * h (r i)) =
        ∑ x : (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1,
          (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kJ) (t + 2) x -
           GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kG) (t + 2) x) *
            h (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) x) :=
      Equiv.sum_comp en.symm (fun x =>
        (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kJ) (t + 2) x -
         GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kG) (t + 2) x) *
          h (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) GrahamH3Proof.lamR (t + 2) x))
    rw [hlhs, hrhs]
    convert havg
  · -- w * ∑ i, exp(-u * a i) ≤ A (t + 2) u
    intro u _
    have hGeq : (lineStep^[t + 2 + 1]) ⟨V, G⟩ =
        GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1) := by
      rw [← GrahamH3Proof.lineIter_eq, GrahamH3Proof.lineIter_add]
      congr 1; omega
    have hA_rew : A (t + 2) u = w * ∑ z : (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)).1,
        Real.exp (-u * GrahamH3Proof.gap (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)) (t + 2) z) := by
      dsimp only [A, w]
      rw [div_eq_inv_mul]
      congr 1
      rw [hGeq]
      rw [finsum_eq_sum_of_fintype]
      rfl
    rw [hA_rew]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (GrahamH3Proof.prod_pos (t + 2)).le)
    have hsum_a : ∑ i : Fin n, Real.exp (-u * a i) =
        ∑ x : (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1,
          Real.exp (-u * GrahamH3Proof.gap (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)) (t + 2) (embG x)) := by
      rw [Equiv.sum_comp en.symm (fun x => Real.exp (-u * GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kG) (t + 2) x))]
      refine sum_congr rfl fun x _ => ?_
      congr 2
      have hg := GrahamH3Proof.gap_comp_lineMapIter G (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kG) 1) φG hφG_gap (t + 1) (shift x)
      rw [GrahamH3Proof.inherit_shift_equiv] at hg
      exact hg.symm
    rw [hsum_a]
    calc ∑ x : (GrahamH3Proof.lineIter GrahamH3Proof.X0 (t + 2)).1,
          Real.exp (-u * GrahamH3Proof.gap _ (t + 2) (embG x))
        = ∑ z ∈ univ.image embG, Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z) := by
          rw [Finset.sum_image (fun x₁ _ x₂ _ h => hembG_inj h)]
      _ ≤ ∑ z : (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨V, G⟩ 2) (t + 1)).1,
          Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z) :=
          Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le
  · -- B (t + 2) u = w * (∑ i, exp(-u * b i) + ∑ i, exp(-u * d i))
    intro u _
    have hJeq : (lineStep^[t + 2 + 1]) ⟨W, J⟩ =
        GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1) := by
      rw [← GrahamH3Proof.lineIter_eq, GrahamH3Proof.lineIter_add]
      congr 1; omega
    have hB_rew : B (t + 2) u = w * ∑ z : (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)).1,
        Real.exp (-u * GrahamH3Proof.gap (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)) (t + 2) z) := by
      dsimp only [B, w]
      rw [div_eq_inv_mul]
      congr 1
      rw [hJeq]
      rw [finsum_eq_sum_of_fintype]
      rfl
    rw [hB_rew]
    congr 1
    let imgJ := univ.image embJ
    have hsum_b : ∑ i : Fin n, Real.exp (-u * b i) =
        ∑ z ∈ imgJ, Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z) := by
      rw [Equiv.sum_comp en.symm (fun x => Real.exp (-u * GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kJ) (t + 2) x))]
      rw [Finset.sum_image (fun x₁ _ x₂ _ h => hembJ_inj h)]
      refine sum_congr rfl fun x _ => ?_
      congr 2
      have hg := GrahamH3Proof.gap_comp_lineMapIter J (GrahamH3Proof.inherit (X := GrahamH3Proof.X0) (GrahamH3Proof.lamK kJ) 1) φJ hφJ_gap (t + 1) (shift x)
      rw [GrahamH3Proof.inherit_shift_equiv] at hg
      exact hg.symm
    have hsum_d : ∑ i : Fin m, Real.exp (-u * d i) =
        ∑ z ∈ univ.filter (fun z => z ∉ imgJ), Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z) := by
      rw [Equiv.sum_comp em.symm (fun z : OmittedJ => Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z.1))]
      refine Finset.sum_bij (fun (z : OmittedJ) _ => z.1) ?_ ?_ ?_ ?_
      · intro z _
        rw [mem_filter]
        refine ⟨mem_univ _, fun hmem => ?_⟩
        obtain ⟨x, _, hx⟩ := mem_image.mp hmem
        exact z.2 x hx
      · intro z₁ _ z₂ _ h; exact Subtype.ext h
      · intro z hz
        have hnot : ∀ x, embJ x ≠ z := fun x hx =>
          (mem_filter.mp hz).2 (mem_image.mpr ⟨x, mem_univ x, hx⟩)
        exact ⟨⟨z, hnot⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsum_b, hsum_d]
    have hpart : (∑ z : (GrahamH3Proof.lineIter (GrahamH3Proof.lineIter ⟨W, J⟩ 2) (t + 1)).1,
          Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z)) =
        (∑ z ∈ univ.filter (fun z => z ∈ imgJ), Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z)) +
        ∑ z ∈ univ.filter (fun z => z ∉ imgJ), Real.exp (-u * GrahamH3Proof.gap _ (t + 2) z) :=
      (sum_filter_add_sum_filter_not univ (fun z => z ∈ imgJ) _).symm
    rw [hpart]
    congr 1
    have hfilt : univ.filter (fun z => z ∈ imgJ) = imgJ := by
      ext z; simp
    rw [hfilt]
