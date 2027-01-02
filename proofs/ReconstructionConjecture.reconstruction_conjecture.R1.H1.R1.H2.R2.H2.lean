import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2
import Mathlib

/- HKOS 2025 Sections 4-7 (Two Nonempty Flanks) -/

namespace HKOSH2

noncomputable section

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

/- ### Section 1: Kelly degree and neighbor-degree multiset reconstruction -/

lemma ncard_dirEdges_iso {X Y : Type*} {K1 : SimpleGraph X} {K2 : SimpleGraph Y}
    (f : K1 ≃g K2) :
    {p : X × X | K1.Adj p.1 p.2}.ncard = {q : Y × Y | K2.Adj q.1 q.2}.ncard := by
  let ef : X × X ≃ Y × Y := Equiv.prodCongr f.toEquiv f.toEquiv
  have himg : ef '' {p : X × X | K1.Adj p.1 p.2} = {q : Y × Y | K2.Adj q.1 q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩; exact f.map_rel_iff.mpr hp
    · intro hq; exact ⟨ef.symm q, f.symm.map_rel_iff.mpr hq, ef.apply_symm_apply q⟩
  rw [← himg, Set.ncard_image_of_injective _ ef.injective]

lemma kelly_degrees_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    ∀ v : Fin n, G.degree v = H.degree (σ v) := by
  let adjF (K : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => K.Adj p.1 p.2)
  let cardDel (K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard
  have hcardDel_eq : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v = ((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card := by
    intro K v
    let emb : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) → Fin n × Fin n :=
      fun q => (q.1.1, q.2.1)
    have hemb_inj : Function.Injective emb := by
      intro ⟨⟨a1, _⟩, ⟨b1, _⟩⟩ ⟨⟨a2, _⟩, ⟨b2, _⟩⟩ hq
      have h1 : a1 = a2 := congrArg Prod.fst hq
      have h2 : b1 = b2 := congrArg Prod.snd hq
      subst h1; subst h2; rfl
    have himg : emb '' {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) |
        (K.induce {v}ᶜ).Adj q.1 q.2} =
        (((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v) : Finset (Fin n × Fin n)) :
          Set (Fin n × Fin n)) := by
      ext p; constructor
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, adjF, Finset.mem_univ, true_and]
        exact ⟨hab, ha, hb⟩
      · intro hp
        simp only [Finset.mem_coe, Finset.mem_filter, adjF, Finset.mem_univ, true_and] at hp
        exact ⟨⟨⟨p.1, hp.2.1⟩, ⟨p.2, hp.2.2⟩⟩, hp.1, rfl⟩
    change {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard = _
    rw [← Set.ncard_image_of_injective _ hemb_inj, himg, Set.ncard_coe_finset]
  have hdeg_card : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v + 2 * K.degree v = (adjF K).card := by
    intro K v
    rw [hcardDel_eq]
    have hsplit := (Finset.card_filter_add_card_filter_not (s := adjF K)
      (p := fun p => p.1 ≠ v ∧ p.2 ≠ v)).symm
    let S1 := (adjF K).filter (fun p => p.1 = v)
    let S2 := (adjF K).filter (fun p => p.2 = v)
    have hunion : (adjF K).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v)) = S1 ∪ S2 := by
      ext p; simp only [S1, S2, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S1, S2, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h := hp1.1; rw [hp1.2, hp2.2] at h; exact K.loopless.irrefl v h
    have hS1 : S1.card = K.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; simp only [S1, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_neighborFinset]; exact hp.2 ▸ hp.1
      · intro p1 hp1 p2 hp2 h; simp only [S1, Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
        exact ⟨(v, u), by simp [S1, adjF, hu], rfl⟩
    have hS2 : S2.card = K.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [S2, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [SimpleGraph.mem_neighborFinset]; exact (hp.2 ▸ hp.1).symm
      · intro p1 hp1 p2 hp2 h; simp only [S2, Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
        exact ⟨(u, v), by simp [S2, adjF, hu.symm], rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2] at hsplit
    omega
  have hsum_deg : ∀ (K : SimpleGraph (Fin n)), ∑ v : Fin n, K.degree v = (adjF K).card := by
    intro K
    have h1 : ∀ v : Fin n, K.degree v = ((adjF K).filter (fun p => p.1 = v)).card := by
      intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ => (v, u)) ?_ ?_ ?_
      · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu; simp [adjF, hu]
      · intro _ _ _ _ h; exact congrArg Prod.snd h
      · intro p hp; simp only [adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.2, (SimpleGraph.mem_neighborFinset K v p.2).mpr (hp.2 ▸ hp.1), Prod.ext hp.2.symm rfl⟩
    simp_rw [h1]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := adjF K) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hsum_del : ∀ (K : SimpleGraph (Fin n)),
      ∑ v : Fin n, cardDel K v = (n - 2) * (adjF K).card := by
    intro K
    have htot : ∑ v : Fin n, (cardDel K v + 2 * K.degree v) = n * (adjF K).card := by
      simp_rw [hdeg_card K, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg] at htot
    have hmul : (n - 2) * (adjF K).card + 2 * (adjF K).card = n * (adjF K).card := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hcard_eq : ∀ v : Fin n, cardDel G v = cardDel H (σ v) := fun v => by
    rcases cards v with ⟨f⟩; exact ncard_dirEdges_iso f
  have hsum_eq : ∑ v : Fin n, cardDel G v = ∑ w : Fin n, cardDel H w := by
    calc ∑ v : Fin n, cardDel G v = ∑ v : Fin n, cardDel H (σ v) :=
          Finset.sum_congr rfl fun v _ => hcard_eq v
      _ = ∑ w : Fin n, cardDel H w := Equiv.sum_comp σ (cardDel H)
  rw [hsum_del G, hsum_del H] at hsum_eq
  have hE_eq : (adjF G).card = (adjF H).card := Nat.eq_of_mul_eq_mul_left (by omega) hsum_eq
  intro v; have := hdeg_card G v; have := hdeg_card H (σ v); have := hcard_eq v; omega

lemma degree_induce_compl {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n) (x : ({v}ᶜ : Set (Fin n)))
    [inst1 : Fintype ((K.induce ({v}ᶜ : Set (Fin n))).neighborSet x)]
    [inst2 : Fintype (K.neighborSet x.1)] :
    @SimpleGraph.degree _ (K.induce ({v}ᶜ : Set (Fin n))) x inst1 =
      if K.Adj v x.1 then @SimpleGraph.degree _ K x.1 inst2 - 1 else @SimpleGraph.degree _ K x.1 inst2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : ((K.induce ({v}ᶜ : Set (Fin n))).neighborFinset x).card =
      ((K.neighborFinset x.1).erase v).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset K x.1 y.1).mpr hy⟩
    · intro y1 _ y2 _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huv, hxu⟩ := Finset.mem_erase.mp hu
      rw [SimpleGraph.mem_neighborFinset] at hxu
      exact ⟨⟨u, huv⟩, (SimpleGraph.mem_neighborFinset _ x ⟨u, huv⟩).mpr hxu, rfl⟩
  rw [hbij]
  split_ifs with hadj
  · exact Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset K x.1 v).mpr hadj.symm)
  · rw [Finset.erase_eq_of_notMem (by rw [SimpleGraph.mem_neighborFinset]; exact fun h => hadj h.symm)]

lemma kelly_nbhd_deg_count_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (v : Fin n) (d : ℕ) :
    ((G.neighborFinset v).filter (fun u => G.degree u = d)).card =
      ((H.neighborFinset (σ v)).filter (fun w => H.degree w = d)).card := by
  have hdeg := kelly_degrees_eq hn G H σ cards
  have hcnt_all : ∀ k : ℕ,
      (Finset.univ.filter (fun u : Fin n => G.degree u = k)).card =
      (Finset.univ.filter (fun w : Fin n => H.degree w = k)).card := by
    intro k
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (hdeg u).symm.trans hu
    · intro u1 _ u2 _ h; exact σ.injective h
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hdeg (σ.symm w); rw [σ.apply_symm_apply] at this; exact this.trans hw
  have hcnt_del : ∀ k : ℕ,
      (Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) =>
        (G.induce ({v}ᶜ : Set (Fin n))).degree x = k)).card =
      (Finset.univ.filter (fun y : ({σ v}ᶜ : Set (Fin n)) =>
        (H.induce ({σ v}ᶜ : Set (Fin n))).degree y = k)).card := by
    intro k
    rcases cards v with ⟨f⟩
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [f.degree_eq x]; exact hx
    · intro x1 _ x2 _ h; exact f.injective h
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← f.degree_eq (f.symm y), f.apply_symm_apply]; exact hy
  have hrel : ∀ (K : SimpleGraph (Fin n)) (u0 : Fin n) (k : ℕ),
      (Finset.univ.filter (fun x : ({u0}ᶜ : Set (Fin n)) =>
        (K.induce ({u0}ᶜ : Set (Fin n))).degree x = k)).card +
      ((K.neighborFinset u0).filter (fun u => K.degree u = k)).card +
      (if K.degree u0 = k then 1 else 0) =
      (Finset.univ.filter (fun u : Fin n => K.degree u = k)).card +
      ((K.neighborFinset u0).filter (fun u => K.degree u = k + 1)).card := by
    intro K u0 k
    let A := Finset.univ.filter (fun u : Fin n => u ≠ u0 ∧ ¬ K.Adj u0 u ∧ K.degree u = k)
    let B := (K.neighborFinset u0).filter (fun u => K.degree u = k + 1)
    let C := (K.neighborFinset u0).filter (fun u => K.degree u = k)
    let D := Finset.univ.filter (fun u : Fin n => u = u0 ∧ K.degree u = k)
    have hdel : (Finset.univ.filter (fun x : ({u0}ᶜ : Set (Fin n)) =>
        (K.induce ({u0}ᶜ : Set (Fin n))).degree x = k)).card = (A ∪ B).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [degree_induce_compl] at hx
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset]
        split_ifs at hx with hadj
        · right
          have hpos : 0 < K.degree x.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u0, (SimpleGraph.mem_neighborFinset K x.1 u0).mpr hadj.symm⟩
          exact ⟨hadj, by omega⟩
        · left; exact ⟨x.2, hadj, hx⟩
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro u hu
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at hu
        rcases hu with ⟨hne, hna, hdk⟩ | ⟨hadj, hdk⟩
        · refine ⟨⟨u, hne⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [degree_induce_compl, if_neg hna]; exact hdk
        · refine ⟨⟨u, (K.ne_of_adj hadj).symm⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hdk' : K.degree u = k + 1 := hdk
          rw [degree_induce_compl, if_pos hadj]; change K.degree u - 1 = k; omega
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u huA huB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at huA huB
      exact huA.2.1 huB.1
    have hall : Finset.univ.filter (fun u : Fin n => K.degree u = k) = A ∪ C ∪ D := by
      ext u
      simp only [A, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      by_cases hu0 : u = u0
      · subst hu0; simp
      · by_cases hadj : K.Adj u0 u <;> simp [hu0, hadj]
    have hdisjAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro u huA huC
      simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at huA huC
      exact huA.2.1 huC.1
    have hdisjACD : Disjoint (A ∪ C) D := by
      rw [Finset.disjoint_left]; intro u huAC huD
      simp only [A, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at huAC huD
      rcases huAC with ⟨hne, _, _⟩ | ⟨hadj, _⟩
      · exact hne huD.1
      · rw [huD.1] at hadj; exact K.loopless.irrefl u0 hadj
    have hD : D.card = if K.degree u0 = k then 1 else 0 := by
      split_ifs with h
      · have : D = {u0} := by
          ext u; simp only [D, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
          constructor
          · exact And.left
          · rintro rfl; exact ⟨rfl, h⟩
        rw [this, Finset.card_singleton]
      · have : D = ∅ := by
          ext u; simp only [D, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, true_and,
            iff_false, not_and]
          rintro rfl; exact h
        rw [this, Finset.card_empty]
    rw [hdel, Finset.card_union_of_disjoint hdisjAB, hall, Finset.card_union_of_disjoint hdisjACD,
      Finset.card_union_of_disjoint hdisjAC, hD]
    change A.card + B.card + C.card + (if K.degree u0 = k then 1 else 0) =
      A.card + C.card + (if K.degree u0 = k then 1 else 0) + B.card
    omega
  -- Downward induction from n to d
  have hdown : ∀ m : ℕ, ∀ k : ℕ, n - m ≤ k →
      ((G.neighborFinset v).filter (fun u => G.degree u = k)).card =
      ((H.neighborFinset (σ v)).filter (fun w => H.degree w = k)).card := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hG0 : ((G.neighborFinset v).filter (fun u => G.degree u = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hdu
        have hlt : G.degree u < n := by
          have := G.degree_lt_card_verts u; simpa using this
        omega
      have hH0 : ((H.neighborFinset (σ v)).filter (fun w => H.degree w = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ hdw
        have hlt : H.degree w < n := by
          have := H.degree_lt_card_verts w; simpa using this
        omega
      rw [hG0, hH0]
    | succ m ih =>
      intro k hk
      have hnext := ih (k + 1) (by omega)
      have hG := hrel G v k
      have hH := hrel H (σ v) k
      have hd1 := hcnt_del k
      have hd2 := hcnt_all k
      have hdv := hdeg v
      rw [hdv] at hG
      omega
  exact hdown n d (by omega)


/- ### Section 4: Polymorphic HKOS Structural Theory (Vmax, Sides, Coating, Span, Bulk, Flanks) -/

section PolyHKOS

variable {V : Type*} [Fintype V] [DecidableEq V]

structure PIntervalRep (G : SimpleGraph V) where
  l : V → ℝ
  r : V → ℝ
  hlr : ∀ v, l v ≤ r v
  hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l x ≤ r y ∧ l y ≤ r x

def PIntervalRep.induce {G : SimpleGraph V} (I : PIntervalRep G) (S : Set V) :
    PIntervalRep (G.induce S) where
  l x := I.l x.1
  r x := I.r x.1
  hlr x := I.hlr x.1
  hadj x y := by
    change G.Adj x.1 y.1 ↔ x ≠ y ∧ I.l x.1 ≤ I.r y.1 ∧ I.l y.1 ≤ I.r x.1
    simp only [I.hadj, ne_eq, Subtype.ext_iff]

def pClosedNbhd (G : SimpleGraph V) (v : V) : Finset V :=
  insert v (G.neighborFinset v)

def pClosedNbhdSet (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S.biUnion (pClosedNbhd G)

lemma mem_pClosedNbhd (G : SimpleGraph V) (v x : V) :
    x ∈ pClosedNbhd G v ↔ x = v ∨ G.Adj v x := by
  simp [pClosedNbhd, SimpleGraph.mem_neighborFinset]

lemma mem_pClosedNbhd_overlap {G : SimpleGraph V} (I : PIntervalRep G) (v x : V) :
    x ∈ pClosedNbhd G v ↔ I.l v ≤ I.r x ∧ I.l x ≤ I.r v := by
  rw [mem_pClosedNbhd]
  by_cases h : x = v
  · subst h; simp [I.hlr]
  · rw [I.hadj v x]
    exact ⟨fun h1 => h1.elim (fun heq => (h heq).elim) (fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩),
           fun ⟨h2, h3⟩ => Or.inr ⟨Ne.symm h, h2, h3⟩⟩

lemma mem_pClosedNbhdSet (G : SimpleGraph V) (S : Finset V) (x : V) :
    x ∈ pClosedNbhdSet G S ↔ ∃ s ∈ S, x = s ∨ G.Adj s x := by
  simp [pClosedNbhdSet, mem_pClosedNbhd]

def PIsTidy {G : SimpleGraph V} (I : PIntervalRep G) : Prop :=
  ∀ (v : V) (M : Finset V), M.Nonempty →
    pClosedNbhd G v ⊆ pClosedNbhdSet G M →
    (∃ m ∈ M, I.l m ≤ I.l v) ∧ (∃ m ∈ M, I.r v ≤ I.r m)

lemma pExists_tidy {G : SimpleGraph V} (I0 : PIntervalRep G) :
    ∃ I : PIntervalRep G, PIsTidy I := by
  let ep (I : PIntervalRep G) : Finset ℝ := Finset.univ.image I.l ∪ Finset.univ.image I.r
  suffices h : ∀ k : ℕ, ∀ I : PIntervalRep G, (ep I).card ≤ k → ∃ I' : PIntervalRep G, PIsTidy I' by
    exact h (ep I0).card I0 le_rfl
  intro k
  induction k with
  | zero =>
    intro I h0
    refine ⟨I, fun v M hM _ => ?_⟩
    exfalso
    have : I.l v ∈ ep I := Finset.mem_union_left _ (Finset.mem_image_of_mem I.l (Finset.mem_univ v))
    have hpos : 0 < (ep I).card := Finset.card_pos.mpr ⟨I.l v, this⟩
    omega
  | succ k ih =>
    intro I hk
    by_cases htidy : PIsTidy I
    · exact ⟨I, htidy⟩
    · simp only [PIsTidy] at htidy
      push Not at htidy
      obtain ⟨v, M, hM, hsub, hbad⟩ := htidy
      by_cases hleft : ¬ (∃ m ∈ M, I.l m ≤ I.l v)
      · push Not at hleft
        obtain ⟨m0, hm0M, hm0_min⟩ := Finset.exists_min_image M I.l hM
        let L := I.l m0
        have hvL : I.l v < L := hleft m0 hm0M
        have hno_r : ∀ u : V, ¬ (I.l v ≤ I.r u ∧ I.r u < L) := by
          intro u ⟨h1, h2⟩
          have hvM : v ∈ pClosedNbhdSet G M := hsub ((mem_pClosedNbhd G v v).mpr (Or.inl rfl))
          rw [mem_pClosedNbhdSet] at hvM
          obtain ⟨m1, hm1M, hm1v⟩ := hvM
          have hLrv : L ≤ I.r v := by
            have hLm1 : L ≤ I.l m1 := hm0_min m1 hm1M
            have hm1rv : I.l m1 ≤ I.r v := ((mem_pClosedNbhd_overlap I m1 v).mp
              ((mem_pClosedNbhd G m1 v).mpr hm1v)).1
            linarith
          have huM : u ∈ pClosedNbhdSet G M := by
            apply hsub
            rw [mem_pClosedNbhd_overlap I v u]
            exact ⟨h1, by linarith [I.hlr u]⟩
          rw [mem_pClosedNbhdSet] at huM
          obtain ⟨m2, hm2M, hm2u⟩ := huM
          have hLm2 : L ≤ I.l m2 := hm0_min m2 hm2M
          have hm2ru : I.l m2 ≤ I.r u := ((mem_pClosedNbhd_overlap I m2 u).mp
            ((mem_pClosedNbhd G m2 u).mpr hm2u)).1
          linarith
        let l' : V → ℝ := fun w => if I.l w = I.l v then L else I.l w
        have hlr' : ∀ w, l' w ≤ I.r w := by
          intro w; dsimp only [l']; split_ifs with hw
          · by_contra hlt; push Not at hlt; exact hno_r w ⟨by rw [← hw]; exact I.hlr w, hlt⟩
          · exact I.hlr w
        have hadj' : ∀ x y, G.Adj x y ↔ x ≠ y ∧ l' x ≤ I.r y ∧ l' y ≤ I.r x := by
          intro x y; rw [I.hadj x y]; constructor
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [l']; split_ifs with hx
              · by_contra hlt; push Not at hlt; exact hno_r y ⟨hx ▸ h1, hlt⟩
              · exact h1
            · dsimp only [l']; split_ifs with hy
              · by_contra hlt; push Not at hlt; exact hno_r x ⟨hy ▸ h2, hlt⟩
              · exact h2
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [l'] at h1
              split_ifs at h1 with hx
              · linarith
              · exact h1
            · dsimp only [l'] at h2
              split_ifs at h2 with hy
              · linarith
              · exact h2
        let I' : PIntervalRep G := ⟨l', I.r, hlr', hadj'⟩
        have hsub_ep : ep I' ⊆ (ep I).erase (I.l v) := by
          intro t ht; refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hteq; subst hteq
            simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · dsimp only [I', l'] at hw
              split_ifs at hw with h
              · linarith
              · exact h hw
            · exact hno_r w ⟨hw.symm.le, by rw [hw]; exact hvL⟩
          · simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · dsimp only [I', l'] at hw; split_ifs at hw with h
              · left; exact ⟨m0, hw⟩
              · left; exact ⟨w, hw⟩
            · right; exact ⟨w, hw⟩
        have hlt_ep : (ep I').card ≤ k := by
          have hmem : I.l v ∈ ep I := Finset.mem_union_left _ (Finset.mem_image_of_mem I.l (Finset.mem_univ v))
          have hle := Finset.card_le_card hsub_ep
          rw [Finset.card_erase_of_mem hmem] at hle; omega
        exact ih I' hlt_ep
      · push Not at hleft
        have hright : ∀ m ∈ M, I.r m < I.r v := hbad hleft
        obtain ⟨m0, hm0M, hm0_max⟩ := Finset.exists_max_image M I.r hM
        let R := I.r m0
        have hvR : R < I.r v := hright m0 hm0M
        have hno_l : ∀ u : V, ¬ (R < I.l u ∧ I.l u ≤ I.r v) := by
          intro u ⟨h1, h2⟩
          have hvM : v ∈ pClosedNbhdSet G M := hsub ((mem_pClosedNbhd G v v).mpr (Or.inl rfl))
          rw [mem_pClosedNbhdSet] at hvM
          obtain ⟨m1, hm1M, hm1v⟩ := hvM
          have hlvR : I.l v ≤ R := by
            have hm1R : I.r m1 ≤ R := hm0_max m1 hm1M
            have hlvm1 : I.l v ≤ I.r m1 := ((mem_pClosedNbhd_overlap I m1 v).mp
              ((mem_pClosedNbhd G m1 v).mpr hm1v)).2
            linarith
          have huM : u ∈ pClosedNbhdSet G M := by
            apply hsub
            rw [mem_pClosedNbhd_overlap I v u]
            exact ⟨by linarith [I.hlr u], h2⟩
          rw [mem_pClosedNbhdSet] at huM
          obtain ⟨m2, hm2M, hm2u⟩ := huM
          have hm2R : I.r m2 ≤ R := hm0_max m2 hm2M
          have hlum2 : I.l u ≤ I.r m2 := ((mem_pClosedNbhd_overlap I m2 u).mp
            ((mem_pClosedNbhd G m2 u).mpr hm2u)).2
          linarith
        let r' : V → ℝ := fun w => if I.r w = I.r v then R else I.r w
        have hlr' : ∀ w, I.l w ≤ r' w := by
          intro w; dsimp only [r']; split_ifs with hw
          · by_contra hlt; push Not at hlt; exact hno_l w ⟨hlt, by rw [← hw]; exact I.hlr w⟩
          · exact I.hlr w
        have hadj' : ∀ x y, G.Adj x y ↔ x ≠ y ∧ I.l x ≤ r' y ∧ I.l y ≤ r' x := by
          intro x y; rw [I.hadj x y]; constructor
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [r']; split_ifs with hy
              · by_contra hlt; push Not at hlt; exact hno_l x ⟨hlt, hy ▸ h1⟩
              · exact h1
            · dsimp only [r']; split_ifs with hx
              · by_contra hlt; push Not at hlt; exact hno_l y ⟨hlt, hx ▸ h2⟩
              · exact h2
          · rintro ⟨hne, h1, h2⟩; refine ⟨hne, ?_, ?_⟩
            · dsimp only [r'] at h1
              split_ifs at h1 with hy
              · linarith
              · exact h1
            · dsimp only [r'] at h2
              split_ifs at h2 with hx
              · linarith
              · exact h2
        let I' : PIntervalRep G := ⟨I.l, r', hlr', hadj'⟩
        have hsub_ep : ep I' ⊆ (ep I).erase (I.r v) := by
          intro t ht; refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hteq; subst hteq
            simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · exact hno_l w ⟨by rw [hw]; exact hvR, hw.le⟩
            · dsimp only [I', r'] at hw
              split_ifs at hw with h
              · linarith
              · exact h hw
          · simp only [ep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
            rcases ht with ⟨w, hw⟩ | ⟨w, hw⟩
            · left; exact ⟨w, hw⟩
            · dsimp only [I', r'] at hw; split_ifs at hw with h
              · right; exact ⟨m0, hw⟩
              · right; exact ⟨w, hw⟩
        have hlt_ep : (ep I').card ≤ k := by
          have hmem : I.r v ∈ ep I := Finset.mem_union_right _ (Finset.mem_image_of_mem I.r (Finset.mem_univ v))
          have hle := Finset.card_le_card hsub_ep
          rw [Finset.card_erase_of_mem hmem] at hle; omega
        exact ih I' hlt_ep

def pMaxDeg (G : SimpleGraph V) : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then
    (Finset.univ.image (fun v => G.degree v)).max' (Finset.image_nonempty.mpr h)
  else 0

omit [DecidableEq V] in
lemma degree_le_pMaxDeg (G : SimpleGraph V) (v : V) : G.degree v ≤ pMaxDeg G := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  simp only [pMaxDeg, dif_pos hne]
  exact Finset.le_max' (Finset.univ.image (fun u => G.degree u)) (G.degree v)
    (Finset.mem_image_of_mem (fun u => G.degree u) (Finset.mem_univ v))

def pVmax (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun v => G.degree v = pMaxDeg G)

omit [DecidableEq V] in
lemma pVmax_nonempty [Nonempty V] (G : SimpleGraph V) : (pVmax G).Nonempty := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hmem := Finset.max'_mem (Finset.univ.image (fun v => G.degree v)) (Finset.image_nonempty.mpr hne)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp only [pMaxDeg, dif_pos hne]; exact hv⟩⟩

omit [DecidableEq V] in
lemma mem_pVmax_iff (G : SimpleGraph V) (v : V) :
    v ∈ pVmax G ↔ ∀ u : V, G.degree u ≤ G.degree v := by
  simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u; rw [h]; exact degree_le_pMaxDeg G u
  · intro h
    have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
    have hle : G.degree v ≤ pMaxDeg G := degree_le_pMaxDeg G v
    have hge : pMaxDeg G ≤ G.degree v := by
      simp only [pMaxDeg, dif_pos hne]
      rw [Finset.max'_le_iff]
      intro d hd; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd; exact h u
    omega

/- #### Sides and Flanks relation (HKOS §4.3) -/

def pSimStep (G : SimpleGraph V) (S : Finset V) (u w : V) : Prop :=
  u ∉ pClosedNbhdSet G S ∧ w ∉ pClosedNbhdSet G S ∧
  (pClosedNbhd G u ∩ pClosedNbhd G w).Nonempty

def pSideEqv (G : SimpleGraph V) (S : Finset V) : V → V → Prop :=
  Relation.EqvGen (pSimStep G S)

lemma pClosedNbhdSet_connected_iff {G : SimpleGraph V} (I : PIntervalRep G)
    {S : Finset V} (_hS : S.Nonempty) (hSconn : (G.induce (S : Set V)).Connected) :
    ∀ x : V, x ∈ pClosedNbhdSet G S ↔
      (∃ s ∈ S, I.l s ≤ I.r x) ∧ (∃ s ∈ S, I.l x ≤ I.r s) := by
  intro x
  constructor
  · intro hx
    rw [mem_pClosedNbhdSet] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    have hov := (mem_pClosedNbhd_overlap I s x).mp ((mem_pClosedNbhd G s x).mpr hxs)
    exact ⟨⟨s, hs, hov.1⟩, ⟨s, hs, hov.2⟩⟩
  · rintro ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩
    by_contra hnot
    -- Split S into left of x (r s < l x) and right of x (r x < l s)
    have hdisj : ∀ s ∈ S, I.r s < I.l x ∨ I.r x < I.l s := by
      intro s hs
      have hna : x ∉ pClosedNbhd G s := fun h => hnot (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)
      rw [mem_pClosedNbhd_overlap I s x] at hna
      push Not at hna
      by_cases hls : I.l s ≤ I.r x
      · left; exact hna hls
      · right; linarith
    -- s1 has l s1 <= r x, so NOT (r x < l s1), hence r s1 < l x!
    have hs1L : I.r s1 < I.l x := by
      rcases hdisj s1 hs1 with h | h
      · exact h
      · linarith
    -- s2 has l x <= r s2, so NOT (r s2 < l x), hence r x < l s2!
    have hs2R : I.r x < I.l s2 := by
      rcases hdisj s2 hs2 with h | h
      · linarith
      · exact h
    obtain ⟨p⟩ := hSconn ⟨s1, hs1⟩ ⟨s2, hs2⟩
    have hwalk : ∀ (a b : (S : Set V)) (q : (G.induce (S : Set V)).Walk a b),
        I.r a.1 < I.l x → I.r b.1 < I.l x := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons u v w huv q' ih =>
        intro hu
        apply ih
        have hadj : G.Adj u.1 v.1 := huv
        have hov := (I.hadj u.1 v.1).mp hadj
        rcases hdisj v.1 v.2 with hvL | hvR
        · exact hvL
        · linarith [I.hlr x]
    have hbad := hwalk ⟨s1, hs1⟩ ⟨s2, hs2⟩ p hs1L
    linarith [I.hlr s2, I.hlr x]

lemma lem_flanks_sideEqv {G : SimpleGraph V} (I : PIntervalRep G) (hconn : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (hSconn : (G.induce (S : Set V)).Connected) :
    let L := Finset.univ.filter (fun u : V => ∀ s ∈ S, I.r u < I.l s)
    let R := Finset.univ.filter (fun w : V => ∀ s ∈ S, I.r s < I.l w)
    (∀ x, x ∉ pClosedNbhdSet G S ↔ x ∈ L ∨ x ∈ R) ∧
    (∀ u1 ∈ L, ∀ u2 ∈ L, pSideEqv G S u1 u2) ∧
    (∀ w1 ∈ R, ∀ w2 ∈ R, pSideEqv G S w1 w2) ∧
    ((∃ s ∈ S, pMaxDeg G - 1 ≤ G.degree s) →
      ∀ u ∈ L, ∀ w ∈ R, ¬ pSideEqv G S u w) := by
  intro L R
  have hpart : ∀ x, x ∉ pClosedNbhdSet G S ↔ x ∈ L ∨ x ∈ R := by
    intro x
    rw [pClosedNbhdSet_connected_iff I hS hSconn x]
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    constructor
    · intro h
      by_cases h1 : ∀ s ∈ S, I.r x < I.l s
      · left; exact h1
      · push Not at h1
        right; exact h h1
    · rintro (hL | hR) ⟨s1, hs1, h1⟩
      · linarith [hL s1 hs1]
      · exact hR
  have hL_disj_N : ∀ u ∈ L, u ∉ pClosedNbhdSet G S := fun u hu => (hpart u).mpr (Or.inl hu)
  have hR_disj_N : ∀ w ∈ R, w ∉ pClosedNbhdSet G S := fun w hw => (hpart w).mpr (Or.inr hw)
  -- Helper: left side equivalence via shortest path having at most one vertex in N[S]
  have hL_eqv : ∀ u1 ∈ L, ∀ u2 ∈ L, pSideEqv G S u1 u2 := by
    intro u1 hu1 u2 hu2
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u1 u2
    -- Pick x0 in pClosedNbhdSet G S minimizing I.l
    have hNSne : (pClosedNbhdSet G S).Nonempty := by
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, (mem_pClosedNbhdSet G S s).mpr ⟨s, hs, Or.inl rfl⟩⟩
    obtain ⟨x0, hx0NS, hx0_min⟩ := Finset.exists_min_image (pClosedNbhdSet G S) I.l hNSne
    -- Every vertex of L adjacent to any vertex of N[S] is adjacent to x0!
    have hx0_dom : ∀ u ∈ L, ∀ y ∈ pClosedNbhdSet G S, G.Adj u y → G.Adj u x0 := by
      intro u huL y hyNS huy
      have hne : u ≠ x0 := fun h => hL_disj_N u huL (h ▸ hx0NS)
      rw [I.hadj] at huy ⊢
      refine ⟨hne, ?_, ?_⟩
      · have hmin := hx0_min y hyNS
        have hx0_r : ∃ s ∈ S, I.l s ≤ I.r x0 := ((pClosedNbhdSet_connected_iff I hS hSconn x0).mp hx0NS).1
        obtain ⟨s, hs, hls⟩ := hx0_r
        have hul : I.r u < I.l s := (Finset.mem_filter.mp huL).2 s hs
        linarith [I.hlr u]
      · have hmin := hx0_min y hyNS
        linarith [huy.2.2]
    -- Show any vertex of p in R cannot occur before hitting N[S], and p visits N[S] at most once!
    -- Even cleaner: prove by strong induction on Walk.length p that if p is a shortest walk from a ∈ L to b ∈ L,
    -- then pSideEqv G S a b!
    suffices hwalk : ∀ k : ℕ, ∀ (a b : V) (q : G.Walk a b),
        a ∈ L → b ∈ L → q.length ≤ k → q.length = G.dist a b → pSideEqv G S a b by
      exact hwalk p.length u1 u2 p hu1 hu2 le_rfl hp
    intro k
    induction k with
    | zero =>
      intro a b q _ _ hle _
      have h0 : q.length = 0 := by omega
      cases q with
      | nil => exact Relation.EqvGen.refl a
      | cons _ _ => simp at h0
    | succ k ih =>
      intro a b q haL hbL hle hdist
      cases q with
      | nil => exact Relation.EqvGen.refl a
      | @cons _ v _ hav q1 =>
        have hdist1 : q1.length = G.dist v b := by
          have htri : G.dist a b ≤ G.dist a v + G.dist v b := hconn.dist_triangle
          have hv1 : G.dist a v ≤ 1 := by
            have : (SimpleGraph.Walk.cons hav .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          have hle1 : G.dist v b ≤ q1.length := SimpleGraph.dist_le q1
          simp only [SimpleGraph.Walk.length_cons] at hdist
          omega
        by_cases hvL : v ∈ L
        · have hstep : pSideEqv G S a v := Relation.EqvGen.rel a v
            ⟨hL_disj_N a haL, hL_disj_N v hvL, ⟨a, Finset.mem_inter.mpr
              ⟨(mem_pClosedNbhd G a a).mpr (Or.inl rfl), (mem_pClosedNbhd G v a).mpr (Or.inr hav.symm)⟩⟩⟩
          exact Relation.EqvGen.trans _ _ _ hstep
            (ih v b q1 hvL hbL (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist1)
        · -- v ∉ L. Since G.Adj a v and a ∈ L, v cannot be in R, so v ∈ N[S]!
          have hvNS : v ∈ pClosedNbhdSet G S := by
            by_contra hnot
            rcases (hpart v).mp hnot with hvL' | hvR
            · exact hvL hvL'
            · obtain ⟨s, hs⟩ := hS
              have ha_s := (Finset.mem_filter.mp haL).2 s hs
              have hv_s := (Finset.mem_filter.mp hvR).2 s hs
              have hov := (I.hadj a v).mp hav
              linarith [I.hlr s]
          -- Now q1 goes from v ∈ N[S] to b ∈ L!
          cases q1 with
          | nil => exact (hL_disj_N b hbL hvNS).elim
          | @cons _ w _ hvw q2 =>
            by_cases hwL : w ∈ L
            · have hstep : pSideEqv G S a w := Relation.EqvGen.rel a w
                ⟨hL_disj_N a haL, hL_disj_N w hwL, ⟨v, Finset.mem_inter.mpr
                  ⟨(mem_pClosedNbhd G a v).mpr (Or.inr hav), (mem_pClosedNbhd G w v).mpr (Or.inr hvw.symm)⟩⟩⟩
              have hdist2 : q2.length = G.dist w b := by
                have htri : G.dist v b ≤ G.dist v w + G.dist w b := hconn.dist_triangle
                have hw1 : G.dist v w ≤ 1 := by
                  have : (SimpleGraph.Walk.cons hvw .nil).length = 1 := rfl
                  rw [← this]; exact SimpleGraph.dist_le _
                have hle2 : G.dist w b ≤ q2.length := SimpleGraph.dist_le q2
                simp only [SimpleGraph.Walk.length_cons] at hdist1
                omega
              exact Relation.EqvGen.trans _ _ _ hstep
                (ih w b q2 hwL hbL (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist2)
            · -- w ∉ L! Look at the LAST vertex of q2 (from w to b ∈ L) that is NOT in L:
              -- Its successor z IS in L, and that vertex y is in N[S] (same argument: adj to z ∈ L)!
              -- Then a - x0 - z is a walk of length 2, shortening the walk from a to z (which had length ≥ 3)!
              exfalso
              have hlast : ∀ (c d : V) (r : G.Walk c d), c ∉ L → d ∈ L →
                  ∃ (y z : V) (r' : G.Walk z d), y ∈ pClosedNbhdSet G S ∧ z ∈ L ∧ G.Adj y z ∧
                    r'.length + 1 ≤ r.length := by
                intro c d r
                induction r with
                | nil => intro hc hd; exact (hc hd).elim
                | @cons u1 u2 _ hu12 r1 ihr =>
                  intro hu1 hd
                  by_cases hu2L : u2 ∈ L
                  · have hu1NS : u1 ∈ pClosedNbhdSet G S := by
                      by_contra hnot
                      rcases (hpart u1).mp hnot with h1 | h1
                      · exact hu1 h1
                      · obtain ⟨s, hs⟩ := hS
                        have := (Finset.mem_filter.mp hu2L).2 s hs
                        have := (Finset.mem_filter.mp h1).2 s hs
                        have := (I.hadj u1 u2).mp hu12
                        linarith [I.hlr s]
                    exact ⟨u1, u2, r1, hu1NS, hu2L, hu12, by simp⟩
                  · obtain ⟨y, z, r', hyNS, hzL, hyz, hrlen⟩ := ihr hu2L hd
                    exact ⟨y, z, r', hyNS, hzL, hyz, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
              obtain ⟨y, z, r', hyNS, hzL, hyz, hrlen⟩ := hlast w b q2 hwL hbL
              have hax0 : G.Adj a x0 := hx0_dom a haL v hvNS hav
              have hzx0 : G.Adj z x0 := hx0_dom z hzL y hyNS hyz.symm
              let shortWalk : G.Walk a b :=
                SimpleGraph.Walk.cons hax0 (SimpleGraph.Walk.cons hzx0.symm r')
              have hle_short : G.dist a b ≤ shortWalk.length := SimpleGraph.dist_le shortWalk
              simp only [shortWalk, SimpleGraph.Walk.length_cons] at hle_short hdist
              omega
  -- Symmetric right side equivalence by reflecting intervals (-r, -l)
  have hR_eqv : ∀ w1 ∈ R, ∀ w2 ∈ R, pSideEqv G S w1 w2 := by
    let Iref : PIntervalRep G :=
      { l := fun v => -I.r v
        r := fun v => -I.l v
        hlr := fun v => neg_le_neg (I.hlr v)
        hadj := fun x y => by
          rw [I.hadj x y]; constructor <;> rintro ⟨hne, h1, h2⟩ <;> exact ⟨hne, by linarith, by linarith⟩ }
    -- Apply exact same argument with x0 maximizing I.r in N[S]
    intro w1 hw1 w2 hw2
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w1 w2
    have hNSne : (pClosedNbhdSet G S).Nonempty := by
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, (mem_pClosedNbhdSet G S s).mpr ⟨s, hs, Or.inl rfl⟩⟩
    obtain ⟨x0, hx0NS, hx0_max⟩ := Finset.exists_max_image (pClosedNbhdSet G S) I.r hNSne
    have hx0_dom : ∀ w ∈ R, ∀ y ∈ pClosedNbhdSet G S, G.Adj w y → G.Adj w x0 := by
      intro w hwR y hyNS hwy
      have hne : w ≠ x0 := fun h => hR_disj_N w hwR (h ▸ hx0NS)
      rw [I.hadj] at hwy ⊢
      refine ⟨hne, ?_, ?_⟩
      · have hmax := hx0_max y hyNS; linarith [hwy.2.1]
      · obtain ⟨s, hs, hrs⟩ := ((pClosedNbhdSet_connected_iff I hS hSconn x0).mp hx0NS).2
        have hws := (Finset.mem_filter.mp hwR).2 s hs
        linarith [I.hlr w]
    suffices hwalk : ∀ k : ℕ, ∀ (a b : V) (q : G.Walk a b),
        a ∈ R → b ∈ R → q.length ≤ k → q.length = G.dist a b → pSideEqv G S a b by
      exact hwalk p.length w1 w2 p hw1 hw2 le_rfl hp
    intro k
    induction k with
    | zero =>
      intro a b q _ _ hle _
      have h0 : q.length = 0 := by omega
      cases q with | nil => exact Relation.EqvGen.refl a | cons _ _ => simp at h0
    | succ k ih =>
      intro a b q haR hbR hle hdist
      cases q with
      | nil => exact Relation.EqvGen.refl a
      | @cons _ v _ hav q1 =>
        have hdist1 : q1.length = G.dist v b := by
          have htri : G.dist a b ≤ G.dist a v + G.dist v b := hconn.dist_triangle
          have hv1 : G.dist a v ≤ 1 := by
            have : (SimpleGraph.Walk.cons hav .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          have hle1 : G.dist v b ≤ q1.length := SimpleGraph.dist_le q1
          simp only [SimpleGraph.Walk.length_cons] at hdist; omega
        by_cases hvR : v ∈ R
        · have hstep : pSideEqv G S a v := Relation.EqvGen.rel a v
            ⟨hR_disj_N a haR, hR_disj_N v hvR, ⟨a, Finset.mem_inter.mpr
              ⟨(mem_pClosedNbhd G a a).mpr (Or.inl rfl), (mem_pClosedNbhd G v a).mpr (Or.inr hav.symm)⟩⟩⟩
          exact Relation.EqvGen.trans _ _ _ hstep
            (ih v b q1 hvR hbR (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist1)
        · have hvNS : v ∈ pClosedNbhdSet G S := by
            by_contra hnot
            rcases (hpart v).mp hnot with hvL | hvR'
            · obtain ⟨s, hs⟩ := hS
              have := (Finset.mem_filter.mp haR).2 s hs
              have := (Finset.mem_filter.mp hvL).2 s hs
              have := (I.hadj a v).mp hav
              linarith [I.hlr s]
            · exact hvR hvR'
          cases q1 with
          | nil => exact (hR_disj_N b hbR hvNS).elim
          | @cons _ w _ hvw q2 =>
            by_cases hwR : w ∈ R
            · have hstep : pSideEqv G S a w := Relation.EqvGen.rel a w
                ⟨hR_disj_N a haR, hR_disj_N w hwR, ⟨v, Finset.mem_inter.mpr
                  ⟨(mem_pClosedNbhd G a v).mpr (Or.inr hav), (mem_pClosedNbhd G w v).mpr (Or.inr hvw.symm)⟩⟩⟩
              have hdist2 : q2.length = G.dist w b := by
                have htri : G.dist v b ≤ G.dist v w + G.dist w b := hconn.dist_triangle
                have hw1 : G.dist v w ≤ 1 := by
                  have : (SimpleGraph.Walk.cons hvw .nil).length = 1 := rfl
                  rw [← this]; exact SimpleGraph.dist_le _
                have hle2 : G.dist w b ≤ q2.length := SimpleGraph.dist_le q2
                simp only [SimpleGraph.Walk.length_cons] at hdist1; omega
              exact Relation.EqvGen.trans _ _ _ hstep
                (ih w b q2 hwR hbR (by simp only [SimpleGraph.Walk.length_cons] at hle; omega) hdist2)
            · exfalso
              have hlast : ∀ (c d : V) (r : G.Walk c d), c ∉ R → d ∈ R →
                  ∃ (y z : V) (r' : G.Walk z d), y ∈ pClosedNbhdSet G S ∧ z ∈ R ∧ G.Adj y z ∧
                    r'.length + 1 ≤ r.length := by
                intro c d r
                induction r with
                | nil => intro hc hd; exact (hc hd).elim
                | @cons u1 u2 _ hu12 r1 ihr =>
                  intro hu1 hd
                  by_cases hu2R : u2 ∈ R
                  · have hu1NS : u1 ∈ pClosedNbhdSet G S := by
                      by_contra hnot
                      rcases (hpart u1).mp hnot with h1 | h1
                      · obtain ⟨s, hs⟩ := hS
                        have := (Finset.mem_filter.mp hu2R).2 s hs
                        have := (Finset.mem_filter.mp h1).2 s hs
                        have := (I.hadj u1 u2).mp hu12
                        linarith [I.hlr s]
                      · exact hu1 h1
                    exact ⟨u1, u2, r1, hu1NS, hu2R, hu12, by simp⟩
                  · obtain ⟨y, z, r', hyNS, hzR, hyz, hrlen⟩ := ihr hu2R hd
                    exact ⟨y, z, r', hyNS, hzR, hyz, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
              obtain ⟨y, z, r', hyNS, hzR, hyz, hrlen⟩ := hlast w b q2 hwR hbR
              have hax0 : G.Adj a x0 := hx0_dom a haR v hvNS hav
              have hzx0 : G.Adj z x0 := hx0_dom z hzR y hyNS hyz.symm
              let shortWalk : G.Walk a b :=
                SimpleGraph.Walk.cons hax0 (SimpleGraph.Walk.cons hzx0.symm r')
              have hle_short : G.dist a b ≤ shortWalk.length := SimpleGraph.dist_le shortWalk
              simp only [shortWalk, SimpleGraph.Walk.length_cons] at hle_short hdist
              omega
  -- Part (ii): No cross-step between L and R when ∃ s ∈ S, maxDeg - 1 ≤ deg(s)
  refine ⟨hpart, hL_eqv, hR_eqv, ?_⟩
  rintro ⟨s, hsS, hds⟩ u huL w hwR heqv
  have hno_step : ∀ a b, pSimStep G S a b → (a ∈ L ↔ b ∈ L) := by
    have hno_cross : ∀ a ∈ L, ∀ b ∈ R, ¬ pSimStep G S a b := by
      intro a haL b hbR ⟨_, _, ⟨x, hx⟩⟩
      obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
      have hxa' := (mem_pClosedNbhd_overlap I a x).mp hxa
      have hxb' := (mem_pClosedNbhd_overlap I b x).mp hxb
      have has := (Finset.mem_filter.mp haL).2 s hsS
      have hbs := (Finset.mem_filter.mp hbR).2 s hsS
      -- I.l x <= I.r a < I.l s <= I.r s < I.l b <= I.r x!
      have hne_xs : x ≠ s := by
        intro h; subst x; linarith [I.hlr s]
      have hne_xa : x ≠ a := by
        intro h; subst x; linarith [I.hlr a, I.hlr s]
      have hne_xb : x ≠ b := by
        intro h; subst x; linarith [I.hlr b, I.hlr s]
      have hsub : insert a (insert b (insert s ((G.neighborFinset s).erase x))) ⊆ G.neighborFinset x := by
        intro t ht
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with hta | htb | hts | ⟨htx, hst⟩
        · rw [hta, I.hadj]; exact ⟨hne_xa, by linarith, by linarith [I.hlr a]⟩
        · rw [htb, I.hadj]; exact ⟨hne_xb, by linarith [I.hlr b], by linarith⟩
        · rw [hts, I.hadj]; exact ⟨hne_xs, by linarith [I.hlr s], by linarith [I.hlr s]⟩
        · have hov := (I.hadj s t).mp hst
          rw [I.hadj]; exact ⟨htx.symm, by linarith, by linarith⟩
      have hca : a ∉ insert b (insert s ((G.neighborFinset s).erase x)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; refine ⟨?_, ?_, fun _ h => ?_⟩
        · intro h; subst a; linarith [I.hlr s, I.hlr b]
        · intro h; subst a; linarith [I.hlr s]
        · have := (I.hadj s a).mp h; linarith
      have hcb : b ∉ insert s ((G.neighborFinset s).erase x) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; refine ⟨?_, fun _ h => ?_⟩
        · intro h; subst b; linarith [I.hlr s]
        · have := (I.hadj s b).mp h; linarith
      have hcs : s ∉ (G.neighborFinset s).erase x := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hca, Finset.card_insert_of_notMem hcb,
        Finset.card_insert_of_notMem hcs, SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have her : G.degree s - 1 ≤ ((G.neighborFinset s).erase x).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hxm : x ∈ G.neighborFinset s
        · rw [Finset.card_erase_of_mem hxm]
        · rw [Finset.erase_eq_of_notMem hxm]; omega
      have hmax := degree_le_pMaxDeg G x
      omega
    intro a b hstep
    have haN : a ∉ pClosedNbhdSet G S := hstep.1
    have hbN : b ∉ pClosedNbhdSet G S := hstep.2.1
    constructor
    · intro haL
      rcases (hpart b).mp hbN with hbL | hbR
      · exact hbL
      · exact (hno_cross a haL b hbR hstep).elim
    · intro hbL
      rcases (hpart a).mp haN with haL | haR
      · exact haL
      · exact (hno_cross b hbL a haR ⟨hstep.2.1, hstep.1, by rw [Finset.inter_comm]; exact hstep.2.2⟩).elim
  have hpres : ∀ a b, pSideEqv G S a b → (a ∈ L ↔ b ∈ L) := by
    intro a b h
    induction h with
    | rel x y hxy => exact hno_step x y hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hwL : w ∈ L := (hpres u w heqv).mp huL
  have hws := (Finset.mem_filter.mp hwL).2 s hsS
  have hws2 := (Finset.mem_filter.mp hwR).2 s hsS
  linarith [I.hlr w, I.hlr s]

/- #### Induced paths, Coating, Span, Bulk, Flanks (HKOS §§4.4-4.5) -/

def PIsInducedPath (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧
  (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) ∧
  (∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j → ¬ G.Adj L[i] L[j])

omit [Fintype V] [DecidableEq V] in
lemma exists_induced_path_of_reachable {G : SimpleGraph V} {u v : V} (h : G.Reachable u v) :
    ∃ L : List V, ∃ hne : L ≠ [], PIsInducedPath G L ∧ L.head hne = u ∧ L.getLast hne = v := by
  have hdist_tri : ∀ {a b c : V}, G.Reachable a b → G.Reachable b c → G.dist a c ≤ G.dist a b + G.dist b c := by
    intro a b c hab hbc
    obtain ⟨w1, hw1⟩ := hab.exists_walk_length_eq_dist
    obtain ⟨w2, hw2⟩ := hbc.exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (w1.append w2)
    rw [SimpleGraph.Walk.length_append, hw1, hw2] at hle
    exact hle
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  -- Every shortest walk has support that is an induced path!
  have hpath := p.isPath_of_length_eq_dist hp
  refine ⟨p.support, p.support_ne_nil, ⟨hpath.support_nodup, ?_, ?_⟩, p.head_support, p.getLast_support⟩
  · intro i hi
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hi' : i < p.length := by omega
    rw [← p.getVert_eq_support_getElem (by omega : i ≤ p.length),
        ← p.getVert_eq_support_getElem (by omega : i + 1 ≤ p.length)]
    exact p.adj_getVert_succ hi'
  · intro i j hi hj hij hadj
    -- Shorten the walk from i to j using edge (L[i], L[j])!
    have hlen : p.support.length = p.length + 1 := p.length_support
    have h1 : p.getVert i = p.support[i] := p.getVert_eq_support_getElem (by omega : i ≤ p.length)
    have h2 : p.getVert j = p.support[j] := p.getVert_eq_support_getElem (by omega : j ≤ p.length)
    let p1 := p.takeUntil (p.getVert i) (p.getVert_mem_support i)
    let p2 := p.dropUntil (p.getVert j) (p.getVert_mem_support j)
    -- Wait: simpler via dist triangle! dist u L[i] <= i, dist L[i] L[j] <= 1, dist L[j] v <= p.length - j!
    have hd1 : G.dist u p.support[i] ≤ i := by
      suffices ∀ (k : ℕ) (a b : V) (w : G.Walk a b), k ≤ w.length → G.dist a (w.getVert k) ≤ k by
        rw [← h1]; exact this i u v p (by omega)
      intro k; induction k with
      | zero => intro a b w _; simp
      | succ k ih =>
        intro a b w hk
        cases w with
        | nil => simp at hk
        | @cons _ x _ hax w' =>
          simp only [SimpleGraph.Walk.getVert_cons_succ]
          have hstep := ih x b w' (by simp at hk; omega)
          have htri := hdist_tri (SimpleGraph.Adj.reachable hax)
            (SimpleGraph.Walk.reachable (w'.takeUntil (w'.getVert k) (w'.getVert_mem_support k)))
          have h1' : G.dist a x ≤ 1 := by
            have : (SimpleGraph.Walk.cons hax .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          omega
    have hd2 : G.dist p.support[j] v ≤ p.length - j := by
      suffices ∀ (k : ℕ) (a b : V) (w : G.Walk a b), k ≤ w.length → G.dist (w.getVert k) b ≤ w.length - k by
        rw [← h2]; exact this j u v p (by omega)
      intro k; induction k with
      | zero => intro a b w _; simp [SimpleGraph.dist_le]
      | succ k ih =>
        intro a b w hk
        cases w with
        | nil => simp at hk
        | @cons _ x _ _ w' =>
          simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons]
          have := ih x b w' (by simp at hk; omega)
          omega
    have hd_ij : G.dist p.support[i] p.support[j] ≤ 1 := by
      have : (SimpleGraph.Walk.cons hadj .nil).length = 1 := rfl
      rw [← this]; exact SimpleGraph.dist_le _
    have hr1 : G.Reachable u p.support[i] := by
      rw [← h1]; exact (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).reachable
    have hr2 : G.Reachable p.support[i] p.support[j] := hadj.reachable
    have hr3 : G.Reachable p.support[j] v := by
      rw [← h2]; exact (p.dropUntil (p.getVert j) (p.getVert_mem_support j)).reachable
    have htri1 := hdist_tri hr1 hr2
    have htri2 := hdist_tri (hr1.trans hr2) hr3
    omega

omit [Fintype V] [DecidableEq V] in
lemma lem_induced_path_ordered {G : SimpleGraph V} (I : PIntervalRep G)
    {L : List V} (hL : PIsInducedPath G L)
    (hle : ∀ (h0 : 0 < L.length), I.r L[0] ≤ I.r L[L.length - 1]) :
    (∀ i (hi : i + 2 < L.length), I.l L[i + 1] ≤ I.r L[i] ∧ I.r L[i] < I.l L[i + 2]) ∧
    (∀ i j (hi : i < L.length) (hj : j < L.length), i + 1 < j → I.r L[i] < I.l L[j]) := by
  obtain ⟨hnodup, hadj, hno_chord⟩ := hL
  have hdisj : ∀ i (hi : i + 2 < L.length), I.r L[i] < I.l L[i + 2] ∨ I.r L[i + 2] < I.l L[i] := by
    intro i hi
    have hna := hno_chord i (i + 2) (by omega) hi (by omega)
    have hne : L[i] ≠ L[i + 2] := fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
    rw [I.hadj] at hna
    push Not at hna
    by_cases h1 : I.l L[i] ≤ I.r L[i + 2]
    · left; exact hna hne h1
    · right; linarith
  have hdir_step : ∀ i (hi : i + 3 < L.length),
      I.r L[i] < I.l L[i + 2] ↔ I.r L[i + 1] < I.l L[i + 3] := by
    intro i hi
    have ha01 := (I.hadj _ _).mp (hadj i (by omega))
    have ha12 := (I.hadj _ _).mp (hadj (i + 1) (by omega))
    have ha23 := (I.hadj _ _).mp (hadj (i + 2) hi)
    constructor
    · intro h
      rcases hdisj (i + 1) hi with h' | h'
      · exact h'
      · exfalso; linarith [ha01.2.2, ha23.2.1]
    · intro h
      rcases hdisj i (by omega) with h' | h'
      · exact h'
      · exfalso; linarith [ha01.2.1, ha23.2.2]
  have hall_same : (∀ i (hi : i + 2 < L.length), I.r L[i] < I.l L[i + 2]) ∨
                   (∀ i (hi : i + 2 < L.length), I.r L[i + 2] < I.l L[i]) := by
    by_cases h3 : 2 < L.length
    · rcases hdisj 0 h3 with h0 | h0
      · left
        intro i hi
        induction i with
        | zero => exact h0
        | succ i ih => exact (hdir_step i hi).mp (ih (by omega))
      · right
        intro i hi
        induction i with
        | zero => exact h0
        | succ i ih =>
          rcases hdisj (i + 1) hi with h' | h'
          · exfalso
            have h1 := (hdir_step i hi).mpr h'
            have h2 := ih (by omega)
            linarith [I.hlr L[i], I.hlr L[i + 2]]
          · exact h'
    · left; intro i hi; omega
  have hright : ∀ i (hi : i + 2 < L.length), I.r L[i] < I.l L[i + 2] := by
    rcases hall_same with hr | hl
    · exact hr
    · intro i hi
      -- Show hl implies ∀ a b, a + 1 < b → I.r L[b] < I.l L[a], contradicting r[0] <= r[last]!
      have hdec : ∀ d : ℕ, ∀ a (ha : a + d + 2 < L.length), I.r L[a + d + 2] < I.l L[a] := by
        intro d; induction d with
        | zero => intro a ha; exact hl a ha
        | succ d ih =>
          intro a ha
          have h1 := ih a (by omega)
          have h2 := hl (a + d + 1) (by omega)
          have ha_mid := (I.hadj _ _).mp (hadj (a + d + 1) (by omega))
          have heq1 : L[a + d + 1 + 1]'(by omega) = L[a + d + 2]'(by omega) := by congr 1
          have heq2 : L[a + d + 1 + 2]'(by omega) = L[a + (d + 1) + 2]'(by omega) := by congr 1
          rw [heq1] at ha_mid; rw [heq2] at h2
          linarith [ha_mid.2.1]
      have hbad := hdec (L.length - 3) 0 (by omega)
      have hidx : L[0 + (L.length - 3) + 2]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      rw [hidx] at hbad
      have hle0 := hle (by omega)
      linarith [I.hlr L[0]]
  have hinc : ∀ d : ℕ, ∀ a (ha : a + d + 2 < L.length), I.r L[a] < I.l L[a + d + 2] := by
    intro d; induction d with
    | zero => intro a ha; exact hright a ha
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hright (a + d + 1) (by omega)
      have ha_mid := (I.hadj _ _).mp (hadj (a + d + 1) (by omega))
      have heq1 : L[a + d + 1 + 1]'(by omega) = L[a + d + 2]'(by omega) := by congr 1
      have heq2 : L[a + d + 1 + 2]'(by omega) = L[a + (d + 1) + 2]'(by omega) := by congr 1
      rw [heq1] at ha_mid; rw [heq2] at h2
      linarith [ha_mid.2.2]
  refine ⟨fun i hi => ⟨((I.hadj _ _).mp (hadj i (by omega))).2.2, hright i hi⟩, ?_⟩
  intro i j hi hj hij
  have h := hinc (j - i - 2) i (by omega)
  have hidx : L[i + (j - i - 2) + 2]'(by omega) = L[j]'hj := by congr 1; omega
  rwa [hidx] at h

lemma lem_induced_path_maxdeg {G : SimpleGraph V} (I : PIntervalRep G)
    {L : List V} (hne : L ≠ []) (hL : PIsInducedPath G L)
    (hu : L.head hne ∈ pVmax G) (hv : L.getLast hne ∈ pVmax G)
    {w : V} (hw : w ∈ L) :
    min (I.l (L.head hne)) (I.l (L.getLast hne)) ≤ I.l w ∧
    I.r w ≤ max (I.r (L.head hne)) (I.r (L.getLast hne)) := by
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hhead : L.head hne = L[0] := List.head_eq_getElem_zero hne
  have hlast : L.getLast hne = L[L.length - 1] := List.getLast_eq_getElem hne
  rw [hhead] at hu ⊢
  rw [hlast] at hv ⊢
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨min_le_left _ _, le_max_left _ _⟩
  by_cases hkl : k = L.length - 1
  · subst hkl; exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hlen3 : 3 ≤ L.length := by omega
  -- Helper assuming I.r L[0] <= I.r L[L.length - 1]
  have hdir : ∀ (M : List V) (hM : PIsInducedPath G M) (h3 : 3 ≤ M.length)
      (hM0 : M[0] ∈ pVmax G) (hMl : M[M.length - 1] ∈ pVmax G)
      (hrr : I.r M[0] ≤ I.r M[M.length - 1])
      (j : ℕ) (hj : j < M.length) (hj0 : j ≠ 0) (hjl : j ≠ M.length - 1),
      I.l M[0] ≤ I.l M[j] ∧ I.r M[j] ≤ I.r M[M.length - 1] := by
    intro M hM h3 hM0 hMl hrr j hj hj0 hjl
    obtain ⟨hstep, hfar⟩ := lem_induced_path_ordered I hM (fun _ => hrr)
    constructor
    · by_cases hj1 : j = 1
      · subst hj1
        by_contra hlt; push Not at hlt
        -- M[1] is adj to M[0] and M[2], and l[1] < l[0] <= r[0] < l[2] <= r[1]!
        -- So N_G(M[0]) \ {M[1]} ∪ {M[0], M[2]} ⊆ N_G(M[1]) -> deg(M[1]) >= deg(M[0]) + 1!
        have h02 := hfar 0 2 (by omega) (by omega) (by omega)
        have ha01 := hM.2.1 0 (by omega)
        have ha12 := hM.2.1 1 (by omega)
        have h01 := (I.hadj _ _).mp ha01
        have h12 := (I.hadj _ _).mp ha12
        have hsub : insert M[2] (insert M[0] ((G.neighborFinset M[0]).erase M[1])) ⊆ G.neighborFinset M[1] := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
          rcases hx with rfl | rfl | ⟨hx1, h0x⟩
          · exact ha12
          · exact ha01.symm
          · have h0x' := (I.hadj _ _).mp h0x
            rw [I.hadj]
            exact ⟨hx1.symm, by linarith, by linarith [h12.2.2]⟩
        have hm2_not : M[2] ∉ insert M[0] ((G.neighborFinset M[0]).erase M[1]) := by
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          push Not
          refine ⟨fun h => by have := (List.Nodup.getElem_inj_iff hM.1).mp h; omega,
                  fun _ h => hM.2.2 0 2 (by omega) (by omega) (by omega) h⟩
        have hm0_not : M[0] ∉ (G.neighborFinset M[0]).erase M[1] := by
          simp [SimpleGraph.mem_neighborFinset]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hm2_not, Finset.card_insert_of_notMem hm0_not,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha01),
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have hpos : 1 ≤ G.degree M[0] := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨M[1], (SimpleGraph.mem_neighborFinset _ _ _).mpr ha01⟩
        have hmax := (mem_pVmax_iff G M[0]).mp hM0 M[1]
        omega
      · have := hfar 0 j (by omega) hj (by omega)
        linarith [I.hlr M[0]]
    · by_cases hjm : j = M.length - 2
      · subst hjm
        by_contra hlt; push Not at hlt
        -- M[m-2] is adj to M[m-3] and M[m-1], with r[m-3] < l[m-1] <= r[m-1] < r[m-2]!
        have hfar' := hfar (M.length - 3) (M.length - 1) (by omega) (by omega) (by omega)
        have ha1' := hM.2.1 (M.length - 3) (by omega)
        have ha2' := hM.2.1 (M.length - 2) (by omega)
        have hidx1 : M[M.length - 3 + 1]'(by omega) = M[M.length - 2]'(by omega) := by congr 1; omega
        have hidx2 : M[M.length - 2 + 1]'(by omega) = M[M.length - 1]'(by omega) := by congr 1; omega
        have ha1 : G.Adj M[M.length - 3] M[M.length - 2] := hidx1 ▸ ha1'
        have ha2 : G.Adj M[M.length - 2] M[M.length - 1] := hidx2 ▸ ha2'
        have h1' := (I.hadj _ _).mp ha1
        have h2' := (I.hadj _ _).mp ha2
        have hsub : insert M[M.length - 3] (insert M[M.length - 1]
            ((G.neighborFinset M[M.length - 1]).erase M[M.length - 2])) ⊆ G.neighborFinset M[M.length - 2] := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
          rcases hx with rfl | rfl | ⟨hx1, hmx⟩
          · exact ha1.symm
          · exact ha2
          · have hmx' := (I.hadj _ _).mp hmx
            rw [I.hadj]
            exact ⟨hx1.symm, by linarith [h1'.2.2], by linarith⟩
        have hm3_not : M[M.length - 3] ∉ insert M[M.length - 1]
            ((G.neighborFinset M[M.length - 1]).erase M[M.length - 2]) := by
          simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          push Not
          refine ⟨fun h => by have := (List.Nodup.getElem_inj_iff hM.1).mp h; omega,
                  fun _ h => hM.2.2 (M.length - 3) (M.length - 1) (by omega) (by omega) (by omega) h.symm⟩
        have hml_not : M[M.length - 1] ∉ (G.neighborFinset M[M.length - 1]).erase M[M.length - 2] := by
          simp [SimpleGraph.mem_neighborFinset]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hm3_not, Finset.card_insert_of_notMem hml_not,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.symm),
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have hpos : 1 ≤ G.degree M[M.length - 1] := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨M[M.length - 2], (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.symm⟩
        have hmax := (mem_pVmax_iff G M[M.length - 1]).mp hMl M[M.length - 2]
        omega
      · have := hfar j (M.length - 1) hj (by omega) (by omega)
        linarith [I.hlr M[M.length - 1]]
  rcases le_total (I.r L[0]) (I.r L[L.length - 1]) with hrr | hrr
  · have h := hdir L hL hlen3 hu hv hrr k hk hk0 hkl
    exact ⟨le_trans (min_le_left _ _) h.1, le_trans h.2 (le_max_right _ _)⟩
  · -- Reverse L!
    let Lr := L.reverse
    have hLr_len : Lr.length = L.length := List.length_reverse
    have hLr_get : ∀ i (hi : i < Lr.length), Lr[i] = L[L.length - 1 - i] := fun i hi =>
      List.getElem_reverse (by omega)
    have hLr : PIsInducedPath G Lr := by
      refine ⟨List.nodup_reverse.mpr hL.1, ?_, ?_⟩
      · intro i hi
        rw [hLr_get i (by omega), hLr_get (i + 1) hi]
        have := hL.2.1 (L.length - 2 - i) (by omega)
        have hidx : L[L.length - 2 - i + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by congr 1; omega
        have hidx2 : L[L.length - 2 - i]'(by omega) = L[L.length - 1 - (i + 1)]'(by omega) := by congr 1; omega
        rw [hidx, hidx2] at this
        exact this.symm
      · intro i j hi hj hij hadj
        rw [hLr_get i hi, hLr_get j hj] at hadj
        exact hL.2.2 (L.length - 1 - j) (L.length - 1 - i) (by omega) (by omega) (by omega) hadj.symm
    have hLr0 : Lr[0] = L[L.length - 1] := by rw [hLr_get 0 (by omega)]; simp
    have hLrl : Lr[Lr.length - 1] = L[0] := by
      rw [hLr_get (Lr.length - 1) (by omega)]
      have : L.length - 1 - (Lr.length - 1) = 0 := by omega
      congr 1
    have h := hdir Lr hLr (by omega) (by rw [hLr0]; exact hv) (by rw [hLrl]; exact hu)
      (by rw [hLr0, hLrl]; exact hrr) (L.length - 1 - k) (by omega) (by omega) (by omega)
    have hidxk : L[L.length - 1 - (L.length - 1 - k)]'(by omega) = L[k]'hk := by congr 1; omega
    rw [hLr0, hLrl, hLr_get (L.length - 1 - k) (by omega), hidxk] at h
    exact ⟨le_trans (min_le_right _ _) h.1, le_trans h.2 (le_max_left _ _)⟩

def pCoat (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun x => ∃ (L : List V) (hne : L ≠ []),
    PIsInducedPath G L ∧ L.head hne ∈ S ∧ L.getLast hne ∈ S ∧ x ∈ L)

def pSpan (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => pClosedNbhd G v ⊆ pClosedNbhdSet G (pCoat G S))

def pBulk (G : SimpleGraph V) : Finset V :=
  pSpan G (pVmax G)

def pFlankVerts (G : SimpleGraph V) : Finset V :=
  Finset.univ \ pClosedNbhdSet G (pBulk G)

def pF1 {G : SimpleGraph V} (I : PIntervalRep G) : Finset V :=
  Finset.univ.filter (fun u : V => ∀ s ∈ pVmax G, I.r u < I.l s)

def pF2 {G : SimpleGraph V} (I : PIntervalRep G) : Finset V :=
  Finset.univ.filter (fun w : V => ∀ s ∈ pVmax G, I.r s < I.l w)

lemma mem_pF1 {G : SimpleGraph V} (I : PIntervalRep G) (u : V) :
    u ∈ pF1 I ↔ ∀ s ∈ pVmax G, I.r u < I.l s := by
  simp [pF1]

lemma mem_pF2 {G : SimpleGraph V} (I : PIntervalRep G) (w : V) :
    w ∈ pF2 I ↔ ∀ s ∈ pVmax G, I.r s < I.l w := by
  simp [pF2]

omit [DecidableEq V] in
lemma subset_pCoat (G : SimpleGraph V) (S : Finset V) : S ⊆ pCoat G S := by
  intro s hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, [s], List.cons_ne_nil _ _, ?_, hs, hs, by simp⟩
  exact ⟨List.nodup_singleton s, fun i hi => by simp at hi, fun i j hi hj hij => by simp at hi hj; omega⟩

lemma pCoat_subset_pSpan (G : SimpleGraph V) (S : Finset V) : pCoat G S ⊆ pSpan G S := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun y hy => Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩

lemma pClosedNbhdSet_pSpan (G : SimpleGraph V) (S : Finset V) :
    pClosedNbhdSet G (pSpan G S) = pClosedNbhdSet G (pCoat G S) := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hv).2 hxv
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (pCoat_subset_pSpan G S)

omit [DecidableEq V] in
lemma pCoat_connected {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (G.induce (pCoat G S : Set V)).Connected := by
  obtain ⟨s0, hs0⟩ := hS
  have hs0c : s0 ∈ pCoat G S := subset_pCoat G S hs0
  have hreach_in_list : ∀ (L : List V) (hne : L ≠ []) (hL : PIsInducedPath G L)
      (hhd : L.head hne ∈ S) (hlt : L.getLast hne ∈ S)
      (i : ℕ) (hi : i < L.length),
        (G.induce (pCoat G S : Set V)).Reachable
          ⟨L[0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩
          ⟨L[i], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩ := by
    intro L hne hL hhd hlt i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hadj : (G.induce (pCoat G S : Set V)).Adj
          ⟨L[i], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩
          ⟨L[i + 1], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩ :=
        hL.2.1 i hi
      exact h1.trans hadj.reachable
  have hreach_s0 : ∀ x : (pCoat G S : Set V),
      (G.induce (pCoat G S : Set V)).Reachable ⟨s0, hs0c⟩ x := by
    intro ⟨x, hx⟩
    obtain ⟨_, L, hne, hL, hhd, hlt, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
    have hr1 := hreach_in_list L hne hL hhd hlt k hk
    -- Connect s0 to L[0] ∈ S!
    have hL0S : L[0] ∈ S := by rwa [← List.head_eq_getElem_zero hne]
    obtain ⟨M, hMne, hM, hMhd, hMlt⟩ := exists_induced_path_of_reachable (hconn s0 L[0])
    have hMpos : 0 < M.length := List.length_pos_of_ne_nil hMne
    have hr0 := hreach_in_list M hMne hM (hMhd.symm ▸ hs0) (hMlt.symm ▸ hL0S) (M.length - 1)
      (by omega)
    have hM0 : M[0] = s0 := (List.head_eq_getElem_zero hMne).symm.trans hMhd
    have hMl : M[M.length - 1] = L[0] := (List.getLast_eq_getElem hMne).symm.trans hMlt
    have hr0' : (G.induce (pCoat G S : Set V)).Reachable ⟨s0, hs0c⟩
        ⟨L[0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, List.getElem_mem _⟩⟩ := by
      convert hr0 using 1
      · exact Subtype.ext hM0.symm
      · exact Subtype.ext hMl.symm
    exact hr0'.trans hr1
  exact { preconnected := fun x y => (hreach_s0 x).symm.trans (hreach_s0 y), nonempty := ⟨⟨s0, hs0c⟩⟩ }

lemma pSpan_connected {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (G.induce (pSpan G S : Set V)).Connected := by
  have hc := pCoat_connected hconn hS
  obtain ⟨s0, hs0⟩ := hS
  have hs0c : s0 ∈ pCoat G S := subset_pCoat G S hs0
  have hs0s : s0 ∈ pSpan G S := pCoat_subset_pSpan G S hs0c
  have hcoat_sub : ∀ x : (pCoat G S : Set V),
      (G.induce (pSpan G S : Set V)).Reachable ⟨s0, hs0s⟩ ⟨x.1, pCoat_subset_pSpan G S x.2⟩ := by
    intro x
    obtain ⟨p⟩ := hc ⟨s0, hs0c⟩ x
    exact ⟨p.map ({ toFun := fun z => ⟨z.1, pCoat_subset_pSpan G S z.2⟩, map_rel' := fun h => h } :
      G.induce (pCoat G S : Set V) →g G.induce (pSpan G S : Set V))⟩
  have hreach_s0 : ∀ x : (pSpan G S : Set V),
      (G.induce (pSpan G S : Set V)).Reachable ⟨s0, hs0s⟩ x := by
    intro ⟨x, hx⟩
    have hxN : x ∈ pClosedNbhdSet G (pCoat G S) :=
      (Finset.mem_filter.mp hx).2 ((mem_pClosedNbhd G x x).mpr (Or.inl rfl))
    rw [mem_pClosedNbhdSet] at hxN
    obtain ⟨c, hcC, hcx | hcx⟩ := hxN
    · subst hcx; exact hcoat_sub ⟨x, hcC⟩
    · exact (hcoat_sub ⟨c, hcC⟩).trans (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨c, pCoat_subset_pSpan G S hcC⟩ ⟨x, hx⟩ from hcx))
  exact { preconnected := fun x y => (hreach_s0 x).symm.trans (hreach_s0 y), nonempty := ⟨⟨s0, hs0s⟩⟩ }

lemma pSpan_eq_interval_of_tidy {G : SimpleGraph V} (I : PIntervalRep G) (htidy : PIsTidy I)
    (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) (hSV : S ⊆ pVmax G) :
    ∀ v : V, v ∈ pSpan G S ↔ (∃ s ∈ S, I.l s ≤ I.l v) ∧ (∃ s ∈ S, I.r v ≤ I.r s) := by
  have hcoat_bounds : ∀ c ∈ pCoat G S, (∃ s ∈ S, I.l s ≤ I.l c) ∧ (∃ s ∈ S, I.r c ≤ I.r s) := by
    intro c hc
    obtain ⟨_, L, hne, hL, hhd, hlt, hcL⟩ := Finset.mem_filter.mp hc
    have h := lem_induced_path_maxdeg I hne hL (hSV hhd) (hSV hlt) hcL
    exact ⟨by rcases min_cases (I.l (L.head hne)) (I.l (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
              · exact ⟨L.head hne, hhd, heq ▸ h.1⟩
              · exact ⟨L.getLast hne, hlt, heq ▸ h.1⟩,
           by rcases max_cases (I.r (L.head hne)) (I.r (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
              · exact ⟨L.head hne, hhd, heq ▸ h.2⟩
              · exact ⟨L.getLast hne, hlt, heq ▸ h.2⟩⟩
  have hcoat_ne : (pCoat G S).Nonempty := hS.mono (subset_pCoat G S)
  intro v
  constructor
  · intro hv
    have hsub := (Finset.mem_filter.mp hv).2
    obtain ⟨⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩ := htidy v (pCoat G S) hcoat_ne hsub
    obtain ⟨s1, hs1, h1'⟩ := (hcoat_bounds c1 hc1).1
    obtain ⟨s2, hs2, h2'⟩ := (hcoat_bounds c2 hc2).2
    exact ⟨⟨s1, hs1, le_trans h1' h1⟩, ⟨s2, hs2, le_trans h2 h2'⟩⟩
  · rintro ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun x hx => ?_⟩
    rw [pClosedNbhdSet_connected_iff I hcoat_ne (pCoat_connected hconn hS) x]
    have hov := (mem_pClosedNbhd_overlap I v x).mp hx
    exact ⟨⟨s1, subset_pCoat G S hs1, le_trans h1 hov.1⟩,
           ⟨s2, subset_pCoat G S hs2, le_trans hov.2 h2⟩⟩

lemma pBulk_flanks_of_tidy [Nonempty V] {G : SimpleGraph V} (I : PIntervalRep G) (htidy : PIsTidy I)
    (hconn : G.Connected) :
    pFlankVerts G = pF1 I ∪
                    pF2 I ∧
    Disjoint (pF1 I)
             (pF2 I) ∧
    (∀ u1 ∈ pF1 I,
     ∀ u2 ∈ pF1 I,
       pSideEqv G (pBulk G) u1 u2) ∧
    (∀ w1 ∈ pF2 I,
     ∀ w2 ∈ pF2 I,
       pSideEqv G (pBulk G) w1 w2) ∧
    (∀ u ∈ pF1 I,
     ∀ w ∈ pF2 I,
       ¬ pSideEqv G (pBulk G) u w) := by
  let F1 := pF1 I
  let F2 := pF2 I
  change pFlankVerts G = F1 ∪ F2 ∧ Disjoint F1 F2 ∧
    (∀ u1 ∈ F1, ∀ u2 ∈ F1, pSideEqv G (pBulk G) u1 u2) ∧
    (∀ w1 ∈ F2, ∀ w2 ∈ F2, pSideEqv G (pBulk G) w1 w2) ∧
    (∀ u ∈ F1, ∀ w ∈ F2, ¬ pSideEqv G (pBulk G) u w)
  have hVne : (pVmax G).Nonempty := pVmax_nonempty G
  have hBne : (pBulk G).Nonempty := hVne.mono (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _))
  have hBconn : (G.induce (pBulk G : Set V)).Connected := pSpan_connected hconn hVne
  have hfl := lem_flanks_sideEqv I hconn hBne hBconn
  -- Show L_I(pBulk G) = F1 and R_I(pBulk G) = F2 using pSpan_eq_interval_of_tidy!
  have hL_eq : Finset.univ.filter (fun u : V => ∀ s ∈ pBulk G, I.r u < I.l s) = F1 := by
    ext u; simp only [F1, mem_pF1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h s hs; exact h s (pCoat_subset_pSpan G _ (subset_pCoat G _ hs))
    · intro h b hb
      obtain ⟨s, hs, hsl⟩ := ((pSpan_eq_interval_of_tidy I htidy hconn hVne (Finset.Subset.refl _)) b).mp hb |>.1
      linarith [h s hs]
  have hR_eq : Finset.univ.filter (fun w : V => ∀ s ∈ pBulk G, I.r s < I.l w) = F2 := by
    ext w; simp only [F2, mem_pF2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h s hs; exact h s (pCoat_subset_pSpan G _ (subset_pCoat G _ hs))
    · intro h b hb
      obtain ⟨s, hs, hsr⟩ := ((pSpan_eq_interval_of_tidy I htidy hconn hVne (Finset.Subset.refl _)) b).mp hb |>.2
      linarith [h s hs]
  rw [hL_eq, hR_eq] at hfl
  have hF_eq : pFlankVerts G = F1 ∪ F2 := by
    ext x; simp only [pFlankVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    exact hfl.1 x
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨s, hs⟩ := hVne
    have h1 := (Finset.mem_filter.mp hx1).2 s hs
    have h2 := (Finset.mem_filter.mp hx2).2 s hs
    linarith [I.hlr x, I.hlr s]
  obtain ⟨s0, hs0⟩ := hVne
  have hs0B : s0 ∈ pBulk G := pCoat_subset_pSpan G _ (subset_pCoat G _ hs0)
  have hs0deg : pMaxDeg G - 1 ≤ G.degree s0 := by
    have := (Finset.mem_filter.mp hs0).2; omega
  exact ⟨hF_eq, hdisj, hfl.2.1, hfl.2.2.1, hfl.2.2.2 ⟨s0, hs0B, hs0deg⟩⟩

end PolyHKOS



/- ### Section 3: Clean Clique Separations, Reconstruction-by-Separation, Distant Vertex Lemma -/

def IsCleanSep {n : ℕ} (G : SimpleGraph (Fin n)) (A C B : Finset (Fin n)) : Prop :=
  Disjoint A C ∧ Disjoint C B ∧ Disjoint A B ∧ A ∪ C ∪ B = Finset.univ ∧
  (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
  (∀ c1 ∈ C, ∀ c2 ∈ C, c1 ≠ c2 → G.Adj c1 c2) ∧
  (∀ c1 ∈ C, ∀ c2 ∈ C,
    (G.neighborFinset c1 ∩ A ⊆ G.neighborFinset c2 ∩ A ∨
      G.neighborFinset c2 ∩ A ⊆ G.neighborFinset c1 ∩ A) ∧
    (G.neighborFinset c1 ∩ B ⊆ G.neighborFinset c2 ∩ B ∨
      G.neighborFinset c2 ∩ B ⊆ G.neighborFinset c1 ∩ B))

lemma isCleanSep_of_cutpoint {n : ℕ} {G : SimpleGraph (Fin n)} (I : PIntervalRep G)
    (A C B : Finset (Fin n)) (cStar : ℝ)
    (hAC : Disjoint A C) (hCB : Disjoint C B) (hAB : Disjoint A B)
    (hcov : A ∪ C ∪ B = Finset.univ)
    (hA : ∀ a ∈ A, I.r a < cStar)
    (hC : ∀ c ∈ C, I.l c ≤ cStar ∧ cStar ≤ I.r c)
    (hB : ∀ b ∈ B, cStar < I.l b) :
    IsCleanSep G A C B := by
  refine ⟨hAC, hCB, hAB, hcov, ?_, ?_, ?_⟩
  · intro a ha b hb hadj
    have := (I.hadj a b).mp hadj
    linarith [hA a ha, hB b hb]
  · intro c1 hc1 c2 hc2 hne
    rw [I.hadj]
    exact ⟨hne, by linarith [(hC c1 hc1).1, (hC c2 hc2).2], by linarith [(hC c2 hc2).1, (hC c1 hc1).2]⟩
  · intro c1 hc1 c2 hc2
    constructor
    · rcases le_total (I.l c1) (I.l c2) with h | h
      · right; intro a ha
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
        refine ⟨?_, ha.2⟩
        rw [I.hadj] at ha ⊢
        have hne : c1 ≠ a := fun heq => Finset.disjoint_left.mp hAC (heq ▸ ha.2) hc1
        exact ⟨hne, by linarith [ha.1.2.1], by linarith [I.hlr a, hA a ha.2, (hC c1 hc1).2]⟩
      · left; intro a ha
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
        refine ⟨?_, ha.2⟩
        rw [I.hadj] at ha ⊢
        have hne : c2 ≠ a := fun heq => Finset.disjoint_left.mp hAC (heq ▸ ha.2) hc2
        exact ⟨hne, by linarith [ha.1.2.1], by linarith [I.hlr a, hA a ha.2, (hC c2 hc2).2]⟩
    · rcases le_total (I.r c1) (I.r c2) with h | h
      · left; intro b hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
        refine ⟨?_, hb.2⟩
        rw [I.hadj] at hb ⊢
        have hne : c2 ≠ b := fun heq => Finset.disjoint_left.mp hCB hc2 (heq ▸ hb.2)
        exact ⟨hne, by linarith [I.hlr b, hB b hb.2, (hC c2 hc2).1], by linarith [hb.1.2.2]⟩
      · right; intro b hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
        refine ⟨?_, hb.2⟩
        rw [I.hadj] at hb ⊢
        have hne : c1 ≠ b := fun heq => Finset.disjoint_left.mp hCB hc1 (heq ▸ hb.2)
        exact ⟨hne, by linarith [I.hlr b, hB b hb.2, (hC c1 hc1).1], by linarith [hb.1.2.2]⟩

def AnnotIso {n : ℕ} (G H : SimpleGraph (Fin n)) (A C A' C' : Finset (Fin n)) : Prop :=
  ∃ φ : {x : Fin n // x ∈ A ∪ C} ≃ {y : Fin n // y ∈ A' ∪ C'},
    (∀ x y, G.Adj x.1 y.1 ↔ H.Adj (φ x).1 (φ y).1) ∧
    (∀ x, x.1 ∈ C ↔ (φ x).1 ∈ C') ∧
    (∀ x, x.1 ∈ C → G.degree x.1 = H.degree (φ x).1)

lemma cleanSep_deg_split {n : ℕ} {G : SimpleGraph (Fin n)} {A C B : Finset (Fin n)}
    (hsep : IsCleanSep G A C B) {c : Fin n} (hc : c ∈ C) :
    G.degree c = (G.neighborFinset c ∩ A).card + (G.neighborFinset c ∩ B).card + (C.card - 1) := by
  obtain ⟨hAC, hCB, hAB, hcov, _, hclq, _⟩ := hsep
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hpart : G.neighborFinset c =
      (G.neighborFinset c ∩ A) ∪ (G.neighborFinset c ∩ B) ∪ (C.erase c) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · intro hcx
      have hx : x ∈ A ∪ C ∪ B := hcov.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      rcases hx with (hxA | hxC) | hxB
      · left; left; exact ⟨hcx, hxA⟩
      · right; exact ⟨(G.ne_of_adj hcx).symm, hxC⟩
      · left; right; exact ⟨hcx, hxB⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨hne, hxC⟩)
      · exact h
      · exact h
      · exact hclq c hc x hxC hne.symm
  have hd1 : Disjoint (G.neighborFinset c ∩ A) (G.neighborFinset c ∩ B) :=
    hAB.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint ((G.neighborFinset c ∩ A) ∪ (G.neighborFinset c ∩ B)) (C.erase c) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC.mono Finset.inter_subset_right (Finset.erase_subset c C),
           hCB.symm.mono Finset.inter_subset_right (Finset.erase_subset c C)⟩
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_erase_of_mem hc]

lemma reconst_by_sep {n : ℕ} {G H : SimpleGraph (Fin n)} {A C B A' C' B' : Finset (Fin n)}
    (hG : IsCleanSep G A C B) (hH : IsCleanSep H A' C' B')
    (hA : AnnotIso G H A C A' C') (hB : AnnotIso G H B C B' C') :
    Nonempty (G ≃g H) := by
  obtain ⟨φA, hφA_adj, hφA_C, hφA_deg⟩ := hA
  suffices h : ∀ k : ℕ, ∀ φB : {x : Fin n // x ∈ B ∪ C} ≃ {y : Fin n // y ∈ B' ∪ C'},
      (∀ x y, G.Adj x.1 y.1 ↔ H.Adj (φB x).1 (φB y).1) →
      (∀ x, x.1 ∈ C ↔ (φB x).1 ∈ C') →
      (∀ x, x.1 ∈ C → G.degree x.1 = H.degree (φB x).1) →
      (C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
        (φA ⟨c, hcA⟩).1 ≠ (φB ⟨c, hcB⟩).1)).card ≤ k →
      Nonempty (G ≃g H) by
    obtain ⟨φB, hφB_adj, hφB_C, hφB_deg⟩ := hB
    exact h C.card φB hφB_adj hφB_C hφB_deg (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro φB hφB_adj hφB_C _ h0
    have hagree : ∀ (c : Fin n) (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
        c ∈ C → (φA ⟨c, hcA⟩).1 = (φB ⟨c, hcB⟩).1 := by
      intro c hcA hcB hc
      by_contra hne
      have hmem : c ∈ C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
          (φA ⟨c, hcA⟩).1 ≠ (φB ⟨c, hcB⟩).1) :=
        Finset.mem_filter.mpr ⟨hc, hcA, hcB, hne⟩
      have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
      omega
    let f : Fin n → Fin n := fun x =>
      if hx : x ∈ A ∪ C then (φA ⟨x, hx⟩).1
      else (φB ⟨x, by
        have hcov := hG.2.2.2.1
        have : x ∈ A ∪ C ∪ B := hcov.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at this hx ⊢
        tauto⟩).1
    have hf_A : ∀ (x : Fin n) (hx : x ∈ A ∪ C), f x = (φA ⟨x, hx⟩).1 := fun x hx => by
      dsimp only [f]; rw [dif_pos hx]
    have hf_B : ∀ (x : Fin n) (hx : x ∈ B ∪ C), f x = (φB ⟨x, hx⟩).1 := by
      intro x hx
      by_cases hxA : x ∈ A ∪ C
      · have hxC : x ∈ C := by
          simp only [Finset.mem_union] at hx hxA
          rcases hxA with h1 | h1
          · rcases hx with h2 | h2
            · exact (Finset.disjoint_left.mp hG.2.2.1 h1 h2).elim
            · exact h2
          · exact h1
        rw [hf_A x hxA]
        exact hagree x hxA hx hxC
      · dsimp only [f]; rw [dif_neg hxA]
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x ∈ A ∪ C
      · by_cases hy : y ∈ A ∪ C
        · rw [hf_A x hx, hf_A y hy] at hxy
          exact congrArg Subtype.val (φA.injective (Subtype.ext hxy))
        · have hyB : y ∈ B := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
            simp only [Finset.mem_union] at this hy; tauto
          have hyBC : y ∈ B ∪ C := Finset.mem_union_left _ hyB
          rw [hf_A x hx, hf_B y hyBC] at hxy
          have h1 : (φB ⟨y, hyBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨y, hyBC⟩).2
            have hnotC : (φB ⟨y, hyBC⟩).1 ∉ C' := fun hc' =>
              hy (Finset.mem_union_right _ ((hφB_C ⟨y, hyBC⟩).mpr hc'))
            simp only [Finset.mem_union] at hmem; tauto
          have h2 : (φA ⟨x, hx⟩).1 ∈ A' ∪ C' := (φA ⟨x, hx⟩).2
          rw [hxy] at h2
          simp only [Finset.mem_union] at h2
          rcases h2 with hA' | hC'
          · exact (Finset.disjoint_left.mp hH.2.2.1 hA' h1).elim
          · exact (Finset.disjoint_left.mp hH.2.1 hC' h1).elim
      · by_cases hy : y ∈ A ∪ C
        · have hxB : x ∈ B := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
            simp only [Finset.mem_union] at this hx; tauto
          have hxBC : x ∈ B ∪ C := Finset.mem_union_left _ hxB
          rw [hf_B x hxBC, hf_A y hy] at hxy
          have h1 : (φB ⟨x, hxBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨x, hxBC⟩).2
            have hnotC : (φB ⟨x, hxBC⟩).1 ∉ C' := fun hc' =>
              hx (Finset.mem_union_right _ ((hφB_C ⟨x, hxBC⟩).mpr hc'))
            simp only [Finset.mem_union] at hmem; tauto
          have h2 : (φA ⟨y, hy⟩).1 ∈ A' ∪ C' := (φA ⟨y, hy⟩).2
          rw [← hxy] at h2
          simp only [Finset.mem_union] at h2
          rcases h2 with hA' | hC'
          · exact (Finset.disjoint_left.mp hH.2.2.1 hA' h1).elim
          · exact (Finset.disjoint_left.mp hH.2.1 hC' h1).elim
        · have hxBC : x ∈ B ∪ C := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
            simp only [Finset.mem_union] at this hx ⊢; tauto
          have hyBC : y ∈ B ∪ C := by
            have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
            simp only [Finset.mem_union] at this hy ⊢; tauto
          rw [hf_B x hxBC, hf_B y hyBC] at hxy
          exact congrArg Subtype.val (φB.injective (Subtype.ext hxy))
    let e : Fin n ≃ Fin n := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    refine ⟨⟨e, ?_⟩⟩
    intro x y
    change H.Adj (f x) (f y) ↔ G.Adj x y
    by_cases hx : x ∈ A ∪ C
    · by_cases hy : y ∈ A ∪ C
      · rw [hf_A x hx, hf_A y hy]; exact (hφA_adj ⟨x, hx⟩ ⟨y, hy⟩).symm
      · have hyB : y ∈ B := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
          simp only [Finset.mem_union] at this hy; tauto
        have hyBC : y ∈ B ∪ C := Finset.mem_union_left _ hyB
        by_cases hxC : x ∈ C
        · have hxBC : x ∈ B ∪ C := Finset.mem_union_right _ hxC
          rw [hf_B x hxBC, hf_B y hyBC]; exact (hφB_adj ⟨x, hxBC⟩ ⟨y, hyBC⟩).symm
        · have hxA : x ∈ A := by simp only [Finset.mem_union] at hx; tauto
          rw [hf_A x hx, hf_B y hyBC]
          have hfxA' : (φA ⟨x, hx⟩).1 ∈ A' := by
            have hmem := (φA ⟨x, hx⟩).2
            have hnc : (φA ⟨x, hx⟩).1 ∉ C' := fun h => hxC ((hφA_C ⟨x, hx⟩).mpr h)
            simp only [Finset.mem_union] at hmem; tauto
          have hfyB' : (φB ⟨y, hyBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨y, hyBC⟩).2
            have hnc : (φB ⟨y, hyBC⟩).1 ∉ C' := fun h => hy (Finset.mem_union_right _ ((hφB_C ⟨y, hyBC⟩).mpr h))
            simp only [Finset.mem_union] at hmem; tauto
          exact ⟨fun h => (hH.2.2.2.2.1 _ hfxA' _ hfyB' h).elim,
                 fun h => (hG.2.2.2.2.1 _ hxA _ hyB h).elim⟩
    · by_cases hy : y ∈ A ∪ C
      · have hxB : x ∈ B := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_union] at this hx; tauto
        have hxBC : x ∈ B ∪ C := Finset.mem_union_left _ hxB
        by_cases hyC : y ∈ C
        · have hyBC : y ∈ B ∪ C := Finset.mem_union_right _ hyC
          rw [hf_B x hxBC, hf_B y hyBC]; exact (hφB_adj ⟨x, hxBC⟩ ⟨y, hyBC⟩).symm
        · have hyA : y ∈ A := by simp only [Finset.mem_union] at hy; tauto
          rw [hf_B x hxBC, hf_A y hy]
          have hfxB' : (φB ⟨x, hxBC⟩).1 ∈ B' := by
            have hmem := (φB ⟨x, hxBC⟩).2
            have hnc : (φB ⟨x, hxBC⟩).1 ∉ C' := fun h => hx (Finset.mem_union_right _ ((hφB_C ⟨x, hxBC⟩).mpr h))
            simp only [Finset.mem_union] at hmem; tauto
          have hfyA' : (φA ⟨y, hy⟩).1 ∈ A' := by
            have hmem := (φA ⟨y, hy⟩).2
            have hnc : (φA ⟨y, hy⟩).1 ∉ C' := fun h => hyC ((hφA_C ⟨y, hy⟩).mpr h)
            simp only [Finset.mem_union] at hmem; tauto
          exact ⟨fun h => (hH.2.2.2.2.1 _ hfyA' _ hfxB' h.symm).elim,
                 fun h => (hG.2.2.2.2.1 _ hyA _ hxB h.symm).elim⟩
      · have hxBC : x ∈ B ∪ C := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ x
          simp only [Finset.mem_union] at this hx ⊢; tauto
        have hyBC : y ∈ B ∪ C := by
          have := hG.2.2.2.1.symm ▸ Finset.mem_univ y
          simp only [Finset.mem_union] at this hy ⊢; tauto
        rw [hf_B x hxBC, hf_B y hyBC]; exact (hφB_adj ⟨x, hxBC⟩ ⟨y, hyBC⟩).symm
  | succ k ih =>
    intro φB hφB_adj hφB_C hφB_deg hle
    let S := C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
      (φA ⟨c, hcA⟩).1 ≠ (φB ⟨c, hcB⟩).1)
    by_cases hS : S.card = 0
    · exact ih φB hφB_adj hφB_C hφB_deg (by change S.card ≤ k; omega)
    · obtain ⟨c0, hc0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨hc0C, hc0A, hc0B, hne0⟩ := Finset.mem_filter.mp hc0S
      let y1 : {y : Fin n // y ∈ B' ∪ C'} := φB ⟨c0, hc0B⟩
      have hy1C' : y1.1 ∈ C' := (hφB_C ⟨c0, hc0B⟩).mp hc0C
      have hy2C' : (φA ⟨c0, hc0A⟩).1 ∈ C' := (hφA_C ⟨c0, hc0A⟩).mp hc0C
      let y2 : {y : Fin n // y ∈ B' ∪ C'} := ⟨(φA ⟨c0, hc0A⟩).1, Finset.mem_union_right _ hy2C'⟩
      -- Show y1 and y2 are false twins in H[B' ∪ C'] and have equal degree in H!
      have hdeg_y : H.degree y1.1 = H.degree y2.1 :=
        (hφB_deg ⟨c0, hc0B⟩ hc0C).symm.trans (hφA_deg ⟨c0, hc0A⟩ hc0C)
      have hC_card : C.card = C'.card := by
        refine Finset.card_bij (fun c hc => (φA ⟨c, Finset.mem_union_right _ hc⟩).1) ?_ ?_ ?_
        · intro c hc; exact (hφA_C ⟨c, Finset.mem_union_right _ hc⟩).mp hc
        · intro c1 _ c2 _ h; exact congrArg Subtype.val (φA.injective (Subtype.ext h))
        · intro y hy
          let x := φA.symm ⟨y, Finset.mem_union_right _ hy⟩
          have hxC : x.1 ∈ C := (hφA_C x).mpr (by simp [x, hy])
          exact ⟨x.1, hxC, by simp [x]⟩
      have hdegA_eq : (G.neighborFinset c0 ∩ A).card = (H.neighborFinset y2.1 ∩ A').card := by
        refine Finset.card_bij (fun a ha => (φA ⟨a, Finset.mem_union_left _ (Finset.mem_inter.mp ha).2⟩).1) ?_ ?_ ?_
        · intro a ha
          obtain ⟨hadj, haA⟩ := Finset.mem_inter.mp ha
          rw [SimpleGraph.mem_neighborFinset] at hadj
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hφA_adj ⟨c0, hc0A⟩ ⟨a, _⟩).mp hadj), ?_⟩
          have hmem := (φA ⟨a, Finset.mem_union_left _ haA⟩).2
          have hnc : (φA ⟨a, Finset.mem_union_left _ haA⟩).1 ∉ C' := fun h =>
            Finset.disjoint_left.mp hG.1 haA ((hφA_C ⟨a, _⟩).mpr h)
          simp only [Finset.mem_union] at hmem; tauto
        · intro a1 _ a2 _ h; exact congrArg Subtype.val (φA.injective (Subtype.ext h))
        · intro y hy
          obtain ⟨hadj, hyA'⟩ := Finset.mem_inter.mp hy
          rw [SimpleGraph.mem_neighborFinset] at hadj
          let x := φA.symm ⟨y, Finset.mem_union_left _ hyA'⟩
          have hxA : x.1 ∈ A := by
            have hmem := x.2
            have hnc : x.1 ∉ C := fun h =>
              Finset.disjoint_left.mp hH.1 hyA' (by
                have := (hφA_C x).mp h; simpa [x] using this)
            simp only [Finset.mem_union] at hmem; tauto
          have hadj_x : G.Adj c0 x.1 := (hφA_adj ⟨c0, hc0A⟩ x).mpr (by simpa [x, y2] using hadj)
          refine ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_x, hxA⟩, ?_⟩
          simp [x]
      have hdegB_eq : (G.neighborFinset c0 ∩ B).card = (H.neighborFinset y1.1 ∩ B').card := by
        refine Finset.card_bij (fun b hb => (φB ⟨b, Finset.mem_union_left _ (Finset.mem_inter.mp hb).2⟩).1) ?_ ?_ ?_
        · intro b hb
          obtain ⟨hadj, hbB⟩ := Finset.mem_inter.mp hb
          rw [SimpleGraph.mem_neighborFinset] at hadj
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hφB_adj ⟨c0, hc0B⟩ ⟨b, _⟩).mp hadj), ?_⟩
          have hmem := (φB ⟨b, Finset.mem_union_left _ hbB⟩).2
          have hnc : (φB ⟨b, Finset.mem_union_left _ hbB⟩).1 ∉ C' := fun h =>
            Finset.disjoint_left.mp hG.2.1 ((hφB_C ⟨b, _⟩).mpr h) hbB
          simp only [Finset.mem_union] at hmem; tauto
        · intro b1 _ b2 _ h; exact congrArg Subtype.val (φB.injective (Subtype.ext h))
        · intro y hy
          obtain ⟨hadj, hyB'⟩ := Finset.mem_inter.mp hy
          rw [SimpleGraph.mem_neighborFinset] at hadj
          let x := φB.symm ⟨y, Finset.mem_union_left _ hyB'⟩
          have hxB : x.1 ∈ B := by
            have hmem := x.2
            have hnc : x.1 ∉ C := fun h =>
              Finset.disjoint_left.mp hH.2.1 (by have := (hφB_C x).mp h; simpa [x] using this) hyB'
            simp only [Finset.mem_union] at hmem; tauto
          have hadj_x : G.Adj c0 x.1 := (hφB_adj ⟨c0, hc0B⟩ x).mpr (by simpa [x, y1] using hadj)
          refine ⟨x.1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_x, hxB⟩, ?_⟩
          simp [x]
      have hB'_card_eq : (H.neighborFinset y1.1 ∩ B').card = (H.neighborFinset y2.1 ∩ B').card := by
        have h1 := cleanSep_deg_split hG hc0C
        have h2 := cleanSep_deg_split hH hy2C'
        have h3 : G.degree c0 = H.degree y2.1 := hφA_deg ⟨c0, hc0A⟩ hc0C
        dsimp only [y1, y2] at *
        omega
      have hB'_nb_eq : H.neighborFinset y1.1 ∩ B' = H.neighborFinset y2.1 ∩ B' := by
        rcases (hH.2.2.2.2.2.2 y1.1 hy1C' y2.1 hy2C').2 with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- Swap y1 and y2 in φB!
      let φB' := φB.trans (Equiv.swap y1 y2)
      have hswap_adj : ∀ u v : {y : Fin n // y ∈ B' ∪ C'},
          H.Adj u.1 v.1 ↔ H.Adj (Equiv.swap y1 y2 u).1 (Equiv.swap y1 y2 v).1 := by
        have htwin : ∀ z : {y : Fin n // y ∈ B' ∪ C'}, z ≠ y1 → z ≠ y2 →
            (H.Adj y1.1 z.1 ↔ H.Adj y2.1 z.1) := by
          intro z hz1 hz2
          by_cases hzC : z.1 ∈ C'
          · exact ⟨fun _ => hH.2.2.2.2.2.1 y2.1 hy2C' z.1 hzC (fun h => hz2 (Subtype.ext h.symm)),
                   fun _ => hH.2.2.2.2.2.1 y1.1 hy1C' z.1 hzC (fun h => hz1 (Subtype.ext h.symm))⟩
          · have hzB' : z.1 ∈ B' := by have := z.2; simp only [Finset.mem_union] at this; tauto
            have hiff : z.1 ∈ H.neighborFinset y1.1 ∩ B' ↔ z.1 ∈ H.neighborFinset y2.1 ∩ B' := by
              rw [hB'_nb_eq]
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hzB', and_true] at hiff
            exact hiff
        intro u v
        by_cases hu1 : u = y1
        · subst hu1; rw [Equiv.swap_apply_left]
          by_cases hv1 : v = y1
          · subst hv1; rw [Equiv.swap_apply_left]; simp
          · by_cases hv2 : v = y2
            · subst hv2; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact htwin v hv1 hv2
        · by_cases hu2 : u = y2
          · subst hu2; rw [Equiv.swap_apply_right]
            by_cases hv1 : v = y1
            · subst hv1; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
            · by_cases hv2 : v = y2
              · subst hv2; rw [Equiv.swap_apply_right]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]; exact (htwin v hv1 hv2).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2]
            by_cases hv1 : v = y1
            · subst hv1; rw [Equiv.swap_apply_left]
              exact ⟨fun h => (htwin u hu1 hu2 |>.mp h.symm).symm,
                     fun h => (htwin u hu1 hu2 |>.mpr h.symm).symm⟩
            · by_cases hv2 : v = y2
              · subst hv2; rw [Equiv.swap_apply_right]
                exact ⟨fun h => (htwin u hu1 hu2 |>.mpr h.symm).symm,
                       fun h => (htwin u hu1 hu2 |>.mp h.symm).symm⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
      have hφB'_adj : ∀ x y, G.Adj x.1 y.1 ↔ H.Adj (φB' x).1 (φB' y).1 := fun x y =>
        (hφB_adj x y).trans (hswap_adj (φB x) (φB y))
      have hφB'_C : ∀ x, x.1 ∈ C ↔ (φB' x).1 ∈ C' := by
        intro x
        rw [hφB_C x]
        dsimp only [φB', Equiv.trans_apply]
        have hy2C'' : y2.1 ∈ C' := hy2C'
        by_cases h1 : φB x = y1
        · rw [h1, Equiv.swap_apply_left]; simp [hy1C', hy2C'']
        · by_cases h2 : φB x = y2
          · rw [h2, Equiv.swap_apply_right]; simp [hy1C', hy2C'']
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hφB'_deg : ∀ x, x.1 ∈ C → G.degree x.1 = H.degree (φB' x).1 := by
        intro x hxC
        rw [hφB_deg x hxC]
        by_cases h1 : φB x = y1
        · have ha : (φB x).1 = y1.1 := congrArg Subtype.val h1
          have hb : (φB' x).1 = y2.1 := congrArg Subtype.val (by dsimp only [φB', Equiv.trans_apply]; rw [h1, Equiv.swap_apply_left])
          rw [ha, hb]; exact hdeg_y
        · by_cases h2 : φB x = y2
          · have ha : (φB x).1 = y2.1 := congrArg Subtype.val h2
            have hb : (φB' x).1 = y1.1 := congrArg Subtype.val (by dsimp only [φB', Equiv.trans_apply]; rw [h2, Equiv.swap_apply_right])
            rw [ha, hb]; exact hdeg_y.symm
          · have hb : (φB' x).1 = (φB x).1 := congrArg Subtype.val (by dsimp only [φB', Equiv.trans_apply]; exact Equiv.swap_apply_of_ne_of_ne h1 h2)
            rw [hb]
      let S' := C.filter (fun c => ∃ (hcA : c ∈ A ∪ C) (hcB : c ∈ B ∪ C),
        (φA ⟨c, hcA⟩).1 ≠ (φB' ⟨c, hcB⟩).1)
      have hsub : S' ⊆ S.erase c0 := by
        intro c hcS'
        obtain ⟨hcC, hcA, hcB, hne'⟩ := Finset.mem_filter.mp hcS'
        have hc_ne0 : c ≠ c0 := by
          intro h; subst h
          apply hne'
          change (φA ⟨c, hcA⟩).1 = (Equiv.swap y1 y2 (φB ⟨c, hcB⟩)).1
          have : φB ⟨c, hcB⟩ = y1 := rfl
          rw [this, Equiv.swap_apply_left]
        refine Finset.mem_erase.mpr ⟨hc_ne0, Finset.mem_filter.mpr ⟨hcC, hcA, hcB, ?_⟩⟩
        intro heq
        apply hne'
        dsimp only [φB', Equiv.trans_apply]
        have h1 : φB ⟨c, hcB⟩ ≠ y1 := fun h => hc_ne0 (congrArg Subtype.val (φB.injective h))
        have h2 : φB ⟨c, hcB⟩ ≠ y2 := fun h => by
          have : (φA ⟨c, hcA⟩).1 = (φA ⟨c0, hc0A⟩).1 := heq.trans (congrArg Subtype.val h)
          exact hc_ne0 (congrArg Subtype.val (φA.injective (Subtype.ext this)))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact heq
      have hlt : S'.card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc0S] at h1
        change S.card ≤ k + 1 at hle
        omega
      exact ih φB' hφB'_adj hφB'_C hφB'_deg hlt


/- ### Section 3b: Distant Vertex Lemma (HKOS Lemma 15) -/

lemma cleanSep_deg_del_split {n : ℕ} {G : SimpleGraph (Fin n)} {A C B : Finset (Fin n)}
    (hsep : IsCleanSep G A C B) {b0 c : Fin n} (hb0 : b0 ∈ B) (hc : c ∈ C)
    (hdom : ∀ b ∈ B, b ≠ b0 → G.Adj c b) :
    (G.induce ({b0}ᶜ : Set (Fin n))).degree ⟨c, fun h => Finset.disjoint_left.mp hsep.2.1 hc (h ▸ hb0)⟩ =
      (G.neighborFinset c ∩ A).card + (B.card - 1) + (C.card - 1) := by
  have h1 := cleanSep_deg_split hsep hc
  have hdel := degree_induce_compl G b0 ⟨c, fun h => Finset.disjoint_left.mp hsep.2.1 hc (h ▸ hb0)⟩
  have hB_card : (G.neighborFinset c ∩ B).card =
      if G.Adj b0 c then B.card else B.card - 1 := by
    split_ifs with hadj
    · have heq : G.neighborFinset c ∩ B = B := by
        ext b
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
        intro hb
        by_cases hbb : b = b0
        · exact hbb ▸ hadj.symm
        · exact hdom b hb hbb
      rw [heq]
    · have heq : G.neighborFinset c ∩ B = B.erase b0 := by
        ext b
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨hcb, hbB⟩
          exact ⟨fun h => hadj (h ▸ hcb.symm), hbB⟩
        · rintro ⟨hne, hbB⟩
          exact ⟨hdom b hbB hne, hbB⟩
      rw [heq, Finset.card_erase_of_mem hb0]
  rw [hdel, h1, hB_card]
  have hbpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b0, hb0⟩
  split_ifs <;> omega

lemma distant_vertex_lemma {n : ℕ} {G1 G2 : SimpleGraph (Fin n)}
    {A1 C1 B1 A2 C2 B2 : Finset (Fin n)}
    (hsep1 : IsCleanSep G1 A1 C1 B1) (hsep2 : IsCleanSep G2 A2 C2 B2)
    (hA1 : ∀ c ∈ C1, ∃ a ∈ A1, G1.Adj c a)
    (hA2 : ∀ c ∈ C2, ∃ a ∈ A2, G2.Adj c a)
    {b1 b2 : Fin n} (hb1 : b1 ∈ B1) (hb2 : b2 ∈ B2)
    (hdom1 : ∀ c ∈ C1, G1.Adj b1 c → ∀ b ∈ B1, b ≠ b1 → G1.Adj c b)
    (hdom2 : ∀ c ∈ C2, G2.Adj b2 c → ∀ b ∈ B2, b ≠ b2 → G2.Adj c b)
    (hnbdeg : ∀ d : ℕ, ((G1.neighborFinset b1).filter (fun u => G1.degree u = d)).card =
                       ((G2.neighborFinset b2).filter (fun w => G2.degree w = d)).card)
    (φ : G1.induce ({b1}ᶜ : Set (Fin n)) ≃g G2.induce ({b2}ᶜ : Set (Fin n)))
    (hφA : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ A1 ↔ (φ x).1 ∈ A2)
    (hφC : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ C1 ↔ (φ x).1 ∈ C2) :
    AnnotIso G1 G2 A1 C1 A2 C2 := by
  have hnotB1 : ∀ x, x ∈ A1 ∪ C1 → x ≠ b1 := by
    intro x hx hxb; subst hxb
    rcases Finset.mem_union.mp hx with hA | hC
    · exact Finset.disjoint_left.mp hsep1.2.2.1 hA hb1
    · exact Finset.disjoint_left.mp hsep1.2.1 hC hb1
  have hnotB2 : ∀ y, y ∈ A2 ∪ C2 → y ≠ b2 := by
    intro y hy hyb; subst hyb
    rcases Finset.mem_union.mp hy with hA | hC
    · exact Finset.disjoint_left.mp hsep2.2.2.1 hA hb2
    · exact Finset.disjoint_left.mp hsep2.2.1 hC hb2
  have hφB : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ B1 ↔ (φ x).1 ∈ B2 := by
    intro x
    have h1 := hsep1.2.2.2.1.symm ▸ Finset.mem_univ x.1
    have h2 := hsep2.2.2.2.1.symm ▸ Finset.mem_univ (φ x).1
    simp only [Finset.mem_union] at h1 h2
    have hA := hφA x; have hC := hφC x
    constructor
    · intro hxB
      have hna : x.1 ∉ A1 := fun h => Finset.disjoint_left.mp hsep1.2.2.1 h hxB
      have hnc : x.1 ∉ C1 := fun h => Finset.disjoint_left.mp hsep1.2.1 h hxB
      tauto
    · intro hyB
      have hna : (φ x).1 ∉ A2 := fun h => Finset.disjoint_left.mp hsep2.2.2.1 h hyB
      have hnc : (φ x).1 ∉ C2 := fun h => Finset.disjoint_left.mp hsep2.2.1 h hyB
      tauto
  have hC_card : C1.card = C2.card := by
    refine Finset.card_bij (fun c hc => (φ ⟨c, hnotB1 c (Finset.mem_union_right _ hc)⟩).1) ?_ ?_ ?_
    · intro c hc; exact (hφC ⟨c, _⟩).mp hc
    · intro c1 _ c2 _ h; exact congrArg Subtype.val (φ.injective (Subtype.ext h))
    · intro y hy
      let x := φ.symm ⟨y, hnotB2 y (Finset.mem_union_right _ hy)⟩
      have hxC : x.1 ∈ C1 := (hφC x).mpr (by simp [x, hy])
      exact ⟨x.1, hxC, by
        have hsub : (⟨x.1, hnotB1 x.1 (Finset.mem_union_right _ hxC)⟩ : ({b1}ᶜ : Set (Fin n))) = x := Subtype.ext rfl
        rw [hsub]; simp [x]⟩
  have hB_card : B1.card = B2.card := by
    have hB1e : (B1.erase b1).card = (B2.erase b2).card := by
      refine Finset.card_bij (fun b hb => (φ ⟨b, (Finset.mem_erase.mp hb).1⟩).1) ?_ ?_ ?_
      · intro b hb
        exact Finset.mem_erase.mpr ⟨(φ ⟨b, (Finset.mem_erase.mp hb).1⟩).2,
          (hφB ⟨b, _⟩).mp (Finset.mem_erase.mp hb).2⟩
      · intro b1' _ b2' _ h; exact congrArg Subtype.val (φ.injective (Subtype.ext h))
      · intro y hy
        obtain ⟨hyne, hyB2⟩ := Finset.mem_erase.mp hy
        let x := φ.symm ⟨y, hyne⟩
        have hxB1 : x.1 ∈ B1 := (hφB x).mpr (by simp [x, hyB2])
        exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, hxB1⟩, by
          have hsub : (⟨x.1, x.2⟩ : ({b1}ᶜ : Set (Fin n))) = x := Subtype.ext rfl
          rw [hsub]; simp [x]⟩
    rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem hb2] at hB1e
    have hp1 : 1 ≤ B1.card := Finset.card_pos.mpr ⟨b1, hb1⟩
    have hp2 : 1 ≤ B2.card := Finset.card_pos.mpr ⟨b2, hb2⟩
    omega
  -- Define X1 and X2
  let X1 : Finset (Fin n) := C1.filter (fun c => ∀ b ∈ B1, b ≠ b1 → G1.Adj c b)
  let X2 : Finset (Fin n) := C2.filter (fun c => ∀ b ∈ B2, b ≠ b2 → G2.Adj c b)
  have hφX : ∀ x : ({b1}ᶜ : Set (Fin n)), x.1 ∈ X1 ↔ (φ x).1 ∈ X2 := by
    intro x
    simp only [X1, X2, Finset.mem_filter, hφC x]
    constructor
    · rintro ⟨hxC, hdom⟩
      refine ⟨hxC, fun b hbB2 hbne => ?_⟩
      let u := φ.symm ⟨b, hbne⟩
      have huB1 : u.1 ∈ B1 := (hφB u).mpr (by simp [u, hbB2])
      have hadj : G1.Adj x.1 u.1 := hdom u.1 huB1 u.2
      have hmap := φ.map_rel_iff.mpr hadj
      simpa [u] using hmap
    · rintro ⟨hyC, hdom⟩
      refine ⟨hyC, fun b hbB1 hbne => ?_⟩
      let y := φ ⟨b, hbne⟩
      have hyB2 : y.1 ∈ B2 := (hφB ⟨b, hbne⟩).mp hbB1
      have hadj : G2.Adj (φ x).1 y.1 := hdom y.1 hyB2 y.2
      exact φ.map_rel_iff.mp hadj
  -- Degree threshold separates N(b_i) ∩ C_i from N(b_i) ∩ B_i!
  have hdeg_ge_C1 : ∀ c ∈ C1, G1.Adj b1 c → B1.card + C1.card ≤ G1.degree c := by
    intro c hc hbc
    have hsplit := cleanSep_deg_split hsep1 hc
    obtain ⟨a, haA, hca⟩ := hA1 c hc
    have hApos : 1 ≤ (G1.neighborFinset c ∩ A1).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hca, haA⟩⟩
    have hBall : G1.neighborFinset c ∩ B1 = B1 := by
      ext b; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
      intro hb; by_cases h : b = b1
      · exact h ▸ hbc.symm
      · exact hdom1 c hc hbc b hb h
    rw [hBall] at hsplit
    have hcpos : 1 ≤ C1.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have hdeg_lt_B1 : ∀ u ∈ B1, G1.degree u < B1.card + C1.card := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G1.neighborFinset u ⊆ B1.erase u ∪ C1 := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hcov := hsep1.2.2.2.1.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hcov
      rcases hcov with (hxA | hxC) | hxB
      · exact (hsep1.2.2.2.2.1 x hxA u hu hx.symm).elim
      · exact Finset.mem_union_right _ hxC
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G1.ne_of_adj hx).symm, hxB⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (B1.erase u) C1
    rw [Finset.card_erase_of_mem hu] at hun
    have hbpos : 1 ≤ B1.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hdeg_ge_C2 : ∀ c ∈ C2, G2.Adj b2 c → B2.card + C2.card ≤ G2.degree c := by
    intro c hc hbc
    have hsplit := cleanSep_deg_split hsep2 hc
    obtain ⟨a, haA, hca⟩ := hA2 c hc
    have hApos : 1 ≤ (G2.neighborFinset c ∩ A2).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hca, haA⟩⟩
    have hBall : G2.neighborFinset c ∩ B2 = B2 := by
      ext b; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
      intro hb; by_cases h : b = b2
      · exact h ▸ hbc.symm
      · exact hdom2 c hc hbc b hb h
    rw [hBall] at hsplit
    have hcpos : 1 ≤ C2.card := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have hdeg_lt_B2 : ∀ u ∈ B2, G2.degree u < B2.card + C2.card := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G2.neighborFinset u ⊆ B2.erase u ∪ C2 := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have hcov := hsep2.2.2.2.1.symm ▸ Finset.mem_univ x
      simp only [Finset.mem_union] at hcov
      rcases hcov with (hxA | hxC) | hxB
      · exact (hsep2.2.2.2.2.1 x hxA u hu hx.symm).elim
      · exact Finset.mem_union_right _ hxC
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G2.ne_of_adj hx).symm, hxB⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (B2.erase u) C2
    rw [Finset.card_erase_of_mem hu] at hun
    have hbpos : 1 ≤ B2.card := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  -- Clean non-dependent equality directly!
  have hnbX_eq : ∀ d : ℕ,
      (X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d + 1)).card =
      (X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d + 1)).card := by
    intro d
    by_cases hge : B1.card + C1.card ≤ d + 1
    · have he1 : X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d + 1) =
          (G1.neighborFinset b1).filter (fun u => G1.degree u = d + 1) := by
        ext c
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, X1]
        constructor
        · rintro ⟨_, hbc, hd⟩; exact ⟨hbc, hd⟩
        · rintro ⟨hbc, hd⟩
          have hcC : c ∈ C1 := by
            have hcov := hsep1.2.2.2.1.symm ▸ Finset.mem_univ c
            simp only [Finset.mem_union] at hcov
            rcases hcov with (hcA | hcC) | hcB
            · exact (hsep1.2.2.2.2.1 c hcA b1 hb1 hbc.symm).elim
            · exact hcC
            · have := hdeg_lt_B1 c hcB; omega
          exact ⟨⟨hcC, hdom1 c hcC hbc⟩, hbc, hd⟩
      have he2 : X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d + 1) =
          (G2.neighborFinset b2).filter (fun u => G2.degree u = d + 1) := by
        ext c
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, X2]
        constructor
        · rintro ⟨_, hbc, hd⟩; exact ⟨hbc, hd⟩
        · rintro ⟨hbc, hd⟩
          have hcC : c ∈ C2 := by
            have hcov := hsep2.2.2.2.1.symm ▸ Finset.mem_univ c
            simp only [Finset.mem_union] at hcov
            rcases hcov with (hcA | hcC) | hcB
            · exact (hsep2.2.2.2.2.1 c hcA b2 hb2 hbc.symm).elim
            · exact hcC
            · have := hdeg_lt_B2 c hcB; omega
          exact ⟨⟨hcC, hdom2 c hcC hbc⟩, hbc, hd⟩
      rw [he1, he2, hnbdeg (d + 1)]
    · have he1 : X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d + 1) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, X1]
        rintro ⟨⟨hcC, _⟩, hbc, hd⟩
        have := hdeg_ge_C1 c hcC hbc; omega
      have he2 : X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d + 1) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, X2]
        rintro ⟨⟨hcC, _⟩, hbc, hd⟩
        have := hdeg_ge_C2 c hcC hbc; omega
      rw [he1, he2]
  -- Initial restriction ψ0 : (A1 ∪ C1) ≃ (A2 ∪ C2)
  let toAC2 : {x : Fin n // x ∈ A1 ∪ C1} → {y : Fin n // y ∈ A2 ∪ C2} := fun x =>
    ⟨(φ ⟨x.1, hnotB1 x.1 x.2⟩).1, by
      rcases Finset.mem_union.mp x.2 with hA | hC
      · exact Finset.mem_union_left _ ((hφA ⟨x.1, _⟩).mp hA)
      · exact Finset.mem_union_right _ ((hφC ⟨x.1, _⟩).mp hC)⟩
  let toAC1 : {y : Fin n // y ∈ A2 ∪ C2} → {x : Fin n // x ∈ A1 ∪ C1} := fun y =>
    ⟨(φ.symm ⟨y.1, hnotB2 y.1 y.2⟩).1, by
      rcases Finset.mem_union.mp y.2 with hA | hC
      · exact Finset.mem_union_left _ ((hφA (φ.symm ⟨y.1, _⟩)).mpr (by simp [hA]))
      · exact Finset.mem_union_right _ ((hφC (φ.symm ⟨y.1, _⟩)).mpr (by simp [hC]))⟩
  let ψ0 : {x : Fin n // x ∈ A1 ∪ C1} ≃ {y : Fin n // y ∈ A2 ∪ C2} :=
    { toFun := toAC2
      invFun := toAC1
      left_inv := fun x => Subtype.ext (by
        dsimp only [toAC1, toAC2]
        have : (⟨(φ ⟨x.1, hnotB1 x.1 x.2⟩).1, _⟩ : ({b2}ᶜ : Set (Fin n))) = φ ⟨x.1, hnotB1 x.1 x.2⟩ := Subtype.ext rfl
        rw [this, φ.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        dsimp only [toAC1, toAC2]
        have : (⟨(φ.symm ⟨y.1, hnotB2 y.1 y.2⟩).1, _⟩ : ({b1}ᶜ : Set (Fin n))) = φ.symm ⟨y.1, hnotB2 y.1 y.2⟩ := Subtype.ext rfl
        rw [this, φ.apply_symm_apply]) }
  -- Induct on number of annotation mismatches in C1
  suffices h : ∀ k : ℕ, ∀ ψ : {x : Fin n // x ∈ A1 ∪ C1} ≃ {y : Fin n // y ∈ A2 ∪ C2},
      (∀ x y, G1.Adj x.1 y.1 ↔ G2.Adj (ψ x).1 (ψ y).1) →
      (∀ x, x.1 ∈ C1 ↔ (ψ x).1 ∈ C2) →
      (∀ x, x.1 ∈ X1 ↔ (ψ x).1 ∈ X2) →
      (∀ x : {x : Fin n // x ∈ A1 ∪ C1}, x.1 ∈ C1 →
        (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨x.1, hnotB1 x.1 x.2⟩ =
        (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨(ψ x).1, hnotB2 (ψ x).1 (ψ x).2⟩) →
      (C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ ⟨c, hc⟩).1)).card ≤ k →
      AnnotIso G1 G2 A1 C1 A2 C2 by
    refine h C1.card ψ0 ?_ ?_ ?_ ?_ (Finset.card_filter_le _ _)
    · intro x y; exact (φ.map_rel_iff (a := ⟨x.1, hnotB1 x.1 x.2⟩) (b := ⟨y.1, hnotB1 y.1 y.2⟩)).symm
    · intro x; exact hφC ⟨x.1, hnotB1 x.1 x.2⟩
    · intro x; exact hφX ⟨x.1, hnotB1 x.1 x.2⟩
    · intro x _; exact (φ.degree_eq ⟨x.1, hnotB1 x.1 x.2⟩).symm
  intro k
  induction k with
  | zero =>
    intro ψ hψ_adj hψ_C _ _ h0
    refine ⟨ψ, hψ_adj, hψ_C, fun x hxC => ?_⟩
    by_contra hne
    have hmem : x.1 ∈ C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ ⟨c, hc⟩).1) :=
      Finset.mem_filter.mpr ⟨hxC, x.2, hne⟩
    have hpos := Finset.card_pos.mpr ⟨x.1, hmem⟩
    omega
  | succ k ih =>
    intro ψ hψ_adj hψ_C hψ_X hψ_del hle
    let S := C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ ⟨c, hc⟩).1)
    by_cases hS : S.card = 0
    · exact ih ψ hψ_adj hψ_C hψ_X hψ_del (by change S.card ≤ k; omega)
    · obtain ⟨c0, hc0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨hc0C, hc0AC, hne0⟩ := Finset.mem_filter.mp hc0S
      have hdel0 := hψ_del ⟨c0, hc0AC⟩ hc0C
      have hd1 := degree_induce_compl G1 b1 ⟨c0, hnotB1 c0 hc0AC⟩
      have hd2 := degree_induce_compl G2 b2 ⟨(ψ ⟨c0, hc0AC⟩).1, hnotB2 _ (ψ ⟨c0, hc0AC⟩).2⟩
      dsimp only at hdel0 hd1 hd2
      let d0 := (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c0, hnotB1 c0 hc0AC⟩
      -- Either (G1.Adj b1 c0 ∧ ¬ G2.Adj b2 (ψ c0)) or vice versa; in BOTH cases c0 ∈ X1!
      have hc0X : c0 ∈ X1 := by
        by_cases h1 : G1.Adj b1 c0
        · exact Finset.mem_filter.mpr ⟨hc0C, hdom1 c0 hc0C h1⟩
        · have h2 : G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 := by
            by_contra h2; rw [if_neg h1] at hd1; rw [if_neg h2] at hd2; omega
          have hyX : (ψ ⟨c0, hc0AC⟩).1 ∈ X2 :=
            Finset.mem_filter.mpr ⟨(hψ_C ⟨c0, hc0AC⟩).mp hc0C, hdom2 _ ((hψ_C ⟨c0, hc0AC⟩).mp hc0C) h2⟩
          exact (hψ_X ⟨c0, hc0AC⟩).mpr hyX
      have hy0X : (ψ ⟨c0, hc0AC⟩).1 ∈ X2 := (hψ_X ⟨c0, hc0AC⟩).mp hc0X
      -- Helper: for any x ∈ X1, deg_{G1-b1}(x) = d0 ↔ (G1.Adj b1 x ∧ G1.degree x = d0 + 1) ∨ (¬ G1.Adj b1 x ∧ G1.degree x = d0)
      let P1 : Finset (Fin n) := X1.filter (fun c =>
        (G1.Adj b1 c ∧ G1.degree c = d0 + 1) ∨ (¬ G1.Adj b1 c ∧ G1.degree c = d0))
      let P2 : Finset (Fin n) := X2.filter (fun c =>
        (G2.Adj b2 c ∧ G2.degree c = d0 + 1) ∨ (¬ G2.Adj b2 c ∧ G2.degree c = d0))
      have hmemP1 : ∀ (c : Fin n) (hc : c ∈ A1 ∪ C1), c ∈ P1 ↔
          c ∈ X1 ∧ (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c, hnotB1 c hc⟩ = d0 := by
        intro c hc
        simp only [P1, Finset.mem_filter]
        rw [degree_induce_compl]; dsimp only
        constructor
        · rintro ⟨hcX, ⟨hbc, hd⟩ | ⟨hnb, hd⟩⟩
          · rw [if_pos hbc]; exact ⟨hcX, by omega⟩
          · rw [if_neg hnb]; exact ⟨hcX, hd⟩
        · rintro ⟨hcX, hd⟩
          by_cases hbc : G1.Adj b1 c
          · rw [if_pos hbc] at hd
            have hpos : 1 ≤ G1.degree c := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc.symm⟩
            exact ⟨hcX, Or.inl ⟨hbc, by omega⟩⟩
          · rw [if_neg hbc] at hd
            exact ⟨hcX, Or.inr ⟨hbc, hd⟩⟩
      have hmemP2 : ∀ (c : Fin n) (hc : c ∈ A2 ∪ C2), c ∈ P2 ↔
          c ∈ X2 ∧ (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨c, hnotB2 c hc⟩ = d0 := by
        intro c hc
        simp only [P2, Finset.mem_filter]
        rw [degree_induce_compl]; dsimp only
        constructor
        · rintro ⟨hcX, ⟨hbc, hd⟩ | ⟨hnb, hd⟩⟩
          · rw [if_pos hbc]; exact ⟨hcX, by omega⟩
          · rw [if_neg hnb]; exact ⟨hcX, hd⟩
        · rintro ⟨hcX, hd⟩
          by_cases hbc : G2.Adj b2 c
          · rw [if_pos hbc] at hd
            have hpos : 1 ≤ G2.degree c := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr hbc.symm⟩
            exact ⟨hcX, Or.inl ⟨hbc, by omega⟩⟩
          · rw [if_neg hbc] at hd
            exact ⟨hcX, Or.inr ⟨hbc, hd⟩⟩
      have hψP : ∀ (x : {x : Fin n // x ∈ A1 ∪ C1}), x.1 ∈ P1 ↔ (ψ x).1 ∈ P2 := by
        intro x
        rw [hmemP1 x.1 x.2, hmemP2 (ψ x).1 (ψ x).2]
        constructor
        · rintro ⟨hxX, hd⟩
          have hxC : x.1 ∈ C1 := (Finset.mem_filter.mp hxX).1
          exact ⟨(hψ_X x).mp hxX, (hψ_del x hxC).symm.trans hd⟩
        · rintro ⟨hyX, hd⟩
          have hxX : x.1 ∈ X1 := (hψ_X x).mpr hyX
          have hxC : x.1 ∈ C1 := (Finset.mem_filter.mp hxX).1
          exact ⟨hxX, (hψ_del x hxC).trans hd⟩
      have hP1_nb : (P1.filter (fun c => G1.Adj b1 c)).card = (P2.filter (fun c => G2.Adj b2 c)).card := by
        have he1 : P1.filter (fun c => G1.Adj b1 c) = X1.filter (fun c => G1.Adj b1 c ∧ G1.degree c = d0 + 1) := by
          ext c; simp only [P1, Finset.mem_filter]; tauto
        have he2 : P2.filter (fun c => G2.Adj b2 c) = X2.filter (fun c => G2.Adj b2 c ∧ G2.degree c = d0 + 1) := by
          ext c; simp only [P2, Finset.mem_filter]; tauto
        rw [he1, he2, hnbX_eq d0]
      -- Count mismatches of both signs inside P1
      let M10 := P1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.Adj b1 c ∧ ¬ G2.Adj b2 (ψ ⟨c, hc⟩).1)
      let M01 := P1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, ¬ G1.Adj b1 c ∧ G2.Adj b2 (ψ ⟨c, hc⟩).1)
      have hM_eq : M10.card = M01.card := by
        let M11 := P1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.Adj b1 c ∧ G2.Adj b2 (ψ ⟨c, hc⟩).1)
        have hL : (P1.filter (fun c => G1.Adj b1 c)).card = M10.card + M11.card := by
          have hun : P1.filter (fun c => G1.Adj b1 c) = M10 ∪ M11 := by
            ext c; rw [Finset.mem_union]; simp only [M10, M11, Finset.mem_filter]
            constructor
            · rintro ⟨hcP, hbc⟩
              have hcAC : c ∈ A1 ∪ C1 := Finset.mem_union_right _ (Finset.mem_filter.mp (Finset.mem_filter.mp hcP).1).1
              by_cases h2 : G2.Adj b2 (ψ ⟨c, hcAC⟩).1
              · right; exact ⟨hcP, hcAC, hbc, h2⟩
              · left; exact ⟨hcP, hcAC, hbc, h2⟩
            · rintro (⟨hcP, _, hbc, _⟩ | ⟨hcP, _, hbc, _⟩) <;> exact ⟨hcP, hbc⟩
          have hd : Disjoint M10 M11 := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [M10, M11, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, hc1, _, hna⟩; rcases h2 with ⟨_, hc2, _, ha⟩
            exact hna ha
          rw [hun, Finset.card_union_of_disjoint hd]
        have hR : (P2.filter (fun c => G2.Adj b2 c)).card = M01.card + M11.card := by
          have hbij : (P2.filter (fun c => G2.Adj b2 c)).card = (M01 ∪ M11).card := by
            refine (Finset.card_bij (fun c hc => (ψ ⟨c, Finset.mem_union_right _ (Finset.mem_filter.mp (Finset.mem_filter.mp (by
              rcases Finset.mem_union.mp hc with h | h <;> exact (Finset.mem_filter.mp h).1)).1).1⟩).1) ?_ ?_ ?_).symm
            · intro c hc
              rcases Finset.mem_union.mp hc with h | h
              · obtain ⟨hcP, hcAC, _, h2⟩ := Finset.mem_filter.mp h
                exact Finset.mem_filter.mpr ⟨(hψP ⟨c, hcAC⟩).mp hcP, h2⟩
              · obtain ⟨hcP, hcAC, _, h2⟩ := Finset.mem_filter.mp h
                exact Finset.mem_filter.mpr ⟨(hψP ⟨c, hcAC⟩).mp hcP, h2⟩
            · intro c1 _ c2 _ h; exact congrArg Subtype.val (ψ.injective (Subtype.ext h))
            · intro y hy
              obtain ⟨hyP, hyb2⟩ := Finset.mem_filter.mp hy
              have hyAC : y ∈ A2 ∪ C2 := Finset.mem_union_right _ (Finset.mem_filter.mp (Finset.mem_filter.mp hyP).1).1
              let x := ψ.symm ⟨y, hyAC⟩
              have hxP : x.1 ∈ P1 := (hψP x).mpr (by simp [x, hyP])
              refine ⟨x.1, ?_, by simp [x]⟩
              by_cases h1 : G1.Adj b1 x.1
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxP, x.2, h1, by simp [x, hyb2]⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxP, x.2, h1, by simp [x, hyb2]⟩)
          have hd : Disjoint M01 M11 := by
            rw [Finset.disjoint_left]; intro c h1 h2
            simp only [M01, M11, Finset.mem_filter] at h1 h2
            rcases h1 with ⟨_, _, hna, _⟩; rcases h2 with ⟨_, _, ha, _⟩
            exact hna ha
          rw [hbij, Finset.card_union_of_disjoint hd]
        omega
      -- Find opposite-sign mismatch c1 in P1!
      have hc0P : c0 ∈ P1 := (hmemP1 c0 hc0AC).mpr ⟨hc0X, rfl⟩
      obtain ⟨c1, hc1P, hc1AC, hpair⟩ : ∃ c1 ∈ P1, ∃ hc1AC : c1 ∈ A1 ∪ C1,
          (G1.Adj b1 c0 ∧ ¬ G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 ∧ ¬ G1.Adj b1 c1 ∧ G2.Adj b2 (ψ ⟨c1, hc1AC⟩).1) ∨
          (¬ G1.Adj b1 c0 ∧ G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 ∧ G1.Adj b1 c1 ∧ ¬ G2.Adj b2 (ψ ⟨c1, hc1AC⟩).1) := by
        by_cases h1 : G1.Adj b1 c0
        · have h2 : ¬ G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 := by
            intro h2; rw [if_pos h1] at hd1; rw [if_pos h2] at hd2
            have hp1 : 1 ≤ G1.degree c0 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr h1.symm⟩
            have hp2 : 1 ≤ G2.degree (ψ ⟨c0, hc0AC⟩).1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr h2.symm⟩
            omega
          have hpos : 0 < M01.card := by
            rw [← hM_eq]; exact Finset.card_pos.mpr ⟨c0, Finset.mem_filter.mpr ⟨hc0P, hc0AC, h1, h2⟩⟩
          obtain ⟨c1, hc1M⟩ := Finset.card_pos.mp hpos
          obtain ⟨hc1P, hc1AC, h1', h2'⟩ := Finset.mem_filter.mp hc1M
          exact ⟨c1, hc1P, hc1AC, Or.inl ⟨h1, h2, h1', h2'⟩⟩
        · have h2 : G2.Adj b2 (ψ ⟨c0, hc0AC⟩).1 := by
            by_contra h2; rw [if_neg h1] at hd1; rw [if_neg h2] at hd2; omega
          have hpos : 0 < M10.card := by
            rw [hM_eq]; exact Finset.card_pos.mpr ⟨c0, Finset.mem_filter.mpr ⟨hc0P, hc0AC, h1, h2⟩⟩
          obtain ⟨c1, hc1M⟩ := Finset.card_pos.mp hpos
          obtain ⟨hc1P, hc1AC, h1', h2'⟩ := Finset.mem_filter.mp hc1M
          exact ⟨c1, hc1P, hc1AC, Or.inr ⟨h1, h2, h1', h2'⟩⟩
      -- Now swap y0 = ψ(c0) and y1 = ψ(c1) in G2[A2 ∪ C2]!
      let y0 := ψ ⟨c0, hc0AC⟩
      let y1 := ψ ⟨c1, hc1AC⟩
      have hy0P : y0.1 ∈ P2 := (hψP ⟨c0, hc0AC⟩).mp hc0P
      have hy1P : y1.1 ∈ P2 := (hψP ⟨c1, hc1AC⟩).mp hc1P
      have hy0X' : y0.1 ∈ X2 := ((hmemP2 y0.1 y0.2).mp hy0P).1
      have hy1X' : y1.1 ∈ X2 := ((hmemP2 y1.1 y1.2).mp hy1P).1
      have hy0C' : y0.1 ∈ C2 := (Finset.mem_filter.mp hy0X').1
      have hy1C' : y1.1 ∈ C2 := (Finset.mem_filter.mp hy1X').1
      have hdel_y : (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y0.1, hnotB2 y0.1 y0.2⟩ =
                    (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y1.1, hnotB2 y1.1 y1.2⟩ :=
        (((hmemP2 y0.1 y0.2).mp hy0P).2).trans (((hmemP2 y1.1 y1.2).mp hy1P).2).symm
      have hA2_card_eq : (G2.neighborFinset y0.1 ∩ A2).card = (G2.neighborFinset y1.1 ∩ A2).card := by
        have s0 := cleanSep_deg_del_split hsep2 hb2 hy0C' (Finset.mem_filter.mp hy0X').2
        have s1 := cleanSep_deg_del_split hsep2 hb2 hy1C' (Finset.mem_filter.mp hy1X').2
        omega
      have hA2_nb_eq : G2.neighborFinset y0.1 ∩ A2 = G2.neighborFinset y1.1 ∩ A2 := by
        rcases (hsep2.2.2.2.2.2.2 y0.1 hy0C' y1.1 hy1C').1 with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub (by omega)
        · exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      let ψ' := ψ.trans (Equiv.swap y0 y1)
      have hswap_adj : ∀ u v : {y : Fin n // y ∈ A2 ∪ C2},
          G2.Adj u.1 v.1 ↔ G2.Adj (Equiv.swap y0 y1 u).1 (Equiv.swap y0 y1 v).1 := by
        have htwin : ∀ z : {y : Fin n // y ∈ A2 ∪ C2}, z ≠ y0 → z ≠ y1 →
            (G2.Adj y0.1 z.1 ↔ G2.Adj y1.1 z.1) := by
          intro z hz0 hz1
          by_cases hzC : z.1 ∈ C2
          · exact ⟨fun _ => hsep2.2.2.2.2.2.1 y1.1 hy1C' z.1 hzC (fun h => hz1 (Subtype.ext h.symm)),
                   fun _ => hsep2.2.2.2.2.2.1 y0.1 hy0C' z.1 hzC (fun h => hz0 (Subtype.ext h.symm))⟩
          · have hzA : z.1 ∈ A2 := by have := z.2; simp only [Finset.mem_union] at this; tauto
            have hiff : z.1 ∈ G2.neighborFinset y0.1 ∩ A2 ↔ z.1 ∈ G2.neighborFinset y1.1 ∩ A2 := by
              rw [hA2_nb_eq]
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hzA, and_true] at hiff
            exact hiff
        intro u v
        by_cases hu0 : u = y0
        · subst hu0; rw [Equiv.swap_apply_left]
          by_cases hv0 : v = y0
          · subst hv0; rw [Equiv.swap_apply_left]; simp
          · by_cases hv1 : v = y1
            · subst hv1; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
            · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]; exact htwin v hv0 hv1
        · by_cases hu1 : u = y1
          · subst hu1; rw [Equiv.swap_apply_right]
            by_cases hv0 : v = y0
            · subst hv0; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
            · by_cases hv1 : v = y1
              · subst hv1; rw [Equiv.swap_apply_right]; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]; exact (htwin v hv0 hv1).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1]
            by_cases hv0 : v = y0
            · subst hv0; rw [Equiv.swap_apply_left]
              exact ⟨fun h => (htwin u hu0 hu1 |>.mp h.symm).symm,
                     fun h => (htwin u hu0 hu1 |>.mpr h.symm).symm⟩
            · by_cases hv1 : v = y1
              · subst hv1; rw [Equiv.swap_apply_right]
                exact ⟨fun h => (htwin u hu0 hu1 |>.mpr h.symm).symm,
                       fun h => (htwin u hu0 hu1 |>.mp h.symm).symm⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]
      have hψ'_adj : ∀ x y, G1.Adj x.1 y.1 ↔ G2.Adj (ψ' x).1 (ψ' y).1 := fun x y =>
        (hψ_adj x y).trans (hswap_adj (ψ x) (ψ y))
      have hψ'_C : ∀ x, x.1 ∈ C1 ↔ (ψ' x).1 ∈ C2 := by
        intro x; rw [hψ_C x]; dsimp only [ψ', Equiv.trans_apply]
        by_cases h1 : ψ x = y0
        · rw [h1, Equiv.swap_apply_left]; simp [hy0C', hy1C']
        · by_cases h2 : ψ x = y1
          · rw [h2, Equiv.swap_apply_right]; simp [hy0C', hy1C']
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hψ'_X : ∀ x, x.1 ∈ X1 ↔ (ψ' x).1 ∈ X2 := by
        intro x; rw [hψ_X x]; dsimp only [ψ', Equiv.trans_apply]
        by_cases h1 : ψ x = y0
        · rw [h1, Equiv.swap_apply_left]; simp [hy0X', hy1X']
        · by_cases h2 : ψ x = y1
          · rw [h2, Equiv.swap_apply_right]; simp [hy0X', hy1X']
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hψ'_del : ∀ x : {x : Fin n // x ∈ A1 ∪ C1}, x.1 ∈ C1 →
          (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨x.1, hnotB1 x.1 x.2⟩ =
          (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨(ψ' x).1, hnotB2 (ψ' x).1 (ψ' x).2⟩ := by
        have hdeg_sub : ∀ u v : ({b2}ᶜ : Set (Fin n)), u.1 = v.1 →
            (G2.induce ({b2}ᶜ : Set (Fin n))).degree u = (G2.induce ({b2}ᶜ : Set (Fin n))).degree v :=
          fun u v h => congrArg (fun z => (G2.induce ({b2}ᶜ : Set (Fin n))).degree z) (Subtype.ext h)
        intro x hxC; rw [hψ_del x hxC]; dsimp only [ψ', Equiv.trans_apply]
        by_cases h1 : ψ x = y0
        · have h1' : (ψ x).1 = y0.1 := congrArg Subtype.val h1
          have h2' : (Equiv.swap y0 y1 (ψ x)).1 = y1.1 := congrArg Subtype.val (by rw [h1, Equiv.swap_apply_left])
          exact (hdeg_sub _ ⟨y0.1, hnotB2 y0.1 y0.2⟩ h1').trans (hdel_y.trans (hdeg_sub ⟨y1.1, hnotB2 y1.1 y1.2⟩ _ h2'.symm))
        · by_cases h2 : ψ x = y1
          · have h1' : (ψ x).1 = y1.1 := congrArg Subtype.val h2
            have h2' : (Equiv.swap y0 y1 (ψ x)).1 = y0.1 := congrArg Subtype.val (by rw [h2, Equiv.swap_apply_right])
            exact (hdeg_sub _ ⟨y1.1, hnotB2 y1.1 y1.2⟩ h1').trans (hdel_y.symm.trans (hdeg_sub ⟨y0.1, hnotB2 y0.1 y0.2⟩ _ h2'.symm))
          · exact hdeg_sub _ _ (congrArg (Subtype.val : {y : Fin n // y ∈ A2 ∪ C2} → Fin n) (Equiv.swap_apply_of_ne_of_ne h1 h2).symm)
      -- Show S' ⊆ S.erase c0!
      let S' := C1.filter (fun c => ∃ hc : c ∈ A1 ∪ C1, G1.degree c ≠ G2.degree (ψ' ⟨c, hc⟩).1)
      have hdeg_match0 : G1.degree c0 = G2.degree y1.1 := by
        have hd_y1 := degree_induce_compl G2 b2 ⟨y1.1, hnotB2 y1.1 y1.2⟩
        dsimp only at hd_y1
        have hdeq : (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c0, hnotB1 c0 hc0AC⟩ =
                    (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y1.1, hnotB2 y1.1 y1.2⟩ :=
          hdel0.trans hdel_y
        rcases hpair with ⟨ha1, _, _, ha2'⟩ | ⟨hna1, _, _, hna2'⟩
        · rw [if_pos ha1] at hd1; rw [if_pos ha2'] at hd_y1
          have hp1 : 1 ≤ G1.degree c0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1.symm⟩
          have hp2 : 1 ≤ G2.degree y1.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2'.symm⟩
          omega
        · rw [if_neg hna1] at hd1; rw [if_neg hna2'] at hd_y1; omega
      have hdeg_match1 : G1.degree c1 = G2.degree y0.1 := by
        have hd_c1 := degree_induce_compl G1 b1 ⟨c1, hnotB1 c1 hc1AC⟩
        dsimp only at hd_c1
        have hdeq : (G1.induce ({b1}ᶜ : Set (Fin n))).degree ⟨c1, hnotB1 c1 hc1AC⟩ =
                    (G2.induce ({b2}ᶜ : Set (Fin n))).degree ⟨y0.1, hnotB2 y0.1 y0.2⟩ :=
          (((hmemP1 c1 hc1AC).mp hc1P).2).trans hdel0
        dsimp only [y0] at hdeq hd2 ⊢
        rcases hpair with ⟨_, hna2, hna1', _⟩ | ⟨_, ha2, ha1', _⟩
        · rw [if_neg hna1'] at hd_c1; rw [if_neg hna2] at hd2; omega
        · rw [if_pos ha1'] at hd_c1; rw [if_pos ha2] at hd2
          have hp1 : 1 ≤ G1.degree c1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha1'.symm⟩
          have hp2 : 1 ≤ G2.degree y0.1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha2.symm⟩
          dsimp only [y0] at hp2
          omega
      have hsub : S' ⊆ S.erase c0 := by
        intro c hcS'
        obtain ⟨hcC, hcAC, hne'⟩ := Finset.mem_filter.mp hcS'
        have hc_ne0 : c ≠ c0 := by
          intro h; subst h; apply hne'
          have : ψ' ⟨c, hcAC⟩ = y1 := by
            dsimp only [ψ', Equiv.trans_apply]
            have : ψ ⟨c, hcAC⟩ = y0 := rfl
            rw [this, Equiv.swap_apply_left]
          rw [this]; exact hdeg_match0
        have hc_ne1 : c ≠ c1 := by
          intro h; subst h; apply hne'
          have : ψ' ⟨c, hcAC⟩ = y0 := by
            dsimp only [ψ', Equiv.trans_apply]
            have : ψ ⟨c, hcAC⟩ = y1 := rfl
            rw [this, Equiv.swap_apply_right]
          rw [this]; exact hdeg_match1
        refine Finset.mem_erase.mpr ⟨hc_ne0, Finset.mem_filter.mpr ⟨hcC, hcAC, ?_⟩⟩
        have h1 : ψ ⟨c, hcAC⟩ ≠ y0 := fun h => hc_ne0 (congrArg Subtype.val (ψ.injective h))
        have h2 : ψ ⟨c, hcAC⟩ ≠ y1 := fun h => hc_ne1 (congrArg Subtype.val (ψ.injective h))
        have hfix : ψ' ⟨c, hcAC⟩ = ψ ⟨c, hcAC⟩ := by
          dsimp only [ψ', Equiv.trans_apply]; exact Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [hfix] at hne'; exact hne'
      have hlt : S'.card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc0S] at h1
        change S.card ≤ k + 1 at hle
        omega
      exact ih ψ' hψ'_adj hψ'_C hψ'_X hψ'_del hlt


/- ### Section 5: Isomorphism Invariance & HKOS Section 6 (Flank Size Reconstruction) -/

section IsoAndSec6

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
lemma pMaxDeg_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    pMaxDeg G1 = pMaxDeg G2 := by
  by_cases hV : (Finset.univ : Finset V).Nonempty
  · have hW : (Finset.univ : Finset W).Nonempty := by
      obtain ⟨v, _⟩ := hV; exact ⟨f v, Finset.mem_univ _⟩
    simp only [pMaxDeg, dif_pos hV, dif_pos hW]
    congr 1
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨f v, f.degree_eq v⟩
    · rintro ⟨w, rfl⟩; exact ⟨f.symm w, by rw [← f.degree_eq, f.apply_symm_apply]⟩
  · have hW : ¬ (Finset.univ : Finset W).Nonempty := by
      rintro ⟨w, _⟩; exact hV ⟨f.symm w, Finset.mem_univ _⟩
    simp [pMaxDeg, hV, hW]

omit [DecidableEq V] [DecidableEq W] in
lemma mem_pVmax_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (v : V) :
    v ∈ pVmax G1 ↔ f v ∈ pVmax G2 := by
  simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, pMaxDeg_iso f, f.degree_eq v]

lemma mem_pClosedNbhd_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (u x : V) :
    x ∈ pClosedNbhd G1 u ↔ f x ∈ pClosedNbhd G2 (f u) := by
  rw [mem_pClosedNbhd, mem_pClosedNbhd, f.injective.eq_iff, f.map_rel_iff]

lemma mem_pClosedNbhdSet_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2)
    (S : Finset V) (x : V) :
    x ∈ pClosedNbhdSet G1 S ↔ f x ∈ pClosedNbhdSet G2 (S.image f) := by
  simp only [mem_pClosedNbhdSet, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨f s, ⟨s, hs, rfl⟩, ?_⟩
    rcases h with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr (f.map_rel_iff.mpr hadj)
  · rintro ⟨y, ⟨s, hs, rfl⟩, h⟩
    refine ⟨s, hs, ?_⟩
    rcases h with heq | hadj
    · exact Or.inl (f.injective heq)
    · exact Or.inr (f.map_rel_iff.mp hadj)

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma pIsInducedPath_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (L : List V) :
    PIsInducedPath G1 L ↔ PIsInducedPath G2 (L.map f) := by
  simp only [PIsInducedPath, List.nodup_map_iff f.injective, List.length_map, List.getElem_map]
  constructor
  · rintro ⟨hn, ha, hnc⟩
    exact ⟨hn, fun i hi => f.map_rel_iff.mpr (ha i hi),
      fun i j hi hj hij h => hnc i j hi hj hij (f.map_rel_iff.mp h)⟩
  · rintro ⟨hn, ha, hnc⟩
    exact ⟨hn, fun i hi => f.map_rel_iff.mp (ha i hi),
      fun i j hi hj hij h => hnc i j hi hj hij (f.map_rel_iff.mpr h)⟩

omit [DecidableEq V] in
lemma mem_pCoat_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (S : Finset V) (x : V) :
    x ∈ pCoat G1 S ↔ f x ∈ pCoat G2 (S.image f) := by
  simp only [pCoat, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨L, hne, hL, hhd, hlt, hxL⟩
    refine ⟨L.map f, mt List.map_eq_nil_iff.mp hne, (pIsInducedPath_iso f L).mp hL, ?_, ?_,
      List.mem_map_of_mem hxL⟩
    · rw [List.head_map]; exact Finset.mem_image_of_mem _ hhd
    · rw [List.getLast_map]; exact Finset.mem_image_of_mem _ hlt
  · rintro ⟨M, hne, hM, hhd, hlt, hfxM⟩
    let L := M.map f.symm
    have hLne : L ≠ [] := mt List.map_eq_nil_iff.mp hne
    have hMmap : L.map f = M := by
      simp [L, List.map_map, Function.comp_def]
    refine ⟨L, hLne, (pIsInducedPath_iso f L).mpr (hMmap ▸ hM), ?_, ?_, ?_⟩
    · rw [List.head_map]
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hhd
      rw [← hs_eq, f.symm_apply_apply]; exact hs
    · rw [List.getLast_map]
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.mp hlt
      rw [← hs_eq, f.symm_apply_apply]; exact hs
    · have : f.symm (f x) ∈ L := List.mem_map_of_mem hfxM
      simpa using this

lemma mem_pSpan_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (S : Finset V) (v : V) :
    v ∈ pSpan G1 S ↔ f v ∈ pSpan G2 (S.image f) := by
  have hcoat : pCoat G2 (S.image f) = (pCoat G1 S).image f := by
    ext y
    constructor
    · intro hy
      have hx := (mem_pCoat_iso f S (f.symm y)).mpr (by simpa using hy)
      exact Finset.mem_image.mpr ⟨f.symm y, hx, f.apply_symm_apply y⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (mem_pCoat_iso f S x).mp hx
  simp only [pSpan, Finset.mem_filter, Finset.mem_univ, true_and, hcoat]
  constructor
  · intro h y hy
    have hx := (mem_pClosedNbhd_iso f v (f.symm y)).mpr (by simpa using hy)
    have h1 := (mem_pClosedNbhdSet_iso f (pCoat G1 S) (f.symm y)).mp (h hx)
    simpa using h1
  · intro h x hx
    have h1 := h ((mem_pClosedNbhd_iso f v x).mp hx)
    exact (mem_pClosedNbhdSet_iso f (pCoat G1 S) x).mpr h1

omit [DecidableEq V] in
lemma pVmax_image_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    (pVmax G1).image f = pVmax G2 := by
  ext y; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_pVmax_iso f x).mp hx
  · intro hy; exact ⟨f.symm y, (mem_pVmax_iso f (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩

lemma mem_pBulk_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (v : V) :
    v ∈ pBulk G1 ↔ f v ∈ pBulk G2 := by
  rw [pBulk, pBulk, ← pVmax_image_iso f]; exact mem_pSpan_iso f (pVmax G1) v

lemma pBulk_image_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    (pBulk G1).image f = pBulk G2 := by
  ext y; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_pBulk_iso f x).mp hx
  · intro hy; exact ⟨f.symm y, (mem_pBulk_iso f (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩

lemma pClosedNbhdSet_pBulk_card_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) :
    (pClosedNbhdSet G1 (pBulk G1)).card = (pClosedNbhdSet G2 (pBulk G2)).card := by
  rw [← pBulk_image_iso f]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx; exact (mem_pClosedNbhdSet_iso f (pBulk G1) x).mp hx
  · intro x1 _ x2 _ h; exact f.injective h
  · intro y hy
    exact ⟨f.symm y, (mem_pClosedNbhdSet_iso f (pBulk G1) (f.symm y)).mpr (by simpa using hy), f.apply_symm_apply y⟩

lemma mem_pFlankVerts_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2) (v : V) :
    v ∈ pFlankVerts G1 ↔ f v ∈ pFlankVerts G2 := by
  simp only [pFlankVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, ← pBulk_image_iso f]
  exact not_congr (mem_pClosedNbhdSet_iso f (pBulk G1) v)

lemma pSideEqv_iso {G1 : SimpleGraph V} {G2 : SimpleGraph W} (f : G1 ≃g G2)
    (S : Finset V) (u w : V) :
    pSideEqv G1 S u w ↔ pSideEqv G2 (S.image f) (f u) (f w) := by
  have hstep : ∀ a b : V, pSimStep G1 S a b ↔ pSimStep G2 (S.image f) (f a) (f b) := by
    intro a b
    simp only [pSimStep, mem_pClosedNbhdSet_iso f S]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      exact ⟨f z, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd_iso f a z).mp h1, (mem_pClosedNbhd_iso f b z).mp h2⟩⟩
    · rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      exact ⟨f.symm z, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd_iso f a (f.symm z)).mpr (by simpa using h1),
        (mem_pClosedNbhd_iso f b (f.symm z)).mpr (by simpa using h2)⟩⟩
  constructor
  · intro h
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ ((hstep a b).mp hab)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    suffices ∀ x y : W, pSideEqv G2 (S.image f) x y → pSideEqv G1 S (f.symm x) (f.symm y) by
      simpa using this (f u) (f w) h
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ((hstep (f.symm a) (f.symm b)).mpr ?_)
      simpa using hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/- #### HKOS Lemma 11 (`lem_connected_vmaxdeg`) -/

lemma lem_connected_vmaxdeg_i [Nonempty V] {G : SimpleGraph V} (I : PIntervalRep G)
    (hVconn : (G.induce (pVmax G : Set V)).Connected) :
    pClosedNbhdSet G (pBulk G) = pClosedNbhdSet G (pVmax G) := by
  rw [pBulk, pClosedNbhdSet_pSpan]
  apply Finset.Subset.antisymm
  · intro x hx
    rw [mem_pClosedNbhdSet] at hx
    obtain ⟨b, hbC, hbx⟩ := hx
    obtain ⟨_, L, hne, hL, hhd, hlt, hbL⟩ := Finset.mem_filter.mp hbC
    have hbd := lem_induced_path_maxdeg I hne hL hhd hlt hbL
    have hov := (mem_pClosedNbhd_overlap I b x).mp ((mem_pClosedNbhd G b x).mpr hbx)
    rw [pClosedNbhdSet_connected_iff I (pVmax_nonempty G) hVconn x]
    refine ⟨?_, ?_⟩
    · rcases min_cases (I.l (L.head hne)) (I.l (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact ⟨L.head hne, hhd, by linarith [hbd.1, hov.1]⟩
      · exact ⟨L.getLast hne, hlt, by linarith [hbd.1, hov.1]⟩
    · rcases max_cases (I.r (L.head hne)) (I.r (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact ⟨L.head hne, hhd, by linarith [hbd.2, hov.2]⟩
      · exact ⟨L.getLast hne, hlt, by linarith [hbd.2, hov.2]⟩
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (subset_pCoat G (pVmax G))

lemma lem_connected_vmaxdeg_ii {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n)
    (hmax : pMaxDeg (G.induce ({v}ᶜ : Set (Fin n))) = pMaxDeg G) :
    ∀ x : ({v}ᶜ : Set (Fin n)),
      x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n)))) →
      x.1 ∈ pClosedNbhdSet G (pBulk G) := by
  let Gv := G.induce ({v}ᶜ : Set (Fin n))
  have hVsub : ∀ y : ({v}ᶜ : Set (Fin n)), y ∈ pVmax Gv → y.1 ∈ pVmax G := by
    intro y hy
    have hdy : (G.induce ({v}ᶜ : Set (Fin n))).degree y = pMaxDeg G := (Finset.mem_filter.mp hy).2.trans hmax
    have hdel := degree_induce_compl G v y
    have hle := degree_le_pMaxDeg G y.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs at hdel <;> omega
  have hCsub : ∀ y : ({v}ᶜ : Set (Fin n)), y ∈ pCoat Gv (pVmax Gv) → y.1 ∈ pCoat G (pVmax G) := by
    intro y hy
    obtain ⟨_, L, hne, hL, hhd, hlt, hyL⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.map Subtype.val, mt List.map_eq_nil_iff.mp hne,
      ?_, ?_, ?_, List.mem_map_of_mem hyL⟩
    · refine ⟨(List.nodup_map_iff Subtype.val_injective).mpr hL.1, ?_, ?_⟩
      · intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]; exact hL.2.1 i hi
      · intro i j hi hj hij; simp only [List.length_map] at hi hj; simp only [List.getElem_map]
        exact hL.2.2 i j hi hj hij
    · rw [List.head_map]; exact hVsub _ hhd
    · rw [List.getLast_map]; exact hVsub _ hlt
  intro x hx
  rw [pBulk, pClosedNbhdSet_pSpan] at hx ⊢
  rw [mem_pClosedNbhdSet] at hx ⊢
  obtain ⟨y, hyC, hxy⟩ := hx
  refine ⟨y.1, hCsub y hyC, ?_⟩
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj

lemma lem_connected_vmaxdeg_ii_strict {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n)
    (hmax : pMaxDeg (G.induce ({v}ᶜ : Set (Fin n))) = pMaxDeg G)
    (hvN : v ∈ pClosedNbhdSet G (pBulk G)) :
    (pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n))))).card <
      (pClosedNbhdSet G (pBulk G)).card := by
  let Gv := G.induce ({v}ᶜ : Set (Fin n))
  have hle : (pClosedNbhdSet Gv (pBulk Gv)).card ≤ ((pClosedNbhdSet G (pBulk G)).erase v).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      exact Finset.mem_erase.mpr ⟨x.2, lem_connected_vmaxdeg_ii v hmax x hx⟩
    · intro x1 _ x2 _ h; exact Subtype.ext h
  rw [Finset.card_erase_of_mem hvN] at hle
  have hpos : 1 ≤ (pClosedNbhdSet G (pBulk G)).card := Finset.card_pos.mpr ⟨v, hvN⟩
  dsimp only [Gv] at hle
  omega

lemma lem_connected_vmaxdeg_iii {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (v : Fin n) (hvF : v ∈ pFlankVerts G) :
    pMaxDeg (G.induce ({v}ᶜ : Set (Fin n))) = pMaxDeg G ∧
    (∀ x : ({v}ᶜ : Set (Fin n)), x ∈ pVmax (G.induce ({v}ᶜ : Set (Fin n))) ↔ x.1 ∈ pVmax G) ∧
    (∀ x : ({v}ᶜ : Set (Fin n)),
      x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n)))) ↔
      x.1 ∈ pClosedNbhdSet G (pBulk G)) ∧
    (pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n))))).card =
      (pClosedNbhdSet G (pBulk G)).card := by
  let Gv := G.induce ({v}ᶜ : Set (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hvNotN : v ∉ pClosedNbhdSet G (pBulk G) := (Finset.mem_sdiff.mp hvF).2
  have hvNotN_coat : v ∉ pClosedNbhdSet G (pCoat G (pVmax G)) := by
    rwa [← pClosedNbhdSet_pSpan]
  have hvNotV : ∀ s ∈ pVmax G, s ≠ v ∧ ¬ G.Adj v s := by
    intro s hs
    have hsC : s ∈ pCoat G (pVmax G) := subset_pCoat G _ hs
    have hns : v ∉ pClosedNbhd G s := fun h => hvNotN_coat (Finset.mem_biUnion.mpr ⟨s, hsC, h⟩)
    rw [mem_pClosedNbhd] at hns
    push Not at hns
    exact ⟨hns.1.symm, fun h => hns.2 h.symm⟩
  have hmax : pMaxDeg Gv = pMaxDeg G := by
    apply le_antisymm
    · have hne : (Finset.univ : Finset ({v}ᶜ : Set (Fin n))).Nonempty := by
        obtain ⟨s, hs⟩ := pVmax_nonempty G
        exact ⟨⟨s, (hvNotV s hs).1⟩, Finset.mem_univ _⟩
      conv_lhs => simp only [pMaxDeg, dif_pos hne]
      rw [Finset.max'_le_iff]
      intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
      have hle := degree_le_pMaxDeg G x.1
      dsimp only [Gv]; rw [degree_induce_compl]
      split_ifs <;> omega
    · obtain ⟨s, hs⟩ := pVmax_nonempty G
      have hds : Gv.degree ⟨s, (hvNotV s hs).1⟩ = pMaxDeg G := by
        dsimp only [Gv]; rw [degree_induce_compl]; dsimp only
        rw [if_neg (hvNotV s hs).2]
        exact (Finset.mem_filter.mp hs).2
      rw [← hds]; exact degree_le_pMaxDeg Gv _
  have hViff : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ pVmax Gv ↔ x.1 ∈ pVmax G := by
    intro x; simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, hmax]
    dsimp only [Gv]; rw [degree_induce_compl]
    constructor
    · intro h
      have hle := degree_le_pMaxDeg G x.1
      split_ifs at h <;> omega
    · intro h
      have hna := (hvNotV x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).2
      rw [if_neg hna]; exact h
  have hCiff : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ pCoat Gv (pVmax Gv) ↔ x.1 ∈ pCoat G (pVmax G) := by
    intro x
    constructor
    · intro hx
      obtain ⟨_, L, hne, hL, hhd, hlt, hxL⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.map Subtype.val, mt List.map_eq_nil_iff.mp hne,
        ?_, ?_, ?_, List.mem_map_of_mem hxL⟩
      · refine ⟨(List.nodup_map_iff Subtype.val_injective).mpr hL.1, ?_, ?_⟩
        · intro i hi; simp only [List.length_map] at hi; simp only [List.getElem_map]; exact hL.2.1 i hi
        · intro i j hi hj hij; simp only [List.length_map] at hi hj; simp only [List.getElem_map]
          exact hL.2.2 i j hi hj hij
      · rw [List.head_map]; exact (hViff _).mp hhd
      · rw [List.getLast_map]; exact (hViff _).mp hlt
    · intro hx
      obtain ⟨_, L, hne, hL, hhd, hlt, hxL⟩ := Finset.mem_filter.mp hx
      -- No vertex of L equals v because every vertex of L is in pCoat G (pVmax G) ⊆ pClosedNbhdSet G (pCoat G (pVmax G))!
      have hv_not_L : ∀ z ∈ L, z ∈ ({v}ᶜ : Set (Fin n)) := by
        intro z hzL hzv
        have hzv' : z = v := hzv
        subst hzv'
        have hzC : z ∈ pCoat G (pVmax G) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, L, hne, hL, hhd, hlt, hzL⟩
        exact hvNotN_coat (Finset.mem_biUnion.mpr ⟨z, hzC, (mem_pClosedNbhd G z z).mpr (Or.inl rfl)⟩)
      let L' : List ({v}ᶜ : Set (Fin n)) := L.pmap (fun a ha => ⟨a, ha⟩) hv_not_L
      have hL'len : L'.length = L.length := List.length_pmap
      have hL'ne : L' ≠ [] := by intro h; exact hne (by have := congrArg List.length h; simp [hL'len] at this; exact this)
      have hL'get : ∀ i (hi : i < L'.length), (L'[i]).1 = L[i]'(by omega) := fun i hi => by
        dsimp only [L']; rw [List.getElem_pmap]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L', hL'ne, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_getElem]
          intro i j hij
          have h1 := congrArg Subtype.val hij
          rw [hL'get i.1 i.2, hL'get j.1 j.2] at h1
          have := (List.Nodup.getElem_inj_iff hL.1).mp h1
          exact Fin.ext this
        · intro i hi
          change G.Adj (L'[i]).1 (L'[i + 1]).1
          rw [hL'get i (by omega), hL'get (i + 1) hi]
          exact hL.2.1 i (by omega)
        · intro i j hi hj hij
          change ¬ G.Adj (L'[i]).1 (L'[j]).1
          rw [hL'get i hi, hL'get j hj]
          exact hL.2.2 i j (by omega) (by omega) hij
      · rw [hViff, List.head_eq_getElem_zero hL'ne, hL'get 0 (List.length_pos_of_ne_nil hL'ne)]
        rwa [← List.head_eq_getElem_zero hne]
      · rw [hViff, List.getLast_eq_getElem hL'ne, hL'get (L'.length - 1) (by have := List.length_pos_of_ne_nil hL'ne; omega)]
        simp only [hL'len]; rwa [← List.getLast_eq_getElem hne]
      · exact List.mem_pmap.mpr ⟨x.1, hxL, rfl⟩
  have hNiff : ∀ x : ({v}ᶜ : Set (Fin n)),
      x ∈ pClosedNbhdSet Gv (pBulk Gv) ↔ x.1 ∈ pClosedNbhdSet G (pBulk G) := by
    intro x
    rw [pBulk, pClosedNbhdSet_pSpan, pBulk, pClosedNbhdSet_pSpan]
    rw [mem_pClosedNbhdSet, mem_pClosedNbhdSet]
    constructor
    · rintro ⟨y, hy, hxy | hadj⟩
      · subst hxy; exact ⟨x.1, (hCiff x).mp hy, Or.inl rfl⟩
      · exact ⟨y.1, (hCiff y).mp hy, Or.inr hadj⟩
    · rintro ⟨c, hc, hcx⟩
      have hcv : c ≠ v := fun h => hvNotN_coat (Finset.mem_biUnion.mpr ⟨c, hc, (mem_pClosedNbhd G c v).mpr (Or.inl h.symm)⟩)
      refine ⟨⟨c, hcv⟩, (hCiff ⟨c, hcv⟩).mpr hc, ?_⟩
      rcases hcx with rfl | hadj
      · exact Or.inl (Subtype.ext rfl)
      · exact Or.inr hadj
  have hcard : (pClosedNbhdSet Gv (pBulk Gv)).card = (pClosedNbhdSet G (pBulk G)).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (hNiff x).mp hx
    · intro x1 _ x2 _ h; exact Subtype.ext h
    · intro u hu
      have huv : u ≠ v := fun h => hvNotN (h ▸ hu)
      exact ⟨⟨u, huv⟩, (hNiff ⟨u, huv⟩).mpr hu, rfl⟩
  exact ⟨hmax, hViff, hNiff, hcard⟩

end IsoAndSec6


/- ### Section 5b: HKOS Section 6 — Flank Recognizability, E, and Flank Sizes -/

lemma connected_induce_erase_simplicial {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) {v : Fin n}
    (hsimp : ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, u ≠ w → G.Adj u w) :
    (G.induce ({v}ᶜ : Set (Fin n))).Connected := by
  have hreach : ∀ a b : ({v}ᶜ : Set (Fin n)), (G.induce ({v}ᶜ : Set (Fin n))).Reachable a b := by
    intro a b
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a.1 b.1
    have hpath := p.isPath_of_length_eq_dist hp
    suffices ∀ (k : ℕ) (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v) (q : G.Walk x y),
        q.IsPath → q.length ≤ k → (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ by
      exact this p.length a.1 b.1 a.2 b.2 p hpath le_rfl
    intro k
    induction k with
    | zero =>
      intro x y hx hy q _ h0
      have hlen : q.length = 0 := by omega
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro x y hx hy q hq hle
      cases q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons _ u _ hxu q1 =>
        have hq1 : q1.IsPath := hq.of_cons
        rcases eq_or_ne u v with rfl | huv
        · cases q1 with
          | nil => exact (hy rfl).elim
          | @cons _ w _ hvw q2 =>
            have hwv : w ≠ u := G.ne_of_adj hvw |>.symm
            have hxw_ne : x ≠ w := by
              intro h; subst h
              have hmem : x ∈ (SimpleGraph.Walk.cons hvw q2).support := by simp
              have hnodup := hq.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.1 (List.mem_cons_of_mem u (by simp))
            have hxw : G.Adj x w :=
              hsimp x ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxu.symm)
                    w ((SimpleGraph.mem_neighborFinset _ _ _).mpr hvw) hxw_ne
            have hstep : (G.induce ({u}ᶜ : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨w, hwv⟩ :=
              SimpleGraph.Adj.reachable hxw
            exact hstep.trans (ih w y hwv hy q2 hq1.of_cons (by simp at hle; omega))
        · have hstep : (G.induce ({v}ᶜ : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨u, huv⟩ :=
            SimpleGraph.Adj.reachable hxu
          exact hstep.trans (ih u y huv hy q1 hq1 (by simp at hle; omega))
  have hne_v : Nonempty ({v}ᶜ : Set (Fin n)) := by
    by_cases hv0 : v = ⟨0, by omega⟩
    · exact ⟨⟨⟨1, by omega⟩, fun h => by rw [hv0] at h; exact Fin.mk.inj h |> Nat.one_ne_zero⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, Ne.symm hv0⟩⟩
  exact { preconnected := hreach, nonempty := hne_v }

lemma lem_flanks_nonempty_of_hyp {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hdeg3 : 3 ≤ pMaxDeg G)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    (pFlankVerts H).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hmax_eq : pMaxDeg G = pMaxDeg H := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := pVmax_nonempty G
      have hds : G.degree s = pMaxDeg G := (Finset.mem_filter.mp hs).2
      rw [← hds, hdeg s]; exact degree_le_pMaxDeg H (σ s)
    · obtain ⟨s, hs⟩ := pVmax_nonempty H
      have hds : H.degree s = pMaxDeg H := (Finset.mem_filter.mp hs).2
      have := hdeg (σ.symm s); rw [σ.apply_symm_apply] at this
      rw [← hds, ← this]; exact degree_le_pMaxDeg G (σ.symm s)
  -- Membership in N[Vmax] is preserved by σ!
  have hNV_iff : ∀ v : Fin n, v ∈ pClosedNbhdSet G (pVmax G) ↔ σ v ∈ pClosedNbhdSet H (pVmax H) := by
    intro v
    have hG : v ∈ pClosedNbhdSet G (pVmax G) ↔
        G.degree v = pMaxDeg G ∨ 0 < ((G.neighborFinset v).filter (fun u => G.degree u = pMaxDeg G)).card := by
      rw [mem_pClosedNbhdSet, Finset.card_pos]
      constructor
      · rintro ⟨s, hs, rfl | hsv⟩
        · left; exact (Finset.mem_filter.mp hs).2
        · right; exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hsv.symm,
            (Finset.mem_filter.mp hs).2⟩⟩
      · rintro (hd | ⟨s, hs⟩)
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩, Or.inl rfl⟩
        · obtain ⟨hvs, hds⟩ := Finset.mem_filter.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩,
            Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hvs).symm⟩
    have hH : σ v ∈ pClosedNbhdSet H (pVmax H) ↔
        H.degree (σ v) = pMaxDeg H ∨ 0 < ((H.neighborFinset (σ v)).filter (fun u => H.degree u = pMaxDeg H)).card := by
      rw [mem_pClosedNbhdSet, Finset.card_pos]
      constructor
      · rintro ⟨s, hs, heq | hsv⟩
        · left; rw [heq]; exact (Finset.mem_filter.mp hs).2
        · right; exact ⟨s, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hsv.symm,
            (Finset.mem_filter.mp hs).2⟩⟩
      · rintro (hd | ⟨s, hs⟩)
        · exact ⟨σ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, Or.inl rfl⟩
        · obtain ⟨hvs, hds⟩ := Finset.mem_filter.mp hs
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩,
            Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hvs).symm⟩
    rw [hG, hH, ← hdeg v, ← hmax_eq, hnbdeg v (pMaxDeg G)]
  -- f1 ∈ F1(G) ⇒ f1 ∉ N[Vmax G] ⇒ σ f1 ∉ N[Vmax H]
  obtain ⟨f1, hf1⟩ := hF1G
  obtain ⟨f2, hf2⟩ := hF2G
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hf1F : f1 ∈ pFlankVerts G := hflG.1.symm ▸ Finset.mem_union_left _ hf1
  have hf2F : f2 ∈ pFlankVerts G := hflG.1.symm ▸ Finset.mem_union_right _ hf2
  have hf1_notNV : f1 ∉ pClosedNbhdSet G (pVmax G) := by
    intro h; exact (Finset.mem_sdiff.mp hf1F).2
      (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _)) h)
  have hsf1_notNV : σ f1 ∉ pClosedNbhdSet H (pVmax H) := (hNV_iff f1).not.mp hf1_notNV
  -- Compare connectedness of G[Vmax G] and H[Vmax H] using card at f1!
  have hVconn_iff : (G.induce (pVmax G : Set (Fin n))).Connected ↔
                    (H.induce (pVmax H : Set (Fin n))).Connected := by
    rcases cards f1 with ⟨φ⟩
    have hVmax_lift : ∀ (K : SimpleGraph (Fin n)) (v0 : Fin n),
        v0 ∉ pClosedNbhdSet K (pVmax K) →
        Nonempty (K.induce (pVmax K : Set (Fin n)) ≃g
          (K.induce ({v0}ᶜ : Set (Fin n))).induce (pVmax (K.induce ({v0}ᶜ : Set (Fin n))) : Set ({v0}ᶜ : Set (Fin n)))) := by
      intro K v0 hv0
      have hv0V : ∀ s ∈ pVmax K, s ≠ v0 ∧ ¬ K.Adj v0 s := by
        intro s hs
        have hns : v0 ∉ pClosedNbhd K s := fun h => hv0 (Finset.mem_biUnion.mpr ⟨s, hs, h⟩)
        rw [mem_pClosedNbhd] at hns; push Not at hns
        exact ⟨hns.1.symm, fun h => hns.2 h.symm⟩
      let Kv := K.induce ({v0}ᶜ : Set (Fin n))
      have hmaxK : pMaxDeg Kv = pMaxDeg K := by
        apply le_antisymm
        · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := by
            obtain ⟨s, hs⟩ := pVmax_nonempty K; exact ⟨⟨s, (hv0V s hs).1⟩, Finset.mem_univ _⟩
          conv_lhs => simp only [pMaxDeg, dif_pos hne]
          rw [Finset.max'_le_iff]
          intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
          have hle := degree_le_pMaxDeg K x.1
          dsimp only [Kv]; rw [degree_induce_compl]; split_ifs <;> omega
        · obtain ⟨s, hs⟩ := pVmax_nonempty K
          have hds : Kv.degree ⟨s, (hv0V s hs).1⟩ = pMaxDeg K := by
            dsimp only [Kv]; rw [degree_induce_compl]; dsimp only
            rw [if_neg (hv0V s hs).2]; exact (Finset.mem_filter.mp hs).2
          rw [← hds]; exact degree_le_pMaxDeg Kv _
      have hiff : ∀ x : ({v0}ᶜ : Set (Fin n)), x ∈ pVmax Kv ↔ x.1 ∈ pVmax K := by
        intro x; simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, hmaxK]
        dsimp only [Kv]; rw [degree_induce_compl]
        constructor
        · intro h; have hle := degree_le_pMaxDeg K x.1; split_ifs at h <;> omega
        · intro h; rw [if_neg (hv0V x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).2]; exact h
      refine ⟨{
        toFun := fun x => ⟨⟨x.1, (hv0V x.1 x.2).1⟩, (hiff _).mpr x.2⟩
        invFun := fun y => ⟨y.1.1, (hiff y.1).mp y.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := fun {_ _} => Iff.rfl }⟩
    obtain ⟨eG⟩ := hVmax_lift G f1 hf1_notNV
    obtain ⟨eH⟩ := hVmax_lift H (σ f1) hsf1_notNV
    let eMid : (G.induce ({f1}ᶜ : Set (Fin n))).induce (pVmax (G.induce ({f1}ᶜ : Set (Fin n))) : Set _) ≃g
               (H.induce ({σ f1}ᶜ : Set (Fin n))).induce (pVmax (H.induce ({σ f1}ᶜ : Set (Fin n))) : Set _) :=
      { toFun := fun x => ⟨φ x.1, (mem_pVmax_iso φ x.1).mp x.2⟩
        invFun := fun y => ⟨φ.symm y.1, (mem_pVmax_iso φ (φ.symm y.1)).mpr (by rw [φ.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
        map_rel_iff' := fun {x y} => φ.map_rel_iff }
    let eFull := (eG.trans eMid).trans eH.symm
    have hneH : Nonempty (pVmax H : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty H; exact ⟨⟨s, hs⟩⟩
    have hneG : Nonempty (pVmax G : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty G; exact ⟨⟨s, hs⟩⟩
    refine ⟨fun hc => { preconnected := fun a b => ?_, nonempty := hneH }, fun hc => { preconnected := fun a b => ?_, nonempty := hneG }⟩
    · obtain ⟨p⟩ := hc (eFull.symm a) (eFull.symm b)
      have := p.map ({ toFun := eFull, map_rel' := fun h => eFull.map_rel_iff.mpr h } :
        G.induce (pVmax G : Set (Fin n)) →g H.induce (pVmax H : Set (Fin n)))
      simpa using this.reachable
    · obtain ⟨p⟩ := hc (eFull a) (eFull b)
      have := p.map ({ toFun := eFull.symm, map_rel' := fun h => eFull.symm.map_rel_iff.mpr h } :
        H.induce (pVmax H : Set (Fin n)) →g G.induce (pVmax G : Set (Fin n)))
      simpa using this.reachable
  by_cases hVconn : (G.induce (pVmax G : Set (Fin n))).Connected
  · have hVconnH := hVconn_iff.mp hVconn
    have hEq := lem_connected_vmaxdeg_i IH hVconnH
    exact ⟨σ f1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hEq ▸ hsf1_notNV⟩⟩
  · -- G[Vmax G] is NOT connected! Find v0 ∈ V(G) such that:
    -- (1) (G - v0) is connected, (2) pMaxDeg (G - v0) = pMaxDeg G,
    -- (3) every s ∈ pVmax (G - v0) has two non-equivalent vertices outside N[s] in G - v0!
    have hVneG := pVmax_nonempty G
    obtain ⟨u1, hu1V, hu1_min⟩ := Finset.exists_min_image (pVmax G) IG.l hVneG
    obtain ⟨u2, hu2V, hu2_max⟩ := Finset.exists_max_image (pVmax G) IG.r hVneG
    have hu12_na : ¬ G.Adj u1 u2 ∧ u1 ≠ u2 := by
      have hbad : G.Adj u1 u2 ∨ u1 = u2 → (G.induce (pVmax G : Set (Fin n))).Connected := by
        intro h
        have hreach : ∀ s : (pVmax G : Set (Fin n)),
            (G.induce (pVmax G : Set (Fin n))).Reachable ⟨u1, hu1V⟩ s := by
          intro ⟨s, hs⟩
          by_cases hs1 : s = u1
          · subst hs1; exact SimpleGraph.Reachable.refl _
          by_cases hs2 : s = u2
          · subst hs2
            rcases h with hadj | heq
            · exact SimpleGraph.Adj.reachable hadj
            · subst heq; exact SimpleGraph.Reachable.refl _
          have hls := hu1_min s hs
          have hrs := hu2_max s hs
          by_cases h1 : IG.l s ≤ IG.r u1
          · exact SimpleGraph.Adj.reachable (show G.Adj u1 s from (IG.hadj u1 s).mpr ⟨Ne.symm hs1, by linarith [IG.hlr s], h1⟩)
          · push Not at h1
            rcases h with hadj | heq
            · have hov := (IG.hadj u1 u2).mp hadj
              have hadj2 : G.Adj u2 s := (IG.hadj u2 s).mpr ⟨Ne.symm hs2, by linarith [IG.hlr s], by linarith [IG.hlr s, hrs]⟩
              exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨u2, hu2V⟩ from hadj)).trans
                (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u2, hu2V⟩ ⟨s, hs⟩ from hadj2))
            · subst heq; linarith [IG.hlr s]
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u1, hu1V⟩⟩ }
      constructor
      · intro h; exact hVconn (hbad (Or.inl h))
      · intro h; exact hVconn (hbad (Or.inr h))
    have hu1_lt_u2 : IG.r u1 < IG.l u2 := by
      have hna := hu12_na.1
      rw [IG.hadj] at hna; push Not at hna
      have h1 : IG.l u1 ≤ IG.r u2 := le_trans (hu1_min u2 hu2V) (IG.hlr u2)
      exact hna hu12_na.2 h1
    -- Pick yL, yR in N_G(u2) minimizing l and maximizing r!
    have hNu2_ne : (G.neighborFinset u2).Nonempty := by
      have hpos : 0 < (G.neighborFinset u2).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2]; omega
      exact Finset.card_pos.mp hpos
    obtain ⟨yL, hyL, hyL_min⟩ := Finset.exists_min_image (G.neighborFinset u2) IG.l hNu2_ne
    obtain ⟨yR, hyR, hyR_max⟩ := Finset.exists_max_image (G.neighborFinset u2) IG.r hNu2_ne
    -- Show IG.l yL < IG.l u2 (via path from u2 to u1) and IG.r u2 < IG.r yR (via path from u2 to f2)
    have hyL_lt : IG.l yL < IG.l u2 := by
      obtain ⟨p⟩ := hconnG u2 u1
      have hex : ∀ (a b : Fin n) (q : G.Walk a b), IG.l u2 ≤ IG.l a → IG.r b < IG.l u2 →
          ∃ x y : Fin n, G.Adj x y ∧ IG.l u2 ≤ IG.l x ∧ IG.l y < IG.l u2 := by
        intro a b q; induction q with
        | @nil u => intro h1 h2; linarith [IG.hlr u]
        | @cons x y _ hxy q' ih =>
          intro hx hb
          by_cases hy : IG.l y < IG.l u2
          · exact ⟨x, y, hxy, hx, hy⟩
          · push Not at hy; exact ih hy hb
      obtain ⟨x, y, hxy, hx, hy⟩ := hex u2 u1 p le_rfl (by linarith [IG.hlr u1])
      -- Look at the first vertex on p with IG.l < IG.l u2: actually easier, pick ANY neighbor of u2?
      -- Wait: x might not be u2, but if x has IG.l u2 <= IG.l x and G.Adj x y with IG.l y < IG.l u2:
      -- then IG.l y < IG.l u2 <= IG.l x <= IG.r y -> so y IS ADJACENT TO u2 (since IG.l y < IG.l u2 <= IG.r y and IG.l u2 <= IG.r u2)!
      have hy_adj_u2 : G.Adj u2 y := by
        have hov := (IG.hadj x y).mp hxy
        rw [IG.hadj]
        exact ⟨fun h => by subst h; linarith, by linarith, by linarith [IG.hlr u2]⟩
      have hmin := hyL_min y ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy_adj_u2)
      linarith
    have hyR_gt : IG.r u2 < IG.r yR := by
      obtain ⟨p⟩ := hconnG u2 f2
      have hex : ∀ (a b : Fin n) (q : G.Walk a b), IG.r a ≤ IG.r u2 → IG.r u2 < IG.l b →
          ∃ x y : Fin n, G.Adj x y ∧ IG.r x ≤ IG.r u2 ∧ IG.r u2 < IG.r y := by
        intro a b q; induction q with
        | @nil u => intro h1 h2; linarith [IG.hlr u]
        | @cons x y _ hxy q' ih =>
          intro hx hb
          by_cases hy : IG.r u2 < IG.r y
          · exact ⟨x, y, hxy, hx, hy⟩
          · push Not at hy; exact ih hy hb
      have hf2_gt : IG.r u2 < IG.l f2 := (mem_pF2 IG f2).mp hf2 u2 hu2V
      obtain ⟨x, y, hxy, hx, hy⟩ := hex u2 f2 p le_rfl hf2_gt
      have hy_adj_u2 : G.Adj u2 y := by
        have hov := (IG.hadj x y).mp hxy
        rw [IG.hadj]
        exact ⟨fun h => by subst h; linarith, by linarith [IG.hlr u2], by linarith⟩
      have hmax := hyR_max y ((SimpleGraph.mem_neighborFinset _ _ _).mpr hy_adj_u2)
      linarith
    have hyLR_ne : yL ≠ yR := by
      intro heq; subst heq
      -- yL has IG.l yL < IG.l u2 <= IG.r u2 < IG.r yL, AND yL has a neighbor with l > r u2 (since f2 > r u2)!
      obtain ⟨p⟩ := hconnG u2 f2
      have hex2 : ∀ (a b : Fin n) (q : G.Walk a b), IG.l a ≤ IG.r u2 → IG.r u2 < IG.l b →
          ∃ x y : Fin n, G.Adj x y ∧ IG.l x ≤ IG.r u2 ∧ IG.r u2 < IG.l y := by
        intro a b q; induction q with
        | nil => intro h1 h2; linarith
        | @cons x y _ hxy q' ih =>
          intro hx hb
          by_cases hy : IG.r u2 < IG.l y
          · exact ⟨x, y, hxy, hx, hy⟩
          · push Not at hy; exact ih hy hb
      obtain ⟨x, z, hxz, hx, hz⟩ := hex2 u2 f2 p (IG.hlr u2) ((mem_pF2 IG f2).mp hf2 u2 hu2V)
      have hxz' := (IG.hadj x z).mp hxz
      -- x overlaps u2 (IG.l x <= IG.r u2 < IG.l z <= IG.r x), so x = u2 or G.Adj u2 x -> IG.r x <= IG.r yL!
      have hrx_le : IG.r x ≤ IG.r yL := by
        by_cases hxu : x = u2
        · subst hxu; linarith
        · have hadj : G.Adj u2 x := (IG.hadj u2 x).mpr ⟨Ne.symm hxu, by linarith [IG.hlr u2], hx⟩
          exact hyR_max x ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
      have hz_adj_yL : G.Adj yL z := (IG.hadj yL z).mpr ⟨fun h => by subst h; linarith [IG.hlr u2],
        by linarith [IG.hlr z, IG.hlr u2], by linarith⟩
      have hsub : insert z (insert u2 ((G.neighborFinset u2).erase yL)) ⊆ G.neighborFinset yL := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with rfl | rfl | ⟨htne, hu2t⟩
        · exact hz_adj_yL
        · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
        · have hov := (IG.hadj u2 t).mp hu2t
          rw [IG.hadj]; exact ⟨htne.symm, by linarith, by linarith⟩
      have hz_not : z ∉ insert u2 ((G.neighborFinset u2).erase yL) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; refine ⟨fun h => by subst z; linarith [IG.hlr u2], fun _ h => ?_⟩
        have := (IG.hadj u2 z).mp h; linarith
      have hu2_not : u2 ∉ (G.neighborFinset u2).erase yL := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hz_not, Finset.card_insert_of_notMem hu2_not,
        Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree] at hcard
      have hdu2 : G.degree u2 = pMaxDeg G := (Finset.mem_filter.mp hu2V).2
      have hmax := degree_le_pMaxDeg G yL
      omega
    -- Pick v0 ∈ N(u2) \ {yL, yR} NOT adjacent to u1!
    have hex_v0 : ∃ v0 ∈ G.neighborFinset u2, v0 ≠ yL ∧ v0 ≠ yR ∧ ¬ G.Adj v0 u1 := by
      by_contra hall; push Not at hall
      -- Every x ∈ N(u2) \ {yR} is adjacent to u1!
      have hyL_adj_u1 : G.Adj yL u1 := by
        have hrem_pos : 0 < (((G.neighborFinset u2).erase yL).erase yR).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyLR_ne.symm, hyR⟩),
            Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
            (Finset.mem_filter.mp hu2V).2]
          omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hrem_pos
        have hvR : v ≠ yR := (Finset.mem_erase.mp hv).1
        have hvL : v ≠ yL := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hvN : v ∈ G.neighborFinset u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
        have hvu1 := hall v hvN hvL hvR
        have hvu1' := (IG.hadj v u1).mp hvu1
        have hmin := hyL_min v hvN
        have hyL_u2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
        rw [IG.hadj]
        exact ⟨fun h => by subst h; exact hu12_na.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm,
          by linarith [hvu1'.2.1], by linarith [IG.hlr u1]⟩
      -- Every x ∈ N(u2) \ {yL, yR} is adj to yL (all contain [r u1, l u2]!), plus u1 and u2 ⇒ deg(yL) >= Δ!
      have hsub : insert u1 (insert u2 (((G.neighborFinset u2).erase yL).erase yR)) ⊆ G.neighborFinset yL := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ht
        rcases ht with rfl | rfl | ⟨htR, htL, hu2t⟩
        · exact hyL_adj_u1
        · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
        · have htu1 := (IG.hadj t u1).mp (hall t ((SimpleGraph.mem_neighborFinset _ _ _).mpr hu2t) htL htR)
          have htu2 := (IG.hadj u2 t).mp hu2t
          have hyLu1 := (IG.hadj yL u1).mp hyL_adj_u1
          have hyLu2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
          rw [IG.hadj]; exact ⟨htL.symm, by linarith, by linarith⟩
      have hu1_not : u1 ∉ insert u2 (((G.neighborFinset u2).erase yL).erase yR) := by
        simp only [Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        push Not; exact ⟨hu12_na.2, fun _ _ h => hu12_na.1 h.symm⟩
      have hu2_not : u2 ∉ ((G.neighborFinset u2).erase yL).erase yR := by
        simp [SimpleGraph.mem_neighborFinset]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem hu2_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyLR_ne.symm, hyR⟩),
        Finset.card_erase_of_mem hyL, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hu2V).2] at hcard
      have hyLV : yL ∈ pVmax G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_antisymm (degree_le_pMaxDeg G yL) (by omega)⟩
      -- Now u1 - yL - u2 covers [l u1, r u2], so G[pVmax G] is connected! Contradiction!
      apply hVconn
      have hyLu1 := (IG.hadj yL u1).mp hyL_adj_u1
      have hyLu2 := (IG.hadj u2 yL).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL)
      have hreach : ∀ s : (pVmax G : Set (Fin n)),
          (G.induce (pVmax G : Set (Fin n))).Reachable ⟨u1, hu1V⟩ s := by
        intro ⟨s, hs⟩
        by_cases hsu1 : s = u1
        · subst hsu1; exact SimpleGraph.Reachable.refl _
        by_cases hsyL : s = yL
        · subst hsyL; exact SimpleGraph.Adj.reachable hyL_adj_u1.symm
        by_cases hsu2 : s = u2
        · subst s
          exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
            (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨u2, hu2V⟩ from ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm))
        have hls := hu1_min s hs; have hrs := hu2_max s hs
        by_cases h1 : IG.l s ≤ IG.r u1
        · exact SimpleGraph.Adj.reachable (show G.Adj u1 s from
            (IG.hadj u1 s).mpr ⟨Ne.symm hsu1, by linarith [IG.hlr s], h1⟩)
        · push Not at h1
          by_cases h2 : IG.l s ≤ IG.l u2
          · have hadj : G.Adj yL s := (IG.hadj yL s).mpr ⟨Ne.symm hsyL, by linarith [IG.hlr s], by linarith⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨s, hs⟩ from hadj))
          · push Not at h2
            have hadj : G.Adj u2 s := (IG.hadj u2 s).mpr ⟨Ne.symm hsu2, by linarith [IG.hlr s], by linarith [IG.hlr s, hrs]⟩
            exact ((SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u1, hu1V⟩ ⟨yL, hyLV⟩ from hyL_adj_u1.symm)).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨yL, hyLV⟩ ⟨u2, hu2V⟩ from ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm))).trans
              (SimpleGraph.Adj.reachable (show (G.induce (pVmax G : Set (Fin n))).Adj ⟨u2, hu2V⟩ ⟨s, hs⟩ from hadj))
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨u1, hu1V⟩⟩ }
    obtain ⟨v0, hv0N, hv0L, hv0R, hv0_na_u1⟩ := hex_v0
    have hv0_ne_u2 : v0 ≠ u2 := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N)).symm
    have hv0_ne_u1 : v0 ≠ u1 := fun h => by
      subst h; exact hu12_na.1 ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N).symm
    -- (1) G - v0 is connected because I_{v0} ⊆ I_{yL} ∪ I_{u2} ∪ I_{yR} and yL - u2 - yR is connected in G - v0!
    have hconnGv : (G.induce ({v0}ᶜ : Set (Fin n))).Connected := by
      have hv0_l : IG.l yL ≤ IG.l v0 := hyL_min v0 hv0N
      have hv0_r : IG.r v0 ≤ IG.r yR := hyR_max v0 hv0N
      have hyL_u2 : G.Adj yL u2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hyL).symm
      have hu2_yR : G.Adj u2 yR := (SimpleGraph.mem_neighborFinset _ _ _).mp hyR
      have hyL_ne : yL ≠ v0 := hv0L.symm
      have hu2_ne : u2 ≠ v0 := hv0_ne_u2.symm
      have hyR_ne : yR ≠ v0 := hv0R.symm
      have hbridge : ∀ x : ({v0}ᶜ : Set (Fin n)), G.Adj v0 x.1 →
          (G.induce ({v0}ᶜ : Set (Fin n))).Reachable x ⟨u2, hu2_ne⟩ := by
        intro x hxv
        have hxv' := (IG.hadj v0 x.1).mp hxv
        by_cases hx_u2 : x.1 = u2
        · have : x = ⟨u2, hu2_ne⟩ := Subtype.ext hx_u2; rw [this]
        by_cases hx_yL : x.1 = yL
        · have : x = ⟨yL, hyL_ne⟩ := Subtype.ext hx_yL; rw [this]; exact SimpleGraph.Adj.reachable hyL_u2
        by_cases hx_yR : x.1 = yR
        · have : x = ⟨yR, hyR_ne⟩ := Subtype.ext hx_yR; rw [this]; exact SimpleGraph.Adj.reachable hu2_yR.symm
        by_cases h1 : IG.r x.1 < IG.l u2
        · -- x overlaps v0, and r x < l u2, and l yL <= l v0 <= r x < l u2 <= r yL ⇒ x adj yL!
          have hxyL : G.Adj x.1 yL := (IG.hadj x.1 yL).mpr ⟨hx_yL, by linarith [IG.hlr x.1, (IG.hadj yL u2).mp hyL_u2 |>.2.2], by linarith⟩
          exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj x ⟨yL, hyL_ne⟩ from hxyL)).trans
            (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨yL, hyL_ne⟩ ⟨u2, hu2_ne⟩ from hyL_u2))
        · push Not at h1
          by_cases h2 : IG.l x.1 ≤ IG.r u2
          · exact SimpleGraph.Adj.reachable ((IG.hadj x.1 u2).mpr ⟨hx_u2, h2, h1⟩)
          · push Not at h2
            -- r u2 < l x <= r v0 <= r yR and l yR <= r u2 < l x <= r x ⇒ x adj yR!
            have hxyR : G.Adj x.1 yR := (IG.hadj x.1 yR).mpr ⟨hx_yR, by linarith, by linarith [(IG.hadj u2 yR).mp hu2_yR |>.2.2, IG.hlr x.1]⟩
            exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj x ⟨yR, hyR_ne⟩ from hxyR)).trans
              (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨yR, hyR_ne⟩ ⟨u2, hu2_ne⟩ from hu2_yR.symm))
      have hreach : ∀ a b : ({v0}ᶜ : Set (Fin n)), (G.induce ({v0}ᶜ : Set (Fin n))).Reachable a b := by
        intro a b
        obtain ⟨p, hp⟩ := hconnG.exists_walk_length_eq_dist a.1 b.1
        have hpath := p.isPath_of_length_eq_dist hp
        suffices ∀ (k : ℕ) (x y : Fin n) (hx : x ≠ v0) (hy : y ≠ v0) (q : G.Walk x y),
            q.IsPath → q.length ≤ k → (G.induce ({v0}ᶜ : Set (Fin n))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ by
          exact this p.length a.1 b.1 a.2 b.2 p hpath le_rfl
        intro k; induction k with
        | zero => intro x y hx hy q _ h0; cases q with | nil => exact SimpleGraph.Reachable.refl _ | cons _ _ => simp at h0
        | succ k ih =>
          intro x y hx hy q hq hle; cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ u _ hxu q1 =>
            by_cases huv : u = v0
            · subst u
              cases q1 with
              | nil => exact (hy rfl).elim
              | @cons _ w _ hvw q2 =>
                have hwv : w ≠ v0 := (G.ne_of_adj hvw).symm
                exact ((hbridge ⟨x, hx⟩ hxu.symm).trans (hbridge ⟨w, hwv⟩ hvw).symm).trans
                  (ih w y hwv hy q2 hq.of_cons.of_cons (by simp at hle; omega))
            · exact (SimpleGraph.Adj.reachable (show (G.induce ({v0}ᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨u, huv⟩ from hxu)).trans
                (ih u y huv hy q1 hq.of_cons (by simp at hle; omega))
      exact { preconnected := hreach, nonempty := ⟨⟨u2, hu2_ne⟩⟩ }
    -- (2) pMaxDeg (G - v0) = pMaxDeg G (since u1 is not adj to v0!)
    have hmaxGv : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) = pMaxDeg G := by
      apply le_antisymm
      · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := ⟨⟨u1, hv0_ne_u1.symm⟩, Finset.mem_univ _⟩
        conv_lhs => simp only [pMaxDeg, dif_pos hne]
        rw [Finset.max'_le_iff]
        intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
        have hle := degree_le_pMaxDeg G x.1
        rw [degree_induce_compl]; split_ifs <;> omega
      · have hd1 : (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨u1, hv0_ne_u1.symm⟩ = pMaxDeg G := by
          rw [degree_induce_compl]; dsimp only; rw [if_neg hv0_na_u1]; exact (Finset.mem_filter.mp hu1V).2
        rw [← hd1]; exact degree_le_pMaxDeg _ _
    -- (3) Every s ∈ pVmax (G - v0) has two non-equivalent vertices (f1 and f2!) outside N[s]!
    have hv0_ne_f1 : f1 ≠ v0 := by
      intro h; subst h
      exact hf1_notNV (Finset.mem_biUnion.mpr ⟨u2, hu2V, (mem_pClosedNbhd G u2 f1).mpr (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N))⟩)
    have hv0_ne_f2 : f2 ≠ v0 := by
      intro h; subst h
      have hf2_notNV : f2 ∉ pClosedNbhdSet G (pVmax G) := fun h => (Finset.mem_sdiff.mp hf2F).2
        (Finset.biUnion_subset_biUnion_of_subset_left _
          (Finset.Subset.trans (subset_pCoat G _) (pCoat_subset_pSpan G _)) h)
      exact hf2_notNV (Finset.mem_biUnion.mpr ⟨u2, hu2V, (mem_pClosedNbhd G u2 f2).mpr (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv0N))⟩)
    have h2sides_G : ∀ s ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))),
        ∃ a b : ({v0}ᶜ : Set (Fin n)),
          a ∉ pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s ∧
          b ∉ pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s ∧
          ¬ pSideEqv (G.induce ({v0}ᶜ : Set (Fin n))) {s} a b := by
      intro s hs
      have hsG : s.1 ∈ pVmax G := by
        have hds := (Finset.mem_filter.mp hs).2.trans hmaxGv
        rw [degree_induce_compl] at hds
        have hle := degree_le_pMaxDeg G s.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        split_ifs at hds <;> omega
      have hSconn : ((G.induce ({v0}ᶜ : Set (Fin n))).induce (({s} : Finset ({v0}ᶜ : Set (Fin n))) : Set ({v0}ᶜ : Set (Fin n)))).Connected :=
        { preconnected := fun x y => by
            have hx : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst hx; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
      have hfl := lem_flanks_sideEqv (IG.induce ({v0}ᶜ : Set (Fin n))) hconnGv (Finset.singleton_nonempty s) hSconn
      have hf1L : ⟨f1, hv0_ne_f1⟩ ∈ Finset.univ.filter (fun u : ({v0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset ({v0}ᶜ : Set (Fin n))), (IG.induce ({v0}ᶜ : Set (Fin n))).r u < (IG.induce ({v0}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF1 IG f1).mp hf1 s.1 hsG
      have hf2R : ⟨f2, hv0_ne_f2⟩ ∈ Finset.univ.filter (fun w : ({v0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset ({v0}ᶜ : Set (Fin n))), (IG.induce ({v0}ᶜ : Set (Fin n))).r t < (IG.induce ({v0}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f2).mp hf2 s.1 hsG
      have hds_ge : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({v0}ᶜ : Set (Fin n))).degree s := by
        have := (Finset.mem_filter.mp hs).2; exact le_trans (Nat.sub_le _ _) (le_of_eq this.symm)
      have hnot_eqv := hfl.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ _ hf1L _ hf2R
      have hcs : pClosedNbhdSet (G.induce ({v0}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({v0}ᶜ : Set (Fin n))) s := by
        simp [pClosedNbhdSet]
      exact ⟨⟨f1, hv0_ne_f1⟩, ⟨f2, hv0_ne_f2⟩, hcs ▸ (hfl.1 _).mpr (Or.inl hf1L),
        hcs ▸ (hfl.1 _).mpr (Or.inr hf2R), hnot_eqv⟩
    -- Transport (1), (2), (3) to w0 := σ v0 in H!
    let w0 := σ v0
    rcases cards v0 with ⟨φ⟩
    have hconnHw : (H.induce ({w0}ᶜ : Set (Fin n))).Connected :=
      { preconnected := fun a b => by
          obtain ⟨p⟩ := hconnGv (φ.symm a) (φ.symm b)
          have hmap := p.map ({ toFun := φ, map_rel' := fun h => φ.map_rel_iff.mpr h } :
            G.induce ({v0}ᶜ : Set (Fin n)) →g H.induce ({w0}ᶜ : Set (Fin n)))
          simpa using hmap.reachable,
        nonempty := ⟨φ ⟨u2, hv0_ne_u2.symm⟩⟩ }
    have hmaxHw : pMaxDeg (H.induce ({w0}ᶜ : Set (Fin n))) = pMaxDeg H := by
      rw [← pMaxDeg_iso φ, hmaxGv, hmax_eq]
    have h2sides_H : ∀ s ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))),
        ∃ a b : ({w0}ᶜ : Set (Fin n)),
          a ∉ pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) s ∧
          b ∉ pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) s ∧
          ¬ pSideEqv (H.induce ({w0}ᶜ : Set (Fin n))) {s} a b := by
      intro s hs
      have hs' : φ.symm s ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))) :=
        (mem_pVmax_iso φ (φ.symm s)).mpr (by simpa using hs)
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_G (φ.symm s) hs'
      refine ⟨φ a, φ b, ?_, ?_, ?_⟩
      · intro h; exact ha ((mem_pClosedNbhd_iso φ (φ.symm s) a).mpr (by simpa using h))
      · intro h; exact hb ((mem_pClosedNbhd_iso φ (φ.symm s) b).mpr (by simpa using h))
      · intro h
        have h1 := (pSideEqv_iso φ {φ.symm s} a b).mpr (by simpa using h)
        exact hneq h1
    -- Now prove (pFlankVerts H).Nonempty by contradiction!
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hflH := pBulk_flanks_of_tidy IH hIH hconnH
    have hF1H_e : pF1 IH = ∅ := by
      have : _ ∪ _ = ∅ := hflH.1.symm.trans hF_empty
      exact (Finset.union_eq_empty.mp this).1
    have hF2H_e : pF2 IH = ∅ := by
      have : _ ∪ _ = ∅ := hflH.1.symm.trans hF_empty
      exact (Finset.union_eq_empty.mp this).2
    have hVneH := pVmax_nonempty H
    obtain ⟨v1, hv1V, hv1_min⟩ := Finset.exists_min_image (pVmax H) IH.l hVneH
    obtain ⟨v2, hv2V, hv2_max⟩ := Finset.exists_max_image (pVmax H) IH.r hVneH
    have hVconnH_not : ¬ (H.induce (pVmax H : Set (Fin n))).Connected := fun h => hVconn (hVconn_iff.mpr h)
    have hv12_na : ¬ H.Adj v1 v2 ∧ v1 ≠ v2 := by
      have hbad : H.Adj v1 v2 ∨ v1 = v2 → (H.induce (pVmax H : Set (Fin n))).Connected := by
        intro h
        have hreach : ∀ s : (pVmax H : Set (Fin n)),
            (H.induce (pVmax H : Set (Fin n))).Reachable ⟨v1, hv1V⟩ s := by
          intro ⟨s, hs⟩
          by_cases hs1 : s = v1
          · subst hs1; exact SimpleGraph.Reachable.refl _
          by_cases hs2 : s = v2
          · subst hs2
            rcases h with hadj | heq
            · exact SimpleGraph.Adj.reachable hadj
            · subst heq; exact SimpleGraph.Reachable.refl _
          have hls := hv1_min s hs; have hrs := hv2_max s hs
          by_cases h1 : IH.l s ≤ IH.r v1
          · exact SimpleGraph.Adj.reachable (show H.Adj v1 s from
              (IH.hadj v1 s).mpr ⟨Ne.symm hs1, by linarith [IH.hlr s], h1⟩)
          · push Not at h1
            rcases h with hadj | heq
            · have hov := (IH.hadj v1 v2).mp hadj
              have hadj2 : H.Adj v2 s := (IH.hadj v2 s).mpr ⟨Ne.symm hs2, by linarith [IH.hlr s], by linarith [IH.hlr s, hrs]⟩
              exact (SimpleGraph.Adj.reachable (show (H.induce (pVmax H : Set (Fin n))).Adj ⟨v1, hv1V⟩ ⟨v2, hv2V⟩ from hadj)).trans
                (SimpleGraph.Adj.reachable (show (H.induce (pVmax H : Set (Fin n))).Adj ⟨v2, hv2V⟩ ⟨s, hs⟩ from hadj2))
            · subst heq; linarith [IH.hlr s]
        exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨⟨v1, hv1V⟩⟩ }
      exact ⟨fun h => hVconnH_not (hbad (Or.inl h)), fun h => hVconnH_not (hbad (Or.inr h))⟩
    have hv1_lt_v2 : IH.r v1 < IH.l v2 := by
      have hna := hv12_na.1; rw [IH.hadj] at hna; push Not at hna
      exact hna hv12_na.2 (le_trans (hv1_min v2 hv2V) (IH.hlr v2))
    -- w0 cannot be in both N[v1] and N[v2]!
    have hw0_not_both : w0 ∉ pClosedNbhd H v1 ∨ w0 ∉ pClosedNbhd H v2 := by
      by_contra hboth; push Not at hboth
      have h1 := (mem_pClosedNbhd_overlap IH v1 w0).mp hboth.1
      have h2 := (mem_pClosedNbhd_overlap IH v2 w0).mp hboth.2
      -- Every s ∈ pVmax H has w0 ∈ pClosedNbhd H s!
      have hall : ∀ s ∈ pVmax H, w0 ∈ pClosedNbhd H s := by
        intro s hs
        rw [mem_pClosedNbhd_overlap IH s w0]
        constructor
        · by_contra hlt; push Not at hlt
          -- IH.r w0 < IH.l s <= IH.r s <= IH.r v2, and IH.l v2 <= IH.r w0 < IH.l s <= IH.r s <= IH.r v2
          -- So pClosedNbhd H s ⊆ pClosedNbhd H v2 ⇒ equal degrees ⇒ equal closed nbhds ⇒ tidy gives IH.l v2 <= IH.l s AND IH.l s <= IH.l v2!
          have hsub : pClosedNbhd H s ⊆ pClosedNbhd H v2 := by
            intro t ht; rw [mem_pClosedNbhd_overlap IH] at ht ⊢
            exact ⟨by linarith [hv2_max s hs], by linarith [hv2_max s hs]⟩
          have hcard : (pClosedNbhd H s).card = (pClosedNbhd H v2).card := by
            have hns : s ∉ H.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
            have hnv2 : v2 ∉ H.neighborFinset v2 := by simp [SimpleGraph.mem_neighborFinset]
            simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnv2,
              SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hv2V).2]
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have htidy2 := (hIH v2 {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])).1
          simp only [Finset.mem_singleton, exists_eq_left] at htidy2
          linarith
        · by_contra hlt; push Not at hlt
          have hsub : pClosedNbhd H s ⊆ pClosedNbhd H v1 := by
            intro t ht; rw [mem_pClosedNbhd_overlap IH] at ht ⊢
            exact ⟨by linarith [hv1_min s hs], by linarith [hv1_min s hs]⟩
          have hcard : (pClosedNbhd H s).card = (pClosedNbhd H v1).card := by
            have hns : s ∉ H.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
            have hnv1 : v1 ∉ H.neighborFinset v1 := by simp [SimpleGraph.mem_neighborFinset]
            simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnv1,
              SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hv1V).2]
          have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
          have htidy1 := (hIH v1 {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])).2
          simp only [Finset.mem_singleton, exists_eq_left] at htidy1
          linarith
      -- Contradicts pMaxDeg (H - w0) = pMaxDeg H!
      have : Nonempty ({w0}ᶜ : Set (Fin n)) := ⟨⟨v1, fun h => by
        -- Wait: what if w0 = v1? Then v1 ∈ pClosedNbhd H v2 means H.Adj v1 v2, impossible!
        have := (mem_pClosedNbhd H v2 v1).mp (h ▸ hboth.2)
        rcases this with h' | h'
        · exact hv12_na.2 h'
        · exact hv12_na.1 h'.symm⟩⟩
      obtain ⟨x, hx⟩ := pVmax_nonempty (H.induce ({w0}ᶜ : Set (Fin n)))
      have hdx : (H.induce ({w0}ᶜ : Set (Fin n))).degree x = pMaxDeg H :=
        (Finset.mem_filter.mp hx).2.trans hmaxHw
      have hdel := degree_induce_compl H w0 x
      by_cases hxV : x.1 ∈ pVmax H
      · have hw_x := hall x.1 hxV
        rw [mem_pClosedNbhd] at hw_x
        have hadj : H.Adj w0 x.1 := by
          rcases hw_x with heq | hadj
          · exact (x.2 heq.symm).elim
          · exact hadj.symm
        rw [if_pos hadj, (Finset.mem_filter.mp hxV).2] at hdel
        omega
      · have hlt : H.degree x.1 < pMaxDeg H := lt_of_le_of_ne (degree_le_pMaxDeg H x.1)
          (fun h => hxV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        split_ifs at hdel <;> omega
    -- Now whichever of v1, v2 is not in N[w0] has at most ONE side in H - w0!
    rcases hw0_not_both with hw1 | hw2
    · rw [mem_pClosedNbhd] at hw1; push Not at hw1
      have hv1_in : ⟨v1, hw1.1.symm⟩ ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmaxHw, degree_induce_compl]; dsimp only
        rw [if_neg (fun h => hw1.2 h.symm)]
        exact (Finset.mem_filter.mp hv1V).2
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_H ⟨v1, hw1.1.symm⟩ hv1_in
      have hSconn : ((H.induce ({w0}ᶜ : Set (Fin n))).induce (({⟨v1, hw1.1.symm⟩} : Finset ({w0}ᶜ : Set (Fin n))) : Set _)).Connected :=
        { preconnected := fun x y => by
            have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨⟨v1, hw1.1.symm⟩, Finset.mem_singleton_self _⟩⟩ }
      have hfl := lem_flanks_sideEqv (IH.induce ({w0}ᶜ : Set (Fin n))) hconnHw (Finset.singleton_nonempty _) hSconn
      have hcs : pClosedNbhdSet (H.induce ({w0}ᶜ : Set (Fin n))) {⟨v1, hw1.1.symm⟩} =
          pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) ⟨v1, hw1.1.symm⟩ := by simp [pClosedNbhdSet]
      have hnoL : ∀ x : ({w0}ᶜ : Set (Fin n)), ¬ (IH.r x.1 < IH.l v1) := by
        intro x hlt
        have hmem : x.1 ∈ pF1 IH :=
          (mem_pF1 IH x.1).mpr (fun s hs => lt_of_lt_of_le hlt (hv1_min s hs))
        rw [hF1H_e] at hmem; exact Finset.notMem_empty _ hmem
      have haR : a ∈ Finset.univ.filter (fun w : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v1, hw1.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r t < (IH.induce ({w0}ᶜ : Set (Fin n))).l w) := by
        rcases (hfl.1 a).mp (hcs.symm ▸ ha) with hL | hR
        · exact (hnoL a ((Finset.mem_filter.mp hL).2 _ (Finset.mem_singleton_self _))).elim
        · exact hR
      have hbR : b ∈ Finset.univ.filter (fun w : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v1, hw1.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r t < (IH.induce ({w0}ᶜ : Set (Fin n))).l w) := by
        rcases (hfl.1 b).mp (hcs.symm ▸ hb) with hL | hR
        · exact (hnoL b ((Finset.mem_filter.mp hL).2 _ (Finset.mem_singleton_self _))).elim
        · exact hR
      exact hneq (hfl.2.2.1 a haR b hbR)
    · rw [mem_pClosedNbhd] at hw2; push Not at hw2
      have hv2_in : ⟨v2, hw2.1.symm⟩ ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmaxHw, degree_induce_compl]; dsimp only
        rw [if_neg (fun h => hw2.2 h.symm)]
        exact (Finset.mem_filter.mp hv2V).2
      obtain ⟨a, b, ha, hb, hneq⟩ := h2sides_H ⟨v2, hw2.1.symm⟩ hv2_in
      have hSconn : ((H.induce ({w0}ᶜ : Set (Fin n))).induce (({⟨v2, hw2.1.symm⟩} : Finset ({w0}ᶜ : Set (Fin n))) : Set _)).Connected :=
        { preconnected := fun x y => by
            have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
            subst this; exact SimpleGraph.Reachable.refl _,
          nonempty := ⟨⟨⟨v2, hw2.1.symm⟩, Finset.mem_singleton_self _⟩⟩ }
      have hfl := lem_flanks_sideEqv (IH.induce ({w0}ᶜ : Set (Fin n))) hconnHw (Finset.singleton_nonempty _) hSconn
      have hcs : pClosedNbhdSet (H.induce ({w0}ᶜ : Set (Fin n))) {⟨v2, hw2.1.symm⟩} =
          pClosedNbhd (H.induce ({w0}ᶜ : Set (Fin n))) ⟨v2, hw2.1.symm⟩ := by simp [pClosedNbhdSet]
      have hnoR : ∀ x : ({w0}ᶜ : Set (Fin n)), ¬ (IH.r v2 < IH.l x.1) := by
        intro x hlt
        have hmem : x.1 ∈ pF2 IH :=
          (mem_pF2 IH x.1).mpr (fun s hs => lt_of_le_of_lt (hv2_max s hs) hlt)
        rw [hF2H_e] at hmem; exact Finset.notMem_empty _ hmem
      have haL : a ∈ Finset.univ.filter (fun u : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v2, hw2.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r u < (IH.induce ({w0}ᶜ : Set (Fin n))).l t) := by
        rcases (hfl.1 a).mp (hcs.symm ▸ ha) with hL | hR
        · exact hL
        · exact (hnoR a ((Finset.mem_filter.mp hR).2 _ (Finset.mem_singleton_self _))).elim
      have hbL : b ∈ Finset.univ.filter (fun u : ({w0}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({⟨v2, hw2.1.symm⟩} : Finset _), (IH.induce ({w0}ᶜ : Set (Fin n))).r u < (IH.induce ({w0}ᶜ : Set (Fin n))).l t) := by
        rcases (hfl.1 b).mp (hcs.symm ▸ hb) with hL | hR
        · exact hL
        · exact (hnoR b ((Finset.mem_filter.mp hR).2 _ (Finset.mem_singleton_self _))).elim
      exact hneq (hfl.2.1 a haL b hbL)


/- ### Section 5c: Set E, Flanks of Cards in E, and Flank Size Reconstruction (HKOS Lemmas 17-19) -/

def pE {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v =>
    (G.induce ({v}ᶜ : Set (Fin n))).Connected ∧
    pMaxDeg (G.induce ({v}ᶜ : Set (Fin n))) = pMaxDeg G ∧
    (pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n))))).card =
      (pClosedNbhdSet G (pBulk G)).card)

lemma pE_subset_flanks {n : ℕ} (G : SimpleGraph (Fin n)) : pE G ⊆ pFlankVerts G := by
  intro v hv
  obtain ⟨_, _, hmax, hcard⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvN => ?_⟩
  have hlt := lem_connected_vmaxdeg_ii_strict v hmax hvN
  omega

lemma pE_simplicial_left {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    (hF1 : (pF1 IG).Nonempty) :
    let F1 := pF1 IG
    ∃ v ∈ F1, v ∈ pE G ∧ ∀ u ∈ F1, ∀ c ∈ pClosedNbhdSet G (pBulk G), G.Adj v c → G.Adj u c := by
  intro F1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hvF1, hv_min⟩ := Finset.exists_min_image F1 IG.r hF1
  have hfl := pBulk_flanks_of_tidy IG hIG hconn
  have hvF : v ∈ pFlankVerts G := hfl.1.symm ▸ Finset.mem_union_left _ hvF1
  have hv_simp : ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    have hva := (IG.hadj v a).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)
    have hvb := (IG.hadj v b).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
    have hr_le : ∀ x : Fin n, G.Adj v x → IG.r v ≤ IG.r x := by
      intro x hvx
      by_cases hxF1 : x ∈ F1
      · exact hv_min x hxF1
      · rw [mem_pF1] at hxF1
        push Not at hxF1
        obtain ⟨s, hs, hxs⟩ := hxF1
        have hvs := (mem_pF1 IG v).mp hvF1 s hs
        linarith
    have hra := hr_le a ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)
    have hrb := hr_le b ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
    rw [IG.hadj]; exact ⟨hab, by linarith [hva.2.2], by linarith [hvb.2.2]⟩
  have hconnv := connected_induce_erase_simplicial hn hconn hv_simp
  have hiii := lem_connected_vmaxdeg_iii hn v hvF
  refine ⟨v, hvF1, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hconnv, hiii.1, hiii.2.2.2⟩, ?_⟩
  intro u huF1 c hcN hvc
  have hvc' := (IG.hadj v c).mp hvc
  have huv_r : IG.r v ≤ IG.r u := hv_min u huF1
  -- c ∈ pClosedNbhdSet G (pBulk G) ⇒ ∃ s ∈ pVmax G, IG.l s ≤ IG.r c!
  have hc_r : ∃ s ∈ pVmax G, IG.l s ≤ IG.r c := by
    rw [pBulk, pClosedNbhdSet_pSpan] at hcN
    have hVne := pVmax_nonempty G
    have hCne : (pCoat G (pVmax G)).Nonempty := hVne.mono (subset_pCoat G _)
    obtain ⟨b, hbC, hbc⟩ := ((pClosedNbhdSet_connected_iff IG hCne (pCoat_connected hconn hVne) c).mp hcN).1
    obtain ⟨_, L, hne, hL, hhd, hlt, hbL⟩ := Finset.mem_filter.mp hbC
    have hbd := lem_induced_path_maxdeg IG hne hL hhd hlt hbL
    rcases min_cases (IG.l (L.head hne)) (IG.l (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨L.head hne, hhd, by linarith [hbd.1]⟩
    · exact ⟨L.getLast hne, hlt, by linarith [hbd.1]⟩
  obtain ⟨s, hs, hsc⟩ := hc_r
  have hus := (mem_pF1 IG u).mp huF1 s hs
  have hne : u ≠ c := fun h => by subst h; linarith [IG.hlr u]
  rw [IG.hadj]
  exact ⟨hne, by linarith [IG.hlr u], by linarith [hvc'.2.2]⟩

lemma pE_simplicial_right {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    (hF2 : (pF2 IG).Nonempty) :
    let F2 := pF2 IG
    ∃ v ∈ F2, v ∈ pE G ∧ ∀ u ∈ F2, ∀ c ∈ pClosedNbhdSet G (pBulk G), G.Adj v c → G.Adj u c := by
  intro F2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hvF2, hv_max⟩ := Finset.exists_max_image F2 IG.l hF2
  have hfl := pBulk_flanks_of_tidy IG hIG hconn
  have hvF : v ∈ pFlankVerts G := hfl.1.symm ▸ Finset.mem_union_right _ hvF2
  have hv_simp : ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    have hva := (IG.hadj v a).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)
    have hvb := (IG.hadj v b).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
    have hl_le : ∀ x : Fin n, G.Adj v x → IG.l x ≤ IG.l v := by
      intro x hvx
      by_cases hxF2 : x ∈ F2
      · exact hv_max x hxF2
      · rw [mem_pF2] at hxF2
        push Not at hxF2
        obtain ⟨s, hs, hxs⟩ := hxF2
        have hvs := (mem_pF2 IG v).mp hvF2 s hs
        linarith
    have hla := hl_le a ((SimpleGraph.mem_neighborFinset _ _ _).mp ha)
    have hlb := hl_le b ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
    rw [IG.hadj]; exact ⟨hab, by linarith [hvb.2.1], by linarith [hva.2.1]⟩
  have hconnv := connected_induce_erase_simplicial hn hconn hv_simp
  have hiii := lem_connected_vmaxdeg_iii hn v hvF
  refine ⟨v, hvF2, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hconnv, hiii.1, hiii.2.2.2⟩, ?_⟩
  intro u huF2 c hcN hvc
  have hvc' := (IG.hadj v c).mp hvc
  have huv_l : IG.l u ≤ IG.l v := hv_max u huF2
  have hc_l : ∃ s ∈ pVmax G, IG.l c ≤ IG.r s := by
    rw [pBulk, pClosedNbhdSet_pSpan] at hcN
    have hVne := pVmax_nonempty G
    have hCne : (pCoat G (pVmax G)).Nonempty := hVne.mono (subset_pCoat G _)
    obtain ⟨b, hbC, hbc⟩ := ((pClosedNbhdSet_connected_iff IG hCne (pCoat_connected hconn hVne) c).mp hcN).2
    obtain ⟨_, L, hne, hL, hhd, hlt, hbL⟩ := Finset.mem_filter.mp hbC
    have hbd := lem_induced_path_maxdeg IG hne hL hhd hlt hbL
    rcases max_cases (IG.r (L.head hne)) (IG.r (L.getLast hne)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨L.head hne, hhd, by linarith [hbd.2]⟩
    · exact ⟨L.getLast hne, hlt, by linarith [hbd.2]⟩
  obtain ⟨s, hs, hsc⟩ := hc_l
  have hus := (mem_pF2 IG u).mp huF2 s hs
  have hne : u ≠ c := fun h => by subst h; linarith [IG.hlr u]
  rw [IG.hadj]
  exact ⟨hne, by linarith [hvc'.2.1], by linarith [IG.hlr u]⟩

lemma flanks_of_card_in_pE {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    {v : Fin n} (hvE : v ∈ pE G) :
    let F1 := pF1 IG
    let F2 := pF2 IG
    let Gv := G.induce ({v}ᶜ : Set (Fin n))
    let F1v := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ F1)
    let F2v := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ F2)
    pFlankVerts Gv = F1v ∪ F2v ∧ Disjoint F1v F2v ∧
    (∀ a ∈ F1v, ∀ b ∈ F1v, pSideEqv Gv (pBulk Gv) a b) ∧
    (∀ a ∈ F2v, ∀ b ∈ F2v, pSideEqv Gv (pBulk Gv) a b) ∧
    (∀ a ∈ F1v, ∀ b ∈ F2v, ¬ pSideEqv Gv (pBulk Gv) a b) ∧
    F1v.card = (F1.erase v).card ∧ F2v.card = (F2.erase v).card := by
  intro F1 F2 Gv F1v F2v
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hvF : v ∈ pFlankVerts G := pE_subset_flanks G hvE
  have hconnv : Gv.Connected := (Finset.mem_filter.mp hvE).2.1
  have hiii := lem_connected_vmaxdeg_iii hn v hvF
  have hflG := pBulk_flanks_of_tidy IG hIG hconn
  have hVneG := pVmax_nonempty G
  have hVneGv : (pVmax Gv).Nonempty := by
    obtain ⟨s, hs⟩ := hVneG
    have hsv : s ≠ v := fun h => by
      subst h
      have hsN : s ∈ pClosedNbhdSet G (pBulk G) :=
        Finset.mem_biUnion.mpr ⟨s, pCoat_subset_pSpan G _ (subset_pCoat G _ hs), (mem_pClosedNbhd G s s).mpr (Or.inl rfl)⟩
      exact (Finset.mem_sdiff.mp hvF).2 hsN
    exact ⟨⟨s, hsv⟩, (hiii.2.1 ⟨s, hsv⟩).mpr hs⟩
  have hCneGv : (pCoat Gv (pVmax Gv)).Nonempty := hVneGv.mono (subset_pCoat Gv _)
  -- Note pSideEqv Gv (pBulk Gv) = pSideEqv Gv (pCoat Gv (pVmax Gv)) because their closedNbhdSets are identical!
  have hEqv_eq : pSideEqv Gv (pBulk Gv) = pSideEqv Gv (pCoat Gv (pVmax Gv)) := by
    have hns : pClosedNbhdSet Gv (pBulk Gv) = pClosedNbhdSet Gv (pCoat Gv (pVmax Gv)) :=
      pClosedNbhdSet_pSpan Gv (pVmax Gv)
    change Relation.EqvGen (pSimStep Gv (pBulk Gv)) = Relation.EqvGen (pSimStep Gv (pCoat Gv (pVmax Gv)))
    congr 1; funext a b; simp only [pSimStep, hns]
  have hfl_v := lem_flanks_sideEqv (IG.induce ({v}ᶜ : Set (Fin n))) hconnv hCneGv (pCoat_connected hconnv hVneGv)
  -- Identify L and R of pCoat Gv (pVmax Gv) with F1v and F2v!
  have hL_eq : Finset.univ.filter (fun u : ({v}ᶜ : Set (Fin n)) =>
      ∀ c ∈ pCoat Gv (pVmax Gv), (IG.induce ({v}ᶜ : Set (Fin n))).r u < (IG.induce ({v}ᶜ : Set (Fin n))).l c) = F1v := by
    ext x; simp only [F1v, F1, mem_pF1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h s hs
      have hsv : s ≠ v := fun heq => (Finset.mem_sdiff.mp hvF).2 (Finset.mem_biUnion.mpr
        ⟨s, pCoat_subset_pSpan G _ (subset_pCoat G _ hs), (mem_pClosedNbhd G s v).mpr (Or.inl heq.symm)⟩)
      exact h ⟨s, hsv⟩ (subset_pCoat Gv _ ((hiii.2.1 ⟨s, hsv⟩).mpr hs))
    · intro h c hc
      obtain ⟨_, L, hne, hL, hhd, hlt, hcL⟩ := Finset.mem_filter.mp hc
      have hbd := lem_induced_path_maxdeg (IG.induce ({v}ᶜ : Set (Fin n))) hne hL hhd hlt hcL
      have h1 := h (L.head hne).1 ((hiii.2.1 _).mp hhd)
      have h2 := h (L.getLast hne).1 ((hiii.2.1 _).mp hlt)
      have hmin : min (IG.l (L.head hne).1) (IG.l (L.getLast hne).1) ≤ IG.l c.1 := hbd.1
      change IG.r x.1 < IG.l c.1
      rcases min_cases (IG.l (L.head hne).1) (IG.l (L.getLast hne).1) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
  have hR_eq : Finset.univ.filter (fun w : ({v}ᶜ : Set (Fin n)) =>
      ∀ c ∈ pCoat Gv (pVmax Gv), (IG.induce ({v}ᶜ : Set (Fin n))).r c < (IG.induce ({v}ᶜ : Set (Fin n))).l w) = F2v := by
    ext x; simp only [F2v, F2, mem_pF2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h s hs
      have hsv : s ≠ v := fun heq => (Finset.mem_sdiff.mp hvF).2 (Finset.mem_biUnion.mpr
        ⟨s, pCoat_subset_pSpan G _ (subset_pCoat G _ hs), (mem_pClosedNbhd G s v).mpr (Or.inl heq.symm)⟩)
      exact h ⟨s, hsv⟩ (subset_pCoat Gv _ ((hiii.2.1 ⟨s, hsv⟩).mpr hs))
    · intro h c hc
      obtain ⟨_, L, hne, hL, hhd, hlt, hcL⟩ := Finset.mem_filter.mp hc
      have hbd := lem_induced_path_maxdeg (IG.induce ({v}ᶜ : Set (Fin n))) hne hL hhd hlt hcL
      have h1 := h (L.head hne).1 ((hiii.2.1 _).mp hhd)
      have h2 := h (L.getLast hne).1 ((hiii.2.1 _).mp hlt)
      have hmax : IG.r c.1 ≤ max (IG.r (L.head hne).1) (IG.r (L.getLast hne).1) := hbd.2
      change IG.r c.1 < IG.l x.1
      rcases max_cases (IG.r (L.head hne).1) (IG.r (L.getLast hne).1) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
  rw [hL_eq, hR_eq] at hfl_v
  have hFv_eq : pFlankVerts Gv = F1v ∪ F2v := by
    ext x; simp only [pFlankVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    rw [pBulk, pClosedNbhdSet_pSpan]
    exact hfl_v.1 x
  have hdisj : Disjoint F1v F2v := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp hflG.2.1 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  obtain ⟨s0, hs0⟩ := hVneGv
  have hs0deg : pMaxDeg Gv - 1 ≤ Gv.degree s0 := by
    have hdeg0 : Gv.degree s0 = pMaxDeg Gv := (Finset.mem_filter.mp hs0).2
    omega
  have hF1v_card : F1v.card = (F1.erase v).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro u hu; obtain ⟨hne, hu1⟩ := Finset.mem_erase.mp hu
      exact ⟨⟨u, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩, rfl⟩
  have hF2v_card : F2v.card = (F2.erase v).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro u hu; obtain ⟨hne, hu2⟩ := Finset.mem_erase.mp hu
      exact ⟨⟨u, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩, rfl⟩
  rw [hEqv_eq]
  exact ⟨hFv_eq, hdisj, hfl_v.2.1, hfl_v.2.2.1, hfl_v.2.2.2 ⟨s0, subset_pCoat Gv _ hs0, hs0deg⟩,
    hF1v_card, hF2v_card⟩

lemma lem_E_and_sizes {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hdeg3 : 3 ≤ pMaxDeg G)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    let F1G := pF1 IG
    let F2G := pF2 IG
    let F1H := pF1 IH
    let F2H := pF2 IH
    (∀ v : Fin n, v ∈ pE G ↔ σ v ∈ pE H) ∧
    ((F1G.card = F1H.card ∧ F2G.card = F2H.card) ∨
     (F1G.card = F2H.card ∧ F2G.card = F1H.card)) := by
  intro F1G F2G F1H F2H
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hmax_eq : pMaxDeg G = pMaxDeg H := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := pVmax_nonempty G
      rw [← (Finset.mem_filter.mp hs).2, hdeg s]; exact degree_le_pMaxDeg H (σ s)
    · obtain ⟨s, hs⟩ := pVmax_nonempty H
      have := hdeg (σ.symm s); rw [σ.apply_symm_apply] at this
      rw [← (Finset.mem_filter.mp hs).2, ← this]; exact degree_le_pMaxDeg G (σ.symm s)
  have hFH_ne := lem_flanks_nonempty_of_hyp hn IG hIG IH hIH hconnG hconnH hdeg3 hF1G hF2G σ cards
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hflH := pBulk_flanks_of_tidy IH hIH hconnH
  -- Both pE G and pE H are nonempty!
  obtain ⟨vG0, _, hvG0E, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
  have hEH_ne : (pE H).Nonempty := by
    obtain ⟨w, hw⟩ := hFH_ne
    rw [hflH.1, Finset.mem_union] at hw
    rcases hw with hw1 | hw2
    · obtain ⟨v, _, hvE, _⟩ := pE_simplicial_left (by omega) IH hIH hconnH ⟨w, hw1⟩
      exact ⟨v, hvE⟩
    · obtain ⟨v, _, hvE, _⟩ := pE_simplicial_right (by omega) IH hIH hconnH ⟨w, hw2⟩
      exact ⟨v, hvE⟩
  obtain ⟨vH0, hvH0E⟩ := hEH_ne
  -- Show |N[bulk(G)]| = |N[bulk(H)]|!
  have hNbulk_eq : (pClosedNbhdSet G (pBulk G)).card = (pClosedNbhdSet H (pBulk H)).card := by
    apply le_antisymm
    · obtain ⟨_, _, hmaxG0, hcardG0⟩ := Finset.mem_filter.mp hvG0E
      rcases cards vG0 with ⟨φ⟩
      have hmaxH0 : pMaxDeg (H.induce ({σ vG0}ᶜ : Set (Fin n))) = pMaxDeg H := by
        rw [← pMaxDeg_iso φ, hmaxG0, hmax_eq]
      have hcard_iso := pClosedNbhdSet_pBulk_card_iso φ
      rw [hcardG0] at hcard_iso
      rw [hcard_iso]
      by_cases hmem : σ vG0 ∈ pClosedNbhdSet H (pBulk H)
      · exact le_of_lt (lem_connected_vmaxdeg_ii_strict (σ vG0) hmaxH0 hmem)
      · exact le_of_eq (lem_connected_vmaxdeg_iii (by omega) (σ vG0)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩)).2.2.2
    · obtain ⟨_, _, hmaxH0, hcardH0⟩ := Finset.mem_filter.mp hvH0E
      let u0 := σ.symm vH0
      have hsu0 : σ u0 = vH0 := σ.apply_symm_apply vH0
      rcases cards u0 with ⟨φ⟩
      have hmaxG0 : pMaxDeg (G.induce ({u0}ᶜ : Set (Fin n))) = pMaxDeg G := by
        rw [pMaxDeg_iso φ, hsu0, hmaxH0, hmax_eq]
      have hcard_iso := pClosedNbhdSet_pBulk_card_iso φ
      rw [hsu0, hcardH0] at hcard_iso
      rw [← hcard_iso]
      by_cases hmem : u0 ∈ pClosedNbhdSet G (pBulk G)
      · exact le_of_lt (lem_connected_vmaxdeg_ii_strict u0 hmaxG0 hmem)
      · exact le_of_eq (lem_connected_vmaxdeg_iii (by omega) u0
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩)).2.2.2
  -- Hence v ∈ pE G ↔ σ v ∈ pE H!
  have hE_iff : ∀ v : Fin n, v ∈ pE G ↔ σ v ∈ pE H := by
    intro v
    rcases cards v with ⟨φ⟩
    have hne_v : Nonempty ({v}ᶜ : Set (Fin n)) := by
      by_cases hv0 : v = ⟨0, by omega⟩
      · exact ⟨⟨⟨1, by omega⟩, fun h => by rw [hv0] at h; exact Fin.mk.inj h |> Nat.one_ne_zero⟩⟩
      · exact ⟨⟨⟨0, by omega⟩, Ne.symm hv0⟩⟩
    have hne_sv : Nonempty ({σ v}ᶜ : Set (Fin n)) := by
      obtain ⟨x⟩ := hne_v; exact ⟨φ x⟩
    have hconn_iff : (G.induce ({v}ᶜ : Set (Fin n))).Connected ↔ (H.induce ({σ v}ᶜ : Set (Fin n))).Connected := by
      refine ⟨fun hc => { preconnected := fun a b => ?_, nonempty := hne_sv }, fun hc => { preconnected := fun a b => ?_, nonempty := hne_v }⟩
      · obtain ⟨p⟩ := hc (φ.symm a) (φ.symm b)
        have := p.map ({ toFun := φ, map_rel' := fun h => φ.map_rel_iff.mpr h } :
          G.induce ({v}ᶜ : Set (Fin n)) →g H.induce ({σ v}ᶜ : Set (Fin n)))
        simpa using this.reachable
      · obtain ⟨p⟩ := hc (φ a) (φ b)
        have := p.map ({ toFun := φ.symm, map_rel' := fun h => φ.symm.map_rel_iff.mpr h } :
          H.induce ({σ v}ᶜ : Set (Fin n)) →g G.induce ({v}ᶜ : Set (Fin n)))
        simpa using this.reachable
    simp only [pE, Finset.mem_filter, Finset.mem_univ, true_and,
      hconn_iff, pMaxDeg_iso φ, hmax_eq, pClosedNbhdSet_pBulk_card_iso φ, hNbulk_eq]
  -- Sum of flank sizes matches: |F1G| + |F2G| = |F1H| + |F2H|!
  have hsum_eq : F1G.card + F2G.card = F1H.card + F2H.card := by
    have h1 : (pFlankVerts G).card + (pClosedNbhdSet G (pBulk G)).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pClosedNbhdSet G (pBulk G)))
      simpa [pFlankVerts] using this
    have h2 : (pFlankVerts H).card + (pClosedNbhdSet H (pBulk H)).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pClosedNbhdSet H (pBulk H)))
      simpa [pFlankVerts] using this
    rw [hflG.1, Finset.card_union_of_disjoint hflG.2.1] at h1
    rw [hflH.1, Finset.card_union_of_disjoint hflH.2.1] at h2
    change F1G.card + F2G.card + (pClosedNbhdSet G (pBulk G)).card = n at h1
    change F1H.card + F2H.card + (pClosedNbhdSet H (pBulk H)).card = n at h2
    omega
  refine ⟨hE_iff, ?_⟩
  -- Helper: number of nonempty flanks and max flank size of a card G_v (v ∈ pE G) is preserved by φ!
  have hcard_flanks_eq : ∀ v ∈ pE G,
      ((F1G.erase v).card = (F1H.erase (σ v)).card ∧ (F2G.erase v).card = (F2H.erase (σ v)).card) ∨
      ((F1G.erase v).card = (F2H.erase (σ v)).card ∧ (F2G.erase v).card = (F1H.erase (σ v)).card) := by
    intro v hvE
    have hfvG := flanks_of_card_in_pE (by omega) IG hIG hconnG hvE
    have hfvH := flanks_of_card_in_pE (by omega) IH hIH hconnH ((hE_iff v).mp hvE)
    rcases cards v with ⟨φ⟩
    let A1 := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ F1G)
    let A2 := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ F2G)
    let B1 := Finset.univ.filter (fun x : ({σ v}ᶜ : Set (Fin n)) => x.1 ∈ F1H)
    let B2 := Finset.univ.filter (fun x : ({σ v}ᶜ : Set (Fin n)) => x.1 ∈ F2H)
    rw [← hfvG.2.2.2.2.2.1, ← hfvG.2.2.2.2.2.2, ← hfvH.2.2.2.2.2.1, ← hfvH.2.2.2.2.2.2]
    -- Show φ maps A1 into B1 or B2, and A2 into the other!
    have htot : A1.card + A2.card = B1.card + B2.card := by
      have h1 : (pFlankVerts (G.induce ({v}ᶜ : Set (Fin n)))).card = A1.card + A2.card := by
        rw [hfvG.1, Finset.card_union_of_disjoint hfvG.2.1]
      have h2 : (pFlankVerts (H.induce ({σ v}ᶜ : Set (Fin n)))).card = B1.card + B2.card := by
        rw [hfvH.1, Finset.card_union_of_disjoint hfvH.2.1]
      rw [← h1, ← h2]
      refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
      · intro x hx; exact (mem_pFlankVerts_iso φ x).mp hx
      · intro _ _ _ _ h; exact φ.injective h
      · intro y hy; exact ⟨φ.symm y, (mem_pFlankVerts_iso φ (φ.symm y)).mpr (by simpa using hy), φ.apply_symm_apply y⟩
    change (A1.card = B1.card ∧ A2.card = B2.card) ∨ (A1.card = B2.card ∧ A2.card = B1.card)
    by_cases hA1 : A1.Nonempty
    · obtain ⟨a1, ha1⟩ := hA1
      have hfa1 : φ a1 ∈ B1 ∪ B2 := by
        have := (mem_pFlankVerts_iso φ a1).mp (hfvG.1.symm ▸ Finset.mem_union_left _ ha1)
        exact hfvH.1 ▸ this
      rcases Finset.mem_union.mp hfa1 with h1 | h1
      · -- φ(A1) = B1 and φ(A2) = B2!
        have hA1_eq : A1.card = B1.card := by
          refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
          · intro x hx
            have hfx : φ x ∈ B1 ∪ B2 := hfvH.1 ▸ (mem_pFlankVerts_iso φ x).mp (hfvG.1.symm ▸ Finset.mem_union_left _ hx)
            rcases Finset.mem_union.mp hfx with h | h
            · exact h
            · exfalso
              have heq := (pSideEqv_iso φ (pBulk _) a1 x).mp (hfvG.2.2.1 a1 ha1 x hx)
              rw [pBulk_image_iso φ] at heq
              exact hfvH.2.2.2.2.1 (φ a1) h1 (φ x) h heq
          · intro _ _ _ _ h; exact φ.injective h
          · intro y hy
            let x := φ.symm y
            have hxF : x ∈ A1 ∪ A2 := hfvG.1 ▸ (mem_pFlankVerts_iso φ x).mpr (by simpa [x] using hfvH.1.symm ▸ Finset.mem_union_left _ hy)
            refine ⟨x, ?_, φ.apply_symm_apply y⟩
            rcases Finset.mem_union.mp hxF with h | h
            · exact h
            · exfalso
              have heq := hfvH.2.2.1 (φ a1) h1 y hy
              have heq' := (pSideEqv_iso φ (pBulk _) a1 x).mpr (by rw [pBulk_image_iso φ]; dsimp only [x]; rw [φ.apply_symm_apply]; exact heq)
              exact hfvG.2.2.2.2.1 a1 ha1 x h heq'
        left; exact ⟨hA1_eq, by omega⟩
      · -- φ(A1) = B2 and φ(A2) = B1!
        have hA1_eq : A1.card = B2.card := by
          refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
          · intro x hx
            have hfx : φ x ∈ B1 ∪ B2 := hfvH.1 ▸ (mem_pFlankVerts_iso φ x).mp (hfvG.1.symm ▸ Finset.mem_union_left _ hx)
            rcases Finset.mem_union.mp hfx with h | h
            · exfalso
              have heq := (pSideEqv_iso φ (pBulk _) a1 x).mp (hfvG.2.2.1 a1 ha1 x hx)
              rw [pBulk_image_iso φ] at heq
              exact hfvH.2.2.2.2.1 (φ x) h (φ a1) h1 (Relation.EqvGen.symm _ _ heq)
            · exact h
          · intro _ _ _ _ h; exact φ.injective h
          · intro y hy
            let x := φ.symm y
            have hxF : x ∈ A1 ∪ A2 := hfvG.1 ▸ (mem_pFlankVerts_iso φ x).mpr (by simpa [x] using hfvH.1.symm ▸ Finset.mem_union_right _ hy)
            refine ⟨x, ?_, φ.apply_symm_apply y⟩
            rcases Finset.mem_union.mp hxF with h | h
            · exact h
            · exfalso
              have heq := hfvH.2.2.2.1 (φ a1) h1 y hy
              have heq' := (pSideEqv_iso φ (pBulk _) a1 x).mpr (by rw [pBulk_image_iso φ]; dsimp only [x]; rw [φ.apply_symm_apply]; exact heq)
              exact hfvG.2.2.2.2.1 a1 ha1 x h heq'
        right; exact ⟨hA1_eq, by omega⟩
    · -- A1 = ∅!
      rw [Finset.not_nonempty_iff_eq_empty] at hA1
      have hA1c : A1.card = 0 := by rw [hA1, Finset.card_empty]
      by_cases hA2 : A2.Nonempty
      · obtain ⟨a2, ha2⟩ := hA2
        have hfa2 : φ a2 ∈ B1 ∪ B2 := hfvH.1 ▸ (mem_pFlankVerts_iso φ a2).mp (hfvG.1.symm ▸ Finset.mem_union_right _ ha2)
        rcases Finset.mem_union.mp hfa2 with h1 | h1
        · have hB2e : B2.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro y hy
            let x := φ.symm y
            have hxF : x ∈ A1 ∪ A2 := hfvG.1 ▸ (mem_pFlankVerts_iso φ x).mpr (by simpa [x] using hfvH.1.symm ▸ Finset.mem_union_right _ hy)
            rw [hA1, Finset.empty_union] at hxF
            have heq := (pSideEqv_iso φ (pBulk _) a2 x).mp (hfvG.2.2.2.1 a2 ha2 x hxF)
            rw [pBulk_image_iso φ, φ.apply_symm_apply] at heq
            exact hfvH.2.2.2.2.1 (φ a2) h1 y hy heq
          right; omega
        · have hB1e : B1.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro y hy
            let x := φ.symm y
            have hxF : x ∈ A1 ∪ A2 := hfvG.1 ▸ (mem_pFlankVerts_iso φ x).mpr (by simpa [x] using hfvH.1.symm ▸ Finset.mem_union_left _ hy)
            rw [hA1, Finset.empty_union] at hxF
            have heq := (pSideEqv_iso φ (pBulk _) a2 x).mp (hfvG.2.2.2.1 a2 ha2 x hxF)
            rw [pBulk_image_iso φ, φ.apply_symm_apply] at heq
            exact hfvH.2.2.2.2.1 y hy (φ a2) h1 (Relation.EqvGen.symm _ _ heq)
          left; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hA2
        have hA2c : A2.card = 0 := by rw [hA2, Finset.card_empty]
        left; omega
  have h1pos : 1 ≤ F1G.card := Finset.card_pos.mpr hF1G
  have h2pos : 1 ≤ F2G.card := Finset.card_pos.mpr hF2G
  by_cases hge3 : 3 ≤ F1G.card + F2G.card
  · -- Case |F1G| + |F2G| >= 3!
    -- Step 1: Both F1H and F2H are nonempty!
    have hH_both : 1 ≤ F1H.card ∧ 1 ≤ F2H.card := by
      by_cases h2g : 2 ≤ F2G.card
      · obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
        have hnot1 : v ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2
        have hcf := hcard_flanks_eq v hvE
        rw [Finset.erase_eq_of_notMem hnot1, Finset.card_erase_of_mem hv2] at hcf
        have hle1 : (F1H.erase (σ v)).card ≤ F1H.card := Finset.card_erase_le
        have hle2 : (F2H.erase (σ v)).card ≤ F2H.card := Finset.card_erase_le
        dsimp only [F1G, F2G, F1H, F2H] at hcf hle1 hle2 h1pos h2g ⊢
        rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have h1g : 2 ≤ F1G.card := by omega
        obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
        have hnot2 : v ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1
        have hcf := hcard_flanks_eq v hvE
        rw [Finset.erase_eq_of_notMem hnot2, Finset.card_erase_of_mem hv1] at hcf
        have hle1 : (F1H.erase (σ v)).card ≤ F1H.card := Finset.card_erase_le
        have hle2 : (F2H.erase (σ v)).card ≤ F2H.card := Finset.card_erase_le
        dsimp only [F1G, F2G, F1H, F2H] at hcf hle1 hle2 h2pos h1g ⊢
        rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- Step 2: max(F1G, F2G) = max(F1H, F2H)!
    have hmax_le : max F1G.card F2G.card ≤ max F1H.card F2H.card := by
      by_cases h12 : F1G.card ≤ F2G.card
      · obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
        have hnot2 : v ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1
        have hcf := hcard_flanks_eq v hvE
        rw [Finset.erase_eq_of_notMem hnot2] at hcf
        have hle1 : (F1H.erase (σ v)).card ≤ F1H.card := Finset.card_erase_le
        have hle2 : (F2H.erase (σ v)).card ≤ F2H.card := Finset.card_erase_le
        rcases hcf with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
        have hnot1 : v ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2
        have hcf := hcard_flanks_eq v hvE
        rw [Finset.erase_eq_of_notMem hnot1] at hcf
        have hle1 : (F1H.erase (σ v)).card ≤ F1H.card := Finset.card_erase_le
        have hle2 : (F2H.erase (σ v)).card ≤ F2H.card := Finset.card_erase_le
        rcases hcf with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hmax_ge : max F1H.card F2H.card ≤ max F1G.card F2G.card := by
      by_cases h12 : F1H.card ≤ F2H.card
      · obtain ⟨w, hw1, hwE, _⟩ := pE_simplicial_left (by omega) IH hIH hconnH (Finset.card_pos.mp hH_both.1)
        have hnot2 : w ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1
        let v := σ.symm w
        have hsv : σ v = w := σ.apply_symm_apply w
        have hvE : v ∈ pE G := (hE_iff v).mpr (hsv.symm ▸ hwE)
        have hcf := hcard_flanks_eq v hvE
        rw [hsv, Finset.erase_eq_of_notMem hnot2] at hcf
        have hle1 : (F1G.erase v).card ≤ F1G.card := Finset.card_erase_le
        have hle2 : (F2G.erase v).card ≤ F2G.card := Finset.card_erase_le
        rcases hcf with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      · obtain ⟨w, hw2, hwE, _⟩ := pE_simplicial_right (by omega) IH hIH hconnH (Finset.card_pos.mp hH_both.2)
        have hnot1 : w ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2
        let v := σ.symm w
        have hsv : σ v = w := σ.apply_symm_apply w
        have hvE : v ∈ pE G := (hE_iff v).mpr (hsv.symm ▸ hwE)
        have hcf := hcard_flanks_eq v hvE
        rw [hsv, Finset.erase_eq_of_notMem hnot1] at hcf
        have hle1 : (F1G.erase v).card ≤ F1G.card := Finset.card_erase_le
        have hle2 : (F2G.erase v).card ≤ F2G.card := Finset.card_erase_le
        rcases hcf with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    by_cases hG : F1G.card ≤ F2G.card
    · by_cases hH : F1H.card ≤ F2H.card
      · left; omega
      · right; omega
    · by_cases hH : F1H.card ≤ F2H.card
      · right; omega
      · left; omega
  · -- Case |F1G| + |F2G| = 2 ⇒ |F1G| = 1, |F2G| = 1!
    have hG1 : F1G.card = 1 := by omega
    have hG2 : F2G.card = 1 := by omega
    obtain ⟨f1, hf1eq⟩ := Finset.card_eq_one.mp hG1
    obtain ⟨f2, hf2eq⟩ := Finset.card_eq_one.mp hG2
    have hf12_ne : f1 ≠ f2 := fun h => by
      subst h
      have h1 : f1 ∈ pF1 IG := by change f1 ∈ F1G; rw [hf1eq]; exact Finset.mem_singleton_self _
      have h2 : f1 ∈ pF2 IG := by change f1 ∈ F2G; rw [hf2eq]; exact Finset.mem_singleton_self _
      exact Finset.disjoint_left.mp hflG.2.1 h1 h2
    -- Both f1 and f2 are in pE G!
    obtain ⟨f1', hf1'm, hf1'E, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
    obtain ⟨f2', hf2'm, hf2'E, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
    have hf1E : f1 ∈ pE G := by
      have : f1' = f1 := Finset.mem_singleton.mp (hf1eq ▸ hf1'm); exact this ▸ hf1'E
    have hf2E : f2 ∈ pE G := by
      have : f2' = f2 := Finset.mem_singleton.mp (hf2eq ▸ hf2'm); exact this ▸ hf2'E
    have hEG_eq : pE G = {f1, f2} := by
      apply Finset.Subset.antisymm
      · intro v hv
        have := pE_subset_flanks G hv
        rw [hflG.1] at this
        change v ∈ F1G ∪ F2G at this
        rw [hf1eq, hf2eq] at this
        simpa using this
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl; exact hf1E; exact hf2E
    -- So pE H = {σ f1, σ f2} = pFlankVerts H (card 2)!
    let m1 := σ f1
    let m2 := σ f2
    have hm12_ne : m1 ≠ m2 := fun h => hf12_ne (σ.injective h)
    have hEH_eq : pE H = {m1, m2} := by
      ext w
      have hw : w ∈ pE H ↔ σ.symm w ∈ pE G := by
        have := (hE_iff (σ.symm w)).symm; rwa [σ.apply_symm_apply] at this
      rw [hw, hEG_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, m1, m2]
      constructor
      · intro h; rcases h with h | h
        · left; exact σ.symm_apply_eq.mp h
        · right; exact σ.symm_apply_eq.mp h
      · rintro (rfl | rfl) <;> simp
    have hFH_eq : pFlankVerts H = {m1, m2} := by
      apply (Finset.eq_of_subset_of_card_le (by rw [← hEH_eq]; exact pE_subset_flanks H) ?_).symm
      rw [Finset.card_pair hm12_ne, hflH.1, Finset.card_union_of_disjoint hflH.2.1]
      change F1H.card + F2H.card ≤ 2; omega
    -- Suppose for contradiction F1H = ∅ or F2H = ∅ (so m1, m2 are in the SAME flank of H!)
    by_cases hH1 : F1H.card = 1
    · left; omega
    · exfalso
      have hsame_flank : pSideEqv H (pBulk H) m1 m2 := by
        have hm1F : m1 ∈ F1H ∪ F2H := hflH.1 ▸ (hFH_eq.symm ▸ Finset.mem_insert_self m1 {m2})
        have hm2F : m2 ∈ F1H ∪ F2H := hflH.1 ▸ (hFH_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m2))
        by_cases h10 : F1H.card = 0
        · have h1e : F1H = ∅ := Finset.card_eq_zero.mp h10
          rw [h1e, Finset.empty_union] at hm1F hm2F
          exact hflH.2.2.2.1 m1 hm1F m2 hm2F
        · have h20 : F2H.card = 0 := by omega
          have h2e : F2H = ∅ := Finset.card_eq_zero.mp h20
          rw [h2e, Finset.union_empty] at hm1F hm2F
          exact hflH.2.2.1 m1 hm1F m2 hm2F
      -- In G: f1 and f2 are non-adjacent AND have NO common neighbor (otherwise f1 ~ f2 in G)!
      have hf12_no_common : ∀ x : Fin n, ¬ (x ∈ pClosedNbhd G f1 ∧ x ∈ pClosedNbhd G f2) := by
        intro x ⟨h1, h2⟩
        have hstep : pSimStep G (pBulk G) f1 f2 :=
          ⟨(Finset.mem_sdiff.mp (pE_subset_flanks G hf1E)).2,
           (Finset.mem_sdiff.mp (pE_subset_flanks G hf2E)).2,
           ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩⟩
        have hf1m : f1 ∈ pF1 IG := by change f1 ∈ F1G; rw [hf1eq]; exact Finset.mem_singleton_self _
        have hf2m : f2 ∈ pF2 IG := by change f2 ∈ F2G; rw [hf2eq]; exact Finset.mem_singleton_self _
        exact hflG.2.2.2.2 f1 hf1m f2 hf2m (Relation.EqvGen.rel _ _ hstep)
      -- Helper: for any graph K and v ∈ pE K with pFlankVerts K = {v, u}, the unique flank vertex of K - v is u!
      have hcard_uniq_flank : ∀ (K : SimpleGraph (Fin n)) (v u : Fin n) (huv : u ≠ v),
          pFlankVerts K = {v, u} → v ∈ pE K →
          pFlankVerts (K.induce ({v}ᶜ : Set (Fin n))) = {⟨u, huv⟩} := by
        intro K v u huv hFK hvEK
        have hiii := lem_connected_vmaxdeg_iii (by omega) v (pE_subset_flanks K hvEK)
        ext x
        simp only [pFlankVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hiii.2.2.1 x]
        have hxF : x.1 ∉ pClosedNbhdSet K (pBulk K) ↔ x.1 ∈ pFlankVerts K := by
          simp [pFlankVerts]
        rw [hxF, hFK, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext (h.resolve_left x.2), fun h => Or.inr (congrArg Subtype.val h)⟩
      -- Transport deg and neighbor-degree-sum of the unique flank vertex of each card in E!
      have hcard_flank_invariants : ∀ (v1 v2 w1 w2 : Fin n) (hv12 : v2 ≠ v1) (hw12 : w2 ≠ w1),
          pFlankVerts G = {v1, v2} → v1 ∈ pE G →
          pFlankVerts H = {w1, w2} → w1 ∈ pE H →
          σ v1 = w1 →
          (G.induce ({v1}ᶜ : Set (Fin n))).degree ⟨v2, hv12⟩ =
            (H.induce ({w1}ᶜ : Set (Fin n))).degree ⟨w2, hw12⟩ ∧
          ∑ x ∈ (G.induce ({v1}ᶜ : Set (Fin n))).neighborFinset ⟨v2, hv12⟩,
              (G.induce ({v1}ᶜ : Set (Fin n))).degree x =
          ∑ y ∈ (H.induce ({w1}ᶜ : Set (Fin n))).neighborFinset ⟨w2, hw12⟩,
              (H.induce ({w1}ᶜ : Set (Fin n))).degree y := by
        intro v1 v2 w1 w2 hv12 hw12 hFG hv1E hFH hw1E hσv
        rcases cards v1 with ⟨φ⟩
        subst hσv
        have hFGv := hcard_uniq_flank G v1 v2 hv12 hFG hv1E
        have hFHv := hcard_uniq_flank H (σ v1) w2 hw12 hFH hw1E
        have hφv2 : φ ⟨v2, hv12⟩ = ⟨w2, hw12⟩ := by
          have hmem : φ ⟨v2, hv12⟩ ∈ pFlankVerts (H.induce ({σ v1}ᶜ : Set (Fin n))) :=
            (mem_pFlankVerts_iso φ ⟨v2, hv12⟩).mp (hFGv ▸ Finset.mem_singleton_self _)
          rw [hFHv, Finset.mem_singleton] at hmem; exact hmem
        refine ⟨by rw [← hφv2, φ.degree_eq], ?_⟩
        refine Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_
        · intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx ⊢
          rw [← hφv2]; exact φ.map_rel_iff.mpr hx
        · intro _ _ _ _ h; exact φ.injective h
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
          rw [SimpleGraph.mem_neighborFinset]
          have := φ.map_rel_iff.mp (show (H.induce _).Adj (φ ⟨v2, hv12⟩) (φ (φ.symm y)) by
            rw [hφv2, φ.apply_symm_apply]; exact hy)
          exact this
        · intro x _; exact (φ.degree_eq x).symm
      have hFG_eq : pFlankVerts G = {f1, f2} := by rw [hflG.1]; change F1G ∪ F2G = {f1, f2}; rw [hf1eq, hf2eq]; rfl
      have hFG_eq' : pFlankVerts G = {f2, f1} := by rw [hFG_eq, Finset.pair_comm]
      have hFH_eq' : pFlankVerts H = {m2, m1} := by rw [hFH_eq, Finset.pair_comm]
      have hinv1 := hcard_flank_invariants f1 f2 m1 m2 hf12_ne.symm hm12_ne.symm hFG_eq hf1E hFH_eq
        ((hE_iff f1).mp hf1E) rfl
      have hinv2 := hcard_flank_invariants f2 f1 m2 m1 hf12_ne hm12_ne hFG_eq' hf2E hFH_eq'
        ((hE_iff f2).mp hf2E) rfl
      -- In G, ¬ G.Adj f1 f2!
      have hf12_na : ¬ G.Adj f1 f2 := fun h =>
        hf12_no_common f1 ⟨(mem_pClosedNbhd G f1 f1).mpr (Or.inl rfl), (mem_pClosedNbhd G f2 f1).mpr (Or.inr h.symm)⟩
      -- Case split on H.Adj m1 m2!
      by_cases hm12_adj : H.Adj m1 m2
      · -- deg_{G-f1}(f2) = deg_G(f2) = deg_H(m2), whereas deg_{H-m1}(m2) = deg_H(m2) - 1!
        have hdG := degree_induce_compl G f1 ⟨f2, hf12_ne.symm⟩
        have hdH := degree_induce_compl H m1 ⟨m2, hm12_ne.symm⟩
        dsimp only at hdG hdH
        rw [if_neg hf12_na] at hdG
        rw [if_pos hm12_adj] at hdH
        have hpos : 1 ≤ H.degree m2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨m1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hm12_adj.symm⟩
        have hd_eq : G.degree f2 = H.degree m2 := hdeg f2
        omega
      · -- ¬ H.Adj m1 m2! Since m1, m2 are in the same flank and pFlankVerts H = {m1, m2},
        -- m1 and m2 MUST have a common neighbor z0 in H!
        have hcommon : ∃ z0 : Fin n, H.Adj m1 z0 ∧ H.Adj m2 z0 := by
          -- Induct on hsame_flank: pSideEqv H (pBulk H) m1 m2 with m1 ≠ m2 and pFlankVerts H = {m1, m2}!
          have hex_step : ∃ a b : Fin n, a ∈ ({m1, m2} : Finset (Fin n)) ∧ b ∈ ({m1, m2} : Finset (Fin n)) ∧
              a ≠ b ∧ pSimStep H (pBulk H) a b := by
            suffices ∀ a b : Fin n, pSideEqv H (pBulk H) a b → a ∈ ({m1, m2} : Finset (Fin n)) →
                b ∈ ({m1, m2} : Finset (Fin n)) → a ≠ b →
                ∃ x y : Fin n, x ∈ ({m1, m2} : Finset (Fin n)) ∧ y ∈ ({m1, m2} : Finset (Fin n)) ∧
                  x ≠ y ∧ pSimStep H (pBulk H) x y by
              exact this m1 m2 hsame_flank (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hm12_ne
            intro a b h
            induction h with
            | rel x y hxy =>
              intro hx hy hne; exact ⟨x, y, hx, hy, hne, hxy⟩
            | refl x => intro _ _ hne; exact (hne rfl).elim
            | symm x y hxy ih =>
              intro hx hy hne; exact ih hy hx hne.symm
            | trans x y z h1 h2 ih1 ih2 =>
              intro hx hz hxz
              -- Any vertex involved in a non-trivial pSideEqv step lies in pFlankVerts H = {m1, m2}!
              by_cases hxy : x = y
              · subst hxy; exact ih2 hx hz hxz
              · have hyF : y ∈ ({m1, m2} : Finset (Fin n)) := by
                  rw [← hFH_eq]
                  have hboth : ∀ p q : Fin n, pSideEqv H (pBulk H) p q → p ≠ q → p ∈ pFlankVerts H ∧ q ∈ pFlankVerts H := by
                    intro p' q' h'
                    induction h' with
                    | rel r s hrs => intro _; exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrs.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrs.2.1⟩⟩
                    | refl r => intro h; exact (h rfl).elim
                    | symm r s _ ih' => intro hne'; exact (ih' hne'.symm).symm
                    | trans r s t _ _ ih'1 ih'2 =>
                      intro hrt
                      by_cases hrs : r = s
                      · subst hrs; exact ih'2 hrt
                      · by_cases hst : s = t
                        · subst hst; exact ih'1 hrt
                        · exact ⟨(ih'1 hrs).1, (ih'2 hst).2⟩
                  exact (hboth x y h1 hxy).2
                exact ih1 hx hyF hxy
          obtain ⟨a, b, ha, hb, hab, _, _, ⟨z0, hz0⟩⟩ := hex_step
          obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz0
          rw [mem_pClosedNbhd] at hz1 hz2
          have hab_set : (a = m1 ∧ b = m2) ∨ (a = m2 ∧ b = m1) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
            · exact (hab rfl).elim
          rcases hab_set with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
            · exact (hm12_ne (h1.symm.trans h2)).elim
            · exact (hm12_adj (h1 ▸ h2.symm)).elim
            · exact (hm12_adj (h2 ▸ h1)).elim
            · exact ⟨z0, h1, h2⟩
          · rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
            · exact (hm12_ne (h2.symm.trans h1)).elim
            · exact (hm12_adj (h1 ▸ h2)).elim
            · exact (hm12_adj (h2 ▸ h1.symm)).elim
            · exact ⟨z0, h2, h1⟩
        -- Now compute neighbor-degree sum of f2 in G - f1 vs m2 in H - m1!
        -- In G - f1: NO neighbor of f2 is adjacent to f1 (by hf12_no_common), so sum = ∑_{x ∈ N_G(f2)} G.degree x!
        have hsumG : ∑ x ∈ (G.induce ({f1}ᶜ : Set (Fin n))).neighborFinset ⟨f2, hf12_ne.symm⟩,
            (G.induce ({f1}ᶜ : Set (Fin n))).degree x = ∑ x ∈ G.neighborFinset f2, G.degree x := by
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
            have hne : u ≠ f1 := fun h => hf12_na (h ▸ hu).symm
            exact ⟨⟨u, hne⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu, rfl⟩
          · intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            rw [degree_induce_compl]
            have hna : ¬ G.Adj f1 x.1 := fun h =>
              hf12_no_common x.1 ⟨(mem_pClosedNbhd G f1 x.1).mpr (Or.inr h), (mem_pClosedNbhd G f2 x.1).mpr (Or.inr hx)⟩
            rw [if_neg hna]
        -- In H - m1: every neighbor of m2 has deg_{H-m1}(y) <= H.degree y, AND z0 has deg_{H-m1}(z0) < H.degree z0!
        obtain ⟨z0, hm1z0, hm2z0⟩ := hcommon
        have hsumH : ∑ y ∈ (H.induce ({m1}ᶜ : Set (Fin n))).neighborFinset ⟨m2, hm12_ne.symm⟩,
            (H.induce ({m1}ᶜ : Set (Fin n))).degree y < ∑ y ∈ H.neighborFinset m2, H.degree y := by
          have hrew : ∑ y ∈ (H.induce ({m1}ᶜ : Set (Fin n))).neighborFinset ⟨m2, hm12_ne.symm⟩,
              (H.induce ({m1}ᶜ : Set (Fin n))).degree y =
              ∑ u ∈ H.neighborFinset m2, (if H.Adj m1 u then H.degree u - 1 else H.degree u) := by
            refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_
            · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
              have hne : u ≠ m1 := fun h => hm12_adj (h ▸ hu).symm
              exact ⟨⟨u, hne⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu, rfl⟩
            · intro y _; exact degree_induce_compl H m1 y
          rw [hrew]
          refine Finset.sum_lt_sum ?_ ?_
          · intro u _; split_ifs <;> omega
          · refine ⟨z0, (SimpleGraph.mem_neighborFinset _ _ _).mpr hm2z0, ?_⟩
            rw [if_pos hm1z0]
            have hpos : 1 ≤ H.degree z0 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨m1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hm1z0.symm⟩
            omega
        -- By kelly_nbhd_deg_count_eq, ∑_{x ∈ N_G(f2)} G.degree x = ∑_{y ∈ N_H(m2)} H.degree y!
        have hkelly_sum : ∑ x ∈ G.neighborFinset f2, G.degree x = ∑ y ∈ H.neighborFinset m2, H.degree y := by
          have h1 : ∀ (K : SimpleGraph (Fin n)) (u : Fin n),
              ∑ x ∈ K.neighborFinset u, K.degree x =
              ∑ d ∈ Finset.range n, d * ((K.neighborFinset u).filter (fun x => K.degree x = d)).card := by
            intro K u
            have hpart := Finset.sum_fiberwise_of_maps_to
              (s := K.neighborFinset u) (t := Finset.range n) (g := fun x => K.degree x) (f := fun x => K.degree x)
              (fun x _ => Finset.mem_range.mpr (by have := K.degree_lt_card_verts x; simpa using this))
            rw [← hpart]
            refine Finset.sum_congr rfl fun d _ => ?_
            calc ∑ x ∈ (K.neighborFinset u).filter (fun x => K.degree x = d), K.degree x
                = ∑ _x ∈ (K.neighborFinset u).filter (fun x => K.degree x = d), d :=
                  Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
              _ = d * ((K.neighborFinset u).filter (fun x => K.degree x = d)).card := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rw [h1 G f2, h1 H m2]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hnbdeg f2 d]
        linarith [hinv1.2, hsumG, hsumH, hkelly_sum]



/- ### Section 6: HKOS Section 7 — Two Nonempty Flanks (Cases 1-3, 4a-b, 5a-b) -/

lemma annotIso_symm {n : ℕ} {G H : SimpleGraph (Fin n)} {A C A' C' : Finset (Fin n)}
    (h : AnnotIso G H A C A' C') : AnnotIso H G A' C' A C := by
  obtain ⟨φ, hadj, hC, hdeg⟩ := h
  refine ⟨φ.symm, ?_, ?_, ?_⟩
  · intro x y; have := hadj (φ.symm x) (φ.symm y); simpa using this.symm
  · intro x; have := hC (φ.symm x); simpa using this.symm
  · intro x hx
    have hx' : (φ.symm x).1 ∈ C := (hC (φ.symm x)).mpr (by rw [φ.apply_symm_apply]; exact hx)
    have h1 := hdeg (φ.symm x) hx'
    rw [φ.apply_symm_apply] at h1
    exact h1.symm

lemma annotIso_trans {n : ℕ} {G1 G2 G3 : SimpleGraph (Fin n)}
    {A1 C1 A2 C2 A3 C3 : Finset (Fin n)}
    (h12 : AnnotIso G1 G2 A1 C1 A2 C2) (h23 : AnnotIso G2 G3 A2 C2 A3 C3) :
    AnnotIso G1 G3 A1 C1 A3 C3 := by
  obtain ⟨φ1, ha1, hC1, hd1⟩ := h12
  obtain ⟨φ2, ha2, hC2, hd2⟩ := h23
  refine ⟨φ1.trans φ2, ?_, ?_, ?_⟩
  · intro x y; exact (ha1 x y).trans (ha2 (φ1 x) (φ1 y))
  · intro x; exact (hC1 x).trans (hC2 (φ1 x))
  · intro x hx; exact (hd1 x hx).trans (hd2 (φ1 x) ((hC1 x).mp hx))

lemma isCleanSep_swap {n : ℕ} {G : SimpleGraph (Fin n)} {A C B : Finset (Fin n)}
    (h : IsCleanSep G A C B) : IsCleanSep G B C A := by
  obtain ⟨hAC, hCB, hAB, hcov, hnoAB, hclq, hlin⟩ := h
  refine ⟨hCB.symm, hAC.symm, hAB.symm, ?_, fun b hb a ha hab => hnoAB a ha b hb hab.symm, hclq,
    fun c1 hc1 c2 hc2 => (hlin c1 hc1 c2 hc2).symm⟩
  ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  have := hcov.symm ▸ Finset.mem_univ x
  simp only [Finset.mem_union] at this; tauto

lemma lem_flanks_clean_sep {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    (hF1 : (pF1 IG).Nonempty)
    (hF2 : (pF2 IG).Nonempty) :
    let F1 := pF1 IG
    let F2 := pF2 IG
    let R1 := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F1
    let R2 := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F2
    let B1 := Finset.univ \ (F1 ∪ R1)
    let B2 := Finset.univ \ (F2 ∪ R2)
    IsCleanSep G F1 R1 B1 ∧ IsCleanSep G F2 R2 B2 ∧
    Disjoint R1 R2 ∧
    (∀ c ∈ R1, ∀ f ∈ F2, ¬ G.Adj c f) ∧
    (∀ c ∈ R2, ∀ f ∈ F1, ¬ G.Adj c f) ∧
    (∀ c ∈ R1, ∃ a ∈ B1, G.Adj c a) ∧
    (∀ c ∈ R2, ∃ a ∈ B2, G.Adj c a) ∧
    F2 ⊆ B1 ∧ F1 ⊆ B2 := by
  intro F1 F2 R1 R2 B1 B2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfl := pBulk_flanks_of_tidy IG hIG hconn
  have hVne := pVmax_nonempty G
  obtain ⟨sL, hsL, hsL_min⟩ := Finset.exists_min_image (pVmax G) IG.l hVne
  obtain ⟨sR, hsR, hsR_max⟩ := Finset.exists_max_image (pVmax G) IG.r hVne
  have hLmax : ∀ b ∈ pBulk G, IG.l sL ≤ IG.l b := fun b hb => by
    obtain ⟨s, hs, h1⟩ := ((pSpan_eq_interval_of_tidy IG hIG hconn hVne (Finset.Subset.refl _)) b).mp hb |>.1
    exact le_trans (hsL_min s hs) h1
  have hRmax : ∀ b ∈ pBulk G, IG.r b ≤ IG.r sR := fun b hb => by
    obtain ⟨s, hs, h1⟩ := ((pSpan_eq_interval_of_tidy IG hIG hconn hVne (Finset.Subset.refl _)) b).mp hb |>.2
    exact le_trans h1 (hsR_max s hs)
  have hNbulk_bounds : ∀ x ∈ pClosedNbhdSet G (pBulk G), IG.l sL ≤ IG.r x ∧ IG.l x ≤ IG.r sR := by
    intro x hx
    rw [mem_pClosedNbhdSet] at hx
    obtain ⟨b, hb, hbx⟩ := hx
    have hov := (mem_pClosedNbhd_overlap IG b x).mp ((mem_pClosedNbhd G b x).mpr hbx)
    exact ⟨le_trans (hLmax b hb) hov.1, le_trans hov.2 (hRmax b hb)⟩
  -- F1, R1, B1 partition via cutpoint!
  obtain ⟨u1, hu1, hu1_max⟩ := Finset.exists_max_image F1 IG.r hF1
  have hu1_lt : IG.r u1 < IG.l sL := (mem_pF1 IG u1).mp hu1 sL hsL
  have hR1_char : ∀ c ∈ R1, IG.l c ≤ IG.r u1 ∧ IG.l sL ≤ IG.r c := by
    intro c hc
    obtain ⟨hcN, hcF1⟩ := Finset.mem_inter.mp hc
    rw [mem_pClosedNbhdSet] at hcF1
    obtain ⟨u, hu, huc⟩ := hcF1
    have hov := (mem_pClosedNbhd_overlap IG u c).mp ((mem_pClosedNbhd G u c).mpr huc)
    exact ⟨le_trans hov.2 (hu1_max u hu), (hNbulk_bounds c hcN).1⟩
  have hB1_gt : ∀ b ∈ B1, IG.r u1 < IG.l b := by
    intro b hb
    obtain ⟨_, hbnot⟩ := Finset.mem_sdiff.mp hb
    rw [Finset.mem_union] at hbnot; push Not at hbnot
    by_contra hle; push Not at hle
    -- Since b ∉ F1, either b ∈ F2 (l b > r sR >= l sL > r u1) or b ∈ N[bulk] (l sL <= r b)!
    have hbN : b ∈ pClosedNbhdSet G (pBulk G) := by
      by_contra hnot
      have hbF : b ∈ F1 ∪ F2 := hfl.1 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot⟩
      rcases Finset.mem_union.mp hbF with h1 | h2
      · exact hbnot.1 h1
      · have := (mem_pF2 IG b).mp h2 sR hsR
        have := hsL_min sR hsR
        linarith [IG.hlr sR]
    have hbF1 : b ∈ pClosedNbhdSet G F1 := by
      refine Finset.mem_biUnion.mpr ⟨u1, hu1, ?_⟩
      rw [mem_pClosedNbhd_overlap IG u1 b]
      exact ⟨by linarith [IG.hlr u1, (hNbulk_bounds b hbN).1], hle⟩
    exact hbnot.2 (Finset.mem_inter.mpr ⟨hbN, hbF1⟩)
  have hB1_ne : B1.Nonempty := by
    refine ⟨sL, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · have := (mem_pF1 IG sL).mp h1 sL hsL; linarith [IG.hlr sL]
    · have := (hR1_char sL h2).1; linarith
  obtain ⟨b1m, hb1m, hb1m_min⟩ := Finset.exists_min_image B1 IG.l hB1_ne
  let m1 := min (IG.l sL) (IG.l b1m)
  let c1 : ℝ := (IG.r u1 + m1) / 2
  have hm1_gt : IG.r u1 < m1 := lt_min hu1_lt (hB1_gt b1m hb1m)
  have hdisj_F1R1 : Disjoint F1 R1 := by
    rw [Finset.disjoint_left]; intro x hx1 hxR
    exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hx1)).2 (Finset.mem_inter.mp hxR).1
  have hsep1 : IsCleanSep G F1 R1 B1 := by
    refine isCleanSep_of_cutpoint IG F1 R1 B1 c1 hdisj_F1R1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Finset.disjoint_left]; intro x hxR hxB; exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_union_right _ hxR)
    · rw [Finset.disjoint_left]; intro x hxF hxB; exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_union_left _ hxF)
    · ext x; simp only [B1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; tauto
    · intro a ha; have := hu1_max a ha; dsimp only [c1]; linarith
    · intro c hc; have := hR1_char c hc; dsimp only [c1, m1] at *; constructor <;> linarith [min_le_left (IG.l sL) (IG.l b1m)]
    · intro b hb; have := hb1m_min b hb; dsimp only [c1, m1] at *; linarith [min_le_right (IG.l sL) (IG.l b1m)]
  -- Symmetric for F2, R2, B2!
  obtain ⟨u2, hu2, hu2_min⟩ := Finset.exists_min_image F2 IG.l hF2
  have hu2_gt : IG.r sR < IG.l u2 := (mem_pF2 IG u2).mp hu2 sR hsR
  have hR2_char : ∀ c ∈ R2, IG.l c ≤ IG.r sR ∧ IG.l u2 ≤ IG.r c := by
    intro c hc
    obtain ⟨hcN, hcF2⟩ := Finset.mem_inter.mp hc
    rw [mem_pClosedNbhdSet] at hcF2
    obtain ⟨u, hu, huc⟩ := hcF2
    have hov := (mem_pClosedNbhd_overlap IG u c).mp ((mem_pClosedNbhd G u c).mpr huc)
    exact ⟨(hNbulk_bounds c hcN).2, le_trans (hu2_min u hu) hov.1⟩
  have hB2_lt : ∀ b ∈ B2, IG.r b < IG.l u2 := by
    intro b hb
    obtain ⟨_, hbnot⟩ := Finset.mem_sdiff.mp hb
    rw [Finset.mem_union] at hbnot; push Not at hbnot
    by_contra hle; push Not at hle
    have hbN : b ∈ pClosedNbhdSet G (pBulk G) := by
      by_contra hnot
      have hbF : b ∈ F1 ∪ F2 := hfl.1 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hnot⟩
      rcases Finset.mem_union.mp hbF with h1 | h2
      · have := (mem_pF1 IG b).mp h1 sL hsL
        have := hsR_max sL hsL
        linarith [IG.hlr sL]
      · exact hbnot.1 h2
    have hbF2 : b ∈ pClosedNbhdSet G F2 := by
      refine Finset.mem_biUnion.mpr ⟨u2, hu2, ?_⟩
      rw [mem_pClosedNbhd_overlap IG u2 b]
      exact ⟨hle, by linarith [IG.hlr u2, (hNbulk_bounds b hbN).2]⟩
    exact hbnot.2 (Finset.mem_inter.mpr ⟨hbN, hbF2⟩)
  have hB2_ne : B2.Nonempty := by
    refine ⟨sR, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · have := (mem_pF2 IG sR).mp h1 sR hsR; linarith [IG.hlr sR]
    · have := (hR2_char sR h2).2; linarith
  obtain ⟨b2m, hb2m, hb2m_max⟩ := Finset.exists_max_image B2 IG.r hB2_ne
  let m2 := max (IG.r sR) (IG.r b2m)
  let c2 : ℝ := (m2 + IG.l u2) / 2
  have hm2_lt : m2 < IG.l u2 := max_lt hu2_gt (hB2_lt b2m hb2m)
  have hdisj_F2R2 : Disjoint F2 R2 := by
    rw [Finset.disjoint_left]; intro x hx2 hxR
    exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hx2)).2 (Finset.mem_inter.mp hxR).1
  have hsep2_rev : IsCleanSep G B2 R2 F2 := by
    refine isCleanSep_of_cutpoint IG B2 R2 F2 c2 ?_ hdisj_F2R2.symm ?_ ?_ ?_ ?_ ?_
    · rw [Finset.disjoint_left]; intro x hxB hxR; exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_union_right _ hxR)
    · rw [Finset.disjoint_left]; intro x hxB hxF; exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_union_left _ hxF)
    · ext x; simp only [B2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; tauto
    · intro b hb; have := hb2m_max b hb; dsimp only [c2, m2] at *; linarith [le_max_right (IG.r sR) (IG.r b2m)]
    · intro c hc; have := hR2_char c hc; dsimp only [c2, m2] at *; constructor <;> linarith [le_max_left (IG.r sR) (IG.r b2m)]
    · intro a ha; have := hu2_min a ha; dsimp only [c2]; linarith
  have hsep2 : IsCleanSep G F2 R2 B2 := isCleanSep_swap hsep2_rev
  -- Disjointness of R1 and R2 and non-adjacency to opposite flanks!
  have hno_R1_F2 : ∀ c ∈ R1, ∀ f ∈ F2, ¬ G.Adj c f := by
    intro c hcR1 f hf2 hcf
    obtain ⟨_, hcF1⟩ := Finset.mem_inter.mp hcR1
    rw [mem_pClosedNbhdSet] at hcF1
    obtain ⟨u, hu1', huc⟩ := hcF1
    have hstep : pSimStep G (pBulk G) u f :=
      ⟨(Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hu1')).2,
       (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hf2)).2,
       ⟨c, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd G u c).mpr huc, (mem_pClosedNbhd G f c).mpr (Or.inr hcf.symm)⟩⟩⟩
    exact hfl.2.2.2.2 u hu1' f hf2 (Relation.EqvGen.rel _ _ hstep)
  have hno_R2_F1 : ∀ c ∈ R2, ∀ f ∈ F1, ¬ G.Adj c f := by
    intro c hcR2 f hf1 hcf
    obtain ⟨_, hcF2⟩ := Finset.mem_inter.mp hcR2
    rw [mem_pClosedNbhdSet] at hcF2
    obtain ⟨u, hu2', huc⟩ := hcF2
    have hstep : pSimStep G (pBulk G) f u :=
      ⟨(Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hf1)).2,
       (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hu2')).2,
       ⟨c, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd G f c).mpr (Or.inr hcf.symm), (mem_pClosedNbhd G u c).mpr huc⟩⟩⟩
    exact hfl.2.2.2.2 f hf1 u hu2' (Relation.EqvGen.rel _ _ hstep)
  have hdisj_R : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]; intro c hc1 hc2
    obtain ⟨_, hcF2⟩ := Finset.mem_inter.mp hc2
    rw [mem_pClosedNbhdSet] at hcF2
    obtain ⟨f, hf2, rfl | hfc⟩ := hcF2
    · exact Finset.disjoint_left.mp hdisj_F2R2 hf2 hc2
    · exact hno_R1_F2 c hc1 f hf2 hfc.symm
  -- Every c ∈ R1 has a neighbor in pBulk G ⊆ B1!
  have hBulk_sub_B1 : pBulk G ⊆ B1 := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · have := (mem_pF1 IG b).mp h1 sL hsL
      linarith [hLmax b hb, IG.hlr b]
    · have := (hR1_char b h2).1
      linarith [hLmax b hb]
  have hBulk_sub_B2 : pBulk G ⊆ B2 := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · have := (mem_pF2 IG b).mp h1 sR hsR
      linarith [hRmax b hb, IG.hlr b]
    · have := (hR2_char b h2).2
      linarith [hRmax b hb]
  have hR1_adj_B1 : ∀ c ∈ R1, ∃ a ∈ B1, G.Adj c a := by
    intro c hc
    have hcN := (Finset.mem_inter.mp hc).1
    rw [mem_pClosedNbhdSet] at hcN
    obtain ⟨b, hbB, hbc⟩ := hcN
    rcases hbc with rfl | hadj
    · exact (Finset.disjoint_left.mp hsep1.2.1 hc (hBulk_sub_B1 hbB)).elim
    · exact ⟨b, hBulk_sub_B1 hbB, hadj.symm⟩
  have hR2_adj_B2 : ∀ c ∈ R2, ∃ a ∈ B2, G.Adj c a := by
    intro c hc
    have hcN := (Finset.mem_inter.mp hc).1
    rw [mem_pClosedNbhdSet] at hcN
    obtain ⟨b, hbB, hbc⟩ := hcN
    rcases hbc with rfl | hadj
    · exact (Finset.disjoint_left.mp hsep2.2.1 hc (hBulk_sub_B2 hbB)).elim
    · exact ⟨b, hBulk_sub_B2 hbB, hadj.symm⟩
  have hF2_sub_B1 : F2 ⊆ B1 := by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hfl.2.1 h1 hf
    · exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hf)).2 (Finset.mem_inter.mp h2).1
  have hF1_sub_B2 : F1 ⊆ B2 := by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hfl.2.1 hf h1
    · exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hf)).2 (Finset.mem_inter.mp h2).1
  exact ⟨hsep1, hsep2, hdisj_R, hno_R1_F2, hno_R2_F1, hR1_adj_B1, hR2_adj_B2, hF2_sub_B1, hF1_sub_B2⟩

/- Helper: extracting AnnotIso of an untouched flank from a card in E! -/
lemma annotIso_untouched_flank {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (hF1H : (pF1 IH).Nonempty)
    (hF2H : (pF2 IH).Nonempty)
    {v w : Fin n} (hvE : v ∈ pE G) (hwE : w ∈ pE H)
    (hv2 : v ∈ pF2 IG)
    (hw2 : w ∈ pF2 IH)
    (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({w}ᶜ : Set (Fin n)))
    (hmap : ∀ x : ({v}ᶜ : Set (Fin n)),
      x.1 ∈ pF1 IG ↔
      (φ x).1 ∈ pF1 IH) :
    let F1G := pF1 IG
    let F1H := pF1 IH
    let R1G := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F1G
    let R1H := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F1H
    AnnotIso G H F1G R1G F1H R1H := by
  intro F1G F1H R1G R1H
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsepG := lem_flanks_clean_sep hn IG hIG hconnG hF1G hF2G
  have hsepH := lem_flanks_clean_sep hn IH hIH hconnH hF1H hF2H
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hflH := pBulk_flanks_of_tidy IH hIH hconnH
  have hiiiG := lem_connected_vmaxdeg_iii (by omega) v (pE_subset_flanks G hvE)
  have hiiiH := lem_connected_vmaxdeg_iii (by omega) w (pE_subset_flanks H hwE)
  have hnotv : ∀ x ∈ F1G ∪ R1G, x ≠ v := by
    intro x hx hxv; subst hxv
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.disjoint_left.mp hflG.2.1 h1 hv2
    · exact (Finset.mem_sdiff.mp (pE_subset_flanks G hvE)).2 (Finset.mem_inter.mp h2).1
  have hnotw : ∀ y ∈ F1H ∪ R1H, y ≠ w := by
    intro y hy hyw; subst hyw
    rcases Finset.mem_union.mp hy with h1 | h2
    · exact Finset.disjoint_left.mp hflH.2.1 h1 hw2
    · exact (Finset.mem_sdiff.mp (pE_subset_flanks H hwE)).2 (Finset.mem_inter.mp h2).1
  have hmapR : ∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ R1G ↔ (φ x).1 ∈ R1H := by
    intro x
    have hNG : x.1 ∈ pClosedNbhdSet G (pBulk G) ↔ (φ x).1 ∈ pClosedNbhdSet H (pBulk H) := by
      rw [← hiiiG.2.2.1 x, ← hiiiH.2.2.1 (φ x), ← pBulk_image_iso φ]
      exact mem_pClosedNbhdSet_iso φ _ x
    have hF1_eq : (Finset.univ.filter (fun z : ({v}ᶜ : Set (Fin n)) => z.1 ∈ F1G)).image φ =
        Finset.univ.filter (fun y : ({w}ᶜ : Set (Fin n)) => y.1 ∈ F1H) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmap z).mp hz
      · intro hy; exact ⟨φ.symm y, (hmap (φ.symm y)).mpr (by rw [φ.apply_symm_apply]; exact hy), φ.apply_symm_apply y⟩
    have hNF1 : x.1 ∈ pClosedNbhdSet G F1G ↔ (φ x).1 ∈ pClosedNbhdSet H F1H := by
      have h1 : x.1 ∈ pClosedNbhdSet G F1G ↔
          x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n)))
            (Finset.univ.filter (fun z : ({v}ᶜ : Set (Fin n)) => z.1 ∈ F1G)) := by
        simp only [mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, hux⟩
          have huv : u ≠ v := fun h => Finset.disjoint_left.mp hflG.2.1 (h ▸ hu) hv2
          refine ⟨⟨u, huv⟩, hu, ?_⟩
          rcases hux with heq | ha
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr ha
        · rintro ⟨z, hz, hzx | ha⟩
          · subst hzx; exact ⟨x.1, hz, Or.inl rfl⟩
          · exact ⟨z.1, hz, Or.inr ha⟩
      have h2 : (φ x).1 ∈ pClosedNbhdSet H F1H ↔
          φ x ∈ pClosedNbhdSet (H.induce ({w}ᶜ : Set (Fin n)))
            (Finset.univ.filter (fun y : ({w}ᶜ : Set (Fin n)) => y.1 ∈ F1H)) := by
        simp only [mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, hux⟩
          have huw : u ≠ w := fun h => Finset.disjoint_left.mp hflH.2.1 (h ▸ hu) hw2
          refine ⟨⟨u, huw⟩, hu, ?_⟩
          rcases hux with heq | ha
          · exact Or.inl (Subtype.ext heq)
          · exact Or.inr ha
        · rintro ⟨z, hz, heq | ha⟩
          · exact ⟨z.1, hz, Or.inl (congrArg Subtype.val heq)⟩
          · exact ⟨z.1, hz, Or.inr ha⟩
      rw [h1, h2, ← hF1_eq]
      exact mem_pClosedNbhdSet_iso φ _ x
    simp only [R1G, R1H, Finset.mem_inter, hNG, hNF1]
  let toH : {x : Fin n // x ∈ F1G ∪ R1G} → {y : Fin n // y ∈ F1H ∪ R1H} := fun x =>
    ⟨(φ ⟨x.1, hnotv x.1 x.2⟩).1, by
      rcases Finset.mem_union.mp x.2 with h1 | h2
      · exact Finset.mem_union_left _ ((hmap ⟨x.1, _⟩).mp h1)
      · exact Finset.mem_union_right _ ((hmapR ⟨x.1, _⟩).mp h2)⟩
  let toG : {y : Fin n // y ∈ F1H ∪ R1H} → {x : Fin n // x ∈ F1G ∪ R1G} := fun y =>
    ⟨(φ.symm ⟨y.1, hnotw y.1 y.2⟩).1, by
      rcases Finset.mem_union.mp y.2 with h1 | h2
      · exact Finset.mem_union_left _ ((hmap (φ.symm ⟨y.1, hnotw y.1 y.2⟩)).mpr (by rw [φ.apply_symm_apply]; exact h1))
      · exact Finset.mem_union_right _ ((hmapR (φ.symm ⟨y.1, hnotw y.1 y.2⟩)).mpr (by rw [φ.apply_symm_apply]; exact h2))⟩
  refine ⟨⟨toH, toG,
      fun x => Subtype.ext (by dsimp only [toH, toG]; exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, hnotv x.1 x.2⟩)),
      fun y => Subtype.ext (by dsimp only [toH, toG]; exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, hnotw y.1 y.2⟩))⟩,
    ?_, ?_, ?_⟩
  · intro x y; exact (φ.map_rel_iff (a := ⟨x.1, hnotv x.1 x.2⟩) (b := ⟨y.1, hnotv y.1 y.2⟩)).symm
  · intro x; exact hmapR ⟨x.1, hnotv x.1 x.2⟩
  · intro x hxR
    have hnaG : ¬ G.Adj v x.1 := fun h => hsepG.2.2.2.1 x.1 hxR v hv2 h.symm
    have hyR : (φ ⟨x.1, hnotv x.1 x.2⟩).1 ∈ R1H := (hmapR ⟨x.1, hnotv x.1 x.2⟩).mp hxR
    have hnaH : ¬ H.Adj w (φ ⟨x.1, hnotv x.1 x.2⟩).1 := fun h => hsepH.2.2.2.1 _ hyR w hw2 h.symm
    have hdG := degree_induce_compl G v ⟨x.1, hnotv x.1 x.2⟩
    have hdH := degree_induce_compl H w (φ ⟨x.1, hnotv x.1 x.2⟩)
    dsimp only at hdG hdH
    rw [if_neg hnaG] at hdG
    rw [if_neg hnaH] at hdH
    have hdeq := φ.degree_eq ⟨x.1, hnotv x.1 x.2⟩
    change G.degree x.1 = H.degree (φ ⟨x.1, hnotv x.1 x.2⟩).1
    omega

/- Unified engine for Cases 1, 2, 3: Given |F1G| = |F1H| >= 2, AnnotIso F1 R1 F1' R1',
    and v ∈ F1G ∩ pE G, w = σ v ∈ F1H ∩ pE H minimizing |N(·) ∩ R1| on both sides,
    conclude Nonempty (G ≃g H)! -/
lemma reconst_of_flank_ge2 {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (hF1H : (pF1 IH).Nonempty)
    (hF2H : (pF2 IH).Nonempty)
    (hF1_ge2 : 2 ≤ (pF1 IG).card)
    (hF1_ann : AnnotIso G H
      (pF1 IG)
      (pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G (pF1 IG))
      (pF1 IH)
      (pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H (pF1 IH)))
    {v w : Fin n} (hvE : v ∈ pE G) (hwE : w ∈ pE H)
    (hv1 : v ∈ pF1 IG)
    (hw1 : w ∈ pF1 IH)
    (hdomG : ∀ c ∈ pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G (pF1 IG),
      G.Adj v c → ∀ u ∈ pF1 IG, u ≠ v → G.Adj c u)
    (hdomH : ∀ c ∈ pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H (pF1 IH),
      H.Adj w c → ∀ u ∈ pF1 IH, u ≠ w → H.Adj c u)
    (hnbdeg : ∀ d : ℕ, ((G.neighborFinset v).filter (fun u => G.degree u = d)).card =
                       ((H.neighborFinset w).filter (fun u => H.degree u = d)).card)
    (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({w}ᶜ : Set (Fin n)))
    (hmapF1 : ∀ x : ({v}ᶜ : Set (Fin n)),
      x.1 ∈ pF1 IG ↔
      (φ x).1 ∈ pF1 IH) :
    Nonempty (G ≃g H) := by
  let F1G := pF1 IG
  let F1H := pF1 IH
  let R1G := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F1G
  let R1H := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F1H
  let B1G := Finset.univ \ (F1G ∪ R1G)
  let B1H := Finset.univ \ (F1H ∪ R1H)
  have hsepG := lem_flanks_clean_sep hn IG hIG hconnG hF1G hF2G
  have hsepH := lem_flanks_clean_sep hn IH hIH hconnH hF1H hF2H
  have hiiiG := lem_connected_vmaxdeg_iii (by omega) v (pE_subset_flanks G hvE)
  have hiiiH := lem_connected_vmaxdeg_iii (by omega) w (pE_subset_flanks H hwE)
  -- Since |F1G| >= 2 and hdomG holds, every c ∈ R1G has a neighbor in F1G \ {v}!
  have hF1G_other : ∃ u0 ∈ F1G, u0 ≠ v := by
    have hpos : 0 < (F1G.erase v).card := by rw [Finset.card_erase_of_mem hv1]; omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos
    exact ⟨u0, (Finset.mem_erase.mp hu0).2, (Finset.mem_erase.mp hu0).1⟩
  have hF1H_other : ∃ u0 ∈ F1H, u0 ≠ w := by
    obtain ⟨u0, hu0, hu0v⟩ := hF1G_other
    exact ⟨(φ ⟨u0, hu0v⟩).1, (hmapF1 ⟨u0, hu0v⟩).mp hu0, (φ ⟨u0, hu0v⟩).2⟩
  have hR1G_in_del : ∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ R1G ↔
      x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n)))) ∧
      x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (Finset.univ.filter (fun z : ({v}ᶜ : Set (Fin n)) => z.1 ∈ F1G)) := by
    intro x
    rw [hiiiG.2.2.1 x]
    simp only [R1G, Finset.mem_inter, mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxN, u, huF1, hux⟩
      refine ⟨hxN, ?_⟩
      rcases eq_or_ne u v with rfl | huv
      · rcases hux with heq | hvu
        · exact (x.2 heq).elim
        · obtain ⟨u0, hu0F1, hu0v⟩ := hF1G_other
          have hxR : x.1 ∈ R1G := Finset.mem_inter.mpr ⟨(mem_pClosedNbhdSet G (pBulk G) x.1).mpr hxN, (mem_pClosedNbhdSet G F1G x.1).mpr ⟨u, huF1, Or.inr hvu⟩⟩
          exact ⟨⟨u0, hu0v⟩, hu0F1, Or.inr (hdomG x.1 hxR hvu u0 hu0F1 hu0v).symm⟩
      · refine ⟨⟨u, huv⟩, huF1, ?_⟩
        rcases hux with heq | ha
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ha
    · rintro ⟨hxN, z, hzF1, hzx⟩
      refine ⟨hxN, z.1, hzF1, ?_⟩
      rcases hzx with heq | ha
      · exact Or.inl (congrArg Subtype.val heq)
      · exact Or.inr ha
  have hR1H_in_del : ∀ y : ({w}ᶜ : Set (Fin n)), y.1 ∈ R1H ↔
      y ∈ pClosedNbhdSet (H.induce ({w}ᶜ : Set (Fin n))) (pBulk (H.induce ({w}ᶜ : Set (Fin n)))) ∧
      y ∈ pClosedNbhdSet (H.induce ({w}ᶜ : Set (Fin n))) (Finset.univ.filter (fun z : ({w}ᶜ : Set (Fin n)) => z.1 ∈ F1H)) := by
    intro y
    rw [hiiiH.2.2.1 y]
    simp only [R1H, Finset.mem_inter, mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyN, u, huF1, huy⟩
      refine ⟨hyN, ?_⟩
      rcases eq_or_ne u w with rfl | huw
      · rcases huy with heq | hwu
        · exact (y.2 heq).elim
        · obtain ⟨u0, hu0F1, hu0w⟩ := hF1H_other
          have hyR : y.1 ∈ R1H := Finset.mem_inter.mpr ⟨(mem_pClosedNbhdSet H (pBulk H) y.1).mpr hyN, (mem_pClosedNbhdSet H F1H y.1).mpr ⟨u, huF1, Or.inr hwu⟩⟩
          exact ⟨⟨u0, hu0w⟩, hu0F1, Or.inr (hdomH y.1 hyR hwu u0 hu0F1 hu0w).symm⟩
      · refine ⟨⟨u, huw⟩, huF1, ?_⟩
        rcases huy with heq | ha
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ha
    · rintro ⟨hyN, z, hzF1, hzy⟩
      refine ⟨hyN, z.1, hzF1, ?_⟩
      rcases hzy with heq | ha
      · exact Or.inl (congrArg Subtype.val heq)
      · exact Or.inr ha
  have hmapR1 : ∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ R1G ↔ (φ x).1 ∈ R1H := by
    intro x
    rw [hR1G_in_del x, hR1H_in_del (φ x)]
    have h1 : x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (pBulk (G.induce ({v}ᶜ : Set (Fin n)))) ↔
        φ x ∈ pClosedNbhdSet (H.induce ({w}ᶜ : Set (Fin n))) (pBulk (H.induce ({w}ᶜ : Set (Fin n)))) := by
      rw [← pBulk_image_iso φ]; exact mem_pClosedNbhdSet_iso φ _ x
    have hF1_eq : (Finset.univ.filter (fun z : ({v}ᶜ : Set (Fin n)) => z.1 ∈ F1G)).image φ =
        Finset.univ.filter (fun y : ({w}ᶜ : Set (Fin n)) => y.1 ∈ F1H) := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmapF1 z).mp hz
      · intro hy; exact ⟨φ.symm y, (hmapF1 (φ.symm y)).mpr (by rw [φ.apply_symm_apply]; exact hy), φ.apply_symm_apply y⟩
    have h2 : x ∈ pClosedNbhdSet (G.induce ({v}ᶜ : Set (Fin n))) (Finset.univ.filter (fun z : ({v}ᶜ : Set (Fin n)) => z.1 ∈ F1G)) ↔
        φ x ∈ pClosedNbhdSet (H.induce ({w}ᶜ : Set (Fin n))) (Finset.univ.filter (fun y : ({w}ᶜ : Set (Fin n)) => y.1 ∈ F1H)) := by
      rw [← hF1_eq]; exact mem_pClosedNbhdSet_iso φ _ x
    exact and_congr h1 h2
  have hmapB1 : ∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ B1G ↔ (φ x).1 ∈ B1H := by
    intro x; simp only [B1G, B1H, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    rw [hmapF1 x, hmapR1 x]
  have hB1_ann : AnnotIso G H B1G R1G B1H R1H :=
    distant_vertex_lemma (isCleanSep_swap hsepG.1) (isCleanSep_swap hsepH.1)
      hsepG.2.2.2.2.2.1 hsepH.2.2.2.2.2.1 hv1 hw1 hdomG hdomH hnbdeg φ hmapB1 hmapR1
  exact reconst_by_sep hsepG.1 hsepH.1 hF1_ann hB1_ann

/- Unified engine for Cases 4a and 5a: Single twin equivalence class of pVmax of size >= 2! -/
lemma reconst_of_single_twin_class {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (hF1H : (pF1 IH).Nonempty)
    (hF2H : (pF2 IH).Nonempty)
    (hF1_le : (pF1 IG).card ≤ 2)
    (hF2_le : (pF2 IG).card ≤ 2)
    (hF1H_le : (pF1 IH).card ≤ 2)
    (hF2H_le : (pF2 IH).card ≤ 2)
    (hV_ge2 : 2 ≤ (pVmax G).card)
    (hV_twinsG : ∀ s ∈ pVmax G, ∀ t ∈ pVmax G, pClosedNbhd G s = pClosedNbhd G t)
    (hV_twinsH : ∀ s ∈ pVmax H, ∀ t ∈ pVmax H, pClosedNbhd H s = pClosedNbhd H t)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    Nonempty (G ≃g H) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hmax_eq : pMaxDeg G = pMaxDeg H := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := pVmax_nonempty G
      rw [← (Finset.mem_filter.mp hs).2, hdeg s]; exact degree_le_pMaxDeg H (σ s)
    · obtain ⟨s, hs⟩ := pVmax_nonempty H
      have := hdeg (σ.symm s); rw [σ.apply_symm_apply] at this
      rw [← (Finset.mem_filter.mp hs).2, ← this]; exact degree_le_pMaxDeg G (σ.symm s)
  -- Helper: in any graph K with single twin class pVmax K of size >= 2 and flanks of size <= 2,
  -- every flank vertex has degree <= maxDeg K - 2!
  have hflank_deg_le : ∀ (K : SimpleGraph (Fin n)) (IK : PIntervalRep K) (hIK : PIsTidy IK)
      (hconnK : K.Connected)
      (hF1K : (pF1 IK).Nonempty)
      (hF2K : (pF2 IK).Nonempty),
      (pF1 IK).card ≤ 2 →
      (pF2 IK).card ≤ 2 →
      2 ≤ (pVmax K).card →
      (∀ s ∈ pVmax K, ∀ t ∈ pVmax K, pClosedNbhd K s = pClosedNbhd K t) →
      ∀ f ∈ pFlankVerts K, K.degree f + 2 ≤ pMaxDeg K := by
    intro K IK hIK hconnK hF1K hF2K h1le h2le hVge htw f hfF
    have hfl := pBulk_flanks_of_tidy IK hIK hconnK
    have hsep := lem_flanks_clean_sep hn IK hIK hconnK hF1K hF2K
    -- Helper for a flank Fi of size <= 2 with separator Ri!
    have hside : ∀ (Fi Ri Bi : Finset (Fin n)),
        IsCleanSep K Fi Ri Bi → Fi.card ≤ 2 → f ∈ Fi →
        (∀ r ∈ Ri, pVmax K ⊆ K.neighborFinset r) →
        (∀ r ∈ Ri, r ∉ pVmax K) →
        K.degree f + 2 ≤ pMaxDeg K := by
      intro Fi Ri Bi hsp hcard hfFi hR_adj_V hR_notV
      -- Pick r ∈ Ri adjacent to f (if f has no neighbor in Ri, N(f) ⊆ Fi \ {f} has size <= 1; wait: K connected and Fi ∪ Ri ≠ univ? Wait: deg(s) >= 2 since |Vmax| >= 2 + flank neighbor!)
      by_cases hRf : (K.neighborFinset f ∩ Ri).Nonempty
      · obtain ⟨r, hr⟩ := hRf
        obtain ⟨hfr, hrR⟩ := Finset.mem_inter.mp hr
        rw [SimpleGraph.mem_neighborFinset] at hfr
        -- N_K(f) ∩ Ri ⊆ pClosedNbhd K r \ pVmax K (and f ∉ pClosedNbhd K r? No, f ∈ N(r)!)
        -- So (N_K(f) ∩ Ri) ∪ pVmax K ∪ {f} ⊆ pClosedNbhd K r (Wait: f ∈ N_K(r), and r ∈ N_K(f) ∩ Ri, disjoint from pVmax K and {f}!)
        have hsub : (K.neighborFinset f ∩ Ri) ∪ pVmax K ∪ {f} ⊆ pClosedNbhd K r := by
          intro x hx
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hx
          rw [mem_pClosedNbhd]
          rcases hx with (⟨_, hxR⟩ | hxV) | rfl
          · by_cases hxr : x = r
            · exact Or.inl hxr
            · exact Or.inr (hsp.2.2.2.2.2.1 r hrR x hxR (Ne.symm hxr))
          · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (hR_adj_V r hrR hxV))
          · exact Or.inr hfr.symm
        have hd1 : Disjoint (K.neighborFinset f ∩ Ri) (pVmax K) := by
          rw [Finset.disjoint_left]; intro x hx hxV
          exact hR_notV x (Finset.mem_inter.mp hx).2 hxV
        have hd2 : Disjoint ((K.neighborFinset f ∩ Ri) ∪ pVmax K) {f} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_union]; push Not
          exact ⟨fun h => Finset.disjoint_left.mp hsp.1 hfFi (Finset.mem_inter.mp h).2,
                 fun h => (Finset.mem_sdiff.mp hfF).2 (Finset.mem_biUnion.mpr ⟨f, pCoat_subset_pSpan K _ (subset_pCoat K _ h), (mem_pClosedNbhd K f f).mpr (Or.inl rfl)⟩)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton] at hle
        have hr_card : (pClosedNbhd K r).card = K.degree r + 1 := by
          have hnr : r ∉ K.neighborFinset r := by simp [SimpleGraph.mem_neighborFinset]
          simp [pClosedNbhd, Finset.card_insert_of_notMem hnr, SimpleGraph.card_neighborFinset_eq_degree]
        have hr_deg : K.degree r + 1 ≤ pMaxDeg K := by
          have hle' := degree_le_pMaxDeg K r
          have hne : K.degree r ≠ pMaxDeg K := fun h => hR_notV r hrR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        have hf_split : K.degree f ≤ (K.neighborFinset f ∩ Ri).card + (Fi.card - 1) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsubf : K.neighborFinset f ⊆ (K.neighborFinset f ∩ Ri) ∪ Fi.erase f := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            have hcov := hsp.2.2.2.1.symm ▸ Finset.mem_univ x
            simp only [Finset.mem_union] at hcov ⊢
            rcases hcov with (hxF | hxR) | hxB
            · right; exact Finset.mem_erase.mpr ⟨(K.ne_of_adj hx).symm, hxF⟩
            · left; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx, hxR⟩
            · exact (hsp.2.2.2.2.1 f hfFi x hxB hx).elim
          have := Finset.card_le_card hsubf
          have := Finset.card_union_le (K.neighborFinset f ∩ Ri) (Fi.erase f)
          rw [Finset.card_erase_of_mem hfFi] at this
          omega
        omega
      · -- f has no neighbor in Ri ⇒ N(f) ⊆ Fi.erase f ⇒ deg(f) <= 1!
        -- Meanwhile pMaxDeg K >= 3? Check: |Vmax| >= 2, and Vmax is a clique (twins!) and has a neighbor in R1 AND a neighbor in R2 (disjoint!)!
        have hf_le1 : K.degree f ≤ 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hsubf : K.neighborFinset f ⊆ Fi.erase f := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            have hcov := hsp.2.2.2.1.symm ▸ Finset.mem_univ x
            simp only [Finset.mem_union] at hcov
            rcases hcov with (hxF | hxR) | hxB
            · exact Finset.mem_erase.mpr ⟨(K.ne_of_adj hx).symm, hxF⟩
            · exact (hRf ⟨x, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hx, hxR⟩⟩).elim
            · exact (hsp.2.2.2.2.1 f hfFi x hxB hx).elim
          have := Finset.card_le_card hsubf
          rw [Finset.card_erase_of_mem hfFi] at this
          omega
        -- Any s ∈ pVmax K has at least 1 neighbor in pVmax K, 1 in R1, 1 in R2 -> deg(s) >= 3!
        obtain ⟨s0, hs0⟩ := pVmax_nonempty K
        have hR1ne : (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK)).Nonempty := by
          obtain ⟨u1, hu1⟩ := hF1K
          obtain ⟨p⟩ := hconnK u1 s0
          -- First vertex on p in N[bulk] is in R1!
          have hex : ∀ (a b : Fin n) (q : K.Walk a b), a ∈ pF1 IK →
              b ∈ pClosedNbhdSet K (pBulk K) →
              ∃ c ∈ pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK), True := by
            intro a b q; induction q with
            | nil => intro ha hb; exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ ha) |>.2 hb).elim
            | @cons x y _ hxy q' ih =>
              intro hx hb
              by_cases hyN : y ∈ pClosedNbhdSet K (pBulk K)
              · exact ⟨y, Finset.mem_inter.mpr ⟨hyN, (mem_pClosedNbhdSet K _ y).mpr ⟨x, hx, Or.inr hxy⟩⟩, trivial⟩
              · have hyF : y ∈ pF1 IK ∪ pF2 IK := hfl.1 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyN⟩
                rcases Finset.mem_union.mp hyF with hy1 | hy2
                · exact ih hy1 hb
                · exact (hfl.2.2.2.2 x hx y hy2 (Relation.EqvGen.rel _ _ ⟨(Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hx)).2, hyN,
                    ⟨x, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd K x x).mpr (Or.inl rfl), (mem_pClosedNbhd K y x).mpr (Or.inr hxy.symm)⟩⟩⟩)).elim
          obtain ⟨c, hc, _⟩ := hex u1 s0 p hu1 (Finset.mem_biUnion.mpr ⟨s0, pCoat_subset_pSpan K _ (subset_pCoat K _ hs0), (mem_pClosedNbhd K s0 s0).mpr (Or.inl rfl)⟩)
          exact ⟨c, hc⟩
        have hR2ne : (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK)).Nonempty := by
          obtain ⟨u2, hu2⟩ := hF2K
          obtain ⟨p⟩ := hconnK u2 s0
          have hex : ∀ (a b : Fin n) (q : K.Walk a b), a ∈ pF2 IK →
              b ∈ pClosedNbhdSet K (pBulk K) →
              ∃ c ∈ pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK), True := by
            intro a b q; induction q with
            | nil => intro ha hb; exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ ha) |>.2 hb).elim
            | @cons x y _ hxy q' ih =>
              intro hx hb
              by_cases hyN : y ∈ pClosedNbhdSet K (pBulk K)
              · exact ⟨y, Finset.mem_inter.mpr ⟨hyN, (mem_pClosedNbhdSet K _ y).mpr ⟨x, hx, Or.inr hxy⟩⟩, trivial⟩
              · have hyF : y ∈ pF1 IK ∪ pF2 IK := hfl.1 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyN⟩
                rcases Finset.mem_union.mp hyF with hy1 | hy2
                · exact (hfl.2.2.2.2 y hy1 x hx (Relation.EqvGen.rel _ _ ⟨hyN, (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hx)).2,
                    ⟨x, Finset.mem_inter.mpr ⟨(mem_pClosedNbhd K y x).mpr (Or.inr hxy.symm), (mem_pClosedNbhd K x x).mpr (Or.inl rfl)⟩⟩⟩)).elim
                · exact ih hy2 hb
          obtain ⟨c, hc, _⟩ := hex u2 s0 p hu2 (Finset.mem_biUnion.mpr ⟨s0, pCoat_subset_pSpan K _ (subset_pCoat K _ hs0), (mem_pClosedNbhd K s0 s0).mpr (Or.inl rfl)⟩)
          exact ⟨c, hc⟩
        -- Since pVmax K is a single twin class, pVmax K is connected, so N[bulk] = N[Vmax] = pClosedNbhd K s0!
        have hVconn : (K.induce (pVmax K : Set (Fin n))).Connected :=
          { preconnected := fun a b => by
              by_cases hab : a = b
              · subst hab; exact SimpleGraph.Reachable.refl _
              · have ha : b.1 ∈ pClosedNbhd K a.1 := (htw a.1 a.2 b.1 b.2).symm ▸ (mem_pClosedNbhd K b.1 b.1).mpr (Or.inl rfl)
                rw [mem_pClosedNbhd] at ha
                exact SimpleGraph.Adj.reachable (ha.resolve_left (fun h => hab (Subtype.ext h.symm))),
            nonempty := ⟨⟨s0, hs0⟩⟩ }
        have hNb_eq : pClosedNbhdSet K (pBulk K) = pClosedNbhd K s0 := by
          rw [lem_connected_vmaxdeg_i IK hVconn]
          ext x; simp only [pClosedNbhdSet, Finset.mem_biUnion]
          exact ⟨fun ⟨t, ht, hxt⟩ => (htw t ht s0 hs0) ▸ hxt, fun hx => ⟨s0, hs0, hx⟩⟩
        obtain ⟨r1, hr1⟩ := hR1ne; obtain ⟨r2, hr2⟩ := hR2ne
        have hr12_ne : r1 ≠ r2 := fun h => Finset.disjoint_left.mp hsep.2.2.1 hr1 (h ▸ hr2)
        obtain ⟨s1, hs1V, hs1ne⟩ : ∃ s1 ∈ pVmax K, s1 ≠ s0 := by
          have hpos : 0 < ((pVmax K).erase s0).card := by rw [Finset.card_erase_of_mem hs0]; omega
          obtain ⟨s1, hs1⟩ := Finset.card_pos.mp hpos; exact ⟨s1, (Finset.mem_erase.mp hs1).2, (Finset.mem_erase.mp hs1).1⟩
        have hr_notV : ∀ r, r ∈ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK)) ∨
            r ∈ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK)) →
            r ∉ pVmax K := by
          intro r hr hrV
          rcases hr with hr1' | hr2'
          · obtain ⟨_, hrF1⟩ := Finset.mem_inter.mp hr1'
            rw [mem_pClosedNbhdSet] at hrF1
            obtain ⟨u, hu1, rfl | hur⟩ := hrF1
            · exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hu1)).2 (hNb_eq.symm ▸ (htw r hrV s0 hs0 ▸ (mem_pClosedNbhd K r r).mpr (Or.inl rfl)))
            · have := (mem_pF1 IK u).mp hu1 r hrV; have := (IK.hadj u r).mp hur; linarith
          · obtain ⟨_, hrF2⟩ := Finset.mem_inter.mp hr2'
            rw [mem_pClosedNbhdSet] at hrF2
            obtain ⟨u, hu2, rfl | hur⟩ := hrF2
            · exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hu2)).2 (hNb_eq.symm ▸ (htw r hrV s0 hs0 ▸ (mem_pClosedNbhd K r r).mpr (Or.inl rfl)))
            · have := (mem_pF2 IK u).mp hu2 r hrV; have := (IK.hadj u r).mp hur; linarith
        have hsub3 : ({s1, r1, r2} : Finset (Fin n)) ⊆ K.neighborFinset s0 := by
          intro x hx; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxs | hxr1 | hxr2
          · rw [hxs]
            have := (htw s0 hs0 s1 hs1V).symm ▸ (mem_pClosedNbhd K s1 s1).mpr (Or.inl rfl)
            exact ((mem_pClosedNbhd K s0 s1).mp this).resolve_left hs1ne
          · rw [hxr1]
            have := hNb_eq ▸ (Finset.mem_inter.mp hr1).1
            exact ((mem_pClosedNbhd K s0 r1).mp this).resolve_left (fun h => hr_notV r1 (Or.inl hr1) (h ▸ hs0))
          · rw [hxr2]
            have := hNb_eq ▸ (Finset.mem_inter.mp hr2).1
            exact ((mem_pClosedNbhd K s0 r2).mp this).resolve_left (fun h => hr_notV r2 (Or.inr hr2) (h ▸ hs0))
        have hc3 : ({s1, r1, r2} : Finset (Fin n)).card = 3 := by
          have hs1_not : s1 ∉ ({r1, r2} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; push Not
            exact ⟨fun h => hr_notV r1 (Or.inl hr1) (h ▸ hs1V), fun h => hr_notV r2 (Or.inr hr2) (h ▸ hs1V)⟩
          rw [Finset.card_insert_of_notMem hs1_not, Finset.card_pair hr12_ne]
        have hle3 := Finset.card_le_card hsub3
        rw [hc3, SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs0).2] at hle3
        omega
    -- Check the two conditions for hside using single twin class!
    have hVneK : Nonempty (pVmax K : Set (Fin n)) := by obtain ⟨s, hs⟩ := pVmax_nonempty K; exact ⟨⟨s, hs⟩⟩
    have hVconn : (K.induce (pVmax K : Set (Fin n))).Connected :=
      { preconnected := fun a b => by
          by_cases hab : a = b
          · subst hab; exact SimpleGraph.Reachable.refl _
          · have ha : b.1 ∈ pClosedNbhd K a.1 := (htw a.1 a.2 b.1 b.2).symm ▸ (mem_pClosedNbhd K b.1 b.1).mpr (Or.inl rfl)
            exact SimpleGraph.Adj.reachable (((mem_pClosedNbhd K a.1 b.1).mp ha).resolve_left (fun h => hab (Subtype.ext h.symm))),
        nonempty := hVneK }
    have hNb_all : ∀ s ∈ pVmax K, pClosedNbhdSet K (pBulk K) = pClosedNbhd K s := by
      intro s hs
      rw [lem_connected_vmaxdeg_i IK hVconn]
      ext x; simp only [pClosedNbhdSet, Finset.mem_biUnion]
      exact ⟨fun ⟨t, ht, hxt⟩ => (htw t ht s hs) ▸ hxt, fun hx => ⟨s, hs, hx⟩⟩
    have hf12 : f ∈ pF1 IK ∪ pF2 IK := hfl.1 ▸ hfF
    rcases Finset.mem_union.mp hf12 with hf1 | hf2
    · refine hside _ _ _ hsep.1 h1le hf1 ?_ ?_
      · intro r hr s hs; rw [SimpleGraph.mem_neighborFinset]
        have hrN := (hNb_all s hs) ▸ (Finset.mem_inter.mp hr).1
        refine ((mem_pClosedNbhd K s r).mp hrN).resolve_left (fun h => ?_) |>.symm
        subst r
        obtain ⟨u, hu1, hur | hur⟩ := (mem_pClosedNbhdSet K _ s).mp (Finset.mem_inter.mp hr).2
        · subst hur
          exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hu1)).2 ((hNb_all s hs).symm ▸ (mem_pClosedNbhd K s s).mpr (Or.inl rfl))
        · have := (mem_pF1 IK u).mp hu1 s hs; have := (IK.hadj u s).mp hur; linarith
      · intro r hr hrV
        obtain ⟨u, hu1, hur | hur⟩ := (mem_pClosedNbhdSet K _ r).mp (Finset.mem_inter.mp hr).2
        · subst hur
          exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_left _ hu1)).2 ((hNb_all r hrV).symm ▸ (mem_pClosedNbhd K r r).mpr (Or.inl rfl))
        · have := (mem_pF1 IK u).mp hu1 r hrV; have := (IK.hadj u r).mp hur; linarith
    · refine hside _ _ _ hsep.2.1 h2le hf2 ?_ ?_
      · intro r hr s hs; rw [SimpleGraph.mem_neighborFinset]
        have hrN := (hNb_all s hs) ▸ (Finset.mem_inter.mp hr).1
        refine ((mem_pClosedNbhd K s r).mp hrN).resolve_left (fun h => ?_) |>.symm
        subst r
        obtain ⟨u, hu2, hur | hur⟩ := (mem_pClosedNbhdSet K _ s).mp (Finset.mem_inter.mp hr).2
        · subst hur
          exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hu2)).2 ((hNb_all s hs).symm ▸ (mem_pClosedNbhd K s s).mpr (Or.inl rfl))
        · have := (mem_pF2 IK u).mp hu2 s hs; have := (IK.hadj u s).mp hur; linarith
      · intro r hr hrV
        obtain ⟨u, hu2, hur | hur⟩ := (mem_pClosedNbhdSet K _ r).mp (Finset.mem_inter.mp hr).2
        · subst hur
          exact (Finset.mem_sdiff.mp (hfl.1.symm ▸ Finset.mem_union_right _ hu2)).2 ((hNb_all r hrV).symm ▸ (mem_pClosedNbhd K r r).mpr (Or.inl rfl))
        · have := (mem_pF2 IK u).mp hu2 r hrV; have := (IK.hadj u r).mp hur; linarith
  -- Now pick v0 ∈ pVmax G, w0 := σ v0 ∈ pVmax H, and extend φ : G - v0 ≃g H - w0 by v0 ↦ w0!
  obtain ⟨v0, hv0⟩ := pVmax_nonempty G
  let w0 := σ v0
  have hw0 : w0 ∈ pVmax H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← hmax_eq, ← hdeg v0]; exact (Finset.mem_filter.mp hv0).2⟩
  have hV_ge2H : 2 ≤ (pVmax H).card := by
    have hcard_eq : (pVmax G).card = (pVmax H).card := by
      refine Finset.card_bij (fun s _ => σ s) ?_ ?_ ?_
      · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hmax_eq, ← hdeg s]; exact (Finset.mem_filter.mp hs).2⟩
      · intro _ _ _ _ h; exact σ.injective h
      · intro t ht; refine ⟨σ.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply t⟩
        have := hdeg (σ.symm t); rw [σ.apply_symm_apply] at this; rw [this, hmax_eq]; exact (Finset.mem_filter.mp ht).2
    omega
  -- Prove pVmax (G - v0) = pVmax G \ {v0} (lifted), and same for H - w0!
  have hVdel_G : ∀ x : ({v0}ᶜ : Set (Fin n)), x ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))) ↔ x.1 ∈ pVmax G := by
    have hVconnG : (G.induce (pVmax G : Set (Fin n))).Connected :=
      { preconnected := fun a b => by
          by_cases hab : a = b
          · subst hab; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (((mem_pClosedNbhd G a.1 b.1).mp ((hV_twinsG a.1 a.2 b.1 b.2).symm ▸ (mem_pClosedNbhd G b.1 b.1).mpr (Or.inl rfl))).resolve_left (fun h => hab (Subtype.ext h.symm))),
        nonempty := ⟨⟨v0, hv0⟩⟩ }
    have hNbG : pClosedNbhdSet G (pBulk G) = pClosedNbhd G v0 := by
      rw [lem_connected_vmaxdeg_i IG hVconnG]
      ext x; simp only [pClosedNbhdSet, Finset.mem_biUnion]
      exact ⟨fun ⟨t, ht, hxt⟩ => (hV_twinsG t ht v0 hv0) ▸ hxt, fun hx => ⟨v0, hv0, hx⟩⟩
    obtain ⟨v1, hv1V, hv1ne⟩ : ∃ v1 ∈ pVmax G, v1 ≠ v0 := by
      have hpos : 0 < ((pVmax G).erase v0).card := by rw [Finset.card_erase_of_mem hv0]; omega
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp hpos; exact ⟨v1, (Finset.mem_erase.mp hv1).2, (Finset.mem_erase.mp hv1).1⟩
    have hv01_adj : G.Adj v0 v1 :=
      ((mem_pClosedNbhd G v0 v1).mp ((hV_twinsG v0 hv0 v1 hv1V).symm ▸ (mem_pClosedNbhd G v1 v1).mpr (Or.inl rfl))).resolve_left hv1ne
    have hmax_del : pMaxDeg (G.induce ({v0}ᶜ : Set (Fin n))) = pMaxDeg G - 1 := by
      apply le_antisymm
      · have hne : (Finset.univ : Finset ({v0}ᶜ : Set (Fin n))).Nonempty := ⟨⟨v1, hv1ne⟩, Finset.mem_univ _⟩
        conv_lhs => simp only [pMaxDeg, dif_pos hne]
        rw [Finset.max'_le_iff]
        intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
        rw [degree_induce_compl]
        by_cases hadj : G.Adj v0 x.1
        · rw [if_pos hadj]; have := degree_le_pMaxDeg G x.1; omega
        · rw [if_neg hadj]
          have hxF : x.1 ∈ pFlankVerts G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            rw [hNbG, mem_pClosedNbhd] at h; rcases h with h' | h'
            · exact x.2 h'
            · exact hadj h'⟩
          have := hflank_deg_le G IG hIG hconnG hF1G hF2G hF1_le hF2_le hV_ge2 hV_twinsG x.1 hxF
          omega
      · have hd1 : (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨v1, hv1ne⟩ = pMaxDeg G - 1 := by
          rw [degree_induce_compl, if_pos hv01_adj, (Finset.mem_filter.mp hv1V).2]
        rw [← hd1]; exact degree_le_pMaxDeg _ _
    intro x
    simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, hmax_del, degree_induce_compl]
    by_cases hadj : G.Adj v0 x.1
    · rw [if_pos hadj]
      have hpos : 1 ≤ G.degree x.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v0, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩
      have hmax_pos : 1 ≤ pMaxDeg G := le_trans hpos (degree_le_pMaxDeg G x.1)
      constructor <;> intro h <;> omega
    · rw [if_neg hadj]
      have hxF : x.1 ∈ pFlankVerts G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        rw [hNbG, mem_pClosedNbhd] at h; rcases h with h' | h'
        · exact x.2 h'
        · exact hadj h'⟩
      have hlt := hflank_deg_le G IG hIG hconnG hF1G hF2G hF1_le hF2_le hV_ge2 hV_twinsG x.1 hxF
      have hpos : 2 ≤ pMaxDeg G := by
        have := hflank_deg_le G IG hIG hconnG hF1G hF2G hF1_le hF2_le hV_ge2 hV_twinsG x.1 hxF; omega
      constructor <;> intro h <;> omega
  have hVdel_H : ∀ y : ({w0}ᶜ : Set (Fin n)), y ∈ pVmax (H.induce ({w0}ᶜ : Set (Fin n))) ↔ y.1 ∈ pVmax H := by
    have hVconnH : (H.induce (pVmax H : Set (Fin n))).Connected :=
      { preconnected := fun a b => by
          by_cases hab : a = b
          · subst hab; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (((mem_pClosedNbhd H a.1 b.1).mp ((hV_twinsH a.1 a.2 b.1 b.2).symm ▸ (mem_pClosedNbhd H b.1 b.1).mpr (Or.inl rfl))).resolve_left (fun h => hab (Subtype.ext h.symm))),
        nonempty := ⟨⟨w0, hw0⟩⟩ }
    have hNbH : pClosedNbhdSet H (pBulk H) = pClosedNbhd H w0 := by
      rw [lem_connected_vmaxdeg_i IH hVconnH]
      ext x; simp only [pClosedNbhdSet, Finset.mem_biUnion]
      exact ⟨fun ⟨t, ht, hxt⟩ => (hV_twinsH t ht w0 hw0) ▸ hxt, fun hx => ⟨w0, hw0, hx⟩⟩
    obtain ⟨w1, hw1V, hw1ne⟩ : ∃ w1 ∈ pVmax H, w1 ≠ w0 := by
      have hpos : 0 < ((pVmax H).erase w0).card := by rw [Finset.card_erase_of_mem hw0]; omega
      obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos; exact ⟨w1, (Finset.mem_erase.mp hw1).2, (Finset.mem_erase.mp hw1).1⟩
    have hw01_adj : H.Adj w0 w1 :=
      ((mem_pClosedNbhd H w0 w1).mp ((hV_twinsH w0 hw0 w1 hw1V).symm ▸ (mem_pClosedNbhd H w1 w1).mpr (Or.inl rfl))).resolve_left hw1ne
    have hmax_del : pMaxDeg (H.induce ({w0}ᶜ : Set (Fin n))) = pMaxDeg H - 1 := by
      apply le_antisymm
      · have hne : (Finset.univ : Finset ({w0}ᶜ : Set (Fin n))).Nonempty := ⟨⟨w1, hw1ne⟩, Finset.mem_univ _⟩
        conv_lhs => simp only [pMaxDeg, dif_pos hne]
        rw [Finset.max'_le_iff]
        intro d hd; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
        rw [degree_induce_compl]
        by_cases hadj : H.Adj w0 x.1
        · rw [if_pos hadj]; have := degree_le_pMaxDeg H x.1; omega
        · rw [if_neg hadj]
          have hxF : x.1 ∈ pFlankVerts H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            rw [hNbH, mem_pClosedNbhd] at h; rcases h with h' | h'
            · exact x.2 h'
            · exact hadj h'⟩
          have := hflank_deg_le H IH hIH hconnH hF1H hF2H hF1H_le hF2H_le hV_ge2H hV_twinsH x.1 hxF
          omega
      · have hd1 : (H.induce ({w0}ᶜ : Set (Fin n))).degree ⟨w1, hw1ne⟩ = pMaxDeg H - 1 := by
          rw [degree_induce_compl, if_pos hw01_adj, (Finset.mem_filter.mp hw1V).2]
        rw [← hd1]; exact degree_le_pMaxDeg _ _
    intro y
    simp only [pVmax, Finset.mem_filter, Finset.mem_univ, true_and, hmax_del, degree_induce_compl]
    by_cases hadj : H.Adj w0 y.1
    · rw [if_pos hadj]
      have hpos : 1 ≤ H.degree y.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w0, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩
      have hmax_pos : 1 ≤ pMaxDeg H := le_trans hpos (degree_le_pMaxDeg H y.1)
      constructor <;> intro h <;> omega
    · rw [if_neg hadj]
      have hyF : y.1 ∈ pFlankVerts H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        rw [hNbH, mem_pClosedNbhd] at h; rcases h with h' | h'
        · exact y.2 h'
        · exact hadj h'⟩
      have hlt := hflank_deg_le H IH hIH hconnH hF1H hF2H hF1H_le hF2H_le hV_ge2H hV_twinsH y.1 hyF
      constructor <;> intro h <;> omega
  -- Extend φ : G - v0 ≃g H - w0 by v0 ↦ w0!
  rcases cards v0 with ⟨φ⟩
  obtain ⟨v1, hv1V, hv1ne⟩ : ∃ v1 ∈ pVmax G, v1 ≠ v0 := by
    have hpos : 0 < ((pVmax G).erase v0).card := by rw [Finset.card_erase_of_mem hv0]; omega
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp hpos; exact ⟨v1, (Finset.mem_erase.mp hv1).2, (Finset.mem_erase.mp hv1).1⟩
  let u1 : ({v0}ᶜ : Set (Fin n)) := ⟨v1, hv1ne⟩
  have hu1V : u1 ∈ pVmax (G.induce ({v0}ᶜ : Set (Fin n))) := (hVdel_G u1).mpr hv1V
  have hφu1V : (φ u1).1 ∈ pVmax H := (hVdel_H (φ u1)).mp ((mem_pVmax_iso φ u1).mp hu1V)
  let f : Fin n → Fin n := fun x => if hx : x = v0 then w0 else (φ ⟨x, hx⟩).1
  let g : Fin n → Fin n := fun y => if hy : y = w0 then v0 else (φ.symm ⟨y, hy⟩).1
  have hfg : Function.LeftInverse g f := by
    intro x; dsimp only [f, g]
    by_cases hx : x = v0
    · rw [dif_pos hx, dif_pos rfl, hx]
    · have hne : (φ ⟨x, hx⟩).1 ≠ w0 := (φ ⟨x, hx⟩).2
      simp only [dif_neg hx, dif_neg hne]
      exact congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)
  have hgf : Function.RightInverse g f := by
    intro y; dsimp only [f, g]
    by_cases hy : y = w0
    · rw [dif_pos hy, dif_pos rfl, hy]
    · have hne : (φ.symm ⟨y, hy⟩).1 ≠ v0 := (φ.symm ⟨y, hy⟩).2
      simp only [dif_neg hy, dif_neg hne]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
  refine ⟨⟨⟨f, g, hfg, hgf⟩, ?_⟩⟩
  intro x y
  change H.Adj (f x) (f y) ↔ G.Adj x y
  by_cases hx : x = v0
  · subst x
    by_cases hy : y = v0
    · subst y; simp [f]
    · simp only [f, dif_pos rfl, dif_neg hy]
      have h1 : G.Adj v0 y ↔ y ∈ pClosedNbhd G v1 := by
        rw [← hV_twinsG v0 hv0 v1 hv1V, mem_pClosedNbhd]; exact ⟨Or.inr, fun h => h.resolve_left hy⟩
      have h2 : H.Adj w0 (φ ⟨y, hy⟩).1 ↔ (φ ⟨y, hy⟩).1 ∈ pClosedNbhd H (φ u1).1 := by
        rw [← hV_twinsH w0 hw0 (φ u1).1 hφu1V, mem_pClosedNbhd]
        exact ⟨Or.inr, fun h => h.resolve_left (φ ⟨y, hy⟩).2⟩
      rw [h1, h2, mem_pClosedNbhd, mem_pClosedNbhd]
      have heq : (φ ⟨y, hy⟩).1 = (φ u1).1 ↔ y = v1 := by
        rw [← Subtype.ext_iff, φ.injective.eq_iff, Subtype.ext_iff]
      have hadj_eq : H.Adj (φ u1).1 (φ ⟨y, hy⟩).1 ↔ G.Adj v1 y :=
        φ.map_rel_iff (a := u1) (b := ⟨y, hy⟩)
      rw [heq, hadj_eq]
  · by_cases hy : y = v0
    · subst y
      simp only [f, dif_pos rfl, dif_neg hx]
      have h1 : G.Adj x v0 ↔ x ∈ pClosedNbhd G v1 := by
        rw [← hV_twinsG v0 hv0 v1 hv1V, mem_pClosedNbhd]
        exact ⟨fun h => Or.inr h.symm, fun h => (h.resolve_left hx).symm⟩
      have h2 : H.Adj (φ ⟨x, hx⟩).1 w0 ↔ (φ ⟨x, hx⟩).1 ∈ pClosedNbhd H (φ u1).1 := by
        rw [← hV_twinsH w0 hw0 (φ u1).1 hφu1V, mem_pClosedNbhd]
        exact ⟨fun h => Or.inr h.symm, fun h => (h.resolve_left (φ ⟨x, hx⟩).2).symm⟩
      rw [h1, h2, mem_pClosedNbhd, mem_pClosedNbhd]
      have heq : (φ ⟨x, hx⟩).1 = (φ u1).1 ↔ x = v1 := by
        rw [← Subtype.ext_iff, φ.injective.eq_iff, Subtype.ext_iff]
      have hadj_eq : H.Adj (φ u1).1 (φ ⟨x, hx⟩).1 ↔ G.Adj v1 x :=
        φ.map_rel_iff (a := u1) (b := ⟨x, hx⟩)
      rw [heq, hadj_eq]
    · simp only [f, dif_neg hx, dif_neg hy]
      exact φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

/- ### Section 6b: lem_HFi_reconstr, Cases 1-3, and Cases 4b/5b -/

/- Helper: deleting a vertex v ∈ F2 ∩ pE G from an AnnotIso G H F2 R2 F2' R2' gives
    an AnnotIso of the reduced flank subgraph in (G - v) and (H - ψ v)! -/
lemma lem_HFi_reconstr {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (hF1H : (pF1 IH).Nonempty)
    (hF2H : (pF2 IH).Nonempty)
    (h1eq : (pF1 IG).card =
            (pF1 IH).card)
    (h2eq : (pF2 IG).card =
            (pF2 IH).card)
    (hle12 : (pF1 IG).card ≤
             (pF2 IG).card)
    (σ : Fin n ≃ Fin n)
    (hE_iff : ∀ v : Fin n, v ∈ pE G ↔ σ v ∈ pE H)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    let F1G := pF1 IG
    let F2G := pF2 IG
    let F1H := pF1 IH
    let F2H := pF2 IH
    let R1G := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F1G
    let R2G := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F2G
    let R1H := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F1H
    let R2H := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F2H
    (AnnotIso G H F1G R1G F1H R1H ∧ AnnotIso G H F2G R2G F2H R2H) ∨
    (F1G.card = F2G.card ∧ AnnotIso G H F1G R1G F2H R2H ∧ AnnotIso G H F2G R2G F1H R1H) := by
  intro F1G F2G F1H F2H R1G R2G R1H R2H
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change F1G.card = F1H.card at h1eq
  change F2G.card = F2H.card at h2eq
  change F1G.card ≤ F2G.card at hle12
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hflH := pBulk_flanks_of_tidy IH hIH hconnH
  -- Helper: reflection of a tidy interval rep is tidy and swaps F1 <-> F2!
  have hrefl : ∀ (K : SimpleGraph (Fin n)) (IK : PIntervalRep K) (hIK : PIsTidy IK),
      let IKr : PIntervalRep K :=
        { l := fun v => -IK.r v
          r := fun v => -IK.l v
          hlr := fun v => neg_le_neg (IK.hlr v)
          hadj := fun x y => by rw [IK.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
      PIsTidy IKr ∧
      pF1 IKr =
        pF2 IK ∧
      pF2 IKr =
        pF1 IK := by
    intro K IK hIK IKr
    refine ⟨fun v M hM hsub => ?_, ?_, ?_⟩
    · obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIK v M hM hsub
      exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
    · ext u; simp only [IKr, mem_pF1, mem_pF2]
      exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
    · ext w; simp only [IKr, mem_pF1, mem_pF2]
      exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
  -- Helper: given v ∈ pE G, φ : G - v ≃g H - σ v maps the two flanks of G - v to the two flanks of H - σ v!
  have hcard_dich : ∀ v ∈ pE G, ∀ φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)),
      ((∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) ∧
       (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F2H)) ∨
      ((∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F2H) ∧
       (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F1H)) := by
    intro v hvE φ
    have hfvG := flanks_of_card_in_pE (by omega) IG hIG hconnG hvE
    have hfvH := flanks_of_card_in_pE (by omega) IH hIH hconnH ((hE_iff v).mp hvE)
    let A1 := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ F1G)
    let A2 := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ F2G)
    let B1 := Finset.univ.filter (fun x : ({σ v}ᶜ : Set (Fin n)) => x.1 ∈ F1H)
    let B2 := Finset.univ.filter (fun x : ({σ v}ᶜ : Set (Fin n)) => x.1 ∈ F2H)
    have hmem_F : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ A1 ∪ A2 ↔ φ x ∈ B1 ∪ B2 := fun x => by
      rw [← hfvG.1, ← hfvH.1]; exact mem_pFlankVerts_iso φ x
    by_cases hA1 : A1.Nonempty
    · obtain ⟨a1, ha1⟩ := hA1
      have hfa1 := (hmem_F a1).mp (Finset.mem_union_left _ ha1)
      rcases Finset.mem_union.mp hfa1 with hb1 | hb2
      · left
        have h1 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ A1 ↔ φ x ∈ B1 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_left _ hx)) with h | h
            · exact h
            · exfalso
              have heq := (pSideEqv_iso φ (pBulk _) a1 x).mp (hfvG.2.2.1 a1 ha1 x hx)
              rw [pBulk_image_iso φ] at heq
              exact hfvH.2.2.2.2.1 (φ a1) hb1 (φ x) h heq
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_left _ hfx)) with h | h
            · exact h
            · exfalso
              have heq := (pSideEqv_iso φ (pBulk _) a1 x).mpr (by rw [pBulk_image_iso φ]; exact hfvH.2.2.1 (φ a1) hb1 (φ x) hfx)
              exact hfvG.2.2.2.2.1 a1 ha1 x h heq
        have h2 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ A2 ↔ φ x ∈ B2 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_right _ hx)) with h | h
            · exact (Finset.disjoint_left.mp hfvG.2.1 ((h1 x).mpr h) hx).elim
            · exact h
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_right _ hfx)) with h | h
            · exact (Finset.disjoint_left.mp hfvH.2.1 ((h1 x).mp h) hfx).elim
            · exact h
        exact ⟨fun x => by simpa [A1, B1] using h1 x, fun x => by simpa [A2, B2] using h2 x⟩
      · right
        have h1 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ A1 ↔ φ x ∈ B2 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_left _ hx)) with h | h
            · exfalso
              have heq := (pSideEqv_iso φ (pBulk _) a1 x).mp (hfvG.2.2.1 a1 ha1 x hx)
              rw [pBulk_image_iso φ] at heq
              exact hfvH.2.2.2.2.1 (φ x) h (φ a1) hb2 (Relation.EqvGen.symm _ _ heq)
            · exact h
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_right _ hfx)) with h | h
            · exact h
            · exfalso
              have heq := (pSideEqv_iso φ (pBulk _) a1 x).mpr (by rw [pBulk_image_iso φ]; exact hfvH.2.2.2.1 (φ a1) hb2 (φ x) hfx)
              exact hfvG.2.2.2.2.1 a1 ha1 x h heq
        have h2 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ A2 ↔ φ x ∈ B1 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_right _ hx)) with h | h
            · exact h
            · exact (Finset.disjoint_left.mp hfvG.2.1 ((h1 x).mpr h) hx).elim
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_left _ hfx)) with h | h
            · exact (Finset.disjoint_left.mp hfvH.2.1 hfx ((h1 x).mp h)).elim
            · exact h
        exact ⟨fun x => by simpa [A1, B2] using h1 x, fun x => by simpa [A2, B1] using h2 x⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hA1
      by_cases hA2 : A2.Nonempty
      · obtain ⟨a2, ha2⟩ := hA2
        have hfa2 := (hmem_F a2).mp (Finset.mem_union_right _ ha2)
        rcases Finset.mem_union.mp hfa2 with hb1 | hb2
        · right
          have hB2e : B2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            have hx := (hmem_F (φ.symm y)).mpr (by simpa using Finset.mem_union_right _ hy)
            rw [hA1, Finset.empty_union] at hx
            have heq := (pSideEqv_iso φ (pBulk _) a2 (φ.symm y)).mp (hfvG.2.2.2.1 a2 ha2 _ hx)
            rw [pBulk_image_iso φ, φ.apply_symm_apply] at heq
            exact hfvH.2.2.2.2.1 (φ a2) hb1 y hy heq
          refine ⟨fun x => ?_, fun x => ?_⟩
          · have h1 : x ∉ A1 := by rw [hA1]; exact Finset.notMem_empty _
            have h2 : φ x ∉ B2 := by rw [hB2e]; exact Finset.notMem_empty _
            simpa [A1, B2] using iff_of_false h1 h2
          · have := hmem_F x; rw [hA1, hB2e, Finset.empty_union, Finset.union_empty] at this
            simpa [A2, B1] using this
        · left
          have hB1e : B1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            have hx := (hmem_F (φ.symm y)).mpr (by simpa using Finset.mem_union_left _ hy)
            rw [hA1, Finset.empty_union] at hx
            have heq := (pSideEqv_iso φ (pBulk _) a2 (φ.symm y)).mp (hfvG.2.2.2.1 a2 ha2 _ hx)
            rw [pBulk_image_iso φ, φ.apply_symm_apply] at heq
            exact hfvH.2.2.2.2.1 y hy (φ a2) hb2 (Relation.EqvGen.symm _ _ heq)
          refine ⟨fun x => ?_, fun x => ?_⟩
          · have h1 : x ∉ A1 := by rw [hA1]; exact Finset.notMem_empty _
            have h2 : φ x ∉ B1 := by rw [hB1e]; exact Finset.notMem_empty _
            simpa [A1, B1] using iff_of_false h1 h2
          · have := hmem_F x; rw [hA1, hB1e, Finset.empty_union, Finset.empty_union] at this
            simpa [A2, B2] using this
      · rw [Finset.not_nonempty_iff_eq_empty] at hA2
        have hBe : B1 = ∅ ∧ B2 = ∅ := by
          have h0 : B1 ∪ B2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            have hx := (hmem_F (φ.symm y)).mpr (by simpa using hy)
            rw [hA1, hA2, Finset.union_empty] at hx; exact Finset.notMem_empty _ hx
          exact Finset.union_eq_empty.mp h0
        left
        exact ⟨fun x => by
            have h1 : x ∉ A1 := hA1.symm ▸ Finset.notMem_empty x
            have h2 : φ x ∉ B1 := hBe.1.symm ▸ Finset.notMem_empty (φ x)
            simp only [A1, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact iff_of_false h1 h2,
          fun x => by
            have h1 : x ∉ A2 := hA2.symm ▸ Finset.notMem_empty x
            have h2 : φ x ∉ B2 := hBe.2.symm ▸ Finset.notMem_empty (φ x)
            simp only [A2, B2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact iff_of_false h1 h2⟩
  -- Helper: from card_dich + card sizes, extract which flank maps where!
  have hcard_map_card : ∀ (v : Fin n) (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))
      (SG SH : Finset (Fin n)), (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ SG ↔ (φ x).1 ∈ SH) →
      (SG.erase v).card = (SH.erase (σ v)).card := by
    intro v φ SG SH hmap
    have h1 : (SG.erase v).card = (Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ SG)).card := by
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x hx; exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
    have h2 : (SH.erase (σ v)).card = (Finset.univ.filter (fun y : ({σ v}ᶜ : Set (Fin n)) => y.1 ∈ SH)).card := by
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro y hy; exact ⟨y.1, Finset.mem_erase.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩
    rw [h1, h2]
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap x).mp (Finset.mem_filter.mp hx).2⟩
    · intro _ _ _ _ h; exact φ.injective h
    · intro y hy; exact ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap (φ.symm y)).mpr (by simpa using (Finset.mem_filter.mp hy).2)⟩, φ.apply_symm_apply y⟩
  -- Helper: get AnnotIso on F2 via reflection!
  have hAnn_F2_from_F1 : ∀ (v : Fin n) (hvE : v ∈ pE G) (hv1 : v ∈ F1G) (hw1 : σ v ∈ F1H)
      (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n))),
      (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F2H) →
      AnnotIso G H F2G R2G F2H R2H := by
    intro v hvE hv1 hw1 φ hmap2
    obtain ⟨hIGr, hF1r, hF2r⟩ := hrefl G IG hIG
    obtain ⟨hIHr, hF1Hr, hF2Hr⟩ := hrefl H IH hIH
    have h := annotIso_untouched_flank hn _ hIGr _ hIHr hconnG hconnH
      (hF1r.symm ▸ hF2G) (hF2r.symm ▸ hF1G) (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
      hvE ((hE_iff v).mp hvE) (hF2r.symm ▸ hv1) (hF2Hr.symm ▸ hw1) φ
      (fun x => by rw [hF1r, hF1Hr]; exact hmap2 x)
    rwa [hF1r, hF1Hr] at h
  have hAnn_F1_F2H_from_F2_F1H : ∀ (v : Fin n) (hvE : v ∈ pE G) (hv2 : v ∈ F2G) (hw1 : σ v ∈ F1H)
      (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n))),
      (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F2H) →
      AnnotIso G H F1G R1G F2H R2H := by
    intro v hvE hv2 hw1 φ hmap
    obtain ⟨hIHr, hF1Hr, hF2Hr⟩ := hrefl H IH hIH
    have h := annotIso_untouched_flank hn IG hIG _ hIHr hconnG hconnH
      hF1G hF2G (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
      hvE ((hE_iff v).mp hvE) hv2 (hF2Hr.symm ▸ hw1) φ
      (fun x => by rw [hF1Hr]; exact hmap x)
    rwa [hF1Hr] at h
  have hAnn_F2_F1H_from_F1_F2H : ∀ (v : Fin n) (hvE : v ∈ pE G) (hv1 : v ∈ F1G) (hw2 : σ v ∈ F2H)
      (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n))),
      (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F1H) →
      AnnotIso G H F2G R2G F1H R1H := by
    intro v hvE hv1 hw2 φ hmap
    obtain ⟨hIGr, hF1r, hF2r⟩ := hrefl G IG hIG
    have h := annotIso_untouched_flank hn _ hIGr IH hIH hconnG hconnH
      (hF1r.symm ▸ hF2G) (hF2r.symm ▸ hF1G) hF1H hF2H
      hvE ((hE_iff v).mp hvE) (hF2r.symm ▸ hv1) hw2 φ
      (fun x => by rw [hF1r]; exact hmap x)
    rwa [hF1r] at h
  -- Split into |F1G| = |F2G| vs |F1G| < |F2G|!
  by_cases heq12 : F1G.card = F2G.card
  · -- |F1G| = |F2G| = |F1H| = |F2H|!
    obtain ⟨v1, hv1F, hv1E, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
    obtain ⟨v2, hv2F, hv2E, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
    rcases cards v1 with ⟨φ1⟩
    rcases cards v2 with ⟨φ2⟩
    have h1not2 : v1 ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1F
    have h2not1 : v2 ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2F
    have hw1F : σ v1 ∈ F1H ∪ F2H := hflH.1 ▸ pE_subset_flanks H ((hE_iff v1).mp hv1E)
    have hw2F : σ v2 ∈ F1H ∪ F2H := hflH.1 ▸ pE_subset_flanks H ((hE_iff v2).mp hv2E)
    -- Analyze σ v1 and σ v2!
    rcases Finset.mem_union.mp hw1F with hw1_1 | hw1_2
    · have hw1_n2 : σ v1 ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1_1
      have hmap1 : ∀ x : ({v1}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ1 x).1 ∈ F2H := by
        rcases hcard_dich v1 hv1E φ1 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exfalso
          have hc := hcard_map_card v1 φ1 F2G F1H h
          rw [Finset.erase_eq_of_notMem h1not2, Finset.card_erase_of_mem hw1_1] at hc
          have hpos : 1 ≤ F1H.card := Finset.card_pos.mpr hF1H; omega
      have hAnn22 : AnnotIso G H F2G R2G F2H R2H := hAnn_F2_from_F1 v1 hv1E hv1F hw1_1 φ1 hmap1
      rcases Finset.mem_union.mp hw2F with hw2_1 | hw2_2
      · -- σ v2 ∈ F1H ⇒ AnnotIso F1G R1G F2H R2H!
        have hw2_n2 : σ v2 ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw2_1
        have hmap2 : ∀ x : ({v2}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ2 x).1 ∈ F2H := by
          rcases hcard_dich v2 hv2E φ2 with ⟨h, _⟩ | ⟨h, _⟩
          · exfalso
            have hc := hcard_map_card v2 φ2 F1G F1H h
            rw [Finset.erase_eq_of_notMem h2not1, Finset.card_erase_of_mem hw2_1] at hc
            have hpos : 1 ≤ F1H.card := Finset.card_pos.mpr hF1H; omega
          · exact h
        have hAnn12 : AnnotIso G H F1G R1G F2H R2H := hAnn_F1_F2H_from_F2_F1H v2 hv2E hv2F hw2_1 φ2 hmap2
        -- Now pick w ∈ F2H ∩ pE H, pull back to u = σ.symm w ∈ pE G!
        obtain ⟨w0, hw0F2, hw0E, _⟩ := pE_simplicial_right (by omega) IH hIH hconnH hF2H
        let u0 := σ.symm w0
        have hsu0 : σ u0 = w0 := σ.apply_symm_apply w0
        have hu0E : u0 ∈ pE G := (hE_iff u0).mpr (hsu0.symm ▸ hw0E)
        have hu0F : u0 ∈ F1G ∪ F2G := hflG.1 ▸ pE_subset_flanks G hu0E
        rcases cards u0 with ⟨φ0⟩
        have hw0_n1 : w0 ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw0F2
        rcases Finset.mem_union.mp hu0F with hu0_1 | hu0_2
        · have hu0_n2 : u0 ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hu0_1
          have hmap0 : ∀ x : ({u0}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ0 x).1 ∈ F1H := by
            rcases hcard_dich u0 hu0E φ0 with ⟨_, h⟩ | ⟨_, h⟩
            · exfalso
              have hc := hcard_map_card u0 φ0 F2G F2H h
              rw [Finset.erase_eq_of_notMem hu0_n2, hsu0, Finset.card_erase_of_mem hw0F2] at hc
              have hpos : 1 ≤ F2H.card := Finset.card_pos.mpr hF2H
              dsimp only [F1G, F2G, F1H, F2H] at hc h1eq h2eq heq12 hpos; omega
            · exact h
          have hAnn21 := hAnn_F2_F1H_from_F1_F2H u0 hu0E hu0_1 (hsu0.symm ▸ hw0F2) φ0 hmap0
          exact Or.inr ⟨heq12, hAnn12, hAnn21⟩
        · have hu0_n1 : u0 ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hu0_2
          have hmap0 : ∀ x : ({u0}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ0 x).1 ∈ F1H := by
            rcases hcard_dich u0 hu0E φ0 with ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exfalso
              have hc := hcard_map_card u0 φ0 F1G F2H h
              rw [Finset.erase_eq_of_notMem hu0_n1, hsu0, Finset.card_erase_of_mem hw0F2] at hc
              have hpos : 1 ≤ F2H.card := Finset.card_pos.mpr hF2H
              dsimp only [F1G, F2G, F1H, F2H] at hc h1eq h2eq heq12 hpos; omega
          have hAnn11 := annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
            hu0E ((hE_iff u0).mp hu0E) hu0_2 (hsu0.symm ▸ hw0F2) φ0 hmap0
          exact Or.inl ⟨hAnn11, hAnn22⟩
      · -- σ v2 ∈ F2H ⇒ AnnotIso F1G R1G F1H R1H!
        have hw2_n1 : σ v2 ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2_2
        have hmap2 : ∀ x : ({v2}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ2 x).1 ∈ F1H := by
          rcases hcard_dich v2 hv2E φ2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exfalso
            have hc := hcard_map_card v2 φ2 F1G F2H h
            rw [Finset.erase_eq_of_notMem h2not1, Finset.card_erase_of_mem hw2_2] at hc
            have hpos : 1 ≤ F2H.card := Finset.card_pos.mpr hF2H; omega
        have hAnn11 := annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
          hv2E ((hE_iff v2).mp hv2E) hv2F hw2_2 φ2 hmap2
        exact Or.inl ⟨hAnn11, hAnn22⟩
    · -- σ v1 ∈ F2H ⇒ AnnotIso F2G R2G F1H R1H!
      have hw1_n1 : σ v1 ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw1_2
      have hmap1 : ∀ x : ({v1}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ1 x).1 ∈ F1H := by
        rcases hcard_dich v1 hv1E φ1 with ⟨_, h⟩ | ⟨_, h⟩
        · exfalso
          have hc := hcard_map_card v1 φ1 F2G F2H h
          rw [Finset.erase_eq_of_notMem h1not2, Finset.card_erase_of_mem hw1_2] at hc
          have hpos : 1 ≤ F2H.card := Finset.card_pos.mpr hF2H; omega
        · exact h
      have hAnn21 := hAnn_F2_F1H_from_F1_F2H v1 hv1E hv1F hw1_2 φ1 hmap1
      rcases Finset.mem_union.mp hw2F with hw2_1 | hw2_2
      · have hw2_n2 : σ v2 ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw2_1
        have hmap2 : ∀ x : ({v2}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ2 x).1 ∈ F2H := by
          rcases hcard_dich v2 hv2E φ2 with ⟨h, _⟩ | ⟨h, _⟩
          · exfalso
            have hc := hcard_map_card v2 φ2 F1G F1H h
            rw [Finset.erase_eq_of_notMem h2not1, Finset.card_erase_of_mem hw2_1] at hc
            have hpos : 1 ≤ F1H.card := Finset.card_pos.mpr hF1H; omega
          · exact h
        have hAnn12 := hAnn_F1_F2H_from_F2_F1H v2 hv2E hv2F hw2_1 φ2 hmap2
        exact Or.inr ⟨heq12, hAnn12, hAnn21⟩
      · have hw2_n1 : σ v2 ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2_2
        have hmap2 : ∀ x : ({v2}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ2 x).1 ∈ F1H := by
          rcases hcard_dich v2 hv2E φ2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exfalso
            have hc := hcard_map_card v2 φ2 F1G F2H h
            rw [Finset.erase_eq_of_notMem h2not1, Finset.card_erase_of_mem hw2_2] at hc
            have hpos : 1 ≤ F2H.card := Finset.card_pos.mpr hF2H; omega
        have hAnn11 := annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
          hv2E ((hE_iff v2).mp hv2E) hv2F hw2_2 φ2 hmap2
        -- Pick w0 ∈ F1H ∩ pE H, pull back to u0 = σ.symm w0!
        obtain ⟨w0, hw0F1, hw0E, _⟩ := pE_simplicial_left (by omega) IH hIH hconnH hF1H
        let u0 := σ.symm w0
        have hsu0 : σ u0 = w0 := σ.apply_symm_apply w0
        have hu0E : u0 ∈ pE G := (hE_iff u0).mpr (hsu0.symm ▸ hw0E)
        have hu0F : u0 ∈ F1G ∪ F2G := hflG.1 ▸ pE_subset_flanks G hu0E
        rcases cards u0 with ⟨φ0⟩
        rcases Finset.mem_union.mp hu0F with hu0_1 | hu0_2
        · have hu0_n2 : u0 ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hu0_1
          have hmap0 : ∀ x : ({u0}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ0 x).1 ∈ F2H := by
            rcases hcard_dich u0 hu0E φ0 with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exfalso
              have hc := hcard_map_card u0 φ0 F2G F1H h
              rw [Finset.erase_eq_of_notMem hu0_n2, hsu0, Finset.card_erase_of_mem hw0F1] at hc
              have hpos : 1 ≤ F1H.card := Finset.card_pos.mpr hF1H
              dsimp only [F1G, F2G, F1H, F2H] at hc h1eq h2eq heq12 hpos; omega
          have hAnn22 := hAnn_F2_from_F1 u0 hu0E hu0_1 (hsu0.symm ▸ hw0F1) φ0 hmap0
          exact Or.inl ⟨hAnn11, hAnn22⟩
        · have hu0_n1 : u0 ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hu0_2
          have hmap0 : ∀ x : ({u0}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ0 x).1 ∈ F2H := by
            rcases hcard_dich u0 hu0E φ0 with ⟨h, _⟩ | ⟨h, _⟩
            · exfalso
              have hc := hcard_map_card u0 φ0 F1G F1H h
              rw [Finset.erase_eq_of_notMem hu0_n1, hsu0, Finset.card_erase_of_mem hw0F1] at hc
              have hpos : 1 ≤ F1H.card := Finset.card_pos.mpr hF1H
              dsimp only [F1G, F2G, F1H, F2H] at hc h1eq h2eq heq12 hpos; omega
            · exact h
          have hAnn12 := hAnn_F1_F2H_from_F2_F1H u0 hu0E hu0_2 (hsu0.symm ▸ hw0F1) φ0 hmap0
          exact Or.inr ⟨heq12, hAnn12, hAnn21⟩
  · -- |F1G| < |F2G|!
    have hlt12 : F1G.card < F2G.card := lt_of_le_of_ne hle12 heq12
    -- First: σ maps F1G ∩ pE G ↔ F1H ∩ pE H and F2G ∩ pE G ↔ F2H ∩ pE H!
    have hσ_side : ∀ v ∈ pE G, (v ∈ F1G ↔ σ v ∈ F1H) ∧ (v ∈ F2G ↔ σ v ∈ F2H) := by
      intro v hvE
      rcases cards v with ⟨φ⟩
      have hvF : v ∈ F1G ∪ F2G := hflG.1 ▸ pE_subset_flanks G hvE
      have hwF : σ v ∈ F1H ∪ F2H := hflH.1 ▸ pE_subset_flanks H ((hE_iff v).mp hvE)
      have h1_imp : v ∈ F1G → σ v ∈ F1H := by
        intro hv1
        have hnot2 : v ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1
        rcases Finset.mem_union.mp hwF with hw1 | hw2
        · exact hw1
        · exfalso
          have hnot1 : σ v ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2
          rcases hcard_dich v hvE φ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hc := hcard_map_card v φ F2G F2H h2
            rw [Finset.erase_eq_of_notMem hnot2, Finset.card_erase_of_mem hw2] at hc; omega
          · have hc := hcard_map_card v φ F2G F1H h2
            rw [Finset.erase_eq_of_notMem hnot2, Finset.erase_eq_of_notMem hnot1] at hc; omega
      have h2_imp : v ∈ F2G → σ v ∈ F2H := by
        intro hv2
        have hnot1 : v ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2
        rcases Finset.mem_union.mp hwF with hw1 | hw2
        · exfalso
          have hnot2 : σ v ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1
          rcases hcard_dich v hvE φ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hc := hcard_map_card v φ F2G F2H h2
            rw [Finset.card_erase_of_mem hv2, Finset.erase_eq_of_notMem hnot2] at hc; omega
          · have hc := hcard_map_card v φ F1G F2H h1
            rw [Finset.erase_eq_of_notMem hnot1, Finset.erase_eq_of_notMem hnot2] at hc; omega
        · exact hw2
      refine ⟨⟨h1_imp, fun hw1 => ?_⟩, ⟨h2_imp, fun hw2 => ?_⟩⟩
      · rcases Finset.mem_union.mp hvF with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hflH.2.1 hw1 (h2_imp h)).elim
      · rcases Finset.mem_union.mp hvF with h | h
        · exact (Finset.disjoint_left.mp hflH.2.1 (h1_imp h) hw2).elim
        · exact h
    -- Step 1: AnnotIso G H F2G R2G F2H R2H via v1 ∈ F1G ∩ pE G!
    obtain ⟨v1, hv1F, hv1E, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
    have hw1F : σ v1 ∈ F1H := (hσ_side v1 hv1E).1.mp hv1F
    rcases cards v1 with ⟨φ1⟩
    have hmap12 : ∀ x : ({v1}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ1 x).1 ∈ F2H := by
      have hnot2 : v1 ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1F
      have hwnot2 : σ v1 ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1F
      rcases hcard_dich v1 hv1E φ1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exfalso
        have hc := hcard_map_card v1 φ1 F2G F1H h
        rw [Finset.erase_eq_of_notMem hnot2, Finset.card_erase_of_mem hw1F] at hc; omega
    have hAnn22 : AnnotIso G H F2G R2G F2H R2H := hAnn_F2_from_F1 v1 hv1E hv1F hw1F φ1 hmap12
    -- Step 2: AnnotIso G H F1G R1G F1H R1H!
    by_cases hgap : F1G.card + 1 < F2G.card
    · obtain ⟨v2, hv2F, hv2E, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
      have hw2F : σ v2 ∈ F2H := (hσ_side v2 hv2E).2.mp hv2F
      rcases cards v2 with ⟨φ2⟩
      have hmap21 : ∀ x : ({v2}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ2 x).1 ∈ F1H := by
        have hnot1 : v2 ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2F
        have hwnot1 : σ v2 ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2F
        rcases hcard_dich v2 hv2E φ2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso
          have hc := hcard_map_card v2 φ2 F1G F2H h
          rw [Finset.erase_eq_of_notMem hnot1, Finset.card_erase_of_mem hw2F] at hc; omega
      have hAnn11 := annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
        hv2E ((hE_iff v2).mp hv2E) hv2F hw2F φ2 hmap21
      exact Or.inl ⟨hAnn11, hAnn22⟩
    · -- |F1G| + 1 = |F2G|! Use our 3-step chain with ψ : G[F2G ∪ R2G] ≃g H[F2H ∪ R2H]!
      have hstep1 : F1G.card + 1 = F2G.card := by omega
      -- If ANY v ∈ F2G ∩ pE G has φ_v mapping F1G ↔ F1H, done immediately!
      by_cases hex_good : ∃ v ∈ F2G, ∃ hvE : v ∈ pE G,
          ∃ φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)),
          ∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H
      · obtain ⟨v, hv2, hvE, φ, hmap⟩ := hex_good
        have hw2 : σ v ∈ F2H := (hσ_side v hvE).2.mp hv2
        exact Or.inl ⟨annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
          hvE ((hE_iff v).mp hvE) hv2 hw2 φ hmap, hAnn22⟩
      · -- For EVERY v ∈ F2G ∩ pE G, φ_v swaps F1G ↔ F2H \ {σ v} and F2G \ {v} ↔ F1H!
        obtain ⟨v0, hv0F2, hv0E, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
        obtain ⟨ψ, hψ_adj, hψ_R, hψ_deg⟩ := hAnn22
        let w0_sub := ψ ⟨v0, Finset.mem_union_left _ hv0F2⟩
        let w0 := w0_sub.1
        have hw0F2 : w0 ∈ F2H := by
          have hmem := w0_sub.2
          have hnotR : w0 ∉ R2H := fun h => by
            have := (hψ_R ⟨v0, Finset.mem_union_left _ hv0F2⟩).mpr h
            exact (Finset.mem_sdiff.mp (hflG.1.symm ▸ Finset.mem_union_right _ hv0F2)).2 (Finset.mem_inter.mp this).1
          simp only [Finset.mem_union] at hmem; tauto
        -- Show w0 ∈ pE H! (Because G - v0 is connected ⇒ G[F2G ∪ R2G] - v0 is connected ⇒ H[F2H ∪ R2H] - w0 is connected ⇒ H - w0 is connected!)
        have hw0E : w0 ∈ pE H := by
          have hsepH := lem_flanks_clean_sep hn IH hIH hconnH hF1H hF2H
          have hsepG := lem_flanks_clean_sep hn IG hIG hconnG hF1G hF2G
          have hconnGv0 : (G.induce ({v0}ᶜ : Set (Fin n))).Connected := (Finset.mem_filter.mp hv0E).2.1
          -- Show every u ∈ F2G \ {v0} can reach some r ∈ R2G inside G[(F2G ∪ R2G) \ {v0}]!
          have hreach_R2G : ∀ (u : Fin n) (hu : u ∈ F2G) (huv : u ≠ v0),
              ∃ (r : Fin n) (hr : r ∈ R2G), (G.induce (((F2G ∪ R2G) \ {v0} : Finset (Fin n)) : Set (Fin n))).Reachable
                ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R2G hu, Finset.notMem_singleton.mpr huv⟩⟩
                ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right F2G hr, Finset.notMem_singleton.mpr (fun (h : r = v0) =>
                  Finset.disjoint_left.mp hsepG.2.1.1 hv0F2 (h ▸ hr))⟩⟩ := by
            intro u huF2 huv0
            obtain ⟨s0, hs0⟩ := pVmax_nonempty G
            have hs0B2 : s0 ∈ Finset.univ \ (F2G ∪ R2G) := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
              rcases Finset.mem_union.mp h with hF | hR
              · have := (mem_pF2 IG s0).mp hF s0 hs0; linarith [IG.hlr s0]
              · obtain ⟨_, hRF⟩ := Finset.mem_inter.mp hR
                rw [mem_pClosedNbhdSet] at hRF
                obtain ⟨f, hf2, hfs⟩ := hRF
                rcases hfs with rfl | hfs
                · have := (mem_pF2 IG s0).mp hf2 s0 hs0; linarith [IG.hlr s0]
                · have := (mem_pF2 IG f).mp hf2 s0 hs0; have := (IG.hadj f s0).mp hfs; linarith
            have hs0ne : s0 ≠ v0 := fun h => by
              subst h; exact (Finset.mem_sdiff.mp hs0B2).2 (Finset.mem_union_left _ hv0F2)
            obtain ⟨p⟩ := hconnGv0 ⟨u, huv0⟩ ⟨s0, hs0ne⟩
            -- First vertex of p in R2G!
            suffices ∀ (a b : ({v0}ᶜ : Set (Fin n))) (q : (G.induce ({v0}ᶜ : Set (Fin n))).Walk a b),
                b.1 = s0 → (ha : a.1 ∈ F2G) → ∃ (r : Fin n) (hr : r ∈ R2G),
                  (G.induce (((F2G ∪ R2G) \ {v0} : Finset (Fin n)) : Set (Fin n))).Reachable
                    ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R2G ha, Finset.notMem_singleton.mpr a.2⟩⟩
                    ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right F2G hr, Finset.notMem_singleton.mpr (fun (h : r = v0) =>
                      Finset.disjoint_left.mp hsepG.2.1.1 hv0F2 (h ▸ hr))⟩⟩ by
              exact this ⟨u, huv0⟩ ⟨s0, hs0ne⟩ p rfl huF2
            intro a b q
            induction q with
            | nil => intro hb ha; exact ((Finset.mem_sdiff.mp hs0B2).2 (Finset.mem_union_left _ (hb ▸ ha))).elim
            | @cons x y _ hxy q' ih =>
              intro hz hxF2
              by_cases hyR : y.1 ∈ R2G
              · refine ⟨y.1, hyR, SimpleGraph.Adj.reachable hxy⟩
              · have hyF2 : y.1 ∈ F2G := by
                  have hcov := hsepG.2.1.2.2.2.1.symm ▸ Finset.mem_univ y.1
                  simp only [Finset.mem_union] at hcov
                  rcases hcov with (h1 | h2) | h3
                  · exact h1
                  · exact (hyR h2).elim
                  · exact (hsepG.2.1.2.2.2.2.1 x.1 hxF2 y.1 h3 hxy).elim
                obtain ⟨r, hrR, hreach⟩ := ih hz hyF2
                exact ⟨r, hrR, (SimpleGraph.Adj.reachable (show (G.induce (((F2G ∪ R2G) \ {v0} : Finset (Fin n)) : Set (Fin n))).Adj
                  ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R2G hxF2, Finset.notMem_singleton.mpr x.2⟩⟩
                  ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R2G hyF2, Finset.notMem_singleton.mpr y.2⟩⟩ from hxy)).trans hreach⟩
          -- Transport via ψ to H: every y ∈ F2H \ {w0} reaches some r' ∈ R2H in H - w0!
          have hconnHw0 : (H.induce ({w0}ᶜ : Set (Fin n))).Connected := by
            have hR2H_ne : R2H.Nonempty := by
              obtain ⟨u, hu⟩ := hF2H; obtain ⟨s0, hs0⟩ := pVmax_nonempty H
              obtain ⟨p⟩ := hconnH u s0
              -- Wait: pull from F2G having a neighbor in R2G via ψ!
              obtain ⟨u0, hu0F, hu0v⟩ : ∃ u0 ∈ F2G, u0 ≠ v0 := by
                have h2ge : 2 ≤ F2G.card := by have h1pos : 0 < F1G.card := Finset.card_pos.mpr hF1G; omega
                have hpos : 0 < (F2G.erase v0).card := by rw [Finset.card_erase_of_mem (show v0 ∈ F2G from hv0F2)]; omega
                obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hpos; exact ⟨u0, (Finset.mem_erase.mp hu0).2, (Finset.mem_erase.mp hu0).1⟩
              obtain ⟨r, hrR, _⟩ := hreach_R2G u0 hu0F hu0v
              exact ⟨(ψ ⟨r, Finset.mem_union_right _ hrR⟩).1, (hψ_R ⟨r, _⟩).mp hrR⟩
            obtain ⟨r0, hr0R⟩ := hR2H_ne
            have hr0ne : r0 ≠ w0 := fun h => Finset.disjoint_left.mp hsepH.2.1.1 (h ▸ hw0F2) hr0R
            -- Every vertex in B2H ∪ R2H reaches r0 in H - w0 (because no path in H between B2H ∪ R2H needs w0:
            -- any visit to F2H enters and exits through the clique R2H!)
            have hreach_BR : ∀ x : ({w0}ᶜ : Set (Fin n)), x.1 ∉ F2H →
                (H.induce ({w0}ᶜ : Set (Fin n))).Reachable x ⟨r0, hr0ne⟩ := by
              intro x hxnotF
              obtain ⟨p, hp⟩ := hconnH.exists_walk_length_eq_dist x.1 r0
              have hpath := p.isPath_of_length_eq_dist hp
              -- Walk p from x ∉ F2H to r0 ∈ R2H: if p ever visits F2H, it must first hit R2H,
              -- and any vertex in R2H is adjacent (or equal) to r0 (since R2H is a clique)!
              suffices ∀ (a0 b0 : Fin n) (q : H.Walk a0 b0), b0 = r0 → a0 ∉ F2H → (ha0 : a0 ≠ w0) →
                  (H.induce ({w0}ᶜ : Set (Fin n))).Reachable ⟨a0, ha0⟩ ⟨r0, hr0ne⟩ by
                exact this x.1 r0 p rfl hxnotF x.2
              intro a0 b0 q
              induction q with
              | nil =>
                intro hb _ ha0
                have heq : (⟨_, ha0⟩ : ({w0}ᶜ : Set (Fin n))) = ⟨r0, hr0ne⟩ := Subtype.ext hb
                rw [heq]
              | @cons u v _ huv q' ih =>
                intro hz huNotF huNe
                by_cases huR : u ∈ R2H
                · by_cases hur0 : u = r0
                  · have heq : (⟨u, huNe⟩ : ({w0}ᶜ : Set (Fin n))) = ⟨r0, hr0ne⟩ := Subtype.ext hur0
                    rw [heq]
                  · exact SimpleGraph.Adj.reachable (hsepH.2.1.2.2.2.2.2.1 u huR r0 hr0R hur0)
                · -- u ∈ B2H, so v cannot be in F2H (since E(F2H, B2H) = ∅)!
                  have hvNotF : v ∉ F2H := by
                    intro hvF
                    have huB : u ∈ Finset.univ \ (F2H ∪ R2H) :=
                      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [Finset.mem_union]; push Not; exact ⟨huNotF, huR⟩⟩
                    exact hsepH.2.1.2.2.2.2.1 v hvF u huB huv.symm
                  have hvne : v ≠ w0 := fun h => hvNotF (h ▸ hw0F2)
                  exact (SimpleGraph.Adj.reachable (G := H.induce ({w0}ᶜ : Set (Fin n))) (show (H.induce ({w0}ᶜ : Set (Fin n))).Adj ⟨u, huNe⟩ ⟨v, hvne⟩ from huv)).trans (ih hz hvNotF hvne)
            have hreach_all : ∀ x : ({w0}ᶜ : Set (Fin n)), (H.induce ({w0}ᶜ : Set (Fin n))).Reachable x ⟨r0, hr0ne⟩ := by
              intro x
              by_cases hxF : x.1 ∈ F2H
              · -- Pull back via ψ.symm to u ∈ F2G \ {v0}, get path to r ∈ R2G, push forward via ψ to R2H!
                let u_sub := ψ.symm ⟨x.1, Finset.mem_union_left _ hxF⟩
                have huF2 : u_sub.1 ∈ F2G := by
                  have hmem := u_sub.2
                  have hnotR : u_sub.1 ∉ R2G := fun h => by
                    have := (hψ_R u_sub).mp h
                    simp [u_sub] at this
                    exact Finset.disjoint_left.mp hsepH.2.1.1 hxF this
                  exact (Finset.mem_union.mp hmem).resolve_right hnotR
                have huv0 : u_sub.1 ≠ v0 := fun h => x.2 (by
                  have h1 : u_sub = ⟨v0, Finset.mem_union_left _ hv0F2⟩ := Subtype.ext h
                  have h2 := congrArg (fun z => (ψ z).1) h1
                  simpa [u_sub, w0, w0_sub] using h2)
                obtain ⟨r, hrR, hreachG⟩ := hreach_R2G u_sub.1 huF2 huv0
                obtain ⟨qG⟩ := hreachG
                let fH : (((F2G ∪ R2G) \ {v0} : Finset (Fin n)) : Set (Fin n)) → ({w0}ᶜ : Set (Fin n)) :=
                  fun z => ⟨(ψ ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩).1, fun h => by
                    have hne : z.1 ≠ v0 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp z.2).2
                    have heq : ψ ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ = ψ ⟨v0, Finset.mem_union_left R2G hv0F2⟩ := Subtype.ext h
                    exact hne (congrArg Subtype.val (ψ.injective heq))⟩
                have hfH_hom : ∀ a b, (G.induce (((F2G ∪ R2G) \ {v0} : Finset (Fin n)) : Set (Fin n))).Adj a b →
                    (H.induce ({w0}ᶜ : Set (Fin n))).Adj (fH a) (fH b) := fun a b hab =>
                  (hψ_adj ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩).mp hab
                have hqH := (qG.map ⟨fH, fun {a b} h => hfH_hom a b h⟩).reachable
                change (H.induce ({w0}ᶜ : Set (Fin n))).Reachable
                  (fH ⟨u_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R2G huF2, Finset.notMem_singleton.mpr huv0⟩⟩)
                  (fH ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right F2G hrR, Finset.notMem_singleton.mpr (fun (h : r = v0) =>
                    Finset.disjoint_left.mp hsepG.2.1.1 hv0F2 (h ▸ hrR))⟩⟩) at hqH
                have hstart : fH ⟨u_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left R2G huF2, Finset.notMem_singleton.mpr huv0⟩⟩ = x :=
                  Subtype.ext (by
                    dsimp only [fH]
                    have heq : (⟨u_sub.1, Finset.mem_union_left R2G huF2⟩ : ↥(F2G ∪ R2G)) = u_sub := Subtype.ext rfl
                    rw [heq]; exact congrArg Subtype.val (ψ.apply_symm_apply ⟨x.1, Finset.mem_union_left _ hxF⟩))
                rw [hstart] at hqH
                have hend_R : (fH ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right F2G hrR, Finset.notMem_singleton.mpr (fun (h : r = v0) =>
                    Finset.disjoint_left.mp hsepG.2.1.1 hv0F2 (h ▸ hrR))⟩⟩).1 ∈ R2H :=
                  (hψ_R ⟨r, Finset.mem_union_right F2G hrR⟩).mp hrR
                have hend_notF : (fH _).1 ∉ F2H := fun h => Finset.disjoint_left.mp hsepH.2.1.1 h hend_R
                exact hqH.trans (hreach_BR _ hend_notF)
              · exact hreach_BR x hxF
            have : Nonempty ({w0}ᶜ : Set (Fin n)) := ⟨⟨r0, hr0ne⟩⟩
            exact ⟨fun a b => (hreach_all a).trans (hreach_all b).symm⟩
          have hiiiH := lem_connected_vmaxdeg_iii (by omega) w0 (hflH.1.symm ▸ Finset.mem_union_right _ hw0F2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconnHw0, hiiiH.1, hiiiH.2.2.2⟩
        -- Now let u0 := σ.symm w0 ∈ F2G ∩ pE G, and chain the 3 annotated isomorphisms!
        let u0 := σ.symm w0
        have hsu0 : σ u0 = w0 := σ.apply_symm_apply w0
        have hu0E : u0 ∈ pE G := (hE_iff u0).mpr (hsu0.symm ▸ hw0E)
        have hu0F2 : u0 ∈ F2G := (hσ_side u0 hu0E).2.mpr (hsu0.symm ▸ hw0F2)
        rcases cards v0 with ⟨φv0⟩
        rcases cards u0 with ⟨φu0⟩
        -- Since ¬ hex_good, BOTH φv0 and φu0 SWAP F1 ↔ F2 \ {deleted}!
        have hφv0_swap : ∀ x : ({v0}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φv0 x).1 ∈ F1H := by
          rcases hcard_dich v0 hv0E φv0 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hex_good ⟨v0, hv0F2, hv0E, φv0, h1⟩).elim
          · exact h2
        have hφu0_swap : ∀ x : ({u0}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φu0 x).1 ∈ F2H := by
          rcases hcard_dich u0 hu0E φu0 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hex_good ⟨u0, hu0F2, hu0E, φu0, h1⟩).elim
          · exact h1
        -- Let R2G_v0 = R2G ∩ N_{G-v0}(F2G \ {v0}) and R2H_w0 = R2H ∩ N_{H-w0}(F2H \ {w0})!
        let F2G' := F2G.erase v0
        let F2H' := F2H.erase w0
        let R2G' := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F2G'
        let R2H' := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F2H'
        -- 1. φu0 maps (F1G, R1G) in G to (F2H', R2H') in H - w0 (with H - w0 degrees on R2H')!
        -- 2. ψ restricts to (F2G', R2G') in G - v0 ↔ (F2H', R2H') in H - w0 (preserving G - v0 / H - w0 degrees)!
        -- 3. φv0 maps (F2G', R2G') in G - v0 to (F1H, R1H) in H (with H degrees on R1H)!
        -- Compose (φu0 on F1G ∪ R1G) ∘ ψ⁻¹ ∘ (φv0 on F2G' ∪ R2G') to get AnnotIso G H F1G R1G F1H R1H!!
        have hsepG := lem_flanks_clean_sep hn IG hIG hconnG hF1G hF2G
        have hsepH := lem_flanks_clean_sep hn IH hIH hconnH hF1H hF2H
        have hiii_u0 := lem_connected_vmaxdeg_iii (by omega) u0 (pE_subset_flanks G hu0E)
        have hiii_w0 := lem_connected_vmaxdeg_iii (by omega) w0 (pE_subset_flanks H hw0E)
        have hiii_v0 := lem_connected_vmaxdeg_iii (by omega) v0 (pE_subset_flanks G hv0E)
        have hiii_sv0 := lem_connected_vmaxdeg_iii (by omega) (σ v0) (pE_subset_flanks H ((hE_iff v0).mp hv0E))
        have hF1_not_u0 : ∀ x ∈ F1G ∪ R1G, x ≠ u0 := by
          intro x hx hxe; subst hxe
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.disjoint_left.mp hflG.2.1 h1 hu0F2
          · exact (Finset.mem_sdiff.mp (pE_subset_flanks G hu0E)).2 (Finset.mem_inter.mp h2).1
        have hF2'_not_w0 : ∀ y ∈ F2H' ∪ R2H', y ≠ w0 := by
          intro y hy hye; subst hye
          rcases Finset.mem_union.mp hy with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact (Finset.mem_sdiff.mp (pE_subset_flanks H hw0E)).2 (Finset.mem_inter.mp h2).1
        have hF2'_not_v0 : ∀ x ∈ F2G' ∪ R2G', x ≠ v0 := by
          intro x hx hxe; subst hxe
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact (Finset.mem_sdiff.mp (pE_subset_flanks G hv0E)).2 (Finset.mem_inter.mp h2).1
        have hF1H_not_sv0 : ∀ y ∈ F1H ∪ R1H, y ≠ σ v0 := by
          intro y hy hye; subst hye
          have hsv0F2 : σ v0 ∈ F2H := (hσ_side v0 hv0E).2.mp hv0F2
          rcases Finset.mem_union.mp hy with h1 | h2
          · exact Finset.disjoint_left.mp hflH.2.1 h1 hsv0F2
          · exact (Finset.mem_sdiff.mp (pE_subset_flanks H ((hE_iff v0).mp hv0E))).2 (Finset.mem_inter.mp h2).1
        -- Map R1G ↔ R2H' via φu0
        have hφu0_R : ∀ x : ({u0}ᶜ : Set (Fin n)), x.1 ∈ R1G ↔ (φu0 x).1 ∈ R2H' := by
          intro x
          have hN : x.1 ∈ pClosedNbhdSet G (pBulk G) ↔ (φu0 x).1 ∈ pClosedNbhdSet H (pBulk H) := by
            have hiii_su0 := lem_connected_vmaxdeg_iii (by omega) (σ u0) (pE_subset_flanks H ((hE_iff u0).mp hu0E))
            rw [← hiii_u0.2.2.1 x, ← hiii_su0.2.2.1 (φu0 x), ← pBulk_image_iso φu0]
            exact mem_pClosedNbhdSet_iso φu0 (pBulk (G.induce ({u0}ᶜ : Set (Fin n)))) x
          have hFimg : (Finset.univ.filter (fun z : ({u0}ᶜ : Set (Fin n)) => z.1 ∈ F1G)).image φu0 =
              Finset.univ.filter (fun y : ({σ u0}ᶜ : Set (Fin n)) => y.1 ∈ F2H') := by
            ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F2H', Finset.mem_erase]
            constructor
            · rintro ⟨z, hz, rfl⟩; exact ⟨by rw [← hsu0]; exact (φu0 z).2, (hφu0_swap z).mp hz⟩
            · rintro ⟨_, hy⟩; exact ⟨φu0.symm y, (hφu0_swap (φu0.symm y)).mpr (by simpa using hy), φu0.apply_symm_apply y⟩
          have hNF : x.1 ∈ pClosedNbhdSet G F1G ↔ (φu0 x).1 ∈ pClosedNbhdSet H F2H' := by
            have h1 : x.1 ∈ pClosedNbhdSet G F1G ↔ x ∈ pClosedNbhdSet (G.induce ({u0}ᶜ : Set (Fin n)))
                (Finset.univ.filter (fun z : ({u0}ᶜ : Set (Fin n)) => z.1 ∈ F1G)) := by
              simp only [mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨f, hf, hfx⟩
                have hfu : f ≠ u0 := fun h => Finset.disjoint_left.mp hflG.2.1 (h ▸ hf) hu0F2
                refine ⟨⟨f, hfu⟩, hf, ?_⟩
                rcases hfx with rfl | ha
                · exact Or.inl (Subtype.ext rfl)
                · exact Or.inr ha
              · rintro ⟨z, hz, heq | ha⟩
                · exact ⟨z.1, hz, Or.inl (congrArg Subtype.val heq)⟩
                · exact ⟨z.1, hz, Or.inr ha⟩
            have h2 : (φu0 x).1 ∈ pClosedNbhdSet H F2H' ↔ φu0 x ∈ pClosedNbhdSet (H.induce ({σ u0}ᶜ : Set (Fin n)))
                (Finset.univ.filter (fun y : ({σ u0}ᶜ : Set (Fin n)) => y.1 ∈ F2H')) := by
              simp only [mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨f, hf, hfx⟩
                have hfw : f ≠ σ u0 := hsu0.symm ▸ (Finset.mem_erase.mp hf).1
                refine ⟨⟨f, hfw⟩, hf, ?_⟩
                rcases hfx with heq | ha
                · exact Or.inl (Subtype.ext heq)
                · exact Or.inr ha
              · rintro ⟨z, hz, heq | ha⟩
                · exact ⟨z.1, hz, Or.inl (congrArg Subtype.val heq)⟩
                · exact ⟨z.1, hz, Or.inr ha⟩
            rw [h1, h2, ← hFimg]; exact mem_pClosedNbhdSet_iso φu0 _ x
          simp only [R1G, R2H', Finset.mem_inter, hN, hNF]
        -- Map F2G' ↔ F2H' and R2G' ↔ R2H' via ψ!
        have hR2G'_sub : R2G' ⊆ R2G := fun c hc => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1,
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset v0 F2G) (Finset.mem_inter.mp hc).2⟩
        have hR2H'_sub : R2H' ⊆ R2H := fun c hc => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1,
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset w0 F2H) (Finset.mem_inter.mp hc).2⟩
        have hψ_F2' : ∀ x : {x : Fin n // x ∈ F2G ∪ R2G}, x.1 ∈ F2G' ↔ (ψ x).1 ∈ F2H' := by
          intro x
          simp only [F2G', F2H', Finset.mem_erase]
          have hF : x.1 ∈ F2G ↔ (ψ x).1 ∈ F2H := by
            have h1 := x.2; have h2 := (ψ x).2; have hR := hψ_R x
            simp only [Finset.mem_union] at h1 h2
            constructor
            · intro hxF
              have hnr : x.1 ∉ R2G := fun h => Finset.disjoint_left.mp hsepG.2.1.1 hxF h
              exact h2.resolve_right (fun hyR => hnr (hR.mpr hyR))
            · intro hyF
              have hnr : (ψ x).1 ∉ R2H := fun h => Finset.disjoint_left.mp hsepH.2.1.1 hyF h
              exact h1.resolve_right (fun hxR => hnr (hR.mp hxR))
          have hne : x.1 ≠ v0 ↔ (ψ x).1 ≠ w0 := not_congr ⟨fun h => by
              have : x = ⟨v0, Finset.mem_union_left _ hv0F2⟩ := Subtype.ext h; rw [this],
            fun h => congrArg Subtype.val (ψ.injective (Subtype.ext h))⟩
          exact and_congr hne hF
        have hψ_R2' : ∀ x : {x : Fin n // x ∈ F2G ∪ R2G}, x.1 ∈ R2G' ↔ (ψ x).1 ∈ R2H' := by
          intro x
          have hR_sub : x.1 ∈ R2G' ↔ x.1 ∈ R2G ∧ ∃ f ∈ F2G', G.Adj f x.1 := by
            constructor
            · intro hx; refine ⟨hR2G'_sub hx, ?_⟩
              obtain ⟨f, hf, rfl | ha⟩ := (mem_pClosedNbhdSet G F2G' x.1).mp (Finset.mem_inter.mp hx).2
              · exact (Finset.disjoint_left.mp hsepG.2.1.1 (Finset.mem_erase.mp hf).2 (hR2G'_sub hx)).elim
              · exact ⟨f, hf, ha⟩
            · rintro ⟨hxR, f, hf, ha⟩
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxR).1, (mem_pClosedNbhdSet G F2G' x.1).mpr ⟨f, hf, Or.inr ha⟩⟩
          have hRH_sub : (ψ x).1 ∈ R2H' ↔ (ψ x).1 ∈ R2H ∧ ∃ f ∈ F2H', H.Adj f (ψ x).1 := by
            constructor
            · intro hy; refine ⟨hR2H'_sub hy, ?_⟩
              obtain ⟨f, hf, heq | ha⟩ := (mem_pClosedNbhdSet H F2H' (ψ x).1).mp (Finset.mem_inter.mp hy).2
              · exact (Finset.disjoint_left.mp hsepH.2.1.1 (Finset.mem_erase.mp hf).2 (heq ▸ hR2H'_sub hy)).elim
              · exact ⟨f, hf, ha⟩
            · rintro ⟨hyR, f, hf, ha⟩
              exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hyR).1, (mem_pClosedNbhdSet H F2H' (ψ x).1).mpr ⟨f, hf, Or.inr ha⟩⟩
          rw [hR_sub, hRH_sub, hψ_R x]
          refine and_congr Iff.rfl ⟨?_, ?_⟩
          · rintro ⟨f, hf, ha⟩
            have hf2 : f ∈ F2G := (Finset.mem_erase.mp hf).2
            exact ⟨(ψ ⟨f, Finset.mem_union_left _ hf2⟩).1, (hψ_F2' ⟨f, Finset.mem_union_left _ hf2⟩).mp hf,
              (hψ_adj ⟨f, Finset.mem_union_left _ hf2⟩ x).mp ha⟩
          · rintro ⟨f', hf', ha⟩
            have hf2' : f' ∈ F2H := (Finset.mem_erase.mp hf').2
            let z := ψ.symm ⟨f', Finset.mem_union_left _ hf2'⟩
            exact ⟨z.1, (hψ_F2' z).mpr (by simpa [z] using hf'), (hψ_adj z x).mpr (by simpa [z] using ha)⟩
        -- Map R2G' ↔ R1H via φv0!
        have hφv0_R : ∀ x : ({v0}ᶜ : Set (Fin n)), x.1 ∈ R2G' ↔ (φv0 x).1 ∈ R1H := by
          intro x
          have hN : x.1 ∈ pClosedNbhdSet G (pBulk G) ↔ (φv0 x).1 ∈ pClosedNbhdSet H (pBulk H) := by
            rw [← hiii_v0.2.2.1 x, ← hiii_sv0.2.2.1 (φv0 x), ← pBulk_image_iso φv0]
            exact mem_pClosedNbhdSet_iso φv0 _ x
          have hFimg : (Finset.univ.filter (fun z : ({v0}ᶜ : Set (Fin n)) => z.1 ∈ F2G')).image φv0 =
              Finset.univ.filter (fun y : ({σ v0}ᶜ : Set (Fin n)) => y.1 ∈ F1H) := by
            ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F2G', Finset.mem_erase]
            constructor
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact (hφv0_swap z).mp hz
            · intro hy; exact ⟨φv0.symm y, ⟨(φv0.symm y).2, (hφv0_swap (φv0.symm y)).mpr (by simpa using hy)⟩, φv0.apply_symm_apply y⟩
          have hNF : x.1 ∈ pClosedNbhdSet G F2G' ↔ (φv0 x).1 ∈ pClosedNbhdSet H F1H := by
            have h1 : x.1 ∈ pClosedNbhdSet G F2G' ↔ x ∈ pClosedNbhdSet (G.induce ({v0}ᶜ : Set (Fin n)))
                (Finset.univ.filter (fun z : ({v0}ᶜ : Set (Fin n)) => z.1 ∈ F2G')) := by
              simp only [mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨f, hf, hfx⟩
                refine ⟨⟨f, (Finset.mem_erase.mp hf).1⟩, hf, ?_⟩
                rcases hfx with rfl | ha
                · exact Or.inl (Subtype.ext rfl)
                · exact Or.inr ha
              · rintro ⟨z, hz, heq | ha⟩
                · exact ⟨z.1, hz, Or.inl (congrArg Subtype.val heq)⟩
                · exact ⟨z.1, hz, Or.inr ha⟩
            have h2 : (φv0 x).1 ∈ pClosedNbhdSet H F1H ↔ φv0 x ∈ pClosedNbhdSet (H.induce ({σ v0}ᶜ : Set (Fin n)))
                (Finset.univ.filter (fun y : ({σ v0}ᶜ : Set (Fin n)) => y.1 ∈ F1H)) := by
              simp only [mem_pClosedNbhdSet, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨f, hf, hfx⟩
                have hfne : f ≠ σ v0 := fun h => Finset.disjoint_left.mp hflH.2.1 (h ▸ hf) ((hσ_side v0 hv0E).2.mp hv0F2)
                refine ⟨⟨f, hfne⟩, hf, ?_⟩
                rcases hfx with heq | ha
                · exact Or.inl (Subtype.ext heq)
                · exact Or.inr ha
              · rintro ⟨z, hz, heq | ha⟩
                · exact ⟨z.1, hz, Or.inl (congrArg Subtype.val heq)⟩
                · exact ⟨z.1, hz, Or.inr ha⟩
            rw [h1, h2, ← hFimg]; exact mem_pClosedNbhdSet_iso φv0 _ x
          simp only [R2G', R1H, Finset.mem_inter, hN, hNF]
        -- Build the composite Equiv (F1G ∪ R1G) ≃ (F2H' ∪ R2H') ≃ (F2G' ∪ R2G') ≃ (F1H ∪ R1H)!
        let e1 : {x : Fin n // x ∈ F1G ∪ R1G} ≃ {y : Fin n // y ∈ F2H' ∪ R2H'} :=
          { toFun := fun x => ⟨(φu0 ⟨x.1, hF1_not_u0 x.1 x.2⟩).1, by
              rcases Finset.mem_union.mp x.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by rw [← hsu0]; exact (φu0 _).2, (hφu0_swap ⟨x.1, _⟩).mp h1⟩)
              · exact Finset.mem_union_right _ ((hφu0_R ⟨x.1, _⟩).mp h2)⟩
            invFun := fun y => ⟨(φu0.symm ⟨y.1, hsu0.symm ▸ hF2'_not_w0 y.1 y.2⟩).1, by
              rcases Finset.mem_union.mp y.2 with h1 | h2
              · exact Finset.mem_union_left _ ((hφu0_swap (φu0.symm ⟨y.1, _⟩)).mpr (by simpa using (Finset.mem_erase.mp h1).2))
              · exact Finset.mem_union_right _ ((hφu0_R (φu0.symm ⟨y.1, _⟩)).mpr (by simpa using h2))⟩
            left_inv := fun x => Subtype.ext (by
              change (φu0.symm (φu0 ⟨x.1, hF1_not_u0 x.1 x.2⟩)).1 = x.1
              rw [φu0.symm_apply_apply])
            right_inv := fun y => Subtype.ext (by
              change (φu0 (φu0.symm ⟨y.1, hsu0.symm ▸ hF2'_not_w0 y.1 y.2⟩)).1 = y.1
              rw [φu0.apply_symm_apply]) }
        let e2 : {y : Fin n // y ∈ F2H' ∪ R2H'} ≃ {x : Fin n // x ∈ F2G' ∪ R2G'} :=
          { toFun := fun y => ⟨(ψ.symm ⟨y.1, by
              rcases Finset.mem_union.mp y.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_erase.mp h1).2
              · exact Finset.mem_union_right _ (hR2H'_sub h2)⟩).1, by
              rcases Finset.mem_union.mp y.2 with h1 | h2
              · exact Finset.mem_union_left _ ((hψ_F2' _).mpr (by simpa using h1))
              · exact Finset.mem_union_right _ ((hψ_R2' _).mpr (by simpa using h2))⟩
            invFun := fun x => ⟨(ψ ⟨x.1, by
              rcases Finset.mem_union.mp x.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_erase.mp h1).2
              · exact Finset.mem_union_right _ (hR2G'_sub h2)⟩).1, by
              rcases Finset.mem_union.mp x.2 with h1 | h2
              · exact Finset.mem_union_left _ ((hψ_F2' _).mp h1)
              · exact Finset.mem_union_right _ ((hψ_R2' _).mp h2)⟩
            left_inv := fun y => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        let e3 : {x : Fin n // x ∈ F2G' ∪ R2G'} ≃ {y : Fin n // y ∈ F1H ∪ R1H} :=
          { toFun := fun x => ⟨(φv0 ⟨x.1, hF2'_not_v0 x.1 x.2⟩).1, by
              rcases Finset.mem_union.mp x.2 with h1 | h2
              · exact Finset.mem_union_left _ ((hφv0_swap ⟨x.1, _⟩).mp (Finset.mem_erase.mp h1).2)
              · exact Finset.mem_union_right _ ((hφv0_R ⟨x.1, _⟩).mp h2)⟩
            invFun := fun y => ⟨(φv0.symm ⟨y.1, hF1H_not_sv0 y.1 y.2⟩).1, by
              rcases Finset.mem_union.mp y.2 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(φv0.symm _).2, (hφv0_swap (φv0.symm ⟨y.1, _⟩)).mpr (by simpa using h1)⟩)
              · exact Finset.mem_union_right _ ((hφv0_R (φv0.symm ⟨y.1, _⟩)).mpr (by simpa using h2))⟩
            left_inv := fun x => Subtype.ext (by
              change (φv0.symm (φv0 ⟨x.1, hF2'_not_v0 x.1 x.2⟩)).1 = x.1
              rw [φv0.symm_apply_apply])
            right_inv := fun y => Subtype.ext (by
              change (φv0 (φv0.symm ⟨y.1, hF1H_not_sv0 y.1 y.2⟩)).1 = y.1
              rw [φv0.apply_symm_apply]) }
        have hF2H'_sub : ∀ z : {y : Fin n // y ∈ F2H' ∪ R2H'}, z.1 ∈ F2H ∪ R2H := fun z =>
          (Finset.mem_union.mp z.2).elim
            (fun h => Finset.mem_union_left _ (Finset.erase_subset w0 F2H h))
            (fun h => Finset.mem_union_right _ (hR2H'_sub h))
        refine Or.inl ⟨⟨(e1.trans e2).trans e3, ?_, ?_, ?_⟩, ⟨ψ, hψ_adj, hψ_R, hψ_deg⟩⟩
        · intro x y
          have h1 : G.Adj x.1 y.1 ↔ H.Adj (e1 x).1 (e1 y).1 :=
            (φu0.map_rel_iff (a := ⟨x.1, hF1_not_u0 x.1 x.2⟩) (b := ⟨y.1, hF1_not_u0 y.1 y.2⟩)).symm
          have h2 : H.Adj (e1 x).1 (e1 y).1 ↔ G.Adj (e2 (e1 x)).1 (e2 (e1 y)).1 := by
            have := hψ_adj (ψ.symm ⟨(e1 x).1, hF2H'_sub (e1 x)⟩) (ψ.symm ⟨(e1 y).1, hF2H'_sub (e1 y)⟩)
            simpa [e2] using this.symm
          have h3 : G.Adj (e2 (e1 x)).1 (e2 (e1 y)).1 ↔ H.Adj (e3 (e2 (e1 x))).1 (e3 (e2 (e1 y))).1 :=
            (φv0.map_rel_iff (a := ⟨(e2 (e1 x)).1, hF2'_not_v0 (e2 (e1 x)).1 (e2 (e1 x)).2⟩) (b := ⟨(e2 (e1 y)).1, hF2'_not_v0 (e2 (e1 y)).1 (e2 (e1 y)).2⟩)).symm
          exact h1.trans (h2.trans h3)
        · intro x
          have h1 : x.1 ∈ R1G ↔ (e1 x).1 ∈ R2H' := hφu0_R ⟨x.1, hF1_not_u0 x.1 x.2⟩
          have h2 : (e1 x).1 ∈ R2H' ↔ (e2 (e1 x)).1 ∈ R2G' := by
            have := hψ_R2' (ψ.symm ⟨(e1 x).1, hF2H'_sub (e1 x)⟩); simpa [e2] using this.symm
          have h3 : (e2 (e1 x)).1 ∈ R2G' ↔ (e3 (e2 (e1 x))).1 ∈ R1H := hφv0_R ⟨(e2 (e1 x)).1, hF2'_not_v0 (e2 (e1 x)).1 (e2 (e1 x)).2⟩
          exact h1.trans (h2.trans h3)
        · intro x hxR1
          -- Degree chain: G.degree x = deg_{G-u0}(x) = deg_{H-w0}(e1 x) = deg_{G-v0}(e2 (e1 x)) = deg_{H-σv0}(e3 ..) = H.degree (e3 ..)!
          have hna_u0 : ¬ G.Adj u0 x.1 := fun h => hsepG.2.2.2.1 x.1 hxR1 u0 hu0F2 h.symm
          have hd1 : G.degree x.1 = (H.induce ({σ u0}ᶜ : Set (Fin n))).degree (φu0 ⟨x.1, hF1_not_u0 x.1 x.2⟩) := by
            have := degree_induce_compl G u0 ⟨x.1, hF1_not_u0 x.1 x.2⟩
            rw [if_neg hna_u0] at this; rw [← this, φu0.degree_eq]
          let y1 := e1 x
          let x2 := e2 y1
          have hy1R : y1.1 ∈ R2H' := (hφu0_R ⟨x.1, hF1_not_u0 x.1 x.2⟩).mp hxR1
          have hx2R : x2.1 ∈ R2G' := by
            have := hψ_R2' (ψ.symm ⟨y1.1, hF2H'_sub y1⟩); exact (by simpa [x2, e2] using this.symm : y1.1 ∈ R2H' ↔ x2.1 ∈ R2G').mp hy1R
          have hy3R : (e3 x2).1 ∈ R1H := (hφv0_R ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩).mp hx2R
          have hd_y1 : (H.induce ({σ u0}ᶜ : Set (Fin n))).degree (φu0 ⟨x.1, hF1_not_u0 x.1 x.2⟩) =
              if H.Adj w0 y1.1 then H.degree y1.1 - 1 else H.degree y1.1 := by
            have := degree_induce_compl H (σ u0) (φu0 ⟨x.1, hF1_not_u0 x.1 x.2⟩)
            simpa [hsu0, y1, e1] using this
          have hd_x2 : (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩ =
              if G.Adj v0 x2.1 then G.degree x2.1 - 1 else G.degree x2.1 :=
            degree_induce_compl G v0 ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩
          have hadj_vw : G.Adj v0 x2.1 ↔ H.Adj w0 y1.1 := by
            have := hψ_adj ⟨v0, Finset.mem_union_left _ hv0F2⟩ (ψ.symm ⟨y1.1, hF2H'_sub y1⟩)
            simpa [x2, e2, w0, w0_sub] using this
          have hdeg_yx : G.degree x2.1 = H.degree y1.1 := by
            have := hψ_deg (ψ.symm ⟨y1.1, hF2H'_sub y1⟩) (show (ψ.symm ⟨y1.1, hF2H'_sub y1⟩).1 ∈ R2G from hR2G'_sub hx2R)
            rw [ψ.apply_symm_apply] at this; exact this
          have hd2 : (H.induce ({σ u0}ᶜ : Set (Fin n))).degree (φu0 ⟨x.1, hF1_not_u0 x.1 x.2⟩) =
              (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩ := by
            rw [hd_y1, hd_x2, hdeg_yx, hadj_vw]
          have hna_sv0 : ¬ H.Adj (σ v0) (e3 x2).1 := fun h =>
            hsepH.2.2.2.1 _ hy3R (σ v0) ((hσ_side v0 hv0E).2.mp hv0F2) h.symm
          have hd3 : (G.induce ({v0}ᶜ : Set (Fin n))).degree ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩ = H.degree (e3 x2).1 := by
            have := degree_induce_compl H (σ v0) (φv0 ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩)
            change (H.induce ({σ v0}ᶜ : Set (Fin n))).degree (φv0 ⟨x2.1, hF2'_not_v0 x2.1 x2.2⟩) =
              if H.Adj (σ v0) (e3 x2).1 then H.degree (e3 x2).1 - 1 else H.degree (e3 x2).1 at this
            rw [if_neg hna_sv0] at this; rw [← this, ← φv0.degree_eq]
          exact hd1.trans (hd2.trans hd3)

/- ### Section 6c: Cases 1-3 and Cases 4b/5b -/

lemma isCleanSep_of_halfcut {n : ℕ} {G : SimpleGraph (Fin n)} (I : PIntervalRep G)
    (A C B : Finset (Fin n)) (cStar : ℝ)
    (hAC : Disjoint A C) (hCB : Disjoint C B) (hAB : Disjoint A B)
    (hcov : A ∪ C ∪ B = Finset.univ)
    (hA : ∀ a ∈ A, I.r a < cStar)
    (hC : ∀ c ∈ C, I.l c < cStar ∧ cStar ≤ I.r c)
    (hB : ∀ b ∈ B, cStar ≤ I.l b) :
    IsCleanSep G A C B := by
  refine ⟨hAC, hCB, hAB, hcov, ?_, ?_, ?_⟩
  · intro a ha b hb hadj
    have := (I.hadj a b).mp hadj
    linarith [hA a ha, hB b hb]
  · intro c1 hc1 c2 hc2 hne
    rw [I.hadj]
    exact ⟨hne, by linarith [(hC c1 hc1).1, (hC c2 hc2).2], by linarith [(hC c2 hc2).1, (hC c1 hc1).2]⟩
  · intro c1 hc1 c2 hc2
    constructor
    · rcases le_total (I.l c1) (I.l c2) with h | h
      · right; intro a ha
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
        refine ⟨?_, ha.2⟩
        rw [I.hadj] at ha ⊢
        have hne : c1 ≠ a := fun heq => Finset.disjoint_left.mp hAC (heq ▸ ha.2) hc1
        exact ⟨hne, by linarith [ha.1.2.1], by linarith [I.hlr a, hA a ha.2, (hC c1 hc1).2]⟩
      · left; intro a ha
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
        refine ⟨?_, ha.2⟩
        rw [I.hadj] at ha ⊢
        have hne : c2 ≠ a := fun heq => Finset.disjoint_left.mp hAC (heq ▸ ha.2) hc2
        exact ⟨hne, by linarith [ha.1.2.1], by linarith [I.hlr a, hA a ha.2, (hC c2 hc2).2]⟩
    · rcases le_total (I.r c1) (I.r c2) with h | h
      · left; intro b hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
        refine ⟨?_, hb.2⟩
        rw [I.hadj] at hb ⊢
        have hne : c2 ≠ b := fun heq => Finset.disjoint_left.mp hCB hc2 (heq ▸ hb.2)
        exact ⟨hne, by linarith [I.hlr b, hB b hb.2, (hC c2 hc2).1], by linarith [hb.1.2.2]⟩
      · right; intro b hb
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
        refine ⟨?_, hb.2⟩
        rw [I.hadj] at hb ⊢
        have hne : c1 ≠ b := fun heq => Finset.disjoint_left.mp hCB hc1 (heq ▸ hb.2)
        exact ⟨hne, by linarith [I.hlr b, hB b hb.2, (hC c1 hc1).1], by linarith [hb.1.2.2]⟩

/- Helper: edge-count difference gives |N_G(u) ∩ R1| = |N_H(σ u) ∩ R1'|! -/
lemma nbhd_R1_card_eq_of_annot {n : ℕ} {G H : SimpleGraph (Fin n)}
    {F1G R1G B1G F1H R1H B1H : Finset (Fin n)}
    (hsepG : IsCleanSep G F1G R1G B1G) (hsepH : IsCleanSep H F1H R1H B1H)
    (hAnn : AnnotIso G H F1G R1G F1H R1H)
    {u w : Fin n} (hu : u ∈ F1G) (hw : w ∈ F1H) (hdeg_uw : G.degree u = H.degree w)
    (φ : G.induce ({u}ᶜ : Set (Fin n)) ≃g H.induce ({w}ᶜ : Set (Fin n)))
    (hmap : ∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) :
    (G.neighborFinset u ∩ R1G).card = (H.neighborFinset w ∩ R1H).card := by
  -- |E(G[F1G])| = |E(H[F1H])| from hAnn; |E(G[F1G \ {u}])| = |E(H[F1H \ {w}])| from φ!
  let dirE (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (S ×ˢ S).filter (fun p => K.Adj p.1 p.2)
  have hE_all : (dirE G F1G).card = (dirE H F1H).card := by
    obtain ⟨ψ, hψ_adj, hψ_R, _⟩ := hAnn
    have hψ_F : ∀ x : {x : Fin n // x ∈ F1G ∪ R1G}, x.1 ∈ F1G ↔ (ψ x).1 ∈ F1H := by
      intro x; have h1 := x.2; have h2 := (ψ x).2; have hR := hψ_R x
      simp only [Finset.mem_union] at h1 h2
      constructor
      · intro hxF; have hnr : x.1 ∉ R1G := fun h => Finset.disjoint_left.mp hsepG.1 hxF h; tauto
      · intro hyF; have hnr : (ψ x).1 ∉ R1H := fun h => Finset.disjoint_left.mp hsepH.1 hyF h; tauto
    refine Finset.card_bij (fun p hp =>
        ((ψ ⟨p.1, Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩).1,
         (ψ ⟨p.2, Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩).1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hψ_F ⟨p.1, _⟩).mp hp1, (hψ_F ⟨p.2, _⟩).mp hp2⟩, (hψ_adj ⟨p.1, _⟩ ⟨p.2, _⟩).mp hadj⟩
    · intro p1 hp1 p2 hp2 h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg Subtype.val (ψ.injective (Subtype.ext h1)))
                     (congrArg Subtype.val (ψ.injective (Subtype.ext h2)))
    · intro q hq
      obtain ⟨hqr, hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqr
      let x1 := ψ.symm ⟨q.1, Finset.mem_union_left _ hq1⟩
      let x2 := ψ.symm ⟨q.2, Finset.mem_union_left _ hq2⟩
      refine ⟨(x1.1, x2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hψ_F x1).mpr (by simp [x1, hq1]), (hψ_F x2).mpr (by simp [x2, hq2])⟩,
        (hψ_adj x1 x2).mpr (by simpa [x1, x2] using hadj)⟩, Prod.ext (by simp [x1]) (by simp [x2])⟩
  have hE_del : (dirE G (F1G.erase u)).card = (dirE H (F1H.erase w)).card := by
    refine Finset.card_bij (fun p hp =>
        ((φ ⟨p.1, (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1⟩).1,
         (φ ⟨p.2, (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1⟩).1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨(φ _).2, (hmap ⟨p.1, _⟩).mp (Finset.mem_erase.mp hp1).2⟩,
         Finset.mem_erase.mpr ⟨(φ _).2, (hmap ⟨p.2, _⟩).mp (Finset.mem_erase.mp hp2).2⟩⟩,
        φ.map_rel_iff.mpr hadj⟩
    · intro p1 _ p2 _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg Subtype.val (φ.injective (Subtype.ext h1)))
                     (congrArg Subtype.val (φ.injective (Subtype.ext h2)))
    · intro q hq
      obtain ⟨hqr, hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqr
      let x1 := φ.symm ⟨q.1, (Finset.mem_erase.mp hq1).1⟩
      let x2 := φ.symm ⟨q.2, (Finset.mem_erase.mp hq2).1⟩
      refine ⟨(x1.1, x2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨x1.2, (hmap x1).mpr (by simpa [x1] using (Finset.mem_erase.mp hq1).2)⟩,
         Finset.mem_erase.mpr ⟨x2.2, (hmap x2).mpr (by simpa [x2] using (Finset.mem_erase.mp hq2).2)⟩⟩,
        φ.map_rel_iff.mp (by simpa [x1, x2] using hadj)⟩,
        Prod.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨q.1, (Finset.mem_erase.mp hq1).1⟩))
                 (congrArg Subtype.val (φ.apply_symm_apply ⟨q.2, (Finset.mem_erase.mp hq2).1⟩))⟩
  have hsplit : ∀ (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n), v ∈ S →
      (dirE K (S.erase v)).card + 2 * (K.neighborFinset v ∩ S).card = (dirE K S).card := by
    intro K S v hv
    let D0 := dirE K (S.erase v)
    let D1 := (dirE K S).filter (fun p => p.1 = v)
    let D2 := (dirE K S).filter (fun p => p.2 = v)
    have hun : dirE K S = D0 ∪ D1 ∪ D2 := by
      ext p; simp only [dirE, D0, D1, D2, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, ha⟩
        by_cases hp1 : p.1 = v
        · left; right; exact ⟨⟨⟨h1, h2⟩, ha⟩, hp1⟩
        · by_cases hp2 : p.2 = v
          · right; exact ⟨⟨⟨h1, h2⟩, ha⟩, hp2⟩
          · left; left; exact ⟨⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩, ha⟩
      · rintro ((⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ha⟩ | ⟨h, _⟩) | ⟨h, _⟩)
        · exact ⟨⟨h1, h2⟩, ha⟩
        · exact h
        · exact h
    have hd01 : Disjoint D0 D1 := by
      rw [Finset.disjoint_left]; intro p h0 h1
      simp only [D0, D1, dirE, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h0 h1
      exact h0.1.1.1 h1.2
    have hd012 : Disjoint (D0 ∪ D1) D2 := by
      rw [Finset.disjoint_left]; intro p h01 h2
      simp only [D0, D1, D2, dirE, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h01 h2
      rcases h01 with h0 | h1
      · exact h0.1.2.1 h2.2
      · have := h1.1.2; rw [h1.2, h2.2] at this; exact K.loopless.irrefl v this
    have hD1 : D1.card = (K.neighborFinset v ∩ S).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; simp only [D1, dirE, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hp.2 ▸ hp.1.2), hp.1.1.2⟩
      · intro p1 hp1 p2 hp2 h; simp only [D1, Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro x hx; obtain ⟨ha, hxS⟩ := Finset.mem_inter.mp hx
        rw [SimpleGraph.mem_neighborFinset] at ha
        exact ⟨(v, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hxS⟩, ha⟩, rfl⟩, rfl⟩
    have hD2 : D2.card = (K.neighborFinset v ∩ S).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [D2, dirE, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hp.2 ▸ hp.1.2).symm, hp.1.1.1⟩
      · intro p1 hp1 p2 hp2 h; simp only [D2, Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro x hx; obtain ⟨ha, hxS⟩ := Finset.mem_inter.mp hx
        rw [SimpleGraph.mem_neighborFinset] at ha
        exact ⟨(x, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hv⟩, ha.symm⟩, rfl⟩, rfl⟩
    rw [hun, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hD1, hD2]; dsimp only [D0]; omega
  have hdeg_split : ∀ (K : SimpleGraph (Fin n)) (F R B : Finset (Fin n)) (v : Fin n),
      IsCleanSep K F R B → v ∈ F →
      K.degree v = (K.neighborFinset v ∩ F).card + (K.neighborFinset v ∩ R).card := by
    intro K F R B v hsp hvF
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpart : K.neighborFinset v = (K.neighborFinset v ∩ F) ∪ (K.neighborFinset v ∩ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hvx
        have hcov := hsp.2.2.2.1.symm ▸ Finset.mem_univ x
        simp only [Finset.mem_union] at hcov
        rcases hcov with (h1 | h2) | h3
        · left; exact ⟨hvx, h1⟩
        · right; exact ⟨hvx, h2⟩
        · exact (hsp.2.2.2.2.1 v hvF x h3 hvx).elim
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint (K.neighborFinset v ∩ F) (K.neighborFinset v ∩ R) :=
      hsp.1.mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [hpart]
    rw [Finset.card_union_of_disjoint hd]
  have sG := hsplit G F1G u hu
  have sH := hsplit H F1H w hw
  have dG := hdeg_split G F1G R1G B1G u hsepG hu
  have dH := hdeg_split H F1H R1H B1H w hsepH hw
  omega

/- Unified Cases 1, 2, 3: when max(|F1G|, |F2G|) >= 3 OR (|F1G| >= 2 ∧ |F2G| >= 2)! -/
lemma reconst_cases_1_2_3 {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hF1G : (pF1 IG).Nonempty)
    (hF2G : (pF2 IG).Nonempty)
    (hF1H : (pF1 IH).Nonempty)
    (hF2H : (pF2 IH).Nonempty)
    (σ : Fin n ≃ Fin n)
    (hE_iff : ∀ v : Fin n, v ∈ pE G ↔ σ v ∈ pE H)
    (h1eq : (pF1 IG).card =
            (pF1 IH).card)
    (h2eq : (pF2 IG).card =
            (pF2 IH).card)
    (hle12 : (pF1 IG).card ≤
             (pF2 IG).card)
    (hcase123 : 2 ≤ (pF1 IG).card ∨
                3 ≤ (pF2 IG).card)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    Nonempty (G ≃g H) := by
  let F1G := pF1 IG
  let F2G := pF2 IG
  let F1H := pF1 IH
  let F2H := pF2 IH
  let R1G := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F1G
  let R2G := pClosedNbhdSet G (pBulk G) ∩ pClosedNbhdSet G F2G
  let R1H := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F1H
  let R2H := pClosedNbhdSet H (pBulk H) ∩ pClosedNbhdSet H F2H
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change F1G.card = F1H.card at h1eq
  change F2G.card = F2H.card at h2eq
  change F1G.card ≤ F2G.card at hle12
  change 2 ≤ F1G.card ∨ 3 ≤ F2G.card at hcase123
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hflG := pBulk_flanks_of_tidy IG hIG hconnG
  have hflH := pBulk_flanks_of_tidy IH hIH hconnH
  have hsepG := lem_flanks_clean_sep hn IG hIG hconnG hF1G hF2G
  have hsepH := lem_flanks_clean_sep hn IH hIH hconnH hF1H hF2H
  have hHFi := lem_HFi_reconstr hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H h1eq h2eq hle12 σ hE_iff cards
  -- Helper: given a tidy rep on G and H where F1G.card >= 2, F1G.card = F1H.card,
  -- AnnotIso G H F1G R1G F1H R1H, and we have a subset S ⊆ F1G ∩ pE G containing the argmin-r vertex,
  -- wait: even simpler, handle strict (|F1| < |F2|) vs equal (|F1| = |F2|) directly!
  have hcard_dich : ∀ (KG KH : SimpleGraph (Fin n)) (IKG : PIntervalRep KG) (hIKG : PIsTidy IKG)
      (IKH : PIntervalRep KH) (hIKH : PIsTidy IKH) (hcG : KG.Connected) (hcH : KH.Connected)
      {v w : Fin n} (hvE : v ∈ pE KG) (hwE : w ∈ pE KH)
      (φ : KG.induce ({v}ᶜ : Set (Fin n)) ≃g KH.induce ({w}ᶜ : Set (Fin n))),
      let A1 := pF1 IKG
      let A2 := pF2 IKG
      let B1 := pF1 IKH
      let B2 := pF2 IKH
      ((∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ A1 ↔ (φ x).1 ∈ B1) ∧
       (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ A2 ↔ (φ x).1 ∈ B2)) ∨
      ((∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ A1 ↔ (φ x).1 ∈ B2) ∧
       (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ A2 ↔ (φ x).1 ∈ B1)) := by
    intro KG KH IKG hIKG IKH hIKH hcG hcH v w hvE hwE φ A1 A2 B1 B2
    have hfvG := flanks_of_card_in_pE (by omega) IKG hIKG hcG hvE
    have hfvH := flanks_of_card_in_pE (by omega) IKH hIKH hcH hwE
    let X1 := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ A1)
    let X2 := Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ A2)
    let Y1 := Finset.univ.filter (fun x : ({w}ᶜ : Set (Fin n)) => x.1 ∈ B1)
    let Y2 := Finset.univ.filter (fun x : ({w}ᶜ : Set (Fin n)) => x.1 ∈ B2)
    have hmem_F : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ X1 ∪ X2 ↔ φ x ∈ Y1 ∪ Y2 := fun x => by
      rw [← hfvG.1, ← hfvH.1]; exact mem_pFlankVerts_iso φ x
    by_cases hX1 : X1.Nonempty
    · obtain ⟨a1, ha1⟩ := hX1
      rcases Finset.mem_union.mp ((hmem_F a1).mp (Finset.mem_union_left _ ha1)) with hb1 | hb2
      · left
        have h1 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ X1 ↔ φ x ∈ Y1 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_left _ hx)) with h | h
            · exact h
            · exfalso; have heq := (pSideEqv_iso φ (pBulk _) a1 x).mp (hfvG.2.2.1 a1 ha1 x hx)
              rw [pBulk_image_iso φ] at heq; exact hfvH.2.2.2.2.1 (φ a1) hb1 (φ x) h heq
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_left _ hfx)) with h | h
            · exact h
            · exfalso; have heq := (pSideEqv_iso φ (pBulk _) a1 x).mpr (by rw [pBulk_image_iso φ]; exact hfvH.2.2.1 (φ a1) hb1 (φ x) hfx)
              exact hfvG.2.2.2.2.1 a1 ha1 x h heq
        have h2 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ X2 ↔ φ x ∈ Y2 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_right _ hx)) with h | h
            · exact (Finset.disjoint_left.mp hfvG.2.1 ((h1 x).mpr h) hx).elim
            · exact h
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_right _ hfx)) with h | h
            · exact (Finset.disjoint_left.mp hfvH.2.1 ((h1 x).mp h) hfx).elim
            · exact h
        exact ⟨fun x => by simpa [X1, Y1] using h1 x, fun x => by simpa [X2, Y2] using h2 x⟩
      · right
        have h1 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ X1 ↔ φ x ∈ Y2 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_left _ hx)) with h | h
            · exfalso; have heq := (pSideEqv_iso φ (pBulk _) a1 x).mp (hfvG.2.2.1 a1 ha1 x hx)
              rw [pBulk_image_iso φ] at heq; exact hfvH.2.2.2.2.1 (φ x) h (φ a1) hb2 (Relation.EqvGen.symm _ _ heq)
            · exact h
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_right _ hfx)) with h | h
            · exact h
            · exfalso; have heq := (pSideEqv_iso φ (pBulk _) a1 x).mpr (by rw [pBulk_image_iso φ]; exact hfvH.2.2.2.1 (φ a1) hb2 (φ x) hfx)
              exact hfvG.2.2.2.2.1 a1 ha1 x h heq
        have h2 : ∀ x : ({v}ᶜ : Set (Fin n)), x ∈ X2 ↔ φ x ∈ Y1 := by
          intro x; constructor
          · intro hx
            rcases Finset.mem_union.mp ((hmem_F x).mp (Finset.mem_union_right _ hx)) with h | h
            · exact h
            · exact (Finset.disjoint_left.mp hfvG.2.1 ((h1 x).mpr h) hx).elim
          · intro hfx
            rcases Finset.mem_union.mp ((hmem_F x).mpr (Finset.mem_union_left _ hfx)) with h | h
            · exact (Finset.disjoint_left.mp hfvH.2.1 hfx ((h1 x).mp h)).elim
            · exact h
        exact ⟨fun x => by simpa [X1, Y2] using h1 x, fun x => by simpa [X2, Y1] using h2 x⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hX1
      by_cases hX2 : X2.Nonempty
      · obtain ⟨a2, ha2⟩ := hX2
        rcases Finset.mem_union.mp ((hmem_F a2).mp (Finset.mem_union_right _ ha2)) with hb1 | hb2
        · right
          have hY2e : Y2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            have hx := (hmem_F (φ.symm y)).mpr (by simpa using Finset.mem_union_right _ hy)
            rw [hX1, Finset.empty_union] at hx
            have heq := (pSideEqv_iso φ (pBulk _) a2 (φ.symm y)).mp (hfvG.2.2.2.1 a2 ha2 _ hx)
            rw [pBulk_image_iso φ, φ.apply_symm_apply] at heq
            exact hfvH.2.2.2.2.1 (φ a2) hb1 y hy heq
          exact ⟨fun x => by
              have h1 : x ∉ X1 := hX1.symm ▸ Finset.notMem_empty x
              have h2 : φ x ∉ Y2 := hY2e.symm ▸ Finset.notMem_empty (φ x)
              simp only [X1, Y2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact iff_of_false h1 h2,
            fun x => by have := hmem_F x; rw [hX1, hY2e, Finset.empty_union, Finset.union_empty] at this; simpa [X2, Y1] using this⟩
        · left
          have hY1e : Y1 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
            have hx := (hmem_F (φ.symm y)).mpr (by simpa using Finset.mem_union_left _ hy)
            rw [hX1, Finset.empty_union] at hx
            have heq := (pSideEqv_iso φ (pBulk _) a2 (φ.symm y)).mp (hfvG.2.2.2.1 a2 ha2 _ hx)
            rw [pBulk_image_iso φ, φ.apply_symm_apply] at heq
            exact hfvH.2.2.2.2.1 y hy (φ a2) hb2 (Relation.EqvGen.symm _ _ heq)
          exact ⟨fun x => by
              have h1 : x ∉ X1 := hX1.symm ▸ Finset.notMem_empty x
              have h2 : φ x ∉ Y1 := hY1e.symm ▸ Finset.notMem_empty (φ x)
              simp only [X1, Y1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact iff_of_false h1 h2,
            fun x => by have := hmem_F x; rw [hX1, hY1e, Finset.empty_union, Finset.empty_union] at this; simpa [X2, Y2] using this⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hX2
        have hYe : Y1 = ∅ ∧ Y2 = ∅ := Finset.union_eq_empty.mp (by
          rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
          have hx := (hmem_F (φ.symm y)).mpr (by simpa using hy)
          rw [hX1, hX2, Finset.union_empty] at hx; exact Finset.notMem_empty _ hx)
        left
        exact ⟨fun x => by
            have h1 : x ∉ X1 := hX1.symm ▸ Finset.notMem_empty x
            have h2 : φ x ∉ Y1 := hYe.1.symm ▸ Finset.notMem_empty (φ x)
            simp only [X1, Y1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact iff_of_false h1 h2,
          fun x => by
            have h1 : x ∉ X2 := hX2.symm ▸ Finset.notMem_empty x
            have h2 : φ x ∉ Y2 := hYe.2.symm ▸ Finset.notMem_empty (φ x)
            simp only [X2, Y2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact iff_of_false h1 h2⟩
  have hcard_map_card : ∀ (v : Fin n) (φ : G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))
      (SG SH : Finset (Fin n)), (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ SG ↔ (φ x).1 ∈ SH) →
      (SG.erase v).card = (SH.erase (σ v)).card := by
    intro v φ SG SH hmap
    have h1 : (SG.erase v).card = (Finset.univ.filter (fun x : ({v}ᶜ : Set (Fin n)) => x.1 ∈ SG)).card := by
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x hx; exact ⟨x.1, Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩
    have h2 : (SH.erase (σ v)).card = (Finset.univ.filter (fun y : ({σ v}ᶜ : Set (Fin n)) => y.1 ∈ SH)).card := by
      refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_erase.mp hu).1⟩) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).2⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro y hy; exact ⟨y.1, Finset.mem_erase.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩
    rw [h1, h2]
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap x).mp (Finset.mem_filter.mp hx).2⟩
    · intro _ _ _ _ h; exact φ.injective h
    · intro y hy; exact ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap (φ.symm y)).mpr (by simpa using (Finset.mem_filter.mp hy).2)⟩, φ.apply_symm_apply y⟩
  -- Split into Case 1 (2 <= |F1| < |F2|), Case 2 (|F1| = 1, 3 <= |F2|), Case 3 (2 <= |F1| = |F2|)!
  by_cases hlt : F1G.card < F2G.card
  · -- Cases 1 & 2! First note hHFi must be Or.inl!
    have hAnn_both : AnnotIso G H F1G R1G F1H R1H ∧ AnnotIso G H F2G R2G F2H R2H := by
      rcases hHFi with h | ⟨heq, _, _⟩
      · exact h
      · change F1G.card = F2G.card at heq; omega
    -- Also σ preserves F1 ∩ pE and F2 ∩ pE!
    have hσ_side : ∀ v ∈ pE G, (v ∈ F1G ↔ σ v ∈ F1H) ∧ (v ∈ F2G ↔ σ v ∈ F2H) := by
      intro v hvE
      rcases cards v with ⟨φ⟩
      have hvF : v ∈ F1G ∪ F2G := hflG.1 ▸ pE_subset_flanks G hvE
      have hwF : σ v ∈ F1H ∪ F2H := hflH.1 ▸ pE_subset_flanks H ((hE_iff v).mp hvE)
      have h1_imp : v ∈ F1G → σ v ∈ F1H := by
        intro hv1; have hnot2 : v ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1
        rcases Finset.mem_union.mp hwF with hw1 | hw2
        · exact hw1
        · exfalso; have hnot1 : σ v ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2
          rcases hcard_dich G H IG hIG IH hIH hconnG hconnH hvE ((hE_iff v).mp hvE) φ with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hc := hcard_map_card v φ F2G F2H h2
            rw [Finset.erase_eq_of_notMem hnot2, Finset.card_erase_of_mem hw2] at hc; omega
          · have hc := hcard_map_card v φ F2G F1H h2
            rw [Finset.erase_eq_of_notMem hnot2, Finset.erase_eq_of_notMem hnot1] at hc; omega
      have h2_imp : v ∈ F2G → σ v ∈ F2H := by
        intro hv2; have hnot1 : v ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2
        rcases Finset.mem_union.mp hwF with hw1 | hw2
        · exfalso; have hnot2 : σ v ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1
          rcases hcard_dich G H IG hIG IH hIH hconnG hconnH hvE ((hE_iff v).mp hvE) φ with ⟨_, h2⟩ | ⟨h1, _⟩
          · have hc := hcard_map_card v φ F2G F2H h2
            rw [Finset.card_erase_of_mem hv2, Finset.erase_eq_of_notMem hnot2] at hc; omega
          · have hc := hcard_map_card v φ F1G F2H h1
            rw [Finset.erase_eq_of_notMem hnot1, Finset.erase_eq_of_notMem hnot2] at hc; omega
        · exact hw2
      refine ⟨⟨h1_imp, fun hw1 => ?_⟩, ⟨h2_imp, fun hw2 => ?_⟩⟩
      · rcases Finset.mem_union.mp hvF with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hflH.2.1 hw1 (h2_imp h)).elim
      · rcases Finset.mem_union.mp hvF with h | h
        · exact (Finset.disjoint_left.mp hflH.2.1 (h1_imp h) hw2).elim
        · exact h
    by_cases h1ge2 : 2 ≤ F1G.card
    · -- Case 1: 2 <= |F1G| < |F2G|!
      obtain ⟨v, hvF1, hvE, hvdom⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
      have hwF1 : σ v ∈ F1H := (hσ_side v hvE).1.mp hvF1
      have hwE : σ v ∈ pE H := (hE_iff v).mp hvE
      rcases cards v with ⟨φ⟩
      have hmap_any : ∀ (u : Fin n) (huF1 : u ∈ F1G) (huE : u ∈ pE G)
          (ψ : G.induce ({u}ᶜ : Set (Fin n)) ≃g H.induce ({σ u}ᶜ : Set (Fin n))),
          ∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (ψ x).1 ∈ F1H := by
        intro u huF1 huE ψ
        have huw1 : σ u ∈ F1H := (hσ_side u huE).1.mp huF1
        have hnot2 : u ∉ F2G := Finset.disjoint_left.mp hflG.2.1 huF1
        have hwnot2 : σ u ∉ F2H := Finset.disjoint_left.mp hflH.2.1 huw1
        rcases hcard_dich G H IG hIG IH hIH hconnG hconnH huE ((hE_iff u).mp huE) ψ with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exfalso; have hc := hcard_map_card u ψ F2G F1H h2
          rw [Finset.erase_eq_of_notMem hnot2, Finset.card_erase_of_mem huw1] at hc; omega
      -- Show hdomH for σ v by comparing with w0 = argmin IH.r on F1H!
      obtain ⟨w0, hw0F1, hw0E, hw0dom⟩ := pE_simplicial_left (by omega) IH hIH hconnH hF1H
      have hdomH : ∀ c ∈ R1H, H.Adj (σ v) c → ∀ u ∈ F1H, u ≠ σ v → H.Adj c u := by
        -- Compare |N_H(σ v) ∩ R1H| with |N_H(w0) ∩ R1H|!
        let u0 := σ.symm w0
        have hsu0 : σ u0 = w0 := σ.apply_symm_apply w0
        have hu0E : u0 ∈ pE G := (hE_iff u0).mpr (hsu0.symm ▸ hw0E)
        have hu0F1 : u0 ∈ F1G := (hσ_side u0 hu0E).1.mpr (hsu0.symm ▸ hw0F1)
        rcases cards u0 with ⟨φ0⟩
        have hc_v : (G.neighborFinset v ∩ R1G).card = (H.neighborFinset (σ v) ∩ R1H).card :=
          nbhd_R1_card_eq_of_annot hsepG.1 hsepH.1 hAnn_both.1 hvF1 hwF1 (hdeg v) φ (hmap_any v hvF1 hvE φ)
        have hc_u0 : (G.neighborFinset u0 ∩ R1G).card = (H.neighborFinset w0 ∩ R1H).card := by
          have := nbhd_R1_card_eq_of_annot hsepG.1 hsepH.1 hAnn_both.1 hu0F1 (hsu0.symm ▸ hw0F1) (hdeg u0) φ0 (hmap_any u0 hu0F1 hu0E φ0)
          rw [hsu0] at this; exact this
        have hsub_G : G.neighborFinset v ∩ R1G ⊆ G.neighborFinset u0 ∩ R1G := by
          intro c hc; obtain ⟨hvc, hcR⟩ := Finset.mem_inter.mp hc
          rw [SimpleGraph.mem_neighborFinset] at hvc
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hvdom u0 hu0F1 c (Finset.mem_inter.mp hcR).1 hvc), hcR⟩
        have hsub_H : H.neighborFinset w0 ∩ R1H ⊆ H.neighborFinset (σ v) ∩ R1H := by
          intro c hc; obtain ⟨hwc, hcR⟩ := Finset.mem_inter.mp hc
          rw [SimpleGraph.mem_neighborFinset] at hwc
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hw0dom (σ v) hwF1 c (Finset.mem_inter.mp hcR).1 hwc), hcR⟩
        have hle_G := Finset.card_le_card hsub_G
        have heq_H : H.neighborFinset w0 ∩ R1H = H.neighborFinset (σ v) ∩ R1H :=
          Finset.eq_of_subset_of_card_le hsub_H (by omega)
        intro c hcR hwc u huF1 _
        have hc_in : c ∈ H.neighborFinset w0 ∩ R1H := heq_H.symm ▸ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwc, hcR⟩
        exact (hw0dom u huF1 c (Finset.mem_inter.mp hcR).1 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hc_in).1)).symm
      exact reconst_of_flank_ge2 hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H h1ge2 hAnn_both.1
        hvE hwE hvF1 hwF1 (fun c hcR hvc u hu _ => (hvdom u hu c (Finset.mem_inter.mp hcR).1 hvc).symm)
        hdomH (hnbdeg v) φ (hmap_any v hvF1 hvE φ)
    · -- Case 2: |F1G| = 1 and 3 <= |F2G|! Reflect BOTH IG and IH!
      have h2ge3 : 3 ≤ F2G.card := by omega
      have h1eq1 : F1G.card = 1 := by have : 0 < F1G.card := Finset.card_pos.mpr hF1G; omega
      let IGr : PIntervalRep G :=
        { l := fun v => -IG.r v, r := fun v => -IG.l v, hlr := fun v => neg_le_neg (IG.hlr v),
          hadj := fun x y => by rw [IG.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
      let IHr : PIntervalRep H :=
        { l := fun v => -IH.r v, r := fun v => -IH.l v, hlr := fun v => neg_le_neg (IH.hlr v),
          hadj := fun x y => by rw [IH.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
      have hIGr : PIsTidy IGr := fun v M hM hsub => by
        obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIG v M hM hsub
        exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
      have hIHr : PIsTidy IHr := fun v M hM hsub => by
        obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIH v M hM hsub
        exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
      have hF1Gr : pF1 IGr = F2G := by
        ext u; simp only [IGr, F2G, mem_pF1, mem_pF2]
        exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
      have hF2Gr : pF2 IGr = F1G := by
        ext w; simp only [IGr, F1G, mem_pF1, mem_pF2]
        exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
      have hF1Hr : pF1 IHr = F2H := by
        ext u; simp only [IHr, F2H, mem_pF1, mem_pF2]
        exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
      have hF2Hr : pF2 IHr = F1H := by
        ext w; simp only [IHr, F1H, mem_pF1, mem_pF2]
        exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
      obtain ⟨v, hvF2, hvE, hvdom⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
      have hwF2 : σ v ∈ F2H := (hσ_side v hvE).2.mp hvF2
      have hwE : σ v ∈ pE H := (hE_iff v).mp hvE
      rcases cards v with ⟨φ⟩
      have hmap_any : ∀ (u : Fin n) (huF2 : u ∈ F2G) (huE : u ∈ pE G)
          (ψ : G.induce ({u}ᶜ : Set (Fin n)) ≃g H.induce ({σ u}ᶜ : Set (Fin n))),
          ∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (ψ x).1 ∈ F2H := by
        intro u huF2 huE ψ
        have huw2 : σ u ∈ F2H := (hσ_side u huE).2.mp huF2
        have hnot1 : u ∉ F1G := Finset.disjoint_right.mp hflG.2.1 huF2
        have hwnot1 : σ u ∉ F1H := Finset.disjoint_right.mp hflH.2.1 huw2
        rcases hcard_dich G H IG hIG IH hIH hconnG hconnH huE ((hE_iff u).mp huE) ψ with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exfalso; have hc := hcard_map_card u ψ F1G F2H h1
          rw [Finset.erase_eq_of_notMem hnot1, Finset.card_erase_of_mem huw2] at hc; omega
      obtain ⟨w0, hw0F2, hw0E, hw0dom⟩ := pE_simplicial_right (by omega) IH hIH hconnH hF2H
      have hdomH : ∀ c ∈ R2H, H.Adj (σ v) c → ∀ u ∈ F2H, u ≠ σ v → H.Adj c u := by
        let u0 := σ.symm w0
        have hsu0 : σ u0 = w0 := σ.apply_symm_apply w0
        have hu0E : u0 ∈ pE G := (hE_iff u0).mpr (hsu0.symm ▸ hw0E)
        have hu0F2 : u0 ∈ F2G := (hσ_side u0 hu0E).2.mpr (hsu0.symm ▸ hw0F2)
        rcases cards u0 with ⟨φ0⟩
        have hc_v : (G.neighborFinset v ∩ R2G).card = (H.neighborFinset (σ v) ∩ R2H).card :=
          nbhd_R1_card_eq_of_annot hsepG.2.1 hsepH.2.1 hAnn_both.2 hvF2 hwF2 (hdeg v) φ (hmap_any v hvF2 hvE φ)
        have hc_u0 : (G.neighborFinset u0 ∩ R2G).card = (H.neighborFinset w0 ∩ R2H).card := by
          have := nbhd_R1_card_eq_of_annot hsepG.2.1 hsepH.2.1 hAnn_both.2 hu0F2 (hsu0.symm ▸ hw0F2) (hdeg u0) φ0 (hmap_any u0 hu0F2 hu0E φ0)
          rw [hsu0] at this; exact this
        have hsub_G : G.neighborFinset v ∩ R2G ⊆ G.neighborFinset u0 ∩ R2G := by
          intro c hc; obtain ⟨hvc, hcR⟩ := Finset.mem_inter.mp hc
          rw [SimpleGraph.mem_neighborFinset] at hvc
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hvdom u0 hu0F2 c (Finset.mem_inter.mp hcR).1 hvc), hcR⟩
        have hsub_H : H.neighborFinset w0 ∩ R2H ⊆ H.neighborFinset (σ v) ∩ R2H := by
          intro c hc; obtain ⟨hwc, hcR⟩ := Finset.mem_inter.mp hc
          rw [SimpleGraph.mem_neighborFinset] at hwc
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hw0dom (σ v) hwF2 c (Finset.mem_inter.mp hcR).1 hwc), hcR⟩
        have hle_G := Finset.card_le_card hsub_G
        have heq_H : H.neighborFinset w0 ∩ R2H = H.neighborFinset (σ v) ∩ R2H :=
          Finset.eq_of_subset_of_card_le hsub_H (by omega)
        intro c hcR hwc u huF2 _
        have hc_in : c ∈ H.neighborFinset w0 ∩ R2H := heq_H.symm ▸ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwc, hcR⟩
        exact (hw0dom u huF2 c (Finset.mem_inter.mp hcR).1 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hc_in).1)).symm
      exact reconst_of_flank_ge2 hn IGr hIGr IHr hIHr hconnG hconnH
        (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
        (by rw [hF1Gr]; omega) (by rw [hF1Gr, hF1Hr]; exact hAnn_both.2)
        hvE hwE (hF1Gr.symm ▸ hvF2) (hF1Hr.symm ▸ hwF2)
        (by rw [hF1Gr]; exact fun c hcR hvc u hu _ => (hvdom u hu c (Finset.mem_inter.mp hcR).1 hvc).symm)
        (by rw [hF1Hr]; exact hdomH)
        (hnbdeg v) φ (fun x => by rw [hF1Gr, hF1Hr]; exact hmap_any v hvF2 hvE φ x)
  · -- Case 3: 2 <= |F1G| = |F2G|!
    have heq12 : F1G.card = F2G.card := by omega
    have hge2 : 2 ≤ F1G.card := by rcases hcase123 with h | h <;> omega
    -- For ANY u ∈ pE G, let sideR G u = |N_G(u) ∩ R_{side(u)}|; show sideR G u = sideR H (σ u)!
    let sideR (K : SimpleGraph (Fin n)) (IK : PIntervalRep K) (u : Fin n) : ℕ :=
      if u ∈ pF1 IK then
        (K.neighborFinset u ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK))).card
      else
        (K.neighborFinset u ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK))).card
    have hsideR_eq : ∀ u ∈ pE G, sideR G IG u = sideR H IH (σ u) := by
      intro u huE
      have huF : u ∈ F1G ∪ F2G := hflG.1 ▸ pE_subset_flanks G huE
      have hwF : σ u ∈ F1H ∪ F2H := hflH.1 ▸ pE_subset_flanks H ((hE_iff u).mp huE)
      rcases cards u with ⟨φ⟩
      -- Whichever flank contains u, G - u has flanks of sizes |F1|-1 and |F1| (DISTINCT!),
      -- so φ maps the touched flank \ {u} to the touched flank \ {σ u}, AND the untouched flank to the untouched flank!
      have hAnn_touched : ∀ (FA RA BA FA' RA' BA' : Finset (Fin n)),
          IsCleanSep G FA RA BA → IsCleanSep H FA' RA' BA' →
          u ∈ FA → σ u ∈ FA' →
          (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ FA ↔ (φ x).1 ∈ FA') →
          AnnotIso G H FA RA FA' RA' →
          (G.neighborFinset u ∩ RA).card = (H.neighborFinset (σ u) ∩ RA').card :=
        fun FA RA BA FA' RA' BA' h1 h2 h3 h4 h5 h6 =>
          nbhd_R1_card_eq_of_annot h1 h2 h6 h3 h4 (hdeg u) φ h5
      -- Helper to get AnnotIso of the touched flanks from hHFi + untouched flank iso!
      -- Notice: from hHFi, either (F1~F1' ∧ F2~F2') or (F1~F2' ∧ F2~F1').
      -- And from φ on the UNTOUCHED flank, we get AnnotIso of the untouched flanks!
      -- If the untouched flanks are (F2, F2'): then if (F1~F1' ∧ F2~F2') we get F1~F1',
      -- and if (F1~F2' ∧ F2~F1') then F1~F2'~F2~F1' gives F1~F1' too!!
      have hAnn_from_untouched :
          (AnnotIso G H F2G R2G F2H R2H → AnnotIso G H F1G R1G F1H R1H) ∧
          (AnnotIso G H F1G R1G F1H R1H → AnnotIso G H F2G R2G F2H R2H) ∧
          (AnnotIso G H F2G R2G F1H R1H → AnnotIso G H F1G R1G F2H R2H) ∧
          (AnnotIso G H F1G R1G F2H R2H → AnnotIso G H F2G R2G F1H R1H) := by
        rcases hHFi with ⟨h11, h22⟩ | ⟨_, h12, h21⟩
        · exact ⟨fun _ => h11, fun _ => h22,
            fun h21' => annotIso_trans h11 (annotIso_trans (annotIso_symm h21') h22),
            fun h12' => annotIso_trans h22 (annotIso_trans (annotIso_symm h12') h11)⟩
        · exact ⟨fun h22' => annotIso_trans h12 (annotIso_trans (annotIso_symm h22') h21),
            fun h11' => annotIso_trans h21 (annotIso_trans (annotIso_symm h11') h12),
            fun _ => h12, fun _ => h21⟩
      rcases Finset.mem_union.mp huF with hu1 | hu2
      · have hu_n2 : u ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hu1
        rcases Finset.mem_union.mp hwF with hw1 | hw2
        · have hw_n2 : σ u ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1
          have hmaps : (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) ∧
                       (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F2H) := by
            rcases hcard_dich G H IG hIG IH hIH hconnG hconnH huE ((hE_iff u).mp huE) φ with h | ⟨_, h2⟩
            · exact h
            · exfalso; have hc := hcard_map_card u φ F2G F1H h2
              rw [Finset.erase_eq_of_notMem hu_n2, Finset.card_erase_of_mem hw1] at hc; omega
          -- Get AnnotIso F2G R2G F2H R2H from untouched flank via reflection!
          let IGr : PIntervalRep G :=
            { l := fun v => -IG.r v, r := fun v => -IG.l v, hlr := fun v => neg_le_neg (IG.hlr v),
              hadj := fun x y => by rw [IG.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
          let IHr : PIntervalRep H :=
            { l := fun v => -IH.r v, r := fun v => -IH.l v, hlr := fun v => neg_le_neg (IH.hlr v),
              hadj := fun x y => by rw [IH.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
          have hIGr : PIsTidy IGr := fun v M hM hsub => by
            obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIG v M hM hsub; exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
          have hIHr : PIsTidy IHr := fun v M hM hsub => by
            obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIH v M hM hsub; exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
          have hF1Gr : pF1 IGr = F2G := by
            ext x; simp only [IGr, F2G, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hF2Gr : pF2 IGr = F1G := by
            ext x; simp only [IGr, F1G, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hF1Hr : pF1 IHr = F2H := by
            ext x; simp only [IHr, F2H, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hF2Hr : pF2 IHr = F1H := by
            ext x; simp only [IHr, F1H, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hAnn22 : AnnotIso G H F2G R2G F2H R2H := by
            have h := annotIso_untouched_flank hn IGr hIGr IHr hIHr hconnG hconnH
              (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
              huE ((hE_iff u).mp huE) (hF2Gr.symm ▸ hu1) (hF2Hr.symm ▸ hw1) φ
              (fun x => by rw [hF1Gr, hF1Hr]; exact hmaps.2 x)
            rwa [hF1Gr, hF1Hr] at h
          simp only [sideR, if_pos (show u ∈ pF1 IG from hu1), if_pos (show σ u ∈ pF1 IH from hw1)]
          exact hAnn_touched F1G R1G _ F1H R1H _ hsepG.1 hsepH.1 hu1 hw1 hmaps.1 (hAnn_from_untouched.1 hAnn22)
        · have hw_n1 : σ u ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2
          have hmaps : (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F2H) ∧
                       (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F1H) := by
            rcases hcard_dich G H IG hIG IH hIH hconnG hconnH huE ((hE_iff u).mp huE) φ with ⟨_, h2⟩ | h
            · exfalso; have hc := hcard_map_card u φ F2G F2H h2
              rw [Finset.erase_eq_of_notMem hu_n2, Finset.card_erase_of_mem hw2] at hc; omega
            · exact h
          let IGr : PIntervalRep G :=
            { l := fun v => -IG.r v, r := fun v => -IG.l v, hlr := fun v => neg_le_neg (IG.hlr v),
              hadj := fun x y => by rw [IG.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
          have hIGr : PIsTidy IGr := fun v M hM hsub => by
            obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIG v M hM hsub; exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
          have hF1Gr : pF1 IGr = F2G := by
            ext x; simp only [IGr, F2G, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hF2Gr : pF2 IGr = F1G := by
            ext x; simp only [IGr, F1G, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hAnn21 : AnnotIso G H F2G R2G F1H R1H := by
            have h := annotIso_untouched_flank hn IGr hIGr IH hIH hconnG hconnH
              (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) hF1H hF2H
              huE ((hE_iff u).mp huE) (hF2Gr.symm ▸ hu1) hw2 φ
              (fun x => by rw [hF1Gr]; exact hmaps.2 x)
            rwa [hF1Gr] at h
          simp only [sideR, if_pos (show u ∈ pF1 IG from hu1), if_neg (show σ u ∉ pF1 IH from hw_n1)]
          exact hAnn_touched F1G R1G _ F2H R2H _ hsepG.1 hsepH.2.1 hu1 hw2 hmaps.1 (hAnn_from_untouched.2.2.1 hAnn21)
      · have hu_n1 : u ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hu2
        rcases Finset.mem_union.mp hwF with hw1 | hw2
        · have hw_n2 : σ u ∉ F2H := Finset.disjoint_left.mp hflH.2.1 hw1
          have hmaps : (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F2H) ∧
                       (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F1H) := by
            rcases hcard_dich G H IG hIG IH hIH hconnG hconnH huE ((hE_iff u).mp huE) φ with ⟨h1, _⟩ | h
            · exfalso; have hc := hcard_map_card u φ F1G F1H h1
              rw [Finset.erase_eq_of_notMem hu_n1, Finset.card_erase_of_mem hw1] at hc; omega
            · exact h
          let IHr : PIntervalRep H :=
            { l := fun v => -IH.r v, r := fun v => -IH.l v, hlr := fun v => neg_le_neg (IH.hlr v),
              hadj := fun x y => by rw [IH.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
          have hIHr : PIsTidy IHr := fun v M hM hsub => by
            obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIH v M hM hsub; exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
          have hF1Hr : pF1 IHr = F2H := by
            ext x; simp only [IHr, F2H, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hF2Hr : pF2 IHr = F1H := by
            ext x; simp only [IHr, F1H, mem_pF1, mem_pF2]
            exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
          have hAnn12 : AnnotIso G H F1G R1G F2H R2H := by
            have h := annotIso_untouched_flank hn IG hIG IHr hIHr hconnG hconnH
              hF1G hF2G (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
              huE ((hE_iff u).mp huE) hu2 (hF2Hr.symm ▸ hw1) φ
              (fun x => by rw [hF1Hr]; exact hmaps.1 x)
            rwa [hF1Hr] at h
          simp only [sideR, if_neg (show u ∉ pF1 IG from hu_n1), if_pos (show σ u ∈ pF1 IH from hw1)]
          exact hAnn_touched F2G R2G _ F1H R1H _ hsepG.2.1 hsepH.1 hu2 hw1 hmaps.2 (hAnn_from_untouched.2.2.2 hAnn12)
        · have hw_n1 : σ u ∉ F1H := Finset.disjoint_right.mp hflH.2.1 hw2
          have hmaps : (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) ∧
                       (∀ x : ({u}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F2H) := by
            rcases hcard_dich G H IG hIG IH hIH hconnG hconnH huE ((hE_iff u).mp huE) φ with h | ⟨h1, _⟩
            · exact h
            · exfalso; have hc := hcard_map_card u φ F1G F2H h1
              rw [Finset.erase_eq_of_notMem hu_n1, Finset.card_erase_of_mem hw2] at hc; omega
          have hAnn11 := annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
            huE ((hE_iff u).mp huE) hu2 hw2 φ hmaps.1
          simp only [sideR, if_neg (show u ∉ pF1 IG from hu_n1), if_neg (show σ u ∉ pF1 IH from hw_n1)]
          exact hAnn_touched F2G R2G _ F2H R2H _ hsepG.2.1 hsepH.2.1 hu2 hw2 hmaps.2 (hAnn_from_untouched.2.1 hAnn11)
    -- Pick v ∈ pE G minimizing sideR G IG v!
    obtain ⟨v0, _, hv0E, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
    obtain ⟨v, hvE, hv_min⟩ := Finset.exists_min_image (pE G) (sideR G IG) ⟨v0, hv0E⟩
    -- Notice σ v minimizes sideR H IH over all pE H!
    have hσv_min : ∀ y ∈ pE H, sideR H IH (σ v) ≤ sideR H IH y := by
      intro y hyE
      let u := σ.symm y
      have hsu : σ u = y := σ.apply_symm_apply y
      have huE : u ∈ pE G := (hE_iff u).mpr (hsu.symm ▸ hyE)
      rw [← hsideR_eq v hvE, ← hsu, ← hsideR_eq u huE]
      exact hv_min u huE
    -- Helper: if u ∈ F1K ∩ pE K minimizes sideR K IK over pE K, then u satisfies hdom on F1K!
    have hmin_dom_left : ∀ (K : SimpleGraph (Fin n)) (IK : PIntervalRep K) (hIK : PIsTidy IK) (hc : K.Connected)
        (hF1K : (pF1 IK).Nonempty),
        ∀ u ∈ pF1 IK,
        u ∈ pE K → (∀ y ∈ pE K, sideR K IK u ≤ sideR K IK y) →
        ∀ c ∈ pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK),
          K.Adj u c → ∀ z ∈ pF1 IK, z ≠ u → K.Adj c z := by
      intro K IK hIK hc hF1K u huF1 huE hmin
      obtain ⟨u0, hu0F1, hu0E, hu0dom⟩ := pE_simplicial_left (by omega) IK hIK hc hF1K
      have hle := hmin u0 hu0E
      simp only [sideR, if_pos huF1, if_pos hu0F1] at hle
      have hsub : K.neighborFinset u0 ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK)) ⊆
                  K.neighborFinset u ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK)) := by
        intro c hc'; obtain ⟨ha, hcR⟩ := Finset.mem_inter.mp hc'
        rw [SimpleGraph.mem_neighborFinset] at ha
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hu0dom u huF1 c (Finset.mem_inter.mp hcR).1 ha), hcR⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hle
      intro c hcR huc z hzF1 _
      have hmem : c ∈ K.neighborFinset u0 ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF1 IK)) :=
        heq.symm ▸ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huc, hcR⟩
      exact (hu0dom z hzF1 c (Finset.mem_inter.mp hcR).1 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hmem).1)).symm
    have hmin_dom_right : ∀ (K : SimpleGraph (Fin n)) (IK : PIntervalRep K) (hIK : PIsTidy IK) (hc : K.Connected)
        (hF2K : (pF2 IK).Nonempty),
        ∀ u ∈ pF2 IK,
        u ∈ pE K → (∀ y ∈ pE K, sideR K IK u ≤ sideR K IK y) →
        ∀ c ∈ pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK),
          K.Adj u c → ∀ z ∈ pF2 IK, z ≠ u → K.Adj c z := by
      intro K IK hIK hc hF2K u huF2 huE hmin
      obtain ⟨u0, hu0F2, hu0E, hu0dom⟩ := pE_simplicial_right (by omega) IK hIK hc hF2K
      have hflK := pBulk_flanks_of_tidy IK hIK hc
      have hle := hmin u0 hu0E
      have hu_n1 : u ∉ pF1 IK := Finset.disjoint_right.mp hflK.2.1 huF2
      have hu0_n1 : u0 ∉ pF1 IK := Finset.disjoint_right.mp hflK.2.1 hu0F2
      simp only [sideR, if_neg hu_n1, if_neg hu0_n1] at hle
      have hsub : K.neighborFinset u0 ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK)) ⊆
                  K.neighborFinset u ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK)) := by
        intro c hc'; obtain ⟨ha, hcR⟩ := Finset.mem_inter.mp hc'
        rw [SimpleGraph.mem_neighborFinset] at ha
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hu0dom u huF2 c (Finset.mem_inter.mp hcR).1 ha), hcR⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hle
      intro c hcR huc z hzF2 _
      have hmem : c ∈ K.neighborFinset u0 ∩ (pClosedNbhdSet K (pBulk K) ∩ pClosedNbhdSet K (pF2 IK)) :=
        heq.symm ▸ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huc, hcR⟩
      exact (hu0dom z hzF2 c (Finset.mem_inter.mp hcR).1 ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hmem).1)).symm
    -- Now dispatch on which sides contain v and σ v, applying reconst_of_flank_ge2!
    have hAnn_from_untouched :
        (AnnotIso G H F2G R2G F2H R2H → AnnotIso G H F1G R1G F1H R1H) ∧
        (AnnotIso G H F1G R1G F1H R1H → AnnotIso G H F2G R2G F2H R2H) ∧
        (AnnotIso G H F2G R2G F1H R1H → AnnotIso G H F1G R1G F2H R2H) ∧
        (AnnotIso G H F1G R1G F2H R2H → AnnotIso G H F2G R2G F1H R1H) := by
      rcases hHFi with ⟨h11, h22⟩ | ⟨_, h12, h21⟩
      · exact ⟨fun _ => h11, fun _ => h22,
          fun h21' => annotIso_trans h11 (annotIso_trans (annotIso_symm h21') h22),
          fun h12' => annotIso_trans h22 (annotIso_trans (annotIso_symm h12') h11)⟩
      · exact ⟨fun h22' => annotIso_trans h12 (annotIso_trans (annotIso_symm h22') h21),
          fun h11' => annotIso_trans h21 (annotIso_trans (annotIso_symm h11') h12),
          fun _ => h12, fun _ => h21⟩
    let IGr : PIntervalRep G :=
      { l := fun v => -IG.r v, r := fun v => -IG.l v, hlr := fun v => neg_le_neg (IG.hlr v),
        hadj := fun x y => by rw [IG.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
    let IHr : PIntervalRep H :=
      { l := fun v => -IH.r v, r := fun v => -IH.l v, hlr := fun v => neg_le_neg (IH.hlr v),
        hadj := fun x y => by rw [IH.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩ }
    have hIGr : PIsTidy IGr := fun x M hM hsub => by
      obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIG x M hM hsub; exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
    have hIHr : PIsTidy IHr := fun x M hM hsub => by
      obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hIH x M hM hsub; exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩
    have hF1Gr : pF1 IGr = F2G := by
      ext x; simp only [IGr, F2G, mem_pF1, mem_pF2]
      exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
    have hF2Gr : pF2 IGr = F1G := by
      ext x; simp only [IGr, F1G, mem_pF1, mem_pF2]
      exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
    have hF1Hr : pF1 IHr = F2H := by
      ext x; simp only [IHr, F2H, mem_pF1, mem_pF2]
      exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
    have hF2Hr : pF2 IHr = F1H := by
      ext x; simp only [IHr, F1H, mem_pF1, mem_pF2]
      exact ⟨fun h s hs => by have := h s hs; linarith, fun h s hs => by have := h s hs; linarith⟩
    rcases cards v with ⟨φ⟩
    have hvF : v ∈ F1G ∪ F2G := hflG.1 ▸ pE_subset_flanks G hvE
    have hwF : σ v ∈ F1H ∪ F2H := hflH.1 ▸ pE_subset_flanks H ((hE_iff v).mp hvE)
    rcases Finset.mem_union.mp hvF with hv1 | hv2
    · have hv_n2 : v ∉ F2G := Finset.disjoint_left.mp hflG.2.1 hv1
      rcases Finset.mem_union.mp hwF with hw1 | hw2
      · have hmaps : (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) ∧
                     (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F2H) := by
          rcases hcard_dich G H IG hIG IH hIH hconnG hconnH hvE ((hE_iff v).mp hvE) φ with h | ⟨_, h2⟩
          · exact h
          · exfalso; have hc := hcard_map_card v φ F2G F1H h2
            rw [Finset.erase_eq_of_notMem hv_n2, Finset.card_erase_of_mem hw1] at hc; omega
        have hAnn22 : AnnotIso G H F2G R2G F2H R2H := by
          have h := annotIso_untouched_flank hn IGr hIGr IHr hIHr hconnG hconnH
            (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
            hvE ((hE_iff v).mp hvE) (hF2Gr.symm ▸ hv1) (hF2Hr.symm ▸ hw1) φ
            (fun x => by rw [hF1Gr, hF1Hr]; exact hmaps.2 x)
          rwa [hF1Gr, hF1Hr] at h
        exact reconst_of_flank_ge2 hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H hge2
          (hAnn_from_untouched.1 hAnn22) hvE ((hE_iff v).mp hvE) hv1 hw1
          (hmin_dom_left G IG hIG hconnG hF1G v hv1 hvE hv_min)
          (hmin_dom_left H IH hIH hconnH hF1H (σ v) hw1 ((hE_iff v).mp hvE) hσv_min)
          (hnbdeg v) φ hmaps.1
      · have hmaps : (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F2H) ∧
                     (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F1H) := by
          rcases hcard_dich G H IG hIG IH hIH hconnG hconnH hvE ((hE_iff v).mp hvE) φ with ⟨_, h2⟩ | h
          · exfalso; have hc := hcard_map_card v φ F2G F2H h2
            rw [Finset.erase_eq_of_notMem hv_n2, Finset.card_erase_of_mem hw2] at hc; omega
          · exact h
        have hAnn21 : AnnotIso G H F2G R2G F1H R1H := by
          have h := annotIso_untouched_flank hn IGr hIGr IH hIH hconnG hconnH
            (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) hF1H hF2H
            hvE ((hE_iff v).mp hvE) (hF2Gr.symm ▸ hv1) hw2 φ
            (fun x => by rw [hF1Gr]; exact hmaps.2 x)
          rwa [hF1Gr] at h
        exact reconst_of_flank_ge2 hn IG hIG IHr hIHr hconnG hconnH hF1G hF2G
          (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H) hge2
          (by rw [hF1Hr]; exact hAnn_from_untouched.2.2.1 hAnn21) hvE ((hE_iff v).mp hvE)
          hv1 (hF1Hr.symm ▸ hw2)
          (hmin_dom_left G IG hIG hconnG hF1G v hv1 hvE hv_min)
          (by rw [hF1Hr]; exact hmin_dom_right H IH hIH hconnH hF2H (σ v) hw2 ((hE_iff v).mp hvE) hσv_min)
          (hnbdeg v) φ (fun x => by rw [hF1Hr]; exact hmaps.1 x)
    · have hv_n1 : v ∉ F1G := Finset.disjoint_right.mp hflG.2.1 hv2
      rcases Finset.mem_union.mp hwF with hw1 | hw2
      · have hmaps : (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F2H) ∧
                     (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F1H) := by
          rcases hcard_dich G H IG hIG IH hIH hconnG hconnH hvE ((hE_iff v).mp hvE) φ with ⟨h1, _⟩ | h
          · exfalso; have hc := hcard_map_card v φ F1G F1H h1
            rw [Finset.erase_eq_of_notMem hv_n1, Finset.card_erase_of_mem hw1] at hc; omega
          · exact h
        have hAnn12 : AnnotIso G H F1G R1G F2H R2H := by
          have h := annotIso_untouched_flank hn IG hIG IHr hIHr hconnG hconnH
            hF1G hF2G (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
            hvE ((hE_iff v).mp hvE) hv2 (hF2Hr.symm ▸ hw1) φ
            (fun x => by rw [hF1Hr]; exact hmaps.1 x)
          rwa [hF1Hr] at h
        exact reconst_of_flank_ge2 hn IGr hIGr IH hIH hconnG hconnH
          (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) hF1H hF2H
          (by rw [hF1Gr]; omega)
          (by rw [hF1Gr]; exact hAnn_from_untouched.2.2.2 hAnn12) hvE ((hE_iff v).mp hvE)
          (hF1Gr.symm ▸ hv2) hw1
          (by rw [hF1Gr]; exact hmin_dom_right G IG hIG hconnG hF2G v hv2 hvE hv_min)
          (hmin_dom_left H IH hIH hconnH hF1H (σ v) hw1 ((hE_iff v).mp hvE) hσv_min)
          (hnbdeg v) φ (fun x => by rw [hF1Gr]; exact hmaps.2 x)
      · have hmaps : (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F1G ↔ (φ x).1 ∈ F1H) ∧
                     (∀ x : ({v}ᶜ : Set (Fin n)), x.1 ∈ F2G ↔ (φ x).1 ∈ F2H) := by
          rcases hcard_dich G H IG hIG IH hIH hconnG hconnH hvE ((hE_iff v).mp hvE) φ with h | ⟨h1, _⟩
          · exact h
          · exfalso; have hc := hcard_map_card v φ F1G F2H h1
            rw [Finset.erase_eq_of_notMem hv_n1, Finset.card_erase_of_mem hw2] at hc; omega
        have hAnn11 := annotIso_untouched_flank hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
          hvE ((hE_iff v).mp hvE) hv2 hw2 φ hmaps.1
        exact reconst_of_flank_ge2 hn IGr hIGr IHr hIHr hconnG hconnH
          (hF1Gr.symm ▸ hF2G) (hF2Gr.symm ▸ hF1G) (hF1Hr.symm ▸ hF2H) (hF2Hr.symm ▸ hF1H)
          (by rw [hF1Gr]; omega)
          (by rw [hF1Gr, hF1Hr]; exact hAnn_from_untouched.2.1 hAnn11) hvE ((hE_iff v).mp hvE)
          (hF1Gr.symm ▸ hv2) (hF1Hr.symm ▸ hw2)
          (by rw [hF1Gr]; exact hmin_dom_right G IG hIG hconnG hF2G v hv2 hvE hv_min)
          (by rw [hF1Hr]; exact hmin_dom_right H IH hIH hconnH hF2H (σ v) hw2 ((hE_iff v).mp hvE) hσv_min)
          (hnbdeg v) φ (fun x => by rw [hF1Gr, hF1Hr]; exact hmaps.2 x)



/- ### Section 6d: Cases 4b and 5b (At least two twin classes of pVmax, |F1|=1, |F2|∈{1,2}) -/

lemma tidy_vmax_twin_endpoints {n : ℕ} {G : SimpleGraph (Fin n)} (IG : PIntervalRep G) (hIG : PIsTidy IG)
    {s t : Fin n} (hs : s ∈ pVmax G) (ht : t ∈ pVmax G) :
    (IG.r s = IG.r t → pClosedNbhd G s = pClosedNbhd G t) ∧
    (IG.l s = IG.l t → pClosedNbhd G s = pClosedNbhd G t) ∧
    (pClosedNbhd G s = pClosedNbhd G t → IG.l s = IG.l t ∧ IG.r s = IG.r t) := by
  have hcard_eq : (pClosedNbhd G s).card = (pClosedNbhd G t).card := by
    have hns : s ∉ G.neighborFinset s := by simp [SimpleGraph.mem_neighborFinset]
    have hnt : t ∉ G.neighborFinset t := by simp [SimpleGraph.mem_neighborFinset]
    simp only [pClosedNbhd, Finset.card_insert_of_notMem hns, Finset.card_insert_of_notMem hnt,
      SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp ht).2]
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    rcases le_total (IG.l s) (IG.l t) with hlt | hlt
    · have hsub : pClosedNbhd G t ⊆ pClosedNbhd G s := by
        intro x hx; rw [mem_pClosedNbhd_overlap IG] at hx ⊢; exact ⟨by linarith, by linarith⟩
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
    · have hsub : pClosedNbhd G s ⊆ pClosedNbhd G t := by
        intro x hx; rw [mem_pClosedNbhd_overlap IG] at hx ⊢; exact ⟨by linarith, by linarith⟩
      exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  · intro hl
    rcases le_total (IG.r s) (IG.r t) with hrt | hrt
    · have hsub : pClosedNbhd G s ⊆ pClosedNbhd G t := by
        intro x hx; rw [mem_pClosedNbhd_overlap IG] at hx ⊢; exact ⟨by linarith, by linarith⟩
      exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    · have hsub : pClosedNbhd G t ⊆ pClosedNbhd G s := by
        intro x hx; rw [mem_pClosedNbhd_overlap IG] at hx ⊢; exact ⟨by linarith, by linarith⟩
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
  · intro heq
    have h1 := hIG s {t} (Finset.singleton_nonempty t) (by simp [pClosedNbhdSet, heq])
    have h2 := hIG t {s} (Finset.singleton_nonempty s) (by simp [pClosedNbhdSet, heq])
    simp only [Finset.mem_singleton, exists_eq_left] at h1 h2
    exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

lemma case4b5b_right_cut_props {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    {f1 : Fin n}
    (hF1_eq : pF1 IG = {f1})
    (hF2_ne : (pF2 IG).Nonempty)
    (htw2 : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t)
    {w2 : Fin n} (hw2V : w2 ∈ pVmax G) (hw2_max : ∀ s ∈ pVmax G, IG.r s ≤ IG.r w2) :
    let F2 := pF2 IG
    let A2 := Finset.univ.filter (fun v : Fin n => IG.l w2 ≤ IG.l v)
    let C2 := Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2 ∧ IG.l w2 ≤ IG.r v)
    let B2 := Finset.univ.filter (fun v : Fin n => IG.r v < IG.l w2)
    IsCleanSep G A2 C2 B2 ∧
    (∀ c ∈ C2, G.Adj c w2) ∧ w2 ∈ A2 ∧ f1 ∈ B2 ∧
    (∀ c ∈ C2, ∀ f ∈ F2, ¬ G.Adj c f) ∧
    (∀ c ∈ C2, G.Adj f1 c → ∀ b ∈ B2, b ≠ f1 → G.Adj c b) ∧
    (∀ v : Fin n, v ∈ A2 ↔ pClosedNbhd G v ⊆ pClosedNbhd G w2 ∪ F2) ∧
    (∀ v : Fin n, v ∈ C2 ↔ v ∈ pClosedNbhd G w2 ∧ v ∉ A2) ∧
    (∀ (v : Fin n) (hv : v ≠ f1),
      (v ∈ A2 ↔ ∀ x : ({f1}ᶜ : Set (Fin n)), x ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hv⟩ →
        x ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w2, fun h => by
          have hf1m : f1 ∈ pF1 IG := by rw [hF1_eq]; exact Finset.mem_singleton_self f1
          have := (mem_pF1 IG f1).mp hf1m w2 hw2V; rw [h] at this; linarith [IG.hlr f1]⟩ ∨
        x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))))) ∧
    (∀ s : ({f1}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.r s.1 = IG.r w2) ↔
      (s ∈ pVmax (G.induce ({f1}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f1}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) s →
         (∃ f ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))),
           pSideEqv (G.induce ({f1}ᶜ : Set (Fin n))) {s} x f) →
         x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))))) := by
  intro F2 A2 C2 B2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hf1_mem : f1 ∈ pF1 IG := by
    rw [hF1_eq]; exact Finset.mem_singleton_self f1
  have hf1_lt : ∀ s ∈ pVmax G, IG.r f1 < IG.l s := (mem_pF1 IG f1).mp hf1_mem
  have hw2_ne_f1 : w2 ≠ f1 := fun h => by have := hf1_lt w2 hw2V; subst h; linarith [IG.hlr w2]
  have hflG := pBulk_flanks_of_tidy IG hIG hconn
  have hf1E : f1 ∈ pE G := by
    obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconn ⟨f1, hf1_mem⟩
    rw [hF1_eq, Finset.mem_singleton] at hv1; subst hv1; exact hvE
  have hf1F : f1 ∈ pFlankVerts G := pE_subset_flanks G hf1E
  have hiii := lem_connected_vmaxdeg_iii (by omega) f1 hf1F
  have hfv := flanks_of_card_in_pE (by omega) IG hIG hconn hf1E
  have hconn_f1 : (G.induce ({f1}ᶜ : Set (Fin n))).Connected := (Finset.mem_filter.mp hf1E).2.1
  -- Disjointness & halfcut clean sep
  have hBC : Disjoint B2 C2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [B2, C2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
  have hCA : Disjoint C2 A2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [C2, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
  have hBA : Disjoint B2 A2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [B2, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith [IG.hlr x]
  have hcov : B2 ∪ C2 ∪ A2 = Finset.univ := by
    ext x; simp only [B2, C2, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : IG.l w2 ≤ IG.l x
    · right; exact h1
    · push Not at h1
      by_cases h2 : IG.l w2 ≤ IG.r x
      · left; right; exact ⟨h1, h2⟩
      · push Not at h2; left; left; exact h2
  have hsep_BCA : IsCleanSep G B2 C2 A2 :=
    isCleanSep_of_halfcut IG B2 C2 A2 (IG.l w2) hBC hCA hBA hcov
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun c hc => (Finset.mem_filter.mp hc).2)
      (fun b hb => (Finset.mem_filter.mp hb).2)
  have hsep_ACB : IsCleanSep G A2 C2 B2 := isCleanSep_swap hsep_BCA
  have hw2A : w2 ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hf1B : f1 ∈ B2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1_lt w2 hw2V⟩
  have hC_adj_w2 : ∀ c ∈ C2, G.Adj c w2 := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    rw [IG.hadj]
    exact ⟨fun h => by subst h; linarith, by linarith [IG.hlr w2], by linarith [IG.hlr w2]⟩
  have hC_na_F2 : ∀ c ∈ C2, ∀ f ∈ F2, ¬ G.Adj c f := by
    intro c hc f hf hcf
    have hc' := (Finset.mem_filter.mp hc).2
    have hcf' := (IG.hadj c f).mp hcf
    have hf_gt : IG.r w2 < IG.l f := (mem_pF2 IG f).mp hf w2 hw2V
    -- N[w2] ⊆ N[c] and f ∈ N[c] \ N[w2] ⇒ deg(c) >= deg(w2) + 1!
    have hsub : insert f (pClosedNbhd G w2) ⊆ pClosedNbhd G c := by
      intro x hx
      rcases Finset.mem_insert.mp hx with heq | hxw
      · rw [heq]; exact (mem_pClosedNbhd G c f).mpr (Or.inr hcf)
      · rw [mem_pClosedNbhd_overlap IG] at hxw ⊢; exact ⟨by linarith, by linarith⟩
    have hf_not : f ∉ pClosedNbhd G w2 := by
      rw [mem_pClosedNbhd_overlap IG]; push Not; intro _; linarith
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hf_not] at hcard
    have hnw2 : w2 ∉ G.neighborFinset w2 := by simp [SimpleGraph.mem_neighborFinset]
    have hnc : c ∉ G.neighborFinset c := by simp [SimpleGraph.mem_neighborFinset]
    simp only [pClosedNbhd, Finset.card_insert_of_notMem hnw2, Finset.card_insert_of_notMem hnc,
      SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hw2V).2] at hcard
    have hle := degree_le_pMaxDeg G c
    omega
  have hdom_f1 : ∀ c ∈ C2, G.Adj f1 c → ∀ b ∈ B2, b ≠ f1 → G.Adj c b := by
    intro c hc hfc b hb hbf
    have hc' := (Finset.mem_filter.mp hc).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hfc' := (IG.hadj f1 c).mp hfc
    have hb_not_F1 : b ∉ pF1 IG := by
      rw [hF1_eq, Finset.mem_singleton]; exact hbf
    rw [mem_pF1] at hb_not_F1
    push Not at hb_not_F1
    obtain ⟨s, hsV, hsb⟩ := hb_not_F1
    have hf1s := hf1_lt s hsV
    rw [IG.hadj]
    exact ⟨fun h => Finset.disjoint_left.mp hBC (h ▸ hb) hc, by linarith, by linarith [IG.hlr b]⟩
  have hA2_iff : ∀ v : Fin n, v ∈ A2 ↔ pClosedNbhd G v ⊆ pClosedNbhd G w2 ∪ F2 := by
    intro v; constructor
    · intro hv x hx
      have hv' := (Finset.mem_filter.mp hv).2
      have hx' := (mem_pClosedNbhd_overlap IG v x).mp hx
      by_cases hxr : IG.l x ≤ IG.r w2
      · exact Finset.mem_union_left _ ((mem_pClosedNbhd_overlap IG w2 x).mpr ⟨by linarith, hxr⟩)
      · push Not at hxr
        exact Finset.mem_union_right _ ((mem_pF2 IG x).mpr (fun s hs => lt_of_le_of_lt (hw2_max s hs) hxr))
    · intro hsub
      have hsub' : pClosedNbhd G v ⊆ pClosedNbhdSet G (insert w2 F2) := by
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨w2, Finset.mem_insert_self _ _, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_of_mem h2, (mem_pClosedNbhd G x x).mpr (Or.inl rfl)⟩
      obtain ⟨m, hm, hlm⟩ := (hIG v (insert w2 F2) (Finset.insert_nonempty _ _) hsub').1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmF2
      · exact hlm
      · have := (mem_pF2 IG m).mp hmF2 w2 hw2V; linarith [IG.hlr w2]
  have hC2_iff : ∀ v : Fin n, v ∈ C2 ↔ v ∈ pClosedNbhd G w2 ∧ v ∉ A2 := by
    intro v
    simp only [C2, A2, Finset.mem_filter, Finset.mem_univ, true_and, mem_pClosedNbhd_overlap IG w2 v]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by linarith [IG.hlr w2]⟩, by linarith⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨by linarith, h1⟩
  -- Pick u0 ∈ N[w1] \ N[w2] for some w1 ∈ pVmax G not a twin of w2!
  have hex_left_B2 : ∃ u0 : Fin n, u0 ≠ f1 ∧ u0 ∈ B2 := by
    obtain ⟨s1, hs1V, s2, hs2V, hneq⟩ := htw2
    have hex_nt : ∃ w1 ∈ pVmax G, pClosedNbhd G w1 ≠ pClosedNbhd G w2 := by
      by_cases h : pClosedNbhd G s1 = pClosedNbhd G w2
      · exact ⟨s2, hs2V, fun h2 => hneq (h.trans h2.symm)⟩
      · exact ⟨s1, hs1V, h⟩
    obtain ⟨w1, hw1V, hw1_nt⟩ := hex_nt
    have hcard_eq : (pClosedNbhd G w1).card = (pClosedNbhd G w2).card := by
      have h1 : w1 ∉ G.neighborFinset w1 := by simp [SimpleGraph.mem_neighborFinset]
      have h2 : w2 ∉ G.neighborFinset w2 := by simp [SimpleGraph.mem_neighborFinset]
      simp only [pClosedNbhd, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hw1V).2, (Finset.mem_filter.mp hw2V).2]
    have hnot_sub : ¬ pClosedNbhd G w1 ⊆ pClosedNbhd G w2 := fun h =>
      hw1_nt (Finset.eq_of_subset_of_card_le h (le_of_eq hcard_eq.symm))
    obtain ⟨u0, hu01, hu02⟩ := Finset.not_subset.mp hnot_sub
    have hu0_ne_f1 : u0 ≠ f1 := by
      intro h; subst h
      have := (mem_pClosedNbhd_overlap IG w1 u0).mp hu01
      have := hf1_lt w1 hw1V; linarith
    have hu0B2 : u0 ∈ B2 := by
      have h1 := (mem_pClosedNbhd_overlap IG w1 u0).mp hu01
      rw [mem_pClosedNbhd_overlap IG w2 u0] at hu02; push Not at hu02
      have hrw1 : IG.r w1 < IG.r w2 := lt_of_le_of_ne (hw2_max w1 hw1V)
        (fun h => hw1_nt ((tidy_vmax_twin_endpoints IG hIG hw1V hw2V).1 h))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      have := hu02 hge; linarith
    exact ⟨u0, hu0_ne_f1, hu0B2⟩
  have hfl_f1_eq : ∀ x : ({f1}ᶜ : Set (Fin n)),
      x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) ↔ x.1 ∈ F2 := by
    intro x
    rw [hfv.1, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | h2)
      · rw [hF1_eq, Finset.mem_singleton] at h1; exact (x.2 h1).elim
      · exact h2
    · intro h2; right; exact h2
  have hA2_del : ∀ v : Fin n, ∀ hvf : v ≠ f1,
      (v ∈ A2 ↔ ∀ x : ({f1}ᶜ : Set (Fin n)), x ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf⟩ →
        x ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w2, hw2_ne_f1⟩ ∨
        x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n)))) := by
    intro v hvf; constructor
    · intro hvA x hx
      have hxG : x.1 ∈ pClosedNbhd G v := by
        rw [mem_pClosedNbhd] at hx ⊢
        rcases hx with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr ha
      rcases Finset.mem_union.mp ((hA2_iff v).mp hvA hxG) with h1 | h2
      · left; rw [mem_pClosedNbhd] at h1 ⊢
        rcases h1 with heq | ha
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ha
      · right; exact (hfl_f1_eq x).mpr h2
    · intro hsub
      rw [hA2_iff]
      intro x hx
      by_cases hxf : x = f1
      · subst x
        -- Show f1 ∉ pClosedNbhd G v!
        exfalso
        have hv_in : (⟨v, hvf⟩ : ({f1}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf⟩ :=
          (mem_pClosedNbhd _ _ _).mpr (Or.inl rfl)
        have hv_mem := hsub ⟨v, hvf⟩ hv_in
        have hvf_adj : G.Adj f1 v := by
          rw [mem_pClosedNbhd] at hx
          rcases hx with heq | ha
          · exact (hvf heq.symm).elim
          · exact ha.symm
        rcases hv_mem with hvW2 | hvF2
        · -- v ∈ N[w2] and G.Adj f1 v!
          have hvW2' : IG.l w2 ≤ IG.r v := ((mem_pClosedNbhd_overlap IG w2 v).mp (by
            rw [mem_pClosedNbhd] at hvW2 ⊢
            rcases hvW2 with heq | ha
            · exact Or.inl (congrArg Subtype.val heq)
            · exact Or.inr ha)).1
          have hvC2 : v ∈ C2 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvW2'⟩
            have := (IG.hadj f1 v).mp hvf_adj
            have := hf1_lt w2 hw2V
            linarith
          obtain ⟨u0, hu0ne, hu0B2⟩ := hex_left_B2
          have hv_adj_u0 : G.Adj v u0 := hdom_f1 v hvC2 hvf_adj u0 hu0B2 hu0ne
          have hu0_in : (⟨u0, hu0ne⟩ : ({f1}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf⟩ :=
            (mem_pClosedNbhd _ _ _).mpr (Or.inr hv_adj_u0)
          rcases hsub ⟨u0, hu0ne⟩ hu0_in with hu0W2 | hu0F2
          · have hu0W2' : IG.l w2 ≤ IG.r u0 := ((mem_pClosedNbhd_overlap IG w2 u0).mp (by
              rw [mem_pClosedNbhd] at hu0W2 ⊢
              rcases hu0W2 with heq | ha
              · exact Or.inl (congrArg Subtype.val heq)
              · exact Or.inr ha)).1
            have := (Finset.mem_filter.mp hu0B2).2; linarith
          · have hu0F2' := (hfl_f1_eq ⟨u0, hu0ne⟩).mp hu0F2
            have := (mem_pF2 IG u0).mp hu0F2' w2 hw2V
            have := (Finset.mem_filter.mp hu0B2).2
            linarith [IG.hlr u0, IG.hlr w2]
        · have hvF2' := (hfl_f1_eq ⟨v, hvf⟩).mp hvF2
          have h1 := (mem_pF2 IG v).mp hvF2' w2 hw2V
          have h2 := hf1_lt w2 hw2V
          have h3 := (IG.hadj f1 v).mp hvf_adj
          linarith [IG.hlr w2]
      · have hx_in : (⟨x, hxf⟩ : ({f1}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf⟩ := by
          rw [mem_pClosedNbhd] at hx ⊢
          rcases hx with rfl | ha
          · exact Or.inl (Subtype.ext rfl)
          · exact Or.inr ha
        rcases hsub ⟨x, hxf⟩ hx_in with hxW2 | hxF2
        · refine Finset.mem_union_left _ ?_
          rw [mem_pClosedNbhd] at hxW2 ⊢
          rcases hxW2 with heq | ha
          · exact Or.inl (congrArg Subtype.val heq)
          · exact Or.inr ha
        · exact Finset.mem_union_right _ ((hfl_f1_eq ⟨x, hxf⟩).mp hxF2)
  -- Combinatorial characterization of W2 in G - f1!
  have hW2_char : ∀ s : ({f1}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.r s.1 = IG.r w2) ↔
      (s ∈ pVmax (G.induce ({f1}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f1}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) s →
         (∃ f ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))),
           pSideEqv (G.induce ({f1}ᶜ : Set (Fin n))) {s} x f) →
         x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n)))) := by
    intro s
    have hSconn : ((G.induce ({f1}ᶜ : Set (Fin n))).induce (({s} : Finset ({f1}ᶜ : Set (Fin n))) : Set _)).Connected :=
      { preconnected := fun x y => by
          have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
          subst this; exact SimpleGraph.Reachable.refl _,
        nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
    have hfl_s := lem_flanks_sideEqv (IG.induce ({f1}ᶜ : Set (Fin n))) hconn_f1 (Finset.singleton_nonempty s) hSconn
    have hcs : pClosedNbhdSet (G.induce ({f1}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) s := by
      simp [pClosedNbhdSet]
    constructor
    · rintro ⟨hsV, hsr⟩
      have hsV' : s ∈ pVmax (G.induce ({f1}ᶜ : Set (Fin n))) := (hiii.2.1 s).mpr hsV
      refine ⟨hsV', fun x hxNot ⟨f, hfFl, heqv⟩ => ?_⟩
      have hfF2 : f.1 ∈ F2 := (hfl_f1_eq f).mp hfFl
      have hfR : f ∈ Finset.univ.filter (fun w : ({f1}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f1}ᶜ : Set (Fin n))).r t < (IG.induce ({f1}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f.1).mp hfF2 s.1 hsV
      have hds_ge : pMaxDeg (G.induce ({f1}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({f1}ᶜ : Set (Fin n))).degree s := by
        exact le_trans (Nat.sub_le _ _) (le_of_eq (Finset.mem_filter.mp hsV').2.symm)
      rcases (hfl_s.1 x).mp (hcs.symm ▸ hxNot) with hxL | hxR
      · exact (hfl_s.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ x hxL f hfR heqv).elim
      · rw [hfl_f1_eq]
        have hxs : IG.r s.1 < IG.l x.1 := (Finset.mem_filter.mp hxR).2 s (Finset.mem_singleton_self s)
        exact (mem_pF2 IG x.1).mpr (fun t ht => lt_of_le_of_lt (hw2_max t ht) (hsr ▸ hxs))
    · rintro ⟨hsV', hcond⟩
      have hsV : s.1 ∈ pVmax G := (hiii.2.1 s).mp hsV'
      refine ⟨hsV, ?_⟩
      by_contra hne
      have hsr : IG.r s.1 < IG.r w2 := lt_of_le_of_ne (hw2_max s.1 hsV) hne
      have hnt : pClosedNbhd G s.1 ≠ pClosedNbhd G w2 := fun heq =>
        hne ((tidy_vmax_twin_endpoints IG hIG hsV hw2V).2.2 heq).2
      have hcard_eq : (pClosedNbhd G s.1).card = (pClosedNbhd G w2).card := by
        have h1 : s.1 ∉ G.neighborFinset s.1 := by simp [SimpleGraph.mem_neighborFinset]
        have h2 : w2 ∉ G.neighborFinset w2 := by simp [SimpleGraph.mem_neighborFinset]
        simp only [pClosedNbhd, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hsV).2, (Finset.mem_filter.mp hw2V).2]
      have hnot_sub : ¬ pClosedNbhd G w2 ⊆ pClosedNbhd G s.1 := fun h =>
        hnt (Finset.eq_of_subset_of_card_le h (le_of_eq hcard_eq)).symm
      obtain ⟨x0, hx0w2, hx0s⟩ := Finset.not_subset.mp hnot_sub
      have hx0_ne_f1 : x0 ≠ f1 := by
        intro h; subst h
        have := (mem_pClosedNbhd_overlap IG w2 x0).mp hx0w2
        have := hf1_lt w2 hw2V; linarith
      have hsl : IG.l s.1 < IG.l w2 := by
        by_contra hge; push Not at hge
        have hsub : pClosedNbhd G s.1 ⊆ pClosedNbhd G w2 := by
          intro t ht; rw [mem_pClosedNbhd_overlap IG] at ht ⊢; exact ⟨by linarith, by linarith⟩
        exact hnt (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      have hx0_gt : IG.r s.1 < IG.l x0 := by
        have h1 := (mem_pClosedNbhd_overlap IG w2 x0).mp hx0w2
        rw [mem_pClosedNbhd_overlap IG s.1 x0] at hx0s; push Not at hx0s
        exact hx0s (by linarith)
      have hx0R : (⟨x0, hx0_ne_f1⟩ : ({f1}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f1}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f1}ᶜ : Set (Fin n))).r t < (IG.induce ({f1}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]; exact hx0_gt
      obtain ⟨f0, hf0F2⟩ := hF2_ne
      have hf0_ne_f1 : f0 ≠ f1 := fun h => by
        subst h; have := (mem_pF2 IG f0).mp hf0F2 w2 hw2V; have := hf1_lt w2 hw2V; linarith [IG.hlr f0, IG.hlr w2]
      have hf0R : (⟨f0, hf0_ne_f1⟩ : ({f1}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f1}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f1}ᶜ : Set (Fin n))).r t < (IG.induce ({f1}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f0).mp hf0F2 s.1 hsV
      have hx0Fl : (⟨x0, hx0_ne_f1⟩ : ({f1}ᶜ : Set (Fin n))) ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
        hcond ⟨x0, hx0_ne_f1⟩ (hcs ▸ (hfl_s.1 ⟨x0, hx0_ne_f1⟩).mpr (Or.inr hx0R))
          ⟨⟨f0, hf0_ne_f1⟩, (hfl_f1_eq ⟨f0, hf0_ne_f1⟩).mpr hf0F2, hfl_s.2.2.1 _ hx0R _ hf0R⟩
      have hx0F2 : x0 ∈ F2 := (hfl_f1_eq ⟨x0, hx0_ne_f1⟩).mp hx0Fl
      have h1 := (mem_pClosedNbhd_overlap IG w2 x0).mp hx0w2
      have h2 := (mem_pF2 IG x0).mp hx0F2 w2 hw2V
      linarith
  exact ⟨hsep_ACB, hC_adj_w2, hw2A, hf1B, hC_na_F2, hdom_f1, hA2_iff, hC2_iff, hA2_del, hW2_char⟩

lemma case4b5b_A2_annot {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    {f1 g1 : Fin n}
    (hF1G_eq : pF1 IG = {f1})
    (hF1H_eq : pF1 IH = {g1})
    (hF2G_ne : (pF2 IG).Nonempty)
    (hF2H_ne : (pF2 IH).Nonempty)
    (htw2G : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t)
    (htw2H : ∃ s ∈ pVmax H, ∃ t ∈ pVmax H, pClosedNbhd H s ≠ pClosedNbhd H t)
    {w2G w2H : Fin n}
    (hw2GV : w2G ∈ pVmax G) (hw2G_max : ∀ s ∈ pVmax G, IG.r s ≤ IG.r w2G)
    (hw2HV : w2H ∈ pVmax H) (hw2H_max : ∀ s ∈ pVmax H, IH.r s ≤ IH.r w2H)
    (hnbdeg : ∀ d : ℕ, ((G.neighborFinset f1).filter (fun u => G.degree u = d)).card =
                       ((H.neighborFinset g1).filter (fun u => H.degree u = d)).card)
    (φ1 : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n))) :
    AnnotIso G H
      (Finset.univ.filter (fun v : Fin n => IG.l w2G ≤ IG.l v))
      (Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2G ∧ IG.l w2G ≤ IG.r v))
      (Finset.univ.filter (fun v : Fin n => IH.l w2H ≤ IH.l v))
      (Finset.univ.filter (fun v : Fin n => IH.l v < IH.l w2H ∧ IH.l w2H ≤ IH.r v)) := by
  have pG := case4b5b_right_cut_props hn IG hIG hconnG hF1G_eq hF2G_ne htw2G hw2GV hw2G_max
  have pH := case4b5b_right_cut_props hn IH hIH hconnH hF1H_eq hF2H_ne htw2H hw2HV hw2H_max
  have hw2G_ne : w2G ≠ f1 := fun h => Finset.disjoint_left.mp pG.1.2.2.1 pG.2.2.1 (h ▸ pG.2.2.2.1)
  have hw2H_ne : w2H ≠ g1 := fun h => Finset.disjoint_left.mp pH.1.2.2.1 pH.2.2.1 (h ▸ pH.2.2.2.1)
  -- Show φ1 ⟨w2G, hw2G_ne⟩ is a twin of w2H (same W2 class in H)!
  have hφw2_in : (φ1 ⟨w2G, hw2G_ne⟩).1 ∈ pVmax H ∧ IH.r (φ1 ⟨w2G, hw2G_ne⟩).1 = IH.r w2H := by
    rw [pH.2.2.2.2.2.2.2.2.2 (φ1 ⟨w2G, hw2G_ne⟩)]
    have hwG_char := (pG.2.2.2.2.2.2.2.2.2 ⟨w2G, hw2G_ne⟩).mp ⟨hw2GV, rfl⟩
    refine ⟨(mem_pVmax_iso φ1 _).mp hwG_char.1, fun y hyNot ⟨f, hfFl, heqv⟩ => ?_⟩
    have hxNot : φ1.symm y ∉ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w2G, hw2G_ne⟩ := fun h =>
      hyNot (by have := (mem_pClosedNbhd_iso φ1 ⟨w2G, hw2G_ne⟩ (φ1.symm y)).mp h; simpa using this)
    have hfFl' : φ1.symm f ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
      (mem_pFlankVerts_iso φ1 (φ1.symm f)).mpr (by simpa using hfFl)
    have heqv' : pSideEqv (G.induce ({f1}ᶜ : Set (Fin n))) {⟨w2G, hw2G_ne⟩} (φ1.symm y) (φ1.symm f) := by
      refine (pSideEqv_iso φ1 {⟨w2G, hw2G_ne⟩} (φ1.symm y) (φ1.symm f)).mpr ?_
      simpa using heqv
    have hxFl := hwG_char.2 (φ1.symm y) hxNot ⟨φ1.symm f, hfFl', heqv'⟩
    have := (mem_pFlankVerts_iso φ1 (φ1.symm y)).mp hxFl
    simpa using this
  have htw_w2H : pClosedNbhd H (φ1 ⟨w2G, hw2G_ne⟩).1 = pClosedNbhd H w2H :=
    (tidy_vmax_twin_endpoints IH hIH hφw2_in.1 hw2HV).1 hφw2_in.2
  have hnb_w2H_del : pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) (φ1 ⟨w2G, hw2G_ne⟩) =
      pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) ⟨w2H, hw2H_ne⟩ := by
    ext y
    have hiff : y.1 ∈ pClosedNbhd H (φ1 ⟨w2G, hw2G_ne⟩).1 ↔ y.1 ∈ pClosedNbhd H w2H := by rw [htw_w2H]
    simp only [mem_pClosedNbhd] at hiff ⊢
    constructor
    · rintro (heq | ha)
      · rcases hiff.mp (Or.inl (congrArg Subtype.val heq)) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
      · rcases hiff.mp (Or.inr ha) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
    · rintro (heq | ha)
      · rcases hiff.mpr (Or.inl (congrArg Subtype.val heq)) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
      · rcases hiff.mpr (Or.inr ha) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
  have hφA : ∀ x : ({f1}ᶜ : Set (Fin n)),
      x.1 ∈ Finset.univ.filter (fun v : Fin n => IG.l w2G ≤ IG.l v) ↔
      (φ1 x).1 ∈ Finset.univ.filter (fun v : Fin n => IH.l w2H ≤ IH.l v) := by
    intro x
    rw [pG.2.2.2.2.2.2.2.2.1 x.1 x.2, pH.2.2.2.2.2.2.2.2.1 (φ1 x).1 (φ1 x).2]
    constructor
    · intro hx y hy
      have hy' : φ1.symm y ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) x :=
        (mem_pClosedNbhd_iso φ1 x (φ1.symm y)).mpr (by simpa [Subtype.coe_eta] using hy)
      rcases hx (φ1.symm y) hy' with h1 | h2
      · left
        have h1' := (mem_pClosedNbhd_iso φ1 ⟨w2G, hw2G_ne⟩ (φ1.symm y)).mp h1
        rw [φ1.apply_symm_apply] at h1'
        rwa [← hnb_w2H_del]
      · right
        have h2' := (mem_pFlankVerts_iso φ1 (φ1.symm y)).mp h2
        simpa using h2'
    · intro hy z hz
      have hz' : φ1 z ∈ pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) (φ1 x) :=
        (mem_pClosedNbhd_iso φ1 x z).mp hz
      rcases hy (φ1 z) (by simpa [Subtype.coe_eta] using hz') with h1 | h2
      · left
        rw [← hnb_w2H_del] at h1
        exact (mem_pClosedNbhd_iso φ1 ⟨w2G, hw2G_ne⟩ z).mpr h1
      · right
        exact (mem_pFlankVerts_iso φ1 z).mpr h2
  have hφC : ∀ x : ({f1}ᶜ : Set (Fin n)),
      x.1 ∈ Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2G ∧ IG.l w2G ≤ IG.r v) ↔
      (φ1 x).1 ∈ Finset.univ.filter (fun v : Fin n => IH.l v < IH.l w2H ∧ IH.l w2H ≤ IH.r v) := by
    intro x
    rw [pG.2.2.2.2.2.2.2.1 x.1, pH.2.2.2.2.2.2.2.1 (φ1 x).1, hφA x]
    have hnb : x.1 ∈ pClosedNbhd G w2G ↔ (φ1 x).1 ∈ pClosedNbhd H w2H := by
      have h1 : x.1 ∈ pClosedNbhd G w2G ↔ x ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w2G, hw2G_ne⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      have h2 : (φ1 x).1 ∈ pClosedNbhd H w2H ↔ φ1 x ∈ pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) ⟨w2H, hw2H_ne⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      rw [h1, h2, ← hnb_w2H_del]
      exact mem_pClosedNbhd_iso φ1 ⟨w2G, hw2G_ne⟩ x
    rw [hnb]
  exact distant_vertex_lemma pG.1 pH.1
    (fun c hc => ⟨w2G, pG.2.2.1, pG.2.1 c hc⟩)
    (fun c hc => ⟨w2H, pH.2.2.1, pH.2.1 c hc⟩)
    pG.2.2.2.1 pH.2.2.2.1 pG.2.2.2.2.2.1 pH.2.2.2.2.2.1 hnbdeg φ1 hφA hφC

/- Unified helper: in G - f2 (where F2 = {f2} or F2 = {f2, f2'} and f2' is deleted),
   characterize W2(G), A2(G) \ {f2'}, C2(G), B2(G) purely combinatorially! -/
lemma case5b_left_side_props {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    {f1 f2 : Fin n}
    (hF1_eq : pF1 IG = {f1})
    (hF2_eq : pF2 IG = {f2})
    (htw2 : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t)
    {w2 : Fin n} (hw2V : w2 ∈ pVmax G) (hw2_max : ∀ s ∈ pVmax G, IG.r s ≤ IG.r w2) :
    let A2 := Finset.univ.filter (fun v : Fin n => IG.l w2 ≤ IG.l v)
    let C2 := Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2 ∧ IG.l w2 ≤ IG.r v)
    let B2 := Finset.univ.filter (fun v : Fin n => IG.r v < IG.l w2)
    have hf2_gt : IG.r w2 < IG.l f2 := (mem_pF2 IG f2).mp (hF2_eq.symm ▸ Finset.mem_singleton_self f2) w2 hw2V
    have hw2_ne_f2 : w2 ≠ f2 := fun h => by subst h; linarith [IG.hlr w2]
    (∀ s : ({f2}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.r s.1 = IG.r w2) ↔
      (s ∈ pVmax (G.induce ({f2}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f2}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) s →
         ∀ f ∈ pFlankVerts (G.induce ({f2}ᶜ : Set (Fin n))),
           pSideEqv (G.induce ({f2}ᶜ : Set (Fin n))) {s} x f)) ∧
    (∀ v : Fin n, ∀ hvf2 : v ≠ f2,
      v ∈ A2 ↔ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨v, hvf2⟩ ⊆
               pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨w2, hw2_ne_f2⟩) ∧
    (∀ v : Fin n, v ∈ C2 → v ≠ f2 ∧ ¬ G.Adj f2 v) ∧
    (∀ v : Fin n, v ∈ B2 → v ≠ f2) := by
  intro A2 C2 B2 hf2_gt hw2_ne_f2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hf1_mem : f1 ∈ pF1 IG := by
    rw [hF1_eq]; exact Finset.mem_singleton_self f1
  have hf2_mem : f2 ∈ pF2 IG := by
    rw [hF2_eq]; exact Finset.mem_singleton_self f2
  have hf2E : f2 ∈ pE G := by
    obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IG hIG hconn ⟨f2, hf2_mem⟩
    rw [hF2_eq, Finset.mem_singleton] at hv2; subst hv2; exact hvE
  have hf2F : f2 ∈ pFlankVerts G := pE_subset_flanks G hf2E
  have hiii := lem_connected_vmaxdeg_iii (by omega) f2 hf2F
  have hfv := flanks_of_card_in_pE (by omega) IG hIG hconn hf2E
  have hconn_f2 : (G.induce ({f2}ᶜ : Set (Fin n))).Connected := (Finset.mem_filter.mp hf2E).2.1
  have pG := case4b5b_right_cut_props hn IG hIG hconn hF1_eq ⟨f2, hf2_mem⟩ htw2 hw2V hw2_max
  have hfl_f2_eq : ∀ x : ({f2}ᶜ : Set (Fin n)),
      x ∈ pFlankVerts (G.induce ({f2}ᶜ : Set (Fin n))) ↔ x.1 = f1 := by
    intro x
    rw [hfv.1, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | h2)
      · rwa [hF1_eq, Finset.mem_singleton] at h1
      · rw [hF2_eq, Finset.mem_singleton] at h2; exact (x.2 h2).elim
    · intro h1; left; rw [h1]; exact hf1_mem
  have hf1_ne_f2 : f1 ≠ f2 := fun h => by
    subst h; have := (mem_pF1 IG f1).mp hf1_mem w2 hw2V; linarith [IG.hlr f1, IG.hlr w2]
  have hW2_char : ∀ s : ({f2}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.r s.1 = IG.r w2) ↔
      (s ∈ pVmax (G.induce ({f2}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f2}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) s →
         ∀ f ∈ pFlankVerts (G.induce ({f2}ᶜ : Set (Fin n))),
           pSideEqv (G.induce ({f2}ᶜ : Set (Fin n))) {s} x f) := by
    intro s
    have hSconn : ((G.induce ({f2}ᶜ : Set (Fin n))).induce (({s} : Finset ({f2}ᶜ : Set (Fin n))) : Set _)).Connected :=
      { preconnected := fun x y => by
          have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
          subst this; exact SimpleGraph.Reachable.refl _,
        nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
    have hfl_s := lem_flanks_sideEqv (IG.induce ({f2}ᶜ : Set (Fin n))) hconn_f2 (Finset.singleton_nonempty s) hSconn
    have hcs : pClosedNbhdSet (G.induce ({f2}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) s := by
      simp [pClosedNbhdSet]
    constructor
    · rintro ⟨hsV, hsr⟩
      have hsV' : s ∈ pVmax (G.induce ({f2}ᶜ : Set (Fin n))) := (hiii.2.1 s).mpr hsV
      refine ⟨hsV', fun x hxNot f hfFl => ?_⟩
      have hf_eq : f.1 = f1 := (hfl_f2_eq f).mp hfFl
      have hfL : f ∈ Finset.univ.filter (fun u : ({f2}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2}ᶜ : Set (Fin n))).r u < (IG.induce ({f2}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        change IG.r f.1 < IG.l s.1; rw [hf_eq]; exact (mem_pF1 IG f1).mp hf1_mem s.1 hsV
      rcases (hfl_s.1 x).mp (hcs.symm ▸ hxNot) with hxL | hxR
      · exact hfl_s.2.1 x hxL f hfL
      · exfalso
        have hxs : IG.r s.1 < IG.l x.1 := (Finset.mem_filter.mp hxR).2 s (Finset.mem_singleton_self s)
        have hxF2 : x.1 ∈ pF2 IG :=
          (mem_pF2 IG x.1).mpr (fun t ht => lt_of_le_of_lt (hw2_max t ht) (hsr ▸ hxs))
        rw [hF2_eq, Finset.mem_singleton] at hxF2
        exact x.2 hxF2
    · rintro ⟨hsV', hcond⟩
      have hsV : s.1 ∈ pVmax G := (hiii.2.1 s).mp hsV'
      refine ⟨hsV, ?_⟩
      by_contra hne
      have hsr : IG.r s.1 < IG.r w2 := lt_of_le_of_ne (hw2_max s.1 hsV) hne
      have hnt : pClosedNbhd G s.1 ≠ pClosedNbhd G w2 := fun heq =>
        hne ((tidy_vmax_twin_endpoints IG hIG hsV hw2V).2.2 heq).2
      have hcard_eq : (pClosedNbhd G s.1).card = (pClosedNbhd G w2).card := by
        have h1 : s.1 ∉ G.neighborFinset s.1 := by simp [SimpleGraph.mem_neighborFinset]
        have h2 : w2 ∉ G.neighborFinset w2 := by simp [SimpleGraph.mem_neighborFinset]
        simp only [pClosedNbhd, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hsV).2, (Finset.mem_filter.mp hw2V).2]
      have hnot_sub : ¬ pClosedNbhd G w2 ⊆ pClosedNbhd G s.1 := fun h =>
        hnt (Finset.eq_of_subset_of_card_le h (le_of_eq hcard_eq)).symm
      obtain ⟨x0, hx0w2, hx0s⟩ := Finset.not_subset.mp hnot_sub
      have hx0_ne_f2 : x0 ≠ f2 := by
        intro h; subst h; have := (mem_pClosedNbhd_overlap IG w2 x0).mp hx0w2; linarith
      have hsl : IG.l s.1 < IG.l w2 := by
        by_contra hge; push Not at hge
        have hsub : pClosedNbhd G s.1 ⊆ pClosedNbhd G w2 := by
          intro t ht; rw [mem_pClosedNbhd_overlap IG] at ht ⊢; exact ⟨by linarith, by linarith⟩
        exact hnt (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      have hx0_gt : IG.r s.1 < IG.l x0 := by
        have h1 := (mem_pClosedNbhd_overlap IG w2 x0).mp hx0w2
        rw [mem_pClosedNbhd_overlap IG s.1 x0] at hx0s; push Not at hx0s
        exact hx0s (by linarith)
      have hx0R : (⟨x0, hx0_ne_f2⟩ : ({f2}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f2}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2}ᶜ : Set (Fin n))).r t < (IG.induce ({f2}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]; exact hx0_gt
      have hf1L : (⟨f1, hf1_ne_f2⟩ : ({f2}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun u : ({f2}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2}ᶜ : Set (Fin n))).r u < (IG.induce ({f2}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF1 IG f1).mp hf1_mem s.1 hsV
      have heqv := hcond ⟨x0, hx0_ne_f2⟩ (hcs ▸ (hfl_s.1 ⟨x0, hx0_ne_f2⟩).mpr (Or.inr hx0R))
        ⟨f1, hf1_ne_f2⟩ ((hfl_f2_eq ⟨f1, hf1_ne_f2⟩).mpr rfl)
      have hds_ge : pMaxDeg (G.induce ({f2}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({f2}ᶜ : Set (Fin n))).degree s := by
        exact le_trans (Nat.sub_le _ _) (le_of_eq (Finset.mem_filter.mp hsV').2.symm)
      exact hfl_s.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ ⟨f1, hf1_ne_f2⟩ hf1L ⟨x0, hx0_ne_f2⟩ hx0R heqv.symm
  have hA2_del : ∀ v : Fin n, ∀ hvf2 : v ≠ f2,
      v ∈ A2 ↔ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨v, hvf2⟩ ⊆
               pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨w2, hw2_ne_f2⟩ := by
    intro v hvf2; constructor
    · intro hvA x hx
      have hxG : x.1 ∈ pClosedNbhd G v := by
        rw [mem_pClosedNbhd] at hx ⊢
        rcases hx with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr ha
      rcases Finset.mem_union.mp (pG.2.2.2.2.2.2.1 v |>.mp hvA hxG) with h1 | h2
      · rw [mem_pClosedNbhd] at h1 ⊢
        rcases h1 with heq | ha
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ha
      · rw [hF2_eq, Finset.mem_singleton] at h2; exact (x.2 h2).elim
    · intro hsub
      by_contra hvNot
      have hv_in : (⟨v, hvf2⟩ : ({f2}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨w2, hw2_ne_f2⟩ :=
        hsub ((mem_pClosedNbhd _ _ _).mpr (Or.inl rfl))
      have hvW2 : v ∈ pClosedNbhd G w2 := by
        rw [mem_pClosedNbhd] at hv_in ⊢
        rcases hv_in with heq | ha
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr ha
      have hvC2 : v ∈ C2 := (pG.2.2.2.2.2.2.2.1 v).mpr ⟨hvW2, hvNot⟩
      have hna_f2 : ¬ G.Adj v f2 := pG.2.2.2.2.1 v hvC2 f2 hf2_mem
      have hsubG : pClosedNbhd G v ⊆ pClosedNbhd G w2 := by
        intro x hx
        by_cases hxf : x = f2
        · subst hxf
          rw [mem_pClosedNbhd] at hx
          rcases hx with heq | ha
          · exact (hvf2 heq.symm).elim
          · exact (hna_f2 ha).elim
        · have hx_in : (⟨x, hxf⟩ : ({f2}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨v, hvf2⟩ := by
            rw [mem_pClosedNbhd] at hx ⊢
            rcases hx with rfl | ha
            · exact Or.inl (Subtype.ext rfl)
            · exact Or.inr ha
          have hxW2 := hsub hx_in
          rw [mem_pClosedNbhd] at hxW2 ⊢
          rcases hxW2 with heq | ha
          · exact Or.inl (congrArg Subtype.val heq)
          · exact Or.inr ha
      have htidy := (hIG v {w2} (Finset.singleton_nonempty w2) (by simpa [pClosedNbhdSet] using hsubG)).1
      simp only [Finset.mem_singleton, exists_eq_left] at htidy
      exact hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htidy⟩)
  have hC2_na : ∀ v : Fin n, v ∈ C2 → v ≠ f2 ∧ ¬ G.Adj f2 v := fun v hv =>
    ⟨fun h => by subst h; have := (Finset.mem_filter.mp hv).2; linarith [IG.hlr w2],
     fun h => pG.2.2.2.2.1 v hv f2 hf2_mem h.symm⟩
  have hB2_ne : ∀ v : Fin n, v ∈ B2 → v ≠ f2 := fun v hv h => by
    subst h; have := (Finset.mem_filter.mp hv).2; linarith [IG.hlr w2, IG.hlr v]
  exact ⟨hW2_char, hA2_del, hC2_na, hB2_ne⟩

/- Case 5b: |F1|=|F2|=1, >= 2 twin classes of pVmax! -/
lemma reconst_case_5b {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    {f1 f2 g1 g2 : Fin n}
    (hF1G_eq : pF1 IG = {f1})
    (hF2G_eq : pF2 IG = {f2})
    (hF1H_eq : pF1 IH = {g1})
    (hF2H_eq : pF2 IH = {g2})
    (htw2G : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t)
    (htw2H : ∃ s ∈ pVmax H, ∃ t ∈ pVmax H, pClosedNbhd H s ≠ pClosedNbhd H t)
    (σ : Fin n ≃ Fin n) (hσ1 : σ f1 = g1) (hσ2 : σ f2 = g2)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    Nonempty (G ≃g H) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  obtain ⟨w2G, hw2GV, hw2G_max⟩ := Finset.exists_max_image (pVmax G) IG.r (pVmax_nonempty G)
  obtain ⟨w2H, hw2HV, hw2H_max⟩ := Finset.exists_max_image (pVmax H) IH.r (pVmax_nonempty H)
  have hF2G_ne : (pF2 IG).Nonempty :=
    ⟨f2, hF2G_eq.symm ▸ Finset.mem_singleton_self f2⟩
  have hF2H_ne : (pF2 IH).Nonempty :=
    ⟨g2, hF2H_eq.symm ▸ Finset.mem_singleton_self g2⟩
  rcases cards f1 with ⟨φ1'⟩
  let φ1 : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)) := hσ1 ▸ φ1'
  have hnb1 : ∀ d : ℕ, ((G.neighborFinset f1).filter (fun u => G.degree u = d)).card =
                       ((H.neighborFinset g1).filter (fun u => H.degree u = d)).card := by
    rw [← hσ1]; exact hnbdeg f1
  have hAnnA2 := case4b5b_A2_annot hn IG hIG IH hIH hconnG hconnH
    hF1G_eq hF1H_eq hF2G_ne hF2H_ne htw2G htw2H hw2GV hw2G_max hw2HV hw2H_max hnb1 φ1
  -- Build AnnotIso on B2 ∪ C2 directly from φ2 : G - f2 ≃g H - g2!
  rcases cards f2 with ⟨φ2'⟩
  let φ2 : G.induce ({f2}ᶜ : Set (Fin n)) ≃g H.induce ({g2}ᶜ : Set (Fin n)) := hσ2 ▸ φ2'
  have pG := case4b5b_right_cut_props hn IG hIG hconnG hF1G_eq hF2G_ne htw2G hw2GV hw2G_max
  have pH := case4b5b_right_cut_props hn IH hIH hconnH hF1H_eq hF2H_ne htw2H hw2HV hw2H_max
  have qG := case5b_left_side_props hn IG hIG hconnG hF1G_eq hF2G_eq htw2G hw2GV hw2G_max
  have qH := case5b_left_side_props hn IH hIH hconnH hF1H_eq hF2H_eq htw2H hw2HV hw2H_max
  have hw2G_ne : w2G ≠ f2 := fun h => by
    have := (mem_pF2 IG f2).mp (hF2G_eq.symm ▸ Finset.mem_singleton_self f2) w2G hw2GV
    subst h; linarith [IG.hlr w2G]
  have hw2H_ne : w2H ≠ g2 := fun h => by
    have := (mem_pF2 IH g2).mp (hF2H_eq.symm ▸ Finset.mem_singleton_self g2) w2H hw2HV
    subst h; linarith [IH.hlr w2H]
  have hφ2_w2 : (φ2 ⟨w2G, hw2G_ne⟩).1 ∈ pVmax H ∧ IH.r (φ2 ⟨w2G, hw2G_ne⟩).1 = IH.r w2H := by
    rw [qH.1 (φ2 ⟨w2G, hw2G_ne⟩)]
    have hwG := (qG.1 ⟨w2G, hw2G_ne⟩).mp ⟨hw2GV, rfl⟩
    refine ⟨(mem_pVmax_iso φ2 _).mp hwG.1, fun y hyNot f hfFl => ?_⟩
    have hxNot : φ2.symm y ∉ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨w2G, hw2G_ne⟩ := fun h =>
      hyNot (by have := (mem_pClosedNbhd_iso φ2 ⟨w2G, hw2G_ne⟩ (φ2.symm y)).mp h; simpa using this)
    have hfFl' : φ2.symm f ∈ pFlankVerts (G.induce ({f2}ᶜ : Set (Fin n))) :=
      (mem_pFlankVerts_iso φ2 (φ2.symm f)).mpr (by simpa using hfFl)
    have heqv := hwG.2 (φ2.symm y) hxNot (φ2.symm f) hfFl'
    have := (pSideEqv_iso φ2 {⟨w2G, hw2G_ne⟩} (φ2.symm y) (φ2.symm f)).mp heqv
    simpa using this
  have htw_w2H : pClosedNbhd H (φ2 ⟨w2G, hw2G_ne⟩).1 = pClosedNbhd H w2H :=
    (tidy_vmax_twin_endpoints IH hIH hφ2_w2.1 hw2HV).1 hφ2_w2.2
  have hnb_w2H_del : pClosedNbhd (H.induce ({g2}ᶜ : Set (Fin n))) (φ2 ⟨w2G, hw2G_ne⟩) =
      pClosedNbhd (H.induce ({g2}ᶜ : Set (Fin n))) ⟨w2H, hw2H_ne⟩ := by
    ext y
    have hiff : y.1 ∈ pClosedNbhd H (φ2 ⟨w2G, hw2G_ne⟩).1 ↔ y.1 ∈ pClosedNbhd H w2H := by rw [htw_w2H]
    simp only [mem_pClosedNbhd] at hiff ⊢
    constructor
    · rintro (heq | ha)
      · rcases hiff.mp (Or.inl (congrArg Subtype.val heq)) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
      · rcases hiff.mp (Or.inr ha) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
    · rintro (heq | ha)
      · rcases hiff.mpr (Or.inl (congrArg Subtype.val heq)) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
      · rcases hiff.mpr (Or.inr ha) with h1 | h1
        · exact Or.inl (Subtype.ext h1)
        · exact Or.inr h1
  let A2G := Finset.univ.filter (fun v : Fin n => IG.l w2G ≤ IG.l v)
  let C2G := Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2G ∧ IG.l w2G ≤ IG.r v)
  let B2G := Finset.univ.filter (fun v : Fin n => IG.r v < IG.l w2G)
  let A2H := Finset.univ.filter (fun v : Fin n => IH.l w2H ≤ IH.l v)
  let C2H := Finset.univ.filter (fun v : Fin n => IH.l v < IH.l w2H ∧ IH.l w2H ≤ IH.r v)
  let B2H := Finset.univ.filter (fun v : Fin n => IH.r v < IH.l w2H)
  have hφ2A : ∀ x : ({f2}ᶜ : Set (Fin n)), x.1 ∈ A2G ↔ (φ2 x).1 ∈ A2H := by
    intro x
    rw [qG.2.1 x.1 x.2, qH.2.1 (φ2 x).1 (φ2 x).2]
    constructor
    · intro hsub y hy
      have hy' := (mem_pClosedNbhd_iso φ2 x (φ2.symm y)).mpr (by simpa [Subtype.coe_eta] using hy)
      have h1 := (mem_pClosedNbhd_iso φ2 ⟨w2G, hw2G_ne⟩ (φ2.symm y)).mp (hsub hy')
      rw [φ2.apply_symm_apply] at h1
      rwa [← hnb_w2H_del]
    · intro hsub z hz
      have hz' := (mem_pClosedNbhd_iso φ2 x z).mp hz
      have h1 := hsub (by simpa [Subtype.coe_eta] using hz')
      rw [← hnb_w2H_del] at h1
      exact (mem_pClosedNbhd_iso φ2 ⟨w2G, hw2G_ne⟩ z).mpr h1
  have hφ2C : ∀ x : ({f2}ᶜ : Set (Fin n)), x.1 ∈ C2G ↔ (φ2 x).1 ∈ C2H := by
    intro x
    rw [pG.2.2.2.2.2.2.2.1 x.1, pH.2.2.2.2.2.2.2.1 (φ2 x).1, hφ2A x]
    have hnb : x.1 ∈ pClosedNbhd G w2G ↔ (φ2 x).1 ∈ pClosedNbhd H w2H := by
      have h1 : x.1 ∈ pClosedNbhd G w2G ↔ x ∈ pClosedNbhd (G.induce ({f2}ᶜ : Set (Fin n))) ⟨w2G, hw2G_ne⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      have h2 : (φ2 x).1 ∈ pClosedNbhd H w2H ↔ φ2 x ∈ pClosedNbhd (H.induce ({g2}ᶜ : Set (Fin n))) ⟨w2H, hw2H_ne⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      rw [h1, h2, ← hnb_w2H_del]
      exact mem_pClosedNbhd_iso φ2 ⟨w2G, hw2G_ne⟩ x
    rw [hnb]
  have hφ2B : ∀ x : ({f2}ᶜ : Set (Fin n)), x.1 ∈ B2G ↔ (φ2 x).1 ∈ B2H := by
    intro x
    have h1 := pG.1.2.2.2.1.symm ▸ Finset.mem_univ x.1
    have h2 := pH.1.2.2.2.1.symm ▸ Finset.mem_univ (φ2 x).1
    simp only [Finset.mem_union] at h1 h2
    have hA := hφ2A x; have hC := hφ2C x
    constructor
    · intro hxB
      have hna : x.1 ∉ A2G := fun h => Finset.disjoint_left.mp pG.1.2.2.1 h hxB
      have hnc : x.1 ∉ C2G := fun h => Finset.disjoint_left.mp pG.1.2.1 h hxB
      rcases h2 with (h | h) | h
      · exact (hna (hA.mpr h)).elim
      · exact (hnc (hC.mpr h)).elim
      · exact h
    · intro hyB
      have hna : (φ2 x).1 ∉ A2H := fun h => Finset.disjoint_left.mp pH.1.2.2.1 h hyB
      have hnc : (φ2 x).1 ∉ C2H := fun h => Finset.disjoint_left.mp pH.1.2.1 h hyB
      rcases h1 with (h | h) | h
      · exact (hna (hA.mp h)).elim
      · exact (hnc (hC.mp h)).elim
      · exact h
  have hnot_f2 : ∀ x, x ∈ B2G ∪ C2G → x ≠ f2 := fun x hx => by
    rcases Finset.mem_union.mp hx with hB | hC
    · exact qG.2.2.2 x hB
    · exact (qG.2.2.1 x hC).1
  have hnot_g2 : ∀ y, y ∈ B2H ∪ C2H → y ≠ g2 := fun y hy => by
    rcases Finset.mem_union.mp hy with hB | hC
    · exact qH.2.2.2 y hB
    · exact (qH.2.2.1 y hC).1
  let eB : {x : Fin n // x ∈ B2G ∪ C2G} ≃ {y : Fin n // y ∈ B2H ∪ C2H} :=
    { toFun := fun x => ⟨(φ2 ⟨x.1, hnot_f2 x.1 x.2⟩).1, by
        rcases Finset.mem_union.mp x.2 with hB | hC
        · exact Finset.mem_union_left _ ((hφ2B ⟨x.1, _⟩).mp hB)
        · exact Finset.mem_union_right _ ((hφ2C ⟨x.1, _⟩).mp hC)⟩
      invFun := fun y => ⟨(φ2.symm ⟨y.1, hnot_g2 y.1 y.2⟩).1, by
        rcases Finset.mem_union.mp y.2 with hB | hC
        · exact Finset.mem_union_left _ ((hφ2B (φ2.symm ⟨y.1, _⟩)).mpr (by simp [hB]))
        · exact Finset.mem_union_right _ ((hφ2C (φ2.symm ⟨y.1, _⟩)).mpr (by simp [hC]))⟩
      left_inv := fun x => Subtype.ext (by
        change (φ2.symm (φ2 ⟨x.1, hnot_f2 x.1 x.2⟩)).1 = x.1
        rw [φ2.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        change (φ2 (φ2.symm ⟨y.1, hnot_g2 y.1 y.2⟩)).1 = y.1
        rw [φ2.apply_symm_apply]) }
  have hAnnB2 : AnnotIso G H B2G C2G B2H C2H := by
    refine ⟨eB, ?_, ?_, ?_⟩
    · intro x y; exact (φ2.map_rel_iff (a := ⟨x.1, hnot_f2 x.1 x.2⟩) (b := ⟨y.1, hnot_f2 y.1 y.2⟩)).symm
    · intro x; exact hφ2C ⟨x.1, hnot_f2 x.1 x.2⟩
    · intro x hxC
      have hdG := degree_induce_compl G f2 ⟨x.1, hnot_f2 x.1 x.2⟩
      have hdH := degree_induce_compl H g2 (φ2 ⟨x.1, hnot_f2 x.1 x.2⟩)
      dsimp only at hdG hdH
      have hnaG := (qG.2.2.1 x.1 hxC).2
      have hnaH := (qH.2.2.1 (φ2 ⟨x.1, hnot_f2 x.1 x.2⟩).1 ((hφ2C ⟨x.1, hnot_f2 x.1 x.2⟩).mp hxC)).2
      rw [if_neg hnaG] at hdG
      rw [if_neg hnaH] at hdH
      have hdeq := φ2.degree_eq ⟨x.1, hnot_f2 x.1 x.2⟩
      change G.degree x.1 = H.degree (φ2 ⟨x.1, hnot_f2 x.1 x.2⟩).1
      omega
  exact reconst_by_sep pG.1 pH.1 hAnnA2 hAnnB2

/- Case 4 universal shortcut: if φ : G - f2' ≃g H - g2' maps f2 ↦ g2, then G ≃g H! -/
lemma reconst_case4_of_aligned_card {n : ℕ} (_hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (IH : PIntervalRep H)
    {f2 f2' g2 g2' : Fin n} (hfne : f2 ≠ f2') (hgne : g2 ≠ g2')
    (hF2G_eq : pF2 IG = {f2, f2'})
    (hF2H_eq : pF2 IH = {g2, g2'})
    (hsubG : ∀ u : Fin n, u ≠ f2 → G.Adj f2' u → G.Adj f2 u)
    (hsubH : ∀ w : Fin n, w ≠ g2 → H.Adj g2' w → H.Adj g2 w)
    (hadj2 : G.Adj f2 f2' ↔ H.Adj g2 g2')
    (hdeg2 : G.degree f2 = H.degree g2)
    (hnbdeg : ∀ d : ℕ, ((G.neighborFinset f2').filter (fun u => G.degree u = d)).card =
                       ((H.neighborFinset g2').filter (fun w => H.degree w = d)).card)
    (φ : G.induce ({f2'}ᶜ : Set (Fin n)) ≃g H.induce ({g2'}ᶜ : Set (Fin n)))
    (hφf2 : (φ ⟨f2, hfne⟩).1 = g2) :
    Nonempty (G ≃g H) := by
  -- In H - g2', any two neighbors of g2 with equal (H - g2')-degree are TRUE TWINS in H - g2'!
  have htwH : ∀ x y : ({g2'}ᶜ : Set (Fin n)), H.Adj g2 x.1 → H.Adj g2 y.1 →
      (H.induce ({g2'}ᶜ : Set (Fin n))).degree x = (H.induce ({g2'}ᶜ : Set (Fin n))).degree y →
      pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) x = pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) y := by
    intro x y hxg2 hyg2 hdeq
    have hnb_char : ∀ z : ({g2'}ᶜ : Set (Fin n)), H.Adj g2 z.1 →
        ∀ t : ({g2'}ᶜ : Set (Fin n)), t ∈ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) z ↔ IH.l z.1 ≤ IH.r t.1 := by
      intro z hzg2 t
      have h1 : t ∈ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) z ↔ t.1 ∈ pClosedNbhd H z.1 := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      rw [h1, mem_pClosedNbhd_overlap IH z.1 t.1]
      have hzg2' := (IH.hadj g2 z.1).mp hzg2
      have hlt_rz : IH.l t.1 ≤ IH.r z.1 := by
        by_cases htg2 : t.1 = g2
        · rw [htg2]; exact hzg2'.2.1
        · have ht_not_F2 : t.1 ∉ pF2 IH := by
            rw [hF2H_eq, Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨htg2, t.2⟩
          rw [mem_pF2] at ht_not_F2; push Not at ht_not_F2
          obtain ⟨s, hsV, hst⟩ := ht_not_F2
          have hg2s := (mem_pF2 IH g2).mp (hF2H_eq.symm ▸ Finset.mem_insert_self g2 {g2'}) s hsV
          linarith [hzg2'.2.1]
      exact ⟨And.left, fun h => ⟨h, hlt_rz⟩⟩
    have hcard_eq : (pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) x).card =
        (pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) y).card := by
      have hnx : x ∉ (H.induce ({g2'}ᶜ : Set (Fin n))).neighborFinset x := by simp [SimpleGraph.mem_neighborFinset]
      have hny : y ∉ (H.induce ({g2'}ᶜ : Set (Fin n))).neighborFinset y := by simp [SimpleGraph.mem_neighborFinset]
      have hx_eq : pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) x = insert x ((H.induce ({g2'}ᶜ : Set (Fin n))).neighborFinset x) := by
        ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      have hy_eq : pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) y = insert y ((H.induce ({g2'}ᶜ : Set (Fin n))).neighborFinset y) := by
        ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      rw [hx_eq, hy_eq, Finset.card_insert_of_notMem hnx, Finset.card_insert_of_notMem hny,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hdeq]
    rcases le_total (IH.l x.1) (IH.l y.1) with hxy | hxy
    · have hsub : pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) y ⊆ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) x := by
        intro t ht; rw [hnb_char x hxg2 t]; rw [hnb_char y hyg2 t] at ht; linarith
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)).symm
    · have hsub : pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) x ⊆ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) y := by
        intro t ht; rw [hnb_char y hyg2 t]; rw [hnb_char x hxg2 t] at ht; linarith
      exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  -- For each d, |{w ∈ N_{H-g2'}(g2) : deg_{H-g2'}(w) = d ∧ G.Adj f2' (φ⁻¹ w)}| =
  --             |{w ∈ N_{H-g2'}(g2) : deg_{H-g2'}(w) = d ∧ H.Adj g2' w}|!
  let NH := (H.induce ({g2'}ᶜ : Set (Fin n))).neighborFinset ⟨g2, hgne⟩
  have hcount_d : ∀ d : ℕ,
      (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ G.Adj f2' (φ.symm w).1)).card =
      (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ H.Adj g2' w.1)).card := by
    intro d
    have hL : (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ G.Adj f2' (φ.symm w).1)).card =
        ((G.neighborFinset f2').filter (fun u => u ≠ f2 ∧ G.degree u = d + 1)).card := by
      refine Finset.card_bij (fun w _ => (φ.symm w).1) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwN, hdw, hadj⟩ := Finset.mem_filter.mp hw
        have hne : (φ.symm w).1 ≠ f2 := fun h => by
          have : φ.symm w = ⟨f2, hfne⟩ := Subtype.ext h
          have : w = ⟨g2, hgne⟩ := by rw [← φ.apply_symm_apply w, this]; exact Subtype.ext hφf2
          rw [this] at hwN; exact (SimpleGraph.notMem_neighborFinset_self _ _) hwN
        have hdeg_u := degree_induce_compl G f2' (φ.symm w)
        rw [if_pos hadj] at hdeg_u
        have hdeq := φ.degree_eq (φ.symm w); rw [φ.apply_symm_apply] at hdeq
        have hpos : 1 ≤ G.degree (φ.symm w).1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨f2', (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hne, by omega⟩
      · intro w1 _ w2 _ h; exact φ.symm.injective (Subtype.ext h)
      · intro u hu
        obtain ⟨huN, hunef2, hdu⟩ := Finset.mem_filter.mp hu
        have hadj : G.Adj f2' u := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
        have hunef2' : u ≠ f2' := (G.ne_of_adj hadj).symm
        let w := φ ⟨u, hunef2'⟩
        have hwN : w ∈ NH := by
          rw [SimpleGraph.mem_neighborFinset]
          have h1 : G.Adj f2 u := hsubG u hunef2 hadj
          have h2 := φ.map_rel_iff (a := ⟨f2, hfne⟩) (b := ⟨u, hunef2'⟩) |>.mpr h1
          have h3 : φ ⟨f2, hfne⟩ = ⟨g2, hgne⟩ := Subtype.ext hφf2
          rwa [h3] at h2
        have hdw : (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d := by
          have hdeq : (G.induce ({f2'}ᶜ : Set (Fin n))).degree ⟨u, hunef2'⟩ = (H.induce ({g2'}ᶜ : Set (Fin n))).degree w :=
            (φ.degree_eq ⟨u, hunef2'⟩).symm
          rw [← hdeq, degree_induce_compl]; dsimp only; rw [if_pos hadj]; omega
        exact ⟨w, Finset.mem_filter.mpr ⟨hwN, hdw, by simpa [w] using hadj⟩, by simp [w]⟩
    have hR : (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ H.Adj g2' w.1)).card =
        ((H.neighborFinset g2').filter (fun w => w ≠ g2 ∧ H.degree w = d + 1)).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwN, hdw, hadj⟩ := Finset.mem_filter.mp hw
        have hne : w.1 ≠ g2 := fun h => by
          have : w = ⟨g2, hgne⟩ := Subtype.ext h
          rw [this] at hwN; exact (SimpleGraph.notMem_neighborFinset_self _ _) hwN
        have hdeg_w := degree_induce_compl H g2' w
        rw [if_pos hadj] at hdeg_w
        have hpos : 1 ≤ H.degree w.1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨g2', (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm⟩
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hne, by omega⟩
      · intro w1 _ w2 _ h; exact Subtype.ext h
      · intro u hu
        obtain ⟨huN, huneg2, hdu⟩ := Finset.mem_filter.mp hu
        have hadj : H.Adj g2' u := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
        have huneg2' : u ≠ g2' := (H.ne_of_adj hadj).symm
        have hwN : (⟨u, huneg2'⟩ : ({g2'}ᶜ : Set (Fin n))) ∈ NH :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH u huneg2 hadj)
        have hdw : (H.induce ({g2'}ᶜ : Set (Fin n))).degree ⟨u, huneg2'⟩ = d := by
          have hdel := degree_induce_compl H g2' ⟨u, huneg2'⟩
          dsimp only at hdel; rw [if_pos hadj] at hdel; omega
        exact ⟨⟨u, huneg2'⟩, Finset.mem_filter.mpr ⟨hwN, hdw, hadj⟩, rfl⟩
    rw [hL, hR]
    have hsplitG : ((G.neighborFinset f2').filter (fun u => G.degree u = d + 1)).card =
        ((G.neighborFinset f2').filter (fun u => u ≠ f2 ∧ G.degree u = d + 1)).card +
        if G.Adj f2 f2' ∧ G.degree f2 = d + 1 then 1 else 0 := by
      by_cases h : G.Adj f2 f2' ∧ G.degree f2 = d + 1
      · rw [if_pos h]
        have hmem : f2 ∈ (G.neighborFinset f2').filter (fun u => G.degree u = d + 1) :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.1.symm, h.2⟩
        have her : ((G.neighborFinset f2').filter (fun u => G.degree u = d + 1)).erase f2 =
            (G.neighborFinset f2').filter (fun u => u ≠ f2 ∧ G.degree u = d + 1) := by
          ext u; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        rw [← her, Finset.card_erase_of_mem hmem]
        have := Finset.card_pos.mpr ⟨f2, hmem⟩; omega
      · rw [if_neg h]
        have heq : (G.neighborFinset f2').filter (fun u => G.degree u = d + 1) =
            (G.neighborFinset f2').filter (fun u => u ≠ f2 ∧ G.degree u = d + 1) := by
          ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨ha, hd⟩; refine ⟨ha, fun heq => h ⟨heq ▸ ha.symm, heq ▸ hd⟩, hd⟩
          · rintro ⟨ha, _, hd⟩; exact ⟨ha, hd⟩
        rw [heq]; omega
    have hsplitH : ((H.neighborFinset g2').filter (fun u => H.degree u = d + 1)).card =
        ((H.neighborFinset g2').filter (fun u => u ≠ g2 ∧ H.degree u = d + 1)).card +
        if H.Adj g2 g2' ∧ H.degree g2 = d + 1 then 1 else 0 := by
      by_cases h : H.Adj g2 g2' ∧ H.degree g2 = d + 1
      · rw [if_pos h]
        have hmem : g2 ∈ (H.neighborFinset g2').filter (fun u => H.degree u = d + 1) :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.1.symm, h.2⟩
        have her : ((H.neighborFinset g2').filter (fun u => H.degree u = d + 1)).erase g2 =
            (H.neighborFinset g2').filter (fun u => u ≠ g2 ∧ H.degree u = d + 1) := by
          ext u; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        rw [← her, Finset.card_erase_of_mem hmem]
        have := Finset.card_pos.mpr ⟨g2, hmem⟩; omega
      · rw [if_neg h]
        have heq : (H.neighborFinset g2').filter (fun u => H.degree u = d + 1) =
            (H.neighborFinset g2').filter (fun u => u ≠ g2 ∧ H.degree u = d + 1) := by
          ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨ha, hd⟩; refine ⟨ha, fun heq => h ⟨heq ▸ ha.symm, heq ▸ hd⟩, hd⟩
          · rintro ⟨ha, _, hd⟩; exact ⟨ha, hd⟩
        rw [heq]; omega
    have hiff : (G.Adj f2 f2' ∧ G.degree f2 = d + 1) ↔ (H.Adj g2 g2' ∧ H.degree g2 = d + 1) := by
      rw [hadj2, hdeg2]
    have hnb := hnbdeg (d + 1)
    by_cases hc : G.Adj f2 f2' ∧ G.degree f2 = d + 1
    · rw [if_pos hc] at hsplitG; rw [if_pos (hiff.mp hc)] at hsplitH; omega
    · rw [if_neg hc] at hsplitG; rw [if_neg (mt hiff.mpr hc)] at hsplitH; omega
  -- Induct on number of mismatches in NH!
  suffices h : ∀ k : ℕ, ∀ ψ : G.induce ({f2'}ᶜ : Set (Fin n)) ≃g H.induce ({g2'}ᶜ : Set (Fin n)),
      (ψ ⟨f2, hfne⟩).1 = g2 →
      (∀ d : ℕ,
        (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ G.Adj f2' (ψ.symm w).1)).card =
        (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ H.Adj g2' w.1)).card) →
      (NH.filter (fun w => ¬ (G.Adj f2' (ψ.symm w).1 ↔ H.Adj g2' w.1))).card ≤ k →
      Nonempty (G ≃g H) by
    exact h NH.card φ hφf2 hcount_d (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro ψ hψf2 _ h0
    have hall : ∀ w ∈ NH, G.Adj f2' (ψ.symm w).1 ↔ H.Adj g2' w.1 := by
      intro w hw; by_contra hne
      have hpos : 0 < (NH.filter (fun w => ¬ (G.Adj f2' (ψ.symm w).1 ↔ H.Adj g2' w.1))).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hne⟩⟩; omega
    -- Extend ψ directly to G ≃g H by sending f2' ↦ g2'!
    let toF : Fin n → Fin n := fun x => if hx : x = f2' then g2' else (ψ ⟨x, hx⟩).1
    let invF : Fin n → Fin n := fun y => if hy : y = g2' then f2' else (ψ.symm ⟨y, hy⟩).1
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun x => by
        by_cases hx : x = f2'
        · subst x; simp [toF, invF]
        · have hne : (ψ ⟨x, hx⟩).1 ≠ g2' := (ψ ⟨x, hx⟩).2
          simp only [toF, invF, dif_neg hx, dif_neg hne]
          exact congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun y => by
        by_cases hy : y = g2'
        · subst y; simp [toF, invF]
        · have hne : (ψ.symm ⟨y, hy⟩).1 ≠ f2' := (ψ.symm ⟨y, hy⟩).2
          simp only [toF, invF, dif_neg hy, dif_neg hne]
          exact congrArg Subtype.val (ψ.apply_symm_apply ⟨y, hy⟩)
      map_rel_iff' := fun {x y} => by
        change H.Adj (toF x) (toF y) ↔ G.Adj x y
        by_cases hx : x = f2' <;> by_cases hy : y = f2'
        · subst x; subst y; simp [toF]
        · subst x; simp only [toF, dif_pos rfl, dif_neg hy]
          by_cases hy2 : y = f2
          · subst hy2; rw [hψf2]; exact ⟨fun h => (hadj2.mpr h.symm).symm, fun h => (hadj2.mp h.symm).symm⟩
          · have hyN_iff : ψ ⟨y, hy⟩ ∈ NH ↔ G.Adj f2 y := by
              rw [SimpleGraph.mem_neighborFinset]
              have h1 : (⟨g2, hgne⟩ : ({g2'}ᶜ : Set (Fin n))) = ψ ⟨f2, hfne⟩ := Subtype.ext hψf2.symm
              rw [h1]; exact ψ.map_rel_iff (a := ⟨f2, hfne⟩) (b := ⟨y, hy⟩)
            constructor
            · intro hadjH
              have hwN : ψ ⟨y, hy⟩ ∈ NH := (SimpleGraph.mem_neighborFinset _ _ _).mpr
                (hsubH (ψ ⟨y, hy⟩).1 (fun heq => hy2 (congrArg Subtype.val (ψ.injective (Subtype.ext (heq.trans hψf2.symm))))) hadjH)
              have := (hall (ψ ⟨y, hy⟩) hwN).mpr hadjH
              simpa using this
            · intro hadjG
              have hwN : ψ ⟨y, hy⟩ ∈ NH := hyN_iff.mpr (hsubG y hy2 hadjG)
              exact (hall (ψ ⟨y, hy⟩) hwN).mp (by simpa using hadjG)
        · subst y; simp only [toF, dif_neg hx, dif_pos rfl]
          by_cases hx2 : x = f2
          · subst hx2; rw [hψf2]; exact hadj2.symm
          · have hxN_iff : ψ ⟨x, hx⟩ ∈ NH ↔ G.Adj f2 x := by
              rw [SimpleGraph.mem_neighborFinset]
              have h1 : (⟨g2, hgne⟩ : ({g2'}ᶜ : Set (Fin n))) = ψ ⟨f2, hfne⟩ := Subtype.ext hψf2.symm
              rw [h1]; exact ψ.map_rel_iff (a := ⟨f2, hfne⟩) (b := ⟨x, hx⟩)
            constructor
            · intro hadjH
              have hwN : ψ ⟨x, hx⟩ ∈ NH := (SimpleGraph.mem_neighborFinset _ _ _).mpr
                (hsubH (ψ ⟨x, hx⟩).1 (fun heq => hx2 (congrArg Subtype.val (ψ.injective (Subtype.ext (heq.trans hψf2.symm))))) hadjH.symm)
              have := (hall (ψ ⟨x, hx⟩) hwN).mpr hadjH.symm
              exact (by simpa using this : G.Adj f2' x).symm
            · intro hadjG
              have hwN : ψ ⟨x, hx⟩ ∈ NH := hxN_iff.mpr (hsubG x hx2 hadjG.symm)
              exact ((hall (ψ ⟨x, hx⟩) hwN).mp (by simpa using hadjG.symm)).symm
        · simp only [toF, dif_neg hx, dif_neg hy]
          exact ψ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) }⟩
  | succ k ih =>
    intro ψ hψf2 hcd hle
    let S := NH.filter (fun w => ¬ (G.Adj f2' (ψ.symm w).1 ↔ H.Adj g2' w.1))
    by_cases hS : S.card = 0
    · exact ih ψ hψf2 hcd (by change S.card ≤ k; omega)
    · obtain ⟨w0, hw0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨hw0N, hmis0⟩ := Finset.mem_filter.mp hw0S
      let d0 := (H.induce ({g2'}ᶜ : Set (Fin n))).degree w0
      let Pd := NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d0)
      let M10 := Pd.filter (fun w => G.Adj f2' (ψ.symm w).1 ∧ ¬ H.Adj g2' w.1)
      let M01 := Pd.filter (fun w => ¬ G.Adj f2' (ψ.symm w).1 ∧ H.Adj g2' w.1)
      have hM_eq : M10.card = M01.card := by
        let M11 := Pd.filter (fun w => G.Adj f2' (ψ.symm w).1 ∧ H.Adj g2' w.1)
        have hL : (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d0 ∧ G.Adj f2' (ψ.symm w).1)).card =
            M10.card + M11.card := by
          have hun : NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d0 ∧ G.Adj f2' (ψ.symm w).1) = M10 ∪ M11 := by
            ext w; simp only [M10, M11, Pd, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hw, hd, hG⟩; by_cases hH : H.Adj g2' w.1
              · exact Or.inr ⟨⟨hw, hd⟩, hG, hH⟩
              · exact Or.inl ⟨⟨hw, hd⟩, hG, hH⟩
            · rintro (⟨⟨hw, hd⟩, hG, _⟩ | ⟨⟨hw, hd⟩, hG, _⟩) <;> exact ⟨hw, hd, hG⟩
          have hd : Disjoint M10 M11 := by
            rw [Finset.disjoint_left]; intro w h1 h2; simp only [M10, M11, Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
          rw [hun, Finset.card_union_of_disjoint hd]
        have hR : (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d0 ∧ H.Adj g2' w.1)).card =
            M01.card + M11.card := by
          have hun : NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d0 ∧ H.Adj g2' w.1) = M01 ∪ M11 := by
            ext w; simp only [M01, M11, Pd, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hw, hd, hH⟩; by_cases hG : G.Adj f2' (ψ.symm w).1
              · exact Or.inr ⟨⟨hw, hd⟩, hG, hH⟩
              · exact Or.inl ⟨⟨hw, hd⟩, hG, hH⟩
            · rintro (⟨⟨hw, hd⟩, _, hH⟩ | ⟨⟨hw, hd⟩, _, hH⟩) <;> exact ⟨hw, hd, hH⟩
          have hd : Disjoint M01 M11 := by
            rw [Finset.disjoint_left]; intro w h1 h2; simp only [M01, M11, Finset.mem_filter] at h1 h2; exact h1.2.1 h2.2.1
          rw [hun, Finset.card_union_of_disjoint hd]
        have := hcd d0; omega
      have hw0P : w0 ∈ Pd := Finset.mem_filter.mpr ⟨hw0N, rfl⟩
      obtain ⟨w1, hw1P, hpair⟩ : ∃ w1 ∈ Pd,
          (G.Adj f2' (ψ.symm w0).1 ∧ ¬ H.Adj g2' w0.1 ∧ ¬ G.Adj f2' (ψ.symm w1).1 ∧ H.Adj g2' w1.1) ∨
          (¬ G.Adj f2' (ψ.symm w0).1 ∧ H.Adj g2' w0.1 ∧ G.Adj f2' (ψ.symm w1).1 ∧ ¬ H.Adj g2' w1.1) := by
        by_cases h1 : G.Adj f2' (ψ.symm w0).1
        · have h2 : ¬ H.Adj g2' w0.1 := fun h2 => hmis0 ⟨fun _ => h2, fun _ => h1⟩
          have hpos : 0 < M01.card := by rw [← hM_eq]; exact Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0P, h1, h2⟩⟩
          obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
          obtain ⟨hw1P, h1', h2'⟩ := Finset.mem_filter.mp hw1
          exact ⟨w1, hw1P, Or.inl ⟨h1, h2, h1', h2'⟩⟩
        · have h2 : H.Adj g2' w0.1 := by by_contra h2; exact hmis0 ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
          have hpos : 0 < M10.card := by rw [hM_eq]; exact Finset.card_pos.mpr ⟨w0, Finset.mem_filter.mpr ⟨hw0P, h1, h2⟩⟩
          obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
          obtain ⟨hw1P, h1', h2'⟩ := Finset.mem_filter.mp hw1
          exact ⟨w1, hw1P, Or.inr ⟨h1, h2, h1', h2'⟩⟩
      obtain ⟨hw1N, hdw1⟩ := Finset.mem_filter.mp hw1P
      have htw01 := htwH w0 w1 ((SimpleGraph.mem_neighborFinset (H.induce ({g2'}ᶜ : Set (Fin n))) ⟨g2, hgne⟩ w0).mp hw0N)
        ((SimpleGraph.mem_neighborFinset (H.induce ({g2'}ᶜ : Set (Fin n))) ⟨g2, hgne⟩ w1).mp hw1N) hdw1.symm
      -- Equiv.swap w0 w1 is an automorphism of H - g2' fixing g2!
      let swapIso : H.induce ({g2'}ᶜ : Set (Fin n)) ≃g H.induce ({g2'}ᶜ : Set (Fin n)) :=
        { toEquiv := Equiv.swap w0 w1
          map_rel_iff' := fun {a b} => by
            have htwin : ∀ z : ({g2'}ᶜ : Set (Fin n)), z ≠ w0 → z ≠ w1 →
                ((H.induce ({g2'}ᶜ : Set (Fin n))).Adj w0 z ↔ (H.induce ({g2'}ᶜ : Set (Fin n))).Adj w1 z) := by
              intro z hz0 hz1
              have hiff : z ∈ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) w0 ↔
                  z ∈ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) w1 := by rw [htw01]
              simp only [mem_pClosedNbhd, hz0, hz1, false_or] at hiff; exact hiff
            by_cases ha0 : a = w0
            · subst a; rw [Equiv.swap_apply_left]
              by_cases hb0 : b = w0
              · subst b; rw [Equiv.swap_apply_left]; simp
              · by_cases hb1 : b = w1
                · subst b; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact (htwin b hb0 hb1).symm
            · by_cases ha1 : a = w1
              · subst a; rw [Equiv.swap_apply_right]
                by_cases hb0 : b = w0
                · subst b; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
                · by_cases hb1 : b = w1
                  · subst b; rw [Equiv.swap_apply_right]; simp
                  · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact htwin b hb0 hb1
              · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
                by_cases hb0 : b = w0
                · subst b; rw [Equiv.swap_apply_left]
                  exact ⟨fun h => ((htwin a ha0 ha1).mpr h.symm).symm, fun h => ((htwin a ha0 ha1).mp h.symm).symm⟩
                · by_cases hb1 : b = w1
                  · subst b; rw [Equiv.swap_apply_right]
                    exact ⟨fun h => ((htwin a ha0 ha1).mp h.symm).symm, fun h => ((htwin a ha0 ha1).mpr h.symm).symm⟩
                  · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1] }
      let ψ' := ψ.trans swapIso
      have hw0_ne_g2 : w0 ≠ ⟨g2, hgne⟩ := fun h => (SimpleGraph.notMem_neighborFinset_self _ _) (h ▸ hw0N)
      have hw1_ne_g2 : w1 ≠ ⟨g2, hgne⟩ := fun h => (SimpleGraph.notMem_neighborFinset_self _ _) (h ▸ hw1N)
      have hψ'f2 : (ψ' ⟨f2, hfne⟩).1 = g2 := by
        change (Equiv.swap w0 w1 (ψ ⟨f2, hfne⟩)).1 = g2
        have : ψ ⟨f2, hfne⟩ = ⟨g2, hgne⟩ := Subtype.ext hψf2
        rw [this, Equiv.swap_apply_of_ne_of_ne hw0_ne_g2.symm hw1_ne_g2.symm]
      have hsymm_eq : ∀ w : ({g2'}ᶜ : Set (Fin n)), ψ'.symm w = ψ.symm (Equiv.swap w0 w1 w) := fun w => by
        change ψ.symm (swapIso.symm w) = ψ.symm (Equiv.swap w0 w1 w)
        congr 1
      have hcd' : ∀ d : ℕ,
          (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ G.Adj f2' (ψ'.symm w).1)).card =
          (NH.filter (fun w => (H.induce ({g2'}ᶜ : Set (Fin n))).degree w = d ∧ H.Adj g2' w.1)).card := by
        intro d; rw [← hcd d]
        refine Finset.card_bij (fun w _ => Equiv.swap w0 w1 w) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwN, hdw, ha⟩ := Finset.mem_filter.mp hw
          rw [hsymm_eq] at ha
          refine Finset.mem_filter.mpr ⟨?_, ?_, ha⟩
          · by_cases h1 : w = w0
            · rw [h1, Equiv.swap_apply_left]; exact hw1N
            · by_cases h2 : w = w1
              · rw [h2, Equiv.swap_apply_right]; exact hw0N
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hwN
          · by_cases h1 : w = w0
            · rw [h1, Equiv.swap_apply_left]; rw [h1] at hdw; exact hdw1.trans hdw
            · by_cases h2 : w = w1
              · rw [h2, Equiv.swap_apply_right]; rw [h2] at hdw; exact hdw1.symm.trans hdw
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hdw
        · intro w1' _ w2' _ h; exact (Equiv.swap w0 w1).injective h
        · intro w hw
          obtain ⟨hwN, hdw, ha⟩ := Finset.mem_filter.mp hw
          refine ⟨Equiv.swap w0 w1 w, Finset.mem_filter.mpr ⟨?_, ?_, by rw [hsymm_eq, Equiv.swap_apply_self]; exact ha⟩,
            Equiv.swap_apply_self w0 w1 w⟩
          · by_cases h1 : w = w0
            · rw [h1, Equiv.swap_apply_left]; exact hw1N
            · by_cases h2 : w = w1
              · rw [h2, Equiv.swap_apply_right]; exact hw0N
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hwN
          · by_cases h1 : w = w0
            · rw [h1, Equiv.swap_apply_left]; rw [h1] at hdw; exact hdw1.trans hdw
            · by_cases h2 : w = w1
              · rw [h2, Equiv.swap_apply_right]; rw [h2] at hdw; exact hdw1.symm.trans hdw
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hdw
      let S' := NH.filter (fun w => ¬ (G.Adj f2' (ψ'.symm w).1 ↔ H.Adj g2' w.1))
      have hsub_S : S' ⊆ S.erase w0 := by
        intro w hwS'
        obtain ⟨hwN, hmis⟩ := Finset.mem_filter.mp hwS'
        rw [hsymm_eq] at hmis
        have hw_ne0 : w ≠ w0 := by
          intro h; subst w; rw [Equiv.swap_apply_left] at hmis; apply hmis
          rcases hpair with ⟨_, h2, h1', _⟩ | ⟨_, h2, h1', _⟩
          · exact iff_of_false h1' h2
          · exact iff_of_true h1' h2
        have hw_ne1 : w ≠ w1 := by
          intro h; subst w; rw [Equiv.swap_apply_right] at hmis; apply hmis
          rcases hpair with ⟨h1, _, _, h2'⟩ | ⟨h1, _, _, h2'⟩
          · exact iff_of_true h1 h2'
          · exact iff_of_false h1 h2'
        rw [Equiv.swap_apply_of_ne_of_ne hw_ne0 hw_ne1] at hmis
        exact Finset.mem_erase.mpr ⟨hw_ne0, Finset.mem_filter.mpr ⟨hwN, hmis⟩⟩
      have hlt : S'.card ≤ k := by
        have h1 := Finset.card_le_card hsub_S
        rw [Finset.card_erase_of_mem hw0S] at h1
        change S.card ≤ k + 1 at hle; omega
      exact ih ψ' hψ'f2 hcd' hlt

/- ### Section 6e: Case 4b, Case 4c, Case 5c, and Top-level R2.H2 Assembly -/

/- Helper for Case 4b: characterization of the W1 cut in G - f1 when F1 = {f1}, F2 = {f2, f2'}! -/
lemma case4b_del_f1_W1 {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    {f1 f2 f2' : Fin n} (hF1_eq : pF1 IG = {f1}) (hF2_eq : pF2 IG = {f2, f2'})
    {w1 : Fin n} (hw1V : w1 ∈ pVmax G) (hw1_min : ∀ s ∈ pVmax G, IG.l w1 ≤ IG.l s) :
    let A1 := Finset.univ.filter (fun v : Fin n => IG.r v ≤ IG.r w1)
    let C1 := Finset.univ.filter (fun v : Fin n => IG.l v ≤ IG.r w1 ∧ IG.r w1 < IG.r v)
    let B1 := Finset.univ.filter (fun v : Fin n => IG.r w1 < IG.l v)
    have hf1_lt : IG.r f1 < IG.l w1 := (mem_pF1 IG f1).mp (hF1_eq.symm ▸ Finset.mem_singleton_self f1) w1 hw1V
    have hw1_ne_f1 : w1 ≠ f1 := fun h => by rw [h] at hf1_lt; linarith [IG.hlr f1]
    (∀ s : ({f1}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.l s.1 = IG.l w1) ↔
      (s ∈ pVmax (G.induce ({f1}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f1}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) s →
         ∀ f ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))),
           pSideEqv (G.induce ({f1}ᶜ : Set (Fin n))) {s} x f)) ∧
    (∀ (v : Fin n) (hvf1 : v ≠ f1),
      v ∈ A1 ↔ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf1⟩ ⊆
               pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w1, hw1_ne_f1⟩) ∧
    (∀ v : Fin n, v ∈ C1 ↔ v ∈ pClosedNbhd G w1 ∧ v ∉ A1) ∧
    (∀ v : Fin n, v ∈ C1 → v ≠ f1 ∧ ¬ G.Adj f1 v ∧ v ≠ f2') ∧
    (∀ v : Fin n, v ∈ B1 → v ≠ f1) ∧
    f2' ∈ B1 := by
  intro A1 C1 B1 hf1_lt hw1_ne_f1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hf1_mem : f1 ∈ pF1 IG := by rw [hF1_eq]; exact Finset.mem_singleton_self f1
  have hf2_mem : f2 ∈ pF2 IG := by rw [hF2_eq]; exact Finset.mem_insert_self f2 {f2'}
  have hf2'_mem : f2' ∈ pF2 IG := by rw [hF2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')
  have hf1E : f1 ∈ pE G := by
    obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconn ⟨f1, hf1_mem⟩
    rw [hF1_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
  have hf1F : f1 ∈ pFlankVerts G := pE_subset_flanks G hf1E
  have hiii := lem_connected_vmaxdeg_iii (by omega) f1 hf1F
  have hfv := flanks_of_card_in_pE (by omega) IG hIG hconn hf1E
  have hconn_f1 : (G.induce ({f1}ᶜ : Set (Fin n))).Connected := (Finset.mem_filter.mp hf1E).2.1
  have hfl_f1_eq : ∀ x : ({f1}ᶜ : Set (Fin n)),
      x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) ↔ x.1 ∈ pF2 IG := by
    intro x; rw [hfv.1, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h1 | h2)
      · rw [hF1_eq, Finset.mem_singleton] at h1; exact (x.2 h1).elim
      · exact h2
    · intro h2; right; exact h2
  have hf2'_gt : IG.r w1 < IG.l f2' := (mem_pF2 IG f2').mp hf2'_mem w1 hw1V
  have hf2_gt : IG.r w1 < IG.l f2 := (mem_pF2 IG f2).mp hf2_mem w1 hw1V
  have hf2_ne_f1 : f2 ≠ f1 := fun h => by rw [h] at hf2_gt; linarith [IG.hlr f1, IG.hlr w1]
  have hW1_char : ∀ s : ({f1}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.l s.1 = IG.l w1) ↔
      (s ∈ pVmax (G.induce ({f1}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f1}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) s →
         ∀ f ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))),
           pSideEqv (G.induce ({f1}ᶜ : Set (Fin n))) {s} x f) := by
    intro s
    have hSconn : ((G.induce ({f1}ᶜ : Set (Fin n))).induce (({s} : Finset ({f1}ᶜ : Set (Fin n))) : Set _)).Connected :=
      { preconnected := fun x y => by
          have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
          subst this; exact SimpleGraph.Reachable.refl _,
        nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
    have hfl_s := lem_flanks_sideEqv (IG.induce ({f1}ᶜ : Set (Fin n))) hconn_f1 (Finset.singleton_nonempty s) hSconn
    have hcs : pClosedNbhdSet (G.induce ({f1}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) s := by
      simp [pClosedNbhdSet]
    constructor
    · rintro ⟨hsV, hsl⟩
      have hsV' : s ∈ pVmax (G.induce ({f1}ᶜ : Set (Fin n))) := (hiii.2.1 s).mpr hsV
      refine ⟨hsV', fun x hxNot f hfFl => ?_⟩
      have hf2 : f.1 ∈ pF2 IG := (hfl_f1_eq f).mp hfFl
      have hfR : f ∈ Finset.univ.filter (fun w : ({f1}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f1}ᶜ : Set (Fin n))).r t < (IG.induce ({f1}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f.1).mp hf2 s.1 hsV
      rcases (hfl_s.1 x).mp (hcs.symm ▸ hxNot) with hxL | hxR
      · exfalso
        have hxs : IG.r x.1 < IG.l s.1 := (Finset.mem_filter.mp hxL).2 s (Finset.mem_singleton_self s)
        have hxF1 : x.1 ∈ pF1 IG := (mem_pF1 IG x.1).mpr (fun t ht => lt_of_lt_of_le (hsl ▸ hxs) (hw1_min t ht))
        rw [hF1_eq, Finset.mem_singleton] at hxF1; exact x.2 hxF1
      · exact hfl_s.2.2.1 x hxR f hfR
    · rintro ⟨hsV', hcond⟩
      have hsV : s.1 ∈ pVmax G := (hiii.2.1 s).mp hsV'
      refine ⟨hsV, ?_⟩
      by_contra hne
      have hsl : IG.l w1 < IG.l s.1 := lt_of_le_of_ne (hw1_min s.1 hsV) (Ne.symm hne)
      have hnt : pClosedNbhd G s.1 ≠ pClosedNbhd G w1 := fun heq =>
        hne ((tidy_vmax_twin_endpoints IG hIG hsV hw1V).2.2 heq).1
      have hcard_eq : (pClosedNbhd G s.1).card = (pClosedNbhd G w1).card := by
        have h1 : s.1 ∉ G.neighborFinset s.1 := by simp [SimpleGraph.mem_neighborFinset]
        have h2 : w1 ∉ G.neighborFinset w1 := by simp [SimpleGraph.mem_neighborFinset]
        have hs_eq : pClosedNbhd G s.1 = insert s.1 (G.neighborFinset s.1) := by
          ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        have hw_eq : pClosedNbhd G w1 = insert w1 (G.neighborFinset w1) := by
          ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        rw [hs_eq, hw_eq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          (Finset.mem_filter.mp hsV).2, (Finset.mem_filter.mp hw1V).2]
      have hnot_sub : ¬ pClosedNbhd G w1 ⊆ pClosedNbhd G s.1 := fun h =>
        hnt (Finset.eq_of_subset_of_card_le h (le_of_eq hcard_eq)).symm
      obtain ⟨x0, hx0w1, hx0s⟩ := Finset.not_subset.mp hnot_sub
      have hx0_ne_f1 : x0 ≠ f1 := fun h => by
        rw [h] at hx0w1; have := (mem_pClosedNbhd_overlap IG w1 f1).mp hx0w1; linarith
      have hsr : IG.r w1 < IG.r s.1 := by
        by_contra hle; push Not at hle
        have hsub : pClosedNbhd G s.1 ⊆ pClosedNbhd G w1 := by
          intro t ht; rw [mem_pClosedNbhd_overlap IG] at ht ⊢; exact ⟨by linarith, by linarith⟩
        exact hnt (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      have hx0_lt : IG.r x0 < IG.l s.1 := by
        have h1 := (mem_pClosedNbhd_overlap IG w1 x0).mp hx0w1
        rw [mem_pClosedNbhd_overlap IG s.1 x0] at hx0s; push Not at hx0s
        by_contra hge; push Not at hge; linarith [hx0s hge]
      have hx0L : (⟨x0, hx0_ne_f1⟩ : ({f1}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun u : ({f1}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f1}ᶜ : Set (Fin n))).r u < (IG.induce ({f1}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]; exact hx0_lt
      have hf2R : (⟨f2, hf2_ne_f1⟩ : ({f1}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f1}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f1}ᶜ : Set (Fin n))).r t < (IG.induce ({f1}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f2).mp hf2_mem s.1 hsV
      have heqv := hcond ⟨x0, hx0_ne_f1⟩ (hcs ▸ (hfl_s.1 ⟨x0, hx0_ne_f1⟩).mpr (Or.inl hx0L))
        ⟨f2, hf2_ne_f1⟩ ((hfl_f1_eq ⟨f2, hf2_ne_f1⟩).mpr hf2_mem)
      have hds_ge : pMaxDeg (G.induce ({f1}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({f1}ᶜ : Set (Fin n))).degree s :=
        le_trans (Nat.sub_le _ _) (le_of_eq (Finset.mem_filter.mp hsV').2.symm)
      exact hfl_s.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ ⟨x0, hx0_ne_f1⟩ hx0L ⟨f2, hf2_ne_f1⟩ hf2R heqv
  have hA1_del : ∀ (v : Fin n) (hvf1 : v ≠ f1),
      v ∈ A1 ↔ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf1⟩ ⊆
               pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w1, hw1_ne_f1⟩ := by
    intro v hvf1
    constructor
    · intro hv x hx
      have hv' := (Finset.mem_filter.mp hv).2
      have hxG : x.1 ∈ pClosedNbhd G v := by
        rw [mem_pClosedNbhd] at hx ⊢; rcases hx with rfl | ha; exact Or.inl rfl; exact Or.inr ha
      have hx' := (mem_pClosedNbhd_overlap IG v x.1).mp hxG
      have hx_not_F1 : x.1 ∉ pF1 IG := by rw [hF1_eq, Finset.mem_singleton]; exact x.2
      rw [mem_pF1] at hx_not_F1; push Not at hx_not_F1
      obtain ⟨s, hsV, hxs⟩ := hx_not_F1
      have hls := hw1_min s hsV
      have hxw1 : x.1 ∈ pClosedNbhd G w1 := (mem_pClosedNbhd_overlap IG w1 x.1).mpr ⟨by linarith, by linarith⟩
      rw [mem_pClosedNbhd] at hxw1 ⊢
      rcases hxw1 with heq | ha; exact Or.inl (Subtype.ext heq); exact Or.inr ha
    · intro hsub
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hgt; push Not at hgt
      have hsub_G : pClosedNbhd G v ⊆ pClosedNbhd G w1 ∪ {f1} := by
        intro x hx
        by_cases hxf1 : x = f1
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxf1)
        · have hx_in : (⟨x, hxf1⟩ : ({f1}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨v, hvf1⟩ := by
            rw [mem_pClosedNbhd] at hx ⊢; rcases hx with rfl | ha; exact Or.inl (Subtype.ext rfl); exact Or.inr ha
          have := hsub hx_in
          refine Finset.mem_union_left _ ?_
          rw [mem_pClosedNbhd] at this ⊢; rcases this with heq | ha; exact Or.inl (congrArg Subtype.val heq); exact Or.inr ha
      have hM_sub : pClosedNbhd G v ⊆ pClosedNbhdSet G ({w1, f1} : Finset (Fin n)) := by
        intro x hx
        rcases Finset.mem_union.mp (hsub_G hx) with h1 | h2
        · exact Finset.mem_biUnion.mpr ⟨w1, Finset.mem_insert_self _ _, h1⟩
        · exact Finset.mem_biUnion.mpr ⟨f1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (mem_pClosedNbhd G f1 x).mpr (Or.inl (Finset.mem_singleton.mp h2))⟩
      obtain ⟨_, ⟨m, hm, hmr⟩⟩ := hIG v {w1, f1} (Finset.insert_nonempty _ _) hM_sub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · rw [hm] at hmr; linarith [IG.hlr w1]
      · rw [hm] at hmr; linarith [IG.hlr w1]
  have hC1_iff : ∀ v : Fin n, v ∈ C1 ↔ v ∈ pClosedNbhd G w1 ∧ v ∉ A1 := by
    intro v; simp only [C1, A1, Finset.mem_filter, Finset.mem_univ, true_and, mem_pClosedNbhd_overlap IG]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [IG.hlr w1], h1⟩, by linarith⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, by linarith⟩
  have hC1_props : ∀ v : Fin n, v ∈ C1 → v ≠ f1 ∧ ¬ G.Adj f1 v ∧ v ≠ f2' := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hvf1 : v ≠ f1 := fun h => by rw [h] at hv'; linarith [IG.hlr w1]
    have hvf2' : v ≠ f2' := fun h => by rw [h] at hv'; linarith
    have hna1 : ¬ G.Adj f1 v := by
      intro hadj
      have hadj' := (IG.hadj f1 v).mp hadj
      have hsub : insert f1 (pClosedNbhd G w1) ⊆ pClosedNbhd G v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with heq | hxw
        · rw [heq]; exact (mem_pClosedNbhd G v f1).mpr (Or.inr hadj.symm)
        · rw [mem_pClosedNbhd_overlap IG] at hxw ⊢; exact ⟨by linarith, by linarith⟩
      have hf1_not : f1 ∉ pClosedNbhd G w1 := by
        rw [mem_pClosedNbhd_overlap IG]; push Not; intro _; linarith [IG.hlr w1]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hf1_not] at hcard
      have hnw : w1 ∉ G.neighborFinset w1 := by simp [SimpleGraph.mem_neighborFinset]
      have hnv : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
      have hw_eq : pClosedNbhd G w1 = insert w1 (G.neighborFinset w1) := by
        ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      have hv_eq : pClosedNbhd G v = insert v (G.neighborFinset v) := by
        ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      rw [hw_eq, hv_eq, Finset.card_insert_of_notMem hnw, Finset.card_insert_of_notMem hnv,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        (Finset.mem_filter.mp hw1V).2] at hcard
      have hle := degree_le_pMaxDeg G v; omega
    exact ⟨hvf1, hna1, hvf2'⟩
  refine ⟨hW1_char, hA1_del, hC1_iff, hC1_props, fun v hv h => by
    have hv' := (Finset.mem_filter.mp hv).2; rw [h] at hv'; linarith [hf1_lt, IG.hlr f1, IG.hlr w1],
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2'_gt⟩⟩

/- Helper for Case 4b: in G - f2' (with F1 = {f1}, F2 = {f2, f2'}, f2' ∈ pE G),
    characterize W2 (argmax r) and W1 (argmin l) and their cuts (A2\{f2'}, C2, B2) and (A1, C1, B1\{f2'})! -/
lemma case4b_del_f2'_cuts {n : ℕ} (hn : 4 ≤ n) {G : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG) (hconn : G.Connected)
    {f1 f2 f2' : Fin n} (hF1_eq : pF1 IG = {f1}) (hF2_eq : pF2 IG = {f2, f2'})
    (hfne : f2 ≠ f2') (hf2'E : f2' ∈ pE G)
    (hsub2 : ∀ u : Fin n, u ≠ f2 → G.Adj f2' u → G.Adj f2 u)
    (htw2 : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t)
    {w1 w2 : Fin n}
    (hw1V : w1 ∈ pVmax G) (hw1_min : ∀ s ∈ pVmax G, IG.l w1 ≤ IG.l s)
    (hw2V : w2 ∈ pVmax G) (hw2_max : ∀ s ∈ pVmax G, IG.r s ≤ IG.r w2) :
    let A2 := Finset.univ.filter (fun v : Fin n => IG.l w2 ≤ IG.l v)
    let _C2 := Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2 ∧ IG.l w2 ≤ IG.r v)
    let _B2 := Finset.univ.filter (fun v : Fin n => IG.r v < IG.l w2)
    let A1 := Finset.univ.filter (fun v : Fin n => IG.r v ≤ IG.r w1)
    let _C1 := Finset.univ.filter (fun v : Fin n => IG.l v ≤ IG.r w1 ∧ IG.r w1 < IG.r v)
    let _B1 := Finset.univ.filter (fun v : Fin n => IG.r w1 < IG.l v)
    have hf1_ne : f1 ≠ f2' := fun h => by
      have h1 := (mem_pF1 IG f1).mp (hF1_eq.symm ▸ Finset.mem_singleton_self f1) w1 hw1V
      have h2 := (mem_pF2 IG f2').mp (hF2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')) w1 hw1V
      rw [h] at h1; linarith [IG.hlr f2', IG.hlr w1]
    have hw1_ne : w1 ≠ f2' := fun h => by
      have h2 := (mem_pF2 IG f2').mp (hF2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')) w1 hw1V
      rw [h] at h2; linarith [IG.hlr f2']
    have hw2_ne : w2 ≠ f2' := fun h => by
      have h2 := (mem_pF2 IG f2').mp (hF2_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')) w2 hw2V
      rw [h] at h2; linarith [IG.hlr f2']
    -- (1) Flank verts of G - f2' are {f1, f2}
    (∀ x : ({f2'}ᶜ : Set (Fin n)), x ∈ pFlankVerts (G.induce ({f2'}ᶜ : Set (Fin n))) ↔ x.1 = f1 ∨ x.1 = f2) ∧
    -- (2) W2 char in G - f2': s ∈ Vmax(G-f2') ∧ only f2 on the f2-side of s!
    (∀ s : ({f2'}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.r s.1 = IG.r w2) ↔
      (s ∈ pVmax (G.induce ({f2'}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f2'}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) s →
         pSideEqv (G.induce ({f2'}ᶜ : Set (Fin n))) {s} x ⟨f2, hfne⟩ → x.1 = f2)) ∧
    -- (3) W1 char in G - f2': s ∈ Vmax(G-f2') ∧ only f1 on the f1-side of s!
    (∀ s : ({f2'}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.l s.1 = IG.l w1) ↔
      (s ∈ pVmax (G.induce ({f2'}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f2'}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) s →
         pSideEqv (G.induce ({f2'}ᶜ : Set (Fin n))) {s} x ⟨f1, hf1_ne⟩ → x.1 = f1)) ∧
    -- (4) A2\{f2'} char in G - f2': N_{G-f2'}[v] ⊆ N_{G-f2'}[w2] ∪ {f2}
    (∀ x : ({f2'}ᶜ : Set (Fin n)),
      x.1 ∈ A2 ↔ ∀ z : ({f2'}ᶜ : Set (Fin n)), z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x →
        z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w2, hw2_ne⟩ ∨ z.1 = f2) ∧
    -- (5) A1 char in G - f2': N_{G-f2'}[v] ⊆ N_{G-f2'}[w1] ∪ {f1}
    (∀ x : ({f2'}ᶜ : Set (Fin n)),
      x.1 ∈ A1 ↔ ∀ z : ({f2'}ᶜ : Set (Fin n)), z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x →
        z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w1, hw1_ne⟩ ∨ z.1 = f1) := by
  intro A2 C2 B2 A1 C1 B1 hf1_ne hw1_ne hw2_ne
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hf1_mem : f1 ∈ pF1 IG := by rw [hF1_eq]; exact Finset.mem_singleton_self f1
  have hf2_mem : f2 ∈ pF2 IG := by rw [hF2_eq]; exact Finset.mem_insert_self f2 {f2'}
  have hf2'_mem : f2' ∈ pF2 IG := by rw [hF2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')
  have hf2'F : f2' ∈ pFlankVerts G := pE_subset_flanks G hf2'E
  have hiii := lem_connected_vmaxdeg_iii (by omega) f2' hf2'F
  have hfv := flanks_of_card_in_pE (by omega) IG hIG hconn hf2'E
  have hconn' : (G.induce ({f2'}ᶜ : Set (Fin n))).Connected := (Finset.mem_filter.mp hf2'E).2.1
  have hfl_eq : ∀ x : ({f2'}ᶜ : Set (Fin n)),
      x ∈ pFlankVerts (G.induce ({f2'}ᶜ : Set (Fin n))) ↔ x.1 = f1 ∨ x.1 = f2 := by
    intro x; rw [hfv.1, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF1_eq, hF2_eq, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun h => by rcases h with h1 | (h2 | h3); exact Or.inl h1; exact Or.inr h2; exact (x.2 h3).elim,
      fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)⟩
  -- Helper for (2) and (3)
  have hW2_char : ∀ s : ({f2'}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.r s.1 = IG.r w2) ↔
      (s ∈ pVmax (G.induce ({f2'}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f2'}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) s →
         pSideEqv (G.induce ({f2'}ᶜ : Set (Fin n))) {s} x ⟨f2, hfne⟩ → x.1 = f2) := by
    intro s
    have hSconn : ((G.induce ({f2'}ᶜ : Set (Fin n))).induce (({s} : Finset ({f2'}ᶜ : Set (Fin n))) : Set _)).Connected :=
      { preconnected := fun x y => by
          have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
          subst this; exact SimpleGraph.Reachable.refl _,
        nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
    have hfl_s := lem_flanks_sideEqv (IG.induce ({f2'}ᶜ : Set (Fin n))) hconn' (Finset.singleton_nonempty s) hSconn
    have hcs : pClosedNbhdSet (G.induce ({f2'}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) s := by
      simp [pClosedNbhdSet]
    constructor
    · rintro ⟨hsV, hsr⟩
      have hsV' : s ∈ pVmax (G.induce ({f2'}ᶜ : Set (Fin n))) := (hiii.2.1 s).mpr hsV
      refine ⟨hsV', fun x hxNot heqv => ?_⟩
      have hf2R : (⟨f2, hfne⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f2'}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2'}ᶜ : Set (Fin n))).r t < (IG.induce ({f2'}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f2).mp hf2_mem s.1 hsV
      have hds_ge : pMaxDeg (G.induce ({f2'}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({f2'}ᶜ : Set (Fin n))).degree s :=
        le_trans (Nat.sub_le _ _) (le_of_eq (Finset.mem_filter.mp hsV').2.symm)
      rcases (hfl_s.1 x).mp (hcs.symm ▸ hxNot) with hxL | hxR
      · exact (hfl_s.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ x hxL ⟨f2, hfne⟩ hf2R heqv).elim
      · have hxs : IG.r s.1 < IG.l x.1 := (Finset.mem_filter.mp hxR).2 s (Finset.mem_singleton_self s)
        have hxF2 : x.1 ∈ pF2 IG := (mem_pF2 IG x.1).mpr (fun t ht => lt_of_le_of_lt (hw2_max t ht) (hsr ▸ hxs))
        rw [hF2_eq, Finset.mem_insert, Finset.mem_singleton] at hxF2
        exact hxF2.resolve_right x.2
    · rintro ⟨hsV', hcond⟩
      have hsV : s.1 ∈ pVmax G := (hiii.2.1 s).mp hsV'
      refine ⟨hsV, ?_⟩
      by_contra hne
      have hsr : IG.r s.1 < IG.r w2 := lt_of_le_of_ne (hw2_max s.1 hsV) hne
      have hnt : pClosedNbhd G s.1 ≠ pClosedNbhd G w2 := fun heq =>
        hne ((tidy_vmax_twin_endpoints IG hIG hsV hw2V).2.2 heq).2
      have hcard_eq : (pClosedNbhd G s.1).card = (pClosedNbhd G w2).card := by
        have h1 : s.1 ∉ G.neighborFinset s.1 := by simp [SimpleGraph.mem_neighborFinset]
        have h2 : w2 ∉ G.neighborFinset w2 := by simp [SimpleGraph.mem_neighborFinset]
        have hs_eq : pClosedNbhd G s.1 = insert s.1 (G.neighborFinset s.1) := by
          ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        have hw_eq : pClosedNbhd G w2 = insert w2 (G.neighborFinset w2) := by
          ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        rw [hs_eq, hw_eq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          (Finset.mem_filter.mp hsV).2, (Finset.mem_filter.mp hw2V).2]
      have hnot_sub : ¬ pClosedNbhd G w2 ⊆ pClosedNbhd G s.1 := fun h =>
        hnt (Finset.eq_of_subset_of_card_le h (le_of_eq hcard_eq)).symm
      obtain ⟨x0, hx0w2, hx0s⟩ := Finset.not_subset.mp hnot_sub
      have hx0_ne_f2' : x0 ≠ f2' := fun h => by
        rw [h] at hx0w2; have h1 := (mem_pClosedNbhd_overlap IG w2 f2').mp hx0w2
        have h2 := (mem_pF2 IG f2').mp hf2'_mem w2 hw2V; linarith
      have hx0_ne_f2 : x0 ≠ f2 := fun h => by
        rw [h] at hx0w2; have h1 := (mem_pClosedNbhd_overlap IG w2 f2).mp hx0w2
        have h2 := (mem_pF2 IG f2).mp hf2_mem w2 hw2V; linarith
      have hsl : IG.l s.1 < IG.l w2 := by
        by_contra hge; push Not at hge
        have hsub : pClosedNbhd G s.1 ⊆ pClosedNbhd G w2 := by
          intro t ht; rw [mem_pClosedNbhd_overlap IG] at ht ⊢; exact ⟨by linarith, by linarith⟩
        exact hnt (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      have hx0_gt : IG.r s.1 < IG.l x0 := by
        have h1 := (mem_pClosedNbhd_overlap IG w2 x0).mp hx0w2
        rw [mem_pClosedNbhd_overlap IG s.1 x0] at hx0s; push Not at hx0s
        exact hx0s (by linarith)
      have hx0R : (⟨x0, hx0_ne_f2'⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f2'}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2'}ᶜ : Set (Fin n))).r t < (IG.induce ({f2'}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]; exact hx0_gt
      have hf2R : (⟨f2, hfne⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun w : ({f2'}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2'}ᶜ : Set (Fin n))).r t < (IG.induce ({f2'}ᶜ : Set (Fin n))).l w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF2 IG f2).mp hf2_mem s.1 hsV
      exact hx0_ne_f2 (hcond ⟨x0, hx0_ne_f2'⟩ (hcs ▸ (hfl_s.1 ⟨x0, hx0_ne_f2'⟩).mpr (Or.inr hx0R))
        (hfl_s.2.2.1 ⟨x0, hx0_ne_f2'⟩ hx0R ⟨f2, hfne⟩ hf2R))
  have hW1_char : ∀ s : ({f2'}ᶜ : Set (Fin n)),
      (s.1 ∈ pVmax G ∧ IG.l s.1 = IG.l w1) ↔
      (s ∈ pVmax (G.induce ({f2'}ᶜ : Set (Fin n))) ∧
       ∀ x : ({f2'}ᶜ : Set (Fin n)), x ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) s →
         pSideEqv (G.induce ({f2'}ᶜ : Set (Fin n))) {s} x ⟨f1, hf1_ne⟩ → x.1 = f1) := by
    intro s
    have hSconn : ((G.induce ({f2'}ᶜ : Set (Fin n))).induce (({s} : Finset ({f2'}ᶜ : Set (Fin n))) : Set _)).Connected :=
      { preconnected := fun x y => by
          have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
          subst this; exact SimpleGraph.Reachable.refl _,
        nonempty := ⟨⟨s, Finset.mem_singleton_self s⟩⟩ }
    have hfl_s := lem_flanks_sideEqv (IG.induce ({f2'}ᶜ : Set (Fin n))) hconn' (Finset.singleton_nonempty s) hSconn
    have hcs : pClosedNbhdSet (G.induce ({f2'}ᶜ : Set (Fin n))) {s} = pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) s := by
      simp [pClosedNbhdSet]
    constructor
    · rintro ⟨hsV, hsl⟩
      have hsV' : s ∈ pVmax (G.induce ({f2'}ᶜ : Set (Fin n))) := (hiii.2.1 s).mpr hsV
      refine ⟨hsV', fun x hxNot heqv => ?_⟩
      have hf1L : (⟨f1, hf1_ne⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun u : ({f2'}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2'}ᶜ : Set (Fin n))).r u < (IG.induce ({f2'}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF1 IG f1).mp hf1_mem s.1 hsV
      have hds_ge : pMaxDeg (G.induce ({f2'}ᶜ : Set (Fin n))) - 1 ≤ (G.induce ({f2'}ᶜ : Set (Fin n))).degree s :=
        le_trans (Nat.sub_le _ _) (le_of_eq (Finset.mem_filter.mp hsV').2.symm)
      rcases (hfl_s.1 x).mp (hcs.symm ▸ hxNot) with hxL | hxR
      · have hxs : IG.r x.1 < IG.l s.1 := (Finset.mem_filter.mp hxL).2 s (Finset.mem_singleton_self s)
        have hxF1 : x.1 ∈ pF1 IG := (mem_pF1 IG x.1).mpr (fun t ht => lt_of_lt_of_le (hsl ▸ hxs) (hw1_min t ht))
        rwa [hF1_eq, Finset.mem_singleton] at hxF1
      · exact (hfl_s.2.2.2 ⟨s, Finset.mem_singleton_self s, hds_ge⟩ ⟨f1, hf1_ne⟩ hf1L x hxR heqv.symm).elim
    · rintro ⟨hsV', hcond⟩
      have hsV : s.1 ∈ pVmax G := (hiii.2.1 s).mp hsV'
      refine ⟨hsV, ?_⟩
      by_contra hne
      have hsl : IG.l w1 < IG.l s.1 := lt_of_le_of_ne (hw1_min s.1 hsV) (Ne.symm hne)
      have hnt : pClosedNbhd G s.1 ≠ pClosedNbhd G w1 := fun heq =>
        hne ((tidy_vmax_twin_endpoints IG hIG hsV hw1V).2.2 heq).1
      have hcard_eq : (pClosedNbhd G s.1).card = (pClosedNbhd G w1).card := by
        have h1 : s.1 ∉ G.neighborFinset s.1 := by simp [SimpleGraph.mem_neighborFinset]
        have h2 : w1 ∉ G.neighborFinset w1 := by simp [SimpleGraph.mem_neighborFinset]
        have hs_eq : pClosedNbhd G s.1 = insert s.1 (G.neighborFinset s.1) := by
          ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        have hw_eq : pClosedNbhd G w1 = insert w1 (G.neighborFinset w1) := by
          ext z; simp only [mem_pClosedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        rw [hs_eq, hw_eq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          (Finset.mem_filter.mp hsV).2, (Finset.mem_filter.mp hw1V).2]
      have hnot_sub : ¬ pClosedNbhd G w1 ⊆ pClosedNbhd G s.1 := fun h =>
        hnt (Finset.eq_of_subset_of_card_le h (le_of_eq hcard_eq)).symm
      obtain ⟨x0, hx0w1, hx0s⟩ := Finset.not_subset.mp hnot_sub
      have hx0_ne_f2' : x0 ≠ f2' := fun h => by
        rw [h] at hx0w1; have h1 := (mem_pClosedNbhd_overlap IG w1 f2').mp hx0w1
        have h2 := (mem_pF2 IG f2').mp hf2'_mem w1 hw1V; linarith
      have hx0_ne_f1 : x0 ≠ f1 := fun h => by
        rw [h] at hx0w1; have h1 := (mem_pClosedNbhd_overlap IG w1 f1).mp hx0w1
        have h2 := (mem_pF1 IG f1).mp hf1_mem w1 hw1V; linarith
      have hsr : IG.r w1 < IG.r s.1 := by
        by_contra hle; push Not at hle
        have hsub : pClosedNbhd G s.1 ⊆ pClosedNbhd G w1 := by
          intro t ht; rw [mem_pClosedNbhd_overlap IG] at ht ⊢; exact ⟨by linarith, by linarith⟩
        exact hnt (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm))
      have hx0_lt : IG.r x0 < IG.l s.1 := by
        have h1 := (mem_pClosedNbhd_overlap IG w1 x0).mp hx0w1
        rw [mem_pClosedNbhd_overlap IG s.1 x0] at hx0s; push Not at hx0s
        by_contra hge; push Not at hge; linarith [hx0s hge]
      have hx0L : (⟨x0, hx0_ne_f2'⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun u : ({f2'}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2'}ᶜ : Set (Fin n))).r u < (IG.induce ({f2'}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]; exact hx0_lt
      have hf1L : (⟨f1, hf1_ne⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun u : ({f2'}ᶜ : Set (Fin n)) =>
          ∀ t ∈ ({s} : Finset _), (IG.induce ({f2'}ᶜ : Set (Fin n))).r u < (IG.induce ({f2'}ᶜ : Set (Fin n))).l t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, forall_eq]
        exact (mem_pF1 IG f1).mp hf1_mem s.1 hsV
      exact hx0_ne_f1 (hcond ⟨x0, hx0_ne_f2'⟩ (hcs ▸ (hfl_s.1 ⟨x0, hx0_ne_f2'⟩).mpr (Or.inl hx0L))
        (hfl_s.2.1 ⟨x0, hx0_ne_f2'⟩ hx0L ⟨f1, hf1_ne⟩ hf1L))
  have pG := case4b5b_right_cut_props hn IG hIG hconn hF1_eq ⟨f2, hf2_mem⟩ htw2 hw2V hw2_max
  have hA2_char : ∀ x : ({f2'}ᶜ : Set (Fin n)),
      x.1 ∈ A2 ↔ ∀ z : ({f2'}ᶜ : Set (Fin n)), z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x →
        z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w2, hw2_ne⟩ ∨ z.1 = f2 := by
    intro x; constructor
    · intro hxA z hz
      have hzG : z.1 ∈ pClosedNbhd G x.1 := by
        rw [mem_pClosedNbhd] at hz ⊢; rcases hz with rfl | ha; exact Or.inl rfl; exact Or.inr ha
      rcases Finset.mem_union.mp ((pG.2.2.2.2.2.2.1 x.1).mp hxA hzG) with h1 | h2
      · left; rw [mem_pClosedNbhd] at h1 ⊢; rcases h1 with heq | ha; exact Or.inl (Subtype.ext heq); exact Or.inr ha
      · right; rw [hF2_eq, Finset.mem_insert, Finset.mem_singleton] at h2; exact h2.resolve_right z.2
    · intro hsub
      rw [pG.2.2.2.2.2.2.1 x.1]
      intro z hz
      by_cases hzf2' : z = f2'
      · exact Finset.mem_union_right _ (hzf2' ▸ hf2'_mem)
      · have hz_in : (⟨z, hzf2'⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x := by
          rw [mem_pClosedNbhd] at hz ⊢; rcases hz with rfl | ha; exact Or.inl (Subtype.ext rfl); exact Or.inr ha
        rcases hsub ⟨z, hzf2'⟩ hz_in with h1 | h2
        · refine Finset.mem_union_left _ ?_
          rw [mem_pClosedNbhd] at h1 ⊢; rcases h1 with heq | ha; exact Or.inl (congrArg Subtype.val heq); exact Or.inr ha
        · change z = f2 at h2; exact Finset.mem_union_right _ (h2.symm ▸ hf2_mem)
  have hA1_char : ∀ x : ({f2'}ᶜ : Set (Fin n)),
      x.1 ∈ A1 ↔ ∀ z : ({f2'}ᶜ : Set (Fin n)), z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x →
        z ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w1, hw1_ne⟩ ∨ z.1 = f1 := by
    intro x; constructor
    · intro hxA z hz
      have hx' := (Finset.mem_filter.mp hxA).2
      have hzG : z.1 ∈ pClosedNbhd G x.1 := by
        rw [mem_pClosedNbhd] at hz ⊢; rcases hz with rfl | ha; exact Or.inl rfl; exact Or.inr ha
      have hz' := (mem_pClosedNbhd_overlap IG x.1 z.1).mp hzG
      by_cases hzf1 : z.1 = f1
      · exact Or.inr hzf1
      · left
        have hz_not_F1 : z.1 ∉ pF1 IG := by rw [hF1_eq, Finset.mem_singleton]; exact hzf1
        rw [mem_pF1] at hz_not_F1; push Not at hz_not_F1
        obtain ⟨s, hsV, hzs⟩ := hz_not_F1
        have hls := hw1_min s hsV
        have hzw1 : z.1 ∈ pClosedNbhd G w1 := (mem_pClosedNbhd_overlap IG w1 z.1).mpr ⟨by linarith, by linarith⟩
        rw [mem_pClosedNbhd] at hzw1 ⊢
        rcases hzw1 with heq | ha; exact Or.inl (Subtype.ext heq); exact Or.inr ha
    · intro hsub
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hgt; push Not at hgt
      -- Since x ∈ N_{G-f2'}[x], either x ∈ N[w1] or x = f1 (impossible since IG.r f1 < IG.r w1)!
      have hx_in := hsub x ((mem_pClosedNbhd _ _ _).mpr (Or.inl rfl))
      have hxw1 : x.1 ∈ pClosedNbhd G w1 := by
        rcases hx_in with h1 | h2
        · rw [mem_pClosedNbhd] at h1 ⊢; rcases h1 with heq | ha; exact Or.inl (congrArg Subtype.val heq); exact Or.inr ha
        · exfalso; have := (mem_pF1 IG f1).mp hf1_mem w1 hw1V; rw [h2] at hgt; linarith [IG.hlr w1]
      -- Show f2' ∉ pClosedNbhd G x.1!
      have hf2_not_ok : (⟨f2, hfne⟩ : ({f2'}ᶜ : Set (Fin n))) ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w1, hw1_ne⟩ ∧ f2 ≠ f1 := by
        have h1 := (mem_pF2 IG f2).mp hf2_mem w1 hw1V
        have h2 := (mem_pF1 IG f1).mp hf1_mem w1 hw1V
        refine ⟨fun h => ?_, fun h => by rw [h] at h1; linarith [IG.hlr w1, IG.hlr f1]⟩
        have hG : f2 ∈ pClosedNbhd G w1 := by
          rw [mem_pClosedNbhd] at h ⊢; rcases h with heq | ha; exact Or.inl (congrArg Subtype.val heq); exact Or.inr ha
        have := (mem_pClosedNbhd_overlap IG w1 f2).mp hG; linarith
      have hx_ne_f2 : x.1 ≠ f2 := fun h => by
        have hx_in := hsub x ((mem_pClosedNbhd _ _ _).mpr (Or.inl rfl))
        have hx_eq : x = ⟨f2, hfne⟩ := Subtype.ext h
        rw [hx_eq] at hx_in
        rcases hx_in with h1 | h2
        · exact hf2_not_ok.1 h1
        · exact hf2_not_ok.2 h2
      have hna_f2' : ¬ G.Adj f2' x.1 := fun hadj => by
        have hadj2 : G.Adj f2 x.1 := hsub2 x.1 hx_ne_f2 hadj
        have hf2_in : (⟨f2, hfne⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x :=
          (mem_pClosedNbhd _ _ _).mpr (Or.inr hadj2.symm)
        rcases hsub ⟨f2, hfne⟩ hf2_in with h1 | h2
        · exact hf2_not_ok.1 h1
        · exact hf2_not_ok.2 h2
      have hM_sub : pClosedNbhd G x.1 ⊆ pClosedNbhdSet G ({w1, f1} : Finset (Fin n)) := by
        intro z hz
        have hzf2' : z ≠ f2' := fun h => by
          rw [mem_pClosedNbhd] at hz; rcases hz with heq | ha
          · exact x.2 (heq.symm.trans h)
          · exact hna_f2' (h ▸ ha).symm
        have hz_in : (⟨z, hzf2'⟩ : ({f2'}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) x := by
          rw [mem_pClosedNbhd] at hz ⊢; rcases hz with rfl | ha; exact Or.inl (Subtype.ext rfl); exact Or.inr ha
        rcases hsub ⟨z, hzf2'⟩ hz_in with h1 | h2
        · refine Finset.mem_biUnion.mpr ⟨w1, Finset.mem_insert_self _ _, ?_⟩
          rw [mem_pClosedNbhd] at h1 ⊢; rcases h1 with heq | ha; exact Or.inl (congrArg Subtype.val heq); exact Or.inr ha
        · exact Finset.mem_biUnion.mpr ⟨f1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            (mem_pClosedNbhd G f1 z).mpr (Or.inl h2)⟩
      obtain ⟨_, ⟨m, hm, hmr⟩⟩ := hIG x.1 {w1, f1} (Finset.insert_nonempty _ _) hM_sub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hf1_lt := (mem_pF1 IG f1).mp hf1_mem w1 hw1V
      rcases hm with hm | hm
      · rw [hm] at hmr; linarith [IG.hlr w1]
      · rw [hm] at hmr; linarith [IG.hlr w1]
  exact ⟨hfl_eq, hW2_char, hW1_char, hA2_char, hA1_char⟩

/- Complete Case 4b: |F1| = 1, |F2| = 2, and pVmax G has >= 2 twin equivalence classes! -/
lemma reconst_case_4b {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    {f1 f2 f2' g1 g2 g2' : Fin n}
    (hfne : f2 ≠ f2') (hgne : g2 ≠ g2')
    (hF1G_eq : pF1 IG = {f1}) (hF2G_eq : pF2 IG = {f2, f2'})
    (hF1H_eq : pF1 IH = {g1}) (hF2H_eq : pF2 IH = {g2, g2'})
    (hsubG : ∀ u : Fin n, u ≠ f2 → G.Adj f2' u → G.Adj f2 u)
    (hsubH : ∀ w : Fin n, w ≠ g2 → H.Adj g2' w → H.Adj g2 w)
    (hf2'E : f2' ∈ pE G) (hg2'E : g2' ∈ pE H)
    (htw2G : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t)
    (htw2H : ∃ s ∈ pVmax H, ∃ t ∈ pVmax H, pClosedNbhd H s ≠ pClosedNbhd H t)
    (σ : Fin n ≃ Fin n)
    (hσf1 : σ f1 = g1) (hσf2' : σ f2' = g2')
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    Nonempty (G ≃g H) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hf1_mem : f1 ∈ pF1 IG := by rw [hF1G_eq]; exact Finset.mem_singleton_self f1
  have hg1_mem : g1 ∈ pF1 IH := by rw [hF1H_eq]; exact Finset.mem_singleton_self g1
  have hf2_mem : f2 ∈ pF2 IG := by rw [hF2G_eq]; exact Finset.mem_insert_self f2 {f2'}
  have hf2'_mem : f2' ∈ pF2 IG := by rw [hF2G_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')
  have hg2_mem : g2 ∈ pF2 IH := by rw [hF2H_eq]; exact Finset.mem_insert_self g2 {g2'}
  have hg2'_mem : g2' ∈ pF2 IH := by rw [hF2H_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self g2')
  -- Extract φ1 : G - f1 ≃g H - g1 and φ2' : G - f2' ≃g H - g2'!
  rcases cards f1 with ⟨φ1_raw⟩
  let φ1 : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)) :=
    hσf1 ▸ φ1_raw
  rcases cards f2' with ⟨φ2'_raw⟩
  let φ2' : G.induce ({f2'}ᶜ : Set (Fin n)) ≃g H.induce ({g2'}ᶜ : Set (Fin n)) :=
    hσf2' ▸ φ2'_raw
  -- Pick w1G, w2G, w1H, w2H!
  obtain ⟨w1G, hw1GV, hw1G_min⟩ := Finset.exists_min_image (pVmax G) IG.l (pVmax_nonempty G)
  obtain ⟨w2G, hw2GV, hw2G_max⟩ := Finset.exists_max_image (pVmax G) IG.r (pVmax_nonempty G)
  obtain ⟨w1H, hw1HV, hw1H_min⟩ := Finset.exists_min_image (pVmax H) IH.l (pVmax_nonempty H)
  obtain ⟨w2H, hw2HV, hw2H_max⟩ := Finset.exists_max_image (pVmax H) IH.r (pVmax_nonempty H)
  have hf1_ne_f2' : f1 ≠ f2' := fun h => by
    have h1 := (mem_pF1 IG f1).mp hf1_mem w1G hw1GV
    have h2 := (mem_pF2 IG f2').mp hf2'_mem w1G hw1GV; rw [h] at h1; linarith [IG.hlr f2', IG.hlr w1G]
  have hg1_ne_g2' : g1 ≠ g2' := fun h => by
    have h1 := (mem_pF1 IH g1).mp hg1_mem w1H hw1HV
    have h2 := (mem_pF2 IH g2').mp hg2'_mem w1H hw1HV; rw [h] at h1; linarith [IH.hlr g2', IH.hlr w1H]
  have hf1_ne_f2 : f1 ≠ f2 := fun h => by
    have h1 := (mem_pF1 IG f1).mp hf1_mem w1G hw1GV
    have h2 := (mem_pF2 IG f2).mp hf2_mem w1G hw1GV; rw [h] at h1; linarith [IG.hlr f2, IG.hlr w1G]
  have hg1_ne_g2 : g1 ≠ g2 := fun h => by
    have h1 := (mem_pF1 IH g1).mp hg1_mem w1H hw1HV
    have h2 := (mem_pF2 IH g2).mp hg2_mem w1H hw1HV; rw [h] at h1; linarith [IH.hlr g2, IH.hlr w1H]
  -- From φ1 (which preserves pFlankVerts of G - f1 ↔ H - g1), we know |{f2, f2'}| = |{g2, g2'}| and G.Adj f2 f2' ↔ H.Adj g2 g2' and G.degree f2 = H.degree g2!
  have hflG_f1 : ∀ x : ({f1}ᶜ : Set (Fin n)), x ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) ↔ x.1 = f2 ∨ x.1 = f2' := by
    have hf1E : f1 ∈ pE G := by
      obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG ⟨f1, hf1_mem⟩
      rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
    have hfv := flanks_of_card_in_pE (by omega) IG hIG hconnG hf1E
    intro x; rw [hfv.1, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF1G_eq, hF2G_eq, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun h => by rcases h with h1 | h2; exact (x.2 h1).elim; exact h2, fun h => Or.inr h⟩
  have hflH_g1 : ∀ y : ({g1}ᶜ : Set (Fin n)), y ∈ pFlankVerts (H.induce ({g1}ᶜ : Set (Fin n))) ↔ y.1 = g2 ∨ y.1 = g2' := by
    have hg1E : g1 ∈ pE H := by
      obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IH hIH hconnH ⟨g1, hg1_mem⟩
      rw [hF1H_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
    have hfv := flanks_of_card_in_pE (by omega) IH hIH hconnH hg1E
    intro y; rw [hfv.1, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF1H_eq, hF2H_eq, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun h => by rcases h with h1 | h2; exact (y.2 h1).elim; exact h2, fun h => Or.inr h⟩
  have hφ1_f2 : (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 = g2 ∨ (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 = g2' :=
    (hflH_g1 _).mp ((mem_pFlankVerts_iso φ1 _).mp ((hflG_f1 _).mpr (Or.inl rfl)))
  have hφ1_f2' : (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 = g2 ∨ (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 = g2' :=
    (hflH_g1 _).mp ((mem_pFlankVerts_iso φ1 _).mp ((hflG_f1 _).mpr (Or.inr rfl)))
  have hφ1_ne : (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 ≠ (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 := fun h =>
    hfne (congrArg Subtype.val (φ1.injective (Subtype.ext h)))
  have hadj2 : G.Adj f2 f2' ↔ H.Adj g2 g2' := by
    have h := φ1.map_rel_iff (a := ⟨f2, hf1_ne_f2.symm⟩) (b := ⟨f2', hf1_ne_f2'.symm⟩)
    rcases hφ1_f2 with h1 | h1 <;> rcases hφ1_f2' with h2 | h2
    · exact (hφ1_ne (h1.trans h2.symm)).elim
    · exact (by change H.Adj (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 ↔ G.Adj f2 f2' at h; rw [h1, h2] at h; exact h.symm)
    · exact (by change H.Adj (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 ↔ G.Adj f2 f2' at h; rw [h1, h2] at h; exact h.symm.trans ⟨Adj.symm, Adj.symm⟩)
    · exact (hφ1_ne (h1.trans h2.symm)).elim
  have hna_f1_f2 : ¬ G.Adj f1 f2 := fun ha => by
    have := (IG.hadj f1 f2).mp ha; have h1 := (mem_pF1 IG f1).mp hf1_mem w1G hw1GV
    have h2 := (mem_pF2 IG f2).mp hf2_mem w1G hw1GV; linarith [IG.hlr w1G]
  have hna_f1_f2' : ¬ G.Adj f1 f2' := fun ha => by
    have := (IG.hadj f1 f2').mp ha; have h1 := (mem_pF1 IG f1).mp hf1_mem w1G hw1GV
    have h2 := (mem_pF2 IG f2').mp hf2'_mem w1G hw1GV; linarith [IG.hlr w1G]
  have hna_g1_g2 : ¬ H.Adj g1 g2 := fun ha => by
    have := (IH.hadj g1 g2).mp ha; have h1 := (mem_pF1 IH g1).mp hg1_mem w1H hw1HV
    have h2 := (mem_pF2 IH g2).mp hg2_mem w1H hw1HV; linarith [IH.hlr w1H]
  have hna_g1_g2' : ¬ H.Adj g1 g2' := fun ha => by
    have := (IH.hadj g1 g2').mp ha; have h1 := (mem_pF1 IH g1).mp hg1_mem w1H hw1HV
    have h2 := (mem_pF2 IH g2').mp hg2'_mem w1H hw1HV; linarith [IH.hlr w1H]
  have hdeg2 : G.degree f2 = H.degree g2 := by
    have hdG2 : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨f2, hf1_ne_f2.symm⟩ = G.degree f2 := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_f1_f2]
    have hdG2' : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨f2', hf1_ne_f2'.symm⟩ = G.degree f2' := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_f1_f2']
    have hdH2 : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨g2, hg1_ne_g2.symm⟩ = H.degree g2 := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_g1_g2]
    have hdH2' : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨g2', hg1_ne_g2'.symm⟩ = H.degree g2' := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_g1_g2']
    have hdeg2' : G.degree f2' = H.degree g2' := by rw [← hσf2']; exact hdeg f2'
    rcases hφ1_f2 with h1 | h1
    · have hdeq := φ1.degree_eq ⟨f2, hf1_ne_f2.symm⟩
      have heq : φ1 ⟨f2, hf1_ne_f2.symm⟩ = ⟨g2, hg1_ne_g2.symm⟩ := Subtype.ext h1
      rw [heq, hdG2, hdH2] at hdeq; exact hdeq.symm
    · have h2 : (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 = g2 := hφ1_f2'.resolve_right (fun h => hφ1_ne (h1.trans h.symm))
      have hdeq1 := φ1.degree_eq ⟨f2, hf1_ne_f2.symm⟩
      have hdeq2 := φ1.degree_eq ⟨f2', hf1_ne_f2'.symm⟩
      rw [show φ1 ⟨f2, hf1_ne_f2.symm⟩ = ⟨g2', hg1_ne_g2'.symm⟩ from Subtype.ext h1, hdG2, hdH2'] at hdeq1
      rw [show φ1 ⟨f2', hf1_ne_f2'.symm⟩ = ⟨g2, hg1_ne_g2.symm⟩ from Subtype.ext h2, hdG2', hdH2] at hdeq2
      omega
  -- Check where φ2' maps f2!
  have cutsG := case4b_del_f2'_cuts hn IG hIG hconnG hF1G_eq hF2G_eq hfne hf2'E hsubG htw2G hw1GV hw1G_min hw2GV hw2G_max
  have cutsH := case4b_del_f2'_cuts hn IH hIH hconnH hF1H_eq hF2H_eq hgne hg2'E hsubH htw2H hw1HV hw1H_min hw2HV hw2H_max
  have hφ2'_f2 : (φ2' ⟨f2, hfne⟩).1 = g1 ∨ (φ2' ⟨f2, hfne⟩).1 = g2 :=
    (cutsH.1 _).mp ((mem_pFlankVerts_iso φ2' _).mp ((cutsG.1 _).mpr (Or.inr rfl)))
  rcases hφ2'_f2 with hswap | haligned
  swap
  · -- ALIGNED CASE: (φ2' ⟨f2, hfne⟩).1 = g2 ⇒ immediate via reconst_case4_of_aligned_card!
    exact reconst_case4_of_aligned_card hn IG IH hfne hgne hF2G_eq hF2H_eq hsubG hsubH hadj2 hdeg2
      (fun d => by rw [← hσf2']; exact hnbdeg f2' d) φ2' haligned
  · -- ORIENTATION-REVERSING CASE: (φ2' ⟨f2, hfne⟩).1 = g1 and (φ2' ⟨f1, hf1_ne_f2'⟩).1 = g2!
    have hφ2'_f1 : (φ2' ⟨f1, hf1_ne_f2'⟩).1 = g2 := by
      have h := (cutsH.1 (φ2' ⟨f1, hf1_ne_f2'⟩)).mp ((mem_pFlankVerts_iso φ2' ⟨f1, hf1_ne_f2'⟩).mp ((cutsG.1 ⟨f1, hf1_ne_f2'⟩).mpr (Or.inl rfl)))
      exact h.resolve_left (fun heq => hf1_ne_f2 (congrArg Subtype.val (φ2'.injective (Subtype.ext (heq.trans hswap.symm)))))
    -- Step 1: Adjust φ1 to φ1' : G - f1 ≃g H - g1 with (φ1' ⟨f2', hf1_ne_f2'.symm⟩).1 = g2'!
    obtain ⟨φ1', hφ1'_f2'⟩ : ∃ ψ : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)),
        (ψ ⟨f2', hf1_ne_f2'.symm⟩).1 = g2' := by
      rcases hφ1_f2' with h2 | h2'
      · -- φ1 f2' = g2 ⇒ H.degree g2' = H.degree g2 ⇒ g2, g2' are true/false twins in H - g1!
        have hdeg_g2_eq : H.degree g2' = H.degree g2 := by
          have hdeq := φ1.degree_eq ⟨f2', hf1_ne_f2'.symm⟩
          have hdG2' : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨f2', hf1_ne_f2'.symm⟩ = G.degree f2' := by
            rw [degree_induce_compl]; dsimp only; rw [if_neg hna_f1_f2']
          have hdH2 : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨g2, hg1_ne_g2.symm⟩ = H.degree g2 := by
            rw [degree_induce_compl]; dsimp only; rw [if_neg hna_g1_g2]
          rw [show φ1 ⟨f2', hf1_ne_f2'.symm⟩ = ⟨g2, hg1_ne_g2.symm⟩ from Subtype.ext h2, hdG2', hdH2] at hdeq
          have hdeg2' : G.degree f2' = H.degree g2' := by rw [← hσf2']; exact hdeg f2'
          omega
        -- Hence ∀ w ≠ g2, w ≠ g2', H.Adj g2' w ↔ H.Adj g2 w!
        have htwin_g2 : ∀ w : Fin n, w ≠ g2 → w ≠ g2' → (H.Adj g2' w ↔ H.Adj g2 w) := by
          have hsub : (H.neighborFinset g2').erase g2 ⊆ (H.neighborFinset g2).erase g2' := by
            intro w hw; obtain ⟨hw2, hwN⟩ := Finset.mem_erase.mp hw
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
            exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH w hw2 hadj)⟩
          have hcard : ((H.neighborFinset g2).erase g2').card ≤ ((H.neighborFinset g2').erase g2).card := by
            by_cases ha : H.Adj g2 g2'
            · rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
            · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                  Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
          have heq := Finset.eq_of_subset_of_card_le hsub hcard
          intro w hw2 hw2'
          have hmem : w ∈ (H.neighborFinset g2').erase g2 ↔ w ∈ (H.neighborFinset g2).erase g2' := by rw [heq]
          simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hw2, hw2', true_and, ne_eq, not_false_eq_true] at hmem
          exact hmem
        let a0 : ({g1}ᶜ : Set (Fin n)) := ⟨g2, hg1_ne_g2.symm⟩
        let b0 : ({g1}ᶜ : Set (Fin n)) := ⟨g2', hg1_ne_g2'.symm⟩
        let sw : H.induce ({g1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)) :=
          { toEquiv := Equiv.swap a0 b0
            map_rel_iff' := fun {x y} => by
              change H.Adj (Equiv.swap a0 b0 x).1 (Equiv.swap a0 b0 y).1 ↔ H.Adj x.1 y.1
              by_cases hx0 : x = a0
              · subst x; rw [Equiv.swap_apply_left]
                by_cases hy0 : y = a0
                · subst y; rw [Equiv.swap_apply_left]; simp
                · by_cases hy1 : y = b0
                  · subst y; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
                  · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1]
                    exact htwin_g2 y.1 (fun h => hy0 (Subtype.ext h)) (fun h => hy1 (Subtype.ext h))
              · by_cases hx1 : x = b0
                · subst x; rw [Equiv.swap_apply_right]
                  by_cases hy0 : y = a0
                  · subst y; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
                  · by_cases hy1 : y = b0
                    · subst y; rw [Equiv.swap_apply_right]; simp
                    · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1]
                      exact (htwin_g2 y.1 (fun h => hy0 (Subtype.ext h)) (fun h => hy1 (Subtype.ext h))).symm
                · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
                  by_cases hy0 : y = a0
                  · subst y; rw [Equiv.swap_apply_left]
                    have h := htwin_g2 x.1 (fun h => hx0 (Subtype.ext h)) (fun h => hx1 (Subtype.ext h))
                    exact ⟨fun ha => (h.mp ha.symm).symm, fun ha => (h.mpr ha.symm).symm⟩
                  · by_cases hy1 : y = b0
                    · subst y; rw [Equiv.swap_apply_right]
                      have h := htwin_g2 x.1 (fun h => hx0 (Subtype.ext h)) (fun h => hx1 (Subtype.ext h))
                      exact ⟨fun ha => (h.mpr ha.symm).symm, fun ha => (h.mp ha.symm).symm⟩
                    · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1] }
        refine ⟨φ1.trans sw, ?_⟩
        change (Equiv.swap a0 b0 (φ1 ⟨f2', hf1_ne_f2'.symm⟩)).1 = g2'
        rw [show φ1 ⟨f2', hf1_ne_f2'.symm⟩ = a0 from Subtype.ext h2, Equiv.swap_apply_left]
      · exact ⟨φ1, h2'⟩
    -- Step 2: AnnotIso on A2 from case4b5b_A2_annot!
    have hAnnA2 := case4b5b_A2_annot hn IG hIG IH hIH hconnG hconnH hF1G_eq hF1H_eq
      ⟨f2, hf2_mem⟩ ⟨g2, hg2_mem⟩ htw2G htw2H hw2GV hw2G_max hw2HV hw2H_max
      (fun d => by rw [← hσf1]; exact hnbdeg f1 d) φ1'
    -- Step 3: Build AnnotIso on B2 via 3-step chain φ2' ∘ (φ1')⁻¹ ∘ φ2'!
    let A2G := Finset.univ.filter (fun v : Fin n => IG.l w2G ≤ IG.l v)
    let C2G := Finset.univ.filter (fun v : Fin n => IG.l v < IG.l w2G ∧ IG.l w2G ≤ IG.r v)
    let B2G := Finset.univ.filter (fun v : Fin n => IG.r v < IG.l w2G)
    let A2H := Finset.univ.filter (fun v : Fin n => IH.l w2H ≤ IH.l v)
    let C2H := Finset.univ.filter (fun v : Fin n => IH.l v < IH.l w2H ∧ IH.l w2H ≤ IH.r v)
    let B2H := Finset.univ.filter (fun v : Fin n => IH.r v < IH.l w2H)
    let A1G := Finset.univ.filter (fun v : Fin n => IG.r v ≤ IG.r w1G)
    let C1G := Finset.univ.filter (fun v : Fin n => IG.l v ≤ IG.r w1G ∧ IG.r w1G < IG.r v)
    let B1G := Finset.univ.filter (fun v : Fin n => IG.r w1G < IG.l v)
    let A1H := Finset.univ.filter (fun v : Fin n => IH.r v ≤ IH.r w1H)
    let C1H := Finset.univ.filter (fun v : Fin n => IH.l v ≤ IH.r w1H ∧ IH.r w1H < IH.r v)
    let B1H := Finset.univ.filter (fun v : Fin n => IH.r w1H < IH.l v)
    have pG := case4b5b_right_cut_props hn IG hIG hconnG hF1G_eq ⟨f2, hf2_mem⟩ htw2G hw2GV hw2G_max
    have pH := case4b5b_right_cut_props hn IH hIH hconnH hF1H_eq ⟨g2, hg2_mem⟩ htw2H hw2HV hw2H_max
    have qG := case4b_del_f1_W1 hn IG hIG hconnG hF1G_eq hF2G_eq hw1GV hw1G_min
    have qH := case4b_del_f1_W1 hn IH hIH hconnH hF1H_eq hF2H_eq hw1HV hw1H_min
    have hw1G_ne_f2' : w1G ≠ f2' := fun h => by have := (mem_pF2 IG f2').mp hf2'_mem w1G hw1GV; rw [h] at this; linarith [IG.hlr f2']
    have hw2G_ne_f2' : w2G ≠ f2' := fun h => by have := (mem_pF2 IG f2').mp hf2'_mem w2G hw2GV; rw [h] at this; linarith [IG.hlr f2']
    have hw1H_ne_g2' : w1H ≠ g2' := fun h => by have := (mem_pF2 IH g2').mp hg2'_mem w1H hw1HV; rw [h] at this; linarith [IH.hlr g2']
    have hw2H_ne_g2' : w2H ≠ g2' := fun h => by have := (mem_pF2 IH g2').mp hg2'_mem w2H hw2HV; rw [h] at this; linarith [IH.hlr g2']
    have hw1G_ne_f1 : w1G ≠ f1 := fun h => by have := (mem_pF1 IG f1).mp hf1_mem w1G hw1GV; rw [h] at this; linarith [IG.hlr f1]
    have hw1H_ne_g1 : w1H ≠ g1 := fun h => by have := (mem_pF1 IH g1).mp hg1_mem w1H hw1HV; rw [h] at this; linarith [IH.hlr g1]
    -- Show φ2' maps w2G to W1H-class and w1G to W2H-class!
    have hφ2'_w2G : (φ2' ⟨w2G, hw2G_ne_f2'⟩).1 ∈ pVmax H ∧ IH.l (φ2' ⟨w2G, hw2G_ne_f2'⟩).1 = IH.l w1H := by
      rw [cutsH.2.2.1 (φ2' ⟨w2G, hw2G_ne_f2'⟩)]
      have hwG := (cutsG.2.1 ⟨w2G, hw2G_ne_f2'⟩).mp ⟨hw2GV, rfl⟩
      refine ⟨(mem_pVmax_iso φ2' _).mp hwG.1, fun y hyNot heqv => ?_⟩
      have hxNot : φ2'.symm y ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w2G, hw2G_ne_f2'⟩ := fun h =>
        hyNot (by have := (mem_pClosedNbhd_iso φ2' ⟨w2G, hw2G_ne_f2'⟩ (φ2'.symm y)).mp h; simpa using this)
      have hf2_eq : φ2'.symm ⟨g1, hg1_ne_g2'⟩ = ⟨f2, hfne⟩ := by
        apply φ2'.injective; rw [φ2'.apply_symm_apply]; exact Subtype.ext hswap.symm
      have heqv' : pSideEqv (G.induce ({f2'}ᶜ : Set (Fin n))) {⟨w2G, hw2G_ne_f2'⟩} (φ2'.symm y) ⟨f2, hfne⟩ := by
        rw [← hf2_eq]
        have h1 := (pSideEqv_iso φ2' {⟨w2G, hw2G_ne_f2'⟩} (φ2'.symm y) (φ2'.symm ⟨g1, hg1_ne_g2'⟩)).mpr
        apply h1; rw [Finset.image_singleton, φ2'.apply_symm_apply, φ2'.apply_symm_apply]; exact heqv
      have hx_eq := hwG.2 (φ2'.symm y) hxNot heqv'
      have : y = φ2' ⟨f2, hfne⟩ := by rw [← φ2'.apply_symm_apply y]; congr 1; exact Subtype.ext hx_eq
      rw [this]; exact hswap
    have hφ2'_w1G : (φ2' ⟨w1G, hw1G_ne_f2'⟩).1 ∈ pVmax H ∧ IH.r (φ2' ⟨w1G, hw1G_ne_f2'⟩).1 = IH.r w2H := by
      rw [cutsH.2.1 (φ2' ⟨w1G, hw1G_ne_f2'⟩)]
      have hwG := (cutsG.2.2.1 ⟨w1G, hw1G_ne_f2'⟩).mp ⟨hw1GV, rfl⟩
      refine ⟨(mem_pVmax_iso φ2' _).mp hwG.1, fun y hyNot heqv => ?_⟩
      have hxNot : φ2'.symm y ∉ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w1G, hw1G_ne_f2'⟩ := fun h =>
        hyNot (by have := (mem_pClosedNbhd_iso φ2' ⟨w1G, hw1G_ne_f2'⟩ (φ2'.symm y)).mp h; simpa using this)
      have hf1_eq : φ2'.symm ⟨g2, hgne⟩ = ⟨f1, hf1_ne_f2'⟩ := by
        apply φ2'.injective; rw [φ2'.apply_symm_apply]; exact Subtype.ext hφ2'_f1.symm
      have heqv' : pSideEqv (G.induce ({f2'}ᶜ : Set (Fin n))) {⟨w1G, hw1G_ne_f2'⟩} (φ2'.symm y) ⟨f1, hf1_ne_f2'⟩ := by
        rw [← hf1_eq]
        have h1 := (pSideEqv_iso φ2' {⟨w1G, hw1G_ne_f2'⟩} (φ2'.symm y) (φ2'.symm ⟨g2, hgne⟩)).mpr
        apply h1; rw [Finset.image_singleton, φ2'.apply_symm_apply, φ2'.apply_symm_apply]; exact heqv
      have hx_eq := hwG.2 (φ2'.symm y) hxNot heqv'
      have : y = φ2' ⟨f1, hf1_ne_f2'⟩ := by rw [← φ2'.apply_symm_apply y]; congr 1; exact Subtype.ext hx_eq
      rw [this]; exact hφ2'_f1
    -- Show φ1' maps w1G to W1H-class!
    have hφ1'_w1G : (φ1' ⟨w1G, hw1G_ne_f1⟩).1 ∈ pVmax H ∧ IH.l (φ1' ⟨w1G, hw1G_ne_f1⟩).1 = IH.l w1H := by
      rw [qH.1 (φ1' ⟨w1G, hw1G_ne_f1⟩)]
      have hwG := (qG.1 ⟨w1G, hw1G_ne_f1⟩).mp ⟨hw1GV, rfl⟩
      refine ⟨(mem_pVmax_iso φ1' _).mp hwG.1, fun y hyNot f hfFl => ?_⟩
      have hxNot : φ1'.symm y ∉ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w1G, hw1G_ne_f1⟩ := fun h =>
        hyNot (by have := (mem_pClosedNbhd_iso φ1' ⟨w1G, hw1G_ne_f1⟩ (φ1'.symm y)).mp h; simpa using this)
      have hfFl' : φ1'.symm f ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
        (mem_pFlankVerts_iso φ1' (φ1'.symm f)).mpr (by simpa using hfFl)
      have heqv := hwG.2 (φ1'.symm y) hxNot (φ1'.symm f) hfFl'
      have h1 := (pSideEqv_iso φ1' {⟨w1G, hw1G_ne_f1⟩} (φ1'.symm y) (φ1'.symm f)).mp heqv
      simpa using h1
    -- Closed neighborhood equalities for twin Vmax vertices!
    have hNw1H_φ2' : pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) (φ2' ⟨w2G, hw2G_ne_f2'⟩) =
        pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) ⟨w1H, hw1H_ne_g2'⟩ := by
      have htw := (tidy_vmax_twin_endpoints IH hIH hφ2'_w2G.1 hw1HV).2.1 hφ2'_w2G.2
      ext y; simp only [mem_pClosedNbhd, Subtype.ext_iff]
      have h1 : y.1 ∈ pClosedNbhd H (φ2' ⟨w2G, hw2G_ne_f2'⟩).1 ↔ y.1 ∈ pClosedNbhd H w1H := by rw [htw]
      simp only [mem_pClosedNbhd] at h1; exact h1
    have hNw2H_φ2' : pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) (φ2' ⟨w1G, hw1G_ne_f2'⟩) =
        pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) ⟨w2H, hw2H_ne_g2'⟩ := by
      have htw := (tidy_vmax_twin_endpoints IH hIH hφ2'_w1G.1 hw2HV).1 hφ2'_w1G.2
      ext y; simp only [mem_pClosedNbhd, Subtype.ext_iff]
      have h1 : y.1 ∈ pClosedNbhd H (φ2' ⟨w1G, hw1G_ne_f2'⟩).1 ↔ y.1 ∈ pClosedNbhd H w2H := by rw [htw]
      simp only [mem_pClosedNbhd] at h1; exact h1
    have hNw1H_φ1' : pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) (φ1' ⟨w1G, hw1G_ne_f1⟩) =
        pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) ⟨w1H, hw1H_ne_g1⟩ := by
      have htw := (tidy_vmax_twin_endpoints IH hIH hφ1'_w1G.1 hw1HV).2.1 hφ1'_w1G.2
      ext y; simp only [mem_pClosedNbhd, Subtype.ext_iff]
      have h1 : y.1 ∈ pClosedNbhd H (φ1' ⟨w1G, hw1G_ne_f1⟩).1 ↔ y.1 ∈ pClosedNbhd H w1H := by rw [htw]
      simp only [mem_pClosedNbhd] at h1; exact h1
    -- Map sets under φ2' and φ1'!
    have hφ2'_A2_A1 : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ A2G ↔ (φ2' x).1 ∈ A1H := by
      intro x; rw [cutsG.2.2.2.1 x, cutsH.2.2.2.2 (φ2' x), ← hNw1H_φ2']
      constructor
      · intro hsub y hy
        have hx := (mem_pClosedNbhd_iso φ2' x (φ2'.symm y)).mpr (by simpa using hy)
        rcases hsub (φ2'.symm y) hx with h1 | h2
        · left; have := (mem_pClosedNbhd_iso φ2' ⟨w2G, hw2G_ne_f2'⟩ (φ2'.symm y)).mp h1; simpa using this
        · right; have : y = φ2' ⟨f2, hfne⟩ := by rw [← φ2'.apply_symm_apply y]; congr 1; exact Subtype.ext h2
          rw [this]; exact hswap
      · intro hsub z hz
        rcases hsub (φ2' z) ((mem_pClosedNbhd_iso φ2' x z).mp hz) with h1 | h2
        · left; exact (mem_pClosedNbhd_iso φ2' ⟨w2G, hw2G_ne_f2'⟩ z).mpr h1
        · right; exact congrArg Subtype.val (φ2'.injective (Subtype.ext (h2.trans hswap.symm)))
    have hφ2'_C2_C1 : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ C2G ↔ (φ2' x).1 ∈ C1H := by
      intro x; rw [pG.2.2.2.2.2.2.2.1 x.1, qH.2.2.1 (φ2' x).1, hφ2'_A2_A1 x]
      refine and_congr ?_ Iff.rfl
      have h1 : x.1 ∈ pClosedNbhd G w2G ↔ x ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w2G, hw2G_ne_f2'⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      have h2 : (φ2' x).1 ∈ pClosedNbhd H w1H ↔ φ2' x ∈ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) ⟨w1H, hw1H_ne_g2'⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      rw [h1, h2, ← hNw1H_φ2']; exact mem_pClosedNbhd_iso φ2' ⟨w2G, hw2G_ne_f2'⟩ x
    have hφ2'_B2_B1 : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ B2G ↔ (φ2' x).1 ∈ B1H := by
      intro x
      have hpartG : ∀ v : Fin n, v ∈ B2G ↔ v ∉ A2G ∧ v ∉ C2G := fun v => by
        simp only [B2G, A2G, C2G, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact ⟨by linarith [IG.hlr v], fun h' => by linarith⟩
        · rintro ⟨h1, h2⟩; push Not at h1 h2; exact h2 (by linarith)
      have hpartH : ∀ v : Fin n, v ∈ B1H ↔ v ∉ A1H ∧ v ∉ C1H := fun v => by
        simp only [B1H, A1H, C1H, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact ⟨by linarith [IH.hlr v], fun h' => by linarith⟩
        · rintro ⟨h1, h2⟩; push Not at h1 h2; by_contra hle; push Not at hle; linarith [h2 hle]
      rw [hpartG, hpartH, hφ2'_A2_A1 x, hφ2'_C2_C1 x]
    have hφ2'_A1_A2 : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ A1G ↔ (φ2' x).1 ∈ A2H := by
      intro x; rw [cutsG.2.2.2.2 x, cutsH.2.2.2.1 (φ2' x), ← hNw2H_φ2']
      constructor
      · intro hsub y hy
        have hx := (mem_pClosedNbhd_iso φ2' x (φ2'.symm y)).mpr (by simpa using hy)
        rcases hsub (φ2'.symm y) hx with h1 | h2
        · left; have := (mem_pClosedNbhd_iso φ2' ⟨w1G, hw1G_ne_f2'⟩ (φ2'.symm y)).mp h1; simpa using this
        · right; have : y = φ2' ⟨f1, hf1_ne_f2'⟩ := by rw [← φ2'.apply_symm_apply y]; congr 1; exact Subtype.ext h2
          rw [this]; exact hφ2'_f1
      · intro hsub z hz
        rcases hsub (φ2' z) ((mem_pClosedNbhd_iso φ2' x z).mp hz) with h1 | h2
        · left; exact (mem_pClosedNbhd_iso φ2' ⟨w1G, hw1G_ne_f2'⟩ z).mpr h1
        · right; exact congrArg Subtype.val (φ2'.injective (Subtype.ext (h2.trans hφ2'_f1.symm)))
    have hφ2'_C1_C2 : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ C1G ↔ (φ2' x).1 ∈ C2H := by
      intro x; rw [qG.2.2.1 x.1, pH.2.2.2.2.2.2.2.1 (φ2' x).1, hφ2'_A1_A2 x]
      refine and_congr ?_ Iff.rfl
      have h1 : x.1 ∈ pClosedNbhd G w1G ↔ x ∈ pClosedNbhd (G.induce ({f2'}ᶜ : Set (Fin n))) ⟨w1G, hw1G_ne_f2'⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      have h2 : (φ2' x).1 ∈ pClosedNbhd H w2H ↔ φ2' x ∈ pClosedNbhd (H.induce ({g2'}ᶜ : Set (Fin n))) ⟨w2H, hw2H_ne_g2'⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      rw [h1, h2, ← hNw2H_φ2']; exact mem_pClosedNbhd_iso φ2' ⟨w1G, hw1G_ne_f2'⟩ x
    have hφ2'_B1_B2 : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ B1G ↔ (φ2' x).1 ∈ B2H := by
      intro x
      have hpartG : ∀ v : Fin n, v ∈ B1G ↔ v ∉ A1G ∧ v ∉ C1G := fun v => by
        simp only [B1G, A1G, C1G, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact ⟨by linarith [IG.hlr v], fun h' => by linarith⟩
        · rintro ⟨h1, h2⟩; push Not at h1 h2; by_contra hle; push Not at hle; linarith [h2 hle]
      have hpartH : ∀ v : Fin n, v ∈ B2H ↔ v ∉ A2H ∧ v ∉ C2H := fun v => by
        simp only [B2H, A2H, C2H, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact ⟨by linarith [IH.hlr v], fun h' => by linarith⟩
        · rintro ⟨h1, h2⟩; push Not at h1 h2; exact h2 (by linarith)
      rw [hpartG, hpartH, hφ2'_A1_A2 x, hφ2'_C1_C2 x]
    have hφ1'_A1 : ∀ x : ({f1}ᶜ : Set (Fin n)), x.1 ∈ A1G ↔ (φ1' x).1 ∈ A1H := by
      intro x; rw [qG.2.1 x.1 x.2, qH.2.1 (φ1' x).1 (φ1' x).2, ← hNw1H_φ1']
      constructor
      · intro hsub y hy
        have h1 := (mem_pClosedNbhd_iso φ1' ⟨w1G, hw1G_ne_f1⟩ (φ1'.symm y)).mp
          (hsub ((mem_pClosedNbhd_iso φ1' x (φ1'.symm y)).mpr (by simpa using hy)))
        simpa using h1
      · intro hsub z hz
        exact (mem_pClosedNbhd_iso φ1' ⟨w1G, hw1G_ne_f1⟩ z).mpr (hsub ((mem_pClosedNbhd_iso φ1' x z).mp hz))
    have hφ1'_C1 : ∀ x : ({f1}ᶜ : Set (Fin n)), x.1 ∈ C1G ↔ (φ1' x).1 ∈ C1H := by
      intro x; rw [qG.2.2.1 x.1, qH.2.2.1 (φ1' x).1, hφ1'_A1 x]
      refine and_congr ?_ Iff.rfl
      have h1 : x.1 ∈ pClosedNbhd G w1G ↔ x ∈ pClosedNbhd (G.induce ({f1}ᶜ : Set (Fin n))) ⟨w1G, hw1G_ne_f1⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      have h2 : (φ1' x).1 ∈ pClosedNbhd H w1H ↔ φ1' x ∈ pClosedNbhd (H.induce ({g1}ᶜ : Set (Fin n))) ⟨w1H, hw1H_ne_g1⟩ := by
        simp only [mem_pClosedNbhd, Subtype.ext_iff]; rfl
      rw [h1, h2, ← hNw1H_φ1']; exact mem_pClosedNbhd_iso φ1' ⟨w1G, hw1G_ne_f1⟩ x
    have hφ1'_B1 : ∀ x : ({f1}ᶜ : Set (Fin n)), x.1 ∈ B1G ↔ (φ1' x).1 ∈ B1H := by
      intro x
      have hpartG : ∀ v : Fin n, v ∈ B1G ↔ v ∉ A1G ∧ v ∉ C1G := fun v => by
        simp only [B1G, A1G, C1G, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact ⟨by linarith [IG.hlr v], fun h' => by linarith⟩
        · rintro ⟨h1, h2⟩; push Not at h1 h2; by_contra hle; push Not at hle; linarith [h2 hle]
      have hpartH : ∀ v : Fin n, v ∈ B1H ↔ v ∉ A1H ∧ v ∉ C1H := fun v => by
        simp only [B1H, A1H, C1H, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact ⟨by linarith [IH.hlr v], fun h' => by linarith⟩
        · rintro ⟨h1, h2⟩; push Not at h1 h2; by_contra hle; push Not at hle; linarith [h2 hle]
      rw [hpartG, hpartH, hφ1'_A1 x, hφ1'_C1 x]
    -- Build the 3-step bijection e := (B2G ∪ C2G) ≃ ((B1H \ {g2'}) ∪ C1H) ≃ ((B1G \ {f2'}) ∪ C1G) ≃ (B2H ∪ C2H)!
    have hBC2G_not_f2' : ∀ x : Fin n, x ∈ B2G ∪ C2G → x ≠ f2' := fun x hx h => by
      rw [h] at hx
      have hf2'A : f2' ∈ A2G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (mem_pF2 IG f2').mp hf2'_mem w2G hw2GV; linarith [IG.hlr w2G]⟩
      rcases Finset.mem_union.mp hx with hB | hC
      · exact Finset.disjoint_left.mp pG.1.2.2.1 hf2'A hB
      · exact Finset.disjoint_left.mp pG.1.1 hf2'A hC
    have hBC2H_not_g2' : ∀ y : Fin n, y ∈ B2H ∪ C2H → y ≠ g2' := fun y hy h => by
      rw [h] at hy
      have hg2'A : g2' ∈ A2H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (mem_pF2 IH g2').mp hg2'_mem w2H hw2HV; linarith [IH.hlr w2H]⟩
      rcases Finset.mem_union.mp hy with hB | hC
      · exact Finset.disjoint_left.mp pH.1.2.2.1 hg2'A hB
      · exact Finset.disjoint_left.mp pH.1.1 hg2'A hC
    have hBC1G_not_f1 : ∀ x : Fin n, x ∈ B1G.erase f2' ∪ C1G → x ≠ f1 := fun x hx => by
      rcases Finset.mem_union.mp hx with hB | hC
      · exact qG.2.2.2.2.1 x (Finset.mem_erase.mp hB).2
      · exact (qG.2.2.2.1 x hC).1
    have hBC1G_not_f2' : ∀ x : Fin n, x ∈ B1G.erase f2' ∪ C1G → x ≠ f2' := fun x hx => by
      rcases Finset.mem_union.mp hx with hB | hC
      · exact (Finset.mem_erase.mp hB).1
      · exact (qG.2.2.2.1 x hC).2.2
    have hBC1H_not_g1 : ∀ y : Fin n, y ∈ B1H.erase g2' ∪ C1H → y ≠ g1 := fun y hy => by
      rcases Finset.mem_union.mp hy with hB | hC
      · exact qH.2.2.2.2.1 y (Finset.mem_erase.mp hB).2
      · exact (qH.2.2.2.1 y hC).1
    have hBC1H_not_g2' : ∀ y : Fin n, y ∈ B1H.erase g2' ∪ C1H → y ≠ g2' := fun y hy => by
      rcases Finset.mem_union.mp hy with hB | hC
      · exact (Finset.mem_erase.mp hB).1
      · exact (qH.2.2.2.1 y hC).2.2
    let e1 : {x : Fin n // x ∈ B2G ∪ C2G} ≃ {y : Fin n // y ∈ B1H.erase g2' ∪ C1H} :=
      { toFun := fun x => ⟨(φ2' ⟨x.1, hBC2G_not_f2' x.1 x.2⟩).1, by
          rcases Finset.mem_union.mp x.2 with hB | hC
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(φ2' _).2, (hφ2'_B2_B1 _).mp hB⟩)
          · exact Finset.mem_union_right _ ((hφ2'_C2_C1 _).mp hC)⟩
        invFun := fun y => ⟨(φ2'.symm ⟨y.1, hBC1H_not_g2' y.1 y.2⟩).1, by
          rcases Finset.mem_union.mp y.2 with hB | hC
          · exact Finset.mem_union_left _ ((hφ2'_B2_B1 (φ2'.symm ⟨y.1, _⟩)).mpr (by simpa using (Finset.mem_erase.mp hB).2))
          · exact Finset.mem_union_right _ ((hφ2'_C2_C1 (φ2'.symm ⟨y.1, _⟩)).mpr (by simpa using hC))⟩
        left_inv := fun x => Subtype.ext (by change (φ2'.symm (φ2' ⟨x.1, hBC2G_not_f2' x.1 x.2⟩)).1 = x.1; rw [φ2'.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by change (φ2' (φ2'.symm ⟨y.1, hBC1H_not_g2' y.1 y.2⟩)).1 = y.1; rw [φ2'.apply_symm_apply]) }
    let e2 : {y : Fin n // y ∈ B1H.erase g2' ∪ C1H} ≃ {x : Fin n // x ∈ B1G.erase f2' ∪ C1G} :=
      { toFun := fun y => ⟨(φ1'.symm ⟨y.1, hBC1H_not_g1 y.1 y.2⟩).1, by
          rcases Finset.mem_union.mp y.2 with hB | hC
          · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, (hφ1'_B1 (φ1'.symm ⟨y.1, _⟩)).mpr (by simpa using (Finset.mem_erase.mp hB).2)⟩)
            intro heq
            have : (⟨y.1, hBC1H_not_g1 y.1 y.2⟩ : ({g1}ᶜ : Set (Fin n))) = φ1' ⟨f2', hf1_ne_f2'.symm⟩ := by
              rw [← φ1'.apply_symm_apply ⟨y.1, hBC1H_not_g1 y.1 y.2⟩]; congr 1; exact Subtype.ext heq
            exact (Finset.mem_erase.mp hB).1 (congrArg Subtype.val this |>.trans hφ1'_f2')
          · exact Finset.mem_union_right _ ((hφ1'_C1 (φ1'.symm ⟨y.1, _⟩)).mpr (by simpa using hC))⟩
        invFun := fun x => ⟨(φ1' ⟨x.1, hBC1G_not_f1 x.1 x.2⟩).1, by
          rcases Finset.mem_union.mp x.2 with hB | hC
          · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, (hφ1'_B1 ⟨x.1, _⟩).mp (Finset.mem_erase.mp hB).2⟩)
            intro heq
            exact (Finset.mem_erase.mp hB).1 (congrArg Subtype.val (φ1'.injective (Subtype.ext (heq.trans hφ1'_f2'.symm))))
          · exact Finset.mem_union_right _ ((hφ1'_C1 ⟨x.1, _⟩).mp hC)⟩
        left_inv := fun y => Subtype.ext (by change (φ1' (φ1'.symm ⟨y.1, hBC1H_not_g1 y.1 y.2⟩)).1 = y.1; rw [φ1'.apply_symm_apply])
        right_inv := fun x => Subtype.ext (by change (φ1'.symm (φ1' ⟨x.1, hBC1G_not_f1 x.1 x.2⟩)).1 = x.1; rw [φ1'.symm_apply_apply]) }
    let e3 : {x : Fin n // x ∈ B1G.erase f2' ∪ C1G} ≃ {y : Fin n // y ∈ B2H ∪ C2H} :=
      { toFun := fun x => ⟨(φ2' ⟨x.1, hBC1G_not_f2' x.1 x.2⟩).1, by
          rcases Finset.mem_union.mp x.2 with hB | hC
          · exact Finset.mem_union_left _ ((hφ2'_B1_B2 _).mp (Finset.mem_erase.mp hB).2)
          · exact Finset.mem_union_right _ ((hφ2'_C1_C2 _).mp hC)⟩
        invFun := fun y => ⟨(φ2'.symm ⟨y.1, hBC2H_not_g2' y.1 y.2⟩).1, by
          rcases Finset.mem_union.mp y.2 with hB | hC
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(φ2'.symm _).2, (hφ2'_B1_B2 (φ2'.symm ⟨y.1, _⟩)).mpr (by simpa using hB)⟩)
          · exact Finset.mem_union_right _ ((hφ2'_C1_C2 (φ2'.symm ⟨y.1, _⟩)).mpr (by simpa using hC))⟩
        left_inv := fun x => Subtype.ext (by change (φ2'.symm (φ2' ⟨x.1, hBC1G_not_f2' x.1 x.2⟩)).1 = x.1; rw [φ2'.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by change (φ2' (φ2'.symm ⟨y.1, hBC2H_not_g2' y.1 y.2⟩)).1 = y.1; rw [φ2'.apply_symm_apply]) }
    have hAnnB2 : AnnotIso G H B2G C2G B2H C2H := by
      refine ⟨(e1.trans e2).trans e3, ?_, ?_, ?_⟩
      · intro x y
        have h1 : G.Adj x.1 y.1 ↔ H.Adj (e1 x).1 (e1 y).1 :=
          (φ2'.map_rel_iff (a := ⟨x.1, hBC2G_not_f2' x.1 x.2⟩) (b := ⟨y.1, hBC2G_not_f2' y.1 y.2⟩)).symm
        have h2 : H.Adj (e1 x).1 (e1 y).1 ↔ G.Adj (e2 (e1 x)).1 (e2 (e1 y)).1 :=
          (φ1'.symm.map_rel_iff (a := ⟨(e1 x).1, hBC1H_not_g1 _ (e1 x).2⟩) (b := ⟨(e1 y).1, hBC1H_not_g1 _ (e1 y).2⟩)).symm
        have h3 : G.Adj (e2 (e1 x)).1 (e2 (e1 y)).1 ↔ H.Adj (e3 (e2 (e1 x))).1 (e3 (e2 (e1 y))).1 :=
          (φ2'.map_rel_iff (a := ⟨(e2 (e1 x)).1, hBC1G_not_f2' _ (e2 (e1 x)).2⟩) (b := ⟨(e2 (e1 y)).1, hBC1G_not_f2' _ (e2 (e1 y)).2⟩)).symm
        exact h1.trans (h2.trans h3)
      · intro x
        have h1 : x.1 ∈ C2G ↔ (e1 x).1 ∈ C1H := hφ2'_C2_C1 ⟨x.1, hBC2G_not_f2' x.1 x.2⟩
        have h2 : (e1 x).1 ∈ C1H ↔ (e2 (e1 x)).1 ∈ C1G := by
          have := (hφ1'_C1 (φ1'.symm ⟨(e1 x).1, hBC1H_not_g1 _ (e1 x).2⟩)).symm; simpa [e2] using this
        have h3 : (e2 (e1 x)).1 ∈ C1G ↔ (e3 (e2 (e1 x))).1 ∈ C2H :=
          hφ2'_C1_C2 ⟨(e2 (e1 x)).1, hBC1G_not_f2' _ (e2 (e1 x)).2⟩
        exact h1.trans (h2.trans h3)
      · intro x hxC
        -- 7-step degree equality chain!
        let c1 := e1 x
        let c2 := e2 c1
        let c3 := e3 c2
        have hc1C : c1.1 ∈ C1H := (hφ2'_C2_C1 ⟨x.1, hBC2G_not_f2' x.1 x.2⟩).mp hxC
        have hc2C : c2.1 ∈ C1G := by
          have := (hφ1'_C1 (φ1'.symm ⟨c1.1, hBC1H_not_g1 c1.1 c1.2⟩)).mpr (by simpa using hc1C)
          exact this
        have hc3C : c3.1 ∈ C2H := (hφ2'_C1_C2 ⟨c2.1, hBC1G_not_f2' c2.1 c2.2⟩).mp hc2C
        -- (1) G.degree x.1 = deg_{G-f2'}(x)
        have h1 : G.degree x.1 = (G.induce ({f2'}ᶜ : Set (Fin n))).degree ⟨x.1, hBC2G_not_f2' x.1 x.2⟩ := by
          rw [degree_induce_compl]; dsimp only
          rw [if_neg (fun h => pG.2.2.2.2.1 x.1 hxC f2' hf2'_mem h.symm)]
        -- (2) deg_{G-f2'}(x) = deg_{H-g2'}(c1)
        have h2 : (G.induce ({f2'}ᶜ : Set (Fin n))).degree ⟨x.1, hBC2G_not_f2' x.1 x.2⟩ =
            (H.induce ({g2'}ᶜ : Set (Fin n))).degree ⟨c1.1, hBC1H_not_g2' c1.1 c1.2⟩ :=
          (φ2'.degree_eq ⟨x.1, hBC2G_not_f2' x.1 x.2⟩).symm
        -- (3) deg_{H-g2'}(c1) = deg_{G-f2'}(c2) (via φ1' preserving adj to f2'↔g2' and ¬Adj g1 c1, ¬Adj f1 c2!)
        have h3 : (H.induce ({g2'}ᶜ : Set (Fin n))).degree ⟨c1.1, hBC1H_not_g2' c1.1 c1.2⟩ =
            (G.induce ({f2'}ᶜ : Set (Fin n))).degree ⟨c2.1, hBC1G_not_f2' c2.1 c2.2⟩ := by
          have hdH : (H.induce ({g2'}ᶜ : Set (Fin n))).degree ⟨c1.1, hBC1H_not_g2' c1.1 c1.2⟩ =
              if H.Adj g2' c1.1 then H.degree c1.1 - 1 else H.degree c1.1 := by
            rw [degree_induce_compl]
          have hdG : (G.induce ({f2'}ᶜ : Set (Fin n))).degree ⟨c2.1, hBC1G_not_f2' c2.1 c2.2⟩ =
              if G.Adj f2' c2.1 then G.degree c2.1 - 1 else G.degree c2.1 := by
            rw [degree_induce_compl]
          have hd1_eq : H.degree c1.1 = G.degree c2.1 := by
            have hdeq := φ1'.symm.degree_eq ⟨c1.1, hBC1H_not_g1 c1.1 c1.2⟩
            have hH1 : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨c1.1, hBC1H_not_g1 c1.1 c1.2⟩ = H.degree c1.1 := by
              rw [degree_induce_compl]; dsimp only; rw [if_neg (qH.2.2.2.1 c1.1 hc1C).2.1]
            have hG1 : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨c2.1, hBC1G_not_f1 c2.1 c2.2⟩ = G.degree c2.1 := by
              rw [degree_induce_compl]; dsimp only; rw [if_neg (qG.2.2.2.1 c2.1 hc2C).2.1]
            have hc2_eq : φ1'.symm ⟨c1.1, hBC1H_not_g1 c1.1 c1.2⟩ = ⟨c2.1, hBC1G_not_f1 c2.1 c2.2⟩ := Subtype.ext rfl
            rw [hc2_eq, hH1, hG1] at hdeq; exact hdeq.symm
          have hadj_eq : H.Adj g2' c1.1 ↔ G.Adj f2' c2.1 := by
            have h := φ1'.map_rel_iff (a := ⟨f2', hf1_ne_f2'.symm⟩) (b := ⟨c2.1, hBC1G_not_f1 c2.1 c2.2⟩)
            have hc1_eq : φ1' ⟨c2.1, hBC1G_not_f1 c2.1 c2.2⟩ = ⟨c1.1, hBC1H_not_g1 c1.1 c1.2⟩ := by
              change φ1' (φ1'.symm ⟨c1.1, hBC1H_not_g1 c1.1 c1.2⟩) = _; exact φ1'.apply_symm_apply _
            have hf2'_eq : φ1' ⟨f2', hf1_ne_f2'.symm⟩ = ⟨g2', hg1_ne_g2'.symm⟩ := Subtype.ext hφ1'_f2'
            rw [hf2'_eq, hc1_eq] at h; exact h
          rw [hdH, hdG, hd1_eq]; by_cases ha : G.Adj f2' c2.1
          · rw [if_pos (hadj_eq.mpr ha), if_pos ha]
          · rw [if_neg (mt hadj_eq.mp ha), if_neg ha]
        -- (4) deg_{G-f2'}(c2) = deg_{H-g2'}(c3) = H.degree c3.1!
        have h4 : (G.induce ({f2'}ᶜ : Set (Fin n))).degree ⟨c2.1, hBC1G_not_f2' c2.1 c2.2⟩ =
            (H.induce ({g2'}ᶜ : Set (Fin n))).degree ⟨c3.1, hBC2H_not_g2' c3.1 c3.2⟩ :=
          (φ2'.degree_eq ⟨c2.1, hBC1G_not_f2' c2.1 c2.2⟩).symm
        have h5 : (H.induce ({g2'}ᶜ : Set (Fin n))).degree ⟨c3.1, hBC2H_not_g2' c3.1 c3.2⟩ = H.degree c3.1 := by
          rw [degree_induce_compl]; dsimp only
          rw [if_neg (fun h => pH.2.2.2.2.1 c3.1 hc3C g2' hg2'_mem h.symm)]
        exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    exact reconst_by_sep pG.1 pH.1 hAnnA2 hAnnB2



/- ### Section 6f: Case 4c (extreme_swap_of_aut + reconst_case_4c) and Case 5c -/

/- Core interval-graph symmetry lemma (Case 4c engine):
    Given an interval graph M on a finite type V with rep I, thresholds L0 < R0 with
    ∀ v, L0 < I.r v ∧ I.l v < R0, S1 = {v | I.l v ≤ L0}, S2 = {v | R0 ≤ I.r v} disjoint,
    and an automorphism γ : M ≃g M mapping S2 onto S1 (∀ v, v ∈ S2 ↔ γ v ∈ S1),
    there exists an automorphism τ : M ≃g M swapping S1 ↔ S2! -/
lemma extreme_swap_of_aut : ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (_hm : Fintype.card V ≤ m)
    {M : SimpleGraph V} (I : PIntervalRep M) (L0 R0 : ℝ) (_hLR0 : L0 < R0)
    (_hbounds : ∀ v : V, L0 < I.r v ∧ I.l v < R0)
    (S1 S2 : Finset V)
    (_hS1 : ∀ v : V, v ∈ S1 ↔ I.l v ≤ L0)
    (_hS2 : ∀ v : V, v ∈ S2 ↔ R0 ≤ I.r v)
    (_hdisj : Disjoint S1 S2)
    (γ : M ≃g M)
    (_hγ : ∀ v : V, v ∈ S2 ↔ γ v ∈ S1),
    ∃ τ : M ≃g M, (∀ v : V, v ∈ S2 ↔ τ v ∈ S1) ∧ (∀ v : V, v ∈ S1 ↔ τ v ∈ S2) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ hm M I L0 R0 _ _ S1 S2 _ _ _ γ _
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨γ, fun v => (hempty.false v).elim, fun v => (hempty.false v).elim⟩
  | succ m ih =>
    intro V _ _ hm M I L0 R0 hLR0 hbounds S1 S2 hS1 hS2 hdisj γ hγ
    -- Trivial case: S1 = ∅ (then S2 = ∅ too)!
    by_cases hS1ne : S1.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hS1ne
      have hS2e : S2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        have := (hγ v).mp hv; rw [hS1ne] at this; exact Finset.notMem_empty _ this
      exact ⟨RelIso.refl _, fun v => by simp [hS1ne, hS2e], fun v => by simp [hS1ne, hS2e]⟩
    have hS2ne : S2.Nonempty := by
      obtain ⟨x, hx⟩ := hS1ne
      exact ⟨γ.symm x, (hγ (γ.symm x)).mpr (by simpa using hx)⟩
    have hS1_cl : ∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → M.Adj x y := fun x hx y hy hxy =>
      (I.hadj x y).mpr ⟨hxy, by linarith [(hS1 x).mp hx, (hbounds y).1], by linarith [(hS1 y).mp hy, (hbounds x).1]⟩
    have hS2_cl : ∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → M.Adj x y := fun x hx y hy hxy =>
      (I.hadj x y).mpr ⟨hxy, by linarith [(hbounds x).2, (hS2 y).mp hy], by linarith [(hbounds y).2, (hS2 x).mp hx]⟩
    -- Step 1: Check universal vertices U = {v : V | ∀ w ≠ v, M.Adj v w}!
    let U : Finset V := Finset.univ.filter (fun v => ∀ w : V, w ≠ v → M.Adj v w)
    by_cases hUne : U.Nonempty
    · -- Peel off U! Notice γ preserves U!
      have hγU : ∀ v : V, v ∈ U ↔ γ v ∈ U := fun v => by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv w hw; have := hv (γ.symm w) (fun h => hw (by rw [← h, γ.apply_symm_apply]))
          have := (γ.map_rel_iff (a := v) (b := γ.symm w)).mpr this; simpa using this
        · intro hv w hw; exact (γ.map_rel_iff (a := v) (b := w)).mp (hv (γ w) (fun h => hw (γ.injective h)))
      -- S1 ∩ U and S2 ∩ U are disjoint subsets of U of EQUAL cardinality (since γ maps S2 ∩ U ↔ S1 ∩ U)!
      let U1 := S1 ∩ U
      let U2 := S2 ∩ U
      have hU12_disj : Disjoint U1 U2 := hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hU12_card : U1.card = U2.card := by
        refine (Finset.card_bij (fun x _ => γ x) ?_ ?_ ?_).symm
        · intro x hx; obtain ⟨hx2, hxU⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨(hγ x).mp hx2, (hγU x).mp hxU⟩
        · intro _ _ _ _ h; exact γ.injective h
        · intro y hy; obtain ⟨hy1, hyU⟩ := Finset.mem_inter.mp hy
          exact ⟨γ.symm y, Finset.mem_inter.mpr ⟨(hγ (γ.symm y)).mpr (by simpa using hy1),
            (hγU (γ.symm y)).mpr (by simpa using hyU)⟩, γ.apply_symm_apply y⟩
      -- Explicit involutive bijection fU : V ≃ V swapping U1 ↔ U2 and fixing everything outside U1 ∪ U2!
      have hbijU : Nonempty ({x : V // x ∈ U1} ≃ {y : V // y ∈ U2}) :=
        (Fintype.card_eq.mp (by simp [hU12_card]))
      obtain ⟨eU⟩ := hbijU
      let swU : V → V := fun v =>
        if h1 : v ∈ U1 then (eU ⟨v, h1⟩).1
        else if h2 : v ∈ U2 then (eU.symm ⟨v, h2⟩).1
        else v
      have hswU_inv : Function.Involutive swU := by
        intro v; dsimp only [swU]
        by_cases h1 : v ∈ U1
        · have hnot1 : (eU ⟨v, h1⟩).1 ∉ U1 := Finset.disjoint_right.mp hU12_disj (eU ⟨v, h1⟩).2
          simp only [dif_pos h1, dif_neg hnot1, dif_pos (eU ⟨v, h1⟩).2]
          exact congrArg Subtype.val (eU.symm_apply_apply ⟨v, h1⟩)
        · by_cases h2 : v ∈ U2
          · simp only [dif_neg h1, dif_pos h2, dif_pos (eU.symm ⟨v, h2⟩).2]
            exact congrArg Subtype.val (eU.apply_symm_apply ⟨v, h2⟩)
          · simp only [dif_neg h1, dif_neg h2]
      have hswU_inU : ∀ v ∈ U, swU v ∈ U := by
        intro v hv; dsimp only [swU]
        by_cases h1 : v ∈ U1
        · rw [dif_pos h1]; exact (Finset.mem_inter.mp (eU ⟨v, h1⟩).2).2
        · by_cases h2 : v ∈ U2
          · rw [dif_neg h1, dif_pos h2]; exact (Finset.mem_inter.mp (eU.symm ⟨v, h2⟩).2).1 |> fun _ => (Finset.mem_inter.mp (eU.symm ⟨v, h2⟩).2).2
          · rw [dif_neg h1, dif_neg h2]; exact hv
      have hswU_swap : ∀ v ∈ U, (v ∈ S2 ↔ swU v ∈ S1) ∧ (v ∈ S1 ↔ swU v ∈ S2) := by
        intro v hv; dsimp only [swU]
        by_cases h1 : v ∈ U1
        · have hv1 : v ∈ S1 := (Finset.mem_inter.mp h1).1
          have hvnot2 : v ∉ S2 := Finset.disjoint_left.mp hdisj hv1
          have hw2 : (eU ⟨v, h1⟩).1 ∈ S2 := (Finset.mem_inter.mp (eU ⟨v, h1⟩).2).1
          have hwnot1 : (eU ⟨v, h1⟩).1 ∉ S1 := Finset.disjoint_right.mp hdisj hw2
          rw [dif_pos h1]; exact ⟨iff_of_false hvnot2 hwnot1, iff_of_true hv1 hw2⟩
        · by_cases h2 : v ∈ U2
          · have hv2 : v ∈ S2 := (Finset.mem_inter.mp h2).1
            have hvnot1 : v ∉ S1 := Finset.disjoint_right.mp hdisj hv2
            have hw1 : (eU.symm ⟨v, h2⟩).1 ∈ S1 := (Finset.mem_inter.mp (eU.symm ⟨v, h2⟩).2).1
            have hwnot2 : (eU.symm ⟨v, h2⟩).1 ∉ S2 := Finset.disjoint_left.mp hdisj hw1
            rw [dif_neg h1, dif_pos h2]; exact ⟨iff_of_true hv2 hw1, iff_of_false hvnot1 hwnot2⟩
          · have hvnot1 : v ∉ S1 := fun h => h1 (Finset.mem_inter.mpr ⟨h, hv⟩)
            have hvnot2 : v ∉ S2 := fun h => h2 (Finset.mem_inter.mpr ⟨h, hv⟩)
            rw [dif_neg h1, dif_neg h2]; exact ⟨iff_of_false hvnot2 hvnot1, iff_of_false hvnot1 hvnot2⟩
      -- Apply strong IH to M \ U (strictly smaller cardinality)!
      let W : Set V := (U : Set V)ᶜ
      have hW_card : Fintype.card W ≤ m := by
        have h1 : Fintype.card W + U.card = Fintype.card V := by
          have : Fintype.card W = (Finset.univ \ U).card := by
            rw [Fintype.card_subtype]; congr 1; ext x; simp [W]
          rw [this, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U), Finset.card_univ]
        have hpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
        omega
      let γW : M.induce W ≃g M.induce W :=
        { toFun := fun x => ⟨γ x.1, fun h => x.2 ((hγU x.1).mpr h)⟩
          invFun := fun y => ⟨γ.symm y.1, fun h => y.2 (by simpa using (hγU (γ.symm y.1)).mp h)⟩
          left_inv := fun x => Subtype.ext (γ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (γ.apply_symm_apply y.1)
          map_rel_iff' := fun {x y} => γ.map_rel_iff (a := x.1) (b := y.1) }
      let S1W : Finset W := Finset.univ.filter (fun x : W => x.1 ∈ S1)
      let S2W : Finset W := Finset.univ.filter (fun x : W => x.1 ∈ S2)
      obtain ⟨τW, hτW1, hτW2⟩ := ih hW_card (I.induce W) L0 R0 hLR0 (fun x => hbounds x.1) S1W S2W
        (fun x => by simp only [S1W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS1 x.1)
        (fun x => by simp only [S2W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS2 x.1)
        (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2)
        γW (fun x => by simp only [S1W, S2W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ x.1)
      -- Glue swU on U with τW on W!
      let f : V → V := fun v => if hv : v ∈ U then swU v else (τW ⟨v, hv⟩).1
      let g : V → V := fun v => if hv : v ∈ U then swU v else (τW.symm ⟨v, hv⟩).1
      have hfg : Function.LeftInverse g f := by
        intro v; dsimp only [f, g]
        by_cases hv : v ∈ U
        · rw [dif_pos hv, dif_pos (hswU_inU v hv)]; exact hswU_inv v
        · have hnot : (τW ⟨v, hv⟩).1 ∉ U := (τW ⟨v, hv⟩).2
          rw [dif_neg hv, dif_neg hnot]
          exact congrArg Subtype.val (τW.symm_apply_apply ⟨v, hv⟩)
      have hgf : Function.RightInverse g f := by
        intro v; dsimp only [f, g]
        by_cases hv : v ∈ U
        · rw [dif_pos hv, dif_pos (hswU_inU v hv)]; exact hswU_inv v
        · have hnot : (τW.symm ⟨v, hv⟩).1 ∉ U := (τW.symm ⟨v, hv⟩).2
          rw [dif_neg hv, dif_neg hnot]
          exact congrArg Subtype.val (τW.apply_symm_apply ⟨v, hv⟩)
      let τ : M ≃g M :=
        { toEquiv := ⟨f, g, hfg, hgf⟩
          map_rel_iff' := fun {x y} => by
            change M.Adj (f x) (f y) ↔ M.Adj x y
            by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
            · simp only [f, dif_pos hx, dif_pos hy]
              have hfxU := hswU_inU x hx
              constructor
              · intro h; exact (Finset.mem_filter.mp hx).2 y (fun heq => by rw [heq] at h; exact M.loopless.irrefl _ h)
              · intro h; exact (Finset.mem_filter.mp hfxU).2 (swU y) (fun heq => M.ne_of_adj h (hswU_inv.injective heq).symm)
            · simp only [f, dif_pos hx, dif_neg hy]
              have hfxU := hswU_inU x hx
              have hne1 : x ≠ y := fun h => hy (h ▸ hx)
              have hne2 : swU x ≠ (τW ⟨y, hy⟩).1 := fun h => (τW ⟨y, hy⟩).2 (h ▸ hfxU)
              exact iff_of_true ((Finset.mem_filter.mp hfxU).2 _ hne2.symm) ((Finset.mem_filter.mp hx).2 _ hne1.symm)
            · simp only [f, dif_neg hx, dif_pos hy]
              have hfyU := hswU_inU y hy
              have hne1 : x ≠ y := fun h => hx (h.symm ▸ hy)
              have hne2 : (τW ⟨x, hx⟩).1 ≠ swU y := fun h => (τW ⟨x, hx⟩).2 (h.symm ▸ hfyU)
              exact iff_of_true (((Finset.mem_filter.mp hfyU).2 _ hne2).symm) (((Finset.mem_filter.mp hy).2 _ hne1).symm)
            · simp only [f, dif_neg hx, dif_neg hy]
              exact τW.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) }
      refine ⟨τ, fun v => ?_, fun v => ?_⟩
      · change v ∈ S2 ↔ f v ∈ S1; dsimp only [f]
        by_cases hv : v ∈ U
        · rw [dif_pos hv]; exact (hswU_swap v hv).1
        · rw [dif_neg hv]
          have := hτW1 ⟨v, hv⟩; simpa only [S1W, S2W, Finset.mem_filter, Finset.mem_univ, true_and] using this
      · change v ∈ S1 ↔ f v ∈ S2; dsimp only [f]
        by_cases hv : v ∈ U
        · rw [dif_pos hv]; exact (hswU_swap v hv).2
        · rw [dif_neg hv]
          have := hτW2 ⟨v, hv⟩; simpa only [S1W, S2W, Finset.mem_filter, Finset.mem_univ, true_and] using this
    · -- Step 2: U = ∅ (NO universal vertex in M)! Check if M is connected!
      have hno_univ : ∀ v : V, ∃ w : V, w ≠ v ∧ ¬ M.Adj v w := by
        intro v
        have hv : v ∉ U := by rw [Finset.not_nonempty_iff_eq_empty.mp hUne]; exact Finset.notMem_empty v
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        push Not at hv; exact hv
      obtain ⟨s1, hs1⟩ := hS1ne
      obtain ⟨s2, hs2⟩ := hS2ne
      by_cases hconnM : M.Connected
      swap
      · -- Disconnected M! Let C1 = comp of s1, C2 = comp of s2!
        let C1 : Finset V := Finset.univ.filter (fun v => M.Reachable s1 v)
        let C2 : Finset V := Finset.univ.filter (fun v => M.Reachable s2 v)
        have hS1_sub : S1 ⊆ C1 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          if h : x = s1 then h ▸ SimpleGraph.Reachable.refl (G := M) s1 else (hS1_cl s1 hs1 x hx (Ne.symm h)).reachable⟩
        have hS2_sub : S2 ⊆ C2 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          if h : x = s2 then h ▸ SimpleGraph.Reachable.refl (G := M) s2 else (hS2_cl s2 hs2 x hx (Ne.symm h)).reachable⟩
        have hγC : ∀ v : V, v ∈ C2 ↔ γ v ∈ C1 := by
          intro v; simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and]
          have hγs2 : γ s2 ∈ C1 := hS1_sub ((hγ s2).mp hs2)
          have hr_s1_γs2 : M.Reachable s1 (γ s2) := (Finset.mem_filter.mp hγs2).2
          constructor
          · intro hr; obtain ⟨p⟩ := hr
            have hp := p.map ({ toFun := γ, map_rel' := fun h => γ.map_rel_iff.mpr h } : M →g M)
            exact hr_s1_γs2.trans hp.reachable
          · intro hr; obtain ⟨p⟩ := hr_s1_γs2.symm.trans hr
            have hp := p.map ({ toFun := γ.symm, map_rel' := fun h => γ.symm.map_rel_iff.mpr h } : M →g M)
            simpa using hp.reachable
        by_cases hreach12 : M.Reachable s1 s2
        · -- Same component C1 = C2! Since ¬ M.Connected, C1 ⊊ univ, so |C1| < |V|! Recurse on C1!
          have hCeq : C1 = C2 := by
            ext v; simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hreach12.symm.trans h, fun h => hreach12.trans h⟩
          have hC1_lt : C1.card < Fintype.card V := by
            by_contra hge; push Not at hge
            have hC1_univ : C1 = Finset.univ := Finset.eq_univ_of_card C1 (le_antisymm (Finset.card_le_univ C1) hge)
            apply hconnM
            have hall : ∀ a : V, M.Reachable s1 a := fun a =>
              (Finset.mem_filter.mp (hC1_univ.symm ▸ Finset.mem_univ a)).2
            exact { preconnected := fun a b => (hall a).symm.trans (hall b), nonempty := ⟨s1⟩ }
          let W : Set V := (C1 : Set V)
          have hW_card : Fintype.card W ≤ m := by rw [show Fintype.card W = C1.card from by simp [W]]; omega
          have hγW_mem : ∀ v : V, v ∈ C1 ↔ γ v ∈ C1 := fun v => by have h := hγC v; rwa [← hCeq] at h
          let γW : M.induce W ≃g M.induce W :=
            { toFun := fun x => ⟨γ x.1, (hγW_mem x.1).mp x.2⟩
              invFun := fun y => ⟨γ.symm y.1, (hγW_mem (γ.symm y.1)).mpr (by simp)⟩
              left_inv := fun x => Subtype.ext (γ.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (γ.apply_symm_apply y.1)
              map_rel_iff' := fun {x y} => γ.map_rel_iff (a := x.1) (b := y.1) }
          let S1W : Finset W := Finset.univ.filter (fun x : W => x.1 ∈ S1)
          let S2W : Finset W := Finset.univ.filter (fun x : W => x.1 ∈ S2)
          obtain ⟨τW, hτW1, hτW2⟩ := ih hW_card (I.induce W) L0 R0 hLR0 (fun x => hbounds x.1) S1W S2W
            (fun x => by simp only [S1W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS1 x.1)
            (fun x => by simp only [S2W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS2 x.1)
            (by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2)
            γW (fun x => by simp only [S1W, S2W, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ x.1)
          let f : V → V := fun v => if hv : v ∈ C1 then (τW ⟨v, hv⟩).1 else v
          let g : V → V := fun v => if hv : v ∈ C1 then (τW.symm ⟨v, hv⟩).1 else v
          have hno_cross : ∀ x ∈ C1, ∀ y : V, y ∉ C1 → ¬ M.Adj x y := fun x hx y hy ha =>
            hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans ha.reachable⟩)
          refine ⟨{
            toEquiv := ⟨f, g,
              (fun v => by
                dsimp only [f, g]
                by_cases hv : v ∈ C1
                · have h2 : (τW ⟨v, hv⟩).1 ∈ C1 := (τW ⟨v, hv⟩).2
                  rw [dif_pos hv, dif_pos h2]; exact congrArg Subtype.val (τW.symm_apply_apply ⟨v, hv⟩)
                · rw [dif_neg hv, dif_neg hv]),
              (fun v => by
                dsimp only [f, g]
                by_cases hv : v ∈ C1
                · have h2 : (τW.symm ⟨v, hv⟩).1 ∈ C1 := (τW.symm ⟨v, hv⟩).2
                  rw [dif_pos hv, dif_pos h2]; exact congrArg Subtype.val (τW.apply_symm_apply ⟨v, hv⟩)
                · rw [dif_neg hv, dif_neg hv])⟩,
            map_rel_iff' := fun {x y} => by
              change M.Adj (f x) (f y) ↔ M.Adj x y
              by_cases hx : x ∈ C1 <;> by_cases hy : y ∈ C1
              · simp only [f, dif_pos hx, dif_pos hy]; exact τW.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
              · simp only [f, dif_pos hx, dif_neg hy]; exact iff_of_false (hno_cross _ (τW ⟨x, hx⟩).2 y hy) (hno_cross x hx y hy)
              · simp only [f, dif_neg hx, dif_pos hy]
                exact iff_of_false (fun h => hno_cross _ (τW ⟨y, hy⟩).2 x hx h.symm) (fun h => hno_cross y hy x hx h.symm)
              · simp only [f, dif_neg hx, dif_neg hy] },
            fun v => by
              change v ∈ S2 ↔ f v ∈ S1; dsimp only [f]
              by_cases hv : v ∈ C1
              · rw [dif_pos hv]; have := hτW1 ⟨v, hv⟩; simpa only [S1W, S2W, Finset.mem_filter, Finset.mem_univ, true_and] using this
              · rw [dif_neg hv]; exact iff_of_false (fun h => hv (hCeq ▸ hS2_sub h)) (fun h => hv (hS1_sub h)),
            fun v => by
              change v ∈ S1 ↔ f v ∈ S2; dsimp only [f]
              by_cases hv : v ∈ C1
              · rw [dif_pos hv]; have := hτW2 ⟨v, hv⟩; simpa only [S1W, S2W, Finset.mem_filter, Finset.mem_univ, true_and] using this
              · rw [dif_neg hv]; exact iff_of_false (fun h => hv (hS1_sub h)) (fun h => hv (hCeq ▸ hS2_sub h))⟩
        · -- Disjoint components C1 and C2! Swap C2 -> C1 via γ, C1 -> C2 via γ⁻¹, fix rest!
          have hC12_disj : Disjoint C1 C2 := by
            rw [Finset.disjoint_left]; intro v h1 h2
            exact hreach12 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
          have hno_cross : ∀ (C : Finset V), (C = C1 ∨ C = C2) → ∀ x ∈ C, ∀ y : V, y ∉ C → ¬ M.Adj x y := by
            intro C hC x hx y hy ha
            rcases hC with rfl | rfl
            · exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans ha.reachable⟩)
            · exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans ha.reachable⟩)
          let f : V → V := fun v => if v ∈ C2 then γ v else if v ∈ C1 then γ.symm v else v
          have hf_inv : Function.Involutive f := by
            intro v; dsimp only [f]
            by_cases h2 : v ∈ C2
            · have h1 : γ v ∈ C1 := (hγC v).mp h2
              have hnot2 : γ v ∉ C2 := Finset.disjoint_left.mp hC12_disj h1
              rw [if_pos h2, if_neg hnot2, if_pos h1, γ.symm_apply_apply]
            · by_cases h1 : v ∈ C1
              · have h2' : γ.symm v ∈ C2 := (hγC (γ.symm v)).mpr (by simp [h1])
                rw [if_neg h2, if_pos h1, if_pos h2', γ.apply_symm_apply]
              · rw [if_neg h2, if_neg h1, if_neg h2, if_neg h1]
          refine ⟨{
            toEquiv := ⟨f, f, hf_inv, hf_inv⟩,
            map_rel_iff' := fun {x y} => by
              change M.Adj (f x) (f y) ↔ M.Adj x y
              by_cases hx2 : x ∈ C2 <;> by_cases hy2 : y ∈ C2
              · simp only [f, if_pos hx2, if_pos hy2]; exact γ.map_rel_iff (a := x) (b := y)
              · by_cases hy1 : y ∈ C1
                · have hfx1 : γ x ∈ C1 := (hγC x).mp hx2
                  have hfy2 : γ.symm y ∈ C2 := (hγC (γ.symm y)).mpr (by simp [hy1])
                  simp only [f, if_pos hx2, if_neg hy2, if_pos hy1]
                  exact iff_of_false (hno_cross C1 (Or.inl rfl) (γ x) hfx1 (γ.symm y) (Finset.disjoint_right.mp hC12_disj hfy2))
                    (hno_cross C2 (Or.inr rfl) x hx2 y hy2)
                · simp only [f, if_pos hx2, if_neg hy2, if_neg hy1]
                  exact iff_of_false (hno_cross C1 (Or.inl rfl) (γ x) ((hγC x).mp hx2) y hy1)
                    (hno_cross C2 (Or.inr rfl) x hx2 y hy2)
              · by_cases hx1 : x ∈ C1
                · have hfx2 : γ.symm x ∈ C2 := (hγC (γ.symm x)).mpr (by simp [hx1])
                  have hfy1 : γ y ∈ C1 := (hγC y).mp hy2
                  simp only [f, if_neg hx2, if_pos hx1, if_pos hy2]
                  exact iff_of_false (hno_cross C2 (Or.inr rfl) (γ.symm x) hfx2 (γ y) (Finset.disjoint_left.mp hC12_disj hfy1))
                    (hno_cross C1 (Or.inl rfl) x hx1 y (Finset.disjoint_right.mp hC12_disj hy2))
                · simp only [f, if_neg hx2, if_neg hx1, if_pos hy2]
                  exact iff_of_false (fun h => hno_cross C1 (Or.inl rfl) (γ y) ((hγC y).mp hy2) x hx1 h.symm)
                    (fun h => hno_cross C2 (Or.inr rfl) y hy2 x hx2 h.symm)
              · by_cases hx1 : x ∈ C1 <;> by_cases hy1 : y ∈ C1
                · simp only [f, if_neg hx2, if_pos hx1, if_neg hy2, if_pos hy1]; exact γ.symm.map_rel_iff (a := x) (b := y)
                · simp only [f, if_neg hx2, if_pos hx1, if_neg hy2, if_neg hy1]
                  exact iff_of_false (hno_cross C2 (Or.inr rfl) (γ.symm x) ((hγC (γ.symm x)).mpr (by simp [hx1])) y hy2)
                    (hno_cross C1 (Or.inl rfl) x hx1 y hy1)
                · simp only [f, if_neg hx2, if_neg hx1, if_neg hy2, if_pos hy1]
                  exact iff_of_false (fun h => hno_cross C2 (Or.inr rfl) (γ.symm y) ((hγC (γ.symm y)).mpr (by simp [hy1])) x hx2 h.symm)
                    (fun h => hno_cross C1 (Or.inl rfl) y hy1 x hx1 h.symm)
                · simp only [f, if_neg hx2, if_neg hx1, if_neg hy2, if_neg hy1] },
            fun v => by
              change v ∈ S2 ↔ f v ∈ S1; dsimp only [f]
              by_cases h2 : v ∈ C2
              · rw [if_pos h2]; exact hγ v
              · by_cases h1 : v ∈ C1
                · rw [if_neg h2, if_pos h1]
                  exact iff_of_false (fun h => h2 (hS2_sub h))
                    (fun h => Finset.disjoint_left.mp hC12_disj (hS1_sub h) ((hγC (γ.symm v)).mpr (by simp [h1])))
                · rw [if_neg h2, if_neg h1]; exact iff_of_false (fun h => h2 (hS2_sub h)) (fun h => h1 (hS1_sub h)),
            fun v => by
              change v ∈ S1 ↔ f v ∈ S2; dsimp only [f]
              by_cases h2 : v ∈ C2
              · rw [if_pos h2]
                exact iff_of_false (fun h => Finset.disjoint_left.mp hC12_disj (hS1_sub h) h2)
                  (fun h => Finset.disjoint_left.mp hC12_disj ((hγC v).mp h2) (hS2_sub h))
              · by_cases h1 : v ∈ C1
                · rw [if_neg h2, if_pos h1]
                  have := (hγ (γ.symm v)).symm; simpa using this
                · rw [if_neg h2, if_neg h1]; exact iff_of_false (fun h => h1 (hS1_sub h)) (fun h => h2 (hS2_sub h))⟩
      · -- Step 3 (MAIN CASE): M is CONNECTED and has NO universal vertex!
        have hVne : (Finset.univ : Finset V).Nonempty := ⟨s1, Finset.mem_univ s1⟩
        obtain ⟨eL, _, heL_min⟩ := Finset.exists_min_image Finset.univ I.r hVne
        obtain ⟨eR, _, heR_max⟩ := Finset.exists_max_image Finset.univ I.l hVne
        -- (3a) I.r eL < I.l eR and D := M.dist eL eR >= 3!
        have heLR_lt : I.r eL < I.l eR := by
          by_contra hge; push Not at hge
          obtain ⟨w, hwe, hna⟩ := hno_univ eL
          exact hna ((I.hadj eL w).mpr ⟨hwe.symm, by linarith [heL_min w (Finset.mem_univ w), I.hlr eL],
            by linarith [heR_max w (Finset.mem_univ w)]⟩)
        let D : ℕ := M.dist eL eR
        have hD_ge3 : 3 ≤ D := by
          by_contra hlt; push Not at hlt
          have hne : eL ≠ eR := fun h => by rw [h] at heLR_lt; linarith [I.hlr eR]
          have hna : ¬ M.Adj eL eR := fun h => by have := (I.hadj eL eR).mp h; linarith
          obtain ⟨p, hp⟩ := hconnM.exists_walk_length_eq_dist eL eR
          cases p with
          | nil => exact hne rfl
          | @cons _ x _ hx q =>
            cases q with
            | nil => exact hna hx
            | @cons _ y _ hy r =>
              cases r with
              | nil =>
                -- x is adj to BOTH eL and eR ⇒ x is universal in M!
                have hxL := (I.hadj eL x).mp hx
                have hxR := (I.hadj x eR).mp hy
                obtain ⟨w, hwx, hnaw⟩ := hno_univ x
                exact hnaw ((I.hadj x w).mpr ⟨hwx.symm, by linarith [heL_min w (Finset.mem_univ w)],
                  by linarith [heR_max w (Finset.mem_univ w)]⟩)
              | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hp; omega
        -- Interval crossing helper for connected M!
        have hcross_pt : ∀ (a b : V) (t : ℝ), I.r a < t → t ≤ I.r b →
            ∀ (p : M.Walk a b), ∃ (u : V), u ∈ p.support ∧ u ≠ a ∧ I.l u < t ∧ t ≤ I.r u := by
          intro a b t ha hb p
          induction p with
          | nil => linarith
          | @cons x y _ hxy q ih =>
            by_cases hy : t ≤ I.r y
            · have hxy' := (I.hadj x y).mp hxy
              exact ⟨y, by simp, hxy'.1.symm, by linarith, hy⟩
            · push Not at hy
              obtain ⟨u, huS, _, hul, hur⟩ := ih hy hb
              exact ⟨u, List.mem_cons_of_mem x huS, fun heq => by rw [heq] at hur; linarith, hul, hur⟩
        -- For ANY x y ∈ V with I.r x < I.l y, M.dist x y ≤ M.dist eL y AND M.dist x y ≤ M.dist x eR!
        have hdist_le_eR : ∀ x y : V, I.r x < I.l y → M.dist x y ≤ M.dist x eR := by
          intro x y hxy
          by_cases hye : y = eR
          · rw [hye]
          · obtain ⟨p, hp⟩ := hconnM.exists_walk_length_eq_dist x eR
            have hle_y : I.l y ≤ I.l eR := heR_max y (Finset.mem_univ y)
            have hwalk_le : ∀ (a b : V) (q : M.Walk a b), I.r a < I.l y → I.l y ≤ I.l b → M.dist a y ≤ q.length := by
              intro a b q; induction q with
              | @nil u => intro h1 h2; linarith [I.hlr u]
              | @cons u v _ huv q' ih =>
                intro hu hb
                by_cases hv : I.l y ≤ I.r v
                · have huv' := (I.hadj u v).mp huv
                  have hvy : v = y ∨ M.Adj v y := by
                    by_cases hvy' : v = y; exact Or.inl hvy'
                    exact Or.inr ((I.hadj v y).mpr ⟨hvy', by linarith [I.hlr y], hv⟩)
                  rcases hvy with rfl | hvy
                  · have : M.dist u v ≤ 1 := by
                      have : (SimpleGraph.Walk.cons huv .nil).length = 1 := rfl
                      rw [← this]; exact SimpleGraph.dist_le _
                    simp only [SimpleGraph.Walk.length_cons]; omega
                  · have hne_q' : 1 ≤ q'.length := by
                      cases q' with
                      | nil =>
                        have hle_u : I.l v ≤ I.r u := huv'.2.2
                        linarith
                      | cons _ _ => simp
                    have h2 : M.dist u y ≤ 2 := by
                      have : (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvy .nil)).length = 2 := rfl
                      rw [← this]; exact SimpleGraph.dist_le _
                    simp only [SimpleGraph.Walk.length_cons]; omega
                · push Not at hv
                  have hstep : M.dist u y ≤ 1 + M.dist v y := by
                    obtain ⟨r, hr⟩ := hconnM.exists_walk_length_eq_dist v y
                    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons huv r)
                    simp only [SimpleGraph.Walk.length_cons] at this; omega
                  have := ih hv hb; simp only [SimpleGraph.Walk.length_cons]; omega
            rw [← hp]; exact hwalk_le x eR p hxy hle_y
        have hdist_le_eL : ∀ x y : V, I.r x < I.l y → M.dist x y ≤ M.dist eL y := by
          intro x y hxy
          by_cases hxe : x = eL
          · rw [hxe]
          · obtain ⟨p, hp⟩ := hconnM.exists_walk_length_eq_dist y eL
            have hle_x : I.r eL ≤ I.r x := heL_min x (Finset.mem_univ x)
            have hwalk_le : ∀ (a b : V) (q : M.Walk a b), I.r x < I.l a → I.r b ≤ I.r x → M.dist a x ≤ q.length := by
              intro a b q; induction q with
              | @nil u => intro h1 h2; linarith [I.hlr u]
              | @cons u v _ huv q' ih =>
                intro hu hb
                by_cases hv : I.l v ≤ I.r x
                · have huv' := (I.hadj u v).mp huv
                  have hvx : v = x ∨ M.Adj v x := by
                    by_cases hvx' : v = x; exact Or.inl hvx'
                    exact Or.inr ((I.hadj v x).mpr ⟨hvx', hv, by linarith [I.hlr x]⟩)
                  rcases hvx with rfl | hvx
                  · have : M.dist u v ≤ 1 := by
                      have : (SimpleGraph.Walk.cons huv .nil).length = 1 := rfl
                      rw [← this]; exact SimpleGraph.dist_le _
                    simp only [SimpleGraph.Walk.length_cons]; omega
                  · have hne_q' : 1 ≤ q'.length := by
                      cases q' with
                      | nil =>
                        have hle_v : I.l u ≤ I.r v := huv'.2.1
                        linarith
                      | cons _ _ => simp
                    have h2 : M.dist u x ≤ 2 := by
                      have : (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvx .nil)).length = 2 := rfl
                      rw [← this]; exact SimpleGraph.dist_le _
                    simp only [SimpleGraph.Walk.length_cons]; omega
                · push Not at hv
                  have hstep : M.dist u x ≤ 1 + M.dist v x := by
                    obtain ⟨r, hr⟩ := hconnM.exists_walk_length_eq_dist v x
                    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons huv r)
                    simp only [SimpleGraph.Walk.length_cons] at this; omega
                  have := ih hv hb; simp only [SimpleGraph.Walk.length_cons]; omega
            rw [M.dist_comm (u := x) (v := y), M.dist_comm (u := eL) (v := y), ← hp]; exact hwalk_le y eL p hxy hle_x
        have hdiam : ∀ x y : V, M.dist x y ≤ D := by
          intro x y
          by_cases h1 : I.r x < I.l y
          · exact le_trans (hdist_le_eR x y h1) (by
              have hxe : I.r x < I.l eR := lt_of_lt_of_le h1 (heR_max y (Finset.mem_univ y))
              exact hdist_le_eL x eR hxe)
          · by_cases h2 : I.r y < I.l x
            · rw [M.dist_comm]
              exact le_trans (hdist_le_eR y x h2) (by
                have hye : I.r y < I.l eR := lt_of_lt_of_le h2 (heR_max x (Finset.mem_univ x))
                exact hdist_le_eL y eR hye)
            · push Not at h1 h2
              by_cases heq : x = y
              · rw [heq, SimpleGraph.dist_self]; omega
              · have hadj : M.Adj x y := (I.hadj x y).mpr ⟨heq, h2, h1⟩
                have : M.dist x y ≤ 1 := by
                  have : (SimpleGraph.Walk.cons hadj .nil).length = 1 := rfl
                  rw [← this]; exact SimpleGraph.dist_le _
                omega
        -- Define EL, ER, CR, BR!
        let EL : Finset V := Finset.univ.filter (fun x => M.dist x eR = D)
        let ER : Finset V := Finset.univ.filter (fun y => M.dist eL y = D)
        let CR : Finset V := Finset.univ.filter (fun c => c ∉ ER ∧ ∃ y ∈ ER, M.Adj c y)
        let BR : Finset V := Finset.univ \ (ER ∪ CR)
        -- Every diametral pair (a, b) with I.r a < I.l b has a ∈ EL ∧ b ∈ ER!
        have hdiam_sides : ∀ a b : V, M.dist a b = D → (a ∈ EL ∧ b ∈ ER) ∨ (a ∈ ER ∧ b ∈ EL) := by
          intro a b hab
          have hna : ¬ M.Adj a b ∧ a ≠ b := ⟨fun h => by
            have : M.dist a b ≤ 1 := by
              have : (SimpleGraph.Walk.cons h .nil).length = 1 := rfl
              rw [← this]; exact SimpleGraph.dist_le _
            omega, fun h => by rw [h, SimpleGraph.dist_self] at hab; omega⟩
          have hord : I.r a < I.l b ∨ I.r b < I.l a := by
            by_contra h; push Not at h; exact hna.1 ((I.hadj a b).mpr ⟨hna.2, h.2, h.1⟩)
          rcases hord with h1 | h2
          · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam a eR) (hab ▸ hdist_le_eR a b h1)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam eL b) (hab ▸ hdist_le_eL a b h1)⟩⟩
          · right; rw [M.dist_comm] at hab
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam eL a) (hab ▸ hdist_le_eL b a h2)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam b eR) (hab ▸ hdist_le_eR b a h2)⟩⟩
        -- EL and ER are disjoint (in fact ∀ a ∈ EL, ∀ b ∈ ER, I.r a < I.l b)!
        have hEL_lt_ER : ∀ a ∈ EL, ∀ b ∈ ER, I.r a < I.l b := by
          intro a ha b hb
          have haD : M.dist a eR = D := (Finset.mem_filter.mp ha).2
          have hbD : M.dist eL b = D := (Finset.mem_filter.mp hb).2
          by_contra hge; push Not at hge
          -- Take shortest path p from eL to eR of length D!
          obtain ⟨p, hp⟩ := hconnM.exists_walk_length_eq_dist eL eR
          have htake : ∀ i ≤ D, M.dist eL (p.getVert i) ≤ i := fun i hi => by
            have hlen : (p.take i).length ≤ i := by simp
            exact le_trans (SimpleGraph.dist_le (p.take i)) hlen
          have hdrop : ∀ i ≤ D, M.dist (p.getVert i) eR ≤ D - i := fun i _ => by
            have hlen : (p.drop i).length = D - i := by rw [SimpleGraph.Walk.drop_length, hp]
            exact le_trans (SimpleGraph.dist_le (p.drop i)) (le_of_eq hlen)
          -- Show I.r (p.getVert (D - 2)) < I.l b and I.r a < I.l (p.getVert 2)!
          have hb_gt : I.r (p.getVert (D - 2)) < I.l b := by
            by_contra hle; push Not at hle
            -- Either p.getVert (D-2) overlaps b (giving dist(eL, b) <= D-1), or I.r b < I.l (p.getVert (D-2)) (so path eL -> getVert (D-2) crosses b!)
            by_cases h1 : I.l (p.getVert (D - 2)) ≤ I.r b
            · have hle1 : M.dist (p.getVert (D - 2)) b ≤ 1 := by
                by_cases heq : p.getVert (D - 2) = b; rw [heq, SimpleGraph.dist_self]; omega
                have ha' : M.Adj (p.getVert (D - 2)) b := (I.hadj _ _).mpr ⟨heq, h1, hle⟩
                have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                rw [← this]; exact SimpleGraph.dist_le _
              have htri : M.dist eL b ≤ M.dist eL (p.getVert (D - 2)) + M.dist (p.getVert (D - 2)) b := by
                obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist eL (p.getVert (D - 2))
                obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist (p.getVert (D - 2)) b
                have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
              have := htake (D - 2) (by omega); omega
            · push Not at h1
              have hle_dist := hdist_le_eR eL (p.getVert (D - 2))
              -- Use crossing on p.take (D-2) from eL to p.getVert (D-2)!
              have heL_lt_b : I.r eL < I.l b := by
                by_contra h; push Not at h
                have hle1 : M.dist eL b ≤ 1 := by
                  by_cases heq : eL = b; rw [heq, SimpleGraph.dist_self]; omega
                  have ha' : M.Adj eL b := (I.hadj _ _).mpr ⟨heq, by linarith [I.hlr eL, heL_min b (Finset.mem_univ b)], h⟩
                  have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                  rw [← this]; exact SimpleGraph.dist_le _
                omega
              obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt eL (p.getVert (D - 2)) (I.l b) heL_lt_b (by linarith [I.hlr b, I.hlr (p.getVert (D - 2))]) (p.take (D - 2))
              have hle_u : M.dist eL u ≤ D - 2 := by
                have := SimpleGraph.dist_le ((p.take (D - 2)).takeUntil u huS)
                have hlen := SimpleGraph.Walk.length_takeUntil_le_length (p.take (D - 2)) huS
                have ht : (p.take (D - 2)).length ≤ D - 2 := by simp
                omega
              have hub : M.dist u b ≤ 1 := by
                by_cases heq : u = b; rw [heq, SimpleGraph.dist_self]; omega
                have ha' : M.Adj u b := (I.hadj _ _).mpr ⟨heq, by linarith [I.hlr b], hur⟩
                have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                rw [← this]; exact SimpleGraph.dist_le _
              have htri : M.dist eL b ≤ M.dist eL u + M.dist u b := by
                obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist eL u
                obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist u b
                have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
              omega
          have ha_lt : I.r a < I.l (p.getVert 2) := by
            by_contra hle; push Not at hle
            by_cases h1 : I.l a ≤ I.r (p.getVert 2)
            · have hle1 : M.dist a (p.getVert 2) ≤ 1 := by
                by_cases heq : a = p.getVert 2; rw [heq, SimpleGraph.dist_self]; omega
                have ha' : M.Adj a (p.getVert 2) := (I.hadj _ _).mpr ⟨heq, h1, hle⟩
                have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                rw [← this]; exact SimpleGraph.dist_le _
              have htri : M.dist a eR ≤ M.dist a (p.getVert 2) + M.dist (p.getVert 2) eR := by
                obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist a (p.getVert 2)
                obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist (p.getVert 2) eR
                have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
              have := hdrop 2 (by omega); omega
            · push Not at h1
              -- I.r (p.getVert 2) < I.l a ≤ I.l eR ≤ I.r eR ⇒ p.drop 2 crosses I.l a!
              obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt (p.getVert 2) eR (I.l a) h1 (by linarith [heR_max a (Finset.mem_univ a), I.hlr eR]) (p.drop 2)
              have hle_u : M.dist u eR ≤ D - 2 := by
                have := SimpleGraph.dist_le ((p.drop 2).dropUntil u huS)
                have hlen := SimpleGraph.Walk.length_dropUntil_le_length (p.drop 2) huS
                simp only [SimpleGraph.Walk.drop_length, hp] at hlen; omega
              have hua : M.dist a u ≤ 1 := by
                by_cases heq : a = u; rw [heq, SimpleGraph.dist_self]; omega
                have ha' : M.Adj a u := (I.hadj _ _).mpr ⟨heq, hur, by linarith [I.hlr a]⟩
                have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                rw [← this]; exact SimpleGraph.dist_le _
              have htri : M.dist a eR ≤ M.dist a u + M.dist u eR := by
                obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist a u
                obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist u eR
                have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
              omega
          -- Now compare p.getVert (D - 2) and p.getVert 2!
          by_cases hD3 : D = 3
          · -- p.getVert 1 ~ p.getVert 2 ⇒ I.l (p.getVert 2) ≤ I.r (p.getVert 1) = I.r (p.getVert (D-2)) < I.l b ≤ I.r a < I.l (p.getVert 2)!
            have hadj12 : M.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
            have h12 := (I.hadj _ _).mp hadj12
            have heq1 : D - 2 = 1 := by omega
            rw [heq1] at hb_gt; linarith
          · -- D >= 4 ⇒ p.getVert 2 is on p.take (D-2) ⇒ if I.r (p.getVert (D-2)) < I.l (p.getVert 2), impossible since p.drop 2 has length D-2!
            -- Even simpler: I.l (p.getVert 2) > I.r a >= I.l b > I.r (p.getVert (D-2))!
            -- Wait: could I.r (p.getVert (D-2)) < I.l (p.getVert 2)? Then p.getVert 2 is strictly RIGHT of p.getVert (D-2)!
            -- Then eL -> p.getVert 2 (length 2) crosses I.r (p.getVert (D-2))? No, p.take 2 has length 2, and p.drop (D-2) has length 2!
            -- Look at p.take 2 from eL to p.getVert 2: since I.r eL < I.l b < I.l (p.getVert 2) ≤ I.r (p.getVert 2),
            -- p.take 2 crosses I.l b ⇒ some u on p.take 2 overlaps b ⇒ dist(eL, b) <= 2 + 1 = 3 < 4 <= D, CONTRADICTION!!
            have hD4 : 4 ≤ D := by omega
            have heL_lt_b : I.r eL < I.l b := by
              by_contra h; push Not at h
              have hle1 : M.dist eL b ≤ 1 := by
                by_cases heq : eL = b; rw [heq, SimpleGraph.dist_self]; omega
                have ha' : M.Adj eL b := (I.hadj _ _).mpr ⟨heq, by linarith [I.hlr eL, heL_min b (Finset.mem_univ b)], h⟩
                have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                rw [← this]; exact SimpleGraph.dist_le _
              omega
            obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt eL (p.getVert 2) (I.l b) heL_lt_b (by linarith [I.hlr (p.getVert 2)]) (p.take 2)
            have hle_u : M.dist eL u ≤ 2 := by
              have := SimpleGraph.dist_le ((p.take 2).takeUntil u huS)
              have hlen := SimpleGraph.Walk.length_takeUntil_le_length (p.take 2) huS
              have ht : (p.take 2).length ≤ 2 := by simp
              omega
            have hub : M.dist u b ≤ 1 := by
              by_cases heq : u = b; rw [heq, SimpleGraph.dist_self]; omega
              have ha' : M.Adj u b := (I.hadj _ _).mpr ⟨heq, by linarith [I.hlr b], hur⟩
              have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
              rw [← this]; exact SimpleGraph.dist_le _
            have htri : M.dist eL b ≤ M.dist eL u + M.dist u b := by
              obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist eL u
              obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist u b
              have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
            omega
        -- Hence γ preserves {EL, ER}, so γ² preserves EL, ER, CR, BR!
        have hEL_ER_disj : Disjoint EL ER := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; linarith [hEL_lt_ER x hx1 x hx2, I.hlr x]
        have hγ_sphere : ∀ a b : V, M.dist (γ a) (γ b) = M.dist a b := fun a b => by
          apply le_antisymm
          · obtain ⟨p, hp⟩ := hconnM.exists_walk_length_eq_dist a b
            let fγ : M →g M := { toFun := γ, map_rel' := fun h => γ.map_rel_iff.mpr h }
            have hdist := SimpleGraph.dist_le (p.map fγ)
            rw [SimpleGraph.Walk.length_map, hp] at hdist; exact hdist
          · obtain ⟨p, hp⟩ := hconnM.exists_walk_length_eq_dist (γ a) (γ b)
            let fγi : M →g M := { toFun := γ.symm, map_rel' := fun h => γ.symm.map_rel_iff.mpr h }
            have hdist := SimpleGraph.dist_le (p.map fγi)
            rw [SimpleGraph.Walk.length_map, hp] at hdist
            change M.dist (γ.symm (γ a)) (γ.symm (γ b)) ≤ M.dist (γ a) (γ b) at hdist
            rwa [γ.symm_apply_apply, γ.symm_apply_apply] at hdist
        have hγ_dich : (∀ x : V, x ∈ EL ↔ γ x ∈ EL) ∧ (∀ y : V, y ∈ ER ↔ γ y ∈ ER) ∨
                       (∀ x : V, x ∈ EL ↔ γ x ∈ ER) ∧ (∀ y : V, y ∈ ER ↔ γ y ∈ EL) := by
          have hpair := hdiam_sides (γ eL) (γ eR) (by rw [hγ_sphere])
          have hsub_from_EL : ∀ a ∈ EL, ∀ b : V, M.dist a b = D → b ∈ ER := fun a ha b hab => by
            rcases hdiam_sides a b hab with ⟨_, hb⟩ | ⟨ha', _⟩
            · exact hb
            · exact (Finset.disjoint_left.mp hEL_ER_disj ha ha').elim
          have hsub_from_ER : ∀ b ∈ ER, ∀ a : V, M.dist a b = D → a ∈ EL := fun b hb a hab => by
            rcases hdiam_sides a b hab with ⟨ha, _⟩ | ⟨_, hb'⟩
            · exact ha
            · exact (Finset.disjoint_left.mp hEL_ER_disj hb' hb).elim
          rcases hpair with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · left
            have hER_sub : ER.image γ ⊆ ER := by
              intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
              exact hsub_from_EL (γ eL) hL (γ z) (by rw [hγ_sphere]; exact (Finset.mem_filter.mp hz).2)
            have hER_eq : ER.image γ = ER := Finset.eq_of_subset_of_card_le hER_sub (by rw [Finset.card_image_of_injective _ γ.injective])
            have hEL_sub : EL.image γ ⊆ EL := by
              intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
              exact hsub_from_ER (γ eR) hR (γ z) (by rw [hγ_sphere]; exact (Finset.mem_filter.mp hz).2)
            have hEL_eq : EL.image γ = EL := Finset.eq_of_subset_of_card_le hEL_sub (by rw [Finset.card_image_of_injective _ γ.injective])
            exact ⟨fun x => ⟨fun hx => hEL_eq ▸ Finset.mem_image_of_mem γ hx,
                     fun hx => by rw [← hEL_eq, Finset.mem_image] at hx; obtain ⟨z, hz, heq⟩ := hx; exact γ.injective heq ▸ hz⟩,
                   fun y => ⟨fun hy => hER_eq ▸ Finset.mem_image_of_mem γ hy,
                     fun hy => by rw [← hER_eq, Finset.mem_image] at hy; obtain ⟨z, hz, heq⟩ := hy; exact γ.injective heq ▸ hz⟩⟩
          · right
            have hER_sub : ER.image γ ⊆ EL := by
              intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
              exact hsub_from_ER (γ eL) hL (γ z) (by rw [M.dist_comm, hγ_sphere]; exact (Finset.mem_filter.mp hz).2)
            have hEL_sub : EL.image γ ⊆ ER := by
              intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
              exact hsub_from_EL (γ eR) hR (γ z) (by rw [M.dist_comm, hγ_sphere]; exact (Finset.mem_filter.mp hz).2)
            have hcard_eq : EL.card = ER.card := le_antisymm
              (by rw [← Finset.card_image_of_injective EL γ.injective]; exact Finset.card_le_card hEL_sub)
              (by rw [← Finset.card_image_of_injective ER γ.injective]; exact Finset.card_le_card hER_sub)
            have hER_eq : ER.image γ = EL := Finset.eq_of_subset_of_card_le hER_sub (by rw [Finset.card_image_of_injective _ γ.injective, hcard_eq])
            have hEL_eq : EL.image γ = ER := Finset.eq_of_subset_of_card_le hEL_sub (by rw [Finset.card_image_of_injective _ γ.injective, hcard_eq])
            exact ⟨fun x => ⟨fun hx => hEL_eq ▸ Finset.mem_image_of_mem γ hx,
                     fun hx => by rw [← hEL_eq, Finset.mem_image] at hx; obtain ⟨z, hz, heq⟩ := hx; exact γ.injective heq ▸ hz⟩,
                   fun y => ⟨fun hy => hER_eq ▸ Finset.mem_image_of_mem γ hy,
                     fun hy => by rw [← hER_eq, Finset.mem_image] at hy; obtain ⟨z, hz, heq⟩ := hy; exact γ.injective heq ▸ hz⟩⟩
        let gm2 : M ≃g M := γ.symm.trans γ.symm
        have hgm2_ER : ∀ v : V, v ∈ ER ↔ gm2 v ∈ ER := fun v => by
          change v ∈ ER ↔ γ.symm (γ.symm v) ∈ ER
          rcases hγ_dich with ⟨_, hR⟩ | ⟨hL, hR⟩
          · rw [hR (γ.symm (γ.symm v)), γ.apply_symm_apply, hR (γ.symm v), γ.apply_symm_apply]
          · rw [hR (γ.symm (γ.symm v)), γ.apply_symm_apply, hL (γ.symm v), γ.apply_symm_apply]
        have hgm2_CR : ∀ v : V, v ∈ CR ↔ gm2 v ∈ CR := fun v => by
          simp only [CR, Finset.mem_filter, Finset.mem_univ, true_and, hgm2_ER v]
          refine and_congr Iff.rfl ⟨?_, ?_⟩
          · rintro ⟨y, hy, ha⟩; exact ⟨gm2 y, (hgm2_ER y).mp hy, (gm2.map_rel_iff (a := v) (b := y)).mpr ha⟩
          · rintro ⟨y, hy, ha⟩; exact ⟨gm2.symm y, (hgm2_ER (gm2.symm y)).mpr (by simpa using hy),
              (gm2.map_rel_iff (a := v) (b := gm2.symm y)).mp (by simpa using ha)⟩
        have hgm2_BR : ∀ v : V, v ∈ BR ↔ gm2 v ∈ BR := fun v => by
          simp only [BR, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, hgm2_ER v, hgm2_CR v]
        -- Show S1 ⊆ BR and S2 ⊆ ER ∪ CR!
        have hS1_BR : ∀ x ∈ S1, x ∈ BR := by
          intro x hx
          have hx_eL : M.dist eL x ≤ 1 := by
            by_cases heq : eL = x; rw [heq, SimpleGraph.dist_self]; omega
            have ha : M.Adj eL x := (I.hadj eL x).mpr ⟨heq,
              by linarith [heL_min x (Finset.mem_univ x), I.hlr eL],
              by linarith [(hS1 x).mp hx, (hbounds eL).1]⟩
            have : (SimpleGraph.Walk.cons ha .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
          rcases Finset.mem_union.mp h with hE | hC
          · have := (Finset.mem_filter.mp hE).2; omega
          · obtain ⟨_, _, y, hyE, hxy⟩ := Finset.mem_filter.mp hC
            have hyD := (Finset.mem_filter.mp hyE).2
            have htri : M.dist eL y ≤ M.dist eL x + 1 := by
              obtain ⟨q, hq⟩ := hconnM.exists_walk_length_eq_dist eL x
              have := SimpleGraph.dist_le (q.append (SimpleGraph.Walk.cons hxy .nil))
              simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega
            omega
        have hS2_not_BR : ∀ y ∈ S2, y ∉ BR := by
          intro y hy hBR
          have hy_eR : M.dist y eR ≤ 1 := by
            by_cases heq : y = eR; rw [heq, SimpleGraph.dist_self]; omega
            have ha : M.Adj y eR := (I.hadj y eR).mpr ⟨heq, by linarith [heR_max y (Finset.mem_univ y), I.hlr eR],
              by linarith [(hbounds eR).2, (hS2 y).mp hy]⟩
            have : (SimpleGraph.Walk.cons ha .nil).length = 1 := rfl
            rw [← this]; exact SimpleGraph.dist_le _
          have htri : D ≤ M.dist eL y + M.dist y eR := by
            obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist eL y
            obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist y eR
            have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
          have hy_notE : y ∉ ER := fun h => (Finset.mem_sdiff.mp hBR).2 (Finset.mem_union_left _ h)
          have hy_notC : y ∉ CR := fun h => (Finset.mem_sdiff.mp hBR).2 (Finset.mem_union_right _ h)
          have hy_lt : M.dist eL y < D := lt_of_le_of_ne (hdiam eL y) (fun h => hy_notE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hy_eq : M.dist eL y = D - 1 := by omega
          have heR_ER : eR ∈ ER := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hy_ne_eR : y ≠ eR := fun h => hy_notE (h ▸ heR_ER)
          have hy_adj_eR : M.Adj y eR := (I.hadj y eR).mpr ⟨hy_ne_eR, by linarith [heR_max y (Finset.mem_univ y), I.hlr eR],
            by linarith [(hbounds eR).2, (hS2 y).mp hy]⟩
          exact hy_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_notE, eR, heR_ER, hy_adj_eR⟩)
        -- Key nested-neighborhood property between BR and CR: ∀ b ∈ BR, ∀ c ∈ CR, I.r b < I.r c!
        have hBR_lt_CR : ∀ b ∈ BR, ∀ c ∈ CR, I.r b < I.r c := by
          intro b hb c hc
          obtain ⟨_, _, y, hyE, hcy⟩ := Finset.mem_filter.mp hc
          have hb_notE : b ∉ ER := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ h)
          have hb_notC : b ∉ CR := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ h)
          have hna : ¬ M.Adj b y := fun ha => hb_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_notE, y, hyE, ha⟩)
          have hby_ne : b ≠ y := fun h => hb_notE (h ▸ hyE)
          have hcy' := (I.hadj c y).mp hcy
          have hby_lt : I.r b < I.l y := by
            by_contra hge; push Not at hge
            -- Since ¬ M.Adj b y and I.l y ≤ I.r b, we must have I.r y < I.l b!
            have hlt : I.r y < I.l b := by
              by_contra h; push Not at h; exact hna ((I.hadj b y).mpr ⟨hby_ne, h, hge⟩)
            -- Then eL -> b crosses y ⇒ dist(eL, y) <= dist(eL, b) <= D - 1 (contradicting y ∈ ER)!
            have hb_ltD : M.dist eL b < D := lt_of_le_of_ne (hdiam eL b) (fun h => hb_notE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            have hle := hdist_le_eL y b hlt
            -- Wait: hdist_le_eL says dist(y, b) <= dist(eL, b)! Instead use I.r eL < I.l y < I.r y < I.l b ⇒ dist(eL, y) <= dist(eL, b)!
            obtain ⟨q, hq⟩ := hconnM.exists_walk_length_eq_dist eL b
            have heL_lt_y : I.r eL < I.l y := by
              by_contra h; push Not at h
              have hle1 : M.dist eL y ≤ 1 := by
                by_cases heq : eL = y; rw [heq, SimpleGraph.dist_self]; omega
                have ha' : M.Adj eL y := (I.hadj _ _).mpr ⟨heq, by linarith [I.hlr eL, heL_min y (Finset.mem_univ y)], h⟩
                have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
                rw [← this]; exact SimpleGraph.dist_le _
              have := (Finset.mem_filter.mp hyE).2; omega
            obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt eL b (I.l y) heL_lt_y (by linarith [I.hlr y, I.hlr b]) q
            have hle_u : M.dist eL u ≤ q.length - 1 := by
              have hne_ub : u ≠ b := fun h => by rw [h] at hul; linarith [I.hlr y]
              -- Since u ∈ q.support and u ≠ b, takeUntil u has length <= q.length - 1!
              have htu := SimpleGraph.Walk.length_takeUntil_lt_length huS hne_ub
              have := SimpleGraph.dist_le (q.takeUntil u huS); omega
            have huy : M.dist u y ≤ 1 := by
              by_cases heq : u = y; rw [heq, SimpleGraph.dist_self]; omega
              have ha' : M.Adj u y := (I.hadj _ _).mpr ⟨heq, by linarith [I.hlr y], hur⟩
              have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl
              rw [← this]; exact SimpleGraph.dist_le _
            have htri : M.dist eL y ≤ M.dist eL u + M.dist u y := by
              obtain ⟨q1, hq1⟩ := hconnM.exists_walk_length_eq_dist eL u
              obtain ⟨q2, hq2⟩ := hconnM.exists_walk_length_eq_dist u y
              have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
            have hyD := (Finset.mem_filter.mp hyE).2; omega
          linarith
        -- Hence ∀ c ∈ CR, N_M(c) ∩ BR = N_M(gm2 c) ∩ BR!
        have hCR_same_BR : ∀ c ∈ CR, ∀ b ∈ BR, M.Adj b c ↔ M.Adj b (gm2 c) := by
          intro c hc
          have hc' : gm2 c ∈ CR := (hgm2_CR c).mp hc
          have hcard : (M.neighborFinset c ∩ BR).card = (M.neighborFinset (gm2 c) ∩ BR).card := by
            refine Finset.card_bij (fun b _ => gm2 b) ?_ ?_ ?_
            · intro b hb; obtain ⟨hbc, hbB⟩ := Finset.mem_inter.mp hb
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((gm2.map_rel_iff (a := c) (b := b)).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hbc)), (hgm2_BR b).mp hbB⟩
            · intro _ _ _ _ h; exact gm2.injective h
            · intro b hb; obtain ⟨hbc, hbB⟩ := Finset.mem_inter.mp hb
              exact ⟨gm2.symm b, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((gm2.map_rel_iff (a := c) (b := gm2.symm b)).mp (by simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hbc)), (hgm2_BR (gm2.symm b)).mpr (by simpa using hbB)⟩, gm2.apply_symm_apply b⟩
          have hchar : ∀ z ∈ CR, ∀ b ∈ BR, M.Adj b z ↔ I.l z ≤ I.r b := fun z hz b hb => by
            rw [I.hadj]
            have hne : b ≠ z := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (h ▸ hz))
            have hlt := hBR_lt_CR b hb z hz
            exact ⟨fun h => h.2.2, fun h => ⟨hne, by linarith [I.hlr b], h⟩⟩
          have hset_eq : M.neighborFinset c ∩ BR = M.neighborFinset (gm2 c) ∩ BR := by
            rcases le_total (I.l c) (I.l (gm2 c)) with hle | hle
            · refine (Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard)).symm
              intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hb
              rw [SimpleGraph.mem_neighborFinset] at h1
              refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, h2⟩
              exact ((hchar c hc b h2).mpr (le_trans hle ((hchar (gm2 c) hc' b h2).mp h1.symm))).symm
            · refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard.symm)
              intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hb
              rw [SimpleGraph.mem_neighborFinset] at h1
              refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, h2⟩
              exact ((hchar (gm2 c) hc' b h2).mpr (le_trans hle ((hchar c hc b h2).mp h1.symm))).symm
          intro b hb
          have hmem : b ∈ M.neighborFinset c ∩ BR ↔ b ∈ M.neighborFinset (gm2 c) ∩ BR := by rw [hset_eq]
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hb, and_true] at hmem
          exact ⟨fun h => (hmem.mp h.symm).symm, fun h => (hmem.mpr h.symm).symm⟩
        -- Build explicit σ(x) := if x ∈ BR then x else gm2 x!
        have hno_BR_ER : ∀ b ∈ BR, ∀ y ∈ ER, ¬ M.Adj b y := fun b hb y hy ha =>
          (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ h), y, hy, ha⟩))
        let fσ : V → V := fun v => if v ∈ BR then v else gm2 v
        let gσ : V → V := fun v => if v ∈ BR then v else gm2.symm v
        let σM : M ≃g M :=
          { toEquiv := ⟨fσ, gσ,
              (fun v => by
                dsimp only [fσ, gσ]
                by_cases hv : v ∈ BR
                · rw [if_pos hv, if_pos hv]
                · rw [if_neg hv, if_neg (mt (hgm2_BR v).mpr hv), gm2.symm_apply_apply]),
              (fun v => by
                dsimp only [fσ, gσ]
                by_cases hv : v ∈ BR
                · rw [if_pos hv, if_pos hv]
                · have hnot : gm2.symm v ∉ BR := fun h => by
                    have h1 := (hgm2_BR (gm2.symm v)).mp h
                    rw [gm2.apply_symm_apply] at h1; exact hv h1
                  rw [if_neg hv, if_neg hnot, gm2.apply_symm_apply])⟩,
            map_rel_iff' := fun {x y} => by
              change M.Adj (fσ x) (fσ y) ↔ M.Adj x y
              by_cases hx : x ∈ BR <;> by_cases hy : y ∈ BR
              · simp only [fσ, if_pos hx, if_pos hy]
              · simp only [fσ, if_pos hx, if_neg hy]
                have hyUC : y ∈ ER ∪ CR := by
                  by_contra h; exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
                rcases Finset.mem_union.mp hyUC with hyE | hyC
                · exact iff_of_false (hno_BR_ER x hx (gm2 y) ((hgm2_ER y).mp hyE)) (hno_BR_ER x hx y hyE)
                · exact (hCR_same_BR y hyC x hx).symm
              · simp only [fσ, if_neg hx, if_pos hy]
                have hxUC : x ∈ ER ∪ CR := by
                  by_contra h; exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
                rcases Finset.mem_union.mp hxUC with hxE | hxC
                · exact iff_of_false (fun h => hno_BR_ER y hy (gm2 x) ((hgm2_ER x).mp hxE) h.symm)
                    (fun h => hno_BR_ER y hy x hxE h.symm)
                · exact ⟨fun h => ((hCR_same_BR x hxC y hy).mpr h.symm).symm,
                         fun h => ((hCR_same_BR x hxC y hy).mp h.symm).symm⟩
              · simp only [fσ, if_neg hx, if_neg hy]; exact gm2.map_rel_iff (a := x) (b := y) }
        -- Compose τ := γ.trans σM!
        refine ⟨γ.trans σM, fun v => ?_, fun v => ?_⟩
        · change v ∈ S2 ↔ fσ (γ v) ∈ S1
          by_cases hv : v ∈ S2
          · have hγv : γ v ∈ S1 := (hγ v).mp hv
            have hBR : γ v ∈ BR := hS1_BR (γ v) hγv
            simp only [fσ, if_pos hBR]; exact iff_of_true hv hγv
          · have hnot1 : γ v ∉ S1 := mt (hγ v).mpr hv
            by_cases hBR : γ v ∈ BR
            · simp only [fσ, if_pos hBR]; exact iff_of_false hv hnot1
            · simp only [fσ, if_neg hBR]
              exact iff_of_false hv (fun h => (mt (hgm2_BR (γ v)).mpr hBR) (hS1_BR _ h))
        · change v ∈ S1 ↔ fσ (γ v) ∈ S2
          by_cases hBR : γ v ∈ BR
          · simp only [fσ, if_pos hBR]
            have hnot2 : γ v ∉ S2 := fun h => hS2_not_BR (γ v) h hBR
            have hnot1 : v ∉ S1 := fun hv1 => by
              have hγv_in : gm2 (γ v) ∈ S2 := by
                change γ.symm (γ.symm (γ v)) ∈ S2; rw [γ.symm_apply_apply]; exact (hγ (γ.symm v)).mpr (by simpa using hv1)
              exact hS2_not_BR (gm2 (γ v)) hγv_in ((hgm2_BR (γ v)).mp hBR)
            exact iff_of_false hnot1 hnot2
          · simp only [fσ, if_neg hBR]
            change v ∈ S1 ↔ γ.symm (γ.symm (γ v)) ∈ S2
            rw [γ.symm_apply_apply]
            have := (hγ (γ.symm v)).symm; simpa using this

/- Complete Case 4c: |pVmax G| = 1, |F1| = 1, |F2| = 2! -/
lemma reconst_case_4c {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    {aG aH f1 f2 f2' g1 g2 g2' : Fin n}
    (hfne : f2 ≠ f2') (hgne : g2 ≠ g2')
    (hVG : pVmax G = {aG}) (hVH : pVmax H = {aH})
    (hF1G_eq : pF1 IG = {f1}) (hF2G_eq : pF2 IG = {f2, f2'})
    (hF1H_eq : pF1 IH = {g1}) (hF2H_eq : pF2 IH = {g2, g2'})
    (hsubG : ∀ u : Fin n, u ≠ f2 → G.Adj f2' u → G.Adj f2 u)
    (hsubH : ∀ w : Fin n, w ≠ g2 → H.Adj g2' w → H.Adj g2 w)
    (hf2'E : f2' ∈ pE G) (hg2'E : g2' ∈ pE H)
    (σ : Fin n ≃ Fin n)
    (hσf1 : σ f1 = g1) (hσf2' : σ f2' = g2')
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    Nonempty (G ≃g H) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hnbdeg := kelly_nbhd_deg_count_eq (by omega) G H σ cards
  have hf1_mem : f1 ∈ pF1 IG := by rw [hF1G_eq]; exact Finset.mem_singleton_self f1
  have hg1_mem : g1 ∈ pF1 IH := by rw [hF1H_eq]; exact Finset.mem_singleton_self g1
  have hf2_mem : f2 ∈ pF2 IG := by rw [hF2G_eq]; exact Finset.mem_insert_self f2 {f2'}
  have hf2'_mem : f2' ∈ pF2 IG := by rw [hF2G_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f2')
  have hg2_mem : g2 ∈ pF2 IH := by rw [hF2H_eq]; exact Finset.mem_insert_self g2 {g2'}
  have hg2'_mem : g2' ∈ pF2 IH := by rw [hF2H_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self g2')
  have haGV : aG ∈ pVmax G := by rw [hVG]; exact Finset.mem_singleton_self aG
  have haHV : aH ∈ pVmax H := by rw [hVH]; exact Finset.mem_singleton_self aH
  have hf1_lt : IG.r f1 < IG.l aG := (mem_pF1 IG f1).mp hf1_mem aG haGV
  have hf2_gt : IG.r aG < IG.l f2 := (mem_pF2 IG f2).mp hf2_mem aG haGV
  have hf2'_gt : IG.r aG < IG.l f2' := (mem_pF2 IG f2').mp hf2'_mem aG haGV
  have hg1_lt : IH.r g1 < IH.l aH := (mem_pF1 IH g1).mp hg1_mem aH haHV
  have hg2_gt : IH.r aH < IH.l g2 := (mem_pF2 IH g2).mp hg2_mem aH haHV
  have hg2'_gt : IH.r aH < IH.l g2' := (mem_pF2 IH g2').mp hg2'_mem aH haHV
  have hf1_ne_f2' : f1 ≠ f2' := fun h => by rw [h] at hf1_lt; linarith [IG.hlr f2', IG.hlr aG]
  have hf1_ne_f2 : f1 ≠ f2 := fun h => by rw [h] at hf1_lt; linarith [IG.hlr f2, IG.hlr aG]
  have hg1_ne_g2' : g1 ≠ g2' := fun h => by rw [h] at hg1_lt; linarith [IH.hlr g2', IH.hlr aH]
  have hg1_ne_g2 : g1 ≠ g2 := fun h => by rw [h] at hg1_lt; linarith [IH.hlr g2, IH.hlr aH]
  have haG_ne_f1 : aG ≠ f1 := fun h => by rw [h] at hf1_lt; linarith [IG.hlr f1]
  have haG_ne_f2 : aG ≠ f2 := fun h => by rw [h] at hf2_gt; linarith [IG.hlr f2]
  have haG_ne_f2' : aG ≠ f2' := fun h => by rw [h] at hf2'_gt; linarith [IG.hlr f2']
  have haH_ne_g1 : aH ≠ g1 := fun h => by rw [h] at hg1_lt; linarith [IH.hlr g1]
  have haH_ne_g2 : aH ≠ g2 := fun h => by rw [h] at hg2_gt; linarith [IH.hlr g2]
  have haH_ne_g2' : aH ≠ g2' := fun h => by rw [h] at hg2'_gt; linarith [IH.hlr g2']
  -- Every vertex outside {aG, f1, f2, f2'} is adjacent to aG!
  have haG_adj : ∀ v : Fin n, v ≠ aG → (G.Adj aG v ↔ v ≠ f1 ∧ v ≠ f2 ∧ v ≠ f2') := by
    intro v hva
    have hflG := pBulk_flanks_of_tidy IG hIG hconnG
    constructor
    · intro ha
      have hv' := (IG.hadj aG v).mp ha
      exact ⟨fun h => by rw [h] at hv'; linarith, fun h => by rw [h] at hv'; linarith, fun h => by rw [h] at hv'; linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have hv_not1 : v ∉ pF1 IG := by rw [hF1G_eq, Finset.mem_singleton]; exact h1
      have hv_not2 : v ∉ pF2 IG := by rw [hF2G_eq, Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h2, h3⟩
      rw [mem_pF1] at hv_not1; rw [mem_pF2] at hv_not2; push Not at hv_not1 hv_not2
      obtain ⟨s1, hs1, h1'⟩ := hv_not1; obtain ⟨s2, hs2, h2'⟩ := hv_not2
      rw [hVG, Finset.mem_singleton] at hs1 hs2; rw [hs1] at h1'; rw [hs2] at h2'
      exact (IG.hadj aG v).mpr ⟨hva.symm, h1', h2'⟩
  have haH_adj : ∀ w : Fin n, w ≠ aH → (H.Adj aH w ↔ w ≠ g1 ∧ w ≠ g2 ∧ w ≠ g2') := by
    intro w hwa; constructor
    · intro ha; have hw' := (IH.hadj aH w).mp ha
      exact ⟨fun h => by rw [h] at hw'; linarith, fun h => by rw [h] at hw'; linarith, fun h => by rw [h] at hw'; linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have hw_not1 : w ∉ pF1 IH := by rw [hF1H_eq, Finset.mem_singleton]; exact h1
      have hw_not2 : w ∉ pF2 IH := by rw [hF2H_eq, Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨h2, h3⟩
      rw [mem_pF1] at hw_not1; rw [mem_pF2] at hw_not2; push Not at hw_not1 hw_not2
      obtain ⟨s1, hs1, h1'⟩ := hw_not1; obtain ⟨s2, hs2, h2'⟩ := hw_not2
      rw [hVH, Finset.mem_singleton] at hs1 hs2; rw [hs1] at h1'; rw [hs2] at h2'
      exact (IH.hadj aH w).mpr ⟨hwa.symm, h1', h2'⟩
  -- Extract φ1 : G - f1 ≃g H - g1 and φ2' : G - f2' ≃g H - g2'!
  rcases cards f1 with ⟨φ1_raw⟩
  let φ1 : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)) := hσf1 ▸ φ1_raw
  rcases cards f2' with ⟨φ2'_raw⟩
  let φ2' : G.induce ({f2'}ᶜ : Set (Fin n)) ≃g H.induce ({g2'}ᶜ : Set (Fin n)) := hσf2' ▸ φ2'_raw
  -- Show φ1 maps aG ↦ aH and {f2, f2'} ↔ {g2, g2'}!
  have hf1E : f1 ∈ pE G := by
    obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG ⟨f1, hf1_mem⟩
    rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
  have hg1E : g1 ∈ pE H := by
    obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IH hIH hconnH ⟨g1, hg1_mem⟩
    rw [hF1H_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
  have hiiiG1 := lem_connected_vmaxdeg_iii (by omega) f1 (pE_subset_flanks G hf1E)
  have hiiiH1 := lem_connected_vmaxdeg_iii (by omega) g1 (pE_subset_flanks H hg1E)
  have hiiiG2' := lem_connected_vmaxdeg_iii (by omega) f2' (pE_subset_flanks G hf2'E)
  have hiiiH2' := lem_connected_vmaxdeg_iii (by omega) g2' (pE_subset_flanks H hg2'E)
  have hφ1_a : (φ1 ⟨aG, haG_ne_f1⟩).1 = aH := by
    have h1 := (mem_pVmax_iso φ1 ⟨aG, haG_ne_f1⟩).mp ((hiiiG1.2.1 _).mpr haGV)
    have h2 := (hiiiH1.2.1 _).mp h1; rwa [hVH, Finset.mem_singleton] at h2
  have hφ2'_a : (φ2' ⟨aG, haG_ne_f2'⟩).1 = aH := by
    have h1 := (mem_pVmax_iso φ2' ⟨aG, haG_ne_f2'⟩).mp ((hiiiG2'.2.1 _).mpr haGV)
    have h2 := (hiiiH2'.2.1 _).mp h1; rwa [hVH, Finset.mem_singleton] at h2
  -- Non-neighbors of aG in G - f1 are {f2, f2'}; in H - g1 are {g2, g2'}!
  have hφ1_f2 : (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 = g2 ∨ (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 = g2' := by
    have hnaG : ¬ G.Adj aG f2 := fun h => ((haG_adj f2 haG_ne_f2.symm).mp h).2.1 rfl
    have hnaH : ¬ H.Adj aH (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 := fun h => hnaG ((φ1.map_rel_iff (a := ⟨aG, haG_ne_f1⟩) (b := ⟨f2, hf1_ne_f2.symm⟩)).mp (by
      change H.Adj (φ1 ⟨aG, haG_ne_f1⟩).1 (φ1 ⟨f2, hf1_ne_f2.symm⟩).1; rw [hφ1_a]; exact h))
    have hne_a : (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 ≠ aH := fun h =>
      haG_ne_f2.symm (congrArg Subtype.val (φ1.injective (Subtype.ext (h.trans hφ1_a.symm))))
    have hnot := mt (haH_adj _ hne_a).mpr hnaH
    by_contra h; push Not at h
    exact hnot ⟨(φ1 ⟨f2, hf1_ne_f2.symm⟩).2, h.1, h.2⟩
  have hφ1_f2' : (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 = g2 ∨ (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 = g2' := by
    have hnaG : ¬ G.Adj aG f2' := fun h => ((haG_adj f2' haG_ne_f2'.symm).mp h).2.2 rfl
    have hnaH : ¬ H.Adj aH (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 := fun h => hnaG ((φ1.map_rel_iff (a := ⟨aG, haG_ne_f1⟩) (b := ⟨f2', hf1_ne_f2'.symm⟩)).mp (by
      change H.Adj (φ1 ⟨aG, haG_ne_f1⟩).1 (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1; rw [hφ1_a]; exact h))
    have hne_a : (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 ≠ aH := fun h =>
      haG_ne_f2'.symm (congrArg Subtype.val (φ1.injective (Subtype.ext (h.trans hφ1_a.symm))))
    have hnot := mt (haH_adj _ hne_a).mpr hnaH
    by_contra h; push Not at h
    exact hnot ⟨(φ1 ⟨f2', hf1_ne_f2'.symm⟩).2, h.1, h.2⟩
  have hφ1_ne : (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 ≠ (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 := fun h =>
    hfne (congrArg Subtype.val (φ1.injective (Subtype.ext h)))
  have hadj2 : G.Adj f2 f2' ↔ H.Adj g2 g2' := by
    have h := φ1.map_rel_iff (a := ⟨f2, hf1_ne_f2.symm⟩) (b := ⟨f2', hf1_ne_f2'.symm⟩)
    rcases hφ1_f2 with h1 | h1 <;> rcases hφ1_f2' with h2 | h2
    · exact (hφ1_ne (h1.trans h2.symm)).elim
    · exact (by change H.Adj (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 ↔ G.Adj f2 f2' at h; rw [h1, h2] at h; exact h.symm)
    · exact (by change H.Adj (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 ↔ G.Adj f2 f2' at h; rw [h1, h2] at h; exact h.symm.trans ⟨Adj.symm, Adj.symm⟩)
    · exact (hφ1_ne (h1.trans h2.symm)).elim
  have hna_f1_f2 : ¬ G.Adj f1 f2 := fun ha => by have := (IG.hadj f1 f2).mp ha; linarith [IG.hlr aG]
  have hna_f1_f2' : ¬ G.Adj f1 f2' := fun ha => by have := (IG.hadj f1 f2').mp ha; linarith [IG.hlr aG]
  have hna_g1_g2 : ¬ H.Adj g1 g2 := fun ha => by have := (IH.hadj g1 g2).mp ha; linarith [IH.hlr aH]
  have hna_g1_g2' : ¬ H.Adj g1 g2' := fun ha => by have := (IH.hadj g1 g2').mp ha; linarith [IH.hlr aH]
  have hdeg2 : G.degree f2 = H.degree g2 := by
    have hdG2 : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨f2, hf1_ne_f2.symm⟩ = G.degree f2 := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_f1_f2]
    have hdG2' : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨f2', hf1_ne_f2'.symm⟩ = G.degree f2' := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_f1_f2']
    have hdH2 : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨g2, hg1_ne_g2.symm⟩ = H.degree g2 := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_g1_g2]
    have hdH2' : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨g2', hg1_ne_g2'.symm⟩ = H.degree g2' := by
      rw [degree_induce_compl]; dsimp only; rw [if_neg hna_g1_g2']
    have hdeg2' : G.degree f2' = H.degree g2' := by rw [← hσf2']; exact hdeg f2'
    rcases hφ1_f2 with h1 | h1
    · have hdeq := φ1.degree_eq ⟨f2, hf1_ne_f2.symm⟩
      rw [show φ1 ⟨f2, hf1_ne_f2.symm⟩ = ⟨g2, hg1_ne_g2.symm⟩ from Subtype.ext h1, hdG2, hdH2] at hdeq; exact hdeq.symm
    · have h2 : (φ1 ⟨f2', hf1_ne_f2'.symm⟩).1 = g2 := hφ1_f2'.resolve_right (fun h => hφ1_ne (h1.trans h.symm))
      have hdeq1 := φ1.degree_eq ⟨f2, hf1_ne_f2.symm⟩
      have hdeq2 := φ1.degree_eq ⟨f2', hf1_ne_f2'.symm⟩
      rw [show φ1 ⟨f2, hf1_ne_f2.symm⟩ = ⟨g2', hg1_ne_g2'.symm⟩ from Subtype.ext h1, hdG2, hdH2'] at hdeq1
      rw [show φ1 ⟨f2', hf1_ne_f2'.symm⟩ = ⟨g2, hg1_ne_g2.symm⟩ from Subtype.ext h2, hdG2', hdH2] at hdeq2
      omega
  -- Check where φ2' maps f2 (must be g1 or g2, the non-neighbors of aH in H - g2')!
  have hφ2'_f2 : (φ2' ⟨f2, hfne⟩).1 = g1 ∨ (φ2' ⟨f2, hfne⟩).1 = g2 := by
    have hnaG : ¬ G.Adj aG f2 := fun h => ((haG_adj f2 haG_ne_f2.symm).mp h).2.1 rfl
    have hnaH : ¬ H.Adj aH (φ2' ⟨f2, hfne⟩).1 := fun h => hnaG ((φ2'.map_rel_iff (a := ⟨aG, haG_ne_f2'⟩) (b := ⟨f2, hfne⟩)).mp (by
      change H.Adj (φ2' ⟨aG, haG_ne_f2'⟩).1 (φ2' ⟨f2, hfne⟩).1; rw [hφ2'_a]; exact h))
    have hne_a : (φ2' ⟨f2, hfne⟩).1 ≠ aH := fun h =>
      haG_ne_f2.symm (congrArg Subtype.val (φ2'.injective (Subtype.ext (h.trans hφ2'_a.symm))))
    have hnot := mt (haH_adj _ hne_a).mpr hnaH
    by_contra h; push Not at h
    exact hnot ⟨h.1, h.2, (φ2' ⟨f2, hfne⟩).2⟩
  rcases hφ2'_f2 with hswap | haligned
  swap
  · exact reconst_case4_of_aligned_card hn IG IH hfne hgne hF2G_eq hF2H_eq hsubG hsubH hadj2 hdeg2
      (fun d => by rw [← hσf2']; exact hnbdeg f2' d) φ2' haligned
  · -- ORIENTATION-REVERSING CASE: φ2' maps f1 ↦ g2, f2 ↦ g1!
    have hφ2'_f1 : (φ2' ⟨f1, hf1_ne_f2'⟩).1 = g2 := by
      have hnaG : ¬ G.Adj aG f1 := fun h => ((haG_adj f1 haG_ne_f1.symm).mp h).1 rfl
      have hnaH : ¬ H.Adj aH (φ2' ⟨f1, hf1_ne_f2'⟩).1 := fun h => hnaG ((φ2'.map_rel_iff (a := ⟨aG, haG_ne_f2'⟩) (b := ⟨f1, hf1_ne_f2'⟩)).mp (by
        change H.Adj (φ2' ⟨aG, haG_ne_f2'⟩).1 (φ2' ⟨f1, hf1_ne_f2'⟩).1; rw [hφ2'_a]; exact h))
      have hne_a : (φ2' ⟨f1, hf1_ne_f2'⟩).1 ≠ aH := fun h =>
        haG_ne_f1.symm (congrArg Subtype.val (φ2'.injective (Subtype.ext (h.trans hφ2'_a.symm))))
      have hnot := mt (haH_adj _ hne_a).mpr hnaH
      have hne_g1 : (φ2' ⟨f1, hf1_ne_f2'⟩).1 ≠ g1 := fun h =>
        hf1_ne_f2 (congrArg Subtype.val (φ2'.injective (Subtype.ext (h.trans hswap.symm))))
      by_contra hne_g2
      exact hnot ⟨hne_g1, hne_g2, (φ2' ⟨f1, hf1_ne_f2'⟩).2⟩
    -- Adjust φ1 to φ1' with φ1' aG = aH, φ1' f2 = g2, φ1' f2' = g2'!
    obtain ⟨φ1', hφ1'_a, hφ1'_f2, hφ1'_f2'⟩ : ∃ ψ : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)),
        (ψ ⟨aG, haG_ne_f1⟩).1 = aH ∧ (ψ ⟨f2, hf1_ne_f2.symm⟩).1 = g2 ∧ (ψ ⟨f2', hf1_ne_f2'.symm⟩).1 = g2' := by
      rcases hφ1_f2' with h2 | h2'
      · have h1 : (φ1 ⟨f2, hf1_ne_f2.symm⟩).1 = g2' := hφ1_f2.resolve_left (fun h => hφ1_ne (h.trans h2.symm))
        have hdeg_g2_eq : H.degree g2' = H.degree g2 := by
          have hdeq := φ1.degree_eq ⟨f2', hf1_ne_f2'.symm⟩
          have hdG2' : (G.induce ({f1}ᶜ : Set (Fin n))).degree ⟨f2', hf1_ne_f2'.symm⟩ = G.degree f2' := by
            rw [degree_induce_compl]; dsimp only; rw [if_neg hna_f1_f2']
          have hdH2 : (H.induce ({g1}ᶜ : Set (Fin n))).degree ⟨g2, hg1_ne_g2.symm⟩ = H.degree g2 := by
            rw [degree_induce_compl]; dsimp only; rw [if_neg hna_g1_g2]
          rw [show φ1 ⟨f2', hf1_ne_f2'.symm⟩ = ⟨g2, hg1_ne_g2.symm⟩ from Subtype.ext h2, hdG2', hdH2] at hdeq
          have hdeg2' : G.degree f2' = H.degree g2' := by rw [← hσf2']; exact hdeg f2'
          omega
        have htwin_g2 : ∀ w : Fin n, w ≠ g2 → w ≠ g2' → (H.Adj g2' w ↔ H.Adj g2 w) := by
          have hsub : (H.neighborFinset g2').erase g2 ⊆ (H.neighborFinset g2).erase g2' := by
            intro w hw; obtain ⟨hw2, hwN⟩ := Finset.mem_erase.mp hw
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
            exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH w hw2 hadj)⟩
          have hcard : ((H.neighborFinset g2).erase g2').card ≤ ((H.neighborFinset g2').erase g2).card := by
            by_cases ha : H.Adj g2 g2'
            · rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
            · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                  Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
          have heq := Finset.eq_of_subset_of_card_le hsub hcard
          intro w hw2 hw2'
          have hmem : w ∈ (H.neighborFinset g2').erase g2 ↔ w ∈ (H.neighborFinset g2).erase g2' := by rw [heq]
          simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hw2, hw2', true_and, ne_eq, not_false_eq_true] at hmem
          exact hmem
        let a0 : ({g1}ᶜ : Set (Fin n)) := ⟨g2, hg1_ne_g2.symm⟩
        let b0 : ({g1}ᶜ : Set (Fin n)) := ⟨g2', hg1_ne_g2'.symm⟩
        let sw : H.induce ({g1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)) :=
          { toEquiv := Equiv.swap a0 b0
            map_rel_iff' := fun {x y} => by
              change H.Adj (Equiv.swap a0 b0 x).1 (Equiv.swap a0 b0 y).1 ↔ H.Adj x.1 y.1
              by_cases hx0 : x = a0
              · subst x; rw [Equiv.swap_apply_left]
                by_cases hy0 : y = a0; subst y; rw [Equiv.swap_apply_left]; simp
                by_cases hy1 : y = b0; subst y; rw [Equiv.swap_apply_right]; exact ⟨Adj.symm, Adj.symm⟩
                rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1]; exact htwin_g2 y.1 (fun h => hy0 (Subtype.ext h)) (fun h => hy1 (Subtype.ext h))
              · by_cases hx1 : x = b0
                · subst x; rw [Equiv.swap_apply_right]
                  by_cases hy0 : y = a0; subst y; rw [Equiv.swap_apply_left]; exact ⟨Adj.symm, Adj.symm⟩
                  by_cases hy1 : y = b0; subst y; rw [Equiv.swap_apply_right]; simp
                  rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1]; exact (htwin_g2 y.1 (fun h => hy0 (Subtype.ext h)) (fun h => hy1 (Subtype.ext h))).symm
                · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
                  by_cases hy0 : y = a0
                  · subst y; rw [Equiv.swap_apply_left]
                    have h := htwin_g2 x.1 (fun h => hx0 (Subtype.ext h)) (fun h => hx1 (Subtype.ext h))
                    exact ⟨fun ha => (h.mp ha.symm).symm, fun ha => (h.mpr ha.symm).symm⟩
                  · by_cases hy1 : y = b0
                    · subst y; rw [Equiv.swap_apply_right]
                      have h := htwin_g2 x.1 (fun h => hx0 (Subtype.ext h)) (fun h => hx1 (Subtype.ext h))
                      exact ⟨fun ha => (h.mpr ha.symm).symm, fun ha => (h.mp ha.symm).symm⟩
                    · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1] }
        refine ⟨φ1.trans sw, ?_, ?_, ?_⟩
        · change (Equiv.swap a0 b0 (φ1 ⟨aG, haG_ne_f1⟩)).1 = aH
          have h1' : φ1 ⟨aG, haG_ne_f1⟩ ≠ a0 := fun h => haH_ne_g2 (hφ1_a.symm.trans (congrArg Subtype.val h))
          have h2' : φ1 ⟨aG, haG_ne_f1⟩ ≠ b0 := fun h => haH_ne_g2' (hφ1_a.symm.trans (congrArg Subtype.val h))
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2']; exact hφ1_a
        · change (Equiv.swap a0 b0 (φ1 ⟨f2, hf1_ne_f2.symm⟩)).1 = g2
          rw [show φ1 ⟨f2, hf1_ne_f2.symm⟩ = b0 from Subtype.ext h1, Equiv.swap_apply_right]
        · change (Equiv.swap a0 b0 (φ1 ⟨f2', hf1_ne_f2'.symm⟩)).1 = g2'
          rw [show φ1 ⟨f2', hf1_ne_f2'.symm⟩ = a0 from Subtype.ext h2, Equiv.swap_apply_left]
      · exact ⟨φ1, hφ1_a, hφ1_f2.resolve_right (fun h => hφ1_ne (h.trans h2'.symm)), h2'⟩
    -- Build M := G[V \ {aG, f1, f2, f2'}] and γ := φ2'⁻¹ ∘ φ1' : M ≃g M mapping S2 ↦ S1!
    let Vm : Set (Fin n) := {v : Fin n | v ≠ aG ∧ v ≠ f1 ∧ v ≠ f2 ∧ v ≠ f2'}
    let VmH : Set (Fin n) := {w : Fin n | w ≠ aH ∧ w ≠ g1 ∧ w ≠ g2 ∧ w ≠ g2'}
    have hφ1'_Vm : ∀ x : ({f1}ᶜ : Set (Fin n)), x.1 ∈ Vm ↔ (φ1' x).1 ∈ VmH := fun x => by
      simp only [Vm, VmH, Set.mem_ofPred_eq]
      have h1 : x.1 ≠ aG ↔ (φ1' x).1 ≠ aH := not_congr ⟨fun h => by
        have : x = ⟨aG, haG_ne_f1⟩ := Subtype.ext h; rw [this]; exact hφ1'_a,
        fun h => congrArg Subtype.val (φ1'.injective (Subtype.ext (h.trans hφ1'_a.symm)))⟩
      have h2 : x.1 ≠ f2 ↔ (φ1' x).1 ≠ g2 := not_congr ⟨fun h => by
        have : x = ⟨f2, hf1_ne_f2.symm⟩ := Subtype.ext h; rw [this]; exact hφ1'_f2,
        fun h => congrArg Subtype.val (φ1'.injective (Subtype.ext (h.trans hφ1'_f2.symm)))⟩
      have h3 : x.1 ≠ f2' ↔ (φ1' x).1 ≠ g2' := not_congr ⟨fun h => by
        have : x = ⟨f2', hf1_ne_f2'.symm⟩ := Subtype.ext h; rw [this]; exact hφ1'_f2',
        fun h => congrArg Subtype.val (φ1'.injective (Subtype.ext (h.trans hφ1'_f2'.symm)))⟩
      exact ⟨fun h => ⟨h1.mp h.1, (φ1' x).2, h2.mp h.2.2.1, h3.mp h.2.2.2⟩,
             fun h => ⟨h1.mpr h.1, x.2, h2.mpr h.2.2.1, h3.mpr h.2.2.2⟩⟩
    have hφ2'_Vm : ∀ x : ({f2'}ᶜ : Set (Fin n)), x.1 ∈ Vm ↔ (φ2' x).1 ∈ VmH := fun x => by
      simp only [Vm, VmH, Set.mem_ofPred_eq]
      have h1 : x.1 ≠ aG ↔ (φ2' x).1 ≠ aH := not_congr ⟨fun h => by
        have : x = ⟨aG, haG_ne_f2'⟩ := Subtype.ext h; rw [this]; exact hφ2'_a,
        fun h => congrArg Subtype.val (φ2'.injective (Subtype.ext (h.trans hφ2'_a.symm)))⟩
      have h2 : x.1 ≠ f1 ↔ (φ2' x).1 ≠ g2 := not_congr ⟨fun h => by
        have : x = ⟨f1, hf1_ne_f2'⟩ := Subtype.ext h; rw [this]; exact hφ2'_f1,
        fun h => congrArg Subtype.val (φ2'.injective (Subtype.ext (h.trans hφ2'_f1.symm)))⟩
      have h3 : x.1 ≠ f2 ↔ (φ2' x).1 ≠ g1 := not_congr ⟨fun h => by
        have : x = ⟨f2, hfne⟩ := Subtype.ext h; rw [this]; exact hswap,
        fun h => congrArg Subtype.val (φ2'.injective (Subtype.ext (h.trans hswap.symm)))⟩
      exact ⟨fun h => ⟨h1.mp h.1, h3.mp h.2.2.1, h2.mp h.2.1, (φ2' x).2⟩,
             fun h => ⟨h1.mpr h.1, h2.mpr h.2.2.1, h3.mpr h.2.1, x.2⟩⟩
    let γM : G.induce Vm ≃g G.induce Vm :=
      { toFun := fun x =>
          let y := φ1' ⟨x.1, x.2.2.1⟩
          have hyM : y.1 ∈ VmH := (hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2
          ⟨(φ2'.symm ⟨y.1, hyM.2.2.2⟩).1, (hφ2'_Vm (φ2'.symm ⟨y.1, hyM.2.2.2⟩)).mpr (by simpa using hyM)⟩
        invFun := fun x =>
          let y := φ2' ⟨x.1, x.2.2.2.2⟩
          have hyM : y.1 ∈ VmH := (hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2
          ⟨(φ1'.symm ⟨y.1, hyM.2.1⟩).1, (hφ1'_Vm (φ1'.symm ⟨y.1, hyM.2.1⟩)).mpr (by simpa using hyM)⟩
        left_inv := fun x => Subtype.ext (by
          change (φ1'.symm ⟨(φ2' (φ2'.symm ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, ((hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2).2.2.2⟩)).1, _⟩).1 = x.1
          have h1 : (φ2' (φ2'.symm ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, ((hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2).2.2.2⟩)).1 = (φ1' ⟨x.1, x.2.2.1⟩).1 :=
            congrArg Subtype.val (φ2'.apply_symm_apply _)
          have h2 : (⟨(φ2' (φ2'.symm ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, ((hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2).2.2.2⟩)).1,
              ((hφ2'_Vm (φ2'.symm ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, ((hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2).2.2.2⟩)).mp
                ((hφ2'_Vm (φ2'.symm ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, ((hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2).2.2.2⟩)).mpr
                  (by simpa using (hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2))).2.1⟩ : ({g1}ᶜ : Set (Fin n))) = φ1' ⟨x.1, x.2.2.1⟩ := Subtype.ext h1
          rw [h2, φ1'.symm_apply_apply])
        right_inv := fun x => Subtype.ext (by
          change (φ2'.symm ⟨(φ1' (φ1'.symm ⟨(φ2' ⟨x.1, x.2.2.2.2⟩).1, ((hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2).2.1⟩)).1, _⟩).1 = x.1
          have h1 : (φ1' (φ1'.symm ⟨(φ2' ⟨x.1, x.2.2.2.2⟩).1, ((hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2).2.1⟩)).1 = (φ2' ⟨x.1, x.2.2.2.2⟩).1 :=
            congrArg Subtype.val (φ1'.apply_symm_apply _)
          have h2 : (⟨(φ1' (φ1'.symm ⟨(φ2' ⟨x.1, x.2.2.2.2⟩).1, ((hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2).2.1⟩)).1,
              ((hφ1'_Vm (φ1'.symm ⟨(φ2' ⟨x.1, x.2.2.2.2⟩).1, ((hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2).2.1⟩)).mp
                ((hφ1'_Vm (φ1'.symm ⟨(φ2' ⟨x.1, x.2.2.2.2⟩).1, ((hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2).2.1⟩)).mpr
                  (by simpa using (hφ2'_Vm ⟨x.1, x.2.2.2.2⟩).mp x.2))).2.2.2⟩ : ({g2'}ᶜ : Set (Fin n))) = φ2' ⟨x.1, x.2.2.2.2⟩ := Subtype.ext h1
          rw [h2, φ2'.symm_apply_apply])
        map_rel_iff' := fun {x y} => by
          change G.Adj (φ2'.symm _).1 (φ2'.symm _).1 ↔ G.Adj x.1 y.1
          have h1 := (φ2'.symm.map_rel_iff (a := ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, ((hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2).2.2.2⟩)
            (b := ⟨(φ1' ⟨y.1, y.2.2.1⟩).1, ((hφ1'_Vm ⟨y.1, y.2.2.1⟩).mp y.2).2.2.2⟩))
          have h2 := φ1'.map_rel_iff (a := ⟨x.1, x.2.2.1⟩) (b := ⟨y.1, y.2.2.1⟩)
          exact h1.trans h2 }
    -- Apply extreme_swap_of_aut to M = G.induce Vm with L0 = IG.r f1, R0 = IG.l f2!
    let S1M : Finset Vm := Finset.univ.filter (fun x : Vm => G.Adj f1 x.1)
    let S2M : Finset Vm := Finset.univ.filter (fun x : Vm => G.Adj f2 x.1)
    have hboundsM : ∀ x : Vm, IG.r f1 < IG.r x.1 ∧ IG.l x.1 < IG.l f2 := fun x => by
      have ha := (haG_adj x.1 x.2.1).mpr ⟨x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      have ha' := (IG.hadj aG x.1).mp ha
      exact ⟨by linarith, by linarith⟩
    have hS1M : ∀ x : Vm, x ∈ S1M ↔ IG.l x.1 ≤ IG.r f1 := fun x => by
      simp only [S1M, Finset.mem_filter, Finset.mem_univ, true_and, IG.hadj]
      exact ⟨fun h => h.2.2, fun h => ⟨x.2.2.1.symm, by linarith [(hboundsM x).1, IG.hlr f1], h⟩⟩
    have hS2M : ∀ x : Vm, x ∈ S2M ↔ IG.l f2 ≤ IG.r x.1 := fun x => by
      simp only [S2M, Finset.mem_filter, Finset.mem_univ, true_and, IG.hadj]
      exact ⟨fun h => h.2.1, fun h => ⟨x.2.2.2.1.symm, h, by linarith [(hboundsM x).2, IG.hlr f2]⟩⟩
    have hS12_disj : Disjoint S1M S2M := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (hS1M x).mp hx1; have h2 := (hS2M x).mp hx2
      -- Then x contains [IG.r f1, IG.l f2] ⊇ [IG.l aG, IG.r aG], so x is adj to aG, f1, f2 AND every v ∈ Vm ⇒ deg_G(x) >= deg_G(aG) + 1!
      have hsub : insert f1 (pClosedNbhd G aG) ⊆ pClosedNbhd G x.1 := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hva
        · exact (mem_pClosedNbhd G x.1 v).mpr (Or.inr ((Finset.mem_filter.mp hx1).2.symm))
        · rw [mem_pClosedNbhd_overlap IG] at hva ⊢; exact ⟨by linarith, by linarith⟩
      have hf1_not : f1 ∉ pClosedNbhd G aG := by rw [mem_pClosedNbhd_overlap IG]; push Not; intro _; linarith
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hf1_not] at hcard
      have hna : aG ∉ G.neighborFinset aG := by simp [SimpleGraph.mem_neighborFinset]
      have hnx : x.1 ∉ G.neighborFinset x.1 := by simp [SimpleGraph.mem_neighborFinset]
      have ha_eq : pClosedNbhd G aG = insert aG (G.neighborFinset aG) := by ext z; simp [mem_pClosedNbhd, SimpleGraph.mem_neighborFinset]
      have hx_eq : pClosedNbhd G x.1 = insert x.1 (G.neighborFinset x.1) := by ext z; simp [mem_pClosedNbhd, SimpleGraph.mem_neighborFinset]
      rw [ha_eq, hx_eq, Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnx,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        (Finset.mem_filter.mp haGV).2] at hcard
      have hle := degree_le_pMaxDeg G x.1; omega
    have hγM_map : ∀ x : Vm, x ∈ S2M ↔ γM x ∈ S1M := fun x => by
      simp only [S1M, S2M, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : G.Adj f2 x.1 ↔ H.Adj g2 (φ1' ⟨x.1, x.2.2.1⟩).1 := by
        have := (φ1'.map_rel_iff (a := ⟨f2, hf1_ne_f2.symm⟩) (b := ⟨x.1, x.2.2.1⟩)).symm
        change G.Adj f2 x.1 ↔ H.Adj (φ1' ⟨f2, hf1_ne_f2.symm⟩).1 (φ1' ⟨x.1, x.2.2.1⟩).1 at this
        rwa [hφ1'_f2] at this
      have h2 : H.Adj g2 (φ1' ⟨x.1, x.2.2.1⟩).1 ↔ G.Adj f1 (γM x).1 := by
        have hyM := (hφ1'_Vm ⟨x.1, x.2.2.1⟩).mp x.2
        have := φ2'.symm.map_rel_iff (a := ⟨g2, hgne⟩) (b := ⟨(φ1' ⟨x.1, x.2.2.1⟩).1, hyM.2.2.2⟩)
        have hinv : φ2'.symm ⟨g2, hgne⟩ = ⟨f1, hf1_ne_f2'⟩ := by
          apply φ2'.injective; rw [φ2'.apply_symm_apply]; exact Subtype.ext hφ2'_f1.symm
        rw [hinv] at this; exact this.symm
      exact h1.trans h2
    obtain ⟨τM, hτM1, hτM2⟩ := extreme_swap_of_aut (Fintype.card Vm) le_rfl (IG.induce Vm)
      (IG.r f1) (IG.l f2) (by linarith [IG.hlr aG]) hboundsM S1M S2M hS1M hS2M hS12_disj γM hγM_map
    -- Extend τM to τ_card : G - f2' ≃g G - f2' fixing aG and swapping f1 ↔ f2!
    let fτ : ({f2'}ᶜ : Set (Fin n)) → ({f2'}ᶜ : Set (Fin n)) := fun x =>
      if h1 : x.1 = aG then ⟨aG, haG_ne_f2'⟩
      else if h2 : x.1 = f1 then ⟨f2, hfne⟩
      else if h3 : x.1 = f2 then ⟨f1, hf1_ne_f2'⟩
      else ⟨(τM ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩).1, (τM ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩).2.2.2.2⟩
    let gτ : ({f2'}ᶜ : Set (Fin n)) → ({f2'}ᶜ : Set (Fin n)) := fun x =>
      if h1 : x.1 = aG then ⟨aG, haG_ne_f2'⟩
      else if h2 : x.1 = f1 then ⟨f2, hfne⟩
      else if h3 : x.1 = f2 then ⟨f1, hf1_ne_f2'⟩
      else ⟨(τM.symm ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩).1, (τM.symm ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩).2.2.2.2⟩
    let τ_card : G.induce ({f2'}ᶜ : Set (Fin n)) ≃g G.induce ({f2'}ᶜ : Set (Fin n)) :=
      { toEquiv := ⟨fτ, gτ,
          fun x => Subtype.ext (by
            dsimp only [fτ, gτ]
            by_cases h1 : x.1 = aG
            · simp only [dif_pos h1]; exact h1.symm
            · by_cases h2 : x.1 = f1
              · simp only [dif_neg h1, dif_pos h2, dif_neg haG_ne_f2.symm, dif_neg hf1_ne_f2.symm]; exact h2.symm
              · by_cases h3 : x.1 = f2
                · simp only [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg haG_ne_f1.symm]; exact h3.symm
                · have ht := (τM ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩).2
                  simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg ht.1, dif_neg ht.2.1, dif_neg ht.2.2.1]
                  change (τM.symm (τM ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩)).1 = x.1; rw [τM.symm_apply_apply]),
          fun x => Subtype.ext (by
            dsimp only [fτ, gτ]
            by_cases h1 : x.1 = aG
            · simp only [dif_pos h1]; exact h1.symm
            · by_cases h2 : x.1 = f1
              · simp only [dif_neg h1, dif_pos h2, dif_neg haG_ne_f2.symm, dif_neg hf1_ne_f2.symm]; exact h2.symm
              · by_cases h3 : x.1 = f2
                · simp only [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg haG_ne_f1.symm]; exact h3.symm
                · have ht := (τM.symm ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩).2
                  simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg ht.1, dif_neg ht.2.1, dif_neg ht.2.2.1]
                  change (τM (τM.symm ⟨x.1, ⟨h1, h2, h3, x.2⟩⟩)).1 = x.1; rw [τM.apply_symm_apply])⟩
        map_rel_iff' := fun {x y} => by
          change G.Adj (fτ x).1 (fτ y).1 ↔ G.Adj x.1 y.1
          dsimp only [fτ]
          by_cases hx1 : x.1 = aG
          · rw [dif_pos hx1]; rw [hx1]
            by_cases hy1 : y.1 = aG; rw [dif_pos hy1, hy1]
            by_cases hy2 : y.1 = f1
            · rw [dif_neg hy1, dif_pos hy2, hy2]
              exact iff_of_false (fun h => ((haG_adj f2 haG_ne_f2.symm).mp h).2.1 rfl) (fun h => ((haG_adj f1 haG_ne_f1.symm).mp h).1 rfl)
            · by_cases hy3 : y.1 = f2
              · rw [dif_neg hy1, dif_neg hy2, dif_pos hy3, hy3]
                exact iff_of_false (fun h => ((haG_adj f1 haG_ne_f1.symm).mp h).1 rfl) (fun h => ((haG_adj f2 haG_ne_f2.symm).mp h).2.1 rfl)
              · rw [dif_neg hy1, dif_neg hy2, dif_neg hy3]
                have ht := (τM ⟨y.1, ⟨hy1, hy2, hy3, y.2⟩⟩).2
                exact iff_of_true ((haG_adj _ ht.1).mpr ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩) ((haG_adj _ hy1).mpr ⟨hy2, hy3, y.2⟩)
          · by_cases hx2 : x.1 = f1
            · rw [dif_neg hx1, dif_pos hx2, hx2]
              by_cases hy1 : y.1 = aG
              · rw [dif_pos hy1, hy1]
                exact iff_of_false (fun h => ((haG_adj f2 haG_ne_f2.symm).mp h.symm).2.1 rfl) (fun h => ((haG_adj f1 haG_ne_f1.symm).mp h.symm).1 rfl)
              · by_cases hy2 : y.1 = f1; rw [dif_neg hy1, dif_pos hy2, hy2]; simp
                by_cases hy3 : y.1 = f2
                · rw [dif_neg hy1, dif_neg hy2, dif_pos hy3, hy3]
                  exact iff_of_false (fun h => hna_f1_f2 h.symm) hna_f1_f2
                · rw [dif_neg hy1, dif_neg hy2, dif_neg hy3]
                  have := (hτM2 ⟨y.1, ⟨hy1, hy2, hy3, y.2⟩⟩).symm
                  simpa only [S1M, S2M, Finset.mem_filter, Finset.mem_univ, true_and] using this
            · by_cases hx3 : x.1 = f2
              · rw [dif_neg hx1, dif_neg hx2, dif_pos hx3, hx3]
                by_cases hy1 : y.1 = aG
                · rw [dif_pos hy1, hy1]
                  exact iff_of_false (fun h => ((haG_adj f1 haG_ne_f1.symm).mp h.symm).1 rfl) (fun h => ((haG_adj f2 haG_ne_f2.symm).mp h.symm).2.1 rfl)
                · by_cases hy2 : y.1 = f1
                  · rw [dif_neg hy1, dif_pos hy2, hy2]
                    exact iff_of_false hna_f1_f2 (fun h => hna_f1_f2 h.symm)
                  · by_cases hy3 : y.1 = f2; rw [dif_neg hy1, dif_neg hy2, dif_pos hy3, hy3]; simp
                    rw [dif_neg hy1, dif_neg hy2, dif_neg hy3]
                    have := (hτM1 ⟨y.1, ⟨hy1, hy2, hy3, y.2⟩⟩).symm
                    simpa only [S1M, S2M, Finset.mem_filter, Finset.mem_univ, true_and] using this
              · rw [dif_neg hx1, dif_neg hx2, dif_neg hx3]
                by_cases hy1 : y.1 = aG
                · rw [dif_pos hy1, hy1]
                  have ht := (τM ⟨x.1, ⟨hx1, hx2, hx3, x.2⟩⟩).2
                  exact iff_of_true (((haG_adj _ ht.1).mpr ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩).symm) (((haG_adj _ hx1).mpr ⟨hx2, hx3, x.2⟩).symm)
                · by_cases hy2 : y.1 = f1
                  · rw [dif_neg hy1, dif_pos hy2, hy2]
                    have := (hτM2 ⟨x.1, ⟨hx1, hx2, hx3, x.2⟩⟩).symm
                    simp only [S1M, S2M, Finset.mem_filter, Finset.mem_univ, true_and] at this
                    exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩
                  · by_cases hy3 : y.1 = f2
                    · rw [dif_neg hy1, dif_neg hy2, dif_pos hy3, hy3]
                      have := (hτM1 ⟨x.1, ⟨hx1, hx2, hx3, x.2⟩⟩).symm
                      simp only [S1M, S2M, Finset.mem_filter, Finset.mem_univ, true_and] at this
                      exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩
                    · rw [dif_neg hy1, dif_neg hy2, dif_neg hy3]
                      exact τM.map_rel_iff (a := ⟨x.1, ⟨hx1, hx2, hx3, x.2⟩⟩) (b := ⟨y.1, ⟨hy1, hy2, hy3, y.2⟩⟩) }
    -- Compose τ_card.trans φ2': maps f2 ↦ f1 ↦ g2! Call reconst_case4_of_aligned_card!
    have haligned' : ((τ_card.trans φ2') ⟨f2, hfne⟩).1 = g2 := by
      change (φ2' (fτ ⟨f2, hfne⟩)).1 = g2
      dsimp only [fτ]; rw [dif_neg haG_ne_f2.symm, dif_neg hf1_ne_f2.symm, dif_pos rfl]
      exact hφ2'_f1
    exact reconst_case4_of_aligned_card hn IG IH hfne hgne hF2G_eq hF2H_eq hsubG hsubH hadj2 hdeg2
      (fun d => by rw [← hσf2']; exact hnbdeg f2' d) (τ_card.trans φ2') haligned'


/- ### Section 6g: Case 5c (Component Cancellation + reconst_case_5c_core + reconst_case_5c) and Top-level R2.H2 -/

/- 1-step component cancellation: if φ : K ≃g K', C is a connected component of K, D is a connected component of K',
    and e : K[C] ≃g K'[D], then K[Cᶜ] ≃g K'[Dᶜ]! -/
lemma iso_cancel_component {V W : Type} [DecidableEq V] [DecidableEq W]
    {K : SimpleGraph V} {K' : SimpleGraph W}
    (φ : K ≃g K') (C : Set V) (D : Set W)
    (hC_cl : ∀ x ∈ C, ∀ y : V, K.Adj x y → y ∈ C)
    (hD_cl : ∀ x ∈ D, ∀ y : W, K'.Adj x y → y ∈ D)
    (hC_conn : ∀ x ∈ C, ∀ y ∈ C, K.Reachable x y)
    (hD_conn : ∀ x ∈ D, ∀ y ∈ D, K'.Reachable x y)
    (hC_ne : C.Nonempty) (hD_ne : D.Nonempty)
    (e : K.induce C ≃g K'.induce D) :
    Nonempty (K.induce Cᶜ ≃g K'.induce Dᶜ) := by
  -- Either φ(C) = D (restrict φ directly!), or φ(C) and D are disjoint (redirect φ⁻¹(D) to φ(C) via φ ∘ e⁻¹ ∘ φ)!
  obtain ⟨c0, hc0⟩ := hC_ne
  obtain ⟨d0, hd0⟩ := hD_ne
  have hφC_D : (∀ x : V, x ∈ C ↔ φ x ∈ D) ∨ (∀ x ∈ C, φ x ∉ D) := by
    by_cases h0 : φ c0 ∈ D
    · left; intro x; constructor
      · intro hx; obtain ⟨p⟩ := hC_conn c0 hc0 x hx
        have hp := p.map ({ toFun := φ, map_rel' := fun h => φ.map_rel_iff.mpr h } : K →g K')
        have hstep : ∀ (a b : W) (q : K'.Walk a b), a ∈ D → b ∈ D := by
          intro a b q; induction q with
          | nil => exact id
          | @cons u v _ huv q' ih => intro hu; exact ih (hD_cl u hu v huv)
        exact hstep (φ c0) (φ x) hp h0
      · intro hx; obtain ⟨p⟩ := hD_conn (φ c0) h0 (φ x) hx
        have hp := p.map ({ toFun := φ.symm, map_rel' := fun h => φ.symm.map_rel_iff.mpr h } : K' →g K)
        have hstep : ∀ (a b : V) (q : K.Walk a b), a ∈ C → b ∈ C := by
          intro a b q; induction q with
          | nil => exact id
          | @cons u v _ huv q' ih => intro hu; exact ih (hC_cl u hu v huv)
        have h1 := hstep (φ.symm (φ c0)) (φ.symm (φ x)) hp (by simpa using hc0)
        simpa using h1
    · right; intro x hx hfx
      obtain ⟨p⟩ := hC_conn x hx c0 hc0
      have hp := p.map ({ toFun := φ, map_rel' := fun h => φ.map_rel_iff.mpr h } : K →g K')
      have hstep : ∀ (a b : W) (q : K'.Walk a b), a ∈ D → b ∈ D := by
        intro a b q; induction q with
        | nil => exact id
        | @cons u v _ huv q' ih => intro hu; exact ih (hD_cl u hu v huv)
      exact h0 (hstep (φ x) (φ c0) hp hfx)
  rcases hφC_D with hsame | hdisj
  · refine ⟨{
      toFun := fun x => ⟨φ x.1, fun h => x.2 ((hsame x.1).mpr h)⟩
      invFun := fun y => ⟨φ.symm y.1, fun h => y.2 (by simpa using (hsame (φ.symm y.1)).mp h)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} => φ.map_rel_iff (a := x.1) (b := y.1) }⟩
  · -- Disjoint case: φ(C) ⊆ Dᶜ and φ⁻¹(D) ⊆ Cᶜ!
    have hφinvD_notC : ∀ y ∈ D, φ.symm y ∉ C := fun y hy hc => hdisj _ hc (by simpa using hy)
    have hno_C : ∀ x ∈ C, ∀ y : V, y ∉ C → ¬ K.Adj x y := fun x hx y hy ha => hy (hC_cl x hx y ha)
    have hno_D : ∀ x ∈ D, ∀ y : W, y ∉ D → ¬ K'.Adj x y := fun x hx y hy ha => hy (hD_cl x hx y ha)
    let toW : (Cᶜ : Set V) → (Dᶜ : Set W) := fun x =>
      if h : φ x.1 ∈ D then ⟨φ (e.symm ⟨φ x.1, h⟩).1, hdisj _ (e.symm ⟨φ x.1, h⟩).2⟩
      else ⟨φ x.1, h⟩
    let toV : (Dᶜ : Set W) → (Cᶜ : Set V) := fun y =>
      if h : φ.symm y.1 ∈ C then ⟨φ.symm (e ⟨φ.symm y.1, h⟩).1, hφinvD_notC _ (e ⟨φ.symm y.1, h⟩).2⟩
      else ⟨φ.symm y.1, h⟩
    refine ⟨{
      toFun := toW, invFun := toV
      left_inv := fun x => Subtype.ext (by
        dsimp only [toW, toV]
        by_cases h : φ x.1 ∈ D
        · have h1 : φ.symm (φ (e.symm ⟨φ x.1, h⟩).1) ∈ C := by rw [φ.symm_apply_apply]; exact (e.symm ⟨φ x.1, h⟩).2
          simp only [dif_pos h, dif_pos h1]
          have hsub : (⟨φ.symm (φ (e.symm ⟨φ x.1, h⟩).1), h1⟩ : C) = e.symm ⟨φ x.1, h⟩ := Subtype.ext (φ.symm_apply_apply _)
          rw [hsub, e.apply_symm_apply, φ.symm_apply_apply]
        · simp only [dif_neg h, φ.symm_apply_apply, dif_neg (show x.1 ∉ C from x.2)])
      right_inv := fun y => Subtype.ext (by
        dsimp only [toW, toV]
        by_cases h : φ.symm y.1 ∈ C
        · have h1 : φ (φ.symm (e ⟨φ.symm y.1, h⟩).1) ∈ D := by rw [φ.apply_symm_apply]; exact (e ⟨φ.symm y.1, h⟩).2
          simp only [dif_pos h, dif_pos h1]
          have hsub : (⟨φ (φ.symm (e ⟨φ.symm y.1, h⟩).1), h1⟩ : D) = e ⟨φ.symm y.1, h⟩ := Subtype.ext (φ.apply_symm_apply _)
          rw [hsub, e.symm_apply_apply, φ.apply_symm_apply]
        · simp only [dif_neg h, φ.apply_symm_apply, dif_neg (show y.1 ∉ D from y.2)])
      map_rel_iff' := fun {x y} => by
        change K'.Adj (toW x).1 (toW y).1 ↔ K.Adj x.1 y.1
        dsimp only [toW]
        by_cases hx : φ x.1 ∈ D <;> by_cases hy : φ y.1 ∈ D
        · simp only [dif_pos hx, dif_pos hy]
          rw [φ.map_rel_iff]
          exact (e.symm.map_rel_iff (a := ⟨φ x.1, hx⟩) (b := ⟨φ y.1, hy⟩)).trans (φ.map_rel_iff (a := x.1) (b := y.1))
        · simp only [dif_pos hx, dif_neg hy]
          have hL : ¬ K'.Adj (φ (e.symm ⟨φ x.1, hx⟩).1) (φ y.1) := fun h =>
            hno_C _ (e.symm ⟨φ x.1, hx⟩).2 y.1 y.2 (φ.map_rel_iff.mp h)
          have hR : ¬ K.Adj x.1 y.1 := fun h =>
            hno_D (φ x.1) hx (φ y.1) hy (φ.map_rel_iff.mpr h)
          exact iff_of_false hL hR
        · simp only [dif_neg hx, dif_pos hy]
          have hL : ¬ K'.Adj (φ x.1) (φ (e.symm ⟨φ y.1, hy⟩).1) := fun h =>
            hno_C _ (e.symm ⟨φ y.1, hy⟩).2 x.1 x.2 (φ.map_rel_iff.mp h).symm
          have hR : ¬ K.Adj x.1 y.1 := fun h =>
            hno_D (φ y.1) hy (φ x.1) hx (φ.map_rel_iff.mpr h).symm
          exact iff_of_false hL hR
        · simp only [dif_neg hx, dif_neg hy]
          exact φ.map_rel_iff (a := x.1) (b := y.1) }⟩

/- Cancel a union of components from φ : K ≃g K' when K[Uᶜ] ≃g K'[U'ᶜ]! -/
lemma iso_cancel_closed {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {K : SimpleGraph V} {K' : SimpleGraph W}
    (φ : K ≃g K') (U : Finset V) (U' : Finset W)
    (hU_cl : ∀ x ∈ U, ∀ y : V, K.Adj x y → y ∈ U)
    (hU'_cl : ∀ x ∈ U', ∀ y : W, K'.Adj x y → y ∈ U')
    (e_compl : K.induce (U : Set V)ᶜ ≃g K'.induce (U' : Set W)ᶜ) :
    Nonempty (K.induce (U : Set V) ≃g K'.induce (U' : Set W)) := by
  -- Strong induction on the cardinality of (Finset.univ \ U)!
  suffices ∀ (k : ℕ) {V' W' : Type} [Fintype V'] [Fintype W'] [DecidableEq V'] [DecidableEq W']
      {G1 : SimpleGraph V'} {G2 : SimpleGraph W'} (ψ : G1 ≃g G2)
      (S1 : Finset V') (S2 : Finset W'),
      (Finset.univ \ S1).card ≤ k →
      (∀ x ∈ S1, ∀ y : V', G1.Adj x y → y ∈ S1) →
      (∀ x ∈ S2, ∀ y : W', G2.Adj x y → y ∈ S2) →
      (G1.induce (S1 : Set V')ᶜ ≃g G2.induce (S2 : Set W')ᶜ) →
      Nonempty (G1.induce (S1 : Set V') ≃g G2.induce (S2 : Set W')) by
    exact this (Finset.univ \ U).card φ U U' le_rfl hU_cl hU'_cl e_compl
  intro k
  induction k with
  | zero =>
    intro V' W' _ _ _ _ G1 G2 ψ S1 S2 hle _ _ ec
    have hS1 : S1 = Finset.univ := by
      have h0 : Finset.univ \ S1 = ∅ := Finset.card_eq_zero.mp (by omega)
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx; exact Finset.notMem_empty x (h0 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hS2 : S2 = Finset.univ := by
      have hcc : (Finset.univ \ S1).card = (Finset.univ \ S2).card := by
        have h1 : Fintype.card ((S1 : Set V')ᶜ : Set V') = (Finset.univ \ S1).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        have h2 : Fintype.card ((S2 : Set W')ᶜ : Set W') = (Finset.univ \ S2).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [← h1, ← h2]; exact Fintype.card_congr ec.toEquiv
      have h0 : Finset.univ \ S2 = ∅ := Finset.card_eq_zero.mp (by omega)
      ext y; simp only [Finset.mem_univ, iff_true]
      by_contra hy; exact Finset.notMem_empty y (h0 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)
    exact ⟨{
      toFun := fun x => ⟨ψ x.1, hS2.symm ▸ Finset.mem_univ _⟩
      invFun := fun y => ⟨ψ.symm y.1, hS1.symm ▸ Finset.mem_univ _⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} => ψ.map_rel_iff (a := x.1) (b := y.1) }⟩
  | succ k ih =>
    intro V' W' _ _ _ _ G1 G2 ψ S1 S2 hle hS1_cl hS2_cl ec
    by_cases hne : (Finset.univ \ S1).Nonempty
    swap
    · exact ih ψ S1 S2 (by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega) hS1_cl hS2_cl ec
    obtain ⟨v0, hv0⟩ := hne
    have hv0_not : v0 ∉ S1 := (Finset.mem_sdiff.mp hv0).2
    let w0 : W' := (ec ⟨v0, hv0_not⟩).1
    have hw0_not : w0 ∉ S2 := (ec ⟨v0, hv0_not⟩).2
    let C : Set V' := {x : V' | G1.Reachable v0 x}
    let D : Set W' := {y : W' | G2.Reachable w0 y}
    have hC_disj : ∀ x ∈ C, x ∉ S1 := fun x hx hS => by
      obtain ⟨p⟩ := hx
      have hback : ∀ (a b : V') (q : G1.Walk a b), b ∈ S1 → a ∈ S1 := by
        intro a b q; induction q with
        | nil => exact id
        | @cons u v _ huv q' ihq => intro hb; exact hS1_cl v (ihq hb) u huv.symm
      exact hv0_not (hback v0 x p hS)
    have hD_disj : ∀ y ∈ D, y ∉ S2 := fun y hy hS => by
      obtain ⟨p⟩ := hy
      have hback : ∀ (a b : W') (q : G2.Walk a b), b ∈ S2 → a ∈ S2 := by
        intro a b q; induction q with
        | nil => exact id
        | @cons u v _ huv q' ihq => intro hb; exact hS2_cl v (ihq hb) u huv.symm
      exact hw0_not (hback w0 y p hS)
    have hec_CD : ∀ x : ((S1 : Set V')ᶜ : Set V'), x.1 ∈ C ↔ (ec x).1 ∈ D := by
      intro x; constructor
      · intro hx; obtain ⟨p⟩ := hx
        have hlift : ∀ (a b : V') (q : G1.Walk a b) (ha : a ∈ C), (G1.induce (S1 : Set V')ᶜ).Reachable ⟨a, hC_disj a ha⟩ ⟨b, hC_disj b (ha.trans q.reachable)⟩ := by
          intro a b q; induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons u v _ huv q' ihq =>
            intro hu
            have hv : v ∈ C := hu.trans huv.reachable
            exact (SimpleGraph.Adj.reachable (show (G1.induce (S1 : Set V')ᶜ).Adj ⟨u, hC_disj u hu⟩ ⟨v, hC_disj v hv⟩ from huv)).trans (ihq hv)
        obtain ⟨p'⟩ := hlift v0 x.1 p (SimpleGraph.Reachable.refl v0)
        have hp' := p'.map ({ toFun := ec, map_rel' := fun h => ec.map_rel_iff.mpr h } : G1.induce _ →g G2.induce _)
        have hp'' := hp'.map ({ toFun := Subtype.val, map_rel' := fun h => h } : G2.induce _ →g G2)
        exact hp''.reachable
      · intro hy; obtain ⟨p⟩ := hy
        have hlift : ∀ (a b : W') (q : G2.Walk a b) (ha : a ∈ D), (G2.induce (S2 : Set W')ᶜ).Reachable ⟨a, hD_disj a ha⟩ ⟨b, hD_disj b (ha.trans q.reachable)⟩ := by
          intro a b q; induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons u v _ huv q' ihq =>
            intro hu
            have hv : v ∈ D := hu.trans huv.reachable
            exact (SimpleGraph.Adj.reachable (show (G2.induce (S2 : Set W')ᶜ).Adj ⟨u, hD_disj u hu⟩ ⟨v, hD_disj v hv⟩ from huv)).trans (ihq hv)
        obtain ⟨p'⟩ := hlift w0 (ec x).1 p (SimpleGraph.Reachable.refl w0)
        have hp' := p'.map ({ toFun := ec.symm, map_rel' := fun h => ec.symm.map_rel_iff.mpr h } : G2.induce _ →g G1.induce _)
        have hp'' := hp'.map ({ toFun := Subtype.val, map_rel' := fun h => h } : G1.induce _ →g G1)
        have hreach := hp''.reachable
        change G1.Reachable (ec.symm ⟨w0, hw0_not⟩).1 (ec.symm (ec x)).1 at hreach
        rw [show (⟨w0, hw0_not⟩ : ((S2 : Set W')ᶜ : Set W')) = ec ⟨v0, hv0_not⟩ from Subtype.ext rfl,
          ec.symm_apply_apply, ec.symm_apply_apply] at hreach
        exact hreach
    let eCD : G1.induce C ≃g G2.induce D :=
      { toFun := fun x => ⟨(ec ⟨x.1, hC_disj x.1 x.2⟩).1, (hec_CD ⟨x.1, hC_disj x.1 x.2⟩).mp x.2⟩
        invFun := fun y => ⟨(ec.symm ⟨y.1, hD_disj y.1 y.2⟩).1, (hec_CD (ec.symm ⟨y.1, hD_disj y.1 y.2⟩)).mpr (by simp [y.2])⟩
        left_inv := fun x => Subtype.ext (by change (ec.symm (ec ⟨x.1, hC_disj x.1 x.2⟩)).1 = x.1; rw [ec.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by change (ec (ec.symm ⟨y.1, hD_disj y.1 y.2⟩)).1 = y.1; rw [ec.apply_symm_apply])
        map_rel_iff' := fun {x y} => ec.map_rel_iff (a := ⟨x.1, hC_disj x.1 x.2⟩) (b := ⟨y.1, hC_disj y.1 y.2⟩) }
    obtain ⟨ψ'⟩ := iso_cancel_component ψ C D
      (fun x hx y ha => hx.trans ha.reachable) (fun x hx y ha => hx.trans ha.reachable)
      (fun x hx y hy => hx.symm.trans hy) (fun x hx y hy => hx.symm.trans hy)
      ⟨v0, SimpleGraph.Reachable.refl v0⟩ ⟨w0, SimpleGraph.Reachable.refl w0⟩ eCD
    let S1' : Finset (Cᶜ : Set V') := Finset.univ.filter (fun x : (Cᶜ : Set V') => x.1 ∈ S1)
    let S2' : Finset (Dᶜ : Set W') := Finset.univ.filter (fun y : (Dᶜ : Set W') => y.1 ∈ S2)
    have hcard' : (Finset.univ \ S1').card ≤ k := by
      have hsub : (Finset.univ \ S1').image Subtype.val ⊆ (Finset.univ \ S1).erase v0 := by
        intro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        have hznot : z.1 ∉ S1 := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hzne : z.1 ≠ v0 := fun h => z.2 (h ▸ SimpleGraph.Reachable.refl v0)
        exact Finset.mem_erase.mpr ⟨hzne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznot⟩⟩
      have hle' := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hv0] at hle'
      have hpos : 1 ≤ (Finset.univ \ S1).card := Finset.card_pos.mpr ⟨v0, hv0⟩
      omega
    let ec' : (G1.induce Cᶜ).induce (S1' : Set (Cᶜ : Set V'))ᶜ ≃g (G2.induce Dᶜ).induce (S2' : Set (Dᶜ : Set W'))ᶜ :=
      { toFun := fun x =>
          have hxS : x.1.1 ∉ S1 := fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hnotD : (ec ⟨x.1.1, hxS⟩).1 ∉ D := fun h => x.1.2 ((hec_CD ⟨x.1.1, hxS⟩).mpr h)
          ⟨⟨(ec ⟨x.1.1, hxS⟩).1, hnotD⟩, fun h => (ec ⟨x.1.1, hxS⟩).2 (Finset.mem_filter.mp h).2⟩
        invFun := fun y =>
          have hyS : y.1.1 ∉ S2 := fun h => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hnotC : (ec.symm ⟨y.1.1, hyS⟩).1 ∉ C := fun h => y.1.2 (by simpa using (hec_CD (ec.symm ⟨y.1.1, hyS⟩)).mp h)
          ⟨⟨(ec.symm ⟨y.1.1, hyS⟩).1, hnotC⟩, fun h => (ec.symm ⟨y.1.1, hyS⟩).2 (Finset.mem_filter.mp h).2⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (by
          change (ec.symm (ec ⟨x.1.1, _⟩)).1 = x.1.1; rw [ec.symm_apply_apply]))
        right_inv := fun y => Subtype.ext (Subtype.ext (by
          change (ec (ec.symm ⟨y.1.1, _⟩)).1 = y.1.1; rw [ec.apply_symm_apply]))
        map_rel_iff' := fun {x y} => ec.map_rel_iff (a := ⟨x.1.1, fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩)
          (b := ⟨y.1.1, fun h => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩) }
    obtain ⟨res⟩ := ih ψ' S1' S2' hcard'
      (fun x hx y ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS1_cl x.1 (Finset.mem_filter.mp hx).2 y.1 ha⟩)
      (fun x hx y ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2_cl x.1 (Finset.mem_filter.mp hx).2 y.1 ha⟩)
      ec'
    refine ⟨{
      toFun := fun x =>
        have hnotC : x.1 ∉ C := fun hc => hC_disj x.1 hc x.2
        ⟨(res ⟨⟨x.1, hnotC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩).1.1,
          (Finset.mem_filter.mp (res ⟨⟨x.1, hnotC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩).2).2⟩
      invFun := fun y =>
        have hnotD : y.1 ∉ D := fun hd => hD_disj y.1 hd y.2
        ⟨(res.symm ⟨⟨y.1, hnotD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩).1.1,
          (Finset.mem_filter.mp (res.symm ⟨⟨y.1, hnotD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩).2).2⟩
      left_inv := fun x => Subtype.ext (by
        change (res.symm (res ⟨⟨x.1, _⟩, _⟩)).1.1 = x.1; rw [res.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        change (res (res.symm ⟨⟨y.1, _⟩, _⟩)).1.1 = y.1; rw [res.apply_symm_apply])
      map_rel_iff' := fun {x y} => res.map_rel_iff
        (a := ⟨⟨x.1, fun hc => hC_disj x.1 hc x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩)
        (b := ⟨⟨y.1, fun hc => hC_disj y.1 hc y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩) }⟩


/- Branch 3 helper for Case 5c: connected interval graphs M, M' with no universal vertex,
    extreme neighborhoods S1, S2 and S1', S2' (both nonempty), γ1 : M ≃g M' (S2 ↔ S2'),
    γ2 : M ≃g M' (S1 ↔ S1') ⇒ ∃ τ : M ≃g M' preserving BOTH S1 ↔ S1' and S2 ↔ S2'! -/
lemma connected_no_univ_diam_align {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {M : SimpleGraph V} {M' : SimpleGraph W}
    (I : PIntervalRep M) (I' : PIntervalRep M')
    (hconnM : M.Connected) (hconnM' : M'.Connected)
    (hnoU : ∀ v : V, ∃ w : V, w ≠ v ∧ ¬ M.Adj v w)
    (hnoU' : ∀ v : W, ∃ w : W, w ≠ v ∧ ¬ M'.Adj v w)
    (L0 R0 : ℝ) (hbounds : ∀ v : V, L0 < I.r v ∧ I.l v < R0)
    (L0' R0' : ℝ) (hbounds' : ∀ w : W, L0' < I'.r w ∧ I'.l w < R0')
    (S1 S2 : Finset V) (S1' S2' : Finset W)
    (hS1 : ∀ v : V, v ∈ S1 ↔ I.l v ≤ L0) (hS2 : ∀ v : V, v ∈ S2 ↔ R0 ≤ I.r v)
    (hS1' : ∀ w : W, w ∈ S1' ↔ I'.l w ≤ L0') (hS2' : ∀ w : W, w ∈ S2' ↔ R0' ≤ I'.r w)
    (hS1ne : S1.Nonempty) (hS2ne : S2.Nonempty)
    (γ1 : M ≃g M') (hγ1 : ∀ v : V, v ∈ S2 ↔ γ1 v ∈ S2')
    (γ2 : M ≃g M') (hγ2 : ∀ v : V, v ∈ S1 ↔ γ2 v ∈ S1') :
    ∃ τ : M ≃g M', (∀ v : V, v ∈ S1 ↔ τ v ∈ S1') ∧ (∀ v : V, v ∈ S2 ↔ τ v ∈ S2') := by
  -- Helper proving the diameter-separation properties for ANY connected no-universal interval graph!
  have hdiam_struct : ∀ {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
      (J : PIntervalRep G) (_hconn : G.Connected) (_hnoU : ∀ v : X, ∃ w : X, w ≠ v ∧ ¬ G.Adj v w),
      ∃ (eL eR : X) (D : ℕ) (EL ER CR BR : Finset X),
        3 ≤ D ∧ G.dist eL eR = D ∧
        (∀ x : X, J.r eL ≤ J.r x) ∧ (∀ x : X, J.l x ≤ J.l eR) ∧
        (∀ a b : X, G.dist a b ≤ D) ∧
        EL = Finset.univ.filter (fun x => G.dist x eR = D) ∧
        ER = Finset.univ.filter (fun y => G.dist eL y = D) ∧
        CR = Finset.univ.filter (fun c => c ∉ ER ∧ ∃ y ∈ ER, G.Adj c y) ∧
        BR = Finset.univ \ (ER ∪ CR) ∧
        (∀ a b : X, G.dist a b = D → (a ∈ EL ∧ b ∈ ER) ∨ (a ∈ ER ∧ b ∈ EL)) ∧
        Disjoint EL ER ∧
        (∀ b ∈ BR, ∀ c ∈ CR, J.r b < J.r c) := by
    intro X _ _ G J hconn hnoUX
    have : Nonempty X := hconn.nonempty
    obtain ⟨eL, _, heL_min⟩ := Finset.exists_min_image Finset.univ J.r Finset.univ_nonempty
    obtain ⟨eR, _, heR_max⟩ := Finset.exists_max_image Finset.univ J.l Finset.univ_nonempty
    let D := G.dist eL eR
    have hD_ge3 : 3 ≤ D := by
      by_contra hlt; push Not at hlt
      have hle2 : G.dist eL eR ≤ 2 := by omega
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist eL eR
      have hplen : p.length ≤ 2 := by omega
      cases p with
      | nil =>
        obtain ⟨w, hne, hna⟩ := hnoUX eL
        exact hna ((J.hadj eL w).mpr ⟨hne.symm, by linarith [heL_min w (Finset.mem_univ w), J.hlr eL],
          by linarith [heR_max w (Finset.mem_univ w), J.hlr eL]⟩)
      | @cons _ b _ h1 q =>
        cases q with
        | nil =>
          obtain ⟨w, hne, hna⟩ := hnoUX eL
          have h1' := (J.hadj eL eR).mp h1
          exact hna ((J.hadj eL w).mpr ⟨hne.symm, by linarith [heL_min w (Finset.mem_univ w), J.hlr eL],
            by linarith [heR_max w (Finset.mem_univ w), h1'.2.2]⟩)
        | @cons _ c _ h2 q' =>
          cases q' with
          | nil =>
            obtain ⟨w, hne, hna⟩ := hnoUX b
            have h1' := (J.hadj eL b).mp h1
            have h2' := (J.hadj b eR).mp h2
            exact hna ((J.hadj b w).mpr ⟨hne.symm, by linarith [heL_min w (Finset.mem_univ w)],
              by linarith [heR_max w (Finset.mem_univ w)]⟩)
          | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hplen; omega
    have hcross_pt : ∀ (a b : X) (t : ℝ), J.r a < t → t ≤ J.r b → ∀ (q : G.Walk a b),
        ∃ u ∈ q.support, u ≠ a ∧ J.l u ≤ t ∧ t ≤ J.r u := by
      intro a b t ha hb q
      induction q with
      | nil => linarith
      | @cons x y z hxy q' ih =>
        by_cases hyt : t ≤ J.r y
        · have hxy' := (J.hadj x y).mp hxy
          exact ⟨y, List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support q'), hxy'.1.symm, by linarith, hyt⟩
        · push Not at hyt
          obtain ⟨u, huS, _, hul, hur⟩ := ih hyt hb
          exact ⟨u, List.mem_cons_of_mem x huS, fun h => by rw [h] at hur; linarith, hul, hur⟩
    have hdist_le_eR' : ∀ a b : X, J.r a < J.l b → G.dist a b ≤ G.dist a eR := by
      intro a b hab
      by_cases hbe : b = eR; rw [hbe]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a eR
      have hpos : 0 < p.length := by
        by_contra h0; push Not at h0
        have hae : a = eR := SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0)
        have hmax := heR_max b (Finset.mem_univ b); rw [hae] at hab; linarith [hmax, J.hlr eR]
      obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt a eR (J.l b) hab (by linarith [heR_max b (Finset.mem_univ b), J.hlr eR]) p
      by_cases hub : u = b
      · subst hub; exact le_trans (SimpleGraph.dist_le (p.takeUntil u huS)) (by have := SimpleGraph.Walk.length_takeUntil_le_length p huS; omega)
      · by_cases hue : u = eR
        · -- Then J.l eR = J.l b! Take w = p.getVert (p.length - 1)!
          have hle_eq : J.l b = J.l eR := le_antisymm (heR_max b (Finset.mem_univ b)) (hue ▸ hul)
          let w := p.getVert (p.length - 1)
          have hwe : G.Adj w eR := by
            have := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
            have heq1 : p.length - 1 + 1 = p.length := by omega
            rw [heq1, p.getVert_length] at this; exact this
          have hwe' := (J.hadj w eR).mp hwe
          have hdist_w : G.dist a w ≤ p.length - 1 := by
            exact le_trans (SimpleGraph.dist_le (p.take (p.length - 1))) (by simp)
          by_cases hwb : w = b
          · subst hwb; omega
          · have hwb_adj : G.Adj w b := (J.hadj w b).mpr ⟨hwb, by linarith [heR_max w (Finset.mem_univ w), J.hlr b], by linarith⟩
            obtain ⟨q1, hq1⟩ := hconn.exists_walk_length_eq_dist a w
            have hle := SimpleGraph.dist_le (q1.append (SimpleGraph.Walk.cons hwb_adj .nil))
            simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
        · have hadj : G.Adj u b := (J.hadj u b).mpr ⟨hub, by linarith [J.hlr b], hur⟩
          have hlt_tu := SimpleGraph.Walk.length_takeUntil_lt_length huS hue
          have hle := SimpleGraph.dist_le ((p.takeUntil u huS).append (SimpleGraph.Walk.cons hadj .nil))
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
    have hdist_le_eL : ∀ a b : X, J.r a < J.l b → G.dist a b ≤ G.dist eL b := by
      intro a b hab
      by_cases hae : a = eL; rw [hae]
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist eL b
      have hpos : 0 < p.length := by
        by_contra h0; push Not at h0
        have heb : eL = b := SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0)
        have hmin := heL_min a (Finset.mem_univ a); rw [← heb] at hab; linarith [hmin, J.hlr eL]
      by_cases heLa : J.r eL < J.r a
      · obtain ⟨u, huS, hu_ne, hul, hur⟩ := hcross_pt eL b (J.r a) heLa (by linarith [J.hlr b]) p
        by_cases hua : u = a
        · subst hua; exact le_trans (SimpleGraph.dist_le (p.dropUntil u huS)) (by have := SimpleGraph.Walk.length_dropUntil_le_length p huS; omega)
        · have hadj : G.Adj a u := (J.hadj a u).mpr ⟨fun h => hua h.symm, by linarith [J.hlr a], hul⟩
          have hlt_du : (p.dropUntil u huS).length < p.length := SimpleGraph.Walk.length_dropUntil_lt_length huS hu_ne
          have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj (p.dropUntil u huS))
          simp only [SimpleGraph.Walk.length_cons] at hle; omega
      · push Not at heLa
        have hre_eq : J.r a = J.r eL := le_antisymm heLa (heL_min a (Finset.mem_univ a))
        let w := p.getVert 1
        have hew : G.Adj eL w := by
          have := p.adj_getVert_succ hpos; simpa using this
        have hew' := (J.hadj eL w).mp hew
        have hdist_w : G.dist w b ≤ p.length - 1 := by
          exact le_trans (SimpleGraph.dist_le (p.drop 1)) (by simp)
        by_cases hwa : w = a
        · subst hwa; omega
        · have haw : G.Adj a w := (J.hadj a w).mpr ⟨fun h => hwa h.symm, by linarith [heL_min w (Finset.mem_univ w), J.hlr a], by linarith⟩
          obtain ⟨q1, hq1⟩ := hconn.exists_walk_length_eq_dist w b
          have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons haw q1)
          simp only [SimpleGraph.Walk.length_cons] at hle; omega
    have hdiam : ∀ a b : X, G.dist a b ≤ D := by
      intro a b
      by_cases hab : G.dist a b ≤ 1; omega
      have hne : a ≠ b := fun h => hab (by rw [h, SimpleGraph.dist_self]; omega)
      have hna : ¬ G.Adj a b := fun h => hab (by
        have : (SimpleGraph.Walk.cons h .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _)
      have hord : J.r a < J.l b ∨ J.r b < J.l a := by
        by_contra h; push Not at h; exact hna ((J.hadj a b).mpr ⟨hne, h.2, h.1⟩)
      rcases hord with h1 | h2
      · have hstep1 := hdist_le_eR' a b h1
        by_cases ha_eR : G.dist a eR ≤ 1; omega
        have hlt2 : J.r a < J.l eR := by
          by_contra h; push Not at h
          have hne2 : a ≠ eR := fun heq => ha_eR (by rw [heq, SimpleGraph.dist_self]; omega)
          have ha2 : G.Adj a eR := (J.hadj a eR).mpr ⟨hne2, by linarith [heR_max a (Finset.mem_univ a), J.hlr eR], h⟩
          exact ha_eR (by have : (SimpleGraph.Walk.cons ha2 .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _)
        exact le_trans hstep1 (hdist_le_eL a eR hlt2)
      · rw [G.dist_comm]
        have hstep1 := hdist_le_eR' b a h2
        by_cases hb_eR : G.dist b eR ≤ 1; omega
        have hlt2 : J.r b < J.l eR := by
          by_contra h; push Not at h
          have hne2 : b ≠ eR := fun heq => hb_eR (by rw [heq, SimpleGraph.dist_self]; omega)
          have ha2 : G.Adj b eR := (J.hadj b eR).mpr ⟨hne2, by linarith [heR_max b (Finset.mem_univ b), J.hlr eR], h⟩
          exact hb_eR (by have : (SimpleGraph.Walk.cons ha2 .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _)
        exact le_trans hstep1 (hdist_le_eL b eR hlt2)
    let EL : Finset X := Finset.univ.filter (fun x => G.dist x eR = D)
    let ER : Finset X := Finset.univ.filter (fun y => G.dist eL y = D)
    let CR : Finset X := Finset.univ.filter (fun c => c ∉ ER ∧ ∃ y ∈ ER, G.Adj c y)
    let BR : Finset X := Finset.univ \ (ER ∪ CR)
    have hdiam_sides : ∀ a b : X, G.dist a b = D → (a ∈ EL ∧ b ∈ ER) ∨ (a ∈ ER ∧ b ∈ EL) := by
      intro a b hab
      have hna : ¬ G.Adj a b ∧ a ≠ b := ⟨fun h => by
        have h1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons h .nil)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h1; omega,
        fun h => by rw [h, SimpleGraph.dist_self] at hab; omega⟩
      have hord : J.r a < J.l b ∨ J.r b < J.l a := by
        by_contra h; push Not at h; exact hna.1 ((J.hadj a b).mpr ⟨hna.2, h.2, h.1⟩)
      rcases hord with h1 | h2
      · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam a eR) (hab ▸ hdist_le_eR' a b h1)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam eL b) (hab ▸ hdist_le_eL a b h1)⟩⟩
      · right; rw [G.dist_comm] at hab
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam eL a) (hab ▸ hdist_le_eL b a h2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hdiam b eR) (hab ▸ hdist_le_eR' b a h2)⟩⟩
    have hEL_lt_ER : ∀ a ∈ EL, ∀ b ∈ ER, J.r a < J.l b := by
      intro a ha b hb
      have haD : G.dist a eR = D := (Finset.mem_filter.mp ha).2
      have hbD : G.dist eL b = D := (Finset.mem_filter.mp hb).2
      by_contra hge; push Not at hge
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist eL eR
      have htake : ∀ i ≤ D, G.dist eL (p.getVert i) ≤ i := fun i _ =>
        le_trans (SimpleGraph.dist_le (p.take i)) (by simp)
      have hdrop : ∀ i ≤ D, G.dist (p.getVert i) eR ≤ D - i := fun i _ =>
        le_trans (SimpleGraph.dist_le (p.drop i)) (le_of_eq (by rw [SimpleGraph.Walk.drop_length, hp]))
      have htri : ∀ x y z : X, G.dist x z ≤ G.dist x y + G.dist y z := fun x y z => by
        obtain ⟨q1, hq1⟩ := hconn.exists_walk_length_eq_dist x y
        obtain ⟨q2, hq2⟩ := hconn.exists_walk_length_eq_dist y z
        have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
      have heL_lt_b : J.r eL < J.l b := by
        by_contra h; push Not at h
        have hle1 : G.dist eL b ≤ 1 := by
          by_cases heq : eL = b; rw [heq, SimpleGraph.dist_self]; omega
          have ha' : G.Adj eL b := (J.hadj _ _).mpr ⟨heq, by linarith [J.hlr eL, heL_min b (Finset.mem_univ b)], h⟩
          have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
        omega
      have hb_gt : J.r (p.getVert (D - 2)) < J.l b := by
        by_contra hle; push Not at hle
        by_cases h1 : J.l (p.getVert (D - 2)) ≤ J.r b
        · have hle1 : G.dist (p.getVert (D - 2)) b ≤ 1 := by
            by_cases heq : p.getVert (D - 2) = b; rw [heq, SimpleGraph.dist_self]; omega
            have ha' : G.Adj (p.getVert (D - 2)) b := (J.hadj _ _).mpr ⟨heq, h1, hle⟩
            have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
          have := htake (D - 2) (by omega); have := htri eL (p.getVert (D - 2)) b; omega
        · push Not at h1
          obtain ⟨u, huS, _, _, hur⟩ := hcross_pt eL (p.getVert (D - 2)) (J.l b) heL_lt_b (by linarith [J.hlr b, J.hlr (p.getVert (D - 2))]) (p.take (D - 2))
          have hle_u : G.dist eL u ≤ D - 2 := by
            have h1 := SimpleGraph.dist_le ((p.take (D - 2)).takeUntil u huS)
            have hlen := SimpleGraph.Walk.length_takeUntil_le_length (p.take (D - 2)) huS
            have ht : (p.take (D - 2)).length ≤ D - 2 := by simp
            omega
          have hub : G.dist u b ≤ 1 := by
            by_cases heq : u = b; rw [heq, SimpleGraph.dist_self]; omega
            have ha' : G.Adj u b := (J.hadj _ _).mpr ⟨heq, by linarith [J.hlr b], hur⟩
            have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
          have := htri eL u b; omega
      have ha_lt : J.r a < J.l (p.getVert 2) := by
        by_contra hle; push Not at hle
        by_cases h1 : J.l a ≤ J.r (p.getVert 2)
        · have hle1 : G.dist a (p.getVert 2) ≤ 1 := by
            by_cases heq : a = p.getVert 2; rw [heq, SimpleGraph.dist_self]; omega
            have ha' : G.Adj a (p.getVert 2) := (J.hadj _ _).mpr ⟨heq, h1, hle⟩
            have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
          have := hdrop 2 (by omega); have := htri a (p.getVert 2) eR; omega
        · push Not at h1
          obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt (p.getVert 2) eR (J.l a) h1 (by linarith [heR_max a (Finset.mem_univ a), J.hlr eR]) (p.drop 2)
          have hle_u : G.dist u eR ≤ D - 2 := by
            have h1' := SimpleGraph.dist_le ((p.drop 2).dropUntil u huS)
            have hlen := SimpleGraph.Walk.length_dropUntil_le_length (p.drop 2) huS
            have hd : (p.drop 2).length = D - 2 := by rw [SimpleGraph.Walk.drop_length, hp]
            omega
          have hua : G.Adj a u ∨ a = u := by
            by_cases heq : a = u; exact Or.inr heq
            exact Or.inl ((J.hadj _ _).mpr ⟨heq, hur, by linarith [J.hlr a]⟩)
          have hua_d : G.dist a u ≤ 1 := by
            rcases hua with ha' | rfl
            · have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
            · rw [SimpleGraph.dist_self]; omega
          have := htri a u eR; omega
      by_cases hD3 : D = 3
      · have hadj12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
        have h12 := (J.hadj _ _).mp hadj12
        have heq1 : D - 2 = 1 := by omega
        rw [heq1] at hb_gt; linarith
      · obtain ⟨u, huS, _, _, hur⟩ := hcross_pt eL (p.getVert 2) (J.l b) heL_lt_b (by linarith [J.hlr (p.getVert 2)]) (p.take 2)
        have hle_u : G.dist eL u ≤ 2 := by
          have h1' := SimpleGraph.dist_le ((p.take 2).takeUntil u huS)
          have hlen := SimpleGraph.Walk.length_takeUntil_le_length (p.take 2) huS
          have ht : (p.take 2).length ≤ 2 := by simp
          omega
        have hub : G.dist u b ≤ 1 := by
          by_cases heq : u = b; rw [heq, SimpleGraph.dist_self]; omega
          have ha' : G.Adj u b := (J.hadj _ _).mpr ⟨heq, by linarith [J.hlr b], hur⟩
          have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
        have := htri eL u b; omega
    have hdisj_ELR : Disjoint EL ER := Finset.disjoint_left.mpr (fun x hxL hxR => by
      have := hEL_lt_ER x hxL x hxR; linarith [J.hlr x])
    have hBR_lt_CR : ∀ b ∈ BR, ∀ c ∈ CR, J.r b < J.r c := by
      intro b hb c hc
      obtain ⟨_, _, y, hyE, hcy⟩ := Finset.mem_filter.mp hc
      have hb_notE : b ∉ ER := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ h)
      have hb_notC : b ∉ CR := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ h)
      have hna : ¬ G.Adj b y := fun ha => hb_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_notE, y, hyE, ha⟩)
      have hby_ne : b ≠ y := fun h => hb_notE (h ▸ hyE)
      have hcy' := (J.hadj c y).mp hcy
      have hby_lt : J.r b < J.l y := by
        by_contra hge; push Not at hge
        have hlt : J.r y < J.l b := by
          by_contra h; push Not at h; exact hna ((J.hadj b y).mpr ⟨hby_ne, h, hge⟩)
        have hb_ltD : G.dist eL b < D := lt_of_le_of_ne (hdiam eL b) (fun h => hb_notE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist eL b
        have heL_lt_y : J.r eL < J.l y := by
          by_contra h; push Not at h
          have hle1 : G.dist eL y ≤ 1 := by
            by_cases heq : eL = y; rw [heq, SimpleGraph.dist_self]; omega
            have ha' : G.Adj eL y := (J.hadj _ _).mpr ⟨heq, by linarith [J.hlr eL, heL_min y (Finset.mem_univ y)], h⟩
            have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
          have := (Finset.mem_filter.mp hyE).2; omega
        obtain ⟨u, huS, _, hul, hur⟩ := hcross_pt eL b (J.l y) heL_lt_y (by linarith [J.hlr y, J.hlr b]) q
        have hle_u : G.dist eL u ≤ q.length - 1 := by
          have hne_ub : u ≠ b := fun h => by rw [h] at hul; linarith [J.hlr y]
          have htu := SimpleGraph.Walk.length_takeUntil_lt_length huS hne_ub
          have := SimpleGraph.dist_le (q.takeUntil u huS); omega
        have huy : G.dist u y ≤ 1 := by
          by_cases heq : u = y; rw [heq, SimpleGraph.dist_self]; omega
          have ha' : G.Adj u y := (J.hadj _ _).mpr ⟨heq, by linarith [J.hlr y], hur⟩
          have : (SimpleGraph.Walk.cons ha' .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
        have htri : G.dist eL y ≤ G.dist eL u + G.dist u y := by
          obtain ⟨q1, hq1⟩ := hconn.exists_walk_length_eq_dist eL u
          obtain ⟨q2, hq2⟩ := hconn.exists_walk_length_eq_dist u y
          have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
        have hyD := (Finset.mem_filter.mp hyE).2; omega
      linarith
    exact ⟨eL, eR, D, EL, ER, CR, BR, hD_ge3, rfl, fun x => heL_min x (Finset.mem_univ x),
      fun x => heR_max x (Finset.mem_univ x), hdiam, rfl, rfl, rfl, rfl, hdiam_sides, hdisj_ELR, hBR_lt_CR⟩
  obtain ⟨eL, eR, D, EL, ER, CR, BR, hD3, heLR, heL_min, heR_max, hdiam, hEL, hER, hCR, hBR, hds, hdisj, hBR_lt_CR⟩ :=
    hdiam_struct I hconnM hnoU
  obtain ⟨eL', eR', D', EL', ER', CR', BR', hD3', heLR', heL'_min, heR'_max, hdiam', hEL', hER', hCR', hBR', hds', hdisj', _⟩ :=
    hdiam_struct I' hconnM' hnoU'
  -- Helper: any iso η : M ≃g M' preserves dist and hence D = D'!
  have hdist_iso : ∀ (η : M ≃g M') (a b : V), M'.dist (η a) (η b) = M.dist a b := fun η a b => by
    apply le_antisymm
    · obtain ⟨q, hq⟩ := hconnM.exists_walk_length_eq_dist a b
      let f : M →g M' := { toFun := η, map_rel' := fun h => η.map_rel_iff.mpr h }
      have h1 := SimpleGraph.dist_le (q.map f)
      rw [SimpleGraph.Walk.length_map, hq] at h1; exact h1
    · obtain ⟨q, hq⟩ := hconnM'.exists_walk_length_eq_dist (η a) (η b)
      let f' : M' →g M := { toFun := η.symm, map_rel' := fun h => η.symm.map_rel_iff.mpr h }
      let hq' : M.Walk (η.symm (η a)) (η.symm (η b)) := q.map f'
      have hlen : hq'.length = M'.dist (η a) (η b) := (SimpleGraph.Walk.length_map f' q).trans hq
      have hwalk_le : ∀ {u1 u2 v1 v2 : V} (hu : u1 = u2) (hv : v1 = v2) (r : M.Walk u1 v1),
          M.dist u2 v2 ≤ r.length := by rintro u1 _ v1 _ rfl rfl r; exact SimpleGraph.dist_le r
      exact hlen ▸ hwalk_le (η.symm_apply_apply a) (η.symm_apply_apply b) hq'
  have hDD' : D = D' := le_antisymm
    (heLR ▸ (hdist_iso γ1 eL eR) ▸ hdiam' (γ1 eL) (γ1 eR))
    (heLR' ▸ by have := hdist_iso γ1 (γ1.symm eL') (γ1.symm eR'); simp only [γ1.apply_symm_apply] at this; rw [this]; exact hdiam _ _)
  -- Helper: any iso η : M ≃g M' either sends (EL, ER) -> (EL', ER') or (ER', EL')!
  have hiso_sides : ∀ η : M ≃g M',
      (∀ y : V, y ∈ ER ↔ η y ∈ ER') ∨ (∀ y : V, y ∈ ER ↔ η y ∈ EL') := by
    intro η
    have h1 : M'.dist (η eL) (η eR) = D' := by rw [hdist_iso η, heLR, hDD']
    rcases hds' (η eL) (η eR) h1 with ⟨hL1, hR1⟩ | ⟨hR1, hL1⟩
    · left; intro y; constructor
      · intro hy; rw [hER, Finset.mem_filter] at hy
        have hd : M'.dist (η eL) (η y) = D' := by rw [hdist_iso η, hy.2, hDD']
        rcases hds' (η eL) (η y) hd with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact h2
        · exact (Finset.disjoint_left.mp hdisj' hL1 h2).elim
      · intro hy; rw [hER, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hdist_iso η, hDD']
        -- η eL ∈ EL' and η y ∈ ER' ⇒ M'.dist (η eL) (η y) = D'? Wait: apply hds to η.symm eL' and y!
        have h2 : M.dist (η.symm eL') (η.symm eR') = D := by
          have := hdist_iso η (η.symm eL') (η.symm eR'); simp only [η.apply_symm_apply] at this; rw [← this, heLR', hDD']
        have hsymL : η.symm eL' ∈ EL := by
          rcases hds (η.symm eL') (η.symm eR') h2 with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact ha
          · exfalso
            have hd2 : M'.dist (η eL) eL' = D' := by
              rw [hER, Finset.mem_filter] at ha
              have := hdist_iso η eL (η.symm eL'); simp only [η.apply_symm_apply] at this; rw [this, ha.2, hDD']
            have heL'_EL' : eL' ∈ EL' := by rw [hEL', Finset.mem_filter]; exact ⟨Finset.mem_univ _, heLR'⟩
            rcases hds' (η eL) eL' hd2 with ⟨_, hb⟩ | ⟨hb, _⟩
            · exact Finset.disjoint_left.mp hdisj' heL'_EL' hb
            · exact Finset.disjoint_left.mp hdisj' hL1 hb
        have hd3 : M.dist (η.symm eL') y = D := by
          rw [hER', Finset.mem_filter] at hy
          have := hdist_iso η (η.symm eL') y; simp only [η.apply_symm_apply] at this; rw [← this, hy.2, hDD']
        rcases hds (η.symm eL') y hd3 with ⟨_, hb⟩ | ⟨hb, _⟩
        · rw [hER, Finset.mem_filter] at hb; rw [hdist_iso η, hb.2, hDD']
        · exact (Finset.disjoint_left.mp hdisj hsymL hb).elim
    · right; intro y; constructor
      · intro hy; rw [hER, Finset.mem_filter] at hy
        have hd : M'.dist (η eL) (η y) = D' := by rw [hdist_iso η, hy.2, hDD']
        rcases hds' (η eL) (η y) hd with ⟨h2, _⟩ | ⟨_, h2⟩
        · exact (Finset.disjoint_left.mp hdisj' h2 hR1).elim
        · exact h2
      · intro hy
        have h2 : M.dist (η.symm eL') (η.symm eR') = D := by
          have := hdist_iso η (η.symm eL') (η.symm eR'); simp only [η.apply_symm_apply] at this; rw [← this, heLR', hDD']
        have hsymR : η.symm eR' ∈ EL := by
          rcases hds (η.symm eL') (η.symm eR') h2 with ⟨_, hb⟩ | ⟨_, hb⟩
          · exfalso
            have hd2 : M'.dist (η eL) eR' = D' := by
              rw [hER, Finset.mem_filter] at hb
              have := hdist_iso η eL (η.symm eR'); simp only [η.apply_symm_apply] at this; rw [this, hb.2, hDD']
            have heR'_ER' : eR' ∈ ER' := by rw [hER', Finset.mem_filter]; exact ⟨Finset.mem_univ _, heLR'⟩
            rcases hds' (η eL) eR' hd2 with ⟨ha, _⟩ | ⟨_, ha⟩
            · exact Finset.disjoint_left.mp hdisj' ha hR1
            · exact Finset.disjoint_left.mp hdisj' ha heR'_ER'
          · exact hb
        have hd3 : M.dist y (η.symm eR') = D := by
          rw [hEL', Finset.mem_filter] at hy
          have := hdist_iso η y (η.symm eR'); simp only [η.apply_symm_apply] at this; rw [← this, hy.2, hDD']
        rw [M.dist_comm] at hd3
        rcases hds (η.symm eR') y hd3 with ⟨_, hb⟩ | ⟨hb, _⟩
        · exact hb
        · exact (Finset.disjoint_left.mp hdisj hsymR hb).elim
  -- Helper: S1 ⊆ BR, S2 ⊆ ER ∪ CR, and S1' vertices have dist <= 1 to eL', S2' vertices have dist <= 1 to eR'!
  have hS1_dist : ∀ x ∈ S1, M.dist eL x ≤ 1 := fun x hx => by
    by_cases h : eL = x; rw [h, SimpleGraph.dist_self]; omega
    have ha : M.Adj eL x := (I.hadj eL x).mpr ⟨h, by linarith [heL_min x, I.hlr eL], by linarith [(hbounds eL).1, (hS1 x).mp hx]⟩
    have : (SimpleGraph.Walk.cons ha .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
  have hS1'_dist : ∀ x ∈ S1', M'.dist eL' x ≤ 1 := fun x hx => by
    by_cases h : eL' = x; rw [h, SimpleGraph.dist_self]; omega
    have ha : M'.Adj eL' x := (I'.hadj eL' x).mpr ⟨h, by linarith [heL'_min x, I'.hlr eL'], by linarith [(hbounds' eL').1, (hS1' x).mp hx]⟩
    have : (SimpleGraph.Walk.cons ha .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
  have hS2_dist : ∀ y ∈ S2, M.dist y eR ≤ 1 := fun y hy => by
    by_cases h : y = eR; rw [h, SimpleGraph.dist_self]; omega
    have ha : M.Adj y eR := (I.hadj y eR).mpr ⟨h, by linarith [heR_max y, I.hlr eR], by linarith [(hbounds eR).2, (hS2 y).mp hy]⟩
    have : (SimpleGraph.Walk.cons ha .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
  have hS2'_dist : ∀ y ∈ S2', M'.dist y eR' ≤ 1 := fun y hy => by
    by_cases h : y = eR'; rw [h, SimpleGraph.dist_self]; omega
    have ha : M'.Adj y eR' := (I'.hadj y eR').mpr ⟨h, by linarith [heR'_max y, I'.hlr eR'], by linarith [(hbounds' eR').2, (hS2' y).mp hy]⟩
    have : (SimpleGraph.Walk.cons ha .nil).length = 1 := rfl; rw [← this]; exact SimpleGraph.dist_le _
  have htri' : ∀ a b c : W, M'.dist a c ≤ M'.dist a b + M'.dist b c := fun a b c => by
    obtain ⟨q1, hq1⟩ := hconnM'.exists_walk_length_eq_dist a b
    obtain ⟨q2, hq2⟩ := hconnM'.exists_walk_length_eq_dist b c
    have := SimpleGraph.dist_le (q1.append q2); simp only [SimpleGraph.Walk.length_append] at this; omega
  -- Show γ1 preserves ER ↔ ER' and γ2 preserves ER ↔ ER'!
  have hγ1_ER : ∀ y : V, y ∈ ER ↔ γ1 y ∈ ER' := by
    rcases hiso_sides γ1 with hok | hflip
    · exact hok
    · exfalso; obtain ⟨y0, hy0⟩ := hS2ne
      have heR_ER : eR ∈ ER := by rw [hER, Finset.mem_filter]; exact ⟨Finset.mem_univ _, heLR⟩
      have h1 : γ1 eR ∈ EL' := (hflip eR).mp heR_ER
      rw [hEL', Finset.mem_filter] at h1
      have h2 := hS2'_dist (γ1 y0) ((hγ1 y0).mp hy0)
      have h3 : M'.dist (γ1 y0) (γ1 eR) ≤ 1 := by rw [hdist_iso γ1]; exact hS2_dist y0 hy0
      have h4 := htri' (γ1 eR) (γ1 y0) eR'
      rw [M'.dist_comm (u := γ1 eR) (v := γ1 y0)] at h4; omega
  have hγ2_ER : ∀ y : V, y ∈ ER ↔ γ2 y ∈ ER' := by
    rcases hiso_sides γ2 with hok | hflip
    · exact hok
    · exfalso; obtain ⟨x0, hx0⟩ := hS1ne
      -- Wait: if γ2 maps ER -> EL', then γ2 eL ∈ ER'!
      have h1 : M'.dist (γ2 eL) (γ2 eR) = D' := by rw [hdist_iso γ2, heLR, hDD']
      have heR_ER : eR ∈ ER := by rw [hER, Finset.mem_filter]; exact ⟨Finset.mem_univ _, heLR⟩
      have h2 : γ2 eR ∈ EL' := (hflip eR).mp heR_ER
      have h3 : γ2 eL ∈ ER' := by
        rcases hds' (γ2 eL) (γ2 eR) h1 with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact (Finset.disjoint_left.mp hdisj' h2 hb).elim
        · exact ha
      rw [hER', Finset.mem_filter] at h3
      have h4 := hS1'_dist (γ2 x0) ((hγ2 x0).mp hx0)
      have h5 : M'.dist (γ2 x0) (γ2 eL) ≤ 1 := by rw [hdist_iso γ2, M.dist_comm]; exact hS1_dist x0 hx0
      have h6 := htri' eL' (γ2 x0) (γ2 eL); omega
  -- Hence γ := γ1.trans γ2.symm : M ≃g M preserves ER, CR, BR!
  let γ : M ≃g M := γ1.trans γ2.symm
  have hγ_ER : ∀ y : V, y ∈ ER ↔ γ y ∈ ER := fun y => by
    change y ∈ ER ↔ γ2.symm (γ1 y) ∈ ER
    rw [hγ1_ER y, hγ2_ER (γ2.symm (γ1 y)), γ2.apply_symm_apply]
  have hγ_CR : ∀ c : V, c ∈ CR ↔ γ c ∈ CR := fun c => by
    rw [hCR, Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcE, y, hyE, hcy⟩
      exact ⟨mt (hγ_ER c).mpr hcE, γ y, (hγ_ER y).mp hyE, (γ.map_rel_iff (a := c) (b := y)).mpr hcy⟩
    · rintro ⟨hcE, y, hyE, hcy⟩
      refine ⟨mt (hγ_ER c).mp hcE, γ.symm y, (hγ_ER (γ.symm y)).mpr (by simpa using hyE),
        (γ.map_rel_iff (a := c) (b := γ.symm y)).mp (by simpa using hcy)⟩
  have hγ_BR : ∀ b : V, b ∈ BR ↔ γ b ∈ BR := fun b => by
    rw [hBR, Finset.mem_sdiff, Finset.mem_sdiff]; simp only [Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h h' => h (by rcases h' with h1 | h2; exact Or.inl ((hγ_ER b).mpr h1); exact Or.inr ((hγ_CR b).mpr h2)),
      fun h h' => h (by rcases h' with h1 | h2; exact Or.inl ((hγ_ER b).mp h1); exact Or.inr ((hγ_CR b).mp h2))⟩
  -- S1 ⊆ BR and S2 ∩ BR = ∅!
  have hS1_BR : ∀ x ∈ S1, x ∈ BR := by
    intro x hx; rw [hBR, Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
    have hx1 := hS1_dist x hx
    rcases Finset.mem_union.mp h with hE | hC
    · rw [hER, Finset.mem_filter] at hE; omega
    · rw [hCR, Finset.mem_filter] at hC; obtain ⟨_, _, y, hyE, hxy⟩ := hC
      rw [hER, Finset.mem_filter] at hyE
      have htri : M.dist eL y ≤ M.dist eL x + 1 := by
        obtain ⟨q, hq⟩ := hconnM.exists_walk_length_eq_dist eL x
        have := SimpleGraph.dist_le (q.append (SimpleGraph.Walk.cons hxy .nil))
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega
      omega
  have hS2_not_BR : ∀ y ∈ S2, y ∉ BR := by
    intro y hy hB
    rw [hBR, Finset.mem_sdiff] at hB
    have hy_notE : y ∉ ER := fun h => hB.2 (Finset.mem_union_left _ h)
    have hy_notC : y ∉ CR := fun h => hB.2 (Finset.mem_union_right _ h)
    have heR_ER : eR ∈ ER := by rw [hER, Finset.mem_filter]; exact ⟨Finset.mem_univ _, heLR⟩
    have hy_ne : y ≠ eR := fun h => hy_notE (h ▸ heR_ER)
    have hy_adj : M.Adj y eR := (I.hadj y eR).mpr ⟨hy_ne, by linarith [heR_max y, I.hlr eR], by linarith [(hbounds eR).2, (hS2 y).mp hy]⟩
    exact hy_notC (by rw [hCR, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy_notE, eR, heR_ER, hy_adj⟩)
  -- Nested neighborhoods: ∀ c ∈ CR, ∀ b ∈ BR, M.Adj b c ↔ M.Adj b (γ c)!
  have hCR_same_BR : ∀ c ∈ CR, ∀ b ∈ BR, M.Adj b c ↔ M.Adj b (γ c) := by
    intro c hc
    have hc' : γ c ∈ CR := (hγ_CR c).mp hc
    have hcard : (M.neighborFinset c ∩ BR).card = (M.neighborFinset (γ c) ∩ BR).card := by
      refine Finset.card_bij (fun b _ => γ b) ?_ ?_ ?_
      · intro b hb; obtain ⟨hbc, hbB⟩ := Finset.mem_inter.mp hb
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((γ.map_rel_iff (a := c) (b := b)).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hbc)), (hγ_BR b).mp hbB⟩
      · intro _ _ _ _ h; exact γ.injective h
      · intro b hb; obtain ⟨hbc, hbB⟩ := Finset.mem_inter.mp hb
        exact ⟨γ.symm b, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((γ.map_rel_iff (a := c) (b := γ.symm b)).mp (by simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hbc)), (hγ_BR (γ.symm b)).mpr (by simpa using hbB)⟩, γ.apply_symm_apply b⟩
    have hchar : ∀ z ∈ CR, ∀ b ∈ BR, M.Adj b z ↔ I.l z ≤ I.r b := fun z hz b hb => by
      rw [I.hadj]
      have hne : b ≠ z := fun h => by rw [hBR, Finset.mem_sdiff] at hb; exact hb.2 (Finset.mem_union_right _ (h ▸ hz))
      have hlt := hBR_lt_CR b hb z hz
      exact ⟨fun h => h.2.2, fun h => ⟨hne, by linarith [I.hlr b], h⟩⟩
    have hset_eq : M.neighborFinset c ∩ BR = M.neighborFinset (γ c) ∩ BR := by
      rcases le_total (I.l c) (I.l (γ c)) with hle | hle
      · refine (Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard)).symm
        intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hb; rw [SimpleGraph.mem_neighborFinset] at h1
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hchar c hc b h2).mpr (le_trans hle ((hchar (γ c) hc' b h2).mp h1.symm))).symm, h2⟩
      · refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq hcard.symm)
        intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hb; rw [SimpleGraph.mem_neighborFinset] at h1
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ((hchar (γ c) hc' b h2).mpr (le_trans hle ((hchar c hc b h2).mp h1.symm))).symm, h2⟩
    intro b hb
    have hmem : b ∈ M.neighborFinset c ∩ BR ↔ b ∈ M.neighborFinset (γ c) ∩ BR := by rw [hset_eq]
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hb, and_true] at hmem
    exact ⟨fun h => (hmem.mp h.symm).symm, fun h => (hmem.mpr h.symm).symm⟩
  have hno_BR_ER : ∀ b ∈ BR, ∀ y ∈ ER, ¬ M.Adj b y := fun b hb y hy ha => by
    rw [hBR, Finset.mem_sdiff] at hb
    exact hb.2 (Finset.mem_union_right _ (by rw [hCR, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun h => hb.2 (Finset.mem_union_left _ h), y, hy, ha⟩))
  -- Build σM(x) = if x ∈ BR then x else γ x, and return τ := σM.trans γ2!
  let fσ : V → V := fun v => if v ∈ BR then v else γ v
  let gσ : V → V := fun v => if v ∈ BR then v else γ.symm v
  let σM : M ≃g M :=
    { toEquiv := ⟨fσ, gσ,
        fun v => by dsimp only [fσ, gσ]; by_cases hv : v ∈ BR; rw [if_pos hv, if_pos hv]; rw [if_neg hv, if_neg (mt (hγ_BR v).mpr hv), γ.symm_apply_apply],
        fun v => by dsimp only [fσ, gσ]; by_cases hv : v ∈ BR; rw [if_pos hv, if_pos hv]; rw [if_neg hv, if_neg (fun h => hv (by simpa using (hγ_BR (γ.symm v)).mp h)), γ.apply_symm_apply]⟩
      map_rel_iff' := fun {x y} => by
        change M.Adj (fσ x) (fσ y) ↔ M.Adj x y
        by_cases hx : x ∈ BR <;> by_cases hy : y ∈ BR
        · simp only [fσ, if_pos hx, if_pos hy]
        · simp only [fσ, if_pos hx, if_neg hy]
          have hyUC : y ∈ ER ∪ CR := by by_contra h; exact hy (by rw [hBR, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, h⟩)
          rcases Finset.mem_union.mp hyUC with hyE | hyC
          · exact iff_of_false (hno_BR_ER x hx (γ y) ((hγ_ER y).mp hyE)) (hno_BR_ER x hx y hyE)
          · exact (hCR_same_BR y hyC x hx).symm
        · simp only [fσ, if_neg hx, if_pos hy]
          have hxUC : x ∈ ER ∪ CR := by by_contra h; exact hx (by rw [hBR, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, h⟩)
          rcases Finset.mem_union.mp hxUC with hxE | hxC
          · exact iff_of_false (fun h => hno_BR_ER y hy (γ x) ((hγ_ER x).mp hxE) h.symm) (fun h => hno_BR_ER y hy x hxE h.symm)
          · exact ⟨fun h => ((hCR_same_BR x hxC y hy).mpr h.symm).symm, fun h => ((hCR_same_BR x hxC y hy).mp h.symm).symm⟩
        · simp only [fσ, if_neg hx, if_neg hy]; exact γ.map_rel_iff (a := x) (b := y) }
  refine ⟨σM.trans γ2, fun v => ?_, fun v => ?_⟩
  · change v ∈ S1 ↔ γ2 (fσ v) ∈ S1'
    by_cases hv : v ∈ BR
    · simp only [fσ, if_pos hv]; exact hγ2 v
    · simp only [fσ, if_neg hv]
      have hv1 : v ∉ S1 := fun h => hv (hS1_BR v h)
      have hγv1 : γ v ∉ S1 := fun h => (mt (hγ_BR v).mpr hv) (hS1_BR (γ v) h)
      exact iff_of_false hv1 (mt (hγ2 (γ v)).mpr hγv1)
  · change v ∈ S2 ↔ γ2 (fσ v) ∈ S2'
    by_cases hv : v ∈ BR
    · simp only [fσ, if_pos hv]
      have hv2 : v ∉ S2 := fun h => hS2_not_BR v h hv
      have hγ2v2 : γ2 v ∉ S2' := fun h => by
        have hpre : γ.symm v ∈ S2 := (hγ1 (γ.symm v)).mpr (by
          change γ1 (γ1.symm (γ2 v)) ∈ S2'; rw [γ1.apply_symm_apply]; exact h)
        exact hS2_not_BR (γ.symm v) hpre ((hγ_BR (γ.symm v)).mpr (by simpa using hv))
      exact iff_of_false hv2 hγ2v2
    · simp only [fσ, if_neg hv]
      change v ∈ S2 ↔ γ2 (γ2.symm (γ1 v)) ∈ S2'
      rw [γ2.apply_symm_apply]; exact hγ1 v


/- Core Case 5c induction: given interval graphs K on V, K' on W with extreme pairs (f1, f2), (g1, g2),
    φa : K ≃g K', ψ1 : K - f1 ≃g K' - g1 (f2 ↦ g2), ψ2 : K - f2 ≃g K' - g2 (f1 ↦ g1),
    there exists ψ : K ≃g K' with ψ f1 = g1 ∧ ψ f2 = g2! -/
lemma reconst_case_5c_core : ∀ (m : ℕ) {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (_hm : Fintype.card V ≤ m)
    {K : SimpleGraph V} {K' : SimpleGraph W}
    (I : PIntervalRep K) (I' : PIntervalRep K')
    (f1 f2 : V) (g1 g2 : W)
    (hf_lt : I.r f1 < I.l f2)
    (hf1_ext : ∀ v : V, v ≠ f1 → I.r f1 < I.r v)
    (hf2_ext : ∀ v : V, v ≠ f2 → I.l v < I.l f2)
    (hdist3 : ∀ u : V, ¬ (K.Adj f1 u ∧ K.Adj u f2))
    (hg_lt : I'.r g1 < I'.l g2)
    (hg1_ext : ∀ w : W, w ≠ g1 → I'.r g1 < I'.r w)
    (hg2_ext : ∀ w : W, w ≠ g2 → I'.l w < I'.l g2)
    (hdist3' : ∀ u : W, ¬ (K'.Adj g1 u ∧ K'.Adj u g2))
    (φa : K ≃g K')
    (ψ1 : K.induce ({f1}ᶜ : Set V) ≃g K'.induce ({g1}ᶜ : Set W))
    (hψ1 : (ψ1 ⟨f2, fun h => by rw [← h] at hf_lt; linarith [I.hlr f2]⟩).1 = g2)
    (ψ2 : K.induce ({f2}ᶜ : Set V) ≃g K'.induce ({g2}ᶜ : Set W))
    (_hψ2 : (ψ2 ⟨f1, fun h => by rw [h] at hf_lt; linarith [I.hlr f2]⟩).1 = g1),
    ∃ ψ : K ≃g K', ψ f1 = g1 ∧ ψ f2 = g2 := by
  intro m
  induction m with
  | zero =>
    intro V W _ _ _ _ hm K K' I I' f1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨f1⟩
    omega
  | succ m ih =>
    intro V W _ _ _ _ hm K K' I I' f1 f2 g1 g2 hf_lt hf1_ext hf2_ext hdist3 hg_lt hg1_ext hg2_ext hdist3' φa ψ1 hψ1 ψ2 hψ2
    have hfne : f1 ≠ f2 := fun h => by rw [h] at hf_lt; linarith [I.hlr f2]
    have hgne : g1 ≠ g2 := fun h => by rw [h] at hg_lt; linarith [I'.hlr g2]
    have hna_f : ¬ K.Adj f1 f2 := fun h => by have := (I.hadj f1 f2).mp h; linarith
    have hna_g : ¬ K'.Adj g1 g2 := fun h => by have := (I'.hadj g1 g2).mp h; linarith
    have hcardVW : Fintype.card V = Fintype.card W := Fintype.card_congr φa.toEquiv
    -- Simpliciality of f1, f2, g1, g2!
    have hf1_simp : ∀ a b : V, K.Adj f1 a → K.Adj f1 b → a ≠ b → K.Adj a b := fun a b ha hb hab => by
      have ha' := (I.hadj f1 a).mp ha; have hb' := (I.hadj f1 b).mp hb
      exact (I.hadj a b).mpr ⟨hab, by linarith [hf1_ext b hb'.1.symm], by linarith [hf1_ext a ha'.1.symm]⟩
    have hf2_simp : ∀ a b : V, K.Adj f2 a → K.Adj f2 b → a ≠ b → K.Adj a b := fun a b ha hb hab => by
      have ha' := (I.hadj f2 a).mp ha; have hb' := (I.hadj f2 b).mp hb
      exact (I.hadj a b).mpr ⟨hab, by linarith [hf2_ext a ha'.1.symm], by linarith [hf2_ext b hb'.1.symm]⟩
    have hg1_simp : ∀ a b : W, K'.Adj g1 a → K'.Adj g1 b → a ≠ b → K'.Adj a b := fun a b ha hb hab => by
      have ha' := (I'.hadj g1 a).mp ha; have hb' := (I'.hadj g1 b).mp hb
      exact (I'.hadj a b).mpr ⟨hab, by linarith [hg1_ext b hb'.1.symm], by linarith [hg1_ext a ha'.1.symm]⟩
    have hg2_simp : ∀ a b : W, K'.Adj g2 a → K'.Adj g2 b → a ≠ b → K'.Adj a b := fun a b ha hb hab => by
      have ha' := (I'.hadj g2 a).mp ha; have hb' := (I'.hadj g2 b).mp hb
      exact (I'.hadj a b).mpr ⟨hab, by linarith [hg2_ext a ha'.1.symm], by linarith [hg2_ext b hb'.1.symm]⟩
    -- Helper: deleting a simplicial vertex preserves reachability among remaining vertices!
    have hsimp_reach : ∀ {X : Type} {G : SimpleGraph X} (s : X)
        (_hsimp : ∀ a b : X, G.Adj s a → G.Adj s b → a ≠ b → G.Adj a b)
        (u v : ({s}ᶜ : Set X)), (G.induce ({s}ᶜ : Set X)).Reachable u v ↔ G.Reachable u.1 v.1 := by
      intro X G s hsimp u v
      constructor
      · intro hr; obtain ⟨p⟩ := hr
        exact (p.map ({ toFun := Subtype.val, map_rel' := fun h => h } : G.induce ({s}ᶜ : Set X) →g G)).reachable
      · intro hr; obtain ⟨p⟩ := hr
        suffices ∀ (k : ℕ) (x y : X) (hx : x ≠ s) (hy : y ≠ s) (q : G.Walk x y), q.length ≤ k →
            (G.induce ({s}ᶜ : Set X)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this p.length u.1 v.1 u.2 v.2 p le_rfl
        intro k
        induction k with
        | zero =>
          intro x y hx hy q hq
          have heq : x = y := SimpleGraph.Walk.eq_of_length_eq_zero (p := q) (by omega)
          subst heq; exact SimpleGraph.Reachable.refl _
        | succ k ihk =>
          intro x y hx hy q hq
          cases q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ z _ hxz q' =>
            by_cases hzs : z = s
            · subst z
              cases q' with
              | nil => exact (hy rfl).elim
              | @cons _ w _ hsw q'' =>
                by_cases hxw : x = w
                · subst w
                  exact ihk x y hx hy q'' (by simp only [SimpleGraph.Walk.length_cons] at hq; omega)
                · have hne_w : w ≠ s := (G.ne_of_adj hsw).symm
                  have hadj : (G.induce ({s}ᶜ : Set X)).Adj ⟨x, hx⟩ ⟨w, hne_w⟩ := hsimp x w hxz.symm hsw hxw
                  exact hadj.reachable.trans (ihk w y hne_w hy q'' (by simp only [SimpleGraph.Walk.length_cons] at hq; omega))
            · have hadj : (G.induce ({s}ᶜ : Set X)).Adj ⟨x, hx⟩ ⟨z, hzs⟩ := hxz
              exact hadj.reachable.trans (ihk z y hzs hy q' (by simp only [SimpleGraph.Walk.length_cons] at hq; omega))
    -- BRANCH 1: K is disconnected!
    by_cases hconnK : K.Connected
    swap
    · -- Compute |Comp_K(f2)| = |Comp_{K'}(g2)| via sum-of-component-sizes identity!
      have hcomp_size_del : ∀ {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X} (s : X)
          (_hsimp : ∀ a b : X, G.Adj s a → G.Adj s b → a ≠ b → G.Adj a b),
          let c := (Finset.univ.filter (fun x : X => G.Reachable s x)).card
          (∑ v : X, (Finset.univ.filter (fun x : X => G.Reachable v x)).card) =
          (∑ v : ({s}ᶜ : Set X), (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card) +
          (2 * c - 1) := by
        intro X _ _ G s hsimp c
        let Cs : Finset X := Finset.univ.filter (fun x : X => G.Reachable s x)
        have hs_mem : s ∈ Cs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl s⟩
        have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨s, hs_mem⟩
        have hcomp_out : ∀ v : ({s}ᶜ : Set X), v.1 ∉ Cs →
            (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card =
            (Finset.univ.filter (fun x : X => G.Reachable v.1 x)).card := by
          intro v hv
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach s hsimp v x).mp (Finset.mem_filter.mp hx).2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx; have hrx := (Finset.mem_filter.mp hx).2
            have hxs : x ≠ s := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hrx.symm⟩)
            exact ⟨⟨x, hxs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach s hsimp v ⟨x, hxs⟩).mpr hrx⟩, rfl⟩
        have hcomp_in : ∀ v : ({s}ᶜ : Set X), v.1 ∈ Cs →
            (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card + 1 = c := by
          intro v hv
          have hrv : G.Reachable s v.1 := (Finset.mem_filter.mp hv).2
          have heq : (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card = (Cs.erase s).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx
              have hr := (hsimp_reach s hsimp v x).mp (Finset.mem_filter.mp hx).2
              exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrv.trans hr⟩⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro x hx; obtain ⟨hxs, hxC⟩ := Finset.mem_erase.mp hx
              exact ⟨⟨x, hxs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach s hsimp v ⟨x, hxs⟩).mpr (hrv.symm.trans (Finset.mem_filter.mp hxC).2)⟩, rfl⟩
          rw [heq]; change (Cs.erase s).card + 1 = Cs.card; rw [Finset.card_erase_of_mem hs_mem]
          have hpos : 1 ≤ Cs.card := hc_pos; omega
        have hcomp_eq_c : ∀ v ∈ Cs, (Finset.univ.filter (fun x : X => G.Reachable v x)).card = c := by
          intro v hv; have hrv := (Finset.mem_filter.mp hv).2
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => hrv.trans h, fun h => hrv.symm.trans h⟩
        -- Split both sums into v ∈ Cs and v ∉ Cs!
        have hsumL : ∑ v : X, (Finset.univ.filter (fun x : X => G.Reachable v x)).card =
            (∑ v ∈ Finset.univ \ Cs, (Finset.univ.filter (fun x : X => G.Reachable v x)).card) + c * c := by
          have h1 := (Finset.sum_sdiff (Finset.subset_univ Cs) (f := fun v : X => (Finset.univ.filter (fun x : X => G.Reachable v x)).card)).symm
          rw [h1]; congr 1
          rw [Finset.sum_congr rfl hcomp_eq_c, Finset.sum_const, smul_eq_mul]
        let Cs' : Finset ({s}ᶜ : Set X) := Finset.univ.filter (fun v => v.1 ∈ Cs)
        have hCs'_card : Cs'.card = c - 1 := by
          have heq : Cs'.card = (Cs.erase s).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
            · intro x hx; exact Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro x hx; obtain ⟨hxs, hxC⟩ := Finset.mem_erase.mp hx
              exact ⟨⟨x, hxs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC⟩, rfl⟩
          rw [heq, Finset.card_erase_of_mem hs_mem]
        have hsumR : ∑ v : ({s}ᶜ : Set X), (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card =
            (∑ v ∈ Finset.univ \ Cs, (Finset.univ.filter (fun x : X => G.Reachable v x)).card) + (c - 1) * (c - 1) := by
          have h1 := (Finset.sum_sdiff (Finset.subset_univ Cs') (f := fun v : ({s}ᶜ : Set X) =>
            (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card)).symm
          rw [h1]; congr 1
          · refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
            · intro v hv; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro v hv; have hvnot := (Finset.mem_sdiff.mp hv).2
              have hvs : v ≠ s := fun h => hvnot (h ▸ hs_mem)
              exact ⟨⟨v, hvs⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hvnot (Finset.mem_filter.mp h).2⟩, rfl⟩
            · intro v hv; exact hcomp_out v (fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          · have hconst : ∀ v ∈ Cs', (Finset.univ.filter (fun x : ({s}ᶜ : Set X) => (G.induce ({s}ᶜ : Set X)).Reachable v x)).card = c - 1 := by
              intro v hv; have := hcomp_in v (Finset.mem_filter.mp hv).2; omega
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hCs'_card]
        rw [hsumL, hsumR]
        have hsq : c * c = (c - 1) * (c - 1) + (2 * c - 1) := by
          rcases Nat.exists_eq_add_of_le hc_pos with ⟨d, hd⟩; rw [hd]
          have h1' : 1 + d - 1 = d := by omega
          have h2' : 2 * (1 + d) - 1 = 2 * d + 1 := by omega
          rw [h1', h2']; ring
        omega
      have hsum_iso : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
          {G1 : SimpleGraph X} {G2 : SimpleGraph Y} (e : G1 ≃g G2),
          ∑ v : X, (Finset.univ.filter (fun x : X => G1.Reachable v x)).card =
          ∑ w : Y, (Finset.univ.filter (fun y : Y => G2.Reachable w y)).card := by
        intro X Y _ _ _ _ G1 G2 e
        refine Finset.sum_bij (fun v _ => e v) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => e.injective h)
          (fun w _ => ⟨e.symm w, Finset.mem_univ _, e.apply_symm_apply w⟩) (fun v _ => ?_)
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨p⟩ := (Finset.mem_filter.mp hx).2
          exact (p.map ({ toFun := e, map_rel' := fun h => e.map_rel_iff.mpr h } : G1 →g G2)).reachable
        · intro y hy; refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
          obtain ⟨p⟩ := (Finset.mem_filter.mp hy).2
          have := (p.map ({ toFun := e.symm, map_rel' := fun h => e.symm.map_rel_iff.mpr h } : G2 →g G1)).reachable
          simpa using this
      have hc2_eq : (Finset.univ.filter (fun x : V => K.Reachable f2 x)).card =
          (Finset.univ.filter (fun y : W => K'.Reachable g2 y)).card := by
        have h1 := hcomp_size_del f2 hf2_simp
        have h2 := hcomp_size_del g2 hg2_simp
        dsimp only at h1 h2
        have hs1 := hsum_iso φa
        rw [h1, h2] at hs1
        have hs2 : (∑ v : ({f2}ᶜ : Set V), (Finset.univ.filter (fun x : ({f2}ᶜ : Set V) => (K.induce ({f2}ᶜ : Set V)).Reachable v x)).card) =
            ∑ w : ({g2}ᶜ : Set W), (Finset.univ.filter (fun y : ({g2}ᶜ : Set W) => (K'.induce ({g2}ᶜ : Set W)).Reachable w y)).card := by
          convert hsum_iso ψ2
        rw [hs2] at hs1
        have hp1 : 1 ≤ (Finset.univ.filter (fun x : V => K.Reachable f2 x)).card :=
          Finset.card_pos.mpr ⟨f2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl f2⟩⟩
        have hp2 : 1 ≤ (Finset.univ.filter (fun y : W => K'.Reachable g2 y)).card :=
          Finset.card_pos.mpr ⟨g2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl g2⟩⟩
        omega
      -- Compare |Comp_{K-f1}(f2)| = |Comp_{K'-g1}(g2)| via ψ1!
      have hc2_del_eq : (Finset.univ.filter (fun x : ({f1}ᶜ : Set V) =>
          (K.induce ({f1}ᶜ : Set V)).Reachable ⟨f2, hfne.symm⟩ x)).card =
          (Finset.univ.filter (fun y : ({g1}ᶜ : Set W) =>
          (K'.induce ({g1}ᶜ : Set W)).Reachable ⟨g2, hgne.symm⟩ y)).card := by
        refine Finset.card_bij (fun x _ => ψ1 x) ?_ (fun _ _ _ _ h => ψ1.injective h) ?_
        · intro x hx; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨p⟩ := (Finset.mem_filter.mp hx).2
          have hr := (p.map ({ toFun := ψ1, map_rel' := fun h => ψ1.map_rel_iff.mpr h } : K.induce _ →g K'.induce _)).reachable
          change (K'.induce ({g1}ᶜ : Set W)).Reachable (ψ1 ⟨f2, hfne.symm⟩) (ψ1 x) at hr
          rwa [show ψ1 ⟨f2, hfne.symm⟩ = ⟨g2, hgne.symm⟩ from Subtype.ext hψ1] at hr
        · intro y hy; refine ⟨ψ1.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ψ1.apply_symm_apply y⟩
          obtain ⟨p⟩ := (Finset.mem_filter.mp hy).2
          have hr := (p.map ({ toFun := ψ1.symm, map_rel' := fun h => ψ1.symm.map_rel_iff.mpr h } : K'.induce _ →g K.induce _)).reachable
          change (K.induce ({f1}ᶜ : Set V)).Reachable (ψ1.symm ⟨g2, hgne.symm⟩) (ψ1.symm y) at hr
          have hinv : ψ1.symm ⟨g2, hgne.symm⟩ = ⟨f2, hfne.symm⟩ := by
            apply ψ1.injective; rw [ψ1.apply_symm_apply]; exact Subtype.ext hψ1.symm
          rwa [hinv] at hr
      -- Deduce K.Reachable f1 f2 ↔ K'.Reachable g1 g2!
      have hreach_iff : K.Reachable f1 f2 ↔ K'.Reachable g1 g2 := by
        have hdelG : (Finset.univ.filter (fun x : ({f1}ᶜ : Set V) =>
            (K.induce ({f1}ᶜ : Set V)).Reachable ⟨f2, hfne.symm⟩ x)).card =
            if K.Reachable f1 f2 then (Finset.univ.filter (fun x : V => K.Reachable f2 x)).card - 1
            else (Finset.univ.filter (fun x : V => K.Reachable f2 x)).card := by
          have heq : (Finset.univ.filter (fun x : ({f1}ᶜ : Set V) =>
              (K.induce ({f1}ᶜ : Set V)).Reachable ⟨f2, hfne.symm⟩ x)).card =
              ((Finset.univ.filter (fun x : V => K.Reachable f2 x)).erase f1).card := by
            refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro x hx; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach f1 hf1_simp _ _).mp (Finset.mem_filter.mp hx).2⟩⟩
            · intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_erase.mp hx
              exact ⟨⟨x, hx1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach f1 hf1_simp ⟨f2, hfne.symm⟩ ⟨x, hx1⟩).mpr (Finset.mem_filter.mp hx2).2⟩, rfl⟩
          rw [heq]; by_cases hr : K.Reachable f1 f2
          · rw [if_pos hr, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm⟩)]
          · rw [if_neg hr, Finset.erase_eq_of_notMem (fun h => hr (Finset.mem_filter.mp h).2.symm)]
        have hdelH : (Finset.univ.filter (fun y : ({g1}ᶜ : Set W) =>
            (K'.induce ({g1}ᶜ : Set W)).Reachable ⟨g2, hgne.symm⟩ y)).card =
            if K'.Reachable g1 g2 then (Finset.univ.filter (fun y : W => K'.Reachable g2 y)).card - 1
            else (Finset.univ.filter (fun y : W => K'.Reachable g2 y)).card := by
          have heq : (Finset.univ.filter (fun y : ({g1}ᶜ : Set W) =>
              (K'.induce ({g1}ᶜ : Set W)).Reachable ⟨g2, hgne.symm⟩ y)).card =
              ((Finset.univ.filter (fun y : W => K'.Reachable g2 y)).erase g1).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro y hy; exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach g1 hg1_simp _ _).mp (Finset.mem_filter.mp hy).2⟩⟩
            · intro y hy; obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp hy
              exact ⟨⟨y, hy1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach g1 hg1_simp ⟨g2, hgne.symm⟩ ⟨y, hy1⟩).mpr (Finset.mem_filter.mp hy2).2⟩, rfl⟩
          rw [heq]; by_cases hr : K'.Reachable g1 g2
          · rw [if_pos hr, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm⟩)]
          · rw [if_neg hr, Finset.erase_eq_of_notMem (fun h => hr (Finset.mem_filter.mp h).2.symm)]
        have hp1 : 1 ≤ (Finset.univ.filter (fun x : V => K.Reachable f2 x)).card :=
          Finset.card_pos.mpr ⟨f2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl f2⟩⟩
        rw [hdelG, hdelH] at hc2_del_eq
        by_cases h1 : K.Reachable f1 f2 <;> by_cases h2 : K'.Reachable g1 g2
        · exact iff_of_true h1 h2
        · rw [if_pos h1, if_neg h2] at hc2_del_eq; omega
        · rw [if_neg h1, if_pos h2] at hc2_del_eq; omega
        · exact iff_of_false h1 h2
      by_cases hr12 : K.Reachable f1 f2
      · -- Subbranch 1b: f1 and f2 are in the SAME component C0 (with |C0| < |V| since K is disconnected)!
        have hr12' : K'.Reachable g1 g2 := hreach_iff.mp hr12
        let C0 : Finset V := Finset.univ.filter (fun x => K.Reachable f1 x)
        let D0 : Finset W := Finset.univ.filter (fun y => K'.Reachable g1 y)
        have hf1C : f1 ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl f1⟩
        have hf2C : f2 ∈ C0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr12⟩
        have hg1D : g1 ∈ D0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl g1⟩
        have hg2D : g2 ∈ D0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr12'⟩
        have hC0_cl : ∀ x ∈ C0, ∀ y : V, K.Adj x y → y ∈ C0 := fun x hx y ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans ha.reachable⟩
        have hD0_cl : ∀ x ∈ D0, ∀ y : W, K'.Adj x y → y ∈ D0 := fun x hx y ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans ha.reachable⟩
        -- ψ1 preserves C0 \ {f1} ↔ D0 \ {g1}!
        have hψ1_C0 : ∀ x : ({f1}ᶜ : Set V), x.1 ∈ C0 ↔ (ψ1 x).1 ∈ D0 := by
          intro x; constructor
          · intro hx
            have hr := (hsimp_reach f1 hf1_simp ⟨f2, hfne.symm⟩ x).mpr (hr12.symm.trans (Finset.mem_filter.mp hx).2)
            obtain ⟨p⟩ := hr
            have hp := (p.map ({ toFun := ψ1, map_rel' := fun h => ψ1.map_rel_iff.mpr h } : K.induce _ →g K'.induce _)).reachable
            change (K'.induce ({g1}ᶜ : Set W)).Reachable (ψ1 ⟨f2, hfne.symm⟩) (ψ1 x) at hp
            rw [show ψ1 ⟨f2, hfne.symm⟩ = ⟨g2, hgne.symm⟩ from Subtype.ext hψ1] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr12'.trans ((hsimp_reach g1 hg1_simp _ _).mp hp)⟩
          · intro hy
            have hr := (hsimp_reach g1 hg1_simp ⟨g2, hgne.symm⟩ (ψ1 x)).mpr (hr12'.symm.trans (Finset.mem_filter.mp hy).2)
            obtain ⟨p⟩ := hr
            have hp := (p.map ({ toFun := ψ1.symm, map_rel' := fun h => ψ1.symm.map_rel_iff.mpr h } : K'.induce _ →g K.induce _)).reachable
            change (K.induce ({f1}ᶜ : Set V)).Reachable (ψ1.symm ⟨g2, hgne.symm⟩) (ψ1.symm (ψ1 x)) at hp
            have hinv : ψ1.symm ⟨g2, hgne.symm⟩ = ⟨f2, hfne.symm⟩ := by
              apply ψ1.injective; rw [ψ1.apply_symm_apply]; exact Subtype.ext hψ1.symm
            rw [hinv, ψ1.symm_apply_apply] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr12.trans ((hsimp_reach f1 hf1_simp _ _).mp hp)⟩
        have hψ2_C0 : ∀ x : ({f2}ᶜ : Set V), x.1 ∈ C0 ↔ (ψ2 x).1 ∈ D0 := by
          intro x; constructor
          · intro hx
            have hr := (hsimp_reach f2 hf2_simp ⟨f1, hfne⟩ x).mpr (Finset.mem_filter.mp hx).2
            obtain ⟨p⟩ := hr
            have hp := (p.map ({ toFun := ψ2, map_rel' := fun h => ψ2.map_rel_iff.mpr h } : K.induce _ →g K'.induce _)).reachable
            change (K'.induce ({g2}ᶜ : Set W)).Reachable (ψ2 ⟨f1, hfne⟩) (ψ2 x) at hp
            rw [show ψ2 ⟨f1, hfne⟩ = ⟨g1, hgne⟩ from Subtype.ext hψ2] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach g2 hg2_simp _ _).mp hp⟩
          · intro hy
            have hr := (hsimp_reach g2 hg2_simp ⟨g1, hgne⟩ (ψ2 x)).mpr (Finset.mem_filter.mp hy).2
            obtain ⟨p⟩ := hr
            have hp := (p.map ({ toFun := ψ2.symm, map_rel' := fun h => ψ2.symm.map_rel_iff.mpr h } : K'.induce _ →g K.induce _)).reachable
            change (K.induce ({f2}ᶜ : Set V)).Reachable (ψ2.symm ⟨g1, hgne⟩) (ψ2.symm (ψ2 x)) at hp
            have hinv : ψ2.symm ⟨g1, hgne⟩ = ⟨f1, hfne⟩ := by
              apply ψ2.injective; rw [ψ2.apply_symm_apply]; exact Subtype.ext hψ2.symm
            rw [hinv, ψ2.symm_apply_apply] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsimp_reach f2 hf2_simp _ _).mp hp⟩
        -- Build e_out : K[C0ᶜ] ≃g K'[D0ᶜ] from ψ1!
        let e_out : K.induce (C0 : Set V)ᶜ ≃g K'.induce (D0 : Set W)ᶜ :=
          { toFun := fun x =>
              have hx1 : x.1 ≠ f1 := fun h => x.2 (h ▸ hf1C)
              ⟨(ψ1 ⟨x.1, hx1⟩).1, fun h => x.2 ((hψ1_C0 ⟨x.1, hx1⟩).mpr h)⟩
            invFun := fun y =>
              have hy1 : y.1 ≠ g1 := fun h => y.2 (h ▸ hg1D)
              ⟨(ψ1.symm ⟨y.1, hy1⟩).1, fun h => y.2 (by simpa using (hψ1_C0 (ψ1.symm ⟨y.1, hy1⟩)).mp h)⟩
            left_inv := fun x => Subtype.ext (by change (ψ1.symm (ψ1 ⟨x.1, _⟩)).1 = x.1; rw [ψ1.symm_apply_apply])
            right_inv := fun y => Subtype.ext (by change (ψ1 (ψ1.symm ⟨y.1, _⟩)).1 = y.1; rw [ψ1.apply_symm_apply])
            map_rel_iff' := fun {x y} => ψ1.map_rel_iff (a := ⟨x.1, fun h => x.2 (h ▸ hf1C)⟩) (b := ⟨y.1, fun h => y.2 (h ▸ hf1C)⟩) }
        obtain ⟨φ0⟩ := iso_cancel_closed φa C0 D0 hC0_cl hD0_cl e_out
        -- Strictly smaller size: |C0| < |V| because K is disconnected!
        have hC0_lt : Fintype.card (C0 : Set V) ≤ m := by
          have hnot_all : ∃ z : V, z ∉ C0 := by
            by_contra hall; push Not at hall
            exact hconnK { preconnected := fun a b => (Finset.mem_filter.mp (hall a)).2.symm.trans (Finset.mem_filter.mp (hall b)).2, nonempty := ⟨f1⟩ }
          obtain ⟨z, hz⟩ := hnot_all
          have hsub : C0 ⊆ Finset.univ.erase z := fun x hx => Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hx), Finset.mem_univ _⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hle
          have hcardC : Fintype.card (C0 : Set V) = C0.card := by rw [Fintype.card_subtype]; congr 1; ext x; simp
          omega
        -- Restrict ψ1, ψ2 to C0 \ {f1}, C0 \ {f2}!
        let f1c : (C0 : Set V) := ⟨f1, hf1C⟩
        let f2c : (C0 : Set V) := ⟨f2, hf2C⟩
        let g1d : (D0 : Set W) := ⟨g1, hg1D⟩
        let g2d : (D0 : Set W) := ⟨g2, hg2D⟩
        let ψ1_0 : (K.induce (C0 : Set V)).induce ({f1c}ᶜ : Set (C0 : Set V)) ≃g
            (K'.induce (D0 : Set W)).induce ({g1d}ᶜ : Set (D0 : Set W)) :=
          { toFun := fun x =>
              have hx1 : x.1.1 ≠ f1 := fun h => x.2 (Subtype.ext h)
              ⟨⟨(ψ1 ⟨x.1.1, hx1⟩).1, (hψ1_C0 ⟨x.1.1, hx1⟩).mp x.1.2⟩, fun h => (ψ1 ⟨x.1.1, hx1⟩).2 (congrArg Subtype.val h)⟩
            invFun := fun y =>
              have hy1 : y.1.1 ≠ g1 := fun h => y.2 (Subtype.ext h)
              ⟨⟨(ψ1.symm ⟨y.1.1, hy1⟩).1, (hψ1_C0 (ψ1.symm ⟨y.1.1, hy1⟩)).mpr (by simp)⟩,
                fun h => (ψ1.symm ⟨y.1.1, hy1⟩).2 (congrArg Subtype.val h)⟩
            left_inv := fun x => Subtype.ext (Subtype.ext (by change (ψ1.symm (ψ1 ⟨x.1.1, _⟩)).1 = x.1.1; rw [ψ1.symm_apply_apply]))
            right_inv := fun y => Subtype.ext (Subtype.ext (by change (ψ1 (ψ1.symm ⟨y.1.1, _⟩)).1 = y.1.1; rw [ψ1.apply_symm_apply]))
            map_rel_iff' := fun {x y} => ψ1.map_rel_iff (a := ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩) (b := ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩) }
        let ψ2_0 : (K.induce (C0 : Set V)).induce ({f2c}ᶜ : Set (C0 : Set V)) ≃g
            (K'.induce (D0 : Set W)).induce ({g2d}ᶜ : Set (D0 : Set W)) :=
          { toFun := fun x =>
              have hx2 : x.1.1 ≠ f2 := fun h => x.2 (Subtype.ext h)
              ⟨⟨(ψ2 ⟨x.1.1, hx2⟩).1, (hψ2_C0 ⟨x.1.1, hx2⟩).mp x.1.2⟩, fun h => (ψ2 ⟨x.1.1, hx2⟩).2 (congrArg Subtype.val h)⟩
            invFun := fun y =>
              have hy2 : y.1.1 ≠ g2 := fun h => y.2 (Subtype.ext h)
              ⟨⟨(ψ2.symm ⟨y.1.1, hy2⟩).1, (hψ2_C0 (ψ2.symm ⟨y.1.1, hy2⟩)).mpr (by simp)⟩,
                fun h => (ψ2.symm ⟨y.1.1, hy2⟩).2 (congrArg Subtype.val h)⟩
            left_inv := fun x => Subtype.ext (Subtype.ext (by change (ψ2.symm (ψ2 ⟨x.1.1, _⟩)).1 = x.1.1; rw [ψ2.symm_apply_apply]))
            right_inv := fun y => Subtype.ext (Subtype.ext (by change (ψ2 (ψ2.symm ⟨y.1.1, _⟩)).1 = y.1.1; rw [ψ2.apply_symm_apply]))
            map_rel_iff' := fun {x y} => ψ2.map_rel_iff (a := ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩) (b := ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩) }
        obtain ⟨τ0, hτ01, hτ02⟩ := ih hC0_lt (I.induce (C0 : Set V)) (I'.induce (D0 : Set W))
          f1c f2c g1d g2d hf_lt (fun v hv => hf1_ext v.1 (fun h => hv (Subtype.ext h)))
          (fun v hv => hf2_ext v.1 (fun h => hv (Subtype.ext h))) (fun u => hdist3 u.1)
          hg_lt (fun w hw => hg1_ext w.1 (fun h => hw (Subtype.ext h)))
          (fun w hw => hg2_ext w.1 (fun h => hw (Subtype.ext h))) (fun u => hdist3' u.1)
          φ0 ψ1_0 (Subtype.ext hψ1) ψ2_0 (Subtype.ext hψ2)
        -- Glue τ0 on C0 and e_out on C0ᶜ!
        let toW : V → W := fun v => if h : v ∈ C0 then (τ0 ⟨v, h⟩).1 else (e_out ⟨v, h⟩).1
        let toV : W → V := fun w => if h : w ∈ D0 then (τ0.symm ⟨w, h⟩).1 else (e_out.symm ⟨w, h⟩).1
        refine ⟨{
          toFun := toW, invFun := toV
          left_inv := fun v => by
            dsimp only [toW, toV]
            by_cases h : v ∈ C0
            · have hw : (τ0 ⟨v, h⟩).1 ∈ D0 := (τ0 ⟨v, h⟩).2
              rw [dif_pos h, dif_pos hw]; change (τ0.symm (τ0 ⟨v, h⟩)).1 = v; rw [τ0.symm_apply_apply]
            · have hw : (e_out ⟨v, h⟩).1 ∉ D0 := (e_out ⟨v, h⟩).2
              rw [dif_neg h, dif_neg hw]; change (e_out.symm (e_out ⟨v, h⟩)).1 = v; rw [e_out.symm_apply_apply]
          right_inv := fun w => by
            dsimp only [toW, toV]
            by_cases h : w ∈ D0
            · have hv : (τ0.symm ⟨w, h⟩).1 ∈ C0 := (τ0.symm ⟨w, h⟩).2
              rw [dif_pos h, dif_pos hv]; change (τ0 (τ0.symm ⟨w, h⟩)).1 = w; rw [τ0.apply_symm_apply]
            · have hv : (e_out.symm ⟨w, h⟩).1 ∉ C0 := (e_out.symm ⟨w, h⟩).2
              rw [dif_neg h, dif_neg hv]; change (e_out (e_out.symm ⟨w, h⟩)).1 = w; rw [e_out.apply_symm_apply]
          map_rel_iff' := fun {x y} => by
            change K'.Adj (toW x) (toW y) ↔ K.Adj x y; dsimp only [toW]
            by_cases hx : x ∈ C0 <;> by_cases hy : y ∈ C0
            · simp only [dif_pos hx, dif_pos hy]; exact τ0.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
            · simp only [dif_pos hx, dif_neg hy]
              exact iff_of_false (fun h => (e_out ⟨y, hy⟩).2 (hD0_cl _ (τ0 ⟨x, hx⟩).2 _ h)) (fun h => hy (hC0_cl x hx y h))
            · simp only [dif_neg hx, dif_pos hy]
              exact iff_of_false (fun h => (e_out ⟨x, hx⟩).2 (hD0_cl _ (τ0 ⟨y, hy⟩).2 _ h.symm)) (fun h => hx (hC0_cl y hy x h.symm))
            · simp only [dif_neg hx, dif_neg hy]; exact e_out.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) },
          by change toW f1 = g1; dsimp only [toW]; rw [dif_pos hf1C]; exact congrArg Subtype.val hτ01,
          by change toW f2 = g2; dsimp only [toW]; rw [dif_pos hf2C]; exact congrArg Subtype.val hτ02⟩
      · -- Subbranch 1a: f1 and f2 are in DIFFERENT components C1, C2 (and g1, g2 in D1, D2)!
        have hr12' : ¬ K'.Reachable g1 g2 := mt hreach_iff.mpr hr12
        let C1 : Set V := {x : V | K.Reachable f1 x}
        let C2 : Set V := {x : V | K.Reachable f2 x}
        let D1 : Set W := {y : W | K'.Reachable g1 y}
        let D2 : Set W := {y : W | K'.Reachable g2 y}
        have hC1_nf2 : ∀ x ∈ C1, x ≠ f2 := fun x hx h => hr12 (h ▸ hx)
        have hD1_ng2 : ∀ y ∈ D1, y ≠ g2 := fun y hy h => hr12' (h ▸ hy)
        have hC2_nf1 : ∀ x ∈ C2, x ≠ f1 := fun x hx h => hr12 (h ▸ hx).symm
        have hD2_ng1 : ∀ y ∈ D2, y ≠ g1 := fun y hy h => hr12' (h ▸ hy).symm
        have hψ2_C1 : ∀ x : ({f2}ᶜ : Set V), x.1 ∈ C1 ↔ (ψ2 x).1 ∈ D1 := fun x => by
          constructor
          · intro hx; obtain ⟨p⟩ := (hsimp_reach f2 hf2_simp ⟨f1, hfne⟩ x).mpr hx
            have hp := (p.map ({ toFun := ψ2, map_rel' := fun h => ψ2.map_rel_iff.mpr h } : K.induce _ →g K'.induce _)).reachable
            change (K'.induce ({g2}ᶜ : Set W)).Reachable (ψ2 ⟨f1, hfne⟩) (ψ2 x) at hp
            rw [show ψ2 ⟨f1, hfne⟩ = ⟨g1, hgne⟩ from Subtype.ext hψ2] at hp
            exact (hsimp_reach g2 hg2_simp _ _).mp hp
          · intro hy; obtain ⟨p⟩ := (hsimp_reach g2 hg2_simp ⟨g1, hgne⟩ (ψ2 x)).mpr hy
            have hp := (p.map ({ toFun := ψ2.symm, map_rel' := fun h => ψ2.symm.map_rel_iff.mpr h } : K'.induce _ →g K.induce _)).reachable
            change (K.induce ({f2}ᶜ : Set V)).Reachable (ψ2.symm ⟨g1, hgne⟩) (ψ2.symm (ψ2 x)) at hp
            have hinv : ψ2.symm ⟨g1, hgne⟩ = ⟨f1, hfne⟩ := by
              apply ψ2.injective; rw [ψ2.apply_symm_apply]; exact Subtype.ext hψ2.symm
            rw [hinv, ψ2.symm_apply_apply] at hp; exact (hsimp_reach f2 hf2_simp _ _).mp hp
        have hψ1_C2 : ∀ x : ({f1}ᶜ : Set V), x.1 ∈ C2 ↔ (ψ1 x).1 ∈ D2 := fun x => by
          constructor
          · intro hx; obtain ⟨p⟩ := (hsimp_reach f1 hf1_simp ⟨f2, hfne.symm⟩ x).mpr hx
            have hp := (p.map ({ toFun := ψ1, map_rel' := fun h => ψ1.map_rel_iff.mpr h } : K.induce _ →g K'.induce _)).reachable
            change (K'.induce ({g1}ᶜ : Set W)).Reachable (ψ1 ⟨f2, hfne.symm⟩) (ψ1 x) at hp
            rw [show ψ1 ⟨f2, hfne.symm⟩ = ⟨g2, hgne.symm⟩ from Subtype.ext hψ1] at hp
            exact (hsimp_reach g1 hg1_simp _ _).mp hp
          · intro hy; obtain ⟨p⟩ := (hsimp_reach g1 hg1_simp ⟨g2, hgne.symm⟩ (ψ1 x)).mpr hy
            have hp := (p.map ({ toFun := ψ1.symm, map_rel' := fun h => ψ1.symm.map_rel_iff.mpr h } : K'.induce _ →g K.induce _)).reachable
            change (K.induce ({f1}ᶜ : Set V)).Reachable (ψ1.symm ⟨g2, hgne.symm⟩) (ψ1.symm (ψ1 x)) at hp
            have hinv : ψ1.symm ⟨g2, hgne.symm⟩ = ⟨f2, hfne.symm⟩ := by
              apply ψ1.injective; rw [ψ1.apply_symm_apply]; exact Subtype.ext hψ1.symm
            rw [hinv, ψ1.symm_apply_apply] at hp; exact (hsimp_reach f1 hf1_simp _ _).mp hp
        let e1 : K.induce C1 ≃g K'.induce D1 :=
          { toFun := fun x => ⟨(ψ2 ⟨x.1, hC1_nf2 x.1 x.2⟩).1, (hψ2_C1 ⟨x.1, hC1_nf2 x.1 x.2⟩).mp x.2⟩
            invFun := fun y => ⟨(ψ2.symm ⟨y.1, hD1_ng2 y.1 y.2⟩).1, (hψ2_C1 (ψ2.symm ⟨y.1, hD1_ng2 y.1 y.2⟩)).mpr (by simp [y.2])⟩
            left_inv := fun x => Subtype.ext (by change (ψ2.symm (ψ2 ⟨x.1, _⟩)).1 = x.1; rw [ψ2.symm_apply_apply])
            right_inv := fun y => Subtype.ext (by change (ψ2 (ψ2.symm ⟨y.1, _⟩)).1 = y.1; rw [ψ2.apply_symm_apply])
            map_rel_iff' := fun {x y} => ψ2.map_rel_iff (a := ⟨x.1, hC1_nf2 x.1 x.2⟩) (b := ⟨y.1, hC1_nf2 y.1 y.2⟩) }
        let e2 : K.induce C2 ≃g K'.induce D2 :=
          { toFun := fun x => ⟨(ψ1 ⟨x.1, hC2_nf1 x.1 x.2⟩).1, (hψ1_C2 ⟨x.1, hC2_nf1 x.1 x.2⟩).mp x.2⟩
            invFun := fun y => ⟨(ψ1.symm ⟨y.1, hD2_ng1 y.1 y.2⟩).1, (hψ1_C2 (ψ1.symm ⟨y.1, hD2_ng1 y.1 y.2⟩)).mpr (by simp [y.2])⟩
            left_inv := fun x => Subtype.ext (by change (ψ1.symm (ψ1 ⟨x.1, _⟩)).1 = x.1; rw [ψ1.symm_apply_apply])
            right_inv := fun y => Subtype.ext (by change (ψ1 (ψ1.symm ⟨y.1, _⟩)).1 = y.1; rw [ψ1.apply_symm_apply])
            map_rel_iff' := fun {x y} => ψ1.map_rel_iff (a := ⟨x.1, hC2_nf1 x.1 x.2⟩) (b := ⟨y.1, hC2_nf1 y.1 y.2⟩) }
        obtain ⟨φ1'⟩ := iso_cancel_component φa C1 D1
          (fun x hx y ha => hx.trans ha.reachable) (fun x hx y ha => hx.trans ha.reachable)
          (fun x hx y hy => hx.symm.trans hy) (fun x hx y hy => hx.symm.trans hy)
          ⟨f1, SimpleGraph.Reachable.refl f1⟩ ⟨g1, SimpleGraph.Reachable.refl g1⟩ e1
        let C2' : Set (C1ᶜ : Set V) := {x : (C1ᶜ : Set V) | x.1 ∈ C2}
        let D2' : Set (D1ᶜ : Set W) := {y : (D1ᶜ : Set W) | y.1 ∈ D2}
        have hC12_disj : ∀ x ∈ C2, x ∉ C1 := fun x hx2 hx1 => hr12 (hx1.trans hx2.symm)
        have hD12_disj : ∀ y ∈ D2, y ∉ D1 := fun y hy2 hy1 => hr12' (hy1.trans hy2.symm)
        let e2' : (K.induce C1ᶜ).induce C2' ≃g (K'.induce D1ᶜ).induce D2' :=
          { toFun := fun x =>
              have hx2 : x.1.1 ∈ C2 := x.2
              ⟨⟨(e2 ⟨x.1.1, hx2⟩).1, hD12_disj _ (e2 ⟨x.1.1, hx2⟩).2⟩, (e2 ⟨x.1.1, hx2⟩).2⟩
            invFun := fun y =>
              have hy2 : y.1.1 ∈ D2 := y.2
              ⟨⟨(e2.symm ⟨y.1.1, hy2⟩).1, hC12_disj _ (e2.symm ⟨y.1.1, hy2⟩).2⟩, (e2.symm ⟨y.1.1, hy2⟩).2⟩
            left_inv := fun x => Subtype.ext (Subtype.ext (by
              have hx2 : x.1.1 ∈ C2 := x.2
              change (e2.symm (e2 ⟨x.1.1, hx2⟩)).1 = x.1.1; rw [e2.symm_apply_apply]))
            right_inv := fun y => Subtype.ext (Subtype.ext (by
              have hy2 : y.1.1 ∈ D2 := y.2
              change (e2 (e2.symm ⟨y.1.1, hy2⟩)).1 = y.1.1; rw [e2.apply_symm_apply]))
            map_rel_iff' := fun {x y} => e2.map_rel_iff (a := ⟨x.1.1, x.2⟩) (b := ⟨y.1.1, y.2⟩) }
        have hC2'_conn : ∀ x ∈ C2', ∀ y ∈ C2', (K.induce C1ᶜ).Reachable x y := fun x hx y hy => by
          have hx' : K.Reachable f2 x.1 := hx
          have hy' : K.Reachable f2 y.1 := hy
          obtain ⟨p⟩ := hx'.symm.trans hy'
          have hlift : ∀ (a b : V) (q : K.Walk a b) (ha : a ∈ C2), (K.induce C1ᶜ).Reachable ⟨a, hC12_disj a ha⟩ ⟨b, hC12_disj b (ha.trans q.reachable)⟩ := by
            intro a b q; induction q with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons u v _ huv q' ihq => intro hu; exact (SimpleGraph.Adj.reachable (show (K.induce C1ᶜ).Adj ⟨u, hC12_disj u hu⟩ ⟨v, hC12_disj v (hu.trans huv.reachable)⟩ from huv)).trans (ihq (hu.trans huv.reachable))
          exact hlift x.1 y.1 p hx'
        have hD2'_conn : ∀ x ∈ D2', ∀ y ∈ D2', (K'.induce D1ᶜ).Reachable x y := fun x hx y hy => by
          have hx' : K'.Reachable g2 x.1 := hx
          have hy' : K'.Reachable g2 y.1 := hy
          obtain ⟨p⟩ := hx'.symm.trans hy'
          have hlift : ∀ (a b : W) (q : K'.Walk a b) (ha : a ∈ D2), (K'.induce D1ᶜ).Reachable ⟨a, hD12_disj a ha⟩ ⟨b, hD12_disj b (ha.trans q.reachable)⟩ := by
            intro a b q; induction q with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons u v _ huv q' ihq => intro hu; exact (SimpleGraph.Adj.reachable (show (K'.induce D1ᶜ).Adj ⟨u, hD12_disj u hu⟩ ⟨v, hD12_disj v (hu.trans huv.reachable)⟩ from huv)).trans (ihq (hu.trans huv.reachable))
          exact hlift x.1 y.1 p hx'
        obtain ⟨erest⟩ := iso_cancel_component φ1' C2' D2'
          (fun x hx y ha => hx.trans (show K.Adj x.1 y.1 from ha).reachable)
          (fun x hx y ha => hx.trans (show K'.Adj x.1 y.1 from ha).reachable)
          hC2'_conn hD2'_conn
          ⟨⟨f2, hC12_disj f2 (SimpleGraph.Reachable.refl f2)⟩, SimpleGraph.Reachable.refl f2⟩
          ⟨⟨g2, hD12_disj g2 (SimpleGraph.Reachable.refl g2)⟩, SimpleGraph.Reachable.refl g2⟩ e2'
        -- Glue e1, e2, erest!
        let toW : V → W := fun v =>
          if h1 : v ∈ C1 then (e1 ⟨v, h1⟩).1
          else if h2 : v ∈ C2 then (e2 ⟨v, h2⟩).1
          else (erest ⟨⟨v, h1⟩, show (⟨v, h1⟩ : (C1ᶜ : Set V)) ∉ C2' from h2⟩).1.1
        let toV : W → V := fun w =>
          if h1 : w ∈ D1 then (e1.symm ⟨w, h1⟩).1
          else if h2 : w ∈ D2 then (e2.symm ⟨w, h2⟩).1
          else (erest.symm ⟨⟨w, h1⟩, show (⟨w, h1⟩ : (D1ᶜ : Set W)) ∉ D2' from h2⟩).1.1
        refine ⟨{
          toFun := toW, invFun := toV
          left_inv := fun v => by
            dsimp only [toW, toV]
            by_cases h1 : v ∈ C1
            · simp only [dif_pos h1, dif_pos (e1 ⟨v, h1⟩).2]; change (e1.symm (e1 ⟨v, h1⟩)).1 = v; rw [e1.symm_apply_apply]
            · by_cases h2 : v ∈ C2
              · have hnot1 := hD12_disj _ (e2 ⟨v, h2⟩).2
                simp only [dif_neg h1, dif_pos h2, dif_neg hnot1, dif_pos (e2 ⟨v, h2⟩).2]
                change (e2.symm (e2 ⟨v, h2⟩)).1 = v; rw [e2.symm_apply_apply]
              · have hnot2 : (⟨v, h1⟩ : (C1ᶜ : Set V)) ∉ C2' := h2
                have hw1 : (erest ⟨⟨v, h1⟩, hnot2⟩).1.1 ∉ D1 := (erest ⟨⟨v, h1⟩, hnot2⟩).1.2
                have hw2 : (erest ⟨⟨v, h1⟩, hnot2⟩).1.1 ∉ D2 := (erest ⟨⟨v, h1⟩, hnot2⟩).2
                simp only [dif_neg h1, dif_neg h2, dif_neg hw1, dif_neg hw2]
                change (erest.symm (erest ⟨⟨v, h1⟩, hnot2⟩)).1.1 = v; rw [erest.symm_apply_apply]
          right_inv := fun w => by
            dsimp only [toW, toV]
            by_cases h1 : w ∈ D1
            · simp only [dif_pos h1, dif_pos (e1.symm ⟨w, h1⟩).2]; change (e1 (e1.symm ⟨w, h1⟩)).1 = w; rw [e1.apply_symm_apply]
            · by_cases h2 : w ∈ D2
              · have hnot1 := hC12_disj _ (e2.symm ⟨w, h2⟩).2
                simp only [dif_neg h1, dif_pos h2, dif_neg hnot1, dif_pos (e2.symm ⟨w, h2⟩).2]
                change (e2 (e2.symm ⟨w, h2⟩)).1 = w; rw [e2.apply_symm_apply]
              · have hnot2 : (⟨w, h1⟩ : (D1ᶜ : Set W)) ∉ D2' := h2
                have hv1 : (erest.symm ⟨⟨w, h1⟩, hnot2⟩).1.1 ∉ C1 := (erest.symm ⟨⟨w, h1⟩, hnot2⟩).1.2
                have hv2 : (erest.symm ⟨⟨w, h1⟩, hnot2⟩).1.1 ∉ C2 := (erest.symm ⟨⟨w, h1⟩, hnot2⟩).2
                simp only [dif_neg h1, dif_neg h2, dif_neg hv1, dif_neg hv2]
                change (erest (erest.symm ⟨⟨w, h1⟩, hnot2⟩)).1.1 = w; rw [erest.apply_symm_apply]
          map_rel_iff' := fun {x y} => by
            change K'.Adj (toW x) (toW y) ↔ K.Adj x y; dsimp only [toW]
            by_cases hx1 : x ∈ C1
            · rw [dif_pos hx1]
              by_cases hy1 : y ∈ C1
              · rw [dif_pos hy1]; exact e1.map_rel_iff (a := ⟨x, hx1⟩) (b := ⟨y, hy1⟩)
              · rw [dif_neg hy1]
                by_cases hy2 : y ∈ C2
                · rw [dif_pos hy2]
                  exact iff_of_false (fun h => hD12_disj _ (e2 ⟨y, hy2⟩).2 ((e1 ⟨x, hx1⟩).2.trans h.reachable)) (fun h => hy1 (hx1.trans h.reachable))
                · rw [dif_neg hy2]
                  exact iff_of_false (fun h => (erest ⟨⟨y, hy1⟩, show (⟨y, hy1⟩ : (C1ᶜ : Set V)) ∉ C2' from hy2⟩).1.2 ((e1 ⟨x, hx1⟩).2.trans h.reachable)) (fun h => hy1 (hx1.trans h.reachable))
            · rw [dif_neg hx1]
              by_cases hx2 : x ∈ C2
              · rw [dif_pos hx2]
                by_cases hy1 : y ∈ C1
                · rw [dif_pos hy1]
                  exact iff_of_false (fun h => hD12_disj _ (e2 ⟨x, hx2⟩).2 ((e1 ⟨y, hy1⟩).2.trans h.symm.reachable)) (fun h => hx1 (hy1.trans h.symm.reachable))
                · rw [dif_neg hy1]
                  by_cases hy2 : y ∈ C2
                  · rw [dif_pos hy2]; exact e2.map_rel_iff (a := ⟨x, hx2⟩) (b := ⟨y, hy2⟩)
                  · rw [dif_neg hy2]
                    exact iff_of_false (fun h => (erest ⟨⟨y, hy1⟩, show (⟨y, hy1⟩ : (C1ᶜ : Set V)) ∉ C2' from hy2⟩).2 ((e2 ⟨x, hx2⟩).2.trans h.reachable)) (fun h => hy2 (hx2.trans h.reachable))
              · rw [dif_neg hx2]
                by_cases hy1 : y ∈ C1
                · rw [dif_pos hy1]
                  exact iff_of_false (fun h => (erest ⟨⟨x, hx1⟩, show (⟨x, hx1⟩ : (C1ᶜ : Set V)) ∉ C2' from hx2⟩).1.2 ((e1 ⟨y, hy1⟩).2.trans h.symm.reachable)) (fun h => hx1 (hy1.trans h.symm.reachable))
                · rw [dif_neg hy1]
                  by_cases hy2 : y ∈ C2
                  · rw [dif_pos hy2]
                    exact iff_of_false (fun h => (erest ⟨⟨x, hx1⟩, show (⟨x, hx1⟩ : (C1ᶜ : Set V)) ∉ C2' from hx2⟩).2 ((e2 ⟨y, hy2⟩).2.trans h.symm.reachable)) (fun h => hx2 (hy2.trans h.symm.reachable))
                  · rw [dif_neg hy2]
                    exact erest.map_rel_iff (a := ⟨⟨x, hx1⟩, show (⟨x, hx1⟩ : (C1ᶜ : Set V)) ∉ C2' from hx2⟩) (b := ⟨⟨y, hy1⟩, show (⟨y, hy1⟩ : (C1ᶜ : Set V)) ∉ C2' from hy2⟩) },
          by change toW f1 = g1; dsimp only [toW]; rw [dif_pos (show f1 ∈ C1 from SimpleGraph.Reachable.refl f1)]; exact hψ2,
          by change toW f2 = g2; dsimp only [toW]
             rw [dif_neg (hC12_disj f2 (SimpleGraph.Reachable.refl f2)), dif_pos (show f2 ∈ C2 from SimpleGraph.Reachable.refl f2)]; exact hψ1⟩
    -- K is CONNECTED! Hence K' is connected too!
    have hconnK' : K'.Connected :=
      { preconnected := fun a b => by
          obtain ⟨p⟩ := hconnK (φa.symm a) (φa.symm b)
          have hp := (p.map ({ toFun := φa, map_rel' := fun h => φa.map_rel_iff.mpr h } : K →g K')).reachable
          simpa using hp
        nonempty := ⟨g1⟩ }
    -- Define M = V \ {f1, f2} and M' = W \ {g1, g2}!
    let Vm : Set V := {v : V | v ≠ f1 ∧ v ≠ f2}
    let Wm : Set W := {w : W | w ≠ g1 ∧ w ≠ g2}
    let M := K.induce Vm
    let M' := K'.induce Wm
    let S1M : Finset Vm := Finset.univ.filter (fun x : Vm => K.Adj f1 x.1)
    let S2M : Finset Vm := Finset.univ.filter (fun x : Vm => K.Adj f2 x.1)
    let S1M' : Finset Wm := Finset.univ.filter (fun y : Wm => K'.Adj g1 y.1)
    let S2M' : Finset Wm := Finset.univ.filter (fun y : Wm => K'.Adj g2 y.1)
    have hS1ne : S1M.Nonempty := by
      obtain ⟨p⟩ := hconnK f1 f2
      cases p with
      | nil => exact (hfne rfl).elim
      | @cons _ b _ h1 _ =>
        have hb1 : b ≠ f1 := (K.ne_of_adj h1).symm
        have hb2 : b ≠ f2 := fun h => hna_f (h ▸ h1)
        exact ⟨⟨b, hb1, hb2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    have hS2ne : S2M.Nonempty := by
      obtain ⟨p⟩ := hconnK f2 f1
      cases p with
      | nil => exact (hfne rfl).elim
      | @cons _ b _ h2 _ =>
        have hb2 : b ≠ f2 := (K.ne_of_adj h2).symm
        have hb1 : b ≠ f1 := fun h => hna_f (h ▸ h2.symm)
        exact ⟨⟨b, hb1, hb2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    -- Extract γ1 : M ≃g M' (S2M ↔ S2M') from ψ1, and γ2 : M ≃g M' (S1M ↔ S1M') from ψ2!
    let γ1 : M ≃g M' :=
      { toFun := fun x => ⟨(ψ1 ⟨x.1, x.2.1⟩).1, (ψ1 ⟨x.1, x.2.1⟩).2,
          fun h => x.2.2 (congrArg Subtype.val (ψ1.injective (Subtype.ext (h.trans hψ1.symm))))⟩
        invFun := fun y => ⟨(ψ1.symm ⟨y.1, y.2.1⟩).1, (ψ1.symm ⟨y.1, y.2.1⟩).2,
          fun h => y.2.2 (by
            have : ψ1 ⟨f2, hfne.symm⟩ = ⟨y.1, y.2.1⟩ := by rw [← ψ1.apply_symm_apply ⟨y.1, y.2.1⟩]; exact congrArg ψ1 (Subtype.ext h.symm)
            exact (congrArg Subtype.val this).symm.trans hψ1)⟩
        left_inv := fun x => Subtype.ext (by change (ψ1.symm (ψ1 ⟨x.1, x.2.1⟩)).1 = x.1; rw [ψ1.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by change (ψ1 (ψ1.symm ⟨y.1, y.2.1⟩)).1 = y.1; rw [ψ1.apply_symm_apply])
        map_rel_iff' := fun {x y} => ψ1.map_rel_iff (a := ⟨x.1, x.2.1⟩) (b := ⟨y.1, y.2.1⟩) }
    let γ2 : M ≃g M' :=
      { toFun := fun x => ⟨(ψ2 ⟨x.1, x.2.2⟩).1,
          fun h => x.2.1 (congrArg Subtype.val (ψ2.injective (Subtype.ext (h.trans hψ2.symm)))),
          (ψ2 ⟨x.1, x.2.2⟩).2⟩
        invFun := fun y => ⟨(ψ2.symm ⟨y.1, y.2.2⟩).1,
          fun h => y.2.1 (by
            have : ψ2 ⟨f1, hfne⟩ = ⟨y.1, y.2.2⟩ := by rw [← ψ2.apply_symm_apply ⟨y.1, y.2.2⟩]; exact congrArg ψ2 (Subtype.ext h.symm)
            exact (congrArg Subtype.val this).symm.trans hψ2),
          (ψ2.symm ⟨y.1, y.2.2⟩).2⟩
        left_inv := fun x => Subtype.ext (by change (ψ2.symm (ψ2 ⟨x.1, x.2.2⟩)).1 = x.1; rw [ψ2.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by change (ψ2 (ψ2.symm ⟨y.1, y.2.2⟩)).1 = y.1; rw [ψ2.apply_symm_apply])
        map_rel_iff' := fun {x y} => ψ2.map_rel_iff (a := ⟨x.1, x.2.2⟩) (b := ⟨y.1, y.2.2⟩) }
    have hγ1_S2 : ∀ x : Vm, x ∈ S2M ↔ γ1 x ∈ S2M' := fun x => by
      simp only [S2M, S2M', Finset.mem_filter, Finset.mem_univ, true_and]
      have h := (ψ1.map_rel_iff (a := ⟨f2, hfne.symm⟩) (b := ⟨x.1, x.2.1⟩)).symm
      change K.Adj f2 x.1 ↔ K'.Adj (ψ1 ⟨f2, hfne.symm⟩).1 (ψ1 ⟨x.1, x.2.1⟩).1 at h
      rw [hψ1] at h; exact h
    have hγ2_S1 : ∀ x : Vm, x ∈ S1M ↔ γ2 x ∈ S1M' := fun x => by
      simp only [S1M, S1M', Finset.mem_filter, Finset.mem_univ, true_and]
      have h := (ψ2.map_rel_iff (a := ⟨f1, hfne⟩) (b := ⟨x.1, x.2.2⟩)).symm
      change K.Adj f1 x.1 ↔ K'.Adj (ψ2 ⟨f1, hfne⟩).1 (ψ2 ⟨x.1, x.2.2⟩).1 at h
      rw [hψ2] at h; exact h
    -- Helper: extend any τM : M ≃g M' preserving S1M ↔ S1M' and S2M ↔ S2M' to ψ : K ≃g K' (f1 ↦ g1, f2 ↦ g2)!
    have hextend : ∀ (τM : M ≃g M'), (∀ x : Vm, x ∈ S1M ↔ τM x ∈ S1M') → (∀ x : Vm, x ∈ S2M ↔ τM x ∈ S2M') →
        ∃ ψ : K ≃g K', ψ f1 = g1 ∧ ψ f2 = g2 := by
      intro τM h1 h2
      let toW : V → W := fun v =>
        if hv1 : v = f1 then g1 else if hv2 : v = f2 then g2 else (τM ⟨v, hv1, hv2⟩).1
      let toV : W → V := fun w =>
        if hw1 : w = g1 then f1 else if hw2 : w = g2 then f2 else (τM.symm ⟨w, hw1, hw2⟩).1
      refine ⟨{
        toFun := toW, invFun := toV
        left_inv := fun v => by
          dsimp only [toW, toV]
          by_cases hv1 : v = f1
          · simp [hv1]
          · by_cases hv2 : v = f2
            · simp only [dif_neg hv1, dif_pos hv2, dif_neg hgne.symm]; exact hv2.symm
            · have ht := (τM ⟨v, hv1, hv2⟩).2
              simp only [dif_neg hv1, dif_neg hv2, dif_neg ht.1, dif_neg ht.2]
              change (τM.symm (τM ⟨v, hv1, hv2⟩)).1 = v; rw [τM.symm_apply_apply]
        right_inv := fun w => by
          dsimp only [toW, toV]
          by_cases hw1 : w = g1
          · simp [hw1]
          · by_cases hw2 : w = g2
            · simp only [dif_neg hw1, dif_pos hw2, dif_neg hfne.symm]; exact hw2.symm
            · have ht := (τM.symm ⟨w, hw1, hw2⟩).2
              simp only [dif_neg hw1, dif_neg hw2, dif_neg ht.1, dif_neg ht.2]
              change (τM (τM.symm ⟨w, hw1, hw2⟩)).1 = w; rw [τM.apply_symm_apply]
        map_rel_iff' := fun {x y} => by
          change K'.Adj (toW x) (toW y) ↔ K.Adj x y; dsimp only [toW]
          by_cases hx1 : x = f1
          · rw [dif_pos hx1, hx1]
            by_cases hy1 : y = f1; rw [dif_pos hy1, hy1]; simp
            by_cases hy2 : y = f2; rw [dif_neg hy1, dif_pos hy2, hy2]; exact iff_of_false hna_g hna_f
            rw [dif_neg hy1, dif_neg hy2]
            have := (h1 ⟨y, hy1, hy2⟩).symm; simpa only [S1M, S1M', Finset.mem_filter, Finset.mem_univ, true_and] using this
          · rw [dif_neg hx1]
            by_cases hx2 : x = f2
            · rw [dif_pos hx2, hx2]
              by_cases hy1 : y = f1; rw [dif_pos hy1, hy1]; exact iff_of_false (fun h => hna_g h.symm) (fun h => hna_f h.symm)
              by_cases hy2 : y = f2; rw [dif_neg hy1, dif_pos hy2, hy2]; simp
              rw [dif_neg hy1, dif_neg hy2]
              have := (h2 ⟨y, hy1, hy2⟩).symm; simpa only [S2M, S2M', Finset.mem_filter, Finset.mem_univ, true_and] using this
            · rw [dif_neg hx2]
              by_cases hy1 : y = f1
              · rw [dif_pos hy1, hy1]
                have := (h1 ⟨x, hx1, hx2⟩).symm; simp only [S1M, S1M', Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩
              · rw [dif_neg hy1]
                by_cases hy2 : y = f2
                · rw [dif_pos hy2, hy2]
                  have := (h2 ⟨x, hx1, hx2⟩).symm; simp only [S2M, S2M', Finset.mem_filter, Finset.mem_univ, true_and] at this
                  exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩
                · rw [dif_neg hy2]; exact τM.map_rel_iff (a := ⟨x, hx1, hx2⟩) (b := ⟨y, hy1, hy2⟩) },
        by change toW f1 = g1; simp [toW],
        by change toW f2 = g2; simp [toW, hfne.symm]⟩
    -- Define universal vertices of M and M'!
    let UM : Finset Vm := Finset.univ.filter (fun x : Vm => ∀ y : Vm, y ≠ x → M.Adj x y)
    let UM' : Finset Wm := Finset.univ.filter (fun x : Wm => ∀ y : Wm, y ≠ x → M'.Adj x y)
    have hγ1_U : ∀ x : Vm, x ∈ UM ↔ γ1 x ∈ UM' := fun x => by
      simp only [UM, UM', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h y hy; have := h (γ1.symm y) (fun heq => hy (by rw [← heq, γ1.apply_symm_apply]))
        have := (γ1.map_rel_iff (a := x) (b := γ1.symm y)).mpr this; simpa using this
      · intro h y hy; exact (γ1.map_rel_iff (a := x) (b := y)).mp (h (γ1 y) (fun heq => hy (γ1.injective heq)))
    have hγ2_U : ∀ x : Vm, x ∈ UM ↔ γ2 x ∈ UM' := fun x => by
      simp only [UM, UM', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h y hy; have := h (γ2.symm y) (fun heq => hy (by rw [← heq, γ2.apply_symm_apply]))
        have := (γ2.map_rel_iff (a := x) (b := γ2.symm y)).mpr this; simpa using this
      · intro h y hy; exact (γ2.map_rel_iff (a := x) (b := y)).mp (h (γ2 y) (fun heq => hy (γ2.injective heq)))
    -- BRANCH 3: UM = ∅! (M and M' are connected and have NO universal vertex!)
    by_cases hUne : UM.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      have hnoU : ∀ x : Vm, ∃ y : Vm, y ≠ x ∧ ¬ M.Adj x y := fun x => by
        by_contra h; push Not at h
        exact Finset.notMem_empty x (hUne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hnoU' : ∀ y : Wm, ∃ z : Wm, z ≠ y ∧ ¬ M'.Adj y z := fun y => by
        obtain ⟨x, hxne, hxna⟩ := hnoU (γ1.symm y)
        exact ⟨γ1 x, fun h => hxne (by rw [← γ1.symm_apply_apply x, h]), fun h => hxna ((γ1.map_rel_iff (a := γ1.symm y) (b := x)).mp (by simpa using h))⟩
      -- M and M' are connected since f1, f2, g1, g2 are simplicial!
      have hconnM : M.Connected :=
        { preconnected := fun a b => by
            have h1 := (hsimp_reach f1 hf1_simp ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩).mpr (hconnK a.1 b.1)
            -- Now delete f2 (still simplicial in K - f1)!
            have hf2_s : ∀ u v : ({f1}ᶜ : Set V), (K.induce ({f1}ᶜ : Set V)).Adj ⟨f2, hfne.symm⟩ u →
                (K.induce ({f1}ᶜ : Set V)).Adj ⟨f2, hfne.symm⟩ v → u ≠ v → (K.induce ({f1}ᶜ : Set V)).Adj u v :=
              fun u v hu hv huv => hf2_simp u.1 v.1 hu hv (fun h => huv (Subtype.ext h))
            have h2 := (hsimp_reach ⟨f2, hfne.symm⟩ hf2_s ⟨⟨a.1, a.2.1⟩, fun h => a.2.2 (congrArg Subtype.val h)⟩
              ⟨⟨b.1, b.2.1⟩, fun h => b.2.2 (congrArg Subtype.val h)⟩).mpr h1
            obtain ⟨p⟩ := h2
            exact (p.map ({ toFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩, map_rel' := fun h => h } : _ →g M)).reachable
          nonempty := ⟨hS1ne.choose⟩ }
      have hconnM' : M'.Connected :=
        { preconnected := fun a b => by
            obtain ⟨p⟩ := hconnM (γ1.symm a) (γ1.symm b)
            have hp := (p.map ({ toFun := γ1, map_rel' := fun h => γ1.map_rel_iff.mpr h } : M →g M')).reachable
            simpa using hp
          nonempty := ⟨γ1 hS1ne.choose⟩ }
      have hS1_iff : ∀ x : Vm, x ∈ S1M ↔ I.l x.1 ≤ I.r f1 := fun x => by
        simp only [S1M, Finset.mem_filter, Finset.mem_univ, true_and, I.hadj]
        exact ⟨fun h => h.2.2, fun h => ⟨x.2.1.symm, by linarith [I.hlr f1, hf1_ext x.1 x.2.1], h⟩⟩
      have hS2_iff : ∀ x : Vm, x ∈ S2M ↔ I.l f2 ≤ I.r x.1 := fun x => by
        simp only [S2M, Finset.mem_filter, Finset.mem_univ, true_and, I.hadj]
        exact ⟨fun h => h.2.1, fun h => ⟨x.2.2.symm, h, by linarith [I.hlr f2, hf2_ext x.1 x.2.2]⟩⟩
      have hS1'_iff : ∀ y : Wm, y ∈ S1M' ↔ I'.l y.1 ≤ I'.r g1 := fun y => by
        simp only [S1M', Finset.mem_filter, Finset.mem_univ, true_and, I'.hadj]
        exact ⟨fun h => h.2.2, fun h => ⟨y.2.1.symm, by linarith [I'.hlr g1, hg1_ext y.1 y.2.1], h⟩⟩
      have hS2'_iff : ∀ y : Wm, y ∈ S2M' ↔ I'.l g2 ≤ I'.r y.1 := fun y => by
        simp only [S2M', Finset.mem_filter, Finset.mem_univ, true_and, I'.hadj]
        exact ⟨fun h => h.2.1, fun h => ⟨y.2.2.symm, h, by linarith [I'.hlr g2, hg2_ext y.1 y.2.2]⟩⟩
      obtain ⟨τM, hτ1, hτ2⟩ := connected_no_univ_diam_align (I.induce Vm) (I'.induce Wm)
        hconnM hconnM' hnoU hnoU' (I.r f1) (I.l f2) (fun x => ⟨hf1_ext x.1 x.2.1, hf2_ext x.1 x.2.2⟩)
        (I'.r g1) (I'.l g2) (fun y => ⟨hg1_ext y.1 y.2.1, hg2_ext y.1 y.2.2⟩)
        S1M S2M S1M' S2M' hS1_iff hS2_iff hS1'_iff hS2'_iff hS1ne hS2ne γ1 hγ1_S2 γ2 hγ2_S1
      exact hextend τM hτ1 hτ2
    -- BRANCH 2: K is connected AND UM is nonempty!
    let U : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∈ Vm, (⟨v, hv⟩ : Vm) ∈ UM)
    let U' : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∈ Wm, (⟨w, hw⟩ : Wm) ∈ UM')
    let U1 : Finset V := U.filter (fun v => K.Adj f1 v)
    let U2 : Finset V := U.filter (fun v => K.Adj f2 v)
    let U0 : Finset V := U.filter (fun v => ¬ K.Adj f1 v ∧ ¬ K.Adj f2 v)
    let U1' : Finset W := U'.filter (fun w => K'.Adj g1 w)
    let U2' : Finset W := U'.filter (fun w => K'.Adj g2 w)
    let U0' : Finset W := U'.filter (fun w => ¬ K'.Adj g1 w ∧ ¬ K'.Adj g2 w)
    -- Degree characterization of U1 ∪ U2: deg_K(v) = N - 2 ↔ v ∈ U1 ∪ U2!
    let N := Fintype.card V
    have hdeg_N2 : ∀ v : V, K.degree v = N - 2 ↔ v ∈ U1 ∨ v ∈ U2 := by
      intro v
      have hU_mem : ∀ x : V, x ∈ U ↔ x ≠ f1 ∧ x ≠ f2 ∧ ∀ y : V, y ≠ f1 → y ≠ f2 → y ≠ x → K.Adj x y := fun x => by
        simp only [U, UM, Finset.mem_filter, Finset.mem_univ, true_and, Vm, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hall⟩; exact ⟨h1, h2, fun y hy1 hy2 hyx => hall ⟨y, hy1, hy2⟩ (fun h => hyx (congrArg Subtype.val h))⟩
        · rintro ⟨h1, h2, hall⟩; exact ⟨⟨h1, h2⟩, fun y hy => hall y.1 y.2.1 y.2.2 (fun h => hy (Subtype.ext h))⟩
      constructor
      · intro hdv
        -- v has at most 1 non-neighbor in V \ {v}!
        have hmiss_le1 : ((Finset.univ.erase v).filter (fun z => ¬ K.Adj v z)).card ≤ 1 := by
          have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (p := fun z => K.Adj v z)
          have hadj_eq : ((Finset.univ.erase v).filter (fun z => K.Adj v z)).card = K.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨(K.ne_of_adj h).symm, h⟩⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hadj_eq] at hpart
          have hN3 : 3 ≤ N := by
            obtain ⟨x0, _⟩ := hS1ne
            have : ({f1, f2, x0.1} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [x0.2.2.symm]
              · simp [hfne, x0.2.1.symm]
            have := Finset.card_le_univ ({f1, f2, x0.1} : Finset V); omega
          omega
        have hne1 : v ≠ f1 := by
          intro h; subst v; obtain ⟨y0, hy0⟩ := hS2ne
          have hsub : ({f2, y0.1} : Finset V) ⊆ (Finset.univ.erase f1).filter (fun z => ¬ K.Adj f1 z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hfne.symm, Finset.mem_univ _⟩, hna_f⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨y0.2.1, Finset.mem_univ _⟩,
                fun h => hdist3 y0.1 ⟨h, (Finset.mem_filter.mp hy0).2.symm⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair y0.2.2.symm] at hle; omega
        have hne2 : v ≠ f2 := by
          intro h; subst v; obtain ⟨x0, hx0⟩ := hS1ne
          have hsub : ({f1, x0.1} : Finset V) ⊆ (Finset.univ.erase f2).filter (fun z => ¬ K.Adj f2 z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hfne, Finset.mem_univ _⟩, fun h => hna_f h.symm⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨x0.2.2, Finset.mem_univ _⟩,
                fun h => hdist3 x0.1 ⟨(Finset.mem_filter.mp hx0).2, h.symm⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair x0.2.1.symm] at hle; omega
        have hv12 : K.Adj f1 v ∨ K.Adj f2 v := by
          by_contra h; push Not at h
          have hsub : ({f1, f2} : Finset V) ⊆ (Finset.univ.erase v).filter (fun z => ¬ K.Adj v z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩, fun ha => h.1 ha.symm⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩, fun ha => h.2 ha.symm⟩
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair hfne] at hle; omega
        have hvU : v ∈ U := by
          rw [hU_mem]; refine ⟨hne1, hne2, fun y hy1 hy2 hyx => ?_⟩
          by_contra hna
          rcases hv12 with ha1 | ha2
          · have hsub : ({f2, y} : Finset V) ⊆ (Finset.univ.erase v).filter (fun z => ¬ K.Adj v z) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩, fun h => hdist3 v ⟨ha1, h⟩⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩, hna⟩
            have hle := Finset.card_le_card hsub; rw [Finset.card_pair hy2.symm] at hle; omega
          · have hsub : ({f1, y} : Finset V) ⊆ (Finset.univ.erase v).filter (fun z => ¬ K.Adj v z) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩, fun h => hdist3 v ⟨h.symm, ha2.symm⟩⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩, hna⟩
            have hle := Finset.card_le_card hsub; rw [Finset.card_pair hy1.symm] at hle; omega
        rcases hv12 with ha1 | ha2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hvU, ha1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hvU, ha2⟩)
      · rintro (h1 | h2)
        · obtain ⟨hvU, ha1⟩ := Finset.mem_filter.mp h1
          obtain ⟨hne1, hne2, hall⟩ := (hU_mem v).mp hvU
          have heq : K.neighborFinset v = (Finset.univ.erase v).erase f2 := by
            ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro h; exact ⟨fun h' => hdist3 v ⟨ha1, h' ▸ h⟩, (K.ne_of_adj h).symm⟩
            · rintro ⟨hz2, hzv⟩; by_cases hz1 : z = f1; rw [hz1]; exact ha1.symm; exact hall z hz1 hz2 hzv
          rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
        · obtain ⟨hvU, ha2⟩ := Finset.mem_filter.mp h2
          obtain ⟨hne1, hne2, hall⟩ := (hU_mem v).mp hvU
          have heq : K.neighborFinset v = (Finset.univ.erase v).erase f1 := by
            ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro h; exact ⟨fun h' => hdist3 v ⟨(h' ▸ h).symm, ha2.symm⟩, (K.ne_of_adj h).symm⟩
            · rintro ⟨hz1, hzv⟩; by_cases hz2 : z = f2; rw [hz2]; exact ha2.symm; exact hall z hz1 hz2 hzv
          rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    have hdeg_N2' : ∀ w : W, K'.degree w = N - 2 ↔ w ∈ U1' ∨ w ∈ U2' := by
      intro w
      have hU'_mem : ∀ x : W, x ∈ U' ↔ x ≠ g1 ∧ x ≠ g2 ∧ ∀ y : W, y ≠ g1 → y ≠ g2 → y ≠ x → K'.Adj x y := fun x => by
        simp only [U', UM', Finset.mem_filter, Finset.mem_univ, true_and, Wm, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hall⟩; exact ⟨h1, h2, fun y hy1 hy2 hyx => hall ⟨y, hy1, hy2⟩ (fun h => hyx (congrArg Subtype.val h))⟩
        · rintro ⟨h1, h2, hall⟩; exact ⟨⟨h1, h2⟩, fun y hy => hall y.1 y.2.1 y.2.2 (fun h => hy (Subtype.ext h))⟩
      have hS1'ne : S1M'.Nonempty := by obtain ⟨x, hx⟩ := hS1ne; exact ⟨γ2 x, (hγ2_S1 x).mp hx⟩
      have hS2'ne : S2M'.Nonempty := by obtain ⟨x, hx⟩ := hS2ne; exact ⟨γ1 x, (hγ1_S2 x).mp hx⟩
      constructor
      · intro hdw
        have hmiss_le1 : ((Finset.univ.erase w).filter (fun z => ¬ K'.Adj w z)).card ≤ 1 := by
          have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase w) (p := fun z => K'.Adj w z)
          have hadj_eq : ((Finset.univ.erase w).filter (fun z => K'.Adj w z)).card = K'.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨(K'.ne_of_adj h).symm, h⟩⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hadj_eq, ← hcardVW] at hpart
          have hN3 : 3 ≤ N := by
            obtain ⟨x0, _⟩ := hS1ne
            have : ({f1, f2, x0.1} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [x0.2.2.symm]
              · simp [hfne, x0.2.1.symm]
            have := Finset.card_le_univ ({f1, f2, x0.1} : Finset V); omega
          omega
        have hne1 : w ≠ g1 := by
          intro h; subst w; obtain ⟨y0, hy0⟩ := hS2'ne
          have hsub : ({g2, y0.1} : Finset W) ⊆ (Finset.univ.erase g1).filter (fun z => ¬ K'.Adj g1 z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hgne.symm, Finset.mem_univ _⟩, hna_g⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨y0.2.1, Finset.mem_univ _⟩,
                fun h => hdist3' y0.1 ⟨h, (Finset.mem_filter.mp hy0).2.symm⟩⟩
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair y0.2.2.symm] at hle; omega
        have hne2 : w ≠ g2 := by
          intro h; subst w; obtain ⟨x0, hx0⟩ := hS1'ne
          have hsub : ({g1, x0.1} : Finset W) ⊆ (Finset.univ.erase g2).filter (fun z => ¬ K'.Adj g2 z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hgne, Finset.mem_univ _⟩, fun h => hna_g h.symm⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨x0.2.2, Finset.mem_univ _⟩,
                fun h => hdist3' x0.1 ⟨(Finset.mem_filter.mp hx0).2, h.symm⟩⟩
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair x0.2.1.symm] at hle; omega
        have hw12 : K'.Adj g1 w ∨ K'.Adj g2 w := by
          by_contra h; push Not at h
          have hsub : ({g1, g2} : Finset W) ⊆ (Finset.univ.erase w).filter (fun z => ¬ K'.Adj w z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩, fun ha => h.1 ha.symm⟩
            · rw [Finset.mem_singleton.mp hz']
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩, fun ha => h.2 ha.symm⟩
          have hle := Finset.card_le_card hsub; rw [Finset.card_pair hgne] at hle; omega
        have hwU : w ∈ U' := by
          rw [hU'_mem]; refine ⟨hne1, hne2, fun y hy1 hy2 hyx => ?_⟩
          by_contra hna
          rcases hw12 with ha1 | ha2
          · have hsub : ({g2, y} : Finset W) ⊆ (Finset.univ.erase w).filter (fun z => ¬ K'.Adj w z) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩, fun h => hdist3' w ⟨ha1, h⟩⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩, hna⟩
            have hle := Finset.card_le_card hsub; rw [Finset.card_pair hy2.symm] at hle; omega
          · have hsub : ({g1, y} : Finset W) ⊆ (Finset.univ.erase w).filter (fun z => ¬ K'.Adj w z) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩, fun h => hdist3' w ⟨h.symm, ha2.symm⟩⟩
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩, hna⟩
            have hle := Finset.card_le_card hsub; rw [Finset.card_pair hy1.symm] at hle; omega
        rcases hw12 with ha1 | ha2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hwU, ha1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hwU, ha2⟩)
      · rintro (h1 | h2)
        · obtain ⟨hwU, ha1⟩ := Finset.mem_filter.mp h1
          obtain ⟨hne1, hne2, hall⟩ := (hU'_mem w).mp hwU
          have heq : K'.neighborFinset w = (Finset.univ.erase w).erase g2 := by
            ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro h; exact ⟨fun h' => hdist3' w ⟨ha1, h' ▸ h⟩, (K'.ne_of_adj h).symm⟩
            · rintro ⟨hz2, hzw⟩; by_cases hz1 : z = g1; rw [hz1]; exact ha1.symm; exact hall z hz1 hz2 hzw
          rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne2.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, ← hcardVW]; omega
        · obtain ⟨hwU, ha2⟩ := Finset.mem_filter.mp h2
          obtain ⟨hne1, hne2, hall⟩ := (hU'_mem w).mp hwU
          have heq : K'.neighborFinset w = (Finset.univ.erase w).erase g1 := by
            ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · intro h; exact ⟨fun h' => hdist3' w ⟨(h' ▸ h).symm, ha2.symm⟩, (K'.ne_of_adj h).symm⟩
            · rintro ⟨hz1, hzw⟩; by_cases hz2 : z = g2; rw [hz2]; exact ha2.symm; exact hall z hz1 hz2 hzw
          rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne1.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, ← hcardVW]; omega
    -- Helper: peeling a nonempty clique X ⊆ U (and X' ⊆ U') preserved by φa, ψ1', ψ2'!
    have hpeel : ∀ (X : Finset V) (X' : Finset W), X.Nonempty →
        (∀ v ∈ X, v ∈ U) → (∀ w ∈ X', w ∈ U') →
        (∀ v ∈ X, ∀ w ∈ X', (K.Adj f1 v ↔ K'.Adj g1 w) ∧ (K.Adj f2 v ↔ K'.Adj g2 w)) →
        (∀ v : V, v ∈ X ↔ φa v ∈ X') →
        (∃ ψ1' : K.induce ({f1}ᶜ : Set V) ≃g K'.induce ({g1}ᶜ : Set W),
          (ψ1' ⟨f2, hfne.symm⟩).1 = g2 ∧ ∀ x : ({f1}ᶜ : Set V), x.1 ∈ X ↔ (ψ1' x).1 ∈ X') →
        (∃ ψ2' : K.induce ({f2}ᶜ : Set V) ≃g K'.induce ({g2}ᶜ : Set W),
          (ψ2' ⟨f1, hfne⟩).1 = g1 ∧ ∀ x : ({f2}ᶜ : Set V), x.1 ∈ X ↔ (ψ2' x).1 ∈ X') →
        ∃ ψ : K ≃g K', ψ f1 = g1 ∧ ψ f2 = g2 := by
      intro X X' hXne hXU hX'U' hXadj hφX ⟨ψ1', hψ1'f2, hψ1'X⟩ ⟨ψ2', hψ2'f1, hψ2'X⟩
      have hf1_notX : f1 ∉ X := fun h => ((Finset.mem_filter.mp (hXU f1 h)).2.1).1 rfl
      have hf2_notX : f2 ∉ X := fun h => ((Finset.mem_filter.mp (hXU f2 h)).2.1).2 rfl
      have hg1_notX : g1 ∉ X' := fun h => ((Finset.mem_filter.mp (hX'U' g1 h)).2.1).1 rfl
      have hg2_notX : g2 ∉ X' := fun h => ((Finset.mem_filter.mp (hX'U' g2 h)).2.1).2 rfl
      have hcard_lt : Fintype.card ((X : Set V)ᶜ : Set V) ≤ m := by
        obtain ⟨x0, hx0⟩ := hXne
        have hsub : (Finset.univ \ X) ⊆ Finset.univ.erase x0 := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hx0), Finset.mem_univ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ] at hle
        have hc : Fintype.card ((X : Set V)ᶜ : Set V) = (Finset.univ \ X).card := by
          rw [Fintype.card_subtype]; congr 1; ext v; simp
        rw [hc]; omega
      let f1r : ((X : Set V)ᶜ : Set V) := ⟨f1, hf1_notX⟩
      let f2r : ((X : Set V)ᶜ : Set V) := ⟨f2, hf2_notX⟩
      let g1r : ((X' : Set W)ᶜ : Set W) := ⟨g1, hg1_notX⟩
      let g2r : ((X' : Set W)ᶜ : Set W) := ⟨g2, hg2_notX⟩
      let φr : K.induce (X : Set V)ᶜ ≃g K'.induce (X' : Set W)ᶜ :=
        { toFun := fun v => ⟨φa v.1, fun h => v.2 ((hφX v.1).mpr h)⟩
          invFun := fun w => ⟨φa.symm w.1, fun h => w.2 (by simpa using (hφX (φa.symm w.1)).mp h)⟩
          left_inv := fun v => Subtype.ext (φa.symm_apply_apply v.1)
          right_inv := fun w => Subtype.ext (φa.apply_symm_apply w.1)
          map_rel_iff' := fun {a b} => φa.map_rel_iff (a := a.1) (b := b.1) }
      let ψ1r : (K.induce (X : Set V)ᶜ).induce ({f1r}ᶜ : Set ((X : Set V)ᶜ : Set V)) ≃g
          (K'.induce (X' : Set W)ᶜ).induce ({g1r}ᶜ : Set ((X' : Set W)ᶜ : Set W)) :=
        { toFun := fun v =>
            have hv1 : v.1.1 ≠ f1 := fun h => v.2 (Subtype.ext h)
            ⟨⟨(ψ1' ⟨v.1.1, hv1⟩).1, fun h => v.1.2 ((hψ1'X ⟨v.1.1, hv1⟩).mpr h)⟩, fun h => (ψ1' ⟨v.1.1, hv1⟩).2 (congrArg Subtype.val h)⟩
          invFun := fun w =>
            have hw1 : w.1.1 ≠ g1 := fun h => w.2 (Subtype.ext h)
            ⟨⟨(ψ1'.symm ⟨w.1.1, hw1⟩).1, fun h => w.1.2 (by simpa using (hψ1'X (ψ1'.symm ⟨w.1.1, hw1⟩)).mp h)⟩,
              fun h => (ψ1'.symm ⟨w.1.1, hw1⟩).2 (congrArg Subtype.val h)⟩
          left_inv := fun v => Subtype.ext (Subtype.ext (by change (ψ1'.symm (ψ1' ⟨v.1.1, _⟩)).1 = v.1.1; rw [ψ1'.symm_apply_apply]))
          right_inv := fun w => Subtype.ext (Subtype.ext (by change (ψ1' (ψ1'.symm ⟨w.1.1, _⟩)).1 = w.1.1; rw [ψ1'.apply_symm_apply]))
          map_rel_iff' := fun {a b} => ψ1'.map_rel_iff (a := ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩) (b := ⟨b.1.1, fun h => b.2 (Subtype.ext h)⟩) }
      let ψ2r : (K.induce (X : Set V)ᶜ).induce ({f2r}ᶜ : Set ((X : Set V)ᶜ : Set V)) ≃g
          (K'.induce (X' : Set W)ᶜ).induce ({g2r}ᶜ : Set ((X' : Set W)ᶜ : Set W)) :=
        { toFun := fun v =>
            have hv2 : v.1.1 ≠ f2 := fun h => v.2 (Subtype.ext h)
            ⟨⟨(ψ2' ⟨v.1.1, hv2⟩).1, fun h => v.1.2 ((hψ2'X ⟨v.1.1, hv2⟩).mpr h)⟩, fun h => (ψ2' ⟨v.1.1, hv2⟩).2 (congrArg Subtype.val h)⟩
          invFun := fun w =>
            have hw2 : w.1.1 ≠ g2 := fun h => w.2 (Subtype.ext h)
            ⟨⟨(ψ2'.symm ⟨w.1.1, hw2⟩).1, fun h => w.1.2 (by simpa using (hψ2'X (ψ2'.symm ⟨w.1.1, hw2⟩)).mp h)⟩,
              fun h => (ψ2'.symm ⟨w.1.1, hw2⟩).2 (congrArg Subtype.val h)⟩
          left_inv := fun v => Subtype.ext (Subtype.ext (by change (ψ2'.symm (ψ2' ⟨v.1.1, _⟩)).1 = v.1.1; rw [ψ2'.symm_apply_apply]))
          right_inv := fun w => Subtype.ext (Subtype.ext (by change (ψ2' (ψ2'.symm ⟨w.1.1, _⟩)).1 = w.1.1; rw [ψ2'.apply_symm_apply]))
          map_rel_iff' := fun {a b} => ψ2'.map_rel_iff (a := ⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩) (b := ⟨b.1.1, fun h => b.2 (Subtype.ext h)⟩) }
      obtain ⟨τr, hτr1, hτr2⟩ := ih hcard_lt (I.induce (X : Set V)ᶜ) (I'.induce (X' : Set W)ᶜ)
        f1r f2r g1r g2r hf_lt (fun v hv => hf1_ext v.1 (fun h => hv (Subtype.ext h)))
        (fun v hv => hf2_ext v.1 (fun h => hv (Subtype.ext h))) (fun u => hdist3 u.1)
        hg_lt (fun w hw => hg1_ext w.1 (fun h => hw (Subtype.ext h)))
        (fun w hw => hg2_ext w.1 (fun h => hw (Subtype.ext h))) (fun u => hdist3' u.1)
        φr ψ1r (Subtype.ext hψ1'f2) ψ2r (Subtype.ext hψ2'f1)
      -- Glue τr on Xᶜ with φa|_X on X!
      let toW : V → W := fun v => if h : v ∈ X then φa v else (τr ⟨v, h⟩).1
      let toV : W → V := fun w => if h : w ∈ X' then φa.symm w else (τr.symm ⟨w, h⟩).1
      refine ⟨{
        toFun := toW, invFun := toV
        left_inv := fun v => by
          dsimp only [toW, toV]
          by_cases h : v ∈ X
          · simp only [dif_pos h, dif_pos ((hφX v).mp h), φa.symm_apply_apply]
          · have h2 : (τr ⟨v, h⟩).1 ∉ X' := (τr ⟨v, h⟩).2
            simp only [dif_neg h, dif_neg h2]; change (τr.symm (τr ⟨v, h⟩)).1 = v; rw [τr.symm_apply_apply]
        right_inv := fun w => by
          dsimp only [toW, toV]
          by_cases h : w ∈ X'
          · simp only [dif_pos h, dif_pos ((hφX (φa.symm w)).mpr (by simpa using h)), φa.apply_symm_apply]
          · have h2 : (τr.symm ⟨w, h⟩).1 ∉ X := (τr.symm ⟨w, h⟩).2
            simp only [dif_neg h, dif_neg h2]; change (τr (τr.symm ⟨w, h⟩)).1 = w; rw [τr.apply_symm_apply]
        map_rel_iff' := fun {x y} => by
          change K'.Adj (toW x) (toW y) ↔ K.Adj x y; dsimp only [toW]
          by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
          · simp only [dif_pos hx, dif_pos hy]; exact φa.map_rel_iff (a := x) (b := y)
          · simp only [dif_pos hx, dif_neg hy]
            have hx' : φa x ∈ X' := (hφX x).mp hx
            have hxu := (Finset.mem_filter.mp (hXU x hx)).2
            have hxu' := (Finset.mem_filter.mp (hX'U' (φa x) hx')).2
            by_cases hy1 : y = f1
            · subst y
              have hty : (τr ⟨f1, hy⟩).1 = g1 := congrArg Subtype.val hτr1
              rw [hty]; exact ⟨fun h => ((hXadj x hx (φa x) hx').1.mpr h.symm).symm, fun h => ((hXadj x hx (φa x) hx').1.mp h.symm).symm⟩
            · by_cases hy2 : y = f2
              · subst y
                have hty : (τr ⟨f2, hy⟩).1 = g2 := congrArg Subtype.val hτr2
                rw [hty]; exact ⟨fun h => ((hXadj x hx (φa x) hx').2.mpr h.symm).symm, fun h => ((hXadj x hx (φa x) hx').2.mp h.symm).symm⟩
              · have hty1 : (τr ⟨y, hy⟩).1 ≠ g1 := fun h => hy1 (congrArg (fun z : ((X : Set V)ᶜ : Set V) => z.1) (τr.injective ((Subtype.ext h).trans hτr1.symm)))
                have hty2 : (τr ⟨y, hy⟩).1 ≠ g2 := fun h => hy2 (congrArg (fun z : ((X : Set V)ᶜ : Set V) => z.1) (τr.injective ((Subtype.ext h).trans hτr2.symm)))
                have hneL : φa x ≠ (τr ⟨y, hy⟩).1 := fun h => (τr ⟨y, hy⟩).2 (h ▸ hx')
                have hneR : x ≠ y := fun h => hy (h ▸ hx)
                exact iff_of_true ((Finset.mem_filter.mp hxu'.2).2 ⟨(τr ⟨y, hy⟩).1, hty1, hty2⟩ (fun h => hneL (congrArg Subtype.val h).symm))
                  ((Finset.mem_filter.mp hxu.2).2 ⟨y, hy1, hy2⟩ (fun h => hneR (congrArg Subtype.val h).symm))
          · simp only [dif_neg hx, dif_pos hy]
            have hy' : φa y ∈ X' := (hφX y).mp hy
            have hyu := (Finset.mem_filter.mp (hXU y hy)).2
            have hyu' := (Finset.mem_filter.mp (hX'U' (φa y) hy')).2
            by_cases hx1 : x = f1
            · subst x
              have htx : (τr ⟨f1, hx⟩).1 = g1 := congrArg Subtype.val hτr1
              rw [htx]; exact (hXadj y hy (φa y) hy').1.symm
            · by_cases hx2 : x = f2
              · subst x
                have htx : (τr ⟨f2, hx⟩).1 = g2 := congrArg Subtype.val hτr2
                rw [htx]; exact (hXadj y hy (φa y) hy').2.symm
              · have htx1 : (τr ⟨x, hx⟩).1 ≠ g1 := fun h => hx1 (congrArg (fun z : ((X : Set V)ᶜ : Set V) => z.1) (τr.injective ((Subtype.ext h).trans hτr1.symm)))
                have htx2 : (τr ⟨x, hx⟩).1 ≠ g2 := fun h => hx2 (congrArg (fun z : ((X : Set V)ᶜ : Set V) => z.1) (τr.injective ((Subtype.ext h).trans hτr2.symm)))
                have hneL : φa y ≠ (τr ⟨x, hx⟩).1 := fun h => (τr ⟨x, hx⟩).2 (h ▸ hy')
                have hneR : y ≠ x := fun h => hx (h ▸ hy)
                exact iff_of_true (((Finset.mem_filter.mp hyu'.2).2 ⟨(τr ⟨x, hx⟩).1, htx1, htx2⟩ (fun h => hneL (congrArg Subtype.val h).symm)).symm)
                  (((Finset.mem_filter.mp hyu.2).2 ⟨x, hx1, hx2⟩ (fun h => hneR (congrArg Subtype.val h).symm)).symm)
          · simp only [dif_neg hx, dif_neg hy]; exact τr.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) },
        by change toW f1 = g1; dsimp only [toW]; rw [dif_neg hf1_notX]; exact congrArg Subtype.val hτr1,
        by change toW f2 = g2; dsimp only [toW]; rw [dif_neg hf2_notX]; exact congrArg Subtype.val hτr2⟩
    -- Now split Branch 2 into 2a (U1 ≠ ∅ ∧ U2 ≠ ∅), 2b (U1 ≠ ∅ ∧ U2 = ∅), 2c (U1 = ∅ ∧ U2 ≠ ∅), 2d (U1 = ∅ ∧ U2 = ∅ ∧ U0 ≠ ∅)!
    have hU1_iff : ∀ x : Vm, x.1 ∈ U1 ↔ (γ2 x).1 ∈ U1' := fun x => by
      simp only [U1, U1', U, U', Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (∃ hv : x.1 ∈ Vm, (⟨x.1, hv⟩ : Vm) ∈ UM) ↔ x ∈ UM := ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
      have h2 : (∃ hw : (γ2 x).1 ∈ Wm, (⟨(γ2 x).1, hw⟩ : Wm) ∈ UM') ↔ γ2 x ∈ UM' := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(γ2 x).2, h⟩⟩
      rw [h1, h2, hγ2_U x]
      have h3 := hγ2_S1 x; simp only [S1M, S1M', Finset.mem_filter, Finset.mem_univ, true_and] at h3
      rw [h3]
    have hU2_iff : ∀ x : Vm, x.1 ∈ U2 ↔ (γ1 x).1 ∈ U2' := fun x => by
      simp only [U2, U2', U, U', Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (∃ hv : x.1 ∈ Vm, (⟨x.1, hv⟩ : Vm) ∈ UM) ↔ x ∈ UM := ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
      have h2 : (∃ hw : (γ1 x).1 ∈ Wm, (⟨(γ1 x).1, hw⟩ : Wm) ∈ UM') ↔ γ1 x ∈ UM' := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(γ1 x).2, h⟩⟩
      rw [h1, h2, hγ1_U x]
      have h3 := hγ1_S2 x; simp only [S2M, S2M', Finset.mem_filter, Finset.mem_univ, true_and] at h3
      rw [h3]
    by_cases hU1ne : U1.Nonempty
    · by_cases hU2ne : U2.Nonempty
      · -- SUBBRANCH 2a: U1 ≠ ∅ ∧ U2 ≠ ∅!
        obtain ⟨u1, hu1⟩ := hU1ne
        obtain ⟨u2, hu2⟩ := hU2ne
        -- Unique non-neighbor of u1 is f2; unique non-neighbor of u2 is f1!
        -- φa preserves deg = N - 2, so φa u1 ∈ U1' ∪ U2' and φa u2 ∈ U1' ∪ U2'!
        have hφu1 : φa u1 ∈ U1' ∨ φa u1 ∈ U2' :=
          (hdeg_N2' (φa u1)).mp ((φa.degree_eq u1).trans ((hdeg_N2 u1).mpr (Or.inl hu1)))
        have hφu2 : φa u2 ∈ U1' ∨ φa u2 ∈ U2' :=
          (hdeg_N2' (φa u2)).mp ((φa.degree_eq u2).trans ((hdeg_N2 u2).mpr (Or.inr hu2)))
        have hu1_na : ¬ K.Adj u1 f2 := fun h => hdist3 u1 ⟨(Finset.mem_filter.mp hu1).2, h⟩
        have hu2_na : ¬ K.Adj u2 f1 := fun h => hdist3 u2 ⟨h.symm, (Finset.mem_filter.mp hu2).2.symm⟩
        have huniq_na' : ∀ w ∈ U1', ∀ z : W, z ≠ w → ¬ K'.Adj w z → z = g2 := by
          intro w hw z hzw hna; by_contra hzg2
          have hwU := (Finset.mem_filter.mp hw).1; have hwa1 := (Finset.mem_filter.mp hw).2
          by_cases hzg1 : z = g1; exact hna (hzg1 ▸ hwa1.symm)
          obtain ⟨_, hwM, hwUM⟩ := Finset.mem_filter.mp hwU
          exact hna ((Finset.mem_filter.mp hwUM).2 ⟨z, hzg1, hzg2⟩ (fun h => hzw (congrArg Subtype.val h)))
        have huniq_na2' : ∀ w ∈ U2', ∀ z : W, z ≠ w → ¬ K'.Adj w z → z = g1 := by
          intro w hw z hzw hna; by_contra hzg1
          have hwU := (Finset.mem_filter.mp hw).1; have hwa2 := (Finset.mem_filter.mp hw).2
          by_cases hzg2 : z = g2; exact hna (hzg2 ▸ hwa2.symm)
          obtain ⟨_, hwM, hwUM⟩ := Finset.mem_filter.mp hwU
          exact hna ((Finset.mem_filter.mp hwUM).2 ⟨z, hzg1, hzg2⟩ (fun h => hzw (congrArg Subtype.val h)))
        have hφf2 : φa f2 = g1 ∨ φa f2 = g2 := by
          have hne : φa f2 ≠ φa u1 := fun h => ((Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2.1).2 (φa.injective h).symm
          have hna : ¬ K'.Adj (φa u1) (φa f2) := fun h => hu1_na (φa.map_rel_iff.mp h)
          rcases hφu1 with h1 | h2
          · exact Or.inr (huniq_na' _ h1 _ hne hna)
          · exact Or.inl (huniq_na2' _ h2 _ hne hna)
        have hφf1 : φa f1 = g1 ∨ φa f1 = g2 := by
          have hne : φa f1 ≠ φa u2 := fun h => ((Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2.1).1 (φa.injective h).symm
          have hna : ¬ K'.Adj (φa u2) (φa f1) := fun h => hu2_na (φa.map_rel_iff.mp h)
          rcases hφu2 with h1 | h2
          · exact Or.inr (huniq_na' _ h1 _ hne hna)
          · exact Or.inl (huniq_na2' _ h2 _ hne hna)
        rcases hφf1 with h11 | h12
        · have h22 : φa f2 = g2 := hφf2.resolve_left (fun h => hfne (φa.injective (h11.trans h.symm)))
          exact ⟨φa, h11, h22⟩
        · have h21 : φa f2 = g1 := hφf2.resolve_right (fun h => hfne (φa.injective (h12.trans h.symm)))
          -- Orientation-reversing φa: build γ_sw : M ≃g M mapping S2M ↔ S1M via γ1 followed by φa⁻¹!
          let φm : M ≃g M' :=
            { toFun := fun x => ⟨φa x.1, fun h => x.2.2 (φa.injective (h.trans h21.symm)),
                fun h => x.2.1 (φa.injective (h.trans h12.symm))⟩
              invFun := fun y => ⟨φa.symm y.1, fun h => y.2.2 (by rw [← φa.apply_symm_apply y.1, h, h12]),
                fun h => y.2.1 (by rw [← φa.apply_symm_apply y.1, h, h21])⟩
              left_inv := fun x => Subtype.ext (φa.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (φa.apply_symm_apply y.1)
              map_rel_iff' := fun {a b} => φa.map_rel_iff (a := a.1) (b := b.1) }
          let γsw : M ≃g M := γ1.trans φm.symm
          have hγsw : ∀ x : Vm, x ∈ S2M ↔ γsw x ∈ S1M := fun x => by
            rw [hγ1_S2 x]
            simp only [S1M, S2M', Finset.mem_filter, Finset.mem_univ, true_and]
            change K'.Adj g2 (γ1 x).1 ↔ K.Adj f1 (φa.symm (γ1 x).1)
            have := φa.symm.map_rel_iff (a := g2) (b := (γ1 x).1)
            have hinv : φa.symm g2 = f1 := by apply φa.injective; rw [φa.apply_symm_apply, h12]
            rw [hinv] at this; exact this.symm
          have hS1_iff : ∀ x : Vm, x ∈ S1M ↔ I.l x.1 ≤ I.r f1 := fun x => by
            simp only [S1M, Finset.mem_filter, Finset.mem_univ, true_and, I.hadj]
            exact ⟨fun h => h.2.2, fun h => ⟨x.2.1.symm, by linarith [I.hlr f1, hf1_ext x.1 x.2.1], h⟩⟩
          have hS2_iff : ∀ x : Vm, x ∈ S2M ↔ I.l f2 ≤ I.r x.1 := fun x => by
            simp only [S2M, Finset.mem_filter, Finset.mem_univ, true_and, I.hadj]
            exact ⟨fun h => h.2.1, fun h => ⟨x.2.2.symm, h, by linarith [I.hlr f2, hf2_ext x.1 x.2.2]⟩⟩
          have hdisj12 : Disjoint S1M S2M := Finset.disjoint_left.mpr (fun x h1 h2 =>
            hdist3 x.1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.symm⟩)
          obtain ⟨τsw, hτ1, hτ2⟩ := extreme_swap_of_aut (Fintype.card Vm) le_rfl (I.induce Vm)
            (I.r f1) (I.l f2) hf_lt (fun x => ⟨hf1_ext x.1 x.2.1, hf2_ext x.1 x.2.2⟩)
            S1M S2M hS1_iff hS2_iff hdisj12 γsw hγsw
          -- Now τM := τsw.trans φm : M ≃g M' maps S1M ↔ S1M' AND S2M ↔ S2M'!
          refine hextend (τsw.trans φm) (fun x => ?_) (fun x => ?_)
          · rw [hτ2 x]; simp only [S2M, S1M', Finset.mem_filter, Finset.mem_univ, true_and]
            change K.Adj f2 (τsw x).1 ↔ K'.Adj g1 (φa (τsw x).1)
            have := (φa.map_rel_iff (a := f2) (b := (τsw x).1)).symm; rwa [h21] at this
          · rw [hτ1 x]; simp only [S1M, S2M', Finset.mem_filter, Finset.mem_univ, true_and]
            change K.Adj f1 (τsw x).1 ↔ K'.Adj g2 (φa (τsw x).1)
            have := (φa.map_rel_iff (a := f1) (b := (τsw x).1)).symm; rwa [h12] at this
      · -- SUBBRANCH 2b: U1 ≠ ∅ ∧ U2 = ∅!
        rw [Finset.not_nonempty_iff_eq_empty] at hU2ne
        have hU2'e : U2' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          have hwM : w ∈ Wm := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
          have := (hU2_iff (γ1.symm ⟨w, hwM⟩)).mpr (by simpa using hw)
          rw [hU2ne] at this; exact Finset.notMem_empty _ this
        have hφU1 : ∀ v : V, v ∈ U1 ↔ φa v ∈ U1' := fun v => by
          have h1 := hdeg_N2 v; have h2 := hdeg_N2' (φa v)
          simp only [hU2ne, hU2'e, Finset.notMem_empty, or_false] at h1 h2
          rw [← h1, ← h2, φa.degree_eq v]
        -- ψ2 preserves U1 ↔ U1' directly!
        have hψ2U1 : ∀ x : ({f2}ᶜ : Set V), x.1 ∈ U1 ↔ (ψ2 x).1 ∈ U1' := fun x => by
          by_cases hx1 : x.1 = f1
          · have h1 : (ψ2 x).1 = g1 := by rw [show x = ⟨f1, hfne⟩ from Subtype.ext hx1]; exact hψ2
            rw [hx1, h1]
            exact iff_of_false (fun h => ((Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1).1 rfl)
              (fun h => ((Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1).1 rfl)
          · exact hU1_iff ⟨x.1, hx1, x.2⟩
        -- Adjust ψ1 by a permutation of the true-twin clique U' in K' - g1 so ψ1' preserves U1 ↔ U1'!
        have hcardU1 : U1.card = U1'.card := by
          refine Finset.card_bij (fun v _ => φa v) (fun v hv => (hφU1 v).mp hv) (fun _ _ _ _ h => φa.injective h)
            (fun w hw => ⟨φa.symm w, (hφU1 (φa.symm w)).mpr (by simpa using hw), φa.apply_symm_apply w⟩)
        let A1 : Finset ({g1}ᶜ : Set W) := Finset.univ.filter (fun y => (ψ1.symm y).1 ∈ U1)
        let B1 : Finset ({g1}ᶜ : Set W) := Finset.univ.filter (fun y => y.1 ∈ U1')
        let UU' : Finset ({g1}ᶜ : Set W) := Finset.univ.filter (fun y => y.1 ∈ U')
        have hA1_sub : A1 ⊆ UU' := by
          intro y hy; have h1 := (Finset.mem_filter.mp hy).2
          have hxU := (Finset.mem_filter.mp h1).1
          obtain ⟨_, hxM, hxUM⟩ := Finset.mem_filter.mp hxU
          have hyM : y.1 ∈ Wm := by
            have := (γ1 ⟨(ψ1.symm y).1, hxM⟩).2
            have heq : (γ1 ⟨(ψ1.symm y).1, hxM⟩).1 = y.1 := by change (ψ1 (ψ1.symm y)).1 = y.1; rw [ψ1.apply_symm_apply]
            rwa [heq] at this
          have hyUM := (hγ1_U ⟨(ψ1.symm y).1, hxM⟩).mp hxUM
          have heq : γ1 ⟨(ψ1.symm y).1, hxM⟩ = ⟨y.1, hyM⟩ := Subtype.ext (by change (ψ1 (ψ1.symm y)).1 = y.1; rw [ψ1.apply_symm_apply])
          rw [heq] at hyUM
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyM, hyUM⟩⟩
        have hB1_sub : B1 ⊆ UU' := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).1⟩
        have hA1_card : A1.card = B1.card := by
          have hcA : A1.card = U1.card := by
            refine Finset.card_bij (fun y _ => (ψ1.symm y).1) (fun y hy => (Finset.mem_filter.mp hy).2)
              (fun _ _ _ _ h => ψ1.symm.injective (Subtype.ext h)) ?_
            intro v hv
            have hv1 : v ≠ f1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1).1
            exact ⟨ψ1 ⟨v, hv1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ψ1.symm_apply_apply]; exact hv⟩, by rw [ψ1.symm_apply_apply]⟩
          have hcB : B1.card = U1'.card := by
            refine Finset.card_bij (fun y _ => y.1) (fun y hy => (Finset.mem_filter.mp hy).2)
              (fun _ _ _ _ h => Subtype.ext h) ?_
            intro w hw
            have hw1 : w ≠ g1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1).1
            exact ⟨⟨w, hw1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
          omega
        -- Bijections A1 \ B1 ≃ B1 \ A1!
        have hdiff_card : (A1 \ B1).card = (B1 \ A1).card := by
          have h1 := Finset.card_sdiff_add_card_inter A1 B1
          have h2 := Finset.card_sdiff_add_card_inter B1 A1
          rw [Finset.inter_comm] at h2; omega
        obtain ⟨eAB⟩ := Fintype.card_eq.mp (by simp only [Fintype.card_coe]; exact hdiff_card : Fintype.card {y // y ∈ A1 \ B1} = Fintype.card {y // y ∈ B1 \ A1})
        let fsw : ({g1}ᶜ : Set W) → ({g1}ᶜ : Set W) := fun y =>
          if h1 : y ∈ A1 \ B1 then (eAB ⟨y, h1⟩).1
          else if h2 : y ∈ B1 \ A1 then (eAB.symm ⟨y, h2⟩).1
          else y
        have hfsw_inv : Function.Involutive fsw := fun y => by
          dsimp only [fsw]
          by_cases h1 : y ∈ A1 \ B1
          · have hnot : (eAB ⟨y, h1⟩).1 ∉ A1 \ B1 := fun h => (Finset.mem_sdiff.mp (eAB ⟨y, h1⟩).2).2 (Finset.mem_sdiff.mp h).1
            simp only [dif_pos h1, dif_neg hnot, dif_pos (eAB ⟨y, h1⟩).2]; exact congrArg Subtype.val (eAB.symm_apply_apply ⟨y, h1⟩)
          · by_cases h2 : y ∈ B1 \ A1
            · simp only [dif_neg h1, dif_pos h2, dif_pos (eAB.symm ⟨y, h2⟩).2]; exact congrArg Subtype.val (eAB.apply_symm_apply ⟨y, h2⟩)
            · simp only [dif_neg h1, dif_neg h2]
        have hfsw_UU' : ∀ y : ({g1}ᶜ : Set W), y ∉ UU' → fsw y = y := fun y hy => by
          dsimp only [fsw]
          rw [dif_neg (fun h => hy (hA1_sub (Finset.mem_sdiff.mp h).1)), dif_neg (fun h => hy (hB1_sub (Finset.mem_sdiff.mp h).1))]
        have hfsw_inUU' : ∀ y ∈ UU', fsw y ∈ UU' := fun y hy => by
          dsimp only [fsw]
          by_cases h1 : y ∈ A1 \ B1; rw [dif_pos h1]; exact hB1_sub (Finset.mem_sdiff.mp (eAB ⟨y, h1⟩).2).1
          by_cases h2 : y ∈ B1 \ A1; rw [dif_neg h1, dif_pos h2]; exact hA1_sub (Finset.mem_sdiff.mp (eAB.symm ⟨y, h2⟩).2).1
          rw [dif_neg h1, dif_neg h2]; exact hy
        -- Every vertex in UU' is adjacent in K' - g1 to every vertex ≠ g2, and non-adj to g2!
        have hUU'_adj : ∀ u ∈ UU', ∀ z : ({g1}ᶜ : Set W), z ≠ u → (K'.Adj u.1 z.1 ↔ z.1 ≠ g2) := fun u hu z hzu => by
          have huU := (Finset.mem_filter.mp hu).2
          obtain ⟨_, huM, huUM⟩ := Finset.mem_filter.mp huU
          constructor
          · intro ha hz2; subst hz2
            exact Finset.notMem_empty u.1 (hU2'e ▸ Finset.mem_filter.mpr ⟨huU, ha.symm⟩)
          · intro hz2; exact (Finset.mem_filter.mp huUM).2 ⟨z.1, z.2, hz2⟩ (fun h => hzu (Subtype.ext (congrArg (Subtype.val : Wm → W) h)))
        let swIso : K'.induce ({g1}ᶜ : Set W) ≃g K'.induce ({g1}ᶜ : Set W) :=
          { toEquiv := hfsw_inv.toPerm
            map_rel_iff' := fun {a b} => by
              change K'.Adj (fsw a).1 (fsw b).1 ↔ K'.Adj a.1 b.1
              by_cases ha : a ∈ UU' <;> by_cases hb : b ∈ UU'
              · have h1 := hfsw_inUU' a ha; have h2 := hfsw_inUU' b hb
                by_cases hab : a = b
                · subst hab; simp
                · have hne : fsw a ≠ fsw b := fun h => hab (hfsw_inv.injective h)
                  have hb2 : b.1 ≠ g2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2.1).2
                  have hfb2 : (fsw b).1 ≠ g2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.1).2
                  exact iff_of_true ((hUU'_adj _ h1 _ hne.symm).mpr hfb2) ((hUU'_adj _ ha _ (Ne.symm hab)).mpr hb2)
              · rw [hfsw_UU' b hb]
                have h1 := hfsw_inUU' a ha
                have hne1 : b ≠ fsw a := fun h => hb (h ▸ h1)
                have hne2 : b ≠ a := fun h => hb (h ▸ ha)
                rw [hUU'_adj _ h1 _ hne1, hUU'_adj _ ha _ hne2]
              · rw [hfsw_UU' a ha]
                have h2 := hfsw_inUU' b hb
                have hne1 : a ≠ fsw b := fun h => ha (h ▸ h2)
                have hne2 : a ≠ b := fun h => ha (h ▸ hb)
                exact ⟨fun h => ((hUU'_adj _ hb _ hne2).mpr ((hUU'_adj _ h2 _ hne1).mp h.symm)).symm,
                  fun h => ((hUU'_adj _ h2 _ hne1).mpr ((hUU'_adj _ hb _ hne2).mp h.symm)).symm⟩
              · rw [hfsw_UU' a ha, hfsw_UU' b hb] }
        have hψ1'_ok : ∃ ψ1' : K.induce ({f1}ᶜ : Set V) ≃g K'.induce ({g1}ᶜ : Set W),
            (ψ1' ⟨f2, hfne.symm⟩).1 = g2 ∧ ∀ x : ({f1}ᶜ : Set V), x.1 ∈ U1 ↔ (ψ1' x).1 ∈ U1' := by
          refine ⟨ψ1.trans swIso, ?_, ?_⟩
          · change (fsw (ψ1 ⟨f2, hfne.symm⟩)).1 = g2
            have heq : ψ1 ⟨f2, hfne.symm⟩ = ⟨g2, hgne.symm⟩ := Subtype.ext hψ1
            have hnot : (⟨g2, hgne.symm⟩ : ({g1}ᶜ : Set W)) ∉ UU' := fun h =>
              ((Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.1).2 rfl
            rw [heq, hfsw_UU' _ hnot]
          · intro x; change x.1 ∈ U1 ↔ (fsw (ψ1 x)).1 ∈ U1'
            let y := ψ1 x
            have hyA : y ∈ A1 ↔ x.1 ∈ U1 := by simp [A1, y]
            have hB : ∀ z : ({g1}ᶜ : Set W), z ∈ B1 ↔ z.1 ∈ U1' := fun z => by simp [B1]
            rw [← hyA, ← hB (fsw y)]
            dsimp only [fsw]
            by_cases h1 : y ∈ A1 \ B1
            · rw [dif_pos h1]; exact iff_of_true (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp (eAB ⟨y, h1⟩).2).1
            · by_cases h2 : y ∈ B1 \ A1
              · rw [dif_neg h1, dif_pos h2]; exact iff_of_false (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp (eAB.symm ⟨y, h2⟩).2).2
              · rw [dif_neg h1, dif_neg h2]
                by_cases ha : y ∈ A1 <;> by_cases hb : y ∈ B1
                · exact iff_of_true ha hb
                · exact (h1 (Finset.mem_sdiff.mpr ⟨ha, hb⟩)).elim
                · exact (h2 (Finset.mem_sdiff.mpr ⟨hb, ha⟩)).elim
                · exact iff_of_false ha hb
        exact hpeel U1 U1' hU1ne (fun v hv => (Finset.mem_filter.mp hv).1) (fun w hw => (Finset.mem_filter.mp hw).1)
          (fun v hv w hw => ⟨iff_of_true (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2,
            iff_of_false (fun h => hdist3 v ⟨(Finset.mem_filter.mp hv).2, h.symm⟩)
              (fun h => hdist3' w ⟨(Finset.mem_filter.mp hw).2, h.symm⟩)⟩)
          hφU1 hψ1'_ok ⟨ψ2, hψ2, hψ2U1⟩
    · -- U1 = ∅!
      rw [Finset.not_nonempty_iff_eq_empty] at hU1ne
      have hU1'e : U1' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        have hwM : w ∈ Wm := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
        have := (hU1_iff (γ2.symm ⟨w, hwM⟩)).mpr (by simpa using hw)
        rw [hU1ne] at this; exact Finset.notMem_empty _ this
      by_cases hU2ne : U2.Nonempty
      · -- SUBBRANCH 2c: U1 = ∅ ∧ U2 ≠ ∅! (Exact mirror of 2b!)
        have hφU2 : ∀ v : V, v ∈ U2 ↔ φa v ∈ U2' := fun v => by
          have h1 := hdeg_N2 v; have h2 := hdeg_N2' (φa v)
          simp only [hU1ne, hU1'e, Finset.notMem_empty, false_or] at h1 h2
          rw [← h1, ← h2, φa.degree_eq v]
        have hψ1U2 : ∀ x : ({f1}ᶜ : Set V), x.1 ∈ U2 ↔ (ψ1 x).1 ∈ U2' := fun x => by
          by_cases hx2 : x.1 = f2
          · have h1 : (ψ1 x).1 = g2 := by rw [show x = ⟨f2, hfne.symm⟩ from Subtype.ext hx2]; exact hψ1
            rw [hx2, h1]
            exact iff_of_false (fun h => ((Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1).2 rfl)
              (fun h => ((Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1).2 rfl)
          · exact hU2_iff ⟨x.1, x.2, hx2⟩
        have hcardU2 : U2.card = U2'.card := by
          refine Finset.card_bij (fun v _ => φa v) (fun v hv => (hφU2 v).mp hv) (fun _ _ _ _ h => φa.injective h)
            (fun w hw => ⟨φa.symm w, (hφU2 (φa.symm w)).mpr (by simpa using hw), φa.apply_symm_apply w⟩)
        let A2 : Finset ({g2}ᶜ : Set W) := Finset.univ.filter (fun y => (ψ2.symm y).1 ∈ U2)
        let B2 : Finset ({g2}ᶜ : Set W) := Finset.univ.filter (fun y => y.1 ∈ U2')
        let UU' : Finset ({g2}ᶜ : Set W) := Finset.univ.filter (fun y => y.1 ∈ U')
        have hA2_sub : A2 ⊆ UU' := by
          intro y hy; have h1 := (Finset.mem_filter.mp hy).2
          have hxU := (Finset.mem_filter.mp h1).1
          obtain ⟨_, hxM, hxUM⟩ := Finset.mem_filter.mp hxU
          have hyM : y.1 ∈ Wm := by
            have := (γ2 ⟨(ψ2.symm y).1, hxM⟩).2
            have heq : (γ2 ⟨(ψ2.symm y).1, hxM⟩).1 = y.1 := by change (ψ2 (ψ2.symm y)).1 = y.1; rw [ψ2.apply_symm_apply]
            rwa [heq] at this
          have hyUM := (hγ2_U ⟨(ψ2.symm y).1, hxM⟩).mp hxUM
          have heq : γ2 ⟨(ψ2.symm y).1, hxM⟩ = ⟨y.1, hyM⟩ := Subtype.ext (by change (ψ2 (ψ2.symm y)).1 = y.1; rw [ψ2.apply_symm_apply])
          rw [heq] at hyUM
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyM, hyUM⟩⟩
        have hB2_sub : B2 ⊆ UU' := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).1⟩
        have hA2_card : A2.card = B2.card := by
          have hcA : A2.card = U2.card := by
            refine Finset.card_bij (fun y _ => (ψ2.symm y).1) (fun y hy => (Finset.mem_filter.mp hy).2)
              (fun _ _ _ _ h => ψ2.symm.injective (Subtype.ext h)) ?_
            intro v hv
            have hv2 : v ≠ f2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1).2
            exact ⟨ψ2 ⟨v, hv2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ψ2.symm_apply_apply]; exact hv⟩, by rw [ψ2.symm_apply_apply]⟩
          have hcB : B2.card = U2'.card := by
            refine Finset.card_bij (fun y _ => y.1) (fun y hy => (Finset.mem_filter.mp hy).2)
              (fun _ _ _ _ h => Subtype.ext h) ?_
            intro w hw
            have hw2 : w ≠ g2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1).2
            exact ⟨⟨w, hw2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
          omega
        have hdiff_card : (A2 \ B2).card = (B2 \ A2).card := by
          have h1 := Finset.card_sdiff_add_card_inter A2 B2
          have h2 := Finset.card_sdiff_add_card_inter B2 A2
          rw [Finset.inter_comm] at h2; omega
        obtain ⟨eAB⟩ := Fintype.card_eq.mp (by simp only [Fintype.card_coe]; exact hdiff_card : Fintype.card {y // y ∈ A2 \ B2} = Fintype.card {y // y ∈ B2 \ A2})
        let fsw : ({g2}ᶜ : Set W) → ({g2}ᶜ : Set W) := fun y =>
          if h1 : y ∈ A2 \ B2 then (eAB ⟨y, h1⟩).1
          else if h2 : y ∈ B2 \ A2 then (eAB.symm ⟨y, h2⟩).1
          else y
        have hfsw_inv : Function.Involutive fsw := fun y => by
          dsimp only [fsw]
          by_cases h1 : y ∈ A2 \ B2
          · have hnot : (eAB ⟨y, h1⟩).1 ∉ A2 \ B2 := fun h => (Finset.mem_sdiff.mp (eAB ⟨y, h1⟩).2).2 (Finset.mem_sdiff.mp h).1
            simp only [dif_pos h1, dif_neg hnot, dif_pos (eAB ⟨y, h1⟩).2]; exact congrArg Subtype.val (eAB.symm_apply_apply ⟨y, h1⟩)
          · by_cases h2 : y ∈ B2 \ A2
            · simp only [dif_neg h1, dif_pos h2, dif_pos (eAB.symm ⟨y, h2⟩).2]; exact congrArg Subtype.val (eAB.apply_symm_apply ⟨y, h2⟩)
            · simp only [dif_neg h1, dif_neg h2]
        have hfsw_UU' : ∀ y : ({g2}ᶜ : Set W), y ∉ UU' → fsw y = y := fun y hy => by
          dsimp only [fsw]
          rw [dif_neg (fun h => hy (hA2_sub (Finset.mem_sdiff.mp h).1)), dif_neg (fun h => hy (hB2_sub (Finset.mem_sdiff.mp h).1))]
        have hfsw_inUU' : ∀ y ∈ UU', fsw y ∈ UU' := fun y hy => by
          dsimp only [fsw]
          by_cases h1 : y ∈ A2 \ B2; rw [dif_pos h1]; exact hB2_sub (Finset.mem_sdiff.mp (eAB ⟨y, h1⟩).2).1
          by_cases h2 : y ∈ B2 \ A2; rw [dif_neg h1, dif_pos h2]; exact hA2_sub (Finset.mem_sdiff.mp (eAB.symm ⟨y, h2⟩).2).1
          rw [dif_neg h1, dif_neg h2]; exact hy
        have hUU'_adj : ∀ u ∈ UU', ∀ z : ({g2}ᶜ : Set W), z ≠ u → (K'.Adj u.1 z.1 ↔ z.1 ≠ g1) := fun u hu z hzu => by
          have huU := (Finset.mem_filter.mp hu).2
          obtain ⟨_, huM, huUM⟩ := Finset.mem_filter.mp huU
          constructor
          · intro ha hz1; subst hz1
            exact Finset.notMem_empty u.1 (hU1'e ▸ Finset.mem_filter.mpr ⟨huU, ha.symm⟩)
          · intro hz1; exact (Finset.mem_filter.mp huUM).2 ⟨z.1, hz1, z.2⟩ (fun h => hzu (Subtype.ext (congrArg (Subtype.val : Wm → W) h)))
        let swIso : K'.induce ({g2}ᶜ : Set W) ≃g K'.induce ({g2}ᶜ : Set W) :=
          { toEquiv := hfsw_inv.toPerm
            map_rel_iff' := fun {a b} => by
              change K'.Adj (fsw a).1 (fsw b).1 ↔ K'.Adj a.1 b.1
              by_cases ha : a ∈ UU' <;> by_cases hb : b ∈ UU'
              · have h1 := hfsw_inUU' a ha; have h2 := hfsw_inUU' b hb
                by_cases hab : a = b
                · subst hab; simp
                · have hne : fsw a ≠ fsw b := fun h => hab (hfsw_inv.injective h)
                  have hb1 : b.1 ≠ g1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2.1).1
                  have hfb1 : (fsw b).1 ≠ g1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.1).1
                  exact iff_of_true ((hUU'_adj _ h1 _ hne.symm).mpr hfb1) ((hUU'_adj _ ha _ (Ne.symm hab)).mpr hb1)
              · rw [hfsw_UU' b hb]
                have h1 := hfsw_inUU' a ha
                have hne1 : b ≠ fsw a := fun h => hb (h ▸ h1)
                have hne2 : b ≠ a := fun h => hb (h ▸ ha)
                rw [hUU'_adj _ h1 _ hne1, hUU'_adj _ ha _ hne2]
              · rw [hfsw_UU' a ha]
                have h2 := hfsw_inUU' b hb
                have hne1 : a ≠ fsw b := fun h => ha (h ▸ h2)
                have hne2 : a ≠ b := fun h => ha (h ▸ hb)
                exact ⟨fun h => ((hUU'_adj _ hb _ hne2).mpr ((hUU'_adj _ h2 _ hne1).mp h.symm)).symm,
                  fun h => ((hUU'_adj _ h2 _ hne1).mpr ((hUU'_adj _ hb _ hne2).mp h.symm)).symm⟩
              · rw [hfsw_UU' a ha, hfsw_UU' b hb] }
        have hψ2'_ok : ∃ ψ2' : K.induce ({f2}ᶜ : Set V) ≃g K'.induce ({g2}ᶜ : Set W),
            (ψ2' ⟨f1, hfne⟩).1 = g1 ∧ ∀ x : ({f2}ᶜ : Set V), x.1 ∈ U2 ↔ (ψ2' x).1 ∈ U2' := by
          refine ⟨ψ2.trans swIso, ?_, ?_⟩
          · change (fsw (ψ2 ⟨f1, hfne⟩)).1 = g1
            have heq : ψ2 ⟨f1, hfne⟩ = ⟨g1, hgne⟩ := Subtype.ext hψ2
            have hnot : (⟨g1, hgne⟩ : ({g2}ᶜ : Set W)) ∉ UU' := fun h =>
              ((Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.1).1 rfl
            rw [heq, hfsw_UU' _ hnot]
          · intro x; change x.1 ∈ U2 ↔ (fsw (ψ2 x)).1 ∈ U2'
            let y := ψ2 x
            have hyA : y ∈ A2 ↔ x.1 ∈ U2 := by simp [A2, y]
            have hB : ∀ z : ({g2}ᶜ : Set W), z ∈ B2 ↔ z.1 ∈ U2' := fun z => by simp [B2]
            rw [← hyA, ← hB (fsw y)]
            dsimp only [fsw]
            by_cases h1 : y ∈ A2 \ B2
            · rw [dif_pos h1]; exact iff_of_true (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp (eAB ⟨y, h1⟩).2).1
            · by_cases h2 : y ∈ B2 \ A2
              · rw [dif_neg h1, dif_pos h2]; exact iff_of_false (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp (eAB.symm ⟨y, h2⟩).2).2
              · rw [dif_neg h1, dif_neg h2]
                by_cases ha : y ∈ A2 <;> by_cases hb : y ∈ B2
                · exact iff_of_true ha hb
                · exact (h1 (Finset.mem_sdiff.mpr ⟨ha, hb⟩)).elim
                · exact (h2 (Finset.mem_sdiff.mpr ⟨hb, ha⟩)).elim
                · exact iff_of_false ha hb
        exact hpeel U2 U2' hU2ne (fun v hv => (Finset.mem_filter.mp hv).1) (fun w hw => (Finset.mem_filter.mp hw).1)
          (fun v hv w hw => ⟨iff_of_false (fun h => hdist3 v ⟨h, (Finset.mem_filter.mp hv).2.symm⟩)
              (fun h => hdist3' w ⟨h, (Finset.mem_filter.mp hw).2.symm⟩),
            iff_of_true (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2⟩)
          hφU2 ⟨ψ1, hψ1, hψ1U2⟩ hψ2'_ok
      · -- SUBBRANCH 2d: U1 = ∅ ∧ U2 = ∅ ∧ U0 ≠ ∅!
        rw [Finset.not_nonempty_iff_eq_empty] at hU2ne
        have hU2'e : U2' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          have hwM : w ∈ Wm := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
          have := (hU2_iff (γ1.symm ⟨w, hwM⟩)).mpr (by simpa using hw)
          rw [hU2ne] at this; exact Finset.notMem_empty _ this
        have hU0_eq_U : U0 = U := by
          ext v; simp only [U0, Finset.mem_filter]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h1 => Finset.notMem_empty v (hU1ne ▸ Finset.mem_filter.mpr ⟨h, h1⟩),
            fun h2 => Finset.notMem_empty v (hU2ne ▸ Finset.mem_filter.mpr ⟨h, h2⟩)⟩⟩
        have hU0'_eq_U' : U0' = U' := by
          ext w; simp only [U0', Finset.mem_filter]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h1 => Finset.notMem_empty w (hU1'e ▸ Finset.mem_filter.mpr ⟨h, h1⟩),
            fun h2 => Finset.notMem_empty w (hU2'e ▸ Finset.mem_filter.mpr ⟨h, h2⟩)⟩⟩
        have hU0ne : U0.Nonempty := by
          obtain ⟨u, hu⟩ := hUne
          rw [hU0_eq_U]; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩⟩
        -- Purely graph-theoretic characterization of U0 (and U0'): deg = N - 3 AND two non-neighbors have dist >= 3!
        have hU0_char : ∀ {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
            (J : PIntervalRep G) (e1 e2 : X),
            J.r e1 < J.l e2 → (∀ v : X, v ≠ e1 → J.r e1 < J.r v) → (∀ v : X, v ≠ e2 → J.l v < J.l e2) →
            (∀ u : X, ¬ (G.Adj e1 u ∧ G.Adj u e2)) → G.Connected →
            let UX := Finset.univ.filter (fun v : X => v ≠ e1 ∧ v ≠ e2 ∧ ∀ y : X, y ≠ e1 → y ≠ e2 → y ≠ v → G.Adj v y)
            UX.Nonempty → (∀ v ∈ UX, ¬ G.Adj e1 v ∧ ¬ G.Adj e2 v) →
            ∀ x : X, x ∈ UX ↔ G.degree x = Fintype.card X - 3 ∧
              ∃ a b : X, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ ¬ G.Adj x a ∧ ¬ G.Adj x b ∧ ¬ G.Adj a b ∧
                ∀ w : X, ¬ (G.Adj a w ∧ G.Adj w b) := by
          intro X _ _ G J e1 e2 he_lt he1_ext he2_ext hd3 hconnG UX hUXne hUXna x
          have hene : e1 ≠ e2 := fun h => by rw [h] at he_lt; linarith [J.hlr e2]
          have hnae : ¬ G.Adj e1 e2 := fun h => by have := (J.hadj e1 e2).mp h; linarith
          constructor
          · intro hx
            obtain ⟨_, hx1, hx2, hall⟩ := Finset.mem_filter.mp hx
            obtain ⟨hna1, hna2⟩ := hUXna x hx
            have heq : G.neighborFinset x = ((Finset.univ.erase x).erase e1).erase e2 := by
              ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
              constructor
              · intro h; exact ⟨fun h' => hna2 (h' ▸ h.symm), fun h' => hna1 (h' ▸ h.symm), (G.ne_of_adj h).symm⟩
              · rintro ⟨hz2, hz1, hzx⟩; exact hall z hz1 hz2 hzx
            refine ⟨?_, e1, e2, hene, hx1.symm, hx2.symm, fun h => hna1 h.symm, fun h => hna2 h.symm, hnae, hd3⟩
            rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hene.symm, Finset.mem_erase.mpr ⟨hx2.symm, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx1.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
          · rintro ⟨hdx, a, b, hab, hax, hbx, hxa, hxb, hna_ab, hd3_ab⟩
            -- x has EXACTLY two non-neighbors in X \ {x}, namely a and b!
            have hmiss_eq : (Finset.univ.erase x).filter (fun z => ¬ G.Adj x z) = {a, b} := by
              have hsub : ({a, b} : Finset X) ⊆ (Finset.univ.erase x).filter (fun z => ¬ G.Adj x z) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hax, Finset.mem_univ _⟩, hxa⟩
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ _⟩, hxb⟩
              have hcard : ((Finset.univ.erase x).filter (fun z => ¬ G.Adj x z)).card ≤ ({a, b} : Finset X).card := by
                have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase x) (p := fun z => G.Adj x z)
                have hadj_eq : ((Finset.univ.erase x).filter (fun z => G.Adj x z)).card = G.degree x := by
                  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext z
                  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
                  exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
                rw [Finset.card_pair hab]
                rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hadj_eq] at hpart
                obtain ⟨u0, hu0⟩ := hUXne
                have hu0p := (Finset.mem_filter.mp hu0).2
                have h3 : 3 ≤ Fintype.card X := by
                  have hsub3 : ({e1, e2, u0} : Finset X).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                    · simp [hu0p.2.1.symm]
                    · simp [hene, hu0p.1.symm]
                  have := Finset.card_le_univ ({e1, e2, u0} : Finset X); omega
                omega
              exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
            have hmiss_iff : ∀ z : X, z ≠ x → ¬ G.Adj x z → z = a ∨ z = b := fun z hzx hna => by
              have hz : z ∈ ({a, b} : Finset X) := hmiss_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ _⟩, hna⟩
              simpa using hz
            by_contra hxnot
            obtain ⟨u0, hu0⟩ := hUXne
            have hu0p := (Finset.mem_filter.mp hu0).2
            have hu0na := hUXna u0 hu0
            -- Case A: x = e1
            by_cases hx1 : x = e1
            · subst x
              -- u0 and e2 are two distinct non-neighbors of e1, so {a, b} = {u0, e2}!
              have h1 := hmiss_iff u0 hu0p.1 hu0na.1
              have h2 := hmiss_iff e2 hene.symm hnae
              -- e2 has some neighbor w ≠ e1, e2, u0!
              obtain ⟨p⟩ := hconnG e2 e1
              cases p with
              | nil => exact hene rfl
              | @cons _ w _ h2w _ =>
                have hw2 : w ≠ e2 := (G.ne_of_adj h2w).symm
                have hw1 : w ≠ e1 := fun h => hnae (h ▸ h2w.symm)
                have hwu : w ≠ u0 := fun h => hu0na.2 (h ▸ h2w)
                have huw : G.Adj u0 w := hu0p.2.2 w hw1 hw2 hwu
                rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                · exact hu0p.2.1 h2'.symm
                · subst h2'; exact hd3_ab w ⟨huw, h2w.symm⟩
                · subst h2'; exact hd3_ab w ⟨h2w, huw.symm⟩
                · exact hu0p.2.1 h2'.symm
            · by_cases hx2 : x = e2
              · subst x
                have h1 := hmiss_iff u0 hu0p.2.1 hu0na.2
                have h2 := hmiss_iff e1 hene (fun h => hnae h.symm)
                obtain ⟨p⟩ := hconnG e1 e2
                cases p with
                | nil => exact hene rfl
                | @cons _ w _ h1w _ =>
                  have hw1 : w ≠ e1 := (G.ne_of_adj h1w).symm
                  have hw2 : w ≠ e2 := fun h => hnae (h ▸ h1w)
                  have hwu : w ≠ u0 := fun h => hu0na.1 (h ▸ h1w)
                  have huw : G.Adj u0 w := hu0p.2.2 w hw1 hw2 hwu
                  rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                  · exact hu0p.1 h2'.symm
                  · subst h2'; exact hd3_ab w ⟨huw, h1w.symm⟩
                  · subst h2'; exact hd3_ab w ⟨h1w, huw.symm⟩
                  · exact hu0p.1 h2'.symm
              · -- Case C: x ≠ e1 ∧ x ≠ e2 ∧ x ∉ UX ⇒ ∃ z ≠ e1, z ≠ e2, z ≠ x, ¬ G.Adj x z!
                have hexz : ∃ z : X, z ≠ e1 ∧ z ≠ e2 ∧ z ≠ x ∧ ¬ G.Adj x z := by
                  by_contra h; push Not at h
                  exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2, h⟩)
                obtain ⟨z, hz1, hz2, hzx, hna_xz⟩ := hexz
                by_cases hna2 : ¬ G.Adj x e2
                · have h1 := hmiss_iff z hzx hna_xz
                  have h2 := hmiss_iff e2 (Ne.symm hx2) hna2
                  have ha1 : G.Adj e1 x := by
                    by_contra h; rcases hmiss_iff e1 (Ne.symm hx1) (fun ha => h ha.symm) with h' | h'
                    · rcases h1 with h1' | h1'
                      · exact hz1 (h1'.trans h'.symm)
                      · rcases h2 with h2' | h2'
                        · exact hene (h'.trans h2'.symm)
                        · exact hz2 (h1'.trans h2'.symm)
                    · rcases h1 with h1' | h1'
                      · rcases h2 with h2' | h2'
                        · exact hz2 (h1'.trans h2'.symm)
                        · exact hene (h'.trans h2'.symm)
                      · exact hz1 (h1'.trans h'.symm)
                  have ha1' := (J.hadj e1 x).mp ha1
                  have hxr_lt_zl : J.r x < J.l z := by
                    by_contra h; push Not at h
                    exact hna_xz ((J.hadj x z).mpr ⟨hzx.symm, by linarith [he1_ext z hz1, ha1'.2.2], h⟩)
                  obtain ⟨p⟩ := hconnG e2 e1
                  cases p with
                  | nil => exact hene rfl
                  | @cons _ w _ h2w _ =>
                    have hw2 : w ≠ e2 := (G.ne_of_adj h2w).symm
                    have hwx : w ≠ x := fun h => hna2 (h ▸ h2w.symm)
                    by_cases hwz : w = z
                    · subst hwz
                      rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                      · exact hz2 h2'.symm
                      · subst h2'; exact hna_ab h2w.symm
                      · subst h2'; exact hna_ab h2w
                      · exact hz2 h2'.symm
                    · have hxw : G.Adj x w := by
                        by_contra hna; rcases hmiss_iff w hwx hna with h' | h'
                        · rcases h1 with h1' | h1'
                          · exact hwz (h'.trans h1'.symm)
                          · rcases h2 with h2' | h2'; exact hw2 (h'.trans h2'.symm); exact hz2 (h1'.trans h2'.symm)
                        · rcases h1 with h1' | h1'
                          · rcases h2 with h2' | h2'; exact hz2 (h1'.trans h2'.symm); exact hw2 (h'.trans h2'.symm)
                          · exact hwz (h'.trans h1'.symm)
                      have hxw' := (J.hadj x w).mp hxw
                      have h2w' := (J.hadj e2 w).mp h2w
                      by_cases hze2 : G.Adj z e2
                      · rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                        · exact hz2 h2'.symm
                        · subst h2'; exact hna_ab hze2
                        · subst h2'; exact hna_ab hze2.symm
                        · exact hz2 h2'.symm
                      · have hzr_lt : J.r z < J.l e2 := by
                          by_contra h; push Not at h
                          exact hze2 ((J.hadj z e2).mpr ⟨hz2, by linarith [he2_ext z hz2, J.hlr e2], h⟩)
                        have hzw : G.Adj z w := (J.hadj z w).mpr ⟨fun h => hwz h.symm, by linarith [J.hlr z, J.hlr w], by linarith [J.hlr z, J.hlr x]⟩
                        rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                        · exact hz2 h2'.symm
                        · subst h2'; exact hd3_ab w ⟨hzw, h2w.symm⟩
                        · subst h2'; exact hd3_ab w ⟨h2w, hzw.symm⟩
                        · exact hz2 h2'.symm
                · push Not at hna2
                  have hna1 : ¬ G.Adj x e1 := fun h => hd3 x ⟨h.symm, hna2⟩
                  have h1 := hmiss_iff z hzx hna_xz
                  have h2 := hmiss_iff e1 (Ne.symm hx1) hna1
                  have ha2' := (J.hadj x e2).mp hna2
                  have hzr_lt_xl : J.r z < J.l x := by
                    by_contra h; push Not at h
                    exact hna_xz ((J.hadj x z).mpr ⟨hzx.symm, h, by linarith [he2_ext z hz2, ha2'.2.2]⟩)
                  obtain ⟨p⟩ := hconnG e1 e2
                  cases p with
                  | nil => exact hene rfl
                  | @cons _ w _ h1w _ =>
                    have hw1 : w ≠ e1 := (G.ne_of_adj h1w).symm
                    have hwx : w ≠ x := fun h => hna1 (h ▸ h1w.symm)
                    by_cases hwz : w = z
                    · subst hwz
                      rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                      · exact hz1 h2'.symm
                      · subst h2'; exact hna_ab h1w.symm
                      · subst h2'; exact hna_ab h1w
                      · exact hz1 h2'.symm
                    · have hxw : G.Adj x w := by
                        by_contra hna; rcases hmiss_iff w hwx hna with h' | h'
                        · rcases h1 with h1' | h1'
                          · exact hwz (h'.trans h1'.symm)
                          · rcases h2 with h2' | h2'; exact hw1 (h'.trans h2'.symm); exact hz1 (h1'.trans h2'.symm)
                        · rcases h1 with h1' | h1'
                          · rcases h2 with h2' | h2'; exact hz1 (h1'.trans h2'.symm); exact hw1 (h'.trans h2'.symm)
                          · exact hwz (h'.trans h1'.symm)
                      have hxw' := (J.hadj x w).mp hxw
                      have h1w' := (J.hadj e1 w).mp h1w
                      by_cases hze1 : G.Adj z e1
                      · rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                        · exact hz1 h2'.symm
                        · subst h2'; exact hna_ab hze1
                        · subst h2'; exact hna_ab hze1.symm
                        · exact hz1 h2'.symm
                      · have he1_lt_zl : J.r e1 < J.l z := by
                          by_contra h; push Not at h
                          exact hze1 ((J.hadj z e1).mpr ⟨hz1, h, by linarith [he1_ext z hz1, J.hlr e1]⟩)
                        have hzw : G.Adj z w := (J.hadj z w).mpr ⟨fun h => hwz h.symm, by linarith [J.hlr z, J.hlr x], by linarith [J.hlr z, J.hlr w]⟩
                        rcases h1 with rfl | rfl <;> rcases h2 with h2' | h2'
                        · exact hz1 h2'.symm
                        · subst h2'; exact hd3_ab w ⟨hzw, h1w.symm⟩
                        · subst h2'; exact hd3_ab w ⟨h1w, hzw.symm⟩
                        · exact hz1 h2'.symm
        have hUX_eq : Finset.univ.filter (fun v : V => v ≠ f1 ∧ v ≠ f2 ∧ ∀ y : V, y ≠ f1 → y ≠ f2 → y ≠ v → K.Adj v y) = U0 := by
          rw [hU0_eq_U]; ext v; simp only [U, UM, Vm, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2, hall⟩ => ⟨⟨h1, h2⟩, fun y hy => hall y.1 y.2.1 y.2.2 (fun h => hy (Subtype.ext h))⟩,
            fun ⟨⟨h1, h2⟩, hall⟩ => ⟨h1, h2, fun y hy1 hy2 hyv => hall ⟨y, hy1, hy2⟩ (fun h => hyv (congrArg Subtype.val h))⟩⟩
        have hUX'_eq : Finset.univ.filter (fun w : W => w ≠ g1 ∧ w ≠ g2 ∧ ∀ y : W, y ≠ g1 → y ≠ g2 → y ≠ w → K'.Adj w y) = U0' := by
          rw [hU0'_eq_U']; ext w; simp only [U', UM', Wm, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2, hall⟩ => ⟨⟨h1, h2⟩, fun y hy => hall y.1 y.2.1 y.2.2 (fun h => hy (Subtype.ext h))⟩,
            fun ⟨⟨h1, h2⟩, hall⟩ => ⟨h1, h2, fun y hy1 hy2 hyw => hall ⟨y, hy1, hy2⟩ (fun h => hyw (congrArg Subtype.val h))⟩⟩
        have hU0'ne : U0'.Nonempty := by
          obtain ⟨u, hu⟩ := hUne; rw [hU0'_eq_U']
          exact ⟨(γ1 u).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (γ1 u).2, (hγ1_U u).mp hu⟩⟩
        have hφU0 : ∀ v : V, v ∈ U0 ↔ φa v ∈ U0' := by
          intro v
          have h1 := hU0_char I f1 f2 hf_lt hf1_ext hf2_ext hdist3 hconnK (hUX_eq.symm ▸ hU0ne)
            (fun x hx => by have hx0 : x ∈ U0 := hUX_eq ▸ hx; exact (Finset.mem_filter.mp hx0).2) v
          have h2 := hU0_char I' g1 g2 hg_lt hg1_ext hg2_ext hdist3' hconnK' (hUX'_eq.symm ▸ hU0'ne)
            (fun x hx => by have hx0 : x ∈ U0' := hUX'_eq ▸ hx; exact (Finset.mem_filter.mp hx0).2) (φa v)
          rw [hUX_eq] at h1; rw [hUX'_eq] at h2; rw [h1, h2, φa.degree_eq v, hcardVW]
          constructor
          · rintro ⟨hd, a, b, hab, hax, hbx, hxa, hxb, hna_ab, hd3_ab⟩
            refine ⟨hd, φa a, φa b, fun h => hab (φa.injective h), fun h => hax (φa.injective h), fun h => hbx (φa.injective h),
              fun h => hxa (φa.map_rel_iff.mp h), fun h => hxb (φa.map_rel_iff.mp h), fun h => hna_ab (φa.map_rel_iff.mp h),
              fun w ⟨h1', h2'⟩ => hd3_ab (φa.symm w) ⟨(φa.map_rel_iff (a := a) (b := φa.symm w)).mp (by simpa using h1'),
                (φa.map_rel_iff (a := φa.symm w) (b := b)).mp (by simpa using h2')⟩⟩
          · rintro ⟨hd, a, b, hab, hax, hbx, hxa, hxb, hna_ab, hd3_ab⟩
            refine ⟨hd, φa.symm a, φa.symm b, fun h => hab (φa.symm.injective h),
              fun h => hax (by rw [← φa.apply_symm_apply a, h]), fun h => hbx (by rw [← φa.apply_symm_apply b, h]),
              fun h => hxa (by simpa using (φa.map_rel_iff (a := v) (b := φa.symm a)).mpr h),
              fun h => hxb (by simpa using (φa.map_rel_iff (a := v) (b := φa.symm b)).mpr h),
              fun h => hna_ab (by simpa using (φa.map_rel_iff (a := φa.symm a) (b := φa.symm b)).mpr h),
              fun w ⟨h1', h2'⟩ => hd3_ab (φa w) ⟨by simpa using (φa.map_rel_iff (a := φa.symm a) (b := w)).mpr h1',
                by simpa using (φa.map_rel_iff (a := w) (b := φa.symm b)).mpr h2'⟩⟩
        have hψ1U0 : ∀ x : ({f1}ᶜ : Set V), x.1 ∈ U0 ↔ (ψ1 x).1 ∈ U0' := fun x => by
          rw [hU0_eq_U, hU0'_eq_U']
          by_cases hx2 : x.1 = f2
          · have h1 : (ψ1 x).1 = g2 := by rw [show x = ⟨f2, hfne.symm⟩ from Subtype.ext hx2]; exact hψ1
            rw [hx2, h1]
            exact iff_of_false (fun h => (Finset.mem_filter.mp h).2.1.2 rfl) (fun h => (Finset.mem_filter.mp h).2.1.2 rfl)
          · simp only [U, U', Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : (∃ hv : x.1 ∈ Vm, (⟨x.1, hv⟩ : Vm) ∈ UM) ↔ (⟨x.1, x.2, hx2⟩ : Vm) ∈ UM := ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨x.2, hx2⟩, h⟩⟩
            have hyM : (ψ1 x).1 ∈ Wm := (γ1 ⟨x.1, x.2, hx2⟩).2
            have h2 : (∃ hw : (ψ1 x).1 ∈ Wm, (⟨(ψ1 x).1, hw⟩ : Wm) ∈ UM') ↔ γ1 ⟨x.1, x.2, hx2⟩ ∈ UM' :=
              ⟨fun ⟨_, h⟩ => h, fun h => ⟨hyM, h⟩⟩
            rw [h1, h2]; exact hγ1_U ⟨x.1, x.2, hx2⟩
        have hψ2U0 : ∀ x : ({f2}ᶜ : Set V), x.1 ∈ U0 ↔ (ψ2 x).1 ∈ U0' := fun x => by
          rw [hU0_eq_U, hU0'_eq_U']
          by_cases hx1 : x.1 = f1
          · have h1 : (ψ2 x).1 = g1 := by rw [show x = ⟨f1, hfne⟩ from Subtype.ext hx1]; exact hψ2
            rw [hx1, h1]
            exact iff_of_false (fun h => (Finset.mem_filter.mp h).2.1.1 rfl) (fun h => (Finset.mem_filter.mp h).2.1.1 rfl)
          · simp only [U, U', Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : (∃ hv : x.1 ∈ Vm, (⟨x.1, hv⟩ : Vm) ∈ UM) ↔ (⟨x.1, hx1, x.2⟩ : Vm) ∈ UM := ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨hx1, x.2⟩, h⟩⟩
            have hyM : (ψ2 x).1 ∈ Wm := (γ2 ⟨x.1, hx1, x.2⟩).2
            have h2 : (∃ hw : (ψ2 x).1 ∈ Wm, (⟨(ψ2 x).1, hw⟩ : Wm) ∈ UM') ↔ γ2 ⟨x.1, hx1, x.2⟩ ∈ UM' :=
              ⟨fun ⟨_, h⟩ => h, fun h => ⟨hyM, h⟩⟩
            rw [h1, h2]; exact hγ2_U ⟨x.1, hx1, x.2⟩
        exact hpeel U0 U0' hU0ne (fun v hv => (Finset.mem_filter.mp hv).1) (fun w hw => (Finset.mem_filter.mp hw).1)
          (fun v hv w hw => ⟨iff_of_false (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hw).2.1,
            iff_of_false (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hw).2.2⟩)
          hφU0 ⟨ψ1, hψ1, hψ1U0⟩ ⟨ψ2, hψ2, hψ2U0⟩


/- Complete Case 5c: |pVmax G| = 1, |F1| = 1, |F2| = 1! -/
lemma reconst_case_5c {n : ℕ} (hn : 4 ≤ n) {G H : SimpleGraph (Fin n)}
    (IG : PIntervalRep G) (hIG : PIsTidy IG)
    (IH : PIntervalRep H) (hIH : PIsTidy IH)
    (hconnG : G.Connected) (hconnH : H.Connected)
    {aG aH f1 f2 g1 g2 : Fin n}
    (hVG : pVmax G = {aG}) (hVH : pVmax H = {aH})
    (hF1G_eq : pF1 IG = {f1}) (hF2G_eq : pF2 IG = {f2})
    (hF1H_eq : pF1 IH = {g1}) (hF2H_eq : pF2 IH = {g2})
    (σ : Fin n ≃ Fin n)
    (hσ1 : σ f1 = g1) (hσ2 : σ f2 = g2)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n)))) :
    Nonempty (G ≃g H) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have haGV : aG ∈ pVmax G := hVG.symm ▸ Finset.mem_singleton_self aG
  have haHV : aH ∈ pVmax H := hVH.symm ▸ Finset.mem_singleton_self aH
  have hf1_mem : f1 ∈ pF1 IG := hF1G_eq.symm ▸ Finset.mem_singleton_self f1
  have hf2_mem : f2 ∈ pF2 IG := hF2G_eq.symm ▸ Finset.mem_singleton_self f2
  have hg1_mem : g1 ∈ pF1 IH := hF1H_eq.symm ▸ Finset.mem_singleton_self g1
  have hg2_mem : g2 ∈ pF2 IH := hF2H_eq.symm ▸ Finset.mem_singleton_self g2
  have hf1_lt : IG.r f1 < IG.l aG := (mem_pF1 IG f1).mp hf1_mem aG haGV
  have hf2_gt : IG.r aG < IG.l f2 := (mem_pF2 IG f2).mp hf2_mem aG haGV
  have hg1_lt : IH.r g1 < IH.l aH := (mem_pF1 IH g1).mp hg1_mem aH haHV
  have hg2_gt : IH.r aH < IH.l g2 := (mem_pF2 IH g2).mp hg2_mem aH haHV
  have haG_ne_f1 : aG ≠ f1 := fun h => by rw [h] at hf1_lt; linarith [IG.hlr f1]
  have haG_ne_f2 : aG ≠ f2 := fun h => by rw [h] at hf2_gt; linarith [IG.hlr f2]
  have haH_ne_g1 : aH ≠ g1 := fun h => by rw [h] at hg1_lt; linarith [IH.hlr g1]
  have haH_ne_g2 : aH ≠ g2 := fun h => by rw [h] at hg2_gt; linarith [IH.hlr g2]
  have hfne : f1 ≠ f2 := fun h => by rw [h] at hf1_lt; linarith [IG.hlr f2, IG.hlr aG]
  have hgne : g1 ≠ g2 := fun h => by rw [h] at hg1_lt; linarith [IH.hlr g2, IH.hlr aH]
  -- σ aG = aH!
  have hσa : σ aG = aH := by
    have hmax : pMaxDeg G = pMaxDeg H := by
      apply le_antisymm
      · rw [← (Finset.mem_filter.mp haGV).2, hdeg aG]; exact degree_le_pMaxDeg H (σ aG)
      · have := hdeg (σ.symm aH); rw [σ.apply_symm_apply] at this
        rw [← (Finset.mem_filter.mp haHV).2, ← this]; exact degree_le_pMaxDeg G (σ.symm aH)
    have hmem : σ aG ∈ pVmax H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdeg aG, (Finset.mem_filter.mp haGV).2, hmax]⟩
    rwa [hVH, Finset.mem_singleton] at hmem
  -- Every vertex outside {aG, f1, f2} is adjacent to aG (and same for H)!
  have haG_adj : ∀ v : Fin n, v ≠ aG → (G.Adj aG v ↔ v ≠ f1 ∧ v ≠ f2) := fun v hva => by
    constructor
    · intro ha; have := (IG.hadj aG v).mp ha
      exact ⟨fun h => by rw [h] at this; linarith, fun h => by rw [h] at this; linarith⟩
    · rintro ⟨h1, h2⟩
      have hnot1 : v ∉ pF1 IG := by rw [hF1G_eq, Finset.mem_singleton]; exact h1
      have hnot2 : v ∉ pF2 IG := by rw [hF2G_eq, Finset.mem_singleton]; exact h2
      rw [mem_pF1] at hnot1; rw [mem_pF2] at hnot2; push Not at hnot1 hnot2
      obtain ⟨s1, hs1, h1'⟩ := hnot1; obtain ⟨s2, hs2, h2'⟩ := hnot2
      rw [hVG, Finset.mem_singleton] at hs1 hs2; rw [hs1] at h1'; rw [hs2] at h2'
      exact (IG.hadj aG v).mpr ⟨hva.symm, h1', h2'⟩
  have haH_adj : ∀ w : Fin n, w ≠ aH → (H.Adj aH w ↔ w ≠ g1 ∧ w ≠ g2) := fun w hwa => by
    constructor
    · intro ha; have := (IH.hadj aH w).mp ha
      exact ⟨fun h => by rw [h] at this; linarith, fun h => by rw [h] at this; linarith⟩
    · rintro ⟨h1, h2⟩
      have hnot1 : w ∉ pF1 IH := by rw [hF1H_eq, Finset.mem_singleton]; exact h1
      have hnot2 : w ∉ pF2 IH := by rw [hF2H_eq, Finset.mem_singleton]; exact h2
      rw [mem_pF1] at hnot1; rw [mem_pF2] at hnot2; push Not at hnot1 hnot2
      obtain ⟨s1, hs1, h1'⟩ := hnot1; obtain ⟨s2, hs2, h2'⟩ := hnot2
      rw [hVH, Finset.mem_singleton] at hs1 hs2; rw [hs1] at h1'; rw [hs2] at h2'
      exact (IH.hadj aH w).mpr ⟨hwa.symm, h1', h2'⟩
  -- Extract φa : G - aG ≃g H - aH, φ1 : G - f1 ≃g H - g1, φ2 : G - f2 ≃g H - g2!
  rcases cards aG with ⟨φa_raw⟩
  let φa : G.induce ({aG}ᶜ : Set (Fin n)) ≃g H.induce ({aH}ᶜ : Set (Fin n)) := hσa ▸ φa_raw
  rcases cards f1 with ⟨φ1_raw⟩
  let φ1 : G.induce ({f1}ᶜ : Set (Fin n)) ≃g H.induce ({g1}ᶜ : Set (Fin n)) := hσ1 ▸ φ1_raw
  rcases cards f2 with ⟨φ2_raw⟩
  let φ2 : G.induce ({f2}ᶜ : Set (Fin n)) ≃g H.induce ({g2}ᶜ : Set (Fin n)) := hσ2 ▸ φ2_raw
  have hf1E : f1 ∈ pE G := by
    obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG ⟨f1, hf1_mem⟩
    rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
  have hf2E : f2 ∈ pE G := by
    obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG ⟨f2, hf2_mem⟩
    rw [hF2G_eq, Finset.mem_singleton] at hv2; subst v; exact hvE
  have hg1E : g1 ∈ pE H := by
    obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IH hIH hconnH ⟨g1, hg1_mem⟩
    rw [hF1H_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
  have hg2E : g2 ∈ pE H := by
    obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IH hIH hconnH ⟨g2, hg2_mem⟩
    rw [hF2H_eq, Finset.mem_singleton] at hv2; subst v; exact hvE
  have hφ1_a : (φ1 ⟨aG, haG_ne_f1⟩).1 = aH := by
    have h1 := (mem_pVmax_iso φ1 ⟨aG, haG_ne_f1⟩).mp (((lem_connected_vmaxdeg_iii (by omega) f1 (pE_subset_flanks G hf1E)).2.1 _).mpr haGV)
    have h2 := ((lem_connected_vmaxdeg_iii (by omega) g1 (pE_subset_flanks H hg1E)).2.1 _).mp h1
    rwa [hVH, Finset.mem_singleton] at h2
  have hφ2_a : (φ2 ⟨aG, haG_ne_f2⟩).1 = aH := by
    have h1 := (mem_pVmax_iso φ2 ⟨aG, haG_ne_f2⟩).mp (((lem_connected_vmaxdeg_iii (by omega) f2 (pE_subset_flanks G hf2E)).2.1 _).mpr haGV)
    have h2 := ((lem_connected_vmaxdeg_iii (by omega) g2 (pE_subset_flanks H hg2E)).2.1 _).mp h1
    rwa [hVH, Finset.mem_singleton] at h2
  have hφ1_f2 : (φ1 ⟨f2, hfne.symm⟩).1 = g2 := by
    have hnaG : ¬ G.Adj aG f2 := fun h => ((haG_adj f2 haG_ne_f2.symm).mp h).2 rfl
    have hnaH : ¬ H.Adj aH (φ1 ⟨f2, hfne.symm⟩).1 := fun h => hnaG ((φ1.map_rel_iff (a := ⟨aG, haG_ne_f1⟩) (b := ⟨f2, hfne.symm⟩)).mp (by
      change H.Adj (φ1 ⟨aG, haG_ne_f1⟩).1 (φ1 ⟨f2, hfne.symm⟩).1; rw [hφ1_a]; exact h))
    have hne_a : (φ1 ⟨f2, hfne.symm⟩).1 ≠ aH := fun h => haG_ne_f2.symm (congrArg Subtype.val (φ1.injective (Subtype.ext (h.trans hφ1_a.symm))))
    by_contra h; exact hnaH ((haH_adj _ hne_a).mpr ⟨(φ1 ⟨f2, hfne.symm⟩).2, h⟩)
  have hφ2_f1 : (φ2 ⟨f1, hfne⟩).1 = g1 := by
    have hnaG : ¬ G.Adj aG f1 := fun h => ((haG_adj f1 haG_ne_f1.symm).mp h).1 rfl
    have hnaH : ¬ H.Adj aH (φ2 ⟨f1, hfne⟩).1 := fun h => hnaG ((φ2.map_rel_iff (a := ⟨aG, haG_ne_f2⟩) (b := ⟨f1, hfne⟩)).mp (by
      change H.Adj (φ2 ⟨aG, haG_ne_f2⟩).1 (φ2 ⟨f1, hfne⟩).1; rw [hφ2_a]; exact h))
    have hne_a : (φ2 ⟨f1, hfne⟩).1 ≠ aH := fun h => haG_ne_f1.symm (congrArg Subtype.val (φ2.injective (Subtype.ext (h.trans hφ2_a.symm))))
    by_contra h; exact hnaH ((haH_adj _ hne_a).mpr ⟨h, (φ2 ⟨f1, hfne⟩).2⟩)
  -- Restrict φ1, φ2 to (G - aG) - f1 ≃g (H - aH) - g1 and (G - aG) - f2 ≃g (H - aH) - g2!
  let f1a : ({aG}ᶜ : Set (Fin n)) := ⟨f1, haG_ne_f1.symm⟩
  let f2a : ({aG}ᶜ : Set (Fin n)) := ⟨f2, haG_ne_f2.symm⟩
  let g1a : ({aH}ᶜ : Set (Fin n)) := ⟨g1, haH_ne_g1.symm⟩
  let g2a : ({aH}ᶜ : Set (Fin n)) := ⟨g2, haH_ne_g2.symm⟩
  let ψ1 : (G.induce ({aG}ᶜ : Set (Fin n))).induce ({f1a}ᶜ : Set ({aG}ᶜ : Set (Fin n))) ≃g
      (H.induce ({aH}ᶜ : Set (Fin n))).induce ({g1a}ᶜ : Set ({aH}ᶜ : Set (Fin n))) :=
    { toFun := fun x =>
        have hx1 : x.1.1 ≠ f1 := fun h => x.2 (Subtype.ext h)
        have hy_a : (φ1 ⟨x.1.1, hx1⟩).1 ≠ aH := fun h => x.1.2 (congrArg Subtype.val (φ1.injective (Subtype.ext (h.trans hφ1_a.symm))))
        ⟨⟨(φ1 ⟨x.1.1, hx1⟩).1, hy_a⟩, fun h => (φ1 ⟨x.1.1, hx1⟩).2 (congrArg Subtype.val h)⟩
      invFun := fun y =>
        have hy1 : y.1.1 ≠ g1 := fun h => y.2 (Subtype.ext h)
        have hx_a : (φ1.symm ⟨y.1.1, hy1⟩).1 ≠ aG := fun h => y.1.2 (by
          have : φ1 ⟨aG, haG_ne_f1⟩ = ⟨y.1.1, hy1⟩ := by rw [← φ1.apply_symm_apply ⟨y.1.1, hy1⟩]; exact congrArg φ1 (Subtype.ext h.symm)
          exact (congrArg Subtype.val this).symm.trans hφ1_a)
        ⟨⟨(φ1.symm ⟨y.1.1, hy1⟩).1, hx_a⟩, fun h => (φ1.symm ⟨y.1.1, hy1⟩).2 (congrArg Subtype.val h)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by change (φ1.symm (φ1 ⟨x.1.1, _⟩)).1 = x.1.1; rw [φ1.symm_apply_apply]))
      right_inv := fun y => Subtype.ext (Subtype.ext (by change (φ1 (φ1.symm ⟨y.1.1, _⟩)).1 = y.1.1; rw [φ1.apply_symm_apply]))
      map_rel_iff' := fun {x y} => φ1.map_rel_iff (a := ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩) (b := ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩) }
  let ψ2 : (G.induce ({aG}ᶜ : Set (Fin n))).induce ({f2a}ᶜ : Set ({aG}ᶜ : Set (Fin n))) ≃g
      (H.induce ({aH}ᶜ : Set (Fin n))).induce ({g2a}ᶜ : Set ({aH}ᶜ : Set (Fin n))) :=
    { toFun := fun x =>
        have hx2 : x.1.1 ≠ f2 := fun h => x.2 (Subtype.ext h)
        have hy_a : (φ2 ⟨x.1.1, hx2⟩).1 ≠ aH := fun h => x.1.2 (congrArg Subtype.val (φ2.injective (Subtype.ext (h.trans hφ2_a.symm))))
        ⟨⟨(φ2 ⟨x.1.1, hx2⟩).1, hy_a⟩, fun h => (φ2 ⟨x.1.1, hx2⟩).2 (congrArg Subtype.val h)⟩
      invFun := fun y =>
        have hy2 : y.1.1 ≠ g2 := fun h => y.2 (Subtype.ext h)
        have hx_a : (φ2.symm ⟨y.1.1, hy2⟩).1 ≠ aG := fun h => y.1.2 (by
          have : φ2 ⟨aG, haG_ne_f2⟩ = ⟨y.1.1, hy2⟩ := by rw [← φ2.apply_symm_apply ⟨y.1.1, hy2⟩]; exact congrArg φ2 (Subtype.ext h.symm)
          exact (congrArg Subtype.val this).symm.trans hφ2_a)
        ⟨⟨(φ2.symm ⟨y.1.1, hy2⟩).1, hx_a⟩, fun h => (φ2.symm ⟨y.1.1, hy2⟩).2 (congrArg Subtype.val h)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by change (φ2.symm (φ2 ⟨x.1.1, _⟩)).1 = x.1.1; rw [φ2.symm_apply_apply]))
      right_inv := fun y => Subtype.ext (Subtype.ext (by change (φ2 (φ2.symm ⟨y.1.1, _⟩)).1 = y.1.1; rw [φ2.apply_symm_apply]))
      map_rel_iff' := fun {x y} => φ2.map_rel_iff (a := ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩) (b := ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩) }
  -- Verify hdist3 on G - aG and H - aH!
  have hd3G : ∀ u : ({aG}ᶜ : Set (Fin n)), ¬ (G.Adj f1 u.1 ∧ G.Adj u.1 f2) := by
    rintro u ⟨h1, h2⟩
    have h1' := (IG.hadj f1 u.1).mp h1; have h2' := (IG.hadj u.1 f2).mp h2
    have hsub : insert f1 (pClosedNbhd G aG) ⊆ pClosedNbhd G u.1 := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hza
      · exact (mem_pClosedNbhd G u.1 z).mpr (Or.inr h1.symm)
      · rw [mem_pClosedNbhd_overlap IG] at hza ⊢; exact ⟨by linarith, by linarith⟩
    have hf1_not : f1 ∉ pClosedNbhd G aG := by rw [mem_pClosedNbhd_overlap IG]; push Not; intro _; linarith
    have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hf1_not] at hcard
    have ha_eq : pClosedNbhd G aG = insert aG (G.neighborFinset aG) := by ext z; simp [mem_pClosedNbhd, SimpleGraph.mem_neighborFinset]
    have hu_eq : pClosedNbhd G u.1 = insert u.1 (G.neighborFinset u.1) := by ext z; simp [mem_pClosedNbhd, SimpleGraph.mem_neighborFinset]
    rw [ha_eq, hu_eq, Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      (Finset.mem_filter.mp haGV).2] at hcard
    have := degree_le_pMaxDeg G u.1; omega
  have hd3H : ∀ u : ({aH}ᶜ : Set (Fin n)), ¬ (H.Adj g1 u.1 ∧ H.Adj u.1 g2) := by
    rintro u ⟨h1, h2⟩
    have h1' := (IH.hadj g1 u.1).mp h1; have h2' := (IH.hadj u.1 g2).mp h2
    have hsub : insert g1 (pClosedNbhd H aH) ⊆ pClosedNbhd H u.1 := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hza
      · exact (mem_pClosedNbhd H u.1 z).mpr (Or.inr h1.symm)
      · rw [mem_pClosedNbhd_overlap IH] at hza ⊢; exact ⟨by linarith, by linarith⟩
    have hg1_not : g1 ∉ pClosedNbhd H aH := by rw [mem_pClosedNbhd_overlap IH]; push Not; intro _; linarith
    have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hg1_not] at hcard
    have ha_eq : pClosedNbhd H aH = insert aH (H.neighborFinset aH) := by ext z; simp [mem_pClosedNbhd, SimpleGraph.mem_neighborFinset]
    have hu_eq : pClosedNbhd H u.1 = insert u.1 (H.neighborFinset u.1) := by ext z; simp [mem_pClosedNbhd, SimpleGraph.mem_neighborFinset]
    rw [ha_eq, hu_eq, Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      (Finset.mem_filter.mp haHV).2] at hcard
    have := degree_le_pMaxDeg H u.1; omega
  have hf1_ext : ∀ v : ({aG}ᶜ : Set (Fin n)), v ≠ f1a → IG.r f1 < IG.r v.1 := fun v hv => by
    have hv1 : v.1 ≠ f1 := fun h => hv (Subtype.ext h)
    have hnot : v.1 ∉ pF1 IG := by rw [hF1G_eq, Finset.mem_singleton]; exact hv1
    rw [mem_pF1] at hnot; push Not at hnot; obtain ⟨s, hs, hle⟩ := hnot
    rw [hVG, Finset.mem_singleton] at hs; rw [hs] at hle; linarith
  have hf2_ext : ∀ v : ({aG}ᶜ : Set (Fin n)), v ≠ f2a → IG.l v.1 < IG.l f2 := fun v hv => by
    have hv2 : v.1 ≠ f2 := fun h => hv (Subtype.ext h)
    have hnot : v.1 ∉ pF2 IG := by rw [hF2G_eq, Finset.mem_singleton]; exact hv2
    rw [mem_pF2] at hnot; push Not at hnot; obtain ⟨s, hs, hle⟩ := hnot
    rw [hVG, Finset.mem_singleton] at hs; rw [hs] at hle; linarith
  have hg1_ext : ∀ w : ({aH}ᶜ : Set (Fin n)), w ≠ g1a → IH.r g1 < IH.r w.1 := fun w hw => by
    have hw1 : w.1 ≠ g1 := fun h => hw (Subtype.ext h)
    have hnot : w.1 ∉ pF1 IH := by rw [hF1H_eq, Finset.mem_singleton]; exact hw1
    rw [mem_pF1] at hnot; push Not at hnot; obtain ⟨s, hs, hle⟩ := hnot
    rw [hVH, Finset.mem_singleton] at hs; rw [hs] at hle; linarith
  have hg2_ext : ∀ w : ({aH}ᶜ : Set (Fin n)), w ≠ g2a → IH.l w.1 < IH.l g2 := fun w hw => by
    have hw2 : w.1 ≠ g2 := fun h => hw (Subtype.ext h)
    have hnot : w.1 ∉ pF2 IH := by rw [hF2H_eq, Finset.mem_singleton]; exact hw2
    rw [mem_pF2] at hnot; push Not at hnot; obtain ⟨s, hs, hle⟩ := hnot
    rw [hVH, Finset.mem_singleton] at hs; rw [hs] at hle; linarith
  obtain ⟨ψ, hψ_1, hψ_2⟩ := reconst_case_5c_core (Fintype.card ({aG}ᶜ : Set (Fin n))) le_rfl
    (IG.induce ({aG}ᶜ : Set (Fin n))) (IH.induce ({aH}ᶜ : Set (Fin n)))
    f1a f2a g1a g2a (by change IG.r f1 < IG.l f2; linarith [IG.hlr aG]) hf1_ext hf2_ext hd3G
    (by change IH.r g1 < IH.l g2; linarith [IH.hlr aH]) hg1_ext hg2_ext hd3H φa ψ1 (Subtype.ext hφ1_f2) ψ2 (Subtype.ext hφ2_f1)
  -- Extend ψ by aG ↦ aH to G ≃g H!
  let toH : Fin n → Fin n := fun v => if h : v = aG then aH else (ψ ⟨v, h⟩).1
  let toG : Fin n → Fin n := fun w => if h : w = aH then aG else (ψ.symm ⟨w, h⟩).1
  refine ⟨{
    toFun := toH, invFun := toG
    left_inv := fun v => by
      dsimp only [toH, toG]
      by_cases h : v = aG
      · simp [h]
      · have hw : (ψ ⟨v, h⟩).1 ≠ aH := (ψ ⟨v, h⟩).2
        rw [dif_neg h, dif_neg hw]; change (ψ.symm (ψ ⟨v, h⟩)).1 = v; rw [ψ.symm_apply_apply]
    right_inv := fun w => by
      dsimp only [toH, toG]
      by_cases h : w = aH
      · simp [h]
      · have hv : (ψ.symm ⟨w, h⟩).1 ≠ aG := (ψ.symm ⟨w, h⟩).2
        rw [dif_neg h, dif_neg hv]; change (ψ (ψ.symm ⟨w, h⟩)).1 = w; rw [ψ.apply_symm_apply]
    map_rel_iff' := fun {x y} => by
      change H.Adj (toH x) (toH y) ↔ G.Adj x y; dsimp only [toH]
      by_cases hx : x = aG <;> by_cases hy : y = aG
      · subst hx; subst hy; simp
      · rw [dif_pos hx, dif_neg hy, hx]
        rw [haH_adj _ (ψ ⟨y, hy⟩).2, haG_adj y hy]
        have h1 : (ψ ⟨y, hy⟩).1 ≠ g1 ↔ y ≠ f1 := ⟨fun h heq => h (by rw [show (⟨y, hy⟩ : ({aG}ᶜ : Set (Fin n))) = f1a from Subtype.ext heq, hψ_1]),
          fun h heq => h (congrArg Subtype.val (ψ.injective ((Subtype.ext heq).trans hψ_1.symm)))⟩
        have h2 : (ψ ⟨y, hy⟩).1 ≠ g2 ↔ y ≠ f2 := ⟨fun h heq => h (by rw [show (⟨y, hy⟩ : ({aG}ᶜ : Set (Fin n))) = f2a from Subtype.ext heq, hψ_2]),
          fun h heq => h (congrArg Subtype.val (ψ.injective ((Subtype.ext heq).trans hψ_2.symm)))⟩
        exact and_congr h1 h2
      · rw [dif_neg hx, dif_pos hy, hy]
        have h1 : (ψ ⟨x, hx⟩).1 ≠ g1 ↔ x ≠ f1 := ⟨fun h heq => h (by rw [show (⟨x, hx⟩ : ({aG}ᶜ : Set (Fin n))) = f1a from Subtype.ext heq, hψ_1]),
          fun h heq => h (congrArg Subtype.val (ψ.injective ((Subtype.ext heq).trans hψ_1.symm)))⟩
        have h2 : (ψ ⟨x, hx⟩).1 ≠ g2 ↔ x ≠ f2 := ⟨fun h heq => h (by rw [show (⟨x, hx⟩ : ({aG}ᶜ : Set (Fin n))) = f2a from Subtype.ext heq, hψ_2]),
          fun h heq => h (congrArg Subtype.val (ψ.injective ((Subtype.ext heq).trans hψ_2.symm)))⟩
        have hsym := and_congr h1 h2
        rw [← haH_adj _ (ψ ⟨x, hx⟩).2, ← haG_adj x hx] at hsym
        exact ⟨fun h => (hsym.mp h.symm).symm, fun h => (hsym.mpr h.symm).symm⟩
      · simp only [dif_neg hx, dif_neg hy]; exact ψ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) }⟩

/- Reflection of a tidy interval representation: preserves PIsTidy and swaps pF1 ↔ pF2! -/
def pReflect {V : Type*} {G : SimpleGraph V} (I : PIntervalRep G) : PIntervalRep G where
  l := fun v => -I.r v
  r := fun v => -I.l v
  hlr := fun v => neg_le_neg (I.hlr v)
  hadj := fun x y => by rw [I.hadj]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

lemma pIsTidy_reflect {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (I : PIntervalRep G) (hI : PIsTidy I) : PIsTidy (pReflect I) := by
  intro v M hM hsub
  obtain ⟨⟨m1, hm1, h1⟩, ⟨m2, hm2, h2⟩⟩ := hI v M hM hsub
  exact ⟨⟨m2, hm2, neg_le_neg h2⟩, ⟨m1, hm1, neg_le_neg h1⟩⟩

lemma pF1_reflect {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (I : PIntervalRep G) : pF1 (pReflect I) = pF2 I := by
  ext v; simp only [mem_pF1, mem_pF2, pReflect]
  constructor <;> intro h s hs <;> linarith [h s hs]

lemma pF2_reflect {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (I : PIntervalRep G) : pF2 (pReflect I) = pF1 I := by
  ext v; simp only [mem_pF1, mem_pF2, pReflect]
  constructor <;> intro h s hs <;> linarith [h s hs]

/- Main theorem solving OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H2! -/
lemma solve_H2 : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H2 := by
  intro n hn G H leftG rightG hlrG hadjG hintH hconnG hconnH _ _ hdeg3 hL hR hhyp
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases hintH with ⟨leftH, rightH, hlrH, hadjH⟩
  rcases hhyp with ⟨σ, cards⟩
  let IG0 : PIntervalRep G := ⟨leftG, rightG, hlrG, hadjG⟩
  let IH0 : PIntervalRep H := ⟨leftH, rightH, hlrH, hadjH⟩
  obtain ⟨IG_raw, hIG_raw⟩ := pExists_tidy IG0
  obtain ⟨IH_raw, hIH_raw⟩ := pExists_tidy IH0
  -- Step 1: Transfer nonempty flanks from IG0 (hL, hR) to tidy IG_raw!
  have hFlanksG_raw : (pF1 IG_raw).Nonempty ∧ (pF2 IG_raw).Nonempty := by
    obtain ⟨u0, hu0⟩ := hL
    obtain ⟨w0, hw0⟩ := hR
    have hVne : (pVmax G).Nonempty := pVmax_nonempty G
    have hCne : (pCoat G (pVmax G)).Nonempty := hVne.mono (subset_pCoat G _)
    have hCconn : (G.induce (pCoat G (pVmax G) : Set (Fin n))).Connected := pCoat_connected hconnG hVne
    have hfl0 := lem_flanks_sideEqv IG0 hconnG hCne hCconn
    have hu0_coat : ∀ b ∈ pCoat G (pVmax G), IG0.r u0 < IG0.l b := by
      intro b hb
      obtain ⟨_, L, hne, hL', hhd, hlt, hbL⟩ := Finset.mem_filter.mp hb
      have hbd := lem_induced_path_maxdeg IG0 hne hL' hhd hlt hbL
      have h1 := hu0 (L.head hne) (fun t => by have := (mem_pVmax_iff G _).mp hhd t; exact this)
      have h2 := hu0 (L.getLast hne) (fun t => by have := (mem_pVmax_iff G _).mp hlt t; exact this)
      have hmin : IG0.r u0 < min (IG0.l (L.head hne)) (IG0.l (L.getLast hne)) := lt_min h1 h2
      linarith [hbd.1]
    have hw0_coat : ∀ b ∈ pCoat G (pVmax G), IG0.r b < IG0.l w0 := by
      intro b hb
      obtain ⟨_, L, hne, hL', hhd, hlt, hbL⟩ := Finset.mem_filter.mp hb
      have hbd := lem_induced_path_maxdeg IG0 hne hL' hhd hlt hbL
      have h1 := hw0 (L.head hne) (fun t => by have := (mem_pVmax_iff G _).mp hhd t; exact this)
      have h2 := hw0 (L.getLast hne) (fun t => by have := (mem_pVmax_iff G _).mp hlt t; exact this)
      have hmax : max (IG0.r (L.head hne)) (IG0.r (L.getLast hne)) < IG0.l w0 := max_lt h1 h2
      linarith [hbd.2]
    have hu0_fl : u0 ∈ pFlankVerts G := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [pBulk, pClosedNbhdSet_pSpan]
      exact (hfl0.1 u0).mpr (Or.inl (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hu0_coat))
    have hw0_fl : w0 ∈ pFlankVerts G := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [pBulk, pClosedNbhdSet_pSpan]
      exact (hfl0.1 w0).mpr (Or.inr (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw0_coat))
    have hnot_eqv : ¬ pSideEqv G (pBulk G) u0 w0 := by
      have h1 : ¬ pSideEqv G (pCoat G (pVmax G)) u0 w0 := by
        obtain ⟨s0, hs0⟩ := hVne
        exact hfl0.2.2.2 ⟨s0, subset_pCoat G _ hs0, by rw [(Finset.mem_filter.mp hs0).2]; omega⟩
          u0 (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hu0_coat)
          w0 (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw0_coat)
      intro heq; apply h1
      have hstep : ∀ a b : Fin n, pSimStep G (pBulk G) a b → pSimStep G (pCoat G (pVmax G)) a b := fun a b h => by
        simpa only [pSimStep, pBulk, pClosedNbhdSet_pSpan] using h
      have htr : ∀ a b : Fin n, pSideEqv G (pBulk G) a b → pSideEqv G (pCoat G (pVmax G)) a b := by
        intro a b h; induction h with
        | rel _ _ hr => exact Relation.EqvGen.rel _ _ (hstep _ _ hr)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      exact htr u0 w0 heq
    have hfl_t := pBulk_flanks_of_tidy IG_raw hIG_raw hconnG
    rw [hfl_t.1, Finset.mem_union] at hu0_fl hw0_fl
    rcases hu0_fl with hu1 | hu2 <;> rcases hw0_fl with hw1 | hw2
    · exact (hnot_eqv (hfl_t.2.2.1 u0 hu1 w0 hw1)).elim
    · exact ⟨⟨u0, hu1⟩, ⟨w0, hw2⟩⟩
    · exact ⟨⟨w0, hw1⟩, ⟨u0, hu2⟩⟩
    · exact (hnot_eqv (hfl_t.2.2.2.1 u0 hu2 w0 hw2)).elim
  have hmax3 : 3 ≤ pMaxDeg G := by
    obtain ⟨v, hv⟩ := hdeg3; exact le_trans hv (degree_le_pMaxDeg G v)
  -- Step 2: WLOG reflect IG_raw and IH_raw so |pF1 IG| <= |pF2 IG| and |pF1 IG| = |pF1 IH| ∧ |pF2 IG| = |pF2 IH|!
  obtain ⟨IG, hIG, hF1G, hF2G, hle12⟩ :
      ∃ IG : PIntervalRep G, PIsTidy IG ∧ (pF1 IG).Nonempty ∧ (pF2 IG).Nonempty ∧ (pF1 IG).card ≤ (pF2 IG).card := by
    by_cases hle : (pF1 IG_raw).card ≤ (pF2 IG_raw).card
    · exact ⟨IG_raw, hIG_raw, hFlanksG_raw.1, hFlanksG_raw.2, hle⟩
    · exact ⟨pReflect IG_raw, pIsTidy_reflect IG_raw hIG_raw,
        pF1_reflect IG_raw ▸ hFlanksG_raw.2, pF2_reflect IG_raw ▸ hFlanksG_raw.1,
        by rw [pF1_reflect, pF2_reflect]; omega⟩
  have hEs2 := lem_E_and_sizes hn IG hIG IH_raw hIH_raw hconnG hconnH hmax3 hF1G hF2G σ cards
  obtain ⟨IH, hIH, hF1H, hF2H, h1eq, h2eq⟩ :
      ∃ IH : PIntervalRep H, PIsTidy IH ∧ (pF1 IH).Nonempty ∧ (pF2 IH).Nonempty ∧
        (pF1 IG).card = (pF1 IH).card ∧ (pF2 IG).card = (pF2 IH).card := by
    have hpos1 : 0 < (pF1 IG).card := Finset.card_pos.mpr hF1G
    have hpos2 : 0 < (pF2 IG).card := Finset.card_pos.mpr hF2G
    rcases hEs2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨IH_raw, hIH_raw, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), h1, h2⟩
    · exact ⟨pReflect IH_raw, pIsTidy_reflect IH_raw hIH_raw,
        Finset.card_pos.mp (by rw [pF1_reflect]; omega), Finset.card_pos.mp (by rw [pF2_reflect]; omega),
        by rw [pF1_reflect]; exact h1, by rw [pF2_reflect]; exact h2⟩
  have hE_iff : ∀ v : Fin n, v ∈ pE G ↔ σ v ∈ pE H := hEs2.1
  -- Step 3: Cases 1, 2, 3!
  by_cases h123 : 2 ≤ (pF1 IG).card ∨ 3 ≤ (pF2 IG).card
  · exact reconst_cases_1_2_3 hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H σ hE_iff h1eq h2eq hle12 h123 cards
  -- Now |pF1 IG| = 1 and |pF2 IG| ∈ {1, 2}!
  push Not at h123
  have hF1G_card1 : (pF1 IG).card = 1 := by have := Finset.card_pos.mpr hF1G; omega
  have hF1H_card1 : (pF1 IH).card = 1 := by omega
  have hF2G_le2 : (pF2 IG).card ≤ 2 := by omega
  have hF2H_le2 : (pF2 IH).card ≤ 2 := by omega
  have hdeg := kelly_degrees_eq (by omega) G H σ cards
  have hmax_eq : pMaxDeg G = pMaxDeg H := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := pVmax_nonempty G; rw [← (Finset.mem_filter.mp hs).2, hdeg s]; exact degree_le_pMaxDeg H (σ s)
    · obtain ⟨s, hs⟩ := pVmax_nonempty H; have := hdeg (σ.symm s); rw [σ.apply_symm_apply] at this
      rw [← (Finset.mem_filter.mp hs).2, ← this]; exact degree_le_pMaxDeg G (σ.symm s)
  have hVcard_eq : (pVmax G).card = (pVmax H).card := by
    refine Finset.card_bij (fun s _ => σ s) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro s hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hdeg s, (Finset.mem_filter.mp hs).2, hmax_eq]⟩
    · intro w hw; refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply w⟩
      have := hdeg (σ.symm w); rw [σ.apply_symm_apply] at this; rw [this, (Finset.mem_filter.mp hw).2, hmax_eq]
  -- Check twin-class equivalence between pVmax G and pVmax H via any card in pE G!
  obtain ⟨vE, hvEF1, hvEG, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
  have hvEH : σ vE ∈ pE H := (hE_iff vE).mp hvEG
  have htw_iff : (∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t) ↔
      (∃ s ∈ pVmax H, ∃ t ∈ pVmax H, pClosedNbhd H s ≠ pClosedNbhd H t) := by
    rcases cards vE with ⟨φE⟩
    have hiiiG := lem_connected_vmaxdeg_iii (by omega) vE (pE_subset_flanks G hvEG)
    have hiiiH := lem_connected_vmaxdeg_iii (by omega) (σ vE) (pE_subset_flanks H hvEH)
    have hnaG : ∀ s ∈ pVmax G, ¬ G.Adj vE s ∧ s ≠ vE := fun s hs => by
      have hnot : vE ∉ pClosedNbhdSet G (pBulk G) := (Finset.mem_sdiff.mp (pE_subset_flanks G hvEG)).2
      have hsB : s ∈ pBulk G := pCoat_subset_pSpan G _ (subset_pCoat G _ hs)
      exact ⟨fun ha => hnot (Finset.mem_biUnion.mpr ⟨s, hsB, (mem_pClosedNbhd G s vE).mpr (Or.inr ha.symm)⟩),
        fun heq => hnot (Finset.mem_biUnion.mpr ⟨s, hsB, (mem_pClosedNbhd G s vE).mpr (Or.inl heq.symm)⟩)⟩
    have hnaH : ∀ s ∈ pVmax H, ¬ H.Adj (σ vE) s ∧ s ≠ σ vE := fun s hs => by
      have hnot : σ vE ∉ pClosedNbhdSet H (pBulk H) := (Finset.mem_sdiff.mp (pE_subset_flanks H hvEH)).2
      have hsB : s ∈ pBulk H := pCoat_subset_pSpan H _ (subset_pCoat H _ hs)
      exact ⟨fun ha => hnot (Finset.mem_biUnion.mpr ⟨s, hsB, (mem_pClosedNbhd H s (σ vE)).mpr (Or.inr ha.symm)⟩),
        fun heq => hnot (Finset.mem_biUnion.mpr ⟨s, hsB, (mem_pClosedNbhd H s (σ vE)).mpr (Or.inl heq.symm)⟩)⟩
    have hcnG : ∀ (s t : ({vE}ᶜ : Set (Fin n))), s.1 ∈ pVmax G → t.1 ∈ pVmax G →
        (pClosedNbhd G s.1 = pClosedNbhd G t.1 ↔ pClosedNbhd (G.induce ({vE}ᶜ : Set (Fin n))) s = pClosedNbhd (G.induce ({vE}ᶜ : Set (Fin n))) t) := by
      intro s t hs ht; constructor
      · intro heq; ext z; simp only [mem_pClosedNbhd]
        have hmem : z.1 ∈ pClosedNbhd G s.1 ↔ z.1 ∈ pClosedNbhd G t.1 := by rw [heq]
        simp only [mem_pClosedNbhd] at hmem; simp only [Subtype.ext_iff]; exact hmem
      · intro heq; ext z
        by_cases hz : z = vE
        · subst hz; simp only [mem_pClosedNbhd]
          exact iff_of_false (fun h => h.elim (hnaG s.1 hs).2.symm (fun ha => (hnaG s.1 hs).1 ha.symm))
            (fun h => h.elim (hnaG t.1 ht).2.symm (fun ha => (hnaG t.1 ht).1 ha.symm))
        · have hmem : (⟨z, hz⟩ : ({vE}ᶜ : Set (Fin n))) ∈ pClosedNbhd (G.induce ({vE}ᶜ : Set (Fin n))) s ↔
              ⟨z, hz⟩ ∈ pClosedNbhd (G.induce ({vE}ᶜ : Set (Fin n))) t := by rw [heq]
          simp only [mem_pClosedNbhd, Subtype.ext_iff] at hmem ⊢; exact hmem
    have hcnH : ∀ (s t : ({σ vE}ᶜ : Set (Fin n))), s.1 ∈ pVmax H → t.1 ∈ pVmax H →
        (pClosedNbhd H s.1 = pClosedNbhd H t.1 ↔ pClosedNbhd (H.induce ({σ vE}ᶜ : Set (Fin n))) s = pClosedNbhd (H.induce ({σ vE}ᶜ : Set (Fin n))) t) := by
      intro s t hs ht; constructor
      · intro heq; ext z; simp only [mem_pClosedNbhd]
        have hmem : z.1 ∈ pClosedNbhd H s.1 ↔ z.1 ∈ pClosedNbhd H t.1 := by rw [heq]
        simp only [mem_pClosedNbhd] at hmem; simp only [Subtype.ext_iff]; exact hmem
      · intro heq; ext z
        by_cases hz : z = σ vE
        · subst hz; simp only [mem_pClosedNbhd]
          exact iff_of_false (fun h => h.elim (hnaH s.1 hs).2.symm (fun ha => (hnaH s.1 hs).1 ha.symm))
            (fun h => h.elim (hnaH t.1 ht).2.symm (fun ha => (hnaH t.1 ht).1 ha.symm))
        · have hmem : (⟨z, hz⟩ : ({σ vE}ᶜ : Set (Fin n))) ∈ pClosedNbhd (H.induce ({σ vE}ᶜ : Set (Fin n))) s ↔
              ⟨z, hz⟩ ∈ pClosedNbhd (H.induce ({σ vE}ᶜ : Set (Fin n))) t := by rw [heq]
          simp only [mem_pClosedNbhd, Subtype.ext_iff] at hmem ⊢; exact hmem
    constructor
    · rintro ⟨s, hs, t, ht, hne⟩
      let s' : ({vE}ᶜ : Set (Fin n)) := ⟨s, (hnaG s hs).2⟩
      let t' : ({vE}ᶜ : Set (Fin n)) := ⟨t, (hnaG t ht).2⟩
      have hsH : (φE s').1 ∈ pVmax H := (hiiiH.2.1 _).mp ((mem_pVmax_iso φE s').mp ((hiiiG.2.1 s').mpr hs))
      have htH : (φE t').1 ∈ pVmax H := (hiiiH.2.1 _).mp ((mem_pVmax_iso φE t').mp ((hiiiG.2.1 t').mpr ht))
      refine ⟨(φE s').1, hsH, (φE t').1, htH, fun heq => hne ((hcnG s' t' hs ht).mpr ?_)⟩
      have heq' := (hcnH (φE s') (φE t') hsH htH).mp heq
      ext z; have hmem : φE z ∈ pClosedNbhd (H.induce ({σ vE}ᶜ : Set (Fin n))) (φE s') ↔
          φE z ∈ pClosedNbhd (H.induce ({σ vE}ᶜ : Set (Fin n))) (φE t') := by rw [heq']
      simp only [mem_pClosedNbhd, φE.injective.eq_iff, φE.map_rel_iff] at hmem ⊢; exact hmem
    · rintro ⟨s, hs, t, ht, hne⟩
      let s' : ({σ vE}ᶜ : Set (Fin n)) := ⟨s, (hnaH s hs).2⟩
      let t' : ({σ vE}ᶜ : Set (Fin n)) := ⟨t, (hnaH t ht).2⟩
      have hsG : (φE.symm s').1 ∈ pVmax G := (hiiiG.2.1 _).mp ((mem_pVmax_iso φE.symm s').mp ((hiiiH.2.1 s').mpr hs))
      have htG : (φE.symm t').1 ∈ pVmax G := (hiiiG.2.1 _).mp ((mem_pVmax_iso φE.symm t').mp ((hiiiH.2.1 t').mpr ht))
      refine ⟨(φE.symm s').1, hsG, (φE.symm t').1, htG, fun heq => hne ((hcnH s' t' hs ht).mpr ?_)⟩
      have heq' := (hcnG (φE.symm s') (φE.symm t') hsG htG).mp heq
      ext z; have hmem : φE.symm z ∈ pClosedNbhd (G.induce ({vE}ᶜ : Set (Fin n))) (φE.symm s') ↔
          φE.symm z ∈ pClosedNbhd (G.induce ({vE}ᶜ : Set (Fin n))) (φE.symm t') := by rw [heq']
      simp only [mem_pClosedNbhd, φE.symm.injective.eq_iff, φE.symm.map_rel_iff] at hmem ⊢; exact hmem
  -- Step 4: Cases 4a / 5a (single twin class of size >= 2)!
  by_cases htw2G : ∃ s ∈ pVmax G, ∃ t ∈ pVmax G, pClosedNbhd G s ≠ pClosedNbhd G t
  swap
  · by_cases hVge2 : 2 ≤ (pVmax G).card
    · have htw1G : ∀ s ∈ pVmax G, ∀ t ∈ pVmax G, pClosedNbhd G s = pClosedNbhd G t := by
        intro s hs t ht; by_contra h; exact htw2G ⟨s, hs, t, ht, h⟩
      have htw1H : ∀ s ∈ pVmax H, ∀ t ∈ pVmax H, pClosedNbhd H s = pClosedNbhd H t := by
        intro s hs t ht; by_contra h; exact htw2G (htw_iff.mpr ⟨s, hs, t, ht, h⟩)
      exact reconst_of_single_twin_class hn IG hIG IH hIH hconnG hconnH hF1G hF2G hF1H hF2H
        (by omega) hF2G_le2 (by omega) hF2H_le2 hVge2 htw1G htw1H σ cards
    · -- |pVmax G| = 1 and |pVmax H| = 1 ⇒ Cases 4c and 5c!
      have hVG1 : (pVmax G).card = 1 := by have := Finset.card_pos.mpr (pVmax_nonempty G); omega
      have hVH1 : (pVmax H).card = 1 := by omega
      obtain ⟨aG, hVG⟩ := Finset.card_eq_one.mp hVG1
      obtain ⟨aH, hVH⟩ := Finset.card_eq_one.mp hVH1
      obtain ⟨f1, hF1G_eq⟩ := Finset.card_eq_one.mp hF1G_card1
      obtain ⟨g1, hF1H_eq⟩ := Finset.card_eq_one.mp hF1H_card1
      by_cases hF2_1 : (pF2 IG).card = 1
      · -- Case 5c!
        obtain ⟨f2, hF2G_eq⟩ := Finset.card_eq_one.mp hF2_1
        obtain ⟨g2, hF2H_eq⟩ := Finset.card_eq_one.mp (by omega : (pF2 IH).card = 1)
        have hf1E : f1 ∈ pE G := by
          obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
          rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
        have hf2E : f2 ∈ pE G := by
          obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
          rw [hF2G_eq, Finset.mem_singleton] at hv2; subst v; exact hvE
        have hflH := pBulk_flanks_of_tidy IH hIH hconnH
        have hσf1_fl : σ f1 = g1 ∨ σ f1 = g2 := by
          have := pE_subset_flanks H ((hE_iff f1).mp hf1E)
          rwa [hflH.1, hF1H_eq, hF2H_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at this
        have hσf2_fl : σ f2 = g1 ∨ σ f2 = g2 := by
          have := pE_subset_flanks H ((hE_iff f2).mp hf2E)
          rwa [hflH.1, hF1H_eq, hF2H_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at this
        have hf12_ne : f1 ≠ f2 := by
          have := Finset.disjoint_left.mp (pBulk_flanks_of_tidy IG hIG hconnG).2.1
          intro h; exact this (hF1G_eq.symm ▸ Finset.mem_singleton_self f1) (h ▸ hF2G_eq.symm ▸ Finset.mem_singleton_self f2)
        rcases hσf1_fl with h1 | h1
        · have h2 : σ f2 = g2 := hσf2_fl.resolve_left (fun h => hf12_ne (σ.injective (h1.trans h.symm)))
          exact reconst_case_5c hn IG hIG IH hIH hconnG hconnH hVG hVH hF1G_eq hF2G_eq hF1H_eq hF2H_eq σ h1 h2 cards
        · have h2 : σ f2 = g1 := hσf2_fl.resolve_right (fun h => hf12_ne (σ.injective (h1.trans h.symm)))
          exact reconst_case_5c hn IG hIG (pReflect IH) (pIsTidy_reflect IH hIH) hconnG hconnH hVG hVH
            hF1G_eq hF2G_eq (by rw [pF1_reflect, hF2H_eq]) (by rw [pF2_reflect, hF1H_eq]) σ h1 h2 cards
      · -- Case 4c! (|F1| = 1, |F2| = 2)
        have hF2G_2 : (pF2 IG).card = 2 := by omega
        have hF2H_2 : (pF2 IH).card = 2 := by omega
        obtain ⟨f2', hf2'_mem, hf2'_E, hf2'_sub⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
        obtain ⟨g2'_0, hg2'_0_mem, hg2'_0_E, hg2'_0_sub⟩ := pE_simplicial_right (by omega) IH hIH hconnH hF2H
        obtain ⟨f2, hf2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hf2'_mem, hF2G_2])
        obtain ⟨g2_0, hg2_0_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hg2'_0_mem, hF2H_2])
        have hfne : f2 ≠ f2' := (Finset.mem_erase.mp (hf2_eq.symm ▸ Finset.mem_singleton_self f2)).1
        have hgne0 : g2_0 ≠ g2'_0 := (Finset.mem_erase.mp (hg2_0_eq.symm ▸ Finset.mem_singleton_self g2_0)).1
        have hF2G_eq : pF2 IG = {f2, f2'} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h : x = f2'; simp [h, hf2'_mem]
          have := Finset.mem_erase (a := x) (b := f2') (s := pF2 IG); rw [hf2_eq, Finset.mem_singleton] at this
          exact ⟨fun hx => Or.inl (this.mpr ⟨h, hx⟩), fun hx => (this.mp (hx.resolve_right h)).2⟩
        have hF2H_eq0 : pF2 IH = {g2_0, g2'_0} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h : x = g2'_0; simp [h, hg2'_0_mem]
          have := Finset.mem_erase (a := x) (b := g2'_0) (s := pF2 IH); rw [hg2_0_eq, Finset.mem_singleton] at this
          exact ⟨fun hx => Or.inl (this.mpr ⟨h, hx⟩), fun hx => (this.mp (hx.resolve_right h)).2⟩
        have hsubG : ∀ u : Fin n, u ≠ f2 → G.Adj f2' u → G.Adj f2 u := by
          intro u hu2 ha
          have huN : u ∈ pClosedNbhdSet G (pBulk G) := by
            by_contra hnot
            have huF : u ∈ pFlankVerts G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [(pBulk_flanks_of_tidy IG hIG hconnG).1, hF1G_eq, hF2G_eq] at huF
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at huF
            rcases huF with hu1 | hu2' | hu2''
            · rw [hu1] at ha; obtain ⟨s, hs⟩ := pVmax_nonempty G
              have h1 := (mem_pF1 IG f1).mp (hF1G_eq.symm ▸ Finset.mem_singleton_self f1) s hs
              have h2 := (mem_pF2 IG f2').mp hf2'_mem s hs; have := (IG.hadj f2' f1).mp ha; linarith [IG.hlr s]
            · exact hu2 hu2'
            · rw [hu2''] at ha; exact G.loopless.irrefl f2' ha
          exact hf2'_sub f2 (hF2G_eq.symm ▸ Finset.mem_insert_self f2 {f2'}) u huN ha
        have hsubH0 : ∀ w : Fin n, w ≠ g2_0 → H.Adj g2'_0 w → H.Adj g2_0 w := by
          intro w hw2 ha
          have hwN : w ∈ pClosedNbhdSet H (pBulk H) := by
            by_contra hnot
            have hwF : w ∈ pFlankVerts H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [(pBulk_flanks_of_tidy IH hIH hconnH).1, hF1H_eq, hF2H_eq0] at hwF
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hwF
            rcases hwF with hw1 | hw2' | hw2''
            · rw [hw1] at ha; obtain ⟨s, hs⟩ := pVmax_nonempty H
              have h1 := (mem_pF1 IH g1).mp (hF1H_eq.symm ▸ Finset.mem_singleton_self g1) s hs
              have h2 := (mem_pF2 IH g2'_0).mp hg2'_0_mem s hs; have := (IH.hadj g2'_0 g1).mp ha; linarith [IH.hlr s]
            · exact hw2 hw2'
            · rw [hw2''] at ha; exact H.loopless.irrefl g2'_0 ha
          exact hg2'_0_sub g2_0 (hF2H_eq0.symm ▸ Finset.mem_insert_self g2_0 {g2'_0}) w hwN ha
        -- Show σ f1 = g1!
        have hf1E : f1 ∈ pE G := by
          obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
          rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
        have hσf1 : σ f1 = g1 := by
          have hσ1_fl := pE_subset_flanks H ((hE_iff f1).mp hf1E)
          rw [(pBulk_flanks_of_tidy IH hIH hconnH).1, hF1H_eq] at hσ1_fl
          rcases Finset.mem_union.mp hσ1_fl with h1 | h2
          · exact Finset.mem_singleton.mp h1
          · exfalso
            rcases cards f1 with ⟨φ1⟩
            have hfvG := flanks_of_card_in_pE (by omega) IG hIG hconnG hf1E
            have hfvH := flanks_of_card_in_pE (by omega) IH hIH hconnH ((hE_iff f1).mp hf1E)
            -- In G - f1, all flank vertices lie in F2G (hence pairwise pSideEqv), while in H - σ f1, g1 and the other vertex of F2H are NOT pSideEqv!
            have hcard2 : (Finset.univ.filter (fun y : ({σ f1}ᶜ : Set (Fin n)) => y.1 ∈ pF2 IH)).card = 1 := by
              have := hfvH.2.2.2.2.2.2; rw [Finset.card_erase_of_mem h2, hF2H_2] at this; exact this
            obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : ({σ f1}ᶜ : Set (Fin n)) => y.1 ∈ pF2 IH)).card)
            have hg1_ne : g1 ≠ σ f1 := fun h =>
              Finset.disjoint_left.mp (pBulk_flanks_of_tidy IH hIH hconnH).2.1 (hF1H_eq.symm ▸ Finset.mem_singleton_self g1) (h ▸ h2)
            have hy1 : (⟨g1, hg1_ne⟩ : ({σ f1}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun y : ({σ f1}ᶜ : Set (Fin n)) => y.1 ∈ pF1 IH) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF1H_eq.symm ▸ Finset.mem_singleton_self g1⟩
            have hnot_eqvH := hfvH.2.2.2.2.1 ⟨g1, hg1_ne⟩ hy1 y2 hy2
            have hx1 : φ1.symm ⟨g1, hg1_ne⟩ ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
              (mem_pFlankVerts_iso φ1.symm _).mp (hfvH.1.symm ▸ Finset.mem_union_left _ hy1)
            have hx2 : φ1.symm y2 ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
              (mem_pFlankVerts_iso φ1.symm _).mp (hfvH.1.symm ▸ Finset.mem_union_right _ hy2)
            have hF1v_empty : ∀ x : ({f1}ᶜ : Set (Fin n)), x ∉ Finset.univ.filter (fun x : ({f1}ᶜ : Set (Fin n)) => x.1 ∈ pF1 IG) := by
              intro x hx; have := (Finset.mem_filter.mp hx).2; rw [hF1G_eq, Finset.mem_singleton] at this; exact x.2 this
            rw [hfvG.1, Finset.mem_union] at hx1 hx2
            have hx1' := hx1.resolve_left (hF1v_empty _)
            have hx2' := hx2.resolve_left (hF1v_empty _)
            have heqvG := hfvG.2.2.2.1 _ hx1' _ hx2'
            exact hnot_eqvH (by
              have h := (pSideEqv_iso φ1 (pBulk _) (φ1.symm ⟨g1, hg1_ne⟩) (φ1.symm y2)).mp heqvG
              rw [pBulk_image_iso φ1, φ1.apply_symm_apply, φ1.apply_symm_apply] at h; exact h)
        -- Align (g2, g2') so σ f2' = g2' while keeping hsubH and hg2'E!
        have hσf2'_fl : σ f2' = g2_0 ∨ σ f2' = g2'_0 := by
          have hmem := pE_subset_flanks H ((hE_iff f2').mp hf2'_E)
          rw [(pBulk_flanks_of_tidy IH hIH hconnH).1, hF1H_eq, hF2H_eq0, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_singleton] at hmem
          have hne1 : σ f2' ≠ g1 := fun h => by
            have heq := σ.injective (h.trans hσf1.symm)
            exact Finset.disjoint_left.mp (pBulk_flanks_of_tidy IG hIG hconnG).2.1 (hF1G_eq.symm ▸ Finset.mem_singleton_self f1) (heq ▸ hf2'_mem)
          exact hmem.resolve_left hne1
        rcases hσf2'_fl with hswap | hok
        · -- σ f2' = g2_0 ⇒ g2_0 ∈ pE H ⇒ f2 ∈ pE G and σ f2 = g2'_0 ⇒ deg(g2_0) = deg(g2'_0) ⇒ swap g2_0 ↔ g2'_0!
          have hg2_0_E : g2_0 ∈ pE H := hswap ▸ (hE_iff f2').mp hf2'_E
          have hσf2 : σ f2 = g2'_0 := by
            have hpre := (hE_iff (σ.symm g2'_0)).mpr (by simpa using hg2'_0_E)
            have hmem := pE_subset_flanks G hpre
            rw [(pBulk_flanks_of_tidy IG hIG hconnG).1, hF1G_eq, hF2G_eq, Finset.mem_union, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hmem
            have hne1 : σ.symm g2'_0 ≠ f1 := fun h => hgne0 (by
              have : g2'_0 = g1 := by rw [← hσf1, ← h, σ.apply_symm_apply]
              exfalso; exact Finset.disjoint_left.mp (pBulk_flanks_of_tidy IH hIH hconnH).2.1
                (hF1H_eq.symm ▸ Finset.mem_singleton_self g1) (this ▸ hg2'_0_mem))
            have hne2' : σ.symm g2'_0 ≠ f2' := fun h => hgne0 (by have heq2 : g2'_0 = g2_0 := (by rw [← hswap, ← h, σ.apply_symm_apply]); exact heq2.symm)
            have heq : σ.symm g2'_0 = f2 := (hmem.resolve_left hne1).resolve_right hne2'
            rw [← heq, σ.apply_symm_apply]
          have hdeg_leG : G.degree f2' ≤ G.degree f2 := by
            have hsub : (G.neighborFinset f2').erase f2 ⊆ (G.neighborFinset f2).erase f2' := by
              intro u hu; obtain ⟨hu2, huN⟩ := Finset.mem_erase.mp hu
              have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ha).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubG u hu2 ha)⟩
            have hle := Finset.card_le_card hsub
            by_cases ha : G.Adj f2 f2'
            · have hp1 : 1 ≤ G.degree f2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨f2', (SimpleGraph.mem_neighborFinset _ _ _).mpr ha⟩
              have hp2 : 1 ≤ G.degree f2' := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨f2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm⟩
              rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
            · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                  Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
          have hdeg_leH : H.degree g2'_0 ≤ H.degree g2_0 := by
            have hsub : (H.neighborFinset g2'_0).erase g2_0 ⊆ (H.neighborFinset g2_0).erase g2'_0 := by
              intro w hw; obtain ⟨hw2, hwN⟩ := Finset.mem_erase.mp hw
              have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
              exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH0 w hw2 ha)⟩
            have hle := Finset.card_le_card hsub
            by_cases ha : H.Adj g2_0 g2'_0
            · have hp1 : 1 ≤ H.degree g2_0 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨g2'_0, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha⟩
              have hp2 : 1 ≤ H.degree g2'_0 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨g2_0, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm⟩
              rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
            · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                  Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
          have hdeg_eqH : H.degree g2_0 = H.degree g2'_0 := by
            have h1 := hdeg f2'; rw [hswap] at h1; have h2 := hdeg f2; rw [hσf2] at h2; omega
          have hsubH_sw : ∀ w : Fin n, w ≠ g2'_0 → H.Adj g2_0 w → H.Adj g2'_0 w := by
            have hsub : (H.neighborFinset g2'_0).erase g2_0 ⊆ (H.neighborFinset g2_0).erase g2'_0 := by
              intro w hw; obtain ⟨hw2, hwN⟩ := Finset.mem_erase.mp hw
              have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
              exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH0 w hw2 ha)⟩
            have hcard : ((H.neighborFinset g2_0).erase g2'_0).card ≤ ((H.neighborFinset g2'_0).erase g2_0).card := by
              by_cases ha : H.Adj g2_0 g2'_0
              · rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                    Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
              · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                    Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
            have heq := Finset.eq_of_subset_of_card_le hsub hcard
            intro w hw2 ha
            have hw : w ∈ (H.neighborFinset g2'_0).erase g2_0 := heq.symm ▸ Finset.mem_erase.mpr ⟨hw2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha⟩
            exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw).2
          have hF2H_sw : pF2 IH = {g2'_0, g2_0} := by rw [hF2H_eq0]; exact Finset.pair_comm g2_0 g2'_0
          exact reconst_case_4c hn IG hIG IH hIH hconnG hconnH hfne hgne0.symm hVG hVH hF1G_eq hF2G_eq hF1H_eq hF2H_sw
            hsubG hsubH_sw hf2'_E hg2_0_E σ hσf1 hswap cards
        · exact reconst_case_4c hn IG hIG IH hIH hconnG hconnH hfne hgne0 hVG hVH hF1G_eq hF2G_eq hF1H_eq hF2H_eq0
            hsubG hsubH0 hf2'_E hg2'_0_E σ hσf1 hok cards
  · -- >= 2 twin classes in pVmax G (and hence in pVmax H) ⇒ Cases 4b and 5b!
    have htw2H := htw_iff.mp htw2G
    obtain ⟨f1, hF1G_eq⟩ := Finset.card_eq_one.mp hF1G_card1
    obtain ⟨g1, hF1H_eq⟩ := Finset.card_eq_one.mp hF1H_card1
    by_cases hF2_1 : (pF2 IG).card = 1
    · -- Case 5b!
      obtain ⟨f2, hF2G_eq⟩ := Finset.card_eq_one.mp hF2_1
      obtain ⟨g2, hF2H_eq⟩ := Finset.card_eq_one.mp (by omega : (pF2 IH).card = 1)
      have hf1E : f1 ∈ pE G := by
        obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
        rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
      have hf2E : f2 ∈ pE G := by
        obtain ⟨v, hv2, hvE, _⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
        rw [hF2G_eq, Finset.mem_singleton] at hv2; subst v; exact hvE
      have hflH := pBulk_flanks_of_tidy IH hIH hconnH
      have hσf1_fl : σ f1 = g1 ∨ σ f1 = g2 := by
        have := pE_subset_flanks H ((hE_iff f1).mp hf1E)
        rwa [hflH.1, hF1H_eq, hF2H_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at this
      have hσf2_fl : σ f2 = g1 ∨ σ f2 = g2 := by
        have := pE_subset_flanks H ((hE_iff f2).mp hf2E)
        rwa [hflH.1, hF1H_eq, hF2H_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at this
      have hf12_ne : f1 ≠ f2 := by
        have := Finset.disjoint_left.mp (pBulk_flanks_of_tidy IG hIG hconnG).2.1
        intro h; exact this (hF1G_eq.symm ▸ Finset.mem_singleton_self f1) (h ▸ hF2G_eq.symm ▸ Finset.mem_singleton_self f2)
      rcases hσf1_fl with h1 | h1
      · have h2 : σ f2 = g2 := hσf2_fl.resolve_left (fun h => hf12_ne (σ.injective (h1.trans h.symm)))
        exact reconst_case_5b hn IG hIG IH hIH hconnG hconnH hF1G_eq hF2G_eq hF1H_eq hF2H_eq htw2G htw2H σ h1 h2 cards
      · have h2 : σ f2 = g1 := hσf2_fl.resolve_right (fun h => hf12_ne (σ.injective (h1.trans h.symm)))
        exact reconst_case_5b hn IG hIG (pReflect IH) (pIsTidy_reflect IH hIH) hconnG hconnH
          hF1G_eq hF2G_eq (by rw [pF1_reflect, hF2H_eq]) (by rw [pF2_reflect, hF1H_eq]) htw2G htw2H σ h1 h2 cards
    · -- Case 4b! (|F1| = 1, |F2| = 2)
      have hF2G_2 : (pF2 IG).card = 2 := by omega
      have hF2H_2 : (pF2 IH).card = 2 := by omega
      obtain ⟨f2', hf2'_mem, hf2'_E, hf2'_sub⟩ := pE_simplicial_right (by omega) IG hIG hconnG hF2G
      obtain ⟨g2'_0, hg2'_0_mem, hg2'_0_E, hg2'_0_sub⟩ := pE_simplicial_right (by omega) IH hIH hconnH hF2H
      obtain ⟨f2, hf2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hf2'_mem, hF2G_2])
      obtain ⟨g2_0, hg2_0_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hg2'_0_mem, hF2H_2])
      have hfne : f2 ≠ f2' := (Finset.mem_erase.mp (hf2_eq.symm ▸ Finset.mem_singleton_self f2)).1
      have hgne0 : g2_0 ≠ g2'_0 := (Finset.mem_erase.mp (hg2_0_eq.symm ▸ Finset.mem_singleton_self g2_0)).1
      have hF2G_eq : pF2 IG = {f2, f2'} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h : x = f2'; simp [h, hf2'_mem]
        have := Finset.mem_erase (a := x) (b := f2') (s := pF2 IG); rw [hf2_eq, Finset.mem_singleton] at this
        exact ⟨fun hx => Or.inl (this.mpr ⟨h, hx⟩), fun hx => (this.mp (hx.resolve_right h)).2⟩
      have hF2H_eq0 : pF2 IH = {g2_0, g2'_0} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h : x = g2'_0; simp [h, hg2'_0_mem]
        have := Finset.mem_erase (a := x) (b := g2'_0) (s := pF2 IH); rw [hg2_0_eq, Finset.mem_singleton] at this
        exact ⟨fun hx => Or.inl (this.mpr ⟨h, hx⟩), fun hx => (this.mp (hx.resolve_right h)).2⟩
      have hsubG : ∀ u : Fin n, u ≠ f2 → G.Adj f2' u → G.Adj f2 u := by
        intro u hu2 ha
        have huN : u ∈ pClosedNbhdSet G (pBulk G) := by
          by_contra hnot
          have huF : u ∈ pFlankVerts G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [(pBulk_flanks_of_tidy IG hIG hconnG).1, hF1G_eq, hF2G_eq] at huF
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at huF
          rcases huF with hu1 | hu2' | hu2''
          · rw [hu1] at ha; obtain ⟨s, hs⟩ := pVmax_nonempty G
            have h1 := (mem_pF1 IG f1).mp (hF1G_eq.symm ▸ Finset.mem_singleton_self f1) s hs
            have h2 := (mem_pF2 IG f2').mp hf2'_mem s hs; have := (IG.hadj f2' f1).mp ha; linarith [IG.hlr s]
          · exact hu2 hu2'
          · rw [hu2''] at ha; exact G.loopless.irrefl f2' ha
        exact hf2'_sub f2 (hF2G_eq.symm ▸ Finset.mem_insert_self f2 {f2'}) u huN ha
      have hsubH0 : ∀ w : Fin n, w ≠ g2_0 → H.Adj g2'_0 w → H.Adj g2_0 w := by
        intro w hw2 ha
        have hwN : w ∈ pClosedNbhdSet H (pBulk H) := by
          by_contra hnot
          have hwF : w ∈ pFlankVerts H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [(pBulk_flanks_of_tidy IH hIH hconnH).1, hF1H_eq, hF2H_eq0] at hwF
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hwF
          rcases hwF with hw1 | hw2' | hw2''
          · rw [hw1] at ha; obtain ⟨s, hs⟩ := pVmax_nonempty H
            have h1 := (mem_pF1 IH g1).mp (hF1H_eq.symm ▸ Finset.mem_singleton_self g1) s hs
            have h2 := (mem_pF2 IH g2'_0).mp hg2'_0_mem s hs; have := (IH.hadj g2'_0 g1).mp ha; linarith [IH.hlr s]
          · exact hw2 hw2'
          · rw [hw2''] at ha; exact H.loopless.irrefl g2'_0 ha
        exact hg2'_0_sub g2_0 (hF2H_eq0.symm ▸ Finset.mem_insert_self g2_0 {g2'_0}) w hwN ha
      have hf1E : f1 ∈ pE G := by
        obtain ⟨v, hv1, hvE, _⟩ := pE_simplicial_left (by omega) IG hIG hconnG hF1G
        rw [hF1G_eq, Finset.mem_singleton] at hv1; subst v; exact hvE
      have hσf1 : σ f1 = g1 := by
        have hσ1_fl := pE_subset_flanks H ((hE_iff f1).mp hf1E)
        rw [(pBulk_flanks_of_tidy IH hIH hconnH).1, hF1H_eq] at hσ1_fl
        rcases Finset.mem_union.mp hσ1_fl with h1 | h2
        · exact Finset.mem_singleton.mp h1
        · exfalso
          rcases cards f1 with ⟨φ1⟩
          have hfvG := flanks_of_card_in_pE (by omega) IG hIG hconnG hf1E
          have hfvH := flanks_of_card_in_pE (by omega) IH hIH hconnH ((hE_iff f1).mp hf1E)
          have hcard2 : (Finset.univ.filter (fun y : ({σ f1}ᶜ : Set (Fin n)) => y.1 ∈ pF2 IH)).card = 1 := by
            have := hfvH.2.2.2.2.2.2; rw [Finset.card_erase_of_mem h2, hF2H_2] at this; exact this
          obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun y : ({σ f1}ᶜ : Set (Fin n)) => y.1 ∈ pF2 IH)).card)
          have hg1_ne : g1 ≠ σ f1 := fun h =>
            Finset.disjoint_left.mp (pBulk_flanks_of_tidy IH hIH hconnH).2.1 (hF1H_eq.symm ▸ Finset.mem_singleton_self g1) (h ▸ h2)
          have hy1 : (⟨g1, hg1_ne⟩ : ({σ f1}ᶜ : Set (Fin n))) ∈ Finset.univ.filter (fun y : ({σ f1}ᶜ : Set (Fin n)) => y.1 ∈ pF1 IH) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF1H_eq.symm ▸ Finset.mem_singleton_self g1⟩
          have hnot_eqvH := hfvH.2.2.2.2.1 ⟨g1, hg1_ne⟩ hy1 y2 hy2
          have hx1 : φ1.symm ⟨g1, hg1_ne⟩ ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
            (mem_pFlankVerts_iso φ1.symm _).mp (hfvH.1.symm ▸ Finset.mem_union_left _ hy1)
          have hx2 : φ1.symm y2 ∈ pFlankVerts (G.induce ({f1}ᶜ : Set (Fin n))) :=
            (mem_pFlankVerts_iso φ1.symm _).mp (hfvH.1.symm ▸ Finset.mem_union_right _ hy2)
          have hF1v_empty : ∀ x : ({f1}ᶜ : Set (Fin n)), x ∉ Finset.univ.filter (fun x : ({f1}ᶜ : Set (Fin n)) => x.1 ∈ pF1 IG) := by
            intro x hx; have := (Finset.mem_filter.mp hx).2; rw [hF1G_eq, Finset.mem_singleton] at this; exact x.2 this
          rw [hfvG.1, Finset.mem_union] at hx1 hx2
          have hx1' := hx1.resolve_left (hF1v_empty _)
          have hx2' := hx2.resolve_left (hF1v_empty _)
          have heqvG := hfvG.2.2.2.1 _ hx1' _ hx2'
          exact hnot_eqvH (by
            have h := (pSideEqv_iso φ1 (pBulk _) (φ1.symm ⟨g1, hg1_ne⟩) (φ1.symm y2)).mp heqvG
            rw [pBulk_image_iso φ1, φ1.apply_symm_apply, φ1.apply_symm_apply] at h; exact h)
      have hσf2'_fl : σ f2' = g2_0 ∨ σ f2' = g2'_0 := by
        have hmem := pE_subset_flanks H ((hE_iff f2').mp hf2'_E)
        rw [(pBulk_flanks_of_tidy IH hIH hconnH).1, hF1H_eq, hF2H_eq0, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hmem
        have hne1 : σ f2' ≠ g1 := fun h => by
          have heq := σ.injective (h.trans hσf1.symm)
          exact Finset.disjoint_left.mp (pBulk_flanks_of_tidy IG hIG hconnG).2.1 (hF1G_eq.symm ▸ Finset.mem_singleton_self f1) (heq ▸ hf2'_mem)
        exact hmem.resolve_left hne1
      rcases hσf2'_fl with hswap | hok
      · have hg2_0_E : g2_0 ∈ pE H := hswap ▸ (hE_iff f2').mp hf2'_E
        have hσf2 : σ f2 = g2'_0 := by
          have hpre := (hE_iff (σ.symm g2'_0)).mpr (by simpa using hg2'_0_E)
          have hmem := pE_subset_flanks G hpre
          rw [(pBulk_flanks_of_tidy IG hIG hconnG).1, hF1G_eq, hF2G_eq, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert, Finset.mem_singleton] at hmem
          have hne1 : σ.symm g2'_0 ≠ f1 := fun h => hgne0 (by
            have : g2'_0 = g1 := by rw [← hσf1, ← h, σ.apply_symm_apply]
            exfalso; exact Finset.disjoint_left.mp (pBulk_flanks_of_tidy IH hIH hconnH).2.1
              (hF1H_eq.symm ▸ Finset.mem_singleton_self g1) (this ▸ hg2'_0_mem))
          have hne2' : σ.symm g2'_0 ≠ f2' := fun h => hgne0 (by have heq2 : g2'_0 = g2_0 := (by rw [← hswap, ← h, σ.apply_symm_apply]); exact heq2.symm)
          have heq : σ.symm g2'_0 = f2 := (hmem.resolve_left hne1).resolve_right hne2'
          rw [← heq, σ.apply_symm_apply]
        have hdeg_leG : G.degree f2' ≤ G.degree f2 := by
          have hsub : (G.neighborFinset f2').erase f2 ⊆ (G.neighborFinset f2).erase f2' := by
            intro u hu; obtain ⟨hu2, huN⟩ := Finset.mem_erase.mp hu
            have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ha).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubG u hu2 ha)⟩
          have hle := Finset.card_le_card hsub
          by_cases ha : G.Adj f2 f2'
          · have hp1 : 1 ≤ G.degree f2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨f2', (SimpleGraph.mem_neighborFinset _ _ _).mpr ha⟩
            have hp2 : 1 ≤ G.degree f2' := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨f2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm⟩
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
          · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
        have hdeg_leH : H.degree g2'_0 ≤ H.degree g2_0 := by
          have hsub : (H.neighborFinset g2'_0).erase g2_0 ⊆ (H.neighborFinset g2_0).erase g2'_0 := by
            intro w hw; obtain ⟨hw2, hwN⟩ := Finset.mem_erase.mp hw
            have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
            exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH0 w hw2 ha)⟩
          have hle := Finset.card_le_card hsub
          by_cases ha : H.Adj g2_0 g2'_0
          · have hp1 : 1 ≤ H.degree g2_0 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨g2'_0, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha⟩
            have hp2 : 1 ≤ H.degree g2'_0 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨g2_0, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm⟩
            rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
          · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
        have hdeg_eqH : H.degree g2_0 = H.degree g2'_0 := by
          have h1 := hdeg f2'; rw [hswap] at h1; have h2 := hdeg f2; rw [hσf2] at h2; omega
        have hsubH_sw : ∀ w : Fin n, w ≠ g2'_0 → H.Adj g2_0 w → H.Adj g2'_0 w := by
          have hsub : (H.neighborFinset g2'_0).erase g2_0 ⊆ (H.neighborFinset g2_0).erase g2'_0 := by
            intro w hw; obtain ⟨hw2, hwN⟩ := Finset.mem_erase.mp hw
            have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hwN
            exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ha).symm, (SimpleGraph.mem_neighborFinset _ _ _).mpr (hsubH0 w hw2 ha)⟩
          have hcard : ((H.neighborFinset g2_0).erase g2'_0).card ≤ ((H.neighborFinset g2'_0).erase g2_0).card := by
            by_cases ha : H.Adj g2_0 g2'_0
            · rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha),
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha.symm),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
            · rw [Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp ha),
                  Finset.erase_eq_of_notMem (mt (SimpleGraph.mem_neighborFinset _ _ _).mp (fun h => ha h.symm)),
                  SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]; omega
          have heq := Finset.eq_of_subset_of_card_le hsub hcard
          intro w hw2 ha
          have hw : w ∈ (H.neighborFinset g2'_0).erase g2_0 := heq.symm ▸ Finset.mem_erase.mpr ⟨hw2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ha⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hw).2
        have hF2H_sw : pF2 IH = {g2'_0, g2_0} := by rw [hF2H_eq0]; exact Finset.pair_comm g2_0 g2'_0
        exact reconst_case_4b hn IG hIG IH hIH hconnG hconnH hfne hgne0.symm hF1G_eq hF2G_eq hF1H_eq hF2H_sw
          hsubG hsubH_sw hf2'_E hg2_0_E htw2G htw2H σ hσf1 hswap cards
      · exact reconst_case_4b hn IG hIG IH hIH hconnG hconnH hfne hgne0 hF1G_eq hF2G_eq hF1H_eq hF2H_eq0
          hsubG hsubH0 hf2'_E hg2'_0_E htw2G htw2H σ hσf1 hok cards

end

end HKOSH2

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H2 :=
  HKOSH2.solve_H2

