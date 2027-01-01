import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

-- Proof of ReconstructionConjecture.reconstruction_conjecture.R3.H2:
-- Kelly (1957) / Harary (1964) disconnected-graph reconstructibility via downward induction
-- on connected component sizes.

open SimpleGraph Finset
open scoped Classical

private lemma lift_walk_induce_compl {V : Type*} (K : SimpleGraph V) (u : V) :
    ∀ {a b : V} (p : K.Walk a b),
      (∀ x ∈ p.support, x ≠ u) →
      ∀ (ha : a ≠ u) (hb : b ≠ u),
      (K.induce {u}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | a, _, .nil, _, ha, hb => by
      have : (⟨a, ha⟩ : ({u}ᶜ : Set V)) = ⟨a, hb⟩ := Subtype.ext rfl
      rw [this]
  | a, c, .cons (v := b) hab p, hsupp, ha, hc => by
      have hb : b ≠ u := hsupp b (by simp)
      have htail : ∀ x ∈ p.support, x ≠ u := fun x hx => hsupp x (by simp [hx])
      have hstep : (K.induce {u}ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hstep.reachable.trans (lift_walk_induce_compl K u p htail hb hc)

private lemma exists_connected_card_of_connected {n : ℕ} (hn : 2 ≤ n) (K : SimpleGraph (Fin n))
    (hconn : K.Connected) :
    ∃ u : Fin n, (K.induce {u}ᶜ).Connected := by
  let r : Fin n := ⟨0, by omega⟩
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun x => K.dist r x) ⟨r, Finset.mem_univ r⟩
  have hu_ne_r : u ≠ r := by
    let z : Fin n := ⟨1, by omega⟩
    have hzr : r ≠ z := by intro h; have := congrArg Fin.val h; dsimp [r, z] at this; omega
    have hpos : 0 < K.dist r z := (hconn r z).pos_dist_of_ne hzr
    have hle : K.dist r z ≤ K.dist r u := hmax z (Finset.mem_univ z)
    intro hur
    subst hur
    rw [SimpleGraph.dist_self] at hle
    omega
  refine ⟨u, ?_⟩
  let r' : ({u}ᶜ : Set (Fin n)) := ⟨r, Ne.symm hu_ne_r⟩
  have hreach_r' : ∀ w : ({u}ᶜ : Set (Fin n)), (K.induce {u}ᶜ).Reachable r' w := by
    intro w
    obtain ⟨p, hp⟩ := (hconn r w.1).exists_walk_length_eq_dist
    have hnotmem : ∀ x ∈ p.support, x ≠ u := by
      intro x hx hxu
      subst hxu
      have hne_w : x ≠ w.1 := Ne.symm w.2
      let p1 := p.takeUntil x hx
      let p2 := p.dropUntil x hx
      have hlen : p1.length + p2.length = p.length := by
        rw [← Walk.length_append, p.take_spec hx]
      have hp2_pos : 1 ≤ p2.length := by
        by_contra h0
        have hlen0 : p2.length = 0 := by omega
        exact hne_w (Walk.eq_of_length_eq_zero hlen0)
      have hdu : K.dist r x ≤ p1.length := SimpleGraph.dist_le p1
      have hmaxw : K.dist r w.1 ≤ K.dist r x := hmax w.1 (Finset.mem_univ w.1)
      omega
    exact lift_walk_induce_compl K u p hnotmem (Ne.symm hu_ne_r) w.2
  exact { preconnected := fun a b => (hreach_r' a).symm.trans (hreach_r' b), nonempty := ⟨r'⟩ }

private lemma not_connected_card_of_disconnected {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg_pos : ∀ v : Fin n, 1 ≤ G.degree v) (hdisc : ¬ G.Connected) (v : Fin n) :
    ¬ (G.induce {v}ᶜ).Connected := by
  have : Nonempty (Fin n) := ⟨v⟩
  have hnot_pre : ¬ G.Preconnected := fun h => hdisc ⟨h⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨a, b, hab⟩ := hnot_pre
  have pick_alt : ∀ x : Fin n, ∃ x' : Fin n, x' ≠ v ∧ G.Reachable x x' := by
    intro x
    by_cases hxv : x = v
    · subst hxv
      have hne : (G.neighborFinset x).Nonempty := by
        apply Finset.card_pos.mp
        have hpos : 1 ≤ (G.neighborFinset x).card := hdeg_pos x
        omega
      obtain ⟨y, hy⟩ := hne
      have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hy
      exact ⟨y, (G.ne_of_adj hadj).symm, hadj.reachable⟩
    · exact ⟨x, hxv, Reachable.refl x⟩
  obtain ⟨a', ha'v, haa'⟩ := pick_alt a
  obtain ⟨b', hb'v, hbb'⟩ := pick_alt b
  intro hc
  have hreach' : (G.induce {v}ᶜ).Reachable ⟨a', ha'v⟩ ⟨b', hb'v⟩ := hc ⟨a', ha'v⟩ ⟨b', hb'v⟩
  have hreach : G.Reachable a' b' :=
    hreach'.map (SimpleGraph.Embedding.induce (G := G) ({v}ᶜ : Set (Fin n))).toHom
  exact hab (haa'.trans (hreach.trans hbb'.symm))

private lemma connected_congr {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty A := hG.nonempty
  have : Nonempty B := ⟨f (Classical.arbitrary A)⟩
  refine ⟨fun x y => ?_⟩
  have hr : G.Reachable (f.symm x) (f.symm y) := hG (f.symm x) (f.symm y)
  simpa using hr.map f.toHom

private def compGraph {V : Type*} (K : SimpleGraph V) (C : K.ConnectedComponent) :
    SimpleGraph C.supp :=
  K.induce C.supp

private noncomputable def compCount {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    {s : ℕ} (F : SimpleGraph (Fin s)) : ℕ :=
  (Finset.univ.filter fun C : K.ConnectedComponent => Nonempty (compGraph K C ≃g F)).card

private lemma compCount_congr {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K₁ : SimpleGraph A) (K₂ : SimpleGraph B) (f : K₁ ≃g K₂)
    {s : ℕ} (F : SimpleGraph (Fin s)) :
    compCount K₁ F = compCount K₂ F := by
  unfold compCount
  let mapC : K₁.ConnectedComponent → K₂.ConnectedComponent := ConnectedComponent.map f.toHom
  let invC : K₂.ConnectedComponent → K₁.ConnectedComponent := ConnectedComponent.map f.symm.toHom
  have hleft : ∀ C, invC (mapC C) = C := by
    intro C
    refine C.ind fun a => ?_
    change K₁.connectedComponentMk (f.symm (f a)) = K₁.connectedComponentMk a
    simp
  have hright : ∀ D, mapC (invC D) = D := by
    intro D
    refine D.ind fun b => ?_
    change K₂.connectedComponentMk (f (f.symm b)) = K₂.connectedComponentMk b
    simp
  have hiso : ∀ C : K₁.ConnectedComponent,
      Nonempty (compGraph K₁ C ≃g compGraph K₂ (mapC C)) := by
    intro C
    refine ⟨⟨Equiv.subtypeEquiv f.toEquiv (fun a => ?_), ?_⟩⟩
    · simp only [ConnectedComponent.mem_supp_iff, mapC]
      constructor
      · intro h
        rw [← h]
        rfl
      · intro h
        have h1 : invC (K₂.connectedComponentMk (f a)) = invC (mapC C) := congrArg invC h
        rw [hleft] at h1
        change K₁.connectedComponentMk (f.symm (f a)) = C at h1
        simpa using h1
    · intro a b
      exact f.map_rel_iff
  refine Finset.card_bij (fun C _ => mapC C) ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    obtain ⟨g⟩ := hC
    obtain ⟨e⟩ := hiso C
    exact ⟨e.symm.trans g⟩
  · intro C₁ _ C₂ _ h
    have := congrArg invC h
    rwa [hleft, hleft] at this
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
    refine ⟨invC D, ?_, hright D⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨g⟩ := hD
    obtain ⟨e⟩ := hiso (invC D)
    rw [hright D] at e
    exact ⟨e.trans g⟩

private noncomputable def compSize {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    (C : K.ConnectedComponent) : ℕ :=
  Fintype.card C.supp

private lemma compGraph_card_eq_of_iso {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    (C : K.ConnectedComponent) {s : ℕ} (F : SimpleGraph (Fin s))
    (h : Nonempty (compGraph K C ≃g F)) :
    compSize K C = s := by
  obtain ⟨e⟩ := h
  unfold compSize
  simpa using Fintype.card_congr e.toEquiv

private lemma compSize_eq_of_iso {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K₁ : SimpleGraph A) (K₂ : SimpleGraph B)
    (C₁ : K₁.ConnectedComponent) (C₂ : K₂.ConnectedComponent)
    (h : Nonempty (compGraph K₁ C₁ ≃g compGraph K₂ C₂)) :
    compSize K₁ C₁ = compSize K₂ C₂ := by
  obtain ⟨e⟩ := h
  unfold compSize
  exact Fintype.card_congr e.toEquiv

private lemma compCount_eq_zero_of_card_le {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    {s : ℕ} (F : SimpleGraph (Fin s)) (hle : Fintype.card V < s) :
    compCount K F = 0 := by
  unfold compCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C _ h
  have hc := compGraph_card_eq_of_iso K C F h
  have hle' : compSize K C ≤ Fintype.card V := by
    unfold compSize
    exact Fintype.card_subtype_le _
  omega

private lemma compCount_induce_compl {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n)
    {s : ℕ} (F : SimpleGraph (Fin s)) :
    compCount (K.induce {v}ᶜ) F =
      ((Finset.univ : Finset K.ConnectedComponent).filter fun C =>
        C ≠ K.connectedComponentMk v ∧ Nonempty (compGraph K C ≃g F)).card +
      compCount ((compGraph K (K.connectedComponentMk v)).induce
        {⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩}ᶜ) F := by
  let Cv := K.connectedComponentMk v
  let vC : Cv.supp := ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
  let Kv := K.induce {v}ᶜ
  let proj : Kv.ConnectedComponent → K.ConnectedComponent :=
    ConnectedComponent.map (SimpleGraph.Embedding.induce (G := K) ({v}ᶜ : Set (Fin n))).toHom
  have hproj_mk : ∀ x : ({v}ᶜ : Set (Fin n)),
      proj (Kv.connectedComponentMk x) = K.connectedComponentMk x.1 := fun _ => rfl
  let S := (Finset.univ : Finset Kv.ConnectedComponent).filter fun D =>
    Nonempty (compGraph Kv D ≃g F)
  let S_out := S.filter fun D => proj D ≠ Cv
  let S_in := S.filter fun D => proj D = Cv
  have hsplit : S.card = S_out.card + S_in.card := by
    have hd : Disjoint S_out S_in := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      simp only [S_out, S_in, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    have hu : S_out ∪ S_in = S := by
      ext D
      simp only [S_out, S_in, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  change S.card = _ + _
  rw [hsplit]
  congr 1
  · -- Bijection S_out <-> intact components C ≠ Cv isomorphic to F
    refine Finset.card_bij (fun D _ => proj D) ?_ ?_ ?_
    · intro D hD
      simp only [S_out, S, Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
      refine ⟨hD.2, ?_⟩
      obtain ⟨g⟩ := hD.1
      -- Show compGraph K (proj D) ≃g compGraph Kv D
      have hsub_ne : ∀ a : (proj D).supp, a.1 ≠ v := by
        intro a ha
        have h1 : K.connectedComponentMk a.1 = proj D := (ConnectedComponent.mem_supp_iff _ _).mp a.2
        rw [ha] at h1
        exact hD.2 h1.symm
      have hreach_in : ∀ x y : ({v}ᶜ : Set (Fin n)),
          K.connectedComponentMk x.1 = proj D → K.connectedComponentMk y.1 = proj D →
          Kv.Reachable x y := by
        intro x y hx hy
        have hrK : K.Reachable x.1 y.1 := ConnectedComponent.exact (hx.trans hy.symm)
        obtain ⟨p⟩ := hrK
        have hnotv : ∀ z ∈ p.support, z ≠ v := by
          intro z hz hzv
          subst hzv
          have hrz : K.Reachable x.1 z := (p.takeUntil z hz).reachable
          have hmk : K.connectedComponentMk z = proj D := by
            rw [← hx]
            exact (ConnectedComponent.sound hrz).symm
          exact hD.2 hmk.symm
        exact lift_walk_induce_compl K v p hnotv x.2 y.2
      obtain ⟨x₀, hx₀⟩ := D.exists_rep
      have hx0_proj : K.connectedComponentMk x₀.1 = proj D := by
        rw [← hx₀]; rfl
      have hiso : compGraph Kv D ≃g compGraph K (proj D) := {
        toEquiv := {
          toFun := fun x => ⟨x.1.1, by
            rw [ConnectedComponent.mem_supp_iff]
            have h1 : Kv.connectedComponentMk x.1 = D := (ConnectedComponent.mem_supp_iff _ _).mp x.2
            exact congrArg proj h1⟩
          invFun := fun a => ⟨⟨a.1, hsub_ne a⟩, by
            rw [ConnectedComponent.mem_supp_iff]
            exact (ConnectedComponent.sound (hreach_in ⟨a.1, hsub_ne a⟩ x₀
              ((ConnectedComponent.mem_supp_iff _ _).mp a.2) hx0_proj)).trans hx₀⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun a => Subtype.ext rfl
        }
        map_rel_iff' := by intro a b; rfl
      }
      exact ⟨hiso.symm.trans g⟩
    · intro D₁ hD₁ D₂ hD₂ hproj_eq
      simp only [S_out, S, Finset.mem_filter, Finset.mem_univ, true_and] at hD₁ hD₂
      obtain ⟨x₁, hx₁⟩ := D₁.exists_rep
      obtain ⟨x₂, hx₂⟩ := D₂.exists_rep
      have h1 : K.connectedComponentMk x₁.1 = proj D₁ := by rw [← hx₁]; rfl
      have h2 : K.connectedComponentMk x₂.1 = proj D₂ := by rw [← hx₂]; rfl
      have hrK : K.Reachable x₁.1 x₂.1 := ConnectedComponent.exact (h1.trans (hproj_eq.trans h2.symm))
      obtain ⟨p⟩ := hrK
      have hnotv : ∀ z ∈ p.support, z ≠ v := by
        intro z hz hzv
        subst hzv
        have hrz : K.Reachable x₁.1 z := (p.takeUntil z hz).reachable
        have hmk : K.connectedComponentMk z = proj D₁ := by
          rw [← h1]; exact (ConnectedComponent.sound hrz).symm
        exact hD₁.2 hmk.symm
      have hrKv : Kv.Reachable x₁ x₂ := lift_walk_induce_compl K v p hnotv x₁.2 x₂.2
      rw [← hx₁, ← hx₂]
      exact ConnectedComponent.sound hrKv
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨x₀, hx₀⟩ := C.exists_rep
      have hx0_ne : x₀ ≠ v := fun h => by
        apply hC.1
        rw [← hx₀, h]
        rfl
      let D : Kv.ConnectedComponent := Kv.connectedComponentMk ⟨x₀, hx0_ne⟩
      have hprojD : proj D = C := by
        change K.connectedComponentMk x₀ = C
        exact hx₀
      refine ⟨D, ?_, hprojD⟩
      simp only [S_out, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by rw [hprojD]; exact hC.1⟩
      obtain ⟨g⟩ := hC.2
      have hsub_ne : ∀ a : C.supp, a.1 ≠ v := by
        intro a ha
        have h1 : K.connectedComponentMk a.1 = C := (ConnectedComponent.mem_supp_iff _ _).mp a.2
        rw [ha] at h1
        exact hC.1 h1.symm
      have hreach_in : ∀ x y : ({v}ᶜ : Set (Fin n)),
          K.connectedComponentMk x.1 = C → K.connectedComponentMk y.1 = C →
          Kv.Reachable x y := by
        intro x y hx hy
        obtain ⟨p⟩ := ConnectedComponent.exact (hx.trans hy.symm)
        have hnotv : ∀ z ∈ p.support, z ≠ v := by
          intro z hz hzv
          subst hzv
          have hrz : K.Reachable x.1 z := (p.takeUntil z hz).reachable
          have hmk : K.connectedComponentMk z = C := by
            rw [← hx]; exact (ConnectedComponent.sound hrz).symm
          exact hC.1 hmk.symm
        exact lift_walk_induce_compl K v p hnotv x.2 y.2
      have hiso : compGraph Kv D ≃g compGraph K C := {
        toEquiv := {
          toFun := fun x => ⟨x.1.1, by
            rw [ConnectedComponent.mem_supp_iff]
            have h1 : Kv.connectedComponentMk x.1 = D := (ConnectedComponent.mem_supp_iff _ _).mp x.2
            have h2 := congrArg proj h1
            simpa [hprojD, hproj_mk] using h2⟩
          invFun := fun a => ⟨⟨a.1, hsub_ne a⟩, by
            rw [ConnectedComponent.mem_supp_iff]
            exact ConnectedComponent.sound (hreach_in ⟨a.1, hsub_ne a⟩ ⟨x₀, hx0_ne⟩
              ((ConnectedComponent.mem_supp_iff _ _).mp a.2) hx₀)⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun a => Subtype.ext rfl
        }
        map_rel_iff' := by intro a b; rfl
      }
      exact ⟨hiso.trans g⟩
  · -- Bijection S_in <-> components of (compGraph K Cv).induce {vC}ᶜ isomorphic to F
    let Vc := ({vC}ᶜ : Set Cv.supp)
    let KvC : SimpleGraph Vc := (compGraph K Cv).induce {vC}ᶜ
    let emb : KvC →g Kv := {
      toFun := fun x => ⟨x.1.1, fun h => x.2 (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h)))⟩
      map_rel' := fun hab => hab
    }
    have hlift_Cv : ∀ {a b : Vc} (p : Kv.Walk (emb a) (emb b)),
        KvC.Reachable a b := by
      intro a b p
      suffices hgen : ∀ {x y : ({v}ᶜ : Set (Fin n))} (q : Kv.Walk x y)
          (hx : x.1 ∈ Cv.supp) (hy : y.1 ∈ Cv.supp),
          KvC.Reachable
            ⟨⟨x.1, hx⟩, fun h => x.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
            ⟨⟨y.1, hy⟩, fun h => y.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ by
        rcases a with ⟨⟨a1, ha1⟩, ha2⟩
        rcases b with ⟨⟨b1, hb1⟩, hb2⟩
        exact hgen p ha1 hb1
      intro x y q
      induction q with
      | nil =>
        intro hx hy
        rfl
      | @cons x₁ x₂ x₃ hadj q' ih =>
        intro hx₁ hx₃
        have hadjK : K.Adj x₁.1 x₂.1 := hadj
        have hx₂ : x₂.1 ∈ Cv.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hx₁ ⊢
          rw [← hx₁]
          exact (ConnectedComponent.sound hadjK.reachable).symm
        have hstep : KvC.Adj
            ⟨⟨x₁.1, hx₁⟩, fun h => x₁.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
            ⟨⟨x₂.1, hx₂⟩, fun h => x₂.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ := hadj
        exact hstep.reachable.trans (ih hx₂ hx₃)
    symm
    unfold compCount
    refine Finset.card_bij (fun E _ => ConnectedComponent.map emb E) ?_ ?_ ?_
    · intro E hE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
      simp only [S_in, S, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨x₀, hx₀⟩ := E.exists_rep
      have hprojE : proj (ConnectedComponent.map emb E) = Cv := by
        rw [← hx₀]
        change K.connectedComponentMk x₀.1.1 = Cv
        exact (ConnectedComponent.mem_supp_iff _ _).mp x₀.1.2
      refine ⟨?_, hprojE⟩
      obtain ⟨g⟩ := hE
      have hiso : compGraph KvC E ≃g compGraph Kv (ConnectedComponent.map emb E) := {
        toEquiv := {
          toFun := fun x => ⟨emb x.1, by
            rw [ConnectedComponent.mem_supp_iff]
            have h1 : KvC.connectedComponentMk x.1 = E := (ConnectedComponent.mem_supp_iff _ _).mp x.2
            exact congrArg (ConnectedComponent.map emb) h1⟩
          invFun := fun y =>
            have hyCv : y.1.1 ∈ Cv.supp := by
              rw [ConnectedComponent.mem_supp_iff]
              have h1 : Kv.connectedComponentMk y.1 = ConnectedComponent.map emb E :=
                (ConnectedComponent.mem_supp_iff _ _).mp y.2
              have h2 := congrArg proj h1
              simpa [hprojE, hproj_mk] using h2
            ⟨⟨⟨y.1.1, hyCv⟩, fun h => y.1.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩, by
              rw [ConnectedComponent.mem_supp_iff]
              have h1 : Kv.connectedComponentMk y.1 = Kv.connectedComponentMk (emb x₀) := by
                have hy' := (ConnectedComponent.mem_supp_iff _ _).mp y.2
                have hx0' : ConnectedComponent.map emb E = Kv.connectedComponentMk (emb x₀) := by
                  rw [← hx₀]; rfl
                exact hy'.trans hx0'
              obtain ⟨p⟩ := ConnectedComponent.exact h1
              exact (ConnectedComponent.sound (hlift_Cv p)).trans hx₀⟩
          left_inv := fun x => Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun y => Subtype.ext (Subtype.ext rfl)
        }
        map_rel_iff' := by intro a b; rfl
      }
      exact ⟨hiso.symm.trans g⟩
    · intro E₁ _ E₂ _ hmap
      obtain ⟨x₁, hx₁⟩ := E₁.exists_rep
      obtain ⟨x₂, hx₂⟩ := E₂.exists_rep
      rw [← hx₁, ← hx₂] at hmap ⊢
      have h1 : Kv.connectedComponentMk (emb x₁) = Kv.connectedComponentMk (emb x₂) := hmap
      obtain ⟨p⟩ := ConnectedComponent.exact h1
      exact ConnectedComponent.sound (hlift_Cv p)
    · intro D hD
      simp only [S_in, S, Finset.mem_filter, Finset.mem_univ, true_and] at hD
      obtain ⟨x₀, hx₀⟩ := D.exists_rep
      have hx0Cv : x₀.1 ∈ Cv.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have h1 : K.connectedComponentMk x₀.1 = proj D := by rw [← hx₀]; rfl
        rw [h1, hD.2]
      let x₀' : Vc := ⟨⟨x₀.1, hx0Cv⟩, fun h => x₀.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
      let E : KvC.ConnectedComponent := KvC.connectedComponentMk x₀'
      have hmapE : ConnectedComponent.map emb E = D := by
        rw [← hx₀]; rfl
      refine ⟨E, ?_, hmapE⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨g⟩ := hD.1
      have hiso : compGraph KvC E ≃g compGraph Kv D := {
        toEquiv := {
          toFun := fun x => ⟨emb x.1, by
            rw [ConnectedComponent.mem_supp_iff, ← hmapE]
            have h1 : KvC.connectedComponentMk x.1 = E := (ConnectedComponent.mem_supp_iff _ _).mp x.2
            exact congrArg (ConnectedComponent.map emb) h1⟩
          invFun := fun y =>
            have hyCv : y.1.1 ∈ Cv.supp := by
              rw [ConnectedComponent.mem_supp_iff]
              have h1 : Kv.connectedComponentMk y.1 = D := (ConnectedComponent.mem_supp_iff _ _).mp y.2
              have h2 := congrArg proj h1
              simpa [hD.2, hproj_mk] using h2
            ⟨⟨⟨y.1.1, hyCv⟩, fun h => y.1.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩, by
              rw [ConnectedComponent.mem_supp_iff]
              have h1 : Kv.connectedComponentMk y.1 = Kv.connectedComponentMk (emb x₀') := by
                have hy' := (ConnectedComponent.mem_supp_iff _ _).mp y.2
                rw [hy', ← hx₀]; rfl
              obtain ⟨p⟩ := ConnectedComponent.exact h1
              exact ConnectedComponent.sound (hlift_Cv p)⟩
          left_inv := fun x => Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun y => Subtype.ext (Subtype.ext rfl)
        }
        map_rel_iff' := by intro a b; rfl
      }
      exact ⟨hiso.trans g⟩

private noncomputable def delCompCount {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V)
    (C : K.ConnectedComponent) {s : ℕ} (F : SimpleGraph (Fin s)) : ℕ :=
  ∑ u : C.supp, compCount ((compGraph K C).induce {u}ᶜ) F

private lemma delCompCount_congr {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K₁ : SimpleGraph A) (K₂ : SimpleGraph B)
    (C₁ : K₁.ConnectedComponent) (C₂ : K₂.ConnectedComponent)
    (e : compGraph K₁ C₁ ≃g compGraph K₂ C₂)
    {s : ℕ} (F : SimpleGraph (Fin s)) :
    delCompCount K₁ C₁ F = delCompCount K₂ C₂ F := by
  unfold delCompCount
  refine Fintype.sum_equiv e.toEquiv _ _ fun u => ?_
  have heu : (compGraph K₁ C₁).induce {u}ᶜ ≃g (compGraph K₂ C₂).induce {e u}ᶜ := {
    toEquiv := Equiv.subtypeEquiv e.toEquiv (fun x => by simp)
    map_rel_iff' := by intro a b; exact e.map_rel_iff
  }
  exact compCount_congr _ _ heu F

private lemma sum_compCount_induce_compl {n : ℕ} (K : SimpleGraph (Fin n))
    {s : ℕ} (F : SimpleGraph (Fin s)) :
    ∑ v : Fin n, compCount (K.induce {v}ᶜ) F =
      (n - s) * compCount K F +
      ∑ C ∈ (Finset.univ : Finset K.ConnectedComponent).filter (fun C => s < compSize K C),
        delCompCount K C F := by
  rw [Finset.sum_congr rfl fun v _ => compCount_induce_compl K v F, Finset.sum_add_distrib]
  congr 1
  · -- First sum: (n - s) * compCount K F
    have h1 : ∀ v : Fin n,
        ((Finset.univ : Finset K.ConnectedComponent).filter fun C =>
          C ≠ K.connectedComponentMk v ∧ Nonempty (compGraph K C ≃g F)).card =
        ∑ C ∈ (Finset.univ : Finset K.ConnectedComponent).filter
            (fun C => Nonempty (compGraph K C ≃g F)),
          if K.connectedComponentMk v ≠ C then 1 else 0 := by
      intro v
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    have h2 : ∀ C ∈ (Finset.univ : Finset K.ConnectedComponent).filter
        (fun C => Nonempty (compGraph K C ≃g F)),
        (∑ v : Fin n, if K.connectedComponentMk v ≠ C then 1 else 0) = n - s := by
      intro C hC
      rw [Finset.sum_boole, Nat.cast_id]
      have hcardC : compSize K C = s :=
        compGraph_card_eq_of_iso K C F (Finset.mem_filter.mp hC).2
      have hcomp :
          ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v = C).card = s := by
        rw [← hcardC]
        unfold compSize
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => (ConnectedComponent.mem_supp_iff C v).symm)
      have htot : ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v = C).card +
          ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v ≠ C).card = n := by
        have hdisj : Disjoint
            ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v = C)
            ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v ≠ C) := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion :
            ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v = C) ∪
            ((Finset.univ : Finset (Fin n)).filter fun v => K.connectedComponentMk v ≠ C) =
            Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  · -- Second sum: group by connected component C, drop C with |C| <= s
    let eSig : (Σ C : K.ConnectedComponent, C.supp) ≃ Fin n := {
      toFun := fun p => p.2.1
      invFun := fun v => ⟨K.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
      left_inv := by
        rintro ⟨C, ⟨v, hv⟩⟩
        have hC : K.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
        subst hC
        rfl
      right_inv := fun _ => rfl
    }
    rw [← Fintype.sum_equiv eSig _ _ (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    have hEq : ∀ C : K.ConnectedComponent,
        (∑ u : C.supp, compCount ((compGraph K (K.connectedComponentMk u.1)).induce
          {⟨u.1, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩}ᶜ) F) = delCompCount K C F := by
      intro C
      unfold delCompCount
      refine Finset.sum_congr rfl fun u _ => ?_
      have hC : K.connectedComponentMk u.1 = C := (ConnectedComponent.mem_supp_iff _ _).mp u.2
      have hgraph : (compGraph K (K.connectedComponentMk u.1)).induce
          {⟨u.1, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩}ᶜ ≃g (compGraph K C).induce {u}ᶜ := {
        toEquiv := {
          toFun := fun x => ⟨⟨x.1.1, (ConnectedComponent.mem_supp_iff _ _).mpr
              (((ConnectedComponent.mem_supp_iff _ _).mp x.1.2).trans hC)⟩,
            fun h => by
              have h1 : x.1.1 = u.1 := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
              exact x.2 (Set.mem_singleton_iff.mpr (Subtype.ext h1))⟩
          invFun := fun y => ⟨⟨y.1.1, (ConnectedComponent.mem_supp_iff _ _).mpr
              (((ConnectedComponent.mem_supp_iff _ _).mp y.1.2).trans hC.symm)⟩,
            fun h => by
              have h0 : (⟨y.1.1, (ConnectedComponent.mem_supp_iff _ _).mpr
                (((ConnectedComponent.mem_supp_iff _ _).mp y.1.2).trans hC.symm)⟩ :
                (K.connectedComponentMk u.1).supp) =
                ⟨u.1, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩ := Set.mem_singleton_iff.mp h
              have h1 : y.1.1 = u.1 :=
                congrArg (Subtype.val : (K.connectedComponentMk u.1).supp → Fin n) h0
              exact y.2 (Set.mem_singleton_iff.mpr (Subtype.ext h1))⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        }
        map_rel_iff' := by intro a b; rfl
      }
      exact compCount_congr _ _ hgraph F
    dsimp only [eSig, Equiv.coe_fn_mk]
    rw [Finset.sum_congr rfl fun C _ => hEq C]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro C _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    unfold delCompCount
    refine Finset.sum_eq_zero fun u _ => ?_
    apply compCount_eq_zero_of_card_le
    have hcard_lt : Fintype.card ({u}ᶜ : Set C.supp) < compSize K C := by
      have h1 : Fintype.card ({u}ᶜ : Set C.supp) = Fintype.card {x : C.supp // x ≠ u} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x => Set.mem_compl_singleton_iff)
      have h2 : Fintype.card {x : C.supp // x = u} = 1 :=
        Fintype.card_unique (α := {x : C.supp // x = u})
      rw [h1, Fintype.card_subtype_compl, h2]
      have hpos : 0 < Fintype.card C.supp := Fintype.card_pos_iff.mpr ⟨u⟩
      have hsz : Fintype.card C.supp = compSize K C := Fintype.card_congr (Equiv.refl _)
      omega
    omega

private lemma finset_equiv_of_rel_card_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α ⊕ β → α ⊕ β → Prop) (hR : Equivalence R) :
    ∀ (k : ℕ) (S : Finset α) (T : Finset β), S.card = k →
      (∀ x : α ⊕ β, (S.filter fun a => R (Sum.inl a) x).card =
        (T.filter fun b => R (Sum.inr b) x).card) →
      ∃ e : {a // a ∈ S} ≃ {b // b ∈ T}, ∀ a : {a // a ∈ S}, R (Sum.inl a.1) (Sum.inr (e a).1)
  | 0, S, T, hS, hcard => by
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      have hTe : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        have hpos : 0 < (T.filter fun b' => R (Sum.inr b') (Sum.inr b)).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hR.refl _⟩⟩
        have h0 := hcard (Sum.inr b)
        rw [hSe, Finset.filter_empty, Finset.card_empty] at h0
        omega
      subst hSe; subst hTe
      refine ⟨{
        toFun := fun a => absurd a.2 (Finset.notMem_empty _)
        invFun := fun b => absurd b.2 (Finset.notMem_empty _)
        left_inv := fun a => absurd a.2 (Finset.notMem_empty _)
        right_inv := fun b => absurd b.2 (Finset.notMem_empty _)
      }, fun a => absurd a.2 (Finset.notMem_empty _)⟩
  | k + 1, S, T, hS, hcard => by
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a₀, ha₀⟩ := hSne
      have hTpos : 0 < (T.filter fun b => R (Sum.inr b) (Sum.inl a₀)).card := by
        rw [← hcard (Sum.inl a₀)]
        exact Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hR.refl _⟩⟩
      obtain ⟨b₀, hb₀f⟩ := Finset.card_pos.mp hTpos
      obtain ⟨hb₀, hba⟩ := Finset.mem_filter.mp hb₀f
      have hab : R (Sum.inl a₀) (Sum.inr b₀) := hR.symm hba
      let S' := S.erase a₀
      let T' := T.erase b₀
      have hS'card : S'.card = k := by
        dsimp only [S']
        have := Finset.card_erase_add_one ha₀; omega
      have hcard' : ∀ x : α ⊕ β, (S'.filter fun a => R (Sum.inl a) x).card =
          (T'.filter fun b => R (Sum.inr b) x).card := by
        intro x
        have h1 : S'.filter (fun a => R (Sum.inl a) x) = (S.filter fun a => R (Sum.inl a) x).erase a₀ := by
          ext a; simp only [S', Finset.mem_filter, Finset.mem_erase]; tauto
        have h2 : T'.filter (fun b => R (Sum.inr b) x) = (T.filter fun b => R (Sum.inr b) x).erase b₀ := by
          ext b; simp only [T', Finset.mem_filter, Finset.mem_erase]; tauto
        rw [h1, h2]
        have hEq := hcard x
        by_cases hax : R (Sum.inl a₀) x
        · have hbx : R (Sum.inr b₀) x := hR.trans hba hax
          have hm1 : a₀ ∈ S.filter fun a => R (Sum.inl a) x := Finset.mem_filter.mpr ⟨ha₀, hax⟩
          have hm2 : b₀ ∈ T.filter fun b => R (Sum.inr b) x := Finset.mem_filter.mpr ⟨hb₀, hbx⟩
          have c1 := Finset.card_erase_add_one hm1
          have c2 := Finset.card_erase_add_one hm2
          omega
        · have hbx : ¬ R (Sum.inr b₀) x := fun h => hax (hR.trans hab h)
          have hm1 : a₀ ∉ S.filter fun a => R (Sum.inl a) x := fun h => hax (Finset.mem_filter.mp h).2
          have hm2 : b₀ ∉ T.filter fun b => R (Sum.inr b) x := fun h => hbx (Finset.mem_filter.mp h).2
          rw [Finset.erase_eq_of_notMem hm1, Finset.erase_eq_of_notMem hm2]
          exact hEq
      obtain ⟨e', he'⟩ := finset_equiv_of_rel_card_eq R hR k S' T' hS'card hcard'
      let toF : {a // a ∈ S} → {b // b ∈ T} := fun a =>
        if h : a.1 = a₀ then ⟨b₀, hb₀⟩
        else ⟨(e' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩).1,
          Finset.mem_of_mem_erase (e' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩).2⟩
      let invF : {b // b ∈ T} → {a // a ∈ S} := fun b =>
        if h : b.1 = b₀ then ⟨a₀, ha₀⟩
        else ⟨(e'.symm ⟨b.1, Finset.mem_erase.mpr ⟨h, b.2⟩⟩).1,
          Finset.mem_of_mem_erase (e'.symm ⟨b.1, Finset.mem_erase.mpr ⟨h, b.2⟩⟩).2⟩
      have hleft : Function.LeftInverse invF toF := by
        intro a
        by_cases ha : a.1 = a₀
        · apply Subtype.ext
          simp [toF, invF, ha]
        · have hmem : a.1 ∈ S' := Finset.mem_erase.mpr ⟨ha, a.2⟩
          have hbne : (e' ⟨a.1, hmem⟩).1 ≠ b₀ := (Finset.mem_erase.mp (e' ⟨a.1, hmem⟩).2).1
          apply Subtype.ext
          simp only [toF, invF, ha, ↓reduceDIte, hbne]
          have hsub : (⟨(e' ⟨a.1, hmem⟩).1, Finset.mem_erase.mpr ⟨hbne, Finset.mem_of_mem_erase (e' ⟨a.1, hmem⟩).2⟩⟩ : {b // b ∈ T'}) =
              e' ⟨a.1, hmem⟩ := Subtype.ext rfl
          rw [hsub, e'.symm_apply_apply]
      have hright : Function.RightInverse invF toF := by
        intro b
        by_cases hb : b.1 = b₀
        · apply Subtype.ext
          simp [toF, invF, hb]
        · have hmem : b.1 ∈ T' := Finset.mem_erase.mpr ⟨hb, b.2⟩
          have hane : (e'.symm ⟨b.1, hmem⟩).1 ≠ a₀ := (Finset.mem_erase.mp (e'.symm ⟨b.1, hmem⟩).2).1
          apply Subtype.ext
          simp only [toF, invF, hb, ↓reduceDIte, hane]
          have hsub : (⟨(e'.symm ⟨b.1, hmem⟩).1, Finset.mem_erase.mpr ⟨hane, Finset.mem_of_mem_erase (e'.symm ⟨b.1, hmem⟩).2⟩⟩ : {a // a ∈ S'}) =
              e'.symm ⟨b.1, hmem⟩ := Subtype.ext rfl
          rw [hsub, e'.apply_symm_apply]
      refine ⟨⟨toF, invF, hleft, hright⟩, fun a => ?_⟩
      change R (Sum.inl a.1) (Sum.inr (toF a).1)
      by_cases ha : a.1 = a₀
      · rw [ha]
        have ht : (toF a).1 = b₀ := by simp [toF, ha]
        rw [ht]
        exact hab
      · have ht : (toF a).1 = (e' ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩).1 := by simp [toF, ha]
        rw [ht]
        exact he' ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩

private lemma comp_equiv_of_compCount_eq {n : ℕ} (G H : SimpleGraph (Fin n)) (s : ℕ)
    (hcnt : ∀ k, s < k → ∀ F : SimpleGraph (Fin k), compCount G F = compCount H F) :
    ∃ e : {C : G.ConnectedComponent // s < compSize G C} ≃
          {D : H.ConnectedComponent // s < compSize H D},
      ∀ C, Nonempty (compGraph G C.1 ≃g compGraph H (e C).1) := by
  let S : Finset G.ConnectedComponent := Finset.univ.filter fun C => s < compSize G C
  let T : Finset H.ConnectedComponent := Finset.univ.filter fun D => s < compSize H D
  let R : G.ConnectedComponent ⊕ H.ConnectedComponent →
          G.ConnectedComponent ⊕ H.ConnectedComponent → Prop :=
    fun x y => match x, y with
      | Sum.inl C₁, Sum.inl C₂ => Nonempty (compGraph G C₁ ≃g compGraph G C₂)
      | Sum.inl C₁, Sum.inr D₂ => Nonempty (compGraph G C₁ ≃g compGraph H D₂)
      | Sum.inr D₁, Sum.inl C₂ => Nonempty (compGraph H D₁ ≃g compGraph G C₂)
      | Sum.inr D₁, Sum.inr D₂ => Nonempty (compGraph H D₁ ≃g compGraph H D₂)
  have hR : Equivalence R := {
    refl := fun x => by cases x <;> exact ⟨SimpleGraph.Iso.refl⟩
    symm := by
      intro x y h
      cases x <;> cases y <;> obtain ⟨f⟩ := h <;> exact ⟨f.symm⟩
    trans := by
      intro x y z h1 h2
      cases x <;> cases y <;> cases z <;> obtain ⟨f⟩ := h1 <;> obtain ⟨g⟩ := h2 <;>
        exact ⟨f.trans g⟩
  }
  have hcard_eq : ∀ x, (S.filter fun C => R (Sum.inl C) x).card =
      (T.filter fun D => R (Sum.inr D) x).card := by
    intro x
    cases x with
    | inl C₀ =>
      let k := compSize G C₀
      let e0 : C₀.supp ≃ Fin k := Fintype.equivFinOfCardEq (by unfold k compSize; exact Fintype.card_congr (Equiv.refl _))
      let F : SimpleGraph (Fin k) := SimpleGraph.comap e0.symm (compGraph G C₀)
      have hC0F : compGraph G C₀ ≃g F := {
        toEquiv := e0
        map_rel_iff' := by intro a b; simp [F]
      }
      by_cases hk : s < k
      · have hS_eq : S.filter (fun C => R (Sum.inl C) (Sum.inl C₀)) =
            Finset.univ.filter (fun C : G.ConnectedComponent => Nonempty (compGraph G C ≃g F)) := by
          ext C
          simp only [S, R, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨f⟩⟩
            exact ⟨f.trans hC0F⟩
          · rintro ⟨f⟩
            have hck : compSize G C = k := compGraph_card_eq_of_iso G C F ⟨f⟩
            exact ⟨by omega, ⟨f.trans hC0F.symm⟩⟩
        have hT_eq : T.filter (fun D => R (Sum.inr D) (Sum.inl C₀)) =
            Finset.univ.filter (fun D : H.ConnectedComponent => Nonempty (compGraph H D ≃g F)) := by
          ext D
          simp only [T, R, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨f⟩⟩
            exact ⟨f.trans hC0F⟩
          · rintro ⟨f⟩
            have hdk : compSize H D = k := compGraph_card_eq_of_iso H D F ⟨f⟩
            exact ⟨by omega, ⟨f.trans hC0F.symm⟩⟩
        rw [hS_eq, hT_eq]
        exact hcnt k hk F
      · have hS_e : S.filter (fun C => R (Sum.inl C) (Sum.inl C₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro C hC ⟨f⟩
          have hc : compSize G C = k := compSize_eq_of_iso G G C C₀ ⟨f⟩
          have hs := (Finset.mem_filter.mp hC).2
          omega
        have hT_e : T.filter (fun D => R (Sum.inr D) (Sum.inl C₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro D hD ⟨f⟩
          have hd : compSize H D = k := compSize_eq_of_iso H G D C₀ ⟨f⟩
          have hs := (Finset.mem_filter.mp hD).2
          omega
        rw [hS_e, hT_e, Finset.card_empty, Finset.card_empty]
    | inr D₀ =>
      let k := compSize H D₀
      let e0 : D₀.supp ≃ Fin k := Fintype.equivFinOfCardEq (by unfold k compSize; exact Fintype.card_congr (Equiv.refl _))
      let F : SimpleGraph (Fin k) := SimpleGraph.comap e0.symm (compGraph H D₀)
      have hD0F : compGraph H D₀ ≃g F := {
        toEquiv := e0
        map_rel_iff' := by intro a b; simp [F]
      }
      by_cases hk : s < k
      · have hS_eq : S.filter (fun C => R (Sum.inl C) (Sum.inr D₀)) =
            Finset.univ.filter (fun C : G.ConnectedComponent => Nonempty (compGraph G C ≃g F)) := by
          ext C
          simp only [S, R, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨f⟩⟩
            exact ⟨f.trans hD0F⟩
          · rintro ⟨f⟩
            have hck : compSize G C = k := compGraph_card_eq_of_iso G C F ⟨f⟩
            exact ⟨by omega, ⟨f.trans hD0F.symm⟩⟩
        have hT_eq : T.filter (fun D => R (Sum.inr D) (Sum.inr D₀)) =
            Finset.univ.filter (fun D : H.ConnectedComponent => Nonempty (compGraph H D ≃g F)) := by
          ext D
          simp only [T, R, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨f⟩⟩
            exact ⟨f.trans hD0F⟩
          · rintro ⟨f⟩
            have hdk : compSize H D = k := compGraph_card_eq_of_iso H D F ⟨f⟩
            exact ⟨by omega, ⟨f.trans hD0F.symm⟩⟩
        rw [hS_eq, hT_eq]
        exact hcnt k hk F
      · have hS_e : S.filter (fun C => R (Sum.inl C) (Sum.inr D₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro C hC ⟨f⟩
          have hc : compSize G C = k := compSize_eq_of_iso G H C D₀ ⟨f⟩
          have hs := (Finset.mem_filter.mp hC).2
          omega
        have hT_e : T.filter (fun D => R (Sum.inr D) (Sum.inr D₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro D hD ⟨f⟩
          have hd : compSize H D = k := compSize_eq_of_iso H H D D₀ ⟨f⟩
          have hs := (Finset.mem_filter.mp hD).2
          omega
        rw [hS_e, hT_e, Finset.card_empty, Finset.card_empty]
  obtain ⟨eST, heST⟩ := finset_equiv_of_rel_card_eq R hR S.card S T rfl hcard_eq
  let eS : {C : G.ConnectedComponent // s < compSize G C} ≃ {C // C ∈ S} :=
    Equiv.subtypeEquivRight fun C => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  let eT : {D // D ∈ T} ≃ {D : H.ConnectedComponent // s < compSize H D} :=
    Equiv.subtypeEquivRight fun D => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨(eS.trans eST).trans eT, fun C => ?_⟩
  exact heST (eS C)

private lemma comp_card_lt_of_disconnected {n : ℕ} (K : SimpleGraph (Fin n))
    (hdisc : ¬ K.Connected) (C : K.ConnectedComponent) :
    compSize K C < n := by
  by_contra hge
  have hle : compSize K C ≤ n := by
    unfold compSize
    exact (Fintype.card_subtype_le _).trans (by simp)
  have heq : compSize K C = n := by omega
  have hall : ∀ x : Fin n, x ∈ C.supp := by
    have hfilt : ((Finset.univ : Finset (Fin n)).filter fun x => x ∈ C.supp).card = n := by
      rw [← Fintype.card_subtype]
      have h1 : Fintype.card {x : Fin n // x ∈ C.supp} = compSize K C :=
        Fintype.card_congr (Equiv.refl _)
      omega
    have huniv : ((Finset.univ : Finset (Fin n)).filter fun x => x ∈ C.supp) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hfilt)
    intro x
    have hx : x ∈ (Finset.univ : Finset (Fin n)).filter fun y => y ∈ C.supp := by
      rw [huniv]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  apply hdisc
  obtain ⟨x₀, _⟩ := C.exists_rep
  have : Nonempty (Fin n) := ⟨x₀⟩
  refine ⟨fun a b => ?_⟩
  have ha : K.connectedComponentMk a = C := (ConnectedComponent.mem_supp_iff _ _).mp (hall a)
  have hb : K.connectedComponentMk b = C := (ConnectedComponent.mem_supp_iff _ _).mp (hall b)
  exact ConnectedComponent.exact (ha.trans hb.symm)

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R3.H2 := by
  intro n G H hn hdeck hdeg hbounds hdiscG
  have hdiscH : ¬ H.Connected := by
    intro hconnH
    obtain ⟨u, hu⟩ := exists_connected_card_of_connected (by omega) H hconnH
    obtain ⟨f⟩ := hdeck u
    have hconnG_u : (G.induce {u}ᶜ).Connected := connected_congr f.symm hu
    exact not_connected_card_of_disconnected G (fun v => (hbounds v).1) hdiscG u hconnG_u
  have hdown : ∀ d : ℕ, ∀ k : ℕ, n - d ≤ k →
      ∀ F : SimpleGraph (Fin k), compCount G F = compCount H F := by
    intro d
    induction d with
    | zero =>
      intro k hk F
      have hG0 : compCount G F = 0 := by
        unfold compCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _ h
        have hc := compGraph_card_eq_of_iso G C F h
        have hlt := comp_card_lt_of_disconnected G hdiscG C
        omega
      have hH0 : compCount H F = 0 := by
        unfold compCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro D _ h
        have hd := compGraph_card_eq_of_iso H D F h
        have hlt := comp_card_lt_of_disconnected H hdiscH D
        omega
      rw [hG0, hH0]
    | succ d ih =>
      intro k hk F
      by_cases hkgt : n - d ≤ k
      · exact ih k hkgt F
      · have hkeq : k = n - (d + 1) := by omega
        have hklt : k < n := by omega
        have hcnt_gt : ∀ m, k < m → ∀ M : SimpleGraph (Fin m), compCount G M = compCount H M :=
          fun m hm M => ih m (by omega) M
        obtain ⟨e, he⟩ := comp_equiv_of_compCount_eq G H k hcnt_gt
        have hsum_del :
            (∑ C ∈ (Finset.univ : Finset G.ConnectedComponent).filter (fun C => k < compSize G C),
              delCompCount G C F) =
            (∑ D ∈ (Finset.univ : Finset H.ConnectedComponent).filter (fun D => k < compSize H D),
              delCompCount H D F) := by
          have h1 :
              (∑ C ∈ (Finset.univ : Finset G.ConnectedComponent).filter (fun C => k < compSize G C),
                delCompCount G C F) =
              ∑ C : {C : G.ConnectedComponent // k < compSize G C}, delCompCount G C.1 F := by
            symm
            refine Finset.sum_bij (fun C _ => C.1) ?_ ?_ ?_ ?_
            · intro C _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩
            · intro C₁ _ C₂ _ h; exact Subtype.ext h
            · intro C hC; exact ⟨⟨C, (Finset.mem_filter.mp hC).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          have h2 :
              (∑ D ∈ (Finset.univ : Finset H.ConnectedComponent).filter (fun D => k < compSize H D),
                delCompCount H D F) =
              ∑ D : {D : H.ConnectedComponent // k < compSize H D}, delCompCount H D.1 F := by
            symm
            refine Finset.sum_bij (fun D _ => D.1) ?_ ?_ ?_ ?_
            · intro D _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩
            · intro D₁ _ D₂ _ h; exact Subtype.ext h
            · intro D hD; exact ⟨⟨D, (Finset.mem_filter.mp hD).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [h1, h2]
          refine Fintype.sum_equiv e _ _ fun C => ?_
          obtain ⟨iso⟩ := he C
          exact delCompCount_congr G H C.1 (e C).1 iso F
        have hsum_deck :
            ∑ v : Fin n, compCount (G.induce {v}ᶜ) F =
            ∑ v : Fin n, compCount (H.induce {v}ᶜ) F := by
          refine Finset.sum_congr rfl fun v _ => ?_
          obtain ⟨fv⟩ := hdeck v
          exact compCount_congr _ _ fv F
        have hGsum := sum_compCount_induce_compl G F
        have hHsum := sum_compCount_induce_compl H F
        have hmul : (n - k) * compCount G F = (n - k) * compCount H F := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hall_cnt : ∀ k, 0 < k → ∀ F : SimpleGraph (Fin k), compCount G F = compCount H F :=
    fun k _ F => hdown n k (by omega) F
  obtain ⟨eComp, heComp⟩ := comp_equiv_of_compCount_eq G H 0 hall_cnt
  have hGpos : ∀ C : G.ConnectedComponent, 0 < compSize G C := by
    intro C
    obtain ⟨x, hx⟩ := C.exists_rep
    unfold compSize
    exact Fintype.card_pos_iff.mpr ⟨⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr hx⟩⟩
  have hHpos : ∀ D : H.ConnectedComponent, 0 < compSize H D := by
    intro D
    obtain ⟨x, hx⟩ := D.exists_rep
    unfold compSize
    exact Fintype.card_pos_iff.mpr ⟨⟨x, (ConnectedComponent.mem_supp_iff _ _).mpr hx⟩⟩
  let eC : G.ConnectedComponent ≃ H.ConnectedComponent := {
    toFun := fun C => (eComp ⟨C, hGpos C⟩).1
    invFun := fun D => (eComp.symm ⟨D, hHpos D⟩).1
    left_inv := fun C => by
      have h := eComp.symm_apply_apply ⟨C, hGpos C⟩
      exact congrArg Subtype.val h
    right_inv := fun D => by
      have h := eComp.apply_symm_apply ⟨D, hHpos D⟩
      exact congrArg Subtype.val h
  }
  have hisoC : ∀ C : G.ConnectedComponent, compGraph G C ≃g compGraph H (eC C) :=
    fun C => Classical.choice (heComp ⟨C, hGpos C⟩)
  let eSigG : Fin n ≃ Σ C : G.ConnectedComponent, C.supp := {
    toFun := fun v => ⟨G.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
    invFun := fun p => p.2.1
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨C, ⟨v, hv⟩⟩
      have hC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
      subst hC
      rfl
  }
  let eSigH : (Σ D : H.ConnectedComponent, D.supp) ≃ Fin n := {
    toFun := fun p => p.2.1
    invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
    left_inv := by
      rintro ⟨D, ⟨v, hv⟩⟩
      have hD : H.connectedComponentMk v = D := (ConnectedComponent.mem_supp_iff _ _).mp hv
      subst hD
      rfl
    right_inv := fun _ => rfl
  }
  let eMid : (Σ C : G.ConnectedComponent, C.supp) ≃ (Σ D : H.ConnectedComponent, D.supp) :=
    Equiv.sigmaCongr eC (fun C => (hisoC C).toEquiv)
  let eTot : Fin n ≃ Fin n := (eSigG.trans eMid).trans eSigH
  refine ⟨⟨eTot, ?_⟩⟩
  intro a b
  have hcomp_a : H.connectedComponentMk (eTot a) = eC (G.connectedComponentMk a) := by
    have hmem := ((hisoC (G.connectedComponentMk a)) ⟨a, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩).2
    exact (ConnectedComponent.mem_supp_iff _ _).mp hmem
  have hcomp_b : H.connectedComponentMk (eTot b) = eC (G.connectedComponentMk b) := by
    have hmem := ((hisoC (G.connectedComponentMk b)) ⟨b, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩).2
    exact (ConnectedComponent.mem_supp_iff _ _).mp hmem
  by_cases hsame : G.connectedComponentMk a = G.connectedComponentMk b
  · let C := G.connectedComponentMk a
    have haC : a ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hbC : b ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hsame.symm
    have hfa : eTot a = (hisoC C ⟨a, haC⟩).1 := rfl
    have hfb : eTot b = (hisoC C ⟨b, hbC⟩).1 := by
      have hgen : ∀ (C' : G.ConnectedComponent) (hEq : G.connectedComponentMk b = C') (hb' : b ∈ C'.supp),
          eTot b = (hisoC C' ⟨b, hb'⟩).1 := by
        intro C' hEq
        cases hEq
        intro hb'
        rfl
      exact hgen C hsame.symm hbC
    rw [hfa, hfb]
    exact (hisoC C).map_rel_iff (a := ⟨a, haC⟩) (b := ⟨b, hbC⟩)
  · constructor
    · intro hadj
      have hEq : H.connectedComponentMk (eTot a) = H.connectedComponentMk (eTot b) :=
        ConnectedComponent.sound hadj.reachable
      rw [hcomp_a, hcomp_b] at hEq
      exact absurd (eC.injective hEq) hsame
    · intro hadj
      exact absurd (ConnectedComponent.sound hadj.reachable) hsame
