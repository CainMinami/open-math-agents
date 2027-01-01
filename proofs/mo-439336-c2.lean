import OMAStatements.S_mo_439336_c2

open SimpleGraph OMA.S_mo_439336_c2

namespace ProfileOrder

variable {U V W T : Type}

private lemma directed (D : U → U → Prop) (hd : ∀ x, ¬ D x x) (G : SimpleGraph V) :
    Nat.card (RelHom D G.Adj) = Nat.card (fromRel D →g G) := by
  apply Nat.card_congr
  refine ⟨fun f => ⟨f, ?_⟩, fun f => ⟨f, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro a b h
    rcases h.2 with h | h
    · exact f.map_rel h
    · exact (f.map_rel h).symm
  · intro a b h
    exact f.map_rel ⟨fun e => hd a (e ▸ h), Or.inl h⟩

private lemma identification (G : SimpleGraph V) (H : SimpleGraph W) :
    HomLE G H ↔ LovaszLE G H := by
  constructor
  · intro h U _ _ D
    by_cases hd : ∀ x, ¬ D x x
    · rw [directed D hd G, directed D hd H]
      exact h U (fromRel D)
    · push Not at hd
      obtain ⟨x, hx⟩ := hd
      let emptyHom : IsEmpty (RelHom D G.Adj) := ⟨fun f => (f.map_rel hx).ne rfl⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
  · intro h U _ F
    cases isEmpty_or_nonempty U with
    | inl he => simp
    | inr hn => exact h U F.Adj

private lemma factor (F : SimpleGraph U) (G : SimpleGraph V) [Fintype U] :
    Nat.card (F →g G) = Nat.card (∀ c : F.ConnectedComponent, c.toSimpleGraph →g G) := by
  apply Nat.card_congr
  refine ⟨fun f c => ⟨fun x => f x.val, fun h => f.map_rel h⟩,
    F.homOfConnectedComponents, fun _ => rfl, ?_⟩
  intro f
  funext c
  apply DFunLike.ext
  rintro ⟨x, hx⟩
  change F.connectedComponentMk x = c at hx
  subst c
  rfl

private lemma connectedTests [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HomLE G H ↔ ∀ (U : Type) [Fintype U] (F : SimpleGraph U), F.Connected →
        Nat.card (F →g G) ≤ Nat.card (F →g H) := by
  classical
  refine ⟨fun h U _ F _ => h U F, ?_⟩
  intro h U _ F
  let _ := Fintype.ofFinite F.ConnectedComponent
  rw [factor F G, factor F H, Nat.card_pi, Nat.card_pi]
  apply Finset.prod_le_prod'
  intro c _
  let _ := Fintype.ofFinite c.supp
  exact h _ c.toSimpleGraph c.connected_toSimpleGraph

/- 连通图的像落在不交并的一侧。选一个顶点判定是哪一侧。 -/
private lemma sumCount [Fintype U] [Fintype V] [Fintype T]
    (F : SimpleGraph U) (hc : F.Connected) (G : SimpleGraph V) (K : SimpleGraph T) :
    Nat.card (F →g (G ⊕g K)) = Nat.card (F →g G) + Nat.card (F →g K) := by
  obtain ⟨u⟩ := hc.nonempty
  let join : ((F →g G) ⊕ (F →g K)) → (F →g (G ⊕g K)) :=
    Sum.elim (fun f => ⟨fun x => .inl (f x), fun h => f.map_rel h⟩)
      (fun f => ⟨fun x => .inr (f x), fun h => f.map_rel h⟩)
  rw [← Nat.card_sum, eq_comm]
  apply Nat.card_congr
  refine Equiv.ofBijective join ⟨?_, ?_⟩
  · rintro (f | f) (g | g) h
    · exact congrArg Sum.inl (DFunLike.ext _ _ fun x =>
        Sum.inl.inj (DFunLike.congr_fun h x))
    · exact False.elim (Sum.inl_ne_inr (DFunLike.congr_fun h u))
    · exact False.elim (Sum.inr_ne_inl (DFunLike.congr_fun h u))
    · exact congrArg Sum.inr (DFunLike.ext _ _ fun x =>
        Sum.inr.inj (DFunLike.congr_fun h x))
  · intro f
    cases hu : f u with
    | inl v =>
      have left : ∀ x, ∃ y : V, f x = Sum.inl y := by
        intro x
        have r := (hc.preconnected u x).map f
        rw [hu] at r
        cases hx : f x with
        | inl y => exact ⟨y, rfl⟩
        | inr y =>
          rw [hx] at r
          exact (not_reachable_sum_inl_inr v y r).elim
      choose g hg using left
      refine ⟨.inl ⟨g, ?_⟩, DFunLike.ext _ _ fun x => (hg x).symm⟩
      intro a b hab
      have h := f.map_rel hab
      rw [hg a, hg b] at h
      exact h
    | inr v =>
      have right : ∀ x, ∃ y : T, f x = Sum.inr y := by
        intro x
        have r := (hc.preconnected x u).map f
        rw [hu] at r
        cases hx : f x with
        | inr y => exact ⟨y, rfl⟩
        | inl y =>
          rw [hx] at r
          exact (not_reachable_sum_inl_inr y v r).elim
      choose g hg using right
      refine ⟨.inr ⟨g, ?_⟩, DFunLike.ext _ _ fun x => (hg x).symm⟩
      intro a b hab
      have h := f.map_rel hab
      rw [hg a, hg b] at h
      exact h

private lemma cancelSum [Fintype V] [Fintype W] [Fintype T]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph T) :
    HomLE (G ⊕g K) (H ⊕g K) ↔ HomLE G H := by
  rw [connectedTests, connectedTests G H]
  constructor
  · intro h U _ F hc
    have h' := h U F hc
    rw [sumCount F hc G K, sumCount F hc H K] at h'
    exact Nat.le_of_add_le_add_right h'
  · intro h U _ F hc
    rw [sumCount F hc G K, sumCount F hc H K]
    exact Nat.add_le_add_right (h U F hc) _

/- a Campo 的重排构造。触及 M 的 X 色才需要改变。 -/
private lemma rearrangement [Fintype V] (G : SimpleGraph V) (M X Y : Set V) (β : V → V)
    (hX : Disjoint M X) (hY : Disjoint M Y)
    (gap : ∀ m ∈ M, ∀ y ∈ Y, ¬ G.Adj m y) (bij : Set.BijOn β X Y)
    (inside : ∀ x ∈ X, ∀ z ∈ X, G.Adj x z → G.Adj (β x) (β z))
    (outside : ∀ x ∈ X, ∀ z ∉ M, G.Adj x z → G.Adj (β x) z) :
    HomLE G (rearrange G M X β) := by
  classical
  intro U _ F
  have offX {x} (hx : x ∈ X) : x ∉ M := fun hm => Set.disjoint_left.mp hX hm hx
  have offY {x} (hx : x ∈ X) : β x ∉ M :=
    fun hm => Set.disjoint_left.mp hY hm (bij.mapsTo hx)
  have keep {a b} (hab : G.Adj a b) (ha : ¬(a ∈ M ∧ b ∈ X))
      (hb : ¬(b ∈ M ∧ a ∈ X)) : (rearrange G M X β).Adj a b :=
    ⟨hab.ne, Or.inl (Or.inl ⟨hab, ha, hb⟩)⟩
  have single {a b} (hab : G.Adj a b) (ha : a ∈ X) :
      (rearrange G M X β).Adj (β a) b := by
    by_cases hb : b ∈ M
    · exact ⟨fun e => offY ha (e.symm ▸ hb),
        Or.inr (Or.inr ⟨hb, a, ha, hab.symm, rfl⟩)⟩
    · exact keep (outside a ha b hb hab) (fun h => offY ha h.1) (fun h => hb h.1)
  let move (f : F →g G) (x : U) := f x ∈ X ∧ ∃ z, F.Adj x z ∧ f z ∈ M
  let encode (f : F →g G) (x : U) := if move f x then β (f x) else f x
  have edge (f : F →g G) {a b} (hab : F.Adj a b) :
      (rearrange G M X β).Adj (encode f a) (encode f b) := by
    have h := f.map_rel hab
    by_cases ha : move f a <;> by_cases hb : move f b <;> simp only [encode, ha, hb, if_true, if_false]
    · exact keep (inside _ ha.1 _ hb.1 h) (fun e => offY ha.1 e.1) (fun e => offY hb.1 e.1)
    · exact single h ha.1
    · exact (single h.symm hb.1).symm
    · exact keep h (fun e => hb ⟨e.2, a, hab.symm, e.1⟩) (fun e => ha ⟨e.2, b, hab, e.1⟩)
  have memM (f : F →g G) (x : U) : encode f x ∈ M ↔ f x ∈ M := by
    by_cases h : move f x
    · simp [encode, h, offX h.1, offY h.1]
    · simp [encode, h]
  /- 从输出恢复改映顶点集。原图中 M 和 Y 间没有边。 -/
  have detect (f : F →g G) (x : U) :
      move f x ↔ encode f x ∈ Y ∧ ∃ z, F.Adj x z ∧ encode f z ∈ M := by
    constructor
    · intro h
      obtain ⟨z, hz, hm⟩ := h.2
      exact ⟨by simpa only [encode, if_pos h] using bij.mapsTo h.1,
        z, hz, (memM f z).mpr hm⟩
    · rintro ⟨hy, z, hz, hm⟩
      by_contra h
      rw [show encode f x = f x from if_neg h] at hy
      exact gap _ ((memM f z).mp hm) _ hy (f.map_rel hz.symm)
  let injMap : (F →g G) → (F →g rearrange G M X β) :=
    fun f => ⟨encode f, fun h => edge f h⟩
  apply Nat.card_le_card_of_injective injMap
  intro f g he
  have eq : encode f = encode g := funext fun x => DFunLike.congr_fun he x
  apply DFunLike.ext
  intro x
  have same : move f x ↔ move g x := by rw [detect, detect, eq]
  have e := congrFun eq x
  by_cases hf : move f x
  · have hg := same.mp hf
    apply bij.injOn hf.1 hg.1
    simpa only [encode, if_pos hf, if_pos hg] using e
  · simpa only [encode, if_neg hf, if_neg (mt same.mpr hf)] using e

/- 把两条不相交边 0–1 和 2–3 改成 0–2 和 2–3，顶点 1 因而孤立。 -/
private lemma strictExample :
    ∃ G H : SimpleGraph (Fin 4), HomLE G H ∧ ¬ ∃ f : G →g H, Function.Injective f := by
  let G := fromRel fun a b : Fin 4 => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
  let M : Set (Fin 4) := {0}
  let X : Set (Fin 4) := {1}
  let Y : Set (Fin 4) := {2}
  let β : Fin 4 → Fin 4 := fun _ => 2
  let H := rearrange G M X β
  refine ⟨G, H, rearrangement G M X Y β ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · simp [M, X]
  · simp [M, Y]
  · simp [M, Y, G, fromRel_adj]
  · exact ⟨by simp [Set.MapsTo, X, Y, β], by simp [Set.InjOn, X],
      by simp [Set.SurjOn, X, Y, β]⟩
  · simp [X]
  · simp [X, M, G, fromRel_adj, β]
    grind
  · rintro ⟨f, hf⟩
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf 1
    have covered : ∀ a, ∃ b, G.Adj a b := by
      simp only [G, fromRel_adj]
      decide
    obtain ⟨y, hy⟩ := covered x
    have edge := f.map_rel hy
    rw [hx] at edge
    have isolated : ∀ b, ¬ H.Adj 1 b := by
      simp [H, rearrange, G, fromRel_adj, M, X, β]
    exact isolated _ edge

end ProfileOrder

open ProfileOrder

theorem OMA.solution : type_of% @OMA.S_mo_439336_c2.main := by
  refine ⟨?_, fun _ _ => rearrangement, strictExample⟩
  intro V W _ _ G H
  exact ⟨identification G H, connectedTests G H, fun _ _ => cancelSum G H⟩
