import OMAReductions.R_Erdos599_erdos_599_R1

-- Step Erdos599.erdos_599.R1.H1: hypothesis H1 of reduction Erdos599.erdos_599.R1
-- Reduction credit: @dk8827. This proof: @koolkao (original).

/-!
Informal plan (existence of a maximal wave, after Aharoni and Berger 2009, Section 3).

* A wave is a family of disjoint finite paths (lists of vertices), one from each vertex of a
  subset `D ⊆ A`, whose set `ter W` of last vertices separates `A` from `B` (every walk).
* `Qs X` is the set of vertices reachable from `A` by a walk that avoids `X`; its complement is
  the part of the graph after `X`. Every non-terminal vertex of a wave path lies in `Qs (ter W)`.
* `W ≤ W'` when `W'` keeps some paths of `W` and extends each kept path by vertices that lie
  after `ter W` and outside `ter W`. This relation is reflexive and transitive.
* Zorn: a chain of waves is bounded by the wave made of the paths that eventually stop
  changing. The terminals of this limit separate: a walk from `A` to `B` is finite, so one of
  its vertices is terminal in cofinally many waves of the chain, and a path whose end is
  terminal later in the chain is never extended in between.
* Take a maximal wave `M`, `S = ter M` and `R = (Qs S)ᶜ`. If a wave `Q` from `S` in `G[R]`
  missed a vertex of `S`, gluing `Q` onto `M` would give a wave strictly above `M` (it drops a
  path), contradicting maximality. Its terminals separate because every walk from `A` to `B`
  has a final segment that starts in `S` and stays in `R`.
-/

namespace OMA.Erdos599H1

open SimpleGraph

structure PW (V : Type) where
  D : Set V
  P : V → List V

variable {V : Type}

def ter (W : PW V) : Set V := {x | ∃ a ∈ W.D, (W.P a).getLast? = some x}

def Qs (G : SimpleGraph V) (A X : Set V) : Set V :=
  {y | ∃ a ∈ A, ∃ w : G.Walk a y, ∀ z ∈ w.support, z ∉ X}

structure IsWave (G : SimpleGraph V) (A B : Set V) (W : PW V) : Prop where
  sub : W.D ⊆ A
  walk : ∀ a ∈ W.D, ∃ b, ∃ p : G.Walk a b, p.IsPath ∧ p.support = W.P a
  disj : ∀ a ∈ W.D, ∀ a' ∈ W.D, a ≠ a' → ∀ x ∈ W.P a, x ∉ W.P a'
  sep : ∀ u ∈ A, ∀ v ∈ B, ∀ w : G.Walk u v, ∃ x ∈ w.support, x ∈ ter W

/-- `W'` continues `W`: it keeps some of the paths of `W` and extends them beyond `ter W`. -/
def Le (G : SimpleGraph V) (A : Set V) (W W' : PW V) : Prop :=
  ∀ a ∈ W'.D, a ∈ W.D ∧ ∃ e, W'.P a = W.P a ++ e ∧ ∀ v ∈ e, v ∉ Qs G A (ter W) ∧ v ∉ ter W

variable (G : SimpleGraph V) (A B : Set V)

lemma not_mem_Qs {X : Set V} {x : V} (hx : x ∈ X) : x ∉ Qs G A X :=
  fun ⟨_, _, w, hw⟩ => hw x w.end_mem_support hx

lemma last_support {u v : V} (p : G.Walk u v) : p.support.getLast? = some v := by
  simp [List.getLast?_eq_some_getLast]

lemma walk_to {W : PW V} (hW : IsWave G A B W) {a v : V} (ha : a ∈ W.D)
    (hl : (W.P a).getLast? = some v) : ∃ p : G.Walk a v, p.IsPath ∧ p.support = W.P a := by
  obtain ⟨b, p, hp, hs⟩ := hW.walk a ha
  obtain rfl : b = v := Option.some.inj (by rw [← last_support G p, hs, hl])
  exact ⟨p, hp, hs⟩

/-- Every vertex of a wave path other than its last one is reachable from `A` avoiding `ter W`. -/
lemma interior {W : PW V} (hW : IsWave G A B W) {a y : V} (ha : a ∈ W.D) (hy : y ∈ W.P a)
    (hyQ : y ∉ Qs G A (ter W)) : (W.P a).getLast? = some y := by
  classical
  obtain ⟨b, p, hp, hs⟩ := hW.walk a ha
  rw [← hs] at hy ⊢
  rw [last_support]
  by_contra h
  refine hyQ ⟨a, hW.sub ha, p.takeUntil y hy, fun z hz ⟨a', ha', hl⟩ => ?_⟩
  obtain rfl : a' = a := by_contra fun hne => hW.disj a' ha' a ha hne z (List.mem_of_getLast? hl)
    (hs ▸ p.support_takeUntil_subset_support hy hz)
  rw [← hs, last_support, Option.some.injEq] at hl
  subst hl
  exact Walk.endpoint_notMem_support_takeUntil hp hy (h ∘ congrArg some) hz

lemma ter_after {W W' : PW V} (h : Le G A W W') {x : V} (hx : x ∈ ter W') :
    x ∉ Qs G A (ter W) := by
  obtain ⟨a, ha, hl⟩ := hx
  obtain ⟨ha', e, he, hev⟩ := h a ha
  rw [he, List.getLast?_append, Option.or_eq_some_iff] at hl
  rcases hl with hl | ⟨-, hl⟩
  · exact (hev x (List.mem_of_getLast? hl)).1
  · exact not_mem_Qs G A ⟨a, ha', hl⟩

lemma Le_trans {W W' W'' : PW V} (hW : IsWave G A B W) (h₁ : Le G A W W') (h₂ : Le G A W' W'') :
    Le G A W W'' := by
  classical
  intro a ha
  obtain ⟨ha', e₂, he₂, hv₂⟩ := h₂ a ha
  obtain ⟨ha'', e₁, he₁, hv₁⟩ := h₁ a ha'
  refine ⟨ha'', e₁ ++ e₂, by simp [he₂, he₁], fun v hv => ?_⟩
  rcases List.mem_append.1 hv with hv | hv
  · exact hv₁ v hv
  obtain ⟨hvQ, hvX⟩ := hv₂ v hv
  refine ⟨fun ⟨b, hb, w, hw⟩ => hvQ ⟨b, hb, w, fun z hz hz' => ter_after G A h₁ hz'
    ⟨b, hb, w.takeUntil z hz, fun t ht => hw t (w.support_takeUntil_subset_support hz ht)⟩⟩,
    fun ⟨c, hc, hl⟩ => ?_⟩
  obtain ⟨p, -, hs⟩ := walk_to G A B hW hc hl
  refine hvQ ⟨c, hW.sub hc, p, fun z hz hz' => hvX ?_⟩
  rwa [Option.some.inj (hl.symm.trans (interior G A B hW hc (hs ▸ hz) (ter_after G A h₁ hz')))]

/-- Every chain of waves has an upper bound: take the paths that eventually stop changing. -/
lemma chain_ub (c : Set {W // IsWave G A B W})
    (hc : IsChain (fun W W' : {W // IsWave G A B W} => Le G A W.1 W'.1) c) (hne : c.Nonempty) :
    ∃ ub : {W // IsWave G A B W}, ∀ W ∈ c, Le G A W.1 ub.1 := by
  classical
  have hrefl : ∀ W : PW V, Le G A W W := fun _ _ ha => ⟨ha, [], by simp, by simp⟩
  have : Std.Refl fun W W' : {W // IsWave G A B W} => Le G A W.1 W'.1 := ⟨fun W => hrefl W.1⟩
  have hup := hc.directedOn
  let stable (a : V) (i : {W // IsWave G A B W}) : Prop :=
    i ∈ c ∧ a ∈ i.1.D ∧ ∀ j ∈ c, Le G A i.1 j.1 → a ∈ j.1.D ∧ j.1.P a = i.1.P a
  have : Nonempty {W // IsWave G A B W} := ⟨hne.some⟩
  choose! f hf using fun a (h : ∃ i, stable a i) => h
  let L : PW V := ⟨{a | ∃ i, stable a i}, fun a => (f a).1.P a⟩
  have hLP : ∀ a i, stable a i → L.P a = i.1.P a := fun a i hi => by
    have hw := hf a ⟨i, hi⟩
    obtain ⟨m, hm, hwm, him⟩ := hup _ hw.1 _ hi.1
    exact (hw.2.2 m hm hwm).2.symm.trans (hi.2.2 m hm him).2
  have hLwave : IsWave G A B L := by
    refine ⟨fun a ⟨i, hi⟩ => i.2.sub hi.2.1, fun a ⟨i, hi⟩ => hLP a i hi ▸ i.2.walk a hi.2.1,
      fun a ⟨i, hi⟩ a' ⟨i', hi'⟩ hne' => ?_, fun u hu v hv w => ?_⟩
    · obtain ⟨m, hm, him, hi'm⟩ := hup i hi.1 i' hi'.1
      rw [hLP a i hi, hLP a' i' hi', ← (hi.2.2 m hm him).2, ← (hi'.2.2 m hm hi'm).2]
      exact m.2.disj a (hi.2.2 m hm him).1 a' (hi'.2.2 m hm hi'm).1 hne'
    · have hcof : ∃ x ∈ w.support, ∀ j ∈ c, ∃ k ∈ c, Le G A j.1 k.1 ∧ x ∈ ter k.1 := by
        by_contra! hno
        obtain ⟨m, hm, hml⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
          (f := fun j : {W // IsWave G A B W} => {x | ∀ k ∈ c, Le G A j.1 k.1 → x ∉ ter k.1})
          (s := w.support.toFinset) hne
          (fun i hi j hj => by
            obtain ⟨m, hm, him, hjm⟩ := hup i hi j hj
            exact ⟨m, hm, fun x hx k hk h => hx k hk (Le_trans G A B i.2 him h),
              fun x hx k hk h => hx k hk (Le_trans G A B j.2 hjm h)⟩)
          (fun x hx => by simpa using hno x (List.mem_toFinset.1 hx))
        obtain ⟨x, hx, hxm⟩ := m.2.sep u hu v hv w
        exact hml (List.mem_toFinset.2 hx) m hm (hrefl _) hxm
      obtain ⟨x, hxw, hx⟩ := hcof
      obtain ⟨k₀, hk₀, -, a, ha, hla⟩ := hx _ hne.some_mem
      have hst : stable a k₀ := by
        refine ⟨hk₀, ha, fun j hj hkj => ?_⟩
        obtain ⟨k, hk, hjk, a', ha', hl⟩ := hx j hj
        obtain ⟨hak, e, he, hev⟩ := Le_trans G A B k₀.2 hkj hjk a' ha'
        rw [he, List.getLast?_append, Option.or_eq_some_iff] at hl
        rcases hl with hl | ⟨h1, h2⟩
        · exact ((hev x (List.mem_of_getLast? hl)).2 ⟨a, ha, hla⟩).elim
        obtain rfl : a = a' := by_contra fun hne =>
          k₀.2.disj a ha a' hak hne x (List.mem_of_getLast? hla) (List.mem_of_getLast? h2)
        rw [List.getLast?_eq_none_iff.1 h1, List.append_nil] at he
        obtain ⟨haj, e₂, he₂, -⟩ := hjk a ha'
        obtain ⟨-, e₁, he₁, -⟩ := hkj a haj
        rw [he, he₁, List.append_assoc, List.self_eq_append_right, List.append_eq_nil_iff] at he₂
        exact ⟨haj, by simp [he₁, he₂.1]⟩
      exact ⟨x, hxw, a, ⟨k₀, hst⟩, by rw [hLP a k₀ hst]; exact hla⟩
  refine ⟨⟨L, hLwave⟩, fun i hi a ⟨k, hk⟩ => ?_⟩
  obtain ⟨m, hm, him, hkm⟩ := hup i hi k hk.1
  obtain ⟨ham, hPm⟩ := hk.2.2 m hm hkm
  rw [hLP a k hk, ← hPm]
  exact him a ham

/-- A walk that meets `X` and ends after `X` has a final segment that starts in `X`
and stays after `X`. -/
lemma suffix (X : Set V) {v : V} (hvR : v ∉ Qs G A X) {y : V} (w : G.Walk y v)
    (hw : ∃ x ∈ w.support, x ∈ X) :
    ∃ x ∈ X, ∃ w₂ : G.Walk x v, ∀ z ∈ w₂.support, z ∈ w.support ∧ z ∉ Qs G A X := by
  classical
  induction w with
  | nil =>
    simp at hw
    exact ⟨_, hw, .nil, by simpa using hvR⟩
  | cons h q ih =>
    by_cases hq : ∃ x ∈ q.support, x ∈ X
    · obtain ⟨x, hx, w₂, hw₂⟩ := ih hvR hq
      exact ⟨x, hx, w₂, fun z hz => ⟨List.mem_cons_of_mem _ (hw₂ z hz).1, (hw₂ z hz).2⟩⟩
    simp [hq] at hw
    refine ⟨_, hw, .cons h q, fun z hz => ⟨hz, ?_⟩⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact not_mem_Qs G A hw
    rintro ⟨a, ha, p, hp⟩
    refine hvR ⟨a, ha, p.append (q.dropUntil z hz), fun t ht htX => ?_⟩
    rcases (Walk.mem_support_append_iff _ _).1 ht with ht | ht
    · exact hp t ht htX
    · exact hq ⟨t, q.support_dropUntil_subset_support hz ht, htX⟩

end OMA.Erdos599H1

open SimpleGraph OMA.Erdos599H1 in
theorem OMA.solution : OMA.R_Erdos599_erdos_599_R1.H1 := by
  intro V G A B _
  classical
  have : Nonempty {W // IsWave G A B W} :=
    ⟨⟨A, fun a => [a]⟩, subset_rfl, fun a _ => ⟨a, .nil, .nil, rfl⟩,
      fun a _ a' _ h x hx hx' => h ((List.mem_singleton.1 hx).symm.trans (List.mem_singleton.1 hx')),
      fun u hu _ _ w => ⟨u, w.start_mem_support, u, hu, rfl⟩⟩
  obtain ⟨M, hM⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun W W' : {W // IsWave G A B W} => Le G A W.1 W'.1) (chain_ub G A B)
    (fun {a _ _} h₁ h₂ => Le_trans G A B a.2 h₁ h₂)
  set X := ter M.1
  set Q := Qs G A X
  choose aOf haD haP using fun s : {r : (Qᶜ : Set V) | r.1 ∈ X} =>
    (s.2 : ∃ a ∈ M.1.D, (M.1.P a).getLast? = some s.1.1)
  choose pOf _ hpOf using fun s => walk_to G A B M.2 (haD s) (haP s)
  refine ⟨Qᶜ, {r | r.1 ∈ X}, aOf, pOf, fun s => M.2.sub (haD s), ?_, ?_, ?_, ?_⟩
  · intro s v hv hvR
    rw [hpOf] at hv
    exact Option.some.inj ((interior G A B M.2 (haD s) hv hvR).symm.trans (haP s))
  · refine fun s t hst => Set.disjoint_left.2 fun v (hs : v ∈ (pOf s).support)
      (ht : v ∈ (pOf t).support) => ?_
    rw [hpOf] at hs ht
    refine M.2.disj _ (haD s) _ (haD t) (fun h => hst ?_) v hs ht
    exact Subtype.ext (Subtype.ext (Option.some.inj ((haP s).symm.trans (h ▸ haP t))))
  · intro u hu v hv w _
    obtain ⟨x, hxw, hxX⟩ := M.2.sep u hu v hv w
    exact ⟨x, hxw, ⟨x, not_mem_Qs G A hxX⟩, hxX, rfl⟩
  · intro H B' T b q hbS hpath hcond hdisj hsep x₀ hx₀
    by_contra hno
    let p : ∀ t : T, G.Walk (b t).1 t.1.1 := fun t => (q t).map (Embedding.induce Qᶜ).toHom
    have tl2 : ∀ t, (p t).support.Nodup := fun t =>
      ((hpath t).map Subtype.val_injective).support_nodup
    have hsup : ∀ t, (p t).support = (q t).support.map Subtype.val := fun t => Walk.support_map _ _
    have tl4 : ∀ t, ∀ y ∈ (p t).support.tail, y ∉ Q ∧ y ∉ X := by
      intro t y hy
      rw [hsup, ← List.map_tail, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z.2, (hcond t).1 z hz⟩
    have tl5 : ∀ t t', t ≠ t' → ∀ y ∈ (p t).support, y ∉ (p t').support := by
      intro t t' hne y hy hy'
      rw [hsup, List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [hsup] at hy'
      exact Set.disjoint_left.1 (hdisj hne) hz
        ((List.mem_map_of_injective Subtype.val_injective).1 hy')
    have tinj : Function.Injective fun t : T => (b t).1 := fun t t' (h : (b t).1 = (b t').1) =>
      by_contra fun hne =>
        tl5 t t' hne _ (p t).start_mem_support (by rw [h]; exact (p t').start_mem_support)
    let W' : PW V := ⟨{a | a ∈ M.1.D ∧ ∃ t : T, (M.1.P a).getLast? = some (b t).1},
      fun a => M.1.P a ++ (M.1.P a).getLast?.elim []
        (Function.extend (fun t : T => (b t).1) (fun t => (p t).support.tail) fun _ => [])⟩
    have hP' : ∀ a t, (M.1.P a).getLast? = some (b t).1 → W'.P a = M.1.P a ++ (p t).support.tail :=
      fun a t ht => by
        show _ ++ _ = _
        rw [ht, Option.elim_some]
        exact congrArg (_ ++ ·) (tinj.extend_apply _ _ t)
    have key : ∀ a ∈ M.1.D, ∀ t, ∀ x ∈ M.1.P a, x ∉ (p t).support.tail := fun a ha t x hx h =>
      (tl4 t x h).2 ⟨a, ha, interior G A B M.2 ha hx (tl4 t x h).1⟩
    have hW' : IsWave G A B W' := by
      refine ⟨fun a ha => M.2.sub ha.1, ?_, ?_, ?_⟩
      · rintro a ⟨ha, t, ht⟩
        obtain ⟨pa, hpa, hs⟩ := walk_to G A B M.2 ha ht
        refine ⟨_, pa.append (p t), ?_, by rw [hP' a t ht, Walk.support_append, hs]⟩
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        exact ⟨hpa.support_nodup, (tl2 t).tail,
          fun x hx y hy hxy => key a ha t x (hs ▸ hx) (hxy ▸ hy)⟩
      · rintro a ⟨ha, t, ht⟩ a' ⟨ha', t', ht'⟩ hne x hx hx'
        rw [hP' a t ht, List.mem_append] at hx
        rw [hP' a' t' ht', List.mem_append] at hx'
        have htt : t ≠ t' := by
          rintro rfl
          exact M.2.disj a ha a' ha' hne _ (List.mem_of_getLast? ht) (List.mem_of_getLast? ht')
        rcases hx with hx | hx <;> rcases hx' with hx' | hx'
        · exact M.2.disj a ha a' ha' hne x hx hx'
        · exact key a ha t' x hx hx'
        · exact key a' ha' t x hx' hx
        · exact tl5 t t' htt x (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hx')
      · intro u hu v hv w
        have hvR : v ∉ Q := fun ⟨c, hc, w', hw'⟩ => by
          obtain ⟨x, hx, hxX⟩ := M.2.sep c hc v hv w'
          exact hw' x hx hxX
        obtain ⟨x, hxX, w₂, hw₂⟩ := suffix G A X hvR w (M.2.sep u hu v hv w)
        have hs := fun z hz => (hw₂ z hz).2
        obtain ⟨y, hy, hyT⟩ := hsep ⟨x, hs x w₂.start_mem_support⟩ hxX ⟨v, hvR⟩ hv
          (w₂.induce Qᶜ hs).bypass (Walk.bypass_isPath _)
        refine ⟨y.1, (hw₂ y.1 (by simpa using Walk.support_bypass_subset_support _ hy)).1, ?_⟩
        obtain ⟨a, ha, hla⟩ := hbS ⟨y, hyT⟩
        obtain ⟨pa, -, hs'⟩ := walk_to G A B M.2 ha hla
        refine ⟨a, ⟨ha, ⟨y, hyT⟩, hla⟩, ?_⟩
        rw [hP' a ⟨y, hyT⟩ hla, ← hs', ← Walk.support_append, last_support]
    obtain ⟨a₀, ha₀, hla₀⟩ := hx₀
    obtain ⟨-, t, ht⟩ := (hM ⟨W', hW'⟩ (fun a ⟨ha, t, ht⟩ => ⟨ha, _, hP' a t ht, tl4 t⟩) a₀ ha₀).1
    exact hno ⟨t, Subtype.ext (Option.some.inj (ht.symm.trans hla₀))⟩
