import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2_H2_R1

/- A projection proof for every first factor of order at most ten.

Each placement can be colored with k colors whenever every dominating
set of the first factor has at least k vertices and k is positive. Each
color projects onto a set covering the requested target columns. Only
the first factor needs to be finite for this conclusion.

The proof combines four ingredients.
* For a partition into k cliques use the Barcalkin–German projection
  argument. It is enough that completing the cliques preserves the lower
  bound. Applied to a cut of the complement, this handles k = 2.
* For three use the Sun–Brešar argument. The local state analysis adapts
  the Lean development in reduction
  VizingConjecture.vizing_conjecture.R3.H2.R2.H2.R1. We use a maximal
  partial assignment with its own witnesses to allow infinite partners.
* For four use the finite certificates from the companion proof of
  the rank-four case. Graph search and certificate discharge are verified
  by kernel reduction. Ordinary cases use single colors and flexible
  pairs, with a separate relative three-color argument for a leaf or an
  isolated vertex. Vizing’s inequality in this case was previously announced
  by Han, aiXiv 2611.03001 (a preprint), for domination number four and
  at most eleven vertices, also by finite certificates. This file gives
  a separate Lean proof for the bound needed here.
  See also Chen, hexagon 2612.05891 for the palette approach.
* At least five colors require either an isolated vertex or a graph of
  order twice the lower bound. In the latter case Hall gives a partition
  into pairs from a maximal independent set. For comparison, the proof
  of R3.H2.R2.H2.R1.H2.R1.H1 uses private neighbors.

The final application needs only that subsets of the active columns
covering W have size at least b. The small-order conclusion is proved
here for the stated branch without the extra upper bound on W.
-/

open SimpleGraph Finset

namespace PairedDomination
variable {α β : Type} [DecidableEq α]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/672bb61b9b7aaf84169307998ef0ad935687dbdb/reductions/VizingConjecture.vizing_conjecture.R3.H2.R2.H2.R1.lean (via LTS Wiki)
/-- Version of the state assignment lemma allowing an infinite graph.
A partial assignment records its own witnesses. This is preserved by
unions of chains. At a maximal assignment, any remaining vertex could
be added alone or with its unassigned witness. -/
theorem vz3_schedule {β σ : Type} (A : Set β)
    (St : β → Set σ) (w : β → β) (R : β → β → σ → σ → Prop)
    (hA1 : ∀ y, y ∉ A → ∃ s, s ∈ St y)
    (hA2 : ∀ y ∈ A, w y ≠ y ∧ ∀ s' ∈ St (w y), ∃ s ∈ St y, R y (w y) s s')
    (hA3 : ∀ y ∈ A, w y ∈ A → ∃ s ∈ St y, ∃ s' ∈ St (w y), R y (w y) s s' ∧ R (w y) y s' s) :
    ∃ f : β → σ, (∀ y, f y ∈ St y) ∧ ∀ y ∈ A, ∃ y', R y y' (f y) (f y') := by
  classical
  let S := {f : Set (β × σ) | (∀ y s t, (y,s) ∈ f → (y,t) ∈ f → s = t) ∧
    (∀ y s, (y,s) ∈ f → s ∈ St y) ∧
    (∀ y s, (y,s) ∈ f → y ∈ A → ∃ z t, (z,t) ∈ f ∧ R y z s t)}
  have closed : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ⊆ ub := by
    intro c hc h
    refine ⟨⋃₀ c,⟨?_,?_,?_⟩,fun z hz => Set.subset_sUnion_of_mem hz⟩
    · intro y s t hs ht
      obtain ⟨f,hf,hs⟩ := Set.mem_sUnion.mp hs
      obtain ⟨g,hg,ht⟩ := Set.mem_sUnion.mp ht
      rcases h.total hf hg with h|h
      · exact (hc hg).1 _ _ _ (h hs) ht
      · exact (hc hf).1 _ _ _ hs (h ht)
    · intro y s hs
      obtain ⟨f,hf,hs⟩ := Set.mem_sUnion.mp hs
      exact (hc hf).2.1 y s hs
    · intro y s hs hy
      obtain ⟨f,hf,hs⟩ := Set.mem_sUnion.mp hs
      obtain ⟨z,t,ht,hr⟩ := (hc hf).2.2 _ _ hs hy
      exact ⟨z,t,Set.mem_sUnion.mpr ⟨f,hf,ht⟩,hr⟩
  obtain ⟨f,⟨hu,hv,hw⟩,hmax⟩ := zorn_subset S closed
  have single (y : β) (hn : ∀ s, (y,s) ∉ f) (s : σ) (hs : s ∈ St y)
      (hr : y ∈ A → ∃ z t, (z,t) ∈ f ∧ R y z s t) : False := by
    have h : insert (y,s) f ∈ S := by
      refine ⟨?_,?_,?_⟩
      · intro i a b ha hb
        simp only [Set.mem_insert_iff, Prod.mk.injEq] at ha hb
        grind
      · intro i a ha
        rcases Set.mem_insert_iff.mp ha with he|he
        · cases he; exact hs
        · exact hv _ _ he
      · intro i a ha hi
        have hh : ∃ z t, (z,t) ∈ f ∧ R i z a t := by
          rcases Set.mem_insert_iff.mp ha with he|he
          · cases he; exact hr hi
          · exact hw _ _ he hi
        obtain ⟨z,t,ht,hR⟩ := hh
        exact ⟨z,t,Set.mem_insert_of_mem _ ht,hR⟩
    exact hn s (hmax h (Set.subset_insert _ _) (Set.mem_insert _ _))
  have missing (y : β) (hn : ∀ s, (y,s) ∉ f) : y ∈ A := by
    by_contra hy
    obtain ⟨s,hs⟩ := hA1 y hy
    exact single y hn s hs fun h => (hy h).elim
  have total (y : β) : ∃ s, (y,s) ∈ f := by
    by_contra! hn
    have hy := missing y hn
    obtain ⟨hne,had⟩ := hA2 y hy
    by_cases hp : ∃ s, (w y,s) ∈ f
    · obtain ⟨t,ht⟩ := hp
      obtain ⟨s,hs,hR⟩ := had t (hv _ _ ht)
      exact single y hn s hs fun _ => ⟨w y,t,ht,hR⟩
    push Not at hp
    obtain ⟨s,hs,t,ht,hst,hts⟩ := hA3 y hy (missing _ hp)
    have h : insert (y,s) (insert (w y,t) f) ∈ S := by
      refine ⟨?_,?_,?_⟩
      · intro i a b ha hb
        simp only [Set.mem_insert_iff,Prod.mk.injEq] at ha hb
        grind
      · intro i a ha
        simp only [Set.mem_insert_iff] at ha
        rcases ha with he|he|he
        · cases he; exact hs
        · cases he; exact ht
        · exact hv _ _ he
      · intro i a ha hi
        simp only [Set.mem_insert_iff] at ha
        rcases ha with he|he|he
        · cases he; exact ⟨w y,t,by simp,hst⟩
        · cases he; exact ⟨y,s,by simp,hts⟩
        · obtain ⟨z,b,hb,hR⟩ := hw _ _ he hi
          exact ⟨z,b,by simp [hb],hR⟩
    exact hn s (hmax h ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
      (Set.mem_insert _ _))
  choose g hg using total
  refine ⟨g,fun y => hv _ _ (hg y), fun y hy => ?_⟩
  obtain ⟨z,t,ht,hR⟩ := hw _ _ (hg y) hy
  exact ⟨z,by rw [hu z (g z) t (hg z) ht]; exact hR⟩
theorem vz3_lemB_aux : ∀ {β : Type} (H : SimpleGraph β) (m : β → ℕ)
    (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
    (∀ y, ∀ s ∈ L y, s.card ≤ m y) →
    (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) →
    (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) →
    (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
      (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) →
    (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
      ∃ s : Finset (Fin 3), s.card ≤ m y ∧
        (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
        (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
          i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) →
    ∃ C : β → Finset (Fin 3), (∀ y, (C y).card ≤ m y) ∧
      ∀ y i, i ∈ C y ∨ ∃ y', H.Adj y y' ∧ i ∈ C y' := by
  intro β H m L U k w hi hii hiii hiv hv
  have k3 : ∀ y, k y = 0 ∨ k y = 1 ∨ k y = 2 := fun y => by
    rcases k y with ⟨_ | _ | _ | n, hn⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · omega
  let St : β → Set (Finset (Fin 3)) := fun y =>
    if k y = 0 then {s | s ∈ L y ∧ U y ⊆ s} else if k y = 1 then {s | s ∈ L y} else {∅}
  let R : β → β → Finset (Fin 3) → Finset (Fin 3) → Prop := fun y y' s s' =>
    H.Adj y y' ∧ k y' ≠ 2 ∧ U y ⊆ s ∪ s'
  have hStL : ∀ y, k y ≠ 2 → ∀ s ∈ St y, s ∈ L y := by
    intro y hy s hs
    rcases k3 y with h | h | h
    · simp only [St, h, if_true, Set.mem_ofPred_eq] at hs
      exact hs.1
    · simp only [St, h, if_true] at hs
      simpa [St, h] using hs
    · exact (hy h).elim
  have hSt1 : ∀ y, k y = 1 → ∀ s ∈ L y, s ∈ St y := fun y hy s hs => by
    simp only [St, hy, if_true]
    simpa using hs
  obtain ⟨f, hf, hcert⟩ := vz3_schedule {y | k y = 1} St w R
    (by
      intro y hy
      have hy : k y ≠ 1 := fun h => hy h
      rcases k3 y with h | h | h
      · obtain ⟨s, hs, hU⟩ := hiii y h
        exact ⟨s, by simp only [St, h, if_true]; exact ⟨hs, hU⟩⟩
      · exact (hy h).elim
      · exact ⟨∅, by simp [St, h]⟩)
    (by
      intro y hy
      change k y = 1 at hy
      obtain ⟨hadj, hk, had, -⟩ := hiv y hy
      refine ⟨fun h => hadj.ne h.symm, fun s' hs' => ?_⟩
      obtain ⟨s, hs, hU⟩ := had s' (hStL _ hk s' hs')
      exact ⟨s, hSt1 y hy s hs, hadj, hk, hU⟩)
    (by
      intro y hy hwy
      change k y = 1 at hy
      change k (w y) = 1 at hwy
      obtain ⟨hadj, hk, -, hpair⟩ := hiv y hy
      obtain ⟨s, hs, s', hs', hU⟩ := hpair hwy
      refine ⟨s, hSt1 y hy s hs, s', hSt1 _ hwy s' hs', ⟨hadj, hk, ?_⟩, ⟨hadj.symm, ?_, ?_⟩⟩
      · exact subset_union_left.trans hU
      · rw [hy]; decide
      · rw [union_comm]; exact subset_union_right.trans hU)
  have hfL : ∀ y, k y ≠ 2 → f y ∈ L y := fun y hy => hStL y hy _ (hf y)
  have hlate : ∀ y, k y = 2 → ∃ s : Finset (Fin 3), s.card ≤ m y ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ f y') ∧
      (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ f y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ f y'') :=
    fun y hy => hv y hy f hfL
  classical
  let C : β → Finset (Fin 3) := fun y => if h : k y = 2 then (hlate y h).choose else f y
  have hCl : ∀ y (h : k y = 2), C y = (hlate y h).choose := fun y h => by simp [C, h]
  have hCn : ∀ y, k y ≠ 2 → C y = f y := fun y h => by simp [C, h]
  refine ⟨C, fun y => ?_, fun y i => ?_⟩
  · by_cases h : k y = 2
    · rw [hCl y h]; exact (hlate y h).choose_spec.1
    · rw [hCn y h]; exact hi y _ (hfL y h)
  by_cases h : k y = 2
  · rcases (hlate y h).choose_spec.2.1 i with h1 | ⟨y', hy', hk', hi'⟩
    · exact .inl (by rw [hCl y h]; exact h1)
    · exact .inr ⟨y', hy', by rw [hCn y' hk']; exact hi'⟩
  by_cases hU : i ∈ U y
  · rcases k3 y with h0 | h1 | h2
    · have : f y ∈ St y := hf y
      simp only [St, h0, if_true, Set.mem_ofPred_eq] at this
      exact .inl (by rw [hCn y h]; exact this.2 hU)
    · obtain ⟨y', hadj, hk', hU'⟩ := hcert y h1
      rcases mem_union.1 (hU' hU) with h3 | h3
      · exact .inl (by rw [hCn y h]; exact h3)
      · exact .inr ⟨y', hadj, by rw [hCn y' hk']; exact h3⟩
    · exact (h h2).elim
  obtain ⟨y', hy', hall⟩ := hii y i hU
  by_cases hk' : k y' = 2
  · have hyy : y' ≠ y := fun e => h (e ▸ hk')
    have hadj : H.Adj y y' := hy'.resolve_left hyy
    rcases (hlate y' hk').choose_spec.2.2 with hL | hsec
    · exact .inr ⟨y', hadj, by rw [hCl y' hk']; exact hall _ hL⟩
    · rcases hsec y hadj.symm i with h1 | h1 | ⟨y'', hy'', hk'', h1⟩
      · exact .inr ⟨y', hadj, by rw [hCl y' hk']; exact h1⟩
      · exact .inl (by rw [hCn y h]; exact h1)
      · exact .inr ⟨y'', hy'', by rw [hCn y'' hk'']; exact h1⟩
  · have hi' : i ∈ C y' := by rw [hCn y' hk']; exact hall _ (hfL y' hk')
    rcases hy' with rfl | hadj
    · exact .inl hi'
    · exact .inr ⟨y', hadj, hi'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/672bb61b9b7aaf84169307998ef0ad935687dbdb/reductions/VizingConjecture.vizing_conjecture.R3.H2.R2.H2.R1.lean (via LTS Wiki)
/- The following relative version of the local Sun–Brešar lemma adapts
the proof in reduction R3.H2.R2.H2.R1.
Only the singleton types and a witness for every pair must be covered.
The scheduling step above allows arbitrary graphs. -/
namespace RelativeThree

section
variable {α β : Type} [DecidableEq α]
  (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α) (a b c : α)

private def vzv : Fin 3 → α := ![a, b, c]

open Classical in
private noncomputable def vzτ (x : α) : Finset (Fin 3) :=
  if x = a then {0} else if x = b then {1} else if x = c then {2} else
    univ.filter fun i => G.Adj x (vzv a b c i)

open Classical in
private noncomputable def vzU (y : β) : Finset (Fin 3) :=
  univ.filter fun i => ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i}

open Classical in
private noncomputable def vzA (y : β) : Finset (Finset (Fin 3)) :=
  univ.filter fun S => S.card = min (W y).card 3 ∧ ∀ x ∈ W y, (S ∩ vzτ G a b c x).Nonempty

open Classical in
private noncomputable def vzL (y : β) : Finset (Finset (Fin 3)) :=
  (vzA G W a b c y).filter fun S => vzU G H W a b c y = ∅ ∨ (S ∩ vzU G H W a b c y).Nonempty

private def vzStatic (y : β) : Prop := ∃ S ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ S

private def vzLate (y : β) : Prop := ¬ vzStatic G H W a b c y ∧
  (((W y).card = 1 ∧ vzU G H W a b c y = univ ∧ ∀ y', H.Adj y y' → (W y').card ≤ 1) ∨
   ((W y).card = 2 ∧ (∀ x ∈ W y, x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (vzU G H W a b c y).card = 2 ∧
     ∀ y', H.Adj y y' → vzStatic G H W a b c y'))

open Classical in
private noncomputable def vzk (y : β) : Fin 3 :=
  if vzStatic G H W a b c y then 0 else if vzLate G H W a b c y then 2 else 1

private def vzGood (y y' : β) : Prop :=
  H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
    (∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s') ∧
    (vzk G H W a b c y' = 1 → ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s')

open Classical in
private noncomputable def vzw (y : β) : β :=
  if h : ∃ y', vzGood G H W a b c y y' then h.choose else y

lemma f3_two (T : Finset (Fin 3)) (k : Fin 3) (h0 : T ≠ ∅) (hk : k ∉ T)
    (h : ∀ i, i ≠ k → T ≠ {i}) : T = univ.erase k := by
  revert T k; decide

lemma f3_card2 (s : Finset (Fin 3)) (h : s.card = 2) : ∃ d, s = univ.erase d := by
  revert s; decide

lemma f3_erase_card (d : Fin 3) : (univ.erase d).card = 2 := by
  revert d; decide

lemma f3_meet (T : Finset (Fin 3)) (d : Fin 3) (h0 : T ≠ ∅) (h1 : T ≠ {d}) :
    (univ.erase d ∩ T).Nonempty := by
  revert T d; decide

lemma f3_meet2 (U : Finset (Fin 3)) (d : Fin 3) (h : 2 ≤ U.card) :
    (univ.erase d ∩ U).Nonempty := by
  revert U d; decide

lemma f3_le1 (U : Finset (Fin 3)) (h : U.card ≤ 1) :
    ∃ d1 d2, d1 ≠ d2 ∧ d1 ∉ U ∧ d2 ∉ U := by
  revert U; decide

lemma f3_third (e f g : Fin 3) (h1 : e ≠ f) (h2 : g ≠ e) (h3 : g ≠ f) (h4 : e ≠ 2)
    (h5 : g ≠ 2) : f = 2 := by
  revert e f g; decide

lemma f3_exists_third (e f : Fin 3) : ∃ g, g ≠ e ∧ g ≠ f := by
  revert e f; decide

lemma f3_cup1 (e : Fin 3) : ({e} ∪ univ.erase e : Finset (Fin 3)) = univ := by
  revert e; decide

lemma f3_inter (U U' : Finset (Fin 3)) (h : 2 ≤ U.card) (h' : 2 ≤ U'.card) :
    (U ∩ U').Nonempty := by
  revert U U'; decide

lemma f3_cup2 (d d' : Fin 3) (h : d ≠ d') : (univ.erase d ∪ univ.erase d' : Finset (Fin 3)) = univ := by
  revert d d'; decide

lemma f3_diff (U s : Finset (Fin 3)) (hU : U.card = 2) (h : (s ∩ U).Nonempty) :
    (U \ s).card ≤ 1 := by
  revert U s; decide

lemma f3_diff_univ (s : Finset (Fin 3)) (h : 2 ≤ s.card) : (univ \ s).card ≤ 1 := by
  revert s; decide

lemma f3_pick (c0 c1 c2 : Fin 3) (h0 : c0 ≠ 0) (h1 : c1 ≠ 1) (h2 : c2 ≠ 2) :
    ∃ d, ∀ i, i = d ∨ c0 = i ∨ c1 = i ∨ c2 = i := by
  revert c0 c1 c2; decide

variable {G a b c}

def NoPair (G : SimpleGraph α) : Prop :=
  ∀ u v, ∃ z, z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ v ∧ ¬ G.Adj z v

variable (hG : NoPair G)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
include hG hN

omit [DecidableEq α] hG in
lemma vz_ca : c ≠ a ∧ c ≠ b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b := by
  have h := (hN c).not.2 (by simp)
  push Not at h
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

omit [DecidableEq α] in
lemma vz_ab : a ≠ b := by
  intro hab
  subst hab
  obtain ⟨z, h1, h2, h3, h4⟩ := hG a c
  have := (hN z).2 h3
  tauto

omit [DecidableEq α] hG in
lemma vz_cover (x : α) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : G.Adj x a ∨ G.Adj x b := by
  have := (hN x).2 hc
  tauto


omit hG hN in
lemma vz_tau_a : vzτ G a b c a = {0} := by simp [vzτ]

lemma vz_tau_b : vzτ G a b c b = {1} := by simp [vzτ, (vz_ab hG hN).symm]

omit hG in
lemma vz_tau_c : vzτ G a b c c = {2} := by
  have h := vz_ca hN
  simp [vzτ, h.1, h.2.1]

lemma vz_tau_v (i : Fin 3) : vzτ G a b c (vzv a b c i) = {i} := by
  fin_cases i
  · exact vz_tau_a
  · exact vz_tau_b hG hN
  · exact vz_tau_c hN

omit hG hN in
lemma vz_tau_out {x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i : Fin 3) :
    i ∈ vzτ G a b c x ↔ G.Adj x (vzv a b c i) := by
  simp [vzτ, ha, hb, hc]

omit [DecidableEq α] hG hN in
lemma vz_I_or (x : α) : (∃ i, x = vzv a b c i) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  by_cases ha : x = a
  · exact .inl ⟨0, ha⟩
  by_cases hb : x = b
  · exact .inl ⟨1, hb⟩
  by_cases hc : x = c
  · exact .inl ⟨2, hc⟩
  exact .inr ⟨ha, hb, hc⟩

lemma vz_tau_ne (x : α) : vzτ G a b c x ≠ ∅ := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN]; simp
  · intro h
    rcases vz_cover hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T2 {x : α} (h : vzτ G a b c x = {2}) : x = c := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    rw [singleton_inj.1 h]; rfl
  · exfalso
    rcases vz_cover hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T3 {x : α} {i j : Fin 3} (h : vzτ G a b c x = {i}) (hji : j ≠ i)
    (hadj : G.Adj x (vzv a b c j)) : x = vzv a b c i ∧ i ≠ 2 ∧ j ≠ 2 := by
  have hca := vz_ca hN
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    obtain rfl := singleton_inj.1 h
    refine ⟨rfl, ?_, ?_⟩
    · rintro rfl
      fin_cases j <;> simp_all [vzv, G.adj_comm]
    · rintro rfl
      fin_cases l <;> simp_all [vzv, G.adj_comm]
  · have := (vz_tau_out ha hb hc j).2 hadj
    rw [h, mem_singleton] at this
    exact (hji this).elim

lemma vz_T4 {i j : Fin 3} (hij : i ≠ j) (hadj : G.Adj (vzv a b c i) (vzv a b c j)) :
    ∃ u, u ≠ vzv a b c i ∧ vzτ G a b c u = {i} := by
  obtain ⟨-, hi2, hj2⟩ := vz_T3 hG hN (vz_tau_v hG hN i) hij.symm hadj
  have hca := vz_ca hN
  have hab := vz_ab hG hN
  have key : ∀ p q k : Fin 3, p ≠ q → p ≠ 2 → q ≠ 2 → G.Adj (vzv a b c p) (vzv a b c q) →
      k = 2 → ∃ u, u ≠ vzv a b c p ∧ vzτ G a b c u = {p} := by
    intro p q k hpq hp hq hadj' hk
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hG (vzv a b c q) (vzv a b c 2)
    have hzp : z ≠ vzv a b c p := by
      rintro rfl
      exact hz2 hadj'
    have hzI : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
      fin_cases p <;> fin_cases q <;> simp_all [vzv]
    refine ⟨z, hzp, ?_⟩
    ext l
    rw [vz_tau_out hzI.1 hzI.2.1 hzI.2.2, mem_singleton]
    have hcov := vz_cover hN z hzI.1 hzI.2.1 hzI.2.2
    fin_cases p <;> fin_cases q <;> fin_cases l <;> simp_all [vzv]
  exact key i j 2 hij hi2 hj2 hadj rfl

end

private def Serves (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (x : α) : Prop :=
  ∀ y, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y'

private def Relax (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (a b c : α) : Prop :=
  (∀ x i, vzτ G a b c x = {i} → Serves G H W x) ∧
  ∀ u v, ∃ z, Serves G H W z ∧ z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ v ∧ ¬ G.Adj z v

section
variable {α β : Type} [DecidableEq α]
  {G : SimpleGraph α} {H : SimpleGraph β} {W : β → Finset α} {a b c : α}
  (hG : NoPair G)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
  (hdom : Relax G H W a b c)

lemma vz_U_mem {i : Fin 3} {y : β} : i ∈ vzU G H W a b c y ↔
    ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i} := by
  simp [vzU]

lemma vz_U_W {i : Fin 3} {y : β} {x : α} (hi : i ∈ vzU G H W a b c y) (hx : x ∈ W y) :
    vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y (.inl rfl) x hx

lemma vz_U_nb {i : Fin 3} {y y' : β} {x : α} (hi : i ∈ vzU G H W a b c y) (h : H.Adj y y')
    (hx : x ∈ W y') : vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y' (.inr h) x hx

lemma vz_A_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzA G W a b c y ↔
    s.card = min (W y).card 3 ∧ ∀ x ∈ W y, (s ∩ vzτ G a b c x).Nonempty := by
  simp [vzA]

lemma vz_L_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzL G H W a b c y ↔
    s ∈ vzA G W a b c y ∧ (vzU G H W a b c y = ∅ ∨ (s ∩ vzU G H W a b c y).Nonempty) := by
  rw [vzL, mem_filter]

lemma vz_k0 {y : β} : vzk G H W a b c y = 0 ↔ vzStatic G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

lemma vz_k2 {y : β} : vzk G H W a b c y = 2 ↔ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all [vzLate]

lemma vz_k1 {y : β} : vzk G H W a b c y = 1 ↔
    ¬ vzStatic G H W a b c y ∧ ¬ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

include hdom in
lemma vz_D3a {i : Fin 3} {y : β} {u : α} (hi : i ∈ vzU G H W a b c y)
    (hu : vzτ G a b c u = {i}) : ∃ x ∈ W y, G.Adj u x := by
  rcases hdom.1 u i hu y with h | h | ⟨y', hy', h⟩
  · exact (vz_U_W hi h hu).elim
  · exact h
  · exact (vz_U_nb hi hy' h hu).elim

omit [DecidableEq α] in
lemma vz_D3b {y : β} {z : α} (hs : Serves G H W z) (hz : ∀ x ∈ W y, z ≠ x ∧ ¬ G.Adj z x) :
    ∃ y', H.Adj y y' ∧ z ∈ W y' := by
  rcases hs y with h | ⟨x, hx, h⟩ | h
  · exact ((hz z h).1 rfl).elim
  · exact ((hz x hx).2 h).elim
  · exact h

omit [DecidableEq α] in
lemma vz_two_cover (s : Finset α) (u0 : α) (h : s.card ≤ 2) :
    ∃ u u', ∀ x ∈ s, x = u ∨ x = u' := by
  classical
  rcases Nat.lt_or_ge s.card 2 with h1 | h1
  · rcases Nat.lt_or_ge s.card 1 with h0 | h0
    · refine ⟨u0, u0, fun x hx => ?_⟩
      have h0' : s.card = 0 := by omega
      rw [card_eq_zero.1 h0'] at hx
      simp at hx
    · obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : s.card = 1)
      exact ⟨u, u, fun x hx => by rw [hu] at hx; exact .inl (mem_singleton.1 hx)⟩
  · obtain ⟨u, u', -, hu⟩ := card_eq_two.1 (by omega : s.card = 2)
    refine ⟨u, u', fun x hx => ?_⟩
    rw [hu] at hx
    simpa using hx

include hdom in
lemma vz_D3c {y : β} (h : (W y).card ≤ 2) : ∃ y', H.Adj y y' ∧ (W y').Nonempty := by
  obtain ⟨u, u', hu⟩ := vz_two_cover (W y) a h
  obtain ⟨z, hsz, h1, h2, h3, h4⟩ := hdom.2 u u'
  obtain ⟨y', hy', hz⟩ := vz_D3b hsz (y := y) (z := z) fun x hx => by
    rcases hu x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  exact ⟨y', hy', z, hz⟩

include hG hN hdom in
lemma vz_zlem {y : β} (k : Fin 3) (u : α) (hU : ∀ i, i ≠ k → i ∈ vzU G H W a b c y)
    (hW : ∀ x ∈ W y, x = u ∨ x = vzv a b c k) :
    ∃ y', H.Adj y y' ∧ ∃ z ∈ W y', vzτ G a b c z = univ.erase k := by
  obtain ⟨z, hsz, h1, h2, h3, h4⟩ := hdom.2 u (vzv a b c k)
  obtain ⟨y', hy', hz⟩ := vz_D3b hsz (y := y) (z := z) fun x hx => by
    rcases hW x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  refine ⟨y', hy', z, hz, ?_⟩
  have hne : ∀ i, i ≠ k → vzτ G a b c z ≠ {i} := fun i hi => vz_U_nb (hU i hi) hy' hz
  rcases vz_I_or (a := a) (b := b) (c := c) z with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · have hlk : l ≠ k := fun e => h3 (e ▸ rfl)
    exact (hne l hlk (vz_tau_v hG hN l)).elim
  · refine f3_two _ k (vz_tau_ne hG hN z) ?_ hne
    rw [vz_tau_out ha hb hc]
    exact h4


include hG hN hdom in
lemma vz_ns_size {y : β} (hns : ¬ vzStatic G H W a b c y) :
    1 ≤ (W y).card ∧ (W y).card ≤ 2 := by
  by_contra hcon
  apply hns
  rcases Nat.lt_or_ge (W y).card 1 with h0 | h3
  · have hW : W y = ∅ := card_eq_zero.1 (by omega)
    have hU : vzU G H W a b c y = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨x, hx, -⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
      simp [hW] at hx
    refine ⟨∅, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hW], by simp [hW]⟩, .inl hU⟩, by simp [hU]⟩
  · have h3 : 3 ≤ (W y).card := by omega
    refine ⟨univ, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp; omega, fun x _ => ?_⟩, ?_⟩, subset_univ _⟩
    · rw [univ_inter]
      exact nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · exact .inr (by rw [univ_inter]; exact nonempty_iff_ne_empty.2 hU)

include hG hN hdom in
lemma vz_ns1 {y : β} {x : α} (hns : ¬ vzStatic G H W a b c y) (hW : W y = {x}) :
    vzU G H W a b c y ⊆ vzτ G a b c x ∧ 2 ≤ (vzU G H W a b c y).card ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e} := by
  have hxW : x ∈ W y := by rw [hW]; exact mem_singleton_self x
  have hsub : vzU G H W a b c y ⊆ vzτ G a b c x := by
    intro i hi
    obtain ⟨x', hx', hadj⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
    rw [hW, mem_singleton] at hx'
    subst hx'
    have hne := vz_U_W hi hxW
    rcases vz_I_or (a := a) (b := b) (c := c) x' with ⟨j, rfl⟩ | ⟨ha, hb, hc⟩
    · have hji : j ≠ i := fun e => hne (e ▸ vz_tau_v hG hN j)
      obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hji.symm hadj
      obtain ⟨x'', hx'', hadj2⟩ := vz_D3a hdom hi hτu
      rw [hW, mem_singleton] at hx''
      subst hx''
      exact (hu (vz_T3 hG hN hτu hji hadj2).1).elim
    · exact (vz_tau_out ha hb hc i).2 hadj.symm
  have hm : (W y).card = 1 := by rw [hW]; rfl
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    apply hns
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 1 with h0 | h1
    · have hU : vzU G H W a b c y = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
      refine ⟨{e}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inl hU⟩,
        by simp [hU]⟩
      rw [hW, mem_singleton] at hx'
      subst hx'
      exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, he⟩⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 (by omega : (vzU G H W a b c y).card = 1)
      have hix : i ∈ vzτ G a b c x := hsub (by rw [hi]; exact mem_singleton_self i)
      refine ⟨{i}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ?_⟩,
        by rw [hi]⟩
      · rw [hW, mem_singleton] at hx'
        subst hx'
        exact ⟨i, mem_inter.2 ⟨mem_singleton_self i, hix⟩⟩
      · rw [hi]; simp
  refine ⟨hsub, h2, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨hA, hL⟩ := vz_L_mem.1 hs
    obtain ⟨hc, -⟩ := vz_A_mem.1 hA
    rw [hm] at hc
    obtain ⟨e, rfl⟩ := card_eq_one.1 hc
    rcases hL with hU | ⟨i, hi⟩
    · rw [hU] at h2; simp at h2
    · rw [mem_inter, mem_singleton] at hi
      obtain ⟨rfl, hi⟩ := hi
      exact ⟨i, hi, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ⟨e, by simp [he]⟩⟩
    rw [hW, mem_singleton] at hx'
    subst hx'
    exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hsub he⟩⟩

include hG hN hdom in
lemma vz_bad2 {y : β} {p q : α} {e f g : Fin 3} (hW : W y = {p, q})
    (hp : vzτ G a b c p = {e}) (hq : vzτ G a b c q = {f}) (hef : e ≠ f) (hge : g ≠ e)
    (hgf : g ≠ f) (hg : g ∈ vzU G H W a b c y) (hadj : G.Adj (vzv a b c g) p) : False := by
  obtain ⟨rfl, he2, hg2⟩ := vz_T3 hG hN hp hge hadj.symm
  have hf2 : f = 2 := f3_third e f g hef hge hgf he2 hg2
  subst hf2
  have hqc : q = vzv a b c 2 := vz_T2 hG hN hq
  obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hge hadj
  obtain ⟨x, hx, hux⟩ := vz_D3a hdom hg hτu
  rw [hW, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu (vz_T3 hG hN hτu hge.symm hux).1
  · rw [hqc] at hux
    exact hu (vz_T3 hG hN hτu hgf.symm hux).1

include hG hN hdom in
lemma vz_ns2 {y : β} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2) :
    2 ≤ (vzU G H W a b c y).card ∧
      (∀ i, i ∉ vzU G H W a b c y → ∃ p ∈ W y, vzτ G a b c p = {i}) ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ d ∈ vzU G H W a b c y, s = univ.erase d := by
  obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
  have hpW : p ∈ W y := by rw [hW]; simp
  have hqW : q ∈ W y := by rw [hW]; simp
  have hA : ∀ d, d ∈ vzU G H W a b c y → univ.erase d ∈ vzA G W a b c y := by
    intro d hd
    refine vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl, fun x hx => ?_⟩
    exact f3_meet _ d (vz_tau_ne hG hN x) (vz_U_W hd hx)
  have hP : ∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨ vzτ G a b c q = {d} := by
    intro d
    by_contra hcon
    push Not at hcon
    obtain ⟨hdU, hdp, hdq⟩ := hcon
    apply hns
    have hsub : vzU G H W a b c y ⊆ univ.erase d := fun i hi =>
      mem_erase.2 ⟨fun e => hdU (e ▸ hi), mem_univ i⟩
    refine ⟨univ.erase d, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl,
      fun x hx => ?_⟩, ?_⟩, hsub⟩
    · rw [hW, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdp
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdq
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hU
        exact .inr ⟨i, mem_inter.2 ⟨hsub hi, hi⟩⟩
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    obtain ⟨d1, d2, h12, h1, h2⟩ := f3_le1 (vzU G H W a b c y) (by omega)
    have key : ∀ (p q : α) (e f : Fin 3), W y = {p, q} → vzτ G a b c p = {e} →
        vzτ G a b c q = {f} → e ≠ f → (∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨
          vzτ G a b c q = {d}) → False := by
      intro p q e f hW' hp hq hef hP'
      obtain ⟨g, hge, hgf⟩ := f3_exists_third e f
      have hg : g ∈ vzU G H W a b c y := by
        rcases hP' g with h | h | h
        · exact h
        · exact (hge (singleton_inj.1 (h.symm.trans hp))).elim
        · exact (hgf (singleton_inj.1 (h.symm.trans hq))).elim
      obtain ⟨x, hx, hadj⟩ := vz_D3a hdom hg (vz_tau_v hG hN g)
      rw [hW', mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact vz_bad2 hG hN hdom hW' hp hq hef hge hgf hg hadj
      · rw [pair_comm] at hW'
        exact vz_bad2 hG hN hdom hW' hq hp hef.symm hgf hge hg hadj
    rcases hP d1 with h | hp1 | hq1
    · exact h1 h
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact h12 (singleton_inj.1 (hp1.symm.trans hp2))
      · exact key p q d1 d2 hW hp1 hq2 h12 hP
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact key p q d2 d1 hW hp2 hq1 h12.symm hP
      · exact h12 (singleton_inj.1 (hq1.symm.trans hq2))
  refine ⟨h2, fun i hi => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rcases hP i with h | h | h
    · exact (hi h).elim
    · exact ⟨p, hpW, h⟩
    · exact ⟨q, hqW, h⟩
  · obtain ⟨hAs, -⟩ := vz_L_mem.1 hs
    obtain ⟨hc, hmeet⟩ := vz_A_mem.1 hAs
    rw [hm] at hc
    obtain ⟨d, rfl⟩ := f3_card2 s hc
    refine ⟨d, ?_, rfl⟩
    rcases hP d with h | h | h
    · exact h
    · have := hmeet p hpW
      rw [h] at this
      simp at this
    · have := hmeet q hqW
      rw [h] at this
      simp at this
  · rintro ⟨d, hd, rfl⟩
    exact vz_L_mem.2 ⟨hA d hd, .inr (f3_meet2 _ d h2)⟩


include hG hN hdom in
lemma vz_ns {y : β} (hns : ¬ vzStatic G H W a b c y) :
    2 ≤ (vzU G H W a b c y).card ∧
      (((W y).card = 1 ∧ ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e}) ∨
       ((W y).card = 2 ∧ ∀ s, s ∈ vzL G H W a b c y ↔
          ∃ d ∈ vzU G H W a b c y, s = univ.erase d)) := by
  obtain ⟨h1, h2⟩ := vz_ns_size hG hN hdom hns
  rcases Nat.lt_or_ge (W y).card 2 with hm | hm
  · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : (W y).card = 1)
    obtain ⟨-, hU, hL⟩ := vz_ns1 hG hN hdom hns hx
    exact ⟨hU, .inl ⟨by omega, hL⟩⟩
  · obtain ⟨hU, -, hL⟩ := vz_ns2 hG hN hdom hns (by omega)
    exact ⟨hU, .inr ⟨by omega, hL⟩⟩

include hG hN hdom in
lemma vz_pair {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (h : ¬ ((W y).card = 1 ∧ (W y').card = 1)) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨hU', hc'⟩ := vz_ns hG hN hdom hy'
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩ <;> rcases hc' with ⟨hm', hL'⟩ | ⟨hm', hL'⟩
  · exact (h ⟨hm, hm'⟩).elim
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨{e}, (hL _).2 ⟨e, he.1, rfl⟩, univ.erase e, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [f3_cup1 e]; exact subset_univ _
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨univ.erase e, (hL _).2 ⟨e, he.1, rfl⟩, {e}, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [union_comm (univ.erase e), f3_cup1 e]; exact subset_univ _
  · obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
    obtain ⟨d', hd', hdd⟩ := exists_mem_ne (by omega : 1 < (vzU G H W a b c y').card) d
    refine ⟨univ.erase d, (hL _).2 ⟨d, hd, rfl⟩, univ.erase d', (hL' _).2 ⟨d', hd', rfl⟩, ?_⟩
    rw [f3_cup2 d d' hdd.symm]; exact subset_univ _

include hG hN hdom in
lemma vz_pair11 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (hm : (W y).card = 1) (hm' : (W y').card = 1)
    (hUU : vzU G H W a b c y' = vzU G H W a b c y) (h2 : (vzU G H W a b c y).card = 2) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨-, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hc'⟩ := vz_ns hG hN hdom hy'
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨-, hL'⟩ := hc'.resolve_right (fun h => by omega)
  obtain ⟨e, f, hef, hU⟩ := card_eq_two.1 h2
  refine ⟨{e}, (hL _).2 ⟨e, by simp [hU], rfl⟩, {f}, (hL' _).2 ⟨f, by simp [hUU, hU], rfl⟩, ?_⟩
  rw [hUU, union_self, hU]
  intro i hi
  simp at hi
  simp [hi]

include hG hN hdom in
lemma vz_adapt1 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (h : ∀ s' ∈ vzL G H W a b c y', (vzU G H W a b c y \ s').card ≤ 1) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨e, he, hall⟩ : ∃ e ∈ vzU G H W a b c y,
      ∀ i ∈ vzU G H W a b c y, i ∉ s' → i = e := by
    by_cases hne : (vzU G H W a b c y \ s').Nonempty
    · obtain ⟨e, he⟩ := hne
      refine ⟨e, (mem_sdiff.1 he).1, fun i hi his => ?_⟩
      exact card_le_one.1 (h s' hs') i (mem_sdiff.2 ⟨hi, his⟩) e he
    · obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
      refine ⟨e, he, fun i hi his => (hne ⟨i, mem_sdiff.2 ⟨hi, his⟩⟩).elim⟩
  refine ⟨{e}, (hL _).2 ⟨e, he, rfl⟩, fun i hi => ?_⟩
  by_cases his : i ∈ s'
  · exact mem_union_right _ his
  · rw [hall i hi his]; exact mem_union_left _ (mem_singleton_self e)

include hG hN hdom in
lemma vz_adapt2 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2)
    (h : ∀ s' ∈ vzL G H W a b c y', (s' ∩ vzU G H W a b c y).Nonempty) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_left (fun h => by omega)
  obtain ⟨d, hd⟩ := h s' hs'
  rw [mem_inter] at hd
  refine ⟨univ.erase d, (hL _).2 ⟨d, hd.2, rfl⟩, fun i hi => ?_⟩
  by_cases hid : i = d
  · rw [hid]; exact mem_union_right _ hd.1
  · exact mem_union_left _ (mem_erase.2 ⟨hid, mem_univ i⟩)

lemma vz_nlate {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hadj : H.Adj y y')
    (hl : vzLate G H W a b c y') :
    (W y').card = 1 ∧ vzU G H W a b c y' = univ ∧ (W y).card ≤ 1 := by
  rcases hl.2 with ⟨h1, h2, h3⟩ | ⟨-, -, -, h4⟩
  · exact ⟨h1, h2, h3 y hadj.symm⟩
  · exact (hy (h4 y hadj.symm)).elim

include hG hN hdom in
lemma vz_late_noI {y : β} (hl : vzLate G H W a b c y) (j : Fin 3) : vzv a b c j ∉ W y := by
  intro hj
  rcases hl.2 with ⟨h1, h2, -⟩ | ⟨-, h4, -, -⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨hsub, -, -⟩ := vz_ns1 hG hN hdom hl.1 hx
    rw [hx, mem_singleton] at hj
    rw [h2, ← hj, vz_tau_v hG hN] at hsub
    have := card_le_card hsub
    simp at this
  · have := h4 _ hj
    fin_cases j <;> simp_all [vzv]

include hG hN hdom in
lemma vz_m1_eq {y : β} {z : α} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (hz : z ∈ W y) : W y = {z} ∧ vzU G H W a b c y ⊆ vzτ G a b c z := by
  obtain ⟨x, hx⟩ := card_eq_one.1 hm
  have : z = x := by rw [hx] at hz; exact mem_singleton.1 hz
  subst this
  exact ⟨hx, (vz_ns1 hG hN hdom hns hx).1⟩

include hG hN hdom in
lemma vz_exists_good {y : β} (hns : ¬ vzStatic G H W a b c y) (hnl : ¬ vzLate G H W a b c y) :
    ∃ y', vzGood G H W a b c y y' := by
  obtain ⟨hU2, hc⟩ := vz_ns hG hN hdom hns
  have hU3 : (vzU G H W a b c y).card ≤ 3 := by
    simpa using card_le_univ (vzU G H W a b c y)
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  have hk1 : ∀ y', vzk G H W a b c y' = 1 → ¬ vzStatic G H W a b c y' :=
    fun y' h => (vz_k1.1 h).1
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨k, hk⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom k x
        (fun i hi => by rw [hk]; exact mem_erase.2 ⟨hi, mem_univ i⟩)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      rw [← hk] at hτz
      have hsame : ¬ vzStatic G H W a b c y' → (W y').card = 1 →
          vzU G H W a b c y' = vzU G H W a b c y := by
        intro hns' hm'
        have hsub := (vz_m1_eq hG hN hdom hns' hm' hz).2
        rw [hτz] at hsub
        have h5 := (vz_ns hG hN hdom hns').1
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        exact eq_of_subset_of_card_le hsub h6
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => ?_⟩
      · obtain ⟨h1, h2', -⟩ := vz_nlate hns hadj hl
        have := hsame hl.1 h1
        rw [h2'] at this
        rw [← this] at h2
        simp at h2
      · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have := hmeet z hz
        rw [hτz] at this
        exact f3_diff _ _ (by omega) this
      · by_cases hm' : (W y').card = 1
        · exact vz_pair11 hG hN hdom hns (hk1 y' h1) hm hm' (hsame (hk1 y' h1) hm') (by omega)
        · exact vz_pair hG hN hdom hns (hk1 y' h1) fun h => hm' h.2
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hbig⟩ : ∃ y', H.Adj y y' ∧ 1 < (W y').card := by
        by_contra hcon
        push Not at hcon
        exact hnl ⟨hns, .inl ⟨hm, hUu, hcon⟩⟩
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).1; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        rw [hUu]
        exact f3_diff_univ _ (by omega)
  · rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      have hiU : i ∉ vzU G H W a b c y := by rw [hi]; simp
      by_cases hI : ∃ j, vzv a b c j ∈ W y
      · obtain ⟨j, hj⟩ := hI
        have hji : j = i := by
          by_contra hne
          have hjU : j ∈ vzU G H W a b c y := by rw [hi]; exact mem_erase.2 ⟨hne, mem_univ j⟩
          exact vz_U_W hjU hj (vz_tau_v hG hN j)
        subst hji
        obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
        obtain ⟨u, hu⟩ : ∃ u, ∀ x ∈ W y, x = u ∨ x = vzv a b c j := by
          rw [hW, mem_insert, mem_singleton] at hj
          rcases hj with hj | hj
          · exact ⟨q, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inr hj.symm
              · exact .inl rfl⟩
          · exact ⟨p, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inl rfl
              · exact .inr hj.symm⟩
        obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom j u
          (fun l hl => by rw [hi]; exact mem_erase.2 ⟨hl, mem_univ l⟩) hu
        rw [← hi] at hτz
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
          have := hmeet z hz
          rwa [hτz] at this
      · push Not at hI
        obtain ⟨y', hadj, hns'⟩ : ∃ y', H.Adj y y' ∧ ¬ vzStatic G H W a b c y' := by
          by_contra hcon
          push Not at hcon
          refine hnl ⟨hns, .inr ⟨hm, fun x hx => ⟨?_, ?_, ?_⟩, by omega, hcon⟩⟩
          · rintro rfl; exact hI 0 hx
          · rintro rfl; exact hI 1 hx
          · rintro rfl; exact hI 2 hx
        obtain ⟨p, hp, hτp⟩ := (vz_ns2 hG hN hdom hns hm).2.1 i hiU
        have hiU' : i ∉ vzU G H W a b c y' := fun h =>
          vz_U_mem.1 h y (.inr hadj.symm) p hp hτp
        have hsub : vzU G H W a b c y' ⊆ vzU G H W a b c y := fun e he => by
          rw [hi]
          exact mem_erase.2 ⟨fun h => hiU' (h ▸ he), mem_univ e⟩
        obtain ⟨hU2', hc'⟩ := vz_ns hG hN hdom hns'
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        have hUU : vzU G H W a b c y' = vzU G H W a b c y := eq_of_subset_of_card_le hsub h6
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · rcases hc' with ⟨-, hL'⟩ | ⟨-, hL'⟩
          · obtain ⟨e, he, rfl⟩ := (hL' s').1 hs'
            exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hUU ▸ he⟩⟩
          · obtain ⟨d, -, rfl⟩ := (hL' s').1 hs'
            exact f3_meet2 _ d (by omega)
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hne⟩ := vz_D3c hdom (y := y) (by omega)
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).2.2; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have : 0 < s'.card := by
          rw [hcard]
          have := card_pos.2 hne
          omega
        rw [hUu, inter_univ]
        exact card_pos.1 this


include hG hN hdom in
lemma vz_late_ok {y : β} (hl : vzLate G H W a b c y) (C : β → Finset (Fin 3))
    (hC : ∀ y', vzk G H W a b c y' ≠ 2 → C y' ∈ vzL G H W a b c y') :
    ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y') ∧
      (s ∈ vzL G H W a b c y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ vzk G H W a b c y'' ≠ 2 ∧ i ∈ C y'') := by
  have hns := hl.1
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  rcases hl.2 with ⟨hm, hUu, hnb⟩ | ⟨hm, -, hU2, hall⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    have hxW : x ∈ W y := by rw [hx]; exact mem_singleton_self x
    have hye : ∀ e : Fin 3, ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
        ∃ c', C y' = {c'} ∧ c' ≠ e := by
      intro e
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom e x
        (fun i _ => by rw [hUu]; exact mem_univ i)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      have hm' : (W y').card = 1 := le_antisymm (hnb y' hadj) (card_pos.2 ⟨z, hz⟩)
      have hk : vzk G H W a b c y' ≠ 2 := hk2 y' fun hl' => by
        have h1 := (vz_nlate hns hadj hl').2.1
        have h2 := (vz_m1_eq hG hN hdom hl'.1 hm' hz).2
        rw [h1, hτz] at h2
        have := card_le_card h2
        rw [f3_erase_card] at this
        simp at this
      obtain ⟨hcard, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' hk)).1
      rw [hm'] at hcard
      obtain ⟨c', hc'⟩ := card_eq_one.1 hcard
      refine ⟨y', hadj, hk, c', hc', fun hce => ?_⟩
      have := hmeet z hz
      rw [hc', hτz, hce] at this
      simp at this
    choose yy hadj hk cc hcc hne using hye
    obtain ⟨d, hd⟩ := f3_pick (cc 0) (cc 1) (cc 2) (hne 0) (hne 1) (hne 2)
    refine ⟨{d}, by rw [hm]; simp, fun i => ?_, .inl ?_⟩
    · have hcov : ∀ e, cc e = i → ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y' :=
        fun e he => ⟨yy e, hadj e, hk e, by rw [hcc e, he]; exact mem_singleton_self i⟩
      rcases hd i with h | h | h | h
      · exact .inl (by rw [h]; exact mem_singleton_self d)
      · exact .inr (hcov 0 h)
      · exact .inr (hcov 1 h)
      · exact .inr (hcov 2 h)
    · obtain ⟨-, -, hL⟩ := vz_ns1 hG hN hdom hns hx
      exact (hL _).2 ⟨d, by rw [hUu]; exact mem_univ d, rfl⟩
  · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) hU2
    have hL := ((vz_ns2 hG hN hdom hns hm).2.2)
    have hstat : ∀ y', H.Adj y y' → vzk G H W a b c y' ≠ 2 := fun y' hadj e => by
      have := vz_k0.2 (hall y' hadj)
      rw [this] at e
      exact absurd e (by decide)
    by_cases hα : ∃ y', H.Adj y y' ∧ ∃ d ∈ C y', d ≠ i
    · obtain ⟨y', hadj, d, hd, hdi⟩ := hα
      refine ⟨univ.erase d, by rw [hm, f3_erase_card], fun j => ?_, .inl ?_⟩
      · by_cases hjd : j = d
        · exact .inr ⟨y', hadj, hstat y' hadj, hjd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hjd, mem_univ j⟩)
      · exact (hL _).2 ⟨d, by rw [hi]; exact mem_erase.2 ⟨hdi, mem_univ d⟩, rfl⟩
    · push Not at hα
      refine ⟨univ.erase i, by rw [hm, f3_erase_card], fun j => ?_, .inr fun y' hadj j => ?_⟩
      · by_cases hji : j = i
        · subst hji
          obtain ⟨y', hadj, hne⟩ := vz_D3c hdom (y := y) (by omega)
          obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
          have : 0 < (C y').card := by
            rw [hcard]
            have := card_pos.2 hne
            omega
          obtain ⟨d, hd⟩ := card_pos.1 this
          exact .inr ⟨y', hadj, hstat y' hadj, hα y' hadj d hd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)
      · by_cases hji : j = i
        · subst hji
          by_cases hne : (C y').Nonempty
          · obtain ⟨d, hd⟩ := hne
            exact .inr (.inl (hα y' hadj d hd ▸ hd))
          · rw [not_nonempty_iff_eq_empty] at hne
            obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
            rw [hne, card_empty] at hcard
            have hW0 : W y' = ∅ := card_eq_zero.1 (by omega)
            rcases hdom.1 _ j (vz_tau_v hG hN j) y' with h | ⟨x', hx', -⟩ | ⟨y'', hadj'', h⟩
            · rw [hW0] at h; simp at h
            · rw [hW0] at hx'; simp at hx'
            · have hk'' : vzk G H W a b c y'' ≠ 2 := hk2 y'' fun hl'' =>
                vz_late_noI hG hN hdom hl'' j h
              obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y'' hk'')).1
              have := hmeet _ h
              rw [vz_tau_v hG hN] at this
              obtain ⟨d, hd⟩ := this
              rw [mem_inter, mem_singleton] at hd
              exact .inr (.inr ⟨y'', hadj'', hk'', hd.2 ▸ hd.1⟩)
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)

end

private theorem local_data (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (a b c : α) (hG : NoPair G)
    (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
    (hdom : Relax G H W a b c) :
    ∃ (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
      (∀ y, ∀ s ∈ L y, s.card ≤ (W y).card) ∧
      (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) ∧
      (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) ∧
      (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
        (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) ∧
      (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
        ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
          (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
          (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
            i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) := by
  refine ⟨vzL G H W a b c, vzU G H W a b c, vzk G H W a b c, vzw G H W a b c,
    fun y s hs => ?_, fun y i hi => ?_, fun y hy => vz_k0.1 hy, fun y hy => ?_,
    fun y hy C hC => vz_late_ok hG hN hdom (vz_k2.1 hy) C hC⟩
  · obtain ⟨hc, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    rw [hc]
    exact min_le_left _ _
  · rw [vz_U_mem] at hi
    push Not at hi
    obtain ⟨y', hy', x, hx, hτ⟩ := hi
    refine ⟨y', hy', fun s hs => ?_⟩
    obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    obtain ⟨d, hd⟩ := hmeet x hx
    rw [hτ, mem_inter, mem_singleton] at hd
    exact hd.2 ▸ hd.1
  · obtain ⟨hns, hnl⟩ := vz_k1.1 hy
    have hex := vz_exists_good hG hN hdom hns hnl
    have hw : vzw G H W a b c y = hex.choose := by simp [vzw, hex]
    rw [hw]
    exact hex.choose_spec

theorem partialThree (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α)
    (a b c : α) (hG : NoPair G)
    (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
    (hdom : Relax G H W a b c) :
    ∃ C : β → Finset (Fin 3), (∀ y, (C y).card ≤ (W y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
  obtain ⟨L, U, k, w, h1, h2, h3, h4, h5⟩ := local_data G H W a b c hG hN hdom
  exact vz3_lemB_aux H (fun y => (W y).card) L U k w h1 h2 h3 h4 h5
end RelativeThree

end PairedDomination
/- Finite mask tests. -/
namespace GraphBits
abbrev V := Fin 10
abbrev Map := V → V → Nat

def every (f : V → Nat) : Nat :=
  (((f 0 &&& f 1) &&& (f 2 &&& f 3)) &&& f 4) &&&
    (((f 5 &&& f 6) &&& (f 7 &&& f 8)) &&& f 9)
def someV (f : V → Nat) : Nat :=
  (((f 0 ||| f 1) ||| (f 2 ||| f 3)) ||| f 4) |||
    (((f 5 ||| f 6) ||| (f 7 ||| f 8)) ||| f 9)

def mask (n : Nat) := (1 <<< n) - 1
def minus (m x : Nat) := m ^^^ (m &&& x)
def seen (m : Nat) (t : Nat) : Prop := m.testBit t = true

structure Tab where
  live : Nat
  G : Map

def width (a : Tab) (n : Nat) :=
  if a.live < 1 <<< n then n else a.live.log2 + 1

def dup (w : Nat) (a : Tab) (i j : V) : Tab :=
  let d := width a w
  let b := a.live <<< d
  ⟨a.live ||| b, fun x y =>
     if (x = i ∧ y = j) ∨ (y = i ∧ x = j) then b
     else (a.G x y &&& a.live) ||| ((a.G x y &&& a.live) <<< d)⟩

def extend (r : V) : Nat → Nat → Tab → Tab
  | 0, _, a => a
  | n+1, w, a =>
    if h : n < 10 ∧ r.val < n then
      extend r n (2*w) (dup w a r ⟨n,h.1⟩)
    else a

def shift (a : Tab) (v d : Nat) : Tab :=
  let m := a.live &&& v
  let s := a.live ^^^ m
  if (m >>> d) <<< d = m ∧ s &&& (m >>> d) = 0 then
    ⟨s ||| (m >>> d), fun i j =>
      (a.G i j &&& s) ||| ((a.G i j &&& m) >>> d)⟩
  else a

def parity : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | k+1, d, m => parity k (d*2) (m ^^^ (m <<< d))

def slide (k : Nat) : Nat → Nat → Nat → Tab → Tab
  | 0, _, _, a => a
  | n+1, d, m, a =>
    let p := parity k 1 m
    slide k n (d*2) (minus m p) (shift a p d)

def pack (k : Nat) (a : Tab) : Tab :=
  slide k k 1 ((mask (1 <<< k) ^^^ a.live) <<< 1) a

def clash (g : Map) (r : Nat) (i j k : V) : Nat :=
  if i < j ∧ k ≠ i ∧ k ≠ j ∧ (j.val < r ∨ k.val < r) then
    minus (minus (g j k) (g i k)) (someV fun l =>
       if l < k ∧ l ≠ i ∧ l ≠ j then minus (g i l) (g j l) else 0)
  else 0
def badLex (g : Map) (r : Nat) :=
  someV fun i => someV fun j => someV fun k => clash g r i j k

def badTriple (g : Map) (r : Nat) :=
  someV fun i => someV fun j => someV fun k =>
    if i < j ∧ j < k ∧ k.val < r then every fun x => g i x ||| g j x ||| g k x
    else 0

def check (r : Nat) (a : Tab) : Tab :=
  ⟨minus (minus a.live (badLex a.G r)) (badTriple a.G r), a.G⟩

def init : Tab := ⟨1, fun i j => if i = j then 1 else 0⟩
def next (i : V) (w k : Nat) (a : Tab) :=
  pack k (check (if i = 8 then 10 else i.val + 1) (extend i 10 w a))

theorem seen_and {m n t : Nat} : seen (m &&& n) t ↔ seen m t ∧ seen n t := by
  simp [seen]
theorem seen_or {m n t : Nat} : seen (m ||| n) t ↔ seen m t ∨ seen n t := by
  simp [seen]
theorem seen_zero {t : Nat} : ¬ seen 0 t := by simp [seen]
theorem seen_minus {m n t : Nat} : seen (minus m n) t ↔ seen m t ∧ ¬ seen n t := by
  simp only [seen, minus, Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit t <;> cases n.testBit t <;> decide
theorem seen_left {m n t : Nat} :
    seen (m <<< n) t ↔ n ≤ t ∧ seen m (t - n) := by
  simp [seen, Nat.testBit_shiftLeft]
theorem seen_right {m n t : Nat} :
    seen (m >>> n) t ↔ seen m (n + t) := by
  simp [seen, Nat.testBit_shiftRight]
theorem seen_every {f : V → Nat} {t : Nat} : seen (every f) t ↔ ∀ i, seen (f i) t := by
  simp only [every, seen_and]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2,h3⟩,h4⟩,⟨⟨h5,h6⟩,h7,h8⟩,h9⟩ i
    fin_cases i <;> assumption
  · exact fun h => ⟨⟨⟨⟨h _, h _⟩, h _, h _⟩, h _⟩, ⟨⟨h _, h _⟩, h _, h _⟩, h _⟩
theorem seen_some {f : V → Nat} {t : Nat} : seen (someV f) t ↔ ∃ i, seen (f i) t := by
  simp only [someV, seen_or]
  constructor
  · rintro ((((h|h)|(h|h))|h)|(((h|h)|(h|h))|h)) <;> exact ⟨_, h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp_all

abbrev Rel := V → V → Prop
def holds (a : Tab) (E : Rel) (r : Nat) :=
  ∃ t, seen a.live t ∧ ∀ i j, i.val < r ∨ j.val < r ∨ i = j →
    (seen (a.G i j) t ↔ E i j)

theorem width_ok {a : Tab} {n t : Nat} (h : seen a.live t) : t < width a n := by
  have hl : a.live < 2 ^ width a n := by
    unfold width
    split
    · simpa only [Nat.one_shiftLeft] using ‹a.live < 1 <<< n›
    · exact Nat.lt_log2_self
  by_contra! ht
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (hl.trans_le
    (Nat.pow_le_pow_right (by decide) ht))).symm.trans h)

theorem shift_ok {a : Tab} {E : Rel} {r : Nat} (h : holds a E r) (v d : Nat) :
    holds (shift a v d) E r := by
  unfold shift
  dsimp only
  split
  · rename_i hc
    obtain ⟨t, ht, hm⟩ := h
    change _ ∧ (minus a.live v &&& ((a.live &&& v) >>> d)) = 0 at hc
    have excl (z) (h1 : seen (minus a.live v) z) (h2 : seen ((a.live &&& v) >>> d) z) : False := by
      have hh := seen_and.mpr ⟨h1,h2⟩
      rw [hc.2] at hh
      exact seen_zero hh
    by_cases hv : seen v t
    · have hmv := seen_and.mpr ⟨ht,hv⟩
      have hd : d ≤ t := (seen_left.mp (hc.1.symm ▸ hmv : seen (((a.live &&& v) >>> d) <<< d) t)).1
      have hpos : seen ((a.live &&& v) >>> d) (t-d) := seen_right.mpr (by rwa [Nat.add_sub_of_le hd])
      refine ⟨t-d, seen_or.mpr (.inr hpos), fun i j hij => ?_⟩
      change seen ((_ &&& minus a.live v) ||| ((_ &&& (a.live &&& v)) >>> d)) _ ↔ _
      rw [seen_or, seen_and, seen_right, Nat.add_sub_of_le hd, seen_and]
      exact ⟨fun he => (hm i j hij).mp (he.elim (fun x => (excl _ x.2 hpos).elim) And.left),
        fun he => .inr ⟨(hm i j hij).mpr he, hmv⟩⟩
    · have hs := seen_minus.mpr ⟨ht,hv⟩
      refine ⟨t, seen_or.mpr (.inl hs), fun i j hij => ?_⟩
      change seen ((_ &&& minus a.live v) ||| ((_ &&& (a.live &&& v)) >>> d)) _ ↔ _
      rw [seen_or, seen_and, seen_right, seen_and]
      exact ⟨fun he => (hm i j hij).mp (he.elim And.left (fun x =>
          (excl _ hs (seen_right.mpr x.2)).elim)),
        fun he => .inl ⟨(hm i j hij).mpr he, hs⟩⟩
  · exact h

theorem pack_ok {a : Tab} {E : Rel} {r : Nat} (h : holds a E r) (k : Nat) :
    holds (pack k a) E r := by
  suffices ∀ n d m a, holds a E r → holds (slide k n d m a) E r from this _ _ _ a h
  intro n
  induction n with
  | zero => exact fun _ _ _ hh => hh
  | succ n ih => exact fun _ _ _ hh => ih _ _ _ (shift_ok hh _ _)


structure Legal (N : Nat) (E : Rel) : Prop where
  refl : ∀ i, E i i
  sym : ∀ {i j}, E i j → E j i
  order : ∀ i j k, i < j → k ≠ i → k ≠ j → ¬ E i k → E j k →
    ∃ l, l < k ∧ l ≠ i ∧ l ≠ j ∧ E i l ∧ ¬ E j l
  pad : ∀ i j, N ≤ j.val → E i j → i = j
  triple : ∀ i j k, ∃ x : V, x.val < N ∧ ¬ E i x ∧ ¬ E j x ∧ ¬ E k x
  sat : ∀ i j : V, i.val < N → j.val < N → ¬ E i j →
    (∃ u v, ∀ x : V, x.val < N → x ≠ j → E i x ∨ E u x ∨ E v x) ∨
    (∃ u v, ∀ x : V, x.val < N → x ≠ i → E j x ∨ E u x ∨ E v x)

variable {N : Nat} {a : Tab} {E : Rel}

theorem dup_ok (h : Legal N E) (w t : Nat) (i j : V) (hp : seen a.live t) :
    ∃ s, seen (dup w a i j).live s ∧ ∀ x y,
      (seen (dup w a i j |>.G x y) s ↔
        if x = i ∧ y = j ∨ y = i ∧ x = j then E x y else seen (a.G x y) t) := by
  have ht := width_ok (n := w) hp
  let d := width a w
  have hlt : t < d := ht
  have large : ¬ seen a.live (d+t) := fun he => by
    have h' : d+t < d := width_ok he
    omega
  have had : seen (a.live <<< d) (d+t) := seen_left.mpr ⟨by omega, by simpa⟩
  by_cases hij : E i j
  · refine ⟨d+t, seen_or.mpr (.inr had), fun x y => ?_⟩
    simp only [dup]
    split
    · rename_i hm
      rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact iff_of_true had hij
      · exact iff_of_true had (h.sym hij)
    · unfold d at *
      simp only [seen_or, seen_and, seen_left, Nat.add_sub_cancel_left, large, hp,
        and_false, false_or, and_true, Nat.le_add_right, true_and]
  · refine ⟨t, seen_or.mpr (.inl hp), fun x y => ?_⟩
    simp only [dup]
    split
    · rename_i hm
      have hd : ¬ seen (a.live <<< d) t := fun hh => hlt.not_ge (seen_left.mp hh).1
      rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact iff_of_false hd hij
      · exact iff_of_false hd (fun he => hij (h.sym he))
    · simp only [seen_or, seen_and, seen_left, hp, ht.not_ge, and_true, false_and, or_false]

def exposed (r : V) (n : Nat) (x y : V) :=
  x.val < r.val ∨ y.val < r.val ∨ x = y ∨
    (x = r ∧ n ≤ y.val) ∨ (y = r ∧ n ≤ x.val)

theorem extend_ok (h : Legal N E) (r : V) (n w : Nat) (hn : n ≤ 10)
    (ha : ∃ t, seen a.live t ∧ ∀ i j, exposed r n i j → (seen (a.G i j) t ↔ E i j)) :
    holds (extend r n w a) E (if r = 8 then 10 else r.val + 1) := by
  induction n generalizing a w with
  | zero =>
    obtain ⟨t,ht,hm⟩ := ha
    refine ⟨t,ht,fun i j hij => hm i j ?_⟩
    unfold exposed
    split at hij <;> grind
  | succ n ih =>
    rw [extend]
    split
    · rename_i hk
      apply ih _ (by grind)
      obtain ⟨t,ht,hm⟩ := ha
      obtain ⟨s,hs,hg⟩ := dup_ok h w t r ⟨n,hk.1⟩ ht
      refine ⟨s,hs,fun i j hh => ?_⟩
      rw [hg]
      split
      · exact Iff.rfl
      · apply hm
        unfold exposed at *
        grind
    · obtain ⟨t,ht,hm⟩ := ha
      refine ⟨t,ht,fun i j hij => hm i j ?_⟩
      unfold exposed
      split at hij <;> grind

theorem check_ok {r : Nat} (h : Legal N E) (ha : holds a E r) : holds (check r a) E r := by
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t, seen_minus.mpr ⟨seen_minus.mpr ⟨ht,?_⟩,?_⟩, hm⟩
  · intro hc
    simp only [badLex, seen_some] at hc
    obtain ⟨i,j,k,hc⟩ := hc
    unfold clash at hc
    split at hc
    · rename_i H
      obtain ⟨⟨hjk,hik⟩,hl⟩ := seen_minus.mp hc |>.imp_left seen_minus.mp
      obtain ⟨l,hlk,hli,hlj,hi,hj⟩ := h.order i j k H.1 H.2.1 H.2.2.1
        (fun hh => hik ((hm i k (by grind)).mpr hh)) ((hm j k (by grind)).mp hjk)
      apply hl
      refine seen_some.mpr ⟨l,?_⟩
      rw [if_pos ⟨hlk,hli,hlj⟩]
      exact seen_minus.mpr ⟨(hm i l (by grind)).mpr hi, fun hh => hj ((hm j l (by grind)).mp hh)⟩
    · exact seen_zero hc
  · intro hc
    simp only [badTriple, seen_some] at hc
    obtain ⟨i,j,k,hc⟩ := hc
    split at hc
    · obtain ⟨l,_,hi,hj,hk⟩ := h.triple i j k
      have hx := seen_every.mp hc l
      rw [seen_or, seen_or, hm i l (by grind), hm j l (by grind), hm k l (by grind)] at hx
      tauto
    · exact seen_zero hc

theorem next_ok (h : Legal N E) (i : V) (w k : Nat) (ha : holds a E i.val) :
    holds (next i w k a) E (if i = 8 then 10 else i.val + 1) := by
  apply pack_ok
  apply check_ok h
  apply extend_ok h i 10 w le_rfl
  obtain ⟨t,ht,hm⟩ := ha
  exact ⟨t,ht,fun x y hxy => hm x y (by unfold exposed at hxy; grind)⟩

def almost (N : Nat) (g : Map) (x i : V) :=
  someV fun u => someV fun v =>
    if u < v ∧ u ≠ i ∧ v ≠ i ∧ u ≠ x ∧ v ≠ x then
      every fun y => if y = x ∨ N ≤ y.val then g x x else g i y ||| (g u y ||| g v y)
    else 0

def forced (N : Nat) (g : Map) (i j : V) :=
  if i.val < N ∧ j.val < N then g i j ||| almost N g i j ||| almost N g j i else g i i

def critical (N : Nat) (a : Tab) (k : Nat) : Tab :=
  pack k ⟨a.live &&& (forced N a.G 8 9 &&& forced N a.G 6 7 &&&
    forced N a.G 4 5 &&& forced N a.G 2 3), a.G⟩

def saturated (N : Nat) (a : Tab) : Tab :=
  ⟨a.live &&& every (fun i => every fun j => if i < j then forced N a.G i j else a.live), a.G⟩

def crop (a : Tab) (s n : Nat) : Tab :=
  ⟨(a.live >>> s) &&& mask n, fun i j => (a.G i j >>> s) &&& mask n⟩

def start := next 3 947 16 (next 2 130 15 (next 1 10 12 (next 0 1 9 init)))

structure Batch where
  s : Nat
  n : Nat
  n₅ : Nat
  n₆ : Nat
  n₇ : Nat
  n₈ : Nat

def batch (a : Tab) (b : Batch) :=
  let b₄ := crop a b.s b.n
  let b₅ := next 4 b.n 16 b₄
  let b₆ := next 5 b.n₅ 18 b₅
  let b₇ := next 6 b.n₆ 19 b₆
  let b₈ := next 7 b.n₇ 19 b₇
  let b₉ := next 8 b.n₈ 19 b₈
  saturated 10 (critical 10 b₉ 18)

theorem almost_ok (h : Legal N E) {g : Map} {t : Nat}
    (hh : ∀ i j, seen (g i j) t ↔ E i j)
    (i x u v : V) (huv : u ≤ v) (hc : ∀ y : V, y.val < N → y ≠ x → E i y ∨ E u y ∨ E v y) :
    seen (almost N g x i) t := by
  have miss : ¬ E i x ∧ ¬ E u x ∧ ¬ E v x := by
    obtain ⟨y,hyN,h1,h2,h3⟩ := h.triple i u v
    have hy : y = x := by
      by_contra he
      exact (hc y hyN he).elim h1 (fun h' => h'.elim h2 h3)
    exact hy ▸ And.intro h1 ⟨h2,h3⟩
  have hu : u ≠ x := fun e => miss.2.1 (e ▸ h.refl _)
  have hv : v ≠ x := fun e => miss.2.2 (e ▸ h.refl _)
  have hpair (p q : V) (hh' : ∀ y : V, y.val < N → y ≠ x → E p y ∨ E q y) : False := by
    obtain ⟨y,hyN,h1,h2,h3⟩ := h.triple p q x
    exact (hh' y hyN fun e => h3 (e ▸ h.refl _)).elim h1 h2
  have ne : u ≠ v := fun e => hpair i v (by subst u; exact fun y yn hy => by simpa using hc y yn hy)
  have h1 : u ≠ i := by
    rintro rfl
    exact hpair u v (fun y yn hy => by have := hc y yn hy; tauto)
  have h2 : v ≠ i := by
    rintro rfl
    exact hpair v u (fun y yn hy => by have := hc y yn hy; tauto)
  unfold almost
  refine seen_some.mpr ⟨u, seen_some.mpr ⟨v,?_⟩⟩
  rw [if_pos ⟨lt_of_le_of_ne huv ne,h1,h2,hu,hv⟩]
  refine seen_every.mpr fun y => ?_
  split
  · exact (hh x x).mpr (h.refl x)
  · simpa only [seen_or, hh] using hc y (by grind) (by grind)

theorem forced_ok (h : Legal N E) {g : Map} {t : Nat}
    (hh : ∀ i j, seen (g i j) t ↔ E i j) (i j : V) :
    seen (forced N g i j) t := by
  have aux (x y) (he : ∃ u v, ∀ z : V, z.val < N → z ≠ x → E y z ∨ E u z ∨ E v z) :
      seen (almost N g x y) t := by
    obtain ⟨u,v,hc⟩ := he
    rcases le_total u v with hl | hl
    · exact almost_ok h hh y x u v hl hc
    · exact almost_ok h hh y x v u hl (fun z zn hz => by have := hc z zn hz; tauto)
  unfold forced
  split
  case isFalse => exact (hh i i).mpr (h.refl i)
  rename_i hijN
  rw [seen_or, seen_or]
  by_cases hij : E i j
  · exact .inl (.inl ((hh i j).mpr hij))
  rcases h.sat i j hijN.1 hijN.2 hij with h1 | h1
  · exact .inr (aux j i h1)
  · exact .inl (.inr (aux i j h1))

theorem sat_ok (h : Legal N E) (k : Nat) (ha : holds a E 10) :
    holds (saturated N (critical N a k)) E 10 := by
  have htest (b : Tab) (hb : holds b E 10) : holds (saturated N b) E 10 := by
    obtain ⟨t,ht,hm⟩ := hb
    exact show holds (saturated N b) E 10 from
      ⟨t,seen_and.mpr ⟨ht, seen_every.mpr fun i => seen_every.mpr fun j => by
        split
        · exact forced_ok h (fun i j => hm i j (.inl i.isLt)) i j
        · exact ht⟩,hm⟩
  apply htest
  apply pack_ok
  obtain ⟨t,ht,hm⟩ := ha
  have ok := forced_ok h (g := a.G) (t := t) (fun i j => hm i j (.inl i.isLt))
  exact ⟨t,seen_and.mpr ⟨ht,seen_and.mpr ⟨seen_and.mpr
    ⟨seen_and.mpr ⟨ok 8 9, ok 6 7⟩,ok 4 5⟩,ok 2 3⟩⟩,hm⟩

theorem start_ok (h : Legal N E) : holds start E 4 := by
  have h0 : holds init E 0 := by
    refine ⟨0,by simp [init,seen], ?_⟩
    intro i j hij
    have he : i = j := by grind
    subst j
    exact iff_of_true (by simp [init, seen]) (h.refl i)
  have h1 := next_ok h 0 1 9 h0
  have h2 := next_ok h 1 10 12 h1
  have h3 := next_ok h 2 130 15 h2
  exact next_ok h 3 947 16 h3

theorem seen_mask {n t : Nat} : seen (mask n) t ↔ t < n := by
  simp [mask, seen, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem batch_ok (h : Legal 10 E) (b : Batch) (ha : holds (crop a b.s b.n) E 4) :
    holds (batch a b) E 10 := by
  have h5 := next_ok h 4 b.n 16 ha
  have h6 := next_ok h 5 b.n₅ 18 h5
  have h7 := next_ok h 6 b.n₆ 19 h6
  have h8 := next_ok h 7 b.n₇ 19 h7
  have h9 := next_ok h 8 b.n₈ 19 h8
  exact sat_ok h 18 h9

def link (c : Nat) (i j : V) := c.testBit (i.val * 10 + j.val)
def ofCode (c : Nat) : Rel := fun i j => link c i j = true
def hit (a : Tab) (c : Nat) :=
  every fun i => every fun j =>
    if link c i j then a.G i j else minus a.live (a.G i j)
def listed (a : Tab) (cs : List Nat) :=
  minus a.live (cs.foldr (fun c m => hit a c ||| m) 0) = 0

theorem seen_fold (f : Nat → Nat) (cs : List Nat) (t : Nat) :
    seen (cs.foldr (fun c m => f c ||| m) 0) t ↔ ∃ c ∈ cs, seen (f c) t := by
  induction cs with
  | nil => simp [seen_zero]
  | cons c cs ih => simp [seen_or, ih]

theorem listed_ok {cs : List Nat} (ha : holds a E 10) (hl : listed a cs) :
    ∃ c ∈ cs, E = ofCode c := by
  obtain ⟨t,ht,hm⟩ := ha
  have hc : seen (cs.foldr (fun c m => hit a c ||| m) 0) t := by
    by_contra nh
    have hh := seen_minus.mpr ⟨ht,nh⟩
    unfold listed at hl
    rw [hl] at hh
    exact seen_zero hh
  obtain ⟨c,hc,hh⟩ := (seen_fold (hit a) cs t).mp hc
  refine ⟨c,hc,?_⟩
  funext i j
  apply propext
  have hs := seen_every.mp (seen_every.mp hh i) j
  rw [← hm i j (.inl i.isLt)]
  unfold ofCode
  split at hs
  · exact iff_of_true hs (by assumption)
  · exact iff_of_false (seen_minus.mp hs).2 (by assumption)

def covers (b : Batch) (t : Nat) := b.s ≤ t ∧ t < b.s + b.n

theorem crop_ok {t : Nat} (b : Batch) (hb : covers b t)
    (ht : seen a.live t)
    (hm : ∀ i j, i.val < 4 ∨ j.val < 4 ∨ i = j → (seen (a.G i j) t ↔ E i j)) :
    holds (crop a b.s b.n) E 4 := by
  have h1 := hb.1
  have h2 := hb.2
  have hl : t - b.s < b.n := by omega
  refine ⟨t-b.s,seen_and.mpr ⟨seen_right.mpr (by rwa [Nat.add_sub_of_le h1]),
    seen_mask.mpr hl⟩, fun i j hij => ?_⟩
  simp only [crop, seen_and, seen_mask, seen_right, Nat.add_sub_of_le h1, hl, and_true]
  exact hm i j hij

open SimpleGraph Finset

variable {β : Type}

def Services (N : Nat) (E : Rel) (H : SimpleGraph β) (D : β → Finset V) : Prop :=
  ∀ y (x : V), x.val < N → (∃ i ∈ D y, E i x) ∨ ∃ z, H.Adj y z ∧ x ∈ D z

def Good (N : Nat) (E : Rel) : Prop :=
  ∀ {β : Type} (H : SimpleGraph β) (D : β → Finset V),
    Services N E H D → ∃ C : β → Finset (Fin 4), (∀ y, (C y).card ≤ (D y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z

def Complete (b : Batch) : Prop :=
  ∀ E, Legal 10 E → holds (crop start b.s b.n) E 4 → Good 10 E

theorem use_batch {b : Batch} {cs : List Nat} (hl : listed (batch start b) cs)
    (hg : ∀ c ∈ cs, Good 10 (ofCode c)) : Complete b := by
  intro E h he
  obtain ⟨c,hc,e⟩ := listed_ok (batch_ok h b he) hl
  rw [e]
  exact hg _ hc

/-
Bit positions in a mask index the 1024 possible sets of occupied rows.
For a row set A, touch tests intersection with A. The mask bill tests
whether the occupied rows dominate A horizontally.
-/

def tokens : Nat → V → Nat
  | 0, _ => 0
  | n+1, i =>
    let d := 2^n
    let q := tokens n i &&& mask d
    if i.val = n then mask d <<< d else q ||| (q <<< d)

def marks := tokens 10
def univMask := mask 1024
def touch (A : Nat) := someV fun i => if A.testBit i.val then marks i else 0
def served (c : Nat) (x : V) := someV fun i =>
  if link c i x then marks i else 0
def bill (c A : Nat) := every fun x =>
  if A.testBit x.val then served c x else univMask
def thresh : List Nat → Nat → Nat
  | _, 0 => univMask
  | [], _ + 1 => 0
  | m::l, k+1 => thresh l (k+1) ||| (m &&& thresh l k)

def vertices : List V := [0,1,2,3,4,5,6,7,8,9]
def wt (t : Nat) (m : Nat) := if m.testBit t then 1 else 0
def cost (l : List Nat) (t : Nat) := (l.map (wt t)).sum
def records (D : Finset V) (t : Nat) :=
  t < 1024 ∧ ∀ i, seen (marks i) t ↔ i ∈ D

theorem token_exists (D : Finset V) (n : Nat) :
    ∃ t < 2^n, ∀ i : V, i.val < n → (seen (tokens n i) t ↔ i ∈ D) := by
  induction n with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨t,ht,hm⟩ := ih
    rw [pow_succ]
    by_cases hn : ∃ i : V, i.val = n ∧ i ∈ D
    · refine ⟨2^n+t, by omega, fun i hi => ?_⟩
      rw [tokens]
      split
      · obtain ⟨j,hj,hjD⟩ := hn
        have hij : i = j := Fin.ext (Eq.trans (by assumption : i.val = n) hj.symm)
        exact iff_of_true (seen_left.mpr ⟨by omega, seen_mask.mpr (by omega)⟩) (hij ▸ hjD)
      · simp only [seen_or, seen_and, seen_mask, seen_left, Nat.add_sub_cancel_left,
          Nat.le_add_right, ht, and_true, true_and, hm i (by omega)]
        grind
    · refine ⟨t, by omega, fun i hi => ?_⟩
      rw [tokens]
      split
      · exact iff_of_false (fun h => ht.not_ge (seen_left.mp h).1)
          (fun h => hn ⟨i,by assumption,h⟩)
      · simp only [seen_or, seen_and, seen_mask, seen_left, ht.not_ge, ht,
          and_true, false_and, or_false, hm i (by omega)]

theorem records_exists (D : Finset V) : ∃ t, records D t := by
  obtain ⟨t,ht,hm⟩ := token_exists D 10
  exact ⟨t,ht, fun i => hm i i.isLt⟩

theorem thresh_spec {t : Nat} (ht : t < 1024) (l : List Nat) (k : Nat) :
    seen (thresh l k) t ↔ k ≤ cost l t := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact iff_of_true (seen_mask.mpr ht) (Nat.zero_le _)
    | succ k => simp [thresh, cost, seen_zero]
  | cons m l ih =>
    cases k with
    | zero => exact iff_of_true (seen_mask.mpr ht) (Nat.zero_le _)
    | succ k =>
      rw [thresh, seen_or, seen_and, ih, ih]
      have hdef : cost (m::l) t = wt t m + cost l t := by simp [cost]
      rw [hdef]
      unfold seen wt
      cases m.testBit t <;> simp
      omega

theorem count_tokens {D : Finset V} {t : Nat} (h : records D t) :
    cost (vertices.map marks) t = D.card := by
  have hv : vertices.toFinset = univ := by decide
  have hn : vertices.Nodup := by decide
  unfold cost
  rw [List.map_map, ← List.sum_toFinset _ hn, hv]
  calc
    _ = ∑ i : V, if i ∈ D then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, wt, ← h.2 i, seen]
    _ = D.card := by simp

theorem contained {u v t : Nat} (h : minus u v = 0) (hu : seen u t) : seen v t := by
  by_contra hv
  have := seen_minus.mpr ⟨hu,hv⟩
  rw [h] at this
  exact seen_zero this


theorem misses {c : Nat} {H : SimpleGraph β} {D : β → Finset V}
    (hd : Services N (ofCode c) H D)
    {p : β → Nat} (hp : ∀ y, records (D y) (p y))
    (A : Nat) (hA : A < 2^N) (y : β) (hy : ¬ seen (bill c A) (p y)) :
    ∃ z, H.Adj y z ∧ seen (touch A) (p z) := by
  unfold bill at hy
  rw [seen_every] at hy
  push Not at hy
  obtain ⟨x,hx⟩ := hy
  split at hx
  · rename_i ha
    have hxN : x.val < N := by
      by_contra! h
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (hA.trans_le
        (Nat.pow_le_pow_right (by decide) h))).symm.trans ha)
    rcases hd y x hxN with ⟨i,hi,hix⟩ | ⟨z,hz,hxz⟩
    · apply False.elim
      apply hx
      refine seen_some.mpr ⟨i,?_⟩
      rw [if_pos (show link c i x = true from hix)]
      exact ((hp y).2 i).mpr hi
    · refine ⟨z,hz,seen_some.mpr ⟨x,?_⟩⟩
      rw [if_pos ha]
      exact ((hp z).2 x).mpr hxz
  · exact (hx (seen_mask.mpr (hp y).1)).elim


/- A label either specifies one color, or gives a choice of two. The
first four labels are single colors. The others are the six unordered
pairs. Each occupied column gives a set of labels to be resolved.
A column bearing the pair {a,b} must have a neighbor bearing the same
pair, or one of the corresponding singleton labels. -/
abbrev Color := Fin 4
def unitLabel (i : Color) : V := ⟨i.val, by omega⟩
def lower : V → Color := ![0,1,2,3,0,0,0,1,1,2]
def upper : V → Color := ![0,1,2,3,1,2,3,2,3,3]
theorem lower_unit (i : Color) : lower (unitLabel i) = i := by revert i; decide
theorem upper_unit (i : Color) : upper (unitLabel i) = i := by revert i; decide
theorem label_cases (i : V) : i.val < 4 → unitLabel (lower i) = i := by
  revert i; decide
theorem label_eq (i : V) : i.val < 4 ↔ lower i = upper i := by revert i; decide

def Has (L : Finset V) (i : Color) := ∃ j ∈ L, lower j = i ∨ upper j = i

def Supported (H : SimpleGraph β) (L : β → Finset V) :=
  (∀ y i, ¬ Has (L y) i → ∃ z, H.Adj y z ∧ unitLabel i ∈ L z) ∧
  (∀ y j, j ∈ L y → 4 ≤ j.val → ∃ z, H.Adj y z ∧
    (j ∈ L z ∨ unitLabel (lower j) ∈ L z ∨ unitLabel (upper j) ∈ L z))


/-- Resolve one pair of colors. Every column already seeing an
endpoint may take the opposite endpoint. For the remaining columns
use the state assignment lemma with a Boolean state. -/
theorem orient (H : SimpleGraph β) (K : Set β) (P Q : β → Prop)
    (hne : ∀ y ∈ K, ∃ z, H.Adj y z ∧ (z ∈ K ∨ P z ∨ Q z)) :
    ∃ I : Set β, ∀ y ∈ K,
      (y ∈ I ∨ ∃ z, H.Adj y z ∧ ((z ∈ K ∧ z ∈ I) ∨ P z)) ∧
      (y ∉ I ∨ ∃ z, H.Adj y z ∧ ((z ∈ K ∧ z ∉ I) ∨ Q z)) := by
  classical
  let A := {y ∈ K | ¬ ∃ z, H.Adj y z ∧ (P z ∨ Q z)}
  let St := fun y => {b : Bool | y ∉ A →
    ((b = false → ∃ z, H.Adj y z ∧ P z) ∧ (b = true → ∃ z, H.Adj y z ∧ Q z)) ∨ y ∉ K}
  let R (y z : β) (s t : Bool) := H.Adj y z ∧ z ∈ K ∧ s ≠ t
  have openState (y : β) (hy : y ∈ A) (b : Bool) : b ∈ St y := fun hn => (hn hy).elim
  have next (y : β) (hy : y ∈ A) : ∃ z, H.Adj y z ∧ z ∈ K := by
    obtain ⟨z,hz,h⟩ := hne y hy.1
    exact ⟨z,hz,h.resolve_right fun h => hy.2 ⟨z,hz,h⟩⟩
  let w (y : β) := if hy : y ∈ A then (next y hy).choose else y
  have hw (y : β) (hy : y ∈ A) : H.Adj y (w y) ∧ w y ∈ K := by
    simp only [w,dif_pos hy]
    exact (next y hy).choose_spec
  have init (y : β) (hy : y ∉ A) : ∃ b, b ∈ St y := by
    by_cases h : y ∈ K
    · have he : ∃ z, H.Adj y z ∧ (P z ∨ Q z) := Classical.byContradiction fun hn => hy ⟨h,hn⟩
      obtain ⟨z,hz,hp|hq⟩ := he
      · exact ⟨false,fun _ => .inl ⟨fun _ => ⟨z,hz,hp⟩,by simp⟩⟩
      · exact ⟨true,fun _ => .inl ⟨by simp,fun _ => ⟨z,hz,hq⟩⟩⟩
    · exact ⟨false,fun _ => .inr h⟩
  obtain ⟨f,hf,hcert⟩ := PairedDomination.vz3_schedule A St w R init
    (fun y hy => ⟨(hw y hy).1.ne.symm, fun s _ =>
      ⟨!s,openState _ hy _,(hw y hy).1,(hw y hy).2,by cases s <;> decide⟩⟩)
    (fun y hy hwy => ⟨true,openState _ hy _,false,openState _ hwy _,
      ⟨(hw y hy).1,(hw y hy).2,by decide⟩,⟨(hw y hy).1.symm,hy.1,by decide⟩⟩)
  refine ⟨{y | f y = true}, fun y hy => ?_⟩
  by_cases h : y ∈ A
  · obtain ⟨z,hz,hzK,hn⟩ := hcert y h
    cases he : f y
    · have he' : f z = true := by
        cases hez : f z
        · exact (hn (he.trans hez.symm)).elim
        · rfl
      exact ⟨.inr ⟨z,hz,.inl ⟨hzK,he'⟩⟩,.inl (by simp [he])⟩
    · exact ⟨.inl he,.inr ⟨z,hz,.inl ⟨hzK,fun h => hn (he.trans (Eq.symm h))⟩⟩⟩
  · have h' := (hf y h).resolve_right (not_not.mpr hy)
    cases he : f y
    · obtain ⟨z,hz,hp⟩ := h'.1 he
      exact ⟨.inr ⟨z,hz,.inr hp⟩,.inl (by simp [he])⟩
    · obtain ⟨z,hz,hq⟩ := h'.2 he
      exact ⟨.inl he,.inr ⟨z,hz,.inr hq⟩⟩

theorem resolve (H : SimpleGraph β) (L : β → Finset V) (h : Supported H L) :
    ∃ C : β → Finset Color, (∀ y, (C y).card ≤ (L y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
  classical
  let K (j : V) := {y | j ∈ L y ∧ 4 ≤ j.val}
  let P (j : V) (y : β) := unitLabel (lower j) ∈ L y
  let Q (j : V) (y : β) := unitLabel (upper j) ∈ L y
  have support (j : V) (y : β) (hy : y ∈ K j) :
      ∃ z, H.Adj y z ∧ (z ∈ K j ∨ P j z ∨ Q j z) := by
    obtain ⟨hj,h4⟩ := hy
    obtain ⟨z,hz,hw⟩ := h.2 y j hj h4
    refine ⟨z,hz,hw.imp_left (fun he => ⟨he,h4⟩)⟩
  choose I hi using fun j => orient H (K j) (P j) (Q j) (support j)
  let F (y : β) (j : V) := if y ∈ I j then lower j else upper j
  let C (y : β) := (L y).image (F y)
  have fixed (y : β) (i : Color) (hy : unitLabel i ∈ L y) : i ∈ C y := by
    exact mem_image.mpr ⟨_,hy,by simp [F,lower_unit,upper_unit]⟩
  have cover (y : β) (i : Color) : i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
    by_cases hy : Has (L y) i
    · obtain ⟨j,hj,he⟩ := hy
      by_cases h4 : j.val < 4
      · have hi : lower j = i := he.elim id (Eq.trans ((label_eq _).mp h4))
        exact .inl (fixed y i (by rw [← hi,label_cases j h4]; exact hj))
      obtain ⟨hl,hu⟩ := hi j y ⟨hj,le_of_not_gt h4⟩
      rcases he with rfl|rfl
      · rcases hl with hm|⟨z,hz,⟨hk,hm⟩|hp⟩
        · exact .inl (mem_image.mpr ⟨_,hj,if_pos hm⟩)
        · exact .inr ⟨z,hz,mem_image.mpr ⟨_,hk.1,if_pos hm⟩⟩
        · exact .inr ⟨z,hz,fixed z _ hp⟩
      · rcases hu with hm|⟨z,hz,⟨hk,hm⟩|hp⟩
        · exact .inl (mem_image.mpr ⟨_,hj,if_neg hm⟩)
        · exact .inr ⟨z,hz,mem_image.mpr ⟨_,hk.1,if_neg hm⟩⟩
        · exact .inr ⟨z,hz,fixed z _ hp⟩
    · obtain ⟨z,hz,hw⟩ := h.1 y i hy
      exact .inr ⟨z,hz,fixed _ _ hw⟩
  exact ⟨C,fun _ => card_image_le,cover⟩

/- Each color and each pair has a set of rows in the certificate p.
If the occupied rows intersect that set, the recipe r must display
the color or, for a pair, the pair or a corresponding singleton.
In cases needing help from a neighbor, there must be a row of this
set which is not served horizontally. -/

abbrev Rules := Nat × List Nat
def cell (p : Nat) (j : V) := (p >>> (10 * j.val)) &&& 1023
def labels (r : Nat) := univ.filter fun j : V => r.testBit j.val
def size (r : Nat) := (vertices.map fun j => if r.testBit j.val then 1 else 0).sum
def prepared (r : Nat) (i : Color) :=
  vertices.any fun j => r.testBit j.val && (lower j == i || upper j == i)
def displays (r : Nat) (j : V) :=
  r.testBit j.val || r.testBit (lower j).val || r.testBit (upper j).val
def need (r : Nat) (j : V) :=
  if j.val < 4 then !(prepared r (lower j)) else r.testBit j.val
def validAt (c p r : Nat) (j : V) :=
  (if displays r j then univMask else minus univMask (touch (cell p j))) &&&
  (if need r j then minus univMask (bill c (cell p j)) else univMask)
def valid (c p r : Nat) :=
  thresh (vertices.map marks) (size r) &&& every (validAt c p r)
def legalRecipes (N c : Nat) (data : Rules) :=
  (vertices.all fun j => decide (cell data.1 j < 2^N)) &&
  minus univMask (data.2.foldr (fun r m => valid c data.1 r ||| m) 0) == 0

theorem in_vertices (j : V) : j ∈ vertices := by revert j; decide
theorem size_labels (r : Nat) : size r = (labels r).card := by
  have hv : vertices.toFinset = univ := by decide
  have hn : vertices.Nodup := by decide
  unfold size
  rw [← List.sum_toFinset _ hn, hv]
  simp [labels]
theorem prepared_eq (r : Nat) (i : Color) : prepared r i = true ↔ Has (labels r) i := by
  simp [prepared,List.any_eq_true,in_vertices,labels,Has]
theorem displays_eq (r : Nat) (j : V) : displays r j = true ↔
    (j ∈ labels r ∨ unitLabel (lower j) ∈ labels r ∨ unitLabel (upper j) ∈ labels r) := by
  simp [displays, labels, unitLabel, or_assoc]

theorem accept {c : Nat} {data : Rules} (hc : legalRecipes N c data = true) :
    Good N (ofCode c) := by
  intro β H D hd
  simp only [legalRecipes, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  choose p hp using (fun y => records_exists (D y))
  have ready (y : β) : ∃ r ∈ data.2, seen (valid c data.1 r) (p y) :=
    (seen_fold (valid c data.1) data.2 (p y)).mp
      (contained hc.2 (seen_mask.mpr (hp y).1))
  choose r _ hr using ready
  have small (y : β) : (labels (r y)).card ≤ (D y).card := by
    have hb := (seen_and.mp (hr y)).1
    rwa [thresh_spec (hp y).1, count_tokens (hp y), size_labels] at hb
  have local_rule (y : β) (j : V) :
      seen (validAt c data.1 (r y) j) (p y) :=
    seen_every.mp (seen_and.mp (hr y)).2 j
  have force (y : β) (j : V) (h : need (r y) j = true) :
      ∃ z, H.Adj y z ∧ displays (r z) j = true := by
    have hx := (seen_and.mp (local_rule y j)).2
    rw [if_pos h] at hx
    obtain ⟨z,hz,ht⟩ := misses hd hp _ (hc.1 j (in_vertices j)) y (seen_minus.mp hx).2
    refine ⟨z,hz,?_⟩
    have ht' := (seen_and.mp (local_rule z j)).1
    by_contra hh
    rw [if_neg hh] at ht'
    exact (seen_minus.mp ht').2 ht
  have support : Supported H (fun y => labels (r y)) := by
    constructor
    · intro y i hi
      have h4 : (unitLabel i).val < 4 := i.isLt
      have hn : need (r y) (unitLabel i) = true := by
        have hv := (prepared_eq (r y) i).not.mpr hi
        simp [need,h4,lower_unit,hv]
      obtain ⟨z,hz,hh⟩ := force y _ hn
      exact ⟨z,hz,by simpa [lower_unit,upper_unit] using (displays_eq _ _).mp hh⟩
    · intro y j hj h4
      have hn : need (r y) j = true := by
        simpa [need,not_lt.mpr h4,labels] using hj
      obtain ⟨z,hz,hh⟩ := force y _ hn
      exact ⟨z,hz,(displays_eq _ _).mp hh⟩
  obtain ⟨R,hb,hR⟩ := resolve _ _ support
  exact ⟨R,fun y => (hb y).trans (small y),hR⟩
def exceptions : List (Nat × Nat) := [
    (10, 832210804074280734752737803327), (10, 1030938359033729306755152862223),
    (10, 634246216857648751117910359103), (10, 713430820535642332750595476495),
    (10, 634226885864305143493870865423), (10, 634265533711745063858375609359),
    (10, 634241388237925642142206762015), (10, 634188235494541958874838285375),
    (10, 634338418577695455105604762655), (10, 634236538372177329676717505567),
    (10, 634202726099158910749568515103), (10, 634415832587451724866199276559),
    (10, 634415813697841818937030921231), (10, 634202782767700966606300630031),
    (10, 634319037828711981805407910975), (10, 634304509454248048992518880319),
    (10, 634255862268230485443051863103), (10, 634226885864300603646902647839),
    (10, 634241374066235798494561516607), (10, 634275306755317869520465665055),
    (10, 792635429668475256064539905039), (10, 634304528329950909709763689535),
    (10, 634255975761968641195132439567), (10, 792640270094120197863871900679),
    (9, 634135059270410091409991322639), (9, 634134988291964123379422776335)]

def paid (n : Nat) : List Nat → List Rules → Bool
  | [], _ => true
  | _::_, [] => false
  | c::cs, p::ps =>
    (exceptions.contains (n,c) || legalRecipes n c p) && paid n cs ps

def Exceptional : Prop := ∀ q ∈ exceptions, Good q.1 (ofCode q.2)
theorem paid_ok (h : Exceptional) {cs : List Nat} {ps : List Rules} (hp : paid N cs ps = true) :
    ∀ c ∈ cs, Good N (ofCode c) := by
  induction cs generalizing ps with
  | nil => simp
  | cons c cs ih =>
    cases ps with
    | nil => simp [paid] at hp
    | cons p ps =>
      simp only [paid, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hp
      intro x hx β H D hd
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases hp.1 with hx | hc
        · exact h _ hx H D hd
        · exact accept hc H D hd
      · exact ih hp.2 _ hx H D hd

/- Each exceptional labeling has a leaf or an isolated vertex.
Its closed neighborhood pays for one projection. Relabel the
deleted and unused positions as extra copies of an auxiliary row.
Only the target rows specified by U need service. -/

def leafTest (N g f U : Nat) (l p a b c : V) : Bool :=
  decide (l.val < N ∧ ∀ x : V, U.testBit x.val → x.val < N) && (decide (
  (∀ i, link g i l → i = l ∨ i = p) ∧
  (∀ i, link f i i) ∧ (∀ x y, link f x y → link f y x) ∧
  (∀ x, (link f x a ∨ link f x b) ↔ x ≠ c) ) && decide (
  (∀ x : V, U.testBit x.val → x ≠ l ∧ x ≠ p ∧
    ∀ y, link g y x → (y ≠ l ∧ y ≠ p) ∧ link f x y) ) && decide (
  (∀ i j, ∃ x : V, U.testBit x.val ∧ ¬ link f x i ∧ ¬ link f x j) ) && decide (
  (∀ x : V, ¬ U.testBit x.val → x ≠ a ∧ x ≠ b ∧ x ≠ c ∧
    ((link f x a ∧ link f x b) ∨ (link f x a ∧ link f x c) ∨ (link f x b ∧ link f x c)))))

open PairedDomination.RelativeThree in
theorem useLeaf (N g f U : Nat) (l p a b c : V) (h : leafTest N g f U l p a b c = true) :
    Good N (ofCode g) := by
  classical
  simp only [leafTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlN,hUN⟩,h⟩ := h
  obtain ⟨⟨⟨⟨hc,hr,hs,hN⟩,hU⟩,hp⟩,ho⟩ := h
  let F : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ link f x y
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,hs _ _ h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have linkF (x y : V) : (x = y ∨ F.Adj x y) ↔ link f x y := by
    change (x = y ∨ (x ≠ y ∧ link f x y)) ↔ _
    by_cases e : x = y
    · subst y
      simp [hr]
    · simp [e]
  have normal (x : V) : (x = a ∨ F.Adj x a ∨ x = b ∨ F.Adj x b) ↔ x ≠ c := by
    rw [← or_assoc (a := x = a) (b := F.Adj x a), linkF, linkF]
    exact hN x
  have hF : NoPair F := by
    intro i j
    obtain ⟨x,-,hxi,hxj⟩ := hp i j
    have h1 := not_or.mp ((linkF x i).not.mpr hxi)
    have h2 := not_or.mp ((linkF x j).not.mpr hxj)
    exact ⟨x,h1.1,h1.2,h2.1,h2.2⟩
  intro β H D hd
  let W (y : β) := (D y).filter fun i => i ≠ l ∧ i ≠ p
  let C (y : β) := (D y).filter fun i => ¬ (i ≠ l ∧ i ≠ p)
  have serves (x : V) (hu : U.testBit x.val = true) : Serves F H W x := by
    intro y
    obtain ⟨hl,hp',hx⟩ := hU x hu
    rcases hd y x (hUN x hu) with ⟨i,hi,e⟩ | ⟨z,hz,hx'⟩
    · obtain ⟨hkeep,hfx⟩ := hx i e
      have hiw : i ∈ W y := mem_filter.mpr ⟨hi,hkeep⟩
      rcases (linkF x i).mpr hfx with rfl|he
      · exact .inl hiw
      · exact .inr (.inl ⟨i,hiw,he⟩)
    · exact .inr (.inr ⟨z,hz,mem_filter.mpr ⟨hx',hl,hp'⟩⟩)
  have relax : Relax F H W a b c := by
    constructor
    · intro x i hi
      apply serves
      by_contra ht
      obtain ⟨hxa,hxb,hxc,htwo⟩ := ho x ht
      have h0 : link f x a → (0 : Fin 3) ∈ vzτ F a b c x := fun hh => by
        rw [vz_tau_out hxa hxb hxc]
        exact ((linkF x a).mpr hh).resolve_left hxa
      have h1 : link f x b → (1 : Fin 3) ∈ vzτ F a b c x := fun hh => by
        rw [vz_tau_out hxa hxb hxc]
        exact ((linkF x b).mpr hh).resolve_left hxb
      have h2 : link f x c → (2 : Fin 3) ∈ vzτ F a b c x := fun hh => by
        rw [vz_tau_out hxa hxb hxc]
        exact ((linkF x c).mpr hh).resolve_left hxc
      simp only [hi, mem_singleton] at h0 h1 h2
      rcases htwo with ⟨e,e'⟩|⟨e,e'⟩|⟨e,e'⟩ <;> grind
    · intro i j
      obtain ⟨x,hux,hxi,hxj⟩ := hp i j
      have h1 := not_or.mp ((linkF x i).not.mpr hxi)
      have h2 := not_or.mp ((linkF x j).not.mpr hxj)
      exact ⟨x, serves x hux,h1.1,h1.2,h2.1,h2.2⟩
  obtain ⟨L,hb,hl⟩ := partialThree F H W a b c hF normal relax
  let A (y : β) : Finset (Fin 4) := if (C y).Nonempty then {0} else ∅
  let P (y : β) : Finset (Fin 4) := A y ∪ (L y).image Fin.succ
  have zero (y : β) (h : (C y).Nonempty) : 0 ∈ P y :=
    mem_union_left _ (by simp [A,h])
  have next (y : β) (i : Fin 3) (h : i ∈ L y) : i.succ ∈ P y :=
    mem_union_right _ (mem_image_of_mem _ h)
  refine ⟨P,?_,?_⟩
  · intro y
    have h1 : (A y).card ≤ (C y).card := by
      unfold A
      split
      · rename_i he
        simpa using card_pos.mpr he
      · simp
    have he : (W y).card + (C y).card = (D y).card :=
      card_filter_add_card_filter_not (s := D y) (fun i => i ≠ l ∧ i ≠ p)
    have h2 : ((L y).image Fin.succ).card ≤ (W y).card := card_image_le.trans (hb y)
    exact (card_union_le _ _).trans (by omega)
  · intro y i
    cases i using Fin.cases with
    | zero =>
      rcases hd y l hlN with ⟨i,hi,h⟩|⟨z,hz,he⟩
      · have := hc _ h
        exact .inl (zero y ⟨i, mem_filter.mpr ⟨hi,by tauto⟩⟩)
      · exact .inr ⟨z,hz,zero z ⟨l,mem_filter.mpr ⟨he,by simp⟩⟩⟩
    | succ i =>
      rcases hl y i with hi|⟨z,hz,hi⟩
      · exact .inl (next y i hi)
      · exact .inr ⟨z,hz,next z i hi⟩

set_option maxHeartbeats 25000000 in
theorem allExceptional : Exceptional := by
  intro q hq
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact useLeaf 10 832210804074280734752737803327 832282130697931018002079628607 760 8 2 5 7 3 (by decide +kernel)
  · exact useLeaf 10 1030938359033729306755152862223 1030938359044115743418090650751 1008 3 0 6 8 4 (by decide +kernel)
  · exact useLeaf 10 634246216857648751117910359103 712236439333204732689105239615 511 9 9 0 1 8 (by decide +kernel)
  · exact useLeaf 10 713430820535642332750595476495 935022767774768378724447145551 429 9 6 0 8 7 (by decide +kernel)
  · exact useLeaf 10 634226885864305143493870865423 776589990972996709168233172495 511 9 9 0 4 8 (by decide +kernel)
  · exact useLeaf 10 634265533711745063858375609359 776628638820436629532737916431 511 9 9 0 4 8 (by decide +kernel)
  · exact useLeaf 10 634241388237925642142206762015 761749212875192081568363027999 511 9 9 0 5 8 (by decide +kernel)
  · exact useLeaf 10 634188235494541958874838285375 712178457970097940446033165887 511 9 9 0 1 8 (by decide +kernel)
  · exact useLeaf 10 634338418577695455105604762655 771749763529244937280709836319 511 9 9 0 5 7 (by decide +kernel)
  · exact useLeaf 10 634236538372177329676717505567 672612679590024681698836987423 511 9 9 0 2 6 (by decide +kernel)
  · exact useLeaf 10 634202726099158910749568515103 672578867317006262771687996959 511 9 9 0 3 5 (by decide +kernel)
  · exact useLeaf 10 634415832587451724866199276559 697550774591583142588311981583 511 9 9 0 6 5 (by decide +kernel)
  · exact useLeaf 10 634415813697841818937030921231 697550755701973236659143626255 511 9 9 0 6 5 (by decide +kernel)
  · exact useLeaf 10 634202782767700966606300630031 776565887876392532280662937103 511 9 9 0 4 5 (by decide +kernel)
  · exact useLeaf 10 634319037828711981805407910975 712309260304267963376602791487 511 9 9 0 4 7 (by decide +kernel)
  · exact useLeaf 10 634304509454248048992518880319 712294731929804030563713760831 511 9 9 0 1 8 (by decide +kernel)
  · exact useLeaf 10 634255862268230485443051863103 712246084743786467014246743615 511 9 9 0 2 6 (by decide +kernel)
  · exact useLeaf 10 634226885864300603646902647839 672603027082147955669022129695 511 9 9 0 2 6 (by decide +kernel)
  · exact useLeaf 10 634241374066235798494561516607 712231596541791780065756397119 511 9 9 0 3 6 (by decide +kernel)
  · exact useLeaf 10 634275306755317869520465665055 672651447973165221542585146911 511 9 9 0 1 8 (by decide +kernel)
  · exact useLeaf 10 792635429668475256064539905039 816156270344696517590863466127 347 9 7 0 4 8 (by decide +kernel)
  · exact useLeaf 10 634304528329950909709763689535 712294750805506891280958570047 511 9 9 0 1 8 (by decide +kernel)
  · exact useLeaf 10 634255975761968641195132439567 776619080870660206869494746639 511 9 9 0 4 8 (by decide +kernel)
  · exact useLeaf 10 792640270094120197863871900679 801305811409450260788749692551 343 9 7 1 2 8 (by decide +kernel)
  · exact useLeaf 9 634135059270410091409991322639 1014863276568330407582768090895 255 8 8 0 6 5 (by decide +kernel)
  · exact useLeaf 9 634134988291964123379422776335 1014863205589884439552199544591 255 8 8 0 4 7 (by decide +kernel)

/- Encode a closed adjacency matrix in row-major order. Among all
admissible completions and labelings choose the greatest matrix. -/
variable {α : Type} [Fintype α] [DecidableEq α]

structure Embed (G : SimpleGraph α) (N : Nat) (e : α → V) (R : Rel) : Prop where
  inj : Function.Injective e
  active : ∀ x, (e x).val < N
  fill : ∀ i : V, i.val < N → ∃ x, e x = i
  edges : ∀ x y, G.Adj x y → R (e x) (e y)

structure Candidate (G : SimpleGraph α) (N : Nat) (R : Rel) : Prop where
  refl : ∀ i, R i i
  sym : ∀ {i j}, R i j → R j i
  pad : ∀ i j, N ≤ j.val → R i j → i = j
  miss : ∀ i j k, ∃ x : V, x.val < N ∧ ¬ R i x ∧ ¬ R j x ∧ ¬ R k x
  sub : ∃ e : α → V, Embed G N e R

open Classical in
noncomputable def value (R : Rel) (p : V ×ₗ V) : Nat :=
  if R (ofLex p).1 (ofLex p).2 then 1 else 0

noncomputable def key (R : Rel) : Lex ((V ×ₗ V) → Nat) := toLex (value R)

theorem first_difference {F : Rel} (h : key F ≤ key E)
    (i j : V) (hF : F i j) (hE : ¬ E i j) :
    ∃ x y, E x y ∧ ¬ F x y ∧
      ∀ a b, a < x ∨ a = x ∧ b < y → (F a b ↔ E a b) := by
  classical
  have hne : key F ≠ key E := by
    intro he
    have := congrFun (congrArg ofLex he) (toLex (i,j))
    simp [key, value, hE, hF] at this
  have hlt : Pi.Lex (· < ·) (· < ·) (value F) (value E) := lt_of_le_of_ne h hne
  obtain ⟨p, hprev, hdrop⟩ := hlt
  generalize ep : ofLex p = xy
  obtain ⟨x,y⟩ := xy
  have ep' : p = toLex (x,y) := congrArg toLex ep
  subst p
  change (if F x y then 1 else 0 : Nat) < (if E x y then 1 else 0) at hdrop
  have hr : E x y ∧ ¬ F x y := by split_ifs at hdrop <;> first | omega | tauto
  refine ⟨x,y,hr.1,hr.2,fun a b hab => ?_⟩
  have he := hprev (toLex (a,b)) (by
    change Prod.Lex (· < ·) (· < ·) (a,b) (x,y)
    rcases hab with ha|⟨rfl,hb⟩
    · exact Prod.Lex.left _ _ ha
    · exact Prod.Lex.right _ hb)
  change (if F a b then 1 else 0 : Nat) = (if E a b then 1 else 0) at he
  split_ifs at he <;> first | omega | tauto

variable {G : SimpleGraph α}

omit [Fintype α] [DecidableEq α] in
theorem swap_candidate (hc : Candidate G N E) (i j : V) (hi : i.val < N) (hj : j.val < N) :
    Candidate G N (fun x y => E (Equiv.swap i j x) (Equiv.swap i j y)) := by
  let s := Equiv.swap i j
  have ss (x : V) : s (s x) = x := Equiv.swap_apply_self i j x
  have act (x : V) (hx : x.val < N) : (s x).val < N := by
    simp only [s, Equiv.swap_apply_def]
    split_ifs <;> grind
  refine ⟨fun x => hc.refl _, fun h => hc.sym h, ?_, ?_, ?_⟩
  · intro x y hy he
    have sy : s y = y := Equiv.swap_apply_of_ne_of_ne (by grind : y ≠ i) (by grind : y ≠ j)
    apply s.injective
    exact hc.pad _ _ (by rwa [sy]) he
  · intro u v w
    obtain ⟨x,hx,h1,h2,h3⟩ := hc.miss (s u) (s v) (s w)
    exact ⟨s x,act _ hx,by change ¬ E (s u) (s (s x)); rwa [ss],
      by change ¬ E (s v) (s (s x)); rwa [ss],
      by change ¬ E (s w) (s (s x)); rwa [ss]⟩
  · obtain ⟨e,he⟩ := hc.sub
    refine ⟨s ∘ e,s.injective.comp he.inj,fun x => act _ (he.active x),?_,?_⟩
    · intro x hx
      obtain ⟨u,hu⟩ := he.fill _ (act x hx)
      exact ⟨u,by simp [Function.comp_apply, hu, ss]⟩
    · intro x y hxy
      change E (s (s (e x))) (s (s (e y)))
      rw [ss,ss]
      exact he.edges x y hxy

def Best (G : SimpleGraph α) (N : Nat) (E : Rel) :=
  ∀ F, Candidate G N F → key F ≤ key E

omit [Fintype α] [DecidableEq α] in
theorem swap_order (hc : Candidate G N E) (hb : Best G N E)
    (i j k : V) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (hi : ¬ E i k) (hj : E j k) :
    ∃ l, l < k ∧ l ≠ i ∧ l ≠ j ∧ E i l ∧ ¬ E j l := by
  have hn : j.val < N := by
    by_contra! h
    exact hkj (hc.pad _ _ h (hc.sym hj))
  let s := Equiv.swap i j
  have si : s i = j := Equiv.swap_apply_left i j
  have sj : s j = i := Equiv.swap_apply_right i j
  have sk : s k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
  have same (x : V) (hxi : x ≠ i) (hxj : x ≠ j) : s x = x :=
    Equiv.swap_apply_of_ne_of_ne hxi hxj
  have hfst : E (s i) (s k) := by rwa [si,sk]
  have hnew := hb _ (swap_candidate hc i j (lt_trans hij hn) hn)
  obtain ⟨x,y,hxy,he,hp⟩ := first_difference hnew i k hfst hi
  change ¬ E (s x) (s y) at he
  change ∀ a b, a < x ∨ a = x ∧ b < y → (E (s a) (s b) ↔ E a b) at hp
  have hne : x ≠ y := by
    rintro rfl
    exact he (hc.refl _)
  have nx : x ≠ j := by
    rintro rfl
    by_cases hy : y = i
    · rw [sj,hy,si] at he
      exact he (hc.sym (hy ▸ hxy))
    have hy' := same y hy hne.symm
    rw [sj,hy'] at he
    apply he
    exact (hp i y (.inl hij)).mp (by rwa [si,hy'])
  have ny : y ≠ j := by
    rintro rfl
    by_cases hx : x = i
    · rw [sj,hx,si] at he
      exact he (hc.sym (hx ▸ hxy))
    have hx' := same x hx hne
    rw [sj,hx'] at he
    apply he
    exact (hp x i (.inr ⟨rfl,hij⟩)).mp (by rwa [hx',si])
  by_cases hx : x = i
  · subst x
    rw [si,same y hne.symm ny] at he
    refine ⟨y,?_,hne.symm,ny,hxy,he⟩
    by_contra! h
    rcases eq_or_lt_of_le h with e|e
    · exact hi (e.symm ▸ hxy)
    · exact hi ((hp i k (.inr ⟨rfl,e⟩)).mp hfst)
  rw [same x hx nx] at he
  by_cases hy : y = i
  · subst y
    rw [si] at he
    refine ⟨x,?_,hx,nx,hc.sym hxy,fun h => he (hc.sym h)⟩
    by_contra! h
    rcases eq_or_lt_of_le h with e|e
    · exact hi (hc.sym (e.symm ▸ hxy))
    · exact hi (hc.sym ((hp k i (.inl e)).mp (hc.sym hfst)))
  rw [same y hy ny] at he
  exact (he hxy).elim

omit [Fintype α] [DecidableEq α] in
theorem legal_best (hc : Candidate G N E) (hb : Best G N E) : Legal N E := by
  refine ⟨hc.refl,@hc.sym, swap_order hc hb,hc.pad,hc.miss,?_⟩
  intro i j hi hj hij
  let F : Rel := fun u v => E u v ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i)
  have hm : ¬ (∀ u v w, ∃ x : V, x.val < N ∧ ¬ F u x ∧ ¬ F v x ∧ ¬ F w x) := by
    intro hx
    have hh : Candidate G N F := by
      refine ⟨fun u => .inl (hc.refl u),?_,?_,hx,?_⟩
      · intro u v he
        rcases he with he|he|he
        · exact .inl (hc.sym he)
        · exact .inr (.inr he.symm)
        · exact .inr (.inl he.symm)
      · intro x y hy hxy
        rcases hxy with he|he|he
        · exact hc.pad x y hy he
        · grind
        · grind
      · obtain ⟨e,he⟩ := hc.sub
        exact ⟨e,he.inj,he.active,he.fill,fun x y hxy => .inl (he.edges x y hxy)⟩
    obtain ⟨x,y,e,ne,_⟩ := first_difference (hb F hh) i j (.inr (.inl ⟨rfl,rfl⟩)) hij
    exact ne (.inl e)
  push Not at hm
  obtain ⟨u,v,w,hall⟩ := hm
  have all (z : V) (hz : z.val < N) : F u z ∨ F v z ∨ F w z := by
    specialize hall z hz
    tauto
  obtain ⟨x,hx,h1,h2,h3⟩ := hc.miss u v w
  have he : ((u = i ∨ v = i ∨ w = i) ∧ x = j) ∨
      ((u = j ∨ v = j ∨ w = j) ∧ x = i) := by
    have := all x hx
    unfold F at this
    tauto
  have harr (p q : V) (h1 : p = i ∧ q = j ∨ p = j ∧ q = i)
      (h2 : u = p ∨ v = p ∨ w = p) :
      ∃ a b, ∀ z : V, z.val < N → z ≠ q → E p z ∨ E a z ∨ E b z := by
    have sub (z : V) (hz : z.val < N) (hne : z ≠ q) : E p z ∨ E u z ∨ E v z ∨ E w z := by
      have ha := all z hz
      have hr := hc.refl p
      unfold F at ha
      grind
    rcases h2 with rfl|rfl|rfl
    · exact ⟨v,w,fun z hz hn => by have := sub z hz hn; tauto⟩
    · exact ⟨u,w,fun z hz hn => by have := sub z hz hn; tauto⟩
    · exact ⟨u,v,fun z hz hn => by have := sub z hz hn; tauto⟩
  exact he.elim (fun h => .inl (harr i j (.inl ⟨rfl,rfl⟩) h.1))
    (fun h => .inr (harr j i (.inr ⟨rfl,rfl⟩) h.1))

/-- Every dominating set has size at least four, including in the
cases of small graphs where no three distinct vertices exist. -/
def NeedsFour (G : SimpleGraph α) :=
  ∀ s : Finset α, (∀ x, x ∈ s ∨ ∃ y ∈ s, G.Adj x y) → 4 ≤ s.card

theorem starting (G : SimpleGraph α) (hG : NeedsFour G)
    (hsize : Fintype.card α ≤ 10) : ∃ E, Candidate G (Fintype.card α) E := by
  classical
  have size4 : 4 ≤ Fintype.card α := by
    exact (hG univ fun _ => .inl (mem_univ _)).trans card_univ.le
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let e : α → V := fun x => Fin.castLE hsize (Fintype.equivFin α x)
  have inj : Function.Injective e := by
    intro x y h
    exact (Fintype.equivFin α).injective (Fin.ext (congrArg (fun z : V => z.val) h))
  have act (x : α) : (e x).val < Fintype.card α := (Fintype.equivFin α x).isLt
  let E : Rel := fun i j => i = j ∨ ∃ x y, e x = i ∧ e y = j ∧ G.Adj x y
  refine ⟨E,fun i => .inl rfl,?_,?_,?_,e,inj,act,?_,
    fun x y h => .inr ⟨x,y,rfl,rfl,h⟩⟩
  · intro i j h
    rcases h with h|⟨x,y,hx,hy,hxy⟩
    · exact .inl h.symm
    · exact .inr ⟨y,x,hy,hx,hxy.symm⟩
  · intro i j hj h
    rcases h with h|⟨x,y,hx,hy,hxy⟩
    · exact h
    · exact (hj.not_gt (hy ▸ act y)).elim
  · intro i j k
    let f := Function.invFun e
    have he (x) : f (e x) = x := Function.leftInverse_invFun inj x
    by_contra! hd
    let S : Finset α := {f i, f j, f k}
    have contains (x : α) (l : V) (hl : f l ∈ S) (hx : E l (e x)) :
        x ∈ (S : Set α) ∨ ∃ w ∈ (S : Set α), G.Adj x w := by
      rcases hx with h|⟨u,v,hu,hv,h⟩
      · rw [h,he] at hl
        exact .inl hl
      · rw [← hu,he] at hl
        obtain rfl := inj hv
        exact .inr ⟨u,hl,h.symm⟩
    have hs : ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y := by
      intro x
      have hm : E i (e x) ∨ E j (e x) ∨ E k (e x) := by
        by_cases h1 : E i (e x)
        · exact .inl h1
        by_cases h2 : E j (e x)
        · exact .inr (.inl h2)
        exact .inr (.inr (hd (e x) (act x) h1 h2))
      rcases hm with h|h|h
      · exact contains x i (by simp [S]) h
      · exact contains x j (by simp [S]) h
      · exact contains x k (by simp [S]) h
    have h1 := hG S hs
    have h2 : S.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    omega
  · intro i hi
    refine ⟨(Fintype.equivFin α).symm ⟨i.val,hi⟩,?_⟩
    apply Fin.ext
    simp [e]

theorem pick_max {X Y : Type} [Finite X] [LinearOrder Y]
    (p : X → Prop) (f : X → Y) (hp : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := hp
  obtain ⟨z,hz,hm⟩ := exists_max_image (univ.filter p) f
    ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨z,(mem_filter.mp hz).2,fun y hy => hm _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

theorem normal_form (G : SimpleGraph α) (hG : NeedsFour G)
    (hsize : Fintype.card α ≤ 10) :
    ∃ E e, Legal (Fintype.card α) E ∧ Embed G (Fintype.card α) e E := by
  classical
  obtain ⟨E,hc,hmax⟩ := pick_max (Candidate G (Fintype.card α)) key (starting G hG hsize)
  obtain ⟨e,he⟩ := hc.sub
  exact ⟨E,e,legal_best hc hmax,he⟩

omit [Fintype α] [DecidableEq α] in
theorem transfer (G : SimpleGraph α) (H : SimpleGraph β)
    (e : α → V) (he : Embed G N e E) (hlegal : Legal N E) (hg : Good N E)
    (W : β → Finset α)
    (hd : ∀ y x, x ∈ W y ∨ (∃ u ∈ W y, G.Adj x u) ∨ ∃ z, H.Adj y z ∧ x ∈ W z) :
    ∃ C : β → Finset Color, (∀ y, (C y).card ≤ (W y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
  let D (y : β) := (W y).image e
  have hs : Services N E H D := by
    intro y j hj
    obtain ⟨x,rfl⟩ := he.fill j hj
    rcases hd y x with h|⟨u,hu,ha⟩|⟨z,hz,hx⟩
    · exact .inl ⟨e x,mem_image_of_mem _ h,hlegal.refl _⟩
    · exact .inl ⟨e u,mem_image_of_mem _ hu,he.edges _ _ ha.symm⟩
    · exact .inr ⟨z,hz,mem_image_of_mem _ hx⟩
  obtain ⟨C,hc,h⟩ := hg H D hs
  exact ⟨C,fun y => (hc y).trans card_image_le,h⟩

/- For smaller orders only the first N vertices are active. There are no
edges to the remaining labels, apart from the formal diagonal. Witnesses
of non-domination must themselves lie among the active vertices. -/

def invalid (N r : Nat) (g : Map) :=
  (someV fun i => someV fun j =>
     if i.val < r ∧ N ≤ j.val ∧ i ≠ j then g i j else 0) |||
  (someV fun i => someV fun j => someV fun k =>
     if i < j ∧ j < k ∧ k.val < r then
       every fun x => if x.val < N then g i x ||| g j x ||| g k x else g x x
     else 0)

def reduceSize (N r k : Nat) (a : Tab) :=
  pack k ⟨minus a.live (invalid N r a.G), a.G⟩

def smallTable (N w4 w5 w6 w7 w8 k : Nat) :=
  let a := reduceSize N 4 14 start
  let b := reduceSize N 5 k (check 5 (extend 4 10 w4 a))
  let c := reduceSize N 6 k (check 6 (extend 5 10 w5 b))
  let d := reduceSize N 7 k (check 7 (extend 6 10 w6 c))
  let e := reduceSize N 8 k (check 8 (extend 7 10 w7 d))
  let f := reduceSize N 10 k (check 10 (extend 8 10 w8 e))
  saturated N (critical N f k)

theorem reduce_ok {r : Nat} (h : Legal N E) (k : Nat) (ha : holds a E r) :
    holds (reduceSize N r k a) E r := by
  apply pack_ok
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t,seen_minus.mpr ⟨ht,?_⟩,hm⟩
  simp only [invalid,seen_or, seen_some]
  rintro (⟨i,j,he⟩ | ⟨i,j,l,he⟩)
  · split at he
    · rename_i hc
      exact hc.2.2 (h.pad i j hc.2.1 ((hm i j (.inl hc.1)).mp he))
    · exact seen_zero he
  · split at he
    · obtain ⟨x,hx,hi,hj,hl⟩ := h.triple i j l
      have hw := seen_every.mp he x
      rw [if_pos hx, seen_or, seen_or, hm i x (by grind),
        hm j x (by grind), hm l x (by grind)] at hw
      tauto
    · exact seen_zero he

theorem smallTable_ok (h : Legal N E) (w4 w5 w6 w7 w8 k : Nat) :
    holds (smallTable N w4 w5 w6 w7 w8 k) E 10 := by
  have row (i : V) (w : Nat) (b : Tab) (hb : holds b E i.val) :
      holds (reduceSize N (if i = 8 then 10 else i.val+1) k
        (check (if i = 8 then 10 else i.val+1) (extend i 10 w b))) E
        (if i = 8 then 10 else i.val+1) := by
    apply reduce_ok h
    apply check_ok h
    apply extend_ok h i 10 w le_rfl
    obtain ⟨t,ht,hm⟩ := hb
    exact ⟨t,ht,fun x y hxy => hm x y (by unfold exposed at hxy; grind)⟩
  have h4 := reduce_ok h 14 (start_ok h)
  have h5 := row 4 w4 _ h4
  have h6 := row 5 w5 _ h5
  have h7 := row 6 w6 _ h6
  have h8 := row 7 w7 _ h7
  have h9 := row 8 w8 _ h8
  exact sat_ok h k h9
def b0 : Batch := ⟨0, 580, 3394, 17619, 59880, 116438⟩
def l0 : List Nat := [
    832210804074280734752737803327, 1030938359033729306755152862223, 891709319292684060526334041103,
    1011169928031094100133109947407, 634333542545271148007654636607, 634425513466495490666615811079,
    1110259018298268437488260361223, 1189409809855225343993975942151, 1228985205486418075033309031431,
    1229217546064949214167499287559]

def b1 : Batch := ⟨580, 537, 3361, 17642, 59992, 112994⟩
def l1 : List Nat := [
    644159389666180165594923613247, 762885576854329803139972283455, 644217720041540717372075359295,
    822307302612066155488661945407, 644043408196366086224062119039, 644043351417341976094706957439,
    644120706419366242022467927103, 644237043951497465991221427263, 644275748799165890098206325791,
    644159465357788345178835368991, 663889096653907794309634260095, 664005380101047694952292908095,
    634149578215069324737774763135, 752991709055858899848405335167, 634149578216222246242381675583,
    871834576198871437433690635295, 634149578216223372142288550943, 654184107173295005299253546015,
    891636783485324818114988313631, 1050750121918026296489443167263, 1130017649896769949747484068895,
    654145459180875205730504838175, 852022739567140843079857114143]

def b2 : Batch := ⟨1117, 268, 2857, 17157, 59954, 113611⟩
def l2 : List Nat := [
    634246216857648751117910359103, 792659568070020140825408949263, 713430820535642332750595476495,
    634202719005231771195637120127, 634260799636249837831024000031, 752991690166392827636639480959,
    871834576198853387855112420383, 634149559288639960783388867711, 634149502509615850654033706111,
    752986859185480851989451652223, 752986856826605707562679663743, 871829745222557601826080013343,
    871829742859066267781253069855]

def b3 : Batch := ⟨1385, 392, 2948, 17381, 59884, 113266⟩
def l3 : List Nat := [
    634164068780465388366549089407, 634164071145105142515445759039, 634164071143954472810652564607,
    723314981527041527683996548159, 802582509503484965233301240863, 713421142081360589362675334271,
    752996537712553320402008423551, 991299994685846134465991097407, 1030933419346100561737042476063,
    673773285980878635650994224191, 713406653806732691774542822431, 1130027326025693630987930471455,
    1050759798049255820739170307103, 1129988602178244587692376493087, 772919630740902105481699433503,
    634294906683410691575709285407, 634372240304652232663481039903, 634294868757043366115442506815,
    634333535493949358696016460863, 951821724060430753566959913999, 951821724078859518426532072463,
    951686003249879733596782185487, 634270407143284438972299820095, 634270463959257171160137317407,
    634251028924973335228926016639, 634251026566098190802154028159]

def b4 : Batch := ⟨1777, 357, 2743, 17375, 59931, 115688⟩
def l4 : List Nat := [
    634193052270256458317192952959, 673768447901449189356526042239, 634251026586906967327403703423,
    713401818143863873833119284351, 713401813419189300552275197055, 1001208350647977225969418189887,
    1040841775308231653240469568543, 961574945503586101035120294975, 713416325213289610180180429839,
    634226885864305143493870865423, 634265533711745063858375609359, 634226885864304016496601939007,
    634343206900506271606228728895, 634188237869578373918572493887, 634265533711743936861106682943,
    634381911711204646372095671327, 634226885864305142396508814367, 634265533711745062761013558303,
    1050866561421020432950130412575, 654184111897967331315484232735, 1011252441647807214188193942559,
    654067828456589786396115377183, 673855507382720080799224355855, 634304518880453271938567191615,
    634226845691690937193445145663, 634319047241082076327496989759, 634241388237925642142206762015,
    713430865382124807706691787791, 634280149530625879990307175455, 634241388237924518443470650431,
    634241390562142214136836357183, 634381909299225234371383639071, 634377075975576831731826801695,
    634222050128677327756239944735, 634338427994753735232708525087, 634280149530621380788709538847,
    634188235494541958874838285375, 634226845710209672890511735871]

def b5 : Batch := ⟨2134, 369, 3127, 17340, 59927, 119016⟩
def l5 : List Nat := [
    634338371197214271504104111167, 634183402166286373816447876159, 634284989953964983863198469135,
    634284989972393748722770627599, 634207618461756053017693637647, 634280151894114969929769012239,
    634323864068639626816249756735, 634246228658953270216365276223, 634168911570750079641299680319,
    634168911552231348342296378431, 634168892681140173712131324991, 634241392960286497717892512831,
    634202744960953672721029495871, 634222047767474913041821432895, 634164075848957393424990043199,
    634241371691122956367524232255, 634222050147176885775781428287, 634183402152451243197751983167,
    634260697994616806140286172223, 634241388237920019246176369727, 634241388235616428036776328255,
    634323861712068075797850848319, 1149853718917582189683641740295, 1070683282906064406911367834631,
    1110278530631845980152817302559, 1110181571003652468373982329887, 674000800293947950278300986375,
    1110205773574166265298441780255, 634255890614094827094644145183, 634236547819211775425677147167,
    634275309114199806697962257439]

def b6 : Batch := ⟨2503, 205, 2740, 16726, 59669, 119803⟩
def l6 : List Nat := [
    634270435631849873635418356767, 634193064121212177930341366815, 634333542536047705670775159871,
    634270454521455280362989075487, 634193082992298853358908783647, 951748806211760398534458788879,
    951671453553623229303993977871, 792616143707837487194578144271, 634348089986558500746445241375,
    634328685637406505162849205311, 634270468688536815732637350943, 634328685635102916152472435775,
    634270468683929633313803779103, 634270468683927383713013333023]

def b7 : Batch := ⟨2708, 268, 2681, 16349, 59917, 117435⟩
def l7 : List Nat := [
    673991128887390752044804533255, 634164085316820917146109574207, 634149578205832338616697912447,
    634338418577695455105604762655, 634202718977489595360714325119, 634304528371519134236100738111,
    634323871184615200194991176767, 634319037842538032695862180927, 634319040203703224547803348031,
    634183390369594664510242929695, 634265521876919092823773559935, 634343195108407072840033188927,
    634338364127495097192845360191, 634299657248044345604715904063, 634338361764008266747645852735,
    634168902129480381946704067711, 634168864350422453384348073087, 634168826442489517885157964927,
    634183376164393529406127242367, 634164033369510477737160244351, 634202718959060830505445522559,
    634202735525444078949874367551, 634299659611535681848599608383]

def b8 : Batch := ⟨2976, 282, 2700, 15868, 59920, 114450⟩
def l8 : List Nat := [
    1149834366659447300376331611143, 951705293995180062400790449167, 951685951181778279432820149263,
    673923419320057289936538188863, 1110200947315620772658203900959, 951666608368664162793686088735,
    634348099431286958625450408991, 634193092437031814837574876191, 634231721558345770092054281279,
    634193073563620127514024836159, 634270369405785690456559025215, 634236538372177329676717505567,
    634309375878413863356606757919, 634294868729301192479559728191, 951763299154352632637045132303,
    634333533146583125802246945855, 951666627295077736663756098575, 951685932329115874060290542607,
    634328699802201241193811065887, 634410907016117396513219468303, 951821724083475708113272753167,
    951744050894713373368150707215, 951743956338937177685653310479, 951666622570409914384356854799,
    634372256842158441045593148431, 634391599655254507004483587087, 634275240545404829322569829391,
    634328699799880726301402807359, 634270402430141328208094641215, 634193092437017147352510643263,
    634193054694907840848636984351]

def b9 : Batch := ⟨3258, 302, 2664, 16547, 59958, 114022⟩
def l9 : List Nat := [
    634217193178207196199798340735, 634236535991303262158688779391, 634159164480665566453611789439,
    634251026592671574919090371647, 634309356968032126696242117695, 634178564072927328853172616319,
    634154333485916214980680809599, 931531604991766919806189571075, 634173657386582178301645880447,
    634173655027704779876036902015, 1120109303333164224345541753887, 881960815391952229473822227487,
    634381949593683201661802167327, 951676275048245164110899076111, 634343185659067909977463307295,
    634202744988624982963490233375, 634202782730735415367270767647, 634202726099158910749568515103,
    634280149539831202512999857183, 634280149539826703311402220575, 634207618473280764532887702543,
    951676350753667049229892242447, 634415832587451724866199276559, 634415813697841818937030921231,
    634396435358532965795791883279, 634202780406517725171343936527, 634280076248683288113878125583]

def b10 : Batch := ⟨3560, 309, 2846, 16246, 59966, 114879⟩
def l10 : List Nat := [
    634202782767700966606300630031, 1110215454425438098904868502559, 1110210613995185975099288239135,
    1110210613995183725498497793055, 911714911846109146440422919171, 1130056378047789065040574811139]

def b11 : Batch := ⟨3869, 257, 2734, 15567, 59998, 115388⟩
def l11 : List Nat := [
    713561667884690546908940454927, 792712761064287815414240758799, 713406642056237857375807327247,
    634367435393394087529630907423, 792669320148466993839650094111, 1110200933134699776625205099551,
    1110200933134697527024414653471, 634367409321441312243987807263, 792669320148466989445890161695,
    1110200933134693027822817016863]

def b12 : Batch := ⟨4126, 224, 2491, 15420, 59696, 113056⟩
def l12 : List Nat := [
    723426502540108329533723360287, 634343270800019826347034778655, 792683746844315282731980528671,
    634226874020264805388269026431, 634381918799361658543219645471, 634226911933963472111444147231,
    792698256317637773501792283655, 792659570396550430565000571911, 634377087818449682896031816735,
    634377085454960598454142811167, 634377085454958348853352365087, 634222040719746820066209987711,
    792698253972683222536582056975, 713547160756048491433275149327, 713392153835724439128313678863,
    634188207174187056439613406271, 634168864360785273471643106367, 634164071139367589605513772159,
    634319037828711981805407910975, 634304509454248048992518880319, 634168883236416217263753083967,
    634377106799951000444146531359, 634222043025535750904306891903, 634207549930756193878889659519]

def b13 : Batch := ⟨4350, 171, 2315, 15032, 59774, 117916⟩
def l13 : List Nat := [
    634270482862562871033908534303, 951685927597537273720335256591, 951685965339647706124115790863,
    634391618632153140195109346335, 634352932766460107859346824223, 634333589953345992319722306591,
    634193054686845269382337166463, 634178564063728759560954068095, 653985588146701760604723600399,
    634255862268230485443051863103, 951724613205622159968721488911]

def b14 : Batch := ⟨4521, 212, 2533, 15737, 59939, 118086⟩
def l14 : List Nat := [
    634154371403063550467483303039, 961575002282624845698634464287, 634280149546753305472404659231,
    634260811456005672800412081183, 634241468642603889832441781279, 634202782721516546895650069535,
    634246228677410215586866240543, 634226885864300603646902647839, 634280149532922680648106351647,
    634280149530616837641040083999, 634260809080991806543304571935, 634280149530614588040249637919,
    634241374066235798494561516607, 634299742368246843956580695071, 634284989953969487497152023567,
    634381949582167497384525937695, 634381909336181737767876934687, 634343261341456095189847489567,
    634265625894804192848505977887, 634381947225595941968063740959]

def b15 : Batch := ⟨4733, 287, 3116, 18329, 59398, 119190⟩
def l15 : List Nat := [
    634386754488818815887595510815, 634391590192079224821681200159, 634391552413021296259325205535,
    634386756852307900331832941599, 634348108876011022613375654943, 634391592555568309265918630943,
    792688582538388629694511815711, 951685955899526426334468267023, 634391628081497932621528931359,
    951666655719019822871181630495, 951671491422280231805267319839, 634391630442681174056485624863,
    634391590159729868698379590687, 634275306755317869520465665055, 634270475774405893873277836319,
    634270473410914559830598384671, 951671510332658594068747537423, 792635429668475256064539905039,
    634314275441946913444531002383, 951666674627072045140715621391, 951685941734748482178487798799,
    634333523701859167159132044351, 634367390445810298151987346463, 634367390441194112931895213087]

def b16 : Batch := ⟨5020, 236, 2817, 17909, 59888, 118704⟩
def l16 : List Nat := [
    634294819185895248219528723519, 634154399709664389100108708991, 634377083082261617654099057695,
    634381918748574530429609286687, 634377085443444859089055751199, 634377085445750702098336488479,
    634319056711261576193574476831, 634241383522499241448452430879, 634381918785526530187845671967,
    634381956674940734388032478239, 634381918753172670464883137567, 634265635348760671289116703775,
    634246197934702954559353011327, 634188244925520860948968193087, 634304528329950909709763689535,
    634319035481345748911638395967, 634338416216503175719444266015, 634381899900672143996721806367,
    634265616459294599077350849567, 634377068919760168349533977631, 634260785478382623430163020831,
    634377066556268834304707034143, 634260783114891289385336077343, 634299657250361447647391349823,
    634391583090028678201176333343, 634275280777559958651640323103]

def b17 : Batch := ⟨5256, 272, 3047, 17992, 59975, 113527⟩
def l17 : List Nat := [
    634275223982466793945661742111, 634391618636764826282189102111, 634275299667156318597588032543,
    634391620997948067717145795615, 951705308162290910781615664135, 634270480496772376880227785759,
    634391580714996762359039761439, 951705293995191321434252135439, 634348099431282419875844242463,
    634348023725843617670960806975, 634231704996583214899734412415, 634270369373440837967210970175,
    634309340462816803605254995007, 634410904689602865044051446799, 634367404573636108542647843871,
    634255975761968641195132439567, 634367404594462932456042429471, 634212362183469099362265758847,
    634289997649702688067786341439, 634367399867480264366170864671, 634173714202558288223530056831,
    634212359819977767516378365055, 634173728355822749145860603007, 634289997649698188866188704831,
    634212378711731633158846741631, 634135085286179721417927621759]

def b18 : Batch := ⟨5528, 502, 3239, 18625, 59958, 113593⟩
def l18 : List Nat := [
    951676350758303535868079533063, 792640270094120197863871900679, 792708038864014696842293140495,
    871858830420971603348008721423, 634410989812220249049241213967, 871863590418812383360976149519,
    1030933523367416402792915524623, 634410992173403490484197907471, 1110278530659570118514518842383,
    1110239656581837338928376503311, 634333542526824342378473798719, 1110200975677687923288413625359,
    1110205773601890403660143320079, 634410992175709333493478644751, 634251019503357253893506612351,
    713401811060314160399222193279]

def b19 : Batch := ⟨6030, 752, 2492, 17866, 59893, 115932⟩
def l19 : List Nat := [
    634367390413496878380644072479, 663850411027391904613164842111, 664005380064082158024108768319,
    634415827876681949275504102415, 634188263810366248657616059455, 634265559652531811600150248511,
    634415827878987792284784839695, 634377085454947100832203586591, 634188226044048897887941311615,
    634338418568472096211366689823, 634260723949257856682843913279, 634207549930729145875666500735,
    653956562119665779172491590783, 634164033327912957737230859391, 634163957659440824974688058495,
    634163995401551257378468592767, 653951731143365489543798258815, 653951655474893356781255457919,
    653951693217003789185035992191, 634202718949821673828139596927, 653951731138758307124964686975,
    634202716590944275402530618495, 653951728779880908699355708543, 951821724097378258538808265743,
    951744050908615923793686219791, 951705364987528580856894508047, 634333533137359762509945584703,
    634270459236890697103630777375, 981381986095187215853338852415, 981401310018835259179041651775,
    664024734678500794859072355391, 822326619433573701169091542079, 634415832601354275291734789135,
    634260733393986318959912369215, 634280149530603340019100859423, 971488137187461090412665601087,
    971483296766427835044413406271, 971483296764124243835013364799, 634323861675102538869666708543,
    634168892644174641182010473535, 634246188486340204124544662591, 654111540601088998460164897855,
    653956571570161100772508662847, 654033867412326663715042851903, 1050750258979715069544423754755,
    911705230976370203625195105287]

def b20 : Batch := ⟨6782, 414, 2170, 15990, 59898, 117323⟩
def l20 : List Nat := [
    951705298731437942181100280847, 634328692720942696691263552575, 634173723628840085299735493759,
    634173721269962686874126515327, 634343232832070699608182037567, 634338456359054732988217613327,
    634338437469462876641930828815, 634338399506135630541711531023, 634188263801142806320736582719,
    634265559643308369263270771775, 634323871166168394565810338879, 634338359400521445111265180735,
    634323833405539233066353130559, 634323852239592945098511580223, 634168883208665047410855345215,
    634246179050830610353389534271, 654111531165579404689009769535, 634319002424627257419165301823,
    634319021258680969451323751487, 634164052227753071763667516479, 634241348069918634706201705535,
    654106700184667429041821940799, 634319000061140424774942522431, 634319018895194136807100972095,
    634164049864266239119444737087, 634241345706431802061978926143, 654106697821180596397599161407,
    634352894807729919926297893951, 634275205109059651985967488063, 634352894793894791502338661439,
    634410925905709257274715855887, 634352897171220131369953844239, 634270407152503316291486039103,
    634348099431268922253905017887, 634309340462803305987619126335, 634309338099316473343396346943,
    634212378711722634738505153663, 634135085286152673414704462975, 634154371375312378411258936447,
    634154295706840245648716135551, 634154333448950678052496669823, 634309333372342808054783343679,
    634212373987054812459105909887, 634135085281545490995870891135, 634154371370705195992425364607,
    634154295702233063229882563711, 634154333444343495633663097983, 634135082922668092570261912703,
    634154369011827797566816386175, 634154293343355664804273585279, 634154331085466097208054119551]

def b21 : Batch := ⟨7196, 557, 3402, 16180, 59912, 114254⟩
def l21 : List Nat := [
    1030952880310673564776143121415, 634367428302926843010593373215, 1110200933134699789832237923359,
    703464416579694416074397383807, 971483348855453952019426024479, 634207474225323027787823643775,
    673782869856515758827156733055, 693570567671968290633724132479, 634202643244411052140635815039,
    673778038875603783179968904319, 693565736691056314986536303743, 634202640885533653715026836607,
    673778036516726384754359925887, 693565734332178916560927325311, 733383298375096663319935839239,
    634255862305177986014689434687, 634391583117752811067450432543, 634352935123027168489420987423,
    634275299676375266148079475743, 634255862305179113014107954191, 634236614049859368737848810511]

def b22 : Batch := ⟨7753, 535, 4045, 17416, 59920, 118411⟩
def l22 : List Nat := [
    634391545320234522079420062751, 634275299657932955305286671391, 634391620988724704424844434463,
    634270463954654501188530191391, 634135085216936815522881928319, 634173657358939057383386840191,
    634135085272331126123911117951, 634193056988006729630207900799, 634192981282587100709089639551,
    673768376913779831748422728831, 634135082858059417097272949887, 634173655000061658957777861759,
    634135082913453727698302139519, 634193054629129331204598922367, 634192978923709702283480661119,
    673768374554902433322813750399, 852148472833229389683637619715, 634135078140304620245988015231,
    634173650282306862106492927103, 634135078195698930847017204863, 634193049911374534353313987711,
    634192974205954905432195726463, 673768369837147636471528815743, 991300112844239472541486291975,
    634352885363005961283182992447, 634294819185895250429264206911, 634352904238636905075292970047,
    634197935207709007387636735039, 634275231049874570330170924095, 693715941016740117559886683199,
    634270400068962594682983095359, 634372247378969621692843007007, 634333599347278433373356530719,
    634372285268383825893029813279, 634367451926288608811019246623, 634372228494115235495268293663,
    634134936386227657793437039743, 634135049833775768701217406079, 634135068704795026474832886911,
    634173640846797268335337798783, 634425503994029226731831827463, 753151577697665207627643100167,
    634348059104460468642945113151, 634270385915698133897823067199, 634386742701349291369159564319,
    634386747405268959796485266463, 634348099373577771476998790175, 634193057002987947255871511615,
    634348099431277925087308717087, 634270388279188344241967373343, 634406090202439805991363075087,
    634386747389038023023392775183, 634348061467950680086601063439, 634270388279188345341479017487]

def b23 : Batch := ⟨8288, 225, 1384, 5645, 17046, 31538⟩
def l23 : List Nat := [
    634348056740992812581055912975, 634193087710064914893399677967, 634270383552230477835933867023,
    634386785294669618013451426847]

def sm4 : List Nat := [
    634134936313486520338360567809]

def sm5 : List Nat := [
    634134936313486520338360568835]

def sm6 : List Nat := [
    634134936313486520338363718663, 634134936313486520344812465159]

def sm7 : List Nat := [
    634134936313513581557223263235, 634134936313504569927694035975, 634134936313486520345888308239,
    634134936313486533552921132047, 634134936313486535749796912143, 634134936313491026138121657359]

def sm8 : List Nat := [
    634134936368907896569161849863, 634134936368916930111604796423, 634135049816465041019385162759,
    634134936355066019309562158095, 634134936313486536855759387679, 634134936313513584858982546463,
    634134936313518084060580183071, 634134936322714399349658385439, 634134936313520333661370629151,
    634134936322716648950448831519, 634134936313520346868403452959, 634134936327341880947860618271,
    634134936327323831369282403359, 634134945762833425140437531679]

def sm9 : List Nat := [
    634309333372339427053303499779, 634135078192236785331716754435, 634193049907912388838013537283,
    634135068742896658976911404039, 634367409321427798111101660167, 634406057168867718475606404103,
    634135049816465041020461005839, 634367390413496875077805816847, 634135049816478565060769233935,
    634135049821081243845649251343, 634367390413496877274681596943, 634135002491401774665642826767,
    634367395140479536551280270351, 634135059270410091409991322639, 634135059284312641835526835215,
    634134988291964123379422776335, 634135007218377696152130735119, 634289981091431595501218225167,
    634135054561946158828578987023, 634135002493709873872731491343, 634135054550372004629090257935,
    634212345679439395892053007375, 634250998230745104198879271951, 634135054559640315819298249743,
    634135054541144128889564552207, 634134997762120018760209390607, 634135021468300414459803892767,
    634135030917647465293835967519, 634135012018958025372403285023, 634289981063707457139516685343,
    634135026199879008198369262623, 634134988291964122282060725279, 634299657192612807738993458207,
    634135016743630346851185695775, 634135035642319782359556267039, 634135021470608507069808098335,
    634135012025875545586838649887, 634134950538324474763425201183, 634135026188363303921093032991,
    634135026197559619210171235359, 634134950529087486447628434463, 634134988271197918851408968735,
    634144688150160198536143158303, 634173640843322725773765262399, 634134974124850003855751019583,
    634134936313521474971636923455, 634134936368915785572666113087, 634134936378130150444625886271,
    634134955212183862476784335935, 634134936382737332863459458111, 634134955216791044895617907775,
    634134936382764380866682616895, 634134964689266175594957175871, 634134964652300638666773036095,
    634154288575948681992475835455, 634134992998179614880332586047, 634192969477799003316250811455,
    634134974117932485767400078399, 634134950538323348863518325823, 634134955251452986216305228863,
    634134936385040924072859499583, 634134955219094636105017949247, 634134936385067972076082658367,
    634134964691569766804357217343, 634134964654604229876173077567, 634154288578252273201875876927,
    634134955219108133722653817919, 634134936385072471277680294975, 634134945802108193789885643839,
    634134945765160697631310183487, 634134945783589462490882341951, 634134969409324559257578863679,
    634144612481682438473055829055, 634134969372359026727458012223, 634154293296007070053160811583,
    634163955257831021484706987071]

def accountsl0 : List Rules := [
    (0, []),
    (0, []),
    (567271391241, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567271391241, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192107531, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550275917829, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687580653573, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (756233021445, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (790559205381, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (653254469637, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl1 : List Rules := [
    (558618542160, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558618542160, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558618542160, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558618542160, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558618544209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558618544209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558681456659, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558647885894, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558685653009, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558685653009, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558647934999, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (558748499991, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550028689419, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (110693995582373101569, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42,64,66,68,70]),
    (550028689419, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (232113757379539941659279361, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42,256,257,260,261,288]),
    (550028689419, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212642402, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212642402, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212642402, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212707874, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212707874, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212707874, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl2 : List Rules := [
    (0, []),
    (384872868354563313254409, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (63127910621511681, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (125894358335492, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (584396703825, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618756474897, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550036998225, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550036998225, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584392513617, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584392511571, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618752284689, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618752282643, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl3 : List Rules := [
    (550032867351, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550032867351, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550032867351, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618777415699, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530350609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618794192907, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (653120376843, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824772247563, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824772247563, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (84147284606978, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (31405102989313, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (841956266018, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (841956266018, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (841956266018, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (138649284399962591338726301703, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515]),
    (550162776075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550162776075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550162776075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550162776075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824705075209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824721836041, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (125069590269954, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (66520789155841, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (119297296957442, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550057949265, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550057947219, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl4 : List Rules := [
    (550074777615, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584400961551, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550125056019, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618777423891, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618777419799, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584400908354, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618777423889, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824780619795, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (454527773976821835501618, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (0, []),
    (456888957218187938631792, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550162776075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (456888957218187938631792, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (456888957218187938631792, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550162776075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (456888957218187938631792, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (456888957218187938631792, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (567346794530, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567346794530, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567346794530, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (122781528555177979805703, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (103892062623716578820103, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550166927409, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550095693873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550166927409, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (0, []),
    (66113130760793776848903, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (456888957218187947024484, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (64321765900289, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (240840690663185813866512, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (107202794766342, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (247940148903940, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550166956053, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (550095693873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl5 : List Rules := [
    (55525748310021, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (196263102447620, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (146393360969509026004995, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (146393360969509026004995, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (454527828019948640280642, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,34,40,42,128,129,136,137]),
    (460430732080340231307273, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550171148307, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (456888957218187947028576, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550037061651, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (381331093492273623601312, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (456888957218187947024480, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (66520789155841, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (101705127690242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (64321765900289, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (117098273701892, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550108299279, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (66520789155841, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (101705127690242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550125056019, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (461611323701057592238176, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (461611323701057592238176, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550166954007, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (859144527877, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584535056389, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (962144026635, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687513604107, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584535056389, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687534555147, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550095732747, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550095732747, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl6 : List Rules := [
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192097301, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824801511433, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (229034774420002460155913, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (687484209161, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158546993, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (132226261520900090363919, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550158544947, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (132226261520900090363919, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (132226261520900090363919, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137])]
def accountsl7 : List Rules := [
    (584459632645, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (27238751579176962, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (13636693232058369, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (0, []),
    (63127910621511681, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (47223665045850267060240, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (121617531172683777, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550158544947, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (66520856199171, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550037061651, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (343552161629316461891776, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (381331093492273623605408, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (168775336919042, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (186367506186244, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550074777615, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (187467017814020, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550158546993, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl8 : List Rules := [
    (584400969733, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (227854182799285023674418, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (227854182799285023674418, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (214989168189444, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (824839290891, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (230215366040719846281264, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074781707, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (66520789155841, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (101705127690242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (31336450621443, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (0, []),
    (214954808446984, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550162737201, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824776361989, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (70835497243869446209539, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (227854182799285019484194, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (214954825224200, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (269174889524119801446409, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (54700913201154, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (54700913201154, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (54700846090244, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (233757140902872105369609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (370705768905817039372293, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (370705768905817039372293, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (56668398007191515170824, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (64321832943617, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (459250140459622786416714, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (56668398009390534234120, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (56668398009390534234120, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137])]
def accountsl9 : List Rules := [
    (164377323929602, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550108299279, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (217153831731208, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550125056019, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175320101, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550058008599, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041192525, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (297105609428491266525814075395, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515]),
    (550057957449, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550057955403, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (696124475409, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (696124475409, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550229819403, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824801574919, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (203061758835413024245776, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (530085637702667447836710, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (530085637702667447836710, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (70835497243594702651395, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (54700913201154, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (0, []),
    (0, []),
    (370705768905817039372293, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (535988595806254521139209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (535988595806254521139209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137])]
def accountsl10 : List Rules := [
    (0, []),
    (687542929425, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687538739217, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687538737171, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (980448511114021177857612484611, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515]),
    (762571064199794249612872667139, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515])]
def accountsl11 : List Rules := [
    (618877964297, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (118059162072428593561609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (618748069897, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550225618965, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530354709, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530358801, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530356755, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091538447, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530358801, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530352663, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl12 : List Rules := [
    (618877990929, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550066405383, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (341190978388019069849680, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (85623918525808641, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (240840690626901930180625, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (89724963352094655383568, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (687547129859, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687505227779, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (365983402422947394158601, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (363622219181512571551755, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (363622219181512571551755, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (214954800058384, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (103892062623819657936901, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (618877984773, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618752280581, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550066391061, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550045419561, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (27134297974636545, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (0, []),
    (0, []),
    (550045419561, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550225623057, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091507757, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550045417515, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl13 : List Rules := [
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824776429571, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824809951235, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (33535574441985, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (212506491729684058931209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (389595234837295620194321, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (179770436358152, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (40631902717214721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (567237869577, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (0, []),
    (824776396803, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl14 : List Rules := [
    (550041227307, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824835094545, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550066405383, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550066405383, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (0, []),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (460430732080340231290897, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (550166956053, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (146393360969509026004995, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550225623057, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550095726609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550166960145, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550095726609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550225623057, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl15 : List Rules := [
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (33672879177729, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (824801566727, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (33535574441985, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (33810183913473, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (107477412618242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (33535574441985, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (107202803146758, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (0, []),
    (469875465046079521718289, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (467514281804644699111443, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (184172292832740864196611, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (417929433734513491460105, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (181811109591306041589765, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (107477400029192, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550158577683, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158573591, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl16 : List Rules := [
    (550158555177, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041192525, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099927047, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099927047, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099927047, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099927047, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175350791, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099927047, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (240840690626901930180625, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (33535574441985, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (416748842113795954315408, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (113336809120011600920577, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42,128,129,136,137]),
    (103620724849246209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (550066391061, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (0, []),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550066391061, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550104107025, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550104107025, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099916817, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099916817, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099914771, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099914771, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158551085, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074785799, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl17 : List Rules := [
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (33535574441985, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (465153098563209876504593, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (33535574441985, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (266813706282959605080069, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (469875465046079521718289, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (247940157284354, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (265633114662242185383954, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (207784125260008553250819, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (250139180539908, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (90123120106668033, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (250139180539908, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (332926837042859877695493, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (111600832888834, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (0, []),
    (550091534355, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091534355, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158551085, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091530263, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550058008599, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091530263, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550058008599, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158555177, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091509803, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024423509, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl18 : List Rules := [
    (184172292832740864196611, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (0, []),
    (687563888649, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (756216256521, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550259152905, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (232156258664373870072432648, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137,256,257,260,261]),
    (824868624393, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550259152905, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (962173360137, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687563888649, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192093209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824868624393, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (475369017586884390629591222280, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137,512,513,514,515,528]),
    (550259152905, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550125064203, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (618777432075, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl19 : List Rules := [
    (550091522079, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (575798444067, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (575928342561, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (15943421935617, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (49559937134821377, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (225949941514242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (15943421935617, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (363622219181512571551755, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (49630305878933505, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (382511685132782361673737, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (225949941514242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550053806115, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567216898083, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049615907, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049552481, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049581125, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212707875, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212644449, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212673093, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049611815, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212703783, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049611815, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567212703783, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (16218031407105, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (16218031407105, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (16218031407105, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (225949941514242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (460430732080340231290905, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (824797366305, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (841960458273, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (575932532769, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (696074176545, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (15943421935617, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (225949941514242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (141670994486639380791303, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (824797366305, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824793176097, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824793174051, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550183704609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550053808161, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550095710241, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567346796577, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567216900129, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567275563041, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (141670994486914124353539, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (277298568799925182127428102149, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515])]
def accountsl20 : List Rules := [
    (824784789511, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68719879454721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550058000415, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550058000415, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192093209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (198339392281075123306503, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (400220559423752196067488, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (13566324554989569, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (13723554667331586, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42]),
    (225949941514242, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (550158563361, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175324193, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550053808161, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550104090657, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567338416161, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158563361, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175324193, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049617953, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099900449, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567338416161, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158561315, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175322147, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550049615907, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550099898403, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (567338414115, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550125068295, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192093209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (232547011272708, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (207784125260008553250819, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (550158563361, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158561315, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091517987, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024415325, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041235491, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041172065, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041192525, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158557223, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550091513895, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024419417, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041231399, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041172065, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041196617, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024417371, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041231399, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041170019, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041194571, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl21 : List Rules := [
    (465153098563278562410501, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550225618965, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (687530354709, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (610158118977, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824835086361, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550087297089, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584413481025, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (601576572993, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550083106881, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584409290817, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (601572382785, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550083104835, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584409288771, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (601572380739, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (207784125246883133136901, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550125068295, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550162761753, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550125068295, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl22 : List Rules := [
    (550162761753, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (455708365597470586081305, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550225614873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (455708365610664725610513, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,128,129,136,137]),
    (550024443969, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550057965633, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024427601, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041223215, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074726465, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584400910401, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024441923, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550057963587, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024425555, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041223215, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074724419, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584400908355, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (965593230642596614455693606915, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515]),
    (550024437831, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550057959495, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024421463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041223215, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074720327, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584400904263, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (824818343943, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158538809, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550175316009, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (463972506942492431630406, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (463972506942492431630406, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (567338407977, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (463972506942492431630406, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (231395957661162639755289, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550062196761, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550225614873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550225614873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550158571545, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024380543, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024413279, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550024429647, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550057951311, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (584518295559, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (245563057109771575402503, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550074785799, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550041229353, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (207784125246814413725703, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountsl23 : List Rules := [
    (550192111623, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550074785799, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550108307463, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (550225614873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountssm4 : List Rules := [
    (8594130945, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountssm5 : List Rules := [
    (17188261891, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountssm6 : List Rules := [
    (34376523783, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (34376525829, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountssm7 : List Rules := [
    (68761440259, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68769818629, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68753047567, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68753051659, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68753053705, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (68757243913, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountssm8 : List Rules := [
    (137522880519, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137556404229, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (171882588165, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137539639305, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137506095135, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137506103319, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137506107411, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137514487827, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137506109457, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137514489873, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137506105365, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137510305803, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (137518680081, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (146100226065, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
def accountssm9 : List Rules := [
    (412409171971, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275054153731, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (292259147779, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275129575429, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (343781943301, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (378108127237, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275045761039, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (343765176331, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079286795, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275045765131, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (343765178377, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (66113130760450045181959, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (343769368585, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (0, []),
    (15668275593217, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (0, []),
    (70835497243319690395651, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (412417546249, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275112810505, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (233757140902322349555721, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (181811109590756285775877, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (343765178377, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (309376141321, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275112810505, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275049957385, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275049957385, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079278611, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079272473, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079276565, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (412388212747, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275083477003, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (230215366040170090467376, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
    (412396587025, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079272473, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (33260428099585, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
    (275079280657, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079276565, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275016433675, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275079280657, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275087661073, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275024807953, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275049949201, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (283669207057, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (309388709899, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275045756947, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012190271, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012206639, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012214823, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275028975655, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012218915, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275028979747, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012210731, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275020611607, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275037360163, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (292200452131, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275028973609, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (292196255785, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275045765131, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275016433675, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275029000207, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012220961, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275028981793, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012212777, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275020611607, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275037362209, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (292200454177, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275028977701, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275012208685, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275020615699, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275020585009, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275020597285, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275024805907, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (283606351891, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (275041552417, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (292204644385, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
    (300786190369, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]

/- Keep the independent kernel checks in one theorem so only one
temporary reduction workspace is live at a time. -/
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 7000 in
theorem covered (n : Nat) (hn : 4 ≤ n) (hu : n ≤ 10) (h : Legal n E)
    (hex : Exceptional) : Good n E := by
  have checked0 : listed (batch start b0) l0 := by unfold listed; decide +kernel
  have checked1 : listed (batch start b1) l1 := by unfold listed; decide +kernel
  have checked2 : listed (batch start b2) l2 := by unfold listed; decide +kernel
  have checked3 : listed (batch start b3) l3 := by unfold listed; decide +kernel
  have checked4 : listed (batch start b4) l4 := by unfold listed; decide +kernel
  have checked5 : listed (batch start b5) l5 := by unfold listed; decide +kernel
  have checked6 : listed (batch start b6) l6 := by unfold listed; decide +kernel
  have checked7 : listed (batch start b7) l7 := by unfold listed; decide +kernel
  have checked8 : listed (batch start b8) l8 := by unfold listed; decide +kernel
  have checked9 : listed (batch start b9) l9 := by unfold listed; decide +kernel
  have checked10 : listed (batch start b10) l10 := by unfold listed; decide +kernel
  have checked11 : listed (batch start b11) l11 := by unfold listed; decide +kernel
  have checked12 : listed (batch start b12) l12 := by unfold listed; decide +kernel
  have checked13 : listed (batch start b13) l13 := by unfold listed; decide +kernel
  have checked14 : listed (batch start b14) l14 := by unfold listed; decide +kernel
  have checked15 : listed (batch start b15) l15 := by unfold listed; decide +kernel
  have checked16 : listed (batch start b16) l16 := by unfold listed; decide +kernel
  have checked17 : listed (batch start b17) l17 := by unfold listed; decide +kernel
  have checked18 : listed (batch start b18) l18 := by unfold listed; decide +kernel
  have checked19 : listed (batch start b19) l19 := by unfold listed; decide +kernel
  have checked20 : listed (batch start b20) l20 := by unfold listed; decide +kernel
  have checked21 : listed (batch start b21) l21 := by unfold listed; decide +kernel
  have checked22 : listed (batch start b22) l22 := by unfold listed; decide +kernel
  have checked23 : listed (batch start b23) l23 := by unfold listed; decide +kernel
  have chkSm4 : listed (smallTable 4 1 1 1 1 1 6) sm4 := by unfold listed; decide +kernel
  have chkSm5 : listed (smallTable 5 11 11 11 11 11 9) sm5 := by unfold listed; decide +kernel
  have chkSm6 : listed (smallTable 6 43 43 43 43 43 11) sm6 := by unfold listed; decide +kernel
  have chkSm7 : listed (smallTable 7 168 276 276 276 276 13) sm7 := by unfold listed; decide +kernel
  have chkSm8 : listed (smallTable 8 651 1784 3188 3198 3198 15) sm8 := by unfold listed; decide +kernel
  have chkSm9 : listed (smallTable 9 2426 11305 36240 68251 68595 19) sm9 := by unfold listed; decide +kernel
  have paidl0 : paid 10 l0 accountsl0 = true := by decide +kernel
  have paidl1 : paid 10 l1 accountsl1 = true := by decide +kernel
  have paidl2 : paid 10 l2 accountsl2 = true := by decide +kernel
  have paidl3 : paid 10 l3 accountsl3 = true := by decide +kernel
  have paidl4 : paid 10 l4 accountsl4 = true := by decide +kernel
  have paidl5 : paid 10 l5 accountsl5 = true := by decide +kernel
  have paidl6 : paid 10 l6 accountsl6 = true := by decide +kernel
  have paidl7 : paid 10 l7 accountsl7 = true := by decide +kernel
  have paidl8 : paid 10 l8 accountsl8 = true := by decide +kernel
  have paidl9 : paid 10 l9 accountsl9 = true := by decide +kernel
  have paidl10 : paid 10 l10 accountsl10 = true := by decide +kernel
  have paidl11 : paid 10 l11 accountsl11 = true := by decide +kernel
  have paidl12 : paid 10 l12 accountsl12 = true := by decide +kernel
  have paidl13 : paid 10 l13 accountsl13 = true := by decide +kernel
  have paidl14 : paid 10 l14 accountsl14 = true := by decide +kernel
  have paidl15 : paid 10 l15 accountsl15 = true := by decide +kernel
  have paidl16 : paid 10 l16 accountsl16 = true := by decide +kernel
  have paidl17 : paid 10 l17 accountsl17 = true := by decide +kernel
  have paidl18 : paid 10 l18 accountsl18 = true := by decide +kernel
  have paidl19 : paid 10 l19 accountsl19 = true := by decide +kernel
  have paidl20 : paid 10 l20 accountsl20 = true := by decide +kernel
  have paidl21 : paid 10 l21 accountsl21 = true := by decide +kernel
  have paidl22 : paid 10 l22 accountsl22 = true := by decide +kernel
  have paidl23 : paid 10 l23 accountsl23 = true := by decide +kernel
  have paidsm4 : paid 4 sm4 accountssm4 = true := by decide +kernel
  have paidsm5 : paid 5 sm5 accountssm5 = true := by decide +kernel
  have paidsm6 : paid 6 sm6 accountssm6 = true := by decide +kernel
  have paidsm7 : paid 7 sm7 accountssm7 = true := by decide +kernel
  have paidsm8 : paid 8 sm8 accountssm8 = true := by decide +kernel
  have paidsm9 : paid 9 sm9 accountssm9 = true := by decide +kernel
  interval_cases n
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 1 1 1 1 1 6) chkSm4
    rw [e]
    intro β H D hd
    exact paid_ok hex paidsm4 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 11 11 11 11 11 9) chkSm5
    rw [e]
    intro β H D hd
    exact paid_ok hex paidsm5 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 43 43 43 43 43 11) chkSm6
    rw [e]
    intro β H D hd
    exact paid_ok hex paidsm6 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 168 276 276 276 276 13) chkSm7
    rw [e]
    intro β H D hd
    exact paid_ok hex paidsm7 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 651 1784 3188 3198 3198 15) chkSm8
    rw [e]
    intro β H D hd
    exact paid_ok hex paidsm8 c hc H D hd
  · obtain ⟨c,hc,e⟩ := listed_ok (smallTable_ok h 2426 11305 36240 68251 68595 19) chkSm9
    rw [e]
    intro β H D hd
    exact paid_ok hex paidsm9 c hc H D hd
  · intro β H D hd
    obtain ⟨t,ht,hm⟩ := start_ok h
    have hs : start.live = mask 8513 := by decide +kernel
    rw [hs,seen_mask] at ht
    by_cases ht0 : t < 580
    · exact use_batch checked0 (paid_ok hex paidl0) E h
        (crop_ok (a := start) (t := t) b0 (by change 0 ≤ t ∧ t < 580; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht1 : t < 1117
    · exact use_batch checked1 (paid_ok hex paidl1) E h
        (crop_ok (a := start) (t := t) b1 (by change 580 ≤ t ∧ t < 1117; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht2 : t < 1385
    · exact use_batch checked2 (paid_ok hex paidl2) E h
        (crop_ok (a := start) (t := t) b2 (by change 1117 ≤ t ∧ t < 1385; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht3 : t < 1777
    · exact use_batch checked3 (paid_ok hex paidl3) E h
        (crop_ok (a := start) (t := t) b3 (by change 1385 ≤ t ∧ t < 1777; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht4 : t < 2134
    · exact use_batch checked4 (paid_ok hex paidl4) E h
        (crop_ok (a := start) (t := t) b4 (by change 1777 ≤ t ∧ t < 2134; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht5 : t < 2503
    · exact use_batch checked5 (paid_ok hex paidl5) E h
        (crop_ok (a := start) (t := t) b5 (by change 2134 ≤ t ∧ t < 2503; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht6 : t < 2708
    · exact use_batch checked6 (paid_ok hex paidl6) E h
        (crop_ok (a := start) (t := t) b6 (by change 2503 ≤ t ∧ t < 2708; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht7 : t < 2976
    · exact use_batch checked7 (paid_ok hex paidl7) E h
        (crop_ok (a := start) (t := t) b7 (by change 2708 ≤ t ∧ t < 2976; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht8 : t < 3258
    · exact use_batch checked8 (paid_ok hex paidl8) E h
        (crop_ok (a := start) (t := t) b8 (by change 2976 ≤ t ∧ t < 3258; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht9 : t < 3560
    · exact use_batch checked9 (paid_ok hex paidl9) E h
        (crop_ok (a := start) (t := t) b9 (by change 3258 ≤ t ∧ t < 3560; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht10 : t < 3869
    · exact use_batch checked10 (paid_ok hex paidl10) E h
        (crop_ok (a := start) (t := t) b10 (by change 3560 ≤ t ∧ t < 3869; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht11 : t < 4126
    · exact use_batch checked11 (paid_ok hex paidl11) E h
        (crop_ok (a := start) (t := t) b11 (by change 3869 ≤ t ∧ t < 4126; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht12 : t < 4350
    · exact use_batch checked12 (paid_ok hex paidl12) E h
        (crop_ok (a := start) (t := t) b12 (by change 4126 ≤ t ∧ t < 4350; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht13 : t < 4521
    · exact use_batch checked13 (paid_ok hex paidl13) E h
        (crop_ok (a := start) (t := t) b13 (by change 4350 ≤ t ∧ t < 4521; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht14 : t < 4733
    · exact use_batch checked14 (paid_ok hex paidl14) E h
        (crop_ok (a := start) (t := t) b14 (by change 4521 ≤ t ∧ t < 4733; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht15 : t < 5020
    · exact use_batch checked15 (paid_ok hex paidl15) E h
        (crop_ok (a := start) (t := t) b15 (by change 4733 ≤ t ∧ t < 5020; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht16 : t < 5256
    · exact use_batch checked16 (paid_ok hex paidl16) E h
        (crop_ok (a := start) (t := t) b16 (by change 5020 ≤ t ∧ t < 5256; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht17 : t < 5528
    · exact use_batch checked17 (paid_ok hex paidl17) E h
        (crop_ok (a := start) (t := t) b17 (by change 5256 ≤ t ∧ t < 5528; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht18 : t < 6030
    · exact use_batch checked18 (paid_ok hex paidl18) E h
        (crop_ok (a := start) (t := t) b18 (by change 5528 ≤ t ∧ t < 6030; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht19 : t < 6782
    · exact use_batch checked19 (paid_ok hex paidl19) E h
        (crop_ok (a := start) (t := t) b19 (by change 6030 ≤ t ∧ t < 6782; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht20 : t < 7196
    · exact use_batch checked20 (paid_ok hex paidl20) E h
        (crop_ok (a := start) (t := t) b20 (by change 6782 ≤ t ∧ t < 7196; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht21 : t < 7753
    · exact use_batch checked21 (paid_ok hex paidl21) E h
        (crop_ok (a := start) (t := t) b21 (by change 7196 ≤ t ∧ t < 7753; omega) (by rwa [hs, seen_mask]) hm) H D hd
    by_cases ht22 : t < 8288
    · exact use_batch checked22 (paid_ok hex paidl22) E h
        (crop_ok (a := start) (t := t) b22 (by change 7753 ≤ t ∧ t < 8288; omega) (by rwa [hs, seen_mask]) hm) H D hd
    exact use_batch checked23 (paid_ok hex paidl23) E h
        (crop_ok (a := start) (t := t) b23 (by change 8288 ≤ t ∧ t < 8513; omega) (by rwa [hs, seen_mask]) hm) H D hd


/-- Each column receives at most as many colors as there are occupied
rows in it. Every closed neighborhood of columns sees all four colors. -/
theorem colors (G : SimpleGraph α) (H : SimpleGraph β)
    (hs : Fintype.card α ≤ 10) (hG : NeedsFour G)
    (W : β → Finset α)
    (hd : ∀ y x, x ∈ W y ∨ (∃ u ∈ W y, G.Adj x u) ∨ ∃ z, H.Adj y z ∧ x ∈ W z) :
    ∃ C : β → Finset Color, (∀ y, (C y).card ≤ (W y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
  have hl : 4 ≤ Fintype.card α := by
    exact (hG univ fun _ => .inl (mem_univ _)).trans card_univ.le
  obtain ⟨E,e,h,hsub⟩ := normal_form G hG hs
  exact transfer G H e hsub h (covered _ hl hs h allExceptional) W hd

end GraphBits

namespace ProjectColors

variable {α β : Type}

def Lower (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∀ s : Finset α, (∀ x, x ∈ s ∨ ∃ y ∈ s, G.Adj x y) → k ≤ s.card

def Served (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α) : Prop :=
  ∀ y x, x ∈ W y ∨ (∃ u ∈ W y, G.Adj x u) ∨ ∃ z, H.Adj y z ∧ x ∈ W z

def Projects (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∀ {β : Type} (H : SimpleGraph β) (W : β → Finset α), Served G H W →
    ∃ C : β → Finset (Fin k), (∀ y, (C y).card ≤ (W y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z

theorem lower_size [Fintype α] {G : SimpleGraph α} {k : ℕ} (h : Lower G k) :
    k ≤ Fintype.card α :=
  (h univ fun x => .inl (mem_univ x)).trans card_univ.le

theorem empty (G : SimpleGraph α) : Projects G 0 := by
  exact fun {_} _ _ _ => ⟨fun _ => ∅,fun _ => by simp,fun _ i => Fin.elim0 i⟩

/-- A partition into k parts. Filling the missing edges in each
part is allowed if no fewer than k vertices can then dominate. -/
theorem partition {G : SimpleGraph α} {k : ℕ} (p : α → Fin k) (h : Function.Surjective p)
    (hmin : ∀ S : Finset α, (∀ x, (∃ u ∈ S, p x = p u) ∨ ∃ u ∈ S, G.Adj x u) → k ≤ S.card) :
    Projects G k := by
  classical
  intro β H W hw
  choose g hg using h
  let U y := (W y).image p
  let C y := univ.filter fun i => i ∈ U y ∨ ¬ ∃ z, H.Adj y z ∧ i ∈ U z
  have inside {y i} (hi : i ∈ U y) : i ∈ C y :=
    mem_filter.mpr ⟨mem_univ _, .inl hi⟩
  have miss {y i} (hi : i ∉ C y) : ∃ z, H.Adj y z ∧ i ∈ U z :=
    Classical.byContradiction fun hn => hi (mem_filter.mpr ⟨mem_univ _,.inr hn⟩)
  refine ⟨C, fun y => ?_, fun y i => ?_⟩
  · let S := W y ∪ (C y)ᶜ.image g
    have hl : k ≤ S.card := by
      apply hmin
      intro x
      by_cases hx : p x ∈ C y
      · rcases hw y x with hm|⟨u,hu,ha⟩|⟨z,hz,hm⟩
        · exact .inl ⟨x,mem_union_left _ hm,rfl⟩
        · exact .inr ⟨u,mem_union_left _ hu,ha⟩
        · have ho := (mem_filter.mp hx).2.resolve_right
            (fun h => h ⟨z,hz,mem_image_of_mem p hm⟩)
          obtain ⟨u,hu,he⟩ := mem_image.mp ho
          exact .inl ⟨u,mem_union_left _ hu,he.symm⟩
      · exact .inl ⟨g (p x),mem_union_right _ (mem_image_of_mem g (mem_compl.mpr hx)),
          (hg _).symm⟩
    have hu : S.card ≤ (W y).card + (C y)ᶜ.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have he : (C y)ᶜ.card + (C y).card = k := by simp [card_compl_add_card]
    omega
  · by_cases hi : i ∈ C y
    · exact .inl hi
    obtain ⟨z,hz,hi⟩ := miss hi
    exact .inr ⟨z,hz,inside hi⟩

theorem cliques {G : SimpleGraph α} {k : ℕ} (h : Lower G k) (p : α → Fin k)
    (hp : Function.Surjective p)
    (hc : ∀ x y, p x = p y → x = y ∨ G.Adj x y) : Projects G k := by
  apply partition p hp
  intro S hs
  apply h
  intro x
  rcases hs x with ⟨u,hu,he⟩ | hu
  · rcases hc x u he with rfl|ha
    · exact .inl hu
    · exact .inr ⟨u,hu,ha⟩
  · exact .inr hu

theorem one [Fintype α] (G : SimpleGraph α) (h : Lower G 1) : Projects G 1 := by
  have he : Nonempty α := Fintype.card_pos_iff.mp (lower_size h)
  obtain ⟨x⟩ := he
  apply partition (fun _ => 0)
  · exact fun i => ⟨x,Subsingleton.elim _ _⟩
  · intro S hs
    rcases hs x with ⟨u,hu,-⟩|⟨u,hu,-⟩ <;> exact card_pos.mpr ⟨u,hu⟩

/-- A maximal independent set, also used in the complement graph. -/
theorem independent [Fintype α] (G : SimpleGraph α) :
    ∃ S : Finset α, (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧
      ∀ x ∉ S, ∃ y ∈ S, G.Adj x y := by
  classical
  let F := (univ : Finset (Finset α)).filter fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
  obtain ⟨S,hs,hmax⟩ := exists_max_image F Finset.card ⟨∅,by simp [F]⟩
  have hi := (mem_filter.mp hs).2
  refine ⟨S,hi,fun x hx => ?_⟩
  by_contra! hn
  have hn' : insert x S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro u hu v hv
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · exact G.loopless.irrefl _
    · exact hn _ hv'
    · exact fun h => hn _ hu' h.symm
    · exact hi _ hu' _ hv'
  have := hmax _ hn'
  rw [card_insert_of_notMem hx] at this
  omega

/-- A maximal independent set of the complement and its complement
form a partition into two classes. Making both classes cliques leaves
each vertex with a non-neighbor in the other class. -/
theorem two [Fintype α] (G : SimpleGraph α) (h : Lower G 2) : Projects G 2 := by
  classical
  obtain ⟨S,hi,hd⟩ := independent Gᶜ
  let p : α → Fin 2 := fun x => if x ∈ S then 0 else 1
  have cross (x : α) : ∃ y, p y ≠ p x ∧ ¬ G.Adj y x := by
    by_cases hx : x ∈ S
    · have hn : ∃ y, Gᶜ.Adj x y := by
        by_contra! he
        have hsmall : 2 ≤ ({x} : Finset α).card := by
          apply h
          intro y
          by_cases eq : x = y
          · exact .inl (by simp [eq])
          exact .inr ⟨x,mem_singleton_self _,(show G.Adj x y from
            Classical.byContradiction fun hh => he y ((compl_adj _ _ _).mpr ⟨eq,hh⟩)).symm⟩
        simp at hsmall
      obtain ⟨y,hy⟩ := hn
      have out : y ∉ S := fun he => hi x hx y he hy
      exact ⟨y,by simp [p,hx,out],(compl_adj _ _ _).mp hy.symm |>.2⟩
    · obtain ⟨y,hy,ha⟩ := hd x hx
      exact ⟨y,by simp [p,hx,hy],(compl_adj _ _ _).mp ha.symm |>.2⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α from
    lt_of_lt_of_le (by decide) (lower_size h))
  obtain ⟨y,he,-⟩ := cross x
  have onto : Function.Surjective p := by
    intro i
    have hi : p x = i ∨ p y = i := by omega
    exact hi.elim (fun e => ⟨x,e⟩) (fun e => ⟨y,e⟩)
  apply partition p onto
  intro U hu
  by_contra! hlt
  have hu' : U.Nonempty := by
    rcases hu x with ⟨z,hz,-⟩|⟨z,hz,-⟩ <;> exact ⟨z,hz⟩
  have hp := card_pos.mpr hu'
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  obtain ⟨w,hp,ha⟩ := cross z
  simpa [hp,ha] using hu w

private theorem perm_of_hall_on {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (F : V → Finset V)
    (hall : ∀ B ⊆ A, B.card ≤ (B.biUnion F).card) :
    ∃ e : Equiv.Perm V, ∀ x ∈ A, e x ∈ F x := by
  let U := fun x => if x ∈ A then F x else univ
  have h : ∀ B : Finset V, B.card ≤ (B.biUnion U).card := by
    intro B
    by_cases hb : B ⊆ A
    · rw [biUnion_congr (t₂ := F) rfl (fun x hx => if_pos (hb hx))]
      exact hall B hb
    · obtain ⟨x, hx, ha⟩ := not_subset.mp hb
      exact card_le_card fun y _ => mem_biUnion.mpr ⟨x, hx, by simp [U,ha]⟩
  obtain ⟨f, hf, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' U).mp h
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, fun x hx => ?_⟩
  change f x ∈ F x
  simpa [U,hx] using mem x


/-- When no vertex is isolated and the order is at most twice a
lower bound for the domination number, there is a partition into
adjacent pairs. For Hall's condition replace a subset of a maximal
independent set by all its neighbors. -/
theorem tight [Fintype α] {G : SimpleGraph α} {k : ℕ} (h : Lower G k)
    (hs : Fintype.card α ≤ 2*k) (hne : ∀ x, ∃ y, G.Adj x y) :
    ∃ p : α → Fin k, Function.Surjective p ∧
      ∀ x y, p x = p y → x = y ∨ G.Adj x y := by
  classical
  obtain ⟨S,hi,hd⟩ := independent G
  have neighbor (x) (hx : x ∈ S) (y : α) (hxy : G.Adj x y) : y ∈ Sᶜ :=
    mem_compl.mpr fun hy => hi x hx y hy hxy
  have h1 : k ≤ S.card := h S (fun x => or_iff_not_imp_left.mpr (hd x))
  have h2 : k ≤ Sᶜ.card := by
    apply h
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y,hy⟩ := hne x
      exact .inr ⟨y,neighbor _ hx _ hy,hy⟩
    · exact .inl (mem_compl.mpr hx)
  have cn := card_compl_add_card S
  have sk : S.card = k := by omega
  have ck : Sᶜ.card = k := by omega
  let N (x : α) := univ.filter fun y => G.Adj x y
  have hall (B : Finset α) (hb : B ⊆ S) : B.card ≤ (B.biUnion N).card := by
    have hm (x : α) (hx : x ∈ B) (y : α) (hxy : G.Adj x y) : y ∈ B.biUnion N :=
      mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
    have hc : k ≤ ((S \ B) ∪ B.biUnion N).card := by
      apply h
      intro x
      by_cases hx : x ∈ B
      · obtain ⟨y,hxy⟩ := hne x
        exact .inr ⟨y,mem_union_right _ (hm x hx y hxy),hxy⟩
      by_cases hxS : x ∈ S
      · exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨hxS,hx⟩))
      obtain ⟨y,hy,ha⟩ := hd x hxS
      by_cases hyB : y ∈ B
      · exact .inl (mem_union_right _ (hm y hyB x ha.symm))
      · exact .inr ⟨y,mem_union_left _ (mem_sdiff.mpr ⟨hy,hyB⟩),ha⟩
    have := hc.trans (card_union_le _ _)
    rw [card_sdiff_of_subset hb] at this
    have := card_le_card hb
    omega
  obtain ⟨m,hm⟩ := perm_of_hall_on S N hall
  have link (x) (hx : x ∈ S) : G.Adj x (m x) := (mem_filter.mp (hm x hx)).2
  have eq : S.image m = Sᶜ := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun x hx => neighbor x hx _ (link _ hx)
    · rw [card_image_of_injective _ m.injective]
      omega
  let e := Fintype.equivFinOfCardEq (α := ↥S) (by simpa using sk : Fintype.card ↥S = k)
  have rep (x : α) : ∃ i : ↥S, x = i.val ∨ x = m i.val := by
    by_cases hx : x ∈ S
    · exact ⟨⟨x,hx⟩,.inl rfl⟩
    have hm' : x ∈ S.image m := eq.symm ▸ mem_compl.mpr hx
    obtain ⟨u,hu,he⟩ := mem_image.mp hm'
    exact ⟨⟨u,hu⟩,.inr he.symm⟩
  choose r hr using rep
  have fix (i : ↥S) : r i.val = i := by
    rcases hr i.val with he|he
    · exact Subtype.ext he.symm
    · have hm' : i.val ∈ S.image m :=
        mem_image.mpr ⟨_,(r i.val).property,he.symm⟩
      rw [eq] at hm'
      exact (mem_compl.mp hm' i.property).elim
  refine ⟨fun x => e (r x),?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i.val,congrArg e (fix i)⟩
  · intro x y he
    have he' := e.injective he
    have hx := hr x
    rw [he'] at hx
    have hy := hr y
    have hl := link _ (r y).property
    have hl' := hl.symm
    grind

/-- An isolated row pays for one color. All other rows must already
be served without its tokens. -/
theorem isolate {G : SimpleGraph α} {k : ℕ} (a : α) (ha : ∀ x, ¬ G.Adj a x)
    (h : Lower G (k+1))
    (ih : Lower (G.induce {x | x ≠ a}) k → Projects (G.induce {x | x ≠ a}) k) :
    Projects G (k+1) := by
  classical
  let U : Set α := {x | x ≠ a}
  have low : Lower (G.induce U) k := by
    intro S hs
    have ht : k+1 ≤ (insert a (S.image Subtype.val)).card := by
      apply h
      intro x
      by_cases hx : x = a
      · exact .inl (by simp [hx])
      rcases hs ⟨x,hx⟩ with he|⟨z,hz,he⟩
      · exact .inl (mem_insert_of_mem (mem_image_of_mem Subtype.val he))
      · exact .inr ⟨z.val,mem_insert_of_mem (mem_image_of_mem _ hz),induce_adj.mp he⟩
    exact Nat.le_of_succ_le_succ (ht.trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)))
  intro β H W hd
  let T (y : β) : Finset ↥U := (W y).subtype (fun x => x ≠ a)
  have hm (y) (x : ↥U) : x ∈ T y ↔ x.val ∈ W y := mem_subtype
  have ht : Served (G.induce U) H T := by
    intro y x
    rcases hd y x.val with e|⟨u,hu,he⟩|⟨z,hz,he⟩
    · exact .inl ((hm _ _).mpr e)
    · have hu' : u ≠ a := fun heq => ha x.val (heq ▸ he.symm)
      exact .inr (.inl ⟨⟨u,hu'⟩,(hm _ _).mpr hu,induce_adj.mpr he⟩)
    · exact .inr (.inr ⟨z,hz,(hm _ _).mpr he⟩)
  obtain ⟨C,hc,hC⟩ := ih low H T ht
  let V (y : β) := if a ∈ W y then insert (0 : Fin (k+1)) ((C y).image Fin.succ)
    else (C y).image Fin.succ
  have old (y) (i : Fin k) (hi : i ∈ C y) : i.succ ∈ V y := by
    have he := mem_image_of_mem Fin.succ hi
    unfold V
    split
    · exact mem_insert_of_mem he
    · exact he
  have new (y) (hy : a ∈ W y) : 0 ∈ V y := by simp [V,hy]
  refine ⟨V,fun y => ?_,fun y i => ?_⟩
  · have hc' : ((C y).image Fin.succ).card ≤ (T y).card := card_image_le.trans (hc y)
    have he : (T y).card = ((W y).erase a).card := by
      simp only [T,card_subtype,filter_ne']
    unfold V
    split
    · rename_i ha
      exact (card_insert_le _ _).trans
        ((Nat.succ_le_succ hc').trans (by rw [he]; exact (card_erase_add_one ha).le))
    · exact hc'.trans (by rw [he]; exact card_le_card (erase_subset _ _))
  · cases i using Fin.cases with
    | zero =>
      rcases hd y a with h|⟨u,-,he⟩|⟨z,hz,he⟩
      · exact .inl (new _ h)
      · exact (ha _ he).elim
      · exact .inr ⟨z,hz,new _ he⟩
    | succ i =>
      rcases hC y i with hi|⟨z,hz,hi⟩
      · exact .inl (old _ _ hi)
      · exact .inr ⟨z,hz,old _ _ hi⟩

theorem small_order [Fintype α] (G : SimpleGraph α) (k : ℕ)
    (hn : Fintype.card α ≤ 10) (h : Lower G k)
    (three : ∀ {X : Type} [Fintype X] (F : SimpleGraph X), Lower F 3 → Projects F 3)
    (four : ∀ {X : Type} [Fintype X] (F : SimpleGraph X),
      Fintype.card X ≤ 10 → Lower F 4 → Projects F 4) : Projects G k := by
  classical
  induction k generalizing α with
  | zero => exact empty G
  | succ k ih =>
    by_cases hl : k+1 ≤ 4
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · exact one G h
      · exact two G h
      · exact three G h
      · exact four G hn h
    by_cases he : ∀ x, ∃ y, G.Adj x y
    · obtain ⟨p,hp,hc⟩ := tight h (by omega) he
      exact cliques h p hp hc
    push Not at he
    obtain ⟨a,ha⟩ := he
    refine isolate a ha h ?_
    intro sub
    exact ih _ ((Fintype.card_subtype_le _).trans hn) sub

open PairedDomination.RelativeThree

/-- In an edge-maximal extension with no dominating pair, adding
a missing edge creates a pair dominating the enlarged graph.
Before that addition exactly one endpoint was missed. -/
theorem normal [Fintype α] (G : SimpleGraph α) (h : Lower G 3) :
    ∃ (F : SimpleGraph α) (a b c : α), G ≤ F ∧ NoPair F ∧
      ∀ x, (x = a ∨ F.Adj x a ∨ x = b ∨ F.Adj x b) ↔ x ≠ c := by
  classical
  have hp : NoPair G := by
    intro u v
    by_contra! he
    have hl : 3 ≤ ({u,v} : Finset α).card := by
      apply h
      intro z
      by_cases hu : z = u
      · exact .inl (by simp [hu])
      by_cases ha : G.Adj z u
      · exact .inr ⟨u,by simp,ha⟩
      by_cases hv : z = v
      · exact .inl (by simp [hv])
      exact .inr ⟨v,by simp,he z hu ha hv⟩
    exact (by have := hl.trans card_le_two; omega)
  let T := {F : SimpleGraph α | G ≤ F ∧ NoPair F}
  obtain ⟨F,⟨hGF,hF⟩,hmax⟩ :=
    (Set.toFinite T).exists_maximal ⟨G,le_rfl,hp⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by
    have := lower_size h
    omega)
  obtain ⟨y,hne,hy,-⟩ := hF x x
  have hm : ¬ NoPair (F ⊔ SimpleGraph.edge y x) := by
    intro hn
    have ht : F ⊔ SimpleGraph.edge y x ∈ T := ⟨hGF.trans le_sup_left,hn⟩
    have he : F ⊔ SimpleGraph.edge y x ≤ F := hmax ht le_sup_left
    exact hy (he ((sup_adj _ _ _ _).mpr (.inr
      ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hne⟩))))
  unfold NoPair at hm
  push Not at hm
  obtain ⟨a,b,hall⟩ := hm
  have whereMiss (z : α) (hza : z ≠ a) (ha : ¬ F.Adj z a)
      (hzb : z ≠ b) (hb : ¬ F.Adj z b) :
      (z = x ∧ (a = y ∨ b = y)) ∨ (z = y ∧ (a = x ∨ b = x)) := by
    specialize hall z
    simp only [sup_adj,edge_adj] at hall
    tauto
  obtain ⟨c,hca,hac,hcb,hbc⟩ := hF a b
  have wc := whereMiss c hca hac hcb hbc
  refine ⟨F,a,b,c,hGF,hF,fun z => ⟨?_,?_⟩⟩
  · intro he he'
    subst z
    tauto
  · intro hz
    by_contra! hmiss
    obtain ⟨hza,ha,hzb,hb⟩ := hmiss
    have wz := whereMiss z hza ha hzb hb
    grind

theorem three [Fintype α] (G : SimpleGraph α) (h : Lower G 3) : Projects G 3 := by
  classical
  obtain ⟨F,a,b,c,hle,hF,hN⟩ := normal G h
  intro β H W hd
  have serve (x : α) : Serves F H W x := by
    intro y
    rcases hd y x with hi|⟨u,hu,ha⟩|hz
    · exact .inl hi
    · exact .inr (.inl ⟨u,hu,hle ha⟩)
    · exact .inr (.inr hz)
  apply partialThree F H W a b c hF hN
  refine ⟨fun x _ _ => serve x,fun u v => ?_⟩
  obtain ⟨x,hx⟩ := hF u v
  exact ⟨x,serve x,hx⟩

theorem four [Fintype α] (G : SimpleGraph α)
    (hs : Fintype.card α ≤ 10) (h : Lower G 4) : Projects G 4 := by
  classical
  intro β H W hd
  exact GraphBits.colors G H hs h W hd

theorem all_colors [Fintype α] {G : SimpleGraph α} {k : ℕ}
    (hn : Fintype.card α ≤ 10) (h : Lower G k) : Projects G k :=
  small_order G k hn h (fun F => three F) (fun F => four F)

theorem distribute {k : ℕ} (hk : 0 < k) (W : Finset α) (C : Finset (Fin k)) (h : C.card ≤ W.card) :
    ∃ f : α → Fin k, ∀ i ∈ C, ∃ x ∈ W, f x = i := by
  classical
  obtain ⟨e⟩ : Nonempty (↥C ↪ ↥W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f (x : α) := if he : ∃ i, (e i).val = x then he.choose.val else (⟨0,hk⟩ : Fin k)
  refine ⟨f, fun i hi => ?_⟩
  let j : ↥C := ⟨i,hi⟩
  refine ⟨(e j).val,(e j).property,?_⟩
  have hex : ∃ k, (e k).val = (e j).val := ⟨j,rfl⟩
  unfold f
  rw [dif_pos hex]
  exact congrArg Subtype.val (e.injective (Subtype.ext hex.choose_spec))
def neighborTarget (H : SimpleGraph β) (T : Set β) :
    Option β → Option β → Prop
  | none, none => False
  | none, some y => y ∉ T
  | some y, none => y ∉ T
  | some y, some z => H.Adj y z

def added (H : SimpleGraph β) (T : Set β) : SimpleGraph (Option β) where
  Adj := neighborTarget H T
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> try exact h
    exact SimpleGraph.Adj.symm (G := H) h⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => exact fun h => h
    | some x => exact H.loopless.irrefl x⟩


/-- Assign a color to each placement so that each of k colors
projects to a cover of the target. Auxiliary columns have no effect on
the target. The second graph, D and T may be infinite. -/
theorem rainbow [Fintype α] {k : ℕ} (G : SimpleGraph α) (H : SimpleGraph β)
    (hk : 0 < k) (hp : Projects G k)
    (D : Set (α × β)) (T : Set β)
    (hd : ∀ x y, y ∈ T → (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) :
    ∃ f : α × β → Fin k, ∀ i y, y ∈ T →
      ∃ p ∈ D, f p = i ∧ (p.2 = y ∨ H.Adj y p.2) := by
  classical
  let W : Option β → Finset α := fun z => match z with
    | none => univ
    | some y => univ.filter fun x => (x,y) ∈ D
  have hm (x : α) (y : β) : x ∈ W (some y) ↔ (x,y) ∈ D := by simp [W]
  have hv (z : Option β) (x : α) : x ∈ W z ∨ (∃ u ∈ W z, G.Adj x u) ∨
      ∃ v, (added H T).Adj z v ∧ x ∈ W v := by
    cases z with
    | none => exact .inl (mem_univ _)
    | some y =>
      by_cases hy : y ∈ T
      · rcases hd x y hy with h|⟨⟨u,v⟩,he,ha⟩
        · exact .inl ((hm _ _).mpr h)
        rcases boxProd_adj.mp ha with ⟨h,h'⟩|⟨h,h'⟩
        · change y = v at h'
          subst v
          exact .inr (.inl ⟨u,(hm _ _).mpr he,h⟩)
        · change x = u at h'
          subst u
          exact .inr (.inr ⟨some v,h,(hm _ _).mpr he⟩)
      · exact .inr (.inr ⟨none,hy,mem_univ _⟩)
  obtain ⟨C,hb,hc⟩ := hp (added H T) W hv
  choose F hF using fun y => distribute hk (W (some y)) (C (some y)) (hb _)
  refine ⟨fun p => F p.2 p.1, fun i y hy => ?_⟩
  rcases hc (some y) i with h|⟨z,ha,h⟩
  · obtain ⟨x,hx,hi⟩ := hF y i h
    exact ⟨(x,y),(hm _ _).mp hx,hi,.inl rfl⟩
  · cases z with
    | none => exact ((show y ∉ T from ha) hy).elim
    | some z =>
      obtain ⟨x,hx,hi⟩ := hF z i h
      exact ⟨(x,z),(hm _ _).mp hx,hi,.inr ha⟩

/-- A lower bound only for covers contained in the projection
of the given placement is sufficient. -/
theorem price [Fintype α] {k : ℕ} (G : SimpleGraph α) (H : SimpleGraph β) (hp : Projects G k)
    (D : Finset (α × β)) (T : Set β)
    (hd : ∀ x y, y ∈ T → (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p)
    (b : ℕ) (hb : ∀ S : Finset β, (∀ z ∈ S, ∃ x, (x,z) ∈ D) →
      (∀ y ∈ T, y ∈ S ∨ ∃ z ∈ S, H.Adj y z) → b ≤ S.card) :
    k * b ≤ D.card := by
  classical
  by_cases hk : 0 < k
  · obtain ⟨f,hf⟩ := rainbow G H hk hp (D : Set (α × β)) T hd
    calc
      _ = ∑ _i : Fin k, b := by simp
      _ ≤ ∑ i : Fin k, (D.filter fun z => f z = i).card := by
        apply sum_le_sum
        intro i _
        refine le_trans (hb ((D.filter (fun z => f z = i)).image Prod.snd) ?_ ?_) card_image_le
        · intro z hz
          obtain ⟨⟨a,u⟩,hu,rfl⟩ := mem_image.mp hz
          exact ⟨a,(mem_filter.mp hu).1⟩
        · intro y hy
          obtain ⟨z,hz,hi,ha⟩ := hf i y hy
          have hm := mem_image_of_mem Prod.snd (mem_filter.mpr ⟨show z ∈ D from hz,hi⟩ :
            z ∈ D.filter (fun z => f z = i))
          rcases ha with rfl|ha
          · exact .inl hm
          · exact .inr ⟨_,hm,ha⟩
      _ = _ := by simpa using sum_fiberwise D f (fun _ => (1 : ℕ))
  · simp [show k = 0 by omega]

/-- The cost counts only covers made of occupied columns. -/
theorem active [Fintype α] [DecidableEq β] {k : ℕ} (G : SimpleGraph α)
    (H : SimpleGraph β) (hp : Projects G k) (D : Finset (α × β)) (b : ℕ)
    (A W : Finset β) (hi : D.image Prod.snd ⊆ A) (ha : A ⊆ W)
    (hs : ∀ S : Finset β, S ⊆ W → S.card < b →
      ∃ x ∈ W, x ∉ S ∧ ∀ y ∈ S, H.Adj x y → x ∉ A ∧ y ∉ A)
    (hd : ∀ x, ∀ y ∈ W, (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) :
    k*b ≤ D.card := by
  apply price G H hp D (W : Set β) hd
  intro S hS hcov
  have sub : S ⊆ A := by
    intro y hy
    obtain ⟨x,hx⟩ := hS y hy
    exact hi (mem_image.mpr ⟨(x,y),hx,rfl⟩)
  by_contra! hlt
  obtain ⟨x,hx,hn,he⟩ := hs S (sub.trans ha) hlt
  obtain ⟨y,hy,hadj⟩ := (hcov _ hx).resolve_left hn
  exact (he _ hy hadj).2 (sub hy)

theorem gamma [Fintype α] (G : SimpleGraph α) (hn : Fintype.card α ≤ 10) :
    Projects G G.dominationNumber := by
  classical
  exact all_colors hn fun S hS => dominationNumber_le_of_isDominating G S hS

end ProjectColors

theorem OMA.solution :
    OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro X Y _ _ _ _ G H D b A W hn _ he ha _ _ hs hd
  exact ProjectColors.active G H (ProjectColors.gamma G hn) D b A W he.subset ha hs hd
