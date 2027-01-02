import OMAReductions.R_VizingConjecture_vizing_conjecture_R2_H2_R1_H2_R1_H1_R1


/- The connected order-ten branch. The small-graph proof is the same as in
the proof file for the other branch, step R2.H2.R2.H2.R1.H1. The added
lemmas in LocalDomination give a packing inequality, rigidity at equality
and a class of connected examples with unbounded order. This step needs
only their simplest case. We make no claim of novelty for them.

Vizing's domination inequality for first factors on at most ten vertices.

The structural argument for order at most twice the domination number
plus one, without isolated vertices, is independent of the enumeration.
It also handles rectangular coverage and partners of arbitrary order.
Only ten vertices with domination number four and no isolated vertices
remain for the certificate. Of 68 surviving matrices only one uses the
relative three-color proof.

The local projections adapt the Sun–Brešar proof in
VizingConjecture.vizing_conjecture.R3.H2.R2.H2.R1.
Han, aiXiv 2611.03001 (a preprint), previously announced the inequality
for domination number four and at most eleven vertices, also by finite
certificates. This file is a separate Lean proof of that known case
through ten vertices. See also Chen, hexagon 2612.05891. For the high
rank case see the alternate argument in R3.H2.R2.H2.R1.H2.R1.H1.

The enumeration and recipes below build on earlier local work on
R3.H2.R2.H2.R1.H1.R1.H1 and R3.H2.R1.H2.R2.H2.R1.H1.
The search here compares the degrees with the first row and keeps both
a lower and an upper estimate during exposure. If an unexposed edge
already creates a dominating triple, every completion must omit it.
Conversely every missing edge must still admit a triple witnessing its
necessity. This filters out nonmaximal graphs before the final rows.
All search bounds and projection rules are verified in the kernel.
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

def init : Tab := ⟨1, fun i j => if i = j then 1 else 0⟩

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


open Classical in
noncomputable def rowSize (R : Rel) (i : V) : ℕ :=
  (univ.filter fun j => R i j).card

structure Legal (N : Nat) (E : Rel) : Prop where
  refl : ∀ i, E i i
  sym : ∀ {i j}, E i j → E j i
  lead : ∀ i, rowSize E i ≤ rowSize E 0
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


/-- The lower and upper completions of a partially exposed matrix.
Entries of the first r rows and columns are known. -/
def lo (r : ℕ) (g : Map) (i j : V) :=
  if i.val < r ∨ j.val < r ∨ i = j then g i j else 0

def badTriple (N : ℕ) (g : Map) :=
  someV fun i => someV fun j => someV fun k =>
    if i < j ∧ j < k ∧ k.val < N then
      every fun x => if x.val < N then g i x ||| g j x ||| g k x else g x x
    else 0

def tooLarge : List Nat → Nat → Nat → Nat
  | _, 0, a => a
  | [], _+1, _ => 0
  | m :: ms, k+1, a =>
    tooLarge ms (k+1) a ||| (m &&& tooLarge ms k a)

def rows : List V := [0,1,2,3,4,5,6,7,8,9]

def heavy (g : Map) (a : Nat) :=
  someV fun i => if i = 0 then 0 else someV fun j =>
    minus (tooLarge (rows.map (g i)) (j.val+1) a) (tooLarge (rows.map (g 0)) (j.val+1) a)

def padded (N r : ℕ) (g : Map) :=
  if N = 10 then 0 else
    someV fun i => someV fun j =>
      if i.val < r ∧ N ≤ j.val ∧ i ≠ j then g i j else 0

def eraseBad (N r : Nat) (a : Tab) : Tab :=
  let g := lo r a.G
  ⟨minus (minus (minus (minus a.live (padded N r a.G)) (badLex a.G r))
    (badTriple N g)) (heavy g a.live), a.G⟩

theorem boundLo {g : Map} {r t : ℕ}
    (hm : ∀ i j : V, i.val < r ∨ j.val < r ∨ i = j → (seen (g i j) t ↔ E i j))
    (i j : V) (h : seen (lo r g i j) t) : E i j := by
  unfold lo at h
  split at h
  · exact (hm i j (by assumption)).mp h
  · exact (seen_zero h).elim

instance (m t : ℕ) : Decidable (seen m t) := inferInstanceAs (Decidable (m.testBit t = true))

def nOn (t : ℕ) (l : List Nat) :=
  l.countP fun m => m.testBit t

theorem seen_size {a t : Nat} (ht : seen a t) (l : List Nat) (k : Nat) :
    seen (tooLarge l (k+1) a) t ↔ k+1 ≤ nOn t l := by
  induction l generalizing k with
  | nil => simp [tooLarge,nOn,seen_zero]
  | cons m ms ih =>
    rw [tooLarge, seen_or, seen_and, ih]
    have eq : nOn t (m :: ms) = nOn t ms + if seen m t then 1 else 0 := by
      simp [nOn,List.countP_cons,seen]
      rfl
    rw [eq]
    cases k with
    | zero => simp only [tooLarge,ht,and_true]; split <;> grind
    | succ k => simp only [ih]; split <;> grind

theorem readSize (g : V → Nat) (t : Nat) :
    nOn t (rows.map g) = (univ.filter fun j => seen (g j) t).card := by
  have hv : rows.toFinset = univ := by decide
  have hn : rows.Nodup := by decide
  unfold nOn
  rw [List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter, hv]
  rfl

theorem light {g : Map} {a r t : ℕ} (hr : 0 < r) (h : Legal N E) (ht : seen a t)
    (hm : ∀ i j : V, i.val < r ∨ j.val < r ∨ i = j → (seen (g i j) t ↔ E i j)) :
    ¬seen (heavy (lo r g) a) t := by
  intro hc
  classical
  obtain ⟨i,hi⟩ := seen_some.mp hc
  split at hi
  · exact seen_zero hi
  obtain ⟨j,hj⟩ := seen_some.mp hi
  rw [seen_minus, seen_size ht,seen_size ht,readSize,readSize] at hj
  apply hj.2
  refine le_trans hj.1 ?_
  apply le_trans _ (le_trans (h.lead i) ?_)
  · exact card_le_card fun k hk => mem_filter.mpr
      ⟨mem_univ _,boundLo hm _ _ (mem_filter.mp hk).2⟩
  · apply card_le_card
    intro k hk
    have hr0 : (0 : V).val < r := hr
    rw [mem_filter,lo,if_pos (Or.inl hr0),hm _ _ (Or.inl hr0)]
    exact mem_filter.mp hk


theorem erase_ok {r : Nat} (hr : 0 < r) (h : Legal N E) (ha : holds a E r) :
    holds (eraseBad N r a) E r := by
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t, seen_minus.mpr ⟨seen_minus.mpr ⟨seen_minus.mpr
    ⟨seen_minus.mpr ⟨ht,?_⟩,?_⟩,?_⟩, light hr h ht hm⟩, hm⟩
  · intro hc
    unfold padded at hc
    split at hc
    · exact seen_zero hc
    simp only [seen_some] at hc
    obtain ⟨i,j,hij⟩ := hc
    split at hij
    · rename_i hh
      exact hh.2.2 (h.pad _ _ hh.2.1 ((hm i j (Or.inl hh.1)).mp hij))
    · exact seen_zero hij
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
    simp only [badTriple,seen_some] at hc
    obtain ⟨i,j,k,hc⟩ := hc
    split at hc
    · obtain ⟨x,hx,hi,hj,hk⟩ := h.triple i j k
      have hz := seen_every.mp hc x
      rw [if_pos hx,seen_or,seen_or] at hz
      exact hz.elim (fun b => b.elim (fun hi' => hi (boundLo hm _ _ hi'))
        (fun hj' => hj (boundLo hm _ _ hj'))) (fun hk' => hk (boundLo hm _ _ hk'))
    · exact seen_zero hc


/-- An absent edge of a maximal graph would create a dominating triple.
All but one position must still be coverable in the upper completion.
The lower completion must leave that very position uncovered. -/
def near (N : Nat) (g l : Map) (x i : V) :=
  someV fun u => someV fun v =>
    if u < v ∧ u ≠ i ∧ v ≠ i ∧ u ≠ x ∧ v ≠ x then
      minus (every fun y => if y = x ∨ N ≤ y.val then g x x else g i y ||| (g u y ||| g v y))
        (l u x ||| l v x)
    else 0

def forced (N : Nat) (g l : Map) (i j : V) :=
  if i.val < N ∧ j.val < N then g i j ||| near N g l i j ||| near N g l j i else g i i

/-- If adding ij would already give a dominating triple using the
currently known edges, ij must be absent in every possible completion. -/
def ceiling (N r : ℕ) (g : Map) (i j : V) :=
  if i.val < r ∨ j.val < r ∨ i = j then g i j else if N ≤ i.val ∨ N ≤ j.val then 0 else
    let l := lo r g
    minus (g i i) (near N l l i j ||| near N l l j i)

theorem upper_ok (h : Legal N E) {g : Map} {r t : ℕ}
    (hm : ∀ i j : V, i.val < r ∨ j.val < r ∨ i = j → (seen (g i j) t ↔ E i j))
    (i j : V) (he : E i j) : seen (ceiling N r g i j) t := by
  have forbid (x y : V) (hxy : E y x) :
      ¬seen (near N (lo r g) (lo r g) x y) t := by
    intro hn
    obtain ⟨u,hv⟩ := seen_some.mp hn
    obtain ⟨v,hv⟩ := seen_some.mp hv
    split at hv
    · obtain ⟨z,hz,hy,hu,hw⟩ := h.triple y u v
      have hzx : z ≠ x := fun e => hy (e.symm ▸ hxy)
      have hs := seen_every.mp (seen_minus.mp hv).1 z
      rw [if_neg (not_or.mpr ⟨hzx,not_le.mpr hz⟩),seen_or,seen_or] at hs
      exact hs.elim (fun e => hy (boundLo hm _ _ e)) (fun a =>
        a.elim (fun e => hu (boundLo hm _ _ e)) (fun e => hw (boundLo hm _ _ e)))
    · exact seen_zero hv
  unfold ceiling
  split
  · exact (hm i j (by assumption)).mpr he
  · rename_i heq
    split
    · rename_i hout
      rcases hout with hi|hj
      · exact (heq (.inr (.inr (h.pad j i hi (h.sym he)).symm))).elim
      · exact (heq (.inr (.inr (h.pad i j hj he)))).elim
    · exact seen_minus.mpr ⟨(hm i i (by simp)).mpr (h.refl i), fun hn =>
        (seen_or.mp hn).elim (forbid i j (h.sym he)) (forbid j i he)⟩

def possible (N r : Nat) (a : Tab) : Tab :=
  let g := ceiling N r a.G
  let l := lo r a.G
  let F := forced N g l
  ⟨a.live &&& every (fun i => every fun j => if i < j ∧ i.val < r then F i j else a.live), a.G⟩

theorem near_ok (h : Legal N E) {g l : Map} {t : Nat}
    (hh : ∀ i j, E i j → seen (g i j) t) (hlow : ∀ i j, seen (l i j) t → E i j)
    (i x u v : V) (huv : u ≤ v) (hc : ∀ y : V, y.val < N → y ≠ x → E i y ∨ E u y ∨ E v y) :
    seen (near N g l x i) t := by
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
  unfold near
  refine seen_some.mpr ⟨u, seen_some.mpr ⟨v,?_⟩⟩
  rw [if_pos ⟨lt_of_le_of_ne huv ne,h1,h2,hu,hv⟩]
  refine seen_minus.mpr ⟨?_,fun hn => (seen_or.mp hn).elim
    (fun hu => miss.2.1 (hlow u x hu)) (fun hv => miss.2.2 (hlow v x hv))⟩
  refine seen_every.mpr fun y => ?_
  split
  · exact (hh x x) (h.refl x)
  · rw [seen_or,seen_or]
    exact (hc y (by grind) (by grind)).imp (hh i y) (fun b => b.imp (hh u y) (hh v y))

theorem forced_ok (h : Legal N E) {g l : Map} {t : Nat}
    (hh : ∀ i j, E i j → seen (g i j) t) (hlow : ∀ i j, seen (l i j) t → E i j) (i j : V) :
    seen (forced N g l i j) t := by
  have aux (x y) (he : ∃ u v, ∀ z : V, z.val < N → z ≠ x → E y z ∨ E u z ∨ E v z) :
      seen (near N g l x y) t := by
    obtain ⟨u,v,hc⟩ := he
    rcases le_total u v with hl | hl
    · exact near_ok h hh hlow y x u v hl hc
    · exact near_ok h hh hlow y x v u hl (fun z zn hz => by have := hc z zn hz; tauto)
  unfold forced
  split
  case isFalse => exact (hh i i) (h.refl i)
  rename_i hijN
  rw [seen_or, seen_or]
  by_cases hij : E i j
  · exact .inl (.inl ((hh i j) hij))
  rcases h.sat i j hijN.1 hijN.2 hij with h1 | h1
  · exact .inr (aux j i h1)
  · exact .inl (.inr (aux i j h1))

theorem possible_ok {r : Nat} (h : Legal N E) (ha : holds a E r) :
    holds (possible N r a) E r := by
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t,seen_and.mpr ⟨ht,seen_every.mpr fun i => seen_every.mpr fun j => ?_⟩,hm⟩
  split
  · exact forced_ok h (upper_ok h hm) (boundLo hm) i j
  · exact ht


def build (N : Nat) (i : V) (w k : Nat) (b : Tab) : Tab :=
  let r := if i = 8 then 10 else i.val+1
  let a := pack k (eraseBad N r (extend i 10 w b))
  if (N ≥ 9 ∧ 5 ≤ r) ∨ r = 10 then pack (k-1) (possible N r a) else a

theorem build_ok (h : Legal N E) (i : V) (w k : Nat) (ha : holds a E i.val) :
    holds (build N i w k a) E (if i = 8 then 10 else i.val + 1) := by
  let r := if i = 8 then 10 else i.val+1
  have h0 : holds (eraseBad N r (extend i 10 w a)) E r := by
    apply erase_ok (by unfold r; split <;> omega) h
    apply extend_ok h i 10 w le_rfl
    obtain ⟨t,ht,hm⟩ := ha
    exact ⟨t,ht,fun x y hxy => hm x y (by unfold exposed at hxy; grind)⟩
  let d := pack k (eraseBad N r (extend i 10 w a))
  have hd : holds d E r := pack_ok h0 k
  change holds (if (N ≥ 9 ∧ 5 ≤ r) ∨ r = 10 then pack (k-1) (possible N r d) else d) E r
  split
  · exact pack_ok (possible_ok h hd) _
  · exact hd

def prefixWidths (n : Nat) : Nat × Nat × Nat × Nat :=
  if n = 10 then (7, 44, 287, 1972)
  else if n = 9 then (6, 29, 124, 534)
  else (5, 18, 51, 131)

def earlyRows (n : Nat) :=
  let b := build n
  let u := prefixWidths n
  b 3 u.2.2.1 15 (b 2 u.2.1 13 (b 1 u.1 11 (b 0 1 9 init)))

theorem prefix_ok (h : Legal N E) : holds (earlyRows N) E 4 := by
  have h0 : holds init E 0 := by
    refine ⟨0,by decide,fun i j hij => ?_⟩
    have he : i = j := by grind
    subst j
    simp [init,h.refl,seen]
  let u := prefixWidths N
  exact build_ok h 3 u.2.2.1 15 (build_ok h 2 u.2.1 13
    (build_ok h 1 u.1 11 (build_ok h 0 1 9 h0)))


theorem seen_mask {n t : Nat} : seen (mask n) t ↔ t < n := by
  simp [mask, seen, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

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



/-- Split the live positions after row four to limit the size of the bit vectors. -/
def crop (a : Tab) (s n : Nat) : Tab :=
  ⟨(a.live >>> s) &&& mask n, fun i j => (a.G i j >>> s) &&& mask n⟩

theorem crop_ok {s n t : Nat} (hb : s ≤ t ∧ t < s+n)
    (ht : seen a.live t)
    (hm : ∀ i j, i.val < 4 ∨ j.val < 4 ∨ i = j → (seen (a.G i j) t ↔ E i j)) :
    holds (crop a s n) E 4 := by
  have h1 := hb.1
  have hl : t - s < n := by omega
  refine ⟨t-s,seen_and.mpr ⟨seen_right.mpr (by rwa [Nat.add_sub_of_le h1]),
    seen_mask.mpr hl⟩, fun i j hij => ?_⟩
  simp only [crop, seen_and, seen_mask, seen_right, Nat.add_sub_of_le h1, hl, and_true]
  exact hm i j hij

def sliceEnd (s n w5 w6 w7 w8 k : ℕ) : Tab :=
  let b := build 10
  let a := b 4 n (k-1) (crop (earlyRows 10) s n)
  b 8 w8 (k-3) (b 7 w7 (k-1) (b 6 w6 k (b 5 w5 k a)))

theorem sliceEnd_ok (h : Legal 10 E) {s n t : ℕ} (hb : s ≤ t ∧ t < s+n)
    (ht : seen (earlyRows 10).live t)
    (hm : ∀ i j, i.val < 4 ∨ j.val < 4 ∨ i = j →
      (seen ((earlyRows 10).G i j) t ↔ E i j))
    (w5 w6 w7 w8 k : ℕ) :
    holds (sliceEnd s n w5 w6 w7 w8 k) E 10 :=
  build_ok h 8 w8 (k-3) (build_ok h 7 w7 (k-1) (build_ok h 6 w6 k
    (build_ok h 5 w5 k (build_ok h 4 n (k-1) (crop_ok hb ht hm)))))

/-- The isolate case is discharged by its own projection, and every
graph of order at most nine is handled by the structural theorem. -/
def Populated (E : Rel) := ∀ i, ∃ j, i ≠ j ∧ E i j
def populated (a : Tab) : Tab :=
  ⟨a.live &&& every (fun i => someV fun j => if i = j then 0 else a.G i j),a.G⟩

theorem populated_ok (hp : Populated E) (ha : holds a E 10) :
    holds (populated a) E 10 := by
  obtain ⟨t,ht,hm⟩ := ha
  refine ⟨t,seen_and.mpr ⟨ht,seen_every.mpr fun i => ?_⟩,hm⟩
  obtain ⟨j,hij,he⟩ := hp i
  exact seen_some.mpr ⟨j,by rw [if_neg hij]; exact (hm i j (.inl i.isLt)).mpr he⟩

variable {β : Type}

def Services (N : Nat) (E : Rel) (H : SimpleGraph β) (D : β → Finset V) : Prop :=
  ∀ y (x : V), x.val < N → (∃ i ∈ D y, E i x) ∨ ∃ z, H.Adj y z ∧ x ∈ D z

def Good (N : Nat) (E : Rel) : Prop :=
  ∀ {β : Type} (H : SimpleGraph β) (D : β → Finset V),
    Services N E H D → ∃ C : β → Finset (Fin 4), (∀ y, (C y).card ≤ (D y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z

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
  (10,832210804074280734752737803327)]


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

  rcases hq with rfl
  · exact useLeaf 10 832210804074280734752737803327 832282130697931018002079628607 760 8 2 5 7 3 (by decide +kernel)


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
theorem pick_max {X Y : Type} [Finite X] [LinearOrder Y]
    (p : X → Prop) (f : X → Y) (hp : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := hp
  obtain ⟨z,hz,hm⟩ := exists_max_image (univ.filter p) f
    ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨z,(mem_filter.mp hz).2,fun y hy => hm _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

omit [Fintype α] [DecidableEq α] in
theorem swap_count (R : Rel) (i j k : V) :
    rowSize (fun x y => R (Equiv.swap i j x) (Equiv.swap i j y)) k =
      rowSize R (Equiv.swap i j k) := by
  classical
  unfold rowSize
  apply card_bij' (fun x _ => Equiv.swap i j x) (fun x _ => Equiv.swap i j x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x hx
    simp only [mem_filter,mem_univ,Equiv.swap_apply_self,true_and] at hx ⊢
    exact hx
  · exact fun x _ => Equiv.swap_apply_self i j x
  · exact fun x _ => Equiv.swap_apply_self i j x

/- Lexicographic maximality forces a largest closed neighborhood first.
Keep the first degree fixed after relabeling and maximize again to put
all its entries of value one before the entries of value zero. -/
omit [Fintype α] [DecidableEq α] in
theorem largest (hc : Candidate G N E) (hb : Best G N E) (i : V) :
    rowSize E i ≤ rowSize E 0 := by
  classical
  by_cases hi : i.val < N
  · let P (F : Rel) := Candidate G N F ∧ rowSize F 0 = rowSize E i
    have hP : ∃ F, P F := by
      refine ⟨_,swap_candidate hc 0 i (by omega) hi,?_⟩
      rw [swap_count, Equiv.swap_apply_left]
    obtain ⟨F,⟨hF,hd⟩,hm⟩ := pick_max P key hP
    rw [← hd]
    apply card_le_card
    intro j hj
    obtain ⟨_,hf⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra he
    obtain ⟨x,y,hxy,hny,hprev⟩ := first_difference (hb F hF) 0 j hf he
    have hx : x = 0 := by
      by_contra hn
      exact he ((hprev 0 j (.inl (bot_lt_iff_ne_bot.mpr hn))).mp hf)
    subst x
    have hy : y ≠ 0 := fun hy => hny (hy.symm ▸ hF.refl _)
    have hj0 : j ≠ 0 := fun hj => he (hj.symm ▸ hc.refl _)
    have hyj : y < j := by
      rcases lt_trichotomy y j with hyj|hyj|hyj
      · exact hyj
      · exact (hny (hyj.symm ▸ hf)).elim
      · exact (he ((hprev 0 j (.inr ⟨rfl,hyj⟩)).mp hf)).elim
    have hjN : j.val < N := by
      by_contra! hn
      exact hj0 (hF.pad _ _ hn hf).symm
    let s := Equiv.swap y j
    have s0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne hy.symm hj0.symm
    have sy : s y = j := Equiv.swap_apply_left y j
    have hP' : P (fun a b => F (s a) (s b)) := by
      refine ⟨swap_candidate hF y j (lt_trans hyj hjN) hjN,?_⟩
      rw [swap_count,show Equiv.swap y j 0 = 0 from s0,hd]
    have hy' : F (s 0) (s y) := by rwa [s0,sy]
    obtain ⟨u,v,huv,hnv,prev⟩ := first_difference (hm _ hP') 0 y hy' hny
    have hu : u = 0 := by
      by_contra hn
      exact hny ((prev 0 y (.inl (bot_lt_iff_ne_bot.mpr hn))).mp hy')
    subst u
    have hv : v < y := by
      rcases lt_trichotomy v y with h|h|h
      · exact h
      · exact (hny (h ▸ huv)).elim
      · exact (hny ((prev 0 y (.inr ⟨rfl,h⟩)).mp hy')).elim
    have sv : s v = v := Equiv.swap_apply_of_ne_of_ne hv.ne (hv.trans hyj).ne
    exact hnv (show F (s 0) (s v) by rwa [s0,sv])
  · have hs : (univ.filter fun x => E i x) = {i} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun he => hc.pad _ _ (by omega) (hc.sym he),fun ex => ex ▸ hc.refl i⟩
    unfold rowSize
    rw [hs,card_singleton]
    exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,hc.refl _⟩⟩

omit [Fintype α] [DecidableEq α] in
theorem legal_best (hc : Candidate G N E) (hb : Best G N E) : Legal N E := by
  refine ⟨hc.refl,@hc.sym,largest hc hb, swap_order hc hb,hc.pad,hc.miss,?_⟩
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

def l10 : List Nat := [
  1110200933134693027822817016863,
  1110200933134697527024414653471,
  1130027326025693630987930471455,
  1050759798049255820739170307103,
  1129988602178244587692376493087,
  1050866561421020432950130412575,
  654184111897967331315484232735,
  1011252441647807214188193942559,
  1130017649896769949747484068895,
  654145459180875205730504838175,
  852022739567140843079857114143,
  772919630740902105481699433503,
  654067828456589786396115377183,
  1110200933134699776625205099551,
  1110200933134699789832237923359,
  1110278530631845980152817302559,
  1110181571003652468373982329887,
  1110200947315620772658203900959,
  951666608368664162793686088735,
  654184107173295005299253546015,
  891636783485324818114988313631,
  1050750121918026296489443167263,
  951666655719019822871181630495,
  971483348855453952019426024479,
  673923419320057289936538188863,
  991299994685846134465991097407,
  673773285980878635650994224191,
  1001208350647977225969418189887,
  723314981527041527683996548159,
  644120706419366242022467927103,
  961574945503586101035120294975,
  693715941016740117559886683199,
  832210804074280734752737803327,
  644159389666180165594923613247,
  762885576854329803139972283455,
  644217720041540717372075359295,
  822307302612066155488661945407,
  644237043951497465991221427263,
  713421142081360589362675334271,
  752996537712553320402008423551,
  713401818143863873833119284351,
  713401813419189300552275197055,
  673768369837147636471528815743,
  752986856826605707562679663743,
  673768374554902433322813750399,
  653951728779880908699355708543,
  673778036516726384754359925887,
  693565734332178916560927325311,
  752986859185480851989451652223,
  713401811060314160399222193279,
  752991709055858899848405335167,
  752991690166392827636639480959,
  673768447901449189356526042239,
  673768376913779831748422728831,
  653951731138758307124964686975,
  673778038875603783179968904319,
  693565736691056314986536303743,
  653951731143365489543798258815,
  653951655474893356781255457919,
  653951693217003789185035992191,
  644043408196366086224062119039,
  644043351417341976094706957439,
  653956562119665779172491590783,
  663889096653907794309634260095,
  663850411027391904613164842111,
  673782869856515758827156733055,
  693570567671968290633724132479,
  703464416579694416074397383807]

def pay10 : List Rules := [
  (687530352663,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (687530356755,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (841956266018,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (841956266018,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (841956266018,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567346794530,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567346794530,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567346794530,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212707874,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212707874,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212707874,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (138649284399962591338726301703,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,512,513,514,515]),
  (122781528555177979805703,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
  (687530358801,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (687530354709,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (962144026635,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (687513604107,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (824839290891,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (230215366040719846281264,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,128,129,136,137]),
  (567212642402,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212642402,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212642402,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (33810183913473,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
  (824835086361,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (214989168189444,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
  (824772247563,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (84147284606978,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]),
  (584400908354,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (618777415699,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558681456659,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (824780619795,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567338407977,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (0,[]),
  (558618542160,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558618542160,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558618542160,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558618542160,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558647885894,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (618794192907,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (653120376843,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (618777423891,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (618777419799,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584400904263,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584392511571,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584400908355,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212703783,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584409288771,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (601572380739,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584392513617,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (618777432075,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (110693995582373101569,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,34,40,42,64,66,68,70]),
  (584396703825,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584400961551,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584400910401,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212703783,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584409290817,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (601572382785,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212707875,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212644449,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567212673093,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558618544209,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558618544209,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (567216898083,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (558647934999,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (575798444067,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (584413481025,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (601576572993,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]),
  (610158118977,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 7000 in
theorem covered (h : Legal 10 E) (hp : Populated E)
    (hex : Exceptional) : Good 10 E := by
  have width_ok10 : (earlyRows 10).live = mask 1972 := by decide +kernel
  have cs0 : listed (populated (sliceEnd 0 553 2297 2078 281 38 16)) l10 := by unfold listed; decide +kernel
  have cs1 : listed (populated (sliceEnd 553 410 2370 2195 611 64 16)) l10 := by unfold listed; decide +kernel
  have cs2 : listed (populated (sliceEnd 963 388 2143 2650 698 37 16)) l10 := by unfold listed; decide +kernel
  have cs3 : listed (populated (sliceEnd 1351 621 1906 2348 633 115 16)) l10 := by unfold listed; decide +kernel
  have p10 : paid 10 l10 pay10 = true := by decide +kernel
  intro β H D hd
  obtain ⟨t,ht,hm⟩ := prefix_ok h
  have hu : t < 1972 := seen_mask.mp (by rwa [← width_ok10])
  by_cases ht0 : t < 553
  · obtain ⟨c,hc,e⟩ := listed_ok (populated_ok hp (sliceEnd_ok h (s := 0) (n := 553)
      ⟨by omega,ht0⟩ ht hm 2297 2078 281 38 16)) cs0
    rw [e] at hd
    exact paid_ok hex p10 c hc H D hd
  by_cases ht1 : t < 963
  · obtain ⟨c,hc,e⟩ := listed_ok (populated_ok hp (sliceEnd_ok h (s := 553) (n := 410)
      ⟨by omega,ht1⟩ ht hm 2370 2195 611 64 16)) cs1
    rw [e] at hd
    exact paid_ok hex p10 c hc H D hd
  by_cases ht2 : t < 1351
  · obtain ⟨c,hc,e⟩ := listed_ok (populated_ok hp (sliceEnd_ok h (s := 963) (n := 388)
      ⟨by omega,ht2⟩ ht hm 2143 2650 698 37 16)) cs2
    rw [e] at hd
    exact paid_ok hex p10 c hc H D hd
  have ht3 : t < 1972 := hu
  · obtain ⟨c,hc,e⟩ := listed_ok (populated_ok hp (sliceEnd_ok h (s := 1351) (n := 621)
      ⟨by omega,ht3⟩ ht hm 1906 2348 633 115 16)) cs3
    rw [e] at hd
    exact paid_ok hex p10 c hc H D hd

/-- Each column receives at most as many colors as there are occupied
rows in it. Every closed neighborhood of columns sees all four colors. -/
theorem colors (G : SimpleGraph α) (H : SimpleGraph β)
    (hs : Fintype.card α = 10) (hG : NeedsFour G) (hne : ∀ x, ∃ y, G.Adj x y)
    (W : β → Finset α)
    (hd : ∀ y x, x ∈ W y ∨ (∃ u ∈ W y, G.Adj x u) ∨ ∃ z, H.Adj y z ∧ x ∈ W z) :
    ∃ C : β → Finset Color, (∀ y, (C y).card ≤ (W y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
  obtain ⟨E,e,h,hsub⟩ := normal_form G hG hs.le
  have hp : Populated E := by
    intro i
    obtain ⟨x,rfl⟩ := hsub.fill i (by rw [hs]; exact i.isLt)
    obtain ⟨y,hy⟩ := hne x
    exact ⟨e y,fun he => hy.ne (hsub.inj he),hsub.edges x y hy⟩
  exact transfer G H e hsub h (by rw [hs] at h ⊢; exact covered h hp allExceptional) W hd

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


/-- Only the rows in T must be covered. Any row can carry a token. -/
def Needs (G : SimpleGraph α) (T : Set α) (k : ℕ) : Prop :=
  ∀ S : Finset α, (∀ x ∈ T, x ∈ S ∨ ∃ u ∈ S, G.Adj x u) → k ≤ S.card

def Gives (G : SimpleGraph α) (T : Set α) (k : ℕ) : Prop :=
  ∀ {β : Type} (H : SimpleGraph β) (W : β → Finset α),
    (∀ y, ∀ x ∈ T, x ∈ W y ∨ (∃ u ∈ W y, G.Adj x u) ∨ ∃ z, H.Adj y z ∧ x ∈ W z) →
    ∃ C : β → Finset (Fin k), (∀ y, (C y).card ≤ (W y).card) ∧
      ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z

section Relative
variable {G : SimpleGraph α} {T : Set α} {k : ℕ}

/-- A set of rows containing the targets is partitioned into cliques.
An occupied row outside this set can still help pay for a missing color. -/
theorem subset_cliques (h : Needs G T k) {U : Set α} (htu : T ⊆ U)
    (p : ↥U → Fin k) (hp : Function.Surjective p)
    (hc : ∀ x y, p x = p y → x = y ∨ G.Adj x.val y.val) : Gives G T k := by
  classical
  intro β H W hw
  choose g hg using hp
  let D y := (W y).subtype (· ∈ U)
  let A y := (D y).image p
  let C y := univ.filter fun i => i ∈ A y ∨ ¬ ∃ z, H.Adj y z ∧ i ∈ A z
  have inside {y i} (hi : i ∈ A y) : i ∈ C y :=
    mem_filter.mpr ⟨mem_univ _, .inl hi⟩
  have miss {y i} (hi : i ∉ C y) : ∃ z, H.Adj y z ∧ i ∈ A z :=
    Classical.byContradiction fun hn => hi (mem_filter.mpr ⟨mem_univ _,.inr hn⟩)
  refine ⟨C,fun y => ?_,fun y i => ?_⟩
  · let S := W y ∪ (C y)ᶜ.image (fun i => (g i).val)
    have hl : k ≤ S.card := by
      apply h
      intro x hx
      let v : ↥U := ⟨x,htu hx⟩
      have useRow (u : ↥U) (hu : u.val ∈ S) (he : p v = p u) :
          x ∈ S ∨ ∃ a ∈ S, G.Adj x a := by
        rcases hc v u he with hev|ha
        · exact .inl (show v.val ∈ S by rwa [hev])
        · exact .inr ⟨u.val,hu,ha⟩
      by_cases hi : p v ∈ C y
      · rcases hw y x hx with hm|⟨u,hu,ha⟩|⟨z,hz,hm⟩
        · exact .inl (mem_union_left _ hm)
        · exact .inr ⟨u,mem_union_left _ hu,ha⟩
        · have hne : v ∈ D z := mem_subtype.mpr hm
          have ho := (mem_filter.mp hi).2.resolve_right
            (fun h => h ⟨z,hz,mem_image_of_mem p hne⟩)
          obtain ⟨u,hu,he⟩ := mem_image.mp ho
          exact useRow u (mem_union_left _ (mem_subtype.mp hu)) he.symm
      · exact useRow (g (p v)) (mem_union_right _
          (mem_image_of_mem (fun i => (g i).val) (mem_compl.mpr hi))) (hg _).symm
    have hu : S.card ≤ (W y).card + (C y)ᶜ.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have he : (C y)ᶜ.card + (C y).card = k := by simp [card_compl_add_card]
    omega
  · by_cases hi : i ∈ C y
    · exact .inl hi
    obtain ⟨z,hz,hi⟩ := miss hi
    exact .inr ⟨z,hz,inside hi⟩

/-- An omitted target may still help to cover other rows. -/
def Spare (G : SimpleGraph α) (T : Set α) (k : ℕ) (v : α) :=
  Needs G {x | x ∈ T ∧ x ≠ v} k

def LeafAt (G : SimpleGraph α) (a x : α) :=
  G.Adj x a ∧ ∀ y, G.Adj x y → y = a

/-- Delete one row from the target conditions. If no remaining
target becomes isolated, Hall's theorem applies to the remaining
nonisolated rows. The token budget still includes the deleted row. -/
theorem no_private_leaf [Fintype α] (hn : Fintype.card α ≤ 2*k+1)
    (hne : ∀ x ∈ T, ∃ y, G.Adj x y)
    {v : α} (hv : Spare G T k v)
    (hnl : ¬ ∃ x ∈ T, LeafAt G v x) : Gives G T k := by
  classical
  let U : Set α := {x | x ≠ v ∧ ∃ y, y ≠ v ∧ G.Adj x y}
  have htu : {x | x ∈ T ∧ x ≠ v} ⊆ U := by
    intro x hx
    obtain ⟨ht,hx⟩ := hx
    refine ⟨hx,?_⟩
    by_contra! he
    obtain ⟨y,hy⟩ := hne x ht
    have hall (z : α) (hz : G.Adj x z) : z = v :=
      Classical.byContradiction fun h => he z h hz
    exact hnl ⟨x,ht,hall _ hy ▸ hy,hall⟩
  have hlu : Lower (G.induce U) k := by
    intro S hs
    refine (hv (S.image Subtype.val) ?_).trans card_image_le
    intro x hx
    rcases hs ⟨x,htu hx⟩ with hm|⟨u,hu,ha⟩
    · exact .inl (mem_image_of_mem Subtype.val hm)
    · exact .inr ⟨u.val,mem_image_of_mem Subtype.val hu,induce_adj.mp ha⟩
  have hu : Fintype.card ↥U ≤ 2*k := by
    have hv' : v ∉ U := fun h => h.1 rfl
    have hlt : Fintype.card ↥U < Fintype.card α := Fintype.card_subtype_lt hv'
    omega
  have hnu (x : ↥U) : ∃ y, (G.induce U).Adj x y := by
    obtain ⟨h, y,hy,ha⟩ := x.property
    exact ⟨⟨y,hy,x.val,h,ha.symm⟩,induce_adj.mpr ha⟩
  obtain ⟨p,hp,hc⟩ := tight hlu hu hnu
  intro β H W hw
  exact subset_cliques hv htu p hp (fun x y e =>
    (hc x y e).imp_right induce_adj.mp) H W (fun y x hx => hw y x hx.1)

/-- If a leaf x is a target, its support a can replace x. In particular
none of the other neighbors of a is essential as a target. -/
theorem other_spare (h : Needs G T k) {a x : α} (hx : x ∈ T) (hl : LeafAt G a x)
    {w : α} (ha : G.Adj a w) (hw : w ≠ x) : Spare G T k w := by
  classical
  intro S hs
  by_cases hm : a ∈ S
  · apply h
    intro z hz
    by_cases he : z = w
    · exact .inr ⟨a,hm,he ▸ ha.symm⟩
    · exact hs z ⟨hz,he⟩
  have hxs : x ∈ S := by
    rcases hs x ⟨hx,hw.symm⟩ with he|⟨u,hu,hx⟩
    · exact he
    · exact (hm (hl.2 u hx ▸ hu)).elim
  have hk : k ≤ (insert a (S.erase x)).card := by
    apply h
    intro z hz
    by_cases he : z = w
    · subst z
      exact .inr ⟨a,mem_insert_self _ _,ha.symm⟩
    by_cases he' : z = x
    · subst z
      exact .inr ⟨a,mem_insert_self _ _,hl.1⟩
    rcases hs z ⟨hz,he⟩ with hm|⟨u,hu,hzu⟩
    · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨he',hm⟩))
    · by_cases he'' : u = x
      · subst u
        exact .inl (mem_insert.mpr (.inl (hl.2 _ hzu.symm)))
      · exact .inr ⟨u,mem_insert_of_mem (mem_erase.mpr ⟨he'',hu⟩),hzu⟩
  exact hk.trans ((card_insert_le _ _).trans (card_erase_add_one hxs).le)

/-- Distinct support vertices with private leaves give independent colors. -/
theorem leaf_colors (a x : Fin k → α) (ha : Function.Injective a)
    (hdis : ∀ i j, a i ≠ x j) (ht : ∀ i, x i ∈ T) (hl : ∀ i, LeafAt G (a i) (x i)) :
    Gives G T k := by
  classical
  intro β H W hw
  let C y := univ.filter fun i => a i ∈ W y ∨ x i ∈ W y
  have mem (y i) : i ∈ C y ↔ a i ∈ W y ∨ x i ∈ W y := by simp [C]
  refine ⟨C,fun y => ?_,fun y i => ?_⟩
  · let r i := if a i ∈ W y then a i else x i
    have hinj : Function.Injective x := by
      intro i j h
      apply ha
      exact (hl j).2 _ (h ▸ (hl i).1)
    apply card_le_card_of_injOn r
    · intro i hi
      obtain hi|hi := (mem y i).mp hi
      · simp [r,hi]
      · unfold r
        split <;> assumption
    · intro i _ j _ he
      unfold r at he
      split_ifs at he
      · exact ha he
      · exact (hdis _ _ he).elim
      · exact (hdis _ _ he.symm).elim
      · exact hinj he
  · rcases hw y (x i) (ht i) with hm|⟨u,hu,hadj⟩|⟨z,hz,hm⟩
    · exact .inl ((mem _ _).mpr (.inr hm))
    · exact .inl ((mem _ _).mpr (.inl ((hl i).2 _ hadj ▸ hu)))
    · exact .inr ⟨z,hz,(mem _ _).mpr (.inr hm)⟩

/-- It suffices that each component touching T contain some row
that can be omitted from the target conditions. -/
theorem near_half_on [Fintype α] (h : Needs G T k) (hn : Fintype.card α ≤ 2*k+1)
    (hne : ∀ x ∈ T, ∃ y, G.Adj x y)
    (reach : ∀ x ∈ T, ∃ a, Spare G T k a ∧ G.Reachable x a) :
    Gives G T k := by
  classical
  by_cases he : ∃ a, Spare G T k a ∧ ¬ ∃ x ∈ T, LeafAt G a x
  · obtain ⟨a,ha,hl⟩ := he
    exact no_private_leaf hn hne ha hl
  push Not at he
  let R := Spare G T k
  let P (x : α) := R x ∨ ∃ a, R a ∧ LeafAt G a x
  have step (x y : α) (ha : G.Adj x y) (hy : P y) : P x := by
    rcases hy with hy|⟨v,hv,hl⟩
    · obtain ⟨z,hz,hl⟩ := he y hy
      by_cases hx : x = z
      · subst x
        exact .inr ⟨y,hy,hl⟩
      exact .inl (other_spare h hz hl ha.symm hx)
    · exact .inl (show R x by rwa [hl.2 x ha.symm])
  have walk {x v : α} (hv : R v) (w : G.Walk x v) : P x := by
    induction w with
    | nil => exact .inl hv
    | cons hadj _ ih => exact step _ _ hadj (ih hv)
  let A := univ.filter R
  let F := A.powerset.filter fun B => ∀ x ∈ T, x ∈ B ∨ ∃ u ∈ B, G.Adj x u
  have hA : A ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    intro x hx
    obtain ⟨v,hv,⟨w⟩⟩ := reach x hx
    rcases walk hv w with hR|⟨a,ha,hl⟩
    · exact .inl (mem_filter.mpr ⟨mem_univ _,hR⟩)
    · exact .inr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,hl.1⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image F card ⟨A,hA⟩
  obtain ⟨hsub,hdom⟩ := mem_filter.mp hB
  have sub : B ⊆ A := mem_powerset.mp hsub
  have hsz : Fintype.card (Fin k) ≤ Fintype.card ↥B := by
    simpa using h B hdom
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hsz
  let a i := (f i).val
  have ha (i) : a i ∈ B := (f i).property
  choose x ht hl using fun i => he (a i) (mem_filter.mp (sub (ha i))).2
  apply leaf_colors a x (fun _ _ e => f.injective (Subtype.ext e)) _ ht hl
  intro i j hij
  have hj : x j ∈ B := hij ▸ ha i
  have hne : a j ≠ x j := (hl j).1.ne.symm
  have hm : B.erase (x j) ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),?_⟩
    intro u hu
    have hmem := mem_erase.mpr ⟨hne,ha j⟩
    by_cases hu' : u = x j
    · subst u
      exact .inr ⟨a j,hmem,(hl j).1⟩
    rcases hdom u hu with h|⟨w,hw,huw⟩
    · exact .inl (mem_erase.mpr ⟨hu',h⟩)
    by_cases he : w = x j
    · subst w
      exact .inl (show u ∈ B.erase (x j) by rwa [(hl j).2 _ huw.symm])
    exact .inr ⟨w,mem_erase.mpr ⟨he,hw⟩,huw⟩
  exact (card_erase_lt_of_mem hj).not_ge (hmin _ hm)

variable {m : ℕ}

def Full (G : SimpleGraph α) (S : Finset α) :=
  ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y

/-- A maximal independent set extending a prescribed independent seed. -/
theorem extend_set [Fintype α] (A : Finset α)
    (hiA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    ∃ I : Finset α, A ⊆ I ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ Full G I := by
  classical
  let F := (univ : Finset (Finset α)).filter fun S =>
    A ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
  obtain ⟨S,hs,hmax⟩ := exists_max_image F Finset.card
    ⟨A,mem_filter.mpr ⟨mem_univ _,Subset.refl _,hiA⟩⟩
  obtain ⟨ha,hi⟩ := (mem_filter.mp hs).2
  refine ⟨S,ha,hi,fun x => or_iff_not_imp_left.mpr fun hx => ?_⟩
  by_contra! hn
  have hn' : insert x S ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,ha.trans (subset_insert _ _),?_⟩
    intro u hu v hv
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · exact G.loopless.irrefl _
    · exact hn _ hv'
    · exact fun h => hn _ hu' h.symm
    · exact hi _ hu' _ hv'
  have := hmax _ hn'
  rw [card_insert_of_notMem hx] at this
  omega

theorem co_full [Fintype α] [DecidableEq α] (hne : ∀ x, ∃ y, G.Adj x y)
    {I : Finset α} (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : Full G Iᶜ := by
  intro x
  by_cases hx : x ∈ I
  · obtain ⟨y,hy⟩ := hne x
    exact .inr ⟨y,mem_compl.mpr fun h => hi _ hx _ h hy,hy⟩
  exact .inl (mem_compl.mpr hx)

theorem half_set [Fintype α] (hne : ∀ x, ∃ y, G.Adj x y) :
    ∃ I, Full G I ∧ 2*I.card ≤ Fintype.card α := by
  classical
  obtain ⟨I,hi,hd⟩ := independent G
  have hc := card_compl_add_card I
  by_cases hs : 2*I.card ≤ Fintype.card α
  · exact ⟨I,fun x => or_iff_not_imp_left.mpr (hd x),hs⟩
  exact ⟨Iᶜ,co_full hne hi,by omega⟩

/-- Pay for D first, then apply the half-order estimate to all
nonisolated rows outside R. Only unserved targets need neighbors. -/
theorem residual [Fintype α] (h : Needs G T k) (R D : Finset α)
    (hr : ∀ x ∈ T, (x ∈ D ∨ ∃ u ∈ D, G.Adj x u) ∨
      x ∉ R ∧ ∃ y ∉ R, G.Adj x y) :
    2*k + R.card ≤ Fintype.card α + 2*D.card := by
  classical
  let U : Set α := {x | x ∉ R ∧ ∃ y ∉ R, G.Adj x y}
  have hne (x : ↥U) : ∃ y, (G.induce U).Adj x y := by
    obtain ⟨h, y,hy,ha⟩ := x.property
    exact ⟨⟨y,hy,x.val,h,ha.symm⟩,induce_adj.mpr ha⟩
  obtain ⟨S,hs,hc⟩ := half_set hne
  have hu : Fintype.card ↥U ≤ Rᶜ.card := by
    rw [← Fintype.card_coe]
    let e : ↥U ↪ ↥(Rᶜ) :=
      ⟨fun x => ⟨x.val,mem_compl.mpr x.property.1⟩,fun _ _ eq =>
        Subtype.ext (congrArg (fun z : ↥(Rᶜ) => z.val) eq)⟩
    exact Fintype.card_le_of_embedding e
  have hl : k ≤ (D ∪ S.image Subtype.val).card := by
    apply h
    intro x hx
    rcases hr x hx with (hm|⟨u,hu,ha⟩)|hx'
    · exact .inl (mem_union_left _ hm)
    · exact .inr ⟨u,mem_union_left _ hu,ha⟩
    rcases hs ⟨x,hx'⟩ with hm|⟨u,hu,ha⟩
    · exact .inl (mem_union_right _ (mem_image_of_mem Subtype.val hm))
    · exact .inr ⟨u.val,mem_union_right _ (mem_image_of_mem _ hu),induce_adj.mp ha⟩
  have := hl.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hc' := card_compl_add_card R
  omega

def Closed (G : SimpleGraph α) (U : Set α) : Prop :=
  ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ U

theorem Closed.compl {U : Set α} (h : Closed G U) : Closed G Uᶜ :=
  fun x hx y ha hy => hx (h y hy x ha.symm)

/-- The three uses of the extremal half-order estimate below depend only
on the stated information about H and the rows that remain to be covered. -/
structure Frame (G : SimpleGraph α) [Fintype α] (T : Set α) (m : ℕ) : Prop where
  even : Fintype.card α = 2*m
  big : 4 < Fintype.card α
  all : Lower G m
  left : Needs G T (m-1)
  adj : ∀ x, ∃ y, G.Adj x y
  two : ∀ x ∈ T, ∀ y, ∃ z, G.Adj x z ∧ z ≠ y
  meets : ∀ U : Set α, Closed G U → U.Nonempty →
    (∃ x ∈ U, x ∉ T) ∨ ∃ x ∈ U, ∀ u v, ∃ w, G.Adj x w ∧ w ≠ u ∧ w ≠ v

section
variable [Fintype α] (h : Frame G T m)
include h

theorem Frame.trim [DecidableEq α] {I : Finset α}
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hd : Full G I) :
    I.card = m ∧ Iᶜ.card = m := by
  have h1 := h.all _ hd
  have h2 := h.all _ (co_full h.adj hi)
  have h3 := card_compl_add_card I
  have h4 := h.even
  omega

theorem Frame.saving (R D : Finset α)
    (hr : ∀ x ∈ T, (x ∈ D ∨ ∃ u ∈ D, G.Adj x u) ∨
      x ∉ R ∧ ∃ y ∉ R, G.Adj x y) :
    R.card ≤ 2*D.card+2 := by
  have := residual h.left R D hr
  have hn := h.even
  omega


/-- Two members of a minimum independent dominating set cannot
be replaced by a common neighbor if everything else stays covered. -/
theorem Frame.exchange {I : Finset α} (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hd : Full G I) {u v a : α} (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v)
    (hua : G.Adj u a) (hva : G.Adj v a)
    (hkeep : ∀ x, G.Adj x u ∨ G.Adj x v →
      x = a ∨ ∃ w ∈ I, w ≠ u ∧ w ≠ v ∧ G.Adj x w) : False := by
  classical
  let D := insert a ((I.erase u).erase v)
  have mem {x} (hx : x ∈ I) (hxu : x ≠ u) (hxv : x ≠ v) : x ∈ D :=
    mem_insert_of_mem (mem_erase.mpr ⟨hxv,mem_erase.mpr ⟨hxu,hx⟩⟩)
  have ha : a ∈ D := mem_insert_self _ _
  have hl : m ≤ D.card := by
    apply h.all
    intro x
    by_cases hxu : x = u
    · subst x
      exact .inr ⟨a,ha,hua⟩
    by_cases hxv : x = v
    · subst x
      exact .inr ⟨a,ha,hva⟩
    rcases hd x with hx|⟨z,hz,hxz⟩
    · exact .inl (mem hx hxu hxv)
    by_cases hzu : z ≠ u ∧ z ≠ v
    · exact .inr ⟨z,mem hz hzu.1 hzu.2,hxz⟩
    rcases hkeep x (by grind) with rfl|⟨w,hw,hwu,hwv,hxw⟩
    · exact .inl ha
    · exact .inr ⟨w,mem hw hwu hwv,hxw⟩
  have h1 := h.trim hi hd
  have h2 := card_erase_add_one hu
  have h3 := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hv⟩ : v ∈ I.erase u)
  have h4 := hl.trans (card_insert_le _ _)
  omega

theorem Frame.no_leaf_pair {a x y : α} (hx : LeafAt G a x) (hy : LeafAt G a y) : x = y := by
  classical
  by_contra hne
  have ha : ¬ G.Adj x y := fun e => hy.1.ne (hx.2 _ e)
  obtain ⟨I,hs,hi,hd⟩ := extend_set (G := G) {x,y} (by
    simp only [mem_insert,mem_singleton]
    have hb : ¬ G.Adj y x := fun e => ha e.symm
    grind [SimpleGraph.irrefl])
  apply h.exchange hi hd (hs (by simp : x ∈ ({x,y} : Finset α)))
    (hs (by simp : y ∈ ({x,y} : Finset α))) hne hx.1 hy.1
  exact fun _ e => .inl (e.elim (fun e => hx.2 _ e.symm) (fun e => hy.2 _ e.symm))

def Twins (G : SimpleGraph α) (x y : α) : Prop := ∀ z, G.Adj x z ↔ G.Adj y z

omit h [Fintype α] in
theorem Twins.apart {x y : α} (ht : Twins G x y) : ¬ G.Adj x y :=
  fun ha => ((ht _).mp ha).ne rfl

theorem Frame.pair_only {x y z : α} (ht : Twins G x y) (hu : Twins G x z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  classical
  by_contra hyz
  have hv : Twins G y z := fun w => (ht w).symm.trans (hu w)
  have nxy := ht.apart
  have nxz := hu.apart
  have nyz := hv.apart
  have nyx : ¬ G.Adj y x := fun e => nxy e.symm
  have nzx : ¬ G.Adj z x := fun e => nxz e.symm
  have nzy : ¬ G.Adj z y := fun e => nyz e.symm
  obtain ⟨I,hs,hi,hd⟩ := extend_set (G := G) {x,y,z} (by
    simp only [mem_insert,mem_singleton]
    grind [SimpleGraph.irrefl])
  obtain ⟨a,ha⟩ := h.adj x
  have hx : x ∈ I := hs (by simp)
  have hy : y ∈ I := hs (by simp)
  have hz : z ∈ I := hs (by simp)
  apply h.exchange hi hd hy hz hyz ((ht a).mp ha) ((hu a).mp ha)
  exact fun u e => .inr ⟨x,hx,hxy,hxz,(e.elim (fun e => (ht u).mpr e.symm)
    (fun e => (hu u).mpr e.symm)).symm⟩

/-- If x supports no leaf, all its neighbors have the same open neighborhood. -/
theorem Frame.twins {x a b : α} (hn : ¬ ∃ w, LeafAt G x w)
    (ha : G.Adj x a) (hb : G.Adj x b) : Twins G a b := by
  classical
  suffices inc : ∀ u v, G.Adj x u → G.Adj x v → ∀ z, G.Adj v z → G.Adj u z from
    fun z => ⟨inc b a hb ha z,inc a b ha hb z⟩
  intro u v hu hv z hz
  by_contra hnz
  have hnzu : ¬ G.Adj z u := fun e => hnz e.symm
  obtain ⟨I,hs,hi,hd⟩ := extend_set (G := G) {u,z} (by
    simp only [mem_insert,mem_singleton]
    grind [SimpleGraph.irrefl])
  have hx : x ∈ Iᶜ := mem_compl.mpr fun hx => hi _ hx _ (hs (by simp)) hu
  have hv' : v ∈ Iᶜ := mem_compl.mpr fun he => hi _ he _ (hs (by simp)) hz
  have hlo : m ≤ (Iᶜ.erase x).card := by
    apply h.all
    intro w
    by_cases he : w = x
    · subst w
      exact .inr ⟨v,mem_erase.mpr ⟨hv.ne.symm,hv'⟩,hv⟩
    by_cases hw : w ∈ I
    · have hm : ∃ y, G.Adj w y ∧ y ≠ x := by
        by_contra! hh
        obtain ⟨y,hy⟩ := h.adj w
        exact hn ⟨w,hh y hy ▸ hy,hh⟩
      obtain ⟨y,hy,hne⟩ := hm
      exact .inr ⟨y,mem_erase.mpr ⟨hne,mem_compl.mpr fun h => hi _ hw _ h hy⟩,hy⟩
    exact .inl (mem_erase.mpr ⟨he,mem_compl.mpr hw⟩)
  exact (card_erase_lt_of_mem hx).not_ge ((h.trim hi hd).2.le.trans hlo)

theorem Frame.hit (U : Set α) (hc : Closed G U) (hn : U.Nonempty) : ∃ x ∈ U, x ∉ T := by
  by_contra! hh
  rcases h.meets U hc hn with ⟨x,hx,he⟩|⟨x,hx,he⟩
  · exact he (hh _ hx)
  have hl : ¬ ∃ w, LeafAt G x w := by
    rintro ⟨w,hw⟩
    obtain ⟨z,hz,hzx⟩ := h.two w (hh _ (hc _ hx _ hw.1.symm)) x
    exact hzx (hw.2 z hz)
  obtain ⟨a,ha⟩ := h.adj x
  obtain ⟨b,hb,hba,-⟩ := he a a
  obtain ⟨c,hc,hca,hcb⟩ := he a b
  exact hcb (h.pair_only (h.twins hl ha hc) (h.twins hl ha hb) hca.symm hba.symm)

/-- A proper union of components cannot save a row. Outside it there
is another nontarget, which can also be deleted since every target
has at least two neighbors. -/
theorem Frame.piece (C D : Finset α) (hc : Closed G C)
    (hsmall : C.card ≤ 4)
    (hd : ∀ x ∈ T, x ∈ C → x ∈ D ∨ ∃ u ∈ D, G.Adj x u) :
    C.card ≤ 2*D.card+1 := by
  classical
  have ne : (C : Set α)ᶜ.Nonempty := by
    by_contra! hn
    have he : C = univ := by
      ext x
      simp only [mem_univ,iff_true]
      by_contra hx
      have hx' : x ∈ (C : Set α)ᶜ := hx
      simp [hn] at hx'
    have hb := h.big
    rw [he,card_univ] at hsmall
    omega
  obtain ⟨v,hv,hvt⟩ := h.hit _ hc.compl ne
  have hl := h.saving (insert v C) D (by
    intro x hx
    by_cases he : x ∈ C
    · exact .inl (hd x hx he)
    obtain ⟨y,ha,hy⟩ := h.two x hx v
    have hxy : y ∉ C := fun h => he (hc y h x ha.symm)
    have hxv : x ≠ v := fun e => hvt (e ▸ hx)
    exact .inr ⟨by simp [hxv,he],y,by simp [hy,hxy],ha⟩)
  rw [card_insert_of_notMem (show v ∉ C from hv)] at hl
  omega

theorem Frame.leaf_out {a x : α} (hl : LeafAt G a x) : x ∉ T := by
  intro hx
  obtain ⟨y,hy,hn⟩ := h.two x hx a
  exact hn (hl.2 _ hy)

theorem Frame.no_dyad {a b : α} (ha : LeafAt G a b) (hb : LeafAt G b a) : False := by
  classical
  have hc : Closed G ({a,b} : Finset α) := by
    intro x hx y hxy
    simp only [mem_coe,mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl
    · exact .inr (hb.2 _ hxy)
    · exact .inl (ha.2 _ hxy)
  have hs := h.piece {a,b} ∅ hc (by simp [hb.1.ne]) (by
    intro x hx he
    rcases (show x = a ∨ x = b by simpa using he) with rfl|rfl
    · exact (h.leaf_out hb hx).elim
    · exact (h.leaf_out ha hx).elim)
  simp [hb.1.ne] at hs

/-- Without a leaf neighbor, a vertex of degree at least two would
be in an isolated four-cycle. Its nontarget would save a row. -/
theorem Frame.square {x a b : α} (hn : ¬ ∃ w, LeafAt G x w)
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) : False := by
  classical
  have tab := h.twins hn ha hb
  have hna : ¬ ∃ w, LeafAt G a w := by
    rintro ⟨w,hw⟩
    exact hab.symm (hw.2 _ ((tab w).mp hw.1.symm).symm)
  have ho : ∃ y, G.Adj a y ∧ y ≠ x := by
    by_contra! he
    exact hn ⟨a,ha.symm,he⟩
  obtain ⟨y,hy,hyx⟩ := ho
  have hby := (tab y).mp hy
  have txy := h.twins hna ha.symm hy
  have nx (z) (hz : G.Adj x z) : z = a ∨ z = b := by
    by_cases e : z = a
    · exact .inl e
    exact .inr (h.pair_only tab (h.twins hn ha hz) hab (Ne.symm e)).symm
  have na (z) (hz : G.Adj a z) : z = x ∨ z = y := by
    by_cases e : z = x
    · exact .inl e
    exact .inr (h.pair_only txy (h.twins hna ha.symm hz) hyx.symm (Ne.symm e)).symm
  have nb (z) (hz : G.Adj b z) := na z ((tab z).mpr hz)
  have ny (z) (hz : G.Adj y z) := nx z ((txy z).mpr hz)
  let C : Finset α := {x,y,a,b}
  have h4 : C.card = 4 := by
    simp [C,ha.ne,hb.ne,hab,hyx.symm,hy.ne.symm,hby.ne.symm]
  have hc : Closed G C := by
    intro u hu z hz
    simp only [C,mem_coe,mem_insert,mem_singleton] at hu ⊢
    rcases hu with rfl|rfl|rfl|rfl
    · exact .inr (.inr (nx _ hz))
    · exact .inr (.inr (ny _ hz))
    · rcases na _ hz with rfl|rfl <;> simp
    · rcases nb _ hz with rfl|rfl <;> simp
  obtain ⟨v,hv,hvt⟩ := h.hit _ hc ⟨x,by simp [C]⟩
  have pay : ∃ w, ∀ u ∈ T, u ∈ C → u = w ∨ G.Adj u w := by
    have hx := ha.symm
    have hu := hb.symm
    have hey := hy.symm
    have hyb := hby.symm
    simp only [C,mem_coe,mem_insert,mem_singleton] at hv ⊢
    rcases hv with rfl|rfl|rfl|rfl
    · exact ⟨y,by grind⟩
    · exact ⟨x,by grind⟩
    · exact ⟨b,by grind⟩
    · exact ⟨a,by grind⟩
  obtain ⟨w,hw⟩ := pay
  have hs := h.piece C {w} hc h4.le (by
    intro u hu hm
    simpa using hw u hu hm)
  simp [h4] at hs

def Support (G : SimpleGraph α) (a : α) := ∃ x, LeafAt G a x

theorem Frame.support {x : α} (hx : ¬ Support G x) : ∃ a, LeafAt G a x := by
  obtain ⟨a,ha⟩ := h.adj x
  exact ⟨a,ha,fun y hy => Classical.byContradiction fun hn =>
    h.square hx hy ha hn⟩

theorem Frame.not_support {a x : α} (hx : LeafAt G a x) : ¬ Support G x := by
  rintro ⟨w,hw⟩
  have e := hx.2 _ hw.1.symm
  subst w
  exact h.no_dyad hx hw

theorem Frame.pick {a x : α} (hx : LeafAt G a x) :
    ∃ b, G.Adj a b ∧ Support G b := by
  by_contra! hn
  apply h.no_dyad hx
  refine ⟨hx.1.symm,fun b hb => ?_⟩
  obtain ⟨w,hw⟩ := h.support (hn b hb)
  have e := hw.2 a hb.symm
  subst w
  exact h.no_leaf_pair hw hx

/-- Three adjacent supports with one central vertex save two rows.
Remove their three corresponding leaves as well. Each other target
retains its own leaf. -/
theorem Frame.no_trio {a b c : α} (ha : Support G a) (hb : Support G b)
    (hc : Support G c) (hab : G.Adj a b) (hac : G.Adj a c) : b = c := by
  classical
  by_contra hbc
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  let R : Finset α := {a,b,c,x,y,z}
  have ne (v w a : α) (hv : Support G v) (hw : LeafAt G a w) : v ≠ w :=
    fun e => h.not_support hw (e ▸ hv)
  have ha : Support G a := ⟨x,hx⟩
  have hb : Support G b := ⟨y,hy⟩
  have hc : Support G c := ⟨z,hz⟩
  have distinct {s t u v : α} (h : LeafAt G s u) (h' : LeafAt G t v)
      (hne : s ≠ t) : u ≠ v := by
    rintro rfl
    exact hne (h'.2 _ h.1)
  have h6 : R.card = 6 := by
    simp [R,hab.ne,hac.ne,hbc,ne _ _ _ ha hx,ne _ _ _ ha hy,ne _ _ _ ha hz,
      ne _ _ _ hb hx,ne _ _ _ hb hy,ne _ _ _ hb hz,ne _ _ _ hc hx,ne _ _ _ hc hy,
      ne _ _ _ hc hz,distinct hx hy hab.ne,distinct hx hz hac.ne,distinct hy hz hbc]
  have hs := h.saving R {a} (by
    intro u hu
    by_cases hu' : u = a ∨ u = b ∨ u = c
    · left
      simp
      rcases hu' with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr hab.symm
      · exact .inr hac.symm
    have hd : Support G u := by
      by_contra he
      obtain ⟨v,hv⟩ := h.support he
      exact h.leaf_out hv hu
    obtain ⟨v,hv⟩ := hd
    have hv' : v ∉ R := by
      intro hm
      simp only [R,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
      · exact h.not_support hv ha
      · exact h.not_support hv hb
      · exact h.not_support hv hc
      · exact hu' (.inl (hx.2 _ hv.1))
      · exact hu' (.inr (.inl (hy.2 _ hv.1)))
      · exact hu' (.inr (.inr (hz.2 _ hv.1)))
    refine .inr ⟨?_,v,hv',hv.1.symm⟩
    simp only [R,mem_insert,mem_singleton]
    have h1 := h.leaf_out hx
    have h2 := h.leaf_out hy
    have h3 := h.leaf_out hz
    grind)
  simp [h6] at hs

theorem Frame.neighbors {a b x : α} (hx : LeafAt G a x) (hb : Support G b)
    (hab : G.Adj a b) (z : α) (hz : G.Adj a z) : z = b ∨ z = x := by
  by_cases hs : Support G z
  · exact .inl (h.no_trio ⟨x,hx⟩ hs hb hz hab)
  obtain ⟨w,hw⟩ := h.support hs
  have he := hw.2 a hz.symm
  subst w
  exact .inr (h.no_leaf_pair hw hx)

theorem Frame.contradiction : False := by
  classical
  have hn : 0 < Fintype.card α := by have := h.big; omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨a,x,hx⟩ : ∃ a x, LeafAt G a x := by
    by_cases hv : Support G v
    · exact ⟨v,hv⟩
    obtain ⟨a,ha⟩ := h.support hv
    exact ⟨a,v,ha⟩
  obtain ⟨b,hab,hb⟩ := h.pick hx
  have ha : Support G a := ⟨x,hx⟩
  obtain ⟨y,hy⟩ := hb
  have hb : Support G b := ⟨y,hy⟩
  have hbx : b ≠ x := fun e => h.not_support hx (e ▸ hb)
  have hay : a ≠ y := fun e => h.not_support hy (e ▸ ha)
  have hxy : x ≠ y := fun e => hab.ne (hy.2 _ (e ▸ hx.1))
  let C : Finset α := {a,b,x,y}
  have h4 : C.card = 4 := by
    simp [C,hab.ne,hbx,hay,hxy,hx.1.ne.symm,hy.1.ne.symm]
  have hc : Closed G C := by
    intro u hu z hz
    simp only [C,mem_coe,mem_insert,mem_singleton] at hu ⊢
    rcases hu with rfl|rfl|rfl|rfl
    · have := h.neighbors hx hb hab z hz
      tauto
    · have := h.neighbors hy ha hab.symm z hz
      tauto
    · exact .inl (hx.2 _ hz)
    · exact .inr (.inl (hy.2 _ hz))
  have hs := h.piece C {a} hc h4.le (by
    intro u hu hm
    simp only [C,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact .inl (mem_singleton_self _)
    · exact .inr ⟨_,mem_singleton_self _,hab.symm⟩
    · exact (h.leaf_out hx hu).elim
    · exact (h.leaf_out hy hu).elim)
  simp [h4] at hs

end

/-- No vertex can be dominated by all ways of covering some other
vertex, if all target rows are necessary. -/
def Irredundant (G : SimpleGraph α) (k : ℕ) := ∀ x, ¬ Spare G Set.univ k x

theorem Irredundant.escape (h : Irredundant G k) (hl : Lower G k)
    {a x : α} (ha : G.Adj x a) : ∃ z, G.Adj x z ∧ z ≠ a ∧ ¬ G.Adj z a := by
  by_contra! hn
  apply h a
  intro S hs
  apply hl
  intro y
  by_cases he : y = a
  · subst y
    rcases hs x ⟨Set.mem_univ _,ha.ne⟩ with hx|⟨z,hz,hxz⟩
    · exact .inr ⟨x,hx,ha.symm⟩
    by_cases hza : z = a
    · exact .inl (hza ▸ hz)
    · exact .inr ⟨z,hz,(hn _ hxz hza).symm⟩
  exact hs y ⟨Set.mem_univ _,he⟩

def ThreeNeighbors (G : SimpleGraph α) (x : α) :=
  ∀ u v, ∃ w, G.Adj x w ∧ w ≠ u ∧ w ≠ v

/-- The path is viewed as three rows, with two retained as anchors.
Neither the center nor the omitted row has to be a specified endpoint. -/
structure Triple (G : SimpleGraph α) (a b t : α) : Prop where
  ab : a ≠ b
  at' : a ≠ t
  bt : b ≠ t
  one : ∃ r, ∀ x, x = a ∨ x = b ∨ x = t → x = r ∨ G.Adj x r
  anchors : G.Adj t a ∨ G.Adj t b
  rest : ∀ x, x ≠ a → x ≠ b → x ≠ t →
    ∃ y, G.Adj x y ∧ y ≠ a ∧ y ≠ b ∧ y ≠ t
  two : ∀ x, x ≠ a → x ≠ b → x ≠ t → ¬ G.Adj x a → ¬ G.Adj x b →
    ∀ u, ∃ y, G.Adj x y ∧ y ≠ t ∧ y ≠ u
  attach : ∀ x, x ≠ a → x ≠ b → x ≠ t → ¬ G.Adj x a → ¬ G.Adj x b →
    G.Adj x t → ∃ y, G.Adj x y ∧ y ≠ a ∧ y ≠ b ∧ y ≠ t ∧
      (G.Adj y a ∨ G.Adj y b ∨ (¬ G.Adj y t ∧ ThreeNeighbors G y))

def TwoAt (G : SimpleGraph α) (x a b : α) :=
  a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ ∀ y, G.Adj x y → y = a ∨ y = b

theorem has_two {x : α} (hd : ∀ u, ∃ y, G.Adj x y ∧ y ≠ u)
    (hn : ¬ ThreeNeighbors G x) : ∃ a b, TwoAt G x a b := by
  unfold ThreeNeighbors at hn
  push Not at hn
  obtain ⟨a,b,hab⟩ := hn
  obtain ⟨u,hu,hua⟩ := hd a
  have hub := hab u hu hua
  subst u
  obtain ⟨v,hv,hvb⟩ := hd b
  have hva : v = a := Classical.byContradiction fun h => hvb (hab v hv h)
  subst v
  exact ⟨a,b,hua.symm,hv,hu,fun y hy => or_iff_not_imp_left.mpr (hab y hy)⟩

section
variable (hi : Irredundant G k) (hl : Lower G k)
    (hd : ∀ x u, ∃ y, G.Adj x y ∧ y ≠ u)

include hi hl hd in
theorem avoid_edge {a b x : α} (hab : G.Adj a b) :
    ∃ w, G.Adj x w ∧ w ≠ a ∧ w ≠ b := by
  obtain ⟨y,hy,hya⟩ := hd x a
  by_cases he : y = b
  · subst y
    obtain ⟨z,hz,hzb,hza⟩ := hi.escape hl hy
    exact ⟨z,hz,fun e => hza (e ▸ hab),hzb⟩
  exact ⟨y,hy,hya,he⟩

include hi hl in
theorem high_path (hh : ∀ x, ThreeNeighbors G x) {a b t : α}
    (hab : G.Adj a b) (hat : G.Adj a t) (hbt : b ≠ t) : Triple G a b t := by
  refine ⟨hab.ne,hat.ne,hbt,⟨a,?_⟩,.inl hat.symm,?_,?_,?_⟩
  · rintro x (rfl|rfl|rfl)
    · exact .inl rfl
    · exact .inr hab.symm
    · exact .inr hat.symm
  · intro x _ _ _
    by_cases ha : G.Adj x a
    · obtain ⟨z,hz,hza,hn⟩ := hi.escape hl ha
      exact ⟨z,hz,hza,fun e => hn (e ▸ hab.symm),fun e => hn (e ▸ hat.symm)⟩
    obtain ⟨z,hz,hzb,hzt⟩ := hh x b t
    exact ⟨z,hz,fun e => ha (e ▸ hz),hzb,hzt⟩
  · exact fun x _ _ _ _ _ => hh x t
  · intro x _ _ _ hna hnb hxt
    obtain ⟨y,hy,hyt,hn⟩ := hi.escape hl hxt
    exact ⟨y,hy,fun e => hna (e ▸ hy),fun e => hnb (e ▸ hy),hyt,.inr (.inr ⟨hn,hh y⟩)⟩

include hd in
theorem unique_path {t a b : α} (ht : TwoAt G t a b)
    (hu : ∀ x, TwoAt G x a b → x = t) : Triple G a b t := by
  obtain ⟨hab,ha,hb,hs⟩ := ht
  refine ⟨hab,ha.ne.symm,hb.ne.symm,⟨t,?_⟩,.inl ha,?_,?_,?_⟩
  · rintro x (rfl|rfl|rfl)
    · exact .inr ha.symm
    · exact .inr hb.symm
    · exact .inl rfl
  · intro x hxa hxb hxt
    have nt (y) (hy : G.Adj x y) : y ≠ t := by
      rintro rfl
      exact (hs _ hy.symm).elim hxa hxb
    by_contra! hn
    obtain ⟨u,hu',hua⟩ := hd x a
    obtain ⟨v,hv,hvb⟩ := hd x b
    have key (z) (hz : G.Adj x z) : z = a ∨ z = b := by
      by_contra! h
      exact nt _ hz (hn z hz h.1 h.2)
    exact hxt (hu x ⟨hab,(key v hv).resolve_right hvb ▸ hv,
      (key u hu').resolve_left hua ▸ hu',key⟩)
  · intro x hxa hxb _ _ _ u
    obtain ⟨v,hv,hvu⟩ := hd x u
    exact ⟨v,hv,fun e => (hs x (e ▸ hv.symm)).elim hxa hxb,hvu⟩
  · intro x hxa hxb _ _ _ ha
    exact ((hs _ ha.symm).elim hxa hxb).elim

include hi hl hd in
theorem paired_path {t w a d : α} (ht : TwoAt G t a d) (hw : TwoAt G w a d)
    (htw : t ≠ w) (ha : ThreeNeighbors G a) (hd' : ThreeNeighbors G d) :
    ∃ a b t, Triple G a b t := by
  obtain ⟨had,hta,htd,ts⟩ := ht
  obtain ⟨-,hwa,hwd,-⟩ := hw
  obtain ⟨b,hab,hbt,hbw⟩ := ha t w
  refine ⟨a,b,t,hab.ne,hta.ne.symm,hbt,⟨a,?_⟩,.inl hta,?_,?_,?_⟩
  · rintro x (rfl|rfl|rfl)
    · exact .inl rfl
    · exact .inr hab.symm
    · exact .inr hta
  · intro x hxa _ _
    by_cases hx : G.Adj x t
    · have e := (ts x hx.symm).resolve_left hxa
      subst x
      exact ⟨w,hwd.symm,hwa.ne,hbw.symm,htw.symm⟩
    obtain ⟨z,hz,hza,hzb⟩ := avoid_edge hi hl hd (x := x) hab
    exact ⟨z,hz,hza,hzb,fun e => hx (e ▸ hz)⟩
  · intro x hxa _ _ _ _ u
    by_cases hx : G.Adj x t
    · have e := (ts x hx.symm).resolve_left hxa
      subst x
      exact hd' t u
    obtain ⟨z,hz,hzu⟩ := hd x u
    exact ⟨z,hz,fun e => hx (e ▸ hz),hzu⟩
  · intro x hxa _ _ _ _ hx
    have e := (ts x hx.symm).resolve_left hxa
    subst x
    exact ⟨w,hwd.symm,hwa.ne,hbw.symm,htw.symm,.inl hwa⟩
end

/-- A closed subset of a connected graph is empty or all vertices. -/
theorem Closed.whole {U : Set α} (hu : Closed G U)
    (hc : G.Connected) (h : U.Nonempty) (x : α) : x ∈ U := by
  obtain ⟨u,hh⟩ := h
  obtain ⟨p⟩ := hc x u
  clear hc
  induction p with
  | nil => exact hh
  | cons h _ ih => exact hu _ (ih hh) _ h.symm

theorem choose_triple [Fintype α] (hc : G.Connected) (hn : 4 < Fintype.card α)
    (hi : Irredundant G k) (hl : Lower G k)
    (hd : ∀ x u, ∃ y, G.Adj x y ∧ y ≠ u) : ∃ a b t, Triple G a b t := by
  classical
  by_cases high : ∀ x, ThreeNeighbors G x
  · obtain ⟨a⟩ := hc.nonempty
    obtain ⟨b,hab,-⟩ := hd a a
    obtain ⟨t,hat,htb⟩ := hd a b
    exact ⟨a,b,t,high_path hi hl high hab hat htb.symm⟩
  by_cases he : ∃ t a b, TwoAt G t a b ∧ ∀ w, TwoAt G w a b → w = t
  · obtain ⟨t,a,b,ht,hu⟩ := he
    exact ⟨a,b,t,unique_path hd ht hu⟩
  push Not at he high
  obtain ⟨v,hv⟩ := high
  obtain ⟨a,d,ht⟩ := has_two (hd v) hv
  obtain ⟨w,hw,hwv⟩ := he v a d ht
  have opp (b : α) (hb : G.Adj b v) (hb' : G.Adj b w) (hn : ¬ ThreeNeighbors G b) :
      TwoAt G b v w := by
    obtain ⟨s,t,hst,hs,ht,h⟩ := has_two (hd b) hn
    have h1 := h v hb
    have h2 := h w hb'
    exact ⟨hwv.symm,hb,hb',fun y hy => by have := h y hy; grind⟩
  have both (b c : α) (hb : G.Adj b v) (hb' : G.Adj b w)
      (hx : ∀ x, G.Adj v x → x = b ∨ x = c)
      (hy : ∀ x, G.Adj w x → x = b ∨ x = c) : ThreeNeighbors G b := by
    by_contra hn'
    have hB := opp b hb hb' hn'
    obtain ⟨z,hz,hzb⟩ := he b v w hB
    have heq := (hx z hz.2.1.symm).resolve_left hzb
    subst z
    let C : Finset α := {v,w,b,c}
    have hcl : Closed G C := by
      intro x hm y hxy
      simp only [C,mem_coe,mem_insert,mem_singleton] at hm ⊢
      rcases hm with rfl|rfl|rfl|rfl
      · exact .inr (.inr (hx _ hxy))
      · exact .inr (.inr (hy _ hxy))
      · have := hB.2.2.2 y hxy
        tauto
      · have := hz.2.2.2 y hxy
        tauto
    have hs : univ ⊆ C := fun x _ => hcl.whole hc ⟨v,by simp [C]⟩ x
    have hle : C.card ≤ 4 := by
      have hl : ({b,c} : Finset α).card ≤ 2 := card_le_two
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ hl)))
    have hbound := (card_le_card hs).trans hle
    rw [card_univ] at hbound
    omega
  exact paired_path hi hl hd ht hw hwv.symm
    (both a d ht.2.1.symm hw.2.1.symm ht.2.2.2 hw.2.2.2)
    (both d a ht.2.2.1.symm hw.2.2.1.symm
      (fun x hx => (ht.2.2.2 x hx).symm) (fun x hx => (hw.2.2.2 x hx).symm))

/-- A closed component in the complement of the triple has
an edge back to the triple, by connectedness. -/
theorem exits (hc : G.Connected) (U : Set α) (a : α) (ha : a ∉ U)
    (C : Set ↥U) (hcl : Closed (G.induce U) C) (hne : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∉ U, G.Adj x.val y := by
  by_contra! hn
  have h : Closed G (Subtype.val '' C) := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    have hmem : y ∈ U := Classical.byContradiction fun he => hn _ hx y he hy
    exact ⟨⟨y,hmem⟩,hcl x hx _ (induce_adj.mpr hy),rfl⟩
  obtain ⟨x,_,he⟩ := h.whole hc (hne.image Subtype.val) a
  exact ha (he ▸ x.property)

/-- A three-row deletion at order greater than seven forces an
impossible even residual graph. -/
theorem Triple.impossible [Fintype α] {a b t : α} (tr : Triple G a b t)
    (hc : G.Connected) (hl : Lower G k) (hsmall : Fintype.card α ≤ 2*k+1)
    (hbig : 7 < Fintype.card α) : False := by
  classical
  let U : Set α := {x | x ≠ a ∧ x ≠ b ∧ x ≠ t}
  let K := G.induce U
  let X : Set ↥U := {x | ¬ G.Adj x.val a ∧ ¬ G.Adj x.val b}
  have away (x : ↥U) : x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ t := x.property
  have casesU (x : α) (hx : x ∉ U) : x = a ∨ x = b ∨ x = t := by
    simp [U] at hx
    tauto
  have card : Fintype.card ↥U + 3 = Fintype.card α := by
    have h3 : Fintype.card ↥(Uᶜ : Set α) = 3 := by
      have he : Uᶜ = (↑({a,b,t} : Finset α) : Set α) := by
        ext x
        simp [U]
        tauto
      have e : ↥(Uᶜ : Set α) ≃ ↥({a,b,t} : Finset α) := Equiv.setCongr he
      exact (Fintype.card_congr e).trans ((Fintype.card_coe _).trans
        (by simp [tr.ab,tr.at',tr.bt]))
    have hsub : Fintype.card ↥(Uᶜ : Set α) = Fintype.card α - Fintype.card ↥U :=
      Fintype.card_subtype_compl (· ∈ U)
    omega
  have hn (x : ↥U) : ∃ y, K.Adj x y := by
    obtain ⟨h1,h2,h3⟩ := away x
    obtain ⟨y,hy,hya,hyb,hyt⟩ := tr.rest x.val h1 h2 h3
    exact ⟨⟨y,hya,hyb,hyt⟩,induce_adj.mpr hy⟩
  have full : Lower K (k-1) := by
    obtain ⟨r,hr⟩ := tr.one
    intro S hs
    have hs' : k ≤ (insert r (S.image Subtype.val)).card := by
      apply hl
      intro x
      by_cases hx : x ∈ U
      · rcases hs ⟨x,hx⟩ with hm|⟨y,hy,ha⟩
        · exact .inl (mem_insert_of_mem (mem_image_of_mem Subtype.val hm))
        · exact .inr ⟨y.val,mem_insert_of_mem (mem_image_of_mem _ hy),induce_adj.mp ha⟩
      rcases hr x (casesU x hx) with rfl|ha
      · exact .inl (mem_insert_self _ _)
      · exact .inr ⟨r,mem_insert_self _ _,ha⟩
    have := hs'.trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
    omega
  have pair : Needs K X (k-1-1) := by
    intro S hs
    let D := ({a,b} : Finset α) ∪ S.image Subtype.val
    have ma : a ∈ D := by simp [D]
    have mb : b ∈ D := by simp [D]
    have hs' : k ≤ D.card := by
      apply hl
      intro x
      by_cases ha : G.Adj x a
      · exact .inr ⟨a,ma,ha⟩
      by_cases hb : G.Adj x b
      · exact .inr ⟨b,mb,hb⟩
      by_cases hx : x ∈ U
      · rcases hs ⟨x,hx⟩ ⟨ha,hb⟩ with hm|⟨y,hy,he⟩
        · exact .inl (mem_union_right _ (mem_image_of_mem Subtype.val hm))
        · exact .inr ⟨y.val,mem_union_right _ (mem_image_of_mem _ hy),induce_adj.mp he⟩
      rcases casesU x hx with rfl|rfl|rfl
      · exact .inl ma
      · exact .inl mb
      · exact (tr.anchors.elim ha hb).elim
    have he : D.card ≤ 2 + S.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_le_two card_image_le)
    omega
  obtain ⟨I,hI,hi⟩ := half_set hn
  have hmin := full _ hI
  apply Frame.contradiction (G := K) (T := X) (m := k-1)
  refine ⟨by omega,by omega,full,pair,hn,?_,?_⟩
  · intro x hx u
    obtain ⟨ha,hb⟩ := hx
    obtain ⟨h1,h2,h3⟩ := away x
    obtain ⟨y,hy,hyt,hyu⟩ := tr.two x.val h1 h2 h3 ha hb u.val
    have hym : y ∈ U := ⟨fun e => ha (e ▸ hy),fun e => hb (e ▸ hy),hyt⟩
    exact ⟨⟨y,hym⟩,induce_adj.mpr hy,fun e => hyu (congrArg Subtype.val e)⟩
  · intro C hcl hne
    by_cases he : ∃ x ∈ C, x ∉ X
    · exact .inl he
    push Not at he
    obtain ⟨x,hx,z,hz,hxz⟩ := exits hc U a (fun h => h.1 rfl) C hcl hne
    obtain ⟨ha,hb⟩ := he x hx
    have ezt : z = t := ((casesU _ hz).resolve_left (fun e => ha (e ▸ hxz))).resolve_left
      (fun e => hb (e ▸ hxz))
    obtain ⟨h1,h2,h3⟩ := away x
    obtain ⟨y,hy,hya,hyb,hyt,hy'⟩ := tr.attach x.val h1 h2 h3 ha hb (ezt ▸ hxz)
    let v : ↥U := ⟨y,hya,hyb,hyt⟩
    have hvc := hcl x hx v (induce_adj.mpr hy)
    obtain ⟨hna,hnb⟩ := he v hvc
    obtain ⟨hnt,hth⟩ := (hy'.resolve_left hna).resolve_left hnb
    refine .inr ⟨v,hvc,fun p q => ?_⟩
    obtain ⟨w,hw,hwp,hwq⟩ := hth p.val q.val
    have hm : w ∈ U := ⟨fun e => hna (e ▸ hw),fun e => hnb (e ▸ hw),fun e => hnt (e ▸ hw)⟩
    exact ⟨⟨w,hm⟩,induce_adj.mpr hw,fun e => hwp (congrArg Subtype.val e),
      fun e => hwq (congrArg Subtype.val e)⟩

/-- In a connected graph of order at least eight and domination number
at least the floor of half the order, at least one row can be omitted
from the domination requirements. -/
theorem spare_vertex [Fintype α] (hc : G.Connected) (hl : Lower G k)
    (hn : Fintype.card α ≤ 2*k+1) (hb : 7 < Fintype.card α) :
    ∃ x, Spare G Set.univ k x := by
  classical
  by_contra! hi
  have ne (x : α) : ∃ y, G.Adj x y := by
    by_contra! he
    have cl : Closed G {x} := by
      intro z hz y ha
      have : z = x := hz
      subst z
      exact (he y ha).elim
    have h : ∀ y, y = x := cl.whole hc ⟨x,rfl⟩
    have hp : univ ⊆ ({x} : Finset α) := fun y _ => mem_singleton.mpr (h y)
    have := card_le_card hp
    simp only [card_univ,card_singleton] at this
    omega
  have irr : Irredundant G k := hi
  have hd (x u : α) : ∃ y, G.Adj x y ∧ y ≠ u := by
    obtain ⟨v,hv⟩ := ne x
    by_cases h : v = u
    · subst u
      obtain ⟨y,hy,hyv,-⟩ := irr.escape hl hv
      exact ⟨y,hy,hyv⟩
    exact ⟨v,hv,h⟩
  obtain ⟨a,b,t,ht⟩ := choose_triple hc (by omega) irr hl hd
  exact ht.impossible hc hl hn hb

/-- Connected case. A proper target set has a spare vertex for free.
For a full target set only the first three thresholds need separate
proofs, irrespective of the order. -/
theorem connected_projection [Fintype α] (hc : G.Connected)
    (h : Needs G T k) (hn : Fintype.card α ≤ 2*k+1)
    (hne : ∀ x ∈ T, ∃ y, G.Adj x y)
    (ht : Lower G 3 → Projects G 3) : Gives G T k := by
  classical
  intro β H W hw
  by_cases hp : ∃ x, Spare G T k x
  · obtain ⟨v,hv⟩ := hp
    exact near_half_on h hn hne (fun x _ => ⟨v,hv,hc x v⟩) H W hw
  have hall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra he
    apply hp
    refine ⟨x,fun S hs => h S (fun y hy => hs y ⟨hy,?_⟩)⟩
    exact fun e => he (e ▸ hy)
  subst T
  have hl : Lower G k := fun S hs => h S fun x _ => hs x
  have hb : Fintype.card α ≤ 7 := by
    by_contra! hn'
    exact hp (spare_vertex hc hl hn hn')
  obtain ⟨I,hI,hi⟩ := half_set (G := G) (fun x => hne x (Set.mem_univ _))
  have hI' := hl _ hI
  have srv : Served G H W := fun y x => hw y x (Set.mem_univ _)
  have he : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · exact empty G H W srv
  · exact one G hl H W srv
  · exact two G hl H W srv
  · exact ht hl H W srv

def targets (T U : Set α) : Set ↥U := {x | x.val ∈ T}

theorem part_neigh {U : Set α} (hu : Closed G U) (hne : ∀ x ∈ T, ∃ y, G.Adj x y) :
    ∀ x ∈ targets T U, ∃ y, (G.induce U).Adj x y := by
  intro x hx
  obtain ⟨y,hy⟩ := hne x.val hx
  exact ⟨⟨y,hu x.val x.property _ hy⟩,induce_adj.mpr hy⟩

theorem price_half [Fintype α] (h : Needs G T k) (hne : ∀ x ∈ T, ∃ y, G.Adj x y) :
    2*k ≤ Fintype.card α := by
  classical
  have hf := residual h ∅ ∅ (by
    intro x hx
    obtain ⟨y,hy⟩ := hne x hx
    exact .inr ⟨notMem_empty _,y,notMem_empty _,hy⟩)
  simpa using hf

theorem split_lower [Fintype α] (h : Needs G T k) (U : Set α) :
    ∃ r s, k = r+s ∧ Needs (G.induce U) (targets T U) r ∧
      Needs (G.induce Uᶜ) (targets T Uᶜ) s := by
  classical
  let F := (univ : Finset (Finset ↥U)).filter fun S => ∀ x ∈ targets T U,
    x ∈ S ∨ ∃ y ∈ S, (G.induce U).Adj x y
  have he : univ ∈ F := mem_filter.mpr ⟨mem_univ _,fun x _ => .inl (mem_univ _)⟩
  obtain ⟨A,ha,hm⟩ := exists_min_image F card ⟨univ,he⟩
  refine ⟨min k A.card,k - A.card,by omega,?_,?_⟩
  · exact fun B hB => (min_le_right _ _).trans (hm _ (mem_filter.mpr ⟨mem_univ _,hB⟩))
  intro B hB
  have hl : k ≤ (A.image Subtype.val ∪ B.image Subtype.val).card := by
    apply h
    intro x hx
    by_cases hu : x ∈ U
    · rcases (mem_filter.mp ha).2 ⟨x,hu⟩ hx with hm|⟨u,hu,ha⟩
      · exact .inl (mem_union_left _ (mem_image_of_mem Subtype.val hm))
      · exact .inr ⟨u.val,mem_union_left _ (mem_image_of_mem _ hu),induce_adj.mp ha⟩
    · rcases hB ⟨x,hu⟩ hx with hm|⟨u,hu,ha⟩
      · exact .inl (mem_union_right _ (mem_image_of_mem Subtype.val hm))
      · exact .inr ⟨u.val,mem_union_right _ (mem_image_of_mem _ hu),induce_adj.mp ha⟩
  have hb : k ≤ A.card + B.card :=
    hl.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  omega

theorem Gives.combine {r s : ℕ} {U : Set α} (hu : Closed G U)
    (h1 : Gives (G.induce U) (targets T U) r)
    (h2 : Gives (G.induce Uᶜ) (targets T Uᶜ) s) : Gives G T (r+s) := by
  classical
  intro β H W hw
  have take {A : Set α} {l : ℕ} [DecidablePred (· ∈ A)] (hA : Closed G A)
      (h : Gives (G.induce A) (targets T A) l) :
      ∃ C : β → Finset (Fin l), (∀ y, (C y).card ≤ ((W y).filter (· ∈ A)).card) ∧
        ∀ y i, i ∈ C y ∨ ∃ z, H.Adj y z ∧ i ∈ C z := by
    let D y := (W y).subtype (· ∈ A)
    obtain ⟨C,hc,hC⟩ := h H D (by
      intro y x hx
      rcases hw y x.val hx with hm|⟨v,hv,ha⟩|⟨z,hz,hm⟩
      · exact .inl (mem_subtype.mpr hm)
      · exact .inr (.inl ⟨⟨v,hA _ x.property _ ha⟩,mem_subtype.mpr hv,induce_adj.mpr ha⟩)
      · exact .inr (.inr ⟨z,hz,mem_subtype.mpr hm⟩))
    exact ⟨C,fun y => by simpa only [D,card_subtype] using hc y,hC⟩
  obtain ⟨A,ha,hA⟩ := take hu h1
  obtain ⟨B,hb,hB⟩ := take hu.compl h2
  let f : Fin r → Fin (r+s) := fun i => finSumFinEquiv (.inl i)
  let g : Fin s → Fin (r+s) := fun i => finSumFinEquiv (.inr i)
  let C y := (A y).image f ∪ (B y).image g
  have ca (y i) (hi : i ∈ A y) : f i ∈ C y := mem_union_left _ (mem_image_of_mem f hi)
  have cb (y i) (hi : i ∈ B y) : g i ∈ C y := mem_union_right _ (mem_image_of_mem g hi)
  refine ⟨C,fun y => ?_,fun y i => ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans (ha y))
      (card_image_le.trans (hb y))).trans ?_)
    exact (card_filter_add_card_filter_not (s := W y) (fun x => x ∈ U)).le
  · obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i =>
      rcases hA y i with hi|⟨z,hz,hi⟩
      · exact .inl (ca y i hi)
      · exact .inr ⟨z,hz,ca z i hi⟩
    | inr i =>
      rcases hB y i with hi|⟨z,hz,hi⟩
      · exact .inl (cb y i hi)
      · exact .inr ⟨z,hz,cb z i hi⟩

/-- The order bound has additive slack at most one. Splitting along a
closed set preserves it on both parts because each part has nonnegative
slack. No connectedness assumption on either graph is needed. -/
theorem project_half [Fintype α] (h : Needs G T k) (hn : Fintype.card α ≤ 2*k+1)
    (hne : ∀ x ∈ T, ∃ y, G.Adj x y)
    (ht : ∀ {X : Type} [Fintype X] (F : SimpleGraph X), Lower F 3 → Projects F 3) :
    Gives G T k := by
  classical
  suffices ∀ n, ∀ (X : Type) [Fintype X] (F : SimpleGraph X) (A : Set X) (r : ℕ),
      Fintype.card X < n → Needs F A r → Fintype.card X ≤ 2*r+1 →
      (∀ x ∈ A, ∃ y, F.Adj x y) → Gives F A r from
    fun {_} H W hw => this _ α G T k (Nat.lt_succ_self _) h hn hne H W hw
  intro n
  induction n with
  | zero => intro X _ F A r hs; omega
  | succ n ih =>
    intro X _ F A r hs hA hsize hne β H W hw
    by_cases he : Nonempty X
    case neg =>
      have hs' : Fintype.card X = 0 := by
        by_contra! hn'
        exact he (Fintype.card_pos_iff.mp (by omega))
      have := price_half hA hne
      have hr : r = 0 := by omega
      subst r
      exact ⟨fun _ => ∅,fun _ => by simp,fun _ i => Fin.elim0 i⟩
    by_cases hc : F.Connected
    · exact connected_projection hc hA hsize hne (ht F) H W hw
    obtain ⟨x⟩ := he
    have hn : ¬ ∀ y, F.Reachable x y :=
      fun hall => hc ((SimpleGraph.connected_iff_exists_forall_reachable F).mpr ⟨x,hall⟩)
    push Not at hn
    obtain ⟨y,hy⟩ := hn
    let U : Set X := {v | F.Reachable x v}
    have hcl : Closed F U := fun v hv w ha => SimpleGraph.Reachable.trans hv ha.reachable
    have hU : Fintype.card ↥U < Fintype.card X :=
      Fintype.card_subtype_lt (show y ∉ U from hy)
    have hV : Fintype.card ↥(Uᶜ : Set X) < Fintype.card X :=
      Fintype.card_subtype_lt (show x ∉ Uᶜ from fun h => h SimpleGraph.Reachable.rfl)
    have hu : Fintype.card ↥(Uᶜ : Set X) = Fintype.card X - Fintype.card ↥U :=
      Fintype.card_subtype_compl (· ∈ U)
    obtain ⟨p,q,hpq,hp,hq⟩ := split_lower hA U
    have n1 := part_neigh hcl hne
    have n2 := part_neigh hcl.compl hne
    have bp := price_half hp n1
    have bq := price_half hq n2
    subst r
    apply Gives.combine (r := p) (s := q) hcl _ _ H W hw
    · exact ih _ _ _ _ (by omega) hp (by omega) n1
    · exact ih _ _ _ _ (by omega) hq (by omega) n2

/-- Main projection theorem for arbitrary target rows. -/
theorem half [Fintype α] (h : Needs G T k) (hn : Fintype.card α ≤ 2*k+1)
    (hne : ∀ x ∈ T, ∃ y, G.Adj x y) : Gives G T k := by
  intro β H W hw
  exact project_half h hn hne (fun F => three F) H W hw

theorem half_full [Fintype α] (h : Lower G k) (hn : Fintype.card α ≤ 2*k+1)
    (hne : ∀ x, ∃ y, G.Adj x y) : Projects G k := by
  intro β H W hw
  have hl : Needs G Set.univ k := fun S hs => h S fun x => hs x (Set.mem_univ _)
  exact half hl hn (fun x _ => hne x) H W (fun y x _ => hw y x)

end Relative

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
theorem paint [Fintype α] {k : ℕ} (G : SimpleGraph α) (H : SimpleGraph β)
    (R : Set α) (hk : 0 < k) (hp : Gives G R k)
    (D : Set (α × β)) (T : Set β)
    (hd : ∀ x ∈ R, ∀ y, y ∈ T → (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) :
    ∃ f : α × β → Fin k, ∀ i y, y ∈ T →
      ∃ p ∈ D, f p = i ∧ (p.2 = y ∨ H.Adj y p.2) := by
  classical
  let W : Option β → Finset α := fun z => match z with
    | none => univ
    | some y => univ.filter fun x => (x,y) ∈ D
  have hm (x : α) (y : β) : x ∈ W (some y) ↔ (x,y) ∈ D := by simp [W]
  have hv (z : Option β) (x : α) (hx : x ∈ R) : x ∈ W z ∨ (∃ u ∈ W z, G.Adj x u) ∨
      ∃ v, (added H T).Adj z v ∧ x ∈ W v := by
    cases z with
    | none => exact .inl (mem_univ _)
    | some y =>
      by_cases hy : y ∈ T
      · rcases hd x hx y hy with h|⟨⟨u,v⟩,he,ha⟩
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
theorem cover_bound [Fintype α] {k : ℕ} (G : SimpleGraph α) (H : SimpleGraph β) (R : Set α) (hp : Gives G R k)
    (D : Finset (α × β)) (T : Set β)
    (hd : ∀ x ∈ R, ∀ y, y ∈ T → (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p)
    (b : ℕ) (hb : ∀ S : Finset β, (∀ z ∈ S, ∃ x, (x,z) ∈ D) →
      (∀ y ∈ T, y ∈ S ∨ ∃ z ∈ S, H.Adj y z) → b ≤ S.card) :
    k * b ≤ D.card := by
  classical
  by_cases hk : 0 < k
  · obtain ⟨f,hf⟩ := paint G H R hk hp (D : Set (α × β)) T hd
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



/-- Let D cover the rectangle R × T. Assign one color to each of
its points so that each color projects to a cover of T in H. -/
theorem rectangle [Fintype α] {k : ℕ} (G : SimpleGraph α) (H : SimpleGraph β)
    (R : Set α) (T : Set β) (hk : 0 < k) (hr : Needs G R k)
    (hn : Fintype.card α ≤ 2*k+1) (hne : ∀ x ∈ R, ∃ y, G.Adj x y)
    (D : Set (α × β))
    (hd : ∀ x ∈ R, ∀ y, y ∈ T → (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) :
    ∃ f : α × β → Fin k, ∀ i y, y ∈ T →
      ∃ p ∈ D, f p = i ∧ (p.2 = y ∨ H.Adj y p.2) :=
  paint G H R hk (half hr hn hne) D T hd

theorem product_bound [Fintype α] {k b : ℕ} (G : SimpleGraph α) (H : SimpleGraph β)
    (R : Set α) (T : Set β) (hr : Needs G R k) (ht : Needs H T b)
    (hn : Fintype.card α ≤ 2*k+1) (hne : ∀ x ∈ R, ∃ y, G.Adj x y)
    (D : Finset (α × β))
    (hd : ∀ x ∈ R, ∀ y, y ∈ T → (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) :
    k * b ≤ D.card :=
  cover_bound G H R (half hr hn hne) D T hd b (fun S _ => ht S)

theorem vizing [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
    (hn : Fintype.card α ≤ 2*G.dominationNumber+1) (hne : ∀ x, ∃ y, G.Adj x y) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D,hD,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hc]
  apply product_bound G H Set.univ Set.univ _ _ hn (fun x _ => hne x) D
    (fun x _ y _ => hD (x,y))
  · exact fun S hs => dominationNumber_le_of_isDominating G S (fun x => hs x (Set.mem_univ x))
  · exact fun S hs => dominationNumber_le_of_isDominating H S (fun y => hs y (Set.mem_univ y))

/-- All thresholds through order ten, and every threshold other
than four through order eleven. -/
theorem finite_order [Fintype α] {G : SimpleGraph α} {k : ℕ}
    (hn : Fintype.card α ≤ 10 ∨ (Fintype.card α ≤ 11 ∧ k ≠ 4)) (h : Lower G k) :
    Projects G k := by
  classical
  induction k generalizing α with
  | zero => exact empty G
  | succ k ih =>
    by_cases hk : k+1 ≤ 3
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl|rfl|rfl
      · exact one G h
      · exact two G h
      · exact three G h
    by_cases he : ∀ x, ∃ y, G.Adj x y
    · by_cases hs : Fintype.card α ≤ 2*(k+1)+1
      · exact half_full h hs he
      have hc : Fintype.card α = 10 := by omega
      have hk' : k = 3 := by omega
      subst k
      intro H W hw
      exact GraphBits.colors G H hc h he W hw
    push Not at he
    obtain ⟨a,ha⟩ := he
    refine isolate a ha h ?_
    intro sub
    have hlt : Fintype.card ↥({x | x ≠ a} : Set α) < Fintype.card α :=
      Fintype.card_subtype_lt (show a ∉ ({x | x ≠ a} : Set α) from fun h => h rfl)
    intro X F W hw
    exact ih (.inl (by omega)) sub F W hw

theorem finite_bound [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
    (hn : Fintype.card α ≤ 10 ∨ (Fintype.card α ≤ 11 ∧ G.dominationNumber ≠ 4)) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  have hp : Projects G G.dominationNumber := by
    intro X F W hw
    exact finite_order hn (G := G)
      (fun S hS => dominationNumber_le_of_isDominating G S hS) F W hw
  have hg : Gives G Set.univ G.dominationNumber := by
    intro X F W hw
    exact hp F W fun y x => hw y x (Set.mem_univ _)
  obtain ⟨D,hD,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hc]
  apply cover_bound G H Set.univ hg D Set.univ (fun x _ y _ => hD (x,y))
  exact fun S _ hS => dominationNumber_le_of_isDominating H S (fun y => hS y (Set.mem_univ y))

end ProjectColors

open SimpleGraph Finset

namespace LocalDomination

variable {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}

/-- Observe a selected vertex for each vertex of a small test graph.
Only neighbors of an observed vertex have restrictions. Edges elsewhere
can even join different tests. -/
structure Test (G : SimpleGraph α) where
  V : Type
  finite : Fintype V
  Q : SimpleGraph V
  active : α → Bool
  observe : V → α
  send : α → V
  self : ∀ u, active (observe u) = true ∧ send (observe u) = u
  near : ∀ u x, G.Adj (observe u) x →
    active x = true ∧ (u = send x ∨ Q.Adj u (send x))

def Test.order (T : Test G) := @Fintype.card T.V T.finite

def Test.part (T : Test G) (D : Finset (α × β)) : Finset (α × β) :=
  D.filter fun z => T.active z.1

def Test.map (T : Test G) (z : α × β) : T.V × β := (T.send z.1, z.2)

def Test.whole (G : SimpleGraph α) [Fintype α] : Test G where
  V := α
  finite := inferInstance
  Q := G
  active := fun _ => true
  observe := id
  send := id
  self := fun _ => ⟨rfl,rfl⟩
  near := fun _ _ h => ⟨rfl,.inr h⟩

theorem Test.dominates (T : Test G) (D : Finset (α × β))
    (hD : (G □ H).IsDominating D) [DecidableEq T.V] [DecidableEq β] :
    (T.Q □ H).IsDominating ((T.part D).image T.map) := by
  have mem (a : α) (b : β) (d : (a,b) ∈ D) (ha : T.active a = true) :
      (T.send a, b) ∈ (T.part D).image T.map :=
    mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨d,ha⟩,rfl⟩
  rintro ⟨u,v⟩
  obtain ⟨used,back⟩ := T.self u
  rcases hD (T.observe u, v) with h|⟨⟨a,b⟩,d,e⟩
  · exact .inl (by simpa only [Finset.mem_coe, back] using mem (T.observe u) v h used)
  rcases boxProd_adj.mp e with ⟨ha,he⟩|⟨hb,he⟩
  · change v = b at he
    subst b
    obtain ⟨use,heq|hedge⟩ := T.near u a ha
    · exact .inl (by simpa only [Finset.mem_coe, ← heq] using mem a v d use)
    · exact .inr ⟨(T.send a,v),mem a v d use,boxProd_adj.mpr (.inl ⟨hedge,rfl⟩)⟩
  · change T.observe u = a at he
    subst a
    exact .inr ⟨(T.send (T.observe u),b),mem _ _ d used,
      boxProd_adj.mpr (.inr ⟨hb,back.symm⟩)⟩

/-- A local test gives a lower bound after all collisions have been removed. -/
theorem Test.projected (T : Test G) (D : Finset (α × β)) (hD : (G □ H).IsDominating D)
    [DecidableEq T.V] [DecidableEq β]
    (good : T.Q.dominationNumber * H.dominationNumber ≤ (T.Q □ H).dominationNumber) :
    T.Q.dominationNumber * H.dominationNumber ≤ ((T.part D).image T.map).card :=
  good.trans (dominationNumber_le_of_isDominating _ _ (T.dominates D hD))

theorem Test.bound (T : Test G) (D : Finset (α × β)) (hD : (G □ H).IsDominating D)
    (good : T.Q.dominationNumber * H.dominationNumber ≤ (T.Q □ H).dominationNumber) :
    T.Q.dominationNumber * H.dominationNumber ≤ (T.part D).card := by
  classical
  exact (T.projected D hD good).trans card_image_le

theorem Test.no_collisions (T : Test G) (D : Finset (α × β))
    (hD : (G □ H).IsDominating D)
    (good : T.Q.dominationNumber * H.dominationNumber ≤ (T.Q □ H).dominationNumber)
    (tight : (T.part D).card ≤ T.Q.dominationNumber * H.dominationNumber) :
    Set.InjOn T.map (↑(T.part D) : Set (α × β)) := by
  classical
  exact card_image_iff.mp (le_antisymm card_image_le (tight.trans (T.projected D hD good)))

variable {ι : Type*}

def load (S : Finset ι) (T : ι → Test G) (w : ι → ℕ) (x : α) :=
  ∑ i ∈ S, if (T i).active x then w i else 0

theorem incidence (S : Finset ι) (T : ι → Test G) (w : ι → ℕ) (D : Finset (α × β)) :
    ∑ i ∈ S, w i * ((T i).part D).card = ∑ z ∈ D, load S T w z.1 := by
  unfold load
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Test.part, card_filter, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split <;> simp

theorem accounting (S : Finset ι) (T : ι → Test G) (w : ι → ℕ)
    (D : Finset (α × β)) (hD : (G □ H).IsDominating D)
    (good : ∀ i ∈ S, (T i).Q.dominationNumber * H.dominationNumber ≤
      ((T i).Q □ H).dominationNumber) (q : ℕ) (cap : ∀ x, load S T w x ≤ q) :
    (∑ i ∈ S, w i * (T i).Q.dominationNumber) * H.dominationNumber +
      (∑ i ∈ S, w i * (((T i).part D).card -
        (T i).Q.dominationNumber * H.dominationNumber)) +
      (∑ z ∈ D, (q - load S T w z.1)) = q * D.card := by
  rw [sum_mul, ← sum_add_distrib]
  have e : ∑ i ∈ S, (w i * (T i).Q.dominationNumber * H.dominationNumber +
      w i * (((T i).part D).card - (T i).Q.dominationNumber * H.dominationNumber)) =
      ∑ i ∈ S, w i * ((T i).part D).card := by
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.add_sub_of_le ((T i).bound D hD (good i hi))]
  rw [e, incidence, ← sum_add_distrib]
  calc
    _ = ∑ _z ∈ D, q := sum_congr rfl fun z _ => Nat.add_sub_of_le (cap z.1)
    _ = q * D.card := by simp [Nat.mul_comm]


/-- Packing with integer numerators and a common positive denominator.
No disjointness of the selected neighborhoods is required. -/
theorem packing [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
    (S : Finset ι) (T : ι → Test G) (w : ι → ℕ)
    (good : ∀ i ∈ S, (T i).Q.dominationNumber * H.dominationNumber ≤
      ((T i).Q □ H).dominationNumber)
    (q : ℕ) (pos : 0 < q) (cap : ∀ x, load S T w x ≤ q)
    (rich : q * G.dominationNumber ≤ ∑ i ∈ S, w i * (T i).Q.dominationNumber) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D,hD,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hc]
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc]
  have h := Nat.mul_le_mul_right H.dominationNumber rich
  have e := accounting S T w D hD good q cap
  omega

/-- Equality forces all used vertices to be saturated, and each
positive test to see a minimum dominating set without collisions. -/
theorem rigidity (S : Finset ι) (T : ι → Test G) (w : ι → ℕ)
    (D : Finset (α × β)) (hD : (G □ H).IsDominating D)
    (good : ∀ i ∈ S, (T i).Q.dominationNumber * H.dominationNumber ≤
      ((T i).Q □ H).dominationNumber)
    (q : ℕ) (cap : ∀ x, load S T w x ≤ q)
    (rich : q * G.dominationNumber ≤ ∑ i ∈ S, w i * (T i).Q.dominationNumber)
    (tight : D.card ≤ G.dominationNumber * H.dominationNumber) :
    (∀ z ∈ D, load S T w z.1 = q) ∧
      ∀ i ∈ S, 0 < w i →
        Set.InjOn (T i).map (↑((T i).part D) : Set (α × β)) ∧
        ((T i).part D).card = ((T i).Q □ H).dominationNumber ∧
        ((T i).Q □ H).dominationNumber = (T i).Q.dominationNumber * H.dominationNumber := by
  classical
  have e := accounting S T w D hD good q cap
  have h := Nat.mul_le_mul_right H.dominationNumber rich
  have h' := Nat.mul_le_mul_left q tight
  rw [← Nat.mul_assoc] at h'
  constructor
  · have hz : ∑ z ∈ D, (q - load S T w z.1) = 0 := by omega
    intro z hz'
    exact le_antisymm (cap z.1) (Nat.sub_eq_zero_iff_le.mp (sum_eq_zero_iff.mp hz z hz'))
  have hz : ∑ i ∈ S, w i * (((T i).part D).card -
      (T i).Q.dominationNumber * H.dominationNumber) = 0 := by omega
  intro i hi hw
  have hs := (mul_eq_zero.mp (sum_eq_zero_iff.mp hz i hi)).resolve_left hw.ne'
  have hc := Nat.sub_eq_zero_iff_le.mp hs
  have hl := (dominationNumber_le_of_isDominating _ _ ((T i).dominates D hD)).trans card_image_le
  exact ⟨(T i).no_collisions D hD (good i hi) hc,le_antisymm (hc.trans (good i hi)) hl,
    le_antisymm (hl.trans hc) (good i hi)⟩

/-- A collection of tests whose active sets partition the vertices and
whose observed rows realize the exact closed neighborhoods of their
respective test graphs. Hidden edges can be arbitrary. -/
structure Atlas (G : SimpleGraph α) (ι : Type*) where
  S : Finset ι
  T : ι → Test G
  owns : ∀ x, ∃! i, i ∈ S ∧ (T i).active x = true
  back : ∀ i ∈ S, ∀ x, (T i).active x = true → ∀ u,
    ((T i).send x = u ∨ (T i).Q.Adj ((T i).send x) u) →
    x = (T i).observe u ∨ G.Adj x ((T i).observe u)

theorem Atlas.unit (A : Atlas G ι) (x : α) :
    load A.S A.T (fun _ => 1) x = 1 := by
  obtain ⟨i,⟨hi,act⟩,unique⟩ := A.owns x
  unfold load
  rw [sum_eq_single_of_mem i hi]
  · simp [act]
  intro j hj ne
  exact if_neg (fun ha => ne (unique j ⟨hj,ha⟩))

theorem Atlas.upper (A : Atlas G ι) :
    G.dominationNumber ≤ ∑ i ∈ A.S, (A.T i).Q.dominationNumber := by
  classical
  have cover (i : ι) : ∃ D : Finset α,
      D.card ≤ (A.T i).Q.dominationNumber ∧ (i ∈ A.S →
      ∀ x, (A.T i).active x = true → x ∈ D ∨ ∃ y ∈ D, G.Adj x y) := by
    let _ : Fintype (A.T i).V := (A.T i).finite
    obtain ⟨U,hU,hc⟩ := exists_isNDominatingSet_dominationNumber (A.T i).Q
    refine ⟨U.image (A.T i).observe,card_image_le.trans hc.le,?_⟩
    intro hi x act
    have aux (u : (A.T i).V) (hu : u ∈ U)
        (he : (A.T i).send x = u ∨ (A.T i).Q.Adj ((A.T i).send x) u) :
        x ∈ U.image (A.T i).observe ∨ ∃ y ∈ U.image (A.T i).observe, G.Adj x y := by
      have mem := mem_image_of_mem (A.T i).observe hu
      rcases A.back i hi x act u he with rfl|hadj
      · exact .inl mem
      · exact .inr ⟨_,mem,hadj⟩
    rcases hU ((A.T i).send x) with hit|⟨u,hu,e⟩
    · exact aux _ hit (.inl rfl)
    · exact aux _ hu (.inr e)
  choose D hD uses using cover
  apply le_trans _ (card_biUnion_le.trans (sum_le_sum (s := A.S) fun i _ => hD i))
  apply dominationNumber_le_of_isDominating
  intro x
  obtain ⟨i,⟨hi,act⟩,_⟩ := A.owns x
  rcases uses i hi x act with hit|⟨y,hy,e⟩
  · exact .inl (mem_biUnion.mpr ⟨i,hi,hit⟩)
  · exact .inr ⟨y,mem_biUnion.mpr ⟨i,hi,hy⟩,e⟩

/-- The sum of the active cardinalities is the original size. -/
theorem Atlas.count {X : Type} (A : Atlas G ι) (D : Finset X) (f : X → α) :
    ∑ i ∈ A.S, (D.filter fun z => (A.T i).active (f z)).card = D.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have e : ∀ z, (∑ i ∈ A.S, if (A.T i).active (f z) then 1 else 0) = 1 :=
    fun z => A.unit (f z)
  simp_rw [e]
  simp

/-- Exact formula for the base graph, even when there are extra edges
or when the test graphs have very different orders. -/
theorem Atlas.exact_base [Fintype α] (A : Atlas G ι) :
    G.dominationNumber = ∑ i ∈ A.S, (A.T i).Q.dominationNumber := by
  classical
  refine le_antisymm A.upper ?_
  obtain ⟨D,hD,hc⟩ := exists_isNDominatingSet_dominationNumber G
  rw [← hc, ← A.count D id]
  refine sum_le_sum fun i _ => ?_
  let T := A.T i
  let U := D.filter fun x => T.active x
  apply le_trans (b := (U.image T.send).card) _ card_image_le
  apply dominationNumber_le_of_isDominating
  intro u
  obtain ⟨act,eq⟩ := T.self u
  rcases hD (T.observe u) with hit|⟨x,mem,e⟩
  · exact .inl (mem_image.mpr ⟨_,mem_filter.mpr ⟨hit,act⟩,eq⟩)
  obtain ⟨active,rel⟩ := T.near u x e
  have hmem : T.send x ∈ U.image T.send :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem,active⟩)
  rcases rel with rfl|edge
  · exact .inl hmem
  · exact .inr ⟨_,hmem,edge⟩

/-- Strictness in any one local product is retained by the whole
graph whenever the other tests satisfy the conjecture. -/
theorem Atlas.product [Fintype α] [Fintype β] (A : Atlas G ι) (H : SimpleGraph β) :
    ∑ i ∈ A.S, ((A.T i).Q □ H).dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D,hD,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hc, ← A.count D Prod.fst]
  exact sum_le_sum fun i _ =>
    (dominationNumber_le_of_isDominating _ _ ((A.T i).dominates D hD)).trans card_image_le

theorem Atlas.transfer [Fintype α] [Fintype β] (A : Atlas G ι) (H : SimpleGraph β)
    (local_bound : ∀ i ∈ A.S, (A.T i).Q.dominationNumber * H.dominationNumber ≤
      ((A.T i).Q □ H).dominationNumber) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  rw [A.exact_base, sum_mul]
  exact (sum_le_sum local_bound).trans (A.product H)

def single [Fintype α] (G : SimpleGraph α) : Atlas G Unit where
  S := {()}
  T := fun _ => Test.whole G
  owns := fun _ => ⟨(),⟨mem_singleton_self (),rfl⟩,fun _ _ => Subsingleton.elim _ _⟩
  back := fun _ _ _ _ _ h => h

variable {I V : Type}

/-- For each index take one copy of Q and one extra vertex for
each of its vertices. The extra vertices induce an arbitrary graph K
across all indices. Each original vertex sees the copies of its
entire closed neighborhood among the extras. -/
def expand (Q : SimpleGraph V) (K : SimpleGraph (I × V)) :
    SimpleGraph (I × V × Bool) where
  Adj x y := x ≠ y ∧ (if x.2.2 = true ∧ y.2.2 = true then
    K.Adj (x.1,x.2.1) (y.1,y.2.1)
    else x.1 = y.1 ∧ (x.2.1 = y.2.1 ∨ Q.Adj x.2.1 y.2.1))
  symm := by
    constructor
    rintro x y ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    split at h <;> rename_i t
    · rw [if_pos t.symm]
      exact h.symm
    · rw [if_neg (fun h => t h.symm)]
      exact ⟨h.1.symm,h.2.imp Eq.symm Adj.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def cell [DecidableEq I] [Fintype V] (Q : SimpleGraph V) (K : SimpleGraph (I × V))
    (i : I) : Test (expand Q K) where
  V := V
  finite := inferInstance
  Q := Q
  active := fun x => decide (x.1 = i)
  send := fun x => x.2.1
  observe := fun u => (i,u,false)
  self := by simp
  near := by
    intro u x h
    have rel : i = x.1 ∧ (u = x.2.1 ∨ Q.Adj u x.2.1) := by
      simpa using h.2
    exact ⟨decide_eq_true rel.1.symm,rel.2⟩

def layers [Fintype I] [DecidableEq I] [Fintype V] (Q : SimpleGraph V)
    (K : SimpleGraph (I × V)) : Atlas (expand Q K) I where
  S := univ
  T := cell Q K
  owns := by
    intro x
    exact ⟨x.1,⟨mem_univ _,decide_eq_true rfl⟩,fun i hi => (of_decide_eq_true hi.2).symm⟩
  back := by
    intro i _ x act u rel
    by_cases he : x = (i,u,false)
    · exact .inl he
    refine .inr ⟨he,?_⟩
    change (if x.2.2 = true ∧ false = true then K.Adj (x.1,x.2.1) (i,u) else
      x.1 = i ∧ (x.2.1 = u ∨ Q.Adj x.2.1 u))
    rw [if_neg (fun h => Bool.false_ne_true h.2)]
    exact ⟨of_decide_eq_true act,rel⟩

theorem expansion_size [Fintype I] [Fintype V] (Q : SimpleGraph V)
    (K : SimpleGraph (I × V)) :
    (expand Q K).dominationNumber = Fintype.card I * Q.dominationNumber := by
  classical
  simpa [layers,cell] using (layers Q K).exact_base

theorem expansion_product [Fintype I] [Fintype V] [Fintype β] (Q : SimpleGraph V)
    (K : SimpleGraph (I × V)) (H : SimpleGraph β) :
    Fintype.card I * (Q □ H).dominationNumber ≤ (expand Q K □ H).dominationNumber := by
  classical
  simpa [layers,cell] using (layers Q K).product H

theorem connected (Q : SimpleGraph V) (K : SimpleGraph (I × V)) (h : K.Connected) :
    (expand Q K).Connected := by
  let f : K →g expand Q K :=
    { toFun := fun x => (x.1,x.2,true)
      map_rel' := by
        intro x y he
        refine ⟨fun hxy => he.ne ?_,?_⟩
        · exact congrArg (fun p : I × V × Bool => (p.1,p.2.1)) hxy
        · simpa using he }
  let _ : Nonempty (I × V × Bool) := h.nonempty.map f
  have step (x : I × V × Bool) : (expand Q K).Reachable x (f (x.1,x.2.1)) := by
    obtain ⟨i,u,_|_⟩ := x
    · apply Adj.reachable
      change (expand Q K).Adj (i,u,false) (i,u,true)
      exact ⟨by simp,by simp⟩
    · exact Reachable.refl _
  constructor
  intro x y
  exact (step x).trans (((h _ _).map f).trans (step y).symm)

/-- There is no bound on the order of the entire graph, its connected
components or its partner. It suffices for the local tests to be small. -/
theorem Atlas.small [Fintype α] [Fintype β] (A : Atlas G ι) (H : SimpleGraph β)
    (sizes : ∀ i ∈ A.S, (A.T i).order ≤ 10 ∨
      ((A.T i).order ≤ 11 ∧ (A.T i).Q.dominationNumber ≠ 4)) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  apply A.transfer H
  intro i hi
  let _ : Fintype (A.T i).V := (A.T i).finite
  exact ProjectColors.finite_bound (A.T i).Q H (sizes i hi)

theorem expanded [Fintype I] [Fintype V] [Fintype β] (Q : SimpleGraph V)
    (K : SimpleGraph (I × V)) (H : SimpleGraph β)
    (size : Fintype.card V ≤ 10 ∨ (Fintype.card V ≤ 11 ∧ Q.dominationNumber ≠ 4)) :
    (expand Q K).dominationNumber * H.dominationNumber ≤ (expand Q K □ H).dominationNumber := by
  classical
  exact (layers Q K).small H (fun _ _ => size)

end LocalDomination

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro α β _ _ _ _ G H hn _ _ _ _ _
  exact (LocalDomination.single G).small H fun _ _ => .inl hn
