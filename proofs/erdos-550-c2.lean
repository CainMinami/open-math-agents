import OMAStatements.S_erdos_550_c2
import Mathlib

/-!
Proof of erdos-550-c2.

The result is the case `m_1 = 1` of Erdős Problem 550, a theorem of P. Erdős, R. J. Faudree, C. C. Rousseau and
R. H. Schelp (attribution as in the introduction of the preprint of E. Li cited next). The general plan (stability of a critical colouring into near-cliques, then counting against the Ramsey number of the two
smallest classes) is the one of E. Li, https://arxiv.org/abs/2606.23659; the argument below is self-contained and
avoids the regularity lemma.

Write `T` for the tree, `q` for the number of classes minus one, `r = R(T, K_{1, m_2})`, and let `B` be a graph
without `T` on `q (r - 1) + 1` vertices; non-edges of `B` are called red.
1. `tree_split`, `emb`, `embE`: every tree has a vertex `z` and a union `C` of branches at `z` with
   `s ≤ |C| ≤ 2 s`; hence a vertex with many blue neighbours in a large near-clique and a few in another set of
   large minimum blue degree gives a copy of `T`.
2. `blowup` (Erdős 1964): many red `(q+1)`-cliques give a red blow-up, which contains the multipartite graph.
3. `struct`: if there are few red `(q+1)`-cliques, `B` contains `q` disjoint blue near-cliques of about `n`
   vertices, by induction on `q`: pass to the red neighbourhood of a vertex of small blue degree.
4. `fin_main`: every vertex is then almost completely red to all but one of the near-cliques (its home), or the
   red multipartite graph appears. Some home class has at least `r` vertices, so it contains a red star with `m_2`
   leaves, and this star extends through the other near-cliques.
-/

namespace OMA.H550
open SimpleGraph Finset
open scoped Classical

/-- blue neighbours of `v` in `U` -/
noncomputable def nb {V : Type} (B : SimpleGraph V) (v : V) (U : Finset V) : Finset V :=
  U.filter (fun u => B.Adj v u)

/-- red neighbours of `v` in `U` -/
noncomputable def rd {V : Type} (B : SimpleGraph V) (v : V) (U : Finset V) : Finset V :=
  U.filter (fun u => u ≠ v ∧ ¬ B.Adj v u)

theorem rooted {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (ρ : Fin n) :
    ∃ (par : Fin n → Fin n) (d : Fin n → ℕ), par ρ = ρ ∧ (∀ v, v ≠ ρ → d ρ < d v) ∧
      (∀ v, v ≠ ρ → d (par v) < d v ∧ T.Adj (par v) v) ∧
      ∀ u v, T.Adj u v → (u ≠ ρ ∧ par u = v) ∨ (v ≠ ρ ∧ par v = u) := by
  have h1 : ∀ v, v ≠ ρ → ∃ u, T.dist ρ u < T.dist ρ v ∧ T.Adj u v := by
    intro v hv
    obtain ⟨p, hp⟩ := hT.1.exists_walk_length_eq_dist v ρ
    cases p with
    | nil => exact absurd rfl hv
    | cons h q =>
      rename_i u
      refine ⟨u, ?_, h.symm⟩
      have := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      rw [SimpleGraph.dist_comm (u := ρ) (v := u), SimpleGraph.dist_comm (u := ρ) (v := v)]
      omega
  have huniq : ∀ u u' v, T.Adj u v → T.Adj u' v → T.dist ρ u < T.dist ρ v →
      T.dist ρ u' < T.dist ρ v → u = u' := by
    have key : ∀ u v, T.Adj u v → T.dist ρ u < T.dist ρ v →
        ∃ p : T.Walk ρ v, p.IsPath ∧ p.penultimate = u := by
      intro u v huv hd
      obtain ⟨p, hp⟩ := hT.1.exists_walk_length_eq_dist ρ u
      refine ⟨p.concat huv, ?_, by simp⟩
      apply SimpleGraph.Walk.isPath_of_length_eq_dist
      rw [SimpleGraph.Walk.length_concat]
      have h3 := SimpleGraph.dist_le (p.concat huv)
      rw [SimpleGraph.Walk.length_concat] at h3
      omega
    intro u u' v h h' hd hd'
    obtain ⟨p, hp, hpu⟩ := key u v h hd
    obtain ⟨p', hp', hpu'⟩ := key u' v h' hd'
    have := (hT.2.subsingleton_path ρ v).elim ⟨p, hp⟩ ⟨p', hp'⟩
    have h4 : p = p' := congrArg Subtype.val this
    rw [← hpu, ← hpu', h4]
  choose! par hpar using h1
  refine ⟨fun v => if v = ρ then ρ else par v, fun v => T.dist ρ v, by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [SimpleGraph.dist_self]
    exact hT.1.pos_dist_of_ne (Ne.symm hv)
  · intro v hv
    simp only [if_neg hv]
    exact hpar v hv
  · intro u v huv
    have hne := hT.dist_ne_of_adj ρ huv
    rcases lt_or_gt_of_ne hne with h | h
    · right
      have hv : v ≠ ρ := by
        rintro rfl
        simp at h
      refine ⟨hv, ?_⟩
      simp only [if_neg hv]
      exact huniq _ _ v (hpar v hv).2 huv (hpar v hv).1 h
    · left
      have hv : u ≠ ρ := by
        rintro rfl
        simp at h
      refine ⟨hv, ?_⟩
      simp only [if_neg hv]
      exact huniq _ _ u (hpar u hv).2 huv.symm (hpar u hv).1 h

theorem tree_split {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s + 1 ≤ n) : ∃ z, ∃ C : Finset (Fin n), z ∉ C ∧ s ≤ C.card ∧ C.card ≤ 2 * s ∧
      ∀ u v, T.Adj u v → u ∈ C → v ∈ C ∨ v = z := by
  let ρ : Fin n := ⟨0, by omega⟩
  obtain ⟨par, d, hρ, -, hpar, hadj⟩ := rooted hT ρ
  let D : Fin n → Finset (Fin n) := fun v => univ.filter (fun w => ∃ k, par^[k] w = v)
  have memD : ∀ v w, w ∈ D v ↔ ∃ k, par^[k] w = v := by intro v w; simp [D]
  have hdle : ∀ k w, d (par^[k] w) ≤ d w := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply]
      refine (ih _).trans ?_
      by_cases h : w = ρ
      · rw [h, hρ]
      · exact (hpar w h).1.le
  have hρD : D ρ = univ := by
    ext w
    simp only [memD, mem_univ, iff_true]
    have : ∀ N w, d w ≤ N → ∃ k, par^[k] w = ρ := by
      intro N
      induction N with
      | zero =>
        intro w hw
        by_cases h : w = ρ
        · exact ⟨0, h⟩
        · have := (hpar w h).1; omega
      | succ N ih =>
        intro w hw
        by_cases h : w = ρ
        · exact ⟨0, h⟩
        · obtain ⟨k, hk⟩ := ih (par w) (by have := (hpar w h).1; omega)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    exact this _ w le_rfl
  have hne : (univ.filter (fun z => s + 1 ≤ (D z).card)).Nonempty :=
    ⟨ρ, by simp [hρD]; exact hs⟩
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image _ d hne
  simp only [mem_filter, mem_univ, true_and] at hz hzmax
  let K : Finset (Fin n) := univ.filter (fun c => c ≠ ρ ∧ par c = z)
  have hKsmall : ∀ c ∈ K, (D c).card ≤ s := by
    intro c hc
    simp only [K, mem_filter, mem_univ, true_and] at hc
    by_contra hcon
    have h1 := hzmax c (by omega)
    have h2 := (hpar c hc.1).1
    rw [hc.2] at h2
    omega
  have hKunion : D z ⊆ insert z (K.biUnion D) := by
    intro w hw
    rw [memD] at hw
    have hmin := Nat.find_spec hw
    set k := Nat.find hw with hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hmin
      simp at hmin
      simp [hmin]
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [mem_insert]
      right
      rw [mem_biUnion]
      refine ⟨par^[k'] w, ?_, (memD _ _).2 ⟨k', rfl⟩⟩
      have h3 : par (par^[k'] w) = z := by
        have h7 := Function.iterate_succ_apply' par k' w
        rw [Nat.succ_eq_add_one, ← hk', hmin] at h7
        exact h7.symm
      simp only [K, mem_filter, mem_univ, true_and]
      refine ⟨?_, h3⟩
      intro h4
      have h5 : par^[k'] w = z := by rw [h4, ← h3, h4, hρ]
      exact Nat.find_min hw (m := k') (by omega) h5
  have hKcard : s ≤ (K.biUnion D).card := by
    have := (card_le_card hKunion).trans (card_insert_le _ _)
    omega
  have hex : ∃ L : Finset (Fin n), L ⊆ K ∧ s ≤ (L.biUnion D).card := ⟨K, subset_rfl, hKcard⟩
  obtain ⟨L, hLmem, hLmin⟩ := Finset.exists_min_image
    (K.powerset.filter (fun L => s ≤ (L.biUnion D).card)) Finset.card
    ⟨K, by simp [hKcard]⟩
  simp only [mem_filter, mem_powerset] at hLmem hLmin
  refine ⟨z, L.biUnion D, ?_, hLmem.2, ?_, ?_⟩
  · intro hzC
    rw [mem_biUnion] at hzC
    obtain ⟨c, hc, hzc⟩ := hzC
    have hcK := hLmem.1 hc
    simp only [K, mem_filter, mem_univ, true_and] at hcK
    obtain ⟨k, hk⟩ := (memD _ _).1 hzc
    have h1 := hdle k z
    rw [hk] at h1
    have h2 := (hpar c hcK.1).1
    rw [hcK.2] at h2
    omega
  · have hLne : L.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hLmem.2
      rw [h] at this
      simp at this
      omega
    obtain ⟨c, hc⟩ := hLne
    have h1 : ((L.erase c).biUnion D).card < s := by
      by_contra hcon
      have := hLmin (L.erase c) ⟨(erase_subset _ _).trans hLmem.1, by omega⟩
      have h3 := card_erase_lt_of_mem hc
      omega
    have h2 : L.biUnion D ⊆ (L.erase c).biUnion D ∪ D c := by
      intro w hw
      rw [mem_biUnion] at hw
      obtain ⟨c', hc', hw'⟩ := hw
      by_cases h : c' = c
      · rw [mem_union]; right; rw [← h]; exact hw'
      · rw [mem_union]; left; exact mem_biUnion.2 ⟨c', mem_erase.2 ⟨h, hc'⟩, hw'⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := hKsmall c (hLmem.1 hc)
    omega
  · intro u v huv hu
    rw [mem_biUnion] at hu
    obtain ⟨c, hc, huc⟩ := hu
    have hcK := hLmem.1 hc
    simp only [K, mem_filter, mem_univ, true_and] at hcK
    obtain ⟨k, hk⟩ := (memD _ _).1 huc
    rcases hadj u v huv with ⟨hu1, hu2⟩ | ⟨hv1, hv2⟩
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk
        simp at hk
        right
        rw [← hu2, hk, hcK.2]
      · left
        refine mem_biUnion.2 ⟨c, hc, (memD _ _).2 ⟨k - 1, ?_⟩⟩
        rw [← hu2, ← Function.iterate_succ_apply]
        rw [show (k - 1).succ = k by omega]
        exact hk
    · left
      refine mem_biUnion.2 ⟨c, hc, (memD _ _).2 ⟨k + 1, ?_⟩⟩
      rw [Function.iterate_succ_apply, hv2]
      exact hk

theorem emb {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (z : Fin n) {V : Type}
    (B : SimpleGraph V) (A : Fin n → Finset V) (hz : (A z).Nonempty)
    (h : ∀ u v, T.Adj u v → v ≠ z → ∀ p ∈ A u,
      (univ.filter (fun w => w ≠ v ∧ ¬ Disjoint (A w) (A v))).card < (nb B p (A v)).card) :
    T.IsContained B := by
  obtain ⟨par, d, hρ, hdz, hpar, hadj⟩ := rooted hT z
  have key : ∀ k, ∀ S : Finset (Fin n), S.card = k → (∀ v ∈ S, v ≠ z → par v ∈ S) →
      ∃ f : Fin n → V, Set.InjOn f S ∧ (∀ v ∈ S, f v ∈ A v) ∧
        ∀ v ∈ S, v ≠ z → B.Adj (f (par v)) (f v) := by
    intro k
    induction k with
    | zero =>
      intro S hS _
      rw [card_eq_zero] at hS
      subst hS
      exact ⟨fun _ => hz.choose, by simp, by simp, by simp⟩
    | succ k ih =>
      intro S hS hcl
      have hSne : S.Nonempty := card_pos.1 (by omega)
      obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image S d hSne
      by_cases hvz : v = z
      · have hSz : S = {z} := by
          ext w
          rw [mem_singleton]
          constructor
          · intro hw
            by_contra hwz
            have h1 := hvmax w hw
            have h2 := hdz w hwz
            rw [hvz] at h1
            omega
          · intro hw; rw [hw, ← hvz]; exact hv
        subst hSz
        exact ⟨fun _ => hz.choose, by simp, by
          intro v hv; rw [mem_singleton] at hv; rw [hv]; exact hz.choose_spec, by
          intro v hv hv'; rw [mem_singleton] at hv; exact absurd hv hv'⟩
      · obtain ⟨f, hf1, hf2, hf3⟩ := ih (S.erase v) (by rw [card_erase_of_mem hv]; omega) (by
          intro u hu huz
          rw [mem_erase] at hu ⊢
          refine ⟨?_, hcl u hu.2 huz⟩
          intro hpv
          have h1 := (hpar u huz).1
          have h2 := hvmax u hu.2
          rw [hpv] at h1
          omega)
        have hpv : par v ∈ S.erase v := by
          rw [mem_erase]
          refine ⟨?_, hcl v hv hvz⟩
          intro h1
          have := (hpar v hvz).1
          rw [h1] at this
          omega
        have hcnt := h (par v) v (hpar v hvz).2 hvz (f (par v)) (hf2 _ hpv)
        have hex : ∃ y ∈ nb B (f (par v)) (A v),
            y ∉ (univ.filter (fun w => w ≠ v ∧ ¬ Disjoint (A w) (A v))).image f := by
          by_contra hcon
          push Not at hcon
          have h1 := card_le_card (show nb B (f (par v)) (A v) ⊆ _ from hcon)
          have h2 := h1.trans card_image_le
          omega
        obtain ⟨y, hy1, hy2⟩ := hex
        simp only [nb, mem_filter] at hy1
        have hyf : ∀ u ∈ S.erase v, f u ≠ y := by
          intro u hu huy
          apply hy2
          rw [mem_image]
          refine ⟨u, ?_, huy⟩
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨(mem_erase.1 hu).1, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨y, huy ▸ hf2 u hu, hy1.1⟩
        refine ⟨Function.update f v y, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          by_cases h1 : a = v <;> by_cases h2 : b = v
          · rw [h1, h2]
          · subst h1
            rw [Function.update_self, Function.update_of_ne h2] at hab
            exact absurd hab.symm (hyf b (mem_erase.2 ⟨h2, hb⟩))
          · subst h2
            rw [Function.update_self, Function.update_of_ne h1] at hab
            exact absurd hab (hyf a (mem_erase.2 ⟨h1, ha⟩))
          · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hab
            exact hf1 (mem_coe.2 (mem_erase.2 ⟨h1, ha⟩)) (mem_coe.2 (mem_erase.2 ⟨h2, hb⟩)) hab
        · intro a ha
          by_cases h1 : a = v
          · subst h1; rw [Function.update_self]; exact hy1.1
          · rw [Function.update_of_ne h1]; exact hf2 a (mem_erase.2 ⟨h1, ha⟩)
        · intro a ha haz
          by_cases h1 : a = v
          · subst h1
            rw [Function.update_self, Function.update_of_ne (mem_erase.1 hpv).1]
            exact hy1.2
          · have h3 : par a ≠ v := by
              intro hpa
              have h4 := (hpar a haz).1
              have h5 := hvmax a ha
              rw [hpa] at h4
              omega
            rw [Function.update_of_ne h1, Function.update_of_ne h3]
            exact hf3 a (mem_erase.2 ⟨h1, ha⟩) haz
  obtain ⟨f, hf1, -, hf3⟩ := key _ univ rfl (by simp)
  have hinj : Function.Injective f := fun a b hab => hf1 (by simp) (by simp) hab
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro u v huv
  rw [comap_adj]
  rcases hadj u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hf3 u (mem_univ _) h1
    rw [h2] at this
    exact this.symm
  · have := hf3 v (mem_univ _) h1
    rw [h2] at this
    exact this

theorem embE {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {V : Type}
    (B : SimpleGraph V) (s : ℕ) (x : V) (P Q : Finset V) (hPQ : Disjoint P Q)
    (hxQ : x ∉ Q) (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n)
    (hQ : ∀ p, p = x ∨ p ∈ Q → 2 * s ≤ (nb B p Q).card)
    (hP : ∀ p, p = x ∨ p ∈ P → n ≤ (nb B p P).card + s) : T.IsContained B := by
  obtain ⟨z, C, hzC, hC1, hC2, hC⟩ := tree_split hT s hs1 hsn
  let A : Fin n → Finset V := fun v => if v = z then {x} else if v ∈ C then Q else P
  have hAz : A z = {x} := by simp [A]
  have hAC : ∀ v ∈ C, A v = Q := by
    intro v hv
    have : v ≠ z := by rintro rfl; exact hzC hv
    simp [A, this, hv]
  have hAP : ∀ v, v ≠ z → v ∉ C → A v = P := by
    intro v h1 h2
    simp [A, h1, h2]
  refine emb hT z B A (by rw [hAz]; simp) ?_
  intro u v huv hvz p hp
  by_cases hv : v ∈ C
  · rw [hAC v hv]
    have hpQ : p = x ∨ p ∈ Q := by
      rcases hC v u huv.symm hv with h | h
      · rw [hAC u h] at hp; exact Or.inr hp
      · rw [h, hAz, mem_singleton] at hp; exact Or.inl hp
    refine lt_of_lt_of_le ?_ (hQ p hpQ)
    have hsub : (univ.filter (fun w => w ≠ v ∧ ¬ Disjoint (A w) Q)) ⊆ C.erase v := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [mem_erase]
      refine ⟨hw.1, ?_⟩
      by_contra hwC
      apply hw.2
      by_cases hwz : w = z
      · rw [hwz, hAz]; simpa using hxQ
      · rw [hAP w hwz hwC]; exact hPQ
    have h1 := card_le_card hsub
    have h2 := card_erase_lt_of_mem hv
    omega
  · rw [hAP v hvz hv]
    have huC : u ∉ C := by
      intro hu
      rcases hC u v huv hu with h | h
      · exact hv h
      · exact hvz h
    have hpP : p = x ∨ p ∈ P := by
      by_cases huz : u = z
      · rw [huz, hAz, mem_singleton] at hp; exact Or.inl hp
      · rw [hAP u huz huC] at hp; exact Or.inr hp
    have h3 := hP p hpP
    have hsub : (univ.filter (fun w => w ≠ v ∧ ¬ Disjoint (A w) P)) ⊆ (univ \ C).erase v := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [mem_erase, mem_sdiff]
      refine ⟨hw.1, mem_univ _, ?_⟩
      intro hwC
      apply hw.2
      rw [hAC w hwC]; exact hPQ.symm
    have h1 := card_le_card hsub
    have h2 := card_erase_lt_of_mem (show v ∈ univ \ C by simp [hv])
    have h4 : (univ \ C).card = n - C.card := by
      rw [card_sdiff_of_subset (subset_univ _)]; simp
    have h5 : C.card ≤ n := by simpa using card_le_univ C
    omega

theorem embMin {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {V : Type}
    (B : SimpleGraph V) (S : Finset V) (hS : S.Nonempty)
    (h : ∀ p ∈ S, n ≤ (nb B p S).card) : T.IsContained B := by
  have hn : 0 < n := by
    have := hT.1.nonempty
    exact Fin.pos this.some
  refine emb hT ⟨0, hn⟩ B (fun _ => S) hS ?_
  intro u v _ _ p hp
  refine lt_of_lt_of_le ?_ (h p hp)
  have h1 : (univ.filter (fun w : Fin n => w ≠ v ∧ ¬ Disjoint S S)) ⊆ univ.erase v := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp [hw.1]
  have h2 := card_le_card h1
  have h3 := card_erase_lt_of_mem (mem_univ v)
  simp only [card_univ, Fintype.card_fin] at h3
  omega

theorem nb_rd {V : Type} (B : SimpleGraph V) (v : V) (U : Finset V) :
    U.card ≤ (nb B v U).card + (rd B v U).card + 1 := by
  have h : U ⊆ insert v (nb B v U ∪ rd B v U) := by
    intro u hu
    simp only [nb, rd, mem_insert, mem_union, mem_filter, hu, true_and]
    tauto
  have h1 := (card_le_card h).trans (card_insert_le _ _)
  have h2 := card_union_le (nb B v U) (rd B v U)
  omega

theorem nb_mono {V : Type} (B : SimpleGraph V) (v : V) {U U' : Finset V} (h : U ⊆ U') :
    (nb B v U).card ≤ (nb B v U').card := card_le_card (filter_subset_filter _ h)

theorem rd_mono {V : Type} (B : SimpleGraph V) (v : V) {U U' : Finset V} (h : U ⊆ U') :
    (rd B v U).card ≤ (rd B v U').card := card_le_card (filter_subset_filter _ h)

theorem nb_erase_self {V : Type} (B : SimpleGraph V) (v : V) (U : Finset V) :
    nb B v (U.erase v) = nb B v U := by
  ext u
  simp only [nb, mem_filter, mem_erase]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.ne', h1⟩, h2⟩

theorem nb_erase {V : Type} (B : SimpleGraph V) (v x : V) (U : Finset V) :
    (nb B v U).card ≤ (nb B v (U.erase x)).card + 1 := by
  have h : nb B v U ⊆ insert x (nb B v (U.erase x)) := by
    intro u hu
    simp only [nb, mem_insert, mem_filter, mem_erase] at hu ⊢
    tauto
  exact (card_le_card h).trans (card_insert_le _ _)

/-- ordered red cliques with `j` vertices in `U`, as lists -/
noncomputable def Tup {V : Type} (B : SimpleGraph V) : ℕ → Finset V → Finset (List V)
  | 0, _ => {[]}
  | j + 1, U => U.biUnion (fun v => (Tup B j (rd B v U)).image (List.cons v))

theorem Tup_succ_card {V : Type} (B : SimpleGraph V) (j : ℕ) (U : Finset V) :
    (Tup B (j + 1) U).card = ∑ v ∈ U, (Tup B j (rd B v U)).card := by
  rw [Tup, card_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    exact card_image_of_injective _ (List.cons_injective)
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, h3⟩ := h2
    simp at h3
    exact hvw h3.1.symm

theorem Tup_mem {V : Type} (B : SimpleGraph V) (j : ℕ) : ∀ (U U' : Finset V) (l : List V),
    l ∈ Tup B j U → (∀ x ∈ l, x ∈ U') → l ∈ Tup B j U' := by
  induction j with
  | zero => intro U U' l h _; simpa [Tup] using h
  | succ j ih =>
    intro U U' l h hl
    simp only [Tup, mem_biUnion, mem_image] at h ⊢
    obtain ⟨v, hv, l', hl', rfl⟩ := h
    have hsub : ∀ j (U : Finset V) (l : List V), l ∈ Tup B j U → ∀ x ∈ l, x ∈ U := by
      intro j
      induction j with
      | zero => intro U l h x hx; simp [Tup] at h; simp [h] at hx
      | succ j ih =>
        intro U l h x hx
        simp only [Tup, mem_biUnion, mem_image] at h
        obtain ⟨v, hv, l', hl', rfl⟩ := h
        rcases List.mem_cons.1 hx with h1 | h1
        · rw [h1]; exact hv
        · exact (mem_filter.1 (ih _ _ hl' x h1)).1
    refine ⟨v, hl v (by simp), l', ih _ _ l' hl' ?_, rfl⟩
    intro x hx
    have h1 := hsub _ _ _ hl' x hx
    simp only [rd, mem_filter] at h1 ⊢
    exact ⟨hl x (by simp [hx]), h1.2⟩

theorem Tup_sub {V : Type} (B : SimpleGraph V) (j : ℕ) : ∀ (U : Finset V) (l : List V),
    l ∈ Tup B j U → ∀ x ∈ l, x ∈ U := by
  induction j with
  | zero => intro U l h x hx; simp [Tup] at h; simp [h] at hx
  | succ j ih =>
    intro U l h x hx
    simp only [Tup, mem_biUnion, mem_image] at h
    obtain ⟨v, hv, l', hl', rfl⟩ := h
    rcases List.mem_cons.1 hx with h1 | h1
    · rw [h1]; exact hv
    · exact (mem_filter.1 (ih _ _ hl' x h1)).1

theorem Tup_mono {V : Type} (B : SimpleGraph V) (j : ℕ) {U U' : Finset V} (h : U ⊆ U') :
    Tup B j U ⊆ Tup B j U' :=
  fun l hl => Tup_mem B j U U' l hl (fun x hx => h (Tup_sub B j U l hl x hx))

theorem Tup_card_le {V : Type} (B : SimpleGraph V) (j N : ℕ) : ∀ (U : Finset V), U.card ≤ N →
    (Tup B j U).card ≤ N ^ j := by
  induction j with
  | zero => intro U _; simp [Tup]
  | succ j ih =>
    intro U hU
    rw [Tup_succ_card]
    calc ∑ v ∈ U, (Tup B j (rd B v U)).card ≤ ∑ v ∈ U, N ^ j :=
          sum_le_sum fun v _ => ih _ ((card_le_card (filter_subset _ _)).trans hU)
      _ = U.card * N ^ j := by simp
      _ ≤ N * N ^ j := Nat.mul_le_mul_right _ hU
      _ = N ^ (j + 1) := by ring

theorem blowup (M : ℕ) (j : ℕ) : ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ (V : Type) (B : SimpleGraph V)
    (U : Finset V) (N : ℕ), n₀ ≤ N → U.card ≤ N → c * (N : ℝ) ^ j ≤ ((Tup B j U).card : ℝ) →
    ∃ G : Fin j → Finset V, (∀ i, G i ⊆ U ∧ (G i).card = M) ∧
      ∀ i i', i ≠ i' → ∀ x ∈ G i, ∀ y ∈ G i', x ≠ y ∧ ¬ B.Adj x y := by
  induction j with
  | zero => intro c _; exact ⟨0, fun V B U N _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ j ih =>
    intro c hc
    obtain ⟨L, hL⟩ := exists_nat_gt (4 * M / c)
    have hL0 : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
    have hLM : 4 * (M : ℝ) < L * c := by rwa [div_lt_iff₀ hc] at hL
    obtain ⟨n₁, hn₁⟩ := ih (c / (8 * 2 ^ L)) (by positivity)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * L / c)
    refine ⟨max (max n₁ n₂) 1, ?_⟩
    intro V B U N hN hUN hcnt
    have hN1 : n₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : n₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN3 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN3
    have hNj : (0 : ℝ) < (N : ℝ) ^ j := by positivity
    have hNL : 2 * (L : ℝ) < N * c := by
      have : 2 * (L : ℝ) / c < N := lt_of_lt_of_le hn₂ (by exact_mod_cast hN2)
      rwa [div_lt_iff₀ hc] at this
    rw [Tup_succ_card] at hcnt
    push_cast at hcnt
    let H : Finset V := U.filter (fun v => c / 2 * (N : ℝ) ^ j ≤ ((Tup B j (rd B v U)).card : ℝ))
    have hHc : (L : ℝ) ≤ H.card := by
      have h1 : ∑ v ∈ U, ((Tup B j (rd B v U)).card : ℝ) ≤
          ∑ v ∈ U, ((if v ∈ H then (N : ℝ) ^ j else 0) + c / 2 * (N : ℝ) ^ j) := by
        refine sum_le_sum fun v hv => ?_
        have h0 : ((Tup B j (rd B v U)).card : ℝ) ≤ (N : ℝ) ^ j := by
          exact_mod_cast Tup_card_le B j N _ ((card_le_card (filter_subset _ _)).trans hUN)
        by_cases h : v ∈ H
        · rw [if_pos h]; have : 0 ≤ c / 2 * (N : ℝ) ^ j := by positivity
          linarith
        · rw [if_neg h]
          have : ¬ (c / 2 * (N : ℝ) ^ j ≤ ((Tup B j (rd B v U)).card : ℝ)) := by
            intro h2; exact h (mem_filter.2 ⟨hv, h2⟩)
          linarith [not_le.1 this]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at h1
      have h2 : (U.filter (fun v => v ∈ H)) = H := by
        ext v; simp only [mem_filter, H]; tauto
      rw [h2] at h1
      have h3 : (U.card : ℝ) * (c / 2 * (N : ℝ) ^ j) ≤ N * (c / 2 * (N : ℝ) ^ j) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hUN
      have h4 : c * (N : ℝ) ^ (j + 1) = (c * N) * (N : ℝ) ^ j := by ring
      have h5 : (c * N / 2) * (N : ℝ) ^ j ≤ H.card * (N : ℝ) ^ j := by nlinarith
      have h6 := le_of_mul_le_mul_right h5 hNj
      linarith
    obtain ⟨S, hSH, hSc⟩ := Finset.exists_subset_card_eq (show L ≤ H.card by exact_mod_cast hHc)
    have hSU : S ⊆ U := hSH.trans (filter_subset _ _)
    let US : Finset V → Finset V := fun S' => U.filter (fun u => ∀ v ∈ S', u ≠ v ∧ ¬ B.Adj v u)
    have hex : ∃ S' ∈ powersetCard M S,
        c / (8 * 2 ^ L) * (N : ℝ) ^ j ≤ ((Tup B j (US S')).card : ℝ) := by
      by_contra hcon
      push Not at hcon
      let Y := Tup B j U
      let Sl : List V → Finset V := fun l => S.filter (fun v => l ∈ Tup B j (rd B v U))
      have hswap : ∑ l ∈ Y, (Sl l).card = ∑ v ∈ S, (Tup B j (rd B v U)).card := by
        have h1 : ∀ v ∈ S, (Tup B j (rd B v U)).card =
            ∑ l ∈ Y, if l ∈ Tup B j (rd B v U) then 1 else 0 := by
          intro v _
          rw [← card_filter]
          congr 1
          ext l
          simp only [mem_filter, Y]
          constructor
          · intro h; exact ⟨Tup_mono B j (filter_subset _ _) h, h⟩
          · exact fun h => h.2
        rw [sum_congr rfl h1, sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← card_filter]
      have hlow : (L : ℝ) * (c / 2 * (N : ℝ) ^ j) ≤ ((∑ l ∈ Y, (Sl l).card : ℕ) : ℝ) := by
        rw [hswap]
        push_cast
        calc (L : ℝ) * (c / 2 * (N : ℝ) ^ j) = ∑ v ∈ S, (c / 2 * (N : ℝ) ^ j) := by
              rw [sum_const, nsmul_eq_mul, hSc]
          _ ≤ _ := sum_le_sum fun v hv => (mem_filter.1 (hSH hv)).2
      let Yb := Y.filter (fun l => M ≤ (Sl l).card)
      have hYb : (Yb.card : ℝ) ≤ 2 ^ L * (c / (8 * 2 ^ L) * (N : ℝ) ^ j) := by
        have h1 : Yb ⊆ (powersetCard M S).biUnion (fun S' => Tup B j (US S')) := by
          intro l hl
          simp only [Yb, mem_filter] at hl
          obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq hl.2
          refine mem_biUnion.2 ⟨S', mem_powersetCard.2 ⟨hS'.trans (filter_subset _ _), hS'c⟩, ?_⟩
          refine Tup_mem B j U _ l hl.1 ?_
          intro x hx
          refine mem_filter.2 ⟨Tup_sub B j U l hl.1 x hx, ?_⟩
          intro v hv
          have h2 := (mem_filter.1 (hS' hv)).2
          exact (mem_filter.1 (Tup_sub B j _ l h2 x hx)).2
        have h2 := (card_le_card h1).trans card_biUnion_le
        have h3 : (Yb.card : ℝ) ≤ ∑ S' ∈ powersetCard M S, ((Tup B j (US S')).card : ℝ) := by
          exact_mod_cast h2
        refine h3.trans ((sum_le_sum fun S' hS' => (hcon S' hS').le).trans ?_)
        rw [sum_const, nsmul_eq_mul, card_powersetCard, hSc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.choose_le_two_pow L M
      have hup : ((∑ l ∈ Y, (Sl l).card : ℕ) : ℝ) ≤ L * Yb.card + M * (N : ℝ) ^ j := by
        have h1 : ∑ l ∈ Y, (Sl l).card ≤ ∑ l ∈ Y, ((if M ≤ (Sl l).card then L else 0) + M) := by
          refine sum_le_sum fun l _ => ?_
          split_ifs with h
          · have : (Sl l).card ≤ S.card := card_le_card (filter_subset _ _)
            omega
          · omega
        rw [sum_add_distrib, sum_const, ← sum_filter, sum_const] at h1
        have h2 : Y.card ≤ N ^ j := Tup_card_le B j N U hUN
        have h3 : ∑ l ∈ Y, (Sl l).card ≤ L * Yb.card + M * N ^ j := by
          refine h1.trans ?_
          simp only [smul_eq_mul]
          have := Nat.mul_le_mul_right M h2
          have h5 : (Y.filter (fun l => M ≤ (Sl l).card)).card = Yb.card := rfl
          rw [h5]
          nlinarith
        exact_mod_cast h3
      have h7 : (2 : ℝ) ^ L * (c / (8 * 2 ^ L) * (N : ℝ) ^ j) = c / 8 * (N : ℝ) ^ j := by
        have : (2 : ℝ) ^ L ≠ 0 := by positivity
        field_simp
      rw [h7] at hYb
      have h8 : (L : ℝ) * (c / 2 * (N : ℝ) ^ j) ≤ L * (c / 8 * (N : ℝ) ^ j) + M * (N : ℝ) ^ j := by
        have := mul_le_mul_of_nonneg_left hYb hL0.le
        linarith
      have h9 : ((L : ℝ) * c / 2) * (N : ℝ) ^ j ≤ (L * c / 8 + M) * (N : ℝ) ^ j := by
        nlinarith
      have h10 := le_of_mul_le_mul_right h9 hNj
      have h11 : 0 < (L : ℝ) * c := by positivity
      linarith
    obtain ⟨S', hS', hS'c⟩ := hex
    rw [mem_powersetCard] at hS'
    obtain ⟨G, hG1, hG2⟩ := hn₁ V B (US S') N hN1
      ((card_le_card (filter_subset _ _)).trans hUN) hS'c
    have hGr : ∀ i, ∀ x ∈ S', ∀ y ∈ G i, x ≠ y ∧ ¬ B.Adj x y := by
      intro i x hx y hy
      have := (mem_filter.1 ((hG1 i).1 hy)).2 x hx
      exact ⟨this.1.symm, this.2⟩
    refine ⟨Fin.cons S' G, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨hS'.1.trans hSU, hS'.2⟩
      · simp only [Fin.cons_succ]
        exact ⟨(hG1 i).1.trans (filter_subset _ _), (hG1 i).2⟩
    · intro i i'
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
      · intro h; exact absurd rfl h
      · intro _ x hx y hy
        simp only [Fin.cons_zero, Fin.cons_succ] at hx hy
        exact hGr i' x hx y hy
      · intro _ x hx y hy
        simp only [Fin.cons_zero, Fin.cons_succ] at hx hy
        have := hGr i y hy x hx
        exact ⟨this.1.symm, fun h => this.2 h.symm⟩
      · intro h x hx y hy
        simp only [Fin.cons_succ] at hx hy
        exact hG2 i i' (fun h' => h (by rw [h'])) x hx y hy

theorem dense_sub {V : Type} (B : SimpleGraph V) (Z : Finset V) (s' : ℕ)
    (hno : ∀ Q ⊆ Z, Q.Nonempty → ∃ v ∈ Q, (nb B v Q).card < s') (t : ℕ) (ht : 4 * (s' + 1) ≤ t) :
    ∀ j U, U ⊆ Z → t * 4 ^ j ≤ U.card → t ^ j ≤ (Tup B j U).card := by
  intro j
  induction j with
  | zero => intro U _ _; simp [Tup]
  | succ j ih =>
    intro U hU hc
    have h4 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hc' : 4 * (t * 4 ^ j) ≤ U.card := by rw [pow_succ] at hc; linarith
    have htt : t ≤ t * 4 ^ j := Nat.le_mul_of_pos_right _ h4
    let G := U.filter (fun v => U.card ≤ 4 * (rd B v U).card)
    have hG : U.card ≤ 2 * G.card := by
      by_contra hcon
      have h1 : (U \ G).card + G.card = U.card := by
        exact card_sdiff_add_card_eq_card (filter_subset _ _)
      obtain ⟨v, hv, hvn⟩ := hno (U \ G) (sdiff_subset.trans hU) (card_pos.1 (by omega))
      have h2 := nb_rd B v (U \ G)
      have h3 := rd_mono B v (show U \ G ⊆ U from sdiff_subset)
      have h5 : ¬ (U.card ≤ 4 * (rd B v U).card) := by
        intro h6
        rw [mem_sdiff] at hv
        exact hv.2 (mem_filter.2 ⟨hv.1, h6⟩)
      omega
    rw [Tup_succ_card]
    calc t ^ (j + 1) = t * t ^ j := by ring
      _ ≤ G.card * t ^ j := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ v ∈ G, t ^ j := by simp
      _ ≤ ∑ v ∈ G, (Tup B j (rd B v U)).card := by
          refine sum_le_sum fun v hv => ih _ ((filter_subset _ _).trans hU) ?_
          have := (mem_filter.1 hv).2
          omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem lower_count {V ι : Type} (B : SimpleGraph V) (W : ι → Finset V) (D c : ℕ)
    (hcross : ∀ i i', i ≠ i' → ∀ w ∈ W i, (nb B w (W i')).card ≤ D)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i')) : ∀ (I : Finset ι) (U : Finset V),
      (∀ i ∈ I, c + D * I.card ≤ (U ∩ W i).card) → c ^ I.card ≤ (Tup B I.card U).card := by
  intro I
  induction I using Finset.induction_on with
  | empty => intro U _; simp [Tup]
  | insert i₀ I hi₀ ih =>
    intro U hU
    rw [card_insert_of_notMem hi₀] at hU ⊢
    rw [Tup_succ_card]
    calc c ^ (I.card + 1) = c * c ^ I.card := by ring
      _ ≤ (U ∩ W i₀).card * c ^ I.card := by
          apply Nat.mul_le_mul_right
          have := hU i₀ (mem_insert_self _ _)
          exact le_trans (Nat.le_add_right _ _) this
      _ = ∑ v ∈ U ∩ W i₀, c ^ I.card := by simp
      _ ≤ ∑ v ∈ U ∩ W i₀, (Tup B I.card (rd B v U)).card := by
          refine sum_le_sum fun v hv => ih _ ?_
          intro i hi
          have hne : i₀ ≠ i := by rintro rfl; exact hi₀ hi
          rw [mem_inter] at hv
          have h1 := hU i (mem_insert_of_mem hi)
          have h2 := hcross i₀ i hne v hv.2
          have h3 : U ∩ W i ⊆ (rd B v U ∩ W i) ∪ nb B v (W i) := by
            intro u hu
            rw [mem_inter] at hu
            simp only [mem_union, mem_inter, rd, nb, mem_filter, hu.1, hu.2, true_and, and_true]
            have h4 : u ≠ v := by
              rintro rfl
              exact Finset.disjoint_left.1 (hdisj i₀ i hne) hv.2 hu.2
            tauto
          have h5 := (card_le_card h3).trans (card_union_le _ _)
          have h6 : D * (I.card + 1) = D * I.card + D := by ring
          omega
      _ ≤ _ := sum_le_sum_of_subset inter_subset_left

theorem greedy {V ι : Type} (B : SimpleGraph V) (W : ι → Finset V) (D M : ℕ)
    (hcross : ∀ i i', i ≠ i' → ∀ w ∈ W i, (nb B w (W i')).card ≤ D)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i')) : ∀ (I : Finset ι) (W' : ι → Finset V),
      (∀ i ∈ I, W' i ⊆ W i) → (∀ i ∈ I, M + M * D * I.card ≤ (W' i).card) →
      ∃ G : ι → Finset V, (∀ i ∈ I, G i ⊆ W' i ∧ (G i).card = M) ∧
        ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → ∀ x ∈ G i, ∀ y ∈ G i', x ≠ y ∧ ¬ B.Adj x y := by
  intro I
  induction I using Finset.induction_on with
  | empty => intro W' _ _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert i₀ I hi₀ ih =>
    intro W' hsub hcard
    rw [card_insert_of_notMem hi₀] at hcard
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq
      (le_trans (Nat.le_add_right _ _) (hcard i₀ (mem_insert_self _ _)))
    have hne : ∀ i ∈ I, i₀ ≠ i := by rintro i hi rfl; exact hi₀ hi
    obtain ⟨G, hG1, hG2⟩ := ih (fun i => W' i \ S.biUnion (fun w => nb B w (W i)))
      (fun i hi => sdiff_subset.trans (hsub i (mem_insert_of_mem hi))) (by
        intro i hi
        have h1 := hcard i (mem_insert_of_mem hi)
        have h2 : (S.biUnion (fun w => nb B w (W i))).card ≤ M * D := by
          refine card_biUnion_le.trans ?_
          refine (sum_le_sum fun w hw => hcross i₀ i (hne i hi) w
            (hsub i₀ (mem_insert_self _ _) (hS hw))).trans ?_
          simp [hSc]
        have h3 := le_card_sdiff (S.biUnion (fun w => nb B w (W i))) (W' i)
        have h6 : M * D * (I.card + 1) = M * D * I.card + M * D := by ring
        have h7 : (W' i).card ≤ (W' i \ S.biUnion (fun w => nb B w (W i))).card +
          (S.biUnion (fun w => nb B w (W i))).card := by omega
        show M + M * D * I.card ≤ (W' i \ S.biUnion (fun w => nb B w (W i))).card
        omega)
    have hSr : ∀ i ∈ I, ∀ x ∈ S, ∀ y ∈ G i, x ≠ y ∧ ¬ B.Adj x y := by
      intro i hi x hx y hy
      have h1 := (hG1 i hi).1 hy
      rw [mem_sdiff] at h1
      have hyW := hsub i (mem_insert_of_mem hi) h1.1
      have hxW := hsub i₀ (mem_insert_self _ _) (hS hx)
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact Finset.disjoint_left.1 (hdisj i₀ i (hne i hi)) hxW hyW
      · intro hadj
        exact h1.2 (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hyW, hadj⟩⟩)
    refine ⟨Function.update G i₀ S, ?_, ?_⟩
    · intro i hi
      by_cases h : i = i₀
      · subst h; rw [Function.update_self]; exact ⟨hS, hSc⟩
      · rw [Function.update_of_ne h]
        have := hG1 i ((mem_insert.1 hi).resolve_left h)
        exact ⟨this.1.trans sdiff_subset, this.2⟩
    · intro i hi i' hi' hii x hx y hy
      by_cases h : i = i₀
      · subst h
        have h' : i' ≠ i := hii.symm
        rw [Function.update_self] at hx
        rw [Function.update_of_ne h'] at hy
        exact hSr i' ((mem_insert.1 hi').resolve_left h') x hx y hy
      · rw [Function.update_of_ne h] at hx
        by_cases h' : i' = i₀
        · subst h'
          rw [Function.update_self] at hy
          have := hSr i ((mem_insert.1 hi).resolve_left h) y hy x hx
          exact ⟨this.1.symm, fun h => this.2 h.symm⟩
        · rw [Function.update_of_ne h'] at hy
          exact hG2 i ((mem_insert.1 hi).resolve_left h) i' ((mem_insert.1 hi').resolve_left h')
            hii x hx y hy

/-- A vertex that is almost completely blue to one near-clique has few blue neighbours in any
other near-clique. -/
theorem homeL {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {V : Type}
    (B : SimpleGraph V) (hB : ¬ T.IsContained B) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 40)
    (hn : 1 ≤ γ * n) (W₁ W₂ : Finset V) (hd : Disjoint W₁ W₂)
    (h1 : (1 - γ) * n ≤ W₁.card) (h2 : (1 - γ) * n ≤ W₂.card)
    (hc1 : ∀ w ∈ W₁, (W₁.card : ℝ) ≤ (nb B w W₁).card + γ * n)
    (hc2 : ∀ w ∈ W₂, (W₂.card : ℝ) ≤ (nb B w W₂).card + γ * n)
    (x : V) (hx : (W₁.card : ℝ) ≤ (nb B x W₁).card + γ * n) :
    ((nb B x W₂).card : ℝ) ≤ 20 * γ * n := by
  by_contra hcon
  push Not at hcon
  apply hB
  have hs1 := Nat.le_ceil (3 * γ * n)
  have hs2 := Nat.ceil_lt_add_one (show 0 ≤ 3 * γ * n by positivity)
  set s := ⌈3 * γ * n⌉₊ with hs
  have hn40 : (40 : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hγn : γ * n ≤ n / 40 := by nlinarith
  refine embE hT B s x (W₁.erase x) (W₂.erase x) ?_ (by simp) ?_ ?_ ?_ ?_
  · exact hd.mono (erase_subset _ _) (erase_subset _ _)
  · have : (1 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  · have : (s : ℝ) + 1 ≤ n := by linarith
    exact_mod_cast this
  · rintro p (hp | hp)
    · subst hp
      rw [nb_erase_self]
      have : (2 : ℝ) * s ≤ (nb B p W₂).card := by linarith
      exact_mod_cast this
    · have h3 := hc2 p (mem_erase.1 hp).2
      have h4 : ((nb B p W₂).card : ℝ) ≤ (nb B p (W₂.erase x)).card + 1 := by
        exact_mod_cast nb_erase B p x W₂
      have : (2 : ℝ) * s ≤ (nb B p (W₂.erase x)).card := by linarith
      exact_mod_cast this
  · rintro p (hp | hp)
    · subst hp
      rw [nb_erase_self]
      have : (n : ℝ) ≤ (nb B p W₁).card + s := by linarith
      exact_mod_cast this
    · have h3 := hc1 p (mem_erase.1 hp).2
      have h4 : ((nb B p W₁).card : ℝ) ≤ (nb B p (W₁.erase x)).card + 1 := by
        exact_mod_cast nb_erase B p x W₁
      have : (n : ℝ) ≤ (nb B p (W₁.erase x)).card + s := by linarith
      exact_mod_cast this

/-- Few vertices outside a near-clique `W` have many blue neighbours in `W`. -/
theorem fewZ (j : ℕ) {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {V : Type}
    (B : SimpleGraph V) (hB : ¬ T.IsContained B) (γ δ ζ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 40)
    (hn : 1 ≤ γ * n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ) (hγζ : 400 * 4 ^ j * γ ≤ ζ * δ)
    (W Z : Finset V) (hd : Disjoint W Z)
    (h1 : (1 - γ) * n ≤ W.card) (h1' : (W.card : ℝ) ≤ 2 * n)
    (hc1 : ∀ w ∈ W, (W.card : ℝ) ≤ (nb B w W).card + γ * n)
    (hZ : ∀ z ∈ Z, δ * n ≤ (nb B z W).card) (hZc : ζ * n ≤ Z.card) :
    (ζ / (2 * 4 ^ j)) ^ j * (n : ℝ) ^ j ≤ (Tup B j Z).card := by
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [this] at hn
    norm_num at hn
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have h41 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hs1 := Nat.le_ceil (16 * γ * n / δ)
  have hs2 := Nat.ceil_lt_add_one (show 0 ≤ 16 * γ * n / δ by positivity)
  set s' := ⌈16 * γ * n / δ⌉₊ with hs'
  have ht1 := Nat.floor_le (show 0 ≤ ζ * n / 4 ^ j by positivity)
  have ht2 := Nat.lt_floor_add_one (ζ * n / 4 ^ j)
  set t := ⌊ζ * n / 4 ^ j⌋₊ with ht
  have hkey : 400 * (γ * n / δ) ≤ ζ * n / 4 ^ j := by
    rw [le_div_iff₀ h4, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hδ]
    nlinarith
  have hgd : 1 ≤ γ * n / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hs16 : 16 * γ * n / δ = 16 * (γ * n / δ) := by ring
  rw [hs16] at hs1 hs2
  by_cases hno : ∀ Q ⊆ Z, Q.Nonempty → ∃ v ∈ Q, (nb B v Q).card < s'
  · have hts : 4 * (s' + 1) ≤ t := by
      have : (4 : ℝ) * (s' + 1) ≤ t := by linarith
      exact_mod_cast this
    have htZ : t * 4 ^ j ≤ Z.card := by
      have : (t : ℝ) * 4 ^ j ≤ Z.card := by
        have := mul_le_mul_of_nonneg_right ht1 h4.le
        rw [div_mul_cancel₀ _ h4.ne'] at this
        linarith
      exact_mod_cast this
    have h5 := dense_sub B Z s' hno t hts j Z subset_rfl htZ
    have h6 : (t : ℝ) ^ j ≤ (Tup B j Z).card := by exact_mod_cast h5
    refine le_trans ?_ h6
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : ζ / (2 * 4 ^ j) * n = (ζ * n / 4 ^ j) / 2 := by field_simp
    rw [this]
    linarith
  · exfalso
    push Not at hno
    obtain ⟨Q, hQZ, hQne, hQ⟩ := hno
    have hQc : s' ≤ Q.card := by
      obtain ⟨v, hv⟩ := hQne
      exact (hQ v hv).trans (card_le_card (filter_subset _ _))
    have hWne : W.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < W.card := by nlinarith
      exact_mod_cast this
    have hx : ∃ x ∈ W, δ / 2 * Q.card ≤ (nb B x Q).card := by
      by_contra hcon
      push Not at hcon
      have h5 : ∑ x ∈ W, (nb B x Q).card = ∑ z ∈ Q, (nb B z W).card := by
        simp only [nb, card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
        simp only [B.adj_comm]
      have h6 : ∑ x ∈ W, ((nb B x Q).card : ℝ) = ∑ z ∈ Q, ((nb B z W).card : ℝ) := by
        exact_mod_cast h5
      have h7 : ∑ x ∈ W, ((nb B x Q).card : ℝ) < ∑ x ∈ W, δ / 2 * (Q.card : ℝ) :=
        sum_lt_sum_of_nonempty hWne hcon
      have h8 : ∑ z ∈ Q, δ * (n : ℝ) ≤ ∑ z ∈ Q, ((nb B z W).card : ℝ) :=
        sum_le_sum fun z hz => hZ z (hQZ hz)
      rw [sum_const, nsmul_eq_mul] at h7 h8
      have h9 : (W.card : ℝ) * (δ / 2 * Q.card) ≤ 2 * n * (δ / 2 * Q.card) :=
        mul_le_mul_of_nonneg_right h1' (by positivity)
      nlinarith
    obtain ⟨x, hxW, hxQ⟩ := hx
    apply hB
    have hr1 := Nat.le_ceil (3 * γ * n)
    have hr2 := Nat.ceil_lt_add_one (show 0 ≤ 3 * γ * n by positivity)
    set s := ⌈3 * γ * n⌉₊ with hs
    have hγn : γ * n ≤ n / 40 := by nlinarith
    have hgd2 : γ * n ≤ γ * n / δ := by
      rw [le_div_iff₀ hδ]; nlinarith
    refine embE hT B s x (W.erase x) Q ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hd.mono_right hQZ).mono_left (erase_subset _ _)
    · intro h; exact Finset.disjoint_left.1 hd hxW (hQZ h)
    · have : (1 : ℝ) ≤ s := by linarith
      exact_mod_cast this
    · have : (s : ℝ) + 1 ≤ n := by linarith
      exact_mod_cast this
    · rintro p (hp | hp)
      · subst hp
        have h5 : (s' : ℝ) ≤ Q.card := by exact_mod_cast hQc
        have h6 : δ / 2 * (16 * (γ * n / δ)) ≤ δ / 2 * Q.card :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h7 : δ / 2 * (16 * (γ * n / δ)) = 8 * (γ * n) := by field_simp; ring
        have : (2 : ℝ) * s ≤ (nb B p Q).card := by linarith
        exact_mod_cast this
      · have h5 : (s' : ℝ) ≤ (nb B p Q).card := by exact_mod_cast hQ p hp
        have : (2 : ℝ) * s ≤ (nb B p Q).card := by linarith
        exact_mod_cast this
    · rintro p (hp | hp)
      · subst hp
        rw [nb_erase_self]
        have h3 := hc1 p hxW
        have : (n : ℝ) ≤ (nb B p W).card + s := by linarith
        exact_mod_cast this
      · have h3 := hc1 p (mem_erase.1 hp).2
        have h4 : ((nb B p W).card : ℝ) ≤ (nb B p (W.erase x)).card + 1 := by
          exact_mod_cast nb_erase B p x W
        have : (n : ℝ) ≤ (nb B p (W.erase x)).card + s := by linarith
        exact_mod_cast this

/-- The number of red edges inside `Y` is small if `Y` is nearly red to `q` near-cliques. -/
theorem fewRed {V : Type} (B : SimpleGraph V) (q : ℕ) (W : Fin q → Finset V) (D c : ℕ)
    (hcross : ∀ i i', i ≠ i' → ∀ w ∈ W i, (nb B w (W i')).card ≤ D)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (W i) (W i')) (U Y : Finset V) (hYU : Y ⊆ U)
    (hWU : ∀ i, W i ⊆ U) (hYW : ∀ i, Disjoint Y (W i)) (hY : ∀ i, ∀ y ∈ Y, (nb B y (W i)).card ≤ D)
    (hc : ∀ i, c + D * (q + 2) ≤ (W i).card) :
    (∑ y ∈ Y, (rd B y Y).card) * c ^ q ≤ (Tup B (q + 2) U).card := by
  rw [Tup_succ_card, sum_mul]
  refine le_trans (sum_le_sum fun y hy => ?_) (sum_le_sum_of_subset hYU)
  rw [Tup_succ_card]
  have hsub : rd B y Y ⊆ rd B y U := filter_subset_filter _ hYU
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y' hy' => ?_
  have hy'Y : y' ∈ Y := (mem_filter.1 hy').1
  have h := lower_count B W D c hcross hdisj univ (rd B y' (rd B y U)) (by
    intro i _
    have h1 := hY i y hy
    have h2 := hY i y' hy'Y
    have h3 : W i ⊆ (rd B y' (rd B y U) ∩ W i) ∪ (nb B y (W i) ∪ nb B y' (W i)) := by
      intro u hu
      have h4 : u ≠ y := by rintro rfl; exact Finset.disjoint_left.1 (hYW i) hy hu
      have h5 : u ≠ y' := by rintro rfl; exact Finset.disjoint_left.1 (hYW i) hy'Y hu
      simp only [mem_union, mem_inter, rd, nb, mem_filter, hu, hWU i hu, true_and, and_true]
      tauto
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have h5 := hc i
    have h6 : D * (q + 2) = D * q + D + D := by ring
    rw [card_univ, Fintype.card_fin]
    omega)
  simpa using h

theorem edge_bound (e q c N : ℕ) (η n : ℝ) (hn : 0 < n) (hc : n / 4 ≤ c) (h : e * c ^ q ≤ N)
    (hN : (N : ℝ) ≤ η * n ^ (q + 2)) : (e : ℝ) ≤ η * 4 ^ q * n ^ 2 := by
  have h1 : (e : ℝ) * (c : ℝ) ^ q ≤ η * n ^ (q + 2) := by
    refine le_trans ?_ hN
    exact_mod_cast h
  have h2 : (n / 4) ^ q ≤ (c : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hc q
  have h3 : (e : ℝ) * (n / 4) ^ q ≤ η * n ^ (q + 2) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have h4 : η * n ^ (q + 2) = (η * 4 ^ q * n ^ 2) * (n / 4) ^ q := by
    have h6 : (4 : ℝ) ^ q ≠ 0 := by positivity
    rw [div_pow, pow_add]
    field_simp
  rw [h4] at h3
  exact le_of_mul_le_mul_right h3 (by positivity)

theorem min4 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ x ≤ b ∧ x ≤ c ∧ x ≤ d :=
  ⟨min (min a b) (min c d), lt_min (lt_min ha hb) (lt_min hc hd),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

set_option maxHeartbeats 1000000 in
/-- Stability: a graph without the tree `T` on about `q n` vertices whose complement has few
`(q+1)`-cliques contains `q` disjoint near-cliques with about `n` vertices each. -/
theorem struct (q : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
    ∀ T : SimpleGraph (Fin n), T.IsTree → ∀ (V : Type) (B : SimpleGraph V) (U : Finset V),
      ¬ T.IsContained B → ((q : ℝ) - η) * n ≤ U.card →
      ((Tup B (q + 1) U).card : ℝ) ≤ η * (n : ℝ) ^ (q + 1) →
      ∃ W : Fin q → Finset V, (∀ i, W i ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
        (∀ i, (1 - ε) * n ≤ (W i).card) ∧
        ∀ i, ∀ w ∈ W i, ((W i).card : ℝ) ≤ (nb B w (W i)).card + ε * n := by
  induction q with
  | zero =>
    intro ε _
    exact ⟨1, one_pos, 0, fun n _ T _ V B U _ _ _ =>
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ q ih =>
    intro ε₀ hε₀
    obtain ⟨ε, hε, hεε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 :=
      ⟨min ε₀ 1, by positivity, min_le_left _ _, min_le_right _ _⟩
    have hq0 : (0 : ℝ) ≤ q := by positivity
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = ε / (4 * (q + 1)) := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (4 * (q + 3)) := ⟨_, rfl⟩
    have hζ0 : 0 < ζ := by rw [hζ]; positivity
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hδq : δ * (q + 3) = 1 / 4 := by rw [hδ]; field_simp
    have hζq : ζ * (q + 1) = ε / 4 := by rw [hζ]; field_simp
    have hδ1 : δ ≤ 1 / 12 := by nlinarith
    obtain ⟨ε', hε'0, hε'1, hε'2, hε'3, hε'4⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' * (q + 1) ≤ ε / 8 ∧
        20 * ε' ≤ δ ∧ ε' ≤ 1 / 40 ∧ 400 * 4 ^ (q + 2) * ε' ≤ ζ * δ := by
      have hp4 : (0 : ℝ) < 400 * 4 ^ (q + 2) := by positivity
      obtain ⟨x, hx0, h1, h2, h3, h4⟩ := min4 (ε / (8 * (q + 1))) (δ / 20) (1 / 40)
        (ζ * δ / (400 * 4 ^ (q + 2))) (by positivity) (by positivity) (by norm_num)
        (div_pos (mul_pos hζ0 hδ0) hp4)
      refine ⟨x, hx0, ?_, by linarith, h3, ?_⟩
      · rw [le_div_iff₀ (by positivity)] at h1
        linarith
      · rw [le_div_iff₀ hp4] at h4
        linarith
    have hε'ε : ε' ≤ ε / 8 := by nlinarith
    have hqζ : (q : ℝ) * ζ ≤ ε / 4 := by linarith
    have hqε' : (q : ℝ) * ε' ≤ ε / 8 := by linarith
    obtain ⟨η₁, hη₁, n₁, hn₁⟩ := ih ε' hε'0
    obtain ⟨θ, hθ0, hθη, hθ1⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ η₁ ∧ θ ≤ 1 :=
      ⟨min η₁ 1, by positivity, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨η, hη0, hηa, hηb, hηc, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ θ ^ 2 / 4 ∧ η ≤ ε / 8 ∧
        η * 4 ^ q ≤ ε ^ 2 / 8 ∧ η < (ζ / (2 * 4 ^ (q + 2))) ^ (q + 2) := by
      have hp4 : (0 : ℝ) < 8 * 4 ^ q := by positivity
      have hp5 : 0 < (ζ / (2 * 4 ^ (q + 2))) ^ (q + 2) :=
        pow_pos (div_pos hζ0 (by positivity)) _
      obtain ⟨x, hx0, h1, h2, h3, h4⟩ := min4 (θ ^ 2 / 4) (ε / 8) (ε ^ 2 / (8 * 4 ^ q))
        ((ζ / (2 * 4 ^ (q + 2))) ^ (q + 2) / 2) (by positivity) (by positivity)
        (div_pos (by positivity) hp4) (by linarith)
      refine ⟨x, hx0, h1, h2, ?_, by linarith⟩
      rw [le_div_iff₀ hp4] at h3
      linarith
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / ε')
    refine ⟨η, hη0, max n₁ n₂, ?_⟩
    intro n hn T hT V B U hB hU hcnt
    have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
    have hε'n : 1 ≤ ε' * n := by
      have h1 : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
      have h2 : 1 / ε' < n := by linarith
      rw [div_lt_iff₀ hε'0] at h2
      linarith
    have hn40 : (40 : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hnpos : (0 : ℝ) < n := by linarith
    have hθη' : η ≤ θ / 4 := by nlinarith
    push_cast at hU
    let G : Finset V := U.filter (fun v => θ * (n : ℝ) ^ (q + 1) < ((Tup B (q + 1) (rd B v U)).card : ℝ))
    have hG : (G.card : ℝ) ≤ θ / 4 * n := by
      have h1 : (G.card : ℝ) * (θ * (n : ℝ) ^ (q + 1)) ≤ η * (n : ℝ) ^ (q + 1 + 1) := by
        refine le_trans ?_ hcnt
        rw [Tup_succ_card]
        push_cast
        calc (G.card : ℝ) * (θ * (n : ℝ) ^ (q + 1)) = ∑ v ∈ G, θ * (n : ℝ) ^ (q + 1) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ G, ((Tup B (q + 1) (rd B v U)).card : ℝ) :=
              sum_le_sum fun v hv => (mem_filter.1 hv).2.le
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      have h2 : (G.card * θ) * (n : ℝ) ^ (q + 1) ≤ (θ ^ 2 / 4 * n) * (n : ℝ) ^ (q + 1) := by
        have h3 : η * (n : ℝ) ^ (q + 1 + 1) ≤ θ ^ 2 / 4 * (n : ℝ) ^ (q + 1 + 1) :=
          mul_le_mul_of_nonneg_right hηa (by positivity)
        have h4 : (n : ℝ) ^ (q + 1 + 1) = n * (n : ℝ) ^ (q + 1) := by ring
        rw [h4] at h1 h3
        nlinarith
      have h5 := le_of_mul_le_mul_right h2 (by positivity)
      have h6 : (G.card : ℝ) * θ ≤ (θ / 4 * n) * θ := by nlinarith
      exact le_of_mul_le_mul_right h6 hθ0
    have hUG : ((U \ G).card : ℝ) = U.card - G.card := by
      have := card_sdiff_add_card_eq_card (show G ⊆ U from filter_subset _ _)
      rw [← this]; push_cast; ring
    have hUGne : (U \ G).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < (U \ G).card := by rw [hUG]; nlinarith
      exact_mod_cast this
    obtain ⟨v, hv, hvn⟩ : ∃ v ∈ U \ G, (nb B v (U \ G)).card < n := by
      by_contra hcon
      push Not at hcon
      exact hB (embMin hT B (U \ G) hUGne hcon)
    have hv' := mem_sdiff.1 hv
    have hvG : ((Tup B (q + 1) (rd B v U)).card : ℝ) ≤ θ * (n : ℝ) ^ (q + 1) := by
      by_contra h
      exact hv'.2 (mem_filter.2 ⟨hv'.1, not_le.1 h⟩)
    have hvR : ((q : ℝ) - η₁) * n ≤ (rd B v U).card := by
      have h1 := nb_rd B v (U \ G)
      have h2 := rd_mono B v (show U \ G ⊆ U from sdiff_subset)
      have h3 : (U \ G).card ≤ n + (rd B v U).card := by omega
      have h4 : ((U \ G).card : ℝ) ≤ n + (rd B v U).card := by exact_mod_cast h3
      rw [hUG] at h4
      nlinarith
    obtain ⟨W, hW1, hW2, hW3, hW4⟩ := hn₁ n hnn₁ T hT V B (rd B v U) hB hvR
      (hvG.trans (mul_le_mul_of_nonneg_right hθη (by positivity)))
    have hWU : ∀ i, W i ⊆ U := fun i => (hW1 i).trans (filter_subset _ _)
    have hWup : ∀ i, ((W i).card : ℝ) ≤ (1 + ε') * n := by
      intro i
      by_contra hcon
      push Not at hcon
      apply hB
      refine embMin hT B (W i) ?_ ?_
      · rw [← card_pos]
        have : (0 : ℝ) < (W i).card := by nlinarith
        exact_mod_cast this
      · intro p hp
        have h1 := hW4 i p hp
        have : (n : ℝ) ≤ (nb B p (W i)).card := by linarith
        exact_mod_cast this
    have hcross : ∀ i i', i ≠ i' → ∀ w ∈ W i, (nb B w (W i')).card ≤ ⌊δ * n⌋₊ := by
      intro i i' hii w hw
      apply Nat.le_floor
      have := homeL hT B hB ε' hε'0 hε'3 hε'n (W i) (W i') (hW2 i i' hii) (hW3 i) (hW3 i')
        (hW4 i) (hW4 i') w (hW4 i w hw)
      nlinarith
    let V' : Finset V := U \ univ.biUnion W
    have hV' : ((q : ℝ) + 1 - η) * n - q * ((1 + ε') * n) ≤ V'.card := by
      have h1 : U.card ≤ V'.card + ∑ i, (W i).card := by
        have h2 := le_card_sdiff (univ.biUnion W) U
        have h3 : (univ.biUnion W).card ≤ ∑ i, (W i).card := card_biUnion_le
        have h4 : V'.card = (U \ univ.biUnion W).card := rfl
        omega
      have h2 : (U.card : ℝ) ≤ V'.card + ∑ i, ((W i).card : ℝ) := by exact_mod_cast h1
      have h3 : ∑ i, ((W i).card : ℝ) ≤ ∑ i : Fin q, (1 + ε') * (n : ℝ) :=
        sum_le_sum fun i _ => hWup i
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h3
      linarith
    let Z : Fin q → Finset V := fun i => V'.filter (fun u => δ * n ≤ ((nb B u (W i)).card : ℝ))
    have hV'W : ∀ i, Disjoint (W i) V' := by
      intro i
      rw [Finset.disjoint_left]
      intro u hu hu'
      exact (mem_sdiff.1 hu').2 (mem_biUnion.2 ⟨i, mem_univ _, hu⟩)
    have hZ : ∀ i, ((Z i).card : ℝ) ≤ ζ * n := by
      intro i
      by_contra hcon
      push Not at hcon
      have h1 := fewZ (q + 2) hT B hB ε' δ ζ hε'0 hε'3 hε'n hδ0 (by linarith) hζ0 hε'4 (W i) (Z i)
        ((hV'W i).mono_right (filter_subset _ _)) (hW3 i) (by have := hWup i; nlinarith) (hW4 i)
        (fun z hz => (mem_filter.1 hz).2) hcon.le
      have h2 : ((Tup B (q + 2) (Z i)).card : ℝ) ≤ (Tup B (q + 2) U).card := by
        exact_mod_cast card_le_card (Tup_mono B (q + 2)
          ((filter_subset _ _).trans (sdiff_subset) : Z i ⊆ U))
      have h3 : (ζ / (2 * 4 ^ (q + 2))) ^ (q + 2) * (n : ℝ) ^ (q + 2) ≤ η * (n : ℝ) ^ (q + 2) :=
        h1.trans (h2.trans hcnt)
      have h4 := le_of_mul_le_mul_right h3 (by positivity)
      linarith
    let Y : Finset V := V' \ univ.biUnion Z
    have hY : (V'.card : ℝ) - q * (ζ * n) ≤ Y.card := by
      have h1 : V'.card ≤ Y.card + ∑ i, (Z i).card := by
        have h2 := le_card_sdiff (univ.biUnion Z) V'
        have h3 : (univ.biUnion Z).card ≤ ∑ i, (Z i).card := card_biUnion_le
        have h4 : Y.card = (V' \ univ.biUnion Z).card := rfl
        omega
      have h2 : (V'.card : ℝ) ≤ Y.card + ∑ i, ((Z i).card : ℝ) := by exact_mod_cast h1
      have h3 : ∑ i, ((Z i).card : ℝ) ≤ ∑ i : Fin q, ζ * (n : ℝ) :=
        sum_le_sum fun i _ => hZ i
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h3
      linarith
    have hYV : Y ⊆ V' := sdiff_subset
    have hV'U : V' ⊆ U := sdiff_subset
    have hYnb : ∀ i, ∀ y ∈ Y, (nb B y (W i)).card ≤ ⌊δ * n⌋₊ := by
      intro i y hy
      apply Nat.le_floor
      by_contra hcon
      push Not at hcon
      exact (mem_sdiff.1 hy).2 (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hYV hy, hcon.le⟩⟩)
    have hc1 := Nat.le_ceil ((n : ℝ) / 4)
    have hc2 := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / 4 by positivity)
    have hD := Nat.floor_le (show 0 ≤ δ * n by positivity)
    have hred := fewRed B q W ⌊δ * n⌋₊ ⌈(n : ℝ) / 4⌉₊ hcross hW2 U Y (hYV.trans hV'U) hWU
      (fun i => ((hV'W i).mono_right hYV).symm) hYnb (by
        intro i
        have h1 := hW3 i
        have h2 : (⌊δ * n⌋₊ : ℝ) * (q + 2) ≤ δ * n * (q + 2) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        have h3 : δ * n * (q + 2) ≤ 1 / 4 * n := by
          have : δ * (q + 2) ≤ 1 / 4 := by linarith
          nlinarith
        have : ((⌈(n : ℝ) / 4⌉₊ : ℝ) + ⌊δ * n⌋₊ * (q + 2)) ≤ (W i).card := by nlinarith
        exact_mod_cast this)
    have hεn0 : 0 < ε * n := mul_pos hε hnpos
    have hε2n : 0 < ε / 2 * n := mul_pos (half_pos hε) hnpos
    obtain ⟨e, he⟩ : ∃ e, e = ∑ y ∈ Y, (rd B y Y).card := ⟨_, rfl⟩
    rw [← he] at hred
    have he2 : (e : ℝ) ≤ ε ^ 2 / 8 * (n : ℝ) ^ 2 :=
      (edge_bound e q _ _ η n hnpos hc1 hred hcnt).trans
        (mul_le_mul_of_nonneg_right hηc (sq_nonneg _))
    clear hred hcnt hcross hYnb
    let bad : Finset V := Y.filter (fun y => ε / 2 * n < ((rd B y Y).card : ℝ))
    have hbad : (bad.card : ℝ) ≤ ε / 4 * n := by
      have h1 : (bad.card : ℝ) * (ε / 2 * n) ≤ e := by
        rw [he]
        push_cast
        calc (bad.card : ℝ) * (ε / 2 * n) = ∑ v ∈ bad, (ε / 2 * n) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ bad, ((rd B v Y).card : ℝ) := sum_le_sum fun v hv => (mem_filter.1 hv).2.le
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      have h2 : (bad.card : ℝ) * (ε / 2 * n) ≤ (ε / 4 * n) * (ε / 2 * n) := by
        refine (h1.trans he2).trans (le_of_eq ?_); ring
      exact le_of_mul_le_mul_right h2 hε2n
    have hYbad : ((Y \ bad).card : ℝ) = Y.card - bad.card := by
      have := card_sdiff_add_card_eq_card (show bad ⊆ Y from filter_subset _ _)
      rw [← this]; push_cast; ring
    have hnew : (1 - ε) * n ≤ ((Y \ bad).card : ℝ) := by
      rw [hYbad]
      have h1 : (q : ℝ) * ζ ≤ ε / 4 := hqζ
      have h2 : (q : ℝ) * ε' ≤ ε / 8 := hqε'
      have h3 : (q : ℝ) * ζ * n ≤ ε / 4 * n := mul_le_mul_of_nonneg_right h1 hnpos.le
      have h4 : (q : ℝ) * ε' * n ≤ ε / 8 * n := mul_le_mul_of_nonneg_right h2 hnpos.le
      have h5 : η * n ≤ ε / 8 * n := mul_le_mul_of_nonneg_right hηb hnpos.le
      linarith
    have hεn : ε * n ≤ ε₀ * n := mul_le_mul_of_nonneg_right hεε hnpos.le
    have hε'εn : ε' * n ≤ ε / 8 * n := mul_le_mul_of_nonneg_right hε'ε hnpos.le
    have hnewnear : ∀ w ∈ Y \ bad, ((Y \ bad).card : ℝ) ≤ (nb B w (Y \ bad)).card + ε₀ * n := by
      intro w hw
      have h1 := nb_rd B w (Y \ bad)
      have h2 := rd_mono B w (show Y \ bad ⊆ Y from sdiff_subset)
      have h3 : ((rd B w Y).card : ℝ) ≤ ε / 2 * n := by
        by_contra hcon
        exact (mem_sdiff.1 hw).2 (mem_filter.2 ⟨(mem_sdiff.1 hw).1, not_le.1 hcon⟩)
      have h4 : ((Y \ bad).card : ℝ) ≤ (nb B w (Y \ bad)).card + (rd B w Y).card + 1 := by
        exact_mod_cast h1.trans (by omega)
      linarith
    have hnewsub : Y \ bad ⊆ V' := sdiff_subset.trans hYV
    refine ⟨Fin.cons (Y \ bad) W, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact hnewsub.trans hV'U
      · simp only [Fin.cons_succ]; exact hWU i
    · intro i i'
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
      · intro h; exact absurd rfl h
      · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
        exact ((hV'W i').mono_right hnewsub).symm
      · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
        exact (hV'W i).mono_right hnewsub
      · intro h; simp only [Fin.cons_succ]
        exact hW2 i i' (fun h' => h (by rw [h']))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; linarith only [hnew, hεn]
      · simp only [Fin.cons_succ]; have := hW3 i; linarith only [this, hεn, hε'εn, hεn0]
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact hnewnear
      · simp only [Fin.cons_succ]
        intro w hw
        have := hW4 i w hw
        linarith

set_option maxHeartbeats 4000000 in
/-- The combinatorial core of the case `m_1 = 1`. -/
theorem fin_main (k : ℕ) (m : Fin (k + 2) → ℕ) (M : ℕ) (hM : ∀ i, m i ≤ M) (hM1 : 1 ≤ M)
    (hm0 : m 0 = 1) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T : SimpleGraph (Fin n), T.IsTree →
      ∀ (V : Type) [Fintype V] (B : SimpleGraph V) (r : ℕ), ¬ T.IsContained B → n ≤ r → r ≤ 2 * n →
      Fintype.card V = (k + 1) * (r - 1) + 1 →
      (∀ S : Finset V, S.card = r → ∃ y₀ ∈ S, ∃ L ⊆ S, L.card = m 1 ∧
        ∀ y ∈ L, y₀ ≠ y ∧ ¬ B.Adj y₀ y) →
      ∃ G : Fin (k + 2) → Finset V, (∀ i, m i ≤ (G i).card) ∧
        ∀ i j, i ≠ j → ∀ x ∈ G i, ∀ y ∈ G j, x ≠ y ∧ ¬ B.Adj x y := by
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (4 * (M + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδM : δ * (M + 1) = 1 / 4 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 / 8 := by nlinarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / 40 / (40 * M * (k + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεM : 20 * ε * M * (k + 1) = δ / 80 := by rw [hε]; field_simp; norm_num
  have hMk : (1 : ℝ) ≤ M * (k + 1) := by nlinarith
  have hεδ : 20 * ε ≤ δ / 80 := by nlinarith
  obtain ⟨η, hη, n₁, hn₁⟩ := struct (k + 1) ε hε0
  obtain ⟨n₂, hn₂⟩ := blowup M (k + 2) (η / (2 * (k + 1)) ^ (k + 2)) (by positivity)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (80 * (M + 1) / δ)
  obtain ⟨n₄, hn₄⟩ := exists_nat_gt (k / η)
  obtain ⟨n₅, hn₅⟩ := exists_nat_gt (1 / ε)
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅, ?_⟩
  intro n hn T hT V _ B r hB hr1 hr2 hV hram
  by_contra hno
  have hn3 : 80 * ((M : ℝ) + 1) ≤ δ * n := by
    have h1 : (n₃ : ℝ) ≤ n := by exact_mod_cast (by omega : n₃ ≤ n)
    have h2 := hn₃.trans_le h1
    rw [div_lt_iff₀ hδ0] at h2
    linarith
  have hn4 : (k : ℝ) ≤ η * n := by
    have h1 : (n₄ : ℝ) ≤ n := by exact_mod_cast (by omega : n₄ ≤ n)
    have h2 := hn₄.trans_le h1
    rw [div_lt_iff₀ hη] at h2
    linarith
  have hn5 : 1 ≤ ε * n := by
    have h1 : (n₅ : ℝ) ≤ n := by exact_mod_cast (by omega : n₅ ≤ n)
    have h2 := hn₅.trans_le h1
    rw [div_lt_iff₀ hε0] at h2
    linarith
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    have h0 : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [h0] at hn5; norm_num at hn5
  have hnpos' : 1 ≤ n := by exact_mod_cast hnpos
  have hV1 : (((k + 1 : ℕ) : ℝ) - η) * n ≤ (univ : Finset V).card := by
    rw [card_univ, hV]
    have h1 : (k + 1) * n ≤ (k + 1) * (r - 1) + 1 + k := by
      have h2 : (k + 1) * n ≤ (k + 1) * (r - 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (k + 1) * (r - 1 + 1) = (k + 1) * (r - 1) + (k + 1) := by ring
      omega
    have h2 : ((k : ℝ) + 1) * n ≤ (((k + 1) * (r - 1) + 1 : ℕ) : ℝ) + k := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  have hV2 : (univ : Finset V).card ≤ 2 * (k + 1) * n := by
    rw [card_univ, hV]
    have h2 : (k + 1) * (r - 1 + 1) ≤ (k + 1) * (2 * n) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (k + 1) * (r - 1 + 1) = (k + 1) * (r - 1) + (k + 1) := by ring
    have h4 : (k + 1) * (2 * n) = 2 * (k + 1) * n := by ring
    omega
  have hcnt : ((Tup B (k + 1 + 1) univ).card : ℝ) ≤ η * (n : ℝ) ^ (k + 1 + 1) := by
    by_contra hcon
    push Not at hcon
    have hnN : n ≤ 2 * (k + 1) * n := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨G, hG1, hG2⟩ := hn₂ V B univ (2 * (k + 1) * n) (by omega) hV2 (by
      refine le_trans (le_of_eq ?_) hcon.le
      push_cast
      rw [mul_pow]
      field_simp
      rw [mul_pow, mul_pow]
      try ring)
    exact hno ⟨G, fun i => (hM i).trans (hG1 i).2.ge, hG2⟩
  obtain ⟨W, -, hW2, hW3, hW4⟩ := hn₁ n (by omega) T hT V B univ hB hV1 hcnt
  have hcross : ∀ i i', i ≠ i' → ∀ w ∈ W i, (nb B w (W i')).card ≤ ⌊20 * ε * n⌋₊ := by
    intro i i' hii w hw
    apply Nat.le_floor
    exact homeL hT B hB ε hε0 (by linarith) hn5 (W i) (W i') (hW2 i i' hii) (hW3 i) (hW3 i')
        (hW4 i) (hW4 i') w (hW4 i w hw)
  have hD := Nat.floor_le (show 0 ≤ 20 * ε * n by positivity)
  have hbud : (M : ℝ) + M * ⌊20 * ε * n⌋₊ * (k + 1) ≤ δ / 40 * n := by
    have h1 : (M : ℝ) * ⌊20 * ε * n⌋₊ * (k + 1) ≤ M * (20 * ε * n) * (k + 1) := by gcongr
    have h2 : (M : ℝ) * (20 * ε * n) * (k + 1) = (20 * ε * M * (k + 1)) * n := by ring
    rw [h2, hεM] at h1
    linarith
  have hεn : ε * n ≤ δ / 40 * n := mul_le_mul_of_nonneg_right (by linarith) hnpos.le
  have hδn : δ * n ≤ 1 / 8 * n := mul_le_mul_of_nonneg_right hδ1 hnpos.le
  have hhome : ∀ x : V, ∃ i, ∀ j, j ≠ i → ((nb B x (W j)).card : ℝ) ≤ δ * n := by
    intro x
    by_cases hx : ∀ i, δ / 40 * n ≤ (rd B x (W i)).card
    · exfalso
      obtain ⟨g, hg1, hg2⟩ := greedy B W ⌊20 * ε * n⌋₊ M hcross hW2 univ (fun i => rd B x (W i))
        (fun i _ => filter_subset _ _) (by
          intro i _
          rw [card_univ, Fintype.card_fin]
          have : (M : ℝ) + M * ⌊20 * ε * n⌋₊ * (k + 1) ≤ (rd B x (W i)).card := hbud.trans (hx i)
          exact_mod_cast this)
      have hxg : ∀ i, ∀ y ∈ g i, x ≠ y ∧ ¬ B.Adj x y := by
        intro i y hy
        have := (mem_filter.1 ((hg1 i (mem_univ _)).1 hy)).2
        exact ⟨this.1.symm, this.2⟩
      apply hno
      refine ⟨Fin.cons {x} g, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, card_singleton]; exact hm0.le
        · simp only [Fin.cons_succ]; rw [(hg1 i (mem_univ _)).2]; exact hM _
      · intro i i'
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
        · intro h; exact absurd rfl h
        · intro _ a ha b hb
          simp only [Fin.cons_zero, Fin.cons_succ, mem_singleton] at ha hb
          subst ha
          exact hxg i' b hb
        · intro _ a ha b hb
          simp only [Fin.cons_zero, Fin.cons_succ, mem_singleton] at ha hb
          subst hb
          have := hxg i a ha
          exact ⟨this.1.symm, fun h => this.2 h.symm⟩
        · intro h a ha b hb
          simp only [Fin.cons_succ] at ha hb
          exact hg2 i (mem_univ _) i' (mem_univ _) (fun h' => h (by rw [h'])) a ha b hb
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine ⟨i, fun j hj => ?_⟩
      have hγ : δ / 20 * n = 2 * (δ / 40 * n) := by ring
      have hγ0 : 0 < δ / 40 * n := by positivity
      have h1 := homeL hT B hB (δ / 20) (by positivity) (by linarith) (by linarith) (W i) (W j)
        (hW2 i j hj.symm) (by have := hW3 i; linarith) (by have := hW3 j; linarith)
        (fun w hw => by have := hW4 i w hw; linarith) (fun w hw => by have := hW4 j w hw; linarith) x
        (by
          have h2 := nb_rd B x (W i)
          have h3 : ((W i).card : ℝ) ≤ (nb B x (W i)).card + (rd B x (W i)).card + 1 := by
            exact_mod_cast h2
          linarith)
      refine h1.trans (le_of_eq ?_)
      ring
  choose h hh using hhome
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset V)) (t := (univ : Finset (Fin (k + 1)))) (f := h) (n := r - 1)
    (fun _ _ => mem_univ _) (by rw [card_univ, card_univ, Fintype.card_fin, hV]; omega)
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (Nat.le_of_pred_lt hi)
  obtain ⟨y₀, hy₀, L, hLS, hLc, hL⟩ := hram S hSc
  have hSh : ∀ y ∈ S, h y = i := fun y hy => (mem_filter.1 (hS hy)).2
  let A : Finset V := insert y₀ L
  have hAc : (A.card : ℝ) ≤ M + 1 := by
    have h1 : A.card ≤ L.card + 1 := card_insert_le _ _
    have h2 := hM 1
    exact_mod_cast (by omega : A.card ≤ M + 1)
  have hAh : ∀ y ∈ A, h y = i := by
    intro y hy
    rcases mem_insert.1 hy with h1 | h1
    · rw [h1]; exact hSh _ hy₀
    · exact hSh _ (hLS h1)
  let W' : Fin (k + 1) → Finset V := fun j => W j \ (A ∪ A.biUnion (fun y => nb B y (W j)))
  obtain ⟨g, hg1, hg2⟩ := greedy B W ⌊20 * ε * n⌋₊ M hcross hW2 (univ.erase i) W'
    (fun j _ => sdiff_subset) (by
      intro j hj
      have hji := (mem_erase.1 hj).1
      have h1 : ((A.biUnion (fun y => nb B y (W j))).card : ℝ) ≤ (M + 1) * (δ * n) := by
        have h2 : ((A.biUnion (fun y => nb B y (W j))).card : ℝ) ≤
            ∑ y ∈ A, ((nb B y (W j)).card : ℝ) := by exact_mod_cast card_biUnion_le
        refine h2.trans ((sum_le_sum fun y hy => hh y j (by rw [hAh y hy]; exact hji)).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hAc (by positivity)
      have h3 := le_card_sdiff (A ∪ A.biUnion (fun y => nb B y (W j))) (W j)
      have h4 := card_union_le A (A.biUnion (fun y => nb B y (W j)))
      have h5 : (W j).card ≤ (W' j).card + (A.card + (A.biUnion (fun y => nb B y (W j))).card) := by
        have h6 : (W' j).card = (W j \ (A ∪ A.biUnion (fun y => nb B y (W j)))).card := rfl
        omega
      have h6 : ((W j).card : ℝ) ≤ (W' j).card +
          (A.card + (A.biUnion (fun y => nb B y (W j))).card) := by exact_mod_cast h5
      have h7 := hW3 j
      have h8 : ((M : ℝ) + 1) * (δ * n) = 1 / 4 * n := by rw [← hδM]; ring
      rw [h8] at h1
      have h9 : (M : ℝ) + M * ⌊20 * ε * n⌋₊ * (k + 1) ≤ (W' j).card := by linarith
      have h10 : M + M * ⌊20 * ε * n⌋₊ * (k + 1) ≤ (W' j).card := by exact_mod_cast h9
      refine le_trans ?_ h10
      have h11 : (univ.erase i).card ≤ k + 1 := by
        refine (card_le_card (erase_subset _ _)).trans ?_
        simp
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h11) _)
  have hAg : ∀ j, j ≠ i → ∀ x ∈ A, ∀ y ∈ g j, x ≠ y ∧ ¬ B.Adj x y := by
    intro j hj x hx y hy
    have h1 := (hg1 j (mem_erase.2 ⟨hj, mem_univ _⟩)).1 hy
    simp only [W', mem_sdiff, mem_union, mem_biUnion, not_or, not_exists, not_and] at h1
    refine ⟨?_, ?_⟩
    · rintro rfl; exact h1.2.1 hx
    · intro hadj
      exact h1.2.2 x hx (mem_filter.2 ⟨h1.1, hadj⟩)
  apply hno
  refine ⟨Fin.cons {y₀} (Fin.cons L (fun l : Fin k => g (i.succAbove l))), ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero, card_singleton]; exact hm0.le
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_succ, Fin.cons_zero]
        rw [hLc]
        exact le_of_eq (by rfl)
      · simp only [Fin.cons_succ]
        rw [(hg1 _ (mem_erase.2 ⟨Fin.succAbove_ne i j, mem_univ _⟩)).2]
        exact hM _
  · have hsymm : ∀ {P Q : Finset V}, (∀ x ∈ P, ∀ y ∈ Q, x ≠ y ∧ ¬ B.Adj x y) →
        ∀ x ∈ Q, ∀ y ∈ P, x ≠ y ∧ ¬ B.Adj x y := by
      intro P Q hPQ x hx y hy
      have := hPQ y hy x hx
      exact ⟨this.1.symm, fun h => this.2 h.symm⟩
    have h01 : ∀ x ∈ ({y₀} : Finset V), ∀ y ∈ L, x ≠ y ∧ ¬ B.Adj x y := by
      intro x hx y hy; rw [mem_singleton] at hx; subst hx; exact hL y hy
    have h02 : ∀ l : Fin k, ∀ x ∈ ({y₀} : Finset V), ∀ y ∈ g (i.succAbove l),
        x ≠ y ∧ ¬ B.Adj x y := by
      intro l x hx y hy; rw [mem_singleton] at hx; subst hx
      exact hAg _ (Fin.succAbove_ne i l) _ (mem_insert_self _ _) y hy
    have h12 : ∀ l : Fin k, ∀ x ∈ L, ∀ y ∈ g (i.succAbove l), x ≠ y ∧ ¬ B.Adj x y := by
      intro l x hx y hy
      exact hAg _ (Fin.succAbove_ne i l) _ (mem_insert_of_mem hx) y hy
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · intro h; exact absurd rfl h
    · intro _
      refine Fin.cases ?_ (fun b => ?_) b
      · simpa only [Fin.cons_succ, Fin.cons_zero] using h01
      · simpa only [Fin.cons_succ, Fin.cons_zero] using h02 b
    · intro _
      refine Fin.cases ?_ (fun a => ?_) a
      · simpa only [Fin.cons_succ, Fin.cons_zero] using hsymm h01
      · simpa only [Fin.cons_succ, Fin.cons_zero] using hsymm (h02 a)
    · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · intro h; exact absurd rfl h
      · intro _; simpa only [Fin.cons_succ, Fin.cons_zero] using h12 b
      · intro _; simpa only [Fin.cons_succ, Fin.cons_zero] using hsymm (h12 a)
      · intro hab
        simp only [Fin.cons_succ]
        refine hg2 _ (mem_erase.2 ⟨Fin.succAbove_ne i a, mem_univ _⟩) _
          (mem_erase.2 ⟨Fin.succAbove_ne i b, mem_univ _⟩) ?_
        intro h'
        exact hab (by rw [Fin.succAbove_right_injective h'])

theorem rd_spec {V : Type} (B : SimpleGraph V) (v : V) (U : Finset V) (y : V)
    (hy : y ∈ rd B v U) : y ≠ v ∧ ¬ B.Adj v y := (mem_filter.1 hy).2

theorem mp_contained {ι : Type} (m : ι → ℕ) {V : Type} (B : SimpleGraph V) (G : ι → Finset V)
    (hc : ∀ i, m i ≤ (G i).card)
    (hr : ∀ i j, i ≠ j → ∀ x ∈ G i, ∀ y ∈ G j, x ≠ y ∧ ¬ B.Adj x y) :
    (OMA.S_erdos_550_c2.completeMultipartite m).IsContained Bᶜ := by
  let f : (Σ i : ι, Fin (m i)) → V := fun a => ((G a.1).equivFin.symm (Fin.castLE (hc a.1) a.2)).1
  have hf : ∀ a, f a ∈ G a.1 := fun a => ((G a.1).equivFin.symm (Fin.castLE (hc a.1) a.2)).2
  have hinj : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    by_cases hij : i = j
    · subst hij
      have h1 := (G i).equivFin.symm.injective (Subtype.ext hab)
      rw [Fin.castLE_inj] at h1
      have h2 : a = b := h1
      rw [h2]
    · exact absurd hab (hr i j hij _ (hf ⟨i, a⟩) _ (hf ⟨j, b⟩)).1
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro a b hab
  rw [comap_adj, compl_adj]
  exact hr a.1 b.1 hab _ (hf a) _ (hf b)

theorem star_contained (a b : ℕ) (ha : a = 1) {V : Type} (B : SimpleGraph V) (v : V)
    (L : Finset V) (hL : b ≤ L.card) (hr : ∀ y ∈ L, y ≠ v ∧ ¬ B.Adj v y) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsContained Bᶜ := by
  subst ha
  let g : Fin b → V := fun i => (L.equivFin.symm (Fin.castLE hL i)).1
  have hg : ∀ i, g i ∈ L := fun i => (L.equivFin.symm (Fin.castLE hL i)).2
  have hginj : Function.Injective g := by
    intro i j hij
    have h1 := L.equivFin.symm.injective (Subtype.ext hij)
    rwa [Fin.castLE_inj] at h1
  let f : Fin 1 ⊕ Fin b → V := Sum.elim (fun _ => v) g
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) hij
    · rw [Subsingleton.elim i j]
    · exact absurd hij.symm (hr _ (hg j)).1
    · exact absurd hij (hr _ (hg i)).1
    · rw [hginj hij]
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨f, hinj⟩, ?_⟩
  rintro (i | i) (j | j) hij
  · simp at hij
  · rw [comap_adj, compl_adj]
    have := hr _ (hg j)
    exact ⟨this.1.symm, this.2⟩
  · rw [comap_adj, compl_adj]
    have := hr _ (hg i)
    exact ⟨this.1, fun h => this.2 h.symm⟩
  · simp at hij

end OMA.H550

open SimpleGraph Finset OMA.H550 in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_erdos_550_c2.main := by
  intro k m hmono hm0
  have hM : ∀ i, m i ≤ m (Fin.last (k + 1)) := fun i => hmono (Fin.le_last i)
  have hm1 : 1 ≤ m 1 := by
    have := hmono (Fin.zero_le 1)
    omega
  obtain ⟨n₁, hn₁⟩ := fin_main k m (m (Fin.last (k + 1))) hM (by have := hM 0; omega) hm0
  refine ⟨n₁ + m 1 + 1, ?_⟩
  intro n hn T hT
  set r := OMA.S_erdos_550_c2.graphRamsey T (completeBipartiteGraph (Fin (m 0)) (Fin (m 1))) with hr
  have hmem : n + m 1 ∈ {N : ℕ | ∀ C : SimpleGraph (Fin N),
      T.IsContained C ∨ (completeBipartiteGraph (Fin (m 0)) (Fin (m 1))).IsContained Cᶜ} := by
    intro C
    by_cases h : ∀ p ∈ (univ : Finset (Fin (n + m 1))), n ≤ (nb C p univ).card
    · left
      refine embMin hT C univ ?_ h
      exact ⟨⟨0, by omega⟩, mem_univ _⟩
    · right
      push Not at h
      obtain ⟨v, -, hv⟩ := h
      have h1 := nb_rd C v univ
      rw [card_univ, Fintype.card_fin] at h1
      refine star_contained _ _ hm0 C v (rd C v univ) (by omega) ?_
      intro y hy
      exact rd_spec C v univ y hy
  have hr2 : r ≤ n + m 1 := Nat.sInf_le hmem
  have hrmem := Nat.sInf_mem ⟨_, hmem⟩
  have hrmem' : ∀ C : SimpleGraph (Fin r), T.IsContained C ∨
    (completeBipartiteGraph (Fin (m 0)) (Fin (m 1))).IsContained Cᶜ := hrmem
  have hr1 : n ≤ r := by
    rcases hrmem' ⊤ with h | h
    · obtain ⟨f⟩ := isContained_top_iff.mp h
      simpa using Fintype.card_le_of_embedding f
    · exfalso
      obtain ⟨f⟩ := h
      have h1 : (completeBipartiteGraph (Fin (m 0)) (Fin (m 1))).Adj
        (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) := by simp
      have h2 := f.toHom.map_adj h1
      simp at h2
  have hmain : OMA.S_erdos_550_c2.graphRamsey T (OMA.S_erdos_550_c2.completeMultipartite m) ≤
      (k + 1) * (r - 1) + 1 := by
    apply Nat.sInf_le
    intro C
    by_cases hC : T.IsContained C
    · exact Or.inl hC
    · right
      obtain ⟨G, hG1, hG2⟩ := hn₁ n (by omega) T hT _ C r hC hr1 (by omega) (by simp) (by
        intro S hS
        let e : Fin r ↪ Fin ((k + 1) * (r - 1) + 1) := (S.orderEmbOfFin hS).toEmbedding
        have he : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem hS i
        rcases hrmem' (C.comap e) with h | h
        · exact absurd (h.trans (SimpleGraph.Embedding.comap e C).isContained) hC
        · obtain ⟨f⟩ := h
          have hfadj : ∀ j : Fin (m 1), e (f (Sum.inl ⟨0, by omega⟩)) ≠ e (f (Sum.inr j)) ∧
              ¬ C.Adj (e (f (Sum.inl ⟨0, by omega⟩))) (e (f (Sum.inr j))) := by
            intro j
            have h1 : (completeBipartiteGraph (Fin (m 0)) (Fin (m 1))).Adj
              (Sum.inl ⟨0, by omega⟩) (Sum.inr j) := by simp
            have h2 := f.toHom.map_adj h1
            rw [compl_adj, comap_adj] at h2
            exact ⟨fun h => h2.1 (e.injective h), h2.2⟩
          refine ⟨e (f (Sum.inl ⟨0, by omega⟩)), he _,
            univ.image (fun j : Fin (m 1) => e (f (Sum.inr j))), ?_, ?_, ?_⟩
          · intro y hy
            obtain ⟨j, -, rfl⟩ := mem_image.1 hy
            exact he _
          · rw [card_image_of_injective]
            · simp
            · intro i j hij
              exact Sum.inr_injective (f.injective (e.injective hij))
          · intro y hy
            obtain ⟨j, -, rfl⟩ := mem_image.1 hy
            exact hfadj j)
      exact mp_contained m C G hG1 hG2
  have hmpos : ∀ i, 0 < m i := fun i => by
    have := hmono (Fin.zero_le i)
    omega
  have hchi : ((k + 2 : ℕ) : ℕ∞) ≤
      (OMA.S_erdos_550_c2.completeMultipartite m).chromaticNumber := by
    have hinj : Function.Injective (fun i : Fin (k + 2) => (⟨i, ⟨0, hmpos i⟩⟩ : Σ i, Fin (m i))) := by
      intro i j hij
      exact congrArg Sigma.fst hij
    have hcl : (OMA.S_erdos_550_c2.completeMultipartite m).IsClique
        ((univ.image (fun i : Fin (k + 2) => (⟨i, ⟨0, hmpos i⟩⟩ : Σ i, Fin (m i))) :
          Finset (Σ i, Fin (m i))) : Set (Σ i, Fin (m i))) := by
      intro a ha b hb hab
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      show i ≠ j
      rintro rfl
      exact hab rfl
    have h1 := hcl.card_le_chromaticNumber
    rw [card_image_of_injective _ hinj] at h1
    simpa using h1
  have hchi' : ((k + 1 : ℕ) : ℕ∞) ≤
      (OMA.S_erdos_550_c2.completeMultipartite m).chromaticNumber - 1 := by
    have h1 := tsub_le_tsub_right hchi 1
    refine le_trans (le_of_eq ?_) h1
    exact_mod_cast ENat.natCast_sub (k + 2) 1
  calc (OMA.S_erdos_550_c2.graphRamsey T (OMA.S_erdos_550_c2.completeMultipartite m) : ℕ∞)
      ≤ (((k + 1) * (r - 1) + 1 : ℕ) : ℕ∞) := by exact_mod_cast hmain
    _ = ((k + 1 : ℕ) : ℕ∞) * ((r - 1 : ℕ) : ℕ∞) + ((1 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ _ := by
        rw [hm0]
        gcongr
