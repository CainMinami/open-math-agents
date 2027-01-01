import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R4
import Mathlib

/-
# Proof of H1 (Rosa 1967: Every caterpillar tree admits a graceful labeling and hence a rho-labeling)

We prove by induction on `n` the stronger rooted statement: every tree `T` on `Fin (n + 1)` with
a caterpillar spine `p : Fin m -> Fin (n + 1)` (`1 <= m`) admits a graceful bijection
`lab : Fin (n + 1) ≃ Fin (n + 1)` with `lab (p 0) = 0` whose edge differences cover `{1, ..., n}`:
- Case A: If `p 0` has an off-spine neighbor `w`, then `w` is a degree-1 leaf (by acyclicity of `T`);
  deleting `w` yields a smaller caterpillar with the same spine `p`; extending its labeling by
  `lab w = n + 1` adds edge difference `n + 1` on `p 0 ~ w`.
- Case B: If `p 0` has no off-spine neighbor, then `m >= 2` and `p 0` is a degree-1 leaf whose unique
  neighbor is `p 1`; deleting `p 0` yields a smaller caterpillar with spine `p 1, ..., p (m - 1)`;
  complementing its labeling (`x ↦ n + 1 - x`) maps `p 1` to `n + 1`, preserves all edge differences
  `{1, ..., n}`, and setting `lab (p 0) = 0` adds edge difference `n + 1` on `p 0 ~ p 1`.
Embedding `Fin (n + 1) ↪ Fin (2 * n + 1)` immediately turns any graceful labeling into a rho-labeling.
-/

open SimpleGraph

private lemma spine_walk_eq_len {V : Type} {T : SimpleGraph V} {m : ℕ} (p : Fin m → V)
    (hp_inj : Function.Injective p)
    (hp_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩))
    (i j : Fin m) (hij : i.val ≤ j.val) :
    ∃ q : T.Walk (p i) (p j),
      q.IsPath ∧ q.length = j.val - i.val ∧
      ∀ v ∈ q.support, ∃ k : Fin m, i.val ≤ k.val ∧ k.val ≤ j.val ∧ v = p k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    refine ⟨Walk.nil, Walk.IsPath.nil, by simp, fun v hv => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hv
    exact ⟨i, le_rfl, le_rfl, hv⟩
  | succ d ih =>
    have hi1 : i.val + 1 < m := by omega
    let i' : Fin m := ⟨i.val + 1, hi1⟩
    obtain ⟨q, hpath, hlen, hsupp⟩ := ih i' (by dsimp [i']; omega) (by dsimp [i']; omega)
    have hnot_mem : p i ∉ q.support := by
      intro hmem
      obtain ⟨k, hk1, _, hk⟩ := hsupp (p i) hmem
      have := congrArg Fin.val (hp_inj hk)
      dsimp only [i'] at hk1
      omega
    refine ⟨Walk.cons (hp_adj i hi1) q, Walk.IsPath.cons hpath hnot_mem,
      by simp [hlen]; dsimp only [i']; omega, fun v hv => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hq
    · exact ⟨i, le_rfl, by omega, rfl⟩
    · obtain ⟨k, hk1, hk2, rfl⟩ := hsupp v hq
      exact ⟨k, by dsimp [i'] at hk1; omega, hk2, rfl⟩

private lemma not_adj_of_path_len_ge_two {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (q : T.Walk u v) (hq : q.IsPath) (hlen : 2 ≤ q.length) : ¬ T.Adj u v := by
  intro hadj
  have h1 : (Walk.cons hadj Walk.nil).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
  have heq := (hT.existsUnique_path u v).unique hq h1
  have hl := congrArg Walk.length heq
  simp at hl
  omega

private lemma off_spine_unique_neighbor {V : Type} {T : SimpleGraph V} (hT : T.IsTree) {m : ℕ}
    (p : Fin m → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩))
    (hcat : ∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))
    {w : V} (hw : ∀ i : Fin m, w ≠ p i) {i0 : Fin m} (hwi0 : T.Adj w (p i0))
    {x : V} (hwx : T.Adj w x) : x = p i0 := by
  by_contra hne
  rcases hcat x with ⟨j, rfl⟩ | ⟨j, hxj⟩
  · have hij : i0 ≠ j := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := spine_walk_eq_len p hp_inj hp_adj i0 j (by omega)
      have hw_not_q : w ∉ q.support := fun hm =>
        let ⟨k, _, _, hk⟩ := hq_supp w hm; hw k hk
      have hpath2 : (Walk.cons hwi0 q).IsPath := Walk.IsPath.cons hq_path hw_not_q
      exact not_adj_of_path_len_ge_two hT (Walk.cons hwi0 q) hpath2 (by simp [hq_len]; omega) hwx
    · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := spine_walk_eq_len p hp_inj hp_adj j i0 (by omega)
      have hw_not_q : w ∉ q.support := fun hm =>
        let ⟨k, _, _, hk⟩ := hq_supp w hm; hw k hk
      have hpath2 : (Walk.cons hwx q).IsPath := Walk.IsPath.cons hq_path hw_not_q
      exact not_adj_of_path_len_ge_two hT (Walk.cons hwx q) hpath2 (by simp [hq_len]; omega) hwi0
  · by_cases hxj_on : ∃ k : Fin m, x = p k
    · rcases hxj_on with ⟨k, rfl⟩
      have hik : i0 ≠ k := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne (fun h => hik (Fin.ext h)) with hlt | hgt
      · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := spine_walk_eq_len p hp_inj hp_adj i0 k (by omega)
        have hw_not_q : w ∉ q.support := fun hm =>
          let ⟨l, _, _, hl⟩ := hq_supp w hm; hw l hl
        exact not_adj_of_path_len_ge_two hT (Walk.cons hwi0 q)
          (Walk.IsPath.cons hq_path hw_not_q) (by simp [hq_len]; omega) hwx
      · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := spine_walk_eq_len p hp_inj hp_adj k i0 (by omega)
        have hw_not_q : w ∉ q.support := fun hm =>
          let ⟨l, _, _, hl⟩ := hq_supp w hm; hw l hl
        exact not_adj_of_path_len_ge_two hT (Walk.cons hwx q)
          (Walk.IsPath.cons hq_path hw_not_q) (by simp [hq_len]; omega) hwi0
    · push Not at hxj_on
      -- Path from w to x via p i0 -- ... -- p j -- x has length >= 2!
      by_cases hji : i0.val ≤ j.val
      · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := spine_walk_eq_len p hp_inj hp_adj i0 j hji
        let q' : T.Walk (p i0) x := q.concat hxj.symm
        have hx_not_q : x ∉ q.support := fun hm =>
          let ⟨l, _, _, hl⟩ := hq_supp x hm; hxj_on l hl
        have hq'_path : q'.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append]
          exact hq_path.support_nodup.concat hx_not_q
        have hw_not_q' : w ∉ q'.support := by
          rw [Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
          exact ⟨fun hm => let ⟨l, _, _, hl⟩ := hq_supp w hm; hw l hl, hwx.ne⟩
        exact not_adj_of_path_len_ge_two hT (Walk.cons hwi0 q')
          (Walk.IsPath.cons hq'_path hw_not_q') (by simp [q', hq_len]) hwx
      · obtain ⟨q, hq_path, hq_len, hq_supp⟩ := spine_walk_eq_len p hp_inj hp_adj j i0 (by omega)
        let q' : T.Walk x (p i0) := Walk.cons hxj q
        have hx_not_q : x ∉ q.support := fun hm =>
          let ⟨l, _, _, hl⟩ := hq_supp x hm; hxj_on l hl
        have hq'_path : q'.IsPath := Walk.IsPath.cons hq_path hx_not_q
        have hw_not_q' : w ∉ q'.support := by
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨hwx.ne, fun hm => let ⟨l, _, _, hl⟩ := hq_supp w hm; hw l hl⟩
        exact not_adj_of_path_len_ge_two hT (Walk.cons hwx q')
          (Walk.IsPath.cons hq'_path hw_not_q') (by simp [q', hq_len]) hwi0

private lemma delete_leaf_isTree {V : Type} {T : SimpleGraph V} (hT : T.IsTree)
    {w u0 : V} (hleaf : ∀ x : V, T.Adj w x → x = u0)
    (hne : ∃ v : V, v ≠ w) :
    (T.induce {v : V | v ≠ w}).IsTree := by
  let S : Set V := {v : V | v ≠ w}
  have hneS : Nonempty S := let ⟨v, hv⟩ := hne; ⟨⟨v, hv⟩⟩
  refine ⟨⟨fun a b => ?_⟩, ?_⟩
  · obtain ⟨q, hq_path, _⟩ := hT.existsUnique_path a.1 b.1
    have hw_not_mem : w ∉ q.support := by
      intro hmem
      have hidx := List.mem_iff_getElem.mp hmem
      rcases hidx with ⟨idx, hidx_lt, hidx_eq⟩
      have hlen_supp : q.support.length = q.length + 1 := Walk.length_support q
      have hidx_ne0 : idx ≠ 0 := by
        intro h0
        have hget : q.getVert idx = w := by
          rw [Walk.getVert_eq_support_getElem q (by omega)]
          exact hidx_eq
        rw [h0, Walk.getVert_zero] at hget
        exact a.2 hget
      have hidx_ne_last : idx ≠ q.length := by
        intro hlast
        have hget : q.getVert idx = w := by
          rw [Walk.getVert_eq_support_getElem q (by omega)]
          exact hidx_eq
        rw [hlast, Walk.getVert_length] at hget
        exact b.2 hget
      have hprev_adj : T.Adj (q.getVert (idx - 1)) (q.getVert idx) := by
        have := q.adj_getVert_succ (i := idx - 1) (by omega)
        simpa [show idx - 1 + 1 = idx by omega] using this
      have hnext_adj : T.Adj (q.getVert idx) (q.getVert (idx + 1)) :=
        q.adj_getVert_succ (i := idx) (by omega)
      have hget_w : q.getVert idx = w := by
        rw [Walk.getVert_eq_support_getElem q (by omega)]
        exact hidx_eq
      rw [hget_w] at hprev_adj hnext_adj
      have h1 : q.getVert (idx - 1) = u0 := hleaf _ hprev_adj.symm
      have h2 : q.getVert (idx + 1) = u0 := hleaf _ hnext_adj
      have heq_elem : q.support[idx - 1]'(by omega) = q.support[idx + 1]'(by omega) := by
        rw [← Walk.getVert_eq_support_getElem q (by omega),
          ← Walk.getVert_eq_support_getElem q (by omega), h1, h2]
      have hnodup := hq_path.support_nodup
      have hidx_eq' : (⟨idx - 1, by omega⟩ : Fin q.support.length) = ⟨idx + 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) heq_elem
      have hval_eq := congrArg Fin.val hidx_eq'
      dsimp only at hval_eq
      omega
    have hallS : ∀ v ∈ q.support, v ∈ S := fun v hv hvw => hw_not_mem (hvw ▸ hv)
    exact ⟨q.induce S hallS⟩
  · intro a c hc
    have hmap := Walk.IsCycle.map (f := (SimpleGraph.Embedding.induce (G := T) S).toHom)
      (SimpleGraph.Embedding.induce (G := T) S).injective hc
    exact hT.isAcyclic _ hmap

private lemma caterpillar_graceful :
    ∀ (n : ℕ) (T : SimpleGraph (Fin (n + 1))), T.IsTree →
      ∀ (m : ℕ) (p : Fin m → Fin (n + 1)),
        (hm : 1 ≤ m) → Function.Injective p →
        (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) →
        (∀ v : Fin (n + 1), (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i)) →
        ∃ lab : Fin (n + 1) ≃ Fin (n + 1),
          lab (p ⟨0, by omega⟩) = 0 ∧
          ∀ d : ℕ, 1 ≤ d → d ≤ n →
            ∃ u v : Fin (n + 1), T.Adj u v ∧ (lab u).val + d = (lab v).val := by
  intro n
  induction n with
  | zero =>
    intro T _ m p hm _ _ _
    refine ⟨Equiv.refl (Fin 1), Fin.ext (by omega), fun d h1 h2 => by omega⟩
  | succ k ih =>
    intro T hT m p hm hp_inj hp_adj hcat
    let p0 : Fin (k + 2) := p ⟨0, by omega⟩
    by_cases hleaf : ∃ w : Fin (k + 2), (∀ i : Fin m, w ≠ p i) ∧ T.Adj p0 w
    · -- Case A: p 0 has an off-spine leaf w
      rcases hleaf with ⟨w, hw_off, hp0w⟩
      have hw_unique : ∀ x : Fin (k + 2), T.Adj w x → x = p0 :=
        fun x hwx => off_spine_unique_neighbor hT p hp_inj hp_adj hcat hw_off hp0w.symm hwx
      have hne_w : ∃ v : Fin (k + 2), v ≠ w := ⟨p0, hp0w.ne⟩
      have hT_sub : (T.induce {v : Fin (k + 2) | v ≠ w}).IsTree :=
        delete_leaf_isTree hT hw_unique hne_w
      have hcard_sub : Fintype.card {v : Fin (k + 2) // v ≠ w} = k + 1 := by
        have h1 : Fintype.card {v : Fin (k + 2) // v = w} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
        omega
      let e : Fin (k + 1) ≃ {v : Fin (k + 2) // v ≠ w} :=
        (Fintype.equivFinOfCardEq hcard_sub).symm
      let T' : SimpleGraph (Fin (k + 1)) := (T.induce {v : Fin (k + 2) | v ≠ w}).comap e
      have hIso : T' ≃g T.induce {v : Fin (k + 2) | v ≠ w} :=
        { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
      have hT' : T'.IsTree := hIso.isTree_iff.mpr hT_sub
      let p' : Fin m → Fin (k + 1) := fun i => e.symm ⟨p i, (hw_off i).symm⟩
      have hp'_inj : Function.Injective p' := fun i j hij =>
        hp_inj (congrArg Subtype.val (e.symm.injective hij))
      have hp'_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T'.Adj (p' i) (p' ⟨i.val + 1, h⟩) := by
        intro i hi
        change T.Adj (e (e.symm ⟨p i, _⟩)).1 (e (e.symm ⟨p ⟨i.val + 1, hi⟩, _⟩)).1
        simpa using hp_adj i hi
      have hcat' : ∀ v : Fin (k + 1), (∃ i : Fin m, v = p' i) ∨ ∃ i : Fin m, T'.Adj v (p' i) := by
        intro v
        rcases hcat (e v).1 with ⟨i, hi⟩ | ⟨i, hi⟩
        · left; refine ⟨i, ?_⟩
          apply e.injective
          apply Subtype.ext
          simpa [p'] using hi
        · right; refine ⟨i, ?_⟩
          change T.Adj (e v).1 (e (p' i)).1
          simpa [p'] using hi
      obtain ⟨lab', hlab'0, hlab'_diff⟩ := ih T' hT' m p' hm hp'_inj hp'_adj hcat'
      -- Extend lab' by sending w -> k + 1, and v != w -> (lab' (e.symm ⟨v, _⟩)).castSucc
      let f : Fin (k + 2) → Fin (k + 2) := fun v =>
        if hv : v = w then ⟨k + 1, by omega⟩
        else (lab' (e.symm ⟨v, hv⟩)).castSucc
      have hf_inj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · exfalso
          have hval := congrArg Fin.val hab
          have hlt := (lab' (e.symm ⟨b, hb⟩)).isLt
          simp at hval; omega
        · exfalso
          have hval := congrArg Fin.val hab
          have hlt := (lab' (e.symm ⟨a, ha⟩)).isLt
          simp at hval; omega
        · have h1 := Fin.castSucc_injective _ hab
          exact congrArg Subtype.val (e.symm.injective (lab'.injective h1))
      let lab : Fin (k + 2) ≃ Fin (k + 2) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨lab, ?_, ?_⟩
      · change f p0 = 0
        dsimp only [f]
        rw [dif_neg (hw_off ⟨0, by omega⟩).symm]
        have h1 : lab' (e.symm ⟨p0, (hw_off ⟨0, by omega⟩).symm⟩) = 0 := hlab'0
        rw [h1]
        rfl
      · intro d hd1 hdk
        by_cases htop : d = k + 1
        · subst htop
          refine ⟨p0, w, hp0w, ?_⟩
          have hfp0 : (lab p0).val = 0 := by
            change (f p0).val = 0
            dsimp only [f]
            rw [dif_neg (hw_off ⟨0, by omega⟩).symm]
            have h1 : lab' (e.symm ⟨p0, (hw_off ⟨0, by omega⟩).symm⟩) = 0 := hlab'0
            rw [h1]; rfl
          have hfw : (lab w).val = k + 1 := by
            change (f w).val = k + 1
            simp [f]
          omega
        · obtain ⟨u, v, huv, hdiff⟩ := hlab'_diff d hd1 (by omega)
          refine ⟨(e u).1, (e v).1, huv, ?_⟩
          have hfu : (lab (e u).1).val = (lab' u).val := by
            change (f (e u).1).val = (lab' u).val
            dsimp only [f]
            rw [dif_neg (e u).2]
            simp
          have hfv : (lab (e v).1).val = (lab' v).val := by
            change (f (e v).1).val = (lab' v).val
            dsimp only [f]
            rw [dif_neg (e v).2]
            simp
          omega
    · -- Case B: p 0 has NO off-spine leaf; so m >= 2 and p 0 is a degree-1 leaf with neighbor p 1
      push Not at hleaf
      have hm_ge2 : 2 ≤ m := by
        by_contra hm1
        have hm_eq1 : m = 1 := by omega
        -- Pick any vertex v != p 0; by hcat it must be adjacent to p 0 and off-spine!
        have hex_ne : ∃ v : Fin (k + 2), v ≠ p0 := by
          by_cases h : (⟨0, by omega⟩ : Fin (k + 2)) = p0
          · refine ⟨⟨1, by omega⟩, fun h1 => ?_⟩
            have hv := congrArg Fin.val (h.trans h1.symm)
            dsimp only at hv
            omega
          · exact ⟨⟨0, by omega⟩, h⟩
        rcases hex_ne with ⟨v, hv⟩
        have hv_off : ∀ i : Fin m, v ≠ p i := by
          intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi]; exact hv
        rcases hcat v with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact hv_off i hi
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0] at hi
          exact hleaf v hv_off hi.symm
      let p1 : Fin (k + 2) := p ⟨1, by omega⟩
      have hp0_unique : ∀ x : Fin (k + 2), T.Adj p0 x → x = p1 := by
        intro x hx
        by_cases hx_on : ∃ i : Fin m, x = p i
        · rcases hx_on with ⟨i, rfl⟩
          have hi_ne0 : i.val ≠ 0 := by
            intro h0
            have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
            exact hx.ne (by rw [hi0])
          have hi_lt2 : i.val < 2 := by
            by_contra hge2
            obtain ⟨q, hq_path, hq_len, _⟩ :=
              spine_walk_eq_len p hp_inj hp_adj ⟨0, by omega⟩ i (by dsimp only; omega)
            exact not_adj_of_path_len_ge_two hT q hq_path (by dsimp at hq_len; omega) hx
          have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi1]
        · push Not at hx_on
          exact (hleaf x hx_on hx).elim
      have hne_p0 : ∃ v : Fin (k + 2), v ≠ p0 :=
        ⟨p1, (hp_adj ⟨0, by omega⟩ (by dsimp only; omega)).ne.symm⟩
      have hT_sub : (T.induce {v : Fin (k + 2) | v ≠ p0}).IsTree :=
        delete_leaf_isTree hT hp0_unique hne_p0
      have hcard_sub : Fintype.card {v : Fin (k + 2) // v ≠ p0} = k + 1 := by
        have h1 : Fintype.card {v : Fin (k + 2) // v = p0} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
        omega
      let e : Fin (k + 1) ≃ {v : Fin (k + 2) // v ≠ p0} :=
        (Fintype.equivFinOfCardEq hcard_sub).symm
      let T' : SimpleGraph (Fin (k + 1)) := (T.induce {v : Fin (k + 2) | v ≠ p0}).comap e
      have hIso : T' ≃g T.induce {v : Fin (k + 2) | v ≠ p0} :=
        { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
      have hT' : T'.IsTree := hIso.isTree_iff.mpr hT_sub
      let m' : ℕ := m - 1
      have hp_succ_ne : ∀ i : Fin m', p ⟨i.val + 1, by omega⟩ ≠ p0 := by
        intro i h
        have := congrArg Fin.val (hp_inj h)
        dsimp only at this
        omega
      let p' : Fin m' → Fin (k + 1) := fun i => e.symm ⟨p ⟨i.val + 1, by omega⟩, hp_succ_ne i⟩
      have hp'_inj : Function.Injective p' := by
        intro i j hij
        have h1 := congrArg Fin.val (hp_inj (congrArg Subtype.val (e.symm.injective hij)))
        dsimp only at h1
        exact Fin.ext (by omega)
      have hp'_adj : ∀ i : Fin m', (h : i.val + 1 < m') → T'.Adj (p' i) (p' ⟨i.val + 1, h⟩) := by
        intro i hi
        change T.Adj (e (p' i)).1 (e (p' ⟨i.val + 1, hi⟩)).1
        simpa [p'] using hp_adj ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
      have hcat' : ∀ v : Fin (k + 1), (∃ i : Fin m', v = p' i) ∨ ∃ i : Fin m', T'.Adj v (p' i) := by
        intro v
        rcases hcat (e v).1 with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hi_pos : 1 ≤ i.val := by
            by_contra h0
            have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact (e v).2 (hi.trans (by rw [hi0]))
          left
          refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
          apply e.injective
          apply Subtype.ext
          simp only [p', Equiv.apply_symm_apply]
          have heqi : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
          rw [heqi]; exact hi
        · by_cases hi0 : i.val = 0
          · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi0'] at hi
            have hv_eq_p1 : (e v).1 = p1 := hp0_unique (e v).1 hi.symm
            left
            refine ⟨⟨0, by omega⟩, ?_⟩
            apply e.injective
            apply Subtype.ext
            simpa [p', p1] using hv_eq_p1
          · right
            refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
            change T.Adj (e v).1 (e (p' ⟨i.val - 1, by omega⟩)).1
            simp only [p', Equiv.apply_symm_apply]
            have heqi : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
            rw [heqi]; exact hi
      obtain ⟨lab', hlab'0, hlab'_diff⟩ := ih T' hT' m' p' (by omega) hp'_inj hp'_adj hcat'
      -- Complement labeling: p0 -> 0, v != p0 -> k + 1 - lab' (e.symm ⟨v, _⟩)
      let f : Fin (k + 2) → Fin (k + 2) := fun v =>
        if hv : v = p0 then 0
        else ⟨k + 1 - (lab' (e.symm ⟨v, hv⟩)).val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · exfalso
          have hval := congrArg Fin.val hab
          have hlt := (lab' (e.symm ⟨b, hb⟩)).isLt
          dsimp only at hval; simp at hval; omega
        · exfalso
          have hval := congrArg Fin.val hab
          have hlt := (lab' (e.symm ⟨a, ha⟩)).isLt
          dsimp only at hval; simp at hval; omega
        · have hval := congrArg Fin.val hab
          dsimp only at hval
          have hlt1 := (lab' (e.symm ⟨a, ha⟩)).isLt
          have hlt2 := (lab' (e.symm ⟨b, hb⟩)).isLt
          have h1 : lab' (e.symm ⟨a, ha⟩) = lab' (e.symm ⟨b, hb⟩) := Fin.ext (by omega)
          exact congrArg Subtype.val (e.symm.injective (lab'.injective h1))
      let lab : Fin (k + 2) ≃ Fin (k + 2) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨lab, ?_, ?_⟩
      · change f p0 = 0
        simp [f]
      · intro d hd1 hdk
        by_cases htop : d = k + 1
        · subst htop
          refine ⟨p0, p1, hp_adj ⟨0, by omega⟩ (by dsimp only; omega), ?_⟩
          have hfp0 : (lab p0).val = 0 := by change (f p0).val = 0; simp [f]
          have hp1_ne : p1 ≠ p0 := (hp_adj ⟨0, by omega⟩ (by dsimp only; omega)).ne.symm
          have hfp1 : (lab p1).val = k + 1 := by
            change (f p1).val = k + 1
            dsimp only [f]
            rw [dif_neg hp1_ne]
            dsimp only
            have h1 : lab' (e.symm ⟨p1, hp1_ne⟩) = 0 := by
              simpa [p', p1] using hlab'0
            rw [h1]; simp
          omega
        · obtain ⟨u, v, huv, hdiff⟩ := hlab'_diff d hd1 (by omega)
          -- Note: complementing reverses order, so (lab (e v)).val + d = (lab (e u)).val!
          refine ⟨(e v).1, (e u).1, huv.symm, ?_⟩
          have hfu : (lab (e u).1).val = k + 1 - (lab' u).val := by
            change (f (e u).1).val = k + 1 - (lab' u).val
            dsimp only [f]
            rw [dif_neg (e u).2]
            simp
          have hfv : (lab (e v).1).val = k + 1 - (lab' v).val := by
            change (f (e v).1).val = k + 1 - (lab' v).val
            dsimp only [f]
            rw [dif_neg (e v).2]
            simp
          have hlu := (lab' u).isLt
          have hlv := (lab' v).isLt
          omega

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R4.H1 := by
  intro n T hT hcat
  rcases hcat with ⟨m, p, hm, hp_inj, hp_adj, hcov⟩
  obtain ⟨lab, _, hdiff⟩ := caterpillar_graceful n T hT m p hm hp_inj hp_adj hcov
  let emb : Fin (n + 1) ↪ Fin (2 * n + 1) :=
    ⟨fun i => ⟨(lab i).val, by have := (lab i).isLt; omega⟩, fun a b hab => by
      have hv := congrArg Fin.val hab
      dsimp only at hv
      exact lab.injective (Fin.ext hv)⟩
  refine ⟨emb, fun d hd1 hdn => ?_⟩
  obtain ⟨u, v, huv, hduv⟩ := hdiff d hd1 hdn
  refine ⟨u, v, huv, ?_⟩
  change ((lab u).val + d) % (2 * n + 1) = (lab v).val
  have hlv := (lab v).isLt
  rw [hduv, Nat.mod_eq_of_lt (by omega)]
