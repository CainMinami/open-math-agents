import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R5
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

-- Proof of LovaszConjecture.lovasz_conjecture.R5.H1:
-- Every finite connected abelian-translation-invariant graph (every connected abelian Cayley
-- graph) has a Hamiltonian path, proved by the snake-across-cosets induction on generators.

open SimpleGraph Finset LovaszConjecture
open scoped Classical

private lemma walkOfChain_h1 {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V), L ≠ [] → L.IsChain G.Adj →
      ∃ (a b : V) (p : G.Walk a b), p.support = L
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, a, Walk.nil, rfl⟩
  | a :: b :: t, _, hch => by
      rw [List.isChain_cons_cons] at hch
      obtain ⟨b', c, p, hp⟩ := walkOfChain_h1 G (b :: t) (by simp) hch.2
      have hbb' : b' = b := by
        have hhead := congrArg List.head? hp
        rw [← Walk.cons_tail_support p] at hhead
        exact Option.some.inj hhead
      subst hbb'
      exact ⟨a, c, Walk.cons hch.1 p, by simp [Walk.support_cons, hp]⟩

private lemma hasHamiltonianPath_of_chain_h1 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (L : List V) (hne : L ≠ []) (hnodup : L.Nodup)
    (hchain : L.IsChain G.Adj) (hcov : ∀ x : V, x ∈ L) :
    HasHamiltonianPath G := by
  obtain ⟨a, b, p, hp⟩ := walkOfChain_h1 G L hne hchain
  refine ⟨a, b, p, ?_⟩
  intro v
  rw [hp, List.Nodup.count hnodup, if_pos (hcov v)]

private lemma isChain_reverse_h1 {V : Type*} (G : SimpleGraph V)
    {L : List V} (hch : L.IsChain G.Adj) : L.reverse.IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hch ⊢
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := hch (L.length - 1 - (i + 1)) (by omega)
  have heq : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simpa [heq] using hstep.symm

private lemma isChain_map_h1 {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hf : ∀ x y, G.Adj x y → G.Adj (f x) (f y)) :
    ∀ {L : List V}, L.IsChain G.Adj → (L.map f).IsChain G.Adj
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hch => by
      rw [List.isChain_cons_cons] at hch
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨hf a b hch.1, isChain_map_h1 G f hf hch.2⟩

private lemma isChain_append_of_adj {V : Type*} (G : SimpleGraph V)
    {L₁ L₂ : List V} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (hc₁ : L₁.IsChain G.Adj) (hc₂ : L₂.IsChain G.Adj)
    (hlink : G.Adj (L₁.getLast h₁) (L₂.head h₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  rw [List.isChain_iff_getElem] at hc₁ hc₂ ⊢
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hc₁ i hlt
  · by_cases heq : i + 1 = L₁.length
    · have hleft : (L₁ ++ L₂)[i] = L₁.getLast h₁ := by
        rw [List.getElem_append_left (by omega)]
        simp [List.getLast_eq_getElem, show i = L₁.length - 1 by omega]
      have hright : (L₁ ++ L₂)[i + 1] = L₂.head h₂ := by
        rw [List.getElem_append_right (by omega)]
        have h0 : i + 1 - L₁.length = 0 := by omega
        simp [List.head_eq_getElem, h0]
      rw [hleft, hright]
      exact hlink
    · have hge : L₁.length ≤ i := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hstep := hc₂ (i - L₁.length) (by omega)
      have hidx : i + 1 - L₁.length = i - L₁.length + 1 := by omega
      simpa [hidx] using hstep

private lemma snake_blocks {A : Type} [AddCommGroup A] (G : SimpleGraph A)
    (htrans : ∀ a b c : A, G.Adj b c → G.Adj (a + b) (a + c))
    (g : A) (hg : G.Adj 0 g)
    (H' : AddSubgroup A)
    (L' : List A) (hne' : L' ≠ []) (hnd' : L'.Nodup)
    (hch' : L'.IsChain G.Adj) (hcov' : ∀ x, x ∈ L' ↔ x ∈ H') :
    ∀ (r : ℕ), 1 ≤ r →
      (∀ i j : ℕ, i < j → j < r → ∀ h₁ h₂ : A, h₁ ∈ H' → h₂ ∈ H' →
        i • g + h₁ ≠ j • g + h₂) →
      ∃ (L : List A) (hne : L ≠ []),
        L.Nodup ∧ L.IsChain G.Adj ∧
        (∀ x, x ∈ L ↔ ∃ j < r, ∃ h ∈ H', x = j • g + h) ∧
        (L.getLast hne =
          (r - 1) • g + (if (r - 1) % 2 = 0 then L'.getLast hne' else L'.head hne')) := by
  intro r hr hdisj
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m with
  | zero =>
    refine ⟨L', hne', hnd', hch', ?_, ?_⟩
    · intro x
      rw [hcov']
      constructor
      · intro hx; exact ⟨0, by omega, x, hx, by simp⟩
      · rintro ⟨j, hj, h, hh, rfl⟩
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hh
    · simp
  | succ m ih =>
    have hdisj' : ∀ i j : ℕ, i < j → j < m + 1 → ∀ h₁ h₂ : A, h₁ ∈ H' → h₂ ∈ H' →
        i • g + h₁ ≠ j • g + h₂ :=
      fun i j hij hjm => hdisj i j hij (by omega)
    obtain ⟨Lprev, hne_p, hnd_p, hch_p, hcov_p, hlast_p⟩ := ih (by omega) hdisj'
    let base : List A := if (m + 1) % 2 = 0 then L' else L'.reverse
    let blk : List A := base.map fun h => (m + 1) • g + h
    have hne_base : base ≠ [] := by
      dsimp only [base]; split_ifs
      · exact hne'
      · simp [hne']
    have hne_blk : blk ≠ [] := by simp [blk, hne_base]
    have hnd_base : base.Nodup := by
      dsimp only [base]; split_ifs
      · exact hnd'
      · exact List.nodup_reverse.mpr hnd'
    have hnd_blk : blk.Nodup :=
      hnd_base.map (fun a b hab => add_left_cancel hab)
    have hch_base : base.IsChain G.Adj := by
      dsimp only [base]; split_ifs
      · exact hch'
      · exact isChain_reverse_h1 G hch'
    have hch_blk : blk.IsChain G.Adj :=
      isChain_map_h1 G (fun h => (m + 1) • g + h) (fun a b hab => htrans ((m + 1) • g) a b hab) hch_base
    have hmem_blk : ∀ x, x ∈ blk ↔ ∃ h ∈ H', x = (m + 1) • g + h := by
      intro x
      simp only [blk, List.mem_map]
      constructor
      · rintro ⟨h, hb, rfl⟩
        have hh' : h ∈ L' := by
          dsimp only [base] at hb; split_ifs at hb
          · exact hb
          · exact List.mem_reverse.mp hb
        exact ⟨h, (hcov' h).mp hh', rfl⟩
      · rintro ⟨h, hh, rfl⟩
        have hh' : h ∈ base := by
          dsimp only [base]; split_ifs
          · exact (hcov' h).mpr hh
          · exact List.mem_reverse.mpr ((hcov' h).mpr hh)
        exact ⟨h, hh', rfl⟩
    have hhead_blk : blk.head hne_blk =
        (m + 1) • g + (if m % 2 = 0 then L'.getLast hne' else L'.head hne') := by
      rw [List.head_map]
      congr 1
      apply Option.some.inj
      rw [← List.head?_eq_some_head]
      by_cases hm2 : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        have hb : base = L'.reverse := if_neg hm1
        rw [hb, if_pos hm2, List.head?_reverse, List.getLast?_eq_some_getLast hne']
      · have hm1 : (m + 1) % 2 = 0 := by omega
        have hb : base = L' := if_pos hm1
        rw [hb, if_neg hm2, List.head?_eq_some_head hne']
    have hlast_blk : blk.getLast hne_blk =
        (m + 1) • g + (if (m + 1) % 2 = 0 then L'.getLast hne' else L'.head hne') := by
      rw [List.getLast_map]
      congr 1
      apply Option.some.inj
      rw [← List.getLast?_eq_some_getLast]
      by_cases hm1 : (m + 1) % 2 = 0
      · have hb : base = L' := if_pos hm1
        rw [hb, if_pos hm1, List.getLast?_eq_some_getLast hne']
      · have hb : base = L'.reverse := if_neg hm1
        rw [hb, if_neg hm1, List.getLast?_reverse, List.head?_eq_some_head hne']
    have hlink : G.Adj (Lprev.getLast hne_p) (blk.head hne_blk) := by
      have hlast_p' : Lprev.getLast hne_p =
          m • g + (if m % 2 = 0 then L'.getLast hne' else L'.head hne') := by
        simpa using hlast_p
      rw [hlast_p', hhead_blk]
      have h0 : G.Adj ((m • g + if m % 2 = 0 then L'.getLast hne' else L'.head hne') + 0)
          ((m • g + if m % 2 = 0 then L'.getLast hne' else L'.head hne') + g) :=
        htrans _ 0 g hg
      have heq1 : (m • g + if m % 2 = 0 then L'.getLast hne' else L'.head hne') + 0 =
          m • g + if m % 2 = 0 then L'.getLast hne' else L'.head hne' := add_zero _
      have heq2 : (m • g + if m % 2 = 0 then L'.getLast hne' else L'.head hne') + g =
          (m + 1) • g + if m % 2 = 0 then L'.getLast hne' else L'.head hne' := by
        rw [succ_nsmul]
        abel
      simpa [heq1, heq2] using h0
    have hne_tot : Lprev ++ blk ≠ [] := by simp [hne_p]
    refine ⟨Lprev ++ blk, hne_tot, ?_, isChain_append_of_adj G hne_p hne_blk hch_p hch_blk hlink, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd_p, hnd_blk, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨i, hi, h₁, hh₁, rfl⟩ := (hcov_p x).mp hx
      obtain ⟨h₂, hh₂, heq⟩ := (hmem_blk _).mp hy
      exact hdisj i (m + 1) hi (by omega) h₁ h₂ hh₁ hh₂ heq
    · intro x
      rw [List.mem_append, hcov_p, hmem_blk]
      constructor
      · rintro (⟨j, hj, h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
        · exact ⟨j, by omega, h, hh, rfl⟩
        · exact ⟨m + 1, by omega, h, hh, rfl⟩
      · rintro ⟨j, hj, h, hh, rfl⟩
        by_cases hjm : j < m + 1
        · exact Or.inl ⟨j, hjm, h, hh, rfl⟩
        · have hjeq : j = m + 1 := by omega
          subst hjeq
          exact Or.inr ⟨h, hh, rfl⟩
    · rw [List.getLast_append_of_ne_nil _ hne_blk, hlast_blk]
      simp

private lemma abelian_subgroup_hamPath {A : Type} [Fintype A] [AddCommGroup A] (G : SimpleGraph A)
    (htrans : ∀ a b c : A, G.Adj b c → G.Adj (a + b) (a + c)) :
    ∀ (S : List A), (∀ g ∈ S, G.Adj 0 g) →
      ∃ L : List A, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        ∀ x : A, x ∈ L ↔ x ∈ AddSubgroup.closure (S.toFinset : Set A)
  | [], _ => by
    refine ⟨[0], by simp, by simp, by simp, fun x => ?_⟩
    simp
  | g :: S', hS => by
    have hg : G.Adj 0 g := hS g (by simp)
    have hS' : ∀ s ∈ S', G.Adj 0 s := fun s hs => hS s (by simp [hs])
    obtain ⟨L', hne', hnd', hch', hcov'⟩ := abelian_subgroup_hamPath G htrans S' hS'
    let H' : AddSubgroup A := AddSubgroup.closure (S'.toFinset : Set A)
    have hex_r : ∃ k : ℕ, 0 < k ∧ k • g ∈ H' := by
      have hnot_inj : ¬ Function.Injective (fun k : ℕ => k • g) := by
        intro hinj
        have : Finite ℕ := Finite.of_injective _ hinj
        exact not_finite ℕ
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      obtain ⟨i, j, hij, hne⟩ := hnot_inj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨j - i, by omega, ?_⟩
        have hsub : (j - i) • g = 0 := by
          have h1 : (j - i) • g + i • g = j • g := by
            rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
          rw [← hij] at h1
          exact add_right_cancel (h1.trans (zero_add _).symm)
        rw [hsub]; exact H'.zero_mem
      · refine ⟨i - j, by omega, ?_⟩
        have hsub : (i - j) • g = 0 := by
          have h1 : (i - j) • g + j • g = i • g := by
            rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
          rw [hij] at h1
          exact add_right_cancel (h1.trans (zero_add _).symm)
        rw [hsub]; exact H'.zero_mem
    let r := Nat.find hex_r
    have hr_spec : 0 < r ∧ r • g ∈ H' := Nat.find_spec hex_r
    have hr_min : ∀ k : ℕ, 0 < k → k < r → k • g ∉ H' := fun k hk hlt hmem =>
      Nat.find_min hex_r hlt ⟨hk, hmem⟩
    have hdisj : ∀ i j : ℕ, i < j → j < r → ∀ h₁ h₂ : A, h₁ ∈ H' → h₂ ∈ H' →
        i • g + h₁ ≠ j • g + h₂ := by
      intro i j hij hjr h₁ h₂ hh₁ hh₂ heq
      have hdiff : (j - i) • g = h₁ - h₂ := by
        have h1 : (j - i) • g + i • g = j • g := by
          rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
        have h2 : (j - i) • g + h₂ = h₁ := by
          have h3 : (j - i) • g + (i • g + h₂) = j • g + h₂ := by
            rw [← add_assoc, h1]
          rw [← heq] at h3
          have h4 : (j - i) • g + h₂ + i • g = h₁ + i • g := by
            calc (j - i) • g + h₂ + i • g = (j - i) • g + (i • g + h₂) := by abel
              _ = i • g + h₁ := h3
              _ = h₁ + i • g := by abel
          exact add_right_cancel h4
        rw [← h2]; abel
      exact hr_min (j - i) (by omega) (by omega) (by rw [hdiff]; exact H'.sub_mem hh₁ hh₂)
    obtain ⟨L, hne, hnd, hch, hcov, _⟩ :=
      snake_blocks G htrans g hg H' L' hne' hnd' hch' hcov' r hr_spec.1 hdisj
    refine ⟨L, hne, hnd, hch, fun x => ?_⟩
    rw [hcov]
    let H := AddSubgroup.closure (((g :: S').toFinset : Finset A) : Set A)
    have hle : H' ≤ H := AddSubgroup.closure_mono (by intro y hy; simp at hy ⊢; exact Or.inr hy)
    have hgH : g ∈ H := AddSubgroup.subset_closure (by simp)
    constructor
    · rintro ⟨j, _, h, hh, rfl⟩
      exact H.add_mem (H.nsmul_mem hgH j) (hle hh)
    · intro hxH
      let U : AddSubgroup A := {
        carrier := {y | ∃ j < r, ∃ h ∈ H', y = j • g + h}
        zero_mem' := ⟨0, hr_spec.1, 0, H'.zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨j₁, hj₁, h₁, hh₁, rfl⟩ ⟨j₂, hj₂, h₂, hh₂, rfl⟩
          by_cases hsum : j₁ + j₂ < r
          · refine ⟨j₁ + j₂, hsum, h₁ + h₂, H'.add_mem hh₁ hh₂, ?_⟩
            rw [add_nsmul]; abel
          · refine ⟨j₁ + j₂ - r, by omega, r • g + h₁ + h₂,
              H'.add_mem (H'.add_mem hr_spec.2 hh₁) hh₂, ?_⟩
            have h1 : (j₁ + j₂ - r) • g + r • g = (j₁ + j₂) • g := by
              rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
            calc j₁ • g + h₁ + (j₂ • g + h₂) = (j₁ + j₂) • g + h₁ + h₂ := by rw [add_nsmul]; abel
              _ = ((j₁ + j₂ - r) • g + r • g) + h₁ + h₂ := by rw [h1]
              _ = (j₁ + j₂ - r) • g + (r • g + h₁ + h₂) := by abel
        neg_mem' := by
          rintro _ ⟨j, hj, h, hh, rfl⟩
          by_cases hj0 : j = 0
          · subst hj0
            refine ⟨0, hr_spec.1, -h, H'.neg_mem hh, ?_⟩
            simp
          · refine ⟨r - j, by omega, -(r • g) - h, H'.sub_mem (H'.neg_mem hr_spec.2) hh, ?_⟩
            have h1 : (r - j) • g + j • g = r • g := by
              rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
            have h2 : (r - j) • g - r • g = -(j • g) := by
              have h3 := congrArg (fun z => z - r • g - j • g) h1
              abel_nf at h3 ⊢
              simpa using h3
            calc -(j • g + h) = -(j • g) - h := by abel
              _ = ((r - j) • g - r • g) - h := by rw [← h2]
              _ = (r - j) • g + (-(r • g) - h) := by abel
      }
      have hHU : H ≤ U := by
        rw [AddSubgroup.closure_le]
        intro y hy
        simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with hy_eq | hy'
        · rw [hy_eq]
          by_cases hr1 : 1 < r
          · exact ⟨1, hr1, 0, H'.zero_mem, by simp⟩
          · have hreq1 : r = 1 := by omega
            have hgH' : g ∈ H' := by simpa [hreq1] using hr_spec.2
            exact ⟨0, hr_spec.1, g, hgH', by simp⟩
        · exact ⟨0, hr_spec.1, y, AddSubgroup.subset_closure hy', by simp⟩
      exact hHU hxH

private lemma solve_abelian_group {A : Type} [Fintype A] [AddCommGroup A]
    (G : SimpleGraph A) (hconn : G.Connected)
    (htrans : ∀ a b c : A, G.Adj b c → G.Adj (a + b) (a + c)) :
    HasHamiltonianPath G := by
  let S : List A := (G.neighborFinset 0).toList
  have hS : ∀ g ∈ S, G.Adj 0 g := by
    intro g hg
    exact (mem_neighborFinset G 0 g).mp (Finset.mem_toList.mp hg)
  obtain ⟨L, hne, hnd, hch, hcov⟩ := abelian_subgroup_hamPath G htrans S hS
  have hall : ∀ x : A, x ∈ L := by
    intro x
    rw [hcov]
    obtain ⟨p⟩ := hconn 0 x
    suffices hwalk : ∀ {a b : A} (q : G.Walk a b),
        a ∈ AddSubgroup.closure (S.toFinset : Set A) →
        b ∈ AddSubgroup.closure (S.toFinset : Set A) by
      exact hwalk p (AddSubgroup.zero_mem _)
    intro a b q
    induction q with
    | nil => exact fun h => h
    | @cons u v w huv q' ih =>
      intro hu
      apply ih
      have hdiff : G.Adj 0 (v - u) := by
        have h1 := htrans (-u) u v huv
        have heq1 : -u + u = 0 := neg_add_cancel u
        have heq2 : -u + v = v - u := by abel
        rwa [heq1, heq2] at h1
      have hmem_S : v - u ∈ AddSubgroup.closure (S.toFinset : Set A) := by
        apply AddSubgroup.subset_closure
        simp only [Finset.mem_coe, List.mem_toFinset, S, Finset.mem_toList, mem_neighborFinset]
        exact hdiff
      have hv : v = (v - u) + u := by abel
      rw [hv]
      exact AddSubgroup.add_mem _ hmem_S hu
  exact hasHamiltonianPath_of_chain_h1 G L hne hnd hch hall

theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_R5.H1 := by
  intro n G hn hconn hab
  obtain ⟨A, inst, e, htrans⟩ := hab
  let _ : AddCommGroup A := inst
  let _ : Fintype A := Fintype.ofEquiv (Fin n) e.symm
  let GA : SimpleGraph A := SimpleGraph.comap e G
  let fGA : GA ≃g G := { toEquiv := e, map_rel_iff' := by intro a b; rfl }
  have hconnA : GA.Connected := by
    have : Nonempty (Fin n) := hconn.nonempty
    exact {
      preconnected := fun x y => by
        have hr := (hconn (e x) (e y)).map fGA.symm.toHom
        have hx : fGA.symm.toHom (e x) = x := e.symm_apply_apply x
        have hy : fGA.symm.toHom (e y) = y := e.symm_apply_apply y
        rwa [hx, hy] at hr
      nonempty := ⟨e.symm (Classical.arbitrary (Fin n))⟩
    }
  have htransA : ∀ a b c : A, GA.Adj b c → GA.Adj (a + b) (a + c) := htrans
  obtain ⟨a, b, p, hp⟩ := solve_abelian_group GA hconnA htransA
  refine ⟨fGA a, fGA b, p.map fGA.toHom, ?_⟩
  intro w
  rw [Walk.support_map]
  have hw : w = fGA.toHom (fGA.symm w) := (fGA.apply_symm_apply w).symm
  have hinj : Function.Injective fGA.toHom := fGA.injective
  rw [hw, List.count_map_of_injective _ _ hinj]
  exact hp (fGA.symm w)
