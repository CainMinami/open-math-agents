import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

section PathEngine

private theorem polygon_copy {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (p : Fin k → V) (ein : Function.Injective p) (along : ∀ i : Fin k, G.Adj (p i) (p (i + 1))) :
    cycleGraph k ⊑ G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨⟨⟨p, ?_⟩, ein⟩⟩
  intro i j edge
  rcases cycleGraph_adj.mp edge with e | e
  · rw [sub_eq_iff_eq_add'.mp e]
    exact (along j).symm
  · rw [sub_eq_iff_eq_add'.mp e]
    exact along i

private def IsWalk {V : Type*} (G : SimpleGraph V) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  ∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)

private def IsSimplePath {V : Type*} (G : SimpleGraph V) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  IsWalk G d p ∧ Function.Injective p

-- Two distinct simple paths with the same endpoints yield a simple cycle of length ≤ p + q.
private theorem two_distinct_paths_cycle {V : Type*} {G : SimpleGraph V} {p q : ℕ}
    {P : Fin (p + 1) → V} {Q : Fin (q + 1) → V}
    (hP : IsSimplePath G p P) (hQ : IsSimplePath G q Q)
    (hstart : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (hend : P ⟨p, by omega⟩ = Q ⟨q, by omega⟩)
    (hne : p ≠ q ∨ ∃ i : ℕ, ∃ hi : i ≤ p, ∃ hi' : i ≤ q, P ⟨i, by omega⟩ ≠ Q ⟨i, by omega⟩) :
    ∃ L : ℕ, 3 ≤ L ∧ L ≤ p + q ∧ cycleGraph L ⊑ G := by
  have hex_div : ∃ r : ℕ, ∃ hrp : r < p, ∃ hrq : r < q, P ⟨r + 1, by omega⟩ ≠ Q ⟨r + 1, by omega⟩ := by
    by_contra! hall
    have hagree : ∀ i : ℕ, (hip : i ≤ p) → (hiq : i ≤ q) → P ⟨i, by omega⟩ = Q ⟨i, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _ _; exact hstart
      | succ j ih =>
        intro hjp hjq
        exact hall j (by omega) (by omega)
    rcases hne with hpq | ⟨i, hip, hiq, hdiff⟩
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have h1 := hagree p (le_refl p) (by omega)
        have h2 : Q ⟨p, by omega⟩ = Q ⟨q, by omega⟩ := h1.symm.trans hend
        have h3 := congrArg Fin.val (hQ.2 h2)
        dsimp at h3; omega
      · have h1 := hagree q (by omega) (le_refl q)
        have h2 : P ⟨q, by omega⟩ = P ⟨p, by omega⟩ := h1.trans hend.symm
        have h3 := congrArg Fin.val (hP.2 h2)
        dsimp at h3; omega
    · exact hdiff (hagree i hip hiq)
  let r := Nat.find hex_div
  have hr_spec := Nat.find_spec hex_div
  have hr_lt_p : r < p := hr_spec.1
  have hr_lt_q : r < q := hr_spec.2.1
  have hr_ne : P ⟨r + 1, by omega⟩ ≠ Q ⟨r + 1, by omega⟩ := hr_spec.2.2
  have hr_eq : P ⟨r, by omega⟩ = Q ⟨r, by omega⟩ := by
    by_cases hr0 : r = 0
    · have hp0 : (⟨r, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext hr0
      have hq0 : (⟨r, by omega⟩ : Fin (q + 1)) = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hp0, hq0]; exact hstart
    · have hmin := Nat.find_min hex_div (show r - 1 < r by omega)
      push Not at hmin
      have heq := hmin (by omega) (by omega)
      have hp1 : (⟨r - 1 + 1, by omega⟩ : Fin (p + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hq1 : (⟨r - 1 + 1, by omega⟩ : Fin (q + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hp1, hq1] at heq
      exact heq
  have hex_meet : ∃ a : ℕ, r < a ∧ ∃ ha : a ≤ p, ∃ b : ℕ, r < b ∧ ∃ hb : b ≤ q, P ⟨a, by omega⟩ = Q ⟨b, by omega⟩ :=
    ⟨p, hr_lt_p, le_refl p, q, hr_lt_q, le_refl q, hend⟩
  let a := Nat.find hex_meet
  have ha_spec := Nat.find_spec hex_meet
  have ha_gt : r < a := ha_spec.1
  have ha_le : a ≤ p := ha_spec.2.1
  obtain ⟨b, hb_gt, hb_le, hab_eq⟩ := ha_spec.2.2
  let L := (a - r) + (b - r)
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have ha1 : a = r + 1 := by omega
    have hb1 : b = r + 1 := by omega
    have h1 : (⟨a, by omega⟩ : Fin (p + 1)) = ⟨r + 1, by omega⟩ := Fin.ext ha1
    have h2 : (⟨b, by omega⟩ : Fin (q + 1)) = ⟨r + 1, by omega⟩ := Fin.ext hb1
    rw [h1, h2] at hab_eq
    exact hr_ne hab_eq
  have hLle : L ≤ p + q := by omega
  have : NeZero L := ⟨by omega⟩
  let cyc : Fin L → V := fun i =>
    if hi : i.val ≤ a - r then P ⟨r + i.val, by omega⟩
    else Q ⟨r + L - i.val, by omega⟩
  refine ⟨L, hL3, hLle, polygon_copy G (by omega) cyc ?_ ?_⟩
  · intro i j hij
    by_cases hi : i.val ≤ a - r <;> by_cases hj : j.val ≤ a - r
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      have hv := congrArg Fin.val (hP.2 hij)
      dsimp at hv; apply Fin.ext; omega
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      by_cases hi0 : i.val = 0
      · have hidx : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx, hr_eq] at hij
        have hv := congrArg Fin.val (hQ.2 hij)
        dsimp at hv; omega
      · by_cases hia : i.val = a - r
        · have hidx : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx, hab_eq] at hij
          have hv := congrArg Fin.val (hQ.2 hij)
          dsimp at hv; omega
        · have hmin := Nat.find_min hex_meet (show r + i.val < a by omega)
          exfalso
          exact hmin ⟨by omega, by omega, r + L - j.val, by omega, by omega, hij⟩
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      by_cases hj0 : j.val = 0
      · have hidx : (⟨r + j.val, by omega⟩ : Fin (p + 1)) = ⟨r, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx, hr_eq] at hij
        have hv := congrArg Fin.val (hQ.2 hij)
        dsimp at hv; omega
      · by_cases hja : j.val = a - r
        · have hidx : (⟨r + j.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx, hab_eq] at hij
          have hv := congrArg Fin.val (hQ.2 hij)
          dsimp at hv; omega
        · have hmin := Nat.find_min hex_meet (show r + j.val < a by omega)
          exfalso
          exact hmin ⟨by omega, by omega, r + L - i.val, by omega, by omega, hij.symm⟩
    · simp only [cyc, hi, hj, ↓reduceDIte] at hij
      have hv := congrArg Fin.val (hQ.2 hij)
      dsimp at hv; apply Fin.ext; omega
  · intro i
    have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : i.val + 1 = L
    · have hsucc : (i + 1 : Fin L) = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add, h1, hlast, Nat.mod_self]
      rw [hsucc]
      have h0_le : (0 : ℕ) ≤ a - r := Nat.zero_le _
      by_cases hi_le : i.val ≤ a - r
      · simp only [cyc, hi_le, h0_le, ↓reduceDIte, Nat.add_zero]
        have hidx1 : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx1, hab_eq, hr_eq]
        have hq := hQ.1 ⟨r, hr_lt_q⟩
        have hidx2 : (⟨b, by omega⟩ : Fin (q + 1)) = (⟨r, hr_lt_q⟩ : Fin q).succ := by
          apply Fin.ext; dsimp; omega
        rw [hidx2]
        exact hq.symm
      · simp only [cyc, hi_le, h0_le, ↓reduceDIte, Nat.add_zero]
        rw [hr_eq]
        have hq := hQ.1 ⟨r, hr_lt_q⟩
        have hidx : (⟨r + L - i.val, by omega⟩ : Fin (q + 1)) = (⟨r, hr_lt_q⟩ : Fin q).succ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]
        exact hq.symm
    · have hsucc_val : (i + 1 : Fin L).val = i.val + 1 := by
        rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hi1 : i.val + 1 ≤ a - r
      · have hi0 : i.val ≤ a - r := by omega
        simp only [cyc, hi0, hsucc_val, hi1, ↓reduceDIte]
        have hp := hP.1 ⟨r + i.val, by omega⟩
        have hidx1 : (⟨r + i.val, by omega⟩ : Fin p).castSucc = ⟨r + i.val, by omega⟩ := rfl
        have hidx2 : (⟨r + i.val, by omega⟩ : Fin p).succ = ⟨r + (i.val + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        simpa [hidx1, hidx2] using hp
      · by_cases hi0 : i.val = a - r
        · have hi0' : i.val ≤ a - r := by omega
          simp only [cyc, hi0', hsucc_val, hi1, ↓reduceDIte]
          have hidx_a : (⟨r + i.val, by omega⟩ : Fin (p + 1)) = ⟨a, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx_a, hab_eq]
          have hq := hQ.1 ⟨b - 1, by omega⟩
          have hq1 : (⟨b - 1, by omega⟩ : Fin q).castSucc = ⟨r + L - (i.val + 1), by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have hq2 : (⟨b - 1, by omega⟩ : Fin q).succ = ⟨b, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hq1, hq2] at hq
          exact hq.symm
        · have hi0' : ¬ i.val ≤ a - r := by omega
          simp only [cyc, hi0', hsucc_val, hi1, ↓reduceDIte]
          have hq := hQ.1 ⟨r + L - (i.val + 1), by omega⟩
          have hq1 : (⟨r + L - (i.val + 1), by omega⟩ : Fin q).castSucc = ⟨r + L - (i.val + 1), by omega⟩ := rfl
          have hq2 : (⟨r + L - (i.val + 1), by omega⟩ : Fin q).succ = ⟨r + L - i.val, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hq1, hq2] at hq
          exact hq.symm


private theorem no_c3_of_hyp {V : Type*} (G : SimpleGraph V)
    (h3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) : ¬ cycleGraph 3 ⊑ G := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 3).Adj (0 : Fin 3) 1 := by decide
  have h12 : (cycleGraph 3).Adj (1 : Fin 3) 2 := by decide
  have h20 : (cycleGraph 3).Adj (2 : Fin 3) 0 := by decide
  exact h3 (f 0) (f 1) (f 2) (f.toHom.map_rel h01) (f.toHom.map_rel h12) (f.toHom.map_rel h20)

private theorem no_c4_of_hyp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) : ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have h23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by decide
  have h30 : (cycleGraph 4).Adj (3 : Fin 4) 0 := by decide
  have h02 : f 0 ≠ f 2 := fun h => by have := f.injective h; exact absurd this (by decide)
  have h13 : f 1 ≠ f 3 := fun h => by have := f.injective h; exact absurd this (by decide)
  have hsub : ({f 1, f 3} : Finset V) ⊆ G.neighborFinset (f 0) ∩ G.neighborFinset (f 2) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (f.toHom.map_rel h01),
        (mem_neighborFinset G _ _).mpr (f.toHom.map_rel h12).symm⟩
    · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr (f.toHom.map_rel h30).symm,
        (mem_neighborFinset G _ _).mpr (f.toHom.map_rel h23)⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair h13] at h2
  have := h4 (f 0) (f 2) h02
  omega



-- Convert cycleGraph m ⊑ G (m ≥ 3) into a SimpleGraph.Walk cycle of length m
private theorem walk_of_path {V : Type*} (G : SimpleGraph V) :
    ∀ (d : ℕ) (p : Fin (d + 1) → V), IsWalk G d p →
    ∃ w : G.Walk (p ⟨0, by omega⟩) (p ⟨d, by omega⟩),
      w.length = d ∧ w.support = List.ofFn p := by
  intro d
  induction d with
  | zero =>
    intro p _
    refine ⟨.nil, rfl, ?_⟩
    simp [List.ofFn_succ]
  | succ k ih =>
    intro p hp
    let p' : Fin (k + 1) → V := fun i => p i.succ
    have hp' : IsWalk G k p' := fun i => hp i.succ
    obtain ⟨w', hlen', hsup'⟩ := ih p' hp'
    have h01 : G.Adj (p ⟨0, by omega⟩) (p' ⟨0, by omega⟩) := hp ⟨0, by omega⟩
    refine ⟨.cons h01 w', by rw [Walk.length_cons, hlen'], ?_⟩
    rw [Walk.support_cons, hsup', List.ofFn_succ (f := p)]
    rfl


private theorem exists_walk_cycle_of_copy {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (hcopy : cycleGraph m ⊑ G) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = m := by
  rcases hcopy with ⟨f⟩
  have hstep : ∀ i : ℕ, (hi : i < m) →
      G.Adj (f ⟨i, hi⟩) (f ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i hi
    apply f.toHom.map_rel
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    rw [cycleGraph_adj]
    right
    rw [sub_eq_iff_eq_add]
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (show 1 < r + 2 by omega), Nat.add_comm]
  let p : Fin m → V := fun i => f ⟨i.val, i.isLt⟩
  have hp_walk : IsWalk G (m - 1) (fun i => f ⟨i.val, by omega⟩) := by
    intro i
    have h := hstep i.val (by omega)
    have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using h
  obtain ⟨w, hlen, hsup⟩ := walk_of_path G (m - 1) (fun i => f ⟨i.val, by omega⟩) hp_walk
  have hback : G.Adj (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩) := by
    have h := hstep (m - 1) (by omega)
    have hmod : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using h
  let c : G.Walk (f ⟨0, by omega⟩) (f ⟨0, by omega⟩) := w.concat hback
  have hclen : c.length = m := by simp [c, Walk.length_concat, hlen]; omega
  have hcsup : c.support = List.ofFn (fun i : Fin m => f i) ++ [f ⟨0, by omega⟩] := by
    rw [Walk.support_concat, hsup]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
  have hnodup_fn : (List.ofFn (fun i : Fin m => f i)).Nodup := by
    rw [List.nodup_ofFn]
    exact f.injective
  have htail : c.support.tail.Nodup := by
    rw [hcsup]
    have hcons : List.ofFn (fun i : Fin m => f i) =
        f ⟨0, by omega⟩ :: List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ j => simp
    rw [hcons, List.cons_append, List.tail_cons]
    have hcons_nd : (f ⟨0, by omega⟩ :: List.ofFn (fun i : Fin (m - 1) => f ⟨i.val + 1, by omega⟩)).Nodup :=
      hcons ▸ hnodup_fn
    rw [List.nodup_cons] at hcons_nd
    rw [List.nodup_append]
    refine ⟨hcons_nd.2, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    intro hEq
    subst hEq
    exact hcons_nd.1 hx
  -- Any closed walk with support.tail.Nodup and length ≥ 3 is a cycle!
  have htrail : c.IsTrail := by
    rw [Walk.isTrail_def]
    -- Use Mathlib's Walk.IsCycle or prove edges.Nodup from support.tail.Nodup + length ≥ 3
    -- Since all m vertices in c.support.dropLast are distinct and m ≥ 3, consecutive unordered pairs are distinct!
    have hlen_edges : c.edges.length = m := by rw [Walk.length_edges, hclen]
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    dsimp only at heq
    have hi' : i.val < m := by omega
    have hj' : j.val < m := by omega
    have hedge_at : ∀ k (hk : k < m),
        c.edges[k]'(by omega) = s(f ⟨k, hk⟩, f ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      intro k hk
      have hget := Walk.getElem_edges (p := c) (i := k) (by rw [Walk.length_edges, hclen]; exact hk)
      have hv1 : c.getVert k = f ⟨k, hk⟩ := by
        rw [c.getVert_eq_support_getElem (by omega)]
        simp only [hcsup]
        rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
      have hv2 : c.getVert (k + 1) = f ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        rw [c.getVert_eq_support_getElem (by omega)]
        simp only [hcsup]
        by_cases hlast : k + 1 < m
        · rw [List.getElem_append_left (by simp [hlast]), List.getElem_ofFn]
          congr 1
          apply Fin.ext
          exact (Nat.mod_eq_of_lt hlast).symm
        · have hkm : k + 1 = m := by omega
          rw [List.getElem_append_right (by simp [hkm])]
          simp [List.length_ofFn, hkm, Nat.mod_self]
      rw [hget, hv1, hv2]
    rw [hedge_at i.val hi', hedge_at j.val hj', Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (congrArg (fun z : Fin m => z.val) (f.injective h1))
    · have e1 := congrArg (fun z : Fin m => z.val) (f.injective h1)
      have e2 := congrArg (fun z : Fin m => z.val) (f.injective h2)
      dsimp at e1 e2
      by_cases h1lt : i.val + 1 < m <;> by_cases h2lt : j.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1lt] at e2; rw [Nat.mod_eq_of_lt h2lt] at e1; omega
      · rw [Nat.mod_eq_of_lt h1lt] at e2; have : j.val + 1 = m := by omega
        rw [this, Nat.mod_self] at e1; omega
      · rw [Nat.mod_eq_of_lt h2lt] at e1; have : i.val + 1 = m := by omega
        rw [this, Nat.mod_self] at e2; omega
      · omega
  refine ⟨f ⟨0, by omega⟩, c, ?_, hclen⟩
  rw [Walk.isCycle_def]
  refine ⟨htrail, ?_, htail⟩
  intro hnil
  rw [hnil] at hclen
  simp at hclen
  omega



end PathEngine

/- ### Explicit 22-vertex depth-3 vertex Moore tree -/

private inductive VTree3Idx : Type
  | root
  | l1 (c : Fin 3)
  | l2 (c : Fin 3) (b1 : Bool)
  | l3 (c : Fin 3) (b1 b2 : Bool)
  deriving DecidableEq

private def allFin3 : List (Fin 3) := [0, 1, 2]
private def allBools : List Bool := [false, true]

private def allVTree3List : List VTree3Idx :=
  [VTree3Idx.root] ++
  (allFin3.map VTree3Idx.l1) ++
  (allFin3.flatMap fun c => allBools.map fun b1 => VTree3Idx.l2 c b1) ++
  (allFin3.flatMap fun c => allBools.flatMap fun b1 => allBools.map fun b2 => VTree3Idx.l3 c b1 b2)

private lemma allVTree3List_nodup : allVTree3List.Nodup := by decide
private lemma allVTree3List_len : allVTree3List.length = 22 := by decide
private lemma mem_allVTree3List (t : VTree3Idx) : t ∈ allVTree3List := by
  cases t with
  | root => decide
  | l1 c => fin_cases c <;> decide
  | l2 c b1 => fin_cases c <;> cases b1 <;> decide
  | l3 c b1 b2 => fin_cases c <;> cases b1 <;> cases b2 <;> decide

private instance : Fintype VTree3Idx :=
  ⟨⟨allVTree3List, allVTree3List_nodup⟩, mem_allVTree3List⟩

private lemma card_VTree3Idx : Fintype.card VTree3Idx = 22 := allVTree3List_len

private def VTree3Idx.depth : VTree3Idx → ℕ
  | root => 0
  | l1 _ => 1
  | l2 _ _ => 2
  | l3 _ _ _ => 3

private lemma three_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (r : V) :
    ∃ f : Fin 3 → V, Function.Injective f ∧ (∀ c, G.Adj r (f c)) := by
  have hcard : (G.neighborFinset r).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg r]
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first | rfl | exact absurd hij hab | exact absurd hij hab.symm
            | exact absurd hij hac | exact absurd hij hac.symm
            | exact absurd hij hbc | exact absurd hij hbc.symm
  · intro i
    have hmem : (![a, b, c] i) ∈ G.neighborFinset r := by rw [hS]; fin_cases i <;> simp
    exact (mem_neighborFinset G r _).mp hmem

private lemma two_other_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (x p : V) (hxp : G.Adj x p) :
    ∃ f : Bool → V, f false ≠ f true ∧ (∀ b, G.Adj x (f b)) ∧ (∀ b, f b ≠ p) := by
  let S := (G.neighborFinset x).erase p
  have hp : p ∈ G.neighborFinset x := (mem_neighborFinset G x p).mpr hxp
  have hcard : S.card = 2 := by
    rw [Finset.card_erase_of_mem hp, card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard
  refine ⟨fun c => if c then b else a, ?_, ?_, ?_⟩
  · simpa using hab
  · intro c
    have hmem : (if c then b else a) ∈ S := by rw [hSab]; cases c <;> simp
    exact (mem_neighborFinset G x _).mp (Finset.mem_of_mem_erase hmem)
  · intro c
    have hmem : (if c then b else a) ∈ S := by rw [hSab]; cases c <;> simp
    exact (Finset.mem_erase.mp hmem).1

private structure VertexMooreTree3 {V : Type*} (G : SimpleGraph V) where
  T : VTree3Idx → V
  adj_l1 : ∀ c, G.Adj (T .root) (T (.l1 c))
  adj_l2 : ∀ c b1, G.Adj (T (.l1 c)) (T (.l2 c b1))
  adj_l3 : ∀ c b1 b2, G.Adj (T (.l2 c b1)) (T (.l3 c b1 b2))
  inj_l1 : Function.Injective (fun c => T (.l1 c))
  ne_l2_par : ∀ c b1, T (.l2 c b1) ≠ T .root
  ne_l2 : ∀ c, T (.l2 c false) ≠ T (.l2 c true)
  ne_l3_par : ∀ c b1 b2, T (.l3 c b1 b2) ≠ T (.l1 c)
  ne_l3 : ∀ c b1, T (.l3 c b1 false) ≠ T (.l3 c b1 true)

private noncomputable def buildVertexMooreTree3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (r : V) : VertexMooreTree3 G := by
  let f1 := Classical.choose (three_neighbors G hdeg r)
  have hf1 := Classical.choose_spec (three_neighbors G hdeg r)
  let f2 : Fin 3 → Bool → V := fun c =>
    Classical.choose (two_other_neighbors G hdeg (f1 c) r (hf1.2 c).symm)
  have hf2 := fun c => Classical.choose_spec (two_other_neighbors G hdeg (f1 c) r (hf1.2 c).symm)
  let f3 : Fin 3 → Bool → Bool → V := fun c b1 =>
    Classical.choose (two_other_neighbors G hdeg (f2 c b1) (f1 c) ((hf2 c).2.1 b1).symm)
  have hf3 := fun c b1 => Classical.choose_spec (two_other_neighbors G hdeg (f2 c b1) (f1 c) ((hf2 c).2.1 b1).symm)
  refine
    { T := fun
        | .root => r
        | .l1 c => f1 c
        | .l2 c b1 => f2 c b1
        | .l3 c b1 b2 => f3 c b1 b2
      adj_l1 := hf1.2
      adj_l2 := fun c b1 => (hf2 c).2.1 b1
      adj_l3 := fun c b1 b2 => (hf3 c b1).2.1 b2
      inj_l1 := hf1.1
      ne_l2_par := fun c b1 => (hf2 c).2.2 b1
      ne_l2 := fun c => (hf2 c).1
      ne_l3_par := fun c b1 b2 => (hf3 c b1).2.2 b2
      ne_l3 := fun c b1 => (hf3 c b1).1 }

private def vpath3 {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree3 G) (t : VTree3Idx) :
    Fin (t.depth + 1) → V :=
  match t with
  | .root => fun _ => M.T .root
  | .l1 c => fun i => if i.val = 0 then M.T .root else M.T (.l1 c)
  | .l2 c b1 => fun i => if i.val = 0 then M.T .root else if i.val = 1 then M.T (.l1 c) else M.T (.l2 c b1)
  | .l3 c b1 b2 => fun i =>
      if i.val = 0 then M.T .root else if i.val = 1 then M.T (.l1 c)
      else if i.val = 2 then M.T (.l2 c b1) else M.T (.l3 c b1 b2)

private lemma vpath3_start {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree3 G) (t : VTree3Idx) :
    vpath3 M t ⟨0, by omega⟩ = M.T .root := by cases t <;> rfl

private lemma vpath3_end {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree3 G) (t : VTree3Idx) :
    vpath3 M t ⟨t.depth, by omega⟩ = M.T t := by cases t <;> rfl

private lemma vpath3_walk {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree3 G) (t : VTree3Idx) :
    IsWalk G t.depth (vpath3 M t) := by
  cases t with
  | root => intro i; exact Fin.elim0 i
  | l1 c => intro i; fin_cases i; exact M.adj_l1 c
  | l2 c b1 => intro i; fin_cases i; exact M.adj_l1 c; exact M.adj_l2 c b1
  | l3 c b1 b2 => intro i; fin_cases i; exact M.adj_l1 c; exact M.adj_l2 c b1; exact M.adj_l3 c b1 b2

private lemma vpath3_nb {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree3 G) (t : VTree3Idx) :
    ∀ i : ℕ, (hi : i + 2 ≤ t.depth) → vpath3 M t ⟨i, by omega⟩ ≠ vpath3 M t ⟨i + 2, by omega⟩ := by
  cases t with
  | root => intro i hi; simp [VTree3Idx.depth] at hi
  | l1 _ => intro i hi; simp [VTree3Idx.depth] at hi
  | l2 c b1 =>
    intro i hi; have : i = 0 := by simp [VTree3Idx.depth] at hi; omega
    subst this; exact (M.ne_l2_par c b1).symm
  | l3 c b1 b2 =>
    intro i hi; have : i = 0 ∨ i = 1 := by simp [VTree3Idx.depth] at hi; omega
    rcases this with rfl | rfl
    · exact (M.ne_l2_par c b1).symm
    · exact (M.ne_l3_par c b1 b2).symm

private theorem nb_walk_simple_g7 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    {d : ℕ} (hd : d ≤ 6) {p : Fin (d + 1) → V}
    (hw : IsWalk G d p)
    (hnb : ∀ i : ℕ, (hi : i + 2 ≤ d) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩) :
    IsSimplePath G d p := by
  refine ⟨hw, ?_⟩
  by_contra hnot
  have hex : ∃ L : ℕ, 1 ≤ L ∧ ∃ i : ℕ, ∃ hi : i + L ≤ d, p ⟨i, by omega⟩ = p ⟨i + L, by omega⟩ := by
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a.val, by omega, by
        have h1 : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (d + 1)) = b := by apply Fin.ext; dsimp; omega
        rw [h1]; exact hab⟩
    · exact ⟨a.val - b.val, by omega, b.val, by omega, by
        have h1 : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (d + 1)) = a := by apply Fin.ext; dsimp; omega
        rw [h1]; exact hab.symm⟩
  let L := Nat.find hex
  obtain ⟨hL1, i, hi, heq⟩ := Nat.find_spec hex
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have : L = 1 ∨ L = 2 := by omega
    rcases this with h1 | h2
    · have hidx : (⟨i + L, by omega⟩ : Fin (d + 1)) = ⟨i + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at heq; exact (hw ⟨i, by omega⟩).ne heq
    · have hidx : (⟨i + L, by omega⟩ : Fin (d + 1)) = ⟨i + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at heq; exact hnb i (by omega) heq
  have : NeZero L := ⟨by omega⟩
  have hcyc : cycleGraph L ⊑ G := by
    refine polygon_copy G (by omega) (fun k : Fin L => p ⟨i + k.val, by omega⟩) ?_ ?_
    · intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Nat.find_min hex (show b.val - a.val < L by omega)
          ⟨by omega, i + a.val, by omega, by
            have h1 : (⟨i + a.val + (b.val - a.val), by omega⟩ : Fin (d + 1)) = ⟨i + b.val, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [h1]; exact hab⟩
      · exact Nat.find_min hex (show a.val - b.val < L by omega)
          ⟨by omega, i + b.val, by omega, by
            have h1 : (⟨i + b.val + (a.val - b.val), by omega⟩ : Fin (d + 1)) = ⟨i + a.val, by omega⟩ := by
              apply Fin.ext; dsimp; omega
            rw [h1]; exact hab.symm⟩
    · intro k
      have h1 : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlast : k.val + 1 = L
      · have hk1 : (k + 1).val = 0 := by rw [Fin.val_add, h1, hlast, Nat.mod_self]
        have hidx0 : (⟨i + (k + 1).val, by omega⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        have hidx1 : (⟨i + k.val + 1, by omega⟩ : Fin (d + 1)) = ⟨i + L, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx0, heq, ← hidx1]
        exact hw ⟨i + k.val, by omega⟩
      · have hlt : k.val + 1 < L := by omega
        have hk1 : (k + 1).val = k.val + 1 := by rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt hlt
        have hidx1 : (⟨i + (k + 1).val, by omega⟩ : Fin (d + 1)) = ⟨i + k.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx1]; exact hw ⟨i + k.val, by omega⟩
  exact hgirth L hL3 (by omega) hcyc

private lemma vpath3_simple {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) (t : VTree3Idx) :
    IsSimplePath G t.depth (vpath3 M t) :=
  nb_walk_simple_g7 hgirth (by cases t <;> simp [VTree3Idx.depth]) (vpath3_walk M t) (vpath3_nb M t)

private lemma vpath3_diff {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree3 G)
    {t1 t2 : VTree3Idx} (hne : t1 ≠ t2) :
    t1.depth ≠ t2.depth ∨ ∃ i : ℕ, ∃ h1 : i ≤ t1.depth, ∃ h2 : i ≤ t2.depth,
      vpath3 M t1 ⟨i, by omega⟩ ≠ vpath3 M t2 ⟨i, by omega⟩ := by
  by_cases hd : t1.depth = t2.depth
  · right
    cases t1 <;> cases t2 <;> simp [VTree3Idx.depth] at hd hne
    · exact ⟨1, by simp [VTree3Idx.depth], by simp [VTree3Idx.depth], fun h => hne (M.inj_l1 h)⟩
    · rename_i c1 b1 c2 b2
      by_cases hc : c1 = c2
      · subst hc
        have hb : b1 ≠ b2 := hne rfl
        exact ⟨2, by simp [VTree3Idx.depth], by simp [VTree3Idx.depth], by cases b1 <;> cases b2 <;> simp [vpath3] at hb ⊢ <;> first | exact M.ne_l2 c1 | exact (M.ne_l2 c1).symm⟩
      · exact ⟨1, by simp [VTree3Idx.depth], by simp [VTree3Idx.depth], fun h => hc (M.inj_l1 h)⟩
    · rename_i c1 b11 b12 c2 b21 b22
      by_cases hc : c1 = c2
      · subst hc
        by_cases hb1 : b11 = b21
        · subst hb1
          have hb2 : b12 ≠ b22 := hne rfl rfl
          exact ⟨3, by simp [VTree3Idx.depth], by simp [VTree3Idx.depth], by cases b12 <;> cases b22 <;> simp [vpath3] at hb2 ⊢ <;> first | exact M.ne_l3 c1 b11 | exact (M.ne_l3 c1 b11).symm⟩
        · exact ⟨2, by simp [VTree3Idx.depth], by simp [VTree3Idx.depth], by cases b11 <;> cases b21 <;> simp [vpath3] at hb1 ⊢ <;> first | exact M.ne_l2 c1 | exact (M.ne_l2 c1).symm⟩
      · exact ⟨1, by simp [VTree3Idx.depth], by simp [VTree3Idx.depth], fun h => hc (M.inj_l1 h)⟩
  · exact Or.inl hd

private theorem tree3_inj {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) : Function.Injective M.T := by
  intro t1 t2 heq
  by_contra hne
  obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle
    (vpath3_simple hgirth M t1) (vpath3_simple hgirth M t2)
    (by rw [vpath3_start, vpath3_start]) (by rw [vpath3_end, vpath3_end, heq])
    (vpath3_diff M hne)
  have hd1 : t1.depth ≤ 3 := by cases t1 <;> simp [VTree3Idx.depth]
  have hd2 : t2.depth ≤ 3 := by cases t2 <;> simp [VTree3Idx.depth]
  exact hgirth L hL3 (by omega) hcyc

/- ### Structural lemmas on the 12 leaves L₃ = U₀ ∪ U₁ ∪ U₂ -/

private abbrev VLeaf3 := Bool × Bool

private def vl3 (c : Fin 3) (a : VLeaf3) : VTree3Idx := .l3 c a.1 a.2

private lemma leaf_nonleaf_adj_eq_parent {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) (c : Fin 3) (b1 b2 : Bool) (t : VTree3Idx)
    (ht : t.depth ≤ 2) (hadj : G.Adj (M.T (.l3 c b1 b2)) (M.T t)) :
    t = .l2 c b1 := by
  by_contra hne
  -- Build a simple path of length t.depth + 1 from root to l3 c b1 b2 via t, or compare paths!
  -- Actually: path P = vpath3 M (.l3 c b1 b2) (len 3), path Q = vpath3 M t extended by hadj.symm (len t.depth + 1 ≤ 3).
  -- Their sum of lengths is ≤ 6!
  have hQ_len : t.depth + 1 ≤ 3 := by omega
  let Q : Fin (t.depth + 1 + 1) → V := fun i =>
    if hi : i.val ≤ t.depth then vpath3 M t ⟨i.val, by omega⟩ else M.T (.l3 c b1 b2)
  have hQ_walk : IsWalk G (t.depth + 1) Q := by
    intro i
    by_cases h1 : i.val + 1 ≤ t.depth
    · have h0 : i.val ≤ t.depth := by omega
      simp only [Q, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
      exact vpath3_walk M t ⟨i.val, by omega⟩
    · have hi : i.val = t.depth := by omega
      have h0 : i.val ≤ t.depth := by omega
      simp only [Q, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
      have hidx : (⟨i.val, by omega⟩ : Fin (t.depth + 1)) = ⟨t.depth, by omega⟩ := Fin.ext hi
      rw [hidx, vpath3_end]; exact hadj.symm
  have hQ_inj : Function.Injective Q := by
    intro i j hij
    have hTinj := tree3_inj hgirth M
    by_cases hi : i.val ≤ t.depth <;> by_cases hj : j.val ≤ t.depth
    · simp only [Q, hi, hj, ↓reduceDIte] at hij
      have := (vpath3_simple hgirth M t).2 hij
      exact Fin.ext (congrArg (Fin.val : Fin (t.depth + 1) → ℕ) this)
    · simp only [Q, hi, hj, ↓reduceDIte] at hij
      -- vpath3 M t ⟨i.val, _⟩ = M.T (.l3 c b1 b2), impossible since all vertices on vpath3 M t have depth ≤ 2!
      exfalso
      cases t with
      | root =>
        have : i.val = 0 := by simp [VTree3Idx.depth] at hi; omega
        simp [vpath3, this] at hij; exact absurd (hTinj hij) (by intro h; cases h)
      | l1 c' =>
        have : i.val = 0 ∨ i.val = 1 := by simp [VTree3Idx.depth] at hi; omega
        rcases this with h | h <;> simp [vpath3, h] at hij <;> exact absurd (hTinj hij) (by intro h; cases h)
      | l2 c' b1' =>
        have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by simp [VTree3Idx.depth] at hi; omega
        rcases this with h | h | h <;> simp [vpath3, h] at hij <;> exact absurd (hTinj hij) (by intro h; cases h)
      | l3 _ _ _ => simp [VTree3Idx.depth] at ht
    · simp only [Q, hi, hj, ↓reduceDIte] at hij
      exfalso
      cases t with
      | root =>
        have : j.val = 0 := by simp [VTree3Idx.depth] at hj; omega
        simp [vpath3, this] at hij; exact absurd (hTinj hij.symm) (by intro h; cases h)
      | l1 c' =>
        have : j.val = 0 ∨ j.val = 1 := by simp [VTree3Idx.depth] at hj; omega
        rcases this with h | h <;> simp [vpath3, h] at hij <;> exact absurd (hTinj hij.symm) (by intro h; cases h)
      | l2 c' b1' =>
        have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by simp [VTree3Idx.depth] at hj; omega
        rcases this with h | h | h <;> simp [vpath3, h] at hij <;> exact absurd (hTinj hij.symm) (by intro h; cases h)
      | l3 _ _ _ => simp [VTree3Idx.depth] at ht
    · apply Fin.ext; omega
  have hdiff : (VTree3Idx.l3 c b1 b2).depth ≠ t.depth + 1 ∨
      ∃ i : ℕ, ∃ h1 : i ≤ (VTree3Idx.l3 c b1 b2).depth, ∃ h2 : i ≤ t.depth + 1,
        vpath3 M (.l3 c b1 b2) ⟨i, by omega⟩ ≠ Q ⟨i, by omega⟩ := by
    by_cases hd : t.depth = 2
    · right
      refine ⟨2, by simp [VTree3Idx.depth], by omega, ?_⟩
      simp only [Q, hd, le_refl, ↓reduceDIte]
      have hidx : (⟨2, by omega⟩ : Fin (t.depth + 1)) = ⟨t.depth, by omega⟩ := Fin.ext hd.symm
      rw [hidx, vpath3_end]
      simp only [vpath3]; intro heq; exact hne (tree3_inj hgirth M heq).symm
    · left; change 3 ≠ t.depth + 1; omega
  obtain ⟨L, hL3, hLle, hcyc⟩ := two_distinct_paths_cycle
    (vpath3_simple hgirth M (.l3 c b1 b2)) ⟨hQ_walk, hQ_inj⟩
    (by simp only [Q, Nat.zero_le, ↓reduceDIte, Fin.val_zero]; exact (vpath3_start M _).trans (vpath3_start M _).symm) (by simp [Q, vpath3_end]) hdiff
  have hd3 : (VTree3Idx.l3 c b1 b2).depth = 3 := rfl
  exact hgirth L hL3 (by omega) hcyc

private lemma no_edge_same_branch {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) (c : Fin 3) (a b : VLeaf3) :
    ¬ G.Adj (M.T (vl3 c a)) (M.T (vl3 c b)) := by
  intro hadj
  have hTinj := tree3_inj hgirth M
  have hab : a ≠ b := fun h => hadj.ne (by rw [h])
  by_cases h1 : a.1 = b.1
  · -- C3: l2 c a.1 - l3 c a - l3 c b - l2 c a.1
    have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
    let seq : Fin 3 → V := ![M.T (.l2 c a.1), M.T (vl3 c a), M.T (vl3 c b)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd (hTinj hij) (by simp [h1, h2, Ne.symm h2])
    refine hgirth 3 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact M.adj_l3 c a.1 a.2
    · exact hadj
    · simpa [seq, vl3, h1] using (M.adj_l3 c b.1 b.2).symm
  · -- C5: l1 c - l2 c a.1 - l3 c a - l3 c b - l2 c b.1 - l1 c
    let seq : Fin 5 → V := ![M.T (.l1 c), M.T (.l2 c a.1), M.T (vl3 c a), M.T (vl3 c b), M.T (.l2 c b.1)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd (hTinj hij) (by simp [h1, Ne.symm h1])
    refine hgirth 5 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact M.adj_l2 c a.1
    · exact M.adj_l3 c a.1 a.2
    · exact hadj
    · exact (M.adj_l3 c b.1 b.2).symm
    · exact (M.adj_l2 c b.1).symm

private lemma M_matching_same_branch {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) {c1 c2 : Fin 3} (hc : c1 ≠ c2)
    (a : VLeaf3) (b1 b2 : VLeaf3)
    (h1 : G.Adj (M.T (vl3 c1 a)) (M.T (vl3 c2 b1)))
    (h2 : G.Adj (M.T (vl3 c1 a)) (M.T (vl3 c2 b2))) : b1 = b2 := by
  by_contra hne
  have hTinj := tree3_inj hgirth M
  by_cases hb : b1.1 = b2.1
  · -- C4: l3 c1 a - l3 c2 b1 - l2 c2 b1.1 - l3 c2 b2 - l3 c1 a
    have hb2 : b1.2 ≠ b2.2 := fun h => hne (Prod.ext hb h)
    let seq : Fin 4 → V := ![M.T (vl3 c1 a), M.T (vl3 c2 b1), M.T (.l2 c2 b1.1), M.T (vl3 c2 b2)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc, hb, hb2, Ne.symm hb2])
    refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact (M.adj_l3 c2 b1.1 b1.2).symm
    · simpa [seq, vl3, hb] using M.adj_l3 c2 b2.1 b2.2
    · exact h2.symm
  · -- C6: l3 c1 a - l3 c2 b1 - l2 c2 b1.1 - l1 c2 - l2 c2 b2.1 - l3 c2 b2 - l3 c1 a
    let seq : Fin 6 → V := ![M.T (vl3 c1 a), M.T (vl3 c2 b1), M.T (.l2 c2 b1.1), M.T (.l1 c2), M.T (.l2 c2 b2.1), M.T (vl3 c2 b2)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc, hb, Ne.symm hb])
    refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact (M.adj_l3 c2 b1.1 b1.2).symm
    · exact (M.adj_l2 c2 b1.1).symm
    · exact M.adj_l2 c2 b2.1
    · exact M.adj_l3 c2 b2.1 b2.2
    · exact h2.symm

private lemma M_matching_diff_branch {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (M : VertexMooreTree3 G) {c1 c2 c3 : Fin 3} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (a b c : VLeaf3)
    (hab : G.Adj (M.T (vl3 c1 a)) (M.T (vl3 c2 b)))
    (hac : G.Adj (M.T (vl3 c1 a)) (M.T (vl3 c3 c))) : False := by
  have hTinj := tree3_inj hgirth M
  let seq : Fin 8 → V := ![M.T .root, M.T (.l1 c2), M.T (.l2 c2 b.1), M.T (vl3 c2 b),
    M.T (vl3 c1 a), M.T (vl3 c3 c), M.T (.l2 c3 c.1), M.T (.l1 c3)]
  have hinj : Function.Injective seq := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
      first | rfl | exact absurd (hTinj hij) (by simp [h12, Ne.symm h12, h13, Ne.symm h13, h23, Ne.symm h23])
  refine hno8 (polygon_copy G (by omega) seq hinj ?_)
  intro i; fin_cases i
  · exact M.adj_l1 c2
  · exact M.adj_l2 c2 b.1
  · exact M.adj_l3 c2 b.1 b.2
  · exact hab.symm
  · exact hac
  · exact (M.adj_l3 c3 c.1 c.2).symm
  · exact (M.adj_l2 c3 c.1).symm
  · exact (M.adj_l1 c3).symm

private lemma M_at_most_one_per_half {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (M : VertexMooreTree3 G) {c1 c2 : Fin 3} (hc : c1 ≠ c2)
    (a1 a2 b1 b2 : VLeaf3) (ha1 : a1.1 = a2.1) (ha2 : a1.2 ≠ a2.2)
    (h1 : G.Adj (M.T (vl3 c1 a1)) (M.T (vl3 c2 b1)))
    (h2 : G.Adj (M.T (vl3 c1 a2)) (M.T (vl3 c2 b2))) : False := by
  have hTinj := tree3_inj hgirth M
  have hbne : b1 ≠ b2 := fun h => by
    have := M_matching_same_branch hgirth M hc.symm b1 a1 a2 h1.symm (h ▸ h2.symm)
    exact ha2 (congrArg Prod.snd this)
  by_cases hb1 : b1.1 = b2.1
  · -- C6: l2 c1 a1.1 - l3 c1 a1 - l3 c2 b1 - l2 c2 b1.1 - l3 c2 b2 - l3 c1 a2
    have hb2 : b1.2 ≠ b2.2 := fun h => hbne (Prod.ext hb1 h)
    let seq : Fin 6 → V := ![M.T (.l2 c1 a1.1), M.T (vl3 c1 a1), M.T (vl3 c2 b1),
      M.T (.l2 c2 b1.1), M.T (vl3 c2 b2), M.T (vl3 c1 a2)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc, ha1, ha2, Ne.symm ha2, hb1, hb2, Ne.symm hb2])
    refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact M.adj_l3 c1 a1.1 a1.2
    · exact h1
    · exact (M.adj_l3 c2 b1.1 b1.2).symm
    · simpa [seq, vl3, hb1] using M.adj_l3 c2 b2.1 b2.2
    · exact h2.symm
    · simpa [seq, vl3, ha1] using (M.adj_l3 c1 a2.1 a2.2).symm
  · -- C8: l2 c1 a1.1 - l3 c1 a1 - l3 c2 b1 - l2 c2 b1.1 - l1 c2 - l2 c2 b2.1 - l3 c2 b2 - l3 c1 a2
    let seq : Fin 8 → V := ![M.T (.l2 c1 a1.1), M.T (vl3 c1 a1), M.T (vl3 c2 b1),
      M.T (.l2 c2 b1.1), M.T (.l1 c2), M.T (.l2 c2 b2.1), M.T (vl3 c2 b2), M.T (vl3 c1 a2)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc, ha1, ha2, Ne.symm ha2, hb1, Ne.symm hb1])
    refine hno8 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact M.adj_l3 c1 a1.1 a1.2
    · exact h1
    · exact (M.adj_l3 c2 b1.1 b1.2).symm
    · exact (M.adj_l2 c2 b1.1).symm
    · exact M.adj_l2 c2 b2.1
    · exact M.adj_l3 c2 b2.1 b2.2
    · exact h2.symm
    · simpa [seq, vl3, ha1] using (M.adj_l3 c1 a2.1 a2.2).symm

private lemma M_pair_card_le_2 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (M : VertexMooreTree3 G) {c1 c2 : Fin 3} (hc : c1 ≠ c2) :
    (Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c1 p.1)) (M.T (vl3 c2 p.2)))).card ≤ 2 := by
  let E := Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c1 p.1)) (M.T (vl3 c2 p.2)))
  have hinj : Set.InjOn (fun p : VLeaf3 × VLeaf3 => p.1.1) (E : Set (VLeaf3 × VLeaf3)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe] at hp hq
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    by_cases h12 : p.1.2 = q.1.2
    · have hp1 : p.1 = q.1 := Prod.ext heq h12
      exact Prod.ext hp1 (M_matching_same_branch hgirth M hc p.1 p.2 q.2 h1 (hp1 ▸ h2))
    · exact absurd (M_at_most_one_per_half hgirth hno8 M hc p.1 q.1 p.2 q.2 heq h12 h1 h2) id
  calc E.card = (E.image (fun p : VLeaf3 × VLeaf3 => p.1.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := by decide

private lemma M_not_two_pairs {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (M : VertexMooreTree3 G) {c0 c1 c2 : Fin 3} (h01 : c0 ≠ c1) (h12 : c1 ≠ c2) (h02 : c0 ≠ c2)
    (he01 : (Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c0 p.1)) (M.T (vl3 c1 p.2)))).card = 2)
    (he12 : (Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c1 p.1)) (M.T (vl3 c2 p.2)))).card = 2) :
    False := by
  have hTinj := tree3_inj hgirth M
  let E01 := Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c0 p.1)) (M.T (vl3 c1 p.2)))
  let E12 := Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c1 p.1)) (M.T (vl3 c2 p.2)))
  obtain ⟨p, q, hpq, hE01⟩ := Finset.card_eq_two.mp he01
  obtain ⟨r, s, hrs, hE12⟩ := Finset.card_eq_two.mp he12
  have hpm : p ∈ E01 := by dsimp [E01]; rw [hE01]; simp
  have hqm : q ∈ E01 := by dsimp [E01]; rw [hE01]; simp
  have hrm : r ∈ E12 := by dsimp [E12]; rw [hE12]; simp
  have hsm : s ∈ E12 := by dsimp [E12]; rw [hE12]; simp
  have hp : G.Adj (M.T (vl3 c0 p.1)) (M.T (vl3 c1 p.2)) := (Finset.mem_filter.mp hpm).2
  have hq : G.Adj (M.T (vl3 c0 q.1)) (M.T (vl3 c1 q.2)) := (Finset.mem_filter.mp hqm).2
  have hr : G.Adj (M.T (vl3 c1 r.1)) (M.T (vl3 c2 r.2)) := (Finset.mem_filter.mp hrm).2
  have hs : G.Adj (M.T (vl3 c1 s.1)) (M.T (vl3 c2 s.2)) := (Finset.mem_filter.mp hsm).2
  -- p.1.1 ≠ q.1.1, p.2.1 ≠ q.2.1, r.1.1 ≠ s.1.1, r.2.1 ≠ s.2.1
  have hpq0 : p.1.1 ≠ q.1.1 := fun h => by
    by_cases h2 : p.1.2 = q.1.2
    · exact hpq (Prod.ext (Prod.ext h h2) (M_matching_same_branch hgirth M h01 p.1 p.2 q.2 hp (Prod.ext h h2 ▸ hq)))
    · exact M_at_most_one_per_half hgirth hno8 M h01 p.1 q.1 p.2 q.2 h h2 hp hq
  have hpq1 : p.2.1 ≠ q.2.1 := fun h => by
    by_cases h2 : p.2.2 = q.2.2
    · exact hpq (Prod.ext (M_matching_same_branch hgirth M h01.symm p.2 p.1 q.1 hp.symm (Prod.ext h h2 ▸ hq.symm)) (Prod.ext h h2))
    · exact M_at_most_one_per_half hgirth hno8 M h01.symm p.2 q.2 p.1 q.1 h h2 hp.symm hq.symm
  have hrs1 : r.1.1 ≠ s.1.1 := fun h => by
    by_cases h2 : r.1.2 = s.1.2
    · exact hrs (Prod.ext (Prod.ext h h2) (M_matching_same_branch hgirth M h12 r.1 r.2 s.2 hr (Prod.ext h h2 ▸ hs)))
    · exact M_at_most_one_per_half hgirth hno8 M h12 r.1 s.1 r.2 s.2 h h2 hr hs
  have hrs2 : r.2.1 ≠ s.2.1 := fun h => by
    by_cases h2 : r.2.2 = s.2.2
    · exact hrs (Prod.ext (M_matching_same_branch hgirth M h12.symm r.2 r.1 s.1 hr.symm (Prod.ext h h2 ▸ hs.symm)) (Prod.ext h h2))
    · exact M_at_most_one_per_half hgirth hno8 M h12.symm r.2 s.2 r.1 s.1 h h2 hr.symm hs.symm
  -- Helper to close the 16-cycle given (r', s') aligned so r'.1.1 = p.2.1 and s'.1.1 = q.2.1
  have close16 : ∀ (r' s' : VLeaf3 × VLeaf3),
      G.Adj (M.T (vl3 c1 r'.1)) (M.T (vl3 c2 r'.2)) →
      G.Adj (M.T (vl3 c1 s'.1)) (M.T (vl3 c2 s'.2)) →
      r'.1.1 = p.2.1 → s'.1.1 = q.2.1 → r'.2.1 ≠ s'.2.1 → False := by
    intro r' s' hr' hs' hpr' hqs' hr's'2
    have hpr'_ne : p.2.2 ≠ r'.1.2 := fun h =>
      M_matching_diff_branch hgirth hno8 M h01.symm h12 h02 p.2 p.1 r'.2 hp.symm (Prod.ext hpr'.symm h ▸ hr')
    have hqs'_ne : q.2.2 ≠ s'.1.2 := fun h =>
      M_matching_diff_branch hgirth hno8 M h01.symm h12 h02 q.2 q.1 s'.2 hq.symm (Prod.ext hqs'.symm h ▸ hs')
    let idx : Fin 16 → VTree3Idx := ![
      vl3 c0 p.1, vl3 c1 p.2, .l2 c1 p.2.1, vl3 c1 r'.1,
      vl3 c2 r'.2, .l2 c2 r'.2.1, .l1 c2, .l2 c2 s'.2.1,
      vl3 c2 s'.2, vl3 c1 s'.1, .l2 c1 q.2.1, vl3 c1 q.2,
      vl3 c0 q.1, .l2 c0 q.1.1, .l1 c0, .l2 c0 p.1.1
    ]
    let seq : Fin 16 → V := M.T ∘ idx
    have hinj : Function.Injective seq := by
      refine hTinj.comp (List.nodup_ofFn.mp ?_)
      simp only [idx, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        vl3, hpr', hqs', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, VTree3Idx.l3.injEq, VTree3Idx.l2.injEq, VTree3Idx.l1.injEq,
        reduceCtorEq, not_false_eq_true, true_and, false_and, and_false, not_and,
        h01, h01.symm, h12, h12.symm, h02, h02.symm,
        hpq0, hpq0.symm, hpq1, hpq1.symm, hr's'2, hr's'2.symm,
        hpr'_ne, hqs'_ne.symm]
    refine hno16 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hp
    · exact (M.adj_l3 c1 p.2.1 p.2.2).symm
    · simpa [seq, idx, vl3, hpr'] using M.adj_l3 c1 r'.1.1 r'.1.2
    · exact hr'
    · exact (M.adj_l3 c2 r'.2.1 r'.2.2).symm
    · exact (M.adj_l2 c2 r'.2.1).symm
    · exact M.adj_l2 c2 s'.2.1
    · exact M.adj_l3 c2 s'.2.1 s'.2.2
    · exact hs'.symm
    · simpa [seq, idx, vl3, hqs'] using (M.adj_l3 c1 s'.1.1 s'.1.2).symm
    · exact M.adj_l3 c1 q.2.1 q.2.2
    · exact hq.symm
    · exact (M.adj_l3 c0 q.1.1 q.1.2).symm
    · exact (M.adj_l2 c0 q.1.1).symm
    · exact M.adj_l2 c0 p.1.1
    · exact M.adj_l3 c0 p.1.1 p.1.2
  have hba : ∀ (a b c d : Bool), a ≠ b → c ≠ d → (c = a → d = b) ∧ (c ≠ a → c = b ∧ d = a) := by decide
  have ⟨hal1, hal2⟩ := hba p.2.1 q.2.1 r.1.1 s.1.1 hpq1 hrs1
  by_cases halign : r.1.1 = p.2.1
  · exact close16 r s hr hs halign (hal1 halign) hrs2
  · exact close16 s r hs hr (hal2 halign).2 (hal2 halign).1 hrs2.symm

private lemma deg_L3_le_one_of_out {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (M : VertexMooreTree3 G) (w : V) (hw : ∀ t : VTree3Idx, w ≠ M.T t)
    {c1 c2 : Fin 3} {a1 a2 : VLeaf3}
    (h1 : G.Adj w (M.T (vl3 c1 a1))) (h2 : G.Adj w (M.T (vl3 c2 a2))) :
    c1 = c2 ∧ a1 = a2 := by
  have hTinj := tree3_inj hgirth M
  by_cases hc : c1 = c2
  · subst hc; refine ⟨rfl, ?_⟩
    by_contra hne
    by_cases hb1 : a1.1 = a2.1
    · -- C4: w - l3 c1 a1 - l2 c1 a1.1 - l3 c1 a2
      have hb2 : a1.2 ≠ a2.2 := fun h => hne (Prod.ext hb1 h)
      let seq : Fin 4 → V := ![w, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (vl3 c1 a2)]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij (hw _) | exact absurd hij.symm (hw _)
                | exact absurd (hTinj hij) (by simp [hb1, hb2, Ne.symm hb2])
      refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l3 c1 a1.1 a1.2).symm
      · simpa [seq, vl3, hb1] using M.adj_l3 c1 a2.1 a2.2
      · exact h2.symm
    · -- C6: w - l3 c1 a1 - l2 c1 a1.1 - l1 c1 - l2 c1 a2.1 - l3 c1 a2
      let seq : Fin 6 → V := ![w, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (.l1 c1), M.T (.l2 c1 a2.1), M.T (vl3 c1 a2)]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij (hw _) | exact absurd hij.symm (hw _)
                | exact absurd (hTinj hij) (by simp [hb1, Ne.symm hb1])
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l3 c1 a1.1 a1.2).symm
      · exact (M.adj_l2 c1 a1.1).symm
      · exact M.adj_l2 c1 a2.1
      · exact M.adj_l3 c1 a2.1 a2.2
      · exact h2.symm
  · -- C8: w - l3 c1 a1 - l2 c1 a1.1 - l1 c1 - root - l1 c2 - l2 c2 a2.1 - l3 c2 a2
    exfalso
    let seq : Fin 8 → V := ![w, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (.l1 c1),
      M.T .root, M.T (.l1 c2), M.T (.l2 c2 a2.1), M.T (vl3 c2 a2)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd hij (hw _) | exact absurd hij.symm (hw _)
              | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc])
    refine hno8 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact (M.adj_l3 c1 a1.1 a1.2).symm
    · exact (M.adj_l2 c1 a1.1).symm
    · exact (M.adj_l1 c1).symm
    · exact M.adj_l1 c2
    · exact M.adj_l2 c2 a2.1
    · exact M.adj_l3 c2 a2.1 a2.2
    · exact h2.symm

private lemma sum_inter_card_comm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ v ∈ A, ((G.neighborFinset v) ∩ B).card = ∑ w ∈ B, ((G.neighborFinset w) ∩ A).card := by
  have h1 : ∑ v ∈ A, ((G.neighborFinset v) ∩ B).card = ∑ v ∈ A, ∑ w ∈ B, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]; congr 1; ext w; simp [mem_neighborFinset, and_comm]
  have h2 : ∑ w ∈ B, ((G.neighborFinset w) ∩ A).card = ∑ w ∈ B, ∑ v ∈ A, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.card_filter]; congr 1; ext v; simp [mem_neighborFinset, adj_comm, and_comm]
  rw [h1, h2, Finset.sum_comm]

private lemma sum_L3_deg_L3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin 3 → VLeaf3 → V) (hf : Function.Injective (fun p : Fin 3 × VLeaf3 => f p.1 p.2)) :
    let L3 : Finset V := (Finset.univ : Finset (Fin 3 × VLeaf3)).image (fun p => f p.1 p.2)
    ∑ v ∈ L3, ((G.neighborFinset v) ∩ L3).card =
      ∑ c1 : Fin 3, ∑ c2 : Fin 3,
        (Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (f c1 p.1) (f c2 p.2))).card := by
  intro L3
  rw [Finset.sum_image (fun x _ y _ h => hf h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  have h1 : ∀ a1 : VLeaf3, ((G.neighborFinset (f c1 a1)) ∩ L3).card =
      ∑ c2 : Fin 3, ∑ a2 : VLeaf3, if G.Adj (f c1 a1) (f c2 a2) then 1 else 0 := by
    intro a1
    have hfl : ((G.neighborFinset (f c1 a1)) ∩ L3).card =
        ∑ z ∈ L3, if G.Adj (f c1 a1) z then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext z; simp [mem_neighborFinset, and_comm]
    rw [hfl, Finset.sum_image (fun x _ y _ h => hf h), Fintype.sum_prod_type]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  rw [Finset.card_filter]; exact (Fintype.sum_prod_type (fun p : VLeaf3 × VLeaf3 => if G.Adj (f c1 p.1) (f c2 p.2) then (1 : ℕ) else 0)).symm


/- ### Layer S1 = N(L3) \ B3, T = V \ (B3 ∪ S1), T1 = N(S1) \ (B3 ∪ S1), U = V \ (B3 ∪ S1 ∪ T1) -/

private lemma nonleaf_nbrs_subset_B3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) (t : VTree3Idx) (ht : t.depth ≤ 2) :
    ∀ w : V, G.Adj (M.T t) w → w ∈ (Finset.univ.image M.T : Finset V) := by
  have hTinj := tree3_inj hgirth M
  intro w hw
  have hsub_eq : ∀ (a b c : VTree3Idx), a ≠ b → b ≠ c → a ≠ c →
      G.Adj (M.T t) (M.T a) → G.Adj (M.T t) (M.T b) → G.Adj (M.T t) (M.T c) →
      w ∈ (Finset.univ.image M.T : Finset V) := by
    intro a b c hab hbc hac ha hb hc
    let s3 : Finset V := {M.T a, M.T b, M.T c}
    have hs3_sub : s3 ⊆ G.neighborFinset (M.T t) := by
      intro x hx; simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl | rfl <;> assumption
    have hs3_card : s3.card = 3 := by
      have h1 : M.T a ≠ M.T b := fun h => hab (hTinj h)
      have h2 : M.T b ≠ M.T c := fun h => hbc (hTinj h)
      have h3 : M.T a ≠ M.T c := fun h => hac (hTinj h)
      simp [s3, h1, h2, h3]
    have heq : s3 = G.neighborFinset (M.T t) :=
      Finset.eq_of_subset_of_card_le hs3_sub (by rw [hs3_card, G.card_neighborFinset_eq_degree, hdeg])
    have hw_s3 : w ∈ s3 := heq ▸ (mem_neighborFinset G _ _).mpr hw
    simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hw_s3
    rcases hw_s3 with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem M.T (Finset.mem_univ _)
  cases t with
  | root =>
    exact hsub_eq (.l1 0) (.l1 1) (.l1 2) (by decide) (by decide) (by decide)
      (M.adj_l1 0) (M.adj_l1 1) (M.adj_l1 2)
  | l1 c =>
    exact hsub_eq .root (.l2 c false) (.l2 c true) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (M.adj_l1 c).symm (M.adj_l2 c false) (M.adj_l2 c true)
  | l2 c b1 =>
    exact hsub_eq (.l1 c) (.l3 c b1 false) (.l3 c b1 true) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      (M.adj_l2 c b1).symm (M.adj_l3 c b1 false) (M.adj_l3 c b1 true)
  | l3 _ _ _ => simp [VTree3Idx.depth] at ht

private lemma S1_adj_same_branch_opp_half {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno9 : ¬ cycleGraph 9 ⊑ G)
    (M : VertexMooreTree3 G) {s1 s2 : V}
    (hs1 : ∀ t : VTree3Idx, s1 ≠ M.T t) (hs2 : ∀ t : VTree3Idx, s2 ≠ M.T t)
    {c1 c2 : Fin 3} {a1 a2 : VLeaf3}
    (hp1 : G.Adj s1 (M.T (vl3 c1 a1))) (hp2 : G.Adj s2 (M.T (vl3 c2 a2)))
    (hadj : G.Adj s1 s2) :
    c1 = c2 ∧ a1.1 ≠ a2.1 := by
  have hTinj := tree3_inj hgirth M
  have hne : s1 ≠ s2 := G.ne_of_adj hadj
  by_cases hc : c1 = c2
  · subst hc; refine ⟨rfl, fun hh => ?_⟩
    by_cases hb : a1.2 = a2.2
    · -- C3: s1 - s2 - l3 c1 a1
      have ha : a1 = a2 := Prod.ext hh hb; subst ha
      let seq : Fin 3 → V := ![s1, s2, M.T (vl3 c1 a1)]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first | rfl | exact absurd hij hne | exact absurd hij.symm hne
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
      refine hgirth 3 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact hadj
      · exact hp2
      · exact hp1.symm
    · -- C5: s1 - s2 - l3 c1 a2 - l2 c1 a1.1 - l3 c1 a1
      let seq : Fin 5 → V := ![s1, s2, M.T (vl3 c1 a2), M.T (.l2 c1 a1.1), M.T (vl3 c1 a1)]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij hne | exact absurd hij.symm hne
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | exact absurd (hTinj hij) (by simp [hh, hb, Ne.symm hb])
      refine hgirth 5 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact hadj
      · exact hp2
      · simpa [seq, vl3, hh] using (M.adj_l3 c1 a2.1 a2.2).symm
      · exact M.adj_l3 c1 a1.1 a1.2
      · exact hp1.symm
  · -- C9: s1 - s2 - l3 c2 a2 - l2 c2 a2.1 - l1 c2 - root - l1 c1 - l2 c1 a1.1 - l3 c1 a1
    exfalso
    let seq : Fin 9 → V := ![s1, s2, M.T (vl3 c2 a2), M.T (.l2 c2 a2.1), M.T (.l1 c2),
      M.T .root, M.T (.l1 c1), M.T (.l2 c1 a1.1), M.T (vl3 c1 a1)]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd hij hne | exact absurd hij.symm hne
              | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
              | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
              | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc])
    refine hno9 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hadj
    · exact hp2
    · exact (M.adj_l3 c2 a2.1 a2.2).symm
    · exact (M.adj_l2 c2 a2.1).symm
    · exact (M.adj_l1 c2).symm
    · exact M.adj_l1 c1
    · exact M.adj_l2 c1 a1.1
    · exact M.adj_l3 c1 a1.1 a1.2
    · exact hp1.symm

private lemma S1_deg_S1_le_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno9 : ¬ cycleGraph 9 ⊑ G)
    (M : VertexMooreTree3 G) {s t1 t2 : V}
    (hs : ∀ t : VTree3Idx, s ≠ M.T t) (ht1 : ∀ t : VTree3Idx, t1 ≠ M.T t) (ht2 : ∀ t : VTree3Idx, t2 ≠ M.T t)
    {c c1 c2 : Fin 3} {a a1 a2 : VLeaf3}
    (hps : G.Adj s (M.T (vl3 c a))) (hpt1 : G.Adj t1 (M.T (vl3 c1 a1))) (hpt2 : G.Adj t2 (M.T (vl3 c2 a2)))
    (h1 : G.Adj s t1) (h2 : G.Adj s t2) : t1 = t2 := by
  by_contra hne
  have hTinj := tree3_inj hgirth M
  have ⟨hc1, hh1⟩ := S1_adj_same_branch_opp_half hgirth hno9 M hs ht1 hps hpt1 h1
  have ⟨hc2, hh2⟩ := S1_adj_same_branch_opp_half hgirth hno9 M hs ht2 hps hpt2 h2
  subst hc1; subst hc2
  have hh12 : a1.1 = a2.1 := by cases h0 : a.1 <;> cases h1' : a1.1 <;> cases h2' : a2.1 <;> simp_all
  have hst1 : s ≠ t1 := G.ne_of_adj h1
  have hst2 : s ≠ t2 := G.ne_of_adj h2
  by_cases hb : a1.2 = a2.2
  · -- C4: s - t1 - l3 c a1 - t2
    have ha : a1 = a2 := Prod.ext hh12 hb; subst ha
    let seq : Fin 4 → V := ![s, t1, M.T (vl3 c a1), t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij hne | exact absurd hij.symm hne
              | exact absurd hij hst1 | exact absurd hij.symm hst1
              | exact absurd hij hst2 | exact absurd hij.symm hst2
              | exact absurd hij (hs _) | exact absurd hij.symm (hs _)
              | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
              | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
    refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact hpt1
    · exact hpt2.symm
    · exact h2.symm
  · -- C6: s - t1 - l3 c a1 - l2 c a1.1 - l3 c a2 - t2
    let seq : Fin 6 → V := ![s, t1, M.T (vl3 c a1), M.T (.l2 c a1.1), M.T (vl3 c a2), t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd hij hne | exact absurd hij.symm hne
              | exact absurd hij hst1 | exact absurd hij.symm hst1
              | exact absurd hij hst2 | exact absurd hij.symm hst2
              | exact absurd hij (hs _) | exact absurd hij.symm (hs _)
              | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
              | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
              | exact absurd (hTinj hij) (by simp [hh12, hb, Ne.symm hb])
    refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact hpt1
    · exact (M.adj_l3 c a1.1 a1.2).symm
    · simpa [seq, vl3, hh12] using M.adj_l3 c a2.1 a2.2
    · exact hpt2.symm
    · exact h2.symm

private lemma S1_leaf_at_most_one_matched {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G)
    (M : VertexMooreTree3 G) {s1 s2 t1 t2 : V}
    (hs1 : ∀ t : VTree3Idx, s1 ≠ M.T t) (hs2 : ∀ t : VTree3Idx, s2 ≠ M.T t)
    (ht1 : ∀ t : VTree3Idx, t1 ≠ M.T t) (ht2 : ∀ t : VTree3Idx, t2 ≠ M.T t)
    {c c1' c2' : Fin 3} {a a1' a2' : VLeaf3}
    (hps1 : G.Adj s1 (M.T (vl3 c a))) (hps2 : G.Adj s2 (M.T (vl3 c a)))
    (hpt1 : G.Adj t1 (M.T (vl3 c1' a1'))) (hpt2 : G.Adj t2 (M.T (vl3 c2' a2')))
    (h1 : G.Adj s1 t1) (h2 : G.Adj s2 t2) : s1 = s2 := by
  by_contra hne
  have hTinj := tree3_inj hgirth M
  have ⟨hc1, hh1⟩ := S1_adj_same_branch_opp_half hgirth hno9 M hs1 ht1 hps1 hpt1 h1
  have ⟨hc2, hh2⟩ := S1_adj_same_branch_opp_half hgirth hno9 M hs2 ht2 hps2 hpt2 h2
  subst hc1; subst hc2
  have hh12 : a1'.1 = a2'.1 := by cases h0 : a.1 <;> cases h1' : a1'.1 <;> cases h2' : a2'.1 <;> simp_all
  have ht12 : t1 ≠ t2 := fun heq => hne (S1_deg_S1_le_1 hgirth hno9 M ht1 hs1 hs2 hpt1 hps1 hps2 h1.symm (heq ▸ h2.symm))
  have hs1t1 : s1 ≠ t1 := G.ne_of_adj h1
  have hs2t2 : s2 ≠ t2 := G.ne_of_adj h2
  have hs1t2 : s1 ≠ t2 := fun heq =>
    hh2 (congrArg Prod.fst (deg_L3_le_one_of_out hgirth hno8 M s1 hs1 hps1 (heq ▸ hpt2)).2)
  have hs2t1 : s2 ≠ t1 := fun heq =>
    hh1 (congrArg Prod.fst (deg_L3_le_one_of_out hgirth hno8 M s2 hs2 hps2 (heq ▸ hpt1)).2)
  by_cases hb : a1'.2 = a2'.2
  · -- C6: l3 c a - s1 - t1 - l3 c a1' - t2 - s2
    have ha : a1' = a2' := Prod.ext hh12 hb; subst ha
    let seq : Fin 6 → V := ![M.T (vl3 c a), s1, t1, M.T (vl3 c a1'), t2, s2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd hij hne | exact absurd hij.symm hne
              | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij hs1t1 | exact absurd hij.symm hs1t1
              | exact absurd hij hs2t2 | exact absurd hij.symm hs2t2
              | exact absurd hij hs1t2 | exact absurd hij.symm hs1t2
              | exact absurd hij hs2t1 | exact absurd hij.symm hs2t1
              | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
              | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
              | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
              | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
              | exact absurd (hTinj hij) (by simp [hh1, Ne.symm hh1])
    refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hps1.symm
    · exact h1
    · exact hpt1
    · exact hpt2.symm
    · exact h2.symm
    · exact hps2
  · -- C8: l3 c a - s1 - t1 - l3 c a1' - l2 c a1'.1 - l3 c a2' - t2 - s2
    let seq : Fin 8 → V := ![M.T (vl3 c a), s1, t1, M.T (vl3 c a1'), M.T (.l2 c a1'.1), M.T (vl3 c a2'), t2, s2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd hij hne | exact absurd hij.symm hne
              | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij hs1t1 | exact absurd hij.symm hs1t1
              | exact absurd hij hs2t2 | exact absurd hij.symm hs2t2
              | exact absurd hij hs1t2 | exact absurd hij.symm hs1t2
              | exact absurd hij hs2t1 | exact absurd hij.symm hs2t1
              | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
              | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
              | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
              | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
              | exact absurd (hTinj hij) (by simp [hh1, Ne.symm hh1, hh2, Ne.symm hh2, hh12, hb, Ne.symm hb])
    refine hno8 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hps1.symm
    · exact h1
    · exact hpt1
    · exact (M.adj_l3 c a1'.1 a1'.2).symm
    · simpa [seq, vl3, hh12] using M.adj_l3 c a2'.1 a2'.2
    · exact hpt2.symm
    · exact h2.symm
    · exact hps2

private lemma S1_half_at_most_one_matched_of_no10 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree3 G) {s1 s2 t1 t2 : V}
    (hs1 : ∀ t : VTree3Idx, s1 ≠ M.T t) (hs2 : ∀ t : VTree3Idx, s2 ≠ M.T t)
    (ht1 : ∀ t : VTree3Idx, t1 ≠ M.T t) (ht2 : ∀ t : VTree3Idx, t2 ≠ M.T t)
    {c c1' c2' : Fin 3} {a1 a2 a1' a2' : VLeaf3} (hh : a1.1 = a2.1)
    (hps1 : G.Adj s1 (M.T (vl3 c a1))) (hps2 : G.Adj s2 (M.T (vl3 c a2)))
    (hpt1 : G.Adj t1 (M.T (vl3 c1' a1'))) (hpt2 : G.Adj t2 (M.T (vl3 c2' a2')))
    (h1 : G.Adj s1 t1) (h2 : G.Adj s2 t2) : s1 = s2 := by
  by_cases ha : a1.2 = a2.2
  · have : a1 = a2 := Prod.ext hh ha; subst this
    exact S1_leaf_at_most_one_matched hgirth hno8 hno9 M hs1 hs2 ht1 ht2 hps1 hps2 hpt1 hpt2 h1 h2
  · exfalso
    have hTinj := tree3_inj hgirth M
    have ⟨hc1, hh1⟩ := S1_adj_same_branch_opp_half hgirth hno9 M hs1 ht1 hps1 hpt1 h1
    have ⟨hc2, hh2⟩ := S1_adj_same_branch_opp_half hgirth hno9 M hs2 ht2 hps2 hpt2 h2
    subst hc1; subst hc2
    have hh12 : a1'.1 = a2'.1 := by cases h0 : a1.1 <;> cases h0' : a2.1 <;> cases h1' : a1'.1 <;> cases h2' : a2'.1 <;> simp_all
    have hs12 : s1 ≠ s2 := fun heq => ha (congrArg Prod.snd (deg_L3_le_one_of_out hgirth hno8 M s1 hs1 hps1 (heq ▸ hps2)).2)
    have ht12 : t1 ≠ t2 := fun heq => hs12 (S1_deg_S1_le_1 hgirth hno9 M ht1 hs1 hs2 hpt1 hps1 hps2 h1.symm (heq ▸ h2.symm))
    have hs1t1 : s1 ≠ t1 := G.ne_of_adj h1
    have hs2t2 : s2 ≠ t2 := G.ne_of_adj h2
    have hs1t2 : s1 ≠ t2 := fun heq => hh2 (hh ▸ (congrArg Prod.fst (deg_L3_le_one_of_out hgirth hno8 M s1 hs1 hps1 (heq ▸ hpt2)).2))
    have hs2t1 : s2 ≠ t1 := fun heq => hh1 (hh.symm ▸ (congrArg Prod.fst (deg_L3_le_one_of_out hgirth hno8 M s2 hs2 hps2 (heq ▸ hpt1)).2))
    by_cases hb : a1'.2 = a2'.2
    · -- C8: l2 c a1.1 - l3 c a1 - s1 - t1 - l3 c a1' - t2 - s2 - l3 c a2
      have ha' : a1' = a2' := Prod.ext hh12 hb; subst ha'
      let seq : Fin 8 → V := ![M.T (.l2 c a1.1), M.T (vl3 c a1), s1, t1, M.T (vl3 c a1'), t2, s2, M.T (vl3 c a2)]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij ht12 | exact absurd hij.symm ht12
                | exact absurd hij hs1t1 | exact absurd hij.symm hs1t1
                | exact absurd hij hs2t2 | exact absurd hij.symm hs2t2
                | exact absurd hij hs1t2 | exact absurd hij.symm hs1t2
                | exact absurd hij hs2t1 | exact absurd hij.symm hs2t1
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                | exact absurd (hTinj hij) (by simp [hh, hh1, Ne.symm hh1, hh2, Ne.symm hh2, ha, Ne.symm ha])
      refine hno8 (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact M.adj_l3 c a1.1 a1.2
      · exact hps1.symm
      · exact h1
      · exact hpt1
      · exact hpt2.symm
      · exact h2.symm
      · exact hps2
      · simpa [seq, vl3, hh] using (M.adj_l3 c a2.1 a2.2).symm
    · -- C10: l2 c a1.1 - l3 c a1 - s1 - t1 - l3 c a1' - l2 c a1'.1 - l3 c a2' - t2 - s2 - l3 c a2
      let seq : Fin 10 → V := ![M.T (.l2 c a1.1), M.T (vl3 c a1), s1, t1, M.T (vl3 c a1'),
        M.T (.l2 c a1'.1), M.T (vl3 c a2'), t2, s2, M.T (vl3 c a2)]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij ht12 | exact absurd hij.symm ht12
                | exact absurd hij hs1t1 | exact absurd hij.symm hs1t1
                | exact absurd hij hs2t2 | exact absurd hij.symm hs2t2
                | exact absurd hij hs1t2 | exact absurd hij.symm hs1t2
                | exact absurd hij hs2t1 | exact absurd hij.symm hs2t1
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                | exact absurd (hTinj hij) (by simp [hh, hh1, Ne.symm hh1, hh2, Ne.symm hh2, hh12, ha, Ne.symm ha, hb, Ne.symm hb])
      refine hno10 (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact M.adj_l3 c a1.1 a1.2
      · exact hps1.symm
      · exact h1
      · exact hpt1
      · exact (M.adj_l3 c a1'.1 a1'.2).symm
      · simpa [seq, vl3, hh12] using M.adj_l3 c a2'.1 a2'.2
      · exact hpt2.symm
      · exact h2.symm
      · exact hps2
      · simpa [seq, vl3, hh] using (M.adj_l3 c a2.1 a2.2).symm

private lemma T_nbrs_diff_branch {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    (M : VertexMooreTree3 G) {t s1 s2 : V}
    (ht : ∀ x : VTree3Idx, t ≠ M.T x) (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (hts1 : t ≠ s1) (hts2 : t ≠ s2) (hs12 : s1 ≠ s2)
    {c1 c2 : Fin 3} {a1 a2 : VLeaf3}
    (hp1 : G.Adj s1 (M.T (vl3 c1 a1))) (hp2 : G.Adj s2 (M.T (vl3 c2 a2)))
    (h1 : G.Adj t s1) (h2 : G.Adj t s2) : c1 ≠ c2 := by
  intro hc; subst hc
  have hTinj := tree3_inj hgirth M
  by_cases hh : a1.1 = a2.1
  · by_cases hb : a1.2 = a2.2
    · -- C4: t - s1 - l3 c1 a1 - s2
      have ha : a1 = a2 := Prod.ext hh hb; subst ha
      let seq : Fin 4 → V := ![t, s1, M.T (vl3 c1 a1), s2]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first | rfl | exact absurd hij hts1 | exact absurd hij.symm hts1
                | exact absurd hij hts2 | exact absurd hij.symm hts2
                | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij (ht _) | exact absurd hij.symm (ht _)
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
      refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact hp1
      · exact hp2.symm
      · exact h2.symm
    · -- C6: t - s1 - l3 c1 a1 - l2 c1 a1.1 - l3 c1 a2 - s2
      let seq : Fin 6 → V := ![t, s1, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (vl3 c1 a2), s2]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij hts1 | exact absurd hij.symm hts1
                | exact absurd hij hts2 | exact absurd hij.symm hts2
                | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij (ht _) | exact absurd hij.symm (ht _)
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | exact absurd (hTinj hij) (by simp [hh, hb, Ne.symm hb])
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact hp1
      · exact (M.adj_l3 c1 a1.1 a1.2).symm
      · simpa [seq, vl3, hh] using M.adj_l3 c1 a2.1 a2.2
      · exact hp2.symm
      · exact h2.symm
  · -- C8: t - s1 - l3 c1 a1 - l2 c1 a1.1 - l1 c1 - l2 c1 a2.1 - l3 c1 a2 - s2
    let seq : Fin 8 → V := ![t, s1, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (.l1 c1),
      M.T (.l2 c1 a2.1), M.T (vl3 c1 a2), s2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
        first | rfl | exact absurd hij hts1 | exact absurd hij.symm hts1
              | exact absurd hij hts2 | exact absurd hij.symm hts2
              | exact absurd hij hs12 | exact absurd hij.symm hs12
              | exact absurd hij (ht _) | exact absurd hij.symm (ht _)
              | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
              | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
              | exact absurd (hTinj hij) (by simp [hh, Ne.symm hh])
    refine hno8 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact hp1
    · exact (M.adj_l3 c1 a1.1 a1.2).symm
    · exact (M.adj_l2 c1 a1.1).symm
    · exact M.adj_l2 c1 a2.1
    · exact M.adj_l3 c1 a2.1 a2.2
    · exact hp2.symm
    · exact h2.symm

private lemma T_deg_S1_le_1_of_no10 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree3 G) {t s1 s2 : V}
    (ht : ∀ x : VTree3Idx, t ≠ M.T x) (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (hts1 : t ≠ s1) (hts2 : t ≠ s2)
    {c1 c2 : Fin 3} {a1 a2 : VLeaf3}
    (hp1 : G.Adj s1 (M.T (vl3 c1 a1))) (hp2 : G.Adj s2 (M.T (vl3 c2 a2)))
    (h1 : G.Adj t s1) (h2 : G.Adj t s2) : s1 = s2 := by
  by_contra hs12
  have hc : c1 ≠ c2 := T_nbrs_diff_branch hgirth hno8 M ht hs1 hs2 hts1 hts2 hs12 hp1 hp2 h1 h2
  have hTinj := tree3_inj hgirth M
  -- C10: t - s1 - l3 c1 a1 - l2 c1 a1.1 - l1 c1 - root - l1 c2 - l2 c2 a2.1 - l3 c2 a2 - s2
  let seq : Fin 10 → V := ![t, s1, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (.l1 c1),
    M.T .root, M.T (.l1 c2), M.T (.l2 c2 a2.1), M.T (vl3 c2 a2), s2]
  have hinj : Function.Injective seq := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
      first | rfl | exact absurd hij hts1 | exact absurd hij.symm hts1
            | exact absurd hij hts2 | exact absurd hij.symm hts2
            | exact absurd hij hs12 | exact absurd hij.symm hs12
            | exact absurd hij (ht _) | exact absurd hij.symm (ht _)
            | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
            | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
            | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc])
  refine hno10 (polygon_copy G (by omega) seq hinj ?_)
  intro i; fin_cases i
  · exact h1
  · exact hp1
  · exact (M.adj_l3 c1 a1.1 a1.2).symm
  · exact (M.adj_l2 c1 a1.1).symm
  · exact (M.adj_l1 c1).symm
  · exact M.adj_l1 c2
  · exact M.adj_l2 c2 a2.1
  · exact M.adj_l3 c2 a2.1 a2.2
  · exact hp2.symm
  · exact h2.symm

private lemma U_nbrs_diff_branch {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree3 G) {u t1 t2 s1 s2 : V}
    (hu : ∀ x : VTree3Idx, u ≠ M.T x) (ht1 : ∀ x : VTree3Idx, t1 ≠ M.T x) (ht2 : ∀ x : VTree3Idx, t2 ≠ M.T x)
    (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (hdUS : ∀ x ∈ ({u, t1, t2} : Finset V), ∀ y ∈ ({s1, s2} : Finset V), x ≠ y)
    (hut1 : u ≠ t1) (hut2 : u ≠ t2) (ht12 : t1 ≠ t2)
    {c1 c2 : Fin 3} {a1 a2 : VLeaf3}
    (hp1 : G.Adj s1 (M.T (vl3 c1 a1))) (hp2 : G.Adj s2 (M.T (vl3 c2 a2)))
    (hq1 : G.Adj t1 s1) (hq2 : G.Adj t2 s2) (h1 : G.Adj u t1) (h2 : G.Adj u t2) : c1 ≠ c2 := by
  intro hc; subst hc
  have hTinj := tree3_inj hgirth M
  by_cases hs12 : s1 = s2
  · -- C4: u - t1 - s1 - t2
    subst hs12
    let seq : Fin 4 → V := ![u, t1, s1, t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij hut1 | exact absurd hij.symm hut1
              | exact absurd hij hut2 | exact absurd hij.symm hut2
              | exact absurd hij ht12 | exact absurd hij.symm ht12
              | (solve | refine absurd hij (hdUS _ ?_ _ ?_) <;> simp) | (solve | refine absurd hij.symm (hdUS _ ?_ _ ?_) <;> simp)
    refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact hq1
    · exact hq2.symm
    · exact h2.symm
  · by_cases hh : a1.1 = a2.1
    · by_cases hb : a1.2 = a2.2
      · -- C6: u - t1 - s1 - l3 c1 a1 - s2 - t2
        have ha : a1 = a2 := Prod.ext hh hb; subst ha
        let seq : Fin 6 → V := ![u, t1, s1, M.T (vl3 c1 a1), s2, t2]
        have hinj : Function.Injective seq := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
            first | rfl | exact absurd hij hut1 | exact absurd hij.symm hut1
                  | exact absurd hij hut2 | exact absurd hij.symm hut2
                  | exact absurd hij ht12 | exact absurd hij.symm ht12
                  | exact absurd hij hs12 | exact absurd hij.symm hs12
                  | exact absurd hij (hu _) | exact absurd hij.symm (hu _)
                  | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                  | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                  | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                  | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                  | (solve | refine absurd hij (hdUS _ ?_ _ ?_) <;> simp) | (solve | refine absurd hij.symm (hdUS _ ?_ _ ?_) <;> simp)
        refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
        intro i; fin_cases i
        · exact h1
        · exact hq1
        · exact hp1
        · exact hp2.symm
        · exact hq2.symm
        · exact h2.symm
      · -- C8: u - t1 - s1 - l3 c1 a1 - l2 c1 a1.1 - l3 c1 a2 - s2 - t2
        let seq : Fin 8 → V := ![u, t1, s1, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (vl3 c1 a2), s2, t2]
        have hinj : Function.Injective seq := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
            first | rfl | exact absurd hij hut1 | exact absurd hij.symm hut1
                  | exact absurd hij hut2 | exact absurd hij.symm hut2
                  | exact absurd hij ht12 | exact absurd hij.symm ht12
                  | exact absurd hij hs12 | exact absurd hij.symm hs12
                  | exact absurd hij (hu _) | exact absurd hij.symm (hu _)
                  | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                  | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                  | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                  | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                  | (solve | refine absurd hij (hdUS _ ?_ _ ?_) <;> simp) | (solve | refine absurd hij.symm (hdUS _ ?_ _ ?_) <;> simp)
                  | exact absurd (hTinj hij) (by simp [hh, hb, Ne.symm hb])
        refine hno8 (polygon_copy G (by omega) seq hinj ?_)
        intro i; fin_cases i
        · exact h1
        · exact hq1
        · exact hp1
        · exact (M.adj_l3 c1 a1.1 a1.2).symm
        · simpa [seq, vl3, hh] using M.adj_l3 c1 a2.1 a2.2
        · exact hp2.symm
        · exact hq2.symm
        · exact h2.symm
    · -- C10: u - t1 - s1 - l3 c1 a1 - l2 c1 a1.1 - l1 c1 - l2 c1 a2.1 - l3 c1 a2 - s2 - t2
      let seq : Fin 10 → V := ![u, t1, s1, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (.l1 c1),
        M.T (.l2 c1 a2.1), M.T (vl3 c1 a2), s2, t2]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij hut1 | exact absurd hij.symm hut1
                | exact absurd hij hut2 | exact absurd hij.symm hut2
                | exact absurd hij ht12 | exact absurd hij.symm ht12
                | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij (hu _) | exact absurd hij.symm (hu _)
                | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | (solve | refine absurd hij (hdUS _ ?_ _ ?_) <;> simp) | (solve | refine absurd hij.symm (hdUS _ ?_ _ ?_) <;> simp)
                | exact absurd (hTinj hij) (by simp [hh, Ne.symm hh])
      refine hno10 (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact hq1
      · exact hp1
      · exact (M.adj_l3 c1 a1.1 a1.2).symm
      · exact (M.adj_l2 c1 a1.1).symm
      · exact M.adj_l2 c1 a2.1
      · exact M.adj_l3 c1 a2.1 a2.2
      · exact hp2.symm
      · exact hq2.symm
      · exact h2.symm


/- ### Sibling-only T1 lemmas (no ¬C11 needed) -/

private lemma T1_sib_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno9 : ¬ cycleGraph 9 ⊑ G)
    (M : VertexMooreTree3 G) {t1 t2 s1 s2 : V}
    (ht1 : ∀ x : VTree3Idx, t1 ≠ M.T x) (ht2 : ∀ x : VTree3Idx, t2 ≠ M.T x)
    (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (ht1s1 : t1 ≠ s1) (ht1s2 : t1 ≠ s2) (ht2s1 : t2 ≠ s1) (ht2s2 : t2 ≠ s2)
    {c : Fin 3} {a1 a2 : VLeaf3}
    (hp1 : G.Adj s1 (M.T (vl3 c a1))) (hp2 : G.Adj s2 (M.T (vl3 c a2)))
    (hq1 : G.Adj t1 s1) (hq2 : G.Adj t2 s2) (hadj : G.Adj t1 t2) :
    a1.1 = a2.1 ∧ a1.2 ≠ a2.2 := by
  have hTinj := tree3_inj hgirth M
  have ht12 : t1 ≠ t2 := G.ne_of_adj hadj
  by_cases hs12 : s1 = s2
  · subst hs12; exfalso
    let seq : Fin 3 → V := ![t1, t2, s1]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
              | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
    refine hgirth 3 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hadj
    · exact hq2
    · exact hq1.symm
  · by_cases hh : a1.1 = a2.1
    · refine ⟨hh, fun hb => ?_⟩
      have ha : a1 = a2 := Prod.ext hh hb; subst ha
      let seq : Fin 5 → V := ![t1, t2, s2, M.T (vl3 c a1), s1]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
                | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
                | exact absurd hij ht1s2 | exact absurd hij.symm ht1s2
                | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
                | exact absurd hij ht2s2 | exact absurd hij.symm ht2s2
                | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
      refine hgirth 5 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact hadj
      · exact hq2
      · exact hp2
      · exact hp1.symm
      · exact hq1.symm
    · exfalso
      let seq : Fin 9 → V := ![t1, t2, s2, M.T (vl3 c a2), M.T (.l2 c a2.1), M.T (.l1 c),
        M.T (.l2 c a1.1), M.T (vl3 c a1), s1]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
                | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
                | exact absurd hij ht1s2 | exact absurd hij.symm ht1s2
                | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
                | exact absurd hij ht2s2 | exact absurd hij.symm ht2s2
                | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | exact absurd (hTinj hij) (by simp [hh, Ne.symm hh])
      refine hno9 (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact hadj
      · exact hq2
      · exact hp2
      · exact (M.adj_l3 c a2.1 a2.2).symm
      · exact (M.adj_l2 c a2.1).symm
      · exact M.adj_l2 c a1.1
      · exact M.adj_l3 c a1.1 a1.2
      · exact hp1.symm
      · exact hq1.symm

private lemma T1_deg_Sib_le_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno9 : ¬ cycleGraph 9 ⊑ G)
    (M : VertexMooreTree3 G) {t t1 t2 s s1 s2 : V}
    (ht : ∀ x : VTree3Idx, t ≠ M.T x) (ht1 : ∀ x : VTree3Idx, t1 ≠ M.T x) (ht2 : ∀ x : VTree3Idx, t2 ≠ M.T x)
    (hs : ∀ x : VTree3Idx, s ≠ M.T x) (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (hdT : ∀ u ∈ ({t, t1, t2} : Finset V), ∀ v ∈ ({s, s1, s2} : Finset V), u ≠ v)
    {c : Fin 3} {a a1 a2 : VLeaf3}
    (hp : G.Adj s (M.T (vl3 c a))) (hp1 : G.Adj s1 (M.T (vl3 c a1))) (hp2 : G.Adj s2 (M.T (vl3 c a2)))
    (hq : G.Adj t s) (hq1 : G.Adj t1 s1) (hq2 : G.Adj t2 s2)
    (h1 : G.Adj t t1) (h2 : G.Adj t t2) : t1 = t2 := by
  by_contra ht12
  have ⟨hh1, hb1⟩ := T1_sib_adj hgirth hno9 M ht ht1 hs hs1
    (hdT t (by simp) s (by simp)) (hdT t (by simp) s1 (by simp))
    (hdT t1 (by simp) s (by simp)) (hdT t1 (by simp) s1 (by simp)) hp hp1 hq hq1 h1
  have ⟨hh2, hb2⟩ := T1_sib_adj hgirth hno9 M ht ht2 hs hs2
    (hdT t (by simp) s (by simp)) (hdT t (by simp) s2 (by simp))
    (hdT t2 (by simp) s (by simp)) (hdT t2 (by simp) s2 (by simp)) hp hp2 hq hq2 h2
  have ha12 : a1 = a2 := Prod.ext (hh1.symm.trans hh2) (by cases h0 : a.2 <;> cases h1' : a1.2 <;> cases h2' : a2.2 <;> simp_all)
  subst ha12
  have htt1 : t ≠ t1 := G.ne_of_adj h1
  have htt2 : t ≠ t2 := G.ne_of_adj h2
  by_cases hs12 : s1 = s2
  · subst hs12
    let seq : Fin 4 → V := ![t, t1, s1, t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij htt1 | exact absurd hij.symm htt1
              | exact absurd hij htt2 | exact absurd hij.symm htt2
              | (solve | refine absurd hij (hdT _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hdT _ ?_ _ ?_) <;> simp)
    refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact hq1
    · exact hq2.symm
    · exact h2.symm
  · let seq : Fin 6 → V := ![t, t1, s1, M.T (vl3 c a1), s2, t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij htt1 | exact absurd hij.symm htt1
              | exact absurd hij htt2 | exact absurd hij.symm htt2
              | exact absurd hij hs12 | exact absurd hij.symm hs12
              | exact absurd hij (ht _) | exact absurd hij.symm (ht _)
              | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
              | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
              | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
              | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
              | (solve | refine absurd hij (hdT _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hdT _ ?_ _ ?_) <;> simp)
    refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact hq1
    · exact hp1
    · exact hp2.symm
    · exact hq2.symm
    · exact h2.symm

private lemma T1_parent_at_most_one_sib {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree3 G) {t1 t2 u1 u2 s s1' s2' : V}
    (ht1 : ∀ x : VTree3Idx, t1 ≠ M.T x) (ht2 : ∀ x : VTree3Idx, t2 ≠ M.T x)
    (hu1 : ∀ x : VTree3Idx, u1 ≠ M.T x) (hu2 : ∀ x : VTree3Idx, u2 ≠ M.T x)
    (hs : ∀ x : VTree3Idx, s ≠ M.T x) (hs1' : ∀ x : VTree3Idx, s1' ≠ M.T x) (hs2' : ∀ x : VTree3Idx, s2' ≠ M.T x)
    (hdT : ∀ u ∈ ({t1, t2, u1, u2} : Finset V), ∀ v ∈ ({s, s1', s2'} : Finset V), u ≠ v)
    {c : Fin 3} {a a1' a2' : VLeaf3}
    (hp : G.Adj s (M.T (vl3 c a))) (hp1' : G.Adj s1' (M.T (vl3 c a1'))) (hp2' : G.Adj s2' (M.T (vl3 c a2')))
    (hq1 : G.Adj t1 s) (hq2 : G.Adj t2 s) (hr1 : G.Adj u1 s1') (hr2 : G.Adj u2 s2')
    (h1 : G.Adj t1 u1) (h2 : G.Adj t2 u2) : t1 = t2 := by
  by_contra ht12
  have ⟨hh1, hb1⟩ := T1_sib_adj hgirth hno9 M ht1 hu1 hs hs1'
    (hdT t1 (by simp) s (by simp)) (hdT t1 (by simp) s1' (by simp))
    (hdT u1 (by simp) s (by simp)) (hdT u1 (by simp) s1' (by simp)) hp hp1' hq1 hr1 h1
  have ⟨hh2, hb2⟩ := T1_sib_adj hgirth hno9 M ht2 hu2 hs hs2'
    (hdT t2 (by simp) s (by simp)) (hdT t2 (by simp) s2' (by simp))
    (hdT u2 (by simp) s (by simp)) (hdT u2 (by simp) s2' (by simp)) hp hp2' hq2 hr2 h2
  have ha12 : a1' = a2' := Prod.ext (hh1.symm.trans hh2) (by cases h0 : a.2 <;> cases h1' : a1'.2 <;> cases h2' : a2'.2 <;> simp_all)
  subst ha12
  have hu12 : u1 ≠ u2 := fun heq => ht12 (T1_deg_Sib_le_1 hgirth hno9 M hu1 ht1 ht2 hs1' hs hs
    (fun u hu v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> exact hdT _ (by simp) _ (by simp))
    hp1' hp hp hr1 hq1 hq2 h1.symm (heq ▸ h2.symm))
  have ht1u1 : t1 ≠ u1 := G.ne_of_adj h1
  have ht2u2 : t2 ≠ u2 := G.ne_of_adj h2
  have hss1' : s ≠ s1' := fun heq => hb1 (congrArg Prod.snd (deg_L3_le_one_of_out hgirth hno8 M s hs hp (heq ▸ hp1')).2)
  have hss2' : s ≠ s2' := fun heq => hb2 (congrArg Prod.snd (deg_L3_le_one_of_out hgirth hno8 M s hs hp (heq ▸ hp2')).2)
  have ht1u2 : t1 ≠ u2 := fun heq => hss2' (T_deg_S1_le_1_of_no10 hgirth hno8 hno10 M ht1 hs hs2'
    (hdT t1 (by simp) s (by simp)) (hdT t1 (by simp) s2' (by simp)) hp hp2' hq1 (heq ▸ hr2))
  have ht2u1 : t2 ≠ u1 := fun heq => hss1' (T_deg_S1_le_1_of_no10 hgirth hno8 hno10 M ht2 hs hs1'
    (hdT t2 (by simp) s (by simp)) (hdT t2 (by simp) s1' (by simp)) hp hp1' hq2 (heq ▸ hr1))
  by_cases hs12 : s1' = s2'
  · subst hs12
    let seq : Fin 6 → V := ![s, t1, u1, s1', u2, t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij hu12 | exact absurd hij.symm hu12
              | exact absurd hij ht1u1 | exact absurd hij.symm ht1u1
              | exact absurd hij ht2u2 | exact absurd hij.symm ht2u2
              | exact absurd hij ht1u2 | exact absurd hij.symm ht1u2
              | exact absurd hij ht2u1 | exact absurd hij.symm ht2u1
              | exact absurd hij hss1' | exact absurd hij.symm hss1'
              | (solve | refine absurd hij (hdT _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hdT _ ?_ _ ?_) <;> simp)
    refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hq1.symm
    · exact h1
    · exact hr1
    · exact hr2.symm
    · exact h2.symm
    · exact hq2
  · let seq : Fin 8 → V := ![s, t1, u1, s1', M.T (vl3 c a1'), s2', u2, t2]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij hu12 | exact absurd hij.symm hu12
              | exact absurd hij ht1u1 | exact absurd hij.symm ht1u1
              | exact absurd hij ht2u2 | exact absurd hij.symm ht2u2
              | exact absurd hij ht1u2 | exact absurd hij.symm ht1u2
              | exact absurd hij ht2u1 | exact absurd hij.symm ht2u1
              | exact absurd hij hss1' | exact absurd hij.symm hss1'
              | exact absurd hij hss2' | exact absurd hij.symm hss2'
              | exact absurd hij hs12 | exact absurd hij.symm hs12
              | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
              | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
              | exact absurd hij (hu1 _) | exact absurd hij.symm (hu1 _)
              | exact absurd hij (hu2 _) | exact absurd hij.symm (hu2 _)
              | exact absurd hij (hs _) | exact absurd hij.symm (hs _)
              | exact absurd hij (hs1' _) | exact absurd hij.symm (hs1' _)
              | exact absurd hij (hs2' _) | exact absurd hij.symm (hs2' _)
              | (solve | refine absurd hij (hdT _ ?_ _ ?_) <;> simp)
              | (solve | refine absurd hij.symm (hdT _ ?_ _ ?_) <;> simp)
    refine hno8 (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact hq1.symm
    · exact h1
    · exact hr1
    · exact hp1'
    · exact hp2'.symm
    · exact hr2.symm
    · exact h2.symm
    · exact hq2

private lemma two_disj_paths_cycle {V : Type*} (G : SimpleGraph V)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {P : Fin (m + 1) → V} {Q : Fin (n + 1) → V}
    (hP : IsSimplePath G m P) (hQ : IsSimplePath G n Q)
    (hdisj : ∀ i j, P i ≠ Q j)
    (he1 : G.Adj (P 0) (Q 0)) (he2 : G.Adj (P ⟨m, by omega⟩) (Q ⟨n, by omega⟩)) :
    cycleGraph (m + n + 2) ⊑ G := by
  let seq : Fin (m + n + 2) → V := fun k =>
    if hk : k.val ≤ m then P ⟨k.val, by omega⟩ else Q ⟨m + n + 1 - k.val, by omega⟩
  have hinj : Function.Injective seq := by
    intro i j hij
    by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (hP.2 hij); exact Fin.ext this
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      exact absurd hij (hdisj _ _)
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (hdisj _ _)
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have hval := congrArg Fin.val (hQ.2 hij); dsimp at hval; exact Fin.ext (by omega)
  refine polygon_copy G (by omega) seq hinj ?_
  intro k
  have hlen : (k + 1 : Fin (m + n + 2)).val = if k.val + 1 < m + n + 2 then k.val + 1 else 0 := by
    have hmod : (k + 1 : Fin (m + n + 2)).val = (k.val + 1) % (m + n + 2) := by
      change (k.val + 1 % (m + n + 2)) % (m + n + 2) = (k.val + 1) % (m + n + 2)
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + n + 2)]
    rw [hmod]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : k.val + 1 = m + n + 2 := by omega
      rw [this, Nat.mod_self]
  by_cases h1 : k.val < m
  · have hk1 : k.val ≤ m := by omega
    have hk2v : (k + 1 : Fin (m + n + 2)).val = k.val + 1 := by rw [hlen, if_pos (by omega)]
    have hk2 : (k + 1 : Fin (m + n + 2)).val ≤ m := by omega
    simp only [seq, hk1, hk2, ↓reduceDIte]
    have hidx : (⟨(k + 1 : Fin (m + n + 2)).val, by omega⟩ : Fin (m + 1)) = (⟨k.val, h1⟩ : Fin m).succ :=
      Fin.ext hk2v
    rw [hidx]; exact hP.1 ⟨k.val, h1⟩
  · by_cases h2 : k.val = m
    · have hk1 : k.val ≤ m := by omega
      have hk2v : (k + 1 : Fin (m + n + 2)).val = k.val + 1 := by rw [hlen, if_pos (by omega)]
      have hk2 : ¬ (k + 1 : Fin (m + n + 2)).val ≤ m := by omega
      simp only [seq, hk1, hk2, ↓reduceDIte]
      have hA : (⟨k.val, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext h2
      have hB : (⟨m + n + 1 - (k + 1 : Fin (m + n + 2)).val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp; rw [hk2v, h2]; omega)
      rw [hA, hB]; exact he2
    · by_cases h3 : k.val + 1 < m + n + 2
      · have hk1 : ¬ k.val ≤ m := by omega
        have hk2v : (k + 1 : Fin (m + n + 2)).val = k.val + 1 := by rw [hlen, if_pos h3]
        have hk2 : ¬ (k + 1 : Fin (m + n + 2)).val ≤ m := by omega
        simp only [seq, hk1, hk2, ↓reduceDIte]
        let j : Fin n := ⟨m + n + 1 - (k + 1 : Fin (m + n + 2)).val, by omega⟩
        have hA : (⟨m + n + 1 - k.val, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext (by dsimp [j]; omega)
        have hB : (⟨m + n + 1 - (k + 1 : Fin (m + n + 2)).val, by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
        rw [hA, hB]; exact (hQ.1 j).symm
      · have hkm : k.val = m + n + 1 := by omega
        have hk1 : ¬ k.val ≤ m := by omega
        have hk2v : (k + 1 : Fin (m + n + 2)).val = 0 := by rw [hlen, if_neg h3]
        have hk2 : (k + 1 : Fin (m + n + 2)).val ≤ m := by omega
        simp only [seq, hk1, hk2, ↓reduceDIte]
        have hA : (⟨m + n + 1 - k.val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by change m + n + 1 - k.val = 0; omega)
        have hB : (⟨(k + 1 : Fin (m + n + 2)).val, by rw [hk2v]; omega⟩ : Fin (m + 1)) = 0 := Fin.ext hk2v
        rw [hA, hB]; exact he1.symm

private def VTree3Branch (c : Fin 3) : VTree3Idx → Prop
  | .root => False
  | .l1 c' => c' = c
  | .l2 c' _ => c' = c
  | .l3 c' _ _ => c' = c

private lemma branch_tree_path {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (M : VertexMooreTree3 G) {c : Fin 3} {t1 t2 s1 s2 : V} {a1 a2 : VLeaf3}
    (ht12 : t1 ≠ t2)
    (ht1 : ∀ x : VTree3Idx, t1 ≠ M.T x) (ht2 : ∀ x : VTree3Idx, t2 ≠ M.T x)
    (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (ht1s1 : t1 ≠ s1) (ht1s2 : t1 ≠ s2) (ht2s1 : t2 ≠ s1) (ht2s2 : t2 ≠ s2)
    (hp1 : G.Adj s1 (M.T (vl3 c a1))) (hp2 : G.Adj s2 (M.T (vl3 c a2)))
    (hq1 : G.Adj t1 s1) (hq2 : G.Adj t2 s2) :
    ∃ (d : ℕ) (P : Fin (d + 1) → V),
      ((d = 2 ∧ s1 = s2) ∨ (d = 4 ∧ s1 ≠ s2 ∧ a1 = a2) ∨
       (d = 6 ∧ a1.1 = a2.1 ∧ a1.2 ≠ a2.2) ∨ (d = 8 ∧ a1.1 ≠ a2.1)) ∧
      IsSimplePath G d P ∧ P 0 = t1 ∧ P ⟨d, by omega⟩ = t2 ∧
      ∀ i, P i = t1 ∨ P i = t2 ∨ P i = s1 ∨ P i = s2 ∨ ∃ x, VTree3Branch c x ∧ P i = M.T x := by
  have hTinj := tree3_inj hgirth M
  by_cases hs12 : s1 = s2
  · subst hs12
    refine ⟨2, ![t1, s1, t2], Or.inl ⟨rfl, rfl⟩, ⟨?_, ?_⟩, rfl, rfl, ?_⟩
    · intro i; fin_cases i
      · exact hq1
      · exact hq2.symm
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
              | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
    · intro i; fin_cases i <;> simp
  · by_cases hh : a1.1 = a2.1
    · by_cases hb : a1.2 = a2.2
      · have ha : a1 = a2 := Prod.ext hh hb; subst ha
        refine ⟨4, ![t1, s1, M.T (vl3 c a1), s2, t2], Or.inr (Or.inl ⟨rfl, hs12, rfl⟩), ⟨?_, ?_⟩, rfl, rfl, ?_⟩
        · intro i; fin_cases i
          · exact hq1
          · exact hp1
          · exact hp2.symm
          · exact hq2.symm
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
            first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
                  | exact absurd hij hs12 | exact absurd hij.symm hs12
                  | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
                  | exact absurd hij ht1s2 | exact absurd hij.symm ht1s2
                  | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
                  | exact absurd hij ht2s2 | exact absurd hij.symm ht2s2
                  | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                  | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                  | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                  | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
        · intro i; fin_cases i
          · left; rfl
          · right; right; left; rfl
          · right; right; right; right; exact ⟨vl3 c a1, rfl, rfl⟩
          · right; right; right; left; rfl
          · right; left; rfl
      · refine ⟨6, ![t1, s1, M.T (vl3 c a1), M.T (.l2 c a1.1), M.T (vl3 c a2), s2, t2],
          Or.inr (Or.inr (Or.inl ⟨rfl, hh, hb⟩)), ⟨?_, ?_⟩, rfl, rfl, ?_⟩
        · intro i; fin_cases i
          · exact hq1
          · exact hp1
          · exact (M.adj_l3 c a1.1 a1.2).symm
          · simpa [vl3, hh] using M.adj_l3 c a2.1 a2.2
          · exact hp2.symm
          · exact hq2.symm
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp [vl3] at hij ⊢ <;>
            first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
                  | exact absurd hij hs12 | exact absurd hij.symm hs12
                  | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
                  | exact absurd hij ht1s2 | exact absurd hij.symm ht1s2
                  | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
                  | exact absurd hij ht2s2 | exact absurd hij.symm ht2s2
                  | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                  | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                  | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                  | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                  | exact absurd (hTinj hij) (by simp [hh, hb, Ne.symm hb])
        · intro i; fin_cases i
          · left; rfl
          · right; right; left; rfl
          · right; right; right; right; exact ⟨vl3 c a1, rfl, rfl⟩
          · right; right; right; right; exact ⟨.l2 c a1.1, rfl, rfl⟩
          · right; right; right; right; exact ⟨vl3 c a2, rfl, rfl⟩
          · right; right; right; left; rfl
          · right; left; rfl
    · refine ⟨8, ![t1, s1, M.T (vl3 c a1), M.T (.l2 c a1.1), M.T (.l1 c), M.T (.l2 c a2.1), M.T (vl3 c a2), s2, t2],
        Or.inr (Or.inr (Or.inr ⟨rfl, hh⟩)), ⟨?_, ?_⟩, rfl, rfl, ?_⟩
      · intro i; fin_cases i
        · exact hq1
        · exact hp1
        · exact (M.adj_l3 c a1.1 a1.2).symm
        · exact (M.adj_l2 c a1.1).symm
        · exact M.adj_l2 c a2.1
        · exact M.adj_l3 c a2.1 a2.2
        · exact hp2.symm
        · exact hq2.symm
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [vl3] at hij ⊢ <;>
          first | rfl | exact absurd hij ht12 | exact absurd hij.symm ht12
                | exact absurd hij hs12 | exact absurd hij.symm hs12
                | exact absurd hij ht1s1 | exact absurd hij.symm ht1s1
                | exact absurd hij ht1s2 | exact absurd hij.symm ht1s2
                | exact absurd hij ht2s1 | exact absurd hij.symm ht2s1
                | exact absurd hij ht2s2 | exact absurd hij.symm ht2s2
                | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
                | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
                | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
                | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
                | exact absurd (hTinj hij) (by simp [hh, Ne.symm hh])
      · intro i; fin_cases i
        · left; rfl
        · right; right; left; rfl
        · right; right; right; right; exact ⟨vl3 c a1, rfl, rfl⟩
        · right; right; right; right; exact ⟨.l2 c a1.1, rfl, rfl⟩
        · right; right; right; right; exact ⟨.l1 c, rfl, rfl⟩
        · right; right; right; right; exact ⟨.l2 c a2.1, rfl, rfl⟩
        · right; right; right; right; exact ⟨vl3 c a2, rfl, rfl⟩
        · right; right; right; left; rfl
        · right; left; rfl

private lemma U_deg_T1_le_1_of_no12 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (M : VertexMooreTree3 G) {u t1 t2 s1 s2 : V}
    (hu : ∀ x : VTree3Idx, u ≠ M.T x) (ht1 : ∀ x : VTree3Idx, t1 ≠ M.T x) (ht2 : ∀ x : VTree3Idx, t2 ≠ M.T x)
    (hs1 : ∀ x : VTree3Idx, s1 ≠ M.T x) (hs2 : ∀ x : VTree3Idx, s2 ≠ M.T x)
    (hdUS : ∀ x ∈ ({u, t1, t2} : Finset V), ∀ y ∈ ({s1, s2} : Finset V), x ≠ y)
    (hut1 : u ≠ t1) (hut2 : u ≠ t2)
    {c1 c2 : Fin 3} {a1 a2 : VLeaf3}
    (hp1 : G.Adj s1 (M.T (vl3 c1 a1))) (hp2 : G.Adj s2 (M.T (vl3 c2 a2)))
    (hq1 : G.Adj t1 s1) (hq2 : G.Adj t2 s2) (h1 : G.Adj u t1) (h2 : G.Adj u t2) : t1 = t2 := by
  by_contra ht12
  have hc : c1 ≠ c2 := U_nbrs_diff_branch hgirth hno8 hno10 M hu ht1 ht2 hs1 hs2 hdUS hut1 hut2 ht12 hp1 hp2 hq1 hq2 h1 h2
  have hTinj := tree3_inj hgirth M
  have hs12 : s1 ≠ s2 := fun heq => hc (deg_L3_le_one_of_out hgirth hno8 M s1 hs1 hp1 (heq ▸ hp2)).1
  let seq : Fin 12 → V := ![u, t1, s1, M.T (vl3 c1 a1), M.T (.l2 c1 a1.1), M.T (.l1 c1),
    M.T .root, M.T (.l1 c2), M.T (.l2 c2 a2.1), M.T (vl3 c2 a2), s2, t2]
  have hinj : Function.Injective seq := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, vl3] at hij ⊢ <;>
      first | rfl | exact absurd hij hut1 | exact absurd hij.symm hut1
            | exact absurd hij hut2 | exact absurd hij.symm hut2
            | exact absurd hij ht12 | exact absurd hij.symm ht12
            | exact absurd hij hs12 | exact absurd hij.symm hs12
            | exact absurd hij (hu _) | exact absurd hij.symm (hu _)
            | exact absurd hij (ht1 _) | exact absurd hij.symm (ht1 _)
            | exact absurd hij (ht2 _) | exact absurd hij.symm (ht2 _)
            | exact absurd hij (hs1 _) | exact absurd hij.symm (hs1 _)
            | exact absurd hij (hs2 _) | exact absurd hij.symm (hs2 _)
            | (solve | refine absurd hij (hdUS _ ?_ _ ?_) <;> simp)
            | (solve | refine absurd hij.symm (hdUS _ ?_ _ ?_) <;> simp)
            | exact absurd (hTinj hij) (by simp [hc, Ne.symm hc])
  refine hno12 (polygon_copy G (by omega) seq hinj ?_)
  intro i; fin_cases i
  · exact h1
  · exact hq1
  · exact hp1
  · exact (M.adj_l3 c1 a1.1 a1.2).symm
  · exact (M.adj_l2 c1 a1.1).symm
  · exact (M.adj_l1 c1).symm
  · exact M.adj_l1 c2
  · exact M.adj_l2 c2 a2.1
  · exact M.adj_l3 c2 a2.1 a2.2
  · exact hp2.symm
  · exact hq2.symm
  · exact h2.symm

private lemma cross_idx_card :
    ((Finset.univ : Finset (Fin 3 × Bool × Fin 3)).filter (fun x => x.1 ≠ x.2.2)).card = 12 := by
  decide

private lemma card_filter_eq_add_ne {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (b : β) :
    (s.filter (fun x => f x = b)).card + (s.filter (fun x => f x ≠ b)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : f x = b <;> simp [h]

private lemma card_filter_bool {α : Type*} (s : Finset α) (f : α → Bool) :
    s.card = (s.filter (fun x => f x = false)).card + (s.filter (fun x => f x = true)).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  cases f x <;> simp

set_option maxHeartbeats 800000 in
private theorem card_ge_76_of_no8_no9_no10_no12_no16 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno9 : ¬ cycleGraph 9 ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G)
    (r : V) :
    76 ≤ Fintype.card V := by
  let M := buildVertexMooreTree3 G hdeg r
  have hTinj := tree3_inj hgirth M
  let B3 : Finset V := Finset.univ.image M.T
  have hB3_card : B3.card = 22 := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, card_VTree3Idx]
  let L3 : Finset V := (Finset.univ : Finset (Fin 3 × VLeaf3)).image (fun p => M.T (vl3 p.1 p.2))
  have hL3_sub : L3 ⊆ B3 := by
    intro v hv; rw [Finset.mem_image] at hv; obtain ⟨p, _, rfl⟩ := hv
    exact Finset.mem_image_of_mem M.T (Finset.mem_univ _)
  have hL3_inj : Function.Injective (fun p : Fin 3 × VLeaf3 => M.T (vl3 p.1 p.2)) := by
    intro p q hpq
    have := hTinj hpq
    simp only [vl3, VTree3Idx.l3.injEq] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)
  have hL3_card : L3.card = 12 := by
    rw [Finset.card_image_of_injective _ hL3_inj, Finset.card_univ]; decide
  let S : Finset V := Finset.univ \ B3
  let S1 : Finset V := S.filter (fun w => ∃ p : Fin 3 × VLeaf3, G.Adj w (M.T (vl3 p.1 p.2)))
  have hS1_sub_S : S1 ⊆ S := Finset.filter_subset _ _
  have hS1_not_B3 : ∀ w ∈ S1, ∀ t : VTree3Idx, w ≠ M.T t := by
    intro w hw t heq
    have hwS : w ∈ S := hS1_sub_S hw
    have : w ∉ B3 := (Finset.mem_sdiff.mp hwS).2
    exact this (heq ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ t))
  have hS1_disj_B3 : Disjoint B3 S1 := Finset.disjoint_left.mpr fun v hv hv1 =>
    (Finset.mem_sdiff.mp (hS1_sub_S hv1)).2 hv
  -- Step 1: 16 ≤ S1.card (same B3 leaf-edge count as card_ge_38)
  have hleaf_split : ∀ p : Fin 3 × VLeaf3,
      ((G.neighborFinset (M.T (vl3 p.1 p.2))) ∩ S1).card +
      ((G.neighborFinset (M.T (vl3 p.1 p.2))) ∩ L3).card = 2 := by
    intro p
    let v := M.T (vl3 p.1 p.2)
    let par := M.T (.l2 p.1 p.2.1)
    have hpar_mem : par ∈ G.neighborFinset v := (mem_neighborFinset G v par).mpr (M.adj_l3 p.1 p.2.1 p.2.2).symm
    have hpar_not_S1 : par ∉ S1 := fun h => hS1_not_B3 par h (.l2 p.1 p.2.1) rfl
    have hpar_not_L3 : par ∉ L3 := by
      intro h; rw [Finset.mem_image] at h; obtain ⟨q, _, hq⟩ := h
      have := hTinj hq; simp [vl3] at this
    have hpart : G.neighborFinset v =
        insert par (((G.neighborFinset v) ∩ S1) ∪ ((G.neighborFinset v) ∩ L3)) := by
      ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        by_cases hwB : w ∈ B3
        · rw [Finset.mem_image] at hwB; obtain ⟨t, _, rfl⟩ := hwB
          cases t with
          | l3 c' b1' b2' =>
            right; right; exact ⟨hw, Finset.mem_image_of_mem (fun q : Fin 3 × VLeaf3 => M.T (vl3 q.1 q.2)) (Finset.mem_univ (c', (b1', b2')))⟩
          | root =>
            left; have := leaf_nonleaf_adj_eq_parent hgirth M p.1 p.2.1 p.2.2 .root (by simp [VTree3Idx.depth]) ((mem_neighborFinset G v _).mp hw)
            exact absurd this (by intro h; cases h)
          | l1 c' =>
            left; have := leaf_nonleaf_adj_eq_parent hgirth M p.1 p.2.1 p.2.2 (.l1 c') (by simp [VTree3Idx.depth]) ((mem_neighborFinset G v _).mp hw)
            exact absurd this (by intro h; cases h)
          | l2 c' b1' =>
            left; have h := leaf_nonleaf_adj_eq_parent hgirth M p.1 p.2.1 p.2.2 (.l2 c' b1') (by simp [VTree3Idx.depth]) ((mem_neighborFinset G v _).mp hw)
            rw [h]
        · right; left; refine ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩, p, ?_⟩⟩
          exact ((mem_neighborFinset G v w).mp hw).symm
      · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _⟩)
        · exact hpar_mem
        · exact hw
        · exact hw
    have hdisj : Disjoint ((G.neighborFinset v) ∩ S1) ((G.neighborFinset v) ∩ L3) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 =>
        Finset.disjoint_left.mp hS1_disj_B3 (hL3_sub (Finset.mem_inter.mp hw2).2) (Finset.mem_inter.mp hw1).2
    have hnot : par ∉ ((G.neighborFinset v) ∩ S1) ∪ ((G.neighborFinset v) ∩ L3) := by
      simp [hpar_not_S1, hpar_not_L3]
    have hcard := congrArg Finset.card hpart
    rw [G.card_neighborFinset_eq_degree, hdeg v, Finset.card_insert_of_notMem hnot,
      Finset.card_union_of_disjoint hdisj] at hcard
    dsimp [v] at hcard; omega
  have hsum24 : (∑ v ∈ L3, ((G.neighborFinset v) ∩ S1).card) +
      (∑ v ∈ L3, ((G.neighborFinset v) ∩ L3).card) = 24 := by
    rw [← Finset.sum_add_distrib, Finset.sum_image (fun x _ y _ h => hL3_inj h)]
    have : ∑ x : Fin 3 × VLeaf3, (((G.neighborFinset (M.T (vl3 x.1 x.2))) ∩ S1).card +
        ((G.neighborFinset (M.T (vl3 x.1 x.2))) ∩ L3).card) = ∑ _x : Fin 3 × VLeaf3, 2 :=
      Finset.sum_congr rfl fun x _ => hleaf_split x
    rw [this, Finset.sum_const, Finset.card_univ]; decide
  let Ep : Fin 3 → Fin 3 → Finset (VLeaf3 × VLeaf3) := fun c1 c2 =>
    Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c1 p.1)) (M.T (vl3 c2 p.2)))
  have hEp_symm : ∀ c1 c2, (Ep c1 c2).card = (Ep c2 c1).card := fun c1 c2 => by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
    · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
  have hL3_sum_eq : ∑ v ∈ L3, ((G.neighborFinset v) ∩ L3).card =
      2 * ((Ep 0 1).card + (Ep 1 2).card + (Ep 2 0).card) := by
    have hstep1 := sum_L3_deg_L3 G (fun c a => M.T (vl3 c a)) hL3_inj
    have hdiag : ∀ c : Fin 3, (Ep c c).card = 0 := fun c => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _; exact no_edge_same_branch hgirth M c p.1 p.2
    rw [hstep1]; simp only [Fin.sum_univ_three]
    change (Ep 0 0).card + (Ep 0 1).card + (Ep 0 2).card +
      ((Ep 1 0).card + (Ep 1 1).card + (Ep 1 2).card) +
      ((Ep 2 0).card + (Ep 2 1).card + (Ep 2 2).card) = _
    rw [hdiag 0, hdiag 1, hdiag 2, hEp_symm 1 0, hEp_symm 2 1, hEp_symm 0 2]; omega
  have h01_le : (Ep 0 1).card ≤ 2 := M_pair_card_le_2 hgirth hno8 M (by decide : (0 : Fin 3) ≠ 1)
  have h12_le : (Ep 1 2).card ≤ 2 := M_pair_card_le_2 hgirth hno8 M (by decide : (1 : Fin 3) ≠ 2)
  have h20_le : (Ep 2 0).card ≤ 2 := M_pair_card_le_2 hgirth hno8 M (by decide : (2 : Fin 3) ≠ 0)
  have hM_le4 : (Ep 0 1).card + (Ep 1 2).card + (Ep 2 0).card ≤ 4 := by
    by_contra hgt; push_neg at hgt
    have hcases : ((Ep 0 1).card = 2 ∧ (Ep 1 2).card = 2) ∨
        ((Ep 1 2).card = 2 ∧ (Ep 2 0).card = 2) ∨ ((Ep 2 0).card = 2 ∧ (Ep 0 1).card = 2) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact M_not_two_pairs hgirth hno8 hno16 M (by decide) (by decide) (by decide) h1 h2
    · exact M_not_two_pairs hgirth hno8 hno16 M (by decide) (by decide) (by decide) h1 h2
    · exact M_not_two_pairs hgirth hno8 hno16 M (by decide) (by decide) (by decide) h1 h2
  have hS1_deg_L3 : ∀ w ∈ S1, ((G.neighborFinset w) ∩ L3).card = 1 := by
    intro w hw
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
    have hmem : M.T (vl3 p.1 p.2) ∈ (G.neighborFinset w) ∩ L3 :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G w _).mpr hp,
        Finset.mem_image_of_mem (fun q : Fin 3 × VLeaf3 => M.T (vl3 q.1 q.2)) (Finset.mem_univ p)⟩
    have hle : ((G.neighborFinset w) ∩ L3).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      obtain ⟨hxN, hxL⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyN, hyL⟩ := Finset.mem_inter.mp hy
      rw [Finset.mem_image] at hxL hyL
      obtain ⟨qx, _, rfl⟩ := hxL; obtain ⟨qy, _, rfl⟩ := hyL
      have ⟨hc, ha⟩ := deg_L3_le_one_of_out hgirth hno8 M w (hS1_not_B3 w hw)
        ((mem_neighborFinset G w _).mp hxN) ((mem_neighborFinset G w _).mp hyN)
      rw [hc, ha]
    have hpos : 0 < ((G.neighborFinset w) ∩ L3).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hS1_card_eq : S1.card = ∑ v ∈ L3, ((G.neighborFinset v) ∩ S1).card := by
    rw [sum_inter_card_comm G L3 S1]
    have : ∑ w ∈ S1, ((G.neighborFinset w) ∩ L3).card = ∑ _w ∈ S1, 1 :=
      Finset.sum_congr rfl fun w hw => hS1_deg_L3 w hw
    rw [this]; simp
  have hS1_ge16 : 16 ≤ S1.card := by omega
  -- Unique parent function for S1
  let parentS1 : V → Fin 3 × VLeaf3 := fun w =>
    if h : ∃ p : Fin 3 × VLeaf3, G.Adj w (M.T (vl3 p.1 p.2)) then Classical.choose h else (0, (false, false))
  have hparentS1_adj : ∀ w ∈ S1, G.Adj w (M.T (vl3 (parentS1 w).1 (parentS1 w).2)) := by
    intro w hw
    have hex : ∃ p : Fin 3 × VLeaf3, G.Adj w (M.T (vl3 p.1 p.2)) := (Finset.mem_filter.mp hw).2
    simp only [parentS1, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  -- Every w ∉ B3 has NO neighbors in B3  L3
  have hno_nonleaf_nbr : ∀ w : V, w ∉ B3 → ∀ v ∈ B3, G.Adj w v → v ∈ L3 := by
    intro w hwB v hvB hadj
    rw [Finset.mem_image] at hvB; obtain ⟨t, _, rfl⟩ := hvB
    cases t with
    | l3 c b1 b2 => exact Finset.mem_image_of_mem (fun q : Fin 3 × VLeaf3 => M.T (vl3 q.1 q.2)) (Finset.mem_univ (c, (b1, b2)))
    | root => exact absurd (nonleaf_nbrs_subset_B3 hdeg hgirth M .root (by simp [VTree3Idx.depth]) w hadj.symm) hwB
    | l1 c => exact absurd (nonleaf_nbrs_subset_B3 hdeg hgirth M (.l1 c) (by simp [VTree3Idx.depth]) w hadj.symm) hwB
    | l2 c b1 => exact absurd (nonleaf_nbrs_subset_B3 hdeg hgirth M (.l2 c b1) (by simp [VTree3Idx.depth]) w hadj.symm) hwB
  -- Step 2: Partition V = B3 ⊔ S1 ⊔ T
  let T : Finset V := Finset.univ \ (B3 ∪ S1)
  have hB3S1_card : (B3 ∪ S1).card = 22 + S1.card := by
    rw [Finset.card_union_of_disjoint hS1_disj_B3, hB3_card]
  have hV_eq_T : Fintype.card V = 22 + S1.card + T.card := by
    have h1 : (B3 ∪ S1).card + T.card = Fintype.card V := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B3 ∪ S1))
      simpa [T, Finset.card_univ, add_comm] using this
    omega
  have hT_not_B3 : ∀ t ∈ T, ∀ x : VTree3Idx, t ≠ M.T x := by
    intro t ht x heq
    have := (Finset.mem_sdiff.mp ht).2
    exact this (Finset.mem_union_left S1 (heq ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ x)))
  have hT_not_S1 : ∀ t ∈ T, t ∉ S1 := fun t ht hs =>
    (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right B3 hs)
  have hS1_split : ∀ s ∈ S1,
      ((G.neighborFinset s) ∩ S1).card + ((G.neighborFinset s) ∩ T).card = 2 := by
    intro s hs
    have hsB : s ∉ B3 := (Finset.mem_sdiff.mp (hS1_sub_S hs)).2
    have hB_eq : (G.neighborFinset s) ∩ B3 = (G.neighborFinset s) ∩ L3 := by
      ext v; simp only [Finset.mem_inter]
      exact ⟨fun ⟨hn, hb⟩ => ⟨hn, hno_nonleaf_nbr s hsB v hb ((mem_neighborFinset G s v).mp hn)⟩,
             fun ⟨hn, hl⟩ => ⟨hn, hL3_sub hl⟩⟩
    have hpart : G.neighborFinset s =
        ((G.neighborFinset s) ∩ B3) ∪ (((G.neighborFinset s) ∩ S1) ∪ ((G.neighborFinset s) ∩ T)) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, T, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hv
        by_cases hvB : v ∈ B3
        · left; exact ⟨hv, hvB⟩
        · by_cases hvS : v ∈ S1
          · right; left; exact ⟨hv, hvS⟩
          · right; right; exact ⟨hv, by simp [hvB, hvS]⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hd1 : Disjoint ((G.neighborFinset s) ∩ B3) (((G.neighborFinset s) ∩ S1) ∪ ((G.neighborFinset s) ∩ T)) := by
      rw [Finset.disjoint_left]; intro v hv h2
      have hvB := (Finset.mem_inter.mp hv).2
      simp only [Finset.mem_union, Finset.mem_inter, T, Finset.mem_sdiff] at h2
      rcases h2 with ⟨_, hv1⟩ | ⟨_, _, hv2⟩
      · exact Finset.disjoint_left.mp hS1_disj_B3 hvB hv1
      · exact hv2 (Or.inl hvB)
    have hd2 : Disjoint ((G.neighborFinset s) ∩ S1) ((G.neighborFinset s) ∩ T) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => hT_not_S1 v (Finset.mem_inter.mp hv2).2 (Finset.mem_inter.mp hv1).2
    have hc := congrArg Finset.card hpart
    rw [G.card_neighborFinset_eq_degree, hdeg s, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, hB_eq, hS1_deg_L3 s hs] at hc
    omega
  have hS1_deg_S1_le1 : ∀ s ∈ S1, ((G.neighborFinset s) ∩ S1).card ≤ 1 := fun s hs =>
    Finset.card_le_one.mpr fun t1 ht1 t2 ht2 =>
      S1_deg_S1_le_1 hgirth hno9 M (hS1_not_B3 s hs)
        (hS1_not_B3 t1 (Finset.mem_inter.mp ht1).2) (hS1_not_B3 t2 (Finset.mem_inter.mp ht2).2)
        (hparentS1_adj s hs) (hparentS1_adj t1 (Finset.mem_inter.mp ht1).2) (hparentS1_adj t2 (Finset.mem_inter.mp ht2).2)
        ((mem_neighborFinset G s t1).mp (Finset.mem_inter.mp ht1).1)
        ((mem_neighborFinset G s t2).mp (Finset.mem_inter.mp ht2).1)
  let S1m : Finset V := S1.filter (fun s => ((G.neighborFinset s) ∩ S1).card = 1)
  have hsum_S1m : ∑ s ∈ S1, ((G.neighborFinset s) ∩ S1).card = S1m.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hle := hS1_deg_S1_le1 s hs
    by_cases h1 : ((G.neighborFinset s) ∩ S1).card = 1
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]; omega
  have heST_eq : ∑ s ∈ S1, ((G.neighborFinset s) ∩ T).card + S1m.card = 2 * S1.card := by
    rw [← hsum_S1m, add_comm, ← Finset.sum_add_distrib]
    have : ∑ s ∈ S1, (((G.neighborFinset s) ∩ S1).card + ((G.neighborFinset s) ∩ T).card) = ∑ _s ∈ S1, 2 :=
      Finset.sum_congr rfl fun s hs => hS1_split s hs
    rw [this]; simp [mul_comm]
  have hS1m_le12 : S1m.card ≤ 12 := by
    have hinj : Set.InjOn parentS1 (S1m : Set V) := by
      intro s1 hs1 s2 hs2 heq
      have hs1' := Finset.mem_filter.mp hs1
      have hs2' := Finset.mem_filter.mp hs2
      obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s1) ∩ S1).card)
      obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s2) ∩ S1).card)
      have hp1 := hparentS1_adj s1 hs1'.1
      have hp2 := hparentS1_adj s2 hs2'.1
      rw [← heq] at hp2
      exact S1_leaf_at_most_one_matched hgirth hno8 hno9 M
        (hS1_not_B3 s1 hs1'.1) (hS1_not_B3 s2 hs2'.1)
        (hS1_not_B3 t1 (Finset.mem_inter.mp ht1).2) (hS1_not_B3 t2 (Finset.mem_inter.mp ht2).2)
        hp1 hp2 (hparentS1_adj t1 (Finset.mem_inter.mp ht1).2) (hparentS1_adj t2 (Finset.mem_inter.mp ht2).2)
        ((mem_neighborFinset G s1 t1).mp (Finset.mem_inter.mp ht1).1)
        ((mem_neighborFinset G s2 t2).mp (Finset.mem_inter.mp ht2).1)
    calc S1m.card = (S1m.image parentS1).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3 × VLeaf3)).card := Finset.card_le_univ _
      _ = 12 := by decide
  have hT_deg_le3 : ∀ t ∈ T, ((G.neighborFinset t) ∩ S1).card ≤ 3 := by
    intro t ht
    have hinj : Set.InjOn (fun s => (parentS1 s).1) (((G.neighborFinset t) ∩ S1 : Finset V) : Set V) := by
      intro s1 hs1 s2 hs2 heq
      by_contra hne
      have hs1S := (Finset.mem_inter.mp hs1).2
      have hs2S := (Finset.mem_inter.mp hs2).2
      exact T_nbrs_diff_branch hgirth hno8 M (hT_not_B3 t ht) (hS1_not_B3 s1 hs1S) (hS1_not_B3 s2 hs2S)
        (fun h => hT_not_S1 t ht (h ▸ hs1S)) (fun h => hT_not_S1 t ht (h ▸ hs2S)) hne
        (hparentS1_adj s1 hs1S) (hparentS1_adj s2 hs2S)
        ((mem_neighborFinset G t s1).mp (Finset.mem_inter.mp hs1).1)
        ((mem_neighborFinset G t s2).mp (Finset.mem_inter.mp hs2).1) heq
    calc ((G.neighborFinset t) ∩ S1).card = (((G.neighborFinset t) ∩ S1).image (fun s => (parentS1 s).1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := by decide
  have heST_le_3T : ∑ s ∈ S1, ((G.neighborFinset s) ∩ T).card ≤ 3 * T.card := by
    rw [sum_inter_card_comm G S1 T]
    calc ∑ t ∈ T, ((G.neighborFinset t) ∩ S1).card ≤ ∑ _t ∈ T, 3 :=
          Finset.sum_le_sum fun t ht => hT_deg_le3 t ht
      _ = 3 * T.card := by simp [mul_comm]

  have hS1m_le6 : S1m.card ≤ 6 := by
    have hinj : Set.InjOn (fun s => ((parentS1 s).1, (parentS1 s).2.1)) (S1m : Set V) := by
      intro s1 hs1 s2 hs2 heq
      have hs1' := Finset.mem_filter.mp hs1
      have hs2' := Finset.mem_filter.mp hs2
      dsimp only at heq
      have ⟨hc, hh⟩ := Prod.mk.inj heq
      obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s1) ∩ S1).card)
      obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s2) ∩ S1).card)
      have hp1 := hparentS1_adj s1 hs1'.1
      have hp2 := hparentS1_adj s2 hs2'.1
      rw [← hc] at hp2
      exact S1_half_at_most_one_matched_of_no10 hgirth hno8 hno9 hno10 M
        (hS1_not_B3 s1 hs1'.1) (hS1_not_B3 s2 hs2'.1)
        (hS1_not_B3 t1 (Finset.mem_inter.mp ht1).2) (hS1_not_B3 t2 (Finset.mem_inter.mp ht2).2)
        hh hp1 hp2 (hparentS1_adj t1 (Finset.mem_inter.mp ht1).2) (hparentS1_adj t2 (Finset.mem_inter.mp ht2).2)
        ((mem_neighborFinset G s1 t1).mp (Finset.mem_inter.mp ht1).1)
        ((mem_neighborFinset G s2 t2).mp (Finset.mem_inter.mp ht2).1)
    calc S1m.card = (S1m.image (fun s => ((parentS1 s).1, (parentS1 s).2.1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin 3 × Bool)).card := Finset.card_le_univ _
      _ = 6 := by decide
  let T1 : Finset V := T.filter (fun t => ∃ s ∈ S1, G.Adj t s)
  let U : Finset V := T \ T1
  have hT1_sub : T1 ⊆ T := Finset.filter_subset _ _
  have hT_eq_T1U : T1.card + U.card = T.card := by
    have := Finset.card_sdiff_add_card_eq_card hT1_sub
    simpa [U, add_comm] using this
  have hT1_deg_S1 : ∀ t ∈ T1, ((G.neighborFinset t) ∩ S1).card = 1 := by
    intro t ht
    have htT := hT1_sub ht
    obtain ⟨s, hs, hadj⟩ := (Finset.mem_filter.mp ht).2
    have hpos : 0 < ((G.neighborFinset t) ∩ S1).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨(mem_neighborFinset G t s).mpr hadj, hs⟩⟩
    have hle : ((G.neighborFinset t) ∩ S1).card ≤ 1 := Finset.card_le_one.mpr fun s1 hs1 s2 hs2 =>
      T_deg_S1_le_1_of_no10 hgirth hno8 hno10 M (hT_not_B3 t htT)
        (hS1_not_B3 s1 (Finset.mem_inter.mp hs1).2) (hS1_not_B3 s2 (Finset.mem_inter.mp hs2).2)
        (fun h => hT_not_S1 t htT (h ▸ (Finset.mem_inter.mp hs1).2))
        (fun h => hT_not_S1 t htT (h ▸ (Finset.mem_inter.mp hs2).2))
        (hparentS1_adj s1 (Finset.mem_inter.mp hs1).2) (hparentS1_adj s2 (Finset.mem_inter.mp hs2).2)
        ((mem_neighborFinset G t s1).mp (Finset.mem_inter.mp hs1).1)
        ((mem_neighborFinset G t s2).mp (Finset.mem_inter.mp hs2).1)
    omega
  have hT1_card_eq : T1.card = ∑ s ∈ S1, ((G.neighborFinset s) ∩ T).card := by
    have hsub : ∀ s ∈ S1, (G.neighborFinset s) ∩ T = (G.neighborFinset s) ∩ T1 := fun s hs => by
      ext t; simp only [Finset.mem_inter, T1, Finset.mem_filter]
      exact ⟨fun ⟨hn, ht⟩ => ⟨hn, ht, s, hs, ((mem_neighborFinset G s t).mp hn).symm⟩,
             fun ⟨hn, ht, _⟩ => ⟨hn, ht⟩⟩
    have h1 : ∑ s ∈ S1, ((G.neighborFinset s) ∩ T).card = ∑ s ∈ S1, ((G.neighborFinset s) ∩ T1).card :=
      Finset.sum_congr rfl fun s hs => by rw [hsub s hs]
    rw [h1, sum_inter_card_comm G S1 T1]
    have h2 : ∑ t ∈ T1, ((G.neighborFinset t) ∩ S1).card = ∑ _t ∈ T1, 1 :=
      Finset.sum_congr rfl fun t ht => hT1_deg_S1 t ht
    rw [h2]; simp
  -- Unique parent in S1 for each t ∈ T1
  let parentT1 : V → V := fun t =>
    if h : ∃ s ∈ S1, G.Adj t s then Classical.choose h else r
  have hparentT1_spec : ∀ t ∈ T1, parentT1 t ∈ S1 ∧ G.Adj t (parentT1 t) := by
    intro t ht
    have hex : ∃ s ∈ S1, G.Adj t s := (Finset.mem_filter.mp ht).2
    simp only [parentT1, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  -- Every t ∈ T1 has NO neighbors in B3, 1 neighbor in S1, so deg_{T1} + deg_U = 2
  have hT1_split : ∀ t ∈ T1,
      ((G.neighborFinset t) ∩ T1).card + ((G.neighborFinset t) ∩ U).card = 2 := by
    intro t ht
    have htT := hT1_sub ht
    have htB : t ∉ B3 := fun hb => (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left S1 hb)
    have hnoB : ∀ v ∈ B3, ¬ G.Adj t v := fun v hvB hadj => by
      have hvL : v ∈ L3 := hno_nonleaf_nbr t htB v hvB hadj
      rw [Finset.mem_image] at hvL; obtain ⟨p, _, rfl⟩ := hvL
      have htS1 : t ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, htB⟩, p, hadj⟩
      exact hT_not_S1 t htT htS1
    have hpart : G.neighborFinset t =
        ((G.neighborFinset t) ∩ S1) ∪ (((G.neighborFinset t) ∩ T1) ∪ ((G.neighborFinset t) ∩ U)) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, U, T, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hv
        by_cases hvB : v ∈ B3
        · exact absurd ((mem_neighborFinset G t v).mp hv) (hnoB v hvB)
        · by_cases hvS : v ∈ S1
          · left; exact ⟨hv, hvS⟩
          · by_cases hvT1 : v ∈ T1
            · right; left; exact ⟨hv, hvT1⟩
            · right; right; exact ⟨hv, ⟨by simp [hvB, hvS], hvT1⟩⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hd1 : Disjoint ((G.neighborFinset t) ∩ S1) (((G.neighborFinset t) ∩ T1) ∪ ((G.neighborFinset t) ∩ U)) := by
      rw [Finset.disjoint_left]; intro v hv h2
      have hvS := (Finset.mem_inter.mp hv).2
      simp only [Finset.mem_union, Finset.mem_inter] at h2
      rcases h2 with ⟨_, hv1⟩ | ⟨_, hv2⟩
      · exact hT_not_S1 v (hT1_sub hv1) hvS
      · exact hT_not_S1 v (Finset.mem_sdiff.mp hv2).1 hvS
    have hd2 : Disjoint ((G.neighborFinset t) ∩ T1) ((G.neighborFinset t) ∩ U) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).2).2 (Finset.mem_inter.mp hv1).2
    have hc := congrArg Finset.card hpart
    rw [G.card_neighborFinset_eq_degree, hdeg t, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2, hT1_deg_S1 t ht] at hc
    omega

  -- Split G.neighborFinset t ∩ T1 into Sib t (same branch) and Cross t (different branch)
  let branchOf : V → Fin 3 := fun t => (parentS1 (parentT1 t)).1
  let halfOf : V → Bool := fun t => (parentS1 (parentT1 t)).2.1
  let leafBitOf : V → Bool := fun t => (parentS1 (parentT1 t)).2.2
  let Sib : V → Finset V := fun t => ((G.neighborFinset t) ∩ T1).filter (fun t' => branchOf t' = branchOf t)
  let Cross : V → Finset V := fun t => ((G.neighborFinset t) ∩ T1).filter (fun t' => branchOf t' ≠ branchOf t)
  have hT1_sib_cross : ∀ t ∈ T1, (Sib t).card + (Cross t).card = ((G.neighborFinset t) ∩ T1).card := fun t _ =>
    card_filter_eq_add_ne ((G.neighborFinset t) ∩ T1) branchOf (branchOf t)
  -- Bound 1: ∑ t ∈ T1, (Sib t).card ≤ S1.card
  have hSib_le1 : ∀ t ∈ T1, (Sib t).card ≤ 1 := fun t ht =>
    Finset.card_le_one.mpr fun t1 ht1 t2 ht2 => by
      have ⟨ht1I, hc1⟩ := Finset.mem_filter.mp ht1
      have ⟨ht2I, hc2⟩ := Finset.mem_filter.mp ht2
      have ht1' := (Finset.mem_inter.mp ht1I).2
      have ht2' := (Finset.mem_inter.mp ht2I).2
      have ⟨hs, hq⟩ := hparentT1_spec t ht
      have ⟨hs1, hq1⟩ := hparentT1_spec t1 ht1'
      have ⟨hs2, hq2⟩ := hparentT1_spec t2 ht2'
      have hp1 := hparentS1_adj _ hs1; rw [show (parentS1 (parentT1 t1)).1 = branchOf t from hc1] at hp1
      have hp2 := hparentS1_adj _ hs2; rw [show (parentS1 (parentT1 t2)).1 = branchOf t from hc2] at hp2
      exact T1_deg_Sib_le_1 hgirth hno9 M
        (hT_not_B3 t (hT1_sub ht)) (hT_not_B3 t1 (hT1_sub ht1')) (hT_not_B3 t2 (hT1_sub ht2'))
        (hS1_not_B3 _ hs) (hS1_not_B3 _ hs1) (hS1_not_B3 _ hs2)
        (fun x hx y hy heq => by
          have hxT : x ∈ T := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hT1_sub ht
            · exact hT1_sub ht1'
            · exact hT1_sub ht2'
          have hyS : y ∈ S1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hs
            · exact hs1
            · exact hs2
          exact hT_not_S1 x hxT (heq ▸ hyS))
        (hparentS1_adj _ hs) hp1 hp2 hq hq1 hq2
        ((mem_neighborFinset G t t1).mp (Finset.mem_inter.mp ht1I).1)
        ((mem_neighborFinset G t t2).mp (Finset.mem_inter.mp ht2I).1)
  let T1s : Finset V := T1.filter (fun t => (Sib t).card = 1)
  have hsum_Sib : ∑ t ∈ T1, (Sib t).card = T1s.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hle := hSib_le1 t ht
    by_cases h1 : (Sib t).card = 1
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]; omega
  have hT1s_le_S1 : T1s.card ≤ S1.card := by
    have hinj : Set.InjOn parentT1 (T1s : Set V) := by
      intro t1 ht1 t2 ht2 heq
      have ht1' := Finset.mem_filter.mp ht1
      have ht2' := Finset.mem_filter.mp ht2
      obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (Sib t1).card)
      obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by omega : 0 < (Sib t2).card)
      have ⟨hu1I, hc1⟩ := Finset.mem_filter.mp hu1
      have ⟨hu2I, hc2⟩ := Finset.mem_filter.mp hu2
      have hu1' := (Finset.mem_inter.mp hu1I).2
      have hu2' := (Finset.mem_inter.mp hu2I).2
      have ⟨hs, hq1⟩ := hparentT1_spec t1 ht1'.1
      have ⟨_, hq2⟩ := hparentT1_spec t2 ht2'.1
      rw [← heq] at hq2
      have ⟨hs1', hr1⟩ := hparentT1_spec u1 hu1'
      have ⟨hs2', hr2⟩ := hparentT1_spec u2 hu2'
      have hp1' := hparentS1_adj _ hs1'; rw [show (parentS1 (parentT1 u1)).1 = branchOf t1 from hc1] at hp1'
      have hp2' := hparentS1_adj _ hs2'
      have hc2' : (parentS1 (parentT1 u2)).1 = branchOf t1 := by dsimp only [branchOf] at hc2 ⊢; rw [hc2, heq]
      rw [hc2'] at hp2'
      exact T1_parent_at_most_one_sib hgirth hno8 hno9 hno10 M
        (hT_not_B3 t1 (hT1_sub ht1'.1)) (hT_not_B3 t2 (hT1_sub ht2'.1))
        (hT_not_B3 u1 (hT1_sub hu1')) (hT_not_B3 u2 (hT1_sub hu2'))
        (hS1_not_B3 _ hs) (hS1_not_B3 _ hs1') (hS1_not_B3 _ hs2')
        (fun x hx y hy heq' => by
          have hxT : x ∈ T := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hT1_sub ht1'.1
            · exact hT1_sub ht2'.1
            · exact hT1_sub hu1'
            · exact hT1_sub hu2'
          have hyS : y ∈ S1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hs
            · exact hs1'
            · exact hs2'
          exact hT_not_S1 x hxT (heq' ▸ hyS))
        (hparentS1_adj _ hs) hp1' hp2' hq1 hq2 hr1 hr2
        ((mem_neighborFinset G t1 u1).mp (Finset.mem_inter.mp hu1I).1)
        ((mem_neighborFinset G t2 u2).mp (Finset.mem_inter.mp hu2I).1)
    have himg : T1s.image parentT1 ⊆ S1 := by
      intro s hs; rw [Finset.mem_image] at hs; obtain ⟨t, ht, rfl⟩ := hs
      exact (hparentT1_spec t (Finset.mem_filter.mp ht).1).1
    calc T1s.card = (T1s.image parentT1).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S1.card := Finset.card_le_card himg
  -- Bound 2: ∑ t ∈ T1, (Cross t).card ≤ 24 under ¬C8, ¬C10, ¬C12, ¬C16
  let Ec : Fin 3 → Bool → Fin 3 → Finset (V × V) := fun c0 h0 c1 =>
    (T1 ×ˢ T1).filter (fun p => G.Adj p.1 p.2 ∧ branchOf p.1 = c0 ∧ halfOf p.1 = h0 ∧ branchOf p.2 = c1)
  have hEc_pair : ∀ (c0 c1 : Fin 3) (h0 : Bool), c0 ≠ c1 →
      ∀ p ∈ Ec c0 h0 c1, ∀ q ∈ Ec c0 h0 c1, p ≠ q →
        (leafBitOf p.1 = leafBitOf q.1 → halfOf p.2 ≠ halfOf q.2) ∧
        (leafBitOf p.1 ≠ leafBitOf q.1 → halfOf p.2 = halfOf q.2) := by
    intro c0 c1 h0 hc01 p hp q hq hpq
    obtain ⟨hpP, hpadj, hpc0, hph0, hpc1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hqadj, hqc0, hqh0, hqc1⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
    have ⟨hsp1, hqp1⟩ := hparentT1_spec p.1 hp1
    have ⟨hsp2, hqp2⟩ := hparentT1_spec p.2 hp2
    have ⟨hsq1, hqq1⟩ := hparentT1_spec q.1 hq1
    have ⟨hsq2, hqq2⟩ := hparentT1_spec q.2 hq2
    -- First: p.1 ≠ q.1 (else p.2 ≠ q.2 are two neighbors of p.1 in branch c1, contradicting U_nbrs_diff_branch!)
    have hpq1 : p.1 ≠ q.1 := by
      intro heq
      have hpq2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext heq h2)
      have hbad := U_nbrs_diff_branch hgirth hno8 hno10 M
        (hT_not_B3 p.1 (hT1_sub hp1)) (hT_not_B3 p.2 (hT1_sub hp2)) (hT_not_B3 q.2 (hT1_sub hq2))
        (hS1_not_B3 _ hsp2) (hS1_not_B3 _ hsq2)
        (fun x hx y hy hxy => by
          have hxT : x ∈ T := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hT1_sub hp1
            · exact hT1_sub hp2
            · exact hT1_sub hq2
          have hyS : y ∈ S1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hsp2
            · exact hsq2
          exact hT_not_S1 x hxT (hxy ▸ hyS))
        (G.ne_of_adj hpadj) (G.ne_of_adj (heq ▸ hqadj)) hpq2
        (hparentS1_adj _ hsp2) (hparentS1_adj _ hsq2) hqp2 hqq2 hpadj (heq ▸ hqadj)
      exact hbad (hpc1.trans hqc1.symm)
    -- Symmetrically: p.2 ≠ q.2
    have hpq2 : p.2 ≠ q.2 := by
      intro heq
      have hbad := U_nbrs_diff_branch hgirth hno8 hno10 M
        (hT_not_B3 p.2 (hT1_sub hp2)) (hT_not_B3 p.1 (hT1_sub hp1)) (hT_not_B3 q.1 (hT1_sub hq1))
        (hS1_not_B3 _ hsp1) (hS1_not_B3 _ hsq1)
        (fun x hx y hy hxy => by
          have hxT : x ∈ T := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hT1_sub hp2
            · exact hT1_sub hp1
            · exact hT1_sub hq1
          have hyS : y ∈ S1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hsp1
            · exact hsq1
          exact hT_not_S1 x hxT (hxy ▸ hyS))
        (G.ne_of_adj hpadj).symm (G.ne_of_adj (heq ▸ hqadj)).symm hpq1
        (hparentS1_adj _ hsp1) (hparentS1_adj _ hsq1) hqp1 hqq1 hpadj.symm (heq ▸ hqadj.symm)
      exact hbad (hpc0.trans hqc0.symm)
    -- Build disjoint branch paths P in c0 (d0 ∈ {2,4,6}) and Q in c1 (d1 ∈ {2,4,6,8})
    have hap1 := hparentS1_adj _ hsp1; rw [show (parentS1 (parentT1 p.1)).1 = c0 from hpc0] at hap1
    have haq1 := hparentS1_adj _ hsq1; rw [show (parentS1 (parentT1 q.1)).1 = c0 from hqc0] at haq1
    have hap2 := hparentS1_adj _ hsp2; rw [show (parentS1 (parentT1 p.2)).1 = c1 from hpc1] at hap2
    have haq2 := hparentS1_adj _ hsq2; rw [show (parentS1 (parentT1 q.2)).1 = c1 from hqc1] at haq2
    obtain ⟨d0, P, hd0, hP, hP0, hPm, hPmem⟩ := branch_tree_path hgirth M hpq1
      (hT_not_B3 p.1 (hT1_sub hp1)) (hT_not_B3 q.1 (hT1_sub hq1))
      (hS1_not_B3 _ hsp1) (hS1_not_B3 _ hsq1)
      (fun h => hT_not_S1 _ (hT1_sub hp1) (h ▸ hsp1)) (fun h => hT_not_S1 _ (hT1_sub hp1) (h ▸ hsq1))
      (fun h => hT_not_S1 _ (hT1_sub hq1) (h ▸ hsp1)) (fun h => hT_not_S1 _ (hT1_sub hq1) (h ▸ hsq1))
      hap1 haq1 hqp1 hqq1
    obtain ⟨d1, Q, hd1, hQ, hQ0, hQn, hQmem⟩ := branch_tree_path hgirth M hpq2
      (hT_not_B3 p.2 (hT1_sub hp2)) (hT_not_B3 q.2 (hT1_sub hq2))
      (hS1_not_B3 _ hsp2) (hS1_not_B3 _ hsq2)
      (fun h => hT_not_S1 _ (hT1_sub hp2) (h ▸ hsp2)) (fun h => hT_not_S1 _ (hT1_sub hp2) (h ▸ hsq2))
      (fun h => hT_not_S1 _ (hT1_sub hq2) (h ▸ hsp2)) (fun h => hT_not_S1 _ (hT1_sub hq2) (h ▸ hsq2))
      hap2 haq2 hqp2 hqq2
    have hdisj : ∀ i j, P i ≠ Q j := fun i j heq => by
      have hTne : ∀ a ∈ ({p.1, q.1} : Finset V), ∀ b ∈ ({p.2, q.2} : Finset V), a ≠ b := by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hc01 (hpc0.symm.trans (by rw [hab]; exact hpc1))
        · exact hc01 (hpc0.symm.trans (by rw [hab]; exact hqc1))
        · exact hc01 (hqc0.symm.trans (by rw [hab]; exact hpc1))
        · exact hc01 (hqc0.symm.trans (by rw [hab]; exact hqc1))
      have hSne : ∀ a ∈ ({parentT1 p.1, parentT1 q.1} : Finset V), ∀ b ∈ ({parentT1 p.2, parentT1 q.2} : Finset V), a ≠ b := by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hc01 (hpc0.symm.trans (by dsimp only [branchOf]; rw [hab]; exact hpc1))
        · exact hc01 (hpc0.symm.trans (by dsimp only [branchOf]; rw [hab]; exact hqc1))
        · exact hc01 (hqc0.symm.trans (by dsimp only [branchOf]; rw [hab]; exact hpc1))
        · exact hc01 (hqc0.symm.trans (by dsimp only [branchOf]; rw [hab]; exact hqc1))
      rcases hPmem i with hPi | hPi | hPi | hPi | ⟨x0, hx0, hPi⟩ <;>
      rcases hQmem j with hQj | hQj | hQj | hQj | ⟨x1, hx1, hQj⟩
      · exact hTne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hTne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hT_not_S1 _ (hT1_sub hp1) ((hPi.symm.trans (heq.trans hQj)) ▸ hsp2)
      · exact hT_not_S1 _ (hT1_sub hp1) ((hPi.symm.trans (heq.trans hQj)) ▸ hsq2)
      · exact hT_not_B3 _ (hT1_sub hp1) x1 (hPi.symm.trans (heq.trans hQj))
      · exact hTne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hTne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hT_not_S1 _ (hT1_sub hq1) ((hPi.symm.trans (heq.trans hQj)) ▸ hsp2)
      · exact hT_not_S1 _ (hT1_sub hq1) ((hPi.symm.trans (heq.trans hQj)) ▸ hsq2)
      · exact hT_not_B3 _ (hT1_sub hq1) x1 (hPi.symm.trans (heq.trans hQj))
      · exact hT_not_S1 _ (hT1_sub hp2) ((hQj.symm.trans (heq.symm.trans hPi)) ▸ hsp1)
      · exact hT_not_S1 _ (hT1_sub hq2) ((hQj.symm.trans (heq.symm.trans hPi)) ▸ hsp1)
      · exact hSne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hSne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hS1_not_B3 _ hsp1 x1 (hPi.symm.trans (heq.trans hQj))
      · exact hT_not_S1 _ (hT1_sub hp2) ((hQj.symm.trans (heq.symm.trans hPi)) ▸ hsq1)
      · exact hT_not_S1 _ (hT1_sub hq2) ((hQj.symm.trans (heq.symm.trans hPi)) ▸ hsq1)
      · exact hSne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hSne _ (by simp) _ (by simp) (hPi.symm.trans (heq.trans hQj))
      · exact hS1_not_B3 _ hsq1 x1 (hPi.symm.trans (heq.trans hQj))
      · exact hT_not_B3 _ (hT1_sub hp2) x0 (hQj.symm.trans (heq.symm.trans hPi))
      · exact hT_not_B3 _ (hT1_sub hq2) x0 (hQj.symm.trans (heq.symm.trans hPi))
      · exact hS1_not_B3 _ hsp2 x0 (hQj.symm.trans (heq.symm.trans hPi))
      · exact hS1_not_B3 _ hsq2 x0 (hQj.symm.trans (heq.symm.trans hPi))
      · have hx : x0 = x1 := hTinj (hPi.symm.trans (heq.trans hQj))
        subst hx; cases x0 <;> simp [VTree3Branch] at hx0 hx1
        · exact hc01 (hx0.symm.trans hx1)
        · exact hc01 (hx0.symm.trans hx1)
        · exact hc01 (hx0.symm.trans hx1)
    have hcyc : cycleGraph (d0 + d1 + 2) ⊑ G := by
      have hd0pos : 1 ≤ d0 := by rcases hd0 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hd1pos : 1 ≤ d1 := by rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      exact two_disj_paths_cycle G hd0pos hd1pos hP hQ hdisj
        (by rw [hP0, hQ0]; exact hpadj) (by rw [hPm, hQn]; exact hqadj)
    have hh0 : (parentS1 (parentT1 p.1)).2.1 = (parentS1 (parentT1 q.1)).2.1 := hph0.trans hqh0.symm
    rcases hd0 with ⟨rfl, _⟩ | ⟨rfl, _, ha0⟩ | ⟨rfl, _, hb0⟩ | ⟨rfl, hne0⟩
    · exfalso
      rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hgirth 6 (by omega) (by omega) hcyc
      · exact hno8 hcyc
      · exact hno10 hcyc
      · exact hno12 hcyc
    · refine ⟨fun _ => ?_, fun hne => absurd (congrArg Prod.snd ha0) hne⟩
      rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hk1⟩
      · exact absurd hcyc hno8
      · exact absurd hcyc hno10
      · exact absurd hcyc hno12
      · exact hk1
    · refine ⟨fun heq => absurd heq hb0, fun _ => ?_⟩
      rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hk1, _⟩ | ⟨rfl, _⟩
      · exact absurd hcyc hno10
      · exact absurd hcyc hno12
      · exact hk1
      · exact absurd hcyc hno16
    · exact absurd hh0 hne0
  have hEc_le2 : ∀ (c0 c1 : Fin 3) (h0 : Bool), c0 ≠ c1 → (Ec c0 h0 c1).card ≤ 2 := by
    intro c0 c1 h0 hc01
    let Ef := (Ec c0 h0 c1).filter (fun p => leafBitOf p.1 = false)
    let Et := (Ec c0 h0 c1).filter (fun p => leafBitOf p.1 = true)
    have hcard_eq : (Ec c0 h0 c1).card = Ef.card + Et.card :=
      card_filter_bool (Ec c0 h0 c1) (fun p => leafBitOf p.1)
    have hEf_le2 : Ef.card ≤ 2 := by
      have hinj : Set.InjOn (fun p : V × V => halfOf p.2) (Ef : Set (V × V)) := by
        intro p hp q hq heq
        by_contra hpq
        have ⟨hpE, hpf⟩ := Finset.mem_filter.mp hp
        have ⟨hqE, hqf⟩ := Finset.mem_filter.mp hq
        exact (hEc_pair c0 c1 h0 hc01 p hpE q hqE hpq).1 (hpf.trans hqf.symm) heq
      calc Ef.card = (Ef.image (fun p : V × V => halfOf p.2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
        _ = 2 := by decide
    have hEt_le2 : Et.card ≤ 2 := by
      have hinj : Set.InjOn (fun p : V × V => halfOf p.2) (Et : Set (V × V)) := by
        intro p hp q hq heq
        by_contra hpq
        have ⟨hpE, hpt⟩ := Finset.mem_filter.mp hp
        have ⟨hqE, hqt⟩ := Finset.mem_filter.mp hq
        exact (hEc_pair c0 c1 h0 hc01 p hpE q hqE hpq).1 (hpt.trans hqt.symm) heq
      calc Et.card = (Et.image (fun p : V × V => halfOf p.2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
        _ = 2 := by decide
    by_cases hEf0 : Ef.Nonempty
    · by_cases hEt0 : Et.Nonempty
      · obtain ⟨pf, hpf⟩ := hEf0
        obtain ⟨pt, hpt⟩ := hEt0
        have hEf1 : Ef.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
          by_contra hpq
          have ⟨hpE, hpf1⟩ := Finset.mem_filter.mp hp
          have ⟨hqE, hpf2⟩ := Finset.mem_filter.mp hq
          have ⟨hptE, hptt⟩ := Finset.mem_filter.mp hpt
          have h1 : halfOf p.2 = halfOf pt.2 := (hEc_pair c0 c1 h0 hc01 p hpE pt hptE
            (fun h => by rw [h] at hpf1; rw [hptt] at hpf1; cases hpf1)).2 (by rw [hpf1, hptt]; decide)
          have h2 : halfOf q.2 = halfOf pt.2 := (hEc_pair c0 c1 h0 hc01 q hqE pt hptE
            (fun h => by rw [h] at hpf2; rw [hptt] at hpf2; cases hpf2)).2 (by rw [hpf2, hptt]; decide)
          exact (hEc_pair c0 c1 h0 hc01 p hpE q hqE hpq).1 (hpf1.trans hpf2.symm) (h1.trans h2.symm)
        have hEt1 : Et.card ≤ 1 := Finset.card_le_one.mpr fun p hp q hq => by
          by_contra hpq
          have ⟨hpE, hpt1⟩ := Finset.mem_filter.mp hp
          have ⟨hqE, hpt2⟩ := Finset.mem_filter.mp hq
          have ⟨hpfE, hpff⟩ := Finset.mem_filter.mp hpf
          have h1 : halfOf p.2 = halfOf pf.2 := (hEc_pair c0 c1 h0 hc01 p hpE pf hpfE
            (fun h => by rw [h] at hpt1; rw [hpff] at hpt1; cases hpt1)).2 (by rw [hpt1, hpff]; decide)
          have h2 : halfOf q.2 = halfOf pf.2 := (hEc_pair c0 c1 h0 hc01 q hqE pf hpfE
            (fun h => by rw [h] at hpt2; rw [hpff] at hpt2; cases hpt2)).2 (by rw [hpt2, hpff]; decide)
          exact (hEc_pair c0 c1 h0 hc01 p hpE q hqE hpq).1 (hpt1.trans hpt2.symm) (h1.trans h2.symm)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hEt0; rw [hEt0, Finset.card_empty] at hcard_eq; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hEf0; rw [hEf0, Finset.card_empty] at hcard_eq; omega
  have hsum_Cross : ∑ t ∈ T1, (Cross t).card ≤ 24 := by
    let Eall : Finset (V × V) := (T1 ×ˢ T1).filter (fun p => G.Adj p.1 p.2 ∧ branchOf p.1 ≠ branchOf p.2)
    have hsum_eq : ∑ t ∈ T1, (Cross t).card = Eall.card := by
      have hdisj : Set.PairwiseDisjoint (T1 : Set V) (fun t => (Cross t).image (fun t' => (t, t'))) := by
        intro t1 _ t2 _ h12
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact h12 (congrArg Prod.fst h2).symm
      have hunion : T1.biUnion (fun t => (Cross t).image (fun t' => (t, t'))) = Eall := by
        ext ⟨t, t'⟩
        simp only [Finset.mem_biUnion, Finset.mem_image, Eall, Cross, Finset.mem_filter,
          Finset.mem_product, Finset.mem_inter, mem_neighborFinset]
        constructor
        · rintro ⟨a, ha, b, ⟨⟨hab, hbT⟩, hne⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨ha, hbT⟩, hab, hne.symm⟩
        · rintro ⟨⟨ht, ht'⟩, hadj, hne⟩
          exact ⟨t, ht, t', ⟨⟨hadj, ht'⟩, hne.symm⟩, rfl⟩
      rw [← hunion, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun t _ =>
        (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
    have hEall_sub : Eall ⊆ ((Finset.univ : Finset (Fin 3 × Bool × Fin 3)).filter (fun x => x.1 ≠ x.2.2)).biUnion
        (fun x => Ec x.1 x.2.1 x.2.2) := by
      intro p hp
      obtain ⟨hpP, hadj, hne⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_biUnion]
      refine ⟨(branchOf p.1, halfOf p.1, branchOf p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hpP, hadj, rfl, rfl, rfl⟩
    calc ∑ t ∈ T1, (Cross t).card = Eall.card := hsum_eq
      _ ≤ (((Finset.univ : Finset (Fin 3 × Bool × Fin 3)).filter (fun x => x.1 ≠ x.2.2)).biUnion
            (fun x => Ec x.1 x.2.1 x.2.2)).card := Finset.card_le_card hEall_sub
      _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin 3 × Bool × Fin 3)).filter (fun x => x.1 ≠ x.2.2),
            (Ec x.1 x.2.1 x.2.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ (Finset.univ : Finset (Fin 3 × Bool × Fin 3)).filter (fun x => x.1 ≠ x.2.2), 2 :=
            Finset.sum_le_sum fun x hx => hEc_le2 x.1 x.2.2 x.2.1 (Finset.mem_filter.mp hx).2
      _ = 24 := by rw [Finset.sum_const, smul_eq_mul, cross_idx_card]
  -- Bound 3: under ¬C12, deg_{T1}(u) ≤ 1 for all u ∈ U, so e(T1, U) ≤ U.card
  have hU_deg_le1 : ∀ u ∈ U, ((G.neighborFinset u) ∩ T1).card ≤ 1 := fun u hu =>
    Finset.card_le_one.mpr fun t1 ht1 t2 ht2 => by
      have huT : u ∈ T := (Finset.mem_sdiff.mp hu).1
      have hu_not_T1 : u ∉ T1 := (Finset.mem_sdiff.mp hu).2
      have ht1' := (Finset.mem_inter.mp ht1).2
      have ht2' := (Finset.mem_inter.mp ht2).2
      have ⟨hs1, hq1⟩ := hparentT1_spec t1 ht1'
      have ⟨hs2, hq2⟩ := hparentT1_spec t2 ht2'
      exact U_deg_T1_le_1_of_no12 hgirth hno8 hno10 hno12 M
        (hT_not_B3 u huT) (hT_not_B3 t1 (hT1_sub ht1')) (hT_not_B3 t2 (hT1_sub ht2'))
        (hS1_not_B3 _ hs1) (hS1_not_B3 _ hs2)
        (fun x hx y hy heq => by
          have hxT : x ∈ T := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact huT
            · exact hT1_sub ht1'
            · exact hT1_sub ht2'
          have hyS : y ∈ S1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hs1
            · exact hs2
          exact hT_not_S1 x hxT (heq ▸ hyS))
        (fun h => hu_not_T1 (h ▸ ht1')) (fun h => hu_not_T1 (h ▸ ht2'))
        (hparentS1_adj _ hs1) (hparentS1_adj _ hs2) hq1 hq2
        ((mem_neighborFinset G u t1).mp (Finset.mem_inter.mp ht1).1)
        ((mem_neighborFinset G u t2).mp (Finset.mem_inter.mp ht2).1)
  have heT1U_le_U : ∑ t ∈ T1, ((G.neighborFinset t) ∩ U).card ≤ U.card := by
    rw [sum_inter_card_comm G T1 U]
    calc ∑ u ∈ U, ((G.neighborFinset u) ∩ T1).card ≤ ∑ _u ∈ U, 1 :=
          Finset.sum_le_sum fun u hu => hU_deg_le1 u hu
      _ = U.card := by simp
  have heT1_tot : (∑ t ∈ T1, (Sib t).card) + (∑ t ∈ T1, (Cross t).card) +
      (∑ t ∈ T1, ((G.neighborFinset t) ∩ U).card) = 2 * T1.card := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have : ∑ t ∈ T1, ((Sib t).card + (Cross t).card + ((G.neighborFinset t) ∩ U).card) = ∑ _t ∈ T1, 2 :=
      Finset.sum_congr rfl fun t ht => by rw [hT1_sib_cross t ht, hT1_split t ht]
    rw [this]; simp [mul_comm]
  have hT1_ge : 2 * S1.card ≤ T1.card + 6 := by linarith [hT1_card_eq, heST_eq, hS1m_le6]
  have hU_ge : 2 * T1.card ≤ S1.card + 24 + U.card := by linarith [heT1_tot, hsum_Sib, hT1s_le_S1, hsum_Cross, heT1U_le_U]
  omega

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 68 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 11 ⊑ G →
    cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    64 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 11 ⊑ G →
    cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    70 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hnc9 hnc10 hc11 hdist heven h64
  by_cases hc12 : cycleGraph 12 ⊑ G
  · by_cases hle68 : n ≤ 68
    · exact h1 n hle68 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hnc9 hnc10 hc11 hc12 hdist heven h64
    · have h70 : 70 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
      exact h2 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hnc9 hnc10 hc11 hc12 hdist heven h70
  · have hnc3 : ¬ cycleGraph 3 ⊑ G := no_c3_of_hyp G hc3
    have hnc4 : ¬ cycleGraph 4 ⊑ G := no_c4_of_hyp G hc4
    have hg7 : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G := fun L h3 h6 => by
      have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    have h76 : 76 ≤ n := by
      simpa using card_ge_76_of_no8_no9_no10_no12_no16 G hdeg hg7 hc8 hnc9 hnc10 hc12 h16 ⟨0, by omega⟩
    omega

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
