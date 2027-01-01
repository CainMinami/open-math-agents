import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-
Child reduction on `H1` (girth 7, `25 ≤ n ≤ 75`, `Even n`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1`.

Using the vertex-rooted depth-3 binary Moore tree `B₃(r)` (22 vertices, 12 leaves
`L₃ = U₀ ∪ U₁ ∪ U₂` with 4 leaves each) under `¬ C₈` and `¬ C₁₆`:
- If `C₁₆ ⊑ G`, the conclusion holds immediately with `k = 4`.
- Otherwise `¬ C₁₆ ⊑ G`:
  1. `B₃(r)` has 22 pairwise distinct vertices (girth ≥ 7), and the only non-tree edges
     inside `B₃(r)` are between leaves in distinct branches `Uᵢ, Uⱼ`.
  2. These leaf-to-leaf edges `M` form a matching (two at a leaf force `C₄`, `C₆`, or `C₈`),
     with at most 1 edge per half-branch to any other branch (else `C₆` or `C₈`), so `|Mᵢⱼ| ≤ 2`.
  3. At most one pair of branches has 2 edges in `M`: if `|M₀₁| = 2` and `|M₁₂| = 2`,
     the sibling pairs in `U₁` and opposite halves in `U₀, U₂` form an explicit `C₁₆`
     (`1 + 2 + 1 + 4 + 1 + 2 + 1 + 4 = 16`). Hence `|M| ≤ 4` and `e(L₃, S) = 24 - 2|M| ≥ 16`.
  4. Every vertex `w ∈ S = V \ B₃(r)` has `deg_{L₃}(w) ≤ 1` (two neighbors in the same
     branch give `C₄` or `C₆`; in different branches give `C₈`).
  5. Thus `|S| ≥ e(L₃, S) ≥ 16 ⇒ 38 ≤ n`, closing all `25 ≤ n ≤ 36` outright!
- Splits the remaining `38 ≤ n ≤ 75` on `C₉ ⊑ G` (`H1`) vs `¬ C₉ ⊑ G` (`H2`),
  both carrying `¬ C₁₆ ⊑ G` and `38 ≤ n`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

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

private theorem card_ge_38_of_girth7_no_c8_no_c16 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G)
    (hno8 : ¬ cycleGraph 8 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G) (r : V) :
    38 ≤ Fintype.card V := by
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
    cases p with | mk c1 a1 => cases q with | mk c2 a2 =>
    cases a1; cases a2; simp [vl3] at this; rcases this with ⟨rfl, rfl, rfl⟩; rfl
  have hL3_card : L3.card = 12 := by
    rw [Finset.card_image_of_injective _ hL3_inj]; decide
  let S : Finset V := Finset.univ \ B3
  have hS_card : S.card = Fintype.card V - 22 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hB3_card]
  -- Count edges leaving L3: each leaf has 1 neighbor in B3 \ L3 (its parent), so 2 in L3 ∪ S!
  have hleaf_split : ∀ p : Fin 3 × VLeaf3,
      ((G.neighborFinset (M.T (vl3 p.1 p.2))) ∩ S).card +
      ((G.neighborFinset (M.T (vl3 p.1 p.2))) ∩ L3).card = 2 := by
    intro ⟨c, a⟩
    let v := M.T (vl3 c a)
    have hpar_mem : M.T (.l2 c a.1) ∈ G.neighborFinset v ∩ (B3 \ L3) := by
      refine Finset.mem_inter.mpr ⟨(mem_neighborFinset G v _).mpr (M.adj_l3 c a.1 a.2).symm,
        Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem M.T (Finset.mem_univ _), ?_⟩⟩
      intro hmem; rw [Finset.mem_image] at hmem; obtain ⟨q, _, hq⟩ := hmem
      exact absurd (hTinj hq) (by simp [vl3])
    have hB2_eq : G.neighborFinset v ∩ (B3 \ L3) = {M.T (.l2 c a.1)} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hzN, hzB, hzL⟩
        rw [Finset.mem_image] at hzB; obtain ⟨t, _, rfl⟩ := hzB
        have htd : t.depth ≤ 2 := by
          cases t with
          | root => simp [VTree3Idx.depth]
          | l1 _ => simp [VTree3Idx.depth]
          | l2 _ _ => simp [VTree3Idx.depth]
          | l3 c' b1' b2' =>
            exfalso; exact hzL (Finset.mem_image.mpr ⟨⟨c', (b1', b2')⟩, Finset.mem_univ _, rfl⟩)
        have ht := leaf_nonleaf_adj_eq_parent hgirth M c a.1 a.2 t htd ((mem_neighborFinset G v _).mp hzN)
        rw [ht]
      · rintro rfl; exact Finset.mem_inter.mp hpar_mem |> fun h => ⟨h.1, (Finset.mem_sdiff.mp h.2).1, (Finset.mem_sdiff.mp h.2).2⟩
    have hunion : G.neighborFinset v =
        (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ L3) ∪ (G.neighborFinset v ∩ (B3 \ L3)) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, S]
      constructor
      · intro hz
        by_cases hB : z ∈ B3
        · by_cases hL : z ∈ L3
          · exact Or.inl (Or.inr ⟨hz, hL⟩)
          · exact Or.inr ⟨hz, hB, hL⟩
        · exact Or.inl (Or.inl ⟨hz, hB⟩)
      · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    have hd1 : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ L3) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (hL3_sub (Finset.mem_inter.mp h2).2)
    have hd2 : Disjoint ((G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ L3)) (G.neighborFinset v ∩ (B3 \ L3)) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hz2 := Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2
        rcases Finset.mem_union.mp h1 with hS | hL
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hS).2).2 hz2.1
        · exact hz2.2 (Finset.mem_inter.mp hL).2
    have hc := congrArg Finset.card hunion
    rw [card_neighborFinset_eq_degree, hdeg v, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hB2_eq, Finset.card_singleton] at hc
    change ((G.neighborFinset v) ∩ S).card + ((G.neighborFinset v) ∩ L3).card = 2
    omega
  -- Sum over L3:
  have hsum24 : (∑ v ∈ L3, ((G.neighborFinset v) ∩ S).card) +
      (∑ v ∈ L3, ((G.neighborFinset v) ∩ L3).card) = 24 := by
    rw [← Finset.sum_add_distrib, Finset.sum_image (fun x _ y _ h => hL3_inj h)]
    have : ∀ p ∈ (Finset.univ : Finset (Fin 3 × VLeaf3)),
        ((G.neighborFinset (M.T (vl3 p.1 p.2))) ∩ S).card +
        ((G.neighborFinset (M.T (vl3 p.1 p.2))) ∩ L3).card = 2 := fun p _ => hleaf_split p
    rw [Finset.sum_congr rfl this, Finset.sum_const]; decide
  -- Express ∑_{v ∈ L3} deg_{L3}(v) = 2 * (|E01| + |E12| + |E20|)
  let Ep := fun c1 c2 : Fin 3 =>
    Finset.univ.filter (fun p : VLeaf3 × VLeaf3 => G.Adj (M.T (vl3 c1 p.1)) (M.T (vl3 c2 p.2)))
  have hEp_symm : ∀ c1 c2 : Fin 3, (Ep c1 c2).card = (Ep c2 c1).card := fun c1 c2 => by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
    · intro p _ q _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm, rfl⟩
  have hL3_sum_eq : ∑ v ∈ L3, ((G.neighborFinset v) ∩ L3).card =
      2 * ((Ep 0 1).card + (Ep 1 2).card + (Ep 2 0).card) := by
    have hstep1 : ∑ v ∈ L3, ((G.neighborFinset v) ∩ L3).card =
        ∑ c1 : Fin 3, ∑ c2 : Fin 3, (Ep c1 c2).card :=
      sum_L3_deg_L3 G (fun c a => M.T (vl3 c a)) hL3_inj
    have hdiag : (Ep 0 0).card = 0 ∧ (Ep 1 1).card = 0 ∧ (Ep 2 2).card = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _; exact no_edge_same_branch hgirth M _ p.1 p.2)
    rw [hstep1, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hdiag.1, hdiag.2.1, hdiag.2.2, hEp_symm 1 0, hEp_symm 2 1, hEp_symm 0 2]
    omega
  -- Bound |E01| + |E12| + |E20| ≤ 4
  have h01_le : (Ep 0 1).card ≤ 2 := M_pair_card_le_2 hgirth hno8 M (by decide : (0 : Fin 3) ≠ 1)
  have h12_le : (Ep 1 2).card ≤ 2 := M_pair_card_le_2 hgirth hno8 M (by decide : (1 : Fin 3) ≠ 2)
  have h20_le : (Ep 2 0).card ≤ 2 := M_pair_card_le_2 hgirth hno8 M (by decide : (2 : Fin 3) ≠ 0)
  have hM_le4 : (Ep 0 1).card + (Ep 1 2).card + (Ep 2 0).card ≤ 4 := by
    by_contra hgt
    have hcase : ((Ep 0 1).card = 2 ∧ (Ep 1 2).card = 2) ∨
        ((Ep 1 2).card = 2 ∧ (Ep 2 0).card = 2) ∨
        ((Ep 2 0).card = 2 ∧ (Ep 0 1).card = 2) := by omega
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact M_not_two_pairs hgirth hno8 hno16 M (by decide) (by decide) (by decide) h1 h2
    · exact M_not_two_pairs hgirth hno8 hno16 M (by decide) (by decide) (by decide) h1 h2
    · exact M_not_two_pairs hgirth hno8 hno16 M (by decide) (by decide) (by decide) h1 h2
  -- Bound e(L3, S) ≤ |S|
  have he_le_S : ∑ v ∈ L3, ((G.neighborFinset v) ∩ S).card ≤ S.card := by
    rw [sum_inter_card_comm G L3 S]
    calc ∑ w ∈ S, ((G.neighborFinset w) ∩ L3).card
        ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum fun w hw => by
          have hwT : ∀ t, w ≠ M.T t := fun t ht =>
            (Finset.mem_sdiff.mp hw).2 (ht ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ t))
          exact Finset.card_le_one.mpr fun x hx y hy => by
            rcases Finset.mem_inter.mp hx with ⟨hxN, hxL⟩
            rcases Finset.mem_inter.mp hy with ⟨hyN, hyL⟩
            rw [Finset.mem_image] at hxL hyL
            obtain ⟨px, _, rfl⟩ := hxL; obtain ⟨py, _, rfl⟩ := hyL
            have ⟨hc, ha⟩ := deg_L3_le_one_of_out hgirth hno8 M w hwT
              ((mem_neighborFinset G w _).mp hxN) ((mem_neighborFinset G w _).mp hyN)
            rw [hc, ha]
      _ = S.card := by simp
  have hB3_le : 22 ≤ Fintype.card V := by rw [← hB3_card]; exact Finset.card_le_univ _
  omega

def H1 : Prop :=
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
    cycleGraph 9 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    38 ≤ n →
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
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    38 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 hc7 hdist heven h25
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hcyc, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hcyc, by simpa using hlen⟩
  have hnc3 : ¬ cycleGraph 3 ⊑ G := no_c3_of_hyp G hc3
  have hnc4 : ¬ cycleGraph 4 ⊑ G := no_c4_of_hyp G hc4
  have hg7 : ∀ L, 3 ≤ L → L ≤ 6 → ¬ cycleGraph L ⊑ G := fun L h3 h6 => by
    have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  have h38 : 38 ≤ n := by
    simpa using card_ge_38_of_girth7_no_c8_no_c16 G hdeg hg7 hc8 h16 ⟨0, by omega⟩
  by_cases hc9 : cycleGraph 9 ⊑ G
  · exact h1 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hdist heven h38
  · exact h2 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hdist heven h38

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
