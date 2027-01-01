import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Child reduction on `H2` (girth 9, `46 ≤ n ≤ 75`, `Even n`) of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1`.

Using the vertex-rooted depth-4 binary Moore tree `B₄(r)` (46 vertices, `L₄ = U₀ ∪ U₁ ∪ U₂` with 8 leaves each)
**under `¬ C₁₆`**:
- If `C₁₆ ⊑ G`, the conclusion holds immediately with `k = 4`.
- Otherwise `¬ C₁₆ ⊑ G`:
  1. Every pair of edges in `M` (edges between different `Uᵢ, Uⱼ`) meeting a shared subtree `Uⱼ` in opposite halves
     gives an explicit `C₁₆` (`4 + 4 + 1 + 6 + 1 = 16`), forcing `|M| ≤ 8`, hence `e(L₄, S) = 48 - 2|M| ≥ 32`.
  2. At most ONE vertex `w ∈ S = V \ B₄(r)` can have `deg_{L₄}(w) = 3`: two such vertices `w₁ ≠ w₂` have
     subtree distances `d_c ∈ {0, 2, 4, 6}`; any `d_c = 4` gives `C₁₆` (`4+4+2+4+2`), any two `6`s give `C₁₆`
     (`6+6+4`), and otherwise at least two `d_c ≤ 2` give a cycle of length `≤ 8 < 9`.
  3. Thus `32 ≤ e(L₄, S) ≤ 2|S| + 1 ⇒ |S| ≥ 16 ⇒ 62 ≤ n`, closing all `46 ≤ n ≤ 60` (including the
     58-vertex (3,9)-cages) outright!
- Splits the remaining `62 ≤ n ≤ 75` cleanly on `C₁₀ ⊑ G` (`H1`) vs `¬ C₁₀ ⊑ G` (`H2`).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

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

/- ### Explicit 46-vertex depth-4 vertex Moore tree -/

private inductive VTreeIdx : Type
  | root
  | l1 (c : Fin 3)
  | l2 (c : Fin 3) (b1 : Bool)
  | l3 (c : Fin 3) (b1 b2 : Bool)
  | l4 (c : Fin 3) (b1 b2 b3 : Bool)
  deriving DecidableEq

private def allFin3 : List (Fin 3) := [0, 1, 2]
private def allBools : List Bool := [false, true]

private def allVTreeIdxList : List VTreeIdx :=
  [VTreeIdx.root] ++
  (allFin3.map VTreeIdx.l1) ++
  (allFin3.flatMap fun c => allBools.map fun b1 => VTreeIdx.l2 c b1) ++
  (allFin3.flatMap fun c => allBools.flatMap fun b1 => allBools.map fun b2 => VTreeIdx.l3 c b1 b2) ++
  (allFin3.flatMap fun c => allBools.flatMap fun b1 => allBools.flatMap fun b2 => allBools.map fun b3 => VTreeIdx.l4 c b1 b2 b3)

private lemma allVTreeIdxList_nodup : allVTreeIdxList.Nodup := by decide
private lemma allVTreeIdxList_len : allVTreeIdxList.length = 46 := by decide
private lemma mem_allVTreeIdxList (t : VTreeIdx) : t ∈ allVTreeIdxList := by
  cases t with
  | root => decide
  | l1 c => fin_cases c <;> decide
  | l2 c b1 => fin_cases c <;> cases b1 <;> decide
  | l3 c b1 b2 => fin_cases c <;> cases b1 <;> cases b2 <;> decide
  | l4 c b1 b2 b3 => fin_cases c <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private instance : Fintype VTreeIdx :=
  ⟨⟨allVTreeIdxList, allVTreeIdxList_nodup⟩, mem_allVTreeIdxList⟩

private lemma card_VTreeIdx : Fintype.card VTreeIdx = 46 := allVTreeIdxList_len

private def VTreeIdx.depth : VTreeIdx → ℕ
  | root => 0
  | l1 _ => 1
  | l2 _ _ => 2
  | l3 _ _ _ => 3
  | l4 _ _ _ _ => 4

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

private structure VertexMooreTree {V : Type*} (G : SimpleGraph V) where
  T : VTreeIdx → V
  adj_l1 : ∀ c, G.Adj (T .root) (T (.l1 c))
  adj_l2 : ∀ c b1, G.Adj (T (.l1 c)) (T (.l2 c b1))
  adj_l3 : ∀ c b1 b2, G.Adj (T (.l2 c b1)) (T (.l3 c b1 b2))
  adj_l4 : ∀ c b1 b2 b3, G.Adj (T (.l3 c b1 b2)) (T (.l4 c b1 b2 b3))
  inj_l1 : Function.Injective (fun c => T (.l1 c))
  ne_l2_par : ∀ c b1, T (.l2 c b1) ≠ T .root
  ne_l2 : ∀ c, T (.l2 c false) ≠ T (.l2 c true)
  ne_l3_par : ∀ c b1 b2, T (.l3 c b1 b2) ≠ T (.l1 c)
  ne_l3 : ∀ c b1, T (.l3 c b1 false) ≠ T (.l3 c b1 true)
  ne_l4_par : ∀ c b1 b2 b3, T (.l4 c b1 b2 b3) ≠ T (.l2 c b1)
  ne_l4 : ∀ c b1 b2, T (.l4 c b1 b2 false) ≠ T (.l4 c b1 b2 true)

private noncomputable def buildVertexMooreTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (r : V) : VertexMooreTree G := by
  let f1 := Classical.choose (three_neighbors G hdeg r)
  have hf1 := Classical.choose_spec (three_neighbors G hdeg r)
  let f2 : Fin 3 → Bool → V := fun c =>
    Classical.choose (two_other_neighbors G hdeg (f1 c) r (hf1.2 c).symm)
  have hf2 := fun c => Classical.choose_spec (two_other_neighbors G hdeg (f1 c) r (hf1.2 c).symm)
  let f3 : Fin 3 → Bool → Bool → V := fun c b1 =>
    Classical.choose (two_other_neighbors G hdeg (f2 c b1) (f1 c) ((hf2 c).2.1 b1).symm)
  have hf3 := fun c b1 => Classical.choose_spec (two_other_neighbors G hdeg (f2 c b1) (f1 c) ((hf2 c).2.1 b1).symm)
  let f4 : Fin 3 → Bool → Bool → Bool → V := fun c b1 b2 =>
    Classical.choose (two_other_neighbors G hdeg (f3 c b1 b2) (f2 c b1) ((hf3 c b1).2.1 b2).symm)
  have hf4 := fun c b1 b2 => Classical.choose_spec (two_other_neighbors G hdeg (f3 c b1 b2) (f2 c b1) ((hf3 c b1).2.1 b2).symm)
  refine
    { T := fun
        | .root => r
        | .l1 c => f1 c
        | .l2 c b1 => f2 c b1
        | .l3 c b1 b2 => f3 c b1 b2
        | .l4 c b1 b2 b3 => f4 c b1 b2 b3
      adj_l1 := hf1.2
      adj_l2 := fun c b1 => (hf2 c).2.1 b1
      adj_l3 := fun c b1 b2 => (hf3 c b1).2.1 b2
      adj_l4 := fun c b1 b2 b3 => (hf4 c b1 b2).2.1 b3
      inj_l1 := hf1.1
      ne_l2_par := fun c b1 => (hf2 c).2.2 b1
      ne_l2 := fun c => (hf2 c).1
      ne_l3_par := fun c b1 b2 => (hf3 c b1).2.2 b2
      ne_l3 := fun c b1 => (hf3 c b1).1
      ne_l4_par := fun c b1 b2 b3 => (hf4 c b1 b2).2.2 b3
      ne_l4 := fun c b1 b2 => (hf4 c b1 b2).1 }

/- ### Paths from root, injectivity of all 46 vertices, and non-adjacency -/

private def vpath {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree G) (t : VTreeIdx) :
    Fin (t.depth + 1) → V :=
  match t with
  | .root => fun _ => M.T .root
  | .l1 c => fun i => if i.val = 0 then M.T .root else M.T (.l1 c)
  | .l2 c b1 => fun i => if i.val = 0 then M.T .root else if i.val = 1 then M.T (.l1 c) else M.T (.l2 c b1)
  | .l3 c b1 b2 => fun i =>
      if i.val = 0 then M.T .root else if i.val = 1 then M.T (.l1 c)
      else if i.val = 2 then M.T (.l2 c b1) else M.T (.l3 c b1 b2)
  | .l4 c b1 b2 b3 => fun i =>
      if i.val = 0 then M.T .root else if i.val = 1 then M.T (.l1 c)
      else if i.val = 2 then M.T (.l2 c b1) else if i.val = 3 then M.T (.l3 c b1 b2)
      else M.T (.l4 c b1 b2 b3)

private lemma vpath_start {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree G) (t : VTreeIdx) :
    vpath M t ⟨0, by omega⟩ = M.T .root := by cases t <;> rfl

private lemma vpath_end {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree G) (t : VTreeIdx) :
    vpath M t ⟨t.depth, by omega⟩ = M.T t := by cases t <;> rfl

private lemma vpath_walk {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree G) (t : VTreeIdx) :
    IsWalk G t.depth (vpath M t) := by
  cases t with
  | root => intro i; exact Fin.elim0 i
  | l1 c => intro i; fin_cases i; exact M.adj_l1 c
  | l2 c b1 => intro i; fin_cases i; exact M.adj_l1 c; exact M.adj_l2 c b1
  | l3 c b1 b2 => intro i; fin_cases i; exact M.adj_l1 c; exact M.adj_l2 c b1; exact M.adj_l3 c b1 b2
  | l4 c b1 b2 b3 =>
    intro i; fin_cases i
    · exact M.adj_l1 c
    · exact M.adj_l2 c b1
    · exact M.adj_l3 c b1 b2
    · exact M.adj_l4 c b1 b2 b3

private lemma vpath_nb {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree G) (t : VTreeIdx) :
    ∀ i : ℕ, (hi : i + 2 ≤ t.depth) → vpath M t ⟨i, by omega⟩ ≠ vpath M t ⟨i + 2, by omega⟩ := by
  cases t with
  | root => intro i hi; simp [VTreeIdx.depth] at hi
  | l1 _ => intro i hi; simp [VTreeIdx.depth] at hi
  | l2 c b1 =>
    intro i hi; have : i = 0 := by simp [VTreeIdx.depth] at hi; omega
    subst this; exact (M.ne_l2_par c b1).symm
  | l3 c b1 b2 =>
    intro i hi; have : i = 0 ∨ i = 1 := by simp [VTreeIdx.depth] at hi; omega
    rcases this with rfl | rfl
    · exact (M.ne_l2_par c b1).symm
    · exact (M.ne_l3_par c b1 b2).symm
  | l4 c b1 b2 b3 =>
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [VTreeIdx.depth] at hi; omega
    rcases this with rfl | rfl | rfl
    · exact (M.ne_l2_par c b1).symm
    · exact (M.ne_l3_par c b1 b2).symm
    · exact (M.ne_l4_par c b1 b2 b3).symm

private theorem nb_walk_simple_g9 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    {d : ℕ} (hd : d ≤ 8) {p : Fin (d + 1) → V}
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
        have hidx : (⟨i + (k + 1).val, by omega⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx, heq]
        have hidx2 : (⟨i + L, by omega⟩ : Fin (d + 1)) = ⟨i + k.val + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx2]; exact hw ⟨i + k.val, by omega⟩
      · have hk1 : (k + 1).val = k.val + 1 := by rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨i + (k + 1).val, by omega⟩ : Fin (d + 1)) = ⟨i + k.val + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hidx]; exact hw ⟨i + k.val, by omega⟩
  exact hgirth L hL3 (by omega) hcyc

private lemma vpath_simple {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G) (t : VTreeIdx) :
    IsSimplePath G t.depth (vpath M t) :=
  nb_walk_simple_g9 hgirth (by cases t <;> simp [VTreeIdx.depth]) (vpath_walk M t) (vpath_nb M t)

private lemma vpath_ne {V : Type*} {G : SimpleGraph V} (M : VertexMooreTree G)
    {t1 t2 : VTreeIdx} (hne : t1 ≠ t2) :
    t1.depth ≠ t2.depth ∨ ∃ i : ℕ, ∃ hi1 : i ≤ t1.depth, ∃ hi2 : i ≤ t2.depth,
      vpath M t1 ⟨i, by omega⟩ ≠ vpath M t2 ⟨i, by omega⟩ := by
  by_cases hd : t1.depth = t2.depth
  · right
    cases t1 <;> cases t2 <;> simp only [VTreeIdx.depth] at hd hne ⊢ <;> try omega
    · exact absurd rfl hne
    · rename_i c1 c2
      refine ⟨1, by omega, by omega, fun h => hne (by rw [M.inj_l1 h])⟩
    · rename_i c1 a1 c2 b1
      by_cases hc : c1 = c2
      · subst hc
        have h1 : a1 ≠ b1 := fun h => hne (by subst h; rfl)
        refine ⟨2, by omega, by omega, ?_⟩
        cases a1 <;> cases b1 <;> simp_all [vpath, M.ne_l2, (M.ne_l2 _).symm]
      · exact ⟨1, by omega, by omega, fun h => hc (M.inj_l1 h)⟩
    · rename_i c1 a1 a2 c2 b1 b2
      by_cases hc : c1 = c2
      · subst hc
        by_cases h1 : a1 = b1
        · subst h1
          have h2 : a2 ≠ b2 := fun h => hne (by subst h; rfl)
          refine ⟨3, by omega, by omega, ?_⟩
          cases a2 <;> cases b2 <;> simp_all [vpath, M.ne_l3, (M.ne_l3 _ _).symm]
        · refine ⟨2, by omega, by omega, ?_⟩
          cases a1 <;> cases b1 <;> simp_all [vpath, M.ne_l2, (M.ne_l2 _).symm]
      · exact ⟨1, by omega, by omega, fun h => hc (M.inj_l1 h)⟩
    · rename_i c1 a1 a2 a3 c2 b1 b2 b3
      by_cases hc : c1 = c2
      · subst hc
        by_cases h1 : a1 = b1
        · subst h1
          by_cases h2 : a2 = b2
          · subst h2
            have h3 : a3 ≠ b3 := fun h => hne (by subst h; rfl)
            refine ⟨4, by omega, by omega, ?_⟩
            cases a3 <;> cases b3 <;> simp_all [vpath, M.ne_l4, (M.ne_l4 _ _ _).symm]
          · refine ⟨3, by omega, by omega, ?_⟩
            cases a2 <;> cases b2 <;> simp_all [vpath, M.ne_l3, (M.ne_l3 _ _).symm]
        · refine ⟨2, by omega, by omega, ?_⟩
          cases a1 <;> cases b1 <;> simp_all [vpath, M.ne_l2, (M.ne_l2 _).symm]
      · exact ⟨1, by omega, by omega, fun h => hc (M.inj_l1 h)⟩
  · exact Or.inl hd

private theorem vtree_injective {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G) :
    Function.Injective M.T := by
  intro t1 t2 heq
  by_contra hne
  have hP := vpath_simple hgirth M t1
  have hQ := vpath_simple hgirth M t2
  have h0 : vpath M t1 ⟨0, by omega⟩ = vpath M t2 ⟨0, by omega⟩ := by rw [vpath_start, vpath_start]
  have hend : vpath M t1 ⟨t1.depth, by omega⟩ = vpath M t2 ⟨t2.depth, by omega⟩ := by rw [vpath_end, vpath_end]; exact heq
  obtain ⟨L, hL3, hLle, hC⟩ := two_distinct_paths_cycle hP hQ h0 hend (vpath_ne M hne)
  have hd1 : t1.depth ≤ 4 := by cases t1 <;> simp [VTreeIdx.depth]
  have hd2 : t2.depth ≤ 4 := by cases t2 <;> simp [VTreeIdx.depth]
  exact hgirth L hL3 (by omega) hC

private abbrev VLeaf := Bool × Bool × Bool

private def vl4 (c : Fin 3) (a : VLeaf) : VTreeIdx := .l4 c a.1 a.2.1 a.2.2

-- No vertex v (not in T_c at depth ≤ 3) can have 2 distinct neighbors in the same subtree U_c!
private lemma at_most_one_nb_in_subtree {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    (c : Fin 3) (v : V) (hv : ∀ b1 b2, v ≠ M.T (.l1 c) ∧ v ≠ M.T (.l2 c b1) ∧ v ≠ M.T (.l3 c b1 b2))
    (a a' : VLeaf) (h1 : G.Adj v (M.T (vl4 c a))) (h2 : G.Adj v (M.T (vl4 c a'))) : a = a' := by
  rcases a with ⟨a1, a2, a3⟩; rcases a' with ⟨a1', a2', a3'⟩
  have hTinj := vtree_injective hgirth M
  by_contra hne
  by_cases h1eq : a1 = a1'
  · subst h1eq
    by_cases h2eq : a2 = a2'
    · subst h2eq
      have h3ne : a3 ≠ a3' := fun h => hne (by subst h; rfl)
      let seq : Fin 4 → V := ![v, M.T (.l4 c a1 a2 a3), M.T (.l3 c a1 a2), M.T (.l4 c a1 a2 a3')]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first
          | exact absurd hij h1.ne | exact absurd hij.symm h1.ne
          | exact absurd hij h2.ne | exact absurd hij.symm h2.ne
          | exact absurd hij (hv a1 a2).2.2 | exact absurd hij.symm (hv a1 a2).2.2
          | exact absurd (hTinj hij) (by simp [h3ne, Ne.symm h3ne])
      refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l4 c a1 a2 a3).symm
      · exact M.adj_l4 c a1 a2 a3'
      · exact h2.symm
    · let seq : Fin 6 → V := ![
        v, M.T (.l4 c a1 a2 a3), M.T (.l3 c a1 a2), M.T (.l2 c a1), M.T (.l3 c a1 a2'), M.T (.l4 c a1 a2' a3')]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first
          | exact absurd hij h1.ne | exact absurd hij.symm h1.ne
          | exact absurd hij h2.ne | exact absurd hij.symm h2.ne
          | exact absurd hij (hv a1 a2).2.1 | exact absurd hij.symm (hv a1 a2).2.1
          | exact absurd hij (hv a1 a2).2.2 | exact absurd hij.symm (hv a1 a2).2.2
          | exact absurd hij (hv a1 a2').2.2 | exact absurd hij.symm (hv a1 a2').2.2
          | exact absurd (hTinj hij) (by simp [h2eq, Ne.symm h2eq])
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l4 c a1 a2 a3).symm
      · exact (M.adj_l3 c a1 a2).symm
      · exact M.adj_l3 c a1 a2'
      · exact M.adj_l4 c a1 a2' a3'
      · exact h2.symm
  · let seq : Fin 8 → V := ![
      v, M.T (.l4 c a1 a2 a3), M.T (.l3 c a1 a2), M.T (.l2 c a1), M.T (.l1 c),
      M.T (.l2 c a1'), M.T (.l3 c a1' a2'), M.T (.l4 c a1' a2' a3')]
    have hinj : Function.Injective seq := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first
        | exact absurd hij h1.ne | exact absurd hij.symm h1.ne
        | exact absurd hij h2.ne | exact absurd hij.symm h2.ne
        | exact absurd hij (hv a1 a2).1 | exact absurd hij.symm (hv a1 a2).1
        | exact absurd hij (hv a1 a2).2.1 | exact absurd hij.symm (hv a1 a2).2.1
        | exact absurd hij (hv a1' a2').2.1 | exact absurd hij.symm (hv a1' a2').2.1
        | exact absurd hij (hv a1 a2).2.2 | exact absurd hij.symm (hv a1 a2).2.2
        | exact absurd hij (hv a1' a2').2.2 | exact absurd hij.symm (hv a1' a2').2.2
        | exact absurd (hTinj hij) (by simp [h1eq, Ne.symm h1eq])
    refine hgirth 8 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact (M.adj_l4 c a1 a2 a3).symm
    · exact (M.adj_l3 c a1 a2).symm
    · exact (M.adj_l2 c a1).symm
    · exact M.adj_l2 c a1'
    · exact M.adj_l3 c a1' a2'
    · exact M.adj_l4 c a1' a2' a3'
    · exact h2.symm

-- No edges inside the same U_c, and no edges from l4 c a back to depth ≤ 3 except its parent l3 c a1 a2!
private lemma vleaf_adj_in_tree {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    (c : Fin 3) (a1 a2 a3 : Bool) (t : VTreeIdx)
    (hadj : G.Adj (M.T (.l4 c a1 a2 a3)) (M.T t)) :
    t = .l3 c a1 a2 ∨ ∃ c' : Fin 3, c' ≠ c ∧ ∃ b : VLeaf, t = vl4 c' b := by
  have hTinj := vtree_injective hgirth M
  by_cases hl4 : t.depth = 4
  · cases t with
    | root | l1 _ | l2 _ _ | l3 _ _ _ => simp [VTreeIdx.depth] at hl4
    | l4 c' b1 b2 b3 =>
    by_cases hc : c' = c
    · subst c'
      exfalso
      -- Two leaves in same U_c adjacent ⇒ cycle of length 3, 5, or 7!
      by_cases h1 : a1 = b1
      · subst h1
        by_cases h2 : a2 = b2
        · subst h2
          have h3 : a3 ≠ b3 := fun h => hadj.ne (by subst h; rfl)
          let seq : Fin 3 → VTreeIdx := ![.l4 c a1 a2 a3, .l3 c a1 a2, .l4 c a1 a2 b3]
          have hinj : Function.Injective seq := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, h3, Ne.symm h3] at hij ⊢
          refine hgirth 3 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
          intro i; fin_cases i
          · exact (M.adj_l4 c a1 a2 a3).symm
          · exact M.adj_l4 c a1 a2 b3
          · simpa [seq] using hadj.symm
        · let seq : Fin 5 → VTreeIdx := ![.l4 c a1 a2 a3, .l3 c a1 a2, .l2 c a1, .l3 c a1 b2, .l4 c a1 b2 b3]
          have hinj : Function.Injective seq := by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, h2, Ne.symm h2] at hij ⊢
          refine hgirth 5 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
          intro i; fin_cases i
          · exact (M.adj_l4 c a1 a2 a3).symm
          · exact (M.adj_l3 c a1 a2).symm
          · exact M.adj_l3 c a1 b2
          · exact M.adj_l4 c a1 b2 b3
          · simpa [seq] using hadj.symm
      · let seq : Fin 7 → VTreeIdx := ![
          .l4 c a1 a2 a3, .l3 c a1 a2, .l2 c a1, .l1 c, .l2 c b1, .l3 c b1 b2, .l4 c b1 b2 b3]
        have hinj : Function.Injective seq := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, h1, Ne.symm h1] at hij ⊢
        refine hgirth 7 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
        intro i; fin_cases i
        · exact (M.adj_l4 c a1 a2 a3).symm
        · exact (M.adj_l3 c a1 a2).symm
        · exact (M.adj_l2 c a1).symm
        · exact M.adj_l2 c b1
        · exact M.adj_l3 c b1 b2
        · exact M.adj_l4 c b1 b2 b3
        · simpa [seq] using hadj.symm
    · exact Or.inr ⟨c', hc, (b1, b2, b3), rfl⟩
  · by_cases hpar : t = .l3 c a1 a2
    · exact Or.inl hpar
    · exfalso
      -- Extend vpath M (.l4 c a1 a2 a3) (len 4) by 1 edge to M.T t (len 5) vs vpath M t (len ≤ 3) ⇒ cycle ≤ 8!
      have hP := vpath_simple hgirth M (.l4 c a1 a2 a3)
      have hQ := vpath_simple hgirth M t
      let P' : Fin 6 → V := fun i => if h : i.val ≤ 4 then vpath M (.l4 c a1 a2 a3) ⟨i.val, by simp [VTreeIdx.depth]; omega⟩ else M.T t
      have hP'w : IsWalk G 5 P' := by
        intro i
        by_cases hi : i.val < 4
        · simp only [P', Fin.val_castSucc, Fin.val_succ, show i.val ≤ 4 by omega, show i.val + 1 ≤ 4 by omega, ↓reduceDIte]
          exact hP.1 ⟨i.val, hi⟩
        · have hieq : i.val = 4 := by omega
          simp only [P', Fin.val_castSucc, Fin.val_succ, show i.val ≤ 4 by omega, show ¬ (i.val + 1 ≤ 4) by omega, ↓reduceDIte]
          have hidx : (⟨i.val, by show i.val < 5; omega⟩ : Fin ((VTreeIdx.l4 c a1 a2 a3).depth + 1)) = ⟨4, by show 4 < 5; omega⟩ := Fin.ext hieq
          rw [hidx]; exact hadj
      have hP'nb : ∀ i : ℕ, (hi : i + 2 ≤ 5) → P' ⟨i, by omega⟩ ≠ P' ⟨i + 2, by omega⟩ := by
        intro i hi
        by_cases hilt : i + 2 ≤ 4
        · simp only [P', show i ≤ 4 by omega, hilt, ↓reduceDIte]; exact vpath_nb M (.l4 c a1 a2 a3) i hilt
        · have hi3 : i = 3 := by omega
          subst hi3
          simp only [P', show 3 ≤ 4 by omega, show ¬ (3 + 2 ≤ 4) by omega, ↓reduceDIte]
          intro hback; exact hpar (hTinj hback).symm
      have hP's := nb_walk_simple_g9 hgirth (by omega) hP'w hP'nb
      have h0 : P' ⟨0, by omega⟩ = vpath M t ⟨0, by omega⟩ := by simp only [P', Nat.zero_le, ↓reduceDIte, vpath_start]
      have hend : P' ⟨5, by omega⟩ = vpath M t ⟨t.depth, by omega⟩ := by simp [P', vpath_end]
      have htd : t.depth ≤ 3 := by cases t <;> simp [VTreeIdx.depth] at hl4 ⊢
      obtain ⟨L, hL3, hLle, hC⟩ := two_distinct_paths_cycle hP's hQ h0 hend (Or.inl (by omega))
      exact hgirth L hL3 (by omega) hC

/- ### C₁₆ lemmas for M (edges between different Uᵢ, Uⱼ) and S₃ (deg 3 into L₄) -/

-- Two edges (a ∈ Uᵢ, b ∈ Uⱼ) and (b' ∈ Uⱼ, c ∈ Uₖ) with b.1 ≠ b'.1 form an explicit C₁₆!
private lemma no_M_opp_half {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : VertexMooreTree G)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b b' c : VLeaf) (hb : b.1 ≠ b'.1)
    (h1 : G.Adj (M.T (vl4 i a)) (M.T (vl4 j b)))
    (h2 : G.Adj (M.T (vl4 j b')) (M.T (vl4 k c))) : False := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  rcases b' with ⟨b1', b2', b3'⟩; rcases c with ⟨c1, c2, c3⟩
  dsimp only at hb
  have hTinj := vtree_injective hgirth M
  let seq : Fin 16 → VTreeIdx := ![
    .root,
    .l1 i, .l2 i a1, .l3 i a1 a2, .l4 i a1 a2 a3,
    .l4 j b1 b2 b3, .l3 j b1 b2, .l2 j b1, .l1 j,
    .l2 j b1', .l3 j b1' b2', .l4 j b1' b2' b3',
    .l4 k c1 c2 c3, .l3 k c1 c2, .l2 k c1, .l1 k
  ]
  have hinj : Function.Injective seq := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [seq, hij, Ne.symm hij, hjk, Ne.symm hjk, hik, Ne.symm hik, hb, Ne.symm hb] at hxy ⊢
  refine hno16 (polygon_copy G (by omega) (fun x => M.T (seq x)) (hTinj.comp hinj) ?_)
  intro x; fin_cases x
  · exact M.adj_l1 i
  · exact M.adj_l2 i a1
  · exact M.adj_l3 i a1 a2
  · exact M.adj_l4 i a1 a2 a3
  · exact h1
  · exact (M.adj_l4 j b1 b2 b3).symm
  · exact (M.adj_l3 j b1 b2).symm
  · exact (M.adj_l2 j b1).symm
  · exact M.adj_l2 j b1'
  · exact M.adj_l3 j b1' b2'
  · exact M.adj_l4 j b1' b2' b3'
  · exact h2
  · exact (M.adj_l4 k c1 c2 c3).symm
  · exact (M.adj_l3 k c1 c2).symm
  · exact (M.adj_l2 k c1).symm
  · exact (M.adj_l1 k).symm

-- Inside a single half-half (a.1 = a'.1, b.1 = b'.1) of M_{ij}, two distinct edges must have a.2.1 ≠ a'.2.1 (else cycle ≤ 8)!
private lemma M_half_half_a2_ne {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    {i j : Fin 3} (hij : i ≠ j)
    (a a' b b' : VLeaf) (ha1 : a.1 = a'.1) (ha2 : a.2.1 = a'.2.1) (hb1 : b.1 = b'.1)
    (h1 : G.Adj (M.T (vl4 i a)) (M.T (vl4 j b)))
    (h2 : G.Adj (M.T (vl4 i a')) (M.T (vl4 j b'))) : a = a' ∧ b = b' := by
  rcases a with ⟨a1, a2, a3⟩; rcases a' with ⟨a1', a2', a3'⟩
  rcases b with ⟨b1, b2, b3⟩; rcases b' with ⟨b1', b2', b3'⟩
  dsimp only at ha1 ha2 hb1; subst ha1 ha2 hb1
  have hTinj := vtree_injective hgirth M
  by_cases h3 : a3 = a3'
  · subst h3
    have hne : ∀ x y, M.T (vl4 i (a1, a2, a3)) ≠ M.T (.l1 j) ∧ M.T (vl4 i (a1, a2, a3)) ≠ M.T (.l2 j x) ∧ M.T (vl4 i (a1, a2, a3)) ≠ M.T (.l3 j x y) :=
      fun x y => ⟨fun h => (by cases hTinj h), fun h => (by cases hTinj h), fun h => (by cases hTinj h)⟩
    exact ⟨rfl, at_most_one_nb_in_subtree hgirth M j _ hne (b1, b2, b3) (b1, b2', b3') h1 h2⟩
  · exfalso
    by_cases hb2 : b2 = b2'
    · subst hb2
      by_cases hb3 : b3 = b3'
      · subst hb3
        let seq : Fin 4 → VTreeIdx := ![.l4 i a1 a2 a3, .l3 i a1 a2, .l4 i a1 a2 a3', .l4 j b1 b2 b3]
        have hinj : Function.Injective seq := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp [seq, hij, Ne.symm hij, h3, Ne.symm h3] at hxy ⊢
        refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) (fun x => M.T (seq x)) (hTinj.comp hinj) ?_)
        intro x; fin_cases x
        · exact (M.adj_l4 i a1 a2 a3).symm
        · exact M.adj_l4 i a1 a2 a3'
        · exact h2
        · exact h1.symm
      · let seq : Fin 6 → VTreeIdx := ![
          .l4 i a1 a2 a3, .l3 i a1 a2, .l4 i a1 a2 a3', .l4 j b1 b2 b3', .l3 j b1 b2, .l4 j b1 b2 b3]
        have hinj : Function.Injective seq := by
          intro x y hxy; fin_cases x <;> fin_cases y <;>
            simp [seq, hij, Ne.symm hij, h3, Ne.symm h3, hb3, Ne.symm hb3] at hxy ⊢
        refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) (fun x => M.T (seq x)) (hTinj.comp hinj) ?_)
        intro x; fin_cases x
        · exact (M.adj_l4 i a1 a2 a3).symm
        · exact M.adj_l4 i a1 a2 a3'
        · exact h2
        · exact (M.adj_l4 j b1 b2 b3').symm
        · exact M.adj_l4 j b1 b2 b3
        · exact h1.symm
    · let seq : Fin 8 → VTreeIdx := ![
        .l4 i a1 a2 a3, .l3 i a1 a2, .l4 i a1 a2 a3',
        .l4 j b1 b2' b3', .l3 j b1 b2', .l2 j b1, .l3 j b1 b2, .l4 j b1 b2 b3]
      have hinj : Function.Injective seq := by
        intro x y hxy; fin_cases x <;> fin_cases y <;>
          simp [seq, hij, Ne.symm hij, h3, Ne.symm h3, hb2, Ne.symm hb2] at hxy ⊢
      refine hgirth 8 (by omega) (by omega) (polygon_copy G (by omega) (fun x => M.T (seq x)) (hTinj.comp hinj) ?_)
      intro x; fin_cases x
      · exact (M.adj_l4 i a1 a2 a3).symm
      · exact M.adj_l4 i a1 a2 a3'
      · exact h2
      · exact (M.adj_l4 j b1 b2' b3').symm
      · exact (M.adj_l3 j b1 b2').symm
      · exact M.adj_l3 j b1 b2
      · exact M.adj_l4 j b1 b2 b3
      · exact h1.symm

-- S₃ lemmas: two distinct w₁, w₂ ∈ S with deg_{L₄} = 3 cannot coexist under girth ≥ 9 and ¬ C₁₆!
private lemma no_S3_dist4 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : VertexMooreTree G)
    {w1 w2 : V} (hw12 : w1 ≠ w2) (hw1 : ∀ t, w1 ≠ M.T t) (hw2 : ∀ t, w2 ≠ M.T t)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ai aj bj bk : VLeaf) (haj1 : aj.1 = bj.1) (haj2 : aj.2.1 ≠ bj.2.1)
    (h1i : G.Adj w1 (M.T (vl4 i ai))) (h1j : G.Adj w1 (M.T (vl4 j aj)))
    (h2j : G.Adj w2 (M.T (vl4 j bj))) (h2k : G.Adj w2 (M.T (vl4 k bk))) : False := by
  rcases ai with ⟨a1, a2, a3⟩; rcases aj with ⟨b1, b2, b3⟩
  rcases bj with ⟨b1', b2', b3'⟩; rcases bk with ⟨c1, c2, c3⟩
  dsimp only at haj1 haj2; subst haj1
  have hTinj := vtree_injective hgirth M
  let seq : Fin 16 → V := ![
    M.T .root,
    M.T (.l1 i), M.T (.l2 i a1), M.T (.l3 i a1 a2), M.T (.l4 i a1 a2 a3),
    w1,
    M.T (.l4 j b1 b2 b3), M.T (.l3 j b1 b2), M.T (.l2 j b1), M.T (.l3 j b1 b2'), M.T (.l4 j b1 b2' b3'),
    w2,
    M.T (.l4 k c1 c2 c3), M.T (.l3 k c1 c2), M.T (.l2 k c1), M.T (.l1 k)
  ]
  have hinj : Function.Injective seq := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [seq] at hxy ⊢ <;>
      first
      | exact absurd hxy hw12 | exact absurd hxy hw12.symm
      | exact absurd hxy (hw1 _) | exact absurd hxy.symm (hw1 _)
      | exact absurd hxy (hw2 _) | exact absurd hxy.symm (hw2 _)
      | exact absurd (hTinj hxy) (by simp [hij, Ne.symm hij, hjk, Ne.symm hjk, hik, Ne.symm hik, haj2, Ne.symm haj2])
  refine hno16 (polygon_copy G (by omega) seq hinj ?_)
  intro x; fin_cases x
  · exact M.adj_l1 i
  · exact M.adj_l2 i a1
  · exact M.adj_l3 i a1 a2
  · exact M.adj_l4 i a1 a2 a3
  · exact h1i.symm
  · exact h1j
  · exact (M.adj_l4 j b1 b2 b3).symm
  · exact (M.adj_l3 j b1 b2).symm
  · exact M.adj_l3 j b1 b2'
  · exact M.adj_l4 j b1 b2' b3'
  · exact h2j.symm
  · exact h2k
  · exact (M.adj_l4 k c1 c2 c3).symm
  · exact (M.adj_l3 k c1 c2).symm
  · exact (M.adj_l2 k c1).symm
  · exact (M.adj_l1 k).symm

private lemma no_S3_6_6 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : VertexMooreTree G)
    {w1 w2 : V} (hw12 : w1 ≠ w2) (hw1 : ∀ t, w1 ≠ M.T t) (hw2 : ∀ t, w2 ≠ M.T t)
    {i j : Fin 3} (hij : i ≠ j)
    (ai bi aj bj : VLeaf) (hi : ai.1 ≠ bi.1) (hj : aj.1 ≠ bj.1)
    (h1i : G.Adj w1 (M.T (vl4 i ai))) (h1j : G.Adj w1 (M.T (vl4 j aj)))
    (h2i : G.Adj w2 (M.T (vl4 i bi))) (h2j : G.Adj w2 (M.T (vl4 j bj))) : False := by
  rcases ai with ⟨a1, a2, a3⟩; rcases bi with ⟨b1, b2, b3⟩
  rcases aj with ⟨c1, c2, c3⟩; rcases bj with ⟨d1, d2, d3⟩
  dsimp only at hi hj
  have hTinj := vtree_injective hgirth M
  let seq : Fin 16 → V := ![
    w1,
    M.T (.l4 j c1 c2 c3), M.T (.l3 j c1 c2), M.T (.l2 j c1), M.T (.l1 j),
    M.T (.l2 j d1), M.T (.l3 j d1 d2), M.T (.l4 j d1 d2 d3),
    w2,
    M.T (.l4 i b1 b2 b3), M.T (.l3 i b1 b2), M.T (.l2 i b1), M.T (.l1 i),
    M.T (.l2 i a1), M.T (.l3 i a1 a2), M.T (.l4 i a1 a2 a3)
  ]
  have hinj : Function.Injective seq := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [seq] at hxy ⊢ <;>
      first
      | exact absurd hxy hw12 | exact absurd hxy hw12.symm
      | exact absurd hxy (hw1 _) | exact absurd hxy.symm (hw1 _)
      | exact absurd hxy (hw2 _) | exact absurd hxy.symm (hw2 _)
      | exact absurd (hTinj hxy) (by simp [hij, Ne.symm hij, hi, Ne.symm hi, hj, Ne.symm hj])
  refine hno16 (polygon_copy G (by omega) seq hinj ?_)
  intro x; fin_cases x
  · exact h1j
  · exact (M.adj_l4 j c1 c2 c3).symm
  · exact (M.adj_l3 j c1 c2).symm
  · exact (M.adj_l2 j c1).symm
  · exact M.adj_l2 j d1
  · exact M.adj_l3 j d1 d2
  · exact M.adj_l4 j d1 d2 d3
  · exact h2j.symm
  · exact h2i
  · exact (M.adj_l4 i b1 b2 b3).symm
  · exact (M.adj_l3 i b1 b2).symm
  · exact (M.adj_l2 i b1).symm
  · exact M.adj_l2 i a1
  · exact M.adj_l3 i a1 a2
  · exact M.adj_l4 i a1 a2 a3
  · exact h1i.symm

private lemma no_S3_le2_le2 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    {w1 w2 : V} (hw12 : w1 ≠ w2) (hw1 : ∀ t, w1 ≠ M.T t) (hw2 : ∀ t, w2 ≠ M.T t)
    {i j : Fin 3} (hij : i ≠ j)
    (ai bi aj bj : VLeaf) (hi1 : ai.1 = bi.1) (hi2 : ai.2.1 = bi.2.1)
    (hj1 : aj.1 = bj.1) (hj2 : aj.2.1 = bj.2.1)
    (h1i : G.Adj w1 (M.T (vl4 i ai))) (h1j : G.Adj w1 (M.T (vl4 j aj)))
    (h2i : G.Adj w2 (M.T (vl4 i bi))) (h2j : G.Adj w2 (M.T (vl4 j bj))) : False := by
  rcases ai with ⟨a1, a2, a3⟩; rcases bi with ⟨b1, b2, b3⟩
  rcases aj with ⟨c1, c2, c3⟩; rcases bj with ⟨d1, d2, d3⟩
  dsimp only at hi1 hi2 hj1 hj2; subst hi1 hi2 hj1 hj2
  have hTinj := vtree_injective hgirth M
  by_cases hi3 : a3 = b3
  · subst hi3
    by_cases hj3 : c3 = d3
    · subst hj3
      let seq : Fin 4 → V := ![w1, M.T (.l4 j c1 c2 c3), w2, M.T (.l4 i a1 a2 a3)]
      have hinj : Function.Injective seq := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [seq] at hxy ⊢ <;>
          first | exact absurd hxy hw12 | exact absurd hxy hw12.symm
                | exact absurd hxy (hw1 _) | exact absurd hxy.symm (hw1 _)
                | exact absurd hxy (hw2 _) | exact absurd hxy.symm (hw2 _)
                | exact absurd (hTinj hxy) (by simp [hij, Ne.symm hij])
      refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro x; fin_cases x
      · exact h1j
      · exact h2j.symm
      · exact h2i
      · exact h1i.symm
    · let seq : Fin 6 → V := ![w1, M.T (.l4 j c1 c2 c3), M.T (.l3 j c1 c2), M.T (.l4 j c1 c2 d3), w2, M.T (.l4 i a1 a2 a3)]
      have hinj : Function.Injective seq := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [seq] at hxy ⊢ <;>
          first | exact absurd hxy hw12 | exact absurd hxy hw12.symm
                | exact absurd hxy (hw1 _) | exact absurd hxy.symm (hw1 _)
                | exact absurd hxy (hw2 _) | exact absurd hxy.symm (hw2 _)
                | exact absurd (hTinj hxy) (by simp [hij, Ne.symm hij, hj3, Ne.symm hj3])
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro x; fin_cases x
      · exact h1j
      · exact (M.adj_l4 j c1 c2 c3).symm
      · exact M.adj_l4 j c1 c2 d3
      · exact h2j.symm
      · exact h2i
      · exact h1i.symm
  · by_cases hj3 : c3 = d3
    · subst hj3
      let seq : Fin 6 → V := ![w1, M.T (.l4 j c1 c2 c3), w2, M.T (.l4 i a1 a2 b3), M.T (.l3 i a1 a2), M.T (.l4 i a1 a2 a3)]
      have hinj : Function.Injective seq := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [seq] at hxy ⊢ <;>
          first | exact absurd hxy hw12 | exact absurd hxy hw12.symm
                | exact absurd hxy (hw1 _) | exact absurd hxy.symm (hw1 _)
                | exact absurd hxy (hw2 _) | exact absurd hxy.symm (hw2 _)
                | exact absurd (hTinj hxy) (by simp [hij, Ne.symm hij, hi3, Ne.symm hi3])
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro x; fin_cases x
      · exact h1j
      · exact h2j.symm
      · exact h2i
      · exact (M.adj_l4 i a1 a2 b3).symm
      · exact M.adj_l4 i a1 a2 a3
      · exact h1i.symm
    · let seq : Fin 8 → V := ![
        w1, M.T (.l4 j c1 c2 c3), M.T (.l3 j c1 c2), M.T (.l4 j c1 c2 d3),
        w2, M.T (.l4 i a1 a2 b3), M.T (.l3 i a1 a2), M.T (.l4 i a1 a2 a3)]
      have hinj : Function.Injective seq := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [seq] at hxy ⊢ <;>
          first | exact absurd hxy hw12 | exact absurd hxy hw12.symm
                | exact absurd hxy (hw1 _) | exact absurd hxy.symm (hw1 _)
                | exact absurd hxy (hw2 _) | exact absurd hxy.symm (hw2 _)
                | exact absurd (hTinj hxy) (by simp [hij, Ne.symm hij, hi3, Ne.symm hi3, hj3, Ne.symm hj3])
      refine hgirth 8 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro x; fin_cases x
      · exact h1j
      · exact (M.adj_l4 j c1 c2 c3).symm
      · exact M.adj_l4 j c1 c2 d3
      · exact h2j.symm
      · exact h2i
      · exact (M.adj_l4 i a1 a2 b3).symm
      · exact M.adj_l4 i a1 a2 a3
      · exact h1i.symm

/- ### Master bound: girth ≥ 9 ∧ ¬ C₁₆ ⇒ 62 ≤ n -/

private lemma sum_inter_card_comm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ v ∈ A, ((G.neighborFinset v) ∩ B).card = ∑ w ∈ B, ((G.neighborFinset w) ∩ A).card := by
  have h1 : ∑ v ∈ A, ((G.neighborFinset v) ∩ B).card = ∑ v ∈ A, ∑ w ∈ B, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]; congr 1; ext w; simp [mem_neighborFinset, and_comm]
  have h2 : ∑ w ∈ B, ((G.neighborFinset w) ∩ A).card = ∑ w ∈ B, ∑ v ∈ A, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.card_filter]; congr 1; ext v; simp [mem_neighborFinset, adj_comm, and_comm]
  rw [h1, h2, Finset.sum_comm]

private lemma M_pair_card_le_8 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    {i j : Fin 3} (hij : i ≠ j) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 8 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  have hTinj := vtree_injective hgirth M
  have hinj : Set.InjOn Prod.fst (E : Set (VLeaf × VLeaf)) := by
    intro p hp q hq h1
    rw [Finset.mem_coe] at hp hq
    have hne : ∀ x y, M.T (vl4 i p.1) ≠ M.T (.l1 j) ∧ M.T (vl4 i p.1) ≠ M.T (.l2 j x) ∧ M.T (vl4 i p.1) ≠ M.T (.l3 j x y) :=
      fun x y => ⟨fun h => (by cases hTinj h), fun h => (by cases hTinj h), fun h => (by cases hTinj h)⟩
    have h2 := at_most_one_nb_in_subtree hgirth M j _ hne p.2 q.2
      (Finset.mem_filter.mp hp).2 (h1 ▸ (Finset.mem_filter.mp hq).2)
    exact Prod.ext h1 h2
  calc E.card = (E.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset VLeaf).card := Finset.card_le_univ _
    _ = 8 := by rw [Finset.card_univ]; simp [VLeaf, Fintype.card_prod]

private lemma M_pair_card_le_4_of_half_snd {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    {i j : Fin 3} (hij : i ≠ j) (h : Bool)
    (hh : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.2.1 = h) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 4 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  have hTinj := vtree_injective hgirth M
  have hinj : Set.InjOn (fun p : VLeaf × VLeaf => (p.2.2.1, p.2.2.2)) (E : Set (VLeaf × VLeaf)) := by
    intro p hp q hq h2
    rw [Finset.mem_coe] at hp hq
    have hpA := (Finset.mem_filter.mp hp).2; have hqA := (Finset.mem_filter.mp hq).2
    have hp2 : p.2 = q.2 := by
      rcases p with ⟨p1, ⟨x1,x2,x3⟩⟩; rcases q with ⟨q1, ⟨y1,y2,y3⟩⟩
      have hx := hh _ hpA; have hy := hh _ hqA; dsimp only at hx hy h2 ⊢
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rw [hx, hy]
    have hne : ∀ x y, M.T (vl4 j p.2) ≠ M.T (.l1 i) ∧ M.T (vl4 j p.2) ≠ M.T (.l2 i x) ∧ M.T (vl4 j p.2) ≠ M.T (.l3 i x y) :=
      fun x y => ⟨fun h => (by cases hTinj h), fun h => (by cases hTinj h), fun h => (by cases hTinj h)⟩
    have hp1 := at_most_one_nb_in_subtree hgirth M i _ hne p.1 q.1 hpA.symm (hp2 ▸ hqA.symm)
    exact Prod.ext hp1 hp2
  calc E.card = (E.image (fun p => (p.2.2.1, p.2.2.2))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_le_univ _
    _ = 4 := by rw [Finset.card_univ]; simp [Fintype.card_prod]

private lemma M_pair_card_le_4_of_half_fst {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    {i j : Fin 3} (hij : i ≠ j) (h : Bool)
    (hh : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.1.1 = h) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 4 := by
  let E1 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  let E2 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 j p.1)) (M.T (vl4 i p.2)))
  have hcard : E1.card = E2.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp; simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro q hq; refine ⟨q.swap, ?_, by simp⟩
      simp only [E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm
  rw [hcard]
  exact M_pair_card_le_4_of_half_snd hgirth M hij.symm h (fun p hp => hh p.swap hp.symm)

private lemma M_pair_card_le_2_of_half_half {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G)
    {i j : Fin 3} (hij : i ≠ j) (hi hj : Bool)
    (h1 : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.1.1 = hi)
    (h2 : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.2.1 = hj) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 2 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  have hinj : Set.InjOn (fun p : VLeaf × VLeaf => p.1.2.1) (E : Set (VLeaf × VLeaf)) := by
    intro p hp q hq ha2
    rw [Finset.mem_coe] at hp hq
    have hpA := (Finset.mem_filter.mp hp).2; have hqA := (Finset.mem_filter.mp hq).2
    obtain ⟨ha, hb⟩ := M_half_half_a2_ne hgirth M hij p.1 q.1 p.2 q.2
      ((h1 p hpA).trans (h1 q hqA).symm) ha2 ((h2 p hpA).trans (h2 q hqA).symm) hpA hqA
    exact Prod.ext ha hb
  calc E.card = (E.image (fun p => p.1.2.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := by rw [Finset.card_univ]; exact Fintype.card_bool

private lemma vL4_half_edges_eq_48 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (M : VertexMooreTree G) :
    let B4 : Finset V := Finset.univ.image M.T
    let S : Finset V := Finset.univ \ B4
    let L4 : Finset V := (Finset.univ : Finset (Fin 3 × VLeaf)).image (fun p => M.T (vl4 p.1 p.2))
    let E01 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 0 p.1)) (M.T (vl4 1 p.2)))
    let E12 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 1 p.1)) (M.T (vl4 2 p.2)))
    let E20 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 2 p.1)) (M.T (vl4 0 p.2)))
    (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) + 2 * (E01.card + E12.card + E20.card) = 48 := by
  intro B4 S L4 E01 E12 E20
  have hTinj := vtree_injective hgirth M
  have hL4_inj : Function.Injective (fun p : Fin 3 × VLeaf => M.T (vl4 p.1 p.2)) := by
    intro ⟨c1, a1⟩ ⟨c2, a2⟩ h
    have ht := hTinj h
    rcases a1 with ⟨x1,x2,x3⟩; rcases a2 with ⟨y1,y2,y3⟩
    simp [vl4] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hsum_L4 : (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) =
      ∑ p : Fin 3 × VLeaf, ((G.neighborFinset (M.T (vl4 p.1 p.2))) ∩ S).card := by
    dsimp only [L4]; rw [Finset.sum_image (fun x _ y _ h => hL4_inj h)]
  -- Express 2*(|E01|+|E12|+|E20|) as ∑_{p : Fin 3 × VLeaf} #{q : Fin 3 × VLeaf | q.1 ≠ p.1 ∧ Adj (vl4 p) (vl4 q)}
  have h2E : 2 * (E01.card + E12.card + E20.card) =
      ∑ p : Fin 3 × VLeaf, (Finset.univ.filter (fun q : Fin 3 × VLeaf => q.1 ≠ p.1 ∧ G.Adj (M.T (vl4 p.1 p.2)) (M.T (vl4 q.1 q.2)))).card := by
    have hE_sum : ∀ (i j : Fin 3),
        (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card =
        ∑ a : VLeaf, (Finset.univ.filter (fun b : VLeaf => G.Adj (M.T (vl4 i a)) (M.T (vl4 j b)))).card := by
      intro i j; rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
    have hE_comm : ∀ (i j : Fin 3),
        (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card =
        (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 j p.1)) (M.T (vl4 i p.2)))).card := by
      intro i j; refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
      · intro q hq; refine ⟨q.swap, ?_, by simp⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm
    have hRHS : ∑ p : Fin 3 × VLeaf, (Finset.univ.filter (fun q : Fin 3 × VLeaf => q.1 ≠ p.1 ∧ G.Adj (M.T (vl4 p.1 p.2)) (M.T (vl4 q.1 q.2)))).card =
        ∑ i : Fin 3, ∑ j ∈ (Finset.univ.erase i : Finset (Fin 3)),
          (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      trans ∑ a : VLeaf, ∑ j ∈ (Finset.univ.erase i : Finset (Fin 3)),
          (Finset.univ.filter (fun b : VLeaf => G.Adj (M.T (vl4 i a)) (M.T (vl4 j b)))).card
      · refine Finset.sum_congr rfl fun a _ => ?_
        have hfeq : Finset.univ.filter (fun j : Fin 3 => j ≠ i) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase]
        rw [Finset.card_filter, Fintype.sum_prod_type, ← hfeq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_pos hji, Finset.card_filter]; refine Finset.sum_congr rfl fun b _ => by simp [hji]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (hE_sum i j).symm
    rw [hRHS, Fin.sum_univ_three]
    have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    rw [he0, he1, he2]
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    have c10 := hE_comm 1 0; have c21 := hE_comm 2 1; have c02 := hE_comm 0 2
    dsimp only [E01, E12, E20]
    omega
  rw [hsum_L4, h2E, ← Finset.sum_add_distrib]
  have hterm : ∀ p : Fin 3 × VLeaf,
      ((G.neighborFinset (M.T (vl4 p.1 p.2))) ∩ S).card +
      (Finset.univ.filter (fun q : Fin 3 × VLeaf => q.1 ≠ p.1 ∧ G.Adj (M.T (vl4 p.1 p.2)) (M.T (vl4 q.1 q.2)))).card = 2 := by
    intro ⟨c, a⟩; rcases a with ⟨a1, a2, a3⟩
    let v := M.T (.l4 c a1 a2 a3)
    let par := M.T (.l3 c a1 a2)
    let Nopp := (Finset.univ.filter (fun q : Fin 3 × VLeaf => q.1 ≠ c ∧ G.Adj v (M.T (vl4 q.1 q.2)))).image (fun q => M.T (vl4 q.1 q.2))
    have hNopp_card : Nopp.card = (Finset.univ.filter (fun q : Fin 3 × VLeaf => q.1 ≠ c ∧ G.Adj v (M.T (vl4 q.1 q.2)))).card :=
      Finset.card_image_of_injective _ hL4_inj
    have hpart : G.neighborFinset v = ((G.neighborFinset v) ∩ S) ∪ Nopp ∪ {par} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, mem_neighborFinset, Nopp,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hvz
        by_cases hzB : z ∈ B4
        · rw [Finset.mem_image] at hzB; obtain ⟨t, _, rfl⟩ := hzB
          rcases vleaf_adj_in_tree hgirth M c a1 a2 a3 t hvz with rfl | ⟨c', hc', b, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨(c', b), ⟨hc', hvz⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨hvz, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzB⟩⟩)
      · rintro ((⟨hvz, _⟩ | ⟨q, ⟨_, hvq⟩, rfl⟩) | rfl)
        · exact hvz
        · exact hvq
        · exact (M.adj_l4 c a1 a2 a3).symm
    have hdisj1 : Disjoint ((G.neighborFinset v) ∩ S) Nopp := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hzS := (Finset.mem_inter.mp hz1).2
      rw [Finset.mem_image] at hz2; obtain ⟨q, _, rfl⟩ := hz2
      exact (Finset.mem_sdiff.mp hzS).2 (Finset.mem_image_of_mem M.T (Finset.mem_univ _))
    have hdisj2 : Disjoint (((G.neighborFinset v) ∩ S) ∪ Nopp) {par} := by
      rw [Finset.disjoint_singleton_right]; intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_image_of_mem M.T (Finset.mem_univ _))
      · rw [Finset.mem_image] at h2; obtain ⟨q, _, hq⟩ := h2
        exact absurd (hTinj hq) (by simp [vl4])
    have h3 := hdeg v
    rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, hNopp_card] at h3
    change ((G.neighborFinset v) ∩ S).card +
      (Finset.univ.filter (fun q : Fin 3 × VLeaf => q.1 ≠ c ∧ G.Adj v (M.T (vl4 q.1 q.2)))).card = 2
    omega
  rw [Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h24 : Fintype.card (Fin 3 × VLeaf) = 24 := by simp [VLeaf, Fintype.card_prod]
  omega

private lemma sum_deg_le_two_card_add_S3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (L4 S : Finset V) :
    ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card ≤
      2 * S.card + (S.filter (fun w => 3 ≤ ((G.neighborFinset w) ∩ L4).card)).card := by
  let S3 := S.filter (fun w => 3 ≤ ((G.neighborFinset w) ∩ L4).card)
  have hsplit : ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card =
      (∑ w ∈ S3, ((G.neighborFinset w) ∩ L4).card) + (∑ w ∈ S \ S3, ((G.neighborFinset w) ∩ L4).card) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have hle3 : ∑ w ∈ S3, ((G.neighborFinset w) ∩ L4).card ≤ 3 * S3.card := by
    calc ∑ w ∈ S3, ((G.neighborFinset w) ∩ L4).card
        ≤ ∑ w ∈ S3, (G.neighborFinset w).card := Finset.sum_le_sum fun w _ => Finset.card_le_card Finset.inter_subset_left
      _ = ∑ w ∈ S3, 3 := Finset.sum_congr rfl fun w _ => by rw [card_neighborFinset_eq_degree, hdeg w]
      _ = 3 * S3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle2 : ∑ w ∈ S \ S3, ((G.neighborFinset w) ∩ L4).card ≤ 2 * (S \ S3).card := by
    calc ∑ w ∈ S \ S3, ((G.neighborFinset w) ∩ L4).card
        ≤ ∑ w ∈ S \ S3, 2 := Finset.sum_le_sum fun w hw => by
          have hnot : ¬ (3 ≤ ((G.neighborFinset w) ∩ L4).card) := fun h =>
            (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h⟩)
          omega
      _ = 2 * (S \ S3).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : S3.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsd : (S \ S3).card = S.card - S3.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  change ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card ≤ 2 * S.card + S3.card
  omega

private theorem card_ge_62_of_girth9_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (r0 : V) : 62 ≤ Fintype.card V := by
  let M := buildVertexMooreTree G hdeg r0
  have hTinj := vtree_injective hgirth M
  let B4 : Finset V := Finset.univ.image M.T
  have hB4_card : B4.card = 46 := by rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, card_VTreeIdx]
  let S : Finset V := Finset.univ \ B4
  have hS_card : S.card = Fintype.card V - 46 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hB4_card]
  let L4 : Finset V := (Finset.univ : Finset (Fin 3 × VLeaf)).image (fun p => M.T (vl4 p.1 p.2))
  let E01 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 0 p.1)) (M.T (vl4 1 p.2)))
  let E12 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 1 p.1)) (M.T (vl4 2 p.2)))
  let E20 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 2 p.1)) (M.T (vl4 0 p.2)))
  have he48 := vL4_half_edges_eq_48 G hdeg hgirth M
  -- Step 1: |E01| + |E12| + |E20| ≤ 8
  have hM_le8 : E01.card + E12.card + E20.card ≤ 8 := by
    have h01_8 := M_pair_card_le_8 hgirth M (by decide : (0 : Fin 3) ≠ 1)
    have h12_8 := M_pair_card_le_8 hgirth M (by decide : (1 : Fin 3) ≠ 2)
    have h20_8 := M_pair_card_le_8 hgirth M (by decide : (2 : Fin 3) ≠ 0)
    by_cases ne01 : E01.Nonempty <;> by_cases ne12 : E12.Nonempty <;> by_cases ne20 : E20.Nonempty
    · -- All 3 nonempty: each sits in a single half-half ⇒ each ≤ 2 ⇒ sum ≤ 6 ≤ 8!
      obtain ⟨p01, hp01⟩ := ne01; obtain ⟨p12, hp12⟩ := ne12; obtain ⟨p20, hp20⟩ := ne20
      have a01 := (Finset.mem_filter.mp hp01).2
      have a12 := (Finset.mem_filter.mp hp12).2
      have a20 := (Finset.mem_filter.mp hp20).2
      have h01_le2 : E01.card ≤ 2 := M_pair_card_le_2_of_half_half hgirth M (i := 0) (j := 1) (by decide) p20.2.1 p12.1.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) p20.1 p20.2 p.1 p.2 (Ne.symm h) a20 hp)
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) p.1 p.2 p12.1 p12.2 h hp a12)
      have h12_le2 : E12.card ≤ 2 := M_pair_card_le_2_of_half_half hgirth M (i := 1) (j := 2) (by decide) p01.2.1 p20.1.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) p01.1 p01.2 p.1 p.2 (Ne.symm h) a01 hp)
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) p.1 p.2 p20.1 p20.2 h hp a20)
      have h20_le2 : E20.card ≤ 2 := M_pair_card_le_2_of_half_half hgirth M (i := 2) (j := 0) (by decide) p12.2.1 p01.1.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) p12.1 p12.2 p.1 p.2 (Ne.symm h) a12 hp)
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) p.1 p.2 p01.1 p01.2 h hp a01)
      omega
    · -- E01, E12 nonempty, E20 empty: both restricted to 1 half of U₁ ⇒ each ≤ 4 ⇒ sum ≤ 8!
      rw [Finset.not_nonempty_iff_eq_empty] at ne20
      obtain ⟨p01, hp01⟩ := ne01; obtain ⟨p12, hp12⟩ := ne12
      have a01 := (Finset.mem_filter.mp hp01).2; have a12 := (Finset.mem_filter.mp hp12).2
      have h01_4 : E01.card ≤ 4 := M_pair_card_le_4_of_half_snd hgirth M (i := 0) (j := 1) (by decide) p12.1.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) p.1 p.2 p12.1 p12.2 h hp a12)
      have h12_4 : E12.card ≤ 4 := M_pair_card_le_4_of_half_fst hgirth M (i := 1) (j := 2) (by decide) p01.2.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) p01.1 p01.2 p.1 p.2 (Ne.symm h) a01 hp)
      rw [ne20, Finset.card_empty]; omega
    · -- E01, E20 nonempty, E12 empty: both restricted to 1 half of U₀ ⇒ sum ≤ 8!
      rw [Finset.not_nonempty_iff_eq_empty] at ne12
      obtain ⟨p01, hp01⟩ := ne01; obtain ⟨p20, hp20⟩ := ne20
      have a01 := (Finset.mem_filter.mp hp01).2; have a20 := (Finset.mem_filter.mp hp20).2
      have h01_4 : E01.card ≤ 4 := M_pair_card_le_4_of_half_fst hgirth M (i := 0) (j := 1) (by decide) p20.2.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) p20.1 p20.2 p.1 p.2 (Ne.symm h) a20 hp)
      have h20_4 : E20.card ≤ 4 := M_pair_card_le_4_of_half_snd hgirth M (i := 2) (j := 0) (by decide) p01.1.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) p.1 p.2 p01.1 p01.2 h hp a01)
      rw [ne12, Finset.card_empty]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at ne12 ne20; simp [ne12, ne20]; exact h01_8
    · -- E12, E20 nonempty, E01 empty: both restricted to 1 half of U₂ ⇒ sum ≤ 8!
      rw [Finset.not_nonempty_iff_eq_empty] at ne01
      obtain ⟨p12, hp12⟩ := ne12; obtain ⟨p20, hp20⟩ := ne20
      have a12 := (Finset.mem_filter.mp hp12).2; have a20 := (Finset.mem_filter.mp hp20).2
      have h12_4 : E12.card ≤ 4 := M_pair_card_le_4_of_half_snd hgirth M (i := 1) (j := 2) (by decide) p20.1.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) p.1 p.2 p20.1 p20.2 h hp a20)
      have h20_4 : E20.card ≤ 4 := M_pair_card_le_4_of_half_fst hgirth M (i := 2) (j := 0) (by decide) p12.2.1
        (fun p hp => by by_contra h; exact no_M_opp_half hgirth hno16 M (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) p12.1 p12.2 p.1 p.2 (Ne.symm h) a12 hp)
      rw [ne01, Finset.card_empty]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at ne01 ne20; simp [ne01, ne20]; exact h12_8
    · rw [Finset.not_nonempty_iff_eq_empty] at ne01 ne12; simp [ne01, ne12]; exact h20_8
    · rw [Finset.not_nonempty_iff_eq_empty] at ne01 ne12 ne20; simp [ne01, ne12, ne20]
  -- Step 2: |S₃| ≤ 1 (at most 1 vertex w ∈ S has ((neighborFinset w) ∩ L4).card ≥ 3)
  let S3 := S.filter (fun w => 3 ≤ ((G.neighborFinset w) ∩ L4).card)
  have hS3_le1 : S3.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    by_contra hw12
    have hw1S := (Finset.mem_filter.mp hw1).1; have hw1d := (Finset.mem_filter.mp hw1).2
    have hw2S := (Finset.mem_filter.mp hw2).1; have hw2d := (Finset.mem_filter.mp hw2).2
    have hw1T : ∀ t, w1 ≠ M.T t := fun t ht => (Finset.mem_sdiff.mp hw1S).2 (ht ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ t))
    have hw2T : ∀ t, w2 ≠ M.T t := fun t ht => (Finset.mem_sdiff.mp hw2S).2 (ht ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ t))
    -- Every w ∈ S with deg_{L4} ≥ 3 has a neighbor in EVERY subtree U_c (c : Fin 3)!
    have hhas_all : ∀ w ∈ S, 3 ≤ ((G.neighborFinset w) ∩ L4).card →
        ∀ c : Fin 3, ∃ a : VLeaf, G.Adj w (M.T (vl4 c a)) := by
      intro w hwS hwd c
      have hwT : ∀ t, w ≠ M.T t := fun t ht => (Finset.mem_sdiff.mp hwS).2 (ht ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ t))
      let Nw := (Finset.univ : Finset (Fin 3 × VLeaf)).filter (fun p => G.Adj w (M.T (vl4 p.1 p.2)))
      have hNw3 : 3 ≤ Nw.card := by
        have hsub : (G.neighborFinset w) ∩ L4 ⊆ Nw.image (fun p => M.T (vl4 p.1 p.2)) := by
          intro z hz; rcases Finset.mem_inter.mp hz with ⟨hzw, hzL⟩
          rw [Finset.mem_image] at hzL; obtain ⟨p, _, rfl⟩ := hzL
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset G w _).mp hzw⟩)
        exact le_trans hwd (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      have hinj_c : Set.InjOn Prod.fst (Nw : Set (Fin 3 × VLeaf)) := by
        intro p hp q hq hc
        rw [Finset.mem_coe] at hp hq
        have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hq).2
        have hp2 := at_most_one_nb_in_subtree hgirth M p.1 w (fun _ _ => ⟨hwT _, hwT _, hwT _⟩) p.2 q.2 h1 (hc ▸ h2)
        exact Prod.ext hc hp2
      have himg_eq : Nw.image Prod.fst = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn hinj_c, Fintype.card_fin]
        have : (Nw.image Prod.fst).card ≤ 3 := by
          calc (Nw.image Prod.fst).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
            _ = 3 := Fintype.card_fin 3
        rw [Finset.card_image_of_injOn hinj_c] at this; omega
      have hc_mem : c ∈ Nw.image Prod.fst := by rw [himg_eq]; exact Finset.mem_univ c
      rw [Finset.mem_image] at hc_mem
      obtain ⟨⟨c', a⟩, hp, rfl⟩ := hc_mem
      exact ⟨a, (Finset.mem_filter.mp hp).2⟩
    obtain ⟨a0, ha0⟩ := hhas_all w1 hw1S hw1d 0
    obtain ⟨a1, ha1⟩ := hhas_all w1 hw1S hw1d 1
    obtain ⟨a2, ha2⟩ := hhas_all w1 hw1S hw1d 2
    obtain ⟨b0, hb0⟩ := hhas_all w2 hw2S hw2d 0
    obtain ⟨b1, hb1⟩ := hhas_all w2 hw2S hw2d 1
    obtain ⟨b2, hb2⟩ := hhas_all w2 hw2S hw2d 2
    -- Case split on whether (a_c.1 = b_c.1) for c = 0, 1, 2:
    by_cases h0 : a0.1 = b0.1
    · by_cases h02 : a0.2.1 = b0.2.1
      · by_cases h1 : a1.1 = b1.1
        · by_cases h12 : a1.2.1 = b1.2.1
          · exact no_S3_le2_le2 hgirth M hw12 hw1T hw2T (by decide : (0 : Fin 3) ≠ 1) a0 b0 a1 b1 h0 h02 h1 h12 ha0 ha1 hb0 hb1
          · exact no_S3_dist4 hgirth hno16 M hw12 hw1T hw2T (by decide) (by decide) (by decide) a0 a1 b1 b2 h1 h12 ha0 ha1 hb1 hb2
        · by_cases h2 : a2.1 = b2.1
          · by_cases h22 : a2.2.1 = b2.2.1
            · exact no_S3_le2_le2 hgirth M hw12 hw1T hw2T (by decide : (0 : Fin 3) ≠ 2) a0 b0 a2 b2 h0 h02 h2 h22 ha0 ha2 hb0 hb2
            · exact no_S3_dist4 hgirth hno16 M hw12 hw1T hw2T (by decide) (by decide) (by decide) a0 a2 b2 b1 h2 h22 ha0 ha2 hb2 hb1
          · exact no_S3_6_6 hgirth hno16 M hw12 hw1T hw2T (by decide : (1 : Fin 3) ≠ 2) a1 b1 a2 b2 h1 h2 ha1 ha2 hb1 hb2
      · exact no_S3_dist4 hgirth hno16 M hw12 hw1T hw2T (by decide) (by decide) (by decide) a1 a0 b0 b2 h0 h02 ha1 ha0 hb0 hb2
    · by_cases h1 : a1.1 = b1.1
      · by_cases h12 : a1.2.1 = b1.2.1
        · by_cases h2 : a2.1 = b2.1
          · by_cases h22 : a2.2.1 = b2.2.1
            · exact no_S3_le2_le2 hgirth M hw12 hw1T hw2T (by decide : (1 : Fin 3) ≠ 2) a1 b1 a2 b2 h1 h12 h2 h22 ha1 ha2 hb1 hb2
            · exact no_S3_dist4 hgirth hno16 M hw12 hw1T hw2T (by decide) (by decide) (by decide) a0 a2 b2 b1 h2 h22 ha0 ha2 hb2 hb1
          · exact no_S3_6_6 hgirth hno16 M hw12 hw1T hw2T (by decide : (0 : Fin 3) ≠ 2) a0 b0 a2 b2 h0 h2 ha0 ha2 hb0 hb2
        · exact no_S3_dist4 hgirth hno16 M hw12 hw1T hw2T (by decide) (by decide) (by decide) a0 a1 b1 b2 h1 h12 ha0 ha1 hb1 hb2
      · exact no_S3_6_6 hgirth hno16 M hw12 hw1T hw2T (by decide : (0 : Fin 3) ≠ 1) a0 b0 a1 b1 h0 h1 ha0 ha1 hb0 hb1
  -- Step 3: e(L4, S) ≤ 2 * |S| + |S3| ≤ 2 * |S| + 1, and e(L4, S) ≥ 32 ⇒ |S| ≥ 16 ⇒ 62 ≤ n!
  have he_le : (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) ≤ 2 * S.card + S3.card := by
    rw [sum_inter_card_comm G L4 S]
    exact sum_deg_le_two_card_add_S3 G hdeg L4 S
  have hB4_le : 46 ≤ Fintype.card V := by
    rw [← hB4_card]; exact Finset.card_le_univ _
  have he48' : (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) + 2 * (E01.card + E12.card + E20.card) = 48 := by
    convert he48
  omega

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    62 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    62 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hdist heven h46
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hcyc, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hcyc, by simpa using hlen⟩
  have hnc3 : ¬ cycleGraph 3 ⊑ G := no_c3_of_hyp G hc3
  have hnc4 : ¬ cycleGraph 4 ⊑ G := no_c4_of_hyp G hc4
  have hg9 : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G := fun L h3 h8 => by
    have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h62 : 62 ≤ n := by
    simpa using card_ge_62_of_girth9_no_c16 G hdeg hg9 h16 ⟨0, by omega⟩
  by_cases hc10 : cycleGraph 10 ⊑ G
  · exact h1 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hdist heven h62
  · exact h2 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hdist heven h62

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
