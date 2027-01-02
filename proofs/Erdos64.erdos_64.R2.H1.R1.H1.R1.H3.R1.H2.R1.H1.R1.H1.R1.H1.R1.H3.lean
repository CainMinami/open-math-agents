import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Complete proof (`OMA.solution`) of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3`
(connected cubic, girth 10, `¬ C₈`, `Even n`, `62 ≤ n ≤ 75`).

Every connected cubic graph of girth ≥ 10 on `n ≤ 74` vertices contains a `C₁₆` (`k = 4`):
1. Around any edge `(u, v)`, the depth-4 binary Moore tree `B₄(e)` has 62 distinct vertices,
   with two 16-leaf layers `L₄ᵘ, L₄ᵛ` that are independent sets.
2. Letting `M` be the set of direct edges between `L₄ᵘ` and `L₄ᵛ`, and `S = V \ B₄(e)`
   (`|S| = n - 62 ≤ 12`), counting half-edges leaving `L₄` gives
   `64 - 2|M| = e(L₄, S) ≤ 3|S| ≤ 36`, hence `|M| ≥ 14`.
3. Under `¬ C₁₆`, no two edges of `M` can have tree distances `(8, 6)` or `(6, 8)`
   (which directly form a `C₁₆`), and by girth ≥ 10 each `4 × 4` top-2-bit block contains
   at most 2 edges of `M`. Any non-diagonal active block pattern has `≤ 5` blocks (`|M| ≤ 10 < 14`),
   so `M` must be diagonal (`U₀ ↔ V₀, U₁ ↔ V₁` or swapped) and a matching (`|M| ≤ 16`).
4. Thus `e(L₄, S) ≥ 32 > 2|S|`, so some `w ∈ S` has all 3 neighbors in `L₄`, hence 2 neighbors
   in opposite halves of `L₄ᵘ` (or symmetrically `L₄ᵛ`). These 2 neighbors determine 3 pairwise
   disjoint pairs of leaves in `L₄ᵘ` whose simultaneous presence in `M` yields a `C₁₆`
   (via `(2, 2)`, `(0, 4)`, or `(4, 0)` tree distances). Since `|L₄ᵘ \ Mᵘ| ≤ 2`, at least one
   pair lies in `M`, forcing `C₁₆ ⊑ G`.
-/

namespace OMA.Proof_R1_H1_R1_H3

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

/- ### Explicit depth-4 binary Moore tree around an edge -/

private inductive TreeIdx : Type
  | root (s : Bool)
  | l1 (s b1 : Bool)
  | l2 (s b1 b2 : Bool)
  | l3 (s b1 b2 b3 : Bool)
  | l4 (s b1 b2 b3 b4 : Bool)
  deriving DecidableEq

private def allBools : List Bool := [false, true]

private def allTreeIdxList : List TreeIdx :=
  (allBools.map TreeIdx.root) ++
  (allBools.flatMap fun s => allBools.map fun b1 => TreeIdx.l1 s b1) ++
  (allBools.flatMap fun s => allBools.flatMap fun b1 => allBools.map fun b2 => TreeIdx.l2 s b1 b2) ++
  (allBools.flatMap fun s => allBools.flatMap fun b1 => allBools.flatMap fun b2 => allBools.map fun b3 => TreeIdx.l3 s b1 b2 b3) ++
  (allBools.flatMap fun s => allBools.flatMap fun b1 => allBools.flatMap fun b2 => allBools.flatMap fun b3 => allBools.map fun b4 => TreeIdx.l4 s b1 b2 b3 b4)

private lemma allTreeIdxList_nodup : allTreeIdxList.Nodup := by decide
private lemma allTreeIdxList_len : allTreeIdxList.length = 62 := by decide
private lemma mem_allTreeIdxList (t : TreeIdx) : t ∈ allTreeIdxList := by
  cases t with
  | root s => cases s <;> decide
  | l1 s b1 => cases s <;> cases b1 <;> decide
  | l2 s b1 b2 => cases s <;> cases b1 <;> cases b2 <;> decide
  | l3 s b1 b2 b3 => cases s <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  | l4 s b1 b2 b3 b4 => cases s <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private instance : Fintype TreeIdx :=
  ⟨⟨allTreeIdxList, allTreeIdxList_nodup⟩, mem_allTreeIdxList⟩

private lemma card_TreeIdx : Fintype.card TreeIdx = 62 := allTreeIdxList_len

private def TreeIdx.side : TreeIdx → Bool
  | root s => s
  | l1 s _ => s
  | l2 s _ _ => s
  | l3 s _ _ _ => s
  | l4 s _ _ _ _ => s

private def TreeIdx.depth : TreeIdx → ℕ
  | root _ => 0
  | l1 _ _ => 1
  | l2 _ _ _ => 2
  | l3 _ _ _ _ => 3
  | l4 _ _ _ _ _ => 4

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

private structure EdgeMooreTree {V : Type*} (G : SimpleGraph V) where
  T : TreeIdx → V
  adj_roots : G.Adj (T (.root false)) (T (.root true))
  adj_l1 : ∀ s b1, G.Adj (T (.root s)) (T (.l1 s b1))
  adj_l2 : ∀ s b1 b2, G.Adj (T (.l1 s b1)) (T (.l2 s b1 b2))
  adj_l3 : ∀ s b1 b2 b3, G.Adj (T (.l2 s b1 b2)) (T (.l3 s b1 b2 b3))
  adj_l4 : ∀ s b1 b2 b3 b4, G.Adj (T (.l3 s b1 b2 b3)) (T (.l4 s b1 b2 b3 b4))
  ne_l1_root : ∀ s b1, T (.l1 s b1) ≠ T (.root (!s))
  ne_l1 : ∀ s, T (.l1 s false) ≠ T (.l1 s true)
  ne_l2_par : ∀ s b1 b2, T (.l2 s b1 b2) ≠ T (.root s)
  ne_l2 : ∀ s b1, T (.l2 s b1 false) ≠ T (.l2 s b1 true)
  ne_l3_par : ∀ s b1 b2 b3, T (.l3 s b1 b2 b3) ≠ T (.l1 s b1)
  ne_l3 : ∀ s b1 b2, T (.l3 s b1 b2 false) ≠ T (.l3 s b1 b2 true)
  ne_l4_par : ∀ s b1 b2 b3 b4, T (.l4 s b1 b2 b3 b4) ≠ T (.l2 s b1 b2)
  ne_l4 : ∀ s b1 b2 b3, T (.l4 s b1 b2 b3 false) ≠ T (.l4 s b1 b2 b3 true)

private noncomputable def buildEdgeMooreTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (u v : V) (huv : G.Adj u v) :
    EdgeMooreTree G := by
  let r : Bool → V := fun s => if s then v else u
  have hr : ∀ s, G.Adj (r s) (r (!s)) := by
    intro s; cases s <;> simp [r, huv, huv.symm]
  let f1 : Bool → Bool → V := fun s =>
    Classical.choose (two_other_neighbors G hdeg (r s) (r (!s)) (hr s))
  have hf1 := fun s => Classical.choose_spec (two_other_neighbors G hdeg (r s) (r (!s)) (hr s))
  let f2 : Bool → Bool → Bool → V := fun s b1 =>
    Classical.choose (two_other_neighbors G hdeg (f1 s b1) (r s) ((hf1 s).2.1 b1).symm)
  have hf2 := fun s b1 => Classical.choose_spec (two_other_neighbors G hdeg (f1 s b1) (r s) ((hf1 s).2.1 b1).symm)
  let f3 : Bool → Bool → Bool → Bool → V := fun s b1 b2 =>
    Classical.choose (two_other_neighbors G hdeg (f2 s b1 b2) (f1 s b1) ((hf2 s b1).2.1 b2).symm)
  have hf3 := fun s b1 b2 => Classical.choose_spec (two_other_neighbors G hdeg (f2 s b1 b2) (f1 s b1) ((hf2 s b1).2.1 b2).symm)
  let f4 : Bool → Bool → Bool → Bool → Bool → V := fun s b1 b2 b3 =>
    Classical.choose (two_other_neighbors G hdeg (f3 s b1 b2 b3) (f2 s b1 b2) ((hf3 s b1 b2).2.1 b3).symm)
  have hf4 := fun s b1 b2 b3 => Classical.choose_spec (two_other_neighbors G hdeg (f3 s b1 b2 b3) (f2 s b1 b2) ((hf3 s b1 b2).2.1 b3).symm)
  refine
    { T := fun
        | .root s => r s
        | .l1 s b1 => f1 s b1
        | .l2 s b1 b2 => f2 s b1 b2
        | .l3 s b1 b2 b3 => f3 s b1 b2 b3
        | .l4 s b1 b2 b3 b4 => f4 s b1 b2 b3 b4
      adj_roots := huv
      adj_l1 := fun s b1 => (hf1 s).2.1 b1
      adj_l2 := fun s b1 b2 => (hf2 s b1).2.1 b2
      adj_l3 := fun s b1 b2 b3 => (hf3 s b1 b2).2.1 b3
      adj_l4 := fun s b1 b2 b3 b4 => (hf4 s b1 b2 b3).2.1 b4
      ne_l1_root := fun s b1 => (hf1 s).2.2 b1
      ne_l1 := fun s => (hf1 s).1
      ne_l2_par := fun s b1 b2 => (hf2 s b1).2.2 b2
      ne_l2 := fun s b1 => (hf2 s b1).1
      ne_l3_par := fun s b1 b2 b3 => (hf3 s b1 b2).2.2 b3
      ne_l3 := fun s b1 b2 => (hf3 s b1 b2).1
      ne_l4_par := fun s b1 b2 b3 b4 => (hf4 s b1 b2 b3).2.2 b4
      ne_l4 := fun s b1 b2 b3 => (hf4 s b1 b2 b3).1 }

/- ### Path from `root s` to any `t : TreeIdx` -/

private def pathFromRoot {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G) (t : TreeIdx) :
    Fin (t.depth + 1) → V :=
  match t with
  | .root s => fun _ => M.T (.root s)
  | .l1 s b1 => fun i => if i.val = 0 then M.T (.root s) else M.T (.l1 s b1)
  | .l2 s b1 b2 => fun i =>
      if i.val = 0 then M.T (.root s) else if i.val = 1 then M.T (.l1 s b1) else M.T (.l2 s b1 b2)
  | .l3 s b1 b2 b3 => fun i =>
      if i.val = 0 then M.T (.root s) else if i.val = 1 then M.T (.l1 s b1)
      else if i.val = 2 then M.T (.l2 s b1 b2) else M.T (.l3 s b1 b2 b3)
  | .l4 s b1 b2 b3 b4 => fun i =>
      if i.val = 0 then M.T (.root s) else if i.val = 1 then M.T (.l1 s b1)
      else if i.val = 2 then M.T (.l2 s b1 b2) else if i.val = 3 then M.T (.l3 s b1 b2 b3)
      else M.T (.l4 s b1 b2 b3 b4)

private lemma pathFromRoot_walk {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G) (t : TreeIdx) :
    IsWalk G t.depth (pathFromRoot M t) := by
  cases t with
  | root s => intro i; exact Fin.elim0 i
  | l1 s b1 => intro i; fin_cases i; exact M.adj_l1 s b1
  | l2 s b1 b2 =>
    intro i; fin_cases i
    · exact M.adj_l1 s b1
    · exact M.adj_l2 s b1 b2
  | l3 s b1 b2 b3 =>
    intro i; fin_cases i
    · exact M.adj_l1 s b1
    · exact M.adj_l2 s b1 b2
    · exact M.adj_l3 s b1 b2 b3
  | l4 s b1 b2 b3 b4 =>
    intro i; fin_cases i
    · exact M.adj_l1 s b1
    · exact M.adj_l2 s b1 b2
    · exact M.adj_l3 s b1 b2 b3
    · exact M.adj_l4 s b1 b2 b3 b4

private lemma pathFromRoot_nb {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G) (t : TreeIdx) :
    ∀ i : ℕ, (hi : i + 2 ≤ t.depth) →
      pathFromRoot M t ⟨i, by omega⟩ ≠ pathFromRoot M t ⟨i + 2, by omega⟩ := by
  cases t with
  | root _ => intro i hi; simp [TreeIdx.depth] at hi
  | l1 _ _ => intro i hi; simp [TreeIdx.depth] at hi
  | l2 s b1 b2 =>
    intro i hi; have : i = 0 := by simp [TreeIdx.depth] at hi; omega
    subst this; exact (M.ne_l2_par s b1 b2).symm
  | l3 s b1 b2 b3 =>
    intro i hi; have : i = 0 ∨ i = 1 := by simp [TreeIdx.depth] at hi; omega
    rcases this with rfl | rfl
    · exact (M.ne_l2_par s b1 b2).symm
    · exact (M.ne_l3_par s b1 b2 b3).symm
  | l4 s b1 b2 b3 b4 =>
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [TreeIdx.depth] at hi; omega
    rcases this with rfl | rfl | rfl
    · exact (M.ne_l2_par s b1 b2).symm
    · exact (M.ne_l3_par s b1 b2 b3).symm
    · exact (M.ne_l4_par s b1 b2 b3 b4).symm

-- Any non-backtracking walk of length d <= 9 in a girth >= 10 graph is injective (a simple path).
private theorem nb_walk_simple {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    {d : ℕ} (hd : d ≤ 9) {p : Fin (d + 1) → V}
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
  have hL := Nat.find_spec hex
  obtain ⟨hL1, i, hi, heq⟩ := hL
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have : L = 1 ∨ L = 2 := by omega
    rcases this with h1 | h2
    · have hidx : (⟨i + L, by omega⟩ : Fin (d + 1)) = ⟨i + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at heq; exact (hw ⟨i, by omega⟩).ne heq
    · have hidx : (⟨i + L, by omega⟩ : Fin (d + 1)) = ⟨i + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at heq; exact hnb i (by omega) heq
  haveI : NeZero L := ⟨by omega⟩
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
        have hidx : (⟨i + (k + 1).val, by omega⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx, heq]
        have hidx2 : (⟨i + L, by omega⟩ : Fin (d + 1)) = ⟨i + k.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx2]
        exact hw ⟨i + k.val, by omega⟩
      · have hk1 : (k + 1).val = k.val + 1 := by
          rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨i + (k + 1).val, by omega⟩ : Fin (d + 1)) = ⟨i + k.val + 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]
        exact hw ⟨i + k.val, by omega⟩
  exact hgirth L hL3 (by omega) hcyc

-- Prepend root (!s) to pathFromRoot M t (when t.side = s), giving a path of length t.depth + 1 from root (!s).
private def pathFromOppRoot {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G) (t : TreeIdx) :
    Fin (t.depth + 1 + 1) → V :=
  fun i => if h : i.val = 0 then M.T (.root (!t.side)) else pathFromRoot M t ⟨i.val - 1, by omega⟩

private lemma pathFromRoot_start {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G) (t : TreeIdx) :
    pathFromRoot M t ⟨0, by omega⟩ = M.T (.root t.side) := by
  cases t <;> rfl

private lemma pathFromRoot_end {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G) (t : TreeIdx) :
    pathFromRoot M t ⟨t.depth, by omega⟩ = M.T t := by
  cases t <;> rfl

private lemma pathFromOppRoot_simple {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G) (t : TreeIdx) :
    IsSimplePath G (t.depth + 1) (pathFromOppRoot M t) := by
  have hd : t.depth + 1 ≤ 9 := by cases t <;> simp [TreeIdx.depth]
  refine nb_walk_simple hgirth hd ?_ ?_
  · intro i
    by_cases hi0 : i.val = 0
    · have h0 : pathFromOppRoot M t i.castSucc = M.T (.root (!t.side)) := by
        simp [pathFromOppRoot, hi0]
      have h1 : pathFromOppRoot M t i.succ = M.T (.root t.side) := by
        simp only [pathFromOppRoot, Fin.val_succ, hi0, Nat.zero_add, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte, Nat.sub_self]
        exact pathFromRoot_start M t
      rw [h0, h1]
      cases hts : t.side
      · exact M.adj_roots.symm
      · exact M.adj_roots
    · simp only [pathFromOppRoot, Fin.val_castSucc, hi0, ↓reduceDIte, Fin.val_succ]
      have hne : i.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have hw := pathFromRoot_walk M t ⟨i.val - 1, by omega⟩
      have ha : (⟨i.val - 1, by omega⟩ : Fin t.depth).castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have hb : (⟨i.val - 1, by omega⟩ : Fin t.depth).succ = ⟨i.val + 1 - 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [← ha, ← hb]; exact hw
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [pathFromOppRoot, ↓reduceDIte, Nat.zero_add, OfNat.ofNat_ne_zero]
      cases t with
      | root _ => simp [TreeIdx.depth] at hi
      | l1 s b1 => exact (M.ne_l1_root s b1).symm
      | l2 s b1 b2 => exact (M.ne_l1_root s b1).symm
      | l3 s b1 b2 b3 => exact (M.ne_l1_root s b1).symm
      | l4 s b1 b2 b3 b4 => exact (M.ne_l1_root s b1).symm
    · simp only [pathFromOppRoot, hi0, ↓reduceDIte]
      have hne2 : i + 2 ≠ 0 := by omega
      simp only [hne2, ↓reduceDIte]
      have hnb := pathFromRoot_nb M t (i - 1) (by omega)
      have hidx : (⟨i - 1 + 2, by omega⟩ : Fin (t.depth + 1)) = ⟨i + 2 - 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [← hidx]; exact hnb

private lemma pathFromRoot_simple {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G) (t : TreeIdx) :
    IsSimplePath G t.depth (pathFromRoot M t) :=
  nb_walk_simple hgirth (by cases t <;> simp [TreeIdx.depth]) (pathFromRoot_walk M t) (pathFromRoot_nb M t)

-- Two distinct TreeIdx on the SAME side give distinct paths from their root.
private lemma pathFromRoot_ne_of_same_side {V : Type*} {G : SimpleGraph V} (M : EdgeMooreTree G)
    {t1 t2 : TreeIdx} (hs : t1.side = t2.side) (hne : t1 ≠ t2) :
    t1.depth ≠ t2.depth ∨ ∃ i : ℕ, ∃ hi1 : i ≤ t1.depth, ∃ hi2 : i ≤ t2.depth,
      pathFromRoot M t1 ⟨i, by omega⟩ ≠ pathFromRoot M t2 ⟨i, by omega⟩ := by
  by_cases hd : t1.depth = t2.depth
  · right
    cases t1 <;> cases t2 <;> simp only [TreeIdx.side, TreeIdx.depth] at hs hd hne ⊢ <;> try omega
    · subst hs; exact absurd rfl hne
    · subst hs
      rename_i s a1 b1
      have hne1 : a1 ≠ b1 := fun h => hne (by subst h; rfl)
      refine ⟨1, by omega, by omega, ?_⟩
      cases a1 <;> cases b1 <;> simp_all [pathFromRoot, M.ne_l1, (M.ne_l1 _).symm]
    · subst hs
      rename_i s a1 a2 b1 b2
      by_cases h1 : a1 = b1
      · subst h1
        have hne2 : a2 ≠ b2 := fun h => hne (by subst h; rfl)
        refine ⟨2, by omega, by omega, ?_⟩
        cases a2 <;> cases b2 <;> simp_all [pathFromRoot, M.ne_l2, (M.ne_l2 _ _).symm]
      · refine ⟨1, by omega, by omega, ?_⟩
        cases a1 <;> cases b1 <;> simp_all [pathFromRoot, M.ne_l1, (M.ne_l1 _).symm]
    · subst hs
      rename_i s a1 a2 a3 b1 b2 b3
      by_cases h1 : a1 = b1
      · subst h1
        by_cases h2 : a2 = b2
        · subst h2
          have hne3 : a3 ≠ b3 := fun h => hne (by subst h; rfl)
          refine ⟨3, by omega, by omega, ?_⟩
          cases a3 <;> cases b3 <;> simp_all [pathFromRoot, M.ne_l3, (M.ne_l3 _ _ _).symm]
        · refine ⟨2, by omega, by omega, ?_⟩
          cases a2 <;> cases b2 <;> simp_all [pathFromRoot, M.ne_l2, (M.ne_l2 _ _).symm]
      · refine ⟨1, by omega, by omega, ?_⟩
        cases a1 <;> cases b1 <;> simp_all [pathFromRoot, M.ne_l1, (M.ne_l1 _).symm]
    · subst hs
      rename_i s a1 a2 a3 a4 b1 b2 b3 b4
      by_cases h1 : a1 = b1
      · subst h1
        by_cases h2 : a2 = b2
        · subst h2
          by_cases h3 : a3 = b3
          · subst h3
            have hne4 : a4 ≠ b4 := fun h => hne (by subst h; rfl)
            refine ⟨4, by omega, by omega, ?_⟩
            cases a4 <;> cases b4 <;> simp_all [pathFromRoot, M.ne_l4, (M.ne_l4 _ _ _ _).symm]
          · refine ⟨3, by omega, by omega, ?_⟩
            cases a3 <;> cases b3 <;> simp_all [pathFromRoot, M.ne_l3, (M.ne_l3 _ _ _).symm]
        · refine ⟨2, by omega, by omega, ?_⟩
          cases a2 <;> cases b2 <;> simp_all [pathFromRoot, M.ne_l2, (M.ne_l2 _ _).symm]
      · refine ⟨1, by omega, by omega, ?_⟩
        cases a1 <;> cases b1 <;> simp_all [pathFromRoot, M.ne_l1, (M.ne_l1 _).symm]
  · exact Or.inl hd

-- Main injectivity theorem: all 62 vertices of the depth-4 edge Moore tree are distinct!
private theorem tree_injective {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G) :
    Function.Injective M.T := by
  intro t1 t2 heq
  by_contra hne
  by_cases hs : t1.side = t2.side
  · have hP := pathFromRoot_simple hgirth M t1
    have hQ := pathFromRoot_simple hgirth M t2
    have h0 : pathFromRoot M t1 ⟨0, by omega⟩ = pathFromRoot M t2 ⟨0, by omega⟩ := by
      rw [pathFromRoot_start, pathFromRoot_start, hs]
    have hend : pathFromRoot M t1 ⟨t1.depth, by omega⟩ = pathFromRoot M t2 ⟨t2.depth, by omega⟩ := by
      rw [pathFromRoot_end, pathFromRoot_end]; exact heq
    obtain ⟨L, hL3, hLle, hC⟩ :=
      two_distinct_paths_cycle hP hQ h0 hend (pathFromRoot_ne_of_same_side M hs hne)
    have hd1 : t1.depth ≤ 4 := by cases t1 <;> simp [TreeIdx.depth]
    have hd2 : t2.depth ≤ 4 := by cases t2 <;> simp [TreeIdx.depth]
    exact hgirth L hL3 (by omega) hC
  · -- Opposite sides: pathFromRoot M t1 (len <= 4) vs pathFromOppRoot M t2 (len <= 5) from root t1.side!
    have hP := pathFromRoot_simple hgirth M t1
    have hQ := pathFromOppRoot_simple hgirth M t2
    have hside : (!t2.side) = t1.side := by cases h1 : t1.side <;> cases h2 : t2.side <;> simp_all
    have h0 : pathFromRoot M t1 ⟨0, by omega⟩ = pathFromOppRoot M t2 ⟨0, by omega⟩ := by
      rw [pathFromRoot_start]; simp [pathFromOppRoot, hside]
    have hend : pathFromRoot M t1 ⟨t1.depth, by omega⟩ = pathFromOppRoot M t2 ⟨t2.depth + 1, by omega⟩ := by
      rw [pathFromRoot_end]; simp only [pathFromOppRoot, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]; rw [pathFromRoot_end]; exact heq
    have hdiff : t1.depth ≠ t2.depth + 1 ∨ ∃ i : ℕ, ∃ hi1 : i ≤ t1.depth, ∃ hi2 : i ≤ t2.depth + 1,
        pathFromRoot M t1 ⟨i, by omega⟩ ≠ pathFromOppRoot M t2 ⟨i, by omega⟩ := by
      by_cases hd : t1.depth = t2.depth + 1
      · right
        refine ⟨1, by omega, by omega, ?_⟩
        simp only [pathFromOppRoot, one_ne_zero, ↓reduceDIte, Nat.sub_self]
        rw [pathFromRoot_start]
        cases t1 with
        | root _ => simp [TreeIdx.depth] at hd
        | l1 s b1 =>
          have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
          simpa [pathFromRoot, hts] using M.ne_l1_root s b1
        | l2 s b1 b2 =>
          have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
          simpa [pathFromRoot, hts] using M.ne_l1_root s b1
        | l3 s b1 b2 b3 =>
          have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
          simpa [pathFromRoot, hts] using M.ne_l1_root s b1
        | l4 s b1 b2 b3 b4 =>
          have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
          simpa [pathFromRoot, hts] using M.ne_l1_root s b1
      · exact Or.inl hd
    obtain ⟨L, hL3, hLle, hC⟩ := two_distinct_paths_cycle hP hQ h0 hend hdiff
    have hd1 : t1.depth ≤ 4 := by cases t1 <;> simp [TreeIdx.depth]
    have hd2 : t2.depth ≤ 4 := by cases t2 <;> simp [TreeIdx.depth]
    exact hgirth L hL3 (by omega) hC

-- Helper: extending a simple path of length d by 1 edge to a vertex not on it, OR getting a short cycle.
private lemma no_edge_sum_le_8 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G)
    {t1 t2 : TreeIdx} (hs : t1.side = t2.side)
    (hsum : t1.depth + t2.depth ≤ 8)
    (hnot_par1 : ¬ ∃ h : t1.depth + 1 = t2.depth, pathFromRoot M t2 ⟨t1.depth, by omega⟩ = M.T t1)
    (hnot_par2 : ¬ ∃ h : t2.depth + 1 = t1.depth, pathFromRoot M t1 ⟨t2.depth, by omega⟩ = M.T t2)
    (hadj : G.Adj (M.T t1) (M.T t2)) : False := by
  have hP := pathFromRoot_simple hgirth M t1
  have hQ := pathFromRoot_simple hgirth M t2
  -- Extend P by 1 step to M.T t2: P' has length t1.depth + 1.
  let P' : Fin (t1.depth + 1 + 1) → V := fun i =>
    if h : i.val ≤ t1.depth then pathFromRoot M t1 ⟨i.val, by omega⟩ else M.T t2
  have hP'w : IsWalk G (t1.depth + 1) P' := by
    intro i
    by_cases hi : i.val < t1.depth
    · simp only [P', Fin.val_castSucc, Fin.val_succ, show i.val ≤ t1.depth by omega,
        show i.val + 1 ≤ t1.depth by omega, ↓reduceDIte]
      exact hP.1 ⟨i.val, hi⟩
    · have hieq : i.val = t1.depth := by omega
      simp only [P', Fin.val_castSucc, Fin.val_succ, show i.val ≤ t1.depth by omega,
        show ¬ (i.val + 1 ≤ t1.depth) by omega, ↓reduceDIte]
      have hidx : (⟨i.val, by omega⟩ : Fin (t1.depth + 1)) = ⟨t1.depth, by omega⟩ := Fin.ext hieq
      rw [hidx, pathFromRoot_end]; exact hadj
  have hP'nb : ∀ i : ℕ, (hi : i + 2 ≤ t1.depth + 1) → P' ⟨i, by omega⟩ ≠ P' ⟨i + 2, by omega⟩ := by
    intro i hi
    by_cases hilt : i + 2 ≤ t1.depth
    · simp only [P', show i ≤ t1.depth by omega, hilt, ↓reduceDIte]
      exact pathFromRoot_nb M t1 i hilt
    · have hieq : i + 1 = t1.depth := by omega
      simp only [P', show i ≤ t1.depth by omega, show ¬ (i + 2 ≤ t1.depth) by omega, ↓reduceDIte]
      intro hback
      -- M.T t2 = pathFromRoot M t1 ⟨t1.depth - 1, _⟩ implies t2 is the parent of t1!
      have hpar_eq : pathFromRoot M t1 ⟨t1.depth - 1, by omega⟩ = M.T t2 := by
        have hidx : (⟨t1.depth - 1, by omega⟩ : Fin (t1.depth + 1)) = ⟨i, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]; exact hback
      -- Check t2.depth = t1.depth - 1 via injectivity of M.T
      have htinj := tree_injective hgirth M
      have ht2d : t2.depth + 1 = t1.depth := by
        cases t1 with
        | root _ => simp [TreeIdx.depth] at hieq
        | l1 s b1 =>
          have : M.T (.root s) = M.T t2 := hpar_eq
          have := htinj this; subst this; rfl
        | l2 s b1 b2 =>
          have : M.T (.l1 s b1) = M.T t2 := hpar_eq
          have := htinj this; subst this; rfl
        | l3 s b1 b2 b3 =>
          have : M.T (.l2 s b1 b2) = M.T t2 := hpar_eq
          have := htinj this; subst this; rfl
        | l4 s b1 b2 b3 b4 =>
          have : M.T (.l3 s b1 b2 b3) = M.T t2 := hpar_eq
          have := htinj this; subst this; rfl
      exact hnot_par2 ⟨ht2d, by
        have hidx : (⟨t2.depth, by omega⟩ : Fin (t1.depth + 1)) = ⟨t1.depth - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx]; exact hpar_eq⟩
  have hP's := nb_walk_simple hgirth (by omega) hP'w hP'nb
  have h0 : P' ⟨0, by omega⟩ = pathFromRoot M t2 ⟨0, by omega⟩ := by
    simp only [P', Nat.zero_le, ↓reduceDIte]; rw [pathFromRoot_start, pathFromRoot_start, hs]
  have hend : P' ⟨t1.depth + 1, by omega⟩ = pathFromRoot M t2 ⟨t2.depth, by omega⟩ := by
    simp only [P', show ¬ (t1.depth + 1 ≤ t1.depth) by omega, ↓reduceDIte]; rw [pathFromRoot_end]
  have hdiff : t1.depth + 1 ≠ t2.depth ∨ ∃ i : ℕ, ∃ hi1 : i ≤ t1.depth + 1, ∃ hi2 : i ≤ t2.depth,
      P' ⟨i, by omega⟩ ≠ pathFromRoot M t2 ⟨i, by omega⟩ := by
    by_cases hd : t1.depth + 1 = t2.depth
    · right
      refine ⟨t1.depth, by omega, by omega, ?_⟩
      simp only [P', le_refl, ↓reduceDIte]; rw [pathFromRoot_end]
      intro heq; exact hnot_par1 ⟨hd, heq.symm⟩
    · exact Or.inl hd
  obtain ⟨L, hL3, hLle, hC⟩ := two_distinct_paths_cycle hP's hQ h0 hend hdiff
  exact hgirth L hL3 (by omega) hC

private lemma no_edge_opp_sum_le_7 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G)
    {t1 t2 : TreeIdx} (hs : t1.side ≠ t2.side)
    (hsum : t1.depth + t2.depth ≤ 7)
    (hnot_roots : ¬ (t1.depth = 0 ∧ t2.depth = 0))
    (hadj : G.Adj (M.T t1) (M.T t2)) : False := by
  have hP := pathFromRoot_simple hgirth M t1
  have hQ := pathFromOppRoot_simple hgirth M t2
  have hside : (!t2.side) = t1.side := by cases h1 : t1.side <;> cases h2 : t2.side <;> simp_all
  let P' : Fin (t1.depth + 1 + 1) → V := fun i =>
    if h : i.val ≤ t1.depth then pathFromRoot M t1 ⟨i.val, by omega⟩ else M.T t2
  have hP'w : IsWalk G (t1.depth + 1) P' := by
    intro i
    by_cases hi : i.val < t1.depth
    · simp only [P', Fin.val_castSucc, Fin.val_succ, show i.val ≤ t1.depth by omega,
        show i.val + 1 ≤ t1.depth by omega, ↓reduceDIte]
      exact hP.1 ⟨i.val, hi⟩
    · have hieq : i.val = t1.depth := by omega
      simp only [P', Fin.val_castSucc, Fin.val_succ, show i.val ≤ t1.depth by omega,
        show ¬ (i.val + 1 ≤ t1.depth) by omega, ↓reduceDIte]
      have hidx : (⟨i.val, by omega⟩ : Fin (t1.depth + 1)) = ⟨t1.depth, by omega⟩ := Fin.ext hieq
      rw [hidx, pathFromRoot_end]; exact hadj
  have hP'nb : ∀ i : ℕ, (hi : i + 2 ≤ t1.depth + 1) → P' ⟨i, by omega⟩ ≠ P' ⟨i + 2, by omega⟩ := by
    intro i hi
    by_cases hilt : i + 2 ≤ t1.depth
    · simp only [P', show i ≤ t1.depth by omega, hilt, ↓reduceDIte]
      exact pathFromRoot_nb M t1 i hilt
    · have hieq : i + 1 = t1.depth := by omega
      simp only [P', show i ≤ t1.depth by omega, show ¬ (i + 2 ≤ t1.depth) by omega, ↓reduceDIte]
      intro hback
      have htinj := tree_injective hgirth M
      -- pathFromRoot M t1 ⟨i, _⟩ is on side t1.side, whereas M.T t2 is on side t2.side ≠ t1.side!
      have hpar_side : ∃ t' : TreeIdx, t'.side = t1.side ∧ pathFromRoot M t1 ⟨i, by omega⟩ = M.T t' := by
        cases t1 with
        | root _ => simp [TreeIdx.depth] at hieq
        | l1 s b1 =>
          have hi0 : i = 0 := by simp [TreeIdx.depth] at hieq; omega
          exact ⟨.root s, rfl, by simp [hi0, pathFromRoot]⟩
        | l2 s b1 b2 =>
          have hi1 : i = 1 := by simp [TreeIdx.depth] at hieq; omega
          exact ⟨.l1 s b1, rfl, by simp [hi1, pathFromRoot]⟩
        | l3 s b1 b2 b3 =>
          have hi2 : i = 2 := by simp [TreeIdx.depth] at hieq; omega
          exact ⟨.l2 s b1 b2, rfl, by simp [hi2, pathFromRoot]⟩
        | l4 s b1 b2 b3 b4 =>
          have hi3 : i = 3 := by simp [TreeIdx.depth] at hieq; omega
          exact ⟨.l3 s b1 b2 b3, rfl, by simp [hi3, pathFromRoot]⟩
      rcases hpar_side with ⟨t', ht's, ht'eq⟩
      rw [ht'eq] at hback
      have := htinj hback
      subst this; exact hs ht's.symm
  have hP's := nb_walk_simple hgirth (by omega) hP'w hP'nb
  have h0 : P' ⟨0, by omega⟩ = pathFromOppRoot M t2 ⟨0, by omega⟩ := by
    simp only [P', Nat.zero_le, ↓reduceDIte]; rw [pathFromRoot_start]; simp [pathFromOppRoot, hside]
  have hend : P' ⟨t1.depth + 1, by omega⟩ = pathFromOppRoot M t2 ⟨t2.depth + 1, by omega⟩ := by
    simp only [P', show ¬ (t1.depth + 1 ≤ t1.depth) by omega, ↓reduceDIte]
    simp only [pathFromOppRoot, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rw [pathFromRoot_end]
  have hdiff : t1.depth + 1 ≠ t2.depth + 1 ∨ ∃ i : ℕ, ∃ hi1 : i ≤ t1.depth + 1, ∃ hi2 : i ≤ t2.depth + 1,
      P' ⟨i, by omega⟩ ≠ pathFromOppRoot M t2 ⟨i, by omega⟩ := by
    by_cases hd : t1.depth = t2.depth
    · right
      have ht1pos : 1 ≤ t1.depth := by by_contra h0; exact hnot_roots ⟨by omega, by omega⟩
      refine ⟨1, by omega, by omega, ?_⟩
      simp only [P', ht1pos, ↓reduceDIte, pathFromOppRoot, one_ne_zero, Nat.sub_self]
      rw [pathFromRoot_start]
      cases t1 with
      | root _ => simp [TreeIdx.depth] at ht1pos
      | l1 s b1 =>
        have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
        simpa [pathFromRoot, hts] using M.ne_l1_root s b1
      | l2 s b1 b2 =>
        have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
        simpa [pathFromRoot, hts] using M.ne_l1_root s b1
      | l3 s b1 b2 b3 =>
        have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
        simpa [pathFromRoot, hts] using M.ne_l1_root s b1
      | l4 s b1 b2 b3 b4 =>
        have hts : t2.side = !s := by cases s <;> cases h2 : t2.side <;> simp_all [TreeIdx.side]
        simpa [pathFromRoot, hts] using M.ne_l1_root s b1
    · exact Or.inl (by omega)
  obtain ⟨L, hL3, hLle, hC⟩ := two_distinct_paths_cycle hP's hQ h0 hend hdiff
  exact hgirth L hL3 (by omega) hC

-- Corollary: every neighbor of a leaf l4 s a1 a2 a3 a4 in B4 is either its parent l3 s a1 a2 a3,
-- or a leaf l4 (!s) b1 b2 b3 b4 on the opposite side!
private lemma leaf_adj_in_tree {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G)
    (s a1 a2 a3 a4 : Bool) (t : TreeIdx)
    (hadj : G.Adj (M.T (.l4 s a1 a2 a3 a4)) (M.T t)) :
    t = .l3 s a1 a2 a3 ∨ ∃ b1 b2 b3 b4, t = .l4 (!s) b1 b2 b3 b4 := by
  by_cases hs : t.side = s
  · by_cases ht3 : t = .l3 s a1 a2 a3
    · exact Or.inl ht3
    · exfalso
      have hsum : (TreeIdx.l4 s a1 a2 a3 a4).depth + t.depth ≤ 8 := by
        cases t <;> simp [TreeIdx.depth]
      refine no_edge_sum_le_8 hgirth M (t1 := .l4 s a1 a2 a3 a4) (t2 := t) hs.symm hsum ?_ ?_ hadj
      · rintro ⟨hd, _⟩; cases t <;> simp [TreeIdx.depth] at hd
      · rintro ⟨hd, hpar⟩
        have htinj := tree_injective hgirth M
        have h4d : (TreeIdx.l4 s a1 a2 a3 a4).depth = 4 := rfl
        have ht3' : t.depth = 3 := by omega
        have hpar' : M.T (.l3 s a1 a2 a3) = M.T t := by
          have hidx : (⟨t.depth, by omega⟩ : Fin ((TreeIdx.l4 s a1 a2 a3 a4).depth + 1)) = ⟨3, by omega⟩ := Fin.ext ht3'
          rw [hidx] at hpar; exact hpar
        exact ht3 (htinj hpar').symm
  · cases t with
    | l4 s' b1 b2 b3 b4 =>
      have hs' : s' = !s := by cases s <;> cases s' <;> simp_all [TreeIdx.side]
      subst hs'; exact Or.inr ⟨b1, b2, b3, b4, rfl⟩
    | root _ | l1 _ _ | l2 _ _ _ | l3 _ _ _ _ =>
      exfalso
      exact no_edge_opp_sum_le_7 hgirth M (Ne.symm hs) (by simp [TreeIdx.depth])
        (by simp [TreeIdx.depth]) hadj

/- ### Explicit C₁₆ and short-cycle lemmas on M (direct edges between L₄ᵘ and L₄ᵛ) -/

private abbrev Leaf := Bool × Bool × Bool × Bool

private def l4Idx (s : Bool) (a : Leaf) : TreeIdx :=
  .l4 s a.1 a.2.1 a.2.2.1 a.2.2.2

-- No two edges in M can have tree distances (8, 6) on sides (s, !s): they form an explicit C₁₆!
private lemma no_8_6_pair {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : EdgeMooreTree G)
    (s : Bool) (a a' b b' : Leaf)
    (h1 : G.Adj (M.T (l4Idx s a)) (M.T (l4Idx (!s) b)))
    (h2 : G.Adj (M.T (l4Idx s a')) (M.T (l4Idx (!s) b')))
    (ha1 : a.1 ≠ a'.1) (hb1 : b.1 = b'.1) (hb2 : b.2.1 ≠ b'.2.1) : False := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases a' with ⟨a1', a2', a3', a4'⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  rcases b' with ⟨b1', b2', b3', b4'⟩
  dsimp at ha1 hb1 hb2
  subst hb1
  let seq : Fin 16 → TreeIdx := ![
    .l4 s a1 a2 a3 a4,
    .l3 s a1 a2 a3,
    .l2 s a1 a2,
    .l1 s a1,
    .root s,
    .l1 s a1',
    .l2 s a1' a2',
    .l3 s a1' a2' a3',
    .l4 s a1' a2' a3' a4',
    .l4 (!s) b1 b2' b3' b4',
    .l3 (!s) b1 b2' b3',
    .l2 (!s) b1 b2',
    .l1 (!s) b1,
    .l2 (!s) b1 b2,
    .l3 (!s) b1 b2 b3,
    .l4 (!s) b1 b2 b3 b4
  ]
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    have hsne : s ≠ (!s) := by cases s <;> decide
    fin_cases i <;> fin_cases j <;> simp [seq, hsne, Ne.symm hsne, ha1, Ne.symm ha1, hb2, Ne.symm hb2] at hij ⊢
  have hTinj := tree_injective hgirth M
  refine hno16 (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hseq_inj) ?_)
  intro i
  fin_cases i
  · exact (M.adj_l4 s a1 a2 a3 a4).symm
  · exact (M.adj_l3 s a1 a2 a3).symm
  · exact (M.adj_l2 s a1 a2).symm
  · exact (M.adj_l1 s a1).symm
  · exact M.adj_l1 s a1'
  · exact M.adj_l2 s a1' a2'
  · exact M.adj_l3 s a1' a2' a3'
  · exact M.adj_l4 s a1' a2' a3' a4'
  · exact h2
  · exact (M.adj_l4 (!s) b1 b2' b3' b4').symm
  · exact (M.adj_l3 (!s) b1 b2' b3').symm
  · exact (M.adj_l2 (!s) b1 b2').symm
  · exact M.adj_l2 (!s) b1 b2
  · exact M.adj_l3 (!s) b1 b2 b3
  · exact M.adj_l4 (!s) b1 b2 b3 b4
  · exact h1.symm

-- Inside the same 4×4 block (a1, a2, b1, b2), two distinct edges of M must have a3 ≠ a3' (else cycle ≤ 8).
private lemma block_a3_ne {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G)
    (a a' b b' : Leaf)
    (h1 : G.Adj (M.T (l4Idx false a)) (M.T (l4Idx true b)))
    (h2 : G.Adj (M.T (l4Idx false a')) (M.T (l4Idx true b')))
    (ha1 : a.1 = a'.1) (ha2 : a.2.1 = a'.2.1) (ha3 : a.2.2.1 = a'.2.2.1)
    (hb1 : b.1 = b'.1) (hb2 : b.2.1 = b'.2.1) : a = a' ∧ b = b' := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases a' with ⟨a1', a2', a3', a4'⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  rcases b' with ⟨b1', b2', b3', b4'⟩
  dsimp at ha1 ha2 ha3 hb1 hb2
  subst ha1 ha2 ha3 hb1 hb2
  have hTinj := tree_injective hgirth M
  by_cases h4 : a4 = a4'
  · subst h4
    refine ⟨rfl, ?_⟩
    by_contra hne
    -- b ≠ b' with same (b1, b2) ⇒ cycle of length 4 or 6 through l4 false a1 a2 a3 a4!
    by_cases hb3 : b3 = b3'
    · subst hb3
      have hb4 : b4 ≠ b4' := fun h => hne (by subst h; rfl)
      let seq : Fin 4 → TreeIdx := ![.l4 false a1 a2 a3 a4, .l4 true b1 b2 b3 b4, .l3 true b1 b2 b3, .l4 true b1 b2 b3 b4']
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first | rfl | exact absurd hij hb4 | exact absurd hij hb4.symm
      refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l4 true b1 b2 b3 b4).symm
      · exact M.adj_l4 true b1 b2 b3 b4'
      · exact h2.symm
    · let seq : Fin 6 → TreeIdx := ![
        .l4 false a1 a2 a3 a4, .l4 true b1 b2 b3 b4, .l3 true b1 b2 b3,
        .l2 true b1 b2, .l3 true b1 b2 b3', .l4 true b1 b2 b3' b4']
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, hb3, Ne.symm hb3] at hij ⊢
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l4 true b1 b2 b3 b4).symm
      · exact (M.adj_l3 true b1 b2 b3).symm
      · exact M.adj_l3 true b1 b2 b3'
      · exact M.adj_l4 true b1 b2 b3' b4'
      · exact h2.symm
  · exfalso
    -- a4 ≠ a4', same (b1, b2) ⇒ cycle of length 4, 6, or 8!
    by_cases hb3 : b3 = b3'
    · subst hb3
      by_cases hb4 : b4 = b4'
      · subst hb4
        let seq : Fin 4 → TreeIdx := ![.l4 false a1 a2 a3 a4, .l3 false a1 a2 a3, .l4 false a1 a2 a3 a4', .l4 true b1 b2 b3 b4]
        have hinj : Function.Injective seq := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
            first | rfl | exact absurd hij h4 | exact absurd hij (Ne.symm h4)
        refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
        intro i; fin_cases i
        · exact (M.adj_l4 false a1 a2 a3 a4).symm
        · exact M.adj_l4 false a1 a2 a3 a4'
        · exact h2
        · exact h1.symm
      · let seq : Fin 6 → TreeIdx := ![
          .l4 false a1 a2 a3 a4, .l3 false a1 a2 a3, .l4 false a1 a2 a3 a4',
          .l4 true b1 b2 b3 b4', .l3 true b1 b2 b3, .l4 true b1 b2 b3 b4]
        have hinj : Function.Injective seq := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
            first | rfl | exact absurd hij h4 | exact absurd hij (Ne.symm h4) | exact absurd hij hb4 | exact absurd hij (Ne.symm hb4)
        refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
        intro i; fin_cases i
        · exact (M.adj_l4 false a1 a2 a3 a4).symm
        · exact M.adj_l4 false a1 a2 a3 a4'
        · exact h2
        · exact (M.adj_l4 true b1 b2 b3 b4').symm
        · exact M.adj_l4 true b1 b2 b3 b4
        · exact h1.symm
    · let seq : Fin 8 → TreeIdx := ![
        .l4 false a1 a2 a3 a4, .l3 false a1 a2 a3, .l4 false a1 a2 a3 a4',
        .l4 true b1 b2 b3' b4', .l3 true b1 b2 b3', .l2 true b1 b2, .l3 true b1 b2 b3, .l4 true b1 b2 b3 b4]
      have hinj : Function.Injective seq := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [seq, h4, Ne.symm h4, hb3, Ne.symm hb3] at hij ⊢
      refine hgirth 8 (by omega) (by omega) (polygon_copy G (by omega) (fun i => M.T (seq i)) (hTinj.comp hinj) ?_)
      intro i; fin_cases i
      · exact (M.adj_l4 false a1 a2 a3 a4).symm
      · exact M.adj_l4 false a1 a2 a3 a4'
      · exact h2
      · exact (M.adj_l4 true b1 b2 b3' b4').symm
      · exact (M.adj_l3 true b1 b2 b3').symm
      · exact M.adj_l3 true b1 b2 b3
      · exact M.adj_l4 true b1 b2 b3 b4
      · exact h1.symm

-- Any vertex v (either in L4 or in S) can have at most 1 neighbor in a single half-layer (s, b1) of L4!
private lemma at_most_one_nb_in_half {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G)
    (s b1 : Bool) (v : V) (hv : ∀ t : TreeIdx, t.side = s → t.depth ≤ 3 → v ≠ M.T t)
    (a a' : Leaf) (ha1 : a.1 = b1) (ha1' : a'.1 = b1)
    (h1 : G.Adj v (M.T (l4Idx s a))) (h2 : G.Adj v (M.T (l4Idx s a'))) : a = a' := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases a' with ⟨a1', a2', a3', a4'⟩
  dsimp only at ha1 ha1'
  have haeq : a1 = a1' := ha1.trans ha1'.symm
  subst haeq
  have hTinj := tree_injective hgirth M
  by_contra hne
  by_cases h2eq : a2 = a2'
  · subst h2eq
    by_cases h3eq : a3 = a3'
    · subst h3eq
      have h4ne : a4 ≠ a4' := fun h => hne (by subst h; rfl)
      let seq : Fin 4 → V := ![v, M.T (.l4 s a1 a2 a3 a4), M.T (.l3 s a1 a2 a3), M.T (.l4 s a1 a2 a3 a4')]
      have hinj : Function.Injective seq := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first
          | exact absurd hij h1.ne | exact absurd hij.symm h1.ne
          | exact absurd hij h2.ne | exact absurd hij.symm h2.ne
          | exact absurd hij (hv _ rfl (by simp [TreeIdx.depth]))
          | exact absurd hij.symm (hv _ rfl (by simp [TreeIdx.depth]))
          | exact absurd (hTinj hij) (by simp [h4ne, Ne.symm h4ne])
      refine hgirth 4 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l4 s a1 a2 a3 a4).symm
      · exact M.adj_l4 s a1 a2 a3 a4'
      · exact h2.symm
    · let seq : Fin 6 → V := ![
        v, M.T (.l4 s a1 a2 a3 a4), M.T (.l3 s a1 a2 a3), M.T (.l2 s a1 a2),
        M.T (.l3 s a1 a2 a3'), M.T (.l4 s a1 a2 a3' a4')]
      have hinj : Function.Injective seq := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
          first
          | exact absurd hij h1.ne | exact absurd hij.symm h1.ne
          | exact absurd hij h2.ne | exact absurd hij.symm h2.ne
          | exact absurd hij (hv _ rfl (by simp [TreeIdx.depth]))
          | exact absurd hij.symm (hv _ rfl (by simp [TreeIdx.depth]))
          | exact absurd (hTinj hij) (by simp [h3eq, Ne.symm h3eq])
      refine hgirth 6 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
      intro i; fin_cases i
      · exact h1
      · exact (M.adj_l4 s a1 a2 a3 a4).symm
      · exact (M.adj_l3 s a1 a2 a3).symm
      · exact M.adj_l3 s a1 a2 a3'
      · exact M.adj_l4 s a1 a2 a3' a4'
      · exact h2.symm
  · let seq : Fin 8 → V := ![
      v, M.T (.l4 s a1 a2 a3 a4), M.T (.l3 s a1 a2 a3), M.T (.l2 s a1 a2),
      M.T (.l1 s a1), M.T (.l2 s a1 a2'), M.T (.l3 s a1 a2' a3'), M.T (.l4 s a1 a2' a3' a4')]
    have hinj : Function.Injective seq := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
        first
        | exact absurd hij h1.ne | exact absurd hij.symm h1.ne
        | exact absurd hij h2.ne | exact absurd hij.symm h2.ne
        | exact absurd hij (hv _ rfl (by simp [TreeIdx.depth]))
        | exact absurd hij.symm (hv _ rfl (by simp [TreeIdx.depth]))
        | exact absurd (hTinj hij) (by simp [h2eq, Ne.symm h2eq])
    refine hgirth 8 (by omega) (by omega) (polygon_copy G (by omega) seq hinj ?_)
    intro i; fin_cases i
    · exact h1
    · exact (M.adj_l4 s a1 a2 a3 a4).symm
    · exact (M.adj_l3 s a1 a2 a3).symm
    · exact (M.adj_l2 s a1 a2).symm
    · exact M.adj_l2 s a1 a2'
    · exact M.adj_l3 s a1 a2' a3'
    · exact M.adj_l4 s a1 a2' a3' a4'
    · exact h2.symm

/- ### Pure finite block-pattern lemma: avoiding (8,6) and (6,8) forces diagonal or |B| ≤ 5 -/

private lemma card_pair_le {α : Type*} [DecidableEq α] (a b : α) : ({a, b} : Finset α).card ≤ 2 :=
  le_trans (Finset.card_insert_le a {b}) (by simp)
private lemma card_triple_le {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α).card ≤ 3 :=
  le_trans (Finset.card_insert_le a {b, c}) (Nat.succ_le_succ (card_pair_le b c))
private lemma card_quad_le {α : Type*} [DecidableEq α] (a b c d : α) : ({a, b, c, d} : Finset α).card ≤ 4 :=
  le_trans (Finset.card_insert_le a {b, c, d}) (Nat.succ_le_succ (card_triple_le b c d))

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all
private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all
private lemma bool_quad_eq {a b c d : Bool} (h1 : a ≠ b) (h2 : c ≠ d) (h3 : a = c) : b = d := by
  subst h3; exact bool_eq_of_ne_ne h1.symm h2.symm

private lemma quad_ext {a1 a2 a3 a4 b1 b2 b3 b4 : Bool}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) :
    ((a1, a2, a3, a4) : Bool × Bool × Bool × Bool) = (b1, b2, b3, b4) := by
  subst h1 h2 h3 h4; rfl

private lemma block_pattern_diag_or_le_five_row (B : Finset (Bool × Bool × Bool × Bool))
    (h86 : ∀ x ∈ B, ∀ y ∈ B, ¬ (x.1 ≠ y.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 ≠ y.2.2.2))
    (h68 : ∀ x ∈ B, ∀ y ∈ B, ¬ (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2.1 ≠ y.2.2.1))
    (p q : Bool × Bool × Bool × Bool) (hpB : p ∈ B) (hqB : q ∈ B)
    (hr : p.1 = q.1) (hc : p.2.2.1 ≠ q.2.2.1) : B.card ≤ 5 := by
  have hrow_a2 : ∀ x ∈ B, x.1 = p.1 → x.2.1 = p.2.1 := by
    intro x hx hxr
    by_cases hxc : x.2.2.1 = p.2.2.1
    · by_contra hne
      have hpq2 : p.2.1 = q.2.1 := by by_contra h; exact h68 p hpB q hqB ⟨hr, h, hc⟩
      exact h68 x hx q hqB ⟨hxr.trans hr, hpq2 ▸ hne, hxc.symm ▸ hc⟩
    · by_contra hne; exact h68 x hx p hpB ⟨hxr, hne, hxc⟩
  let B0 := B.filter (fun x => x.1 = p.1)
  let B1 := B.filter (fun x => x.1 ≠ p.1)
  have hBsplit : B.card = B0.card + B1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [B0, B1, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro x hx0 hx1
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
  by_cases hB1 : B1.Nonempty
  · obtain ⟨r, hrB1⟩ := hB1
    have hrB : r ∈ B := (Finset.mem_filter.mp hrB1).1
    have hr1 : r.1 ≠ p.1 := (Finset.mem_filter.mp hrB1).2
    by_cases hB1_other : ∃ r' ∈ B1, r'.2.2.1 ≠ r.2.2.1
    · obtain ⟨r', hr'B1, hr'c⟩ := hB1_other
      have hr'B : r' ∈ B := (Finset.mem_filter.mp hr'B1).1
      have hr'1 : r'.1 ≠ p.1 := (Finset.mem_filter.mp hr'B1).2
      have hrr'1 : r.1 = r'.1 := bool_eq_of_ne_ne hr1 hr'1
      have hB0le2 : B0.card ≤ 2 := by
        refine le_trans (Finset.card_le_card (show B0 ⊆ {(p.1, p.2.1, r.2.2.1, r.2.2.2), (p.1, p.2.1, r'.2.2.1, r'.2.2.2)} from ?_)) (card_pair_le _ _)
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxB, hx1⟩
        have ha2 := hrow_a2 x hxB hx1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxc : x.2.2.1 = r.2.2.1
        · left
          have hb2 : x.2.2.2 = r.2.2.2 := by by_contra h; exact h86 x hxB r hrB ⟨hx1.symm ▸ hr1.symm, hxc, h⟩
          exact quad_ext hx1 ha2 hxc hb2
        · right
          have hxc' : x.2.2.1 = r'.2.2.1 := bool_eq_of_ne_ne hxc hr'c
          have hb2 : x.2.2.2 = r'.2.2.2 := by by_contra h; exact h86 x hxB r' hr'B ⟨hx1.symm ▸ hr'1.symm, hxc', h⟩
          exact quad_ext hx1 ha2 hxc' hb2
      have hB1le2 : B1.card ≤ 2 := by
        refine le_trans (Finset.card_le_card (show B1 ⊆ {(r.1, r.2.1, p.2.2.1, p.2.2.2), (r.1, r.2.1, q.2.2.1, q.2.2.2)} from ?_)) (card_pair_le _ _)
        intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyB, hy1ne⟩
        have hy1 : y.1 = r.1 := bool_eq_of_ne_ne hy1ne hr1
        have hya2 : y.2.1 = r.2.1 := by
          by_cases hyc : y.2.2.1 = r.2.2.1
          · by_contra h
            have hrr'2 : r.2.1 = r'.2.1 := by by_contra h'; exact h68 r hrB r' hr'B ⟨hrr'1, h', hr'c.symm⟩
            exact h68 y hyB r' hr'B ⟨hy1.trans hrr'1, hrr'2 ▸ h, hyc.symm ▸ hr'c.symm⟩
          · by_contra h; exact h68 y hyB r hrB ⟨hy1, h, hyc⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hyc : y.2.2.1 = p.2.2.1
        · left
          have hb2 : y.2.2.2 = p.2.2.2 := by by_contra h; exact h86 y hyB p hpB ⟨hy1ne, hyc, h⟩
          exact quad_ext hy1 hya2 hyc hb2
        · right
          have hyc' : y.2.2.1 = q.2.2.1 := bool_eq_of_ne_ne hyc hc.symm
          have hb2 : y.2.2.2 = q.2.2.2 := by by_contra h; exact h86 y hyB q hqB ⟨hr ▸ hy1ne, hyc', h⟩
          exact quad_ext hy1 hya2 hyc' hb2
      omega
    · push Not at hB1_other
      have hB0le3 : B0.card ≤ 3 := by
        refine le_trans (Finset.card_le_card (show B0 ⊆
          {(p.1, p.2.1, r.2.2.1, r.2.2.2), (p.1, p.2.1, !r.2.2.1, false), (p.1, p.2.1, !r.2.2.1, true)} from ?_)) (card_triple_le _ _ _)
        intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxB, hx1⟩
        have ha2 := hrow_a2 x hxB hx1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxc : x.2.2.1 = r.2.2.1
        · left
          have hb2 : x.2.2.2 = r.2.2.2 := by by_contra h; exact h86 x hxB r hrB ⟨hx1.symm ▸ hr1.symm, hxc, h⟩
          exact quad_ext hx1 ha2 hxc hb2
        · have hxc' : x.2.2.1 = !r.2.2.1 := bool_eq_not_of_ne hxc
          cases hx4 : x.2.2.2
          · right; left; exact quad_ext hx1 ha2 hxc' hx4
          · right; right; exact quad_ext hx1 ha2 hxc' hx4
      have hB1le2 : B1.card ≤ 2 := by
        refine le_trans (Finset.card_le_card (show B1 ⊆
          {(r.1, false, r.2.2.1, r.2.2.2), (r.1, true, r.2.2.1, r.2.2.2)} from ?_)) (card_pair_le _ _)
        intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyB, hy1ne⟩
        have hy1 : y.1 = r.1 := bool_eq_of_ne_ne hy1ne hr1
        have hyc : y.2.2.1 = r.2.2.1 := hB1_other y (Finset.mem_filter.mpr ⟨hyB, hy1ne⟩)
        have hyb2 : y.2.2.2 = r.2.2.2 := by
          by_cases hpr : p.2.2.1 = r.2.2.1
          · have h1 : y.2.2.2 = p.2.2.2 := by by_contra h; exact h86 y hyB p hpB ⟨hy1ne, hyc.trans hpr.symm, h⟩
            have h2 : r.2.2.2 = p.2.2.2 := by by_contra h; exact h86 r hrB p hpB ⟨hr1, hpr.symm, h⟩
            exact h1.trans h2.symm
          · have hqr : q.2.2.1 = r.2.2.1 := bool_eq_of_ne_ne hc.symm (Ne.symm hpr)
            have h1 : y.2.2.2 = q.2.2.2 := by by_contra h; exact h86 y hyB q hqB ⟨hr ▸ hy1ne, hyc.trans hqr.symm, h⟩
            have h2 : r.2.2.2 = q.2.2.2 := by by_contra h; exact h86 r hrB q hqB ⟨hr ▸ hr1, hqr.symm, h⟩
            exact h1.trans h2.symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hy2 : y.2.1
        · left; exact quad_ext hy1 hy2 hyc hyb2
        · right; exact quad_ext hy1 hy2 hyc hyb2
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB1
    have hB0le4 : B0.card ≤ 4 := by
      refine le_trans (Finset.card_le_card (show B0 ⊆
        {(p.1, p.2.1, false, false), (p.1, p.2.1, false, true), (p.1, p.2.1, true, false), (p.1, p.2.1, true, true)} from ?_)) (card_quad_le _ _ _ _)
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxB, hx1⟩
      have ha2 := hrow_a2 x hxB hx1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      cases hx3 : x.2.2.1 <;> cases hx4 : x.2.2.2
      · left; exact quad_ext hx1 ha2 hx3 hx4
      · right; left; exact quad_ext hx1 ha2 hx3 hx4
      · right; right; left; exact quad_ext hx1 ha2 hx3 hx4
      · right; right; right; exact quad_ext hx1 ha2 hx3 hx4
    rw [hB1, Finset.card_empty] at hBsplit; omega

private lemma block_pattern_diag_or_le_five (B : Finset (Bool × Bool × Bool × Bool))
    (h86 : ∀ x ∈ B, ∀ y ∈ B, ¬ (x.1 ≠ y.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 ≠ y.2.2.2))
    (h68 : ∀ x ∈ B, ∀ y ∈ B, ¬ (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2.1 ≠ y.2.2.1)) :
    (∀ x ∈ B, x.1 = x.2.2.1) ∨ (∀ x ∈ B, x.1 ≠ x.2.2.1) ∨ B.card ≤ 5 := by
  by_cases h0 : ∀ x ∈ B, x.1 = x.2.2.1
  · exact Or.inl h0
  by_cases h1 : ∀ x ∈ B, x.1 ≠ x.2.2.1
  · exact Or.inr (Or.inl h1)
  right; right
  push Not at h0 h1
  obtain ⟨p, hpB, hpne⟩ := h0
  obtain ⟨q, hqB, hqeq⟩ := h1
  have hcases : (p.1 = q.1 ∧ p.2.2.1 ≠ q.2.2.1) ∨ (p.1 ≠ q.1 ∧ p.2.2.1 = q.2.2.1) := by
    revert hpne hqeq
    generalize p.1 = a; generalize p.2.2.1 = b; generalize q.1 = c; generalize q.2.2.1 = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rcases hcases with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · exact block_pattern_diag_or_le_five_row B h86 h68 p q hpB hqB hr hc
  · -- Swap (a1, a2) ↔ (b1, b2) and call block_pattern_diag_or_le_five_row!
    let sw : (Bool × Bool × Bool × Bool) → (Bool × Bool × Bool × Bool) :=
      fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1)
    have hsw_inj : Function.Injective sw := by
      intro ⟨a1,a2,b1,b2⟩ ⟨c1,c2,d1,d2⟩ h
      simp only [sw, Prod.mk.injEq] at h
      exact quad_ext h.2.2.1 h.2.2.2 h.1 h.2.1
    rw [← Finset.card_image_of_injective B hsw_inj]
    refine block_pattern_diag_or_le_five_row (B.image sw) ?_ ?_ (sw p) (sw q)
      (Finset.mem_image_of_mem sw hpB) (Finset.mem_image_of_mem sw hqB) hc hr
    · intro x hx y hy ⟨h1, h2, h3⟩
      rw [Finset.mem_image] at hx hy; obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
      exact h68 x0 hx0 y0 hy0 ⟨h2, h3, h1⟩
    · intro x hx y hy ⟨h1, h2, h3⟩
      rw [Finset.mem_image] at hx hy; obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
      exact h86 x0 hx0 y0 hy0 ⟨h3, h1, h2⟩

/- ### Bridge C₁₆ lemmas: a vertex w ∈ S bridging opposite halves of L₄ˢ forces C₁₆ when |M| ≥ 14 -/

private lemma bridge_c16_2_2 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : EdgeMooreTree G)
    (s : Bool) (w : V) (hw : ∀ t : TreeIdx, w ≠ M.T t)
    (x2 x3 x4 y2 y3 y4 : Bool) (q0 q1 : Leaf) (hq : q0.1 ≠ q1.1)
    (hwx : G.Adj w (M.T (.l4 s false x2 x3 x4)))
    (hwy : G.Adj w (M.T (.l4 s true y2 y3 y4)))
    (hm0 : G.Adj (M.T (.l4 s false x2 x3 (!x4))) (M.T (l4Idx (!s) q0)))
    (hm1 : G.Adj (M.T (.l4 s true y2 y3 (!y4))) (M.T (l4Idx (!s) q1))) : False := by
  rcases q0 with ⟨c1, c2, c3, c4⟩
  rcases q1 with ⟨d1, d2, d3, d4⟩
  dsimp at hq
  have hTinj := tree_injective hgirth M
  have hsne : s ≠ (!s) := by cases s <;> decide
  have hxne : x4 ≠ !x4 := by cases x4 <;> decide
  have hyne : y4 ≠ !y4 := by cases y4 <;> decide
  let seq : Fin 16 → V := ![
    M.T (.l4 (!s) c1 c2 c3 c4),
    M.T (.l3 (!s) c1 c2 c3),
    M.T (.l2 (!s) c1 c2),
    M.T (.l1 (!s) c1),
    M.T (.root (!s)),
    M.T (.l1 (!s) d1),
    M.T (.l2 (!s) d1 d2),
    M.T (.l3 (!s) d1 d2 d3),
    M.T (.l4 (!s) d1 d2 d3 d4),
    M.T (.l4 s true y2 y3 (!y4)),
    M.T (.l3 s true y2 y3),
    M.T (.l4 s true y2 y3 y4),
    w,
    M.T (.l4 s false x2 x3 x4),
    M.T (.l3 s false x2 x3),
    M.T (.l4 s false x2 x3 (!x4))
  ]
  have hinj : Function.Injective seq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
      first
      | exact absurd hij (hw _) | exact absurd hij.symm (hw _)
      | exact absurd (hTinj hij) (by simp [hsne, Ne.symm hsne, hq, Ne.symm hq, hxne, Ne.symm hxne, hyne, Ne.symm hyne])
  refine hno16 (polygon_copy G (by omega) seq hinj ?_)
  intro i; fin_cases i
  · exact (M.adj_l4 (!s) c1 c2 c3 c4).symm
  · exact (M.adj_l3 (!s) c1 c2 c3).symm
  · exact (M.adj_l2 (!s) c1 c2).symm
  · exact (M.adj_l1 (!s) c1).symm
  · exact M.adj_l1 (!s) d1
  · exact M.adj_l2 (!s) d1 d2
  · exact M.adj_l3 (!s) d1 d2 d3
  · exact M.adj_l4 (!s) d1 d2 d3 d4
  · exact hm1.symm
  · exact (M.adj_l4 s true y2 y3 (!y4)).symm
  · exact M.adj_l4 s true y2 y3 y4
  · exact hwy.symm
  · exact hwx
  · exact (M.adj_l4 s false x2 x3 x4).symm
  · exact M.adj_l4 s false x2 x3 (!x4)
  · exact hm0

private lemma bridge_c16_0_4 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : EdgeMooreTree G)
    (s : Bool) (w : V) (hw : ∀ t : TreeIdx, w ≠ M.T t)
    (x2 x3 x4 y2 y3 y4 : Bool) (q0 q1 : Leaf) (hq : q0.1 ≠ q1.1)
    (hwx : G.Adj w (M.T (.l4 s false x2 x3 x4)))
    (hwy : G.Adj w (M.T (.l4 s true y2 y3 y4)))
    (hm0 : G.Adj (M.T (.l4 s false x2 x3 x4)) (M.T (l4Idx (!s) q0)))
    (hm1 : G.Adj (M.T (.l4 s true y2 (!y3) false)) (M.T (l4Idx (!s) q1))) : False := by
  rcases q0 with ⟨c1, c2, c3, c4⟩
  rcases q1 with ⟨d1, d2, d3, d4⟩
  dsimp at hq
  have hTinj := tree_injective hgirth M
  have hsne : s ≠ (!s) := by cases s <;> decide
  have hy3ne : y3 ≠ !y3 := by cases y3 <;> decide
  let seq : Fin 16 → V := ![
    M.T (.l4 (!s) c1 c2 c3 c4),
    M.T (.l3 (!s) c1 c2 c3),
    M.T (.l2 (!s) c1 c2),
    M.T (.l1 (!s) c1),
    M.T (.root (!s)),
    M.T (.l1 (!s) d1),
    M.T (.l2 (!s) d1 d2),
    M.T (.l3 (!s) d1 d2 d3),
    M.T (.l4 (!s) d1 d2 d3 d4),
    M.T (.l4 s true y2 (!y3) false),
    M.T (.l3 s true y2 (!y3)),
    M.T (.l2 s true y2),
    M.T (.l3 s true y2 y3),
    M.T (.l4 s true y2 y3 y4),
    w,
    M.T (.l4 s false x2 x3 x4)
  ]
  have hinj : Function.Injective seq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
      first
      | exact absurd hij (hw _) | exact absurd hij.symm (hw _)
      | exact absurd (hTinj hij) (by simp [hsne, Ne.symm hsne, hq, Ne.symm hq, hy3ne, Ne.symm hy3ne])
  refine hno16 (polygon_copy G (by omega) seq hinj ?_)
  intro i; fin_cases i
  · exact (M.adj_l4 (!s) c1 c2 c3 c4).symm
  · exact (M.adj_l3 (!s) c1 c2 c3).symm
  · exact (M.adj_l2 (!s) c1 c2).symm
  · exact (M.adj_l1 (!s) c1).symm
  · exact M.adj_l1 (!s) d1
  · exact M.adj_l2 (!s) d1 d2
  · exact M.adj_l3 (!s) d1 d2 d3
  · exact M.adj_l4 (!s) d1 d2 d3 d4
  · exact hm1.symm
  · exact (M.adj_l4 s true y2 (!y3) false).symm
  · exact (M.adj_l3 s true y2 (!y3)).symm
  · exact M.adj_l3 s true y2 y3
  · exact M.adj_l4 s true y2 y3 y4
  · exact hwy.symm
  · exact hwx
  · exact hm0

private lemma bridge_c16_4_0 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : EdgeMooreTree G)
    (s : Bool) (w : V) (hw : ∀ t : TreeIdx, w ≠ M.T t)
    (x2 x3 x4 y2 y3 y4 : Bool) (q0 q1 : Leaf) (hq : q0.1 ≠ q1.1)
    (hwx : G.Adj w (M.T (.l4 s false x2 x3 x4)))
    (hwy : G.Adj w (M.T (.l4 s true y2 y3 y4)))
    (hm0 : G.Adj (M.T (.l4 s false x2 (!x3) false)) (M.T (l4Idx (!s) q0)))
    (hm1 : G.Adj (M.T (.l4 s true y2 y3 y4)) (M.T (l4Idx (!s) q1))) : False := by
  rcases q0 with ⟨c1, c2, c3, c4⟩
  rcases q1 with ⟨d1, d2, d3, d4⟩
  dsimp at hq
  have hTinj := tree_injective hgirth M
  have hsne : s ≠ (!s) := by cases s <;> decide
  have hx3ne : x3 ≠ !x3 := by cases x3 <;> decide
  let seq : Fin 16 → V := ![
    M.T (.l4 (!s) c1 c2 c3 c4),
    M.T (.l3 (!s) c1 c2 c3),
    M.T (.l2 (!s) c1 c2),
    M.T (.l1 (!s) c1),
    M.T (.root (!s)),
    M.T (.l1 (!s) d1),
    M.T (.l2 (!s) d1 d2),
    M.T (.l3 (!s) d1 d2 d3),
    M.T (.l4 (!s) d1 d2 d3 d4),
    M.T (.l4 s true y2 y3 y4),
    w,
    M.T (.l4 s false x2 x3 x4),
    M.T (.l3 s false x2 x3),
    M.T (.l2 s false x2),
    M.T (.l3 s false x2 (!x3)),
    M.T (.l4 s false x2 (!x3) false)
  ]
  have hinj : Function.Injective seq := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [seq] at hij ⊢ <;>
      first
      | exact absurd hij (hw _) | exact absurd hij.symm (hw _)
      | exact absurd (hTinj hij) (by simp [hsne, Ne.symm hsne, hq, Ne.symm hq, hx3ne, Ne.symm hx3ne])
  refine hno16 (polygon_copy G (by omega) seq hinj ?_)
  intro i; fin_cases i
  · exact (M.adj_l4 (!s) c1 c2 c3 c4).symm
  · exact (M.adj_l3 (!s) c1 c2 c3).symm
  · exact (M.adj_l2 (!s) c1 c2).symm
  · exact (M.adj_l1 (!s) c1).symm
  · exact M.adj_l1 (!s) d1
  · exact M.adj_l2 (!s) d1 d2
  · exact M.adj_l3 (!s) d1 d2 d3
  · exact M.adj_l4 (!s) d1 d2 d3 d4
  · exact hm1.symm
  · exact hwy.symm
  · exact hwx
  · exact (M.adj_l4 s false x2 x3 x4).symm
  · exact (M.adj_l3 s false x2 x3).symm
  · exact M.adj_l3 s false x2 (!x3)
  · exact M.adj_l4 s false x2 (!x3) false
  · exact hm0

-- Combining the 3 disjoint pairs: in a diagonal matching of size ≥ 14, no w ∈ S can bridge opposite halves of L₄ˢ.
private lemma no_bridge_of_diag_ge_14 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : EdgeMooreTree G)
    (s : Bool) (w : V) (hw : ∀ t : TreeIdx, w ≠ M.T t)
    (Ms : Finset (Leaf × Leaf))
    (hMs_adj : ∀ p ∈ Ms, G.Adj (M.T (l4Idx s p.1)) (M.T (l4Idx (!s) p.2)))
    (hMs_diag : ∀ p ∈ Ms, ∀ q ∈ Ms, p.1.1 ≠ q.1.1 → p.2.1 ≠ q.2.1)
    (hMs_card : 14 ≤ (Ms.image Prod.fst).card)
    (x y : Leaf) (hx1 : x.1 = false) (hy1 : y.1 = true)
    (hwx : G.Adj w (M.T (l4Idx s x))) (hwy : G.Adj w (M.T (l4Idx s y))) : False := by
  rcases x with ⟨x1, x2, x3, x4⟩
  rcases y with ⟨y1, y2, y3, y4⟩
  dsimp at hx1 hy1; subst hx1 hy1
  let Mu := Ms.image Prod.fst
  -- 3 pairwise disjoint pairs in Leaf = Bool^4:
  let a1 : Leaf := (false, x2, x3, !x4)
  let b1 : Leaf := (true, y2, y3, !y4)
  let a2 : Leaf := (false, x2, x3, x4)
  let b2 : Leaf := (true, y2, !y3, false)
  let a3 : Leaf := (false, x2, !x3, false)
  let b3 : Leaf := (true, y2, y3, y4)
  -- Since Mu.card ≥ 14 and Fintype.card Leaf = 16, (univ  Mu).card ≤ 2!
  -- At least one of the 3 disjoint pairs {a1, b1}, {a2, b2}, {a3, b3} must be contained in Mu!
  have hcard_miss : (Finset.univ \ Mu).card ≤ 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]
    have h16 : Fintype.card Leaf = 16 := by simp [Leaf, Fintype.card_prod]
    have hMu14 : 14 ≤ Mu.card := hMs_card
    omega
  have hhit : (a1 ∈ Mu ∧ b1 ∈ Mu) ∨ (a2 ∈ Mu ∧ b2 ∈ Mu) ∨ (a3 ∈ Mu ∧ b3 ∈ Mu) := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h1, h2, h3⟩
    have hm1 : ∃ z ∈ ({a1, b1} : Finset Leaf), z ∈ Finset.univ \ Mu := by
      by_cases ha : a1 ∈ Mu
      · exact ⟨b1, by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1 ha⟩⟩
      · exact ⟨a1, by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hm2 : ∃ z ∈ ({a2, b2} : Finset Leaf), z ∈ Finset.univ \ Mu := by
      by_cases ha : a2 ∈ Mu
      · exact ⟨b2, by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2 ha⟩⟩
      · exact ⟨a2, by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hm3 : ∃ z ∈ ({a3, b3} : Finset Leaf), z ∈ Finset.univ \ Mu := by
      by_cases ha : a3 ∈ Mu
      · exact ⟨b3, by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3 ha⟩⟩
      · exact ⟨a3, by simp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩
    obtain ⟨z1, hz1, hz1m⟩ := hm1
    obtain ⟨z2, hz2, hz2m⟩ := hm2
    obtain ⟨z3, hz3, hz3m⟩ := hm3
    have h12 : z1 ≠ z2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;>
        simp [a1, b1, a2, b2] <;> (try cases x4 <;> decide) <;> (try cases y3 <;> decide)
    have h13 : z1 ≠ z3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz3
      rcases hz1 with rfl | rfl <;> rcases hz3 with rfl | rfl <;>
        simp [a1, b1, a3, b3] <;> (try cases x3 <;> decide) <;> (try cases y4 <;> decide)
    have h23 : z2 ≠ z3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 hz3
      rcases hz2 with rfl | rfl <;> rcases hz3 with rfl | rfl <;>
        simp [a2, b2, a3, b3] <;> (try cases x3 <;> decide) <;> (try cases y3 <;> decide)
    have hsub : ({z1, z2, z3} : Finset Leaf) ⊆ Finset.univ \ Mu := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3card : ({z1, z2, z3} : Finset Leaf).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have := Finset.card_le_card hsub
    omega
  rcases hhit with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Finset.mem_image] at ha hb
    obtain ⟨⟨_, q0⟩, hp0, rfl⟩ := ha
    obtain ⟨⟨_, q1⟩, hp1, rfl⟩ := hb
    exact bridge_c16_2_2 hgirth hno16 M s w hw x2 x3 x4 y2 y3 y4 q0 q1
      (hMs_diag _ hp0 _ hp1 (by simp)) hwx hwy (hMs_adj _ hp0) (hMs_adj _ hp1)
  · rw [Finset.mem_image] at ha hb
    obtain ⟨⟨_, q0⟩, hp0, rfl⟩ := ha
    obtain ⟨⟨_, q1⟩, hp1, rfl⟩ := hb
    exact bridge_c16_0_4 hgirth hno16 M s w hw x2 x3 x4 y2 y3 y4 q0 q1
      (hMs_diag _ hp0 _ hp1 (by simp)) hwx hwy (hMs_adj _ hp0) (hMs_adj _ hp1)
  · rw [Finset.mem_image] at ha hb
    obtain ⟨⟨_, q0⟩, hp0, rfl⟩ := ha
    obtain ⟨⟨_, q1⟩, hp1, rfl⟩ := hb
    exact bridge_c16_4_0 hgirth hno16 M s w hw x2 x3 x4 y2 y3 y4 q0 q1
      (hMs_diag _ hp0 _ hp1 (by simp)) hwx hwy (hMs_adj _ hp0) (hMs_adj _ hp1)

/- ### Master contradiction: girth ≥ 10 ∧ ¬ C₁₆ ⇒ 75 ≤ n -/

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

private lemma eL4S_add_two_M_eq_64 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G) (M : EdgeMooreTree G) :
    let B4 : Finset V := Finset.univ.image M.T
    let S : Finset V := Finset.univ \ B4
    let L4 : Finset V := (Finset.univ : Finset (Bool × Leaf)).image (fun p => M.T (l4Idx p.1 p.2))
    let M_edges : Finset (Leaf × Leaf) :=
      Finset.univ.filter (fun p => G.Adj (M.T (l4Idx false p.1)) (M.T (l4Idx true p.2)))
    (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) + 2 * M_edges.card = 64 := by
  intro B4 S L4 M_edges
  have hTinj := tree_injective hgirth M
  have hL4_inj : Function.Injective (fun p : Bool × Leaf => M.T (l4Idx p.1 p.2)) := by
    intro ⟨s1, a1⟩ ⟨s2, a2⟩ h
    have ht := hTinj h
    rcases a1 with ⟨x1,x2,x3,x4⟩; rcases a2 with ⟨y1,y2,y3,y4⟩
    simp [l4Idx] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hsum_L4 : (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) =
      ∑ p : Bool × Leaf, ((G.neighborFinset (M.T (l4Idx p.1 p.2))) ∩ S).card := by
    dsimp only [L4]; rw [Finset.sum_image (fun x _ y _ h => hL4_inj h)]
  have hM_u : M_edges.card = ∑ a : Leaf, (Finset.univ.filter (fun b : Leaf => G.Adj (M.T (l4Idx false a)) (M.T (l4Idx true b)))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
  have hM_v : M_edges.card = ∑ b : Leaf, (Finset.univ.filter (fun a : Leaf => G.Adj (M.T (l4Idx true b)) (M.T (l4Idx false a)))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => by simp [adj_comm]
  have h2M : 2 * M_edges.card =
      ∑ p : Bool × Leaf, (Finset.univ.filter (fun q : Leaf => G.Adj (M.T (l4Idx p.1 p.2)) (M.T (l4Idx (!p.1) q)))).card := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false]
    rw [← hM_u, ← hM_v]; omega
  rw [hsum_L4, h2M, ← Finset.sum_add_distrib]
  have hterm : ∀ p : Bool × Leaf,
      ((G.neighborFinset (M.T (l4Idx p.1 p.2))) ∩ S).card +
      (Finset.univ.filter (fun q : Leaf => G.Adj (M.T (l4Idx p.1 p.2)) (M.T (l4Idx (!p.1) q)))).card = 2 := by
    intro ⟨s, a⟩
    rcases a with ⟨a1, a2, a3, a4⟩
    let v := M.T (.l4 s a1 a2 a3 a4)
    let par := M.T (.l3 s a1 a2 a3)
    let Nopp := (Finset.univ.filter (fun q : Leaf => G.Adj v (M.T (l4Idx (!s) q)))).image (fun q => M.T (l4Idx (!s) q))
    have hNopp_card : Nopp.card = (Finset.univ.filter (fun q : Leaf => G.Adj v (M.T (l4Idx (!s) q)))).card := by
      refine Finset.card_image_of_injective _ (fun q1 q2 h => ?_)
      have ht := hTinj h
      rcases q1 with ⟨c1,c2,c3,c4⟩; rcases q2 with ⟨d1,d2,d3,d4⟩
      simp [l4Idx] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl⟩; rfl
    have hpart : G.neighborFinset v = ((G.neighborFinset v) ∩ S) ∪ Nopp ∪ {par} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, mem_neighborFinset, Nopp,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hvz
        by_cases hzB : z ∈ B4
        · rw [Finset.mem_image] at hzB
          obtain ⟨t, _, rfl⟩ := hzB
          rcases leaf_adj_in_tree hgirth M s a1 a2 a3 a4 t hvz with rfl | ⟨b1, b2, b3, b4, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨(b1, b2, b3, b4), hvz, rfl⟩)
        · exact Or.inl (Or.inl ⟨hvz, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzB⟩⟩)
      · rintro ((⟨hvz, _⟩ | ⟨q, hvq, rfl⟩) | rfl)
        · exact hvz
        · exact hvq
        · exact (M.adj_l4 s a1 a2 a3 a4).symm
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
        exact absurd (hTinj hq) (by simp [l4Idx])
    have h3 := hdeg v
    rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, hNopp_card] at h3
    change ((G.neighborFinset v) ∩ S).card + (Finset.univ.filter (fun q : Leaf => G.Adj v (M.T (l4Idx (!s) q)))).card = 2
    omega
  rw [Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h32 : Fintype.card (Bool × Leaf) = 32 := by simp [Leaf, Fintype.card_prod]
  omega

private lemma card_filter_bool_split {α : Type*} [DecidableEq α] (s : Finset (Bool × α)) :
    s.card = (s.filter (fun p => p.1 = false)).card + (s.filter (fun p => p.1 = true)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; cases p.1 <;> simp
  · rw [Finset.disjoint_left]; intro p h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; cases h2'

private theorem card_ge_75_of_girth10_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (u0 : V) : 75 ≤ Fintype.card V := by
  by_contra hlt
  have hle74 : Fintype.card V ≤ 74 := by omega
  -- Pick a neighbor v0 of u0 and build the 62-vertex depth-4 edge Moore tree M
  have hne_nb : (G.neighborFinset u0).Nonempty :=
    Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hdeg u0]; omega)
  obtain ⟨v0, hv0⟩ := hne_nb
  let M := buildEdgeMooreTree G hdeg u0 v0 ((mem_neighborFinset G u0 v0).mp hv0)
  have hTinj := tree_injective hgirth M
  let B4 : Finset V := Finset.univ.image M.T
  have hB4_card : B4.card = 62 := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, card_TreeIdx]
  let S : Finset V := Finset.univ \ B4
  have hS_card : S.card ≤ 12 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hB4_card]
    omega
  -- Direct edges M_edges ⊆ Leaf × Leaf between L4u (side false) and L4v (side true)
  let M_edges : Finset (Leaf × Leaf) :=
    Finset.univ.filter (fun p => G.Adj (M.T (l4Idx false p.1)) (M.T (l4Idx true p.2)))
  let L4 : Finset V := (Finset.univ : Finset (Bool × Leaf)).image (fun p => M.T (l4Idx p.1 p.2))
  have hL4_inj : Function.Injective (fun p : Bool × Leaf => M.T (l4Idx p.1 p.2)) := by
    intro ⟨s1, a1⟩ ⟨s2, a2⟩ h
    have ht := hTinj h
    rcases a1 with ⟨x1,x2,x3,x4⟩; rcases a2 with ⟨y1,y2,y3,y4⟩
    simp [l4Idx] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  let eL4S : ℕ := ∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card
  have heL4S_eq : eL4S + 2 * M_edges.card = 64 := eL4S_add_two_M_eq_64 G hdeg hgirth M
  -- Double count eL4S from the S side: eL4S = ∑ w ∈ S, ((neighborFinset w) ∩ L4).card ≤ 3 * S.card
  have heL4S_eq_S : eL4S = ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card :=
    sum_inter_card_comm G L4 S
  have heL4S_le : eL4S ≤ 3 * S.card := by
    rw [heL4S_eq_S]
    calc ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card
        ≤ ∑ w ∈ S, (G.neighborFinset w).card :=
          Finset.sum_le_sum fun w _ => Finset.card_le_card Finset.inter_subset_left
      _ = ∑ w ∈ S, 3 := Finset.sum_congr rfl fun w _ => by rw [card_neighborFinset_eq_degree, hdeg w]
      _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_ge14 : 14 ≤ M_edges.card := by omega
  -- Active 4×4 blocks B of M_edges
  let B : Finset (Bool × Bool × Bool × Bool) :=
    M_edges.image (fun p => (p.1.1, p.1.2.1, p.2.1, p.2.2.1))
  have hM_le_2B : M_edges.card ≤ 2 * B.card := by
    -- Map p ∈ M_edges ↦ ((p.1.1, p.1.2.1, p.2.1, p.2.2.1), p.1.2.2.1) ∈ B ×ˢ univ_Bool (injective by block_a3_ne!)
    let f : Leaf × Leaf → (Bool × Bool × Bool × Bool) × Bool :=
      fun p => ((p.1.1, p.1.2.1, p.2.1, p.2.2.1), p.1.2.2.1)
    have hcard_prod : (B ×ˢ (Finset.univ : Finset Bool)).card = 2 * B.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    · intro p hp q hq hfg
      rw [Finset.mem_coe] at hp hq
      have hpA := (Finset.mem_filter.mp hp).2
      have hqA := (Finset.mem_filter.mp hq).2
      dsimp only [f] at hfg
      have h1 := congrArg (fun x => x.1.1) hfg
      have h2 := congrArg (fun x => x.1.2.1) hfg
      have h3 := congrArg (fun x => x.1.2.2.1) hfg
      have h4 := congrArg (fun x => x.1.2.2.2) hfg
      have h5 := congrArg Prod.snd hfg
      obtain ⟨ha, hb⟩ := block_a3_ne hgirth M p.1 q.1 p.2 q.2 hpA hqA h1 h2 h5 h3 h4
      exact Prod.ext ha hb
  have hB86 : ∀ x ∈ B, ∀ y ∈ B, ¬ (x.1 ≠ y.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 ≠ y.2.2.2) := by
    intro x hx y hy ⟨h1, h2, h3⟩
    rw [Finset.mem_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    exact no_8_6_pair hgirth hno16 M false p.1 q.1 p.2 q.2
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h1 h2 h3
  have hB68 : ∀ x ∈ B, ∀ y ∈ B, ¬ (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2.1 ≠ y.2.2.1) := by
    intro x hx y hy ⟨h1, h2, h3⟩
    rw [Finset.mem_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    exact no_8_6_pair hgirth hno16 M true p.2 q.2 p.1 q.1
      ((Finset.mem_filter.mp hp).2).symm ((Finset.mem_filter.mp hq).2).symm h3 h1 h2
  have hdiag : (∀ p ∈ M_edges, p.1.1 = p.2.1) ∨ (∀ p ∈ M_edges, p.1.1 ≠ p.2.1) := by
    rcases block_pattern_diag_or_le_five B hB86 hB68 with h0 | h1 | hle5
    · left; intro p hp; exact h0 _ (Finset.mem_image_of_mem _ hp)
    · right; intro p hp; exact h1 _ (Finset.mem_image_of_mem _ hp)
    · omega
  -- In BOTH diagonal cases, M_edges is a matching (every leaf has deg_M ≤ 1), so M_edges.card ≤ 16!
  have hM_diag_u : ∀ p ∈ M_edges, ∀ q ∈ M_edges, p.1.1 = q.1.1 → p.2.1 = q.2.1 := by
    intro p hp q hq h
    rcases hdiag with hd | hd
    · rw [← hd p hp, ← hd q hq, h]
    · exact bool_quad_eq (hd p hp) (hd q hq) h
  have hM_diag_v : ∀ p ∈ M_edges, ∀ q ∈ M_edges, p.2.1 = q.2.1 → p.1.1 = q.1.1 := by
    intro p hp q hq h
    rcases hdiag with hd | hd
    · rw [hd p hp, hd q hq, h]
    · exact bool_quad_eq (hd p hp).symm (hd q hq).symm h
  have hM_inj_u : Set.InjOn Prod.fst (M_edges : Set (Leaf × Leaf)) := by
    intro p hp q hq h1
    rw [Finset.mem_coe] at hp hq
    have h2 : p.2.1 = q.2.1 := hM_diag_u p hp q hq (congrArg Prod.fst h1)
    have hne : ∀ t : TreeIdx, t.side = true → t.depth ≤ 3 → M.T (l4Idx false p.1) ≠ M.T t :=
      fun t _ htd h => by have := hTinj h; cases t <;> simp [l4Idx, TreeIdx.depth] at this htd
    have hpeq := at_most_one_nb_in_half hgirth M true p.2.1 (M.T (l4Idx false p.1)) hne p.2 q.2 rfl h2.symm
      (Finset.mem_filter.mp hp).2 (h1 ▸ (Finset.mem_filter.mp hq).2)
    exact Prod.ext h1 hpeq
  have hM_inj_v : Set.InjOn Prod.snd (M_edges : Set (Leaf × Leaf)) := by
    intro p hp q hq h2
    rw [Finset.mem_coe] at hp hq
    have h1 : p.1.1 = q.1.1 := hM_diag_v p hp q hq (congrArg Prod.fst h2)
    have hne : ∀ t : TreeIdx, t.side = false → t.depth ≤ 3 → M.T (l4Idx true p.2) ≠ M.T t :=
      fun t _ htd h => by have := hTinj h; cases t <;> simp [l4Idx, TreeIdx.depth] at this htd
    have hpeq := at_most_one_nb_in_half hgirth M false p.1.1 (M.T (l4Idx true p.2)) hne p.1 q.1 rfl h1.symm
      ((Finset.mem_filter.mp hp).2).symm (h2 ▸ ((Finset.mem_filter.mp hq).2).symm)
    exact Prod.ext hpeq h2
  have hMu_card : (M_edges.image Prod.fst).card = M_edges.card := Finset.card_image_of_injOn hM_inj_u
  have hMv_card : (M_edges.image Prod.snd).card = M_edges.card := Finset.card_image_of_injOn hM_inj_v
  have hM_le16 : M_edges.card ≤ 16 := by
    rw [← hMu_card]
    calc (M_edges.image Prod.fst).card ≤ (Finset.univ : Finset Leaf).card := Finset.card_le_univ _
      _ = 16 := by rw [Finset.card_univ]; simp [Leaf, Fintype.card_prod]
  -- Therefore eL4S = 64 - 2 * M_edges.card ≥ 32 > 24 ≥ 2 * S.card!
  -- So there exists w ∈ S with ((neighborFinset w) ∩ L4).card ≥ 3!
  have hex_w : ∃ w ∈ S, 3 ≤ ((G.neighborFinset w) ∩ L4).card := by
    by_contra hno
    push Not at hno
    have hle2 : eL4S ≤ 2 * S.card := by
      rw [heL4S_eq_S]
      calc ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card
          ≤ ∑ w ∈ S, 2 := Finset.sum_le_sum fun w hw => by have := hno w hw; omega
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨w, hwS, hw3⟩ := hex_w
  have hw_not_T : ∀ t : TreeIdx, w ≠ M.T t := fun t ht =>
    (Finset.mem_sdiff.mp hwS).2 (ht ▸ Finset.mem_image_of_mem M.T (Finset.mem_univ t))
  -- w has ≥ 3 neighbors in L4 = U0 ∪ U1 ∪ V0 ∪ V1, and at most 1 in each half!
  -- So EITHER w has 2 neighbors in L4u (one in U0, one in U1) OR 2 in L4v (one in V0, one in V1)!
  let Nw := (Finset.univ : Finset (Bool × Leaf)).filter (fun p => G.Adj w (M.T (l4Idx p.1 p.2)))
  have hNw_card : 3 ≤ Nw.card := by
    have hsub : (G.neighborFinset w) ∩ L4 ⊆ Nw.image (fun p => M.T (l4Idx p.1 p.2)) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzw, hzL⟩
      rw [Finset.mem_image] at hzL; obtain ⟨p, _, rfl⟩ := hzL
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_neighborFinset G w _).mp hzw⟩)
    calc 3 ≤ ((G.neighborFinset w) ∩ L4).card := hw3
      _ ≤ (Nw.image (fun p => M.T (l4Idx p.1 p.2))).card := Finset.card_le_card hsub
      _ ≤ Nw.card := Finset.card_image_le
  -- Every (s, b1) ∈ Bool × Bool has at most 1 element in Nw!
  have hNw_half : ∀ p ∈ Nw, ∀ q ∈ Nw, p.1 = q.1 → p.2.1 = q.2.1 → p = q := by
    intro ⟨s1, a1⟩ hp ⟨s2, a2⟩ hq hs hb1
    dsimp at hs hb1; subst hs
    have ha := at_most_one_nb_in_half hgirth M s1 a1.1 w (fun t _ _ => hw_not_T t) a1 a2 rfl hb1.symm
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    subst ha; rfl
  let Nwf := Nw.filter (fun p => p.1 = false)
  let Nwt := Nw.filter (fun p => p.1 = true)
  have hNw_split : Nw.card = Nwf.card + Nwt.card := card_filter_bool_split Nw
  have htwo : 2 ≤ Nwf.card ∨ 2 ≤ Nwt.card := by omega
  rcases htwo with h2f | h2t
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < Nwf.card)
    have hpNw := (Finset.mem_filter.mp hp).1; have hp1 := (Finset.mem_filter.mp hp).2
    have hqNw := (Finset.mem_filter.mp hq).1; have hq1 := (Finset.mem_filter.mp hq).2
    have hne_b1 : p.2.1 ≠ q.2.1 := fun hb => hpq (hNw_half p hpNw q hqNw (hp1.trans hq1.symm) hb)
    have hps : p.1 = false := hp1; have hqs : q.1 = false := hq1
    -- Order p, q so x.1 = false, y.1 = true
    have hex_xy : ∃ x y : Leaf, x.1 = false ∧ y.1 = true ∧
        G.Adj w (M.T (l4Idx false x)) ∧ G.Adj w (M.T (l4Idx false y)) := by
      cases hp2 : p.2.1 <;> cases hq2 : q.2.1
      · exact absurd (hp2.trans hq2.symm) hne_b1
      · exact ⟨p.2, q.2, hp2, hq2, hps ▸ (Finset.mem_filter.mp hpNw).2, hqs ▸ (Finset.mem_filter.mp hqNw).2⟩
      · exact ⟨q.2, p.2, hq2, hp2, hqs ▸ (Finset.mem_filter.mp hqNw).2, hps ▸ (Finset.mem_filter.mp hpNw).2⟩
      · exact absurd (hp2.trans hq2.symm) hne_b1
    obtain ⟨x, y, hx1, hy1, hwx, hwy⟩ := hex_xy
    exact no_bridge_of_diag_ge_14 hgirth hno16 M false w hw_not_T M_edges
      (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun r1 hr1 r2 hr2 hne h2 => hne (hM_diag_v r1 hr1 r2 hr2 h2))
      (by omega) x y hx1 hy1 hwx hwy
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < Nwt.card)
    have hpNw := (Finset.mem_filter.mp hp).1; have hp1 := (Finset.mem_filter.mp hp).2
    have hqNw := (Finset.mem_filter.mp hq).1; have hq1 := (Finset.mem_filter.mp hq).2
    have hne_b1 : p.2.1 ≠ q.2.1 := fun hb => hpq (hNw_half p hpNw q hqNw (hp1.trans hq1.symm) hb)
    have hps : p.1 = true := hp1; have hqs : q.1 = true := hq1
    have hex_xy : ∃ x y : Leaf, x.1 = false ∧ y.1 = true ∧
        G.Adj w (M.T (l4Idx true x)) ∧ G.Adj w (M.T (l4Idx true y)) := by
      cases hp2 : p.2.1 <;> cases hq2 : q.2.1
      · exact absurd (hp2.trans hq2.symm) hne_b1
      · exact ⟨p.2, q.2, hp2, hq2, hps ▸ (Finset.mem_filter.mp hpNw).2, hqs ▸ (Finset.mem_filter.mp hqNw).2⟩
      · exact ⟨q.2, p.2, hq2, hp2, hqs ▸ (Finset.mem_filter.mp hqNw).2, hps ▸ (Finset.mem_filter.mp hpNw).2⟩
      · exact absurd (hp2.trans hq2.symm) hne_b1
    obtain ⟨x, y, hx1, hy1, hwx, hwy⟩ := hex_xy
    let M_swap := M_edges.image Prod.swap
    have hMswap_fst : M_swap.image Prod.fst = M_edges.image Prod.snd := by
      dsimp only [M_swap]; rw [Finset.image_image]; rfl
    exact no_bridge_of_diag_ge_14 hgirth hno16 M true w hw_not_T M_swap
      (fun r hr => by rw [Finset.mem_image] at hr; obtain ⟨r0, hr0, rfl⟩ := hr; exact ((Finset.mem_filter.mp hr0).2).symm)
      (fun r1 hr1 r2 hr2 hne h2 => by
        rw [Finset.mem_image] at hr1 hr2
        obtain ⟨a1, ha1, rfl⟩ := hr1; obtain ⟨a2, ha2, rfl⟩ := hr2
        exact hne (hM_diag_u a1 ha1 a2 ha2 h2))
      (by rw [hMswap_fst, hMv_card]; omega) x y hx1 hy1 hwx hwy

end OMA.Proof_R1_H1_R1_H3

open SimpleGraph in
theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n hn G _ _hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 _hc10 _hdist heven h62
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hcyc, hlen⟩ := OMA.Proof_R1_H1_R1_H3.exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hcyc, by simpa using hlen⟩
  · have hnc3 := OMA.Proof_R1_H1_R1_H3.no_c3_of_hyp G hc3
    have hnc4 := OMA.Proof_R1_H1_R1_H3.no_c4_of_hyp G hc4
    have hg10 : ∀ L, 3 ≤ L → L ≤ 9 → ¬ cycleGraph L ⊑ G := fun L h3 h9 => by
      have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have h75 : 75 ≤ n := by
      simpa using OMA.Proof_R1_H1_R1_H3.card_ge_75_of_girth10_no_c16 G hdeg hg10 h16 ⟨0, by omega⟩
    rcases heven with ⟨k, hk⟩
    omega
