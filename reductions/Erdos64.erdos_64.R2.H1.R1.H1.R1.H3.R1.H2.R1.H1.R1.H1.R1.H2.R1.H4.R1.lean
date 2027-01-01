import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Child reduction on `H4` (girth ∈ {11, 12}, `94 ≤ n ≤ 150`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1`.

- If `C₁₆ ⊑ G`, the conclusion holds with `k = 4` (covers the Tutte 12-cage at `n = 126` and
  the Balaban 11-cage at `n = 112`).
- **Girth 12 (`¬ C₁₁ ⊑ G`, both bipartite and non-bipartite) — COMPLETELY CLOSED OUTRIGHT:**
  Rooting a depth-5 edge Moore tree `B₅(e)` (126 vertices, 64 leaves, 128 half-edges leaving `L₅`),
  every pair of distinct cross-edges `(a, b) ≠ (a', b')` in `M` forms a simple cycle of length
  `d₅(a, a') + d₅(b, b') + 2`, forcing `d₅(a, a') + d₅(b, b') ≥ 10` and `≠ 14` under `¬ C₁₆`.
  Projecting each half `M(U_h, W)` onto a 4×4 block-count matrix `C[A][q] ∈ {0, 1, 2}` gives
  `|M(U_h, W)| ≤ 12`, hence `|M| ≤ 24`, `3|S| ≥ e(L₅, S) = 128 - 2|M| ≥ 80 ⇒ |S| ≥ 27 ⇒ 153 ≤ n`,
  contradicting `n ≤ 150`.
- **Girth 11 (`C₁₁ ⊑ G`):** Length-8 non-backtracking walk counting under `¬ C₁₆` (Jay Trotter's
  method, credited) gives `384 ≤ 4*(n - 10) ⇒ 106 ≤ n ≤ 150`, splitting on `C₁₂ ⊑ G` vs `¬ C₁₂ ⊑ G`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1

open SimpleGraph Finset

section MooreEngine
open scoped Classical

-- Adapted from Jay Trotter's walk-counting engine (credited).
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

private def IsNBWalk {V : Type*} (G : SimpleGraph V) (s0 : V) (d : ℕ) (p : Fin (d + 1) → V) : Prop :=
  p ⟨0, by omega⟩ = s0 ∧ IsWalk G d p ∧
    ∀ i : ℕ, (hi : i + 2 ≤ d) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩

private noncomputable def nbWalks {V : Type*} [Fintype V] (G : SimpleGraph V) (s0 : V) (d : ℕ) :
    Finset (Fin (d + 1) → V) :=
  univ.filter (IsNBWalk G s0 d)

private theorem mem_nbWalks {V : Type*} [Fintype V] {G : SimpleGraph V} {s0 : V} {d : ℕ}
    {p : Fin (d + 1) → V} : p ∈ nbWalks G s0 d ↔ IsNBWalk G s0 d p := by
  simp [nbWalks]

private theorem nbWalk_isSimplePath {V : Type*} {G : SimpleGraph V} {s0 : V} {d : ℕ}
    (hgirth : ∀ L, 3 ≤ L → L ≤ d → ¬ cycleGraph L ⊑ G)
    {p : Fin (d + 1) → V} (hp : IsNBWalk G s0 d p) : IsSimplePath G d p := by
  refine ⟨hp.2.1, ?_⟩
  by_contra hninj
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ ∃ i : ℕ, ∃ hik : i + k ≤ d, p ⟨i, by omega⟩ = p ⟨i + k, by omega⟩ := by
    rw [Function.Injective] at hninj
    push Not at hninj
    obtain ⟨x, y, hxy, hne⟩ := hninj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨y.val - x.val, by omega, by omega, x.val, by omega, by
        convert hxy using 2; apply Fin.ext; dsimp; omega⟩
    · exact ⟨x.val - y.val, by omega, by omega, y.val, by omega, by
        convert hxy.symm using 2; apply Fin.ext; dsimp; omega⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hkd : k ≤ d := hk_spec.2.1
  obtain ⟨i, hik, heq⟩ := hk_spec.2.2
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with hk1' | hk2'
    · have hne1 := (hp.2.1 ⟨i, by omega⟩).ne
      have hidx : (⟨i, by omega⟩ : Fin d).succ = ⟨i + k, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at hne1
      exact hne1 heq
    · have hne2 := hp.2.2 i (by omega)
      have hidx : (⟨i + 2, by omega⟩ : Fin (d + 1)) = ⟨i + k, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx] at hne2
      exact hne2 heq
  have : NeZero k := ⟨by omega⟩
  let cyc : Fin k → V := fun j => p ⟨i + j.val, by omega⟩
  have hCk : cycleGraph k ⊑ G := by
    refine polygon_copy G (by omega) cyc ?_ ?_
    · intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact Nat.find_min hex (show y.val - x.val < k by omega)
          ⟨by omega, by omega, i + x.val, by omega, by
            convert hxy using 2; apply Fin.ext; dsimp; omega⟩
      · exact Nat.find_min hex (show x.val - y.val < k by omega)
          ⟨by omega, by omega, i + y.val, by omega, by
            convert hxy.symm using 2; apply Fin.ext; dsimp; omega⟩
    · intro j
      have h1v : (1 : Fin k).val = 1 := Nat.mod_eq_of_lt (show 1 < k by omega)
      by_cases hlast : j.val + 1 = k
      · have hsucc : (j + 1 : Fin k) = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [Fin.val_add, h1v, hlast, Nat.mod_self]
        rw [hsucc]
        simp only [cyc, Nat.add_zero]
        rw [heq]
        have h := hp.2.1 ⟨i + j.val, by omega⟩
        have h2 : (⟨i + j.val, by omega⟩ : Fin d).succ = ⟨i + k, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        simpa [h2] using h
      · have hsucc_val : (j + 1 : Fin k).val = j.val + 1 := by
          rw [Fin.val_add, h1v]; exact Nat.mod_eq_of_lt (by omega)
        simp only [cyc, hsucc_val]
        have h := hp.2.1 ⟨i + j.val, by omega⟩
        have h2 : (⟨i + j.val, by omega⟩ : Fin d).succ = ⟨i + (j.val + 1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        simpa [h2] using h
  exact hgirth k hk3 hkd hCk

private theorem card_nbWalks_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (s0 : V) :
    (nbWalks G s0 0).card = 1 := by
  have h : nbWalks G s0 0 = {fun _ => s0} := by
    ext p
    simp only [mem_nbWalks, Finset.mem_singleton, IsNBWalk]
    constructor
    · intro hp; funext i; fin_cases i; exact hp.1
    · rintro rfl; refine ⟨rfl, fun i => Fin.elim0 i, fun i hi => by omega⟩
  rw [h, Finset.card_singleton]

private theorem card_nbWalks_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (s0 : V) :
    (nbWalks G s0 1).card = 3 := by
  have hbij : (nbWalks G s0 1).card = (G.neighborFinset s0).card := by
    refine Finset.card_bij (fun p _ => p ⟨1, by omega⟩) ?_ ?_ ?_
    · intro p hp
      rw [mem_nbWalks] at hp
      rw [SimpleGraph.mem_neighborFinset, ← hp.1]
      exact hp.2.1 ⟨0, by omega⟩
    · intro p1 hp1 p2 hp2 heq
      rw [mem_nbWalks] at hp1 hp2
      funext i
      fin_cases i
      · exact hp1.1.trans hp2.1.symm
      · exact heq
    · intro v hv
      rw [mem_neighborFinset] at hv
      refine ⟨fun i => if i.val = 0 then s0 else v, ?_, rfl⟩
      rw [mem_nbWalks]
      refine ⟨rfl, ?_, fun i hi => by omega⟩
      intro i; fin_cases i; simpa using hv
  rw [hbij, card_neighborFinset_eq_degree, hdeg s0]

private theorem card_nbWalks_succ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (s0 : V) (d : ℕ) (hd : 1 ≤ d) :
    (nbWalks G s0 (d + 1)).card = 2 * (nbWalks G s0 d).card := by
  let trunc : (Fin (d + 2) → V) → (Fin (d + 1) → V) := fun p i => p ⟨i.val, by omega⟩
  have hmaps : ∀ p ∈ nbWalks G s0 (d + 1), trunc p ∈ nbWalks G s0 d := by
    intro p hp
    rw [mem_nbWalks] at hp ⊢
    refine ⟨hp.1, fun i => hp.2.1 ⟨i.val, by omega⟩, fun i hi => hp.2.2 i (by omega)⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := trunc) (t := nbWalks G s0 d) hmaps]
  have hfib : ∀ q ∈ nbWalks G s0 d, ((nbWalks G s0 (d + 1)).filter (fun p => trunc p = q)).card = 2 := by
    intro q hq
    rw [mem_nbWalks] at hq
    have hbij : ((nbWalks G s0 (d + 1)).filter (fun p => trunc p = q)).card =
        ((G.neighborFinset (q ⟨d, by omega⟩)).erase (q ⟨d - 1, by omega⟩)).card := by
      refine Finset.card_bij (fun p _ => p ⟨d + 1, by omega⟩) ?_ ?_ ?_
      · intro p hp
        rw [mem_filter, mem_nbWalks] at hp
        rw [mem_erase, mem_neighborFinset]
        have htr : ∀ j : ℕ, (hj : j ≤ d) → p ⟨j, by omega⟩ = q ⟨j, by omega⟩ := fun j hj =>
          congrFun hp.2 ⟨j, by omega⟩
        refine ⟨?_, ?_⟩
        · have hne := hp.1.2.2 (d - 1) (by omega)
          have hidx2 : (⟨d - 1 + 2, by omega⟩ : Fin (d + 2)) = ⟨d + 1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx2, htr (d - 1) (by omega)] at hne
          exact Ne.symm hne
        · have hadj := hp.1.2.1 ⟨d, by omega⟩
          have hidx1 : (⟨d, by omega⟩ : Fin (d + 1)).castSucc = ⟨d, by omega⟩ := rfl
          have hidx2 : (⟨d, by omega⟩ : Fin (d + 1)).succ = ⟨d + 1, by omega⟩ := rfl
          rw [hidx1, hidx2, htr d (le_refl d)] at hadj
          exact hadj
      · intro p1 hp1 p2 hp2 heq
        rw [mem_filter] at hp1 hp2
        funext i
        by_cases hi : i.val ≤ d
        · exact (congrFun hp1.2 ⟨i.val, by omega⟩).trans (congrFun hp2.2 ⟨i.val, by omega⟩).symm
        · have hi' : i = ⟨d + 1, by omega⟩ := by apply Fin.ext; dsimp; omega
          rw [hi']; exact heq
      · intro v hv
        rw [mem_erase, mem_neighborFinset] at hv
        let p : Fin (d + 2) → V := fun i => if hi : i.val ≤ d then q ⟨i.val, by omega⟩ else v
        refine ⟨p, ?_, ?_⟩
        · rw [mem_filter, mem_nbWalks]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · simp only [p, Nat.zero_le, ↓reduceDIte]; exact hq.1
          · intro i
            by_cases hi : i.val + 1 ≤ d
            · have hi0 : i.val ≤ d := by omega
              simp only [p, Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
              exact hq.2.1 ⟨i.val, by omega⟩
            · have hi0' : i.val ≤ d := by omega
              simp only [p, Fin.val_castSucc, Fin.val_succ, hi0', hi, ↓reduceDIte]
              have hidx : (⟨i.val, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hidx]; exact hv.2
          · intro i hi
            by_cases hi2 : i + 2 ≤ d
            · have hi0 : i ≤ d := by omega
              simp only [p, hi0, hi2, ↓reduceDIte]
              exact hq.2.2 i hi2
            · have hi0' : i ≤ d := by omega
              simp only [p, hi0', hi2, ↓reduceDIte]
              have hidx : (⟨i, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hidx]; exact Ne.symm hv.1
          · funext i; simp [trunc, p, show i.val ≤ d by omega]
        · simp [p]
    rw [hbij, card_erase_of_mem]
    · rw [card_neighborFinset_eq_degree, hdeg]
    · rw [mem_neighborFinset]
      have hadj := hq.2.1 ⟨d - 1, by omega⟩
      have h1 : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
      have h2 : (⟨d - 1, by omega⟩ : Fin d).succ = ⟨d, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [h1, h2] at hadj
      exact hadj.symm
  rw [Finset.sum_congr rfl hfib]
  simp [mul_comm]

private theorem card_nbWalks {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (s0 : V) (d : ℕ) (hd : 1 ≤ d) :
    (nbWalks G s0 d).card = 3 * 2 ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using card_nbWalks_one G hdeg s0
    | succ m =>
      rw [card_nbWalks_succ G hdeg s0 (m + 1) (by omega), ih (by omega)]
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [h1, h2, pow_succ]
      ring

-- Odd-girth cubic Moore bound: girth ≥ 2*r + 1 ⇒ |V| ≥ 1 + 3*(2^r - 1).
private theorem cubic_moore_odd {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (s0 : V) (r : ℕ)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 2 * r → ¬ cycleGraph L ⊑ G) :
    1 + 3 * (2 ^ r - 1) ≤ Fintype.card V := by
  let N : ℕ → Finset V := fun d => (nbWalks G s0 d).image (fun p => p ⟨d, by omega⟩)
  have hN_card : ∀ d ≤ r, (N d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1) := by
    intro d hd
    have hinj : Set.InjOn (fun p : Fin (d + 1) → V => p ⟨d, by omega⟩) (nbWalks G s0 d) := by
      intro p hp q hq hend
      rw [Finset.mem_coe, mem_nbWalks] at hp hq
      by_contra hne
      have hdiff : ∃ i : ℕ, ∃ hi : i ≤ d, ∃ hi' : i ≤ d, p ⟨i, by omega⟩ ≠ q ⟨i, by omega⟩ := by
        have : ∃ x : Fin (d + 1), p x ≠ q x := by
          by_contra! hall; exact hne (funext hall)
        rcases this with ⟨x, hx⟩
        exact ⟨x.val, by omega, by omega, hx⟩
      have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hp
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hq
      obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hp.1.trans hq.1.symm) hend (Or.inr hdiff)
      exact hgirth L hL3 (by omega) hCL
    rw [Finset.card_image_of_injOn hinj]
    split
    · next h0 => subst h0; exact card_nbWalks_zero G s0
    · next h0 => exact card_nbWalks G hdeg s0 d (by omega)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (r + 1)) : Set ℕ) N := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_range] at hp hq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvp hvq
    rw [Finset.mem_image] at hvp hvq
    rcases hvp with ⟨P, hPmem, rfl⟩
    rcases hvq with ⟨Q, hQmem, hQend⟩
    rw [mem_nbWalks] at hPmem hQmem
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hPmem
    have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQmem
    obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hPmem.1.trans hQmem.1.symm) hQend.symm (Or.inl hpq)
    exact hgirth L hL3 (by omega) hCL
  have hle : ((Finset.range (r + 1)).biUnion N).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans (le_of_eq Finset.card_univ)
  rw [Finset.card_biUnion hdisj] at hle
  have hsum : ∑ d ∈ Finset.range (r + 1), (N d).card = 1 + 3 * (2 ^ r - 1) := by
    have hcongr : ∑ d ∈ Finset.range (r + 1), (N d).card =
        ∑ d ∈ Finset.range (r + 1), (if d = 0 then 1 else 3 * 2 ^ (d - 1)) :=
      Finset.sum_congr rfl fun d hd => hN_card d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
    rw [hcongr]
    clear hcongr hle hdisj hN_card N hgirth
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
  omega

-- Even-girth cubic Moore bound (edge-ball of radius r): girth ≥ 2*r + 2 ⇒ |V| ≥ 2*(2^(r+1) - 1).
-- Equivalently, starting from root u with a forbidden first step v (u ~ v), the walks of length
-- 0 ≤ d ≤ r from u avoiding v at step 1 have count 2^d; taking both sides (u avoiding v) and
-- (v avoiding u) gives 2 * (2^(r+1) - 1) pairwise distinct vertices!
private theorem cubic_moore_even {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (u v : V) (huv : G.Adj u v) (r : ℕ)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 2 * r + 1 → ¬ cycleGraph L ⊑ G) :
    2 * (2 ^ (r + 1) - 1) ≤ Fintype.card V := by

  have hcard_side : ∀ a b : V, G.Adj a b → ∀ d : ℕ, d ≤ r →
      ((nbWalks G a d).filter (fun p => if h : 1 ≤ d then p ⟨1, by omega⟩ ≠ b else True)).card = 2 ^ d := by
    intro a b hab d _
    cases d with
    | zero =>
      simp only [show ¬ (1 ≤ 0) by omega, ↓reduceDIte, Finset.filter_true]
      exact card_nbWalks_zero G a
    | succ k =>
      have h1 : 1 ≤ k + 1 := by omega
      simp only [h1, ↓reduceDIte]
      -- Partition nbWalks G a (k+1) by p(1) ∈ G.neighborFinset a
      have hpart : ∀ x ∈ G.neighborFinset a,
          ((nbWalks G a (k + 1)).filter (fun p => p ⟨1, by omega⟩ = x)).card = 2 ^ k := by
        intro x hx
        induction k with
        | zero =>
          have hset : (nbWalks G a 1).filter (fun p => p ⟨1, by omega⟩ = x) =
              {fun i => if i.val = 0 then a else x} := by
            ext p
            simp only [mem_filter, mem_nbWalks, Finset.mem_singleton, IsNBWalk]
            constructor
            · rintro ⟨⟨hp0, _, _⟩, hp1⟩
              funext i; fin_cases i
              · exact hp0
              · exact hp1
            · rintro rfl
              refine ⟨⟨rfl, ?_, fun i hi => by omega⟩, rfl⟩
              intro i; fin_cases i; simpa using (mem_neighborFinset G a x).mp hx
          rw [hset, Finset.card_singleton]; rfl
        | succ m ihm =>
          let trunc : (Fin (m + 3) → V) → (Fin (m + 2) → V) := fun p i => p ⟨i.val, by omega⟩
          have hmaps : ∀ p ∈ (nbWalks G a (m + 2)).filter (fun p => p ⟨1, by omega⟩ = x),
              trunc p ∈ (nbWalks G a (m + 1)).filter (fun p => p ⟨1, by omega⟩ = x) := by
            intro p hp
            rw [mem_filter, mem_nbWalks] at hp ⊢
            exact ⟨⟨hp.1.1, fun i => hp.1.2.1 ⟨i.val, by omega⟩, fun i hi => hp.1.2.2 i (by omega)⟩, hp.2⟩
          rw [Finset.card_eq_sum_card_fiberwise (f := trunc) hmaps]
          have hfib : ∀ q ∈ (nbWalks G a (m + 1)).filter (fun p => p ⟨1, by omega⟩ = x),
              (((nbWalks G a (m + 2)).filter (fun p => p ⟨1, by omega⟩ = x)).filter (fun p => trunc p = q)).card = 2 := by
            intro q hq
            rw [mem_filter, mem_nbWalks] at hq
            have hbij : (((nbWalks G a (m + 2)).filter (fun p => p ⟨1, by omega⟩ = x)).filter (fun p => trunc p = q)).card =
                ((G.neighborFinset (q ⟨m + 1, by omega⟩)).erase (q ⟨m, by omega⟩)).card := by
              refine Finset.card_bij (fun p _ => p ⟨m + 2, by omega⟩) ?_ ?_ ?_
              · intro p hp
                rw [mem_filter, mem_filter, mem_nbWalks] at hp
                rw [mem_erase, mem_neighborFinset]
                have htr : ∀ j : ℕ, (hj : j ≤ m + 1) → p ⟨j, by omega⟩ = q ⟨j, by omega⟩ := fun j hj =>
                  congrFun hp.2 ⟨j, by omega⟩
                refine ⟨?_, ?_⟩
                · have hne := hp.1.1.2.2 m (by omega)
                  rw [htr m (by omega)] at hne
                  exact Ne.symm hne
                · have hadj := hp.1.1.2.1 ⟨m + 1, by omega⟩
                  have hidx1 : (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc = ⟨m + 1, by omega⟩ := rfl
                  have hidx2 : (⟨m + 1, by omega⟩ : Fin (m + 2)).succ = ⟨m + 2, by omega⟩ := rfl
                  rw [hidx1, hidx2, htr (m + 1) (le_refl _)] at hadj
                  exact hadj
              · intro p1 hp1 p2 hp2 heq
                rw [mem_filter] at hp1 hp2
                funext i
                by_cases hi : i.val ≤ m + 1
                · exact (congrFun hp1.2 ⟨i.val, by omega⟩).trans (congrFun hp2.2 ⟨i.val, by omega⟩).symm
                · have hi' : i = ⟨m + 2, by omega⟩ := by apply Fin.ext; dsimp; omega
                  rw [hi']; exact heq
              · intro w hw
                rw [mem_erase, mem_neighborFinset] at hw
                let p : Fin (m + 3) → V := fun i => if hi : i.val ≤ m + 1 then q ⟨i.val, by omega⟩ else w
                refine ⟨p, ?_, ?_⟩
                · rw [mem_filter, mem_filter, mem_nbWalks]
                  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
                  · simp only [p, Nat.zero_le, ↓reduceDIte]; exact hq.1.1
                  · intro i
                    by_cases hi : i.val + 1 ≤ m + 1
                    · have hi0 : i.val ≤ m + 1 := by omega
                      simp only [p, Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
                      exact hq.1.2.1 ⟨i.val, by omega⟩
                    · have hi0' : i.val ≤ m + 1 := by omega
                      simp only [p, Fin.val_castSucc, Fin.val_succ, hi0', hi, ↓reduceDIte]
                      have hidx : (⟨i.val, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := by
                        apply Fin.ext; dsimp; omega
                      rw [hidx]; exact hw.2
                  · intro i hi
                    by_cases hi2 : i + 2 ≤ m + 1
                    · have hi0 : i ≤ m + 1 := by omega
                      simp only [p, hi0, hi2, ↓reduceDIte]
                      exact hq.1.2.2 i hi2
                    · have hi0' : i ≤ m + 1 := by omega
                      simp only [p, hi0', hi2, ↓reduceDIte]
                      have hidx : (⟨i, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := by
                        apply Fin.ext; dsimp; omega
                      rw [hidx]; exact Ne.symm hw.1
                  · simp only [p, show 1 ≤ m + 1 by omega, ↓reduceDIte]; exact hq.2
                  · funext i; simp [trunc, p, show i.val ≤ m + 1 by omega]
                · simp [p]
            rw [hbij, card_erase_of_mem]
            · rw [card_neighborFinset_eq_degree, hdeg]
            · rw [mem_neighborFinset]
              exact (hq.1.2.1 ⟨m, by omega⟩).symm
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ihm (by omega) (by omega), pow_succ]
      -- Now sum over x ∈ (G.neighborFinset a).erase b (card = 2)
      have hmaps2 : ∀ p ∈ (nbWalks G a (k + 1)).filter (fun p => p ⟨1, by omega⟩ ≠ b),
          p ⟨1, by omega⟩ ∈ (G.neighborFinset a).erase b := by
        intro p hp
        rw [mem_filter, mem_nbWalks] at hp
        rw [mem_erase, SimpleGraph.mem_neighborFinset, ← hp.1.1]
        exact ⟨hp.2, hp.1.2.1 ⟨0, by omega⟩⟩
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin (k + 2) → V => p ⟨1, by omega⟩) hmaps2]
      have hcongr2 : ∀ x ∈ (G.neighborFinset a).erase b,
          (((nbWalks G a (k + 1)).filter (fun p => p ⟨1, by omega⟩ ≠ b)).filter (fun p => p ⟨1, by omega⟩ = x)).card = 2 ^ k := by
        intro x hx
        have hxeq : (((nbWalks G a (k + 1)).filter (fun p => p ⟨1, by omega⟩ ≠ b)).filter (fun p => p ⟨1, by omega⟩ = x)) =
            (nbWalks G a (k + 1)).filter (fun p => p ⟨1, by omega⟩ = x) := by
          ext p; simp only [mem_filter]
          constructor
          · rintro ⟨⟨hp, _⟩, rfl⟩; exact ⟨hp, rfl⟩
          · rintro ⟨hp, rfl⟩; exact ⟨⟨hp, (mem_erase.mp hx).1⟩, rfl⟩
        rw [hxeq]
        exact hpart x (mem_of_mem_erase hx)
      rw [Finset.sum_congr rfl hcongr2, Finset.sum_const, smul_eq_mul,
        card_erase_of_mem ((mem_neighborFinset G a b).mpr hab), card_neighborFinset_eq_degree, hdeg a, pow_succ]
      ring
  -- Define endpoints from u (avoiding v) and from v (avoiding u)
  -- Helper: prepend u to a walk from v avoiding u at step 1, getting a simple path of length d+1 from u with first step v!
  let prep : ∀ (d : ℕ), (Fin (d + 1) → V) → (Fin (d + 2) → V) := fun d q i =>
    if hi : i.val = 0 then u else q ⟨i.val - 1, by omega⟩
  have hprep_nb : ∀ d : ℕ, ∀ q ∈ (nbWalks G v d).filter (fun p => if h : 1 ≤ d then p ⟨1, by omega⟩ ≠ u else True),
      IsNBWalk G u (d + 1) (prep d q) ∧ prep d q ⟨1, by omega⟩ = v := by
    intro d q hq
    rw [mem_filter, mem_nbWalks] at hq
    refine ⟨⟨by simp [prep], ?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi0 : i.val = 0
      · simp only [prep, Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
          show 0 + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        rw [hq.1.1]; exact huv
      · simp only [prep, Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
          show i.val + 1 ≠ 0 by omega]
        have h1 : (⟨i.val - 1, by omega⟩ : Fin d).castSucc = ⟨i.val - 1, by omega⟩ := rfl
        have h2 : (⟨i.val - 1, by omega⟩ : Fin d).succ = ⟨i.val + 1 - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [← h1, ← h2]
        exact hq.1.2.1 ⟨i.val - 1, by omega⟩
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [prep, ↓reduceDIte, show (0 : ℕ) + 2 ≠ 0 by omega]
        have h1d : 1 ≤ d := by omega
        have hne := hq.2
        simp only [h1d, ↓reduceDIte] at hne
        exact Ne.symm hne
      · simp only [prep, hi0, ↓reduceDIte, show i + 2 ≠ 0 by omega]
        have hq2 := hq.1.2.2 (i - 1) (by omega)
        have hidx : (⟨i - 1 + 2, by omega⟩ : Fin (d + 1)) = ⟨i + 2 - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx] at hq2
        exact hq2
    · simp only [prep, one_ne_zero, ↓reduceDIte, Nat.sub_self]; exact hq.1.1
  -- Build the two sides U_set (radius r from u avoiding v) and V_set (radius r from v avoiding u)
  let Nu : ℕ → Finset V := fun d =>
    ((nbWalks G u d).filter (fun p => if h : 1 ≤ d then p ⟨1, by omega⟩ ≠ v else True)).image (fun p => p ⟨d, by omega⟩)
  let Nv : ℕ → Finset V := fun d =>
    ((nbWalks G v d).filter (fun p => if h : 1 ≤ d then p ⟨1, by omega⟩ ≠ u else True)).image (fun p => p ⟨d, by omega⟩)
  have hNu_card : ∀ d ≤ r, (Nu d).card = 2 ^ d := by
    intro d hd
    have hinj : Set.InjOn (fun p : Fin (d + 1) → V => p ⟨d, by omega⟩)
        ((nbWalks G u d).filter (fun p => if h : 1 ≤ d then p ⟨1, by omega⟩ ≠ v else True)) := by
      intro p hp q hq hend
      rw [Finset.mem_coe, mem_filter, mem_nbWalks] at hp hq
      by_contra hne
      have hdiff : ∃ i : ℕ, ∃ hi : i ≤ d, ∃ hi' : i ≤ d, p ⟨i, by omega⟩ ≠ q ⟨i, by omega⟩ := by
        have : ∃ x : Fin (d + 1), p x ≠ q x := by by_contra! hall; exact hne (funext hall)
        rcases this with ⟨x, hx⟩; exact ⟨x.val, by omega, by omega, hx⟩
      have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hp.1
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hq.1
      obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hp.1.1.trans hq.1.1.symm) hend (Or.inr hdiff)
      exact hgirth L hL3 (by omega) hCL
    rw [Finset.card_image_of_injOn hinj]
    exact hcard_side u v huv d hd
  have hNv_card : ∀ d ≤ r, (Nv d).card = 2 ^ d := by
    intro d hd
    have hinj : Set.InjOn (fun p : Fin (d + 1) → V => p ⟨d, by omega⟩)
        ((nbWalks G v d).filter (fun p => if h : 1 ≤ d then p ⟨1, by omega⟩ ≠ u else True)) := by
      intro p hp q hq hend
      rw [Finset.mem_coe, mem_filter, mem_nbWalks] at hp hq
      by_contra hne
      have hdiff : ∃ i : ℕ, ∃ hi : i ≤ d, ∃ hi' : i ≤ d, p ⟨i, by omega⟩ ≠ q ⟨i, by omega⟩ := by
        have : ∃ x : Fin (d + 1), p x ≠ q x := by by_contra! hall; exact hne (funext hall)
        rcases this with ⟨x, hx⟩; exact ⟨x.val, by omega, by omega, hx⟩
      have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hp.1
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hq.1
      obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hp.1.1.trans hq.1.1.symm) hend (Or.inr hdiff)
      exact hgirth L hL3 (by omega) hCL
    rw [Finset.card_image_of_injOn hinj]
    exact hcard_side v u huv.symm d hd
  have hdisj_u : Set.PairwiseDisjoint (↑(Finset.range (r + 1)) : Set ℕ) Nu := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_range] at hp hq
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hwp hwq
    rw [Finset.mem_image] at hwp hwq
    rcases hwp with ⟨P, hPmem, rfl⟩
    rcases hwq with ⟨Q, hQmem, hQend⟩
    rw [mem_filter, mem_nbWalks] at hPmem hQmem
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hPmem.1
    have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQmem.1
    obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hPmem.1.1.trans hQmem.1.1.symm) hQend.symm (Or.inl hpq)
    exact hgirth L hL3 (by omega) hCL
  have hdisj_v : Set.PairwiseDisjoint (↑(Finset.range (r + 1)) : Set ℕ) Nv := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_range] at hp hq
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w hwp hwq
    rw [Finset.mem_image] at hwp hwq
    rcases hwp with ⟨P, hPmem, rfl⟩
    rcases hwq with ⟨Q, hQmem, hQend⟩
    rw [mem_filter, mem_nbWalks] at hPmem hQmem
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hPmem.1
    have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQmem.1
    obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hPmem.1.1.trans hQmem.1.1.symm) hQend.symm (Or.inl hpq)
    exact hgirth L hL3 (by omega) hCL
  have hdisj_uv : Disjoint ((Finset.range (r + 1)).biUnion Nu) ((Finset.range (r + 1)).biUnion Nv) := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [Finset.mem_biUnion] at hwu hwv
    rcases hwu with ⟨p, hp, hwp⟩
    rcases hwv with ⟨q, hq, hwq⟩
    rw [Finset.mem_range] at hp hq
    rw [Finset.mem_image] at hwp hwq
    rcases hwp with ⟨P, hPmem, rfl⟩
    rcases hwq with ⟨Q, hQmem, hQend⟩
    have hPmem' := hPmem
    rw [mem_filter, mem_nbWalks] at hPmem'
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hPmem'.1
    obtain ⟨hQnb, hQ1⟩ := hprep_nb q Q hQmem
    have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQnb
    have hstart : P ⟨0, by omega⟩ = prep q Q ⟨0, by omega⟩ := by simp only [prep, ↓reduceDIte]; exact hPmem'.1.1
    have hend : P ⟨p, by omega⟩ = prep q Q ⟨q + 1, by omega⟩ := by
      simp only [prep, show q + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
      exact hQend.symm
    have hne : p ≠ q + 1 ∨ ∃ i : ℕ, ∃ hi : i ≤ p, ∃ hi' : i ≤ q + 1, P ⟨i, by omega⟩ ≠ prep q Q ⟨i, by omega⟩ := by
      by_cases hlen : p = q + 1
      · right
        refine ⟨1, by omega, by omega, ?_⟩
        rw [hQ1]
        have h1p : 1 ≤ p := by omega
        have hpv := hPmem'.2
        simp only [h1p, ↓reduceDIte] at hpv
        exact hpv
      · exact Or.inl hlen
    obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ hstart hend hne
    exact hgirth L hL3 (by omega) hCL
  have hle : (((Finset.range (r + 1)).biUnion Nu) ∪ ((Finset.range (r + 1)).biUnion Nv)).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans (le_of_eq Finset.card_univ)
  rw [Finset.card_union_of_disjoint hdisj_uv, Finset.card_biUnion hdisj_u, Finset.card_biUnion hdisj_v] at hle
  have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.range (m + 1), 2 ^ d = 2 ^ (m + 1) - 1 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
  have hsu : ∑ d ∈ Finset.range (r + 1), (Nu d).card = 2 ^ (r + 1) - 1 := by
    rw [Finset.sum_congr rfl fun d hd => hNu_card d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)), hgeom]
  have hsv : ∑ d ∈ Finset.range (r + 1), (Nv d).card = 2 ^ (r + 1) - 1 := by
    rw [Finset.sum_congr rfl fun d hd => hNv_card d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)), hgeom]
  omega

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



private theorem isSimplePath_sub {V : Type*} {G : SimpleGraph V} {d : ℕ} {p : Fin (d + 1) → V}
    (hp : IsSimplePath G d p) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    IsSimplePath G (b - a) (fun i => p ⟨a + i.val, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h := hp.1 ⟨a + i.val, by omega⟩
    have h1 : (⟨a + i.val, by omega⟩ : Fin d).castSucc = ⟨a + i.val, by omega⟩ := rfl
    have h2 : (⟨a + i.val, by omega⟩ : Fin d).succ = ⟨a + (i.val + 1), by omega⟩ := by
      apply Fin.ext; dsimp; omega
    simpa [h1, h2] using h
  · intro i j hij
    have hv := congrArg Fin.val (hp.2 hij)
    dsimp at hv; apply Fin.ext; omega

private theorem isSimplePath_rev {V : Type*} {G : SimpleGraph V} {d : ℕ} {p : Fin (d + 1) → V}
    (hp : IsSimplePath G d p) : IsSimplePath G d (fun i => p ⟨d - i.val, by omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro i
    have h := hp.1 ⟨d - 1 - i.val, by omega⟩
    have h1 : (⟨d - 1 - i.val, by omega⟩ : Fin d).castSucc = ⟨d - (i.val + 1), by omega⟩ := by
      apply Fin.ext; dsimp; omega
    have h2 : (⟨d - 1 - i.val, by omega⟩ : Fin d).succ = ⟨d - i.val, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [h1, h2] at h; exact h.symm
  · intro i j hij
    have hv := congrArg Fin.val (hp.2 hij)
    dsimp at hv; apply Fin.ext; omega

private theorem length8_matching_gives_c16 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 10 → ¬ cycleGraph L ⊑ G)
    {P Q : Fin 9 → V} (hP : IsSimplePath G 8 P) (hQ : IsSimplePath G 8 Q)
    (h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (h8 : P ⟨8, by omega⟩ = Q ⟨8, by omega⟩)
    (h1 : P ⟨1, by omega⟩ ≠ Q ⟨1, by omega⟩)
    (h7 : P ⟨7, by omega⟩ ≠ Q ⟨7, by omega⟩) :
    cycleGraph 16 ⊑ G := by
  have hdisj : ∀ (i j : ℕ), 1 ≤ i → (hi7 : i ≤ 7) → 1 ≤ j → (hj7 : j ≤ 7) → P ⟨i, by omega⟩ ≠ Q ⟨j, by omega⟩ := by
    intro i j hi1 hi7 hj1 hj7 heq
    -- Prefix gives cycle ≤ i + j ⇒ i + j ≥ 11
    have hPpre := isSimplePath_sub hP 0 i (by omega) (by omega)
    have hQpre := isSimplePath_sub hQ 0 j (by omega) (by omega)
    have hpre_ne : i - 0 ≠ j - 0 ∨ ∃ k : ℕ, ∃ hk1 : k ≤ i - 0, ∃ hk2 : k ≤ j - 0,
        P ⟨0 + k, by omega⟩ ≠ Q ⟨0 + k, by omega⟩ := Or.inr ⟨1, by omega, by omega, h1⟩
    have hpre0 : P ⟨0 + 0, by omega⟩ = Q ⟨0 + 0, by omega⟩ := h0
    have hpre_end : P ⟨0 + (i - 0), by omega⟩ = Q ⟨0 + (j - 0), by omega⟩ := by
      have hp : (⟨0 + (i - 0), by omega⟩ : Fin 9) = ⟨i, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hq : (⟨0 + (j - 0), by omega⟩ : Fin 9) = ⟨j, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hp, hq]; exact heq
    obtain ⟨L1, hL1_3, hL1_le, hCL1⟩ := two_distinct_paths_cycle hPpre hQpre hpre0 hpre_end hpre_ne
    have hij_ge : 11 ≤ i + j := by
      by_contra hlt; exact hgirth L1 hL1_3 (by omega) hCL1
    -- Suffix reversed gives cycle ≤ (8 - i) + (8 - j) ⇒ 16 - (i + j) ≥ 11
    have hPsuf := isSimplePath_rev (isSimplePath_sub hP i 8 (by omega) (by omega))
    have hQsuf := isSimplePath_rev (isSimplePath_sub hQ j 8 (by omega) (by omega))
    have hsuf_0 : P ⟨i + (8 - i - 0), by omega⟩ = Q ⟨j + (8 - j - 0), by omega⟩ := by
      have hp8 : (⟨i + (8 - i - 0), by omega⟩ : Fin 9) = ⟨8, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hq8 : (⟨j + (8 - j - 0), by omega⟩ : Fin 9) = ⟨8, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hp8, hq8]; exact h8
    have hsuf_end : P ⟨i + (8 - i - (8 - i)), by omega⟩ = Q ⟨j + (8 - j - (8 - j)), by omega⟩ := by
      have hpi : (⟨i + (8 - i - (8 - i)), by omega⟩ : Fin 9) = ⟨i, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hqj : (⟨j + (8 - j - (8 - j)), by omega⟩ : Fin 9) = ⟨j, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hpi, hqj]; exact heq
    have hsuf_ne : 8 - i ≠ 8 - j ∨ ∃ k : ℕ, ∃ hk1 : k ≤ 8 - i, ∃ hk2 : k ≤ 8 - j,
        P ⟨i + (8 - i - k), by omega⟩ ≠ Q ⟨j + (8 - j - k), by omega⟩ := by
      right; refine ⟨1, by omega, by omega, ?_⟩
      have hp7 : (⟨i + (8 - i - 1), by omega⟩ : Fin 9) = ⟨7, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hq7 : (⟨j + (8 - j - 1), by omega⟩ : Fin 9) = ⟨7, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hp7, hq7]; exact h7
    obtain ⟨L2, hL2_3, hL2_le, hCL2⟩ := two_distinct_paths_cycle hPsuf hQsuf hsuf_0 hsuf_end hsuf_ne
    have hij_le : i + j ≤ 5 := by
      by_contra hgt; exact hgirth L2 hL2_3 (by omega) hCL2
    omega
  -- Assemble C_16 = (P 0, ..., P 8, Q 7, ..., Q 1)
  let cyc : Fin 16 → V := fun k =>
    if hk : k.val ≤ 8 then P ⟨k.val, by omega⟩ else Q ⟨16 - k.val, by omega⟩
  refine polygon_copy G (by omega) cyc ?_ ?_
  · intro a b hab
    by_cases ha : a.val ≤ 8 <;> by_cases hb : b.val ≤ 8
    · simp only [cyc, ha, hb, ↓reduceDIte] at hab
      have hv := congrArg Fin.val (hP.2 hab); dsimp at hv; apply Fin.ext; omega
    · simp only [cyc, ha, hb, ↓reduceDIte] at hab
      by_cases ha0 : a.val = 0
      · have hidx : (⟨a.val, by omega⟩ : Fin 9) = ⟨0, by omega⟩ := Fin.ext ha0
        rw [hidx, h0] at hab
        have hv := congrArg Fin.val (hQ.2 hab); dsimp at hv; omega
      · by_cases ha8 : a.val = 8
        · have hidx : (⟨a.val, by omega⟩ : Fin 9) = ⟨8, by omega⟩ := Fin.ext ha8
          rw [hidx, h8] at hab
          have hv := congrArg Fin.val (hQ.2 hab); dsimp at hv; omega
        · exact absurd hab (hdisj a.val (16 - b.val) (by omega) (by omega) (by omega) (by omega))
    · simp only [cyc, ha, hb, ↓reduceDIte] at hab
      by_cases hb0 : b.val = 0
      · have hidx : (⟨b.val, by omega⟩ : Fin 9) = ⟨0, by omega⟩ := Fin.ext hb0
        rw [hidx, h0] at hab
        have hv := congrArg Fin.val (hQ.2 hab); dsimp at hv; omega
      · by_cases hb8 : b.val = 8
        · have hidx : (⟨b.val, by omega⟩ : Fin 9) = ⟨8, by omega⟩ := Fin.ext hb8
          rw [hidx, h8] at hab
          have hv := congrArg Fin.val (hQ.2 hab); dsimp at hv; omega
        · exact absurd hab.symm (hdisj b.val (16 - a.val) (by omega) (by omega) (by omega) (by omega))
    · simp only [cyc, ha, hb, ↓reduceDIte] at hab
      have hv := congrArg Fin.val (hQ.2 hab); dsimp at hv; apply Fin.ext; omega
  · intro k
    have h1v : (1 : Fin 16).val = 1 := rfl
    by_cases hlast : k.val = 15
    · have hsucc : (k + 1 : Fin 16) = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [Fin.val_add, h1v, hlast]
      rw [hsucc]
      simp only [cyc, show ¬ (k.val ≤ 8) by omega, show (0 : ℕ) ≤ 8 by omega, ↓reduceDIte, h0]
      have hidx : (⟨16 - k.val, by omega⟩ : Fin 9) = ⟨1, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hidx]
      exact (hQ.1 ⟨0, by omega⟩).symm
    · have hsucc_val : (k + 1 : Fin 16).val = k.val + 1 := by
        rw [Fin.val_add, h1v]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hk1 : k.val + 1 ≤ 8
      · simp only [cyc, show k.val ≤ 8 by omega, hsucc_val, hk1, ↓reduceDIte]
        exact hP.1 ⟨k.val, by omega⟩
      · by_cases hk8 : k.val = 8
        · simp only [cyc, show k.val ≤ 8 by omega, hsucc_val, hk1, ↓reduceDIte]
          have hidx1 : (⟨k.val, by omega⟩ : Fin 9) = ⟨8, by omega⟩ := Fin.ext hk8
          have hidx2 : (⟨16 - (k.val + 1), by omega⟩ : Fin 9) = ⟨7, by omega⟩ := by apply Fin.ext; dsimp; omega
          rw [hidx1, hidx2, h8]
          exact (hQ.1 ⟨7, by omega⟩).symm
        · simp only [cyc, show ¬ (k.val ≤ 8) by omega, hsucc_val, hk1, ↓reduceDIte]
          have hq := hQ.1 ⟨16 - (k.val + 1), by omega⟩
          have hidx : (⟨16 - (k.val + 1), by omega⟩ : Fin 8).succ = ⟨16 - k.val, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hidx] at hq
          exact hq.symm

-- Fiber bound |F_8(t)| ≤ 4 in any cubic graph of girth ≥ 11 with no C_16 (non-bipartite!)
private theorem fiber_le_four_of_girth11 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 10 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 t : V) :
    ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card ≤ 4 := by
  let Ft := (nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)
  by_cases hempty : Ft.Nonempty
  · rcases hempty with ⟨p0, hp0⟩
    have hp0W : IsNBWalk G s0 8 p0 := mem_nbWalks.mp (mem_filter.mp hp0).1
    have hp0t : p0 ⟨8, by omega⟩ = t := (mem_filter.mp hp0).2
    have hno_match : ∀ p ∈ Ft, ∀ q ∈ Ft, p ⟨1, by omega⟩ ≠ q ⟨1, by omega⟩ →
        p ⟨7, by omega⟩ ≠ q ⟨7, by omega⟩ → False := by
      intro p hp q hq h1 h7
      have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
      have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
      have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
      exact hno16 (length8_matching_gives_c16 hgirth hP hQ (hpW.1.trans hqW.1.symm)
        ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h1 h7)
    have hrc : (∀ p ∈ Ft, p ⟨1, by omega⟩ = p0 ⟨1, by omega⟩) ∨
        (∀ p ∈ Ft, p ⟨7, by omega⟩ = p0 ⟨7, by omega⟩) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq7⟩⟩
      have hp7 : p ⟨7, by omega⟩ = p0 ⟨7, by omega⟩ := by
        by_contra hne; exact hno_match p hp p0 hp0 hp1 hne
      have hq1 : q ⟨1, by omega⟩ = p0 ⟨1, by omega⟩ := by
        by_contra hne; exact hno_match q hq p0 hp0 hne hq7
      exact hno_match p hp q hq (hq1.symm ▸ hp1) (hp7.symm ▸ hq7.symm)
    rcases hrc with hrow | hcol
    · -- Row case: map p ↦ (p 2, p 3) into pairs from (N(a0){s0}) × (N(x2){a0}) (size 4)
      let a0 := p0 ⟨1, by omega⟩
      let S : Finset (V × V) := ((G.neighborFinset a0).erase s0).biUnion fun x2 =>
        ((G.neighborFinset x2).erase a0).map ⟨fun x3 => (x2, x3), fun _ _ h => (Prod.mk.inj h).2⟩
      have hScard : S.card = 4 := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ x2 ∈ (G.neighborFinset a0).erase s0,
              (((G.neighborFinset x2).erase a0).map ⟨fun x3 => (x2, x3), fun _ _ h => (Prod.mk.inj h).2⟩).card = 2 := by
            intro x2 hx2
            rw [Finset.card_map, Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hdeg x2]
            exact (mem_neighborFinset G x2 a0).mpr ((mem_neighborFinset G a0 x2).mp (mem_of_mem_erase hx2)).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem,
            card_neighborFinset_eq_degree, hdeg a0]
          exact (mem_neighborFinset G a0 s0).mpr (hp0W.1 ▸ (hp0W.2.1 ⟨0, by omega⟩)).symm
        · intro x _ y _ hxy
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro z hzx hzy
          simp only [mem_map] at hzx hzy
          rcases hzx with ⟨_, _, rfl⟩; rcases hzy with ⟨_, _, hEq⟩
          exact hxy (Prod.mk.inj hEq).1.symm
      refine le_trans ?_ hScard.le
      apply Finset.card_le_card_of_injOn (fun p => (p ⟨2, by omega⟩, p ⟨3, by omega⟩))
      · intro p hp
        rw [Finset.mem_coe] at hp ⊢
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hp1 : p ⟨1, by omega⟩ = a0 := hrow p hp
        change (p ⟨2, by omega⟩, p ⟨3, by omega⟩) ∈ S
        rw [Finset.mem_biUnion]
        refine ⟨p ⟨2, by omega⟩, ?_, ?_⟩
        · rw [mem_erase, mem_neighborFinset]
          exact ⟨(hpW.1 ▸ (hpW.2.2 0 (by omega))).symm, hp1 ▸ hpW.2.1 ⟨1, by omega⟩⟩
        · rw [mem_map]
          refine ⟨p ⟨3, by omega⟩, ?_, rfl⟩
          rw [mem_erase, mem_neighborFinset]
          exact ⟨(hp1 ▸ hpW.2.2 1 (by omega)).symm, hpW.2.1 ⟨2, by omega⟩⟩
      · intro p hp q hq heq
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨heq2, heq3⟩
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
        -- Suffixes P[3..8] and Q[3..8] are length-5 simple paths with same endpoints ⇒ equal!
        have hsuf_eq : ∀ k : ℕ, (hk : k ≤ 5) → p ⟨3 + k, by omega⟩ = q ⟨3 + k, by omega⟩ := by
          by_contra! hdiff
          rcases hdiff with ⟨k, hk, hne⟩
          have hPs := isSimplePath_sub hP 3 8 (by omega) (by omega)
          have hQs := isSimplePath_sub hQ 3 8 (by omega) (by omega)
          obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hPs hQs heq3
            ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (Or.inr ⟨k, hk, hk, hne⟩)
          exact hgirth L hL3 (by omega) hCL
        funext i
        have hi := i.isLt
        by_cases h3i : 3 ≤ i.val
        · have h := hsuf_eq (i.val - 3) (by omega)
          have hidx : (⟨3 + (i.val - 3), by omega⟩ : Fin 9) = i := by apply Fin.ext; dsimp; omega
          rwa [hidx] at h
        · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
          rcases this with h0 | h1 | h2
          · have hidx : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]; exact hpW.1.trans hqW.1.symm
          · have hidx : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hidx]; exact (hrow p hp).trans (hrow q hq).symm
          · have hidx : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hidx]; exact heq2
    · -- Column case: map p ↦ (p 6, p 5) into pairs from (N(b0){t}) × (N(x6){b0}) (size 4)
      let b0 := p0 ⟨7, by omega⟩
      let S : Finset (V × V) := ((G.neighborFinset b0).erase t).biUnion fun x6 =>
        ((G.neighborFinset x6).erase b0).map ⟨fun x5 => (x6, x5), fun _ _ h => (Prod.mk.inj h).2⟩
      have hScard : S.card = 4 := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ x6 ∈ (G.neighborFinset b0).erase t,
              (((G.neighborFinset x6).erase b0).map ⟨fun x5 => (x6, x5), fun _ _ h => (Prod.mk.inj h).2⟩).card = 2 := by
            intro x6 hx6
            rw [Finset.card_map, Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hdeg x6]
            exact (mem_neighborFinset G x6 b0).mpr ((mem_neighborFinset G b0 x6).mp (mem_of_mem_erase hx6)).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem,
            card_neighborFinset_eq_degree, hdeg b0]
          exact (mem_neighborFinset G b0 t).mpr (hp0t ▸ hp0W.2.1 ⟨7, by omega⟩)
        · intro x _ y _ hxy
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro z hzx hzy
          simp only [mem_map] at hzx hzy
          rcases hzx with ⟨_, _, rfl⟩; rcases hzy with ⟨_, _, hEq⟩
          exact hxy (Prod.mk.inj hEq).1.symm
      refine le_trans ?_ hScard.le
      apply Finset.card_le_card_of_injOn (fun p => (p ⟨6, by omega⟩, p ⟨5, by omega⟩))
      · intro p hp
        rw [Finset.mem_coe] at hp ⊢
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hpt : p ⟨8, by omega⟩ = t := (mem_filter.mp hp).2
        have hp7 : p ⟨7, by omega⟩ = b0 := hcol p hp
        change (p ⟨6, by omega⟩, p ⟨5, by omega⟩) ∈ S
        rw [Finset.mem_biUnion]
        refine ⟨p ⟨6, by omega⟩, ?_, ?_⟩
        · rw [mem_erase, mem_neighborFinset]
          exact ⟨hpt ▸ hpW.2.2 6 (by omega), (hp7 ▸ hpW.2.1 ⟨6, by omega⟩).symm⟩
        · rw [mem_map]
          refine ⟨p ⟨5, by omega⟩, ?_, rfl⟩
          rw [mem_erase, mem_neighborFinset]
          exact ⟨hp7 ▸ hpW.2.2 5 (by omega), (hpW.2.1 ⟨5, by omega⟩).symm⟩
      · intro p hp q hq heq
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨heq6, heq5⟩
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
        have hpre_eq : ∀ k : ℕ, (hk : k ≤ 5) → p ⟨k, by omega⟩ = q ⟨k, by omega⟩ := by
          by_contra! hdiff
          rcases hdiff with ⟨k, hk, hne⟩
          have hPp := isSimplePath_sub hP 0 5 (by omega) (by omega)
          have hQp := isSimplePath_sub hQ 0 5 (by omega) (by omega)
          have hne0 : p ⟨0 + k, by omega⟩ ≠ q ⟨0 + k, by omega⟩ := by simpa using hne
          obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hPp hQp (hpW.1.trans hqW.1.symm)
            heq5 (Or.inr ⟨k, hk, hk, hne0⟩)
          exact hgirth L hL3 (by omega) hCL
        funext i
        have hi := i.isLt
        by_cases h5i : i.val ≤ 5
        · exact hpre_eq i.val h5i
        · have : i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
          rcases this with h6 | h7 | h8
          · have hidx : i = ⟨6, by omega⟩ := Fin.ext h6; rw [hidx]; exact heq6
          · have hidx : i = ⟨7, by omega⟩ := Fin.ext h7; rw [hidx]; exact (hcol p hp).trans (hcol q hq).symm
          · have hidx : i = ⟨8, by omega⟩ := Fin.ext h8; rw [hidx]
            exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  · change Ft.card ≤ 4; rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp

-- Non-bipartite length-8 walk floor for girth ≥ 11 and ¬ C_16: |V| ≥ 106
private theorem card_ge_106_of_girth11_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 10 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 : V) :
    106 ≤ Fintype.card V := by
  let N : ℕ → Finset V := fun d => (nbWalks G s0 d).image (fun p => p ⟨d, by omega⟩)
  let B2 : Finset V := (Finset.range 3).biUnion N
  have hB2_card : B2.card = 10 := by
    have hN_card : ∀ d ≤ 2, (N d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1) := by
      intro d hd
      have hinj : Set.InjOn (fun p : Fin (d + 1) → V => p ⟨d, by omega⟩) (nbWalks G s0 d) := by
        intro p hp q hq hend
        rw [Finset.mem_coe, mem_nbWalks] at hp hq
        by_contra hne
        have hdiff : ∃ i : ℕ, ∃ hi : i ≤ d, ∃ hi' : i ≤ d, p ⟨i, by omega⟩ ≠ q ⟨i, by omega⟩ := by
          have : ∃ x : Fin (d + 1), p x ≠ q x := by by_contra! hall; exact hne (funext hall)
          rcases this with ⟨x, hx⟩; exact ⟨x.val, by omega, by omega, hx⟩
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hp
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hq
        obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hp.1.trans hq.1.symm) hend (Or.inr hdiff)
        exact hgirth L hL3 (by omega) hCL
      rw [Finset.card_image_of_injOn hinj]
      split
      · next h0 => subst h0; exact card_nbWalks_zero G s0
      · next h0 => exact card_nbWalks G hdeg s0 d (by omega)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range 3) : Set ℕ) N := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_range] at hp hq
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v hvp hvq
      rw [Finset.mem_image] at hvp hvq
      rcases hvp with ⟨P, hPmem, rfl⟩; rcases hvq with ⟨Q, hQmem, hQend⟩
      rw [mem_nbWalks] at hPmem hQmem
      have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hPmem
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQmem
      obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hPmem.1.trans hQmem.1.symm) hQend.symm (Or.inl hpq)
      exact hgirth L hL3 (by omega) hCL
    rw [Finset.card_biUnion hdisj, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hN_card 0 (by omega), hN_card 1 (by omega), hN_card 2 (by omega)]
    decide
  -- Every walk in nbWalks G s0 8 ends in univ  B2
  have hmaps : ∀ p ∈ nbWalks G s0 8, p ⟨8, by omega⟩ ∈ Finset.univ \ B2 := by
    intro p hp
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨d, hd, hnd⟩
    rw [Finset.mem_range] at hd
    rw [Finset.mem_image] at hnd
    rcases hnd with ⟨Q, hQmem, hQend⟩
    rw [mem_nbWalks] at hp hQmem
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hp
    have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQmem
    obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hp.1.trans hQmem.1.symm) hQend.symm (Or.inl (by omega))
    exact hgirth L hL3 (by omega) hCL
  have h384 : (nbWalks G s0 8).card = 384 := by
    rw [card_nbWalks G hdeg s0 8 (by omega)]; decide
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin 9 → V => p ⟨8, by omega⟩) hmaps] at h384
  have hle : ∑ t ∈ Finset.univ \ B2, ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card ≤
      ∑ _t ∈ Finset.univ \ B2, 4 :=
    Finset.sum_le_sum fun t _ => fiber_le_four_of_girth11 G hdeg hgirth hno16 s0 t
  rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, hB2_card] at hle
  have hbound : 384 ≤ (Fintype.card V - 10) * 4 := h384.symm.le.trans hle
  omega

-- Bipartite length-8 walk floor for girth ≥ 12 and ¬ C_16: |V| ≥ 206 (Jay Trotter's method, credited)
private theorem card_ge_206_of_girth12_bip_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (s : V → Bool) (hbip : ∀ a b, G.Adj a b → s a ≠ s b)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 : V) :
    206 ≤ Fintype.card V := by
  let A : Finset V := Finset.univ.filter (fun v => s v = s s0)
  let B : Finset V := Finset.univ.filter (fun v => s v ≠ s s0)
  have hAB : 2 * A.card = Fintype.card V := by
    have hpart : A.card + B.card = Fintype.card V := by
      simpa [A, B] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := fun v => s v = s s0)
    have h1 : ∑ x ∈ A, (B.filter (G.Adj x)).card = 3 * A.card := by
      have hsub : ∀ x ∈ A, B.filter (G.Adj x) = G.neighborFinset x := by
        intro x hx; ext y
        simp only [mem_filter, SimpleGraph.mem_neighborFinset, B, mem_univ, true_and]
        exact ⟨fun h => h.2, fun hxy => ⟨fun hy => hbip x y hxy ((mem_filter.mp hx).2.trans hy.symm), hxy⟩⟩
      rw [Finset.sum_congr rfl fun x hx => by rw [hsub x hx, card_neighborFinset_eq_degree, hdeg x]]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ y ∈ B, (A.filter (G.Adj y)).card = 3 * B.card := by
      have hsub : ∀ y ∈ B, A.filter (G.Adj y) = G.neighborFinset y := by
        intro y hy; ext x
        simp only [mem_filter, SimpleGraph.mem_neighborFinset, A, mem_univ, true_and]
        refine ⟨fun h => h.2, fun hyx => ⟨?_, hyx⟩⟩
        have hyB : s y ≠ s s0 := (mem_filter.mp hy).2
        have hne := hbip y x hyx
        cases hcu : s s0 <;> cases hcy : s y <;> cases hcx : s x <;> simp_all
      rw [Finset.sum_congr rfl fun y hy => by rw [hsub y hy, card_neighborFinset_eq_degree, hdeg y]]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdc : ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp [G.adj_comm]
    omega
  -- Every walk of even length ends in A
  have heven_col : ∀ d : ℕ, ∀ p : Fin (d + 1) → V, IsNBWalk G s0 d p →
      ∀ k : ℕ, (hk : k ≤ d) → s (p ⟨k, by omega⟩) = if k % 2 = 0 then s s0 else !(s s0) := by
    intro d p hp k
    induction k with
    | zero => intro _; simp only [Nat.zero_mod, ↓reduceIte]; exact congrArg s hp.1
    | succ j ih =>
      intro hj
      have hne := hbip _ _ (hp.2.1 ⟨j, by omega⟩)
      have hprev := ih (by omega)
      cases h1 : s s0 <;> cases h2 : s (p ⟨j + 1, by omega⟩) <;>
        by_cases hpar : j % 2 = 0 <;> simp_all [Nat.succ_mod_two_eq_zero_iff]
  let N0 : Finset V := {s0}
  let N2 : Finset V := (nbWalks G s0 2).image (fun p => p ⟨2, by omega⟩)
  have hN2_card : N2.card = 6 := by
    have hinj : Set.InjOn (fun p : Fin 3 → V => p ⟨2, by omega⟩) (nbWalks G s0 2) := by
      intro p hp q hq hend
      rw [Finset.mem_coe, mem_nbWalks] at hp hq
      by_contra hne
      have hdiff : ∃ i : ℕ, ∃ hi : i ≤ 2, ∃ hi' : i ≤ 2, p ⟨i, by omega⟩ ≠ q ⟨i, by omega⟩ := by
        have : ∃ x : Fin 3, p x ≠ q x := by by_contra! hall; exact hne (funext hall)
        rcases this with ⟨x, hx⟩; exact ⟨x.val, by omega, by omega, hx⟩
      have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hp
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hq
      obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hp.1.trans hq.1.symm) hend (Or.inr hdiff)
      exact hgirth L hL3 (by omega) hCL
    rw [Finset.card_image_of_injOn hinj, card_nbWalks G hdeg s0 2 (by omega)]; decide
  have hN02_disj : Disjoint N0 N2 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv2
    rw [Finset.mem_singleton] at hv0; subst hv0
    rw [Finset.mem_image] at hv2
    rcases hv2 with ⟨P, hPmem, hPend⟩
    rw [mem_nbWalks] at hPmem
    exact (hPmem.2.2 0 (by omega)) (hPmem.1.trans hPend.symm)
  have hN02_sub : N0 ∪ N2 ⊆ A := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union] at hv
    rcases hv with hv0 | hv2
    · rw [Finset.mem_singleton] at hv0; subst hv0; rfl
    · rw [Finset.mem_image] at hv2
      rcases hv2 with ⟨P, hPmem, rfl⟩
      rw [mem_nbWalks] at hPmem
      simpa using heven_col 2 P hPmem 2 (le_refl 2)
  have hmaps : ∀ p ∈ nbWalks G s0 8, p ⟨8, by omega⟩ ∈ A \ (N0 ∪ N2) := by
    intro p hp
    rw [Finset.mem_sdiff]
    have hpW := mem_nbWalks.mp hp
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heven_col 8 p hpW 8 (le_refl 8)⟩, ?_⟩
    intro hmem
    rw [Finset.mem_union] at hmem
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
    rcases hmem with hv0 | hv2
    · rw [Finset.mem_singleton] at hv0
      have h08 := hP.2 (hpW.1.trans hv0.symm)
      have := congrArg Fin.val h08; dsimp at this; omega
    · rw [Finset.mem_image] at hv2
      rcases hv2 with ⟨Q, hQmem, hQend⟩
      rw [mem_nbWalks] at hQmem
      have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hQmem
      obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hP hQ (hpW.1.trans hQmem.1.symm) hQend.symm (Or.inl (by omega))
      exact hgirth L hL3 (by omega) hCL
  have h384 : (nbWalks G s0 8).card = 384 := by
    rw [card_nbWalks G hdeg s0 8 (by omega)]; decide
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin 9 → V => p ⟨8, by omega⟩) hmaps] at h384
  have hle : ∑ t ∈ A \ (N0 ∪ N2), ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card ≤
      ∑ _t ∈ A \ (N0 ∪ N2), 4 :=
    Finset.sum_le_sum fun t _ =>
      fiber_le_four_of_girth11 G hdeg (fun L h3 hL => hgirth L h3 (by omega)) hno16 s0 t
  rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr hN02_sub,
    Finset.card_union_of_disjoint hN02_disj, Finset.card_singleton, hN2_card] at hle
  have hbound : 384 ≤ (A.card - (1 + 6)) * 4 := h384.symm.le.trans hle
  omega



end MooreEngine


-- ============================================================================
-- Girth 12 (¬ C₃..C₁₁, ¬ C₁₆) ⇒ 153 ≤ n via depth-5 edge Moore tree B₅(e)
-- ============================================================================

section Girth12EdgeTree
open scoped Classical

private lemma two_other_nb_g12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (v p : V) (hvp : G.Adj v p) :
    ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ G.Adj v x ∧ G.Adj v y := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvp), card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hcard
  have hx : x ∈ (G.neighborFinset v).erase p := by rw [hset]; simp
  have hy : y ∈ (G.neighborFinset v).erase p := by rw [hset]; simp
  exact ⟨x, y, hxy, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1,
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hx).2,
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hy).2⟩

private abbrev Leaf5 := Bool × Bool × Bool × Bool × Bool

private inductive E5Idx : Type
  | l0 (s : Bool)
  | l1 (s a1 : Bool)
  | l2 (s a1 a2 : Bool)
  | l3 (s a1 a2 a3 : Bool)
  | l4 (s a1 a2 a3 a4 : Bool)
  | l5 (s a1 a2 a3 a4 a5 : Bool)
  deriving DecidableEq

private def E5Idx.side : E5Idx → Bool
  | .l0 s => s | .l1 s _ => s | .l2 s _ _ => s
  | .l3 s _ _ _ => s | .l4 s _ _ _ _ => s | .l5 s _ _ _ _ _ => s

private def E5Idx.depth : E5Idx → ℕ
  | .l0 _ => 0 | .l1 _ _ => 1 | .l2 _ _ _ => 2
  | .l3 _ _ _ _ => 3 | .l4 _ _ _ _ _ => 4 | .l5 _ _ _ _ _ _ => 5

private def e5l5 (s : Bool) (a : Leaf5) : E5Idx := .l5 s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

private def e5Equiv : E5Idx ≃
    Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool × Bool) ⊕
    (Bool × Bool × Bool × Bool × Bool) ⊕ (Bool × Bool × Bool × Bool × Bool × Bool) where
  toFun
    | .l0 s => Sum.inl s
    | .l1 s a1 => Sum.inr (Sum.inl (s, a1))
    | .l2 s a1 a2 => Sum.inr (Sum.inr (Sum.inl (s, a1, a2)))
    | .l3 s a1 a2 a3 => Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, a1, a2, a3))))
    | .l4 s a1 a2 a3 a4 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, a1, a2, a3, a4)))))
    | .l5 s a1 a2 a3 a4 a5 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a1, a2, a3, a4, a5)))))
  invFun
    | Sum.inl s => .l0 s
    | Sum.inr (Sum.inl (s, a1)) => .l1 s a1
    | Sum.inr (Sum.inr (Sum.inl (s, a1, a2))) => .l2 s a1 a2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, a1, a2, a3)))) => .l3 s a1 a2 a3
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, a1, a2, a3, a4))))) => .l4 s a1 a2 a3 a4
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, a1, a2, a3, a4, a5))))) => .l5 s a1 a2 a3 a4 a5
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with s | ⟨s,a1⟩ | ⟨s,a1,a2⟩ | ⟨s,a1,a2,a3⟩ | ⟨s,a1,a2,a3,a4⟩ | ⟨s,a1,a2,a3,a4,a5⟩ <;> rfl

private local instance : Fintype E5Idx := Fintype.ofEquiv _ e5Equiv.symm

private lemma card_E5Idx : Fintype.card E5Idx = 126 := by
  rw [Fintype.card_congr e5Equiv]; simp

private structure Edge5MooreTree {V : Type*} (G : SimpleGraph V) where
  T : E5Idx → V
  adj_root : G.Adj (T (.l0 false)) (T (.l0 true))
  adj_l1 : ∀ s a1, G.Adj (T (.l0 s)) (T (.l1 s a1))
  ne_l1_sib : ∀ s, T (.l1 s false) ≠ T (.l1 s true)
  ne_l1_opp : ∀ s a1, T (.l1 s a1) ≠ T (.l0 (!s))
  adj_l2 : ∀ s a1 a2, G.Adj (T (.l1 s a1)) (T (.l2 s a1 a2))
  ne_l2_sib : ∀ s a1, T (.l2 s a1 false) ≠ T (.l2 s a1 true)
  ne_l2_par : ∀ s a1 a2, T (.l2 s a1 a2) ≠ T (.l0 s)
  adj_l3 : ∀ s a1 a2 a3, G.Adj (T (.l2 s a1 a2)) (T (.l3 s a1 a2 a3))
  ne_l3_sib : ∀ s a1 a2, T (.l3 s a1 a2 false) ≠ T (.l3 s a1 a2 true)
  ne_l3_par : ∀ s a1 a2 a3, T (.l3 s a1 a2 a3) ≠ T (.l1 s a1)
  adj_l4 : ∀ s a1 a2 a3 a4, G.Adj (T (.l3 s a1 a2 a3)) (T (.l4 s a1 a2 a3 a4))
  ne_l4_sib : ∀ s a1 a2 a3, T (.l4 s a1 a2 a3 false) ≠ T (.l4 s a1 a2 a3 true)
  ne_l4_par : ∀ s a1 a2 a3 a4, T (.l4 s a1 a2 a3 a4) ≠ T (.l2 s a1 a2)
  adj_l5 : ∀ s a1 a2 a3 a4 a5, G.Adj (T (.l4 s a1 a2 a3 a4)) (T (.l5 s a1 a2 a3 a4 a5))
  ne_l5_sib : ∀ s a1 a2 a3 a4, T (.l5 s a1 a2 a3 a4 false) ≠ T (.l5 s a1 a2 a3 a4 true)
  ne_l5_par : ∀ s a1 a2 a3 a4 a5, T (.l5 s a1 a2 a3 a4 a5) ≠ T (.l3 s a1 a2 a3)

private noncomputable def buildEdge5MooreTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (u0 w0 : V) (he : G.Adj u0 w0) :
    Edge5MooreTree G := by
  let f0 : Bool → V := fun s => if s then w0 else u0
  have he0 : ∀ s, G.Adj (f0 s) (f0 (!s)) := fun s => by cases s <;> simp [f0, he, he.symm]
  let p1 := fun s => Classical.choose (two_other_nb_g12 G hdeg (f0 s) (f0 (!s)) (he0 s))
  let q1 := fun s => Classical.choose (Classical.choose_spec (two_other_nb_g12 G hdeg (f0 s) (f0 (!s)) (he0 s)))
  have h1 := fun s => Classical.choose_spec (Classical.choose_spec (two_other_nb_g12 G hdeg (f0 s) (f0 (!s)) (he0 s)))
  let f1 : Bool → Bool → V := fun s a1 => if a1 then q1 s else p1 s
  have ha1 : ∀ s a1, G.Adj (f0 s) (f1 s a1) := fun s a1 => by cases a1; exact (h1 s).2.2.2.1; exact (h1 s).2.2.2.2
  let p2 := fun s a1 => Classical.choose (two_other_nb_g12 G hdeg (f1 s a1) (f0 s) (ha1 s a1).symm)
  let q2 := fun s a1 => Classical.choose (Classical.choose_spec (two_other_nb_g12 G hdeg (f1 s a1) (f0 s) (ha1 s a1).symm))
  have h2 := fun s a1 => Classical.choose_spec (Classical.choose_spec (two_other_nb_g12 G hdeg (f1 s a1) (f0 s) (ha1 s a1).symm))
  let f2 : Bool → Bool → Bool → V := fun s a1 a2 => if a2 then q2 s a1 else p2 s a1
  have ha2 : ∀ s a1 a2, G.Adj (f1 s a1) (f2 s a1 a2) := fun s a1 a2 => by cases a2; exact (h2 s a1).2.2.2.1; exact (h2 s a1).2.2.2.2
  let p3 := fun s a1 a2 => Classical.choose (two_other_nb_g12 G hdeg (f2 s a1 a2) (f1 s a1) (ha2 s a1 a2).symm)
  let q3 := fun s a1 a2 => Classical.choose (Classical.choose_spec (two_other_nb_g12 G hdeg (f2 s a1 a2) (f1 s a1) (ha2 s a1 a2).symm))
  have h3 := fun s a1 a2 => Classical.choose_spec (Classical.choose_spec (two_other_nb_g12 G hdeg (f2 s a1 a2) (f1 s a1) (ha2 s a1 a2).symm))
  let f3 : Bool → Bool → Bool → Bool → V := fun s a1 a2 a3 => if a3 then q3 s a1 a2 else p3 s a1 a2
  have ha3 : ∀ s a1 a2 a3, G.Adj (f2 s a1 a2) (f3 s a1 a2 a3) := fun s a1 a2 a3 => by cases a3; exact (h3 s a1 a2).2.2.2.1; exact (h3 s a1 a2).2.2.2.2
  let p4 := fun s a1 a2 a3 => Classical.choose (two_other_nb_g12 G hdeg (f3 s a1 a2 a3) (f2 s a1 a2) (ha3 s a1 a2 a3).symm)
  let q4 := fun s a1 a2 a3 => Classical.choose (Classical.choose_spec (two_other_nb_g12 G hdeg (f3 s a1 a2 a3) (f2 s a1 a2) (ha3 s a1 a2 a3).symm))
  have h4 := fun s a1 a2 a3 => Classical.choose_spec (Classical.choose_spec (two_other_nb_g12 G hdeg (f3 s a1 a2 a3) (f2 s a1 a2) (ha3 s a1 a2 a3).symm))
  let f4 : Bool → Bool → Bool → Bool → Bool → V := fun s a1 a2 a3 a4 => if a4 then q4 s a1 a2 a3 else p4 s a1 a2 a3
  have ha4 : ∀ s a1 a2 a3 a4, G.Adj (f3 s a1 a2 a3) (f4 s a1 a2 a3 a4) := fun s a1 a2 a3 a4 => by cases a4; exact (h4 s a1 a2 a3).2.2.2.1; exact (h4 s a1 a2 a3).2.2.2.2
  let p5 := fun s a1 a2 a3 a4 => Classical.choose (two_other_nb_g12 G hdeg (f4 s a1 a2 a3 a4) (f3 s a1 a2 a3) (ha4 s a1 a2 a3 a4).symm)
  let q5 := fun s a1 a2 a3 a4 => Classical.choose (Classical.choose_spec (two_other_nb_g12 G hdeg (f4 s a1 a2 a3 a4) (f3 s a1 a2 a3) (ha4 s a1 a2 a3 a4).symm))
  have h5 := fun s a1 a2 a3 a4 => Classical.choose_spec (Classical.choose_spec (two_other_nb_g12 G hdeg (f4 s a1 a2 a3 a4) (f3 s a1 a2 a3) (ha4 s a1 a2 a3 a4).symm))
  let f5 : Bool → Bool → Bool → Bool → Bool → Bool → V := fun s a1 a2 a3 a4 a5 => if a5 then q5 s a1 a2 a3 a4 else p5 s a1 a2 a3 a4
  exact
    { T := fun
        | .l0 s => f0 s | .l1 s a1 => f1 s a1 | .l2 s a1 a2 => f2 s a1 a2
        | .l3 s a1 a2 a3 => f3 s a1 a2 a3 | .l4 s a1 a2 a3 a4 => f4 s a1 a2 a3 a4
        | .l5 s a1 a2 a3 a4 a5 => f5 s a1 a2 a3 a4 a5
      adj_root := he
      adj_l1 := ha1
      ne_l1_sib := fun s => (h1 s).1
      ne_l1_opp := fun s a1 => by cases a1; exact (h1 s).2.1; exact (h1 s).2.2.1
      adj_l2 := ha2
      ne_l2_sib := fun s a1 => (h2 s a1).1
      ne_l2_par := fun s a1 a2 => by cases a2; exact (h2 s a1).2.1; exact (h2 s a1).2.2.1
      adj_l3 := ha3
      ne_l3_sib := fun s a1 a2 => (h3 s a1 a2).1
      ne_l3_par := fun s a1 a2 a3 => by cases a3; exact (h3 s a1 a2).2.1; exact (h3 s a1 a2).2.2.1
      adj_l4 := ha4
      ne_l4_sib := fun s a1 a2 a3 => (h4 s a1 a2 a3).1
      ne_l4_par := fun s a1 a2 a3 a4 => by cases a4; exact (h4 s a1 a2 a3).2.1; exact (h4 s a1 a2 a3).2.2.1
      adj_l5 := fun s a1 a2 a3 a4 a5 => by cases a5; exact (h5 s a1 a2 a3 a4).2.2.2.1; exact (h5 s a1 a2 a3 a4).2.2.2.2
      ne_l5_sib := fun s a1 a2 a3 a4 => (h5 s a1 a2 a3 a4).1
      ne_l5_par := fun s a1 a2 a3 a4 a5 => by cases a5; exact (h5 s a1 a2 a3 a4).2.1; exact (h5 s a1 a2 a3 a4).2.2.1 }

-- Convert a non-backtracking walk of length k ≤ 11 in girth ≥ 12 into a simple path!
private lemma nb_walk_inj_g12 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G)
    {k : ℕ} (hk : k ≤ 11) (p : Fin (k + 1) → V)
    (hw : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (hnb : ∀ i : ℕ, (hi : i + 2 ≤ k) → p ⟨i, by omega⟩ ≠ p ⟨i + 2, by omega⟩) :
    Function.Injective p := by
  by_contra hni
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, ∃ hi : i + d ≤ k, p ⟨i, by omega⟩ = p ⟨i + d, by omega⟩ := by
    rw [Function.Injective] at hni; push_neg at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    have ha := a.isLt; have hb := b.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.val - a.val, by omega, a.val, by omega, by simpa [show a.val + (b.val - a.val) = b.val by omega] using hab⟩
    · exact ⟨a.val - b.val, by omega, b.val, by omega, by simpa [show b.val + (a.val - b.val) = a.val by omega] using hab.symm⟩
  set d := Nat.find hex
  obtain ⟨hd1, i, hid, heq⟩ := Nat.find_spec hex
  have hd_min : ∀ d' < d, ∀ j, (hj : j + d' ≤ k) → 1 ≤ d' → p ⟨j, by omega⟩ ≠ p ⟨j + d', by omega⟩ := by
    intro d' hd' j hj h1 heq'
    exact Nat.find_min hex hd' ⟨h1, j, hj, heq'⟩
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have : d = 1 ∨ d = 2 := by omega
    rcases this with h1 | h2
    · have hst := hw ⟨i, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
      have hrew : (⟨i + d, by omega⟩ : Fin (k + 1)) = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hrew] at heq; exact hst.ne heq
    · have hrew : (⟨i + d, by omega⟩ : Fin (k + 1)) = ⟨i + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hrew] at heq; exact hnb i (by omega) heq
  haveI : NeZero d := ⟨by omega⟩
  have h1val : ((1 : Fin d) : ℕ) = 1 := by show 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
  have hinj : Function.Injective (fun j : Fin d => p ⟨i + j.val, by omega⟩) := by
    intro a b hab
    by_contra hne
    have ha := a.isLt; have hb := b.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hd_min (b.val - a.val) (by omega) (i + a.val) (by omega) (by omega) (by simpa [show i + a.val + (b.val - a.val) = i + b.val by omega] using hab)
    · exact hd_min (a.val - b.val) (by omega) (i + b.val) (by omega) (by omega) (by simpa [show i + b.val + (a.val - b.val) = i + a.val by omega] using hab.symm)
  refine hgirth d hd3 (by omega) (polygon_copy G (by omega) (fun j : Fin d => p ⟨i + j.val, by omega⟩) hinj ?_)
  intro j
  have hjlt := j.isLt
  by_cases hj : j.val + 1 < d
  · have hsucc : (j + 1).val = j.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hj]
    have hst := hw ⟨i + j.val, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
    simpa [hsucc, Nat.add_assoc] using hst
  · have hjlast : j.val + 1 = d := by omega
    have hzero : (j + 1).val = 0 := by rw [Fin.val_add, h1val, hjlast, Nat.mod_self]
    have hst := hw ⟨i + j.val, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
    have hrew : (⟨i + j.val + 1, by omega⟩ : Fin (k + 1)) = ⟨i + d, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hrew, ← heq] at hst
    simpa [hzero] using hst

private def e5Adj (x y : E5Idx) : Bool :=
  match x, y with
  | .l0 false, .l0 true | .l0 true, .l0 false => true
  | .l0 s, .l1 s' _ | .l1 s' _, .l0 s => s == s'
  | .l1 s a1, .l2 s' b1 _ | .l2 s' b1 _, .l1 s a1 => (s == s') && (a1 == b1)
  | .l2 s a1 a2, .l3 s' b1 b2 _ | .l3 s' b1 b2 _, .l2 s a1 a2 => (s == s') && (a1 == b1) && (a2 == b2)
  | .l3 s a1 a2 a3, .l4 s' b1 b2 b3 _ | .l4 s' b1 b2 b3 _, .l3 s a1 a2 a3 => (s == s') && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .l4 s a1 a2 a3 a4, .l5 s' b1 b2 b3 b4 _ | .l5 s' b1 b2 b3 b4 _, .l4 s a1 a2 a3 a4 => (s == s') && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | _, _ => false

private lemma e5Adj_graph {V : Type*} {G : SimpleGraph V} (M : Edge5MooreTree G) {x y : E5Idx}
    (h : e5Adj x y = true) : G.Adj (M.T x) (M.T y) := by
  cases x <;> cases y <;> simp [e5Adj] at h
  · rename_i s s'; cases s <;> cases s' <;> simp [e5Adj] at h
    · exact M.adj_root
    · exact M.adj_root.symm
  · rcases h with rfl; exact M.adj_l1 _ _
  · rcases h with rfl; exact (M.adj_l1 _ _).symm
  · rcases h with ⟨rfl, rfl⟩; exact M.adj_l2 _ _ _
  · rcases h with ⟨rfl, rfl⟩; exact (M.adj_l2 _ _ _).symm
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact M.adj_l3 _ _ _ _
  · rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact (M.adj_l3 _ _ _ _).symm
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact M.adj_l4 _ _ _ _ _
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact (M.adj_l4 _ _ _ _ _).symm
  · rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact M.adj_l5 _ _ _ _ _ _
  · rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact (M.adj_l5 _ _ _ _ _ _).symm

private lemma e5Adj_nb {V : Type*} {G : SimpleGraph V} (M : Edge5MooreTree G) {x y z : E5Idx}
    (hxy : e5Adj x y = true) (hyz : e5Adj y z = true) (hxz : x ≠ z) : M.T x ≠ M.T z := by
  cases y with
  | l0 s =>
    cases x <;> cases z <;> simp [e5Adj] at hxy hyz
    · rename_i sx sz; cases s <;> cases sx <;> cases sz <;> simp [e5Adj] at hxy hyz <;> exact absurd rfl hxz
    · rename_i sx sz a1; cases s <;> cases sx <;> simp [e5Adj] at hxy hyz
      · rcases hyz with rfl; exact (M.ne_l1_opp false a1).symm
      · rcases hyz with rfl; exact (M.ne_l1_opp true a1).symm
    · rename_i sx a1 sz; cases s <;> cases sz <;> simp [e5Adj] at hxy hyz
      · rcases hxy with rfl; exact M.ne_l1_opp false a1
      · rcases hxy with rfl; exact M.ne_l1_opp true a1
    · rcases hxy with rfl; rcases hyz with rfl
      rename_i a1 b1; cases a1 <;> cases b1
      · exact absurd rfl hxz
      · exact M.ne_l1_sib _
      · exact (M.ne_l1_sib _).symm
      · exact absurd rfl hxz
  | l1 s a1 =>
    cases x <;> cases z <;> simp [e5Adj] at hxy hyz
    · rcases hxy with rfl; rcases hyz with rfl; exact absurd rfl hxz
    · rcases hxy with rfl; rcases hyz with ⟨rfl, rfl⟩; exact (M.ne_l2_par _ _ _).symm
    · rcases hxy with ⟨rfl, rfl⟩; rcases hyz with rfl; exact M.ne_l2_par _ _ _
    · rcases hxy with ⟨rfl, rfl⟩; rcases hyz with ⟨rfl, rfl⟩
      rename_i a2 b2; cases a2 <;> cases b2
      · exact absurd rfl hxz
      · exact M.ne_l2_sib _ _
      · exact (M.ne_l2_sib _ _).symm
      · exact absurd rfl hxz
  | l2 s a1 a2 =>
    cases x <;> cases z <;> simp [e5Adj] at hxy hyz
    · rcases hxy with ⟨rfl, rfl⟩; rcases hyz with ⟨rfl, rfl⟩; exact absurd rfl hxz
    · rcases hxy with ⟨rfl, rfl⟩; rcases hyz with ⟨⟨rfl, rfl⟩, rfl⟩; exact (M.ne_l3_par _ _ _ _).symm
    · rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩; rcases hyz with ⟨rfl, rfl⟩; exact M.ne_l3_par _ _ _ _
    · rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩; rcases hyz with ⟨⟨rfl, rfl⟩, rfl⟩
      rename_i a3 b3; cases a3 <;> cases b3
      · exact absurd rfl hxz
      · exact M.ne_l3_sib _ _ _
      · exact (M.ne_l3_sib _ _ _).symm
      · exact absurd rfl hxz
  | l3 s a1 a2 a3 =>
    cases x <;> cases z <;> simp [e5Adj] at hxy hyz
    · rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩; rcases hyz with ⟨⟨rfl, rfl⟩, rfl⟩; exact absurd rfl hxz
    · rcases hxy with ⟨⟨rfl, rfl⟩, rfl⟩; rcases hyz with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact (M.ne_l4_par _ _ _ _ _).symm
    · rcases hxy with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases hyz with ⟨⟨rfl, rfl⟩, rfl⟩; exact M.ne_l4_par _ _ _ _ _
    · rcases hxy with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases hyz with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      rename_i a4 b4; cases a4 <;> cases b4
      · exact absurd rfl hxz
      · exact M.ne_l4_sib _ _ _ _
      · exact (M.ne_l4_sib _ _ _ _).symm
      · exact absurd rfl hxz
  | l4 s a1 a2 a3 a4 =>
    cases x <;> cases z <;> simp [e5Adj] at hxy hyz
    · rcases hxy with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases hyz with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact absurd rfl hxz
    · rcases hxy with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rcases hyz with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact (M.ne_l5_par _ _ _ _ _ _).symm
    · rcases hxy with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rcases hyz with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; exact M.ne_l5_par _ _ _ _ _ _
    · rcases hxy with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rcases hyz with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rename_i a5 b5; cases a5 <;> cases b5
      · exact absurd rfl hxz
      · exact M.ne_l5_sib _ _ _ _ _
      · exact (M.ne_l5_sib _ _ _ _ _).symm
      · exact absurd rfl hxz
  | l5 s a1 a2 a3 a4 a5 =>
    cases x <;> cases z <;> simp [e5Adj] at hxy hyz
    rcases hxy with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases hyz with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact absurd rfl hxz

private lemma e5Adj_symm {x y : E5Idx} (h : e5Adj x y = true) : e5Adj y x = true := by
  cases x <;> cases y <;> simp [e5Adj] at h ⊢
  · rename_i sx sy; cases sx <;> cases sy <;> simp [e5Adj] at h ⊢
  all_goals simp_all

-- Depth-5 leaf path to l0 s (6 vertices: l5, l4, l3, l2, l1, l0)
private def leaf5ToRoot (s : Bool) (a : Leaf5) : Fin 6 → E5Idx
  | ⟨0, _⟩ => .l5 s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  | ⟨1, _⟩ => .l4 s a.1 a.2.1 a.2.2.1 a.2.2.2.1
  | ⟨2, _⟩ => .l3 s a.1 a.2.1 a.2.2.1
  | ⟨3, _⟩ => .l2 s a.1 a.2.1
  | ⟨4, _⟩ => .l1 s a.1
  | ⟨5, _⟩ => .l0 s

private lemma leaf5ToRoot_adj (s : Bool) (a : Leaf5) (i : Fin 5) :
    e5Adj (leaf5ToRoot s a i.castSucc) (leaf5ToRoot s a i.succ) = true := by
  fin_cases i <;> simp [leaf5ToRoot, e5Adj]

-- LCA depth of two 5-bit leaves a, b ∈ Leaf5 (0 = differ at bit 1, ..., 5 = equal)
private def lca5 (a b : Leaf5) : ℕ :=
  if a.1 ≠ b.1 then 0
  else if a.2.1 ≠ b.2.1 then 1
  else if a.2.2.1 ≠ b.2.2.1 then 2
  else if a.2.2.2.1 ≠ b.2.2.2.1 then 3
  else if a.2.2.2.2 ≠ b.2.2.2.2 then 4
  else 5

private def d5 (a b : Leaf5) : ℕ := 2 * (5 - lca5 a b)

private lemma lca5_le_5 (a b : Leaf5) : lca5 a b ≤ 5 := by
  unfold lca5; split_ifs <;> omega

private lemma lca5_eq_5_iff (a b : Leaf5) : lca5 a b = 5 ↔ a = b := by
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  unfold lca5; split_ifs <;> simp_all

private lemma leaf5ToRoot_depth (s : Bool) (a : Leaf5) (i : Fin 6) :
    (leaf5ToRoot s a i).depth = 5 - i.val := by
  fin_cases i <;> rfl

private lemma leaf5ToRoot_side (s : Bool) (a : Leaf5) (i : Fin 6) :
    (leaf5ToRoot s a i).side = s := by
  fin_cases i <;> rfl

private lemma leaf5ToRoot_eq_at_lca (s : Bool) (a b : Leaf5) :
    leaf5ToRoot s a ⟨5 - lca5 a b, by have := lca5_le_5 a b; omega⟩ =
    leaf5ToRoot s b ⟨5 - lca5 a b, by have := lca5_le_5 a b; omega⟩ := by
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  by_cases h1 : a1 ≠ b1
  · have hl : lca5 (a1,a2,a3,a4,a5) (b1,b2,b3,b4,b5) = 0 := by simp [lca5, h1]
    simp only [hl]; rfl
  · rw [not_ne_iff] at h1; subst h1
    by_cases h2 : a2 ≠ b2
    · have hl : lca5 (a1,a2,a3,a4,a5) (a1,b2,b3,b4,b5) = 1 := by simp [lca5, h2]
      simp only [hl]; rfl
    · rw [not_ne_iff] at h2; subst h2
      by_cases h3 : a3 ≠ b3
      · have hl : lca5 (a1,a2,a3,a4,a5) (a1,a2,b3,b4,b5) = 2 := by simp [lca5, h3]
        simp only [hl]; rfl
      · rw [not_ne_iff] at h3; subst h3
        by_cases h4 : a4 ≠ b4
        · have hl : lca5 (a1,a2,a3,a4,a5) (a1,a2,a3,b4,b5) = 3 := by simp [lca5, h4]
          simp only [hl]; rfl
        · rw [not_ne_iff] at h4; subst h4
          by_cases h5 : a5 ≠ b5
          · have hl : lca5 (a1,a2,a3,a4,a5) (a1,a2,a3,a4,b5) = 4 := by simp [lca5, h5]
            simp only [hl]; rfl
          · rw [not_ne_iff] at h5; subst h5; rfl

private lemma leaf5ToRoot_ne_below_lca (s : Bool) (a b : Leaf5) (i j : Fin 6)
    (hi : i.val < 5 - lca5 a b) (hj : j.val < 5 - lca5 a b) :
    leaf5ToRoot s a i ≠ leaf5ToRoot s b j := by
  intro heq
  have hij : i = j := by
    have hd := congrArg E5Idx.depth heq
    have hi6 := i.isLt; have hj6 := j.isLt
    simp only [leaf5ToRoot_depth] at hd; exact Fin.ext (by omega)
  subst hij
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  fin_cases i <;> simp only [leaf5ToRoot, E5Idx.l5.injEq, E5Idx.l4.injEq, E5Idx.l3.injEq, E5Idx.l2.injEq, E5Idx.l1.injEq] at heq <;>
    simp only [lca5] at hi <;> split_ifs at hi <;> simp_all

-- Tree path in E5Idx from e5l5 s a to e5l5 s b of length d5 a b
private def leaf5Path (s : Bool) (a b : Leaf5) (i : Fin (d5 a b + 1)) : E5Idx :=
  if h : i.val ≤ 5 - lca5 a b then
    leaf5ToRoot s a ⟨i.val, by have := lca5_le_5 a b; omega⟩
  else
    leaf5ToRoot s b ⟨d5 a b - i.val, by unfold d5 at *; have := lca5_le_5 a b; omega⟩

private lemma leaf5Path_start (s : Bool) (a b : Leaf5) :
    leaf5Path s a b ⟨0, by omega⟩ = e5l5 s a := by
  simp [leaf5Path, leaf5ToRoot, e5l5]

private lemma leaf5Path_end (s : Bool) (a b : Leaf5) :
    leaf5Path s a b ⟨d5 a b, by omega⟩ = e5l5 s b := by
  unfold leaf5Path
  by_cases h : d5 a b ≤ 5 - lca5 a b
  · have h5 : lca5 a b = 5 := by unfold d5 at h; have := lca5_le_5 a b; omega
    have hab : a = b := (lca5_eq_5_iff a b).mp h5
    subst hab; simp [d5, h5, leaf5ToRoot, e5l5]
  · simp [h, leaf5ToRoot, e5l5]

private lemma leaf5Path_side (s : Bool) (a b : Leaf5) (i : Fin (d5 a b + 1)) :
    (leaf5Path s a b i).side = s := by
  unfold leaf5Path; split_ifs <;> exact leaf5ToRoot_side _ _ _

private lemma leaf5Path_inj (s : Bool) (a b : Leaf5) :
    Function.Injective (leaf5Path s a b) := by
  intro i j hij
  have hL := lca5_le_5 a b
  have hd5 : d5 a b = 2 * (5 - lca5 a b) := rfl
  have hilt : i.val < 2 * (5 - lca5 a b) + 1 := i.isLt
  have hjlt : j.val < 2 * (5 - lca5 a b) + 1 := j.isLt
  unfold leaf5Path at hij
  split_ifs at hij with hi hj hj
  · have hd := congrArg E5Idx.depth hij
    simp only [leaf5ToRoot_depth] at hd; exact Fin.ext (by omega)
  · have hlt : d5 a b - j.val < 5 - lca5 a b := by omega
    by_cases hieq : i.val = 5 - lca5 a b
    · have hd := congrArg E5Idx.depth hij; simp only [leaf5ToRoot_depth] at hd; omega
    · exact absurd hij (leaf5ToRoot_ne_below_lca s a b ⟨i.val, by omega⟩ ⟨d5 a b - j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega))
  · have hlt : d5 a b - i.val < 5 - lca5 a b := by omega
    by_cases hjeq : j.val = 5 - lca5 a b
    · have hd := congrArg E5Idx.depth hij; simp only [leaf5ToRoot_depth] at hd; omega
    · exact absurd hij.symm (leaf5ToRoot_ne_below_lca s a b ⟨j.val, by omega⟩ ⟨d5 a b - i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega))
  · have hd := congrArg E5Idx.depth hij
    simp only [leaf5ToRoot_depth] at hd; exact Fin.ext (by omega)

private lemma leaf5Path_adj (s : Bool) (a b : Leaf5) (i : Fin (d5 a b)) :
    e5Adj (leaf5Path s a b i.castSucc) (leaf5Path s a b i.succ) = true := by
  have hL := lca5_le_5 a b
  have hilt : i.val < d5 a b := i.isLt
  have hd5 : d5 a b = 2 * (5 - lca5 a b) := rfl
  unfold leaf5Path
  by_cases h1 : i.val + 1 ≤ 5 - lca5 a b
  · have h0 : i.val ≤ 5 - lca5 a b := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
    exact leaf5ToRoot_adj s a ⟨i.val, by omega⟩
  · by_cases h0 : i.val ≤ 5 - lca5 a b
    · have hieq : i.val = 5 - lca5 a b := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
      have hidx1 : (⟨i.val, by omega⟩ : Fin 6) = ⟨5 - lca5 a b, by omega⟩ := Fin.ext hieq
      rw [hidx1, leaf5ToRoot_eq_at_lca s a b]
      have hstep := leaf5ToRoot_adj s b ⟨(5 - lca5 a b) - 1, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
      have heq1 : (⟨(5 - lca5 a b) - 1, by omega⟩ : Fin 6) = ⟨d5 a b - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨(5 - lca5 a b) - 1 + 1, by omega⟩ : Fin 6) = ⟨5 - lca5 a b, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at hstep
      exact e5Adj_symm hstep
    · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
      have hstep := leaf5ToRoot_adj s b ⟨d5 a b - (i.val + 1), by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
      have heq2 : (⟨d5 a b - (i.val + 1) + 1, by omega⟩ : Fin 6) = ⟨d5 a b - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq2] at hstep
      exact e5Adj_symm hstep

-- Now prove e5_injective using leaf5Path + root edge!
-- Every node t ∈ E5Idx lies on leaf5ToRoot t.side (e5Extend t) at index 5 - t.depth!
private def e5Extend : E5Idx → Leaf5
  | .l0 _ => (false, false, false, false, false)
  | .l1 _ a1 => (a1, false, false, false, false)
  | .l2 _ a1 a2 => (a1, a2, false, false, false)
  | .l3 _ a1 a2 a3 => (a1, a2, a3, false, false)
  | .l4 _ a1 a2 a3 a4 => (a1, a2, a3, a4, false)
  | .l5 _ a1 a2 a3 a4 a5 => (a1, a2, a3, a4, a5)

private lemma leaf5ToRoot_e5Extend (t : E5Idx) :
    leaf5ToRoot t.side (e5Extend t) ⟨5 - t.depth, by omega⟩ = t := by
  cases t <;> rfl

private lemma e5_injective {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G) (M : Edge5MooreTree G) :
    Function.Injective M.T := by
  intro x y hxy
  by_contra hne
  by_cases hs : x.side = y.side
  · let s := x.side
    let ax := e5Extend x; let ay := e5Extend y
    let ix := 5 - x.depth; let iy := 5 - y.depth
    have hix : ix ≤ 5 := by dsimp [ix]; omega
    have hiy : iy ≤ 5 := by dsimp [iy]; omega
    have hx : leaf5ToRoot s ax ⟨ix, by omega⟩ = x := leaf5ToRoot_e5Extend x
    have hy : leaf5ToRoot s ay ⟨iy, by omega⟩ = y := by
      have := leaf5ToRoot_e5Extend y; simpa [s, hs, iy] using this
    have hexm : ∃ m : ℕ, ∃ hm : m ≤ 5, ix ≤ m ∧ iy ≤ m ∧
        leaf5ToRoot s ax ⟨m, by omega⟩ = leaf5ToRoot s ay ⟨m, by omega⟩ :=
      ⟨5, le_rfl, hix, hiy, rfl⟩
    have hmspec := Nat.find_spec hexm
    set m := Nat.find hexm
    obtain ⟨hm5, hmix, hmiy, hmeq⟩ := hmspec
    let k := (m - ix) + (m - iy)
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hmx : m = ix := by dsimp [k] at h0; omega
      have hmy : m = iy := by dsimp [k] at h0; omega
      have hxy' : x = y := calc
        x = leaf5ToRoot s ax ⟨ix, by omega⟩ := hx.symm
        _ = leaf5ToRoot s ax ⟨m, by omega⟩ := by congr 1; exact Fin.ext hmx.symm
        _ = leaf5ToRoot s ay ⟨m, by omega⟩ := hmeq
        _ = leaf5ToRoot s ay ⟨iy, by omega⟩ := by congr 1; exact Fin.ext hmy
        _ = y := hy
      exact hne hxy'
    have hk11 : k ≤ 11 := by dsimp [k]; omega
    let q : Fin (k + 1) → E5Idx := fun i =>
      if h : i.val ≤ m - ix then leaf5ToRoot s ax ⟨ix + i.val, by omega⟩
      else leaf5ToRoot s ay ⟨iy + (k - i.val), by dsimp [k]; omega⟩
    have hq_adj : ∀ i : Fin k, e5Adj (q i.castSucc) (q i.succ) = true := by
      intro i; have hilt : i.val < k := i.isLt; unfold q
      by_cases h1 : i.val + 1 ≤ m - ix
      · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ m - ix by omega, h1, ↓reduceDIte]
        have hst := leaf5ToRoot_adj s ax ⟨ix + i.val, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
        have hadd : ix + i.val + 1 = ix + (i.val + 1) := by omega
        simpa [hadd] using hst
      · by_cases h0 : i.val ≤ m - ix
        · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have ha : (⟨ix + i.val, by omega⟩ : Fin 6) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha, hmeq]
          have hst := leaf5ToRoot_adj s ay ⟨iy + (k - (i.val + 1)), by dsimp [k]; omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
          have hb : (⟨iy + (k - (i.val + 1)) + 1, by dsimp [k]; omega⟩ : Fin 6) = ⟨m, by omega⟩ := Fin.ext (by dsimp; dsimp [k]; omega)
          rw [hb] at hst; exact e5Adj_symm hst
        · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hst := leaf5ToRoot_adj s ay ⟨iy + (k - (i.val + 1)), by dsimp [k]; omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
          have hb : (⟨iy + (k - (i.val + 1)) + 1, by dsimp [k]; omega⟩ : Fin 6) = ⟨iy + (k - i.val), by dsimp [k]; omega⟩ := Fin.ext (by dsimp; dsimp [k]; omega)
          rw [hb] at hst; exact e5Adj_symm hst
    have hq_nb : ∀ i : ℕ, (hi : i + 2 ≤ k) → q ⟨i, by omega⟩ ≠ q ⟨i + 2, by omega⟩ := by
      intro i hi heq; unfold q at heq
      split_ifs at heq with h0 h2 h2 <;> dsimp only at h0 h2
      · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; omega
      · by_cases hieq : i = m - ix
        · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; dsimp [k] at *; omega
        · have hi1 : i + 1 = m - ix := by omega
          have hmgt : ix ≤ m - 1 ∧ iy ≤ m - 1 := by dsimp [k] at hi; omega
          have ha : (⟨ix + i, by omega⟩ : Fin 6) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hb : (⟨iy + (k - (i + 2)), by dsimp [k]; omega⟩ : Fin 6) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; dsimp [k]; omega)
          rw [ha, hb] at heq
          exact Nat.find_min hexm (show m - 1 < m by omega) ⟨by omega, hmgt.1, hmgt.2, heq⟩
      · omega
      · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; dsimp [k] at *; omega
    have hinj := nb_walk_inj_g12 hgirth hk11 (fun i => M.T (q i))
      (fun i => e5Adj_graph M (hq_adj i))
      (fun i hi => e5Adj_nb M (hq_adj ⟨i, by omega⟩) (hq_adj ⟨i + 1, by omega⟩) (hq_nb i hi))
    have h0 : q ⟨0, by omega⟩ = x := by
      unfold q; simp only [Nat.zero_le, ↓reduceDIte, Nat.add_zero]; exact hx
    have hk_end : q ⟨k, by omega⟩ = y := by
      unfold q
      by_cases h : k ≤ m - ix
      · simp only [h, ↓reduceDIte]
        have hmy : m = iy := by dsimp [k] at h; omega
        have ha : (⟨ix + k, by omega⟩ : Fin 6) = ⟨m, by omega⟩ := Fin.ext (by dsimp; dsimp [k] at *; omega)
        have hb : (⟨m, by omega⟩ : Fin 6) = ⟨iy, by omega⟩ := Fin.ext hmy
        rw [ha, hmeq, hb]; exact hy
      · simp only [h, ↓reduceDIte, Nat.sub_self, Nat.add_zero]; exact hy
    have h0k : (⟨0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := hinj (by dsimp only; rw [h0, hk_end, hxy])
    have : (0 : ℕ) = k := congrArg Fin.val h0k
    omega
  · let sx := x.side; let sy := y.side
    have hsy : sy = !sx := by cases h1 : x.side <;> cases h2 : y.side <;> simp_all [sx, sy]
    let ax := e5Extend x; let ay := e5Extend y
    let dx := x.depth; let dy := y.depth
    have hdx : dx ≤ 5 := by cases x <;> simp [dx, E5Idx.depth]
    have hdy : dy ≤ 5 := by cases y <;> simp [dy, E5Idx.depth]
    have hx : leaf5ToRoot sx ax ⟨5 - dx, by omega⟩ = x := leaf5ToRoot_e5Extend x
    have hy : leaf5ToRoot sy ay ⟨5 - dy, by omega⟩ = y := leaf5ToRoot_e5Extend y
    let k := dx + 1 + dy
    have hk11 : k ≤ 11 := by dsimp [k]; omega
    let q : Fin (k + 1) → E5Idx := fun i =>
      if h : i.val ≤ dx then leaf5ToRoot sx ax ⟨5 - dx + i.val, by omega⟩
      else leaf5ToRoot sy ay ⟨5 - (i.val - (dx + 1)), by dsimp [k]; omega⟩
    have hq_adj : ∀ i : Fin k, e5Adj (q i.castSucc) (q i.succ) = true := by
      intro i; have hilt : i.val < k := i.isLt; unfold q
      by_cases h1 : i.val + 1 ≤ dx
      · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ dx by omega, h1, ↓reduceDIte]
        have hst := leaf5ToRoot_adj sx ax ⟨5 - dx + i.val, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
        have hadd : 5 - dx + i.val + 1 = 5 - dx + (i.val + 1) := by omega
        simpa [hadd] using hst
      · by_cases h0 : i.val ≤ dx
        · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have ha : (⟨5 - dx + i.val, by omega⟩ : Fin 6) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
          have hb : (⟨5 - (i.val + 1 - (dx + 1)), by dsimp [k]; omega⟩ : Fin 6) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha, hb]; simp [leaf5ToRoot, hsy]; cases sx <;> rfl
        · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hst := leaf5ToRoot_adj sy ay ⟨5 - (i.val + 1 - (dx + 1)), by dsimp [k]; omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
          have hb : (⟨5 - (i.val + 1 - (dx + 1)) + 1, by dsimp [k]; omega⟩ : Fin 6) = ⟨5 - (i.val - (dx + 1)), by dsimp [k]; omega⟩ := Fin.ext (by dsimp; dsimp [k] at *; omega)
          rw [hb] at hst; exact e5Adj_symm hst
    have hq_nb : ∀ i : ℕ, (hi : i + 2 ≤ k) → q ⟨i, by omega⟩ ≠ q ⟨i + 2, by omega⟩ := by
      intro i hi heq; unfold q at heq
      split_ifs at heq with h0 h2 h2 <;> dsimp only at h0 h2
      · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; omega
      · have hsd := congrArg E5Idx.side heq; simp only [leaf5ToRoot_side] at hsd; exact hs hsd
      · omega
      · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; dsimp [k] at *; omega
    have hinj := nb_walk_inj_g12 hgirth hk11 (fun i => M.T (q i))
      (fun i => e5Adj_graph M (hq_adj i))
      (fun i hi => e5Adj_nb M (hq_adj ⟨i, by omega⟩) (hq_adj ⟨i + 1, by omega⟩) (hq_nb i hi))
    have h0 : q ⟨0, by omega⟩ = x := by
      unfold q; simp only [Nat.zero_le, ↓reduceDIte, Nat.add_zero]; exact hx
    have hk_end : q ⟨k, by omega⟩ = y := by
      unfold q; simp only [show ¬ (k ≤ dx) by dsimp [k]; omega, ↓reduceDIte]
      have hb : (⟨5 - (k - (dx + 1)), by dsimp [k]; omega⟩ : Fin 6) = ⟨5 - dy, by omega⟩ := Fin.ext (by dsimp; dsimp [k]; omega)
      rw [hb]; exact hy
    have h0k : (⟨0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := hinj (by dsimp only; rw [h0, hk_end, hxy])
    have : (0 : ℕ) = k := congrArg Fin.val h0k
    dsimp [k] at this; omega

private lemma e5_leaf_adj_in_tree {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G) (M : Edge5MooreTree G)
    (s : Bool) (a : Leaf5) (t : E5Idx) (hadj : G.Adj (M.T (e5l5 s a)) (M.T t)) :
    t = .l4 s a.1 a.2.1 a.2.2.1 a.2.2.2.1 ∨ ∃ b : Leaf5, t = e5l5 (!s) b := by
  by_cases hopp : t.side = !s ∧ t.depth = 5
  · cases t with
    | l0 _ | l1 _ _ | l2 _ _ _ | l3 _ _ _ _ | l4 _ _ _ _ _ => simp [E5Idx.depth] at hopp
    | l5 s' b1 b2 b3 b4 b5 =>
      have hs' : s' = !s := hopp.1
      subst hs'; exact Or.inr ⟨(b1, b2, b3, b4, b5), rfl⟩
  · by_cases hpar : t = .l4 s a.1 a.2.1 a.2.2.1 a.2.2.2.1
    · exact Or.inl hpar
    · exfalso
      by_cases hs : t.side = s
      · let at' := e5Extend t
        let it := 5 - t.depth
        have hit : it ≤ 5 := by dsimp [it]; omega
        have ht : leaf5ToRoot s at' ⟨it, by omega⟩ = t := by
          have := leaf5ToRoot_e5Extend t; simpa [hs, it] using this
        have hexm : ∃ m : ℕ, ∃ hm : m ≤ 5, it ≤ m ∧
            leaf5ToRoot s a ⟨m, by omega⟩ = leaf5ToRoot s at' ⟨m, by omega⟩ := ⟨5, le_rfl, hit, rfl⟩
        have hmspec := Nat.find_spec hexm
        set m := Nat.find hexm
        obtain ⟨hm5, hmit, hmeq⟩ := hmspec
        let d := m + (m - it)
        have hd2 : 2 ≤ d := by
          by_contra hlt
          have h01 : d = 0 ∨ d = 1 := by dsimp [d] at *; omega
          rcases h01 with h0 | h1
          · have hm0 : m = 0 := by dsimp [d] at h0; omega
            have hit0 : it = 0 := by dsimp [d] at h0; omega
            have hat : e5l5 s a = t := calc
              e5l5 s a = leaf5ToRoot s a ⟨0, by omega⟩ := rfl
              _ = leaf5ToRoot s a ⟨m, by omega⟩ := by congr 1; exact Fin.ext hm0.symm
              _ = leaf5ToRoot s at' ⟨m, by omega⟩ := hmeq
              _ = leaf5ToRoot s at' ⟨it, by omega⟩ := by congr 1; exact Fin.ext (by dsimp; omega)
              _ = t := ht
            exact hadj.ne (congrArg M.T hat)
          · have hm1 : m = 1 ∧ it = 1 := by dsimp [d] at h1; omega
            have hpt : E5Idx.l4 s a.1 a.2.1 a.2.2.1 a.2.2.2.1 = t := calc
              E5Idx.l4 s a.1 a.2.1 a.2.2.1 a.2.2.2.1 = leaf5ToRoot s a ⟨1, by omega⟩ := rfl
              _ = leaf5ToRoot s a ⟨m, by omega⟩ := by congr 1; exact Fin.ext hm1.1.symm
              _ = leaf5ToRoot s at' ⟨m, by omega⟩ := hmeq
              _ = leaf5ToRoot s at' ⟨it, by omega⟩ := by congr 1; exact Fin.ext (by dsimp; omega)
              _ = t := ht
            exact hpar hpt.symm
        have hd10 : d ≤ 10 := by dsimp [d]; omega
        let q : Fin (d + 1) → E5Idx := fun i =>
          if h : i.val ≤ m then leaf5ToRoot s a ⟨i.val, by omega⟩
          else leaf5ToRoot s at' ⟨it + (d - i.val), by dsimp [d]; omega⟩
        have hq_adj : ∀ i : Fin d, e5Adj (q i.castSucc) (q i.succ) = true := by
          intro i; have hilt : i.val < d := i.isLt; unfold q
          by_cases h1 : i.val + 1 ≤ m
          · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ m by omega, h1, ↓reduceDIte]
            exact leaf5ToRoot_adj s a ⟨i.val, by omega⟩
          · by_cases h0 : i.val ≤ m
            · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              have ha : (⟨i.val, by omega⟩ : Fin 6) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hmeq]
              have hst := leaf5ToRoot_adj s at' ⟨it + (d - (i.val + 1)), by dsimp [d]; omega⟩
              simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
              have hb : (⟨it + (d - (i.val + 1)) + 1, by dsimp [d]; omega⟩ : Fin 6) = ⟨m, by omega⟩ := Fin.ext (by dsimp; dsimp [d]; omega)
              rw [hb] at hst; exact e5Adj_symm hst
            · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              have hst := leaf5ToRoot_adj s at' ⟨it + (d - (i.val + 1)), by dsimp [d]; omega⟩
              simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
              have hb : (⟨it + (d - (i.val + 1)) + 1, by dsimp [d]; omega⟩ : Fin 6) = ⟨it + (d - i.val), by dsimp [d]; omega⟩ := Fin.ext (by dsimp; dsimp [d]; omega)
              rw [hb] at hst; exact e5Adj_symm hst
        have hq_nb : ∀ i : ℕ, (hi : i + 2 ≤ d) → q ⟨i, by omega⟩ ≠ q ⟨i + 2, by omega⟩ := by
          intro i hi heq; unfold q at heq
          split_ifs at heq with h0 h2 h2 <;> dsimp only at h0 h2
          · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; omega
          · by_cases hieq : i = m
            · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; dsimp [d] at *; omega
            · have hi1 : i + 1 = m := by omega
              have ha : (⟨i, by omega⟩ : Fin 6) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : (⟨it + (d - (i + 2)), by dsimp [d]; omega⟩ : Fin 6) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; dsimp [d]; omega)
              rw [ha, hb] at heq
              exact Nat.find_min hexm (show m - 1 < m by omega) ⟨by omega, by dsimp [d] at hi; omega, heq⟩
          · omega
          · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; dsimp [d] at *; omega
        have hq_inj := nb_walk_inj_g12 hgirth (by omega) (fun i => M.T (q i))
          (fun i => e5Adj_graph M (hq_adj i))
          (fun i hi => e5Adj_nb M (hq_adj ⟨i, by omega⟩) (hq_adj ⟨i + 1, by omega⟩) (hq_nb i hi))
        haveI : NeZero (d + 1) := ⟨by omega⟩
        have h1val : ((1 : Fin (d + 1)) : ℕ) = 1 := by change 1 % (d + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
        refine hgirth (d + 1) (by omega) (by omega) (polygon_copy G (by omega) (fun i : Fin (d + 1) => M.T (q i)) hq_inj ?_)
        intro i; have hilt := i.isLt
        by_cases hi : i.val < d
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
          have hstep := e5Adj_graph M (hq_adj ⟨i.val, hi⟩)
          have h1 : (⟨i.val, hi⟩ : Fin d).castSucc = i := Fin.ext rfl
          have h2 : (⟨i.val, hi⟩ : Fin d).succ = i + 1 := Fin.ext hsucc.symm
          rwa [h1, h2] at hstep
        · have hilast : i.val = d := by omega
          have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hilast, Nat.mod_self]
          have hi_eq : q i = q ⟨d, by omega⟩ := congrArg q (Fin.ext hilast)
          have h0_eq : q (i + 1) = q ⟨0, by omega⟩ := congrArg q (Fin.ext hzero)
          rw [hi_eq, h0_eq]
          have hq0 : q ⟨0, by omega⟩ = e5l5 s a := by simp [q, leaf5ToRoot, e5l5]
          have hqd : q ⟨d, by omega⟩ = t := by
            unfold q
            by_cases h : d ≤ m
            · simp only [h, ↓reduceDIte]
              have hmit' : m = it := by dsimp [d] at h; omega
              have ha : (⟨d, by omega⟩ : Fin 6) = ⟨m, by omega⟩ := Fin.ext (by dsimp; dsimp [d] at *; omega)
              have hb : (⟨m, by omega⟩ : Fin 6) = ⟨it, by omega⟩ := Fin.ext hmit'
              rw [ha, hmeq, hb]; exact ht
            · simp only [h, ↓reduceDIte, Nat.sub_self, Nat.add_zero]; exact ht
          rw [hq0, hqd]; exact hadj.symm
      · have hs' : t.side = !s := by cases s <;> cases h : t.side <;> simp_all
        have htd : t.depth ≤ 4 := by
          have h5 : t.depth ≤ 5 := by cases t <;> simp [E5Idx.depth]
          have hne5 : t.depth ≠ 5 := fun h => hopp ⟨hs', h⟩
          omega
        let at' := e5Extend t
        have ht : leaf5ToRoot (!s) at' ⟨5 - t.depth, by omega⟩ = t := by
          have := leaf5ToRoot_e5Extend t; simpa [hs'] using this
        let d := 6 + t.depth
        let q : Fin (d + 1) → E5Idx := fun i =>
          if h : i.val ≤ 5 then leaf5ToRoot s a ⟨i.val, by omega⟩
          else leaf5ToRoot (!s) at' ⟨5 - (i.val - 6), by dsimp [d]; omega⟩
        have hq_adj : ∀ i : Fin d, e5Adj (q i.castSucc) (q i.succ) = true := by
          intro i; have hilt : i.val < d := i.isLt; unfold q
          by_cases h1 : i.val + 1 ≤ 5
          · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ 5 by omega, h1, ↓reduceDIte]
            exact leaf5ToRoot_adj s a ⟨i.val, by omega⟩
          · by_cases h0 : i.val ≤ 5
            · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              have ha : (⟨i.val, by omega⟩ : Fin 6) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
              have hb : (⟨5 - (i.val + 1 - 6), by dsimp [d]; omega⟩ : Fin 6) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]; simp [leaf5ToRoot]; cases s <;> rfl
            · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              have hst := leaf5ToRoot_adj (!s) at' ⟨5 - (i.val + 1 - 6), by dsimp [d]; omega⟩
              simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
              have hb : (⟨5 - (i.val + 1 - 6) + 1, by dsimp [d]; omega⟩ : Fin 6) = ⟨5 - (i.val - 6), by dsimp [d]; omega⟩ := Fin.ext (by dsimp; dsimp [d] at *; omega)
              rw [hb] at hst; exact e5Adj_symm hst
        have hq_nb : ∀ i : ℕ, (hi : i + 2 ≤ d) → q ⟨i, by omega⟩ ≠ q ⟨i + 2, by omega⟩ := by
          intro i hi heq; unfold q at heq
          split_ifs at heq with h0 h2 h2 <;> dsimp only at h0 h2
          · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; omega
          · have hsd := congrArg E5Idx.side heq; simp only [leaf5ToRoot_side] at hsd; cases s <;> simp at hsd
          · omega
          · have hd := congrArg E5Idx.depth heq; simp only [leaf5ToRoot_depth] at hd; dsimp [d] at *; omega
        have hq_inj := nb_walk_inj_g12 hgirth (by dsimp [d]; omega) (fun i => M.T (q i))
          (fun i => e5Adj_graph M (hq_adj i))
          (fun i hi => e5Adj_nb M (hq_adj ⟨i, by omega⟩) (hq_adj ⟨i + 1, by omega⟩) (hq_nb i hi))
        haveI : NeZero (d + 1) := ⟨by omega⟩
        have h1val : ((1 : Fin (d + 1)) : ℕ) = 1 := by change 1 % (d + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
        refine hgirth (d + 1) (by dsimp [d]; omega) (by dsimp [d]; omega) (polygon_copy G (by dsimp [d]; omega) (fun i : Fin (d + 1) => M.T (q i)) hq_inj ?_)
        intro i; have hilt := i.isLt
        by_cases hi : i.val < d
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
          have hstep := e5Adj_graph M (hq_adj ⟨i.val, hi⟩)
          have h1 : (⟨i.val, hi⟩ : Fin d).castSucc = i := Fin.ext rfl
          have h2 : (⟨i.val, hi⟩ : Fin d).succ = i + 1 := Fin.ext hsucc.symm
          rwa [h1, h2] at hstep
        · have hilast : i.val = d := by omega
          have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, hilast, Nat.mod_self]
          have hi_eq : q i = q ⟨d, by omega⟩ := congrArg q (Fin.ext hilast)
          have h0_eq : q (i + 1) = q ⟨0, by omega⟩ := congrArg q (Fin.ext hzero)
          rw [hi_eq, h0_eq]
          have hq0 : q ⟨0, by omega⟩ = e5l5 s a := by simp [q, leaf5ToRoot, e5l5]
          have hqd : q ⟨d, by omega⟩ = t := by
            unfold q; simp only [show ¬ (d ≤ 5) by dsimp [d]; omega, ↓reduceDIte]
            have hb : (⟨5 - (d - 6), by dsimp [d]; omega⟩ : Fin 6) = ⟨5 - t.depth, by omega⟩ := Fin.ext (by dsimp; dsimp [d]; omega)
            rw [hb]; exact ht
          rw [hq0, hqd]; exact hadj.symm

private lemma e5_pair_cycle {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G) (M : Edge5MooreTree G)
    (a b a' b' : Leaf5) (hne : (a, b) ≠ (a', b'))
    (h1 : G.Adj (M.T (e5l5 false a)) (M.T (e5l5 true b)))
    (h2 : G.Adj (M.T (e5l5 false a')) (M.T (e5l5 true b'))) :
    cycleGraph (d5 a a' + d5 b b' + 2) ⊑ G := by
  have hTinj := e5_injective hgirth M
  have hne_sum : 2 ≤ d5 a a' + d5 b b' := by
    by_contra hlt
    have h0 : d5 a a' = 0 ∧ d5 b b' = 0 := by unfold d5 at *; have := lca5_le_5 a a'; have := lca5_le_5 b b'; omega
    have ha : a = a' := (lca5_eq_5_iff a a').mp (by unfold d5 at h0; have := lca5_le_5 a a'; omega)
    have hb : b = b' := (lca5_eq_5_iff b b').mp (by unfold d5 at h0; have := lca5_le_5 b b'; omega)
    exact hne (by rw [ha, hb])
  let du := d5 a a'; let dw := d5 b b'; let L := du + dw + 2
  haveI : NeZero L := ⟨by omega⟩
  have h1val : ((1 : Fin L) : ℕ) = 1 := by change 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  have hdw_sym : d5 b' b = dw := by
    have : lca5 b' b = lca5 b b' := by
      rcases b with ⟨b1,b2,b3,b4,b5⟩; rcases b' with ⟨c1,c2,c3,c4,c5⟩
      dsimp only [lca5]; split_ifs <;> simp_all
    simp [dw, d5, this]
  let cyc : Fin L → E5Idx := fun i =>
    if h : i.val ≤ du then leaf5Path false a a' ⟨i.val, by omega⟩
    else leaf5Path true b' b ⟨i.val - (du + 1), by have := i.isLt; omega⟩
  have hcyc_inj : Function.Injective cyc := by
    intro i j hij; unfold cyc at hij
    split_ifs at hij with hi hj hj
    · have hval : (⟨i.val, by omega⟩ : Fin (du + 1)).val = (⟨j.val, by omega⟩ : Fin (du + 1)).val :=
        congrArg Fin.val (leaf5Path_inj false a a' hij)
      exact Fin.ext hval
    · have hsd := congrArg E5Idx.side hij; simp only [leaf5Path_side] at hsd; cases hsd
    · have hsd := congrArg E5Idx.side hij; simp only [leaf5Path_side] at hsd; cases hsd
    · have hval : (⟨i.val - (du + 1), by have := i.isLt; omega⟩ : Fin (d5 b' b + 1)).val =
          (⟨j.val - (du + 1), by have := j.isLt; omega⟩ : Fin (d5 b' b + 1)).val :=
        congrArg Fin.val (leaf5Path_inj true b' b hij)
      dsimp at hval; exact Fin.ext (by omega)
  refine polygon_copy G (by omega) (fun i => M.T (cyc i)) (hTinj.comp hcyc_inj) ?_
  intro i; have hilt := i.isLt
  by_cases hi1 : i.val < du
  · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
    unfold cyc; simp only [hsucc, show i.val ≤ du by omega, show i.val + 1 ≤ du by omega, ↓reduceDIte]
    exact e5Adj_graph M (leaf5Path_adj false a a' ⟨i.val, hi1⟩)
  · by_cases hi2 : i.val = du
    · have hsucc : (i + 1).val = du + 1 := by rw [Fin.val_add, h1val, hi2, Nat.mod_eq_of_lt (by omega)]
      unfold cyc; simp only [hi2, hsucc, le_rfl, show ¬ (du + 1 ≤ du) by omega, ↓reduceDIte, Nat.sub_self]
      rw [leaf5Path_end, leaf5Path_start]; exact h2
    · by_cases hi3 : i.val + 1 < L
      · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hi3]
        unfold cyc; simp only [hsucc, show ¬ (i.val ≤ du) by omega, show ¬ (i.val + 1 ≤ du) by omega, ↓reduceDIte]
        have hstep := leaf5Path_adj true b' b ⟨i.val - (du + 1), by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
        have h2' : (⟨i.val - (du + 1) + 1, by omega⟩ : Fin (d5 b' b + 1)) = ⟨i.val + 1 - (du + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2'] at hstep; exact e5Adj_graph M hstep
      · have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, show i.val + 1 = L by omega, Nat.mod_self]
        unfold cyc; simp only [hzero, show ¬ (i.val ≤ du) by omega, Nat.zero_le, ↓reduceDIte]
        have hend : (⟨i.val - (du + 1), by omega⟩ : Fin (d5 b' b + 1)) = ⟨d5 b' b, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hend, leaf5Path_end, leaf5Path_start]; exact h1.symm

private lemma e5_pair_dist_ok {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : Edge5MooreTree G)
    (a b a' b' : Leaf5) (hne : (a, b) ≠ (a', b'))
    (h1 : G.Adj (M.T (e5l5 false a)) (M.T (e5l5 true b)))
    (h2 : G.Adj (M.T (e5l5 false a')) (M.T (e5l5 true b'))) :
    10 ≤ d5 a a' + d5 b b' ∧ d5 a a' + d5 b b' ≠ 14 := by
  have hC := e5_pair_cycle hgirth M a b a' b' hne h1 h2
  have hne_sum : 2 ≤ d5 a a' + d5 b b' := by
    by_contra hlt
    have h0 : d5 a a' = 0 ∧ d5 b b' = 0 := by unfold d5 at *; have := lca5_le_5 a a'; have := lca5_le_5 b b'; omega
    have ha : a = a' := (lca5_eq_5_iff a a').mp (by unfold d5 at h0; have := lca5_le_5 a a'; omega)
    have hb : b = b' := (lca5_eq_5_iff b b').mp (by unfold d5 at h0; have := lca5_le_5 b b'; omega)
    exact hne (by rw [ha, hb])
  refine ⟨by by_contra hlt; exact hgirth (d5 a a' + d5 b b' + 2) (by omega) (by omega) hC,
          fun h14 => by rw [h14] at hC; exact hno16 hC⟩

-- The magic 1-line linear bound for a valid 2×4 quarter Q = (r0, r1) ∈ {0,1,2}⁸:
--   sum(Q) ≤ p(Q) + z(Q) + 2!
private def qBonus (a0 a1 b0 b1 : ℕ) : ℕ :=
  if a0 + a1 = 0 ∨ b0 + b1 = 0 then 0
  else if a0 ≤ 1 ∧ a1 ≤ 1 ∧ b0 ≤ 1 ∧ b1 ≤ 1 then 1
  else 2

private lemma quarter_half_bound (a0 a1 b0 b1 : ℕ)
    (ha0 : a0 ≤ 2) (ha1 : a1 ≤ 2) (hb0 : b0 ≤ 2) (hb1 : b1 ≤ 2)
    (h01 : a0 = 0 ∨ b1 = 0) (h10 : a1 = 0 ∨ b0 = 0) :
    a0 + a1 + b0 + b1 ≤
      (if 1 ≤ a0 ∨ 1 ≤ b0 then 1 else 0) + (if 1 ≤ a1 ∨ 1 ≤ b1 then 1 else 0) +
      (if a0 = 2 ∨ b0 = 2 then 1 else 0) + (if a1 = 2 ∨ b1 = 2 then 1 else 0) +
      qBonus a0 a1 b0 b1 := by
  unfold qBonus
  rcases h01 with rfl | rfl <;> rcases h10 with rfl | rfl <;> split_ifs <;> omega

private lemma qBonus_sum_le_2 (r00 r01 r02 r03 r10 r11 r12 r13 : ℕ)
    (hr0 : (r02 = 0 ∧ r03 = 0) ∨ (r00 = 0 ∧ r01 = 0) ∨ (r00 ≤ 1 ∧ r01 ≤ 1 ∧ r02 ≤ 1 ∧ r03 ≤ 1))
    (hr1 : (r12 = 0 ∧ r13 = 0) ∨ (r10 = 0 ∧ r11 = 0) ∨ (r10 ≤ 1 ∧ r11 ≤ 1 ∧ r12 ≤ 1 ∧ r13 ≤ 1)) :
    qBonus r00 r01 r10 r11 + qBonus r02 r03 r12 r13 ≤ 2 := by
  have hle2 : ∀ a0 a1 b0 b1, qBonus a0 a1 b0 b1 ≤ 2 := fun a0 a1 b0 b1 => by unfold qBonus; split_ifs <;> omega
  rcases hr0 with ⟨h02, h03⟩ | ⟨h00, h01⟩ | hr0
  · have hR : qBonus r02 r03 r12 r13 = 0 := by unfold qBonus; simp [h02, h03]
    have := hle2 r00 r01 r10 r11; omega
  · have hL : qBonus r00 r01 r10 r11 = 0 := by unfold qBonus; simp [h00, h01]
    have := hle2 r02 r03 r12 r13; omega
  · rcases hr1 with ⟨h12, h13⟩ | ⟨h10, h11⟩ | hr1
    · have hR : qBonus r02 r03 r12 r13 = 0 := by unfold qBonus; simp [h12, h13]
      have := hle2 r00 r01 r10 r11; omega
    · have hL : qBonus r00 r01 r10 r11 = 0 := by unfold qBonus; simp [h10, h11]
      have := hle2 r02 r03 r12 r13; omega
    · have hL : qBonus r00 r01 r10 r11 ≤ 1 := by unfold qBonus; split_ifs <;> omega
      have hR : qBonus r02 r03 r12 r13 ≤ 1 := by unfold qBonus; split_ifs <;> omega
      omega

private lemma quarter_linear_bound (r00 r01 r02 r03 r10 r11 r12 r13 : ℕ)
    (hcap : r00 ≤ 2 ∧ r01 ≤ 2 ∧ r02 ≤ 2 ∧ r03 ≤ 2 ∧ r10 ≤ 2 ∧ r11 ≤ 2 ∧ r12 ≤ 2 ∧ r13 ≤ 2)
    (hr0 : (r02 = 0 ∧ r03 = 0) ∨ (r00 = 0 ∧ r01 = 0) ∨ (r00 ≤ 1 ∧ r01 ≤ 1 ∧ r02 ≤ 1 ∧ r03 ≤ 1))
    (hr1 : (r12 = 0 ∧ r13 = 0) ∨ (r10 = 0 ∧ r11 = 0) ∨ (r10 ≤ 1 ∧ r11 ≤ 1 ∧ r12 ≤ 1 ∧ r13 ≤ 1))
    (hcross : (r00 = 0 ∨ r11 = 0) ∧ (r01 = 0 ∨ r10 = 0) ∧ (r02 = 0 ∨ r13 = 0) ∧ (r03 = 0 ∨ r12 = 0)) :
    r00 + r01 + r02 + r03 + r10 + r11 + r12 + r13 ≤
      (if 1 ≤ r00 ∨ 1 ≤ r10 then 1 else 0) + (if 1 ≤ r01 ∨ 1 ≤ r11 then 1 else 0) +
      (if 1 ≤ r02 ∨ 1 ≤ r12 then 1 else 0) + (if 1 ≤ r03 ∨ 1 ≤ r13 then 1 else 0) +
      (if r00 = 2 ∨ r10 = 2 then 1 else 0) + (if r01 = 2 ∨ r11 = 2 then 1 else 0) +
      (if r02 = 2 ∨ r12 = 2 then 1 else 0) + (if r03 = 2 ∨ r13 = 2 then 1 else 0) + 2 := by
  have hL := quarter_half_bound r00 r01 r10 r11 hcap.1 hcap.2.1 hcap.2.2.2.2.1 hcap.2.2.2.2.2.1 hcross.1 hcross.2.1
  have hR := quarter_half_bound r02 r03 r12 r13 hcap.2.2.1 hcap.2.2.2.1 hcap.2.2.2.2.2.2.1 hcap.2.2.2.2.2.2.2 hcross.2.2.1 hcross.2.2.2
  have hB := qBonus_sum_le_2 r00 r01 r02 r03 r10 r11 r12 r13 hr0 hr1
  omega

private lemma sum_bool4 (f : Bool × Bool × Bool × Bool → ℕ) :
    ∑ k : Bool × Bool × Bool × Bool, f k =
      f (false,false,false,false) + f (false,false,false,true) + f (false,false,true,false) + f (false,false,true,true) +
      f (false,true,false,false) + f (false,true,false,true) + f (false,true,true,false) + f (false,true,true,true) +
      (f (true,false,false,false) + f (true,false,false,true) + f (true,false,true,false) + f (true,false,true,true) +
       f (true,true,false,false) + f (true,true,false,true) + f (true,true,true,false) + f (true,true,true,true)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_prod_type]
  omega

-- Half-tree bound |M(U_h, W)| ≤ 12 via the 4×4 matrix C[A][q]
private lemma d5_eq_10_of_ne1 (a b : Leaf5) (h : a.1 ≠ b.1) : d5 a b = 10 := by
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  dsimp at h; simp [d5, lca5, h]

private lemma d5_eq_8_of_eq1_ne2 (a b : Leaf5) (h1 : a.1 = b.1) (h2 : a.2.1 ≠ b.2.1) : d5 a b = 8 := by
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  dsimp at h1 h2; subst h1; simp [d5, lca5, h2]

private lemma d5_eq_6_of_eq12_ne3 (a b : Leaf5)
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2.1 ≠ b.2.2.1) : d5 a b = 6 := by
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  dsimp at h1 h2 h3; subst h1 h2; simp [d5, lca5, h3]

private lemma d5_eq_4_of_eq123_ne4 (a b : Leaf5)
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2.1 = b.2.2.1) (h4 : a.2.2.2.1 ≠ b.2.2.2.1) :
    d5 a b = 4 := by
  rcases a with ⟨a1,a2,a3,a4,a5⟩; rcases b with ⟨b1,b2,b3,b4,b5⟩
  dsimp at h1 h2 h3 h4; subst h1 h2 h3; simp [d5, lca5, h4]

set_option maxHeartbeats 800000 in
private lemma half_M_le_12 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (M : Edge5MooreTree G) (h : Bool) :
    (Finset.univ.filter (fun p : Leaf5 × Leaf5 =>
      p.1.1 = h ∧ G.Adj (M.T (e5l5 false p.1)) (M.T (e5l5 true p.2)))).card ≤ 12 := by
  let E := Finset.univ.filter (fun p : Leaf5 × Leaf5 =>
    p.1.1 = h ∧ G.Adj (M.T (e5l5 false p.1)) (M.T (e5l5 true p.2)))
  let blk (a2 a3 b1 b2 : Bool) :=
    E.filter (fun p => p.1.2.1 = a2 ∧ p.1.2.2.1 = a3 ∧ p.2.1 = b1 ∧ p.2.2.1 = b2)
  let C (a2 a3 b1 b2 : Bool) : ℕ := (blk a2 a3 b1 b2).card
  -- Helper: sibling pair p (fixing a2,a3,a4) × quarter q (fixing b1,b2) has ≤ 1 edge (d_U ≤ 2, d_W ≤ 6 ⇒ d_U+d_W ≤ 8 < 10)
  have hp_le1 : ∀ a2 a3 a4 b1 b2,
      ((blk a2 a3 b1 b2).filter (fun p => p.1.2.2.2.1 = a4)).card ≤ 1 := by
    intro a2 a3 a4 b1 b2
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hne
    simp only [blk, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hok := e5_pair_dist_ok hgirth hno16 M p.1 p.2 q.1 q.2 hne hp.1.1.2 hq.1.1.2
    have hdu : d5 p.1 q.1 ≤ 2 := by
      rcases p with ⟨⟨pa1,pa2,pa3,pa4,pa5⟩, _⟩; rcases q with ⟨⟨qa1,qa2,qa3,qa4,qa5⟩, _⟩
      dsimp at hp hq; subst_vars; unfold d5 lca5; split_ifs <;> simp_all
    have hdw : d5 p.2 q.2 ≤ 6 := by
      rcases p with ⟨_, ⟨pb1,pb2,pb3,pb4,pb5⟩⟩; rcases q with ⟨_, ⟨qb1,qb2,qb3,qb4,qb5⟩⟩
      dsimp at hp hq; subst_vars; unfold d5 lca5; split_ifs <;> simp_all
    omega
  -- Helper: 4-leaf block A (fixing a2,a3) × half-quarter hq (fixing b1,b2,b3) has ≤ 1 edge (d_U ≤ 4, d_W ≤ 4 ⇒ d_U+d_W ≤ 8 < 10)
  have hhq_le1 : ∀ a2 a3 b1 b2 b3,
      ((blk a2 a3 b1 b2).filter (fun p => p.2.2.2.1 = b3)).card ≤ 1 := by
    intro a2 a3 b1 b2 b3
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hne
    simp only [blk, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hok := e5_pair_dist_ok hgirth hno16 M p.1 p.2 q.1 q.2 hne hp.1.1.2 hq.1.1.2
    have hdu : d5 p.1 q.1 ≤ 4 := by
      rcases p with ⟨⟨pa1,pa2,pa3,pa4,pa5⟩, _⟩; rcases q with ⟨⟨qa1,qa2,qa3,qa4,qa5⟩, _⟩
      dsimp at hp hq; subst_vars; unfold d5 lca5; split_ifs <;> simp_all
    have hdw : d5 p.2 q.2 ≤ 4 := by
      rcases p with ⟨_, ⟨pb1,pb2,pb3,pb4,pb5⟩⟩; rcases q with ⟨_, ⟨qb1,qb2,qb3,qb4,qb5⟩⟩
      dsimp at hp hq; subst_vars; unfold d5 lca5; split_ifs <;> simp_all
    omega
  -- Cap: C a2 a3 b1 b2 ≤ 2
  have hC_le2 : ∀ a2 a3 b1 b2, C a2 a3 b1 b2 ≤ 2 := by
    intro a2 a3 b1 b2
    have hsp : (blk a2 a3 b1 b2).card =
        ((blk a2 a3 b1 b2).filter (fun p => p.1.2.2.2.1 = false)).card +
        ((blk a2 a3 b1 b2).filter (fun p => p.1.2.2.2.1 = true)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun p _ h1 h2 => by rw [h1] at h2; cases h2)]
      congr 1; ext p; simp; cases p.1.2.2.2.1 <;> simp
    have := hp_le1 a2 a3 false b1 b2; have := hp_le1 a2 a3 true b1 b2; change (blk a2 a3 b1 b2).card ≤ 2; omega
  -- Rule 1: each row (a2, a3) satisfies onlyW0 ∨ onlyW1 ∨ all ≤ 1
  have hRule1 : ∀ a2 a3,
      (C a2 a3 true false = 0 ∧ C a2 a3 true true = 0) ∨
      (C a2 a3 false false = 0 ∧ C a2 a3 false true = 0) ∨
      (C a2 a3 false false ≤ 1 ∧ C a2 a3 false true ≤ 1 ∧ C a2 a3 true false ≤ 1 ∧ C a2 a3 true true ≤ 1) := by
    intro a2 a3
    by_cases hw1 : C a2 a3 true false = 0 ∧ C a2 a3 true true = 0
    · exact Or.inl hw1
    · by_cases hw0 : C a2 a3 false false = 0 ∧ C a2 a3 false true = 0
      · exact Or.inr (Or.inl hw0)
      · right; right
        -- Both W0 and W1 are hit by (a2, a3)! Since d_U(opp sibling pairs) = 4 and d_W(W0, W1) = 10 gives C16,
        -- all edges from (a2, a3) must have the SAME a4!
        have hex0 : ∃ p ∈ E, p.1.2.1 = a2 ∧ p.1.2.2.1 = a3 ∧ p.2.1 = false := by
          by_cases h0 : 0 < C a2 a3 false false
          · obtain ⟨p, hp⟩ := Finset.card_pos.mp h0
            simp only [blk, Finset.mem_filter] at hp; exact ⟨p, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
          · have h1 : 0 < C a2 a3 false true := by omega
            obtain ⟨p, hp⟩ := Finset.card_pos.mp h1
            simp only [blk, Finset.mem_filter] at hp; exact ⟨p, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
        have hex1 : ∃ q ∈ E, q.1.2.1 = a2 ∧ q.1.2.2.1 = a3 ∧ q.2.1 = true := by
          by_cases h0 : 0 < C a2 a3 true false
          · obtain ⟨q, hq⟩ := Finset.card_pos.mp h0
            simp only [blk, Finset.mem_filter] at hq; exact ⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
          · have h1 : 0 < C a2 a3 true true := by omega
            obtain ⟨q, hq⟩ := Finset.card_pos.mp h1
            simp only [blk, Finset.mem_filter] at hq; exact ⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩
        obtain ⟨p0, hp0E, hp02, hp03, hp0b1⟩ := hex0
        obtain ⟨q0, hq0E, hq02, hq03, hq0b1⟩ := hex1
        have hsame_a4 : ∀ r ∈ E, r.1.2.1 = a2 → r.1.2.2.1 = a3 → r.1.2.2.2.1 = p0.1.2.2.2.1 := by
          -- First p0 and q0 have same a4 (else d_U=4, d_W=10 ⇒ C16!)
          have hpq4 : q0.1.2.2.2.1 = p0.1.2.2.2.1 := by
            by_contra hne4
            have hp0' := (Finset.mem_filter.mp hp0E).2; have hq0' := (Finset.mem_filter.mp hq0E).2
            have hne : p0 ≠ q0 := fun heq => by rw [heq] at hp0b1; rw [hp0b1] at hq0b1; cases hq0b1
            have hok := e5_pair_dist_ok hgirth hno16 M p0.1 p0.2 q0.1 q0.2 hne hp0'.2 hq0'.2
            have hdu : d5 p0.1 q0.1 = 4 := by
              rcases p0 with ⟨⟨pa1,pa2,pa3,pa4,pa5⟩, _⟩; rcases q0 with ⟨⟨qa1,qa2,qa3,qa4,qa5⟩, _⟩
              have hpa1 := hp0'.1; have hqa1 := hq0'.1; dsimp at hpa1 hqa1 hp02 hp03 hq02 hq03 hne4; subst_vars; simp only [d5, lca5, ne_eq, not_true_eq_false, ↓reduceIte, Ne.symm hne4, not_false_eq_true]
            have hdw : d5 p0.2 q0.2 = 10 := by
              rcases p0 with ⟨_, ⟨pb1,pb2,pb3,pb4,pb5⟩⟩; rcases q0 with ⟨_, ⟨qb1,qb2,qb3,qb4,qb5⟩⟩
              dsimp at hp0b1 hq0b1; subst_vars; simp only [d5, lca5, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
            omega
          intro r hrE hr2 hr3
          by_contra hne4
          have hr' := (Finset.mem_filter.mp hrE).2
          cases hrb1 : r.2.1
          · -- r hits W0, compare with q0 (hits W1)
            have hq0' := (Finset.mem_filter.mp hq0E).2
            have hne : r ≠ q0 := fun heq => by rw [heq] at hrb1; rw [hrb1] at hq0b1; cases hq0b1
            have hok := e5_pair_dist_ok hgirth hno16 M r.1 r.2 q0.1 q0.2 hne hr'.2 hq0'.2
            have hdu : d5 r.1 q0.1 = 4 := d5_eq_4_of_eq123_ne4 r.1 q0.1 (hr'.1.trans hq0'.1.symm) (hr2.trans hq02.symm) (hr3.trans hq03.symm) (by rw [hpq4]; exact hne4)
            have hdw : d5 r.2 q0.2 = 10 := d5_eq_10_of_ne1 r.2 q0.2 (by rw [hrb1, hq0b1]; decide)
            omega
          · -- r hits W1, compare with p0 (hits W0)
            have hp0' := (Finset.mem_filter.mp hp0E).2
            have hne : r ≠ p0 := fun heq => by rw [heq] at hrb1; rw [hrb1] at hp0b1; cases hp0b1
            have hok := e5_pair_dist_ok hgirth hno16 M r.1 r.2 p0.1 p0.2 hne hr'.2 hp0'.2
            have hdu : d5 r.1 p0.1 = 4 := d5_eq_4_of_eq123_ne4 r.1 p0.1 (hr'.1.trans hp0'.1.symm) (hr2.trans hp02.symm) (hr3.trans hp03.symm) hne4
            have hdw : d5 r.2 p0.2 = 10 := d5_eq_10_of_ne1 r.2 p0.2 (by rw [hrb1, hp0b1]; decide)
            omega
        have hle1_any : ∀ b1 b2, C a2 a3 b1 b2 ≤ 1 := fun b1 b2 => by
          have heq : blk a2 a3 b1 b2 = (blk a2 a3 b1 b2).filter (fun p => p.1.2.2.2.1 = p0.1.2.2.2.1) := by
            ext r; simp only [Finset.mem_filter, iff_self_and]
            intro hr; simp only [blk, Finset.mem_filter] at hr
            exact hsame_a4 r hr.1 hr.2.1 hr.2.2.1
          change (blk a2 a3 b1 b2).card ≤ 1; rw [heq]; exact hp_le1 a2 a3 p0.1.2.2.2.1 b1 b2
        exact ⟨hle1_any false false, hle1_any false true, hle1_any true false, hle1_any true true⟩
  -- Rule 2 (d_U = 6, d_W = 8 ⇒ C16): within same a2, opposite a3 cannot hit opposite b2 in same b1
  have hRule2 : ∀ a2 b1 b2, C a2 false b1 b2 = 0 ∨ C a2 true b1 (!b2) = 0 := by
    intro a2 b1 b2
    by_contra hboth; push_neg at hboth
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
    simp only [blk, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hne : p ≠ q := fun heq => by rw [heq] at hp; rw [hp.2.2.1] at hq; cases hq.2.2.1
    have hok := e5_pair_dist_ok hgirth hno16 M p.1 p.2 q.1 q.2 hne hp.1.2 hq.1.2
    have hdu : d5 p.1 q.1 = 6 := d5_eq_6_of_eq12_ne3 p.1 q.1 (hp.1.1.trans hq.1.1.symm) (hp.2.1.trans hq.2.1.symm) (by rw [hp.2.2.1, hq.2.2.1]; decide)
    have hdw : d5 p.2 q.2 = 8 := d5_eq_8_of_eq1_ne2 p.2 q.2 (hp.2.2.2.1.trans hq.2.2.2.1.symm) (by rw [hp.2.2.2.2, hq.2.2.2.2]; cases b2 <;> decide)
    omega
  -- Rule 3 (d_U = 8, d_W = 6 ⇒ C16): if C a2 a3 b1 b2 = 2, then C (!a2) a3' b1 b2 = 0!
  have hRule3 : ∀ a2 a3 a3' b1 b2, C a2 a3 b1 b2 = 2 → C (!a2) a3' b1 b2 = 0 := by
    intro a2 a3 a3' b1 b2 h2
    set B := blk a2 a3 b1 b2
    have hsp : B.card = (B.filter (fun p => p.2.2.2.1 = false)).card +
        (B.filter (fun p => p.2.2.2.1 = true)).card := by
      have hdisj : Disjoint (B.filter (fun p => p.2.2.2.1 = false)) (B.filter (fun p => p.2.2.2.1 = true)) :=
        Finset.disjoint_filter.mpr fun p _ h1 h2 => by rw [h1] at h2; cases h2
      rw [← Finset.card_union_of_disjoint hdisj]
      refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]; cases p.2.2.2.1 <;> simp
    have hf : (B.filter (fun p => p.2.2.2.1 = false)).card ≤ 1 := hhq_le1 a2 a3 b1 b2 false
    have ht : (B.filter (fun p => p.2.2.2.1 = true)).card ≤ 1 := hhq_le1 a2 a3 b1 b2 true
    have hpos_f : 0 < (B.filter (fun p => p.2.2.2.1 = false)).card := by change B.card = 2 at h2; omega
    have hpos_t : 0 < (B.filter (fun p => p.2.2.2.1 = true)).card := by change B.card = 2 at h2; omega
    by_contra hnz
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (B.filter (fun p => p.2.2.2.1 = !q.2.2.2.1)).card by
      cases q.2.2.2.1
      · exact hpos_t
      · exact hpos_f)
    simp only [B, blk, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hne : p ≠ q := fun heq => by rw [heq] at hp; rw [hp.1.2.1] at hq; cases a2 <;> simp at hq
    have hok := e5_pair_dist_ok hgirth hno16 M p.1 p.2 q.1 q.2 hne hp.1.1.2 hq.1.2
    have hdu : d5 p.1 q.1 = 8 := d5_eq_8_of_eq1_ne2 p.1 q.1 (hp.1.1.1.trans hq.1.1.symm) (by rw [hp.1.2.1, hq.2.1]; cases a2 <;> decide)
    have hdw : d5 p.2 q.2 = 6 := d5_eq_6_of_eq12_ne3 p.2 q.2 (hp.1.2.2.2.1.trans hq.2.2.2.1.symm) (hp.1.2.2.2.2.trans hq.2.2.2.2.symm) (by rw [hp.2]; cases q.2.2.2.1 <;> decide)
    omega
  -- Apply quarter_linear_bound to Q0 (a2 = false) and Q1 (a2 = true), then sum with Rule 3!
  have hQ0 := quarter_linear_bound
    (C false false false false) (C false false false true) (C false false true false) (C false false true true)
    (C false true false false) (C false true false true) (C false true true false) (C false true true true)
    ⟨hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _,
     hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _⟩
    (hRule1 false false) (hRule1 false true)
    ⟨hRule2 false false false, hRule2 false false true, hRule2 false true false, hRule2 false true true⟩
  have hQ1 := quarter_linear_bound
    (C true false false false) (C true false false true) (C true false true false) (C true false true true)
    (C true true false false) (C true true false true) (C true true true false) (C true true true true)
    ⟨hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _,
     hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _, hC_le2 _ _ _ _⟩
    (hRule1 true false) (hRule1 true true)
    ⟨hRule2 true false false, hRule2 true false true, hRule2 true true false, hRule2 true true true⟩
  have hz0p1 : ∀ b1 b2,
      (if C false false b1 b2 = 2 ∨ C false true b1 b2 = 2 then 1 else 0) +
      (if 1 ≤ C true false b1 b2 ∨ 1 ≤ C true true b1 b2 then 1 else 0) ≤ 1 := by
    intro b1 b2; split_ifs with hz hp
    · rcases hz with h2 | h2
      · have h1 : C true false b1 b2 = 0 := hRule3 false false false b1 b2 h2
        have h2' : C true true b1 b2 = 0 := hRule3 false false true b1 b2 h2
        omega
      · have h1 : C true false b1 b2 = 0 := hRule3 false true false b1 b2 h2
        have h2' : C true true b1 b2 = 0 := hRule3 false true true b1 b2 h2
        omega
    · omega
    · omega
    · omega
  have hz1p0 : ∀ b1 b2,
      (if C true false b1 b2 = 2 ∨ C true true b1 b2 = 2 then 1 else 0) +
      (if 1 ≤ C false false b1 b2 ∨ 1 ≤ C false true b1 b2 then 1 else 0) ≤ 1 := by
    intro b1 b2; split_ifs with hz hp
    · rcases hz with h2 | h2
      · have h1 : C false false b1 b2 = 0 := hRule3 true false false b1 b2 h2
        have h2' : C false true b1 b2 = 0 := hRule3 true false true b1 b2 h2
        omega
      · have h1 : C false false b1 b2 = 0 := hRule3 true true false b1 b2 h2
        have h2' : C false true b1 b2 = 0 := hRule3 true true true b1 b2 h2
        omega
    · omega
    · omega
    · omega
  have hsum_eq : E.card =
      C false false false false + C false false false true + C false false true false + C false false true true +
      C false true false false + C false true false true + C false true true false + C false true true true +
      (C true false false false + C true false false true + C true false true false + C true false true true +
       C true true false false + C true true false true + C true true true false + C true true true true) := by
    -- Partition E by (p.1.2.1, p.1.2.2.1, p.2.1, p.2.2.1) : Bool × Bool × Bool × Bool
    have hpart : E.card = ∑ k : Bool × Bool × Bool × Bool, C k.1 k.2.1 k.2.2.1 k.2.2.2 := by
      have hf : E.card = (∑ k : Bool × Bool × Bool × Bool,
          (E.filter (fun p => (p.1.2.1, p.1.2.2.1, p.2.1, p.2.2.1) = k)).card) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro k1 _ k2 _ hne; exact Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
      rw [hf]; refine Finset.sum_congr rfl fun ⟨a2,a3,b1,b2⟩ _ => ?_
      dsimp [C, blk]; congr 1; ext p; simp [Prod.mk.injEq, and_assoc]
    rw [hpart]
    exact sum_bool4 (fun k => C k.1 k.2.1 k.2.2.1 k.2.2.2)
  have h00 := hz0p1 false false; have h01 := hz0p1 false true; have h10 := hz0p1 true false; have h11 := hz0p1 true true
  have g00 := hz1p0 false false; have g01 := hz1p0 false true; have g10 := hz1p0 true false; have g11 := hz1p0 true true
  change E.card ≤ 12
  omega

-- Half-edge count on B5(e): ∑_{v ∈ L5} |(N(v) ∩ S)| + 2 * |M| = 128
private lemma e5_half_edges_eq_128 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G) (M : Edge5MooreTree G) :
    let B5 : Finset V := Finset.univ.image M.T
    let S : Finset V := Finset.univ \ B5
    let L5 : Finset V := (Finset.univ : Finset (Bool × Leaf5)).image (fun p => M.T (e5l5 p.1 p.2))
    let E_M := Finset.univ.filter (fun p : Leaf5 × Leaf5 => G.Adj (M.T (e5l5 false p.1)) (M.T (e5l5 true p.2)))
    (∑ v ∈ L5, ((G.neighborFinset v) ∩ S).card) + 2 * E_M.card = 128 := by
  intro B5 S L5 E_M
  have hTinj := e5_injective hgirth M
  have hL5inj : Function.Injective (fun p : Bool × Leaf5 => M.T (e5l5 p.1 p.2)) := by
    intro ⟨s1, ⟨a1,a2,a3,a4,a5⟩⟩ ⟨s2, ⟨b1,b2,b3,b4,b5⟩⟩ heq
    have := hTinj heq; simp only [e5l5, E5Idx.l5.injEq] at this
    rcases this with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl
  have hleaf : ∀ (s : Bool) (a : Leaf5),
      ((G.neighborFinset (M.T (e5l5 s a))) ∩ S).card +
      (Finset.univ.filter (fun b : Leaf5 => G.Adj (M.T (e5l5 s a)) (M.T (e5l5 (!s) b)))).card = 2 := by
    intro s a
    let v := M.T (e5l5 s a)
    let par := M.T (.l4 s a.1 a.2.1 a.2.2.1 a.2.2.2.1)
    let Opp := (Finset.univ.filter (fun b : Leaf5 => G.Adj v (M.T (e5l5 (!s) b)))).image (fun b => M.T (e5l5 (!s) b))
    have hpar_mem : par ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr (M.adj_l5 s a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).symm
    have hOpp_card : Opp.card = (Finset.univ.filter (fun b : Leaf5 => G.Adj v (M.T (e5l5 (!s) b)))).card := by
      refine Finset.card_image_of_injective _ fun b1 b2 heq => ?_
      have := hTinj heq; simp only [e5l5, E5Idx.l5.injEq] at this
      rcases b1 with ⟨x1,x2,x3,x4,x5⟩; rcases b2 with ⟨y1,y2,y3,y4,y5⟩
      rcases this with ⟨_,rfl,rfl,rfl,rfl,rfl⟩; rfl
    have hEq : (G.neighborFinset v).erase par = ((G.neighborFinset v) ∩ S) ∪ Opp := by
      ext u; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Opp,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, B5, Finset.mem_sdiff]
      constructor
      · rintro ⟨hne, hadj⟩
        by_cases huB : ∃ t : E5Idx, M.T t = u
        · obtain ⟨t, rfl⟩ := huB
          rcases e5_leaf_adj_in_tree hgirth M s a t hadj with rfl | ⟨b, rfl⟩
          · exact absurd rfl hne
          · exact Or.inr ⟨b, hadj, rfl⟩
        · exact Or.inl ⟨hadj, huB⟩
      · rintro (⟨hadj, huS⟩ | ⟨b, hadj, rfl⟩)
        · exact ⟨fun h => huS ⟨_, h.symm⟩, hadj⟩
        · exact ⟨fun h => (by cases hTinj h), hadj⟩
    have hDisj : Disjoint ((G.neighborFinset v) ∩ S) Opp := by
      rw [Finset.disjoint_left]
      intro u huS huO
      simp only [Finset.mem_inter, S, B5, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at huS
      simp only [Opp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at huO
      obtain ⟨b, _, rfl⟩ := huO; exact huS.2 ⟨e5l5 (!s) b, rfl⟩
    have h2 : ((G.neighborFinset v).erase par).card = 2 := by
      rw [Finset.card_erase_of_mem hpar_mem, card_neighborFinset_eq_degree, hdeg v]
    rw [hEq, Finset.card_union_of_disjoint hDisj, hOpp_card] at h2
    exact h2
  have hsum : ∑ p : Bool × Leaf5,
      (((G.neighborFinset (M.T (e5l5 p.1 p.2))) ∩ S).card +
       (Finset.univ.filter (fun b : Leaf5 => G.Adj (M.T (e5l5 p.1 p.2)) (M.T (e5l5 (!p.1) b)))).card) = 128 := by
    have hcard64 : Fintype.card (Bool × Leaf5) = 64 := by
      change Fintype.card (Bool × Bool × Bool × Bool × Bool × Bool) = 64
      simp only [Fintype.card_prod, Fintype.card_bool]
    calc ∑ p : Bool × Leaf5, _ = ∑ _ : Bool × Leaf5, 2 := Finset.sum_congr rfl fun p _ => hleaf p.1 p.2
      _ = 128 := by rw [Finset.sum_const, Finset.card_univ, hcard64]; rfl
  rw [Finset.sum_add_distrib] at hsum
  have hL5_sum : ∑ v ∈ L5, ((G.neighborFinset v) ∩ S).card =
      ∑ p : Bool × Leaf5, ((G.neighborFinset (M.T (e5l5 p.1 p.2))) ∩ S).card :=
    Finset.sum_image fun x _ y _ heq => hL5inj heq
  have hM_sum : ∑ p : Bool × Leaf5,
      (Finset.univ.filter (fun b : Leaf5 => G.Adj (M.T (e5l5 p.1 p.2)) (M.T (e5l5 (!p.1) b)))).card =
      2 * E_M.card := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hEM_sum : E_M.card = ∑ a : Leaf5, ∑ b : Leaf5, if G.Adj (M.T (e5l5 false a)) (M.T (e5l5 true b)) then 1 else 0 := by
      simp only [E_M, Finset.card_filter]
      rw [← @Finset.univ_product_univ Leaf5 Leaf5 _ _, Finset.sum_product]
    have hF : ∑ a : Leaf5, (Finset.univ.filter (fun b : Leaf5 => G.Adj (M.T (e5l5 false a)) (M.T (e5l5 true b)))).card = E_M.card := by
      rw [hEM_sum]; simp only [Finset.card_filter]
    have hT : ∑ b : Leaf5, (Finset.univ.filter (fun a : Leaf5 => G.Adj (M.T (e5l5 true b)) (M.T (e5l5 false a)))).card = E_M.card := by
      rw [hEM_sum, Finset.sum_comm]; simp only [Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases h : G.Adj (M.T (e5l5 false a)) (M.T (e5l5 true b))
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (fun hab => h hab.symm), if_neg h]
    change (∑ b : Leaf5, (Finset.univ.filter (fun a : Leaf5 => G.Adj (M.T (e5l5 true b)) (M.T (e5l5 false a)))).card) + (∑ a : Leaf5, (Finset.univ.filter (fun b : Leaf5 => G.Adj (M.T (e5l5 false a)) (M.T (e5l5 true b)))).card) = 2 * E_M.card
    rw [hT, hF]; omega
  rw [hL5_sum]; omega

private lemma sum_inter_card_comm_g12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, ((G.neighborFinset a) ∩ B).card = ∑ b ∈ B, ((G.neighborFinset b) ∩ A).card := by
  have h1 : ∀ a, ((G.neighborFinset a) ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := fun a => by
    rw [← Finset.card_filter]; congr 1; ext b
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]; tauto
  have h2 : ∀ b, ((G.neighborFinset b) ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := fun b => by
    rw [← Finset.card_filter]; congr 1; ext a
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, G.adj_comm]; tauto
  simp_rw [h1, h2]; exact Finset.sum_comm

-- MAIN GIRTH-12 THEOREM: girth ≥ 12 and ¬ C₁₆ ⇒ 153 ≤ |V|!
private theorem card_ge_153_of_girth12_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (u0 : V) : 153 ≤ Fintype.card V := by
  have hpos : 0 < (G.neighborFinset u0).card := by rw [card_neighborFinset_eq_degree, hdeg u0]; omega
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hpos
  let M := buildEdge5MooreTree G hdeg u0 w0 ((G.mem_neighborFinset _ _).mp hw0)
  have hTinj := e5_injective hgirth M
  let B5 : Finset V := Finset.univ.image M.T
  have hB5_card : B5.card = 126 := by rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, card_E5Idx]
  let S : Finset V := Finset.univ \ B5
  have hS_card : S.card = Fintype.card V - 126 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hB5_card]
  let L5 : Finset V := (Finset.univ : Finset (Bool × Leaf5)).image (fun p => M.T (e5l5 p.1 p.2))
  let E_M := Finset.univ.filter (fun p : Leaf5 × Leaf5 => G.Adj (M.T (e5l5 false p.1)) (M.T (e5l5 true p.2)))
  have he128 := e5_half_edges_eq_128 G hdeg hgirth M
  have hM_le24 : E_M.card ≤ 24 := by
    have hsp : E_M.card =
        (Finset.univ.filter (fun p : Leaf5 × Leaf5 => p.1.1 = false ∧ G.Adj (M.T (e5l5 false p.1)) (M.T (e5l5 true p.2)))).card +
        (Finset.univ.filter (fun p : Leaf5 × Leaf5 => p.1.1 = true ∧ G.Adj (M.T (e5l5 false p.1)) (M.T (e5l5 true p.2)))).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun p _ h1 h2 => by rw [h1.1] at h2; cases h2.1)]
      apply congrArg Finset.card; ext p; simp only [E_M, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; cases p.1.1 <;> simp
    have hF := half_M_le_12 hgirth hno16 M false
    have hT := half_M_le_12 hgirth hno16 M true
    omega
  have he_le : (∑ v ∈ L5, ((G.neighborFinset v) ∩ S).card) ≤ 3 * S.card := by
    rw [sum_inter_card_comm_g12 G L5 S]
    calc ∑ w ∈ S, ((G.neighborFinset w) ∩ L5).card
        ≤ ∑ w ∈ S, (G.neighborFinset w).card := Finset.sum_le_sum fun w _ => Finset.card_le_card Finset.inter_subset_left
      _ = ∑ w ∈ S, 3 := Finset.sum_congr rfl fun w _ => by rw [card_neighborFinset_eq_degree, hdeg w]
      _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hB5_le : 126 ≤ Fintype.card V := by
    rw [← hB5_card]; exact Finset.card_le_univ _
  dsimp only at he128
  have he128' : (∑ v ∈ L5, ((G.neighborFinset v) ∩ S).card) + 2 * E_M.card = 128 := he128
  omega

end Girth12EdgeTree

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 11 ⊑ G →
    cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    106 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 11 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    106 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 n hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc1112 hdist heven h94
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hcyc, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hcyc, by simpa using hlen⟩
  have hnc3 : ¬ cycleGraph 3 ⊑ G := no_c3_of_hyp G hc3
  have hnc4 : ¬ cycleGraph 4 ⊑ G := no_c4_of_hyp G hc4
  have hg11 : ∀ L, 3 ≤ L → L ≤ 10 → ¬ cycleGraph L ⊑ G := fun L h3 hL10 => by
    have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases hc11 : cycleGraph 11 ⊑ G
  · have h106 : 106 ≤ n := by
      simpa using card_ge_106_of_girth11_no_c16 G hdeg hg11 h16 ⟨0, by omega⟩
    by_cases h12 : cycleGraph 12 ⊑ G
    · exact h1 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 h12 hdist heven h106
    · exact h2 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 h12 hdist heven h106
  · exfalso
    have hg12 : ∀ L, 3 ≤ L → L ≤ 11 → ¬ cycleGraph L ⊑ G := fun L h3 hL11 => by
      by_cases h11 : L = 11
      · subst h11; exact hc11
      · exact hg11 L h3 (by omega)
    have h153 : 153 ≤ n := by
      simpa using card_ge_153_of_girth12_no_c16 G hdeg hg12 h16 ⟨0, by omega⟩
    omega

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
