import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Child reduction on `H3` (girth 10, `75 < n ≤ 150`) of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1`.

Splits on bipartiteness and uses length-8 non-backtracking walk counting under `¬ C₁₆`
(Jay Trotter's method, credited):
- If `C₁₆ ⊑ G`, the conclusion holds with `k = 4`.
- `H1` (girth 10, bipartite): under `¬ C₁₆`, all 384 walks in `W₈(s₀)` end in `A \ {s₀}`
  with fiber size `≤ 8`, giving `384 ≤ 8 * (|A| - 1) ⇒ |A| ≥ 49 ⇒ 98 ≤ n ≤ 150`
  (ruling out all 10-cages at 70 and the Foster graph at 90).
- `H2` (girth 10, non-bipartite): keeps `75 < n ≤ 150`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
      rw [mem_neighborFinset, ← hp.1]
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
        rw [mem_erase, mem_neighborFinset, ← hp.1.1]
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


private theorem length8_matching_gives_c16_girth9 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    {P Q : Fin 9 → V} (hP : IsSimplePath G 8 P) (hQ : IsSimplePath G 8 Q)
    (h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩)
    (h8 : P ⟨8, by omega⟩ = Q ⟨8, by omega⟩)
    (h1 : P ⟨1, by omega⟩ ≠ Q ⟨1, by omega⟩)
    (h7 : P ⟨7, by omega⟩ ≠ Q ⟨7, by omega⟩) :
    cycleGraph 16 ⊑ G := by
  have hdisj : ∀ (i j : ℕ), 1 ≤ i → (hi7 : i ≤ 7) → 1 ≤ j → (hj7 : j ≤ 7) → P ⟨i, by omega⟩ ≠ Q ⟨j, by omega⟩ := by
    intro i j hi1 hi7 hj1 hj7 heq
    have hPpre := isSimplePath_sub hP 0 i (by omega) (by omega)
    have hQpre := isSimplePath_sub hQ 0 j (by omega) (by omega)
    have hpre_ne : i - 0 ≠ j - 0 ∨ ∃ k : ℕ, ∃ hk1 : k ≤ i - 0, ∃ hk2 : k ≤ j - 0,
        P ⟨0 + k, by omega⟩ ≠ Q ⟨0 + k, by omega⟩ := Or.inr ⟨1, by omega, by omega, h1⟩
    have hpre_end : P ⟨0 + (i - 0), by omega⟩ = Q ⟨0 + (j - 0), by omega⟩ := by
      have hp : (⟨0 + (i - 0), by omega⟩ : Fin 9) = ⟨i, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hq : (⟨0 + (j - 0), by omega⟩ : Fin 9) = ⟨j, by omega⟩ := by apply Fin.ext; dsimp; omega
      rw [hp, hq]; exact heq
    obtain ⟨L1, hL1_3, hL1_le, hCL1⟩ := two_distinct_paths_cycle hPpre hQpre h0 hpre_end hpre_ne
    have hij_ge : 9 ≤ i + j := by
      by_contra hlt; exact hgirth L1 hL1_3 (by omega) hCL1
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
    have hij_le : i + j ≤ 7 := by
      by_contra hgt; exact hgirth L2 hL2_3 (by omega) hCL2
    omega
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

private theorem fiber_le_eight_of_girth9 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 t : V) :
    ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card ≤ 8 := by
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
      exact hno16 (length8_matching_gives_c16_girth9 hgirth hP hQ (hpW.1.trans hqW.1.symm)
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
    · -- Row case: map p ↦ ((p 2, p 3), p 4) into size-8 Finset
      let a0 := p0 ⟨1, by omega⟩
      let S2 : Finset (V × V) := ((G.neighborFinset a0).erase s0).biUnion fun x2 =>
        ((G.neighborFinset x2).erase a0).map ⟨fun x3 => (x2, x3), fun _ _ h => (Prod.mk.inj h).2⟩
      let S3 : Finset ((V × V) × V) := S2.biUnion fun pr =>
        ((G.neighborFinset pr.2).erase pr.1).map ⟨fun x4 => (pr, x4), fun _ _ h => (Prod.mk.inj h).2⟩
      have hS2card : S2.card = 4 := by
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
          intro z hzx hzy; simp only [mem_map] at hzx hzy
          rcases hzx with ⟨_, _, rfl⟩; rcases hzy with ⟨_, _, hEq⟩
          exact hxy (Prod.mk.inj hEq).1.symm
      have hS3card : S3.card = 8 := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ pr ∈ S2,
              (((G.neighborFinset pr.2).erase pr.1).map ⟨fun x4 => (pr, x4), fun _ _ h => (Prod.mk.inj h).2⟩).card = 2 := by
            intro pr hpr
            rw [Finset.mem_biUnion] at hpr; rcases hpr with ⟨x2, _, hpr⟩
            rw [Finset.mem_map] at hpr; rcases hpr with ⟨x3, hx3, hpr⟩
            have hpr' : pr = (x2, x3) := hpr.symm; subst hpr'
            rw [Finset.card_map, Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hdeg x3]
            exact (mem_neighborFinset G x3 x2).mpr ((mem_neighborFinset G x2 x3).mp (mem_of_mem_erase hx3)).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hS2card]
        · intro x _ y _ hxy
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro z hzx hzy; simp only [mem_map] at hzx hzy
          rcases hzx with ⟨_, _, rfl⟩; rcases hzy with ⟨_, _, hEq⟩
          exact hxy (Prod.mk.inj hEq).1.symm
      refine le_trans ?_ hS3card.le
      apply Finset.card_le_card_of_injOn (fun p => ((p ⟨2, by omega⟩, p ⟨3, by omega⟩), p ⟨4, by omega⟩))
      · intro p hp
        rw [Finset.mem_coe] at hp ⊢
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hp1 : p ⟨1, by omega⟩ = a0 := hrow p hp
        change ((p ⟨2, by omega⟩, p ⟨3, by omega⟩), p ⟨4, by omega⟩) ∈ S3
        rw [Finset.mem_biUnion]
        refine ⟨(p ⟨2, by omega⟩, p ⟨3, by omega⟩), ?_, ?_⟩
        · rw [Finset.mem_biUnion]
          refine ⟨p ⟨2, by omega⟩, ?_, ?_⟩
          · rw [mem_erase, mem_neighborFinset]
            exact ⟨(hpW.1 ▸ (hpW.2.2 0 (by omega))).symm, hp1 ▸ hpW.2.1 ⟨1, by omega⟩⟩
          · rw [mem_map]; refine ⟨p ⟨3, by omega⟩, ?_, rfl⟩
            rw [mem_erase, mem_neighborFinset]
            exact ⟨(hp1 ▸ hpW.2.2 1 (by omega)).symm, hpW.2.1 ⟨2, by omega⟩⟩
        · rw [mem_map]; refine ⟨p ⟨4, by omega⟩, ?_, rfl⟩
          rw [mem_erase, mem_neighborFinset]
          exact ⟨(hpW.2.2 2 (by omega)).symm, hpW.2.1 ⟨3, by omega⟩⟩
      · intro p hp q hq heq
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨heq23, heq4⟩
        rcases Prod.mk.inj heq23 with ⟨heq2, heq3⟩
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
        have hsuf_eq : ∀ k : ℕ, (hk : k ≤ 4) → p ⟨4 + k, by omega⟩ = q ⟨4 + k, by omega⟩ := by
          by_contra! hdiff
          rcases hdiff with ⟨k, hk, hne⟩
          have hPs := isSimplePath_sub hP 4 8 (by omega) (by omega)
          have hQs := isSimplePath_sub hQ 4 8 (by omega) (by omega)
          obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hPs hQs heq4
            ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (Or.inr ⟨k, hk, hk, hne⟩)
          exact hgirth L hL3 (by omega) hCL
        funext i
        by_cases h4i : 4 ≤ i.val
        · have h := hsuf_eq (i.val - 4) (by omega)
          have hidx : (⟨4 + (i.val - 4), by omega⟩ : Fin 9) = i := by apply Fin.ext; dsimp; omega
          rwa [hidx] at h
        · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
          rcases this with h0 | h1 | h2 | h3
          · have hidx : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hidx]; exact hpW.1.trans hqW.1.symm
          · have hidx : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hidx]; exact (hrow p hp).trans (hrow q hq).symm
          · have hidx : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hidx]; exact heq2
          · have hidx : i = ⟨3, by omega⟩ := Fin.ext h3; rw [hidx]; exact heq3
    · -- Column case: map p ↦ ((p 6, p 5), p 4) into size-8 Finset
      let b0 := p0 ⟨7, by omega⟩
      let S2 : Finset (V × V) := ((G.neighborFinset b0).erase t).biUnion fun x6 =>
        ((G.neighborFinset x6).erase b0).map ⟨fun x5 => (x6, x5), fun _ _ h => (Prod.mk.inj h).2⟩
      let S3 : Finset ((V × V) × V) := S2.biUnion fun pr =>
        ((G.neighborFinset pr.2).erase pr.1).map ⟨fun x4 => (pr, x4), fun _ _ h => (Prod.mk.inj h).2⟩
      have hS2card : S2.card = 4 := by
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
          intro z hzx hzy; simp only [mem_map] at hzx hzy
          rcases hzx with ⟨_, _, rfl⟩; rcases hzy with ⟨_, _, hEq⟩
          exact hxy (Prod.mk.inj hEq).1.symm
      have hS3card : S3.card = 8 := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ pr ∈ S2,
              (((G.neighborFinset pr.2).erase pr.1).map ⟨fun x4 => (pr, x4), fun _ _ h => (Prod.mk.inj h).2⟩).card = 2 := by
            intro pr hpr
            rw [Finset.mem_biUnion] at hpr; rcases hpr with ⟨x6, _, hpr⟩
            rw [Finset.mem_map] at hpr; rcases hpr with ⟨x5, hx5, hpr⟩
            have hpr' : pr = (x6, x5) := hpr.symm; subst hpr'
            rw [Finset.card_map, Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hdeg x5]
            exact (mem_neighborFinset G x5 x6).mpr ((mem_neighborFinset G x6 x5).mp (mem_of_mem_erase hx5)).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hS2card]
        · intro x _ y _ hxy
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro z hzx hzy; simp only [mem_map] at hzx hzy
          rcases hzx with ⟨_, _, rfl⟩; rcases hzy with ⟨_, _, hEq⟩
          exact hxy (Prod.mk.inj hEq).1.symm
      refine le_trans ?_ hS3card.le
      apply Finset.card_le_card_of_injOn (fun p => ((p ⟨6, by omega⟩, p ⟨5, by omega⟩), p ⟨4, by omega⟩))
      · intro p hp
        rw [Finset.mem_coe] at hp ⊢
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hpt : p ⟨8, by omega⟩ = t := (mem_filter.mp hp).2
        have hp7 : p ⟨7, by omega⟩ = b0 := hcol p hp
        change ((p ⟨6, by omega⟩, p ⟨5, by omega⟩), p ⟨4, by omega⟩) ∈ S3
        rw [Finset.mem_biUnion]
        refine ⟨(p ⟨6, by omega⟩, p ⟨5, by omega⟩), ?_, ?_⟩
        · rw [Finset.mem_biUnion]
          refine ⟨p ⟨6, by omega⟩, ?_, ?_⟩
          · rw [mem_erase, mem_neighborFinset]
            exact ⟨hpt ▸ hpW.2.2 6 (by omega), (hp7 ▸ hpW.2.1 ⟨6, by omega⟩).symm⟩
          · rw [mem_map]; refine ⟨p ⟨5, by omega⟩, ?_, rfl⟩
            rw [mem_erase, mem_neighborFinset]
            exact ⟨hp7 ▸ hpW.2.2 5 (by omega), (hpW.2.1 ⟨5, by omega⟩).symm⟩
        · rw [mem_map]; refine ⟨p ⟨4, by omega⟩, ?_, rfl⟩
          rw [mem_erase, mem_neighborFinset]
          exact ⟨hpW.2.2 4 (by omega), (hpW.2.1 ⟨4, by omega⟩).symm⟩
      · intro p hp q hq heq
        dsimp only at heq
        rcases Prod.mk.inj heq with ⟨heq65, heq4⟩
        rcases Prod.mk.inj heq65 with ⟨heq6, heq5⟩
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
        have hpre_eq : ∀ k : ℕ, (hk : k ≤ 4) → p ⟨k, by omega⟩ = q ⟨k, by omega⟩ := by
          by_contra! hdiff
          rcases hdiff with ⟨k, hk, hne⟩
          have hPp := isSimplePath_sub hP 0 4 (by omega) (by omega)
          have hQp := isSimplePath_sub hQ 0 4 (by omega) (by omega)
          have hne0 : p ⟨0 + k, by omega⟩ ≠ q ⟨0 + k, by omega⟩ := by simpa using hne
          obtain ⟨L, hL3, hLle, hCL⟩ := two_distinct_paths_cycle hPp hQp (hpW.1.trans hqW.1.symm)
            heq4 (Or.inr ⟨k, hk, hk, hne0⟩)
          exact hgirth L hL3 (by omega) hCL
        funext i
        by_cases h4i : i.val ≤ 4
        · exact hpre_eq i.val h4i
        · have : i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 := by omega
          rcases this with h5 | h6 | h7 | h8
          · have hidx : i = ⟨5, by omega⟩ := Fin.ext h5; rw [hidx]; exact heq5
          · have hidx : i = ⟨6, by omega⟩ := Fin.ext h6; rw [hidx]; exact heq6
          · have hidx : i = ⟨7, by omega⟩ := Fin.ext h7; rw [hidx]; exact (hcol p hp).trans (hcol q hq).symm
          · have hidx : i = ⟨8, by omega⟩ := Fin.ext h8; rw [hidx]
            exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  · change Ft.card ≤ 8; rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp


private theorem card_ge_98_of_girth10_bip_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (s : V → Bool) (hbip : ∀ a b, G.Adj a b → s a ≠ s b)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 : V) :
    98 ≤ Fintype.card V := by
  let A : Finset V := Finset.univ.filter (fun v => s v = s s0)
  let B : Finset V := Finset.univ.filter (fun v => s v ≠ s s0)
  have hAB : 2 * A.card = Fintype.card V := by
    have hpart : A.card + B.card = Fintype.card V := by
      simpa [A, B] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := fun v => s v = s s0)
    have h1 : ∑ x ∈ A, (B.filter (G.Adj x)).card = 3 * A.card := by
      have hsub : ∀ x ∈ A, B.filter (G.Adj x) = G.neighborFinset x := by
        intro x hx; ext y
        simp only [mem_filter, mem_neighborFinset, B, mem_univ, true_and]
        exact ⟨fun h => h.2, fun hxy => ⟨fun hy => hbip x y hxy ((mem_filter.mp hx).2.trans hy.symm), hxy⟩⟩
      rw [Finset.sum_congr rfl fun x hx => by rw [hsub x hx, card_neighborFinset_eq_degree, hdeg x]]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ y ∈ B, (A.filter (G.Adj y)).card = 3 * B.card := by
      have hsub : ∀ y ∈ B, A.filter (G.Adj y) = G.neighborFinset y := by
        intro y hy; ext x
        simp only [mem_filter, mem_neighborFinset, A, mem_univ, true_and]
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
  have hs0A : s0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hmaps : ∀ p ∈ nbWalks G s0 8, p ⟨8, by omega⟩ ∈ A.erase s0 := by
    intro p hp
    have hpW := mem_nbWalks.mp hp
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heven_col 8 p hpW 8 (le_refl 8)⟩⟩
    intro heq
    have h08 := hP.2 (hpW.1.trans heq.symm)
    have := congrArg Fin.val h08; dsimp at this; omega
  have h384 : (nbWalks G s0 8).card = 384 := by
    rw [card_nbWalks G hdeg s0 8 (by omega)]; decide
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin 9 → V => p ⟨8, by omega⟩) hmaps] at h384
  have hle : ∑ t ∈ A.erase s0, ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card ≤
      ∑ _t ∈ A.erase s0, 8 :=
    Finset.sum_le_sum fun t _ => fiber_le_eight_of_girth9 G hdeg hgirth hno16 s0 t
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hs0A] at hle
  have hbound : 384 ≤ (A.card - 1) * 8 := h384.symm.le.trans hle
  omega

end MooreEngine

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
    cycleGraph 10 ⊑ G →
    (∃ s : Fin n → Bool, ∀ a b, G.Adj a b → s a ≠ s b) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    98 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    (¬ ∃ s : Fin n → Bool, ∀ a b, G.Adj a b → s a ≠ s b) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 n hgt hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hdist heven
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hcyc, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hcyc, by simpa using hlen⟩
  have hnc3 : ¬ cycleGraph 3 ⊑ G := no_c3_of_hyp G hc3
  have hnc4 : ¬ cycleGraph 4 ⊑ G := no_c4_of_hyp G hc4
  have hg9 : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G := fun L h3 hL8 => by
    have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases hbip : ∃ s : Fin n → Bool, ∀ a b, G.Adj a b → s a ≠ s b
  · rcases hbip with ⟨s, hs⟩
    have h98 : 98 ≤ n := by
      simpa using card_ge_98_of_girth10_bip_no_c16 G hdeg s hs hg9 h16 ⟨0, by omega⟩
    exact h1 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 ⟨s, hs⟩ hdist heven h98
  · exact h2 n hgt hn G hconn hdeg hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hbip hdist heven

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
