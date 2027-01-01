import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Girth split of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2` (cubic, connected, girth ≥ 7, C₈-free, `75 < n ≤ 150`, `Even n`).

Using the cubic Moore bounds (reusing Jay Trotter's `two_distinct_paths_cycle` and
`nbWalks` walk-counting engine, credited):
- **Girth ≥ 13 is closed outright:** `1 + 3 * (2^6 - 1) = 190 ≤ n`, contradicting `n ≤ 150`.
- `H1` (girth 7): `cycleGraph 7 ⊑ G`, `75 < n ≤ 150`.
- `H2` (girth 9): `¬ cycleGraph 7 ⊑ G`, `cycleGraph 9 ⊑ G`, `75 < n ≤ 150`.
- `H3` (girth 10): `¬ cycleGraph 7 ⊑ G`, `¬ cycleGraph 9 ⊑ G`, `cycleGraph 10 ⊑ G`, `75 < n ≤ 150`.
- `H4` (girth ∈ {11, 12}): `¬ cycleGraph 7 ⊑ G`, `¬ cycleGraph 9 ⊑ G`, `¬ cycleGraph 10 ⊑ G`,
  `cycleGraph 11 ⊑ G ∨ cycleGraph 12 ⊑ G`, `94 ≤ n ≤ 150`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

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

end MooreEngine

def H1 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 7 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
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
    cycleGraph 9 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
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
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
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
    (cycleGraph 11 ⊑ G ∨ cycleGraph 12 ⊑ G) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    94 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n h75 hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 hdist heven _h25
  have hnc3 : ¬ cycleGraph 3 ⊑ G := no_c3_of_hyp G hc3
  have hnc4 : ¬ cycleGraph 4 ⊑ G := no_c4_of_hyp G hc4
  let s0 : Fin n := ⟨0, by omega⟩
  by_cases h7 : cycleGraph 7 ⊑ G
  · exact h1 n h75 hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h7 hdist heven
  · by_cases h9 : cycleGraph 9 ⊑ G
    · exact h2 n h75 hn G hconn hdeg hc3 hc4 hc5 hc6 h7 hc8 h9 hdist heven
    · by_cases h10 : cycleGraph 10 ⊑ G
      · exact h3 n h75 hn G hconn hdeg hc3 hc4 hc5 hc6 h7 hc8 h9 h10 hdist heven
      · by_cases h1112 : cycleGraph 11 ⊑ G ∨ cycleGraph 12 ⊑ G
        · have h94 : 94 ≤ n := by
            have hm := cubic_moore_odd G hdeg s0 5 (fun L hL3 hL10 => by
              have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            simpa using hm
          exact h4 n hn G hconn hdeg hc3 hc4 hc5 hc6 h7 hc8 h9 h10 h1112 hdist heven h94
        · -- Girth ≥ 13 ⇒ cubic Moore bound gives 190 ≤ n, contradicting n ≤ 150!
          have h11 : ¬ cycleGraph 11 ⊑ G := fun h => h1112 (Or.inl h)
          have h12 : ¬ cycleGraph 12 ⊑ G := fun h => h1112 (Or.inr h)
          have h190 : 190 ≤ n := by
            have hm := cubic_moore_odd G hdeg s0 6 (fun L hL3 hL12 => by
              have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 ∨ L = 11 ∨ L = 12 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            simpa using hm
          omega

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
