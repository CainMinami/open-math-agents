import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
Full `OMA.solution` proof closing `H2` (girth 11, `¬ C₁₂ ⊑ G`, `106 ≤ n ≤ 150`, `Even n`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1`.

Under `¬ C₁₆ ⊑ G`, every non-backtracking length-8 walk from a root `s₀` (`|W₈(s₀)| = 384`) is a
simple path ending in `V \ {s₀}`. Any two walks in the same fiber `F(t)` share `p 1` or `p 7`,
so all walks in `F(t)` share a common `p 1 = a₀` or `p 7 = b₀`. Two distinct length-6 simple
paths with the same endpoints in girth `≥ 9` yield an even cycle of length `∈ {4, 6, 8, 10, 12}`,
impossible under girth 11 + `¬ C₁₂`. Thus `|F(t)| ≤ 2` for every `t ∈ V \ {s₀}`, giving
`384 ≤ 2 * (n - 1) ⇒ 193 ≤ n`, contradicting `n ≤ 150`.
-/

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


-- Two distinct length-6 simple paths with the same endpoints in girth ≥ 9 yield an EVEN cycle
-- of length ∈ {4, 6, 8, 10, 12}, impossible under girth ≥ 9, ¬ C₁₀, ¬ C₁₂.
private theorem two_length6_paths_eq_of_girth9_no_c10_no_c12 {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    {P Q : Fin 7 → V} (hP : IsSimplePath G 6 P) (hQ : IsSimplePath G 6 Q)
    (h0 : P ⟨0, by omega⟩ = Q ⟨0, by omega⟩) (h6 : P ⟨6, by omega⟩ = Q ⟨6, by omega⟩) :
    P = Q := by
  by_contra hne
  have hex_diff : ∃ i : ℕ, ∃ hi : i ≤ 6, P ⟨i, by omega⟩ ≠ Q ⟨i, by omega⟩ := by
    by_contra! hall
    exact hne (funext fun i => hall i.val (by omega))
  -- First, any shared vertex P[r] = Q[s] must have r = s!
  have hsame_idx : ∀ r s : ℕ, (hr : r ≤ 6) → (hs : s ≤ 6) →
      P ⟨r, by omega⟩ = Q ⟨s, by omega⟩ → r = s := by
    intro r s hr hs heq
    by_contra hne_rs
    by_cases hsum : r + s ≤ 6
    · have hPsub := isSimplePath_sub hP 0 r (by omega) (by omega)
      have hQsub := isSimplePath_sub hQ 0 s (by omega) (by omega)
      have hst : (fun i : Fin (r + 1) => P ⟨0 + i.val, by omega⟩) ⟨0, by omega⟩ =
          (fun i : Fin (s + 1) => Q ⟨0 + i.val, by omega⟩) ⟨0, by omega⟩ := by simpa using h0
      have hen : (fun i : Fin (r + 1) => P ⟨0 + i.val, by omega⟩) ⟨r, by omega⟩ =
          (fun i : Fin (s + 1) => Q ⟨0 + i.val, by omega⟩) ⟨s, by omega⟩ := by simpa using heq
      obtain ⟨L, h3, hL, hc⟩ := two_distinct_paths_cycle hPsub hQsub hst hen (Or.inl (by omega))
      exact hgirth L h3 (by omega) hc
    · have hPsub := isSimplePath_sub hP r 6 (by omega) (by omega)
      have hQsub := isSimplePath_sub hQ s 6 (by omega) (by omega)
      have hst : (fun i : Fin ((6 - r) + 1) => P ⟨r + i.val, by omega⟩) ⟨0, by omega⟩ =
          (fun i : Fin ((6 - s) + 1) => Q ⟨s + i.val, by omega⟩) ⟨0, by omega⟩ := by simpa using heq
      have hen : (fun i : Fin ((6 - r) + 1) => P ⟨r + i.val, by omega⟩) ⟨6 - r, by omega⟩ =
          (fun i : Fin ((6 - s) + 1) => Q ⟨s + i.val, by omega⟩) ⟨6 - s, by omega⟩ := by
        dsimp only
        have hr' : (⟨r + (6 - r), by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
        have hs' : (⟨s + (6 - s), by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr', hs']; exact h6
      obtain ⟨L, h3, hL, hc⟩ := two_distinct_paths_cycle hPsub hQsub hst hen (Or.inl (by omega))
      exact hgirth L h3 (by omega) hc
  -- Let r1 be the last index before first divergence, and r2 > r1 the first meeting after r1!
  have hex_div : ∃ i : ℕ, ∃ hi : i < 6, P ⟨i, by omega⟩ = Q ⟨i, by omega⟩ ∧
      P ⟨i + 1, by omega⟩ ≠ Q ⟨i + 1, by omega⟩ := by
    obtain ⟨j, hj, hne_j⟩ := hex_diff
    have hjpos : 0 < j := by
      by_contra h0'
      have hj0 : j = 0 := by omega
      have hidx : (⟨j, by omega⟩ : Fin 7) = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hidx] at hne_j; exact hne_j h0
    have hmin_ex : ∃ k : ℕ, ∃ hk : k ≤ 6, P ⟨k, by omega⟩ ≠ Q ⟨k, by omega⟩ := ⟨j, hj, hne_j⟩
    have hkspec := Nat.find_spec hmin_ex
    set k := Nat.find hmin_ex
    obtain ⟨hk6, hkne⟩ := hkspec
    have hkpos : 0 < k := by
      by_contra h0'
      have hk0 : k = 0 := by omega
      have hidx : (⟨k, by omega⟩ : Fin 7) = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hidx] at hkne; exact hkne h0
    have hprev : P ⟨k - 1, by omega⟩ = Q ⟨k - 1, by omega⟩ := by
      by_contra hne_p
      exact Nat.find_min hmin_ex (show k - 1 < k by omega) ⟨by omega, hne_p⟩
    refine ⟨k - 1, by omega, hprev, ?_⟩
    have hk' : (⟨k - 1 + 1, by omega⟩ : Fin 7) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk']; exact hkne
  obtain ⟨r1, hr1, heq1, hne1⟩ := hex_div
  have hex_meet : ∃ m : ℕ, ∃ hm : m ≤ 6, r1 < m ∧ P ⟨m, by omega⟩ = Q ⟨m, by omega⟩ := ⟨6, le_rfl, hr1, h6⟩
  have hr2spec := Nat.find_spec hex_meet
  set r2 := Nat.find hex_meet
  obtain ⟨hr26, hr12, heq2⟩ := hr2spec
  have hr12_ge2 : r1 + 2 ≤ r2 := by
    by_contra hlt
    have : r2 = r1 + 1 := by omega
    have hidx : (⟨r2, by omega⟩ : Fin 7) = ⟨r1 + 1, by omega⟩ := Fin.ext this
    rw [hidx] at heq2; exact hne1 heq2
  let d := r2 - r1
  have hd2 : 2 ≤ d := by omega
  have hd6 : d ≤ 6 := by omega
  -- Build simple cycle of length 2 * d ∈ {4, 6, 8, 10, 12}!
  haveI : NeZero (2 * d) := ⟨by omega⟩
  have h1val : ((1 : Fin (2 * d)) : ℕ) = 1 := by change 1 % (2 * d) = 1; exact Nat.mod_eq_of_lt (by omega)
  let cyc : Fin (2 * d) → V := fun i =>
    if h : i.val ≤ d then P ⟨r1 + i.val, by omega⟩
    else Q ⟨r1 + (2 * d - i.val), by have := i.isLt; omega⟩
  have hcyc_inj : Function.Injective cyc := by
    intro i j hij
    have hi := i.isLt; have hj := j.isLt
    unfold cyc at hij
    split_ifs at hij with h1 h2 h2
    · have := congrArg Fin.val (hP.2 hij); dsimp at this; exact Fin.ext (by omega)
    · have hidx := hsame_idx (r1 + i.val) (r1 + (2 * d - j.val)) (by omega) (by omega) hij
      have hmid : r1 < r1 + i.val ∧ r1 + i.val < r2 := by omega
      have : P ⟨r1 + i.val, by omega⟩ = Q ⟨r1 + i.val, by omega⟩ := by
        have h' : (⟨r1 + (2 * d - j.val), by omega⟩ : Fin 7) = ⟨r1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [h'] at hij
      exact absurd ⟨by omega, hmid.1, this⟩ (Nat.find_min hex_meet hmid.2)
    · have hidx := hsame_idx (r1 + j.val) (r1 + (2 * d - i.val)) (by omega) (by omega) hij.symm
      have hmid : r1 < r1 + j.val ∧ r1 + j.val < r2 := by omega
      have : P ⟨r1 + j.val, by omega⟩ = Q ⟨r1 + j.val, by omega⟩ := by
        have h' : (⟨r1 + (2 * d - i.val), by omega⟩ : Fin 7) = ⟨r1 + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h'] at hij; exact hij.symm
      exact absurd ⟨by omega, hmid.1, this⟩ (Nat.find_min hex_meet hmid.2)
    · have := congrArg Fin.val (hQ.2 hij); dsimp at this; exact Fin.ext (by omega)
  have hcyc : cycleGraph (2 * d) ⊑ G := by
    refine polygon_copy G (by omega) cyc hcyc_inj ?_
    intro i; have hi := i.isLt
    by_cases h1 : i.val < d
    · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      unfold cyc; simp only [hsucc, show i.val ≤ d by omega, show i.val + 1 ≤ d by omega, ↓reduceDIte]
      have hst := hP.1 ⟨r1 + i.val, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
      have ha : r1 + i.val + 1 = r1 + (i.val + 1) := by omega
      simpa [ha] using hst
    · by_cases h2 : i.val = d
      · have hsucc : (i + 1).val = d + 1 := by rw [Fin.val_add, h1val, h2, Nat.mod_eq_of_lt (by omega)]
        unfold cyc; simp only [h2, hsucc, le_rfl, show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte]
        have ha : (⟨r1 + d, by omega⟩ : Fin 7) = ⟨r2, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        rw [ha, heq2]
        have hst := hQ.1 ⟨r1 + (2 * d - (d + 1)), by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
        have hb : (⟨r1 + (2 * d - (d + 1)) + 1, by omega⟩ : Fin 7) = ⟨r2, by omega⟩ := Fin.ext (by dsimp [d]; omega)
        rw [hb] at hst; exact hst.symm
      · by_cases h3 : i.val + 1 < 2 * d
        · have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt h3]
          unfold cyc; simp only [hsucc, show ¬ (i.val ≤ d) by omega, show ¬ (i.val + 1 ≤ d) by omega, ↓reduceDIte]
          have hst := hQ.1 ⟨r1 + (2 * d - (i.val + 1)), by omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
          have hb : (⟨r1 + (2 * d - (i.val + 1)) + 1, by omega⟩ : Fin 7) = ⟨r1 + (2 * d - i.val), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hb] at hst; exact hst.symm
        · have hzero : (i + 1).val = 0 := by rw [Fin.val_add, h1val, show i.val + 1 = 2 * d by omega, Nat.mod_self]
          unfold cyc; simp only [hzero, show ¬ (i.val ≤ d) by omega, Nat.zero_le, ↓reduceDIte, Nat.add_zero]
          rw [heq1]
          have hst := hQ.1 ⟨r1, by omega⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hst
          have ha : (⟨r1 + (2 * d - i.val), by omega⟩ : Fin 7) = ⟨r1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha]; exact hst.symm
  have hd_cases : 2 * d ≤ 8 ∨ 2 * d = 10 ∨ 2 * d = 12 := by omega
  rcases hd_cases with hle8 | h10 | h12
  · exact hgirth (2 * d) (by omega) hle8 hcyc
  · rw [h10] at hcyc; exact hno10 hcyc
  · rw [h12] at hcyc; exact hno12 hcyc

private theorem fiber_le_two_of_girth9_no_c10_no_c12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 t : V) :
    ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card ≤ 2 := by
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
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq7⟩⟩
      have hp7 : p ⟨7, by omega⟩ = p0 ⟨7, by omega⟩ := by
        by_contra hne; exact hno_match p hp p0 hp0 hp1 hne
      have hq1 : q ⟨1, by omega⟩ = p0 ⟨1, by omega⟩ := by
        by_contra hne; exact hno_match q hq p0 hp0 hne hq7
      exact hno_match p hp q hq (hq1.symm ▸ hp1) (hp7.symm ▸ hq7.symm)
    rcases hrc with hrow | hcol
    · -- Row case: map p ↦ p 2 ∈ (N(a0).erase s0) (card = 2)
      let a0 := p0 ⟨1, by omega⟩
      have hmaps : ∀ p ∈ Ft, p ⟨2, by omega⟩ ∈ (G.neighborFinset a0).erase s0 := by
        intro p hp
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hp1 : p ⟨1, by omega⟩ = a0 := hrow p hp
        refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset G a0 _).mpr (hp1 ▸ hpW.2.1 ⟨1, by omega⟩)⟩
        intro heq; exact hpW.2.2 0 (by omega) (hpW.1.trans heq.symm)
      have hinj : ∀ p ∈ Ft, ∀ q ∈ Ft, p ⟨2, by omega⟩ = q ⟨2, by omega⟩ → p = q := by
        intro p hp q hq h2
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
        have hsub := two_length6_paths_eq_of_girth9_no_c10_no_c12 hgirth hno10 hno12
          (isSimplePath_sub hP 2 8 (by omega) (by omega)) (isSimplePath_sub hQ 2 8 (by omega) (by omega))
          (by simpa using h2) (by simpa using (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
        funext i
        rcases lt_or_ge i.val 2 with hlt | hge
        · have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h0 | h1
          · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi, hpW.1, hqW.1]
          · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi, hrow p hp, hrow q hq]
        · have h' := congrFun hsub ⟨i.val - 2, by have := i.isLt; omega⟩
          dsimp only at h'
          have hi : (⟨2 + (i.val - 2), by omega⟩ : Fin 9) = i := Fin.ext (by dsimp; omega)
          rwa [hi] at h'
      calc Ft.card ≤ ((G.neighborFinset a0).erase s0).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 2 := by
            rw [Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hdeg a0]
            exact (mem_neighborFinset G a0 s0).mpr (hp0W.1 ▸ (hp0W.2.1 ⟨0, by omega⟩)).symm
    · -- Column case: map p ↦ p 6 ∈ (N(b0).erase t) (card = 2)
      let b0 := p0 ⟨7, by omega⟩
      have hmaps : ∀ p ∈ Ft, p ⟨6, by omega⟩ ∈ (G.neighborFinset b0).erase t := by
        intro p hp
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hp7 : p ⟨7, by omega⟩ = b0 := hcol p hp
        have hpt : p ⟨8, by omega⟩ = t := (mem_filter.mp hp).2
        refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset G b0 _).mpr (hp7 ▸ (hpW.2.1 ⟨6, by omega⟩).symm)⟩
        intro heq; exact hpW.2.2 6 (by omega) (heq.trans hpt.symm)
      have hinj : ∀ p ∈ Ft, ∀ q ∈ Ft, p ⟨6, by omega⟩ = q ⟨6, by omega⟩ → p = q := by
        intro p hp q hq h6
        have hpW := mem_nbWalks.mp (mem_filter.mp hp).1
        have hqW := mem_nbWalks.mp (mem_filter.mp hq).1
        have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
        have hQ := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hqW
        have hsub := two_length6_paths_eq_of_girth9_no_c10_no_c12 hgirth hno10 hno12
          (isSimplePath_sub hP 0 6 (by omega) (by omega)) (isSimplePath_sub hQ 0 6 (by omega) (by omega))
          (by simpa using hpW.1.trans hqW.1.symm) (by simpa using h6)
        funext i
        rcases le_or_gt i.val 6 with hle | hgt
        · have h' := congrFun hsub ⟨i.val, by omega⟩
          dsimp only at h'
          have hi : (⟨0 + i.val, by omega⟩ : Fin 9) = i := Fin.ext (by dsimp; omega)
          rwa [hi] at h'
        · have : i.val = 7 ∨ i.val = 8 := by have := i.isLt; omega
          rcases this with h7 | h8
          · have hi : i = ⟨7, by omega⟩ := Fin.ext h7; rw [hi, hcol p hp, hcol q hq]
          · have hi : i = ⟨8, by omega⟩ := Fin.ext h8; rw [hi, (mem_filter.mp hp).2, (mem_filter.mp hq).2]
      calc Ft.card ≤ ((G.neighborFinset b0).erase t).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 2 := by
            rw [Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hdeg b0]
            exact (mem_neighborFinset G b0 t).mpr (hp0t ▸ (hp0W.2.1 ⟨7, by omega⟩))
  · change Ft.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; omega

private theorem card_ge_193_of_girth9_no_c10_no_c12_no_c16 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno12 : ¬ cycleGraph 12 ⊑ G)
    (hno16 : ¬ cycleGraph 16 ⊑ G) (s0 : V) :
    193 ≤ Fintype.card V := by
  have h384 : (nbWalks G s0 8).card = 384 := by
    rw [card_nbWalks G hdeg s0 8 (by omega)]; norm_num
  have hmaps : ∀ p ∈ nbWalks G s0 8, p ⟨8, by omega⟩ ∈ Finset.univ.erase s0 := by
    intro p hp
    have hpW := mem_nbWalks.mp hp
    have hP := nbWalk_isSimplePath (fun L h3 hL => hgirth L h3 (by omega)) hpW
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have : (⟨8, by omega⟩ : Fin 9) = ⟨0, by omega⟩ := hP.2 (heq.trans hpW.1.symm)
    have : (8 : ℕ) = 0 := congrArg Fin.val this
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin 9 → V => p ⟨8, by omega⟩) hmaps] at h384
  have hle : (∑ t ∈ Finset.univ.erase s0,
      ((nbWalks G s0 8).filter (fun p => p ⟨8, by omega⟩ = t)).card) ≤
      ∑ _t ∈ Finset.univ.erase s0, 2 :=
    Finset.sum_le_sum fun t _ => fiber_le_two_of_girth9_no_c10_no_c12 G hdeg hgirth hno10 hno12 hno16 s0 t
  rw [h384, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ] at hle
  omega

end MooreEngine

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n hn150 G _ hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 hno9 hno10 _h11 hno12 _hfar _heven hn106
  by_cases h16 : cycleGraph 16 ⊑ G
  · obtain ⟨v, c, hc, hlen⟩ := exists_walk_cycle_of_copy G (by omega) h16
    exact ⟨4, v, c, by omega, hc, by norm_num; exact hlen⟩
  · have hg9 : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G := by
      intro L h3 h8
      have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_c3_of_hyp G hno3
      · exact no_c4_of_hyp G hno4
      · exact hno5
      · exact hno6
      · exact hno7
      · exact hno8
    have hge193 : 193 ≤ n := by
      simpa using card_ge_193_of_girth9_no_c10_no_c12_no_c16 G hdeg hg9 hno10 hno12 h16 ⟨0, by omega⟩
    omega
