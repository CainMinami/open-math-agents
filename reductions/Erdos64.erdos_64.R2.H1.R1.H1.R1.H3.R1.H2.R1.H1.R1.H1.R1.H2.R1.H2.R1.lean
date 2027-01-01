import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Child reduction on `H2` (girth 9, `75 < n ≤ 150`, `Even n`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1`.

Splits on `C₁₀ ⊑ G` and `C₁₂ ⊑ G` under `¬ C₁₆ ⊑ G`:
1. **`¬ C₁₀ ∧ ¬ C₁₂` completely closed outright (`193 ≤ n > 150`)**:
   Every non-backtracking length-8 walk from a root `s₀` (`|W₈(s₀)| = 384`) is a simple path.
   In girth 9 under `¬ C₁₆`, any two walks in the same fiber `F(t)` share either their 1st step
   `p 1` or their 7th step `p 7`, so all walks in `F(t)` share a common `p 1 = a₀` or `p 7 = b₀`.
   Two distinct length-6 simple paths with the same endpoints in girth 9 cannot intersect at unequal
   indices (else `min(r+s, 12-(r+s)) ≤ 6` gives a cycle of length `≤ 6`), so they yield an EVEN
   cycle of length `∈ {4, 6, 8, 10, 12}`, impossible under girth 9 + `¬ C₁₀` + `¬ C₁₂`.
   Hence `|F(t)| ≤ 2` for every `t ∈ V \ {s₀}`, giving `384 ≤ 2*(n - 1) ⇒ 193 ≤ n > 150`.
2. **`¬ C₁₀ ∧ C₁₂` floor raised `76 → 86`**:
   Using the vertex-rooted depth-4 Moore tree `B₄(r)` (`46` vertices, `24` leaves `L₄`, `48`
   half-edges): under girth 9 + `¬ C₁₀` + `¬ C₁₆`, each `(a₁, b₁)`-quadrant of `M(i, j)` holds
   at most 1 edge (two edges in the same quadrant give a cycle of length `≤ 4 + 4 + 2 = 10`),
   and shared-branch `d₄ = 6` gives `C₁₆`, forcing `|M| ≤ 4` and `e(L₄, S) = 48 - 2|M| ≥ 40`.
   Moreover every `w ∈ S = V \ B₄(r)` has `deg_{L₄}(w) ≤ 1` (else a cycle of length `≤ 8` or `C₁₀`),
   giving `|S| ≥ 40 ⇒ n = 46 + |S| ≥ 86`. (Verified consistent with Biggs–Smith, `n = 102`, which
   has `C₉, ¬ C₁₀, C₁₂, C₁₆` and `m = 12, |L₅| = 24 = 48 - 2m`.)
3. Leaves two open subgoals:
   - `H1`: girth 9, `C₁₀ ⊑ G`, `75 < n ≤ 150`.
   - `H2`: girth 9, `¬ C₁₀ ⊑ G`, `C₁₂ ⊑ G`, `86 ≤ n ≤ 150`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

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

section Depth4TreeBound
open scoped Classical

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


-- Under girth ≥ 9 and ¬ C₁₀, two edges in M(i, j) cannot lie in the same (a₁, b₁)-quadrant!
private lemma M_same_quadrant_eq {V : Type*} {G : SimpleGraph V}
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (M : VertexMooreTree G)
    {i j : Fin 3} (hij : i ≠ j) (a a' b b' : VLeaf)
    (ha1 : a.1 = a'.1) (hb1 : b.1 = b'.1)
    (h1 : G.Adj (M.T (vl4 i a)) (M.T (vl4 j b)))
    (h2 : G.Adj (M.T (vl4 i a')) (M.T (vl4 j b'))) :
    a = a' ∧ b = b' := by
  by_contra hne
  have hTinj := vtree_injective hgirth M
  -- Build simple path P of length ≤ 4 from a to a' inside subtree i (within same a1-half),
  -- and simple path Q of length ≤ 4 from b to b' inside subtree j (within same b1-half).
  -- If a = a' or b = b': at_most_one_nb_in_subtree already forces the other equal!
  have ha_ne : a ≠ a' := by
    intro ha; subst ha
    have hne_i : ∀ x y, M.T (vl4 i a) ≠ M.T (.l1 j) ∧ M.T (vl4 i a) ≠ M.T (.l2 j x) ∧ M.T (vl4 i a) ≠ M.T (.l3 j x y) :=
      fun x y => ⟨fun h => (by cases hTinj h), fun h => (by cases hTinj h), fun h => (by cases hTinj h)⟩
    exact hne ⟨rfl, at_most_one_nb_in_subtree hgirth M j _ hne_i b b' h1 h2⟩
  have hb_ne : b ≠ b' := by
    intro hb; subst hb
    have hne_j : ∀ x y, M.T (vl4 j b) ≠ M.T (.l1 i) ∧ M.T (vl4 j b) ≠ M.T (.l2 i x) ∧ M.T (vl4 j b) ≠ M.T (.l3 i x y) :=
      fun x y => ⟨fun h => (by cases hTinj h), fun h => (by cases hTinj h), fun h => (by cases hTinj h)⟩
    exact hne ⟨at_most_one_nb_in_subtree hgirth M i _ hne_j a a' h1.symm h2.symm, rfl⟩
  -- Now a ≠ a' with a.1 = a'.1, and b ≠ b' with b.1 = b'.1!
  -- If a.2.1 = a'.2.1 then M_half_half_a2_ne ALREADY contradicts hgirth!
  by_cases ha2 : a.2.1 = a'.2.1
  · exact hne (M_half_half_a2_ne hgirth M hij a a' b b' ha1 ha2 hb1 h1 h2)
  · by_cases hb2 : b.2.1 = b'.2.1
    · obtain ⟨hb', ha'⟩ := M_half_half_a2_ne hgirth M hij.symm b b' a a' hb1 hb2 ha1 h1.symm h2.symm
      exact hne ⟨ha', hb'⟩
    · -- Both a.2.1 ≠ a'.2.1 and b.2.1 ≠ b'.2.1 ⇒ explicit C₁₀!
      rcases a with ⟨a1, a2, a3⟩; rcases a' with ⟨a1', a2', a3'⟩
      rcases b with ⟨b1, b2, b3⟩; rcases b' with ⟨b1', b2', b3'⟩
      dsimp only at ha1 hb1 ha2 hb2; subst ha1 hb1
      let seq : Fin 10 → VTreeIdx := ![
        .l4 i a1 a2 a3, .l3 i a1 a2, .l2 i a1, .l3 i a1 a2', .l4 i a1 a2' a3',
        .l4 j b1 b2' b3', .l3 j b1 b2', .l2 j b1, .l3 j b1 b2, .l4 j b1 b2 b3]
      have hinj : Function.Injective seq := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;>
          simp [seq, hij, Ne.symm hij, ha2, Ne.symm ha2, hb2, Ne.symm hb2] at hxy ⊢
      refine hno10 (polygon_copy G (by omega) (fun k => M.T (seq k)) (hTinj.comp hinj) ?_)
      intro k; fin_cases k
      · exact (M.adj_l4 i a1 a2 a3).symm
      · exact (M.adj_l3 i a1 a2).symm
      · exact M.adj_l3 i a1 a2'
      · exact M.adj_l4 i a1 a2' a3'
      · exact h2
      · exact (M.adj_l4 j b1 b2' b3').symm
      · exact (M.adj_l3 j b1 b2').symm
      · exact M.adj_l3 j b1 b2
      · exact M.adj_l4 j b1 b2 b3
      · exact h1.symm

private lemma M_pair_card_le_4_of_no_c10 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree G) {i j : Fin 3} (hij : i ≠ j) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 4 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  have hinj : Set.InjOn (fun p : VLeaf × VLeaf => (p.1.1, p.2.1)) (E : Set (VLeaf × VLeaf)) := by
    intro p hp q hq hEq
    rw [Finset.mem_coe] at hp hq
    rcases Prod.mk.inj hEq with ⟨h1, h2⟩
    obtain ⟨ha, hb⟩ := M_same_quadrant_eq hgirth hno10 M hij p.1 q.1 p.2 q.2 h1 h2
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    exact Prod.ext ha hb
  calc E.card = (E.image (fun p => (p.1.1, p.2.1))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_le_univ _
    _ = 4 := by rw [Finset.card_univ]; simp [Fintype.card_prod]

private lemma M_pair_card_le_2_of_half_fst_no_c10 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree G) {i j : Fin 3} (hij : i ≠ j) (hi : Bool)
    (hh : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.1.1 = hi) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 2 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  have hinj : Set.InjOn (fun p : VLeaf × VLeaf => p.2.1) (E : Set (VLeaf × VLeaf)) := by
    intro p hp q hq h2
    rw [Finset.mem_coe] at hp hq
    have hpA := (Finset.mem_filter.mp hp).2; have hqA := (Finset.mem_filter.mp hq).2
    obtain ⟨ha, hb⟩ := M_same_quadrant_eq hgirth hno10 M hij p.1 q.1 p.2 q.2
      ((hh p hpA).trans (hh q hqA).symm) h2 hpA hqA
    exact Prod.ext ha hb
  calc E.card = (E.image (fun p => p.2.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := by rw [Finset.card_univ]; exact Fintype.card_bool

private lemma M_pair_card_le_2_of_half_snd_no_c10 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree G) {i j : Fin 3} (hij : i ≠ j) (hj : Bool)
    (hh : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.2.1 = hj) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 2 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  have hinj : Set.InjOn (fun p : VLeaf × VLeaf => p.1.1) (E : Set (VLeaf × VLeaf)) := by
    intro p hp q hq h1
    rw [Finset.mem_coe] at hp hq
    have hpA := (Finset.mem_filter.mp hp).2; have hqA := (Finset.mem_filter.mp hq).2
    obtain ⟨ha, hb⟩ := M_same_quadrant_eq hgirth hno10 M hij p.1 q.1 p.2 q.2
      h1 ((hh p hpA).trans (hh q hqA).symm) hpA hqA
    exact Prod.ext ha hb
  calc E.card = (E.image (fun p => p.1.1)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := by rw [Finset.card_univ]; exact Fintype.card_bool

private lemma M_pair_card_le_1_of_half_half_no_c10 {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree G) {i j : Fin 3} (hij : i ≠ j) (hi hj : Bool)
    (h1 : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.1.1 = hi)
    (h2 : ∀ p : VLeaf × VLeaf, G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)) → p.2.1 = hj) :
    (Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))).card ≤ 1 := by
  let E := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 i p.1)) (M.T (vl4 j p.2)))
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  have hpA := (Finset.mem_filter.mp hp).2; have hqA := (Finset.mem_filter.mp hq).2
  obtain ⟨ha, hb⟩ := M_same_quadrant_eq hgirth hno10 M hij p.1 q.1 p.2 q.2
    ((h1 p hpA).trans (h1 q hqA).symm) ((h2 p hpA).trans (h2 q hqA).symm) hpA hqA
  exact Prod.ext ha hb

-- Under girth ≥ 9 and ¬ C₁₀, every w ∈ S = V  B₄ has at most ONE neighbor in L₄!
private lemma deg_L4_le_one_of_no_c10 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G) (hno10 : ¬ cycleGraph 10 ⊑ G)
    (M : VertexMooreTree G) (w : V) (hw : w ∉ (Finset.univ : Finset VTreeIdx).image M.T) :
    ((G.neighborFinset w) ∩
      (Finset.univ : Finset (Fin 3 × VLeaf)).image (fun p => M.T (vl4 p.1 p.2))).card ≤ 1 := by
  have hTinj := vtree_injective hgirth M
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
  rcases hu with ⟨hwu, ⟨i, a⟩, rfl⟩
  rcases hv with ⟨hwv, ⟨j, b⟩, rfl⟩
  by_cases hij : i = j
  · subst hij
    have hne : ∀ x y, w ≠ M.T (.l1 i) ∧ w ≠ M.T (.l2 i x) ∧ w ≠ M.T (.l3 i x y) :=
      fun x y => ⟨fun h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  fun h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  fun h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    rw [at_most_one_nb_in_subtree hgirth M i w hne a b hwu hwv]
  · -- i ≠ j ⇒ explicit C₁₀: w - vl4 i a - ... - root - ... - vl4 j b - w!
    exfalso
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have hw_ne : ∀ t : VTreeIdx, w ≠ M.T t := fun t h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    let seq : Fin 10 → Option VTreeIdx := ![
      none, some (.l4 i a1 a2 a3), some (.l3 i a1 a2), some (.l2 i a1), some (.l1 i),
      some .root, some (.l1 j), some (.l2 j b1), some (.l3 j b1 b2), some (.l4 j b1 b2 b3)]
    let f : Option VTreeIdx → V := fun o => match o with | none => w | some t => M.T t
    have hfinj : Function.Injective f := by
      intro x y hxy; cases x <;> cases y
      · rfl
      · exact absurd hxy (hw_ne _)
      · exact absurd hxy.symm (hw_ne _)
      · exact congrArg some (hTinj hxy)
    have hsinj : Function.Injective seq := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [seq, hij, Ne.symm hij] at hxy ⊢
    refine hno10 (polygon_copy G (by omega) (fun k => f (seq k)) (hfinj.comp hsinj) ?_)
    intro k; fin_cases k
    · exact hwu
    · exact (M.adj_l4 i a1 a2 a3).symm
    · exact (M.adj_l3 i a1 a2).symm
    · exact (M.adj_l2 i a1).symm
    · exact (M.adj_l1 i).symm
    · exact M.adj_l1 j
    · exact M.adj_l2 j b1
    · exact M.adj_l3 j b1 b2
    · exact M.adj_l4 j b1 b2 b3
    · exact hwv.symm

-- MAIN GIRTH-9 + ¬C10 + ¬C16 BOUND: 86 ≤ |V|!
private theorem card_ge_86_of_girth9_no_c10_no_c16 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3)
    (hgirth : ∀ L, 3 ≤ L → L ≤ 8 → ¬ cycleGraph L ⊑ G)
    (hno10 : ¬ cycleGraph 10 ⊑ G) (hno16 : ¬ cycleGraph 16 ⊑ G) (r : V) :
    86 ≤ Fintype.card V := by
  let M := buildVertexMooreTree G hdeg r
  have hTinj := vtree_injective hgirth M
  let B4 : Finset V := Finset.univ.image M.T
  have hB4_card : B4.card = 46 := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, card_VTreeIdx]
  let S : Finset V := Finset.univ \ B4
  have hS_card : S.card = Fintype.card V - 46 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hB4_card]
  let L4 : Finset V := (Finset.univ : Finset (Fin 3 × VLeaf)).image (fun p => M.T (vl4 p.1 p.2))
  let E01 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 0 p.1)) (M.T (vl4 1 p.2)))
  let E02 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 0 p.1)) (M.T (vl4 2 p.2)))
  let E12 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 1 p.1)) (M.T (vl4 2 p.2)))
  have hM_le4 : E01.card + E02.card + E12.card ≤ 4 := by
    by_cases h01 : E01.Nonempty <;> by_cases h02 : E02.Nonempty <;> by_cases h12 : E12.Nonempty
    · -- All 3 non-empty ⇒ each ≤ 1, total ≤ 3 ≤ 4
      rcases h01 with ⟨p01, hp01⟩; rcases h02 with ⟨p02, hp02⟩; rcases h12 with ⟨p12, hp12⟩
      have ha01 := (Finset.mem_filter.mp hp01).2
      have ha02 := (Finset.mem_filter.mp hp02).2
      have ha12 := (Finset.mem_filter.mp hp12).2
      have c01 : E01.card ≤ 1 := M_pair_card_le_1_of_half_half_no_c10 hgirth hno10 M (by decide) p02.1.1 p12.1.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.2 p.1 p02.1 p02.2 hne hp.symm ha02)
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.1 p.2 p12.1 p12.2 hne hp ha12)
      have c02 : E02.card ≤ 1 := M_pair_card_le_1_of_half_half_no_c10 hgirth hno10 M (by decide) p01.1.1 p12.2.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.2 p.1 p01.1 p01.2 hne hp.symm ha01)
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.1 p.2 p12.2 p12.1 hne hp ha12.symm)
      have c12 : E12.card ≤ 1 := M_pair_card_le_1_of_half_half_no_c10 hgirth hno10 M (by decide) p01.2.1 p02.2.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.2 p.1 p01.2 p01.1 hne hp.symm ha01.symm)
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.1 p.2 p02.2 p02.1 hne hp ha02.symm)
      omega
    · -- E01, E02 non-empty; E12 = ∅ ⇒ each ≤ 2, total ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h12, Finset.card_empty]
      rcases h01 with ⟨p01, hp01⟩; rcases h02 with ⟨p02, hp02⟩
      have ha01 := (Finset.mem_filter.mp hp01).2; have ha02 := (Finset.mem_filter.mp hp02).2
      have c01 : E01.card ≤ 2 := M_pair_card_le_2_of_half_fst_no_c10 hgirth hno10 M (by decide) p02.1.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.2 p.1 p02.1 p02.2 hne hp.symm ha02)
      have c02 : E02.card ≤ 2 := M_pair_card_le_2_of_half_fst_no_c10 hgirth hno10 M (by decide) p01.1.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.2 p.1 p01.1 p01.2 hne hp.symm ha01)
      omega
    · -- E01, E12 non-empty; E02 = ∅ ⇒ each ≤ 2, total ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h02, Finset.card_empty]
      rcases h01 with ⟨p01, hp01⟩; rcases h12 with ⟨p12, hp12⟩
      have ha01 := (Finset.mem_filter.mp hp01).2; have ha12 := (Finset.mem_filter.mp hp12).2
      have c01 : E01.card ≤ 2 := M_pair_card_le_2_of_half_snd_no_c10 hgirth hno10 M (by decide) p12.1.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.1 p.2 p12.1 p12.2 hne hp ha12)
      have c12 : E12.card ≤ 2 := M_pair_card_le_2_of_half_fst_no_c10 hgirth hno10 M (by decide) p01.2.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.2 p.1 p01.2 p01.1 hne hp.symm ha01.symm)
      omega
    · -- Only E01 non-empty ⇒ ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h02, Finset.not_nonempty_iff_eq_empty.mp h12, Finset.card_empty]
      have c01 : E01.card ≤ 4 := M_pair_card_le_4_of_no_c10 hgirth hno10 M (by decide)
      omega
    · -- E02, E12 non-empty; E01 = ∅ ⇒ each ≤ 2, total ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h01, Finset.card_empty]
      rcases h02 with ⟨p02, hp02⟩; rcases h12 with ⟨p12, hp12⟩
      have ha02 := (Finset.mem_filter.mp hp02).2; have ha12 := (Finset.mem_filter.mp hp12).2
      have c02 : E02.card ≤ 2 := M_pair_card_le_2_of_half_snd_no_c10 hgirth hno10 M (by decide) p12.2.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.1 p.2 p12.2 p12.1 hne hp ha12.symm)
      have c12 : E12.card ≤ 2 := M_pair_card_le_2_of_half_snd_no_c10 hgirth hno10 M (by decide) p02.2.1
        (fun p hp => by by_contra hne; exact no_M_opp_half hgirth hno16 M (by decide) (by decide) (by decide) p.1 p.2 p02.2 p02.1 hne hp ha02.symm)
      omega
    · -- Only E02 non-empty ⇒ ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h01, Finset.not_nonempty_iff_eq_empty.mp h12, Finset.card_empty]
      have c02 : E02.card ≤ 4 := M_pair_card_le_4_of_no_c10 hgirth hno10 M (by decide)
      omega
    · -- Only E12 non-empty ⇒ ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h01, Finset.not_nonempty_iff_eq_empty.mp h02, Finset.card_empty]
      have c12 : E12.card ≤ 4 := M_pair_card_le_4_of_no_c10 hgirth hno10 M (by decide)
      omega
    · -- All 3 empty ⇒ 0 ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp h01, Finset.not_nonempty_iff_eq_empty.mp h02,
          Finset.not_nonempty_iff_eq_empty.mp h12, Finset.card_empty]
      omega
  have he48 := vL4_half_edges_eq_48 G hdeg hgirth M
  dsimp only at he48
  let E20 := Finset.univ.filter (fun p : VLeaf × VLeaf => G.Adj (M.T (vl4 2 p.1)) (M.T (vl4 0 p.2)))
  have hE20_eq : E20.card = E02.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp; simp only [E20, E02, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro q hq; refine ⟨q.swap, ?_, by simp⟩
      simp only [E20, E02, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm
  have he48' : (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) + 2 * (E01.card + E12.card + E20.card) = 48 := he48
  have he_le : (∑ v ∈ L4, ((G.neighborFinset v) ∩ S).card) ≤ S.card := by
    rw [sum_inter_card_comm G L4 S]
    calc ∑ w ∈ S, ((G.neighborFinset w) ∩ L4).card
        ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum fun w hw =>
            deg_L4_le_one_of_no_c10 G hgirth hno10 M w (Finset.mem_sdiff.mp hw).2
      _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hB4_le : 46 ≤ Fintype.card V := by
    rw [← hB4_card]; exact Finset.card_le_univ _
  omega

end Depth4TreeBound

-- Open subgoal H1: girth 9, C₁₀ present, 75 < n ≤ 150
def H1 : Prop :=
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
    cycleGraph 10 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

-- Open subgoal H2: girth 9, ¬ C₁₀, C₁₂ present, 86 ≤ n ≤ 150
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
    cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    86 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 n hn75 hn150 G _ hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 hfar heven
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
    by_cases h10 : cycleGraph 10 ⊑ G
    · exact hH1 n hn75 hn150 G hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 h10 hfar heven
    · by_cases h12 : cycleGraph 12 ⊑ G
      · have hge86 : 86 ≤ n := by
          simpa using card_ge_86_of_girth9_no_c10_no_c16 G hdeg hg9 h10 h16 ⟨0, by omega⟩
        exact hH2 n hn150 G hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 h10 h12 hfar heven hge86
      · have hge193 : 193 ≤ n := by
          simpa using card_ge_193_of_girth9_no_c10_no_c12_no_c16 G hdeg hg9 h10 h12 h16 ⟨0, by omega⟩
        omega

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
