import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R2
import Mathlib

-- Step PoincareConjecture.poincare_conjecture.variants.dimension_four.R2.H1: hypothesis H1 of reduction PoincareConjecture.poincare_conjecture.variants.dimension_four.R2
-- Credit: @Rahpaka
-- H1 := ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

-- Noncontractibility of the sphere via Poincare-Miranda.
-- Reference: G. Voutsadakis, The Brouwer Fixed Point Theorem and Related Results
-- https://www.voutsadakis.com/TEACH/LECTURES/ALGTOPOL/Chapter3.pdf
-- The radial argument below uses the signed cube directly.

namespace SphereByCube

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4fd7385b4e07e66b5e6a6f003c4d5a83f3060cf/proofs/mo-408771.lean#L14-L439
-- Credit: @evnsnclr (PR 259854), Apache-2.0. The following Cube section
-- is the cubical proof of the Poincare-Miranda theorem from that file,
-- updated to the current push Not tactic.
open Finset
open scoped BigOperators

namespace Cube

variable {ι : Type*} [DecidableEq ι]

-- A grid cell is specified by its lower vertex and the coordinates in which it varies.
abbrev Grid (ι : Type*) := ι → ℕ
abbrev Cochain (ι : Type*) := Finset ι → Grid ι → ZMod 2

def step (i : ι) (k : ℕ) (x : Grid ι) : Grid ι := x + Pi.single i k

@[simp] theorem step_zero (i : ι) (x : Grid ι) : step i 0 x = x := by
  simp [step]

theorem step_same (i : ι) (k l : ℕ) (x : Grid ι) :
    step i k (step i l x) = step i (l + k) x := by
  simp [step, add_assoc, Pi.single_add]

theorem step_comm (i j : ι) (k l : ℕ) (x : Grid ι) :
    step i k (step j l x) = step j l (step i k x) := by
  simp [step, add_right_comm]

def delta (C : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (C (s.erase i) (step i 1 x) + C (s.erase i) x)

private theorem double_zero (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  decide +revert

private theorem sum_swap (s : Finset ι) (g : ι → ι → ZMod 2) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, g i j) = ∑ i ∈ s, ∑ j ∈ s.erase i, g j i := by
  have expand (i : ι) (h : ι → ZMod 2) :
      (∑ j ∈ s.erase i, h j) = ∑ j ∈ s, if j = i then 0 else h j := by
    have hfilter : s.erase i = s.filter (· ≠ i) := by
      ext j
      simp [and_comm]
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j = i <;> simp [hji]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i = j
  · subst j
    rfl
  · simp [hij, Ne.symm hij]

theorem delta_sq (C : Cochain ι) (s : Finset ι) (x : Grid ι) :
    delta (delta C) s x = 0 := by
  let a (i j : ι) := C ((s.erase i).erase j) (step j 1 (step i 1 x))
  let b (i j : ι) := C ((s.erase i).erase j) (step i 1 x)
  let c (i j : ι) := C ((s.erase i).erase j) x
  have erase_twice (i j : ι) : (s.erase i).erase j = (s.erase j).erase i := by
    ext
    simp only [mem_erase]
    tauto
  have ha (i j) : a i j = a j i := by simp [a, erase_twice, step_comm]
  have hb (i j) :
      C ((s.erase i).erase j) (step j 1 x) = b j i := by simp [b, erase_twice]
  have hc (i j) : c i j = c j i := by simp [c, erase_twice]
  have outer (g : ι → ι → ZMod 2) (hg : ∀ i j, g i j = g j i) :
      ∑ i ∈ s, ∑ j ∈ s.erase i, g i j = 0 := by
    rw [Finset.sum_sigma']
    apply Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩)
    · rintro ⟨i, j⟩ h
      simp only [mem_sigma, mem_erase] at h
      rw [← hg]
      exact double_zero _
    · rintro ⟨i, j⟩ h hn he
      simp only [mem_sigma, mem_erase] at h
      exact h.2.1 (congrArg Sigma.fst he)
    · intros
      rfl
    · rintro ⟨i, j⟩ h
      simp only [mem_sigma, mem_erase] at h ⊢
      exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩
  change (∑ i ∈ s, ((∑ j ∈ s.erase i, (a i j + b i j)) +
    (∑ j ∈ s.erase i, (C ((s.erase i).erase j) (step j 1 x) + c i j)))) = 0
  simp only [hb, Finset.sum_add_distrib, outer a ha, outer c hc, zero_add, add_zero]
  rw [← sum_swap s b, double_zero]

def unit : Cochain ι := fun s _ => if s = ∅ then 1 else 0

def weighted (f : Grid ι → ZMod 2) (C : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (f (step i 1 x) + f x) * C (s.erase i) (step i 1 x)

def cup (F : ι → Grid ι → ZMod 2) : List ι → Cochain ι
  | [] => unit
  | i :: l => weighted (F i) (cup F l)

theorem delta_unit (s : Finset ι) (x : Grid ι) : delta (unit : Cochain ι) s x = 0 := by
  simp [delta, unit, double_zero]

theorem delta_mul (f : Grid ι → ZMod 2) (C : Cochain ι) (s : Finset ι) (x : Grid ι) :
    delta (fun t y => f y * C t y) s x = weighted f C s x + f x * delta C s x := by
  simp only [delta, weighted, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [add_mul, mul_add]
  abel_nf
  rw [two_zsmul, double_zero, add_zero]

theorem delta_cup (F : ι → Grid ι → ZMod 2) (l : List ι) (s : Finset ι) (x : Grid ι) :
    delta (cup F l) s x = 0 := by
  induction l generalizing s x with
  | nil => exact delta_unit _ _
  | cons i l ih =>
    have h (t : Finset ι) (y : Grid ι) :
        weighted (F i) (cup F l) t y = delta (fun s x => F i x * cup F l s x) t y := by
      rw [delta_mul, ih, mul_zero, add_zero]
    change delta (weighted (F i) (cup F l)) s x = 0
    rw [show weighted (F i) (cup F l) = delta (fun s x => F i x * cup F l s x)
      from funext (fun t => funext (h t))]
    exact delta_sq _ _ _

theorem step_at (x : Grid ι) (i : ι) (k : ℕ) : step i k x i = x i + k := by
  simp [step]

theorem step_off (x : Grid ι) {i j : ι} (h : j ≠ i) (k : ℕ) :
    step i k x j = x j := by
  simp [step, Pi.single_eq_of_ne h]

theorem cup_zero (F : ι → Grid ι → ZMod 2) (l : List ι)
    (P : Finset ι → Grid ι → Prop) (s : Finset ι) (x : Grid ι) (hx : P s x)
    (hs : ∀ t i, i ∈ t → ∀ y, P t y → P (t.erase i) (step i 1 y))
    (j : ι) (hj : j ∈ l) (c : ZMod 2) (hc : ∀ t y, P t y → F j y = c) :
    cup F l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hj
  | cons i l ih =>
    simp only [cup, weighted]
    apply Finset.sum_eq_zero
    intro k hk
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [hc _ _ hx, hc _ _ (hs s k hk x hx), double_zero, zero_mul]
    · rw [ih (s.erase k) (step k 1 x) (hs s k hk x hx) hj, mul_zero]

def gridSum (N : ℕ) : List ι → (Grid ι → ZMod 2) → Grid ι → ZMod 2
  | [] => id
  | i :: l => fun f => gridSum N l (fun x => ∑ k ∈ range N, f (step i k x))

theorem gridSum_congr (N : ℕ) (l : List ι) (P : Grid ι → Prop)
    (hs : ∀ i ∈ l, ∀ k < N, ∀ x, P x → P (step i k x))
    (f g : Grid ι → ZMod 2) (h : ∀ x, P x → f x = g x) (x : Grid ι) (hx : P x) :
    gridSum N l f x = gridSum N l g x := by
  induction l generalizing f g with
  | nil => exact h x hx
  | cons i l ih =>
    apply ih (fun j hj => hs j (List.mem_cons_of_mem i hj)) _ _ _ 
    intro y hy
    exact Finset.sum_congr rfl fun k hk =>
      h (step i k y) (hs i (List.mem_cons_self) k (mem_range.mp hk) y hy)

theorem gridSum_zero (N : ℕ) (l : List ι) :
    gridSum N l (fun _ => 0 : Grid ι → ZMod 2) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [gridSum] using ih

theorem gridSum_add (N : ℕ) (l : List ι) (f g : Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => f y + g y) x = gridSum N l f x + gridSum N l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    simp only [gridSum, Finset.sum_add_distrib]
    exact ih (fun y => ∑ k ∈ range N, f (step i k y))
      (fun y => ∑ k ∈ range N, g (step i k y))

theorem gridSum_sum {α : Type*} (N : ℕ) (l : List ι) (s : Finset α)
    (f : α → Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, gridSum N l (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gridSum_zero]
  | @insert i s hi ih => simp only [sum_insert hi, gridSum_add, ih]

theorem gridSum_perm (N : ℕ) {l m : List ι} (h : l.Perm m) (f : Grid ι → ZMod 2) :
    gridSum N l f = gridSum N m f := by
  induction h generalizing f with
  | nil => rfl
  | cons i h ih => exact ih _
  | swap i j l =>
    simp only [gridSum]
    congr 1
    funext y
    rw [Finset.sum_comm]
    simp_rw [step_comm j i]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

theorem gridSum_shift (N : ℕ) (l : List ι) (i : ι) (k : ℕ)
    (f : Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => f (step i k y)) x = gridSum N l f (step i k x) := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [gridSum]
    simp_rw [step_comm i j]
    exact ih (fun y => ∑ k' ∈ range N, f (step j k' y))

theorem telescope (N : ℕ) (i : ι) (x : Grid ι) (f : Grid ι → ZMod 2) :
    (∑ k ∈ range N, (f (step i 1 (step i k x)) + f (step i k x))) =
      f (step i N x) + f x := by
  induction N with
  | zero => simp [double_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, step_same]
    calc
      _ = (f (step i N x) + f (step i N x)) + (f (step i (N+1) x) + f x) := by ac_rfl
      _ = _ := by rw [double_zero, zero_add]

theorem gridSum_boundary (N : ℕ) (l : List ι) (i : ι) (hi : i ∈ l)
    (f : Grid ι → ZMod 2) (x : Grid ι) :
    gridSum N l (fun y => f (step i 1 y) + f y) x =
      gridSum N (l.erase i) f (step i N x) + gridSum N (l.erase i) f x := by
  rw [gridSum_perm N (List.perm_cons_erase hi)]
  simp only [gridSum, telescope, gridSum_add, gridSum_shift]

theorem boundary_zero (N : ℕ) (l : List ι) (i : ι) (hi : i ∉ l)
    (f : Grid ι → ZMod 2) (x : Grid ι) (h : ∀ y, y i = x i → f y = 0) :
    gridSum N l f x = 0 := by
  rw [gridSum_congr N l (fun y => y i = x i) (fun j hj k _ y hy => by
    rw [step_off _ (fun h : i = j => hi (h.symm ▸ hj)) _, hy]) f (fun _ => 0) h x rfl]
  rw [gridSum_zero]
  rfl

-- Interior faces cancel in pairs. The surviving boundary sum is one.
theorem grid_degree (N : ℕ) (F : ι → Grid ι → ZMod 2)
    (h0 : ∀ i y, y i = 0 → F i y = 0) (hN : ∀ i y, y i = N → F i y = 1)
    (l : List ι) (hl : l.Nodup) (x : Grid ι) (hx : ∀ i ∈ l, x i = 0) :
    gridSum N l (cup F l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => simp [gridSum, cup, unit]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    let s := (j :: l).toFinset
    change gridSum N (j :: l) (weighted (F j) (cup F l) s) x = 1
    have rew : weighted (F j) (cup F l) s =
        delta (fun t y => F j y * cup F l t y) s := by
      funext y
      rw [delta_mul, delta_cup, mul_zero, add_zero]
    rw [rew]
    unfold delta
    rw [gridSum_sum, ← add_sum_erase _ _ (by simp [s] : j ∈ s)]
    have hs : s.erase j = l.toFinset := by simp [s, hj]
    have hxj := hx j List.mem_cons_self
    rw [gridSum_boundary N _ j List.mem_cons_self (fun y => F j y * cup F l (s.erase j) y),
      hs, List.erase_cons_head]
    have Upper : gridSum N l (fun y => F j y * cup F l l.toFinset y) (step j N x) =
        gridSum N l (cup F l l.toFinset) (step j N x) := by
      apply gridSum_congr N l (fun y => y j = N)
      · intro i hi k hk y hy
        rw [step_off _ (fun eq : j = i => hj (eq.symm ▸ hi)) _, hy]
      · intro y hy
        rw [hN j y hy, one_mul]
      · simp [step_at, hxj]
    rw [Upper, ih hl _ (fun i hi => by
      rw [step_off _ (fun eq : i = j => hj (eq ▸ hi)), hx i (List.mem_cons_of_mem _ hi)])]
    rw [boundary_zero N l j hj _ x (fun y hy => by rw [h0 j y (hy.trans hxj), zero_mul])]
    rw [add_zero, Finset.sum_eq_zero, add_zero]
    intro i hi
    have hil : i ∈ l := List.mem_toFinset.mp hi
    have hiall : i ∈ j :: l := List.mem_cons_of_mem _ hil
    rw [gridSum_boundary N _ i hiall (fun y => F j y * cup F l (s.erase i) y)]
    have hnot : i ∉ (j :: l).erase i := (List.nodup_cons.mpr ⟨hj, hl⟩).not_mem_erase
    have hxi := hx i hiall
    have side (z : Grid ι) (hz : ∀ y, y i = z i → F i y = F i z) :
        gridSum N ((j :: l).erase i) (fun y => F j y * cup F l (s.erase i) y) z = 0 := by
      apply boundary_zero N _ i hnot
      intro y hy
      apply mul_eq_zero.mpr
      right
      refine cup_zero F l (fun t w => i ∉ t ∧ w i = z i) (s.erase i) y
        ⟨by simp, hy⟩ ?_ i hil (F i z) ?_
      · intro t k hk w hw
        refine ⟨fun h => hw.1 (mem_of_mem_erase h), ?_⟩
        rw [step_off _ (fun eq : i = k => hw.1 (eq.symm ▸ hk)), hw.2]
      · intro t w hw
        exact hz w hw.2
    rw [side (step i N x) (fun y hy => by
      have he : step i N x i = N := by simp [step_at, hxi]
      rw [hN i y (hy.trans he), hN i _ he]),
      side x (fun y hy => by rw [h0 i y (hy.trans hxi), h0 i _ hxi]), zero_add]

theorem gridSum_vanish (N : ℕ) (l : List ι) (hl : l.Nodup) (x : Grid ι)
    (hx : ∀ i ∈ l, x i = 0) (f : Grid ι → ZMod 2)
    (hf : ∀ y, (∀ i ∈ l, y i < N) → (∀ i ∉ l, y i = x i) → f y = 0) :
    gridSum N l f x = 0 := by
  induction l generalizing f with
  | nil =>
    exact hf x (by simp) (by simp)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    change gridSum N l (fun y => ∑ k ∈ range N, f (step i k y)) x = 0
    apply ih hl (fun j hj => hx j (List.mem_cons_of_mem i hj))
    intro y hy hy'
    apply Finset.sum_eq_zero
    intro k hk
    apply hf
    · intro j hj
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        simpa [step_at, hy' i hi, hx i List.mem_cons_self] using mem_range.mp hk
      · rw [step_off _ (fun eq : j = i => hi (eq ▸ hj))]
        exact hy j hj
    · intro j hj
      rw [List.mem_cons, not_or] at hj
      rw [step_off _ hj.1, hy' j hj.2]

theorem grid_cell [Fintype ι] (N : ℕ) (F : ι → Grid ι → ZMod 2)
    (h0 : ∀ i y, y i = 0 → F i y = 0) (hN : ∀ i y, y i = N → F i y = 1) :
    ∃ x : Grid ι, (∀ i, x i < N) ∧ ∀ i, ∃ y z : Grid ι,
      (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) ∧
      (∀ j, x j ≤ z j ∧ z j ≤ x j + 1) ∧ F i y ≠ F i z := by
  classical
  by_contra h
  push Not at h
  let l := (Finset.univ : Finset ι).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have all (i : ι) : i ∈ l := by simp [l]
  have H := grid_degree N F h0 hN l hl (0 : Grid ι) (by simp)
  have Z : gridSum N l (cup F l l.toFinset) (0 : Grid ι) = 0 := by
    apply gridSum_vanish N l hl _ (by simp)
    intro x hx _
    obtain ⟨i, hi⟩ := h x (fun j => hx j (all j))
    let P (s : Finset ι) (y : Grid ι) : Prop :=
      ∀ j, x j ≤ y j ∧ y j + (if j ∈ s then 1 else 0) ≤ x j + 1
    refine cup_zero F l P _ x ?_ ?_ i (all i) (F i x) ?_
    · intro j
      constructor
      · rfl
      · split <;> omega
    · intro s k hk y hy j
      obtain ⟨hlo, hhi⟩ := hy j
      by_cases hj : j = k
      · subst j
        simp only [step_at, notMem_erase, if_false, add_zero]
        simpa [hk] using And.intro (show x k ≤ y k + 1 by omega) hhi
      · rw [step_off _ hj]
        simpa [mem_erase, hj] using And.intro hlo hhi
    · intro s y hy
      apply hi y x
      · intro j
        obtain ⟨hlo, hhi⟩ := hy j
        exact ⟨hlo, by omega⟩
      · intro j
        omega
  rw [Z] at H
  exact zero_ne_one H

-- Each sufficiently small grid has a cell in which every sign varies.
theorem miranda [Fintype ι] (F : (ι → ℝ) → (ι → ℝ)) (hF : Continuous F)
    (h0 : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i, x i = 0 → F x i < 0)
    (h1 : ∀ x ∈ Set.Icc (0 : ι → ℝ) 1, ∀ i, x i = 1 → 0 < F x i) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, F x = 0 := by
  classical
  let K := Set.Icc (0 : ι → ℝ) 1
  have hc : IsCompact K := isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hF.continuousOn)
  have hclosed := (hc.image hF).isClosed
  have hz : (0 : ι → ℝ) ∈ closure (F '' K) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := huc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hN0 : (0 : ℝ) < N := (div_pos one_pos hδ).trans hN
    have hsmall : 1 / (N : ℝ) < δ := by
      apply (div_lt_iff₀ hN0).2
      have hh := (div_lt_iff₀ hδ).1 hN
      linarith only [hh]
    let point (x : Grid ι) : ι → ℝ := fun i => ((min (x i) N : ℕ) : ℝ) / N
    have hp (x : Grid ι) : point x ∈ K := by
      constructor
      · intro i
        exact div_nonneg (Nat.cast_nonneg _) hN0.le
      · intro i
        exact (div_le_one hN0).2 (by exact_mod_cast min_le_right (x i) N)
    have near (x y : Grid ι) (hx : ∀ i, x i < N)
        (hy : ∀ i, x i ≤ y i ∧ y i ≤ x i + 1) : dist (point x) (point y) < δ := by
      apply (dist_pi_lt_iff hδ).2
      intro i
      obtain ⟨hy₀, hy₁⟩ := hy i
      have hxi := hx i
      have hyN : y i ≤ N := by omega
      change dist (((min (x i) N : ℕ) : ℝ) / N) (((min (y i) N : ℕ) : ℝ) / N) < δ
      rw [min_eq_left (hx i).le, min_eq_left hyN, Real.dist_eq, abs_sub_comm, ← sub_div]
      have hnon : 0 ≤ (y i : ℝ) - (x i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hy₀)
      have hle : (y i : ℝ) - (x i : ℝ) ≤ 1 := by
        have : (y i : ℝ) ≤ (x i : ℝ) + 1 := by exact_mod_cast hy₁
        linarith
      rw [abs_of_nonneg (div_nonneg hnon hN0.le)]
      exact (div_le_div_of_nonneg_right hle hN0.le).trans_lt hsmall
    let color (i : ι) (x : Grid ι) : ZMod 2 := if 0 < F (point x) i then 1 else 0
    have color0 (i : ι) (x : Grid ι) (hx : x i = 0) : color i x = 0 := by
      have h : point x i = 0 := by simp [point, hx]
      exact if_neg (not_lt_of_gt (h0 _ (hp x) i h))
    have color1 (i : ι) (x : Grid ι) (hx : x i = N) : color i x = 1 := by
      have h : point x i = 1 := by simp [point, hx, hN0.ne']
      exact if_pos (h1 _ (hp x) i h)
    obtain ⟨x, hx, hcell⟩ := grid_cell N color color0 color1
    refine ⟨F (point x), ⟨point x, hp x, rfl⟩, ?_⟩
    apply (dist_pi_lt_iff hε).2
    intro i
    obtain ⟨y, z, hy, hz, hne⟩ := hcell i
    have aux (y z : Grid ι) (hy : ∀ j, x j ≤ y j ∧ y j ≤ x j + 1)
        (hz : ∀ j, x j ≤ z j ∧ z j ≤ x j + 1)
        (hpos : 0 < F (point y) i) (hneg : ¬ 0 < F (point z) i) :
        dist ((0 : ι → ℝ) i) (F (point x) i) < ε := by
      have d₁ := (dist_pi_lt_iff hε).1 (hmod _ (hp x) _ (hp y) (near x y hx hy)) i
      have d₂ := (dist_pi_lt_iff hε).1 (hmod _ (hp x) _ (hp z) (near x z hx hz)) i
      rw [Real.dist_eq, abs_lt] at d₁ d₂ ⊢
      change -ε < 0 - F (point x) i ∧ 0 - F (point x) i < ε
      constructor <;> linarith [d₁.1, d₁.2, d₂.1, d₂.2, le_of_not_gt hneg]
    by_cases hy' : 0 < F (point y) i
    · exact aux y z hy hz hy' (fun hz' => hne (by simp [color, hy', hz']))
    · have hz' : 0 < F (point z) i := by
        by_contra hn
        exact hne (by simp [color, hy', hn])
      exact aux z y hz hy hz' hy'
  rw [hclosed.closure_eq] at hz
  exact hz

end Cube

open Topology Filter

/-- A contraction lets us fill the inner ball by a constant, with a
homotopy on the intervening annulus. Outside, the map is radial. -/
theorem radial_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ContractibleSpace (Metric.sphere (0 : E) 1)] :
    ∃ R : E → E, Continuous R ∧ (∀ x, ‖R x‖ = 1) ∧
      ∀ x, 1 ≤ ‖x‖ → R x = ‖x‖⁻¹ • x := by
  classical
  let S := Metric.sphere (0 : E) 1
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic S
  let D : E → E := fun x => if x = 0 then p.val else ‖x‖⁻¹ • x
  have hD (x : E) : D x ∈ S := by
    by_cases hx : x = 0
    · simpa only [D, if_pos hx] using p.property
    · change D x ∈ Metric.sphere (0 : E) 1
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [D, if_neg hx, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let d : E → S := fun x => ⟨D x, hD x⟩
  let t : E → unitInterval := fun x =>
    ⟨max 0 (min 1 (2-2*‖x‖)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have ht : Continuous t := by unfold t; fun_prop
  let R : E → S := fun x => H (t x, d x)
  have hc : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      apply (continuousAt_const (y := p)).congr
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1/2)] with y hy
      have ly : ‖y‖ < 1/2 := by simpa [Metric.mem_ball] using hy
      have te : t y = 1 := by
        apply Subtype.ext
        change max 0 (min (1 : ℝ) (2-2*‖y‖)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      change p = H (t y, d y)
      rw [te, H.apply_one]
      rfl
    · have cn : ContinuousAt D x := by
        have hn : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) x :=
          (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
        apply hn.congr
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact (if_neg hy).symm
      have cd : ContinuousAt d x := IsInducing.subtypeVal.continuousAt_iff.mpr cn
      exact H.continuous.continuousAt.comp (ht.continuousAt.prodMk_nhds cd)
  refine ⟨fun x => (R x).val, continuous_subtype_val.comp hc, ?_, ?_⟩
  · intro x
    simpa only [S, Metric.mem_sphere, dist_zero_right] using (R x).property
  · intro x hx
    have te : t x = 0 := by
      apply Subtype.ext
      change max 0 (min (1 : ℝ) (2-2*‖x‖)) = 0
      rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    have ne : x ≠ 0 := by intro he; norm_num [he] at hx
    change (H (t x, d x)).val = _
    rw [te, H.apply_zero]
    exact if_neg ne

/-- The signed cube has its boundary outside the open unit ball. On
opposite faces the corresponding radial coordinate has opposite signs. -/
theorem sphere_not_contractible (ι : Type) [Fintype ι] :
    ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  classical
  intro h
  obtain ⟨R, hc, hu, hr⟩ := radial_extension (E := EuclideanSpace ℝ ι)
  let A : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (fun i => 2 * x i - 1)
  have ha : Continuous A := by
    apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
    fun_prop
  let F : (ι → ℝ) → (ι → ℝ) := fun x => (R (A x)).ofLp
  have hf : Continuous F :=
    (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).comp (hc.comp ha)
  have face (x : ι → ℝ) (i : ι) (hi : x i = 0 ∨ x i = 1) :
      0 < ‖A x‖⁻¹ ∧ F x i = ‖A x‖⁻¹ * (2 * x i - 1) := by
    have lo : 1 ≤ ‖A x‖ := by
      apply le_trans _ (PiLp.norm_apply_le (A x) i)
      change 1 ≤ ‖2 * x i - 1‖
      rcases hi with hi | hi <;> norm_num [hi]
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    unfold F
    rw [hr _ lo, PiLp.smul_apply]
    rfl
  have neg (x : ι → ℝ) (_ : x ∈ Set.Icc (0 : ι → ℝ) 1) (i : ι) (h : x i = 0) :
      F x i < 0 := by
    obtain ⟨hp,he⟩ := face x i (.inl h)
    rw [he, h]
    linarith
  have pos (x : ι → ℝ) (_ : x ∈ Set.Icc (0 : ι → ℝ) 1) (i : ι) (h : x i = 1) :
      0 < F x i := by
    obtain ⟨hp,he⟩ := face x i (.inr h)
    rw [he, h]
    linarith
  obtain ⟨x, _, hx⟩ := Cube.miranda F hf neg pos
  have zer : R (A x) = 0 := by
    ext i
    exact congrFun hx i
  have hn := hu (A x)
  simp [zer] at hn

end SphereByCube

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R2.H1 := by
  exact SphereByCube.sphere_not_contractible (Fin 5)
