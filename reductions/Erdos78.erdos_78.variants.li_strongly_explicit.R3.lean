import FormalConjectures.ErdosProblems.«78»
import Mathlib

-- Reduction Erdos78.erdos_78.variants.li_strongly_explicit.R3 of Erdős Problem 78 — li strongly explicit
-- Credit: @Rahpaka
-- Source: https://arxiv.org/html/2303.06802v2
-- Credit: Xin Li, Theorem 7.6 and Corollaries 1.9 and 7.7.

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R3

-- We isolate the one-bit extractor on independent distributions from the
-- machine-level change of input encoding. Neither remaining claim mentions graphs.

open Erdos78 SimpleGraph Finset Filter Real ComplexityTheory

/-- Each bit has probability at least 1/4 under independent distributions
whose atom masses are bounded by the reciprocal of w^C. -/
def H1 : Prop :=
  ∃ C : ℕ, ∃ F : List Bool × List Bool → Bool, IsPolyTime F ∧
    ∀ᶠ w : ℕ in atTop, ∀ X Y : BitVec w → ℝ,
      (∀ x, 0 ≤ X x ∧ X x * (w : ℝ)^C ≤ 1) → (∑ x, X x) = 1 →
      (∀ y, 0 ≤ Y y ∧ Y y * (w : ℝ)^C ≤ 1) → (∑ y, Y y) = 1 →
      ∀ b : Bool, (1/4 : ℝ) ≤ ∑ x, ∑ y,
        if F (List.ofFn (fun i : Fin w => x.getLsbD i.val),
              List.ofFn (fun i : Fin w => y.getLsbD i.val)) = b then X x * Y y else 0

/-- Pad each vertex to the bit width of the binary size argument,
allow only increasing pairs, and evaluate an algorithm on two bit lists. -/
def H2 : Prop :=
  ∀ F : List Bool × List Bool → Bool, IsPolyTime F →
    IsPolyTime (fun p : ℕ × ℕ × ℕ =>
      let w := Nat.log 2 p.1 + 1
      let word (x : ℕ) := List.ofFn (fun i : Fin w => (BitVec.ofNat w x).getLsbD i.val)
      if p.2.1 < p.2.2 then F (word p.2.1, word p.2.2) else false)

/-- The flat distribution on a finite support has the required atom bound. -/
theorem flat {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (r : ℕ) (hr : 0 < r) (hS : S.card = r) :
    ∃ X : α → ℝ, (∀ x, 0 ≤ X x ∧ X x * (r : ℝ) ≤ 1) ∧
      (∑ x, X x) = 1 ∧ ∀ x, x ∉ S → X x = 0 := by
  have pos : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨fun x => if x ∈ S then (r : ℝ)⁻¹ else 0, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ S
    · simp [hx, pos.le, pos.ne']
    · simp [hx]
  · rw [Finset.sum_ite_mem_eq]
    simp [hS, pos.ne']
  · intro x hx
    simp [hx]

/-- Positive mass on independent flat sources yields a pair in the support. -/
theorem hit {α : Type} [Fintype α] (A B : Finset α) (f : α → α → Bool) (b : Bool)
    (X Y : α → ℝ) (hx : ∀ x, x ∉ A → X x = 0) (hy : ∀ y, y ∉ B → Y y = 0)
    (mass : (1/4 : ℝ) ≤ ∑ x, ∑ y, if f x y = b then X x * Y y else 0) :
    ∃ x ∈ A, ∃ y ∈ B, f x y = b := by
  by_contra! no
  have zero (x y : α) : (if f x y = b then X x * Y y else 0) = 0 := by
    by_cases ha : x ∈ A
    · by_cases hb : y ∈ B
      · simp [no x ha y hb]
      · simp [hy y hb]
    · simp [hx x ha]
  simp only [zero, sum_const_zero] at mass
  norm_num at mass

/-- No two vertex indices collide after padding to the width of n. -/
theorem padded {n w : ℕ} (h : n < 2^w) :
    Function.Injective (fun i : Fin n => BitVec.ofNat w i.val) := by
  intro i j he
  have eq := congrArg BitVec.toNat he
  change (BitVec.ofNat w i.val).toNat = (BitVec.ofNat w j.val).toNat at eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (i.isLt.trans h), Nat.mod_eq_of_lt (j.isLt.trans h)] at eq
  exact Fin.ext eq

theorem threshold (C n : ℕ) (hn : 0 < n) (hl : 4 ≤ log (n : ℝ)) :
    (Nat.log 2 n + 1)^C + (Nat.log 2 n + 1)^C ≤
      ⌈(log (n : ℝ)) ^ ((2*C+1 : ℕ) : ℝ)⌉₊ := by
  have bin : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hb := Real.log_le_log (by positivity) bin
  rw [Real.log_pow] at hb
  have L : ((Nat.log 2 n : ℝ) + 1) ≤ (log (n : ℝ))^2 := by
    have hn' : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith [Real.log_two_gt_d9]
  have pow := pow_le_pow_left₀ (by positivity) L C
  have scale := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ log (n : ℝ) by linarith)
    (show 0 ≤ ((log (n : ℝ))^2)^C by positivity)
  rw [Real.rpow_natCast, pow_succ, pow_mul]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  exact le_trans (by linarith) (Nat.le_ceil _)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/23230
-- Credit: @steveDOTdigital for ordered_halves and the final clique argument.
private theorem ordered_halves {n r : ℕ} (S : Finset (Fin n)) (hs : S.card = r + r) :
    ∃ A B : Finset (Fin n), A.card = r ∧ B.card = r ∧ A ⊆ S ∧ B ⊆ S ∧
      ∀ x ∈ A, ∀ y ∈ B, x < y := by
  let f := S.orderEmbOfFin hs
  let a : Fin r ↪ Fin n := (Fin.castLEEmb (Nat.le_add_right r r)).trans f.toEmbedding
  let b : Fin r ↪ Fin n := (Fin.natAddEmb r).trans f.toEmbedding
  refine ⟨univ.map a, univ.map b, by simp, by simp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem hs _
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact S.orderEmbOfFin_mem hs _
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    apply f.strictMono
    change i.val < r + j.val
    omega

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78.variants.li_strongly_explicit := by
  rintro ⟨C,F,hF,hbias⟩ adapt
  let query (p : ℕ × ℕ × ℕ) : Bool :=
    let w := Nat.log 2 p.1 + 1
    let word (x : ℕ) := List.ofFn (fun i : Fin w => (BitVec.ofNat w x).getLsbD i.val)
    if p.2.1 < p.2.2 then F (word p.2.1, word p.2.2) else false
  refine ⟨((2*C+1 : ℕ) : ℝ), by positivity, query, adapt F hF, ?_⟩
  have tend : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.1 hbias
  filter_upwards [tend.eventually_ge_atTop 4, eventually_ge_atTop (2^k)] with n hl hn
  let w := Nat.log 2 n + 1
  have hw : k ≤ w := le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hn) (Nat.le_succ _)
  let e : Fin n ↪ BitVec w :=
    ⟨fun i => BitVec.ofNat w i.val, padded (Nat.lt_pow_succ_log_self (by decide) n)⟩
  let bits (x : BitVec w) := List.ofFn (fun i : Fin w => x.getLsbD i.val)
  let r := w^C
  have hr : 0 < r := pow_pos (Nat.succ_pos _) _
  have rect (A B : Finset (Fin n)) (ha : A.card = r) (hb : B.card = r) (b : Bool) :
      ∃ x ∈ A, ∃ y ∈ B, F (bits (e x), bits (e y)) = b := by
    obtain ⟨X, hx, sx, zx⟩ := flat (A.map e) r hr ((card_map _).trans ha)
    obtain ⟨Y, hy, sy, zy⟩ := flat (B.map e) r hr ((card_map _).trans hb)
    have h := hk w hw X Y (by simpa [r] using hx) sx (by simpa [r] using hy) sy b
    obtain ⟨u, hu, v, hv, eq⟩ :=
      hit _ _ (fun x y => F (bits x, bits y)) b X Y zx zy h
    obtain ⟨x,hx',rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy',rfl⟩ := mem_map.mp hv
    exact ⟨x,hx',y,hy',eq⟩
  let G := stronglyExplicitGraph query n
  have adj (x y : Fin n) (hxy : x < y) :
      G.Adj x y ↔ F (bits (e x), bits (e y)) = true := by
    simp [G, stronglyExplicitGraph, query, fromRel_adj, hxy, not_lt_of_ge hxy.le,
      hxy.ne, bits, e, w]
  have hf₁ : G.CliqueFree (r + r) := by
    intro S hs
    obtain ⟨A, B, hAc, hBc, hA, hB, ho⟩ := ordered_halves S hs.card_eq
    obtain ⟨x, hx, y, hy, hfalse⟩ := rect A B hAc hBc false
    have hxy := ho x hx y hy
    have htrue := (adj x y hxy).mp (hs.isClique (hA hx) (hB hy) hxy.ne)
    exact Bool.noConfusion (htrue.symm.trans hfalse)
  have hf₂ : Gᶜ.CliqueFree (r + r) := by
    intro S hs
    obtain ⟨A, B, hAc, hBc, hA, hB, ho⟩ := ordered_halves S hs.card_eq
    obtain ⟨x, hx, y, hy, htrue⟩ := rect A B hAc hBc true
    have hxy := ho x hx y hy
    have hnot := ((compl_adj G x y).mp (hs.isClique (hA hx) (hB hy) hxy.ne)).2
    exact hnot ((adj x y hxy).mpr htrue)
  have hbound := threshold C n (lt_of_lt_of_le (by positivity) hn) hl
  exact ⟨hf₁.mono hbound, hf₂.mono hbound⟩

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R3
