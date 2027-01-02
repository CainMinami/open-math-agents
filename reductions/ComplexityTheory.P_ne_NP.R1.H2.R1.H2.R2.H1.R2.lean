import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1
-- Credit: @Zauberio

/-!
# Cryptographic 2-Bit-Stretch PRG → Overlapping-Support Sampler Indistinguishability (`R1.H2.R1.H2.R2.H1.R2`)

Reduces the overlapping-support sampler indistinguishability hypothesis
(`OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2.H1`) to the existence of a polynomial-time
2-bit-stretch pseudorandom generator `G : {0,1}^n → {0,1}^{n+2}` fooling every polynomial-time
distinguisher `D` with one-sided advantage `< 1/2` at infinitely many input lengths.

Setting `A(x) = G(x.take (x.length - 2))` (for `x.length ≥ 2`) and `B(x) = x`:
* `B` is bijective on `{0,1}^n`, so every fiber of `B` has size `1` and `∑_{y ∈ V} f_B(y)^2 = 2^n`.
* `A` depends only on the first `n - 2` bits, so `|U| ≤ 2^(n - 2)` and
  `4 * |U ∩ V| * ∑_{y ∈ V} f_B(y)^2 ≤ 4 * 2^(n - 2) * 2^n = (2^n)^2` for all `n ≥ 2`.
* Sampling `s ← {0,1}^{k+2}` feeds a uniformly random `k`-bit seed to `G` (4-to-1) under `A`
  and a uniformly random `(k+2)`-bit string under `B`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2

open ComplexityTheory Finset

private lemma take_ofFn_eq {n k : ℕ} (hk : k ≤ n) (s : Fin n → Bool) :
    (List.ofFn s).take k = List.ofFn (fun i : Fin k => s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    simp [List.getElem_take, List.getElem_ofFn]

private def splitLast2 (k : ℕ) : (Fin (k + 2) → Bool) ≃ (Fin k → Bool) × (Bool × Bool) where
  toFun s := (fun i => s ⟨i.val, by omega⟩, (s ⟨k, by omega⟩, s ⟨k + 1, by omega⟩))
  invFun p i :=
    if h : i.val < k then p.1 ⟨i.val, h⟩
    else if i.val = k then p.2.1
    else p.2.2
  left_inv s := by
    funext i
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1; exact Fin.ext h2.symm
    · have hi : i.val = k + 1 := by omega
      congr 1; exact Fin.ext hi.symm
  right_inv p := by
    rcases p with ⟨r, b1, b2⟩
    ext i
    · simp [i.isLt]
    · simp
    · simp

private lemma card_filter_take2 (k : ℕ) (P : List Bool → Bool) :
    (univ.filter fun s : Fin (k + 2) → Bool => P ((List.ofFn s).take k) = true).card =
      4 * (univ.filter fun r : Fin k → Bool => P (List.ofFn r) = true).card := by
  let S1 := univ.filter fun s : Fin (k + 2) → Bool => P ((List.ofFn s).take k) = true
  let S2 := (univ.filter fun r : Fin k → Bool => P (List.ofFn r) = true) ×ˢ
    (univ : Finset (Bool × Bool))
  have hcard : S1.card = S2.card := by
    refine Finset.card_bij (fun s _ => splitLast2 k s) ?_ ?_ ?_
    · intro s hs
      have hp : P ((List.ofFn s).take k) = true := (mem_filter.mp hs).2
      rw [take_ofFn_eq (by omega : k ≤ k + 2) s] at hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, mem_univ _⟩
    · intro s₁ _ s₂ _ heq
      exact (splitLast2 k).injective heq
    · intro q hq
      refine ⟨(splitLast2 k).symm q, ?_, (splitLast2 k).apply_symm_apply q⟩
      have hp : P (List.ofFn q.1) = true := (mem_filter.mp (mem_product.mp hq).1).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [take_ofFn_eq (by omega : k ≤ k + 2)]
      have heq : (fun i : Fin k => (splitLast2 k).symm q ⟨i.val, by omega⟩) = q.1 := by
        funext i; simp [splitLast2, i.isLt]
      rw [heq]
      exact hp
  rw [hcard, Finset.card_product]
  have h4 : (univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [h4, mul_comm]

private lemma sum_sq_inj {n : ℕ} (b : (Fin n → Bool) → List Bool) (hb : Function.Injective b) :
    ∑ y ∈ univ.image b, (univ.filter fun s : Fin n → Bool => b s = y).card ^ 2 = 2 ^ n := by
  have hterm : ∀ y ∈ univ.image b,
      (univ.filter fun s : Fin n → Bool => b s = y).card ^ 2 = 1 := by
    intro y hy
    obtain ⟨s₀, _, rfl⟩ := mem_image.mp hy
    have hfilt : (univ.filter fun s : Fin n → Bool => b s = b s₀) = {s₀} := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hb h, fun h => h ▸ rfl⟩
    rw [hfilt, card_singleton]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hb, Finset.card_univ]
  simp [Fintype.card_fun]

/-- Hard core: existence of a polynomial-time 2-bit-stretch pseudorandom generator
`G : {0,1}^n → {0,1}^{n+2}` fooling every polynomial-time distinguisher with one-sided
advantage `< 1/2` at arbitrarily large seed lengths. -/
def H1 : Prop :=
  ∃ G : List Bool → List Bool, IsPolyTime G ∧
    (∀ s : List Bool, (G s).length = s.length + 2) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ m,
      2 * 4 * (univ.filter fun s : Fin n → Bool => D (G (List.ofFn s)) = true).card <
        2 * (univ.filter fun y : Fin (n + 2) → Bool => D (List.ofFn y) = true).card + 2 ^ (n + 2)

/-- Polynomial-time closure for the identity sampler and prefix-truncated PRG wrapper. -/
def H2 : Prop :=
  IsPolyTime (fun x : List Bool => x) ∧
  ∀ G : List Bool → List Bool, IsPolyTime G →
    IsPolyTime (fun x : List Bool => if x.length < 2 then x else G (x.take (x.length - 2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨G, hG, hGlen, hGprg⟩ ⟨hId, hWrap⟩
  let A : List Bool → List Bool := fun x => if x.length < 2 then x else G (x.take (x.length - 2))
  let B : List Bool → List Bool := fun x => x
  refine ⟨A, B, hWrap G hG, hId, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x
    dsimp only [A]
    split_ifs with h
    · rfl
    · rw [hGlen, List.length_take]; omega
  · refine ⟨2, ?_⟩
    intro n hn a b U V
    have hbinj : Function.Injective b := List.ofFn_injective
    have hsum : ∑ y ∈ V, (univ.filter fun s : Fin n → Bool => b s = y).card ^ 2 = 2 ^ n :=
      sum_sq_inj b hbinj
    have hUsub : U ⊆ univ.image (fun r : Fin (n - 2) → Bool => G (List.ofFn r)) := by
      intro y hy
      obtain ⟨s, _, rfl⟩ := mem_image.mp hy
      have hAeq : a s = G (List.ofFn (fun i : Fin (n - 2) => s ⟨i.val, by omega⟩)) := by
        dsimp only [a, A]
        rw [List.length_ofFn, if_neg (by omega : ¬ n < 2)]
        rw [take_ofFn_eq (by omega : n - 2 ≤ n) s]
      rw [hAeq]
      exact mem_image_of_mem _ (mem_univ _)
    have hUcard : U.card ≤ 2 ^ (n - 2) := by
      calc U.card ≤ (univ.image (fun r : Fin (n - 2) → Bool => G (List.ofFn r))).card :=
            Finset.card_le_card hUsub
        _ ≤ (univ : Finset (Fin (n - 2) → Bool)).card := Finset.card_image_le
        _ = 2 ^ (n - 2) := by simp [Fintype.card_fun]
    have hinter : (U ∩ V).card ≤ 2 ^ (n - 2) :=
      (Finset.card_le_card Finset.inter_subset_left).trans hUcard
    rw [hsum]
    have h4pow : 4 * 2 ^ (n - 2) = 2 ^ n := by
      have : 4 = 2 ^ 2 := rfl
      rw [this, ← pow_add]
      congr 1; omega
    calc 4 * (U ∩ V).card * 2 ^ n
        ≤ 4 * 2 ^ (n - 2) * 2 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hinter)
      _ = 2 ^ n * 2 ^ n := by rw [h4pow]
      _ = (2 ^ n) ^ 2 := (pow_two _).symm
  · intro D hD m
    obtain ⟨k, hk, hgap⟩ := hGprg D hD m
    refine ⟨k + 2, by omega, ?_⟩
    have hAcard : (univ.filter fun s : Fin (k + 2) → Bool => D (A (List.ofFn s)) = true).card =
        4 * (univ.filter fun r : Fin k → Bool => D (G (List.ofFn r)) = true).card := by
      have heq : (univ.filter fun s : Fin (k + 2) → Bool => D (A (List.ofFn s)) = true) =
          (univ.filter fun s : Fin (k + 2) → Bool => D (G ((List.ofFn s).take k)) = true) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, A, List.length_ofFn,
          show ¬ k + 2 < 2 by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
      rw [heq]
      exact card_filter_take2 k (fun xs => D (G xs))
    rw [hAcard]
    simpa only [B, mul_assoc] using hgap

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2
