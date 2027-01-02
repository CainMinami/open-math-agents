import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R3.H1

/-!
Two-step Merkle-Damgard compression-ratio reduction (CRYPTO 1989) for weak uniform randomized
keyed collision-resistant hash functions (`ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R3.H1`):
a weak uniform keyed CRHF `g` with 5:2 total input-to-output ratio (`(g w).length = 2 * w.length / 5`,
compressing a message of length `M = (n + 1) / 2` with key length `m = n / 3` to digest length
`2 * (m + M) / 5 = m`, a 3:2 message compression) yields a weak uniform keyed CRHF `h` with 3:1
ratio (`(h z).length = z.length / 3`, a 2:1 message compression) via two sequential calls to `g`
with zero loops:
  `u := g (s ++ x.take M)`,
  `w2 := if z.length % 2 = 1 then u ++ x.drop M ++ [false] else u ++ x.drop M`,
  `h z := g (s ++ w2)`.
For every `n : ℕ`, `M ≤ n - m`, `2 * (m + M) / 5 = m`, and `w2.length = M`.
Any collision `(x1, x2)` for `h` under key `s` deterministically extracts a length-`M` collision
for `g` under the same `(n, s, r)` with zero probability loss (`Finset.card_le_card`), preserving
both the coin polynomial `coins` and the inverse-polynomial security exponent `d`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3_H1_R1

open Turing

/-- Existence of a weak uniform keyed collision-resistant hash function `g` with 5:2 total
input-to-output ratio (`(g w).length = 2 * w.length / 5`, compressing a message of length
`(n + 1) / 2` with key length `n / 3` to digest length `n / 3`) against uniform probabilistic
polynomial-time collision finders. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (g : List Bool → List Bool) (d : ℕ),
    Nonempty (TM2ComputableInPolyTime id id g) ∧
    (∀ w : List Bool, (g w).length = 2 * w.length / 5) ∧
    ∀ (coll : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id coll) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (((Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin (coins.eval n) → Bool) =>
          let out := coll (n, List.ofFn u.1, List.ofFn u.2)
          let y1 := out.take ((n + 1) / 2)
          let y2 := (out.drop ((n + 1) / 2)).take ((n + 1) / 2)
          y1.length = (n + 1) / 2 ∧ y2.length = (n + 1) / 2 ∧
          y1 ≠ y2 ∧ g (List.ofFn u.1 ++ y1) = g (List.ofFn u.1 ++ y2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3 + coins.eval n)) ≤ 1 - 1 / (n : ℚ) ^ d

/-- Polynomial-time closure of the two-step Merkle-Damgard hash `mdHash g` built from `g`. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun z : List Bool =>
        let m := z.length / 3
        let M := (z.length + 1) / 2
        let s := z.take m
        let x := z.drop m
        let u := g (s ++ x.take M)
        let y2 := x.drop M
        let w2 := if z.length % 2 = 1 then u ++ y2 ++ [false] else u ++ y2
        g (s ++ w2)))

/-- Polynomial-time closure of the deterministic two-step Merkle-Damgard collision extractor built
from `g` and a collision finder `coll` for `mdHash g`. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (g : List Bool → List Bool) (coll : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime enc id coll) →
    Nonempty (TM2ComputableInPolyTime enc id
      (fun p : ℕ × List Bool × List Bool =>
        let n := p.1
        let s := p.2.1
        let out := coll p
        let x1 := out.take (n - n / 3)
        let x2 := (out.drop (n - n / 3)).take (n - n / 3)
        let M := (n + 1) / 2
        let y1a := x1.take M
        let y2a := x1.drop M
        let ua := g (s ++ y1a)
        let w2a := if n % 2 = 1 then ua ++ y2a ++ [false] else ua ++ y2a
        let y1b := x2.take M
        let y2b := x2.drop M
        let ub := g (s ++ y1b)
        let w2b := if n % 2 = 1 then ub ++ y2b ++ [false] else ub ++ y2b
        if decide (y1a ≠ y1b) && decide (ua = ub) then y1a ++ y1b else w2a ++ w2b))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3.H1 := by
  rintro ⟨g, d, hg_poly, hg_len, hg_cr⟩ hpoly_h hpoly_ext
  let h : List Bool → List Bool := fun z =>
    let m := z.length / 3
    let M := (z.length + 1) / 2
    let s := z.take m
    let x := z.drop m
    let u := g (s ++ x.take M)
    let y2 := x.drop M
    let w2 := if z.length % 2 = 1 then u ++ y2 ++ [false] else u ++ y2
    g (s ++ w2)
  have hh_len : ∀ z : List Bool, (h z).length = z.length / 3 := by
    intro z
    dsimp only [h]
    set n := z.length
    set m := n / 3
    set M := (n + 1) / 2
    have hM_le : M ≤ n - m := by omega
    have hdiv5 : 2 * (m + M) / 5 = m := by omega
    have hs_len : (z.take m).length = m := by simp [n, m]; omega
    have hx_len : (z.drop m).length = n - m := by simp [n, m]
    have hy1_len : ((z.drop m).take M).length = M := by
      rw [List.length_take, hx_len]
      exact Nat.min_eq_left hM_le
    have hy2_len : ((z.drop m).drop M).length = n - m - M := by
      rw [List.length_drop, hx_len]
    have hu_len : (g (z.take m ++ (z.drop m).take M)).length = m := by
      rw [hg_len, List.length_append, hs_len, hy1_len, hdiv5]
    have hw2_len :
        (if n % 2 = 1
          then g (z.take m ++ (z.drop m).take M) ++ (z.drop m).drop M ++ [false]
          else g (z.take m ++ (z.drop m).take M) ++ (z.drop m).drop M).length = M := by
      split_ifs with hodd
      · simp [List.length_append, hu_len]; omega
      · simp [List.length_append, hu_len]; omega
    rw [hg_len, List.length_append, hs_len, hw2_len, hdiv5]
  refine ⟨h, d, hpoly_h g hg_poly, hh_len, fun coll coins hcoll => ?_⟩
  let ext : ℕ × List Bool × List Bool → List Bool := fun p =>
    let n := p.1
    let s := p.2.1
    let out := coll p
    let x1 := out.take (n - n / 3)
    let x2 := (out.drop (n - n / 3)).take (n - n / 3)
    let M := (n + 1) / 2
    let y1a := x1.take M
    let y2a := x1.drop M
    let ua := g (s ++ y1a)
    let w2a := if n % 2 = 1 then ua ++ y2a ++ [false] else ua ++ y2a
    let y1b := x2.take M
    let y2b := x2.drop M
    let ub := g (s ++ y1b)
    let w2b := if n % 2 = 1 then ub ++ y2b ++ [false] else ub ++ y2b
    if decide (y1a ≠ y1b) && decide (ua = ub) then y1a ++ y1b else w2a ++ w2b
  have hext : Nonempty (TM2ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
      id ext) := hpoly_ext g coll hg_poly hcoll
  obtain ⟨N, hN⟩ := hg_cr ext coins hext
  refine ⟨N, fun n hn => ?_⟩
  have hsub :
      (Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin (coins.eval n) → Bool) =>
        let out := coll (n, List.ofFn u.1, List.ofFn u.2)
        let x1 := out.take (n - n / 3)
        let x2 := (out.drop (n - n / 3)).take (n - n / 3)
        x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
        x1 ≠ x2 ∧ h (List.ofFn u.1 ++ x1) = h (List.ofFn u.1 ++ x2)) ⊆
      (Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin (coins.eval n) → Bool) =>
        let out := ext (n, List.ofFn u.1, List.ofFn u.2)
        let y1 := out.take ((n + 1) / 2)
        let y2 := (out.drop ((n + 1) / 2)).take ((n + 1) / 2)
        y1.length = (n + 1) / 2 ∧ y2.length = (n + 1) / 2 ∧
        y1 ≠ y2 ∧ g (List.ofFn u.1 ++ y1) = g (List.ofFn u.1 ++ y2)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨hx1_len, hx2_len, hx_ne, hh_eq⟩ := hu
    let s := List.ofFn u.1
    let m := n / 3
    let M := (n + 1) / 2
    let out := coll (n, s, List.ofFn u.2)
    let x1 := out.take (n - m)
    let x2 := (out.drop (n - m)).take (n - m)
    let y1a := x1.take M
    let y2a := x1.drop M
    let ua := g (s ++ y1a)
    let w2a := if n % 2 = 1 then ua ++ y2a ++ [false] else ua ++ y2a
    let y1b := x2.take M
    let y2b := x2.drop M
    let ub := g (s ++ y1b)
    let w2b := if n % 2 = 1 then ub ++ y2b ++ [false] else ub ++ y2b
    have hM_le : M ≤ n - m := by omega
    have hdiv5 : 2 * (m + M) / 5 = m := by omega
    have hs_len : s.length = m := List.length_ofFn
    have hx1_len' : x1.length = n - m := hx1_len
    have hx2_len' : x2.length = n - m := hx2_len
    have hsx1_len : (s ++ x1).length = n := by
      rw [List.length_append, hs_len, hx1_len']; omega
    have hsx2_len : (s ++ x2).length = n := by
      rw [List.length_append, hs_len, hx2_len']; omega
    have hh1 : h (s ++ x1) = g (s ++ w2a) := by
      dsimp only [h]
      rw [hsx1_len]
      have ht : (s ++ x1).take m = s := List.take_left' hs_len
      have hd : (s ++ x1).drop m = x1 := List.drop_left' hs_len
      rw [ht, hd]
    have hh2 : h (s ++ x2) = g (s ++ w2b) := by
      dsimp only [h]
      rw [hsx2_len]
      have ht : (s ++ x2).take m = s := List.take_left' hs_len
      have hd : (s ++ x2).drop m = x2 := List.drop_left' hs_len
      rw [ht, hd]
    have hy1a_len : y1a.length = M := by
      rw [List.length_take, hx1_len']; exact Nat.min_eq_left hM_le
    have hy1b_len : y1b.length = M := by
      rw [List.length_take, hx2_len']; exact Nat.min_eq_left hM_le
    have hy2a_len : y2a.length = n - m - M := by
      rw [List.length_drop, hx1_len']
    have hy2b_len : y2b.length = n - m - M := by
      rw [List.length_drop, hx2_len']
    have hua_len : ua.length = m := by
      rw [hg_len, List.length_append, hs_len, hy1a_len, hdiv5]
    have hub_len : ub.length = m := by
      rw [hg_len, List.length_append, hs_len, hy1b_len, hdiv5]
    have hw2a_len : w2a.length = M := by
      dsimp only [w2a]
      split_ifs with hodd
      · simp [List.length_append, hua_len, hy2a_len]; omega
      · simp [List.length_append, hua_len, hy2a_len]; omega
    have hw2b_len : w2b.length = M := by
      dsimp only [w2b]
      split_ifs with hodd
      · simp [List.length_append, hub_len, hy2b_len]; omega
      · simp [List.length_append, hub_len, hy2b_len]; omega
    change let out' := if decide (y1a ≠ y1b) && decide (ua = ub) then y1a ++ y1b else w2a ++ w2b
      let c1 := out'.take M
      let c2 := (out'.drop M).take M
      c1.length = M ∧ c2.length = M ∧ c1 ≠ c2 ∧ g (s ++ c1) = g (s ++ c2)
    by_cases hcond : y1a ≠ y1b ∧ ua = ub
    · have hcond_b : (decide (y1a ≠ y1b) && decide (ua = ub)) = true := by
        simp [hcond.1, hcond.2]
      dsimp only
      rw [hcond_b, if_pos rfl, List.take_left' hy1a_len, List.drop_left' hy1a_len,
        List.take_of_length_le hy1b_len.le]
      exact ⟨hy1a_len, hy1b_len, hcond.1, hcond.2⟩
    · have hcond_b : (decide (y1a ≠ y1b) && decide (ua = ub)) = false := by
        cases h1 : decide (y1a ≠ y1b) <;> cases h2 : decide (ua = ub) <;> simp_all
      dsimp only
      rw [hcond_b, if_neg Bool.false_ne_true, List.take_left' hw2a_len, List.drop_left' hw2a_len,
        List.take_of_length_le hw2b_len.le]
      refine ⟨hw2a_len, hw2b_len, ?_, ?_⟩
      · intro hw_eq
        have happ : ua ++ y2a = ub ++ y2b := by
          dsimp only [w2a, w2b] at hw_eq
          split_ifs at hw_eq with hodd
          · exact List.append_cancel_right hw_eq
          · exact hw_eq
        obtain ⟨hua_eq, hy2_eq⟩ := List.append_inj happ (hua_len.trans hub_len.symm)
        have hy1_eq : y1a = y1b := by
          by_contra hy1_ne
          exact hcond ⟨hy1_ne, hua_eq⟩
        apply hx_ne
        calc x1 = y1a ++ y2a := (List.take_append_drop M x1).symm
          _ = y1b ++ y2b := by rw [hy1_eq, hy2_eq]
          _ = x2 := List.take_append_drop M x2
      · rw [← hh1, ← hh2, hh_eq]
  have hcard :
      ((Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin (coins.eval n) → Bool) =>
        let out := coll (n, List.ofFn u.1, List.ofFn u.2)
        let x1 := out.take (n - n / 3)
        let x2 := (out.drop (n - n / 3)).take (n - n / 3)
        x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
        x1 ≠ x2 ∧ h (List.ofFn u.1 ++ x1) = h (List.ofFn u.1 ++ x2)).card : ℚ) ≤
      ((Finset.univ.filter fun u : (Fin (n / 3) → Bool) × (Fin (coins.eval n) → Bool) =>
        let out := ext (n, List.ofFn u.1, List.ofFn u.2)
        let y1 := out.take ((n + 1) / 2)
        let y2 := (out.drop ((n + 1) / 2)).take ((n + 1) / 2)
        y1.length = (n + 1) / 2 ∧ y2.length = (n + 1) / 2 ∧
        y1 ≠ y2 ∧ g (List.ofFn u.1 ++ y1) = g (List.ofFn u.1 ++ y2)).card : ℚ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact le_trans (div_le_div_of_nonneg_right hcard (by positivity)) (hN n hn)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R3_H1_R1
