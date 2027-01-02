import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1

/-!
# Two-Step Merkle-Damgard Compression Reduction for Keyed CRHF (5:2 to 3:1)

Reduces existence of a keyed length-compressing collision-resistant hash function `h`
mapping `n`-bit inputs (key length `n / 3`, message length `n - n / 3`) to `(n / 3)`-bit
digests against non-uniform polynomial-advice adversaries (`R4.H1.R1.H2.R1.H1`) to a
weaker compression function `g` with `(g w).length = 2 * w.length / 5` (3:2 message
compression on key length `n / 3` and message length `M = (n + 1) / 2`) via a two-call
Merkle-Damgard construction (Merkle 1989 / Damgard 1989):

Given key `s` of length `m = n / 3` and message `x` of length `n - m`:
1. Split `x = y1 ++ y2` with `y1 = x.take M`, `y2 = x.drop M`, where `M = (n + 1) / 2`.
2. Compute `u = g (s ++ y1)` (length `2 * (m + M) / 5 = m` for all `n : ℕ`).
3. Form `w2 = if decide (n % 2 = 1) then u ++ y2 ++ [false] else u ++ y2` (length `M` for all `n`).
4. Output `g (s ++ w2)` (length `2 * (m + M) / 5 = m = n / 3` for all `n`).

Any collision `(x1, x2)` for `h` under key `s` deterministically yields a collision of length `M`
for `g` under the same key `s` (either `(y1a, y1b)` in step 1 or `(w2a, w2b)` in step 2) with
zero probability loss.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1_R1

open Turing

private lemma md_step_len (n : ℕ) (u y2 : List Bool)
    (hu : u.length = n / 3) (hy2 : y2.length = n - n / 3 - (n + 1) / 2) :
    (if decide (n % 2 = 1) then u ++ y2 ++ [false] else u ++ y2).length = (n + 1) / 2 := by
  by_cases hodd : n % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte, List.length_append, List.length_singleton, hu, hy2]
    omega
  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_append, hu, hy2]
    omega

private lemma md_step_inj {ua ub y2a y2b : List Bool} {n : ℕ}
    (hlen : ua.length = ub.length)
    (heq : (if decide (n % 2 = 1) then ua ++ y2a ++ [false] else ua ++ y2a) =
           (if decide (n % 2 = 1) then ub ++ y2b ++ [false] else ub ++ y2b)) :
    ua = ub ∧ y2a = y2b := by
  by_cases hodd : n % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte, List.append_cancel_right_eq] at heq
    exact List.append_inj heq hlen
  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
    exact List.append_inj heq hlen

private lemma md_eval_key_msg (g : List Bool → List Bool) {n : ℕ} {s x : List Bool}
    (hs : s.length = n / 3) (hx : x.length = n - n / 3) :
    (let z := s ++ x
     let m := z.length / 3
     let M := (z.length + 1) / 2
     let s' := z.take m
     let x' := z.drop m
     let y1 := x'.take M
     let y2 := x'.drop M
     let u := g (s' ++ y1)
     let w2 := if decide (z.length % 2 = 1) then u ++ y2 ++ [false] else u ++ y2
     g (s' ++ w2)) =
    (let M := (n + 1) / 2
     let y1 := x.take M
     let y2 := x.drop M
     let u := g (s ++ y1)
     let w2 := if decide (n % 2 = 1) then u ++ y2 ++ [false] else u ++ y2
     g (s ++ w2)) := by
  have hz : (s ++ x).length = n := by
    simp only [List.length_append, hs, hx]
    omega
  have htake : (s ++ x).take (n / 3) = s := List.take_left' hs
  have hdrop : (s ++ x).drop (n / 3) = x := List.drop_left' hs
  dsimp only
  rw [hz, htake, hdrop]

/-- Existence of a keyed 5:2 (3:2-message) length-compressing collision-resistant hash
function `g` (`(g w).length = 2 * w.length / 5`, key length `n / 3`, message length `(n + 1) / 2`)
secure against polynomial-time collision finders with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) ∧
    (∀ w : List Bool, (g w).length = 2 * w.length / 5) ∧
    ∀ (coll : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id coll) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        (((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let y1 := out.take ((n + 1) / 2)
          let y2 := (out.drop ((n + 1) / 2)).take ((n + 1) / 2)
          y1.length = (n + 1) / 2 ∧ y2.length = (n + 1) / 2 ∧
          y1 ≠ y2 ∧ g (List.ofFn s ++ y1) = g (List.ofFn s ++ y2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3)) < 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the two-step Merkle-Damgard hash function built from `g`. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun z : List Bool =>
        let m := z.length / 3
        let M := (z.length + 1) / 2
        let s := z.take m
        let x := z.drop m
        let y1 := x.take M
        let y2 := x.drop M
        let u := g (s ++ y1)
        let w2 := if decide (z.length % 2 = 1) then u ++ y2 ++ [false] else u ++ y2
        g (s ++ w2)))

/-- Polynomial-time closure of the deterministic Merkle-Damgard collision extractor built from
`g` and a collision finder `coll` for the two-step hash. -/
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
        let out := coll (n, s, p.2.2)
        let L := n - n / 3
        let M := (n + 1) / 2
        let x1 := out.take L
        let x2 := (out.drop L).take L
        let y1a := x1.take M
        let y2a := x1.drop M
        let ua := g (s ++ y1a)
        let w2a := if decide (n % 2 = 1) then ua ++ y2a ++ [false] else ua ++ y2a
        let y1b := x2.take M
        let y2b := x2.drop M
        let ub := g (s ++ y1b)
        let w2b := if decide (n % 2 = 1) then ub ++ y2b ++ [false] else ub ++ y2b
        if decide (y1a = y1b) then w2a ++ w2b
        else if decide (ua = ub) then y1a ++ y1b else w2a ++ w2b))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H1 := by
  rintro ⟨g, hg, hglen, hcr⟩ hpoly_h hpoly_ext
  let h : List Bool → List Bool := fun z =>
    let m := z.length / 3
    let M := (z.length + 1) / 2
    let s := z.take m
    let x := z.drop m
    let y1 := x.take M
    let y2 := x.drop M
    let u := g (s ++ y1)
    let w2 := if decide (z.length % 2 = 1) then u ++ y2 ++ [false] else u ++ y2
    g (s ++ w2)
  refine ⟨h, hpoly_h g hg, ?_, ?_⟩
  · intro z
    dsimp only [h]
    have hs : (z.take (z.length / 3)).length = z.length / 3 := by
      simp only [List.length_take]
      omega
    have hy1 : ((z.drop (z.length / 3)).take ((z.length + 1) / 2)).length = (z.length + 1) / 2 := by
      simp only [List.length_take, List.length_drop]
      omega
    have hy2 : ((z.drop (z.length / 3)).drop ((z.length + 1) / 2)).length =
        z.length - z.length / 3 - (z.length + 1) / 2 := by
      simp only [List.length_drop]
    have hu : (g (z.take (z.length / 3) ++ (z.drop (z.length / 3)).take ((z.length + 1) / 2))).length =
        z.length / 3 := by
      rw [hglen, List.length_append, hs, hy1]
      omega
    have hw2 : (if decide (z.length % 2 = 1) then
        g (z.take (z.length / 3) ++ (z.drop (z.length / 3)).take ((z.length + 1) / 2)) ++
          (z.drop (z.length / 3)).drop ((z.length + 1) / 2) ++ [false]
      else
        g (z.take (z.length / 3) ++ (z.drop (z.length / 3)).take ((z.length + 1) / 2)) ++
          (z.drop (z.length / 3)).drop ((z.length + 1) / 2)).length = (z.length + 1) / 2 :=
      md_step_len z.length _ _ hu hy2
    rw [hglen, List.length_append, hs, hw2]
    omega
  · intro coll advice hcoll k
    let ext : ℕ × List Bool × List Bool → List Bool := fun p =>
      let n := p.1
      let s := p.2.1
      let out := coll (n, s, p.2.2)
      let L := n - n / 3
      let M := (n + 1) / 2
      let x1 := out.take L
      let x2 := (out.drop L).take L
      let y1a := x1.take M
      let y2a := x1.drop M
      let ua := g (s ++ y1a)
      let w2a := if decide (n % 2 = 1) then ua ++ y2a ++ [false] else ua ++ y2a
      let y1b := x2.take M
      let y2b := x2.drop M
      let ub := g (s ++ y1b)
      let w2b := if decide (n % 2 = 1) then ub ++ y2b ++ [false] else ub ++ y2b
      if decide (y1a = y1b) then w2a ++ w2b
      else if decide (ua = ub) then y1a ++ y1b else w2a ++ w2b
    have hext : Nonempty (TM2ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
        id ext) := hpoly_ext g coll hg hcoll
    obtain ⟨N, hN, hcr_lt⟩ := hcr ext advice hext k
    refine ⟨N, hN, fun n hn r => ?_⟩
    have hlt := hcr_lt n hn r
    have hsub :
        (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)) ⊆
        (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := ext (n, List.ofFn s, List.ofFn r)
          let y1 := out.take ((n + 1) / 2)
          let y2 := (out.drop ((n + 1) / 2)).take ((n + 1) / 2)
          y1.length = (n + 1) / 2 ∧ y2.length = (n + 1) / 2 ∧
          y1 ≠ y2 ∧ g (List.ofFn s ++ y1) = g (List.ofFn s ++ y2)) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨hx1len, hx2len, hxne, hheq⟩ := hs
      set S : List Bool := List.ofFn s
      set out := coll (n, S, List.ofFn r)
      set L := n - n / 3
      set M := (n + 1) / 2
      set x1 := out.take L
      set x2 := (out.drop L).take L
      set y1a := x1.take M
      set y2a := x1.drop M
      set ua := g (S ++ y1a)
      set w2a := if decide (n % 2 = 1) then ua ++ y2a ++ [false] else ua ++ y2a
      set y1b := x2.take M
      set y2b := x2.drop M
      set ub := g (S ++ y1b)
      set w2b := if decide (n % 2 = 1) then ub ++ y2b ++ [false] else ub ++ y2b
      have hSlen : S.length = n / 3 := List.length_ofFn
      have hy1a_len : y1a.length = M := by
        simp only [y1a, List.length_take, hx1len, L, M]
        omega
      have hy1b_len : y1b.length = M := by
        simp only [y1b, List.length_take, hx2len, L, M]
        omega
      have hy2a_len : y2a.length = n - n / 3 - M := by
        simp only [y2a, List.length_drop, hx1len, L]
      have hy2b_len : y2b.length = n - n / 3 - M := by
        simp only [y2b, List.length_drop, hx2len, L]
      have hua_len : ua.length = n / 3 := by
        simp only [ua, hglen, List.length_append, hSlen, hy1a_len, M]
        omega
      have hub_len : ub.length = n / 3 := by
        simp only [ub, hglen, List.length_append, hSlen, hy1b_len, M]
        omega
      have hw2a_len : w2a.length = M := md_step_len n ua y2a hua_len hy2a_len
      have hw2b_len : w2b.length = M := md_step_len n ub y2b hub_len hy2b_len
      have hg_w2 : g (S ++ w2a) = g (S ++ w2b) := by
        have ha : h (S ++ x1) = g (S ++ w2a) := md_eval_key_msg g hSlen hx1len
        have hb : h (S ++ x2) = g (S ++ w2b) := md_eval_key_msg g hSlen hx2len
        rw [← ha, ← hb]
        exact hheq
      have hext_eq : ext (n, S, List.ofFn r) =
          (if decide (y1a = y1b) then w2a ++ w2b
           else if decide (ua = ub) then y1a ++ y1b else w2a ++ w2b) := rfl
      rw [hext_eq]
      by_cases h1 : y1a = y1b
      · simp only [h1, decide_true, ↓reduceIte]
        have hc1 : (w2a ++ w2b).take M = w2a := List.take_left' hw2a_len
        have hc2 : ((w2a ++ w2b).drop M).take M = w2b := by
          rw [List.drop_left' hw2a_len, List.take_of_length_le hw2b_len.le]
        rw [hc1, hc2]
        refine ⟨hw2a_len, hw2b_len, ?_, hg_w2⟩
        intro hw2eq
        have ⟨_, hy2eq⟩ := md_step_inj (hua_len.trans hub_len.symm) hw2eq
        apply hxne
        calc x1 = y1a ++ y2a := (List.take_append_drop M x1).symm
          _ = y1b ++ y2b := by rw [h1, hy2eq]
          _ = x2 := List.take_append_drop M x2
      · by_cases h2 : ua = ub
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, h2, decide_true]
          have hc1 : (y1a ++ y1b).take M = y1a := List.take_left' hy1a_len
          have hc2 : ((y1a ++ y1b).drop M).take M = y1b := by
            rw [List.drop_left' hy1a_len, List.take_of_length_le hy1b_len.le]
          rw [hc1, hc2]
          exact ⟨hy1a_len, hy1b_len, h1, h2⟩
        · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hc1 : (w2a ++ w2b).take M = w2a := List.take_left' hw2a_len
          have hc2 : ((w2a ++ w2b).drop M).take M = w2b := by
            rw [List.drop_left' hw2a_len, List.take_of_length_le hw2b_len.le]
          rw [hc1, hc2]
          refine ⟨hw2a_len, hw2b_len, ?_, hg_w2⟩
          intro hw2eq
          exact h2 (md_step_inj (hua_len.trans hub_len.symm) hw2eq).1
    have hcard :
        ((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3) ≤
        ((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := ext (n, List.ofFn s, List.ofFn r)
          let y1 := out.take ((n + 1) / 2)
          let y2 := (out.drop ((n + 1) / 2)).take ((n + 1) / 2)
          y1.length = (n + 1) / 2 ∧ y2.length = (n + 1) / 2 ∧
          y1 ≠ y2 ∧ g (List.ofFn s ++ y1) = g (List.ofFn s ++ y2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard hlt

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1_R1
