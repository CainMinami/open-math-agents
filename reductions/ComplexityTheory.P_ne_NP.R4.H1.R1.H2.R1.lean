import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2
-- Credit: @Zauberio

/-!
A keyed length-compressing collision-resistant hash function (CRHF) yields a strong
one-way function against deterministic polynomial-advice inverters (Goldreich,
Foundations of Cryptography, Vol. 1, Proposition 2.4.1 / Katz-Lindell):
given `h : List Bool → List Bool` with `(h z).length = z.length / 3`, define
`f z = [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z`.
The 2-bit length-mod-3 tag together with the key prefix ensures that any preimage `z'`
with `f z' = f z` has the exact same length `n`, the exact same key `s = z.take (n / 3)`,
and the same digest `h z' = h z`. On inputs of length `n`, at most `2^(2*(n/3))` inputs
can be fixed points of `invert (n, f ·, r)`, so any inverter with success rate `≥ 1 / n^k`
produces genuine collisions `z' ≠ z` with rate `≥ 1 / n^(k+1)` for large `n`, and by
averaging over the message part `x0` of length `n - n / 3`, a single fixed `x0` packed
into the collision-finder's polynomial advice breaks keyed collision resistance of `h`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1

open Turing

private lemma list_ofFn_pack {a b c : ℕ}
    (x0 : Fin a → Bool) (r : Fin c → Bool) :
    ∃ r' : Fin (a + b + c) → Bool,
      List.ofFn r' = List.ofFn x0 ++ List.replicate b false ++ List.ofFn r := by
  let L : List Bool := List.ofFn x0 ++ List.replicate b false ++ List.ofFn r
  have hL : L.length = a + b + c := by
    simp [L, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  refine ⟨fun i => L[i.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [List.length_ofFn, L]
    omega
  · intro i hi1 hi2
    simp [List.getElem_ofFn, L]

/-- Existence of a keyed length-compressing collision-resistant hash function `h`
(key `s` of length `n / 3`, message `x` of length `n - n / 3`, digest of length `n / 3`)
secure against polynomial-time collision finders with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ h : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id h) ∧
    (∀ z : List Bool, (h z).length = z.length / 3) ∧
    ∀ (coll : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id coll) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        (((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
          let out := coll (n, List.ofFn s, List.ofFn r)
          let x1 := out.take (n - n / 3)
          let x2 := (out.drop (n - n / 3)).take (n - n / 3)
          x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
          x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)).card : ℚ) /
          (2 : ℚ) ^ (n / 3)) < 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the length-tagged, key-preserving wrapper `f` built from `h`. -/
def H2 : Prop :=
  ∀ h : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id h) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun z : List Bool =>
        [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z))

/-- Polynomial-time closure of the collision finder constructed from `h` and an inverter
for the wrapped function `f`. -/
def H3 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (h : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id h) →
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    Nonempty (TM2ComputableInPolyTime enc id
      (fun p : ℕ × List Bool × List Bool =>
        let n := p.1
        let s := p.2.1
        let x0 := p.2.2.take (n - n / 3)
        let r := p.2.2.drop n
        let z := s ++ x0
        let y := [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++
          z.take (z.length / 3) ++ h z
        x0 ++ (invert (n, y, r)).drop (n / 3)))

/-- Counting and averaging collision bound: any fixed-advice inverter succeeding on `f`
with probability `≥ 1 / n^k` yields a fixed message `x0` of length `n - n / 3` that
produces genuine `h`-collisions on at least a `1 / n^(k + 1)` fraction of keys `s`. -/
def H4 : Prop :=
  ∀ (h : List Bool → List Bool),
    (∀ z : List Bool, (h z).length = z.length / 3) →
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (k : ℕ),
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : List Bool,
        let f := fun z : List Bool =>
          [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z
        (((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          f (invert (n, y, r)) = y).card : ℚ) / (2 : ℚ) ^ n) ≥ 1 / (n : ℚ) ^ k →
        ∃ x0 : Fin (n - n / 3) → Bool,
          (((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
            let z := List.ofFn s ++ List.ofFn x0
            let x2 := (invert (n, f z, r)).drop (n / 3)
            x2.length = n - n / 3 ∧ List.ofFn x0 ≠ x2 ∧
            h (List.ofFn s ++ List.ofFn x0) = h (List.ofFn s ++ x2)).card : ℚ) /
            (2 : ℚ) ^ (n / 3)) ≥ 1 / (n : ℚ) ^ (k + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2 := by
  rintro ⟨h, hh, hlen, hcr⟩ hpoly_f hpoly_coll hbound
  let f : List Bool → List Bool := fun z =>
    [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++ z.take (z.length / 3) ++ h z
  refine ⟨f, hpoly_f h hh, fun invert coins hi k => ?_⟩
  let coll : ℕ × List Bool × List Bool → List Bool := fun p =>
    let n := p.1
    let s := p.2.1
    let x0 := p.2.2.take (n - n / 3)
    let r := p.2.2.drop n
    let z := s ++ x0
    let y := [decide (z.length % 3 = 1), decide (z.length % 3 = 2)] ++
      z.take (z.length / 3) ++ h z
    x0 ++ (invert (n, y, r)).drop (n / 3)
  have hcoll : Nonempty (TM2ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
      id coll) := hpoly_coll h invert hh hi
  obtain ⟨N₁, hN₁, hcr_lt⟩ := hcr coll (Polynomial.X + coins) hcoll (k + 1)
  obtain ⟨N₂, hN₂, hcoll_ge⟩ := hbound h hlen invert k
  refine ⟨max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _), fun n hn r => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  by_contra hnot
  push Not at hnot
  obtain ⟨x0, hx0⟩ := hcoll_ge n hn₂ (List.ofFn r) hnot
  have hsum : n - n / 3 + n / 3 + coins.eval n = (Polynomial.X + coins).eval n := by
    simp [Polynomial.eval_add, Polynomial.eval_X]
    omega
  obtain ⟨r'0, hr'0⟩ := list_ofFn_pack (b := n / 3) x0 r
  let r' : Fin ((Polynomial.X + coins).eval n) → Bool := fun i => r'0 (i.cast hsum.symm)
  have hr' : List.ofFn r' = List.ofFn x0 ++ List.replicate (n / 3) false ++ List.ofFn r := by
    have h1 : List.ofFn r' = List.ofFn r'0 := by
      apply List.ext_getElem
      · simp [List.length_ofFn, hsum]
      · intro i hi1 hi2
        simp [r', List.getElem_ofFn]
    exact h1.trans hr'0
  have hlt := hcr_lt n hn₁ r'
  have htake_r' : (List.ofFn r').take (n - n / 3) = List.ofFn x0 := by
    rw [hr', List.append_assoc, List.take_left' (List.length_ofFn)]
  have hdrop_r' : (List.ofFn r').drop n = List.ofFn r := by
    rw [hr']
    have hlen_pref : (List.ofFn x0 ++ List.replicate (n / 3) false).length = n := by
      simp [List.length_append, List.length_ofFn, List.length_replicate]
      omega
    exact List.drop_left' hlen_pref
  have hsub :
      (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
        let z := List.ofFn s ++ List.ofFn x0
        let x2 := (invert (n, f z, List.ofFn r)).drop (n / 3)
        x2.length = n - n / 3 ∧ List.ofFn x0 ≠ x2 ∧
        h (List.ofFn s ++ List.ofFn x0) = h (List.ofFn s ++ x2)) ⊆
      (Finset.univ.filter fun s : Fin (n / 3) → Bool =>
        let out := coll (n, List.ofFn s, List.ofFn r')
        let x1 := out.take (n - n / 3)
        let x2 := (out.drop (n - n / 3)).take (n - n / 3)
        x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
        x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨hx2len, hne, heq⟩ := hs
    have hout : coll (n, List.ofFn s, List.ofFn r') =
        List.ofFn x0 ++ (invert (n, f (List.ofFn s ++ List.ofFn x0), List.ofFn r)).drop (n / 3) := by
      dsimp only [coll, f]
      rw [htake_r', hdrop_r']
    rw [hout]
    have hx1 : (List.ofFn x0 ++
        (invert (n, f (List.ofFn s ++ List.ofFn x0), List.ofFn r)).drop (n / 3)).take (n - n / 3) =
        List.ofFn x0 := List.take_left' List.length_ofFn
    have hx2 : ((List.ofFn x0 ++
        (invert (n, f (List.ofFn s ++ List.ofFn x0), List.ofFn r)).drop (n / 3)).drop (n - n / 3)).take
        (n - n / 3) =
        (invert (n, f (List.ofFn s ++ List.ofFn x0), List.ofFn r)).drop (n / 3) := by
      rw [List.drop_left' List.length_ofFn, List.take_of_length_le hx2len.le]
    rw [hx1, hx2]
    exact ⟨List.length_ofFn, hx2len, hne, heq⟩
  have hcard :
      ((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
        let z := List.ofFn s ++ List.ofFn x0
        let x2 := (invert (n, f z, List.ofFn r)).drop (n / 3)
        x2.length = n - n / 3 ∧ List.ofFn x0 ≠ x2 ∧
        h (List.ofFn s ++ List.ofFn x0) = h (List.ofFn s ++ x2)).card : ℚ) / (2 : ℚ) ^ (n / 3) ≤
      ((Finset.univ.filter fun s : Fin (n / 3) → Bool =>
        let out := coll (n, List.ofFn s, List.ofFn r')
        let x1 := out.take (n - n / 3)
        let x2 := (out.drop (n - n / 3)).take (n - n / 3)
        x1.length = n - n / 3 ∧ x2.length = n - n / 3 ∧
        x1 ≠ x2 ∧ h (List.ofFn s ++ x1) = h (List.ofFn s ++ x2)).card : ℚ) / (2 : ℚ) ^ (n / 3) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card hsub
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1
