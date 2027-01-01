import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1
-- Credit: @Zauberio

/-!
Blum-Micali / Goldreich PRG Stretch Amplification (Goldreich, Foundations of Cryptography, Vol. 1,
Theorem 3.3.3) for `ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1`:

Any 1-bit-stretching pseudorandom generator `g : List Bool → List Bool` (`(g x).length = x.length + 1`)
amplifies to a length-doubling pseudorandom generator `f(x) = bmOut g x.length x` (`(f x).length = 2 * x.length`)
by iterating `bmStep g (s, acc) = ((g s).drop 1, acc ++ [(g s).headD false])` for `x.length` steps
and concatenating the `x.length` emitted bits with the final `x.length`-bit state.

Given any deterministic polynomial-advice distinguisher `test` between `f(U_n)` and `U_{2n}` with
advantage `≥ (1 / n^k) / 2`, an `n`-step hybrid telescoping argument over
`H(i) = U_i ++ bmOut g (n - i) (U_n)` produces an index `i < n` and a fixed `i`-bit prefix `u`
(packed with `r` via prefix-free delimiters into `2*n + 2*advice.eval n + 1` advice bits) such that
the 1-bit-stretch distinguisher
  `D(n, z, r') = test(n, u ++ z.headD false :: bmOut g (n - 1 - u.length) (z.drop 1), r)`
distinguishes `g(U_n)` from `U_{n+1}` with advantage `≥ 1 / (2 * n^(k + 1)) ≥ 1 / n^(k + 2)` for `n ≥ 2`.

* `H1`: Hard core — existence of a 1-bit-stretching poly-time PRG `g` secure against deterministic
  polynomial-advice tests.
* `H2`: Polynomial-time (`TM2`) closure of both the length-doubling generator `f = bmOut g x.length x`
  and the hybrid 1-bit-stretch distinguisher `D` built from `g` and `test`.
* `H3`: Exact `n`-step hybrid telescoping and averaging bound transferring length-doubling advantage
  `≥ (1 / n^k) / 2` to 1-bit-stretch advantage `≥ 1 / n^(k + 2)` for `n ≥ 2` (plus exact length
  law `(bmOut g x.length x).length = 2 * x.length`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R3

open Turing ComplexityTheory

private lemma pack_delim_advice {c : ℕ} (n i : ℕ) (hi : i < n) (u : List Bool) (hu : u.length = i)
    (r : Fin c → Bool) :
    ∃ r' : Fin (2 * n + 2 * c + 1) → Bool,
      List.ofFn r' =
        BitstringEncoding.delimit u ++ BitstringEncoding.delimit (List.ofFn r) ++
          List.replicate (2 * n - 1 - 2 * i) false := by
  let L : List Bool :=
    BitstringEncoding.delimit u ++ BitstringEncoding.delimit (List.ofFn r) ++
      List.replicate (2 * n - 1 - 2 * i) false
  have hdu : (BitstringEncoding.delimit u).length = 2 * i + 1 := by
    rw [BitstringEncoding.length_delimit, hu]
  have hdr : (BitstringEncoding.delimit (List.ofFn r)).length = 2 * c + 1 := by
    rw [BitstringEncoding.length_delimit, List.length_ofFn]
  have hL : L.length = 2 * n + 2 * c + 1 := by
    simp only [L, List.length_append, hdu, hdr, List.length_replicate]
    omega
  refine ⟨fun j => L[j.val]'(by omega), ?_⟩
  change List.ofFn (fun j : Fin (2 * n + 2 * c + 1) => L[j.val]'(by omega)) = L
  apply List.ext_getElem
  · rw [List.length_ofFn, hL]
  · intro j hj1 hj2
    rw [List.getElem_ofFn]

/-- Hard core: existence of a 1-bit-stretching polynomial-time pseudorandom generator `g`
secure against deterministic tests with polynomial advice. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ g : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id g) ∧ (∀ x, (g x).length = x.length + 1) ∧
    ∀ (D : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) D) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
        ((Finset.univ.filter fun x : Fin n → Bool =>
          D (n, g (List.ofFn x), List.ofFn r) = true).card : ℚ) / 2 ^ n <
        ((Finset.univ.filter fun y : Fin (n + 1) → Bool =>
          D (n, List.ofFn y, List.ofFn r) = true).card : ℚ) / 2 ^ (n + 1) +
          1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the Blum-Micali length-doubling generator `f` and its hybrid
1-bit-stretch distinguisher `D`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let bmOut := fun (g : List Bool → List Bool) (m : ℕ) (s : List Bool) =>
    let st := (fun p : List Bool × List Bool =>
      let y := g p.1; (y.drop 1, p.2 ++ [y.headD false]))^[m] (s, [])
    st.2 ++ st.1
  let unpair : List Bool → List Bool × List Bool := fun raw =>
    match BitstringEncoding.undelimit raw with
    | none => ([], [])
    | some (u, v) => (u, v)
  ∀ (g : List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id g) → (∀ x, (g x).length = x.length + 1) →
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool => bmOut g x.length x)) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) test) →
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
        (fun p : ℕ × List Bool × List Bool =>
          let ur := unpair p.2.2
          let u := ur.1
          let r := (unpair ur.2).1
          let m := p.1 - 1 - u.length
          test (p.1, u ++ p.2.1.headD false :: bmOut g m (p.2.1.drop 1), r)))

/-- Exact length preservation of `bmOut` and the `n`-step Blum-Micali hybrid telescoping and
averaging bound transferring advantage `≥ (1 / n^k) / 2` to 1-bit-stretch advantage
`≥ 1 / n^(k + 2)` for `n ≥ 2`. -/
def H3 : Prop :=
  let bmOut := fun (g : List Bool → List Bool) (m : ℕ) (s : List Bool) =>
    let st := (fun p : List Bool × List Bool =>
      let y := g p.1; (y.drop 1, p.2 ++ [y.headD false]))^[m] (s, [])
    st.2 ++ st.1
  ∀ (g : List Bool → List Bool), (∀ x, (g x).length = x.length + 1) →
    (∀ x : List Bool, (bmOut g x.length x).length = 2 * x.length) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (k n : ℕ), 2 ≤ n → ∀ r : List Bool,
      ((Finset.univ.filter fun x : Fin n → Bool =>
        test (n, bmOut g (List.ofFn x).length (List.ofFn x), r) = true).card : ℚ) / 2 ^ n ≥
      ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
        test (n, List.ofFn y, r) = true).card : ℚ) / 2 ^ (2 * n) +
        (1 / (n : ℚ) ^ k) / 2 →
      ∃ (i : ℕ), i < n ∧ ∃ u : List Bool, u.length = i ∧
        ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, u ++ (g (List.ofFn x)).headD false ::
            bmOut g (n - 1 - i) ((g (List.ofFn x)).drop 1), r) = true).card : ℚ) / 2 ^ n ≥
        ((Finset.univ.filter fun y : Fin (n + 1) → Bool =>
          test (n, u ++ (List.ofFn y).headD false ::
            bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true).card : ℚ) / 2 ^ (n + 1) +
          1 / (n : ℚ) ^ (k + 2)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H1 := by
  rintro ⟨g, hg, hglen, hsec⟩ hpoly hhyb
  obtain ⟨hf_poly, hD_poly⟩ := hpoly g hg hglen
  obtain ⟨hf_len, hhyb_bound⟩ := hhyb g hglen
  let bmOut := fun (m : ℕ) (s : List Bool) =>
    let st := (fun p : List Bool × List Bool =>
      let y := g p.1; (y.drop 1, p.2 ++ [y.headD false]))^[m] (s, [])
    st.2 ++ st.1
  let unpair : List Bool → List Bool × List Bool := fun raw =>
    match BitstringEncoding.undelimit raw with
    | none => ([], [])
    | some (u, v) => (u, v)
  refine ⟨fun x => bmOut x.length x, hf_poly, hf_len, fun test advice htest k => ?_⟩
  let D : ℕ × List Bool × List Bool → Bool := fun p =>
    let ur := unpair p.2.2
    let u := ur.1
    let r := (unpair ur.2).1
    let m := p.1 - 1 - u.length
    test (p.1, u ++ p.2.1.headD false :: bmOut m (p.2.1.drop 1), r)
  have hD := hD_poly test htest
  let adv' : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * advice + 1
  obtain ⟨N₁, hN₁, hlt⟩ := hsec D adv' hD (k + 2)
  refine ⟨max N₁ 2, lt_of_lt_of_le (by omega : 0 < 2) (le_max_right _ _), fun n hn r => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : 2 ≤ n := le_trans (le_max_right _ _) hn
  by_contra hge
  push Not at hge
  obtain ⟨i, hi, u, hu, hbound⟩ := hhyb_bound test k n hn₂ (List.ofFn r) hge
  have hsum : 2 * n + 2 * advice.eval n + 1 = adv'.eval n := by
    simp [adv', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
  obtain ⟨r'0, hr'0⟩ := pack_delim_advice n i hi u hu r
  let r' : Fin (adv'.eval n) → Bool := fun j => r'0 (j.cast hsum.symm)
  have hr' : List.ofFn r' =
      BitstringEncoding.delimit u ++ BitstringEncoding.delimit (List.ofFn r) ++
        List.replicate (2 * n - 1 - 2 * i) false := by
    have h1 : List.ofFn r' = List.ofFn r'0 := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn, hsum]
      · intro j hj1 hj2
        rw [List.getElem_ofFn, List.getElem_ofFn]
        rfl
    exact h1.trans hr'0
  have hD_eval : ∀ z : List Bool,
      D (n, z, List.ofFn r') =
      test (n, u ++ z.headD false :: bmOut (n - 1 - i) (z.drop 1), List.ofFn r) := by
    intro z
    dsimp only [D, unpair]
    rw [hr', List.append_assoc, BitstringEncoding.undelimit_delimit]
    dsimp only
    rw [BitstringEncoding.undelimit_delimit, hu]
  have hlt_nr := hlt n hn₁ r'
  have hfilt1 :
      (Finset.univ.filter fun x : Fin n → Bool =>
        D (n, g (List.ofFn x), List.ofFn r') = true) =
      (Finset.univ.filter fun x : Fin n → Bool =>
        test (n, u ++ (g (List.ofFn x)).headD false ::
          bmOut (n - 1 - i) ((g (List.ofFn x)).drop 1), List.ofFn r) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD_eval]
  have hfilt2 :
      (Finset.univ.filter fun y : Fin (n + 1) → Bool =>
        D (n, List.ofFn y, List.ofFn r') = true) =
      (Finset.univ.filter fun y : Fin (n + 1) → Bool =>
        test (n, u ++ (List.ofFn y).headD false ::
          bmOut (n - 1 - i) ((List.ofFn y).drop 1), List.ofFn r) = true) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD_eval]
  rw [hfilt1, hfilt2] at hlt_nr
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R3
