import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3
-- Credit: @Zauberio

/-!
Reduces `ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3` (hardness of finding dense, unstable
modular subset-sum collisions against randomized poly-time algorithms on padded `n`-bit inputs
with `2*n`-bit outputs) to the stripped, pure-matrix, deterministic fixed-advice version:
letting `d = n.sqrt / 2`, only the `2*d*d` weight bits `[2*d, 2*d + 2*d*d)` of the `n`-bit
input affect `score`, `hit`, `dist`, `sign`, and `replace`. Splicing any pure `2*d*d`-bit
weight matrix `A` into a fixed `n`-bit background `bg` (packed together with the `m` random
coins into a polynomial advice tape `r' : Fin (n + m) → Bool`) and stripping the `2*n`-bit
output down to the `4*d`-bit pair `(u, v)` yields:
* `H1`: Pure `2*d*d`-bit weight-matrix, `4*d`-bit output, fixed-advice modular subset-sum
  dense unstable collision hardness.
* `H2`: Polynomial-time `TM2` closure of the pure-matrix splice & output-strip adapter `fp'`.
* `H3`: Exact splice reconstruction, `score` / `replace` invariance, and `4*d`-bit output
  stripping invariance.
* `H4`: Exact `2^(2*d*d)`-to-1 splice-averaging principle lifting per-`(bg, r)` density bounds
  `< q` on `Fin (2*d*d) → Bool` to the joint `(Fin n → Bool) × (Fin m → Bool)` space.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3

open Turing Finset

private lemma two_d_add_two_d_sq_le (n : ℕ) :
    2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) ≤ n := by
  set d := n.sqrt / 2
  have hle : 2 * d ≤ n.sqrt := Nat.mul_div_le n.sqrt 2
  have hsq : (2 * d) * (2 * d) ≤ n :=
    le_trans (Nat.mul_le_mul hle hle) (Nat.sqrt_le n)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · nlinarith

private lemma list_ofFn_append_pack {a b : ℕ}
    (u : Fin a → Bool) (v : Fin b → Bool) :
    ∃ r' : Fin (a + b) → Bool, List.ofFn r' = List.ofFn u ++ List.ofFn v := by
  let L : List Bool := List.ofFn u ++ List.ofFn v
  have hL : L.length = a + b := by simp [L, List.length_append, List.length_ofFn]
  refine ⟨fun i => L[i.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [List.length_ofFn, L]
  · intro i hi1 hi2
    simp [List.getElem_ofFn, L]

/-- Pure `2*d*d`-bit weight-matrix, `4*d`-bit output, fixed-advice modular subset-sum
dense unstable collision hardness. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fp : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun A : Fin (2*d*d) → Bool => fp (n, List.ofFn A, List.ofFn r)
      let sign := fun (A : Fin (2*d*d) → Bool) (i : Fin (2*d)) =>
        let u := ((out A).take (2*d))[i.val]?.getD false
        let v := (((out A).drop (2*d)).take (2*d))[i.val]?.getD false
        if u = v then none else some u
      let repl := fun (i : Fin (2*d)) (A : Fin (2*d*d) → Bool) (t : Fin d → Bool) =>
        fun j : Fin (2*d*d) => if h : i.val*d ≤ j.val ∧ j.val < i.val*d+d then
          t ⟨j.val-i.val*d, by omega⟩ else A j
      ((@Finset.filter (Fin (2*d*d) → Bool) (fun A =>
        let u := (out A).take (2*d)
        let v := ((out A).drop (2*d)).take (2*d)
        (out A).length = 4*d ∧ u ≠ v ∧ score d (List.ofFn A) u % 2^d = score d (List.ofFn A) v % 2^d ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card ∧
        ¬ ∃ i, sign A i ≠ none ∧ 2^(d/2) ≤
          (@Finset.filter (Fin d → Bool) (fun t => sign (repl i A t) = sign A)
            (fun _ => Classical.propDecidable _) univ).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^(2*d*d) < 1 / (n : ℚ)^k

/-- Polynomial-time closure of the pure-matrix splice & `4*d`-bit output-strip adapter. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ fp : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p : ℕ × List Bool × List Bool =>
      let n := p.1
      let d := n.sqrt / 2
      let bg := p.2.2.take n
      let x := bg.take (2*d) ++ p.2.1 ++ bg.drop (2*d + 2*d*d)
      let out := fp (n, x, p.2.2.drop n)
      if out.length = 2 * n then out.take (2*d) ++ (out.drop n).take (2*d) else []))

/-- Exact splice reconstruction, `score` / `replace` invariance, and `4*d`-bit output
stripping invariance. -/
def H3 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  ∀ (n : ℕ) (A : Fin (2*(n.sqrt/2)*(n.sqrt/2)) → Bool) (bg : Fin n → Bool),
    let d := n.sqrt / 2
    let xFn : Fin n → Bool := fun j =>
      if h : 2*d ≤ j.val ∧ j.val < 2*d + 2*d*d then A ⟨j.val - 2*d, by dsimp only [d] at h ⊢; omega⟩ else bg j
    (List.ofFn bg).take (2*d) ++ List.ofFn A ++ (List.ofFn bg).drop (2*d + 2*d*d) = List.ofFn xFn ∧
    (∀ mask : List Bool, score d ((List.ofFn xFn).drop (2*d)) mask = score d (List.ofFn A) mask) ∧
    (∀ (i : Fin (2*d)) (t : Fin d → Bool),
      let A' : Fin (2*d*d) → Bool := fun j =>
        if h : i.val*d ≤ j.val ∧ j.val < i.val*d+d then t ⟨j.val-i.val*d, by omega⟩ else A j
      (fun j : Fin n =>
        if h : 2*d ≤ j.val ∧ j.val < 2*d + 2*d*d then A' ⟨j.val - 2*d, by dsimp only [d] at h ⊢; omega⟩ else bg j) =
      (fun j : Fin n =>
        if h : 2*d+i.val*d ≤ j.val ∧ j.val < 2*d+i.val*d+d then
          t ⟨j.val-(2*d+i.val*d), by omega⟩ else xFn j)) ∧
    (∀ out : List Bool, out.length = 2 * n →
      let out' := out.take (2*d) ++ (out.drop n).take (2*d)
      out'.length = 4 * d ∧ out'.take (2*d) = out.take (2*d) ∧
      (out'.drop (2*d)).take (2*d) = (out.drop n).take (2*d))

/-- Exact `2^(2*d*d)`-to-1 splice-averaging principle lifting per-`(bg, r)` density bounds
`< q` on `Fin (2*d*d) → Bool` to the joint `(Fin n → Bool) × (Fin m → Bool)` space. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (P : (Fin n → Bool) × (Fin m → Bool) → Bool) (q : ℚ),
    let d := n.sqrt / 2
    let splice := fun (A : Fin (2*d*d) → Bool) (bg : Fin n → Bool) (j : Fin n) =>
      if h : 2*d ≤ j.val ∧ j.val < 2*d + 2*d*d then A ⟨j.val - 2*d, by omega⟩ else bg j
    (∀ (bg : Fin n → Bool) (r : Fin m → Bool),
      ((univ.filter fun A : Fin (2*d*d) → Bool => P (splice A bg, r) = true).card : ℚ) /
        (2 : ℚ)^(2*d*d) < q) →
    ∀ s : Finset ((Fin n → Bool) × (Fin m → Bool)),
      (∀ z ∈ s, P z = true) → (s.card : ℚ) / (2 : ℚ)^(n + m) < q

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3.H3 := by
  classical
  intro h1 h2 h3 h4 findPair coins hfp k
  let adaptFP : ℕ × List Bool × List Bool → List Bool := fun p =>
    let n := p.1
    let d := n.sqrt / 2
    let bg := p.2.2.take n
    let x := bg.take (2*d) ++ p.2.1 ++ bg.drop (2*d + 2*d*d)
    let out := findPair (n, x, p.2.2.drop n)
    if out.length = 2 * n then out.take (2*d) ++ (out.drop n).take (2*d) else []
  obtain ⟨N, hN⟩ := h1 adaptFP (Polynomial.X + coins) (h2 findPair hfp) k
  refine ⟨N, fun n hn => ?_⟩
  let m := coins.eval n
  let d := n.sqrt / 2
  let Z := (Fin n → Bool) × (Fin m → Bool)
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let out := fun z : Z => findPair (n, List.ofFn z.1, List.ofFn z.2)
  let sign := fun (z : Z) (i : Fin (2*d)) =>
    let u := ((out z).take (2*d))[i.val]?.getD false
    let v := (((out z).drop n).take (2*d))[i.val]?.getD false
    if u = v then none else some u
  let replX := fun (i : Fin (2*d)) (x : Fin n → Bool) (t : Fin d → Bool) =>
    fun j : Fin n => if h : 2*d+i.val*d ≤ j.val ∧ j.val < 2*d+i.val*d+d then
      t ⟨j.val-(2*d+i.val*d), by omega⟩ else x j
  let goodOrig : Z → Prop := fun z =>
    let a := (List.ofFn z.1).drop (2*d)
    let u := (out z).take (2*d)
    let v := ((out z).drop n).take (2*d)
    ((out z).length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d) ∧
    d < 6 * (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card ∧
    ¬ ∃ i, sign z i ≠ none ∧ 2^(d/2) ≤
      (univ.filter fun t : Fin d → Bool => sign (replX i z.1 t, z.2) = sign z).card
  let P : Z → Bool := fun z => decide (goodOrig z)
  let splice := fun (A : Fin (2*d*d) → Bool) (bg : Fin n → Bool) (j : Fin n) =>
    if h : 2*d ≤ j.val ∧ j.val < 2*d + 2*d*d then A ⟨j.val - 2*d, by omega⟩ else bg j
  let replA := fun (i : Fin (2*d)) (A : Fin (2*d*d) → Bool) (t : Fin d → Bool) =>
    fun j : Fin (2*d*d) => if h : i.val*d ≤ j.val ∧ j.val < i.val*d+d then
      t ⟨j.val-i.val*d, by omega⟩ else A j
  have hP_bg : ∀ (bg : Fin n → Bool) (r : Fin m → Bool),
      ((univ.filter fun A : Fin (2*d*d) → Bool => P (splice A bg, r) = true).card : ℚ) /
        (2 : ℚ)^(2*d*d) < 1 / (n : ℚ)^k := by
    intro bg r
    have hsum : n + m = (Polynomial.X + coins).eval n := by
      simp [m, Polynomial.eval_add, Polynomial.eval_X]
    obtain ⟨r'0, hr'0⟩ := list_ofFn_append_pack bg r
    let r' : Fin ((Polynomial.X + coins).eval n) → Bool := fun i => r'0 (i.cast hsum.symm)
    have hr' : List.ofFn r' = List.ofFn bg ++ List.ofFn r := by
      have h1' : List.ofFn r' = List.ofFn r'0 := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn, hsum]
        · intro i hi1 hi2
          simp [r', List.getElem_ofFn]
      exact h1'.trans hr'0
    have htake_r' : (List.ofFn r').take n = List.ofFn bg := by
      rw [hr', List.take_left' List.length_ofFn]
    have hdrop_r' : (List.ofFn r').drop n = List.ofFn r := by
      rw [hr', List.drop_left' List.length_ofFn]
    have hlt := hN n hn r'
    let outA := fun A : Fin (2*d*d) → Bool => adaptFP (n, List.ofFn A, List.ofFn r')
    let signA := fun (A : Fin (2*d*d) → Bool) (i : Fin (2*d)) =>
      let u := ((outA A).take (2*d))[i.val]?.getD false
      let v := (((outA A).drop (2*d)).take (2*d))[i.val]?.getD false
      if u = v then none else some u
    have hsub :
        (univ.filter fun A : Fin (2*d*d) → Bool => P (splice A bg, r) = true) ⊆
        (@Finset.filter (Fin (2*d*d) → Bool) (fun A =>
          let u := (outA A).take (2*d)
          let v := ((outA A).drop (2*d)).take (2*d)
          (outA A).length = 4*d ∧ u ≠ v ∧ score d (List.ofFn A) u % 2^d = score d (List.ofFn A) v % 2^d ∧
          d < 6 * (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card ∧
          ¬ ∃ i, signA A i ≠ none ∧ 2^(d/2) ≤
            (@Finset.filter (Fin d → Bool) (fun t => signA (replA i A t) = signA A)
              (fun _ => Classical.propDecidable _) univ).card)
          (fun _ => Classical.propDecidable _) univ) := by
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq, goodOrig] at hA ⊢
      obtain ⟨⟨hlen_out, hne_uv, hmod_eq⟩, hdist, hnot_stab⟩ := hA
      obtain ⟨hsplice_eq, hscore_eq, hrepl_eq, hstrip⟩ := h3 n A bg
      have houtA_eq : outA A =
          (out (splice A bg, r)).take (2*d) ++ ((out (splice A bg, r)).drop n).take (2*d) := by
        dsimp only [outA, adaptFP, out]
        rw [htake_r', hdrop_r', hsplice_eq]
        exact if_pos hlen_out
      obtain ⟨hlen', hu', hv'⟩ := hstrip (out (splice A bg, r)) hlen_out
      rw [houtA_eq, hu', hv']
      have hsignA_eq : signA A = sign (splice A bg, r) := by
        funext i
        dsimp only [signA, sign]
        rw [houtA_eq, hu', hv']
      refine ⟨hlen', hne_uv, ?_, hdist, ?_⟩
      · dsimp only [score, d] at hscore_eq hmod_eq ⊢
        rw [← hscore_eq, ← hscore_eq]
        exact hmod_eq
      · rintro ⟨i, hi_ne, hcard_ge⟩
        apply hnot_stab
        refine ⟨i, ?_, ?_⟩
        · rwa [← hsignA_eq]
        · apply le_trans hcard_ge
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          let At := replA i A t
          have hzt : splice At bg = replX i (splice A bg) t := hrepl_eq i t
          obtain ⟨hsplice_t, _, _, hstrip_t⟩ := h3 n At bg
          have hlen_t : (out (splice At bg, r)).length = 2 * n := by
            by_contra hne_len
            have houtA_nil : outA At = [] := by
              dsimp only [outA, adaptFP, out]
              rw [htake_r', hdrop_r', hsplice_t]
              exact if_neg hne_len
            have hnone : signA At i = none := by
              simp [signA, houtA_nil]
            have hEq_i : signA At i = signA A i := congrFun ht i
            rw [hnone] at hEq_i
            exact hi_ne hEq_i.symm
          have houtA_t : outA At =
              (out (splice At bg, r)).take (2*d) ++ ((out (splice At bg, r)).drop n).take (2*d) := by
            dsimp only [outA, adaptFP, out]
            rw [htake_r', hdrop_r', hsplice_t]
            exact if_pos hlen_t
          obtain ⟨_, hut', hvt'⟩ := hstrip_t (out (splice At bg, r)) hlen_t
          have hsignA_t : signA At = sign (splice At bg, r) := by
            funext j
            dsimp only [signA, sign]
            rw [houtA_t, hut', hvt']
          change sign (replX i (splice A bg) t, r) = sign (splice A bg, r)
          rw [← hzt, ← hsignA_t, ← hsignA_eq]
          exact ht
    have hcard :
        ((univ.filter fun A : Fin (2*d*d) → Bool => P (splice A bg, r) = true).card : ℚ) /
          (2 : ℚ)^(2*d*d) ≤
        ((@Finset.filter (Fin (2*d*d) → Bool) (fun A =>
          let u := (outA A).take (2*d)
          let v := ((outA A).drop (2*d)).take (2*d)
          (outA A).length = 4*d ∧ u ≠ v ∧ score d (List.ofFn A) u % 2^d = score d (List.ofFn A) v % 2^d ∧
          d < 6 * (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card ∧
          ¬ ∃ i, signA A i ≠ none ∧ 2^(d/2) ≤
            (@Finset.filter (Fin d → Bool) (fun t => signA (replA i A t) = signA A)
              (fun _ => Classical.propDecidable _) univ).card)
          (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^(2*d*d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard hlt
  dsimp only
  intro s hs
  apply h4 n m P (1 / (n : ℚ)^k) hP_bg s
  intro z hz
  simp only [P, decide_eq_true_eq, goodOrig]
  exact hs z hz

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3
