import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3
-- Credit: @Zauberio

/-!
Reduces `ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3` (hardness of finding dense, unstable
modular subset-sum collisions `(u, v)` against randomized poly-time algorithms) to the
**ternary modular kernel (SIS) formulation over `ZMod (2^d)`**:
encoding the signed difference vector `w = u - v ∈ {-1, 0, +1}^{2*d}` as a pair of bitmasks
`(m, p)` where `m = zipWith (· != ·) u v` is the nonzero support (`w_i ≠ 0`) and
`p = zipWith (· && !·) u v` marks positive entries (`w_i = +1`, with `p_i = true → m_i = true`),
every modular subset-sum collision `score d a u ≡ score d a v (mod 2^d)` becomes a nonzero
dense unstable kernel vector `∑_{i < 2d} w_i · a_i = 0` in `ZMod (2^d)`!
* `H1`: Hardness of finding dense, unstable nonzero ternary kernel vectors over `ZMod (2^d)`
  against deterministic fixed-coin polynomial-time algorithms.
* `H2`: Polynomial-time `TM2` closure of the collision-to-ternary-kernel encoder
  `out ↦ zipWith (· != ·) u v ++ zipWith (· && !·) u v` (returning `[]` when `out.length ≠ 2*n`).
* `H3`: Algebraic `ZMod (2^d)` linear kernel equivalence and ternary-vector invariance
  (support containment, nonzeroness, Hamming weight = Hamming distance, `vec = sign`).
* `H4`: Finite averaging principle lifting a fixed-coin density bound `< q` to the joint
  `(Fin n → Bool) × (Fin m → Bool)` space.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4

open Turing Finset

/-- Hardness of finding dense, unstable nonzero ternary kernel vectors `w ∈ {-1, 0, +1}^{2*d}`
over `ZMod (2^d)` (encoded by support mask `m` and positive-sign mask `p`) against
deterministic fixed-coin polynomial-time algorithms. -/
def H1 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fv) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => fv (n, List.ofFn x, List.ofFn r)
      let vec := fun (x : Fin n → Bool) (i : Fin (2*d)) =>
        let m := ((out x).take (2*d))[i.val]?.getD false
        let p := (((out x).drop n).take (2*d))[i.val]?.getD false
        if m then some p else none
      let repl := fun (i : Fin (2*d)) (x : Fin n → Bool) (t : Fin d → Bool) =>
        fun j : Fin n => if h : 2*d+i.val*d ≤ j.val ∧ j.val < 2*d+i.val*d+d then
          t ⟨j.val-(2*d+i.val*d), by omega⟩ else x j
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let m := (out x).take (2*d)
        let p := ((out x).drop n).take (2*d)
        (out x).length = 2*n ∧
        (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
        (∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
        (∑ i ∈ range (2*d),
          (if m[i]?.getD false then
            if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
           else 0)) = 0 ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => m[i.val]?.getD false = true).card ∧
        ¬ ∃ i, vec x i ≠ none ∧ 2^(d/2) ≤
          (@Finset.filter (Fin d → Bool) (fun t => vec (repl i x t) = vec x)
            (fun _ => Classical.propDecidable _) univ).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / (n : ℚ)^k

/-- Polynomial-time closure of the collision-to-ternary-kernel encoder `(m, p)`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ fp : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p : ℕ × List Bool × List Bool =>
      let out := fp p
      if out.length = 2 * p.1 then
        let u := out.take p.1
        let v := out.drop p.1
        List.zipWith (fun a b => a != b) u v ++ List.zipWith (fun a b => a && !b) u v
      else []))

/-- Algebraic `ZMod (2^d)` kernel equivalence and ternary-vector invariance of the
collision-to-ternary-kernel encoder `(m, p)` on valid `2*n`-bit outputs. -/
def H3 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat * colVal d a i
  ∀ (n : ℕ) (a out : List Bool),
    out.length = 2 * n →
    let d := n.sqrt / 2
    let u := out.take (2*d)
    let v := (out.drop n).take (2*d)
    let out' := List.zipWith (fun x y => x != y) (out.take n) (out.drop n) ++
      List.zipWith (fun x y => x && !y) (out.take n) (out.drop n)
    let m := out'.take (2*d)
    let p := (out'.drop n).take (2*d)
    out'.length = 2 * n ∧
    (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
    (u ≠ v → ∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
    (score d a u % 2^d = score d a v % 2^d →
      (∑ i ∈ range (2*d),
        (if m[i]?.getD false then
          if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
         else 0)) = 0) ∧
    (∀ i : Fin (2*d),
      (m[i.val]?.getD false = true ↔ u[i.val]?.getD false ≠ v[i.val]?.getD false) ∧
      (if m[i.val]?.getD false then some (p[i.val]?.getD false) else none) =
      (if u[i.val]?.getD false = v[i.val]?.getD false then none else some (u[i.val]?.getD false)))

/-- Finite averaging principle lifting a uniform per-coin density bound `< q` to the joint
input-coin product space. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (P : (Fin n → Bool) × (Fin m → Bool) → Bool) (q : ℚ),
    (∀ r : Fin m → Bool,
      ((univ.filter fun x : Fin n → Bool => P (x, r) = true).card : ℚ) / (2 : ℚ)^n < q) →
    ∀ s : Finset ((Fin n → Bool) × (Fin m → Bool)),
      (∀ z ∈ s, P z = true) → (s.card : ℚ) / (2 : ℚ)^(n + m) < q

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3.H3 := by
  classical
  intro h1 h2 h3 h4 findPair coins hfp k
  let vecFP : ℕ × List Bool × List Bool → List Bool := fun p =>
    let out := findPair p
    if out.length = 2 * p.1 then
      let u := out.take p.1
      let v := out.drop p.1
      List.zipWith (fun a b => a != b) u v ++ List.zipWith (fun a b => a && !b) u v
    else []
  obtain ⟨N, hN⟩ := h1 vecFP coins (h2 findPair hfp) k
  refine ⟨N, fun n hn => ?_⟩
  let mC := coins.eval n
  let d := n.sqrt / 2
  let Z := (Fin n → Bool) × (Fin mC → Bool)
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let out := fun z : Z => findPair (n, List.ofFn z.1, List.ofFn z.2)
  let out' := fun z : Z => vecFP (n, List.ofFn z.1, List.ofFn z.2)
  let sign := fun (z : Z) (i : Fin (2*d)) =>
    let u := ((out z).take (2*d))[i.val]?.getD false
    let v := (((out z).drop n).take (2*d))[i.val]?.getD false
    if u = v then none else some u
  let vec := fun (z : Z) (i : Fin (2*d)) =>
    let m := ((out' z).take (2*d))[i.val]?.getD false
    let p := (((out' z).drop n).take (2*d))[i.val]?.getD false
    if m then some p else none
  let replX := fun (i : Fin (2*d)) (x : Fin n → Bool) (t : Fin d → Bool) =>
    fun j : Fin n => if h : 2*d+i.val*d ≤ j.val ∧ j.val < 2*d+i.val*d+d then
      t ⟨j.val-(2*d+i.val*d), by omega⟩ else x j
  let goodVec : Z → Prop := fun z =>
    let a := (List.ofFn z.1).drop (2*d)
    let m := (out' z).take (2*d)
    let p := ((out' z).drop n).take (2*d)
    (out' z).length = 2*n ∧
    (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
    (∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
    (∑ i ∈ range (2*d),
      (if m[i]?.getD false then
        if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
       else 0)) = 0 ∧
    d < 6 * (univ.filter fun i : Fin (2*d) => m[i.val]?.getD false = true).card ∧
    ¬ ∃ i, vec z i ≠ none ∧ 2^(d/2) ≤
      (@Finset.filter (Fin d → Bool) (fun t => vec (replX i z.1 t, z.2) = vec z)
        (fun _ => Classical.propDecidable _) univ).card
  let P : Z → Bool := fun z => decide (goodVec z)
  have hP_coin : ∀ r : Fin mC → Bool,
      ((univ.filter fun x : Fin n → Bool => P (x, r) = true).card : ℚ) / (2 : ℚ)^n < 1 / (n : ℚ)^k := by
    intro r
    have hlt := hN n hn r
    refine lt_of_eq_of_lt ?_ hlt
    congr 1
    congr 1
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq, goodVec,
      out', vec, replX, colVal, d]
  dsimp only
  intro s hs
  apply h4 n mC P (1 / (n : ℚ)^k) hP_coin s
  intro z hz
  simp only [P, decide_eq_true_eq, goodVec]
  obtain ⟨hhit, hdist, hnot_stab⟩ := hs z hz
  obtain ⟨hlen_out, hne_uv, hmod_eq⟩ := hhit
  have hout'_eq : out' z =
      List.zipWith (fun a b => a != b) ((out z).take n) ((out z).drop n) ++
      List.zipWith (fun a b => a && !b) ((out z).take n) ((out z).drop n) := by
    dsimp only [out', vecFP, out]
    rw [if_pos hlen_out]
  have hinv := h3 n ((List.ofFn z.1).drop (2*d)) (out z) hlen_out
  obtain ⟨hlen', hsupp', hnz', hker', hsig'⟩ := hinv
  have hvec_eq : vec z = sign z := by
    funext i
    dsimp only [vec, sign]
    rw [hout'_eq]
    exact (hsig' i).2
  have hdist_eq :
      (univ.filter fun i : Fin (2*d) => ((out' z).take (2*d))[i.val]?.getD false = true).card =
      (univ.filter fun i : Fin (2*d) =>
        ((out z).take (2*d))[i.val]?.getD false ≠ (((out z).drop n).take (2*d))[i.val]?.getD false).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout'_eq]
    exact (hsig' i).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hout'_eq]; exact hlen'
  · rw [hout'_eq]; exact hsupp'
  · rw [hout'_eq]; exact hnz' hne_uv
  · rw [hout'_eq]; exact hker' hmod_eq
  · rw [hdist_eq]; exact hdist
  · rintro ⟨i, hi_ne, hcard_ge⟩
    apply hnot_stab
    refine ⟨i, ?_, ?_⟩
    · change sign z i ≠ none
      rwa [← hvec_eq]
    · apply le_trans hcard_ge
      apply Finset.card_le_card
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      let zt : Z := (replX i z.1 t, z.2)
      have hlen_zt : (out zt).length = 2 * n := by
        by_contra hne_len
        have hout'_nil : out' zt = [] := by
          dsimp only [out', vecFP, out, zt]
          rw [if_neg hne_len]
        have hnone : vec zt i = none := by
          simp [vec, hout'_nil]
        have hEq_i : vec zt i = vec z i := congrFun ht i
        rw [hnone] at hEq_i
        exact hi_ne hEq_i.symm
      have hout'_zt : out' zt =
          List.zipWith (fun a b => a != b) ((out zt).take n) ((out zt).drop n) ++
          List.zipWith (fun a b => a && !b) ((out zt).take n) ((out zt).drop n) := by
        dsimp only [out', vecFP, out, zt]
        rw [if_pos hlen_zt]
      have hinv_zt := h3 n ((List.ofFn zt.1).drop (2*d)) (out zt) hlen_zt
      have hvec_zt : vec zt = sign zt := by
        funext j
        dsimp only [vec, sign]
        rw [hout'_zt]
        exact (hinv_zt.2.2.2.2 j).2
      change sign zt = sign z
      rw [← hvec_zt, ← hvec_eq]
      exact ht

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4
