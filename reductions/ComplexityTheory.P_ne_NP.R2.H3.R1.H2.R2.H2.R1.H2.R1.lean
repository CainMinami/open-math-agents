import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# Lupanov (1958) Circuit Compression & Streaming Counting-Barrier Reduction (`k = 2, 3`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2` (streaming algorithms with
`2 ≤ k` and state length `≤ (n + 1)^k + k` must collide on two `2^r`-bit strings where the first
has a NAND circuit of bit-length `≤ (r + 1) * n^3`) by closing **BOTH `k = 2` and `k = 3`
unconditionally via Pigeonhole** inside `theorem main`, isolating the exact counting/PRG threshold
`4 ≤ k`:

- `H1`: Lupanov (1958) NAND circuit synthesis lemma — for every `N`, there exist `n ≥ N` and `r`
  with `2 * r ≤ n`, `32 * 2^r ≤ 2^n`, and an injective map
  `F : (Fin ((n + 1)^3 + 4) → Bool) → List Bool` producing `2^r`-bit strings, each computed by a
  NAND circuit of bit-length `≤ (r + 1) * n^3`.
- `H2`: Residual streaming collision conjecture for `4 ≤ k` (beyond the counting barrier for
  `O(n^3)`-gate circuits).
- `theorem main`: For `k ∈ {2, 3}`, `(n + 1)^k + k ≤ (n + 1)^3 + 3 =: M`, so the streaming state
  `scan n (pad ++ F t)` has length `≤ M`. Encoding `List Bool` of length `≤ M` injectively via
  `l ↦ l.foldr (fun b acc => 2 * acc + cond b 1 0) 1 - 1 : Fin (2^(M + 1) - 1)` gives
  `2^(M + 1) - 1 < 2^(M + 1) = |Fin (M + 1) → Bool|`, so `Fintype.exists_ne_map_eq_of_card_lt`
  produces `t₁ ≠ t₂` with `F t₁ ≠ F t₂` and `scan n (pad ++ F t₁) = scan n (pad ++ F t₂)`.
  For `4 ≤ k`, applies `H2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R1

open ComplexityTheory

private lemma foldr_enc_pos (l : List Bool) :
    1 ≤ l.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    simp only [List.foldr_cons]
    cases b <;> (simp only [cond_false, cond_true, add_zero]; omega)

private lemma foldr_enc_lt (l : List Bool) :
    l.foldr (fun b acc => 2 * acc + cond b 1 0) 1 < 2 ^ (l.length + 1) := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    cases b <;> (simp only [cond_false, cond_true, add_zero]; omega)

private lemma foldr_enc_inj :
    Function.Injective (fun l : List Bool => l.foldr (fun b acc => 2 * acc + cond b 1 0) 1) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases l2 with
    | nil => rfl
    | cons b2 bs2 =>
      have hpos := foldr_enc_pos bs2
      simp only [List.foldr_nil, List.foldr_cons] at h
      cases b2 <;> (simp only [cond_false, cond_true, add_zero] at h; omega)
  | cons b1 bs1 ih =>
    intro l2 h
    cases l2 with
    | nil =>
      have hpos := foldr_enc_pos bs1
      simp only [List.foldr_nil, List.foldr_cons] at h
      cases b1 <;> (simp only [cond_false, cond_true, add_zero] at h; omega)
    | cons b2 bs2 =>
      simp only [List.foldr_cons] at h
      have hb : b1 = b2 := by
        cases b1 <;> cases b2 <;> simp only [cond_false, cond_true, add_zero] at h <;> first | rfl | omega
      subst hb
      have hbs : bs1.foldr (fun b acc => 2 * acc + cond b 1 0) 1 =
          bs2.foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by
        cases b1 <;> (simp only [cond_false, cond_true, add_zero] at h; omega)
      exact congrArg (b1 :: ·) (ih hbs)

private lemma exists_collision_of_len_le {M : ℕ} (g : (Fin (M + 1) → Bool) → List Bool)
    (hbound : ∀ t, (g t).length ≤ M) :
    ∃ t1 t2 : Fin (M + 1) → Bool, t1 ≠ t2 ∧ g t1 = g t2 := by
  let enc : (Fin (M + 1) → Bool) → Fin (2 ^ (M + 1) - 1) := fun t =>
    ⟨(g t).foldr (fun b acc => 2 * acc + cond b 1 0) 1 - 1, by
      have hpos := foldr_enc_pos (g t)
      have hlt := foldr_enc_lt (g t)
      have hpow : 2 ^ ((g t).length + 1) ≤ 2 ^ (M + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hbound t) 1)
      omega⟩
  have hcard : Fintype.card (Fin (2 ^ (M + 1) - 1)) < Fintype.card (Fin (M + 1) → Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    have hpos : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨t1, t2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard
  refine ⟨t1, t2, hne, ?_⟩
  have hv := congrArg Fin.val heq
  dsimp only [enc] at hv
  have hpos1 := foldr_enc_pos (g t1)
  have hpos2 := foldr_enc_pos (g t2)
  have hfeq : (g t1).foldr (fun b acc => 2 * acc + cond b 1 0) 1 =
      (g t2).foldr (fun b acc => 2 * acc + cond b 1 0) 1 := by omega
  exact foldr_enc_inj hfeq

def H1 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2 * w) = 0 then wires.getLastD false else false
  ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧ 32 * 2 ^ r ≤ 2 ^ n ∧
    ∃ F : (Fin ((n + 1) ^ 3 + 4) → Bool) → List Bool, Function.Injective F ∧
      ∀ t, (F t).length = 2 ^ r ∧
        ∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = ((F t)[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false

def H2 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2 * j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2 * w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2 * w * g)]?).getD false
      let b := (wires[read (2 * w * g + w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2 * w) = 0 then wires.getLastD false else false
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k : ℕ),
    4 ≤ k → IsPolyTime init → IsPolyTime step →
    let scan := fun (n : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate n false))
    (∀ n t, t.length ≤ 2 ^ n → (scan n t).length ≤ (n + 1) ^ k + k) →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r + r ≤ n ∧
      ∃ x y : List Bool, x.length = 2 ^ r ∧ y.length = 2 ^ r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r + 1) * n ^ 3 ∧ ∀ a : List Bool, a.length = r →
          eval (c, a) = (x[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false) ∧
        let pad := List.replicate (31 * 2 ^ r) false
        scan n (pad ++ x) = scan n (pad ++ y)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1.H2]
  intro init step k hk2 hinit hstep hbound N
  by_cases hk4 : 4 ≤ k
  · exact h2 init step k hk4 hinit hstep hbound N
  · have hk3 : k ≤ 3 := by omega
    obtain ⟨n, r, hnN, hrr, h32, F, hFinj, hFprop⟩ := h1 N
    let pad := List.replicate (31 * 2 ^ r) false
    let scan := fun (m : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s, b)) (init (List.replicate m false))
    have hscan_len : ∀ t : Fin ((n + 1) ^ 3 + 4) → Bool,
        (scan n (pad ++ F t)).length ≤ (n + 1) ^ 3 + 3 := by
      intro t
      have hlen : (pad ++ F t).length ≤ 2 ^ n := by
        simp only [pad, List.length_append, List.length_replicate, (hFprop t).1]
        omega
      have hb := hbound n (pad ++ F t) hlen
      have hpow : (n + 1) ^ k ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) hk3
      dsimp only [scan]
      omega
    obtain ⟨t1, t2, hne, hcoll⟩ :=
      exists_collision_of_len_le (M := (n + 1) ^ 3 + 3) (fun t => scan n (pad ++ F t)) hscan_len
    exact ⟨n, r, hnN, hrr, F t1, F t2, (hFprop t1).1, (hFprop t2).1,
      fun h => hne (hFinj h), (hFprop t1).2, hcoll⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R1_H2_R1
