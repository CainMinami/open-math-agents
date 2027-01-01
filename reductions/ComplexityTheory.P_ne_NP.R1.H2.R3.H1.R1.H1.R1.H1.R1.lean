import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
# Goldreich-Levin (STOC 1989) Hard-Core Bit Theorem reduction (`R1.H2.R3.H1.R1.H1.R1.H1.R1`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1.H1` (existence of a length-preserving
injective poly-time function `f` with a hard-core bit `bit` against non-uniform poly-time
predictors with `n + 2` advice bits at accuracy `< 1/2 + 1/(2(n+1))`) to three obligations:
- `H1`: existence of a plain length-preserving injective average-case one-way permutation `g`
  against non-uniform poly-time inverters with `(m + 2)^3` advice bits at success rate
  `< 1/(8(m+1))` (no hard-core predicate required).
- `H2`: polynomial-time closure of the Goldreich-Levin padded map
  `z ↦ innerProd (z.take m) (z.drop m) :: (g (z.take m) ++ z.drop m)`.
- `H3`: polynomial-time closure of the Goldreich-Levin pairwise-independent subset-sum
  list-decoding inverter `glInv P g`.

Inline inside `theorem main`, we formalize the full Rackoff / Goldreich-Levin (1989) proof:
1. Averaging over `x ∈ {0,1}^m` yields `≥ ε` fraction of good inputs `x` with predictor
   advantage `≥ ε/2`, where `ε = 1/(2(2m+1))`.
2. For `k = Nat.log 2 (2m(4m+2)^2 + 1) + 1`, the `L = 2^k - 1` nonempty subset sums of `k`
   uniform basis vectors `V : Fin k → (Fin m → Bool)` have uniform marginals and exact
   pairwise independence (proved via involution shifts on `Fin m → Bool`).
3. Chebyshev's inequality + union bound over `i : Fin m` shows that for every good `x`, at least
   half of all `V` reconstruct `x` bit-by-bit at the true guess `σ^*(x, V) j = ⟪x, V j⟫`.
4. Injectivity of `g` guarantees that `glInv P g (g x, V_flat ++ r)` outputs `x` whenever
   candidate `σ^*(x, V)` equals `x`, and averaging over `(x, V)` yields deterministic advice
   `adv = V₀_flat ++ r` of length `≤ (m + 2)^3` inverting `g` on `≥ ε/2 > 1/(8(m+1))` of inputs.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1_H1_R1

open ComplexityTheory Finset
open scoped BigOperators

/-- Bitwise inner product modulo 2 of two bitstrings. -/
private def glInnerProd (a b : List Bool) : Bool :=
  (List.zipWith (fun x y => x && y) a b).foldr xor false

/-- Goldreich-Levin padded permutation `f(x || s) = g(x) || s`. -/
private def glF (g : List Bool → List Bool) (z : List Bool) : List Bool :=
  let m := z.length / 2
  g (z.take m) ++ z.drop m

/-- Goldreich-Levin hard-core predicate `bit(x || s) = ⟪x, s⟫`. -/
private def glBit (z : List Bool) : Bool :=
  let m := z.length / 2
  glInnerProd (z.take m) (z.drop m)

/-- Bit-count parameter `k(m) = ⌊log₂(2m(4m+2)^2 + 1)⌋ + 1` so `2^k - 1 ≥ 2m(4m+2)^2 + 1`. -/
private def glK (m : ℕ) : ℕ :=
  Nat.log 2 (2 * m * (4 * m + 2) ^ 2 + 1) + 1

/-- XOR of the subset of `k` advice vectors (packed as the first `k * m` bits of `adv`)
selected by the bits of `a`. -/
private def glSubsetSum (adv : List Bool) (k m a : ℕ) : List Bool :=
  (List.range m).map fun idx =>
    ((List.range k).filter fun j => a.testBit j).foldr
      (fun j acc => xor (adv[j * m + idx]?.getD false) acc) false

/-- Flip coordinate `i` of bitstring `s`. -/
private def glFlipBit (s : List Bool) (i : ℕ) : List Bool :=
  (List.range s.length).map fun idx =>
    if idx = i then !(s[idx]?.getD false) else s[idx]?.getD false

/-- Parity of the intersection of the bitmasks `σ` and `a` on `{0, ..., k - 1}`. -/
private def glPopParity (k σ a : ℕ) : Bool :=
  ((List.range k).filter fun j => σ.testBit j && a.testBit j).foldr
    (fun _ acc => !acc) false

/-- Candidate preimage produced by majority vote over `L` subset sums for guess `σ`. -/
private def glCand (P : List Bool × List Bool → Bool) (y adv : List Bool) (k m L σ : ℕ) : List Bool :=
  let r := adv.drop (k * m)
  (List.range m).map fun i =>
    let ones := (((List.range L).map (· + 1)).filter fun a =>
      xor (P (y ++ glFlipBit (glSubsetSum adv k m a) i, r)) (glPopParity k σ a)).length
    decide (L < 2 * ones)

/-- Goldreich-Levin list-decoding inverter: scans all `σ < 2^k` and returns the first
candidate `x̂` satisfying `g x̂ = y`. -/
private def glInv (P : List Bool × List Bool → Bool) (g : List Bool → List Bool)
    (p : List Bool × List Bool) : List Bool :=
  let y := p.1
  let adv := p.2
  let m := y.length
  let k := glK m
  let N := 2 ^ k
  let L := N - 1
  let hits := (List.range N).filter fun σ => decide (g (glCand P y adv k m L σ) = y)
  match hits with
  | σ :: _ => glCand P y adv k m L σ
  | [] => []

/- ### Section 1: Basic properties of `glF`, `glBit`, and `glK` -/

private lemma glF_length (g : List Bool → List Bool)
    (hlen : ∀ x, (g x).length = x.length) (z : List Bool) :
    (glF g z).length = z.length := by
  unfold glF
  simp only [List.length_append, hlen, List.length_take, List.length_drop]
  omega

private lemma glF_injective (g : List Bool → List Bool)
    (hinj : Function.Injective g) (hlen : ∀ x, (g x).length = x.length) :
    Function.Injective (glF g) := by
  intro z₁ z₂ h
  have hlen_eq : z₁.length = z₂.length := by
    have := congrArg List.length h
    rwa [glF_length g hlen, glF_length g hlen] at this
  unfold glF at h
  dsimp only at h
  rw [hlen_eq] at h
  have hleft_len : (g (z₁.take (z₂.length / 2))).length = (g (z₂.take (z₂.length / 2))).length := by
    rw [hlen, hlen, List.length_take, List.length_take, hlen_eq]
  obtain ⟨htake, hdrop⟩ := List.append_inj h hleft_len
  have htake' : z₁.take (z₂.length / 2) = z₂.take (z₂.length / 2) := hinj htake
  set mid := z₂.length / 2
  rw [← List.take_append_drop mid z₁, ← List.take_append_drop mid z₂, htake', hdrop]

private lemma glK_le (m : ℕ) (hm : 1 ≤ m) : glK m ≤ m + 8 := by
  unfold glK
  have hlt : 2 * m * (4 * m + 2) ^ 2 + 1 < 2 ^ (m + 8) := by
    have hge9 : ∀ t : ℕ, 9 ≤ t → 2 * t * (4 * t + 2) ^ 2 + 1 < 2 ^ (t + 8) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht9 : t < 9
        · have : t = 8 := by omega
          subst this; decide
        · have hih := ih (by omega)
          have hpow : 2 ^ (t + 1 + 8) = 2 * 2 ^ (t + 8) := by
            rw [show t + 1 + 8 = (t + 8) + 1 by omega, pow_succ']
          rw [hpow]
          have hstep : 2 * (t + 1) * (4 * (t + 1) + 2) ^ 2 + 1 ≤
              2 * (2 * t * (4 * t + 2) ^ 2 + 1) := by
            nlinarith
          omega
    by_cases h9 : 9 ≤ m
    · exact hge9 m h9
    · interval_cases m <;> decide
  have hlog : Nat.log 2 (2 * m * (4 * m + 2) ^ 2 + 1) < m + 8 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt
  omega

private lemma glK_pow_ge (m : ℕ) :
    2 * m * (4 * m + 2) ^ 2 + 1 < 2 ^ (glK m) := by
  unfold glK
  exact Nat.lt_pow_succ_log_self (by norm_num) _

private lemma glK_adv_bound (m : ℕ) (hm : 1 ≤ m) (rlen : ℕ) (hr : rlen ≤ 2 * m + 2) :
    glK m * m + rlen ≤ (m + 2) ^ 3 := by
  have hk := glK_le m hm
  have h1 : glK m * m ≤ (m + 8) * m := Nat.mul_le_mul_right m hk
  have hexp : (m + 2) ^ 3 = m * m * m + 6 * m * m + 12 * m + 8 := by ring
  nlinarith

/- ### Section 2: XOR-fold & inner product algebra -/

private def xorFold (L : List ℕ) (f : ℕ → Bool) : Bool :=
  L.foldr (fun j acc => xor (f j) acc) false

private lemma xorFold_ext (L : List ℕ) (f g : ℕ → Bool) (h : ∀ j ∈ L, f j = g j) :
    xorFold L f = xorFold L g := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    change xor (f a) (xorFold tl f) = xor (g a) (xorFold tl g)
    rw [h a (by simp), ih (fun j hj => h j (by simp [hj]))]

private lemma xorFold_update_not_mem (L : List ℕ) (f : ℕ → Bool) (j₀ : ℕ) (w : Bool)
    (hj : j₀ ∉ L) :
    xorFold L (Function.update f j₀ w) = xorFold L f := by
  refine xorFold_ext L _ _ (fun j hmem => ?_)
  have hne : j ≠ j₀ := fun heq => hj (heq ▸ hmem)
  exact Function.update_of_ne hne w f

private lemma xorFold_update_mem_nodup (L : List ℕ) (hnodup : L.Nodup) (f : ℕ → Bool)
    (j₀ : ℕ) (w : Bool) (hj : j₀ ∈ L) :
    xorFold L (Function.update f j₀ w) = xor w (xorFold L (Function.update f j₀ false)) := by
  induction L with
  | nil => simp at hj
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not_mem, htl_nodup⟩
    simp only [xorFold, List.foldr_cons]
    by_cases hja : j₀ = a
    · subst hja
      have htl1 : xorFold tl (Function.update f j₀ w) = xorFold tl f :=
        xorFold_update_not_mem tl f j₀ w ha_not_mem
      have htl2 : xorFold tl (Function.update f j₀ false) = xorFold tl f :=
        xorFold_update_not_mem tl f j₀ false ha_not_mem
      change xor (Function.update f j₀ w j₀) (xorFold tl (Function.update f j₀ w)) =
        xor w (xor (Function.update f j₀ false j₀) (xorFold tl (Function.update f j₀ false)))
      rw [Function.update_self, Function.update_self, htl1, htl2, Bool.false_xor]
    · have hj_tl : j₀ ∈ tl := by
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact absurd rfl hja
        · exact hmem
      have hih := ih htl_nodup hj_tl
      change xor (Function.update f j₀ w a) (xorFold tl (Function.update f j₀ w)) =
        xor w (xor (Function.update f j₀ false a) (xorFold tl (Function.update f j₀ false)))
      have hne : a ≠ j₀ := Ne.symm hja
      rw [Function.update_of_ne hne, Function.update_of_ne hne, hih]
      cases f a <;> cases w <;> cases xorFold tl (Function.update f j₀ false) <;> rfl

private def vecIp {m : ℕ} (x s : Fin m → Bool) : Bool :=
  (List.finRange m).foldr (fun i acc => xor (x i && s i) acc) false

private lemma glInnerProd_ofFn {m : ℕ} (x s : Fin m → Bool) :
    glInnerProd (List.ofFn x) (List.ofFn s) = vecIp x s := by
  unfold glInnerProd vecIp
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.foldr_cons,
        List.finRange_succ, List.foldr_cons, List.foldr_map]
    exact congrArg (xor (x 0 && s 0)) (ih (fun i => x i.succ) (fun i => s i.succ))

private lemma vecIp_xor_right {m : ℕ} (x s₁ s₂ : Fin m → Bool) :
    vecIp x (fun i => xor (s₁ i) (s₂ i)) = xor (vecIp x s₁) (vecIp x s₂) := by
  unfold vecIp
  have hgen : ∀ L : List (Fin m),
      L.foldr (fun i acc => xor (x i && xor (s₁ i) (s₂ i)) acc) false =
        xor (L.foldr (fun i acc => xor (x i && s₁ i) acc) false)
            (L.foldr (fun i acc => xor (x i && s₂ i) acc) false) := by
    intro L
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldr_cons, ih]
      cases x a <;> cases s₁ a <;> cases s₂ a <;>
        cases (tl.foldr (fun i acc => xor (x i && s₁ i) acc) false) <;>
        cases (tl.foldr (fun i acc => xor (x i && s₂ i) acc) false) <;> rfl
  exact hgen (List.finRange m)

private lemma vecIp_zero_right {m : ℕ} (x : Fin m → Bool) :
    vecIp x (fun _ => false) = false := by
  unfold vecIp
  have hgen : ∀ L : List (Fin m),
      L.foldr (fun i acc => xor (x i && false) acc) false = false := by
    intro L
    induction L with
    | nil => rfl
    | cons a tl _ => simp
  exact hgen (List.finRange m)

private lemma vecIp_basis {m : ℕ} (x : Fin m → Bool) (i₀ : Fin m) :
    vecIp x (fun j => decide (j = i₀)) = x i₀ := by
  unfold vecIp
  have hnot : ∀ (L : List (Fin m)), i₀ ∉ L →
      L.foldr (fun j acc => xor (x j && decide (j = i₀)) acc) false = false := by
    intro L hni
    induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldr_cons]
      have hne : a ≠ i₀ := fun heq => hni (heq ▸ by simp)
      rw [decide_eq_false hne, Bool.and_false, Bool.false_xor, ih (fun hm => hni (by simp [hm]))]
  have hmem : ∀ (L : List (Fin m)), L.Nodup → i₀ ∈ L →
      L.foldr (fun j acc => xor (x j && decide (j = i₀)) acc) false = x i₀ := by
    intro L hnd hm
    induction L with
    | nil => simp at hm
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      by_cases hia : a = i₀
      · subst hia
        simp [hnot tl hnd.1]
      · have htl : i₀ ∈ tl := by
          rcases List.mem_cons.mp hm with rfl | h'
          · exact absurd rfl hia
          · exact h'
        rw [decide_eq_false hia, Bool.and_false, Bool.false_xor, ih hnd.2 htl]
  exact hmem (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i₀)

private def subVec {k m : ℕ} (V : Fin k → Fin m → Bool) (a : ℕ) : Fin m → Bool :=
  fun idx =>
    xorFold ((List.range k).filter fun j => a.testBit j)
      (fun j => if h : j < k then V ⟨j, h⟩ idx else false)

private def subBit {k : ℕ} (σ : Fin k → Bool) (a : ℕ) : Bool :=
  xorFold ((List.range k).filter fun j => a.testBit j)
    (fun j => if h : j < k then σ ⟨j, h⟩ else false)

private lemma vecIp_subVec {k m : ℕ} (x : Fin m → Bool) (V : Fin k → Fin m → Bool) (a : ℕ) :
    vecIp x (subVec V a) = subBit (fun j => vecIp x (V j)) a := by
  unfold subVec subBit
  have hgen : ∀ L : List ℕ,
      vecIp x (fun idx => xorFold L (fun j => if h : j < k then V ⟨j, h⟩ idx else false)) =
        xorFold L (fun j => if h : j < k then vecIp x (V ⟨j, h⟩) else false) := by
    intro L
    induction L with
    | nil => exact vecIp_zero_right x
    | cons j tl ih =>
      change vecIp x (fun idx => xor (if h : j < k then V ⟨j, h⟩ idx else false)
          (xorFold tl (fun u => if h : u < k then V ⟨u, h⟩ idx else false))) =
        xor (if h : j < k then vecIp x (V ⟨j, h⟩) else false)
          (xorFold tl (fun u => if h : u < k then vecIp x (V ⟨u, h⟩) else false))
      rw [vecIp_xor_right, ih]
      by_cases hjk : j < k
      · simp [hjk]
      · simp [hjk, vecIp_zero_right]
  exact hgen ((List.range k).filter fun j => a.testBit j)

/- ### Section 3: Encoding `V` and `σ` into `adv` and `ℕ` -/

private def packV {k m : ℕ} (V : Fin k → Fin m → Bool) : List Bool :=
  (List.range k).flatMap fun j => if h : j < k then List.ofFn (V ⟨j, h⟩) else []

private lemma packV_length {k m : ℕ} (V : Fin k → Fin m → Bool) :
    (packV V).length = k * m := by
  unfold packV
  have hgen : ∀ t : ℕ, t ≤ k →
      ((List.range t).flatMap fun j => if h : j < k then List.ofFn (V ⟨j, h⟩) else []).length =
        t * m := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
          List.flatMap_singleton]
      have htk : t < k := by omega
      simp only [dif_pos htk, List.length_ofFn]
      ring
  exact hgen k le_rfl

private lemma packV_getElem? {k m : ℕ} (V : Fin k → Fin m → Bool) (r : List Bool)
    (j : ℕ) (hj : j < k) (idx : ℕ) (hidx : idx < m) :
    (packV V ++ r)[j * m + idx]?.getD false = V ⟨j, hj⟩ ⟨idx, hidx⟩ := by
  have hsplit : List.range k = List.range j ++ [j] ++ (List.range (k - j - 1)).map (· + (j + 1)) := by
    refine List.ext_getElem (by simp; omega) (fun t h1 h2 => ?_)
    simp only [List.getElem_range]
    by_cases htj : t < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [htj]),
          List.getElem_range]
    · by_cases hteq : t = j
      · subst hteq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton,
          List.getElem_map, List.getElem_range]
        omega
  have hpref_len :
      ((List.range j).flatMap fun t => if h : t < k then List.ofFn (V ⟨t, h⟩) else []).length =
        j * m := by
    have hgen : ∀ t : ℕ, t ≤ k →
        ((List.range t).flatMap fun u => if h : u < k then List.ofFn (V ⟨u, h⟩) else []).length =
          t * m := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
            List.flatMap_singleton]
        have htk : t < k := by omega
        simp only [dif_pos htk, List.length_ofFn]
        ring
    exact hgen j (by omega)
  unfold packV
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, dif_pos hj,
      List.append_assoc, List.append_assoc]
  set pref := (List.range j).flatMap fun t => if h : t < k then List.ofFn (V ⟨t, h⟩) else []
  set suf := ((List.range (k - j - 1)).map (· + (j + 1))).flatMap
    (fun t => if h : t < k then List.ofFn (V ⟨t, h⟩) else []) ++ r
  have hidx_eq : j * m + idx = pref.length + idx := by rw [hpref_len]
  rw [hidx_eq, List.getElem?_append_right (by omega)]
  have hsub : pref.length + idx - pref.length = idx := by omega
  rw [hsub, List.getElem?_append_left (by simp [hidx]), List.getElem?_ofFn]
  simp [hidx]

private lemma glSubsetSum_packV {k m : ℕ} (V : Fin k → Fin m → Bool) (r : List Bool) (a : ℕ) :
    glSubsetSum (packV V ++ r) k m a = List.ofFn (subVec V a) := by
  unfold glSubsetSum
  refine List.ext_getElem (by simp) (fun idx h1 h2 => ?_)
  have hidx : idx < m := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  unfold subVec
  refine xorFold_ext _ _ _ (fun j hj => ?_)
  have hjk : j < k := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only [dif_pos hjk]
  exact packV_getElem? V r j hjk idx hidx

private lemma glFlipBit_ofFn {m : ℕ} (v : Fin m → Bool) (i : Fin m) :
    glFlipBit (List.ofFn v) i.val = List.ofFn (fun idx : Fin m => xor (v idx) (decide (idx = i))) := by
  unfold glFlipBit
  refine List.ext_getElem (by simp) (fun idx h1 h2 => ?_)
  have hidx : idx < m := by simpa using h2
  simp only [List.length_ofFn, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getElem?_ofFn, dif_pos hidx, Option.getD_some]
  by_cases heq : idx = i.val
  · have hfin : (⟨idx, hidx⟩ : Fin m) = i := Fin.ext heq
    simp [heq]
  · have hfin : (⟨idx, hidx⟩ : Fin m) ≠ i := fun h => heq (congrArg Fin.val h)
    simp [heq, hfin]

private def encodeSigma {k : ℕ} (σ : Fin k → Bool) : ℕ :=
  (List.finRange k).foldr (fun j acc => (if σ j then 2 ^ j.val else 0) + acc) 0

private lemma encodeSigma_lt {k : ℕ} (σ : Fin k → Bool) :
    encodeSigma σ < 2 ^ k := by
  unfold encodeSigma
  have hgen : ∀ (t : ℕ) (f : Fin t → Bool),
      (List.finRange t).foldr (fun j acc => (if f j then 2 ^ j.val else 0) + acc) 0 < 2 ^ t := by
    intro t
    induction t with
    | zero => intro f; simp
    | succ t ih =>
      intro f
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      have hsub : (List.finRange t).foldr
          (fun j acc => (if f j.succ then 2 ^ j.succ.val else 0) + acc) 0 =
          2 * (List.finRange t).foldr
            (fun j acc => (if f j.succ then 2 ^ j.val else 0) + acc) 0 := by
        have hmul : ∀ L : List (Fin t),
            L.foldr (fun j acc => (if f j.succ then 2 ^ j.succ.val else 0) + acc) 0 =
            2 * L.foldr (fun j acc => (if f j.succ then 2 ^ j.val else 0) + acc) 0 := by
          intro L
          induction L with
          | nil => simp
          | cons a tl ihl =>
            rw [List.foldr_cons, List.foldr_cons, ihl, Fin.val_succ, pow_succ']
            split_ifs <;> ring
        exact hmul (List.finRange t)
      rw [hsub]
      have hih := ih (fun j => f j.succ)
      rw [pow_succ']
      simp only [Fin.val_zero, pow_zero]
      split_ifs <;> omega
  exact hgen k σ

private lemma encodeSigma_testBit {k : ℕ} (σ : Fin k → Bool) (j : ℕ) (hj : j < k) :
    (encodeSigma σ).testBit j = σ ⟨j, hj⟩ := by
  unfold encodeSigma
  have hgen : ∀ (t : ℕ) (f : Fin t → Bool) (i : ℕ) (hi : i < t),
      ((List.finRange t).foldr (fun u acc => (if f u then 2 ^ u.val else 0) + acc) 0).testBit i =
        f ⟨i, hi⟩ := by
    intro t
    induction t with
    | zero => intro f i hi; omega
    | succ t ih =>
      intro f i hi
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      have hsub : (List.finRange t).foldr
          (fun u acc => (if f u.succ then 2 ^ u.succ.val else 0) + acc) 0 =
          2 * (List.finRange t).foldr
            (fun u acc => (if f u.succ then 2 ^ u.val else 0) + acc) 0 := by
        have hmul : ∀ L : List (Fin t),
            L.foldr (fun u acc => (if f u.succ then 2 ^ u.succ.val else 0) + acc) 0 =
            2 * L.foldr (fun u acc => (if f u.succ then 2 ^ u.val else 0) + acc) 0 := by
          intro L
          induction L with
          | nil => simp
          | cons a tl ihl =>
            rw [List.foldr_cons, List.foldr_cons, ihl, Fin.val_succ, pow_succ']
            split_ifs <;> ring
        exact hmul (List.finRange t)
      rw [hsub]
      set S := (List.finRange t).foldr (fun u acc => (if f u.succ then 2 ^ u.val else 0) + acc) 0
      cases i with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
        cases h0 : f 0
        · simp [h0, Nat.mul_mod_right]
        · simp [h0]
      | succ i =>
        rw [Nat.testBit_succ]
        have hdiv : ((if f 0 then 2 ^ (0 : Fin (t + 1)).val else 0) + 2 * S) / 2 = S := by
          simp only [Fin.val_zero, pow_zero]
          split_ifs <;> omega
        rw [hdiv]
        exact ih (fun u => f u.succ) i (by omega)
  exact hgen k σ j hj

private lemma glPopParity_encodeSigma {k : ℕ} (σ : Fin k → Bool) (a : ℕ) :
    glPopParity k (encodeSigma σ) a = subBit σ a := by
  unfold glPopParity subBit xorFold
  have hgen : ∀ L : List ℕ, (∀ j ∈ L, j < k) →
      (L.filter fun j => (encodeSigma σ).testBit j && a.testBit j).foldr
        (fun _ acc => !acc) false =
      (L.filter fun j => a.testBit j).foldr
        (fun j acc => xor (if h : j < k then σ ⟨j, h⟩ else false) acc) false := by
    intro L hL
    induction L with
    | nil => rfl
    | cons j tl ih =>
      have hjk : j < k := hL j (by simp)
      have htl : ∀ u ∈ tl, u < k := fun u hu => hL u (by simp [hu])
      have htb := encodeSigma_testBit σ j hjk
      simp only [List.filter_cons, htb]
      cases h1 : σ ⟨j, hjk⟩ <;> cases h2 : a.testBit j <;>
        simp [dif_pos hjk, h1, ih htl]
  exact hgen (List.range k) (fun j hj => List.mem_range.mp hj)

/- ### Section 4: Uniform marginals & pairwise independence of `subVec V a` -/

private lemma sum_xor_shift {m : ℕ} (c : Fin m → Bool) (F : (Fin m → Bool) → ℚ) :
    ∑ w : Fin m → Bool, F (fun idx => xor (w idx) (c idx)) = ∑ s : Fin m → Bool, F s := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    Function.Involutive.toPerm (fun w idx => xor (w idx) (c idx)) (by
      intro w; funext idx; simp)
  exact Equiv.sum_comp e F

private lemma sum_eq_avg_update {k m : ℕ} (j₀ : Fin k) (G : (Fin k → Fin m → Bool) → ℚ) :
    ((2 ^ m : ℕ) : ℚ) * ∑ V : Fin k → Fin m → Bool, G V =
      ∑ V : Fin k → Fin m → Bool, ∑ w : Fin m → Bool, G (Function.update V j₀ w) := by
  have hcard : ((2 ^ m : ℕ) : ℚ) = (Fintype.card (Fin m → Bool) : ℚ) := by simp
  have hinner : ∀ V : Fin k → Fin m → Bool,
      ∑ w : Fin m → Bool, G (Function.update V j₀ w) =
      ∑ w : Fin m → Bool, G (Function.update V j₀ (fun idx => xor (V j₀ idx) (w idx))) := by
    intro V
    have h := sum_xor_shift (V j₀) (fun s => G (Function.update V j₀ s))
    rw [← h]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1; funext j
    by_cases hjj : j = j₀
    · subst hjj; simp only [Function.update_self]; funext idx; exact Bool.xor_comm _ _
    · simp [Function.update_of_ne hjj]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have houter : ∀ w : Fin m → Bool,
      ∑ V : Fin k → Fin m → Bool, G (Function.update V j₀ (fun idx => xor (V j₀ idx) (w idx))) =
      ∑ V : Fin k → Fin m → Bool, G V := by
    intro w
    let e : (Fin k → Fin m → Bool) ≃ (Fin k → Fin m → Bool) :=
      Function.Involutive.toPerm
        (fun V => Function.update V j₀ (fun idx => xor (V j₀ idx) (w idx))) (by
          intro V; funext j
          by_cases hjj : j = j₀
          · subst hjj
            simp only [Function.update_self]
            funext idx
            simp
          · simp [Function.update_of_ne hjj])
    exact Equiv.sum_comp e G
  simp_rw [houter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

private lemma exists_bit_true {k a : ℕ} (ha0 : 0 < a) (halt : a < 2 ^ k) :
    ∃ j : Fin k, a.testBit j.val = true := by
  by_contra hnone
  push Not at hnone
  have ha_eq : a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hik : i < k
    · exact Bool.eq_false_iff.mpr (hnone ⟨i, hik⟩)
    · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le halt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  omega

private lemma exists_diff_bit {k a b : ℕ} (hne : a ≠ b) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (∃ j : Fin k, a.testBit j.val = true ∧ b.testBit j.val = false) ∨
    (∃ j : Fin k, b.testBit j.val = true ∧ a.testBit j.val = false) := by
  by_contra hnone
  push Not at hnone
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hik : i < k
  · have h1 := hnone.1 ⟨i, hik⟩
    have h2 := hnone.2 ⟨i, hik⟩
    cases ha' : a.testBit i <;> cases hb' : b.testBit i
    · rfl
    · exact absurd ha' (h2 hb')
    · exact absurd hb' (h1 ha')
    · rfl
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private lemma subVec_update_true {k m : ℕ} (V : Fin k → Fin m → Bool) (a : ℕ)
    (j₀ : Fin k) (hbit : a.testBit j₀.val = true) (w : Fin m → Bool) :
    subVec (Function.update V j₀ w) a =
      fun idx => xor (w idx) (subVec (Function.update V j₀ (fun _ => false)) a idx) := by
  funext idx
  unfold subVec
  have hnodup : ((List.range k).filter fun j => a.testBit j).Nodup :=
    List.nodup_range.filter _
  have hmem : j₀.val ∈ (List.range k).filter fun j => a.testBit j := by
    simp [List.mem_filter, List.mem_range, j₀.isLt, hbit]
  have hf1 : ∀ j ∈ (List.range k).filter fun j => a.testBit j,
      (if h : j < k then Function.update V j₀ w ⟨j, h⟩ idx else false) =
      Function.update (fun j => if h : j < k then V ⟨j, h⟩ idx else false) j₀.val (w idx) j := by
    intro j hj
    have hjk : j < k := List.mem_range.mp (List.mem_filter.mp hj).1
    by_cases hjj : j = j₀.val
    · simp [hjj]
    · have hfin : (⟨j, hjk⟩ : Fin k) ≠ j₀ := fun h => hjj (congrArg Fin.val h)
      simp [dif_pos hjk, Function.update_of_ne hfin, Function.update_of_ne hjj]
  have hf2 : ∀ j ∈ (List.range k).filter fun j => a.testBit j,
      (if h : j < k then Function.update V j₀ (fun _ => false) ⟨j, h⟩ idx else false) =
      Function.update (fun j => if h : j < k then V ⟨j, h⟩ idx else false) j₀.val false j := by
    intro j hj
    have hjk : j < k := List.mem_range.mp (List.mem_filter.mp hj).1
    by_cases hjj : j = j₀.val
    · simp [hjj]
    · have hfin : (⟨j, hjk⟩ : Fin k) ≠ j₀ := fun h => hjj (congrArg Fin.val h)
      simp [dif_pos hjk, Function.update_of_ne hfin, Function.update_of_ne hjj]
  rw [xorFold_ext _ _ _ hf1, xorFold_ext _ _ _ hf2]
  exact xorFold_update_mem_nodup _ hnodup _ j₀.val (w idx) hmem

private lemma subVec_update_false {k m : ℕ} (V : Fin k → Fin m → Bool) (b : ℕ)
    (j₀ : Fin k) (hbit : b.testBit j₀.val = false) (w : Fin m → Bool) :
    subVec (Function.update V j₀ w) b = subVec V b := by
  funext idx
  unfold subVec
  refine xorFold_ext _ _ _ (fun j hj => ?_)
  have hjk : j < k := List.mem_range.mp (List.mem_filter.mp hj).1
  have htb : b.testBit j = true := (List.mem_filter.mp hj).2
  have hne : (⟨j, hjk⟩ : Fin k) ≠ j₀ := by
    intro heq
    have : j = j₀.val := congrArg Fin.val heq
    rw [this, hbit] at htb
    exact Bool.false_ne_true htb
  simp [dif_pos hjk, Function.update_of_ne hne]

private lemma subVec_uniform {k m : ℕ} {a : ℕ} (ha0 : 0 < a) (halt : a < 2 ^ k)
    (e : Fin m → Bool) (F : (Fin m → Bool) → ℚ) :
    ((2 ^ m : ℕ) : ℚ) * ∑ V : Fin k → Fin m → Bool,
      F (fun idx => xor (subVec V a idx) (e idx)) =
    ((2 ^ (k * m) : ℕ) : ℚ) * ∑ s : Fin m → Bool, F s := by
  obtain ⟨j₀, hj₀⟩ := exists_bit_true ha0 halt
  rw [sum_eq_avg_update j₀]
  have hinner : ∀ V : Fin k → Fin m → Bool,
      ∑ w : Fin m → Bool, F (fun idx => xor (subVec (Function.update V j₀ w) a idx) (e idx)) =
      ∑ s : Fin m → Bool, F s := by
    intro V
    let c : Fin m → Bool := fun idx =>
      xor (subVec (Function.update V j₀ (fun _ => false)) a idx) (e idx)
    have hshift : ∀ w : Fin m → Bool,
        (fun idx => xor (subVec (Function.update V j₀ w) a idx) (e idx)) =
        (fun idx => xor (w idx) (c idx)) := by
      intro w
      rw [subVec_update_true V a j₀ hj₀ w]
      funext idx
      exact Bool.xor_assoc _ _ _
    simp_rw [hshift]
    exact sum_xor_shift c F
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin k → Fin m → Bool) : ℚ) = ((2 ^ (k * m) : ℕ) : ℚ) := by
    simp [← pow_mul, mul_comm]
  rw [hcard]

private lemma subVec_pairwise {k m : ℕ} {a b : ℕ}
    (ha0 : 0 < a) (halt : a < 2 ^ k) (hb0 : 0 < b) (hblt : b < 2 ^ k) (hne : a ≠ b)
    (e : Fin m → Bool) (F₁ F₂ : (Fin m → Bool) → ℚ) :
    ((2 ^ m : ℕ) : ℚ) * ((2 ^ m : ℕ) : ℚ) *
      ∑ V : Fin k → Fin m → Bool,
        F₁ (fun idx => xor (subVec V a idx) (e idx)) *
        F₂ (fun idx => xor (subVec V b idx) (e idx)) =
    ((2 ^ (k * m) : ℕ) : ℚ) * (∑ s : Fin m → Bool, F₁ s) * (∑ s : Fin m → Bool, F₂ s) := by
  have hstep : ∀ {a' b' : ℕ} (ha' : a' < 2 ^ k) (hb'0 : 0 < b') (hb' : b' < 2 ^ k)
      (j₁ : Fin k) (h1a : a'.testBit j₁.val = true) (h1b : b'.testBit j₁.val = false)
      (G₁ G₂ : (Fin m → Bool) → ℚ),
      ((2 ^ m : ℕ) : ℚ) * ((2 ^ m : ℕ) : ℚ) *
        ∑ V : Fin k → Fin m → Bool,
          G₁ (fun idx => xor (subVec V a' idx) (e idx)) *
          G₂ (fun idx => xor (subVec V b' idx) (e idx)) =
      ((2 ^ (k * m) : ℕ) : ℚ) * (∑ s : Fin m → Bool, G₁ s) * (∑ s : Fin m → Bool, G₂ s) := by
    intro a' b' _ hb'0 hb' j₁ h1a h1b G₁ G₂
    rw [mul_assoc, sum_eq_avg_update j₁]
    have hinner : ∀ V : Fin k → Fin m → Bool,
        ∑ w : Fin m → Bool,
          G₁ (fun idx => xor (subVec (Function.update V j₁ w) a' idx) (e idx)) *
          G₂ (fun idx => xor (subVec (Function.update V j₁ w) b' idx) (e idx)) =
        (∑ s : Fin m → Bool, G₁ s) * G₂ (fun idx => xor (subVec V b' idx) (e idx)) := by
      intro V
      let c : Fin m → Bool := fun idx =>
        xor (subVec (Function.update V j₁ (fun _ => false)) a' idx) (e idx)
      have hterm : ∀ w : Fin m → Bool,
          G₁ (fun idx => xor (subVec (Function.update V j₁ w) a' idx) (e idx)) *
          G₂ (fun idx => xor (subVec (Function.update V j₁ w) b' idx) (e idx)) =
          G₁ (fun idx => xor (w idx) (c idx)) * G₂ (fun idx => xor (subVec V b' idx) (e idx)) := by
        intro w
        rw [subVec_update_true V a' j₁ h1a w, subVec_update_false V b' j₁ h1b w]
        congr 2; funext idx; exact Bool.xor_assoc _ _ _
      simp_rw [hterm, ← Finset.sum_mul, sum_xor_shift c G₁]
    simp_rw [hinner, ← Finset.mul_sum]
    have hu := subVec_uniform hb'0 hb' e G₂
    calc
      ((2 ^ m : ℕ) : ℚ) * ((∑ s : Fin m → Bool, G₁ s) *
          ∑ V : Fin k → Fin m → Bool, G₂ (fun idx => xor (subVec V b' idx) (e idx)))
          = (∑ s : Fin m → Bool, G₁ s) * (((2 ^ m : ℕ) : ℚ) *
              ∑ V : Fin k → Fin m → Bool, G₂ (fun idx => xor (subVec V b' idx) (e idx))) := by ring
      _ = (∑ s : Fin m → Bool, G₁ s) * (((2 ^ (k * m) : ℕ) : ℚ) * ∑ s : Fin m → Bool, G₂ s) := by
          rw [hu]
      _ = ((2 ^ (k * m) : ℕ) : ℚ) * (∑ s : Fin m → Bool, G₁ s) * (∑ s : Fin m → Bool, G₂ s) := by
          ring
  rcases exists_diff_bit hne halt hblt with ⟨j₁, h1a, h1b⟩ | ⟨j₁, h1b, h1a⟩
  · exact hstep halt hb0 hblt j₁ h1a h1b F₁ F₂
  · have h := hstep hblt ha0 halt j₁ h1b h1a F₂ F₁
    simp_rw [mul_comm (F₁ _) (F₂ _)]
    rw [h]
    ring

/- ### Section 5: Chebyshev reconstruction bound for a good input `x` -/

private lemma chebyshev_single_coord {k m : ℕ} (hm : 1 ≤ m) (hk : 2 * m * (4 * m + 2) ^ 2 + 1 < 2 ^ k)
    (goodS : (Fin m → Bool) → Bool)
    (hadv : (1 : ℚ) / 2 + 1 / (8 * (m : ℚ) + 4) ≤
      ((univ.filter fun s : Fin m → Bool => goodS s = true).card : ℚ) / ((2 ^ m : ℕ) : ℚ))
    (e : Fin m → Bool) :
    let L := 2 ^ k - 1
    let badV := univ.filter fun V : Fin k → Fin m → Bool =>
      2 * ((Finset.Icc 1 L).filter fun a => goodS (fun idx => xor (subVec V a idx) (e idx)) = true).card ≤ L
    (badV.card : ℚ) * (2 * (m : ℚ)) ≤ ((2 ^ (k * m) : ℕ) : ℚ) := by
  classical
  intro L badV
  have hLpos : 0 < L := by
    change 0 < 2 ^ k - 1
    have : 1 ≤ 2 * m * (4 * m + 2) ^ 2 + 1 := by omega
    omega
  have hL_ge : (2 * (m : ℚ) * (4 * (m : ℚ) + 2) ^ 2) ≤ (L : ℚ) := by
    have hnat : 2 * m * (4 * m + 2) ^ 2 ≤ L := by
      change 2 * m * (4 * m + 2) ^ 2 ≤ 2 ^ k - 1
      omega
    exact_mod_cast hnat
  set M2 : ℚ := ((2 ^ m : ℕ) : ℚ)
  set KM2 : ℚ := ((2 ^ (k * m) : ℕ) : ℚ)
  have hM2_pos : 0 < M2 := by positivity
  have hKM2_pos : 0 < KM2 := by positivity
  set μ : ℚ := ((univ.filter fun s : Fin m → Bool => goodS s = true).card : ℚ) / M2
  have hμ_ge : (1 : ℚ) / 2 + 1 / (8 * (m : ℚ) + 4) ≤ μ := hadv
  have hμ_le1 : μ ≤ 1 := by
    have hcard : (univ.filter fun s : Fin m → Bool => goodS s = true).card ≤ 2 ^ m := by
      calc (univ.filter fun s : Fin m → Bool => goodS s = true).card
          ≤ (univ : Finset (Fin m → Bool)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m := by simp
    have hcard' : ((univ.filter fun s : Fin m → Bool => goodS s = true).card : ℚ) ≤ M2 := by
      simp only [M2]; exact_mod_cast hcard
    exact (div_le_one hM2_pos).mpr hcard'
  have hμ_nonneg : 0 ≤ μ := by linarith [show (0 : ℚ) < 1 / (8 * (m : ℚ) + 4) by positivity]
  let Z : (Fin m → Bool) → ℚ := fun s => if goodS s = true then 1 else 0
  let W : (Fin m → Bool) → ℚ := fun s => Z s - μ
  have hsum_Z : ∑ s : Fin m → Bool, Z s = M2 * μ := by
    simp only [Z, Finset.sum_boole, μ]
    exact (mul_div_cancel₀ _ (ne_of_gt hM2_pos)).symm
  have hsum_W : ∑ s : Fin m → Bool, W s = 0 := by
    simp only [W, Finset.sum_sub_distrib, hsum_Z, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hcard : (Fintype.card (Fin m → Bool) : ℚ) = M2 := by simp [M2]
    rw [hcard]; ring
  have hsum_W2 : ∑ s : Fin m → Bool, (W s) ^ 2 = M2 * (μ * (1 - μ)) := by
    have hsq : ∀ s : Fin m → Bool, (W s) ^ 2 = (1 - 2 * μ) * Z s + μ ^ 2 := by
      intro s
      simp only [W, Z]
      split_ifs <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_Z, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin m → Bool) : ℚ) = M2 := by simp [M2]
    rw [hcard]; ring
  let I : Finset ℕ := Finset.Icc 1 L
  have hI_card : I.card = L := by simp [I]
  have hI_mem : ∀ a ∈ I, 0 < a ∧ a < 2 ^ k := by
    intro a ha
    have := Finset.mem_Icc.mp ha
    change 1 ≤ a ∧ a ≤ 2 ^ k - 1 at this
    omega
  -- Second moment of ∑_{a ∈ I} W(s_a ⊕ e) over all V
  have hvar :
      ∑ V : Fin k → Fin m → Bool,
        (∑ a ∈ I, W (fun idx => xor (subVec V a idx) (e idx))) ^ 2 =
      KM2 * (L : ℚ) * (μ * (1 - μ)) := by
    have hexpand : ∀ V : Fin k → Fin m → Bool,
        (∑ a ∈ I, W (fun idx => xor (subVec V a idx) (e idx))) ^ 2 =
        ∑ a ∈ I, ∑ b ∈ I,
          W (fun idx => xor (subVec V a idx) (e idx)) *
          W (fun idx => xor (subVec V b idx) (e idx)) := by
      intro V
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : ∀ a ∈ I,
        ∑ V : Fin k → Fin m → Bool,
          ∑ b ∈ I, W (fun idx => xor (subVec V a idx) (e idx)) *
            W (fun idx => xor (subVec V b idx) (e idx)) =
        ∑ b ∈ I, ∑ V : Fin k → Fin m → Bool,
          W (fun idx => xor (subVec V a idx) (e idx)) *
            W (fun idx => xor (subVec V b idx) (e idx)) := by
      intro a _
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hswap]
    have hdiag : ∀ a ∈ I,
        ∑ b ∈ I, ∑ V : Fin k → Fin m → Bool,
          W (fun idx => xor (subVec V a idx) (e idx)) *
            W (fun idx => xor (subVec V b idx) (e idx)) =
        KM2 * (μ * (1 - μ)) := by
      intro a ha
      obtain ⟨ha0, halt⟩ := hI_mem a ha
      have hterm : ∀ b ∈ I,
          (∑ V : Fin k → Fin m → Bool,
            W (fun idx => xor (subVec V a idx) (e idx)) *
              W (fun idx => xor (subVec V b idx) (e idx))) =
          if b = a then KM2 * (μ * (1 - μ)) else 0 := by
        intro b hb
        obtain ⟨hb0, hblt⟩ := hI_mem b hb
        by_cases hba : b = a
        · subst hba
          rw [if_pos rfl]
          have hu := subVec_uniform ha0 halt e (fun s => (W s) ^ 2)
          have hsq' : ∀ V : Fin k → Fin m → Bool,
              W (fun idx => xor (subVec V b idx) (e idx)) *
                W (fun idx => xor (subVec V b idx) (e idx)) =
              (W (fun idx => xor (subVec V b idx) (e idx))) ^ 2 := fun V => (sq _).symm
          simp_rw [hsq']
          rw [hsum_W2] at hu
          have hcancel : M2 * ∑ V : Fin k → Fin m → Bool,
              (W (fun idx => xor (subVec V b idx) (e idx))) ^ 2 =
              M2 * (KM2 * (μ * (1 - μ))) := by
            calc M2 * ∑ V : Fin k → Fin m → Bool, (W (fun idx => xor (subVec V b idx) (e idx))) ^ 2
                = KM2 * (M2 * (μ * (1 - μ))) := hu
              _ = M2 * (KM2 * (μ * (1 - μ))) := by ring
          exact mul_left_cancel₀ (ne_of_gt hM2_pos) hcancel
        · rw [if_neg hba]
          have hp := subVec_pairwise ha0 halt hb0 hblt (Ne.symm hba) e W W
          rw [hsum_W, mul_zero] at hp
          have hp0 : (M2 * M2) * ∑ V : Fin k → Fin m → Bool,
              W (fun idx => xor (subVec V a idx) (e idx)) *
                W (fun idx => xor (subVec V b idx) (e idx)) = 0 := by
            simpa [M2] using hp
          exact mul_left_cancel₀ (mul_ne_zero (ne_of_gt hM2_pos) (ne_of_gt hM2_pos))
            (by simpa [mul_zero] using hp0)
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' I a, if_pos ha]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, hI_card, nsmul_eq_mul]
    ring
  -- Lower bound on each V ∈ badV
  set δ : ℚ := 1 / (8 * (m : ℚ) + 4)
  have hδ_pos : 0 < δ := by positivity
  have hbad_sq : ∀ V ∈ badV,
      ((L : ℚ) * δ) ^ 2 ≤ (∑ a ∈ I, W (fun idx => xor (subVec V a idx) (e idx))) ^ 2 := by
    intro V hV
    have hle : 2 * ((I.filter fun a =>
        goodS (fun idx => xor (subVec V a idx) (e idx)) = true).card) ≤ L :=
      (Finset.mem_filter.mp hV).2
    have hleQ : 2 * ((I.filter fun a =>
        goodS (fun idx => xor (subVec V a idx) (e idx)) = true).card : ℚ) ≤ (L : ℚ) := by
      exact_mod_cast hle
    have hsum_eq :
        ∑ a ∈ I, W (fun idx => xor (subVec V a idx) (e idx)) =
        ((I.filter fun a => goodS (fun idx => xor (subVec V a idx) (e idx)) = true).card : ℚ) -
          (L : ℚ) * μ := by
      simp only [W, Z, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, hI_card,
        nsmul_eq_mul]
    rw [hsum_eq]
    have hdiff : (L : ℚ) * δ ≤
        (L : ℚ) * μ - ((I.filter fun a =>
          goodS (fun idx => xor (subVec V a idx) (e idx)) = true).card : ℚ) := by
      have hL0 : (0 : ℚ) ≤ (L : ℚ) := by positivity
      have h1 : (L : ℚ) * (1 / 2 + δ) ≤ (L : ℚ) * μ := mul_le_mul_of_nonneg_left hμ_ge hL0
      linarith
    have hLδ : (0 : ℚ) ≤ (L : ℚ) * δ := by positivity
    nlinarith
  have hmarkov : (badV.card : ℚ) * ((L : ℚ) * δ) ^ 2 ≤ KM2 * (L : ℚ) * (μ * (1 - μ)) := by
    calc (badV.card : ℚ) * ((L : ℚ) * δ) ^ 2
        = ∑ _V ∈ badV, ((L : ℚ) * δ) ^ 2 := by simp
      _ ≤ ∑ V ∈ badV, (∑ a ∈ I, W (fun idx => xor (subVec V a idx) (e idx))) ^ 2 :=
          Finset.sum_le_sum hbad_sq
      _ ≤ ∑ V : Fin k → Fin m → Bool,
            (∑ a ∈ I, W (fun idx => xor (subVec V a idx) (e idx))) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = KM2 * (L : ℚ) * (μ * (1 - μ)) := hvar
  have hμ_var : μ * (1 - μ) ≤ 1 / 4 := by nlinarith
  have h1 : (badV.card : ℚ) * ((L : ℚ) * δ) ^ 2 ≤ KM2 * (L : ℚ) / 4 := by
    have hKL0 : 0 ≤ KM2 * (L : ℚ) := by positivity
    nlinarith
  have hL4 : 2 * (m : ℚ) ≤ 4 * (L : ℚ) * δ ^ 2 := by
    have hden : (8 * (m : ℚ) + 4) = 2 * (4 * (m : ℚ) + 2) := by ring
    have hpos4 : 0 < 4 * (m : ℚ) + 2 := by positivity
    have hbase : 4 * (2 * (m : ℚ) * (4 * (m : ℚ) + 2) ^ 2) * δ ^ 2 = 2 * (m : ℚ) := by
      simp only [δ, hden]
      field_simp [ne_of_gt hpos4]
      ring
    have hδ2_pos : 0 ≤ 4 * δ ^ 2 := by positivity
    nlinarith
  have hLposQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hLpos
  have hbad0 : (0 : ℚ) ≤ (badV.card : ℚ) := by positivity
  have hcancel : (badV.card : ℚ) * (4 * (L : ℚ) * δ ^ 2) ≤ KM2 := by
    have hmul : (L : ℚ) * ((badV.card : ℚ) * (4 * (L : ℚ) * δ ^ 2)) ≤ (L : ℚ) * KM2 := by
      have heq : (L : ℚ) * ((badV.card : ℚ) * (4 * (L : ℚ) * δ ^ 2)) =
          4 * ((badV.card : ℚ) * ((L : ℚ) * δ) ^ 2) := by ring
      linarith [h1, heq]
    exact le_of_mul_le_mul_left hmul hLposQ
  nlinarith

/- ### Section 6: Connecting `glInv` to majority reconstruction and averaging -/

private lemma glInv_succeeds_of_votes {m k : ℕ} (hk_eq : k = glK m)
    (P : List Bool × List Bool → Bool) (g : List Bool → List Bool)
    (hg_inj : Function.Injective g) (hg_len : ∀ x, (g x).length = x.length)
    (r : List Bool) (x : Fin m → Bool) (V : Fin k → Fin m → Bool)
    (hvotes : ∀ i : Fin m,
      (2 ^ k - 1) < 2 * ((Finset.Icc 1 (2 ^ k - 1)).filter fun a =>
        decide (P (g (List.ofFn x) ++ List.ofFn (fun idx => xor (subVec V a idx) (decide (idx = i))), r) =
          vecIp x (fun idx => xor (subVec V a idx) (decide (idx = i)))) = true).card) :
    glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x := by
  classical
  set N := 2 ^ k
  set L := N - 1
  set y := g (List.ofFn x)
  set adv := packV V ++ r
  have hy_len : y.length = m := by simp [y, hg_len]
  have hdrop : adv.drop (k * m) = r := by
    simp [adv, packV_length]
  let σ : Fin k → Bool := fun j => vecIp x (V j)
  let σN : ℕ := encodeSigma σ
  have hσ_lt : σN < N := encodeSigma_lt σ
  have hcand_eq : glCand P y adv k m L σN = List.ofFn x := by
    unfold glCand
    dsimp only
    rw [hdrop]
    refine List.ext_getElem (by simp) (fun idx h1 h2 => ?_)
    have hidx : idx < m := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    set i : Fin m := ⟨idx, hidx⟩
    have hvote_i := hvotes i
    let voteFn : ℕ → Bool := fun a =>
      xor (P (y ++ glFlipBit (glSubsetSum adv k m a) i.val, r)) (glPopParity k σN a)
    let goodFn : ℕ → Bool := fun a =>
      decide (P (y ++ List.ofFn (fun u => xor (subVec V a u) (decide (u = i))), r) =
        vecIp x (fun u => xor (subVec V a u) (decide (u = i))))
    have hvote_rel : ∀ a : ℕ, voteFn a = xor (goodFn a) (!x i) := by
      intro a
      dsimp only [voteFn, goodFn, adv, σN]
      rw [glSubsetSum_packV V r a, glFlipBit_ofFn (subVec V a) i,
        glPopParity_encodeSigma σ a, ← vecIp_subVec x V a, vecIp_xor_right, vecIp_basis]
      cases P (y ++ List.ofFn (fun u => xor (subVec V a u) (decide (u = i))), r) <;>
        cases vecIp x (subVec V a) <;> cases x i <;> rfl
    have hlist_nodup : ((List.range L).map (· + 1)).Nodup :=
      List.nodup_range.map (fun _ _ h => by omega)
    have hmem_iff : ∀ a : ℕ, a ∈ (List.range L).map (· + 1) ↔ a ∈ Finset.Icc 1 L := by
      intro a
      simp only [List.mem_map, List.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩; omega
      · rintro ⟨h1a, h2a⟩; exact ⟨a - 1, by omega, by omega⟩
    have hcard_eq : ∀ q : ℕ → Bool,
        (((List.range L).map (· + 1)).filter q).length =
          ((Finset.Icc 1 L).filter fun a => q a = true).card := by
      intro q
      rw [← List.toFinset_card_of_nodup (hlist_nodup.filter q)]
      congr 1
      ext a
      simp [List.mem_toFinset, Finset.mem_filter, hmem_iff]
    rw [hcard_eq voteFn]
    have hvote_g : L < 2 * ((Finset.Icc 1 L).filter fun a => goodFn a = true).card := hvote_i
    cases hxi : x i
    · have hcomp : ∀ a ∈ Finset.Icc 1 L, (voteFn a = true) ↔ ¬ (goodFn a = true) := by
        intro a _
        rw [hvote_rel a, hxi]
        cases goodFn a <;> simp
      have hdisj : Disjoint ((Finset.Icc 1 L).filter fun a => voteFn a = true)
          ((Finset.Icc 1 L).filter fun a => goodFn a = true) := by
        rw [Finset.disjoint_filter]
        intro a ha hv hg
        exact (hcomp a ha).mp hv hg
      have hunion : ((Finset.Icc 1 L).filter fun a => voteFn a = true) ∪
          ((Finset.Icc 1 L).filter fun a => goodFn a = true) = Finset.Icc 1 L := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ha
          by_cases hg : goodFn a = true
          · exact Or.inr ⟨ha, hg⟩
          · exact Or.inl ⟨ha, (hcomp a ha).mpr hg⟩
      have hsum_cards :
          ((Finset.Icc 1 L).filter fun a => voteFn a = true).card +
          ((Finset.Icc 1 L).filter fun a => goodFn a = true).card = L := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        simp
      have hfalse : ¬ (L < 2 * ((Finset.Icc 1 L).filter fun a => voteFn a = true).card) := by
        omega
      exact decide_eq_false hfalse
    · have hsame : ∀ a ∈ Finset.Icc 1 L, (voteFn a = true) ↔ (goodFn a = true) := by
        intro a _
        rw [hvote_rel a, hxi]
        cases goodFn a <;> simp
      have hfl : (Finset.Icc 1 L).filter (fun a => voteFn a = true) =
          (Finset.Icc 1 L).filter (fun a => goodFn a = true) := by
        ext a
        simp only [Finset.mem_filter]
        exact and_congr_right (hsame a)
      rw [hfl]
      exact decide_eq_true hvote_g
  unfold glInv
  dsimp only
  simp only [hy_len, ← hk_eq]
  have hmem : σN ∈ (List.range N).filter (fun s => decide (g (glCand P y adv k m L s) = y)) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hσ_lt, by rw [hcand_eq]⟩
  generalize hhits_eq : ((List.range N).filter fun s => decide (g (glCand P y adv k m L s) = y)) = hits
  rw [hhits_eq] at hmem
  cases hits with
  | nil => simp at hmem
  | cons σ₀ tl =>
    have hσ₀_mem : σ₀ ∈ (List.range N).filter (fun s => decide (g (glCand P y adv k m L s) = y)) := by
      rw [hhits_eq]; simp
    have hg_eq : g (glCand P y adv k m L σ₀) = g (List.ofFn x) := by
      simp only [List.mem_filter, decide_eq_true_eq] at hσ₀_mem
      exact hσ₀_mem.2
    exact hg_inj hg_eq

private lemma pair_split_card {m : ℕ} (Q : List Bool → Bool) :
    ((univ.filter fun z : Fin (2 * m) → Bool => Q (List.ofFn z) = true).card : ℚ) =
    ∑ x : Fin m → Bool,
      ((univ.filter fun s : Fin m → Bool => Q (List.ofFn x ++ List.ofFn s) = true).card : ℚ) := by
  classical
  let e : (Fin m → Bool) × (Fin m → Bool) ≃ (Fin (2 * m) → Bool) :=
    { toFun := fun p i =>
        if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
      invFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun i => z ⟨m + i.val, by omega⟩)
      left_inv := by
        rintro ⟨x, s⟩
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (m + i.val < m) := by omega
          simp [hnot]
      right_inv := by
        intro z
        funext i
        by_cases h : i.val < m
        · simp [h]
        · simp only [dif_neg h]
          congr 1; apply Fin.ext; dsimp only; omega }
  have hof : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      List.ofFn (e p) = List.ofFn p.1 ++ List.ofFn p.2 := by
    rintro ⟨x, s⟩
    refine List.ext_getElem (by simp; omega) (fun i h1 h2 => ?_)
    have hi : i < 2 * m := by simpa using h1
    simp only [List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
      simp [e, him]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp [e, him]
  have hcard :
      (univ.filter fun z : Fin (2 * m) → Bool => Q (List.ofFn z) = true).card =
      (univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        Q (List.ofFn p.1 ++ List.ofFn p.2) = true).card := by
    refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rwa [← hof (e.symm z), e.apply_symm_apply z]
    · intro z₁ _ z₂ _ heq
      exact e.symm.injective heq
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [hof p]
  rw [hcard]
  have hsum :
      ((univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        Q (List.ofFn p.1 ++ List.ofFn p.2) = true).card : ℚ) =
      ∑ x : Fin m → Bool, ∑ s : Fin m → Bool,
        if Q (List.ofFn x ++ List.ofFn s) = true then (1 : ℚ) else 0 := by
    rw [← Fintype.sum_prod_type']
    simp [Finset.sum_boole]
  rw [hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_boole]

/-- Existence of a length-preserving injective average-case one-way permutation against
non-uniform poly-time inverters with `(m + 2)^3` advice bits at success rate `< 1/(8(m+1))`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : List Bool × List Bool → List Bool, IsPolyTime Inv →
      ∃ m : ℕ, 1 ≤ m ∧
        ∀ adv : List Bool, adv.length ≤ (m + 2) ^ 3 →
          ((univ.filter fun x : Fin m → Bool =>
            Inv (g (List.ofFn x), adv) = List.ofFn x).card : ℚ) / 2 ^ m <
              1 / (8 * ((m : ℚ) + 1))

/-- Polynomial-time closure of the Goldreich-Levin padded map and inner-product predicate. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun z : List Bool =>
      let m := z.length / 2
      ((List.zipWith (fun x y => x && y) (z.take m) (z.drop m)).foldr xor false) ::
        (g (z.take m) ++ z.drop m))

/-- Polynomial-time closure of the Goldreich-Levin list-decoding inverter. -/
def H3 : Prop :=
  ∀ (P : List Bool × List Bool → Bool) (g : List Bool → List Bool),
    IsPolyTime P → IsPolyTime g →
    IsPolyTime (fun p : List Bool × List Bool =>
      let y := p.1
      let adv := p.2
      let m := y.length
      let k := Nat.log 2 (2 * m * (4 * m + 2) ^ 2 + 1) + 1
      let N := 2 ^ k
      let L := N - 1
      let r := adv.drop (k * m)
      let cand := fun σ : ℕ =>
        (List.range m).map fun i =>
          let ones := (((List.range L).map (· + 1)).filter fun a =>
            let s := (List.range m).map fun idx =>
              ((List.range k).filter fun j => a.testBit j).foldr
                (fun j acc => xor (adv[j * m + idx]?.getD false) acc) false
            let sf := (List.range s.length).map fun idx =>
              if idx = i then !(s[idx]?.getD false) else s[idx]?.getD false
            let par := ((List.range k).filter fun j => σ.testBit j && a.testBit j).foldr
              (fun _ acc => !acc) false
            xor (P (y ++ sf, r)) par).length
          decide (L < 2 * ones)
      match (List.range N).filter fun σ => decide (g (cand σ) = y) with
      | σ :: _ => cand σ
      | [] => [])

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨g, hg_poly, hg_inj, hg_len, hg_hard⟩ h2 h3
  refine ⟨glF g, glBit, h2 g hg_poly, glF_injective g hg_inj hg_len, glF_length g hg_len, ?_⟩
  intro P hP
  by_contra hbreak
  push Not at hbreak
  obtain ⟨m, hm1, hm_hard⟩ := hg_hard (glInv P g) (h3 P g hP hg_poly)
  obtain ⟨r, hr_len, hr_acc⟩ := hbreak (2 * m)
  set ε : ℚ := 1 / (2 * ((2 * m : ℚ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_def : ε = 1 / (4 * (m : ℚ) + 2) := by
    simp only [ε]; congr 1; ring
  have hε2_def : ε / 2 = 1 / (8 * (m : ℚ) + 4) := by
    rw [hε_def]
    have hpos : (0 : ℚ) < 4 * (m : ℚ) + 2 := by positivity
    field_simp [ne_of_gt hpos]
    ring
  set M2 : ℚ := ((2 ^ m : ℕ) : ℚ)
  have hM2_pos : 0 < M2 := by positivity
  -- Rewrite predictor accuracy at length 2 * m as average over (x, s)
  let Q : List Bool → Bool := fun z => decide (P (glF g z, r) = glBit z)
  have hQ_eq : ∀ z : Fin (2 * m) → Bool,
      (P (glF g (List.ofFn z), r) = glBit (List.ofFn z)) ↔ Q (List.ofFn z) = true := by
    intro z; simp [Q]
  have hQ_pair : ∀ (x s : Fin m → Bool),
      Q (List.ofFn x ++ List.ofFn s) = true ↔
      P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s := by
    intro x s
    simp only [Q, decide_eq_true_eq, glF, glBit, List.length_append, List.length_ofFn]
    have hdiv : (m + m) / 2 = m := by omega
    have htake : (List.ofFn x ++ List.ofFn s).take m = List.ofFn x := by simp
    have hdrop : (List.ofFn x ++ List.ofFn s).drop m = List.ofFn s := by simp
    rw [hdiv, htake, hdrop, glInnerProd_ofFn]
  have hsum_acc :
      (1 / 2 + ε) * (M2 * M2) ≤
      ∑ x : Fin m → Bool,
        ((univ.filter fun s : Fin m → Bool =>
          P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s).card : ℚ) := by
    have h2pow : ((2 : ℚ) ^ (2 * m)) = M2 * M2 := by
      simp only [M2]
      push_cast
      rw [two_mul, pow_add]
    have hcast_eq : (2 * (((2 * m : ℕ) : ℚ) + 1)) = 2 * ((2 * (m : ℚ)) + 1) := by push_cast; ring
    rw [h2pow, hcast_eq] at hr_acc
    have hmul : (1 / 2 + ε) * (M2 * M2) ≤
        ((univ.filter fun z : Fin (2 * m) → Bool =>
          P (glF g (List.ofFn z), r) = glBit (List.ofFn z)).card : ℚ) := by
      exact (le_div_iff₀ (mul_pos hM2_pos hM2_pos)).mp hr_acc
    have hflt : (univ.filter fun z : Fin (2 * m) → Bool =>
        P (glF g (List.ofFn z), r) = glBit (List.ofFn z)) =
      univ.filter fun z : Fin (2 * m) → Bool => Q (List.ofFn z) = true := by
      ext z; simp [hQ_eq]
    rw [hflt, pair_split_card Q] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    congr 2; ext s; simp [hQ_pair]
  -- Step A: At least ε fraction of x are good (p(x) ≥ 1/2 + ε/2)
  let px : (Fin m → Bool) → ℚ := fun x =>
    ((univ.filter fun s : Fin m → Bool =>
      P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s).card : ℚ) / M2
  let Good : Finset (Fin m → Bool) := univ.filter fun x => 1 / 2 + ε / 2 ≤ px x
  have hGood_card : ε * M2 ≤ (Good.card : ℚ) := by
    have hpx_le1 : ∀ x : Fin m → Bool, px x ≤ 1 := by
      intro x
      have hc : (univ.filter fun s : Fin m → Bool =>
          P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s).card ≤ 2 ^ m := by
        calc _ ≤ (univ : Finset (Fin m → Bool)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ m := by simp
      have hc' : ((univ.filter fun s : Fin m → Bool =>
          P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s).card : ℚ) ≤ M2 := by
        simp only [M2]; exact_mod_cast hc
      exact (div_le_one hM2_pos).mpr hc'
    have hsum_px : (1 / 2 + ε) * M2 ≤ ∑ x : Fin m → Bool, px x := by
      have hrewrite : ∑ x : Fin m → Bool, px x =
          (∑ x : Fin m → Bool,
            ((univ.filter fun s : Fin m → Bool =>
              P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s).card : ℚ)) / M2 := by
        simp only [px, Finset.sum_div]
      rw [hrewrite, le_div_iff₀ hM2_pos]
      linarith
    have hsplit : ∑ x : Fin m → Bool, px x =
        ∑ x ∈ Good, px x + ∑ x ∈ Goodᶜ, px x := by
      rw [Finset.sum_add_sum_compl]
    have hgood_ub : ∑ x ∈ Good, px x ≤ (Good.card : ℚ) := by
      calc ∑ x ∈ Good, px x ≤ ∑ _x ∈ Good, (1 : ℚ) := Finset.sum_le_sum (fun x _ => hpx_le1 x)
        _ = (Good.card : ℚ) := by simp
    have hbad_ub : ∑ x ∈ Goodᶜ, px x ≤ (M2 - (Good.card : ℚ)) * (1 / 2 + ε / 2) := by
      have hcompl_card : ((Goodᶜ).card : ℚ) = M2 - (Good.card : ℚ) := by
        have h1 := Finset.card_add_card_compl Good
        have h2 : (Fintype.card (Fin m → Bool) : ℚ) = M2 := by simp [M2]
        have h1Q : (Good.card : ℚ) + ((Goodᶜ).card : ℚ) = M2 := by
          rw [← h2]; exact_mod_cast h1
        linarith
      calc ∑ x ∈ Goodᶜ, px x
          ≤ ∑ _x ∈ Goodᶜ, (1 / 2 + ε / 2) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hnot : ¬ (1 / 2 + ε / 2 ≤ px x) := by
              intro hle
              exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
            linarith
        _ = ((Goodᶜ).card : ℚ) * (1 / 2 + ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (M2 - (Good.card : ℚ)) * (1 / 2 + ε / 2) := by rw [hcompl_card]
    have hε_le : ε ≤ 1 := by
      rw [hε_def]
      have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hG0 : (0 : ℚ) ≤ (Good.card : ℚ) := Nat.cast_nonneg _
    nlinarith
  -- Step B: For every x ∈ Good, at least 1/2 of all V : Fin (glK m) → Fin m → Bool invert g(x)
  set k := glK m
  set KM2 : ℚ := ((2 ^ (k * m) : ℕ) : ℚ)
  have hKM2_pos : 0 < KM2 := by positivity
  have hgood_V : ∀ x ∈ Good,
      KM2 / 2 ≤
      ((univ.filter fun V : Fin k → Fin m → Bool =>
        glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) := by
    intro x hx
    have hpx_ge : (1 : ℚ) / 2 + 1 / (8 * (m : ℚ) + 4) ≤ px x := by
      rw [← hε2_def]
      exact (Finset.mem_filter.mp hx).2
    let goodS : (Fin m → Bool) → Bool := fun s =>
      decide (P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s)
    have hadv : (1 : ℚ) / 2 + 1 / (8 * (m : ℚ) + 4) ≤
        ((univ.filter fun s : Fin m → Bool => goodS s = true).card : ℚ) / M2 := by
      have hfl : (univ.filter fun s : Fin m → Bool => goodS s = true) =
          univ.filter fun s : Fin m → Bool =>
            P (g (List.ofFn x) ++ List.ofFn s, r) = vecIp x s := by
        ext s; simp [goodS]
      rw [hfl]; exact hpx_ge
    set L := 2 ^ k - 1
    let badCoord : Fin m → Finset (Fin k → Fin m → Bool) := fun i =>
      univ.filter fun V : Fin k → Fin m → Bool =>
        2 * ((Finset.Icc 1 L).filter fun a =>
          goodS (fun idx => xor (subVec V a idx) (decide (idx = i))) = true).card ≤ L
    let allBad : Finset (Fin k → Fin m → Bool) := univ.biUnion badCoord
    have hallBad_le : (allBad.card : ℚ) ≤ KM2 / 2 := by
      have hle_sum : (allBad.card : ℚ) ≤ ∑ i : Fin m, ((badCoord i).card : ℚ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hcoord : ∀ i : Fin m, ((badCoord i).card : ℚ) * (2 * (m : ℚ)) ≤ KM2 := fun i =>
        chebyshev_single_coord hm1 (glK_pow_ge m) goodS hadv (fun idx => decide (idx = i))
      have hsum_mul : (∑ i : Fin m, ((badCoord i).card : ℚ)) * (2 * (m : ℚ)) ≤ (m : ℚ) * KM2 := by
        rw [Finset.sum_mul]
        calc ∑ i : Fin m, ((badCoord i).card : ℚ) * (2 * (m : ℚ))
            ≤ ∑ _i : Fin m, KM2 := Finset.sum_le_sum (fun i _ => hcoord i)
          _ = (m : ℚ) * KM2 := by simp
      have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
      nlinarith
    have hsub_good : allBadᶜ ⊆ univ.filter fun V : Fin k → Fin m → Bool =>
        glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x := by
      intro V hV
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ V, glInv_succeeds_of_votes rfl P g hg_inj hg_len r x V (fun i => ?_)⟩
      have hnot : V ∉ badCoord i := by
        intro hmem
        exact (Finset.mem_compl.mp hV) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
      simp only [badCoord, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    have hcompl : (allBadᶜ.card : ℚ) = KM2 - (allBad.card : ℚ) := by
      have h1 := Finset.card_add_card_compl allBad
      have h2 : (Fintype.card (Fin k → Fin m → Bool) : ℚ) = KM2 := by
        simp [KM2, ← pow_mul, mul_comm]
      have h1Q : (allBad.card : ℚ) + ((allBadᶜ).card : ℚ) = KM2 := by
        rw [← h2]; exact_mod_cast h1
      linarith
    have hle : (allBadᶜ.card : ℚ) ≤
        ((univ.filter fun V : Fin k → Fin m → Bool =>
          glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsub_good
    linarith
  -- Step C: Double counting over (x, V) yields a deterministic V₀ inverting ≥ ε/2 > 1/(8(m+1))
  have hdouble :
      (ε * M2) * (KM2 / 2) ≤
      ∑ V : Fin k → Fin m → Bool,
        ((univ.filter fun x : Fin m → Bool =>
          glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) := by
    have hcomm :
        ∑ V : Fin k → Fin m → Bool,
          ((univ.filter fun x : Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) =
        ∑ x : Fin m → Bool,
          ((univ.filter fun V : Fin k → Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) := by
      have hL : ∀ V : Fin k → Fin m → Bool,
          ((univ.filter fun x : Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) =
          ∑ x : Fin m → Bool,
            if glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x then (1 : ℚ) else 0 := by
        intro V; simp [Finset.sum_boole]
      have hR : ∀ x : Fin m → Bool,
          ((univ.filter fun V : Fin k → Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) =
          ∑ V : Fin k → Fin m → Bool,
            if glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x then (1 : ℚ) else 0 := by
        intro x; simp [Finset.sum_boole]
      simp_rw [hL, hR]
      exact Finset.sum_comm
    rw [hcomm]
    calc (ε * M2) * (KM2 / 2)
        ≤ (Good.card : ℚ) * (KM2 / 2) := by
          exact mul_le_mul_of_nonneg_right hGood_card (by positivity)
      _ = ∑ _x ∈ Good, (KM2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Good, ((univ.filter fun V : Fin k → Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) :=
          Finset.sum_le_sum hgood_V
      _ ≤ ∑ x : Fin m → Bool, ((univ.filter fun V : Fin k → Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  -- Every V satisfies hm_hard (packV V ++ r), giving a strict upper bound < KM2 * (M2 / (8(m+1)))
  have hupper :
      ∑ V : Fin k → Fin m → Bool,
        ((univ.filter fun x : Fin m → Bool =>
          glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) <
      KM2 * (M2 / (8 * ((m : ℚ) + 1))) := by
    have hV_lt : ∀ V : Fin k → Fin m → Bool,
        ((univ.filter fun x : Fin m → Bool =>
          glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ) <
        M2 / (8 * ((m : ℚ) + 1)) := by
      intro V
      have hlen_adv : (packV V ++ r).length ≤ (m + 2) ^ 3 := by
        rw [List.length_append, packV_length]
        exact glK_adv_bound m hm1 r.length hr_len
      have hlt := hm_hard (packV V ++ r) hlen_adv
      have h2m : ((2 : ℚ) ^ m) = M2 := by simp [M2]
      rw [h2m] at hlt
      have hmul := (div_lt_iff₀ hM2_pos).mp hlt
      linarith [show 1 / (8 * ((m : ℚ) + 1)) * M2 = M2 / (8 * ((m : ℚ) + 1)) by ring]
    have hne : (univ : Finset (Fin k → Fin m → Bool)).Nonempty := Finset.univ_nonempty
    calc ∑ V : Fin k → Fin m → Bool,
          ((univ.filter fun x : Fin m → Bool =>
            glInv P g (g (List.ofFn x), packV V ++ r) = List.ofFn x).card : ℚ)
        < ∑ _V : Fin k → Fin m → Bool, (M2 / (8 * ((m : ℚ) + 1))) :=
          Finset.sum_lt_sum_of_nonempty hne (fun V _ => hV_lt V)
      _ = KM2 * (M2 / (8 * ((m : ℚ) + 1))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card (Fin k → Fin m → Bool) : ℚ) = KM2 := by
            simp [KM2, ← pow_mul, mul_comm]
          rw [hcard]
  have hcontra : M2 / (8 * ((m : ℚ) + 1)) ≤ (ε / 2) * M2 := by
    rw [hε2_def]
    have h1 : (1 : ℚ) / (8 * ((m : ℚ) + 1)) ≤ 1 / (8 * (m : ℚ) + 4) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hdiv_eq : M2 / (8 * ((m : ℚ) + 1)) = (1 / (8 * ((m : ℚ) + 1))) * M2 := by ring
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hM2_pos)
  have hfinal : KM2 * (M2 / (8 * ((m : ℚ) + 1))) ≤ (ε * M2) * (KM2 / 2) := by
    calc KM2 * (M2 / (8 * ((m : ℚ) + 1)))
        ≤ KM2 * ((ε / 2) * M2) := mul_le_mul_of_nonneg_left hcontra (by positivity)
      _ = (ε * M2) * (KM2 / 2) := by ring
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1_H1_R1_H1_R1
