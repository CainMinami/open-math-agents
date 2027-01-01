import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Garey-Johnson (1979) Degree-Regularization Reduction: General 3DM ≤_p Cubic-3DM (`...H1.R1`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1`
(worst-case decision hardness of 3-Regular 3-Dimensional Matching `Cubic-3DM`) to two obligations:
- `H1`: worst-case decision hardness of Karp (1972) #17 General 3-Dimensional Matching (`3DM`)
  on arbitrary-degree unary-encoded instances `(k, M)` (`∀ t ∈ M, t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k`).
- `H2`: polynomial-time closure of composing any polynomial-time `Cubic-3DM` decider `D` with
  the unary-encoded Garey-Johnson degree-regularization compiler `enc3DM k M ↦ enc (cubify k M)`.

Inline inside `theorem main`, we prove both 3-regularity and exact matching equivalence
(`cubify_spec`) via two modular stages:
1. **Uniform chain splitting (`splitX`) applied cyclically 3 times** (`X`, `Y`, `Z`): gives each
   triple `i < m` its own `X`-vertex `i` and chains the `d_x` occurrences of each original `x < k`
   via `d_x - 1` fresh `(y, z)` bypass pairs, driving every vertex degree on all 3 sides into
   `{1, 2, 3}` while preserving exact matching existence.
2. **Exact 7-triple Dead-Port Pad (`padToCubic`)**: pairs the `D = 3*K - |M₃|` degree deficits
   `(defX[t], defY[t], defZ[t])` with 2 fresh vertices per side and 7 triples `{T1..T7}` whose
   unique internal cover is `{T2, T4}`, bringing every vertex to exact degree 3 while forbidding
   dead ports `T5, T6, T7` from entering any matching. (Instances with a degree-0 vertex reduce
   directly to `padToCubic 1 []`, reusing the exact same pad lemma for a 21-triple 3-regular
   NO-instance.)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open ComplexityTheory

/-- Cyclic coordinate rotation `(x, y, z) ↦ (y, z, x)`. -/
private def rot3 (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.2.1, t.2.2, t.1)

/-- Uniform chain-splitting pass on the first coordinate `X`: replaces each original triple `i`
with `(i, y_i, z_i)` and chains the `d_x` occurrences of each `x < k` via `d_x - 1` fresh
bypass pairs `(v, v)` (`k ≤ v < M.length`). -/
private def splitX (k : ℕ) (M : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  let m := M.length
  let orig := (List.range m).map fun i =>
    let t := M[i]?.getD (0, 0, 0)
    (i, t.2.1, t.2.2)
  let bypass := (List.range k).flatMap fun x =>
    let lx := (List.range m).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 = x)
    let prev := ((List.range m).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 < x)).length - x
    (List.range (lx.length - 1)).flatMap fun r =>
      let v := k + prev + r
      [(lx[r]?.getD 0, v, v), (lx[r + 1]?.getD 0, v, v)]
  orig ++ bypass

/-- Exact 7-triple Dead-Port Pad bringing every vertex in `0..K-1` from degree `≤ 3` to exact
degree `3` without changing matching existence. -/
private def padToCubic (K : ℕ) (M : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  let defX := (List.range K).flatMap fun u =>
    List.replicate (3 - (M.filter fun t => decide (t.1 = u)).length) u
  let defY := (List.range K).flatMap fun u =>
    List.replicate (3 - (M.filter fun t => decide (t.2.1 = u)).length) u
  let defZ := (List.range K).flatMap fun u =>
    List.replicate (3 - (M.filter fun t => decide (t.2.2 = u)).length) u
  let D := defX.length
  let pads := (List.range D).flatMap fun t =>
    let x := defX[t]?.getD 0
    let y := defY[t]?.getD 0
    let z := defZ[t]?.getD 0
    let a1 := K + 2 * t
    let a2 := K + 2 * t + 1
    [(a1, a1, a2), (a1, a2, a2), (a2, a2, a2), (a2, a1, a1),
     (x, a1, a1), (a1, y, a1), (a2, a2, z)]
  M ++ pads

/-- Full Garey-Johnson degree-regularization compiler `General 3DM ↦ Cubic-3DM`. -/
private def cubify (k : ℕ) (M : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  if k = 0 then
    []
  else if (List.range k).any fun u =>
      decide ((M.filter fun t => decide (t.1 = u)).length = 0) ||
      decide ((M.filter fun t => decide (t.2.1 = u)).length = 0) ||
      decide ((M.filter fun t => decide (t.2.2 = u)).length = 0) then
    padToCubic 1 []
  else
    let m1 := M.length
    let M1 := splitX k M
    let m2 := M1.length
    let M2 := splitX m1 (M1.map rot3)
    let m3 := M2.length
    let M3 := splitX m2 (M2.map rot3)
    padToCubic m3 M3

/-- Unary encoding of a General 3DM instance `(k, M)`. -/
private def enc3DM (k : ℕ) (M : List (ℕ × ℕ × ℕ)) : List Bool :=
  let u := fun n => List.replicate n true ++ [false]
  u k ++ M.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2

/-- Exact 3-dimensional matching of size `k` in `M`. -/
private def has3DMK (k : ℕ) (M : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ T : Finset ℕ, T ⊆ Finset.range M.length ∧ T.card = k ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (M[i]?.getD (0, 0, 0)).1 ≠ (M[j]?.getD (0, 0, 0)).1 ∧
      (M[i]?.getD (0, 0, 0)).2.1 ≠ (M[j]?.getD (0, 0, 0)).2.1 ∧
      (M[i]?.getD (0, 0, 0)).2.2 ≠ (M[j]?.getD (0, 0, 0)).2.2

/-- Valid General 3DM instance: all triple coordinates lie in `0..k-1`. -/
private def valid3DM (k : ℕ) (M : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ M, t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k

/- ### Section 1: Basic filter/counting helpers -/

private def splitLx (M : List (ℕ × ℕ × ℕ)) (x : ℕ) : List ℕ :=
  (List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 = x)

private def splitPrev (M : List (ℕ × ℕ × ℕ)) (y : ℕ) : ℕ :=
  ((List.range M.length).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 < y)).length - y

private def padGad (K t x y z : ℕ) : List (ℕ × ℕ × ℕ) :=
  let a1 := K + 2 * t
  let a2 := K + 2 * t + 1
  [(a1, a1, a2), (a1, a2, a2), (a2, a2, a2), (a2, a1, a1),
   (x, a1, a1), (a1, y, a1), (a2, a2, z)]

private lemma filter_range_len_eq (M : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → Bool) :
    ((List.range M.length).filter fun i => p (M[i]?.getD (0, 0, 0))).length =
      (M.filter p).length := by
  have hmap : M = (List.range M.length).map (fun i => M[i]?.getD (0, 0, 0)) := by
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    simp [List.getElem?_eq_getElem h1]
  conv_rhs => rw [hmap]
  rw [List.filter_map, List.length_map]
  rfl

private lemma filter_lt_succ_eq (M : List (ℕ × ℕ × ℕ)) (proj : ℕ × ℕ × ℕ → ℕ) (n : ℕ) :
    (M.filter fun t => decide (proj t < n + 1)).length =
      (M.filter fun t => decide (proj t < n)).length +
      (M.filter fun t => decide (proj t = n)).length := by
  induction M with
  | nil => simp
  | cons t tl ih =>
    simp only [List.filter_cons]
    by_cases hlt : proj t < n
    · have hne : proj t ≠ n := by omega
      have hlt1 : proj t < n + 1 := by omega
      simp only [decide_eq_true hlt1, decide_eq_true hlt, decide_eq_false hne,
        ↓reduceIte, Bool.false_eq_true, List.length_cons, ih]
      omega
    · by_cases heq : proj t = n
      · have hlt1 : proj t < n + 1 := by omega
        simp only [decide_eq_true hlt1, decide_eq_false hlt, decide_eq_true heq,
          ↓reduceIte, Bool.false_eq_true, List.length_cons, ih]
        omega
      · have hnot1 : ¬ (proj t < n + 1) := by omega
        simp only [decide_eq_false hnot1, decide_eq_false hlt, decide_eq_false heq,
          Bool.false_eq_true, ↓reduceIte]
        exact ih

private lemma sum_filter_eq (M : List (ℕ × ℕ × ℕ)) (proj : ℕ × ℕ × ℕ → ℕ) (K : ℕ)
    (hbound : ∀ t ∈ M, proj t < K) :
    ((List.range K).map fun u => (M.filter fun t => decide (proj t = u)).length).sum = M.length := by
  have hgen : ∀ n : ℕ,
      ((List.range n).map fun u => (M.filter fun t => decide (proj t = u)).length).sum =
        (M.filter fun t => decide (proj t < n)).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih, filter_lt_succ_eq]
  rw [hgen K]
  have hall : M.filter (fun t => decide (proj t < K)) = M :=
    List.filter_eq_self.mpr fun t ht => decide_eq_true (hbound t ht)
  rw [hall]

private lemma filter_flatMap_len {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = (L.map fun a => ((f a).filter p).length).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]

private lemma list_sum_map_sub (L : List ℕ) (f : ℕ → ℕ) (c : ℕ) (hle : ∀ a ∈ L, f a ≤ c) :
    (L.map fun a => c - f a).sum + (L.map f).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha : f a ≤ c := hle a (by simp)
    have htl := ih (fun x hx => hle x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private lemma list_sum_eq_const_mul {α : Type*} (L : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ L, f a = c) : (L.map f).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, h a (by simp),
        ih (fun x hx => h x (by simp [hx]))]
    ring

private lemma list_sum_single_eq {α : Type*} (L : List α) (hnodup : L.Nodup) (f : α → ℕ)
    (a₀ : α) (hmem : a₀ ∈ L) (hzero : ∀ a ∈ L, a ≠ a₀ → f a = 0) :
    (L.map f).sum = f a₀ := by
  induction L with
  | nil => simp at hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = a₀
    · subst ha
      have htl0 : (tl.map f).sum = 0 := by
        have := list_sum_eq_const_mul tl f 0 (fun x hx => hzero x (by simp [hx]) (fun heq => hnodup.1 (heq ▸ hx)))
        simpa using this
      omega
    · have htl_mem : a₀ ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl ha
        · exact ht
      rw [hzero a (by simp) ha, Nat.zero_add]
      exact ih hnodup.2 htl_mem (fun x hx hne => hzero x (by simp [hx]) hne)

private lemma has3DMK_rot3 (k : ℕ) (M : List (ℕ × ℕ × ℕ)) :
    has3DMK k (M.map rot3) ↔ has3DMK k M := by
  unfold has3DMK
  constructor <;> rintro ⟨T, hTsub, hTcard, hTdisj⟩
  · refine ⟨T, by simpa using hTsub, hTcard, fun i hi j hj hne => ?_⟩
    have hi' : i < M.length := Finset.mem_range.mp (by simpa using hTsub hi)
    have hj' : j < M.length := Finset.mem_range.mp (by simpa using hTsub hj)
    have hd := hTdisj i hi j hj hne
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some, rot3] at hd ⊢
    exact ⟨hd.2.2, hd.1, hd.2.1⟩
  · refine ⟨T, by simpa using hTsub, hTcard, fun i hi j hj hne => ?_⟩
    have hi' : i < M.length := Finset.mem_range.mp (hTsub hi)
    have hj' : j < M.length := Finset.mem_range.mp (hTsub hj)
    have hd := hTdisj i hi j hj hne
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some, rot3] at hd ⊢
    exact ⟨hd.2.1, hd.2.2, hd.1⟩

private lemma valid3DM_rot3 (k : ℕ) (M : List (ℕ × ℕ × ℕ)) (h : valid3DM k M) :
    valid3DM k (M.map rot3) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
  have h1 := h s hs
  exact ⟨h1.2.1, h1.2.2, h1.1⟩

private lemma filter_rot3_1 (M : List (ℕ × ℕ × ℕ)) (u : ℕ) :
    ((M.map rot3).filter fun t => decide (t.1 = u)).length =
      (M.filter fun t => decide (t.2.1 = u)).length := by
  rw [List.filter_map, List.length_map]; rfl

private lemma filter_rot3_2 (M : List (ℕ × ℕ × ℕ)) (u : ℕ) :
    ((M.map rot3).filter fun t => decide (t.2.1 = u)).length =
      (M.filter fun t => decide (t.2.2 = u)).length := by
  rw [List.filter_map, List.length_map]; rfl

private lemma filter_rot3_3 (M : List (ℕ × ℕ × ℕ)) (u : ℕ) :
    ((M.map rot3).filter fun t => decide (t.2.2 = u)).length =
      (M.filter fun t => decide (t.1 = u)).length := by
  rw [List.filter_map, List.length_map]; rfl

/- ### Section 2: `splitX` specification (validity, degrees, and matching equivalence) -/

private lemma splitLx_length (M : List (ℕ × ℕ × ℕ)) (x : ℕ) :
    (splitLx M x).length = (M.filter fun t => decide (t.1 = x)).length :=
  filter_range_len_eq M (fun t => decide (t.1 = x))

private lemma splitPrev_eq (M : List (ℕ × ℕ × ℕ)) (y : ℕ) :
    splitPrev M y = (M.filter fun t => decide (t.1 < y)).length - y := by
  unfold splitPrev
  rw [filter_range_len_eq M (fun t => decide (t.1 < y))]

private lemma splitX_prev_step (k : ℕ) (M : List (ℕ × ℕ × ℕ))
    (hposX : ∀ x < k, 1 ≤ (M.filter fun t => decide (t.1 = x)).length)
    (x : ℕ) (hx : x < k) :
    splitPrev M (x + 1) = splitPrev M x + ((splitLx M x).length - 1) := by
  have hge_y : ∀ y ≤ k, y ≤ (M.filter fun t => decide (t.1 < y)).length := by
    intro y hy
    induction y with
    | zero => simp
    | succ y ihy =>
      rw [filter_lt_succ_eq M Prod.fst y]
      have h1 := ihy (by omega)
      have h2 := hposX y (by omega)
      omega
  rw [splitPrev_eq, splitPrev_eq, splitLx_length, filter_lt_succ_eq M Prod.fst x]
  have h1 := hge_y x (by omega)
  have h2 := hposX x hx
  omega

private lemma splitX_prev_bounds (k : ℕ) (M : List (ℕ × ℕ × ℕ))
    (hval : valid3DM k M)
    (hposX : ∀ x < k, 1 ≤ (M.filter fun t => decide (t.1 = x)).length) :
    splitPrev M 0 = 0 ∧ splitPrev M k = M.length - k ∧ k ≤ M.length ∧
    (∀ x < k, ∀ r < (splitLx M x).length - 1, k + splitPrev M x + r < M.length) ∧
    (∀ v, k ≤ v → v < M.length →
      ∃! p : ℕ × ℕ, p.1 < k ∧ p.2 < (splitLx M p.1).length - 1 ∧ k + splitPrev M p.1 + p.2 = v) := by
  have hprev0 : splitPrev M 0 = 0 := by simp [splitPrev_eq]
  have hall : (M.filter fun t => decide (t.1 < k)).length = M.length := by
    have hfl : M.filter (fun t => decide (t.1 < k)) = M :=
      List.filter_eq_self.mpr fun t ht => decide_eq_true (hval t ht).1
    rw [hfl]
  have hprevk : splitPrev M k = M.length - k := by rw [splitPrev_eq, hall]
  have hmono : ∀ a b, a ≤ b → b ≤ k → splitPrev M a ≤ splitPrev M b := by
    intro a b hab hbk
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; exact le_rfl
      · have hstep := splitX_prev_step k M hposX b (by omega)
        have h1 := ih (by omega) (by omega)
        omega
  have hk_le_m : k ≤ M.length := by
    have hsum := sum_filter_eq M Prod.fst k (fun t ht => (hval t ht).1)
    have hge : ∀ n ≤ k, n ≤ ((List.range n).map fun u => (M.filter fun t => decide (t.1 = u)).length).sum := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have h1 := ihn (by omega)
        have h2 := hposX n (by omega)
        omega
    have := hge k le_rfl
    omega
  have hlt_m : ∀ x < k, ∀ r < (splitLx M x).length - 1, k + splitPrev M x + r < M.length := by
    intro x hx r hr
    have hstep := splitX_prev_step k M hposX x hx
    have hle := hmono (x + 1) k (by omega) le_rfl
    omega
  have hex_uniq : ∀ v, k ≤ v → v < M.length →
      ∃! p : ℕ × ℕ, p.1 < k ∧ p.2 < (splitLx M p.1).length - 1 ∧ k + splitPrev M p.1 + p.2 = v := by
    intro v hkv hvm
    have hex_n : ∀ n ≤ k, ∀ w, w < splitPrev M n →
        ∃ x < n, ∃ r < (splitLx M x).length - 1, splitPrev M x + r = w := by
      intro n hn
      induction n with
      | zero => intro w hw; simp [hprev0] at hw
      | succ n ihn =>
        intro w hw
        have hstep := splitX_prev_step k M hposX n (by omega)
        by_cases hlt : w < splitPrev M n
        · obtain ⟨x, hxn, r, hr, heq⟩ := ihn (by omega) w hlt
          exact ⟨x, by omega, r, hr, heq⟩
        · exact ⟨n, by omega, w - splitPrev M n, by omega, by omega⟩
    obtain ⟨x, hxk, r, hr, heq⟩ := hex_n k le_rfl (v - k) (by omega)
    refine ⟨(x, r), ⟨hxk, hr, by dsimp only; omega⟩, ?_⟩
    rintro ⟨x', r'⟩ ⟨hx'k, hr', heq'⟩
    dsimp only at hx'k hr' heq'
    have hx_eq : x' = x := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hstep := splitX_prev_step k M hposX x' hx'k
        have hm := hmono (x' + 1) x (by omega) (by omega)
        omega
      · have hstep := splitX_prev_step k M hposX x hxk
        have hm := hmono (x + 1) x' (by omega) (by omega)
        omega
    subst hx_eq
    have hr_eq : r' = r := by omega
    subst hr_eq
    rfl
  exact ⟨hprev0, hprevk, hk_le_m, hlt_m, hex_uniq⟩

private lemma splitX_spec (k : ℕ) (M : List (ℕ × ℕ × ℕ))
    (hval : valid3DM k M)
    (hposX : ∀ x < k, 1 ≤ (M.filter fun t => decide (t.1 = x)).length) :
    let M' := splitX k M
    valid3DM M.length M' ∧
    (∀ i < M.length, 1 ≤ (M'.filter fun t => decide (t.1 = i)).length ∧
                     (M'.filter fun t => decide (t.1 = i)).length ≤ 3) ∧
    (∀ y < k, (M'.filter fun t => decide (t.2.1 = y)).length =
              (M.filter fun t => decide (t.2.1 = y)).length) ∧
    (∀ y, k ≤ y → y < M.length → (M'.filter fun t => decide (t.2.1 = y)).length = 2) ∧
    (∀ z < k, (M'.filter fun t => decide (t.2.2 = z)).length =
              (M.filter fun t => decide (t.2.2 = z)).length) ∧
    (∀ z, k ≤ z → z < M.length → (M'.filter fun t => decide (t.2.2 = z)).length = 2) ∧
    (has3DMK M.length M' ↔ has3DMK k M) := by
  intro M'
  obtain ⟨hprev0, hprevk, hk_le_m, hlt_m, hex_uniq⟩ := splitX_prev_bounds k M hval hposX
  let orig := (List.range M.length).map fun i => (i, (M[i]?.getD (0, 0, 0)).2.1, (M[i]?.getD (0, 0, 0)).2.2)
  let bypassX := fun x => (List.range ((splitLx M x).length - 1)).flatMap fun r =>
    let v := k + splitPrev M x + r
    [((splitLx M x)[r]?.getD 0, v, v), ((splitLx M x)[r + 1]?.getD 0, v, v)]
  let bypass := (List.range k).flatMap bypassX
  have hM'_eq : M' = orig ++ bypass := rfl
  have hlx_lt : ∀ x, ∀ i ∈ splitLx M x, i < M.length := fun x i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hlx_x : ∀ x, ∀ i ∈ splitLx M x, (M[i]?.getD (0, 0, 0)).1 = x :=
    fun x i hi => decide_eq_true_eq.mp (List.mem_filter.mp hi).2
  have hlx_nodup : ∀ x, (splitLx M x).Nodup := fun x => List.nodup_range.filter _
  -- 1. valid3DM M.length M'
  have hval' : valid3DM M.length M' := by
    intro t ht
    rw [hM'_eq, List.mem_append] at ht
    rcases ht with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
      have him : i < M.length := List.mem_range.mp hi
      have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
        rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
      have hb := hval _ hmem
      dsimp only; exact ⟨him, by omega, by omega⟩
    · rcases List.mem_flatMap.mp h2 with ⟨x, hx, hbx⟩
      have hxk : x < k := List.mem_range.mp hx
      rcases List.mem_flatMap.mp hbx with ⟨r, hr, htr⟩
      have hrl : r < (splitLx M x).length - 1 := List.mem_range.mp hr
      have hv : k + splitPrev M x + r < M.length := hlt_m x hxk r hrl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
      rcases htr with rfl | rfl
      · have hr0 : r < (splitLx M x).length := by omega
        have hmem : (splitLx M x)[r]?.getD 0 ∈ splitLx M x := by
          rw [List.getElem?_eq_getElem hr0, Option.getD_some]; exact List.getElem_mem hr0
        exact ⟨hlx_lt x _ hmem, hv, hv⟩
      · have hr1 : r + 1 < (splitLx M x).length := by omega
        have hmem : (splitLx M x)[r + 1]?.getD 0 ∈ splitLx M x := by
          rw [List.getElem?_eq_getElem hr1, Option.getD_some]; exact List.getElem_mem hr1
        exact ⟨hlx_lt x _ hmem, hv, hv⟩
  -- 2. X-degrees of M' are in [1, 3]
  have hdegX : ∀ i < M.length, 1 ≤ (M'.filter fun t => decide (t.1 = i)).length ∧
      (M'.filter fun t => decide (t.1 = i)).length ≤ 3 := by
    intro i him
    rw [hM'_eq, List.filter_append, List.length_append]
    have horig_i : (orig.filter fun t => decide (t.1 = i)).length = 1 := by
      simp only [orig, List.filter_map, List.length_map]
      have hfl : (List.range M.length).filter (fun j => decide (j = i)) = [i] := by
        have hnd : ((List.range M.length).filter (fun j => decide (j = i))).Nodup :=
          List.nodup_range.filter _
        have hsub : ∀ j, j ∈ (List.range M.length).filter (fun j => decide (j = i)) ↔ j = i := by
          intro j
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨him, rfl⟩⟩
        cases hl : (List.range M.length).filter (fun j => decide (j = i)) with
        | nil => have := (hsub i).mpr rfl; rw [hl] at this; simp at this
        | cons a tl =>
          have ha : a = i := (hsub a).mp (by rw [hl]; simp)
          subst ha
          cases tl with
          | nil => rfl
          | cons b tl' =>
            have hb : b = a := (hsub b).mp (by rw [hl]; simp)
            subst hb
            rw [hl, List.nodup_cons] at hnd
            simp at hnd
      change ((List.range M.length).filter (fun j => decide (j = i))).length = 1
      rw [hfl]; rfl
    have hbypass_le : (bypass.filter fun t => decide (t.1 = i)).length ≤ 2 := by
      set x₀ := (M[i]?.getD (0, 0, 0)).1
      have hx₀k : x₀ < k := by
        have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
          rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
        exact (hval _ hmem).1
      rw [filter_flatMap_len]
      have hother : ∀ x ∈ List.range k, x ≠ x₀ →
          ((bypassX x).filter fun t => decide (t.1 = i)).length = 0 := by
        intro x _ hne
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_flatMap.mp ht with ⟨r, hr, htr⟩
        have hrl : r < (splitLx M x).length - 1 := List.mem_range.mp hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl
        · have hr0 : r < (splitLx M x).length := by omega
          have hmem : (splitLx M x)[r]?.getD 0 ∈ splitLx M x := by
            rw [List.getElem?_eq_getElem hr0, Option.getD_some]; exact List.getElem_mem hr0
          have hx1 := hlx_x x _ hmem
          simp only [decide_eq_true_eq]
          intro heq; rw [heq] at hx1; exact hne hx1.symm
        · have hr1 : r + 1 < (splitLx M x).length := by omega
          have hmem : (splitLx M x)[r + 1]?.getD 0 ∈ splitLx M x := by
            rw [List.getElem?_eq_getElem hr1, Option.getD_some]; exact List.getElem_mem hr1
          have hx1 := hlx_x x _ hmem
          simp only [decide_eq_true_eq]
          intro heq; rw [heq] at hx1; exact hne hx1.symm
      rw [list_sum_single_eq (List.range k) List.nodup_range _ x₀ (List.mem_range.mpr hx₀k) hother]
      have him_lx : i ∈ splitLx M x₀ :=
        List.mem_filter.mpr ⟨List.mem_range.mpr him, decide_eq_true rfl⟩
      obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem him_lx
      rw [filter_flatMap_len]
      have hterm : ∀ r ∈ List.range ((splitLx M x₀).length - 1),
          (([((splitLx M x₀)[r]?.getD 0, k + splitPrev M x₀ + r, k + splitPrev M x₀ + r),
             ((splitLx M x₀)[r + 1]?.getD 0, k + splitPrev M x₀ + r, k + splitPrev M x₀ + r)].filter
            fun t => decide (t.1 = i)).length) ≤
          (if r = pos then 1 else 0) + (if r + 1 = pos then 1 else 0) := by
        intro r hr
        have hrl : r < (splitLx M x₀).length - 1 := List.mem_range.mp hr
        have hr0 : r < (splitLx M x₀).length := by omega
        have hr1 : r + 1 < (splitLx M x₀).length := by omega
        have hiff0 : ((splitLx M x₀)[r]?.getD 0 = i) ↔ r = pos := by
          rw [List.getElem?_eq_getElem hr0, Option.getD_some, ← hpos_eq]
          exact (List.Nodup.getElem_inj_iff (hlx_nodup x₀))
        have hiff1 : ((splitLx M x₀)[r + 1]?.getD 0 = i) ↔ r + 1 = pos := by
          rw [List.getElem?_eq_getElem hr1, Option.getD_some, ← hpos_eq]
          exact (List.Nodup.getElem_inj_iff (hlx_nodup x₀))
        simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, hiff0, hiff1]
        by_cases h0 : r = pos <;> by_cases h1 : r + 1 = pos <;> simp [h0, h1]
      have hle_sum : ∀ (L : List ℕ) (f g : ℕ → ℕ), (∀ a ∈ L, f a ≤ g a) →
          (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hfg
        induction L with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
          have h1 := hfg a (by simp)
          have h2 := ih (fun x hx => hfg x (by simp [hx]))
          omega
      have hsum_add : ∀ (L : List ℕ) (f g : ℕ → ℕ),
          (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
        intro L f g
        induction L with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      have hsum_ind : ∀ (n p : ℕ), ((List.range n).map fun r => if r = p then 1 else 0).sum ≤ 1 := by
        intro n p
        by_cases hp : p < n
        · have h1 := list_sum_single_eq (List.range n) List.nodup_range (fun r => if r = p then 1 else 0)
            p (List.mem_range.mpr hp) (fun r _ hne => if_neg hne)
          rw [h1]; simp
        · have h1 := list_sum_eq_const_mul (List.range n) (fun r => if r = p then 1 else 0) 0
            (fun r hr => if_neg (by have := List.mem_range.mp hr; omega))
          rw [h1]; simp
      have hsum_ind1 : ∀ (n p : ℕ), ((List.range n).map fun r => if r + 1 = p then 1 else 0).sum ≤ 1 := by
        intro n p
        by_cases hp : 1 ≤ p ∧ p - 1 < n
        · have h1 := list_sum_single_eq (List.range n) List.nodup_range (fun r => if r + 1 = p then 1 else 0)
            (p - 1) (List.mem_range.mpr hp.2) (fun r _ hne => if_neg (by omega))
          rw [h1]; split_ifs <;> omega
        · have h1 := list_sum_eq_const_mul (List.range n) (fun r => if r + 1 = p then 1 else 0) 0
            (fun r hr => if_neg (by have := List.mem_range.mp hr; omega))
          rw [h1]; simp
      have h1 := hle_sum _ _ _ hterm
      rw [hsum_add] at h1
      have h2 := hsum_ind ((splitLx M x₀).length - 1) pos
      have h3 := hsum_ind1 ((splitLx M x₀).length - 1) pos
      exact le_trans h1 (by omega)
    omega
  -- 3. Y-degrees and Z-degrees of M'
  have horig_Y : ∀ y, (orig.filter fun t => decide (t.2.1 = y)).length =
      (M.filter fun t => decide (t.2.1 = y)).length := by
    intro y
    simp only [orig, List.filter_map, List.length_map]
    exact filter_range_len_eq M (fun t => decide (t.2.1 = y))
  have horig_Z : ∀ z, (orig.filter fun t => decide (t.2.2 = z)).length =
      (M.filter fun t => decide (t.2.2 = z)).length := by
    intro z
    simp only [orig, List.filter_map, List.length_map]
    exact filter_range_len_eq M (fun t => decide (t.2.2 = z))
  have hbypass_YZ : ∀ (proj : ℕ × ℕ × ℕ → ℕ), (∀ a v, proj (a, v, v) = v) →
      (∀ v < k, (bypass.filter fun t => decide (proj t = v)).length = 0) ∧
      (∀ v, k ≤ v → v < M.length → (bypass.filter fun t => decide (proj t = v)).length = 2) := by
    intro proj hproj
    constructor
    · intro v hvk
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht
      rcases List.mem_flatMap.mp ht with ⟨x, _, hbx⟩
      rcases List.mem_flatMap.mp hbx with ⟨r, _, htr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
      rcases htr with rfl | rfl <;> (simp only [hproj, decide_eq_true_eq]; omega)
    · intro v hkv hvm
      obtain ⟨⟨x₀, r₀⟩, ⟨hx₀k, hr₀, heq₀⟩, huniq⟩ := hex_uniq v hkv hvm
      dsimp only at hx₀k hr₀ heq₀
      rw [filter_flatMap_len]
      have hotherX : ∀ x ∈ List.range k, x ≠ x₀ →
          ((bypassX x).filter fun t => decide (proj t = v)).length = 0 := by
        intro x hx hne
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_flatMap.mp ht with ⟨r, hr, htr⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl <;> (
          simp only [hproj, decide_eq_true_eq]
          intro heq
          have hp := huniq (x, r) ⟨List.mem_range.mp hx, List.mem_range.mp hr, heq⟩
          exact hne (congrArg Prod.fst hp))
      rw [list_sum_single_eq (List.range k) List.nodup_range _ x₀ (List.mem_range.mpr hx₀k) hotherX]
      rw [filter_flatMap_len]
      have hotherR : ∀ r ∈ List.range ((splitLx M x₀).length - 1), r ≠ r₀ →
          (([((splitLx M x₀)[r]?.getD 0, k + splitPrev M x₀ + r, k + splitPrev M x₀ + r),
             ((splitLx M x₀)[r + 1]?.getD 0, k + splitPrev M x₀ + r, k + splitPrev M x₀ + r)].filter
            fun t => decide (proj t = v)).length) = 0 := by
        intro r _ hne
        simp only [List.filter_cons, List.filter_nil, hproj]
        have hne' : k + splitPrev M x₀ + r ≠ v := by omega
        simp [hne']
      rw [list_sum_single_eq (List.range ((splitLx M x₀).length - 1)) List.nodup_range _ r₀
        (List.mem_range.mpr hr₀) hotherR]
      simp only [List.filter_cons, List.filter_nil, hproj, heq₀, decide_true, ↓reduceIte,
        List.length_cons, List.length_nil]
  have hY_lt : ∀ y < k, (M'.filter fun t => decide (t.2.1 = y)).length =
      (M.filter fun t => decide (t.2.1 = y)).length := by
    intro y hy
    rw [hM'_eq, List.filter_append, List.length_append, horig_Y, (hbypass_YZ (fun t => t.2.1) (fun _ _ => rfl)).1 y hy]
    omega
  have hY_ge : ∀ y, k ≤ y → y < M.length → (M'.filter fun t => decide (t.2.1 = y)).length = 2 := by
    intro y hky hym
    rw [hM'_eq, List.filter_append, List.length_append, horig_Y, (hbypass_YZ (fun t => t.2.1) (fun _ _ => rfl)).2 y hky hym]
    have h0 : (M.filter fun t => decide (t.2.1 = y)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht; simp only [decide_eq_true_eq]; have := (hval t ht).2.1; omega
    omega
  have hZ_lt : ∀ z < k, (M'.filter fun t => decide (t.2.2 = z)).length =
      (M.filter fun t => decide (t.2.2 = z)).length := by
    intro z hz
    rw [hM'_eq, List.filter_append, List.length_append, horig_Z, (hbypass_YZ (fun t => t.2.2) (fun _ _ => rfl)).1 z hz]
    omega
  have hZ_ge : ∀ z, k ≤ z → z < M.length → (M'.filter fun t => decide (t.2.2 = z)).length = 2 := by
    intro z hkz hzm
    rw [hM'_eq, List.filter_append, List.length_append, horig_Z, (hbypass_YZ (fun t => t.2.2) (fun _ _ => rfl)).2 z hkz hzm]
    have h0 : (M.filter fun t => decide (t.2.2 = z)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht; simp only [decide_eq_true_eq]; have := (hval t ht).2.2; omega
    omega
  -- 4. Exact matching equivalence: has3DMK M.length M' ↔ has3DMK k M
  have horig_len : orig.length = M.length := by simp [orig]
  have hlen_bx : ∀ x, (bypassX x).length = 2 * ((splitLx M x).length - 1) := by
    intro x
    have hfm : ∀ n (f : ℕ → List (ℕ × ℕ × ℕ)), (∀ r < n, (f r).length = 2) →
        ((List.range n).flatMap f).length = 2 * n := by
      intro n f hf
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            ih (fun r hr => hf r (by omega)), hf n (by omega)]
        omega
    exact hfm _ _ (fun _ _ => rfl)
  have hsum_bp : ∀ n ≤ k, ((List.range n).flatMap bypassX).length = 2 * splitPrev M n := by
    intro n hn
    induction n with
    | zero => simp [hprev0]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
          ih (by omega), hlen_bx n, splitX_prev_step k M hposX n (by omega)]
      omega
  have hbypass_len : bypass.length = 2 * (M.length - k) := by
    change ((List.range k).flatMap bypassX).length = 2 * (M.length - k)
    rw [hsum_bp k le_rfl, hprevk]
  have hbypass_get : ∀ x < k, ∀ r < (splitLx M x).length - 1,
      bypass[2 * (splitPrev M x + r)]? = some ((splitLx M x)[r]?.getD 0, k + splitPrev M x + r, k + splitPrev M x + r) ∧
      bypass[2 * (splitPrev M x + r) + 1]? = some ((splitLx M x)[r + 1]?.getD 0, k + splitPrev M x + r, k + splitPrev M x + r) := by
    intro x hxk r hr
    have hsplit_k : List.range k = List.range x ++ [x] ++ (List.range (k - x - 1)).map (· + (x + 1)) := by
      refine List.ext_getElem (by simp; omega) (fun t h1 h2 => ?_)
      simp only [List.getElem_range]
      by_cases htx : t < x
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [htx]), List.getElem_range]
      · by_cases hteq : t = x
        · subst hteq; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton, List.getElem_map, List.getElem_range]
          omega
    have hpref_len : ((List.range x).flatMap bypassX).length = 2 * splitPrev M x := hsum_bp x (by omega)
    have hbx_get : ∀ s < (splitLx M x).length - 1,
        (bypassX x)[2 * s]? = some ((splitLx M x)[s]?.getD 0, k + splitPrev M x + s, k + splitPrev M x + s) ∧
        (bypassX x)[2 * s + 1]? = some ((splitLx M x)[s + 1]?.getD 0, k + splitPrev M x + s, k + splitPrev M x + s) := by
      intro s hs
      have hgen : ∀ n (f : ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)), ∀ s < n,
          ((List.range n).flatMap fun u => [(f u).1, (f u).2])[2 * s]? = some (f s).1 ∧
          ((List.range n).flatMap fun u => [(f u).1, (f u).2])[2 * s + 1]? = some (f s).2 := by
        intro n f
        induction n with
        | zero => intro s hs; omega
        | succ n ih =>
          intro s hs
          have hlen_n : ((List.range n).flatMap fun u => [(f u).1, (f u).2]).length = 2 * n := by
            clear ih hs s
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, ihn]; simp; omega
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          by_cases hsn : s < n
          · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
            exact ih s hsn
          · have hseq : s = n := by omega
            subst hseq
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            simp [hlen_n]
      exact hgen ((splitLx M x).length - 1)
        (fun u => (((splitLx M x)[u]?.getD 0, k + splitPrev M x + u, k + splitPrev M x + u),
                   ((splitLx M x)[u + 1]?.getD 0, k + splitPrev M x + u, k + splitPrev M x + u))) s hs
    have hbp_rw : bypass = ((List.range x).flatMap bypassX) ++ (bypassX x ++
        (((List.range (k - x - 1)).map (· + (x + 1))).flatMap bypassX)) := by
      simp only [bypass, hsplit_k, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    have hbx_len := hlen_bx x
    have hi0 : 2 * (splitPrev M x + r) = ((List.range x).flatMap bypassX).length + 2 * r := by rw [hpref_len]; omega
    have hi1 : 2 * (splitPrev M x + r) + 1 = ((List.range x).flatMap bypassX).length + (2 * r + 1) := by rw [hpref_len]; omega
    constructor
    · rw [hbp_rw, hi0, List.getElem?_append_right (by omega)]
      have hs0 : ((List.range x).flatMap bypassX).length + 2 * r - ((List.range x).flatMap bypassX).length = 2 * r := by omega
      rw [hs0, List.getElem?_append_left (by omega)]
      exact (hbx_get r hr).1
    · rw [hbp_rw, hi1, List.getElem?_append_right (by omega)]
      have hs1 : ((List.range x).flatMap bypassX).length + (2 * r + 1) - ((List.range x).flatMap bypassX).length = 2 * r + 1 := by omega
      rw [hs1, List.getElem?_append_left (by omega)]
      exact (hbx_get r hr).2
  have hiff : has3DMK M.length M' ↔ has3DMK k M := by
    classical
    constructor
    · rintro ⟨T', hT'sub, hT'card, hT'disj⟩
      let T0 := T'.filter (· < M.length)
      have hT0_sub : T0 ⊆ Finset.range M.length := fun i hi =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      have hT0_get : ∀ i ∈ T0, M'[i]?.getD (0, 0, 0) =
          (i, (M[i]?.getD (0, 0, 0)).2.1, (M[i]?.getD (0, 0, 0)).2.2) := by
        intro i hi
        have him : i < M.length := (Finset.mem_filter.mp hi).2
        rw [hM'_eq, List.getElem?_append_left (by omega)]
        simp [orig, List.getElem?_range him]
      have hY_surj : Finset.range k ⊆ T0.image (fun i => (M[i]?.getD (0, 0, 0)).2.1) := by
        let fY : ℕ → ℕ := fun j => (M'[j]?.getD (0, 0, 0)).2.1
        have hY_sub : T'.image fY ⊆ Finset.range M.length := by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          have hjm : j < M'.length := Finset.mem_range.mp (hT'sub hj)
          have hmem : M'[j]?.getD (0, 0, 0) ∈ M' := by
            rw [List.getElem?_eq_getElem hjm, Option.getD_some]; exact List.getElem_mem hjm
          exact Finset.mem_range.mpr (hval' _ hmem).2.1
        have hY_inj : Set.InjOn fY (T' : Set ℕ) := by
          intro i hi j hj heq; by_contra hne; exact (hT'disj i hi j hj hne).2.1 heq
        have hY_eq : T'.image fY = Finset.range M.length :=
          Finset.eq_of_subset_of_card_le hY_sub (by rw [Finset.card_image_of_injOn hY_inj, Finset.card_range, hT'card])
        intro y hy
        have hyk : y < k := Finset.mem_range.mp hy
        have hym : y ∈ T'.image fY := by rw [hY_eq]; exact Finset.mem_range.mpr (by omega)
        obtain ⟨j, hjT', hfj⟩ := Finset.mem_image.mp hym
        have hjm : j < M.length := by
          by_contra hge
          push Not at hge
          have hjl : j < M'.length := Finset.mem_range.mp (hT'sub hjT')
          have hmem_bp : M'[j]?.getD (0, 0, 0) ∈ bypass := by
            rw [hM'_eq, List.getElem?_append_right (by omega)]
            have hidx : j - orig.length < bypass.length := by rw [hM'_eq, List.length_append] at hjl; omega
            rw [List.getElem?_eq_getElem hidx, Option.getD_some]
            exact List.getElem_mem hidx
          rcases List.mem_flatMap.mp hmem_bp with ⟨x, _, hbx⟩
          rcases List.mem_flatMap.mp hbx with ⟨r, _, htr⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
          dsimp only [fY] at hfj
          rcases htr with heq | heq <;> (rw [heq] at hfj; dsimp only at hfj; omega)
        have hj0 : j ∈ T0 := Finset.mem_filter.mpr ⟨hjT', hjm⟩
        have hgj := hT0_get j hj0
        refine Finset.mem_image.mpr ⟨j, hj0, ?_⟩
        dsimp only [fY] at hfj
        rw [hgj] at hfj
        exact hfj
      have hT0_Y_inj : Set.InjOn (fun i => (M[i]?.getD (0, 0, 0)).2.1) (T0 : Set ℕ) := by
        intro i hi j hj heq
        by_contra hne
        have hd := (hT'disj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne).2.1
        rw [hT0_get i hi, hT0_get j hj] at hd
        exact hd heq
      have hT0_Y_sub : T0.image (fun i => (M[i]?.getD (0, 0, 0)).2.1) ⊆ Finset.range k := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        have him : i < M.length := (Finset.mem_filter.mp hi).2
        have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
          rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
        exact Finset.mem_range.mpr (hval _ hmem).2.1
      have hT0_card : T0.card = k := by
        have heq := Finset.Subset.antisymm hT0_Y_sub hY_surj
        rw [← Finset.card_image_of_injOn hT0_Y_inj, heq, Finset.card_range]
      have hT0_X_inj : ∀ i ∈ T0, ∀ j ∈ T0, i ≠ j →
          (M[i]?.getD (0, 0, 0)).1 ≠ (M[j]?.getD (0, 0, 0)).1 := by
        intro i hi j hj hne hxeq
        set x := (M[i]?.getD (0, 0, 0)).1
        have him : i < M.length := (Finset.mem_filter.mp hi).2
        have hjm : j < M.length := (Finset.mem_filter.mp hj).2
        have hxk : x < k := by
          have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
            rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
          exact (hval _ hmem).1
        let fY : ℕ → ℕ := fun idx => (M'[idx]?.getD (0, 0, 0)).2.1
        let fX : ℕ → ℕ := fun idx => (M'[idx]?.getD (0, 0, 0)).1
        have hY_sub : T'.image fY ⊆ Finset.range M.length := by
          intro y hy
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
          have hl : idx < M'.length := Finset.mem_range.mp (hT'sub hidx)
          have hmem : M'[idx]?.getD (0, 0, 0) ∈ M' := by
            rw [List.getElem?_eq_getElem hl, Option.getD_some]; exact List.getElem_mem hl
          exact Finset.mem_range.mpr (hval' _ hmem).2.1
        have hY_inj : Set.InjOn fY (T' : Set ℕ) := by
          intro a ha b hb heq; by_contra hab; exact (hT'disj a ha b hb hab).2.1 heq
        have hY_eq : T'.image fY = Finset.range M.length :=
          Finset.eq_of_subset_of_card_le hY_sub (by rw [Finset.card_image_of_injOn hY_inj, Finset.card_range, hT'card])
        let Vset : Finset ℕ := (Finset.range ((splitLx M x).length - 1)).image (fun r => k + splitPrev M x + r)
        have hVset_card : Vset.card = (splitLx M x).length - 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
        let Tbp : Finset ℕ := T'.filter (fun idx => fY idx ∈ Vset)
        have hTbp_card : Tbp.card = (splitLx M x).length - 1 := by
          have himg : Tbp.image fY = Vset := by
            ext v; simp only [Tbp, Finset.mem_image, Finset.mem_filter]; constructor
            · rintro ⟨idx, ⟨_, hv⟩, rfl⟩; exact hv
            · intro hv
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
              have hv_lt : k + splitPrev M x + r < M.length := hlt_m x hxk r (Finset.mem_range.mp hr)
              have hvm : k + splitPrev M x + r ∈ T'.image fY := by rw [hY_eq]; exact Finset.mem_range.mpr hv_lt
              obtain ⟨idx, hidx, hfeq⟩ := Finset.mem_image.mp hvm
              exact ⟨idx, ⟨hidx, hfeq.symm ▸ hv⟩, hfeq⟩
          rw [← hVset_card, ← himg, Finset.card_image_of_injOn (hY_inj.mono (Finset.filter_subset _ _))]
        have hTbp_prop : ∀ idx ∈ Tbp, M.length ≤ idx ∧ fX idx ∈ splitLx M x := by
          intro idx hidx
          obtain ⟨hidxT', hfv⟩ := Finset.mem_filter.mp hidx
          obtain ⟨r, hr, hfeq⟩ := Finset.mem_image.mp hfv
          have hrl : r < (splitLx M x).length - 1 := Finset.mem_range.mp hr
          have hge_m : M.length ≤ idx := by
            by_contra hlt
            push Not at hlt
            have hidx0 : idx ∈ T0 := Finset.mem_filter.mpr ⟨hidxT', hlt⟩
            have hg := hT0_get idx hidx0
            have hmem : M[idx]?.getD (0, 0, 0) ∈ M := by
              rw [List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
            have hylt := (hval _ hmem).2.1
            dsimp only [fY] at hfeq
            rw [hg] at hfeq; dsimp only at hfeq; omega
          have hjl : idx < M'.length := Finset.mem_range.mp (hT'sub hidxT')
          have hmem_bp : M'[idx]?.getD (0, 0, 0) ∈ bypass := by
            rw [hM'_eq, List.getElem?_append_right (by omega)]
            have hsub : idx - orig.length < bypass.length := by rw [hM'_eq, List.length_append] at hjl; omega
            rw [List.getElem?_eq_getElem hsub, Option.getD_some]; exact List.getElem_mem hsub
          rcases List.mem_flatMap.mp hmem_bp with ⟨x', hx', hbx'⟩
          rcases List.mem_flatMap.mp hbx' with ⟨r', hr', htr'⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at htr'
          have hv_lt : k + splitPrev M x + r < M.length := hlt_m x hxk r hrl
          obtain ⟨_, _, huniq⟩ := hex_uniq (k + splitPrev M x + r) (by omega) hv_lt
          rcases htr' with hteq | hteq
          · have hyeq : k + splitPrev M x' + r' = k + splitPrev M x + r := by
              dsimp only [fY] at hfeq; rw [hteq] at hfeq; exact hfeq.symm
            have hpair1 := huniq (x', r') ⟨List.mem_range.mp hx', List.mem_range.mp hr', hyeq⟩
            have hpair2 := huniq (x, r) ⟨hxk, hrl, rfl⟩
            have hx'eq : x' = x := (congrArg Prod.fst hpair1).trans (congrArg Prod.fst hpair2).symm
            subst hx'eq
            have hr'0 : r' < (splitLx M x).length := by have := List.mem_range.mp hr'; omega
            refine ⟨hge_m, ?_⟩
            dsimp only [fX]; rw [hteq]
            rw [List.getElem?_eq_getElem hr'0, Option.getD_some]; exact List.getElem_mem hr'0
          · have hyeq : k + splitPrev M x' + r' = k + splitPrev M x + r := by
              dsimp only [fY] at hfeq; rw [hteq] at hfeq; exact hfeq.symm
            have hpair1 := huniq (x', r') ⟨List.mem_range.mp hx', List.mem_range.mp hr', hyeq⟩
            have hpair2 := huniq (x, r) ⟨hxk, hrl, rfl⟩
            have hx'eq : x' = x := (congrArg Prod.fst hpair1).trans (congrArg Prod.fst hpair2).symm
            subst hx'eq
            have hr'1 : r' + 1 < (splitLx M x).length := by have := List.mem_range.mp hr'; omega
            refine ⟨hge_m, ?_⟩
            dsimp only [fX]; rw [hteq]
            rw [List.getElem?_eq_getElem hr'1, Option.getD_some]; exact List.getElem_mem hr'1
        let S := Tbp ∪ {i, j}
        have hS_sub : S ⊆ T' := by
          intro a ha
          rcases Finset.mem_union.mp ha with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact (Finset.mem_filter.mp hi).1
            · exact (Finset.mem_filter.mp hj).1
        have hdisj_ij : Disjoint Tbp {i, j} := by
          rw [Finset.disjoint_right]
          intro a ha hbp
          have hge := (hTbp_prop a hbp).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> omega
        have hS_card : S.card = (splitLx M x).length + 1 := by
          rw [Finset.card_union_of_disjoint hdisj_ij, hTbp_card, Finset.card_pair hne]
          have hpos : 1 ≤ (splitLx M x).length := by rw [splitLx_length]; exact hposX x hxk
          omega
        have hX_inj : Set.InjOn fX (S : Set ℕ) := by
          intro a ha b hb heq; by_contra hab; exact (hT'disj a (hS_sub ha) b (hS_sub hb) hab).1 heq
        have hX_sub : S.image fX ⊆ (splitLx M x).toFinset := by
          intro u hu
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          rw [List.mem_toFinset]
          rcases Finset.mem_union.mp ha with h1 | h2
          · exact (hTbp_prop a h1).2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · dsimp only [fX]; rw [hT0_get a hi]
              exact List.mem_filter.mpr ⟨List.mem_range.mpr him, decide_eq_true rfl⟩
            · dsimp only [fX]; rw [hT0_get a hj]
              exact List.mem_filter.mpr ⟨List.mem_range.mpr hjm, decide_eq_true hxeq.symm⟩
        have hle := Finset.card_le_card hX_sub
        rw [Finset.card_image_of_injOn hX_inj, List.toFinset_card_of_nodup (hlx_nodup x), hS_card] at hle
        omega
      refine ⟨T0, hT0_sub, hT0_card, fun i hi j hj hne => ?_⟩
      have hd := hT'disj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      rw [hT0_get i hi, hT0_get j hj] at hd
      exact ⟨hT0_X_inj i hi j hj hne, hd.2.1, hd.2.2⟩
    · rintro ⟨T, hTsub, hTcard, hTdisj⟩
      have hX_surj : Finset.range k ⊆ T.image (fun i => (M[i]?.getD (0, 0, 0)).1) := by
        have hsub : T.image (fun i => (M[i]?.getD (0, 0, 0)).1) ⊆ Finset.range k := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have him : i < M.length := Finset.mem_range.mp (hTsub hi)
          have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
            rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
          exact Finset.mem_range.mpr (hval _ hmem).1
        have hinj : Set.InjOn (fun i => (M[i]?.getD (0, 0, 0)).1) (T : Set ℕ) := by
          intro i hi j hj heq; by_contra hne; exact (hTdisj i hi j hj hne).1 heq
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hTcard])).symm.subset
      have hex_pos : ∀ x : ℕ, x < k →
          ∃ p : ℕ, p < (splitLx M x).length ∧ (splitLx M x)[p]?.getD 0 ∈ T := by
        intro x hx
        obtain ⟨i, hiT, hix⟩ := Finset.mem_image.mp (hX_surj (Finset.mem_range.mpr hx))
        have him : i < M.length := Finset.mem_range.mp (hTsub hiT)
        have hilx : i ∈ splitLx M x := List.mem_filter.mpr ⟨List.mem_range.mpr him, decide_eq_true hix⟩
        obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem hilx
        refine ⟨p, hp_lt, ?_⟩
        rw [List.getElem?_eq_getElem hp_lt, Option.getD_some, hp_eq]
        exact hiT
      let pos : ℕ → ℕ := fun x => if hx : x < k then Classical.choose (hex_pos x hx) else 0
      have hpos : ∀ x, (hx : x < k) → pos x < (splitLx M x).length ∧ (splitLx M x)[pos x]?.getD 0 ∈ T := by
        intro x hx; simp only [pos, dif_pos hx]; exact Classical.choose_spec (hex_pos x hx)
      let bpIdx : ℕ × ℕ → ℕ := fun p =>
        M.length + 2 * (splitPrev M p.1 + p.2) + (if p.2 < pos p.1 then 0 else 1)
      let pairs : Finset (ℕ × ℕ) :=
        (Finset.range k).biUnion fun x => (Finset.range ((splitLx M x).length - 1)).image (fun r => (x, r))
      let Tbp : Finset ℕ := pairs.image bpIdx
      let T' : Finset ℕ := T ∪ Tbp
      have hbp_get : ∀ x < k, ∀ r < (splitLx M x).length - 1,
          bpIdx (x, r) < M'.length ∧
          M'[bpIdx (x, r)]?.getD (0, 0, 0) =
            ((splitLx M x)[if r < pos x then r else r + 1]?.getD 0, k + splitPrev M x + r, k + splitPrev M x + r) := by
        intro x hxk r hr
        have hlt_v := hlt_m x hxk r hr
        have hlt_bp : 2 * (splitPrev M x + r) + (if r < pos x then 0 else 1) < bypass.length := by
          rw [hbypass_len]; split_ifs <;> omega
        have hlt_M' : bpIdx (x, r) < M'.length := by
          rw [hM'_eq, List.length_append, horig_len]; dsimp only [bpIdx]; omega
        refine ⟨hlt_M', ?_⟩
        rw [hM'_eq, List.getElem?_append_right (by dsimp only [bpIdx]; omega)]
        have hsub : bpIdx (x, r) - orig.length = 2 * (splitPrev M x + r) + (if r < pos x then 0 else 1) := by
          dsimp only [bpIdx]; rw [horig_len]; omega
        rw [hsub]
        obtain ⟨hg0, hg1⟩ := hbypass_get x hxk r hr
        split_ifs <;> simp [hg0, hg1]
      have hbp_inj : Set.InjOn bpIdx (pairs : Set (ℕ × ℕ)) := by
        rintro ⟨x₁, r₁⟩ h1 ⟨x₂, r₂⟩ h2 heq
        simp only [pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨_, hx1, _, hr1, h1eq⟩
        rcases h2 with ⟨_, hx2, _, hr2, h2eq⟩
        cases h1eq; cases h2eq
        have hsum_eq : splitPrev M x₁ + r₁ = splitPrev M x₂ + r₂ := by
          dsimp only [bpIdx] at heq; split_ifs at heq <;> omega
        obtain ⟨_, _, huniq⟩ := hex_uniq (k + splitPrev M x₁ + r₁) (by omega) (hlt_m x₁ hx1 r₁ hr1)
        have hp1 := huniq (x₁, r₁) ⟨hx1, hr1, rfl⟩
        have hp2 := huniq (x₂, r₂) ⟨hx2, hr2, by dsimp only; omega⟩
        exact hp1.trans hp2.symm
      have hpairs_card : pairs.card = M.length - k := by
        have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
            (fun x => (Finset.range ((splitLx M x).length - 1)).image (fun r => (x, r))) := by
          intro x₁ _ x₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨r₂, _, h2eq⟩ := Finset.mem_image.mp h2
          exact hne (congrArg Prod.fst h2eq).symm
        rw [Finset.card_biUnion hdisj]
        have hterm : ∀ x ∈ Finset.range k,
            ((Finset.range ((splitLx M x).length - 1)).image (fun r => (x, r))).card = (splitLx M x).length - 1 := by
          intro x _
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_range]
        rw [Finset.sum_congr rfl hterm]
        have hsum_eq : ∀ n ≤ k, ∑ x ∈ Finset.range n, ((splitLx M x).length - 1) = splitPrev M n := by
          intro n hn
          induction n with
          | zero => simp [hprev0]
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn (by omega), splitX_prev_step k M hposX n (by omega)]
        rw [hsum_eq k le_rfl, hprevk]
      have hdisj_T : Disjoint T Tbp := by
        rw [Finset.disjoint_left]
        intro i hi hbp
        have him : i < M.length := Finset.mem_range.mp (hTsub hi)
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hbp
        dsimp only [bpIdx] at him; omega
      have hT'_sub : T' ⊆ Finset.range M'.length := by
        intro idx hidx
        rw [Finset.mem_range]
        rcases Finset.mem_union.mp hidx with h1 | h2
        · have him : idx < M.length := Finset.mem_range.mp (hTsub h1)
          rw [hM'_eq, List.length_append, horig_len]; omega
        · obtain ⟨⟨x, r⟩, hxr, rfl⟩ := Finset.mem_image.mp h2
          simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hxr
          rcases hxr with ⟨_, hx, _, hr, heq⟩
          cases heq
          exact (hbp_get x hx r hr).1
      have hT'_card : T'.card = M.length := by
        rw [Finset.card_union_of_disjoint hdisj_T, hTcard, Finset.card_image_of_injOn hbp_inj, hpairs_card]
        omega
      have horig_get : ∀ i ∈ T, M'[i]?.getD (0, 0, 0) =
          (i, (M[i]?.getD (0, 0, 0)).2.1, (M[i]?.getD (0, 0, 0)).2.2) := by
        intro i hi
        have him : i < M.length := Finset.mem_range.mp (hTsub hi)
        rw [hM'_eq, List.getElem?_append_left (by omega)]
        simp [orig, List.getElem?_range him]
      refine ⟨T', hT'_sub, hT'_card, fun idx₁ h1 idx₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1T | h1bp <;> rcases Finset.mem_union.mp h2 with h2T | h2bp
      · rw [horig_get idx₁ h1T, horig_get idx₂ h2T]
        have hd := hTdisj idx₁ h1T idx₂ h2T hne
        exact ⟨hne, hd.2.1, hd.2.2⟩
      · obtain ⟨⟨x₂, r₂⟩, hxr₂, rfl⟩ := Finset.mem_image.mp h2bp
        simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hxr₂
        rcases hxr₂ with ⟨_, hx₂, _, hr₂, heq₂⟩; cases heq₂
        rw [horig_get idx₁ h1T, (hbp_get x₂ hx₂ r₂ hr₂).2]
        have him₁ : idx₁ < M.length := Finset.mem_range.mp (hTsub h1T)
        have hmem₁ : M[idx₁]?.getD (0, 0, 0) ∈ M := by
          rw [List.getElem?_eq_getElem him₁, Option.getD_some]; exact List.getElem_mem him₁
        have hb₁ := hval _ hmem₁
        have hx_ne : idx₁ ≠ (splitLx M x₂)[if r₂ < pos x₂ then r₂ else r₂ + 1]?.getD 0 := by
          intro hsame
          have hpos_spec := hpos x₂ hx₂
          set idx₂' := (splitLx M x₂)[if r₂ < pos x₂ then r₂ else r₂ + 1]?.getD 0
          have hlt2 : (if r₂ < pos x₂ then r₂ else r₂ + 1) < (splitLx M x₂).length := by split_ifs <;> omega
          have hmem2 : idx₂' ∈ splitLx M x₂ := by
            dsimp only [idx₂']; rw [List.getElem?_eq_getElem hlt2, Option.getD_some]; exact List.getElem_mem hlt2
          have hpos_ne : (if r₂ < pos x₂ then r₂ else r₂ + 1) ≠ pos x₂ := by split_ifs <;> omega
          have hne_val : idx₂' ≠ (splitLx M x₂)[pos x₂]?.getD 0 := by
            dsimp only [idx₂']
            rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hpos_spec.1, Option.getD_some, Option.getD_some]
            intro heq
            exact hpos_ne ((List.Nodup.getElem_inj_iff (hlx_nodup x₂)).mp heq)
          have hx1_eq : (M[idx₁]?.getD (0, 0, 0)).1 = x₂ := by rw [hsame]; exact hlx_x x₂ _ hmem2
          have hxpos_eq : (M[(splitLx M x₂)[pos x₂]?.getD 0]?.getD (0, 0, 0)).1 = x₂ := by
            apply hlx_x x₂
            rw [List.getElem?_eq_getElem hpos_spec.1, Option.getD_some]; exact List.getElem_mem hpos_spec.1
          have hi_ne : idx₁ ≠ (splitLx M x₂)[pos x₂]?.getD 0 := by rw [hsame]; exact hne_val
          exact (hTdisj idx₁ h1T _ hpos_spec.2 hi_ne).1 (hx1_eq.trans hxpos_eq.symm)
        have hby1 := hb₁.2.1
        have hbz1 := hb₁.2.2
        dsimp only; exact ⟨hx_ne, by omega, by omega⟩
      · obtain ⟨⟨x₁, r₁⟩, hxr₁, rfl⟩ := Finset.mem_image.mp h1bp
        simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hxr₁
        rcases hxr₁ with ⟨_, hx₁, _, hr₁, heq₁⟩; cases heq₁
        rw [horig_get idx₂ h2T, (hbp_get x₁ hx₁ r₁ hr₁).2]
        have him₂ : idx₂ < M.length := Finset.mem_range.mp (hTsub h2T)
        have hmem₂ : M[idx₂]?.getD (0, 0, 0) ∈ M := by
          rw [List.getElem?_eq_getElem him₂, Option.getD_some]; exact List.getElem_mem him₂
        have hb₂ := hval _ hmem₂
        have hx_ne : (splitLx M x₁)[if r₁ < pos x₁ then r₁ else r₁ + 1]?.getD 0 ≠ idx₂ := by
          intro hsame
          have hpos_spec := hpos x₁ hx₁
          set idx₁' := (splitLx M x₁)[if r₁ < pos x₁ then r₁ else r₁ + 1]?.getD 0
          have hlt1 : (if r₁ < pos x₁ then r₁ else r₁ + 1) < (splitLx M x₁).length := by split_ifs <;> omega
          have hmem1 : idx₁' ∈ splitLx M x₁ := by
            dsimp only [idx₁']; rw [List.getElem?_eq_getElem hlt1, Option.getD_some]; exact List.getElem_mem hlt1
          have hpos_ne : (if r₁ < pos x₁ then r₁ else r₁ + 1) ≠ pos x₁ := by split_ifs <;> omega
          have hne_val : idx₁' ≠ (splitLx M x₁)[pos x₁]?.getD 0 := by
            dsimp only [idx₁']
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hpos_spec.1, Option.getD_some, Option.getD_some]
            intro heq
            exact hpos_ne ((List.Nodup.getElem_inj_iff (hlx_nodup x₁)).mp heq)
          have hx2_eq : (M[idx₂]?.getD (0, 0, 0)).1 = x₁ := by rw [← hsame]; exact hlx_x x₁ _ hmem1
          have hxpos_eq : (M[(splitLx M x₁)[pos x₁]?.getD 0]?.getD (0, 0, 0)).1 = x₁ := by
            apply hlx_x x₁
            rw [List.getElem?_eq_getElem hpos_spec.1, Option.getD_some]; exact List.getElem_mem hpos_spec.1
          have hi_ne : idx₂ ≠ (splitLx M x₁)[pos x₁]?.getD 0 := by rw [← hsame]; exact hne_val
          exact (hTdisj idx₂ h2T _ hpos_spec.2 hi_ne).1 (hx2_eq.trans hxpos_eq.symm)
        have hby2 := hb₂.2.1
        have hbz2 := hb₂.2.2
        dsimp only; exact ⟨hx_ne, by omega, by omega⟩
      · obtain ⟨⟨x₁, r₁⟩, hxr₁, rfl⟩ := Finset.mem_image.mp h1bp
        obtain ⟨⟨x₂, r₂⟩, hxr₂, rfl⟩ := Finset.mem_image.mp h2bp
        have hne_p : (x₁, r₁) ≠ (x₂, r₂) := fun h => hne (congrArg bpIdx h)
        simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hxr₁ hxr₂
        rcases hxr₁ with ⟨_, hx₁, _, hr₁, heq₁⟩; cases heq₁
        rcases hxr₂ with ⟨_, hx₂, _, hr₂, heq₂⟩; cases heq₂
        rw [(hbp_get x₁ hx₁ r₁ hr₁).2, (hbp_get x₂ hx₂ r₂ hr₂).2]
        have hv_ne : k + splitPrev M x₁ + r₁ ≠ k + splitPrev M x₂ + r₂ := by
          intro hveq
          obtain ⟨_, _, huniq⟩ := hex_uniq (k + splitPrev M x₁ + r₁) (by omega) (hlt_m x₁ hx₁ r₁ hr₁)
          have hp1 := huniq (x₁, r₁) ⟨hx₁, hr₁, rfl⟩
          have hp2 := huniq (x₂, r₂) ⟨hx₂, hr₂, hveq.symm⟩
          exact hne_p (hp1.trans hp2.symm)
        have hx_ne :
            (splitLx M x₁)[if r₁ < pos x₁ then r₁ else r₁ + 1]?.getD 0 ≠
            (splitLx M x₂)[if r₂ < pos x₂ then r₂ else r₂ + 1]?.getD 0 := by
          intro hsame
          have hlt1 : (if r₁ < pos x₁ then r₁ else r₁ + 1) < (splitLx M x₁).length := by split_ifs <;> omega
          have hlt2 : (if r₂ < pos x₂ then r₂ else r₂ + 1) < (splitLx M x₂).length := by split_ifs <;> omega
          have hmem1 : (splitLx M x₁)[if r₁ < pos x₁ then r₁ else r₁ + 1]?.getD 0 ∈ splitLx M x₁ := by
            rw [List.getElem?_eq_getElem hlt1, Option.getD_some]; exact List.getElem_mem hlt1
          have hmem2 : (splitLx M x₂)[if r₂ < pos x₂ then r₂ else r₂ + 1]?.getD 0 ∈ splitLx M x₂ := by
            rw [List.getElem?_eq_getElem hlt2, Option.getD_some]; exact List.getElem_mem hlt2
          have hx_eq : x₁ = x₂ := by
            have := hlx_x x₁ _ hmem1
            rw [hsame, hlx_x x₂ _ hmem2] at this
            exact this.symm
          subst hx_eq
          rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some, Option.getD_some] at hsame
          have hidx_eq := (List.Nodup.getElem_inj_iff (hlx_nodup x₁)).mp hsame
          have hr_ne : r₁ ≠ r₂ := fun h => hne_p (by subst h; rfl)
          split_ifs at hidx_eq <;> omega
        exact ⟨hx_ne, hv_ne, hv_ne⟩
  exact ⟨hval', hdegX, hY_lt, hY_ge, hZ_lt, hZ_ge, hiff⟩

/- ### Section 3: `padToCubic` specification (exact 3-regularity & matching equivalence) -/

private lemma padGad_filter_port (K t x y z u : ℕ) (huK : u < K) :
    ((padGad K t x y z).filter fun tr => decide (tr.1 = u)).length = (if x = u then 1 else 0) ∧
    ((padGad K t x y z).filter fun tr => decide (tr.2.1 = u)).length = (if y = u then 1 else 0) ∧
    ((padGad K t x y z).filter fun tr => decide (tr.2.2 = u)).length = (if z = u then 1 else 0) := by
  have h1 : K + 2 * t ≠ u := by omega
  have h2 : K + 2 * t + 1 ≠ u := by omega
  unfold padGad
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x = u <;> simp [h1, h2, hx]
  · by_cases hy : y = u <;> simp [h1, h2, hy]
  · by_cases hz : z = u <;> simp [h1, h2, hz]

private lemma padGad_filter_internal (K t x y z u : ℕ) (hx : x < K) (hy : y < K) (hz : z < K) :
    (u = K + 2 * t ∨ u = K + 2 * t + 1 →
      ((padGad K t x y z).filter fun tr => decide (tr.1 = u)).length = 3 ∧
      ((padGad K t x y z).filter fun tr => decide (tr.2.1 = u)).length = 3 ∧
      ((padGad K t x y z).filter fun tr => decide (tr.2.2 = u)).length = 3) ∧
    (u ≥ K → u ≠ K + 2 * t → u ≠ K + 2 * t + 1 →
      ((padGad K t x y z).filter fun tr => decide (tr.1 = u)).length = 0 ∧
      ((padGad K t x y z).filter fun tr => decide (tr.2.1 = u)).length = 0 ∧
      ((padGad K t x y z).filter fun tr => decide (tr.2.2 = u)).length = 0) := by
  constructor
  · intro hu
    have hnx : x ≠ u := by omega
    have hny : y ≠ u := by omega
    have hnz : z ≠ u := by omega
    unfold padGad
    rcases hu with rfl | rfl
    · simp [hnx, hny, hnz]
    · simp [hnx, hny, hnz]
  · intro huK h1 h2
    have hnx : x ≠ u := by omega
    have hny : y ≠ u := by omega
    have hnz : z ≠ u := by omega
    have h1' : K + 2 * t ≠ u := h1.symm
    have h2' : K + 2 * t + 1 ≠ u := h2.symm
    unfold padGad
    simp [hnx, hny, hnz, h1', h2']

private lemma padGad_unique_indices (K t x y z : ℕ) (hx : x < K) (hy : y < K) (hz : z < K)
    (inT : ℕ → Prop)
    (hdisj : ∀ s₁ < 7, ∀ s₂ < 7, s₁ ≠ s₂ → inT s₁ → inT s₂ →
      ((padGad K t x y z)[s₁]?.getD (0, 0, 0)).1 ≠ ((padGad K t x y z)[s₂]?.getD (0, 0, 0)).1 ∧
      ((padGad K t x y z)[s₁]?.getD (0, 0, 0)).2.1 ≠ ((padGad K t x y z)[s₂]?.getD (0, 0, 0)).2.1 ∧
      ((padGad K t x y z)[s₁]?.getD (0, 0, 0)).2.2 ≠ ((padGad K t x y z)[s₂]?.getD (0, 0, 0)).2.2)
    (hc2 : ∃ s < 7, inT s ∧ ((padGad K t x y z)[s]?.getD (0, 0, 0)).2.2 = K + 2 * t + 1)
    (hc1 : ∃ s < 7, inT s ∧ ((padGad K t x y z)[s]?.getD (0, 0, 0)).2.2 = K + 2 * t)
    (ha1 : ∃ s < 7, inT s ∧ ((padGad K t x y z)[s]?.getD (0, 0, 0)).1 = K + 2 * t)
    (hb1 : ∃ s < 7, inT s ∧ ((padGad K t x y z)[s]?.getD (0, 0, 0)).2.1 = K + 2 * t)
    (ha2 : ∃ s < 7, inT s ∧ ((padGad K t x y z)[s]?.getD (0, 0, 0)).1 = K + 2 * t + 1) :
    inT 1 ∧ inT 3 ∧ ∀ s < 7, inT s → s = 1 ∨ s = 3 := by
  have hget : ∀ s < 7, (padGad K t x y z)[s]?.getD (0, 0, 0) =
      match s with
      | 0 => (K + 2 * t, K + 2 * t, K + 2 * t + 1)
      | 1 => (K + 2 * t, K + 2 * t + 1, K + 2 * t + 1)
      | 2 => (K + 2 * t + 1, K + 2 * t + 1, K + 2 * t + 1)
      | 3 => (K + 2 * t + 1, K + 2 * t, K + 2 * t)
      | 4 => (x, K + 2 * t, K + 2 * t)
      | 5 => (K + 2 * t, y, K + 2 * t)
      | _ => (K + 2 * t + 1, K + 2 * t + 1, z) := by
    intro s hs; interval_cases s <;> rfl
  have hconf : ∀ s₁ s₂, s₁ < 7 → s₂ < 7 → s₁ ≠ s₂ → inT s₁ → inT s₂ →
      ¬ (((padGad K t x y z)[s₁]?.getD (0, 0, 0)).1 = ((padGad K t x y z)[s₂]?.getD (0, 0, 0)).1 ∨
         ((padGad K t x y z)[s₁]?.getD (0, 0, 0)).2.1 = ((padGad K t x y z)[s₂]?.getD (0, 0, 0)).2.1 ∨
         ((padGad K t x y z)[s₁]?.getD (0, 0, 0)).2.2 = ((padGad K t x y z)[s₂]?.getD (0, 0, 0)).2.2) := by
    intro s₁ s₂ h1 h2 hne ht1 ht2 hc
    have hd := hdisj s₁ h1 s₂ h2 hne ht1 ht2
    rcases hc with h | h | h
    · exact hd.1 h
    · exact hd.2.1 h
    · exact hd.2.2 h
  have h03 : ¬ (inT 0 ∧ inT 3) := fun ⟨h1, h2⟩ => hconf 0 3 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h04 : ¬ (inT 0 ∧ inT 4) := fun ⟨h1, h2⟩ => hconf 0 4 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h05 : ¬ (inT 0 ∧ inT 5) := fun ⟨h1, h2⟩ => hconf 0 5 (by omega) (by omega) (by omega) h1 h2 (Or.inl rfl)
  have h10 : ¬ (inT 1 ∧ inT 0) := fun ⟨h1, h2⟩ => hconf 1 0 (by omega) (by omega) (by omega) h1 h2 (Or.inl rfl)
  have h12 : ¬ (inT 1 ∧ inT 2) := fun ⟨h1, h2⟩ => hconf 1 2 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h15 : ¬ (inT 1 ∧ inT 5) := fun ⟨h1, h2⟩ => hconf 1 5 (by omega) (by omega) (by omega) h1 h2 (Or.inl rfl)
  have h16 : ¬ (inT 1 ∧ inT 6) := fun ⟨h1, h2⟩ => hconf 1 6 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h20 : ¬ (inT 2 ∧ inT 0) := fun ⟨h1, h2⟩ => hconf 2 0 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inr rfl))
  have h21 : ¬ (inT 2 ∧ inT 1) := fun ⟨h1, h2⟩ => hconf 2 1 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h23 : ¬ (inT 2 ∧ inT 3) := fun ⟨h1, h2⟩ => hconf 2 3 (by omega) (by omega) (by omega) h1 h2 (Or.inl rfl)
  have h34 : ¬ (inT 3 ∧ inT 4) := fun ⟨h1, h2⟩ => hconf 3 4 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h43 : ¬ (inT 4 ∧ inT 3) := fun ⟨h1, h2⟩ => hconf 4 3 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inl rfl))
  have h45 : ¬ (inT 4 ∧ inT 5) := fun ⟨h1, h2⟩ => hconf 4 5 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inr rfl))
  have h54 : ¬ (inT 5 ∧ inT 4) := fun ⟨h1, h2⟩ => hconf 5 4 (by omega) (by omega) (by omega) h1 h2 (Or.inr (Or.inr rfl))
  have hsc2 : inT 0 ∨ inT 1 ∨ inT 2 := by
    obtain ⟨s, hs, hts, heq⟩ := hc2
    rw [hget s hs] at heq
    interval_cases s <;> simp only at heq
    · exact Or.inl hts
    · exact Or.inr (Or.inl hts)
    · exact Or.inr (Or.inr hts)
    all_goals omega
  have hsc1 : inT 3 ∨ inT 4 ∨ inT 5 := by
    obtain ⟨s, hs, hts, heq⟩ := hc1
    rw [hget s hs] at heq
    interval_cases s <;> simp only at heq
    · omega
    · omega
    · omega
    · exact Or.inl hts
    · exact Or.inr (Or.inl hts)
    · exact Or.inr (Or.inr hts)
    · omega
  have hsa1 : inT 0 ∨ inT 1 ∨ inT 5 := by
    obtain ⟨s, hs, hts, heq⟩ := ha1
    rw [hget s hs] at heq
    interval_cases s <;> simp only at heq
    · exact Or.inl hts
    · exact Or.inr (Or.inl hts)
    · omega
    · omega
    · omega
    · exact Or.inr (Or.inr hts)
    · omega
  have hsb1 : inT 0 ∨ inT 3 ∨ inT 4 := by
    obtain ⟨s, hs, hts, heq⟩ := hb1
    rw [hget s hs] at heq
    interval_cases s <;> simp only at heq
    · exact Or.inl hts
    · omega
    · omega
    · exact Or.inr (Or.inl hts)
    · exact Or.inr (Or.inr hts)
    · omega
    · omega
  have hsa2 : inT 2 ∨ inT 3 ∨ inT 6 := by
    obtain ⟨s, hs, hts, heq⟩ := ha2
    rw [hget s hs] at heq
    interval_cases s <;> simp only at heq
    · omega
    · omega
    · exact Or.inl hts
    · exact Or.inr (Or.inl hts)
    · omega
    · omega
    · exact Or.inr (Or.inr hts)
  have hn0 : ¬ inT 0 := fun h0 => by
    rcases hsc1 with h3 | h4 | h5
    · exact h03 ⟨h0, h3⟩
    · exact h04 ⟨h0, h4⟩
    · exact h05 ⟨h0, h5⟩
  have hn4 : ¬ inT 4 := fun h4 => by
    have h1 : inT 1 := by
      rcases hsa1 with h0 | h1 | h5
      · exact False.elim (hn0 h0)
      · exact h1
      · exact False.elim (h45 ⟨h4, h5⟩)
    rcases hsa2 with h2 | h3 | h6
    · exact h12 ⟨h1, h2⟩
    · exact h43 ⟨h4, h3⟩
    · exact h16 ⟨h1, h6⟩
  have h3 : inT 3 := by
    rcases hsb1 with h0 | h3 | h4
    · exact False.elim (hn0 h0)
    · exact h3
    · exact False.elim (hn4 h4)
  have h1 : inT 1 := by
    rcases hsc2 with h0 | h1 | h2
    · exact False.elim (hn0 h0)
    · exact h1
    · exact False.elim (h23 ⟨h2, h3⟩)
  refine ⟨h1, h3, fun s hs hts => ?_⟩
  interval_cases s
  · exact False.elim (hn0 hts)
  · exact Or.inl rfl
  · exact False.elim (h12 ⟨h1, hts⟩)
  · exact Or.inr rfl
  · exact False.elim (hn4 hts)
  · exact False.elim (h15 ⟨h1, hts⟩)
  · exact False.elim (h16 ⟨h1, hts⟩)

private lemma defList_spec (K : ℕ) (M : List (ℕ × ℕ × ℕ)) (proj : ℕ × ℕ × ℕ → ℕ)
    (hbound : ∀ t ∈ M, proj t < K)
    (hdeg : ∀ u < K, (M.filter fun t => decide (proj t = u)).length ≤ 3) :
    let defs := (List.range K).flatMap fun u =>
      List.replicate (3 - (M.filter fun t => decide (proj t = u)).length) u
    defs.length + M.length = 3 * K ∧
    (∀ x ∈ defs, x < K) ∧
    ∀ u < K, (defs.filter fun x => decide (x = u)).length =
      3 - (M.filter fun t => decide (proj t = u)).length := by
  intro defs
  have hlen : defs.length + M.length = 3 * K := by
    have hfl : defs.length =
        ((List.range K).map fun u => 3 - (M.filter fun t => decide (proj t = u)).length).sum := by
      have hgen : ∀ L : List ℕ, ∀ f : ℕ → ℕ, (L.flatMap fun u => List.replicate (f u) u).length = (L.map f).sum := by
        intro L f
        induction L with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons, ih]
      exact hgen _ _
    rw [hfl, ← sum_filter_eq M proj K hbound]
    have hsub := list_sum_map_sub (List.range K) (fun u => (M.filter fun t => decide (proj t = u)).length) 3
      (fun u hu => hdeg u (List.mem_range.mp hu))
    simpa [List.length_range] using hsub
  have hmem : ∀ x ∈ defs, x < K := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨u, hu, hrep⟩
    rw [List.mem_replicate.mp hrep |>.2]
    exact List.mem_range.mp hu
  have hcnt : ∀ u < K, (defs.filter fun x => decide (x = u)).length =
      3 - (M.filter fun t => decide (proj t = u)).length := by
    intro u hu
    rw [filter_flatMap_len]
    have hzero : ∀ v ∈ List.range K, v ≠ u →
        ((List.replicate (3 - (M.filter fun t => decide (proj t = v)).length) v).filter
          fun x => decide (x = u)).length = 0 := by
      intro v _ hne
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      rw [(List.mem_replicate.mp hx).2]
      simp [hne]
    rw [list_sum_single_eq (List.range K) List.nodup_range _ u (List.mem_range.mpr hu) hzero]
    have hall : (List.replicate (3 - (M.filter fun t => decide (proj t = u)).length) u).filter
        (fun x => decide (x = u)) =
        List.replicate (3 - (M.filter fun t => decide (proj t = u)).length) u :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (List.mem_replicate.mp hx).2
    rw [hall, List.length_replicate]
  exact ⟨hlen, hmem, hcnt⟩

private lemma padToCubic_spec (K : ℕ) (M : List (ℕ × ℕ × ℕ))
    (hval : valid3DM K M)
    (hdeg : ∀ u < K,
      (M.filter fun t => decide (t.1 = u)).length ≤ 3 ∧
      (M.filter fun t => decide (t.2.1 = u)).length ≤ 3 ∧
      (M.filter fun t => decide (t.2.2 = u)).length ≤ 3) :
    let P := padToCubic K M
    (3 ∣ P.length ∧
      (∀ t ∈ P, t.1 < P.length / 3 ∧ t.2.1 < P.length / 3 ∧ t.2.2 < P.length / 3) ∧
      ∀ u < P.length / 3,
        (P.filter fun t => decide (t.1 = u)).length = 3 ∧
        (P.filter fun t => decide (t.2.1 = u)).length = 3 ∧
        (P.filter fun t => decide (t.2.2 = u)).length = 3) ∧
    ((∃ T : Finset ℕ, T ⊆ Finset.range P.length ∧ 3 * T.card = P.length ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
          (P[i]?.getD (0, 0, 0)).1 ≠ (P[j]?.getD (0, 0, 0)).1 ∧
          (P[i]?.getD (0, 0, 0)).2.1 ≠ (P[j]?.getD (0, 0, 0)).2.1 ∧
          (P[i]?.getD (0, 0, 0)).2.2 ≠ (P[j]?.getD (0, 0, 0)).2.2) ↔
      has3DMK K M) := by
  classical
  intro P
  let defX := (List.range K).flatMap fun u => List.replicate (3 - (M.filter fun t => decide (t.1 = u)).length) u
  let defY := (List.range K).flatMap fun u => List.replicate (3 - (M.filter fun t => decide (t.2.1 = u)).length) u
  let defZ := (List.range K).flatMap fun u => List.replicate (3 - (M.filter fun t => decide (t.2.2 = u)).length) u
  obtain ⟨hDX_len, hDX_mem, hDX_cnt⟩ := defList_spec K M (fun t => t.1) (fun t ht => (hval t ht).1) (fun u hu => (hdeg u hu).1)
  obtain ⟨hDY_len, hDY_mem, hDY_cnt⟩ := defList_spec K M (fun t => t.2.1) (fun t ht => (hval t ht).2.1) (fun u hu => (hdeg u hu).2.1)
  obtain ⟨hDZ_len, hDZ_mem, hDZ_cnt⟩ := defList_spec K M (fun t => t.2.2) (fun t ht => (hval t ht).2.2) (fun u hu => (hdeg u hu).2.2)
  change defX.length + M.length = 3 * K at hDX_len
  change defY.length + M.length = 3 * K at hDY_len
  change defZ.length + M.length = 3 * K at hDZ_len
  have hDY_eq : defY.length = defX.length := by omega
  have hDZ_eq : defZ.length = defX.length := by omega
  let gad := fun t => padGad K t (defX[t]?.getD 0) (defY[t]?.getD 0) (defZ[t]?.getD 0)
  let pads := (List.range defX.length).flatMap gad
  have hP_eq : P = M ++ pads := rfl
  have hpads_len : pads.length = 7 * defX.length := by
    have hfm : ∀ n (f : ℕ → List (ℕ × ℕ × ℕ)), (∀ t < n, (f t).length = 7) →
        ((List.range n).flatMap f).length = 7 * n := by
      intro n f hf
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            ih (fun t ht => hf t (by omega)), hf n (by omega)]
        omega
    exact hfm defX.length gad (fun _ _ => rfl)
  have hP_len : P.length = 3 * (K + 2 * defX.length) := by
    rw [hP_eq, List.length_append, hpads_len]; omega
  have hP_div : P.length / 3 = K + 2 * defX.length := by omega
  have hport_lt : ∀ t < defX.length, defX[t]?.getD 0 < K ∧ defY[t]?.getD 0 < K ∧ defZ[t]?.getD 0 < K := by
    intro t ht
    have h1 : defX[t]?.getD 0 ∈ defX := by rw [List.getElem?_eq_getElem ht, Option.getD_some]; exact List.getElem_mem ht
    have h2 : defY[t]?.getD 0 ∈ defY := by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem (by omega)
    have h3 : defZ[t]?.getD 0 ∈ defZ := by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem (by omega)
    exact ⟨hDX_mem _ h1, hDY_mem _ h2, hDZ_mem _ h3⟩
  -- 1. Bounds of P
  have hP_bound : ∀ tr ∈ P, tr.1 < K + 2 * defX.length ∧ tr.2.1 < K + 2 * defX.length ∧ tr.2.2 < K + 2 * defX.length := by
    intro tr htr
    rw [hP_eq, List.mem_append] at htr
    rcases htr with hM | hpd
    · have hb := hval tr hM; exact ⟨by omega, by omega, by omega⟩
    · rcases List.mem_flatMap.mp hpd with ⟨t, ht, hgt⟩
      have htD : t < defX.length := List.mem_range.mp ht
      obtain ⟨hx, hy, hz⟩ := hport_lt t htD
      simp only [gad, padGad, List.mem_cons, List.not_mem_nil, or_false] at hgt
      rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; exact ⟨by omega, by omega, by omega⟩)
  -- 2. Exact 3-regularity on all three coordinates
  have hlist_count_range : ∀ (L : List ℕ) (u : ℕ),
      ((List.range L.length).map fun t => if L[t]?.getD 0 = u then 1 else 0).sum =
        (L.filter fun x => decide (x = u)).length := by
    intro L u
    have hmap : L = (List.range L.length).map fun t => L[t]?.getD 0 := by
      refine List.ext_getElem (by simp) (fun i h1 h2 => ?_); simp [List.getElem?_eq_getElem h1]
    conv_rhs => rw [hmap]
    rw [List.filter_map, List.length_map]
    have hgen : ∀ (R : List ℕ) (p : ℕ → Bool),
        (R.map fun t => if p t = true then 1 else 0).sum = (R.filter p).length := by
      intro R p
      induction R with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
        cases p a <;> simp; omega
    have h := hgen (List.range L.length) (fun t => decide (L[t]?.getD 0 = u))
    simpa only [Function.comp_def, decide_eq_true_eq] using h
  have hP_deg : ∀ u < K + 2 * defX.length,
      (P.filter fun t => decide (t.1 = u)).length = 3 ∧
      (P.filter fun t => decide (t.2.1 = u)).length = 3 ∧
      (P.filter fun t => decide (t.2.2 = u)).length = 3 := by
    intro u hu
    rw [hP_eq, List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append,
        filter_flatMap_len, filter_flatMap_len, filter_flatMap_len]
    by_cases huK : u < K
    · have hg1 : ∀ t ∈ List.range defX.length,
          ((gad t).filter fun tr => decide (tr.1 = u)).length = if defX[t]?.getD 0 = u then 1 else 0 :=
        fun t _ => (padGad_filter_port K t _ _ _ u huK).1
      have hg2 : ∀ t ∈ List.range defX.length,
          ((gad t).filter fun tr => decide (tr.2.1 = u)).length = if defY[t]?.getD 0 = u then 1 else 0 :=
        fun t _ => (padGad_filter_port K t _ _ _ u huK).2.1
      have hg3 : ∀ t ∈ List.range defX.length,
          ((gad t).filter fun tr => decide (tr.2.2 = u)).length = if defZ[t]?.getD 0 = u then 1 else 0 :=
        fun t _ => (padGad_filter_port K t _ _ _ u huK).2.2
      rw [List.map_congr_left hg1, List.map_congr_left hg2, List.map_congr_left hg3]
      have h1 := hlist_count_range defX u
      have h2 := hlist_count_range defY u
      have h3 := hlist_count_range defZ u
      rw [hDY_eq] at h2; rw [hDZ_eq] at h3
      rw [h1, h2, h3, hDX_cnt u huK, hDY_cnt u huK, hDZ_cnt u huK]
      have hd := hdeg u huK
      exact ⟨by omega, by omega, by omega⟩
    · have hM0_1 : (M.filter fun tr => decide (tr.1 = u)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro tr htr; simp only [decide_eq_true_eq]; have := (hval tr htr).1; omega
      have hM0_2 : (M.filter fun tr => decide (tr.2.1 = u)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro tr htr; simp only [decide_eq_true_eq]; have := (hval tr htr).2.1; omega
      have hM0_3 : (M.filter fun tr => decide (tr.2.2 = u)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro tr htr; simp only [decide_eq_true_eq]; have := (hval tr htr).2.2; omega
      rw [hM0_1, hM0_2, hM0_3, Nat.zero_add, Nat.zero_add, Nat.zero_add]
      set t₀ := (u - K) / 2
      have ht₀D : t₀ < defX.length := by omega
      have hu_cases : u = K + 2 * t₀ ∨ u = K + 2 * t₀ + 1 := by omega
      have hzero1 : ∀ t ∈ List.range defX.length, t ≠ t₀ →
          ((gad t).filter fun tr => decide (tr.1 = u)).length = 0 := fun t ht hne => by
        obtain ⟨hx, hy, hz⟩ := hport_lt t (List.mem_range.mp ht)
        exact ((padGad_filter_internal K t _ _ _ u hx hy hz).2 (by omega) (by omega) (by omega)).1
      have hzero2 : ∀ t ∈ List.range defX.length, t ≠ t₀ →
          ((gad t).filter fun tr => decide (tr.2.1 = u)).length = 0 := fun t ht hne => by
        obtain ⟨hx, hy, hz⟩ := hport_lt t (List.mem_range.mp ht)
        exact ((padGad_filter_internal K t _ _ _ u hx hy hz).2 (by omega) (by omega) (by omega)).2.1
      have hzero3 : ∀ t ∈ List.range defX.length, t ≠ t₀ →
          ((gad t).filter fun tr => decide (tr.2.2 = u)).length = 0 := fun t ht hne => by
        obtain ⟨hx, hy, hz⟩ := hport_lt t (List.mem_range.mp ht)
        exact ((padGad_filter_internal K t _ _ _ u hx hy hz).2 (by omega) (by omega) (by omega)).2.2
      rw [list_sum_single_eq (List.range defX.length) List.nodup_range _ t₀ (List.mem_range.mpr ht₀D) hzero1,
          list_sum_single_eq (List.range defX.length) List.nodup_range _ t₀ (List.mem_range.mpr ht₀D) hzero2,
          list_sum_single_eq (List.range defX.length) List.nodup_range _ t₀ (List.mem_range.mpr ht₀D) hzero3]
      obtain ⟨hx, hy, hz⟩ := hport_lt t₀ ht₀D
      exact (padGad_filter_internal K t₀ _ _ _ u hx hy hz).1 hu_cases
  -- 3. Indexing helper into pads
  have hpads_get : ∀ t < defX.length, ∀ s < 7,
      P[M.length + 7 * t + s]? = (gad t)[s]? := by
    intro t ht s hs
    have hgen : ∀ n (f : ℕ → List (ℕ × ℕ × ℕ)), (∀ u < n, (f u).length = 7) →
        ∀ t < n, ∀ s < 7, ((List.range n).flatMap f)[7 * t + s]? = (f t)[s]? := by
      intro n f hf
      induction n with
      | zero => intro t ht; omega
      | succ n ih =>
        intro t ht s hs
        have hlen_n : ((List.range n).flatMap f).length = 7 * n := by
          clear ih ht t hs s
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
                ihn (fun u hu => hf u (by omega)), hf n (by omega)]; omega
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        by_cases htn : t < n
        · rw [List.getElem?_append_left (by omega)]
          exact ih (fun u hu => hf u (by omega)) t htn s hs
        · have hteq : t = n := by omega
          subst hteq
          rw [List.getElem?_append_right (by omega)]
          have hsub : 7 * t + s - ((List.range t).flatMap f).length = s := by omega
          rw [hsub]
    rw [hP_eq, List.getElem?_append_right (by omega)]
    have hsub : M.length + 7 * t + s - M.length = 7 * t + s := by omega
    rw [hsub]
    exact hgen defX.length gad (fun _ _ => rfl) t ht s hs
  -- 4. Matching equivalence
  have hiff :
      (∃ T : Finset ℕ, T ⊆ Finset.range P.length ∧ 3 * T.card = P.length ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
          (P[i]?.getD (0, 0, 0)).1 ≠ (P[j]?.getD (0, 0, 0)).1 ∧
          (P[i]?.getD (0, 0, 0)).2.1 ≠ (P[j]?.getD (0, 0, 0)).2.1 ∧
          (P[i]?.getD (0, 0, 0)).2.2 ≠ (P[j]?.getD (0, 0, 0)).2.2) ↔
      has3DMK K M := by
    constructor
    · rintro ⟨T, hTsub, hTcard3, hTdisj⟩
      have hTcard : T.card = K + 2 * defX.length := by omega
      have hsurj : ∀ (proj : ℕ × ℕ × ℕ → ℕ),
          (∀ i ∈ T, ∀ j ∈ T, i ≠ j → proj (P[i]?.getD (0, 0, 0)) ≠ proj (P[j]?.getD (0, 0, 0))) →
          (∀ tr ∈ P, proj tr < K + 2 * defX.length) →
          ∀ u < K + 2 * defX.length, ∃ idx ∈ T, proj (P[idx]?.getD (0, 0, 0)) = u := by
        intro proj hinj hbd u hu
        have hsub : T.image (fun idx => proj (P[idx]?.getD (0, 0, 0))) ⊆ Finset.range (K + 2 * defX.length) := by
          intro v hv
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hv
          have hl : idx < P.length := Finset.mem_range.mp (hTsub hidx)
          have hmem : P[idx]?.getD (0, 0, 0) ∈ P := by
            rw [List.getElem?_eq_getElem hl, Option.getD_some]; exact List.getElem_mem hl
          exact Finset.mem_range.mpr (hbd _ hmem)
        have hinjOn : Set.InjOn (fun idx => proj (P[idx]?.getD (0, 0, 0))) (T : Set ℕ) := by
          intro i hi j hj heq; by_contra hne; exact hinj i hi j hj hne heq
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injOn hinjOn, Finset.card_range, hTcard])
        exact Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr hu)
      have hlocate : ∀ idx ∈ T, ∀ t < defX.length,
          (let tr := P[idx]?.getD (0, 0, 0)
           (tr.1 = K + 2 * t ∨ tr.1 = K + 2 * t + 1) ∨
           (tr.2.1 = K + 2 * t ∨ tr.2.1 = K + 2 * t + 1) ∨
           (tr.2.2 = K + 2 * t ∨ tr.2.2 = K + 2 * t + 1)) →
          ∃ s < 7, idx = M.length + 7 * t + s := by
        intro idx hidx t ht hhit
        have hge : M.length ≤ idx := by
          by_contra hlt
          push Not at hlt
          have hmem : P[idx]?.getD (0, 0, 0) ∈ M := by
            rw [hP_eq, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          have hb := hval _ hmem
          dsimp only at hhit
          rcases hhit with (h | h) | (h | h) | (h | h) <;> omega
        have hl : idx < P.length := Finset.mem_range.mp (hTsub hidx)
        set off := idx - M.length
        set t' := off / 7
        set s := off % 7
        have ht'D : t' < defX.length := by rw [hP_eq, List.length_append, hpads_len] at hl; omega
        have hs7 : s < 7 := by omega
        have hidx_eq : idx = M.length + 7 * t' + s := by omega
        have hget := hpads_get t' ht'D s hs7
        rw [← hidx_eq] at hget
        obtain ⟨hx, hy, hz⟩ := hport_lt t' ht'D
        have ht_eq : t' = t := by
          by_contra hne
          dsimp only at hhit
          rw [hget] at hhit
          interval_cases s <;> (
            simp only [gad, padGad, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hhit
            rcases hhit with (h | h) | (h | h) | (h | h) <;> omega)
        subst ht_eq
        exact ⟨s, hs7, hidx_eq⟩
      have hgad_uniq : ∀ t < defX.length,
          (M.length + 7 * t + 1) ∈ T ∧ (M.length + 7 * t + 3) ∈ T ∧
          ∀ s < 7, (M.length + 7 * t + s) ∈ T → s = 1 ∨ s = 3 := by
        intro t ht
        obtain ⟨hx, hy, hz⟩ := hport_lt t ht
        apply padGad_unique_indices K t (defX[t]?.getD 0) (defY[t]?.getD 0) (defZ[t]?.getD 0) hx hy hz
          (fun s => M.length + 7 * t + s ∈ T)
        · intro s₁ hs1 s₂ hs2 hne ht1 ht2
          have hd := hTdisj (M.length + 7 * t + s₁) ht1 (M.length + 7 * t + s₂) ht2 (by omega)
          rw [hpads_get t ht s₁ hs1, hpads_get t ht s₂ hs2] at hd
          exact hd
        · obtain ⟨idx, hidxT, hvalz⟩ := hsurj (fun tr => tr.2.2) (fun i hi j hj hne => (hTdisj i hi j hj hne).2.2)
            (fun tr htr => (hP_bound tr htr).2.2) (K + 2 * t + 1) (by omega)
          obtain ⟨s, hs, rfl⟩ := hlocate idx hidxT t ht (Or.inr (Or.inr (Or.inr hvalz)))
          exact ⟨s, hs, hidxT, by rwa [hpads_get t ht s hs] at hvalz⟩
        · obtain ⟨idx, hidxT, hvalz⟩ := hsurj (fun tr => tr.2.2) (fun i hi j hj hne => (hTdisj i hi j hj hne).2.2)
            (fun tr htr => (hP_bound tr htr).2.2) (K + 2 * t) (by omega)
          obtain ⟨s, hs, rfl⟩ := hlocate idx hidxT t ht (Or.inr (Or.inr (Or.inl hvalz)))
          exact ⟨s, hs, hidxT, by rwa [hpads_get t ht s hs] at hvalz⟩
        · obtain ⟨idx, hidxT, hvalx⟩ := hsurj Prod.fst (fun i hi j hj hne => (hTdisj i hi j hj hne).1)
            (fun tr htr => (hP_bound tr htr).1) (K + 2 * t) (by omega)
          obtain ⟨s, hs, rfl⟩ := hlocate idx hidxT t ht (Or.inl (Or.inl hvalx))
          exact ⟨s, hs, hidxT, by rwa [hpads_get t ht s hs] at hvalx⟩
        · obtain ⟨idx, hidxT, hvaly⟩ := hsurj (fun tr => tr.2.1) (fun i hi j hj hne => (hTdisj i hi j hj hne).2.1)
            (fun tr htr => (hP_bound tr htr).2.1) (K + 2 * t) (by omega)
          obtain ⟨s, hs, rfl⟩ := hlocate idx hidxT t ht (Or.inr (Or.inl (Or.inl hvaly)))
          exact ⟨s, hs, hidxT, by rwa [hpads_get t ht s hs] at hvaly⟩
        · obtain ⟨idx, hidxT, hvalx⟩ := hsurj Prod.fst (fun i hi j hj hne => (hTdisj i hi j hj hne).1)
            (fun tr htr => (hP_bound tr htr).1) (K + 2 * t + 1) (by omega)
          obtain ⟨s, hs, rfl⟩ := hlocate idx hidxT t ht (Or.inl (Or.inr hvalx))
          exact ⟨s, hs, hidxT, by rwa [hpads_get t ht s hs] at hvalx⟩
      let T0 := T.filter (· < M.length)
      let Tpad := T.filter (fun idx => ¬ (idx < M.length))
      let padPick : Finset ℕ := (Finset.range defX.length).biUnion fun t => {M.length + 7 * t + 1, M.length + 7 * t + 3}
      have hTpad_eq : Tpad = padPick := by
        ext idx
        simp only [Tpad, padPick, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hidxT, hge⟩
          have hl : idx < P.length := Finset.mem_range.mp (hTsub hidxT)
          set off := idx - M.length
          set t := off / 7
          set s := off % 7
          have htD : t < defX.length := by rw [hP_eq, List.length_append, hpads_len] at hl; omega
          have hs7 : s < 7 := by omega
          have heq : idx = M.length + 7 * t + s := by omega
          rw [heq] at hidxT
          rcases (hgad_uniq t htD).2.2 s hs7 hidxT with hs1 | hs3
          · exact ⟨t, htD, Or.inl (by omega)⟩
          · exact ⟨t, htD, Or.inr (by omega)⟩
        · rintro ⟨t, htD, rfl | rfl⟩
          · exact ⟨(hgad_uniq t htD).1, by omega⟩
          · exact ⟨(hgad_uniq t htD).2.1, by omega⟩
      have hpadPick_card : padPick.card = 2 * defX.length := by
        have hdisj : Set.PairwiseDisjoint (Finset.range defX.length : Set ℕ)
            (fun t => ({M.length + 7 * t + 1, M.length + 7 * t + 3} : Finset ℕ)) := by
          intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega
        rw [Finset.card_biUnion hdisj]
        have h2 : ∀ t ∈ Finset.range defX.length, ({M.length + 7 * t + 1, M.length + 7 * t + 3} : Finset ℕ).card = 2 :=
          fun t _ => Finset.card_pair (by omega)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      have hT0_card : T0.card = K := by
        have hdisj : Disjoint T0 Tpad := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
        have hunion : T0 ∪ Tpad = T := by
          ext a; simp only [T0, Tpad, Finset.mem_union, Finset.mem_filter]; tauto
        have hadd : T0.card + Tpad.card = T.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        rw [hTpad_eq, hpadPick_card, hTcard] at hadd
        omega
      refine ⟨T0, fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, hT0_card, ?_⟩
      intro i hi j hj hne
      have him : i < M.length := (Finset.mem_filter.mp hi).2
      have hjm : j < M.length := (Finset.mem_filter.mp hj).2
      have hd := hTdisj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      rw [hP_eq, List.getElem?_append_left him, List.getElem?_append_left hjm] at hd
      exact hd
    · rintro ⟨T0, hT0sub, hT0card, hT0disj⟩
      let padPick : Finset ℕ := (Finset.range defX.length).biUnion fun t => {M.length + 7 * t + 1, M.length + 7 * t + 3}
      let T := T0 ∪ padPick
      have hdisj_T : Disjoint T0 padPick := by
        rw [Finset.disjoint_left]
        intro a ha hp
        have hal : a < M.length := Finset.mem_range.mp (hT0sub ha)
        simp only [padPick, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨t, _, rfl | rfl⟩ <;> omega
      have hpadPick_card : padPick.card = 2 * defX.length := by
        have hdisj : Set.PairwiseDisjoint (Finset.range defX.length : Set ℕ)
            (fun t => ({M.length + 7 * t + 1, M.length + 7 * t + 3} : Finset ℕ)) := by
          intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> omega
        rw [Finset.card_biUnion hdisj]
        have h2 : ∀ t ∈ Finset.range defX.length, ({M.length + 7 * t + 1, M.length + 7 * t + 3} : Finset ℕ).card = 2 :=
          fun t _ => Finset.card_pair (by omega)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      have hT_sub : T ⊆ Finset.range P.length := by
        intro a ha
        rw [Finset.mem_range]
        rcases Finset.mem_union.mp ha with h1 | h2
        · have hal : a < M.length := Finset.mem_range.mp (hT0sub h1)
          rw [hP_eq, List.length_append]; omega
        · simp only [padPick, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with ⟨t, htD, rfl | rfl⟩ <;> (rw [hP_eq, List.length_append, hpads_len]; omega)
      have hT_card3 : 3 * T.card = P.length := by
        rw [Finset.card_union_of_disjoint hdisj_T, hT0card, hpadPick_card, hP_len]
      have hget_pad : ∀ t < defX.length,
          P[M.length + 7 * t + 1]?.getD (0, 0, 0) = (K + 2 * t, K + 2 * t + 1, K + 2 * t + 1) ∧
          P[M.length + 7 * t + 3]?.getD (0, 0, 0) = (K + 2 * t + 1, K + 2 * t, K + 2 * t) := by
        intro t ht
        constructor
        · rw [hpads_get t ht 1 (by omega)]; rfl
        · rw [hpads_get t ht 3 (by omega)]; rfl
      refine ⟨T, hT_sub, hT_card3, fun i hi j hj hne => ?_⟩
      rcases Finset.mem_union.mp hi with hi0 | hip <;> rcases Finset.mem_union.mp hj with hj0 | hjp
      · have him : i < M.length := Finset.mem_range.mp (hT0sub hi0)
        have hjm : j < M.length := Finset.mem_range.mp (hT0sub hj0)
        rw [hP_eq, List.getElem?_append_left him, List.getElem?_append_left hjm]
        exact hT0disj i hi0 j hj0 hne
      · have him : i < M.length := Finset.mem_range.mp (hT0sub hi0)
        have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
          rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
        have hb := hval _ hmem
        simp only [padPick, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hjp
        rcases hjp with ⟨t, htD, rfl | rfl⟩
        · rw [hP_eq, List.getElem?_append_left him, ← hP_eq, (hget_pad t htD).1]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
        · rw [hP_eq, List.getElem?_append_left him, ← hP_eq, (hget_pad t htD).2]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
      · have hjm : j < M.length := Finset.mem_range.mp (hT0sub hj0)
        have hmem : M[j]?.getD (0, 0, 0) ∈ M := by
          rw [List.getElem?_eq_getElem hjm, Option.getD_some]; exact List.getElem_mem hjm
        have hb := hval _ hmem
        simp only [padPick, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hip
        rcases hip with ⟨t, htD, rfl | rfl⟩
        · rw [hP_eq, List.getElem?_append_left hjm, ← hP_eq, (hget_pad t htD).1]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
        · rw [hP_eq, List.getElem?_append_left hjm, ← hP_eq, (hget_pad t htD).2]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
      · simp only [padPick, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hip hjp
        rcases hip with ⟨t₁, ht₁, rfl | rfl⟩ <;> rcases hjp with ⟨t₂, ht₂, rfl | rfl⟩
        · rw [(hget_pad t₁ ht₁).1, (hget_pad t₂ ht₂).1]
          have : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
          dsimp only; exact ⟨by omega, by omega, by omega⟩
        · rw [(hget_pad t₁ ht₁).1, (hget_pad t₂ ht₂).2]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
        · rw [(hget_pad t₁ ht₁).2, (hget_pad t₂ ht₂).1]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
        · rw [(hget_pad t₁ ht₁).2, (hget_pad t₂ ht₂).2]
          have : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
          dsimp only; exact ⟨by omega, by omega, by omega⟩
  refine ⟨⟨⟨K + 2 * defX.length, hP_len⟩, ?_, ?_⟩, hiff⟩
  · intro tr htr; rw [hP_div]; exact hP_bound tr htr
  · intro u hu; rw [hP_div] at hu; exact hP_deg u hu

/- ### Section 4: Assembling `cubify_spec` and `theorem main` -/

private lemma not_has3DMK_of_deg_zero (k : ℕ) (M : List (ℕ × ℕ × ℕ)) (hval : valid3DM k M)
    (u : ℕ) (hu : u < k)
    (h0 : (M.filter fun t => decide (t.1 = u)).length = 0 ∨
          (M.filter fun t => decide (t.2.1 = u)).length = 0 ∨
          (M.filter fun t => decide (t.2.2 = u)).length = 0) :
    ¬ has3DMK k M := by
  classical
  rintro ⟨T, hTsub, hTcard, hTdisj⟩
  have hsurj : ∀ (proj : ℕ × ℕ × ℕ → ℕ),
      (∀ t ∈ M, proj t < k) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → proj (M[i]?.getD (0, 0, 0)) ≠ proj (M[j]?.getD (0, 0, 0))) →
      ∃ i ∈ T, proj (M[i]?.getD (0, 0, 0)) = u := by
    intro proj hbd hinj
    have hsub : T.image (fun i => proj (M[i]?.getD (0, 0, 0))) ⊆ Finset.range k := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have him : i < M.length := Finset.mem_range.mp (hTsub hi)
      have hmem : M[i]?.getD (0, 0, 0) ∈ M := by
        rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
      exact Finset.mem_range.mpr (hbd _ hmem)
    have hinjOn : Set.InjOn (fun i => proj (M[i]?.getD (0, 0, 0))) (T : Set ℕ) := by
      intro i hi j hj heq; by_contra hne; exact hinj i hi j hj hne heq
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn hinjOn, Finset.card_range, hTcard])
    exact Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr hu)
  rcases h0 with h1 | h2 | h3
  · obtain ⟨i, hi, hiu⟩ := hsurj Prod.fst (fun t ht => (hval t ht).1) (fun i hi j hj hne => (hTdisj i hi j hj hne).1)
    have him : i < M.length := Finset.mem_range.mp (hTsub hi)
    have hmem : M[i]?.getD (0, 0, 0) ∈ M.filter (fun t => decide (t.1 = u)) := by
      rw [List.mem_filter]; refine ⟨?_, decide_eq_true hiu⟩
      rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
    rw [List.length_eq_zero_iff] at h1; rw [h1] at hmem; simp at hmem
  · obtain ⟨i, hi, hiu⟩ := hsurj (fun t => t.2.1) (fun t ht => (hval t ht).2.1) (fun i hi j hj hne => (hTdisj i hi j hj hne).2.1)
    have him : i < M.length := Finset.mem_range.mp (hTsub hi)
    have hmem : M[i]?.getD (0, 0, 0) ∈ M.filter (fun t => decide (t.2.1 = u)) := by
      rw [List.mem_filter]; refine ⟨?_, decide_eq_true hiu⟩
      rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
    rw [List.length_eq_zero_iff] at h2; rw [h2] at hmem; simp at hmem
  · obtain ⟨i, hi, hiu⟩ := hsurj (fun t => t.2.2) (fun t ht => (hval t ht).2.2) (fun i hi j hj hne => (hTdisj i hi j hj hne).2.2)
    have him : i < M.length := Finset.mem_range.mp (hTsub hi)
    have hmem : M[i]?.getD (0, 0, 0) ∈ M.filter (fun t => decide (t.2.2 = u)) := by
      rw [List.mem_filter]; refine ⟨?_, decide_eq_true hiu⟩
      rw [List.getElem?_eq_getElem him, Option.getD_some]; exact List.getElem_mem him
    rw [List.length_eq_zero_iff] at h3; rw [h3] at hmem; simp at hmem

/-- Karp (1972) #17 General 3-Dimensional Matching (`3DM`) is not in `P`: no polynomial-time
decider recognizes which unary-encoded instances `(k, M)` contain `k` pairwise-disjoint triples. -/
def H1 : Prop :=
  let u := fun n => List.replicate n true ++ [false]
  let enc3DM := fun (k : ℕ) (M : List (ℕ × ℕ × ℕ)) =>
    u k ++ M.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let valid3DM := fun (k : ℕ) (M : List (ℕ × ℕ × ℕ)) =>
    ∀ t ∈ M, t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k
  let has3DMK := fun (k : ℕ) (M : List (ℕ × ℕ × ℕ)) =>
    ∃ T : Finset ℕ, T ⊆ Finset.range M.length ∧ T.card = k ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        (M[i]?.getD (0, 0, 0)).1 ≠ (M[j]?.getD (0, 0, 0)).1 ∧
        (M[i]?.getD (0, 0, 0)).2.1 ≠ (M[j]?.getD (0, 0, 0)).2.1 ∧
        (M[i]?.getD (0, 0, 0)).2.2 ≠ (M[j]?.getD (0, 0, 0)).2.2
  ¬ ∃ D : List Bool → Bool, IsPolyTime D ∧
    ∀ k M, valid3DM k M → (D (enc3DM k M) = true ↔ has3DMK k M)

/-- Polynomial-time closure of composing any polynomial-time `Cubic-3DM` decider `D` with the
unary-encoded Garey-Johnson degree-regularization compiler `enc3DM k M ↦ enc (cubify k M)`. -/
def H2 : Prop :=
  let u := fun n => List.replicate n true ++ [false]
  let enc := fun (cs : List (ℕ × ℕ × ℕ)) => cs.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let rot := fun (t : ℕ × ℕ × ℕ) => (t.2.1, t.2.2, t.1)
  let sX := fun (k : ℕ) (M : List (ℕ × ℕ × ℕ)) =>
    let m := M.length
    ((List.range m).map fun i => let t := M[i]?.getD (0, 0, 0); (i, t.2.1, t.2.2)) ++
    (List.range k).flatMap fun x =>
      let lx := (List.range m).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 = x)
      let p := ((List.range m).filter fun i => decide ((M[i]?.getD (0, 0, 0)).1 < x)).length - x
      (List.range (lx.length - 1)).flatMap fun r =>
        let v := k + p + r; [(lx[r]?.getD 0, v, v), (lx[r + 1]?.getD 0, v, v)]
  let pad := fun (K : ℕ) (M : List (ℕ × ℕ × ℕ)) =>
    let dX := (List.range K).flatMap fun j => List.replicate (3 - (M.filter fun t => decide (t.1 = j)).length) j
    let dY := (List.range K).flatMap fun j => List.replicate (3 - (M.filter fun t => decide (t.2.1 = j)).length) j
    let dZ := (List.range K).flatMap fun j => List.replicate (3 - (M.filter fun t => decide (t.2.2 = j)).length) j
    M ++ (List.range dX.length).flatMap fun t =>
      let a := K + 2 * t; let b := a + 1
      [(a, a, b), (a, b, b), (b, b, b), (b, a, a), (dX[t]?.getD 0, a, a), (a, dY[t]?.getD 0, a), (b, b, dZ[t]?.getD 0)]
  let cub := fun (k : ℕ) (M : List (ℕ × ℕ × ℕ)) =>
    if k = 0 then []
    else if (List.range k).any fun j =>
      decide ((M.filter fun t => decide (t.1 = j)).length = 0) ||
      decide ((M.filter fun t => decide (t.2.1 = j)).length = 0) ||
      decide ((M.filter fun t => decide (t.2.2 = j)).length = 0) then pad 1 []
    else
      let M1 := sX k M; let M2 := sX M.length (M1.map rot); let M3 := sX M1.length (M2.map rot)
      pad M2.length M3
  ∀ D : List Bool → Bool, IsPolyTime D → ∃ D' : List Bool → Bool, IsPolyTime D' ∧
    ∀ k M, (∀ t ∈ M, t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k) → D' (u k ++ enc M) = D (enc (cub k M))

theorem main :
    H1 → H2 →
      OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  rintro ⟨D, hD, hDspec⟩
  obtain ⟨D', hD', hD'eq⟩ := h2 D hD
  apply h1
  refine ⟨D', hD', fun k M hval => ?_⟩
  rw [hD'eq k M hval]
  change D ((cubify k M).flatMap fun t => (List.replicate t.1 true ++ [false]) ++ (List.replicate t.2.1 true ++ [false]) ++ (List.replicate t.2.2 true ++ [false])) = true ↔ has3DMK k M
  unfold cubify
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    have h0 := hDspec [] ⟨⟨0, rfl⟩, by simp, by simp⟩
    dsimp only at h0
    rw [h0]
    subst hk0
    constructor
    · intro _; exact ⟨∅, by simp, by simp, by simp⟩
    · intro _; exact ⟨∅, by simp, by simp, by simp⟩
  · rw [if_neg hk0]
    by_cases hzero : (List.range k).any (fun u =>
        decide ((M.filter fun t => decide (t.1 = u)).length = 0) ||
        decide ((M.filter fun t => decide (t.2.1 = u)).length = 0) ||
        decide ((M.filter fun t => decide (t.2.2 = u)).length = 0)) = true
    · rw [if_pos hzero]
      obtain ⟨hno_cub, hno_iff⟩ := padToCubic_spec 1 [] (by intro t ht; simp at ht) (by intro u _; simp)
      have hds := hDspec (padToCubic 1 []) hno_cub
      dsimp only at hds
      rw [hds, hno_iff]
      have hnot1 : ¬ has3DMK 1 [] := by
        rintro ⟨T, hsub, hcard, _⟩
        have hle := Finset.card_le_card hsub
        simp only [List.length_nil, Finset.range_zero, Finset.card_empty] at hle; omega
      have hnotM : ¬ has3DMK k M := by
        rw [List.any_eq_true] at hzero
        obtain ⟨u, hu, hu0⟩ := hzero
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu0
        exact not_has3DMK_of_deg_zero k M hval u (List.mem_range.mp hu)
          (by rcases hu0 with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      exact iff_of_false hnot1 hnotM
    · rw [if_neg hzero]
      have hall_pos : ∀ u < k,
          1 ≤ (M.filter fun t => decide (t.1 = u)).length ∧
          1 ≤ (M.filter fun t => decide (t.2.1 = u)).length ∧
          1 ≤ (M.filter fun t => decide (t.2.2 = u)).length := by
        intro u hu
        have hnot : ¬ (decide ((M.filter fun t => decide (t.1 = u)).length = 0) ||
            decide ((M.filter fun t => decide (t.2.1 = u)).length = 0) ||
            decide ((M.filter fun t => decide (t.2.2 = u)).length = 0)) = true := by
          intro ht
          exact hzero (List.any_eq_true.mpr ⟨u, List.mem_range.mpr hu, ht⟩)
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
        exact ⟨by omega, by omega, by omega⟩
      set m1 := M.length
      set M1 := splitX k M
      obtain ⟨hval1, hX1, hY1_lt, hY1_ge, hZ1_lt, hZ1_ge, hiff1⟩ :=
        splitX_spec k M hval (fun u hu => (hall_pos u hu).1)
      set M1r := M1.map rot3
      have hval1r : valid3DM m1 M1r := valid3DM_rot3 m1 M1 hval1
      have hpos1rX : ∀ u < m1, 1 ≤ (M1r.filter fun t => decide (t.1 = u)).length := by
        intro u hu; rw [filter_rot3_1]
        by_cases huk : u < k
        · rw [hY1_lt u huk]; exact (hall_pos u huk).2.1
        · rw [hY1_ge u (by omega) hu]; omega
      have hpos1rY : ∀ u < m1, 1 ≤ (M1r.filter fun t => decide (t.2.1 = u)).length := by
        intro u hu; rw [filter_rot3_2]
        by_cases huk : u < k
        · rw [hZ1_lt u huk]; exact (hall_pos u huk).2.2
        · rw [hZ1_ge u (by omega) hu]; omega
      have hpos1rZ : ∀ u < m1, 1 ≤ (M1r.filter fun t => decide (t.2.2 = u)).length ∧
          (M1r.filter fun t => decide (t.2.2 = u)).length ≤ 3 := by
        intro u hu; rw [filter_rot3_3]; exact hX1 u hu
      set m2 := M1.length
      have hm2_eq : M1r.length = m2 := by simp [M1r, m2]
      set M2 := splitX m1 M1r
      obtain ⟨hval2', hX2', hY2_lt, hY2_ge, hZ2_lt, hZ2_ge, hiff2'⟩ :=
        splitX_spec m1 M1r hval1r hpos1rX
      rw [hm2_eq] at hval2' hX2' hY2_ge hZ2_ge hiff2'
      set M2r := M2.map rot3
      have hval2r : valid3DM m2 M2r := valid3DM_rot3 m2 M2 hval2'
      have hpos2rX : ∀ u < m2, 1 ≤ (M2r.filter fun t => decide (t.1 = u)).length := by
        intro u hu; rw [filter_rot3_1]
        by_cases hum : u < m1
        · rw [hY2_lt u hum]; exact hpos1rY u hum
        · rw [hY2_ge u (by omega) hu]; omega
      have hdeg2rY : ∀ u < m2, 1 ≤ (M2r.filter fun t => decide (t.2.1 = u)).length ∧
          (M2r.filter fun t => decide (t.2.1 = u)).length ≤ 3 := by
        intro u hu; rw [filter_rot3_2]
        by_cases hum : u < m1
        · rw [hZ2_lt u hum]; exact hpos1rZ u hum
        · rw [hZ2_ge u (by omega) hu]; omega
      have hdeg2rZ : ∀ u < m2, 1 ≤ (M2r.filter fun t => decide (t.2.2 = u)).length ∧
          (M2r.filter fun t => decide (t.2.2 = u)).length ≤ 3 := by
        intro u hu; rw [filter_rot3_3]; exact hX2' u hu
      set m3 := M2.length
      have hm3_eq : M2r.length = m3 := by simp [M2r, m3]
      set M3 := splitX m2 M2r
      obtain ⟨hval3', hX3', hY3_lt, hY3_ge, hZ3_lt, hZ3_ge, hiff3'⟩ :=
        splitX_spec m2 M2r hval2r hpos2rX
      rw [hm3_eq] at hval3' hX3' hY3_ge hZ3_ge hiff3'
      have hdeg3 : ∀ u < m3,
          (M3.filter fun t => decide (t.1 = u)).length ≤ 3 ∧
          (M3.filter fun t => decide (t.2.1 = u)).length ≤ 3 ∧
          (M3.filter fun t => decide (t.2.2 = u)).length ≤ 3 := by
        intro u hu
        refine ⟨(hX3' u hu).2, ?_, ?_⟩
        · by_cases hum : u < m2
          · rw [hY3_lt u hum]; exact (hdeg2rY u hum).2
          · rw [hY3_ge u (by omega) hu]; omega
        · by_cases hum : u < m2
          · rw [hZ3_lt u hum]; exact (hdeg2rZ u hum).2
          · rw [hZ3_ge u (by omega) hu]; omega
      obtain ⟨hcub3, hpad_iff⟩ := padToCubic_spec m3 M3 hval3' hdeg3
      have hds := hDspec (padToCubic m3 M3) hcub3
      dsimp only at hds
      rw [hds, hpad_iff, hiff3', has3DMK_rot3, hiff2', has3DMK_rot3, hiff1]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
