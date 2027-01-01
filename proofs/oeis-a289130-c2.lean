import OMAStatements.S_oeis_a289130_c2
import Mathlib

/-!
# A289130: the conjectured limit is wrong

Idea. The fixed point of 00 -> 0010, 01 -> 011, 10 -> 010 is explicit: after the prefix
`0010010011 0` it is the product over m = 3, 7, 15, 31, ... of the blocks

  `(01)^m 0 (011)^m 0`.

Up to the end of the run `(01)^m` with m + 1 = 4 * 2^k there are n = 16 * 2^k - 3k - 9 ones among
28 * 2^k - 3k - 11 letters, so a(n)/n is above 7/4 for infinitely many n and cannot tend to 5/3.
-/

namespace OMA.P_oeis_a289130_c2

open OMA.S_oeis_a289130_c2 Filter Topology

noncomputable section

/-! ### The part of a pass that later letters cannot change -/

/-- The images of complete pairs; `110` is a copied 1 followed by the pair `10`. -/
def core : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: core l
  | 0 :: 1 :: l => 0 :: 1 :: 1 :: core l
  | 1 :: 0 :: l => 0 :: 1 :: 0 :: core l
  | 1 :: 1 :: 0 :: l => 1 :: 0 :: 1 :: 0 :: core l
  | _ => []

lemma core_prefix_step : ∀ x, core x <+: step x := by
  intro x
  induction x using core.induct with
  | case1 l ih => simpa [core, step] using ih
  | case2 l ih => simpa [core, step] using ih
  | case3 l ih => simpa [core, step] using ih
  | case4 l ih => simpa [core, step] using ih
  | case5 l h1 h2 h3 h4 =>
    have : core l = [] := by
      unfold core; split <;> simp_all
    rw [this]; exact List.nil_prefix

lemma core_mono : ∀ x y, x <+: y → core x <+: core y := by
  intro x
  induction x using core.induct with
  | case1 l ih | case2 l ih | case3 l ih | case4 l ih =>
    rintro _ ⟨t, rfl⟩
    simpa [core] using ih (l ++ t) (List.prefix_append _ _)
  | case5 l h1 h2 h3 h4 =>
    intro y _
    have : core l = [] := by
      unfold core; split <;> simp_all
    rw [this]; exact List.nil_prefix

/-- Prefixes of the fixed point. -/
def c : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => core (c n)

lemma c_succ (n : ℕ) : c n <+: c (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => exact core_mono _ _ ih

lemma c_iter (n : ℕ) : c n <+: iter n := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih => exact (core_mono _ _ ih).trans (core_prefix_step _)

/-! ### Words that are read completely -/

inductive Full : List ℕ → Prop
  | nil : Full []
  | p00 {l} : Full l → Full (0 :: 0 :: l)
  | p01 {l} : Full l → Full (0 :: 1 :: l)
  | p10 {l} : Full l → Full (1 :: 0 :: l)
  | p110 {l} : Full l → Full (1 :: 1 :: 0 :: l)

lemma length_core {y : List ℕ} (hy : Full y) :
    ∀ x, x <+: y → 4 * x.length ≤ 3 * (core x).length + 8 := by
  induction hy with
  | nil => intro x hx; simp [List.prefix_nil.1 hx]
  | p00 _ ih | p01 _ ih | p10 _ ih =>
    rintro (_ | ⟨a, _ | ⟨b, x⟩⟩) hx
    · simp
    · simp
    · simp only [List.cons_prefix_cons] at hx
      obtain ⟨rfl, rfl, hx⟩ := hx
      have := ih x hx
      simp only [core, List.length_cons]; omega
  | p110 _ ih =>
    rintro (_ | ⟨a, _ | ⟨b, _ | ⟨d, x⟩⟩⟩) hx
    · simp
    · simp
    · simp
    · simp only [List.cons_prefix_cons] at hx
      obtain ⟨rfl, rfl, rfl, hx⟩ := hx
      have := ih x hx
      simp only [core, List.length_cons]; omega

/-! ### The explicit word -/

def rep (l : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => l ++ rep l m

lemma core_rep01 (m : ℕ) (x : List ℕ) :
    core (rep [0, 1] m ++ x) = rep [0, 1, 1] m ++ core x := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rep, core, ih]

lemma core_rep110 (m : ℕ) (x : List ℕ) :
    core (rep [1, 1, 0] m ++ x) = rep [1, 0, 1, 0] m ++ core x := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rep, core, ih]

lemma full_rep01 (m : ℕ) {x : List ℕ} (h : Full x) : Full (rep [0, 1] m ++ x) := by
  induction m with
  | zero => exact h
  | succ m ih => exact .p01 ih

lemma full_rep110 (m : ℕ) {x : List ℕ} (h : Full x) : Full (rep [1, 1, 0] m ++ x) := by
  induction m with
  | zero => exact h
  | succ m ih => exact .p110 ih

lemma shift110 (m : ℕ) (x : List ℕ) :
    rep [0, 1, 1] m ++ 0 :: x = 0 :: (rep [1, 1, 0] m ++ x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rep, ih]

lemma shift01 (m : ℕ) (x : List ℕ) :
    0 :: 1 :: 0 :: (rep [1, 0, 1, 0] m ++ x) = rep [0, 1] (2 * m + 1) ++ 0 :: x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : rep [0, 1] (2 * (m + 1) + 1) = 0 :: 1 :: 0 :: 1 :: rep [0, 1] (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring]; rfl
    rw [e, List.cons_append, List.cons_append, List.cons_append, List.cons_append, ← ih]
    rfl

/-- One block `(01)^m 0 (011)^m 0`, followed by `x`. -/
def U (m : ℕ) (x : List ℕ) : List ℕ := rep [0, 1] m ++ 0 :: (rep [0, 1, 1] m ++ 0 :: x)

lemma core_U (m : ℕ) (x : List ℕ) :
    core (U m x) = rep [0, 1, 1] m ++ 0 :: (rep [0, 1] (2 * m + 1) ++ 0 :: core x) := by
  rw [U, core_rep01, shift110, core, core_rep110, ← shift01]

lemma full_U (m : ℕ) {x : List ℕ} (h : Full x) : Full (U m x) := by
  rw [U, shift110]
  exact full_rep01 m (.p00 (full_rep110 m h))

/-- `k` blocks, with m, 2m + 1, 4m + 3, ... -/
def T : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, m => U m (T k (2 * m + 1))

def mu : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => mu k (2 * m + 1)

lemma full_T (k : ℕ) : ∀ m, Full (T k m) := by
  induction k with
  | zero => exact fun _ => .nil
  | succ k ih => exact fun m => full_U m (ih _)

lemma core_T (k : ℕ) : ∀ m, rep [0, 1] m ++ 0 :: core (T k m) =
    T k m ++ (rep [0, 1] (mu k m) ++ [0]) := by
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    rw [T, core_U, ih, mu, U]
    simp only [List.append_assoc, List.cons_append]

lemma T_succ (k : ℕ) : ∀ m, T (k + 1) m = T k m ++ U (mu k m) [] := by
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    change U m (T (k + 1) (2 * m + 1)) = U m (T k (2 * m + 1)) ++ U (mu k (2 * m + 1)) []
    rw [ih]; simp [U]

def pre : List ℕ := [0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0]

/-- Prefixes of the explicit word. -/
def V (k : ℕ) : List ℕ := pre ++ T k 3

/-- The explicit word up to the end of the `k`-th run of 01. -/
def X (k : ℕ) : List ℕ := pre ++ (T k 3 ++ rep [0, 1] (mu k 3))

lemma core_V (k : ℕ) : core (V k) = X k ++ [0] := by
  have h := core_T k 3
  have e : core (V k) = pre ++ (rep [0, 1] 3 ++ 0 :: core (T k 3)) := by
    simp [V, pre, core, rep]
  rw [e, h, X]; simp

lemma full_V (k : ℕ) : Full (V k) :=
  .p00 (.p10 (.p01 (.p00 (.p110 (full_T k 3)))))

lemma X_prefix (k : ℕ) : X k ++ [0] <+: V (k + 1) := by
  refine ⟨rep [0, 1, 1] (mu k 3) ++ [0], ?_⟩
  rw [V, T_succ, X, U]; simp

lemma c_V (n : ℕ) : c n <+: V n := by
  induction n with
  | zero => exact ⟨[1, 0, 0, 1, 0, 0, 1, 1, 0], rfl⟩
  | succ n ih =>
    have h := core_mono _ _ ih
    rw [core_V] at h
    exact h.trans (X_prefix n)

lemma V_le {m n : ℕ} (h : m ≤ n) : V m <+: V n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    rw [V, V, T_succ, ← List.append_assoc]
    exact List.prefix_append _ _

lemma length_c (n : ℕ) : n + 1 < (c (n + 1)).length := by
  have key : ∀ n, n + 10 ≤ (c (n + 3)).length := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have := length_core (full_V _) _ (c_V (n + 3))
      change _ ≤ (core (c (n + 3))).length
      omega
  rcases n with _ | _ | n
  · decide
  · decide
  · have := key n
    change _ < (c (n + 3)).length
    omega

lemma W_eq {k i : ℕ} (h : i < (V k).length) : W i = (V k)[i] := by
  have h1 : i < (c (i + 1)).length := by have := length_c i; omega
  have h2 : i < (iter (i + 1)).length := lt_of_lt_of_le h1 (c_iter _).length_le
  have h3 : i < (V (i + 1)).length := lt_of_lt_of_le h1 (c_V _).length_le
  have e1 : (iter (i + 1))[i] = (c (i + 1))[i] := ((c_iter (i + 1)).getElem h1).symm
  have e2 : (c (i + 1))[i] = (V (i + 1))[i] := (c_V (i + 1)).getElem h1
  have e3 : (V (i + 1))[i] = (V k)[i] := by
    rcases le_total k (i + 1) with hm | hm
    · exact ((V_le hm).getElem h).symm
    · exact (V_le hm).getElem h3
  rw [W, List.getD_eq_getElem _ _ h2, e1, e2, e3]

lemma map_W {k : ℕ} {y : List ℕ} (h : y <+: V k) : (List.range y.length).map W = y := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, W_eq (lt_of_lt_of_le h2 h.length_le)]
    exact (h.getElem h2).symm

/-! ### Counting -/

lemma count_range (b N : ℕ) :
    ((List.range N).map W).count b = Nat.count (fun i => W i = b) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Nat.count_succ]
    simp [List.count_singleton]

lemma length_rep (l : List ℕ) (m : ℕ) : (rep l m).length = m * l.length := by
  induction m with
  | zero => simp [rep]
  | succ m ih => simp [rep, ih]; ring

lemma count_rep (b : ℕ) (l : List ℕ) (m : ℕ) : (rep l m).count b = m * l.count b := by
  induction m with
  | zero => simp [rep]
  | succ m ih => simp [rep, ih]; ring

lemma mu_eq (k : ℕ) : ∀ m, mu k m + 1 = (m + 1) * 2 ^ k := by
  induction k with
  | zero => intro m; simp [mu]
  | succ k ih => intro m; rw [mu, ih]; ring

lemma length_T (k : ℕ) : ∀ m, (T k m).length + 3 * k + 5 * (m + 1) = 5 * (m + 1) * 2 ^ k := by
  induction k with
  | zero => intro m; simp [T]
  | succ k ih =>
    intro m
    have h := ih (2 * m + 1)
    have e : 5 * (m + 1) * 2 ^ (k + 1) = 5 * (2 * m + 1 + 1) * 2 ^ k := by ring
    rw [e, ← h]
    simp [T, U, length_rep]; ring

lemma count_T (k : ℕ) : ∀ m, (T k m).count 1 + 3 * k + 3 * (m + 1) = 3 * (m + 1) * 2 ^ k := by
  induction k with
  | zero => intro m; simp [T]
  | succ k ih =>
    intro m
    have h := ih (2 * m + 1)
    have e : 3 * (m + 1) * 2 ^ (k + 1) = 3 * (2 * m + 1 + 1) * 2 ^ k := by ring
    rw [e, ← h]
    simp [T, U, count_rep]; ring

lemma length_X (k : ℕ) : (X k).length + 3 * k + 11 = 28 * 2 ^ k := by
  have h1 := length_T k 3
  have h2 := mu_eq k 3
  simp [X, pre, length_rep]
  omega

lemma count_X (k : ℕ) : (X k).count 1 + 3 * k + 9 = 16 * 2 ^ k := by
  have h1 := count_T k 3
  have h2 := mu_eq k 3
  simp [X, pre, count_rep]
  omega

/-! ### The position of the last 1 of the k-th run of 01 -/

lemma rep_last (m : ℕ) : rep [0, 1] (m + 1) = (rep [0, 1] m ++ [0]) ++ [1] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change [0, 1] ++ rep [0, 1] (m + 1) = ([0, 1] ++ rep [0, 1] m ++ [0]) ++ [1]
    rw [ih]; simp

lemma X_last (k : ℕ) : ∃ Y, X k = Y ++ [1] := by
  obtain ⟨m, hm⟩ : ∃ m, mu k 3 = m + 1 := by
    have := mu_eq k 3
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact ⟨mu k 3 - 1, by omega⟩
  refine ⟨pre ++ (T k 3 ++ (rep [0, 1] m ++ [0])), ?_⟩
  rw [X, hm, rep_last]; simp

lemma a_val (k : ℕ) : a (16 * 2 ^ k - 3 * k - 9) + 3 * k + 11 = 28 * 2 ^ k := by
  have hX : X k <+: V (k + 1) := (List.prefix_append _ _).trans (X_prefix k)
  have hc' := count_X k
  have hl' := length_X k
  obtain ⟨Y, hY⟩ := X_last k
  rw [hY] at hX hc' hl'
  simp at hc' hl'
  have hYV : Y <+: V (k + 1) := (List.prefix_append _ _).trans hX
  have hc : Nat.count (fun i => W i = 1) Y.length = 16 * 2 ^ k - 3 * k - 9 - 1 := by
    rw [← count_range, map_W hYV]
    omega
  have hl : Y.length < (V (k + 1)).length := by
    have := hX.length_le
    simp at this; omega
  have hW : W Y.length = 1 := by
    have h := hX.getElem (i := Y.length) (by simp)
    rw [W_eq hl, ← h]; simp
  have hn := Nat.nth_count (p := fun i => W i = 1) hW
  rw [hc] at hn
  rw [a, hn]
  omega

theorem no_lim : ¬ Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (5 / 3)) := by
  intro h
  have h1 : Tendsto (fun k : ℕ => 16 * 2 ^ k - 3 * k - 9) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have := k.lt_two_pow_self
    simp only [id]; omega
  have h2 := ge_of_tendsto (h.comp h1) (Eventually.of_forall fun k => (?_ : (7 / 4 : ℝ) ≤ _))
  · norm_num at h2
  · have hp := k.lt_two_pow_self
    have hv := a_val k
    have hpos : (0 : ℝ) < ((16 * 2 ^ k - 3 * k - 9 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    simp only [Function.comp]
    rw [le_div_iff₀ hpos]
    have : 7 * (16 * 2 ^ k - 3 * k - 9) ≤ 4 * a (16 * 2 ^ k - 3 * k - 9) := by omega
    have : (7 : ℝ) * ((16 * 2 ^ k - 3 * k - 9 : ℕ) : ℝ) ≤ 4 * a (16 * 2 ^ k - 3 * k - 9) := by
      exact_mod_cast this
    linarith

end

end OMA.P_oeis_a289130_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289130_c2.main) :=
  fun h => OMA.P_oeis_a289130_c2.no_lim h.1
