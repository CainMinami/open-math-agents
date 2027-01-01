import OMAStatements.S_oeis_a288217

namespace OMA.S_oeis_a288217

open Filter Topology List





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h10 : ∀ l, P l → P (1 :: 0 :: l)) (hz : P [0]) (ho : P [1])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hoy : ∀ y l, P ((y + 1) :: l) → P (1 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  let rec go : ∀ u, P u
    | [] => h0
    | 0::0::l => h00 l (go l)
    | 1::0::l => h10 l (go l)
    | [1] => ho
    | 1::(y+1)::l => hoy y l (go ((y+1)::l))
    | [0] => hz
    | 0::(y+1)::l => hzy y l (go ((y+1)::l))
    | (x+2)::l => hx x l (go l)
  exact go

lemma step_cut (u : List ℕ) : ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w := by
  intro w
  induction u using step_rec <;> simp_all [step]

/-! ### Tokens -/

/-- The token j is the word 0^j 1 0. -/
def tok (j : ℕ) : List ℕ := replicate j 0 ++ [1, 0]

/-- The word of a list of tokens. -/
def flat (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 10 -> 010, 010 -> 0010, 0010 -> 10.00010, 00010 -> 10.000010,
000010 -> 10.0010.00010. -/
def tauT : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [0, 3]
  | 3 => [0, 4]
  | _ => [0, 2, 3]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 0, 1, 2, 3 or 4. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma flat_cons (k : ℕ) (s : List ℕ) : flat (k :: s) = tok k ++ flat s := by
  simp [flat]

lemma flat_append (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

lemma tau_cons (k : ℕ) (s : List ℕ) : tau (k :: s) = tauT k ++ tau s := by
  simp [tau]

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma tau_single (k : ℕ) : tau [k] = tauT k := by
  simp [tau]

lemma tauT_valid (k : ℕ) : Valid (tauT k) := by
  intro x hx
  rcases k with _ | _ | _ | _ | k <;> simp [tauT] at hx <;> omega

lemma tau_valid (s : List ℕ) : Valid (tau s) := by
  intro x hx
  simp only [tau, mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact tauT_valid k x hk

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : k ≤ 4 ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma valid_single {x : ℕ} (hx : x ≤ 4) : Valid [x] := by
  intro y hy
  simp at hy
  omega

lemma step_flat_append (s w : List ℕ) : step (flat s ++ w) = step (flat s) ++ step w := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have e1 : flat (k :: s) ++ w = replicate k 0 ++ 1 :: 0 :: (flat s ++ w) := by
      simp [flat_cons, tok]
    have e2 : flat (k :: s) = replicate k 0 ++ 1 :: 0 :: flat s := by
      simp [flat_cons, tok]
    rw [e1, step_cut (replicate k 0) (flat s ++ w), ih, e2,
      step_cut (replicate k 0) (flat s)]
    simp only [append_assoc]

lemma step_tok (k : ℕ) (hk : k ≤ 4) : step (tok k) = flat (tauT k) := by
  interval_cases k <;> rfl

lemma step_flat (s : List ℕ) (hs : Valid s) : step (flat s) = flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    have e : flat (k :: s) = flat [k] ++ flat s := by simp [flat]
    rw [e, step_flat_append, show flat [k] = tok k by simp [flat], step_tok k hk, ih hs',
      tau_cons, flat_append]

lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, tau_append, ih]

lemma tauIter_valid (n : ℕ) (s : List ℕ) (hs : Valid s) : Valid (tau^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact tau_valid _

/-! ### The iterates -/

/-- X n: the tokens of iterate n before its last two letters 00. -/
def X : ℕ → List ℕ
  | 0 => []
  | n + 1 => tau (X n) ++ [0]

lemma X_valid (n : ℕ) : Valid (X n) := by
  induction n with
  | zero => intro x hx; simp [X] at hx
  | succ n ih =>
    intro x hx
    simp only [X, mem_append, mem_singleton] at hx
    rcases hx with hx | hx
    · exact tau_valid _ x hx
    · omega

lemma iter_eq (n : ℕ) : iter n = flat (X n) ++ [0, 0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih, step_flat_append,
      step_flat _ (X_valid n), X, flat_append, append_assoc]
    rfl

lemma X_succ (n : ℕ) : X (n + 1) = tau^[n] [0] ++ X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : X (n + 1 + 1) = tau (X (n + 1)) ++ [0] := rfl
    rw [h1]
    conv_lhs => rw [ih]
    rw [tau_append, Function.iterate_succ_apply', append_assoc]
    rfl

/-- The first part of iterate n + 1 is the word of the tokens tau^n(0). -/
lemma iter_first (n : ℕ) : flat (tau^[n] [0]) <+: iter (n + 1) := by
  rw [iter_eq, X_succ, flat_append, append_assoc]
  exact prefix_append _ _

/-! ### The limiting word -/

/-- Q m: the word of the tokens tau^(3m)(2). -/
def Q (m : ℕ) : List ℕ := flat (tau^[3 * m] [2])

lemma tau_three_two : tau^[3] [2] = [2] ++ [1, 0, 2, 3] := rfl

lemma Q_prefix_succ (m : ℕ) : Q m <+: Q (m + 1) := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, tau_three_two,
    tauIter_append, flat_append]
  exact prefix_append _ _

lemma Q_prefix {m n : ℕ} (h : m ≤ n) : Q m <+: Q n := by
  induction n, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (Q_prefix_succ n)

lemma flat_length_pos (s : List ℕ) (hs : s ≠ []) : 1 ≤ (flat s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [flat_cons, length_append]
    simp [tok]
    omega

lemma tauT_ne_nil (k : ℕ) : tauT k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [tauT]

lemma tau_ne_nil (s : List ℕ) (hs : s ≠ []) : tau s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [tau_cons]
    intro h
    exact tauT_ne_nil k (append_eq_nil_iff.mp h).1

lemma tauIter_ne_nil (n : ℕ) (s : List ℕ) (hs : s ≠ []) : tau^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (tau_ne_nil s hs)

lemma tauIter_nil (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma Q_length_succ (m : ℕ) : (Q m).length + 1 ≤ (Q (m + 1)).length := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, tau_three_two,
    tauIter_append, flat_append, length_append]
  have := flat_length_pos _ (tauIter_ne_nil (3 * m) [1, 0, 2, 3] (by simp))
  omega

lemma Q_length (m : ℕ) : m + 4 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := Q_length_succ m
    omega

/-- Q m begins iterate 3k for every k >= m + 1. -/
lemma stable (m k : ℕ) (h : m ≤ k) : Q m <+: iter (3 * (k + 1)) := by
  have e : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
  rw [e]
  refine (Q_prefix h).trans ?_
  have hq : Q k = flat (tau^[3 * k + 2] [0]) := by
    unfold Q
    rw [Function.iterate_add_apply]
    rfl
  rw [hq]
  exact iter_first _

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma W_eq (m i : ℕ) (hi : i < (Q m).length) : W i = (Q m).getD i 0 := by
  unfold W
  have hi' : i < (Q i).length := by have := Q_length i; omega
  rw [← getD_prefix (stable i i le_rfl) hi']
  rcases le_total i m with h | h
  · exact getD_prefix (Q_prefix h) hi'
  · exact (getD_prefix (Q_prefix h) hi).symm

/-! ### The golden ratio -/

lemma phi_exists : ∃ x : ℝ, 1.618 ≤ x ∧ x ≤ 1.6181 ∧ x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 2 - x - 1) (Set.Icc 1.618 1.6181) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.618 : ℝ) ≤ 1.6181 by norm_num) hc
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The golden ratio, the Perron root of the token morphism. -/
noncomputable def phi : ℝ := Classical.choose phi_exists

lemma phi_spec : 1.618 ≤ phi ∧ phi ≤ 1.6181 ∧ phi ^ 2 - phi - 1 = 0 :=
  Classical.choose_spec phi_exists

/-- The limiting number of letters 0 per letter 1, phi^2 = phi + 1. -/
noncomputable def cc : ℝ := phi + 1

lemma cc_bounds : 2.618 ≤ cc ∧ cc ≤ 2.6181 := by
  obtain ⟨h1, h2, -⟩ := phi_spec
  unfold cc
  constructor <;> linarith

/-! ### Deviation of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) + (s.length : ℝ) - cc * (s.length : ℝ)

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, sum_append, length_append]
  push_cast
  ring

lemma g_single (k : ℕ) : g [k] = k + 1 - cc := by
  simp [g]

lemma g_rec (s : List ℕ) (hs : Valid s) : g (tau (tau s)) = (1 - phi) * g (tau s) := by
  obtain ⟨-, -, hp⟩ := phi_spec
  induction s with
  | nil => simp [tau,g]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := valid_cons hs
    have eq : g (tau (tau [x])) = (1-phi)*g (tau [x]) := by
      interval_cases x <;> norm_num [g,tau,tauT,cc]
      · linear_combination -hp
      · linear_combination -hp
      · linear_combination -2*hp
      · linear_combination -2*hp
      · linear_combination -3*hp
    rw [show x::s=[x]++s from rfl]
    simp only [tau_append,g_append]
    linear_combination eq + ih hs

lemma g_one (x : ℕ) (hx : x ≤ 4) : |g (tau [x])| ≤ 0.77 := by
  obtain ⟨h1,h2⟩ := cc_bounds
  interval_cases x <;> norm_num [g,tau,tauT,abs_le] <;> constructor <;> linarith

lemma g_decay (j x : ℕ) (hx : x ≤ 4) : |g (tau^[j + 1] [x])| ≤ 0.77 * 0.62 ^ j := by
  obtain ⟨hp1, hp2, -⟩ := phi_spec
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_zero, mul_one]
    exact g_one x hx
  | succ j ih =>
    have hv : Valid (tau^[j] [x]) := tauIter_valid j _ (valid_single hx)
    have e : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, g_rec _ hv, ← e1, abs_mul, abs_of_neg (by linarith : 1 - phi < 0), neg_sub, pow_succ]
    have hp : 0 ≤ (0.62 : ℝ) ^ j := by positivity
    have h := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ phi - 1)
    have h2 : (phi - 1) * (0.77 * 0.62 ^ j) ≤ 0.62 * (0.77 * 0.62 ^ j) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

lemma g_bound (j x : ℕ) (hx : x ≤ 4) : |g (tau^[j] [x])| ≤ 2.4 := by
  obtain ⟨h1, h2⟩ := cc_bounds
  rcases j with _ | j
  · simp only [Function.iterate_zero, id, g_single]
    have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
    have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    rw [abs_le]
    constructor <;> linarith
  · have h := g_decay j x hx
    have : (0.62 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-! ### Prefixes of token lists -/

noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, count_append]
  push_cast
  ring

lemma gL_tok (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, count_replicate]

lemma gL_tok_take (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((tok k).take r)| ≤ 5 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hz : ((tok k).take r).count 0 ≤ 5 := by
    calc ((tok k).take r).count 0 ≤ (tok k).count 0 := Sublist.count_le _ (take_sublist _ _)
      _ ≤ 5 := by simp [tok]; omega
  have ho : ((tok k).take r).count 1 ≤ 1 := by
    calc ((tok k).take r).count 1 ≤ (tok k).count 1 := Sublist.count_le _ (take_sublist _ _)
      _ ≤ 1 := by simp [tok, count_replicate]
  have hz' : (((tok k).take r).count 0 : ℝ) ≤ 5 := by exact_mod_cast hz
  have ho' : (((tok k).take r).count 1 : ℝ) ≤ 1 := by exact_mod_cast ho
  have hz0 : (0 : ℝ) ≤ ((tok k).take r).count 0 := Nat.cast_nonneg _
  have ho0 : (0 : ℝ) ≤ ((tok k).take r).count 1 := Nat.cast_nonneg _
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma gL_flat (s : List ℕ) : gL (flat s) = g s := by
  induction s with
  | nil => simp [gL,flat,g]
  | cons x s ih =>
    rw [show x::s=[x]++s from rfl,flat_append,gL_append,ih,g_append]
    simp [flat,gL_tok]

-- A prefix of a concatenation ends in the first or the second block.
def Bnd (s : List ℕ) (b : ℝ) := ∀ i, |gL (s.take i)| ≤ b

lemma joinB {s t : List ℕ} {a b c : ℝ} (h : Bnd s a) (k : Bnd t b)
    (ha : a ≤ c) (hb : |gL s|+b ≤ c) : Bnd (s++t) c := by
  intro i
  rcases le_total i s.length with hi|hi
  · rw [take_append_of_le_length hi]
    exact (h i).trans ha
  rw [take_append,take_of_length_le hi,gL_append]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl (k _)).trans hb)

-- D bounds a full block and B a prefix. The image of a token contains
-- at most three tokens, so an allowance of 3D suffices for completed blocks.
lemma liftB (j : ℕ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h : ∀ x, x ≤ 4 → Bnd (flat (tau^[j] [x])) B)
    (gD : ∀ x, x ≤ 4 → |g (tau^[j] [x])| ≤ D)
    (x : ℕ) (hx : x ≤ 4) :
    Bnd (flat (tau^[j+1] [x])) (B + 3*D) := by
  have e (s : List ℕ) (hv : Valid s) :
      Bnd (flat (tau^[j] s)) (B+s.length*D) := by
    induction s with
    | nil => intro i;simpa [tauIter_nil,flat,gL] using hB
    | cons k s hs =>
      obtain ⟨hk,hv⟩ := valid_cons hv
      rw [show k::s=[k]++s from rfl,tauIter_append,flat_append,length_append]
      refine joinB (h k hk) (hs hv) ?_ ?_
      · exact le_add_of_nonneg_right (by positivity)
      · rw [gL_flat]
        simp only [length_singleton]
        push_cast
        linarith [gD k hk]
  rw [Function.iterate_succ_apply,tau_single]
  have hlen : ((tauT x).length : ℝ) ≤ 3 := by interval_cases x <;> norm_num [tauT]
  intro i
  exact (e _ (tauT_valid x) i).trans (by gcongr)


lemma block0 (x : ℕ) (hx : x ≤ 4) : Bnd (flat (tau^[0] [x])) 5 := by
  simpa [flat,Bnd] using gL_tok_take x hx

lemma block1 (j x : ℕ) (hx : x ≤ 4) : Bnd (flat (tau^[j+1] [x])) (21-8*0.62^j) := by
  induction j generalizing x with
  | zero =>
    intro i
    linarith [liftB 0 5 2.4 (by norm_num) (by norm_num) block0 (g_bound 0) x hx i]
  | succ j ih =>
    have h : (0:ℝ) ≤ 0.62^j := by positivity
    have h' : (0.62:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    intro i
    rw [pow_succ]
    linarith [liftB (j+1) (21-8*0.62^j) (0.77*0.62^j) (by linarith)
      (by positivity) ih (g_decay j) x hx i]

lemma word_prefix_bound (m N : ℕ) (_hN : N ≤ (Q m).length) : |gL ((Q m).take N)| ≤ 21 := by
  unfold Q
  cases 3*m with
  | zero => linarith [block0 2 (by decide) N]
  | succ j =>
    have h : (0:ℝ) ≤ 0.62^j := by positivity
    linarith [block1 j 2 (by decide) N]

lemma Q_letters (m : ℕ) : ∀ x ∈ Q m, x ≤ 1 := by
  intro x hx
  simp only [Q, flat, mem_flatMap, tok] at hx
  obtain ⟨k, -, hk⟩ := hx
  simp at hk
  omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (Q i).length := by have := Q_length i; omega
  rw [W_eq i i hi, getD_eq_getElem _ _ hi]
  exact Q_letters _ _ (getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (m N : ℕ) (hN : N ≤ (Q m).length) :
    Z N = ((Q m).take N).count 0 ∧ O N = ((Q m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (Q m).length := by omega
    have hW : W N = (Q m)[N] := by rw [W_eq m N hN', getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, O_succ, h1, h2, take_add_one, getElem?_eq_getElem hN',
      count_append, count_append, hW]
    simp [count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma D_bound (N : ℕ) : |D N| ≤ 21 := by
  have hN : N ≤ (Q N).length := by have := Q_length N; omega
  obtain ⟨h1, h2⟩ := counts_eq N N hN
  have e : D N = gL ((Q N).take N) := by simp [D, gL, h1, h2]
  rw [e]
  exact word_prefix_bound N N hN

lemma O_add_Z (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [O_succ, Z_succ]
    have := W_le N
    split_ifs <;> omega

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = 3 - phi = 1.38196... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma m0_bounds : 1.3819 ≤ m0 ∧ m0 ≤ 1.3821 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  unfold m0
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

lemma zeros_infinite : (Set.ofPred (fun i => W i = 0)).Infinite := by
  intro hf
  let N := 10 * hf.toFinset.card + 20000
  have hc : Z N ≤ hf.toFinset.card := Nat.count_le_card (p := fun i => W i = 0) hf N
  have hN : 10 * (Z N : ℝ) + 20000 ≤ N := by
    exact_mod_cast (show 10 * Z N + 20000 ≤ N by omega)
  have hs : (O N : ℝ) + Z N = N := by exact_mod_cast O_add_Z N
  have h := (abs_le.mp (D_bound N)).1
  unfold D at h
  linarith only [hs, hN, h, Nat.cast_nonneg (α := ℝ) (O N),
    mul_le_mul_of_nonneg_right cc_bounds.1 (Nat.cast_nonneg (O N))]

lemma a_spec (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n ∧ O (a n) = a n - n := by
  have hx : Z (a n) = n := (Nat.count_nth_succ_of_infinite zeros_infinite (n - 1)).trans
    (Nat.sub_add_cancel hn)
  have := O_add_Z (a n)
  exact ⟨hx, by omega⟩

/-- At the n-th 0, m n - a(n) = D/c. -/
lemma a_dev (n : ℕ) (hn : 1 ≤ n) : m0 * n - a n = D (a n) / cc := by
  obtain ⟨hc1, -⟩ := cc_bounds
  have hc : cc ≠ 0 := by linarith
  obtain ⟨hZ, hO⟩ := a_spec n hn
  have hle : n ≤ a n := by have := O_add_Z (a n); omega
  unfold D m0
  rw [hZ, hO]
  push_cast [hle]
  field_simp
  ring

/-- A linear scan of a word, checking 10000 (t + 1) < 23819 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 23819 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma chk_spec : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 23819 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil => simp
  | cons x l ih =>
    intro t z h i hi hx
    by_cases e : x = 0 <;> simp [chk,e] at h <;> rcases i with _|i <;>
      simp [e,take_succ_cons] at hi hx ⊢
    · exact h.1
    · have := ih (t+1) (z+1) h.2 i hi hx
      omega
    · have := ih (t+1) z h i hi hx
      omega

lemma Q2_length : (Q 2).length = 76 := by decide +kernel

lemma chk_word : chk (Q 2) 0 0 = true := by decide +kernel

lemma bound_small (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 76) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  let t := Nat.nth (fun i => W i = 0) (n - 1)
  have ht : t+1=a n := rfl
  have hlen := Q2_length
  have hc := chk_spec (Q 2) 0 0 chk_word t (by omega)
    (by rw [← W_eq 2 t (by omega)];exact Nat.nth_mem_of_infinite zeros_infinite _)
  simp only [zero_add,← (counts_eq 2 (a n) (by omega)).1,ht,(a_spec n hn).1] at hc
  have hle : n ≤ a n := by have := O_add_Z (a n); have := (a_spec n hn).1;omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 23819 * n := by
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.3819 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma bound_large (n : ℕ) (hn : 1 ≤ n) (ha : 76 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right m0_bounds.2 hp.le
  have hA : (76 : ℝ) < a n := by exact_mod_cast ha
  have hc := cc_bounds.1
  have h : |m0 * n - a n| < 9 := by
    rw [a_dev n hn, abs_div, abs_of_pos (show 0 < cc by linarith), div_lt_iff₀ (by linarith)]
    linarith [D_bound (a n)]
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rw [show m0 - (a n : ℝ) / n = (m0 * n - a n) / n by field_simp,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

end OMA.S_oeis_a288217

open OMA.S_oeis_a288217 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288217.main := by
  obtain ⟨hm1, hm2⟩ := m0_bounds
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hc : 0 < cc := by linarith
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => 21 / cc / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (21 / cc)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdev := a_dev n hn
    have hD := D_bound (a n)
    have e : (a n : ℝ) / n - m0 = -(D (a n) / cc) / n := by
      rw [← hdev]
      field_simp
      ring
    rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_div, abs_of_pos hc, abs_of_pos hnpos]
    gcongr
  · intro n hn
    exact (le_or_gt (a n) 76).elim (bound_small n hn) (bound_large n hn)
