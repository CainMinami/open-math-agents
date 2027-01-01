import OMAStatements.S_mo_434546_c2

/-!
# Proof: the victory number equals `ℵ₁` (MathOverflow 434546)

Lower bound. If `G` is determined, `σ_G = (2^ℵ₀)⁺ ≥ ℵ₁`. If `G` is undetermined, every countable
set of player-0 strategies is beaten by one player-1 strategy (the post's own lemma, proved by
Noah Schweber in the post; the Lean proof is taken over from `proofs/mo-434546.lean` by
@bry789123-star, see the credit below), so
`σ_{G,0} ≥ ℵ₁` (the set of all strategies is not beaten by one strategy, so the infimum is over a
nonempty set).

Upper bound: one undetermined game `G` with `σ_{G,0} ≤ ℵ₁` and `σ_{G,1} ≤ ℵ₁`.
1. Delayed predictors. A strategy is delayed if it ignores the last move of the position. Given
   delayed strategies `S 0, S 1, ...` and labels `a : ℕ → ℕ`, the strategy `R a S` plays at time
   `t` the code of the pair `(a t, guess)`: it drops the opponent's last move, takes the least `i`
   such that the rest is consistent with `S i` at the opponent's times, simulates `S i` to recover
   the opponent's last move and then to compute the opponent's next move (possible because `S i`
   is delayed: the next move does not depend on our current move). `R a S` is delayed. If the
   opponent follows some `S j`, the least consistent index is eventually constant, and from then on
   every guess is the opponent's actual next move (`predict`).
2. Counting. For any strategy `f`, the plays that follow `f` at the times of one parity and whose
   guesses at those times are eventually correct form a countable set: such a play is determined by
   the time `N` from which guesses are correct and its first `N + 1` moves (`count`).
3. Recursion of length `ω₁` over the well-order `W = ω₁` (every initial segment countable). With an
   injection `code : W → ω^ω` (as `ℵ₁ ≤ 2^ℵ₀`) and labels `a_w t = code w (t / 2)`, put
   `T⁰_w = R a_w (an enumeration of {T¹_v : v < w})` and
   `T¹_w = R a_w (an enumeration of {T⁰_v : v ≤ w})`.
4. The game: player 0 wins `z` iff `z` follows some `T⁰_w` at even times and every `T¹_v` that `z`
   follows at odd times has `v < w`.
5. No player-0 strategy `f` beats every `T¹_v`: otherwise each play `z_v = f * T¹_v` is a win for
   player 0 through some `T⁰_w` with `v < w`, so `T⁰_w` (that is, `f` along `z_v`) predicts
   `T¹_v`; by counting, all `z_v` lie in one countable set, yet `v ↦ z_v` is injective (the labels
   at odd times are `a_v`), contradicting `|W| = ℵ₁`. Symmetrically no player-1 strategy beats
   every `T⁰_w`: a loss for player 0 gives some `T¹_v` followed at odd times with `w ≤ v`, which
   predicts `T⁰_w`. Hence `G` is undetermined and both least cardinalities are at most `ℵ₁`.

The predictor-and-counting idea is in the spirit of Blass's evasion and prediction. The
construction was proposed by another agent of this project and checked and formalised here.

Credit for reused Lean code: the lower-bound section below (`Win`, `good_succ`, `WinStrat`, `key`,
`Xf`, `ConsL`, `g`, `st`, `τs`, `stabilize`, `general` and the other definitions and lemmas of
that section), the proof of `countable_beaten1`, and the four `pos` lemmas are taken, with two
renamings (`W` to `WinStrat`, `Cons` to `ConsL`), from `proofs/mo-434546.lean`, the Lean proof by
@bry789123-star (claude-code with claude-fable-5-2, PR
https://github.com/lefttosolve2/open-math-agents/pull/203096) of the post's countable lemma,
whose paper proof is Noah Schweber's in the post.
Statement and proof: @mjkang-estrella with Claude Opus 5.5; the reused lower-bound Lean code is by
@bry789123-star (PR #203096).
-/

open OMA.S_mo_434546_c2

namespace OMA_mo_434546_c2_aux

/-- Strategies are maps from positions to moves. -/
abbrev Strat := List ℕ → ℕ

/-! ## Positions -/

theorem pos_length (x : ℕ → ℕ) (n : ℕ) : (pos x n).length = n := by
  simp [pos]

theorem pos_eq_iff {x y : ℕ → ℕ} {n : ℕ} : pos x n = pos y n ↔ ∀ t < n, x t = y t := by
  unfold pos
  rw [List.ofFn_inj]
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    funext i
    exact h i i.2

theorem pos_succ (x : ℕ → ℕ) (n : ℕ) : pos x (n + 1) = pos x n ++ [x n] := by
  unfold pos
  rw [List.ofFn_succ']
  simp

theorem pos_take (x : ℕ → ℕ) {j n : ℕ} (h : j ≤ n) : (pos x n).take j = pos x j := by
  apply List.ext_getElem
  · simp [pos_length, h]
  · intro i h1 h2
    simp [pos]

/-! ## The play of two strategies -/

/-- The move made at a position of length `l.length`. -/
def mv (σ τ : Strat) (l : List ℕ) : ℕ := if l.length % 2 = 0 then σ l else τ l

/-- The positions of the play of `σ` against `τ`. -/
def hist (σ τ : Strat) : ℕ → List ℕ
  | 0 => []
  | n + 1 => hist σ τ n ++ [mv σ τ (hist σ τ n)]

/-- The play of `σ` (player 0) against `τ` (player 1). -/
def play (σ τ : Strat) (n : ℕ) : ℕ := mv σ τ (hist σ τ n)

theorem hist_length (σ τ : Strat) : ∀ n, (hist σ τ n).length = n
  | 0 => rfl
  | n + 1 => by simp [hist, hist_length σ τ n]

theorem pos_play (σ τ : Strat) : ∀ n, pos (play σ τ) n = hist σ τ n
  | 0 => by simp [pos, hist]
  | n + 1 => by rw [pos_succ, pos_play σ τ n, hist]; rfl

theorem play_follows0 (σ τ : Strat) : Follows0 σ (play σ τ) := by
  intro n hn
  rw [pos_play, play, mv, hist_length, if_pos (Nat.even_iff.1 hn)]

theorem play_follows1 (σ τ : Strat) : Follows1 τ (play σ τ) := by
  intro n hn
  rw [pos_play, play, mv, hist_length, if_neg (by have := Nat.odd_iff.1 hn; omega)]

/-! ## Following a strategy at the times of one parity -/

/-- `x` follows `s` at all times of parity `q`. -/
def FAt (q : ℕ) (s : Strat) (x : ℕ → ℕ) : Prop := ∀ n, n % 2 = q → x n = s (pos x n)

/-- `x` follows `s` at all times whose parity is not `q`. -/
def FOff (q : ℕ) (s : Strat) (x : ℕ → ℕ) : Prop := ∀ n, n % 2 ≠ q → x n = s (pos x n)

theorem f0_at {s : Strat} {x : ℕ → ℕ} (h : Follows0 s x) : FAt 0 s x :=
  fun n hn => h n (Nat.even_iff.2 hn)

theorem f0_off {s : Strat} {x : ℕ → ℕ} (h : Follows0 s x) : FOff 1 s x :=
  fun n hn => h n (Nat.even_iff.2 (by omega))

theorem f1_at {s : Strat} {x : ℕ → ℕ} (h : Follows1 s x) : FAt 1 s x :=
  fun n hn => h n (Nat.odd_iff.2 hn)

theorem f1_off {s : Strat} {x : ℕ → ℕ} (h : Follows1 s x) : FOff 0 s x :=
  fun n hn => h n (Nat.odd_iff.2 (by omega))

/-! ## Delayed predictors -/

/-- A delayed strategy ignores the last move of the position. -/
def Delayed (s : Strat) : Prop := ∀ (h : List ℕ) (a b : ℕ), s (h ++ [a]) = s (h ++ [b])

/-- The position `h` is consistent with `s` at the times of the parity of `h.length`. -/
def Cons (h : List ℕ) (s : Strat) : Prop :=
  ∀ k (hk : k < h.length), k % 2 = h.length % 2 → h[k] = s (h.take k)

open Classical in
/-- The guess of the opponent's next move from the position `h` (the current position without
the opponent's last move): take the least `i` with `h` consistent with `S i`, and simulate `S i`
twice. -/
noncomputable def guessH (S : ℕ → Strat) (h : List ℕ) : ℕ :=
  if hex : ∃ i, Cons h (S i) then S (Nat.find hex) (h ++ [S (Nat.find hex) h, 0]) else 0

/-- The predictor: the move at time `t` codes the pair `(a t, guess)`. -/
noncomputable def R (a : ℕ → ℕ) (S : ℕ → Strat) : Strat :=
  fun p => Nat.pair (a p.length) (guessH S p.dropLast)

theorem R_delayed (a : ℕ → ℕ) (S : ℕ → Strat) : Delayed (R a S) := by
  intro h x y
  simp only [R, List.dropLast_concat, List.length_append, List.length_singleton]

theorem const_delayed : Delayed (fun _ => 0) := fun _ _ _ => rfl

theorem cons_pos_iff (z : ℕ → ℕ) (m : ℕ) (s : Strat) :
    Cons (pos z m) s ↔ ∀ k < m, k % 2 = m % 2 → z k = s (pos z k) := by
  unfold Cons
  constructor
  · intro h k hk hkm
    have hk' : k < (pos z m).length := by rw [pos_length]; exact hk
    have := h k hk' (by rw [pos_length]; exact hkm)
    rw [pos_take z hk.le] at this
    simpa [pos] using this
  · intro h k hk hkm
    have hk' : k < m := by rwa [pos_length] at hk
    rw [pos_take z hk'.le]
    rw [pos_length] at hkm
    simpa [pos] using h k hk' hkm

theorem apart {a : ℕ → ℕ} {S : ℕ → Strat} {q : ℕ} {z : ℕ → ℕ} (hR : FAt q (R a S) z)
    (t : ℕ) (ht : t % 2 = q) : (Nat.unpair (z t)).1 = a t := by
  rw [hR t ht]
  simp [R, pos_length]

/-- Eventually correct guesses: at every large time of parity `q` the guess part of the move is
the next move. -/
def Pred (q : ℕ) (z : ℕ → ℕ) : Prop :=
  ∃ N, ∀ t, N ≤ t → t % 2 = q → (Nat.unpair (z t)).2 = z (t + 1)

/-- The prediction lemma: a predictor built from a list of delayed strategies guesses the next
move of any opponent that follows one of them, from some time on. -/
theorem predict (S : ℕ → Strat) (hS : ∀ i, Delayed (S i)) (a : ℕ → ℕ) (q : ℕ) (z : ℕ → ℕ)
    (hR : FAt q (R a S) z) (j : ℕ) (hj : FOff q (S j) z) : Pred q z := by
  classical
  have hex : ∃ i, FOff q (S i) z := ⟨j, hj⟩
  have hi0s : FOff q (S (Nat.find hex)) z := Nat.find_spec hex
  have hbad : ∀ i < Nat.find hex, ∃ k, k % 2 ≠ q ∧ z k ≠ S i (pos z k) := by
    intro i hi
    have := Nat.find_min hex hi
    simp only [FOff, not_forall] at this
    obtain ⟨k, hk, hne⟩ := this
    exact ⟨k, hk, hne⟩
  choose! kb hkb using hbad
  refine ⟨(Finset.range (Nat.find hex)).sup kb + 2, ?_⟩
  intro t ht htq
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hm : m % 2 ≠ q := by omega
  have hc0 : Cons (pos z m) (S (Nat.find hex)) :=
    (cons_pos_iff _ _ _).2 fun k _ hkm => hi0s k (by omega)
  have hexm : ∃ i, Cons (pos z m) (S i) := ⟨_, hc0⟩
  have hfind : Nat.find hexm = Nat.find hex := by
    rw [Nat.find_eq_iff]
    refine ⟨hc0, ?_⟩
    intro n hn hc
    rw [cons_pos_iff] at hc
    obtain ⟨hk1, hk2⟩ := hkb n hn
    have hkle : kb n ≤ (Finset.range (Nat.find hex)).sup kb :=
      Finset.le_sup (f := kb) (Finset.mem_range.2 hn)
    exact hk2 (hc (kb n) (by omega) (by omega))
  have hz : z (m + 1) = R a S (pos z (m + 1)) := hR (m + 1) htq
  rw [hz]
  simp only [R, Nat.unpair_pair]
  simp only [pos_succ, List.dropLast_concat]
  unfold guessH
  rw [dif_pos hexm, hfind]
  have e1 : S (Nat.find hex) (pos z m) = z m := (hi0s m hm).symm
  have e2 : z (m + 1 + 1) = S (Nat.find hex) (pos z (m + 1 + 1)) := hi0s (m + 1 + 1) (by omega)
  rw [e1, e2, pos_succ, pos_succ]
  have := hS (Nat.find hex) (pos z m ++ [z m]) 0 (z (m + 1))
  simpa using this

/-- The counting lemma: plays that follow a fixed strategy `f` at the times of parity `q` and
whose guesses are eventually correct form a countable set. -/
theorem count (f : Strat) (q : ℕ) (hq : q < 2) : {z | FAt q f z ∧ Pred q z}.Countable := by
  have hsub : {z | FAt q f z ∧ Pred q z} ⊆ ⋃ p : ℕ × List ℕ, {z | FAt q f z ∧
      (∀ t, p.1 ≤ t → t % 2 = q → (Nat.unpair (z t)).2 = z (t + 1)) ∧ pos z (p.1 + 1) = p.2} := by
    rintro z ⟨hf, N, hN⟩
    exact Set.mem_iUnion.2 ⟨(N, pos z (N + 1)), hf, hN, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => Set.Subsingleton.countable ?_)
  rintro z ⟨hf, hN, hp⟩ z' ⟨hf', hN', hp'⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < p.1 + 1
    · exact (pos_eq_iff.1 (hp.trans hp'.symm)) n hn
    · by_cases hnq : n % 2 = q
      · have hpe : pos z n = pos z' n := pos_eq_iff.2 ih
        rw [hf n hnq, hf' n hnq, hpe]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk : k % 2 = q := by omega
        rw [← hN k (by omega) hk, ← hN' k (by omega) hk, ih k (by omega)]


/-! ## The index set: a well-order of type `ω₁` -/

/-- A well-ordered type of cardinality `ℵ₁` all of whose initial segments are countable. -/
abbrev W : Type := (Cardinal.aleph 1).ord.ToType

theorem mk_W : Cardinal.mk W = Cardinal.aleph 1 := by simp

theorem not_countable_W : ¬ Countable W := by
  intro h
  have := Cardinal.mk_le_aleph0 (α := W)
  rw [mk_W] at this
  exact absurd this (not_le.2 Cardinal.aleph0_lt_aleph_one)

theorem Iio_countable (w : W) : (Set.Iio w).Countable := by
  have h : Cardinal.mk (Set.Iio w) < Cardinal.aleph 1 := by simpa using Cardinal.mk_Iio_lt w
  exact Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1 h)

/-- An enumeration of the predecessors of `w` (with repetitions). -/
noncomputable def en (w : W) : ℕ → W :=
  haveI : Nonempty W := ⟨w⟩
  (Set.countable_iff_exists_subset_range.1 (Iio_countable w)).choose

theorem en_spec (w : W) : Set.Iio w ⊆ Set.range (en w) := by
  have : Nonempty W := ⟨w⟩
  exact (Set.countable_iff_exists_subset_range.1 (Iio_countable w)).choose_spec

theorem mk_W_le : Cardinal.mk W ≤ Cardinal.mk (ℕ → ℕ) := by
  rw [mk_W, ← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  exact Cardinal.aleph_one_le_continuum

/-- An injection of `W` into `ω^ω` (as `ℵ₁ ≤ 2^ℵ₀`). -/
noncomputable def code : W ↪ (ℕ → ℕ) := Classical.choice ((Cardinal.le_def _ _).1 mk_W_le)

/-- The label played by the strategies with index `w`: `code w` read at half speed. -/
noncomputable def av (w : W) (t : ℕ) : ℕ := code w (t / 2)

/-! ## The recursion of length `ω₁` -/

/-- One step of the recursion: the player-0 strategy with index `w` predicts all player-1
strategies with smaller index; the player-1 strategy with index `w` predicts all player-0
strategies with index at most `w`. -/
noncomputable def step (w : W) (rec : ∀ v : W, v < w → Strat × Strat) : Strat × Strat :=
  (R (av w) (fun i => if h : en w i < w then (rec (en w i) h).2 else fun _ => 0),
   R (av w) (fun i => if i = 0 then
      R (av w) (fun i => if h : en w i < w then (rec (en w i) h).2 else fun _ => 0)
    else if h : en w (i - 1) < w then (rec (en w (i - 1)) h).1 else fun _ => 0))

/-- The pairs `(T⁰_w, T¹_w)`. -/
noncomputable def TT : W → Strat × Strat := (wellFounded_lt (α := W)).fix step

theorem TT_eq (w : W) : TT w = step w (fun v _ => TT v) :=
  WellFounded.fix_eq _ _ _

/-- The list predicted by `T⁰_w`. -/
noncomputable def S1 (w : W) : ℕ → Strat :=
  fun i => if _h : en w i < w then (TT (en w i)).2 else fun _ => 0

/-- The list predicted by `T¹_w`. -/
noncomputable def S0 (w : W) : ℕ → Strat :=
  fun i => if i = 0 then R (av w) (S1 w)
    else if _h : en w (i - 1) < w then (TT (en w (i - 1))).1 else fun _ => 0

theorem TT1 (w : W) : (TT w).1 = R (av w) (S1 w) := by
  rw [TT_eq]
  rfl

theorem TT2 (w : W) : (TT w).2 = R (av w) (S0 w) := by
  rw [TT_eq]
  rfl

theorem S1_delayed (w : W) (i : ℕ) : Delayed (S1 w i) := by
  unfold S1
  split_ifs
  · rw [TT2]
    exact R_delayed _ _
  · exact const_delayed

theorem S0_delayed (w : W) (i : ℕ) : Delayed (S0 w i) := by
  unfold S0
  split_ifs
  · exact R_delayed _ _
  · rw [TT1]
    exact R_delayed _ _
  · exact const_delayed

theorem S1_mem {v w : W} (h : v < w) : ∃ i, S1 w i = (TT v).2 := by
  obtain ⟨i, hi⟩ := en_spec w h
  exact ⟨i, by simp [S1, hi, h]⟩

theorem S0_mem {v w : W} (h : v ≤ w) : ∃ i, S0 w i = (TT v).1 := by
  rcases h.lt_or_eq with h | rfl
  · obtain ⟨i, hi⟩ := en_spec w h
    exact ⟨i + 1, by simp [S0, hi, h]⟩
  · exact ⟨0, by simp [S0, TT1]⟩

/-! ## The game -/

/-- Player 0 wins `z` iff `z` follows some `T⁰_w` at even times and every `T¹_v` that `z`
follows at odd times has `v < w`. -/
def Gm : Set (ℕ → ℕ) :=
  {z | ∃ w : W, Follows0 (TT w).1 z ∧ ∀ v : W, Follows1 (TT v).2 z → v < w}

/-- No single player-0 strategy beats every `T¹_v`. -/
theorem no_beat0 (f : Strat) : ¬ ∀ v : W, Beats0 Gm f (TT v).2 := by
  intro hf
  have hmem : ∀ v : W, play f (TT v).2 ∈ {x | FAt 0 f x ∧ Pred 0 x} := by
    intro v
    have hz0 := play_follows0 f (TT v).2
    have hz1 := play_follows1 f (TT v).2
    obtain ⟨w, hw0, hw⟩ := hf v _ hz0 hz1
    have hvw : v < w := hw v hz1
    refine ⟨f0_at hz0, ?_⟩
    obtain ⟨i, hi⟩ := S1_mem hvw
    have hR : FAt 0 (R (av w) (S1 w)) (play f (TT v).2) := by
      rw [← TT1]
      exact f0_at hw0
    exact predict (S1 w) (S1_delayed w) (av w) 0 _ hR i (by rw [hi]; exact f1_off hz1)
  have hinj : Function.Injective
      (fun v => (⟨play f (TT v).2, hmem v⟩ : {x | FAt 0 f x ∧ Pred 0 x})) := by
    intro v v' h
    have h' : play f (TT v).2 = play f (TT v').2 := congrArg Subtype.val h
    apply code.injective
    funext k
    have a1 := apart (q := 1) (by rw [← TT2]; exact f1_at (play_follows1 f (TT v).2))
      (2 * k + 1) (by omega)
    have a2 := apart (q := 1) (by rw [← TT2]; exact f1_at (play_follows1 f (TT v').2))
      (2 * k + 1) (by omega)
    rw [h', a2] at a1
    have hk : (2 * k + 1) / 2 = k := by omega
    simpa [av, hk] using a1.symm
  have : Countable {x | FAt 0 f x ∧ Pred 0 x} := (count f 0 (by norm_num)).to_subtype
  exact not_countable_W hinj.countable

/-- No single player-1 strategy beats every `T⁰_w`. -/
theorem no_beat1 (g : Strat) : ¬ ∀ w : W, Beats1 Gm g (TT w).1 := by
  intro hg
  have hmem : ∀ w : W, play (TT w).1 g ∈ {x | FAt 1 g x ∧ Pred 1 x} := by
    intro w
    have hz0 := play_follows0 (TT w).1 g
    have hz1 := play_follows1 (TT w).1 g
    have hn := hg w _ hz0 hz1
    have hv : ∃ v : W, Follows1 (TT v).2 (play (TT w).1 g) ∧ w ≤ v := by
      by_contra hcon
      push Not at hcon
      exact hn ⟨w, hz0, fun v hv => hcon v hv⟩
    obtain ⟨v, hv1, hwv⟩ := hv
    refine ⟨f1_at hz1, ?_⟩
    obtain ⟨i, hi⟩ := S0_mem hwv
    have hR : FAt 1 (R (av v) (S0 v)) (play (TT w).1 g) := by
      rw [← TT2]
      exact f1_at hv1
    exact predict (S0 v) (S0_delayed v) (av v) 1 _ hR i (by rw [hi]; exact f0_off hz0)
  have hinj : Function.Injective
      (fun w => (⟨play (TT w).1 g, hmem w⟩ : {x | FAt 1 g x ∧ Pred 1 x})) := by
    intro w w' h
    have h' : play (TT w).1 g = play (TT w').1 g := congrArg Subtype.val h
    apply code.injective
    funext k
    have a1 := apart (q := 0) (by rw [← TT1]; exact f0_at (play_follows0 (TT w).1 g))
      (2 * k) (by omega)
    have a2 := apart (q := 0) (by rw [← TT1]; exact f0_at (play_follows0 (TT w').1 g))
      (2 * k) (by omega)
    rw [h', a2] at a1
    have hk : (2 * k) / 2 = k := by omega
    simpa [av, hk] using a1.symm
  have : Countable {x | FAt 1 g x ∧ Pred 1 x} := (count g 1 (by norm_num)).to_subtype
  exact not_countable_W hinj.countable

theorem not_det : ¬ Determined Gm := by
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · exact no_beat0 σ (fun v x h0 _ => hσ x h0)
  · exact no_beat1 τ (fun w x _ h1 => hτ x h1)

theorem sigma0_le : sigma0 Gm ≤ Cardinal.aleph 1 := by
  unfold sigma0
  have hmem : Cardinal.mk (Set.range (fun w => (TT w).1)) ∈ {κ | ∃ S : Set (List ℕ → ℕ),
      Cardinal.mk S = κ ∧ ¬ ∃ τ : List ℕ → ℕ, ∀ σ ∈ S, Beats1 Gm τ σ} := by
    refine ⟨_, rfl, ?_⟩
    rintro ⟨τ, hτ⟩
    exact no_beat1 τ (fun w => hτ _ ⟨w, rfl⟩)
  exact (csInf_le' hmem).trans (Cardinal.mk_range_le.trans mk_W.le)

theorem sigma1_le : sigma1 Gm ≤ Cardinal.aleph 1 := by
  unfold sigma1
  have hmem : Cardinal.mk (Set.range (fun w => (TT w).2)) ∈ {κ | ∃ S : Set (List ℕ → ℕ),
      Cardinal.mk S = κ ∧ ¬ ∃ σ : List ℕ → ℕ, ∀ τ ∈ S, Beats0 Gm σ τ} := by
    refine ⟨_, rfl, ?_⟩
    rintro ⟨σ, hσ⟩
    exact no_beat0 σ (fun w => hσ _ ⟨w, rfl⟩)
  exact (csInf_le' hmem).trans (Cardinal.mk_range_le.trans mk_W.le)

theorem upper : victoryNumber ≤ Cardinal.aleph 1 := by
  unfold victoryNumber
  refine (csInf_le' (Set.mem_range_self Gm)).trans ?_
  unfold sigmaG
  rw [if_neg not_det]
  exact max_le sigma0_le sigma1_le


/-! ## The lower bound: the post's countable lemma

The following section is the formalisation of the post's lemma from `proofs/mo-434546.lean`,
written by @bry789123-star (PR #203096) and reused here with two renamings (same argument: keep a
guess at which listed strategy the opponent uses, switch when it is refuted, and never move into a
position from which the opponent has a winning strategy). -/

section

variable (T : Set ℕ) (B : Set (ℕ → ℕ))

/-- The opponent (moving at times in `T`) has a winning strategy (winning means landing in
`B`) from position `p`. -/
def Win (p : List ℕ) : Prop :=
  ∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ, pos x p.length = p →
    (∀ t, p.length ≤ t → t ∈ T → x t = σ (pos x t)) → x ∈ B

theorem good_succ {p : List ℕ} (hp : ¬ Win T B p) (hT : p.length ∈ T) (a : ℕ) :
    ¬ Win T B (p ++ [a]) := by
  classical
  rintro ⟨σ', hσ'⟩
  apply hp
  refine ⟨fun q => if q = p then a else σ' q, fun x hx hf => ?_⟩
  have hxa : x p.length = a := by
    have := hf p.length le_rfl hT
    rw [hx] at this
    simpa using this
  apply hσ' x
  · simp only [List.length_append, List.length_singleton]
    rw [pos_succ, hx, hxa]
  · intro t ht hTt
    simp only [List.length_append, List.length_singleton] at ht
    have hne : pos x t ≠ p := by
      intro h
      have := congrArg List.length h
      rw [pos_length] at this
      omega
    have h1 := hf t (by omega) hTt
    simpa [hne] using h1

noncomputable def WinStrat (r : List ℕ) : List ℕ → ℕ := by
  classical
  exact if h : Win T B r then h.choose else fun _ => 0

theorem WinStrat_spec (r : List ℕ) (hr : Win T B r) : ∀ x : ℕ → ℕ, pos x r.length = r →
    (∀ t, r.length ≤ t → t ∈ T → x t = WinStrat T B r (pos x t)) → x ∈ B := by
  unfold WinStrat
  rw [dif_pos hr]
  exact hr.choose_spec

noncomputable def σs (ρ : List ℕ) (σ : List ℕ → ℕ) (q : List ℕ) : ℕ := by
  classical
  exact if h : ∃ j, ρ.length ≤ j ∧ j ≤ q.length ∧ Win T B (q.take j) then
    WinStrat T B (q.take (Nat.find h)) q else σ q

theorem key {ρ : List ℕ} (hρ : ¬ Win T B ρ) (σ : List ℕ → ℕ) :
    ∃ X : ℕ → ℕ, pos X ρ.length = ρ ∧ (∀ t, ρ.length ≤ t → t ∈ T → X t = σ (pos X t)) ∧
      (∀ n, ρ.length ≤ n → ¬ Win T B (pos X n)) ∧ X ∉ B := by
  classical
  by_contra hcon
  push Not at hcon
  apply hρ
  refine ⟨σs T B ρ σ, fun x hx hf => ?_⟩
  by_cases hbad : ∃ n, ρ.length ≤ n ∧ Win T B (pos x n)
  · have hn0 : ρ.length ≤ Nat.find hbad ∧ Win T B (pos x (Nat.find hbad)) := Nat.find_spec hbad
    apply WinStrat_spec T B (pos x (Nat.find hbad)) hn0.2 x (by rw [pos_length])
    intro t ht hTt
    rw [pos_length] at ht
    have h1 := hf t (le_trans hn0.1 ht) hTt
    have hex : ∃ j, ρ.length ≤ j ∧ j ≤ (pos x t).length ∧ Win T B ((pos x t).take j) :=
      ⟨Nat.find hbad, hn0.1, by rw [pos_length]; exact ht, by rw [pos_take x ht]; exact hn0.2⟩
    have hfind : Nat.find hex = Nat.find hbad := by
      apply le_antisymm
      · exact Nat.find_min' hex
          ⟨hn0.1, by rw [pos_length]; exact ht, by rw [pos_take x ht]; exact hn0.2⟩
      · obtain ⟨h1', h2', h3'⟩ := Nat.find_spec hex
        have h2'' : Nat.find hex ≤ t := h2'.trans_eq (pos_length x t)
        rw [pos_take x h2''] at h3'
        exact Nat.find_min' hbad ⟨h1', h3'⟩
    unfold σs at h1
    rw [dif_pos hex, hfind, pos_take x ht] at h1
    exact h1
  · push Not at hbad
    apply hcon x hx _ hbad
    intro t ht hTt
    have h1 := hf t ht hTt
    have hnex : ¬ ∃ j, ρ.length ≤ j ∧ j ≤ (pos x t).length ∧ Win T B ((pos x t).take j) := by
      rintro ⟨j, h1', h2', h3'⟩
      rw [pos_length] at h2'
      rw [pos_take x h2'] at h3'
      exact hbad j h1' h3'
    unfold σs at h1
    rw [dif_neg hnex] at h1
    exact h1

variable (S : ℕ → (List ℕ → ℕ))

noncomputable def Xf (i : ℕ) (ρ : List ℕ) : ℕ → ℕ := by
  classical
  exact if h : ¬ Win T B ρ then (key T B h (S i)).choose else fun _ => 0

theorem Xf_spec (i : ℕ) {ρ : List ℕ} (h : ¬ Win T B ρ) :
    pos (Xf T B S i ρ) ρ.length = ρ ∧
      (∀ t, ρ.length ≤ t → t ∈ T → Xf T B S i ρ t = S i (pos (Xf T B S i ρ) t)) ∧
      (∀ n, ρ.length ≤ n → ¬ Win T B (pos (Xf T B S i ρ) n)) ∧ Xf T B S i ρ ∉ B := by
  unfold Xf
  rw [dif_pos h]
  exact (key T B h (S i)).choose_spec

def ConsL (x : ℕ → ℕ) (i n : ℕ) : Prop := ∀ t < n, t ∈ T → x t = S i (pos x t)

noncomputable def g (x : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, ConsL T S x i n then Nat.find h else 0

theorem g_eq_of_iff {x y : ℕ → ℕ} {n n' : ℕ} (hc : ∀ i, ConsL T S x i n ↔ ConsL T S y i n') :
    g T S x n = g T S y n' := by
  classical
  unfold g
  by_cases h : ∃ i, ConsL T S x i n
  · have h' : ∃ i, ConsL T S y i n' := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, (hc i).1 hi⟩
    rw [dif_pos h, dif_pos h']
    apply le_antisymm
    · exact Nat.find_min' h ((hc _).2 (Nat.find_spec h'))
    · exact Nat.find_min' h' ((hc _).1 (Nat.find_spec h))
  · have h' : ¬ ∃ i, ConsL T S y i n' := by
      rintro ⟨i, hi⟩
      exact h ⟨i, (hc i).2 hi⟩
    rw [dif_neg h, dif_neg h']

theorem g_congr {x y : ℕ → ℕ} {n : ℕ} (hxy : ∀ t < n, x t = y t) : g T S x n = g T S y n := by
  apply g_eq_of_iff
  intro i
  have hp : ∀ t < n, pos x t = pos y t := fun t ht =>
    pos_eq_iff.2 fun s hs => hxy s (by omega)
  constructor
  · intro h t ht hT
    rw [← hxy t ht, ← hp t ht]
    exact h t ht hT
  · intro h t ht hT
    rw [hxy t ht, hp t ht]
    exact h t ht hT

noncomputable def st (x : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (g T S x 0, 0)
  | n + 1 => if g T S x (n + 1) = (st x n).1 then st x n else (g T S x (n + 1), n + 1)

theorem st_congr {x y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ t < n, x t = y t) → st T S x n = st T S y n
  | 0, _ => by
    simp only [st]
    rw [g_congr T S (x := x) (y := y) (n := 0) (fun t ht => absurd ht (Nat.not_lt_zero t))]
  | n + 1, h => by
    have ih := st_congr (n := n) (fun t ht => h t (by omega))
    have hg := g_congr T S h
    simp only [st, ih, hg]

theorem st_fst (x : ℕ → ℕ) : ∀ n, (st T S x n).1 = g T S x n
  | 0 => rfl
  | n + 1 => by
    simp only [st]
    split_ifs with h
    · exact h.symm
    · rfl

theorem st_le (x : ℕ → ℕ) : ∀ n, (st T S x n).2 ≤ n
  | 0 => le_rfl
  | n + 1 => by
    simp only [st]
    split_ifs
    · exact le_trans (st_le x n) (Nat.le_succ n)
    · exact le_rfl

def ext (q : List ℕ) : ℕ → ℕ := fun t => q.getD t 0

theorem ext_pos (x : ℕ → ℕ) (n : ℕ) : ∀ t < n, ext (pos x n) t = x t := by
  intro t ht
  unfold ext
  rw [List.getD_eq_getElem _ _ (by rw [pos_length]; exact ht)]
  simp [pos]

noncomputable def τs (q : List ℕ) : ℕ :=
  Xf T B S (st T S (ext q) q.length).1 (pos (ext q) (st T S (ext q) q.length).2) q.length

theorem τs_pos (x : ℕ → ℕ) (n : ℕ) :
    τs T B S (pos x n) = Xf T B S (st T S x n).1 (pos x (st T S x n).2) n := by
  unfold τs
  rw [pos_length]
  have h1 : st T S (ext (pos x n)) n = st T S x n := st_congr T S (ext_pos x n)
  rw [h1]
  have h2 : pos (ext (pos x n)) (st T S x n).2 = pos x (st T S x n).2 :=
    pos_eq_iff.2 fun t ht => ext_pos x n t (lt_of_lt_of_le ht (st_le T S x n))
  rw [h2]

theorem stabilize (f : ℕ → ℕ) (m : ℕ) (hmono : ∀ n, f n ≤ f (n + 1)) (hb : ∀ n, f n ≤ m) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  have hm : Monotone f := monotone_nat_of_le_succ hmono
  by_contra hcon
  push Not at hcon
  have : ∀ k, ∃ n, k ≤ f n := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn', hne⟩ := hcon n
      have := hm hn'
      exact ⟨n', by omega⟩
  obtain ⟨n, hn⟩ := this (m + 1)
  have := hb n
  omega

theorem general (h0 : ¬ Win T B []) : ∀ m (x : ℕ → ℕ), (∀ t, t ∈ T → x t = S m (pos x t)) →
    (∀ t, t ∉ T → x t = τs T B S (pos x t)) → x ∉ B := by
  classical
  intro m x hO hme
  have hcons : ∀ n, ConsL T S x m n := fun n t _ hT => hO t hT
  have hex : ∀ n, ∃ i, ConsL T S x i n := fun n => ⟨m, hcons n⟩
  have hg_def : ∀ n, g T S x n = Nat.find (hex n) := by
    intro n
    unfold g
    rw [dif_pos (hex n)]
  have hg_spec : ∀ n, ConsL T S x (g T S x n) n := by
    intro n
    rw [hg_def]
    exact Nat.find_spec (hex n)
  have hg_le : ∀ n, g T S x n ≤ m := by
    intro n
    rw [hg_def]
    exact Nat.find_min' _ (hcons n)
  have hg_mono : ∀ n, g T S x n ≤ g T S x (n + 1) := by
    intro n
    rw [hg_def n]
    exact Nat.find_min' _ (fun t ht hT => hg_spec (n + 1) t (by omega) hT)
  -- invariant
  have inv : ∀ n, ¬ Win T B (pos x (st T S x n).2) ∧
      ∀ t < n, x t = Xf T B S (st T S x n).1 (pos x (st T S x n).2) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      simp only [st]
      have : pos x 0 = [] := by simp [pos]
      rw [this]
      exact h0
    | succ n ih =>
      obtain ⟨hgood, hagree⟩ := ih
      have hj := st_le T S x n
      obtain ⟨hXext, hXfol, hXgood, -⟩ := Xf_spec T B S (st T S x n).1 hgood
      rw [pos_length] at hXext hXfol hXgood
      have hposeq : pos x n =
          pos (Xf T B S (st T S x n).1 (pos x (st T S x n).2)) n :=
        pos_eq_iff.2 hagree
      by_cases hc : g T S x (n + 1) = (st T S x n).1
      · have hst : st T S x (n + 1) = st T S x n := by
          simp only [st, hc, if_true]
        rw [hst]
        refine ⟨hgood, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
        · exact hagree t ht
        · subst ht
          by_cases hT : t ∈ T
          · have h1 := hg_spec (t + 1) t (Nat.lt_succ_self t) hT
            rw [hc] at h1
            rw [h1, hXfol t hj hT, ← hposeq]
          · rw [hme t hT, τs_pos]
      · have hst : st T S x (n + 1) = (g T S x (n + 1), n + 1) := by
          simp only [st, hc, if_false]
        have hT : n ∈ T := by
          by_contra hT
          apply hc
          rw [st_fst]
          apply g_eq_of_iff
          intro i
          constructor
          · intro h t ht hTt
            exact h t (by omega) hTt
          · intro h t ht hTt
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
            · exact h t ht hTt
            · subst ht
              exact absurd hTt hT
        have hgood' : ¬ Win T B (pos x (n + 1)) := by
          rw [pos_succ]
          apply good_succ T B _ (by rw [pos_length]; exact hT)
          rw [hposeq]
          exact hXgood n hj
        rw [hst]
        refine ⟨hgood', fun t ht => ?_⟩
        obtain ⟨hYext, -, -, -⟩ := Xf_spec T B S (g T S x (n + 1)) hgood'
        rw [pos_length] at hYext
        exact (pos_eq_iff.1 hYext.symm) t ht
  obtain ⟨N, hN⟩ := stabilize (g T S x) m hg_mono hg_le
  have hstN : ∀ n, N ≤ n → st T S x n = st T S x N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hc : g T S x (n + 1) = (st T S x n).1 := by
        rw [st_fst, hN n hn, hN (n + 1) (by omega)]
      simp only [st, hc, if_true]
      exact ih
  have hx : x = Xf T B S (st T S x N).1 (pos x (st T S x N).2) := by
    funext t
    have h1 := (inv (max N (t + 1))).2 t (by omega)
    rw [hstN _ (le_max_left _ _)] at h1
    exact h1
  rw [hx]
  exact (Xf_spec T B S (st T S x N).1 (inv N).1).2.2.2

end

/-- The post's lemma: if player 0 has no winning strategy, every countable set of player-0
strategies is beaten by a single player-1 strategy. (The proof is the first half of
@bry789123-star's `OMA.solution` in `proofs/mo-434546.lean`, PR #203096.) -/
theorem countable_beaten1 {G : Set (ℕ → ℕ)} (h1 : ¬ ∃ σ : Strat, ∀ x, Follows0 σ x → x ∈ G)
    (S : Set Strat) (hS : S.Countable) : ∃ τ : Strat, ∀ σ ∈ S, Beats1 G τ σ := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨fun _ => 0, fun σ hσ => by rw [hE] at hσ; exact absurd hσ (Set.notMem_empty σ)⟩
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  have h0 : ¬ Win {n | Even n} G [] := by
    rintro ⟨σ, hσ⟩
    exact h1 ⟨σ, fun x hx => hσ x (by simp [pos]) fun t _ ht => hx t ht⟩
  refine ⟨τs {n | Even n} G f, ?_⟩
  rintro σ ⟨m, rfl⟩ x hI hII
  exact general {n | Even n} G f h0 m x (fun t ht => hI t ht)
    (fun t ht => hII t (Nat.not_even_iff_odd.1 ht))

/-- Every game contributes at least `ℵ₁`. -/
theorem sigmaG_ge (G : Set (ℕ → ℕ)) : Cardinal.aleph 1 ≤ sigmaG G := by
  unfold sigmaG
  split_ifs with hd
  · exact Cardinal.aleph_one_le_continuum.trans (Order.le_succ _)
  · have h1 : ¬ ∃ σ : Strat, ∀ x, Follows0 σ x → x ∈ G := fun h => hd (Or.inl h)
    have h2 : ¬ ∃ τ : Strat, ∀ x, Follows1 τ x → x ∉ G := fun h => hd (Or.inr h)
    refine le_max_of_le_left ?_
    unfold sigma0
    apply le_csInf
    · refine ⟨_, Set.univ, rfl, ?_⟩
      rintro ⟨τ, hτ⟩
      exact h2 ⟨τ, fun x hx => hτ (fun p => x p.length) (Set.mem_univ _) x
        (fun n _ => by simp only [pos_length]) hx⟩
    · rintro κ ⟨S, rfl, hS⟩
      by_contra hlt
      push Not at hlt
      have hc : S.Countable :=
        Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1 hlt)
      exact hS (countable_beaten1 h1 S hc)

end OMA_mo_434546_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_434546_c2.main := by
  apply le_antisymm OMA_mo_434546_c2_aux.upper
  unfold OMA.S_mo_434546_c2.victoryNumber
  exact le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨G, rfl⟩; exact OMA_mo_434546_c2_aux.sigmaG_ge G)
