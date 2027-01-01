import OMAStatements.S_bb7_antihydra_like

-- Reduction bb7-antihydra-like.R1 of The first undecided 7-state machine found to behave like Antihydra
-- Credit: @winsid96
-- Machine and conventions from the bbchallenge community, via the upstream statement.

/-!
# Parity words for the seven-state machine

At state E, let x count the ones to the left and y count the ones
from the head to the right. The first visit has (x,y) = (3,3).
For positive y the return map is
* (2m, y) ↦ (3m, y+2),
* (2m+1, y) ↦ (3m+5, y-1).

After shifting to u = x+7, each odd u earns two units of reserve
and each even u costs one. A first depletion must occur after 3d
terms with exactly d-1 odd terms. The first 30,000 terms are safe
by a finite calculation, giving an unconditional bound on run time.

Unrolling the return map gives a divisibility test on the parity
word alone. Use the positions of the ones when they are scattered
and the signed endpoints of runs when they cluster. The two exclusion
statements are open. Their conjunction is equivalent to nonhalting.
-/

namespace OMA.R_bb7_antihydra_like_R1

open OMA.S_bb7_antihydra_like
open Finset

/-- The direct digit sum, when transitions outnumber the ones. Here
    b 0 and b n are zero, so each run of ones has two transitions. -/
def H1 : Prop :=
  ∀ d : ℕ, 10000 < d →
    let n := 3 * d
    ∀ b : ℕ → ℤ, b 0 = 0 → b n = 0 →
      (∀ i ≤ n, b i = 0 ∨ b i = 1) →
      (∑ i ∈ range n, b (i+1)) = (d : ℤ) - 1 →
      (d : ℤ) - 1 < (∑ i ∈ range n, |b (i+1) - b i|) →
      ¬ (2 : ℤ)^n ∣ 10 * 3^n - 7 * ∑ i ∈ range n, b (i+1) * 2^i * 3^(n-1-i)

/-- The signed endpoint sum, when at most d-1 changes suffice.
    The partial sums ensure that the endpoints alternate. -/
def H2 : Prop :=
  ∀ d : ℕ, 10000 < d →
    let n := 3 * d
    ∀ a : ℕ → ℤ,
      (∀ j ≤ n, (∑ i ∈ range j, a i) = 0 ∨ (∑ i ∈ range j, a i) = 1) →
      (∑ i ∈ range n, a i) = 0 →
      (∑ i ∈ range n, -(i : ℤ) * a i) = (d : ℤ) - 1 →
      (∑ i ∈ range n, |a i|) ≤ (d : ℤ) - 1 →
      ¬ (2 : ℤ)^n ∣ 10 * 3^n - 7 * ∑ i ∈ range n, a i * 2^i * 3^(n-i)

/- A tape is a half-open interval of ones with up to two holes.
   A hole at the right endpoint has no effect. -/
section Tape

variable {R : ℕ → State → ℤ → ℤ → ℤ → ℤ → ℤ → Prop}

lemma cell
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {q q' : State} {h l r a b h' l' r' a' b' : ℤ}
    (startAt : R n q h l r a b) (v w : Bool) (d : Dir)
    (act : table q v = some (w, d, q'))
    (readAt : v = true ↔ l ≤ h ∧ h < r ∧ h ≠ a ∧ h ≠ b)
    (motion : d.move h = h')
    (writeAt : ∀ i, (l' ≤ i ∧ i < r' ∧ i ≠ a' ∧ i ≠ b') ↔
      (i = h ∧ w = true) ∨ (i ≠ h ∧ l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)) :
    R (n + 1) q' h' l' r' a' b' := by
  rw [spec, run, (spec ..).mp startAt, Option.bind_some, step]
  have hv : decide (l ≤ h ∧ h < r ∧ h ≠ a ∧ h ≠ b) = v := by
    cases v <;> simp at readAt ⊢ <;> exact readAt
  simp only [hv, act, Option.map_some, motion]
  congr 2
  funext i
  by_cases e : i = h
  · subst i
    cases w <;> simp_all
  · simp [writeAt, e]

lemma initial
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩) :
    R 3 .C (-3) (-2) 2 1 2 := by
  have p : R 0 .A 0 0 0 0 0 := by
    rw [spec, run, start]
    congr 2
    funext i
    simp
    omega
  have g : R 1 .G (-1) 0 1 1 1 := by
    apply cell spec p false true .L rfl <;> simp [Dir.move]
    omega
  have f : R 2 .F (-2) (-1) 1 1 1 := by
    apply cell spec g false true .L rfl <;> simp [Dir.move]
    omega
  apply cell spec f false true .L rfl <;> simp [Dir.move]
  omega

/- The three scan states move unchanged through an interval of ones. -/
lemma scanLeft
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {q : State} {h l r a b : ℤ}
    (loop : table q true = some (true, .L, q))
    (p : R n q h l r a b) (m : ℕ) (lo : l ≤ h - m + 1)
    (hi : h < r) (ha : h < a) (hb : h < b) :
    R (n + m) q (h - m) l r a b := by
  induction m with
  | zero => simpa using p
  | succ k ih =>
    have prev := ih (by omega)
    apply cell spec prev true true .L loop <;> simp [Dir.move] <;> omega

lemma scanRight
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {h l r a b : ℤ}
    (p : R n .C h l r a b) (m : ℕ) (lo : l ≤ h)
    (hi : h + m ≤ r) (ha : h + m ≤ a) (hb : h + m ≤ b) :
    R (n + m) .C (h + m) l r a b := by
  induction m with
  | zero => simpa using p
  | succ k ih =>
    have prev := ih (by omega) (by omega) (by omega)
    apply cell spec prev true true .R rfl <;> simp [Dir.move] <;> omega

/- With k ones on the left of A, D fills one new cell to the left,
   and C restores the hole made by A, advancing B by one. -/
lemma rewind
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {h r a : ℤ} (k : ℕ) (before : h < a) (bound : a ≤ r)
    (p : R n .A h (h - k) r a r) :
    R (n + (2 * k + 3)) .B (h + 1) (h - k - 1) r a r := by
  have d : R (n + 1) .D (h - 1) (h - k) r a h := by
    apply cell spec p true false .L rfl <;> simp [Dir.move] <;> omega
  have left := scanLeft spec rfl d k (by omega) (by omega) (by omega) (by omega)
  have c : R (n + 1 + k + 1) .C (h - k) (h - k - 1) r a h := by
    apply cell spec left false true .R rfl <;> simp [Dir.move] <;> omega
  have right := scanRight spec c k (by omega) (by omega) (by omega) (by omega)
  rw [show n + (2 * k + 3) = n + 1 + k + 1 + k + 1 by omega]
  apply cell spec right false true .R rfl <;> simp [Dir.move]
  omega

/- Each full pair advances the head twice and extends the left end once.
   At the start of round j, the left block has size 2 + 3j. -/
lemma pairs
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {h r a : ℤ} (m : ℕ) (room : h + 2 * m ≤ a) (bound : a < r)
    (p : R n .A h (h - 2) r a r) :
    R (n + m * (3 * m + 5)) .A (h + 2 * m)
      (h + 2 * m - ((2 + 3 * m : ℕ) : ℤ)) r a r := by
  induction m with
  | zero => simpa using p
  | succ j ih =>
    have b := rewind spec (2 + 3 * j) (by omega) (by omega) (ih (by omega))
    rw [show n + (j + 1) * (3 * (j + 1) + 5) =
        n + j * (3 * j + 5) + (2 * (2 + 3 * j) + 3) + 1 by ring]
    apply cell spec b true true .R rfl <;> simp [Dir.move] <;> omega

lemma pairStart
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {r a : ℤ} (h : ℤ) (room : h ≤ a) (bound : a < r)
    (p : R n .C (h - 2) (h - 1) r a r) :
    R (n + 2) .A h (h - 2) r a r := by
  have b : R (n + 1) .B (h - 1) (h - 2) r a r := by
    apply cell spec p false true .R rfl <;> simp [Dir.move] <;> omega
  apply cell spec b true true .R rfl <;> simp [Dir.move] <;> omega

/- At an even distance, A falls on the gap. G turns left. -/
lemma closeEven
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {r a : ℤ} (m : ℕ) (bound : a < r)
    (p : R n .C (a - 2 * m - 2) (a - 2 * m - 1) r a r) :
    R (n + 2 + m * (3 * m + 5) + 2) .E (a - 2) (a - 2 - 3 * m) r r r := by
  have init := pairStart spec (a - 2 * m) (by omega) bound p
  have atGap := pairs spec m (by omega) bound init
  have g : R (n + 2 + m * (3 * m + 5) + 1) .G (a - 1) (a - 2 - 3 * m) r r r := by
    apply cell spec atGap false true .L rfl <;> simp [Dir.move]
    omega
  apply cell spec g true true .L rfl <;> simp [Dir.move] <;> omega

/- At an odd distance, one more round brings B to the gap. -/
lemma closeOdd
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {r a : ℤ} (m : ℕ) (bound : a < r)
    (p : R n .C (a - (2 * m + 1) - 2) (a - (2 * m + 1) - 1) r a r) :
    R (n + 2 + m * (3 * m + 5) + (2 * (2 + 3 * m) + 3) + 1)
      .E (a + 1) (a + 1 - (3 * m + 5)) r r r := by
  have init := pairStart spec (a - (2 * m + 1)) (by omega) bound p
  have last := pairs spec m (by omega) bound init
  have b := rewind spec (2 + 3 * m) (by omega) (by omega) last
  apply cell spec b false true .R rfl <;> simp [Dir.move] <;> omega

/- A boundary E has x ones to its left and y ones starting at the
   head. If y is positive, F clears the left edge for the next sweep. -/
lemma clearLeft
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {h r : ℤ} (x : ℕ) (pos : h < r)
    (p : R n .E h (h - x) r r r) :
    R (n + x + 2) .C (h - x - 2) (h - x - 1) r h r := by
  have f : R (n + 1) .F (h - 1) (h - x) r h r := by
    apply cell spec p true false .L rfl <;> simp [Dir.move] <;> omega
  have left := scanLeft spec rfl f x (by omega) (by omega) (by omega) (by omega)
  rw [show n + x + 2 = n + 1 + x + 1 by omega]
  apply cell spec left false true .L rfl <;> simp [Dir.move] <;> omega

lemma firstE
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩) :
    R 15 .E (-1) (-4) 2 2 2 := by
  exact closeEven spec (n := 3) (r := 2) (a := 1) 1 (by decide) (initial spec)

/- Shift the left length by 7. A shift of 7 makes the affine correction
   vanish on the branch that takes a step toward the right edge. -/
lemma advance
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n k k' : ℕ} {h h' : ℤ}
    (large : 10 ≤ k) (live : h < 2)
    (p : R n .E h (h - (k - 7 : ℤ)) 2 2 2)
    (move : 2 * k' + 7 * (k % 2) = 3 * k)
    (head : h' = h + 1 - 3 * (k % 2 : ℕ)) :
    ∃ t, n < t ∧ (k' - 7)^2 ≤ 3 * t ∧ R t .E h' (h' - (k' - 7 : ℤ)) 2 2 2 := by
  let m := (k - 7) / 2
  have rem : k = 2 * m + 7 ∨ k = 2 * m + 8 := by unfold m; omega
  rcases rem with e | e
  · rw [show h - (k - 7 : ℤ) = h - ((2 * m : ℕ) : ℤ) by omega] at p
    have c := clearLeft spec (2 * m) live p
    rw [show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by omega] at c
    have endAt := closeEven spec m live c
    rw [show h' - (k' - 7 : ℤ) = h - 2 - 3 * m by omega, show h' = h - 2 by omega]
    refine ⟨_, by omega, ?_, endAt⟩
    rw [show k' - 7 = 3 * m by omega]
    nlinarith
  · rw [show h - (k - 7 : ℤ) = h - ((2 * m + 1 : ℕ) : ℤ) by omega] at p
    have c := clearLeft spec (2 * m + 1) live p
    rw [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega] at c
    have endAt := closeOdd spec m live c
    rw [show h' - (k' - 7 : ℤ) = h + 1 - (3 * m + 5) by omega, show h' = h + 1 by omega]
    refine ⟨_, by omega, ?_, endAt⟩
    rw [show k' - 7 = 3 * m + 5 by omega]
    nlinarith

lemma edge
    (spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩)
    {n : ℕ} {h l : ℤ} (p : R n .E h l 2 2 2) (reached : 2 ≤ h) :
    run (n + 1) = none := by
  rw [run, (spec ..).mp p, Option.bind_some, step]
  have z : decide (l ≤ h ∧ h < 2 ∧ h ≠ 2 ∧ h ≠ 2) = false := by simp; omega
  simp only [z]
  rfl

end Tape

/- Count odd terms of u before index i. The left length at the i-th
   boundary is u i - 7, the head is at i - 3 * count i - 1, and the
   right edge stays at coordinate 2. -/
lemma visit (u count : ℕ → ℕ) (first : u 0 = 10)
    (stepU : ∀ i, 2 * u (i + 1) + 7 * (u i % 2) = 3 * u i)
    (empty : count 0 = 0) (add : ∀ i, count (i + 1) = count i + u i % 2)
    (i : ℕ) (alive : ∀ j, j < i → j < 3 * count j + 3) :
    ∃ n, i ≤ n ∧ (u i - 7)^2 ≤ 3 * n ∧ run n ≠ none ∧
      (run (n + 1) ≠ none → i < 3 * count i + 3) := by
  let R := fun (n : ℕ) (q : State) (h l r a b : ℤ) =>
    run n = some (Config.mk q h fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b))
  have spec : ∀ n q h l r a b, R n q h l r a b ↔
      run n = some ⟨q, h, fun i => decide (l ≤ i ∧ i < r ∧ i ≠ a ∧ i ≠ b)⟩ :=
    fun _ _ _ _ _ _ _ => Iff.rfl
  let pos (i : ℕ) : ℤ := i - 3 * (count i : ℤ) - 1
  have big (i : ℕ) : 10 ≤ u i := by
    induction i with
    | zero => omega
    | succ i ih => have := stepU i; omega
  have reach (i : ℕ) (ok : ∀ j, j < i → j < 3 * count j + 3) :
      ∃ n, i ≤ n ∧ (u i - 7)^2 ≤ 3 * n ∧ R n .E (pos i) (pos i - (u i - 7 : ℤ)) 2 2 2 := by
    induction i with
    | zero =>
      refine ⟨15, by decide, by rw [first]; decide, ?_⟩
      unfold pos
      rw [first, empty]
      exact firstE spec
    | succ i ih =>
      obtain ⟨n, far, _, seen⟩ := ih fun j hj => ok j (by omega)
      have live := ok i (by omega)
      obtain ⟨t, later, elapsed, next⟩ := advance spec (h' := pos (i+1)) (big i)
        (by unfold pos; omega) seen (stepU i) (by unfold pos; rw [add]; omega)
      exact ⟨t, by omega, elapsed, next⟩
  obtain ⟨n, far, elapsed, seen⟩ := reach i alive
  refine ⟨n, far, elapsed, ?_, ?_⟩
  · rw [(spec ..).mp seen]
    exact Option.some_ne_none _
  · intro safe
    by_contra bad
    exact safe (edge spec seen (by unfold pos; omega))

lemma before_visit {n i : ℕ} (le : i ≤ n) (seen : run n ≠ none) : run i ≠ none := by
  intro stopped
  have persists (t : ℕ) : run (i + t) = none := by
    induction t with
    | zero => exact stopped
    | succ t ih => rw [← Nat.add_assoc, run, ih]; rfl
  exact seen (by simpa [Nat.add_sub_of_le le] using persists (n - i))

lemma boundary_iff (u count : ℕ → ℕ) (first : u 0 = 10)
    (stepU : ∀ i, 2 * u (i + 1) + 7 * (u i % 2) = 3 * u i)
    (empty : count 0 = 0) (add : ∀ i, count (i + 1) = count i + u i % 2) :
    (∀ n, run n ≠ none) ↔ ∀ i, i < 3 * count i + 3 := by
  constructor
  · intro safe i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨n, _, _, _, live⟩ := visit u count first stepU empty add i ih
      exact live (safe (n + 1))
  · intro ok i
    obtain ⟨_, far, _, seen, _⟩ := visit u count first stepU empty add i fun j _ => ok j
    exact before_visit far seen

/- Keep a zero reserve absorbing, so checking the final pair certifies
   every earlier return. The computation uses only natural arithmetic. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
lemma checked_prefix (u count : ℕ → ℕ) (first : u 0 = 10)
    (stepU : ∀ i, 2 * u (i + 1) + 7 * (u i % 2) = 3 * u i)
    (empty : count 0 = 0) (add : ∀ i, count (i + 1) = count i + u i % 2) :
    (∀ i, i ≤ 30000 → i < 3 * count i + 3) ∧
      3 * 10^10000 ≤ (u 30000 - 7)^2 := by
  let z := Nat.rec (motive := fun _ => ℕ × ℕ) (10, 3)
    (fun _ p => ((3 * p.1 - 7 * (p.1 % 2)) / 2,
      if p.2 = 0 then 0 else p.2 + 3 * (p.1 % 2) - 1))
  have last : 0 < (z 30000).2 ∧ 3 * 10^10000 ≤ ((z 30000).1 - 7)^2 := by
    unfold z
    decide +kernel
  have aux (i : ℕ) (live : 0 < (z i).2) :
      (z i).1 = u i ∧ (z i).2 + i = 3 * count i + 3 ∧
        ∀ j, j ≤ i → j < 3 * count j + 3 := by
    induction i with
    | zero =>
      refine ⟨first.symm, by rw [empty]; rfl, ?_⟩
      intro j hj
      omega
    | succ i ih =>
      change 0 < (if (z i).2 = 0 then 0 else (z i).2 + 3 * ((z i).1 % 2) - 1) at live
      have prev : 0 < (z i).2 := by split at live <;> omega
      obtain ⟨a, b, good⟩ := ih prev
      have h : (z (i + 1)).2 + (i + 1) = 3 * count (i + 1) + 3 := by
        change (if (z i).2 = 0 then 0 else (z i).2 + 3 * ((z i).1 % 2) - 1) + _ = _
        rw [if_neg (by omega), a, add]
        omega
      refine ⟨?_, h, ?_⟩
      · change (3 * (z i).1 - 7 * ((z i).1 % 2)) / 2 = _
        rw [a]
        have := stepU i
        omega
      · intro j hj
        by_cases e : j = i + 1
        · subst j
          change 0 < (z (i + 1)).2 at live
          omega
        · exact good j (by omega)
  obtain ⟨e, _, ok⟩ := aux 30000 last.1
  exact ⟨ok, e ▸ last.2⟩

lemma arithmetic_orbit :
    ∃ u count : ℕ → ℕ, u 0 = 10 ∧
      (∀ i, 2 * u (i + 1) + 7 * (u i % 2) = 3 * u i) ∧
      count 0 = 0 ∧ (∀ i, count (i + 1) = count i + u i % 2) := by
  let u := Nat.rec (motive := fun _ => ℕ) 10 (fun _ x => (3 * x - 7 * (x % 2)) / 2)
  let c := Nat.rec (motive := fun _ => ℕ) 0 (fun i y => y + u i % 2)
  have eq (i : ℕ) : u (i + 1) = (3 * u i - 7 * (u i % 2)) / 2 := rfl
  have big (i : ℕ) : 10 ≤ u i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [eq]; omega
  refine ⟨u, c, rfl, ?_, rfl, fun _ => rfl⟩
  intro i
  rw [eq]
  have := big i
  omega

/-- The first 30,000 returns exclude halting through ten to the
    ten-thousandth power ordinary steps, unconditionally. -/
theorem finite_bound (n : ℕ) (small : n ≤ 10^10000) : run n ≠ none := by
  obtain ⟨u, c, first, stepU, empty, add⟩ := arithmetic_orbit
  obtain ⟨ok, bound⟩ := checked_prefix u c first stepU empty add
  obtain ⟨t, _, duration, reached, _⟩ :=
    visit u c first stepU empty add 30000 fun j hj => ok j hj.le
  exact before_visit (by omega) reached

/- The i-th digit is b (i+1), with b 0 available for a left boundary.
   W n is the numerator contributed by the first n digits. -/
section Words

variable {W : ℕ → (ℕ → ℤ) → ℤ}

lemma weight_succ
    (w : ∀ n b, W n b = ∑ i ∈ range n, b (i + 1) * 2^i * 3^(n-1-i)) (n : ℕ) (b : ℕ → ℤ) :
    W (n + 1) b = 3 * W n b + 2^n * b (n + 1) := by
  rw [w, sum_range_succ, w, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
    ring
  · rw [show n + 1 - 1 - n = 0 by omega, pow_zero]
    ring

lemma orbit_weight
    (w : ∀ n b, W n b = ∑ i ∈ range n, b (i + 1) * 2^i * 3^(n-1-i))
    {u : ℕ → ℕ} (first : u 0 = 10)
    (stepU : ∀ i, 2 * u (i + 1) + 7 * (u i % 2) = 3 * u i)
    {b : ℕ → ℤ} (bits : ∀ i, b (i + 1) = (u i % 2 : ℕ)) (n : ℕ) :
    10 * (3 : ℤ)^n - 7 * W n b = 2^n * u n := by
  induction n with
  | zero => simp [first, w]
  | succ i ih =>
    have eq : 2 * (u (i+1) : ℤ) + 7 * b (i+1) = 3 * u i := by
      rw [bits]
      have := stepU i
      omega
    rw [weight_succ w, pow_succ, pow_succ]
    linear_combination 3 * ih - (2 : ℤ)^i * eq

/- Divisibility at length i+1 descends to length i since 3 is odd.
   Once the earlier digits agree, the next bit is forced modulo 2. -/
lemma unique_word
    (w : ∀ n b, W n b = ∑ i ∈ range n, b (i + 1) * 2^i * 3^(n-1-i))
    {a b : ℕ → ℤ} (n : ℕ) (ha : ∀ i ≤ n, a i = 0 ∨ a i = 1)
    (hb : ∀ i ≤ n, b i = 0 ∨ b i = 1)
    (dv : (2 : ℤ)^n ∣ 7 * (W n a - W n b)) :
    ∀ i, i < n → a (i+1) = b (i+1) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨t, ht⟩ := dv
    rw [weight_succ w, weight_succ w, pow_succ] at ht
    have cop : IsCoprime ((2 : ℤ)^n) 3 :=
      (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by decide⟩).pow_left
    have prev := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
      (cop.dvd_of_dvd_mul_left (by
        refine ⟨2*t - 7 * (a (n+1) - b (n+1)), ?_⟩
        linear_combination ht))
    have same : W n a = W n b := by
      rw [w, w]
      apply sum_congr rfl
      intro i hi
      rw [prev i (mem_range.mp hi)]
    rw [same] at ht
    have gap : 7 * (a (n+1) - b (n+1)) = 2*t := by
      apply mul_left_cancel₀ (show (2 : ℤ)^n ≠ 0 by positivity)
      linear_combination ht
    intro i hi
    by_cases e : i = n
    · subst i
      specialize ha (n+1) le_rfl
      specialize hb (n+1) le_rfl
      omega
    · exact prev i (by omega)

/- A run of ones can also be stored by its two endpoints. Its area
   is the negative first moment of the signed changes. -/
lemma area {a b : ℕ → ℤ} {n : ℕ} (zero : b n = 0)
    (delta : ∀ i, a i = b (i+1) - b i) :
    ∑ i ∈ range n, -(i : ℤ) * a i = ∑ i ∈ range n, b (i+1) := by
  let g := fun i : ℕ => -(i : ℤ) * b i
  have z : (∑ i ∈ range n, (g (i+1) - g i)) = 0 := by
    rw [sum_range_sub]
    simp [g, zero]
  rw [← sub_eq_zero, ← sum_sub_distrib, ← z]
  apply sum_congr rfl
  intro i _
  rw [delta]
  unfold g
  push_cast
  ring

lemma changes
    (w : ∀ n b, W n b = ∑ i ∈ range n, b (i + 1) * 2^i * 3^(n-1-i))
    {a b : ℕ → ℤ} {n : ℕ} (left : b 0 = 0) (right : b n = 0)
    (delta : ∀ i, a i = b (i+1) - b i) :
    (∑ i ∈ range n, a i * 2^i * 3^(n-i)) = W n b := by
  let g := fun i : ℕ => b i * 2^i * 3^(n-i)
  have z : (∑ i ∈ range n, (g (i+1) - g i)) = 0 := by
    rw [sum_range_sub]
    simp [g, left, right]
  rw [w, ← sub_eq_zero, ← sum_sub_distrib, ← z]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold g
  rw [delta, show n - i = (n - 1 - i) + 1 by omega,
    show n - (i+1) = n - 1 - i by omega, pow_succ, pow_succ]
  ring

lemma divide_iff
    (w : ∀ n b, W n b = ∑ i ∈ range n, b (i + 1) * 2^i * 3^(n-1-i))
    {u : ℕ → ℕ} (first : u 0 = 10)
    (stepU : ∀ i, 2 * u (i + 1) + 7 * (u i % 2) = 3 * u i)
    {b : ℕ → ℤ} (n : ℕ)
    (binary : ∀ i ≤ n, b i = 0 ∨ b i = 1) :
    (2 : ℤ)^n ∣ 10 * 3^n - 7 * W n b ↔
    ∀ i, i < n → b (i+1) = (u i % 2 : ℕ) := by
  let a := fun i : ℕ => if i = 0 then (0 : ℤ) else (u (i-1) % 2 : ℕ)
  have bits (i : ℕ) : a (i+1) = (u i % 2 : ℕ) := by simp [a]
  have valid (i : ℕ) (_ : i ≤ n) : a i = 0 ∨ a i = 1 := by
    unfold a
    split <;> omega
  have eq := orbit_weight w first stepU bits n
  constructor
  · rintro ⟨t, ht⟩ i hi
    have d : (2 : ℤ)^n ∣ 7 * (W n b - W n a) := by
      refine ⟨(u n : ℤ) - t, ?_⟩
      linear_combination eq - ht
    exact (unique_word w n binary valid d i hi).trans (bits i)
  · intro seen
    have same : W n b = W n a := by
      rw [w, w]
      apply sum_congr rfl
      intro i hi
      rw [seen i (mem_range.mp hi), bits]
    rw [same]
    exact ⟨u n, eq⟩

/- A zero reserve gives a word of length 3d with d-1 ones. The
   shorter of its two descriptions uses at most d-1 nonzero terms. -/
lemma sparse_iff
    (w : ∀ n b, W n b = ∑ i ∈ range n, b (i + 1) * 2^i * 3^(n-1-i)) :
    H1 ∧ H2 ↔ ∀ d : ℕ, 10000 < d →
      ∀ b : ℕ → ℤ, b 0 = 0 → b (3*d) = 0 →
        (∀ i ≤ 3*d, b i = 0 ∨ b i = 1) →
        (∑ i ∈ range (3*d), b (i+1)) = (d : ℤ) - 1 →
        ¬ (2 : ℤ)^(3*d) ∣ 10 * 3^(3*d) - 7 * W (3*d) b := by
  constructor
  · rintro ⟨direct, compressed⟩ d hd b left right binary ones
    let a := fun i => b (i+1) - b i
    rcases lt_or_ge ((d : ℤ) - 1) (∑ i ∈ range (3*d), |a i|) with many | few
    · rw [w]
      exact direct d hd b left right binary ones many
    · have delta (i : ℕ) : a i = b (i+1) - b i := rfl
      have partialSum (j : ℕ) : ∑ i ∈ range j, a i = b j := by
        unfold a
        rw [sum_range_sub, left, sub_zero]
      have ok := compressed d hd a (fun j hj => by rw [partialSum]; exact binary j hj)
        ((partialSum _).trans right) ((area right delta).trans ones) few
      rw [changes w left right delta] at ok
      exact ok
  · intro exclude
    constructor
    · intro d hd n b left right binary ones _
      rw [← w]
      exact exclude d hd b left right binary ones
    · intro d hd n a binary zero moment _
      let b := fun j => ∑ i ∈ range j, a i
      have left : b 0 = 0 := by simp [b]
      have right : b n = 0 := zero
      have delta (i : ℕ) : a i = b (i+1) - b i := by
        unfold b
        rw [sum_range_succ, add_sub_cancel_left]
      rw [changes w left right delta]
      exact exclude d hd b left right binary ((area right delta).symm.trans moment)

end Words

/-- Either arithmetic obstruction would be enough to witness halting.
    Conversely, the first empty reserve gives one of the obstructions. -/
theorem arithmetic_iff :
    (∀ n : ℕ, run n ≠ none) ↔ H1 ∧ H2 := by
  obtain ⟨u, c, first, stepU, empty, add⟩ := arithmetic_orbit
  let W := fun (n : ℕ) (b : ℕ → ℤ) =>
    ∑ i ∈ range n, b (i+1) * 2^i * 3^(n-1-i)
  have w : ∀ n b, W n b = ∑ i ∈ range n, b (i+1) * 2^i * 3^(n-1-i) :=
    fun _ _ => rfl
  have total (n : ℕ) :
      (∑ i ∈ range n, ((u i % 2 : ℕ) : ℤ)) = (c n : ℤ) := by
    induction n with
    | zero => simp [empty]
    | succ i ih => rw [sum_range_succ, ih, add, Nat.cast_add]
  rw [boundary_iff u c first stepU empty add, sparse_iff w]
  constructor
  · intro ok d _ b _ _ binary ones divides
    have same := (divide_iff w first stepU (3*d) binary).mp divides
    have eq : (c (3*d) : ℤ) = (d : ℤ) - 1 := by
      rw [← total, ← ones]
      apply sum_congr rfl
      intro i hi
      exact (same i (mem_range.mp hi)).symm
    specialize ok (3*d)
    omega
  · intro exclude n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_contra bad
      have late : 30000 < n := by
        by_contra! small
        exact bad ((checked_prefix u c first stepU empty add).1 n small)
      cases n with
      | zero => omega
      | succ m =>
        have prev := ih m (by omega)
        have inc := add m
        let d := c (m+1) + 1
        have len : 3*d = m+1 := by unfold d; omega
        have hd : 10000 < d := by omega
        have last : u m % 2 = 0 := by omega
        let b := fun i : ℕ => if i = 0 then (0 : ℤ) else (u (i-1) % 2 : ℕ)
        have bits (i : ℕ) : b (i+1) = (u i % 2 : ℕ) := by simp [b]
        have binary (i : ℕ) (_ : i ≤ 3*d) : b i = 0 ∨ b i = 1 := by
          unfold b
          split <;> omega
        have ones : (∑ i ∈ range (3*d), b (i+1)) = (d : ℤ) - 1 := by
          simp only [bits, len, total]
          unfold d
          omega
        exact exclude d hd b (by simp [b]) (by rw [len, bits, last]; rfl)
          binary ones ((divide_iff w first stepU (3*d) binary).mpr fun i _ => bits i)

theorem main : H1 → H2 → type_of% @OMA.S_bb7_antihydra_like.main := by
  intro direct compressed
  exact arithmetic_iff.mpr ⟨direct, compressed⟩

end OMA.R_bb7_antihydra_like_R1
