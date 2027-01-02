import OMAStatements.S_oeis_a223951
import Mathlib

/-!
Proof of the conjectures for OEIS A223951 by a finite automaton that the kernel builds itself.

The array is read column by column. The state is the last column and, for each cell and each direction in which the lines
are unimodal, a mark that says whether the line through this cell has already gone down. The kernel checks for every
state that is reached that the difference of order 5 of the number of continuations vanishes; linearity
carries this to all lengths.
-/

namespace OMA.A223951

open OMA.S_oeis_a223951 Finset

/-! Words of letters. A letter is a number whose digits in base `2` are the 4 cells of one column of the array. -/

/-- Cell `i` of the letter `u`. -/
def dg (u i : ℕ) : ℕ := u / 2 ^ i % 2

/-- Cell `i` and cell `j` of the letter `k` places later lie on one line: straight, diagonal or antidiagonal. -/
def E : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, i, j => i = j
  | 1, k, i, j => i + k = j
  | _ + 2, k, i, j => j + k = i

lemma E_add {d k l i j m : ℕ} (h : E d k i j) (h' : E d l j m) : E d (k + l) i m := by
  rcases d with _ | _ | d <;> simp only [E] at * <;> omega

lemma E_split {d k : ℕ} {i j : Fin 4} (h : E d (k + 2) i j) : ∃ m : Fin 4, E d 1 i m ∧ E d (k + 1) m j := by
  rcases d with _ | _ | d <;> simp only [E] at *
  · exact ⟨i, rfl, h⟩
  · exact ⟨⟨i + 1, by omega⟩, rfl, by dsimp only; omega⟩
  · exact ⟨⟨i - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩

/-- The lines of direction `d` are nondecreasing. -/
def ND (d : ℕ) {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ s t : Fin n, t.val = s.val + 1 → ∀ i j : Fin 4, E d 1 i j → dg (w s) i ≤ dg (w t) j

/-- The lines of direction `d` do not rise after they have gone down. -/
def NV (d : ℕ) {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ r s t : Fin n, r < s → s < t → ∀ i j k : Fin 4, E d (s.val - r.val) i j → E d (t.val - s.val) j k →
    dg (w s) j < dg (w r) i → dg (w t) k ≤ dg (w s) j

lemma ND_cons {d n u : ℕ} {x : Fin (n + 1) → ℕ} : ND d (Fin.cons u x : Fin (n + 2) → ℕ) ↔
    (∀ i j : Fin 4, E d 1 i j → dg u i ≤ dg (x 0) j) ∧ ND d x := by
  refine ⟨fun h => ⟨h 0 1 rfl, fun s t e => h s.succ t.succ (by simp [e])⟩, fun h s t e => ?_⟩
  cases t using Fin.cases with
  | zero => simp at e
  | succ t =>
    cases s using Fin.cases with
    | zero =>
      obtain rfl : t = 0 := Fin.ext (by simpa using e)
      exact h.1
    | succ s => exact h.2 s t (by simpa using e)

lemma NV_cons {d n u : ℕ} {x : Fin n → ℕ} : NV d (Fin.cons u x : Fin (n + 1) → ℕ) ↔
    (∀ s t : Fin n, s < t → ∀ i j k : Fin 4, E d (s.val + 1) i j → E d (t.val - s.val) j k →
      dg (x s) j < dg u i → dg (x t) k ≤ dg (x s) j) ∧ NV d x := by
  refine ⟨fun h => ⟨fun s t a => h 0 s.succ t.succ (Fin.succ_pos _) (Fin.succ_lt_succ_iff.2 a) |> fun h i j k e e' =>
      h i j k e (by simpa using e'), fun r s t a b i j k e e' =>
      h r.succ s.succ t.succ (Fin.succ_lt_succ_iff.2 a) (Fin.succ_lt_succ_iff.2 b) i j k (by simpa using e) (by simpa using e')⟩,
    fun ⟨h1, h2⟩ r s t a b i j k e e' => ?_⟩
  obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a)
  obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt b)
  have b := Fin.succ_lt_succ_iff.1 b
  cases r using Fin.cases with
  | zero => exact h1 s t b i j k e (by simpa using e')
  | succ r => exact h2 r s t (Fin.succ_lt_succ_iff.1 a) b i j k (by simpa using e) (by simpa using e')

/-- The word `x` may follow the letter `u` on the lines of direction `d`; in the cells with `F` they must not rise. -/
def W (d u : ℕ) (F : ℕ → Prop) {n : ℕ} (x : Fin n → ℕ) : Prop :=
  (∀ (i j : Fin 4) (t : Fin n), E d (t.val + 1) i j → F i → dg (x t) j ≤ dg u i) ∧ NV d (Fin.cons u x : Fin (n + 1) → ℕ)

/-- One more letter `c`. The new marks are the cells where the line was marked before or goes down now. -/
lemma W_cons {d n u c : ℕ} {F G : ℕ → Prop} {x : Fin n → ℕ}
    (hG : ∀ j : Fin 4, G j ↔ ∃ i : Fin 4, E d 1 i j ∧ (F i ∨ dg c j < dg u i)) :
    W d u F (Fin.cons c x : Fin (n + 1) → ℕ) ↔ (∀ i j : Fin 4, E d 1 i j → F i → dg c j ≤ dg u i) ∧ W d c G x := by
  rw [W, NV_cons, W]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun i j => h1 i j 0, fun i j t e g => ?_, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun i j t e f => ?_, fun s t a i j k e e' l => ?_, h3⟩⟩
  · obtain ⟨m, em, hm⟩ := (hG i).1 g
    rcases lt_or_ge (dg c i) (dg u m) with l | l
    · exact h2 0 t.succ (Fin.succ_pos _) m i j em e l
    · exact (h1 m j t.succ (by simpa [add_comm] using E_add em e) (hm.resolve_right l.not_gt)).trans l
  · cases t using Fin.cases with
    | zero => exact h1 i j e f
    | succ t =>
      obtain ⟨m, em, e⟩ := E_split e
      exact (h2 m j t e ((hG m).2 ⟨i, em, .inl f⟩)).trans (h1 i m em f)
  · obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt a)
    cases s using Fin.cases with
    | zero => exact h2 j k t e' ((hG j).2 ⟨i, e, .inr l⟩)
    | succ s =>
      have a := Fin.succ_lt_succ_iff.1 a
      obtain ⟨m, em, e⟩ := E_split e
      have e' : E d (t.val - s.val) j k := by simpa using e'
      rcases lt_or_ge (dg (x s) j) (dg c m) with g | g
      · exact (NV_cons.1 h3).1 s t a m j k e e' g
      · have := E_add e e'
        rw [show s.val + 1 + (t.val - s.val) = t.val + 1 by omega] at this
        exact (h2 m k t this ((hG m).2 ⟨i, em, .inr (g.trans_lt l)⟩)).trans g

/-! The automaton: a state is the last letter `u` and the number `f` whose bit `3 * i + d` is the mark of cell `i`
for the direction `d`. -/

/-- Directions in which the lines are nondecreasing, and in which they are unimodal. -/
def dn : List ℕ := [0]
def du : List ℕ := [1, 2]

/-- The condition on one letter. -/
def P (c : ℕ) : Prop := c = c

instance : DecidablePred P := fun c => by unfold P; infer_instance

/-- `g` holds for the cell before cell `j` on a line of direction `d`. -/
def ex (d j : ℕ) (g : ℕ → Bool) : Bool :=
  match d with
  | 0 => g j
  | 1 => Nat.ble 1 j && g (j - 1)
  | _ + 2 => Nat.ble (j + 2) 4 && g (j + 1)

lemma ex_iff {d : ℕ} {j : Fin 4} {g : ℕ → Bool} : ex d j g = true ↔ ∃ i : Fin 4, E d 1 i j ∧ g i = true := by
  rcases d with _ | _ | d
  · exact ⟨fun h => ⟨j, rfl, h⟩, fun ⟨i, e, h⟩ => (show (i : ℕ) = j from e) ▸ h⟩
  · simp only [ex, E, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨fun h => ⟨⟨j - 1, by omega⟩, by dsimp only; omega, h.2⟩, fun ⟨i, e, h⟩ => ⟨by omega, by rwa [← e, Nat.add_sub_cancel]⟩⟩
  · simp only [ex, E, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨fun h => ⟨⟨j + 1, by omega⟩, rfl, h.2⟩, fun ⟨i, e, h⟩ => ⟨by omega, by rwa [e]⟩⟩

def mk (f d i : ℕ) : Bool := f.testBit (3 * i + d)

/-- The letter `c` may follow in the state `(u, f)`. -/
def ok (u f c : ℕ) : Bool := (List.finRange 4).all fun j =>
  (dn.all fun d => !ex d j fun i => Nat.blt (dg c j) (dg u i)) &&
  du.all fun d => !ex d j fun i => mk f d i && Nat.blt (dg u i) (dg c j)

/-- The marks after this step. -/
def nx (u f c : ℕ) : ℕ := Nat.ofBits fun q : Fin (3 * 4) => du.contains (q.val % 3) &&
  ex (q.val % 3) (q.val / 3) fun i => mk f (q.val % 3) i || Nat.blt (dg c (q.val / 3)) (dg u i)

lemma nx_iff {u f c d : ℕ} (hd : d ∈ du) (h3 : d < 3) (j : Fin 4) :
    mk (nx u f c) d j = true ↔ ∃ i : Fin 4, E d 1 i j ∧ (mk f d i = true ∨ dg c j < dg u i) := by
  rw [mk, nx, Nat.testBit_ofBits_lt _ _ (by omega)]
  simp only [show (3 * j.val + d) % 3 = d by omega, show (3 * j.val + d) / 3 = j by omega, Bool.and_eq_true, ex_iff,
    List.contains_iff_mem, hd, true_and, Bool.or_eq_true, Nat.blt_eq]

lemma ok_iff {u f c : ℕ} : ok u f c = true ↔ (∀ d ∈ dn, ∀ i j : Fin 4, E d 1 i j → dg u i ≤ dg c j) ∧
    ∀ d ∈ du, ∀ i j : Fin 4, E d 1 i j → mk f d i = true → dg c j ≤ dg u i := by
  simp only [ok, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    ex_iff, Nat.blt_eq, not_exists, not_and, not_lt]
  exact ⟨fun h => ⟨fun d hd i j => (h j).1 d hd i, fun d hd i j => (h j).2 d hd i⟩,
    fun h j => ⟨fun d hd i => h.1 d hd i j, fun d hd i => h.2 d hd i j⟩⟩

/-- The word `x` may follow in the state `(u, f)`. -/
def Q (u f : ℕ) {n : ℕ} (x : Fin n → ℕ) : Prop := (∀ t, P (x t)) ∧
  (∀ d ∈ dn, ND d (Fin.cons u x : Fin (n + 1) → ℕ)) ∧ ∀ d ∈ du, W d u (fun i => mk f d i = true) x

lemma Q_cons {u f c n : ℕ} {x : Fin n → ℕ} :
    Q u f (Fin.cons c x : Fin (n + 1) → ℕ) ↔ (P c ∧ ok u f c = true) ∧ Q c (nx u f c) x := by
  have h d (hd : d ∈ du) := W_cons (x := x) (F := fun i => mk f d i = true) (G := fun j => mk (nx u f c) d j = true) (nx_iff (u := u) (f := f) (c := c) hd (by revert d; decide))
  simp only [Q, ok_iff, Fin.forall_fin_succ (P := fun t => P _), Fin.cons_zero, Fin.cons_succ, ND_cons, forall₂_and,
    forall₂_congr h]
  tauto

/-- The array with the letters `x` is counted. -/
def Gd {n : ℕ} (x : Fin n → ℕ) : Prop := (∀ t, P (x t)) ∧ (∀ d ∈ dn, ND d x) ∧ ∀ d ∈ du, NV d x

lemma Gd_cons {c n : ℕ} {x : Fin n → ℕ} : Gd (Fin.cons c x : Fin (n + 1) → ℕ) ↔ P c ∧ Q c 0 x := by
  simp only [Gd, Q, W, mk, Nat.zero_testBit, Bool.false_eq_true, false_imp_iff, implies_true, true_and,
    Fin.forall_fin_succ (P := fun t => P _), Fin.cons_zero, Fin.cons_succ, and_assoc]

/-! The kernel program. -/

/-- Apply `g` to the computed number. -/
def fo {α : Type} (g : ℕ → α) : ℕ → α
  | 0 => g 0
  | k + 1 => g (k + 1)

lemma fo_eq {α : Type} (g : ℕ → α) (n : ℕ) : fo g n = g n := by cases n <;> rfl

def K : List ℕ := (List.range 16).filter fun c => P c

def R (u f : ℕ) : List ℕ := K.filter (ok u f)

/-- Number of words of length `n` that may follow in the state `(u, f)`. -/
def V : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, u, f => ((R u f).map fun c => fo (V n c) (nx u f c)).sum

def A (n : ℕ) : ℕ := (K.map fun c => V n c 0).sum

/-- Difference of order 5. -/
def D (f : ℕ → ℕ) (n : ℕ) : ℤ := ∑ k ∈ range 6, (-1) ^ k * Nat.choose 5 k * f (n - k)

/-- From `(u, f)` every state that is reached in less than the given number of changes satisfies the recurrence. -/
def ch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | m + 1, u, f => decide (D (fun k => V k u f) 8 = 0) &&
      (R u f).all fun c => fo (fun g => (Nat.beq c u && Nat.beq g f) || ch m c g) (nx u f c)

/-- Coefficients of the numerator. -/
def Z : List ℤ := [16, 1, -68, 86, -7, -33, 13]

/-- Coefficients of the closed form, times 6. -/
def p : List ℤ := [138, 107, 37, 4, 2]

lemma ck : (K.all fun c => ch 8 c 0) = true ∧
    (∀ n < 8, ∑ k ∈ range 6, (-1) ^ k * Nat.choose 5 k * (if k ≤ n then (A (n - k) : ℤ) else 0) = Z.getD n 0) ∧
    ∀ k < 5, (6 : ℤ) * A (k + 2) = p.foldr (fun (c s : ℤ) => c + (k + 3) * s) 0 := by
  decide +kernel

open Classical in
/-- Number of words of length `n` that satisfy `q`. -/
noncomputable def N (n : ℕ) (q : (Fin n → ℕ) → Prop) : ℕ := #{w : Fin n → Fin 16 | q fun t => w t}

lemma N_succ {n : ℕ} (q : (Fin (n + 1) → ℕ) → Prop) (p : ℕ → Bool) (r : ℕ → (Fin n → ℕ) → Prop)
    (h : ∀ c x, q (Fin.cons c x) ↔ p c = true ∧ r c x) :
    N (n + 1) q = (((List.range 16).filter p).map fun c => N n (r c)).sum := by
  have s (M : ℕ) (g : ℕ → ℕ) : ∑ c ∈ range M, (bif p c then g c else 0) = (((List.range M).filter p).map g).sum := by
    induction M with
    | zero => rfl
    | succ M ih => cases h : p M <;> simp [sum_range_succ, List.range_succ, ih, h]
  rw [← s, ← Fin.sum_univ_eq_sum_range fun c => bif p c then N n (r c) else 0, N, card_filter,
    ← (Fin.consEquiv fun _ => Fin 16).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  have e (w : Fin n → Fin 16) : q (fun t => (Fin.consEquiv (fun _ => Fin 16) (c, w) t : ℕ)) ↔ p c = true ∧ r c fun t => (w t : ℕ) := by
    rw [← h]
    exact iff_of_eq (congrArg q (funext fun t => by cases t using Fin.cases <;> rfl))
  classical
  trans ∑ w : Fin n → Fin 16, if p c = true ∧ r c (fun t => (w t : ℕ)) then 1 else 0
  · exact sum_congr rfl fun w _ => if_congr (e w) rfl rfl
  · cases p c <;> simp [N] <;> congr

lemma N_Q (n u f : ℕ) : N (n + 1) (Q u f) = ((R u f).map fun c => N n (Q c (nx u f c))).sum := by
  rw [N_succ _ (fun c => ok u f c && decide (P c)) (fun c => Q c (nx u f c)) fun c x => by
    rw [Q_cons, Bool.and_eq_true, decide_eq_true_eq, and_comm (a := P c)], R, K, List.filter_filter]

lemma N_V : ∀ n u f, N n (Q u f) = V n u f
  | 0, u, f => by
    have h (x : Fin 0 → ℕ) : Q u f x :=
      ⟨fun t => t.elim0, fun _ _ s t e => by omega, fun _ _ => ⟨fun _ _ t => t.elim0, fun r s t a b => by omega⟩⟩
    simp [N, h, V]
  | n + 1, u, f => by simp only [N_Q, N_V n, V, fo_eq]

lemma D_sum (l : List ℕ) (g : ℕ → ℕ → ℕ) (n : ℕ) (h : ∀ c ∈ l, D (g c) n = 0) : D (fun k => (l.map (g · k)).sum) n = 0 := by
  induction l with
  | nil => simp [D]
  | cons c l ih =>
    have := ih fun c hc => h c (.tail _ hc)
    have := h c (.head _)
    simp only [D, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, sum_add_distrib] at *
    omega

lemma rc : ∀ m F u f, ch F u f = true → D (fun k => N (m + k) (Q u f)) 8 = 0
  | _, 0, _, _, h => nomatch h
  | 0, F + 1, u, f, h => by
    simp only [ch, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa only [Nat.zero_add, N_V] using h.1
  | m + 1, F + 1, u, f, h => by
    have e (k : ℕ) : N (m + 1 + k) (Q u f) = ((R u f).map fun c => N (m + k) (Q c (nx u f c))).sum := by
      rw [Nat.add_right_comm, N_Q]
    simp only [e]
    refine D_sum _ (fun c k => N (m + k) (Q c (nx u f c))) _ fun c hc => ?_
    have h' := h
    simp only [ch, Bool.and_eq_true, List.all_eq_true, fo_eq, Bool.or_eq_true, Nat.beq_eq] at h'
    obtain ⟨rfl, e⟩ | h' := h'.2 c hc
    · rw [e]
      exact rc m _ _ _ h
    · exact rc m _ _ _ h'

/-- A letter is a number below `2 ^ 4 = 16`. -/
def e : Fin 16 ≃ (Fin 4 → Fin 2) := (finFunctionFinEquiv : (Fin 4 → Fin 2) ≃ Fin (2 ^ 4)).symm

lemma mono {n : ℕ} {w : Fin n → ℕ} (h : ND 0 w) (i : Fin 4) {s t : Fin n} (l : s ≤ t) : dg (w s) i ≤ dg (w t) i := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 l)
  induction k generalizing t with
  | zero => rw [Fin.ext e]
  | succ k ih => exact (ih (t := ⟨s + k, by omega⟩) (Nat.le_add_right _ _) rfl).trans (h _ _ e i i rfl)

lemma good_iff {n : ℕ} (w : Fin n → Fin 16) : Good (fun i j => e (w j) i) ↔ Gd fun t => (w t : ℕ) := by
  simp only [Good, Gd, dn, du, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun _ => rfl
    · have h := h2
      exact fun s t e i j e' => by
        obtain rfl := Fin.ext e'
        exact h i (show s ≤ t by omega)
    · have h := h0
      exact fun r s t a b i j k (e : i.val + (s.val - r.val) = j.val) (e' : j.val + (t.val - s.val) = k.val) l => not_lt.1 fun m => h i j k r s t (by omega) (by omega) (by omega) (by omega) ⟨l, m⟩
    · have h := h1
      exact fun r s t a b i j k (e : j.val + (s.val - r.val) = i.val) (e' : k.val + (t.val - s.val) = j.val) l => not_lt.1 fun m => h i j k r s t (by omega) (by omega) (by omega) (by omega) ⟨l, m⟩
  · rintro ⟨_, g1, g2, g3⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := g2
      exact fun i₁ i₂ i₃ j₁ j₂ j₃ a b e e' ⟨m, l⟩ => absurd (h j₁ j₂ j₃ (by omega) (by omega) i₁ i₂ i₃ (show i₁.val + (j₂.val - j₁.val) = i₂.val by omega) (show i₂.val + (j₃.val - j₂.val) = i₃.val by omega) m) (not_le.2 l)
    · have h := g3
      exact fun i₁ i₂ i₃ j₁ j₂ j₃ a b e e' ⟨m, l⟩ => absurd (h j₁ j₂ j₃ (by omega) (by omega) i₁ i₂ i₃ (show i₂.val + (j₂.val - j₁.val) = i₁.val by omega) (show i₃.val + (j₃.val - j₂.val) = i₂.val by omega) m) (not_le.2 l)
    · have h := g1
      exact fun i s t l => mono h i l

lemma a_N (n : ℕ) : a n = N n Gd := by
  classical
  rw [a, N, card_filter, card_filter, ← ((Equiv.piCongrRight fun _ => e).trans (Equiv.piComm _)).sum_comp]
  exact sum_congr rfl fun w _ => if_congr (good_iff w) rfl rfl

lemma aN (n : ℕ) : a (n + 1) = (K.map fun c => N n (Q c 0)).sum := by
  rw [a_N, N_succ _ (fun c => decide (P c)) (fun c => Q c 0) fun c x => by rw [Gd_cons, decide_eq_true_eq], K]

/-- The coefficients of the product with `(1 - X) ^ 5`. -/
lemma co (n : ℕ) : ∑ k ∈ range 6, (-1) ^ k * Nat.choose 5 k * (if k ≤ n then (a (n - k + 1) : ℤ) else 0) = Z.getD n 0 := by
  by_cases h : n < 8
  · simpa only [aN, N_V, A] using ck.2.1 n h
  · have := D_sum K (fun c k => N (n - 8 + k) (Q c 0)) 8 fun c hc => rc _ _ _ _ (List.all_eq_true.1 ck.1 c hc)
    rw [List.getD_eq_default _ _ (show Z.length ≤ n from le_trans (by decide) (not_lt.1 h)), ← this]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [if_pos (by omega), aN]
    beta_reduce
    rw [show n - 8 + (8 - k) = n - k by omega]

lemma re (m : ℕ) : (a (m + 8) : ℤ) = 5 * (a (m + 7) : ℤ) - 10 * (a (m + 6) : ℤ) + 10 * (a (m + 5) : ℤ) - 5 * (a (m + 4) : ℤ) + (a (m + 3) : ℤ) := by
  have := co (m + 7)
  rw [List.getD_eq_default _ _ (show Z.length ≤ m + 7 from Nat.le_add_left _ _)] at this
  simp [sum_range_succ, Nat.choose] at this
  linarith

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 5 = 16 + X - 68 * X ^ 2 + 86 * X ^ 3 - 7 * X ^ 4 - 33 * X ^ 5 + 13 * X ^ 6 := by
  have e : ((1 - X) ^ 5 : ℚ⟦X⟧) = ∑ k ∈ range 6, C ((-1) ^ k * Nat.choose 5 k : ℚ) * X ^ k := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [neg_pow]
    simp
    ring
  trans ∑ k ∈ range 7, C (Z.getD k 0 : ℚ) * X ^ k
  swap
  · simp [sum_range_succ, Z]
    ring
  ext n
  have e' : coeff n (∑ k ∈ range 7, C (Z.getD k 0 : ℚ) * X ^ k) = (Z.getD n 0 : ℚ) := by
    simp only [map_sum, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h), Int.cast_zero]
  rw [e', e, mul_sum]
  simp only [map_sum, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have := congrArg (Int.cast : ℤ → ℚ) (co n)
  push_cast at this
  exact this

/-- The closed form satisfies the same recurrence. -/
lemma cf (m : ℕ) : (6 : ℤ) * a (m + 3) = p.foldr (fun (c s : ℤ) => c + (m + 3) * s) 0 := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 5
  · rw [← ck.2.2 m h, show m + 3 = m + 2 + 1 from rfl, aN, A]
    simp only [N_V, Nat.add_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    have i (k) (hk : k < 5) := ih (m + k) (by omega)
    have r := re m
    simp only [p, List.foldr_cons, List.foldr_nil, Nat.add_assoc, Nat.cast_add] at i r ⊢
    linear_combination (norm := (push_cast; ring_nf)) 6 * r + 5 * i 4 (by decide) - 10 * i 3 (by decide) + 10 * i 2 (by decide) - 5 * i 1 (by decide) + i 0 (by decide)

end OMA.A223951

open OMA.S_oeis_a223951 OMA.A223951 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a223951.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n from hn)
    have := congrArg (Int.cast : ℤ → ℚ) (cf m)
    simp only [p, List.foldr_cons, List.foldr_nil] at this
    push_cast at this ⊢
    linear_combination this / 6
  · rw [show PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = X * PowerSeries.mk fun n => (a (n + 1) : ℚ) by
      ext (_ | n)
      · rw [PowerSeries.coeff_mk, if_pos rfl, PowerSeries.coeff_zero_X_mul]
      · rw [PowerSeries.coeff_mk, if_neg n.succ_ne_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk], mul_assoc, gf] <;> ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ n from hn)
    exact re m
