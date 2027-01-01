import OMAStatements.S_oeis_a223773
import Mathlib

/-!
# oeis-a223773: counting the n X 4 arrays with unimodal rows and columns and nondecreasing antidiagonals

For 0..1 entries, unimodality is recognised by a three-state automaton reading the sequence:
state 0 (no 1 seen yet, `Unimodal`), state 1 (inside the block of 1s, nonincreasing) and state 2
(after the block, all 0). The lemmas `U_cons0`, `U_cons1`, `D_cons0`, `D_cons1`, `Z_cons0` and
`Z_cons1` are its transitions. An array is a list of rows; reading the rows one by one updates the
states of the four columns. The previous entry of each valid column is 1 exactly in
state 1, so we can test the antidiagonal condition without tracking the last row separately.
The count of completions and its ninth difference satisfy the same recursion on just
3^4 column states. Checking the difference at length three therefore suffices.

Source: OEIS A223773, https://oeis.org/A223773.
-/
namespace OMA.P_oeis_a223773

open OMA.S_oeis_a223773

def adj (r s : Fin 4 → Fin 2) : Prop := ∀ j : Fin 3, r j.succ ≤ s j.castSucc

instance (r s : Fin 4 → Fin 2) : Decidable (adj r s) := by unfold adj; infer_instance

/-! ### Unimodal 0..1 sequences -/

def Z (l : List ℕ) : Prop := ∀ y ∈ l, y = 0
def D (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)

lemma pw_const {l : List ℕ} {c : ℕ} (R : ℕ → ℕ → Prop) (hR : R c c) (h : ∀ y ∈ l, y = c) :
    l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
    rw [h x (List.mem_cons_self), h y (List.mem_cons_of_mem _ hy)]; exact hR

lemma Z_D {l : List ℕ} (h : Z l) : D l := pw_const _ (le_refl 0) h

lemma U_nil : Unimodal [] := ⟨0, by simp, by simp⟩

lemma U_cons0 (l : List ℕ) : Unimodal (0 :: l) ↔ Unimodal l := by
  constructor
  · rintro ⟨m, h1, h2⟩
    cases m with
    | zero =>
      simp only [List.drop_zero] at h2
      exact ⟨0, by simp, by simpa only [List.drop_zero] using (List.pairwise_cons.mp h2).2⟩
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons] at h1 h2
      exact ⟨m, (List.pairwise_cons.mp h1).2, h2⟩
  · rintro ⟨m, h1, h2⟩
    refine ⟨m + 1, ?_, by simpa only [List.drop_succ_cons] using h2⟩
    simp only [List.take_succ_cons]
    exact List.pairwise_cons.mpr ⟨fun y _ => Nat.zero_le y, h1⟩

lemma U_cons1 (l : List ℕ) (hl : ∀ y ∈ l, y ≤ 1) : Unimodal (1 :: l) ↔ D l := by
  constructor
  · rintro ⟨m, h1, h2⟩
    cases m with
    | zero =>
      simp only [List.drop_zero] at h2
      exact (List.pairwise_cons.mp h2).2
    | succ m =>
      simp only [List.take_succ_cons, List.drop_succ_cons] at h1 h2
      have hA : ∀ y ∈ l.take m, y = 1 := fun y hy =>
        le_antisymm (hl y (List.mem_of_mem_take hy)) ((List.pairwise_cons.mp h1).1 y hy)
      unfold D
      rw [← List.take_append_drop m l, List.pairwise_append]
      refine ⟨pw_const _ (le_refl 1) hA, h2, fun x hx y hy => ?_⟩
      rw [hA x hx]; exact hl y (List.mem_of_mem_drop hy)
  · intro h
    refine ⟨1, by simp, ?_⟩
    simp only [List.drop_succ_cons, List.drop_zero]
    exact h

lemma D_cons1 (l : List ℕ) (hl : ∀ y ∈ l, y ≤ 1) : D (1 :: l) ↔ D l := by
  unfold D; rw [List.pairwise_cons]
  exact ⟨fun h => h.2, fun h => ⟨fun y hy => hl y hy, h⟩⟩

lemma D_cons0 (l : List ℕ) : D (0 :: l) ↔ Z l := by
  unfold D; rw [List.pairwise_cons]
  exact ⟨fun h y hy => Nat.le_zero.mp (h.1 y hy), fun h => ⟨fun y hy => (h y hy).le, Z_D h⟩⟩

lemma Z_cons0 (l : List ℕ) : Z (0 :: l) ↔ Z l := by simp [Z]

lemma Z_cons1 (l : List ℕ) : ¬ Z (1 :: l) := by simp [Z]

/-- The automaton: state, transition and acceptance. -/
def St (s : Fin 3) (l : List ℕ) : Prop := if s = 0 then Unimodal l else if s = 1 then D l else Z l

def dl : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![2, 1], ![2, 2]]

def okb : Fin 3 → Fin 2 → Bool := ![![true, true], ![true, true], ![true, false]]

def Acc : Fin 3 → List (Fin 2) → Bool
  | _, [] => true
  | s, b :: L => okb s b && Acc (dl s b) L

lemma bin (L : List (Fin 2)) : ∀ y ∈ L.map (fun x : Fin 2 => (x : ℕ)), y ≤ 1 := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  exact Nat.lt_succ_iff.mp x.isLt

lemma accSt (s : Fin 3) (L : List (Fin 2)) : St s (L.map (fun x : Fin 2 => (x : ℕ))) ↔ Acc s L = true := by
  induction L generalizing s with
  | nil => fin_cases s <;> simp [St, Acc, U_nil, D, Z]
  | cons b L ih =>
    rw [List.map_cons, Acc, Bool.and_eq_true, ← ih]
    have hl := bin L
    fin_cases s <;> fin_cases b <;>
      simp [St, dl, okb, U_cons0, U_cons1 _ hl, D_cons0, D_cons1 _ hl, Z_cons0, Z_cons1]

lemma uniAcc (L : List (Fin 2)) : Unimodal (L.map (fun x : Fin 2 => (x : ℕ))) ↔ Acc 0 L = true := by
  rw [← accSt]; simp [St]

/-! ### Arrays as lists of rows -/

abbrev R := Fin 4 → Fin 2

lemma sumk {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ y3 : Fin 2, g ![y0, y1, y2, y3] := by
  let e : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ R :=
    ⟨fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2], fun f => (f 0, f 1, f 2, f 3), fun p => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

abbrev Col := Fin 4 → Fin 3

def prev (c : Col) : R := fun j => if c j = 1 then 1 else 0
def step (c : Col) (r : R) : Col := fun j => dl (c j) (r j)

def enabled (c : Col) (r : R) : Prop :=
  Acc 0 (List.ofFn r) = true ∧ (∀ j, okb (c j) (r j) = true) ∧ adj (prev c) r

instance (c : Col) (r : R) : Decidable (enabled c r) := by unfold enabled; infer_instance

open Classical

def Q (c : Col) (l : List R) : Prop :=
  (∀ r ∈ l, Acc 0 (List.ofFn r) = true) ∧ (∀ j, Acc (c j) (l.map (· j)) = true) ∧
    (prev c :: l).IsChain adj

lemma rowUni (r : R) : Unimodal (List.ofFn fun j => (r j : ℕ)) ↔ Acc 0 (List.ofFn r) = true := by
  rw [← uniAcc, List.map_ofFn]; rfl

lemma colUni (l : List R) (j : Fin 4) :
    Unimodal (l.map fun r => (r j : ℕ)) ↔ Acc 0 (l.map (· j)) = true := by
  rw [← uniAcc, List.map_map]; rfl

lemma isSol_iff (l : List R) : IsSolution l ↔ Q (fun _ => 0) l := by
  unfold IsSolution Q
  simp only [rowUni, colUni]
  cases l <;> simp [adj, prev]
  intros; rfl

lemma Q_cons (c : Col) (r : R) (l : List R) :
    Q c (r :: l) ↔ enabled c r ∧ Q (step c r) l := by
  have back : ∀ a : Fin 3, ∀ b : Fin 2, okb a b = true →
      (if dl a b = 1 then (1 : Fin 2) else 0) = b := by decide
  by_cases h : ∀ j, okb (c j) (r j) = true
  · have e : prev (step c r) = r := funext fun j => back _ _ (h j)
    simp only [Q, enabled, e, List.mem_cons, forall_eq_or_imp, List.map_cons, Acc,
      Bool.and_eq_true, forall_and, List.isChain_cons_cons, step]
    tauto
  · simp [Q, enabled, Acc, forall_and, h]

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset R) ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih =>
    cases l with
    | nil => simp [LL]
    | cons x m => simp [LL, ih]

lemma card_cons (n : ℕ) (P : List R → Prop) [DecidablePred P] :
    ((LL (n + 1)).filter P).card = ∑ s : R, ((LL n).filter (fun m => P (s :: m))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]

noncomputable def f (c : Col) (n : ℕ) : ℕ := ((LL n).filter (Q c)).card

lemma count (n : ℕ) : a n = f (fun _ => 0) n := by
  have e : {l : List R // l.length = n ∧ IsSolution l} ≃
      {l // l ∈ (LL n).filter (Q fun _ => 0)} :=
    Equiv.subtypeEquivRight (fun l => by simp [mem_LL, isSol_iff])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

lemma f_succ (c : Col) (n : ℕ) :
    f c (n+1) = ∑ r : R, if enabled c r then f (step c r) n else 0 := by
  unfold f
  rw [card_cons]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : enabled c r
  · rw [if_pos h]; congr 1; ext; simp [Q_cons, h]
  · simp [Q_cons, h]

/-- `fs x k = k x`, written so that the kernel passes a literal to `k`. -/
def fs {α : Type} (x : Fin 3) (k : Fin 3 → α) : α := if x = 0 then k 0 else if x = 1 then k 1 else k 2

lemma fs_eq {α : Type} (x : Fin 3) (k : Fin 3 → α) : fs x k = k x := by fin_cases x <;> rfl

def rl : List R := [![0,0,0,0], ![0,0,0,1], ![0,0,1,0], ![0,0,1,1], ![0,1,0,0], ![0,1,0,1],
  ![0,1,1,0], ![0,1,1,1], ![1,0,0,0], ![1,0,0,1], ![1,0,1,0], ![1,0,1,1], ![1,1,0,0], ![1,1,0,1],
  ![1,1,1,0], ![1,1,1,1]]

lemma rl_sum {M : Type*} [AddCommMonoid M] (g : R → M) : ∑ s : R, g s = (rl.map g).sum := by
  rw [sumk]; simp [Fin.sum_univ_two, rl, add_assoc]

-- Give the kernel canonical representatives for the 81 possible next states.
noncomputable def tick (F : Col → ℕ) (c : Col) : ℕ :=
  (rl.map fun r => if enabled c r then fs (dl (c 0) (r 0)) fun a =>
    fs (dl (c 1) (r 1)) fun b => fs (dl (c 2) (r 2)) fun d => fs (dl (c 3) (r 3)) fun e =>
    F ![a, b, d, e] else 0).sum

noncomputable def Fc : ℕ → Col → ℕ := Nat.rec (motive := fun _ => Col → ℕ) (fun _ => 1) fun _ => tick

lemma tab (c : Col) : ![c 0, c 1, c 2, c 3] = c := by ext i; fin_cases i <;> rfl

lemma FF (n : ℕ) : ∀ c, f c n = Fc n c := by
  induction n with
  | zero => intro c; change f c 0 = 1; simp [f, LL, Finset.filter_singleton, Q, Acc]
  | succ n ih =>
    intro c
    rw [f_succ, rl_sum]
    change _ = tick (Fc n) c
    unfold tick
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [fs_eq]
    split
    · exact (ih _).trans (congrArg (Fc n) (tab (step c r)).symm)
    · rfl

/-- The ninth difference of the counts. -/
noncomputable def Dd (m : ℕ) (c : Col) : ℤ :=
  (f c (m+9) : ℤ) - 9*f c (m+8) + 36*f c (m+7) - 84*f c (m+6) +
    126*f c (m+5) - 126*f c (m+4) + 84*f c (m+3) - 36*f c (m+2) + 9*f c (m+1) - f c m

lemma D_succ (m : ℕ) (c : Col) : Dd (m+1) c = ∑ r : R,
    if enabled c r then Dd m (step c r) else 0 := by
  unfold Dd
  have h (k : ℕ) : f c (m+1+k) = ∑ r : R, if enabled c r then f (step c r) (m+k) else 0 := by
    rw [show m+1+k=m+k+1 by omega, f_succ]
  simp only [h, f_succ c m]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

set_option maxHeartbeats 0 in
lemma Dz (m : ℕ) : ∀ c, Dd (m+3) c = 0 := by
  induction m with
  | zero =>
    have h : ∀ i j k l : Fin 3, let c := ![i,j,k,l]
        Fc 12 c + 36*Fc 10 c + 126*Fc 8 c + 84*Fc 6 c + 9*Fc 4 c =
        9*Fc 11 c + 84*Fc 9 c + 126*Fc 7 c + 36*Fc 5 c + Fc 3 c := by decide +kernel
    intro c
    have e := h (c 0) (c 1) (c 2) (c 3)
    simp only [tab] at e
    simp only [Dd, FF, Nat.zero_add, Nat.reduceAdd]
    omega
  | succ m ih =>
    intro c
    rw [show m+1+3=m+3+1 by rfl, D_succ]
    simp [ih]

set_option maxHeartbeats 0 in
lemma vals : a 1 = 11 ∧ a 2 = 56 ∧ a 3 = 180 ∧ a 4 = 461 ∧ a 5 = 1040 ∧ a 6 = 2164 ∧ a 7 = 4246 ∧
    a 8 = 7950 ∧ a 9 = 14308 ∧ a 10 = 24877 ∧ a 11 = 41945 := by
  simp only [count, FF]
  decide +kernel

lemma arec : ∀ n > 10, (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  intro n hn
  by_cases h : n = 11
  · subst n
    obtain ⟨-, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := vals
    norm_num [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  obtain ⟨m, rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
  have d := Dz m (fun _ => 0)
  simp only [Dd, Nat.add_assoc, Nat.reduceAdd] at d
  simp (disch := omega) only [count, Nat.add_sub_assoc, Nat.reduceSub]
  linarith

end OMA.P_oeis_a223773

set_option maxHeartbeats 4000000 in

open OMA.S_oeis_a223773 OMA.P_oeis_a223773 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a223773.main := by
  refine ⟨?_, arec⟩
  let A := PowerSeries.mk (fun n => (a (n+1) : ℚ))
  rw [show A * (1-X)^9 = A - C 9 * (A*X^1) + C 36 * (A*X^2) - C 84 * (A*X^3) +
      C 126 * (A*X^4) - C 126 * (A*X^5) + C 84 * (A*X^6) - C 36 * (A*X^7) +
      C 9 * (A*X^8) - A*X^9 by simp only [map_ofNat]; ring]
  rw [show (11 - 43*X + 72*X^2 - 67*X^3 + 53*X^4 - 50*X^5 + 34*X^6 - 6*X^7 - 5*X^8 + 2*X^9 : ℚ⟦X⟧) =
    C 11 - C 43*X^1 + C 72*X^2 - C 67*X^3 + C 53*X^4 - C 50*X^5 + C 34*X^6 - C 6*X^7 - C 5*X^8 +
      C 2*X^9 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', A, coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 10 with h | h
  · obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,-⟩ := vals
    interval_cases n <;> norm_num [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+10 := ⟨n-10, by omega⟩
    have d := arec (m+11) (by omega)
    qify at d
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc,
      Nat.reduceAdd] at d ⊢
    linarith
