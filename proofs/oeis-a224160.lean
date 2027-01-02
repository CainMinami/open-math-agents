import OMAStatements.S_oeis_a224160

/-!
Proof of Barker's conjectures for OEIS A224160, by a finite automaton that the kernel builds itself.

The array is read column by column. A state `(u, r, g)` has the last column `u` and, for each of its four cells, a flag
in `r` (for the row) and in `g` (for the diagonal) that says whether the sequence through this cell has already gone
down. `T` lists the states that occur. The kernel checks the recurrence on `T`, and linearity carries it to all lengths.
-/

namespace OMA.A224160

open OMA.S_oeis_a224160 Finset PowerSeries

/-! Unimodal lists. -/

lemma pw {R : ℕ → ℕ → Prop} [Trans R R R] {x y : ℕ} {l : List ℕ} :
    (x :: y :: l).Pairwise R ↔ R x y ∧ (y :: l).Pairwise R := by
  simp only [← List.isChain_iff_pairwise, List.isChain_cons_cons]

lemma uni {x y : ℕ} {l : List ℕ} : Unimodal (x :: y :: l) ↔
    x ≤ y ∧ Unimodal (y :: l) ∨ y ≤ x ∧ (y :: l).Pairwise (· ≥ ·) := by
  constructor
  · rintro ⟨_ | _ | m, h1, h2⟩
    · exact .inr (pw.1 h2)
    · exact (le_total x y).imp (fun h => ⟨h, 0, .nil, h2⟩) fun h => ⟨h, h2⟩
    · have h := pw.1 h1
      exact .inl ⟨h.1, m + 1, h.2, h2⟩
  · rintro (⟨h, _ | m, h1, h2⟩ | h)
    · exact ⟨1, List.pairwise_singleton _ _, h2⟩
    · exact ⟨m + 2, pw.2 ⟨h, h1⟩, h2⟩
    · exact ⟨0, .nil, pw.2 h⟩

/-- `x`, then `l`, is unimodal, and it only goes down if `d`. -/
def U (d : Bool) (x : ℕ) (l : List ℕ) : Prop := Unimodal (x :: l) ∧ (d = true → (x :: l).Pairwise (· ≥ ·))

lemma U_nil (d : Bool) (x : ℕ) : U d x [] :=
  ⟨⟨0, .nil, List.pairwise_singleton _ _⟩, fun _ => List.pairwise_singleton _ _⟩

lemma U_false {x : ℕ} {l : List ℕ} : U false x l ↔ Unimodal (x :: l) := by simp [U]

lemma U_cons {d : Bool} {x y : ℕ} {l : List ℕ} :
    U d x (y :: l) ↔ (d = true → y ≤ x) ∧ U (d || decide (y < x)) y l := by
  have q : (y :: l).Pairwise (· ≥ ·) → Unimodal (y :: l) := fun h => ⟨0, .nil, h⟩
  simp only [U, uni, pw]
  by_cases h : y < x
  · cases d <;> simp [h, h.le, not_le.2 h] <;> tauto
  · cases d <;> simp [h, not_lt.1 h] <;> tauto

/-! The automaton. -/

abbrev K := Fin 4 → Fin 2

/-- The letter with number `x`. -/
def e : Fin 16 ≃ K := (finFunctionFinEquiv (m := 2) (n := 4)).symm

abbrev C := ℕ × ℕ × ℕ

def bt (x : ℕ) (i : Fin 4) : Bool := x.testBit i

lemma bo (f : Fin 4 → Bool) (i : Fin 4) : bt (Nat.ofBits f) i = f i := Nat.testBit_ofBits_lt f i i.2

/-- The last column. -/
def v (s : C) (i : Fin 4) : ℕ := (bt s.1 i).toNat

/-- The state after the first column `c`. -/
def st (c : K) : C := (Nat.ofBits fun i => c i == 1, 0, 0)

/-- The column `c` may follow in the state `s`. -/
def ok (s : C) (c : K) : Bool := decide ((∀ i, bt s.2.1 i = true → (c i : ℕ) ≤ v s i) ∧
  (∀ i : Fin 3, bt s.2.2 i.castSucc = true → (c i.succ : ℕ) ≤ v s i.castSucc) ∧
  ∀ i : Fin 3, (c i.castSucc : ℕ) ≤ v s i.succ)

/-- The new marks of the diagonals. -/
def nd (s : C) (c : K) : Fin 4 → Bool :=
  Fin.cons false fun i : Fin 3 => bt s.2.2 i.castSucc || decide ((c i.succ : ℕ) < v s i.castSucc)

def nx (s : C) (c : K) : C := (Nat.ofBits fun i => c i == 1, Nat.ofBits fun i => bt s.2.1 i || decide ((c i : ℕ) < v s i),
  Nat.ofBits (nd s c))

/-- The columns `l` may follow in the state `s`. -/
def Q (s : C) (l : List K) : Prop :=
  (∀ i : Fin 4, U (bt s.2.1 i) (v s i) (l.map fun c => (c i : ℕ))) ∧
  (∀ i : Fin 4, U (bt s.2.2 i) (v s i) (diagFrom l (i + 1))) ∧
  (∀ c ∈ l.head?, ∀ i : Fin 3, (c i.castSucc : ℕ) ≤ v s i.succ) ∧
  l.IsChain (fun u v => ∀ i : Fin 3, v i.castSucc ≤ u i.succ) ∧ ∀ j, Unimodal (diagFrom (l.drop j) 0)

lemma b1 (x : Fin 2) : (x == 1).toNat = x := by revert x; decide

lemma dg (c : K) (l : List K) (i : Fin 4) : diagFrom (c :: l) i = (c i : ℕ) :: diagFrom l (i + 1) := dif_pos i.2

lemma Q_cons (s : C) (c : K) (l : List K) : Q s (c :: l) ↔ ok s c = true ∧ Q (nx s c) l := by
  have hv i : v (nx s c) i = c i := by rw [v, show bt (nx s c).1 i = (c i == 1) from bo (fun i => c i == 1) i, b1]
  have hr i : bt (nx s c).2.1 i = (bt s.2.1 i || decide ((c i : ℕ) < v s i)) := bo (fun i => bt s.2.1 i || decide ((c i : ℕ) < v s i)) i
  have h1 : (∀ i : Fin 4, U (bt s.2.2 i) (v s i) (diagFrom (c :: l) (i + 1))) ↔
      ∀ i : Fin 3, (bt s.2.2 i.castSucc = true → (c i.succ : ℕ) ≤ v s i.castSucc) ∧
        U (bt (nx s c).2.2 i.succ) (c i.succ) (diagFrom l (i.succ + 1)) := by
    rw [Fin.forall_fin_succ', and_iff_left (show U (bt s.2.2 (Fin.last 3)) (v s (Fin.last 3)) (diagFrom (c :: l) ((Fin.last 3).val + 1)) from U_nil _ _)]
    refine forall_congr' fun i => ?_
    rw [show bt (nx s c).2.2 i.succ = (bt s.2.2 i.castSucc || decide ((c i.succ : ℕ) < v s i.castSucc)) from bo (nd s c) i.succ,
      ← U_cons, ← dg]
    rfl
  have h2 : (∀ i : Fin 4, U (bt (nx s c).2.2 i) (c i) (diagFrom l (i + 1))) ↔ Unimodal (diagFrom (c :: l) 0) ∧
      ∀ i : Fin 3, U (bt (nx s c).2.2 i.succ) (c i.succ) (diagFrom l (i.succ + 1)) := by
    rw [Fin.forall_fin_succ, show bt (nx s c).2.2 0 = false from bo (nd s c) 0, U_false, ← dg]
    rfl
  rw [Q, Q, ok, decide_eq_true_eq, h1, List.isChain_cons, ← Nat.and_forall_add_one]
  simp only [hv, h2, List.map_cons, U_cons, hr, forall_and, List.drop_succ_cons, List.drop_zero, List.head?_cons,
    Option.mem_def, Option.some.injEq, forall_eq', Fin.le_def]
  tauto

lemma sol (c : K) (l : List K) : IsSolution (c :: l) ↔ Q (st c) l := by
  have hv i : v (st c) i = c i := by rw [v, show bt (st c).1 i = (c i == 1) from bo (fun i => c i == 1) i, b1]
  have hz i : bt 0 i = false := Nat.zero_testBit _
  have h : (∀ i < 4, Unimodal (diagFrom (c :: l) i)) ↔ ∀ i : Fin 4, Unimodal (c i :: diagFrom l (i + 1)) := by
    simp only [← dg]
    exact (Fin.forall_iff (p := fun i : Fin 4 => Unimodal (diagFrom (c :: l) i))).symm
  rw [IsSolution, Q, List.isChain_cons, h, ← Nat.and_forall_add_one]
  simp only [hv, show (st c).2 = (0, 0) from rfl, hz, U_false, List.map_cons, List.drop_succ_cons, List.drop_zero]
  exact ⟨fun ⟨a, ⟨b, d⟩, h, _, i⟩ => ⟨a, h, b, d, i⟩, fun ⟨a, h, b, d, i⟩ => ⟨a, ⟨b, d⟩, h, dg c l 0 ▸ h 0, i⟩⟩

/-! The kernel program. -/

/-- All states that can be reached: search with fuel, open states, states found. -/
def F : ℕ → List C → List C → List C
  | 0, _, l | _, [], l => l
  | k + 1, s :: t, l => bif l.contains s then F k t l else
      F k (t ++ ((List.finRange 16).filter fun b => ok s (e b)).map fun b => nx s (e b)) (l ++ [s])

def T : List C := F 9999 ((List.finRange 16).map fun b => st (e b)) []

/-- `V n`: the number of words of length `n` for each state in `T`. -/
def V : ℕ → List ℕ
  | 0 => T.map fun _ => 1
  | n + 1 => T.map fun s => ((List.finRange 16).map fun b =>
      bif ok s (e b) then (V n).getD (T.idxOf (nx s (e b))) 0 else 0).sum

def A (n : ℕ) : ℕ := ((List.finRange 16).map fun b => (V n).getD (T.idxOf (st (e b))) 0).sum

/-- Difference of order 9. -/
def D (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range 10, (-1) ^ k * Nat.choose 9 k * f (n - k)

/-- Coefficients of the numerator. -/
def P : List ℤ := [16, -36, -115, 589, -950, 519, 442, -977, 817, -436, 178, -55, 9]

lemma ck : (((List.finRange 16).all fun b => T.contains (st (e b))) = true ∧
      (T.all fun s => (List.finRange 16).all fun b => !ok s (e b) || T.contains (nx s (e b))) = true) ∧
    (∀ i < T.length, D (fun k => (V k).getD i 0) 13 = 0) ∧
    ∀ n < 13, D (fun k => A k) n - ∑ k ∈ range 10, (-1) ^ k * Nat.choose 9 k * (if k ≤ n then 0 else (A 0 : ℤ)) = P.getD n 0 := by
  decide +kernel

open Classical in
/-- Number of words of length `n` that satisfy `q`. -/
noncomputable def N (n : ℕ) (q : List K → Prop) : ℕ := #{w : Fin n → K | q (List.ofFn w)}

lemma N_succ (n : ℕ) (q : List K → Prop) : N (n + 1) q = ∑ c, N n fun l => q (c :: l) := by
  classical
  simp only [N, card_filter]
  rw [← (Fin.consEquiv fun _ => K).sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun c _ => sum_congr rfl fun w _ => if_congr (iff_of_eq (congrArg q (List.ofFn_cons c w))) rfl rfl

lemma N_Q (n : ℕ) (s : C) : N (n + 1) (Q s) = ∑ c, bif ok s c then N n (Q (nx s c)) else 0 := by
  rw [N_succ]
  refine sum_congr rfl fun c _ => ?_
  cases h : ok s c
  · simp [N, Q_cons, h]
  · exact congrArg (N n) (funext fun l => by rw [Q_cons, h, eq_self_iff_true, true_and])

lemma a_N (n : ℕ) : a n = N n IsSolution := by
  classical
  rw [N, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, a]
  refine (Nat.card_eq_of_bijective (fun w => ⟨List.ofFn w.1, List.length_ofFn, w.2⟩) ⟨fun w w' h => ?_, ?_⟩).symm
  · exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, rfl, h⟩
    exact ⟨⟨l.get, by rwa [List.ofFn_get]⟩, Subtype.ext (List.ofFn_get l)⟩

lemma cl : (∀ c, st c ∈ T) ∧ ∀ s ∈ T, ∀ c, ok s c = true → nx s c ∈ T := by
  have h (T : List C) : ((List.finRange 16).all fun b => T.contains (st (e b))) = true ∧
      (T.all fun s => (List.finRange 16).all fun b => !ok s (e b) || T.contains (nx s (e b))) = true →
      (∀ b, st (e b) ∈ T) ∧ ∀ s ∈ T, ∀ b, ok s (e b) = true → nx s (e b) ∈ T := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff, List.contains_iff_mem,
      Bool.or_eq_true, Bool.not_eq_true']
    exact fun h => ⟨h.1, fun s hs b k => (h.2 s hs b).resolve_left (by simp [k])⟩
  have h := h T ck.1
  exact ⟨fun c => e.apply_symm_apply c ▸ h.1 _, fun s hs c => e.apply_symm_apply c ▸ h.2 s hs _⟩

lemma NV : ∀ n, ∀ s ∈ T, N n (Q s) = (V n).getD (T.idxOf s) 0
  | 0, s, h => by
    have : Q s [] := ⟨fun _ => U_nil _ _, fun _ => U_nil _ _, by simp, .nil, fun j => ⟨0, by simp [diagFrom]⟩⟩
    rw [V, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf h]
    simp [N, this]
  | n + 1, s, h => by
    rw [V, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf h, N_Q, ← e.sum_comp, Fin.sum_univ_def]
    refine congrArg _ (List.map_congr_left fun b _ => ?_)
    cases k : ok s (e b)
    · rfl
    · exact NV n _ (cl.2 s h _ k)

lemma aA (n : ℕ) : a (n + 1) = A n := by
  simp only [a_N, N_succ, sol, NV n _ (cl.1 _)]
  rw [← e.sum_comp, Fin.sum_univ_def]
  rfl

lemma D_sum {ι : Type} (S : Finset ι) (f : ι → ℕ → ℕ) (n : ℕ) :
    D (fun k => ((∑ i ∈ S, f i k : ℕ) : ℤ)) n = ∑ i ∈ S, D (fun k => f i k) n := by
  simp only [D, Nat.cast_sum, mul_sum]
  exact sum_comm

lemma rc : ∀ m, ∀ s ∈ T, D (fun k => N (m + k) (Q s)) 13 = 0
  | 0, s, h => by
    simpa only [Nat.zero_add, NV _ s h] using ck.2.1 _ (List.idxOf_lt_length_of_mem h)
  | m + 1, s, h => by
    simp only [Nat.add_right_comm m 1, N_Q, D_sum]
    refine sum_eq_zero fun c _ => ?_
    cases k : ok s c
    · simp [D]
    · exact rc m _ (cl.2 s h c k)

/-- The coefficients of the product with `(1 - X) ^ 9`. -/
lemma co (n : ℕ) : ∑ k ∈ range 10, (-1) ^ k * Nat.choose 9 k * (if k ≤ n then (a (n - k + 1) : ℤ) else 0) =
    P.getD n 0 := by
  by_cases h : n < 13
  · rw [← ck.2.2 n h, D, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [aA, mul_zero, sub_zero]
    · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero, sub_self]
  · have r := sum_eq_zero fun c (_ : c ∈ univ) => rc (n - 13) _ (cl.1 c)
    rw [List.getD_eq_default _ _ (not_lt.1 h), ← r, ← D_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    simp only [a_N, N_succ, sol]
    rw [if_pos (by omega), show n - 13 + (13 - k) = n - k by omega]

end OMA.A224160

open OMA.A224160 Finset in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a224160.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · have e1 : ((1 - X) ^ 9 : ℚ⟦X⟧) = ∑ k ∈ range 10, C ((-1) ^ k * Nat.choose 9 k : ℚ) * X ^ k := by
      rw [sub_eq_neg_add, add_pow]
      refine sum_congr rfl fun k _ => ?_
      rw [neg_pow]
      simp
      ring
    trans ∑ k ∈ range 13, C (P.getD k 0 : ℚ) * X ^ k
    swap
    · simp [sum_range_succ, P]
      ring
    ext n
    have e2 : coeff n (∑ k ∈ range 13, C (P.getD k 0 : ℚ) * X ^ k) = if n < 13 then (P.getD n 0 : ℚ) else 0 := by
      simp only [map_sum, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    rw [e2, e1, mul_sum]
    simp only [map_sum, mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    have := congrArg (Int.cast : ℤ → ℚ) (co n)
    push_cast at this
    convert this using 2 with k hk
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h), Int.cast_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 14 ≤ n from hn)
    have := co (m + 13)
    simp [sum_range_succ, Nat.choose, P] at this ⊢
    linarith
