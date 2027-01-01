import OMAStatements.S_mo_325219_c2

open OMA.S_mo_325219_c2

namespace PaddingProof

lemma appendRun {I : Type} (p q : Program I) (x : I → Bool) (s : State) :
    run (p ++ q) x s = run q x (run p x s) := by
  simp [run, List.foldl_append]

def checks {n : ℕ} {I : Type} (r : Fin n → I) (y : Word n)
    (is : List (Fin n)) : Program I :=
  is.map fun i => (r i, fun b s => (s.1, s.2 && (b == y i)))

lemma checksRun {n : ℕ} {I : Type} (r : Fin n → I) (z : I → Bool)
    (x y : Word n) (h : ∀ i, z (r i) = x i) (is : List (Fin n)) (s : State) :
    run (checks r y is) z s =
      (s.1, s.2 && is.all (fun i => x i == y i)) := by
  induction is generalizing s with
  | nil => simp [checks, run]
  | cons i is ih =>
    change run (checks r y is) z (s.1, s.2 && (z (r i) == y i)) = _
    rw [ih, h]
    simp [Bool.and_assoc]

def row {n : ℕ} {I : Type} (r : Fin n → I) (j : I) (f : Word n → Bool)
    (y : Word n) : Program I :=
  [(j, fun _ s => (s.1, true))] ++ checks r y (List.finRange n) ++
    [(j, fun _ s => (s.1 || (s.2 && f y), false))]

lemma rowRun {n : ℕ} {I : Type} (r : Fin n → I) (j : I) (f : Word n → Bool)
    (z : I → Bool) (x y : Word n) (h : ∀ i, z (r i) = x i) (s : State) :
    run (row r j f y) z s = (s.1 || (decide (x = y) && f y), false) := by
  have he : ((List.finRange n).all fun i => x i == y i) = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [funext_iff]
  unfold row
  rw [appendRun, appendRun, checksRun r z x y h, he]
  rfl

lemma rowsRun {n : ℕ} {I : Type} (r : Fin n → I) (j : I) (f : Word n → Bool)
    (z : I → Bool) (x : Word n) (h : ∀ i, z (r i) = x i)
    (ys : List (Word n)) (s : State) :
    (run (ys.flatMap (row r j f)) z s).1 = true ↔
      s.1 = true ∨ x ∈ ys ∧ f x = true := by
  induction ys generalizing s with
  | nil => simp [run]
  | cons y ys ih =>
    rw [List.flatMap_cons, appendRun, rowRun r j f z x y h, ih]
    by_cases e : x = y
    · subst y
      simp
      tauto
    · simp [e]

lemma upper {n : ℕ} {I : Type} (r : Fin n → I) (j : I) (e : Word n → I → Bool)
    (h : ∀ x i, e x (r i) = x i) (f : Word n → Bool) :
    ∃ p : Program I, solves e f p ∧ p.length ≤ (n+2)*2^n := by
  classical
  let ys := (Finset.univ : Finset (Word n)).toList
  refine ⟨ys.flatMap (row r j f), ?_, ?_⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [rowsRun r j f (e x) x (h x)]
    simp [ys]
  · have len (l : List (Word n)) :
        (l.flatMap (row r j f)).length = (n+2)*l.length := by
      induction l with
      | nil => simp
      | cons y l ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        simp [row, checks, Nat.mul_add]
        omega
    rw [len]
    simp [ys, Word]

lemma counting (k : ℕ) :
    let n := 2*k+24
    Fintype.card (Fin (2^k) → Layer (Fin n)) < Fintype.card (Word n → Bool) := by
  dsimp only
  simp only [Layer, State, Word, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  have hk : k < 2^k := Nat.lt_two_pow_self
  have a : 2*k+24 ≤ 2^(k+6) := by rw [pow_add]; omega
  have b : k+22 < 2^(k+24) := by rw [pow_add]; omega
  calc
    _ ≤ (2^(k+6) * 2^16)^(2^k) := by
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul_right _ a
    _ = 2^((k+22)*2^k) := by rw [← pow_add, ← pow_mul]
    _ < 2^(2^(k+24)*2^k) := by
      exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right b (by positivity))
    _ = _ := by rw [← pow_add, show k+24+k = 2*k+24 by omega]

lemma extend {n t : ℕ} (j : Fin n) (p : Program (Fin n)) (h : p.length ≤ t) :
    ∃ a : Fin t → Layer (Fin n), ∀ x s, run (List.ofFn a) x s = run p x s := by
  let idle : Layer (Fin n) := (j, fun _ s => s)
  have skipRun (d : ℕ) (x : Word n) (s : State) :
      run (List.replicate d idle) x s = s := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ]
      exact ih
  let q := p ++ List.replicate (t-p.length) idle
  have hq : q.length = t := by simp [q]; omega
  suffices ∀ u, q.length = u → ∃ a : Fin u → Layer (Fin n), List.ofFn a = q by
    obtain ⟨a, ha⟩ := this t hq
    refine ⟨a, fun x s => ?_⟩
    rw [ha]
    unfold q
    rw [appendRun, skipRun]
  rintro _ rfl
  exact ⟨q.get, List.ofFn_get q⟩

lemma hard (k : ℕ) :
    let n := 2*k+24
    ∃ f : Word n → Bool, ∀ p : Program (Fin n), solves id f p → 2^k < p.length := by
  let n := 2*k+24
  let eval : (Fin (2^k) → Layer (Fin n)) → Word n → Bool :=
    fun a x => (run (List.ofFn a) x (false, false)).1
  have hn : ¬ Function.Surjective eval := by
    intro hs
    exact (Nat.not_le.mpr (counting k)) (Fintype.card_le_of_surjective eval hs)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨f, hf⟩ := hn
  refine ⟨f, fun p hp => ?_⟩
  by_contra! h
  obtain ⟨a, ha⟩ := extend ⟨0, by omega⟩ p h
  apply hf a
  funext x
  exact (congrArg Prod.fst (ha x (false, false))).trans (hp x)

end PaddingProof

open PaddingProof

theorem OMA.solution : type_of% @OMA.S_mo_325219_c2.main := by
  classical
  have allN (n : ℕ) : ∃ f : Word n → Bool, ∀ k, n = 2*k+24 →
      ∀ p : Program (Fin n), solves id f p → 2^k < p.length := by
    by_cases h : ∃ k, n = 2*k+24
    · obtain ⟨k, rfl⟩ := h
      obtain ⟨f, hf⟩ := hard k
      exact ⟨f, fun i hi => by rw [show i = k by omega]; exact hf⟩
    · exact ⟨fun _ => false, fun k hk => (h ⟨k,hk⟩).elim⟩
  choose L hL using allN
  refine ⟨L, fun k => ?_⟩
  let n := 2*k+24
  let j : Fin n := ⟨0, by unfold n; omega⟩
  refine ⟨by simp [Padded], ?_, hL n k rfl, upper id j id (by intros; rfl) (L n), ?_⟩
  · intro x y h
    exact funext fun i => congrFun h (Sum.inl i)
  · obtain ⟨q, hq, b⟩ := upper Sum.inl (Sum.inl j) (@pad n) (by intros; rfl) (L n)
    refine ⟨q, hq, b.trans ?_⟩
    change (n+2)*2^n ≤ Fintype.card (Padded n)^2
    rw [show Fintype.card (Padded n) = n + 2^n by simp [Padded], sq]
    have hn : n < 2^n := Nat.lt_two_pow_self
    have : 0 < n := by unfold n; omega
    exact Nat.mul_le_mul (by omega) (by omega)
