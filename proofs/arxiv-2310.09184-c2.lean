import OMAStatements.S_arxiv_2310_09184_c2
import Mathlib

namespace Y4Q
open OMA.S_arxiv_2310_09184_c2

def sg : Tree → List Bool
  | .leaf => [true]
  | .fork l r => sg l ++ (sg r).map not

def lin {A : Type} [AddCommGroup A] : List Bool → (ℕ → A) → ℕ → A
  | [], _, _ => 0
  | b :: s, x, k => (if b then x k else -x k) + lin s x (k + 1)

lemma len (t : Tree) : (sg t).length = leaves t := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [sg, leaves, hl, hr]

variable {A : Type} [AddCommGroup A]

lemma lin_app (s t : List Bool) (x : ℕ → A) (k : ℕ) :
    lin (s ++ t) x k = lin s x k + lin t x (k + s.length) := by
  induction s generalizing k with
  | nil => simp [lin]
  | cons b s ih =>
    simp only [List.cons_append, lin, ih, List.length_cons]
    rw [show k + 1 + s.length = k + (s.length + 1) by ring]; abel

lemma lin_not (s : List Bool) (x : ℕ → A) (k : ℕ) : lin (s.map not) x k = -lin s x k := by
  induction s generalizing k with
  | nil => simp [lin]
  | cons b s ih =>
    simp only [List.map_cons, lin, ih]
    cases b <;> simp [add_comm]

lemma eval_eq (t : Tree) (x : ℕ → A) (k : ℕ) : eval t x k = lin (sg t) x k := by
  induction t generalizing k with
  | leaf => simp [eval, sg, lin]
  | fork l r hl hr => rw [eval, sg, lin_app, lin_not, hl, hr, len, sub_eq_add_neg]

lemma lin_zero (s : List Bool) (x : ℕ → A) (k : ℕ) (h : ∀ j, k ≤ j → x j = 0) : lin s x k = 0 := by
  induction s generalizing k with
  | nil => rfl
  | cons b s ih =>
    rw [lin, ih (k + 1) (fun j hj => h j (by omega)), h k le_rfl]; simp

lemma lin_inj (a : A) (ha : a + a ≠ 0) (s s' : List Bool) (k : ℕ) (hl : s.length = s'.length)
    (h : ∀ x : ℕ → A, lin s x k = lin s' x k) : s = s' := by
  induction s generalizing s' k with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons b s ih =>
    cases s' with
    | nil => simp at hl
    | cons b' s' =>
      have h1 := h (fun j => if j = k then a else 0)
      have z : ∀ j, k + 1 ≤ j → (fun j => if j = k then a else 0) j = 0 := by
        intro j hj; simp; omega
      simp only [lin, lin_zero _ _ _ z, if_true, add_zero] at h1
      have hb : b = b' := by
        cases b <;> cases b' <;> simp at h1 ⊢
        · exact ha (by nth_rewrite 1 [← h1]; simp)
        · exact ha (by nth_rewrite 1 [h1]; simp)
      subst hb
      rw [ih s' (k + 1) (by simpa using hl) (fun x => by simpa [lin] using h x)]

lemma rd (t : Tree) : sg t = (rightDepths t).map (fun d => decide (d % 2 = 0)) := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [sg, rightDepths, hl, hr, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp]
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h, Nat.add_mod]

lemma rd_iff (l l' : List ℕ) : l.map (fun d => decide (d % 2 = 0)) = l'.map (fun d => decide (d % 2 = 0)) ↔
    l.map (· % 2) = l'.map (· % 2) := by
  constructor
  · intro h
    have := congrArg (List.map fun b : Bool => if b then 0 else 1) h
    have e : ((fun b : Bool => if b then 0 else 1) ∘ fun d : ℕ => decide (d % 2 = 0)) = (· % 2) := by
      funext d; rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]
    simpa only [List.map_map, e] using this
  · intro h
    have := congrArg (List.map fun d : ℕ => decide (d = 0)) h
    simpa only [List.map_map, Function.comp_def] using this

lemma build (N : ℕ) : ∀ w : List Bool, w.length ≤ N → ∀ l : Tree, ∃ t, sg t = sg l ++ false :: w := by
  induction N with
  | zero =>
    intro w hw l
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact ⟨.fork l .leaf, rfl⟩
  | succ N ih =>
    intro w hw l
    match w, hw with
    | [], _ => exact ⟨.fork l .leaf, rfl⟩
    | false :: w, hw =>
      obtain ⟨t, ht⟩ := ih w (by simpa using hw) (.fork l .leaf)
      exact ⟨t, by rw [ht]; simp [sg]⟩
    | true :: w, hw =>
      obtain ⟨r, hr⟩ := ih (w.map not) (by simpa using hw) .leaf
      exact ⟨.fork l r, by simp [sg, hr, show (not ∘ not) = id from funext Bool.not_not]⟩

lemma start (t : Tree) : sg t = [true] ∨ ∃ w, sg t = true :: false :: w := by
  induction t with
  | leaf => exact Or.inl rfl
  | fork l r hl hr =>
    right
    rcases hl with h | ⟨w, h⟩
    · rcases hr with h' | ⟨w', h'⟩ <;> simp [sg, h, h']
    · simp [sg, h]

end Y4Q

open OMA.S_arxiv_2310_09184_c2 Y4Q in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09184_c2.main := by
  rintro A _ ⟨a, ha⟩
  refine ⟨fun t u h => ?_, fun n hn => ?_⟩
  · rw [← rd_iff, ← rd, ← rd]
    constructor
    · intro hx
      exact lin_inj a ha _ _ 0 (by rw [len, len, h]) (fun x => by rw [← eval_eq, ← eval_eq, hx])
    · intro hs x
      rw [eval_eq, eval_eq, hs]
  · let F : List.Vector Bool (n - 2) → (ℕ → A) → A := fun w x => lin (true :: false :: w.1) x 0
    have hF : Function.Injective F := by
      intro w w' h
      have := lin_inj a ha (true :: false :: w.1) (true :: false :: w'.1) 0 (by simp [w.2, w'.2])
        (fun x => congrFun h x)
      exact Subtype.ext (by simpa using this)
    have e : {f : (ℕ → A) → A | ∃ t : Tree, leaves t = n ∧ f = fun x => eval t x 0} = F '' Set.univ := by
      ext f
      rw [Set.image_univ]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hl := len t
        rcases start t with h | ⟨w, h⟩
        · rw [h, ht] at hl; simp at hl; omega
        · rw [h, ht] at hl
          refine ⟨⟨w, by simp at hl; omega⟩, ?_⟩
          funext x
          rw [eval_eq, h]
      · rintro ⟨w, rfl⟩
        obtain ⟨t, ht⟩ := build _ w.1 le_rfl .leaf
        have ht : sg t = true :: false :: w.1 := ht
        refine ⟨t, ?_, ?_⟩
        · rw [← len, ht]; simp [w.2]; omega
        · funext x
          rw [eval_eq, ht]
    rw [e, Set.ncard_image_of_injective _ hF, Set.ncard_univ, Nat.card_eq_fintype_card, card_vector,
      Fintype.card_bool]
