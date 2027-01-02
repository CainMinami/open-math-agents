import OMAStatements.S_mo_302535_c2

open OMA.S_mo_302535_c2

namespace SquarePaths

section Schubert

variable {w : ℕ} {R : Type} [CommRing R] (D : SchubertData w R)

/- 比较 e₂ 乘 e₂ 与 e₁ 乘 e₃。两次 Pieri 展开中的 (2,1,1) 与
(1,1,1,1) 抵消，留下方块。 -/
lemma giambelli : D.σ ⟨2,2,0,0⟩ =
    D.σ ⟨1,1,0,0⟩ * D.σ ⟨1,1,0,0⟩ - D.σ ⟨1,0,0,0⟩ * D.σ ⟨1,1,1,0⟩ := by
  have bad (s : Rows) (h : ¬ ordered s) : D.σ s = 0 :=
    D.outside s (fun hs => h hs.2)
  rw [D.pieri2, D.pieri1]
  simp [col2, col1, ordered, Rows.add, bad ⟨2,1,0,1⟩ (by decide),
    bad ⟨1,2,1,0⟩ (by decide), bad ⟨1,2,0,1⟩ (by decide),
    bad ⟨1,1,2,0⟩ (by decide)]

def pairing (x : R) (s : Rows) : ℤ := D.integral (x * D.σ s)

lemma dual1 (x : R) : col1 (pairing D x) = pairing D (x * D.σ ⟨1,0,0,0⟩) := by
  funext s
  unfold pairing
  rw [mul_assoc, D.pieri1]
  unfold col1
  split <;> simp [mul_add]

lemma dual2 (x : R) : col2 (pairing D x) = pairing D (x * D.σ ⟨1,1,0,0⟩) := by
  funext s
  unfold pairing
  rw [mul_assoc, D.pieri2]
  unfold col2
  split <;> simp [mul_add]

lemma dual3 (x : R) : col3 (pairing D x) = pairing D (x * D.σ ⟨1,1,1,0⟩) := by
  funext s
  unfold pairing
  rw [mul_assoc, D.pieri3]
  unfold col3
  split <;> simp [mul_add]

lemma dualSquare (x : R) : sigma22 w (pairing D x) = pairing D (x * D.σ ⟨2,2,0,0⟩) := by
  funext s
  unfold sigma22
  by_cases hw : s.a ≤ w
  · rw [if_pos hw, dual2, dual2, dual1, dual3, giambelli]
    simp only [pairing, mul_sub, sub_mul, mul_assoc, map_sub]
  · rw [if_neg hw]
    simp [pairing, D.outside s (fun h => hw h.1)]

lemma powers (k : ℕ) :
    (sigma22 w)^[k] (pointCoeff w) = pairing D (D.σ ⟨2,2,0,0⟩ ^ k) := by
  induction k with
  | zero => funext s; simp [pairing, D.point]
  | succ k ih => rw [Function.iterate_succ_apply', ih, dualSquare, pow_succ]

end Schubert

/- 先约化四个坐标，让内核在不同路径到达同一状态时可以复用计算结果。
下文的 eval_eq 证明这一步保持函数值。 -/
def forceNat (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  match x with
  | 0 => f 0
  | y+1 => f y.succ

def evalAt (f : Rows → ℕ) (s : Rows) : ℕ :=
  forceNat s.a fun a => forceNat s.b fun b =>
    forceNat s.c fun c => forceNat s.d fun d => f ⟨a,b,c,d⟩

def ways (w : ℕ) : ℕ → Rows → ℕ :=
  Nat.rec (motive := fun _ => Rows → ℕ)
    (fun s => if full w s then 1 else 0)
    (fun _ f s => ((moves w s).map (evalAt f)).sum)

def number (n : ℕ) := ways (2*n) (2*n) ⟨0,0,0,0⟩

lemma force_eq (x : ℕ) (f : ℕ → ℕ) : forceNat x f = f x := by cases x <;> rfl

lemma eval_eq (f : Rows → ℕ) : evalAt f = f := by
  funext s
  simp only [evalAt, force_eq]

lemma ways_succ (w k : ℕ) (s : Rows) :
    ways w (k+1) s = ((moves w s).map (ways w k)).sum := by
  change ((moves w s).map (evalAt (ways w k))).sum = _
  rw [eval_eq]

lemma walkFinite (w k : ℕ) (s : Rows) : Finite (Walk w k s) := by
  induction k generalizing s with
  | zero => rw [Walk]; infer_instance
  | succ k ih =>
    rw [Walk]
    let : ∀ i : Fin (moves w s).length, Finite (Walk w k ((moves w s).get i)) :=
      fun _ => ih _
    infer_instance

lemma card_eq (w k : ℕ) (s : Rows) : Nat.card (Walk w k s) = ways w k s := by
  induction k generalizing s with
  | zero => rw [Walk, Nat.card_fin]; rfl
  | succ k ih =>
    let : ∀ i : Fin (moves w s).length, Finite (Walk w k ((moves w s).get i)) :=
      fun _ => walkFinite _ _ _
    rw [Walk, Nat.card_sigma, ways_succ]
    simp only [ih]
    exact (List.sum_ofFn (f := ways w k ∘ (moves w s).get)).symm.trans
      (by rw [← List.map_ofFn, List.ofFn_get])

/- 对每一种中间竖条，合法性只取决于三个相邻行长差是否为正。
合并相同终点后，1120、0112 和 1201 还需要用到终点的合法性。 -/
set_option maxHeartbeats 3000000 in
lemma cancel (w : ℕ) (f : Rows → ℤ) (hf : ∀ t, ¬ ordered t → f t = 0) (s : Rows) :
    sigma22 w f s = ((moves w s).map f).sum := by
  by_cases hw : s.a ≤ w
  case neg => simp [sigma22, moves, hw]
  by_cases ho : ordered s
  case neg => simp [sigma22, moves, hw, col2, col3, ho]
  have o12 : ordered (s.add 1 1 0 0) := by simp only [ordered, Rows.add] at *; omega
  have o13 : ordered (s.add 1 0 1 0) ↔ s.c < s.b := by
    simp only [ordered, Rows.add] at *; omega
  have o14 : ordered (s.add 1 0 0 1) ↔ s.d < s.c := by
    simp only [ordered, Rows.add] at *; omega
  have o23 : ordered (s.add 0 1 1 0) ↔ s.b < s.a := by
    simp only [ordered, Rows.add] at *; omega
  have o24 : ordered (s.add 0 1 0 1) ↔ s.b < s.a ∧ s.d < s.c := by
    simp only [ordered, Rows.add] at *; omega
  have o34 : ordered (s.add 0 0 1 1) ↔ s.c < s.b := by
    simp only [ordered, Rows.add] at *; omega
  have o123 : ordered (s.add 1 1 1 0) := by simp only [ordered, Rows.add] at *; omega
  have o124 : ordered (s.add 1 1 0 1) ↔ s.d < s.c := by
    simp only [ordered, Rows.add] at *; omega
  have o134 : ordered (s.add 1 0 1 1) ↔ s.c < s.b := by
    simp only [ordered, Rows.add] at *; omega
  have o234 : ordered (s.add 0 1 1 1) ↔ s.b < s.a := by
    simp only [ordered, Rows.add] at *; omega
  have e1 (h : ¬ s.c < s.b) : f ⟨s.a+1,s.b+1,s.c+2,s.d⟩ = 0 := by
    apply hf
    simp only [ordered]; omega
  have e2 (h : ¬ s.d < s.c) : f ⟨s.a,s.b+1,s.c+1,s.d+2⟩ = 0 := by
    apply hf
    simp only [ordered]; omega
  have e3 (h : ¬ s.d < s.c) : f ⟨s.a+1,s.b+2,s.c,s.d+1⟩ = 0 := by
    apply hf
    simp only [ordered]; omega
  simp only [sigma22, col2, col1, col3, moves, if_pos (And.intro hw ho), if_pos hw,
    if_pos ho, if_pos o12, o13, o14, o23, o24,
    o34, if_pos o123, o124, o134, o234]
  clear o12 o13 o14 o23 o24 o34 o123 o124 o134 o234
  by_cases x : s.b < s.a <;> by_cases y : s.c < s.b <;> by_cases z : s.d < s.c <;>
    simp only [x, y, z, and_self, false_and, true_and, if_true,
      if_false, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Rows.add, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] <;>
    (try have h₁ := e1 y) <;> (try have h₂ := e2 z; have h₃ := e3 z) <;> omega

lemma outside (w k : ℕ) (s : Rows) (h : ¬ ordered s) :
    (sigma22 w)^[k] (pointCoeff w) s = 0 := by
  cases k with
  | zero =>
    have hn : ¬ full w s := by unfold full; unfold ordered at h; omega
    simp [pointCoeff, hn]
  | succ k =>
    rw [Function.iterate_succ_apply']
    simp [sigma22, col2, col3, h]

lemma count_eq (w k : ℕ) (s : Rows) :
    (sigma22 w)^[k] (pointCoeff w) s = (ways w k s : ℤ) := by
  induction k generalizing s with
  | zero =>
    change pointCoeff w s = ((if full w s then 1 else 0 : ℕ) : ℤ)
    simp [pointCoeff, apply_ite]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cancel w _ (outside w k), ways_succ]
    induction moves w s with
    | nil => simp
    | cons t ts h => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, h]

lemma value (n : ℕ) : degree n = (number n : ℤ) := count_eq _ _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma values : [1,2,3,4,5,6,7,8].map number =
    [1,6,145,8806,830622,100317140,14342519633,2325250316950] := by
  decide +kernel

end SquarePaths

open SquarePaths

theorem OMA.solution : type_of% @OMA.S_mo_302535_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R _ D
    unfold degree
    rw [powers D]
    simp [pairing, D.unitClass]
  · intro n
    refine ⟨walkFinite _ _ _, ?_⟩
    rw [card_eq, value]
    rfl
  · have h : degree = (Nat.cast : ℕ → ℤ) ∘ number := funext value
    rw [h, ← List.map_map, values]
    norm_num
