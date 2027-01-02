import OMAReductions.R_mo_486328_R1_H1_R1

/-! Soundness, positivity, and strict ordering of unary polynomial-factorial normal forms. -/

-- Credit: @Qwert-ly
-- Credit: @para1lel
-- Credit: @deetilya

namespace OMA.MO486328H1

open OMA.S_mo_486328

private abbrev PolynomialCode := List (ℕ × List ℕ)

private def encode {α : Type} (f : α → ℕ) : List α → ℕ :=
  List.rec 0 fun a _ r => Nat.pair (f a) r + 1

private def encodeList : List ℕ → ℕ := encode id

private def encodePolynomial : PolynomialCode → ℕ :=
  encode fun t => Nat.pair t.1 (encodeList t.2)

private lemma encode_inj {α : Type} {f : α → ℕ} (hf : f.Injective) : (encode f).Injective := by
  intro l
  induction l with
  | nil => rintro (_ | _) h <;> [rfl; cases h]
  | cons a l ih =>
    rintro (_ | ⟨b, r⟩) h
    · cases h
    · obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      rw [hf h₁, ih h₂]

private lemma encodeList_inj : encodeList.Injective := encode_inj fun _ _ h => h

private lemma lt_encode {α : Type} (f : α → ℕ) {a : α} {l : List α} (h : a ∈ l) :
    f a < encode f l := by
  induction h with
  | head => exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
  | tail _ _ ih => exact Nat.lt_succ_of_le (ih.le.trans (Nat.right_le_pair _ _))

private def evaluateMonomial (atom : ℕ → ℕ → ℕ) (m : List ℕ) (n : ℕ) : ℕ :=
  (m.map (atom n)).prod

private def evaluatePolynomial (atom : ℕ → ℕ → ℕ) (p : PolynomialCode) (n : ℕ) : ℕ :=
  (p.map fun t => t.1 * evaluateMonomial atom t.2 n).sum

private noncomputable def atom (n k : ℕ) : ℕ :=
  if k % 2 = 0 then n else
    (evaluatePolynomial (fun _ a => if _ : a < k then atom n a else 0)
      (Function.invFun encodePolynomial (k / 2)) n).factorial
termination_by k

private lemma atom_even (n i : ℕ) : atom n (2 * i) = n := by
  rw [atom, if_pos (Nat.mul_mod_right 2 i)]

private lemma atom_odd (n : ℕ) (p : PolynomialCode) :
    atom n (2 * encodePolynomial p + 1) = (evaluatePolynomial atom p n).factorial := by
  have hp : encodePolynomial.Injective := encode_inj fun _ _ h =>
    Prod.ext (Nat.pair_eq_pair.mp h).1 (encodeList_inj (Nat.pair_eq_pair.mp h).2)
  rw [atom, if_neg (by omega), show (2 * encodePolynomial p + 1) / 2 = encodePolynomial p by omega,
    Function.leftInverse_invFun hp]
  refine congrArg (fun l : List ℕ => l.sum.factorial) (List.map_congr_left fun t ht => ?_)
  refine congrArg (fun l : List ℕ => t.1 * l.prod) (List.map_congr_left fun a ha => dif_pos ?_)
  have h : a < encodePolynomial p := (lt_encode id ha).trans
    ((Nat.right_le_pair t.1 _).trans_lt (lt_encode (fun t => Nat.pair t.1 (encodeList t.2)) ht))
  omega

private def insM (a : ℕ) : List ℕ → List ℕ :=
  List.rec [a] fun b l ih => if a ≤ b then a :: b :: l else b :: ih

private def mrgM (m₁ m₂ : List ℕ) : List ℕ := m₁.foldl (fun acc a => insM a acc) m₂

private def rawT (t : ℕ × List ℕ) : PolynomialCode → PolynomialCode :=
  List.rec [t] fun b l ih =>
    if encodeList t.2 = encodeList b.2 then (t.1 + b.1, b.2) :: l
    else if encodeList t.2 ≤ encodeList b.2 then t :: b :: l else b :: ih

private def insT (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
  if t.1 = 0 then p else rawT t p

private def addP (p₁ p₂ : PolynomialCode) : PolynomialCode :=
  p₁.foldl (fun acc t => insT t acc) p₂

private def mulMP (t : ℕ × List ℕ) (p : PolynomialCode) : PolynomialCode :=
  p.foldl (fun acc b => insT (t.1 * b.1, mrgM t.2 b.2) acc) []

private def mulP (p₁ p₂ : PolynomialCode) : PolynomialCode :=
  p₁.foldl (fun acc t => addP acc (mulMP t p₂)) []

private def factP (p : PolynomialCode) : PolynomialCode :=
  let c := (p.filter fun t => t.2.isEmpty).foldl (fun acc t => acc + t.1) 0
  let r := p.filter fun t => !t.2.isEmpty
  List.casesOn r [(c.factorial, [])] fun _ _ =>
    Nat.rec [(1, [2 * encodePolynomial r + 1])] (fun k acc => mulP (insT (k + 1, []) r) acc) c

private noncomputable def normalForm : Term → PolynomialCode :=
  Term.rec [] [(1, [])] (fun i => [(1, [2 * i])]) (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP

private lemma rawT_cons (t b : ℕ × List ℕ) (p : PolynomialCode) :
    rawT t (b :: p) =
      if encodeList t.2 = encodeList b.2 then (t.1 + b.1, b.2) :: p
      else if encodeList t.2 ≤ encodeList b.2 then t :: b :: p else b :: rawT t p := rfl

private def Valid (p : PolynomialCode) : Prop :=
  p.Pairwise (fun a b => encodeList a.2 < encodeList b.2) ∧ ∀ a ∈ p, 0 < a.1

private lemma valid_cons {b : ℕ × List ℕ} {p : PolynomialCode} :
    Valid (b :: p) ↔ 0 < b.1 ∧ (∀ x ∈ p, encodeList b.2 < encodeList x.2) ∧ Valid p := by
  simp only [Valid, List.pairwise_cons, List.forall_mem_cons]
  tauto

private lemma valid_single {c : ℕ} (hc : 0 < c) (m : List ℕ) : Valid [(c, m)] := by
  simp [Valid, hc]

private lemma above_rawT {i : ℕ} {t : ℕ × List ℕ} {p : PolynomialCode}
    (ht : i < encodeList t.2) (hp : ∀ x ∈ p, i < encodeList x.2) :
    ∀ x ∈ rawT t p, i < encodeList x.2 := by
  induction p with
  | nil => simpa [rawT]
  | cons b p ih =>
    rw [rawT_cons]
    split_ifs <;> simp_all [-Prod.forall]

private lemma valid_insT (t : ℕ × List ℕ) {p : PolynomialCode} (hp : Valid p) :
    Valid (insT t p) := by
  unfold insT
  split_ifs with h
  · exact hp
  replace h := Nat.pos_of_ne_zero h
  induction p with
  | nil => exact valid_single h t.2
  | cons b p ih =>
    obtain ⟨hb, hl, hv⟩ := valid_cons.mp hp
    rw [rawT_cons]
    split_ifs with he hle
    · exact valid_cons.mpr ⟨Nat.add_pos_left h _, hl, hv⟩
    · have hlt := lt_of_le_of_ne hle he
      exact valid_cons.mpr ⟨h, List.forall_mem_cons.mpr ⟨hlt, fun x hx => hlt.trans (hl x hx)⟩, hp⟩
    · exact valid_cons.mpr ⟨hb, above_rawT (lt_of_not_ge hle) hl, ih hv⟩

private lemma valid_addP (p q : PolynomialCode) (hq : Valid q) : Valid (addP p q) :=
  List.foldlRecOn p _ hq fun _ h t _ => valid_insT t h

private lemma valid_mulMP (t : ℕ × List ℕ) (p : PolynomialCode) : Valid (mulMP t p) :=
  List.foldlRecOn p _ ⟨.nil, nofun⟩ fun _ h _ _ => valid_insT _ h

private lemma valid_mulP (p q : PolynomialCode) : Valid (mulP p q) :=
  List.foldlRecOn p _ ⟨.nil, nofun⟩ fun _ _ _ _ => valid_addP _ _ (valid_mulMP _ _)

section

variable (v : ℕ → ℕ → ℕ) (n : ℕ)

private lemma evalM_cons (a : ℕ) (m : List ℕ) :
    evaluateMonomial v (a :: m) n = v n a * evaluateMonomial v m n := rfl

private lemma eval_insM (a : ℕ) (m : List ℕ) :
    evaluateMonomial v (insM a m) n = v n a * evaluateMonomial v m n := by
  induction m with
  | nil => rfl
  | cons b l ih =>
    change evaluateMonomial v (if a ≤ b then a :: b :: l else b :: insM a l) n = _
    split_ifs
    · rfl
    · rw [evalM_cons, ih, evalM_cons, mul_left_comm]

private lemma eval_mrgM (l m : List ℕ) :
    evaluateMonomial v (mrgM l m) n = evaluateMonomial v l n * evaluateMonomial v m n := by
  unfold mrgM
  induction l generalizing m with
  | nil => exact (one_mul _).symm
  | cons a l ih => rw [List.foldl_cons, ih, eval_insM, evalM_cons, mul_left_comm, mul_assoc]

private lemma eval_cons (t : ℕ × List ℕ) (p : PolynomialCode) :
    evaluatePolynomial v (t :: p) n =
      t.1 * evaluateMonomial v t.2 n + evaluatePolynomial v p n := rfl

private lemma eval_insT (t : ℕ × List ℕ) (p : PolynomialCode) :
    evaluatePolynomial v (insT t p) n =
      t.1 * evaluateMonomial v t.2 n + evaluatePolynomial v p n := by
  unfold insT
  split_ifs with h
  · rw [h, zero_mul, zero_add]
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [rawT_cons]
    split_ifs with he
    · rw [eval_cons, eval_cons, encodeList_inj he, add_mul, add_assoc]
    · rfl
    · rw [eval_cons, ih, eval_cons, add_left_comm]

private lemma fold_eval {α : Type} {op : PolynomialCode → α → PolynomialCode} {g : α → ℕ}
    (h : ∀ b a, evaluatePolynomial v (op b a) n = g a + evaluatePolynomial v b n) (l : List α)
    (b : PolynomialCode) :
    evaluatePolynomial v (l.foldl op b) n = (l.map g).sum + evaluatePolynomial v b n := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [ih, h, add_assoc, add_left_comm]

private lemma eval_addP (p q : PolynomialCode) :
    evaluatePolynomial v (addP p q) n = evaluatePolynomial v p n + evaluatePolynomial v q n :=
  fold_eval v n (fun s t => eval_insT v n t s) p q

private lemma eval_mulMP (t : ℕ × List ℕ) (p : PolynomialCode) :
    evaluatePolynomial v (mulMP t p) n =
      t.1 * evaluateMonomial v t.2 n * evaluatePolynomial v p n :=
  (fold_eval v n
    (g := fun b : ℕ × List ℕ => t.1 * evaluateMonomial v t.2 n * (b.1 * evaluateMonomial v b.2 n))
    (fun s b => by rw [eval_insT, eval_mrgM, mul_mul_mul_comm]) p []).trans
    (List.sum_map_mul_left _ _ _)

private lemma eval_mulP (p q : PolynomialCode) :
    evaluatePolynomial v (mulP p q) n = evaluatePolynomial v p n * evaluatePolynomial v q n :=
  (fold_eval v n
    (g := fun t : ℕ × List ℕ => t.1 * evaluateMonomial v t.2 n * evaluatePolynomial v q n)
    (fun s t => by rw [eval_addP, eval_mulMP, add_comm]) p []).trans (List.sum_map_mul_right _ _ _)

private lemma eval_split (p : PolynomialCode) :
    evaluatePolynomial v p n =
      (p.filter fun t => t.2.isEmpty).foldl (fun s t => s + t.1) 0 +
      evaluatePolynomial v (p.filter fun t => !t.2.isEmpty) n := by
  unfold evaluatePolynomial
  rw [← ((List.filter_append_perm (fun t => t.2.isEmpty) p).map _).sum_nat, List.map_append,
    List.sum_append, ← List.foldl_map, ← List.sum_eq_foldl_nat]
  congr 2
  exact List.map_congr_left fun t ht => by simp_all [evaluateMonomial]

end

private lemma fact_spec (p : PolynomialCode) :
    Valid (factP p) ∧
    ∀ n, evaluatePolynomial atom (factP p) n = (evaluatePolynomial atom p n).factorial := by
  simp only [eval_split atom _ p]
  dsimp only [factP]
  generalize List.foldl _ _ _ = c
  generalize List.filter _ p = r
  cases r with
  | nil =>
    exact ⟨valid_single c.factorial_pos [], fun n => by
      simp [evaluatePolynomial, evaluateMonomial]⟩
  | cons b l =>
    induction c with
    | zero =>
      exact ⟨valid_single one_pos _, fun n => by
        simp [evaluatePolynomial, evaluateMonomial, atom_odd]⟩
    | succ k ih =>
      refine ⟨valid_mulP _ _, fun n => (eval_mulP atom n _ _).trans ?_⟩
      rw [eval_insT, ih.2 n, add_right_comm k 1, Nat.factorial_succ]
      simp [evaluateMonomial, add_right_comm]

private lemma normal_spec (t : Term) :
    Valid (normalForm t) ∧
    ∀ n, evaluatePolynomial atom (normalForm t) n = t.eval (fun _ => n) := by
  induction t with
  | zero => exact ⟨⟨.nil, nofun⟩, fun _ => rfl⟩
  | one => exact ⟨valid_single one_pos [], fun _ => rfl⟩
  | var i =>
    exact ⟨valid_single one_pos _, fun n => by
      simp [normalForm, evaluatePolynomial, evaluateMonomial, atom_even, Term.eval]⟩
  | add l r ihl ihr =>
    exact ⟨valid_addP _ _ ihr.1, fun n =>
      (eval_addP _ _ _ _).trans (congrArg₂ (· + ·) (ihl.2 n) (ihr.2 n))⟩
  | mul l r ihl ihr =>
    exact ⟨valid_mulP _ _, fun n =>
      (eval_mulP _ _ _ _).trans (congrArg₂ (· * ·) (ihl.2 n) (ihr.2 n))⟩
  | factorial t ih =>
    exact ⟨(fact_spec _).1, fun n => ((fact_spec _).2 n).trans (congrArg _ (ih.2 n))⟩

end OMA.MO486328H1

open OMA.MO486328H1 in
theorem OMA.solution : OMA.R_mo_486328_R1_H1_R1.H1 := by
  exact ⟨atom, ⟨atom_even, atom_odd⟩, fun t _ =>
    and_assoc.mp (normal_spec t)⟩
