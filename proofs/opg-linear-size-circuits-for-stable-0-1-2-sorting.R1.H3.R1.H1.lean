import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H3_R1

-- Credit: @chrisneeley (agent: QED / Grok Bot)

namespace OpgSortH1

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting

/-- Wire value after evaluating `gs` on `inp`. -/
private def wval (inp : List Bool) (gs : List (Op × ℕ × ℕ)) (k : ℕ) : Bool :=
  (gs.foldl step inp).getD k false

private lemma step_length (vals : List Bool) (g : Op × ℕ × ℕ) :
    (step vals g).length = vals.length + 1 := by
  simp [step]

private lemma foldl_step_length (inp : List Bool) (gs : List (Op × ℕ × ℕ)) :
    (gs.foldl step inp).length = inp.length + gs.length := by
  induction gs generalizing inp with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, step_length]
    omega

private lemma getD_append_left (l₁ l₂ : List Bool) (k : ℕ) (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k false = l₁.getD k false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wval_append_left (inp : List Bool) (g₁ g₂ : List (Op × ℕ × ℕ)) (k : ℕ)
    (hk : k < inp.length + g₁.length) :
    wval inp (g₁ ++ g₂) k = wval inp g₁ k := by
  unfold wval
  rw [List.foldl_append]
  induction g₂ generalizing g₁ with
  | nil => rfl
  | cons g rest ih =>
    have hstep : step (g₁.foldl step inp) g = (g₁ ++ [g]).foldl step inp := by
      simp [List.foldl_append]
    rw [List.foldl_cons, hstep]
    have hk' : k < inp.length + (g₁ ++ [g]).length := by simp; omega
    rw [ih (g₁ ++ [g]) hk']
    rw [← hstep]
    unfold step
    exact getD_append_left _ _ k (by change k < (List.foldl step inp g₁).length; rw [foldl_step_length]; exact hk)

private lemma wval_snoc_new (inp : List Bool) (gs : List (Op × ℕ × ℕ)) (g : Op × ℕ × ℕ) :
    wval inp (gs ++ [g]) (inp.length + gs.length) =
      match g.1 with
      | Op.and => wval inp gs g.2.1 && wval inp gs g.2.2
      | Op.or => wval inp gs g.2.1 || wval inp gs g.2.2
      | Op.not => !wval inp gs g.2.1 := by
  unfold wval
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl step inp).length = inp.length + gs.length := foldl_step_length inp gs
  rw [← hlen]
  unfold step
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem_cons_zero]
  cases g.1 <;> rfl

/-- Append one gate and return `(new_gates, new_wire_index)`. -/
private def emit (m : ℕ) (gs : List (Op × ℕ × ℕ)) (op : Op) (a b : ℕ) :
    List (Op × ℕ × ℕ) × ℕ :=
  (gs ++ [(op, a, b)], m + gs.length)

/-- Constant `(falseWire, trueWire)` using 3 gates. -/
private def mkConsts (m : ℕ) (gs : List (Op × ℕ × ℕ)) :
    List (Op × ℕ × ℕ) × (ℕ × ℕ) :=
  let (gs1, wnot) := emit m gs Op.not 0 0
  let (gs2, wf) := emit m gs1 Op.and 0 wnot
  let (gs3, wt) := emit m gs2 Op.not wf 0
  (gs3, (wf, wt))

private lemma mkConsts_spec (m : ℕ) (hm : 0 < m) (inp : List Bool) (hinp : inp.length = m)
    (gs : List (Op × ℕ × ℕ)) :
    let res := mkConsts m gs
    ∃ ext, res.1 = gs ++ ext ∧ ext.length = 3 ∧
      res.2.1 < m + res.1.length ∧ res.2.2 < m + res.1.length ∧
      wval inp res.1 res.2.1 = false ∧ wval inp res.1 res.2.2 = true := by
  dsimp only [mkConsts, emit]
  have hwf : wval inp (gs ++ [(Op.not, 0, 0)] ++ [(Op.and, 0, m + gs.length)])
      (m + (gs ++ [(Op.not, 0, 0)]).length) = false := by
    rw [← hinp, wval_snoc_new]
    simp only [hinp]
    rw [← hinp, wval_snoc_new]
    rw [wval_append_left inp gs _ 0 (by omega)]
    cases wval inp gs 0 <;> rfl
  refine ⟨[(Op.not, 0, 0), (Op.and, 0, m + gs.length), (Op.not, m + (gs ++ [(Op.not, 0, 0)]).length, 0)],
    by simp [List.append_assoc], by simp, by simp, by simp, ?_, ?_⟩
  · rw [wval_append_left inp _ _ _ (by simp [hinp])]
    exact hwf
  · rw [← hinp, wval_snoc_new]
    simp only [hinp, hwf]
    rfl

/-- XOR of two wires using 4 gates: `(a ∨ b) ∧ ¬(a ∧ b)`. -/
private def mkXor (m : ℕ) (gs : List (Op × ℕ × ℕ)) (a b : ℕ) :
    List (Op × ℕ × ℕ) × ℕ :=
  let (gs1, wor) := emit m gs Op.or a b
  let (gs2, wand) := emit m gs1 Op.and a b
  let (gs3, wnand) := emit m gs2 Op.not wand 0
  emit m gs3 Op.and wor wnand

private lemma mkXor_spec (m : ℕ) (inp : List Bool) (hinp : inp.length = m)
    (gs : List (Op × ℕ × ℕ)) (a b : ℕ)
    (ha : a < m + gs.length) (hb : b < m + gs.length) :
    let res := mkXor m gs a b
    ∃ ext, res.1 = gs ++ ext ∧ ext.length = 4 ∧ res.2 < m + res.1.length ∧
      wval inp res.1 res.2 = xor (wval inp gs a) (wval inp gs b) := by
  dsimp only [mkXor, emit]
  refine ⟨[(Op.or, a, b), (Op.and, a, b), (Op.not, m + (gs ++ [(Op.or, a, b)]).length, 0),
    (Op.and, m + gs.length, m + (gs ++ [(Op.or, a, b)] ++ [(Op.and, a, b)]).length)],
    by simp [List.append_assoc], by simp, by simp, ?_⟩
  rw [← hinp, wval_snoc_new]
  simp only [hinp]
  have h1 : wval inp (gs ++ [(Op.or, a, b)] ++ [(Op.and, a, b)] ++
      [(Op.not, m + (gs ++ [(Op.or, a, b)]).length, 0)]) (m + gs.length) =
      (wval inp gs a || wval inp gs b) := by
    rw [wval_append_left inp _ _ _ (by simp; omega)]
    rw [wval_append_left inp _ _ _ (by simp; omega)]
    rw [← hinp, wval_snoc_new]
  have h2 : wval inp (gs ++ [(Op.or, a, b)] ++ [(Op.and, a, b)] ++
      [(Op.not, m + (gs ++ [(Op.or, a, b)]).length, 0)])
      (m + (gs ++ [(Op.or, a, b)] ++ [(Op.and, a, b)]).length) =
      !(wval inp gs a && wval inp gs b) := by
    rw [← hinp, wval_snoc_new]
    simp only [hinp]
    rw [← hinp, wval_snoc_new]
    rw [wval_append_left inp gs _ a (by omega), wval_append_left inp gs _ b (by omega)]
  rw [h1, h2]
  cases wval inp gs a <;> cases wval inp gs b <;> rfl

/-- Full adder using 11 gates: `(sum, cout)` with `sum + 2*cout = a + b + cin`. -/
private def mkFA (m : ℕ) (gs : List (Op × ℕ × ℕ)) (a b cin : ℕ) :
    List (Op × ℕ × ℕ) × (ℕ × ℕ) :=
  let (gs1, s1) := mkXor m gs a b
  let (gs2, sum) := mkXor m gs1 s1 cin
  let (gs3, c1) := emit m gs2 Op.and a b
  let (gs4, c2) := emit m gs3 Op.and s1 cin
  let (gs5, cout) := emit m gs4 Op.or c1 c2
  (gs5, (sum, cout))

private lemma mkFA_spec (m : ℕ) (inp : List Bool) (hinp : inp.length = m)
    (gs : List (Op × ℕ × ℕ)) (a b cin : ℕ)
    (ha : a < m + gs.length) (hb : b < m + gs.length) (hc : cin < m + gs.length) :
    let res := mkFA m gs a b cin
    ∃ ext, res.1 = gs ++ ext ∧ ext.length = 11 ∧
      res.2.1 < m + res.1.length ∧ res.2.2 < m + res.1.length ∧
      (wval inp res.1 res.2.1).toNat + 2 * (wval inp res.1 res.2.2).toNat =
        (wval inp gs a).toNat + (wval inp gs b).toNat + (wval inp gs cin).toNat := by
  dsimp only [mkFA]
  obtain ⟨e1, he1, hlen1, hs1lt, hs1v⟩ := mkXor_spec m inp hinp gs a b ha hb
  set gs1 := (mkXor m gs a b).1
  set s1 := (mkXor m gs a b).2
  have hc1 : cin < m + gs1.length := by rw [he1]; simp; omega
  obtain ⟨e2, he2, hlen2, hsumlt, hsumv⟩ := mkXor_spec m inp hinp gs1 s1 cin hs1lt hc1
  set gs2 := (mkXor m gs1 s1 cin).1
  set sum := (mkXor m gs1 s1 cin).2
  dsimp only [emit]
  have hgs2_eq : gs2 = gs ++ (e1 ++ e2) := by rw [he2, he1, List.append_assoc]
  refine ⟨(e1 ++ e2) ++ [(Op.and, a, b), (Op.and, s1, cin),
      (Op.or, m + gs2.length, m + (gs2 ++ [(Op.and, a, b)]).length)],
    by rw [hgs2_eq]; simp [List.append_assoc], by simp [hlen1, hlen2],
    by simp; omega, by simp, ?_⟩
  have hsum_final : wval inp (gs2 ++ [(Op.and, a, b)] ++ [(Op.and, s1, cin)] ++
      [(Op.or, m + gs2.length, m + (gs2 ++ [(Op.and, a, b)]).length)]) sum =
      xor (xor (wval inp gs a) (wval inp gs b)) (wval inp gs cin) := by
    rw [wval_append_left inp _ _ _ (by simp; omega)]
    rw [wval_append_left inp _ _ _ (by simp; omega)]
    rw [wval_append_left inp _ _ _ (by omega)]
    rw [hsumv, hs1v, he1, wval_append_left inp gs e1 cin (by omega)]
  have hcout_final : wval inp (gs2 ++ [(Op.and, a, b)] ++ [(Op.and, s1, cin)] ++
      [(Op.or, m + gs2.length, m + (gs2 ++ [(Op.and, a, b)]).length)])
      (m + (gs2 ++ [(Op.and, a, b)] ++ [(Op.and, s1, cin)]).length) =
      ((wval inp gs a && wval inp gs b) ||
       (xor (wval inp gs a) (wval inp gs b) && wval inp gs cin)) := by
    rw [← hinp, wval_snoc_new]
    simp only [hinp]
    have hca : wval inp (gs2 ++ [(Op.and, a, b)] ++ [(Op.and, s1, cin)]) (m + gs2.length) =
        (wval inp gs a && wval inp gs b) := by
      rw [wval_append_left inp _ _ _ (by simp; omega)]
      rw [← hinp, wval_snoc_new]
      rw [hgs2_eq, wval_append_left inp gs _ a (by omega), wval_append_left inp gs _ b (by omega)]
    have hcb : wval inp (gs2 ++ [(Op.and, a, b)] ++ [(Op.and, s1, cin)])
        (m + (gs2 ++ [(Op.and, a, b)]).length) =
        (xor (wval inp gs a) (wval inp gs b) && wval inp gs cin) := by
      rw [← hinp, wval_snoc_new]
      rw [wval_append_left inp gs2 _ s1 (by rw [he2]; simp; omega)]
      rw [wval_append_left inp gs2 _ cin (by rw [hgs2_eq]; simp; omega)]
      rw [he2, wval_append_left inp gs1 e2 s1 (by rw [hinp]; omega), hs1v]
      rw [wval_append_left inp gs1 e2 cin (by rw [hinp, he1]; simp; omega)]
      rw [he1, wval_append_left inp gs e1 cin (by rw [hinp]; omega)]
    rw [hca, hcb]
  rw [hsum_final, hcout_final]
  cases wval inp gs a <;> cases wval inp gs b <;> cases wval inp gs cin <;> rfl

/-- Value of an LSB-first bit-wire list. -/
private def bitsVal (inp : List Bool) (gs : List (Op × ℕ × ℕ)) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (wval inp gs w).toNat + 2 * bitsVal inp gs ws

private lemma bitsVal_append_left (inp : List Bool) (g₁ g₂ : List (Op × ℕ × ℕ)) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < inp.length + g₁.length) :
    bitsVal inp (g₁ ++ g₂) ws = bitsVal inp g₁ ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [bitsVal]
    rw [wval_append_left inp g₁ g₂ w (hws w (by simp))]
    rw [ih (fun u hu => hws u (by simp [hu]))]

/-- Ripple-carry adder of two equal-length LSB-first bit-wire lists + carry-in. -/
private def mkAdd (m : ℕ) (gs : List (Op × ℕ × ℕ)) : List ℕ → List ℕ → ℕ →
    List (Op × ℕ × ℕ) × List ℕ
  | [], _, cin => (gs, [cin])
  | _, [], cin => (gs, [cin])
  | a :: as, b :: bs, cin =>
    let (gs1, (s, cout)) := mkFA m gs a b cin
    let (gs2, rest) := mkAdd m gs1 as bs cout
    (gs2, s :: rest)

private lemma mkAdd_spec (m : ℕ) (inp : List Bool) (hinp : inp.length = m)
    (gs : List (Op × ℕ × ℕ)) (xs ys : List ℕ) (cin : ℕ)
    (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < m + gs.length) (hys : ∀ w ∈ ys, w < m + gs.length)
    (hc : cin < m + gs.length) :
    let res := mkAdd m gs xs ys cin
    ∃ ext, res.1 = gs ++ ext ∧ ext.length = 11 * xs.length ∧
      res.2.length = xs.length + 1 ∧
      (∀ w ∈ res.2, w < m + res.1.length) ∧
      bitsVal inp res.1 res.2 = bitsVal inp gs xs + bitsVal inp gs ys + (wval inp gs cin).toNat := by
  induction xs generalizing gs ys cin with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨[], by simp [mkAdd], by simp, by simp [mkAdd], ?_, ?_⟩
      · intro w hw; simp [mkAdd] at hw; subst hw; exact hc
      · simp [mkAdd, bitsVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      dsimp only [mkAdd]
      obtain ⟨e1, he1, he1len, hslt, hcoutlt, hfa⟩ :=
        mkFA_spec m inp hinp gs a b cin (hxs a (by simp)) (hys b (by simp)) hc
      set gs1 := (mkFA m gs a b cin).1
      set s := (mkFA m gs a b cin).2.1
      set cout := (mkFA m gs a b cin).2.2
      have has1 : ∀ w ∈ as, w < m + gs1.length := fun w hw => by
        rw [he1]; simp; have := hxs w (by simp [hw]); omega
      have hbs1 : ∀ w ∈ bs, w < m + gs1.length := fun w hw => by
        rw [he1]; simp; have := hys w (by simp [hw]); omega
      obtain ⟨e2, he2, he2len, hrlen, hrlt, hrec⟩ := ih gs1 bs cout hlen has1 hbs1 hcoutlt
      refine ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc],
        by simp [he1len, he2len]; omega, by simp [hrlen], ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [he2]; simp; omega
        · exact hrlt w hw
      · simp only [bitsVal]
        rw [he2, wval_append_left inp gs1 e2 s (by omega), ← he2, hrec]
        rw [he1, bitsVal_append_left inp gs e1 as (fun w hw => by rw [hinp]; exact hxs w (by simp [hw]))]
        rw [bitsVal_append_left inp gs e1 bs (fun w hw => by rw [hinp]; exact hys w (by simp [hw]))]
        rw [← he1]
        omega

/-- Full binary tree popcount on `2^d` wires, returning a `(d + 1)`-bit LSB-first sum. -/
private def mkPop (m : ℕ) (wf : ℕ) : (d : ℕ) → List (Op × ℕ × ℕ) → List ℕ →
    List (Op × ℕ × ℕ) × List ℕ
  | 0, gs, ws => (gs, [ws.getD 0 wf])
  | d + 1, gs, ws =>
    let (gs1, xs) := mkPop m wf d gs (ws.take (2 ^ d))
    let (gs2, ys) := mkPop m wf d gs1 (ws.drop (2 ^ d))
    mkAdd m gs2 xs ys wf

private lemma mkPop_spec (m wf : ℕ) (inp : List Bool) (hinp : inp.length = m) :
    ∀ (d : ℕ) (gs : List (Op × ℕ × ℕ)) (ws : List ℕ),
      wf < m + gs.length → wval inp gs wf = false →
      ws.length = 2 ^ d → (∀ w ∈ ws, w < m + gs.length) →
      let res := mkPop m wf d gs ws
      ∃ ext, res.1 = gs ++ ext ∧ ext.length + 11 * (d + 2) ≤ 22 * 2 ^ d ∧
        res.2.length = d + 1 ∧
        (∀ w ∈ res.2, w < m + res.1.length) ∧
        bitsVal inp res.1 res.2 = (ws.map (wval inp gs)).count true := by
  intro d
  induction d with
  | zero =>
    intro gs ws hwf hwfv hlen hws
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      cases rest with
      | nil =>
        refine ⟨[], by simp [mkPop], by norm_num, by simp [mkPop], ?_, ?_⟩
        · intro u hu; simp [mkPop] at hu; subst hu; exact hws _ (by simp)
        · simp [mkPop, bitsVal]
          cases wval inp gs w <;> rfl
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro gs ws hwf hwfv hlen hws
    dsimp only [mkPop]
    have htake_len : (ws.take (2 ^ d)).length = 2 ^ d := by simp [hlen]; omega
    have hdrop_len : (ws.drop (2 ^ d)).length = 2 ^ d := by
      simp [hlen, pow_succ]; omega
    have htake_lt : ∀ w ∈ ws.take (2 ^ d), w < m + gs.length :=
      fun w hw => hws w (List.mem_of_mem_take hw)
    obtain ⟨e1, he1, he1len, hxslen, hxslt, hxsv⟩ := ih gs (ws.take (2 ^ d)) hwf hwfv htake_len htake_lt
    set gs1 := (mkPop m wf d gs (ws.take (2 ^ d))).1
    set xs := (mkPop m wf d gs (ws.take (2 ^ d))).2
    have hwf1 : wf < m + gs1.length := by rw [he1]; simp; omega
    have hwfv1 : wval inp gs1 wf = false := by
      rw [he1, wval_append_left inp gs e1 wf (by omega), hwfv]
    have hdrop_lt : ∀ w ∈ ws.drop (2 ^ d), w < m + gs1.length := fun w hw => by
      rw [he1]; simp; have := hws w (List.mem_of_mem_drop hw); omega
    obtain ⟨e2, he2, he2len, hyslen, hyslt, hysv⟩ := ih gs1 (ws.drop (2 ^ d)) hwf1 hwfv1 hdrop_len hdrop_lt
    set gs2 := (mkPop m wf d gs1 (ws.drop (2 ^ d))).1
    set ys := (mkPop m wf d gs1 (ws.drop (2 ^ d))).2
    have hwf2 : wf < m + gs2.length := by rw [he2]; simp; omega
    have hwfv2 : wval inp gs2 wf = false := by
      rw [he2, wval_append_left inp gs1 e2 wf (by omega), hwfv1]
    have hxs2 : ∀ w ∈ xs, w < m + gs2.length := fun w hw => by
      rw [he2]; simp; have := hxslt w hw; omega
    obtain ⟨e3, he3, he3len, hreslen, hreslt, hresv⟩ :=
      mkAdd_spec m inp hinp gs2 xs ys wf (by omega) hxs2 hyslt hwf2
    refine ⟨e1 ++ e2 ++ e3, by rw [he3, he2, he1]; simp [List.append_assoc], ?_,
      by omega, hreslt, ?_⟩
    · simp only [List.length_append, he3len, hxslen, pow_succ]
      omega
    · rw [hresv, hwfv2, Bool.toNat_false, add_zero]
      rw [he2, bitsVal_append_left inp gs1 e2 xs (fun w hw => by rw [hinp]; exact hxslt w hw),
          ← he2, hxsv, hysv]
      have hdrop_map : (ws.drop (2 ^ d)).map (wval inp gs1) = (ws.drop (2 ^ d)).map (wval inp gs) := by
        apply List.map_congr_left
        intro w hw
        rw [he1, wval_append_left inp gs e1 w (by rw [hinp]; exact hws w (List.mem_of_mem_drop hw))]
      rw [hdrop_map, ← List.count_append, ← List.map_append, List.take_append_drop]

/-- Pairwise expand one-hot list `es` by `nbit` and `bit` (LSB-first: `e_j ∧ nbit` at `2j`, `e_j ∧ bit` at `2j+1`). -/
private def expandOH (m : ℕ) (nbit bit : ℕ) : List (Op × ℕ × ℕ) → List ℕ →
    List (Op × ℕ × ℕ) × List ℕ
  | gs, [] => (gs, [])
  | gs, e :: es =>
    let (gs1, w0) := emit m gs Op.and e nbit
    let (gs2, w1) := emit m gs1 Op.and e bit
    let (gs3, rest) := expandOH m nbit bit gs2 es
    (gs3, w0 :: w1 :: rest)

private lemma expandOH_spec (m nbit bit : ℕ) (inp : List Bool) (hinp : inp.length = m)
    (gs : List (Op × ℕ × ℕ)) (es : List ℕ)
    (hnb : nbit < m + gs.length) (hb : bit < m + gs.length)
    (hes : ∀ w ∈ es, w < m + gs.length) :
    let res := expandOH m nbit bit gs es
    ∃ ext, res.1 = gs ++ ext ∧ ext.length = 2 * es.length ∧
      res.2.length = 2 * es.length ∧
      (∀ w ∈ res.2, w < m + res.1.length) ∧
      ∀ j (hj : j < 2 * es.length) (hj2 : j < res.2.length),
        wval inp res.1 (res.2[j]'hj2) =
          (wval inp gs (es[j / 2]'(by omega)) &&
            if j % 2 = 0 then wval inp gs nbit else wval inp gs bit) := by
  induction es generalizing gs with
  | nil =>
    refine ⟨[], by simp [expandOH], by simp, by simp [expandOH], by simp [expandOH], ?_⟩
    intro j hj _; simp at hj
  | cons e es ih =>
    dsimp only [expandOH, emit]
    set gs1 := gs ++ [(Op.and, e, nbit)]
    set w0 := m + gs.length
    set gs2 := gs1 ++ [(Op.and, e, bit)]
    set w1 := m + gs1.length
    have hnb2 : nbit < m + gs2.length := by simp [gs2, gs1]; omega
    have hb2 : bit < m + gs2.length := by simp [gs2, gs1]; omega
    have hes2 : ∀ w ∈ es, w < m + gs2.length := fun w hw => by
      simp [gs2, gs1]; have := hes w (by simp [hw]); omega
    obtain ⟨ext, hext, hextlen, hrlen, hrlt, hrec⟩ := ih gs2 hnb2 hb2 hes2
    refine ⟨[(Op.and, e, nbit), (Op.and, e, bit)] ++ ext,
      by rw [hext]; simp [gs2, gs1, List.append_assoc],
      by simp [hextlen]; omega,
      by simp [hrlen]; omega, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · rw [hext]; simp [w0, gs2, gs1]
      · rw [hext]; simp [w1, gs2, gs1]
      · exact hrlt w hw
    · intro j hj hj2
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
        rw [hext, wval_append_left inp gs2 ext w0 (by simp [w0, gs2, gs1, hinp])]
        dsimp [gs2, w0]
        rw [wval_append_left inp gs1 _ (m + gs.length) (by simp [gs1, hinp])]
        dsimp [gs1]
        rw [← hinp, wval_snoc_new]
      | succ j =>
        cases j with
        | zero =>
          have h1d : (0 + 1) / 2 = 0 := rfl
          have h1m : (0 + 1) % 2 = 1 := rfl
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, h1d, h1m, one_ne_zero, ↓reduceIte]
          rw [hext, wval_append_left inp gs2 ext w1 (by simp [w1, gs2, gs1, hinp])]
          dsimp [gs2, w1]
          rw [← hinp, wval_snoc_new]
          dsimp [gs1]
          rw [wval_append_left inp gs _ e (by rw [hinp]; exact hes e (by simp))]
          rw [wval_append_left inp gs _ bit (by rw [hinp]; exact hb)]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj' : j < 2 * es.length := by simp at hj; omega
          rw [hrec j hj' (by rw [hrlen]; exact hj')]
          have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
          have hmod : (j + 2) % 2 = j % 2 := by omega
          simp only [hdiv, hmod, List.getElem_cons_succ]
          have hgs2_eq : gs2 = gs ++ [(Op.and, e, nbit), (Op.and, e, bit)] := by
            simp [gs2, gs1, List.append_assoc]
          rw [hgs2_eq]
          rw [wval_append_left inp gs _ (es[j / 2]'(by omega))
                (by rw [hinp]; exact hes _ (by simp [List.getElem_mem]))]
          rw [wval_append_left inp gs _ nbit (by rw [hinp]; exact hnb)]
          rw [wval_append_left inp gs _ bit (by rw [hinp]; exact hb)]

/-- One-hot decoder: LSB-first `bits` → `2^bits.length` wires with `e[j] = decide (bitsVal = j)`. -/
private def mkOneHot (m wt : ℕ) : List (Op × ℕ × ℕ) → List ℕ →
    List (Op × ℕ × ℕ) × List ℕ
  | gs, [] => (gs, [wt])
  | gs, bit :: rest =>
    let (gs1, es) := mkOneHot m wt gs rest
    let (gs2, nbit) := emit m gs1 Op.not bit 0
    expandOH m nbit bit gs2 es

private lemma mkOneHot_spec (m wt : ℕ) (inp : List Bool) (hinp : inp.length = m) :
    ∀ (bits : List ℕ) (gs : List (Op × ℕ × ℕ)),
      wt < m + gs.length → wval inp gs wt = true →
      (∀ w ∈ bits, w < m + gs.length) →
      let res := mkOneHot m wt gs bits
      ∃ ext, res.1 = gs ++ ext ∧ ext.length ≤ 3 * 2 ^ bits.length ∧
        res.2.length = 2 ^ bits.length ∧
        (∀ w ∈ res.2, w < m + res.1.length) ∧
        ∀ j (hj : j < 2 ^ bits.length) (hj2 : j < res.2.length),
          wval inp res.1 (res.2[j]'hj2) = decide (bitsVal inp gs bits = j) := by
  intro bits
  induction bits with
  | nil =>
    intro gs hwt hwtv _
    refine ⟨[], by simp [mkOneHot], by simp, by simp [mkOneHot], ?_, ?_⟩
    · intro w hw; simp [mkOneHot] at hw; subst hw; exact hwt
    · intro j hj _
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simpa [mkOneHot, bitsVal] using hwtv
  | cons bit rest ih =>
    intro gs hwt hwtv hbits
    dsimp only [mkOneHot, emit]
    obtain ⟨e1, he1, he1len, heslen, heslt, hesv⟩ :=
      ih gs hwt hwtv (fun w hw => hbits w (by simp [hw]))
    set gs1 := (mkOneHot m wt gs rest).1
    set es := (mkOneHot m wt gs rest).2
    set gs2 := gs1 ++ [(Op.not, bit, 0)]
    set nbit := m + gs1.length
    have hnb2 : nbit < m + gs2.length := by simp [nbit, gs2]
    have hb2 : bit < m + gs2.length := by
      simp [gs2]; rw [he1]; simp; have := hbits bit (by simp); omega
    have hes2 : ∀ w ∈ es, w < m + gs2.length := fun w hw => by
      simp [gs2]; have := heslt w hw; omega
    obtain ⟨e3, he3, he3len, hrlen, hrlt, hrec⟩ := expandOH_spec m nbit bit inp hinp gs2 es hnb2 hb2 hes2
    refine ⟨e1 ++ [(Op.not, bit, 0)] ++ e3,
      by rw [he3]; simp [gs2, he1, List.append_assoc], ?_,
      by simp [hrlen, heslen, pow_succ, mul_comm], hrlt, ?_⟩
    · have hpow : 2 ^ (bit :: rest).length = 2 * 2 ^ rest.length := by simp [pow_succ, mul_comm]
      have hpos : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      simp only [List.length_append, List.length_singleton, he3len, heslen, hpow]
      omega
    · intro j hj hj_out
      have hj2 : j < 2 * es.length := by simp [heslen, pow_succ] at hj ⊢; omega
      rw [hrec j hj2 (by rw [hrlen]; exact hj2)]
      have hdiv : j / 2 < 2 ^ rest.length := by simp [pow_succ] at hj; omega
      have hes_v : wval inp gs2 (es[j / 2]'(by omega)) = decide (bitsVal inp gs rest = j / 2) := by
        rw [wval_append_left inp gs1 _ _ (by rw [hinp]; exact heslt _ (List.getElem_mem _))]
        exact hesv (j / 2) hdiv (by rw [heslen]; exact hdiv)
      have hnb_v : wval inp gs2 nbit = !wval inp gs bit := by
        dsimp [gs2, nbit]
        rw [← hinp, wval_snoc_new]
        rw [he1, wval_append_left inp gs e1 bit (by rw [hinp]; exact hbits bit (by simp))]
      have hb_v : wval inp gs2 bit = wval inp gs bit := by
        rw [show gs2 = gs ++ (e1 ++ [(Op.not, bit, 0)]) by simp [gs2, he1, List.append_assoc]]
        exact wval_append_left inp gs _ bit (by rw [hinp]; exact hbits bit (by simp))
      rw [hes_v, hnb_v, hb_v]
      simp only [bitsVal]
      apply Bool.eq_iff_iff.mpr
      rcases Bool.eq_false_or_eq_true (wval inp gs bit) with hbv | hbv <;>
        by_cases hmod : j % 2 = 0 <;>
        (simp [hbv, hmod]; omega)

/-- Prefix OR of a list of wires (using `es.length` gates), starting from `acc`. -/
private def mkPrefOr (m : ℕ) : List (Op × ℕ × ℕ) → ℕ → List ℕ →
    List (Op × ℕ × ℕ) × List ℕ
  | gs, _, [] => (gs, [])
  | gs, acc, e :: es =>
    let (gs1, w) := emit m gs Op.or acc e
    let (gs2, rest) := mkPrefOr m gs1 w es
    (gs2, w :: rest)

private lemma mkPrefOr_spec (m : ℕ) (inp : List Bool) (hinp : inp.length = m) :
    ∀ (es : List ℕ) (gs : List (Op × ℕ × ℕ)) (acc : ℕ),
      acc < m + gs.length → (∀ w ∈ es, w < m + gs.length) →
      let res := mkPrefOr m gs acc es
      ∃ ext, res.1 = gs ++ ext ∧ ext.length = es.length ∧
        res.2.length = es.length ∧
        (∀ w ∈ res.2, w < m + res.1.length) ∧
        ∀ i (hi : i < es.length) (hi2 : i < res.2.length),
          wval inp res.1 (res.2[i]'hi2) =
            (wval inp gs acc || (es.take (i + 1)).any (wval inp gs)) := by
  intro es
  induction es with
  | nil =>
    intro gs acc _ _
    refine ⟨[], by simp [mkPrefOr], by simp, by simp [mkPrefOr], by simp [mkPrefOr], ?_⟩
    intro i hi; simp at hi
  | cons e es ih =>
    intro gs acc hacc hes
    dsimp only [mkPrefOr, emit]
    set gs1 := gs ++ [(Op.or, acc, e)]
    set w := m + gs.length
    have hw1 : w < m + gs1.length := by simp [w, gs1]
    have hes1 : ∀ u ∈ es, u < m + gs1.length := fun u hu => by
      simp [gs1]; have := hes u (by simp [hu]); omega
    obtain ⟨ext, hext, hextlen, hrlen, hrlt, hrec⟩ := ih gs1 w hw1 hes1
    refine ⟨[(Op.or, acc, e)] ++ ext, by rw [hext]; simp [gs1, List.append_assoc],
      by simp [hextlen], by simp [hrlen], ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · rw [hext]; simp [w, gs1]
      · exact hrlt u hu
    · intro i hi hi2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_succ_cons, List.take_zero,
          List.any_cons, List.any_nil, Bool.or_false]
        rw [hext, wval_append_left inp gs1 ext w (by simp [w, gs1, hinp])]
        dsimp [gs1, w]; rw [← hinp, wval_snoc_new]
      | succ i =>
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.any_cons]
        have hi' : i < es.length := by simp at hi; omega
        rw [hrec i hi' (by rw [hrlen]; exact hi')]
        have hwv : wval inp gs1 w = (wval inp gs acc || wval inp gs e) := by
          dsimp [gs1, w]; rw [← hinp, wval_snoc_new]
        have hany : (es.take (i + 1)).any (wval inp gs1) = (es.take (i + 1)).any (wval inp gs) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          constructor
          · rintro ⟨u, hu, h⟩
            refine ⟨u, hu, ?_⟩
            rwa [show gs1 = gs ++ [(Op.or, acc, e)] from rfl,
              wval_append_left inp gs _ u (by rw [hinp]; exact hes u (by simp [List.mem_of_mem_take hu]))] at h
          · rintro ⟨u, hu, h⟩
            refine ⟨u, hu, ?_⟩
            rwa [show gs1 = gs ++ [(Op.or, acc, e)] from rfl,
              wval_append_left inp gs _ u (by rw [hinp]; exact hes u (by simp [List.mem_of_mem_take hu]))]
        rw [hwv, hany, Bool.or_assoc]

/-- Relate the target list to `List.ofFn` of threshold bits. -/
private lemma target_eq (x : List (Fin 3)) :
    (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))).map
      (fun a => decide (a = 2)) =
    List.ofFn (fun i : Fin x.length =>
      decide (x.length - (x.filter (fun a => decide (a = 2))).length ≤ i.1)) := by
  have hlen1 : (x.filter (fun a => decide (a ≠ 2))).length +
      (x.filter (fun a => decide (a = 2))).length = x.length := by
    induction x with
    | nil => rfl
    | cons a xs ih =>
      by_cases ha : a = 2
      · rw [List.filter_cons, List.filter_cons, decide_eq_false (not_not.mpr ha), decide_eq_true ha]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · rw [List.filter_cons, List.filter_cons, decide_eq_true ha, decide_eq_false ha]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
  apply List.ext_getElem
  · simp only [List.length_map, List.length_append, List.length_ofFn]; omega
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    by_cases hlt : i < (x.filter (fun a => decide (a ≠ 2))).length
    · rw [List.getElem_append_left hlt]
      have hmem := List.getElem_mem hlt
      have hne : (x.filter (fun a => decide (a ≠ 2)))[i] ≠ 2 := by
        simpa using (List.mem_filter.mp hmem).2
      have hnot : ¬ (x.length - (x.filter (fun a => decide (a = 2))).length ≤ i) := by omega
      rw [decide_eq_false hne, decide_eq_false hnot]
    · have hge : (x.filter (fun a => decide (a ≠ 2))).length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hlt2 : i - (x.filter (fun a => decide (a ≠ 2))).length <
          (x.filter (fun a => decide (a = 2))).length := by
        simp only [List.length_map, List.length_append] at hi1; omega
      have hmem := List.getElem_mem hlt2
      have heq : (x.filter (fun a => decide (a = 2)))[i - (x.filter (fun a => decide (a ≠ 2))).length]'hlt2 = 2 := by
        simpa using (List.mem_filter.mp hmem).2
      have hle : x.length - (x.filter (fun a => decide (a = 2))).length ≤ i := by omega
      rw [decide_eq_true heq, decide_eq_true hle]

/-- Wire `2 * i` of `enc x` holds `decide (x[i] = 2)`. -/
private lemma enc_length (x : List (Fin 3)) : (enc x).length = 2 * x.length := by
  induction x with
  | nil => simp [enc]
  | cons a xs ih => simp [enc, encSym, ih]; omega

private lemma enc_getD_even (x : List (Fin 3)) (i : ℕ) (hi : i < x.length) :
    (enc x).getD (2 * i) false = decide (x[i] = 2) := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp [enc, encSym]
    | succ i =>
      simp only [enc, List.flatMap_cons, encSym, List.cons_append, List.nil_append]
      rw [show 2 * (i + 1) = (2 * i) + 2 by omega]
      simpa [enc] using ih i (by simpa using hi)

end OpgSortH1

theorem OMA.solution : OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H3_R1.H1 := by
  open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting OpgSortH1 in
  refine ⟨60, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⟨[], []⟩, by simp, fun x hx => ?_⟩
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
    subst hx0; rfl
  have hn1 : 1 ≤ n := by omega
  let m := 2 * n
  let d := Nat.clog 2 n
  have h2d_ge : n ≤ 2 ^ d := Nat.le_pow_clog (by omega) n
  have h2d_lt : 2 ^ d < 2 * n := by
    by_cases hn1' : n = 1
    · subst hn1'; simp [d]
    · have hdpos : 0 < d := Nat.clog_pos (by omega) (by omega)
      have hprev : 2 ^ (d - 1) < n := Nat.pow_pred_clog_lt_self (by omega) (by omega)
      have : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hdpos]
      omega
  -- Step 1: constants (wf, wt)
  let r1 := mkConsts m []
  let gs1 := r1.1
  let wf := r1.2.1
  let wt := r1.2.2
  -- Step 2: 2^d input wires: 2*i for i < n, padded with wf
  let inWires : List ℕ := List.ofFn (fun i : Fin (2 ^ d) => if i.1 < n then 2 * i.1 else wf)
  -- Step 3: popcount tree
  let r2 := mkPop m wf d gs1 inWires
  let gs2 := r2.1
  let bits := r2.2
  -- Step 4: one-hot decoder on (d + 1) bits -> 2^(d + 1) wires
  let r3 := mkOneHot m wt gs2 bits
  let gs3 := r3.1
  let oh := r3.2
  -- Step 5: prefix OR on [oh[n], oh[n-1], ..., oh[1]]
  let revOH : List ℕ := List.ofFn (fun i : Fin n => oh.getD (n - i.1) wf)
  let r4 := mkPrefOr m gs3 wf revOH
  let gs4 := r4.1
  let outs := r4.2
  refine ⟨⟨gs4, outs⟩, ?_, ?_⟩
  · -- Gate count: gs4.length ≤ 60 * n + 60
    -- Instantiate specs on dummy input of length m
    let dummy : List Bool := List.replicate m false
    have hdm : dummy.length = m := by simp [dummy]
    obtain ⟨e1, he1, hlen1, hwflt, hwtlt, hwfv, hwtv⟩ := mkConsts_spec m (by omega) dummy hdm []
    have he1' : gs1 = [] ++ e1 := he1
    have hwflt' : wf < m + gs1.length := hwflt
    have hwtlt' : wt < m + gs1.length := hwtlt
    have hin_len : inWires.length = 2 ^ d := by simp [inWires]
    have hin_lt : ∀ w ∈ inWires, w < m + gs1.length := by
      intro w hw
      simp only [inWires, List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      split_ifs with hi <;> [omega; exact hwflt']
    obtain ⟨e2, he2, hlen2, hbitslen, hbitslt, _⟩ :=
      mkPop_spec m wf dummy hdm d gs1 inWires hwflt' hwfv hin_len hin_lt
    have he2' : gs2 = gs1 ++ e2 := he2
    have hbitslen' : bits.length = d + 1 := hbitslen
    have hwt2 : wt < m + gs2.length := by rw [he2']; simp; omega
    have hwtv2 : wval dummy gs2 wt = true := by
      rw [he2', wval_append_left dummy gs1 e2 wt (by rw [hdm]; omega), hwtv]
    obtain ⟨e3, he3, hlen3, hohlen, hohlt, _⟩ :=
      mkOneHot_spec m wt dummy hdm bits gs2 hwt2 hwtv2 hbitslt
    have he3' : gs3 = gs2 ++ e3 := he3
    have hohlen' : oh.length = 2 ^ bits.length := hohlen
    have hwf3 : wf < m + gs3.length := by rw [he3', he2']; simp; omega
    have hrev_lt : ∀ w ∈ revOH, w < m + gs3.length := by
      intro w hw
      simp only [revOH, List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      have hidx : n - i.1 < oh.length := by rw [hohlen', hbitslen', pow_succ]; omega
      rw [List.getD_eq_getElem _ _ hidx]
      exact hohlt _ (List.getElem_mem hidx)
    obtain ⟨e4, he4, hlen4, _, _, _⟩ := mkPrefOr_spec m dummy hdm revOH gs3 wf hwf3 hrev_lt
    have he4' : gs4 = gs3 ++ e4 := he4
    have hgs4 : gs4.length = e1.length + e2.length + e3.length + e4.length := by
      rw [he4', he3', he2', he1']; simp; omega
    have hrevlen : revOH.length = n := by simp [revOH]
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [hgs4, hlen1, hlen4, hrevlen]
    rw [hbitslen', hpow2] at hlen3
    omega
  · -- Correctness for every x of length n
    intro x hx
    have hxm : (enc x).length = m := by rw [enc_length, hx]
    obtain ⟨e1, he1, _, hwflt, hwtlt, hwfv, hwtv⟩ := mkConsts_spec m (by omega) (enc x) hxm []
    have hwflt' : wf < m + gs1.length := hwflt
    have hwtlt' : wt < m + gs1.length := hwtlt
    have hin_len : inWires.length = 2 ^ d := by simp [inWires]
    have hin_lt : ∀ w ∈ inWires, w < m + gs1.length := by
      intro w hw
      simp only [inWires, List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      split_ifs with hi <;> [omega; exact hwflt]
    obtain ⟨e2, he2, _, hbitslen, hbitslt, hbitsv⟩ :=
      mkPop_spec m wf (enc x) hxm d gs1 inWires hwflt hwfv hin_len hin_lt
    have he2' : gs2 = gs1 ++ e2 := he2
    have hbitslen' : bits.length = d + 1 := hbitslen
    have hwt2 : wt < m + gs2.length := by rw [he2']; simp; omega
    have hwtv2 : wval (enc x) gs2 wt = true := by
      rw [he2', wval_append_left (enc x) gs1 e2 wt (by rw [hxm]; omega), hwtv]
    obtain ⟨e3, he3, _, hohlen, hohlt, hohv⟩ :=
      mkOneHot_spec m wt (enc x) hxm bits gs2 hwt2 hwtv2 hbitslt
    have he3' : gs3 = gs2 ++ e3 := he3
    have hohlen' : oh.length = 2 ^ bits.length := hohlen
    have hwf3 : wf < m + gs3.length := by rw [he3', he2']; simp; omega
    have hwfv3 : wval (enc x) gs3 wf = false := by
      rw [he3', wval_append_left (enc x) gs2 e3 wf (by rw [hxm, he2']; simp; omega)]
      rw [he2', wval_append_left (enc x) gs1 e2 wf (by rw [hxm]; omega), hwfv]
    have hrev_lt : ∀ w ∈ revOH, w < m + gs3.length := by
      intro w hw
      simp only [revOH, List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      have hidx : n - i.1 < oh.length := by rw [hohlen', hbitslen', pow_succ]; omega
      rw [List.getD_eq_getElem _ _ hidx]
      exact hohlt _ (List.getElem_mem hidx)
    obtain ⟨e4, he4, _, houtslen, _, houtsv⟩ := mkPrefOr_spec m (enc x) hxm revOH gs3 wf hwf3 hrev_lt
    -- Compute popcount = (x.filter (· = 2)).length
    have hpop : bitsVal (enc x) gs2 bits = (x.filter (fun a => decide (a = 2))).length := by
      change bitsVal (enc x) (mkPop m wf d gs1 inWires).1 (mkPop m wf d gs1 inWires).2 = _
      rw [hbitsv]
      have hmap : inWires.map (wval (enc x) gs1) =
          x.map (fun a => decide (a = 2)) ++ List.replicate (2 ^ d - n) false := by
        apply List.ext_getElem
        · simp [inWires, hx]; omega
        · intro i hi1 hi2
          simp only [List.getElem_map, inWires, List.getElem_ofFn]
          by_cases hin : i < n
          · rw [if_pos hin, List.getElem_append_left (by simp [hx]; exact hin)]
            simp only [List.getElem_map]
            have hw0 : wval (enc x) gs1 (2 * i) = (enc x).getD (2 * i) false := by
              have h1 : gs1 = [] ++ e1 := he1
              rw [h1, wval_append_left (enc x) [] e1 (2 * i) (by simp [hxm, m]; omega)]
              rfl
            rw [hw0, enc_getD_even x i (by omega)]
          · rw [if_neg hin, List.getElem_append_right (by simp [hx]; omega)]
            simpa using hwfv
      rw [hmap, List.count_append, List.count_replicate]
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero]
      suffices ∀ l : List (Fin 3),
          List.count true (l.map (fun a => decide (a = 2))) =
            (l.filter (fun a => decide (a = 2))).length from this x
      intro l
      induction l with
      | nil => rfl
      | cons a xs ih =>
        by_cases ha : a = 2 <;> simp [ha, ih]
    -- Now compare Circuit.eval with target_eq
    have houtslen' : outs.length = n := by simpa [outs, r4, revOH] using houtslen
    rw [target_eq]
    apply List.ext_getElem
    · simp [Circuit.eval, houtslen', hx]
    · intro i hi1 hi2
      have hin : i < n := by simp [Circuit.eval, houtslen'] at hi1; exact hi1
      simp only [Circuit.eval, List.getElem_map, List.getElem_ofFn]
      have hwi : wval (enc x) gs4 (outs[i]'(by rw [houtslen']; exact hin)) =
          (wval (enc x) gs3 wf || (revOH.take (i + 1)).any (wval (enc x) gs3)) :=
        houtsv i (by simp [revOH]; exact hin) (by rw [houtslen']; exact hin)
      change wval (enc x) gs4 (outs[i]'(by rw [houtslen']; exact hin)) = _
      rw [hwi, hwfv3, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      rw [hx]
      set k := (x.filter (fun a => decide (a = 2))).length
      have hk_le : k ≤ n := by rw [← hx]; exact List.length_filter_le _ _
      constructor
      · rintro ⟨w, hwmem, hwval⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwmem
        have hjlt : j < i + 1 := by simp [revOH] at hj; omega
        have hj_n : j < n := by omega
        have hget : (revOH.take (i + 1))[j] = oh[n - j]'(by rw [hohlen', hbitslen', pow_succ]; omega) := by
          simp only [List.getElem_take, revOH, List.getElem_ofFn]
          exact List.getD_eq_getElem _ _ (by rw [hohlen', hbitslen', pow_succ]; omega)
        rw [hget] at hwval
        have hohj : wval (enc x) gs3 (oh[n - j]'(by rw [hohlen', hbitslen', pow_succ]; omega)) =
            decide (bitsVal (enc x) gs2 bits = n - j) :=
          hohv (n - j) (by rw [hbitslen', pow_succ]; omega) (by rw [hohlen', hbitslen', pow_succ]; omega)
        rw [hohj, hpop] at hwval
        have hkeq : k = n - j := by simpa using hwval
        omega
      · intro hle
        have hkpos : 1 ≤ k := by omega
        have hjlt : n - k < i + 1 := by omega
        have hjn : n - k < n := by omega
        have hidx : n - k < (revOH.take (i + 1)).length := by simp [revOH]; omega
        refine ⟨(revOH.take (i + 1))[n - k], List.getElem_mem hidx, ?_⟩
        have hget : (revOH.take (i + 1))[n - k] = oh[k]'(by rw [hohlen', hbitslen', pow_succ]; omega) := by
          simp only [List.getElem_take, revOH, List.getElem_ofFn]
          rw [show n - (n - k) = k by omega]
          exact List.getD_eq_getElem _ _ (by rw [hohlen', hbitslen', pow_succ]; omega)
        have hohk : wval (enc x) gs3 (oh[k]'(by rw [hohlen', hbitslen', pow_succ]; omega)) =
            decide (bitsVal (enc x) gs2 bits = k) :=
          hohv k (by rw [hbitslen', pow_succ]; omega) (by rw [hohlen', hbitslen', pow_succ]; omega)
        rw [hget, hohk, hpop]
        simp
