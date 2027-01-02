import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3`.
Refutes `targetCube ++ baseF` via `R45Leaf.split_var` and an 8-ary `OTree` resolution checker.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.mod m 2) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h; dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem refute_pair {F1 C1 F2 C2 : List (Nat × Nat)} {a : Nat → Bool}
    (heqF : eqCl F1 F2 = true) (heqC : eqCl C1 C2 = true)
    (href : (∀ cl ∈ C2 ++ F2, validCl a cl) → False)
    (hF1 : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC1 : ∀ cl ∈ C1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  have eF := eqCl_sound F1 F2 heqF
  have eC := eqCl_sound C1 C2 heqC
  subst eF; subst eC
  refine href (fun cl hcl => ?_)
  rcases List.mem_append.mp hcl with hc | hf
  · exact hC1 cl hc
  · exact hF1 cl hf


private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6], [0,1,2,3,5,4,6], [1,0,2,3,4,5,6], [1,0,2,3,5,4,6]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12], [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9], [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11], [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14], [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13], [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10], [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (2,0,12), (3,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 368064 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def targetCube : List (Nat × Nat) := [(0, 2 ^ 97), (0, 2 ^ 82), (0, 2 ^ 65), (0, 2 ^ 81), (0, 2 ^ 64), (0, 2 ^ 25), (0, 2 ^ 80), (2 ^ 16, 0), (0, 2 ^ 17), (0, 2 ^ 11), (0, 2 ^ 8), (2 ^ 1, 0), (2 ^ 0, 0)]
private def fullF : List (Nat × Nat) := targetCube ++ baseF


private def ch_0_0 : List Nat := [
0x701e40006219289ec400a2a9b1afb00014965102c360604461793af00299ab463eb800bb2ed4ffad,
0xec8007901104b6cc51808d88120a9aa71403bb16790007a9e418810a2e07838811e025ca20b04c2e,
0x49ca4536044ed22907e4835a46f0f12f0e26ad262b1d62b0001a475e2ecc0018c647a81104b14,
0xcf43ced05114e45ca4751020b7a239e879fe83b5001f9c0c207b87382de88e79fe804be8729103b4,
0x9b6036c8ade9a446f1bb3d82a930f0393f3b4144537e329ca84f8ac00ed47b1bde97c41f7a400,
0x8aee3d1e922f8c7607291244011a4f928d4ed749edb6c7a7b7001685e16fb4fb60009a23896b4fb5,
0x401185e93f03ecfb3000426072911a4a93fb6353b90030ed9db0edc10edc0027ca0a4bb8002e4,
0x9c0731de349c56f22282ecc00b8f47a48be31fb97f9f50f3b3ca44b58a321cc778d2715bc88a0bb9,
0x7d5685a670ee400ee2e4edc1104b6cecc49ca44e7d58060692ecc00ee5807f9f50f3b3ca44b58a32,
0x69e27cc156d7160607f7c6371bfbb00168d1e7020d699b7291cc7717d8ea7e3e613ba00049ca44e,
0xed03ced00004412db3b9ee9fe7d43d0f3bbca56212e708c88a1de6e9c46f59237ef0001185e17f03,
0x8f985a3000a320b7a0a7e7fa0d23a1496399b46f22a6fa30002388f9c3bd000535a67022a6e1bf3d,
0x2acb0a7c7382e6d4968c0036c7a7b4d272910046a30731ddee82a8d04c200e544c11f8a7c3c13f03,
0x9ad9aee800b92e331cbc332d3ed89592ed433bb70024f934b8d7bb7ed000d13bda33ba5a2b9ae270,
0xedad3003b7330b4b4ed425495003afed2d29424e2df95000bc308cceead2212d200394e5794002ca,
0x25a7a1ce0ba3d3a268001484214180d1e925a181e5b291185f5e394e56e4b8cbe31c95ed14b2d664,
0x2e1e9002e4b8cbe31c95ecd4b2d664ed8950030ed9db00428cee2d3db1e9d27bde5b948af47a489a,
0x1cc778d20a9ad6f4ca7a254001484214180d1e92607291197817c95ebde9b4a50938b72540093e4d,
0x1fe7d43d0f3bbca44b8c8731d6347cc5b06b032dc00e5b94255fe7d43d0f3bbdbb2912d628ca70,
0x1b999ca63712c411323291d9810400ae2702acb0a7c7382e6d4962b003b8257bdd24b760168d1c95,
0x60181a484100010049b0254002681104b6c25744ef3bdd7ab9ebe2b5a08a7f9f52dc3d0f26feec6f,
0xc989f091e4124410020e0902609e07dac4112495ca44e181f57e43c0ce0b1cdee04dbc0476cee744,
0x8fc702dc0010464ec68a81f4327c9b0928b8387882d1f9b66a2288eaf89a0004118c68a268a81f6b,
0x119e404dee1ce0ba3d3a8ac00c11e20f01ac0de40004a11449ca44e181f57e5810ce9282c9b1ce90,
0xa0a862586f1c2b5cbb163a8960020ba3d3aa3c001185e793030541ac59f31ca8c000526029260729,
0x9c0a125a0ba3d3a26e8ed146e212718ac001cc777b89604c9600394ae796ef6d2001629c48859085,
0x604731df297b84617c1378b2ac101405c3d7c5e01c020c5ad300011db22b7f9f50f43ca332958b48,
0x1bc70c6e461c79500292a3d811cf297b84604c2078a45c10141d4720f43cc6f0e0005214180a4a8f,
0x82c33ebd8114f487e562ec40091471a446ea4e103f039ca9f813faf0001307c20c11e27c43d0f014,
0x1ece5d26d3003b8b4a2b6eef86c2d3db30e26fb1ca58114f48a41621bdf9cf43c8ac0011b957b873,
0x1bbaf00053b4f0e1cdeeb4c00adeb9ef7b10001308304c0c3cc380082c33c0df90804b589ee8e670,
0xebc00a4a8fa3c00e570e14795003b1b4f2911b95915ee1c47382c33ebe92a3ed3003af2b0f6a4df1,
0xdb0116eef86c2d3e55ee1ce0b0ce8f3ef0314453914711cbafc6c3dcf7041bc187c6d300014055e2,
0xa912550b48ed8001c072907b400083210d59c5ed203b300011be052c39ee1ce0ba3c333ef03e5400,
0xc0df9edbb7add695a270ed80058b489c0a75a34521271aec6e2b28eedc00ca446ebfb4c59ed3cb45,
0x1ddeea981329f040f43c7e7baca446ebfb4c5bb6003b7adeba588849c7ba001695a270edc0082c33,
0x7930311c1a7cc711cb41790002acb063fb6be1fe0f43cc0c1a7cc711cb16d07af11fb600050ed873,
0x6559d42a4de5400e57b6d1e92a3ca71cc777b813c103d0f1e4be168adeba20c849c5e40028cca590,
0xd17ba2106eaee8e2b3b60032911bafed3160f70404dee1ce0b7b433c0c1c7cddf1c418d25b0ef75f,
0x4f040f43c7ef0358bba06f489c2714e888215bfa0a6eebd6f1c0468ff040020ba3c337e562d213a,
0x356716d46e065f11dc001cc7725a7164888216829b96f1c23f1dc001484214395153b7ed8731ddee,
0xecded9b41c39724d24711dc00edfb625800c12f87f9f50f43ca332912d62d22701de0bc753ad1484,
0x596f00372d04141c72425800dae2bb4de4ec477046f86c0521430e7b87382c33c0c96ca446ebfb4,
0x1b72a8f8d71cc749c74a9c92f3f312d1ce57f8001c3b47c45008418759e4000960f5bc054137b5dc,
0x50aa4b4c0020d30a028c002709b4838ac005d578d45fe001b05bd6f000116c1e47fa0b5bc3379000,
0xc559d04ddb38cfad72d3001f1a44f73dc0082e8f0cd8e8ad78b4c70ed1865c7508ac0025a8cd213a,
0x8f8731d311d2693ef75f654f71bc70b4c3c4bf42d22709c5447f884296babe000dbe10258390f73b,
0xb9253b24c13dc00b4f5cb2918b4c000f12f4c742c57489c544054a1dcb584d303003b17922b1b72a,
0xd2693ef4f71bc70c0f6f840965103d51f1504ddb38cfa069b035e7120d30d61635e347602d365195,
0x13401db3e41a6c1e4d799442508949e4000d736272ad0e379000be2d27922b1b72a8f8731d311,
0xed186a3a9029ef80006dcaa3e1cc74dbe107922bd0470ed1f189f87e1786b4c000f436c4e0d1be2b,
0xbe0965bc3d04703dbc1a76c1306dec7b46f065f1258001c63cc907b0501aceded0c41dc270300070,
0x790701cbb47c625e1f85e1896001e4c09bc0501acb5e4000157932d790007c66f386d3002d382e8f,
0x14bb73df5f60181a49e40019567e4c94649304f7003291185e3dc960f03382c6dcaa3e1cc74c4438,
0x6f031069b4c28d60da6ed1b3920d863ae92b893a66360c1000a4e91836104f7030003c0cdfcbe000,
0xb94cb29e47a4a9061b04003031d1ee04c1f7cc14c12d2ec704003040f5fb6d56235a6ec10007f1ff,
0xc748ad7c9ba3a904eb4a002709b525494009b26e4971d0001a071d2c38001b704ee2e26519892648,
0xee2bb2b28ea413a37400d40d66c1b40641ac7f727ce8c1c748d253a3774537400b4bb1d40001c0f7,
0xc7f720701d0f709cec31d1400dbf41840fb0f4310db150571f071b270818a30007c71d22897380dd,
0x8e85f639783746f1bb1f1c7418428ca4d474eea437400d15f3c976a044150c5b0c7f7005b1f00014,
0x9af450023b8e978a32331bf1d22894d127aee09b1ee91c7c00edd80d128c000771203f11057d2a3b,
0x1d646c7c0082e8f494dd1044815f1fd176c8e46f7c71d380dd0018ba32338c86f63b1d7f88a25c80,
0xa33678de351bc747c703ee344ef4d99bf1f0028cede92d1181a3000db0117a8737b81f081f1dbc6f,
0x3ddf1d176c175e4c13600001107dbb6c1ee060731d1bc89e100f4340e6ffda814d140010444c7c5d,
0xd15ee7cc13053720f5bc069b405f700e836ce450c119567a509455ec10008420dd0436e54001c072,
0x9c93400347a4975630a750b533a67249934abd26000711d1ee04f25dc4140f772e54007c7951c474,
0xa49fe63134003b840134d1e9249975630a77f353edfbaaddcb361260018b2c1fe9c176d4f513a532,
0xdc41504ddd7b873c4526d4349a4d4451d3462dfe9c0934c162abdcb4ec187f1c21401cbe89300347,
0x3746dc7c771203f11057d8093db33e0443d6c1bccf4181bdf124c00177041bf95dbe10d043a0d83d,
0xa4841a30578c8dd000770fc4415f4a8ee92001795ea704ec006418fa49340033d6f06f061f149800,
0x3744a11449138607e43f15e3bd2a8c8c8dd000dd14c5917a321dc488ec708e31d5c4dd000dd11847,
0xa33678d20a174111cc740e6930f033719be0741acb293001fb8ae930001504ddda480082e8f49433,
0x67c0010bb779057dacb7d7d9567d9e944b70005ddadf5ee4b710850d7de46550b428569345600041,
0x7406f075f115b2c2ddf50fc573dd9fabfb8d7ee2ef4d941ece15800d43643592f9baaf001a356a5b,
0xee2d23acd6d18560035fb8bbd364da6510641eceb165b330b70003c0cc386f1c60441406b156fb2b,
0x2dc00128451244e1836ea4a93159f97ec3f15c3d6f011c546f7c4197772b7681b1c8f7791d07ccb7,
0x23f1cc748422bd04cc000701c8f77c4b77cc1107dd32dc000530e769b4075d62dfb8b48eb35b46,
0x7cc1ddc03a0db393300006c1a7bb021cc38c44cc0036ea4b2b0e014718b70009311a92331e42dc93,
0x1cc74c472d0e19f061f11bf420d9c2be81c24c006c1b20699f001bcdc6fb0446f7c419dc8cccb471,
0x8d637c7c741bc46dbdf1065dd7681b24c001dc3f11057174930f033be050790b7118cc05413dc9ee,
0x2dc931209a1dc56000531645e16d344ef49d907468e3467a5b970d42dc0024c41a336711057176f8,
0x268001c8707c41fd15ee118731d1d3c4b0314fb83ecf7d7f47ef48a9bc930009a1dc77000dd1b456,
0x80493496391bdf1c74e024c001b493d9dea1cdee04c1f7c46f7ac9a58969e5344e5893002709c4e6,
0x8e46f7c71d3809300056db0116c093128451244ea49fa6f03d158004983d0f0771203f110577eb3e,
0x648a25ded9ac802000024d7826b678cc6f7c71d22894d127aee0eb1ee911ec005a180d109a0036c,
0x914111c9b0cf9260f4720005d258800007b163a1e81e80476c62d8e269fe2006f1ba371ec007c71d,
0x6018b63aa0258005d5785a27b24c00db0116edea0e4737e23e13c800020ba3d25e7c7b1ec002036c,
0x828801745e8fb2a1cc74c443925a371bdf105d9fdbc97ef52f4c67b9c17515800b4e7225c0024f47,
0x178741e4977c41767f6f4be719b8e119000838240982781c9519056ca449100461dc48110721ec6d,
0x7c473d10eb606901cc00365699b87300235be0741e703dbe277c4edd128d3653dd1872003298fb2a,
0x17b127c419775da06c64000731be1d1ef485d9699ee7c4cc800018c60541a847b0001905db51dc00,
0x824721c8001e47c8fa3520097001f1c74d9d10eba428e4e8720006d828391905720235be0721d079,
0x4bcb70026b4c9779ec9a0005d25df1064721b46412729774572004e181da8d41b1d32c7401719000,
0x25e1d0f5fa13f298d080190007c4720646dc1e0a0e83689475834b7367449af96217941c8009ba6f,
0x606a0a854525c001cb485d9695ee7c2000063181646a11c8000902609e068736b12044190721e46f,
0x113078d45d26800dae1d120440f9b425e358d05d1184f7e09700053c2837710172032e26969d218c,
0x13c5f0e5f825c0010f7810c008186f25c320edbf074b71209ac1c801772e20000ca326124b700048,
0x7fc34374000b8327f4cc003070dc360ae0a8186d8e049c19ff04c1813dcb268001e47c8d20f8d446,
0x3ad2ad192a0006d8e049374390d9c76d7721fce1d13963af94d18d649400368d9a12835d8e1001fd,
0x9b9c75da85a0d2b26800d13963af94d18d64c400819254940083e351e92a3666e9bc8f4a800d126b,
0x5b083a275e6519b41a48494001203f1105725df18338506786e1c9a1752a4942b6d7721fd31364e1,
0x4c4d99b88f9bc754966c7b56c1ff6883c321fc006d4370d82b7fc4f17ef34a8004c4d99bb469b0eb,
0x1580026b6bc9849100468dbaf1fc791f0971bc7e7ba0fdfb7c0ef7d8507e001f183385e1b879012a,
0x17de6cb0171900015869194677a81104b7619317db4251f87310c791f3777ba0f04c3971c1406880,
0xdb28a600670005414c43dde0609025dba1c1907c1076c258410020a0a0290ee09714780668bc1ced,
0x190001047c190410002409a061cc00c144214b78dde06828250a36e87209190781228bc9ced19000,
0x10c007a81104b7619c417c0ebd18d9358641e26a1fb7710f78c14421040081a0947c7e0028b798ed,
0xa2c64dcf7481a084d87f002358b04f1f800c9a341106700207a289f26e8b1e20b47e6a9b48e22ab3,
0x1047f7c0ebd18d935886190782047a9aa7c19c498da335ac0b000791f067124401f8448b636dd481,
0xa904100001008030100501807020090280b0300d0380fe4391e4b931586319868a27431cc431a5ea,
0x6b0a0d42ccd8430002b0b62571e133b298a593c10c008cc812086a7bdeddc81b4df2da729764ca3,
0x6371c941a3b36fa60350b18c7d856d339436b9619000588d6af45600043dc9b5c1c6c0605edc725,
0x68864000eb104761e0431a86806064c945e3b307a602d631f815b4ce50dae5843001e67941a1a000,
0x5d975afc69003070ac2d895f8500643652336a835db6365da2d764834c64002b7d7d6240d4fd8e49,
0xd7b4b409073675b1fc008cf711db25068641798bdbc350b1f61a473ade7b58c64000d936a831cc00,
0x1e8860005710e95630646d42d71c1a7987820633200000607f8cc641e064000821aa2f7be943d056,
0x25c001e0818cf7160e9da7945c443b0c9bf87c1b0d30a8082c25800c35b5c302d71e020693c79a94,
0x28c005d56baf09a00046178860601777308258971ac6cc977106b6f0d42c8088600372cb42d069c7,
0x28e32294735d762699ac65a4b49400adf5f358d542abab2ca5299a2692eb2940060c9a1ceb7ae8d5,
0x4940021b6e8d292cac6a1af718ddf20f81a494781ea33c35ec28c8600068c4817c20390ec32859bf,
0x368735d6b8d88d569996af24c92cf03375c4c400294735d762699ac65a4b4a8001e07a8cb0d7b0a3,
0xcac6a1adf24946805f080e6168543b0c9bf28e324c6b7d7cd63550b42abab2cef3c1a041aec21800,
0xc28350b20225800c98491185e8d8812086ac9def06813788a3000480fc441758b21849dba34a49dd,
0x4c4d9a15635e2b84c400adeba58131000971a06b4940006017e75dcc239e2583b0ca316fc6c06f71,
0xc14a31203f1105d62c860979cdbb111244617896494782063360c9a4c5d08b1cb06c7a04dec21800,
0x65dadd752a0005d62d2acb12a002338c8494cc00798680686b71f720b52500078206338c84925800,
0x65dadd75340004913860dba347772b768251ac1bcc1f20b03e85a154ab070ed40c70a51cd235db63,
0x4ec001ac76a732ec6946636a24e800191f8cb84f19000dbb2b0943e1ae150ed40c68a51cd235db63,
0xed404e93b2947348d76d8d9768b5d9215f19000cbb1a636a25193badebb485779f13b0012348ab5,
0x25925060171fd334ab711905d62f2e1a4767c873ade7b9f08919000c1dd90b5c7069341186409711,
0x2086aa51ef2893c04de27601a0772779b73dd2140b43b50213dc29c1d993a907f000480fc4415d8c,
0x1aa3f8b07edd47cdd36c8605e0b49771c14208007c01921864daf268b4a31244011b7513c4b8d896,
0x25c7d4f4001e47c1f93b00014055c77c82d0b06bd052a12446179e34d000dba34094798612a00082,
0xa4b2b09479c546b1f76c0f9f28585d85c1a0b4398df6fdc06005a036fc2e208001253bdb05d17a37,
0x952500026ddf78209e61a1250686b0553471c6a0b42c19f4112446179e320800dcc824d13ddba34,
0x3313dcce370ec49db92a094391ae164d0001f69b5037288414054767c93d00294cc93c4d000c4612,
0xa52114f1a20005d14052cb017059e1768575ec001ae3f1e76c8618b503b0504004d06a1e76c1758b,
0xaa1e6ec000ee1edc03705dc569000a513c8461b095a30036ea4825505f21a01406b2b1f57bdb079,
0xc016691bf690007c9df3618c1a67cafd697ac00095bb715e80006879c6b7900006017cb9e100029,
0x1aebf8c5624d000791f16907ddca9b501a4001e17a1a4690001afb0dc9407c400859eb06b6fcb038,
0x7d400699966b24b688002092509d3468c6a1e5a2db0491185d62c5014893ae1a405015065df7c98c,
0x7e5f2790005a175ade7b9f08981800ae36268a997d7080ec326fcf0356bc7e40063069afc7321e7c,
0x356799e089294001cd694bb6365dadd7608002e3ba902418b9922070005d62e06d89a2791f106017,
0x1e4c170715d8c14d40764a51ac76caf2da70491181a3c9e3a7900294001a0187c81acb608adca5,
0x3360900337a5d3c82400db30515c53765c013e2f8c47a79000dc01d71de304def1eb400e035701c0,
0x5014a42828001203f1132bdcb7812446ddd2509d400ee1e7905d62c93a6f6265a0969a4c92e4a,
0x3b60b0036bc98b709c491004604c18de1ef79f771e9e6069cc13e0ac144b14c54767720ee1e701c0,
0x8272bdcb78a544911b77494270ee1e7905d1405224d807876279d9682dab93a50944ca7000079a9a,
0x83c0005de1dc049db8250e6161e9a3844ec4f29683800a56983b20d001f27941883000700480fc44,
0x6ec00c9a4011a06000441758b83a99c34ec095bb81a1fae0320b9f580dbb001a33b2964f21186c25,
0xaf4875da7c82000aeeb7221779edbb0005014842de3774942783e06175bb79b2c05c420007a1d1bb,
0xdb208c984911a44108001203fc1f78ddd2583c270ed401eb057998c05f70c618d821bb3af96e50d6,
0x23121000d6486b2af4da5da7c48400659a69324a57d0f92208003268d849700007006b8301a83442,
0x8560e000270ef05dc18c63577838001ce7b9f27322473001765dec05dc003acec27d21e52b9d3396,
0x8385d62d75dc1e18d6b8d89f51272adbb2b094398599669a4c92dad3466534400c1e0ec45250942d,
0xf8d10003b5013aa709f4e80083073344688405d1620e7641d344008de351247adbb0d0961000017,
0x4e8003446bcaf72124461fa371745813f6c7653373c7a0601778f7106a080dc3dc158c81d3ac4627,
0x20e79344007c019109c01203f110d1a54ebaa93a1ae0c834420032b1247e8dc5d13f6c1ea31a6993,
0xec2183b83a7b7700593a002988349d7c9e5a6813a4846c81db1e47415f6c4cd8024d81ae2bf36169,
0x4e819cac4924de1d89e769d966ae4e4e8007a20e1e70d4e93a0023f8bc4624ddfae18158abf83800,
0x7b53a001c74eb6c1e63f1244678c1504f224e80017580140524ea9a3b72d064ee83a9b1e53a00075,
0xe82dccd2a000494ee37db05d69c00de377494274e81406b2bdc8491183b879e417452dc32d07475,
0x54197b315de77a8843d0ddc77143a09708c34164e8001093a69e92cae344a8141e76cc545d0f5c7,
0x6f2d1ea2f22eb8d35757140058163a02789f48b22c004eb727b5e7de416dea200f5c7c203a4e800,
0xac53548e7e9f16b71400aa98ea6c7a8be9722cefd349a790004e87c7c0193af2b7b6aa1185e639db,
0x1185e0772d77013df3710f437c203b0eb11496020f937df5c4dfceb7907cec18e7faa43be97e0381,
0x83c00de053ddf2d4947a0ee2fc884f04f09dc43e0d61b7a00009827495e4001c50501acaf727b449,
0xac528484003b0eb4849faa443a7125500430032204f710de0f0b626cda251fd3c3b296840004960f,
0x119e84cc7683473631768407a79818dc437822072a8af5dec0264434842d1fe2610c004943b501fd,
0x3035d10c003b0ebaa597001976b75d5dc007f5214f1210002d0ae26895976b5404bb5d26400cac49,
0x30880c1d0bb0f26400db305c1c7c15df07641d10c6b8347363176d8c99495404b97738597d7d03,
0x6fc3b4b9211a000074f07e49a1a0961a000de052ddd2583da2a64ec294742643b0cb0a8661a0f8a5,
0x60c9a1cc001ac7d7c0735d762ae1f5db4a51a299689966b06792c5e31e501a0003b0864960f33068,
0x7c7087a0730013315d83db7082683b4947f4de9b1ea2c22f4f9cd23218001cd75d8ab87d76d29496,
0x1f29bc51401e311495edddd37de7784cf7b60f7aa8e9d881451a0007c0731d9ed07486de3774943b,
0x74734cf7860093ddeb84943bc21811a6bf5a4879f08600057dedc51cc0062c68caf721245ecb473,
0x31ca50036c1cd338ed8024fb0ae0ee285ed79ebf354879f89a0001406a0d1ad2acaf7210c76175ed,
0x1d89a1f1f0064ebcaeaa12446485e31cca54cc7300013061ef82c7a484001798e24f62659ac9424b,
0x218001203f110862686b1cd2a174581db6c8ec7c1244613df078dcd06073000d1831f0268001ad2a,
0x4ef701503bdc88600073c98b7700491181504e441adef21b6c79c5e14018781de06873001211e5f0,
0xe5b613649a0016258cd6a19210030bc243e34400de05015377dca2f8443b12c2ec2f340dc9a0007c,
0x20521d7b9441f96d84d94a80017b2720475c5317db5ed0941d219f03ac9a8b0d10edb54875ee5107,
0x64dc5003173459337f94ae796230d9ac9ad0016258e86a08df37c00d374f4b977003190943e6d71b,
0x7a1f50009adb305c19e812dd8074867c0ebaa9c5734817d4008b62f151e80012a6b43b73400c9e9a,
0xc6614096070021186c257e4007c0ebaa9c520717db42585211ddd37de1778b4df714007d45f13f05,
0x834ec7d77edf5c57e777de22d13e070ee0b28f058204b71400c52241f20b0036c7607c0777082000,
0x1d7147b53b0777821b77494860036c78d3b823780ef77495f50036bc984910046ebdef04f7c7881a,
0x7d45e219c70b5257e42e8413b1fb31c50761e298a689d218006058024eb8afd628400006a0dcb481,
0x4ef14a6c8127e9a21800db5df20450a693b27e9b7d4007bf7204c86c176d17881cb69a3b4860004b,
0xa5d408040062e104ef14a6c813b882dc925501f5002951cc6a714481122f21814054193b9e37d610,
0x5013ba6e120004815e2f805f584777de13bc50814d1f50012568e110036c4ef78ddd257e42e4f201,
0x7d76bebde87bc4b04de206a1284f78153778060f269f50013bdb31428e1300294844aa4f37781f78,
0x84b77de2131208220800ebe1384c00495f968c2e4f2973b89e501efa5b726fc131201b7889a84800,
0x47c004ee37db31462e9b7d5341e09615f7b4e81406868258003bb1650137495f50006a7d705db481,
0x3ba09dc87c5029b3b800050193ba0ea6c793b80068c79db31462c934d29bae078502188853947ebc,
0xebe132dc137bc79db1e717850061e07781a2080012096de3774951f3bb6cc147915e012580062c50,
0x378ddd1f1e4eedb05e140963b8007e5efdf77c47c001a8792dde7060ee001e07781a2580020896,
0x49541a547321800124401188620844dfb6bebcee7022d1a9ef04f7c78b7d81c3b82ca3c160812c82,
0x13f6cc14794e7af8b5e83bb7e20800120448bd390036ec9825120448ff2ba486a1e4147ca1871c2d,
0x21c839f93b0020c795eb4e80083df2c80133b800a54731cc00c984911a442180021849100462085f,
0x119a7de377494ee1e76cc505d178931418bae13a0501a690784eebf630990ec32c2a208643e26400,
0xfc441cc99dba92095f21e07983e34ddf781e000db3148585d62c39a67703b01d4d1ec1e07800049,
0x7c47a68a31a732dd88ed3c8935d5314cc7d001f9a5d3c1a000068431a05d10c002086b1b07d21848,
0x4210dc78306b1db727b72b0b44911925500681f76c78c7a0629c799003b4f2a78430005d62c5e,
0x2b864000ec3ad37a5ca21f7110948037f94d3f9648c7d0003b4f3361d841a91ad1f400495401a068,
0x25c81db4df63069ae2735e0d9a14430030515d8c7601d1f694190aa3d0dfab34bae0da3648eacab9,
0x20000db4df1f400d36b85d464000431b06adcb2b4e5ef1244613c131a3770b77871c7e0686462c5e,
0xddf2d49481734410007e1d8824dc4137f94d3f9648c410012533331208001798e1907d2072da68ed,
0x480fc4410e951cceb1b06aaab72cad397bc491184f04c80c15e3c185706a0d3b1d807441de053,
0x4f20750123d3c80000ec26b96d30da20000de37783e111a3721530517c9a1cc00a54731b06a71443,
0x2893ccd876a91cd20727a71931a00068e941fd3c37e07d2d4048f4f1fc00848a3db4dfe5080a534b,
0xdb4df1ff94d3f9648c6800327a71851cc001ce2d1f84f20305c184b7601d1fceb3b12a500680b697,
0xdc940a71003b4f2a78410006b1b0861cc007bc13df3287881a1a37e47f7ddde07de1408b6971cc81,
0x1ea7901104b761e1f006441daf2612440118431cc681a8422ddc0218181d9e77b47a829e6c1454,
0x29ca6cfb2c1e6c9c5e16590cbe3913c76dc043d796358b571a000425024225210c0004412c5042,
0x342d003e1fc00cbf3d13c4b0fa391db70d019064c78d7b4d10d2e79a769dce51f80058d62d5c78,
0x200002dc861c468040237986800314c5f6d096180ec685029a1f85f17b273ed001fc767b6a33c868,
0x2049979f140406800020201402087179b2704053db4990022aa613f2080086319094810029ba5cf5,
0xd033f0c057c01d2140810002ec41be1d835d07400ec810036bc98271244011baf108681a9ef04dd5,
0xab94729f58d5d302640010b14041e7c341405425797111c5e60788188c6adc5ec0a876cb8226f432,
0x264001c617cb631a68330e143402201db420d9c207099be2fa1409900057ca843d7963360d7582b6,
0x142fa2640010f5e360d7adac04012fd64a200215ab53f26800266157ce980e13f4fa171d1eda90f0,
0xcc1b6f8a20037105413061ef2658ba6d422687185f2d0cc3888076d083651dc20681c289dc75057,
0x8f09aa613f4f8eca6ea87f8ab28e74adeb9230aa0016358b58a212c28c0062d8ca6c9a2680085f2d,
0xc5081000491185e20424098278630d257110f4991a9397b8136f0aa1c61728838051c620400855f3,
0x138608c4aa0007f14dd374820059e628800c4e170f8990036c17481dba928fc251aa18c37150403d,
0xcbc4c75c16798cc5029ba70fb28800a68f23ee9b404ae5936546911ba0cc0034dd392e396772b800,
0x14e3b1fc7633000174581333c75d623e2bdafce013000a6e9c3ecaa0032915e3b1db18088aa2885d,
0x80f3c1d82e880ee52175d4c4c00371520cccff3c1db1e580ee5d75322535a00cc0013bd50ee00057,
0x8c0a20036ea4b2b8fc250506a7c8712643b28810d99e60801e74caa500ffa68fb2b84c3304e5973f,
0x3ecae33000041e60801e3ecfd748ae14d621ff40d8dbd0d51b41430bf6509451857e4f3300017c4f,
0x5b5ec5c431fdd214c7e0029a3307ec5c1008de61f8000947e1f800333171fc5364d9074878059e6,
0xd54d81900091a30cf33d15c378e8761fb110943e85c7e0003bdc0211f98c5029ba70aa2c1e61e010,
0xba0f00034e9d4e53e00058878d8ec0d514335c8539764752bd2fd682735f3c000a69433ed007f864,
0x4f3d17a31cb4aa1918b3c1dc10ee34111946a5019000630693e1621e0f0d8f5450ca639764464c4,
0x3ecfdc78ae581633ba805d535d4cf80037286341050250d6fd6e42c3c000c4425c3217264100f815,
0x401eda8cf23c800dc71e520f2a8d1f0036dcf010179e68c423080aa07b713c03b50148cfe9a20876,
0x5029a330cc001e6dbf2d04015c5f710f8f2000aa3ec823c8761ff42dc3170dc21330233300047c15,
0x96182644c09c4c00049118a2190273e0573305ecf87e190008c4f2080aa333723c015dc4cc0003b,
0xa6d77638a37f8cc000d10f8210770174850264000801c7bded1d07e00292cadf20506400064dba92,
0x1f2dc4140f4378a83a1f8cc80e3c0d474c25ed074cc0005726717c4410740cc5018ba6ccc00082,
0xeafe3cb090b835880f00001d059e53e000c44250e30cc24163c8000902785b11c303a0e016c24f0,
0x3ed8047eb99d2b723082000d83567e47c000b8f262d3d3c800a60824f9777f8d83567e3c8003c22a,
0x7b24831e5da9f00eb70bf882090270f71126a20a61384fd3ea908200317094f226a982093ea6dfe,
0x8f81e0d457bec820004c1c4641244628a4617882dc814055f2130003301504def1d1ed3e1d43c01c,
0xd009a001b7c402b1d9bdc842123000dca18cfb380501509025e705ec5f11e742e796211c47679b41,
0x5029a3ecae58c8c1d85e64f3c1e0760009acfc76da160a00e8d8d1b4151c94476000571e36850c76,
0x14f2ddbc140e03ec089a000207bdeeda4140401ec80712a8ff230271d87600311c3025230000b83b,
0x1e6041ee04c1f2ab6dc5c9a059d614f2ddbcd1050380d9c326800098270f5bc2a800db71715dd2,
0x28b9e2087626871330aa8a8f02013fa66963d44c001efc80143c000054137bccc003116de230b8ae
]

private def ch_0_1 : List Nat := [
0x9183726476000956f314db43771021be70914c6800041194661a0480fc44204111306a8fd3912446,
0x19000124461db3ccfc5e1bb097c0211d8001d85716728c246f085f01d80074853c24217c06f7cb71,
0x7a64955c820006f1a9f03c02237dedd79946619b920810006e1b5f07b42220000c98481123f1906a,
0x11081dc71e1d33720b5e58d62a09284a6874b099d618e5153eab7536308100148503532640065198,
0x94a4830c99001f29181d17b09204001db6cc505e04309dbef42033f12dd215050207288186f1d800,
0x2046f1a9f026b3c9063c168680009917853db1d60849a003090741608b23bd1ef15cdfd799466e4f,
0x1bc6a7c228e1437e1b0b7ff8708a41819ef14c5415dd037f5e6519b7a652920c31d800094381a076,
0x19466a4b949541d8001a317040762ddf2dc646120140dc5ecb6281bb70cfc1d15caec78741a000,
0x6318b1a6b85e171a14f20016358562a18a20036dcfe030406e72e41141ff1db5e58d619f68620c9a,
0xa8d8e3f80030d5f5524c3e00093e52920c330c00cd0a23c8f8ae1785d571a14f20018e61aaa3e000,
0x6d02e880373e1946575eb89623fb1408504c06e36196162d8eaf5fe284a33fc00417633f8a13c6a4,
0x178481132d1d1ed268573ff17c45b90402e72e203e1946575eb89623f868000250e30907416729af,
0xb8981603aed8c69274fa21ce7a1ec13907e0001508ccc7b7171b4741fcfe00068054133306a91886,
0x9188617848110fe7cb71051ed1b770cfc577485020b5e1fb401fc306dc7e000741fa24c50f865505,
0x391be3900075606140fa0004815cf8749946554a4175eb8981603aed8c69274875a6d5b91ae39000,
0xce8fe3f7aea96a92a080001813f4ff30d9b6bae43f40065195b88ff0013f4f938a90fe00224d002e,
0xe0e407f6c3e8801123c200003c1ef113af39000178fa110573c1d207c50c50953906d2030fc2c37,
0x72daf3e1943fd04d7ae362d8e1e1fe284a328c00dc2f96e86e1402ecd0ae0007e1bc6a7c0cc2b825,
0x1e071f3da8110e82d7a8f028c240971728c006c1af28c2ed0a201b4a300016063707c06e3c000,
0x28cfa0ea2acec3d28c003c0fa1082409c3dc45b48a4383e8007a8680902609db03e8008a8680b468,
0xdb11cef6a894250f81c1f1b4711e13e800918a3c97710501cdc83dec8428a8680e8a30001504f72,
0x1b51fd7963588a2a1b3a364e20de7b9e61d80124490006519a30e504751f001338dc6d3f4000ec3a,
0x61ee7c0794a800c97710683ec292a0005e14b293f4574a400050157c92800317c4427494000e07f,
0x14c7f4911f68a10296e3a818b29400dbf1217827c145714cfd4b8000e03eced2c003076d5294a813,
0x4b8003441d05f1e7406d842243e19440ee24b80004e927b8791e9f0061cb4b81adab240e82d15cfd,
0x29725dc41a0f437db4573f453dbc7a3e9d87692e29400074fac24fa00050c052e0ec3a6d2257847c,
0x34481dbc2105f147b1d01b474cfe2415cf8749943fd05d798158b6320400195ea04412494254a92c,
0x2076e191dd4b0707c01f3ebb4cfc501b5d67b01d2040015dda07709be4533e800178681c1f08a12c,
0x1d0fa7b4707c018085b4c3c270ba033e800074f0da9b40b427268fa00325dc43d0dc428abb20e82d,
0x9c3dc47424b06e6d1f00612a0023c2682609c3dc461d3e8fa0022acfc2d1b49a268000952cdbf09,
0x6bdb0dbf090b821c512e077201d2203c8374b800bdb681406d20b42d7ae23e16260505d8d2e00024,
0x33b8a83d4a8003e8574a8428abb21a02d1c0f77c01872d2ec45b98a02e0df428806d3e8000952c,
0x28c7e1c1f0060216c3702b86d28c003c0a372db06bc700b9f03c8211b77028c0020413a485e3e881,
0x28c0009c3d6c3420606e7c0f200011069f32b80010bb2c50a30df421b86d7c220061b06bc2e28c00,
0x15dd2c78f71406d20ae2ce9e1d798160074ab53e1e2a6ab1cb3d0820001308d25094ae3c89a28c57,
0x6c200f5da7b0571b73f1f800178a3c97710681c0f4377a87e1c1f08a12c2089acfc1f1b5ec1f800,
0x241141d6084177b1b51b424cfc820036e775da0942015db5ca410204004a83a0b4811fa9277771,
0xd43c495c1ec8101c1f08a01f0a9b5268000681c7a8707c08215f1e1b770784216d4240942a8a082,
0x774256d810ca52915c70769f007de1c506d098277f4dd89476d78d63567d2252b9fa875d4760003e,
0x773707505747cf7d7ae258d6260580a1abf38076000350bf428806d20800c97712089ac285e14b6e,
0x23494ae0e5eacee2a1c03409e25208001d813a4aff17882c2823494ae095ea7ec707c0186d421,
0xe186de1e3828c0004e92bfc5e20b0a4b0350bf114962009c101b7b21c1f08a0296d421cb3211d082,
0xa076002fcc78320c4281b62a7842667cf20030a17b6e094396da2a040274a7291c0577c225e15e1,
0x30c7e000864a0480fc44296461fb721d882c9771268a30681c7a8707c0f215e41141d6084176fdb5,
0x9c6d8a0290d1fb6f81ecb0823fee267a509464e3282900181602adb8c9db90c755a55208006519b,
0xebc1908b6a7cc48111ea75b388f05015c7ed78df0a770c2c6d0d6217ec2e097110a4000e431c4622,
0x898380e709dc05e1646d7607ed78d63567d4ac31b890342d0ab1429000ec3aeb20c400db31617814,
0xc6b2514a9a7c9a000390ec368948200029195ea0481949772094486d477daf238182706b87db786,
0xdf6d8982d26853150d126417761d012c99003331b5ed264591fb31d78fe1f6f3358d59f4894aeb4,
0x40d0a4324e3dc003449d05cf20023c9045a29400739d01209d000df12f5e1f89a001e3c181a0f83d,
0x1ea048194942520899178a5268f20681bdab237b42d15c6d1fb33140f7b88eb606acaa53e26400,
0x178a5268680ec82c4468000801a012065253c868000aa1a0680001b2b8aa8a82d20080000122b8ae,
0xe2a927cb71e203d0df898aa261f0798fb2e15c1d768680006f1b06a7c06433040118e407c991976c,
0x8a82609cdd8947c0001b204800030a14455768fd07465758a30476c1f0001a0864a0761203f11046,
0x3938507c400a4290004611f6ec98640fc441b38aa49287cb71777880fb892030a1f051154fd19470,
0x358d59f4894ae7ea1d751d8004b0350f1258a1c10402a07f0d1a00018c681f0761bc6c1a9f0190cc,
0xdb9dd0941f6d61604017ca7147585709ce176a171f0d61d8748b962a1a844ac7600394adf961f000,
0x7cd39682940062d8e3daaa28c002675e525e953556938990016358920a1899003711a30a1485e,
0xbfdcb179e62330a09c2e4b0358a8428a2200b3861d1b7e1e3c075d4265b528ca558d62a1a8249c76,
0x40a4d939173e800bfc340bb3a23074041ee3740004c1808eff230270bb6dbf0572b8001d813a4818,
0x1a02a37641141d6084176d46800057bf1d2c7850374fa07cdd000240942a8a02a001b57ed21d7907,
0xa1a8249cdd003710a83d0de283442105f0d2b80011b8adbb890961620400918760681c2045e2bb71,
0x374250aa286e5ff0b8506de412641dc2499001afc342e084a375309294504b03558e418a22058874,
0x72d257b82709714db5af084a315c2e75299297683e53e1d078a698c230002b8130609d231e609c42,
0xce857c78a51d0740030dc50102b800da5ee3e0104170d28d04a66ead893e631fe2940004c1808c8c,
0x776920941fc54ae0f474000499192a1745e0b43a2641a0708cdc4aa0a8378a12c2b81f085d414241,
0xe160ce20811d076126461a05d13000db9dda482507c80c576cc343e174760430aca4601d8001d36e,
0x7be42cf06a14cb7724181d0000a45fdb24607c6c1a8e41a0001044c194701ac6c1cdf04a0480fc44,
0xaad3c2bec1ac1701d800d8b554111945500b9247660760005f13f6ccf81107c48171eadafaf1c427,
0x28a421d8760035e1f19430d1d2e080ae08a396ce200003d8fbb78800016358a86380e2214763d8fb,
0x8425121eadacb71c427061b10ba211b7700e47617a0a909d4168760033dcf1f80f85412db675080,
0x5015ebc1908b71cb848111ea0a86dcf8718845ed04350f830496fd0401f6cc7600316c67720441f,
0x1b7418842f1d000db31617814ebc1908848111eace071d04350bf02885be0e06d4972c0788100076,
0x9489900104465159388c0033c8e857204001d0761a8cc2041107c217a9ef1c7af12044cfb38c845e,
0x2043e17850ce8a50006a7bfaf12044c846d2045e140a3266e34111593a4d31daa92ca50019466d9a,
0x82a427505a23000110a3751cb7705015c8c2036258d6238286200002a9d629771ca32e0dc481b628,
0x60cc1a880cf43d0df3c8a03e89c3bdc06d7b63915c4b167277301c200001788c1232d08c8020000,
0x23000054183306acf42a0f4377e33c8a0380b43abc4531536f72c23113187306d071ed0700029415,
0x13c1c2a88c120442046d28c6acf42a7e03ac601072dca0501c001ef7b814041ca28c00ebcb77bc6a,
0x8030100501807020090280c0340e03f90e4792e4c0b1846218c661042a0001107c217a8712005f,
0xc0b0b0e82f0002e0bf1189c250adb00ac00dc43d0dfb2c52281c43edbe270783b7b07f1b44100001,
0x7a871cb423497140942609db018c00230441046a7bdeeda41406422041eac84711b42bc3c1edbc35,
0xcb41a67ddb0e857d09ff47c50d78f758d62b8a86605803b4d938885d8c69b8ee4b28d2b54ce18c00,
0xbc00100741782f054183306a18f6b09fb2c507108f270bc001204472c63048420902609c3d87471,
0x19089ea75871148411db41db83e18c000bf6ec98481123fcae921a819dc5ea74c3e1c452d0441,
0xa1f60a0000de28ce83e1d800c9b2b120660005e16f268fc4818c00dc7281203f18f16cac4117841,
0x32d06c1a7b5bec086d0cc3ad002b001ea2a871c532d0401b7b46d8f89a15dd214076bec2b8903a,
0xa82aa3ac8b00354af1423bca7aa2c1510800009d6d09a0e0338f9b22641dd7b0b22c367f33414033,
0xeb0222ca5d7ae3358d59f4885e27faf13020354260a70c6e4b88be0a0001f89915e3e2940062d8e,
0xc2f020e8280036b09c42ec9d51c60a20000120440a012109250902609c3d0ac711d5ed06c3305f0b,
0x6c1a7b5c71b4380eb400bc00db02f04c411a863200480fc448fc740a014064227a8aa7587114076,
0xb8d961042609c3d0ac756aded9425106d5e0cf0b05c2b0007d0bc756aded9425106d5e3c8410032d,
0x1782b7bc6a1eb710f76d1d857140fd0ac000af710f76d0bc571e8fd24eb8d89961042b0006a2975e,
0xb43a9f5fd4acf80c503b882b0032d3447a0e83b7bdf86d09a37de1d799a40a4b94a503202f0008b,
0x2b4f4516a80ac00120440ade3c181a0f43edb4577601d0bc533f46a1f9ef8d75e2686dbcdf8358d5,
0x2dc8c788270ec6a06b6d268f21785316706bcdf87607e05c2dd7b70358d51b67dcc4894acfeacab4,
0xac001204415dcbcb497069c70e87f491a247c8bb8c410002609c3d8743300053164fd0bc000af6b,
0x43e5510400659ab6b250104000ac13060cc1a87a0cf6d0bc41dae3682b279083bbcca21fc4bd791f,
0x41de9939a910400b8d966ae50960ce1fc0063984a9a9faa0a11f4008d499d78d63567d5e041b310e,
0x7a81104819495ee19b7209440118481ddb5dade209c1adb72734454268750e5ed7e0411687d1fd02,
0x1984805419dc5ea0f871d047d00040118741d0001a8cc10477100461d04100326120448fc7700065,
0xce23e1d44bc7b3506c160b9b41d0007c0411f474195ea0441206525dc825121b52dc1810400dbb26,
0x7ec7b1f75e1e0ee63878001947a5996a64e1f400194797a8cc04b71ca32e495ee0f84811025d05fb,
0x5a2d41f400558c79907b000c3576509451e0c0000b0306dc2c000711d5ea8dfb224c12140240f1df,
0x3c47b0014627ca0b8f6321c83ab8f3adaeb21511326cb1fc00602e32d47bb91462836321f555e175,
0x4147b1f47b00080942514788b0015d55a4f20000654ff4147fb915d5587b98264b8d116949bba6e7,
0xb25a06865524c002df2708c8b0007bdcb2d0ec23cff2815c7b00015ebf2e15f3c8082c22d95528ff,
0x207634ec833a178a009800319cb43b08c1ecfdd27b49330d5d57e5125c00654ff41581d8d6220d69,
0x7028070001b87b25c15cb8306554a3fd051fc98cf2021f47b001d21fee45765c981111fc0024d81,
0x6503015e02cfc2c2003b07a5094719cb11e0b00030d5d9455fc64150c32e0c000d787b1ec007c041,
0xd400725f806109169de93e4e45c300003e0f035dbb1149623100121a9ea1947122c481101c1b87b,
0x91d092e4ba475b1550351f03c3948fae2cd3ed6eb7b5a2a030002b9b38fb22ab80f00058d6158ad8,
0x1f01042b1ec0010bb2070711bc6e6676f22cb7d0125c536d04c3b0c8250e772884546603012cc3,
0x562540c000942e4560fb40258b8cc993961b38e53a7551fc00195ea04412494251ec6f1e4b73307d,
0x1bc6edbc8bd00b7c536d0ef7215030651955290497ee3474fbb903000030d787f474c393e5212cbc,
0x5896921e5ab555f25c00daf2609c1cec86f1c4ff22c9fc52e34108000044daf26ebc271f7b207071,
0xec9030903d52ee27eca058b6325c001c5953ff6fd04ed27ca00f6e3410b4db3141a4230790574b63,
0xb26ce48c8ad58a20025e99118264007abb2044120f76cca441dcb411bc6e050191e0980005725dea,
0xdb5040402307905d8c8339ca27c02825c001bc6ecb9eccfe3e0ec3ac460409450255b24dc99681a5,
0x722e35849bd8476001f0070760a05007dd30a000b90801209726071654ffdbf4127ca00f437b8f3c,
0x120981c5953ff6fd043d0dc42cf36d04023414281bc6ecbb3f8f83b0eb1181025141b2265a5450c7,
0xc9baf09d4a073b21bc6e1c5952df40dbd1d0ee5fdc854264001db6bc9827073b2db46f1c48b1d800,
0x2940008c1e748a700181288c746714041056cb6345d62954a5002e3601f858b63310d2988a20036b,
0x1b428204a70003b0eb11094a529f1408104751d3b8c2170f0e45d1d97269310c162d8e94dfe58acf,
0x2644815ca77abb20443ddb041dcb411bc6e050191d4788ec7800071654ffdbf410f437108a5d006e,
0x73b21bc6e1c4b7dbf404743b93e52dc8bc5605497ca70004815cc33224c92a4b3349900194d7897,
0x4c3b49714dc8250e454750211fc43721b112c3430dc355118928340035e1fc7f00099daf26ebc27,
0x1e0a79403412057944c357c41dc86f1b81547b2e0d000daf26ebc2707042ec86f1b8712df6fd008b,
0x7865097d7878002501e0780036bc9827073b2db46f1c48b29c0012251260cd1c64fd055f1e000,
0xc03429c4826071dbf410f442cf36d0a0101bb3f0ec3ac4602095b21e11746e645524f6535e1d828,
0x1c5dbdbc1a45d6f991a031ee362d8e7facfb30830c000ecb6d1c423dbc300006f1a81c1dc2c0002c,
0xc030003b2db47108f2d1d8000983352c951c5dbcb41a45e646955399ef714034000300983352c95,
0xcb59f10f5e360d70c2e43e500ad2b638d47512d157a519694b3fd6328358d8d300c00045d1d93c34,
0x27ca067d001a7633635320d62aba5a2995ebac34000a712044dc83b0eb11094760983325471771db,
0x9455e1d8006535eb9080123720ec3ac44250d3b21c4ffcb49f08ee3c51040d0000983352c713ff2d,
0x12054dae3609c3b1c442c6716c9d5b1fd999385a7511a10dc812cc32e4351f03c3948fb3c3400372,
0xec871654ffcb4a512c0010c44264430036b09c3becb721c454c9d1d93e522f15897c430003494076,
0xdb110944b0983352c71654ffcb51d67cd816981600a2d8c692d169b544b0025c7f2605485a00042,
0x4ccc1981c1bb420c03410d94d784bdac270ed4aecb721c5951532797d1d070001204415f720ec3a,
0x1bcfd0d0001046f1b8740c000c9baf1f42c000010080c0340b184620fc40c9828000280b33ddc415,
0x27c3f000996519640f5eb8ee20d0661ec6f1b8798dccc60580289e30e6080d00005015065e37c180,
0x494250b048110570c0340fe5130e5057d5e101f00642b1982b0006f1bb42100006519640ee4b8ee2,
0x1105d9442c0501578c3400066dc84f7e1cf55e4f9295fc18cc425a695c2c000291ac1c195ea04412,
0x170969381841d0a78b5eb88ece8cd63afa5acba6e9c4100251dc95955e5893d9b4255fdc44000048,
0xca1e206b2d6b9a96ae6912c001505c8d86f909ae6a5ab9a4430003f0d36bc9baf17c4f7e2f3e8840,
0x95e5955c410004b0b02c00014055e316800932493044b00326ebc5f13ef310c4b330181e5f010c00,
0x1946590395c4312054dae5452876001fa9655710c0010443120441745716866dc84f7e02c65196,
0x7c1ae6ac179a718308431b64841ded1f47c364dab2e845b017000d6356cb1f4001205c21a061bc78,
0x43c2c000411905f13c5a7e2f30e4761e0170d36b1001700017110570b0170036bc8c8609c1a1bf2d,
0x7c08289997c60766046d13e32104000b25112c4000013a49ee13c79bcdf006034001f2dc55f93e48,
0x764330d1f2dc41a07437dbc7a1019465903d7ae3b889b1046ec60390edf8711b413c568d18105c00,
0x1006417c68919f01bc400006c1ce4617440000657a81104925094171ac6c1cc784b1281105d15f07,
0x13d625936e1de920946a2ab710fb6f081d36049328ac00e4fcc60560025995d5730a059895f10400,
0x1c504c9e590811755c8c73205060230ddc3158001105d15f6ccfa3a045041b4757aae33fc9fb9041,
0xd738f1a0006535e158481536bc98275284feca546545600056daf26ebc275285f13f72eca5895b6c,
0x151c9754100612577825e21f8e27a2ea38be8fa9e33a5eaba6eafa7eb38de38686514a6565415000,
0xcf05614e5b974c115800daf2609d4a17c4fecb3c6545695053170001205cdaf2609c5f13c42ecb3c,
0x170007e03a0b6f104016c603a001941704417458db33e045047aae3654ff27ee41044fdba92530aa,
0x494107201f1a1f057c6fcf43a0004b3215f92a0555c7f0024f921a11e0009264c438680015757e4f,
0x1b4781fc80330772a84fcf03a28c5307e517c15f1bf3d0e8001ab3d57e49931a0200002a9d20e825,
0xd94e65b6cc060003f187d8b612288f00166d857e61ee621800360d7b20580004417458db33e8e811,
0x57e540b649bd95006000081192311d08e4f494c245c25989cc7e043061f07786e66718420581f08f,
0x681c9b901061525eb4257e02300018cb45914e3a725d51b478040ccc61094946a058410973d2f9f8,
0x160598e87808c180025122c5c495f809458000cc7bdd508053cb4410006a2033d57e5192453661a1,
0x23b916258d9064f5708c001006b150560eb6bc9baf09c5f13f7210bb2cf36c0ec71060411ab3d,
0x7e0230016258f63b59905c03a468beb42e239885286bed76ed26d352a75510000b8ecf3f0e6d643a,
0xef3c164531063a30dd51a86d2033ddc15f92598685a0d7823348d4101c9958103c150496f60942d,
0xcf081164531e080331d2758217c06fcf55f3e068da42100024098270f5b02552609000daf26ebc27,
0x3d109d3758227c06e08c59db73f040390edb208c0030dd157c6808c00db33e045ea1c42311024,
0x74dd6df397089f01b8411502609c9515000cfe020e4540037de637fe6780e6b81e0b9be0f5ae1041,
0xd92de2b08eae08b00078b82de3ccacba0780018f642ea1e00058961b3458002e4b8d8f15800ca412,
0x9250d1e00074dd1df3971a04134ccb479f792d0e984581f0783188b63d90ae0695c48eb5c69002e0,
0x8c000845e1486316f6ec9866a486a09414dc42315059264c38ed5c1b72e1a478685a0928210025b,
0xb8f55468e5b185400023660b82e50991c586c47c0f1543957a92ecf468540035eb916258d9064f57,
0x5c2d60f000725f842439d7ae4dc0d835cfb402e3d551a396c622c007505472509d7ae4360d73ed00,
0xd8ecd64973d74540017a242c715000c64255703ec6c5422c23660b82e50991c586c47c0f1545e97d,
0xdc05472509d7ae435d9064c58b1ed15f11ab02e33f03c0017a5f7571600008d982e0b991c581f054,
0x94d77e02dbd854468beb42ca9509020d50b105400257b8d9d3f2e227ec15ebb5b3c540003c0ed5f,
0x23acf10000642eaba4ab626dc10000d784058a4b92b634699d642cf0ebb50e80072410424f04975e,
0xc6c3b57f701503a660b891c351f04046a4b22eb964185ba6dc624130017a5f570b588b00040ae57a,
0x252b30840008448daf26ebc2717842ecb6ccf0711645330dd504ccc1ab3d8e46d0f0d2320d44755d,
0x320d40e82194c44dae545283c0016258c2108400c9a5d1103a00269988c20d400348c8352cfb5bb5,
0xb91eab8cff27c3c0005e18f6ec986a530480be3b6543a96da010000db011411eab8d953fc9f26c35,
0x19b2997505317639a2e93a09cd59715e6ce1500015ae3db09f044ff7a8540005914c40db03c04504,
0xd84279a161cfef20e415001042d4b331f6c1785216e5d15800b9054410b52cf6cb885e1485b63ca0,
0x120130005e1486316f6e19b291a825530140541004905dc5d67a9d39943e088ff451f026db41b9a5,
0x9765b30415000353203a085f81d815000180a46b070136535e0f05415ae30576ccf01109c24daf3e,
0x16b070f433c186c1a8cc0700017d8e62c29aa86b1bc6e1d033060000542b05c150005914c151785b,
0x17c291ac300cc6f7c07b06418001946583f40d4cd7ae3b889f26c15db72909f6b1201c1781805400,
0xc9867198481106a1add912e92c1c2c090001785bc9899174210002b05c170036dca427dac480705e,
0xd42b1ce361bc6a66df0331eed79e2760dfbce57358d5308bcb26e2368310c00012044c1c7f0ac00,
0x771b0ef1a1b5ac0c44f2681a002f37e031d799b41a5c0c400358d59f4882252bb203166ee20c400,
0x17249084000845a090306acc72f81a1102b92a5c3081a0036b1ce361bc6a7c0cc7b9e2c19d80683e,
0xb902364193bcdf81601635439c606e1b5ac7c2c6358889f41c000210bc7e0840013c34bcdf8c1906,
0x738d86f1a9f0331ee761e3092e466e4f9210f0900064193a9aac3d024000481101c767070875e,
0xbc130005a0732619c66120441a86b76707a49dd0b06807000090481101c76707084237e25710c1c,
0x1b5f006466775da1ac1b7cb2c0741500013195ea04412494250541805c5914c1a0705ec98671746a,
0x7686d08814dc1b30e4170006c1a877060000f9fb0f442c51d10401ebd017000657a8678c86a1e47a,
0x41df008400b8ee26001e000bd2ee4d0700094650938ca06800c543e05dfb1403dc5010bd01e7b1d7,
0x684b07019775da0841b0789d6acc75ee4b6b023001280646b7c0771e419001dd7681b2750691d99,
0x7c0708ec641dc751076f7d8380ac001401c91c1e664217c1160700092a4b3342400065055ea14012,
0x80e020e4260002609db008c001385708c17045ea0ac500684b090c73041c07000745d3df39707c1b,
0x8f410049ea08c2609dd3774500512890c1aed0711bb3f0e5b20ef4154e4c0901c0037ce5c4109c00,
0x35c30000667747007df00bc00dbf400806d774814a06b0b000ca410049ea08c65cf0240005d07329,
0x5db53ba5910d00012d1955d1e95e4a664c80c0bf0c47c5a566b3431000d7b22d021c31000861f2ca,
0xdbc2c1b42072810c6022059f075c319455747a4a69430300341f16959acd0b00035f65b418d61c87,
0x65d9bcc66774680586b55f187ca4a1b90e7c0e14487c1f4300036c045ea2a82f051281ac711de3b,
0x90100485d1482374c2609c1c0001c0904e15df87e8380e430db02c0442b7a81c000657a83304412,
0x8842e0006e1c1a5cfc669a0390504dbc82c0002f07c147c06e6973f9a039136f20ac0007060ca63d,
0xb1f090f85e1c4d14386bc5d30af150f82e19af51ac2d8a826000144a1b31ac710e42d89f3f0b86d,
0x1742b0b000db1f8194767a82c0001719415659ea079030ac00ca63d0901004905174237aa6509865,
0xa4b6ec98250601c6514c09860138570b011411ea6542e079f895c4304c0074dd19765b4382e0002c,
0xe740070000040200c040140601c080240a0300d0380fe4391e4b9302c611882a1302804c4a11449,
0xb000040260b3180e4260026698cc10c00004026c603b0d9c235916d842c0011e3f0d7d942600038,
0x5dad50c4000e0390b557dbdb00814a6beee2bd3cbb02c473180891e7c36569485d842d002e9bacca,
0x6046b1c73e1de3b2a86d0c0260b5b25283b0c51e3f02cd94c4210e6b302600318c710557f635a487,
0xd0341139b30ec36785c20b000194197a81900011411eab8c65654ff0bc9f26c2e5fc144a2e414c1e,
0xa7711776cc1c650f43719e261e431000144a06b8ec6d1d419db3151743e0b060144400b40005c1c,
0x9800db065659eab8d030fee20c0ec26c34606a91e5a8a96e93bcc4b9c300025d96cc10d00018051,
0x6aee30798b600c02eea0ba4b12a2a70ac006514cd78260b466775da1adf2e23890c430174290ac4e,
0xa04db084001b86d7c2268e385e1f8605c001742913817194151c850068210ac6e1b63805400cb07a,
0x578796a31319c3e6d1c4085064390fd7a4b35b61b14eb3d1676ee9f510150007d91c7c5a56636acb,
0x949a057cc8570691e01700066775da1ac1b1a1f2e201de24310576cc1c650cdea04817c60820ec36,
0xcb9d274c171a01700015051280646bdb3151de3b1743e1b4750b0601472e05e4c925a00540047a4b,
0x479f092da0696470740074dd1080271a32cdbd1e0fa4b943716815a13a5b7d1f753c190006014771,
0x5c191401a12c1ddc32c4642192cca57a47d04b6441510f81e6e14e05c0068247459a57c02100022,
0x5a566b37612fccf3d97e622f0b9ae829829000d6d86cb3d97e62083ba2e1b34a62fccfbc0290005d,
0x16959acdd84bf33d7e622f0b9ae52982b0032edc03b0d95ec4db270a4b9415f459a031c210a47c,
0x75f092e50695a0322520ac7c0b0bd0b588b6ae1b7ca406400b76d9d84a4217650b400b2ac92102c,
0x27f54b2ad123822000c053f63bc56208800932496801d000191832e2011e948190001c064290891e,
0xdc4800fa48c490e6603bd7b1a47816088c40a5f494d4f0580058964b4029002e46402294ee258964,
0xb95a08829d787c6652293aceb1972058000b122d92c64d884216e2b2d990a4004399894c2200060,
0x1f16908a4721966302cd0a400459997c022001d37442009c1f7c016dbc3edc7131383b7d31c53d1e,
0x5a5670b51655422b897f6075cd8d57471c30880091c860b4002f4bb91c2d61f6521085b2c2b0035e,
0xb6eddd4ca90880021574b142d0018762add0b0006358abb82b002e25ff5c5d167b2829000290ac2c,
0x59acd0b0005fd7eb7430002e33eec1394e7b3c2900022685a06635e0a4c02ec2dd96d06358a21d76,
0x334ca5791ec73180f91cdbc295d02db175e5c99891c110002c93a47465980ac290a4000b030aed69,
0x11847e2b6ec981809444a485709815045ea1942f051281ac711de3b1b417cf8aa0741905853088d0,
0x62d6bb96c26081500001008030100501807020090280c0340e03f90e4792e4c0b184620a84c0a013,
0xef410f95adc41599668694150011c348bf3104b930c754df705560596c3054001f16859eb8b3180,
0x341cb03e47b719404d56a6805c00671a59325e32816000521401a90c6e1c33f198640e4141c5b2,
0x4b4e63aab8b335d3f18b5aae6b089e0840058165b0c190011c05c550b95b92da00844ddc64857017,
0xb048a246cc0a400d8ae82297560ecbb096a0980008765084003f101d8ae8d757529183236c208800,
0x4c8e6d46cc2c0ded49b84881700029ac2f0bbcb2b048e246cc0a400ba02660826000f526c9fac361,
0xfb711341a568bf9a019000179301d6811315741cb2510f95a323710647c08821560263d58b0a52d,
0x75d14701a6824b9955b0540091c4ddc6485726544cc806971b32cf3701a002cbb3ac52481a00341,
0x90100485d08dea1941574c2780c398a86b1c466051b26cc3b0c82007df7885f01b41605d9d06455,
0x140601c080240a0300d0380fe4391e4b9302c611882a1302804c4611f6ec981809444a4811ca63d,
0x6dec050000bc2007d04051287c2e31c46e6189f0736fcff61b91b2585530edf7058000040200c04,
0xa82804c4611fa4dbb260602511292047290401208dea195f28aba3e8817000144a1b31c41cdbc6d
]

private def ch_0_2 : List Nat := [
0x6514c654ff4175e994171ac669a05074c2e15416c54140f81000001008080280c0340e03c0b18462,
0x300d0380fe4391e4b9302c611882a1301311847dbb26060251129204729090100485d08dea19415,
0x11011ca63d090127a8156514c6550599410694c57c01e449d3004000040200c040140601c080240a,
0x40200c040140601c080240a0300d0380fe4391e4b9302c611882a1301311b6ec9825
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1148 78 0xa89000000000000000000000000000000000000000000000000000000002aa40000000000000000000000029000000000000000290000000000000000000000000000000a890000000000000000000000000000000000000000000000000000000c9248000322a90000000a400032aa90000000a4000000290000000a4000000007fde000000000007fc71bf8200002eff8075c447314d800007e3e833c00000007ff8000620c000075f447395fa80000000300e37fdf58c1035007fc723000000087efefb2f7d77ffdff8003b9fb7f17fc000495beffb8007fffdffefc78000007db7f77ffef800412b6af78000003a5555690000005defefff8000003dd3bffd80000011303497bcf301b03dba7b063c000003dba5b6e3ff0007e0654634c020357f84490aec000006f46494ecc23000317034b73cf301b31f03597bcc00003170338790f30007bdfd9dfaf00a84c9aff7fc000000612d8dfff8000324f9de3874aff9c849f9d5eff1bf27d2de3870056100699c1874a1a7fff
      ((Nat.shiftLeft 1 33, 0) :: (Nat.shiftLeft 1 48, 0) :: fullF) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x144540000100804018080280b148541668c6d60d06db715a0c24945839c4191b67141f0cc346b852,
0x8340013c4ca09c5001f17b84816400008030140601c090300d03c52b7ee0b86e2aaee33616467e94,
0x7b1df125e62ca5f5760d1bd37a9e41aa63a291541f07d8925325a0d0023fa92384f954206558cc9b,
0xb8000906a621d5d8b2e00023f8e12fb7c00836538fe384be0d0006f1c24190d2f2caa297d4c94c00,
0xa141238994b840073dd15bee0000d85919f36000836aa2c9e6b81ec77c4983400b7ee04be398e888,
0x597acb82e5f213847a0830361e1834aeaaa5f576e1532e29063f1bee30013e4be30b8800b8056,
0x97d5d532e28fc6f1c135486306906d076336b8a924ea88a904bb9d18596f8fc0015456a79d95daee,
0xbbe2c1c06d8cca9952ee745745da9ebc00021d3578cc490a55220a128a2abbc002f0af78de0aa8ba,
0x2d8c4aae44bca629548fbcc005314a8b69d4817579df62cef2001d974456bc400b7ea6532ac98e62,
0xa90004eaf3a9238bd54c52af2a756d8e000bd1e37815130263bd4002d8c49825523ef4001351d1e3,
0x95470168a2a7a3800238bce62bd6380014c8b6f32e0b792a471b6f3002a491d2dbcaf3000c7301f6,
0x970881d4a12888f8aa2b1beef001e07e4c42ca3a8e488a98008e2dfa995d532f0989e0bbcc48b295,
0x5325a2dea48e00097e5aa9aef311e35462ca54704845a8e5a463c1d04ce56ba7c09d156c25a0023a,
0x160516def00026298d51a98007bdec4beb05754c98ea20024691d35968008fe384f92f91a47a88c8,
0x574922589726e64bccacbc07c1f624bc000aa9e9486f300259312421d5378ade5484306928207457,
0xa9af0aba5e4d649ab47c1f4811e2482b23e312f6970a123e2f8ac6ea880025897892f600151996ad,
0x1f481bda4897cac8f8c497154bdde577d2fbe0000c28215c58145b76d41d5a5a47242cbdc00a883a,
0xbec98286fc58cd7ac6f0002a5970c4bf0008962a276fb0025c77d54be800aa1de54ef900249ab47c,
0x16051a2db7076fc001ea79d20be00058cd79da76002f0be1358b06f1c1211b63326eb097e651f07d,
0xa55df14430a0afe0012148249920b9954a123d548bddf1e030a5682146fd000d959676aaaf836164,
0x2e655284a2bfa2ab7c70bf400abe482a55f4d470952f17e69e5daff000a1289548a870926484f8b9,
0x7e8b9abdf9569fa002aa97c6e1b6f8bf4555f5d171974169d4124367e9e92e4507e6fd002fd7a6ff,
0x5a609db608009522aa78a16096a852fe0005515d7d7468267dc65d065169f6689d43484954e19,
0x37400284a28aaff000c443afe54ca2274a9ac07c1f6a389a404ddb145582ae01504cdd63d86044dd,
0x77a55311e44b23e9007037400abe484d4704869569051a0aff956fe374a97aab04bd2d698f53ee4e,
0x78dfb0c2f00003a122f098951bf2fdbdcddb1a2cb1d35924788aec8374001b86d7e8dd2ca5454ca2,
0xbda62956ffa8800a88c8314dd7bdec0f4414befcac24953262bc0c4956422848f1d62f8ac6e37400,
0x8de2c294929862b2e47590b000007c1f6f6bf4005455d996fc0006e1b4709064b90c7c1f4b92ca5f,
0xb205515dcb67c5304a7ec0000ace8c0445167d90158109fac8002c68aec7b222b0024c1b88021c7e,
0xf93777c31b205515dcb67c5304a7ec0400bf700312421d5378ad216941b070f26b5aa108437942f,
0x99300c06aa8acb21d5258e63a20cc42e6f67ac764da41c00001c1218e5a52c8ca06c1c7a63a6b54c,
0x9909b2a55f88af31b4af92f03002aa8acae2be64c053692e4c1e702001f27c55fc04009889726e59,
0x7d431c00003b85515d9f04a7e5fd70740ee002b3a30111459f15a7e3b8e2654ee0005515e18c1000,
0x7d46d0c23357e3fb870500300c086f1c1216941b071adad7032b9e97a03e14043128ee90cc52f1e4,
0xbf04eabab507305932e18cd3fb8c5714695b840026d5f8c2e21f2e18f2e1000c52f25925d568c1f3,
0x2398e888220008b2331c1211b6392c8ca7a63a1394c4dddf0c28215c51a5705003022b86f485e9,
0x139f37d6b5bb8300723fb823f002e19889726e59c155dbcdf22c8c4222fd9093779432bdeb5072e1,
0x15c581468c7f535b8400c003a110484d6e19909b2a70198b022f0af2f46f1c121965e9aa30355afc,
0x486e12b0da599067a67ead01c0f9a579d35bf0d8ab8573667bb84009909b2a4938886d92caf974d8,
0x996ad8fee19889b990ac3696641aaabce7ead1210703e695e74d6fc362ae15cd99ee3f003021bc70,
0x7c1ed10c337a5a541700000571468cbf0002b0da59906ad2e1979517a1ed0ceee000d95967bb8400,
0xaba2c36565c0b03bb8009264692081c18004853579e9536051c0c0041676c0800c00d9596b3c0000,
0x1404d77cc4439829a5b1456b8056875b981751150024c1653fc0000376a2a8800bbb000e951c1935,
0x54f036c4113b0e565915002a977d37c0c00439b11596e9ee7d04014615b10019f750e06067d6c400,
0xa7aa85a9760025fbcde713ab5a081c0c1a4076a2ab2392589726d4cabf00321156baf17e4275da9e,
0x4de438e5db1b44e0ca33794a9312b09007da8800a7aa81716a851b1000113b19f6596e04e1466153,
0x9ff090017643a7bae412054f1661760010a42e92c20008e6401b47d8ceb02a7070005a17214a7d6a,
0x4df086901d5d9ea9106d8cca9ac12f1f47c69a5008709044ec395965d8009ec10359859f01447c2b,
0x7ca4bc0300000c4c1d7616d81753081596e691ea075c3085a613843ad5ae09d7600214a7c535a475,
0xc0176aa655970754dc9726eaf1b48c8e60215a2016e145a708c0de50caf7454001394cbdf03c0c00,
0x13832796a2002559709b5da4991afd6c4004d7055d800c1935aba2ca546f1c121146ff455b154ea2,
0x454005d8ca311b1926468f87d5d8004d62c1c2a8c1db1001b1552a2ad41c37646ab2ef5d89b5d800,
0x7485a19603688cd454005d9f27ac4e2e682834305d800455767c9eb138b983430a0851a55354fa49,
0x6941b6b43e0bde56c4001557d5d1d25d8000e844121514545515d9f5db064d6ae8b06f1c3005f5c6,
0x48539fac8001b1aa537bbec81559f72c1214e7ebdc000c44277eef0022b8b074834000ed258ad21,
0xfaabc019f154565bab39fa900410e64418065876242243800044123818d648ccc0000b205567dcb,
0x4b00636443350e0005515ab3a31c27006016a14a405e47e8f54c508a9527cab73b11f002c850d25,
0x7991f0020d1bd211c1a5bfc1b070f36b678bdd0e1343bb210e0010e0c4427b6f96a8f207c2247d9f,
0xec3e0bde5c0000136efbdc002e4ca3111f6941c626c87a8426240050c3e985f254989000350d82c,
0x7ad2950eabbd8000cc2cbddde328ca001ad626f7c02c80cc2c77efa552f695589001a5b201cb2000,
0xbe82d77de5b7cca002fa15456ace850441060efa0019f6e01214e85be8009565cbf65c000b9311f2,
0xa420b16e5c00242aa63a551df7952f6240092646c187d1f23e6241b0741e696b20d43632af697154,
0xace74688553c4686e28614e74001eb7c4b9bf40047a5c67db80441214d699d2863c6f60005515a8c,
0x44cdacda215468195d28d80060cdc6619604f030027467d8315456040dca42866067400011048cd,
0x3357d689d41945f84274001ad06c1d079a5be8350d9210b6aa8ad251d5a8626fd47a74552364c703,
0x7c5dadf0500011048cdacda2154659d2106945306c1c9fa740022b8bc6fbf4000d9210ce2b7b525,
0x1b0710b708203d1a842c00183050d9210cc2c77aaa7fd0b17e8f42c00b2042135ed6a9d7734ec,
0x6d0b0027467c5515ab342da50d9210cc2caa9ed7a9893b16e661ff04d6965ab74c51e89a905510b,
0x88e5acc555d2107005332800044e563d8c040e50010b7c9eba9e6857c6f99eaa2c8b947ef7696c8,
0x3290e2808e27236bf5251d47442d360d6a7895a520d3106c1cbfec8ad678aa4311084b311ed6a9e0,
0x4f249a713f3fea0a697039400790eeabc714fe494dafb4c5e0396b315574729c014ce5002ee456fc,
0x12152bf1a506c1c6b6c8ad6780c44212daa42022aaa5f79de87a4f2588d81415f394bca9e674d941,
0x3ce4c42d9f15456ace8c701c23b05a182b7759cd1750b000110498d330166490b001e6790bc3fc00,
0x43800bf1a506c1c6b6c8ad6780c442135aa4201f08aaa97de77a1e93605057c4a3fceeabd3f9246f,
0x3616514695454002247d94a30258975309b9a6e08cd761593f23295882f116d6f81915001e97c8af,
0x4c5d1bc45657c4d8cddb1b45b8c22025d410005aa789d2a6331b630814975be694c4009253e4563e,
0x746825d03078589000bc2f4afaaa5f79e5e321151c135505767e9f31b5568c269259760029514682,
0x786e015adeb76dc650e163c106856f7605b181a2332494fe0b82889394004d53e9258c0005515d65,
0x48a488ccb257e5f5d8003950b111514384ead41c692db5d9eb6322cab989a5451a08d8b8c3010c4d,
0x4e454556257d745d47185a45400a54515d8bc2f4af3225f505151c65d8cc93454007aee33611f,
0x9488c7e85676a205c85b8191500200749727e80026c938c25d1f4d88f989000555f5d4719d216976,
0x232ff88e2625a360022cab921925157c8bc2f4af3225f5da95145898cc714886d1e5318c2f125d23,
0x5682a0f8806019851186b2a12833e81533e7da4000258978966b26a74002077e8567e8001c46d,
0x5d8c89488b4ea36922747e87d8f8d9418da59a7b454007ea2e23c9324223a42001897074e0a199fa,
0x9d1968b94d23c909a61b5bdfa000d9596b3630001115145535632497c8851e08d2f0bd2be2b97e5e,
0x5bdd686d4c284006619604d980014da8d6f75843101adac81ea40002f0bd320ec8fa526607d22c13,
0x284005d9f28f174745d258868a65a2349fa002b3a301167c5681e0a168607e9f2a4198342a78f0a1,
0x925fa000a1835212840092648214782ba5e630a11559f8048b7e94da8d7481c535c210800901f624,
0x238a78be991b8568baa026e24001fa8ad21920ae97ca12808e29e2fa646e15a2ea809b284001d078,
0x532a014c56832177405a890005bd7085c555b20ba40008cc9b626302f1207c9aa57d116b589000a0,
0x834ae2bca0abe68c069000249920aeaaa5f624a02389c29e24974763623e2f1f295ea71ba90a689b,
0x9e46300290926482baaa97ca1235892808ebba5d360a1000a1890a100072226a78f8bcbb800486aa,
0x6a94a890002b9116a94c529f22f0bd9ad890008e270a78ba9926c5515a1cace8c3505aa3e050ac63,
0x17e43a3d1b340007c1f12f4c894b060008b8db05000ae2bdf1a400018e3025d897c4bc2f4af44e6b,
0x6c1d079a89e2b2be923a425f89085c160880460156b304706419116a840660d0bfefb2825e850ec,
0x7c9f10f8d0000e50d436456fc284d0486aa8ae0d2b8af1e4a099eb0c04a100249204798ac71489ad,
0x1e4718b89625c9b9ad4a269aa8bd0144c8b6bc6358a9915456a3131870630003ebcd0e9212239400,
0xb5207954c4a62e39400340bc2f4afaaa5f395ad7c01b0741e321a59e2b2be836485239264894881,
0x2bd08416a799e686a9364c09b9222e4a063000aeaaa5f974d82e5b1c02496b41b0741e445a5be9aa,
0x12de339400932671bca0834ca002499213f284008fcca2843a0ed43bf0e518d520d5a506dad0f9e9,
0x8889d2ae6fb805683e1c8816f16dd843800395c54380015c581460f40400bf1a56301b072c8ad431,
0x328bc2f4afaa9221bc701b5e74395d42de8394ca0025e404d84390b11c4ebc176506825588213674,
0x459f15a075bc5a758ca001ee0f85010dec284caabd5f97e652be4b9a06f2820d284004feb057e64,
0x394e5001705fdcf129e47ec31454009313f8cc824f88d6323c90cca1557481d705fdd043800ace8c,
0xbfe1badd7239400155655f59f80c1104915a585a81da104ce5a09d11194f66aa3384e10004e48d0b,
0x7e882268e1ace8c044ec67ce5158e10004e1298c78d15001fba084a42c000c5e355a209ae5916d5b,
0x16a89788f14c400630e178e6b558e1001c511dd4719d116930000565c1cf394006a9a544d228ce34,
0x4050e2f0bd42c4d0c515ad41c394e1714475da0f4c50636ae13840078d568805b7628776d720556f,
0x90ea74fcee2941c861a515923a80ee0002c0c6c84c400ad68207031695e3489568d2592810e0025e,
0x29d5d976fc6a8d8445313bab53950e070bc6964ca9d22296a0c1218234895b20b38400129e32f24c,
0x81c6519ab3329d6046a365096b32e5b36e6b3ae7b3ee8b42d14380029ca0a82ee3b8001bc7038492,
0x5fcff69438504002489f29cee14c565c20c85dd0168ee000d86325d9788e4d800b48ee8cc852360a,
0x926ad4fcee5753e8cce1002fc6aae4445314d8ee8cdfa2354143aa0588ee000565c0e5801d0128f2,
0x3894c106e29246f930bc2f6f0418da59ae13880039685048e2650e20003e140437b0aeaaa5f57ce1,
0x8b8bc4a64c9246f3880038afc6b41b0741e419a59e2fa0b438128396a0ff09d1b6d0e20004e5765e,
0x3b80048070ab239530b297ce5000aeaaa5f3883d51efc6b41b0741e41911696fa6a82d4804a531e3,
0x1d4ee2e486ac14c24a60218004beac8e54c21a652808e27268898c4318a27ee6e528860023a9092f,
0xad063002df94c70394b911c4ead41c376ac8e54c2ca5f2c8006b5a506cb9002aa8acb22b1fab7e2c,
0xa2c1d374002e5a40e8b2001214824628400418da59ab42180018def284e1389ec104862c90636966,
0x2649995138800630e10cc867c0e1001a57a105384007b0dd0e98c7b4dd001ea3616415c58145b7,
0x2ac98a634b8a023a4892afd1d0ee000867ba5aa98e226ce51b64892935218008ae2d1e478928e5,
0x3fc00418da59ae136800218333b8b82b1e797a5d51486000ee52e64abe664b8a023a4691efd1d0ee,
0x526599588f25a2937400374e1218d9594b7c0aaa974da3fdee0e8a179c860003379d46abd2e4a244,
0x4dcff000758a6a91d87c3123b38400374811b47f8b4928b20d4f6523740091aac910751e63a311f8,
0xc21a46981db6cfdc26dc3b1984d8008085a5a9ca4c4001557d80dc67485a438001f47c940c478a3d,
0x1bc703fe298a137788c47e12ca9650900981ee622390ea56fe145534c456b7a0bb745b186155a56a,
0x4d8002e5e716448110c5a904e0c8dd922af4d49325136ab2441d629aa476312a57e149374003862b,
0xb1ec9b2936506ad9208f2047aaa62d310932423e9bd2c535f8240008348e24a643849450400ab2cb,
0x3fc002046d8b60d26d5199136002ad921511b47f8b2524f4dd000902e4dd0e89000035285f1b1a2b,
0xc8dd1d0754daaf3fc9b2662d3866d1bc702a95c8a2ffaa098964c478a3d1247b5da95a78516029d,
0x6c1d078360d6faac9f10b4404d9250ede23123e7e12c0ec00c0d76046b34d8001643a12044316a4,
0x5265995aa5544961da2c8a46f1c2ff0ec00bf1ad2e41b0741e0d835ac9f14d8403fc003fefc6b4b9,
0xe9ad2e5aa240f7921254862b0ec0091a444949000090aae609743b919251d0758e8ff16444311f8,
0x16c61856835a8f0a1141002fcb21a506d36000903dd28496483fc008aeab1b546abcf7001ee0edea,
0x258ff0012e376af4d54b98a60bd6f42388f24d2c83655386501bc704387b90295bf85154d3115a0b,
0x7a8420cc4379d36120447aea43143250646ab24452c75992af8e9511e4c4835e01bc70526ff95a29,
0xa110100246ab24452c75992af8e8794062d8a46f1c2ff4040025c969c25629cc4405eb71501000ff,
0x8346f1c24b314c4385fb4b2a5942402087c4ac7b8a15743a95bf8515813115a0b16c61856835a8f0,
0xecff7b0420cc434050eabd284ba440ec0052d469810e001e74d9014ba48abd4b98a6024c9423a55,
0x96aa63889b3946d9224a4d43b001ec7b65aa98e226ce51b64892935404007b9f00e8ff000c031cb7,
0xad01d5040014d7e84d3100057160517f52b0001e465ae40400966402607d8d4ee0003b404ee7b9f0,
0x1f47e966282614d002135041ead01267c551861282c981f47e8d541002b29e12d072989d520041a4,
0x8f5b34514d0006e482f81c10a5a4ee69288460f53aa4f61101590008b69d4812d64156001c382d18,
0x504006bab4040123b59f1554d185564bc7d1f283ad8304b564aaa2b8dd0a1d4f5524b20d9e431118,
0xab9514ad315054d06c1d078b26a2b29e036484304b427aaa2b8b569c0c7604a37a1949371e4610ea,
0x846170d64000584c5310024e80501b7ab29e030072dd699a44682bb6eb49eadc0401363d4d00135,
0x699413d6ad53551236ae2040006c1d691660017519df61396406d1a69964001aead10a049a66919f,
0x205560022b8b4791e141abaad54541001e72cd69725da16964599aead10a04012691905592d4bc81,
0xab953a8252411019e1530013d1ceb5aa02b54eb854c0026c994c541482f8599aea36b442851042b1,
0x1696469a88085538dd2c6c114afaa3afec1b00810006e1b63454d35ab95135659614ea54c00ab551,
0x14c56161cb529318454c3f9a620400a36b414410048ed63d90ac413af4304b54a5a4817689753096,
0x661e23a954612ad4060d9c4a75500014c5854d2d52a9859000ac9f740553001e7598b36b90a69081,
0xaa5546bd0a4616c0741ec0c1233a86610dc33800ad1c33b461ad96c0011a45daead1b34281004914,
0xd8a1aaa2b2cd6433851726935a481001530c12d52a985056925d4c725da8dc5a4b077751e4154c4,
0x19cdc4bc7dad9af8f8e909d8450400c0c11acc55a2db85a5da7505a338000ea5aa9848111eb55881,
0x338904952dab5439814aa6169725da16941156b304583040dca19540019f86618044122aeb3a1a2d,
0x531617e7315600081bf1ad2e41b0741e468360d4a1beab29e2aa8ac2d101e6550535f9bb20400,
0x5d8e05c005d19f74811048679ed7f00055185c35d000732810427e071a56983a099cb154616e964,
0x120447ade75a5966c67e04012641960001c099a66c4005fe833b41767d90154dc9ed960659600011,
0x811083310d56745db9f81c6965aa992e52e9614564658810001b469a676c00040ed645d10003a,
0x7855224000559d19f9fb001eab20427e8007bcb910c3e7a9ef0003a1104ea91ef000817b5ea0e881,
0xa20ec61985050f6002fc2e5a5072b59e1fa0bc907ec426a9de3c8f61162b496ad50ef950a5231661,
0x160516dd85002780a0f69f8531597eac68a67cdc05e885f5ba6f05b54800040123b6b167c535a574,
0x9f09000164109aead28d42810049a6692b163c215a413548f67682b0a05a9e8f6001646596400057,
0x120447a9e77ad853d8531597e559ca67dc41085a044126b90a699a4ac4213715205e886702b5f413,
0xa90c554ca15920d8b13d4ea52658005455c566715900091a3e4b10a000330b1de3d8007bddb2403a,
0xbeab29e02d101e155053159b8284000e8447aea4315f75920d8b13d4ea5267000615ad0e844b8dea,
0x6b41d07afa24000204c031c900d8353d99606c1d0791a285ea7783a0b6fcbe881000a1aaa2b672fc,
0xbd9e00f1960009f29c929b154002ad284c4bd1e25292aaa4a223e6e284007810a28400ad68207042,
0x3180014c566e1ba0012091a391c19c002aa8aca1834741d5548b5291d8796bd962223d1f196000c4,
0x4aaa98ea3d4b47c8b55483663ab54a530972888fa6169725da1694187c55186b3ad8113b583a18dc,
0x6b08e09541970a2000a223e5452a985a5c97685a5057515679acced0468660cdc28800658c5319e2,
0x9e4eda18dc60c11336b3688654a400ab4a2956a95287a1dd2aa62375a497725da8b45a1e129ab9af,
0x8acb36e8ce318c028a4691c74288004b529288c47910a28800835295a69852a629808e4a40076975,
0xcc427eca2002fc240a20cc43109a576dfb07090000b96b4340e42d06c1d0791a79ab29e040672aa,
0x85e837701205c65461bc7905b4b149a5d18002b4870ed5d6833380006c1cad44e289ae6ac2031800,
0x14a566634a4007ec39671e6aaa2b54d012cd278b145572609b4952666c30247338531597ea4d9f,
0x7ad012ce52504008ae441ba45404b393941000531593184492ab93d4ea01a607449d9cab5a43f12a,
0xa72ad508f890d42001016594523aad9c4742ce47aaaf8710009766d2cd960025eab93d4e9411d127,
0x93a4f1cd42001295055c50a2b912ab6706e5148e79e45404b39c541001c4b8de649d4591e614b4a0,
0x1b5a608527284701d5c445cc454aa9974945163308400bc2404b1c4001a4be021548210022b9112d,
0x91a391c0210022c45d3a65800571599c596239520020d8b2524f517001278b15c565459b4a10019c,
0x2468e470504001c2a82a4aa38518002b59e04e0c81e6b9ab0a11810141300c7785015095265821,
0x90dc4bfc9dbd0c49614a302ae4f47849ef1599a45d5ab3f29d9b4ab2ac001d070aba3390cc046118,
0x8b5eb7daa45d52998e98bc89714e37a152c3b6b646826451b32ac00671414b46e1b518ab6521cea8,
0x746b4200008ae0d8b117ab6461e0801fd028b6342a49b9508000040508ab8362c65a464e87849ef1,
0x471a60f5ebbe0b32ac00200c7472ae978b3b8c3d49da68ad9c200002aeb2a081e139ae6ac8067156,
0xa08405092d566f17d8f53d175ab69d238a79b5960004e4bd5d0f447a0af17daa44b5295d69d45c00,
0x659459826d9b8a72a1318d235ad0f504012358d360d8808cd3001eb691526599600156746b472800,
0x1f23782d49186f0ad8c4468263edb3949141d63d28400671411b86d2ad17699db0adae6adca50959,
0x46826451b34b1498dca1002629808e3d40049d45286609b5dda15d929ca8194123b62d9859f1d879,
0x10030564a191a392207420e47301e1550c48b63b1d8a1001174b69814ca17ad52a15d97d8ed5d6b6,
0xa141e0401260c80000a1aca820784e571ae728270e5f75166d254999b0ce1597e67e830481728400,
0x498328400200d3aaa2b3d4a1470b3b8c3d0b945699af6b1e6984270e49a2a0a086304ab4565b0f4,
0x2859c504ab28400aaa2b2cee30f42e515a66bdac79a6109c39268a828218c12ad1596c3d28507810,
0x23426d318d68dad07c3ecd681e7a1687c00102272348949b1f2352cc0090ea71c0a0ab4ab0011c,
0x729592ad012cead1c2a81f0a82621e964c415931860922cc00ad010048edac58467c5e3a974a20c4,
0x138d3000531597e67c1205cce52a82a0c4e338004c611248ce0019c5046e1b517699db6c42b6b9ab,
0x49d453011491e616cd2d2612c8dd6c00101611833a8f478d0a50800138410f5d97ae3845c00a0a83,
0x45c006b9ab09c2533a8dad010048ed67c555d1c316dbc34c400c15945eb65b16950a8833800b8de1,
0xa144e6bdac0957e372865a5b85b11700184618145f8006edb91856c0019f60c10372865a5bb6e461,
0x3381d0791a6eab2100305b02745ee3785e60f5db0e5d9a15753b679284006a1af0f56c0011704412,
0x4bea4bc5eb98ef22cc00aaa2b8b13a49deb31529a60535a517076b45fced9e4b3000f5284b3aaa2b,
0x7da9d5d4ce000ce7ad012cc276b9a8074b30003d6999c8ae2c49cce002b2100b3671416992d1383d,
0x8de464b1170019c5046e1b52ca9517aacfe4c5dd31117001181e2ada750226e3445c001393e532f1,
0x4983338004a93da36b4040123b67567d695d1daa205a5094d8ad9c3b400bc5f65d5146cd4945e0d,
0x401260d170022cab99c300c5729e1100ed001eb404c5acaae97a634a4400c13a338ed45dbaad010,
0xf42e3b5278ae44aad9c1b86d72a45404c598d2945cfc3faad4c470aa0ee1f0c44121e084006eab4,
0xae99f155749ecd3064cf3a69d62c7b4524d1f00078ea54b02600021200a12cd1a0982b471ae6acce,
0x97a6352e34a809840c261f0805d19f72c115a58eadcea2840034e1305d69642b737080002bc49ebb,
0x5d27b34ceb97a6352e34a809840d040987c2007c0001105e7b6468367867332079487b2cc00464c5,
0x4b9033faa09814b1f0005046e1b47c2026298ef4316f07110a1c07c0014b26a3420000284b367c55,
0x34c1933ce9a758b1ed1493419000b39399f1ec555d24d9ecd3450193a58b284001f22b8347891a2d,
0x1f1a4439278ae441b86d8d2a028d03098a1316632681967e01044171ee7ba0e0719c19000555d27b,
0x52d0e951eb580c57dc260013d0992e1f0197ad278ae451b819000f55714ba807c002469107409800,
0x9ed7b356b72840091a395064720e2d302a3258830012e91a44506471e60d3022d5507c0007caba33,
0x5521c5d4d3770d41967b200001b8ab20234280989c6598791928455197041a21c515d252080001c3,
0xa09d1288326c51c0647c098fb2022caba335046e1cd0eaa243580c57dc19000f55714b20c808b496,
0x75b50843d76c340cdc971c5e06400690340cd9c725ebaa96908400714c60843310c42559a676eb2,
0x50c71979f7aa0c71009da91f895aa348d4994a3021021000860ecb8324817b09006457160516141b,
0x6408c4dd6d565f4a756e47889a469c4355c2cab5070210025d084b979c3a0840048036486ad9208e,
0xaa8bd084b7979f03fd51110e2ab6597e1211c1355244159aa89024a616b46b8aa2a52c0401288d9f,
0x8060708810010d44987200006be910a07c001660981c9f810049900ec00699a443426001eea41f1,
0x8038d910427e07829ac98a15c5104db66846220c0006c1c616789f8100499167ce35b4806bc7c,
0x15c516d9b55c462721a117c139f08600083044129f81e0a6b215c516d9b55c462721a117c139f083,
0x2712e4a2568b949284000441237d9167886a0a835b571226488f92e4a13880090000cc3362b22400,
0x1556d9edb770e83731dc16ce31785f621bf05567ae6aa97828516b7354a1bf47049a4028400ab648,
0x6950d4483a78c836c42b240a10419138c1a62090000a115c51615b607862629a104ca1002b267c1e,
0x59cab2cc0097546512649a65b274b2002776fdb117d74770ab0025e97545284002dc3b0bc3f205a6,
0x519e399143318002bde6784452ccc461e770757159d85730b30001c0ada6310006201d6159fa0455,
0x5d0d3730e359cab33800310299f8c400108449a63340006c296982900010644e3068b32cc00974b2,
0x79deb2bcce0002f318af799e1114cd2ccc43381b07ab215c516da8a59cb3001859f99f071b1155a5,
0x2ccaf33411049e6784c4114d53701b07886ac8210027e05db1370006459e226ad920d24a2ab35400,
0x5b49c73a7017d6068aa822540920b300304572877546a1967a68413240000843310c42240ce0bcc6,
0x9223e4ed38a70e9000b35c572a20e466d5c9c49c9c160aa070502482cc00241bf6d85c7615c86271,
0x6d85c7615c8616d7385f688899223e1b53881089001715ca883919b572185bab973825a485f68889,
0x599a66942e4483a6a5ee78c860feb29e046471e1788bd2beaa2c8b737ce097993515592cce9241bf,
0x582648749c19400798af978995728766dd5390691946aa25a104cb2003048589e266702640006c1e,
0x146516662cc002c86597aae998af49d607862baa1341cd40944b200099570a8a1dd51a4651aa1a,
0x2c8ce0b83a318d52bc4678489000b70982e0fc3a2ccb25c683119e12bd7297a88564e4c119b570b2,
0x6c1d078296998362912040136d9a1188b200011048c4225859ee7e372b41541c6c5a66958e47014,
0x2dc7c000ce0996d0ec1c1084d9e0e96bc7c080607087c00112435a73a40006c1c9f8c60005714585,
0xa20f35c85e9223e1b538810ed001126bda607c1f001e86a8cd3a8005987c716c8694426a90879de8,
0x9224a208f5001281b6fd8be041c8ee0001c31881082b5048466bde1781e2200c22bd6e38ce4aa9ce,
0x1d86fd5c17e712809c3baa39224a208ee002b59e15c07a7e0488038ce4a217217a1e2809ca8cee,
0x3ecff57287054f138288620e33b8009c49ca8cfe4a13b8be9c1c8ff00248928823f8002a0a09c4fb,
0x96923d49c5389e9c5e12f425002a39c0fe58071aa0f500046565e1788c22f56e738f50ad1c3b85d,
0xaca8320dcc078e30ad672ac25002aa978eea0a8320ddc7315c37ce30ad1c5ac5f17860620153c2b9,
0x695e8070cd59e770ac0007c81085a63c10d201880ac21000ea7143a2cc1f6a4ed6990d094af78446,
0xaad274a24a20000694ea0acc610810a0425000b75b4d809442a0dcc37ce30adc50e8217716b08400
]

private def ch_1_1 : List Nat := [
0x109aa4481f08ab612dc05c5e0169d775860115a278ce611400201a53a8253184238c1064425000b3,
0x2f4af390c1aaa5dadd523cd445c981ab6699ac8f2561b20400696b3a318c06c1c318ebad67804191,
0x30587aaa5d3f0f3ab481000ad416aa975f351945512af9a66b4a06d4ec958c24e4f483001e1781e2,
0x99081001e1780bd2bcc1aaa5d51944abe649a66b1b47127495888830001c31820ad41220de1204af,
0x2764d884822ac00108466a48120cd92b676aaa5d7d1f351944abe699ad281b4714ec9593e2230c9d,
0xa0ddc934eb17d339ee9e06950a101a000d92b702aaa5d7d54651544abe699ad281b471256308893d,
0x306679146f1ca4d4ce3026269882a52586116c8aa0e9f3ac8f9ee273441a001449a620a94614e1cc,
0x96c9d3340051945abd288acf71c41a2be6791472935338c098882a51845b229cc8196706800069e3,
0x6a5daacaf49d28986af92ccd260a39b14e8b2301b81a00256a954e498761fa2c8c1e31bc9b2c632,
0x156b308463064eb0ac18001095a1c2084002ec7c0bc3f0842531c457143a07c81aca82079b72ac83,
0x44821001a54d81c0bc3eaf01814c567319f19011aeab3aec676f9bd08818000c604012a059167c18,
0x440ba2edeb42cd82dd1f784cb0ace557d6253e7011400489219202b000b12c1eb798d80880018c19,
0x63045002b2a081e6b4180e0330b0376a823115af084b12c1e67c98c449ed060000f82218c192f8af,
0x9b8d1001224924b34000088d00f9126bccd001ad06c1d07afa0e02d0e5e67c4ac1f000108373d9ed,
0x99d3b56e9835c005a167754d10018c3616335e7544023334d0394d1abe674ed5ba60cd000932a55a,
0x399922b8005e9777347c0007c108310dc456a8ae420cd47de60e0d0344d756a984f13b92c45002af,
0x4f13b92ccd000b969442421aa2b8002c4b0114b969442135056a9087b6ef2b9a25a07c114003a0db,
0x7ac76000764893ba60760024892c871be4a8b22ba618c31cb7551e18b5321da501d800340d756a98,
0x758557403e6bc879224b3e06f6b22b494cd001224a22b21c003347656a64abe67488a08ae664a0b7,
0xc4376a8211d96359ccd0e035341d878dd58ac601a9d021d26abe50a95463f9572de611d8007996a,
0x2fc4a785b4100276a9a8445477b65d2d0450001811463064be2e8bb2bcae1da907b835060001084d,
0x445aa101202ba9a25d891d8005c96f768ae001ed482ac8e49b1c6a01d8007c506798c946c637ca5f,
0x89c781d80097ca727c76a8e58335ed48247ab08452a9c1d800444bc6aa69101e278158334002fc76,
0x1fd432308f6a22344daa1014a7e26b5242d000c1309f0979061d8be2e0c97b65d4808e24a4791088,
0x66c40001ad06c1d07afa9e2b26e82d0e03948c451d863064be2f0bd2e9f07b8c82dd2194a5d922ad,
0x391946659b05888001151dab73b0e46699b0547f00172755d81a47600040add72605d8114003c4e4,
0x32e512088521208a75795c5d6750553200018c2b084ba6bc3e1fcfe2212312a517f0cb1fc001dab7,
0x73c55a31d6170d700123128c87f17832e5120884820c80025f2495f975e5360cd001126bd5f129fc,
0xa00d70019466d99058e80007f304c297a4a335122e9af0f8c835d72adce46519b044156687f001d8,
0x29ca38d62f1e0a3000d73a2cc392e5baacdb9aebb3ae7bb2cfba2edb42d1b48d89749397d125c4e3,
0x1d8d70f946974d833c63794c20d400448b797a4a28e18c116daceb6350cf8a0a055e1e78d6b33c00,
0x334a727cd85866a2fea81c07f156178596f1fc00accca0448467e085ac7f0004d56a6b1fc380d524,
0x2164889cc123a5e32000360b77925e32e513f8c2320a627a6a3200018e5f304c224c9b2a65e92a5d,
0x128003356112800abc35a083848c7f448ba6bc3e57c4a3224a630c10ade30d4003225d7dccb94482,
0x379a23280026ca985aa81596b1c073828c8001725c16f7047f0026a9a4a425c4a8d06e1ca9aa8170,
0x18e5f304c29789229c9f974d8128bf43c7f320caa82968707216a34758a5c10350005315a1067d73,
0x51ab65c49929ca889e572706800063064be92e481bc4a000357b4c118c190d4002f0bd44c352f911,
0x1bc721fcb71a24a8208b1a000975eb5187f000d82dd6b79a5e9299f32d79044df946b3214687503e,
0x8cd8c265247c9eb0f89900241914782640024d5f975f2360b50e1e5a084d0e000448be2eaaf3424b,
0x32546abc2d0025f0e099360b49789229c9f322578d0bf491e60e000294a08621e5acc80025d24a5e,
0x67c350007c5dc53accc63ac103bd930d4000b4330b037489aab92e90d44a0e0687b58c2d0f6975ea,
0x68a04820e65c53bacdcc1545367cc604838002af2f8c97eca2bddaa3ca391c0738c43568a0a34856,
0x50c8f8f9e32294412e239a41f785aa52035000354a06d916441bc722f8385deb30459f1581a0d400,
0x7a4c00d4c1314192ecbeabe641c46d50de3512699ac9d256220bc000d44a065281b4bb2fa459906f,
0x340e03ec2b0ec4b1452152fc062aa0b4b9695e806c1c632b50bcb42dc6306000975e70bc3e0fd46,
0xd00059a730d01269dea34685446aa3402f001f27ac3d0b4000040200c040140601c080240a02c0c,
0x1304815c58145856741b0741e6d42f0f410a14349c9e936c3500010049830400021e964ad4649eab,
0x2483e00038599e7614b07142d0e0000e8a12c02d7144f131856741b078db9c838000c12d02d7144f,
0x741e36cde60c38000380f8b00b5c513c4c12057160516141b0741e6d4100be850d02d0025f9765e,
0xb5ac1b5ed8b643600057160516141b0741e6d4105a1a336cde60c3e0003a0f5f27144f131856741b,
0xa081c0c1e678450b6a90bc573688db3799f159dd0d8495998f77daeaf6d3104276c2beb52bfb56c0,
0x65c702a4e7aa04b001ae6ad1610400a0830565e58784d545dd0e0002c4b00e03e714d87c84e11eb5,
0x689785adc6862175645aa09d30e438000de67c565ac38a883948c4b106f35469b0e0004884d82aa0,
0x5ae856892337a9c60d3a3320a1b48c91e04908bc2b87995a2e25c38000380b83a794410fc3800038,
0x7603a136731a000a15c948d7871ef35469b12c00714d87c83806c1d07ab26e8100c046565e58604d,
0x6762f488de4ae7349c6b0004b0cd224ac685e16b71a9449c4b001a3379833320a4f4727f85d1add5,
0xb4b50daaa97e5e248a727d5d7a43815c581458506c1d079b50406b7c84b0b40013c4c1215e49285,
0x5ac5e7194549e940d4000040200c040140601c080240a02c0c0340e03ec2b0ec4b14521501818c35,
0x68c5f0d4000d44f130481ae85674b337a730d4000d6857255c48c5e71d215469b0d4000cd224ac68,
0x21a7c17dc70d8f7910380012849d2b0d8002d0b80fa5e0d5660f5a6310246d862684136281137a7c,
0x17a5e975c75708e4869b188000e834a15c713c5e7244b001660e83d698c476c246d8626841362811,
0xd43812c620cd2269dea18c4f130484902f7f972179d50d4007ada844c630028513d237adc92c0c1,
0x2526a5389e0e1235729c4e8847de5132c38002b5a09f6135077883800057160516141b0741e6d410,
0x2b254c1e6b8410a121a6d7974e8415860054f09fe8309d7409c000b0330dd227a8ba2f8bdabe4a,
0xa0001383948d5c09d5987a9c5e13a12cbd0a0601a9d409c00be24712c002ecbe9ae4a2448ca8428,
0x2c0c130a5e975e72383809eb5a0846bc4287d8ba5d573be04b9113a1d078824270011c4756c6b81d,
0x775218260823462001235729c12c00a0ab20e5235701e1044448551a6d785adc6749d316838001eb,
0x72b54f55ca6d6b67c123798d188005753e89c6800038119594e84bad6f10a1f95d573688de67c56,
0x7d1581266aaa49e4e64032df95721e5e16b5e5d4124009a66b2786800062599ae105164d5511a026,
0x2c25e18a4a1c46d91cba2f468124380c046565e078958aa48c4e44b901f932c380016610444545f8,
0x749d41686b001de77ccb586519566a2088526c9c89c6b000bf2e8f6188001184dbbde22e849001f1,
0x72c3b0002c0cc3748822abe4a12682ac84e571231886b3a5af08da7431ac11151485e1a6d785adc6,
0x539e6978b00e00009cb42d4b82d8d80e078a083b0c8391ac22978270003012478002821383b14c56,
0x1c46d8e46b001274ce4d188000cc374892377c622f9e2abc38304b47987f2c4380024a4ce51a8ccb,
0x202ae2f956571dfa810e214001f233582a84d2512f9df438850015c5154e9b07c000721ce431cc00,
0x9625629085000852d0b892e4a1bc8b49e018216b214002152718aab914c72cc6e2fa4421400214c7,
0x77c6b21cb85590ea815cab927916441b8870024babc6e52eac21c00788851c46baa0bb2f96054267,
0x190000699f8001237171a0c8a000550681a000b8324a1304c07987321485000b12c1e61cc852e8c0,
0xa8d339286d4a247a648a1588a000642d25e2cd5c538c895c8b0007fabc6d4a24422853159cc80064,
0x304b430064190004f47222cc12d24592d2822c002865e2ce4a571283222f22c0022cc1978b35714e,
0x54256190000e0872148b190a1978b3570c8228bf2e9df1aeaf9294b49eac8bc6e0e0007888a22800,
0x5a1cc8457419000200c7301e11887c19128abe5158134aa062002ab3de4d51a448c13499cbbaa098,
0xe0b5308c3798730dc622f9fb5586b6c464a815c8cd27916441b838001461fd6098660aa09a1c20a,
0x30de11ccba3006b18927aba4751559984a828218a721e1587b5ce070e000916441b86200282ac81e,
0x304c7300d9594adc087fabd221b528916441c8bb9393ba08ab0e000368ac2846400038118492d4c2,
0x79ca18800aba475146e984a8294a08629c878561ee3c81d731b8002c0c1284720003f0e0d819080,
0x3303c2fcba1ae4a8293d09c00789f80f03c000727c4be32464188737986b49c6e301e111a82ac839,
0x714270b83a0f438188b42d4b82d8d87c4b01065e06c1d079456e810aca8511959572185ada237983,
0xdd280da18878565a060739ff1847782c38000ac58e93145c5361f1984802a0a531cad9b43500035,
0x294a079b040e290980980f058145c7a4d680e0008621e5a060a62127fc612307584e3126c3c0003f,
0x2d4b8361f11e2820ec320e422088000b83a0f5278b1450d4382d0b80fa4a715287c43800261578a8,
0x380fb0ac3b12c5148180b427aaa2b2c4b00e022160516143ea4c1d079eb13c4c1202f08800715eb,
0x5b447a38270004f13048676736c9d5044160a8609f41600001008030100501807020090280b0300d,
0x370cd2269e48091131bd6c7f8161741600059129220a8002bd6758c596d82c0dc33090167ade1,
0x44212181000034488b7920b31be947f96d179c80900059a8b09eaa0a8167b8486a1c944c5d6d816,
0x3ec2b0ec4b1452150180b422064ba2f857160516141b0741e6d4100583a0f5ee0da2b090b20a5a6,
0x27b0581eac816000b3a51274a24a06c002dc81058000040200c040140601c080240a02c0c0340e,
0x19c65686b804c1400282a0d9e5c4cc9223e4a06d4e200084002dcc70597c5948311ab2a0c1e37016,
0x566182415c5c45d10288090009f91c6c58e051930844610849784892be5e566185707610182a2171,
0x927b07ab211842125e1224af979598615c1d84060a886fd71090000501eac84610849784e02be5e,
0x58c6312bb094b306da66e0d837c1e78e7b05014000530699f04412318c469816094b306cd837de3,
0x2b2730d50797105dbd6c417000802ccd837e1178c1664421068005655a998160001a67c1104aba,
0x1f090141599f04412aeabb068b705c4620d652b7027ce5d51944abe649be6b1c46d2549d88814,
0x3625e928fe1a12728e50a8efd2789c27c982921887a2e5b4601f6138a69d17d3aa12b2054faae414,
0xfc14aaa2b2bd274a22c929450d4b731e6120ca853a6c050000502a0dd222bcbdabe485186f974b7,
0x100501807020090280b0300d0380fb0ac3b12c5148540602d088192ecba2f8107142e0e83daf1ee,
0x34cf0a105f1aa1505c001557c5f5c674ddc1705f85415000e11ee4e04800044129ec110000100803,
0x65413359a104c008145c8505f688d2660f1391a006800a09f748e5120812054175c58081415001dc,
0x3c4e43b27d6551e359a89ec1d07c00330d2660e43b19535a7b3181d0798306c001685f688d2660e4,
0xa91769ad5248d55944129c4828c2952622a069715ca1314c137501b6886007c110750069c1200198,
0x6c00852151a1743f41a00053158151b2158385c05400751d05c8150006369c13001e30544656849,
0x1701a17c1b7704656aa46626b48d52392516548235a9f8a8752624e8c07b06800601747dcfd56a6b,
0x681ba099705d2335974944fd20868a781200046a919848d52392516548235a9e06c007dc1705c00,
0x48ccb94417000b731cce7ac370cc2c2bcbdaaa5d48aaf9209424c6f1c0125941307415b85b70459f,
0x27eb5476513ec8d8d41a000ce7acafaaa5e48a48928fe1c07405c460593a93c4b32df605c00a09f7,
0x87aa82a81581e7e198d6a10150003011842059e13a4af6b1afaaa5e0802648a48928fe1bd3aa8c4b,
0xaaa2b2bcf479aad8f8cb4093894aa73e415001230a9222beaf920fe97870a8e515709f2789c32d1d,
0x1f8f9aba238213329a3da605f59dd38196e05c0005cd8bc01aa0ab20ec32078333a5ac6bc2369c15,
0x119e105400a0ab20ec32440330a9e3785a76a4e9aaa2b395af3d248ab63e1e9024e257a9e6727c96,
0x22076391134c19869c551581d044110001205437338d80ec301181a784bd04800054bd7acd805c30,
0x5929c32d3890017001eb784d8054000c831a0812000121384714043a0830134e8045eb784d804400,
0xacce7ccb73603b38a5e1084d05849546ad4d46f1c24a4ec17ad4450711d098fb57d3f8d4110015c,
0x1c080240a02c0c0340e03ec2b0ec4b1452150180b422064bb2e8be041c50501111012054af2f6aa,
0x340e03ec2b0ec4b1452150180b422064ba2f81071411165ee112b57e428048000040200c0401406,
0x1c24a33817aa240230a92a938a8629aa56e1a8691e603054000040200c040140601c080240a02c0c,
0x2329faa623a545c6045b7529e1589d9594904c1d3f5c30540032cc738a5e56551572ad879351bd21,
0x17205a7972275d49a45652413074fd70c13000155925e2dcce9743948d215da48ab6523747123d3a,
0x4459a41ee2f6aa111f804815360ce9743948d21922ad1c46d5448f978c7596524e88ca5630a7c5b,
0x1008030100501807020090280b0300d0380fb0ac3b12c5148540602d088192ecba2f81071414,
0x33a5d0e523485f75da48ab6523747123c8c3e41521236936291e41200295a7c5c816845c4f034c15,
0x380fb0ac3b12c5148540602d088192e8be041c505011166907b8bdaa84404813ac81e6ba5e2dcc7,
0x88192f81071414046907baaa04c12546ad484ce0ec0100001008030100501807020090280b0300d,
0x1008030100501807020090280b0300d0380fb0ac3b12c5148540602d
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 831 78 0x2a2400000000000000000000000000000000000000000000000000000000a890000daa24000000000000000000000000000000000000032a890000c8a240000000000000000000000000000000000000000000029c92480000000000000000000000a8900000000000000029000000000000000007f82000000000003fff8b98200420619806180000000039805e38000000400001bf8000400c00000100000010400000218340e7ffaff821834007fc7ff8000000c7eff5fb23275e99038002e15f14030000040d8240e7ffebf0c77efe1acc80028310579121000400820067ff8000a1410000000000625ebe18000002818275900000070f027f79cf301b03fbfff5f7c00000cdbcddfffdf00066c23163dc7303106000101c4c000002060100c44300031f036939c7201b00b0000080400000070000000c20007eceaddddf80227deeffffc0000005dbffffff8000120eb861874aff9dbafabeff80fe72340c2103005610008801804a1a7fff
      ((0, Nat.shiftLeft 1 33) :: (Nat.shiftLeft 1 48, 0) :: fullF) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x436f4d04001a86ba28a128a8dcfcc232aaac74712609ac29a7c60af2d2d5d0000ac6ae33cb8b233f,
0x770f9d0c0092e4416342000c2328da6beaac76a12609a2bcb45350eb55a7c2871a34a2a5c6eab5ad,
0x14c6490745000ab5cd87b72325f744000c165ac8ab4a11f264d08419d452905b416066a8661431da,
0x274a398f490031dc1d9cd2000aaaa12ced569e82c28941c68dd1c0092e411004f67276c7498d1800,
0xc20421f240d3000324b7b574b002b1aac74a36422883ea5c6ec471f6b74a00069a2a4016e422168b,
0x3e74c001da770f9d38006594b432e7d3400d269a26b4baa74a3059652d0cb231f769dc5290b3e6e7,
0x34c2628c1a46ca2a4016c4290885222a7af0b3326c85290bd36cb23e7898c4a95b4e044e4795e3,
0x2609a284abd274ba5eb1aac74a364216e64a04482527ad3811385ebd4000a3069a288eb2ec72df4f,
0x2389c10a73d3000a6898268a1d2e97aa54b432eb769dcd3818b4f08b6d0b3a4fad35eb10b4d0034f,
0xe3520018d106d49a4a3d44009ce62107500005810a73d3400d16416d05819b4cd4196d3469a2a40,
0xb20b72e58dd4f54276c4b1898d4800b02c1263540014b4314a42ee7d4c002848e2734dd43519aa74,
0xac23e58172001ad436e9d5c00b86e02cf560009828a8d21488c63242cee1b20b9d5400305962fb52,
0xd60005cac7b20946b6785c80016c5a9a6d9000b72e6d9b18b05290bae32855d588d1748eb565cb57,
0x1204b975605ad598c9e000204bd4e43d414780f50011a4b52e812040009d2733fd56d95c84210669,
0x1729e0ad5c800118475ca782b7590004263441d46c8341a6361add5242ae0b343485222b4cb4f5,
0x65d1cb8f63e9da74400a334f783595c857166625c8009ad720f1a6b64adb0ad45290bba5d404172,
0xca357c2b2455d58ac0481714c8d256ba1598fdd1150389ad720027398d715d03c1822a8e9f20a427,
0x74400314c63299cd306a1ac6da2a40c82ae26752d6172d0098284a2d2ec0b4e8d2e58d5290b21488,
0xc284f171a790256d5724c609d2cd4c2d2dbb4ead2e0b95290bd4f28ba157562345663f744540e26b,
0x2168dd30007808f28ecbd3669691e0002780f1a6b52c25290bba5d4041e000098268a128a8d21488,
0xd309dd36d99e08fb2ec72e34c0024013c5391a5c215b2a36b623cd0b2f4d001e09004e13e7391894,
0x6b669ab6c86d0b8b1acb5290bca15756234565748da3a5db52000bf306c82e0b9d4ec6d509dd3c00,
0xb2ec72e34f003202674c2389c9aa749cc38d3000d3eaad374c15c599889dd4b4c0026bd334c00059,
0xd01e0001d1d30c236b4dd3c8e23de0276d99e1adb20af2e2c674400d4a6b781e00005716662d4800,
0x13c5c69f18b8724d4d4a42caf2754cca32098e73ba1575603b182347c9740672e3e81176b400029a,
0x5290b2bc59ca3209a557560648d1595d23687976d480098e6216b4c00098268a128ac8a34b82170a,
0xd62739888fa3663d308517a46744002749cb20b8d4ec6d6000aab4dd3c8e23ec82e34c276d9b1a78,
0x91b5a0008e27273d64001385890752000b9d4ea1d00001a86b1b68aab1e0744cb331a1ab486d0352,
0x42c59ca157d72258d2190a35a001595d22a878285da36d700030758d6c009ce6223e8d98f4c2145e,
0x28c1a46ca2aacd675a2549dc35b419aa1d6eaad3c8fa34881d326970b32d2d9ab6c8b42782e14a,
0x2ff5ca86c36d0b99074313f43003534334313c5cd3b5c003592889da370da2db41c6a1aab562ff5b,
0x6b75c6d2a14372dd5ec7d1c9433eced0c005290bd5f57002c725347d13470024192c4f14a75d7000,
0xaab47d5ead1ba8aab3592e34ad2800b54b3ab6c81b8a1a2b470035ba5c69d0eaa1bc6ea36ad334d8,
0xcb49433f44d040074745d4b5a2609ad0743c226113da7907496d2a1d28c1d4eadb207c2868a74400,
0x23e8d9e07111e46744002609a9db0a284ab1c697a34691a86ed7341ab5b4334d8a87572cd0db1edf,
0xb074cb510dd48d169b2d3d44812e5d5656b896348c828344007444812996aab41a3069a2aacd3c8e,
0x23b4198b5010240d04001385868640d4741002aad3c8e23e8d1c474d344263441b2269335ad33c9d,
0xb84b9a3000a30691b28aab0d1305962fb41b20b9634b8900401384f98a4627485b1ab62c0d10009c,
0x306c8636401384f985e000071c284f69e40c618dd1f410028caa871c2a8b69de0d55e0000bf306c8,
0x5290b6e341000a128a8d780691a86fd4aaa2fcc1ab47cd0b081009d906e16d1e0002ac7809dd06aa,
0x1f308344001bc6eab7436b7470004013e4b99042d10009064e9083ed0c002fcc1b7ac3b214c52d0c,
0x268abb56806ad72003485c9d134498269e0a5c691ab52d12416d06610aa199048d1eaa3050cab74e,
0x780001f06ed0aab104446425e992c8269a72aed5a01ab744002fcc2ac6b01f342104446425eb2098,
0xa0680d1c6fa34ad252d8c64b4d1c00aaf1c251e0641abb57470024bd0a4d1603e9ff4e045eb794e9,
0xa04ad252d8c64b4744005cb4997898269d1c7eb02acda6bf475c8001084192f490025e99048171a7,
0xb20b8b0d4c52ae874400c7eb02adafa02816ac94781e0002d5b78b8d1c001bc6ea371fac0ab369af,
0x99048171a7744c2ac6b0d1c7cd09aba01e9778ab4474174400746abc73477807cd09aba01e92acde,
0xcb6f1cb018599fe96419192f4598002fcc265ab1ac3471f342691abb0e754305c779e00025e2609a,
0x347690d2b7f4a0007c1bb42aada416566b78d269edf9d8ab598006ae751205c69ddeb0c100454c,
0xd3400168599434aaaea91bcaf5350ea36d5bd1a7c2a7582c3847245986061d4fec99e55243d8174a,
0x1e5394fe78dda04c4a7b755000113e1e578ce5d44002bd4d43ad5bd9e569ce53fb0a78d2504dcb,
0x1be8d2b67ec5b4daa747349a7b5f51d540fd6ce5d69da12b4a001e775413d6c00394febbae94575a,
0x12b5a001edd344a7fdfd0641c72f5d0011b4edc3d540005c18bdb4d0034a92f421606616c75c9ab5,
0x65cb72c00769dc395da002756ae4b1605b9875a7975b03f5a00012394fe78c13d575d03c11d69da,
0xb0e7569e7f0035a121a7b0ebd2e1a4b1e4b1605b76810047517974da367f048e5d55e37fdfd04d28,
0xd2800260a69827f0005b16a4b7800078166c7eb02acda6bf4a2d319aa67f92f42199cb72c00691ab,
0x17a75d6800745cb72c00c7c7cd0b5a744a29e04a17dde9d1e93db5a001cb164a29e35a0009a29ecd,
0xc7c7c1bb421845e9d590ac6ab309d100172745d1000989fecd780a197b5d001cb2871fd687cd0861,
0x34ad75d1d697272d72000a128ac8c7c7c1bb42d7990d6a7818b5a002b1aacc2d7800781d1286c8,
0x14d43af4d7c00b3098269cbd1cab69e649db49d6800ac4da6bea95350e436f47440033cd5b7dcb,
0x98361d840092f426d075ad76200190112d5352d42770d16064a0b603e9e3784edd8400795eb3f760,
0xd86d42689d9bf0d0fb64000982967fb69b5d8c00b55a7352d42770d19282d843e7e9f79bd36d8400,
0xd7f6100172304cd361ad744cf3575a284a2a346fd8b63d92609e09ad2590d8572001e0179b59d990,
0x9845768676b5190d84009809ad84afc649d98c571627892d90d8400b20cd6b4d5b54d4b509dc650d,
0x28b3f369af747619ff5d780d893f630fa4b5c800aa4afb21ad745d1003617824f0ec3ec364b275b5,
0x9826b4bd980097a607836500361d2f6426a60d9000260a59fe6f6d43eb770d2776100172a28a1,
0x324b7d9b64b54a6a37652873fb206f304d86b762d8572000a72a73fb228dd94c1361ad1bf64d8b64,
0xd8b6700098296cd304d86b4d5b68d4d864bd0b626d0751c6bcd9000101b59e36100172314c632ab1,
0x9870a27471c35b419b19d9e766b74ab231f9d4af14b3fd087cd9000d2440d834243b3f1f31f304d5,
0x260a6b31a434280b69b2d0400b22cdc7cb8263419934459966000d86b4d533f5ad6800284a2a3764,
0x170634d8240fd6c123f8f9d57690020080528da000260a6b328d3406faff622d3670004014a75,
0x35b19aff69da04ada9e5048fe3e7557fdfd4a019823620000f0475bb9c123f8f9067557fe084a36a,
0x1ff52149829c30651c7f6001294900319c98b4da800d6de503f5b001ff7f532da400a346fd88b4,
0xa5f5ad29662af4192f42945b4198751f03eac0c2d9e61c2b44d8b5b048fe3976ad554905c1882566,
0x744af438a129ec7a5c6fa34919870a993449d5e014a4592c7519b6ad6f4d048fe39549d554900364,
0x3a8e55992805c1882566001ff7f528066084a00046d2270d66001721384f14d9c59ab1d78c236aa9,
0x824626ca76260a5502da829b516b5e918715c8009e04a15c626b66396b1fb349d262e169f5bc2812,
0x4c2005c800d79d19725a168471d6519603c74400189b29d898b34cd33cd5acebb1d5d10001706208,
0x15c5868676260a5b365f3609db6b2335875ad2bb1c5a6919720017274471c2a4626047b36ca7f5ad,
0xb34d8b68d669abb5980013857161a19d898296cd97cd82772346d22816970005e0ee51960005c84e,
0x97297002cd361ad5cabfd7d0d7440035ab4aec7169a465c80059a585ca9774471c2a4690c9829475,
0x97c4e5c800c2a661c49dd7a6168741acc755cab4b08b45c8002ecd8b23410011b48a0546c001985b,
0x10a5cd5400746449684474400139a19feb3c287174400a5d72260a5b35d1334d81d6b3c8c7127643,
0xb135674400d689d98c4e6867fc2871d7b4174475ad0b435ac22d00099898b36be6b75f4375a00066,
0x1b68a284a2cfe8d308ca369af59b552d2585c8b4000b413da79827f269d127663686d3b00af2d000,
0x3481ec761de4315da197472346b8adcd252400308caacecd360d100321c2e91344671a29a5246a,
0x361b2d0566adf1fac4701dc8095a4290047598001d87fd4972000d236341b231fac4b01f885a8d66,
0x314cd33aaab231f65a8a916b62faac20244d79b5a28002173f91082112a1d4e8a0004e68572ae0d2,
0xc465d1c31caa89467241d0c660f8859e33fd268d7ade13e966000ed3a5e7a340096a436c8701deb8,
0xd06b3a4400c7cc1361adaa8c667241d0db421eb4354b3aaea72168a0032059a8a1d87e1ff1f305ad,
0x30596b22d095c6219844c3746d4cadc8b1a6d70b0008721742a459695c669065914a9a002aaaacc5,
0xd4a8a1fb0890e9a9170b2032195d9611eaa9019c59800199b2c36412759cc271ead9a6c8400d0a91,
0x5980052566308caa2aaa1d87790da1accd2362a3b20af524001c0721cf1f975ada2800598731ec8b,
0x22d66976b81c8c232aaaa68001ec761de4315da19747259ab8accc2a2800349b2a8eb75350e53af6,
0x327410032096894d486a9731e11f0e2175ed99a4c333700336cdf36000c232aaac2c0090c5768752,
0xc8400c72aa23b38314c6672b3371b29584acdb3722e41d064211c3e9c1fa7dd36cdc0021487aaeb5,
0x6b03d180022f52c2257270666ca41672adc848521f4296452c8400916b6c8480d09e06d664c8898,
0xae1b2d7000c2244271a4c275a00352d0a5a11062199b2d7241ae098148cea4ea14314bca6ea5cd74,
0x6cab83168fce08520245adaaec25a6a6800d7b46d886ace000a3f36ce28f002aed6b620004e68656,
0xa3721d25eb784fac8400d6f683f8f905eee82d34c8400a6870c2f3730596c8720ac099d73089689c,
0x6d04a65b43aac87326b5cdc00c82b0264c16b71caaa5d940943199c907431983e21663d78cfd2eae,
0xaf4c652400c2f21ce0c6672416d066cde5612b4321487af6bca9cb3c8400aaaad307380019c90656,
0x27290a68002d8b7ac6d2260a6a1695204a1a528a00149a2b48a687e1fd72c84701ce48975b46b6ad,
0x4dd3382b370030a974986bb0cc84001c0721cf0a9745790c76a2aadc7498b48cf6bacfab30c98869,
0xb8338f21409c3300362c19785d1cd864360a0318a1cd0017a6043473e3c0cf620012882418d1800,
0xca15473c200a60e8f027d90005e17a5da1eb8800d3550045cd0cd785eb0673400b89f045330605cf,
0xd89cf0cc2e51b28bd80f0cc0005c19069fd4e1217276700337d19f00cd384855072520c9546bd80f,
0x3acf9b8b67cdf464e12172520c969e73433d90290c5545c6130a400899cf0802983a3c0c82900181,
0x246c59e1b50c40092f0c6443e28a780c400128626ba4bc324d644982883e986c5c3b5ba349d35012,
0xb4aac2e031002ada60b12f499b3eac1a46aa84ba2f2b1357210c4620a65a0a400940316427626293,
0xd486aab2402e18db4a7626029000291fb089686219831276cf2e2d2262769918d0a40099b0d2606a,
0xb48b8b3eac23869a4c2900098284ab992cf6498d2fb40d4c6ab1696250adc5266198310002913857,
0x5561e8742e594008521559565002d22e2cfab069a4f0ca388f2768798c7e6d6adb14b10cc000a431,
0x95e4d1f83cab70e6a96557976586268f42757800a85d142d4a2c10c52cc06e2b653087c99cd00165,
0xa850b528b04314bad9b821d4cc989d99192637530a400b3eac284a22746999866735919d6761285f,
0x8dcf000103f9dc734005f57361e196a80016452d0d5e0031daa82922f520cc9826b0a9855e2f8b9,
0x5d97d73462cb4103f9077757f001cd741dc7941173400048f9741d0001cf55d64851640021987a0e,
0x734288a5f05554f7bd4f000103f907775d0000be2f592d4ec5c66a92b469216d02aea02195e5917f,
0x3f9077980f759d504d76001aa2aea02195e5917653d4f00276189a395f1f1f9aa001aa7432d189a3,
0x920370009826b0a986649d57fc72abd046953c4a11e76908525db2d5f57361e34879550de150dc00,
0x1a6abaa4be4314b42d4a2c3536e3281299206954555f380264c0b2e298a53cb273cd24805bc0f926,
0x5d8002e5aa2f726c6760aad0b044f2591d35855f5ecfd7497300284a549d1fb0853c00b3cb90de83,
0x284a253c9826b0a986769d49d1286217e579587e66b1f5cd765924d0f30e59437001615ee3d8a027,
0xac0bd68f1c940940f30e5cc006aa7612973000a227685c3898a5e6659400c2a43a287e5900022c37,
0x69e182cec54aee594000deb1c8069ab9642157328965a16612603700283c249826a755ccaba8086,
0x3b0fdbb9b74cc37000b963664900a1274691aa66746abc64662f50b5290c52e56d82d0c7db8128fa,
0x37633072609a98565b3ca1276661999110a56d82401280f044691aa82aaf193e94a2c54b7871f,
0x2e19eac6aba90b20dc000a4b62ded20dc4ed4b0722c6a2609aac6ae9030a2158d90a7511c3c93029,
0x149b269aa3c291ec761dc6890c589206a91837b3eae2bea63eac52888fa4c29000c0352ab3e800,
0x1a9a1c36cf275330031869cfab3ec52894900322a4f0ca1e992ec94641a89e09cb3da1a8eb82bd33,
0x1a258596c94ccb82e437ac65c2bc6aaa565001a1599a7aceb8a8cb2594004ce7fa19492c0afabab8,
0xbd5ba050e4059e290b0e7a5c9374f810690c6d846367b9f0ab28f0cc78e848f3005800a3e561ec77,
0xba2d8afa84e80005716172594721ce500ec3877810044e3cb6f4d341906a03bc5fecb01d07834,
0x9086fabaac3a0cab2565001653a31bb246932aac59400abab01a46fa4242d0c5e6b6cf270a198965,
0xa9f432cc88af176002589086f971a559ab0ac4cf5cc003a2c969ea7af54d4390d6b6f45980059658,
0x5fc691be90cda422ac5b6aa7ad3811385eb5fc00ceb396a80097297d568968e78d657f001a76d1ad,
0x59a5695c76058001c0721ce5a1d87fc1f3b905655cd7f3a166b25b459800c82b033d76b4898a2cad,
0xdeabc8b0930ca2b15730024b0a5afb24b82e4afaa566002b12e1a8b26b768429000291204f17016,
0x93429002aeac46a92c5e6a133adec96857f001661a9730a73fc324d2843ba267f0a4006bec92e0af,
0xc88a128a78734001bc6a9557f0024ba9ea96a1330028f9587b1d8771a25715c295fdafb25331783b,
0x1a83bc370e28dcd000a127287740006bec9b3cba2bd8e4cdcdc30a128a6b9e03b734001797fa99a8,
0xa9ca3286c5b48d475400c82ae2b46fa209db3da7686b774c00736aeac6b01bcd9ae1a1b3dd0a4311,
0xa9aac1a290c3ca10ec38b4a55779a83d410770001a57fc3c3b75800d4b0d1a290c6dd36bcba2becf,
0xaddd3001cd755dcab9d31a5d6a431b775a7686b773400b3ca1b4a69641dd001afb26cf2d8af639d6,
0xa80981eb0779800a43111a0690ee409fd8da2678289dc000691bea56a6429fc7aa6dd6001a76bda1,
0x32f4ac7dd02af09a017f18166001dc284ab29de61a46f7bc7aa6f159fc607700093a420edef00289,
0x798001d87fd15dc002429147674c009124b1fdcd000575c9cd74ec92e2d2772b1598b62bd8ea919e,
0xb4ab1aaec92d8310c400170291c0721cd66c2244179d31bde697e60274ada59f00034e391e379cf9,
0x5cec9ab0b64d00090f08911d31c077a3e57d17071a8621108b9036845e0c8153499a762771e6935e,
0x1ec77c2a489fc6aa4f0cc8a9991894105a49e31e7421d003459088b20a404d2aed7037b261d001af,
0x874701c873c2a489ff0cc8a998a06a5ff1b6403100246105a4c79d0c46780e0942a2748a000a3e1d,
0xabac90dd3400352920778a4001c0721cf0a9206aa431b94dd063ab12dcb8642ccc3098874000c457,
0x8f2b1ab8cf5ceb01c973001af6c6c9b14af8f0000dd7367ac9ae2b734973000701de8f1aa404d35c,
0x31534001f00c53490e441c07716a8fd16401a831000578a48b4d30a5ce1d1aa8f4d0009185ac30a6,
0x908691708b2546090134abaac6bcb6b2573001a65cdaf4d134002c92e18db4a7526173001b2ae2b6,
0xb4ac5298a2a25b2001af8f2c92e2d2298a2a25f0002aec7a3c274a29a5b2000701dc85a3e57d1707,
0x601783b779b21a4e1a431bc3de92718e636b0b3ccd362b86c8006c9f0ac0cf32eb8adcd82d5a9,
0x6c800ae2b734cd2b49660005c0a47259829003085ce43172571c8736c9d37986f97e6028cada5973,
0x32ddd6c8001dc85909e600029c2a469fdb2ab9afb258e2daac1a253a3c726c800679666bec9b48b8,
0x20069a42537749c28e88774001ec8bd15f0001b20a48120069c2b0e95690c6e7f63b2059ab02b5a1,
0x2006994c29001dd686b8adcd277400b25dd2e2d2263071a07aa3e521c98da425e285dd002aeb3c81,
0x901b2c82ae26534058006bdb1b24b62bea26c8006c8291830a775af8f2c92998eb48b8b3ca3b6646,
0x97860637130a400b3dd5277080a4000584b14c64770315cc577c0291c077215e6a3f07958601a45c,
0x2b42969ccdadc29002c90a6b192dae2e05e642cf9e1d00a4001b07aa3e900a4cfb48a72869b2627f,
0xee5ec3d8d4d000b3eae27686a2081ac64ba1cb72ef634d0006b4cd976b769c3100053193459230d,
0xa6dd61e8b52cf07ceed76a9b20027f2605b9797300241c34ad4d0cfac6d21b07aa40a129e9b9fc98,
0x13d34163086cacfab89d2728ba40699628e9fd34000cb2f4cfadeb1b486ccda8fa40a129cab5ce89,
0x44e17ad34002cf5949d932630ed340030aa6964a3eaac743326031000290c6c94d243974570a400,
0x2673b4d2d22e0b75968faa8330c4002628b2b53433eb11b336a3e90a6daa284ab222899e9d3d385b,
0x905766d2b1a9ccf43565ce31cd9894a3a63d3811796f4048f94d94370c29002c90c44813c5cc1e41,
0x974586b643ab4760c400af6a76b50dd7c3100320ac0291d972770316b4c1d22509743b1204f171a7,
0x29a5e69abf2780016308276cf2e2d2aa5731b07aa429b29d340024890c583e4006bcda3283169e48,
0x1ea9027b08a1b174dacf28ca1b16d235029000b867ad2284ab2627d4d8002749eb3e9b2e2d22627f,
0x2deadc76aa260b1c29490cc00b48b7aa8330c4000a431b24b62e8af3a319a9c763e44f171344cc6c,
0x55a200c4001204f1724cd4f07905730ed8dd3a8ba06632b4f9002cf2871fa54b12630a5249e000b8,
0x21c16002c90c433aac9e2e4bdaa71fab50c42d4a52ca12acf99230a198985ce94632e7ca19255155,
0x260a6a56682845b994290001620c89234291cc7b7c28fd486c0c738670c6905b4af6a72cdadaf343,
0xac5cd1cda5aaebd30433000692068fa14732b7200cc00260a6a56859a0a199694780810c4009230a,
0xab6a1435a3d7c9e0030bce0c63174bc62dbaad0c64b4ed4d9ab549e00307c7695140ca318a7d2c33,
0xcc9a278692071ba3ce863473ac26c68c3b95433001e0d26689b2772b43a278731bf2074cda32851,
0xa431f9a0cb304cf1783b9b31168c9e1a6ab73473196510cc009003f93c73ce0c6632d32780099689,
0xc20f926307a105027644a50690cc00a2c9d99689202446905daae57648f9000290c68b0cca12889d,
0xa3f0b90f083e498a2c9d9971eb38802b5e09a0f900307a105027644a50693e4000cc721f889a3e43,
0x360b3b7d360005e961cd195430030bce0c64d0a1c7e9530766aad3600265b39e02b6684d0001c87e,
0xa3e903a07329cabc82b02b4d89a2df2cec3c69a9524004d87350e682b4a32a720a60da328abab6a1,
0x278000ccf90a431a2d36524a12889da431f9a0693343bab26c3189eb4c5b632410cc00c78692071b,
0xa431a2c9e99689524541a481d0f1ba404d634a79dc9e000a12889da431f9a0693343b9b31127854,
0x780800c4002849d4d9360028ba109852400a189829707c7598c5f23360b0b213600289a0c983e400,
0xa18491783b1f89e92e4d194739443100265a24559045092c9e2013600098298319a07e2253699683,
0x31ab70cc00a43111a85493e400fc9e0024d960720fe90c446a152400cc000cd490c70a4d8a227668,
0xae0caab1a393e400fc33000722030baba8caa8c6316b7278000cc9e1c880c2e4cab83fa324faa99e,
0x2fcf9adf182849d33b564d800328c6316b727800c2a861245e0ec9d9b03350c9ec7e90c44cd3606a,
0x26a864d872ab4cd304d8ae033a24821aab9cda90359aa2aed70c400284a20ce680cc00a3f0baa86a,
0x55000a3e931a5360030aa2c5e14268908a3996891bc81c2f224d1a40cc000c47f22c8d27b1dcec98,
0x9a287179b51fa480fa6c1019093ad46b8c5ab55600041168599a0914d8721cc6f57a559dc692a299,
0x9971e691560015499556200811a71ba3e903a07323ab0306cb641ae9b25594c3b55000c8a8e28c9d,
0x2556500265a0f1e1045a6926c9a091d3cc264ad12b499c3677155a50f452d42c6d390c59000c8956,
0xb1d5e0030bc73382fcc1af6b06955e2a2d1674c990aba21cc900277a795e21d5e000721f886c229e,
0x5d85a9a0a32470da115e155655c8c91cc3300240918505d800104c932400abab0d3cc15c800308e8,
0xb2caf352a30c4005daac16a683274f30992599726787290e57175540008f24689324000cd5455964,
0x8342008000168595fc330003199c331fc8b2349ec773b550821ab1bcda8f6a872ab4cd304d859ab9,
0x1eb08c5e880e0cdc4e5217850175e940de339d540818089e360a82bbf9560015d5defc550008d626,
0x5780026495c83172bc950008d1ab1ba415659ab033556000c2368afb2f4fb29902ee6c0ce657409c,
0x99d361c86f5595eac0c236acbb1ebd641a89b24890c3955800334c1b2ec7b29909b0959dc3c0e245,
0xd295e260a6b36682845a995640030a17a6828a651066c9dc389146f20482c735ea2cc26913457800,
0x1a4aba41660008d1aab9ae290358abb5d650009c27690a2c6a59000590cd306c7b28952615e57800,
0x334c13631cb1eca1c86f26286592655968b59b202b668780691ea9b59800368afa9ea5350d6a92d7,
0x6d000590c2ac0809124b0e66c9444359000c72ca1c898a1964995b21a47aa6d640024492c556c800,
0x83efbcb02606b03570006d18789e368dc2b61c0061c2683e115b987002fb8c2385698b83c2207e27,
0xc7cc2368af284abb2a652630ac629b3487a596d7910d667c551531a9dd8e9403ac59875e15d5e95c,
0x636489b03b578009124b0e66c94443570005595e5709ad2aca30556001665908d2086ac6e8f1cab0,
0x2b0ac4d872d640009126268b31a6c6ada2c0910015c200691eb1ba40a129e65a6c9126268b305b,
0xc6f36a3daa1ca90284a72ae652470aa1a9bcf87a91054591655fd8db333ccf55e0003b9626c63965,
0x16a6c9a0a62a494c2a77c803830a451beab6a1abd1d660006aa3c72a40a1994410cd640015e2086a,
0x18648c283e194989b2cd10044334d8d8de9a92b1d78e14054d1bdf8a21184f1383f5bf5980099441,
0xa408e99441168599555e0015e59166200691e881c6e90284a72ae65a6c91244005988f286681785a,
0xd3cafa995e0005e16a46558005589199d5ea66872526816a657409da386aa3e901c891000801a481,
0xa271e299a4c895e001d0288a3cff22a6693308da2a072b631f3556400265919d028b3fc88c26a2c7,
0x11e476f24780038ce73d1db38c000ee589b03f181f74791dbc8e339cf476d64001569a0c957964,
0x3ddc54ee0c81530476033f800048fe7b9df3dcf700164974609dc3f38d1e8152ccbd5a5756e8c51e,
0xe2773ddc54743fd7e0b041074c140bb0dc0025f4ee0c81530476034740047a4d0ec38976770fe5f,
0x99689c78541559e298982966811da6afeda360d2370b053b4ab36b7b52a03094d43ac73f8729343b,
0x8c6300a8280021a73a250a028001815c57b738f70030a9189829454b34cd360d1b68726c65d34400,
0x2745497dea404f63f4f70a0205757abfc28000cf44aa45350e0a15a5d2ffbf2e40d028000285ea12,
0x57a679115c234dc740a2cfe68308da345650ec49962c8b1e6c93465181b10fccd3607238ed4a6311,
0x9b2689203b0a00099d569a0c95c8c22bf4fb2ea6641a89b243948383700028665a245b29a6834400,
0x63031002a6b15a90c4000c47b1d89e244281a07ac6e8f1ca90370a129cab34665a271ea818d2988d,
0xb14af2c2b824400ab8b62beacafea66c65d1ca8f3e868244000ee6c6371e288312beae1cc7b932ac,
0x38c001a869570dc00243920541aa8f1ca9094ca1636cf278000c70a90e48298981508b234916999e,
0x244761f87f0a64b0ec311a66ca418d286cf0a4002449e0ee6c636cf284e31a8696c8910028fa4072,
0xcfc680a400c364b274689043f6324fab31d1cc98aaa862f47eab4910006a1a64892c5e0c40016847,
0x3a2b00a4001a869c353392cad2bc50c82411ec9100029994a138c3155a460ee6c2448b93c3f63a40,
0x954761fda33a2b0244000a668298a22a70ab3e65a24b96366c9dc382468f1c8731be45954761fda3,
0x3dc00298a2a2ecf994ad2e0b9636a92bf201ceabd4d9227800a3ce31c8731bca1b3e656345516e45,
0x278002446a1a49e9a03e1966c644fe94590aa6b12bc91000731ecf72630a17849934fe0031dc1d8c,
0x2788b0a400298a2a24fe0004210e65918a29a03e1264f1cc7b524f79309d2618ca1aacaa87e2f71f,
0xbf82000156ab2681ec76ab8afa99a890c389dca8a64681ea52244000a491344fe9a05b0f8659b24f,
0x80001fc6a0cd7f914e3159ae18dd09deb0ab5e91e8ba2bd0394abe141e339d540818089e360a82b,
0xa323d361c86f0803e178616d4319225238c7f235d0ad87a080000828ec34690e655915ae1daad,
0xa0000a2c90a667b48b82ed902decf9b0910cc8f081361cc20002680f85e0c64838c7f2089ca2033,
0x208002e0b9aa6abd4d920cc00b3934b3c94a7b1c21cbf90a45b787e66b380a400c8a932e08f252ce,
0x2700075dd83b89100028288a62a665783499b2770e033b3acf0a494d7b1c2dcbf306adb787e6acdc,
0x2c5b8c7c1a1f8ec7e0d1a21383f5b7344003b5246ecd10024192c40278009b03b0f091379ea7a0ee,
0x2709e0f8656444534667944dc4a9fc7e53c208007e1fb4f0dc00061641e9c8aa9aacde2854a4314b,
0x27267c8a93a388f2389d9a2c86d4cdb50d1000a1b20c1aaaaba44c6d987ea549c000e820a6878265,
0x9582964829000529043d958fdac6ab0a5923f400691abb3b47250bfb1cfd00267c8a8e6913439c00,
0xce19a208001a86920ac9c2cd1995e0d26689b0e72a4a69dc383f64b6c83d1fb3831ad5d2d9aac6ab,
0x4b20c44800be6f254cfd000ad2527c39c0031b6634400ac6ab22cbf64b4992db2b564d9dc3d1fa56,
0xab4bf6487eb564d6ca4422c390e054c80e79a03b448fd3b8f03d1ee208003f72f41d6acb4fd00126,
0x2ac86a80fd000cd362b83f4000f038914f0000826366c0ce771fc3891082002c9c2c8233ec8346aa
]

private def ch_2_1 : List Nat := [
0x9b04263641b2512b20aba8086ce0c666ad53c000334c1362b3448001fc8b3c26c636c9c2cfdb22b0,
0x4932f4a92182916521ff474005b16358639490003c8ee3ade47943a478001098d906d56691d000f0,
0x8795762e15498004a92182916521ff49800c2f38318c54766c0f0389a2421459ab54b9b80ada591e,
0x2ce68c69a63c0003f4f01f91db258d3a26c0f0389a24214526a5ab0250bdc70940011e49b2f5b161,
0x11e593f72cbf01a53129480f23af1a7edc6828e70ec54a0af441ce70015f5a1678e8fd00296ac0ad,
0xd4000d02483c34000f2476c844f2dbd01acb0340920f44c002aea03f72c06929bd2f741d1d001a6,
0xc3641318d13143fb54f0490e70d45411a593f72cbf01a4a51e7ec3500113cbefc4a834c0c250d610,
0x59e2a8e8270d400cb01a53129a95a69145439cf2bf16c58f038e57d3c000bd2f741ce70007e1ff38,
0xc2c94002672689820885252771098db270b0d512b20aba8086ce2b0318d13148bb56d39043f3c168,
0x265c7a830d45a105a49a26c25277149e6aaf22648989585d0f666904ad22e960d40026899b4ad1,
0x1026c9dc910f89aa171da54856747eaac9922c8753f0d9659827597a92d442c910035eac6c92d899,
0xab0bd2faadad8866ce5b2b400c8a9323c8e9a05a9019daaaac2f4b8b2099000a2286681845a17a40,
0xb44d19004014a772a094a14910005a10668798a814a77344002b45a691e6ab19d2b40090052676aa,
0xab0bd2fac8adaa22c0990018cb26c8314c644ad3b547f274b3c35d1c69b62500024499214adb4b0b,
0xcfeac2db0bb249d0028526898264ad2524016c47906569307f0ea889989d250009b2770f0ad002aa,
0x27000aaaac2f4beab6c81f8b89104d3448b21c9e96c4534400cff5e2cac534400903077809822c82,
0x9a0942149c20b072749a058003c31dab09a260822b4d120800630b62de6cac43e22e4b3c000b249c,
0x1008030100501807020090280b0300d03b32ccf34cd4b4058201c07720e8f0a43524667288a1,
0x30c0a47f22e440df20ab0b60a40092f491543398f1e288290005a7805b1fc8b73437c82ac2d820,
0x156ce98ca20a029002400802910435ab0331fc8bc2037080002d8b7b472022e410cc55c7a6328835,
0x288a198ed09e039681ae17e4cb6eab9d5930a000b4693a38282ec8e2ba63b4278b71a00a000d2433,
0x28663b4039934339e27110c28001a0652dbaaaab31c330002864191c8aabaa4a12c6d00a0000a09a,
0x908870a428992ce2e0b9c8aabaa49a2f6d0248aba7483226bd64e4cd4c390f4439f82800028c30a2,
0xc46ce0f83923e630a0000806a3a241c80287803e1964c9c04998429248a14d820002d09c4330a400,
0x2ab1ca74830de7364f24b6cc4208001084510e810dc0033cbdaac350030cb4693a1c921fad06b8cf,
0xcc439e03300264b3835b20922ab1ca759320c89c92dbab4c423800c226198c7e28ace0d6c8ab492,
0xaacd40a400c808b90428268337803e1964c9c049286610a4280024221c82154399308e288a1b4029,
0xcc000cc3e0a64c984490a4009047f22c8d1aa9f900ae11e669303b0cc000f8659327168194b4ed4,
0x1fc8b2346aa7eac2b8c899ad531eab64e569303a208000e64c0ce719ac430cc0068194b4ed4aacd4,
0x208000a492286930a400b203520b0cc8a93a1dae23c7e1fc2993a4198c390a400268a20a6630ce41,
0x922ab1ca4cb22688e9043720a7398593b56c0b0cc8332a1244001fc8da708e000550e64c9c195,
0x1264221c940f4982c993b0c94002aaaacc831f66ad68e6c0ae9f8980024e65046aaa70321b0ad494,
0x9c0c710ed39ada008000c22611fa982524c0f83d90a5621c832628b2c8aeb0e7e6c2a9a84c725000,
0xa189025ca62948ea7365224a1a6028003072589726c200a029246c80d71e1aa412508215439aaaab,
0xd74b62deb1080003fa6016c3e1964f20800a6428258a097c299fe60a2cfe1a8280003e197120a400,
0x94491002c8b34b62deb10a0000807b1d8770a09326cacc729397c821aa8b9fd730f8a19be6d652c8,
0xa708e2249cac0b2c67176889c000352c6ccc5d98270000a091244009124314094003106526b10043,
0x1ec761dc942730d2346a3f89d0a33f0d4b130ea6afd9831ea42700027caaa709d000392449f2a9d0,
0xbf02c3d2fd0b000a4877250a52830d1a8fea9abf660c7a90a500286a70a52940024c9b2b31ca4e92,
0x660b63219b666a4c4ad5c60d90eabb2ad695f22d8ee2308421002fb0b17e58e2c884212ac008ba3d,
0xc228666077c74ab000b130ca524021c2286c5c776631d294002830d9986a1404fc7a442884daff1a,
0xaaf1c364d5242b32aca0c36661404f9104d661a0c7477084af4372d5a8340b02100021c60d408400,
0xb407b22ce80b0000d4211ec8ba4b1da568492c901f8a0674abaaea42c42100299c82981f889448a5,
0x2ac00c203929720a63122259ba7f1d29077a18a50007b22f1da5684660892bb17c8cb5294000a2c8,
0xa609422439c483f66db09aebe680b12d6b308400c7695a108922f2066f120e43d968ad000761fa95,
0x9982c000212489fc7293a487b1d877c8308a18b230ca6c5ebf660210002c084ab294a02b47b1df20,
0x65675934500b000c36661a850a5aac0d59e332e164e4d9f03a7a5de3d889000b63219bb571266439,
0x2489d2740092c9e142752d0002c4b2b40a500317a85a222400c829f2a8ae0b2aa2cb1722439c483f,
0x224002dcc7b4c7700308a1e861349a1dc830b08b2d09d22598c5ca5aacc7d2c2c002aa224a522400,
0x89984506670cd9aab296c328a630f849934890004d0e598c4477c8aab268a5653549359910275,
0xf0d376947d217272f0696ccb8f00000f3cdd93c0001543968b11b01943ea4dc42c21408f990d1,
0xb0ece3e9b0a8a7e21e8d2b949a791e3c0427ac113ccf4cbd31516eb3c0005d561ca6194c98bcc4f4,
0x140b49d89a6bb2222400226aaab0a5a84d19845013f0c268f01259398ec3288890024d0e83b98ca2,
0xaa4cc3c0000d4b1b0cd10004d2d0550e664c427064d95b6ece66035ab4b400298c7c352264b27852,
0x98cd1ab7663c0b24314bb6ece310ccb56bd42d4a20db8a741a481b77fceb521d88285108000b0f54,
0x1f2add98c5ac8210002027021258970b0761f87f224922ab1ca4c9a284b49845013e4b0de7312593,
0xa769e1b483000a5084922869308400aaf1c2e092b202c000b229720b6c922a867a4e920de7364b09,
0xa00370e59f17ed57cd4a22400c226120f20084671ae4b904500840024c9b2b293a48671d4282a8a7,
0xa0b8275d0b4c6d67b0d97a641605092421000a5c82db248aa19c6b67a93d48a7286499905017641,
0xa4c890009326f1ca4e922c4b219c83ac428740a7b334b0b0000d42c2c8212249326cac20e9219eb1,
0x2d07cc22876609ac1ceb0029526b0c675ae9043393a6198c3b2d000b42c82bc9c000b2296ce248a1,
0x2687cc21a0d7cf492d13140409d91d002609bde01303c17a76111e9778f644c000e4439acf4002aa,
0x6b85017641d0c9821c98001a0d7cf447a9919eaa9059847800268a9b33656611e0008f3ac67a6698,
0xb3b20b6c8f19c6b336aaabf4b2dceb084002bed3b54cdabc6a4751ec22611f29819eaa2d2952a70c,
0x9803e0ee4ba091326000aab4b2dceb22400986631783b1264d0b0000842c226abc7092270b343498,
0x1f0b426ad544d9092742224009ae789d83b44c0013a49140409d8eb0009813998926bfd84b40026f,
0xa6720268989be600f83bc36822b9959e498002410cc330024992c582d000c708f0b1a022467a6698,
0x91cde178507624a3eced78ced000cdac8d526098000a223e93474000b1a03ad132d190112d50cc67,
0x11d0b0b43b43533498acaaf224d522400b42c83a0ba2d867aa6cda65902691317c5718c597a675,
0x2882c3b498b2035336af22400acb5e3b4002e2af6864991d901511326000226c30d4ccb22a92e089,
0xa005d0019e993091a8b4aa45dd1e8067d20002c4330ceb0eaf4746a0b30d6891e000891ac6aa6696,
0xb011e2b0ae22492a4ca129ec3331209845d1ac6aa5821002a9d1c5d9264b198649f85d001a4175ab,
0x9d74a478001ac6a3b73f226af332c2b50af33000260cdb20cc000352e2c822400248a1a4c5d00021,
0x7b8e648400b6a609bcae0fb0d480002619044c5f6ba75c7f4a1f28726000b52dd640ae44e8e17dae,
0x26e820ccf419f0da61243b1e17a4e60e1f74720cbbd3d0cc0048502785e939838bc1f747124001e2,
0xcc2d0336a2641534944c33002abac8bf2600031cd3225a8c291e262c8335a0abceb44f4911120,
0xfc429e33d000332f7044f3002eccc0194c98bbdf313cccc000334771e1a8b46a264153499d833,
0x2686a1f09b9364bc7e980ec6472c67908ae21e9e3d0cc4dd4851a070b000cc0cc3cd8b3e12bcc4cc,
0x26164c5c9e887000671af52d171d92c9b19a7e0cc0022433c22610b1a847649c331eb304f17048,
0x3e89831cd30b0922a85dc729329dcb0cda8991a4106df9d5ab084009243321cb41b46a2769620c33,
0x1aabbcfeafc2d121d4330030da3833474a9b334731c33001131026f9803e0cc00346cc31c2c00021,
0x4eae3094000660b8281b47d39724cc001425193c72098000671ae8421c003b428224d9355ae0cc6d,
0xabe8d095424f1c8724186e01906e0b06c0033025cad1f82817069b8094006057b83a1ec042562139,
0xc782c1ab1cd08931f2980b000474a9b334731c25001139830ed274413f60a080f0450824f1ca78c1,
0x4e818494d126000420ff794da00128823490676003c116e0d10033fabcca369ad6bebed7d0d33000,
0x650da2601a509398281b000983451f4e9c9260008281706528d276003c116e0d10013c261c972314,
0x21ced0a033224d59270c0942c3306a92cb4a128bd0864198751f251a603e24e60c381bc729e13e8d,
0x11f4e9c90cc008281706425d80429e1fd6502c0000f045b809400069424e60a084000849627ca0,
0x2600092742944661d47c0fa9ea6260c38da13e8d084330b13c501c88201806425d80429e1fd6502c,
0x1e9490ec344000b30898c7ca60acc343e942516b82c000a0c342c6b8980fa6f2442c002609e040,
0x6d45e185e0afd9d9bc39c36482b298344443b1e8398f347115800d100205bb53d3cc00408ec484ec,
0x8201c0005d0a089304b1abc6a3442c3b30d19043196499e1ae0b000280acc22981f0ec000b46b898,
0x72e49d0a6313c641f021a60da0cc5d073497ac0f095ba0653f8207c0001706209174007f5ff0641c,
0x1f0001ab65c34d10a0911f1ae0f83d92742c3a8d1f00027ca7c229e1d4d100028244d96b9940f83d,
0x98f20a582930cb21aa4baff656747c00057158549265e6b8636774aa00f30007cc7a960d489d6883,
0x7ac213680f0cc5d095ba0653f82021000a02b263c82960a4c32c86a92ebfd959d3cc003cc7c280ac,
0x871ea58352275a20c210006ad970d3442822491366cc0f83d72d9dc3a639e249d0a8dd24430dc4f,
0x19ced0b07c084331ab652d04d676cc0d4be6934ab6a806cc1b0031ec24be2e0896789fb5033000f3,
0x26e881f5e09905e2d24b1cc290b0002dcb8b3021000b12cab008000a3c2006c9025ca4c7293a48a6,
0x24c92a607c0030e0b2850871b1a8670cec724c92a603500020c68c36d72092cac6db190cc0025897,
0x31f1d24400a3b0d29858a2e4a1c089001e020caca3b0d298659925820c00a642929a4b9905e20c00,
0x2030cc2aa070a1b181d8c7a88d100021c6ec71a82020c89280acc829930cc229aa81c286c6076,
0x25c9bc8299a60a92a8d1b1cb72e0bb2bec372ed6352ad366a86864a9245e16a64244001c076a18d9,
0x990f4000c7d2cf3000671e71ba40b82ec9227caab3adfb58af3599faa31368590924ed0007c24496,
0xc6e55640f80006b1f71ba40b72e0bb0849f2a89ba1ece2a4af72edfab4d63b6a8308ed000b47805e,
0x5e16a643b40025ca6a149100035244733b4b43e0f4780970865ec6d9d19f1d0d40092857d4867,
0x2d9120009b2b25f42800244fa92a42138fa000f41ac7dc6e9027caa3b649d21a126f172bcb0b70fa,
0x3b47d925a145717474009285713858686554291245754348bfb58d2000af2c2dc454009798db32ce,
0x478a63b4f4924ac1385897cf4002881f4b4d946110313478003d0ed1f64968515c5cf40009726cf4,
0x25c2ca18831f42c002b2328c2b1eca2589b476982a8ca00073ac8fa19c79c6e902489f2a8a73491d,
0xc42c0031bb1c6a2c8c320f1a474002e8af2dabe3e800a60292a831c6cba2bea91fc8da7c3100096,
0xac8a01c0d9c2b1890aa26642c000ba2bea91a87da409f2aa861c2b234831000ca1c02c474fa280ac,
0x701c873a247c25ec7a0c201db170c4001b86f0d7223d07cac42cc38a60c71bb1c6a308b230c89,
0x2589f282c821cbda5ac724c89000310d6961d06b19e4ad4889000932b10ab1c4d2f992b527c2a035,
0x892e18dc88d21ccca22400a5ab126cac3e8d200074c3a4a2a44e908671e70fc4c3832800c6c89,
0xb8634d21cc6b9270f138380ed0a47a5f3d0a03d00025c9a9d51e0028397c792bb13454a9b08f4,
0x1c0aba98c7a9198428820d4000b31ec245567889781a616b0c3d31b1ae9624c9b0d6c727cbd0a02c,
0xcfc8224ec72f4c1abc7055b0c2883520800a60291ca5f13a4991c5a2080024ec72f4c130cb1abebf,
0x33d20000c26bec7a08903d0002b035a3ad9a1c7f91c4e1610a22400288a10a33f0d4350009f28028,
0x1ca4991c98150890008222699c80a228428a6072480c2336c7b50906c658a08571524720800abeb2,
0xcfcbd6baa66a25d8a1950d40091da4abaaf309240004e1610a484003052026000a64a228660a604e,
0x336d32085769cf40d400926471504144c8200082224932b035b1f0cc8a8e485241c0721fc2074028,
0x224a228497208820031b0d4731d06b19cb4d4a479285a0d4000d49625c9ba6720288a1b22981c920,
0x641a0760307400226bf9bdb130c3bb2a82240890024991c5a928742089b2b0faac6ae2e08200299,
0x2e1a8abda1b02db2bc8900299c80a2284af2d88925d1363b12a08381203a0eddec3810044e4bd2f5,
0x2a8a1c33222e1b52eeafb75a14a0002bf1a6c4f42870cc89b5498009c6820ecf4000a228f0cc8a66,
0x2d926c689030eca07400b4120334d8b712a0009625c89c39264a2d0480cd362dbb71a72ba6622400,
0x1cc8226cac3eaaeac2b133c1d00298a64a12080020857138584841d1d08997ca02b8a3c39284a8af,
0x21c6ac368e0e45528b11c38561965118dae7a6b1384fa77ac765089000a17428e1f4350003507472,
0x2891ea20401109ed0de90e465681ae385013a6d436ea9535f84613c47dbf4980024c9b2b035a431f,
0x478d877a882784c3a43949adc461f97e14506af1278004613c47dbf460003a12649800d0ceb3ac00,
0x2d0007e5f851c1a704b400290c7c6a19cb4d4a959289625de0178613ada018dae7a722ac8e1404a2,
0x57682ad19c79950de0031bb1c672c54b43352ab59d907430e46518de9378e9408b447db76f818,
0x185b5c68b445590528b72ed0b75ee8b6b2706897c2a75389357504c37a0bba5194950d6f6ad3981d,
0x6d66125e8519f1b2dcbbb682c0002c0746e1bc89208732789227caa285d00d70cc887d28cf87805e,
0x1cc67a549625e610ec4917b0c9264b13c64370197d9f54dc350009f2a8a10d70cc88ac28c8298c5e,
0xc7c6a0d70e288a3a382c001e00d4821f0ec26f0d0f865c4651184636b9e9ac4e13e9deb1d940d400,
0xd4422267613c487681004463d3463001ad68eb2b30f322400bd201510630025e9904f0d4000b290,
0x481727a22400a431f18c7319e4aa56422589713e6118c00a60ec26ca8c368ea54ab29a4a19066,
0x2b299c80a62a4e832261b55992d00025c9b98489929d31ccd91432092ce80dec79ccd12c9933c09e,
0x30e9147d18c9227caa278b492889984a6c3322a38212b31ba6467c764267463001d31cc76a131d,
0xcc001cc9e19f1ba402127f22acb082987dd959cb32ca2fabfb68b02d000c7707d2091acb0c6749e,
0x1006ac7491677220cc0019c799506a00033c8ab12991d2d8afb32cac68be0cc000871bb1c6a20c33,
0x1f5e092c65962701cc9b924350b00025c330cc003b664911e01f46a00090290331ccb49245a1865e,
0xec4f1725f9b50a280ae24a7e4aa6f6bda3aa09c0d40098666280330006e1bc2c18c333b46a9103b,
0x1940027ca0744650009324b51b41af18c0058159862130982e0be248d3530b8006985b1684792433,
0x4f1704876865c6c67a58939e6c72a898b206500021634b9c8ab22a5a71967324f5118daf336db,
0x3eac71a800c332269065002891c0710d70e9164a196610cc9f281a510a7668ec8b36e1084c6ac835,
0x21636b234a739a87419ca00f31a97f13d5d9cd286f002c8b1cbd1b80098f0e27ca01d028cfcbd,
0xca95b0c82789c270031ec26940d490290652986a6985b169e011dcd912491d46fc6c6e1b4a7a8035,
0x96c44189b319b59c9d0a658a8676a8c94204314b531c0cb0186e200374e0471417b2f304d22710ea,
0x6b4673d3206bc32002c71b8bd2f89f2a8a17430cc88651786155a611c07191c9e19c75a64aca386d,
0x14c649bc330ec6a0024991c5a0c800c6c272409324ac8185200ca4991c5a09c001c8731f06100348,
0x1e4bd6b6ca1a99c42a6f0f879002cd2d8c6b42e12b0790009024c61ac8321a9adb42cd2d86f000f4,
0x4283e9b66f12828000bd32eca2dab11ceb2361ad672d69bca00fa5f1f0001e6b21c073c29431e400,
0x1e4001c0ab55a440a00009cb92e3222846f0a0321c0ab55a4409c001e4a41f028b34732dab2b419c,
0x6b479b28ae6725f9bc3e1e400b34b6672d04283e9b66f1287c000c1334d86b6cab599c2826f97c3e,
0x280caafd206ac6ec819cc16b73f332c76bcac240f40a0001e49024c6f1a8b76b6cd1a8001f0c1,
0x92828000270a09227ca1c332217956984701c432abc9e1a9902df59b299609c00c6ec719cc2ab86a,
0x111b31c49eaa0754314bc954c70018802015044b002739e8441a800640b72e0fad66caabeae65874,
0x194002489f2a8a174263c332228e8e1fc28c6ec71ac6da65242a0899846a1284b65aaf3406597246,
0x3eb3f1d400abeb22e06f000721ce98cfcac3e86d002c7b206e260b11c0aba9a4490c946a260c88fe,
0x3509c4b1949023c61c3a601c70a13c5092427000651b47528b222decab34981940098f0e28074,
0x1c6993f832000701c873a248219400b206e2631e1c07f28e8b12c0023c61326961c46792a4213c35,
0x6b72d12c00226732a8ae12c6f69c672889ac79d12e44b0030cc899019c00b1c4b12c000ca6392874,
0x6bc670031ec2696635e01af0f18c0098c4b2488f32435c7b091c71ba40b82e58d9086f0b9da18c10,
0x1783bc309a18c67b20922a88906c00480cd69ed319c001bda718ca119cae744ba33adb18c009f92a,
0xc040140601c080240a02c0c0340eccb33cd3350581b0742c09c9625c9bc22611943213c481704b,
0x801bf49c2c00352138584846b90320a58c22c8c3286af67ac2b04a36926909c00984890740000402,
0x6f92212f03c1188625588bc32001605656b7384b0032dbd1865ac0f421d7b98ef0c800702f306122,
0x2a08619832700186e200380df49d3f7b02c410eacb5865aee6074000694c82f2549d3f538323a8f1,
0x7497a531dc1f48a48a114eaf988be2f46a674401484a64a461c685aa0a352d0c2ca8421ed1ac25c,
0x138581ae8290a66c82966c4a3b503200294a148f0b00024c9b1bb48abc270009227caab1c27c2089,
0xa62c14dcea3c73012d7a5be1b12c00abeacd20c63149625ed318c001b8cb2430a2142c25a61d4857,
0x1205cc1e409589668ed312c8f0d6963d06bd141d002d444da91084190a413d604214740410d81a86,
0x21885c60a52d4b3436b4aec7468f2066f5f0c800b1c6e306af09c00076c809c631b8cb33c322404f,
0x4692d4b9c2c10143816273014003305192dbe30505170c004b001605656b8c8350031dc1e950b199,
0x1d2980d72d0410d3c4eab04140fc4bcc1374b606050005e96f86c4b003120eb162ba8b12d575bf05,
0xa1814aa9999046bc829835ab42d6c10d44b5816b8ca22088140032d12cf1cc04b001374b6060d400,
0x31ad3050002f4cb33da3b4c1423cc9a58851ae4a0ecf416e6b0fe4105000b51136a4421070e21488,
0x9c9024c14c28859285b998332b8549da820fe411af20a59b123f1ac9cb5050000c896052afab0c5,
0x68864a60bab6ec548fc6f4630031eabeac284c51ded112c00304bdabc35000b2308c3aa027002c8,
0xee6e268a1a8086ab599b4ed53104b002611359eb4ed4b70bf28cd3aa2d15394b4309a479c0a803f,
0x1506b986629049a286a021aad666d3b54c412c00a5285284a3b64630009726f201ae41c344b69863,
0x1999eabeac31467002d3b50c01980067998ab065000541666218c00928271685b11c6325c9b12f20,
0x2a06e0009726e89c28a119c6ab4da8b46c12c8670006d6499e1a86a002afab0c51b400988559a4a3,
0xc1e92284741b8651aa62050001ba62156692b0a3c82d430c6e0004067452b04b2c82ae2f992b5274,
0x9068b0e4a3d304b00262154659a50a904ae1fc6ba7c1d0001d91c142489f2aac70d44b21467a531d,
0xc787f28a86a20851680018c1d1684b19450c234c9847f25e84a50a307400c1de625e86a247e1fe4e,
0xb23102486a000a62a4a29871e32ead31199b54670030725c5ac207f9045b79a633f85a0005567a41,
0x16865c207e19e6311c6a25caba50a1194009843b1a8a1b229532c9aab0c4666d51a800c7a8932c70,
0x21d9832c72aba9266c9024f12968ad0e833194001949627ec8a5472a489024c2c0c885c282c0001d,
0x5d82c002ac32ec8ab4922a8721fa9c1a800c22611f850988a298c491a8670009627ca0c76c8a54ab,
0x1c873a542028717b047f31e84a98a32fac2194000b309900651a998c20671fc9025d4fa48a11c262,
0x198c028c6a1fc8ea18701b800a128b26c8519c7734eb61a800b46c12c8670009025ec7a531da4870,
0x2f4710007731ad1b046766cc84394d2d72ead1675556c8b87100317a18b12d470acc6f000922aac7,
0x18e4112c5b12c00248aa1bac7c7a830c4bd26e9c19c7e1dead19c00b206f1f8ab26e981cc71ab2aa,
0x22e5a20f8ac1f1b800c7b09a25a321743666829d83f19c00198bd28b1e1980019ec81c46f9007f,
0x4a4dcbdc393cafabe54707c00ad4711b95555e0f8ac1fcb2fc068f2cb81f001755858a8ce325a071,
0x7b2fd3b98abf01f0001fc37190f8453725b0694d3f72c07c002b81f322dc6b3157a4fd40502cb01a,
0xb501f902411545b98c1f001999870a1384d2151ec383f102821501f36db6998aeb71ac7a65b408fd,
0xba81f0032c0692939e0b044f254729bb2fc41c30cb430002c82ac9b26a981cc66b1eaa1dcc619ca2,
0xa80666489bc42adc52961dc3d0ea410cc4e134544783f100303f5675a15f2ca220932dc0c100641a,
0x2b59b99b120c83a9701400065b4c4b07e861bc70b209d07c001f87f07c922a8a129ec7c7b09a0c31,
0x280fa38c6821e95c807224e9207c00c6c681b0140b01f2589f2831dc1c87b20aba5472a489024f20,
0x6658c98676478560c000294bd3031eb08a32886a0b000c5caf2c323ae2b32b8872949b090002589f,
0x635929d26a9cc38090000907e1fcabc7ce825c9bb6c2cc72aa2dc67b448f0c2409045516e6309000,
0x1db0fc4f080e02c0028f1a06c090922ab1ca488e25c9b3a2db456dc300bc2eec2c66d128c9ac7b09,
0xb0e3a606826e95090002a82c0c317b04762dcb8ab02c000b0082d60c000284a7c7b093e58d1a07a,
0x25c9b0b0311fb08a1998214990c400c7e9832c8bab0e82ded10c4001c873a602c000241c0721cc61,
0x4c44b000721fb080c897a1885a209928998c245a0cc00c7707660320001d900312af1dc21980c400,
0xa54cb25c9bc7aac0b0a2159989005a0b00098e610ec5e1264cc418c13c4b459f47c931158007d9fc,
0x28ebf158000c89b0c6acab4cb0c4001c87e2289d0cc002d8b7662d19005a0c40038c681b0310cf1f,
0xa10732b320184001d8781ee8625c5a2daaeac0cb16800b2820158ac3eabeab8b916800c82963e8c3,
0x2483316831c207f3a06125c9b987201ce8fc706c194a19881d1424007400c7b096498d9cc6500292,
0x636731219211f1c928740b000c82962daac2e18d9cd9211ecb98ca2090009024713c1f0001f0902c,
0xb046b2328fa88ca6983300320a58afb04a1289130b0009841f0b02409000ab06dabcb631adb0c400,
0x90247138240019e1518d0b033b449a1859211f1c328610026a9d038184000ec499a85a000af3a0b6,
0x9084f0cc001859e1518d0b1139ae760ccc90eedbb4484214ca909992642c0024091c4e1840009061,
0xcc17a5be37090004dd3c519f5728191940012d167d1f24c44b00336a3daa1840044e6b3243b2164a,
0x2d8611ae9623e630a5a60eea2c486012c4f1724c7782ec5604040113d8e4195f60652f728186ecdf,
0x44c3a0ec6398e5b0e0290033b0c4b82e4242482cc226107d8d0cc46165a318f1fb409c26886228e8,
0x2b82e638f49c70e0e874c582c002d1b40bb336dc0b80091c5c15e5b0e27163860c830e1d02c0030f,
0xe42e002621799098ed128caf2eac60b000248c9a408a0a42c98a63178290002c6346315441abe69,
0x89e370ac2b000100472dbd18406b2c0c4000bb20b44746424a9a4580b8002bcba63b18b19a89a672,
0x7a42b000b82ecd4abedd69ccd91c630aefb5b4336182683c260032d41afc5e58a8d833001845de36,
0x9b82b0002e2b8a3c3874c80af2e8b663b18c483a0e31622a980aecb640260980030993abdde63511,
0x7482ca2d2e46f0e7153e0601e7c6e90a815bf415001474f5027c6fd0a82c0002c098260003b17849,
0x44c8a28e69062d1b40b82ecd5aec15000af2eb18b19a806000601866132cbec1a4d606816ee3ece5,
0xa2686268290ac26c3c3a0566298e7328c480624ac8074054000e0399504f12057778100472d05690,
0x90001430797e601a078324a8a3f0fa26d10e4b70a2cdb2835060002589726c241a07a1e28fa6f0a,
0xa2c2624ca89830e44c4f23247ab84668cb9d3f580a000c82d1b408c2dc35c3aca324260005516247,
0x27c280600007f1dc1cb76644fb2f1892b5323192ab82e000681ea9b0b0001e08590a4a13c2a00289,
0x64ac6d4c2e0004f122790a0000eed9c3c1f1a0240002aa2c180b31d0b8b724ed1060000626909262,
0x7c003e824060902902e1a08707f1dab8b72e74f64ac6d4c180028fc3c3a0a24792874ab8b82e74f,
0x15c180002a07caf2db1d1a07aa3c24b28900a42e000271587409000c82d12dc21c74a31a30ea3c74,
0x98ca03ea8bc808c12c001683b17849c3c4b1a04fc1c3300018280ac0b85a0ec5e12492c3e6b9884b,
0xcbd3a175fd7fd1a0d8005bd838fa3f0d82d85c2d001605adcf158001d087a3c550009024c9244c54,
0xbfd3f4e9053c4df175b916800a3f0f9503a0e05198cda27e78a404668c8ab365a666e11582d73d7e,
0x9aa63b843a0896b0b422000616217e60a1983a3e088220005a145de391e73feff760df1840036b2f,
0x2224712c222826313454952781a0a1a5018000fa15720ab8b90d868a531da48a166678a5446151a3,
0x2b02a00260c384f6307491d8dc7aafab8a12be90b36bf228d835abb08800060330a8fe9830e1404f,
0x3d9da0880063442c78a1a408a0a8740b4af2c2bb2cecdb418c4282a0031aa99a90b400ab98e3eb12,
0x10e5f094003f8220ec5e1242ac26472844f172909be6d2285796c6093cdc1d0170641a097607ae88,
0x6000c80fa2802e0a000c3a4a3245c0a0a42a8aea6cfaa2ca8098260003b1782b240930a6722803f,
0x10a6908800060f71a07a1e28f08825098740a0932b0faab8b82e58dd3ec691c2013c5c2290a97064,
0xd4c29002cab2cb70a0002e0b9d3d92b1b53098002147491aae2e0b9d3d92b1b53094003dc7891841,
0xa4b82e426b1a462c14a42f5352d0c2104a6e2558020153086507259d8aa0a800abf482fd961e2a6,
0x2bcb60931db28782430a09000c82d11d0b72e021c3a4a0a48fb282d000932b0fa08825c3a4a2a028,
0xb44932b29221c25abb0e928b909853b1a5c93d4a0f46299a008054109800a3c2a0901f0b4220a800
]

private def ch_2_2 : List Nat := [
0x27e78119a3d4c1cb353a66ad74e5ba410ff421e40b400288fea0c780a8000a8681b31dc1cf72d8b7,
0x14c620735b488123aae50b4000b85175dd8410330001c73d3a5fa0216a040f42e0030f9483814663,
0x7fc36001625c15885433000b05290bca02d1a157a5149285589e29516446153539ce6a90e3456433,
0x73c2e5f8174585ac183d08e1a08c005bd8355e1485d7e12c0014c6215b5b048eab94120012e48917,
0x1a29428678a5459118549ce6a90c330d81212e2408c510bb304b5167fe024e8230010537dd70b800,
0xbc2f0001ccbc174fd3a8201c001043fd08790360001c4ea02cbe043683d070006217e60a1c0cc00,
0x70000b71908f0f948381485198e4327e78a40460cc36070620bc124b922175ff048005897087e15,
0xc38852230a918902901c1d0232b0fa04aae634120032009023000faabb202e0b9048120028fa4868,
0x2fca32dcbbaeada35c2200035360cdb2adc630a097c23000ac42822630a1b36ca0d422000260aa60,
0x90001a07a1e30f9483c08c003dc681e878a3f0a91956240a416d8dc7aaf0882408ed0284289a6d1,
0x45942502e87f80f43ce0065c871ef3079047240f0018355d858582600320b442aa14851d30aa4890,
0x129f38003c9d5d75053f04d046f00d0002aa148522074c2a4655aae11c5b9a83c9482e9f026cc13c,
0x6c14074150601208823a531dc1cb62dc2424cac0728403c28096d9a16472a029670beaa14a42f53,
0xa10b71f7080c84eb050b75dd84100f00001008030100501807020090280b0300d03b32ccf34cd416,
0xac03f0e954a80487ac4c3817e6203c00c7707a10b71f7080c84eb064a0c0730480008c3cc7707,
0x3e669843903c0004823c74b62ded104800954130531d048b607c120007a1e252050000e05f98813,
0x28e881f4e8c82d12dcbb37adc060009564a15c15000a70489129823c3814002619d43804800048ac,
0x2e4bc356ceb70cd0772d04100419d87a91011ddf07800601866123d074005290b436e90700018e64,
0x1c0390e26605418070b62ded103c00ab41ca881e1f688c5ca332eceb0cc3352cb070003a352a86d1,
0x80ba236a70480090850988399a4ac28f20a00b63a31dab47d255a0048000500f25c9bc2a6104878,
0xa187d3a28bc80ac03c001e02c04c0018c137a4e177848928731c0121e8d91db1325ca80a320a7d93,
0x3b32ccf34cd41606c0d1a4802071ba3e902489f2ab0f03c3a0ef0e9541229ca604e4213e4a1cc70,
0x527b11e429284e054000e04d93814000731c320a18e81f412000010080301005018070200902c0c,
0xc94beaa14a42d4b431b87d92905400a06700e818000af2d8e863827a8aad1f4d6c2317b5da063e81,
0x989a007000284a70dc15b398d990180fe42905ef1784c0ec601f67bc228663c84c8da0ab4c5312d7,
0x2e8b63a027a887db2f4f35288b0ec428c1e0001c2bcb63a2ad1f708c5da007000b44b72ed90ab6dc,
0x641aba81d002f9bb1474660c0940049d2982db806424000b1436d7cb41d08c000e4439c822000af,
0x44e27b412001df42510090254532d61afc0d0240015009024000310772d40106451ea11c2549e0b,
0x2dcb82ed90ab6ceb7262354cd050229a4a3c3a880ac7dc2b52904840feb608ea1076d7c959709010,
0x1807020090280c03b32ccf34cd41606c0d1a4802071ba3e902489f2a80f3dc9726c120541c07ad1,
0x9207da20a60a26909cacb441500021640a160262748341385897e4828c7da2014000010080301005,
0x859028e6904400056d11010a04400040113872d7b5864101407015110417ac1000042115eb07000,
0xafacab30b02fada054002dc21640a1988220e4ac7eabe05c190690b6e014002481f6882982809c11,
0x4011644140542809ed12b2c65290b52db80694c7e8390fb08c387d2a32604000284a60dd732b18c,
0x9a414002d12bcb6638273eac11d8a3c2018b319e05000c28970403f638430450a1cf200400097473,
0x25cd904e869287d1205c2268b28c17b46cb09c17000b8642ce9b98e0e031778170002805021640a3,
0x54130540005cac42b0d1007d9a686a20a605c0005ca129c1325d126303fb3018634170002bc3814,
0x27caa03c121e87804017644430641c9282b29c1504c970400016089070001cc76943080e419000a7,
0x541325c1500001008030100501807020090280b0300eccb33cd3350581b0346920081c6e8fa4092,
0x14a42dbb074005113e7e01c000731d820c23170e5a0c4ab02b0fa064003670a0702b92817000a7,
0x17e7d9e5e9129009283e7e01ca20e947db70680040c1c0741c002620e5f87ed2308000b1abe2dc1e,
0x2a80f0487804042644431141505c970a01909c1a9f822b459001c002b01e5290b52d0c6e01a08040,
0xc2811024000040200c040140601c080240a02c0c03b32ccf34cd41606c0d1a4802071ba3e902489f,
0x280002497a1b0a1f42b0630dc38a3024000a0091cc76a7e88234149200900027b45909a67207c3b,
0xc6e8fa409227caa03c121e01001c630280963ad12e190b3a6928f0ea202b1f648024002b10a9a440,
0xa207d9230d0ec492b26d6303fb30186340100001008030100501808ccb33cd3350581b0346920081,
0x10080301005018080581b0346920081c6e902489f2a80f0487801c09284a704c9729b0e
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1293 74 0x534e4924000000000000000000000000000000000000000000000000000000000002ddb041440400003ff2810400001020cffc2e0088000000002c1c000000000002fbc8201b864000086800010000000296e3a073fff5fa96e1a003fe35f81081a043fffffd5285abcdb7fffd5081abc1b63fff277f5d33dc20e043d2647408384701fb06aff7c00000000000508003f7effd7c000000300c5020000001799bef8c000003bfd7bffffff80018b958ffebe00003a3bf83eaa9f00000010000104881bbbc13bb77e6000038a13eb6bc7880000180040003100d98381bdbcc6000018b81a5b9e798003fffdfffffc07f3fffffffe000003fffdfffffc0003fffffffffff8018d028021e33fef000000180002b0000000042250d3fff
      ((0, Nat.shiftLeft 1 48) :: fullF) chunks_2 = true := by
  decide +kernel

private theorem refute_all (a : Nat → Bool) (hAll : ∀ cl ∈ fullF, validCl a cl) : False :=
  (split_var 48 (fun hT_48_0 => (split_var 33 (fun hT_33_0 => checkRef_sound leaf_0_ok a hT_33_0) (fun hF_33_1 => checkRef_sound leaf_1_ok a hF_33_1) hT_48_0)) (fun hF_48_2 => checkRef_sound leaf_2_ok a hF_48_2) hAll)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 :=
  fun _ hF hC => R45Leaf.refute_pair (by decide +kernel) (by decide +kernel) (R45Leaf.refute_all _) hF hC
