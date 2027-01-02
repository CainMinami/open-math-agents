import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2`.
Refutes `cube2 ++ baseF` via `R45Leaf.split_var` and an 8-ary `OTree` kernel checker.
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
private def getAt (L : List Nat) (i : Nat) : Nat := L.getD i 0
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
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

private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6], [3,1,2,0,4,6,5]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12], [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9], [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11], [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14], [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13], [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10], [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12)]
private def localBaseF : List (Nat × Nat) :=
  ramseyClauses 7 466056 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def localCube : List (Nat × Nat) := [(0, 2 ^ 55), (0, 2 ^ 53), (0, 2 ^ 25), (2 ^ 16, 0), (0, 2 ^ 17), (2 ^ 49, 0), (0, 2 ^ 48), (0, 2 ^ 11), (0, 2 ^ 8), (2 ^ 1, 0), (2 ^ 0, 0)]
private def F_all : List (Nat × Nat) := localCube ++ localBaseF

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

private theorem transfer_refute {F C : List (Nat × Nat)} {a : Nat → Bool}
    (F' C' : List (Nat × Nat))
    (hEF : eqCl F F' = true) (hEC : eqCl C C' = true)
    (hRef : (∀ cl ∈ C' ++ F', validCl a cl) → False)
    (hF : ∀ cl ∈ F, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  have eF := eqCl_sound F F' hEF
  have eC := eqCl_sound C C' hEC
  subst eF; subst eC
  exact hRef (fun cl hcl => (List.mem_append.mp hcl).elim (hC cl) (hF cl))


private def ch_0_0 : List Nat := [
0xbe1a464444751fc1d0a4716203c6f90002a0b5c6be0001b070766f70008b23220bd800b06c3182f5,
0x7f0e7bec000858c111fc668f4be800b06f51821a87ef7be421632a31106b7f19aa7ce7be4009e023,
0x679a4694f10a5c4bec00bea7808efb290aa875fc210447c2fa002208661ebdef8679a4644f1111c4,
0xad28e1dbe4007f85d146f9be9ff2aa208661ebdefb3feb99f0741ac1276163301630027808ef8,
0xaec00bda84036f97f9630fc4a7f2fc9e27e08d63000213d19abf00057dfb039639ec200882366163,
0xbf4ada36fe63194082fd00043115e6bf80087c76792bb0858c10e8d231fe129fcbf2fd00278aec23,
0x3c70200021632fea367c3ff01000200882366300000ad28ca9a3587bf811632900805e652ff0003f,
0xbf40058c62184be86afd57c0e03eff87c76c027bc05c5c085d17a8caf41731158a9c2958c00a367c,
0x7a7040021f1d9e4156fda321005c9c61d6c2908116dfac0c00a367c3feff00048156105a09b05a90,
0x1b9797901715679c140057c0e03e7b08e78bfefe12168c0cad28c953f58785c179e455769e430c6e,
0xbf4002b4a32a495a358785efe04594088239e0fdc144a12e79a42d405cca52ebf0e30500213b3492,
0x2fe12055652107ae8c0882326c66bf44b7b46b6c0ee6ada90cefd002d41acca6c2fd3b94b6ac39,
0x9c3fe0e6bcf4c1000188612fa1ac130587c76792bb086fda36ff3fe7a08ef8ae1a43284da32fd,
0xb7ae0b88bcc24007b2b712823a301f32a7bc200087c60b41ec12b070017161415c18008762029305,
0x370dc002e29a0bd449052de4c2f4005093f05d2f00153a5cd94e92fbce722f4bd002efbc12fbc000,
0x43cb347ae592e5418cbd002e0b890f4e8003710fb88cd449059311ebc1362f4bd002e0335129764e,
0x8689cc181f329659ec2208dbf3f8346b44a12e109f4314bc1554d3a33511449044165d370bd930d9,
0x1d06b2f55faa40e03c229ecbd0004a2f68cbfcca2f4007b1af1803486ac0c10473700004810c2060,
0x343d1bf86cc34e800182a67306a3d21b8609c37000ae4dc2f61fc1c6057eb70380f08e7b2f400,
0x129e38386c1c0f485daeab0e9089ba9c80057c0e03e7b088233721a87c9c840554e9ce1ac7476a54,
0x84ff2f4485a2549c860a5ca43d2197309c08e106b84a2f400862cd2704a842970021a87c9c84055,
0x9f80d03d7157c1f06e9787f072fe542f400332bbae074a5c0012043115ac69a800bc2a09d4795000,
0x86219292f00021c86c6b39dcd58c00aacc053950054275354d001630f2fdbdaf9c14842f67808d94,
0x5340058cc430d85c2800682f387ef7710e70a61b7f2af16dde310c3616fd000607746a1b563bcc00,
0x7ec54145da67b0abf400bdaf9c15fe7ee842705d15051bf42a3c59eaaef387ef7c29cf3014d53812,
0xbe1c53c18d64d9609ce367a0e13d4d0021f1daf8bf68d1745ea32bd05cc4562a70a70b0008c271fe,
0xb0c009e0239f83c53462184bec2cad28ca92568d61e175f2fe1745e05de6af55c14836302c375c76,
0x30deac2c0051282301b86ddb31d86b3ba0e16d963fac8b5892c2c0017454791da7986e161e95a0c3,
0xbe4953f462184be85d7ca3587bf81105ec3636790f04808d6864b0b0d827658466382abe1bc1d86e,
0x67f0ac3800bfb0d0f05d6368c0c03305d59c34007905215192840eec3400719c40d30c000ad28ca9,
0x5c9c6c1873b8f46ad590c30e0030cc368d2309c3c67abe30e7905215210c34000f1fe7ec54145da,
0x3704887d688413a151ce1ac7476b0f00062184be87c76c342208f000f1e4148545a1eba3210198c3,
0x6171c4060c44a43d21e73874c480086e24307110021f1d1cd3d13a86c29305b7c400008823c01a1,
0xc370d0016861456311dec5400182f3add9fbe3140005215210c4c00595e578de41584f16d6805964,
0x87c701b217769db1d056739c15a0f44e8e98382916eafc4800c483c7f9fba105d1471487f1505710,
0xc149c3ff0fc4f0dc48602fc6d769db15968c4558738171d1718da26304bd000f44eb110a544c4400,
0x1fd72536dfb78b12d25995cbc2ee4e2c4003351433a5c53400a2cbd0f95f0380fbc14d0870bc3af6,
0x870a6264b1a4c5e114586496881cb4119950d0313e1446d0c12c4007418b30427510b4002f0bd8a4,
0x1fdce70572534f4b7adb41e36002931784516291649682621581cb4119950d0316d544306360021e,
0xc427abfac3769f714b0b0023686a1f2507085e36000602fc6d775dc2c4701d236bc2f6c14ff27494,
0x5a056b01e51770b0030d5a0165cb0b181cc770f41d21b894c1c2c0085f0bc2c001585276f0d00015,
0xbcdec62c44c38001745866e0d3bf0e002f0bdb053fc9d2507f3bf0b3106b734f40cc3486e7930c54,
0x660c00a5b7c3c00181ec1119663c51bce0380494c3c005a056149e50f30eb002f554ef86a0d80c60,
0x265e781c4f1104e65b0e000943be079e4541444e78f1000056148587943cc3e1a274943bd7d85543,
0x18099775dc81c5e11474649cd0d2bc1185b2d1e7c3c003106b734330d30e058c3a4f0fc421a86460,
0x5a93c3c9d2507f3bd7d81f12779dd1185b1819985c3331b10c2c00178457dc54139e3c480086a19,
0xc4a7968437c2c00a98c3870c49e4370cdcc8d8008db0cc2e1f870602fc6a774b12c400c2f0ec3568,
0x73874bfac37df0b00291c2c98c2c00158527970e0016881c1611a935f9e5152361821a87e171fcc6,
0x1b6a6c2c0087e171c310002f0c14ff3709487e171c30f0030e5a30bbc3053fcdc4e8941fda187e17,
0xa4ddd17b120002208f000f291263101806da9b0f0003e57c0e03cb108823c003cc2f0fa4498c4060,
0xa42093284687ac03fb180004510dff59a901201c5a3170002208dbec580086b1025314000602fc6d,
0x12c497b1ed78de7ac869154330d3166adbc0bf19002f0bdb053fc9d25316653177b2b912844a55ff,
0x81f1a1371c5f8c69e4370cdafc7400044125af1c002d4b5c74c6c0012c4578df71571a000602fe93,
0x121e4bf8557df1f002b99e86b049bf0d2b51284ba429532b1e0031986a1f274941fe17c6c4b125e3,
0x27717c5c0008823c76f0bdb053fc9d1ff1a183167306a3d21bc680087f1ec7c49c6b1a002d47fc74,
0x6bd680a41532144c7800a42093284da571f000602ff177b04ba4ef0c14ff3beb7c740011693bc2f6,
0xc6994c32b8c761a87c9d250ef1d1e4bfb1e0e42f3c7058231b134496af1a0031e9e812c7c4b125e8,
0x7b99a1ac740cdde7699b15c4d5a208054f19f31e0027ba382208f00684fb822d31186b77b1d0003f,
0xc1616180bf5f9b6510c0c88002989d867210017da3898c800086a1f27494c743cc018c9d30c110ef,
0x216332387f14c7b1b7fef6c7800180bf7b290113230027ba382008823261a19e31d0e4383ee1f,
0x7355c09956052943e18f65828c940086a1fc507f3bdc6715c43e0351d220ae6ba7b844631f039724,
0x8d800c883cc031e9e324180bfc8dec776906305b1b6f864451c961e3e2c0659c60c31e0006b312b9,
0xb86e24af22000602ff17a405e1627ba396808823a9a781b46a79c5b63de50d055731c88d8fb3ca20,
0x8823c00169e0465f58f794c60d0559e5fa7dc372209c739721acc0c88cd338cf97245974b7c9000,
0x174f63d44fafb1e0031e8da1a87f142507f85f24b52901ac74059da5a0538d8001145e161f59ed68,
0x9e04663c34c91e546a50948b59480018c6e6d3240031ba4011048165f16814c4874b003027b5615b,
0x1b46a119e5156797a8c694800868941fc9f85e1d8808f8071e1145ec8a7b334cf4102008823c025e,
0x84396303ca389226201c744eadb1d00252180bfa405e1627ba3b2008823c00ab248983eaa685a01,
0x6304f1386ab031ec78008821927f20000267271e27d00865963e31e0021d880f53e196c78009e2b7,
0x6d8f5c980008cf89ec3cc7b1286a1727c631c06e821d37544ec7800718ef8621a23c60c8e017b1dd,
0x510c08d8009ef0c0f0513c19bca000183237b31dc7400c98601b5ddc9c0086a1727c631c06ec921d,
0x15f0380f8daf994b202671e9e021c9f1d86a1727e1da3ed38208f04ac95f46bca022684390e1b8,
0xc331d0028f04a905f44b125e35a04d05572222119480f06d3f9e4223c30c948009ed6c3e8199e652,
0xc331e3c31e0004d139e3c9c009e59b3181911abe0d2b412ebf0c5c9550c8c78000341b4fd43088f0,
0x85c9f876d38208f9480e5d31da4727c78223e93f9e59b300c6064466e2be0c4380d1539e81594800,
0x3eb1d00055129e3ca4009e59b318486e1680e01552f280031ec9a5294800180bf7b29312f1e0021a,
0x114433c2097959b11b1d00022c740e03e913ea7966c171216c5a04b05a93c74005d31d4fe9130328,
0x12c49651e75a022c59b10e0c14fd4403a5200329c74bfc5d9408b19c740086a1727e1d23f1d6530c,
0xe68f9f80e31574834001171710e09834bf3be17ab863119d2834009e02194b1dc986d180bfa4f17,
0x2665208cf86520d718ef868bfc7b17834008371e86a1727c701ba1d821ec23c4b1384fa4ebeb0012,
0xc74602ff1e7b2f012cef71b0c0da809480086a1f3bc74c32bbc7400c5c432fde487c7494800be720,
0x128947fe7e826953321e290db334d04465c36c00b7ede36d1b4626036c00335024465bc7400ae252,
0x12c49651e75a022c59b10e0c15113f039180002365252c506d180bfc5f1ec8decbc2f6c1484c604b,
0x335124158c931119725d2df18000bfc7b1765022c6717002f0c149c94800c506d180bfc631ea4f17,
0x834db9e0214631a94b1786a1f1fc9cc6e2012c49221e87b5681a4c81d318c728f5c81536c00c8845,
0xf20d0003f460ff8228fc9e79329edb504b83400b5ed512c497a1ed5a0c8a3cfb3c70c460008d83f,
0x46b18000cd415114125197509c5c0008cefc31c58d8009e27a0e60d57c0e03e8f3c4ffc30fbc0291,
0x12327791945a1eb7ddfa088662708889cc81ad7c6c0c63ba790c03352da905b1fc5ee24ad259623e,
0x11848c9df8651687acfa199966ae790d0316d5b8320c65f3190021fc52369e20d086fe631f50f046,
0x9ea8f820390395f0fd18c9ca366e141184bafabf0d0fe0ca96b581e249535d41a46000bf98c7d43c,
0x28f8200e57d495a049b5de628c4d852be13f190001c0794952400c91b60ce0d002369e021c660d,
0x90cb836c00334d034662c7800bf855651d50f31a00021834233bdb26cc340cc29c66fe631940f319,
0x1fe17c609f4607618c6ec667808cefab71aa3e080395f0fe7e3157523c928531eb8ade46cbc9623f,
0x8084f13abec6400756a0153180027808cef9f83c7545115202ab48f1861d4600036c62184be86894,
0x46021834ef6c9b30d0330a5bcc63191871a152ae11d687a4c346000af8475a1ea30f1a001ec8748f,
0x8e7e0f05d7551800021834ef6c9b3c60340cc29121bc5a31a30c55b0de7ab86113c5bc160ac6400,
0x561650d043af1f411b280030066f0c3c31a000233be36718613e220c6400c50631c06e27d18c6678,
0x468349427646f2b000f06ae790bcee06418594437d046af834565410572a0030c3c1ab9e4ee06418,
0xc161da448f3ea019e446065e5caf2a000617ac6630db0cb000c161da4c8fc8a013351441046982be,
0xc160acac0087c9fc66780872a1545db0de3797271845bc160aca800c683c121680597dca022cab2c,
0x220c88885cd4dcb40027f2bc683c121680597d31b289e4fd3ea91ca0001545db0de3797271845b,
0x597d31a79a5433115f72732d185e47ac666c8ee0ada96499016f007e888c5ee24ad259623e46925,
0xa02af058525a1250027808728496c3cac612730b494004943c17b0066c335601105e9549400c3968,
0xb0c00b8ae04ab1700016c7168158527e9a8112c30017d510c064000ca92508cefc31c471a7e0d45e,
0xb0c0068d56c3416310c358d7d806f689d7330317002c35f6803195c3001389e9422b173351445662,
0xc670c711c61849f2727e0d4f887c3c1d2c315051681a8c5c256cd900471c111f239d88c248a53570,
0xc161da1ce7301cd73c6b2c400184be7697c1acc0735b70a7170009c3c4b19e8be2c40008cef8daf8,
0x2007c59b110330e6b5ca000150b17972778de416c6182b0b948b10003c1470066273c30b180b17,
0x2c7282fa7a0e59b9e43c31b0e5f568058b10030b27220223280f30e5a0165f572318159e67a0e728,
0x1860abe72b0031a9e43cc39686ac165f4c6640270c9a1ca800641b8640000e4f06870c08b280021f,
0x1532b0f051c01989ce02c308f24a1d8e588184bec5c1176a7a640690bc29724b100327795e37905b,
0x494f865ac00e590002b70e679ad8c4494008621d27d180021a2507f85d18496c39e0212c49fca32a,
0xc9c631c20d834009e6b631b28000330e5ccc5c0008cf8649951184f79cc32d2c3001ec7745b1104e,
0x4608f8060d9e0233e27ec4851179c67b05b112c065830834000859017845162915a0ab85ac3c5f28,
0xcac00ca8c41ae957345b1102863cf8865fa1ff2a001ea87856148f8abac00c32a002f9c82932657d,
0x711c91acef872f080ce6cb400cb45e7b1ddcac6d1ab2aca800a4e00bdb2d0005b111963e2197e87f,
0x9f83cca85d150517b1dd1b46abe19ecb429a0044cb8941ff197c89cbcf2a00218bc20339f2e001cd,
0x648b411a013998ea942acb400be30c3be193e32d17abc78c5bcb4007b1dd640441a98ecb72ecb400,
0x7744564b2fc48008821927330000f8b0e013998e6f02acbc00cb7121b69176dddc349816c455a1e7,
0x870b94a93cb45414968cc0993e312be2c37b05bcaec00e6c30005e11592b0d8e804e6b0c00c486d,
0x6045b061e39e454c48007b1dd6405b1106d1a925804547943c62ea2398c072216cb89c6400008f2a,
0xc3c6d64aa63c8e66560116c4679cb42c400c4822a986a79c5b7958f150f26af120030c648f23b995,
0x2d0002f72136c3e57c0e03cb1180622fe0db0e78c5c21c2e52cc293264885f5726405e114585a312,
0xa72a08386720cc0948786c1c2152d2f77784f11857666735a0333059b7444d2f40017845161f6,
0x430659817c4d589f42936c002f68bbe705bda523fc842b0b46867a08b0605d580d0f4b028a16cbd,
0x2506c1c2f7855dd7784f11860c7199662730a67da930d3056836c00a2ef9c16f6948ff6867a08812,
0x3ff0d6420f180f4ac9900003c1759966c3365400a3b0d7da0fbf8f41d1ce6400036ca886720cc21e,
0x14df764000a468ebd8ffc35687d81610ddb7696613c74b11647389006033895433060d00195a468e,
0xf05d7fa0d000a72a32120e2086720cc21e2506c1c2156420d0f05d6619b0e7170a0607387479afe,
0x584313966590185c6a41b1da1d1ce4e8293d31186c60305b7b0c00878aa2928e536deb7d23a9000,
0x121f683843294f4879ce1b074768bd001fb7f090c2c00b0c48c01fe9ce7ba930d1b2c4001687da10,
0x36de6768585a20e30ca387190000531560e840a336c002f4db6428bbe705bda523fc842b20db130b,
0xc004664000a2d902861e3f4a36e1b6a28f31b8179e555155e6769d1160c36a5df0d0291198f64000,
0x155f675c3cb10007c9f313e8a00195640a72a32120df8a4619879f9250fd28c566e20f3cc8e649f2,
0x5a30f8721030c5576b12000a927cfd28d8986c1730e7976855c3c0029ca820e192528a238b479853,
0x66429b1000bf990b128bbc32a5a3122861e3f5b86d8f31b9ab1544e769df30d9000053161e6ca800,
0x19c766427a0e5b80c901a34a8c8619a3c94b108e2421b624179e555150c3768bd002028184613d98,
0x9e72b00207a44510f19b661990a312001e30f3009cdd1c30153067a854f13017c640002f462184be,
0xf08cbf1fdcb8005a190c4b2d1504da3a080f08cbf1fdc4800cac333d19bb3c3ccb4006b6760e417,
0xf051643009cc52c30158227a3c5900032e78c3c665d13d2348e4661a6f6c35fdcb8001484da3a08,
0x6670b3d08c84a120032bcb4f42b212c480029ca8c8619253126432bcb433a459b0f1900032ea4586,
0xc167a3ff120027b089a13ff052fa8fbfc9d848006428bc4a120f1e3152ff5b0be05ef9bdb0664000,
0x1ac347372b00305820be1597ca5813cb4005a1f4054449e8ffc1462185e6cac00848547916518410,
0x60c0027cac230ff7ee7a24015c198305d83000a8c84832532bcb49f3fe1e9e8122f8105985b76ec0,
0x13b120f30066273c3183c8494cac5463208110ff6727a690270a4150ad5554c1760c0060f05a34be,
0xc3968055443a31db812490a3e2e0b696a120027366df1054280ac445a1cd5986b149de6904fc4800,
0x6244f2420260c0027c852b08c3fe7a684122f81008b0c848fe2a2c07fa1011e120021ec483c84ad6,
0x9cf0c054149e8393c59ba3e961385681cf1002f060e12c14be9ea8d0e4a72a3212519b9e43c05ed6,
0xf1284a223b3086605818be2527a808391199bc9c513c40064183a2ca72a321a45868643c25300,
0x1d06b7685310df764000a2ca72a083a46190f05dc0198c699b87828734741addab1c5310c8e7dd83,
0x3d2120030066273640551767b7930e18568c14acb30c3305cf64000c699b0a15873417a30a820e1e,
0x791e316c61592f9c16f6060852b0ffb32125c6a4304746d53a0a7116dc60c38002a3218787473a39,
0x6403c1216805b0e84a10be4612fb0f6400029c83b31f630c4376861be705848ff848001572779565,
0x7a2cf118663d2a12f4001545d792cc0015966dab0f0f33b9eb6cc66848000e4333f559a301756400,
0x60c0029c837e0f10015f0380f2f4f160ef0640a123b30188612fb2abfacc848a720c947ce8a7c995,
0x792f618595000a927c9528ef93f4be9e57c6241964000284a223b3026c62184becaafe3c57903a12,
0xb4843790611d2f987983001952a49f28ef96421b188612f80eca9795a093322d2654008404814dfe,
0x38100754b9e428c5dce18074bf9950000d03ccc4fe790a317738601d2fe6540060d9529ca8c84f1,
0x84a1e840a1848003f5906e00e0e14b8480029ca8c84f110d9518861bf995002f9c161e3fd95a3965,
0x1d2a1001fcbf212002b2b34f46540060d9584af9bda527fa101218300062184be19c76bfb2a65022,
0x2f9c16f6948852b0ff2d2a12a32187a133d1cc738601d1e6a84006546079a121220f294f4879ce,
0x60c4aca455a8462184671dafeca994c4b2b838a126e1e84cfd3f1b860c00294a387b2b003213c712,
0x188612fad59e8671d8396e1433a01b5d2a100183a2ca72a312a440d9cc488473018861bf983002f0,
0x9cd3fa8730c821187847b586c1c0cc855430e4339e9afae5410484a1d2948a41a3a17b510c8cb400,
0xcc4006b6133d1ad0016678b2e415129324b46b2f002e0b6cb546a3ecb800a2ca72a2918640d03c94,
0x5d46923a1bcbc00883203fe1e9eab7ae412040601d06b6b44a12f2f1c2d613da4590c69e42b0bb0c,
0x3b2f12b2784c76caf2f0027966c1d11ad6a58671d81e6e1b6caebe5a0321b834125536d4110672f,
0xb80da43e3e8f51a43c00335124465bcc8009ea8d3ff31000a72a32125331188612fa7a0e4ff8228f,
0x878ca1ae7b089bf0d2b54bc4a12c157fa109f4470c6d6a49531b9e243ccd415124124c9851e43c00,
0x48be042f9c16f6948852b0ffc1ab7ae41f1816554e1e43c742f4002a8fe6b6c0129fe8404754c00,
0x86d5f1580ec560f7d8164e8c31104fc4429591d918144301b743c009e0212f43e0fd83cb6f0cbf31,
0x12a8c32a7b9f01f43c0084b046bc470d2c060c000380f9ed530003ec4dda4e80073ab90d0f40fac0,
0xb6d1b90a3e2e0b6968b60010544903935ad001e678b2e415129324b469830010f1ac744e95357d83,
0x3860059446ccc12d800652b954c7457cb66be133d0b60004467183180bf9f4c85a047b002d695ad,
0x2d8003bcf98d9b319f04002f9c16f694a1e214ac3fd0fc84943bcf9c306c1c2152d83ec355f77568,
0xb7adf36715000cd444d097311000b6188612fb04a349f288ac3fc8c87876b59e4be3136904f11a12,
0x84d5f12b2f001fe84047cb400184be19a8d8949f214ac3fc694e9539f21357cc812985609fe32b11,
0x2a08b86f15be705214ac3fd0fb032dcbc3e1595f5a1f683c0e03c161104ea917059171064b600153,
0x77b0d13c605a31c6cd44306a4002847ef132421b43d85608175c00030cc173d0f000b62a8fe290a1,
0x5c9060b15002a4188612fb04a349f2888c5c2a4002f9bda525c0a8250ef3e61ec30701b2f7855dd,
0x184bec05fd000b60f03f57c0ea927463315c84f967044bf1fd8508c2d800bfcbe056f9bda52615fb,
0x2b0ff835702d0485a21005b0eb0e0e3d32b7386c1d13ab0c0054c3c1799c3e5fdbe6f6836a400062,
0xa98e638003cceec31b319f1500301284ee87b0c1db0e003134e9e430c6c87301002f9c16f694885,
0x27c953f4a35f1890641ac560e86c6630dda1558e6e2821d85baf0feb5ac824d8e0003609e7f6f046,
0xbfb2a5a01663abcc55921755964d8e002bcc0610176bc000fd28d8d86c5530ddaaf0000f192c38a9,
0xb0ef9bda52878701b215c356805944534c1b82db6c8af2d4f4b90b50006218704b0c00b0c62184be,
0x21012a0e6b8f4a90003bcf9672af120bf5a1669f41c6380057c0e03ea4638a8c8483250ef3e70c,
0xb7adb46cb6002f02d8b50f83f650431158eb9252848b500062185e6b9000be6f6a90487fa1212a12,
0x9d05e305dd6cc602d8000fe918440d33049670482d874ae6ba0e4bf514b600183b2a29180907b1ad,
0xb0f0ccc320878701b2152d83ec355f5a211038160f144305b3740602d4002d95f0380f54d860f19c,
0x335144566263800b82dd430d88f98300060775ec1a84486e8a240b6000212d68b29ca83e619250ef,
0xcc320250ef61a1e54416a005e2d98eb8183c35de81d2a49d1d9026034a12000c31b1c67118360c00,
0x1b2ae7110c42e428fa5a2e10b0001660e80778b64a927900d29825c2bcaf0028b29ca8c84833e619,
0x2d00084af0be705bda52214ac5c0a8c84f9250ef8798e546e042c162be802d0af0016855b0d15852,
0x71cef43000a349f2317042c00bf85d17b2ab92803e436a2f13bc0a386cc319aa775c271d993718f0,
0x1745ecaabd5a0363cd93ac4c319aa775c291d958718173c28c2bc0042f2a5a0162d0b4000a83e619,
0x64eb130c66a9dd70a476561c605cf0a30b40003e57c0e03e7e0f0af188612f90ca2ef02d0a2a36fe,
0x1d993718f042c00284a223b3086462184be4328d5e6feca80e03d535a03c0fc5d1798c7eebd38c36,
0x866803bc166a16814d0b0028bbc10bbe6f68350b000621872abfabd5a2100d8a386cc319aa775c27,
0x1850c2d80049ce5099f055816a00b61110c7b8742d8006319c110b67b90c1d1270005d1790b2a0f9,
0x5e80c19019f0b600062184bec0a7ca35c740527000a8c84833e619250ef54410a3e7c27e1e2d862,
0xa0036406c042c0057c0e03d530f10b2da8bbc127be705bd8ac7ef0b7f89013afabeef7878aa62011,
0x1d89f2148c87b2b5c6842a96fc46deb7cd942c00be705bd9712b16da5c908796f2a811cbe13cb44b,
0x3e583c821e430602fdeca004b42c0043074ae9ee12d0c000621850c60c00a2ef042c612f927aee8d,
0xfe7e54d940350b10c4569ae44328bbe6f65c6845b41f06c909516f044af000a83be194300042ca8,
0x241795b48c2d000bf8681d5d21221012ab3838f72d000a00bfbfaba1d4b1000b12f4232d4af2d0b6,
0x5abd5a06814dd22d0000f83f9f9536500d10c452c4b42888e5e412041662d0002d0bf1c96686c10,
0x782241bcbd0021d814902d8002888e814b5000b457c0e03e7e0f05d17a0da308c05e1d560f7a00bf,
0xa5c1fb428d18073ae6ba404b4001ee7b07342c0057c0f9f83c2d4b6231707ef0b7f89013a1b1c465,
0x2421c8901b860711bd27074bd709c70a8bd001013a1475202a2f400be4b42f43e0fe7e42c4a12e8c,
0x1c465758e80028d288ad230bd57c0e03e7e0f1fb5c09049e182f4000f83f9f953aec0d5b47619d71,
0x5a10c0f83f650b40015f03e7e0f05d17abd43071194c375ea71d8297350c002b13ce1086ca343000,
0x1a1b92c4001225479c1b12a8c43000bfa1f1a07575ab8120706b1c10c8bd000b4188612f8bdcaafe,
0x2f4000f83f9f9536500d10c4569ae42c42abe4bd180bf1c9660410c5741da304aca5ae7446d0a464,
0x10c2a4adbe4a3a40be6241143000a3017560bd1807387eba758c40a468a9d0c002d0311d077068,
0x73c813ab13709c126d8eb86e2440b1002bda9c2984800be4a3188618632a2556885c6f771e930d27,
0xa34be848002c55f0380f9f83c1745e431278368c230172f558180731be1a87e1731086848611a21d,
0x86a1fc0876716ae0003e0fe7e03612848002b6f9a34be9480084a9787f0718a120028c5c44a2310b,
0x7f8bd05cc438873562a7708292f400761e01aefa0010c78851430001bc64b46c1232c300062184be,
0xb04511a2aa7142a2f40087e172f4681d5d67804416c517f88c22e1d7e8812f40043044632fa1468c,
0x39d0c00054146adaa82aaa800182d17748c1b5fe714510aaaa43000ab90bb0cbd182d17748c1b5fe,
0x7f8173108c2195873e1dc4c813a89b709c163ae1b8910aa8004321faaa8c7f8173108c562c9a9e1d,
0x21a87e17aa854145cf749d1bdc4416dcdb248c271fbc299e63c2daa8008161d3a8e767ac90028c,
0x2c6528495f0380f9f83c2f50c188612fa1a87e8d1d9c5bf42a2c400b0d0c1a075aa860b46c12310c,
0x289700f30161417561823d0bd0021a87c9c1d93ac4c6b311e4735855c43c3d10f86cb40027808cb4,
0xcc423433011a0756d4f486c7230db7aa4295c00061417561823d10c00062184becc68dbfc23230b4,
0x5e8caa40043301848001a0756ddb50a4f4874ff272a94321b30d85000b52db13230ff5c03c59410,
0x4e85143c6c1aeab86dcd3a93a0021db44f41cd5873417bde8c146aa002122728d874103d16556054,
0xb0ec1a11fe1a0c2145e9aac560b42aa0d52041850021a87d85aa43cb0e17aa88c3fc9ca11fec4d0c,
0xe16551052055684e8004e8601cad17748c3fc6dadd85aa4681d5b5890f44e8007a5e414aa90003c,
0xc01a10f0ff0e0b6876d19f4a4204601cc6f1105b85dc27e4ec5c0005c13a08823c03316843c04810,
0xa308c05e1d560f44e800948bd4e90bbfc125c1530f18c9d0440550c2d690235fb8148c2f40008823,
0x5c06d239e6bfb2a7cd925a05b30eac79c2f1cdce9d0001a0756d585001e47686d1b21f5c0001760d,
0xcb4e98385b590185c514b7adb41d0c000cd339149265d48d14000f42908156017a3054615e4849da,
0x4e9539d21887484230ff273134321286d65058681d5851c8c3326246dc340a69f6c27f1bdba12046,
0x2d000861873b8176ce8c19ecc5c0005c21a87c553b89b1da8c710173d1894e800230a22d0b4002f9,
0x3c1758d5653a0015364b012d13a2848e3cd703d081561f305e8c152ccb91da19c5b30db779c73,
0x54d922d0a349e18564f386ebc1c4c36d5b77703409c6f63dd8118b4000f33b9b33cc00194677ad59,
0x2fa1861f0f56495640a15f055b301a7687630db86d8fc1be9277c464300043062184bebfb2a5a13a,
0xbf95949c7130db5770341bd8f760464e8007a4731bdb577c341198f49c002a4adbe4a349cfd18861,
0x7a5df1cc4663cfe0d1ce3fc3887616708813b1f95c00049c7130db5770341bd8f7604649c0018861,
0x8420e1bcc31544e6e9b0594e97d044591e106143452deb6d072d0005c0601c9e95c000bf92719065,
0x128bd0015f0380f2f4b408823c003c121680590c4e9701a075614333d21887484230ff272243721b,
0x2fe6502208d3f0554b3fc38875b73d0736d0dc000611a075616f9a8cf48621d3fc9cae4488420e,
0x450000e316430005a107bf8dc65065088237a53f1cc1552cff0e21dae8f412eb337000180727a507,
0x52c386dc711cde937000be4dc14c491232a7919c180bf1b5664311412afcb34dc0028cb40cc0767b,
0x872b8c9ccaa31d800226890763d2b8ad0ca12a8c5c0002889c86914000dc188becaafe5659408823,
0x11c363d0291d84da0e8c0781d6081951c2a4f8d9338d09264a434d9002deb7cd9364001906519de2,
0x47a4051c004490592e4c4693e000622fa8dbff31230ff08d14a9049b91d85c0731bea3ae9b5ae1e1,
0x23577079545c0cd448d04165f36a56442534791a93cda002e1b711046a3d5c0008706c4fae1b7510
]

private def ch_0_1 : List Nat := [
0x731bebaae6b8784393fc3213e8d876d30401f3d0a42067b6d465369686ac1e0da7f3680051c9b,
0xae41212c389f4da000dc948d942c4a12e8c51c601cde6aeab93683836400b46d03feb9c20cabfd47,
0xca84a51e8c3680036b2abf8dc738f48621d270849c9f62b0da000ff0e21dae8f412eb337000bfd0b,
0xc0cfca389b8420e12947000711cde937000be4da18107657171299ba304851cda000da1c4737a595,
0xa2cb1084b40f83f2f4d90380f54c23368622f9fdbff2abf959371b56dcf4861472a590b384a2c400,
0x87c4a32a79364002a4ad28cfd2d27aa3e140e04a12ebf9e6ba328bd0032abf8dc3c6ceb504b2d000,
0xae959124da0007337049670473668f9f49d2ab1c86296128f49e5b44bcc23680032e962a8a42a214,
0x3c16a44a72629385c4b1bded6d8702f4002f4daca959371b53d2182d09d2d0009e8393fc38369b7,
0x25a155d0c5368009e9b60e4bd0002208cb42f449b5ca7a440d03d3f2d0005a159371b56dc330e14b,
0xa73e6914fc0d51c001c47337049b5ca72a291b54671d8bd3e5b36e0ef0c2189f09032d7a4521c,
0x446609251b51c0036ab819db7a8db50d02951ed786b1412c9d2509fc716b8ba085f81a118c59fcda,
0x3f400ae0671d9b7a8db50ccf48609d1fc94b3a2512c8cb528f820f96d86f51edeb6d1b51c00334d0,
0x550002a4ad28cfd8528f8604a32c7f2520813e962a08b3fa177ff11a0e81192deb88ca6e11b44258,
0x5500086a1725182001823e5548684d2749482554001b42f4291adb1608003e61ab64ef1adb26c029,
0xe4ffa58d930a8f9f49d04618504f4640005506419de2135823e67a0e4329e6b6724ca0a67b4fc0d,
0x29090a5177075a5001e26084d2a294a58ca4521c760009ee7c9f40d3fc11a3d42274f4861950027a,
0x54d94bf8da51c711ccdc126e43f55467047654cb760646cda59e8393fcd92d0000a8ef696188684d,
0x126bd3e436b5e1ac51822747f250ad28cc58257c5d61432c9213f1ea0ee2b791046e5836400084b4,
0x54d949fafe364da3e5c7ae82a12dc3c70c5540b40021ac51822749427cc5b517512c8fb38da000dc,
0x6419467608a72a0d93fe8f27618240f481ab316cda002308dc9d4528f364000f83f2d278aec23,
0x2ba3a1d60c86772cfd000210e4fd190da60ae4ae9e23e4381355366c3c368006dea30e03c54cfd,
0x9e02354c3c3f5473e61a6089d1928f89ea3394da001c70a8ef70e1886864208902a1d41105b7cd47,
0xa59849d27000dacaafe5a0fd9e0216303c4e953088da0002354c3c17aba758f9191823f4009f0da,
0xf05e677000cdcd4e8003e5274e9591753a001dc7a4c351c0049c675643cc0198635cd0a13a001b5,
0x19082240a874c4416df369400caafe5a01651c6f6093a9e0233e67ea005e550000853a6dc67566cc,
0x18b74c44760009e0239f83c694f9869823bc6f191c5ab476151d571c00af5c70a8ef70e188686f,
0x86c5430dda850007f4bd1487679214000233e436869823bc6f191fd14856a81a70f2120016851dfd,
0xe21419067609cd29cf78623927614001b50a5980f2141bd822a0f74061827494626c405c8e9e555,
0x63adb358d747250940009ea7366cc215051b91df15e96450ff8de4a00159790529240084a7a0c839,
0x708a72a0839243cc01cd0d033928eb0aa154508e81a0213f1c5ad44309529409d862303d0da0017c,
0x15c4778afc13e490005215954252154508e81a140021881090550003695471c21851b71906519d82,
0xf24a0021a87c9d27e8f9240019067608a72a2149f0d992678aecf90f1a5364003fe8f2761824206,
0xca86b3664971c52158212f6126ccef868a8550b40027c9264a084392f5b83e6490027808cf954da5,
0x405c700073773171adb636800849b76ccdc3bc521595436400188612f8b457c0e03cda1c473371dc,
0x87616664ea6ac006a9ce68429684000e4320e1016ae1d1444e3ddaa6a800364da6ddb50a4f76861d,
0x85168371df059a1849c23ae168551468400685c25101530a7a0e5ab0f05166da100291a48ff13c46,
0xa45ab7d9ce450f4875ab0003c1458d850000cc39739c700212365c2194eb85a15450d9001c719065,
0x216872abf968371fd0586f365c76ad27195df851aa7e5ce11829660d9001b770944194c277e14,
0x49c21684da6d1b70d02963cd9000ef849b3684009e2ad3bd27000a72a0833667808cf99f9a50f0d9,
0x6ae18b2cf4711c80bdfd0009485616271ab000270a5c9684003661a6086f191fdca852159ec79844,
0x309ab862cb28ca43d20473558711c91ac170a82f872943985d1459f848009e3170859ba885d192b7,
0x65d58724170bd5c6885d65c00a802a3be18b2ca3290f4811b57246b0be1c754e61745167e1400064,
0x1745167d63398d9001fa8485e111ec85000a56890401853a120002185064849ab51218b2da10d8f4,
0x80e0429127000d9180bf1c907770521586daa43cc01fd65ead49dcb0aa18b2c2f28c812915481214,
0x3d59700293a56f96340049e80a4da10daf96884f67c2aa8318150c4a55630005b111d839c2863454,
0x3da03688e7760008108f39e94688140955676000148545a1d53115c054146345b11283094f664e94,
0x8505ba01a16819f0a9630020439da267c2485000290f6a4e0316ce7689fd001d53115c6345b760a4,
0x33e5eb991a7f400b6edc469d8001d15505616d68a001665c00868602fc72741d31b56365dd8145fd,
0xa518f3d927000a820cf9241971496805a807f5d316c447cd97000601bdc23ae164521530dd9760cd,
0x754c45729405214000a43da9380c5b110e763dfd0005215168754c45718d0505b11127099933d428,
0x197868602fc72741d31b5cd58d277f61416c4fa01a16819e0a9270020423ce76802a0bd9e5584e,
0x1bd8265c00861271785d58c525a016a00f98698d181d0754c449c0073dd2180bf75680310f963563,
0x17d0618d5701465dd074dd516c441b1cd850f87e9fd4624a0028163c28850007cdfa23dfd00060,
0x4691d4723e98cd334c00941fd24044819ec5ac9f1bc176ae943265200118875882701786e9432650,
0x6a0001585b5a1a8748c36846d47000148545a016928a72a0f963a8017a5216dec5ac6f6aedb30dd9,
0x8e518b786c7e923b7e720024a4621d8949c22af38e7149480023ce77346dc524a001a8748291b5cd,
0x1fc943bd51040d373dd16811c6a05e112722a0f865e527c84e755961b028734d3001f3948a72418e,
0x49c52151686581610e937b04469c00a81a70f12700118876252708a86e391cb14470009f83c49c9d,
0xa4de716e52001a78621a3d0bf1ca936a20339d8f114447b1a700052151e7658446a000274ef470f4,
0x65da71596805a522747f250ef470f4a4c5b7b1d379c5e1144630d927c9f46c0e6648008621a3d072,
0x1596879c1416c4f5915286180240f406203a0854548003bd5206282152a00f2913d21d86c9c54800,
0x29ca83e5b7180bf1c944549543bd27148546a168674140f29234c00861543d0546a2916743c55000,
0xa45430f10f43c00240f4a46010f05166d52000521516866e500f0f4a45270002334c2171d850d192,
0x63d54001b7608291c18f78c445500082a93c9cbfc9b1449c0029ca849d52876256209c2301786d86,
0x55052151a85a19630c457750f0029349c169e5683104877527001542fc725f5ab31c709fde308844,
0x6209c2301781e919e4511580065d1ca88f411a938045b39de7a98c349c0043d97472a26d8f40f127,
0x9e45480ce7a986c78c5b1118f1580029c90a46030f05466d0f0009d2510f159680592729d5287625,
0x15cd30003e57c0e03cd91a07534e78085c76143415a183d10f65e1aa89b62fc3ca4d81a44985f818,
0x1b5cb714320a99e1444f8490b14cd3002a3741d31d46d13dc56782a43c0015c5b79cd9000f494a93,
0x34d8541ddc11c6dc019a711a17255813c2f660170a98d692cc34c0034c299e02354c3c43c6841ddc,
0x681d6a354800615dc1b50f731c80c927000230d958711a1724170bd8d68acc43c003667da4ef9,
0x3c1798c7b044550009f693be5270d4293d18f9e02354c3c549dc1b5c572c2f0a9a21744384927,
0x9e2a65f58f0d1856d1ccac907190584944e64881290ff7e616260d300291b2898648001104542d7d,
0x3e000a769b4cd9200081291fd49c00711c90bc2a9f1910405160481291fd41c0034d275515308823,
0x7c8813e00049d810427c099cb55868754c4c955c2588f3d414805963e2962ad924f69c4cd2c4c26f,
0xb70d835a419650d43400334cf33a5b41c003657d179dd7b06d41cf8139910a82d3adc563c7592a01,
0x2361c6740017451775ec6899e5906d0982a3ac1372d5654468056963950d334ce40e5d9212366800,
0x58d5805d8d175dd1b50f7347543c000a58f66a958008c6744358e041a08d7721c31163001dd818c4,
0xa8eb715511a075ae4265590d334ce40e4848d249910d0015805d8d174517746d685c46782a58c00,
0xd8aa206f943d630a50da560048ddc7406834c001b4c47561c1a0e372d230005d145dd7b1646786d,
0xb517d16df5750463e0006acd91920913c4674cf800218868bf1c8d30802154e780f0f89f690a4d5d,
0x63d0d000711c86589ed45f4fd9e0216d5b70d42963cfd000233f553b4eb9550e53f4003e0711c865,
0x7732a1ae4934c005f5f54342354c3c5505e145d0754211ac6cb4f2527d0d00278085546d1530d022,
0x730fd001b66c46c3106b7b679128fd0015f0380f34c9d1fc943e0fd6ac64436902fc1205ad45a075,
0xbc3212a169f58d2601d5000d3098043400039530802208e78c5cfd190656ad82860bf9f6930e0f4,
0x5f21b2711c00293a40f43291c470008621a3d0bfa4d0f00064195ab60a182fe93290f4731c8ac8ff,
0x1cad4470009e3170850d6d1b643c9d25209470711cad4434006ac70c9e79ca11c2fc12b531b328f4,
0x3e000a4e90be4a4501a69f8431358da5c1f8709cb4e9632d63000213d1b2500008761b2712300071,
0x4464667400b72e1b7cb86680042dd3121630009d1fc943bcf88251c48d632fed41d6d7be540c51c5,
0x1d5e9aec6d58c4a6369707c1b7561c11e546748dc8ccb076965b88c688008848c5d4eb5199a40903,
0x601172ccb7262602cc009fa970341f06dd5871a2952b81b59d23723b4c1d2316e6740079d6358c00,
0x45c00a40ca074cb7556611c482cc8ca599a07ccd40d1134180920988266046cb30016ec440db72df,
0x688ca9ee7d07c1b3314e724322cc007561c1208d45e7b9f41f9f0323fdc96686d6b5a20001d32d77,
0x1227c0c8ff7246d331ad668f8000f88621a2fc72a4c81be4a458c4a6359d0850f501b56142a7a4b3,
0x32d17871662344367580262097621623200c44980000d07c1b5b9642304fa599d0027b9f40d07d5d,
0xa415d234489f0327002a3ada66edd85d71d231800001d32d6610dec675800010f6b84a634f83281d,
0x3d1a6a002a0a5b95cc002627ea02bb0346d6018d5cc4a231ae858293adb926000a5c1f06e1c59180,
0xae4327002a3ada66edd885902335032324d8031d2b9112365c3ac001205357566075800010b6b853,
0x206f929098ae06d5cc4a634eb43cf86b41db7166478439063b7811b260009fa80a5c0d06e1c59180,
0x5f44b1259479c20088231c4659e3176d9b17b46c260003f50d08d942cc64194686ad827a6182fe93,
0x1c472194f76dceb0003f179f342c5b34c00274943c5f50fc5e1450b16dfa7f5182cc0065cd30fc98,
0x11e46a4f34c005f4b38609034d947e42008c5716d8c7d846289913ac731beb3858ea2cc00366b2,
0xca9e60f2065c19454ccd4493e4165f34e53440bc958d09ec0d344ebbc6f44b4d0001384ed39628eb,
0x1b22a4f8ffb72e134d0e34400180731beba784f93de78acdce085c71384f6a9010e1b56159b73465,
0x340f9f5455d81d34400190687804e13e79ada0c344220e2ba2fe7d0381d4fd773084e00153ae15f,
0x4814f2a66de4b2c6dbf1dc128eb000d1acdce6d185195e97204e0c8486704e000f73d2baa44bf,
0x7a4eb42eb73e2918a80f1ad5fad84a13800be4f43fdb472032670478184a9e6b632a7d2fc12640f8,
0x1d4f80003c0fd9c086802feba694753ac009e3170844e0f03fa899c660653dc277204e0004e1d471,
0x3f6f9654cb45e943f400a46d58a9760346cafc335081d32e94a589628974854c53f400a00bfaeabd,
0x34d0e138001d4717a44811d0b128fd9f4cb45d77a4a94042f925a96b5574288c5854cb000bf04412,
0x240d0138233e4eb54d5f3e021670cbaeab871c721b4d1615ce6d5e98a9ad3fc6412047b72e17820c,
0x194e8ae9b53de1d8949c4048c846b9120cb001236ac901bc641c1b56d8f408e9154cc55d0cb00218,
0x711cdc83440032c751c47348dab24064340f4501b43bccb00291b540f315743400071ed232c72,
0x2d056260a72a0832cc4e2749434ceb084cb0f03fa8d9c548f93684e002783e0f93ac00190656acd3,
0x40bd9e8640e5e2ad84d15800341748a41b1b543b5f17a84980003c0fd9c660270a4d1158002bcb1,
0x6ccc07562a3c4dad860b52ba40498000751ccdc15a91b540d03e734fc48378982520b8a9761ac6d,
0x71de67867913456001f8a46d20340f4fcde260945d01b50c3371db519c980020b5d8430427a0e543,
0x2bc00084e1a2c7c1f47737c562603c0fea3671529cd5fc01981906509c290340e685c85606718017,
0x128adb428ca5cb10003c0fdfb7c1ff1ec90238af1c4738ccaf002c28e4651a0678ce3a18101bfab9,
0x6b1a60c82a519c1314b10006219ed4890902d0001d473372bb120b12f8671da8d898ad2cc0042ed1,
0xa2c781e47e2bd949f9530355f5b684378b3ae0b1182d4242251a067bfa3aae501158002d0b112043,
0xa40d03d3f2bc00a2c791f8e19e023ae19454e7e5f4440346219ece5b627240af000569e0f808cdf,
0x84e15498ca8d7d194be19e8f8c237270b1000af1f07d1dcdf7e2d29e17d110213846219eb36de91,
0x2c4002bc3c0fc5e57f00038b1a2c781e47e385f0b097d194682f8679f1c572c2f2bc001f07d37e78,
0x9e03c084e1a89542f867a3e308dc9c15800a2c781e47e3867808d530f1f0b057d2f8679f1c572c2f,
0x1d473372c714acb252011459b494392fa7a2bc00158af1d4711ccdc1245857c0e03cb11f07d37e8e,
0x37e78084e1a443c17998378af2c5c766c511520180c942bc00184be9e83966c5115201b2c942c400,
0xafa2c791f8e19e0239f83c179fb378b37f8ad28e8d2fa3a8e0732bc0014454679a00a8b30007d,
0x1ecde2cdfe2b4a37f188046800d8b4184beb92a7a345210d6851d8f30c6f13ddf2f4008ea381ccb4,
0xc5c731580014454806032505400062184b1b92d710f2a5a0dc4e8b10027808cdf9fa8b0f0791f9fb,
0x591e2300af00010055665a052148001583e57c0e03caf2f4213868b1f4dfa443c660de2c45466dc7,
0x23e9023f2f0c5000437ce8a13c945917f300b1b9e3e490bd000d64823c2c400b1efe1adf375c4f,
0x7cc152218632c00a4c522a27a2bc7475cbd80d662520113ec8b606927f1a5f32435a3d8f23b2ecbd,
0x66c330e5995601132e93148a89e8bd188612bdb5734671500071f17180c52f4bd0005e1105b9e9ef,
0x490cb00062186feca98f5a14713de26786ebe0bd0007c1f47737e78084e1a443c63b009cd9837854,
0xaa2be10c69599a00ac30538c035a3d8f23b2ec5200164678c00a951680b12c40079afe4818f91242,
0x2b4a37f188044521784416e8d62d8f054255583e00052a028d0d8bd8ea38180c532c7475cb113d8f,
0xc547cd235a439763b2c0520003e57c0e03c54a2c781e47e3867808e7e0f1fba107b3794d2cdfe,
0xbdc6e545a06f22804069a3d62148cd3391540e5c976632e51f9849c151384eef214800bc6f44b454,
0x984b91500008cdf9ee8b0f0781e47e385fba11f01ecde111ee7b1fcc2c6028ca47f85167af80a82d,
0x7b9990cd9b14601250998ad7f8c4690406ea3d62150c535a3d8ee3c2ec52000cd33d074565f22662,
0x2663119c766e05b0015308ce09e29138454000529e0213868b1f07d1de8e0f1549cd986306037844,
0x384ad7c1fb7f84437851c2d9ebe0671da28110009e0213843963198a2d9b110de1f451666010a494,
0x1ecde84ca3241715c81b075465202a1480057c0e03c540f05ec0052188be9f05b37e8ba34781e47e,
0x340f1153fc7022379ae0cc2950d4406c1d5d176250440002337d536528b114791f8e1c727e0356d,
0x188612fad7b567aa84671d839251436e1764041da3c45000440fc4b14a78084e1a2c7c1f477a45f8,
0xcd410441aa4ca816c4f11e08844a216c00a52da27c5b001aec70330a5435101b075745d89414800,
0x1484a16d760427a0e54306c1d5d28f5889913e2b8c46b1b6beafc3540541a4c110e4002517406e79,
0xfc98a45f80340f9cd3f088de0e4431220b844942717406d430cd410441aa4d662a0105e83900045,
0x13c74b22d81a71a27c6e5f0453351514af1a6d37148004c9394c27014800314d68f63c8ecbb11400,
0x27aa3d012600025201b104f1449f406c8b62b91ac5b00043176e480d6666c940431771e01180af,
0x9e0213868b1f07d1dc3957c0e03c540f3006618c9cd9c3782966558046932a052260be0405b5fc39,
0x2d47b3780dc2c9003988044179f43614a8d2f810055515582a0bd9fb004f148002b501c1a7c14800,
0x401fa01485c4360a8a351a135bf2f0685413c47691a30c81f002c0a0430150000f03f7ee847fd5f,
0x2f81f07c00a34ad5c41ba5d46be02a0b5a66f1481b41d9f16213446b62d9291015be7d0442d00012,
0x35a6a116d0a848379466b01b0bd7128d6f0441aa01660d8105301b0005254e7e036845b47b3782d,
0xd810bf9d213c7476ebe1a4308d14e1b845334ce4542dbc6ef4e01b0012e4da980b40054d949f843,
0x3841f06c3c0fc5d835f07ee847ff0b57c9228cad10cde0348e03988b91a00463a8e02aa01661819e,
0x39ed9b51675586b14c2673ea51902a6e82d000dd1e07e7c01f0004e1583e1103908cdfa2c781e47e,
0x58ed0a40531901d32a16a2548704e90e400b66d41ac741cdbb7402a191ba0c80003817a41582fc16,
0x32a909dc1110c000e4265583c5441c0617c518e20f8000a83064c5374468191c00f0000c8602fde7,
0x49c9016843234db744681906585a1c389c0099c13286b539b9064e7560430011c0b43e39eb31ced0,
0x8d2a61b8421ca312714c76169d1715cb1902a0982570c276e4c45694c30844002f98368c2321d,
0x86d2728c5a74c451902770c43000671d9d5138002408e86c4d0021fb50761cc6b715d30a8646e445,
0x318c4561c36e42913c0019c7675c45002cdb38731100010c62184e81104d7fed41cc4e715cb0a8e3,
0x1cec6b406b148000a4289f4bfaeabf1cc6bb182900062184e8115c572c2a098e353a1b28e8c87017,
0x2851480eace909f4f713c0010dfba148c0384fbe61d49c5a149d41a06419616389c07042610c00,
0xb439234e3a1556038155742d000db7446819065701b9870261adc10e40013c900b51c0e4260f02d,
0xbe5518368c0a88c875271682d0e4e7acc751c47374ed0190ca7027d09c2d002851480eacc290e400,
0xe7242b31d4711ceb2b402d32a359dc8d04690150003788f4604f0000d03d5a10c0010c122f810,
0x86c7349e35150000e44d16c621844587dcb684e3aea1b32854ab8390010b1521848c5b000723a056,
0x548d38a8d8421c14c6c1c1cf70068174001d473b42353288d562900445b000621844572da138eba,
0x8612316c0039d2716dcd73826395561740e0741e56951578150c28d64c5307800560110655da417e,
0x6843985616224290006f19070754390028c7f8dd0e45a1505b07a85038170a558078001341e07800,
0x7ec540002918861115cb686ba1cc4f38ce67ec290021b8d4a313c0013d187ee852580e0a5580467d,
0x39690ab9fb24429000540785f1671c42cbea356003a7d9f1a1404e519ef5078000782907800374de,
0x115cb0958f168447ece386c4f28c961be2d174002448f110440005f1671c42cbea356003a7d9f101,
0x13c751a1d6750602fc5ab1a7d63c6d094357244f0004f38c8972e160e44f0004f8546f13c0018861,
0x1758f169d41a0641e4e2701c10985d00215858891e4000943555a7d0585d0005d4608f259fba140e,
0x38c89235560f8150f8001f4e323556a40161f4008421c14cc4744641e5b93887d002851480e05d58,
0x2fdd09f46d0d5c92600042c7d1d4687507d0007d56a750b43e872351806f8b88638a376e46c1f400,
0x95560556014e1064c8d0c032182d0328c6704320007d1698f09424261cb700391f4001d46875860,
0x3295a531d43083c0005d1347d0381d56a755442a518130c85a42c3e870ca319c10983c0c80063d5e,
0x13e8c7f832188612f84572c26094e363e108705a0f27c14dd119215218e28ddb90b4c4528290000e,
0x55815a349f8be220e468700290005607829375fb1e87b7fdf0c2c9023885164b48d0621141e00029,
0x7ee841e87b7c02d165fe0a48f1c465894290030b42c62184be8ca8d2002d001fe23c441698f09424,
0x38170d5580f8000b4e40c88f7f6052089f8683c002184609f2fa8d0c8007eec22442d000dd07c54,
0x580e503a7c11000094245583c7fa8c391fa0f8612fa8d23080216320f000ae4e5a36d10546f569c2,
0x2faae5800e0f0000c88f0c8001c472195d41645a0f19613c447f82d0b4002f810ae5510c04f0028d,
0xf852816b93943e0004d39d8163c24391fa202d1180730f83e00156610e313c007ec4d0c9fe1650b,
0x298290001e178290b43c110122f81016d0b1645a49c4f0555c5680e05d580f88f8149f2297f07800,
0x258c316a0272c5119c4e750730b40042d181645a23c960a4711cc79774641add50b400ae4e581ad3,
0x115cb38e1b258a38b46f191d5741d61ac3c0002d184be5800e9f02639556a3c91278a929a188aa06,
0xe4000b45e17c560f118258791bc640e5d574dd01ac5a735d63d4bf658240d550a08c60b40018861,
0x9f41d5d8946ad7431852000356858f138001a0d31922a1e46d21a300f80075a1a34c3c000a5209fa,
0x3886b7021c38c5400052169d41a0641e4e2701c109852001270e5970f0bfa543e755d01b0c47344e,
0x9c00755d01ac52000521d4731505a49c390f9d57406b0f80034c3e8c83e0016379cd3190531e6c5,
0x75fa6047f09c001a0641e4e2701c10985400075148d31921a1e4bf38a95700e38706b329b99f427,
0x7dc5309c0075aba734643dd820f00016c3e1359709c3c2fe95151d37405a1b64a49dcd1398f9f4e4,
0x1946772c3e001d3750730f0001785f1582718861115cb38e1b8703c1cc521ac6460a1513482252c5,
0x1945434c7916c73219270e5dd8c1821b45400062184be5800e9f0263968f274a68621a242061683c,
0x928e51398fb4c243909d868bf5418104018a595c04c27000711cab93961db4c392761a158001a064,
0x8005eae560098c45595ca50140a4003742d09c3e42c59168541585b49c3965ddd754521b029ae5cd,
0x2fc6d605cd0404e0a4963d57e658180942457282559cb6441417a962ad924f69c4b1304ce6f0a400,
0xae5dd0986d72c3e002f923c968aa168b4ab452301b42d0003cb08591689d299277f48365e23741d5,
0x2fc5e605dd0406d581cb038269f029000291a06434c2d0f8290005f1650b138007c48365e1a8005e,
0x2082d0004e0a4711c8650f2c21689d29a18869fd208290005b0a4751cc52190d30b5f120c8186a00,
0x1ddf0078000a4620b61a0f0290009d1fdf00f80020c4d7bc3c000711943cb08591689d29a18869fd,
0x179815f9ec77410060591686d1a9605700e04e7c099c93da1409c001f0777c0270001e09c3e0a47c,
0x602917c597b02d0015c04cc074c527405a1b614734290003e09e18bc219c84a825e1a7fc60188bf,
0x600e7a951a40583beb7ad8300f00074dd5168c67f4293903c002192a08825ce486a15180bf6057e,
0x602fc3c2a0a713720cc1fda2a1e365d31c2371d1cd3de7d0395a5d0c00f0005f83c3015c568c6,
0xc0f0b01f787c531addb15000b505eae6d33944e000a829f20cc1fd7de1e15c708dc74736ba3dc3e,
0x21f1d06b8d9cb0982538dbf8dc8a15a79a54280467616000318ca5f97c04856001fd220e4659c6,
0x1505a1745ec717e3015c56c19174001632027ce4c65c63c27915abf6867503817a415b048c05f05d,
0x1d09f8d9c515a793c02d0005e15f1c5f8770655c5a4155800e9f28f3947c0015b5ad670547700063,
0x518e70f800745d714c567de793c03c0005bbd82d2507f6adf51443c0f84e174521b8541687c75c58,
0x72dc5098e39ea372283c0f85687cf0afda19d40e05d7c56cc00f000572793002b5ed7e044169d974,
0x87df714dd1150c63297c0f00057279a54c00ac115f27603828518540016003a7ca3ce50f80011636,
0xb4005f175038540021a60ad42507f8d83c1692763d968dc283c08a55e1f04456a543c0003c28c8c,
0x2f83e1785f115cb71426094e386c3c2a0a720c4d8c5fd8dc94168a32332b855f714dd1150c63015c,
0x27c897dc5d0015c9e5693c0147dc892397a0f0c54692096058000cd458cf9325e4683c0002d18861,
0x15c5695b05c98000c1055d10f8531f400184be199830f9d3745d41786e14c6975dc5160c63297c,
0x1626298e51bb0ca2e51a2326192d7c238cf04d7a16000bdb20cc1867dc7d2b4002f815bdb3061899,
0x17845749c514cf06599309458000982643e178ad188611998317445715d1751d7cb8531a4cd45915,
0x6599309499001fa7dc882300027c897dc5d000a829c83864947d4511605a7f5fa46062184be1983e,
0x7401814d5c5a4c12b40027cf0859c41c0631b9d52b400188612f8668683e1fc5e115d271453230f0,
0x2188661a25cbf1a97e605de0605ea54af0011825b2023ce463d960a0ad868602fc6a5f98177ac5,
0x87c7d00330220880007d14d56744e33017b26400266f62b4af1fc8c2c06a1a44e23000779db14cb0,
0x1f4001f6188661a25cbf1f290a55810741d000941fc7c7dc7d6197b22a16264c0c71ee7b1d11831f,
0x159c58da793c01d000c13017b2b400180bf74d7e300990021a180bf1a9d37b17e606c53041814d69,
0x328c65f01d0015664da932028a427505828002f62201d4609623c7c1f49f85899138ad149d71b874,
0x7d47f074002305a2601d188612f866869820f9d3745d42507f1786e14dd7716361742838df73c279,
0x4591533eee9452a42a4e0a0006bdbf39c2700027377210b4580745f14459c703e644be040e2bd981,
0x42f6221ee7b1516044f1a460054c8779d95695d1b8577d20e202050ca1f1d0270a0c5b850a0a000,
0x184be1996088e2803b021d9c50b4007b9ec1a460764271b82671956054c83070288c2d000dd110be,
0xa30b2d4dd110e22f9eebd8b61a44f215de054c87d15d15c280002d388280a0007ee847f08f0b462,
0x7b2f616c79181811b827809f22003e0008f87c741adcb09c2609c00c2cb5374e21361b7c8820b400,
0x5f98f7d6098219215c804d0778c9810653c0429e5813303a9909c00c402709c0037444388be041ee,
0x3aae07c7a8c9f020026001ee7b06009ceaad426726b0bde1f3787a63dff15c260002707cde1e87b,
0x538c6065b9560e70a0007edfc7f88f09c0017c511671c644240a02d0f9fb7f08f09862184bea3560,
0x62184be1105e115c572ce30f916456519550814400316dd4203e000cd4566198d210b4003286b,
0x23c4e15074301d713800a32d9318745faba059a1529460a82a002351b9c572c3e45915ba6514203e,
0x21a0a89525c8684220201fa0b6e2b76e02e82a002150f84e843100a853719c4abc350a80027c9e,
0x9809cdd1445bbd88813c151105e0a86079c2d854990a80025c9621a19880807e82db76e04842d,
0x1b429000ddbd88816c292582d84029002155f83ec808f3928565829038173d5580a400a321c3183e,
0x64a328be2205d0018e790d9c24f29aa65330d800180622fc297edfe2448f249f07fe38178807762f,
0xa16050381617a90138007ee847f89123c927c1ff1783207cde63c250915605560a340e058806227c,
0x168290d8dd1461a16ef62204f13a8c8421c2c02d3106b1b215a15cd0f8e763d46090290008f27c9e,
0x8402a0b4440555a260c4168b00f80017853748c15695d0382d00012059605685e14cc17482a0002a
]

private def ch_0_2 : List Nat := [
0x87c3e184be1d86671444179d27585332a102249b38e9055993044160ac3061e850a028002f62204f,
0x1782b0ac00bda1d13c4e0c00018466115c5748f014d93094e36585a838db1384f0ac007fa8c3761a,
0x7f8ddbd88813e10304b02605a09c0023c91461ff37428000280ac270d85a09c003761a27c302f844,
0xb61d110e5056c02605a0a400180621aac622090842cd2c05a0a0000a427180621aac6775d017828,
0x2f8661105e759d7748ca14e102248e38e855581605e7d61d583dc28002f62203e13e108782a294e4,
0x38d968385a0a40023c9628ca520a85b222a7c83c3c2e0315934a11d420e39ac29001fea30dd0a029,
0x64d960942b000dd0a8620a42900320460a50a800184be19844179d6115d21a5c514c29860f064c25,
0x3798463cc10542589622a35871a45e045d70b47464dbb3c02b0002a0ca181846617845749c514cf0,
0xa69b4c5354f27107c004c93ba6029000280a5fba130b2408e2445a7c0850ac6018a380a0000ac1f,
0x1f3742a1441f001fba130b1349024c8e244de1681f8d233611f063c6e05485094247028d1863a,
0x63020085940fc430781d098270a01f7fa8c374511345bbd888a143913e100381605c579f5583dc1b,
0x1d8d1ac5b80cc1e000a520a1e7cc7611deb074000040200c040140601c080240a02c0c06c3b0f442,
0x14060280c06c401043a65020088230340f4fc0d0021886c8926d790380fa3e8e120fc565eb6dcf3,
0x20b30880ac7e5f611c1f00001010050180906c401043a650206303d034e0a44781f9f803c0000404,
0x1304811d917e4392b0ec12979a5a880381a5b01d00096279f57e04c3f0fa7907619db80840016ca5,
0x188612f81d8621b450a126d7903a8fa38483f1eb1d867879b83e81d000a520a190841d87876791eb,
0x86918aacb3f0fa132ca191b76e06b07c008621b0791426d7903a8fa38483f1596de241cc1e0001f,
0x9a92909800b7edc42426000380ddb809400120477e5f32b0495e696b900e13162788c709000258a3,
0x1da1c45179038160967c0985c11a7d788f7c901e001f90e4fc6ddb36e0736d033728f30991333eeb,
0x7cc390b8ac3b04a859ed1906b6d824001bd6fa2c2b0ffa441f00062184be078a52081f0916a7ad59,
0x180bf091851d4683ddb11b5ed09c5c9f4f8038f45e024001f30e44a09c0007c6d791eb13047645f9,
0xbb176454a1300e099659f010098001704611d91789eb0b8641bc706d829001851d4683ddb70a000,
0x9864858863b332645c2b844c1cd6507c101ad798719ab7c0e26d29a3c1f001b71cc1f1ae1c6d825,
0x7ef925a915e0fc2b0fa03a161906f6da2c1c06b6dded2fe8a9f44b07400090280a5f97cc393f0ac,
0x7e49d1704611e186442e07d850a41e1801d000f73d0f807c007addf1c0646d81e0001d0785b29482,
0x3a8e9f0aa1216a324c3a49b1170461bde207c00876b9210a2121f607c001341d2a0a720cf1c4a91,
0x6c0370942f3295509800214ac289f87da912a8477e424000721c4656ddb50e0fc3de9107c612f94b,
0x7904c644e9a22080641a55696320aa9f69112493b1c2a0014b9f00e0a0002a88ba3e25038693214b,
0x4242d0019181ce90ac000a0260dc250bc7664f27646073a4260004811c280e037095b76cc761ac2f,
0x645e41302600113338cf99430002913f1440ac4c790761b9b88a4fa21c2d44cce33e650b400316df,
0xa3a253202600179038c36c5b00982d2a88ba38fc9f5440c2de314d5b8d193526a2c92695e3d3b06e,
0x24c8e83c2d1dad60c904baaed49036002deb81240c8000961e52ca903a8e0b4002842624e912a88b,
0x254f0a19933cc32b78c535d0895c3900113444cf9aa45480320002d1dacfb5832412eabb5240b400,
0x9800879b83c039000365e40e05cc36c02d3f27d5105c052960e476879b83c036001e4b304ca50a9,
0x184be199870442a5a8260da913f0936ddb35e4c805e7d5105c052960e476792cc132940acf03cd93,
0x188612f8215e61e038767904c644275ab2c3a5f57d09b074001204758827a596c068270021887462,
0xc040140601c080240a02c0c06c401043a65020088236303d0340f0741fc4824098a52089086620,
0x81c1f26c7f82179b332c64cee0900028c81878767904c6441f3a8e96c821001f57d09b07c0000402,
0xb82e22e8bc968b847e427907609c00880612f821a44241da1f254fa85db61b826001e4131910b8ec,
0xca727681f2644e90a80009c611d2b9739b789c550d7216fd781b0167969317027002d7171f3cc8c5,
0x879f67dc8a3ec270a82107f271c3101b0ec6e8260019107cec07c0018474ae5ce6dc550d4f46fc6c,
0x2354382014156940a800204271842108400883307d9f73ec1fc9c70c406c3b1ba09c000988027d14,
0x8751809c80098000988f87821a442a8802720021000611dad77905c1319107c2e3b08085e07a1cc6,
0xa58c81727d0500064c1417164a541905000658316ddb33202f5114b05017a5014002910902a09000,
0x7e910b4140007f20187044142549e82209172d6249790c8c3050000902d3b014b3028a2038069b7,
0x2549e184be85d4b0a00e05a90a385c3e9b86d86eb32be64c3105000098612f876791eb131910b814,
0xa1e4b58380dcfb131b3a59913a617a20c604d430900087c25c80282f8210016a087090521f09518,
0x3a617084000504811c2109320880807e5fa3ec28b02b90406b595de1304a646b50b014000612f876,
0x1f3b08085f108746f205b46c60a0b06b171ed63c4b09000040155953f131910b943311b16c06f,
0x63c1612e930ac000b8ec85f101bf276d1960b02a001910902400291098802061d098007d9f826c26,
0x84000904c1402a0b7270adfa2048087424000701b1ba6c4381cdb70b400791e31d1856dc380d54b,
0x1ac736c4240016a08426092f92549f278923ea17c9b1b1506f170c631db46c42ba586b155b7a0435,
0x5280e05000091b70e021184be1d9e40a14b130486456a7af2c3a4c385db11bc2100021ae44808400,
0x4d430a8002549f27a1719063c8061199e47ac4c12208084000502187c9527a171bdb46d8fa0ce8e,
0xa2b90406b595de1304a646b50b027000612f8661d9e47ac4c1204764428b582e3ececa5a17a20c6,
0xc89134490593411000480a84cbe9e21242a001e47986c125da0a8000aa2020027120477e5fa3eec0,
0x2053f50d8705c110002a5a9eb77c261b04c3b1ba6e5da595e60e0fb0401c12dc25b0730454f06a96,
0xa45f9204140021a0502187c27194681902960a17044be1d9597904813028644373b291a49f930880,
0x12821000681901a13191780ec1ae16c58fb06800595e40406c0a1da430fb1267da580e3093f06800,
0x68001c85b0501a6c4246d06d7b6b90e0373ec210b0346454a5404c039655101004e960680063d96,
0x64c4b0d02f680290021988330c8026200fb07df76fb271b4270004811c1a86620201f93eeb96f86b,
0x248fa64cee0a913444cfba2489a66a2ed1b2ba6d0a800b76e1350d82ee479651b0a8000e0379f421,
0x7dc2a0002e0b0210ac0013327594100702952cc46344b63dfd49c2c0d0351fd4f6814404e942549e,
0x43d912054aa00ec7d4c40e1f4636b9237297c82d0002a17046a4c1f2042a0002b647270a88027c9c,
0x1b1091b41b5ed0a82d0ad9113327594100702952dc1538c431d8da504b24af980c290005c11a93,
0x76b16431bd594fb0401c85a7d510963b0863094fa5818a502ab85134490593429001194ad299a02a,
0x5081170467d9f86448d0b81e1a1856c50f3a86d529f27a0c41298d068000a468191eb77c6c13050,
0x308963b0865b29653c19a502ab85134490593419001910b81e6d868078000696a09c7216c29a4426,
0x401c065b16d86d3e82e0ddebc9d4e1d4187069431c1900068191eb1b5dac590c6f4fb9f5448584b,
0x7e4840980088296308260013f5100e078000b83764428130105941c0016a09c7216c1e1305059414,
0x1d46416e1c65aca204f4271f55296e23507b72df47c27000147e61887480050000a038078263ee91,
0x4460188bf0681912047071b6098105944c644143b0278821619011000fb2ac8a6f9ccae61e1a82c,
0x1272964ebe0c41400001008030100501807020090280b0301b100410e9940802208d8c0f40d03c1d,
0x124b063c6b3d9b50680081ca082055659933c819001b61821a85db887c6e1bcab24af927a0a80608,
0x5041705400122b90a06b090122c049a4e092a8120021d858a41c20a0686f091b47b42b0680079419,
0x18310050006442e3b014068fb04817868606c5b41b46b0aded048002001f05c000a2c00542c4fd43,
0x521f1806d6c41400327791e3795851d42b539c10606fa55b112cc363c5b3d818000701b1ba6c4ec,
0x52c480396a060180006f1b9e5068006c5b60dcfa52e1f0586d06018000fb2ac2852c480396a05818,
0x121316504014874a425e16069b43d98f06070c9de36584b0dc1ca4d4b120165a812001b60dc1c,
0x1b7163ee1d858970700085c97268ec8761f3ec6c6e81c001e47946806000a44a42aa18875f820014,
0x1a45587c5b870282fca427010604100021d858a482a87064c01253f50d8f0382c4bc260006307060,
0x7018131910b8ec098ab3ec101821a85d1405c80190487d4152a8a661010001be7302b0b1ed6586b,
0x1c080240a02c0c06c401043a65020088236303d0340f074110501017046644ec82a092a81000012,
0x6303d0340f07411040621861a1704611ed76456a2aa093b0e93b68e03949048000040200c0401406,
0x40be04a91290aaa3a130394a52cfe0dc2105000004030100501807020090301b100410e99408022,
0x820c02a8a62813f07984058150000101005018070240a02c0c06c401043a65020088236303d03411,
0xa9d4382013298a058418b88c54890695c1300113444cf416459b91e06000198677ac480a0383ee88,
0x2e23152b41a58060000e0fb095b76cc761ac240bde404caa820481559304c0082a870644931848,
0x659664ca42a88b0b031626098957c5c9b26e0241ac1844d110c0cf99ae524a4535d2b99e6c2dc18,
0x741104062184be86812051910b8ec85c1504c2852c480396a05c1f0587f061e4068766d80200055,
0x87c9a3ea176d81a004000040200c040140601c080240a02c0c06c401043a65020088236303d0340f,
0x40301005018070201b100410e994080236303d03c1d040621841205002131e41d867
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1269 66 0x8004829001c24520014500ffffe72109fd80000ffef4f59f5f00005ec010000000000fff1041c2080000fff300002180000000000200000008000040000000404076152edf08792f1aab7000b7ffff95bfd000ffffbefdff2fff000ffffffff000000f7ffffff000000fbe7cff3fff00000000002000000ffeffffa0000007daef0d2000000fb6ffffb0000000812010004086001700100100048a0e848eacd60401fe000000000000000d000c2c8600006cbf8cfaddf1e606e2020600861041b700e0030708a780000000000001000009f43c2060100fffffffffffffb390c1c39bfe000e4ff7bc70e95ffe4fa5ac70e00ac200533830e9434fff
      ((Nat.shiftLeft 1 32, 0) :: F_all) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0xc09c03a0e70f8c00ab1431fc53ec09c03a0e70f88004522471f2fb2888d4e27a6c1ca9e2,
0xf1a93cac2672647be48e794000e07859cb720c9019fe50014691d5453099dd6ebf90013e,
0x5231f8de53e5629452f28008a449e79c00673f26ae7e2870984fc763f1bca45223efcc00,
0x74ed9c3df28021dc7127198c180cdfdb24006bd948e53e5629452f4002e6ab870984fc7,
0xa854000fdba88c1cc4670647abf8e090a307a7953cc00f3600f28040f9fcbe855bf6eaa7,
0x81358040d421824f3318317f203d84ca48952ca3e6000b3cc285244a9651f3000a461,
0x9f36001c7137198ed89f604f60e0eb09c2996c00102a4a852db05106852249bac394f6d8,
0x6c00300813af9fcc00838984efb838021d071408df3070079ae6d8870b61852a852cee7a,
0xf2e48bd9f238edf2ee10fa4004524cb7ca00319a139e56c114891c28d2e9e54f326ae707,
0xe38938ce572803006e55a03d1e8001f550a36339432e50050a8c61862914780a1002e391,
0x2e50547e672803d220a13948a44cf4b238613cc3229805197282e5003f07ece07fa1510e,
0x9511ce31ca0971f800229133d1c30c2e285ca0a8fcd4200395fb7322910419e8e1861914,
0x6c674f47bea74fa5d072879f973554bc8f1c7c9444d002380041427ee49f8ee550db012f,
0xf2a85da1c01fa5ed81b901ded8004625471a05054c5a27c09b000190cc6b196af2023cf,
0x7e003439d3d1efa9e5e9f4ba191c917b3f411dbb842c772e03c6767700148ab87394009c,
0x38bf0f73e229120fd700144a5128609bd2000705b02452234e39074550800c24cb85ba19,
0xcbf8bd400229123907289529f4d72f88e10ef20998fe40060284ce6175c3e99eb757d348,
0x8ff88e0408765e911813150b311f1002b5eaf58b45112f50021d971317a23eb00144b94b,
0x3df93c4d800528a5e9ac26fd600523961d5016c33d400f17a9009ba5fa7c40029186a14a,
0x55e03ae0008fa134a8a0c3b2f7648f1c1cdfe33b801736c5c462d5e7bb8c668eba07d5eb,
0x54788014aa018fae00eb98cdda1a0600e07a543bb32d518bb8014aa59e8e0ee6a8c732a8,
0xeb9e8f6ee229123e618609a25e2a59c290548a29f33e54d602787977000c66ed0f970199,
0x2047efe90f1003d2eea4684c69ac0207d4ee0039700a35443a900022f9a3ea330c322400,
0x1c4b7c8008c3d8490c29184b34ef3000811fbfcc0c2901b6abc800d0d40d09a866b048f6,
0xe7f940112baf9b009a51e861ca889000dc813af8901e451aa21de60079881e49e4c0d07f,
0x1247063981b462de8d77002ebe23ca03c9e20026b4340541f8f5d4ccf4c63e5e9355fbd0,
0x969fcfe003da99fa3e984b6783889001dd12f2e00dc81f111489e78fdfe607930d2e1851,
0x85a9bc400978dded2a50c4801803720554794079eea0e6744b3a3e8fdfe613c30a407162,
0x8a170bd26f10010279964480175cbbc01d123cf8b8ea3e3502827048b7dbe0080944a55d,
0x3f789e0df554bc6f2a7ba848e00229123e61894bc93e2519c6032a2890a39e20050282a6,
0x38ca4fe002e17b39441c15a5b241f1fc004d262148f1b178c390d8103b9381ed09fcfaa8,
0x1c4a5b000d0c6cf27e179fde0a8b9e50245ecf90a30f66876bb7ddee1fc007fcfd047037,
0xe129b87157b37c8be400104852df1000fc74974ac82ee0046a5a5d300fa89232b37c0042,
0xf2a19a1c2e1bd88a46cdca4e3e50046c8b963ff94012dcff923645cb1ffc80043175a143,
0x5379000eef145f8bc43ff988b9b3af93ca7f004ba5b122379801967b1ff8686e1340fe00,
0x9744bcc7923110f7208dd0cbbe4001048b178de6c9686e5b41a3cae305f93c76ca1e9900,
0x25a1bca7b531c3c513a4c5dec20128909e5b86fa00143a617240428bb411a876cf9401e4,
0xeeb410c128ddd45e0e669fc019e97448ac79f446c5f7f98240717596c80247b2f797ca00,
0x4451db26e6f8028b43373669888f2003411e372055431191ffc996f29047d177b76bb7dc,
0x6805e47e5551d5bedf00514f6a6a3c00a7e500496465891801cfe43da9a2b006f91b385c,
0x16f9800df9779a8a7b5378a8f2d8013cba468b37c0075f3448f646a1c68bbe600128823e,
0xba2984113f48028be53da9bc5478013cbb161cbb7cc4a1f48fd000cf4b8e1532b15e2b14,
0x56ec764825a5b10400d7ad12f69b6d910884002bd2a93b224c004a20b402ed97383437e4,
0xf4e7a5d12400e71282a197634426805dcfe435800f6a63878a5b1589b40ac176cb9d1084,
0x3aca472ed75aa04713358033d2d2da08703a89497ca8200625988741001bfe8359b95475,
0x8cc6f364b4372da3cae37278e93359dcf54535800d6ee38f8b352b6805d044a1f48fcaaa,
0xc7980a6829729e0115f3085510f10800943e7c3cc3e8200204f5453f801381e3f8d46034,
0xe3e3cbf15538ac47432a976148400517407b180d28f198de6cba4b4372da379e571b93c7,
0x225c52b79436672e5f4200156a8cb4c0712d901ecb9434a802379b4372da379e571957c9,
0xbcb4385c37b3c957d6d0f5497244a8010c12d0dd59eabe13df86950067a5d123ca105e30,
0x8b87c4622ed42fb6582d939eb4490974711a420005e30201163d171f7159bc407767b095,
0x8f1b908324e00068318f0d000844ac66379b208f90dcb3ade5a0d1e57778dc9ee71d04f3,
0xbb8b43e204dbca270961f6fa0550776b9ee9c1458f646c21b8007f4e0d4426e4208401a0,
0x3ca01567f4244c462b53c28aa58aea700020545ddb20d42000c0538ad354e7f0036c1a13,
0x54532b85d8d109a01773b6510ad0044e122355000aa58aea98004a208fa46d0ee85fb86e,
0xc7d2448db6d800361c73b7c0017425fdb24343e35b6002ec6884d00bb9db288578014caa,
0x55ab54e708ac4d50df4205da0c521092358f302100084bf8e886d06de8abeaf42000be56,
0xe341c4da06b6eee4357dc53484000b43e204db1587130b281d2db000e8873057800f280,
0xee1b800d02110e345d4e74047cf61039d47b53ce9c4716f802270f1427000814e2130e17,
0x2eb1ea8704cd8d85080797eee3a25333448875803a02353f3d84ea0739c0187251047c6e,
0x89a70505d63c683648c144800a738272a655848013467b8b7fba17371f9cf134e0b45055,
0x681070eaf0e5ddb40d37002e3098908d840e079b9a0e22090f0f776dcac01dd0b9b8dc00,
0x443fd5eb6da6c15cae006ded8b857801d76195880dca73854caa588a440aca5af9b8006e,
0x33dc5be175744ba023e7b09d40e37000fce789a705a282a9758f1aaa265840fbb8e894cc,
0xed76d0800751ef10130a3898ea014314f6001a8c2331be892d0d79688412684371eac29a,
0x6884225d011f3d840e07b6b04483da0508d0711048787bbb6cf600ee85f0e411f7722ef2,
0x72e00084d445d1ab6003408387425dc1a0f6d35c3899602fc48af000d8873042002e22f,
0x57f7571876c9047ddc8bf690fdba73c8b6234cc5292565c0002e1a68ddc5eb61f1159d82,
0xbbabc00863d88134c057ae020d117b170e1a5b5dcf6001f1159b820731400813d5858000,
0x86c309e60a7afc01770683d24d7cc264bebfa7890a70d5c00034b6bbad800c557e1c34b6,
0x1ee362fb8880589a602bc24bf1f1159a0e07856eac9141ec01a8bfad97084b7c5c485b,
0xbf86970848bdbcb4591243570004686a2f771b06800411f1158b1766cc4b4159034870af,
0x4d2be3eb8409eb016309178ad20213422fdded773b6227a91871313d8005022850880130,
0x409eb016309178ad201110a2fdced237b6f5230e26ecc3921fae22001ec971b17dc4402c,
0x62b140117b7968b22486b2400421b482ee5e0683d25956bf9cdec5007744530bf8684400,
0x901fcf4848bdbcb624860880177cc248f40025c6e3e226490a405e62a04f56311002617f,
0x4ccd04400606a64879eaf59e424e1bcf85e76833c247a0008981a9d44c2fe795586a7838,
0x539c0b714a4958f400b8880589a111047d1766f141dd9e2760f44b64c6f8445e1bd9e4ab,
0x4db0e260e07f414fcf749fc007a2110e41772e8341ed7381beb87a0045da0176ca1e994e,
0x56b9d08811100139132eaac511a639203781568014ee73caad5a8400300f47a000b43e20,
0x691e8017f5fad84b6f3d803cf972fc7ebe3e2a490f4003d8885f1b25a19a2103f9e93467,
0x8686800afbfc7e60b80d17c4b4fb794c85200d000f4753cd2ca720211ec7c4566cc42a38,
0x3118cd06e8f0cba222bca18251bcc8bee2204d601027a0d1e7cf973048085177b9644825,
0xdceeb77bcde8877cac10802d0b258d9c4200008080604028180e0804828160c239ac6821,
0x4a9a8f280541fa3f79cc97f2e44becb27a153bb368141399c0a7296e37a0a364985d97b8,
0x94b608cf023800ef40a09ccb45e9fc14a025005c4429a108006a308d888011ed00ca37a1,
0x8a98c01a0d0bb8f3e28b96b3f4138ca5b04678188009ad0684f2a83f097c5172d67e8271,
0x37d54e359a895cae009010a2fc52cf12b471be70b86f7221166d1f3a9bd1b54b91585c29,
0x2beb8c7202145e7259389d2b46200178a70531800fc632d17a2f978290488532847f4c79,
0x55cd9ec46358026e4422cda3e6f52d51f656170a62a6b006867267389d2b46800188cc67,
0x143ece8003caaf2d15220a67aef1b1b801202145f8a59e21a0fa7ead1c4ed7ce170cd679,
0x3a000c46b2d17a2e413a6870a66096b2e644170a1f662001f4fde2331bb57632229e2a2e,
0x2b99b40253c894006b2d17a2e413a1f4dda033556c6733580343853304b5973220b850fb,
0x8292c005b274188e002588a3c328d8befc210f11cc46b12eb8c7202145cd05912800fa7e,
0x15c6a22c2a18ae008f0cb0a86d0eba362fbf085341eca0b897202145cd0472b800c053,
0xee188c638233c0c4006945836bd06a23078a1d18c01daedbdc8cd20daf41a87c1e287462,
0x6960c360d5e9ac00d00b98c9f8a810e853835f034c600318e71453d2694e26300109a1dd,
0xeb468c053818aaf0f44df1f97c9e518c017e3e9acc4f18d104c662000b8531337000723a,
0xa584f87070d4d16620005ef4be1f1281a1391e0d007db09f0e0e199d4c1dd9eaddbb048,
0x92980a70314de9e28b1cc74a60037188c6d020908877a78c6838392eaf63a0dc1b51007d,
0x8013cf400401f6c2707054c1c552c5d8911a29b40c62e14c56171030696bca2298008243,
0x783dc723a1263a7a583c9e0df5431800ba60d29eabc7937d4cb10b88288f4004d1c5479a,
0x20908871ac18341ebdb70703639bd5f45c293c9e0df1570a4472006818c5c298a9ea3448,
0x6c4825a5d1f50e6470298006a30bcc65a21e08718c4201cdf9347dcd9ad46ed1c800a663,
0xbb0d81d836e232b3953014c00d08bf77b5dcedbdc899c94974e341310033671519dddbe2,
0x7a497aba0e2403ebbca89889900f800409ad01e4a6622178a40772ed033870399127ef0,
0x3818c0133ac1c0c4000fb422fdded773b6f722dcb268d0f8008242b93c727201b177060d,
0x299bb281f6898c8372788706cbdc18343e006845c2f7a5f0f90f2482160ac62389da6562,
0x703eecbd1e051a814001baf41c5e83706803ee82c2653e382a78845a260863005f8fa7e,
0x29800824221c80c614c18341ebd0d9acfc530a001c0e6379ac00803ee82c2653e3826b88,
0xea9ad2c62b4a0cc400b56c96e6b0025d2d6631000fd88299e4dd04bd16c7c62ae9c4e132,
0xae06cc0705ec0dc00d148abb383bd5ec7d33ec188a6003e1e2b87800620f26c52399e9d6,
0xf8bda21049851a117ee85fb5dcedbdc91202ea389e53401f710780a000a678c41e5cd5e,
0x480964f9345c8841cbbc2ed1f489586c1cc418f0c9a3bd02a2700f8010c398f0caf21e,
0xeef6bb9db7b9108b268e97d1b7a170a62a39000438dc78087c84d08ba1d7b6e0d8e1a41f,
0xb90e4001f1c904851f9012e4c44cbbc2ec3607243077a069b9769a51d01bc700f801a117,
0xce17c89973100082428fc8097262265de0561b60f5a921ca6b412d3c9de87513814c006e,
0x8bf1788638f988b68dbe1c6b5592587c003e22b35ee0ee1b3f84630047c725b4d680f360,
0x2e1420a500045f8a5be212ce37ce123786397ba6889a09b1e47200ad564964b0007c2453,
0x7207c00570a08a3c328d8bf917e109f4fc1e0f94240421c8f88b24cb95028008f8e47200,
0xd094c001f1ce1673a109054e29a67dd5c86e1405d9015002a157941c80340669be04e210,
0xf88acd0703c2a15006875c9a331b8ae5f3047e08418b9a09c4e006b0e8452b800fa67,
0xca6805066091063f727dbbc8836d5e0cbe92d684801170ac7ee4fb46911a1ab092430212,
0xc9dc91a210010727727dbbc8836d5e0cbe92d685400228f0ca362fbf0843c53272a0726e,
0x6683c2600208f9a0cd9205c1c555e60720132362026000ac5da0211f1159a0e0787c2a00,
0x2e8341e9c11ae9841e0a8007371ca6803c6e141982ad10804ee4fb7785c38d0c08d87983,
0xe105f89c30f921ec2855e80cd810db1d906e09802405d47273102b55dec3e002110e4183,
0x73d14cc1f002722702168a04ec77c22074cc0a8023c32c2aa0fa7e098bda2100ac5da1c5,
0x63998e09fb1aba105f4c41178880f800dc1f4e44caa5d13d1ea882331c02aae4c05400a7,
0xa80190e85290c001b1ca73a0a7e7ba478002a97511547fa7c72000fa7226552e8a28f54,
0x21468ba9ce829f9f457519826003caad55135329c3e000a87c3cbc0690c723c4e1994f45,
0x8eda5681c00055001f0a802c3090a80026351861632d1541a8fa7ee8841261f0a85c38d0,
0x4405c007c3829dc11507eff06ca250e82ccc0e154ba888548781c10e002bc6b3017d2d1a,
0xbdd491202ed7ab86053c542e000e5714c5d854693e42703401fbf0be0f804a1d7059921,
0x100b02f613829ea6552c452205652d7dcd5e39f30c1cd8d7388536080010079559b1cc1b,
0x17c6c2400008080604028180e0804828160c0d0d04a1409218277e198bf0b19688412615,
0xb11d82a00c8c08621eb8850017ec00c4f3a773578e0e0a92282600008080807040409a33,
0xd6c6c8937208d9de14004667c440b800a21411a9c2ac76142114140007853047f958c358,
0xaaf10e15000c465ae0b80026a83edcc50ab0a6421f1111a9c3c290a94ab0713b05c6232,
0x4648a8c77950dc6d780e0034f9d38a68cf5771dcf22181408c2ac788b0a108a0a8003c29,
0x3095ac1aa450fd9c250007c5221201166e1f0030a841f00080589a51f53a7d2e842ca461,
0xc072e7911408fa1d2e9f50ce1f3a89622c263c21141c0007852bc10b210e4022c11ff38,
0x1688fa1d2e9f503e1e14c11fe612b22b2ae0671907fac1280185084507c00713b55dc619,
0x320c305751f8f549749e3f88054678be508c19800361dbdb0548300068f18a017802e791,
0x4efa866001808e00fd520c00034185d54900e80cfa5d4e98c0000e455d5fca41a001c0ce,
0xa800295b0bc65aa11e7854397ec01d4ef5e7379ca3221d894402c180786775bd8742800,
0xe80a81c1de9313a61c4d7533a1c0069dc09e0e0021c2451df863196af9c22f663100317f,
0x1209400753b8543c1c188cafc5351c04a252b007001196af3c3845f3911352c0e001fb75,
0x30f53a6256ac8ba5cfe83f48a44cf477c073ef77e52fa1b0700031196663e1e2091602f6,
0x6934e38490c144601e284073ea33e56c660087318483000784395b099f4f29aacd033652,
0x1c33b3e3e2847ec0610e00232d508f3c66330004dcd5b3a8d4009acef53a7d2e83f48a44,
0x3f07a5e42951c543417b14089261a80038354d0cc62320be65a4538d9f8f21e223a1e00f,
0xe7f53c3d3e9741fa4522473c1de28f7e44fa1b4a8e273ade78fa61ac87000311905f331b,
0x830e000a3a442c3c52808dc015b38a8eaf0e858785c471a802e6200e60134358cb573a33,
0x7b78e099ce87c00204d677a9d3e97406a7d380deb252308e21dc7e3379c80f1a8003c2e,
0x82c0548261cf8f02c8480e80045223ec7200cef506e00ac948c2388771c4dc663c45c81f,
0x20084007e0f9c474e5a13f03e000f0b87451295823875379126f812003ae4dc0c0e80038,
0xe40479e35c8f43a5d31b99ccc1fad9c5c7570c0861c1e172fa02870f8014826138e44337,
0x1c0ec00713b0871638809854826d68e46d371d000a252b049b5a75224dde0361080232d5,
0xad9d5495e871443d01098003e311905ca71bcc9f83c2e1d92ce2761d08547010f800a461,
0x1ccdf0240485c82800008080604028180e0804828160c0d0409a4c4288824140e07f0013,
0x7db387b978f85042001c41602a413600e2760a07c00010100c0807040409b198d8c83800,
0xe08a44b93be3831938db497c468e00137c0902e4ef480db2f28190e000399be04800e,
0xe0eaa4b020153578593c550d1c00300761c0ea6f812003a3f1d670f47000229123a3a,
0xe917ba7971b8f4cace070597b7f1e2c36bb35a87c003cb5ecd723c002cd2cb5b2da1283c,
0x3b0843e000f0b8761f288e0e272bf600627534a91ab1cb039bce11e7a00daa9858aba10d,
0x2d55c4200c01d9469a874a8770b15434b45eab1fa5e426a8d79e210007e1ca41309f0071,
0x3697ba7971b8f4cace070597b7f1e2c36bb35a87c00213aa921c1e1dc061651155821a80,
0x6b034001f10084e272bf600627534a91aae6f3c3823cf0f0ee030b288aba1608e437a480,
0x308ee1c27e3c1b8ce407b78e140a52601a0040564a4611dc384fc7837193ae4a50341e70,
0xea5668351e9948c25e12c15aa33e907823cfe80c324191d385141f0007eb60dc01f6b252,
0x38a8ced2a8707a0252858aa1a5a2f55cfa7eb14bfa842e9b57a5cfe807c015ba01f4fc70,
0xa80203051228efde718bf6eaf6149020d7f48098005180c1546e6f3a3eea2100601341f,
0x1ebda3e4007800ea770a87842262958100176ac739e447edd7a00ee933ba63d1b94ccae0,
0xe7201b731007c2b5b3ca02b252308941f0e808781a00e38938ce407b39bc70a026a7644,
0x4503c00fdba88c1c1d0db042a00008080604028180e0804828160c0d0409a4c428882413,
0x22910723a7cdc05c2383b091415005cd502cbf60062794039ab26107854883a9d9c1c151,
0xe3e067dc6071c1bc0f0047e3040108002a1b3378e7cc75387a001f0067682a72f6483600,
0x502c181a08134988511048261ce4036b60f142af007d3f2a2b2523096442320a86c3e66,
0x2cdc84e2e8606000abc01f8e2769bf8f0240b803a3e3d6706c00010100c08050301c1009,
0xdaecd6a2500588da65a794478b0daecd6a2400168b30d858ac3e00c01c4ed3771d5c8018,
0x12802190b0f0b854238697a503f673b02c36bfaf318a09d890c825288d04800b01b478b0,
0x11bf84cce703087a64173ee393b201505e1b00058697f8e09560b9db5ad6a26006d766b5,
0xe95f9cc5ee9ca06e248c1006cef0c00036183a9dcd2a4a307eae2138df9cc24295413100,
0xd98430abc01c4ec7ec0cf81c706eb84321800060ea7734a903f0c85d5c3c2e15740e30d,
0x129b4cab06c8f03600288d0360038a8eae1f0c80156a8c006000181c8544e2e30c302a00,
0x436190b2f07ba0239474ba6370deb23064203830e160b0007ece0b5fc818c504ec3760,
0xbf600ea7734a91cde70fd5c2c5230d428c214c40046fe13339c03d32472773c2a1005e11,
0x168a022311905efcab0c1c4ed710f0b873372047dde610a0db2a110035423cf0a8b03019,
0xf3bf6ea23070758805000040403020140c0704024140b06068204d262144412098701a0f,
0x54064020000808080503820120a05830341026a1444120e0341e11b98b2fd80189d4eee6,
0x40403020180e080502c3410269310a220904c1a0f08dcc4005
]

private def chunks_1 : List Nat := List.flatten [ch_1_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 3 9 511 31 418 54 0x189000000000000001890000006a400000000000000000000000000000032a4000000290000032a4000001890000000a400006c89000000000000000000000001a010a00040800082fc2821804001fe2fc623180940000000000000000001fee080100000001bfe020100800000000000000000000000000000000000000001b2200000000042000051fffdd3fe001bf3329f9580001d0ea8409022001bffefe1d3fe000001964e37d600000000000000000001b8d97f960000007914c280000000b815f7940000000000000000000000000000000000000a0494100600a0000000000000000000000000008001522113131a2800dc00000010010010601c0020e114f0000000000000000000000004080041adf5938aa1cbf4721838737fc000621a4f477ffc0189e4908a100150000a67060d2869fbf
      ((Nat.shiftLeft 1 33, 0) :: (0, Nat.shiftLeft 1 32) :: F_all) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x95c4769c6db9d8fba03a5d657001425c6572e4378b99e0ea57001e4190b4589650662e0e83667aed,
0x85a172a4a90028aa2d10a28005dd7437ae89a2e7bc0009b6462d2ef001a7b9ee85d57e0daee00064,
0x962dbba57bb44778483509711cc1005c37911622ea2e0e8e6681bf1dc8825959a28ef3c0c130a10,
0x371e065473a280026c9f6fde27989995c00090255b57911e160023e53493280a2baae9bbc62bc024,
0x5e16f5d427bbc00bb499a29e6386ed001e259491234e1aeabb6546f1cdf3780773a9a0bb40024099,
0x20ef400099385e6bcc008599e9b464bc800bc6ed2d1e42668a798e1bb400705bf189775d0debc400,
0x695aa14abc2a44395eefbb422090250e96dbcaf4789e4384e27059011c6d69ef2002f36fc88749c5,
0xbc374a62d03c1010e6c29563044198bd2e37c175a2f6001c027ce2791c15c47511da7bd4009adac,
0x11ef6000e1295788b8e20e02f0dd734a43d03c1073563214197912e2d2f7002f5385785bd758b838,
0x1d1880ec385c4445ba62102f80009f389c15c445bdc0078a67bd8511496e9b1a9bddc027ce270571,
0xbdaf4bcc995e16f9b03710e2dbd0007026abe1bf25a6c798a9388435e2f4bd000bdde6259e51d468,
0x25afb796fd000681d186bf0002489f785df1d6fb001e678092be80024099782f9000671c985bd800,
0xbd2f6bf2fd78afe70091781df271e11919e664dfbd000be89227efb784646799937efe002f9702fa,
0xbfc85271c77366877c4419ef65b9830f42c5cf00001e42d165aeabb60d951ac707ceff0002209025,
0x7f59f1df03000642d0759a1df14467adf010f5b11cdfd67c77c0800ad973ad2b351d5a03f01002fc,
0x2d165aeabb654707cc6b1e1e8680d4c00002149c71dcd12b026af031cc6f77c681d1e8680d4c0800,
0x3517f0026c7805219c72c09a86c474bf043105a008d7f0a17f0007367c781b9f3c080029700c09e4,
0x66bb8fd951c073bf8e45dc4a189b75fc00234915ff0027de4bfcb4596baaed951c1f31ac787a1a0,
0xbfc00264969a9c1bedbf1c8731604567db71bafe00267af17f7026a2489f791c1190b41d562596ba,
0x5d02737afc9a0a9000b41d562c01a82a68a10eef2a400160406c68a2e9788ba340e700001c1bc458,
0x9ca9002fe105b1bbe8ac00005dd7409efc60e6836afe0009227efe9b1e019c72bfca99b46216177,
0xa8c3d301555d93006044045432a4005fca9702f9264671ca6cc0058100526c5a6a28731d5785bd9a,
0x556a5a8ea45fc002a5e279899258849a9bf794681d2fc6819f08cdd35073715eda944025ea468a3f,
0x11c445cdb20f57f0017f999e128b00714d434d925e02e5fc00a943da9177a8cd3557000008723dc5,
0xad775e1710b847111736c83dbf400beafd258841d4681d2fb9a6c9b22c75fd880e02b5dd785c42e,
0xc15c534d780a97111c4498f06002a5a92a3c10d37b55525f05001775e03d0a82e5c1731130400038,
0xc1c007017f6fe57bc4969b3060017f19f06bdce20a9785fc009a5e6b2496212c8796c71d474bf588,
0x234380bc37c1c58100526c5a62d12f8d0babcc00bbd7510c4109e3e8b63236c0e04184568b407124,
0xaacc2aac0093e50476500011744a9b87cf7a6c0040d0441a0f41800c1af924099bcc671ca6c79978,
0x4ee341e00ea8c4598964a91c735011a988550ea8aaa5045d1287cad3deaba6e9a4290930e0ca6c00,
0x77d9127089595e8044191bd3b8d1060381411688941433b4c345d1287cad3de9a2b4001ccbb2e9fd,
0xbc37389730f56f09cad1a0671ad912b4002b5e4215c7115b26ac781b9f32b400190b41d5b14be9b,
0x5c2af046ad50eac3dc003842abd4ed000521466c6a5762b5c0bdce20a9782b4003848d244a55e038,
0x490a9001cd215e42d162594194900e05245448001043d9b1a9689bc19c9c225e46f9e82d047ac165,
0xbd0a9bcde299cad3b578bbd750e02f0dce209dc0234913dd122966c10e3e8c8a1038107915a2d01c,
0x999bcadeb6ad2b35680f040ad5d85d6fb01270129b1361042ebbcf70002209431bd9780bcad002f2,
0xc055a2701757cf70009f249e4998b4add62adab3ad117000f77009f249be9985d2b5763dc0023491,
0x89df001bec0485111c745c0078a6714c4b5cd179adc03dc8d2445299a6cadcadad976ad05dacdbe,
0x1604069abd2d11713ddf111c76b48321470ac15c58aaf042ac2ed4aab6ba5b6bb08a5b45c005b976,
0x94d863706e9aa500002734e1f9b4589b099211c5940001d47066a1f001c02648d246f99b2b719c52,
0x5dc519429b002fabec96a68001c867940409b09925a6a1cd9f96c741e0dd8099e39250001ad9416f,
0xa697f08824096f6be0e23857845c00940e25fd783857f0029b6f84b13d765dc44942500005d11576,
0x9400038b065e0e19400008824096f6608e25e1713866a705bf1b847268887bda71d57f0011727c92,
0x381014d5a5717d070db48a8a002fe17441bbe8a6a1ab1d68a0009f24a9a1c8675fe50bf85d13dbe,
0xbbd7561c380dc431046e4a5880407553e68b02c6b06c5b0d170028a38578bbd750dc43104278c976,
0x3001811530510113500008824bf2f89400045e507009923491be66c1c867a282209025bd98238578,
0x258847026a795bf1d4681d250c1afc6819f08cd4374737b5c5282a510167a91a22f6a312f0055da6,
0x3526b6b1a56a853af04b1497395d17088315b9785d443364de760a900176bb441bbd170011779899,
0x290681d1ed2a4002749e7011700099259bf3dc009adac6949e149e279899259bf350002a4f7afebe,
0xe80bc386599419ded1d1e5674da7980067d951d1e5668da350002a4d445de2798992588b701e5,
0xa8365c59611c33705a62889b149e559e352f65000117228a49a6c9352c8b1de6c11c520c845a5e6,
0x5e28a00269352c9b22c79402f0e037661941c867a28747959d36a500018834f05715ec20e8a00178,
0x26a1e5e69409f24aff7847219e8a67d951d19ab04da0cac08095f36cbb6163509de6002f73882a,
0xe4e49015c1744b03c10af5365801b52abaaed8366023940001d2fc7bcd3a6800808e46658509e50,
0xaa8002749f235fb9b47219c586f650388e15e29b002505e1773705d0f5956c47994000a6a5037999,
0x1c9ec664e4bb4001d2fc7b4d3aac00b22c75a56b2880f9b5e11145819d4450cbf175efbf57734d88,
0x1e6264902629b9a6c9aa8d41a8796ac586f6ed5dc5d0f6406c4a21c9e179800aade526c88379e1,
0x37a6d784903666a644793a2893bcf084a98426aa00289a2d0aa24005e1710e8444a96e03c408c29b,
0x7982209025a6eaa0bc380dce2661941c8676207466de5369e6002fcbdaaa27c92786aa002697949b,
0x1a8799a9a8262abaac000bc380dec866194b1c675a4a03916b03d290a97536827795881d2aa002c2,
0x8824096fcbd9e526cde9b5e15d68923c903643a3bd696452a060e83c23fa6212428aa4321e84800,
0xab5aeabeb05fc008489f248e29b5e11c8675fefe17462900a03929abd99909e1200269b26aaaacd4,
0x1d047174627b5716f640228d528a50784722280027c929b5e11c8675fd7717462129bd50d710f6ac,
0xb248ab202ab1d715a44728a6d2280022822092fc5c66811c9b9b48a001773506a1e66a6a1ab24098,
0x2889b5a5e5264f71a4511497312e3f35197c10336ca302f97f000220969b35000798f7849785fe69,
0x3718379800144526b824351ae0019767c2d370335ce3012cbe8be3f36dae0002eb202ab1d7111e6d,
0x36de600269b257f6b8f77997765cdc0cdbf26e6dbc45d8be4036d7f000220917111e6d26de56fc69,
0x10c8371551001ae3dde608824094315c44769c6960cdc6fcda5c97e12dae0017765c5d188338be40,
0x27c92b2e6d785ae0b8360a8e15c68a6fc4712888b2977b20250eac74a80f0412d544ba14e2f8b63f,
0x12a8c00f6b800388380de6966129b240fb22c75fcf73745114a305fc005a56b2817f001785fecc,
0x26979a1e12e4028a129b447798005cdbd3661e00093281d99084b03e2584800258dd795831a5e6,
0x3a5d4de0ca6860c69a2800144526b9e62789f9b4458489639cdd811831a6500021e8484b90212,
0x22172564f2a2d1042a148290340c00304c33c0c285e0d3c8f20004b14d73adab4aa8006f62f12e9a,
0x9e27c929b562786b3ade9a18aaa85a2e538430c6ea911ba8b63eba4e6b9c692e2ee20dbfba183,
0x22e538f260c699a09b9b462859ba10cf2000dc6fe3f26c8820e6da25c55646210dba8b4b83c8f2,
0xbc49b40c00088240957f940f7a292a4d4100481840e694422f3c8f20004b14d730c4d95d5bc37910,
0x9022f36e0d000330c9754400040d10372ef40c00655960dd7f0004310576bc053ba54dba910001bf,
0x3900012c5d879739b496210dd0bcd927ca2795c98c19f290bc59ca4000f740d108344b14e1e3dc00,
0x1e5513c97f3dc5114976290e487a400f4a020dc45b8d322800264dd8c22f03c39391438fc452fa63,
0x5fc6a1e5ab1897409c34610d3000dcbbd7510cda53668b02c4b06c32900014858698a00008a695aa,
0xe037661510006211dba5b44340c0060d840e0f7001a4698471896d8965610d4d6e0b81e5a83c800,
0x8504141aefa203a398c14a93530c188614e216c081ac11da5d85c006e843bbe233980e2de4585000,
0xb1688b02c3304c3b0618974851da0630c0034c22090253c8f71a0671aa6869e66786c6232c5b0d51,
0x398f24a80f5ad8330c6a30c00386695aec9b1ec85ac00bf2f660d359a1a7999e185018b188c4194e,
0x34c0034d7718841699ab14c795b99608cc3000a485d7830d77189ab1e5956583629000088240943a,
0x1d1882280030c220902534d78bbcf710c411a06a6e8d30003a3992a03c105816bbd9359981b13e45,
0x12c53999732b4c35d82d106ef29000afebe22a6b7009924098708a0290d3371785d4270d0da9a069,
0x9cd3001755d0ed189ab1e46e67cf2000c33b6fc6a0791b99f34c00bbd7510c410d23e448a130c00,
0x22800280a434c223997830ca4000ed39afc7f5a81e4e6000f234d785dced189ab1e46e67cd3000d3,
0x7343d8eda12e8a4000a9198652cc8a78a677911727c8523a6b701c77cc91291c2295cd7f44a1e5ab,
0x30c001c867984f7440a900066194b38bc3a4403b5e2ef8b95166183344691a9a87f60425a4023c83,
0x5e2ef5d62e0d0a96883d7347a1ecc3210867fc6b1e18830c009028308476915936202f2dd2047c18,
0x30c34190b41d661980e61e9cd0f5a2bd8ad2e8374bca4002839f4df398000e831984721d99234c00,
0xba6e8b9e7d190721d9a264d880f4d91adca7e07b3c8001e893729c80f4ed000a46b0d35e2ef5d62e,
0x9025290f2198652ce2f0e9100ed785d5983dcde344691aa04290006b0d35e2ef5d434378ed8f6ea,
0x27089259eb5ac001a879621a81d11700175379dd29ca5265fd1a87962512000f75fc6a3c80034022,
0x1e17749c379ff674e83a00029ca57f5e1001175ac6919d93650760de7d668de70000620741da7d,
0x1a43d686292e912000f24422f33c2c0e640449c06a87985de13a1dd1a49c225eb3a0003709677617,
0x7f5fc279c0001dd270897add21a4670f5a1700006a87965d100b62f33e4085de17763f270897add2,
0x5e17744a171e5a86aefc1282a5c4e8001c0900cf8bc330f19685c00700842649672dc0001e170081,
0x33dc0001775d027940001a8796a07444a4085deb7a89f8780021099259cb85c00200a27bd12000e8,
0x7fdc0000e808ccd941c06a879659108bccf90217785d2776cf272ce7aecd3a00087996701109022f,
0x1e5a82f62c0d42845e88001965fc3c5e260001aa1e5c0900cf8bd105fd978780085de17f9ce2987b,
0x3a0001a8796a1aba2517bf02b0e1775c44aa2800336507adea12886239c7a24009024933e2f44260,
0xe0275ae88001ce77486225eba2000785ce1ec867fe1e00066194b33a21ea2217a29e17387b219ff,
0x30c2e3aa6164872a28008786b1e19fa20802047a819ce385785d43809d88a2000a20a57f0e15e175,
0x1ac78a25886182b0e1785c42e11dab1cc6f649814428b000cda25eb7a9ab2386f7a289001886182b,
0x62df33396b001a86aefc11c2b5c6ed001830ad815c46f11dabaac00a2a611da8a001103b184a6800,
0x6a1a27e06f0f5f3bbcce3a8d862e9a0007b219ffa2800294a77fe9aa28cf5ac395e2ab0b6ed1cc6f,
0xa20001c87662186aaeed0ac2e4406f62e8800217a228ba29ce294a7735ff2729aa256b5ac001a067,
0x1936802fa2c00a20f74428962076a0e6133e88000390e26168076a24005e288a0ccf98510612ab,
0xc22e300c31fd5c03c184d8c3000c3914ce2dd5c48c0f30c00240987e69a00289a2c76a0e6133e8b,
0x28b4415130c390d1748b03d88cb705a4930c00660d10f2ef0f4c32047a734c300240a0c131d993,
0x660c3002f11da83984cfbc800681920baf1001100f0356319133a7a7caae362ad73aac1e87b572f0,
0x81dce71c8dbd00004c114caf3000801ea077e5ce246f0002881ac6819da86886f30d78bc9100f2f0,
0x942f46883dbbef244028bd6408d8110393030c0033ef01d076976f5000721ce836a1ab2007a1d047,
0x1da6144260bd400902830447667ef464c2e0bd78bd0000e02b5e2f20d9104c127042f4000c308ccd,
0x5e1cb384c30016b30ef51ca83200811e8cf73a614419598078818e15e17509ca92a400bd0cfbc078,
0x98435345106616b0007219e83200811e8cf9851030c73a21a833474448c300195980788191238888,
0xf530038214ee88002f364cd108c3ca21785d46b1a0de365f8a2000200cf288937e8741e076975fb,
0x5dd7437a88002f1681925e02f6480030da25ae40a0ef404476a228bbc57830c00442880d5755d03c,
0x7483d5ac005e2ef5d4273dc3d3786b7768a295caa2c001d0781d9a89f46e270886ddff11ca77503d,
0xb9ee9ba1755d0ea6802e385727f03d1cdb1a2c00270887ae88001a25ae8864910a2cea774df22174,
0x3897830c002a4c385d6b1c867a22f49f68b1d0a9000811e8cf3b5cb986ef3aaf4001dd8f67d296ea,
0x7cc1133a3562c3030c005dd7437a8b000e65d5743a83d7496b000671cdec27892588ba8fca5c0ce1,
0x7207324601bd00030ccfbd261974df30c009f49c220c36896b64a611e06ea2c3d74a718d8a72dd65,
0x1b9e17a1ce1fc7b7f56b001105ace6689755c8730b995398002047a33dce73661974ea37eef0f5a2,
0x8fe34490a529c8d11c0e9155c7a03db62d45c2d7b5689000e10b9ce8fc7b2e9650441e4b6f500078,
0xc2b45e177acc3d589d2360c3000a71edcebd40019c739c5ec5ada0bd5785d68909c300dd2f2e8bb,
0x1cef698078818e15e22e0bc372e92f3980085cc3bd27d2708939a61a25a264ab51e06ebd5f53398b,
0x7e4781b9f23398e3443c7e17837af4001ce734e668af00f4781baef88c3cbcd8c9242a2dd83a2400,
0xa0c802047a33e61975100d428a24a224ef41cef639a6072c7837a065e09e0a9625c4ba11e4829000,
0xbd873335a8448752a40072c88a2d1213c5d2d0758f2486a0ba2a400290e86a5ac2a4642d0756a0c3,
0x3882860cc3000802047a33ca224ca95e2ef5d4ed378a90003a2a4741e1a8980732a40081ca938595,
0x1d5ab17577940f72a4001cd950b82a384e25c57711c4f5cd7214c3569af32d23b920ba398005e175,
0x1e0e83a0006618c190ce7da3c001866042a3a0001d4683dce60007219ca98149227cc30f03a399a8,
0x8f0d17e2023646464ef7000813b4ed0003c0ea5b5dd7494035399a81bce86323c338937ca890006b,
0xa2578bbd75378350a0e66a0ed30c6bbe06f8f2f734476808a9002609f8d0be00030cf78146430c00,
0x698b458a482eaf7001785d4de09ce630d926807238a00a24001e07680202278c3001102a5a212c4f,
0x2789fbe1a81d4746ada011ce20a971be000bdc781b9f63398c60423be000989a014ce20a8e15c447,
0xbe4001d0781d9a86786e0d82a63af800289be1a26484f1d0c3a2da8090311b98ba24001c86781492,
0x1c8e2816fa0008033ca224ef95e2ef5d4ed37af9002f864a626820714c2a278e2bdd716a0471d5a6,
0x741e076be1a830e050946e27a8b7d84f1fda25c873369fdbfc005e17537afa1d0c3bec00649a0,
0x3d77498248a4006a5ac2a6f9a26fb0b6ff64a62682fa1c8530a971814472489e27da6bdc756a0a9,
0x1cc5d6aef7002f76182209c269417213ef7000e20e1ec620cdbdc006199f08a89002352ee294b44f,
0xbec00be479a259f1a02469da15c44b11da6be8006a1abbf05d08a50be4001c867bde292b42e67d77,
0x81892bdc000d82e0e194c0000be9770a8255c5ae14da469847be80013c5d68eff001a76844712da6,
0xc0400bfda1bee8b12cd0090259f256638da0d999be800bdeffbeb00be479a259f1a0d09f89b269fa,
0xbe800bdc741d8c36a09b220791bafa19deb7b0ad0b8e28a6f700301378da8a5952b4ad0019966825,
0x7219efabe6f61e42233689941eb1d04f2b5c82b4000a82e4a9ae8a40f04053389a45aac9b1ec8,
0x652fa002fc30e7e67cd0bdc00bdc802047a33ca224cadbfdfb7e9ca344741da8b66efb090de5c4ad,
0x6b8ed3395d2b4000b82d0c595c14002b578bbd750d0de09ced45efa19d881d0c32b400bfef70dc2f,
0x1e573c16605e175340220ecde611981a4d181306000ad695aa12c531e5738c00fc1578bbd750c0de,
0x2b510c19170f03a662600d4795d1ab174a900178bbd750d0de09ced45d84be86745c00695aa12c53,
0x11dd733a5995910be8000bc38c01931e117000671cda86aef91d05d0e18808a502b4002a466194b3,
0x1959417467efc0d078bed9475cd11fe047f4dac1c004403a65706000ad45ef91e46f6a5a212da6,
0xbfd17be706c1cd008824096fc686fb9f84b76f08648b3926274d40f06d2d89c001d86e6665636b08,
0xc2400be706a24741e06ec0427bd8f733f072ce057d88d1fdce1ee047f4dac2000924bb2fd2dc1c00,
0x19f080dc380ab0a3dd884430989c0008a5009c4f5cb0a00074c1da76a0132cc6e4be59acc47aa9a6,
0x1cf05c1afa8a5a62cc5d67977097090002e0a971be9a469847c200012c535cefa002fac1627adc72,
0x1b8cf815f62347f7387b811fd36b0c000250e99ec2c0089f08be709bfd7708824bf171bee2700072,
0x21565c38001e06ebe18c33e057d88d1fdce1ee047f4dac3400c2d7713da219c73c1a89c059567878,
0x4953003cb93698f7d9671f8164e24e3f24a445135b22a002519391593800816072030f000e17387b,
0x8a41152e2a096f863d29c3cb93864873885c40005dc4f5c973c370f3870e7387a1ec85920ba0862a,
0xb8360aac8be971b1c47c41a213d770943abe192c30001cf104403a96c4f5c835bcd2f924bbc4000,
0x4bf1168b1013d100ea5b1bd8a3a311000732ecba92647bcce1372057f081c440062d921bb100030c,
0xd3128f1926786e0c1f6c40cec4c004403cc19831bc6b8f23c000811e9cdc48000b8360a838beb0a,
0x1d5a96a2c9c3311c2f1319c73c1a89c0595678781b8cf7d87f33b0d34703810da89c006884f94174,
0x924b78ac00680781d86e6782533c30815f61fcce23710738671cc7b60f03810dac300089c64198b4,
0x75c7f33a561b86f67c25c4520c34128ac00038b7917110012347c0fc340011efb2d2348ac1e04523,
0xc3074422b001a1beeff12dd71fcce76e7e369833c8b709520c3412c3000c311060c676884b13e2b,
0x2ed884bcb4c1c0004c114bcbb2ea344905d0394ac3000bf1a76a22b198652cc799270c19ef661983,
0x2d1513dc6bc54004bd32050194931400067c4f0c927072ed104bd842d30c001a862475c4c0092707,
0xdc2fbeb0cc5510c5d92c58746a2270006619594c5c0068b106484f338761bb127db16002f392714,
0xb86973e4fa93ca9002e2b8e97000ef3c2973bc0092a4f2c0b0002865d8d08ac0089d785d4270d22b,
0xb9834b962b176ff98eb7b66aab6ab3b6e3b51add2fadf8d1220480e4d51098183660d0b90d13bee0,
0x198651e7057028a785785d4de72dc0000a989da56a9ac12c53be866194b31e7055e2ef5d4300bc26,
0x365f829c7b72f0c001a8be475b8c0089d78c142e1cda8be475b88000c02f09af689c00695aa6b2fa,
0x5e2ef5d42f098de364edbf0c36186b7e0a71edcbc3000c14310b82db8c791bda213e50a2d77398e8,
0x5d4dec28ed0d3150dce2c599464c78c60001907580316002fc30d8664c6b192008089ec5400b8b0c,
0x5dc34c54811e9cac6c000d82ac64661d5a26a04fc41100ea5b9406f630e8c680045f08c64005e2ef,
0xd318000d00903a9f3101e71d001931e06e6528a9d8d11fdff7288cc70001906668b0b13e505d28b,
0x69a88176f7c20ad38a7c7a87c2b400b8c73c267cc2881bdef700318c6ae3c6da6bfc47c731d5d177,
0x198b41d5a81cef72489e27d6558819c270bc0b031fcad0002a388e15c64811f09001ea7f07cbdc00,
0xc24001e16b7f47c3b400c32fa693181c8672b578bbd75c283437b133b473bdce2bf28930cad000ad,
0x4403a0d65b5c84fc38002ecba91f0c001785d70a0d3131cced619880dcb44bcbb2ea478d0a51767c,
0xab136a0751d308c28386231300073bdce17387a2170c4940fc38b405deb59c89c4c00c392f0452d,
0xc4c00c1b09879fd190661fc81681f51bb13000651e1a0c240019ee2beb09c4ee31cceda24ed00036,
0xc49db1fcd0294a67555c11efb03c102d1364ba4806b180031ab8f131e46f6884f76c7c1fde87cc6b,
0xbe9a4c4d785d70a0d3180df176884fc49db1fca5299d55704703da62d1654ba480670a002fc6844f,
0xbfc22940a4001a76844b13f1276c7f340a5299d557047bec0f040b44da48063180002f0b978c4c00,
0x68976194d0a29cd3b400699db1147f754ad00099211ce2a400290a985dc02b6f53b70ac4f181d6fc,
0x12c4f0c9dbc487f341f698070c2800bd4a93b464199996899eb044f37ec0c496770000bfcad12c53,
0x30abfcad12c5368da25d845194b3341d7925cd1f87b909fd2fc6a61b0a0006419985665a26786b,
0x33b114892047c18c6000619851d9850004b14da368976114b3341d79247e76642358bf60e841ab18,
0x665a26783413c32c4b1a1fcd07da601c260001cdc447b48920c34183395cc6800bff186984575c7f,
0x4564b930b22c800190661c1a212c4fc49767d84433a56c28005e03009afc7030a6146bc6064198b4,
0x11051bf18575da61a87e1fcce7371147c7b4800f040129130d0d1991d99281c3c23930938112c114,
0x1db1fcd0755761111400260c14310b4b22a4ed19875689c013c305dcb20030abff125dd760c026,
0x334265e3050b47076c6b1e1e89c87e76c00631f3339db00312450515d8d0088250c5859871a0edc0,
0x615d3000cd09971115a30f5d37108674c00190662d1a27003d76c44145d53396d5c42676c005b823,
0x6ac45980001f87f339d3111710c0266156d1ac3d7f5a21a9d3001d35b83d68da2114655c5fd0c06a,
0x1946b1e309c61a2a24cd0983d7a1781bcea9cdd3001ff980a6980001ac7861b18001f37f68a1bdc7,
0x144132cd76700d0088250c47661592c683b76c00bd4a976dd32b4515d8d0089cdc628a74c0074e60,
0x7571e001fdc6ccec703d68da21146a5c5850c31d0016d5b844c700075df31146f6af1b003122b640,
0x1e46fa158c1e31f00318c783d68da2114b375e401fc7a33f1d739852746a7f31d0016ec7044144ce,
0xa1c0001dbc7423334265e3050b71f75c4568dab0f4791bdf2361ce7487a76c001f8ce5c445111ab,
0x6419875a0da233f120f59998428c716e3384475ddb001db190662d075a0da2700cf0f5999871e,
0x4780f06121c8400c75d733971c70300f585895a22cc6a927052de2e48018c80001144468d6e0f71d,
0x7c8d823dd22c800c8312900b3046831d98664a9a8ff2175c45112635d83bc80001f87f339f9c44d6,
0x6f1b99f74c0023c90749c0000b274dc076f2008823334265e177c142dc7dd7115a36ac3d1e46f,
0x902491e8cf23dce4a48d03c105a96006f20001d7115a36ac3d701d37c8651e7176299f0a47466b1f,
0x741e191c840067d9a1d3200031f1f87f33b202cda20f5c07e4741e07664594a0c3533d9ec7c00,
0x7e1ff222ce401e9ce235fc7a86ac88006883dc88781db21652830d4cf67b22002f081dd223722,
0x64c394a53303c104da45060bd0559155c65a6b1f002ffc7f2275c456add37a06b1a194629910a71f,
0x1a027647230023674aa3236a47aaa6a9f23001762b451c8800c7f125d9771105109dd7453211fcce,
0xbd4a93b722c8e601ac78c25eb64cec3b4001f8cec8c3d68d7011723003231e9ce7108d111ea5c46b,
0xc48adbe851900b3a0e851d8ad002601131d5d8d07347ba2b1b7f660001d771e8a98000088233371f,
0x64d9261a85a683bc44448fd770e6254801889400c7a601f87f33b1b734ada28ad0031d0f570c6c00,
0x2fd41c8800c352004b1f000340e599a140064d92618340e7116451f4803c0612298000900b3a0c76,
0xc9000980768148da17234840ec4645614140952e4d812980002ff2291f230012148c124840003c1e,
0x11571980b39272464d860e7111a91f4819f03c1b0ed2d480001d8bfa152103b11051854b82504936,
0x481d711444c75a66ad76c4afa3402409640614132cf11c37100ecad0007e1fccec731bc4a25be9a6,
0x451117690c2503d8547f114800075df6110705db0134025c2d8567b1a0d4ed000edbf3182b4a9,
0x444fe454ff894c63da933b90b41608400aa889192a800944b098000a8a943d62500108a7a9f2a8aa,
0x3b8c62c4fe944aa00294a590b3b8003ccf6a4cf53b8c63180092a4b3fcf8000f83ee213180008660,
0x235cd1ed205c6852c71f094aa5d8aa0000ec464561b242c400487236499f1c30a6d58a0cd242a8f8,
0x144a9450aa0031c2aaf52a6024509c145655d81134025c2e9b6171aa14aa001db816fa3b47e1fc8e,
0x1102775e1f647211f8ce62c6b3b8f1a368c42cc6003182a84f0f5dbc78a92a800c48aa090ce5d8ed,
0x8ccd318a93b44f0f4f333d99678282a8008da71a8ea7a92a63cc005d914144ed001db13f125d977,
0x2a4901d1990a19e2ce2f9244f2ee3b2c8002448d71c44725c40f4ad000b22b464198b41d5a22a822,
0xbe826c15783d400198b3926402ec4f175ab698731459f518bf318002007a33f1273af6334ad7a9ed,
0x7b8ff000c6a0c4f174f53e3206542809d9e0b173111d75c4ce3ec001cc707b9e9234f8001ab69873,
0x335ec414fb5d9771102775f20234737b8fb000a93fc733e1ee6adeb23445219c74140067c785ade1,
0x3e0ff2a8002c4c6a0c4f5cc4475d70338b1001765dc441468575c7f2c7244864903c11504b100022,
0x259eb7b0f8279fd7847f7bb022c4002a87219cb23eefcc618660d850942c2c6f52a602270897fdec,
0x3fc00258de9da1f3ec0013c3d74b1c5b89933844145cf318001f489808b200067bd986094c326c88,
0x34565045054b96203c1e24944491ea2dcfb000194900e05260511114540f8824c46d05002008089e,
0x28537994661990b111000662d1a2319765dc4414685378fbc821f6647f33a566d42c5b65964433,
0xc60b12c8ff26c96268fb09025664df3799e350b33ec003edff344a744577c76ff5c682339d39dcfb,
0x95919001111ac787b09f7adef264961fa037a5d3444003fc9b25a887fe8ab34a7716ceb3d11002fc,
0x67c9227c9e1c1627a6b33388dad119594199223f55c45beaa36b6a4a951900084375c50f57611051,
0x7adef2647e7b9e974d2000111198b468ab5464ff481770f44f3cd19000de09991480001ac78c25ec,
0x882333520445192d0677b09227c9e3e16267f20654bb30c27368df8d565044fb000751a0747b09f,
0x7a9eb27d110028a4449f7aacd1aace64acf0a1c5644ea09978444007adffb34a7b39c5b3d11000fb,
0x211c5a96cfa92cea8ecd55d1927ded554821f81857120001ef7c0821f8c05700f06136464004446b,
0x42a0e825083061930400a468f4212100104314c9861200002208ccd67d20444687a9eb27d1100099,
0x5ac0067c6a6a5a2648c65d977145a6305ff208d17e8d9645930d5210009f270ec64cd97e08248504,
0x271fc1a9a9689923183b0e9935e0d97e08273051305a6304007fc9e209fc7e86a6483b0e9935e0d9,
0x3743b0e99864d78344d97ed6b0009f29a011a9923b0dd64d983443c7e178365210028a484d05ac9f
]

private def ch_2_1 : List Nat := [
0x42613a60f6304004110a83a09a60a82a000208d17e99836434645db000d05ada01aa018109e5ac00,
0x1f48921df830400304964856b67c6a6a5a2648c6375765dc51699db59dfbb0092366c1644a8a3d08,
0x1e6013ec003ec6a7f0fb000350c9984100025a011a99e37435660fb000fb190721d911bf318618c1,
0x1d07826599411f009d9e1cd782cf058a62f3ec007e8741e0767ed992787d344a74119e3edea7c096,
0x639cc3384440019079613040092159038b7599444828f401084261a400003ec7219ef608ccd449eb,
0x33ca224cfb190662d0756a59e664df0d432b0428b0318bd9857e1a22787d344a780532bcdc51c03d,
0x24d9e664350c9003443c7e17837900002f33ec708059537824351000018e7c8ce3ec00304802047a,
0xf0446d50544559038b752921003220681c4d911000114150500178c2c3c5def213d0800205204cf,
0x5e30b5dc4fa0ef233c323ed951c121000234228537b0166470094cf7ca831fcce2344f12f1c62d76,
0x4000037978c2d770f44fa0ef26c4cfbd16b0006768ab54009227c9e7e1622209aacdf9ad121644de,
0xacdf9ad16bc05916647008d08094cf0e5f2a0c7f3388d13c4bc718b5d83c111b5445055640e0514a,
0xa18342000679a0094cf30e83814f8c0595378da0b229594114140068900ad49227c9e7e1622209a,
0x444cf3fe0526c9e415000019e6650844400414cd222f6808cf4140041508c059933e053e10500032,
0x279777ee850c07864d0500064198b41d5001ac78c6111a270f334cf1c0923e1e97e47e4000048500,
0x74c459e9050009f81dea2087e2615c03c104d8188feff5dc263ad93484004442533e83816ff2489f,
0x33479449ab9005d5dc2609d91464004147661a89088cd449217bdeb2089a1f89859d5c465f005e48,
0x46400414652cd191d95933d996142809c228bd77bfd05000ff26c887b092279fb5640061a8908823,
0x560c7428c243000a60c7434c7001094320ca30c23080086a1c31cc7001996142809c228bd773d45d,
0x36afac05a61e45d7b977372856250c000233d45d5dd7609c51c05a41e5ee2355c03c104d9608c812,
0x60c2c36afac05a61cc5d7b9773728562519000652cd19094cf3fe4026c88269eb7b0922790c60c2c,
0x7bc73261ee308003fc9a464233d45d5dd7609f011cdee2355c03c104da3204962560c7428c230800,
0x351050007d21c887e0c7001051c90c6a511094cfa0e052489f278c233488618c3308007acc21e289,
0x278d14119e2cc6a8be01bfcde5dc24350d4000ff26d0581492279fb3fc002cc6a90301bfcde5dc24,
0x3650c0019f342068049a428002788281c6a67e063410500080288937e8ff000ff204cf28893665fb,
0x6809a1f967572c005c0f042c1431360623f922ff2a177a4a8f36509646983d8a8000220e83bc5578,
0x68a076807e4315c040eb5e1770cc3c13d30900112a000364eb64ceb001fb7fc922410a1a9a968a07,
0x241675700f040b84d8188fd57bfea35daa4112a59b8c2000c21ac67350763fd052a09f26d0a7e06a,
0x9b269ef3ac003509f485ed1947e7c55c2e0d4001fb7bc651f95c7c8b835000249ed7a8822687e,
0x1a2fc1d02233689448eb3d8c21c8737b1ee27def7ac982a000308d430800278827b4f6000d459cd4,
0x334c2002303042260cdd9004baa946accc100176654aa376403040013eaa51ab32a8002a8c1400a8,
0x346f7710d408824095836b9293740f908d4001766543d5cdc9358d4000802047a24dcc7243d5b9c4,
0x304ddade40bfcc1000d008824095fd60dae3764012efa359d98ec7eacdf1aaab73ac002787b1f482,
0x3ac00a246e350eb5d9953047e1fdfd3d89637567812302f0c10024012efa764d63d800571f303e30,
0x92017f18c258f63ac003ac9b269ff25a403d84bbe9957642209025a6cd92680059e04b00d0b059a,
0x710ad0f5c9250907f0ad000c2304692689e1ec7d208d1429c41b8eb5d83d5cdc9c14d95e09a000d0,
0x3814b64efb6adbb76dfb82e1a5cf93ea4f3ac0074d953aca93d8eb001fd7d07f3ac001ec7d209ce,
0x2a61e3e400bfcaaadcf6000eb34022090257f96e6b8a9b983d0ee40924f6b957376584c7eff662e4,
0x6a9ac14466194b31e49a8acad3e4eb200811e9fe23dd90f56e710cd268003ae401f8f65700f3ac00,
0x738a81105171da53388d5c1718184f0f4371e0741d97bc719b0a0ad001730f56e710cd2a0002a1a5,
0x1941c8eb924bb4952f03c174b52c410eb000132cc114be832ec4f5054a040eb000802047a33f12,
0x1fcce5c1710dc383ac64198b41d605a0d2f8108d13cfa91e45070fa000bb0519109cdac365b094fa,
0x620cd4640013c3dc71d23350c00114756f73388d5c04f0f71c748cd428003e9fd7547f400002a5d7,
0x2ec1464923c341f0956796cda0cd344901c48400038145290b000cd7bb0c648f1a368c42cf1001ef,
0x40000400651ac78428a975e071fcce2388d5c1710dc3843119190b4a0d2f3b8f1486479141c40000,
0x74064115a64280011051691a5b26c8b1d001f9d7754a9400004007bbd5ce71c8d1fd69818b31da05,
0x821f95c03c10429145d8a9254d075d6791445080bd69a31810660ec78989190004f0f56e334f3,
0x3cc8d1da063e800451762a4d008824095cda107b1e0763e845698662d2052164303cbf47e45038fa,
0xb46d0b3acd451b29c8451f9d0450001d9aa6b0772ccf990114001a5464fa13c3d4296e1fcce3350c,
0x758132cc4534e315e0384640058dfd046ba1946b8c29baecd30ec37613142d1190016e334f38d864,
0x3eabcbe9140f5768acd008824095cd1ed191fa841d8787f4a9902832ccad0015c03c10915192a640,
0x1d0c31ec8426c88400132cc11814925890b5611f03d140029b5a4e240000902832ccfa000ad40173,
0x450821f89557167040174669b6b900388dd804e6400002cc110594ac34bd0ecc3989190028473076,
0x5a44f389705e02a428005cd00088cd5d84f0f50a3cdd21f87f1d88d819000016e0f576340240967c,
0x5c499294e27f1210010a2cd145c17113c3d388f381c76464000a8ce5e1d63885d815a61911400240,
0x264847150a00121429192cc7e451d65c04f428004842a3397838955a8ea4a95c373c84484005c10c,
0x4840019c72622001d119001986106b45000088233350a5dce209d5503aa34d2a405aa5a9969a9ef7,
0x1d993400005e1710a92c000370e0e2486f71ac671a194647163792100096c591437519c5d9464878,
0x34cb3428003ea40190721d8b3989930ed0a001a4696c9b22c7400444292c0e0e2485692ce0519072,
0x784994840042822335760f6363ced1190721dad064eceb35b0bf50a0016e0f57609025429215e29b,
0x146fa5cd0a6a9ac198652ce404854a5b83d5d8d009025a6ce2544e47f0e400022335767483d52800,
0xb04de626c00a9664a410390002b4e42008133cc2110514b1a50dce2818761e0748059b378ad00100,
0x66d8eb04de0aac05980e0712442800c3e7a1e0ce63900000e464d8819ce4000761e0746519b19c73,
0x7b4bf075413900039064198b41d4704012f42a761ac7861c73648ddbcf14510e40000f0416a54400,
0xb2151b1ca8000c2110514b1a40dc3838ac9b22c7545290a8ce390cd09dc34cea5b3ea4b3aa3b3556,
0x66d0a001aa6b07940000200811e8cf2a0c239051694e4001cd738a81105171d2c690ce23437b2529,
0xb45b2b42cdb39580003809d567b06b19c6864558000641c47664d56001ec1ac6866d55000761e074,
0x64558380ad784b31cc2045c11ab094d31e4d30002208ccd561774b304114445cc4f3ce3619076,
0x19c887b0c3001590e155c5919801931d1190008837955554005e02ac7304a6c3a2ce6163f081c159,
0x119095554b3041116e464000e0c31d716220de7b06b19d915540030d8864c6730c001e074650c3,
0x2cd140018864c675980019b16814892a5ec3b467319a2318005e1590a825c7304564000d8375e155,
0x7d5f6bd51400158465590e1141c0c609025639821acc600114598781d19419c737b1892c83381707,
0x3c1f5056b0002a3396f7d83d2a4ed464004506b608240a8ce5bd877d8732a5a23b43d45000638ce,
0x5940068919c718162c3d0c8335d8ed110512a5234d00e0712448c005ae490501f48d230001105923,
0x2a489c78ed80c3d23573110517543d000fa7da49be88d23811bce0391d65070da4d2455ac4f11173,
0x1168280dee5c2fa224eb0f400198b41d4704bd140943d1ac676898a4643d001231ccf82ec7c1f565,
0x14473651931e051001ab7b845235c775c852a5eb14400564383883d598781d19419c73625ab0a8e1,
0x645a2b3c273cd7713ca900051198b41c0f84bde96887e3388d4318a5d8ed1e0442a5b73b8f114400,
0xf422334a93ac513889f5e12cc10e1115d40f4000e0e35e12cc10e1115d43ac00b346b1a8671a2ce,
0x3868974c797a29a85c9a001ea7b49814400292c226b132b4e4401550f55634c22335583ac3d000c6,
0x9d09f2388570dc5ab89d3855c74eac7a2ad85cdc7dd8c194a4000721daff74a36b46d0b3acd1448d,
0x188416aeef268a974a36b46d0b3acd291ea14617700dc1dc6e63196338711e5f2268003d6ff2a400,
0x1dc4110e64318001c46f1e5f71f8ce81d811dd10629900b430bbd2910443042322b4000882333650,
0x10d77990381dd883900060d861dcd3369dd372ef10443990d3001755d0dc105d234c00c4f0561aef,
0x10443736441ecc6002ef5b853748513706e604d3000ad31afa34ce4bbdd20a8513706e604c600041,
0x38108f9531ec7f728ed000d00902534d291044303c108b64414c82904eb000c63402409529040d3,
0xd2e837188b9dfc1ddf81c4d3001ea85cc63acedbbd6e34c530a9d260cdc3180010443a2d768c853,
0x3b8dc3dd97aacd3001fc1c46f1e4ebc4c380a98dc41103b80060d860b477629f3338eb001775d0f7,
0x544f5000380a997440dc8fddd256061dc6e2f98a640ba2cd2d3c400220877763d772eaba4d318a55,
0x620eb18877c01772b40085cada1b0518a553c583619d3370778fddd254f5570ce629252e8ad00018,
0x3dd8d3b8001c479c40eb0004110e4434c002b44110d768f8532b400bbd6e14cd32b5fe3b8711be55,
0x3187c1f4ad090254a41034eef5b83a0c4533adfc3b895818f51dc6e8fd8c370ad001dd8f601370b8,
0x7f0ee3b8001044334e2d1ec8214dcc3c400bbd6e14cc6260dc818771b98c3b8008fddd3d49531800,
0x8fddd3187d2555c818ce1dc6e4958a2e9000009837206658773e0003402409529040f1bbc3a0c4eb,
0x400711bc79430dc2429a7c8773398c43000749dd3187d2555c81cce1dd296318a0b10c003053e1d2,
0x1bc797c914002174307c1fdd174a36702c9260dc0393004569576c703ec8581d3654b51e5f243000,
0x2f9614b00048cb57c98a1952c0012503d2d04cb30592f641340d1230013065411b2169b1d1900071,
0xb51d3b56c8b1d692cc16c414e2d4b949556001f44b02aab59fab15c5748204cb3059f28f54e2d49b,
0x81c821f958a4a8e40902001074390f875580007c1fdd174a36742c9250a503aaeb5914c15194412c,
0x4a40f041360623f3a8d881d141f902000eb628331dd8d64c390d0384a62d5d17e03c104d8188fcea,
0x4080029cea7cd921dd61001d277488564003611429cea7c5921dd580016d40b130b58c634770c192,
0xbbd6e14d0c559fc1c46f1e5020a8ce7d15956161450878d9d003aaeab6ac5715d414161dd3465029,
0x10d768f853414007f19f1fc777cd02000ad3b902104435da3214c0e0423e1ec7d3b5537347f2b400,
0xa62a1a70ac55800a7699a78ab730007ec8c59df82d96b001f745159241650007c1fdc04515600041,
0x1dd565947e339903ac2d0c18388c0e5ac903663f774c62f88c4a81398115460fe3f64c469cc43ccb,
0x371d28fddd1f0be368c6570ce758b35a52d0695600310640ba4b4134b83988e2c059d6000711e592,
0x416ef5b83c14e3e559021c479648777cdff3388c3ad907742d0c0d860e235ad02002175599567f05,
0xc419055a3f318be2e92a758130d12e75c003709060cb55592d4a80f5580004c1658a3d23156001d3,
0x5595c03cc6260dc242063d5831dd4e7c4162d52d558001fa061ddd72cd2a318dc2415660d6b55800,
0x34024095d7be8530c56e5e17534c3403b1f2b4008f843bbe230f0313adfc5586e81898255dd75c00,
0x33a067791f1e42581d925d0df75c0034cd0415778c9a46983711f1874db540800695aa2b4d155502,
0x5b4ce7780075eefc66fcc62fb5b424339775d19f74df30d07985d928f1db000434080e0415c1f87f,
0x77000bfddb6a2f91a319621785d43476c0076c7b1f4827b46b1a1a1bec4b778436e9b51bddb001c3,
0x784006a1ab1a2fc18988c4d550e2ed0ad785dddc340250e9298b59203c1010cb3746234b48805245,
0x341d267c94145551ac687edf8644e0800007f20631898318001f87f819f90006f1e5924403c3a18c,
0x81da62cc793b96967ec7b20ee002001bc79785920902a3383cc61867cd0c43000c15667e55c3187c,
0x1d9db770ee1044375c7d208d17b46b1a1ba97879411922b400bbd0c1ec7d208d1715de744a7b2447,
0x831073221b75c001bc79784240a8cec615c7cc0f04217a69368fc18430001ec9d279ce3b8002b472,
0x6199fc19a7684d009025859927f604698b385d354a8188fd4e2448d7ece026c8564614480ef41a0a,
0x8fddd1f0e82e52949425070194c163440da64934194b36752b2f50c0018a194e8649103a000bf318,
0x1f0892e4954a5250941c65d103692b4d02007e60455189341f000721d90cc156675d553842a45dd2,
0x82a0c41cc886c1f0018a07d8667c6934025646047f529380b97ee3f2401f000e138c3874a3f775ff,
0x902a67ddb0001f5543c6199f1a4d0094ef69da1811fd4a93585c188fd4e2448d7ec9b2168648106,
0x49430820002448d3a91482000c4c3864ddc0030564ddb07d924403ac19970e01f000652cc1f07c00,
0x88cb32d5264b40f4980007c6f1e5924403a0f20874a3f77559224c07dd303381e0658d7713606129,
0x3310743a1183cf42bc00a5a99434cca80cc0024c9351683800194b36312d442090018667f06095a0,
0xa18854949503c102e6092bdd64b5900d0dabccb0001100e9974c0380452e83915928b093caf45a52,
0x1553858c74a3f775594407c2f9fe758da3300082073c15db49955385d28fddd565ce1f0892e9fe,
0x45a3f53891234980595c5800f330002f9d64b43404d2e458007f5f31fd0d000dc8fddd2f8da758f4,
0xa8ce65706570dc03e3f4dc185fc00330240a8ce655f737159330003330662d903d1815fc2588cb5,
0x823064dd3b8fc91234dc7c55c604b503d2d330002f92d4dc1a4dc00554e162a3f2e8be8260800024,
0x9812a455183f8fd9311a7310f32e98a869c2b0ac0008d561580018a62c3c5fc00c150d85ccc2cd7f,
0x2b0ce7ce17594ac0017fc4c310b58c6343c0c2230395874a3f775597387c224be7dc854d87e04818,
0x6a1ab1c8761a2fc189dc62313554e10a977bb4e88fc254a4b80614c2b000431a52c0771b8cc1c479,
0x1e42985d928f0b0002fa14c315b90533000691a569872c66e3bf318785032c0008f843bbd6e2b1aa,
0x6a9a81a0fe0002433905571a504068409a83f400331a5698721db19b8f18188b0090ce76dd35d1f3,
0xc0d00931f34c0e26800620fd3f902696fa417130c0d0c7cd3038fd00072599027703003b1f40800,
0xe0411f2b4005e2ef5d441c49ca378ac0009a2b4ee2b0b05e2ef5d44110c343f476696fa41713,
0x60cdc91dcb71488408004594e0592a4b40f3f4001f4d13b9c5631100b4dc3adfc3c40034cf1344b0,
0x4370623cfd409fb7c4a22388c73968804dc2d981288003f4b34a92d03cfd001903f4fd000ba050b5,
0x3f50d288dc5558c3f4000b705361811c5f17ec8c5a1f82d90c001cb739c522102000711e57f3f400,
0x3f4008199f384f1000771b8fd088239418c105100b4f1408eb3710d3ac002b4b05b85388cf14090c,
0x680693fda364dfa194b3811cd3e4e04a93541a2c645203be0a831073221b320001c4793fd92bc0ea,
0x320c8001a56a8eb320412c312728ada2c223ac00408fdc16063c6fa3b891234e10883a85979a2526,
0x7f1fd3b8eb000711e4ef29d147dc933f4007cdf123cef001db3f4eb000eb1c8763fdcd18841699ab,
0x2b0c8090ce0a8fd3adaa6a1abbf0629409a001d33aceb001cb73902a2c413f4003ac761dcfd654dc,
0x445990c83c1ac670a1965b870110ef70c7d3ac006a2e33fafc6c650104c8000642809a200811e8cf,
0x430003fc7841ad41c2d5486d6b5e05b60ee570ff001f57d8a74180076da01c0ea7d8ff0007a33d9e,
0x45000090ce0a8c8148a016040198753acff80d0c7d89c225d443000b507087ed5654dab59d573c88,
0xe0255dd1600282450751d068281eeb8ccdc21880e114001a880c581031c335c5752731ec8c1adf5,
0x468999bc6b19d8c6282d450007da052351a000a06ada83f8621d116bf0c808916000e17b0cd62182,
0x1031c08823334f345827c059d3846b7b11f001715dc4413d734580045116198756a0521031c08ccd,
0x334386211f0011f281a83f874482fc3202232000385ec1f4cd62038c21b18f843480001d4706a305,
0xc71c533514001143228247c751c1a8c1440c702208ccd45a7309c6b674c8000a06a0feb8c747bb08,
0x9c8d66d0a7b46b320006a0fe1d4746ac62c49ca4488848000739146a0fe72c751d1122211f00040,
0x42c002047a33d20280401d56f6702743000430c8200811e8cf47d2028040c707508ccd710445c5c3,
0x1d56f088233342609cf3670394be34070194d138b450b056d013ece5cecd111ad50570b52d8b56d7,
0x1e06e7d5e91f50b000741a1883f8006a8c85e10c42da83f9751d47409c34620c80005228058100b4,
0x1e4730c31042c001ac676e9b9beda11bdb512d0c000243397642c6b19dba6e6fb1bc536d50b00188,
0x10e711f50d3699dc055547c001e473c410c00178bbd751044309c343f90b430f7621101e06e6e982,
0x4940f0412d04e60939154611d470fc480cb43aa1a72952ad1d0029ea76a22ad200010369afa6e67d,
0x181609100b4254311f19478c6310621550e0e4c21775ba719f47c1f4892223e7d91a1f88c8ff0c,
0x10cee8f9580007c1f4892211f3870f5a4b3504008fcb94a5250970c0701958d3036910677101951f,
0x2acab001a74751d000243382a74f187a5f51f5650011d1b86f62186c1555b2038b1f089f5419c5ec,
0xc30894940f040c64b56338c13368959824e4d115461133f0165b0ae4810743ccb43a10a551ca869c,
0x1d2fc3f9550e308390e85ddaf5ba7118ac91f07d69ac88fabcb1ebbae8ab384f8bdcae0023f565dd,
0x774b94a5250970c0701958d30369104d3102f4b34ace4000e181af7260cb00181609100b4254311d,
0x1652b86e1bd8861b0555438c20fc391a7562c92b8009c5ec10cee8f8fc0007c1f63e10ccb8fd59,
0x2dd213919fa17063430b2cd2b318ee75cc7002c8386c7c3d692cce40007c1f4c7801d73855547cc7,
0x7510e0030540d8a698d1bea3e809f543443231c07ed070006e1bf0540d6669afa9f5b910cc78d9d2,
0x301360481898115838114a11e2dd0f001071e57f0b431630d10f2027d6f8230307ed715dcd811c41,
0x2410fc15036297f699550f0b3be9378fd0e000795ff130b4316303cbe0305c577bec416e63f5b8be,
0xa4ae000c7439e1c150341d8a599a61f555be9f56e5f910dd731c004387c1f4b2809f51f88c7edff,
0x4b0c70002233650188412a4f32a4002b8681ac6769ec931c243382a74df51ecd13f5061e70567594,
0x5867da2c887484112c00c15db65701c1afa1de7d6e6777d4da10eae1f4d13baf77f236748942940e,
0x76c777d47b1f4fd7a5061a44b000791cdf685df4584fd1eccc4155931c0031c791cdf66861712df4,
0x40c0053d4d2b6fa0c0cc000243384bbbd0b10443695051f4d18c80e0415312c002b82a695d312cc7,
0x5e2ef5d50b10443694ccbaae9ba2e740e3e9f5b9208ee378651de07bd4cc002fa14c305d8ad340b0,
0xc18ed41d8e2d42548ced0006e74e06340ed0004110e3e1ec7d3462d094ed8c9cd038101fd5337800,
0x3e0f8003016559f36877435050007b1f482344ee408fc8d9d129c0eb2605194b31e4695a705b1ec8,
0x7590b003066559f3d1372cd07000f86559f370774350600155384f81960585ca57f0f8001f54347f,
0x7fa8625507555002150b1947707cba4940f040af641d64b43436af32bc00629962e9103692503e09,
0x623f468ea42c00a14340e53388cb641c00c4d0c5fd101dd8d7710600305418fd775598fdd21f089,
0x608d8fcaf000af1e4734190b1dd7f0b58c6343c0c18f2bc00681864403c6350764c302b52903d36,
0x4a4b931a3f385060030b498b307d2a31906000af340250c43a88d0c63c652cdf56390d4a9554d556,
0x7c00194b36590b5663f3e4b94955d2e9f907cf9000dc484e17f4e41f2c97450b000d00943a41955,
0x1041f000de5b8ed8f8af1b86fc150674d553e41f3860585ca57f01f001dd8fdd22e489496052e81f,
0x898a90006f1cde11dd7f0b430972f80f0a9002fa14c315d84b000a912ccc2b9a507efa14c315b976,
0x5254fb1c823b81d5a81d002505dd740d0a93382a3ff1874cfd7d47b2a4002a5bac61558ca3304047,
0xbe18f43310554674a4cb2e5029208521a052b8001044312da4696c91d4a93402209025c2cadb2244,
0x2e819c4127440cc00205c5a172249c7f1d4294cb000a98ce4613ce35cb16380af000d0094310eb0b,
0x32cee384af40885920cc03cb93b4e8628772bc0019cba94d2f589100e0924b70e044848a8ed00125,
0x3a0cb3ba02414ae00073785a15fc4f0b577630300f2f83a000c4d55b22c72bc6f1cde1628772bc00,
0x19c73b89ec5c8ee0a0af38502750852bc0074d05c26022bc005b96d14da4696c911c752b8afc61d3,
0xbe85312f055b8621cccd585027508612c002b822336501884f2bda5beb130982d74d8d13c001d5a1,
0xce3fe773f6ae1eead572ac12c000744f090ce0a9d37da1712da59d8ffab902ab47bab15c07400,
0x5feb50b6b4632b3345f51f87f231623623f300be9824e4551b930ae000cd3cca90004110cde2a44f,
0x58d30440dac418f5d19d4d0ba1e0164b9382acab001d3c604b6e56d11cae32d053b84b00073685e1,
0x32dd23844b000ab1cde15fc772ac0032cee3863e3f63f748853307c2240f041f69807e4551893411,
0x90250c43ac2d0cc418fbe155b2067b1cfc5044b0004f2a56e12f135542ab216db1c472ac6e1bd41,
0x2e4ab000e1390a5401fc2940034024094310eb0b4318f5546e4a4b931a3f3844f0007569e7db244b,
0x3307c225fe7de3e03c102548c981154624d04530440da758890006e1bdd31b705555a7b24a58fccc,
0x2b800c4d552250c4418d0e12f4c8198fd1a3a889000ae77489224003e11a29cae000fd8fdd25647b,
0x29ccb0002d0c18d318002b59e0f12903d360623f468ea2bc00431100f183635074bd320663f468ea,
0x2246e1bcab76c1d000893382a31df567c7722400224af318ae6570667c773d10d224001ecee40a05,
0x8c8d00927e9f17a3681c0000e071240700037a3e6947d1d4fc6e46b12c000744b694de2a56e13ccb,
0x95032b58f609a5911101acd1970890006f1b5ba69c1c74f18091a540c4f003135552fbea3311c1c,
0x14da469475070732ac77c6192555105f41c001b511e333467f919f5230ab001ba073180700034024,
0x6b4771f8449c81d003216446b7a5ad1f8449c81d0001f198b407578bbd7509c4110c3412c4f22576,
0x7508512c005e16f088233342609c1d1bdd3674381ae347b0b93b95c2388d7501f0001d1cc67675e9,
0x233341d09d163382a3fdf6715d42181d0006e1bddbc171c08823334a9459d309d9d1adec38514,
0x14d71630441dc6b9c9e91f81c000ce3fdf6715d4218530031c5b8ce0a8ff111f6c62762c8847144f,
0x7400c2d9e444eb0f06b3398e074000705228058101a5198b41d41f12c4f08823334a9077130b426,
0x76f1c450223c41d001785bc2709823335994299b714a81ace21441f0001d556c80aac74a514544e1,
0x1bf05818f13b89138422c2efcc62f619a04665937ece007c00148a0101a469466b247507c1d1b86f,
0x19479c144b19ef60882333595638dc339e812c00110d163b170a44b002047f4ef23c8c7ec440006e,
0x12c006644b679110f0330a0ea0d46b19d8ebccfb660ce24cb4c49c718aae892ad2deac5784b00066,
0x1aded07c004081f12d550a8e1638651dd8fc3cea07c0012c75bf0741a022334f1448791cd9ebc0ea,
0x5809107800104b0735caa2c22090ad12c0007c4110dcd72a8b220220903a0c4ad430d32c1b83b877,
0x780063c3a0f0ea63877c3cf1234911cdf213c002d8698b14e63c3a0f0333a8354c129bcc19078f5,
0x7dc7324df20780019479654dc435fc3b8440004f198651e58ec14d108d55be8ad60a23078a211126,
0x1b86f81b0576cf13b891386fa08b0ba2526198651a5f864dfa974e007000078243382a1119e3ab06,
0x74001544c151ae5cc3c4102e4a5994ccb8074002283d268c8070802047a33c1d2b01f6944b4081e,
0xc1429be8c36941f0007a33c1d33ad5b59c724cc271854135a407800075a41184d5c5700982d0c4f2,
0x5d830125710f400090ce0aad574ed6b5ed85715d8e07b1f4d129dc770d537b89ea96a31a46aa919d,
0x5e83c07c000f5a41184d5c5700c01e00066194b30781f074250f5a41184d5c5700c01d0004c15173,
0x2c65a9702d110000f41f0941e07c001544c151ac6a5a25cc4689d710f40069046134595c02e0b59e,
0x6904d074005707b1f4d171dc354c9ea96a3816a411055131ac68b18bf0b111000691a513459c62fc,
0x1c81f001a4694591c8768e542bc4d1bfc335f41f0001d07cce0aad5b5ad7b60441e9c730893151c6,
0x6944d164728e542bfc7b3457771dc6968d907c001544c151435cd76c16ff1c4440001f1544c6b1a2,
0x1a469446134591c8765c57045c260b431c617a3c83cbc4440002433ad5b5ad7b601f194b3111a4,
0x2047a309c95908f0f400617201a81f0001d1901f1104c1503d5cc2ec142d0c46a5d983124265c41d,
0xaeeba12d861b19a1c6ff50c0f4d94606c3d900dd1104f0006a1a59a12c00624ec7adff1f44400080,
0x7b208d172598364d67f86f001866246e160001e46a624530001e5d9ae125710982f2b4f274c32,
0x768951bc005c4881ec823446f725982dcd9aecd6592ba1bc007f60425496766423640f9253f05088,
0xa04761b0d78ada72789f115fd811da2544f0031f160691bc46125a797e81114768ac9e2489f7f604,
0x652cc4f092d55dad6b5ed850d3fbfeb3adeaa13c0013cd0088252b5ae0ec531bc2f5c446125bb,
0x22400184a0684680e1775d2500d1880e00008824622fc5c4380e000156bc130545cc4f6b1a21c86f,
0x95712246a6e05d8b4d17f67b8f88f268002282f2259f1a89a001775c45dab543ab08a000260bd86,
0x279ec268001906f691a569846134591c876abc38688652cc9a5c25a33aad346ac8e46f0009a34024,
0x6d6b0b52af0749a1bc4d0004c135a4130005cd701505f33aad69aac50a391747b1f5b8719c71a893,
0x68838134002887a211f62a000719c721c8f7a4a2001428e45d1ec7d345c671e3224c0e54c9a00065,
0x13400ac2afab6ac8e49a3457c0a42b87c9a002762a0a8001a61349ab62d7b56d49d9b51e06b2a072,
0x4f811aeabb0ddb4510bb0dc00184405dd7dbf8370dc0028883211f6268003384d19066269b52a06b,
0x46baaec9a1857796d7d1c023280f7399a119c9a001a2510bb268006d46b6b49aacab1abeadab140,
0x6d6b0abeadab14050aba176bb5dd7d3c8230dc00269b50dc7819072688380dc00ac2afab6ac5013e,
0x89cf2998d60e00050142ae85daed773c8260e0005cc5417c48695700904d99ebfafabd0dc66195a6,
0x7aadab1434fd44bfcbb0e000079716b8260bcf207c3207800691a699c59afebeaf438ab2ad5c426,
0xe26b69455151761340fab146ab6dc5c6db366da99ad90e00050d3fbfeb3adeaa134000e05515176,
0x55151ae0ec53c7c581a45f9ac672de66512b903eb851ab6aceb416000848e72209e789e617c00,
0xac2af0e022090250c5710bc58691a599c5989d85bf2666846a364d623ca06e1c25eaff8be3e3a438
]

private def ch_2_2 : List Nat := [
0x632043a48800038160551505fb72b3b6eb4b6ab6b66b899ab90e0004fd4603c5f001a46d45916000,
0x7f49537e42220003dd89aeeba0f4c17fa493749a00069220d930a755ac7e1edc9220007fa4937496,
0x97c596ced413c14002c1412c0345687f49537e422540026869221a1ac2d4b086f666c1412c034568,
0x13c00098300bcf207c3207c000882409431340ad5c5ae0bc3b14f1f0514403c88bf1a1b089566476,
0x900d125884811671f0a622109a3e90314c9406151f000a60f04060b310ca8568f3248800195c8032,
0xa8c5155c7c0004f0acd71f0230a198674d61a2f713c005b8fe6847c434d14119d1f0003588f66131,
0x7ad533ad49d5b3165520601b07c4f1a87c1da771e8c271c1e0025f6c02a0acd7a9453a02a433480,
0xae83d9004437444002d533ad49d6796ccc221c59742407a152a94993581855df0a8ceca918413c00,
0x3c93667ebb0c81bae84b6683d1b2403750d1f4d47a1fe1fc1b000791a84f5c4260bcf24d82daec1b,
0x68c145daff1340f042d88c2d70784406d7165ed533832b52759e4d621d0d7a0d11a59d050000982f,
0xa14536e2ff8b4d17f67b8f88f07800228260c02f07d858bc6a175b806c00156bc1505fb72dbb6ad9,
0xe014691a569858166b0b52af0746f0781b184a05ddb85d25014c340500008824094d05c42f89efc,
0x1c01e001a56b055074002801b088245c42f89efc6841b00061281779402f89efc6841b00066194b3,
0xacd774fad8b5ed5b51b7175482d0136985f15014000551846306c1e1e06b225715dc2406c00161b8,
0x78009ae6d9a49f074003f87669c4568c67609871b81b000140741b689a9ade271c859ad971ad024,
0x4a41d340d18acc2a05fd570921fa3b72484074009aede9a41d6f49e114e77f5bc2581d000d034644,
0x115a71a58907e6b9a66624814000d08acc23068135c9e27dfb07c00aded9adadaad2dbacedd5180f,
0x1c080240a02c0c0341c1303705048118496917615422090250c5a9198652cdae0ec536ec1b075a3,
0x514bc074001cc6a1c5870700068da2998471145e2ce6969e2f35c694217e06c000040200c0401406,
0x712107d6e519ae0743f1083b129a7516632f01f000541585c5d5bf8bcdf07c0077d466ec3f109a7,
0xb0ee7b1668b182f0003106eb7b66b6b6ab4b6eb3b76de6f41f1185b5be6d0fc9c6f01f001a46a4b3,
0x196b7b65a99b2b6b684616eb4b6d6f9b6b30fc9cb75bcb781b001731585c18172536eab02e9b06e8,
0xacedd17ede171bd8ea2d5ece90e0006a5a29b05baded99b6b6b689cad2db6f2b3b7add0dc0007c1b,
0x8f8e9054000bc3106d6d0fc420dc652cc3868e66685b316c691b269618d706c00aded9adadaad2db,
0x1241d0740068da215c5b178b3685a45422f1a6bc0483bc358444032aec548b2ba5b8151083d8b640,
0x8f88f24dfe0c8007f6878108f2315c0e000691a92cc1c0756f0fc4269d75516e7ba2eaba43200054,
0x2ceee17c540e0000c85a16c46521ab5bc131cc3f5d545ba817ba5294aae83443bb9e3a0e07798c5c,
0x5a466830d1dce08101b000328b8ba0c8000c6b4acc325b43f109454faea05ee95205b179a46a62d,
0xc80006cd0056b7ad8385cd701585c180485ca2d534d107aea12ae96aee81cee70c83c0da2f04cb3,
0x1dee804a87b9d48810b5382550e000690b05b96f1722d5e4360e0000f8501304e5b96f5e4600da2d,
0x10c605b84400046155a40f4000e05b699ab2c0735b96fc145c0e9728b54d88cd10daea05926ba535,
0x8f926655d31dd0d23cda76047000412c1768c881170d18f84700024340ad0e038001a46985b11400,
0x3463e204488b8ba8e88f24dfe12000c142a5c995c0c8f369d8120002b4475b96f173058b57234436,
0x105de74a36ab8a705aad576ac13c000381054c4b0016e5d841120000e0471205c5b976104380022d,
0x1dc7f7e5ca2749e8fdfe2e8da495970c0380016f74a36c149d29c0e8a1192d4dcbdc53000ce12e32,
0x2cf106ce8ca64b344b1dded7bc8e12c000e02533c481714d8f8d11ec7d13c53106325d2640404b,
0xcf03afa0c02c65c4b0023e1ec8212dd28d89d29c0eb4519b402cb39725f2cd9d2f7380907200e,
0xb781305dbc2309c56c3800038088233344b8b6faaa85cc16b35d5455202804c174a829996631dc38,
0x1786253574b02c114c0068dab1cc4b0005a16ec968dabaded91ceb60e02f9b6daad2dbacedd51548,
0x595cafab054db0059000581785353431b0175b0459001a312eb7c16b65d6b4b06b3b014516000,
0x1a86b1a8006c263a9c29a9929a900fa8d474e812048001dc6e4346b000da3595f1a8001ec827105d,
0x8c26189a36ac4baded9c1597adada5d42cad2dbba2c1aceddba6c0bac121aadebb1bc0e0003345d,
0x4ed39068be4b41a002c136ac072d4e5309d2441a0615a10c000e1a7b12e7b0c5910c601117377c22,
0x236744b62906f002699b48e2149f78e1779c652cc691e5966c91010d75c14dc716a9aa2a6a92a3,
0x3345d1f14a8d9d1236d1571d0b42acabaceab6cd6ca74290771b8855d58c7cc43068002007a7107c,
0x9507f0006f346ee8f8cf1f8008b4cf8f86f1f46f0016e08ccd1bc7c10c001804477c2208c626ac1a,
0xc81a000536ac7e9a66d27de385de7194b31a479c147f8b665658db38d10372894de3f1f80008c36,
0x2178343200022090250c8ad06c1b000a0154380f850139a7b12c30694dbaac0ba6c15d47e08825,
0x8bd7e4402a6302a002408fcea29e308f86010c006ac79659100c83810c6f18032002699b5e327c38,
0xb02c15d0321294303cb80613ba8c430a8cf9a6ccb2ecab2254a92a6aa2a99b88e235e4714830a800,
0x58a790032001a76a6c4194b31a6c35407fb1c2a5354e1801877db050c4a6ac792f9968c1100a800,
0x1385a16da312d4d6af05ba9720bee9ba2e70c8363459567c6b1dcda9fc2a002288b4ba33d3b8fe3e,
0xb0d50b06c05354e1801877db08c1432f84a6ac270004e1685b68c4b5362d6ad970b02f0c8320002a,
0x994770480069da904ae72cee82aae92f2eb1aaecb79bc048000a9755bc230a0270c9a76a6c42cc69,
0xbe850171ab68c4b5b9dfaded9c142309aaab697565eb3b6c280b2dd0485a515480801305d2b0a663,
0x9c3298c2a1dcd1a1e7f1ae3a2308f57043000350d0294ac3200263994770a8009a2c609c0009c5e,
0x5c836657033686a0008f24dfe1a80017afa171ab68c4b162b7c16c3aa975b12b3b15455202004c17,
0x5c82e0b5831ac006ada312eb7ad86a0bc58b0ec4b14271ac003463e1e88133c6a8e9c8accbaad22e,
0x550e01c40016da76a6e7194b3ba1755d17212b0550cb86cdb61c46f000231ac5b69da9b9c69ba175,
0x900b3642071b834003055c82f8a17c33cba0d23f8f9973707b1f49d29ebb7f1ea902ba250b504dc8,
0x1ae2d1bdab68c4b1c575b06e8b0ee7b142733e3e208340b03065c12002285f0ba0d0350a63f274a7,
0x6a4b31ae6d9a4e538e40600ec1c40033ccd8f85d1ac0012d7365c2c0c000048420f843536eab02e9,
0xb1c383347c901d248438002690e2ccb2ecab219f600333764036c978ba422f8380022d0a8390c04e,
0x2a80f4a4719b669b788e215c96f55a28c8b7147a000cd3385d1f15c1c4001c45a6a4652cc7965950,
0xe2fa142ff0984b0c2b7b66aab6ab3b6edd1e85a0a94804caa03d290a42b6693367cbc048006a4b3,
0xadab4acc5f04cb3521a9168380005ebfeb7aaab317c132cd486a45a0c000048570fc566ad6e77c23,
0xb66b81e86c109b3534b8048005b9b008ccd1b07c9ba70900ce2398c7acdd1b00099ab91e80068eb7,
0xb5c1a00045af01a06c12130545cd76124300e05716da76a4652cc6917c4db72b303edbad230b6ab6,
0x53572baae9ba2e7068466a0732e81b1aa2d33e3e2083406c00096618b83a06c005c1b750ad4b62d5,
0xc000ba0350a6e7641a16a1d32eac88fec7274a75a430001a91385a16da2522b7aceb6ad1730bc56,
0x1ceb61a834002dab65a1b9ee85d42e0f19e0d0008b63333c398f87d0c1745c841b6a718dad92d9a1,
0x5bc36c2c21000348b43033c168f87d8d8418c8218fc9d29e05058003463e33c345cae8b9da16a2b7,
0xae030000210d0168b6c933da78fae71b47b1f6e85d1725d441318f313c1600022090252b62d07841,
0x23e8d87d0d000522dcacedb0c016100565b8231ae2d05800536ea05ae9058000bedaad2d9ad87a,
0xf84e691af1494d69eea2dae90d4349a43927de379e1705800919c1274390003433c34002ee8b435,
0x584216860111afa9ecda9acea92d0a8ed20d0cd2a47c058009a6d38da372149f711e325c3400016,
0x8c825058008fa46910a10e4000585716c6269ec4b0c3453453ba825ba6ee8b41600042181df0d000,
0x882409431684ad4886d53d822d81b0001b0584c1546118c3d6914216c10522dcacedb0c0393462d,
0x2d0b98d678ce3b1f60b4000fc41685761b4220902563cad0ec1e8cc1e000551854b77d760643f,
0xab086ab5c3ab81b0002d1494b0653db46d0b3acd7b0e3239117a46d0b4006846d0b5750a42863c2d,
0xa9aa3a902d00148b72b3b6c30b6ad96881b0796e08823334268cc5d1f2460b42c65c70634ce1c5f6,
0x271f7048003483b0ec002489178de7714840ec003347c0b42d0018d641100e800338717a40fa9d3c,
0x300d05012190662d016178501717306c42168345b9a46a4610985269c6d0e82d9a43b6f1be2309b,
0x98006a5a211ab7adab4acd482d0450e05406c00168636a41600001008030100501807020090280b,
0x536c4baac3ba4530d4250c0001302f058260b45b691a91542d0001b520552d1a60b400b72b3b6c30,
0xee33394e38fefca26a4302a34c13904418574110001305d5e0ec00270ea72c3a0005716c5e69da9,
0x69d4db10741d468baac02f6c36ae6d6bee9b06572148e1c8355d6f1094331fc3a78091716a9aa2a6,
0x519b20882303cbf1dc740a99d0c81100011099482d04528059b0ec4b1427044000f850139a49a452,
0x168600d1a46a462149a71d0751a1b2044000c0116a44e0bc266894819cb404c376ac4b0fc56c156f,
0x69d9d2802860230b20e303ec798d502fc50be95e098d74855a7148b09c001d0686c8180002d04442,
0x1e66a3549d9e02d00042168609a56eb302208ecbb282715da71d0686c0270026d6ac852389f1e418,
0x16c5e69d4d9a6c41d068baac0b32c3ba6c1b2c355d6ca0957414c4a5406f50ac70f8b8b207fa2658,
0xc99f2fc28000331404e9a55069eccb1c741a2cba26cab20370002f68c4316072b0db9b103300057,
0x1394d9a5a7baae71d068ba6e8a257538c7f99427000370fc565b81808823676650a0e08c1e503ce3,
0x501204466194b311427130541542f0985f12576088240941f0440009c2d9b5ab1e428148330f850,
0x68c54156b75cc38ad846126b45dab3088250c41d0701d00001008030100501807020090280b0300d,
0x159df04000686d9b69735c1721702950a33040d10e410001a906da2119731c85c0681a000662cc45,
0x125766ec22090252b41507010001432e1b66cc720580007416068551843d698b41d548b72db0403f,
0x1c080240a02c0c03414048111301015c5b179a469c54154741d4685cdb097da91082e194b353416,
0xb0c15108606c0150014d0c2ea2cee90d42533c539023e1bc7b1f4a70f9c5054000040200c0401406,
0xa8c641daa46caa6a9c1600001008030100601c080240a02c0c03414048110405716c5e69ec41d068,
0xd16e6902208ccd1f016142fa03c5269c750600f001a9198652cc4b3d99603c2c1c52903c008d8a9,
0x2e8a58fc1a000232a62d33c1600001008030100501807020090280b0300d05012044100544216860,
0x68415d01b08ccd8b4cf0380e001880ac4733e3e9f47d208e07bc1b000166216f0af050d8478a0cf,
0x68cf8b62e0d81a0023e8fc7d2745106800115ab12da3280671c843166c3b11a76e6c91947808689,
0x1f05d4f646b46d0b3acd9bdec215c571098038000841a0fc560584805800685a86e4671ccba1e289,
0x5800198b468948b66dcb6adb0580003864198b41d548b72db0585c5cedab65a1078525b94b33419,
0x1ae2d0600017173058456ac4b68c43c14671c83f5bdb20602208ccd1dc6e0a87c176747b202414e3,
0xc813001755cb050700008ccd8b4cf8f8fa7b07b2761772deb2701b000641c9a3064000fc565b823,
0x401503c0e05818536eaba41904cb41d548068040004b68c6706c1cba2e76e41a1e1486201305c20,
0x1404e0614dbaae90d4cf8f87b1f5c57449d004000040200c040140601c080240a02c0c0341404811,
0x40200c05018070240a02c0d050110400f0103e
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1386 58 0xd89000000000062b5d890000006a400000da9000000000000000000000032a400000da90000032a400000da90000036a400006da900000000166c0000008200012bb49002030019233cce113ffe01fe2ec4a312e8c00013fa000000000001ffe02070c900001aee02872c90000000000000004020000001000000084048090005e00520e810000000dbfffffffe0012fe328fa3a7fffd0ea840dde6001ffffffffffe00000122509021ffe00000000020000001eddfcff4000001fbdffff0000001e9dfffe60000001c040000000200026302002002000122331303c2280003810002000000d42008818000800d5f319ddbcd0c40dcc0000010030530e01c0060c114f0008e0000004000400a220000000201fffff78edd2ffe721838737dc001ffffdffffe0001c9f4b78e1c0158401a67061d2869fff
      ((0, Nat.shiftLeft 1 33) :: (0, Nat.shiftLeft 1 32) :: F_all) chunks_2 = true := by
  decide +kernel

private theorem refute_all (a : Nat → Bool)
    (hF : ∀ cl ∈ F_all, validCl a cl) : False :=
  (split_var 32 (fun hT_32_0 => checkRef_sound leaf_0_ok a hT_32_0) (fun hF_32_1 => (split_var 33 (fun hT_33_1 => checkRef_sound leaf_1_ok a hT_33_1) (fun hF_33_2 => checkRef_sound leaf_2_ok a hF_33_2) hF_32_1)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := fun a hF hC =>
  R45Leaf.transfer_refute R45Leaf.localBaseF R45Leaf.localCube (by decide +kernel) (by decide +kernel) (R45Leaf.refute_all a) hF hC
