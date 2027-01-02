import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2`.
The formula `cubeK ++ baseF` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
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

private theorem refute_via_eq2 {F1 C1 F2 C2 : List (Nat × Nat)} {a : Nat → Bool}
    (heqF : F1 = F2) (heqC : C1 = C2) (href : (∀ cl ∈ C2 ++ F2, validCl a cl) → False)
    (hF : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False := by
  subst heqF
  subst heqC
  exact href (fun cl hcl => by
    rcases List.mem_append.mp hcl with h1 | h2
    · exact hC cl h1
    · exact hF cl h2)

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

private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,1,2,3,5,4,6], [0,1,2,3,5,6,4], [0,1,2,3,6,4,5], [0,1,2,3,6,5,4], [0,1,3,2,4,5,6], [0,1,3,2,4,6,5], [0,1,3,2,5,4,6], [0,1,3,2,5,6,4], [0,1,3,2,6,4,5], [0,1,3,2,6,5,4], [0,2,1,3,4,5,6], [0,2,1,3,4,6,5], [0,2,1,3,5,4,6], [0,2,1,3,5,6,4], [0,2,1,3,6,4,5], [0,2,1,3,6,5,4], [0,2,3,1,4,5,6], [0,2,3,1,4,6,5], [0,2,3,1,5,4,6], [0,2,3,1,5,6,4], [0,2,3,1,6,4,5], [0,2,3,1,6,5,4], [0,3,1,2,4,5,6], [0,3,1,2,4,6,5], [0,3,1,2,5,4,6], [0,3,1,2,5,6,4], [0,3,1,2,6,4,5], [0,3,1,2,6,5,4], [0,3,2,1,4,5,6], [0,3,2,1,4,6,5], [0,3,2,1,5,4,6], [0,3,2,1,5,6,4], [0,3,2,1,6,4,5], [0,3,2,1,6,5,4], [1,0,2,3,4,5,6], [1,0,2,3,4,6,5], [1,0,2,3,5,4,6], [1,0,2,3,5,6,4], [1,0,2,3,6,4,5], [1,0,2,3,6,5,4], [1,0,3,2,4,5,6], [1,0,3,2,4,6,5], [1,0,3,2,5,4,6], [1,0,3,2,5,6,4], [1,0,3,2,6,4,5], [1,0,3,2,6,5,4], [1,2,0,3,4,5,6], [1,2,0,3,4,6,5], [1,2,0,3,5,4,6], [1,2,0,3,5,6,4], [1,2,0,3,6,4,5], [1,2,0,3,6,5,4], [1,2,3,0,4,5,6], [1,2,3,0,4,6,5], [1,2,3,0,5,4,6], [1,2,3,0,5,6,4], [1,2,3,0,6,4,5], [1,2,3,0,6,5,4], [1,3,0,2,4,5,6], [1,3,0,2,4,6,5], [1,3,0,2,5,4,6], [1,3,0,2,5,6,4], [1,3,0,2,6,4,5], [1,3,0,2,6,5,4], [1,3,2,0,4,5,6], [1,3,2,0,4,6,5], [1,3,2,0,5,4,6], [1,3,2,0,5,6,4], [1,3,2,0,6,4,5], [1,3,2,0,6,5,4], [2,0,1,3,4,5,6], [2,0,1,3,4,6,5], [2,0,1,3,5,4,6], [2,0,1,3,5,6,4], [2,0,1,3,6,4,5], [2,0,1,3,6,5,4], [2,0,3,1,4,5,6], [2,0,3,1,4,6,5], [2,0,3,1,5,4,6], [2,0,3,1,5,6,4], [2,0,3,1,6,4,5], [2,0,3,1,6,5,4], [2,1,0,3,4,5,6], [2,1,0,3,4,6,5], [2,1,0,3,5,4,6], [2,1,0,3,5,6,4], [2,1,0,3,6,4,5], [2,1,0,3,6,5,4], [2,1,3,0,4,5,6], [2,1,3,0,4,6,5], [2,1,3,0,5,4,6], [2,1,3,0,5,6,4], [2,1,3,0,6,4,5], [2,1,3,0,6,5,4], [2,3,0,1,4,5,6], [2,3,0,1,4,6,5], [2,3,0,1,5,4,6], [2,3,0,1,5,6,4], [2,3,0,1,6,4,5], [2,3,0,1,6,5,4], [2,3,1,0,4,5,6], [2,3,1,0,4,6,5], [2,3,1,0,5,4,6], [2,3,1,0,5,6,4], [2,3,1,0,6,4,5], [2,3,1,0,6,5,4], [3,0,1,2,4,5,6], [3,0,1,2,4,6,5], [3,0,1,2,5,4,6], [3,0,1,2,5,6,4], [3,0,1,2,6,4,5], [3,0,1,2,6,5,4], [3,0,2,1,4,5,6], [3,0,2,1,4,6,5], [3,0,2,1,5,4,6], [3,0,2,1,5,6,4], [3,0,2,1,6,4,5], [3,0,2,1,6,5,4], [3,1,0,2,4,5,6], [3,1,0,2,4,6,5], [3,1,0,2,5,4,6], [3,1,0,2,5,6,4], [3,1,0,2,6,4,5], [3,1,0,2,6,5,4], [3,1,2,0,4,5,6], [3,1,2,0,4,6,5], [3,1,2,0,5,4,6], [3,1,2,0,5,6,4], [3,1,2,0,6,4,5], [3,1,2,0,6,5,4], [3,2,0,1,4,5,6], [3,2,0,1,4,6,5], [3,2,0,1,5,4,6], [3,2,0,1,5,6,4], [3,2,0,1,6,4,5], [3,2,0,1,6,5,4], [3,2,1,0,4,5,6], [3,2,1,0,4,6,5], [3,2,1,0,5,4,6], [3,2,1,0,5,6,4], [3,2,1,0,6,4,5], [3,2,1,0,6,5,4]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12], [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9], [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11], [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14], [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13], [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10], [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (2,0,12), (3,0,12), (4,0,12), (5,0,12), (6,0,12), (7,0,12), (8,0,12), (9,0,12), (10,0,12), (11,0,12), (12,0,12), (13,0,12), (14,0,12), (15,0,12), (16,0,12), (17,0,12), (18,0,12), (19,0,12), (20,0,12), (21,0,12), (22,0,12), (23,0,12), (24,0,12), (25,0,12), (26,0,12), (27,0,12), (28,0,12), (29,0,12), (30,0,12), (31,0,12), (32,0,12), (33,0,12)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 507840 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def cubeK : List (Nat × Nat) := [(2 ^ 65, 0), (0, 2 ^ 81), (0, 2 ^ 97), (0, 2 ^ 24), (0, 2 ^ 27), (0, 2 ^ 96), (0, 2 ^ 80), (0, 2 ^ 64), (0, 2 ^ 48), (2 ^ 16, 0), (2 ^ 32, 0)]
private def F_0 : List (Nat × Nat) := cubeK ++ baseF


private def ch_0_0 : List Nat := [
0xaceb4a3e8ba4a8ca4e94a5696a5e98a669aa6eb5a729da7a9fa36a0a3a8b000030280ba468fa428f,
0x116817906015dd7a38001084370e8d001c49c8421de6ea30000040201005020090280b0300dac6b2,
0xa3800720481268c7928e0ce8f7166513e8c0003faeebc70ebeb0ac0b0690000571685976a8f0004a,
0x318fd8c88c8be2b4948c0010941a10a4800a46213210383e91000b43c9f9a44001a86c78457169da,
0xa3e8e00039a1e54a451f231038c0ea3cab5adab77e1fa22eb88ac8c0020e8427824ca052cf28a221,
0x7845f181cf7c80015c5a7c9cf181f2001caa30349c85311c489019537a8e754dba488c7084b96a65,
0x7bdc71b153941bfa4e948a13c3362d8d4eca38004210a83a94000f63e5f8a4c0014c48720347c9ab,
0x716950018661c0f0582ca366e1d877a41c0a3831372407ca72790330d1c81244a715c3a059413460,
0x48126959b84210c5067e838ec2c03c1694c591d5aa7bc5f195d1a54001d877a1e501b1ef13850,
0x1384b70a970005e1c6960bd86a369003c167cdb70a19a6504ba58009b9db10e8d0e2831d46874a96,
0x354fa8c9fd2fa9b0014a338cd9f9377eca92a216a6800a604a70dc213699002637185913683a6000,
0xa7400a71342e4b89f94a536112a4a88029c0029a9e4a92a29b42e139e8d53ea32800bea700085a7c,
0x199ec13d9a9144a8e0dca7081475586fa9d9e5fb528ce4dd2c84e2350a99000b92e2007f4a64b1f6,
0xbd8661e8da400f0582c78c57169f3a668f76a631544a7bdc37084da64000fa9971def0f05564250,
0x8b6b5a700010c50a0def1b299002969c83472049a666e10c50a0e3b7bc0f05855195aa7445fa5800,
0x1345f791c515c2f769c20f84a71a9e001c77bc6c1aa839403f0f1e47005754dd70dcdca3a93a5124,
0xa32970f287750000fa9f1344e8f6870b037a41c37904a1668aa8000715c60bc4a70a9f002836e03f,
0xafa65b02c1b19eab12c3750001886075ec6000571685975e651804a7aa8c00187a402c7905775269,
0xa3000a58761de720d1c812699a729e1b2a07502f715cab144d13a3b8f40f0b28c791abaeebc1145f,
0x4da990020e83d4ca58003aceead6b6adeb88acee002698e8571c07109c286c6690002f0d9ca71853,
0x85cfd3fa30a58004d9358d69c0029941a0ea594c52c867ed364d635a64009e486a59038c0f27e1f9,
0x78460a6400a6696419039e630380e23a8f2805f87e88ba580083a109e2965309352cf24569c7ece2,
0x36e9e4440071dd51106579ea000039a5a3ca78001d86c754398f2540a1910b255a3dcc36e9644657,
0x8ec0f05a6914dc6731111c47776d110002b09d9173000a65db15c70731ab17e520b28a18a57446a0,
0x392797edf53f8ff419363a8f28ae2522c9e89a960007818c69798701d9dc76c009c6850401305683,
0x392a089d0683e10278e4001364d5fea8000398e49e5fc7d5064d4f2890e40014c52e14a7800a58e6,
0xb19a8068250999f1125a15c5a772561cec70002d09d91b18000e4e49d66c1d296002961f91e47e9e,
0x79c60771af15e600005a17dabb28001d0799b6c90025a64c1ba2874a3e6bb2000a0e3b1d00fa2a73,
0x71839b1c0014dc6a59c7146c70501503a416481109c286301cb2044b268a9cc1b67026982ca9b467,
0x2a4f03da7d80526b34000702264ec806ecc0026bb285776acb0007494dba1cc5d95ac800044119c7,
0x9e0f64cace9e5fc3f8ff338e385e7d45acf000e22a67d364ce87633406ce00148419089e628380e2,
0x9e0f6b40e038ace49ab58b617406ce002797f0fe3fcce38e1787515458d083e135447e842d0002cd,
0x1d374aca1ce56b4000a2a55b22536e8391cdd36c556b3906422798a0e0388f03da0181960b3800,
0x48975000e22aa10348cf54a1f9f56f5aa32b4400419039e630380e23a8f22c6b58067f5957b8ca01,
0x658ee982cc7258c36ece06c2664ed00e6541ce52176ca6aa737ade655557806d19e5755d8cf85a10,
0x9e5f55d8a59f6134e8d131623b300094a561ce01000140559890442a34110bd9260c2890847121c8,
0xe6546107336e849e0423c99411deb64ecc380e2b462131627838bb1f8a57dca5000fe3fe17b4400,
0x5b15f8c96c000260b23e649961082806c48650c5001918f428126c8b401b8045db29ab9cc5555dd6,
0xb480071e4d1442265ed30027885d018a0f671e4d4c42265ed20027672453b3000120499dac8002b5,
0x8da7d364d0002783d8d0388e37f0d0002d187515458d93420f84d511fa10340009e56c380e239ad2,
0x896005449d455224821c4800014dca8e8286c6d30e5d355ad23f8ff3407c398e77f0f03da2b58126,
0xa2d3000160523bb500060c130568369a3c1642214a5594e5b1d8639c6d3000e77f0f03da2b49526,
0x7a063b5800125c80d0363f8e63fdc1a2853482d3b4c000380f8eed50028060d530542c0ae3b612d3,
0xb60008f051b583672190120ce705949f433334c260a162a0ad29a087d48d2d225b5c0094e551da71,
0x166d3b5ce70dc3d0e5c960ad80d0367068a14ed3001c8121940a18e338cd858a8299fc7d4f62d225,
0x9004cb6400649960a022632d80004315240b5c0036ebb7004210ed4b568060d5304c150b02ba0e3b,
0x1459708adb1d0759cada002539346cb6c00902841cc6c9c874935d60887665eca14accb6800109ca,
0x8f81305594a0c281cc6cb724d758221d98eb28340d6ccb74001d059792dc001c80d035b6015a0eda,
0xa9aa8a9ea100241a1810b7ae000011b76de6e84d9c5eb16edf000761deca9dade002da1245090284,
0x939ba9684d15deb9c45ba8800710eeb8011b79d61b06d1aa6b10c3f8fadf055bfa86a2a8ea4a9679,
0x64592056a3002a2b82a1046de7586c1a9d8a8800124521119766822636db93411b60281b46ab6815,
0x2c225a94009e20f2c0a67d6a4002a2a8ea4148446682807a4104c1564e3b136a200246b8028a9000,
0x528c882eb80022bae2a80027883cb032221a9c005114a336a5a991b47610a9800a91f5292a6000b4,
0x956b8a9a7946ca8a9cc48c0b42c1f9b68002e12f49134ad6b6adea8224f08b22d26e7889a2546ca4,
0x3109b5ce2d75876956b83edc2800f429a77ae000a9a7946ca8a9cc48c0b42c1f9a98006368661876,
0xaa08958e2c5ce268914da9800a98b84bd244d2b5adab7aa0898b2b89e2268951b2914a3220b82c00,
0xb7c0046d1c7f2b8002781ed1b472797f14a334fb4d626895fd4e0c11f608898004bd244d2b5adab7,
0x305385e237b840089931ae2df2a11d83e102809e83a27479377fe26002797f14a479fb8393752e29,
0x6541e63ada82edb9364e1b46a955ba7605f15dbd96aa689944515479e62846ca8475314d5f97ea27,
0xb8800088a8636db93428b764e1b46a5165576057969478a1313edfa7e67d4e0c1366373640067c4d,
0x376e1b8822636db93428b764e1b46a955ba7605f1dc577aa5aa9a265127946d1d364d90018e63c28,
0x70ae4001474c628b8c007e9f97e091b8400aedc070000b66a20d5c81245072a3e1141004c1570594,
0x8b5eb57dd4ba0009e6e365c222a6dba0c4d715484ca7db9c00b91c3136e6000761b5d6b94000dc3a,
0xba0feb9c001484e716e900022b6e4d616831a8cd135c54ca7d8a8802a4ac2d0c17ee09888f925570,
0xbac00522e77e0f9baa798cca942a13b9c003f8cdba1fa2067d84d2642a2dba8004e8918aae8002e7,
0x8b4f97f48145a0485d5936400b9e788393242aeb338cd9f62a83ca92d0a67d6e7002798cca93e5fd,
0x61ae6129c80d587ba59a9699708adb9368391d53135c5b9cb93aeb5adab7aa08922a2c5cd6e8390a,
0x32610bb00010843b5597659940804764ee70028a94cd9b96550dc3aa369062a3e7001004c15371ba,
0x789911ac600dcdc6c9b3a1e7528474756ecbb4cb40e338c0b623df8bb0009e20e3c904886ed000cf,
0x11c4da22831ceee0000e03ed59068610c4d04013a11c0620761dc363ba8895ad71505f168a3061c6,
0xbc2518068c002ef9c6731e6f000076b2aef002838f0731b2010ddcaa30530e5d51d0789cecaa3000,
0xbc800a0e3b8f06c804110deef444781e467b41d60e6f1002848f81004c1562036bb9950819aa3054,
0x181dd001e67ac60bc80066847bc41590685046f2bc40095a011de6bbcc00bbc781e66ba1c670dd75,
0x10041a2c100464104000bcef17741305420bb9937740090685908271e047648379b067bc85a789dd,
0x130542067d9311af4002429181311994bc4001204991aee0005f169aa044000040201c0c0342e,
0x60d92120530e1c869dd63b8dbbd50640e303ccf27e2f50027883aed3c904400cf8ba103bcaa7eef5,
0xa104268194118447c18100188604320c1d6604007b667bd42fa369066195082f50028410a8dbd242,
0x119c136d88bd60e509005362e88cef4e9fdbd80041903886f5000f33c9f862000bd447908136042f,
0xda73bd053bdaf400183648389cdd60c23d1244665af7000130819f125c8698350d8eea8d899cdd6,
0x551810942abd28da41c366013081876543511dc8b89c1128319cd810002fa1042bdc1367c49721a6,
0x71c30aedc1bd800a36906626204c151258772035bd00004671a1a6b1747909c2d19daa6e5b715957,
0x9194a204a17a701d4646cef80000f05af6a118110ef70002b0b6410b400bd02f94a840d5c812050,
0x3bed17ece2bd4001e474946fa00048126f812a89918790927063c36be00066d9d136f9000350c98f,
0x20800380aa8667e53efd002308b8ffbf000411003462e88d2abec0036d88bd60ebb504402778b8df,
0x1545e6d0823ccea9e9fbad500344aa8ae7e4a882002fb9e8bb3bcbabf0fdbf5f57f08237e0e86545,
0xbd6fe000aa9f8cf344d66d1b68c865595acbf400a265119dbb92463bd5c76344d149a19627415d55,
0x3fa298ac9648e23bf4003bd2a7eefdbec00bd5c71365819db6becf33a9fbad62b4aafd9600062d8d,
0x402588e5d21346771db636cd1beefd2fcbb7edf82aa1041a32351728cefc23a580027e2a9fb9e4ba,
0x788db149c71ac0033cd654a288ca131f20e256fc3cd6674afb001b46d86b19de274852bd5c71ac00,
0x8cafc5c88f000d425632bf1662a80009288918719627a3bc6b2ecbabee7e8a4812aa139e49c5da0e,
0x8bdb60a4d1919262a9fb7f4e03888185e7e418bf8c8aa000912ea292a8009ea0e3bd062aa332f48f,
0x8ca215c86b00106b44bd0012323ab58b617351068c8ba000aabf123ad62b2a8004ec97259725c62b,
0xbea701504c728dc0dc8216878176fe1ada1135c736ef5748676cc8f400aa3bd657edf8380e22e8bd,
0x19c5578082000dbbd6397485b19c8f6cd002a8ef4a9657ee7e380e2358bd8c882002f8720350d8ee,
0xbb85e0ca701d0646cc6b000350d8eebea701504a131ca372fe28c18209c7135a109288178716d9b4,
0x3c1671ef668981134820002fbde41a1813054208ec430fe847026e08ef91ac827218f1204a09288,
0x758792a8000b46ba369023c13055870d5c81204970482208009040f0599823c0004c150818761830,
0x179f46dc286519a12d71000d498db91285d16dc37b04d4a8001d06491cd400187bd8320c01115a71,
0x801482d20f8c0c8604007e1fd4c97600048125c12a82c5c4d44aa6371c4a0c1c45c4009c67204457,
0x7ed762a56d0022b8bd5f498c19f4802a4ac82598002795b0a92a17658d812f9268ca2b5bd810027d,
0x57d269f4ce3563258c00ad6b6aa2b77d0009e9fb7f4a84ea7e2815285981001813f96d338cd66163,
0x7b1c2650520a197a1c220e95476a4b155630015415deb58ceb589f4550005b47c54e4d3798158df4,
0xa0225b5630005265c2261428984575b44d551eb73c5c8ac00a0e3a154319356d001c3a044d15063,
0x94052199ec19800352636e45d16dbe58d63002bd8e2bfb0ac0b062b001631322b7b0471344e669a8,
0x58e71044577cc66179b76e6a9a3eaa372abab2adabaaf9eab0198009c9d511c53155da0c6980ea45,
0xfc769b9f30bd861980f0a0330d2977219a121630028da418603c16a12595c5c80d43b61dc70b22b,
0x90c545c4007218f120229c98d0cc327517100163165ba1d9b905ad4618430be6e58c00a0db86d843,
0xa284d166837cc000d0357567215447a0dda10c540c5c69003a0be50198767b00061a3b5c4340da72,
0x5c4167b1c812049142720cdd40c9f3129ea9602fa1076181d70ddd9954595c40070dc213658001c6,
0x58c6b001c812049142899b8321d8779c8337cc4a67dea13460671d70803776655165d70002b58c5e,
0xa358661c0f058350caf4720771204999a720a0336a6587cc4c1ac000bdd70d03594455754731786b,
0x11d116a8001de72754481b06aa0de10fd710028da41e31dde4121c8784341a9d558c00168575c46b,
0x338a89e4fa0027a7ed0b2a29b83d4475c000d0353b8365c66e2084210c50146d4b563c6a83717a72,
0x628321ac00bbdb17503237640128454499f7a9ca180dc6c0fa4bd347e8fa001d73e8ef7d0ed9f600,
0xc84ab01c6b06c5b0ec43e8001ad630bdaa72048124509b8761dd71790330fd10b52d53e82d0823f,
0x7e1fd428908b5aa000ec3b5fd9f6003e50e2ba358a0da512106a800491277d1270003faf23d67ebe,
0x83a2e5090e0011746df57ed2c7b00067ee61359064c2075c009c67258c772a963001aaad5f44a27a,
0x6a58e371d71292712e740e9c67b10e9e9f87f50a240edad62d438004a12c3e5f43b67d43a285113f,
0x638aa0004a9cc77a21e50a44b6a5d7001a075c25438002aae5439d61b06a760aa0005a1de660a425,
0x134290959c63820b919043800a408f704130542c0c8303758603c1658cd42aa59b95d76810e0a425,
0x1cdd87cc000a42563d9005882081a96884b136831b073756741d2e575c009063e059630001367da0,
0xaa0bdc00c83058c130542c4384a8f9f3a2029095d7638372a8009ba701d079191bd8f8001dc6e,
0x8a11b2a11d7e5fa4d4c14e2278dd78760000c83161ee20bc248fe61002bb705d7000741e4646f5bd,
0xfc4d23da20801e645a90c0ddb96da82e556e80f9345d1b06a7aa4e762a615e5a89945511479e6e3,
0x19f0fc4d656e4081909c00009424a284a67c4d68ae4082551d8631a5e682c00b88250928a1299f,
0xdc387023e8fd907cc30081a21344ea0edc9d6e5688000febba40fa8f4332a9630008f58e900bc8f,
0xc0dd2a8dc0cdc61344ea0da9966f41645a9ccaa001f3b7273b96757945a998286a5ec6a9a90002f,
0x3d8678c007cc76a22660cc5a719e5139aa0026278c5a6a4009c6736f5a20018f03c16689878ac32,
0x8f82f6180f05811989e3000aa09659689aa78e3e0582f618aa000310f9c196400689aaa12620442f,
0x129272aa62689aa0bdc00ca3d9184d0cdc52a80061d860c80f8adaa001a278daa68800096e298800,
0x582463daa002711ada2001a06884a58c004382fa41aa43800700329863d9184d0cdc54380043963,
0xbd868ac0f58c0078dbd7628a82c4a63e7003dd800271791a216830a25e3002840bd2a9c5a96a400,
0x58c007e27a2c0b5412218c57443800720482a90e58c3fa42d467c2f12a402a80058daa6a5f3761c0,
0xbf174001045c20e5c0000902968591080dc0def0942f51b17119ddf181b22850e3bcf3bf0c44120e,
0x211f480d64330005c1747edf89e8e038931400cc3aab585e2d51d70002fc8856433231330003bcf3,
0x1b06a6cddf5c07c56ccc410fd5ca7a3bcf37d1f57d925380845aa3486a32274cc00174331fb3a8e0,
0x58c001205490e3e1dd633319172818bc1ad0806066de212d5b000dc0def595171080236f5a193275,
0x21491868d35ba2f5c4001f11bae2139e5316013f26a3659db61b0676d1ae28570001917281e12d9b,
0x4c5803fc9a8d9675c020078a4941b41b1700019b5c04a0a6435c0008394551279b8ce08647fb85fa,
0x214005c1b37786c129b290c23bbca32860e510ca9e6e3382e18688521400181711f11bae2139e5f5,
0x1a1082ef9406c19ddf181b22850e43800410fd9e8ef3cc8568420bbe501b06777c606c8c42860e,
0x1de727956337037215747ee7a380e24010e46df85c6e38c2173aab521400b45445c4007d2fc3a970,
0x438002a8340d587a263d0bcee0d83f135c08fdc505a861e85a17d5b91824214829b9e06e06721400,
0x58c000e563372f558c00729dc15c706e28719c4f781630007a17c79b29b86e81906067645d2372f5,
0x16b528610c3f7026e4396316dd10e571729dc15c707828713d63000dcbd57100163744671a5b8,
0x760a55c5c1610e409428698a50010640e795c0e2596325f96f5ee1f760000b1835c4c511845725a9,
0x11d112940060d717719215c711c0286c5d80027119c7494e736a63d9484911878175ab1555555de8,
0x4c2c11e537185914dee1c0626c65b0a02269865000398f0a5046527602c94c591d07572e72b2171,
0x44799add219c6800163a104210ed58ee83294650467119c74748650025274467194689c6857bec8,
0x9cda9294001a252744671a45b9ae6d6ac4915ecb6dc370a2549084771853119f16586f09a531bc00,
0x9068560c4210c6f0e5716482890847121db98254724a5044799ae7319c465d46500252761dc1ca53,
0x294009c6861e4781740f059aba1056758650e451a1ca50028d23c1305466198000d8650501503a84,
0x8c4a634e0f28400310ca5d1f82c0b58c50e000a51e85fb285a03ad56e0430fdc09b90e19dc77804d,
0x7f4e0389004993aad67e8614f6a4008427883952281324122a888b4438002850e9e20e2c0b541277,
0x515cb86500412185d0e27eca1000fe5b1cb001a93bd747d104318c857e138d15230e7e6a4007ee7a,
0x8644634540b23e0640028644152438f81906400091a1078a1634a30663e94455555b46a47c4590e,
0x49149a1a1c2033000a2254120540b65617c5a330a1000829b8a59bc4914a871a4707801965c24,
0xb074954a10001604814b5241a18430fdc03717171c4d064771d8a1090cc2142b0b2509546b1d019,
0x6610e001fb2a55c6050e002861dc762842d0823f65449148ccbb274096d733000a1e501486c215d5,
0x7ac4a170001245265e871dae59c4641d1bd1a5b30b1eb72e45b5d9a438ef5d1f4318c857e32338ff,
0x1d2e53300010c3f135c0a10dc5c4cc03d950810e2142c68ad7900d91d2de1e464941b39d869171e6,
0x110528f0820807343a7411d9365442330001da7119c7818dbb438000ac2c8f051702845c473688a1,
0x54cc71d71aedc1700471204210ed5a0e8064c5915420b5a3c6102939025698cc0005cb56833323d,
0x5d1f45050449a0e1f1177d9a9001fb604a96f4000982ab9e421104779da900076b966b1d10e00013,
0x63193001dd64c25076db64c008f2871e0631a50e949a994e45b244665a57089586301f64dbd3bcf3,
0x410fd83894325469e4e08661a578fd001a90b48209d0e9b0741ce759d04714da764c448f59c07c1d,
0x372759b0531b1a7069b50718a3f5705d0af7ee7a380e2400cbb46178c2b53a99c000c932e3332c00,
0x335f48bd257480018c691d9e66a400909ddbcc44440791e05d8f59ca1dba0dc1b6499c0002764837,
0x4955f5827c8c8973617b8c237234af00171b6ca73f5705d0af9e8cb4021783d3d29c007ee793bcff,
0x29e820764d6d4db2f5cb2bcef7d12557d609f1f98c8d83217b8de302341a0027a7e1004c21751a2c,
0x9d07332c0020a521bca529c006702864837371a9a1e6c1d0671b0739d6f29d05369c1a748e0388a8,
0x48139068523c0f10843a34511402f0d98329d9c0682811d920dccb1a50e1d9719add31d01a0026c,
0x234af002db6302564c003324123d83108dc5c5935c000144528fd0e00069438765c66b74c743f400,
0x24a2f85e1825d4657a1a2480074825380e22a1b52f5cb2bcef7d12557d609f1f98c8d83217b8de30,
0x5ecd28ca10594947d23021c870010633e105a80024a325a9698dd805f1788a93d86a19578920016f,
0x401303493d596325f88880e0257888001252222a220007d22f4953d0013d546178614657a1c34800,
0x494923bd659e9f88c8972417e8a887002b57d0ef5927a8b10051a172c4002ccb18ccd78dd679e9f8,
0x801d9048f60c27108dc69d9336caf776f36f0444485d8f5b56d16a9e4e0388872222131e28300b1,
0xa1d8908087000871e0631a4fdbcdbb60c1f0823c21c0032e879b0471207419c6c1ce7514d7099d89,
0xb2a876ae6b1546775ad00e487002418ec15248009c6850563b09c28bbef3220000dc879c6851d8cc,
0xa41895aef220001504ca219b078af0000f05828a3088002d4b550e21ea32209209c28bcc791e05d,
0x1de56a205d1695ba32ec3000003c16a30b3000880de871a476b96675c4b1001ca64488a18772be43,
0xdc5c30000be8b1080c031c0f059952c400a19a166c761dc24096d7b66740dcc7000b3a1a3968476,
0x28631c829ba84091a1079910de87064781a5d131c0031c760808831c00222870dc88000160a2a3,
0x6e888000b11d877222729582017c5a8e5a156d95bb088000c703c1630195a11c6080b115271750c0,
0x1dc17a1163634b10008561c49148363b8c02ce86220829ba3ebe854a22446685e1c437645dc06078,
0xb103c1666a84152d70d8312ce71352657b4692c4001da5a9968f2cc00a19860d8ee90c54a219a,
0xbad063360f8d4a62a0b47d4c7002b58b4d200271350d9302876e83916e6731c001e06373e471ccc0,
0xb203755997b668fa88dbb3cd7000c7bbc761dedea1e72b20d465cd936c39962d937293a50d23ad26,
0x9c50e1a5a999ed90dc5c17000a1e5a0dd0e1d0589390e000d96e83916e6743800bbc761dedea1e5a,
0x2ce8796ac81305765e58938220e46c92c5c00271350c06ea6516c54131c4bc84931c00b5cc73b8d7,
0x35c0065c24364dbb3678b4932334ce8aa0f2d0a62a1f52cc0003c160a195170360c5ca31eef1d877,
0x8c20c3d8b4299f94380035d06521088a27985a7d3d8864e9fa35c009e20f4c8a69f5f6354b42ca34,
0x1b0b305ca2634db35cc843a784c8f69f5528407e839764de294049f874e238dfc170004194842228,
0x65c497166f294240005ca19861d8770d8eea1e430dc5472a72794af1305755a8f1699b939bab2276,
0x370e6d9a84791d276938722c40090ee0150a2000a59bc5c000b117066a10363b8160916363417,
0x3b85c2880f05e8690d8d1d87715039956769c87928800288160a2d7b7a712c4ccb65db956501d0a2,
0x479f835c009e2a74c4b047e288860e258d7000dba488c23000b5dc4b7ad99c43a350c0954b100036,
0x7d8b7896244d90e000d7426103114726a0d854a647ae12dcb0888d700279380d751d45b8e3386d35,
0x7d8b7001125314ba78938969c47d3d4960359093002274daa08951f53a19448008560d52d47322a5,
0x8b16e5f17a87a20564e0810d7001cb2324b35c7c470a4439099e4e0210b724d475161b2dc002dcb0,
0x810a2002711ae8e36cf53e1fa1ac00350c06ea5016c6c1cded77c57559552dceb3e2b57d27e59109,
0x180481506b350c06e85b7b5df1dc5755a4e1b1552dceb3e2b57d27e591098b16e5f17a87a20564e0,
0x5b85d16ded77d7c15d56769555ea1e88159382042dc00288666180f05828654b10c4de7284ba05c4,
0x8c2333d10e000ee3ac6661ab57d00f0588a224b18b031379ca1ae7e12cd430109652816e84815060,
0x414a4000c451e0d854e52c0009e4e0438934c4b08a22141493002784708424d128554b24c0031147,
0x619ca1ac0f0584b350c0656816e8601745b72ded77c7715e54231da6155524d092c210470a48560d,
0xd85c064006504b7283a964b03301906400199862c4162c00012054292d790c16290000d83137866,
0x903a7aae2190223658d03c5c0005d1e5ba090000d4880ac2c092e9148a22dca4a201903e8661877,
0x9ba84090169bd8f0c0320898d220007ce72092c80c0321705c0007809024001f3a21aa9004a6a4a1,
0x541972048124850ac2c221f3172889c9c56a8240c0329018a129a97a8a1192e4366e203eda06400,
0xd9cab30c070e6512c8500240b303a954c0330ee288000d4300c9c8364482140010c3f1348f70013,
0xa3450720350dac99b68a1cecc9d83711e556a4850008f70013056831cc7421676b2047721c528831,
0x2900072ad914dc3650d93b83921d8a2cca400036a35c323dc004c150c4d4301ca9944c2880021442,
0x29076b95d30e4a4001ba968a40dcdc0e98774c2255adb36e93a50d23ad2657d60bacce9f4a92b209,
0xb3dd3558b1000691dae56a4fd74e6b11c391ce888f028055922c00023dc090013056838f06c1d067,
0x7041511c53a0e3c6a6e48e86c1cc67b6dba0a2ce340e641a792c4002c1baa1e5a16c37b2edb36c39,
0x11052721970d4a229042a34ee068b11d26b1da8796837a3c850028a2c4b1000870681a000222c583,
0x6f4f35d0ef411f44995f580919e6097d4ce334838aa082f070000a92a213801522467e2440021449,
0x14450720350d8ee94c74b26839ac440559760c6f089d8632d80a01f0dcdc916871a4706bdb756156,
0x214373323c146e924400b65112140019a6e94cee10851140758f2720dc47444830002421466a12f6,
0x7204814272a11f31ac000d4830da908acde1ac6b000831dc76bbe72b20472468da41f290083000ee,
0x726601bc0004c2c21ef6294681a0009c68504c150b1870d8ee06811bd811000709c68504c15a0c6b,
0x68266a1960a84490ac911cb0a1c37726600980029c6f098a56a1960a84490a6d11c6779c63a1c37,
0xbcc78b42540e4510028d23c130542c61c44000ee0686823d831085114026098000b4820681a0006f,
0x272281c0001a1061be7a4d5377fe284849c84c6f0014b53633855354e5217f46f0020e8414d1a000,
0x6444f0dccc7185375cdb3706f2047052d4d20cd28a5264ddfd21c004d5397f4830027a83a134d506,
0x13ccb21c000542ca0e3d12451081cc6243733051000651cc87bceef9c6fa19c5114400094286a1a6,
0x19ed0290001cc779aca20002d20827648375c4fd6241d68c8771853116420942a65a3d1249100047,
0x5c47419ede74ca40024229047725a90de54290000942869ca50024211da9951b10dec70e6cb164c5,
0x6a5c6a5851000250a02a64a830dd713f47419c87719d3116ca65ac829400290280a8a564a8312049,
0xbc054132f1290008065129000081cc6257124400b52d524851a148f60c4224465288a42964211c53,
0x9584714c5a8e4395c4e49d59178861061ad18400194771da889504714c39718a50000f05a84244a4,
0x1c14b534d28a5264ddfd29c002082062416a1a391dc7611c4f9d0a4002ee2928629482080771da88,
0x29c00a1d971d80fa18a4000610a5910dd71370a4194a7a1c769c6fa1a5d31840013dc67146f20483,
0x35a0f298b06c9cb2c5fb7d4ef2d22f2c000380e285cb1002a4a94e0389f72f4bf8c8b00025f77c57,
0x884c4318956ca328a15f4a5f42c0002d0b28c8c635a7e8353a29ae18008e485fe2cc0083a10400da,
0x1069e4e02de302d0b2801f98c9262357bad67f2dc00310c6251b28c9cb5a55f9fcb7000b0418b3,
0x19c6c29c607a4b01fc812b8b783a0f400c82f0fe2c5fb3bdf48b9262d20029c009e6a72c5b25b0bc,
0x7dcb0001fb3bdf4498b07d6fc298c883cb0000b423a2f7f0da48610800ae2c000a1a391dc7675250,
0x9f87f8621940086000a6219f7218009e20e400b0380e22c4bdad53e49a7d204b3840da83e2a298c3,
0x380e2218b42cc7f204ae801f94988d7d2023bc8600221318c8250958ca282fd3921a144867d4f952,
0x7dca700218865002b80048d2d2c9f48c8ef318d68087f4660d29c00719c5124a429c16624b041a79,
0x2c0a683cc88ba303bcfe7ecb12c0009ddf54ecb12c00041a79380e229e21318944ee322fcae1fd19,
0x4a56f8bcb3001234b5f43bdfb7e0e08095e80cb5591b22c00029e0e400b048eb57d0b13bdfb29c00,
0x4651346a0ebf09650e1b21800380e22f6214ed432b919579f730cbf8c89835a288421c34cca675b2,
0x8e41629c0011c54718a30008629d8905a861d9d4a1e5019c6c9245fbbca32c0b39e5fb7d4fe418ef,
0x59e5c6d86c25c00400978bc97002797edf53f9063bd1944d1a83afc2594386c82000821946500189,
0x17db36c86c08c00208e0388bd8853b50cae1fd197dcc32fe32261728a2494a45f5f8979ea1320205,
0x6e023000250a4860818929c1608e86674771da729d09748d2e7d0d23bd407edf8380e22e96659649
]

private def ch_0_1 : List Nat := [
0x44260440071c5110c3f23dc004c150b0db185ca0dd71370a319423a20771ce71a1a510585d1e091,
0x7f41d00171331830a4000801d68c2600184950763f67108c000686b06800110363b823066d4b5492,
0x9541f1d283074000b4270742621dc614e4232c1fa0e3dbe86c1bdb5205cb1c08352d4d8b62949937,
0x144009e9815e5218427e854952713a8888e2d1fe144001d067955d31d8260028560cdb370fd07654,
0x36cdc74862380e22a0bd145c5a244208a5b07400119e1572e1144ef7d1264967c800c8486217f88e,
0xb52d52481a71c65288296281d04c15082838f0231b01e09a717be951daca11e557185914dcd699ee,
0x7ee7a380e22f6332597d886322c829001f457d2320afc380e2318bd8c8290006e1ca5f9702208c00,
0x8c00380e22a0a92f4518c143318ae8c87f4656b7dc51000b42ca007e6322417d8cc51000293bd29,
0x801e09824946501d86d18c69a19e86cdd399c1672e401304a08e760a4a4146797ecff334ce3bd98,
0x54db3717128c51080239c5d40740008c26a2244940771b4631a5e86ce670a4230018a62c1614400,
0x2481a71c651deef9cac811c850a40010e6e1de72b5c5405a4308c000dc1d10c3f0648f701c719413,
0x3d8f0819f458062000538e828959b134156419089e628388f63c2067d160184009c68508023b52d5,
0x9f62c498720025a77c4f1c000188ff41a78838b13d94d7edfc4dce38a61d27c6f00279b48e242228,
0x1c800185e9a2060079918e870558621bcff4187e9e0b1840f6279527f11e38da82f61d661165f164,
0x5d6f21844600015082830907419c6cb228ab5acc0e44674c766e9cb1c87c36ce6705c09e4ff41920,
0xb52d524ad9069c7194a21c88f60d9236c270a024a22c811da9951b198039b2c55165c9718676e846,
0x1b06a7687015c61001e91807015d56768621bd553fd061fa782c6103d95253dfc38cbd87d1618400,
0x942551d0610003928e76184610000f05e436744c188001868f1925a95c4b18400a29ba1305b72c61,
0xe4726e9d316c2900074191da95c581c8001b4637a06f0025095474188001dc76296c80799118861,
0x62954151d08f9ac43118000a44610c3f0648f701ca71c6504c15080db09061a180f05ad91bc62,
0x9c00b5092288610b427a8c2700062950150a19218400066d42481a06800a18161183971c191ac46,
0x1da861bc16b64270001906ad50680071c650e42710c8f72813054620b6c66468690c77150af9d04f,
0x9c9f2074000d8ee074291441a71c6509e71a14231dc13056d4b54929ca83b1ad99a448a641a00027,
0x8a10608e88b7828499a6088ce9727d15d219682300047495c58d52627a102052280023002711d877,
0x498277f67d548ce8a5b04dc5797c2900080484ac65e092a427001c3a0ed91306c37293a50d29eceb,
0x2f9268c8c65ee219fd2d18400418cd33a7883e7d298a8309f58208d0d80037293a522d9ee2857d60,
0x418cd0da0f205162b0a929a10825f553d604b67f0a4009e632380a9354619f4610016557df419400,
0x72c290a4001adc70e4db08c2300019b5dc7a22de0e4db0a0510a5cab6470708575584f7699755461,
0xb206019423066d771e880e4db144293acf57d278229087e8d21f881a4df872ad94d5c265e9d08c00,
0x4221d0d8003e02308c000646b0a40036cf57e82300240074d430024955ba16c23119d3074001ddcf,
0x73a671944713e3266a653556f131c4125972a0a985a7d361264e9f49f9fa5914d3da0484cd25647d,
0x13d95708c62329188676298ea3ca0c7d1fa4848b86e2752c4600036942871cc4b13ec8bc83600039,
0x5bdda5557b861591183911dc21304b994360004713e76995972a67d4993a7d20459047002879504b,
0x7431379ca0a5c736e9208e79380369c68e04400350c0091ba16d6c0d87773ec8180651c23215cd5,
0x8127826c8b86df84781d0026565c5308a8892c28068000441aa369023dc004c156198703c160ae84,
0x2662c07400075098414551c9986e1c478e8865fb5329c074009e6323a17b31a213a9f49fd642362c,
0xbc84808c001ddcfb20601947015dda1b1550685212c4fa5e7670d95074df381f59e4ea425f484164,
0x7d6797f10923a0d8562425436002879944cb99da0686c0680008e65131c3134c708c001484b13dc4,
0x424936164b0a01a0021551d4b43046871fc3a0460025435c2811c004c535890460011537ce0a7aa0,
0x73ddf1801d000231ddcfb20601c0570685212c4fa5dc470d9514e8a0c4de7681d1b1554703611c46,
0x13a680d9c90e9ed1dedeb201d07400151c4b7a76129eb1b83a000310ea550d8007266a151ed1dc57,
0xba1327fe7d8a82730427002798cce84290c868610024b7686c14c001205465c226156d0a04600052,
0x14e593724d54c27205763e46133aea9f53209c009e46138061001bd3e4279e46138027000cd33aea,
0xa1535b44d09ceb3deb58b16e5f10c5ce1d3495a564f982827001cb09c27001cf91c731840019554,
0x96997089850a05315c237ae3a1346e0003137036a2a55929d39604c1281d65e5a0895611985936de,
0x1bc48125277106f0006e1484e4a5df9a1eb70cf45f0575583a76a8a5557a37a1e7dd5937e041bc00,
0xa5ede655c31528a378471bdcb068110001d96a651b8461244a7101d000eb3deb57d22c2296e430d2,
0xa3690111c723c130558661c0f0582b8ac66688d4300246e85b1846019427074231dec81b8521384b,
0x9941a00001008030100501807020090280b0300dac6b20bab910041aeab3ad28b040340d4110bc3b,
0x9c003c0f67d27848d415123008c009601a1281a002717501d0001a19c6916db8068009a1ce13863,
0x4ae1d09ce3335fc83ca808c0048cec09d4a334ce512108d0814756f5ee1f7f0e30d0008ca338c098,
0x7a86318065795d015d565545336c234912f7d2783c10834823000230d2b57d0d2591084062c9e17c,
0xd40036c340d00057d233b027336348d57d09c00ad5f4348f1421017e9ff4ace37de1744c340004c,
0xa2a650c8de3c4637fdea38d280d035441ec6695db882814c220d0007e92b7dd1844e7a85c9651221,
0x2e209c226d427002b57d0d2404340d000130457a99418c60b8828795ba7402208c570c24b08c00,
0x504350022e8bd4143e100d4006881d0c034000241d06708e6518deab12c3b06c00d02766abcaf827,
0x1b0370cdcab14340907419c23a2a65378637a92709cf07d1233b03545d1b7d423000354093f84230,
0x6a81eb682203eddb6e4e15e5a89947512288c8fb3567d0d4000cc5c09c001344eb52d524a838f06b,
0x1444a7a9a9191ba9545b1943799dca11417652e26a81e0d422936dba9a4e05c0003c1763417002e2,
0x7ccdd0ca72351a995436432e2348b92e0f4801f6298190002f700887cc2309dc50d03037432091c6,
0xe8dd08e7d3eced34ab57d10c5922c09c00338d58c8230012449eb57d1c396194224338b06671019,
0x711f30c272285a909c000a6400cc4a960290003c688244a8d4a2ae5129ba70e58a06e416c650cee2,
0x9c19064001344e8f1c30f04a68a8a350350002712a8a718d40ce719c8661dc27002586503309c66,
0x54aa0ac2c05e906180f05a2b0643209c244a8d4069f30cec805c009c4340cc66b7827000290d595,
0x1008030100501807020090280b0300dac6b20bab910041aeab3ad28b04011720481245023c13,
0x9f9380c80041d0d8420f528a89e42900268714671a43c94027000669d9f3068009c41d0cc66b7819,
0x9f90f8aa3435434000230a4324f14a3367e3f27c3a4e187029002798c8a92a17b9f6163090f36237,
0x181ba7945b195d008c57559da55432528cd9f9383f22a9f0c22a2080c800491272e4b87d2815948a,
0x8b0998ca21318350027c8d0a631a0d0d0000c4de7284f66ae2088340ca5e9946d0c800129c3a0463,
0x48cb44b67d7d1f9309643da378b0d253c9b840360003552a792a4a885835002100d0ec2d2b57d164,
0x5921c81d590e80008c361fc814767d9e4c2336162b4a6821f54b43600035334d83216c9e6302a4a8,
0x118002a4a88003b00036639bf6c0dca4e94555568a0d24f14a580ec48e298d538274c8822314511d,
0x1655097ad634a120e23a47935845fd534819f84c0019f10c3f118307002f61a3803c47001878fc2f,
0x642e20dc4e000b82e6348a8d5134000c03daed902e0222e59d0ec0f0a238a002f70043526838f055,
0x7cc6c5e9e9588637417c138b8088b99783b140527243e0dc6214c001144f968520015555a2014000,
0x1410b37211140007284f9945215dda5e8501400018a870c44f7285400043a3549b5683b246774668,
0x14dc0a102736df37a96219063595ba16dd05f054142e237294a4cd2140002e0222e44d6743b2740f,
0x98c6c09c0018c697384c0012449eb57d08922a2c11c2b0b04c074241402f0f10da05905944d0ac00,
0x2f0f28da41866400f0962b0c0db07446090d408827131ba18a879405b0c4de13dce724650a65e,
0x2051d84dfb535424dd2c88c50000cd3216c8ca798c17b450a848cb47e67f234360003270d8a0d829,
0x450a92a216334365b2321456f5ed0f8621c5645c002793369a528354627e145f53c5237d0530007e,
0xa29d3619ce0784a03c65181c30e81e001ca13e6512845675ea7940f1946008dd015dda5542914053,
0x7940f194605b8230a5d0140535f057558a92a1da859555e8368785138d0f8561026c290003e0dd8a,
0x70284714db7cc540a4d4192c91d0377a83f769ca12de516029001ba16c1e7285c13e6512845675ea,
0xa1ed613c387243a000378e8521415514d142a4a8858cd0d96c8c8515bd7b43e18840e3422150d800,
0x4508448d2c4623780d680a4002a0e129a798313cb4c942561b144003350f3227e8c0f148df414000,
0xa0676ea68745f31b1ea9786508c3a0dc368e87b1f0db39e7d608c214616334d8322329e6308317b,
0x642e21380f0fa8da404461cd48ae53a7c246e8db0785b0780009424a24220a44210e8d676d5a0ec9,
0x1280f702409783837874729da161ac140295fd795de3289d5f4a1f4078009f96b3f0340a4000a58f,
0x1f881476137ed4d52d374d6290a4000741e1e0631a44ca26687444e0b1f31d86d089eaa19d06c842,
0x1781e000671966708c5793c290d4cd43e799f8a93c67d7d0ed08c000d47c858a81467947a9a0d400,
0x78300f6bb7019010843a342511ed524a838f02260a800a05955455979b5b5a5b0e23a13c239c5ef,
0x765ca0dc29002906198703c308ac27001aa0ac1e0b447108460c2bbaf5c0afc2fb02c2b042300027,
0xd93f8b9422567a854ab0600089e21508360010f408cf346274a1f48bcec0d4007ce5d7946c1a84b,
0x1084a7003036cfa11a8971416a198f1685f1e821694298f83837991728186ac359fa102ecf17d123,
0x4c158f5aa10c460a400061d7bb830060000cc189048f6900f0584360c308f5890701800013055a0,
0x886ed40c3d001fb9e91d401041a2308b899592310e8007a5de15836001374d67e88d1d40edf0d400,
0xd9e9181d919c3a8389a326136b9570d400401048ba315903a0006c1a9d90d800114350d83a0d400,
0xc0dba24299068523c0f058281e4781084364a3d0e0373702a07e53a298a7cccb6203d529490d5a3,
0x9004a08000060350cc200c0299048f058436263d07c18001c010ed4b5583608130541e08020001d7,
0x128320001663c21675a5128210028da408f700130542c0c186221c50740f059f3350240681e0c994,
0x7141d0c80f0d6400e1ca13d9a9903f1d86db25f00d4001299467845089ca640370d40063c22675a5,
0x1543a001d19a1f313dea990630f4000b01d09067746687cc4f7aa6418c3a0008f7028404c2c0c1f3,
0x60c6708830640377258e0f41b0901b0019e65022aed900c037724450ea851d0670f45d1e2ca6adf0,
0x10c67a0c3500241a148f03c280904360d92a0c300e03719dd1098260003510843b56830e813a15a4,
0x26d19dd1921f3181ea0e8000a81f0a18a6483807c0006c4e0942604c1e75c3007424b21f3a11d1,
0xd4000d41503a41a148f60c4210c30b241f691990881c0e85d1e2ca6ae6b154677c1d31143872435,
0x3c160822b0f0306401d088d40904c06a500799412a5e98c6c078000bc180b43505812050219042c,
0xa11d110c67a0c1d0028da408f04c156180f05a2b650300adc4080000d68da408f04c1509d860b42c,
0x705c010ed560c1308c1d0001d9048f0a04364a3d0dc2d640260941d000130a42b0b42c07424b21f3,
0x4821905a00b012000230c01b8f63f10c1b0002d06c1b002bb70043b559460c1308c006a81d0c2bb,
0x48140540e9068523d8307c430c1a4071890b4220e85d1e2ca6ae6b154677a1d05880e0001d06c16,
0x140601c080240a02c0c036b1ac82eae440106baaceb4a2c10045c81204905dc70792449df40802f,
0x7267e4d51e2827a05800051aa0500090a46a20130542c0b5f308590a10221099e048000040200c04,
0x2e0b94cd34136b50ee2c2755034a1205816002719cade178756e41c002c918a53b586d06c000c4de,
0x19c1bb2031379f393dc96e5be1c44f79ded194160754a3367e0d0f1585f4058009e6912a01d00124,
0x6401b09416000130a42d0b1900c80f0a01c7cc66a1016058009da720901c0004210e838f01c092c9,
0x705d1e02d32c36061b549133ad5f48b0ef541f8348b60480005a41a148f0a04210e8d64a3d0e02d,
0xa2c10045c81204905dc7038330e5d70c0db04814058150aa41a148f0a043a3592b2438372537ce76,
0x558661c0f0b4190901a004000040200c040140601c080240a02c0c036b1ac82eae440106baaceb4,
0x240a02c0c036b1ac82eae440106baaceb4a2c10045c81204905dc70383375c300482fa344423c13,
0x40200c040140601c08
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 826 74 0x29a5ba4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c920000d912400032c490000000000000000000000000005c96d4a80000352bfe340000000001001fffff800300000001c6051c80200ac01c6c60ce44000001ffe20010000040008001001bff9fe0800d1e6001ffea8005562001fff87b73c01ff0001ddbf0801c00000e0554400c000001008abff2fc00117a7bc01fb0000db9de0014a000027273e42cd10000060620020f70000000250004c03f018059d3f1d1cc0014011d3d5f3cc000c080d095c0ce300c0c0d0d4f30c000c000d294f3cc00000800294514f300bf913edec000000bf094dcf500000092005c18c003100015ee788020000010403ab8200000018490001fc01ffdbf9ebeafc000906438e1d28ba0106430e1d2829c9faf58a012bfffff
      ((Nat.shiftLeft 1 34, 0) :: (Nat.shiftLeft 1 18, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x9de789765c96e589681404a08048000040d03a769de789765c96e58966580000402c0c97e5d97a5d,
0x44135a65e00064145b86766298659000090280b9926599a6790a6805000004070200d03a760e43a,
0xf83f996660b82f656670019e88030992660016c5a81a99400094195856906a64001939642f97c00,
0x15a79002376484b1645f0f18387a65192669a000414d78dd9212c5917c3c5fe6360e6097a1e1925f,
0x9e81e99800685a3191a30016106a0911e5118c5f885a31927a000300c594118499459018c426d632,
0x77dc437a7b000e13926d7da7a0026868c4b1645f5fd839461e0ec461905163d9499a560d0315b02a,
0x758fd3e9ed7b400384e49ea6d9be719c8e4000f73ee7b9ec003a5117067c002427e5fb36ce53d0fd,
0x194648867d0005b16a219ec007b4e93a1c17b4000956c5b41e09c4657594391ed3a4e87067a0027b,
0x9ea7d65046126518316d18c5f0aa550c2796404282654158688a98d0641a5767900031391ed9ed9f,
0x6c9a70003d11a518319018c2a10a099e63e8344d1902761a7f0003e9e6790003b0f20b9f80063c34,
0xa04003a4e8704e80011c925c3358853a1eea00003ecfa758fa0027f69c641699f9fc00879a717c54,
0x7bdd8254967f1eea04255b2655a82732a2018c5f905b2514547e5823dd3c76e8100212954c118e20,
0x4f2129568018e204f0000956c5b6655a827464b5881fc18c5f905b21514e609f94f0e57193c00131,
0x3a13c0f4469e6518323e834630a84d190236196409d3c001a71905a8f9080f83f126817ed1c70c85,
0x6456b10c1b8267a0003d9e67a8f99110c441944d1924118184089705742a07a0a9e4006527f0c0fa,
0x619b20002e360344f0313927d7b4259e67a088275b03e8f84d191848785417db24f0005741e9943e,
0x6427b0c13c000421122a8c8568a8006e9a712c5917e6360d7f9666069c000f83f656790006513464,
0x11a515bc6317c196862a169b8684000b53c59c24095b29e63e0cd9469c3d119959456f18c198a9b8,
0xba6668c3e17e3e878646840059e7909025685b2684000bc3268d9417c46945a70023e0bc3365594,
0x88c561a19b391ed684009f98f4f1a18dc4b1645f98e1e60d7f9825f0fa680b82f9e53c0003d69da1,
0x67c2d100300d60a650290aa231586866ce47b5a7002376e82d0fc409e60a6502e360290a83167c35,
0xa55b6840099d3c04e5e0ec3c9463d18c5f1905a6843d69d960fa3e5bc2f0a60a4f0000b8d868e3e,
0x5bc41111a169e276c06315868905970c056000519582a5b82783c300c597670571423269c0004413,
0x2248882a6e80068e3e6e82e0f45668c00102796502e0dda368c000bc328f994101a700279655b8,
0x67e61140008f9b85bc2e989a115a610f597648570dd9c1423761c2406e655e844140000942258e37,
0x9725b9625a048148ea530413c0b18f0ec3c8f46416a6369da312c5f60d7f980511403f9e5b60ba62,
0x66dbd15c4c61c5600001008030100501807020090280b0300d03a699a82b9d8390ea779ae789b25d,
0x48d97000b12c9c167c00318c77599c001fb908fd42dd875d3965c0064a19108208bd3c0022714853,
0x704d0400c73ae46801fe428997a4eb0019731d294aa453ba467cd0a225c065c0065e423ad0b70dc2,
0x151bb65c00168561986717d8788a551393b0da5666e351513c35c379f8130a56e57597451152ca45,
0x4203e0fc405b594090250c4eb9481104d6e65e5189c3714853649a2108596d8590006619d878504c,
0x456437092b4990b431d365c00094275b20a1042a5b8eb002276dc5214e569042a110565b42515800,
0x9593c65da74a92690dd74590b431be4f0009090b68d167ed2b4bdd769c0090dc24ad1a7eda300111,
0x431be65c000c4376483d414561986717d99150eb83d614f02a0901b5b5771113c0022261c3613a35,
0x6e22714dbd1844c61dbb0006661c4e9599808c54871b8002148885769c0065da74a92690dd74590b,
0x2558c830109b8648386e00089db7158530c19815d87131bd104448c8560006314a278e80069c30,
0x12a31e45759db3bc9691dd9431bb00056199b8644300da226e0006e0445b4196ec386490565db8,
0x56d5906a2e6ee3d454b2915c171901216477110c8f8009090b3c1fc3f9d675d018f4003c0ec708f0,
0x7252f404857f9d676c978f40042d0c751d34c1d30006617d8790222138410c16d645980645487023,
0x8f52a4a65342d0c96515452008f4006fdbe46e59000f091dd7388fe9b5f794c008f515451d391dc2,
0x56423870e24891471a486fcbe4c0d642a49768793880097d42389f280130249db388009b5f897c00,
0x38a677be49450797d138752484291b714e2000c12f9c699c00759db336660015b5641a508004a59c,
0x6e1070f59235c388fa276dc5338a2266c57388000c19815d879004b1056d0663d8b942998d340653,
0x1456e0e02a900611998e164003882a0916d10451892560c03d646171101b5e86800068145b014400,
0x19a1f1a00063c3b0f0598220e04c59000101656f6867e948641693c6523a1a02509ceb5b43d10592,
0x7db29004a10d793ac000982209e080402a5b15c10c4407e7e1a240134648798417c546cce20006a,
0x6e1b78f8001945b18d9e85c008415d0401b5adb8000e24f15c1a0eb6dc000a82808d654f00006c1c,
0x718ef9f4009e91b2e8b5921c34c1381e5da9e8007ed30328cf921d8488797167a0002209d649a000,
0x46e7a7ecb24564591d012a0004c12f77a7a0019c67e4242a7a9f51b489fb714ca33ca8760a8001c9,
0x679bb2a0230a61c9fa0b150486cca80015c2a2652a00003c10839bb0001962c54870a88b9bb74e7d,
0x836570403b1917097a52128a8002682a06a198686742916a1e2a000951871284312c4c1344e6e45a,
0x8fdd39e9fb46d1a725b700210836570403b120651925e94a1e128668fdb9000300c59185e3e2a210,
0x94275b0eb0020b5b413092086dc006dce47b4e29544894466900eb6c95c0a4eb0013c6dc683e8e8,
0x5fe3e000e47b5ed000eb1945b18c5285e636b66212e6160e603ac003ac4a10dbb6dc3b1225e9560e,
0x4c12e76dfc3dd457e67f0011b465c67f0e5539f99fc0087c4e14d7f9f4001946314a4087c4a139bb,
0x469c6921c939530431f9764f7a0400129bb9f45f9fc1397a080ec410916da00009fa0b121b39fdfb,
0x8265409c669565112280000eb644fa3a1ed4f0688fa808fe817ed309e9db430f7711f9394eb0011b,
0x2a000a004a6ee810ec4897a5583a68094277b56c64443a08009460b1981397a22820410956ca0400,
0x97a528386416a57678668882509d6c3ac002a1b93ae821946314a17945ad7b44812e685fe116ec4a,
0x1b8389b90a41f570e20027b6c99e900666e400128436eceb6dc3b97a0e0a824572653ac00a043b,
0xfb499d63ac0035ded388000fd070f59335ca8650317b59185ceb38a09950131a8666761e168a8,
0x335ee000f33ee45758e932de136c726f9b80027c3adfb908f63d0db7e4e5705c42e0de7b9df334eb,
0x7b8e9705c62e1ee0006b6e1ee380e9705c42d8dc72e7c001fb908f63d0db7e4e5705c42e0de7b9df,
0x908f63d0db7e4e5711c6378c17824935283000e03a66d915c4718f7370de305e0924d4a0800998fb,
0x9e620c26112260651833913a389619f1ee4159364908a0a834a8fb4a1db35a4948d217fe82001fb,
0x295d9714f6258b780a84000210a8285828300209950131a8661a27e9461e1905a15e2098d9d6d5b1,
0x1d96f8f6268db925237e92a3389824d76791e1041405fc980027b5841b2998317dac6a94815182,
0x1681b2945460a84000f33ee4576ce55628409c1e2628517da293daa168a5151822600087a2019285,
0x515aa45c00415934203e81e84911c43d8e9394987e4980027d8781016a0760c1b81c0017da293daa,
0x81c003ee4576dd65615725c9623df27f4885260581c007ee423d8f436df9395c4704de77c957f117,
0x262079f61e0405a5818306e840005f6886481d17380e99b645711c13dcdc3788277df83321a58427,
0x21a58427a2000650481260c8353ca1c009063f1aa86000e438a831a25682a0c8fc4e14c130ec48,
0x7892c0013f370de609e23292c559f26a88853a4b4b000380e99b645711c13dcdc3788277df8331f8,
0xed2c9f61e0405a5818306d3f0005f6886416a8806df845cf33edb8915d6500e53312c911be254db,
0xed9e8780f9799e000641699e6780006c215715600030a1a87390e2a12831ac6e95a0a8304e14c13,
0x3d8f43f5df1ec00910f63d0fd7d9d84e5d77e87b7e5be320c9288a31c1e31c00004c28829aa00251,
0x5214073d350026d9b8ad9c1889c94892dfa2308c001fb320c97c888734a228dcf78d4922dfd22c00,
0x1e9557f535000e51c0dc3787b22c832cc847f88c4d672239fd1ea6f9c48c001f67e8ad4d539621e4,
0x7ecc8324927c886501e7781533098821800500a2749c0205237e940000822cdfe3249b794a272de7,
0x48c009b66e9c094001c4705c6370de528871edfd7f9fb2508c0006e5048c915c4704f7370de1ed35,
0x3787b7ee75320c97c88848cf776d5855e057f549230009d273251e0289bf7014a48dfd7e957249db,
0x394841c0dc3787b7f8c9500f77e939761d525ca2921e8529557f588001d676c9750000230e51c0dc,
0x25682a0c570530701e885616e5082188c2ccb462245711c6370de52d4a1edfd7f95526e0552c00,
0x915c4704f7370de1ed357f86e3249b7187e9b5cb77ca225dd425c001e87e7f6055547e0026d7d9b8,
0x6e50825ce521070370de1edfe3247a3dc8e501fd2b1217207a001b87e87a4e5fd7555528a4a1e800,
0x5760609d1544db9420827f5ff3f4997607a001374a249754c142dc2724822b1c720800078b32d221,
0x9d06e9cdbf250a27808e000f63f5d61edc46f8e57e49275d0b646064207020800370de1ec7b0007a,
0x7c908300813de453948b9c86e251bf784a220400239c62b1dd4ddfd205494864a700a2204003948b,
0x20a447ecdc37a752055d818274a12a6e5fd421217024942cd675dde240ac7707a0001e320c9885b9,
0x6c8469020c0f82a5b5650588b0015d5713c208000c6861e87a0010535e4f2040052c2aa0e088387a,
0x1398322c00a093f5599e1985f6a8812388b3907a1e800652872081c0788b22c008220a0a88e0022e,
0x121b165044988e438a615866060c4b6b1053ac65001aa2382722cd77b6874f21222c00a0d619581b,
0x9c6488c8b0021e60c5a1e8001e86516c631486285e63946200c03b22e099501309c6a1a21e84457,
0x1485788890002176795d1982788899000e222e511e84712d3a13a4f959ee9f0900006619c5f889a2,
0x390900681e584d77b61767a2219890000993889022d0587a851e9936485a09c4b1304e0f8456b1b1,
0x11c480c2129542314965042255fc4b2b0001986717d878898d1383016a35108458ba0b1209900031,
0x14c606021b054eb0025167a1ea147a11c480c06409c4b13255149ac6b43e300000681e2665167a85,
0x3006619ceb0c15c5742708d878704e151b51220b640452400088a6888c4d190eb904481260d3ac00,
0x97ceb0018061453151b12b0006516408c20a149919867094eb5b0300f84364499000139f890650ac,
0x759e13948f7e48f000db371be4d4007edf23ed2d75921000fb4cdfb75d2b44c00380e9915c14c918,
0x23e2b3ed137e50c395c423c007ed213ed1d91521000f63d08f3ed33909f92914575dfc254a400245,
0xf88f0006619c5f888255b03e10d91389a264c641690588c232b13a13a416c4543ad35484f63d0a4,
0x908220a0408f978290ec3c8ea0da04400c59423c009f969264313908f9459ea14473881964d6c,
0x19164235420532188c230009395c1142a838a40001e09d5d26400a1c828b81e208001084764090,
0x5585f2049093c820c4e42662e6367b2901c2b191642352310814c862d0b36209720400114435e4ac,
0x47df93de7275894331e29190d2300004015594860001e06d6135deda1e55848634f2852080085d9e,
0xa83e5c56d060a4002386ce253e8e81502190a0c36c8c4b94e7edf9395c12d5846085a25c007f145,
0x1209881c6e4b0590006b2609800194a1cc019c5f9564109c4e14c862923825cd725c00108478320d,
0x83971114650002e360590b0342a06523daa23a7e2043020897390e2a0e568304e14c471e86717e38,
0x6c8810f5951125518c62879a914481001935cc35086401a081000130a208598240a0009f96709018,
0x556f25c0087a1f1905123c0019c5f8e23f0d48e0003d4144665e518306619e838fc352080084027,
0x890280027e59d8f0901c06208195712043365165209730846823c672384825db2886241448100027,
0x20400915c4494d034d09761e732c81000282042c63c3b0f1bb83a528e96f0a8241917d5984109c51,
0x424dc525437288e0010f3866d9bdb89c6722080020516705c32f88100081440bb2f9c32d9d173d09,
0x2d909430dc75dcb4accb512057814d208004411e239b87e8e04cdf94d4f324de1238004914f911fd,
0xf50565456418548bc8258c811be664953323910479fa20400705c62e08e0008223a45705c449533,
0x6ec135b8820018f0ec3c6ed708e96e6842783a526ca7b83c518919b08c579522861c354e93b58592,
0x75a664accb911fd1c94c78497001b87e8e04bd337ee44998f324c7278493002085b81023c000f27e,
0x75a661c8cb78493002477fd0c525d1260003994625d3334e477cdff9250c2449d1bdc5750df25c00,
0x655b124e45705c423933340b64307272dd75112b32e0524c00478bb2f89724e7253c942612f4ce44,
0x34e4775e49478cb2fe67930721f5cb1f400915d69991e2eccb1ca47709e14bcb653605250000f597,
0x7d5d8334930024970cd3358b8765f54bc930009364e363687d710bb2f9d170cb61f400430944ccd0,
0x4ccb6915d6998bb32c72931e153472000931bcda999933411690ccb4adeb2500024cc12fa454ccd3,
0x1986717e540d5a21905a145b08cc2761d618904c4e93b081651f51a1c9958d83d25c002510c91dc2,
0x1986717d9368a333685189267924d3359db25c0009c865c0a4001b29546318a1e6a4512600012251,
0xa002706587884356ca7b1313a1393b585936c2240690565c7d5c4a8000a46c898120979446b414d7,
0x6a62f150e10006a184666a4b400027096102a00025c33390a8260270961025c00122518346619c5f,
0x41a516546717c3d64e360cc4c2918725c00650332a1936ca7b0f6576c1951485311187891b113023,
0x5ec970001e0957825c0083a0f09482000810b08223c1359cb49503525c98290a80cc81000e125c48,
0xb0b425c276ca55848631486208e516a447139ad6145e2080025db29ee558b4631481a9462911c10,
0x359db44c0063c3b0f0416ee526563a0f5a7648353840059c2c63c3b0f0415f497000820f04a1158f,
0x1bc0091dc24bd33461d67c92d25000468944590c7087d001ad64cda44c6b1f51a1c87200267924d3,
0x41961069711c9051f46f47a45705c44cd324610c7f9d74ac6f0009443093911c41bd2f4766680132,
0xf4479446761e22138356c5611501a8ac72000489460b19c5f1284588587889958304c4e84e4ec35,
0x1f43d11e0c1c80064c35888638fa7d5c810069731f4001c9930d62218c52189a96b44e179851c800,
0x95db21bc0009c196ca7b3842c2d27e1bd940cc72114426ed920d62218c52189a95fc4e18c001c823,
0x652551207d0001325c8218c6f1c98f0b033650485be0b0404a5960c058630003b0f16f6ec72000a8,
0x1f482598970a42800025065690ec3c105960b0e168482000725bd8f9782c25cb4095b295d8a0cc52,
0x5982a0a48f25c63000240648f5a43b0f041655960f42c6495b0dc3808d6418c000c0282046382010,
0x31cd0311e524c006719f23a662b8c47e4820010610e3541c4a648d76719f23a662b8c47e48100063,
0x854816563641cd7208a127c93250e1334d5761e63e48100248750b8319f0384002ecb22b9cd25000,
0x465fc318002849f354f9410e131a422c5c33c8e77e8b1001e675d4d375df38400761d5318d500020,
0x5725641c4a648d72c59c67cc6311f939cae515c3719fc46c874b9347c8630024576cae4c1f97ed4e,
0x5bd8f5a65e0b0b459c240948f1f5b211c3195d8a5ad943685214c4861c4b1313b6cda9151a516881,
0x20e0f04a63d730b0902c4001c98f0b15c06881041bb5ec4a240ae0016f5ac47204008201018c72,
0x4553871dd4428c6001d8924fe2f8bf705c63b11b7f1c44327a1fa6d7dc7e0003d241950b04163cc4,
0x430f094dfc4a991369049247e000c7340d31f8da645d39e8c62ecb22fa031f800705c646c877edfe,
0x768e700187604573840090a596fcc74311b9e9f1354002c8be700b20007e915d676cb22f8fe4c1d9,
0x1d1d5750d33513039c74000c7320e7491309e9e89210c1d11b489c51d0008111b43e48741381d109,
0x7a4c142a48775381f800431d342e594a92945115800b30027a7c51b469c91f8001f86c284b2354b3,
0x94d2a1f8be318d335a4876dd44886c429c81d0007bd14455f471d38429d4318001f8c6340d31b249,
0x1009025204195a03b0f0419fa3a949925e9950b05a35c380dd0769d943853a4ec745664e2ce7a,
0xb0b10019510c416464e8198f16c5a0942c0ce1e619906504c13848695b51507e000742c57b06474,
0x192f8b12cc6c998d37bd14211f44e2487511b2e10a709c51e4c60024970cd62e2482cc005655c,
0x2f8c62cd291b26634c927d12220e486fd303350a75dda1e4c6000722ba29630201485f855b3150ae,
0x3b4d4000b330648334d6760b3000c65bc7d120312b8ae000192c4c62386c2ccc1920cd359d831800,
0x1905a35e4e2b9940c4371f4b45721619e222cc6c99e6634cd4921222e1f490cff1d0003353890df4,
0x3348d2749b799ea1d473002433f4ff911f41cc88201ce1cc00310740687e41c4a6ee0e9499209025,
0x7d2452a7d1d720d0b6fc7d001ef74c847247d000310ddb92d27e85d8f61ce44ec732e0ed921f4,
0x82c7d2e2433fdf420c8022a03739281d64d084009207d3347d000662d02c63c3b0f2301685784c7e,
0x5a173040730001a2c421080b31b0da99e662399164cd31cd94594d02ec7e901b00e0528c9871213b,
0x85562d15c35db064c523698744c4b131068d8210003c9fa0e949920b0380905a14654660571d400,
0xc53c1f40041c3d084721bd8f0cc2c2d075091565ec2100233291b21d400064276c87563c730b01a,
0x5cd5c058465bc6f001911107d0ec3c9f9bb83a520b23a0905a8c8561987d0018f5d42c2d21726232,
0x8c8560018f1cc2c0ccb4651b011852831909453c8a875000721bd8f0b0332d1941d4240601c55965,
0x1f45663c750b033558b4651b014a3212044640210003b0f27e6ee0e9482c8e8241685115a3519844,
0x76d404c1f27764420ca32ad097346f001254cdfa1bc008d6561102a8c85600074085951bc1909db2,
0x36a1d508b15e86f410cf94d0c766444950f469fa08400924ba3c86f712454313391c6f001105206f,
0x59c2c63c3b0f0725f5bb83a5209d068e8641685166057159070f59235c370e19458e546ea4008c17,
0x65871cd5615c001a8668799d170560003c9fa526482c0e23b1a85766828000599e42818c1308497,
0x6a1931303361ca418c00159af8ec5214c346a167130571657061c992183315c00558181cc5900027,
0x2d0680b8d80aa83840e24f06f00063198b49442e3603464ce2650a41221118c006be3b148530d035,
0x1d0bc2f6001d000298a51d4d1918bc719c446c7d001db765301d400704b52ddfe7113029dde1d000,
0x1dd919dc3e4bc398b7339b8709f11f0750007d1d24576c75500bc2f53029df27251b1d000344d2,
0x1f8b77c0ca331da1d400715c72e47e000bc2f5c71f4001d4cc90dd875cb52d8b73389c811c72f475,
0x15c3018c6f6be3b148530d03559d93a0c243683389160651651d0a92a87d1d4d1349dc0a0001d4a5,
0xed8f0b0349f46819c633e8e83899469a7f1742a00191558ac18c0082d7d0b04163c570002863c2c,
0x3a0e26504883c2720657161ab149b318c8e998e53ddf918c009f468175a618c000902a25c2e36057,
0x18c0025c570b8d80ed8f0b03418d91264ac10c1a5702023a665f0e53dc4883cef405fa15c000c0fa,
0x644da1d0000b20b1584883d7a0695c23a6618c686a0ef404e53ddfa1bc0013853600680006213187,
0x18c630006f63c3b1ca7e104190e0745e875385a7132390ba3d644380005219e271d40006942318b3,
0x9f98f389a82d0680dc000e1940c4379f85663c680cda86443410e226b8520e000418d88e46f00061,
0x3f41c3d0a04a6ee0e9499235c2a15c2518c6f0e0300d60f0dd941216f82c750642c69c2800037,
0x218150cd8515060880330006361dae19c3e9461e11c696b45e614168484865033840171cd710682a,
0xc5a60c4001a0106ec3c1158f6ac2c0cc6361c2a6b8670c0310fa1e241911a42e6b5a41782a00027,
0x53cc57f5fe48037000e5518af7107b7f5f24d835001b81c0ad3787b371f99d4c848c330022e9545e,
0xc687390351c0de1ecdc0dc336e06e504ad7e4c9320c27f9e047d20289fd73537221dd7490d0c400,
0x915d639548331ce7f8b70cc00241561647325cac0b8d80d190645080f9ae5e56a1881061a06580d7,
0x55dfe7f5200d400328c33d24377cb7278a0714380006e50433329d6761534ddea0d400911fb378fb,
0x59c650705600193a0c4783043001080fa796b8e21896161a55069f8125715d9350d4387ecfb76d40,
0x3785e000573d8593ed177e4e5705c651c57001db75896164007ec333ecab76d4091957481fd15c00,
0x1dc57000357e0104d57f15c6e0ccf63d05e3edd6330957890d439dd771390d4007e48c39495711df,
0x730105157f1c0007e4af919c84d0b07f220514650024576ce5520e92589a56135809dd2dd34715e2,
0x1d0653ecf3545e27f534481fe0d4003a4e06e1cc51474000f63d0573ec653a4e0711b8294dc1dd76,
0x38a835844383212069080f847125ae6486215445619720d46b2987091037294dc1dd760417f15182,
0x5fc541ec000ec3c1057d838240d4000b27e6ac310c0560b8d80d035a1da6848541813c88031000e4,
0x7553e36c740dc00910a537077611820dc74194fb3cd51789fd4d1207f837001605a81020400219a6,
0x17984608fb544597594133095541ec8e10d439dd771390e0001aca60dcf63d0704c457120fb8e065,
0x6b99218855116205c854060810ddf84d4380cdfb1b8fb501db759f254920689fd55c0c000f63d038,
0x865004c288f06a138536bc2a0d58f6ac2c0c456078270b8d80d15d0c07b390e2a0c43831080f847,
0x40200c040140601c080240a02c0c0340e9a66a0ae760e43a9de6b9e26c9765c96e589681205050,
0x5b0b6740767247c9bdb89c672084007ecfb76d407c9207f5575462c08400198678e05f175a605000,
0x128455dc280004712193649080f83f115720601487821471c3700b52dc85595c871a48040a0394f5,
0x258db77648434e37926d08400084e938245719c13dcb7215b897d367f546529b16d1b516c210020b,
0x902a0002c0840f9783b0f0416dc21000350a04712193648144203f1161e084594c52e3edd8754cc,
0x1652b3ed3290e42460a391833001935a83e0c40006c210840003e5e0b8000ec3c104356ec135b608,
0x58560204250cc000856158086094310f44211d7e5dceb0cd21459c190d1d4b65f918e328dbf08400,
0x521e0cc1b5c8180dc1082165300170d620084005b0c00d62009e55148626243700069161b40d400,
0x86c671505d6cc280005a13c5c899ab6984c1517f0dc000521e0dc33000300850564d920f83f12445,
0xd0210a01c06d6004031108476456d0f8210002857447121936483e0fc455ca4e8181805c100de1e,
0x8c453114001a8611998e10c008ee40190380002c0d25119a3b9005f192180a8000a98f0b02e158d8,
0x10c381284849d25402427e4a344246718f10a800449117044a00245501d63b92691a4228c4800227,
0x6bd540c40049d25401f9441c6704e321e5f0c4000701b57d60360100c5051196d0f9910a98f0f252,
0x114435f84a0c645165db501d9759103b8f54252697df291a4238c7c458ab725ce1e0711d944789e1,
0x19c388ee406c84d08984150606d444001bb948450e066120000d18f0ec3c101bb64a0e6443d41424,
0x5d4560003d414465dd975f824062088395e09c3c5d44c0003e645931103d118480f18f0b25157466,
0x1004963c2c5745610e3b67a1717db315057040865957505c440016c09d7505e1b8543715c0006026,
0x6ee0e948758de341a4510a80063c2c575671585b0003f1004963c2c0d15d59c5615c001104c64c3f,
0x1007264a0e0f505090480da3757e0f06d975dc310002a11057645930f5051184c65d060c45b0f072,
0x130000ecd1348443c4bc718480025f800e32f5c61100091459501d92f0bd29e5f724e30ec000ec3c,
0x3c50392051000482a4aa1f44c40ccc3464877a43760e32d89c9b60112000919dc3c4ce349c97c4b9,
0x64c3d0004964d0565c51000565d61042048298a5144aa15ddd769311200040cd176c570007d1f84c,
0x775dc2dd31349c27c4b90fc000ecd1348442f0b77043b000010200d03a760ea779e00c0bc2d0fc3d,
0x5c82c144485d4562a1080ed050521ea16200d4180003b2a4aa1f43f330d190dd72d4ce7c43b00246,
0x3e1d4920df38cf16e1c87147f0900087a858803507000a0c210901c0620804c2a83965580300f18f,
0x470897c4240003537e46774f14c5da29c4c724bd0ec000d65f3c4ea6fc35000e038dbf0d40040cfc,
0x1243004d8f594860b01c198671a1b51502422da6074000ed033f024921d429cf137dde721c7338d2,
0x1004963c2e846550b161148676ba5107047065ac5d44b0807a5901a09000098250761057a0842040,
0xb281044000817706a08940108e845888660980059013594101d65588a211446a1985c6d8250003e,
0x81750641c5746606a23941b20900009193118250442614442844110016103c1104c2e1d55a23c3c,
0x1c8240003e1004963c2e0b0245801009a51070460647309000198671a1878d1bc12c4d08e1a09800,
0xfdef34cd676c4400127499d60fc0097df438cd69203b0002464d91118429506a19a518c42c08d8f,
0x1986787068151b5044000719e0646f5d51311c0064d9141446144421d56f9506a199bd8d10612a67,
0x247c516090004ad31760440024370d2b471f109000044300916404d6504044420401258f0b047,
0x6c85f0d165151a08d81016905854441221a069692089f2849424c240900044ca12c82434cc775448,
0x14dbd4184a0fe677bcd3359db110001986761e321393b8d02464d9110824001080f8406f18f0b9b5,
0x24124516442400024111081018f0b8470b0240019364505118429448f0b01363d651c81089c45,
0x9b5b87dd45120000d43b37cea76a034309277047002510b18f0f0726ee271d44514c296da2113c44,
0x99c8e998542ecd3341a4120350ec4737cdb3c4804ad249224b3d53d78dea55429001034088d920e3,
0x3c4df2124371ccb1e5eb0a4004ad2f90dd7458b61e5d10ec001c8190a565586219f8b30b06c1b614,
0x834109903b0002963c2e0b1655860d040b30646c1b56999c8e998bb34cd00ec4740cfc921d47bcb8,
0x3f1d40d40067d9c165fb76516431a31200031cd312035284df67e467bcf12f9c611c0063c2e0b165,
0x5940f000511106619d871393b0a5770eca10f0720658b151a417e190684823c47105960a4000d503,
0x6429000240c0360d40f0a43e126399545219c755fc4612e360900064d05118291d6550a40003c10,
0x8c83b0003e1004963c2e0b0348e5b20a43067a171985f61c4e8d0230821a0a4009556119c20a1575,
0x23d740f04165811000728358f0b04d0003b954420c191130009442c63c3c1c9bb08c4512c0019867,
0x7463044240a5934144612c6619d871384c145910c0360d44d0642362d77150a16905f8644806847,
0x1c080240a02c0d03a699a82b9d8390ea779ae789b25d9725b9625a048500302f364320b5940f418,
0x23c3604d630680005c235dd7e061610681b23d7410419000130b81f23c41060000040200c0401406,
0xd9a20e268a0c21060000640f5b41863c2e885630d0250e283084180004106a835dc310601800222
]

private def ch_1_1 : List Nat := [
0x68000c0368fc19001910c0189444b1102c03c2763c455b441a0c8f06000198670602708a505885f,
0x38d0975e6d375df06400915db165d93bcf57ed16708761e0dd789e15501d0023f688341699985454,
0x2708a505888f03cd8a0c755b43f10c451285f908190a82e07c1a07525405f943d107edc67112b,
0x38d0975e6d375df07c00a0c2a114130ba505881d495017e50f441fb719c44ace3425d79b4dd77c1a,
0x945630b18f07e4576c59765103bcd67ed097bd16304bf709d01d81300125405f943d107edc67112b,
0x8d17e138534184a605b06bc3f908551605f6801f074130000f1d56d4184a0fe420688f8c83b04c43,
0x302f364320b5940f41164d051184d060511081904e5519c7512c0f04c000c01312c1708c6619d75,
0x50000040200c040140601c080240a02c0d03a699a82b9d8390ea779ae789b25d9725b9625a04850,
0x59c34050102180f58255080675d41c05c100016d5b046052650721e0cc270de1195583a0c621398e,
0xc070200d0382b9d8390ea779e25d9725b9625a048500302f0c82d6503d044130f8401258f0b82c,
0x19c16078155b01400017a0c2005863098160017e8d0461388161c1b05c0005c23089750500000402,
0x9d8390ea779e25d9725b9625a048500302f0c82d6503d044130f8401258f0b82c040300501c57466,
0x1018f0b82c59c34040300500f5b446996830a02a0100087068151b5054000040200c070200d0382b,
0x20090280b0340e9a66a0ae760e43a9de6b9e26c9765c96e58968121400c0bcd90c82d6501104c3e,
0xf8401258f0b82c59c34040300500f5b099010638985214dbc678660540100001008030100501807,
0x10080301c080340e0ae760e43a9de789765c96e58968121400c0bc326503d04413
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 600 93 0x148000000000000000000000000000000000000000000000000000000000000000000000000000000000000001977924000000000000000000000000000006d89200000000000000000000006a5ffcc01040000180003ffd1c40d400000003860208ca1d80003ae229a5a2000002ffc004200000000142020437ffb3d10a1abcc003ffd1001a8c8003ffe8a7b757c000002efff580000000192a88000000002011204937d80030b6f3ffc000001edf95000000000444c420498600004408420018700000404108010038018b81bdbd86000018a81bdbd8600000018008180206601808181a9e718001810181a9e79800000000008029e6024023eb6ba6080028023eb6be4080009001a93b260000090f9ef48840000828d0e4d9c00000030a08c3bd003fdc3f1f3d5a8008034ce0c0250cc0004860c3a505393e96f1c3007b3fff
      ((Nat.shiftLeft 1 33, 0) :: (0, Nat.shiftLeft 1 34) :: (Nat.shiftLeft 1 18, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x14af4940678e6cc17f31000681d24ebd2cc7e06316ac57c43114af8cc4000a42fb3ad31886d94330,
0x4329ea71724a68fc255ccb8004b12b9df2c0032acb32ea672fa64007573087dd310023cc719b682b,
0x97c9dcc400a650ca729f6bf3400332a650ca7a9c4a67c9dca9ccc004459f97d14a7a9f5bf3200299,
0xe610bfe1c09c44123310941bc69cf0a4f9b386c942f817cf88e4671722eb5586cb33355b3444664,
0xc265f98929450fd4029e4952da0336002994329ca7928cd40043510a6510001d104412719d40ec37,
0x443383e7377573011b370021f74c4d08f19ce0000941bad1d3cd9c98c420074677ff370032ccd511,
0xad41004433ad1cd0573a0003b0dc3984339000270bb1bb3ad10441271dd40ec370e6ff1d06c8d0f8,
0x29932b06a7b3ba70b9496413968261a7c2a682000e93a277cf000a729e3956c9df3b002110e1da,
0x935ec1d06c2dad28a64817f3ca090d46b2aa669a33d3697e9b551540028233d9f97cd2a7a9f4c682,
0x55000cc42ccdf39ce83ac59daad41004433ae2c973467054b57f71a0785c1e5f905ebd138421324c,
0xb0f3ccc4cf34e9ca7dafcec0097e6427731001540b5d104412719d40a8280ec39ce634bfc271b2ce,
0x1dc787e719179980af01b12f519f3d0002a3e828b38771e2d37e7197d02f1782b152547285f8d46c,
0x1b08dd576c43cef3e1dc787e7191782b95301bd45f19ec4cec00b31f81645d17af5c642bcf800,
0xd021f74c4008f3bcf8f81dc781b1f97d3051502b8caf516741000290beceb4c77d000015c5eb573f,
0xb4df174c5460823be6e2bdc2b728bfd0a9924a64974d3d080033d12c25745d697d0800c6b01095d5,
0xd042a3e828c6ece564771e25417f43d034274f3bcec0006dd30be381b2f9c482b079cad0c0075740,
0xcaa9a611c2701afa273d0002a0a31bb39591dc78985f4953191505f0ae357286c30312978d2d0400,
0xc35f4b4eebc64546082bbdee2729445d4c099a5e56d212670ca40efcec00c073e1b0771e33d945f4,
0x3f9274e0efa167ea44b1cf40055b3b1f87f3e5d306c232f1d576c43cf42a3e828d071bb39591dc78,
0xc645417c2b8d6c47286c610c0bdee25133d67d126830a5dd79a8b3d002996690e43e6e9ae67c3098,
0x8cbc755db10f3dc073e1b0771e2517e71917c2bb12f51673d0002a3e828b38771e1f97d2d3952eb,
0x5d4e950e8ba2c00c68257574074e1f08c40cf8771e1f99531917c2bb12f5167410007e1fcf974c1b,
0x72a8b2ff4243cd9a665f33e8b0030c9913856d5ca86975cb420028b33cd3a665d43e8b00309988f2,
0x9c441233fcef3dd042a3e828c6ece1dc789505fd0dd5d02d37c5d36145408e35baf191b02bbdee2,
0x8c1f15dca0c5cdcec10056b6ad039cf4007c45f900370e1dacec0074411049c67503b0dc39ce61c,
0x796820004e10a4879b3ca0a820006c1aa02d040009c2ec6ece1dc78b4c2fcf44e1361fcf400c6705,
0x6f3dce73a0eb1676ab5040110cdcd054b5c687915c5e8fa3d7e478d062a17e0219e82c661807c3f,
0x500fd9a50ca7a9f5bf46000f8cdb45000390eab5d1000ce73a0e9da7b011ae04b13244c1457d0800,
0xae23cbe44317ed6791f0d1a99cd50c6cdb14b2771f58d9f25d715ac6ada5aa9a50011167f099892c,
0xb92d7151e400319c170315c5e899a5cfc10046b277c4b694000481772b4573422adab40ec3711810,
0x9cf064f7470029966999582aa52f079b12d40308d1800a729e4a2aa0016a5aea0a8db9582a258000,
0xb4067bd74744699d199920560aa8d45414bc1e604b53ea52753d7460026297cfd6415352e6966560,
0x40280d2400d211197d5352e9fa79b9d2400a66aa32b480033f7831ac0425089cd775f63e34572820,
0x5ec8030676d24004952da034b000eb580e266699a6cd0d2800d256b59d6038a779e14e4a53e970fd,
0x17a3c8f000c6b01089cdd15ca082d019ef5d2645d2b484470998a5f4a4fd4034ba354e32898a8268,
0x3430998aa14a4fd4034bd2800d2111c266297d293f500d2e8d538ca262a09a17b200c19d8c100057,
0x3ab4aa64caaa1679de784a5494fa9d9796530400916e16659aa81286e52da8a776a5bdaa2a800111,
0xbed3d11a5134497a81071dd80e1e417c6ad18128f31ac0422734f8d174972a13082d03056a5aceb,
0xae6f905c3f7968200282306a8ce73aba03a139ec8483d3040009c2eb3aa8000771e34209c2e74f1b,
0x4011ae1cd054b5c687915c5e8fa3d12c787b41b33df9d065f8a85f80867a084e10a489055130400,
0xa0800ce73a0eb4476833040112dab8735ec0544c74a0c3e602000c14410dce699ce83ad131676833,
0xae15400154a2c2c0b4c1808270baa8d131b1dc78a09d33e42f71e2604057c144d125ea3040006f3d,
0xa0a82003069d9154d532a4e8b0016a5ad24a8ea033132a6e7929282000270bb1b12850ad5d80ec11,
0x130108b7147a85f1b045b8c152d41eb51c97983240a2615201a2d6a5ae82a64cc666a3cf400341a0,
0x166c040a8ba096a5ae9933199a8e820022580454d2400d12b574c4f140383e64dc6eea78a1071c5e,
0x4f140380ea4dc6eea78a10178121322d7345f0881eb51e6a0ac8ac054041ee7c059d30003e749,
0x166c040a8b4916a5af4fa659f6829aa8131cf40033199a8f4f001ee7c059d3800769ec0444cae34d,
0x6cb67684f142eacf400cf433d344f1434c9371bba9e2178128b5cd17cb50881e75ed4d3854b2201,
0x41c8cf40018c79bc62d1d34e0001b2d9d47681213c500e03ab3eea18c79bc62d1d34c000771e33d,
0xd3aea9341e165fdd4000cf74cd344f140380e9e204acfd3aea934597f41e05dcd800331b1d3c50f9,
0x40113e5cd74815d440013c500e03a78a07048f974c33737501dc78baa4d9102217854b2351002cf,
0xb705e1660590854d30007f1cb1a432c634c0033dd441b2db4c7687713c50bab3d00351ad5da83033,
0xae74c07f4c00069164678fac9b2c57d440074829b474c079fc1a45919e3eb2c57d30007ac3ed3017,
0xae03304051863411162ab945fd4800c56e80cc4a1431676810046b873451057517f01e7ac4e8620c,
0xd54771e3418ab54002c98a46cd540018c5fbaae512b540004f140380e9e2ba812d3acfd4c00ad5da,
0x2a149570a6f0b33356002779e2792c3550035413c50d4eea1df5400316ad5da0cc10046b814754,
0x6328f9cd15d6800d635720906c21715c27fd64004f94198a5c45758003553bb56340d8a666033357,
0xcaa99c36619799f4d5152629aa99c0a9800d650d46f2aa64d067da0a6e9a398ab70a77a212c4d58b,
0xa22871f0a8a26a32c48800010c52b07a86c0a445b8cb50541eb52e0b003289985d687fcf5024351b,
0x4c536c01c06128c3f50541a6a2a0001f87fcf50d46d57caa99c34d067da0a6e66a68e62acbd221c2,
0x7030e9a8a0c38004355846d1acaa99c329a3417ea6ca82a00074f130cc54735ee07b3d0031071d85,
0xcee073422b0032d6b001f07d314a8d630e3310cc2d705ae8d22000caa993419f98e65a68fd41506,
0xa5f0ac010220001648822000912071502974ec80cc22734a80004ca99e42233d0a5c8c41c705d85,
0x4011736180881e11dd2c0c290c9cb2200013c500e03a9371b78a10178128b45f2a04c22201d2454,
0xb4717b3c29145d30cdcd0881e749fd0405976a4d142070020c81c382a0001dc78222b576b4d83033,
0xc5c5181ca8d34500e03ad41cd800331b1c7b24102200081c291886d74e290ce0700011049d4a9800,
0x304887441104aa60ec39ce61c1204ac6c3073c1b08dd576c4f220000b02d55339d335406c88a9ad1,
0x306ff1dc78cfd5413e5317c64b10c10031676c6408e5173c6a0bec5550001d06c15a51cec6230400,
0xa38ef5ff079de79690a2c2a9c52111cc5a300154a79a668e61550004551497e07001bc6d67955000,
0x74230a1fb73e2f3e42fcb207c1954b15a3a35715be8ea7cd93795fc1e616dca1c2a7022ca100158,
0x1d47a94a468145d1524030400754c1b30641d47a94a4694f14174591284f90251779db85d8561d82,
0x73c2f305a3bfc741b0561d6517c05f284001dc78552c417c6a945a3000641d6518e06a55000b3064,
0x141a600011a983b0deff1d0561d5f09005f690007441104aa67183b0dc39ce61c09c44120a106c25,
0xa43272e29000641d47a8b1b7001a6ce6a6b3c641d62b6980009c2ed11a4c5ecf0ec751eab5adf01,
0x5443806b2736132d84bd162088000ce4a8a99b7c58380ea10846f21445018644c0de21585705e3a,
0xc0c4fc15a5160f9895a5002200eebaac85004305cec5888000adc50c16b61623c1c33b8964418410,
0x74e3a06c54ceda50002f3e745c0c4f1444785e20003160e1a588011049d5cfc4fc15a50001b74c2f,
0x855a6000751eaffc043bad6b7141a6001a61dc78c662909d100bb44694751eb14c1410081c772a20,
0xc006c8cf4572a15080417aa20001a6b3c11a99c70ec48bfc741b2d08cc2374cf9d15ca081ea13441,
0xcfc3b121d3c6b013e4251b1d98cc43d15d685420135ea8a4001404fadc3b122ba0442371dd30bcf9,
0xcf410057147a9cd158b68974594800751d705f3d0003b122b204020765d610e520001104aa608dc7,
0x728f91ab458ce20002b7ad849134227a9cd0402071dca3e745d300094ab7ad8491361f0bf1810e13,
0x9484812ab7698007604f7670006c2f74e5200316b42208a65206dd3d303b122baac84d0402071de4,
0x9c93d002200ce331b06abc6011874c002b771dd30a620000274402ed11a61dc78880751eb14c0410,
0x50970c235c001b165d3dd6c00caa99a699fd68009de794d7540028dc19715c13d4fa8e9fd6458942,
0x33db6709af4d709a20bcd3000d7279d51324d4c841e933711c9975c001b6d68ccd6ec0334efc3298,
0x9875c0034c06f18766d91585761587152f192e3a0c9cb0a5c70cdcd8cd82d710d46d1acaa99a6b0d,
0xade2d3ec2917dd390c1b2db18d735d4b52fc22a15051897e60371a500279d553250708d740046d16,
0x5400695a6ce5b7a9b16b3c380e8771e210846d0144507881779b4c043141b0568ce258f8333e05e,
0xa64ccd6dfb3bccda630c5c142c234c000cf68709c35356980004015c50561da3db423317817195fb,
0xd70ef5ea78a816b5393dd70004c970c370b684cca675d0030850b0c9fccd3ce99a4ccfd7000d51a6,
0x34c3235dd71fbd79b1d6d3da655033f0ba4cf3d3000c1e799e0d74d4b15f693aaccf66a99d7800,
0x79a59b423360b5b0a74cab1584351b55d1acaa99c369a699324d8c841e7b99d423200072ebc0cb5b,
0x3396dea6c5716b3c330e03a1404f736107884c055f2158576158715314bc6048ea490746006c5d,
0x380ea1109ecc190751ea5346c00320270bb44c56cc0ec481d47ac52cd041d81404fae9d90951a,
0xae4756dc2744344c57140ec10082b8761ca08c45129d3864f9d15570011bc58751e9b7c0427d111b,
0xce5b783ea678845b3dcd055d9b601b088571520555c00c56cc0ec7aaeacd04412095d556000c5a0c,
0x6dca8a9b15c5829b3c330e03a1404f83dcd78845055d9b601b152c72200055c380e85013d5809c33,
0xc551a0001104aa60ec370e73909ecc30475097147542413ddb28400220a10b02d6951b469570bb39,
0x468380e84f55e04b3c541cc71910a1000641d5b791b1409c24c57190ec5dc5d5700316ae1b70ec27,
0xb7016df4409d58000370e65355c002851b0b5d1a98370e73909ecc190751ea5328400285d10b02d,
0xc15a5002cfac878093191c000a99d1b3c2c0b73a1e027c16b616070059f016000190751e957a99d1,
0x74c560bf0068c00563160e03a1603bce42774c2f695d1871a4111a3160000b02d1c011049a4cfc78,
0x111d2a6470d62a81a5003160e84f68dd1b3c2c1dc78c664409056c51a4002a6693391dc7809e44,
0xd2111988fd4034b70c00116e16992d4a2775a348446623f500d2da600308509a5a67486656aa81a6,
0x9658770f08401a5a67486656aa81a5000d14474a341a5a4ceb398ae99881a1cc2694004b5289dd68,
0xd11d3c502f0402471ddbc64f90e05013c6e1e07391b00aef171646d0edfa7501d734f8d161469ad7,
0x19c74d1477bdb03100a1000a1161a41907569411a9839c51a30904f76c58001d10b02d6dc270b910,
0x1b4771a4f98d231d15a30001104aa671c3b3e4a11404fc0b041dca1002b9760241144ac51df86702,
0xc51eb1d06c07a2a8d063c0e440c857b01a3000270b910d11d30bca168eb8ad43b284001404fc120d,
0x2b9ae2b57682414433059d273618d4429115a30f9a48d2c91b1a4000771e303d483207b1169000,
0x6a66eb9400c22a03f5a570c0068199a65a6001ad705b0a06832f533a15a5001cdbe845b95a3089a3,
0x336a4c30b020a79b940070d254b7079dd184ce9bc299a2f6e5d2cfd6267270c0039db06be97a88d1,
0x70deb78417726e5c22a05097a705b09f30ca2933384bea8661461c3001254b571c1e7746133a6ccc,
0x70c000a4f9c10328c6281e05fc664409185c506c611a30ccf8699c343516cab0797d2f4729b68c00,
0xb02d287392a2a6690380e85013f4e93459171a374c337360f115c3093191d06e968a1001d27ac22,
0x76c247431477c6c1025185607cb1a3ccf3250948cd26357ca100156a7f345dcd04470acc54868c00,
0x95d07542413ddb52000285d173c1104aa67183b0dc39ce4293e61c0bc4512b02864771e0f8c104f,
0xae4f904424763141146786230d15a3001d104412a99c60ec39ce429870270bc4512b028673f0a2cd,
0x7eda4000270b82f44344c543b68c5013e0dc10f91e469b363005b458644576425089cd68c00832b8,
0x8605104016115ebd45a41e45c8f85714e347ac000e05013e0f930451645c691eb76410718000881e,
0x2a2a6c54290cdcd7ac3aae1daae618144100583ed4642b7817b705c816cb150528d148001c6ae1da,
0x174541c644520002854873dd30b02d09c33ce5cc68dda0e9c62840004016749a3001480b02d68f39,
0xbc85417e017180073dd3b1c2c0b43309e0f73339115c3a9824b3f191c9c3002cc81027ce6a6932cf,
0xad2bd09148000a1c58380e85013d4870dc60bc30c1077b3f02a983b28400ce6a6746cf0b0771e244,
0x65c0097e64365eb00078cff0573c00b3c701e03bc673d1c00070ecf1dc78c0dc600012095d570c00,
0x68aaa6ca779f0ef1c0003451197f09991755d09ea5d9c0029965d9caab0c991b23dd5b57277a5ca4,
0x3e5c610c7004aa60943b119cfc0aff1d06cc1719946340906217cf8d15dfcee018c58667197b6deb,
0xb5d11c00065c2d844270b9d30bc701c000746c4a985f1a86e0ee518704465c000b02d44148059c7,
0xce6a6c55d10b02d0ce12ce838ae1da7b2180401612c3d0fb5195997003160e03a1c2cc09f39846a6,
0xd20cd6cceb83c823267ec2972586a096800c32643dd5b5729783c0077022737458c0671a70071800,
0x9e18f003089712d63e78b6c00b1299d225a334ebb5e0f644c998a6356e5a00111d2b095d2c400299,
0x644003e3458c215ab8671a70192457969f163d11672626458f00299d20cd329b4b6d919760f63ca4,
0x5d543c35910030c990f76ed5cc370850db400191cb92c9df092915b57297a8572644004459c98991,
0x974f721f0d98d4383c0034511c26625d543c35b4000671a701924577c5911f5b4334e1a6511c2662,
0x63dcd86422076ae75991b5857c045291db4a672e3350c4b30956d5c83e7729297a517263c001f70c,
0x5919df7b56ff151c60032e4b3099dd5b570a4a5e945c991002b8c5eb2093191c85d7ddc610c46,
0x7ad4361b0d93d725eda0a825a00299cd50c4b1249dca33be7c61b01612833f0fd9725a001b464591,
0x6717520b0d670004b3099dca43a312739dd0915bc5294149b5906db00191775df076d6968d144662,
0xa3d5f4326923000775df0901dc66d660a341505d7de5a0025a75adbcd4d144709671dd7a81d67000,
0x50e5c98c87230007595fc4982b564116c5ac155f000d92fe5d57c0034511c26624b1745d4fd23297,
0x5201671cf963c1270c4671a30d161985c436707d9688ca67354312cc267c56d5c3df0da5ca4a495f,
0xa652c433099f15b570a45210f9748799a6350ca4000253de0f74297090a4abe92364a40002c0b510,
0xa69435be749ec8729000a650c24a649755b21f0a999775e4bea8a6f665aa7ded5bfc5457c006d32e,
0xa71740011134309991752489da5f2aa969a2ad5f00043968a45595957d11c26644b1745d492c372a,
0x4309299f0c9748349c875d28363ca329e9da44e6c28d8c49ce608c37bd9c0029ca3ce763c004b129,
0x609ef57db4cba993acec4310f9748730e7d29000559596715f57c00079a47bc5760a3483c00a6491,
0xa854328e8322a6727e61c34d8c49ce6e0f67ee7d3095f0007c1f4f886617291c37554883f12739dd,
0x8d12b63e8e384ef000ac2a4efa86df585c4a80ef001c3755483e82843e7c8665d49cac2a4fcc228d,
0x95e19cfc28c1472175f73bc00775df074247bddbc64433be7c3e986521a4c064f14863b145a7dc54,
0x76f0d5ed72a828d6814e93a4fcfcef00219c0828cff051c85d7dd5f0029943174c267757cef10191,
0x35c00cc70997c823e92c2770d521c33de8e43099caa9ba6977274003bdb43451177f09988244b143,
0x9dca33f0823eb0d520e70969d740f635eaf23000976673f08aa0cfc000823ea61c354835ce73dea9,
0xc55d30ec370bc30231d1870110484471dc63e6300aca457cef55959275114569963d7424492cb124,
0x1b23194634cd32c3f000cfc771e31a9502517ec53bc008c6f5cfcd7001cfc66ff1d0a40019709f44,
0xc0aff3f15919d118c42b2749d0033f1dc783be540a05f8e2c519c6cc4af90782baf95f002ff1d067,
0xb02d84838ae1da7b01612c3dc68791724d3f00009d100bc30d11d104412a99c70ec37870445595f,
0x963474345290000b42874412a983b0de1c1115fbfe341b15f0001004416ad1d10b58f00339a99d1,
0x1dc78c670309017acb110ec43ad591001d40ec372902b0b231744ef29000521cf292ffc5e310906c,
0x19aff9244b6d000290127442c52191cd9cd089978d06c1ab147e81d670001dc78cef0515d9700231,
0x27400049d164510d159c7342265e341a86d609f164400164671a64bc502476c389185f8e02cc6478,
0x9f4474c2f0c18f71cf957db42742b0b23174412a98ef0dc5800148645d4291cf0ec9dbfcf81b234,
0xb55f51509d0002570ed21184309229bd5df56345136fa23000746a60ec48870700005828470230fc,
0xb42d256022734f8d14d710c41c11dd7909dd1d11a6599582aa52c9bc1e604b5494faa09d97b23000,
0x71c2f3e48cbfc741b0a1d16348cc7523000bd2311047577ed0090a1000771e33fc6b011b08cac824,
0xc5ecf0ec4c5633a87c274402e71e313e7458d1cd1b06ac51fa074a4001d40ef39120274402e761d3,
0x15e3cb5c5f3f00035c3b0dc48ac824076d2758221071a7923c17cef0034dad822c62d210f3d35c00,
0x39d80a75970027e9e4e63d52daa6a0705910030c99cf75253e9d95f000578f2d717d48002b6c6848,
0x2993356023d99aaa4559d6b9de784a5494fa9d9796558000582aa2415f208c965f0d644dd58000,
0xc06f51b043107047905f580d14474ac265f988e6295003f74ba354e52ea09157b6b5c1c368120160,
0x3270d644dd3740034511d2b0997e62398a5400fdd2e8d5394ba82455edad7070da04805940012148,
0x9156b59e789e549374003766457d4999d50aa96b5aa78a812d374009e70d4b49fa815f5a95f00082,
0xb48fc5821310c41c03041b0497905f59699334dd39cf75ecf4aa5a96aaa0a89b957c003748f666aa,
0xada130e043c0304c606c125ea7905f59699334dd39cf75ecf4aa5a96aaa0a89b937400ae2b20e024,
0x98a644a5bd40081c3cf7000e73da9d3d80037716b402405eb2c444c10deac10493740057c3b1334d,
0x158437a9fe8f9f03dcd144709989bf64b0d23000a64cd3319a3d8f76a30d64b084a170a74f700309,
0x2900023012290771e34209d100b9d371c2f3e4ef734f8d14dd56316b4038090173f2b2c53111306c,
0xc5ad009229acb143bc3b1306c7533d7a9fe10c49153048f9f03dcd144709989bf64b0d37400ce73a,
0x4474a3430997e62398f52b8a5400fdd2e8d26080c36663d0c9aaf0c6b0800008020a68c30cd20000,
0x84cd7d15cd35c001dc7837467c5301c0024cfed204822737453274d84c433bc000dc48520c9000d1,
0x35ea670c3b122ff7607419c6c10ed08cc24d15ea8544d35c00c5ecf0ec4c164671a74d9270010c66,
0x390eb4d324001c02c0b48c290274402e74dc70bcf935eb4adb1a0903b326ff1d067b408c000ef,
0x1d6313bc00c5eff0487419ca128400c5accb3c8ca98500ec48c0aff1d86cb4233093457aa15104d7,
0x74791a5fab506e28400724a10ec51131d405cefc53000746d1e469b52311b873b86e41147300067,
0xd14538d07300073c56cd0ec481e9d8c08501cc001cf452846c1d6341cc00c52ff0903b145cea9b00,
0x4011c5317b3c753bc3bc546c8d3364110198a5c454a1001c735c73adb1a5603b17317bfc123bed5,
0x4470998a644a5003f5923370dca8f4a055f00299cd4cd6656ac32a05c528000753bc6cd16343f000,
0x7422afdfa75dd957d6044699cd5286656a5ac8150945a8e7258d28002627ad42580001f07d4a0d1,
0xb855f34511c266297dbf6f942a5e642795f00299d20cd6656aa81714b70c9dc826fe7957c008d1ce,
0x6656a5aea0a8d2d58e784f9479726b4006d00111d2b0998a5f398a56f9003f6e1d2d4ba356500045,
0x8c3f314bfc240ec51132a6d35e0c0038140621b46991928d14f8afe318501d57dd959699d20ca,
0x86446284000901d73873000a171c7335c6dc543b12317bfdd8049c31d44610f027584d77ddd0746d,
0xb5c4d1ae4719ad2203483adb36ca774b6a0a856120000284241cdce7582210dd9284007aab2135c3,
0x8bcfc003041dc698c0d70008c563150ec48760a1d14f88c1c6164671a64bc5301118430905775a15,
0x284a1000771e2d23f0003f34dc545013c7735f001d4d700037121d81404f35c641e87591a5216477,
0x2b57604835c001404fc13001d4a10001671c8035f45286a6d37157344f1dc22c60800003b121d8,
0x19ad251f484474a6826239979a81003f5254b680198003adb36ca774b6a0a856151c001dc7bb3528,
0xad466001c735c382848c562b4c6ab60905c15f3f8f0488fad7118431add6920730744dd14f8b8630,
0x44709989bf64b0d19800ad05013f0415a25d15c905ddf130418546b000804a0660401163eb22843b,
0x6d19b16b30771e2d0093141b2331ac163745013f18c11c308856ac9fe8f9f00ec4c751ea3dcd1,
0xa6735430cc4ae5c3d9049e466000d12025e64d14b86613148c000d13426620000896cf15928c106d,
0x1fcf971c100441663f14ac83b1444cd3715acddf7a8501d06c1146d284671d4771e6fa8c6d44088c,
0x9334e35c00170598c43274824076d47e9fb1b88c001d3c574ec124d0c8598c46d000270b9d30bc66,
0x430cd3769ea3971374005a96ba82a35c5b527f0c9e0824fa5e37400230a1d39fb69073acc8c0024d,
0x6d8c4337363423016089d93774e1ab417e81d3740095ae6b618314982583148ad9e075a6a65fa,
0x33504560005c57aa81140028ec316a5ac8150945a8e7258d040007305eb0720294000074dc70a4f7,
0x75c5a8b46317da6c62d9b983260eb0091c83ed14562993459ec3560988e73d07c1f58aa28e70010c,
0x5ad3d003543a0f4a64ca66e8da71706c2a3560003459ec37094d4f4000163dc3373422765007eabf,
0xcc7305d00736b07aad42e0b5692b30ca28699581f9944f6993459ec35324d693400003299b4f70b,
0xb513d1d05a0a7147e9d31cc333740009017c51fa1d05f8b558002d472074043144f400c5656b99fb,
0x4569333000a64cc4319a3da5c9ae793f4bd3b8a3a14cc0035750662c211e4cb0d39c00374e740158,
0x9ff0e5c16b4329e200001fd02a0a8b3156a5ac80d3e99200002e0b539d02a2d2c490cc3470d97932,
0x41b0833000b51000901717f14ac1eab006c0a44545032c622615184616e1330f7cf480d67581f4c5,
0x33536d6880001704cb0d380e1a60e0000cc2087d50960c211e4cb0d33000c327c334e14d75ac3531,
0x33000200163dc337342276718b6514152e6c4c2972024c51843307f41ce0c22a03f5426b5c1c3285,
0x160470e05c12dc1cd941298540e100308a51424ce7c380007231071c2415033c51eab986c116fa,
0x97ce7002fa3e0e1b8454b64e7c20e0508dfc30e1001255c12dc1e779e1184cd414fa9ba5a5c240e7,
0x8ad915182b9960470e05c100334d9d6b076d8cd00104a615040000509419fcf6000f839ce04611c,
0x736d4b6422200000caf6336d4b001733400058cc3e4cd765e40885f737150cccd00045450e139dcd,
0x1e05d1be4c36400ac31309072b40cd001b735c5c164dd1762d18da620304335d368eb0c4c3309054,
0xb94e7c2114509415894e9929e4716bd5a782b0e1001f2b9854380001e072b98dd001ea04024792d0,
0x4a032c10568f85e8b460186013800005b3d380771b2330cdc73e4f83870415a3e7c05b17e2d16c00,
0xb3ccd364ddb402405f1416c29d2625150578122d17c5b0005b380338cc651b0527ee3d1785b001c9,
0x6bc32c622634185612892f4be99880003498959d15e2d1980019b39292a6d34381404f8404c78080,
0x1662d18c80059c7c41c84c45461424b9b14709c06128c3f50541a6a20000b502405f147eec0701c2,
0x2f800458f897f074712fa6ccd0002405f147b9c01b184616faa25163e0be984be00029199b735c5c,
0x2ae9b198006dcd717059284cc8b4f96999d6bcbe335cdbe8226d9f4615829de884cd8b6329b9cd1c,
0x33000058be19845791486762d19800b9ad8150be00077708beb4066090f9c506c8cd163e25fc1c94,
0x1c4543363d8cc5e195fb198001dc6c334e08cc33364006dcd717059286c00c8cd002d0b51b735c5c,
0x69032acc170006d8c4330c9cd8d0a12334e18c168b2d81486d000dd200663302405f1436715b9833,
0x5800c56e67ec33734b569261accd20c93697a282e4f49a9074167b200003ddc80cc2405d58736bf,
0x7d02205800b3db735c5c165fa6745a8b41700066b3db735c5c1646d0a417040b805b0d4c8805613d,
0x16d10437392932aa66a6d34d124c381404fa6a10131e0059d368eb0c4c33090737341737471150cc,
0x15c1700001008030100501807020090280b0300e03f1cc9b270981305328ca48807058324700b02d,
0x146b808800434cea641c001d309c33ce5cc085d20401d751da75c180e03a10e11140cc1e072b6205,
0xb8580881104823cfed4b347816000ad31a87c10cfc12062baaf44d16000a9822292b609c240004f,
0x1cc001dc78b505717a3e1c000adeb51406d0003bce6b80b850ae866001d57841016c000903bce427,
0xaa01500066c54270cdcd20050ba1b7320157701500316ae2b913073b505d1ca4a200001e45717a3e,
0x9c4b160467784d2211baa0880007873f38042b222000a99d4ac810160001605b048181c0152911b,
0xc22a03f4bb6b5c1a0e81394930012d393079dce93caaaa20982ee7124c001c4541c9f4230002921f,
0xa20fd3ca5ca549837a712e000c2293a50c73a57f9d4b8002996659a24cbc3026c9ba6b2609300093,
0x1d46c7d0317d984615ca24ccf448b8c2662394f23f4bba234b4be94054002f0c02e12d390f1d2f07,
0xa35253b68014400054190845b2204f11c5108b1685c58044230cf3971f3f0b8f82323b8e8771e0fc,
0xa80fd2edad705b0a04930002212de58583e22000cf05133cd3a369c390510030998a5f394fd2ecd2,
0xb2dfb1b0771e0708aaea0605f1384a7e643861a66118524d313c0edd6a78c1d9a319529c41500308,
0x2b6629e47f05c000b02d05c1b070150e43ad12a676b1609c33ae0102d9b7734212d45122073d471a,
0x6160361017c20bb2e2a0681aaa666f43c17001c16c289a297e2e0003c0ed9e3073195255671c315a,
0x334001c4541ca4432000ae60c060fa0a1e2736180f4b50f817b72051645490817000771e244bc854,
0xb04d13c0edc1e78348c331a5c36400c20c6344e8a78d23566034400c1e78348eca34d10010f43a67,
0xa22806b8e1000e43b4e3c1cd8378bb2f66338000a22805ccfe9de781fd399e4de000187884a8282a
]

private def ch_2_1 : List Nat := [
0x1144ab8ce7000d9ba41e72c2a8284a78a4d383082ecba384eea84d83426ca659a36400c1cd8a50e6,
0x614d90003a32716ac5daae073041d205c2b3220580c771e07519c6c9118539cb536417001cc0a20a,
0xb1cf4002ecc4010ac04c322c71cc63816441e0f200316ac74d7687332010816031dc781d467910d9,
0x15d85c4e05130771e2e9400e13baa1360d09b299669020024d92c5640000c6dcb076b0c504c1d4c8,
0x602a3c85415d85c4e05130771e2e938308408bb36400ae2100e104000d90e050788ba3d02a3c854,
0xe050788183804cac0dd042d07202ac6c641d6f14080032319b1c781ce05380000acd90e050788f4,
0x1b2448a98561105390ed3c3079e0d8554c6c32635f8bda20d9003082ecb8a81a06aa999bd0f41400,
0x8f9f317859b0106000cc380dd130e0000d940b16d35da83073322b9040fa0a20506314860771e05b,
0x6dec8ba2e31c46cc010d000d974810075da75038140183802b4184c322c8b1c7336400c4cdd1c454,
0x8144c1dc78b8a44c0052434001c454bb91000316b1c38150f23c80074810436c7150727cd0d00073,
0xc4e05130771e2e9400c598cd83429943d9ac32a75f8f2001cc0d21d1144a78818434283c87344313,
0x1f4b5311da753080e050060e43b4f2748e00742b4184c322c8b1c7305c004082b3d02a3cb101cc54,
0xaeefbcc5f7de4269985610d9c22a02ecb836400390f1c3155593079c16d6328a3640005d04434d9,
0x17df77f05d69a44615842e0f13c30c9fcdf318c39d65c3acd5a90e000308a80bb2e0b8001e8ae43e,
0x730102dc4a1403d1343487b16828c8874730a0f8b19b719cd9382280aef21e05d7dc1700063c62fc,
0xbf15c50f0d3c800390f13c30c9fcdf318c398e752f569a28e000078175f73640005c19085d4789e0,
0xf09fcc698cbda29c1a8d0e4832aa69c0955fc380e000308a80bb6b5c16c289a2a815ccb362293,
0x9fcc698cbda29c1a8d20a69c07f0c33ae75400000e83eae1e83c8e43c4e0c30df3800081af50a0f4,
0x610527d9a63d0e04121d844f25c8e43c70c37d0f4672aa6d00b896cc1ea54ed239d5cb3ace0000f0,
0xc328a43dc0d690000019085d4789e0730102dc3d13434322c7b18731d4673665418f18c0e440ad85,
0x2632f4874025c4094c72e621ff0d48a96a8cb221c00a669d439060026321e5c35696a8cb240800,
0x21c821f6792a52ed690f43a984340040a6321cbd401272a6809e0fe21c002ecc63375a701c2a2502,
0x9726340d0d0002b418d06810d734b5078ed72e783190b98e792f4ad5c9008750a434000d0f487572,
0x3993840114000d03611fc1f3459d14000e43c10d2a3030a02a736f92d41e3b5cbb7f079e14b360c6,
0x6b5c1a0518000eea84d0362999b50e460009e28049916000a8c0c283e82a736f92d41e72edf45294,
0x4607d408cd6bf5a4340049502460ff460006c1af39aa0d6aa16990e7da603612500116461f669aa0,
0xbf0e43c17241887340f200104130c8bae4406185751e216c100f6039507519c6c6110dc20bb31914,
0x4a0003b4a97312ed690f43a984940040a632f50049ca99e2803f9140007d2d5cc7d8343d1a6c60f2,
0x4a114c62dd4018c9c95a66a62cab5a219c04da8521800a010049d00000d045114000823ea7982972,
0x348c630e5c218000acf221b082ecc6462dd69aa06b5c16c281408ff21800390f0419a049678318fe,
0xe8c976ab8322eb910100618580de21d4671b1840f65417c862a028736182d43e794d13c0edc1e78,
0x31985612719899a33e992180074c27ce6a605ce07b486c5ac70e8c84104c05c001cf1ab9c771e10d,
0xba849380001b233192ea21b191344e1261a3800008c183c1cd7545bb74ed2d83a13b079e24486152,
0x86de62d970cf0d29e29c504cf9891400314bf4102310d0004d13849868f20005f38235150c818643,
0x16cf2d10c809e358a86a45000c65ce3b7073c9e30491413041ae1e70e81dc51140010d0e43a109da,
0x494001d476b4118002baac82a041c8450001dc78c6035381141b2331d6ea3c886ba4e000114061e3,
0xc58591d5fc4a000461253c9dcc66b9040111743a141e1ac8190ee3db9c574940078ee80483b0e514,
0x909bc61f0d1cc0008c1807de316cf20e43ab73168305e164287edcd08531001250601f16c390eadc,
0xeb44a9b1676ab8ae4732d8f21304278ee886c195c2e75c4453da16988340a0cfc6110a74698d49f,
0x48107708c3c84c8e9144c80015c5e1ee3e4a000381284c47316f1443412041dc3c84c450e000039,
0x32c001cf081cc00509414e13ac352399e6427d38000f6c327c2c123c3538000e41cc730005bc510d,
0xd5cd2d73c3829e348d397c73000e4380e0002e7ba073116160d318af0694e24261c73000ce32e99,
0x520001dc78ba6ea3c932001320e43ad12a6c59daae2b9040f213042325e379a1b2d819b2ccb1ccfc,
0x9ccbce5e23c8c8c64d91cc001cd184c9255205b04819c6acd09f39ba08014073000390eae8ae4f2,
0x320a8b1cd9bc863c0c34734212d41e359d2c1e603e82a3b4ee319cb9ed0c40e5d200001cc1b74c17,
0x38000338d6a659a665989b2708d58c1b22a40c0006dd305c27338dace699a99d4789e0248103c83d,
0x494000a0fa73618084b50f8e04c605380001dc78912dd6150305c1f381e512a1b0f6f217e3561105,
0xd185611a6734212d5d240c86a83082e1ad705b02ec85a0473002dc7f05d07e2d814630870373034,
0x7c80000730608078dd516cf2040110e43ad10c8c5ab883027381b78e867494771e303912dd8b705,
0x72c2a8284a0f2546985f8d584218ed3c1729e27942cb800308a80bb6b5c16c281408ff21800b01d2,
0x368d6a67079819a665983b4c69b2708d58c1b0e07803dbbef00f8b8000b69e8e53cd063800005c1f,
0xf25440800782050f421730340a31882c6312a54408001dc78912ddc618516434734212d4802e0ce,
0x16cf2040110e43ad10c8c58272e2dc1745940a282006308718734342e0004081f7f1cb1902a8284a,
0x7370c99d84148343c4f5319f69ed982f6fc9bc4a564f48454d9753c30e7a72d7542f0d2000078dd5,
0xa61030030c99d3a42f0d40c00815fc2df0c99cf13d4c630e5d9d0d43b2a4408008a08018c212de44,
0xc36615d576271252ecc69bb0b535373b29f4c4009ea8c4f1c29d2a23b1b0419250010320b0d4e53a,
0x2a40e0a56548001cd7d8e70d19a664f4bf15940ec14c667318c39d25d3b0eb352964c4002087d,
0x2087dc36615d49c495c12c6a34940099cc39d25d3b0eb35296534000e948b041e7d8e7662544c531,
0x148b041e735f639c34669993d2fc565252ecc650e6ec2ccdc35a94dd262c4ffa8a816c0ff0014d,
0x42800079cd7d834666fc49559494002ecc6c2ccd4dc821f66d3589c735f60d199bf2a25657bc349c,
0x2710ac3267535273f90972d0b4ea86709c0a309c0007d3ea06495cb40d5987434429cd9ecd63bb07,
0x366c61d467201021dc6c91185610e79509c390f041880001312709c0005039d4807ac139c0017cff,
0xbf15954707a493b5d65da414c27000060b806dd305c27338dace699a99d4789e0248103c83d322c7,
0xc320b81a224c15914ae254707a493b5d65da414c270001dc6c39e54bac5f084b7736e2c30343d130,
0x944b80001b74c17b1f1309cce32c3dce699366a67509124810b187519c9c692dc815cd660b70d028,
0x2e03d0f21b3fc00338cba645b0e43ad12dcc582717459662e98d4632e03d0f21b39c00bbe400f852,
0xe44ab9cff000b5cf10aa7b06390e33b4b9a728033cbb98925000d234e5f4280016df80eb4417427,
0x9de4033d7361662a20bb4ec00066e712a0a0a82872dcd495310007519dfc3fc19495cd0d428ace0b,
0xc50390eab84c6dc174594edcd7a0350a03e82e55128ff000212d6e77ed0a12b3ca7a1b390ed0f69c,
0x2d8ffc5acc0e85009c5bce419b9cff000ff18ee9c605d0d6dd73419495fb19f140e43a4c4ff000ff,
0xc35bf4ec003b5bc5c2799e10b4c40019061182363fc003c8c8271dc040113fc771e2e92700039c17,
0xac925131cb8682a88eec4c7082ed925053ba650f4399a33503c2c816a17dc3f0939531000cf44f09,
0x495310031492d0d074591071152000c58380e931c510d0744c106ae4c4001b0568ca3eb64102d8b5,
0x1dc784c531001e37881bce5d309d4e0001706de3bab18ba4120d5cd3fd311d5480e43a109da798b6,
0x988e45c0cf419480015252075ba03b1221c520000e43a109da798b64955200148c5069075fb52000,
0x158767ceec2d82a0a1cb7352552000521cd0d428c62bcab20b1a4102d848acee7ba042bb5874e308,
0xbaae91bc6f00316b32360e03a09f14ce6e83fc6f15a405540052316b30380e827ce504ba04c3fd0d,
0x2714e0481932c1706d31520c8770102d9551bdfb495cd0d42882eb30e43ab9de81146f000671a635,
0x9c34116f04c400b3427ce6e86dd1a3fc380ea2c8a1041a065159f390010132b386834116f027000,
0x1dc784cb18ba4ff520751b3167fc380e931270008eacb23010520001586c7cc102dab24944c7261a,
0x19dfc8a063c62e90d05d736dd494e7000380e85084532000771e2e94c40053812064cbc681706c9c,
0x84254ca9936628735e818c34910527d998bf0453d2110f817001dc0453139e3b05c272d932c591a,
0x7b5e00646f002b8ac44b1bc004a0730ac801bc9c3c8c88e8e706dd305f13b1ec809cce32c3d6dc67,
0xb69db1185213ee2bac211cc0008aeb085cd0a22214ae21183f95473001d309f39a98221bc3a4104b,
0x10f144341d12eae27000046a6231dbcfe3513d9855df819080000671d5f81785d663190ac73046a6,
0x468380e84381b1409c1071ce7002b87a20a0ec3f0f31581827468000849cae03bb72e7178e70003a,
0xc506412c10411c809c2ab3880000ce32e991cc80088e70af19ae45d0e03a7e2463fc73000e773428,
0x15d4e00319ae45d1c8380e8801d5480aace09f394124a12c80000a87202704315ac83b5200091a49,
0xb9df817955001cd46828554000e043539cd0a2ed8185709e5571c3b042b2538000841dac83bb9e42,
0x17a3d200000e89cc510d7341012c2871d0409c9c000671d5fc5543a5394e002b876c3b2d95508525,
0x732001104aa676f3f0dc39ce44f09dc70aace3fc7594c73000222002b538e70649cae03bb9c57,
0x38a93a115b5de9427000c5acc0e03a13c4309f398404b43480956e719468085ff1a00015c5e8f480,
0xa4e95390a9a00a9000e7a64ca270e45ca9cc34e9573092700033d13c270d5d4e700308a78ba500e9,
0xaf5c70acfb7241d734f82707e2f0c0510a944e6197a66264990029932a5cc1a5e9acba3a4e2571ac,
0xae2b90ec4b0af152021b09ee70f20e0843f7a0990003a10d3287c2712f15b3b3e872b2064cb0431a,
0x231dbb6b3f0dc4613eeb9502117ee28d4521cc001a0732641104aa62333fce63b09c680002246c99,
0x39c0081a0909ca9002134c827270000ec3911ab8ac843042ae232da076e21486a8d4990001104aa6,
0xfe065000072de50a83f892160d11b0003810c9c2a42a0a1cb73421bac5717a3c7d0ff2d9f932d25,
0x20400294a6a8698279440032ad6a804b94000140086eb15c5e8f07a17df946ccb4951b001cd7a028,
0xc265f988e56f4bb2e9404388138ceda0140002a0711c15129e262ab6b30ca6081499394de89a1995,
0x49939a130d6599557a6e23c00395bd419264e53729a86a710923e6020481001723b6795100033da0,
0x17a3c1b0677e45f91e2232cfb5029943944c20bb2e881a4e7769d2e23d06c2f2f42684caf2d1a000,
0x1dc78c642b1cc22264e7c5ab876eb512c102d82786c3c46e1f839b70fde8858212d434baecab4c57,
0x9e7552c0fe41a8033cbb9888f000e938a774b96da128365488001e62203f0d248b286c204003c868,
0x3f06c19c2b9203f83aed3ecf823f082ecba2229e328d3caa99c254a39694a016e20400390e35b277,
0xa2099000e45b170418cf988bb2e93f5051623c0088a2117c880021f6df1ac6c5717881495cd0d2ca,
0x736e30d03f3f1e53d08fc20bb2e93f50499a650e32b0ba792629ce9a0c8f000cf52b09a50e55f16e,
0x25a9ea80a36b681264005f0a5a269e70498a8268664a6002994399a9830b9b9174dd6b2629f26400,
0x2d5257983f922160d0fc264e45c0ed41a7833d419888f003082ecba5049933f0997ce5458a6a854f,
0xad44b040b609e1b204990d028b28fc1b0671d48f0ac81001cd859250fde6264002205761584bac8f,
0x278421112d0d23dcd264b649499001f415b1b0a8a97202b264000d0283f0a90ac8f00316ae1da,
0xec3911ab8ac9e910c1d79c81001e2064cb204380e84379499adab70aa0971c2b2d8fc4943573481,
0xae2b27a443075e72040004412231c7cfe3b0a82886481000771e081a98730ec391221c1cc0008881,
0x950ff2040095459c58384c8282a4a80ac73000681cc81a99e220022066e71a0000ec39ce44609c81,
0xac990aace3fc7594c810023bc14722640078b15202dc3c827b9c5d085cd1cc431031686c590f1fc,
0xa7b5a43099000e45bcf0d690f990cf3729d264002043b0dc39ce61cae2b209c4810c10b32ae71f3f,
0x6c9b199c8963677264002658e29a99d69125bd77a50990010f4325d2980026708318c450f556c5b6,
0xac82712043041e7ab9c7cfc2bc16540a0fa0a8ff17dcdbe6d30846cb7e35264ce558daa673443ca6,
0x37000c32643c4dcc2267318b0000ce368dba670c2993040677394f3a74a60003b0dc39ce446872b8,
0x39c00d12b5c503810de5ab4212dc2b734310a22615d8561254298b043e99d68cf709af70262a24bb,
0xc5a1b19c750f0887e6516158469886390f05c90633e6231943c2f0d488e9001cd085e510c3f10216,
0x3a400370280d4272a2ca0ac6c72d0110c403a61b3395936a9940d0f370002a6080f101000430fc40,
0x368db3a4e90031184c9c0d316b286740c0010c40c5ab586c270f1b7849f917b1a2de67c30c63c4e0,
0x3ccc627a7f9e0f12b2940f000a650e2c8e43c1062c800382a02ecc69b70b278f3a527c2c8b2000ce,
0x40c4310316ad61b87c270d03c6deca849f919cb81785f69b1abf8b7152223e0e92c0b233f0998a5f,
0x1bc1b1a01807c23088811dc78265e2750f2040b639cdc0f02b0c705b285e7e4ff1d63cc583805400,
0x16a440f0001b200085d20b42a2a02b89e2e17c230001f08f17b3c3b75010b24671d5fd05c0005417,
0xa51b03d5069f13426400368db408810022dc0c631a0000280b03321c8b23c9306c945e002278b863,
0xa50c63d67c9fd342e0003c0f19f27fc317530d66a5e753acb2002994390237c99390f041899002a0,
0x382a137cd497468000f53ae75380003c0f19fcdc00099340b83c0f12ca7c9fef530d689d4b200308,
0x3727c30d689d468001084f0dc334e0a66a1340b2001b77f0680ae2818da6c60812c9083e5014f0dc,
0xe868000c881604084b7165cd0cc341a0282a20b0ac361290172e541906369b18204b2264d02e0f1,
0x4a0c89120b6144a9505f8e052611f57f9a6218e43c17221d063408100315b708009c5d1a04b412b8,
0x86c20b8318d037e9999d0e21800390f03c4dc41a7c318c334175988e025697218000a0352a440,
0x348c630e5c26400ae0580e858000a88302f0eb03ac84b21c00219083e4dc2a53c382a137cd497486,
0x21f030a42f0c9cb2c9cd0a0344cab521c002d499368d6c1e603b4e8318c39d0b2000d13c0edc1e78,
0x4d3099e95c2170da0cb13a400318c39ea745d5739e68c28ce90014d99cc63440016f18d10342e000,
0x390f0a74d1000d12087d2de03149847d59a3a5083e70b981013b13c9d3062ec989b8d1000e9c2d26,
0x21a6420566c6881000b7216039a18443400420f9c2d01438d54f32aa6f063ad02000ce36a99248d1,
0x2a5732d0283e2779f1328392f2df1612a0319efcbbc5f218004391d3572aa6f09988eb5d68f2810d,
0x2dc853a603a11952040043881a64d020400390f0418d040881c2e96318c33ae5c98e622f51153287,
0x438d0a6468000ec4d29ea4d4c214002070b498ec4d29ea4c9a53294994a9398c23e287708b49f082,
0x780100f44d1a0771e05812d2832244614870ac2c0d9cb2c9cd2e0d121b082ecc6204f940485c2d02,
0x338dba66674389a000d437e5d21c00816eb1e0860004a1420a21400781ec064507b48100018789d4,
0xa5e965d4b149a7aa0c8d1f184a1277c512ed10b4001083e5011013c4a0c821486065d42dce021e94,
0x23b0d2cea3498b1a14b100077911852d087470c29ecbb23b0d6065417e38bf052b893f5466c34400,
0x1b46c0d1f5bf198248002de64c32675715a3d4fe346dc81059664b121e5d2d14c908b3000c222a7b,
0x1b4853231609c340a20319efc8a05f2cc00338cba65d41610e2481012d28320d92ce05bae031dc4a,
0x354000884b102b82a49c0a0d1000b41e0b3bac10141db2cc00816e7320222d0001dc78bac2212850,
0x4726f2c6386a86c7f8d500294398f53827c3088a5d5344ce66a2a9d8e097685c01b2a07da867fdad,
0x67cd500254128501b485c58270d028bf1b78a06a7d8593a40017cd5340d437c87a7a64c308a3ad5c,
0x354d50010299f0b37d34a527c3d5020010e47699c24d04d2949fcf5408003f88d238d54391da6669,
0x664eb570b121c00a50e63d4e09f30c3088a5cd3499a89a749759aa03d1c1c503a0f9e8398001dce9,
0x357157de0409c592c58521d0e475209a487000873988700240910632c400340d437c87a669e9930c,
0x81027165c13d3140e83e7a09a0010e4772aa6e623808e22b0d9a0a02480026892c20bb408fe2348e,
0x9f1754d27f418fe24aa4381333088a98cbb23a8ac349759aa39509a1dc5f8e06c705ff23800c55f7,
0xc30db37c8e1fd083e67f4053c38275c28a72f507a2a0b1f1729e56c7a2e20e9b56c714888521f000,
0x12cb83213116f157de040e827164637a2ef0f8870001e734d14a0c82cc1975058364102dc87390f1,
0xa588e0004b1308e21c002043d1347c21c8e12cd1ae1cd0e81dac87c001284c4b42380006421161cd,
0x28a792580024aa14726497c9e250004ce7c9dcac24800390e33b6774d13341a783fa802ee622511d,
0x328d2a665f984952540025a944cd36a10960032a388caa78970011c47f0997e734d0d225a9e418e8,
0x7b4380e822af0347341dc50561d5f32d4953e6ec88c601800023b082e8942094525c96427553a29e,
0x4a11082cb4218451dc787a2e20e86cc0086001ec7b43a08a1d44045b9ae11dc6cc0087000877b0dd,
0xea11089281944c320b47f89518000375ff254be81410187148a065194001dc6cc00950008712c4c,
0x4107c000781c3193244c450650002b0b03672c7c78b1baeab7064cb09c60079cd0d0860a1b7c5838,
0xa03521c7c000650884bae03a412b209c10ad9c70a07c001281f0781971913465003152d0273244c,
0x9909600308a80ba6949600318ba82f46064bc4870001e076eac5118218007347c375ed08928b502d,
0x2ecba6c1ad70681258003b7079e4d84d4ad9991e48e9526800258edd5277c1c824cd353629747923,
0xa8530340d8c326c5909a0002f0c83572c29720102d7141d46c19e4d8a888699842587f41c9ac22a0,
0xc075722ee934b561584268ed5c570c1e783d93e97150262989c56421c00c20bb2e942385053ba2a,
0x7b0dd205ed32c380eb19b40224a2d40b51421ee82f9180431421c001dc8679887258a187495c0029,
0xa465000151a06019419789e01604d12cc8c64d9180001f0871942212c40ae1e50e81dac865001e0,
0xaf4501f0290c0a821c00b46b76dc271f0000a03583468001e2751e013410c66b9b243a1d075522d1,
0xe08125b15ba02746064bc4870007c0a1c8042c91d46c800960007c0a4304f5b7170d71f000ae468,
0x1f000b26370405f882f109c9a00315ba02746064bc498001cd21c870002212ded2580021cc9d344c,
0x1e829b447c0006e1d2371b800d36b9218000e03a2607c0b49a1d467b45fd0c01e07486acc620ca27,
0xb464d40a000081141321302dc64a81b82ab9ed11e88700065064871f0811404caf7190b46eb9d48,
0x4c84c1a06800087260a073433268751b20021c00283193304c0b6b02681d1d4677f4a0000741baf1,
0x8006c14b15b724209c330f31fc7868000860e03a1a06f25865064650007c74c2721c19085e2781cd,
0x751e00404cb247519cef800361b05274edc09c3c1f000061d47801012c4cb247519f207f71d2c9cd,
0x3494c97c96000ed511ba42e7821c0073453b9c50215da0a010748860005c1ea3d8005314c0006421,
0x61887c20972ed432587e4f0983a2759d93a21c00c1cde349b0976a06ac9800096a79683a27725800,
0x1fd3c260e89d6764e896001da040b5b25d21d4673bc2a7f62e89c852a60a07863b9ee9172dc8f4cb,
0x772b32d49638ced6edbac1f0c9e0d22790f48cfe4250ba6f0d979365d489a10860030825c962ec7e,
0x1d4673bdfd08c1d08c00218870e8504cae7170791eadc8f64bb44cb618670a9fd8ba272a41d07ae9,
0x8ba2717c23000ff1d62b2180021c751b200204002043d3c88621c751b02380023002378ac5f21c00,
0x1942b0b0890d86f1f02308c00b44ef1907ab262b0402776b441b43894c89001d309c2321ae821c67,
0x5a855002799e1391a000195393da7d2b065002869f8ab19400391bc5c106c35131800018317b3c68,
0x771c791a00130283e0fb1705986afd87ec0155f48fc60c20972e99050468195934ee99664caa829e,
0x9f44ad438182c98dc1017dd471e460601932c2817055c6822154001d46c80060002c98dc1017c6a,
0x1571514c2721ae8800f219410b2467149fd90a3d07c3c10c3f7a03c001da75050066e7194001b881,
0x8ba2707c63155dcba4b616adc32d25154000884bb9c5cb723d928cb60d257693210c2a40455001cd,
0x71dc90a87c0002210e132a42a1bc00c542721ae83c85516467b72c906010075da771d710c55001fd,
0x3b5063d9129726334993c1ef73e09800096391705c5063d8cf98897003083133c42a9e258000401d,
0x11445000b6494680002a3ef1a114971f8bc30098c20c4509411a0e89da754a97ea1c45000e45c171,
0x1544521c678ba2717c3c00027d12b50e06f16c1832c7cb26b31d4671b1fd1a1dc71c4c3ca1aba879,
0x2d5da09000114f21382d0705b4c86876855001e2ba8cb1a0621e5c88b42a114000ac2c224360f021,
0xb248619dfd1bc0007c1db24751d31913055088243c9e232c68549c887c2a154000b41c092021443a,
0x8ac6f000551bc7c0b5b77f46916751934104c9da1540021c8619dfd1f000088e77944376ab504033,
0x494cb1f800154740a719115c8138b616d2532c45001fd1a45919ec9041da75c3a10e4b1f00019075,
0xb9c5c1e5f932c68769c84c82a14400116e81f82a0a53276ab92d8b53c81c14445000a87204e2d85b,
0x7c1db24671142209051154740a7197207e82849788cb1a0240003810ca90cad21887993c7e002e8,
0xb8180a86eb50240001f076c91d474b47190c02e3c9e232c687202aad2d408879ba8450006fb447c,
0x60190a2b61b42e1ba37b506a1ea00114000842409f44c56b50e0451f0641d47ab26530406d751c7,
0x42c919c52c823d90b1fc7a2e89c5a18ed2090002042d0cf44ad4a4d4c5100027c5460b2410751c7,
0x162dc12c5d96ed21c43c002b3aec4e0f000c5ecf0f024734451bc7c8031d07c51c56e814c330d065,
0xa750f5770caa47d28f540cc00789d413810c5045002e8194100f01807edc7f0590f0000f022b9c19,
0x6dc282a0450601932dc8b9c102d82221714b2a0baf0421a5e6909874e308988e45c17133cd3a669c,
0xc69e50b42810ca88284914400116cac1435108001d5b70a0352a0fc114180f000c54800cc340f075,
0x4cab5828340a6d3148000a03589a0a615840e04393ca9298b043e99d68cf701af70a62a24bb14800,
0xba8220cc000601f789d47e4b8040b61705908842144b7148a8c1428108001244e1482d2905200052,
0xd718b2810769c70e04323c350031bb4c350d132ad43c000331e0770f0423f0350d344ad4384ca11,
0x756dc280f2ac82ebc04049407140f83a7a03c00022b9c19788454690110c3c000770f0756dc28,
0x1ea530f4000cc2b0b03672c1f0d715200340f31bb4c7118c698a028216e796c191343db72541743c,
0xf8001143e32d520f800bc7140e010768420004913afb0f80009c300bf44c56b51b4770e2d319075,
0x601f750457e4102a05cb2acb0a83272c51000641d5b78a82d1aa380c8420e9da0f8a8c642a2c9cb,
0xa70b933d00988bb1480014719114cb1484e13449c50420405f2325914400c6d520a7147201014800,
0x98a7233d9aa6453001da751c87d13232c2a3e4fa611cb258e43b452310bf98a5c34c520010acf306,
0x59e9e52e5f9851e180006985315708a80ba6b5c16c28116800390edd5277a21492be78154002ed8c,
0xa6c5a000cb1a1cb0a488151856105a91c60390ed15754c1cbb5254b98a7833d6ba70550009420b54,
0xad022148000b6f31545b10e0a0a8fa72c9242b3cc193e16a6499ccfa669c244e4250550010f4872a,
0x154e43b4e3a2280709892eb5a9c99a0fc00c22a02e9ad705b0a04550004e13449148102d8b515470,
0x2d372c320c8003f3190c85278aeac6ccb08829549c8040b62d468ad2e00b43f222486158469853,
0x828430cc000cdcd0843e144671b22a17c3f0601f789f9170320a4a81384916c227971a10c2d82832,
0x34c3f001d47e45b2d8b542b3cc18333e89216a6433d1ca669cc2999668e45188b9c0943583e00208,
0x422081487d3125c98d50486670f800144ed3a29e3495098052002799e180144002588e310bf98a5c,
0xba422bac5c15df9b68cb1a03e0004e125040f932ad1da088b616d2532c3e0003e32c3f1fcf930107,
0x781dc320ac2c0d9cb07c35734210743e1d47ac505313845548cb0c800ba6eb08853002d3c6c3e,
0xac3672c3e001cd0f03c00021b9c220d44e1945b040cbc506819dfb0d40078ae832c641d55210835,
0x3948a20d09a3927a0e842a85300096390eda727733d3498a649e0bb2110fa032a13800060cbae468,
0xe83200065140b62d43eb705d165fb07d0acf2b914f060ac2c18c858a0fa138ce35a99a73073350f,
0xf000798434c5dcd6ee804036463140d4000f432c54800f0210d6e70885378ae8060641d5dc1083e,
0x1dc7bb9c3d0007615ada0f0007881832c3507468c51dc08ab40f036c6c7615ada0d400721180ab1b,
0x138ce35a99a73073350f390e522883a3a7a49c8da0e842a83c000cb1a1dc0f043b4d010fcf90f000,
0x1e2d00601f16de510c3500080b9c3e0002b0b03672c1f07714ad03c7505b2d8b510d0acf101c18fa,
0x338d6a669cc1ccd43ce43948a20e8e9e92723683a10aa108000601f16de510c3c000351403d0f03e,
0x32c687cc56b4c3f1fcf930107422081487d3125c98d50486670f4007505b2d8b50cd0acf0fac184e,
0x744175c4e0031bba0361e2d0108001d8567cc3f000501243d0f8780f2d00ac2c0d9cb07714ad042,
0x88430fa1123c22000210d43d7881832c421382b0d9cb07468c503f0d400b41181e05d1cb1492810,
0x131040f4000ac2c0d8221243dc54270d132874280cc33000787fc6c1aafb0f40078ab7064270d2bc,
0x29e390dca70c633e6210800c548009c3496d321c4540a2260d0000ced00cc001e05d1cb1592827,
0x48d1943e9933e62c24c64d4f3a4a7f4c034000283e13240e07cb042338db36a9c5d2673927a31842,
0xcc1807de27505b11450134102d8430f0b70d02b0d9cb0cc000d077108a98943115ad30c132298b0,
0xa532088290001807de27505816c50040b612c430f3142dc3d0d078176dc0d0000ac3672c3d0003d,
0xcc340a42b0d8221403c4c443270a90a00d003152003e09c1916edc10c730f000b4078c554809c28,
0x1807020090280b0300d0380fc7326c9c2604c14ca3290581a17aa608c1b090150cb160e03a0d5cd,
0xb3acc190751ea53088001e077b4d5408ab2c50110fc22000100743fb8a381a822000010080301005,
0x460641eb1491a53040591404a71eb8870f90482d071d58bc47d1617088000ac2c72a1c1204a11022,
0xa881d0001104825cfed409000b3acc190751ea4694c5d1404aae21c0942c0b6d408c00088fcb3acc,
0xc800678d0c252c4a4294329e38ceda00290032ad6a9ba00ab0a400075ce3e147d219f6834a5dd79
]

private def ch_2_2 : List Nat := [
0x98a63390ed445a269cd85d2a79f1c50c8000cb3567a622ecba0a432001b34b27c9dced2b2a0a8561,
0x9245f9041dabb45734321f433cd59e988bb2e829074006cd2c9dced3baa0a85610cc000c8c531308,
0x31c519713e0cc0011843b86f51523c9045f0c8000841ec687015c43b582900300c0443170578f33f,
0xd400698930d0003912d3c677c1d5352c33c30df0d0a53ab0aa28bd0cc009d69f4f9789e03400082,
0x4a070bd419d19dd7da43615840cf082ecfd31c3559e9e52cd454260a513e38019002774a680a21ae,
0x12044b886c1aa3806400c66d0134498702d0702419ab8ac81071cf9074751b0670a5ce3e34572832,
0xaf0085443074001907555f002844776e1712028870240b01d0002206c231e0770642b0b1ca8701e,
0x75446865de0a021c6acd13cfc76c2c1221c0640006c25076cd3042d1221c074001e07707716b403f,
0x14043ce02b0b2f48e46707400c59db19cf20b02eb4a310c41d000150c02f066bac6c11049c7cfc1d,
0x9dc1d00022c367944d2ba650ca7a9c39022001725eea0088001d06cbe2500a05f189f415b309601d,
0x7f1d30a8fb8705cb34488bc2176c2b7785010dce87e4e3e1a6088ce56699c350c5d52a97a9c3012b,
0x7fc2b079ca090001d4ef8d02b0a319cdc4887023002ccb38750880075446076cc1d467cc2ceaa1f8,
0xdc39ce42706717bfc11049c70741b74cf73e4221d06c090753bc23c0a34128f88701ccd812002d0,
0x740007336064000040200c040140601c080240a02c0c0380fc7326c9c2604c14ca3290581a0343b,
0x9000872391204417e5108c001d4efc0a340ac283e32c0661c1204412a51c145cb5586cccce55b34,
0x317bfc110942271c741b0f90771608c2c0b41c8ccf8d15ca0809977eb47f850c6e151586110640,
0x71f3f3e42987048112197782807b1a7284f0af030a8000b02d0731a13f00257038cf451adca08029,
0x870481125417f430a305c682b095caac82004400004080240fc700d0ec3904011ac810002ba04425,
0xc1701c686c0863377b45135ca7741f0a80006c2a140110b41c0a701084251b2c2acb45081ca0a400,
0x334c630c319d27a3b1294181f000e43c29d0c400264c42ff0898a5c390f04449ba742e0002c0b41c,
0x756d31184f0aa1c1225417c618e06c07dca0adcf8cc280a00007c207f821ad0283ea330b8ce36a99,
0x310c598b0898d11454ed360315d09f9f292604290021c1204455340c6c111281100316b30781dc29,
0x6142bcd5244b2839dca30ac00444d0c26944a4ee2ba880ac003b4f09de784b0c6cd6624442a0007d,
0xa185c46c00951d467c6ec3078290ab082ecfd0aed60cb35a791152e5f078004b1679dc3200184,
0x1284d3e30311840b1251a645f905840d0f04b4319e090318c39701b0034507b01c686c1d421b0c1e,
0xb41c06dd5b4c461d714c0420285ca85f450440006c1e728200bab2c51df0946c1d467ad09dc6ec3,
0xb3822193149195708059729fb0841b70eb8ae850044001184f77a17128f88701906c001e0770442c,
0x280b0300e03f1cc9b270981305328ca4160680d0ec370e73909c120601071c15cfc300bcf90a011,
0x74cf73e424089d51d06c1181d942f8cc31608c613e04f0641f728010000100803010050180702009,
0x1807020090280b0300e03f1cc9b270981305328ca4160680d0ec370e73909c120601071c11bfc17,
0x10080301005
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1, ch_2_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 1117 66 0xef24800000000000000000000000000000db12400000000800000000000000007fd900000000204007ff83ccbbd5c023007181473a0196e807ffed25d00000007ffa810600020000210340c7fffff8204357b8007ffaa103d580007ffc4c77fffcbf8005fefff006d40005fff7a006fc000756f80d67f000064e780fe7f30003d3f000034000008c9dff6b30c0000881cc642bff0000008b6823346fc07ff45faef0000006cf65ffff40000036801786b000000703074f438f3000703074f43cf3000302034853073cc070042b677cc30007804236f3cf3000100023277cc3cc07279ede2000000224131fb47800000061dc1077f007ffeff3efeff00727fbde28000f8004190c3874a0a4221256387421dffff
      ((Nat.shiftLeft 1 3, 0) :: (0, Nat.shiftLeft 1 33) :: (0, Nat.shiftLeft 1 34) :: (Nat.shiftLeft 1 18, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x341bda31b246219615bd47717af4d080019066b0f41000851ae3f19630b0c78d0000b06c921485,
0xd0af4d0c1206ac7c406bd100019c6a8c34200340c402006b428ff4391c671aa30d00001184876b43,
0x66196c9d180021481196308f4771e43db083207eb68101ad140012343c2c1a193108c4781e000,
0xb1ef61945ebd7440006619631b0477d000071f15d03448fc78bd345c402006b468c077b060418878,
0x8c0771e6c1c2ec318848064338f64b756b57603d164580b2f8bda131f87e002f412343c530b04864,
0xe83b0f0781fa3fd0af411b43c5012b1c6c1aef5c42421745e0b248bd8801ba141e000d1342d02f5,
0x1f8380d9c97202b04b43bd0671aa311c88482e1300342bd048d0f0b04ac71b06b8c2111cc7e001ca,
0x12343149e58981c14de7d1c000af451907282f45002f68c4671dec118a1592c18131d2d14008fee7,
0x8c3451dc7971ec1b0c62072048141fd14000ef4772012d0ef48643872740d1748000430da1786446,
0xbd63dd2463bd24d178780006619461936120adcc061d21184c8a74a002308f47718ac1d2400d1340,
0x16c5c8923c002f4d1343c503e04a3cb1c621f80012447abc470030c1e3240a42484f481fb450fb4a,
0x8c400bda3117077c2e31000641ca0bd00001fb428f3408c077c2c5c1461f8f0000f03ed246693457,
0x1ae4b8c4008c43e0e2178645014452d0ef1abb0b048621ddc8aec4307eb08c4008c464c2c5c1461f,
0xd10000a42484f440003b0d9ca720248f0008f03b72b240a4248c6f412343c2eaf0486016ac784462,
0xc530babc1216ac71b06b8f230bd4731785dd11ca0e83cb22f6069c70b2ae7b03d14eb009eddb646f,
0x25e3a52497e5851e31002739d50384c001e2318fee7d13420edcac9029092131e000bd04612343,
0xa333ca5d5a56cfd9867051f48001035c589bfa7848130a6a9626b45000eb55afe9813247b3ca5b44,
0xc08d05489a97924a32585d97751e7926800397484928c5dd364bb009d89a3f69726800bfa604d89b,
0x1c646268001405177629c2dda0f50d212f615e26d109a4010840d71d169dbfa78665204c29626800,
0x603d731710003b0e10e0da3c72b2404829093437249ac42ad1ac681344eb05da77c8408ef681c4a,
0x2134d744c08eb48afe96dab48e99d100040d34bf99c56299d100017858ada460487182023742b8,
0x7402381c71918538890cd108d5134540103d22903a25a975235c400588eb5626bd20009d6724d745,
0xfaad08c1fad9ccd0c1c5c400ae03f722ad0484d77ead0002b5c6f60f90f8f5cc061d211ab68a412,
0x4c68a4733ccf73ed24004d5369cf44001ddab81c0faccb246bab400c406b1a30eb045f2117183ec9,
0x83c1fab4000f43e436f67245843226d1349bfa5b4c92648e5ea6d134452f4e27cd2c0048124a673f,
0x4d74b670ebc0a5d4d123a674b002fe96d036ad23a329948b4b002add2e29d0c12071c8b303f1aeb0,
0x3a0b52da9ba717c3b67b97d4c334004d100a668a488e53669c9990433677334003a4eb98b4c00213,
0x2511b48f3ccf65dcf922cfe9625000335774d6759d10040c94a425a3a094002fb4414833675a327a,
0x48d26bee9b979104e0f444e7c250008f629ab846d0c5e06012bdace7203c43c7143224b4b4b3474c,
0x5c4501470babc8417ead0aecc1a0940f43e436b0bd85889a461c60807c23775c843344d26fe96d32,
0x50ddac528c0496d7568b3097b9d6ad0004817b0bbd8845c400140517b30b15c84bd8cd003240a424,
0xbfaad8890c96d26979134474da2973d1229ab4004c52f4e27cd340013453c2dec21173bdafb13182,
0x510339cab64290b3ca95d3800ab48e43629731440cc19bee5a755733cc53a4a598890b23345ab400,
0xd3a221345355f0b7b2fc96c84511725ec8ebda72975825b692d3c0048efc96d352390d97629730f3,
0x212f6131dac5012721d509c17ac1cc0f7510010c8884d14f0b7b084bd84c76b14049c8754bfd4000,
0x8a5cc13c33065d5162f621082b06f8202ad0010dd1349d4800d3d2456229d3c008884d13853c2dec,
0xb405014629abc3d17eb009c1f721fa0cc68b32d0003108886814ed0b400033750d443fd3eadd4a3d,
0xab42c062d00fd0cd3e2913c50c42b81ac6807e0dab40043752d125b48d26bee9b9791044f4dd3c00,
0x13032bdac321350002d05cd35bfafc511269629044d11d36d0002fb4414496d2697a9b44f4db4000,
0x923540003f4334f8f62913c50d4ec91ac80be3530008420ac1be080d4c00b425b48f5200012739d0,
0xab75372427d52290f75588a211445fac0940004d13ab0d540013c508884dc2eb02103db263d1ac80,
0xa314897300498b8a6ead001c88d0271ceb00f63d2006fb4a0805c9a000671aa4426af5251ca0f171,
0x2a27598090d4c003a9a33a753ab51b48f3ca62fc971012d4d43167fab4004d5779cea12c353002fb,
0x91b54a31b76d673a297b49a78974901cc004d5af9cf540025bbf923499b74065e44d11d368aa7935,
0x1aef5b205e17429069ca0f2f62683f4334fac23d09c801be48b385aab8c0d4da3ab6441cd9fb6453,
0x8a494121a30025b49a5ea6d13d349a002298a171250008fee7252f411848d0f14c2eaf04ac78f06c,
0xabc64bd8578985fbd6b1d182b8fc0011848d0d71071e66dc000ec3c1f9a3d265b48efb2691068c00,
0x48d2496ccf00244482994ca735ee8b9e0e73c4cf35a5f33c0096d5f9828b33cd63fd099de440030b,
0xcf0faf18a46218c48b06241dc57944cf001b7866290da3f172f619b41bd42b072b77705fae4cf,
0xf90d86448d0f14c2c12192f617a571a865b1ccf001a372b240a42433ef4d0c12b1ec81886b92ccf,
0x18c489d2c9bdaae54a13548001685bc3aaf1886512219ad4368f43eadef60cf419100033d8cbc64b,
0x122518905733c005498cbc64b4361912343c530b04864bd85e95c6a196c754800d1273bc6292c462,
0xab4000f03e72af18a42918d8cd504612343946240705879d520024433d355483c0faf18a46363354,
0x152ab58cbc64b4361986b43c505d04a571a865b1d52003449cef18a46218c46122c9ab8183d9d1,
0x67530004612343c2eaf190601dc59946b01782779af519612065d17481ab9c008661a12059abead,
0x309ced58006310d8f4661a86518488d1af6c384c1670f09f5373a02063540031404ab60682c745cc,
0x198638ef570025193467d5800d53449cf561906618e3bd5000bd84c60a75d5b46b263d18b5600353,
0x634a0006ad2aad0013554aad0d87eb9f540f03e43dca9d42909357d59829cd8c8f46ad295200064,
0xf353d1ac98f462d5000d4dce06418733530002909310ad9d2796adbd63d154621dab80c8237320f,
0xa6520d7000d668b5ed8a9d75b001234925bd680057d6d97759002759cd82d60008a757d584cd29ca,
0x1622717eb80c823b0c601de081c6ef1a2d5d6c90d717ba2e7857d3296e9948068002fc9cd5f4ca60,
0xad812d6b5c1a35619072b06011af540018f1a861d1ad50aebad717ba2e7857d3296e994835c002f5,
0x177568687e0d8cf001e6071ca0ec7eb9ef568c6a6324b68c00bd2190db540f90dd3dcac902909310,
0x6310d8f6f163c6a19544936129ca711790b799a300219868525480033d52d504612343c2c6468c5e,
0x2f69343c1a9ca89af50a453797540005e79af58a81c63c6572a12d49655628c6090b9e2e70008e,
0x1234314b0bac06418027d505e7981c7283cd3c9468d355cefc9cd2323944b425a595a3001a3b9da3,
0x48ee76310db423dd5e4d1aad0003449ce295cee70008e6310dbc75713144d2a5a72965b42d000046,
0xb9c002398c4363dbc75763c6a194612204f5124dc3efb9ca7109d5862a12d390b0b2baae8004d6fc,
0x72a3d0a462adab80c8237320883f4bb9c001334a72b5259558a31829cd38a291f47299cf33dcff3e,
0xaeae70fb4fd69cac902909310ad812d7068bd8641cac18046b1a000d5e2913ee7bda4d0f10f19c6a,
0x610f700940003e5c5b7bd5ca33746d3c180b1c08fc00866290d83ed3dca8fda3001520d87e68ed0,
0x9c940ec3672a260a41c15dc079af614c3eb7eae060680007e8fc94bc6ae0f062631ca826120a74b,
0xa424071c07985e17ef686a180fa4414eaeb7c182500033c6891051c2c64181a311b4314b1404ab0,
0xfc6862d0c8644612343c530babc12190940ec3c1f9b75c6f5ac746065c00682c744cd54868001ca,
0x188658f49400029092adafa3d1889400048d0f14c2c1219060720247283b0f07e8d571196f51f800,
0x3499816dc090a62a7b9c4ca33c00d5751cbc27721c90c8180b2ccd406b92ccd00357251ca0f235,
0x486b808cf000272fdd654800721c90cc2c7da0804823740c233d363e0f7bfa7862b022a8f0a80cf,
0x2f68d462196f51605533552721c90cec31dccfafeb81ac2374df106012808cf000cf0b0717daf8,
0x33f240a424afeb6af9c91ac121886592e02bd4181575033c00728cf19b41bd45315552721c90cccf,
0xbd74114ef616c5c92dec1ac2cafda300029092bfaf9c91ac620ae4bd045bbd971002222503d0f90d,
0x3ccaa52e638fc00bfa603cd61c0a5e2e90b52e7b868001605c54aaf17db7001c8c26be7246219433,
0x5c5ca68c272fe44bd46619635910006def6d05908feb7ae45f910000cdd586b494da7842d7dc0a76,
0x68eb009d7100066194618d6ad003578a45016f56910002318b33e44d5e291405bd58cf0003d0f90d,
0x68f494812e4da739d8fc2bd315f296a68db59aa48fc00bfa5e4c91f4733ca59a30030babc6017d71,
0xbd571172f6d0590ae0248fdca5c400721c90ceb80002705e3fadeb917e3f000338feb57554c17dd0,
0x2409dcac3dd61c47905f41822f68ff4996d5f37260d6c90910004d8f59ce3f002440f43e436ad,
0x1c608b412e4d8f8bfa73490af5ee7ea55102aa5a33400d275b96da346ca444664b400074dd608eba,
0xb0f41634601def68d462337240a412c406b92e02d401833400728cdaeb13060c204b598086bafef8,
0x188cf00359d63015eccd000cf5c6223349418061b063d188940003d0f90dab6f514c55911c8726b8,
0x1886b92e021301873a44002c11886b8564b0604c74a4400229131ce060cf182c1854625c4008d6bd,
0x8f03872b24ab42909012726b8d02f65c43d9105c16c57c2eaf8986017e3595c621a000c424418235,
0xc24737ce0aafc121b4390eb43bba261dc4eba4780002a0b1ec1cc00c30780e4731a07ebd2192503b,
0x5c6fe9e2733a58a2da942500040d016be94a30e92965b5c4003ad6d98094002789cd7b1f800721c9,
0x5c4002d90ba5171000941185e798940021943436432b117eb08983ab318f196321df0d9501277494,
0x6be4496da39812644d112a291d3654000e93ae9491000240d69e9af002fe9cce93ad719e09035b4c,
0x1c254252ba1785f866264334f2500079ab111836866ba000190cc2b729ec0eaca7010d4317140d01,
0x17e198990cd3ef1001dd7b01cb9c00ae85e17e19898364303ad3ecc71c20069dd950001cdf38286d,
0xbd800bd5203a6994c9706b2739e29c2d0e5a7af5002fe96e604c90139ca8a6691674fda72f50005e,
0x4409ad2800866b24374fd6b4472a260a41c829dabd4d6bdafe4c901a66ff556f5001203a699bfd70,
0xd3f4a238c0345c034b4bd38e93c6924267a9e5896240098a615b34e0010140a79d2c00d6b44bef49,
0x45ef568d20493499612e4d91c9da964c5150008e300d1745c034b4e3c6639655bbd400bd743071ca,
0x702540005c16c57c2eaf20c641807825346b2486b2e540cae707dc70e5892310c4561911b43071ca,
0x7288621c298e46e1ea0a1b8005c50140daf912603c4f3a51710021912343c2c1c191cac483a0b019,
0x1b8006bc8319060c482c0ae0a728700eacab0800b06c2219af0003207e5443171c4ab471c64d3ec1,
0x1484e7af4e000861c209d2c00865c011848d0c1ac2dd11906014af921870826f5002c20c86e9510d,
0xb070b2188712219c350cd3c7272a390a47a82b4e000190aef57290cd3ef5000501470b19060d2ef9,
0xd4800b046219615d4400d1b121906385750002b81bb4e0cc32c49af1934e0034e87c39bd712ad064,
0xd3eadc27111575d002af1685f7bb5c00050145eeabc5fd5000982fe96d32576999919d26e9ca28fd,
0x1b436d6b44b32fb63c654430e8e85a17c6a7be4ad4920a65326b2789ce9c5e8b43b4e5a7b5e0003b,
0x8650dd7aca0a9ca0ef5d432adc2711157500035e432ad723098d02315477b735e0035d7282a82abf,
0x8e6c30ef5e002beafc87d740062d0c726be0b087aff5400350d44831918d1834bbe75487c39d7048,
0x1aa4ad4920bda9934c964c9ad6b28925800b06c3197600007a1ec7c8e75f002ad7242cd747a1ec7c,
0x87d0d0e754d7836d2b5ad134172afbc482a44018d7f4bbe76020d8db320ab298f1946d07e3a745d4,
0x82ae61b45514eefa24004574ed4096c2eaf19060c4b4b0b2f917ebad76ed0e44e87c960004814619,
0xd8083c42de828390e86dbd84a13227252ef17c4d87894002f987c4ebd800ab5c9d7b09af82c0e887,
0x214850034e11848175e6d3800864364334fc445f16227d38006becb1934a0002c061d211a190db41,
0x12edda24001ec61d7ec30ec940034ba2494d1b4a07dc70e485c42f8d3b12ad3410a43b7288500087,
0xa26ba122190d90cc44658246db75ca8e82a1df108c839d38000eb4fbde321dedd0005517f0e79062,
0xbbc6d8282a0a5c7ac823d3800ae848864364331119746826dd1b5ca8e82a1df108c839d4000be712,
0xd3aad72709d403a0eef8bea89214007282a82ae61b68914eefd4000d3b50a245e1630fbe0390e9ca,
0x21c83b049400310be8661970eb0609b1c591b4778ca0dbd41ad0dce7b44a198002534b2175120c64,
0x1605e7575200289198598a866002afad448d40000f49619866002c118865b003d25af8bea89bd400,
0x9cd38cf800cf33dcfb3d0036266a679a668293620033ca5b620016f5fd73a0b610016f5ce99d7800,
0xd973f0033ca5b3dcff3d001994719a9bb650012147f63a0d134525fd90004e13aa7b630011350a76,
0x4851fd8f66bf364621a95fe7351367445139f36400258560a4a4a6d5af67001334c691d980044d93,
0x49efccf8009a26949ca4d9a99da000cfa68d9d27d9b3e0033fcfad9cf8009a36249d44d8e73d9c00,
0xd9c0044d14bf65f4e127bf36900219c35d58a50c1dc538c98ed933d4719acf973da113452fd97d38,
0x97d314e1274873d36d9ac06a26236700364cf51cda767d9000b1e321df680019a9a36849d73d9b67,
0x4545b8a8660003d0ff681886563b0a16afad4a4e87f3ed93432311746367cf80047d1ccf51f002fd,
0x9a2695776a00115be2faa273e0011516f0a45400064330adca0e83bbd464637501991fcfaf9be352,
0xc42fa0685e809ce765da864c143369da921d8f66bf28357d5d6a7019f0be446989b59abd400cf59a,
0xbf2784e982a536b001885ecffa0e9e4cf0a0003a0ed1fbd46463712b246263b3e0f43fc29c716c4c,
0x41e8800127486fccf76a5ed9ac0759270939b09c0036b6297b3ff0a9d6fd24b0a00301d655f5b48e,
0x765dab00c11358d87a89162272736bc29886297b3fce79d48e98165a51094cee4a0c292489373688,
0xb24624573eb7839a261e1344e899da1286600289162efa24000f43fd5e29c4ac980c5b13062639ce,
0xc81fd42b271c290e7102585a8a51500066d1af57281cd0e190d90ca234a0cb0dac8298286d1cb12,
0xd405f1b8008674317812952540028825b578a85b16b12d4033a2400c42fa0b346a20000ac1cd2b43,
0xe83ba26544306e17ac28a496d3f100b02071c6e0005b13310be02017c4f78ac20006eb0b570caf9,
0x9a19acf800bfe62405093ce92bd40017a2916c4cb79d215418b91c707e890002c081c745400455ca,
0x168518ca29c2d8ed0d8dcfb66d8e836a5876e9889f27431948a1701d89b95a19da7e89001274873d,
0x82a898aa1e1404fa22e40e81f729c70ac66002544328987f120cc2bd42117285f0e91fda64ec4067,
0x22abe86ed180019746ab6c10cc3fda2890005b16b12d40331b800ae34b19b2f1b83d0fc43d5d15,
0x45c000cc12c49ce132c000350d485987dd07585392b6a1898eb018dd908c45d18d9d17002c1da36a,
0x19c3f43232da58ecfb66d8efca0ce46a5889f301319170006ec42c0d4352167127582c14eed0fd17,
0xac08612235da2198a50cd3e540003dd5e89d19178a448d0c5e176afab812c49d69502c14ec8bb64a,
0x1b800d485f952f9741d6ac06e2187014c48c42f79281a19e07b0000b274a21a89003120cf5017ef9,
0x9e0e436d3296f3ca5920a5800865c011848d0c1a746b014b4a0010cd3f460006e166fabe065222c7,
0xa5800d3e963f10b9ce754c8d7a0e7461e960009031b4da7afd5d94ba6d5b9870051d0a9cb4f00301,
0xd368a5de74c00fa3b8dacf297a5800bf6584e17c52274d3c00a5913bf65f68d315f14748258a695b,
0xbf75200355146edb9c57b9c00d190cdaa1e2186563b0fb2afa1482c145d575ddda595ad3d134454b,
0xd4b6444d4bd9d785ea9ed48009ce744c987a0f67002fd68d78d26734db64001695555ebf2685e113,
0x5f1205a69acf66d36966777670035206a3fd0f497565e96d1352ce437367a2cfcd4800745d312aed,
0xd42c01ba2ad290da5aad8d6fa2198ec3eca0b2e787b52d9dd57b0481980015eed52949bf5a397d31,
0xf4660003a0ee3b0f5af0a03225b50beaf817c6e00066c68250a0177283a0ed1f45daf1918da2433,
0x5ca919c4ffa5800bf27555d3496b6248917001094eb01bf15f1b8001987a1ec7c186c11886ed7e36,
0xd2a735bd7fa0d6f0013a5ca913fcfd9e2c05bf4a001575625bb9c00a669c676c0001425133e45d3a,
0xa5d8b7ae4828c11b6e9135daa5ae75bd14d9d72d2a8a3c4ffc076b002fc9cd27d7a6248b670033e,
0x7a1eec18d862c2800d2e1280c621963b6376b0c9e177dd0130c17644d8789cc289c0030dac867,
0x1309c00053156271689c39f6b307015ed88bf27549d3462a83785141baff1b80073dd00a4327636b,
0x45d72db1449667255d349776248b6d002e79829c551aca676c0027545d34512839cd7f45c00b7dd9,
0x77cc1131e00a60a5bcf13b527cfafc50972db06e0036da5ae75bf4a453675bc0039ce5c0509bfd14,
0x48917002e75befc45e7357141d7a5e55141001725e29b39ce5db16f0003f1ba1e1404d13b6babdda,
0xac8530a6ef8286d50400d54501344e0cb6babe2676ab230429829415094445d72bee7255d3497762,
0x21e0e6faafc5b0a5e05040045d41d42270c85387839beaca16c29781170005a166f8c3c390ca1e,
0x3019e16d60b025bc001344e77d17001171b9c8af4325bd411344e77c6e00055785d0304c03356f,
0xe10fd5f0ad2e1280c621958e8ed8d2706e2310c722bd0c91750455785d03016f62b025956d98066,
0xfc5abe07cd2d4100017065d97704c270000942b071dc7644c1b8001983c0f9ca0942b0734386629,
0x1c07c0a2091b800c5012d405a16648c40861c01ab06c781c77a5800271ce12c4c7421f0a032ae350,
0x7283a504001404f920861c07c824250a017729d00ea96270001b9ca0e83ca589c5045013e4874086,
0x1570eabf5073a1e2183305dc9adc3f172cb91efa22609001d077c197844c172429207077c0007296,
0xe21ebe839d7800726cb0d83f87b5e0003a0ec3c82609000280cb50168599207cd2f4a001df1644b,
0xa4d4b5925ed9c006c9785ea9ebfce739516c065941cdfa7d070015e58e5bd880091e421ca061ab5e,
0xd9c8d6454e53d074855ecf66866b6b00107bfe619d180581645f29041c00d8907bf2735718060674,
0xbff3d4dd3346e99dac009825e39f6d0008d53f6c5816697e6d4849dcf76c0030098d7c39efddb000,
0x4955ebeefc6b86e0008b5276cd9c00d9d4a52594db56367effbed3767c00dac8b52949db36d58d9c,
0x738860cc173060972a27d785badde00f8380a61e0e6ca0ff5d1e87b8da05dae4167d4e53d95d9d07,
0x3fc00c3589212cb41c00783120a6ca828321cb0d270001b89c507438674a77c5912c55c3aafd41e2,
0x15f0b775da41c32b2eca21029bb9cf1b4c1800ff481569828c39db5a289c0033da65984ca8a9e0ff,
0x41c00271c73ff0b7747b07f4b39ce70004d1721f3fc0045f0f8785539c000e746d135ad7f4b2705c,
0x7343866290f43e435c94303639e4750648155070e746beb5f2246a80ce70007cd2d410005513a1e,
0x7424706879b3d890005513a2abe989d1a2d8b88862400ae2340a0171a9afb347706acf624000942b,
0x1f34b0a017d55d687853624006247b1f30b6be2e120288a6b8d19890018992070d2e420a01711b55,
0xac0280c94165457bd884c361111b434541a841c71bc19b3998002467b06d4560a65400c418941e48,
0x14c5511848d0e467b30f1b60ab38c13007e4090167cf13a6606d400a7a934bcdaa619f001073ff0b,
0xd18468d0841decbb3c33d41d577d4931e58979246d400d4a3f23f4996e60391df002b8433468aa29,
0x1986d4861c34bb0417c1ace11a29d1a348d484660008b9b50a017d55afc3eca7f0551b62ab390d,
0x8a45315448c2c7b66141ae1950fce70002805dd666000625981ec7cc2daf8b8483fc288a6b8d1989,
0xad1093c4e9980c10018936f014257da79090033ccf69867504a5d89000e77283a0ec3c47d890f62a,
0xcc57754f100141ae03f8bb468aa2911848d0c5d17b14b670bab812c3ef91b48491a117ec2c304c0,
0x8a446176ceb4870304006bcf121870b38468a7468d235210f1001fc1b6ce11a29d1aec8d084b2eed,
0x92247b545f1aafa270007283b0f11f3047bc2c48866290f7466beb80a0c1000c10a017c18f10f62a,
0x7dafb2c7b2120a9146d094000e4c10942b07141d0dd9772198a44a0f43e436b80d90cd189cd7e27,
0x7e07730400506cac3d1576f1404b507ac5f14a1e0ac000942b07141d0dd9771db8a44a0f43e455c7,
0x2ca7f1151b6ce118c1776cd1a4f11285c7b6470cc84b2c330021f14647be884950f10001206b0d,
0x2297ad0d5c41f71c2b001af0af1a05c3321870c3ace7e446454c1741ddb345f8785191efa1a817,
0x640005c280c941ae3508b90c0ac46122d9c2c6d0ce4891857be4841be118511505c0017c5287833,
0x8b8480a0320aeb8430170022a8a45e11848d0f14c2eae04915b20841df6ac4886065ffb381f1b5fa,
0x9c1e7182b001db7af14048250005c1461f064001986e39c9c095ca0e83b0f0190f4171ec7cc2daf,
0x920ffc2eb11ec5365433000254541fb331071c190630babeb17e47b17d95900571aaf99486f0cc00,
0xac47b17e4615ef92106f9486600107920ffc2eb11ec539186d8291506ddd198007283a0ec2b0cd07,
0x98ceb481485465955c99976689b0931b8003a65b980a81a400198254541f71c187e6d31b419c2eaf,
0x98e595449924ce5272ffa8644355872f70524c0041106a7c9c0026e97cd524c001a5894799a47660,
0x1df0819800066af1e1dd768570621f73ecd1b94950c933a6609791e54f3d1b8006251e6691dc0660,
0xc906609c1eac9c7049de73c180cc001983b0d90ed7dc8af9c9c24230482ad760a1b6391ba4891c4e,
0xc686e0cc002149624c0009c1eac9c7049de73c181b800218701f34bb041e0ae070d8778cc6600033,
0x15a2f5209825b2a0bd0033d66999cfe682a3015f69ba74f72f400ac812779cf0606e000660cc93,
0x32547d96ff44576d368a2f400568bd531a3961203273dd94bd002fe97a5b44d113734d26a912c0e7,
0xd94c932400bf2689b0f54e113326703fc00a469b5d8f10006db805887cbd39d20cf59acfe6837267,
0x1dd0cb74621958e92711af0bd93cc94815539cbd0033d669993fcdc325134474da6e9d3dcc900258,
0x47cbd21a358c90c1dc75b765206507ac0bd0030fb2907454bdd436a17c65c44bd0001277419bde22,
0x3e0f59d1b50030e17eb1066f788884b7595002b0c3c1921af7212dd8d50900064a246e091ca0e83b,
0xbf25c3d53832a919c4b63fc0032649689eb370993fcc9001df6d4ca9626744deb00299a293177c00,
0x3d5b59ccca35d3296a9a3c8d7000e74833d3248f3fddf3e0f56d673328d74ca5aa68f232400370e0,
0x41d9521aca455dd066f788884b2cc935cdc29a5b2980035d2028a5e44d11d349aa74f735c0077cf8,
0x51664a10996e69d39c0069da6a9e9d6e4d70010c2fe3473ecd740840906a41eedc46226dcc900109,
0x44d766e4aec0e72514f7001844229d4e1319cea36d8f7002fe979326d9134474da457635e6023e82,
0x2e70123d97a18ff000f1bfd384c5479ce5a2c4f2a68f80015a564e7481a2cf4993de754e2fda469d,
0x51e802b29d69669c0da24cafe65c0096a673c16769da2a76fe6f132a919700138bf2739d4a86d908,
0x5d0f83fefd44d1165c8f6de5a964f059e9d35dbc6da7835c0051547a00aca75a66966a6dc0065d45,
0x1debcc206cb3649928c23dcd7482fe97a5b44d11d349a3c4b1288a8a75bc42295c08f22880077d76,
0x29800268f12c4ac2a169a567d980f25148f9aca600012325092990771d9521aca455dd066f788884,
0x325a2264004e17e9d4d70029da79b961aa7324004819ebfa5e96d3244d11d369d6f1b92995a564e7,
0x5d0aca75a6696a76f70123e6999d45264006b4ac9f27d3e94565a5aa04f242a9a2b00056959264e7,
0x21b0fb2acb41c5f456b1c461e7b4191b2229264a4304a9086d7f0c229b3d35efd44d11264f1a6d69,
0x92b21b812ad1de454a22124715eee1b47f83099002cbb2486288000e83b47ca2d42b2c34242136a,
0x95ca41c3b0cc0082ade1b755156f690de7128ac00019d72af4545f7feba061c929800c68bd265ca,
0x7390d30b584e0f5a28dc96e5d59499002290f43e434336bc7b2654124f0f29a4721077b2cac4542a,
0x45754b32401a8a60003d24f0f900231a867af0a60005913c4b41eafd4221ab31587de40641243353,
0x10c2b0a6bde340647bc2ca60031a2fc2b74012a5b50acaad1682454b11888532b000505c8299cc,
0x47c19c42f7455cc0f4a61644f26750ab0236bca221099000a6be0861f066b0509298000645aabc19,
0xbf4ce6d68a370e0970ac0036229afda794d5eb58298003e4fed62fc9d14d370ca960a60003a0ec3c,
0x298000661f161e78782a0d9c9884bf2995c39afc970f53e4ca33a70298002988e2b17e3e67529800,
0x7302b71820061e116c4cb92da1c0bd0005913c4bd42ac89c12738a60f83841e1e731e416018091e0,
0xa41585895499ce0002e71fa9b5cce0000e13a25d35c00b90701f2da8304c2221f94d17324000f838,
0x96c66000f1562905cd829c8f10025a9656d3c40014c4d89dda380e0000f94027539c003814251361,
0x324660ac2392036439c7aaead30818b9b511ec648d58e35ce7382ed3c5445bf582d98aa470238d65,
0xac81273cbf2f4191982a71cac384e6bf25c3e4f5328ce9c066000ac3e4febf274370ca33a582b000,
0xc35c8d463c2107b7334e0f4bd0002a06c29782b2131da7644daac230830f0f5cc0d838724b600024,
0x749e51b4580604dbbdda0f412735cc8f0f10021fc204cb69e77486d16018bbb511dcc90002307eb2,
0x3dc3643aad33ee63e08e5125d969573e0001fae75cd03a30f8002b114eee1dc6aaf0f70004cb69e7,
0x82ade9386d134f741c00066e4920bd71ce8324f13e2ded7f0a0f4ff0004dc2c7b1920abe64e1b43d,
0x41d0907dd0b901216b5041c00c22ac16a48c2b6082ade1dc6d572ee42400140f1b924807f0ad0760,
0x42a48c2b41d820a8486d19462af2371dcff0005b168507a90a002e416c5a7875004909000e80625d,
0x1f2f43e0e1cc2f40071c3e0e30ad076082a121b46518abc8dc7741c003fc3e43c38731074241f,
0x978e0002755c97b9cb015115f96d1700341d807b82ade1b5173c44d938f73dc0087b0814c77bb917,
0xb92482f5073dc360e10e722ad32412b98f13803d24ce00030ab7abe3e06263abd380eb40117238d0,
0x9e9724fe8dc055f3c4005cd039c8f1000ff380e00005a14019d42ac0f83804823731097401806400,
0x5ed58a3e8d40c190011e4b1893fc0057d57964f8000f1238d097a58560f1003483c690bf90034672,
0xd838439c8ab4c904ae68306d3818bb7abe1345350d8ec2eafbbc640f4cf061cf3c4e83e0ffc0659,
0x748700624819033091cd0f43ebe466001c8d1c33002190cc9972b2429866504b6066e4920bd41cf7
]

private def ch_3_1 : List Nat := [
0x198990a82c729cc0e83c0f696216b00ac85002da74870062e4921cc0ac3d0f893264000edca06eda,
0x364e1cf33dbf25b280fba60bd0027a9d4fb2d8000adcc8441f1dc6aaf0a60001b069ca71c3c26400,
0x90bf734c02f4c933e73406913d2984751ea4d409d49046a63214003e4fba78cf000e938e5b32400,
0x47b012414c9d4b8a86744771056d48960e00005a21499b69d2c40700eae4921ca1924ec483e29833,
0x3c48e344e79d74c40e903dc0084e733410140e5e910f10003e0e224aa4c0324cf9cd01a44f45f698,
0xe0f93a4e371e5ea3500239019e8f7000e071c186fd0e3dcf93eccfbf4693a4d0346909e9033dc00,
0x9748e3dc002fccc32dbf0e1c73fcf93ee773fc00a3d0040e76a348ed30ff000f72fccc32dbfbf65f,
0x5acb1000cf38e5d970aa5a95b2ae90a28b12be7ba9d882c4002f4d723907000f7364e1cf49f3fcbd,
0x1980041cb1238903425ebf5205f73dc051e2c40039efd5314b2c6fc9d6745dd872ee9b2915ba9e63,
0x89053baeed1bc64b38b10002b078270eeab7281b3ddcd0f43e899c714c662c4bf6fc36bb464211fe,
0x40cc89c8bb002fc84e75370c840e5aa40eb3dc00238d097afd374eb3e500a32733d8bb0003b10c38,
0x8307f45c00218701d607424003d69b370d89773d488f7000186fcb1718bb39cf73d69b370dda425b,
0x9614b51000bf68a530f69ccc8964a85a29ea74b2508003e4f73dc00718430e2eb426e5190841be2c,
0xb6ae41c0f7000f7bf27537134508f42e0b99d1449ccf6a2efba64a830d229f262450c3000c0321d2,
0x2ec002eeb40f22414d1730c8e43e174d0f93d69b370dd96cbb002fc9ccdc508f65f2fb9d1484d000,
0x2d6fca388b230cb5f263a1d512ec002ec8c2fccb6fefd2c4f9718c7960dc3768d978f623a719c8b9,
0x2edca0e83b0f115b22cc210881aa4e1980006c243dcbb47cd938624cf33d585604849ea62972f1b8,
0x9852130c005f57cc067b5ad4b5226d960a429e8e29c000e83c456c870084063122ec0019ab00f6ae,
0x892cc30cf45f57c29e7b4e94844a809c4af30c00bf69d52d7530e9b30c006659ecf4c7000d856f3d,
0x3414b6167bc054047b02cf5222ec003d17d5f0fdc067b5ad1e52e6da5da43d80007eb0b903d10d18,
0xba09324c002edca06e0a8446d2107793a2f8ac6a638c730ebc0cc4389af914edf061bf700f6bf69d,
0x56e5c29800be515212112ec00ab83d0faf921211840991cc6f14ed91cc0022c8c432172eeae0f43e,
0x2107793abc1a8c3002b02ec3c0f9ca8981b14d4c82a11b78841dd4b93b08298c7a75855d701a6d28,
0xba03314d8d63adf061bf700a64017d5f0f624150533029b92d5ae950cc00bf4a6298002642c26400,
0xc067b5ad1a9ba6d9d70264cab4eb3ea84a600090543029b92d5ae952980030ebb0ec430d9ca898bb,
0x5f57c2eca687cf65426e5a96ba54a6003019eca75ad482ce6d961a4362973d8005314b9ecbb000a6,
0x635ca8922f638a6bf69d3114c52d856e5a86b7019ee7d5ad8764d149b304a00a42ca8a0cc003d100,
0xac2e50f521062247fd616358ea11149889034301a1d7d24c0024c3307eb0b92e50f443062cc7fc3a,
0x8bcd9cf33d2789fa5db86b1ba24c1f30c430da26ba0536358eb7e84061926fcfda1cc43426606400,
0x798330001911848d0f1479b0babc121745e1ec8519941720732660a8446d21077938c71a83347dca,
0xd42b2c363cc433d092ccac45a505c81a889172290fd0c9390d4835fb2a5b82a4a6255e1980011848,
0x2290f8851cebad74247806e1cc000a829ad08500310145e8090968286dbba431dc730001206cd9,
0x1dc6c8e899001e0092bf7710c5725c264000a82978093002271cc5a16710bdef80a8841dc8683c73,
0x3ef3dbfc9b51e59290001cc93c416052c99061ce73d530933dafe0a26eba0d86d98c51b318fb3ecd,
0xe1c932ce1970a60031016c5717229ac6ba8983e4350ed7634090cb384847a06ebf25b288e948124,
0x2641fb2886d2f0e0905a1b9e0264002905b1701f8a6bab283e8d08621235290000a829338e6acc36,
0xa72996b0b2001e0090e5506bf82acaae90c07c514287378e2954d0dd6b44a72996b0a4000a6c40a4,
0xa64a4000a4061ce73c2439541afe0ab290c0d86d07ecc1cd53cf51b2c935bf15cb546a1b23a29000,
0x384bf288c9bf0f93ee76a850226400c40a416c5c8a6ba4375d090e173cbfbf25b3e520492764c936,
0xbb1da72484134a27a01e28800b04868e46d8060b1b0a4000992902a0a4e6acdcf0d8383023472484,
0xd430d1687709643570f60002473de0308bf35cd70005b171ee30c000a82924defacc5b130360e2f7,
0x264a2c40c335d41afe0ab2aba430361b451acdcc3943e43496d6b442c92096cf608de31cd531cc00,
0x16c4cc42ec769ce0a829398a6136b37a038724e12fefc970f93d4ca9c0a20009335f5d26400d7ca4,
0xcf49e3280016c4cc4222921ce0a829398a613459acde889c38571c92fefc970f93d4ca9c0a600099,
0x438e830b02975004208b524ca37e5a45a629dd214cd37a64f6002a060cba9d88d53e8798dba26e9f,
0xbf0b200023815ff1b0c2c47029750e4010822d49328df9691698a77485334de9932800acdcf7a1e0,
0x88560570f6394b208e051b3110e1c93a0ca1980078d5312f3d9009b46c6cc46dc82d0e2ca596b994,
0x89c538843f0db5fb32d51b07300033864661cc3d0fe292887b1f30ab070b2989335f107205016a27,
0x8a6af0f45f898990009335d411cc5a17e290f43e25b5f292f990099828840d86d8eacc1b0990030e,
0x5bd8ac096d5966029800d64cdd61795ee953f9029dafe3389158a5c9f95d6a704288002645b17057,
0xa60b526c0043b0126d2ccf33da609e2d6972c800505c99210f0e341d830a7321280d8d3018e2888c,
0x803e0e1cc264000f43f8a622131da298e12fefc9717b3e4ce2c9cc3027640a9526f3ccf49e48697,
0xbb4b20005e1605c8a6260f49b0034386499c42f70a8293989373c5889c5f26ca4be0841dc8683ec9,
0xbf07b210bf938b11aacc2c400d7cb2122b28a4240f94182af91c8ca0030b8988414e4a1aacc0d838,
0xb7cbd2fc660003d0fd21ab9c8a6018300bf6eee52f4ca000ca0f43f486297229811848385bb2d70b,
0x6cd9d42c8c433ccf45f1689ea5c9b2c61970048c2c7b210ca862b014e4a1aa0c1c2f90faae060c0,
0xec3cb32f9220990021814e4a1aacc83070be43eab81807edf090bf7a4e02640047dcac906626412,
0x1b0b20003b0f2cc2c634b234604a29d0cbd00084222f92c40086448d0c5dc2c12ac07bb21c021099,
0xdacc1fc6c8e87f0030babc7b17eb02f6262c8538d2c80d81208eccd0e299483e426f91907f9023a,
0x4b461cc99002403283bd1accafc6c1eec132800d7e0a1fc6d8e4ca002b41b86e002f91908490234,
0xb306c196401cc00d7c73290241fdcf0f838061cc1cc00264b2122290f86e09141258ca17c55d4221,
0xb0dcc1ec84d1a341fc00c907306c931cc00c409916850c3aafd408612012b2a1908de24284b1cc3b,
0x2cafd48d1b96f3d3a8a19725d260d7001384d68a2c800b06c31b0a40007b2123426400c3ab71b02c,
0x11b430489a301fbb386d1fc0035efc9cd23409019d19f314693a4909789a9d5134b8ad9f09a00138,
0x2187cd2ec12682c733468d4991fc00ad2b909c9a002f8c3ef9d06401fc5a290842650cd1a297332f,
0x1fe19d0c5dc501a048c52187081ec71e47f002e8be741314001fc5f17455ade210b3467307f0007f,
0x2f400be741900a41b07b2670ed185a7332f2f4e500088226f937c00864c5d0f142188804ac731400,
0x1ff10b30bd17c5d1570eabf508662121851d1aca8a42312de21cc00314e52187cd2f1ac3ac12f45a,
0xb0c2c2671239800ab4bd900861f0888ccc5000a41b06a1ee332f40017c5d156211fc001cdca0ec3c,
0x1ec99bb509000fe1222989c5a3f800abe24168fe002c11ec998d4f7000c5b30f60003b0f1cc316cc,
0xc2eaf0487b2645ab21c87024aab824060bf1aa0c1c2e5078e07a4e000085c40fe14e2316a291230b,
0x1fce672b24424e006c931cc00c40fe14ce0b30bd452c1d8086900e00007b2664a450000e21912343,
0x3e57b5e4eaa76fe96dad6095da930248909002d780cbfd60c933ce6002c1d8086920e0000730f43f,
0xb60869218d638e631d09298eabf9825ff022ad225b73d9809d46c8cc135bd60af274002ff58d64a2,
0x67491000c933ca60003c0f83843dca89cfe8a5ccc42f78884c0b02006dce768c0134e01ec991de0f,
0x9d260339629b4a2000f95ed79bf69d6a1ad2449024a8524400d64cd288913aa7d96d936495d9bea4,
0x1ec998d0778206d91aef6358e0f6293f9cc13222301da288a6818c7244cd002fc9cf5857d5d40890,
0x57ce3c06604fd65a5109000c039ad4b5c6d29a362898d3980019e081b4c78d98d2889139800316c3,
0x589659b694249219a91500359c057b62a754240033efc57f0162a754248e33c005eccfc052c33c00,
0xd00e6854776360833e0631d092387e6091596efc588f95ed799b29d64dada147e0015f577019813f,
0x338cd001ca89c1b0a82973dc92fcac3350e1fa2926c3dbe07e0005b132f788af8921da0f4651898e,
0xb027d2bcaf000cf5cb49b425b2415f980cf002fc9cd574d902bee74520cf000a69cd3640b499d25e,
0xb6ccf924af9cd3640901d2674a865e261485b16a56e6b1e0003ee9ebfd2f4c4b335698d951bcfd11,
0xb844d09ddaac812260008a43d4370fbe05cabc78c682707ab2820121b5cf77a462fcc91898e634cd,
0x16c4c88af89203d6398d7332f0b020726081b49806c2973dda2fcc0135e2288a6818c724478002db,
0x72b461fc0016c5c8a6afbc47e0007f274f721878c40f616c9b0ec780007e0ecc5b0c7b266341dc78,
0x80001cc5e162191e03f0d90c1fb10bdc7fbe05f89f468a5ccb0858000701f34b22079820202b1cc,
0xf746436f8ab622d885913e42a5b507886db34236becb1dcc290f585e978a784f00020a21e39204f,
0x9fd10446581cc0017d24d252e4da7e441119605f002fe97a5b4c9134455e9f69e4bc5f0004c081cc,
0xbee9cb00953ba3ec01562e2941f80009cfa6bd961cefe97a5b4d91138a65a711b1e000493494b936,
0x1cc91001961cdba2cefda4513578a99a2a723da59e29d6f07f002fe96d364c95ea792f2ce9846ddf,
0x483494d87f6bc2378c4a74f13308128046d90db02455ea7aff2ccd31cc7e0025d3c8f0972a035105,
0x13e290f746436f8ab6223dc4e1fa734d932d265e44d119f33c4bd1ba284f0017a5e45f1e1c97207e,
0x25400c501204800c68bfb35d50487f0015d57a64bfd1b77e9b4be7d6128c55a42b01b8411af1f800,
0x4c94944d1125da669c7e1fdc972012b34c22569d4be7d5e584a96816e87e001bc422859e9b9419af,
0x7f6be0408da278ea5a89703bd31a78950007b1de02801a21b6a290d31526fd1fc00bfa5e98136,
0x9fafd4447e0031a09cbf6becd7f0c11b498001c9720120b2cd3089557a5f988973c0f21cea041495,
0x2204f22c8c430c5ab6223dd4a1387e8a9cc13020080000f50d1f920d252e4da786f5bc260955e4b4,
0xf499b2e2629a319ccce40a74080001384d7684c12a298983d13c000ec3caceb1c4429172f71a889,
0x51efb9c51b4c29807800081ca06c2a0a6b373c360e0f7724862fcac7a04f8885b1705730e29c2cc0,
0x1705730e29c2eb1ae83d0f90d1ec3b438f7afe2672886092caac812079cf7a0bf1a4a69cd36406ff,
0x80245075d828361b7118e4291a86c8e8200024ab5412212c80a400acc6e0d85a8842000020c405b,
0xd8503dde821823b282900141258cad760a13836d6b441b6b3a6e393f6c04ca735e24590c770a400,
0x3d6ffa292513c00578dca469b4dc4f00362a457a602730a8000f43e4375f2171008029092b3ac86e,
0x9d674574dc60cbaa6ea64dd64a7a632a04f000f5a291b4973ccf691674b5a5c5c0002a5384fbf17a,
0x53e759d10060cbaa996467263cf51e17000092b37a1cf7810e08cc2b28e7bf54b13ed71b20c172fc,
0xc013f59a9ea9d2166b3d170005919c98f3d47869002fc5745c9cdab6067452e5e5919ca685c0008e,
0x13c000febf1e87bc2a36172059002312de3170001b0a48303843ab7171785e6fd52c69a41816da7b,
0xc44271b2d50a40006c9317000c40fe16850c3aafd40122184f1735fb2b5d08c3678f1112c651b240,
0x1a400090bfac81273c4f0022116a290f43ed7c20080000a62913c5ac3b50884122183f0db5fb2ab3,
0xc0a7bc00ab4fd309b59acf69848469001646728ecf69a5751b479ac5ba58c066a739104c19230a81,
0xc2c3d146293fa36526fd5f1781b8a40e1c940069080008164008c4b78c6e0006c830699788d2394f,
0x5e12f4c67c0a4005294997da358c29001cac905cc402922c8c4302013d41afdc80487a1ef5f62ec1,
0x380b13143f0a400c3b50adc12218651b2cd9006e0604b1edcc8f90dd186d8d07790c29d902a44d11,
0x57a5b48349688919a1366f08f9e04f002759ccad4db49979134467ccf12f46e9b0a8000a45a166f7,
0xbfa5b4d95ea611bb02008047b13c0048349688734d9969e1af8048f34d92bfe6857851002fda7913,
0x7208909f12b29af06877b3cc20a9795e87817c69002cdb58c20a9795e85f1e1c813d2f4c4b32d051,
0x46c2a003127249909daf1b0005e57a17c787242c13ed68d07a6d1b2914515e25ba795e13c0004b0d,
0x46cb977e784d84f00069b341830ad60a9795e84f17eca1e2bf1edb46ca01146fe96d364c95eb0189,
0xb2abf08c7b78e0113d70410516265f46c97b00734dafe17c003bced27051002ff9e8ef55508cf69d,
0x1fd362fa781440098a5f3c0f25251125c696bc7b8d2001dc6d90c69001064129da812f2e2811a400,
0x7b8d2001dc6d90c6e002fd68cb9d26784d8690017a1a55e145af1ee34800771b643525a348349,
0xab4861b02a2314a08c12720242fc27261ff08c00b3418308bf7205f1467a1a5491b9af08c4f78c23,
0x12f1039429000bdab6228851416a290f46c6bc277202504818b34240004d0a6290f50dd18c52f4f7,
0x8c240ff468a5cc06012a5b50a205a05c000a4270a818adc9a16418001d07384b0a800505dc7642c,
0x60001745914ab38a9d4d181dae018001c30d4471a09405c190e466160338641e0803b0f2b3ac711,
0x12420002c8b306aab6400780021870b1e071e4190008720f0eb1c49ac848062f21c07cd2c7907607,
0x6a5879f0bb31afd29c2900019746f2140848a2f91782700310be01a06424002b4adc4908c00ad5d7,
0x5c48e3474cbd527bf1384ea909e9030b000b4b579386a19ecc8c81c1898e75a3bcf98dd8f66a0d88,
0xa400071d61585787e4e140678a2320a58e7933ed8f66bf283391a99f11131afdc057d0a40007dc6,
0x9b95b5ae9511c0047c29da4290006a19489933680cc001f34b0641d06400b4b570a6cc1a86593368,
0x56c4700363bf0479d49029efda7a9d444926a0ae9f0470010b40c47a414237447000b829cbb5434f,
0xa707871c131c474716049b3ccf65cbf19d52d38a5db86ea870a40011d27bf138bf69d52d759728a,
0x5f2982ecd8d3c29001274aa5b12c0047126cf2fc96d3a4aa9811c00737578a24e19e321898e8ed8d,
0xf44d0002f069c711c00c42c80cecc071d615857ad21f140290f50d875c111c4bd8e734f2915f52f,
0xbfd2fa60db3604f23d5035b65b854c13c00c0659980b95229498caa13c00b48290a4001785b87628,
0xa433b301c7585614e2a87c500a4000f50d87707871c17104b1b4721241cd8e4e87e7319d3c8ca91,
0x9385319eed8c87b18af00a4001050c08c2947126cf33dbf09f4ea5da608e2825b0a40013dcd0b2d2,
0xd5eed9387a1ec67836f01881e00047c41c0b204d0a5c80781d0a01c705d1b49d60d43d1435715a2a,
0x7b109202fd5eadc4afa1781e0004d142280782f08f120d499c1ef01bc1e002c80781c0a198b4853,
0x75c80fe32208728ef070f41e003251701cc9dc4ca11fcab2bbf72ccbb2d0a4000a43f101c8075d1,
0x1264a65d0b000d8efda752753185977013cc290001e21c7d20f0eb1e55930491a867bcc5e0a60d,
0x93ae57582c0cec831c4f0a6fc9d54240cdda40290013b4e27513c0021c83b1ef031d8c84d380a433,
0x93ae51682f0cec8b1c87144001a867834628eeeb1ec33000410fd0c735c107c22b49d2713571681c,
0x494580027a9c93717c00615759c45c0021b0cc5a0cc00b1dfb21d8b8d0580001c0a1d6b4853d5e1b,
0x496fca60fb19800974e355e629691617c00230581ca4eb94c719ccc7e83350c5c17d3ba752998a5a,
0x21c6518a348ec7b078001ca4eb94c719dfa0cc5f4a4664ecb69d5165ca7217c00a75a85d68a46d57,
0x8a1c87485b1643f8801e0001e0f21dc1e1caa05e1b43743c297201d745c1145c40bc1b1605fb1dfb,
0x21e12456c39e421c54bc87b1de0aba86d196430a400b1ec821c220001e17452875d10f03d07422,
0x74429074290005d17af2be4841600014850c3ef207c831ec84da20abe46d15e4619462b32e007051,
0x11dd2088580a4521430fbc8831ec84da2f915c51719c7070285c60a1b646b8062144000745114400,
0x9d14834a5a9cca32b73da68da17c002c8d748d5b34a5c164000dd0d147468745e160230882f14400,
0xa76fc5d523a6c27002c7088870bc1a744520910a8a05e08c3c43dc113c2c166fc9d523a29755de9d,
0x9b33d9716b28548a5692d14ba0b0000bc1a74452bc88321024428278a03c43c5ec1c4f0b24e31c59,
0x178589383c43f07871c413c2c1b4c7072fd835faa75116398d615a86b5756e69b9f52346d5b64e5d,
0x7043c09c007442907c5dc3c27000277482c7441fc3eca1761d0f0180600014850c3ef28a01f21077,
0x284d2994290002b7043509c00105bf430517345f06027068477043c060007482714850c3e2807c58,
0x3457b5c8fb32672a61466691b9b28b57c2b002fda75116a1ad5d5b9a6e7d46d5756d92cf65d9719d,
0x40977a36715ec2b0002b0a51c4a73ccf65d674e355e97a6262969b8404d14427e0a4004bd3b2da75,
0xccc71898e63453b8029230cc50cf81702b4a69d4ee7a9c8fb40577a368e3a82900262968e956ea0,
0x8d0501dc270ac3cc1dc41b41b0a60d0600016311ab46a9002b0003c87707872a81786d43c37939fa,
0x8705e1c849b8c1e0031304010003140481404020118480641e061c8075d114b0fbc82820c7b09099,
0xd19c80908ac441c660240030f0ac28090000bc1b72c3b0601e0d43c08ec617884226f308c0087707,
0x9c0087435c304915b0e8943c091d1075c8793460fc548a1cd16c1f37f0f8f48009000148508a040,
0xab46a9002b0007122079c1e070d4808f4290005837c71c1c35c32c5124560730e89598201c88f746,
0x13c0011efc96cfc67301cf4db11c00391a0c05855f69d11c0096e5d3ac330030cb1456071980b000,
0x31c53bb46062ef01898c8344723d505304f682fd9ba5e6a97c5a99ca6827002fc96db1672fdcf51c,
0x2ee95c05605a88f5426e0b00009c3f101c8075d1140290ac2c0d707871c41c8490724eb45cb66067,
0x6721a13c000b04711c003cce4974590011c66f3d144008eeeb1804f002fda754c6170111c005f17d,
0x8905613c000702872d98c3ed20f05614c3fd5f078701e9346a19cc713c626320d1444736c59cf48c,
0x165c80744f0a4240003f1470c12456aaa260f05900035105c472c1c14400075d11404f710350f30c,
0x7201c075d11485009c5615f0cb4435ab707838711c86793824002268904009c000905d1782743c37,
0x41d6132ccc0b3019dd3f0a40011d1e4b33ca61374fe71521169ee615f15ba6c29000240ec360e1cb,
0x9c54845a611640014c2988c29002088307721c7d8e04f000721b64ec4aed31c7b8e2f01ac627fc29,
0x9d08e3414897a593aca5a505f00291a75255d68a1700036560cf0594952c966635205b002984dd3f,
0xa6d485f27b09c00c053f4c05c5f0b42e45f32c6649659521169e45c0029897d1b45a5919800bf275,
0x439cb7201c075d1148500ac271585713c72be64ec484031c297bc5b1711e4b33c1669856d374fefb,
0x6427061cb071c40d429b306a22459acc5d17a4e0900012456894590008720c7d8e0290003b0d838,
0xbf32317000721c20b83c7245b00029d7df309c00c501205020080001184873b140481408dd270024,
0xd58899425719c63b345c0005bc7041c761917d0cc805c16c001690aad42e19800c7b1f17c00c8722,
0x224827d8240002516dcb0b85f74c4a14c5c09c3f101c28a43509c00c604ec65d07c832225f117c00,
0x76ddc1302700024081ce115cf0b41409b15c932fc5b1bc5c271302a19b10ad82e0c9dc16c5f0a756,
0x436f2ae42883a161d3308d3311ae4bccb33cd335cdafecdc28001ce1144673f0d05026cbc2ec6c5b,
0xb1c46122c47f4620d441196a88761c7205d17849075d40a02fb21d21ac5092c28002e31935710037,
0xd82f0031404820051cbb1c461201b08ac874ac41ac811643592e1c168220003b09f140481808014,
0xc6c2f094327cf1ec771c709c90d43e8a4240002995876209f20c8000a8660cb100a6f40d5be711c2,
0x8306d8dc3dbca2619057be4210001508724714150003909028089ce1144673f0d0b41409b15cbc2e,
0xa44d9cf2980bc003d17ca62a1474280013c4ea7309400705d10d45271ac46fc360a4190e1feab462,
0x365489603200028a44d9cf2980a0000a4197fa111887bd7c7a62ef0108436feb34345d12e5509428,
0xce13685b30a02f000320a1b39ce134f4b0240d09d1489c6705f432001a196c332812b374d0cf65c,
0xacc36054000bec47f4351086518aa8b8a5792d0c07c5d1786b89b0f84474182f01110dae43294590,
0xd441705c8074150001572ec7c372411848051ce0881b071d216421075c80bc5aaa9e48943514dbf,
0x66018001c81070cd0849c39e4150218c0791de4c084002206590021000150e83b09f1404818052c4,
0xbc0041cf129827000cc345073c4a60880089a240f4210003a0ec180841d705d10d452c31c61581c,
0xa41030c80022ccb97d2138d2c3fe6a3b032000e8385073fc2f0002732c2f3a0e13fc270025f978e9,
0x23b4c0cccb50e5fbf65838d7c3e55ba3822000e72da9040c33000627fc2209c8e6474c0bc3239cb6,
0xbf274341575225809c00bf69d52d75a295756e5c0bc0032d43bf6585f0f955d5ba38270002209c2f,
0xbc07bbac22b498e63427364e85733ccf59d48697a60bc6e0b5bf28f32d00a1c21000270bd7c3e4e7,
0xaa03508800705d10d4521430c6fdc60a419438360e1c80adc713c720845793af919cc70f6bb73432,
0x2382f0028364e8661575c0670240c884c2b00035144424e7078753e9d071449191626643c27002a9,
0x585e40c99e0ac2c0ac00b660c184320007266dac938678bd8e0ae83310d064a660ac002812796e5d,
0x19e0cb319b6b22f63a8364e866142bba61f5816143e959d5400ac001402b8902b0010d0942500053,
0xacc290645d1782c7341f0aed2b9757064000dc580bc25a602c0001fb4b0f0be982d4bc097579386a,
0x78001c541c1f0c0d42c0021dacc350ac00c3ed21084dad2e50df5709c003673ccf49e27e9709f0c,
0x3b18ea866d2dd774f4c4a727f675929a4250002707c1ead1cd0dc1e0003510b0707b5f8987214edf,
0xc8008962416827000374345887c250f44bc1dc4a78721b4283d10093a4695698a518dda19a3611d,
0x6b1b86e828a10b564efc50a6e29d4c0bc009b54b0cb3ccf59da5db86eb040cc003611dc017c5de9b,
0xc093a3b0289b4a852e5c0a00040140bf70052c3200033690ec3782f0c94b522580bc00cf33da5c2f,
0x1a867832cc1b4c78bc6263a3b6342714de411d6b0be1f43c284b70240140bf69d2ed8507c000ca75,
0xa04180014b097023b12dc017c61e9da9db90940040140a74bb614250030c0a4257341fc3ed2d5e4e,
0xac5d1782c0781f0d45110b07aaaf2162261c90f938c711d6b096fd3d1005f275c09394b70044919,
0xb86676004003140482005046120187481b068237143a04800061cb1641b07021075c80890c0d819,
0x2c0c0340e03f38ce434ceb3b05c1009015049ce1144673c2d05026c5724cbf1b705c50f05b71ddb,
0x115cf0c1f57d1f01d406000010080303c040581104dcf73845014000040200c040140601c080240a,
0x7384573c300c42a741db139d301b29ca3270a47a7cc0600001008030340f01005c4f14c5724cbdce,
0xa9d076c4e155d312806172561d8757dc070000100803020090340e03c0401713c5315c6b24cbf26,
0x1385574c4a0185c95807b3e5118c0100001008030340f01005c4f14c571ac932f73845119cf0c031,
0x40200c0f01005c4f14c571ac932f73845119cf0c02a741db
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1043 61 0xcb248000364498000cb52e0003654a80000052a0000000000000000200000000ffdd02080000100007ff5f1d3290002800710147294d3ef807ff881ac00000007ff881062000900029034007fffffaa1035798007ffaa1435580007ffe52b08f66ff8007ff780006500007ef738005a000051edefaffdc1ebd18f6fffbff8003a55d5003080000899cc74b3cc0000881c82423ce000008080003380fc06e867f6ffcc00006e867b6f7cc000024803727f0c0000302034353ce3000300034653cf3000202000251453cc071f077f6b002000717477f6f033000307037a6b033cc0664fb9aa008000025104fbde800000041d10846f007ffedffefeff00727fade38000f8004190c3874a0a3fcfffe0074ae7ffff
      ((0, Nat.shiftLeft 1 3) :: (0, Nat.shiftLeft 1 33) :: (0, Nat.shiftLeft 1 34) :: (Nat.shiftLeft 1 18, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0xb6de000700dc3974024096999f45ab7400aee8f09411654370000101807036c10380f0d8379a036,
0x759b5106e0000531cc55b79b5720401045c755d60d4327dae00001406adeb7800b5ed8b7c0065e81,
0x75435b86e2069b2a50481ce6971413b800066c13711c514ee2000140559bb840009ee07f27f0c014,
0xa4e940581713d9766aac0cee30002574195b7039046db84c37a4a0ab681605c5466adfb81d310041,
0x1cc2682ee1b8ae3b880014c6e82ee40007382c5414c557e82cb8c1a071970a5fd6685c05e84b8c00,
0x11343a48ab4fc3d219950ce4318486a388d87e354858fee5000f83de19b8c0074c4c756e4801fa,
0x7199aab0e81545b816997c05c179c8b8ee58ceae430e443cfc95234ab4f55d47e87a1c2fc85896e6,
0x3c09386ae9001753d257958a6ba0008cd1b430db8d2543c0f53d21cb9c009a5de054b104c180b999,
0x2dae6000da37a48300bd952cfb46d4b4eeb000c431619ba800b9cdaba2544318442eb08da5792104,
0xb8132bda66d01106814aea66a0454816eaba59abae33ab91b430db32234952ad9587e3d4d38723c,
0x10ea2b8800b76e0aee7d0e5d0091ceb88273a42a759d513c4c11ee61cc771ba15b8000b98267ed98,
0x4c43a1ee2001b4054139fd98b88261c0737c059ab02e7784311dacb9800a65f81645a0baa784426,
0xba2489513f510d786e364bae6000270a9d51404cb98149fee21c0737c2811641c65c2eab026662a2,
0x581766ae613c4b9a9b2082e60028769a10069b2b9a33ab95e35d544fe43950ec3061cb980054d58,
0xba2546110b35e57922365f8933b228bb4008cce455234ab4efbb00013c4b9a82007db2ba400afaa2,
0x2d2598f8bdb3eec00041b9ae99a69569a103a81605e8766aecbb51255238ac0a733a36ac8f0b9800,
0xa41c66a88bb233ab95438ccaab6b13bae6000e037aecab6483b8c8ac619336ec000a1552b08d8cd,
0x581b9a59aa4c1f1d4609a9bf0e6eb83e33aba35508db32249958abbb0001ce0b59d68156e675a94,
0x9d6ec0019804cafbb073b9a0b156ed059979d428b9800a5693ba41c75a750a2ed0027f70ceb0a029,
0x2c2e6098e80b2ec71c7382c55bb41607293b980065e750a41866aed00013bb2691cee982e941541c,
0x3416193eee00233ab95e584fe3f235bb0a35524fa81485361ebb000ab6562e10b87643202ec00014,
0x182e166e0ba4dc72c4185a19a0a5d6bb113456ee77953ab6562e0fc40237868f0bb00056eb38e14d,
0x75841ba5a6bc4000982cb86edbc00005abebbd983a02cbb2ec0001306dbfa4c60bbc00661bda2826,
0xaccd0b9800aba3550965926f4000dc34ab1900fe286aebcc0085ead2fcd0370d294ef20001366c28,
0x660263a02cb859b71cb10607366a0b0a567155d665c16bb293a287abc9272ccb8a82f3bd11556eb1,
0x73ae274c4c756e6a66ba16411bb19804c1f6682975841ba5a6b88000982c7deec00070b999c046f1,
0xbd4009aaba0d42f1c1f2af860b981504c186659a0cef300295142930699b6d427105d6b980009025,
0x645a66abe0caf7000270a1d3b859b1304107291a5073bd8000541306199668270cdd3af8411c291,
0x16abea54321419ab9293bac73ab9cc320b08ccdb35ead922542ccd33063c870b6be0009def6665eb,
0x182e6b9800bd6f6aeaf31c1d5a5450bcc00bdcaf06ef809c28bd9d3b85f31304118294bd8007f1eb,
0x5413061c76b99a0c2ba1c073af833b004174db50b81ca4c5010ddeb98009a450754310b2ec7c870,
0x85ef5002f544d5b95ab33f09786ef5002ae8d4fc46648bd4000cec065c410b9d3bcc0005af309ae6,
0xbd59909dd313041b92949d81abcc00098e8ab0507542c65eb709ceb74c41a2ef555153aba3350927,
0x39d248d2432d5838f2f6000270a1d3b859b1304170c1a1ce94bd400054b104c1870dc2668701cef3,
0xa1ef6ab527bdd58958ff4fe57865844e254bdc00aba354fcd9922544597595ef70015454e358ccd9,
0xab5274e150950d93623a3640030cc288150000833c550951385d5768bd38001845418591d5000048,
0x660d92bcd9001d36d6debd800106c0748b20659a0cabe7d05c364d90002f0d6754e000bde85a36f6,
0x154270a1c3b86e6002e6bcdc11c2f5364269d6690b050754d9001fc7ac73bd84c105d582dd64e168,
0x3640074db509c147c1eb9fc2d0983115604142697781310daebcc00b99d3bd827b9800130418129b,
0x29471c1bb8800b89d0656dc0e411b6edab7cd916475b9816bcc4c10604a6c5509c28b869471c1b,
0xa4c1bbcc001069b0d1c3b8ae60003466819654240a9ceb84280d0000a434b72e1b6c27b6ad7b6034,
0xb859c09811662f1bc4001647581055b99d00902a73a991c2f37adf90b2e6000290a19ab841771dc3,
0x98e8bb07082e9359c1c3199b94cb139915372ae8c48f2ccb889af5001eb6605a04ee9a56f300014,
0xbcc5a04cafba4179a5a6a1d9a3a8114f19c2c2b087a19390944ee1ca88f03eeb267000058bcb3ef3,
0x8661b490c3346298a0b55d22230c00740240942a739d6bc67f67016bd6f31ceec6700065ef07ad98,
0x90b2050157f1d26545a04419b919a730321cebe7d20b0585c5a138660af30e87a144830c004f13b,
0x1ceb086682a4d54320fb38eb19364e3b8aa8c99c00034740240942a73af14900067041a6dd6b0031,
0x671c770cafba99c0019c072e9662ec1c073a4d9c000afbaae9002f0bb5983e8afba41fa22914f070,
0x4f13baba1954d5b49e3130c0071dc304caf66eea2c2f3000240942a0a5ce668eb0a0170626966cb0,
0x671d0656dc10411b6e91b6870b7c2809ef31cee4a501a66cb104c189da8b668e80b033afaac05ab7,
0x1cc771ba156700073adf092da742dcb6d530002a0b5d0b7197b6c27b6ad7b613b0004c756e630d24,
0x9a61200281150721c6800dc171a59a848260c1d60fe081706d7da15001997d013179a98484384800,
0xb806430cd984800150721c60ab5c0009d3b65dd50b850131b506a156727f1c8710dc697161204c26,
0xaea030445b16af082ee46620004c606ecd9002e0190c3364c3001d0654390461274c4d106d7a4469,
0x43d0c952f500219b62d8000e438e4eb9800ac21e38c952fe53b3ed80004c135d50a8c3144621a5c3,
0x263a269ab2e32c4181299a6c2d83d4cdbd6338e10e44ca9356568dab194cfc3b1315d2284c400,
0x1304db92e0800694c400365d309ce94ed9775a7f7542e1419ca05f016c5a4c59804c206a66a11cd9,
0x2d63cb9400b96ae8ccfcbd4e43d5758d21e870b52fc858962500203a9c5bb60001886981e00001d3,
0xac2333d4ce4391395a363f0ec868b54ca228a1743640043d0cbd4e43d0f59221e871132fcec8d2cf,
0x1c6bb9f4394c4273a53b65dd67542e13c4c11e7e05d9a802e07ec4a098e8b8db09a4b1b622580ae5,
0x6b0710727fa059c10c001c8709fe991693b0027eaf87112a7f6c19c072804c80084824094d915072,
0x4a48a85db0000db35d1aab6544a539ac447000240942a759d51404c9a4130613b4c82e7784311ebb,
0xb104c187199a6c87114281779b03153e2f2b0b3e53469b000047ac2338e10344d15356b194e59,
0x35ead950b3300c19221c34cb68f2eb299c695c645d5f21645581202000c52f2b0866cf468fe94dfb,
0x1724e4aa9e44e36964b62d0fc2f6224a80055ead9512a3598486a5995c934a8001645581212000db,
0x669d5060509a557001d6ae83f1a4736c269141d56ca937ee02ac23330503bad157186484a827c904,
0x82013ba46d9a682141d56caebaba333f8c84691b93634629348d4430012a1cc2d0ba804a8000c031,
0xab65434cb33063c870b64a800098e810dd065439045577593bae83f104696d41c4aa7f15071b5dc6,
0x35e54305758661e95c9445a4855c000fdd6b01d20c8721c4489fa690d534002ebaba33320db35e48,
0x7ec706c134002901645580dfb000697d157ac2338e0c140cda2a654ac6ad6158420cf191db0000db,
0x36918952565497a9297a0027fa059c6c0000a9d0654390452a669346c8509a4ea0d6bb9a8710ca7f,
0x35d1b950f53d248871183c23b628000e68c5e8db35e544e8c192a198798a252565e800ac2338e0c1,
0x4c800655a609439aed7a0012a668327584a5e9d0b9cda62ab08e0c14111895a36404f03b22c12800,
0x4d1d51404c9a4ea6c0721c57a0452a4c9d00e6d70dc4a1a6807d05f128000902575aba4c86912ae0,
0x6542a75450131b410c0013db51304d756d70aac07404113c000e5d00902a759d513c4c6d84f002e9,
0x1c069128c31c44a001d06543910411b5e9130c6913c009f5311280009ce910d9904caf06c4a13c11,
0xd90584374c4c135d513c240944aaea9904532b767d4c44300064166ec6601fbbd9a4ec294c800,
0xb5dd6a6d9a30c3218869a3c5970416afa6e1682f7e439001d30a9d065439045b513c001404c6d04a,
0x3ecdb3836ae6680e03c9901054c4305015129d513c4d49039090250aaf10e400741950e44104419,
0xb0c43000080240ab1ac7b22c9ab6ca0f0000040200c040140601c080240a0300db06cbb32d5b580e,
0x2d40013d61ad14d5221e13c00ac23852165ad04f00016bbc4a00070a65f8168587f1c014600b0ac4,
0x4254d8821b3b8ed862319148f4450b988b5002b48d54d344dface214615b2d4bba8a413c2cfabd72,
0x3e800ad148344c3424fa87a1749cd9000bb8c8ef3ba1f30c0044512938bb0004ba34b558965acd01,
0x3eab33bcee486392d400880ee860fb2ee5c8c5214c400520d1ac1273e8bb9723148524001093ea17,
0x584ae326338d8df3b25a8ad7d36400a65f81644a6ec6082e93145672d5a310aa23656139d244c509,
0x45d5d9723528934001184864d4c4003d909acd183652785c904f61b8ad443b2af4900087948ad21b,
0x148345444c5348c527ac21987161324ec3c235ac8df45cd495e4d9490d21e459698d4d0005524c,
0x12a0ba4dbb59c5ca344b68c42a89244d2b4880e75895d3b55348531939002d400ace454050d93553,
0x54d0b54c0048531ac4f4404ed3ba2b85d494f64fa1d654d00082e0518124000b22d4697f1eb16c73,
0x2f95300153ad24f1e90d446388c64a578ee874ec21a4590e1f564fb7890d0016158a381ea203b645,
0x8e24c49d0b8c645444edac4ed0023530cdf33cbeb3e525e8001ea38871544b8868c68d3b96b89a1f,
0x21a218e4be352d1946d3b504a002b43656549da3444004d2b34050d52149535a3109e254d7a58562,
0x660af0801f668432d67f4905159c555a1eb129bb65c60a4ced3d9093eab33b918486373b22b52511,
0x109de2d4d4accbf50acfaba534544a000e6356b194cb82f2f235000340feaceae56cb50019b3a826,
0x3b4006484a0a02966d9a0604a001d61044a054b104d3b9fd98492e4098e80b055806ed1cc16a4dae,
0x1a5c71cd1165eb70a44266a8a084ed0001d07293444002fc18b3d9a94c2938d3b9fdf865c7305a93,
0x551e28c4ef6280012d4da345c805014357a0002107dae660420b2b754c0004d980b0edad859bb070,
0x1c069446ef71c736280070dbb16ae41820b59d6854d9a0a5d665c410b1982bc20a4ce48ed7a68c42,
0xa65324c800ace383b58aada991c069699c3b90737aa12bc0ed0001d444601d5bf698001658a07532,
0x4851833a37366212184a002bf8044b1728d628003a9343b4ed0001d4c8701a5116987304dc74c800,
0x50b04c9c354d9a0a5d64ed97106e40b12466167154132bc206ec60a4d8a3a8ed3d9093eab3878ee,
0xac0f72561e1f4d9085ae10a885863556d0e924d90019a0a4fc7584b586858d55444e56364000a84a,
0x596353b4005354286cf6000edac2335210e86e493dced000e35864f8d54843a19924f73b40033619,
0xe35864f4c8003b47d4c94d50aae56e3838d6193ced0021eacd4856d658ce4f38d32000f63b55b,
0x38ee62facf94ce3002b08cd484f10e9264a595b20014b53532ac2334f11343a48ba2363f2283b153,
0x700d9001c316ae482eaa145680b99b804b0170d938e88a2c42364001044ba90eda299d0868554db2,
0x5007d3c21e8b54538c00364601d5bb36400af69a08059661bb098e8afe75366e10ba6eaa82116858,
0xa79d00028a674166d00038d1356646910ec6c8006fe0f0859a38d1356646910ec54c00aba358d0fc,
0x54c0056d59acc7d74161ac1485150486e50500aaad6362747f8f9d0002b4522b05790c46d536c85c,
0x82eaa849675a1b4109533d9421f6ae8655b3d5048e10c46e5554c0074233579614311b54db21729e,
0x6c9d08cd61bd6353d47d879530015b43a49740003d9421f6ae8655b3d638bd5b2001f87e4701a473,
0xb86074ec510a5c76681f74c00070206602666c273a553afda716416ad9530004b54c2eb8e6e0599d,
0x660263a19b09dd61055310c0064ebd058601d66e6fc70a645a74c280999810c1f10c007dec30bac4,
0x36400ace1e56cf5412334311b955530002eb8eacaa860a0db2879d03d633bd4d9000d9b084307020,
0x968bf60a524c80009ce94ee7f49051154d97e1971cdb4aa8427795350aae8655b3d5048e10c46e55,
0x869d30004f52d4d5087b3aeae4ee7f56d59b91245a2381555e806b51cd7d5f2bda68d0bb9322a192,
0x5849c29ce693e5925c9c002313be3b74e19500943deb5921745f89c29a52270005214592ab523c92,
0x2288a000591d69a27000844701a524842ac71d6718168af69a3409c8e0a739a5922acf94c8a0015e,
0xaba3350094579618d5d5ad62d6318d2022a5d5769688a001745f945b3e1c9488061243754005650e,
0x28e313be3b45dd5aba1a2a0cf9488a000943de567540010932a82111c0694921071d6718168a688a,
0x8850024a5633c0093e4a244a80008a6b99d084162fd9a70eedb3c294eee480473af6aa3425339a38,
0xa80cf0019d6d2ed6d000438a8585658daa71c210ab060170cf66aa40852e6ba1b4fcf7958cf000f0,
0xb90515a2011cebdaa8e693ca8334912919285e34060ef669b438c8a000a929ccf7dc701a5b41095b,
0x885003ee56814003bcf08c202001b410aa056d658d4cf0008aace1e520cf8cd61ad07b3ad3b9fd24,
0x75400ab9d53f112abe343c225002b3398cf816ae8d4fc2acae9624dabc8e5f4ec8accf000a743a02,
0x80473af6aa33dd56d0423daa0228007551345eae8d0fc3dcef3c216754008950e809d5869003ee56,
0x3a09c229d609c2966821061ae649a11081ca2043000413648a1e8b064818668294ee7f492e414567,
0x77942aba1956cf5412384311b954cf001ec7fc59228001bee4128001c464b144a10c152c41366026,
0x6d000a9eac1d13b0019736442778cf9b816ad85716a9faa8733640033d5333c006b99d058d900042,
0xb3ed1b4e2cac0f5946d4364005850f92a2c002b387965520f592af543a33894006ca1e740f58cef5,
0x5e9345e8002727b6f86089400098e8228273a42a7589c1067c054b104cd90bae34edb467625534bf,
0x391548ee313bc430021e3393c886173bd340004f1ed7aace1e4d121460ce3ea213b8868dcfa00109,
0xa5d6106250aa797b08a050b015c59168ea6f924698605a197a4dc9170fa8444278934425014c638,
0x664d9001a9a54161d0001c0749e87000024095ce9aa6daec111304d10e7a128d9660132bc2007d9a,
0x80c518c000a4876164757adf01482f82e6d132250001d059926f800a4070a5474075925e80005413,
0x99000ba92a98800b7dcdb6adcb6dcd00041139cd0a02673c42365a95e9be89470a3dfb1d8599e9fc,
0x505468667d000d736e549a400ad21b5855d4fd418ce595695d000794b21e5214688268000975221c,
0xb4ed42f4009f67e304c59a63356958964bdb3e539f800866b04fd5f35e4d8715834cb62d23c9f800,
0x2c01aa4c4c10044af26d73e966a5fb1542f171ee192069f92c4acbd8721d51a83000c02f6cfb4651,
0x1904c1489c7f2979dc2f0a0422be6e66ee1bcda90c8b04a99aa0c00afa92894591d4280ceb666d9a,
0xb841371e9f00019061c79fdc309c289899ba4800a48371c28a002831c2baa3dfb1d8599eabcada03,
0x8496914a7a1929266ab9b1ae171e7f70ee204ceb0cc4f9c6c7000270b5f9b18000a0267f2b90019b,
0x762961542f80df07b870170270a064afa06b84336681866e7e6a9a912ec7002629f9ad9f80027204,
0x6b8428967a9dc52802250005584a031304012470762be8942e0ce836681889400b1c4c10044af26d,
0x2c0e91485584a0313040110709b5d8af82f7c0280cd9b6681889400af04c81052ae69f148002bce8,
0xb3e53b1c000501a9be800ce8300019061ab9bc2866cb098a7e71a061927e0028a1d8591d6b6896c7,
0x9e2c74c12fb214131a1bab90243958922c7000d487eb18ed4351d5f5724cb20009f4d4ace382fd5f,
0x89400a6e6f1c45e05019722c80027e669b3a0ec7a6c71179c89f8000a0eb0cd9bb86802c4136adaf,
0x80c401c2967605c0bdee1a6c809c289fae12bce86bdc69e12c190338199a4ac182f61d66d462c21c,
0x669b39f9aab2014054270a19bb24001384bb5df00a0337727e002251384d116bc9b45b1dc55ada04,
0x1580014a961d45f0dc520020415456148520004c10044af26d7605b1dc550beb6a5a037b81605c5c,
0x15604b60009eabc728691345c84e96108416aaca0005916c379eabc728701a44d17213a7442105aa,
0x138379ead71c069829c784d6904c4213da9158006683315ad89eabc136d770c6419437b285600077,
0x829c5b5d6904e7fae5fc2c819b859a3a43075a6b13eda000270a0eb6fae115817ad9926805916cb0,
0xadad805e7aaf04db5e7fa6c1410452a5adb1909cb1852000377285cb6c001645b0de7aaf0701a44d,
0xbd24956e2500056aea030c0517f2b9a7c27158001a6b9a7c27b1a9ba684117e9615800896c915ada,
0xa5c00158142c27f70c270a0eb0cc1daf870aea03a443014441a5e77bcddc2bcf6894da36e3315800,
0x1580019056668190627f09c283ad9bafcb006a97a52911a9c7a48af158001044fa58791829281051,
0xc42c061de668480cdb3af84da5c009eabc1304db5c560de8a1c06905817ae6cab6ee1a58271069b,
0x9ebb758350c67c3669f0020480c7381000a6e0d09c2810ae16aa91058701ce04a6a9414c1a7a99b,
0xb24005213c862c6000b006911a4d9605cb16684f0cddca7c00a7e9ba5c27145eca5c00151e97b061,
0x66833afaac0584f99927b1acaad21b585193f24c49c0053502acd658d63229d54932ca002178614d,
0x98e80c42cb852765c164469366c1b2c5ae109de2d4d4accbf50acfaba53454bf000eba7d9b2c418,
0x6b8e8a7d4d5221ea7c00a7cfe50ab35955b93e3346a9f002ae8655b455038e24f5869f001ec145ea,
0x585625954086233942b52f11527653b1800ac2195851a3f8fc8d64d44ec6000b21f59705a9306d99,
0xa7c4f2c4793aa7c1445459deb0c59605a93a2abe06c646b8423d9d8a7ac65150352104882b486cb8,
0x1ce9aa5c4113a96170bf09ce90b6c6b29cf364421d0bf000260c5deafc420541365dae05aca0004b,
0x13a9618061a6831b18273a5eb36451599cc9f014b7835664169ba620c99a7ac007b1ea146c600070,
0x4d9b2c262668300cebaa08707ac008116814cbfaea8f7ae97a69d7180270a1e9b8454a44bf00041,
0x1c0739e1ee1a697000263a2e19bdaa059eb6b449afc18669b30c033ae9dc1c073a0deeb1c6981000,
0x7ba7e0020473c49a5e9b9bc5d1845e050197220400028b86bf6a8130601666833a5e8fa4461a5c00,
0xa28b0b5c607c0eb13d33a5d48ac16157e3a9f800ad22058546ac297002bf77018669b30caba1ce7e,
0xa2ad7181f09f80077026366901d0708c0008104e9f8268c1cf126040027e1244b6b5b304c1766e7c,
0x130401126d762960be0409c2e9fa6fa6c140545d179cbb20560004e8c04912dad769b304c2605e7c,
0x14351e1c4ad2d9f63b9651841c00ac23851d1847e364ad2d8ce218698941d79968bf002b6158bf,
0x8e4bf001185723b57000aca1f8855c581464064c47c002fd5f58107972b29f5414b52c92e37560bf,
0xaf26d9bc5a05419669b30c83073c498c2bfa41a93a87305a8006e782fd2f4c11f50d475724c57d60,
0x582348e63b2a547000731828f4bc004b12f9f6338dab08e0a94b5479661a4fd1f001d77584c10044,
0x147571604c22187cd051c004c12d8d930002b24b6af8dd0236220954c25700050d47abe4c4ad2d,
0x7da822c4136b52fa00c62e14756119ad2358e9024ace6876b33415c002f2318bc352cf8c653370c6,
0x9f0b0069896b449af473a3e911c55c000afba52a624005719a0619bafcb0121ad2bee94a95c00033,
0x1c64c0019bafe7c2c01a126d7af670a44331cc6a669c7626040004d116bc6ac5a0595c6cc1866ebf,
0x61ad6684c0ce7e169f6aa92fa6c009ead7a45c71a67e000426a816a2a040619a0cebe1c05aa467a,
0xa6d9b9f01ab5e911c06984e8b15cafb1ebd180737cdc3059eb2fc0013040111ab768167aec700013,
0xa468b1a55c000132bec766e7c06ad7a529117c6a1cc707ce130b0577c95c000bf09c283aee15724c,
0xd59aafe7c0c848b5ea1190650de8c7d85c93000571d6748315700009c28b855c6b67e1304a7fed7,
0x6a47012285170677d2c7002bf9f048b5ec0066e16682d0caa1190650de8c7d85ca6c00665980642f,
0x7cc2cb2000758313664c2be9b0d66daec4c15ec7066c06a8719e84a72cb098ac70019a0ca6e05a86,
0x57042b1c270a2e16a816a2857b20130627e6685a0cebe5700066d7a9f01a126d7a46941a85f1cdf2,
0xafe821203377547000b104c18669b30cc487daa04bc570ddc617069724c62e16c51d195623551c00,
0x166b9eb2fc002fd5c13445af26d1682f0d5e099c273ac1651dad04d9ba08b0624336684500147,
0x15c6284deb0005a1295c05d9a0cc30a752f6296c0028aa4c571cdc1570004ce97522b057d618e947,
0xb1db3132bdaa81a0b99b5b00006417a06be0682e66ec7000273aee166dc32c01a5b04f51d6c00065,
0xb1d6c001f21829313044762ca002e166e7f2c189669b30c04cae9111cec7002757042c1a60f17d6c,
0x49eaa0b127002bf9f04bb5deb5b07016aba70430668199fc272fcbf0016c05a8a6babe06eca0b8bf,
0x130160c2ba1c12765c2c5b29daa85f2fc00756b3816ae3f0f785cef8d11744a485b00009c33a745f,
0x878d53995b59548900e32a0a5294000b16ca75dc17c49aa927001cf098e82fc152c413061ad6b99a,
0x15b594d48ccd046ce3350007fca5294002d4d4ac6b345542ab8b5000f6acce65963a354004cab3,
0x5a8aaf857491f2b286131a7f2e0b3129683547a1ecb5294d4ace385095e46eae8ed5944cf0918a5,
0x596ae8cd4246ce32d400ace385095e46eae8ed5944cf0918b5000152c41866830ae9277659776049,
0x15eca3180066ce913cb21ee7f129cc1ce0b5a0b5aa82ca7cb50002e65dd805a8a15df21729e2d55b,
0x3182caf473a3c57708d456d0eace38535425864a864c52d400aba33508f79a61e304d40019705a8a,
0x26665c300659a4c800740f74540086e19520e3002338d56135400314f7864c6000b5050b006a7f,
0xa2857492ca7e5f259c1a129cc1729e44cfcabc7f742b08f94560e614c8005855ead2b552174891d0,
0x4c8002c0e966cb5000e8296bf9f04b126d72d47d1f0f64c8b03a59b294003555938d40455d84c816,
0xaf857492ca7e56706d990659a4c96146dd0ad2501fd484021c75400ac10451650ad517276368f87f,
0x7e5680681b66d992c84f354f638d5b56540755d50026665e750645766837a30321729d8140005a8a,
0xaf5f60bc329aac700016a2abe4902e146e166dfc665116247366aba0ca9f001d881416a2857492ca,
0xb1c2e0b6bea76aa05d2f182dba7c00b859b9fc1a5701766ac715ebb0dc2f1cebdb1c0070a851cc5c,
0x12dd515c6170a851728500037a305c75400294d9afe7c12c49b5cb5a7dd51e4af13d992c8a50029f,
0xa49595015ca7d6136eb489632520bc2ce2429400ac14831625860d22ce3ea7c0066833afa9d77016,
0xa48000669271cafa1400294273aee1a14170628aafe7c2d59b15c49b5c4f069241e45159cf6354e3,
0x8d692000a51c05a162baa3e7aaf057b5c4c8468681c4b14692062852d4a50019a0c1f39dc6006e8d,
0xaf41bb2800065992bc1ba4989a7c5a1d04912a9373073b1c009ea7fb5e9f0007a3a57a3dab356d65,
0xa2ac74919ab28b03a6922bd669da920027ab5eb914600ae40016abe1d0321244f9aaba2c8351cd99,
0x28f70457b28001cc67a36c7001cb730699d8001e8b03a5cb730699d8af3dab356d658d47a00016,
0x8795b595488ce4f360ac90cb72da1db7000aba19378e0abe592d8c226228b70009d81a572c705eda,
0x2023b858ef30800aba33508ca586b3879185224f484a3aaa4a808fb88602000172f55cb714232ab3,
0xb719a6ccc2af68d0bc5c9a9f40c8450020256ce0ace38535424054b5864f86509308912a2aa8a0a4,
0x570ce2940011441138bf108a53a828098d9ae45a1d04b1244aa487a13cb2665972beca1ce0b5a2da,
0x2fc00ace1e56d65522ae8cca528d1a9299231092304d757255390bf0024f2a103230a4648d736e55,
0xaed45492b559ca20004f2c8eba7c5a2fd4d50aae8655b8e161294a346a4a64aea248c135d5c954e4,
0x93aca2aa593219a0ca9d754601728d308002891c89491248c4882503c4aa8d87f8fecf275714e26d,
0x815920b49e002361fe3eb3d81268894e258aed73808002a89b8da3e1fd4b001248292400091248c4,
0x1715aa2430800ac14827ab427800310da894a2000a230a253692459d4b942023789e66a5f464c1,
0x940968707f8908bad55e9b5d80bc9e002258c8c24e2b79b42d3b95eb86f38eab5471745facf948c2,
0x15dcba86d7278001044e2fc7d1f0ea354e33da7c56d59502d728aca1c0694916727961ad148308a4,
0x167145d09dcbf001a105419b85b309c4da6ca200013279a105019649b309c2d1369b0d6b9aec4a,
0x2fcbf000b23ad9952c0013cd538eb456540520bfad47f5d21c91acf24ca6948bf0020049277168c2,
0x3d8b11f15b565409f0c259c519dcbfac148516b4ad5838f87f8b63624ca62aa5294089224005855e,
0xac6b52b8f120d8e91c83000350bebf76415105a024c0012049279980d42f28841139d852c4f354e3,
0x3863427800354e3564da500c4ab4b920d615791aad5d35d21eb3c9594c8300238ac0a95214540ca8,
0x8ceb02a4a740e36964864ba8d320cb86883001614689e520a5278008661e254948724d2192ea34de,
0x9b6bb6604c1345704e11afda91c0ea0a2b95ea95128730b41d72e0bb5d675a2a1106101708327a38,
0x7804d224006a448125b375c4d0b69badc3515ebb20c0064c3120dcf10440685d20d0340004222493,
0x4061720c0057d0fac4b88caad2b4c7970a50009e57d6097107278008e2332a518ac51f278000b64c,
0x5419668300c9d21088306c8975c4c1267daf1b3782bf168ea27abe296388ceb02a5183e2b1964b8,
0x8ceb03810e52146ac4a84cd658e0ae000499f5dc098d96a41b52d9129419ac1b35215d27800680b2,
0xafe767304b83c73172a43100013044af1d81682eaf89e73dad09ae3ab0ae8b1485361e1f54730800,
0x412b22e4dc970d0246172e400398dc8c4dc002198794d2549493e1c398ba8ed07002aaa752f38000,
0xc03166819a7c5a128c42c4136b8e00b91b65cb98661e41cfd251d9871542eab28d0c74525731c00,
0x412b2218dcacd5b398e2aba5c8dd40230b78a8dc000d03324f874dc2e0dc002198794241c0073c26,
0x2e0324123966a55218d68dce6000153669f098300c45a3819a4902e46d68761977644f1ed0752145,
0x398a32b11a2a4d8928e0aba43240920c91b200b766a55874c03980093ca824503230a443e1738197,
0x4115e9199a954d62000028cac468d8928e0244f82483246d97ac99a954863021d2dcb8908a3002b3,
0x24c193819a0c88000148ad0b21ee9f169245a0e628e4f2a09540c8c260a443eae8a0e07615920032,
0x6c2d814d8001fca7c300659a290001460028c00168e0230003708041ebf6a69009ab906c7066191,
0x731671ccd8064dc3802e0c91b762a4941d05ac9687080000310b59965c1b37000669b30c0322fc8c,
0x12c57a7a9c170960016131c422007d2c47c3a8d538eb4afe7c565405204b56d42b5ca32905a12924,
0x8e0a929e36311d91093c6b8b92e8dd8861a958942580013d6521a4f884d0310009d9cc312bf71042
]

private def ch_4_1 : List Nat := [
0x8611e24a5c0d0009ea9fb5c192919a28c30109cf290001684a3802e0c9046681965c1b64426258b1,
0x72e7673042564e3ad19a2dd67761400c9458aab57d2be5d5836385c39e527217315e5aadc1b2e198,
0xa5e6899080000340699209c831044e308808ceb0520a41684a259240c42d371035a0d973cb206620,
0x462b18d95f0d00075c41138a423093000932244f2240064c930d44913c48288960021c8754620c00,
0xd0000d0792bce86614b98c422581a64827644d90659a0c88924c4c4b0496cebf4ac834061eacd46,
0x603066845002bfa40261c1996259a0ca806706a17df310c0010d95045cd14856116650d0b03a592,
0x1d46b71452001b0115a9058431b4760dc7014989665c60c06b1a5fe10c00669ca0c99ca0052000d9,
0x2255a5624d505398a61b8649924c008ce358d0ad22400872af305589a6331ac00715c71d8560019c,
0xc13157b9a6386418f29e619617d28800872af304c59a6338e0a72580024e1c1acc524c002d92d,
0x9a4b7000962d8b42923335cdb8f2cf34cbc920a4001595691428a19ac1413f4db9665734cbc94ca4,
0x81a2856141934c2002af8b8d629d7d5fe5f3080036e6995cc13f6192e4008ccd762e432da1c304c5,
0x5061b8648d5eca28a07c234003a0a41f1702dd59568c28661c5056d96606560a4000c15ecc25b4b6,
0x3157b359419a65d8e190158002de331f0d736c962d8b48f2cf34cbc958a20015956958abe4d4acb6,
0x29000060172f5a9afd8914a7b28c5616c5580e981c1c6190a47a05c8188d288794b12b872af874c1,
0x9c45213a7ba00721c29114800b3e5131000549518e8c2002bea2870a1857190667b8b7002692ce3e,
0x6a81634013afcd81c2807d05f37000a3e911d8d8002779e05a1bc7080ec6340009ea7b670c7002bf,
0x31ca33704e7703f3401d6a4139dcdda3e861905600070ab1f41545c75606190dd000d09c41334000,
0xa118000170759a0c032745cf09dd21383fa7db3140c78559c398001084910c270a0eb1599a0c032,
0x119ab9bd8909d9a744301480031d18138466a84328c270a0dc0c19a0618914843001aeb5c136c271,
0xd337a3c37000138466a9896b45031ca3a268b1c45200043142bc6b452af8701686f838430004e,
0x1f09a9125658d3e9651f000c15d576ac21c35d8b2d8b4372586358f462459107c468005b96f8bd18,
0x63d1f4a16e4f14555a595293e97a185251f002319087c5140058d8e62e598fd3e26a484f0009163d,
0x4a240580005895595a324f8874a5288993c000c447e585fc875f648559559665f529909791f0018d,
0x9863d2749d000d634cde8d489588aa580b41fa1c858c124a551f800370b6870c1954929521655929,
0x9613c0009d3051aac29662d3a986206012987a421f09d000c447c872226d9625563d2097e3260128,
0x280a000261642381f2278a928274004f93d935564f09d35c9fac25830487b52cfb46d321c006353c,
0x6412297a5522c8b0012026a358f5145ba4158c005257dad2584813c000d7ac0c15ec9d5257dad258,
0x1a5d1afc5b8360c1faaf2d8b421e4855955964a022d1a4e696280003111f9b53c58e585fd0897eb4,
0x31e753de4855963966582388e0005b8308746a48a59564e65931c0031da9b5c646c1c270c270a0eb,
0x238c79d45b8308722e4821c0031e564f8f79361b5914d97cc70015643a598d54c5965f31c0030619,
0x8cc8b4393e9588b0013c21cd78ceb03048b4f8989209d43a7521c009356427e38961334222022c00,
0x8608b000878345b9d48b23a48439108f258b3d7321c003dcf93eeae86a58450f2481829048e000d7,
0xb5c64708731a68109c283add121eb722cf73e4fbaba1a9610e3bd208c8870024843910226583bd08,
0x2b79d47e16e0d27400abcb62d0876358c9610886eb43f56283573b3e5221c001d473199c123800,
0x6ba8a2bd8928050af26d23a7bb5c6470a811a4270a0eb74487358deab889274f73be162d8b437043,
0x3d967148bc31619871402d22415800894db8ceb0284c18f8a42d21614800158e610c32668182f452,
0x9dc4228c870019c1dc731b92fa3e0e7fc6616871b15f27d9c2a4432b08161399ab0cd3626c46ba07,
0x5f1828f2b400668307cedb180a0000d6378dc8d6332d8ad870c124a5527c00715c71c49d001d1,
0x274009e863274a005d8931e8a138466a863000661c68531c001a4a318e8fb15f11c6c470ac3b0863,
0x2d0522f0c58905600225148d214800098e87c8c60b89d920db43a3327400358561f507350c143a54,
0xad10a290008721e2d94d8f6b4588c7000bc316cfac21c878d72d0b65363dad16228000158f6abd3c,
0x9c287c8561e4a0b24b33bca4abd3c920b636d10ac2583057388c56000d634cc7306542911258ab2,
0xa026115d7665c11398905a706683210c001c5c2a441613a700c99a2f5896b84281d672759952d98,
0x7d84e118ea0a1d281d9959aea41cc19a6388cd5b1580064c43af4ad18d9c1dc731ba8f83866159f5,
0x56cc7000270a1d112448a346d1746c7d8c7002c0a5027125d1274002b4771cc6ea3e0e1985aaf9f4,
0x39800158c713abe1c05a1be0e15800274c7115999bdd22beea14048a346d1b2823a907306698ce38,
0x5a6488193f3c8002b59c18cc7000569e8e631cad18c560004ea7c273add121cafba8f6894da36e33,
0x9591629d5895e065d5699a63829c003fd0295e1b6113f25254818c15a61e25000aba338d4db55d19,
0x27a29e9f9fc461c47228edb7d0a7000270a0eb74487108132beea28ebf7ccd8b6c5c190f236894,
0x4b6698d85d0006b4b4fd226331f5571ac0036958958fd000fd7246c1b5f4a40671b0001c8a37d0fd,
0x4caf36abf86c944fc647546c00045666c0748afba8421b05d1868c0de8a1ad3f50e19aba1a30558,
0x9e0132beeaafc551b06b756061906b001021b21b3c93f191d51b000a3e911849400070171c928e78,
0x1bc56000a7174270a0eb744421ac6ca3cd8a45f51c45d000707d06728dc91b00025070172be724a3,
0x1746c18c7318c00a3e8615c647a45d00016158c71744ea2abe9b8359c413365ae09c42340a39e88a,
0x158001c05c724a3a88a76a413366770a0dd7703f29c0012448a34a700042119e27442f09d971ac00,
0x18c7029c6c7d06a18c002b4a729c00a3e8615c63000561adaa18c4e2b4a7a3e8615c6483a039e853,
0x36a54ab5514a6b111c006683215ab66804e18c1da2abe9b859168359ea9f39827afc8704c560006b,
0x5896591463000de36aad95928320c086669951038e236549212da4f25d498ac6300047ac23330503,
0xa28270b4132bd89ba9d2a7eb616c5a15e9511d112b5f23a863aba33320d736e6925aad4e8b64a24a,
0x5a0ea1a8de36a5630172952cfb46d4b4c6a002ae8ccc835c962d96b8f24360c6a00042119cf745ae,
0x2bd89ba832ad86cae4736720712c6a7906a001f2afc2d12de41b0000bc357c86b000270b69fa79f2,
0x4d89ad85915c6b9b86c0c86c000280d6b9365999b589ad85916a95a4c5029c00198751ad989b813,
0x374009225962106960d0000d661659961061b0001a8a71b19831c597a1e928c6a001f51ac6431c00,
0x1b0d02f2cf312534e4d0000d0298ddac4f13ccf295e545d4d0000db622473c8004e50541a5496988,
0x1e52c308f2310bc9a654ac2383497b6425d5014197ab187562470b4212413cc004e939880f20015a,
0x660270be983cc681244a9e8e61a0009c5d90c83fa785c1a1fba1468000649e85584a03125d9340a2,
0x398f3124506b9dd62432adabe168e6001111287016a0e3cc009e8e639800166b6060bd625ae6654b,
0x1906a0004ea286a2b46129c683cce615c64ada7c060680002f0b5989b8130cabf7904b3cc00a804b,
0x505394194a3763835d8b974e60018f64260374004ae1cabe1d304c55ed4f504dd9758e29c009f2c8,
0x9625b34d22904f3000647a4d0288794b0a7774e6ac6208751c4790a420b42125896cd348a4129c00,
0x9625a298fd000a21e52c3cd414e506399dd4ae1c3157b9a4dd8e0e6002b18821d4711e429082d084,
0xc8a73995a3fe4d56206170677a06a001414e505418fd4818f8e92c496193157b9a6288e07c3fc00,
0x62c840015a3fe4d56206190d07a4d00005c19de829c00a2a7e1a8d81dc591da121547027698af9d9,
0x4e506374d79a4c42f084002b08e17b374dd002b18821d3cd1c479082d0849e2589697934d7e9823f,
0x288c7afcad1849d274003607516476848702769829dd9210a20027a21c8700055340a21e52c21141,
0xdc70718a319e7c16c55b629882049764931e52c4ae1cabe1d304c55ecd6561419a65d8e19018c00,
0x2b08e09133965b264b2051d8ea5a478680001d18c68680182f5896654b660270a02f7446a21c9d,
0x304988b62a2d8680021c878ba1e48920400304ce9546a002ae1e4683924b3390a872b42e9658ec68,
0x3d94d1e6b48ed651a00033891abe592e91eaca5848908ad093000e13586a24400415061a14050881,
0x3049124eaf41506260b63f62a48149ad068002b0870d72d96b9123d60c810006824eb087081390ba,
0x744426a84ea2a0a05c5514d68adaa57fc4b28d678505c7d06830172b3ed1312d3b50680006856481,
0x3786a5729514093000cb868ba8d8d73906a1a8000bd38adc1310a6320400aec370bc351c19709ceb,
0x6a47010a957447609ede27400a4c4a1c05a8389d000bdad9a0164571684e2066d660132bcc8aba19,
0x2740032c2f65c2774442ade6719857276b60609d0026d660132389d32c00138466a8a20009d141fb,
0xac21c87a196187f502258917132c00338915deaf920ba6198161e218f87f32c00a289d9ead7191c3,
0x9ea9fb5c273adc37448715c621944204caf0de0a7cda93d9671704b850cb322ae864de1a862000cb,
0x270b5970b40010940566b76a42d12c505095b7920b8865f0c8ea1fdf69f18559e5888d7321c00,
0x5a087ac21c41cd7390b62e8ea1fe349f15959e3d9118310c00304ce246af2d8baaca1a390878cc87,
0xb7a7bb5c56000430c45618ca227417ad9a01886824c5b168572066d660132bc8e0b5d1109a91420b,
0x7584ea7c731581d446be0b8620d4636b8136266b12c506cc4300042125de18c009ee81b5c620002d,
0x741c9b8620b8661d473672997dc5016826698d91a000655cd045b5050b0068439aa65ae9d41c027,
0x928ec44d62596349148220400ac2338e0ce3d50e44d652a6562a2ad8d8fc535493b21a8ac8220400,
0x7c0680029aaa85a20800180661d59c6ecb104cd93a2e36d081392e543d0cbd59dab4f53d13a87248,
0x2ac098d978a8710882001f07bad7204000529f1a1970ba6e0859a2046208199098821413b16c76,
0x42d1795487002b286a212251b45c958e24d2a491002b0872198791b3c095aca3b8d0be2a6cf94c87,
0xadcb205442afdac3a8af0819321cf440144406b4886b32ace73c2558d90c21c0021d043d4913c2af,
0x1987521c8216000164571601664c20679981082677a110b870ab058000872085a161c0160000b997,
0x60c910021cabd0442d1795487001a70fdb107d986b026109de1d4000859a6c44b162b6a648105870,
0x2700024cf5ac21c430f03b07f2249156493000873c0ec1fc8956491432d48facfb42d224c009123d,
0x3a04233c7d2c47c3da7cb5ca3191f97e0731c08182dbd59c5ca9093400fcaba1a44d5b3c2508d91b,
0x7526daee6a09ce90a8117584e1a0589b82e2707504cd96b026109de0d00012c506c49c07d986b026,
0x65262139b31883e0d66b10c0010a66761e00fc41139b36d41907111188630d41c0003410c24095ce,
0x58160026c78c19099b39ac3e16000105d876844099969ac1b12e936cc1606594058000501a65e6f,
0x6e2d711c001dcad31c43001b5104447684a0c6bd1dc737301c002ba1c073071ad04caf10db51604e,
0x13858109ad04caf06c1c11e620d59307000775d80fc580001c076ea98a8a64c317684710e9316a73,
0xafe8f12c8e6ce621a0000983576c3f105b36d4190686264c736268f238470002e058326681965e6f,
0x7684b6cc191d4622041b231972bae38b14d5221e1f547270001dc731b9cc1d4000501a189931dc73,
0xb5c56001ad04caf11c9c0c5db0fc416cdb50641a0b41d98a8aaf84316a736e2d70b4001a1b5105dc,
0x501a158771ccada3e90174661241d1ae7015800188560bc31075d8666be0fcafba85a6cd2a9cdb8,
0x6dc700b400159b51d4417602f2045a16c8caf8496a630afd930981b2799152d2c200194adb315800,
0x2c8194b0806cd2b2000005413651ad8c049158000b442158d9114260c593069b5105dc1244a230e0,
0xb6ba058701cc2fafaaa2045b11db50501a1882d0004111056201ad2bc4727047000498c19464c9e,
0x8c1a976d9311d2c4ad5020d36b3ed1312d3b50470027d296b08ccf85615aac64d2e10185c470004e,
0xb66f2c814054196d475669b30f43e11c2f059e00c04278c1c000811685bafaaaab040110ea099d8,
0x5309988480000db36a331580011d294cec911c00308f29a6548ccda11c009ce72b5c2d000273a41c,
0xc85811c7d15aad4a4809a5393013aac64825a4a590aa21a3b20000ac2338e0de2a5658dab192886,
0x987376a8f0fc8e6cd891a0000bc3505ae166c319bd97769beba83fa29b310e620b45a16ebe44695,
0x6cc810f85a16c74200006b4132bc801a26f78ee1098680006866db50984176868000140686818993,
0x16c4f1d09c0001366c753a8262045a16c7412c496cc4a82e925a2dc230009bde0050150642f64875,
0x41cd43055b9a63827400649b5105d82309c2c4d91141809aba6687049c8c0019b1d4ea0988152c5a,
0x64c771cc6e2b6baa3c5d114666f97a81c4b125b39c0bd98832665dd098c67fd672747d3d85211400,
0x649b50d49c058001142f0d41616267762e10c4326f83f10599af9b36d45a9882d058002301406862,
0x66c13061ad669b3108330f9dc0fc406a84a6fa79afad71c2910c8001a042200162bce836599052e1,
0x7a8a31a0001885b1d9ba1880031ea0184576e86200094360c7174001c05aa44947a6d711400649b5,
0x10c33669dd6243e18880000426a9d86fa8aaf8430cd116684918c3117462060bd626bf16ca72108a,
0x5d61c252572d87c630912440025a482d8d637a548f0c1b3e1e4dc94001b86ead7230006a9bea2abe,
0xb5deba45381aeea15aad4a123244d635d848da5695cb6300c85f97c88a284dc7c8ac6b00254304c0,
0x19a6cc330fabf9ac773603129ea2724692580016ebf0f86b6cc6b00272232d71cdb92500016e7c,
0x27106274b64961690128278003723d961285b920862414291d9549d002b1965253709c001511b06c,
0x3111e5da582a0002d1238721630535310a5000697a9e84686c31135951555594e278b448e1627800,
0x901281b0003723d96128482188e90a3c6559051d2b800305398709c2d956372482ac0027d3e4d659,
0x259892f41765a8aaf8312385d76a931b0c77a49e1a0001b0a52a0ab951555594e271062b8b649616,
0x2545554e1acb6abcde582352a86b000dc8f5288610827658659101ac000bc686b4132bc801ac94,
0xabe59b3cc42d9568f0c12a6b0890ac4a1451ac001acc12ae1c83cb65d97537258462566349a8f46b,
0x20135959555594e8fa4d4a098862274207c962384418f9d496002cfb46d3200002946b27d3d4f935,
0x95a33284d28f96e8fd84451e8268002bd896a88e10a939eed7192911a46b358d7abeb02d0b6306d4,
0x9c306b0870db2da488f15829a062e4a7270009a6548cca18f96e8fd1429dea8188d27000358d7,
0x304c55ecd650669976386408d0009a314bcac219872cf35d412da538f15a270002689c34cd29589a,
0x6aa0416c77154d87ba931a4641266b2349c2d0b38721631496000793a12c29dea8188d4ae1cabe1d,
0x1a1932599a6cc330fabeab1be16c77361aa7babd1a442112a279c300c0002f4170628aaf8966b442,
0x8fd8e1ac00ba9352006805ebe1acd7b52b030496001932513816c680019a6cc330f83f7704500045,
0x64c94ab64816d2848cd6afcc72446b0006805c7eafaaf9593c1acb455556538d7966b08f8985ba61,
0x9ee7c0bc5b154947a60b82817626be6586c0c5da1ac001a6131906b446931a0171ac002586b62456,
0x11c47000701cc6b2f4c825219aba1b16cde25ebf9f06a7ae931a2ea15a49ab565591298e86a0006b,
0x1286f76abe1b0470027c704641f80016eca1ac002506815c6800189ba993250430c45a16dda446bf,
0x3deae868de438ef9623248068000426b4132bc6aaea8f11c8e1a0bd05c6b1f876708649ec8a7a431,
0x378893be162d0b63706b0006822cd6378893be162d0b637068000f93ec681a0007a8a714e061a800,
0x48110ad232534ef8861a4cc9087c6c0006b9591044a585cd08ad218549653bcc48ecf24cc6b000d6,
0xbd932f4170628a2dda92383eaf67b1246428dada18af1a1da1a86b3e4fb1b25896cde2aa351a000,
0xaf8701686fae88a0c4a37a86c001932f4bc872cf94cb42da3c8915a12abd228731996781c6b00267,
0x16c77155ee190a381c9a22c002d0b38587e002709c4491bc00316b0864d723c901ac6b0002f16033,
0xabd3c958b636d10ac2583057388c660006b1f88b12abd228771cc66afe073d9671485200049afe6b,
0x1aebd1debf2807e1981600049afc5b1dc557b86428e072346b0004aaf48a1dcad28ebf7a2c93bca4,
0x1dc739f2911c430000160a0ebb843206830114471a1bea286c64cbd061896b46f0cc58148781e4e8,
0x1888a8181815e8221047000300bc43175dd1c0339e06759a09114000c01864d92068300019b06abd,
0x8204500045124471481864d92068450019b1ac520002f10c5d761dd18c70100336d678068a319d66,
0x8206d19dba719891600011c1866c1a6267b718a31480064d9206847000af3a1ad114371c1c619d66,
0x371c0731482f7743319855820677181306d9b1601b002827d813171c6820a314dff1980016c55,
0x154d87b87028c64a0c6a271dd1f8c60c00004c186b5930bc4318849a50611d8c7148006499b06037,
0x761dd1c033a085b1d9baa50bd625ad18c319e0a728c847b0160003011cbd624456b449afe6b16c77,
0x9bc4e104817685a16e951e8491281700016138460f5b3064a29bdbe0a0eb06c37068520c02f10c5d,
0x104423a1dc7616c02c000a0260d4d91d4811685b1d042769e30fc18000190dc17060ea0a0260d475,
0xe43a0ec3c0d038b66bc9b6df095950441c058b0649b505d9a6cc3d0f8182d6e12c4130ca6f6b599,
0x1685b18d11128738041100001008030100501807020090280b0300db06cbb32d5b580e03ecdb3836,
0x3b819001a1a4c3d060001dc73a9c1700038131a1058006442c65dbe045d69bc3804400138410b5a5,
0x9661c5612d2241a0001a3313f50e21ace17ab92d388a93ba37068000652d2255a562590680085a1d,
0xac55a57eae8d92b06c000f5ce3ac1a4b12b20ccc50e21acce24c23757c1a0027d068c5ac21957d3f,
0xc53eeb02ed5f966b1388ee8c42f00019870c5064004b12b20c1c000cc4feb3878e23154685cee,
0x6f8170605bad88c0f418002a71c0180693b06c1c9f42f0c2388cce256a4d0600036d5fab6b13b830,
0x8c4445a064001244c05de52301b1681cafa7d0bc30066b04b9485741700016795af108486adde,
0x109de6881704c000e04c0684a06800996b60845a16e84a4e0117c1a001be69417128191dc7380417,
0x6503e0a5e506000128191dc7380417000152c41308d930a9e6648b0044296681813841069e56904b,
0x1b3f100866ae8694844c8692a365841b0024844d17aba338d0fe57d6121a4e93e1c2641b00265,
0xad9a107c5b101a4afc4905c0005c40131a7125a4784af15aea0601f668299bc2d16abe06c4f51c17,
0x77155f01c46d8201c000401104c6881b0001e64c2a79992b85be2c0171384d9bc29669e50f665,
0x612d42163f202d0b48300004e119d677c380f42e6a1ab0882f1685ba082f00272072821c072aa02f,
0xc800ab6484a51342e35950aa395395da5b880d10c4003f0f4866ae86ef543913266ad9523686923,
0xb64b208adf6a0b53a2e30c032ab6480c52944d0b692ae8d654328aa395768825b344300010f43a33,
0xc4005955258a450d000308f295033000b2089a84a431925645963a0c4005354c88031001d69bea8,
0xd8390e80b04995091ceb7ed90cc00b8c32ab43165020085a46a1294a0331f5260d24a4e94d5262b,
0xa541e6f9930a83400013364260d40006d977982eaa48215c34000010080601c0c036c1b56d60380f,
0x5c1b7982a64c370f05b9f1eb9d42e0c6be0c400206721ced77bc3c0007016aa69c9ef1c43700034,
0x16ebf0d026051920a9930781b6da8e0805382857a1c42786630e034000491404baf1e10d4263a0b5,
0xe04c05015996b67502a64c2067842ae6bf778590baa6aa4700c4000d4370d02d0f0140a9920fc00,
0x7f457a782c2feb0520cdad220488ee942182481a0003109c287984c06ebc05c130c4000c43faf29f,
0xafc1a0005a16d24afe7c8056859c5112c4f1cde51e438068d538e6508021695bda08425095b172a4,
0x3ade664ae1668412c01a9eabcb5c389941f085a571c4228c1a000131281aad9ed0e0707952412c55,
0xadc57a9aa91705fa91133f132abd0c578ec91043002bf166a61c069aa6130b8427783f000270a029,
0x11b61a5089504400885e21c8907f110001044f675241e47c108f659c51354e36f2775655b45540,
0x57a9a0aaa45c17d6754ea4850458ce3511165110005655b44c44ac2365dd041fe259423e26c45,
0x3a070195f8b8c32110320019e67441114006ca251100010d9e108a36f2773a0f611274b8c3289443,
0x72c2605194664200fc009eabca7ed70e0b205015996b66482a3a5930782011442ae4a30fe7712c43,
0x56d404c8470005c6fc21668933d172200c4b5045002aaaa46015dbb11000aea661cc2eaa8430027c,
0x14887870f5140003d100954520021e3d504884f021d72200c4b5050000f654c45852a3354e32fd59,
0xa39a3104430004b1407911447852a338c933f0450004f8505c6fc2166850536b4594e78e23b430f0,
0x16c3fb5c440b9972c81410deb9d5f809869786b80e020994430004210eb799c2015ea6829675a045,
0x4c6385855430e573ec520027c804511ce0f628500019d6903811c000801fa34450002a3a5930f01e,
0x15c2007dbb6284f0029568c1d1580011caf0801f354e364d9a37cc9140ea13e950759768d3440495,
0x65dbb182933e85100073b1c4583c5c14400148421584f1e4ea354e33d8179f20165c511cd157e999,
0x472bc2007d9366850099e1146951581d65d34405094c638434e49923b3c01d0004b146a669857,
0x801f64d9a1141969873a9819001976882c11c73b1c457e85c15dbb11400a9a0115dbb182933e847,
0x1804b78999108200658a3a8110004f1ec7d074421584b06599098e805c1141d9764ced33411000af,
0x90250cc4e0c41a0c84a0d43710de664841050b0491940b4555a011aa6be698570844465dbb2082c,
0xafde50f81900001008030100501807020090280c036c1b2ecc0380fb36ce0d8390e83b02c1004995,
0x19f6bc380b4000f84867c2c001e50e19f10a8815ea6a8c5c07400994180e01a001a105a6f0a029,
0x1e6648140641e06abf0a1d69bc3806400068200b02d109ab0e1d6ad8280a67c66ad70841d6fc1a,
0xf849795e309a7cb5debaa1bb9d4690ba13af830068000642b0a9d664c38af04a0fed7aa2ab1cc19,
0x68009bc8c09c1e7981b068000641a799921301b052bc05e6f0a0190002b0a9d664c3807abc0f034,
0x1a0e1d6996b609c280a45b166e166a7aa981fb5c6971c1b002bc16c771560b068146482b0a83c,
0x1c080240a0300db040e03c360e43a0ec0b0401265424094330441508d930a9e605abc9bc130a013,
0x1d45caae091505e72c180001a064170026f0a02905d9a6ac426bc1f9ac18054000040200c0401406,
0x16e7207014001bf060401268e6728714c5eaa1f017057820180001807e7828dcb1b85eaac18002ba,
0xec0b04012654240943304413af015051920ac2a7583764c1e05c460bc3d68a676a0260b82278418,
0x7984d06c591c2a6054000040200c040140601c080240a0300db06cbb32d5b580e03ecdb38360e43a,
0x9f2d7196880040000402018070300db040e03c360e43a0ec0b040126542409433044140e1d6ad827,
0xb38360e43a0ec0b040126542409433044130503875a6509c280a5e6b859a1341607c1e0b44205419,
0x40200c040140601c080240a0300db06cbb32d5b580e03ecd
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1031 70 0xcb22400000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc920000000000000000000000000000036c4900000000000000000000000003fe680020000000001ffd711446d1ee0001d7114d6d2000001f8e206b009000017fa0001803400001840d001fffdae8800d5e6001ffea801f4e6001fff04a52059bee001d5bdbffe000001a5df3ffe00600175ffbbc0000001f7ffbf1a000000c95441b0000000222630438c34000222630418c3c00002060800400dd014811f5bdf3040016811f5b5f28c000d800d49db204000c7c0deded300000c740deded30000001c0040c1103300c400ccdcf3cc000c080ccdcf3cc0000080040c114f3008176d7e24e00000174c7ac5e00000018710215ec01fef7f9fbebdc0188f4b78e1803d6403a670e012860401a67061d286ffff
      ((Nat.shiftLeft 1 1, 0) :: (0, Nat.shiftLeft 1 18) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0x1c077b963a8f0918e80002f20ce73ac80000200902b3bcf33dcfb08cff20000030280bc871fc831f,
0x76fe76838ce800c62c18eb211031a1d893bca3b24739002bf075da0e2febd87e2088387f2100096,
0x9af3b4f73d000f13f34fd475399932a9754cf000c3a6b46132a014c506a9cec0024c8fb6ef2c5475,
0xd4753cf9326c30b9a6a65052c719c3a473f002a5d533e0030e9ae64439323bea5d4753d50ef0033c,
0x3f3913464c59e88041777f3ab971a1022d0e12a7681dc54871bda19123a68a59cf4df3bcf14f34f,
0x9a116460dea1692507610023a1da59b971a1b440d801dc5071b62211e23a002ebae06b0e2fed8000,
0x52a8ba0c9fd8c00c2e66531c03e5399e53027e81c366f460aba6b62003619af3b4f73b0010c3f309,
0x27764430fc9a33b003624f5326cf6350141441bca02834615d27e9aa928e2f764002a8aa4c72f5c0,
0x1185129ad9400430fc9a364002e5c686b1bda110244bae56900384a01d1c5d679ed81e2498873b,
0x37b61c3a6b46132c26763e76100364d9b0b999454d69ad9527a0b66001324db65a0a8044145aa366,
0xc3cf46d8004c97ac3e6866d914412748139ab2b26d9b60030e9ad275e17aa8ccc64e80d9800d989d,
0xc3e689b59b645952d8a958aada6198d9c00c2e66515954d69bd9800d989d6db0b99941515954d6a8,
0x6d8000d612b506b686444a3617bdb6433664c9365e367da141516a86d800a028551127a6f680009d,
0x8a4681733f741e3aeb130604d17f398eafccec8f244831ced8c123f9525a1d47c6db1bba438076b8,
0xb8470cfc0064d95a8f3b0003cce739003167a2c4ce838b96f076870076dbb5add2423a001e10f129,
0x66cf959162aca986f239000931d88d8e48d0023a13718ce76124c76236398e800b96f01c361002e9,
0xbfa4c5f9775e964589a19a6669f12c3e5b76c2756dc00c2e805e17a3cd1845b0e2752ac3e689b64c,
0x24adf8e400075e879db73c4fcd3f5199b533cf3e6dc008e593655b79ad785eb3b6dc002752ac3e87,
0x64683ab1304ee6e59400a8f0f668d95971259400d3f51d4f3e4cdb0a9ea666366000380fafe9306f,
0x4ceb39d8f9acc005e17a9b5b7001b72619f906361c47d1f21db7f663c5ac6b66bc39785eb3b5959b,
0x1f47c876dfd98f16b1adc3918acd77d9e876699836542abb116c2b30019b646acd9c00c3e6d66d95,
0x358dca568d28ca30017e5df67a1e826699346116ab2a1528f1abf4fac4bbda00025c9867e418d871,
0x75e879d652695f375b7acf68c3e689b59b645953f0b35f57bab2a1996b54ed0e4612f662af9b8d4,
0xb971a1022d0e12a7681dcf71567c6f912df248a300227192c1c62c7236e5c68701b5a2c86598e5da,
0x2588c24a622c4007b0471284c79b23041b60641a7b5d01a05c03e3a05ddf28c3c4a739137167a33a,
0x240b1001a22d08f24a1459400bce4f1d88284cb40019b49ccf676aca74b12d17fab4d9ad1c5b76df,
0x461650009837cef3c4fcd3f51d4f3e4c5329a70b4b1414467ec21182c69e43181a74d1a3d65b6edd,
0x5951ec2e804db659106b21e4f59400595034db0fa6c9d5170ea0118594009af0b9989d444f5a0a9a,
0x7fc0f77ec1134b1cf1652d0701b66223c92b7840cf62d4a8b1000b423c92850b4002db20890b7640,
0x1217f001e979c4a1a6618b4871021fb788207e55bb07859400d0027091e97a8471a45c79c1d73f15,
0x1de58984781b6e27140021e1f208908f2d21dc38596551b478b89b6003450a817741d10c412aeac1,
0xbcc141dddac00385940024893714876da1f208908f07795478b886d596ec0e01a769e203d65002f2,
0x6759b49f0ea909d3b5819a26d4e5355f6aca6948516808e400c5af3051dab6c381d7006d80059716,
0x23993cefc38e23690e49687a356744a6ea6d8198800274eda0a8733144a6a4f001364d6668e800,
0x1eede0d41f77dff049e3988f14310ad3f51d4ea7cf99a451314c9b1a6f08ab269368c15212ca24c1,
0xe075bf8c10008723e1f2089090244101288eab3954781eee2b79a10d4c1b74c1000752523cacc00,
0x20890ace55c8478102e2b786d07eec7140003c14789ef7401a59400595b6306f2c541278c0f76adb,
0x4523993e623bce1450003c50c42b4fd4753a9f3e66914661b1a6eae6757cabd140033a249c521e1f,
0xc62c17d0384a012716d887efe242da069147bcb100095ace1f002fec8482240408ea558ec7c1dade,
0x4c8e2368e1a1e8d379129da9b414ef00062198672c57f7a447128698a45c79f343044d17e32595da,
0x9ad783bc004310aa6e6d49d204409d37a92594003be9a49cef00145512804500093f0e9acef43925,
0x4e5795e0cc4b274a8b0c29c9e66564a628c300c0000270d41f38ac17d0e15969a3bd27495ef93f0c,
0x3690e7d0f4aa140506aac2e80a0e8b4e4ba4b0ca9d28c29cc0001e2068f47bea850141aab0ba0283,
0x9f0ae3000003cda3c5f4d3d10aa28a4c5324b2697140049cc0a6cc0002bab040f59400074e13000f,
0x3cc0000c0a690ca6d20715e2069107bea84c532a670b99a693394864cb7a06a2c30a72797c59270,
0xb15eb7a745051c50004d1244b186325fde911e291705f79e2ecd2314a23a453085941d384c07c2c7,
0x8e400741e2c8c14ad00012c678aa4f0004712052b15e9d140f051d08e4000f1292c4c08a84712052,
0x1946616a2a1246179f3459412075e10681f789ea03c5f7d2d20023993e2719466b1e2a126b4c880f,
0x415033fe79a64e652282b48004791ac2e83aa903399399a239001c58e42ab4847149e97140093e27,
0xc2e8040d44520c48ba83198e68d30f9a2656799d4e4e1a16a027cb7a2ea4d3d68b4800c20e18e69b,
0x39866c3e829fe3460582520e19aea027ccc32d499bea42a983ab28e71ca7c666c59ad2002d244512,
0xce692712fcbec6dce8002712a68e91712fc9286dce4000e128b48f63df0b99911479394d4b39a62e,
0x19b3ace800274e69ae692d8b6000ff606694b0e64c2829ff0d634e152983a9aa02a8ccab0c271ee4,
0x3db0b9991b4451e2cd722db0fa0a7f3fd8d9a530cea2e4e30d9b14a60d2ea82a6c64aa71eacce800,
0xa9aa6003083873c4811e46b0ba029640d8d39aab9a172cf400a6d033fe66a65722daaba08c8cf000,
0xcf51144b0ba010363768c3c9b274e6a16963273a0011aa0ce64c2685caa65a30d51d9d8bb680034f,
0x2c2a55a30d51d9d8bb3e0034fd473ed4ea5002965014a2fe8b5530d5a13ba96632c0a19aa960033a,
0xb647c21092953530011e46a83aa9304c53ba966e2b7510011144b0ba14f640e9639930c3e652866d,
0x46d405292c4c30da4cbb5f16852eab9bed969a60969c368a91d44001f094212548688d2500087f19,
0x8dcc952c8d1c06da7ad9b824a5ca9670dc4a9aae6b2960030837ddbb23511c475a6d033ff0ba6669,
0x67f514470ba1503a591aa0ce638e6576ca1cf9309b5f62c19ea962e5a147c36960030f399a4a0e44,
0xd459d67aa4d44008bb045108d8be1463870a16e04ab5100130c35476762ecf80025c984a22f17ee4,
0x40ce69a351aaa392d62faad8d8e40031351d3ea5a9cb0d44005a33ed441db49dbd4400c55f624169,
0xa5a39cf111c2e8040f0f274e6a1683326390029bcf1033fe2f99a992d948a0b3c0011e46b0ba0283,
0x2d2525cfb480017f3ab93156873971292ce800521db4c14ac373c001313fea5c3cad2766ba5800,
0x712fcbec6db480099a823d4b330b4fa9ccbb4aa68bd72308005a0aacf2acab4c2332d28bddbce8c2,
0x38ca19ae2f76e872f05f4c319b914267ec81d6d235d4dab31b52982c362e4e0bc00292a4d4a652ac,
0x17d3052b19c3693605682fe2ea95464cea7308008e4f6c2d1b4451ea5a694b0e6c3e7f3089726128,
0x17d4ac66395a2a9a8933a5800d3ea5a9d338e4004b0c2a08c84573c5f168a98c2000984a0e38bddb,
0xc66e467ec81c6d2d3ea68e6b151912c549070e3f308005a0aa2beafa8aa435ed2000c4521158bddb,
0x3de762f0003d903995120030f9fd033fd11a7d4030a63a5a82a70974a0f52ccb28bddb9e85f5c94a,
0x4791a44a9f4c4ffa96655a0aa2b6a1362af66583352b52d668a7097261283326e8bd5463a8d7d8a0,
0xba2ee1f07dbf482bd63f1b478944f700169c3a6e6793059f0fc28ff308007841f250bc2649a380c2,
0x6a40076c38b66e024c8fbf2d2000408b99dc3530c2a834c541aa696000984a22f76c5f1022e198c2,
0x95000c6ed95a4c227555c3e823fd8d63aa460d4ca31a91f08424a546a400bf4906a63ca2dac712ac,
0x7ec5f950f75014ac36a94c1314ca696a4003de966a4c24a8f7002e8bb87c1f6fd20af58fc6d1e251,
0x30800c67531f12aba0c2ba0007ec5f950f73dc005014ac36a94c1314ca69bec000782bb48408b866,
0x79cf3dc005a1a973c1db48408b866bee963dee817e2f0e31b5a4c25989da1f0f671033fea4a7d4c,
0xa95314ca69c2d2c399413ded2101305322ec34666057cc3ea6479fb17d8d9528167898a4cbc0001d,
0x3dc001245f795e20740f7d0c2000471205114b17b16337a7450500f062c31244b794bc0f12987cc2,
0x788f7000f789c668ba2a124c2795e28ac1d03c3e768f70003c10229309eb7a1e31a01d03e2d76838,
0x30eac30c000601a80166001e9d141403dc8740f73dc00d1418594123dc5a89c3c8a45cb16c303c49,
0x4c539a970999cad46130a9283530c30030a4c267c34f93f14c9bb0ba009d4c90345918a970fac9ac,
0x9a53030c0030d3b4f70aa7e664b1305314146cfca066b4589c54691bf9a130c0083e0d1e1a9000c3,
0xc5ec587cf7d5f1e4a4384a31dc71650500f743131c63e599ee076d00aa006a4c352afb5213b4f681,
0x80166000360dc3c0f629170588bec530ec305025c8b467bcc3000491863230cc3002ba597223dc00,
0x790c3000c38b04912b5fd7b5d951eb04825c8b23cd346749fb0c458790c300357d635a95000d1746,
0x164587bee80005a16e27100f730c13c8b23cd340d19ef162290f22c749c91275f10f5eaef5d0c654,
0x4c33a000300842e75dd70022c1244ad7f5ed7654ba013049ebbf400c8b23cd340d19e3748320c5ed,
0x4ed3d9a69f9992c4c14c504fca066b4589c27d51bf89068640a2a916ef3c0014abed484ed3da0669,
0xceb3cd470aa0d3153141aa73c0012c4c267c34f93f14c9bb0b271514cafea9490686409d5add4400,
0xb15ec7f74087f570742503d290e128b0dd6743131242a1c63ed460fb3b3c7f4001e0851ce57d4400,
0x16f40e9bd4c00742c703f3c00040bf4360dc3c0f629170591622f75dfd04f22d03467bdfd00317,
0x280c251e5ba9b5b800d6a806251ed4e829ac9dd680063588d62665bf53a6927d68005c96eaaf58,
0x1f07bb635800139522add4c001394f7df5a4316e62189a016e0016e6375899a68d4c9d47927a156e,
0xa82777f5803f131cc72b3ace001d78a849cf01a5ba317d438075d609f58236fcc1091d6800b9eef,
0x77f5a002ceda5f07f80fb3800075d60902777df103f690003006aceb38001244ab0f68001f5075d6,
0x17abb03f1877c8d05c16d876a00357c784f5431dc7013049e1d683a0ee32da2ce1385daeec403c17,
0x1d728f6c00322c8f34d1746791e273849158318a9d50edd500013049c8da84475ca3dac008c85d,
0x4bd6f9936c0035a7541304b6b721e1da36c0e83bdb4210b1d677c2405df479019dac007b5e60676d,
0xdbc003ef6ea011545ea08e76cdb8004751cac239c313f2ad2e9976e001013ee663ec002b0ad9ba6b,
0x77dda05824c4dd01dc3a4af1b18df1065e254151db8e438f6f9a66a4076e000fe5da6b9b96f4be64,
0xa0b6f6254e4e308a052f3900045517a811700280a091c53aa2dbc00390e39aa69404e4000300b318,
0x280a098950ea83ec000642b7d1df091f7544e45db6c9aea55bd014d2649b52e39000390fb45e80,
0x39371bf2f71f86b21e1039000236ef248962324cdc4004bd2e9b370002639a92edbc00a1a8753917,
0x47b3cdb8000e83b8c8e41745eaeec403c1777ce400334cdb36001c878746cd76edb44f542310e92b,
0xa45b070eabdc800db44f8c73c8a81a5b96e003089954762546c2eb02eb71001385bf70c2d899fd95,
0xa04c932e9aa4cfc4a89fb128e574ba000972629352f72b62da25490bfb730009294c701b5a292a59,
0x4631b68c9694e930036edc52f4bb70c326d2e8f04ed4650b0bd3ea5dbeaa3411c475954b1eadce66,
0xc2eb040b6e001334dea53c29351d89aa70d50130a0e9300308aa12f5030da651ddb0ad2612aa6a80,
0xdba79c21385bf0b476a2c35424c2a99a5312e8004bb70c31024113bc2e794715e7aa790014762546,
0x5c0b5ab8d6c4a956b518bcaf1c6c6b25a539e4005b8300b1d0cf318b15da0584f1a48d77e932e89b,
0xc214751b0d8e4f02e8004e1375bf0d9b14a475474b4e7a7e7f7a93166ea52a8ad9baa12612a2a674,
0x360df6bcdc3ecd813049c878768390ba2649a56150db4300b0e87433cc62c5768161a48d77e79,
0x7f400040117ace4000410fa2f104003ddfd89c598a4ba8b2fd1244ad7f37cdb5e04c12d75eb950ba,
0xac360dc3309b188d48d8bc77158387fad70b6ebb946ba4c007b1eb0c812b15d40de7900013039cd,
0xe9d5758130383109b13c60771dad0b5eeb1fb1200040cdf36104e49e413039fd72b13ad9e3789cf,
0x159de8a84411000ba0e49e413039cadac007b5ec0881b0cde615b12ba013039cac48000da258a839,
0xbac7e11000c8b40d19efc48001671211322c8dd57883c0f4568ac44000e49e413039e3789e40c428,
0x15e93dac360de258bc38112280f03dc48e49e413039cfc4de3088330c426c61d87bc771d82db42d7,
0xa4c00c69ec2e8ba0004a1305c89e298b03c30c000440e79b131247678f18050ba000c32e84b13045,
0x8833098771d9efb5f030b482762178e9141f308c155aa4f0c6191caa30b4cb6b0016c406a8c2d41,
0x7af680f44bad0f70c36e0001104c0e595cac4eb67884b15c360de2878e2f0f03d4a4140e12873f18,
0x8b1e90d8370f6c503eb47881816c002eb6bdbb6f1244b8b36b000e49e76f000360dec503c2c0cab9,
0x5f2abdcc00bf3042437100364a6b6549e82db800b66e023c76bf36b0036b16cf789c13049eb12461,
0x4a36b0d55b8fb73bf2402415b0007624adedcc008e914c215b56b735eeab66598a195b0030c9b198,
0xd7b740d83756ec5b180f0c1d016c008b35fdd0000d8370f2c5c5ec387e2903c58c4dd08bc710c038,
0xc4ab9cdc57162290f22c727747484910f5eaef5d0c6547905b0005b11757950f789c394a75d04c12,
0x30c3656de2754491583d8a8c300357c7b1d56c00addca126fdba04530c0030c5bc8b23cd340d1b36,
0x4f26ebf40078abb041650004a15b6f2ea2a04c0e0e565792bb7f4570982d7c0ba00322c8f36c7337,
0xab30c500ce52ccd4b692ab89799e826d188be18800285a014b57283c74009fe7e654cf5369f8e4ac,
0xd4b750030d9b91d4f13ea16ad52f1e0009a560e8622fdc216f62000629468e4f0c366e47d3c4f8ae,
0x67ef8dd4008e4f0c78dbdd51d656a24dd3ea6e6b5eb7500285c2d4b5be83aa8a74c6a8d51bca3350,
0x406767a8f99a15c67ef82e800dd54d50a7ec3a854b93c4f91d6551c9aa887a92c2a0e9a4916a095c,
0x587077c3b8a9d71a43e967077692a6237562546a170b52d6f5e902a0f1e4b0a83a6654bb0c4f933,
0x3e45d9a2f867f7600253938921f2d857000894ba5940e03f6fc604c3de290483cc59e123492db653,
0xddd88dd776dd800b62da1f7770018951a85c2d4b5bd7a40a83c792c2a0e99952ec313e4cd019d9ea,
0xb02dc62c52355c1c06dddb07928691af3c0ef6abe2ce0f8ba0003a0e12a741d7b1dda0586977e59,
0xb3b76dbce404c0e728ba0004912e2cdd8001284c8b2ce000360dcba1244b3de2904c120f1c87876d,
0xa230d8e5902ae99640005bd02407089b12ede00062546c2e858e50240590ab6832b4e59bb6f000ba,
0x5b137c477c1d51dbd90397785bd01c212ec326d50934aa0e50026b9a576de000de30b9ad1d47176,
0x110008c990c68300b0e5b1c3a3940023718bf00f23c83aee101746bbdd90000300b2c7c61df4ac8d,
0x1105b1685930cba117579504f540f78a75d04c12d7b740d8370f1e1da35acdc3ecd4e50ef3c5b830,
0x2e800408f3a95ad16b1e3a45ba154ba0d2c9d6733e45a0011d43ea916c005094daa6854745a00338,
0xddc78848ba000701ac6d6899f96638ddc5ac2e6b999954f0fc6d269cfd5d57a7fa09a570670aadaa,
0x30f0ba15025354bc7a834c0c30011d30d023cc5b30c009ad3c3c6698e5305368830c002eae19387f,
0xa88f016800b62daddc95964e5000922148784af26899f1685a002f1be257ddc7824a121b6411c73f,
0xc1c702e8003c2a58e53151993342695712c1c307bf938687722e8004a8c3168bac2e6b518c64fa39,
0xa2e8347d40aa56e0024e848783a400be3072146c848c30030b4750f2e85bc35334c6a29a5934c15c,
0xa945b30ce91c06dbfb1b21da13c6f1905ac5b89d260dcc3e8066d16abe8b4345a002859b90e36d30,
0x44197a1c8b15da12c693dc5a77c1609313740770eb1b168000edd0059f8174e52485a2e9025e8f3,
0x4c51f000bac880e03c15b15e1128107c96e001ce7342e2e800d182c0802dc61fa2346613c5679410,
0xdc9c647c00260dc47d043c34fa97106c1b170dc4ab90400267c34f947d0d52b10a29ad6b1bd9d6ac,
0x535040031b30efe21da1bc6414111fc366e4754a3c6a54c4f3a7cc3000f04e2a58e7666c14650aa6,
0x4753c4fa6c4b904be08767ef299cfccfd1f3ce9fbf5916fe8264000a95ad6aa7247c0051d4a9faa0,
0x168000edd039416249f83a45d1c06d964c34a990408f0a96394c5b0536a6a218f4769f30c00c366e,
0xafdfa2343e1984f1585a79499268e837410044197a1c8b15da12c693dcc377c1609313740770eb1b,
0x57e6e99e6c2dcfe001343ccf2c3d956469f3c800408fe4ff0f65591a7cc30003c5bb460b0200b718,
0x91da4a0c33c85b408e857f0d99d179b1474d5985eeab16c00c2e805e944c3e6850d35aa102000e8,
0x5ec004a550ad8c3003460b0200b6bf7e86613c56796b6594100441912dd0b15dfaf2324ac69c6f07,
0x1dc5b2e83d5ec4063e2a12cf70b8307405b00066c1c631a63363c0075e2e3dc4f1584b131e2c8ce4,
0x8ae2a8c45f64000d5eb663c00c880e03c1677d7b0031316f180b0322eabb0f44b740f70c05b00076,
0x6940013c5678b23041657404b0c0f7694005ec5b63c3a0e19013c5678b23041657404b0c0f716c00,
0x6dd9b294a1a6280706da0007624ef28ec91af0003970787c7093a111e2b6001a58a84b3dc2e0c1d0,
0x4da6b4f2695755ec3e7fa1d7e294a19f2666d15d001324daa84d800c2e854d97a52e835755ec3e65,
0x6df3bc3d6458a8066dc1a61640030b9999564db4c3e875f96458a7cb68004a440be2da5054565593,
0x168000e12a5756e066df3a5a41c06d9647d9059f5915f3f8f0a95316cb0f9b7675f4fe002da5e17a,
0x5718b15f8afc4a131f23de29040301a1c87e86613de8176bc394923fab61016e066df3a4701befe,
0x92d43f8009164621c75bae57c6c7b092d43a40003f1877c8d05f6116c001685b0eda5c880e03c16,
0x3cc006550f64d1bc3e874d12dc4564002fc924871c6f7bd43e574003a46dbf24921c75bae57c6c7b,
0x6b1643cf0b3755f5bb0fa1d34669989d6ae6d4dd0019bd9d4e2b2af5b8003cd7ac3f6750d4e2b2a9,
0x70aa943c00b97603cc00d44dd2348fbf0dd0031ab94fe57477d846d68a59bfb6009246d99a177dad,
0x1f61d076b80f9283cc73b50f2a95ae6b10f4095f3815dd9d779b668994b316c00a0a7f5115d0010f,
0x159e6c8c10045c87b0a3130690e43a0ed2b3df6a786320641adb45bc4d65376d81c475956f69307c,
0x8ab0412c91bf0f30008d1d8930f6f3af04b3c800c60ddc4f2203cdd000721ce5c91c91374001984f,
0xaa0d24c6889a4a44b29243c003bc357e0ef00318c12fcdc46f84c130bf22c72b456d02000f23743b,
0xa6d0c414f49d8de0036e7b90fc3e82431053d1489aea85e5419ba832912c9d9100012748110a1536,
0xb83085fcde301e2c8c133000056f1c04c12b633c1c4efb787c955514409b37ae67b81d3780043cde,
0x7d0f002317b8380764c8406d3d000c8c100473c7841a378000f04030e2b6431a17c384a1148e861,
0x47a85590009af0e5e54b5366ea10a85b800a8d4dc3a854f1949aa882a1640010c40e6b4400084214,
0x9917953537ac19a0030ba02855e5183314b76ea3a0d304fa6e6600047927a157d0016e4fb0c5914d,
0xc358d4e2ab69400592a34b92d50a8f69400441644b92d5f5986519a4faa3519423428f660009af0e,
0xa028540cf633164a6ea34b9474f99a5b8006511146da55b99a4b96e0013e4f1a540e669a5722a281,
0x5e41d44ad2dc12f4fa6e660006621c076d27696e47b0ba15035e4f652d64a0d2ecfb08590005bb0b,
0xd427768c0001646630fa09034418dc2e669ae1c445724f81d9fea6aaed22af70590004797dc2e1c,
0x9dda3d000300de7895056f1c04c12b633c784713d05f1394f8a6550f87c43c6d68a4c4a9647df58,
0x17840ea36680064d9ca15980011059178a8d93a028546164002669acfc590008c45f13aefbc035,
0x47b0ba02855e14833283a83534b1304ed319d0f4001647dd9866a669ad392de69ab7534c14aa05a5,
0x22b641780e128b831ba013066267d4da50031a100de7895bc701304b3c784f40f9288ac5f7b9a5,
0x76a145b9a25b8004797dc2e858697933c78a0da50fa3117c4e53e607cc870741f3dad1bb73ecf5a5,
0x53d6e0a9b7214879816e001b709e14bb46d1e241954716dc0076a180ac78bb5b70031b7cc1d07ed2,
0xc6e6664d804e7539a681a08a89140040f0f5ba2b6405f668384a1ee6631b5921d0003c0fa3117c4e,
0x4a1ee5904e00245642315b84e53e82c6df39998d4f81d4457276e7fa9aabdc0ab138000f8384a22b,
0xc70127843c1022b642de17d284523ac20ef2ac00d181a049e26961dc2e6b6504e4430f5ba2b6405f,
0x7843c10190dac385b800b1dd0ad01456f1c53c000bc4e2ae0c049e10f0406436b0e04e0002a7155b,
0x63400c3e8240f65999355b8005b8abc68a31015b7871c048f4000612acab000f41844e1380083012,
0x2612a3d01a78951c6efe0a887635908c43c17c5d6dc4e0003e8ac5f7bb645b91ec2e8040f659a135,
0xf85f8ad4f00129540de794c2076297683e30000c4d8f1dcc02494f0bc4e4a550379e2138001389d,
0xc881303c12b16c7720c053cde0683c1022b6431ab70680e21fbfb1b208ab9547c138007c81d769f4,
0x5e0e69a2a03e0250019a9ae665d9802daada0915300006349d5f5642ac000ee2e8a84912cf74084e,
0x8acde7d5e6d001d0975704df2cf1e10e1280ac0fc4c772adf7b655166092d46d43011e46b0ba0d03,
0xc5c2b03c7cc4c75b6751b50c04791ac2d035e268a80f82ac008a84912cf78c902174618c71a0f840,
0xb144c30800722c30e068b10c00004b3de328a42f048c217461721f5b9df70e1284ac1d54468661f2,
0x5b91e53927a02a4d95382ac002acc22ac0013045b15e203d4f00013038f7788453780030012050f7,
0x50d4ec2d6b5e6a954400da2c5050c2000de53cf78ca29049c84a12b2ac2a77c0faec5f185f5c6b64,
0x4c34039cfc4ebb0c426c6077c6ee0b5c5e546e5bac6b2ac005455dc3d2f40d3fc2f0d651510011e,
0x4912a338bcc21783403b1363ebb0e814c6f181dd510003e2ac49128558ce29116250e1284acc2,
0x49f0ba91035e1389b6654b96400164c3e82271034fd18c2ea446d9331a94a1d2e590007c9da0756e,
0x99aa5a911b64cc6a5287a6962294b32aa7c5d269ab49f320bea38a5001105f70f44000d91644794e,
0x27364590a54794348127c2d039a0f9ac9af2fa4c3a751294001d474b4cbe0030fa09034d13f4630b,
0x2ac00d181a2ad513794f3de32049c80e92b5b82b03f13aec5d186b88bf1ab9f58074687cc2a44098,
0x7e8c8000ab7f722d0341819cb7c342d134331800294ab0bdfdc89cd29400785ddd1412050f7b144c,
0x2c57e84c3de320481d721fe0e85e176c43a400128c23080004c11038f73784b11455aede40501f,
0x7c061074fe10468c6c771d474924fe00151b631784f511a0fe3f8001d471b66ead4490bf24824951,
0x74242f9511c6ea242fc9286d2321459000b62d3d4551000e903c140af1363df1aec3a12c5f3de32,
0x77d6e0004b1304553ce453c003de32049c80e9647e9df074177fabb175640000f0af13aec5f185f0,
0x174a50016e591f1aef690d45d7f8a5000250f4a531b46320c23f94f5916e7c43507dfa0940003c17,
0xaf9d603c610ab1354471294003a5f403ce90005e1762d5d000aedee174e9000a5758e90740f7c2bb,
0xafc1c000c6d18c8318000bc1c37b22d19cd070002af463094f3de32049c80e8a5069743a41dc51f2,
0x4fd09ad66c418a50014e46b0d5e575a7ca50022e0f4a53182f070f712455115d57f40eaede40501f,
0xbc347834603b13aede40502639f1877877b831bb5c5e296e5bac6b294005811747123484a5c3d03,
0x7233c4a4ab3f96e592bbdb46131800294c6c8c1129400379e2c88c600049128558aa258cc3d0e8c6,
0x53cc63de32049c84a4ab069e6789e51840f5b81d8a9f40e85eb10ab00322c8de23200053cf78c812,
0x56c4e00049128c28a1660f4548a8250005a16cf31381c0949a540a52acc2c8b45d18c37741c000c8,
0x29400b72de1d4711f25516c003ce2e64102100381df1ab72e03d0611c42a1f2009546816800c70c8,
0x6e283a2c9f31800c3e82415164630ed89af6ceb2a69416e283a2c9f30c00bf0771b6612ac00bee96,
0x24295928ce878d92ec30d272970e4f7623200095f51bb06d90928ceb6430d2049f0ed89b3a69c0,
0x3a532a95ad6ae759e92c29400c2e6b53098a9282460e9001202953d4ef0b9a5414b1a6a468a6eca5,
0x21e421dc6dbb8c60002a09e0079c685485b103141c6d884cab21da1318c81b5a2bb0a5c3d0543181,
0x4f5b3d8e9a505b8a0e8b27ca5000c6102dc1d471b82e90e0698bcc600314758710e2d8c5e131a0ab,
0x168003182a2946118f1a28c4054b141c6d884f512ae2121da11b65790928ceb6430d2049f0ed8932,
0x1ac98bdd148eb6e294007bc1d168a53c8721cefcbd65a23c61b621028c751ad52872f74a1148eb6e,
0x3a54146d3ba46694b0c3000a53cadeb70841f2e629400bf0a516d02140a5000f31c87354af583d10,
0xc5050548721c51084c98270ab6876430d1ec2d324f503402fb9a2833e52c9d4a50030fa090345b0b,
0x140688bac6100500005a069e27b81d7c82b295f3140f38b990408400e077dced9168000a8a51022e,
0x184a3140a50a8be77d510d4719547d1f2d41e0738ff1a10050001f70601a2f9517bc71076e929400,
0x3bc5f8a9529890c42a6d30c00184628a8be002f22423b8f0922940087c7084c5a00313aec5f16a32,
0x3f18b14f21a05ac8440c6adc2945b1c4be8c8c3ba6d2074500002a714277e1da4a1148eb08384e2,
0x84167e5f8844611e08b9645a00077c6c387681dba6bf1c440b62dc90c1621c85844ab168000c050,
0x76827b7e122ac6f18800bc8a5b60928f06f84e110847822df8964621840016af2296d824a3c1be13,
0x30fa0a8752125a669a2e0ab001324daa5501aca66af2b0a50002175df810062c1e59394381e092,
0x16f1a09cbe2c5da7e1524a1148eb08368e22ad9b674a5c2e66505399a6aa4b0cf5229aa24f1d3c25,
0xc880e038000944e53cf789c120f03d722294a450cf1d003f18b14f21a05a5b8171847718b21102dc,
0x10028c685a00334d171c1395b125e78a85416c002fa4f3dc13cd345c71e756c5a000340cdd114000,
0x94000d837070250385a8a22712c1c0003c0f45a16c13044f773cde12c22aee2a05054c62bf7e0f2,
0xcd345d19ca79eb90bc54155fa790311840004c117285a002b71381113c008a2bb16e2a13c10159e2,
0x49d41a000c880f18b5fd7b5d951eb39012750620022caf445390620000e13f5fd7b5d951e316b23,
0x114e418400d7f5ed76547ac68c8f40d1b41729c9ae7420b85579031c61fc1db4381b4429400050e4,
0x729c979f4210c420b8548ac557ef43d12061d8dd108008b04eadc45390450006118b132962c13ab7,
0x7243956c2f16de379c43151d17e8310700018b1363c391175fd7b5d951eb1a323cd340d1746d045b
]

private def ch_5_1 : List Nat := [
0x1b088c004500359d6c44001e879c31151fa108001101cb3b76184420384f16b23cd340d158fc71ca,
0x33814737760610c48a0004f812cd1c86200206b960a1b07f2223e184002388a8204f00206b960a,
0x206b960a1ac6c1fe4a8106e228001884510c50745d310b37ce045001d00b88a79c421485311445,
0x2946b1b24a2206e82c8800252b8c716a4a50020581c6e1ea5283471238001fc88812101b86b92888,
0x206c9200001b9e879c420b852228790033814737749d30cc8a0c888b32c9200798120d1b86e0008e,
0x385ac8f34d0345d1b36729c90bc3811439200790f84374cba0ce06828611fc51c50450004f81072,
0xe337799d31e4392006e11400141d710c790006e2e8431b8007ac68c8b23d15ca7a42e149ec18400,
0xd0c5a00051149e7184007988a158317f85a003761840e16845c8f34d0345d1b36795ca727381442f,
0x2eb370e43c761d07443110800168390f1d07443176337ce1e510842000ba739cb8d6060e342d105a,
0x2946f1b6441b8001244b798302eac1d203c73c357d8537ff49d2a09816082185a00042125e579b38,
0x1b7331fc00795e7aff2614c40c9f3fc0e1f20a191e4007a2c3c5b3814337758388bc57c5487816c8,
0x1b8000c06e0cb18b16c11407915df4c9b27ca329cab2bcb32dcbb2fcc331cc87f82605820861b800,
0x1fc001d8938ec79000802e9cd7b02f1b8001085a1b8ba735ec0bc42000390f06e819ecb94501b20c,
0xc8f34d0345d1b36d0724d1f251844213c6e0e43c1885a1e718c0a1f1fc347aca30c8420020382481,
0x508323e1f870790027904c5013f18c081487de8c588fc56d715c388bc5a000761e6ca2444f00322,
0x380fb14790005a390100444b740a31e430168001684912de61e4120c1d01680073c4fb07150d702,
0x16800124c27a0130504fc607f0005a23718051ce0ac2c7b5ec045e6124558d45a000390f05a16800,
0x8323e5ab2c7320c007a42a0a4bc2040004011741e90607f0005a14452186330ec7f79410061d0,
0x15635220000481413f1821800144528cc3b20c120504fc6083001d02041313f0220eca1c47396883,
0x7b04b084200a715739e92443c14c5dacdcf8bc350e31b2180004c110884f73f180f1fd0b1e67b449,
0x45e6124558d4830005a20c860f48dc60147382b0b1ec7b411798491563516800219d0222c5c5ec3,
0x13044241244b79ac10b024001e88d6c4164340cded0b2c177857091f47f854090000801f7b1ed,
0x3d0e83b8cc5214c240401205318b16c17784b0a23579b61154337b424001ce20c24b15ec0b024,
0x69da89ecfd2b27caa50152947dc27d218009d7116d57171a73ab8984930e63a9e40cbba72a934486,
0x234e7c311c48d21ad48d00269c2ce64791ca1cec3aa7c234004b1569a488002a56b1696b4864b156,
0x218009324a2486b1bda1c1aeb15ebf0fa41b208da94866b1406f1bdabaac3f48e0016b6c5b04c533,
0x490e64ba87234009b9304be7d991474dea2294001ac6f68641b2301236a5219ac501bc6f6aeab0fd,
0x4208d002a58e5b0486a62c4006394bab30a490e6a08ab0008da95ac5a70e5354b2953b4e2acc2a64,
0x4208d001695cea59a1b22e0002188db288d002ffc047d2ac002364167cb15a70e5354b2953b2aead,
0x9288d0008e0e12a8bc57afc8dc187d6924167cb8c398ec26826d124479bea015639e90718d9abb0c,
0x142bf098578beeb0e06bb5c8d001cd8d455159edb1c3309af0868538ccab2488d79c578beeb0e087,
0x1e25d8547187e1730c00bb2e21b4bc0005515b0694c6f1c2d723800c6ae5798701b5a22343c101cf,
0x318c84c9315b30b9aaaa5052c521b9a24c3002a5aa1ab501bdab0c8001ac6c6a5318002488e2f085,
0x3680087c70948c8001e715e2f0e12830eff87ed7208908fe17c063b101148e87c15b05c20bc56953,
0xa4d5ac311c61b0b4d8c3000ba4a43c320da14de730c577d0c30031b0e22f15ebfcfc40c0c7120aca,
0x7948d00033098c30b5cc762c70e1280f8c8c6ed714de715df415a354a5148e840c230320a171f305,
0x758c30001004814c62c5b044b2342273c3c734832340023428778c373c3c736350b5d8b1c4115857,
0x4c3412716248c373c220ade8b04578bc38239d68d440368000f23520c557a1ed0aec115e2f10438,
0x52e6e4c2835054caa4dd0022f0e08eb12d77585321c409771a2082985cbc1e08e0002d069ecc69e6,
0xc570594c401bdd6c192a15854806337fcdd4c9315b70b9a54c4c0e6a230f6788e002a55a66bc393d,
0x7fd324c706c2e6b9a54c655825cd30a7a8863829000180a5e606000124c2393167a0342488e15c58,
0x9a54c6557360930a7a88638290025293a531f0de000e49e7167a03424857163157db0594c533746f,
0x77853174357e4e415df6374000a44b1745fc56c11fdff0d5f63786d1be2424b05c18dd4c931c2e6b,
0xdd0a4e112c5fb0435b65d624840c1429000e49e7167a0342485875b05100e10012a0a42900233,
0x39279c59e80d092b5dd6c6c871005395f051e0592f029002c10d6d975b1b2484014f0579dff164dd,
0x8bc380d4000c0137b059001cf0a422b16c330835061e914c5dc6e2f0e0290008e060298bc383744b,
0x610ac4e68c99ca7238004c931c2e69aa9414b148a274f2fd69a685d002c5c5ec37a43587c531771b,
0x1f2172f0008bc384a1d6101148eb03c221f54ed9b5f1b21c5395e33176a5aa169501416f29aa6683,
0x320290a4000603504434089e57982d23857163153786b1bcbc101d60e2443202906000c0f0587c82,
0xaa25e569405058661e99a0e872b1392a2670600015c58c56c121cbc0ac40758380a702910900d400,
0x6049308e4c5834089e80d62f0e12875ac4101148e853c6b03c22330b61f54c29b5c5d21cbc242a5,
0x7388104dcf0ac1fb05e812c290008d74059061cd0b41a369ec79b180d0490acc373c18001290f1cf,
0x999b422c002e18ec385d00280a091e1640025870c1a5122c53002d7868ab1ec78c1a511bc35001d0,
0x26c99e6e2dc8d000597045dcfdbf22f0b5ad03a96686a9b4aac5d0011c47a87c3cec3a9034267c,
0x868352ac7b0e12a1e3068be511e87d6886f69241b299f1755639d6023568a95b0a99bc705c6a4029,
0x1b435003069447a1f5a467e5f17435000290481473dcdc62c5b041f1404b19c6179635b1c2815453,
0xd487b2a231b6e1940710d40087c709405d0021a8387014c002ac7b1e087b283515460cfc7197e50,
0x89e57a0490a4000481473f18b16c1088261404b19c61796bfb1c28100532ac78176e00e12a8bed1,
0x5d615941e9315ae6923800a96a95a07a00285a0d4b17400795e812435000294a4357408104dcf,
0x5a1ad9cdb45c6ae9d52444d619fc8d4b8b80016b6c30ba9aae61594479115a1ba9ff0d278a4a28b8,
0x130c366e4f13e413702fc009cd719d5612370d4b99444b0b2340021d9fc56ca164c67058c2e2a5,
0x479119fd2ec314da2130b44e316666454f5a64b8002a55a1ad2fed138c599cd153e0f5ab2aa44cc2,
0x5a1ad234b80016b6c133c2ea661594479115a27fac30d534a4a48c2000b88d8c6309315ad33c2d94,
0x2230ba98d070e91220005a1699ae6e3d92f990c20012a2392c398b89048767f15b2859631c130aa5,
0x9d6722c8b8000b8b5f1bb81a1221685a4c2274981658ea919451f0ba68f622000a96394c56b6c142,
0x509c6a3cda000984aad7b8087686362e13130f0d5a1388e708518b80019452a9f30c00a95686b667,
0x52e7f44cc7ad69225e673d5b4b4488001316c0da5a30d9b9942ba9f468cd9feae44cdd00239a9946,
0xbb6e48b86d688700f8412209a55960381122e0dda9568c366e650ad2b9692be9f30f1b9c940468cd,
0xa7cc3c6df6500ce3354b4f9969fe6c44ca0ad6926c0979ca673d5b4b44a000049c5a352487819855,
0x6b5ea2e0f52cad19d5304b67a9b4ff33400a769c6651ea38b8000665822ec366e0f9942b4ae5a4af,
0x685699ba64c395458caa610dd4799e33e2ea7ccd4c4a00027fa3913666af374000f8414de3617d8e,
0x4cd42a99c63362e19f15685c3a452c4b66a28000518daa527e4b0cfc28cd001682823512f157d887,
0x2a984638b8375722cd2447ab5a8999280005370e9f973444c4a70cd000928506d1c0a0a96394c5b0,
0x38800a869f638cfa08e1002cbb64773340028316b2c4b1ddf6b64388bccd8e5685a66e9930e55163,
0x330c9ab0dda1cff58aed374000f8418d8603858e6b5ea4c4ffc26652c8b39d66d4b4e10011e4467f,
0xd3ea58e5316c29fa994a32dc3a0709ac5302ca63280005a169a85843862e1999e8d67fc3e8244d09,
0x38c002612a164cd32db0a98e100099268e0448a02612a334921e2141b47092b1bb808768555388dd,
0x2e0b800288a755429d7c9c0e5000926c214a99a21c0cb164974a19f37e91b45c34c315b5d9653688,
0x9a52c3866b38f163344b0e14d7da2f5ce66284b832ea65f26c550a7a38b8000e5666a65f26c550a7,
0xc5a35b122e249940e13e2fc41852b0c35a2508d0292916305937d9fb44e30034fa96394c533508d0,
0xce5bd2e0003fd39bb62f180ef0012f4c22e9a4663fd398d6ed8bc5f394009acad5a6697d92c12c67,
0x424b85a0e32612a998cd248788506d1c24ac6ee0685553970d60d943454a8d65f12d99a39a73beac,
0x43c7e0012a334928506d1c24ac6ee068569554d1c36a44bd9e8b8e2001833528b34400c2d1e38b0f,
0x290a7346af1f89285070b814da88b01eb546f28cd43521f800c5acb3344b31838c564b90c6d2307e,
0x2e10344b0f4911e1faa58e4e14ce859b4cc284591f8005a0e2a14cfa0c7e9b8ad2baac1f80055130,
0xe0b8001033d9af2851e4469b28400a154d330d933680249b028614a9a6a688704b291929c328400,
0x8e5314cd422e0f62870898d11518e6a162e7a94d6706719a3428400c2e69399ea64e3517f668bccd,
0x1f80040cf6a6cc6002851754d52ca89b8ad4faad174003349285070b831b309698ba6e59cb8002a5,
0x398a87ab0d17d948d45f00053220a01f89b274a15a0b81751e444c69acad5a6697d8a812f0d8d594,
0x1d0738810d02d04c350887ec0888c106719b158d482126f52503e852441ac490007d2561a22000,
0x199e56156b1e87e00111318660026b2b5699a71b4b05f4c13ea894264cd0a45ea63023a0ad167c5f,
0x2612ac3c59c6e4a63969555a1a90d11f80047994c35611f85f274984ab0f99b1bb80ef4c26917c00,
0xcfc23b448767eca166686a9c16fdb4aac9400060639ea1642367ed122000c6ee05a5309b8810009d,
0xc6ee0204c2a0de55014a5ac7a17c00c3ccfa0d2c204bf220944492e9b4b02e48d37d9fb448800061,
0x4a88e398bfb459f22c59c2e8563903250590031bb824a2187a002141b5a21c05fc2d031fa852205d,
0x6fccea085f00022098e7185e59b0559446d1c07a4a93e9b8550005f08826185e5156511b5a21c07a,
0x2b93e9b0a24b55f411ea08ed121d9fb2a676d05f44a9f4654baba7e44c5f001e5cfd1f6a96bc229f,
0xc6ee09296921c6f6866e8dc98555ad99d711e9e555a754c56b30c55000e0375121e8004aa6e2b569,
0x57cda9a92c17c0008d19aab0a4b0daa412e67e6cb4538164005a0592649a5830d650558506d1c05f,
0xc6e4a181a170deaa45194b30a180004a94da167e479944b866a226a550a79c06600160164617a8e0,
0x1e092156a52c6394c5336c21450946a986d68870354cb17c604a866185e51656b2395429e7006000,
0x114360dc421e45a09018144528cc7f0a43c12412051cdc62c5b044b19e35b1e2e0d02d0f84114cab,
0x65159e6070000040200c040140601c080240a02c0c0374bd3355d5b4dd3b1fc801c11f5c95044,
0x1a9f6b084a0e1e9768230a400798a30396d152ba73f0f088264709d39aa79ade72dc5799ab84a024,
0x1a6297d85c300357681d0d40004814750360dd310ee258a81c8a03c4cb0b9a51e0924f2faba8a40e,
0x28c4100035048140a5d40d83b8962a4a41c8a029001e30380f7ac4a131e6898650d8370ee288a83c,
0x1284c898340002d068290d041111eb1284c8982900012051d411000799ec12842000360dc3b895c5,
0x1c91986c290024f2faba8a40e1a9f6b084a0e1e97702311c001045003845000341a1eb039e311000,
0xa5310ee2a072284a43c4cb0b114471080ec4dcf08826471d8772a7101454a23a41b1aaae9913c73,
0x11c00b5847b946f1aeea86071bfe491e047000722461e11c008a9d8072281031a13eddb589111400,
0xbe85e12c0020c1f0f1cf124001143d0ea28159f015c473c87714f61b96d71786f1b6ea930711e2f9,
0x5b6284a43c4cb0b4711ea9f0f09108418b6a9a6646684298ec9f0240003d0ead79306b1e07b2c6eb,
0xa1286278a79c425000394a5328aa44c2d6d4a11e99b0f2d84b000f21dc53d86e51a86d7904b8a81c,
0x4791a0fa9fbe96a13c00c6ae51bc6bbac5712e28094645ad2b4d1e4c3d1e4694ec2e9f39cfda9921,
0x9263d8587c13e280e5290f13212e2ac2dcf1ac5447251a9d6c09000158645ae2a96d2b4d057c3eb8,
0x9400090658a0390f24faea290386a76ac20e024001e61080e12b13ae84911c24b58251cc7223c91,
0x1903d8a02400010048140a5de08c2405c2a78aba12825108490cc457b43d1922805c001964f8a03d,
0x196280e43c8a9c58a4693005c769f90781d7db15068870a6db9109005c00248b4b7c6f0a400db4a3,
0xa682400065096280e43c2fa29079e3ae81207800038167a5e71701e0001778f160380fb0f6813024,
0xc5c3887f00c1c8f0f400128547a42a001e3595d1048285b426471de772a74c5288ea66a669b2dccf,
0x1305c8a424001e879410124000f44c15de9c5e3018e1f0e300c1c9323ed60f4008a7151a85817230,
0x5367e56375a152f4768814400b6edd1f4902565812c004a43c4c840c2d450900e0582a1243d04ac3,
0x4b16b0c4c1a6294ce390f946509da12cf25707068a596c2a635451bf9a170e914b12d9a8520012a,
0x86da21b4f292a59685b0a99bc485c670ea7a45014b269a5c9a64548a08590007c21259858f215400,
0xa9b7071938dc85f0012c4b66a168008a44c15ce47ade9c5c6387c55c66f409871770384a300d45a9,
0x9645f929a1198004a94d9f9584be85a211d184006845f4a94da4a7e7112fab28852860003006c0da,
0x1c2e41a0001a4637a467002dbb749019800130577a7178c06318466b76d624061000f2378706886d,
0x36ca42a0a7a2a6da397a70ccb9be70c58bb3ea9d09000b08271a259c03071eee4689a117c2700096,
0x191651240e5ec164c452165338e43e519427685a18715198f219c274a94d9f9584ba859a91d65688,
0x9000785ec7742808000d18440d837894170b42c0801e0903b5ede304828778170022a760248a056,
0x8c15855d8ba16906485200300929b0686a6719c3a442c0004a158208a83b09c00039fdd01cb7543e,
0x8823815c781c6308fd469f92fdc28841d22a98520008268692712ac14a3f6c1c3a9852001461827e,
0x62f09164001f08cb545f001a21b46b906f81805900317379e91c1a21b6591f5b10b0384a94d14b15,
0x17e536886d1bda10b2d50e12a534826c5d9c3a92098fc711eaab0598fdb070ea616400518599f957,
0x1245a8a86714adbb589020a169007c0f9d9910261aee4148003c852133157d8592587094c5200259,
0x87c8218c5585a1bc6478099b6164000f1338e62850864091e109c4e5941205010108285ec154c43b,
0xe7f734d0345790ba1ba060cee51b20c17c0013965038e403de17b317080120a0150eed67a62a,
0x6886d964556c719099da0e128c024a6c1a1a99bc485c670c2ca9d2c6a1a72c2979f1915209aa0820,
0xc35d87ed0b6570f09c008a0648a44c17de109decc5c2013965164320a0150ece43c8c87a62a37863,
0x7adec0a8280b00013965038e403deb7b317048285ec157a4674c4491566915c3dc655e4c04053026,
0x229130c809c561502c03850c4de3790220981b7bc5779c28c6ae514c401b7141c65fbfc7809c00,
0x88aa6689a1719c3a44270004a1502c038c81431378eeebc06d0b828949ff73c7108826b85ef15c53,
0x139650380f28c165ec154c4499a4581712c320e47af177ee59154120987d8f03d1c4408fc786c1a9,
0x14c00139650380f28edb0581519c4914c120c2c312c4c0c0000f6d610082b3c53000f209c641a853,
0x186ff23c872f24210038b00630021f1c6e91840014de78a45718000745cf0bc5900022099e77bc58,
0x8ea66a6d7367a9a18c00bfc8f21cbc86242100786c128b3e4997ea699931ce9c0486aaa9cb31a400,
0x7bc60d142804ed6ae85718c6a5b061a9eff4848f21ea6861b00800018c691c490b86401ad4591128,
0x1531218027000360de25148200e5294ca2ac2d4109c30128561516d0b00e1431378c590882606c31,
0x63de3729c90b8381082f0b03918b1a101d3ba05016c43080002008ab96060cc6c8302c0022a74456,
0xfcbe11322c8f34d15d279f1278c31161e40b0000d84311322c8f407242c0002011322c8f34d0345,
0x742130421003455fc448043708c12052c27683810c000385978eba14f450483f0002c896280e43c,
0x72742d0c2ed12061c87380817002258a0394a62a93cbe8a46a0fc437fc2a8004e8985c0483779e01,
0x300dd2f4cd5756d374ec7c18118481374fa9417080650b0210d844c8b23cd340d1741c4b1378dca,
0x729c9d082e08206d1343c4865159ec7c02f080001c8738082000001008030100501807020090280b,
0xc45fd19de0482c000010080601c0b0300dd5756c7c18118481343411322c8f34d0345d044ec4de3,
0xd02d76040c0e1fc1ed71a8bc10c001c8731da1b0fc00b96eb1b06bb5c34000390ee28192297904c,
0x15dfb0b00003b130b0508a8590981b0c5e2128561522879c3f10c120bf4609c27002ba15defae038,
0x110004994cc3e8b5ddc4ab031001324c70b3a669ab1414b0d36ea8a0bc000b2291605c7ec2c0004c,
0x6b23f1e1a98886d686ee3c42f9af0e9b932438db3b8440c42f0009d3702f1110d0c42f002a9abdbd,
0x5e95ec3c5000026c64648a1290c040becf27602d0bc2f0004c172290c400c5de9320559647d8f071,
0x6454a5230da08ee0c0004a430102fb3c9d89642d1f42c8f1ac1430d111304c70a0b0004994cc2e83,
0x4d6630b0004c5399de736a05200030141395de679a0ee0c000ab30a711bd6e92c4c28a9b89f14000,
0x4a31bc00f10b22819229bd0570fc716b351964de86da21b5ad929a10c1d81485052948c37094c12f,
0x270b0390eddf77746050270022a28c2a19c320b84e125df0f410594f00c7177a61f1542f76838,
0x7d8270002c09c6509628087468a439050120401e1aa2a77aba038410a9f60780078de8038317ac2c,
0xa8000a8675940f055df104a3194252f8218a5e907c5c09f16300357681a0744b0a7150a80004810,
0xb5e172407cbe8781ce5b0d0570a80007b340a8390ee28194648a44c20ddd7f41e0022a0a80e08859,
0xc3d5d40d58c2c300002e0d05ec6f611d2490bc001cc769242e0002abfef9214891e2180a8001d471,
0xb5ed085c5e2407cae0344a0736b88f13e4c96c447083050d1a492ac3fe684d6a899544560fb0a800,
0x1006ac6afa1cc300005710eb81cc38beb1b1a830000390e92b0ee287f447190560a82f1d4716b31b,
0x27e9aa2cbd0d000505c0aa032000741e21a0c0000c2ff0baf91d0788682e000751c6171f030c5061,
0x6aaff0c25f1b6d61ada1bae420e128cea2d0d1c00ca994c4320030ba0e804f5306398cc3667a1573,
0x1aee1044004a23a4503450187a669b3fc3400136aa2664c56d2daaac3d1a0d000c6ae510c40c5071,
0x4c11c4de3595cfae8140a023128220cc250aa2a1141c152284a42e0c8721dacfb58910d2b891057,
0x49e33000f7681d002bab080f0e1da0740008de3c582c7af6803c1f074317db15068660a41a0000e,
0xe628194647b2291300b0001a28c1a000160a1e30580019425086295fc6a07423069e30581a0001d,
0xc040140601c080240a02c0c0374bd3355d5b4dd3b1f060461204d05c200d8378941ed14110581a,
0x1101d001374e370076afa892307800539479fc1d00103406659b52e068001dc751d2490440000402,
0xa1f0f4b534c441d0007223c9196c1f0031ab961a1ae421c5acb3c1e06b0b4711ea1f0f4b93f4d01d,
0x68214691e53924a7eaf2b01a0030fa1d3450946aa0210001d6b46d68a416b01e06b0b6151c47992,
0x683eb40721c6ff0bef90c011002b815c5e07f1ab946b06b141c6ffbe43006800074e7682416b01e,
0xe09346ae81304c00131ec038240881b0cf46c4de35942b0701309a2a0e92b0ec4777811c6ed7,
0x100501807020090280c034181184813417080360de2502c3c8a065191ed0441310b230401978411,
0x48a8e06c00c2aa04c13a99c1b0003f23c918ec1a0012649ea406400b6ed51b48c94c130000100803,
0xf9d8900191c259c1c1b274ee9b81c00282c3d485268706d315dd397a9e999cea3b57e36f0e1110e,
0x30f06d77765ea0981b002afa904435d33ac01e0012806c1b0009d3ba6e074008ec876a6370e128,
0x498d47603e51dd9099ea5dc1f50aa85bd37a866d3652da441b000a5260dc9e28d3e92daba8a6f41f,
0x4a9d9be30e9b8264614b36ceb7aa8e654d8c76ac561709929c5bc1b0014a141316ae1b689ad06d95,
0x4c822401c1d5ac1565994c6b6841e4890d06c9a2766b9b97a5bcdb3ae8c34989a6c130001bc1c38,
0x2689d5781a3c4ad7830a9a45d6457a5bd89a6c1a0001d9ae6e7616f0fa648c12f0680009f153c41a,
0x52a88ac1309a4995627f3129da08b225e7a0700006d4b52a884c26998d5806c00a829faa8c506c00,
0x4c0bfc35d84981b0030f5e81b0730aa82aca7d305094d71d89bf6e456692712d61c06d88c1b0014b,
0xb91c468ed69286d0700065419a7dd85bd47aa81c000f12b8af2b5e00e12a4f9d98c05a0981b6470a,
0x48aae07400c292c4c30d9b8982712a99de00730f5ea9f64989a66942ccaa566a09b2ac508ed71e91,
0x56126992af2a81c000197603e7641d995585652fa0f6cc349f4368b074005bcaaa85183629cabcb5,
0x5e9774c0c94ce69a0aa25609835e64abcaa0700007177c3d9565c1d7812ac3a6e3614d4c0a5a0dd8,
0x6c1c8c0384a03e781d80670fa097a5dd485269fab5894ea7f9995804000071406454ac3f0da92a9,
0x6800d435206800130578c0190029f47589a92992a937abea235c13001e10481004c4c15f177a41a,
0xabd7a5bca829e654b8a49b533406a97a868d53079652a06a8ba31bc32af3a031d6b2f892d9f23253,
0x534db3a26b5e96f9912e292842a30f6541a434d4a341a000771c0969341b0030da90db3a0d8c2e83,
0x64989c36afac28f144a4c56921adc490c1d002aca818a508d7147151ada190e927101c0030e9b94b,
0x6f079652a068f12b8ad4f82716b167ad5c6881c5014b07685560e86227ec371531da1a48190011d,
0xb101d0029aa856f070003a1304be839f58906c005014ac36a93a1304bd319a6635bc1a0001912cf2,
0x2609c4aa670701d5bcaa4dc13dc26c2d67f2a4d8ad52235ac4a551804c00aab082d558aae8048918,
0x5a2a1584e5940e03c155ecf019c490402d7603e768190681bc351d51c132b69fa656f00c009b89d,
0xc040140601c080240a0300dd2f4cd5756d374ec7c181184813417080360de2502c3c8a06519011,
0x402018070300d060461204d080360dc0b0f011058030ed7b78cbad1814049de0040000402
]

private def chunks_5 : List Nat := List.flatten [ch_5_0, ch_5_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 4 10 1023 31 973 90 0xcbba400000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc9200000052a0000000080000052a00036d4b8d52db52a00000000800003528fe280800000081001ffffe34630074000140111463101b801ffa94c340fc00003ba0003887e020088208021fffffe8a51d5e6001ffeab40f560001fff559bbc01ba8001fffe03f8000000e9d443e4004001569fac03bf1eff07f7be1bffe000edfe4ffe40000001368040ec3c00000260040ae7c000000200000c0ff01c5d9fb72f2c0001d5c1df70f3c0000c5c8d21dc2c7300c0008c9cf300000c0008c9cf3000000000040c1103301c5d9f3b7a2c0001c5d9f7f1e3c4000c1c8d495e2c4001fdffd7623c00008964c9a4be0000401a3b0419fc01fffbfffdfefc01c9fef78e1d2bfe0012670e012861fffff7ee1c03f9fff
      ((0, Nat.shiftLeft 1 1) :: (0, Nat.shiftLeft 1 18) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 18 (fun hT_18_0 => (split_var 34 (fun hT_34_0 => checkRef_sound leaf_0_ok a hT_34_0) (fun hF_34_1 => (split_var 33 (fun hT_33_1 => checkRef_sound leaf_1_ok a hT_33_1) (fun hF_33_2 => (split_var 3 (fun hT_3_2 => checkRef_sound leaf_2_ok a hT_3_2) (fun hF_3_3 => checkRef_sound leaf_3_ok a hF_3_3) hF_33_2)) hF_34_1)) hT_18_0)) (fun hF_18_4 => (split_var 1 (fun hT_1_4 => checkRef_sound leaf_4_ok a hT_1_4) (fun hF_1_5 => checkRef_sound leaf_5_ok a hF_1_5) hF_18_4)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro a hF hC
  exact R45Leaf.refute_via_eq2 rfl rfl (R45Leaf.refute_cube_0 a) hF hC
