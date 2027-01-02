import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1.H3`.
The gluing CNF `cubeTgt ++ baseF` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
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

private theorem app_ok (a : Nat → Bool) (L1 L2 : List (Nat × Nat))
    (h1 : ∀ cl ∈ L1, validCl a cl) (h2 : ∀ cl ∈ L2, validCl a cl) :
    ∀ cl ∈ L1 ++ L2, validCl a cl := by
  intro cl hcl
  rcases List.mem_append.mp hcl with h | h
  · exact h1 cl h
  · exact h2 cl h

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
      rw [hp] at h
      dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h
        dsimp only at h
        have e1 : p1 = p2 := Nat.eq_of_beq_eq_true hp
        have e2 : n1 = n2 := Nat.eq_of_beq_eq_true hn
        rw [e1, e2, eqCl_sound r1 r2 h]

private theorem transfer (L1 L2 : List (Nat × Nat)) (h : eqCl L1 L2 = true) (a : Nat → Bool)
    (H : ∀ cl ∈ L1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    ∀ cl ∈ L2, validCl a cl := by
  have e := eqCl_sound L1 L2 h
  subst e
  exact H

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

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap fun j => (List.range n).map fun i => (i, j)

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

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b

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

private def autsL_g : List (List Nat) := [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,1,2,3,5,4,6], [0,1,2,3,5,6,4], [0,1,2,3,6,4,5], [0,1,2,3,6,5,4], [0,1,3,2,4,5,6], [0,1,3,2,4,6,5], [0,1,3,2,5,4,6], [0,1,3,2,5,6,4], [0,1,3,2,6,4,5], [0,1,3,2,6,5,4], [0,2,1,3,4,5,6], [0,2,1,3,4,6,5], [0,2,1,3,5,4,6], [0,2,1,3,5,6,4], [0,2,1,3,6,4,5], [0,2,1,3,6,5,4], [0,2,3,1,4,5,6], [0,2,3,1,4,6,5], [0,2,3,1,5,4,6], [0,2,3,1,5,6,4], [0,2,3,1,6,4,5], [0,2,3,1,6,5,4], [0,3,1,2,4,5,6], [0,3,1,2,4,6,5], [0,3,1,2,5,4,6], [0,3,1,2,5,6,4], [0,3,1,2,6,4,5], [0,3,1,2,6,5,4], [0,3,2,1,4,5,6], [0,3,2,1,4,6,5], [0,3,2,1,5,4,6], [0,3,2,1,5,6,4], [0,3,2,1,6,4,5], [0,3,2,1,6,5,4], [1,0,2,3,4,5,6], [1,0,2,3,4,6,5], [1,0,2,3,5,4,6], [1,0,2,3,5,6,4], [1,0,2,3,6,4,5], [1,0,2,3,6,5,4], [1,0,3,2,4,5,6], [1,0,3,2,4,6,5], [1,0,3,2,5,4,6], [1,0,3,2,5,6,4], [1,0,3,2,6,4,5], [1,0,3,2,6,5,4], [1,2,0,3,4,5,6], [1,2,0,3,4,6,5], [1,2,0,3,5,4,6], [1,2,0,3,5,6,4], [1,2,0,3,6,4,5], [1,2,0,3,6,5,4], [1,2,3,0,4,5,6], [1,2,3,0,4,6,5], [1,2,3,0,5,4,6], [1,2,3,0,5,6,4], [1,2,3,0,6,4,5], [1,2,3,0,6,5,4], [1,3,0,2,4,5,6], [1,3,0,2,4,6,5], [1,3,0,2,5,4,6], [1,3,0,2,5,6,4], [1,3,0,2,6,4,5], [1,3,0,2,6,5,4], [1,3,2,0,4,5,6], [1,3,2,0,4,6,5], [1,3,2,0,5,4,6], [1,3,2,0,5,6,4], [1,3,2,0,6,4,5], [1,3,2,0,6,5,4], [2,0,1,3,4,5,6], [2,0,1,3,4,6,5], [2,0,1,3,5,4,6], [2,0,1,3,5,6,4], [2,0,1,3,6,4,5], [2,0,1,3,6,5,4], [2,0,3,1,4,5,6], [2,0,3,1,4,6,5], [2,0,3,1,5,4,6], [2,0,3,1,5,6,4], [2,0,3,1,6,4,5], [2,0,3,1,6,5,4], [2,1,0,3,4,5,6], [2,1,0,3,4,6,5], [2,1,0,3,5,4,6], [2,1,0,3,5,6,4], [2,1,0,3,6,4,5], [2,1,0,3,6,5,4], [2,1,3,0,4,5,6], [2,1,3,0,4,6,5], [2,1,3,0,5,4,6], [2,1,3,0,5,6,4], [2,1,3,0,6,4,5], [2,1,3,0,6,5,4], [2,3,0,1,4,5,6], [2,3,0,1,4,6,5], [2,3,0,1,5,4,6], [2,3,0,1,5,6,4], [2,3,0,1,6,4,5], [2,3,0,1,6,5,4], [2,3,1,0,4,5,6], [2,3,1,0,4,6,5], [2,3,1,0,5,4,6], [2,3,1,0,5,6,4], [2,3,1,0,6,4,5], [2,3,1,0,6,5,4], [3,0,1,2,4,5,6], [3,0,1,2,4,6,5], [3,0,1,2,5,4,6], [3,0,1,2,5,6,4], [3,0,1,2,6,4,5], [3,0,1,2,6,5,4], [3,0,2,1,4,5,6], [3,0,2,1,4,6,5], [3,0,2,1,5,4,6], [3,0,2,1,5,6,4], [3,0,2,1,6,4,5], [3,0,2,1,6,5,4], [3,1,0,2,4,5,6], [3,1,0,2,4,6,5], [3,1,0,2,5,4,6], [3,1,0,2,5,6,4], [3,1,0,2,6,4,5], [3,1,0,2,6,5,4], [3,1,2,0,4,5,6], [3,1,2,0,4,6,5], [3,1,2,0,5,4,6], [3,1,2,0,5,6,4], [3,1,2,0,6,4,5], [3,1,2,0,6,5,4], [3,2,0,1,4,5,6], [3,2,0,1,4,6,5], [3,2,0,1,5,4,6], [3,2,0,1,5,6,4], [3,2,0,1,6,4,5], [3,2,0,1,6,5,4], [3,2,1,0,4,5,6], [3,2,1,0,4,6,5], [3,2,1,0,5,4,6], [3,2,1,0,5,6,4], [3,2,1,0,6,4,5], [3,2,1,0,6,5,4]]
private def autsG_g : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], [1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12], [2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9], [3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11], [4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14], [5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13], [6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10], [7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]]
private def specs_g : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (2,0,12), (3,0,12), (4,0,12), (5,0,12), (6,0,12), (7,0,12), (8,0,12), (9,0,12), (10,0,12), (11,0,12), (12,0,12), (13,0,12), (14,0,12), (15,0,12), (16,0,12), (17,0,12), (18,0,12), (19,0,12), (20,0,12), (21,0,12), (22,0,12), (23,0,12), (24,0,12), (25,0,12), (26,0,12), (27,0,12), (28,0,12), (29,0,12), (30,0,12), (31,0,12), (32,0,12), (33,0,12)]
private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 507840 ++ symClausesAux 7 autsL_g autsG_g specs_g (7 * 16)
private def cubeTgt : List (Nat × Nat) := [(0, 2 ^ 17), (2 ^ 33, 0), (2 ^ 81, 0), (0, 2 ^ 97), (0, 2 ^ 65), (2 ^ 0, 0), (0, 2 ^ 96), (0, 2 ^ 80), (2 ^ 64, 0), (2 ^ 16, 0), (0, 2 ^ 48), (0, 2 ^ 32)]
private def F_all : List (Nat × Nat) := cubeTgt ++ baseF

private def ch_0_0 : List Nat := [
0x87480832150f43e12064646748643f108697af09000661cc63a521808c8aa083c108439f1f40fb08,
0x74a82064300f19764432c227c81c3e105f2c2000866111a70a0028c8141405adcb6dc9064300cf08,
0x1345214608c2000c2869c0b09002c616e171d61215add873092270a1906885480874661ce9407c23,
0x2021482874c3000164658670b00292c202e0bc10a50668748085464c26121d075732170585b65eb2,
0x6be1e734160c5979c2c50f05122603c3000ba82e0beeb73a940806619df70dc396443d7c86487f09,
0x3db073596198631cc310e61986197168880f03d7c6031470d0001005f0c6c06618e198585a1a080,
0x190687d9f20f9af001ae05416c35b02006618e166b8006bc5a15a19851ae198746c1cc0a5ae00015,
0x8608874830065979f0326b800198677df0d000396be19c246619e147b61f1d04a1208082db00005a,
0x82e8912f08000391284882e9400308bbaedc32c616daebaaeb6c30d866941906808df27dc3d0f873,
0x1099f9ad933e06d2e2c8c311dc3a5c954aa61248c3c004291589226524c48a30e0023f9017dc3000,
0x64745a61d7ba1c230804fa94c370f05c2e9d5cc059ae002782e4160cdcc08f0fa27080fb0f000f9,
0x872111b1eeb15f5058330f848a260110b0f0030b6b8781da9285c5c5005716e19a56141986708030,
0x158541563c8ed979705ce58c4400920aa2a65c94a454297558228c400085c5c15c5ba56141d087,
0xb19d44fc732e433c4c39c49b1001a39d0400f9f4c4c003e44264e822e08ab203d697119031047712,
0x1e2128145615d3cb76dc872db5adc90803006712839b105416659b100039128487d312001b10b823,
0x2ea6c458166eca561fbac200c01918e0e0dc396443c0f5e97cdf51b1b10021d198638570f5b075,
0x6c400bf2feafaff0d4363df00c05ae20884215b172e9205c151605972a1f1d063851c815827709ae,
0x9e92165b1850566c40084857b7617b70788169200058166c670a721e05f180630e61aab48a17611,
0x846ab22995000741d487836110f85db15f5050161806368c17a829f0ce95001cb05c1572874722db,
0xdc39a56148105615eddb704a12312b6c63724200c0196443c640239cd95054160b6c57569f17478,
0x5354e23e2f5c1489930f0012d48e554291589a54bc2f3bcb0f002489014da540016059196ecbae0e,
0x8ad7052264c50008b62b2556192a2b0010a462278a4c6c5400972524557739a57c5000c3e40a554c,
0x853c2eb127548aaaea94feebbb6efc3c9c347144b52395515c570f00240a551d5314d5388fc518c,
0x88b1400015058b703dcdb159608030184671a05d3e8370e59185e110f03d5b0751e1908520ca3205,
0x7270f9cc200b9a3c5800b16220501618da30402f6443d145f516e171d47884a0715b12c580019867,
0x22a7c662c30f8231099264cb8c4695c60001045164717000370e716186171d478a4a12816db1584a,
0x96638bcef0bca6100319a54924e6358b548c64005415855a5e8fd4853661c640065d91b20b90cc40,
0x984f97d27412e6100196a3017c64002e7192395b576955415855a5e5c1489854d3da419598c26c9c,
0xc600018468176178456c1d478a4a12816db1593c7270f0803006717abeb218c624fe15c603dc6433,
0xc6c009565c968af9680090248477102a916973100023aae55b2c643955054291589b1a001f49d04b,
0x11d4a52b9524bbc6f0c7000248b82393964e358b423291705cdc38dcc630e3a45a5a475294ae4b,
0x5da5b968d561658260000f03d80b183e71bc415056156979705cd47c72554291545a27c6a2826098,
0x816db1593c7243006433c5c98646c89f0400f9f46604208e02649932e31190248478f62a4f494975,
0x17057851ee1d2df21ede84601b705e10843b6e890c8339edbf0bc980005b1893f85d6c1d478a4a12,
0x84a04b6c56129c9c3e73081a30b898002ebbb6efc5a61b16ad2e4140586385498ac1f51e03d0fa17,
0x64adbb72dd8521216595001c8724200658d648000d4363ddb1ba995c509883aaa0dc39186171d692,
0x2bd775c08f91e3159310001cd72c200658dc3c0004c1566a6100037105fe6c4007f0370e5fb1d1f9,
0x520005394d53264add484e22d5200096a55971735d4af8ad750018560cf03ce459525995e9558161,
0x88aa30913f7488a767105208f56e953aa549552a5de568e89c534005d5775d9488fd7b5fe588ad73,
0x16c61845bf17adb7bedc5cc00158574f2dd85d6c1d47864adb0a427b729270e0613cfc17c631927b,
0x971755558c576475d4005dd768ea32271605864a632594a92795ab75562b002121d6df21e17b785c,
0x64adb0a427b729270e0613c5f191339eea30913f7488a76575615833c24496560632474cc008ae55,
0x15edd716dc16059819c222863846ad1754d002ea064c9baeecc5173158574f2dd536172356c1d478,
0x1653300098655b1c3c172e01305661634390e8f97f8514cdca1d192b6c270614d84a141649800056,
0x7b85e052dcb6db46d42f8ac00655b1c3c1704c159858d728390eaea065febac51bb1735cc0084a14,
0x79211b705d17adbb141499db50bd7300217aa861c580072dca05711002eabaeec85c5c16c61846c5,
0xb0a171d692b6dc908030066666e0160b5948ac004cc741d6df21ede5cc350db118ae0e0df1616059,
0xc01999db76e01505862658370e5e6c64000b433c659412267001950d436838370e5e77983e18858,
0xda92260006c58dc6800baaebbb2171d478c65b1c3d9204c15635b70630f000350da92816db72420,
0x188180cc64651e80f973000822108526173158578af0f72f1105c13054746d9b772058062dbc6835,
0x1cb0541603dc76502872c00729c5224280aa00a144472c0072f1105c150a427226c6701c573b0a,
0x5615edd85c751e1c8b6edca4a07104515cc808545f1bdcb0f9e819219c2867226990541671973,
0xb72060f0517b17300311728800541603d960dc39a51e67905672c005cd331d075c46172006085573,
0xf43e17e7c8ac000541665a8cb144a0b867b1dc80017316059c2e191aa1172c742248a4cdc8b76db,
0xbcef0bc8a600244918f63d25391e5b5d89529a362540058d61911610003c10a7cc603ec3c0083215,
0x298005916330ca690e318c150548a8aeca60018560d612556429a315dd769450c0017051d0c95e3e,
0x2e10c299a50f43e9f0c3000a66197b3b65c8fe485d8a9948a6000a6918f63d24796cc4358db3663d,
0x724200643099f177222b203148654119068c4ac588ab02e4628630f8088ab0dcc3e42e08d9064cf8,
0x91a4958d0c001865eced9723f921762a6522a4001c2195050c298a60003d0fa7c36c00c6692816db,
0x59147920b4722315dd7694495001705ca647200062cf65fa569392251c002a50c5f98290d612a400,
0x1a66c29947c39162540097255491470012bc7129475249664bbc6f02980029aaf504a96158358495,
0x98a315dc950018b3d8f45f98996e605258900089b0dcc3e4420b823b19931893f2e0db69495862c8,
0x80d411903c109989d2c30b8230f96bb1b139b4624fc701a6c86e4b8626483b50c918b42c56458dc8,
0x3663e414c4928d6001165dd1595e3cbcef0bc929001294752b9024b3c8c4904ed000b9058332570a,
0x18ac3730f908ced2a6181a66c51d16c3895000a95a0d6459154a63c5ed0590ca90025c96a552bcd6,
0x8c2967e84108a9000373e2cf10440b3a07b72db724190c09565d960f03d05cb805602652c62242d,
0x8b0d1344004550a462f289ef036400bcef43580005c13055a32a5cc7388906430647170f2032a400,
0x81e036408908ef5730162dd963e84ab1cd6364d14b51d900950025c96a5562d4948e4823d6857e30,
0x6e5ba0a8330668465a9436400731ce0580f0c42065b17a520735800200952a5cd080190c191c5c3c,
0x64300b433651970f4a9002d0256151bc648670a1a489364152a6c30dc4181deb10895000d60b823,
0x748411442a225e86dc3e0580f829960e4ed000190c1b80c82d65d940f4d90001704c152a5b71068e,
0x6e0624140066191100ed0021517ced738d6080190c089c5db880c330f197358000b81f08cd9a39c9,
0x1d47830c952a4d6201cd080190c3174142e366c618895000ed0f03d80c8973016659940dc390b5e6,
0x7d5ee2003e122dcb6ca905c136fdb40643019b17abc95001cda2c190cd962a400158574f2dd85d6c,
0x15a19850671d0757be8786842222822a4005ceeabaeecbb6ef255331d6df85ede1705b1806186615,
0x359c018c64866af850411a5a37a8423640016856850d6000741d687868422220130c000cc267145a,
0x8530a225d9730800a4d9364000f03d146032221a1d4d67142d0cd94414002a59769c2c6503e120c3,
0x8c1290017b5323f458009011b472453f4fe89508426513f4002208986213a1c721a4427a91500064,
0x46d11436513f40047d4c8fd1f00129420c78a4c70010842657945204200090d7c5fa579250b24568,
0x6f2c70a4a30016c31cda9725a62ca38922324500918a300214c291b00111436579452043400900fd,
0x70197a31940f8d97a0373e041102074560310ac35ad1f420fd3cd0d46d4128e1a8408b176ae1bc72,
0x868290e4888405d2a44280e82c5c260b1947643e200c328c0069def0cca9159b72a400359c50b433,
0xf9e828c0028c1a71456358741d5cca1e1a0a4888405d6f026a083c108a928c00414a31d07573287,
0xb185b18858bb6ebba8a3a39ce104510a5a3685c91087567e1a098888405d6f27915b0a0adc06b064,
0x65993098c3002c90c8340a996b19c903c621d1d986ae0222e1842e2176169d4722a40005cb804c15,
0x1885886aed1d6eb724d6ba82a714a90003e120c303c10b185b160a9bb475badc935aea0a9c52a400,
0x501e650fd001a39982ec2dc5364000c81a0b59431c00735ce200a98020c22089a50c303c10b185b,
0x3c10065c5b18583640030c370e4fd640d908c2608831c5e03221d5226ab1885884e1871c7036400,
0x8687118aab31c0003c100669db185a1621971c724200016c60185f541400358d917057850d9000d9,
0xac9e67cc6443400732ab05839658d9000c7364741d50830cfd0dc39a519020026a7d940b31780c88,
0x1684a71596059150010d168d6ac874c5dcc0c5150010d6df0bbb5c5baeea434000583165b170dc39,
0x10531d150682d0cd9431c004540f04019732c61d058359c5454003f515162edbaeea71c72866c7,
0x401a066c616c58b25c51d4d62a40030d96050160cced730301d0d64545c15e1447c00715b7c2d15,
0x5cc00b26741d4d64ac000583165d290000f0401a066c6b24581d5c5358c7000a931c3d0f84847c0f,
0xb433651890003d0f8c747c370e5294ac2d0cd970c1731d0d6815e72270b46dc01911f001cca1c34,
0x1685635a191d075730c30dc396420a0982220194a7c2c198716d5d50010d45458baaedbad0d0001a,
0x47d897540f0c4fdc5e0780c752221a1785f189e947c0075410066c6161c571c5a1ca19754003f50d,
0x8320a225f50003d0f997b24251d66c680d61745e07de77bf0b1a5c7858637d40015c5b185ee75400,
0x7d62b0e4c3042c6162edbaeea715c716872865f50012b0fa008320a2262b0001603d960dc397d600,
0x69d96726941d1f50001006818739c90c87469d731091f000a97551f735ce201f50c8340a9a72a400,
0x9900047df50b4336259665c3e0dc39120305cc7435a0579c89c2d1b700648ac00735ce200320d02a,
0x5191454309b40017057415d58503e108741d6898ac009911f8adf5415d50cc486591f0000f4a5f5,
0x1976502caec00a49b971c6aa48001c4667bdb317692002ecbb674002c94ac750e44235a0765841,
0x82874224d646dc51666d0026d0f8fd4345a158d6864741d5ccaec26a484282880a7dd01c4888690d,
0x8ad0d042c6161c571c5a1ca1943400435cd738809b43910996050264545a15a19a490d0012b0fa0c,
0x120950029235ad0799e7188580f9c78287222e18bd000c2dc71986385ad0000741d60ab243ea4800,
0x6f442099a628c000d4363dc951d96abb8a32a43c47e74baeea4341603d29659cd0dc39202f4415d5,
0x43400415d512448b72db28c1704c15b19bd6d2897307609b0b10a15680806c4a90018e03c10a25cc,
0x1d96aa6d3e47d7c4aa56489249814996cf43ca483c800952594911f000f45f8f696e565252249260,
0xa6d1f4f97c4a927436564898493648238f4000172e013054296fdbd6d18d664b9098cb06442771a0,
0x4aa535d10d9155e3fa34434002396290a343f90d002dcb6dbf6f4a332c192e414125dc6d2a71d96a,
0x43400611803a0eb436594c65396d745255e9124525cbe23a368c1454d22443400578fe8d15e0017c,
0x4347672a15baaecbaca9002a3a6e21a60cb0653e1c42c079dc9d5a46896a2e4266ca6a436549592a,
0x6398d129e4c2c667181f081ce2a4002a44f140fc0edfd7fe803e4413ca7f6388003c103d1ef17a11,
0xb410d000741d5fdb24533d0001714015c5b18061866141d0755a6dfb78a90e03a9fa617f41603c4f,
0x12c4a4ad8e03d45000511512b79c1603f0b6350d0c41e0827c71c5f199c18646851400735ce2001f,
0x18858795c71c06f859800004a121fd3f5cd7250d22edb79adc18add84d5e000380e8f4359457e9ff,
0xb25a24a4fd1318000281735ce4344e2001f8287685dcb161a2000d6579fa14529735ce4348007de6,
0x6ee191a95e0018e0ec3763414579fa1444eaedce4341f799c51610d0000f6383b0dc39635801d075,
0x7858165c29ca1946e1417c4f1a4892287086a806e478089d443400a05ce724410899a07dc516059,
0x46e14b3c69b5c70b59b9b4ed47884fa0022648767529b2255e0027e4ac743590d0415e0651571414,
0x688003595eba819badcebb2ed07c23bb9b74ce1518c646e6191a55e00115716d0052ce16059b4619,
0x7329d16856865a2baeeab41ca1d9d96c6a30782c6d1b80885e6c90d000581c9c76c400bb2ed85eee,
0x96cf62ae4891a572d0a028a498a49324c004a92795ab948945001456010d0e67f638800415e1d075,
0x95d322b24028000b19b413cfc19dff6f4413c8b96649d5165449122ae6b84195c8de2f4054993951,
0x4fc58868888445d6f02628282114427bc930004f140fc7fdef5165447d22ae6b8539069754228233,
0x985d6f0930001932d151693e158d6864741d569731cab24291d96a24c9300041101ff2800024c62,
0xa9434172e013056616343a3e49373829724741d69d6885a15aeb6feea1885872a1a1d88874a11,
0x28aa3a6c5a28800188588688874a10175bc9e456c282b505c0191e847d2a61e5651d2454cd2948a2,
0x858ab002a3a6c5a2a40005c13056616343a068ca06281739c9664510c8741d56968aebba9ca1d96a,
0x794672b0009fd8e2000f0401a061ce724321d07568aebba9ca1d8a918858868888405d6f1c61a46f,
0x15a106f05d34800a05ce734510c8340a880724741d67ea52646645407eac16856865bf1c862161c6,
0x7050d000340a8d21d1929f476129d47fc891445446de81a064704f2001fd128539f47586a17ab088,
0x869e71e1923c853a019200267815920027e7f44478c5399194131800010d8647219dc6578001a064,
0x1885857992169e73c9941244e131fa990749f8f2000f214e803c800864727185d845801d08a224d6,
0x15a197906619dc672c00aaeac1e1cb001949904c664009f874359e6c2d0d702198506f19dc664800,
0x634203c992665cb1670b865e61a8d6600742880072c74359e64361919867719cb001fd1285372c5a,
0x5dc46f4272b0009867e7f41603c4f6398d129e4c2c667181f081ce2ac00288ab0ec392b01a0b433,
0x1d86a8549500095280932885c15c5b18061866141d0ab0e4f20583273093000ac63810061bd3c800,
0x40197383208c9528874359b6c2f0d86616190a2000a91e08ca761a1685e6eca20005c18219a8dbb,
0x7c4ab000a29f99a66c740dc3835a7f6388b040196da81c2c3fc35f18605f288000e43a6727f63880,
0xc2d80001b6c2cab0e43ac36191a064859c27cae4b82e3b84ab002619c9f60dc381570d7fe190fc64,
0xa205d806d8abc2c5c15c6186614198749f8390e9f7288001685635a191d1cc9f8290e43a6d30d,
0x148762218d69019091d2654000cc327399c00072c35f717580739cc0cc746dcd6648000c8266cd80,
0xe074648d6866186dc8b1a0647f9f20fe29000390e99286618169b745468191f2858807f9950fc4e,
0xb24301d5ce735c90a62900229990396558e041950027e668370e1929fe1822e6400017656619f837,
0x8144a47dab3c523374d58d63b4e192003159594748d1d9012300219169b745468191f28583e36c80,
0x8a5923e8370e5a34acba040170f9b10b82f739cc6e1911d1af19d1b851f2228894f21aaa96c1e16a,
0x735a81782c6e1a8001af19c667c9c717c2e7307446c8a2261aac0786540016c624fc58654350d8f7,
0x20088742670030d6be19990000dc3968d2b05c3e6a1af656196a00099856359e41d294730800b980,
0x9a8006dc56358741d5cc85d801d85db19ed0404230cc3002646dcd61d07573217099801d85ea4a1a,
0x1a89a9b73587585c76b181799cc330c00c361916868191157ca160fae4b26e31e2e1b1ae00b9c3,
0x866140f8481d2df732de09adc681a6b6c3f05dec6d06ac34a2000c31670b865b71a8d660074730c3,
0x126dc3c8a3b6ca3000350da707ca780bc3d0419730c002e4140599c648a20d43630c5c15d057562b,
0xea7e7f40f11d8e7883b3c80030ca30e03a9f9fd03d8e6343b129e4199c607c20738a3001f27b448,
0xd4369e105754101219628c003c9806b59603c10065cc6ec233c8000ec370e5e2791fd10d8000038,
0x359b41d02973192001ad65810065ce6ec233c8001705716c6018619850ac1d075b7ede28f0b1a8f2,
0x366a91d8d90019cc2f0d86468190c36a000649ad65810066787385d07c236c99c0001704c156d856,
0x650fd0b1b565400c2daf86467b14c39e27017c1005c2e0bd977383c0f42062590654216f856c2889,
0x6c508001a80dc393659279856359e41d075b7c48a52de202dc736db6269f1c59506508c447636400,
0xf831734808220a1d9a8001997d42d6640007dc7665f507995002c37305a35a191d6171da875cc2e,
0x6cc8b862131a425000fd7d62b0010803d996a1f54a4fd0f5a8001ce7341f202c2bd0767d4009a5b8,
0x6b1a8000370e42505c13055a3094006a074359e70f82599a6f0801f738250000f6662b6e031095cd,
0x85c881da8284023176708ac006a173359f60f9ac62427725a8000741d57385c765cc006e12b0ac3e,
0x6a0006241a0f43e65df87a0301c83f9c2c28605d1d888842031d44281e67001ce0a5c969c7510a1a,
0x725a71d57310a1a85c8823282094008a5b31c85d7de670001704c156a22b99e296e0720adf86b03e,
0x5cc005cd0846c895cc00c35966b6190646473616201a8000256a1966b40f04019739cd07c2399c18,
0x34400916402f11e47626948d127e67001ce735f50b8232019f6e43c1a5ef852941d1f50017303d99,
0x8dcd54600042918c56273555c2f11695ce65f2424280047ce65f0f148c9c99d2d3450a8995c2f242,
0x9064b4d57c8fcc60011e4765c46000570c62f11646181966574c51e35543ad0c6002429117c4e257,
0x2251b318002dc216f8564f30a7d889aa4765a88882a1a5b0753460769cba428c6462404b65555cae,
0x65c25000370e5a3344006a0fa0dc396be191c867b16705cdf5080190c27936c3c651f2640c642074,
0x858192018d7f83f318000d4363dcd91893f160253181704c153470d992198a62b1a18906a700f430,
0x6e19705d890b44d7f88036618868721d4787e207124db0008b231d936400c35a8864131a0649c1f2,
0x31df89c58d1c82d0fe187f8d9200c7001896a5b80ad0a00049139fa69c740a5cc420000643008196,
0xe03a66d9a07d08000c70e03a66d9a080c7000c71630b670c7000c66706236dadb081704c7642908,
0x6cc5a176197dc724600069dc91087567e1a85c3f230888011d0027e668740fcd6725ac6dc2846000,
0x8acc70002e07c234630bc35a886429169c92ac7418ac38ad180019c188584622b65a7f2011d061b7,
0xa45a1a1c92ae701d46208e1786876221d22ac0031dcea0508461ad66c170a5c91d1ca1d8a918858,
0x2a518000d6725b70611e0021786876221d2474000a592724621d61a85c881d9d246000c35a886417,
0x864f21a8f2000ab461ad9c2c20a592175c91887586a10220ab0002e08d186591e1d07585d1d1d862,
0xc18d6e1890b43f7fdfe154807e0d91ca1847800659ad06518001ce2ac1307dad2ac0016059c2d92,
0x4d921891e9c2c24285d48c75359b70b41a6343f7fdfe154807e0d91ca182ac008421a2212300019,
0x48dc6174c700053151ff318002ac1503d8e2ac0031cab0e03a4219b669ce080ab000f22acc646017,
0xd1bf348620d0000b42031cc7000581670b79a19158d61a9801d0f2002c272df61885a35a191d472,
0x7ec29c6701d84e1760c828891d08b83c5f1be1331c00319f616856358743d27e03d8d31dce0a81f,
0xe6613c83431cd203d29634fd130250019b668203480073a817348031d9b6681f31c0003d9963595,
0xd0620d000a1dfb1d89300272b0cdbc3619860681908b7c9fe13434001ae26093288a3094ab0ec37,
0x3583400052119ff7fa03200897642769c4b7e0721ce19858db190a2000781da172600024c7435a72,
0x139e82ac0080dfa108ab002fcbf9e0bfc721a21928c0024e6f1d0d6288000643065ca224c341d1df,
0xb1a8c0d2c29c0a228c62175231d4d64542d624ab2248876618200727f9f81383400211434ab0fc52,
0xc3468864c70006248c75359150b589700a37fdfe154807e0d91ca182ac000fc52139e87e06328c00,
0xb0a7031eff36c5d348ab6d8561c5b47e027155a97fc4e2ac00bf2fe36c00174ab48db61d4d634800,
0x7fdfe154807e10abfcdb349b80b4d9766181d07084cab0030d18e164280017c621c6166db0d34800,
0x4ac557f5ff1d04d359f16dc64c3619348000b589135ff7f855201f6764d61d0d2000ab0643065c52,
0x7a8557f68f14834000980d0ab3491eb0a709bc6c358741d5fd48c551c5f80d0000643065d1e000d2,
0x4c150d0581670b6da19158d61a9b41d0756ca110a42706ed3b5ddab5880b51fc7f87648c88b1871,
0x2ade97883f348001484d7ee09224d200197a340f224ab08ddc75c1d2ac0076a8f07455a44ab00118,
0x94573000621cde04b40016059c2ea3866cabfc781d86a36e107f1bbb5c802301bb4ed686ad417cd2,
0x94e24438df0023f37d73908bc37c00530e38fd800017390a445f13895e2550d73000bbb6625b6943,
0xb76dcb6d31001232216c1d61183dd2801d6506d310ad4321e5b5ad8600df5f254966573953150ccf,
0x9e48831c5d74ad16e02304cb6b3acf37c80b10721bec77944b28c000540f65973002171d5337e5d6,
0x70dd25acdf6057b3823f6480095ce65f251908cc2f2266040033ccd890df000a36b01c075979f2c8,
0x28c001383f7e1e81c8c7862792201b749990001c076796e0c76540004cb607ec41ca198605a2229c,
0x33ccd91a232f84b0017c61e4366c0037d81648003e452665ac07195b227904c88175ad28e0f20192,
0x2409112e181ca75b1295c31885f54e98a5f33c4b0008b59ac41c86fb1c4b7b45d48d6c66e5995d8b,
0x24c00b1a8ca393f4b4a324ca25ac74224d67591b749f60881b139ac7c41d09c64659b8320b660192,
0x22c527f92d000557fec713872a16c4200a30021a8607575a13b6c18b7470b7276b11fa1385520285,
0xb45feb3d9c1544e6ae853e5166057050e244b4007d9e81499c000a37e07218e19b445ab3df6a71e8,
0x861fe3588ba70a300093221d24b58128df81ca1970c5a24c00a8dc2169810012da8ca9168645ac8b,
0x8883d802ee2d33e579459b33165894e6000be2ee442ec00394e6950e5001f84ae7cb247214875,
0x138729d6c41748048db91d4d6758c8394e6b2052b0df15ad80648bb240918b695c30cf6214e988a3,
0xb74691c2dc6e6769d6c47e8e5138527c580648bb24091a557d908bc89634510910013f28c557fec7,
0x3992d1344e9f091001f27c45d3e60f6497b3823f4b400601922ed6666e5750ccf88ce600218b2213,
0x1910a7c880135fe24c0004cb6b39966b41f24c1c074a3a8ca91696b1d1d6b6cc82448822dd27f8e5,
0x30d1c9b87ddf81744e48d941d418759880021970c5a51000200d928c000701d655b8c34c7865f7,
0x1816561a86075c3472359d67e1b706055651ff1359965400221d206ca37f988865441682370195,
0x1544eb1da908da80030d622a36d85a6200086a181d70d359d684db7b6c18b7470652dc7e04e7e999,
0x749f231db62d92d244002449365599220a3749fe06d888645a191b76a1f86706f0fdb5650180fc00,
0x714272461683f0d22488b45b6a36ceb3c937fdfa1544378c3f0004d149f124c00202e4a2ae3226e1,
0xb15f2b905ab8e1eb8474226e0759d2510220d00012cfc0fc6217c5ea8ca96045a5ac740701db81d6,
0x96652480430022f5c23a5923cbc2f2bce57965860fc000d0d2261315a83f780dbbff0d31d0a18e19,
0x24691d8b3be59244000fd0e10d8662c4b94d6154a3f90ce112c0060d20432575a15f5c22c12c00,
0xbc16843a3c2fc00964433c176970940008f56e462458262c942fe528d174244006198510e5c5d8c7,
0x9ba189e4f9139a031c9112c922518b2fe5495d565c2485a15f8c22c4384b002f33c12a482f243253,
0x6dc940025495cea5c2485a15f8c22c43891002195114108c1f0a42a749b765ac4a28891a0c91cec3,
0x96443bccf043af2972f027e2631c0023d5b9198262e44964433f8f043a26970ce2fc006526e06067,
0x8c22c4384b000ea3ce552fc0031d8662cbf246f34a920bcaf034a3c2710e94c91001685924634800,
0x1a61db10622e0132504e7a9e819f149e41b74889b0cf9244d72fe403865c9698662d4934a4823d5f,
0x18813b19b26d05506c22a3c4b001c27013fbaaebbb5a2bbaef5b075855332013c7f851479d612c72,
0xa94db18eff1b80012c5a158d6864741d5d968a17202eb7faea145c11b86784123bfc881c4dbb12ae,
0xb6dbc1586f716ae6244e250002506446f0ab7defb7adc250007a04e625c5158d6796dfb72de25000,
0x439138e10c001467225749cf30019462418758ea001d246d894344e7a0c7002178691d48c8817494,
0x3f90e9722627d520008f56d355724691d8b55e5910d2a43a568e1134b400459865552656d5c10e56,
0x548d255e30438438b0e23fa3f9017c9524b2b894001467214995e582c1570017e6098b8fe4210ce1,
0xad54e2b8002516c1d4d6714c73a84e7a063192c4866142e0674f069b15ea22699b0e9b3e53f4312d,
0xaf25e5c8910018262e5994af33c2f2972f027ca58989f000f32b88f56e462b8008b5384ea475463f,
0x4f06fb10b804c917a1b7138ea2440019219a8f144fc89b0cf92459f3f09f2b97b459865548f96527,
0x24400358ea4cdc5bbaea9d2eb2b80019067864940001b252ea47aeb475d2bb56c1d6eebbcd675933,
0x4ec431c0084cae28dfe1444e7a0ae000807f8511b85f24679174947a26813813b106f2b87585d23,
0x4384b001e86dc4e3a8ea001d976c74225cf46c1b192ff36c5f2b86f31c451405180cae002c89a0a3,
0x4cea190948651bb16792241bb0e993e51e324d7759902fe40530e19725a62d4934a4823d5f8c22c,
0x244001586f6d8c704c1b6e5ba068910009812cae200917f86e5a85117e175b075359334f06fb10b8,
0x6ec13659b9068ae001e87952313adc77194b6c1a6fc940005f7a04e65091850741d52377018069bf,
0x245c2158d61d075b7ede250712b81bb4d97b51ea7884e156c1202c404db40a418a3ddc22091001b2,
0xa38592609400062179e22440012c58166ecc2e19baeff1aaea36e11b5ed6245ff13c447884b00051,
0xc7852111d075221a2772ebba8f300059169c5baaebbb5a2bb8754ccc7001ff13c44245b807aca,
0xb129d2008c1d6a3758586c615ba8c9602eb394bbbb6ef430cf50e234380095e51bccccbca25bc10c,
0xa08e54317b3823f4b4002ed0c33ccd88d0c001801bdb9394bb430cf50e2345800866111c08a221b9,
0x4cb60785d3cc564f10e16498716ea3241fbaeed68aeebbc757591685480b128a1c2c7a704f11089
]

private def ch_0_1 : List Nat := [
0x7938714598450ea8e8d1e089a750e002ea07eebbb2ed262eeb1a1513c80b1ec41c138001b89e6c8,
0x4b45f1885e438c73ce141d07568a9dbac71ba8ae77076b18a913c1ea3db4088ae000564f1b604cb6,
0x8646619c699d4277591e114517ad0e000c7852191d46619da29d6eb09eea6f0f3002ff36c9414597,
0x159c5baaebbb5a2bb875438641a215b14807f8519e51e758279d4701cec6a6c4f226c7748230d000,
0x3ec32251b19068856792004b438007fdfa128ae000621ce1d12c005cc342804b0701d2bb0b260f3,
0x9689f0001c0750ebaeea7141503dc76c59718f121145169e8e0841e67d2d002ed68aee1d4ae14597,
0x60d17969520015853a40530008c2313613a000d0450d79698560cd2586314e0005f89f8fd1435ce1,
0x3a64e5480018c7085619861414e14c549255ed8649a48959683a64e4e000349c88c13a360c55863e,
0x3b1709b13a1a553861614e800bcd2a4a2f296ef045e3e55400966543b0ec001255ed8649a4895968,
0x54cd285464865ba1a49f00080a8141548d24e8d2002f1450d7bc25a3c0e19024b2c5530015595257,
0xbadd24381b27c00054b703d290855e65e8e74aea13889baeaca91fdbb56c18844bbaef67cb627d38,
0x715d6748c9176ea396ebbb6eebbd164320f5ece08fcd20012d6b048131a727cd1b0c132255eba91e,
0x250310728e6b04e2500065c511328e6b18925094000d1b0c132d874224ae1444e6b01c0741e65e79,
0x578483491600013054d143800bfde536c6234800bb5a2bb8754cc9f000564f09fbfde736c623480f,
0x3481c0759771db11444c1ce19a385a3f52d6e094001ac57848130d234800a1c74358ae71451075ac,
0x48d52000d6851f1191380013145821475d21d48884d2d001d669c74129fd458002509fbaeea4580f,
0x7c4880701d6e0b6079804592d74a877156b6496666e5734ce6394e6000741d5fd7ec4a779ed1885d,
0x6b1f1395802ed2d896232f0cf90a57390a200143332514b400548d64ccae77df65a86213a136b138,
0x69c3400131a3916138216b1f17481d1bc886e6181a4bb000d1a1ca22d874224202b931459d21396a,
0x262c6a313f43894398564f1df7d8622880f2ed290c44c7c4fd6246f6e0648670a1a4896e5fd0844a,
0x2b851288007d856358741d5fda1dfb11c4a7786248e1a17488a081b085be250000d03b3e8370e4f2,
0x8670933c002ecdbbfd5e074a271c732ec00188a2579e77a05a1161978c72175c62ec000701d3d27c,
0x8d0fd00031083173980036e1cc030133c648548012e1d28870862a6c488a11e84a0822085441c000,
0x192153f4d0451169212c496589197758d648c5290012e4c25b458003b2f34a928556f296cc0bc119,
0x8922b14861310002a4b6c77f7142252d000473f5a567d532dac84a52d002191c8696e92c00141,
0x7f44754da567e6c2d869861175ed86615268fe5c52d7694d170013a592464b91691d17465048f517,
0x7dd606119c29d206ec8661291c0002253176c80464002dc0f399d6085d24b141192152012d9f131,
0xecfa3c90e262c6250bbbaaebbb5a227eeebbd6c1d4564f0ae79c511c06228917346874adaa2d820,
0x1d0a818435980c0ae0001b08a7c660182880013c47b1a8206c2108a7c68c1d04d44b107225000,
0x2500013c47b1a8206c219f1a307413578bb0030a190ae2508083e161a494000a2748ae4ae7c0c4ae,
0xbac561b2ea6f0940011b7581a4ae7c0c4ae0001d0690d0c020c5c1a0009427eebba8bb7f4ae1d214,
0x6c5106a7c2ec001c8677a86927dbcbaeea2b800251ff13c4780c9400051250ae1d07568a17ab123,
0x900e23865c3c8002edfd1d089750bb0004f11ec62ba198605a1908ab0eac8581503c7520193759fe,
0x8613c1a56c07066465db7a96a202c42e0130552b68cec3f1274817c3c8ce36a27570fe930da000bf,
0x3f99f3c813061a62500006c21a1c8922a18a88673f80067d9304cf2001ff7f4511d08922a1386ac8,
0x54fe0007319aa1864683680013c47b18621cea57a8801b6a4225db074279d8bb000942ecda13c47,
0x1a4da001ff7f4511d19846c1b069d2368002edfd224da3f81d0a9dbb1c8019ea5a84622ec004ae76,
0x69a9611c5ea98bb0001d0a8183684f11ec680cf21cc1b085eac5e871b4131d15e46eea192eb70c9f,
0x7f47446dd60681a000f44acfe46dd603c7318c680c6c67105007991368002ecda4acfe054211cc66,
0x85e032201a0030b260942ecae7f474750893681a0680013c47b18ae18873866a519080858ae001ff,
0x1761a7e0881ca016f48028c2173c880001abfde736c5a35a191d0757f44f11c9178e1a7a06a14498,
0xe03a3187006888c2df87d86616a1906800bfde736c5a158d6864741d4f47f5fb074471d9e31786a,
0x22000a2415085a61c0007b5de0e8c6181fd7ecac710471d9c6076c6a8c19a243b64c210d0000d0fb,
0x768b70866b67c6d2dac8c3153388e13b25cbcccebca26bc091000700742a061c43c8601b821201da,
0x439c6baaebbb6ef2468903c2139a6ba0ea0c1480c0c95c04dbc00910001d0a9c41821c87d3e2008c,
0x19c666f6dbb7034280910e43a5ce7509c292b1da1806e20034001fd1104fb1a787c07631851220fa,
0x13c507f5e50e85e5ce7565c716da9b2d81e1d9bb772ea326eb396ecbb615bbd0c5ece08fc1e0030b,
0x78917f5fb1dac6a8c554607011c1e0003a7b6784606ab2aa36ee11148767f080230ab24400281e4,
0x1a1714015c5b866141d0755a6dfc1ede0d2ff36c60184ac711bd0701db6edc0783b0dde406800,
0x782605c15c5b85074b7c87b7a11742dc085f0a2672144541b46c7bc34001fb1d1f94cedcb741e,
0x58094618aa632479216455a3c954d82540094a5c508a589894000e454259920aa244008fe4054070,
0x2440024643908c558094618aa632479216455a3c954d8244001115367e6c2d8703854b24643908c5,
0x282401c1255595b95a464c0a3000e1972552a956920a00019f9b0b61c0e152c9135e5c954aa55a48,
0x495505595b97a545c2f348251bc90fbc23924400384a0338d889af0316f2926f32aa592940026cd7,
0x3c213981cc51d176c95245e11115367ca52d8700d000a82221a09500063530957d09128ca590070,
0x809f68b17b74757eadc244000d2c6a305b4fc4b3ec9f688564f2dd5b075b71fa144544ae7c7a0b7,
0x1c1a5a914e2549b450d045a485415697895000ec3f6f327113bcaf08e23c59095002228749518430,
0x254a3294ec90070bccf0541565615bbca5597af0361708e0950015328df428c006467bb20b61108a,
0x27c7421c5c16e117106c186a424400158574f1c3c49a2260b70856c1d6c6a31fa4fc4b3ec51399d1,
0x742a06091bfcdb2549f6889815add1d68c79edc7e8540780016c60185c425400c509118e1525533,
0x2ff36c344cc741d5fbbada216c616f4340005615de6162172607575034002db07aebbb2edbbc34,
0x7d05f18e1aa788a1761007800bb1a226075750a3001331d07521dfbbada21705b845bd1b061a9091,
0xe81db15c21746e0d0000ecfa0dc39439ddba81e0d0911585728eeb7ec74751f91e09812848195e1,
0x5d55b2440085da2162ebba9dd0543474edb09dc218c6eab854139940629d5344a0007421ec377210,
0x81a8c1a067174b809c293f04f845db70c8a17e9b9ed3f16299244d72fe40a54e123d4822800c4148,
0x9523cbcef0bc8ab0009b35e56954b32a8009cd2b0a891000130542968e7313c8f0003a3e6c55ce8a,
0x97a545c12a8ee56290ae0002a9ecab270d8282401c1505595b97a565c126adcab002b93a6b6300aa,
0x5ee4d244008fe415fcae0014c2ae7c2b89bbc4d7bc0a0901562aa5692d2a2ac00296401c1505595b,
0x3a57b934a2000fc13ca27d0912dc0f39993744ab239398b6355c0a443e3740e32580ae53ab6adce9,
0x2488e241398b6355c0a48dca2a1da35acd00fc3f0000f3982164dd111d0f7d1038c9602b94eadab7,
0xbcd0fbca39bc0430009bbc4aa95af04aa4b26c006467b07ca5000a5280d7280004ac1d0a9c328800,
0x11c704fc4b10c910fc3f002a1a8c681c0004fc4b530a5280709015b5755055a419798c5c09b95043,
0x54270a48f70c8a1b8700031419443002eabaeecbb714bbc8fa2ac43ec541be15288b703ce608593,
0x1604ba64981d0ea128001296c1d478752dbb70431c1dda2ac40e8541bc3f289e103c21111930fc00,
0xbaeec688a3260751c1731bc3f0003a151e71c000a281309db63a84b1bc0077413056666ddb60e81d,
0xd000bfcdb12a178406b175e8b14541ac0016c60184952b2c50768b1504a0005615d3cb743f12aea,
0x2c52b1c41501da2c70001dd770ac0746c7086f0021768a10162ebba9dd054341b2c52b05418eae,
0x688221085079fc7f8411443f4cc741d4871ac341705b12a111b8701b2a48703abb173bac6fba81a,
0x1da1487e191d08718e111b21c162ec078155cddd0e6ea7ceeb13a0d078001bec3ba839bae0e07800,
0x10e349c6070739e44a0001503d730ddb0146eb65eea070d20fc001a06786434002c5a306819c78,
0xbaaeb6c1f7c36641ce1914a791691e06e1e74889078009c0411444a1ac1d3cc6e001c14346387c6b,
0x31ed03ce140a5da1d01e0001d0a9da4347485070001b07dd0a1b80007885c2c349e05b27c980fc6e,
0x7081d09e9d74c741280033f0b435c50743f0001e21080c2c349e05b27c3f1b841146ebba9bc12870,
0x540f5cc6e33f0b6c10d1441c65c4a00082210857746e0003f20884216c5a31dd1a0782621f16063,
0x346c3146eb08089bb5d2bb81b856792004b23c0003d736c051bace665eed06eee74a1c2248a0004a,
0x202ee8541b001f7c34931ce1e47a792241b7481b00051bad1ebb6ee8704b226797481b12c000e5b0,
0x10c681e09887da216063bae0e0e7127ce0413874ab01b000cfc2c3419098b16782288f06eeb12eed,
0x166ecc2e78b2aeb208842151e83a1f0f43c0e4637b1f31b01e0001e1585712aea06c8221085b168c,
0x87aee9d2ebc35b007800158d6c1c4a00082216c5a3068262ca15c5b479330f0747b21c1b04300058,
0x1ac800f000439c61c86387b121d2070f000ba81e10c34b167816c98a391e0f20322702c0f0512a1c,
0x21c6f84434000349e05b2603c1685635a196f0741c9c687c1509c80764340003c5cc3f715bc07470,
0xf1c207427771d31d01a000d61b0878443c00034208842146e876c5a301518c681e09815c5b4cc74,
0x6c0009411048b5b2c1a0d436b32cd36effc030106c1e0d0581670b9e2c6208842146e1e21f05463,
0x198ac7183f0005c15c60864ac199c60f000a869a1d834000822169a0940017468847020780084702,
0x9e1a054291f1da0fc000d07e1e83c8405e8687c0fc6418ccf46dc66f4740542909dda0d00085869,
0x434436f04a1a7028420f1f43f002188587c1280009c286c6d08607c10c00864cf850666f0741d5c6,
0x8407d0f0008584a1f45ec0a100d0000943f0f03405dc6198638584a1f45ec0a100940016c620fc64,
0x168640d0660f05e1a49f2b2eb0fe201d21322ec40ec39aa1f61204e81c340007c1f61a0fc00c0a0f,
0x3ee7ca8028768b71295a66cec9509e275848be485251612c00c31795ea4892584596558996f12800,
0x919791ac00898cd5ba388d0be1a0002e8100482e0bd8e63dbe0ecfa0de94aa2b2635ed1304e2d820,
0x248901791c000571653119b950e83ae5791ee7b986f000b71a15c5959b950e93a257b9ccdb9a5d,
0xb1aa36f5c40ec19462e0b11f8638fb0e8552d60bb86e3b946ba206f1a0901c18462a555bd7889c4b,
0x9222f459491bc00b8055b8455001bd6f82f1ac00b6c28b72c97b4530ea0b154002b220884c34f84b,
0x764211c8002e810048170b98e6358f7683b3e8b6080532deabacaa0b253e1295a66e543b1842789d,
0x14cb7aaeb2b253e1cce461cee66e4d5955a3a6269556f0d000950ec6109e276488bd1652473001cf,
0xbae1786ade5a87b12ee21aedbb71ed3ec350e03a154722e810048170b86f6398d63ddaa783b3e8b6,
0x3e84c2d82011c532dc21acac8a82831cc4a66d5a12c00260348641b33e141985e27c741d569b7c3f,
0x918ff4410f2fa36224000482e63c6f0004714e83a242115400256c12e8100482e0bd8e6358f7683b,
0x3564f948b052a582440025c962297c5fa54918e823c008fe4252c8a00070c317d52d7953ce090a52,
0x23c913a4e824c95ace3f3357c95c310014b53e52254004410f8d893002545f0f18fe5652d7953ce0,
0x2249058868244c423ceb24e4125468000b703c217406fb1aa33f03b0c42063993644b51a15c22562,
0xa202307d080b9d02d41cb1aa33f03b0659364468239351c184950f13be56904d5380959614a0c400,
0x65d57c035c5c546360d04876b1831002151d96abba21882741e93ebacc37b4fb0e03a12c2815431,
0x5e2270d0000d05c500571821906e142b066178741d569b7c6bb7adbb7031202c4a803b0dc390c020,
0x2489152f4dc89594349711a44a398d0be2240090e4a54489002757b6941a000866161904b0016f,
0x1248923d7d3f243ad565525710d25a8f51a224007dac93587524400152072257d61243955650d08f,
0x258002259b59c89002543a257b9d12b9a599192f24c00c314b538892240086a131d48f0008b5ea0b,
0xb8ae3856e524d872248e4d55c0d2553a0969725a4bcaf52a46906e652ee7944890011a44a398d0be,
0x1a000224932d55a66cb66359a03c890029ea7c7e25c0006c3c190960006927eeb2445323c8b82ee1,
0xe89114c5482ee1126e2b8e15b956a224992696934cd681ec33f0b78eae640ae88f2e95716595d9b,
0x2270d7b44824c000d43a7d853150491be0773c720eed322ed480889002e009c2825c8b1a0fb0d438,
0x8874a40d622419064000406f280004e20b1d09b0030d7b439a50481d13825c005a4c835a14192c1,
0x76a0d2e81205c6f2dd6a634472d82080ea01cd873b99bae565568e90d2550600014c5426ca073c72,
0x23eeb1ec973ec350e03a061be0bc240c1d2060001a093065f67e0911693e3583b3e82a060741d472,
0x888638547c1f6171705716c1b850ac17887a88240c1d1060000c45b4fc622603f12c6625ad51a49f,
0x8847521c6e1fc6ba8828091d0080001f03fa8857181332b0871b8240c1d106400096ea0608221085,
0x668190001816059c2c1b208842145e06420088781fe1a06000886a118c17a782200057181332b297,
0x8f868691f84b09082160200a8001e07f86825002b08843b18ead0900088a1518c20000350e03a,
0x13a87abc3b1000013c40a1d9a05e6da80331000082e0a13c310002085c7e0800020885080241602f,
0x11c005165449122ae2b95710653a379750150a4e8cd514c93790447002c316831102880c9c7b2417,
0x10a02c5c472713e454ca47d874a92751ebd2a10741a3e1880011c9e47d27ae522ad9018f15c5959b,
0xb5062000745a4400e4f9b12ae05cb87642b18868abe8e31c2d188001044e6860010868000fc141ef,
0x13f188431a074100720e417b1062000d6851c0190680006235ac04543375817b11d10ec48b4e00,
0x4055c8d072001459512448ab8ae55c595068dd019397e922492d07200068764741bc000a427a1429,
0x126021058d0a46f1c8d6759150b429000745a69b2a53e32c722751f5f12a49e5649122982ba93572,
0xa4401d0d685068454640cc2875ac005ec40ec48aa029000393e6c4ab8172e2c63f0361404f7bc42,
0x30a348f0a10a4000a87b0bf0b12c661a49f25eebba8205a829092ad1883b1d60583048080001f862,
0xa8009224539c620030c2294b5f645100000a55c595048bd9b526548a121426570a800899098e900,
0xa20490c8fe0a8002e81005dc70cc32b29daa204114444669ef640f70a8904d840570341898462a55,
0x48900ad87e00254965843d6481e0008f4a451654ae1221cc00b0c311693e359690aa870ec5013def,
0x13d9e63cca2252a49c7e272bd95903485229407e00254965213d65791ae7b98890014549d13ae63a,
0x27240ae54e24c0047590040980006239d324de539014a5094e8aa5040c930008e59d9b244003f036,
0x8e500234005716566c9b000939565629c9c27a3a400c28d63c2915c8bc9300184485229206224d32,
0x23492588918d4893708d0008d95078484d495c8d001874a8932349b0d255612483d4e7250d437234,
0x2e08e5889171d8e8b635950ca5ca59a9cad51a5724800126c90cc3276ae0b86e2b8ee51fa0310498,
0x330c99e63c41328981e17c61d2a26d2724d849565697978270731cc00920623d4e74c89424c00,
0x922b9ae0f65395c9022f4c9499165b550470017c61c9b49eb948a55979780d23d568a4926562c893,
0x8e5002240095089484d495c73000755a48d800fc0d84f24873b269d31d3e11eca24e5447d844889e,
0x99269118e8c2b9a3cba09bba657234001cd8726d2a0d25648489970f591a4930489000dc35235,
0x80c680004211cd68506845541192e010c33758ba04017638363de0380317b86e3b948d1cc8924443,
0x4017358ed638de3de551c1840a8000a8f91087e10e03b1a20104ba0413e634f70a42a0005011451,
0xa02a0c4f910a000d84f63c10758a91d53f10e170a800b86e2b8e15b947361c9126c2a4fe212a620,
0x9142a0009311e5447ca96112227a48ae0f6571658bd4996d51552439097a4ca4011c000cc3276ae0,
0x3587585ec9124313e442800fc11c9d4fd1f2a58726d475e0348f532568dd9259b3d93595a4a61154,
0x22eebba8687be940a96a85d331d4200002a5a4d64ce14b0c643e6204fc430a8000a9c7714172e13e,
0x214870bea71feb11304d83a021142f0016a4f6150a80025ad51782508084c2c4b1986923c9f25c7b,
0x611284d65690513470959614a0a4000a55c8bc8a8fd494dc958a1420a40005c2b1bc4300215c2c84,
0x16e5ca268bd5c11c000cc326feca768ba04041b818db84f7b8ee51cd7c4a829240f94d870a2040,
0x6fc1011c0012429a24f9109a6099da0b1bfb28ba04041634f711e35589001c23a61113952564a829,
0x4a84c1c08e5888a2f62e8d9721300061255958b42c5139355c8e2264016e8d04c00105b04360b18e,
0x1319011042a202c00289109a6099da0b1bfb28ba040de638f713254965224854f95e5d4242c0017c,
0x188406113595656904b144d1c25663528290002c0cc326feca768ba040de106e063ae13dee3b9473,
0x330c9bf3b4100b00010ec411c490a42c240f94da890cc321e1bfb2a884a810378444a18e64cf7,
0x3e4423e2011015a4d19b8c2549654942d224855998c400004a24654965215654f95e4142d3b8c040,
0x4894f1c25d589675bd6e8d847001324d23c5709b8c25447d715c984a0e655f8e79084300049a25a4,
0xb202c10031414f9108fc0d2afb1201c5c172e0720800010c4761c9126c700d184954340025496584,
0x16c6006e14178741d569b7ede0a82f1d882bba218830b12e741e93e25c661a2eb7beeaa52dcb6c29,
0xb12afb207a05c410ad816359a32c428051f5f1274aa5648924936605715b5c2380a4000805c50057,
0xa9050a43b4fac4a6c170a400126e1122e0ab6c41e8178058110833a242a001057c8fc0d83b142ad,
0x7620b0b86429198f90a9057c8360ed9aabc410a4000fc961782b0005c5005b1801b866e317866,
0xb80330c9bfb2817146c4ac466215440b000414360ed9a0a885ac60e1402c0030b865f219841abc2a,
0xb6c2c0e4428060212452416b1b20362142a634106fc300cddc0a800c0f050bc000b049b8448a260d,
0x85307b8c5e1d169b7ede0bc2a1d8825a829c2def7b468060000a9ef7b83b1420e7b485c2c2a002dc,
0x340eb4af6bdef8be41abeafbbf6ffc0301078182e41105016064201f07d202e40ac5c15c5b1801b,
0x11050160641e0020981851140457b01b002ffc0301068000040200c040140601c080240a02c0c,
0xbf41b0001704c1509db66d05609c000e03a8220b13c44788200008706c3a822ebba81e74c6e09c1b,
0x8311045dd760270a400beefd080008685e17e10b07020681b8586508209baeea09ddd0441672afb,
0x7701d06c00826ebba8290a811059ca1ec7f8402417429002c5775d817415841dc1ec1dc442a002ff,
0xf02b001d87701d0a8007eeebba9dd763110541d770290001b0a4350e03a07a08baeea775d805661,
0xba9ddc44150a8220002c0e43a8382c000298343e0b000082ff0682b868251ec228405d088001785f,
0x1641b088110581e0cc20bfc1a0ae1a0947b092101741b001cabaaeb838397ee0d0f833000220b2eb,
0xa885e03c00b0c71a881c4219d0d00004416079d5a9c3b0ce0e08050069ef17b0283c220021768858,
0x85621bb022b14aca5c350e9dda7829ba8201feeb06a0d14c54281f06f43b0a03403c21639d007302,
0xb14201845d06a10c0813002ec68a15180290001b0e43a83822002088344906c0006c5c15c5b18061,
0x6fea78841005c481fd8e0f6b117b0283c0f002170ac58868251ec248405d06400774130542a06711,
0x7741504c008561d18c100000f08829baeea04c110581ec45d7770200b428bfc1a0645c15c5b18061,
0xbe41820483218771e40fbe8dbbfc10bb013baaeb0542c044160783303c00822090e815003110442a,
0x731ca0d83e0f45a0b8260cac916ec6232910c1bb1b46cac4100000100803010080300d03af6bdef8,
0x350e9fb05c00b146785a1eb88561b2e1c0b04b830676b0708e04afc1b10813000110581eafa93,
0xc1306c1e1bbb2ebba9d874ee00a2e17717308439afe0b110190001504017a18135cc39835fb0f813,
0xc1c1b1b46c0be187bab1c20423e59fa0cf829b0e51c1000302c130606c00b146785a1eb88561b302,
0x7dda064000641105016042bea4dcc728363dd3e1582e08c32baa0cbac8cbb2ed68a12bbd4016d69,
0xbaaebbb2ed68a12bbd4016d69c1ec606c8c1b46c0bea21ac30154889e8fa3f55306c000aa8968c1d,
0xd4380e81eaf9fda90122d44f1105316856064b706dd80741cb245bb188ca44517b06d1b2a204000,
0x5dfdbac4f112ea762e004e15858581946a7881700060b885fb861a0c48c04c0036eff06813040fb,
0x6c00835fb0f81a002ebba9d8b80195cc2a728190003b0dc39a501385865791e615819000350e03a,
0x1c4e56e0b637c1f95e51390cc90a262f012000e33823f07c0007c2e08db26ec6547a161344618deb,
0x6415a181a0e4f95cc1b769ccb80122d41d072e1b269db88491393e15a16810655a427462776edbf,
0x732ea0b823baf160545805e161946a6c80500060b885fb861ab80d905c0005ec51845d85c581653d,
0x100501807020090280b0300d03af6bdef8be4185b48120c861dc7903c84040290481105016079ca,
0xbe2f90608120c0f21005be820bfe158586501c00c581519616b8817b86e075dda0b8060000100803,
0x868581947b8405dbaeea0243a07813762e002400b16b00584f772c70c80900001008040340ebdaf7,
0x2800300001008040200c0340ebdaf7be2f90608120c861dc7903c84016fa08029bfc071805f85c25,
0xbe2f90608120c861dc79016fa01c60b885f85c25868581ee1017409056e1b80350e81e836a176053,
0x1dc7903c84016fa082ff01c6017e1a1ee101740900ec501816004000040200c040200c0340ebdaf7,
0x1008040200c0340ebdaf7be2f90608120c86
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 961 66 0x1dd3dd290000000000000000000000000000000000000000000000daad480006ab52000000d480000ab52000000d4800000052000000003ffd05945040112000007f5580000e000007fd580201b00003f7d204601e80002fff4c07780000017081a040003ffc10818843ffc003dfe7ffdc000001500003d0003ffdfffc07f0000003fffff9d0000001fffc07f0000003fffbf9d00000017c8efdcfffc000850d1895bea00000100081c3aa6e000511189ca680000804001a8e978000000000083abfe00800001aa21180020f93e6e103980000791b03686980020003b23180001f80f83c7e587980002f91b032069e6010003bb3180001f85c8b8004440000042060a26bd80000900a081007e044003afeffb8006404feeefff80393fdef1c3807f393fdef1c3a57fffff
      ((Nat.shiftLeft 1 51, 0) :: (Nat.shiftLeft 1 49, 0) :: F_all) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0xdc3853e9800035535500f6990001004979968200d560534310f550a60006057604a970029576696,
0x244969b10dc38044121043f65d4d5646e03c195c58908e9a0029704c14a618d0816e0c40fa6644,
0xa618d1b42006975a78006e1c40fe9d000370e59da70008d95e5969706c18a655e000110501657a9b,
0x814f5d41aa60006c69a1046d65e9a000350d95e04e9e04012a65600bd5e0015c0fa9c53e9d9ce72,
0x738771cc7873c58a6e980d4365781503d4d53e9d11d5e00244968370e012a6a739ca97a618d04c6d,
0x5c674195d06b286a0e85a7c006e1c4a744169e9e000240c02f6269a00290a4693a5296154569d1da,
0x6973a80005ba820658d6267208a735c67419466741aca1a83a16a0000379a267a5d7f9c82108a73,
0xa88005355c03c3ba82456b9b19a04199d97a5d7f1946d08971a8400a8063748569d2739ca9763420,
0xa86a211ea053c13056979c8299ce74741d2a1863a156e5c6821968365ea10000fa82a0001ae6c43f,
0x741d220867746191c6a60003b11d5ca94005354f11ea4000130569760e7220e7397a7419dd2a8c00,
0x60c512088370ea1002a3a900fa96a618863865d219a7475e732167262ea3001705b819636729ce74,
0x15c04416581775848308d7fa9c00194666b2a60025a04412a86a36b9b1a8a681054d99d966c00f,
0x58674199d074a8618e85a0ea669c47aa000a75b8711c20de6810667a9aa70401253416585600baa7,
0x582720de829ce74741d2a186319e85a7e83211ac74471a7c000401205ea405016a5d609ca820ba73,
0xa0aa6a0ea0002a10daa7aa25fa7d5ca96a30f6a0542a4a68130557f5801ba7c000441405a9789983,
0x5c28218683745a7208475fea608971a8000a96a3a82a404c15a5e720a6739d1d074a8618e855b971,
0x6218dcf1726c6b26b1004e6daa7002a2a7436a8c00a801405a979ca739d1d074a8618c67a156e,
0x188635cdd273e9a0645c1a2636b21f142a80017119aa6a78366b9b1106a8002a75c466a9a9e13aa7,
0xaa03b0de26aa400aa083211c270c3613db1a99b014481699d617aa80017f08a6aa9d4e062a81785f,
0x5b9710baa90006218dac73c5caa000a82a3aa54d5700f0d83b6ba6899e9760ea8a800005016a5d83,
0xab000aa29e19c5c73eab00059155d2aa800a7ea00401205d4d52014058365ddb8711c210483a9aa8,
0x441496a975fc36089b871161106a6ab4000401205d4f520140d9776e1c47084120ea6aad605842e,
0xabe07828c7abc00316042f9f727d18819f8380927baaf0020c81e0a288a2001e77a4df4adeaab800,
0x575612c819a68a590e6341851abc3665c718861f152af001b8708ce235d56148a7787187eae2d0b5,
0x75eafabc006c64510456a999665ccf1b5a719dd7abeb1001ae6e036ac000a5d835fc270a1310894f,
0x6c596146ad002ad53cb1ac436711c297c4116aa65769aabc6218e5d75c8a23585ab40069da619ccf,
0xac80020c84709c30d84f6c5b0a9851205a675c63ac4000580f53eaf002ac60ead20c84709c30d84f,
0x16c5674ab1002a3ac26899e9709c28abeacab583ac6b2acc416c5c40daad002a869eb300067171cf,
0x6e1c4106b5002b45ce82a0e85a19d51f47e74dc2978621784f0524e9458322ab50002d0a18dad000,
0x85e6a07d7fad400044146042752155066b80004c13621adc000401205d48ad800ad4100481752036,
0xae4009eab5a9aabaa2b30da7b9f67e7366c176b6ad173a6ab7ae25e8747e98a3e76054229bf1166b,
0x9386518971a9c00755cea1a6c176859add8a0c8aa09bf6f9731341853aba002a6aa16e5c42307d7f,
0x6e1c4aac41aac00ae6a7a9c0004c14864651896e5c41fae8006057f60c229aaa7ae87e7084f70c8a,
0xf54b54440af000ae5819ca739d1d074a8618e855ba83a0ab9002ab0dab6a9ea0a9c00056afaec00,
0x5c42eaf800af16e5cc6218c320cdd273e1b1a0416d84210e17af400a0a9a0ba83a16867547d1f9c9,
0x18650ae400acabaa9eb904017ad94f0dabeaf6979ca739d1d074a8618e855ba83a0aa7002a6aa16e,
0x9443e1719f9b5689ae6aaf800a082fa0d82a1672a1a7374274af400a5d779c883212739d1d274467,
0x9c8639cdd29d2be0016e5cc6218c320cdad86c4d1294eafc00af56e5cc6218c5e0cdd886c7d141c9,
0xb961196a6976bd22960002bea2e9faf800a9e6eafaac7087aaf800ae47a1eebea9abf0bc2e60971,
0x7003faf400a5eb99c828aca735ce74a082f74286a1683acc3e0f61852c420fdc0ae400a2d608d2ad,
0x7605dafc00104506d84210dba85c659748aafdce7605db00001f47e73651176bf002b30f9ab109b6,
0xf5c9afc00acabdaf1730c833afc63749cf98c68105b61084385ebc002c07022e0f0429708aafdce,
0xafa7a582b9aaeac7087a58000ae6bc1e87bafc6619dd7205d51f5c974e7b9f2b900250185d89447d,
0xad6ab0007a1edc270c4fa99c1205d77586319c61751a75c27e9ea7d9eeab0001004817ad94f0d814,
0xa8000a5d8d082ac002a6aa2b31227b98a7d9f9d47348d1765eadeb8aa000aaeada82ab002abacaa7,
0xaa036af6a8002a09eab45ce82ab2729ce74741d2a186319e85a0ea669e7b9f67e75081a6aa80dabd,
0x19c6178ea70018162c14aa000acaa79eab45ce82a6aa8a0e85a19d0756741fa7397a7205181a9c00,
0xa99ac69c489ee629f67e750812369a979e30447196a210f5e3002aba82a71e87baa2729ce74749d1,
0xa60006058dab0135cd4f06aa700269582a7a2e9f9eab4ab573a0aac9ca739d1d074a8618c67a1683,
0x31eb5000c5305fa7dcac2f9e9810b4acc002d4b679ead0022187c54aac006c5c40d9c40029857036,
0x7e9f72b0ab399e8814b4af4005857e1a08d73ab9002adace07828c7ae00096996294cfab6b381e0a,
0x7e8ac2ade83f80081d1c3120a2d9e6250fe7f0fe002bd81ca2470c42d4b6798943f9fcaf800314c1,
0x20e2f70c36145963f800a62b409d735954f0801f2c989ad436335c2ae6b833e1869abe370fe314c1,
0x401205d7753c14a6000aaab1765daa6d039d1313f81005d4f3f800a9e729cea3ac0ce710413f884,
0x13c50572480f6b90001e8d66390c1c169d5ad5cf1ac6c5b21d9c8509cda2ad400a48821b1d8ad400,
0xa6183052b563c867786faf880a49d71ac70ae56b9ce72ad40073c6bae6739c96a5b29aaf800689a4,
0x90c130d8209224457441b0000a618397e4304c140d8209224457441ae4003f8731d2767685915675,
0x1a46a171d76a88d1b5d89748ab0400a2e8da3e90a46b515c58ae473aaa9bb001005d4fb00008e25f,
0xe5ba1cdd26e2749ce725d9790501ea92c1002bbad94fa603605073a5eb174a729d273a8dc220dcf,
0xa0c65a09745d433b14000501ea92c40017d5e48a9c9d19ce74b0c00178616a2c200057162c10ec37,
0x9cc619d1e0b18000ec370e5ba1ceaaac5b811c49b0ac3b129796e729ce74749d019c63a19a76a685,
0x4817b06c5aeeb653e980d8141ce97aaab178e72594330a97d5f88ab19c220c8d761ce176c1002c3,
0x7a4f724dfe7e8c6b240083205316c8000cc325ff80d22b1c0070883235ce1729e6b1a21b6c500010,
0x381d2745a2171ce4cec983146330c9b1e0d81cab47cb97f9ef400e0001425060d3a51f7ee0b4b10a,
0x8e1654c506184280602a5354e2a4110cd7eb14d20d854521b06b5ab2a1302047033d7f5c5ee1b4df,
0x8615b152cc002c5236ca22a5d1c260aac54145abb2c008f58f1c088976ca0022c64488b140060e97,
0xb2c00186cb875ce172cb001c3b348120d7e7863d18470746611a01b59ecd0029a9845d185dfb3400,
0x7f2cf001a76b1a21b6ce001e077c5c69dac1b6cc0015c0d9b0b3051b3482a6acb7817077c6d171ac,
0x2cf508c1315fb7e92c2aded7a1f22d90b409007d6cf0020c81ca23d4f3310c7428b6965e6400ab,
0x288c431cb67f1ed2aed1002ab1461885c54aac00699cd14488aae5d1c2d100142304c57edfa24ed0,
0x2acae7f2d30025d6b48a2225c6f4cfae0e2b20f582606312d2000d20d9b0b46ab1c1adb3cf7b4207,
0x18533422d17088d5f8a5992656c2d21c23d4c6b833d2d69ad3508c17eecc00207288c431d0a2d9e6,
0xb4d31304c5ae1fa244ac2adf07a10bb4400b308420a3e6c1c19948d9917eb30006269ab31ce73d06,
0x2953359ed3ae0c1314917e8ac2adf07a10b3800097dc2185d84cc8d5f9d62941c1c26159c5169a5c,
0x78ce004c1453d5da9cb10602007cb2b2ece172ccb44366c2cd1461869a5c1505e4c617551d17606e,
0x21c86752d10005915663689a4142cd0023c90c59b300016861762cb002aaac6b0a8dc40dcce106bb,
0x20abaacad40003b0dc396ead2002bb60c130501eb305a186cb754827385c86470b363e7881d1897d,
0x2194f976d41546fb5460171d5761ce20ad1002cd689a40685013e2d6d15c0fad50023c16acb755e2,
0x816b5767213e73692d6000821eec190d8304c140814f6481ab5400380731d2d2aeed160d8f04c14,
0xb55cf1a66c1745c75c87b581005ec1ad94f1f036051840cd889aa6b6f9bd0fad50025f90d8304c14,
0x374db79e4c000e539df739c00315177e9f72b0e57a4db42604b60000f84a53ad7002aa1cc749da75,
0xb81005eb6a6283640363347b931a31805c73a4c002d7729cc33c4221e4c531b66f5e033ad839e0a,
0xb6400042b6a614f0d81468d841805c0d1d87386f1ea5d7088621d90b6000b54761dc792258e63e82,
0xb64145cadb0005f179d8b68001805c761ce1786f9b9669766d9a8869ade08e99f680660884d15215,
0x9b96867e6d9aa6bb70006aa500f47a6f03f86c6f746610bd8e219cc102201906977edc0025f60d8f,
0x4d83b74001d8771e6dab701704d83b7000b6c10ada98b614f0d814610330d2d7b7060171d87386f,
0xb6addb6c10adad853c360525261034b5ede6a83d0fdbc930001805c761ce1bc809759021ade00017,
0x20a830dd36ccc799fe356e1000791d2aab8000b6acbb6edb000771ceaab7c00aee4cb72aa1cc74,
0x755d3741074bc86731be10220195dfb8896378e17b9ec3f6e3002e13a8e87e8d43f4d37a5f04dee2,
0xd8cd53e98b60a9051840cc34b5ee3182deaa876b71d5b60006aa500f47a6f0ce0fce798e1b1dadc,
0x1bd697445c9047a61c8621dd375069b6400b6016abc350e03aad9ba8eed95cad8002db2a810ad835,
0x2d9367f1e62badc000c1315fab6c000580fabc350e03aad9486bdbb0741c14d8507a435b61b1d821,
0x86e208a8a51bc65745d877d2f21d071a58774edc258b72e9ed7b9ec25096002b83f6db81ca231cc4,
0x2d93629115799f94a0a4000697588773187152201345171554b70a5b70000e03a6bdbb1e85315155,
0x296b8258001eadc5a5df73464219d67305488051550a5ae091292db2acac7c1e84dede0020728a0c,
0xb8c008c232216de002412594f864b12c86f745d89d9079d6736904f68ade6cdb221ccf144455f157,
0x921ba0c531354f2c6de145b2551c5296b8b8e0731cc4828b64d9e62b8947f09600120306db7ec95,
0x67d9e0fae40025f60cd20d8142981e90d6d1da720a192a081f25860171d875662739691bd04a1054,
0xfe7e949cd1d9d31a5d688087101cc258001746f5a21b9aae4181aa0f43e0fdbcb900073a6e9b66b,
0x8803fb6000b6acbb627ab6496042b60d43653e98051840cc34b91d176060941aa1e83d0fa7b6f27d,
0x1dad86d9be3383f21ce7881e0101ca33ed98291b45e047e9093f1e9b540036cdd79ed90004210dba,
0xd2d517e7c73a7b171c76f5a310ad5001cd171a36a83eb55d31da520fe256dc42b540041069b55d4,
0xb9800170698662018851781a49da739d6e6001d37545fb94000d4363365f0429853c7c1ec1461033,
0x2165e718601366271800296b8b9c0017e7c17a629ec547143a33d4f718b1b99ce5a47b2157c296b8,
0x11b45dfa3f1e9426063d6052609a7b8b67ccae7c1f24b89a001cd5a47b6c83a33d4f2c6e75557c,
0x69098000548804d714cf1461d6902461c877809846d17269fa3d8980020731cee82a0c2d8987b898,
0x41284a0ee67185d17069905d4214980e03a6ec5414e202600053cb12622d8ac87782699a1b710845,
0x2e0fc82dfa309c6000be301f726800b56b697d833481429a6707a435b5341d8899c82864a8207ee5,
0x150531f07b7197f0856b1805c73898000a607aad90d6d1d821b9569410698809a8291b8110979de9,
0x1c76f442718000580fabc35ad9485fc1c0856c6e8002601629c0fabc350e03aad9486e9bb6bca5,
0x9c8289ce62b3453260005b16aa69c7001ba60d8404ab60b5770d43698c7cb35c60f83f6ddbb109ba,
0x350e03aad9af1f18f618250856c6e8009e89816857185d51d882aa9cf9d85c9d5ba0501e98dc7,
0x172d52087bb95d5224881685f5c96f048205f6e6001baaed4f0418f1f089b46aa71e769ca759ced5,
0x5adce172e6002e6ba1ce73c5f1d88974ee6000821eee5754892205a17c605c96f048205f6e80005d,
0x6be251f07b059868ec2117d6b7385c93000052e615d04a124c0d4380eab66bc7c1ed8f61a3b0845f,
0x172d50598f61010ad8340cc350d99098ecd71887b5c3f621b79aa6bb340015d04a124c0d4380eab6,
0x740892205a2025d75c658e25bb043825800b347c225cf1745cb541105977b3400b9476aa9cf9b05d,
0x9c8189cc98939cb68c6f13e51930000d43851c98002d225815b749600096262e6932cd2087bb95d5,
0xe2bb612cd53d72042cd000110cd771ea5172c4f141aa5543db340005c155c984044335dd6d1fc7a,
0xe952548005c8100494f262cd000809325d1becd1fc8975c6596c38aed77a60115ca4c001d61965b,
0x94443104ce39e2019690a44fda52933f400b88de385ee7b0fd3f4009c8189cd4868c36b54000d438,
0x13949930009746fb34a904416611770c8331fe8ca3952b556d2a810ad836335a36aad70f5be731bc,
0x68ecd002e5755d0219071685f1812f9da959d64c3f41705572610110c8335496d9c8189cda268c36,
0x80ee6000bc5013d82611322e2001fe330c6815fc2f0ab7c4bc001aa8783fb54009d8869d5cc9cc54,
0x26d367aee90020a8120b286e8001f426d36b8a792e678b99fe330c6816e6001404f61181944320c6,
0x404f894ca1000cc31a05ba00048d2aba6eaba20a82cb9278a17c9fa2ac9e001404f6597e144ba800,
0x34854aa9d1731ca4d05d33dce5a5ee41cdf279f426d36b88b9ba1fe7fd404f5448360695ca148600,
0xaa9d1705341746f9cc435a67567c9e9dd07b989e0003668daab56d70f5bc510005254733840b56cd,
0x5dc320cc7fa2eda5c0594164c5b5049c8185114951cce102d534854731ca22ccf641ee286cd37c7a,
0x3f2530010a435e794c004691b81d1b00112459f7930001fe8bb68a10009e1dc73749d01609e00184,
0x7391bb5db36d1ae106d7000363361633ed593253b5c003e4fa7a5f342ad50025382a0445d097e9e9,
0xb980016857756e20009e1545640e745c1647546d18c64410a15dc774c47375d7622e7277a4e9cc83,
0x1cd6d15456591d81905d8f5ce202eb001771cedf5d97009eea0005f286da5dc841cdce5d85c09ed7,
0x5c06017055b7dd8599ce6106f9a8269b8339b56d9ac186819f1359e53854b5c000ac27615820c833,
0x1dc73b7eb15d964754291916127800b9aea1fed77545b158607409e1cc276116d0cc9e00058baed7,
0x191de75c8bba8000ec370e556b98002a41154a5a5dc36b7e5f8589e0e6d7000784c875b889ea2d77,
0x225bc105a5109a06f86a201d1bb400154561b5da191dd22e4693c360f95cbb0001dc73b7dd25906d,
0x9d83f9d5959ceef001999184d0fc4c231bcbb80076a5c190627748b77a460d95c0f83d73283a098e,
0xbc00082a0c38cc981cc900117481fa7ec95bc000a415ea4692578005ae1c9c8180d94dbb8627665b,
0xbc08c225debc0006f0ce0fce7694429cc4372a759827622dd193d07325173aaf07ead9352047a4da,
0x7ec95002d982a0445cda7e9e9350da0008c225debc4009c8290614dbb836a643e0f41b5a6130c18e,
0x5601b84c426edca338e72560a36cdd38ed979891354947f9fc464e47dc95001173a9f77e8da2fc95,
0x6495000781d6ea611772941d254380ea2525400bb2ed416ef1ad5e19062bc16d0694dbb836a643e,
0xe04153d5d064da000172a015b5ee6256dd97c771cc369224374a979d27209e73ac2a30e04153559,
0x9b26b9a8dd858150580f621500c4dd00010048178d57b0802f52cdd000771ce4374a979d2729ceb0,
0x390006a06b6783c52c2c0956938c001dc73b7dd26706475c8b7786d6a04712ea26e4350f8846ddcf,
0x2188061e130025b8941603d5c870e3188e4a8c1d0b562b64006148cbc59471682a0ea30002c07162,
0x670551ad6d5a42184c0019062391625401d0f050716f184c55159dd8fc8b84c005b42184c6a745d6,
0x2f4e681df8840a328c004bc868fd07af60a81e0c2d4e67e21028ef00019b766739da7566c0003e13,
0xa0dc566c6418963bc49abc1d1b8e0aab4b62d4bd79a072b894311fc84c00b8eb3ab6e30020a830b5,
0x866a0899b64a6b190249b5635426e268b17390728ebd84c0084e16414551ad6d5a6720a02264a82,
0x3902f1bd7b22c8c75af00001305625b6400b64142995c8701e87a136a1051546b5b59e5a6720a03c,
0x5ec8b231d684c001886d66d5f9caf10025b894640594dbc06239162a8c2da8c006a1aa1ad9e0f14b,
0x340370e4dd6bdbb0d4cd0fad984c1004aa30514d07962bc5a86a8551bc6b57d9e9c83c66d501902f,
0x65187ae2f30015f1dedf8d57007af2002345e8550801f57d639c86666d5f00010ad94f0d6a30003b,
0x74a165c1039d0cf0781d0721e988510faf3560421299e1a86987dd807c8c652f3002729cdb923084,
0xbd4008f9dd41c8b7322c21587af60a81cb62d4c4798ae2adfc77400154568faf4000774c473b7eb1,
0x9c8b166c64775051ad699aae733dbb0f99e7143c9ae6d9b9cf7388941e61af46f81e0c974ee219b9,
0x1ac8c57a5d18aed002f2bcef55c15c1543e0f5bc2322d0601a5b6f20001e0741c26992a0a83bd16d,
0xa0e722c59b190627765d4146b22c8c5a5d6b8e0a81cb62d4c4798ae2adfc77400572ec0f83dbb5bc,
0x7608c2118857400bc9dd1dc737486d9748b75c661a29073e91a49dd0015fbb41e0749a64af4a096d,
0xa4a93a515d000774c473b7eb1858cf5755c0fc3e98e620695d0001e8d61eab49a1060a576b35a46a,
0x1104400268106696ce9022e9175c68a49cf774000d436336bb53e1c776689a690a455d768551ae96,
0xa58000601a5b5dd000771cedf921d277644191d722e5d6cc62a0e8265193074835c2af0e853661b7,
0x22c8c8f647758541bdbc66451664008715cbb8625c0551ac6f5981b77592a0820a0e1e6cc5123261,
0x76f46496da081f664b1a0e1c6cc8b8f5051aeb85a599002966659277455bb170a5800a081fa0db3,
0x801f9d6835b5b36ca7222c8633e73642b86541c5a4511a86b87444002446bc640e8cfaed4fa581e,
0x441d53ddd156ec5c15d0001429a67a8d5d968a5111990e268aed4f9a5da41455775d96492f9da82,
0x921ae6cc1114273a0e72a09946281d20d7003d4b0c41b621990015d0d4380e9af57400aee985dd84,
0x7d8e63d0d87e4d80029645d184660731e0a2d5e743d0e8490e001f77e8be3f1e92d0b5812960025a,
0x22c53e1c20dcf1a91b362355ec19360000741c651809881908e631461f12958438fa7a4b4372c8,
0x75c8b974623d012a8d7b0582e584f4001990d436336bb5597033cd8046355842d0b02661587210f4,
0x1d50f002a3aee9b0cc6458426531800f08420dc343c000b42c8e5851908460021089614380096c64,
0x43a13aeeea5c10e000100481796a35261760da729cd0f75475ac037aeec078d0f0010f0dc39ac0dd,
0x7a4b4370b581604398ca7e0d800117462077f4ee3f20c7a4dc5580096a355d8350da5f1d5d541284,
0x328000d43697c7584ebb59216ba86433d7075c1d0708b98985778d8210a809dcf6015846d56a58fa,
0xa5c8b21075779cf601b346c418904a660cf328dc7a4fa3f2967f518328002d0b5810dc000be329f8,
0x989851348a778623983b0e5a83d000368756ccf4104e6000a805495592e65c0640741c09dd798985,
0x6baa90e0d800104a10d8920ca3d0dd368e622dd71a064578ca0003b0dc3997cdd1d4dd0001d07239,
0x75c8d70836ada5a044da09c955c0d80010f43811294ca7547597e978e0360ee729a64836a7309ea2,
0x374781d6e236000a5e729ceb00dc38aecfe78cdd000d81e2979ca73ac1c40dc38aeec078d04a1064,
0x636739c8e600290912910e2b5aecf4002699a2a1ac03a14e739c98b20dcf6dc68119983980036057,
0xdc39ac273124479c98d62c1e20d5c73c351a1983980039835aeec078ce6002483d26939a6807ab0,
0x20dd773c683f80004012a8e350dec4ac0fc001d51d4e604012a8e5a8d4370d41eac2a4398003983b,
0x3f000749039d0d804c1499ce61e0fe3f2a89ca73ac0370e268aee69b00e6000123f25a0d4fc0008d,
0x20dce625b69b26a9ad61000350e03a96a44ac19618c67a0e825d16f1941d6626212956002bbb01e3,
0xa1a85558fc0ec370e6b011d6104012b12c35e6729ce747646319da66a2831c6825d156002a58bc1e,
0x9ca859ce869d1d062c00a962f07ab420d8d62672086735ce74a09d07668618e8569a8362c0075475,
0xa09745bd6a196b4661731180f0854c5a8000ec370e65fac04911d8b0d6446599819c705d282ab283,
0x699a8a0c71a09745580062cfc0d4380ea4465ab018c675aa749ce72636ac0796f62c0074286a1683,
0xa0d75a098b00013051561e18b04012a8e5a0ec370e435ac2c411ec35e6729ce74741d9a186319e85,
0x96996046835aa8209d6f374000ec378999900010048172625a3f29f0d8390a29e124476a5a76a070,
0xe9af398001dd311cedfac4e6558dd1e075754dd000dda5e74741d9a1a6918c67a158b664fc0d43a,
0x638860c000bb8fc3f000bbd72558001886574d722186b6cd6606d501304f695a1668433f0000d438,
0xfa1c534e3189dc3908c6141d0b5620c000aed7761011075dd535561ad5e3f29906d665a4620c1dc,
0xabc370e65b6ec3e534e418865bc030001dc39162231850b4e4000300ec370e6e696ed96bdbb0580f,
0x28c0004012a8e5a0ec370e5bb0f94d07962bc5d36a8861c97b58c1f390000c01004817969770d816,
0x6bdbb1accd0f95c0796d879699c8280859b57d920709a28cb2540500f1c567886189dc3f000af4a3,
0x2495c0f83d0fe2d6f08c24800b9c9a33e2baf4a381ca2248c42d9ed2b8ab7f0920003b340370e61c,
0x144a31355c1515618a197707221e471c8005ca151c9560022d6f08c28c000d8cd8721e1c86b58d69,
0x140416bccfb9d691ac6c69030001976cdb21bc8c1466128c001ca445783f1046bb3872002699a1af,
0x3985b41c56415d04be760c27504c1429a67390fcaed4f775920801f2c96d9ca7324a5a65472070a3,
0xbb84c1bd95668436844f6cc8b231d6248001dd311cedfac5d240e74328720001311044000dd755db,
0x5c06b0f455599dd06d5025400ada5a044a51c8e6576bb25584075725c06b1555e599dd1901b53550,
0x336bb1ca981dc73b7eb17490f9d030000951dc73b7eb1438111c8720015d5dd842a2d72541d87214,
0x1c80004817a8c14059771dd311cedfac5d240e7436044000784c875b883016104a1213110920d436,
0x5c2af0e03a14db76604328c00ac2a20e04156495000721dd311cedfac5d240e7436092000e660ebb,
0xb6cac7a4b4b22063d4b4000771cedf90e48ac5d2078209d0959ce72aa0833f9cf1a06a7608a9186d,
0x2d08963c1cb9d6955c6b1a851874b4001d11b06f5a21b06c516f04ab79ce41cb481e0c3b8b4000c5,
0x9c8769cd9265682a0db233c51b9d691ac6a8746a002aa7663a915341da692c5929a02007daf33c42,
0x4be769d46a63c8691a2c8b46f150ca1dab9b58641ae4773c8511000649b3a0a83328000701e5b643,
0x74ab0ac65a8d5039d035362c4110001125f0da5a044a52481329a6728ce6aed4f8f105156e0774b4,
0x8f81d062ba63d5c560662183e109d76f8851a80015c58412841103b0ded297c774c473b7c1004817,
0x1b06f5a175acc6a001d8874821adcf2480063d5c2183e0f65d6f07120abe1c40076e347687678c74,
0x363365f8be29168cf1a905156e0754764c2c0aaa699da689d47107a3598c1c0749aab45182892,
0x9a1af33c511c58f21a5d1bc65af9d7200710001e0701d26aad90c5ab893024a0a1b06f5a175acc71,
0x706b6bdb21046b000cf146e75a46b1b21d1ac0063c86975b38b44e1044d9115618892000f492269,
0x5b97107c6a00105156e01aeaa740761ac004be769d4711dae27565f775920801f2c96d9ca7365492,
0x16ddb8d1da1d86778eba1d01d8f8300006a968a51addb76a3c1d85a78c748f81d63eba2186697462,
0x140601c080240a02c0c0340ea1e88a268aa2e8da3c30110dd39ad2aeedda6072050a699d4f1a859,
0x73a9a9762e1721d1c05185c44001e28fad49a6a018c670b41d8657d19487219d4110000040200c04,
0x236b7aae605704ab9e1833c6a001d51dad11107378ea79c8189ce625ce741282007de0186cb2088a,
0xb288d1b0002686b81ca2310b52d9e62b8ab7f06b000c5b6cdc2b0ab7a06b00131b188a9762c8b870,
0x7446c420826269a1c57d5f8882362f978d20d85c555cd14621b3ed081e0c3b86c000a51ac71002c5,
0x5cec69ccb21c674625e074082185d1248009723c41857186d1a9e722c4189cd739d02007cb2749d0,
0x1a86a001d23fa74aa22f9c8369cce07105725643080a30001ead18d9c8b1248571624324800b45e3,
0x5811044000794cc74ac46c248a3162d178ea79c8b1062735ce740801f2c9e074061744826269a,
0xac9ce71c1d1a17d75c87110001dc73ac44474a741b05790c1e5c06db6a5d22892002d1a9e739c86c,
0x8617314c48a09b4a0c8a699d11786a0014faec6a24a3c16857186cbb89e21123e1d88278c1a062d4,
0x23672aa0a30006319d722480007ab4636729ce74749d0a1a851a82162483209d1185e0904671a800,
0x20c8d2d174170679259d10c536d4b4000701b5d65bc8a19db4674532d0002499d7805314a746d673,
0x748fe9d2a89ce7228c0028c612d1d07468622a856d0536ad9da0c6319e825bca3002749ce72aa2ac,
0x6d46a00084229ce6d05c14dab6768318e825bcd8001d29d2739caa8ab08373c5c5d16f1b4b4000a3,
0x9d2739caa820cfe7385c175727606d22a5d110001a8a375686a14b4362cb760921759d7385314881,
0xb2c84229ce6da6c1726b5bd749a86d61dc70a86a000440d4380e8e61dc73ac6b01a857162437481e,
0x28cd842a0a508dc3c8eb83a04264dd001fe801294b1f63700079de92e12b7a8d800112479f828c00,
0xaa053235b50a8001c1a918e9c14db53748f3ddee7d0b84e8e4518f2835fe47cdd0020c8394239000,
0xa8008a15a2d0a703d085381f1a9330a8706a4631b69c741d114d30210dd7002a001745d4670aa9c,
0x6258db0c219c8a5269739ce74741301c4bd2e60a810c50a800344350a81ead2c38c41c14dab88450,
0x41455b7ee025844000440ecd00dc39b4a5f1dd311cc5a41857186b0124470a9618bea54cc8307ab4,
0xa6aab268007817026ada2d0001ec8a73a5d1a06d5c56e07c9a0003b0ded297c73169b85846a00059,
0x9aa6c1c04d9aeab6f4b4000b4186cb1f07b2289a619ce9766a9b05c1c26b71dbe6fc180884d5cd5c,
0x5cc1f2d25f780bd7605d73a92268001ec8a73a9a8b85d1a2ab2f400186cb1f07b2298973a9a9762e,
0x9553b469f18108e425e92d0001ceb126857161d290c1e5c06db6a5d2289a001e3a42912681ead262,
0xa2509413bcf195a092c11a806044ad28425e82f4007b8b6289f4509413bcb07ee013012b4a20b,
0x445fa3ecad7b5fb2d942288b0000bd2d9ed3ecff4a0b081d1a475fd2c00050941805f92c1117f0b0,
0x2f51830142504f18060d4a13b7c41a002072891a2d9fd7b4ff300007edfa5091a81cbd000b0301f7,
0xac81a060b3625ce9a12f97a1971e6a9b0681b66b751b76d88734a2e1345169e1d2d0972c08e490f6,
0x1a800068761dee2b4a3caec1a0006a53ebb26a5c8f0cf1690615c61b2ee278a3eb507c1ed309a5e3,
0x7f1ed2acb0002db314ab2b1ed7c8b6401027cdf5276048191f26800b4e07288f7470c42d9fc7b4ab
]

private def ch_1_1 : List Nat := [
0x1a8714206d26a1a33c545506a0007b2298973dcdb325c42058418cf5ccb226ad381ca23dcc7310b6,
0x53ebb8b0b12c09a15c615cdd107cb21a81a0024319e9077e91a489a0010615de3a4291a498973dcd,
0x19e90a4692624215cc712e8b77b1ed2ac6a0001a1e5331d07d1fab1aa1918be5e07ab4348360ec5c,
0x1f86a0009a9047a1f9ce2680041857186cb4cc741fab4636729cdb86e4d213dab14e635541c9085c,
0x8b81d22a3e9342121d8d2d00090c9a9b05c9ae411f9b714e2e229e1790632c0001a89a1705d905d8,
0x1ed899a8b473dcd1b4639764a2286a0026c1a26b6d8b41d2b46342108a1885c542d0006dc5315155,
0x3bb4a5f8c47318453ad18d746181ec21624b40005640e741a83bb4873635b89ca731a8001a87c,
0x2d00017461268c00007c1ed899a8b015c612f6b271c280865c8608a14e2e2f4006764a14c8a8b8bd,
0x189e46a67e9ee7d1a80016c5f86de41967e6a67d9ecb40006a2d05b16a431a8002d0bd301d176074,
0xaa0bd0021b18972171ce5a48520021aa0b40027a0786a1d8771e6d2929bbb8853148b4754581921b,
0x1f07b791867385e930211716c40d1b94cbb812064290d30de67e8fb2d000b69d8175ce5988520021,
0x1cdb811e281f47cb2cc0001341d8771e5d5b4a5c929bbb88584106429c0f14c5293548294b40c4bd,
0x9aa6c1726b6d9b7150536fc8a9724a6e8211a24d21d8d0816f5d0623d0001f47e644dd0003bb4a5f,
0x929ba29c0f18903521742950446e4c94c972ee048190a434c3799fa3ecbb00057186cb1f07b619ce,
0xb685d5c97073966084bd1eaa81ce4a2486675cfc0007c1ed868edce9a85e9b05c9adb714dbf22a5c,
0x440aa8ca381a0d4380e86a300dd2c05a17c605c81a000b43d0fc1f07b61a6a2c0202ecb0001d8,
0x6a5d807c845edce2951b932532c000a955c8704bac9b9210b4000e66bdbb5703e2c00017c605c86a,
0x6d05c14d726764f188b40003b0dc3967216190a703cb01dd311cdd77488b40cb40d5ae12447b094e,
0x1f77ecbf2ec000d4380e8e61dc73749ae9d2739c8b4762da17570599ce09483630b400084231ce,
0x244c04491c956093ee544260f4349c7d491002567f10a34de830000932532ed2d2ec0081e0c3b8bf,
0x46e5d93e1c04cd20d9646cdb4140411361d6b94d9ce725d8a506e23600b32fcf145cef2ecfab54f9,
0x628910005c46e5e8748506e23272d5932532700025ce281a053d49c001311cc84749ce40e741b45c,
0x91971e28f8cf1906275e5d93c135dca5992656cdb414041a0c4da094d061dd2cd03271ce21480,
0x5985c06c006cdcc0d83e5709c000b4aed7017ada230911dc897898e18a829768304db35de6599091,
0x7c2422d5b8c85106c002309ca0e825e98e64a64225dd9954f535b404c3f1304d96d4b93c1b18972,
0x974a82781b00091156df39abb06dd8b685d1bdce59a6e9aa6d9ad9f6804d536147743615184648ca,
0x501609970156df1bd8467da07744d53a141504c0001b2a41105016549771dc73b7dd25c06db688c,
0x1bd7078825084646324d2009c002bb5c055b7c6f67da01354d851dd151846481f0915bb785124400,
0x6e44c0001b1fca17605d739669b87a9aa6d9ac4c244380e89c1cedf5c0250858c06c006ec53149a0,
0x1cedf7499c85903054a703c4c1fc8473ab246d7224547296d594e4c24400298b024400762c211c4b,
0x695bb134910000f085505a431270000d491399bb1fca114dd8175ce599a19ba6a9b66b244001dd31,
0x1fd44520a82781b001d516104a101b0ec370e49105016b981b00091a955c8715812c5c27216156df,
0x7f1fa458910024c94c91000784c875b881b16c5617c601a8a90441405952b9970b7d845dddd0cc32,
0x749041908a2125d40e4f738291511b85ccf244fab54f97ccf64290d7f1164491c83c9c000913dcf6,
0x15ee2b2de32088a96d657397f060329b05c9aa6b6fdbe1344153ace1289e0025f5917018de3b6862,
0x359ef7a90930000319117f9ff7dd00488e9964bb000f73d8b0319fe7fd1e2d0007f1fd478b00009c,
0x2d0a3ab90a4260aba142370b4000d20d9ee520df2a0b428cbb302792e678816c72ec002f1007c8ab,
0x13cb40008a2117f9aa6b6fc3f1054e69ece6b2731286d9d5ab749d09dccf421302edbd1f57eb0ca8,
0x6b4c0001d19d06d9ced11f9c37084f0d9ad524542ec009b05c2d1d19d0689cd717586d235ac70dc2,
0x3a6093d400318c47f9ff4012295e0350cab801ef4b0b97a6084e0c6002288c43f3d0000d94913854,
0x4491e47e113d8002f1fe2e6e82f00028cc63d4b9ba2047f90a26d007acf5000bc401f22adfd7e8c8,
0x3d9003dca3318f56fe6b9b66f3e6712e6707f5fa322078249f2e400815efb1cab3e4007d10a26cbc,
0xbc7b8f737eaeb250a828bc001b48c436318001f4f434836301485246d2a04e151d06ad3033dee,
0x741303183f1054e129ab6b4cf264a323cf77b8f623c002f08f34aae8a10a82942370ccba20e26499,
0xcc322d08f5c470302313d03f1047d539ad3804a23c002ec8a211cf8d9089a8b95f97d380a89ce74,
0x46c222a0cf14491710fab55257d88f00154860542a0002288493ab22640041857185e396d6533818,
0x4c473ac5819c89e4cc8f97d645c03618de318a43749041903340e743f9d79cc9970c4f7048173d7f,
0x1e4743764374a74256739c98104ca60a82a001ae6c6a20e09553419254002a411050165499960c77,
0x56af1ee5d0e9ce21dbb170545ae4d1a0950001329a670681a0003833abb8f0736041399c1a25400,
0x2549e1dd311cc8a211d293e5d73868150150a49c85c3a0a4008f0720847b5fc9e00095604738f072,
0x39c42325ab508e83a9fa7ecad1b00073a6c9adbe6fc53135e353565060950025f8e03618c620a9d8,
0x84954ccdd1b0350e25b6b8639cdd29d09c001e31b2d196d659d0ce061d0535300fc486d1bf33699,
0x75c2900272271d81e474375d19d273b46b00e09c0009c1c9831f07b08586270001dc73228845fe6a,
0x8c686fe6021c230005f1782915c9c604731d07260ecbb89e21ec15abc7618c62ac9ce975ba1a087,
0xabc380ea5b6ec5314823b2c6a5c8bd19a4d08c001f07b8ed8673457186e29a8259b05c5bc765b26b,
0xa857185d19d273b46b00e02a0025f8e0920d82a0a800b2dd85c05d0856627000604731d07260c15,
0x9a82160c73228952200097d708e23b2489e0d8151f089221b43686a0002ab2c9c1a82a000791d0dd,
0x220794cc7437472228845fc210886c5b8350e03a091b489853861ab0604f1395106000b88762097f,
0x1c2178605208c001c88a2117f0856578c350e9b48605306c0006c4423c1a6642908e720a86a16857,
0xb8a628e4762097f73a6a0866c60e6b1cc8a6fde314c23000791d01b1ed7f0842260d65229e39743a,
0x904659a821088291f81b6d0da1601b00262738549b05d85e6b0e9bf78eab1602c90c290005a15c23,
0x78e410e03a235ae8604a14db513800748da9d1b19cc2a0002397e38278361dc7322884acab19757f,
0x1b0be31df781d17208007fa80a060a45df74f2047e9354e52649dea1b000465137dc6a0002a16067,
0x208903e8882b8af249f87e48f4759381ccb248002f9137f892001f87e54523c007a1f042c880006a,
0x19eb2269d7748810b1039d27324a307044f138003443a54a182945485c2259c6274da94127b9f67f,
0x75dd21888140dd36a5e44127b4c67d9fc823e9e9220b52b9f3208008f13113a8c1f47ea3a4117066,
0xa8001e474ac44e29c0fabc212614c3443a5fca5118821c82a20c679042a0007d1fa411706619d67,
0x724217066ac9d62049213800ac2d10e0460025f8e0360a9850702c5200f8f1521dc7390eb1161e3,
0x1187d1f88260c4e4c41b0000fabc21260385fc1c96e421706659dd61888174c820016578c3854a26,
0x26c1705d9ad6c1a24d21e5d6fc621d9e4b882a0027209c2806c2a16857186cb1e474745039d273,
0x1101a6641b604731d07260c1503eaf260380e81c0762696dbb6145414c7b1f17f9a82a739cd17c1a,
0x118000a8e66be1c562651704a991ce93576200460007f285a812c3e89d470702a000561816b06c00,
0xaca1c0d5ae11da818a3f9002d118006ec4607a1e14c4d872c26a05c760625a48c0964054089141c5,
0x995828e662230846d1b373eb214c501761d138000ec370e59c858640540f118771cdd71308b1fc84,
0x6ce82a0c4e001d8175ce5a4836298c090720004e1fdd86085d0b1ce5a4830918a138005da640701d,
0x230e6aee3e075765e01307e228b23d0d885871ce17072000771cc4e04c1e1c87f231799901d99594,
0x6081c0b1765a47a0918a1c800079692087a6298c09082000e6aee3e0757807c248f58c214820007f,
0x1e81d5dd7a07c82000380eac26a5bb15092002bb8b1cb8f82b0b6301404f87882000727605d73882,
0x39abb8f81d5e97704c1f88a3d0d880871ce17013002da7605d738807527e21a7d9ec92aec828fa3d,
0xb239611850540f1fc8c6523f39a8218abb542830ec370e44b6c8e304c001184e788641c8821fc8c,
0x6bd94872650fa8217264a0dce714897497d2001e75e39190150001b75458a1013156df5ad6d0782d,
0x2da761a81743e5a5af0782a0740015415b69d81746f739679ba6a9b66b679a11341b0007f230e6,
0x8b2bb329840da6507e1c9905c5f1ce2141b0003b0dc3906e3e03c210747f230156be3f1b43e6a015,
0x746f8f8215a41e0b185054008fd6722e6a084229ad92680241359e152328a851074001fc8c39994,
0x6ec1c14e4286c7a195877588b03c006118503eaf0709806c0075662162840541bb69d8175ce9ba6d,
0x2b1157a20e43045001d1692769ce750a80014445555572946b0740003c21abd690d4380e85d5224a,
0x2da027b4ab1140045d207ec72001364ddf51ac004f53e7f84e001ee7d0b61180029117b6d207dcab,
0x2b2067c09d1180083207288f331cc42da027b4ab24800a429120800115233e07283207288f331cc4,
0x276a5675a5273a4c82115a2118a4b6cef3c4ab2b2597a12a4b86b114002392311892b6cc53c4ab,
0xa85d73dcd5a534090718cd5515232115d0118ae4a9f203c0024adb305202adfb7c8934b9f713846,
0x648b12c83607c1d0a85d5a4715f22222c0f0028ca380f971920e8cf07d4f8725e2c4b2348361e81d,
0x688b2b7071075cd552cd1140039abb53e19871922c4b21bc360a84f075b20a80003ce6aed4f8725c,
0x9cc461c5550746f864380e8536ec1d002619084f0747a115ca14c1d000ba2ddee7b1ed250460014f,
0x21089920901d07400871a50e03a14dbb11800348360741d0021986c380e8536ec450012f9da75,
0xb946903c0007c4eaed4f979a42c87a13edc6884e000380e9bb15053556200706990ae51e88661c4e,
0xe61c6ec538781e0b18503c0006ca60780f4142a1146f7452f9da759cc460d81d5a44e6508b219d6,
0x41c5617c6003c7f230e66521c0d83b6ce22aed4f13c1c610b1064b2874a61c45d5a40f0000f0ec37,
0x55d8175ce20dc170c50054001fc8c2117d6523f621ce072e707c6d1b821174cfaada8054000545b,
0x9cc158e46475c8b65282a0c1b1fc846c2b20d4368700f001d86145d0b0245a41b000a607a6314c4d,
0x1fe2204c0008ee21d4130001a1e1321d6e204e7209c2803c774c473b7eb17566216104a11d240e74,
0x1dc73b7c8a212b173a6c170135d9811fc13000270a25d8e62d600621966a08a6b6fc4d04daa0a436,
0x25e59824d93b91d83a584401c001f695cd73b655068001c8f82b5f77e93c0540004d7760c7f04c00,
0x1605b7541d0005640dd87545d4106473a3d1e88b201cb9758270c416f0bf45d203bcf1054903e81a,
0x33c5dbac64739698f66e1ea6a22e6d72e6b0721e678511044d6f01c000d20d84f521552cc1c07000,
0x1284d6a59e33cd20d9482ccbf45cef0541a3e815001845dd830cc324c8750756d1545697237761d5,
0x5d981591d80ac2c4c8751741d755ce5a56d98d041926e1ea6a0910375e6d22e6b72d941404170dbc,
0x614771cedf0b2b15901a06c58075e31d413001731606490dd71d48b6501a0001c1dd311cedfac582,
0x78c571625f90dd23f8369d1489cc1954c4f70c992288418a22ac87d7940f00013b6acb054270a184,
0x240a02c0c0340ea1e88a268a0c2660627a03c1105016b995204c791d078b82b160583ad1659c827,
0x23796c8a0fe2e054000edc27244704c00aeeb65943678eb294057044000040200c040140601c08,
0x330c9711b56867e6a9ac1a0008277e9206400749d119c61780180007b04433055e3ac85794011,
0x81cf0068003953c7f01f001e97ccdb070001a86c394ec7de0745c1b0001a8621a10862529710981a,
0x9ba5275e6d0fc8106a7a9ee7c9f67f06c903e8883541c33d268603285c433599f07df823df9475cb,
0xa48ce0fce7735c01b5ad06ce1379ee7b1ed2501a002e13a0ea7e8d33508806c00065e3ac86719904,
0x709c912011afc5c061039d2739c9820bc1a97237109e367c57189e4044004c41a4185778d7320a5b,
0xb094e0b4117607b229b6739889b26a9ac13001330441100098b068c1f47ea3813a8ebbad8a90d8cd,
0x444c1ec8a6d9ce9b26b9a9870d01304c001e0751fca1b89a80f83d6f018002d21dc73ac5b811c49,
0x68002317ba082f52c4b6a05f189d58fe84a0c1a5f477225c5068000b4335341a00018b48771ceb1,
0x6c00b69aa1805c7619e1bc3c52c250c5680680004c1ab06d21dc13000781d6e206ada6a03e0f5bc,
0x5341a1fc8c5ee820bd4b0f14a0857606c5f181aa04c007568419283714895f5d70b4808feb21bd6c,
0x6800736e51a41a001d68808b101cc058000ec370e65b51c1316505156dfb8096895bb1d4160fae2,
0x611321d47f284340cee2b91d8745071812f9da956aa750f83d945bc1e83f0581a9f8869f4fd9ee7a,
0x68daa0f83d6f03f058771cdd20580097237610420d0336861b17465058160005941455b7ee025a98,
0x9cdc37043c141a106c00a328e2086475c8b72e83a09940ce6310450061b96f0420f99e06c0015860,
0x190340ce3d5c48022c2872c1c104408801600224109a1678500f9bc070001dc7320dd29d01b5da72,
0x23177974771cc847497dac5ce1b433172626a83e05800b6816755d8a105d73a9206e98972376107a,
0x1701c749a378058af01c0006d1b9aa0fa9d989be0d04210e17070005dec11dc1b00075b881d0587f,
0x7dc66f5b8338919309738a048190d428e9799fa3ec210003ea743fb61b707c001dc7322ab1975ce,
0x3ec23001d207d03719bd46db8338919309738a048190d428e9799fa3ec1f000764c1607486940d1b,
0x21b95041a41f4d0230f83f6e1b71081f001c66f5a46e1033391b2464c38a048190d428e9799fa,
0x21c1f0001c97237611e433e690d0339f05f17863189ce9761b1705107c878f5901a27a68e7b7181c,
0x8b8420f0876923d1a01f0005107c3e0fdb710a6b6926a1a1888f48707c00719bd6926b1a26a8f588,
0x7b1f01c16857186e2738769b05c07de38dd6522833620159a9bd9ac1500073971840d03307dc0,
0x9e971192a65b8400bd5107c001deb17605d7381920de3708589481c0f83d0fdbc0640067ac21081c,
0x1805c201ce0540006637611e40d27e9f41f6a86017066761ce67a3d070850f1c3064000f83d9edbc,
0xd01e538150009804ea3aeeb606c363368ca3815b6acb064738dd84790349f8869f65d07c656aa3d,
0x1308a1fd7d5ec200640011015052a30ec370e6d21dc73ac5b81304712484229ce6da6c9ae6a61d88,
0xad8140581600077ac41906ea3aeeb605016064000dc39130132287f5f57b0801b000350e03a262b6,
0x6bc7f2844c6a0561804768c1b000180f9a85345f18ada079d523240a117b226827168306000a8ebb,
0x22dd59346406c000641b0d4380e8e6ad9bb1fca114c4c6a05611da506400058370e413671bb05018,
0x1582f755d81905d7387a2019375086058000d4380e8e6ad99c6eca114c526a14911c340b9a565056,
0x9b9689b66a9ac1900047135a5060000647306c160dc3904d9c6ec14061af1fca16a04712c4d69550,
0x6c8c5f57b226827168306c00b69d81746f7399e5a26e9aa6d9ac1b0007f285aa1805c761ce6786f,
0x2820a7fae94a81900013a8ebbad81a05013000370e4136ec140614d0781906c5f181aa04c0075684,
0x4d81a831153ca108012106400481fb3089f8341a000197dd14455fb83901431e90640030a0d5009f,
0x149490d02e6499429c8b7b9c82e086aa9d0745344105d1bc19739671e8226281300107065233e1f4,
0xb881d04c13000030200c03c360eeb60580005905156df04cd10d4380e8e6262b66ec7f050a634018,
0x2441800001008030100501807020090280b0300d03a87a2289a28309980f2a81004817058784c875,
0x26d0a7f9eb4001a00065189a90640015c584124b949a87486414d039d1d78627329e726288173d1b,
0x7eca030a0d0740028c1a5081c3089f8341c001f77ed3f4b0e47a53807000308c38341b0020c828f2,
0x61735d4a70664b675061c1ee6a4b81b5d2745d042130071243ddf44281d50943832104fc1c00200,
0x741082113006db6074a3068d85050a82c1a000f7074f23ae0c2c14224dfb074007fdfe4781d0007e,
0xd02e072c306a9c0657516018191d723418000536d48d061735d4a70664b418707b9a92e06d749d1,
0xa28309980f2a8100481705813110151e5331d2b10441429aa3340370e6d26e13111c49b08d10d549,
0x1d2b104414a8c376e047062c11f47e7240100001008030100501807020090280b0300d03a87a2289,
0x40200c040140601c080240a02c0c0340ea1e88a268a0c26603caa0401205c1604c4405479
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 818 66 0x1964dd290000000000000000000000000000000000000000000000000d480000ab5200002ad480000ab5200000014800000052000000003fc3044410420010000076800021bcc00007dc10405b200002ffc10003e400003ffc300200000001000002440037fc00840003bfc000d6e0ab5c0000005081abcc003ffffffffefc000003fffda7e0000003f7fffffc000003fffd87680000017890838bf7c00080d1a00001380000200080800bfe000811b10a0190000005124a19fb8000010000001abfe00080120a38698002c402c26547180000000002367180028000032180001f8040086a5e69000000000027a61a6000000093180001f8000b04980000000000108249a00000002100080670e434fe00fff800e404beeefff80393fde71c3807f393fdef1c3a57fffff
      ((0, Nat.shiftLeft 1 51) :: (Nat.shiftLeft 1 49, 0) :: F_all) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x6fc3b0e82f5ad6f6a8339ec000e42a0b9a39e8001d87865679001ce93c511603b0adbf0e42e68e78,
0x9ec005f81460c549e9bf0ec3a88a7c0021d9ee1f9e03b0adbe6e06e9ec0010c5c13983734141627a,
0x9f0006027b0942386a7b001719ec5b1345973dcd720779f04360c145f0589e9bf6f03a09e4b6d867,
0x5be7e0e280001cd1705b87dce0ec2b6f9b81ba7f0005e875aa1627e0002d0bdbf9f4000956f5a432,
0x527c5c67f17a1d1468087c5ca043a0bd6f5a67e0ce7b001bf0e42a5bd696a033a04000edbf0e42e,
0x1344e61249144787386e1ad8e638000ec3a8696d109835fc145ac3369c4d13a1fa00009ec4260d7f,
0xde1f93c5b209cf190676598e0003d0c5a713c4d735aa15680002806fdb80f439871a7868141097f,
0x9218e0961a5b4420d97f6fdb80f5a71344e61051738821ac6964d8e0018e8616c10843602806fdb6,
0x6fe830001f08824872800f9b6a05cf16c4968682000641946765a810002508e1a9ec009ec1f08824,
0x108436027ba0971a0d6fa12856fdbe0aa7a6e04f1b9ce638000dc2f6b28500054155cda10000e43a,
0x842a86678000350f569a08009ee1a091716fa200a9b81ba7810c5260e7a064475ce780018e05983,
0x5cc4c7345e61047146860842369e87002196a82ea18006fe7810983050195cc4c7345e61051a09a8,
0x6a5bc171cf19c7d1dd86a2000a1e7b868240f1718822210c5260e7a064475ce870004260c1406682,
0xa240060c1406573a204c73dcd17a190ed6409dbc1f4641dd86a200086a4b0903c0c2208896411c27,
0x6f1c89b06f9b5c49e0009e287a2583a20140667b0d973131bc73c7d19077619860004210e1a8883c,
0x128a1e0a37128000c12fdf32fc00832073d4ae7ea0a9c672a20004a20c81cafa1c0073dcd1f45a,
0x82d18a2cf583d12a31fb40d007728c000cf2ddfe76500a30007f5fa33e8b0027236e7183dfa3d68a,
0x30df3824ab384009b0339ba6f9c1cb13c5a6697e2e128a309a370e17acb77edef40128002884a68a,
0x8312983d1276500405fe7bc007e8f538687831fb4a5034020f46512770e10009b268e17acb57e0a5,
0x2e01d9304f1699b900e14e8b7a328d26c9a7b586002877be8d000f53ba074a5fd82101449d9a3000,
0x5c56232422090b306019922188704210d0aa103d0f97a87e4f6fc829e05b2fd286f07d1a5c51bd90,
0x449418120830ce100171882836380007c240f43e58e1a87cbf328e1384006381a9ad863282009683,
0x5c8bf0f43e6fdb69323287c4fa1ce14a0b76f28d1a4f5a311d901f51d86f40d006e9fc765ea3612c,
0x13e8c0006012da04a000058145f8f50004a12d805f01a9ac145e81d638c907c2209248868caa0d62,
0xb9ac0edb86f86ea300007c220924886a83589720f43e4a28c128e16001a0624f8f4823840066da2,
0xa3c008621aa0d610010aa128e07c243861a2ce83584e10017163a83181cea31bf0ec2f6b28e0002a,
0x5c58ea0c6012dcd73a8f0aa900ee22069805bc5b09da1638006e1be1ba90001bf0ee226881a09d6f,
0xa351d7cdf530900829d92f161001861190d104459ecf56381f0921a58683385722e03d5f12838400,
0x75e8d0028413e875e99b0784a600bf6198e585c88f46f209c6584002d4b77e18e000c33120761800,
0x6784a601b09ac182fc379b24f9b8829be3d728485e9c46198ea360a810c22edf6765334a0002f4bc,
0x2097e66e915e98663a8da3e0a30a92000581223da440061a047d8bb2d9d9a3c00434414a17e2e161,
0x5e9cb0787d641c51be80000b84257ea50006016ea043773e1f16e9300018064bf8703e87e4f16850,
0x4a1280021c0f5bf931b658e932ce92a4c005f841a005a87c3e6c9a713e80001ce86c820f5b2a1280,
0xa58006c26c0de6e935b89bc48729c41ac6f72695001616784a600bf63a8da3e0a30961001bf58cb3,
0x7d500765ea448e038a0d838f6400002d58e7d8c1a60007bd1d581f5401ea380e283a970023e62867,
0x7f5f72ae99001c67246f7bc00586145904a6026ba5684a1e98401c67246f5840020a3d7be9747633,
0x7d9f72d9297aa0c380e25820ea7000a69f74a60782a0c2ba9b000c130a0aa6800789e338ce3000f6,
0x85164129809ae98a5684a1def20a3c8f4f7a6cbd78ce3448a36e23319db5a70c254a0c8411d4a000,
0x404b17a8e038a0ea74002f5801291366e95001e338d176e1cb1a561000604a0310f56607986584b3,
0x2be0aa55612d58e7e1803f9173f5e6a78005869d72c696d14175cb33de14584001285b3f59f87dfa,
0x7aa9f4a5f7235d97cc9c814a97fcae2be04a55612a4006784a601cb6c26b9be6c9ba9f00207830ae,
0x769ed2f0bf33d42a69fa8f1f346d2800294a0014a4d0d10528735ce86c310f56661a9e309f62d4b6,
0xa3419a469a9e2495e078a3d90584004a1cfa047d19cbfa35bc8f29a33df37e91b4a00017108601b0,
0x471f3a0000a6a0a7cd55471f6639f733167330004a16117180a369a7cdf747128001cfa066b060bf,
0x6019a4678925781e19061a984a00017048601b09ac182fe6c9ba6f9c1ca7106f640cc37288a28c2,
0x2e1095f0589e05c601b09ac189b1909b86f9bdc42a40073dc8a04789ae499e27800128a01cfa066b,
0x45d1679d28000c247a077e1224a0009ee1a32a832a50e10c46679b20f43e6fe4c6d9638c8b320928,
0x828c044df47888c314007ccc0830c57de0f41cfd3e917459e7314003ecf84a1f37d8c0299f783d07,
0x6d1d30c43d1a078871ca71cba0505c424c56a9790d83407a273140014dce209904a0c53095247a0c,
0x9adbc9b1280004c17d9e8519ba0e742ce769ddcc3166b0661c0f5b6191bc72a6c9b4c5002815b5b6,
0x1444e9da77a207871c536a9790d01e5ae4d0ee930023b8e482a20006a9790d81e93680001b6a0464,
0x728659ddb69d83d9d1b2a7c000c43d6aa1c6c8250d0140ed6ba78009b5280c43d871b269c14a0e74,
0x66d0961961638a9000310f69e6c9a7935b89d05107a76912771cdca8e468a780014c58720781de39,
0x2a44543042315cd73c5ea4e9fa79bf6d963a0464194b3060192fdc46f23d5e06f0d837145c864232,
0x58e8119c64194b3060192fdc46f2305e06f0d837a0dc8642326790961961638c5000c907c2209248,
0x28da6a0a7ccc439a047d9f72ec917658e0018663a8da6a8f58400314276f1b01f43b8c8c5001b6,
0x5a58e3ecce39df831207828ee5260c31400238b623dfb49a07308b07ce1139cbd805ee56d4c84ce7,
0x39c000656187282338006fcc59b528080c609e1a5bdbc4307d19077629c8060192fd098717858590,
0x98275b4ee2e0e79f8bf6398e000fb8c1bb19c7d62a7e000821958a3ec005a6820d27e3b80061a98,
0xdd649f8002fd61a7c00a0c3f6ca9e0021a5a4ee0b6930002031a1a63978051693b82d6380007a4d,
0x679f62d4b6765112edea8188b4195c582017b53fa800049607824c2569f37011a0a99ba80009f836,
0x6d0c5001d9768b64f1f8728ff3fc007d8b52da8f764dc2ee0581960a8400a81ca9dc6b9d9b49d0e8,
0x87c781450e721c12087d8c2a0a84c281e0a498dc36e0c58206838bb3fcb57e093340cf7e5e6548d6,
0x521c314002087d6ed8e000c563a9e86a93430142e21c5e035079869367e2ce9fa056d0d8379261d,
0xa096f8c4b819d8a2ce9f9f800920c5108439ee1a5e61f92420078789343763a3e718671cdb66403f,
0x4193c7add9446a0002820fe82001785e616050430b0305a5bfa0c3f6ce930001e9343c0c2326a83f,
0x511e42f60a810c479000a81364caa27e5f655cc281ea0000c455207a88002f0bb82a04312a1001ed,
0x7a9ed418a0002828c8871f5906f0789e4270cd656d9285a4b32fc679b4caa0e36711ca67d0ca8097,
0x829f8370db24cd033de67e4d5549b434000354e8828d5001f62d4b6764bb8195c582058049a2813f,
0x6ec27590b3a7d95a05969e5c8280c281cd5828dc83160818bb3fcb5340a0000e8495b47286b35400,
0x31e498769307a4d0f03087daa43843790b8618a09fa3209c330fd648c4b319e9f706792800021c7d,
0x84239ec345a6481144c0507366e1c715c613838711c11dcc5001cd280451827b874a0001cf31423,
0x600b8a7cd0001b41a1c472a5e9de5d9da5b9d1aa67c3f131a335400084239ed9b130d00021d92825,
0xb569340006d8c5341ce71a4f18051978380a65d6925b3140010c4617052342493542a67db313282,
0xa0e7d5a4d50025a078c50802809dbf354239ec341156a8701431400874d011860738d50021e6a814,
0x9d9be9d03667d64130b36029f3a000628b33157910c4617178050195de7c132163559f6cc2831400,
0x6aa1e050d56cc435e5c696a5e96e5d3fc000a03893e3210c46172820fc142e2315e067731c59dc61,
0x354000dc29a427e000210da903a000314e83fc2508e7b0c8455a61c050c50021d3fc46181ce3fc00,
0x9b1789ba6f712a3a096a6d861640789223831de4314002e29fa8c00731ca1f6a0001b36aa1e35414,
0x858431702f6c1e4000c53a2498767e87d0e10c46170d50a033590b3a82779da7467c4c6026b06019,
0x792826a8d50b4435e65a07a5b5aa5d0c25e921c5639e4001bf931bc1447d1a476758826401e5e693,
0xf1b01259f5d4203196fa8e89000435861f58400208878e2160003ca24200fd635b8b32fd6158400,
0x421eda9c00a969a7cdf653cb6811d9502a6000bd505d7a94002cea3a90005bd800804c67e930021f,
0x732779da74a250e171b00f29339ea459020319a9432a739a9a2f5d778cd4790007cdf7398e600107,
0x9dc6f9da746c19e170c65e57507aa3641e400249875e4050b88797896a166f9bb1f5c597a5d96d61,
0x741b495e56a240081e0c2bcae82a955291735a0e834f63d8007902508e7b5be481084c63882731c5,
0x24d3a778f6000b52d9d9aa000a54c27cdf653cb5a3ea3002078320a2ba95000bb5060581127a4c00,
0x8761f1804b932375d8821e0b3a91be6ed6f6043c1a420a2693a8d4852aa87d8c281e0c3d8ae75df8,
0xa358aa95bb1ccfb719c511a930016f094ff0fdbf8c96e0f1e4001e41190d104455e57e9ee9461a49,
0x731864862823a90ffa0aac00043171b0aac00a0c3b5a6320d4343feaa001bb1cdc67105caa400,
0xab648aaea971a3b1d873642ae000230f0ff8ca82ab4006fdbeab1c6119c51958aa916aa08343feac,
0x716a9a98ff00248aa4645844311aab732749de765840093d757bc3b130491067b6c21c58561002aa,
0x6f861195c558400aaaadaad610001eab2ae0518639ea46296108c3c3fe4f8c9640fc4631a3119e38,
0x2f4b6a6a0a7d8c43d800aae1aa0cc5000a0314f679161078ffab0b8ab8a000179119780501962961,
0x77906422427f92c3fc007cdf62d9d9771043f1f77411c584002f8c47ce0a3a6937d4cd3fc00761db,
0x77ccd76c00a68e95228d335f57ed1c24dfe7790876c0052d4c3fd6130a9a3a693524cd831fb57893,
0x2f91c7d9f72d908411d97788f461df7900019076705903fe37745db7ccbe471f6585f72d918421d9,
0x7f22855ddb001fb7f893421de7f800841f555ccd916aa0011c4b210a4c00291188360e4be42001f3,
0x64bfa8452939a495a58964f625ddb6eea972c657445a790c2a68e981e8d90a93aa91b7f90533494,
0x55e074c80017c5b9ed8076dce5f85a76c0043843118c531c3c0c2328bd676a68207820a0d646c4b3,
0x6f065a0a7a629b22ccc70f0308bd676e6792fea13d897a8932a35d9a68b67d957001324d9f67e4c2,
0xc26b2fd679b2a19b4f671097a8932a35d9a68b67d9db001db7345e168509ed7e72043119cf1ddbb,
0x7ec8f55c007cde42f932645d019ea90028d7669a828b6311f68a0007345e168509e9c86ca791d8c7,
0x9b21c93a6e31c309be7059dcb712a1168503d9a425e56962598a2a930a9a3a6079ca42aaa712f9f8,
0x3a658909f57fa59471d17407876c0055c270dc365924f8ca2f2cd0e10c46a09db17c5b6026b064bf,
0x7397e169db0010e10c46870c7761db8ddcb1e0739bc686de6e9582a9b2576c4ff3fc001685069256,
0x6026ba68c12f5db119fe628180656a8cc2d335663fdb58bc206a6200a45268cff00065185c57f800,
0x6d62f081a988029149a3aa8007364d1785a079db720467f9cf62877062796558c1cea90005f16e7b,
0x8a0ff7ccbeaa9e495c50959cb6e0683fc006925696259792371e14b585e40005a791d17407879000,
0x88068081b455c0055dbf6fa82aa45f16e7b76d80438467f98a2cc18064bf5aa1c0b4c759aa13d897,
0x829f082c8f2b5f879000a35d77660a35a0b2b5f68109035ddd240000f03059d6a0025714052959cb,
0x7a090001f3240b77914b35ea9818ec299fb7dc94421de240004b92f7e9f74190477aa9001d82f4d6,
0x70200566ac0014b35e043b0a67edf72508f421e9790002429a3a4bda3549521d82dcd77ec942548f,
0x7ddec4bd2c41a434bc007ecad810d7365f07c0002dde47baac7c1fb364ad811e40008f259f8394ea,
0x52e137c89a4bc00849e52695b001f6810d7270d3275c05655b2694d7c92f2452f0021284d5b56c00,
0x294ea82dc07ddfa364d6565084113e56de952c90001384e52f3b0e5294ea82dc0359598013b56d4c,
0x8ddcb9e8789bc689ba6c315b131d6a6f9b81ce447158d0b4902f29a829f37912f7c0cb7e0ec394a6,
0x6fdbe8127a3b0e5298a53a9ad672427dd08411da7a511245ea4d1c56353e805f257c9a84d2f0024c,
0xa6a0a811f34bca52ddf07e9054bc0059a170fd5b00248868c587078080380cdc15300031d6a35c2c,
0x818cb4b9fb7e8e94d1b8710683a4007cd057da0632d2eaa5fa4610677ddf000ec295fb7e90541400,
0x57c9a84ca5000bd2f1d83a40035d2f2f4bca34b777cc23a4ec3a9fb80ccb25496785e0268d7001f8,
0x822132bc9a83c90000ec3a905394a62960b2dd9c7dcd946108411da7a511245ea4d1c56353e805f2,
0x2fd572405a530c75a9bf6fa7a56c2c6b4d73a69a829f3296047d8d932e0b774b0270d32759c4711b,
0x73c5e16867722361e09c0018a2cc907345e16a7b720789e648a90185aa4d2400017c5b9ed809aea4,
0x961a59589d000907f9be2705f16e7b6009d5a8300f2a45902009da924000868c5a78378c89d001cd,
0x6943c0a64d5bc182400017c5b9ed806f5fe62aaa6d650a90209458c86a20948730b052746379645a,
0x9203c6fa4d1845b62980a90900010e10c462409d7345e168509edc86f62f999fe9958a6d6630821a,
0x3d6a42743c6fdbe85887182338803f29400889640809d000ff050b898890739c693c5e1697a7bc1e,
0x29648868820824a6f47864014a91638503f12e1c2940029637209be6f43c1e09d642a4294001697e,
0x1da2871132a8897000a62c1be0f0305902009da929800209fe620b00021a314209f964298005e81e,
0x51a068155a2be0732c00538ed55607828ac2f0db835f546103771de4f0bc000c75aaa4a84f664097,
0x9fa4c6d99067a6e2e2a49be7059dc42f0cba6a04331f6501d94cca600272a34dc9c5f82388f3a5fb,
0x25c0017c5b9ed809aca54384311aa09de769d0a62cc19060bf859be6f4979221a315b2a78780826c,
0x1b887921cf1184a5e9d107861935ba0c0bc0026b29419060bf11a16935cf6f47d1e1bb9226c25e6d,
0x20a0d9e25c0028090299cd1785a1427b720bc2944673c876f49c1e1882cc97240009e5806f482,
0x518950025695dd02812249207820c2564ad45e1182cd6280002728da68e67d8fa280002dcf87e09c,
0x254002ddf83e8f923ce67e9fb2a8a5001234915581e0a2b0bda35172de0d7e9fb3908b3e4953a5e1,
0x8c0454321c0d49559c260bd9e280009f83b6c1bb679c21a42694653950a06dc952968da68e67d8fa,
0x9ece80d2301150c17d8e5a61c8e9cc2e2a41e277256765a2740999e254006f478640b8a916a25e1a,
0x2088785a488dc461044508c58a517e8829fa0d6a6b5bf8cc35254006fa4a160477364c8dca009423,
0x94e85bca60027f87d9f9f8205bca5001cd14c587224a99a169944598e206b68328000064182fc95,
0xa6294531621d179805f05b05262280a5001cd2944829400162208745e2a8006045b170a529400,
0x9282320a482540073574120ac00053160aa87420a0c5e5917c9f814989b12805b280002ce5025495,
0x7a5b935b90d8a5001c98ec782f000282779da746b5b00c8a5001cc729c71dca0000a5254ac160a0,
0x725c81184817097601b10b03393966196a462897000239ee481145e1cca52f05c721cf1e0776325a,
0x755d09506794e4e94435670cb0018c6ea5a96ca5000531624a294aa87683179ad5f01498a6399666,
0x7d916454f97b0d3000a09de769d1b1aac5208ccc1e068740cb9505f94d9f944cb001bd2947333000,
0x535ee79c96250004305f87a8234d2448a07820c2459f73e907a9de02dcbd79cd30009ca36a7a6a04,
0x785e9231387fdfa5653e7308c001ed8448c575597a5fc731194fa1e784e4258002ddfb251e9290a3,
0x6348c2728da6a047d916454fa3e5ec1cc0048d2448a07820c22b5167dcfa42094a360b358962694d,
0x779064209430a9a81d4948a0c7e55e4b1fd1cc007cd612f8940016a59a270b08c002a45a9be6e073,
0x1a1d31cc00330781a0736c61da0c5f880730005234cc531c736428293a1e1948ca84f68a14b3e0fc,
0x118b39418172e6b064182fe6f9ba6c32d091cc25084239edb03385f9d02e9d9689dc3b731be6e065,
0x9d0679da77729d39b66c6e6a24c88c000e10541b2e6732a4909728425497735ce932372b0481710e,
0x74c900026b2fea4a857e3da28114421308c8b1ef4d4826408c00034a09699164e07c314d4776722b,
0x3f5e3254002d5357d8c247a078295844e0c7609f250001a4688ec68001ef1ac69731ca71e8112478,
0x70094254ef479f62daa87a8bb38a0625800255f6a3ea8374bb27e06815602540030920829fa45d13,
0x96434451804b6b1a55f9cb8fd862509549d1e815f62eea825000241a410a7513dac5fa7472d86,
0x6e06824195230002316d0d8326fdb81a1957bc823a06b3241f0c43d8ce81252399e5c7702759d08c,
0x1f5b87142612d6392831254008b18819e2d0f438881a912e5b7165d978940008c064f55b44510836,
0x8c952cc8c230005d44c1264b3d622251ef2089568da90d9b81a06b729cb13c950025b9765e71069,
0xa917ea084587897001ef1e08264014a916d0dc389f9bf6e21e0c4681ac4568dca72c4f2580009421,
0x47a0782a0c45d132be9d78c9f000b59a1f69a4c29aa07270008b0975b67965437724696e09a00019,
0x6e21e8ccc907c311ad0d116818fda371e639d6659d2672709f7d8b6aa1ea2ece28160658096000c2,
0xa84979617e3da288b2591144c4d5d07f99025800269ef1e096208496401498986a916d0dc389f9bf,
0x506a87d8c281e0c2b9f84e13a7789f001bf8b0377bc785b882a91902680025822958295be57a90bf,
0x81e95830af45cae2729d38deca64a13820e270002d49c7e2673f8fd995e698d139009c002a352948,
0x290006e1b427d966ee4632431125b967c9c309297cdf67dd512d4b6aa102801ea5015c38a0627000,
0x285f27b548535962b0007e9fb248a9000c24a5f37de0829cfd2bdfa7ec9229c0083205308bb7daa8,
0x72c6927e8929c001252767e0445ca781caf2b1fb2a4922c52d7aa06928e2248003f8fd7c5e62293d,
0x1a49fa24ac0009c54e0e3827e6eca900289a06330dc9c6ec22270002d4b6aa0922ec92001821804b,
0x61a1e43445290a712527249f67e0c23f8fd81e952bd17798a12b09c2a5527e4937b0c99f9bb24800,
0x8ccf511442354920009632820a0c9a25c3f9e5c9249951f62d050f5914450b5aa248002099005262,
0x21e2c03e0e1be6ec3c1f5c597a5d96da90803f58c93000b3248240f1bf6f8979e5c99f8875bc3f,
0xa69f37d91daa20550096001d77894226800a1d002580092c946a4780de336e07d1adcb71e87a5c94,
0x903e39d630c494328961a5b46dea62500072dc4259888b46119e3c2580020a3c259ca1adb4268bd,
0x2586519e3c27000719c97be9662876184966f9bb0dc9a000240fa2d2580024d0d12e1d608c907c22,
0x329e238de35363327a9c30952832104748c000678cc376a4ca38cbda6e9a71df61ad306dca100188,
0x6189a24c944344b224c63de1d608220903e39d630c49c1e0828f0a16d0681adcb71c4fa1e9b68cbd,
0x25000a551f4a5f7408fd405ee24c00729cb13c920001506e735e65a0788c9261f24975130493d57e,
0x2f9547e9f3824ab2840024e8d2f5173a537409e62780071e3f0d21e43493a3698334b730dfb81cad,
0x828f082ce07a8d2345f52fa042edd776943278002789b2868d8291f4a5f7408fd405ee26c00a60b7,
0x6b1a46e64c1a9ad7e24a6d1266c5d5b92ccbf05e3319c9426d8427a982dcbe7e9f3480940028d,
0x25000a38a62780007c240f970a0c3b6fdb80c49425000114426149b0024b9ea17251ce13c5161094,
0x694342a400285ce29171094235bd700e0a7002830ee206fc519e8a4000a6a41710eca1000c908894,
0x1ad55671b7098af000b7a61fa2f9207ccad00060145a36965b0d25d8b25e639c52b000739ef1462c,
0x7dcc50010d12cc56a49391c6b569594f13b6de024ccc5000263699c7b101314002f9f347d8591c4b,
0x314005c42508c9592e205c0b32fc382a6902b24c0d1a52b68d828af810bb75dd9450c56151f4a501,
0x5653c4ed9c808264cdb72540047d29405f732c000842b5c4c6000a7069795fa5a074c50eca4a41ce,
0xa41ce250005c42508c9592e205c0bf3a4a90e20aa40ac93034694afa62042edd932d8591c4b1ad5a,
0x670a70003b6fdb80ba821a090691921446b738950009b250c629cc50688922d795fa5a074950eca4,
0x6b27d2b00087d6b08c325b4a900094058143d4451084c61175064a70ac9525000864239f16c07c32,
0x94cb000421309b29c1429c0006a1f096221309b5d41931400a0cac1309b058145d4a9064af001af,
0x29cf5335af6b02c5b1700cc8c00020095716ada10c4496d97760a819684b7165b97a5d3340087e22,
0x905f4228a80009e088240f9700edb81ac691b993278002bcc5864cd08daf5b03225000230942bcc5,
0x288d4760a2002830ac3b9ea8c37a4b6e0c91ac691b8ad661caa360b3d1fa3f4fe7f52a848b22a15d,
0x86647094c8084341ad9c695b8099b7514a222d02399207f1fd3cc8b000e9810be30df43c8f382e08,
0x6108b1144c26c1605175064a72bc2b2548b000f56150d1804b738942781a5e5755f81d2ccbf930a8,
0xf0375b495000200959f250000ac3b6e09000068241951a00029c9b6102b0589523000230992e50a,
0x1144213068232832bca905468000a7250152a48c0008c0541b1a090250956fdb8a0821088d01a000,
0x241bf9e8517386b1a46e64c680009e0fa7c5c4a2001705c823278002bccd6bdac0b16d5c03323000,
0x71c779b66c6f02e6e46f5122b19dd351ddc2d9e84fde02f604828c41a4001a2943d57c0708c2883b,
0x1a494230978b1ef209901bc78716491f4326f068000970d097001696701f23000a0e749da77730a0,
0xd83787c690005d15c8b260b81a01a9ad79a504543042131752cc19060bf26c1b2e673a84f6228c7,
0x5a41f0c48a6e46f8ac67898185f458145a422c000da6c935b89b4187286b2f18a8ac67228006fdbc,
0x2dd567e88c0029a8288c5550f7d9324cdd9230008120a5548c0017e1144273c771a6826cc2108c34,
0x1be2b620671862d6ec3d25c002cc182fea45e4566b63d3241f0c59c6e5681bdc3258878ec8ca3532,
0x29c00230369b08a699b89b5cf145ca115ad1ae222f09626000230976e4316edad16060718b023000,
0x69a4d6cc51060456b49c2a0000842329c981dc7673c45182226b6882589800069260980004213da5,
0x23042a10a75e4220a6a4875bb25c9a181c521c8b000a82308c000240f0aa93579078aa000370e029,
0x5fa1d0c49c59aa422c0010a843d57e5e61ea90602721d2300022c142e26298c989261f1e0761a4aa,
0x1e1ba6d62e0c4646f08c0022c0c566a909c160606908c0008b0964987c781d8690fc8c6cc45180f5,
0x208318b0980009807c8c260006b4581817a73c1ea9077936962c0376ec98000220903e698372306f,
0x1cf1de966ecb02a00007c8c23000094216949a000986bc9d93c20062a46724d5a97a59c56a45ad,
0x140f55fa6298c9a262845e81ea924d2743c0dc8c2a0608f620081630fcaa8ba2d1e08b0029621caa,
0x73c8c181af608201299d260001dc87654cc7be5c2600073e2e18038881ae0fc3c5b88c0026b22c5e,
0x925b514281669cf12860608980002526a2225451141b88ee391b8a8000980949a88051260006f498,
0x6cb922e7926045179cf9263b1dc2508c87298695b6390c43da005822c003d57e98a632601f088a8,
0x16ca043373d9d1804a608aa0002508ca80696d0c8386bca80017e88a620fa638809a144a800015,
0x8110f368d823dd97b0cf245f8244004d8b77e1fa23d507edf44ac8f00272a34e9a2a71238ed7e08e,
0x184872086e6ddcf8b10d1281d5e98b1d9bc9b26e9c08e2be0423c91361eb26461000eb3b68b2bc00,
0x903e0f5626fdb62ccaa06a6b060bfa517e888cb93e623285098d9a186918f57a1801d9e22c18400,
0x8b184451085e26dcf61219058141dc5814425084690d2825a5a40c461000f5278a85c4c907c22,
0x26e1e06cb9229b925c18a924d5a03b228003d57e88a620ee63935a629c18144506101b27078a2076,
0x1dc690b83d2288b0ee4d6a0181457b9ce749da772826d9b1b91be2b8986719c005ae1f0d08b00014,
0xa202e0f458a00760017e11442179cf2a4770ec3e6a0515ec1b9e595a206f0001a9ac7611442179cf,
0x1597c1d8001bc1498a6329c76178506946f00076694516101b9e4981d8001149b73c1b1de7965469,
0x882419d6d1bc1c0587626c8a6128413ca768e7d19c00160519ea856fc8a0005e141a59f66368e62,
0x1a42e0a8ee98a632283b6b9a61442a0024f87ce821dbb22800070166147600220160a42b06f0001f,
0x1a0001e870714670003b241be1b461000731110b10068735c899a651868319c6f11442179cf1dc76,
0x8596f0646f0024f87e16298191ac001864f87c21a402f1a5cc1ac716dc690007d22869001c573071,
0x1a40073dcc1a04c1f86a1c65c15d75252301ac6f8ed8d1e65a6465b051b726c292e6a45bc6b0027e,
0x5d57965aa41ac001a46b1e8862218f6fa4a8c014080252509b6ce1f11c1b2e4380fc3c5e5635baa4,
0x15db86dd9e0bc2f0003e1adcf730681a857241b21bc001e8862218f0509b870b9101c87244c15c7d,
0x1f58f0f5960509b06cb99ce2458c18a9179a445814e3d71c579dd9e9da7415c0073dcc1a04c1a871,
0x81630d4001e8862218f92e3e050251f61e0f8386ec69000451086907c220906f93c2f1e8862206b,
0xd455121cc2507e92c350017919c687150a1c47570a2a6f81b0783c0dd900524e8e8352116e92ea4,
0x7219f5c10a15579a91866589f0dc001a5cf0d4240fa4e050f51027b92249210798f98f2083500061,
0x2f0820dc7e21249a21980967b12cb9159755e6a405c958cc370024b8f02512e495d46c1e4b3241b4,
0xa42a46183c27d968a4820dc001f8849263b664259eca62e6201584b5e575a906b0001f088240f896,
0x5e6a45c49e0f835000371846b92e3e080259fa49875711b07912cb9a25c875575252572cc5595979,
0x725961f43700057a50cb0d50d104f55f8371e886221c87263c92c7d12c25659759246c2409442855,
0x8e873000410dc571ae4b1f8846646f00020096496846c2409e5c43e1ac001284b608570007a21888,
0x9907d9882298dc1185710d40073c55125787158096a5e1025d755c996e576ae560f8a11240022084,
0x281659c01f49070449000350681c0589b1bc761ce4b080251ae498786c1e44921a810dd9663db4,
0x821c5e03fa91631ac009ee4b8f2498782011c521b03f5e1d5752641c663126a458d650903c6f849,
0x92a3011c2009578592a41ac0007c248703d58e1ba90535e06f0006b0903e8706b001be92a300f047,
0x49131c8992631ae816587d2281f091c18703e124006fa30080257061e0e03c0fd6e228001ac6f,
0x988492281f088241ad9e66c649d04e9d9ca9dc49001be8c0940e88a0001f0882466db41486c8e46b,
0x730681e45c9dc71122769d0941ae30209918c58d0e16f6c6a4161741240007c246786b0007a2198f
]

private def ch_2_1 : List Nat := [
0x1e461926ab0c88e0008b084239ec2f22c008559f066745fe7322c001cd8306cb99cc4993a3a73e38,
0x881f9cc23c002186d73dcc172771fa7622c205a48e08e49874791499175882238009208264631,
0xe8490003510c44118761241423c8e73dcc1a05c9dc489d88a22c1f0d4001e88663c8e0008a2388a,
0x9727b8da4b6001a1248a20991330792280063dbd1e48a001735d01b1ac0014c585f053000221adb8,
0x104453d6345f17e9ee4b1e4701801a081ba8b98b1ad80a081716da09343005c0073dcc1a05f16c6a,
0x73c5519dc563c7522c00229cf120677158f1d48a00017229cf1a04805c001044512d7c2280022846,
0x6f5ef2088b0008e05c4210e7b92c202288b104f58d17c5f8791801a0722ea09a068824184a205c00,
0x9d1be6796a12400240246803f0e570244006f9710e890002661e4709962e6e98b98e5a6765b0fa5c,
0x8f01a20a3e124001247a22c49001c87245b209808f01a1809106cb99cd76a917a155c79dc6a9d849,
0x16aa4755991b08b001be242a458d640f08b000861d5cf7144820800118411167b8da4b0804912c57,
0x1f41d7121b1c450661d51b091001cf9385f16c480fd8019c687141a10d0a1c57a0748b0921b58c50,
0x1200006c1d60c4210e3c5e847244007205f16c482441b2e61ba485010dd571c6a1200060c438f97a,
0x2540017850169d525000088249221c0fc3e1201aa05b46d46c24400590b32461b1785a7204816d80,
0x9b9c19b03c6c06400236256641666370871751c41487d8f895001c87545b149808f97a63aa49f964,
0x120000808b1e8916f5be928901b03a11c1506cb9250951084c7226416663605c29ac717126f1907d,
0x20848094239ee30870421783d60e1b06c480006492e301084c07c220918373e48870151e83d0f848,
0x17d831adcf0541b2e47a219c816581062a4934645aa1c86c3f0f63019000094238c21c86c3d19000,
0x1403f0f9a2208006f5be2406c1e41506cb9251741c56aa918116c59720820021c86c3f1c4001085e,
0x9ee4b080822186d1d61673dc516e5c1558060c1a2e58d296a41e46b250170023c208220919b87052,
0x58c4812c5706a6b8926c0f9b15c50aa9048001a26703e0e10a5c56ea904800017050b89884912064,
0x8f1bd0541b1803e89017001d495c5013656711b89bc3a0c26e1208a5f9a20681c2883a0026207663,
0x1745b6003a0001711040175c8998791e870995cf1164b3d4200958b8b9ba9683f96e5c0e86a1b599,
0x28c494a6930e8007ddfd304ab7e2069826112400a969ba6a95405f34a5d94751283c480016e0c24d,
0x62e5a0798696e5c975c697c3aa90e75d84a12dc46c620081b558c3093448225313de9b2f541529e3,
0x104453d5998b81506cb9a517e0e83f0f620889bd12c381d5765bd8ba903a002240f8610e1bd1d5ba,
0x275bd0f8480003a73dcc1745f16c431558019dc5068755e9bd6601e0901b6421a050710e8001190d,
0x528ae225317e1fa980b1986061540062d7a1c05471c49001cf73043428553d57a5f9c56662ea9075,
0x6e9b558e5b0c02c9725d935ad71a5f16dc4154c24a5f67de6023661a95f38114f12000a5607832a5,
0x999d0f88c12400068481190d180f5a517e6662e06cb91265a078e761aa42743e185bd880750803f,
0x721cf1c046180f55f1998b98b9881b078490e8001745b600550006015d8216dc8936661c2656ea63,
0x120005b4366e06d661be07c48114420bc2f0027b15444101c8934f51c01e62c480003a1785a12055,
0x174f55f9c873d9998a661c01b2e66562e6307aa4268505d84b8823d07c6d58db70c4170004517dcf,
0x1807020090280b0300d0380f04011048132d2550a83505c881f8840e825084230bc1a1227b11040,
0x8e7b92c441007e2108f3d6229d59993a730e03e9d220159c519c74725c31f02a000010080301005,
0x715ba9725b2965a2008362dcc050435f8408da48198240b1b55a4200d4001d4626f5b507c2f00025,
0x80441023e754f52025793997732560fc1b9ce756d2249d0622583870dc56dc300b0566b82a0002f,
0x2148192e36080441023e3d480939977303f06db693062151c50e8000a8352106c1e47b2064b8d894,
0x505312443111cc9ec8029448000f576c591f1cb124009398b96a5b6e8259ec4415a228803e12000,
0x1d0627304342849939998e01b101885faa45e85415a4c0f43f8803a000143d44916849001c597048,
0x8b43d0fe2014c0073a4c8dc7c159cb9b66c14dc38b4390f6201500008c245aa2114c000a83a12072,
0x8b43d16c008824a080256d5ba19a5b8fa5c1b9d415c001c8741899906cb962018a917a1506014e2c,
0x9681d185ce1f08072d99128b9a917614c001406015c1f0905b20dc68fa5c198a56d834268610022c,
0x1b89499a6598dae5a83ca916414c0072c4a5d818a917a150540022d8b03f184000905b16c0014d8b,
0x1824a1b4751518b15e5a184002147925054000532147b2064b8f8200948065c1b2e45b184541823c,
0x95c4d959b4189c46dc560c02c6b8300002f6e98b0c02c969ae96c4b971767188065cb9a906400050,
0x7106b000851ec7992e3e0fc808919771c389ce7570e741900008c24184642147b1b07992e3675420,
0x19861000611ad7612c610007e2023e1b8002e6a41b40092a201d4200958b6d5ba9686315e5b1365c,
0x1922d0c0006641b1846d62d7a1d0750bc309222d0945688a4a0f86b0006107c2458c3d8b4838f989,
0x118411b97e3d59962c1b1b4610d400214818d83a0003a118415f8f5988531b86b2046c65c5406c30,
0x759962c7214c00122381d0540004114c831d1ef2965c14c008de3616c6019a206d42014c000d42f,
0x93dce998389956f2a0206d4350001a9ac301767b0e83514c43119cc120720c00012454104535f81b,
0xd41c059991fc7292d8b7142596a5c6ea5b0d400120721d0627304312454939991001b6545b1f1c9,
0x8f8501826619a6598c9a6d41f082200d4001f083654490007f2007292d8b7182596a5c6ea5b12000,
0x62dba96a5b971c5119c61f083650666d41f080285bc4800035118413d4486641506d7e98849739c9,
0x3514c160a846104f50a8001202508e7b5b444100326bc9a0e04d8b58220c74159c614c008b82f,
0x6e5bb0c430001886d86d0fc39278350006c1e5d595c4d959c46d0620c0000c0550a8851ec816502a,
0x5f97a8b01d104002147b2043a92d94110400801a9ae3e3d57e21e3c1597a074300d4627126d4a26c,
0x174006d5b69ec341009a150001404d738921f45300020095b518866195ba8da3c6f4441005609031,
0x431127b74a356d65206e51622501900014c5407e201747d21dbd6ee7b0c84026861001ce71858,
0x1fc6488853184549781f8806b1f4876f5bb9ec321009a10400739db624585ea5d9686d96cc668c6b,
0x6f66d080314a02c001896d41907c2060e1a1b42c5a42c001ce8f85d1406615c5407c530004192c66,
0x5bc870a0276a0298bc1c0598309c000684120c746325a14c43110469edba2965c0b063198657124b,
0x6481b09c0073850168547241f080778824b1747f1d1956481b1040010c4411a7b601b51341f081bd,
0xc42c11046872480f8838bc270006e8f99820c1b8d9631586d5e82c0002c1568109c411f48020c49,
0x8ec1a0716d664322209a7385113d84070000a83009c862208e92e3c05020095b56f42fa04246e81a,
0x12d6f5e9761b41c0002a0b02c00199660870c00006d881b57a15a398808716c2c001921241b0a800,
0x1b44a8542c00249094239ee4b110401987f3d41c1f0830c01506d7e8882c2207325a2d8803815860,
0x9b66c6ecc9090312b5c3a343b24e230c00006c2c21c698f04b159765e86d0c00025a1d1597a711c5,
0x4a03f0e49e074001b07971dd54284f95e566d0626dc3065c871a63c4344b159755e9c42ccbf0601d,
0x188560d57a0700021e3c1597a1b4358546212dc487a6d0fd280fc0065c878f0565e81d0d4627126d,
0x4cb49541709c1c2147b2043a92d941110b100200941a9ae3e3d61fa517e200300741b0fc960b21d,
0xb00010059604270007c20c496508f074000040200c040140601c080240a02c0c0340e03c1004412,
0xc05e8ee49110239202f001ce8dc440c00023d941ec630b1b50bc1f295bd970867142f0002508e2b,
0x310f13c1f681a0e2d8bb37ddc0c00081e0c498c0578ae7cdf57e92134539839f237c300002f6547b,
0xe1b20c0007307771d090c05e09c30001d394a516d9c070438871a72e8141484e5a639604c90c0c2,
0x2498bdb56e85e17c1f0802609e4c6056f0b44d0a5a609800094c8084235b4320c2771fe768c674,
0x7ccb5aa11aa3d100e80069db213a7424a769dc3500063628b39402709c008edce178300010e0c027,
0xd83209c350e0285ae312e1861987f629c1731ca2cc4e1719b6983a30a07561258320a37027001f6,
0x527423a76732770a0002965c71681219b56f41f09c000c04409ca509a5ca05c5098000942108d6d,
0x6dc1e0001d0bc811d18c0782623c27094238c56d0e028110408edc60dc5f15a4e5f41407400871b2,
0xa81cc9226d218249b1bb098001104007880731c71e81e001c91e47019c7a6325c7325a2965b1a821,
0x91b758c31088006f630094290007b2042c920246ee309b0209b56471029971b796c270007c20083,
0x1e88623814089c709c291edca6ee6d9b022000241bc281783d86c27000721a98d9686d09c2907c22,
0x9b5b39b1bb6f065a098a1b4260008f07826088687325c1c86a6365a96db70865629657205d608800,
0x202a07326d21e6c6ec2700026731ca9b66c6edbc1958a0661e5e2821b426002771ca76635c571274,
0x6ea5c179c5930310b429194fb6d46d081690b4000b2379245e0a0001ec810b2488dc2417a1d16026,
0x290bd69644320d24c6f05e18c7762a3a06429000141b61c3ed8a0e1c518e5c6e65b0bc0029649,
0x6306d0a400931b617a5174e520a00009c2820c740c18d9682d0942108e310a43e870350646362827,
0x20e488dc2317a4909c0062a50064180a02908e498bc5e17c3c8de251d2826306d0a0009221c1d282,
0xe462621b5064180d02817e250ed6b5a06d0600074e3913056895780ec6d5ac28000271987f21428,
0x80a81cc9b4879b1bc6ec2470e2b0e428000301f08020ea07326d21e6c6f1bb07c240f43170db9,
0x1081506cb99cc1d9ac2209c44060851ec810b02893dce178260903e8b22b6cc39018008742615826,
0x61019174721898701c000040200c040140601c080240a02c0c0340e03c100441204cb49541707045,
0x18d8902c0072e6d9b1bc6e42e02800925841ec477126d9b1bca0a860200011040725ce0c07817985,
0x285e01c000c189188660285e925840942108c4714a3169dfe0e03e6ec150021808c245c40c0007b,
0x8bdba1642b0ec2e699a86f0330280021481650080026b01d83050195cc0b03015214818d42c1c808,
0x5fc149b44e1700b1fc7202825084239f23169c3e02000732351d00a084239f1a707c3d4a00b00249,
0x504e1700a9262f6d4590ac3b07c20699a85bc3301c00084239f1a707c3d6d80a000080c04460c0c,
0x18071f08020c2a7326b21c286608501c0001c161d9831784473807000070207b18c30111830317f,
0x70451080601c8f1f08020d948d41a078080000100803010050240d0380f040110481305c1c11442,
0x79830508e64468730791c25c1a98c2965a0865b6dc0a0000100803010050240d0380f0401104817,
0x1c25c1a84862c21969b796c010000100803010050240d0380f040110481305c1c114420180723c08,
0x100803010050240d0380f040110481305c1c11442018070200a0681660c44100377246873079
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 768 66 0x1a90000156a4000315a90000156a4000001a90000006a4000000007ff80160000000000000000000008100000ff8808000000006bba0b0000400007ff9800600c00000a0004100007ff808434007ff80055fbffff800000000025198007ff808800067ff80051efefff8000007fff00ec0000007eff80e80000007ef700f8000000488d4850b90f00000098690780b00008844ed8b00300021b232269af6000003001028257fc025723716901000020f05443c47100015d01703c45100000005363000003d0000200030e30000000000000434c0000000043000003601120d8398000008200018fe700001199e00100e27fffffffff80001c869fdddfff00727fbde38700fe00000143874a19ffff
      ((Nat.shiftLeft 1 3, 0) :: (Nat.shiftLeft 1 1, 0) :: (0, Nat.shiftLeft 1 49) :: F_all) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0xa9d60b5d30d43f72c28001ee1d87876db70dc1e9fd9f0502600001008090341004428090265c824,
0x63c400a2a176c761f1ee0a0000dc2a701d61302d7b5f2991d21e0586858b05aa10018c0987c76c37,
0x116a376c767b5f51244b741cd0e9f5000370a9c07584b0b5d2a8c007b9f31e0606867a04aa200265,
0x74c300fd7ba9400685a01e2a10026563c28102a476c37a858c0759f930140a0001d87c7baa400041,
0x276095de775f50a01504ea1048189eaa576d7f1d8230ea56759d30d828000370a9c0758470b5c6,
0xd43f7c8491319a72c40a940005413a84120627a7d42aa95d49580076d7f1d8230ea56759d30d9f5,
0xf01b7199d15aa6001d66f83f11c49131c45f833a9800a85f5049f5000370a9c0759d40b5d274c51,
0x66d877c8497d400a91ed6b45706d9daa0001445611d87a9c00749d3145f27cc7c6b6a608c295f975,
0x6d8864847aa40007c1d6aaa60019f93014a9400a95db1d9f5a983a0ec325fdc65d412066a810053,
0x75256001de959f5a3ea976c2aa41d6752910b5f0748517d4001daa667ea50503b748517cc7c6b417,
0x1f5aa9f3145d2aadd877c2daac000ec32a967f7181d05053a859504aab00086205acaa80008825,
0x2fc00ab09537e0b7fcd82e22e3d0e8872ac002ac2e0db8be2e3d6ac001ff808de2ae1d3acec8daac,
0x1fe800de37cab874eb3b236abc002a8ac8762087c9bab8002e0b98ba2d59d2e892ad000be2fe30,
0xb02e7703f0d9792d01d67cb52feac6f849131c4aac00ab08babaaf2e0b936e2e8b4e886e1a26eac,
0xaac13062a1aac00aae760a26563ccdaa90b101eea90786841229c17640577ad8ba2685a2286719c5,
0x62ab002b0aa9f37e670a082ea05d2a0058685eb1beb000015061a12046f7ce7f7ac2e161d2ac000,
0x7627608c290a97f75c1268473775f5ac000aaddd7567908c1da9ab05c9717602f0f1da9c06faa9a1,
0x205f37adee14eb3001dd1cc817ce707ac580b9d2ac800682a11bddd205f39c1eb1602e74ab1001d4,
0x5e413aaaa57841e1d9b7ad0000b02e5fdd308c3f759f5001dd7d4280a000ac878acdf50a2b300073,
0xac2b3684120a1f5ad5d3ad1d508c2b5fc280002d77dd60e82a5feb5002b408c2b5feb4001d60fc36,
0x12dd2ac00093c15aa9f37b8601e24d68412ac000756b208da104a4d5fc600b1f393eaa056ab002ab,
0x760230a42a5fdd704873686ab002abac02c0b9d21804b7cdbe204236857f04aab002b008dd67002d,
0x81adad000759d40b5d26f84bacc0008c290a97f5f9db0483c1da4f719ed0504815d86ac000aadd4,
0x7603b0a000206aa68418ad800779dda882aac1db1d87ca9ab4931980ec13749ad12c17622a200015,
0x1325faac00761720f2a20002810445acc23a8aabad9f37b860a39d2935c9a3412a2da1a2878ac670,
0x5c5d70d8739bda11dc187bd9da7299a6e9aaac0077c290a9da770731dda16b018acc0063e6463818,
0x9d829149d774873686800628167682a65f6a6a9ca6eb3001d59e423076a607eab1385274ab30b431,
0x63d9d14814749a60b82d0656d5dddf0a6ab000120618f149d29282da99df758760a9dcadc00751d8,
0x749791498f0542169ab80001363d9d14814749a60b82d078195dddf0a6b3002b6aaeb3adea104c1d,
0x5fdf5001d5758780da57ae40068473206b8755d6a842d04dd263c52ae00008eb3a85da0a5df0b430,
0x1f2ab002ab7d5d4760230a42a75d7f1cc12685f5002b804ab57d5d274c5263e6205413206b908c2b,
0xadd7faac0068013acd8f6747c14a997c5d2a6a9ca6eb3002765bc529e812071a004d9d0501b699ad,
0x7d4000a044119f5779ddaadd67502d749d31483f0d98f04ea15e4120a00008c290a9db1daabacc12,
0xadc00049f504c18aaddd7548508e6f5fc2bacc0020c796a6ab0018f67452a65d29ea9a2169b7c69c,
0xaac13a298f67452a65d2a683aa6de5a728b7b28cacc00214757d1f17aa9c1229b60d8614a9974a9a,
0xae0009ede51328b7b68cadc0008c2a795dba2e8c7b2a41c5a87aaa8aa00011046aceb7779dd20c79,
0xe9d274c470feb9101ec7b5ee1c4497a9e91f2b90018f67451052b80f16c0781964eb90024c9401e,
0x204167e5adaac13ae800686b921475205f47a84815e6061814ae400779dd20c79aac13a2aa89d6b7,
0x101ec7b5ee1c4497a9e91f2b90019d63c14146b80f2480781964ebb000851d5f47c5ea1f4486ada7,
0x206bc001de7767a20c4b970230e9beae800ae412ae9de7767a20c79aae5c04c230e9d36f83f11ebb,
0x9d428002bc205d57e67008c4ba882e74abd00012a02baaf1d508e819ee821f5f7ae80020c796adee,
0x8d0ab000aa2ae002a8002e0b98ba2d268e98689a00028aceb910445ae9a1af5dd20c799edfb08c4b,
0x6f67569d9a3343c048a705a8f075c16b5811f0b576cbfa4292a509a2aa1d3a4eb87caca55fea58de,
0x1504d98ae4006b5a805ab3001de774831e6ab9ee637edec7b5ee04cb408c3a1345012c71175d4,
0xa2ebd000857d1f117c5b1747d66ab6ad26cae80043441114ab21475af1daae6aa6a1eba1687a18ab,
0x5b6a60799bb0000af6be7b1ed1c45b7a9e91f2bf0028c1668b790717a9e91f2be001eb7b871a31e4,
0x2f0e9868ab000aa874e93ae1f2b2957fa9637a34b04009d6b70eabf11c487b4401645a675cd0502c,
0x9703aafc47160569b5bd6758f1c43c050b5135a7ace7f704192fc7c66ddba3e90a4a94b04b82e62d,
0x4d141f09b4007d1ad17c5b17417669d4000abae9de774831e6ab04cb4a2aa8750cdb001229e7a,
0x1645a669f3ad818776a1b08001785f7cac000040176b97c85eae8007507c9b58f174569918b05aa8,
0x6744d1426d05299669f37ca931f28fa49f16b690a701ba6d94a6848732750f02393ec300013aeab9,
0x5ab562dc8162c3001de776c304a7aaa1f31605162d8e0585d992a8001a11e2c31005d7b6c30018f,
0x7268bb0c00aa2aa7cc5016a76639ee6305da3a8a9928da2ec3684781bdd57ac23161c9aa00004817,
0xa4c811f29277ab4a42c412e7508dce93c3c73800741cd0eac4001ed7ca8e1e0601428d7558c08e8a,
0xa35969da64a2817a2eb5720ab0018e134509b59a7cc171f1adb0c00686c316c5d6399a1426da3df3,
0x2c06384d9b45266a93a3e92a41cdb11d00e5df738002aec0b0aa8105ce04ac3175ed7ca8e18050,
0x8df19ec7db140067414b09de776c41e02a0dea65b6c5000851d5ad6a01bb0800048189e9d4216a8,
0x6768b148147967a08c3a049e0734710dda75b419a999b0a0006384d1499aaa1a1b1413aada07547a,
0x1642a0dd9d0516da981e66cab002560a0ab1104673ac51785f7d0851e887779ed6a68c16413a298f,
0x63d9d13414b099a779dd20c799eea608c3a5b4370f1cc780001785f7d0851e887191de7b5a976c40,
0x6e2bf0dc71a3c4769e906f5c12fe920ce9475ccdb049a510ab000ab780ab00040175f47b47a79400,
0x5cd680fdd4920871901a7bda71c4ab001de774831e6ab2d28a2ac1229dd49ea5c1905208c3a76def,
0xe8b41c5810de90705bb69cb5a48302fe9475ccdb049a268007958f6744d140b5b08ab0882509d72,
0x1e67b7edeca98230e84b1c56b61da7069440001229c176b4851e8871926a77a5c6c9eca99db12c23,
0x6b49a001dd20c7998ded134501759a5128f2689a000651d6aaaf1a87addaa1687a19e0001de77483,
0x4610445660ab000ab1190d104457809a0882509e765c9735a04d1403e0fc127044b9a99c21c17,
0x2ade5511dd194757c5ea7687da1e8669e85268000882509e765a04d048186685f7d0851e8876c944,
0x9427761720ea6e6f87d1c5a91e9f47a8481f400194757c5ea7687da1e8669e85510002681504eab,
0x762765cd725a03e0e8126f94421487191b807417a94529aa6b1325c001f1acc7151000aad4477422,
0x130717e9f50016d5b81eafc00acdd36f83fadeb30003a0b654acc006e01da94447d5f50002209427,
0x7d47d001f47c5ad510717a9a81205706d865100076c2a0ddf504ab3afc1467444101c07b5ec12049,
0x7004b12a6a6708705dad1f400775de20c799edfb08c3a12dbe510001f413a2a5c510851e887191de,
0x6b49a001c0704505100012c4a9a99c19c176b49a0009a1f44610445ae5e051022094275cd680f812,
0x65186aa6b1a87b9eba1478a1e86769e000022094279d9735c9680fc3e0494412c4a2699c19417,
0x7d4006b1ad1e1ed7b05b1769c6399ab0e9b9b68fa9820a4e92a42c412d86a641ba69cc0f0335ddf5,
0xa0ebfa06b0a02a608188b0800701be0eebf0006419ddb6ac2a0dc78701fb12e5c001f5190679b663,
0x749d3078510fe7c9700011841116b9269e0775de7d65c6b1ad1e1edb084b121d20e83b0c9c77d400,
0xaa6a676ea50dea90019a64440a141606eb0a19c60ec3c5aab00006419ddb6ae639ec371e03aa95a9,
0x93e470f2b00025c6b1ad7d2651e2a9ac2bfb08230a42a101756741b97000120497aab0a2688ac000,
0xd586714489700097015ae44063ab008c3aafdd274c5111c3f7c9949f0490699a7c2451daa697000,
0x1ab6a478b0800970446385213a7a7499ab10120e83b0c82a9ec677d1f1ad29c5b69b0769a5a699,
0xa6ec56aac6a0017a05996fa99a6ac50018660e9914a9a74ac6000781da6299852061d261a9aa66c5,
0x44b159d63c14a6452139d20e83b0ca9a5e29b06e9c6b5ef192c500013b08677d1f11704ca7283,
0x7b6b7acc4014c3aaedd2aa400a0ebf08c290aa8176e80190767d1ad996a95f9750f01b7198615ea9,
0x13283afc230a42aa05dba0076621856aaa6101756181b97000aa44c7c9f41906776dabb082a1e28a,
0x145ad7c064adc00062b966840acc007c9f41446419e6b6e017aa400775de972c5aa41504ec219df4,
0x6f9d30faa913049122b71105266a6a0601719dad97000acea5adea605c6f6b5e9192b70019167016,
0xa05996fa99a6ac500186b1a9908a9a6fabb001ad6a19d06eb70025c0882509dd89d97294d680e812,
0x625d3204210ae785e57f0bea6769d91da5c002bf701be7602eb200008825afdd8b1c00172bba0018,
0x842114ee830025c194617d1f17aa9c12057a6e83adc1504ec5b1ec808e81a018662185a6453a69f3,
0x40611b153f4fc004a1258c23c582c70021d88122488008221337ec50013b4f20884cdfadc003f8fc,
0x48a034a8b12ca25878eb50800504fc40522496c78c15258a3250400ade005040050542a0ec74888d,
0x5800008ccc9ee4fac179a89de77c2f33461768766a93f5054f509fe800de37cb14f206504003f101,
0x45c0045cbb8ba2d310bb0009437d4b850b2825178ba2d3114b0012849630581628c8df7f8882262b,
0x2c8ae001602ed0037d4b824ae2b80045e002221044d158262f400ec875000013c2ca018248844e12,
0x761de77ccd185a74fcae6a97a1d82f768ae000ae3f101489284a9258c2315891a8c9425488886624,
0xa99aa5b41b5ac2e0edd82b8001bc769e1dd09cb20018961821068b5a6594a69cc09cce735419003c,
0x4ebaae58e4245a1666d7c9f3acd9aa4c64a3e927c690a729b2b8487a994a2461a1688a19c408cb2,
0xa3c1fa6e9aa41cc09dde0f0335dcae00263994672ec009b450191f26b45d6741406d942c800054b6,
0x135681919a750180a0002b8bb9b450134b2a4c647c9f312057a49f1751adaa9876199aa701a05299,
0x19de06b1dd1e0ae00054159f27248308dd5775e01f4000a2841f5f5972c02b8447398e0882509e6d,
0x5a8232ec000c8290cd6a2c8001cc817acae001ed9928ea368b1f58a058ae6846f1e1eb776aa1f400,
0xab93a40000775dea91db0a837701c6126867a688a24fc0001b059a197c492b9de2c9c60b82c0f1c4,
0x71a799282e0b060605dc714bf402af2e0b98b4c12f2308692f26cec8721b8c8d822c9537e0b26c00,
0x7182e0b03c5f16a076b408d88710491f4002edad21cfcaa8ae7adf37b9a1a2477048a7a21b7a181d,
0x620b208c497109b0027663a63094cd42c40ae58c2d28a1f45d1558aa141926c67781ad7781b058b2,
0xbb405c60a4b27001705849645010003b0dc3c76c761909b404000501b650bb0017ca9ab405d6b,
0xa1a8545400775de405ad1906776dabb0a7b0a8371e03a701c6124337c1e91c5e40d430602b805113,
0x1130882509c9a5cd685c83f0f812511c6125156b4170599144c00190676e1f07a47aa26a6a2192,
0x6a9f3a2abd454002ed150ec370f1db5f07605c9b6807ca29f3af49b001c60a4b2700170584964515,
0xc8297004946917930142c9810489b0019166a85100fc46800076a6aac777c1170003b0dddb1d87c,
0x2e0b98b4bc3a61a4a80044cb271c230e96b4680004ac3604870ea7b44c0044e56775de26dad455c6,
0x3c40080e02535410012f4f0aa8761f486958ce964fc002e0b98b53c000c12f230869214bc00336c1,
0x8e507c1db5b43f21eaba40a76acb4a48bfa512a5ccce4fc8a3e5412e53ca60c13c6978c69539614,
0xa5517000b95011145cf94be2d8cd534861a44400842152b117001dd7791545d1a051949feb00687c,
0x2b0f9314c18c8f1001178851d8688a3e61b80d635954d5423a3e4002c0ac804ac0012148e3388696,
0x9e5694d725a17319067048a7b0c3f0f9e99a87a511cf92071a99aaa40b406692652942dc146e511,
0x455110009b1745b66a8f3c4bb05c1f080f977ab008c3a5ac9b00022094275a0f9001ad3c4cf08825,
0x3c4f1001dd45581af414afa4c454003e5dd778831e6ab9ededa9a8a08c3a106bd5adf4af8142ee4c,
0x269f421c646e1110028f4441205dad9f4871ea7b7b6a66a83a10041a2915094275cc3f920196484d,
0x1f1e476c710dda7718190cd6c9243f20c00445dd778831e6ab9edb87b68a0e841af5f41f11500256,
0xdc3c76d7c1d8bb6a89b0009b7c8f1454123e5dd778831e6ab9ededa28230e8401068caf5f4a2ebe,
0x1d9db3c4006684d26c2509e563e653048166cc6f7adea19c7c6e09b001dd77aabac1f208c3a125c0,
0x1028526c183e5dd77aabb0aa1ac1f219c230e9eaa2688a18f19b4766aaa62ed6b1d800405c66a837,
0x2ac83101ea7d19a1d461125f81d800218857cc9b002b46b0ab061ea6846120c0020c1504eb9650ab,
0x4441226800106b97b47977656268790009b1d5f4106b9af1a876a85a1883000762b89b6b01504eb9,
0x3d9014812b87630499110021f884c04040047120868f10027a6e0471f1c09b0370f0145f09b000f9,
0x930a830a20268005a96b338a8504fd87620484c28c117001262fa302f8004410f8ce2d49915000f7,
0x6684d269dd7783a7907169e850668675ccd26ca904987444f1454be45c142aa6c8747c485db8c037,
0x1f16b9b0144440092c3f9203c702b811c149296b048c2002911369092ddb0fc7c192487843c26c00,
0x11c28001de0e9e41c5a7a14192fa8675ccd26cc2446a729d134fc149b07c76e94a42921c4007f2a8,
0x1da87155f220c797d0871e9ab9eded6a42310109a3013a2a8b26a8fa9871094273e5730483f9a9bf,
0x74dbf0e4790003f0f94411e6a21c67758760001805d730fc3e5104811e6b1c4000a04210d0a1f44f,
0x1005615eb97b66a5cc7a19c3f75876000765cc1504eb9accab10053134797c8871e9b21d80015448,
0xafc3977c7d002a97c9d514c787b47c00040158577b66b1e87705ec06e0677583d0e5d31e4001d98e,
0x6707d001f47c45515400114427c47900076114421e6429e0711f46c21dd56e0641d800b007c121bd,
0x14c4f144837d057121bdafc3977c7100045ae59c5cc4a0f9c020c001e455106b95cc3f0f94411c4a,
0xe83977c76000761c6421005615ded7d26ba384505e8d6719612a8a6ea8b1c4001c47d1a86b7cc50,
0x1f06a1b1ef754641c4001f2c0121be0e83977c7c0026a6708719c18759730f47d001f17d06a121bd,
0x14ded6347807db71f00011c58701f27c05c1d8000882509cf95c8121c4431104690a78138521d87d,
0x441f04e7bdf0a706b14e9bb1a9a132997b59d1e015085a4974671f00060d8f1301504c217c96d,
0x43e0426c00876205609a0022d8be9632a95884870027f5e06b071ef6de91a3e9020c00050156747d,
0xa56964440021d482e8be30a1f268d34da103bc003d8ff26cc2000c53be322f8008bc873148700116,
0x88d14560c3884d38a93686a0a224e4000873bd482e8c2390be87cd335212390003012988cc388634,
0x3900046d2956cef828dd450dc8da33315130008941e1c3bc005bd71071a419de3390c05691b56d11,
0x7582d1d800a3c1d07e9064291a49efa506b390e4002529606744c00390cd0b5d619de344c87268c2,
0x10ac01da7a748a90483a0c87c7004c7c8537b47820cb7050151f59f42ca844cce391b76d81c19d6f,
0x19dd6948331f16d5e01e0e83f631d39b483000141f4441f03a0fe461f00072d6f0d42d9187c0010c,
0x468001119a6384e45c007c9f01205c16dc044c0014c54160831e1ed7ec4819e7520c006ddb607021,
0x7d083000451d9f41d80046845b0076701f1112bba729b4680045dc06f05060d8c15e8a7b68ba3a8d,
0x43c830021b869584a8003d8ff871230009a3d8ff30a2e47d34871200028a07a8b5adcb0e91d00083,
0x9fc142c91d6326d7483a5bdcb336a30d46796976954ce2a12046d274a55b48d2a3e20b375468e60d,
0x224f830d648610124cb09d2293291a0011a121eda3878a35b76d81c0847645c834344a7be661ad0b,
0x8354830c00444c045a2330d64404d4a54b089296838f353e3d30c0048087334fa4d8c25bc9b880ba,
0x3e15857964860935163b9d0e332a178a4b024c004691b4a52330d6f954cd5695b4a8f882cdd51a30,
0x420f8870930014f529468ed110011643e368e8c53cd01890d43cc00480873e936458c22e89b88089,
0x34e122e8878391b3014f88e2483d5e3c8894ee2630c0030d7624d1b4a4c048e235615e590f34460d,
0x3cc874590f818b08862232934492328dd5e3c0f286e2c5553b4da282c00046d2948cf300101350b0,
0x5695b4aa308c8f8514ca8322135093000f63cd374a88747d0f8ddfe3c8dd8d4c30001c690c33d8ff,
0x236315018d295a58be00092394be404d4a5609a59148d0b000093248e52f8b05be55334c32691b,
0x3cc8743cba30892396127f8d65160024c002c08787516490be2c00046d292c0be4520b420f8870b0,
0x24c67759a40b41c5bc93001d25ac500758c2c00072c35a2e5aa28ce6326d748932a08a4e9762c0f6,
0x121eda3878a34937d06775a5269033070211f27f5e0447383a748c300046436b99fcb7050b22c03a,
0xa4291a49efa529c1ae9b328481d9fc30c71000ca7ba7f6f28e0528d6128ba28ca0004473abb32800,
0x1f0ce0e8a8430e41f000114932c27b0e87600071775de1b06876c2a0dd1314c541627a2a41220e8f,
0xa4692a4e947bc831e07c1d81c7d1a419476001d57686120c001e0767d07d6406542e6d75a527499f,
0x7d1901de6d771d21f0c3000681e1d9770616901c1f1c87343612a4624c000e82d5bc7c0002a0de90,
0x6942907cc3328001144ab1093000b7050150827d2c87624dda20c611cc236901c30c45129d01d800,
0xe8326997807033000937d0651dda67701c084ca1e0c30a43394833000c31f01f721760d8c3001d5,
0xa9048f91d83377e7d728360c01fa2e8a2adf4195a6070215d833000330de7f11046739f474865,
0x30c253e43d0d170060ca000321f07c001c874a8bb028a658c30027d07c173e64a72ac0a2d96a2876,
0x2f11f87e2e2b10f2b0003ccd48b90f308ac22cd62f154884d40012386d313580047d3448cd40007c,
0x9c4c543cb983634464ad000d68808b4149b8722e4d0d60015e4c632870c52b67143cb98b4d60011b,
0x6017194615cd977d03e2d01d1190d6be7f1e0b7052599e19e42cd42b0d64a61c2b5054221b57a32,
0x81956401d9b59f31400328ad30c3a0ec3293578116c00501567d95074ad000cf0882509cf9758a7,
0xe8e5001f419477314ca698ca000190699539000a001805a8165d907581d9b64b9283d3280005015,
0x768ca000451299c2b400a3c331d8ada1686390ca11845ae4e50882509c835cc780f6590cc0030e4d,
0x7702a30c000e4315bd0f0002209427755d65c8780d03d0e67874d70112ba3c800a14e4a19b71e06f,
0x43d1a000f21f119001c874a8bb0050a298c44400759dc0a8f2000ad7d0651dcca3c8c3ad50f77dd6,
0x2850728647db769068185da480001e06f7691f000651dd1aa141ca19b71e06f7691d0011977c2d,
0xccc3048f94451d7d046116b9481231f1df0b50f0cc000c87c24c2a75835186551f000729c90e923,
0x5e02a05483758681946144e5514c540d5bc110461f4930002d43c7c00282120477c853151eda3a8d,
0x30ec010059668c30002209dd66f46515df443c0074ac045dee7ce8e4468d30c001f1df0e83b0c975,
0x94275cdbe6f444ae8c300043151f344c0030c223e50f0484610445659ee6ee8aa3a8ba350f001d2,
0x1185263d8306056000c3160567c9f31704645c5266ec063c2174dbe088230ad7f30c0043cc30f422,
0x101967b9bba2a8ea2e8d30c0074ac043c531411163a8d1128e7b90f001f27cc577390f00058159f3,
0x7712b0024d72412a2d84a29270002509d72474000e43a77d0f000c31590f088273e5be6f412b0044,
0xd9859fc180ed744c4000481c690657c5f4a7057a6d86a6a994bc0077c3b9fc1449ec0702700a868,
0x4c4007cc537ba8ea352b1f02d0c51f4c64d725274be8b050aba292700045b012f9281d07d955c414,
0x67456000557dc65154004c41863d9d13a99a6a9ba70557bdec1dd3400183aec4ea6e9c155ef7b077,
0x66c5c4d000100537c9f31719b6641a49c0015927110467393414df2171f01a055a729baee9a06299,
0x44119ce4c412154587c9341701a6653100055a729ba6a996559d04c55000557b06832855001f2,
0x1b83344cc343d1d15893a168649d317cdee1611f1544593412480330012f934cab0077155f415c55,
0x24c00049201c40011845155de77c6e1f1eb7cdeea2460a224d04920158000ec3271c55002871c46d,
0x7bc77480009e9dd04868aed83a6c4ea71ef30c001b9eb7ba891868ea228d4ac7c1c64d32ac01a1f9,
0x1f5c50497f0d42b0e17920d7804c191a18f6dc4e1cde94ac000c83177d27002bb60e9b13a9c7c5ec,
0xb012b0006e4ac937adf37b851a26884bec01564377c2d24c00715c60b8385bd7f1c52f0004473920,
0x8c120ad7f24c0043d1d1592724ddd7786876c2a4ac447392030dc5048520d58f5e41315800156bf,
0x2b9eb7cc61180517e5d31a02b6dd7f0841c62d2b001dd778680a9db480001104645ec06f92074c22,
0x7cdeea24611428ea218e6318aa345da28710668b691bb0582208e7d5fc2a4bc006f82208dd24806e,
0x7742209427475bb5cc3f0f8357717c1a4149fc56000689b58e6318a174197b5b71e1310006e2b9eb,
0x4ad0f49d1d715c60ec2e0e1de5bd7f1b812071eb698614ac00b0059668930005624d2bb02b94bd31,
0x1a18f6dc4e1cde94dc0060ebb13a9ba71f17bc651a1f74d00074dbe088230add25fc52049834bc00,
0x24d2b4bd0f49d1d7153730ddd1486863d8376c13048355e456001340497f0d42b0e17920d7804c19,
0x9299d076995e69a0d835a6ddca70687c5f7194c300022475be43d2b0018f60c1824c00158401047d,
0x8069f4eaa08823057937000db39a028108e35d07402134bc001104624c52748c343d274d1c504818,
0x8d63057c95000b84f0b98b8bc3d21c3bd0685aad40cb90012f4dcb84f22f8b8a14bc00808aa35e9e,
0x659f690b5a641b2fc1229e9a9f64aa6c51a729d63e437c5ef42c40431ee6e92f254b980a9ea7ea0,
0x43d277183b0b9de77d725bc6e2b8ce7adf3185f91a0951146093412071a425400714365c4132d01d,
0x8e132294988f13f0015f3a0f49c61c4008e3a0008d63057d3b000cdab137001a4608130658b4bc00,
0x858a241903894970008a23a205613f2f21f40ca5894a428a3d8ec97290004c8a58f23b51ca50021c,
0x4c0a29cc97000978c89d28e1d2288e880a5872252f10387c97000a44009a875ff2349c260979ca11,
0x25e358c0e657a04881074188e4ea0a845472380025d5e3062087c8d2293a40e0a875472721141a25,
0x7fd585654651e3f25c002e13c36cbc3062e8c0f455e1c868d84da1827000238db2e48e002022a8e8,
0x67cb52fd375ca433390c25def272022a936875ff55d585654651e3f25400239f1272022a93625e1d,
0x6f9d208ccc4806e2b9eb7cc61180517e5d324c680ad0b101dc7b8364bc12060175e58b640b4076a5,
0x175ce08827475bd43c9c0018e11040175f37b98d9f590a3a8a1828da2ce5088256e89c0012b30c95,
0x1b865980a20012076dba6f02c288000481805c9c1a46b1ba6d7bc5b7c9909ac6027000270507c9f3,
0x7c85d16dce7c1f31a4560005a1418c63813a2844175eda3a8da2ca21811148ca2001907d0201dca2,
0xd42b0e17b5b41d270007c849131f0a4c69a49f3a4044639ce149d27410f2540015895b009c3e4a2,
0x7485528c0017450638a20010f93455779df1b8ae1f1eb070616905500044119ce1f5d243d27741c5,
0x290001244c288a312c516398a11040632b90741967e7992ea5050680e1ef7a5db1ac61698a30009c,
0x169ed4468ea34aa0004b145f46398a11040632b9074196402006ca4481de5ad6d0eca50006e195a6,
0x688774681c5e4360d5dc2e400481dd778680eddb5b4350757b29400294aa154442718e1389c001d2,
0x9e0b90002007d939141a2e40043d27714a50807d9f4440edc6294002946e194a42e41d0664429400,
0x5a4c3000b9775de1a1dba4038a45c67bcb21ac149fcb90006e194ae690b99f590054139fd8d0f040,
0x74c512e4441f58f04cc31b865291a2084773617908c3f7589c000360d5dc36000481dd1a1db0e035,
0xa243fa21c4a18a3002c0140a2640aa180a500044119ce63dd2144a3000f9254a327045b01f4295d2,
0x3b0ba7d5d04913038710a5000a3295d212c5174d9063d8b1244c102856301d9e6a51a0387a5dc,
0x9528d0f49ca52e6c01418e71c4425400718441187d63d9d715781441a92a7a0746e5e65e0d8b9,
0x2945a140a26318a64019182599acae28c007c9f3124697c0a5000441198f1404d9b5cfa4e90a48a3,
0x1047d9fc691adef39400908402e58c130b9002459301436c00640451818a3926b964ae2e400b00a3,
0xa4292a4def7a46b1cc6f979b30641d64895000a536c1d2e451395979ac402ba782e4001244c65840,
0x2a83d088f975812aa46527000a3c9c0481805c95094274757343c3f0f8a32e4441187d63e78139cc,
0x12084a42a8001484e666992710f49e9a475c5a6e9c7bc6877483a042ba017f5d4a40709c001d3,
0x2700030cb908c3f75865190676e0c3000122a8c330c0043d27475c52e4122a8c3394005fd790d4b9,
0xae8e50003d0f9d69fc691ac6e6e1f119cc300044119171f6c0131f27d09c63c13395d330c2509e42,
0x1006b0d5ee7ac6f964e836c1e6564114435002c01418a904193a000180ad39800054132acc3745d3,
0x19df41244c6698c1006f00065190676e06700022094273e51d0490f395730f43e398c30507d9dd7c,
0x98009dd7d1ac387adc6a2686a20e50010f49d7f7183836c0074dc549cc3000b908d0f0fdd275851,
0x36dd21458f62c40a14193941406d900986e2b9eb9fdb7184381a17f7542309800779dd3f0267c46b,
0x7741c1b8ae691eb1846f000e609ac016850289316298cae5f4641dd06465058ae69026000c31bc13,
0x9fc1430c000841c62ce60010f49dc60e03b5d5de070db394001b8ae7ada4184db002c0168504c58a,
0x2549c29435098121bcc311460155d20980030ce574851398db779dd1a0d86dddb1e038791c61acb2,
0x16dc19ac601580019df11e446106b97b173a38700fa8d7ac697bdb5128146f0aba2e8a0d40015a82,
0x138647bc26000567f6797001d12db37c47a15800159e57c6421904d7bc56000417b0707ac697bc4a,
0x7a4706cc1d065b9650140d4000986a1b06d77422094273e5d504835060175cc3d0f85611046909f1,
0x71849a1991a14640028f060175cdb30f41d0d6790d4001e8707a856001e59084f1364873e90a4a93,
0xd400701447058a180a205a6b1bc0012cad190001583519df47aa89a20647945b668350026f0f9c0,
0x6a1b06d77422094273e5d504835106b95cc3d0f86f12c64658170766b9e5b92885d0524865019
]

private def ch_3_1 : List Nat := [
0x968cd4ed0055eaf8693c2f070000707767a1a0607c9f016c5b00022094273e57305c3d0f8a31bc70,
0xa1419a2c76a18db29c700882509d1d759730fc5b0024d48d8108c142fc8375a7f1a03f0dc3c5cde6,
0x62a880768592a8609427719730f8700005b1b8ae7cdeb7b860140a2a2461a399662a88a34b4a281d,
0x76c4b0ddc016c000882509cf95cc3d0f86f7184a295e913e8962a88a16861d8007cdeb1804fa2596,
0x1b8ae7cdeb1806165a4a7e41e1a1b71d800779dd48068701db0dc700028f16c701a46e1d9de9e920,
0x7ac601864d7542316c000882509cf9755730f43e1bc6e185eb1bc001d82209427701730f87600070,
0x154004c66d6398c1741d7c96d180141556b154001b8db7cc1c13d8a1900016c641d9311bddd1b9f3,
0xfeb99f9903f05b0010d106b916c123e464779dd4806876c37155c07184a295e913e8962a88a1686,
0x4806876c3716e6d63840176ba631316401d0816d16c00701c6294b213c142ed8a638e65ba4fa1440,
0x640196dc1736c64001de775201a1db9b43763840176ba631316401d080175b46400012190f9779dd,
0x402af2e13c4b8bc3052a86a312348b3b09682a2f37c6f000641b8ae7cc4f2885a629f47b6b963077,
0xa1ab9631ee719c52d0190e0db29c166406f6dd7f1a0237546f0001d9e4687703f90dc43342d604bf,
0x71a851028663288066897a9e93f2917b6901e28f6dc640006e2b9f37ac4fa24616298ea228542c40,
0x19e857aa86a26881c0001b8ae7ae781844075ab90fd731bc001906f779dd1c068295db13c376298e,
0xa26797a4681c0001c03e715730d01504eb9759941006705a789bdb31e070001c0718a50d04f7598a,
0xa3c1805d730f83d28dc1510a26407600070060175cc3e701c62944f6298e6428510049a198ca201d,
0x10d0a0d45516c640882509cf94746f1c07619c3f0d17370ab313426001d619df42885d295bf19c00,
0x1ec63a49d5a402208dd00a0000040200c040140601c080240a02c0c0340e03c10044240a03309842,
0x47c18362691dc550007e210667c5ef7dc77a09a2a06800d40045d8ea3c52138287bde91c83300293,
0xbddc9e2901ce917a455001f17a87216c001484e74a4a07c1d5e435975b40ec2e939721302f4d1c5,
0x769a68a9b1de9c7bc67001dd1a1dba42917bde91c8640006e1546563c130617968877361d371431,
0x4c7074dc50c455000360fd791c0007bde91c86f0002315455000122a8a46758f072991484e649d2,
0x4ecee3aa1a8751c344d2800d94422d1cc0021068201b619c00a3c641b86519c55755d61a06f1398f,
0x1d8a1368e37f8d134e1f1e00039cee3b61a86d5927a1c2ce07344d22422a1e0008ba2f8b4a11d800,
0x4ccd0b9799765e1f9f7a0a81a01a21e0e13807320c001e0dc3747639cee86a333a478000788ba2f,
0x1bc77154005fc2b0a9d37143120c6f66477a669aa6e9c7de82a0680291a20788b0004e1718f70cb6,
0x22094279e24220074139d57a46322c0015467776791b8652a1d508ccc22c122a8a463c1e139a2,
0x8849e0015d572242700082a163791080a042c496002328f0ec51e3b25400521494ecc68c63757c90,
0x5289c82caf4fa212540051cde8f91080e042c49c000883dc9e5709c8853d4b623220008ba2f28567,
0x258924ee08318de8789d3ae36270004a91e470958b87626967441184e20588504254005695c25492,
0x9b46f9e1f863c59338b604caa0618d688702901f5b43c70ccd0b56b2d41b6c490220952353a4093d,
0x240952353a4093d258924ee08318de8789d3ae36274007746419e8f190001b865755d62106820067,
0x1a596c180b17f284002106820067975b4362787e28f0601f0f0ce0be90291c3765dc3342d604b5,
0x7d7f2e42c9747e7b0a347c300be7c74478384d93813b3b8ea874d134a00294009e2670bc1b5e0a3,
0x602f6659b5bc1a2b400a444e1658f2d8132a98d5e49d295720bd6f7681b1c87499ca5000cd284a8,
0x2e00096cad6758f148b166da607c12a024ea0429a09da7e0742b4000781a95d780bcb10001368a57,
0xf0b82ec19069a267599060ad0016f0bd71079a56c2801d2817e2822ec0066da60481805d8f93852,
0x2e5ec2d41a0b1092c57874478364bc3061d880ea4b2301e0003b8ed8c0c1000d134a002f0005c8ad,
0x1e19d63c522c42e0b1cd1e00096cb107a4995c360adcf2c4002d8132a9a26d179284181f8a86657f,
0xcd0c16c8b1545e17c641b86527023330a51bc7b1dcad3347866e7c698b80602d0a98f7345215400,
0x66df006063698df0005e161d230c001489c9782d749cd9b450a4d9ba4a8fa40b80002e0b1cd27000,
0x7dc5f37c001f872769b1a1a853d0007c5ef7b0773a000095dd1b8b86398f37c5830c9c0b65e39400,
0x9e02737c00394df1a46b7bc69000f47c5ef3a29318c7714e927559b37c2208e8f63cada4052121d0,
0x774a4194a7a01d5a0423a09f7178a50a80090827774a4194aa061d508d7f2e42a70c2a0006e209dd,
0x7542333179284a820c5e294830026e7dc2d0ba8211e81a01a21dcf2361dc9388328d1f20c000a825,
0x67599060830004e1718e63d0c04c2a084839082777465754235e42f7696f1d01a99c2a0002577465,
0x7c42a1a5ef3a0631dc537542208ccc7748328ccd1e26e9e42e07a5d0d42a001722eca300019069a2,
0xa5d162ea988d1294cc9a8823e8a536598a686237530830009238c9b1d8780009c0b65e1a40037cf4,
0x8d9162440087a283c2315315150e0580c91244004d4f6268c089223598a30009238e16356952be0f,
0x998c55e294005315150e0329000882233262e8dcc226499000a34a91b5591e245245622327e2f,
0x2bcf64060f310ba2ee3759a23880c02440053151864bb000a429a312955e46e1b2bc005995686ca6,
0x324e50009238e0a8591451695a5e988d23349161878910009120cf63fcf31e083000914d8fb84cd3,
0x4f49184e11820d535cba514f03d9013122e8d4c0586243c800801433956155a3089cf03c0008de24,
0x2293a4f49184e11820d535cba514f03d9013122e8d4c05862435400340390ea5e7283870c832293a,
0x698693c9e35c4370e1c33548322507298d71e11b4a4ef0dc002bd3635d2a46ca554543814d70008d,
0xa16861a4007bdf0a707214c58178c3a6db1a6a85a6686675d92d813062906d195b1a922a42112294,
0x74c59635c807c900bd772203c275c3340cd2553a4f502258924ee08318de878ec3ae360dc006c5d9,
0x7bddba46900a8000de911385ca418f24ddc76cb604c1811db41a472185f199da62a8b5068701f0c3,
0xa1a870cc5f938529d98f2845500084201ab0dc00156870a8841a08019e789a28f09cce430371ac6e,
0x5fc4e24c6100279154631966d776760945500256755dd08c8669412a0281a09f61d1b076a8505829,
0x5ca7c334610add11a05213a4e07d992d4c1488bc364da1d8680026160c93068166658d16468001cf,
0x7fe3153883000e73b61b8c4c753a1c82cb31e0001d89e440d37f86b001f77d85e17c74768290bc30,
0x33473384dd20c883b8e72821b89cc734a1c81cb3224001d86b4413e7fa0734488000781da2e4415f,
0x38da61d8ee39e1b868c73a61c8ccb33760b224001a282a0680689a66847747def3602f0c1d15c9dc,
0x348c73a61c8ccb3376072400022492424e87b04e170779da62634d83347447c1f9842f3817f059d1,
0x89a1b348c781e1c2cc6800109380e87b04e170774e661634d877016744e3698763b8e73b62686e1a,
0x2d8135e489230ce9e1721d0cd7683024068a0a81a01a2698774e5ef361dc74473384dd1acee39ced,
0x698330019d63c52139ef3a0771ada90d45e17cad2e09c2c4350001e075a666e8016a817de821ac00,
0x344b381c89001ef3a07768018664b5304682f21d880ea4b2301ac00364da1d868000330d46804821,
0x86a32384dd31cc827c788708c2ce2481c8f17c001a0893853b2f0ea87468000768b8dc2f4cb7fa1c,
0x2d81317d79048216985f0002f0c2475c85e17ccd9f0211842b7446b1385997dec6346839ced3061b,
0x374883b8e73b61b31cc8870832cd3981e2634828001f77d8747685f63c351484e9b5170a28f0a000,
0xd4000a28212047a0680699a107874689da1dc297bc4e9d98f334b6085799382f0c0d8771d11cce1,
0xa0000bc30360e05f9d10b0e397876084ee39e1b868c7320e9872332ccb53760782d953f88f4a224,
0x9d82800256755dd08ccc218330a0922d1093a1ec1385c1de7663e62634cd2d91f07c355e412085a6,
0x976540b0306758f0684e2e028000136d077770305e412085a60c0007c4552a02818c657bddd13825,
0x3d2870cc000a86c755dd0883000037959dd0a8000a8370a07e1fc723d1a776a8716c8b7746575423,
0x3769da976a8515a86a1c350018f138330c0631bdefa1c6a1fcf40dc330006d214750deaa7c5ea,
0x40110902643843110461f4280cc13138301b4851d5f10d47e0a000188660d46a1b0df7c5b41e84e,
0x448fd8ce1d484430022e8bcf50d400499258c03300001008030100501807020090280b0300d0380f,
0x428546624f1010963a473382f5e571048213342e0b189a9de8740f14543310c9438835084007fe02,
0xc256754851d423331da08441116b9aa9a87ae85a1e86084007aa87a1a856a1a7054b604c7e7c479,
0x7e44f2898b640160d400106b9aa9137ccae181a1934120cc0018866769ab69c82a15eba1a870c000,
0xcc3544c86206b6aa9a104eb9acc12164b99bc33000ae68680a06820d6b91018e7e04f0d400aa9f3,
0x1f45772a8b0be8a5cab11785063029001a6981a507848661ca1782fac97210c002187f7c43500042,
0xa06827dc5e140a216ab962d900582900053161eea3a8d0a412a024da045ea09f90a4006851f0a443,
0x1167bae47eaa9ec7ce8e1828d935c904a8b6868a47d8c0bc505cab2084000d5f30a4ae7ada11ca80,
0xa4000040200c040140601c080240a02c0c0340e03c1004424098280dc300aa567542108c330a441,
0x63014141a3ac91f5c82f0a80010445181ee9ee4d7268e1f812a368ba28ab63014141a3ac91f5c82f,
0xa045ea09f90a8000a85e30e707e43b0b8485c9ca0bdda47d6f1c9a468c1a0a8009edc91fa8ba2998,
0x17a6e0b9725bd710bc2900280a06827dc5e140a216ab962d900583000053161eea3a8d0a812a024d,
0x74dd264c360fc51079793981e001d5088237746d1b9f30a42a2b9eb1c83036da30501a9fda56501e,
0x6800070e4070007bda3a441aa407c7701a000641bc6ea45f37ae901c9dc68c1406a609b07c1285e,
0x9b023051d62c03906800068c374ab99b050288206401a0001a1f1191c9d6771b10ac151f42094457,
0x1fdefa469076ddc08827474397881c000f96901e0686e1fddb7be90a441a001f314c580701a1167b,
0x759565e9915c48a69f6a6e9c0a8009ee6c658230501d759810e42a0002209427759730f41e0006e,
0xcc310b5c50d8700764a145906e84c0b400749be1444c64033000390fdd30c00014c580a85e30e4a,
0xa09f642c3174a7774c512d47062d902d08e2fc2d0007c0c5c51c0b40764a67c512d5902fc970c400,
0xb4401f58f7da7f1444c0f24e068007b82d0b4009ee6c0e4149dc31000454305e1e430960ce0b681,
0xa401c000292106c1ec8019e8f0681229e8006017071f30782a1906f7ae911ca90770311145e0c258,
0xa82a00251728d80b4000c83b78c2a001ef1e691195dd76c67a428f0a4001b87f209db7bdb6a468f,
0xaf4d92a46d1e264a52695e50cff8ee04450310019d67c5707c2d07c0019dae774ca1c4300003a,
0x3e83600094248d70d4000c49b38e2d8b8c40c4004d8fa2bca4248e38dc9b3122d0cc0088e2459832,
0x2e8e52ec31000a60d436264335609a0c4ff0c4002348a4e8d54f4942460a844980dc0046d294aa1c,
0x6c585654380b290130a970e91a49caa50315c96808c13000ce0dc314d4f628c324d8c0326208b966,
0x2f9084511681c1f0004543029a706aa6df317853160c37ba9aa642a0c28f07c152d8130627f3d069,
0x610cd7f2941965a3382f954294a4f307cbe3e11445a0707c0021d1630a1d2f9240a40046d293ce1c,
0x14c5842c577ba8ea341f939960e81d6041f000a9048b00a83948c2d7728b3610da428a5d291a498c,
0x1b465a19f3a1453161ae6bc200759563012140b02ca700e42e771740e0130006c200677ce68a3c20,
0x9085765d90074456be6a1941500050512791201d65c150001c7ae8704e7b9b0232dc140541f775da,
0x2dc143159e434459a8d42b0d64a61c414a686d2a579368c4a40540076a860d2856b81805d730f815,
0x7701c00053160151b08019e78a3c1805d0b15d7365c3e0fcd82d01d79e596f290392917bc7f7b9b1,
0xa46a1fdf3054007bdfd134290006d1b9f3080001144a9a9f01b41f0006c19df0a3c18a4573a403f,
0xa41737b03e0fde71584512a6a7046001800a1c15071daa1834a15ae060175cc3e7044811c1f64020,
0x3c1004424098280841a188631981333c22094273e51d048a70546f7ae911b87f209b89e28f06040,
0x36c600599001c00188667ac6e1fe6a6e46006d9001c000040200c040140601c080240a02c0c0340e,
0x76dd97703401c006901e758160e43f604149b06e9e8606424b1740800279288077542208ddd9346d,
0x1802b7b9b79f87701c0018863199eb6e06e02000a3c1d01c841b07b2027b08c08189eb7e86ea4690,
0x21dd2106c1ec8019ddb6928f18a907ea9101c001b4db0200001c67021d5088237764d5fc6d1b8ae,
0xa4690020000040200c04014090340e03c100442409828084061085413d8a63840ae58c06407048f9,
0x1c08094273e51d1ec1c0280000803010090340e03c10044240982808407081dd1b07b19df076e8f,
0x5c185cc3e7044712dfaa4449a41907704d15a796c81d004000040200c040240d0380f0401109821,
0x10050240d0380f04011090260a0210184201c2002022094273e412029d518863199da6e26a0d28f,
0x100803
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 819 60 0x315890000d56a4000001a90000006a4000000000000006a4000000007fc60208008000100000181000000200000e288800f6080002b38024830400006ffd00023a000002a1004288006ff809c100a7ff80037ff7eff800000281080788007ffc49c000e7ff8007fffc2fe8000002f77ffed8000007effffef8000003bf7f7fd00000000b8e852b39d000013aa41213bd00001a04818909000012521197f7ef000003000838647fc012500593bca30005002210c3ce1000100220047ce300010006504300003711b02694b022000000001008003cc010003724300001924e804174400000000041090550000400c010000ee7ffbffffff80001c869fdddfff00727d2de38700fe100699c0074a03ffff
      ((0, Nat.shiftLeft 1 3) :: (Nat.shiftLeft 1 1, 0) :: (0, Nat.shiftLeft 1 49) :: F_all) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x896247501504c571485689891785e21d9d50981fa39e70e88d764256c45e7c9fd0c43880a160fae5,
0x1c625b9c008ba2b1545717db204da20c8347e43984e8e119ac08c1c6eee60028c744320cc751c5a2,
0x4311613ba800670378583e6b0256edc2186e900094242b4884531b8436d9ac0782570ae800075,
0x9e462bb00015870a1eeb001a20c8346a2ea6b01c670376742cba057159c4ba000b9dd274ee9ba2e8,
0xb7da385a3209894241e8b98006c9b1146ef001b36d451bb8006a03d6701ebb0536cdb5146ed00287,
0x6edc2186f0002efbb860ba000b9ae804eebb9dd3091acbaaedbbc6018462bba09b703bb7613b7838,
0x8cc90b9800bc85215870802f2002e774c2f0a6f0076e8081a30def114c607d2f2001d06cc6bbc400,
0x1f47e8bae6002e51f47eb9a8b1c6e789857b94000c031b981568832baaf28ba2b154571b2e78b5d2,
0x689d405413af2bd84211bc893225e18a491bc8008ae2eb3491b31e1b2c767662d0901e199b3bc800,
0x2547d2168c750320cebc68abd0541384493225e1780900762f6dc68bcc0015c52b9a8c744320cc71,
0x1981fbbaf50028b1c6f484e8e8403e098229d5a3144419de750003ab32cb76424bbc5f179f2bd000,
0x1a266830bdc000d8320d1a8bd80004ef508824766f5002ef17ee68b9d1258911c5e1750768bdd5,
0x7dc00bd6f70d832baaf6a319969c7eb9830070551b19c8b43768c2cbe1d28cc90bd4001c47678ef8,
0xb9830150551b05f6c9f90e68e7ddb11a9b60a42a74da31c437842f20001c08d9c700370a9f77406a,
0xca8c6647d0c2ea801ff1b9b60a42aa45d368c3f1c438842f3002f2bce2bbd415bdc320d2eaa3199,
0xbdc360caf6a31991f430baa877fda71b81c6d99cb7037b75a3806de0b2df6e22a1b2f500015bdc36,
0xb7e2c8a896b345f9d6b60e02b68db1001990c0316b209bb6dd74ede1d6df8b2ed00022091d9be400,
0xaf61124c89785e024091089d58a22907c6c729b1002f96c5c66cc6115adcbb4338243bb743c84ede,
0x896be166bd8be111d890786750005616c5c735b3002e5afaf2190651a6f3bd413bd9b11f485752bc,
0x1c5d49d6bc9d40014856171c6bb4002547d2168c745d40cabcbdc1504e7514856171b371822b9400,
0xbcc3a671a80f6f5002b66a8550f6b3bcc001d471b9c58164641962f715c71d81f0ade3bc80074475,
0xf9a3a52b384e160988e1543a79eb60aefb0019c6a03dbe8001605919065715c7078260ae8e75883,
0x95cfd0026c99920b0e55b0aff002fd0defb68c83099d6bf8009edfc1bafd0003911a13bf0000dc3d,
0x523029b269443020010a43244c080047d1c94b01000fdc0266bfd0cbfc00425064423cc00003f4f9,
0xbd4001b8611adbcc0c000f43ebeebd84c83afe26b045415680a0d4dc06ff4892346e53948a6950b6,
0x9a510c10001c6e7afabdaf1d6be028c0800bc9d3a2c300c4f36b2f5bf3037f03d6a0f4bfabc07b02,
0xafabfb06ff3812248d1b94e5229a542fcb6c110a43245278d49aa6d6098341b007763d5c5710026c,
0x20c71209dfc140087611252fb0030274e8b0c4f30ddacbeda3bf03d0f88309a0884dd6c06bc07abd,
0x31bf3060e03ab330568efbb2daa20c8279c2bc140084e8e0ec26829bd1ab06000380e9a307efb,
0xbf03d7eb060e1d38401e20c8277d71000333d171c1a8b0c7056b171000711da10846cc242cb7a306,
0x58ba5bbb9863ba4002c413be6f6bb6751faf5b9a2b150551b05fb362d6fd71664300c5ac6a2fa,
0x25305162e9b9dd3bd400a1c53175ff8b464bc305000831c621881d323ae9a1c53175ff8b464bc2f5,
0xbd7081c5d3096e9c16e9001d6b2c23b3305b3458893080028ebd423bd40015eebb9b07002f575de3,
0xc01c6703768c2cc1ee9be1d225090ad22178c5317439209fa8a85f17ae670c62192015c4008583f,
0x2f7669108c3f6aef50027aba461181d09e800b9a2b17ee900171bdc360c834bdaeaa319969c7e,
0x842beaf6f50019c0dda30aaf59e83984e8e0fdabc16e68aee9150551b1bf7ddf7002f019458a0b05,
0x8408388494c1708c25d014c607d30a0006e185f4c240016065191c5c2000b9a2b8b46cc14001c6e7,
0x5c4007debcc28380e5a30802a6a42f74dd9b9ecb08eccc22cd8adf700213bd5d37482f0a41d6ac3f,
0x1c05cb9a2b8b85e258916e21c06449a39b1001b1b9571056f70d8320d2eaa31990c1f71485617200,
0x7dc61181cf0681b766916e04216e0ea36241f81f16629a7dc72201c08e956c400b9a2e870917dc00,
0x75ebcaf6be8989186c762360f11c40881b10008924e2986c91b9400baa027d9b18003013e8b1d471,
0xbf0b0006e1ac617db0a00071b9e0eafabdc200014c607e1f6146e500057148566c47d2160eb95d2,
0x6b30e00069191cf7fedc06add74ede1d6df8b30d002e7709d30bf0c002bcc220b74c300741e6b1d0,
0x1a0590ddefc4000be08fc3c00b970ac2f0e0c28b1c6e783869109cfa441ac2c00c36e770b0c74c25,
0x5419a2e8b4912521bc48001d471839d775acbb32130ff118bf1019b11000762421bc44008be0f,
0xc5400c2e2bb3714b9f08c46bcc500074b138b60f1686c11e2ea3891066336e06dc50002509086f13,
0x1084e1668dad41f08dc7c3400b9a2bba705156cd7e476c56bc75dd6242cb886ccc5400af6f587449,
0xc3400b970ac39d00742f6b30e000751c6e7afb15b970a1a4648b30d73edf0c2dc06adeb75d9a45ed,
0xaf1d7c4e0f8bc37100661a0597bd71002eac507ec35d3a2dd206830c3ae6ba705155f9250900e621,
0x227a6c51161f1a6c0007420791a620440839b100171046f70d8320d1b1c34951f48583a25afabd,
0x54d519623c4e30e001225826950800508f996657494f90029b2060e10276164588a1cf1446a80f0d,
0xb21b8b1ec679081839423e4e756e56954fc3e4003e70e572554fd3892e3e43951998f9002699b12a,
0x9d8818905a8a2c81aac7742c60bde57900014c54a96a770c5e50800c34531514b19aa5a9e281a94a,
0x83ddb10c4566c1a6c5423e4651a46473e381b8f900142790401320e6a8810be2a89dc21a942002b2,
0x19a2b8b6cd25090b32216c4001a464c29cf07c2a6a84c7b4598be281dc8886d420007c22493c4e1a,
0x942407288447b32cd8ae2a1a464c2adf73edeb701ab76917b44213859a341fa29c708de400065,
0xb464696948c5000b570d55550c38c4b4e6db45349670d0023d91897c380099ad244ed19a2594db0d,
0xc564c2817c9a30d000cd44e6f9a155c540091a4e31314002d5c3561c52d3b464e96948c3400b48c4,
0xb7add7b6081654c8be281dc88ad221a514db30b0b3ad0c34e73652f4b25696cba2f534c509794957,
0x691930a73edc0681f0aa911084ea35aac36cdb33151646c6e30d0022f8a07722221c54008aadf,
0xb7b0d0022bb36cc84c4213a107d47217c5e8b5b8169e4001b1791dbc362b8b4681646c7b1b8179b1,
0xb7842139f5189cfb701fb75c3820553e40084c4213a107d472189db73edc07dc31545f8222ab76df,
0xa95e400043b32e5c2acd70dcf8901f1c9db6c4003e6ea6c5e4b970ac3447b32cd8922a1cadf76e16,
0x1f6ba87c24ea5c34008aea724ea7000706c5e46e1c316ebc891fbaf6c0afdb10030a186ea1f093,
0x32e6a5f0002849d9af140024c27ca05f3149a09755e525f0008aea71f047c4e0fa9c0016c5e6e315,
0xb46594d25a9b541525175564ac5c00b48c4b4647965494d25ac580039cd94bce1958ba2f7145f0cd,
0x9515756a674ec005ad6199d90002ccb3ad05f2d5c5ed2c5ad1965364d31496990631419617c002d3,
0xa3423a54b05f2055313b5ed54311349b4e7366562e8bd930f9001324d25b4d00091d494ee3d54190,
0x15d4e14856c3715a9c70791b11823a6e1cf8a893250771641aba9db8a2918081f0a8881084ebb61c,
0x7717c0001d6719f06836115cfc297100171a41d83dc300cc35b2e8b664112bed6066f7768363d8f9,
0x76885841d7af6bc7900010a105c57c8aa2716eca2007fb25dc882c71c84ac2a32ad0946c40020482,
0x1861c73c4f06e8679000a3817089b184de424c891f2b4a8229a32370d89524419186868704f6c400,
0xc5800a9de40d847ad0937687d82e0f1db0d0001108a8c7607da9c00a3c932247ca8229a323725491,
0xd847ad094a4a1605c425c5d9c600076a8f0d84311e02c284f73f16a7c1b0ad9dc5c001f8962461c,
0x9671a618a794ad6002d2b4ed3002599692550657c6800364d6948d90001605d9f758421c60dc6400,
0x9b89f5ee72274cb9cd720017261b1b94c982600096e645c9720018662e52c6c002bed6366d5b4ed1,
0x464009aa6f330cc00172c6ad13fed29b555999274965c5c8005ad903910f9c537260a65a0ac73cea,
0xb3a2ab42d6a319d1fa295cad4384d64b6d3b471b43d196414195172002713316bc6c0043d1944649,
0xa8017251dbc6c00c65721084e5c59fc59d97701c060946a6a106572002918341d1c59f75acbb32cd,
0xc6572ad094a484880844b1f16b2629b2972000f85c9720001d072917704e2508f6a6a10671c001d8,
0xd9a2046f908aa72147da39b37343a759f217abca5ebd24e115c8003dc300cc356c70dbe717c631b,
0xacf17000851f5d783abcaf70d0001104ef908af62161175abdaf1b1000575385671ac65ca90a1c31,
0xa1c6e73edcc36ea7feddb7adf8b07525a321660111c4c1021020f1706ef66701cc6000ad9aa1541c,
0x7146eb731904413bda09b76deb7e2c1d632832b9ae318001a20d8326b30dbab19001b1688360c834,
0x7644f05c1871eb5174757b632b76dfb7b190001104e8cbd87e83075bca2c7c2dfb76debc800c61c6,
0x6c1a7669105c1813b16a7c55a11f90705f75e2a5f31d001c67146eb72f2a3f0d0daea69c1b069ad,
0xc0ef66a1c671c4b175f0c6000c60300cc35c65b1a3f0d0daeac29cfc75a8071d76707110a0dc6000,
0x71de5b705d1a089a8def1caddb7adf8aacdb321384042c6400c6290761da0c0330d417044130899d,
0x4b4e94bad3c52d1939124467144400c6ad4384d64b6d3950ccb4541464cc002d5c6ad3b471a001c5,
0x5a95d44ad44b52e446d32c2d1acd40466719a89e46400b56d3b46af9651232d359ba725ed12002d4,
0x555505ee419c89d38400384d64b4e94b911522545871d99e7143cd6000a327a6bc74003e0cc390ea,
0x165e3702dab66d7465a82c0d6b571ab4d61390ea5a95db4657965414d4e127a729a57b3580099e6e,
0x11ecc676cd06a2aa457c10a8d35800a144ea460d84c1d06872b319f7519db36ceb6c408aad07c08f,
0xd6cb05c185346e76c9424319089d03587c2268c82e2706c7223e0e78ebdaf111000d60da948841c,
0x2ccb36ceb41191ea918341a1d59d11df01662f2509035b190028c82ed646400a41d8c6cf70c033,
0x9a4e9609129a937c780053719c640089e2c224758371a002dfb7addc66131f495a320bc401bc3f19,
0x2889f9ba694b8cb9b0a20031e4492d4ba7199d0f44800b5512b4d37b46594d67199d0f4480027b1d,
0xb32b5b36ce112d0466d6b6d9d101ed1662f70094c3c61b69d0b66dcb5f19ad0f833161390ea57512,
0xad68d1381da44e40020b8387133000af442af31a2887d2568c82c19c3e92c404028800a460d84c75,
0x5c18088a23307c3920d1397177094240d6ad0361299f86608c7055288005346e359d0358001d471,
0x1a2168c482358003dc300cc35288d6af442af1d621471834a2000cc1f2f9764255c4e4834d6002cb,
0x35800be5d96881d094360caeac299c7401a39000af6bc758851c483be5a20daea11e877fe010fc5d,
0x1f495c4f10288008408520e1388571251dc39000a38d63907d24c8583a8d0c816071a27a011241d5,
0x250d60003610dac3900068dc70dc411005d1a1ef35800288d605c2268da20d8320d047390407feea,
0x89e2c224881d5d97a01e2519c0ee0d8583844800af6bc35817a39d621483391a2824131003f7a216,
0x68dc717468466dfb7add825ff11eea840853580089e2c220758c5190028e391a28241104eddb7adf,
0x1badc358300cc35449c705817758851c5d98341a1099c2880017468465efb7eddb7912000d644817,
0x521587071911002e78344e7d461189fc0d84569c11069cf35800af8651a4645cb18444a2719c5,
0x1f47e834d6139d97d6cb05c61771fc0d84569c1106512b345fb3226a7c8325221358008aa2420912,
0x44acdb32101c88420a0b8651984c7c76a0c044130d9a8358001384a7d709884628ec9446400332e7,
0x1d8b2c1776d12b36cc84d192508979519001da04413c0e8c676f61e840aa519000d6762cb05ddb,
0x7d57100213836cc1cacd891370001104dbc6f8514b800b9e0b8347d4640035842466e782e0d1f4d6,
0xd0e49e5f8a3819145c85c8000c0330d4d614c604b971465d876acb05ddb2513779489358001084e,
0x68a0a04703b5800466130c437391ac68da20581104efab580021495896a900053150604b9a20d832,
0x85816bf89623e2cbf800b59fcc3d1984c39b58000daea6b31300050119acc3c00b583f0f9ac0d850,
0x5817709d9095720011135a90b9d72aa7136881104f03b5afe0ef0f828d600213834310e4386b1a3,
0x376552d2c2b5ac399ac50026c31e66b1526b126db091a916c4000c43166cbf80032cc13123cb5800,
0x156838214db16feb10cbb58b82d257498dc96a69520c7913180026cb10c740e66498d5952c4000da,
0x741c2af01d071dcbd8af064d9c621021082886b38b09415496a7d720003f0debd82ebf1fac0b0626,
0x898310d8916881104de17509305a0c754765c800be5a20d8320d2eabaf0ab96e75c9a311e8e84c18,
0xd89424294a840015c5215a268a6a11c88420aca25219b269f12ac7c2aa1002905c87d216a915eeb,
0xc6000333161f6f9a859f0da7b15a7c08c25766a1000160741c771d9061a9066a15c684184557f29f,
0x3307dc6400c6ddac60001084ea85d805c18089db768942431815870c6ea1001719f061071fca5036,
0x1c4c687d2168c75819c6c0084e0d1c62475acdb2eccc6800c66f9a460dc601d1c68dc6400a9f18,
0xc6022c6400c6c1607691692a71f4851028c8922616c91c584f7b844a3a200648da22360d861a1b1b,
0x2407c82c728920eb36ccc6dc2a646e288000741c692b3100558822623f1b00057148561c319c6dd8,
0xb36ccc6de3a648f1585389dc21a8d6000a235ac65c8300cc35a8719465d8b2c170602276dda4dc94,
0x710195c80008af9758854dc00a41d80c0330d6cb05c18089db76937250901f089a320b064728920e,
0xa64005ca2b84f1ab3430ae039b31a2ae6cb0d2ba75b16aec838ba3315699002a91f48515c56a31d6,
0x10437c59f313c4968a200d88d884d6000320cda204422755e1a387624c38832a100137a64320cda2,
0xdda3c6400af01daf6911f48583a99000d6a64160741ca45a4aa47d214578922616c91a86a783840,
0x8e48f5322a7a54b2c31b9b16057266955504fe3fc7000304c48f71b001a268c360d0478871a00030,
0x52cb0c7a39a905ea880053051c6e379b16057266955504fe3fc780015c52159f3a26371645b06a28,
0xc6835c5a1b13c36c72a214e2c23f1083c40a8800a88558e6a417ea2001f3a1a891641aa888f8b1e9,
0x20c7183430ae03968ab90d233c58558bb1c0007d25485c368c839d624c892bc17060d9065e324719,
0x82e0e1cb1e0031c0c8336881104c22be5376c47d05893755e82431c002994dea28ae13b36ccb2dd6,
0x7c2260ba321b1c819a6de323e9b0005819df1c7c00a6e2706851692a812e9b002bc076bda447c,
0x8847cb322bb369b000d6afb1ca41d80c0330d6cb05c2276dda24094c7b1fc6053a6e2b84ecdb30d6,
0x76dda0d44224094a6c1cace941544ac607c82e0e1ca9b0022b8bacd23ecc883180028d67c720da0b,
0x7e41913850be1a3c688e8643f131aac8000af01caf6b333055b9b1e0030d1f0933331a10b1c00290,
0x340d5a2c4800c7b2082ccc1c4750f83f75e1c14312c445216dedc4400c16e61fae9154571b1c0,
0x20c91c730d1f093a30cc066bd78ebcc44008ae2eb346cb322d84090af5d7af31c0031c8aecdc4711,
0x2085515e197e6b30fc4a1384967daa11c2c68f11002bc076bd764cc1f720002cb05c1808a9bc4b11,
0x320ce906881104ef94ddb11f41624de1754906c400c45d8a3b204ddd6c488520c7182f05b9ae9,
0x8b6872588f158538b311000832471c8bacb1545717e8e7e439c84001f485a9e0ec343e24c8986b20,
0xc60007717cc604c7f85614e2cc8000af9b1c44300c6b8a42b9aeabbc822bbe712c86331546819e2e,
0x870000c031ae2b9aeabb8cc55b9a2ea331625839a3acb05c1968f1984320075aa711c31306fc622d,
0xc5c49c84002088e78f1a0b3200028c82ccc1d6e70fa1c15c5215850ad2021d849a3817065dc7101d,
0x31887305b987eba45515d717e6b3b9da21401cc82190fd9cc85a311c4ca3b170661c000170b28e,
0x11ecb060af8431c738d9c66bf82ec1b16feb10cb306d62e0b495d27354dc94a6a62d839670e26499,
0x76030b2c17a6c990021c20c9189854154571b05f7e6e78b57114090689f875d4d0581d071a3765a8,
0x890571485b058420f83fc66267b891c5849c6a20234990029076030b2c17a6d270022bbe71226690,
0x264320cdb1a41a2afc1104ef94dec01f6a90585768dd589aa12489900099a9f1249c7d216a95ca0e,
0x8d5e2259270007d215d4af016754d67847624e0c847193580024490846bdafaa9898573580035b11,
0xc16e6ba45515eb36fc41063067a20c25127001e1754762520c4dc00ae038ae6baa3abb06233156e6,
0x25972209e70ae88158538b1720022d858681b43e7f5720020c2522d1686c8cdf21b537001a349d37,
0x15c6c17dbf8b418241d684416c0b1983172001270581775a8e7a0710e9370c6b80e1acae63315635,
0x10a8fc4db1001d975abc07abdaf9190fc3e5c5ab6ac000c833a41a20441335a2bb3572244838b855,
0x8b85515c6c17e2d2421c6adb105dab002110d834c4df913c4e8760d1da1c001abb2c18b31c084c11,
0x8b8300c45515c6c17f136b22dbf0907e5fa844416ac00a41d8b2c17b31db84c8410a106c40024483,
0xc4da20441349c1605dd67a0712520c49c000c2b8c4eb9ae9a2aec118ce8c156e66c4006c49120dab,
0x73c6a49c00c4d2768b050468c49c000d442836131c475b32cb75abcaf6be4645716df77cc497dc00,
0x76a0c04413bd927001b149c357dcccb9ae91505515c6cacdf97b01313a0da45191c458a3416079c7,
0xc22bea8abc6c400150578b1ab0022bb35ab49e90760300d6cb05ecc76e1310a101c8828644a88494,
0xa3845065b115c52159c8870007dda2c3ce46c68e15c5215819721f70004213db115eed7cdf7002a9,
0x7d2168c83811c49b1c641605dd66c40082df7c5a1c109b115c5215a2671b1f6c40068836391ac,
0x61db7ddda04413a32f66a1a91ea0c1404f1c8767948a6adf3bb6258b31f14ea02640024c89795f7,
0x49c001043e69a1e07c81750f900199a30301f214288003e4102bab7288995c9276c690760300d417,
0x9553f2d23e54151999580015856e524e4004e1395c96256e69955604e00095e5937d72000511a228,
0x87d3900127731b7168588a14a1aa0914d4b6f9384e558572699b0e33715154e588f0b44e00094957,
0x29a7305614c6e8295b0015154e9a890532062a560001a85e8a2971bd53001fd7f0575440011050,
0xb19d585438668b10882466c3b3e5395612756d534e0651a609288004e1b7750592062887ac8b1d38,
0x79e2923d38002a65446e4e000af865192bd89e1d23cf9002f6288333d214848931f0890e9e178090,
0x5448f14c6a89d390003e0f5a4acc2a1545179e2923d39000f9892cdb32cb4e03e0f5a4acc2a15451,
0x4e6beaf61d23d53ab45614e278a8511aa96a145f0ba864e000160676dd5300224b36ccb2d39876a6,
0x1f0001a55354c00158538b1390028c744320ce8f66a1224c890c4390e03a87e1524072752bc08538,
0x55381f07a74a8f0d8320d1990c21211c430e6156a4721d82e0be1f229ab4e6ad54e2489452c55f6,
0xb9e2415c521585b898917882e6d1b9b18231c28e0ea780c600a22c7056c9a3f15b28938dc8a000a2,
0x8f5580025396d8654c001446a8e538001276dc598a22f148f9000f919065755278a02a165b528800,
0xb8a23e48f4e5aba19b9a243b888f54e2278dd4b17a39531589b16057266955504fe3f2880041909,
0x848aafabd842110e893224a278490755273e41f190656d6281647c00015668313cf010e61d245e2,
0x139380002e08de62880049e28165b56cadc186dd7c2090c08a0007c1f4952168c745d40c8333d2bc,
0xb788a23c8e8a45515d380b5ce6fedc186dd82538000300cd9956c00a45d9289ce6fedc186dd8260a,
0xadb8690008b8a2154a200092785e81facb84acc588008b85717dbf0b4a2764a2000691906589edf,
0x754710ae12855b80e2f4588002896249e2d164661b1b56c85e6907e84a150e0487c8a2001e0756f9,
0x8502db9ae9154576fca2001278b4591986c6d5b76ca2e0845e5887e84a150e0487c9a40028c745d4,
0x19628165b50a829771a40022d164666d5b70a53800076251d21d800bd9388aecd289a41d89474dd1,
0xb2c75b3212760006fc5f8b89223de7a75dfb2c75b321276000765d3a72cb1c892c71b1001274e064,
0x14e38b9896a31d18dde20c8721782e75286c56bc0eaf5760006c42d0a5d815c5b8b89223de77a633,
0xe9f7002108103f79400b345f6fc2da45d9b2c23b32b18403e780008aecd76055144678b89223e27,
0x33800b51284bed39af14b451093a1e002d5966d3b461c001b26fc5908eb1114460f99a0c438bedfa,
0xec3face39bee858068c670f5536dbb6ad9b5e1eb561cb4cdf3c2d15c941969304ad5d5a8e1abcce,
0x766cb796ccb3ad07dc6187db5b72dd825ffba9f70005933aea11e0187c00a3d9a824900c4f30e438,
0x2097feea69000288b3055a41d9d81a46419627b7c8f20ade8a54f15457781f70b429738a200291,
0x11c4bce89531d4c1615a8e128400280a144e4c280005d56d9596d000ce28513938ce002d4b55d8,
0xace393d54d762d3b44ce2694838528470a194ca5268008725a37cf04c12b5756ac10e15ec9e9c8e1,
0x692ddb71b5739c91642db2e91b304a0ec3fb3999a328d876d03cc38b6e01676da11426b668fb5c88,
0x28400269b26fc590b691764236f426286017fc380ed9926800114460f99a0c438bedfa0e8a100061,
0x15c568e490339ff286dd166dc6d49a002eab1e8f846c60543da0f030c6ac6643a33800805ff8004b,
0x1fc72209d38c42d0845b6fd9c1843b690e10003e0fdff338008aadf23c8e20ade26a137949a0009a,
0x386ccb2dd90b4217587f1c882acde7a2e310a4310e4381645b8068a0f6fa0ac3a6a89a0021333a10,
0xba45b6fde0001d90b4217587f1c882acde7746330d02916de86fc94ba614384001a464196c926acd,
0x9a8aecd386cbb321278210af6bc7507eb9ae915dbf0b82d74db1be015268001fc72a71d18cc2d,
0x22b8bacd2488f386ccb2dd979c210a5d6bd9e81c894746141f89200212b99d11ca10752bdaf0e1,
0x758216c4001fc72209d3a2dd177e2a084310e029b3601bdaccb1efab2ec60e9e8c0c94ab2141f8e1,
0xab295221d6001d6664326681509026c0da410201a2844758000e438a2a0109c3dad9a90e9d6001d9,
0x640006659a0ec1582703780000b421a35d615a3a286ea112c70f6c66a43aadaae09c316f68b18475,
0x9b5145566c9999537e5c79c0096972505e5002d4472d3952d15250093ca027e1e280005ad909c4ca,
0x328cd34e4979c00796d12ead29b5145566c9999537e5c7dc004ad9065cf226197000a0796d12ead2,
0x998e037e5c34c00b50e7470e8b4e71952d1328cd34d41924cd001e73d5406a5f7b50e73a2d39c6d1,
0x14e15a3a286ea112c7846c6780313cc38beeb40e8b30568c6741f65de76c0cd796d12ead29b555,
0x5051490506542663a00039d2f3a31d9c667328e8001f74a0e74712f3a254c76714f98294a6e6251c,
0x2709ab60e84912199a32017e8f3b6eeab6861b65a4a15b8b5dd8b4ed1471305852b3a172c1140,
0xe16c6cbb32cdb3a2ab408f239d6a45d333a8d34ce8419990c99a782f923c000c4388759d0e906,
0xbe70326800268555305119c68b24921948f84cce8407f1c88274ddf08429672f60ed9f826f9c0c8f,
0x6358cc13145ee47384003399c0c83b67e09056f9c0cd30021284cce8407174c21670320ed9f82415,
0x904e10014e15a3a28477112953d4e14a0e94b51fc52564ed015ed09930a10021c3bcf19694152657,
0x8725a3bca1000e947ce694a5b385573bca39a270554a30024e919093a0009495761e5899d4154155,
0x22fa746828c00b2eccb36ce8aad0b7ed1b7addb72ee164a18bdce1dd4cad294534f53a097520a3,
0x159f2ab6004b85b1dc448a9e2a54a13d5cb5313b5ed095526d4b51f959013fe4c3a0003bced96ce1,
0x12047a2d99668f4b60152c6f9b5f03761a4b4c4012e8d6a87f1c4e13a0a31dde8784a11dc0015d4e,
0x27a8bc23166ee284000c8f4b619ab5cf30e1d8c0615b4e1c61ad1949e529c7f000d3a46160b438,
0x1e5b44bab4a6d5566637ce09709f001905ad2b39cf2260ac62968691309b89f5ee72275109cc98,
0xa30313cc390e07b854752845753856ada00baac7a3ec6221c82cc9827d283352f6c295c50f528075,
0x58b0584a150e19966af41d4001a464196c92687708691765d3772cb09c2607eccb36ce8aad01fd99,
0x19abd07b000310e1fe80a160f877002be28aca23c758ae2db346c1a059199386d5b26def617821,
0xb02bf1fc921ed99a3038c16151ec000c87b1ec001545717dbf1fc008b45a1b07b0e215b98717447b,
0x8aecd1ee12a38888bae624496745e2b9c2e08c5216db41ec0015c7fb9c2d74c88002ccb2dd96c42d,
0xc6000f99f840211c5d3268008907174e8b0b4210c5bb23c98000601886182492000561c20723c00,
0x1c5d30859c0dc3e6770a09c2670c9f000320ec922609ab9dd30b4216ec9a000521587016eefbe59a,
0x1801544af6858920fc9a00212a3a1326999a30311f89f15057222e7261d3188218119c0fc9800226,
0xb4210c4390e09a15c52158708009f859122086077dba0a49a000d30f8607f9f40e89f001bbbc27c,
0xab03abe9a71f800148561c05b8a60027eca85ac920ac777ec60a703ad2342509f002241c48374e8b,
0x2400026acd222ccb2dd96c42d0847120e8b744310e4381f89f6eef09f061056f9bd9e82483f85894,
0x211df0a6f624214240000e0476659abd09a001bbbc061056f624a1424215120407f49400090251e8,
0x11d9a056f96eb03249fd10094001121d860055ba25000b36ccb2dd96c42d0847f2505b26a1520872,
0x6ec2d765dc0989a00060188928a9e0102dfa45fdb782d156dd73adc2680015c561c23a252150e048,
0x1ca157703811c266682900094268821c884449df74c53180296e829002150e04811d9a056f9c0c9a,
0x1008030100501807020090280b0300d038992c80f048141f15b1d47b2607e242240a421765d3,
0x7f07500290854210e04811e9174ddc6659a1d01f0ec158bda6104727f454155c91d4001b86d72c72,
0xea8c1f800735a20547c0003610e001ec001d6e774e8b74421074310e4381e21674815bd9acc0c3e,
0x25084260005b153950ee658e361a5d991462724f250005254593c9000172968fb2100066a8f1dc78,
0x2696c4ea5a974ab59a5b9b8f02680054e543b95a97671519528fc9a001265ad2195667b0ac326400,
0x9e1a6140f526841845fd2186d8a09a0009a1b6018a03e21a112680054609af43e52ebf806c124099,
0x1f8152c5cb5309a856140e048219998a03b1c9a67f4411d4001c6261e491a31e23d03a0ec2e1de88,
0x781d0e415c0ef6445fcaf6bfb022615055724750007515d4e148561c07b1f0b20869174ddc1d01f,
0xb9dd3a2dd1090310e4381e0796b2fa68eab0e887ab1de1542b7247c002bc1d48c1cc8b74e8b74821,
0x158701ee8f1f88b1ec00a407cbdf120d832bd84710d9db942ac29cac30701f000056f67045614c6e,
0x746150e8740e22f4e45db7df27c2de156dd726dc268001eef00b5d3b9c738543811d9a1f80015c52,
0xe4381e079bf60aad43f21e167789f154518a475001c9a102b0f68aa4c5d23a3227c008507822e8c
]

private def ch_4_1 : List Nat := [
0x5b5739307e000130507ba42e7745d21e07c000751f07e056f67045614c6e26ae774e8b744240b431,
0x2fe6a9209d5da4628000351819b4ed94d1b960fd998fa431058f89f0019562656268009b19562656,
0x9b23e269752680048d22c10a20017b6090c2851b282533b4a0000fd99b002840046d2294e543b948,
0x6b02b0983e0f5dd1d6166a082238f4c0626ad2941507f5360a268a02789f28c00288fd287004150b,
0x22dd3a2dd20c415092f669dacc0e140e888ab0ba002ce1d6ccb2c750003dbea840e855ab0a700319,
0xb9ce7000320e89234ee774dd11e1d205424334e000057148561dcd3003034b85614e0a3340023073,
0x3a0001686c7c9b21b4e7000310e438856160fce0a307839c7b74ae738000056f669c920927974c56,
0x28b668730542485840248cd3bc002e8e0a2d991d0320e8e88bc5a1b0e77c8613800015c5216dee,
0xe010c440f83da44ef0c4f30e2162307322dd174a14054b1091a8c0c3aab057222ab21dde28ca3,
0xc0c2438000158d3bae7b0e821a31d31e071844e00008c1cc8b2e9d37484305424c0dfc15c5b8d0ba,
0x2e8000c4390e0ba854e00caf6a30151e07b74ae71ec003807b6899fb9c2174ce000015382e77f1d3,
0x128001f07528c7ba2d991cc740c83a668152ea2f15c523a1fd8a303b2ac6b26c71d4001b0e77f461,
0x6881312ae78320d1e28c7543a0ec16249d46e8831ba967f4551ec0015aeb44424a45dc12816249ba,
0xe8166ea1814c6e259f08bc5d128001cc8b830a30007c1ec7322e0c1ec000c847bd99d670201f000,
0xb9c781e43f70dd7154837be088645d124828be1821c4a001a228c4ab9e0c834782183e0fe8c75492,
0xc2ae5c58131e1c28d025156918203f1ec001ec4a0d8320d04710ef6bae8c67519bb30ab94130b020,
0xf6fa150553d3018ca83acc82535d4268a02789f12800249ba14c6e8287c000320d043bd8e41f28c,
0x3c102bab7a404a0c4390e2b8bada3ae6e70587b68afd2c4131f03fa46160908c22f036b234aaca7,
0x85a928543e0fc921d47b148561c20027c00b9dd374478a3c266802d085bb1ec0003c176807500075,
0x34a5038000428cf9b670601813c6595cd74920a70007bbbd2ec645d0b5c01ec0015c8f8d05b28000,
0x348ff001846064d3ec00946423e905928f2001983c66e9c2e4346e3946e13bc009665a3c4bc9c0d1,
0xb84f2000f23466d6017a920f2002513c8be3c80064993622529591b5ce553e8fb9c66e600ec93670,
0x8b08777a27528f2428cf29e70620f194a5b564a99c888000ff381735d0f2611819b26db90d1b8e50,
0x2207b001a0c64263fc002c82d38421222fa69c88000f40f2ac53c55221ce81edc536ddb7adfb8232,
0x6ec5627c000fc4085888000313cc3727c8c1cc8ba3e14054b104cff03dd374424c0ca01ec6018892,
0x4180054e543b8e3619859749851a2393cb998e6465098000781e614b9c7115e26280000902d0852e,
0x93d912e62342c84001662ae6e96cf02ac00424e3296609559437e6342c0096e5837d09000ee38e6a,
0x75236898ce4ba006fabc07c9152cf81414caf5ae78abf3d441b0490804992616c210ab974b751909,
0xb203e8b664743d09fa45dc0f8262808485441699af07c506e87c1587c002e71c4575385215870,
0x16c916c9e21b42e6e07c0007b28c882487c669a203c7b000152c4131f1a009822754cdc3ca08347c,
0x1ba81260007f9fb1b08400057148561c08f7fa0016c4d11aef6b9b008c46002e71c4571488f89a28,
0x6699fa3c310847822c86a45dc74e8c0ec1f1d0921f21511a2fa60987ec841684dbbdae08c4600053,
0x3ba281b60952c90264a694a5661943964cd0025a9754326400b9e2f8544d210531ba7e7f46c1f000,
0x59910000b750d7242c000c4f31f057538521587023dbc6f9fe802c65304db1e15b247154eca84591,
0x644ab424b74425d2ac0042d91594ab96e7137cca99d0b0010b4425a9756c3b95342c004856b95a6e,
0x1c61189886246287886d8254b2410b23cf82ac94485102dd464264f658e32e660250009689425000,
0x33494b9e2f1f2151404d7f0ba1c8720005753852158706f1bea5d4c2521485486136287f46d25000,
0x3a67033cd134ab0940be25000a45d30eca0a307c0009227e9174c731d0a07728c098f46781f6b8f5,
0x344be000ab28184606509b4d12e8002f1019525d474ab0024f94516346709bcec2b51d97ca0000e6,
0x94a6f47446000e05d0bb2ea165ccbe3be5c63ccd9b6665517e921010017a60248334004218190a6d,
0xf1fd5454f1545773adcb76deb7ee08b074835d10c4f31e1aa85083accf52510133ca79c21657915,
0x6aa709bc833b0ad476b397cf51c8002c80f05046054b11c87c0909f0b4e1087031819ca359e3d03b,
0x639985f66727c00454721c800738180a1d1ba0781e6117788321ddf20a2f2105d1f000078ab33e8d,
0x5287227d772810860640346709b4e93b00027ce63a65b9c18e346689417d27c002e9743f8fb9664b,
0x1744d6f6b3145010004c7f54f150551f2dc078abb768d9edaab78830a2dface316fe9d3d45d189c7,
0xa60781e6344040021c968a50b001d1bbc781e45d845c0208288bdde21d090028d6ec8306028bbdaa,
0xb768d6aade20c28b7e9d21e27529649a66a45446000924b8534041eac909adc18ae1ceae4551450b,
0xa41a068826088152c41368f03445fcb9f0f836910c4f36b101130ec7f4ed1505594c7c476dc078ea,
0x2e71c457898ec0000f041a0baeecbd81814c6ebc1d00701e69e911147c0001504ef61ec001ec46,
0xa30781e47b1f199748731d0eca42150dd9cc2421a45dc1141fb95b623e2f1745a7ec460008f16c8f,
0x4c7b830a31d1db05c166708810a9109303446ab8bc4fab0541546c7c1cb1744a0004a118360c834,
0x2242e8dc6124a860f07c000460c03356e8c03c101e079128ec8360c108450daf6671a707046001da,
0x99e123493845010c45066c24085111f0000ec5088c50002eb8002d0b83ea21a10e9010028fbdc93,
0x85093226384240089a2920101000851f495aa68c75057148561c0320ce262309175416081e21f015,
0x830161d22c4e4606e910002908500f1e09374474894818b139182974400015c521587040479a3033,
0xc4370e2258bc818b1ab4e4607ee37a605a1a82e6e089000151ed09440300cd5b28e8c03c7a1e1db,
0x3d5b749991cc74855ab4e4377f9f41306018aaa118004268f1e0932248ba3033a421503dd166874,
0xb2845b2691b1c7ab1a3bbbc61224008b22f1e868165dc6d42a1f0001187c440890d832a307a1e1da,
0x22a27b7adf424000d8321ee8c1e0797680f0515b74999bd8731d21511c37670211f0571588f8a600,
0x56ca3a300f040781e5db12a0c05c7a1d2278b23bb29116cc61b26c67aec712800a421403c1422c86,
0x17c6c0edfa424000c03356e8c03c101f478a3e0c1c61110a910911171703bcadc22400225090c033,
0xe634b71a0155ce061100007421d0b8322715431b7e87b786e826ddb71ce71418091a072a910e039,
0x2306e756ab1d4394240028e0c8bc711a059844ce222167bc41448000c6b8a1eb91baba826abaeedd,
0x21a8c7562749e2805adf165d4b787120e3024add0eedca45c509109001098b2dfb79120c510a1c79,
0x88008b112b7c31b7a871ba09aaedd0e6dc681c5088220008b21a2722adfb788a002b7359091e08b,
0x752bdaf109001a2054134248a088851f611752bdaf022000221d08774e27092df71703b7adc826dd,
0x441d174c79090210b703826ddb71ce15468ab04c0f201be910000731c6113383785910000851f611,
0xf1100002203c1422a8f055094407421d0b74e271542db7dce6fedeb7092b74220022c44adf0c6de,
0x4c9283031bac0f44092000731c61133888a4492091bc248007468b74c790c42408600c0efa826ac,
0x158921e08b21a8c7562849c59229a205413099bea1da0184310e9f20880003c142288a0028f42415,
0x2f6a1c6e73c89a441e75d9c1c5d2836b7ae037ae6168c8822240033845671ac070890008908857,
0x41d21cc741c5d72287c15a0011691a641e714890007c8bc2f0781d166f11f0000801c771c50788a,
0x707369e0d11422001d76707110a0d224002240f051d2bd8731d07175c211f291158458007c00089,
0x15457822ddb7adf89e2c21c4600046af86919065128220d8321ee8c1f4781f03056c0f042f62248a,
0x465711f000118731c5d712a917704507f0a73c460001e075c5128008360b138451e70a73edc06e9f,
0x6004a000462147dc35d782e0eaf84a1ccec10aa983f1666c571584713c1068688064460007018869,
0x45e704c55e9ba523609200240944c05d25962d9894a6735492002e1402e3952e43626e224009b66f,
0x30270901173ec00249149c26d4d981965745cccd248002498130e6c9b6e445ee3902e12480022492,
0x736ccb2d12000d964d88649cd94a56534d556573954b53ed14316709c9362a65b440003ee6e99d31,
0x4090200089946505d17d9659863a67484009c26d4c55e606529b8d847c0007e92a29102491c001fb,
0x2b5886492c95a5b5bd8e9551f001024527012936578ad966525d0d8988ad0011f45d21610c394242,
0x316704d95e96e59949743615998a722a846001884b12f94a5b9c0d76391445e569a0bd5f65048400,
0x820102ba9fb754f17edeb3adfb822c8c8878604c4494d1751c75e7c20c18acd9e2c11f7712140914,
0x2c0d79bcc23423d340003dc301f04614452528641ad19aa6e773c42138454d17174a0bb701a06f16,
0x360a8988d00026c9a5813966e47000450c59c0d0340007e5f57e86844800189cf06e9f1555eace52,
0x1d5d7124834486273edc06edda7ede53c55b7ee0ace272c14a1927c341025dd6e470da4c6529566b,
0x341936212f4866b5dce2988d0002b8ae6348c855b7edeb76dc73dd0188187e5a00e51f0004c68c16,
0x587575c4920d1218a8773d4db701bb769fb794f156dface272c14a3416a575644c2729a4c534000,
0x6019c65d0c5c1a20ddc8748e44800189ff73c5106e08a7c5f810490e618388000fd1f82e18131a3,
0x318c08f8c40014a1916470a69354da962722d4b43123e998c031000862b8ae6348c8558203968075,
0x5356a68075060d93111f75c835f2a831000354c7962662d2d647c00312275f1d7356582d4b4b5a66,
0x978dd00266b58b82d2574980020d7caa1210013294cc4310001545142d1f0001a06e9f156087e049,
0x95d2b0025494a5340cda4cefe9b04a604c1601179224241128000c531d26354dd37254522442d4b4,
0x80c18064d968dd0a7c1a53ddc3112175cdd4a0d5498c04ad1712a6d4ced6960b425400902422d544,
0x175ef34000b701bb769f1546c820397bc5d165c1310001d09521c96340e24491f821f81254d68075,
0x68c1675c7120c828be0f1e4c473c62375f9accd01242c0fdaa25400154518d1f6174dd002087e039,
0x46709c64d0001cf74069062a96829139025310001886173c6200045c29ac2562ca7adf062de68047,
0x7ddc1f60ec23191487066cce31000040aeadeeb254d03101aa470daa6be254001bb0aa1c431a475,
0xaf0c4188d0b9f088bc69190591f468229b511800148561c1f67e1cf7146db1a28b1ecab24d00001a,
0x2e7aa68b74c300dc25681f40645d77a2f2586e0006e1adf88a06d1900076846255d21cc741c5d7,
0x130551b2031b800188d0191b673dd01a46ea40305c60b66c740942f8bc5a1767f814191545172025,
0x66e910dc85838950021ac2c93254000c19b330422280076e900a81f0c20b66c74114428bd426a9c3,
0x1081605d9e1b8000941a06c6e15c526e22823c59229c376c1f094002546e1b800184641840025445,
0x1a40076e90058170c19e6be0b108400b074687108bc1a70e7e1b095000561c2ebad1cf24c1aa45dc,
0x184250406e25469068c40c0371d60e770850940082ccc1d2e7103103100073dd01a418b9da082c30,
0xc48be2c76c1605d9f10840c42252069106898a05c11b45a7bc46000363d8321187822c8683c47,
0x82c7411857148561c2298a1e41a5db770cc2441a10062a06a41b4250001605d9f6cc407bdf01b469,
0x1a40011a291e48c24628a906d18800b2886b268fb1c36c284600025a3da2bdc7822c860c0330420f,
0xd8f611e8880953066c74cdcd6bec92c01cb289075e286449929a529598650e591b800a19f2065b3,
0x406298348610a8f7d0361b8001e48c83c6e1b80068aeb0d881000f70c20b1c4ec24716a904f53069,
0x1b4177b1b3118001b9da1e08b83ddb0581770db306c2c261f2130486b8990003611daf260001b8ec,
0x1f000a41da0c08b21a2876c6d058177b1c1168700014e14870446c6204300cc99118628a48c8a1db,
0x10da0065c8041b423ee78bdd222cd0000320cda2264001c062b19c8718191f1a2680e41c0000c07c,
0x419aa2c361ccec1c5f87d0641e46d21a0f229c775c400682069862001a2a403642c627e1f6b186d,
0x119c47059f8bc1b0b05a101f26b848188001acd00c0627688b218610daf704070184001887cb19c6,
0xb1c30a80018836b95f4a944510093a441a191a60802c7106200017058987102c19000bdcae05c16,
0x5ae56982713f0fe43d189286b000200b1c3188007687822e0f82ddb1d0620402a668367d04069820,
0x96e596446b0025a6465b4d5259ba58598fc97470001534cd2a6586b9525d619469924f3f86b000a6,
0x2965598125652632940036d6b9b966652719850f37a671c00021a281ad6c1c16b9b9669c50f99d25,
0x1c0a59753359a5b9b9351c0003f14693cfe3412a2965a5b25461a6498d942940096e58494d00012a,
0x66a8b0d8f61cc74b9c713b1f8b95f4538521e7165320f22aa51001a0bda62c0901886b75dea075c7,
0x1444571919b194eb1c6eb24972bacaa2c7666e291c41d1e71675dc383c19260b02406b1ac002cc10,
0xaf6bfb02252048f041b8088003dc300a87c1c06ba3ef71e0ae82c46b9c2a000363d9f8b95f4ad14c,
0x2c0c0340e0a6cf08811048afc482514c5452c65180991842a68a900d9f8b95f447c436801970ebc,
0x1d071750213e6e73b052245e20b9b916c5c81e000e9fea243e094000040200c040140601c080240a,
0xe8460019b6983b10c008b62824c8db2ac9b1e000c45066c2a0028f6888b2180f0481466a8c74431,
0x10cf51865b180e351a4f2e66498d96650500a80037cf09ba67598ca9c4610025b970ee180009fe88,
0x140002c80f744731c5d575026af02107ebdaf8ec245e27842e6e5c816c5cb19cc5302a118f80c59b,
0x1cc713b1d57509109abc785b3682bd0eabfb04500f83d111f33ccd3c048d88aff28844002027b831,
0x1dc511ac00af866af6bc750858ba2d2306500044744d68b88c245d57847505c160e9c14dcd311000,
0x111d135a2e23091755e11d4260583a705371ac4400074b9c5211044001d1adcd6ae22eae48c24633,
0xa725b1805b530e3659912dd46119723e03199043270f593c43000651100f74474b9d4e1482a0a800,
0x6c9cb17844000b203dd11cc741c5d5752110981f084863e4ecb9c9153852789e18a02e24c616e5c8,
0x58660e9c14dc6b0a8001cc741c5d57521109816219a00e84419a2f8a05211800b9dfd149b38a06d,
0x8cc43001c11ad3710c0014c5452ee6094152c41104e8c3d02a10c46744d68b88c245d58b5e109875,
0xb26ca49e2989c442443e7869123443002756cc46001d135a2e230917562d784261d4160e84316468,
0x1cc741c6e77562f750591a01f059b51100010c731c5d57502607c166803a119b5bb851b1824142c7,
0x8b416175d48cc8310c00b9a8c10c56111d135a2e230967562f1d46f1743a7c8380e6168283b0e800,
0x2764891d76140001bc6c8c9c92382b78c46001d1adcd610c8b28eb8ae63320dd484416c6443001d5,
0x8f50d1400059d062770e5627341666490600003f43291092b12852246e5294ca63ba6f9526a350bf,
0x9c4d819400279814707e6250d94a6646c61001825ec50a020a3d43da4c6094cd73611b9c58130e66,
0x46e6a94cee1400089c50186b10f49a8205000024a443ba00f5184651f95818400275834710665653,
0x974500010c33ca146e5294ca63b84a1840078c2b739c91414a1aa328283fa44246b09a6090c28522,
0x6b05f091cc184003d3011408e8ca275286a731c9091ac0f608184a2284fd417008fa6c2f4bc3a8eb,
0x820f51949d60d0d41a5335cd846e719a26630d6955a5b90947194001f9581940021c5014000be9fa,
0xa4608430a14891b94a53298ee9504a9a8bf3509d922475d83e000656b03d26a0819400092910ecce,
0x1a8656097b0f9ac80424a443b820f51825335cd846e7130e3d436689996955a5b90947118000f83d,
0x2b7ae2b98cc8384437c64ff098160e4468b4881be0a11800118613d30114139aaeb5239e30adc9,
0xf684ace086a0f4c049a6097b0f83d0022c21dde7742b180001bc5d8c9b26d6df18edcb7a09b7450,
0x456e13b4ea94d1d9a9290fa5855d8e9f25b47977994610016f5ba569718b0f800099a00e46020a11,
0x4a2acd127e405dd082806e0025396d5947977196719b9163aa4f2ac6b001816127419400b8872,
0x2ac4a900d11c80041d509a95f95668578700011d94a53480ed2b0ab97c6e0003e1b8ed9606b6386b,
0x18e04b76deb80611b83e1ace63a58864e589ad8e4a65b989770a0001ae7c1c0723b653961571ac00,
0x3cc4674c246b0508b43d68f190e2116808320ab38cddf8b0f5136dc07887beaf389cf40a14a7007f,
0xa0007c1ef1bc4172da30983d000286f86317e8773431098a3831d51e0280014d10c7d1e07983031,
0xe800688152c41104c3a53c5515c281cc741c6e71122f1f4781b059844880f7193fc260e5cbaac6f,
0x8b62e2469c7886d0ba096e45c0f4001f6e68b4551b2ce0e9be72c63b2e04b303a0006f176096c863,
0x1d071111d415c5208688a442e24de242491af90110c000e9d1754741c444750571581f086b4ac88d,
0x7db98788b488156111407111800ad0431f6e68b4551b1beb39cb18ecb81ecc10c00a31d10f03b,
0xdc3f6768a3d0393ca0629d0a33d0c3d592621939be5260d1bc3a67420430003d10c56119d11103d,
0x9b0d2482749495910c00c04946786b00037674f43c8a7428cf62270948f15665b9c8a91840020e11,
0x52843001cb81ecbb30610014d140438ceb33d461670f41aca7381735d0baa2839678bb2f8cd3be6d,
0x90e1739bf1fedc18ece1845010e040e039a28600ac82239e30b400b76deb7ee08b06021dde89c43,
0x825cb8446d21a280f400a3c787444415c5609425000152c43d2307322dd11f6e674d4f154570842d,
0xb39cb186cb09831b30a38129212c3d0028c744731c4440f5d5750520c42607c2166c3b9d85c16cce,
0x7f4280002a0a0b203c12050250543d1582d28e8b1103a11825000313cc2d0b4000f6e6155be18c5f,
0xa20a7c0390c4370aa8167c1f0a000054266bd9e1341f085b53e4557f42a0003c102ddb71b515527,
0x19a0c4380dd9f07c213e5fb0b5b616c5a8bc390006a8a05a1b5b50b400158534e62fb7c6f176de,
0x1343b72c55145278a1fd1b43d0005a16e2f0ec000f03b12c40ad0938b691084246aa7b0ac59bb83a,
0xf4310e0379fd9e0ec1f0a82d0a8000f41f10c3b7c06a17a286f86d0f40072dc149c430027669841,
0xdc2d67c1f084f97edfe0ec4d6e5ae09c270001509ab46bd9e24c4d0862d210f90b4000e4150983a,
0x10dc40ed279dc26000411342d7c9fd0ed2772c2d0002d72c511b6280b4001a85e8a0e70b4000c438,
0x48141e08b21a8c745d5854740a02a150260f04b101fe19a288bc520940009d9a054260b5a607c2b,
0x7c455145277ce2913c48c59db05817711ae0ac28000cc67ddb058270015b6681109800096908500f,
0xeece0a9db1c42bb2ecc818551452789a28b9f161b46913c28001cb6cd278942b0001605c430a800,
0xa83b7c455146290a80076e9235ae63b04b8b454154597bc2b00011a3c7821a0f82c7409c4010828,
0x17844e6b38e583e9408fc390024c9354043a5799d650c4009b82d5957f9b02d0026e9a4e50b400,
0x5fc314f2559494035cd88fe7130824000390e8314393c99a52614390013f4f6550f00092e4d5c03a,
0x1554c146e68b9f3406c91e84f1a31f88da98bdcd7194eb1824b1da17ac5e8ed4b0b523571310f039,
0x1e84e12e160a0000a28c6a0781e68f830b11d02b05817670420aaca0903b6cdc172e2f1a024001f1,
0x174788be0c1d02b00055146298a0791bc5d83df07c84c0a80021887a3d398bc111bc5da31a8aadf0,
0x9013a3c7883c271002b000568bc2b1bc5d7c44eaac78a30270442b0020c82c780b400108407c60f,
0x2b09c5614e2f7bc5d09c0009013a3c7809c427c43bb3a06b32cb6cdcdc7ee7705db058270002b,
0xb47409c551442809013a3c7821a8c49e298a06d189dbb9f161a44f09000158530a8860a28f04c28,
0xa21b30642500001008030100501807020090280b0300d03829b3c22094f70c0330d4a30980f040ae,
0x948676ae63320b1087175ebc072bdbb6be7ccec13f160940049e298a0791b68c189dbc584e13df3,
0x1e60f82c64b9ddb09c0004c25099278a6281e46d82c62b9ddb04c002188776a2fb986882ee709800,
0x2607105c1975dc8a201da644f772bec590104c0049e291e60f26064065dba231613c280002649e29,
0x496679c50f0a0008fd525e66a9c650568a494a6f298280000f04013bd8110a08676ae63320f82c42,
0x13e1b7cc8d1722d7154b0a13a0a9354966e99d6643e710940096e5c4cc2a001534cd2a0a14697135,
0x99d6643e710a000218267694eb98cc2287183c421001a75da6af01d2c025af5a50bebe7a8ecc5891,
0x1301b69828000421019b6981a0a8002c06276ccc22b161081a13df38085c73d4b0a13a0a9354966e,
0x48af1d02549e298a0791b60f11c28b9ddb1882a7edfe0ec4c6e1a606c130014e0a02a7edf47fb15,
0xb2ac7b242a0026cc6ed632c9b2e26995cdc0a0006981a66db91160017058b9c25000f704d5ba2c11,
0x3307106440094102b8d905c18ad02772287b185c19cec710910771e772bf236c17a6c50a14b89ded,
0x94000ec5c81c3100026b9d270bc00158533102d0000f049990ac00a320f82c11048af11c74a41a0,
0x9413158538bc6d175b66e01b09400a42e63307183c4011da00642d0942f0c5b46e01c1b5d78a086,
0x7101c04c0009c53098260028c1ec78b99da0bc00044268a6281e46d83c2d11c9509800a2d991d011,
0x64858b4681b5c36e016041dc7201d094000ac250402f0442615813a4287c1c6783c2a11da0065c8,
0x9b96547a6c94d7f4aa6909c00580df9ba5b5952a9b2695fc260001104a90b991f83c470dda00c60e,
0xb19a9bbc5e8ed4b098275703c0aa6732250462714cd1d94c250016547a524f2575024c8fd780a800,
0x15825a307b0bc781e6e62c80f052298ba1574aca21c7a2010111c37b268d19c3108607801b9b1c2e,
0x6e0101d4187701a075d07205304c000ec5d7ec270000f04a8c1ec781e5d28b8744062f1a0260014e,
0x114260020f83837094001554c144130c0f3094260be90046e647e0f8bc470dc681b5a0aa41970c27,
0x75c16a49dc11c1d819ac1142a002a9b9e2d17633244838b86c09478749d704016a49dc11c1d819ac,
0x7ddc0bc001c48520e2d8cc590b800042b7ae2b9aeabb0a825214838cc2a00078b987d8b6331b083,
0x14c2fa307b1e07d0982a8b42e1646f75db60781f7701f000110982a0b8251e07d75e2d1646f6d81a,
0x98150020f094471c48520e058b6331682500078b987d7486317ee71c687815d74e038081a309800,
0xa307bbd878748748bc1f854470dd9c085b709c59054001f6e74e01f0029007df8096e618e8704015,
0x8bc27001f18183b0980014c6f4e45d7bdb6b7edcb7add07c000200c090111ec11000300540f04814,
0x9edc3108196802f0022f0bae7310660b80076c95190660b800158530b62f2546f0b4000ee051585d,
0x2c065db680cc1082c000100b605a0eb417c5e0b8523a27d1301c7bc2faf8668b49376b0d0b400,
0x165d78167708047a481f0028c83e0b11c740984509dec0b6770b02e8145607e2f0980017c5e6e02e,
0xb381f040201746f7b1ef18dcfb72ddb7adf4e6321d01f001f881463b31cdb2c200028b1d0ec1c41f,
0xa42150481411c37672050845b6dc1200025b98250000f0aa90098000ac261e07976ae61f4548b46c,
0x1008030100501807020090280b0300d03829b3c22090363d8320d01104c1f0c01515c5609825,
0x5400208838c41400001008030200c0340e0a42209032044122307322dd203dda8bb0d216be89813,
0x52ae007e5294cda2993358c4a9a51407c003551e498c730015b90dab8e55b84b48f81f0026e9b181,
0x4cd679526a1950327647921760840081a031144c6b21d0708ebda84739ab8c8af366dc21edd89ede,
0x84253551e47526054c0319899556d2d23e0740094a534a0a6094005ecc760926354dc94a532998b,
0x40c9d91e485d815000253551e47526054c0319899556d2d23e054001aa2723a1d7984c0701da0291,
0x4690327647921760740021c1d8c9d02381e875e6a44155ecc760926354dc94a532993312a549a91a,
0xd547526300c64ad175584a9b132626585b4b48f8210017b31d82498d53725294ca64cc4a9526a,
0x8f2425c147964250025294d894aa6c9a57f0840007a91c3c1d08652368289b09d305569a52b3701e,
0x3266609400084d54742595a555b5042d826998c0326430840030556900260018b6266c3057a5fd56,
0x998de054003551e47671279089aa3c4a9709625a2d826002523551e476559c6562d9084124290d56,
0x3654d055aba788e8744c07a827381c6b30f79a910857b6082536c2694d3359d2a12a6a3249d5fe73,
0x3c102bab77681353c54154570c2b8ae41475c1668f1911e0e6807d0623307c5f1b1c07e1f92bc19,
0x85dab21c1900001008030100501807020090280b0300d03829088240d8f60c834044122307322dd2,
0x300c64ad1755a6d4ca582d4b48f81e0025294cda4cd32129170666c3058032d2b9a8dc0640007514,
0x12819000b52d23e084000fc4c860876ac8223a1d07c0017df913b0f6801c08ef6acdce064d5498c7,
0x1d5a008dc02bcd9065d720883aa0190001e0729e742b321c1985cd507526300c64ad17086584cd32,
0x3d8320d0110488c1cc8b7480f040ae7681353c54154570560b1f60d1144707def80e081685f13b0f,
0x95d735d2480740005c1868c4ea2a7c1641700001008030100501807020090280b0300d0382909036,
0x4c4899c10245d779441d0001d9541d0003e5b8d768e8a4d1020780062cda1951c9b28a5e98035c3e,
0x9a6542a90097c1d001590781d390f74d102a2a7c35d579565762d739701d0001d55d8e9f06547130,
0x55d8e9f25b194d85de719157e074003dd342b44aa28d707c0094a53579329c01e0001d94a5336932,
0xb72ddb7ae00752c649884bd930fa559ad8e2a25b9897705000074c54501e5641f68cd70f84a4ca58,
0x15c1582c7d83445065d720883051abacea821cb00fe1889d9c528af05d9e125f918c5f735ca5345d,
0x8030100501807020090280b0300d03829090f60c834044122307322dd203c102b9da04d4f15055,
0x5cedd73255b78b0070b5b7dad6ac8764e273ed4a3151431d109be67a8e3260c6fc3a8a30c1700001,
0x15c1582c7d8344506414059a3674f7139342bdf98206317ece0814d36592621ca94a56b701a06cd5,
0x100501807020090280b0300d03829b3c22090363d8320d0110487322dd203c102b9da04d4f15055,
0x3dda04c54154570560b1f60d06414059a3139f98206317dabad6df062de72addb701a0000100803,
0xb382005c1a21e18b7ee024a8a1746f8c8050000100803010080300d03829090320d0110487322dd2,
0x44122307322dd203c102b9da04d4f1505515c1582c7d8344506414059a3674f7139342bdf98205f,
0x16deb76dc73dca1bc18a280100001008030100501807020090280b0300d03829b3c240d8f60c834,
0xb3c240d8320d0110487322dd203c10768131505515c1582c7d834190501668c4e7e60818c5fb3820,
0x100803010080300d03829
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1051 98 0x1aac4855b6ab52000000d480006ab520000000000000035200000000326800801000000000005c1d002182000025d910025800000001400400003fc035d5d2465138000050002000003ffc80c1a053ffc0039c4f9fdc00000150802fc8003ffe94e1a073ffc003fffffffc00000296e1a073ffc003fffffffc00000216e1a053ffc00005415c959f30000041118350630000041118f4041000098c111a9e75800000000408229fe009801a82b27980002f82bdffa798000a191b837879800180038a3980001f82f83bff7a798000a290993d87980008003aa3980001f8141281620000000004000003f80000010100000661ffbffffffc0000e424feeefff80393fdef1c3807f393fdef1c3807f3fff
      ((0, Nat.shiftLeft 1 1) :: (0, Nat.shiftLeft 1 49) :: F_all) chunks_4 = true := by
  decide +kernel

private theorem refute_all (a : Nat → Bool)
    (hAll : ∀ cl ∈ F_all, validCl a cl) : False :=
  (split_var 49 (fun hT_49_0 => (split_var 51 (fun hT_51_0 => checkRef_sound leaf_0_ok a hT_51_0) (fun hF_51_1 => checkRef_sound leaf_1_ok a hF_51_1) hT_49_0)) (fun hF_49_2 => (split_var 1 (fun hT_1_2 => (split_var 3 (fun hT_3_2 => checkRef_sound leaf_2_ok a hT_3_2) (fun hF_3_3 => checkRef_sound leaf_3_ok a hF_3_3) hT_1_2)) (fun hF_1_4 => checkRef_sound leaf_4_ok a hF_1_4) hF_49_2)) hAll)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro a hF0 hU0
  have hF : ∀ cl ∈ R45Leaf.baseF, R45Leaf.validCl a cl :=
    R45Leaf.transfer _ R45Leaf.baseF (by decide +kernel) a hF0
  have hU : ∀ cl ∈ R45Leaf.cubeTgt, R45Leaf.validCl a cl :=
    R45Leaf.transfer _ R45Leaf.cubeTgt (by decide +kernel) a hU0
  exact R45Leaf.refute_all a (R45Leaf.app_ok a R45Leaf.cubeTgt R45Leaf.baseF hU hF)
