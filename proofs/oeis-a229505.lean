import OMAStatements.S_oeis_a229505

-- Original proof by @Volkopat. Builds on the revision in PR 87356 by @MMexicann.

namespace OMA.P_oeis_a229505

open OMA.S_oeis_a229505

private def encW (v : Fin 3 → Fin 3) : Fin 27 :=
  ⟨(v 0).1 + (v 1).1 * 3 + (v 2).1 * 9,
   by have := (v 0).2; have := (v 1).2; have := (v 2).2; omega⟩

private def decW (x : Fin 27) (c : Fin 3) : Fin 3 :=
  ⟨(x.1 / 3 ^ c.1) % 3, Nat.mod_lt _ (by omega)⟩

private lemma decW_encW (v : Fin 3 → Fin 3) : decW (encW v) = v := by
  funext c; fin_cases c <;> (apply Fin.ext; unfold decW encW; dsimp; have := (v 0).2; have := (v 1).2; have := (v 2).2; omega)

private lemma encW_decW : ∀ x : Fin 27, encW (decW x) = x := by decide

-- Only equality of the outer colors affects the number of transitions.
private def rowType (v : Fin 3 → Fin 3) : Fin 2 :=
  if v 0 = v 2 then 0 else 1

private def stepErr (p v : Fin 3 → Fin 3) : ℕ :=
  (∑ c : Fin 2, if p ⟨c.1, by omega⟩ = v ⟨c.1 + 1, by omega⟩ then 1 else 0) + (∑ c : Fin 2, if p ⟨c.1 + 1, by omega⟩ = v ⟨c.1, by omega⟩ then 1 else 0)

private def multVal (pt nt de : Fin 2) : ℕ :=
  match de.1 with
  | 0 => match pt.1 with | 0 => 4 | _ => 2
  | _ => match nt.1 with
    | 0 => match pt.1 with | 0 => 0 | _ => 4
    | _ => 8

private def base1Val (t : Fin 2) (err : ℕ) : ℕ :=
  if err = 0 then (if t.1 = 0 then 9 else 18) else 0

private def dp : ℕ → Fin 2 → ℕ → ℕ
  | 0, _, _ => 0
  | 1, t, err => base1Val t err
  | n + 1, nt, err =>
    if herr : err ≤ 1 then
      ∑ pt : Fin 2, ∑ pe : Fin (err + 1),
        dp n pt pe.1 * multVal pt nt ⟨err - pe.1, by omega⟩
    else 0

private lemma dp_succ_eq (n : ℕ) (hn : 1 ≤ n) (nt : Fin 2) (err : ℕ) (herr : err ≤ 1) :
    dp (n + 1) nt err = ∑ pt : Fin 2, ∑ pe : Fin (err + 1),
      dp n pt pe.1 * multVal pt nt ⟨err - pe.1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ k => simp [dp, herr]

private lemma sum_fin_T (f : Fin 2 → ℕ) :
    (∑ t : Fin 2, f t) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  rw [Fin.sum_univ_def]; simp [List.finRange]

private lemma dp_closed (m : ℕ) :
    dp (m + 2) ⟨0, by omega⟩ 0 = 72 * 6 ^ m ∧
    dp (m + 2) ⟨0, by omega⟩ 1 = (96 * m + 72) * 6 ^ m ∧
    dp (m + 2) ⟨1, by omega⟩ 0 = 72 * 6 ^ m ∧
    dp (m + 2) ⟨1, by omega⟩ 1 = (96 * m + 216) * 6 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, dp_succ_eq _ (by omega) _ _ (by omega), sum_fin_T]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
        Nat.reduceSub, Nat.reduceAdd, multVal, h0, h1, h2, h3]
      ring

private lemma mistakes_succ (n : ℕ) (hn : 1 ≤ n) (A : Fin (n + 1) → Fin 3 → Fin 3) :
    mistakes (n + 1) A = mistakes n (fun r => A r.castSucc) +
      stepErr (A ⟨n - 1, by omega⟩) (A (Fin.last n)) := by
  cases n with
  | zero => omega
  | succ k =>
    change (∑ r : Fin (k + 1), stepErr (A ⟨r.val, by omega⟩) (A ⟨r.val + 1, by omega⟩)) =
      (∑ r : Fin k, stepErr (A ⟨r.val, by omega⟩) (A ⟨r.val + 1, by omega⟩)) +
        stepErr (A ⟨k, by omega⟩) (A (Fin.last (k + 1)))
    rw [Fin.sum_univ_castSucc]
    rfl

private lemma step_card_0 : ∀ i : Fin 9, ∀ nt : Fin 2, ∀ de : Fin 2,
    (∑ c : Fin 27, if rowType (decW c) = nt ∧ stepErr (decW ⟨0 + i.1, by omega⟩) (decW c) = de.1 then 1 else 0) =
    multVal (rowType (decW ⟨0 + i.1, by omega⟩)) nt de := by decide
private lemma step_card_9 : ∀ i : Fin 9, ∀ nt : Fin 2, ∀ de : Fin 2,
    (∑ c : Fin 27, if rowType (decW c) = nt ∧ stepErr (decW ⟨9 + i.1, by omega⟩) (decW c) = de.1 then 1 else 0) =
    multVal (rowType (decW ⟨9 + i.1, by omega⟩)) nt de := by decide
private lemma step_card_18 : ∀ i : Fin 9, ∀ nt : Fin 2, ∀ de : Fin 2,
    (∑ c : Fin 27, if rowType (decW c) = nt ∧ stepErr (decW ⟨18 + i.1, by omega⟩) (decW c) = de.1 then 1 else 0) =
    multVal (rowType (decW ⟨18 + i.1, by omega⟩)) nt de := by decide

private lemma step_card_code (pc : Fin 27) (nt : Fin 2) (de : Fin 2) :
    (∑ c : Fin 27, if rowType (decW c) = nt ∧ stepErr (decW pc) (decW c) = de.1 then 1 else 0) =
    multVal (rowType (decW pc)) nt de := by
  if h0 : pc.1 < 9 then
    have hp : pc = ⟨0 + (pc.1 - 0), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hp]; exact step_card_0 ⟨pc.1 - 0, by omega⟩ nt de
  else
  if h9 : pc.1 < 18 then
    have hp : pc = ⟨9 + (pc.1 - 9), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hp]; exact step_card_9 ⟨pc.1 - 9, by omega⟩ nt de
  else
    have hp : pc = ⟨18 + (pc.1 - 18), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hp]; exact step_card_18 ⟨pc.1 - 18, by omega⟩ nt de

private lemma step_card (p : Fin 3 → Fin 3) (nt : Fin 2) (de : ℕ) (hde : de ≤ 1) :
    Fintype.card {v : Fin 3 → Fin 3 // rowType v = nt ∧ stepErr p v = de} =
    multVal (rowType p) nt ⟨de, by omega⟩ := by
  let e : {v : Fin 3 → Fin 3 // rowType v = nt ∧ stepErr p v = de} ≃
      {c : Fin 27 // rowType (decW c) = nt ∧ stepErr (decW (encW p)) (decW c) = de} :=
    ⟨fun ⟨v, hv⟩ => ⟨encW v, by rw [decW_encW, decW_encW]; exact hv⟩,
     fun ⟨c, hc⟩ => ⟨decW c, by rw [decW_encW] at hc; exact hc⟩,
     fun ⟨v, _⟩ => Subtype.ext (decW_encW v),
     fun ⟨c, _⟩ => Subtype.ext (encW_decW c)⟩
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hsum : (Finset.univ.filter (fun c : Fin 27 => rowType (decW c) = nt ∧ stepErr (decW (encW p)) (decW c) = de)).card =
      ∑ c : Fin 27, if rowType (decW c) = nt ∧ stepErr (decW (encW p)) (decW c) = de then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsum, step_card_code (encW p) nt ⟨de, by omega⟩, decW_encW]

private lemma base1_card_code : ∀ t : Fin 2, ∀ err : Fin 2,
    (∑ c : Fin 27, if rowType (decW c) = t ∧ (0) = err.1 then 1 else 0) =
    base1Val t err.1 := by decide

private lemma card_total_eq_dp (n : ℕ) (hn : 1 ≤ n) :
    ∀ (t : Fin 2) (err : ℕ), err ≤ 1 →
      Fintype.card {A : Fin n → Fin 3 → Fin 3 // mistakes n A = err ∧ rowType (A ⟨n - 1, by omega⟩) = t} =
      dp n t err := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro t err herr
      let e : {A : Fin 1 → Fin 3 → Fin 3 // mistakes 1 A = err ∧ rowType (A ⟨1 - 1, by omega⟩) = t} ≃
          {c : Fin 27 // rowType (decW c) = t ∧ (0) = err} :=
        ⟨fun x => ⟨encW (x.1 0), by
          rw [decW_encW]; refine ⟨x.2.2, ?_⟩
          have h1 := x.2.1; unfold mistakes at h1; rw [Fin.sum_univ_zero] at h1; exact h1⟩,
         fun x => ⟨fun _ => decW x.1, by
          refine ⟨?_, x.2.1⟩; unfold mistakes; rw [Fin.sum_univ_zero]; exact x.2.2⟩,
         fun x => Subtype.ext (by funext r; fin_cases r; exact decW_encW (x.1 0)),
         fun x => Subtype.ext (encW_decW x.1)⟩
      rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
      exact base1_card_code t ⟨err, by omega⟩
    | succ k =>
      intro nt err herr
      let n := k + 1
      have hn' : 1 ≤ n := by omega
      rw [dp_succ_eq n hn' nt err herr]
      let φ : (Σ pt : Fin 2, Σ pe : Fin (err + 1),
          Σ A0 : {A : Fin n → Fin 3 → Fin 3 // mistakes n A = pe.1 ∧ rowType (A ⟨n - 1, by omega⟩) = pt},
          {v : Fin 3 → Fin 3 // rowType v = nt ∧ stepErr (A0.1 ⟨n - 1, by omega⟩) v = err - pe.1}) →
          {A : Fin (n + 1) → Fin 3 → Fin 3 // mistakes (n + 1) A = err ∧ rowType (A ⟨n + 1 - 1, by omega⟩) = nt} :=
        fun ⟨_, pe, ⟨A0, hA0m, _⟩, ⟨v, hv_t, hstep⟩⟩ =>
          ⟨Fin.snoc A0 v, by
            have hcast : (fun r : Fin n => (Fin.snoc A0 v : Fin (n + 1) → Fin 3 → Fin 3) r.castSucc) = A0 := by
              funext r; exact Fin.snoc_castSucc _ _ r
            have hlast : (Fin.snoc A0 v : Fin (n + 1) → Fin 3 → Fin 3) (Fin.last n) = v := Fin.snoc_last _ _
            have hp : (Fin.snoc A0 v : Fin (n + 1) → Fin 3 → Fin 3) ⟨n - 1, by omega⟩ = A0 ⟨n - 1, by omega⟩ := by
              have : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).castSucc := rfl
              rw [this]; exact congrFun hcast ⟨n - 1, by omega⟩
            have hl2 : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [Fin.last])
            constructor
            · rw [mistakes_succ n hn', hcast, hlast, hp, hA0m, hstep]; omega
            · rw [hl2, hlast]; exact hv_t⟩
      have hbij : Function.Bijective φ := by
        constructor
        · rintro ⟨pta, pea, ⟨A0a, hma, hpa⟩, ⟨va, _, _⟩⟩ ⟨ptb, peb, ⟨A0b, hmb, hpb⟩, ⟨vb, _, _⟩⟩ heq
          have hfun : (Fin.snoc A0a va : Fin (n + 1) → Fin 3 → Fin 3) = Fin.snoc A0b vb := congrArg Subtype.val heq
          have hA0 : A0a = A0b := by funext i; simpa using congrFun hfun i.castSucc
          have hv : va = vb := by simpa using congrFun hfun (Fin.last n)
          subst hA0; subst hv
          have hpt : pta = ptb := hpa.symm.trans hpb
          have hpe : pea = peb := Fin.ext (hma.symm.trans hmb)
          subst hpt; subst hpe; rfl
        · rintro ⟨A, hAm, hAt⟩
          let A0 : Fin n → Fin 3 → Fin 3 := fun r => A r.castSucc
          let v : Fin 3 → Fin 3 := A (Fin.last n)
          have hms : mistakes (n + 1) A = mistakes n A0 + stepErr (A0 ⟨n - 1, by omega⟩) v :=
            mistakes_succ n hn' A
          have hpe_lt : mistakes n A0 < err + 1 := by omega
          let pe : Fin (err + 1) := ⟨mistakes n A0, hpe_lt⟩
          let pt : Fin 2 := rowType (A0 ⟨n - 1, by omega⟩)
          have hl2 : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [Fin.last])
          have hvt : rowType v = nt := by rwa [hl2] at hAt
          have hstep : stepErr (A0 ⟨n - 1, by omega⟩) v = err - pe.1 := by dsimp [pe]; omega
          refine ⟨⟨pt, pe, ⟨A0, rfl, rfl⟩, ⟨v, hvt, hstep⟩⟩, ?_⟩
          apply Subtype.ext; funext i; refine Fin.lastCases ?_ ?_ i
          · dsimp [φ, v]; rw [Fin.snoc_last]
          · intro j; dsimp [φ, A0]; rw [Fin.snoc_castSucc]
      rw [Fintype.card_congr (Equiv.ofBijective φ hbij).symm, Fintype.card_sigma]
      apply Finset.sum_congr rfl; intro pt _
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl; intro pe _
      rw [Fintype.card_sigma]
      let de : Fin 2 := ⟨err - pe.1, by omega⟩
      have hconst : ∀ A0 : {A : Fin n → Fin 3 → Fin 3 // mistakes n A = pe.1 ∧ rowType (A ⟨n - 1, by omega⟩) = pt},
          Fintype.card {v : Fin 3 → Fin 3 // rowType v = nt ∧ stepErr (A0.1 ⟨n - 1, by omega⟩) v = err - pe.1} =
          multVal pt nt de := by
        intro A0; rw [step_card _ nt (err - pe.1) (by omega), A0.2.2]
      have hsum_eq : (∑ A0 : {A : Fin n → Fin 3 → Fin 3 // mistakes n A = pe.1 ∧ rowType (A ⟨n - 1, by omega⟩) = pt},
          Fintype.card {v : Fin 3 → Fin 3 // rowType v = nt ∧ stepErr (A0.1 ⟨n - 1, by omega⟩) v = err - pe.1}) =
          ∑ _A0 : {A : Fin n → Fin 3 → Fin 3 // mistakes n A = pe.1 ∧ rowType (A ⟨n - 1, by omega⟩) = pt},
            multVal pt nt de :=
        Finset.sum_congr rfl fun A0 _ => hconst A0
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih hn' pt pe.1 (by omega)]

private lemma uses_ge_2 (n : ℕ) (_hn : 1 ≤ n) (A : Fin n → Fin 3 → Fin 3) (hm : mistakes n A = 1) :
    2 ≤ (Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2)).card := by
  by_contra! hlt
  have hle1 : (Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2)).card ≤ 1 := by omega
  have hsame (r s : Fin n) (c d : Fin 3) : (if A r c = A s d then 1 else 0 : ℕ) = 1 :=
    if_pos (Finset.card_le_one.mp hle1 _ (Finset.mem_image.mpr ⟨(r, c), Finset.mem_univ _, rfl⟩)
      _ (Finset.mem_image.mpr ⟨(s, d), Finset.mem_univ _, rfl⟩))
  simp [mistakes, hsame] at hm

private lemma mistakes_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin 3)) (A : Fin n → Fin 3 → Fin 3) :
    mistakes n (fun r c => σ (A r c)) = mistakes n A := by
  unfold mistakes
  simp only [Equiv.apply_eq_iff_eq]

private lemma rowMajor_unique_perm (n : ℕ) (A B : Fin n → Fin 3 → Fin 3)
    (hA : isRowMajor n A) (hB : isRowMajor n B)
    (hcard : 2 ≤ (Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2)).card)
    (σ : Equiv.Perm (Fin 3)) (hσ : (fun r c => σ (A r c)) = B) :
    σ = Equiv.refl _ := by
  subst B
  let f (i : Fin (3*n)) := A ⟨i.val/3, by omega⟩ ⟨i.val%3, by omega⟩
  -- A changed value forces an earlier change, on one side or the other.
  have fix (i : Fin (3*n)) : σ (f i) = f i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply Fin.ext
      rcases lt_trichotomy (σ (f i)).val (f i).val with h | h | h
      · obtain ⟨j,hj,g⟩ := hA i _ h
        have u : f j = σ (f i) := Fin.ext g
        have : f j = f i := σ.injective ((ih j hj).trans u)
        rw [this] at u
        exact congrArg Fin.val u.symm
      · exact h
      · obtain ⟨j,hj,g⟩ := hB i _ h
        have u : f j = f i := (ih j hj).symm.trans (Fin.ext g)
        rw [← u, ih j hj]
  have hfix : ∀ v : Fin 3, v ∈ Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2) → σ v = v := by
    intro v hv
    obtain ⟨⟨r,c⟩,_,rfl⟩ := Finset.mem_image.mp hv
    have h := fix ⟨3*r.val+c.val, by omega⟩
    dsimp [f] at h
    rwa [show (⟨(3*r.val+c.val)/3, by omega⟩ : Fin n) = r from Fin.ext (by dsimp; omega),
      show (⟨(3*r.val+c.val)%3, by omega⟩ : Fin 3) = c from Fin.ext (by dsimp; omega)] at h
  ext x
  by_cases hx : x ∈ Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2)
  · exact congrArg Fin.val (hfix x hx)
  · have hnot : σ x ∉ Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2) := by
      intro hmem; exact hx ((σ.injective (hfix (σ x) hmem)) ▸ hmem)
    let S := Finset.univ.image (fun p : Fin n × Fin 3 => A p.1 p.2)
    have hcomp : (Finset.univ \ S).card ≤ 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; dsimp [S]; omega
    exact congrArg Fin.val (Finset.card_le_one.mp hcomp _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩))

private lemma exists_perm_rowMajor (n : ℕ) (A : Fin n → Fin 3 → Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), isRowMajor n (fun r c => σ (A r c)) := by
  classical
  let f (i : Fin (3*n)) := A ⟨i.val/3, by omega⟩ ⟨i.val%3, by omega⟩
  let seen (c : Fin 3) := ∃ j : ℕ, ∃ h : j < 3*n, f ⟨j,h⟩ = c
  let pos (c : Fin 3) := if h : seen c then Nat.find h else 3*n
  -- Sorting first occurrences also handles unused colors, which sort to the end.
  let p := Tuple.sort pos
  refine ⟨p.symm, fun i v hv => ?_⟩
  change v < (p.symm (f i)).val at hv
  let b : Fin 3 := ⟨v, by omega⟩
  have hb : b < p.symm (f i) := hv
  have h : pos (p b) ≤ pos (f i) := by
    simpa [p] using Tuple.monotone_sort pos hb.le
  have hi : seen (f i) := ⟨i.val, i.isLt, rfl⟩
  have le : pos (p b) ≤ i.val := h.trans (by
    rw [show pos (f i) = Nat.find hi by simp [pos,hi]]
    exact Nat.find_min' hi ⟨i.isLt,rfl⟩)
  unfold pos at le
  split at le
  next he =>
    obtain ⟨hj,hf⟩ := Nat.find_spec he
    let j : Fin (3*n) := ⟨Nat.find he,hj⟩
    have eq : p.symm (f j) = b := by rw [show f j = p b from hf]; simp
    refine ⟨j, lt_of_le_of_ne le ?_, congrArg Fin.val eq⟩
    intro e
    have q : j = i := Fin.ext e
    rw [q] at eq
    exact hb.ne eq.symm
  next => omega

private lemma a_eq_total (n : ℕ) (hn : 1 ≤ n) :
    6 * a n = ∑ t : Fin 2, dp n t 1 := by
  unfold a; rw [if_neg (by omega)]
  have htot : Fintype.card {A : Fin n → Fin 3 → Fin 3 // mistakes n A = 1} =
      ∑ t : Fin 2, dp n t 1 := by
    simp_rw [← card_total_eq_dp n hn _ 1 (le_refl _)]
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : mistakes n A = 1 <;> simp [h]
  rw [← htot]
  let ψ : Equiv.Perm (Fin 3) × {A : Fin n → Fin 3 → Fin 3 // mistakes n A = 1 ∧ isRowMajor n A} →
      {A : Fin n → Fin 3 → Fin 3 // mistakes n A = 1} :=
    fun ⟨σ, ⟨A, hAm, _⟩⟩ => ⟨fun r c => σ (A r c), by rw [mistakes_comp_perm]; exact hAm⟩
  have hbij : Function.Bijective ψ := by
    constructor
    · rintro ⟨σa, ⟨Aa, hAma, hAra⟩⟩ ⟨σb, ⟨Ab, _, hArb⟩⟩ heq
      have hfun : (fun r c => σa (Aa r c)) = fun r c => σb (Ab r c) := congrArg Subtype.val heq
      have hcomp : (fun r c => (σb.symm * σa) (Aa r c)) = Ab := by
        funext r c; simp only [Equiv.Perm.mul_apply]; exact congrArg σb.symm (congrFun (congrFun hfun r) c) |>.trans (σb.symm_apply_apply _)
      have hid := rowMajor_unique_perm n Aa Ab hAra hArb (uses_ge_2 n hn Aa hAma) (σb.symm * σa) hcomp
      have hσeq : σa = σb := by
        ext x; have := Equiv.congr_fun hid x
        simp only [Equiv.Perm.mul_apply, Equiv.refl_apply] at this
        exact congrArg Fin.val ((σb.symm_apply_eq).mp this)
      subst hσeq
      have hAeq : Aa = Ab := by funext r c; exact σa.injective (congrFun (congrFun hfun r) c)
      subst hAeq; rfl
    · rintro ⟨A, hAm⟩
      obtain ⟨τ, hτ⟩ := exists_perm_rowMajor n A
      let B : Fin n → Fin 3 → Fin 3 := fun r c => τ (A r c)
      have hBm : mistakes n B = 1 := by rw [mistakes_comp_perm]; exact hAm
      refine ⟨⟨τ.symm, ⟨B, hBm, hτ⟩⟩, ?_⟩
      apply Subtype.ext; funext r c; dsimp [ψ, B]; exact τ.symm_apply_apply _
  rw [← Fintype.card_congr (Equiv.ofBijective ψ hbij), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma a_closed_m (m : ℕ) : a (m + 2) = (32 * m + 48) * 6 ^ m := by
  have htot := a_eq_total (m + 2) (by omega)
  obtain ⟨_, h1, _, h3⟩ := dp_closed m
  rw [sum_fin_T] at htot
  rw [h1, h3] at htot
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) (by rw [htot]; ring)

private lemma a_zero : a 0 = 0 := by unfold a; simp
private lemma a_val_1 : a 1 = 0 := by
  have h1 := a_eq_total 1 (by omega)
  have hdp : (∑ t : Fin 2, dp 1 t 1) = 0 := by decide
  omega
private lemma a_val_2 : a 2 = 48 := by simpa using a_closed_m 0
private lemma a_val_3 : a 3 = 480 := by simpa using a_closed_m 1

end OMA.P_oeis_a229505

open PowerSeries OMA.P_oeis_a229505 in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229505.main := by
  constructor
  · ext (_|_|_|_|m) <;>
      simp [a_zero,a_val_1,a_closed_m,pow_succ,mul_add,mul_sub,sub_mul,add_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> ring
  · rintro (_|_|m) h <;> try omega
    rw [a_closed_m,show 2+(m+2)=4+m by omega,pow_add,show m+1+1-2=m by omega,
      mul_assoc _ _ ((3:ℤ)^m),
      ← mul_pow]
    push_cast
    ring
