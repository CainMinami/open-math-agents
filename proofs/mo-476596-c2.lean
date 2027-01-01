import OMAStatements.S_mo_476596_c2

open OMA.S_mo_476596_c2 Denumerable

private theorem integralTest (y : ℚ) (d : ℕ) :
    (y ≠ 0 ∧ ∃ m : ℤ, y / ((d : ℚ) + 1) = m) ↔
    y.num.natAbs ≠ 0 ∧ y.den = 1 ∧ d + 1 ∣ y.num.natAbs := by
  rw [Int.natAbs_ne_zero, Rat.num_ne_zero, ← Int.natCast_dvd]
  have hd : (d : ℚ) + 1 ≠ 0 := by positivity
  constructor
  · rintro ⟨hy, m, hm⟩
    have he : y = (((↑(d + 1) : ℤ) * m : ℤ) : ℚ) := by
      rw [(div_eq_iff hd).mp hm]
      push_cast
      ring
    refine ⟨hy, ?_, ?_⟩
    · rw [he, Rat.den_intCast]
    · rw [he, Rat.num_intCast]
      exact dvd_mul_right _ _
  · rintro ⟨hy, hden, m, hm⟩
    refine ⟨hy, m, (div_eq_iff hd).mpr ?_⟩
    calc
      y = (y.num : ℚ) := (Rat.coe_int_num_of_den_eq_one hden).symm
      _ = _ := by rw [hm]; push_cast; ring

private abbrev Input := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def test (D : Table) (p : Input) : ℕ :=
  cond (p.2.2.1 == 0) 1
    (cond (p.2.2.2.1 == 1)
      (p.2.2.1 % (D (p.1, p.2.1, p.2.2.2.2.1, p.2.2.2.2.2) + 1)) 1)

private theorem testComp (D : Table) (h : Computable D) : Computable (test D) := by
  open Computable in
    have h₂ : Computable (fun p : Input => p.2.2) := snd.comp snd
    have h₃ := snd.comp h₂
    have h₄ := snd.comp h₃
    have ha := fst.comp h₂
    have hd := h.comp (fst.pair ((fst.comp snd).pair h₄))
    exact ((Primrec.beq.to_comp.comp ha (const 0))).cond (const 1)
      ((Primrec.beq.to_comp.comp (fst.comp h₃) (const 1)).cond
        (Primrec.nat_mod.to_comp.comp ha (succ.comp hd)) (const 1))

private abbrev PiFourMatrix := ℕ × ℕ × ℕ × ℕ × ℕ → ℕ

/- A column codes a list of challenges, one for each candidate k.
A failed response gives a denominator exceeding the length of the list. -/
private def entry (f : PiFourMatrix) (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let L := ofNat (List ℕ) p.2.2.1
  let a := Nat.unpair p.2.2.2
  cond (f (p.1, p.2.1, a.1, L.getD a.1 0, a.2) == 0) a.1 L.length

open Computable in
private theorem entryComp (f : PiFourMatrix) (hf : Computable f) : Computable (entry f) := by
  have hs : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2) := snd.comp snd
  have hl := (Primrec.ofNat (List ℕ)).to_comp.comp (fst.comp hs)
  have ha := Computable.unpair.comp (snd.comp hs)
  have hk := fst.comp ha
  have hj := (Primrec.list_getD 0).to_comp.comp hl hk
  have hv := hf.comp (fst.pair ((fst.comp snd).pair (hk.pair (hj.pair (snd.comp ha)))))
  exact (Primrec.beq.to_comp.comp hv (const 0)).cond hk (Primrec.list_length.to_comp.comp hl)

private theorem criterion (D : Table) (n : ℕ) :
    commonDenominators D n ↔
    ∀ i : ℕ, ∃ b : ℕ, b ≠ 0 ∧ ∀ s : ℕ, ∃ u : ℕ, D (n,i,s,u) + 1 ∣ b := by
  constructor
  · intro h i
    obtain ⟨y, hy⟩ := h i
    have aux (s : ℕ) : y.num.natAbs ≠ 0 ∧ ∃ u : ℕ, D (n,i,s,u) + 1 ∣ y.num.natAbs := by
      obtain ⟨w, hw⟩ := hy s
      unfold clears at hw
      rw [integralTest] at hw
      exact ⟨hw.1, w.num.natAbs, by simpa using hw.2.2⟩
    exact ⟨_, (aux 0).1, fun s => (aux s).2⟩
  · intro h x
    obtain ⟨b, hb, h'⟩ := h x.num.natAbs
    refine ⟨b, fun z => ?_⟩
    obtain ⟨u, hu⟩ := h' z.num.natAbs
    refine ⟨u, ?_⟩
    unfold clears
    rw [integralTest]
    simpa using And.intro hb hu

private theorem branch (a b c d : ℕ) :
    cond (a == b) c d = if a = b then c else d := by
  cases h : a == b
  · have hn : a ≠ b := by intro e; simp [e] at h
    simp [hn]
  · simp [beq_iff_eq.mp h]

private theorem reduction (f : PiFourMatrix) (n : ℕ) :
    commonDenominators (entry f) n ↔
      ∀ i : ℕ, ∃ k : ℕ, ∀ j : ℕ, ∃ t : ℕ, f (n,i,k,j,t) = 0 := by
  rw [criterion]
  constructor
  · intro h i
    obtain ⟨b, hb, H⟩ := h i
    by_contra bad
    push Not at bad
    choose j hj using bad
    let L := List.ofFn (fun k : Fin b => j k.val)
    obtain ⟨u, hu⟩ := H (Encodable.encode L)
    have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hu
    simp only [entry, ofNat_encode] at bound
    have len : L.length = b := List.length_ofFn
    by_cases he : f (n,i,u.unpair.1,L.getD u.unpair.1 0,u.unpair.2) = 0
    · simp only [he, beq_self_eq_true, cond_true] at bound
      have hk : u.unpair.1 < L.length := by omega
      have get : L.getD u.unpair.1 0 = j u.unpair.1 := by
        simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_ofFn hk
      rw [get] at he
      exact hj _ _ he
    · simp only [branch, if_neg he, len] at bound
      omega
  · intro h i
    obtain ⟨k, hk⟩ := h i
    refine ⟨k + 1, Nat.succ_ne_zero _, fun s => ?_⟩
    obtain ⟨t, ht⟩ := hk ((ofNat (List ℕ) s).getD k 0)
    exact ⟨Nat.pair k t, by simp only [entry, Nat.unpair_pair, ht, beq_self_eq_true, cond_true, dvd_refl]⟩

theorem OMA.solution : type_of% @OMA.S_mo_476596_c2.main := by
  constructor
  · intro D hD
    refine ⟨test D, testComp D hD, fun n x y z w => ?_⟩
    unfold clears
    rw [integralTest, Nat.dvd_iff_mod_eq_zero]
    by_cases h : y.num.natAbs = 0 <;> by_cases e : y.den = 1 <;> simp [test, branch, h, e]
  · exact fun f hf => ⟨entry f, entryComp f hf, reduction f⟩
