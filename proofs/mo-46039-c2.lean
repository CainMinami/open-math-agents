import OMAStatements.S_mo_46039_c2

open OMA.S_mo_46039_c2

private def q (x : GaussianInt) : ℤ := x.re ^ 2 + x.im ^ 2

private lemma qr (x : GaussianInt) : (star x * x).re = q x := by
  change x.re*x.re + (-1)*(-x.im)*x.im = x.re ^ 2 + x.im ^ 2
  ring

private lemma qzero (x : GaussianInt) (h : q x = 0) : x = 0 := by
  unfold q at h
  apply Zsqrtd.ext
  · change x.re = 0
    nlinarith [sq_nonneg x.im]
  · change x.im = 0
    nlinarith [sq_nonneg x.re]

private lemma qone (x : GaussianInt) (h : q x = 1) : ∃ i, x = phase i := by
  obtain ⟨a,b⟩ := x
  change a ^ 2 + b ^ 2 = 1 at h
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at h

private lemma col (x y : GaussianInt) (h : star x * x + star y * y = 1) :
    (∃ i, x = phase i ∧ y = 0) ∨ (∃ i, x = 0 ∧ y = phase i) := by
  have e : (star x * x).re + (star y * y).re = 1 :=
    congrArg (fun z : GaussianInt => z.re) h
  rw [qr, qr] at e
  have hx : 0 ≤ q x := by unfold q; positivity
  have hy : 0 ≤ q y := by unfold q; positivity
  by_cases hz : q x = 0
  · obtain ⟨i, hi⟩ := qone y (by omega)
    exact Or.inr ⟨i, qzero x hz, hi⟩
  · obtain ⟨i, hi⟩ := qone x (by omega)
    exact Or.inl ⟨i, hi, qzero y (by omega)⟩

private lemma pn (i : Fin 4) : phase i ≠ 0 := by fin_cases i <;> decide
private lemma pu (i : Fin 4) : star (phase i) * phase i = 1 := by fin_cases i <;> decide
private lemma pi' : Function.Injective phase := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma valid (p : Bool × Fin 4 × Fin 4) : preserves (monomial p) := by
  rcases p with ⟨b,i,j⟩
  unfold preserves
  ext r s : 1
  cases b <;> fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, monomial, pu]

private lemma uniqueParam : Function.Injective monomial := by
  rintro ⟨b,i,j⟩ ⟨c,k,l⟩ h
  have a := congrArg (fun m : Mat => m 0 0) h
  have d := congrArg (fun m : Mat => m 1 1) h
  have u := congrArg (fun m : Mat => m 0 1) h
  have v := congrArg (fun m : Mat => m 1 0) h
  cases b <;> cases c <;>
    simp [monomial, pn, Ne.symm (pn _), pi'.eq_iff] at a d u v ⊢ <;> aesop

private lemma classify (M : Mat) (h : preserves M) : ∃ p, M = monomial p := by
  have entry (i j : Fin 2) :
      star (M 0 i) * M 0 j + star (M 1 i) * M 1 j = (1 : Mat) i j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun m : Mat => m i j) h
  have ort : star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = 0 := by
    simpa using entry 0 1
  rcases col (M 0 0) (M 1 0) (by simpa using entry 0 0) with ⟨i,a,b⟩ | ⟨i,a,b⟩ <;>
    rcases col (M 0 1) (M 1 1) (by simpa using entry 1 1) with ⟨j,c,d⟩ | ⟨j,c,d⟩
  · simp [a,b,c,d,pn] at ort
  · exact ⟨(false,i,j), by rw [Matrix.eta_fin_two M,a,b,c,d]; rfl⟩
  · exact ⟨(true,j,i), by rw [Matrix.eta_fin_two M,a,b,c,d]; rfl⟩
  · simp [a,b,c,d,pn] at ort

theorem OMA.solution : type_of% @OMA.S_mo_46039_c2.main := by
  constructor
  · intro M
    exact ⟨classify M, by rintro ⟨p,rfl⟩; exact valid p⟩
  · let f : Bool × Fin 4 × Fin 4 → {M : Mat // preserves M} :=
      fun p => ⟨monomial p, valid p⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun _ _ h => uniqueParam (congrArg Subtype.val h)
      · rintro ⟨M,h⟩
        obtain ⟨p,hp⟩ := classify M h
        exact ⟨p, Subtype.ext hp.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
    simp
