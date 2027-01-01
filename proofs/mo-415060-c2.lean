import OMAStatements.S_mo_415060_c2

open OMA.S_mo_415060_c2

private theorem termZero (t : Term) (n : ℕ) (s : List ℕ) :
    (t.zeroAt s.length).val (s ++ [n]) = t.val (s ++ [0]) := by
  induction t with
  | var i =>
    simp only [Term.zeroAt]
    split
    · subst i
      simp [Term.val, List.getD]
    · rename_i h
      simp only [Term.val]
      induction s generalizing i with
      | nil => cases i <;> simp_all [List.getD]
      | cons a s ih =>
        cases i with
        | zero => rfl
        | succ i => exact ih i (by simpa using h)
  | num => rfl
  | add t u ht hu => simp only [Term.zeroAt, Term.val, ht, hu]
  | mul t u ht hu => simp only [Term.zeroAt, Term.val, ht, hu]

private theorem matrixZero (p : MatrixFm) (r : Fin 3 → RealCode) (n : ℕ) (s : List ℕ) :
    (p.zeroAt s.length).eval r (s ++ [n]) ↔ p.eval r (s ++ [0]) := by
  induction p generalizing s with
  | eq => simp only [MatrixFm.zeroAt, MatrixFm.eval, termZero]
  | bit => simp only [MatrixFm.zeroAt, MatrixFm.eval, termZero]
  | neg p ih => simp only [MatrixFm.zeroAt, MatrixFm.eval, ih]
  | conj p q ih jh => simp only [MatrixFm.zeroAt, MatrixFm.eval, ih, jh]
  | ex p ih =>
    simp only [MatrixFm.zeroAt, MatrixFm.eval]
    exact exists_congr fun m => ih (m :: s)

private theorem dual (D : Set RealCode) (p : MatrixFm) (x : RealCode) :
    singletonPredicate D p x ↔ ¬ sigma2 D p 0 x := by
  simp [singletonPredicate, sigma2]

private theorem interpret (D : Set RealCode) (p b : MatrixFm) (n : ℕ)
    (B : RealCode → Prop) (hb : ∀ x y z, arith b n x y z ↔ B x) :
    n ∈ pi3 D (implication p b) ↔ ∀ x ∈ D, singletonPredicate D p x → B x := by
  have he (x y z : RealCode) :
      arith (implication p b) n x y z ↔ ¬ (¬ arith p 0 x y z ∧ ¬ B x) := by
    rw [← hb x y z]
    unfold arith implication
    simp only [MatrixFm.eval]
    exact not_congr (and_congr (not_congr (matrixZero p _ n [])) Iff.rfl)
  constructor
  · intro h x hx hs
    obtain ⟨y, hy, hall⟩ := h x hx
    obtain ⟨z, hz, hn⟩ := hs y hy
    exact Classical.byContradiction fun hnb => (he x y z).mp (hall z hz) ⟨hn, hnb⟩
  · intro h x hx
    by_cases hB : B x
    · exact ⟨x, hx, fun z _ => (he x x z).mpr fun bad => bad.2 hB⟩
    have hs : ¬ singletonPredicate D p x := fun h' => hB (h x hx h')
    obtain ⟨y, hy, hall⟩ := not_not.mp ((not_congr (dual D p x)).mp hs)
    exact ⟨y, hy, fun z hz => (he x y z).mpr fun bad => bad.1 (hall z hz)⟩

private theorem positiveBit (D : Set RealCode) (p : MatrixFm) (n : ℕ) :
    n ∈ pi3 D (yes p) ↔ ∀ x ∈ D, singletonPredicate D p x → n ∈ x :=
  interpret D p (.bit 0 (.var 0)) n (fun x => n ∈ x) (fun _ _ _ => Iff.rfl)

private theorem negativeBit (D : Set RealCode) (p : MatrixFm) (n : ℕ) :
    n ∈ pi3 D (noBit p) ↔ ∀ x ∈ D, singletonPredicate D p x → n ∉ x :=
  interpret D p (.neg (.bit 0 (.var 0))) n (fun x => n ∉ x) (fun _ _ _ => Iff.rfl)

theorem OMA.solution : type_of% @OMA.S_mo_415060_c2.main := by
  intro sh comp
  have down (p : MatrixFm) : pi3 Set.univ p ⊆ pi3 L p :=
    fun n hn x hx => (sh p n x hx).mp (hn x (Set.mem_univ _))
  refine ⟨down, ?_, ?_⟩
  · rintro A ha p q ⟨hp, hq⟩
    have hp' := down p
    have hq' := down q
    rw [hp] at hp'
    rw [hq] at hq'
    have strictP : A ⊂ pi3 L p := by
      refine ⟨hp', fun rev => ha ?_⟩
      rw [Set.Subset.antisymm hp' rev]
      exact comp.1 p
    have strictQ : Aᶜ ⊂ pi3 L q := by
      refine ⟨hq', fun rev => ha ?_⟩
      have hc := comp.2 _ (comp.1 q)
      rwa [Set.Subset.antisymm rev hq', compl_compl] at hc
    obtain ⟨n, hn, hnA⟩ := Set.exists_of_ssubset strictP
    exact ⟨comp.1 p, comp.1 q, ⟨n, hn, hq' hnA⟩, strictP, strictQ⟩
  · intro A ha p unique
    have emptyL : ∀ x ∈ L, ¬ singletonPredicate L p x := by
      intro x hx hs
      have hv := (dual Set.univ p x).mpr fun h =>
        (dual L p x).mp hs ((sh p 0 x hx).mp h)
      exact ha ((unique x).mp hv ▸ hx)
    refine ⟨emptyL, ⟨?_, ?_⟩, ?_, ?_⟩
    · ext n
      simp [positiveBit, unique]
    · ext n
      simp [negativeBit, unique]
    · exact Set.eq_univ_of_forall fun n =>
        (positiveBit L p n).mpr fun x hx hs => (emptyL x hx hs).elim
    · exact Set.eq_univ_of_forall fun n =>
        (negativeBit L p n).mpr fun x hx hs => (emptyL x hx hs).elim
