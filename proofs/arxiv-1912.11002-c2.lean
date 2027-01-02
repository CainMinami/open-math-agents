import OMAStatements.S_arxiv_1912_11002_c2

open OMA.S_arxiv_1912_11002_c2
namespace TetProof

private def side (v : Fin 4) (j : Fin 3) : Bool :=
  decide (v = 0 ∨ v = j.succ)

private lemma coord (v : Fin 4) (j : Fin 3) :
    tetVertex v j = if side v j then 1 else -1 := by
  fin_cases v <;> fin_cases j <;> rfl

private lemma axes (σ : Equiv.Perm (Fin 4)) :
    ∃ (p : Equiv.Perm (Fin 3)) (s : Vec 3), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ v i, s i * tetVertex v (p i) = tetVertex (σ v) i := by
  have pairs : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 3, ∃ t : Bool,
      ∀ v : Fin 4, (v = a ∨ v = b) ↔ side v k = t := by decide
  have h (i : Fin 3) := pairs (σ.symm 0) (σ.symm i.succ)
    (σ.symm.injective.ne (Fin.succ_ne_zero i).symm)
  choose p t hp using h
  have he (i : Fin 3) (v : Fin 4) : side (σ v) i = true ↔ side v (p i) = t i := by
    rw [← hp]
    simp [side, Equiv.eq_symm_apply]
  have inj : Function.Injective p := by
    intro i j hij
    have ht : t i = t j := by
      have hi := (he i (σ.symm 0)).mp (by simp [side])
      have hj := (he j (σ.symm 0)).mp (by simp [side])
      rw [hij] at hi
      exact hi.symm.trans hj
    have hi := (he i (σ.symm i.succ)).mp (by simp [side])
    rw [hij, ht] at hi
    have hj := (he j (σ.symm i.succ)).mpr hi
    simpa [side] using hj
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),
    fun i => if t i then 1 else -1, ?_, ?_⟩
  · intro i
    cases ht : t i <;> simp [ht]
  · intro v i
    change (if t i then (1 : ℝ) else -1) * tetVertex v (p i) = _
    rw [coord, coord]
    have hh := he i v
    cases ht : t i <;> cases hx : side v (p i) <;> cases hy : side (σ v) i <;> simp [ht, hx, hy] at hh ⊢

private noncomputable def action (p : Equiv.Perm (Fin 3)) (s : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun x i := s i * x (p i)
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

private noncomputable def mon (a : Atom 3 3) : Field 3 3 := Pi.basisFun ℝ (Atom 3 3) a

private lemma value (a : Exponent 3 3) (i : Fin 3) (x v w : Vec 3) :
    formValue false (mon (a,i)) x v w = (∏ j, x j ^ (a.val j).val) * v i := by
  classical
  simp [formValue, dot, evaluate, mon, Pi.basisFun_apply, Pi.single_apply, ite_and, ite_mul]

private lemma signMul {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

theorem cubic : tetrahedronBasis 3 false false false := by
  classical
  refine ⟨Atom 3 3, mon, ⟨?_, ?_⟩, ?_⟩
  · exact (Pi.basisFun ℝ (Atom 3 3)).linearIndependent
  · intro v
    have h : Submodule.span ℝ (Set.range mon) = ⊤ := by
      exact (Pi.basisFun ℝ (Atom 3 3)).span_eq
    simp [h, tetSpace]
  intro σ
  obtain ⟨p,s,hs,hv⟩ := axes σ
  refine ⟨action p s, fun v => funext (hv v), ?_⟩
  rintro ⟨a,i⟩
  let b : Exponent 3 3 := ⟨fun j => a.val (p.symm j),
    (p.symm.sum_comp (fun j => (a.val j).val)).le.trans a.property⟩
  refine ⟨(b,p i), (∏ j, s j ^ (a.val j).val) * s i, signMul ?_ (hs i), ?_⟩
  · apply Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1) (fun _ _ => signMul) (Or.inl rfl)
    intro j _
    generalize (a.val j).val = n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact signMul ih (hs j)
  · intro x v w
    rw [value, value, ← Equiv.prod_comp p (fun j => x j ^ (b.val j).val)]
    simp [action, b, mul_pow, Finset.prod_mul_distrib]
    ring
end TetProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_11002_c2.main) := by
  intro h
  have bad := h.2 3 false false false TetProof.cubic
  simp [tetrahedronDegrees] at bad
