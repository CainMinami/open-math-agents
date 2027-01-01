import OMAStatements.S_mo_341720_c2

namespace OMA.S_mo_341720_c2
open Module
noncomputable section

private theorem quotient_of_nondegenerate {I V : Type} [AddCommGroup V] [Module ℂ V]
    (d : Data I V) (h : d.Lowest) (b : d.Candidate)
    (nd : ∀ x, (∀ y, d.B y x = 0) → x = 0) : d.RadicalQuotient := by
  have gen (i : I) : d.rep (FreeAlgebra.ι ℂ i) = d.X i := by simp [Data.rep]
  have onto : Function.Surjective d.eval := by
    intro x
    induction h.2.2 x with
    | vac => exact ⟨1, show d.rep 1 d.v = d.v by simp⟩
    | add _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b', rfl⟩ := hy
      exact ⟨a + b', map_add _ _ _⟩
    | smul c _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, map_smul _ _ _⟩
    | act i _ _ hx =>
      obtain ⟨a, rfl⟩ := hx
      refine ⟨FreeAlgebra.ι ℂ i * a, ?_⟩
      change d.rep _ d.v = d.X i (d.rep a d.v)
      rw [map_mul, gen, End.mul_apply]
  refine ⟨Submodule.span_le.mpr ?_, onto, ?_⟩
  · rintro _ ⟨a, r, hr, rfl⟩
    change d.rep (a * r) d.v = 0
    rw [map_mul, End.mul_apply]
    suffices d.rep r d.v = 0 by rw [this, map_zero]
    rcases hr with ⟨_, hr⟩ | ⟨i,j,t,_,ht,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · rw [hr]; rfl
    · simp only [map_sub, map_mul, gen, ht, Data.bracket, apply_ite d.rep, map_neg]
      simp
    · rw [gen, h.1 i hi]
    · rw [map_sub, gen, AlgHom.commutes, LinearMap.sub_apply, h.2.1 i hi]
      exact sub_self _
  · intro w
    constructor
    · intro hw u
      rw [hw]
      simpa using b.2.2.2.1 (d.eval u) d.v 0
    · intro hw
      apply nd
      intro y
      obtain ⟨u, rfl⟩ := onto y
      exact hw u

private abbrev N := Fin 3
private abbrev W := N → ℂ

private def E (i j : N) : End ℂ W where
  toFun x k := if k = i then x j else 0
  map_add' x y := by ext k; by_cases h : k = i <;> simp [h]
  map_smul' c x := by ext k; by_cases h : k = i <;> simp [h]

@[simp] private theorem entry (i j : N) (x : W) (k : N) :
    E i j x k = if k = i then x j else 0 := rfl

private def diag (s : N → ℂ) : End ℂ W where
  toFun x k := s k * x k
  map_add' x y := by ext k; simp [mul_add]
  map_smul' c x := by ext k; simp [mul_left_comm]

@[simp] private theorem diag_apply (s : N → ℂ) (x : W) (k : N) :
    diag s x k = s k * x k := rfl

private def p (i : N) : Bool := decide (i = 2)
private def e (i : N) : W := fun k => if k = i then 1 else 0
private def form (x y : W) : ℂ :=
  star (x 0) * y 0 - star (x 1) * y 1 + star (x 2) * y 2

/- The natural gl(2|1) module, with two even coordinates followed by one odd.
The star sends Eᵢⱼ to sᵢsⱼ Eⱼᵢ for signs (+,-,+). The odd raising operators
are E₂₀ and E₂₁. The first takes the vacuum to e₂ and both kill e₂,
whereas the even E₁₀ takes the vacuum to the negative vector e₁. -/
private def model : Data (N × N) W where
  X ij := E ij.1 ij.2
  deg ij := (ij.1.val : ℤ) - ij.2.val
  odd ij := xor (p ij.1) (p ij.2)
  parity := diag fun i => if p i then -1 else 1
  height := diag fun i => i.val
  v := e 0
  wt ij := if ij.1 = 0 then 1 else 0
  B := form

private theorem unit_mem (i j : N) :
    E i j ∈ model.piece (model.deg (i,j)) (model.odd (i,j)) :=
  Submodule.subset_span ⟨(i,j), rfl, rfl, rfl⟩

private theorem prod_mem (i j k l : N) :
    E i j * E k l ∈ model.piece (model.deg (i,j) + model.deg (k,l))
      (xor (model.odd (i,j)) (model.odd (k,l))) := by
  by_cases h : j = k
  · subst k
    have he : E i j * E j l = E i l := by
      ext x a; simp [End.mul_apply]
    have hd : model.deg (i,j) + model.deg (j,l) = model.deg (i,l) := by
      simp [model]
    have hp : xor (model.odd (i,j)) (model.odd (j,l)) = model.odd (i,l) := by
      simp only [model]; cases p i <;> cases p j <;> cases p l <;> rfl
    rw [he, hd, hp]
    exact unit_mem i l
  · have he : E i j * E k l = 0 := by
      ext x a; simp [End.mul_apply, h]
    rw [he]
    exact Submodule.zero_mem _

private theorem triangular : model.Triangular := by
  refine ⟨?_, by funext k; fin_cases k <;> simp [model, e, p], ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro x; funext k
    simp [model, End.mul_apply]; split <;> ring
  · rintro ⟨i,j⟩
    apply LinearMap.ext; intro x; funext k
    simp only [model]
    by_cases hi : p i = true <;> by_cases hj : p j = true <;> by_cases hk : k = i <;>
      simp [End.mul_apply, hk, hi, hj]
  · rintro ⟨i,j⟩
    apply LinearMap.ext; intro x; funext k
    by_cases hk : k = i <;> simp [model, End.mul_apply, hk, sub_mul]
  · rintro ⟨i,j⟩ ⟨k,l⟩
    have h := prod_mem k l i j
    rw [add_comm, Bool.xor_comm] at h
    unfold Data.bracket
    apply Submodule.sub_mem _ (prod_mem i j k l)
    split
    · exact Submodule.neg_mem _ h
    · exact h

private theorem lowest : model.Lowest := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ h
    change (i.val : ℤ) - j.val < 0 at h
    have hj : j ≠ 0 := by intro hj; subst j; simp at h; omega
    funext k
    simp [model, e, hj]
  · rintro ⟨i,j⟩ h
    change (i.val : ℤ) - j.val = 0 at h
    have : i = j := by apply Fin.ext; omega
    subst j
    funext k
    by_cases hi : i = 0 <;> simp [model, e, hi]
  · intro x
    let S := fun i => 0 < model.deg i
    have he (i : N) : model.Generated S (e i) := by
      by_cases hi : i = 0
      · subst i; exact .vac
      have h : model.X (i,0) model.v = e i := by funext k; simp [model, e]
      rw [← h]
      exact .act (i,0) (by change 0 < (i.val : ℤ) - 0; fin_cases i <;> simp_all) .vac
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      funext k; fin_cases k <;> simp [e]
    rw [hx]
    exact .add (.add (.smul _ (he 0)) (.smul _ (he 1))) (.smul _ (he 2))

private def sign (i : N) : ℂ := if i = 1 then -1 else 1

private theorem candidate : model.Candidate := by
  refine ⟨by simp [model, form, e], ?_, ?_, ?_, ?_⟩
  · intro x y; simp [model, form]; ring
  · intro x y z; simp [model, form]; ring
  · intro x y c; simp [model, form]; ring
  · rintro ⟨i,j⟩
    refine ⟨(sign i * sign j) • E j i, ?_, ?_⟩
    · have hd : -model.deg (i,j) = model.deg (j,i) := by simp [model]
      have hp : model.odd (i,j) = model.odd (j,i) := Bool.xor_comm _ _
      rw [hd, hp]
      exact Submodule.smul_mem _ _ (unit_mem j i)
    · intro x y
      fin_cases i <;> fin_cases j <;> simp [model, form, sign]

private theorem quotientModel : model.RadicalQuotient := by
  apply quotient_of_nondegenerate model lowest candidate
  intro x hx
  funext i
  have h := hx (e i)
  fin_cases i <;> simpa [model, form, e] using h

private theorem oddPositive :
    model.PositiveOn (model.Generated fun i => 0 < model.deg i ∧ model.odd i = true) := by
  intro x hx hn
  have h1 : x 1 = 0 := by
    clear hn
    induction hx with
    | vac => simp [model, e]
    | add _ _ a b => simp [a,b]
    | smul _ _ a => simp [a]
    | act i hi _ _ =>
      obtain ⟨i,j⟩ := i
      have h : (1 : N) ≠ i := by
        intro he
        subst i
        fin_cases j <;> simp [model, p] at hi
      simp [model, h]
  have hne : x 0 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra! h
    apply hn
    funext k
    fin_cases k <;> simp [h.1,h.2,h1]
  change 0 < (form x x).re
  simp only [form, h1, star_zero, mul_zero, sub_zero, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.add_re, Complex.ofReal_re]
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)

end
end OMA.S_mo_341720_c2

open OMA.S_mo_341720_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341720_c2.main) := by
  intro h
  have hn : e 1 ≠ 0 := by
    intro he
    simpa [e] using congrFun he 1
  have bad := h _ _ model triangular lowest candidate quotientModel oddPositive (e 1) hn
  simp [model, form, e, show (2 : N) ≠ 1 by decide] at bad
  exact (not_lt_of_ge zero_le_one) bad
