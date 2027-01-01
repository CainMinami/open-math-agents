import OMAStatements.S_mo_198156_c2

open Polynomial Complex OMA.S_mo_198156_c2
open scoped ComplexConjugate

namespace CircleProof

private def pt (z : ℂ) : Point 1 := ![z.re, z.im]

private def val (x : Point 1) : ℂ := (x 0 : ℂ) + x 1 * I

private lemma left (z : ℂ) : val (pt z) = z := Complex.re_add_im z

private lemma val_inj : Function.Injective val := by
  intro x y h
  funext i
  fin_cases i
  · simpa [val] using congrArg Complex.re h
  · simpa [val] using congrArg Complex.im h

private lemma unit_iff (x : Point 1) : x ∈ sphere 1 ↔ ‖val x‖ = 1 := by
  have h : ‖val x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [val, pow_two]
  change (∑ j, x j ^ 2) = 1 ↔ _
  rw [Fin.sum_univ_two, ← h]
  constructor
  · intro e
    nlinarith [norm_nonneg (val x)]
  · intro e
    rw [e, one_pow]

private def Rep (f : ℂ → ℂ) : Prop :=
  ∃ k : ℕ, ∃ p : ℂ[X], ∀ z : ℂ, ‖z‖ = 1 → p.eval z = z ^ k * f z

private lemma constRep (c : ℂ) : Rep (fun _ => c) :=
  ⟨0, C c, by intros; simp⟩

private lemma sumRep {f g : ℂ → ℂ} (hf : Rep f) (hg : Rep g) :
    Rep (fun z => f z + g z) := by
  obtain ⟨k,p,hp⟩ := hf
  obtain ⟨l,q,hq⟩ := hg
  refine ⟨k+l, p * X^l + q * X^k, ?_⟩
  intro z hz
  rw [eval_add, eval_mul, eval_mul, hp z hz, hq z hz, eval_pow, eval_pow, eval_X, pow_add]
  ring

private lemma prodRep {f g : ℂ → ℂ} (hf : Rep f) (hg : Rep g) :
    Rep (fun z => f z * g z) := by
  obtain ⟨k,p,hp⟩ := hf
  obtain ⟨l,q,hq⟩ := hg
  refine ⟨k+l, p*q, ?_⟩
  intro z hz
  rw [eval_mul, hp z hz, hq z hz, pow_add]
  ring

private lemma coordRep (j : Fin (1+1)) : Rep (fun z => (pt z j : ℂ)) := by
  have a : Rep (fun z => z) := ⟨0, X, by intros; simp⟩
  have b : Rep (fun z => conj z) := by
    refine ⟨1, 1, ?_⟩
    intro z hz
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  fin_cases j
  · convert prodRep (sumRep a b) (constRep (1/2)) using 1
    funext z
    change (z.re : ℂ) = (z + conj z) * (1/2)
    rw [Complex.add_conj]
    push_cast
    ring
  · convert prodRep (sumRep a (prodRep (constRep (-1)) b)) (constRep (1/(2*I))) using 1
    funext z
    change (z.im : ℂ) = (z + -1 * conj z) * (1/(2*I))
    rw [neg_one_mul, ← sub_eq_add_neg, Complex.sub_conj]
    push_cast
    field_simp

private lemma polyRep (p : MvPolynomial (Fin (1+1)) ℝ) :
    Rep (fun z => (MvPolynomial.eval (pt z) p : ℂ)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact constRep (c : ℂ)
  | add p q a b => simp only [map_add, Complex.ofReal_add]; exact sumRep a b
  | mul_X p j a => simp only [map_mul, Complex.ofReal_mul, MvPolynomial.eval_X]; exact prodRep a (coordRep j)

private lemma many : {z : ℂ | ‖z‖ = 1}.Infinite := by
  intro h
  apply (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num))
  apply (h.image Complex.re).subset
  intro t ht
  obtain ⟨hl,hu⟩ := ht
  refine ⟨⟨t, Real.sqrt (1-t^2)⟩, ?_, rfl⟩
  change ‖(⟨t, Real.sqrt (1-t^2)⟩ : ℂ)‖ = 1
  rw [← left (⟨t, Real.sqrt (1-t^2)⟩ : ℂ), ← unit_iff]
  change (∑ j, pt _ j ^ 2) = 1
  rw [Fin.sum_univ_two]
  change t^2 + Real.sqrt (1-t^2) ^ 2 = 1
  rw [Real.sq_sqrt (by nlinarith)]
  ring

private lemma monomial {f : ℂ → ℂ} (a : Rep f) (b : Rep (fun z => conj (f z)))
    (hf : ∀ z, ‖z‖ = 1 → ‖f z‖ = 1) (h1 : f 1 = 1) :
    ∃ k i : ℕ, ∀ z : ℂ, ‖z‖ = 1 → z ^ k * f z = z ^ i := by
  obtain ⟨k,p,hp⟩ := a
  obtain ⟨l,q,hq⟩ := b
  have e : p*q = X^(k+l) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply many.mono
    intro z hz
    change (p*q).eval z = _
    rw [eval_mul, hp z hz, hq z hz, eval_pow, eval_X, pow_add]
    have u : f z * conj (f z) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf z hz]
      simp
    calc
      _ = z^k * z^l * (f z * conj (f z)) := by ring
      _ = _ := by rw [u, mul_one]
  obtain ⟨i, _, h⟩ := (dvd_prime_pow Polynomial.prime_X (k+l)).mp
    (show p ∣ X^(k+l) from ⟨q,e.symm⟩)
  obtain ⟨u,hu⟩ := h.symm
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hc] at hu
  have he := hp 1 (norm_one)
  rw [← hu, eval_mul, eval_pow, eval_X, eval_C, h1, one_pow, one_pow, one_mul, one_mul] at he
  refine ⟨k,i,fun z hz => ?_⟩
  rw [← hp z hz, ← hu, eval_mul, eval_pow, eval_X, eval_C, he, mul_one]

private lemma forced (F : PolyMap 1) (h : Set.MapsTo (applyMap F) (sphere 1) (sphere 1))
    (a : applyMap F (pt 1) = pt 1) (b : applyMap F (pt I) = pt I) :
    applyMap F (pt (-I)) = pt (-I) := by
  let f := fun z => val (applyMap F (pt z))
  have r : Rep f := sumRep (polyRep (F 0)) (prodRep (polyRep (F 1)) (constRep I))
  have s : Rep (fun z => conj (f z)) := by
    simp only [f, val, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    exact sumRep (polyRep (F 0)) (prodRep (polyRep (F 1)) (constRep (-I)))
  have hf : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ = 1 := by
    intro z hz
    apply (unit_iff _).mp
    apply h
    rwa [unit_iff, left]
  obtain ⟨k,i,e⟩ := monomial r s hf (by simp [f, a, left])
  have ei := e I Complex.norm_I
  rw [show f I = I by simp [f, b, left]] at ei
  have en := congrArg (starRingEnd ℂ) ei
  simp only [map_mul, map_pow, Complex.conj_I] at en
  apply val_inj
  rw [left]
  change f (-I) = -I
  apply mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero))
  exact (e (-I) (by simp)).trans en.symm

end CircleProof

open CircleProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198156_c2.main) := by
  classical
  intro h
  let s : Finset (Point 1) := {pt 1, pt I}
  have ha : pt 1 ∈ sphere 1 := by simp [unit_iff, left]
  have hb : pt I ∈ sphere 1 := by simp [unit_iff, left]
  have hc : pt (-I) ∈ sphere 1 := by simp [unit_iff, left]
  have sub : (↑s : Set (Point 1)) ⊆ sphere 1 := by
    intro x hx
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨F, ⟨hm, _, fix⟩, _⟩ := h 1 s.card (by decide) s rfl sub
  have bad := (fix _ hc).mp (forced F hm ((fix _ ha).mpr (by simp [s]))
    ((fix _ hb).mpr (by simp [s])))
  simp only [s, Finset.mem_insert, Finset.mem_singleton] at bad
  rcases bad with e | e <;> have u := congrFun e 1 <;> norm_num [pt] at u

