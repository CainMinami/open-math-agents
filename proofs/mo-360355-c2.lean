import OMAStatements.S_mo_360355_c2
import Mathlib

namespace CritC2
open MvPolynomial OMA.S_mo_360355_c2

variable {n : ℕ}

noncomputable def jac (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℂ) :=
  Matrix.of fun i j => pderiv j (F i)

lemma jac_hom (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) : (jac F).det.IsHomogeneous ((n + 1) * (d - 1)) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h : (∏ i, jac F (σ i) i).IsHomogeneous ((n + 1) * (d - 1)) := by
    have := IsHomogeneous.prod (Finset.univ) (fun i => jac F (σ i) i) (fun _ => d - 1)
      (fun i _ => (hF (σ i)).pderiv)
    simpa using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · rw [h1]; simpa using h
  · rw [h1]; simpa using h.neg

lemma eval_det (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ) :
    eval v (jac F).det = ((jac F).map (eval v)).det := by
  rw [RingHom.map_det]; rfl

lemma dlift_eq (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (v w : Fin (n + 1) → ℂ) :
    dlift F v w = ((jac F).map (eval v)).mulVec w := by
  ext i
  simp [dlift, jac, Matrix.mulVec, dotProduct]

lemma euler (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ)
    (hF : ∀ i, (F i).IsHomogeneous d) (v : Fin (n + 1) → ℂ) :
    dlift F v v = (d : ℂ) • lift F v := by
  ext i
  have h := congrArg (eval v) (hF i).sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul] at h
  simp only [dlift, lift, Pi.smul_apply, smul_eq_mul]
  rw [nsmul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma crit_iff (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ) (hd : 2 ≤ d)
    (hF : ∀ i, (F i).IsHomogeneous d) (h0 : ∀ v, v ≠ 0 → lift F v ≠ 0)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) : IsCritical F v ↔ eval v (jac F).det = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [eval_det, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hc
    refine ⟨w - (c / d) • v, ?_, ?_⟩
    · intro h
      exact hw (Submodule.mem_span_singleton.2 ⟨c / d, (sub_eq_zero.1 h).symm⟩)
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← dlift_eq, ← dlift_eq, euler F d hF, ← hc,
        smul_smul, div_mul_cancel₀ _ hd0, sub_self]
  · rintro ⟨w, hw, hz⟩
    refine ⟨w, ?_, ?_⟩
    · intro h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
      rw [Matrix.mulVec_smul, ← dlift_eq, euler F d hF] at hz
      have hc : c ≠ 0 := by rintro rfl; simp at hw
      simp [hc, hd0] at hz
      exact h0 v hv hz
    · rw [dlift_eq, hz]; exact Submodule.zero_mem _

lemma eval_hom (D : MvPolynomial (Fin (n + 1)) ℂ) (N : ℕ) (hD : D.IsHomogeneous N) (s : ℂ)
    (x : Fin (n + 1) → ℂ) : eval (fun i => s * x i) D = s ^ N * eval x D := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hN : ∑ i, e i = N := by
    rw [hD.degree_eq_sum_deg_support he]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hN]
  ring

/-- A form of positive degree has a zero on every projective line. -/
lemma line_zero (D : MvPolynomial (Fin (n + 1)) ℂ) (N : ℕ) (hN : N ≠ 0) (hD : D.IsHomogeneous N)
    (a b : Fin (n + 1) → ℂ) (hb : eval b D ≠ 0) : ∃ t : ℂ, eval (a + t • b) D = 0 := by
  let q : Polynomial ℂ := aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) D
  have hq : ∀ t : ℂ, q.eval t = eval (a + t • b) D := by
    intro t
    have h1 : (Polynomial.aeval t q : ℂ) =
        aeval (fun i => Polynomial.aeval t (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))) D := by
      rw [← comp_aeval_apply]
    rw [Polynomial.coe_aeval_eq_eval] at h1
    rw [h1, MvPolynomial.aeval_eq_eval]
    congr 2
    ext i
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.coe_aeval_eq_eval]
  by_cases hdeg : q.degree = 0
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, q = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero hdeg⟩
    have h2 : ∀ s : ℂ, s ≠ 0 → eval (s • a + b) D = s ^ N * c := by
      intro s hs
      have h3 := hq s⁻¹
      rw [hc, Polynomial.eval_C] at h3
      have h4 : s • a + b = fun i => s * (a + s⁻¹ • b) i := by
        ext i; simp [mul_add, hs]
      rw [h4, eval_hom D N hD, h3]
    have hcont : Continuous fun s : ℂ => eval (s • a + b) D :=
      (MvPolynomial.continuous_eval D).comp (by fun_prop)
    have hcont2 : Continuous fun s : ℂ => s ^ N * c := by fun_prop
    have h5 := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont hcont2
      (fun s hs => h2 s hs)
    have h6 := congrFun h5 0
    simp [hN] at h6
    exact hb h6
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q hdeg
    exact ⟨t, by rw [← hq]; exact ht⟩

end CritC2

open MvPolynomial OMA.S_mo_360355_c2 CritC2 in
theorem OMA.solution : type_of% @OMA.S_mo_360355_c2.main := by
  intro n d hn hd F hF h0
  have hline : ∀ a b : Fin (n + 1) → ℂ, LinearIndependent ℂ ![a, b] →
      ∃ v ∈ Submodule.span ℂ {a, b}, v ≠ 0 ∧ IsCritical F v := by
    intro a b hab
    have hb0 : b ≠ 0 := by simpa using hab.ne_zero 1
    by_cases hb : eval b (jac F).det = 0
    · exact ⟨b, Submodule.subset_span (by simp), hb0, (crit_iff F d hd hF h0 b hb0).2 hb⟩
    · obtain ⟨t, ht⟩ := line_zero (jac F).det ((n + 1) * (d - 1))
        (Nat.mul_ne_zero (by omega) (by omega)) (jac_hom F d hF) a b hb
      have hv : a + t • b ≠ 0 := by
        intro h
        have := (LinearIndependent.pair_iff.1 hab) 1 t (by simpa using h)
        simp at this
      refine ⟨a + t • b, ?_, hv, (crit_iff F d hd hF h0 _ hv).2 ht⟩
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  refine ⟨⟨(jac F).det, jac_hom F d hF, crit_iff F d hd hF h0⟩, hline, ?_⟩
  have hli : LinearIndependent ℂ ![(Pi.single 0 1 : Fin (n + 1) → ℂ), Pi.single (Fin.last n) 1] := by
    have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrFun h 0
    have h2 := congrFun h (Fin.last n)
    simp [hne, hne.symm] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨v, -, h⟩ := hline _ _ hli
  exact ⟨v, h⟩
