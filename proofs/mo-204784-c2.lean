import OMAStatements.S_mo_204784_c2

open OMA.S_mo_204784_c2 MvPolynomial
open scoped ComplexConjugate

noncomputable section
namespace SegreExample

abbrev V := Point 4
abbrev P := Poly 4

def cone : Set V := {p | p 0 * p 3 = p 1 * p 2}
def plane : Set V := {p | p 2 = 0 ∧ p 3 = 0}

def D : P := X 0 * X 3 - X 1 * X 2

lemma det_zero (p : V) : eval p D = 0 ↔ p ∈ cone := by
  simp [D, cone, sub_eq_zero]

def param (u : Fin 4 → P) (v : V) : V := fun i => eval v (u i)

lemma prime_image (S : Set V) (u : Fin 4 → P) (hu : Set.range (param u) = S)
    (f g : P) (h : ∀ p ∈ S, eval p (f * g) = 0) :
    (∀ p ∈ S, eval p f = 0) ∨ (∀ p ∈ S, eval p g = 0) := by
  have e (k : P) : (∀ p ∈ S, eval p k = 0) ↔ eval₂Hom C u k = 0 := by
    have a (v : V) : eval (param u v) k = eval v (eval₂Hom C u k) := by
      induction k using MvPolynomial.induction_on with
      | C => simp
      | add _ _ i j => simp [i,j]
      | mul_X _ _ i => simp [i, param]
    rw [← hu]
    constructor
    · intro hk
      apply MvPolynomial.funext
      intro v
      rw [← a, map_zero]
      exact hk _ ⟨v, rfl⟩
    · rintro hk _ ⟨v,rfl⟩
      rw [a, hk, map_zero]
  rw [e, e]
  simpa only [map_mul, mul_eq_zero] using (e _).mp h

lemma factorize (p : V) (h : p ∈ cone) :
    ∃ a b c d : ℂ, a*c = p 0 ∧ a*d = p 1 ∧ b*c = p 2 ∧ b*d = p 3 := by
  change p 0 * p 3 = p 1 * p 2 at h
  by_cases h₀ : p 0 = 0
  · by_cases h₁ : p 1 = 0
    · exact ⟨0,1,p 2,p 3, by simp [h₀,h₁]⟩
    · have h₂ : p 2 = 0 := (mul_eq_zero.mp (by rw [← h,h₀,zero_mul] : p 1 * p 2 = 0)).resolve_left h₁
      exact ⟨p 1,p 3,0,1,by simp [h₀,h₂]⟩
  refine ⟨1,p 2 / p 0,p 0,p 1,one_mul _,one_mul _,div_mul_cancel₀ _ h₀,?_⟩
  field_simp
  linear_combination -h

lemma cone_var : Variety cone := by
  refine ⟨⟨0, by simp [cone]⟩, fun q h => ⟨D,fun p => (det_zero p).mpr,
    mt (det_zero q).mp h⟩, ?_⟩
  apply prime_image cone ![X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3]
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    simp [cone,param]
    ring
  · intro hp
    obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄⟩ := factorize p hp
    refine ⟨![a,b,c,d],?_⟩
    funext i
    fin_cases i <;> simp [param,h₁,h₂,h₃,h₄]

lemma plane_var : Variety plane := by
  refine ⟨⟨0, by simp [plane]⟩, ?_, ?_⟩
  · intro q h
    by_cases h₂ : q 2 = 0
    · refine ⟨X 3, fun p hp => by simpa using hp.2, ?_⟩
      simpa using (show q 3 ≠ 0 from fun e => h ⟨h₂,e⟩)
    · exact ⟨X 2, fun p hp => by simpa using hp.1, by simpa using h₂⟩
  · apply prime_image plane ![X 0, X 1, 0, 0]
    ext p
    constructor
    · rintro ⟨v,rfl⟩
      simp [plane,param]
    · intro hp
      refine ⟨p,?_⟩
      funext i
      fin_cases i <;> simp [param,hp.1,hp.2]

lemma spans : Submodule.span ℂ cone = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℂ (Fin 4)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  fin_cases i <;> simp [cone]

def bad (a b : ℂ) : V := ![2*a,2*b,-conj b,conj a]
def foot (a b : ℂ) : V := ![2*a,2*b,0,0]

lemma metric (a b x y z w : ℂ) (h : x*w = y*z) :
    Complex.normSq (2*a-x) + Complex.normSq (2*b-y) +
    Complex.normSq (-conj b-z) + Complex.normSq (conj a-w) =
    Complex.normSq (-conj b) + Complex.normSq (conj a) +
    (Complex.normSq (2*a-x) + Complex.normSq (2*b-y) +
      Complex.normSq z + Complex.normSq w +
      Complex.normSq (2*b-y+conj z) + Complex.normSq (2*a-x-conj w)) / 2 := by
  have hr := congrArg Complex.re h
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im] at *
  norm_num
  linear_combination -hr

lemma closest (a b : ℂ) (r : V) (h : r ∈ cone) :
    distSq (bad a b) (foot a b) ≤ distSq (bad a b) r := by
  simp [distSq,bad,foot,Fin.sum_univ_succ, ← add_assoc]
  rw [metric a b _ _ _ _ h]
  rw [Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_conj]
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by norm_num)
  repeat' first | exact Complex.normSq_nonneg _ | apply add_nonneg

lemma extend_real (p : Polynomial ℂ) (h : ∀ t : ℝ, p.eval (t : ℂ) = 0) :
    p.eval Complex.I = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  exfalso
  apply Set.infinite_range_of_injective Complex.ofReal_injective
  apply (p.roots.toFinset.finite_toSet).subset
  rintro _ ⟨t,rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h t

lemma extend_line (f : P) (u v : V)
    (h : ∀ t : ℝ, eval (fun i => u i + (t : ℂ) * v i) f = 0) :
    eval (fun i => u i + Complex.I * v i) f = 0 := by
  let L : Fin 4 → Polynomial ℂ := fun i =>
    Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
  have e (t : ℂ) : eval (fun i => u i + t * v i) f =
      Polynomial.eval t (eval₂Hom Polynomial.C L f) := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C => simp
    | add _ _ i j => simp [i,j]
    | mul_X _ _ i => simp only [map_mul, eval_X, eval₂Hom_X', Polynomial.eval_mul, i,
        L, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  rw [e]
  exact extend_real _ (fun t => by rw [← e]; exact h t)

-- 反例族是实线性空间，其复线性张成空间为整个环境空间。
lemma dense_bad (f : P) (h : ∀ a b, eval (bad a b) f = 0) : f = 0 := by
  apply MvPolynomial.funext
  intro p
  rw [map_zero]
  let a := p 0 / 4 + conj (p 3) / 2
  let b := p 1 / 4 - conj (p 2) / 2
  let c := -Complex.I * (p 0 / 4 - conj (p 3) / 2)
  let d := -Complex.I * (p 1 / 4 + conj (p 2) / 2)
  have he : p = fun i => bad a b i + Complex.I * bad c d i := by
    funext i
    fin_cases i <;> simp [bad,a,b,c,d,map_ofNat] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [he]
  apply extend_line
  intro t
  have ht : (fun i => bad a b i + (t : ℂ) * bad c d i) =
      bad (a + t*c) (b + t*d) := by
    funext i
    fin_cases i <;> simp [bad] <;> ring
  rw [ht]
  exact h _ _

lemma proper_plane : plane ⊂ cone := by
  constructor
  · intro p hp
    simp [cone,hp.1,hp.2]
  · intro h
    have e := h (show ![0,0,1,0] ∈ cone by simp [cone])
    simp [plane] at e

lemma det_ne : D ≠ 0 := by
  intro h
  have e := (det_zero ![1,0,0,1]).mp (by rw [h,map_zero])
  simp [cone] at e

end SegreExample
open SegreExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204784_c2.main) := by
  intro claim
  have hs (c : ℂ) (p : V) (hp : p ∈ cone) : c • p ∈ cone := by
    change p 0 * p 3 = p 1 * p 2 at hp
    simp only [cone,Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul]
    linear_combination c^2 * hp
  obtain ⟨f,hf,h⟩ := claim 4 (by decide) cone plane cone_var hs spans plane_var proper_plane
  apply mul_ne_zero hf det_ne
  apply dense_bad
  intro a b
  rw [map_mul]
  by_cases hx : bad a b ∈ cone
  · rw [(det_zero _).mpr hx,mul_zero]
  · have hz : foot a b ∈ plane := by simp [foot,plane]
    have he : eval (bad a b) f = 0 := by
      by_contra hn
      exact h _ hx hn _ (proper_plane.1 hz) (closest a b) hz
    rw [he,zero_mul]
