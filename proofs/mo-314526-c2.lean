import OMAStatements.S_mo_314526_c2

open MeasureTheory OMA.S_mo_314526_c2

namespace FluctuationProof

variable {P : Measure (ℤ → ℝ)}

private lemma translate (h : Ergodic shift P) (m : ℕ)
    (f : (ℤ → ℝ) → ℝ) (hf : Integrable f P) :
    Integrable (fun x => f (fun j => x (j + m))) P ∧
    (∫ x, f (fun j => x (j + m)) ∂P) = ∫ x, f x ∂P := by
  have e : shift^[m] = fun (x : ℤ → ℝ) j => x (j + m) := by
    induction m with
    | zero => ext; simp
    | succ m ih =>
      rw [Function.iterate_succ, ih]
      ext x j
      simp [Function.comp, shift, add_assoc]
  have mp := h.toMeasurePreserving.iterate m
  rw [e] at mp
  refine ⟨mp.integrable_comp_of_integrable hf, ?_⟩
  have t := integral_map mp.measurable.aemeasurable (f := f)
    (by rw [mp.map_eq]; exact hf.aestronglyMeasurable)
  rw [mp.map_eq] at t
  exact t.symm

private lemma sumEq {n : ℕ} {f : Fin n → (ℤ → ℝ) → ℝ} {b : Fin n → ℝ}
    (h : ∀ i, Integrable (f i) P ∧ (∫ x, f i x ∂P) = b i) :
    Integrable (fun x => ∑ i, f i x) P ∧ (∫ x, ∑ i, f i x ∂P) = ∑ i, b i := by
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) P := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun i _ => (h i).2)⟩

private lemma sumLe {n : ℕ} {f : Fin n → (ℤ → ℝ) → ℝ} {b : Fin n → ℝ}
    (h : ∀ i, Integrable (f i) P ∧ (∫ x, f i x ∂P) ≤ b i) :
    Integrable (fun x => ∑ i, f i x) P ∧ (∫ x, ∑ i, f i x ∂P) ≤ ∑ i, b i := by
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) P := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans_le
    (Finset.sum_le_sum fun i _ => (h i).2)⟩

private lemma countPairs (n : ℕ) (K : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      ((if l = k then (if j = i then K else 0) else 0) +
       (if l = j then (if k = i then K else 0) else 0) +
       (if l = i then (if k = j then K else 0) else 0))) = 3 * K * (n : ℝ)^2 := by
  simp [Finset.sum_add_distrib]
  ring

end FluctuationProof

open FluctuationProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_314526_c2.main := by
  intro P inst h _ v K hv hK h₂ h₄
  have moments (n : ℕ) (hn : 0 < n) :
      (Integrable (fun x => fluct P n x ^ 2) P ∧
       (∫ x, fluct P n x ^ 2 ∂P) = v) ∧
      (Integrable (fun x => fluct P n x ^ 4) P ∧
       (∫ x, fluct P n x ^ 4 ∂P) ≤ 3*K) := by
    let Z := fun i : Fin n => centered P ((i.val : ℤ) + 1)
    have two (i j : Fin n) : Integrable (fun x => Z i x * Z j x) P ∧
        (∫ x, Z i x * Z j x ∂P) = if j = i then v else 0 := by
      obtain ⟨a,b⟩ := h₂ (j.val + 1 - (i.val : ℤ))
      have t := translate h i.val _ a
      rw [b] at t
      have e : (j.val : ℤ) + 1 - i.val = 1 ↔ j = i := by omega
      simpa only [Z, centered, sub_add_cancel, add_comm (1 : ℤ), e] using t
    have four (i j k l : Fin n) :
        Integrable (fun x => Z i x * Z j x * Z k x * Z l x) P ∧
        (∫ x, Z i x * Z j x * Z k x * Z l x ∂P) ≤
          (if l = k then (if j = i then K else 0) else 0) +
          (if l = j then (if k = i then K else 0) else 0) +
          (if l = i then (if k = j then K else 0) else 0) := by
      let d := fun j : Fin n => (j.val : ℤ) + 1 - i.val
      obtain ⟨a,b⟩ := h₄ (d j) (d k) (d l)
      obtain ⟨u,w⟩ := translate h i.val _ a
      have e (s : Fin n) : d s = 1 ↔ s = i := by unfold d; omega
      have ee (s t : Fin n) : d s = d t ↔ s = t := by unfold d; omega
      have ed (s : Fin n) : d s + i.val = (s.val : ℤ) + 1 := sub_add_cancel _ _
      simp only [e, ee, ite_and] at b
      simpa only [Z, centered, ed, add_comm (1 : ℤ)] using And.intro u (w.trans_le b)
    have t := sumEq fun i => sumEq (two i)
    have q := sumLe fun i => sumLe fun j => sumLe fun k => sumLe (four i j k)
    rw [countPairs] at q
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    have hn' : 0 < (n : ℝ) := by positivity
    have s : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
    have s' : Real.sqrt n ^ 4 = (n : ℝ)^2 := by rw [show 4 = 2*2 by rfl, pow_mul, s]
    constructor
    · simp only [fluct, div_pow, s]
      simp only [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      unfold Z at t
      exact ⟨t.1.div_const _, by rw [integral_div, t.2]; field_simp⟩
    · have expand (f : Fin n → ℝ) : (∑ i, f i)^4 =
          ∑ i, ∑ j, ∑ k, ∑ l, f i * f j * f k * f l := by
        rw [show (∑ i, f i)^4 = (∑ i, f i)*(∑ i, f i)*(∑ i, f i)*(∑ i, f i) by ring]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [mul_left_comm, mul_comm]
      simp only [fluct, div_pow, s']
      simp only [expand]
      unfold Z at q
      exact ⟨q.1.div_const _, by rw [integral_div]; exact (div_le_iff₀ (by positivity)).2 q.2⟩
  have event (n : ℕ) (r : ℝ) : MeasurableSet {x | r ≤ |fluct P n x|} := by
    apply measurableSet_le measurable_const
    unfold fluct centered
    fun_prop
  constructor
  · intro ε hε
    refine ⟨Real.sqrt (v/ε), by positivity, ?_⟩
    intro n hn
    obtain ⟨hi,he⟩ := (moments n hn).1
    let A := {x | Real.sqrt (v/ε) ≤ |fluct P n x|}
    have ha : MeasurableSet A := event _ _
    have cmp : ∀ x, A.indicator (fun _ => v/ε) x ≤ fluct P n x ^ 2 := by
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (v/ε) ≤
          |fluct P n x| from hx) 2
        rwa [Real.sq_sqrt (by positivity), sq_abs] at ht
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg _
    have t := integral_mono ((integrable_const _).indicator ha) hi cmp
    rw [integral_indicator_const _ ha, smul_eq_mul, he] at t
    change P.real A ≤ ε
    exact le_of_mul_le_mul_right (by convert t using 1; field_simp) (show 0 < v/ε by positivity)
  · let D := 3*K
    have hd : 0 < D := by unfold D; positivity
    refine ⟨Real.sqrt (v/4), 2*D*v^2/(4*D^2), by positivity, by positivity, ?_⟩
    intro n hn
    obtain ⟨⟨hi,he⟩,⟨hj,hb⟩⟩ := moments n hn
    let A := {x | Real.sqrt (v/4) ≤ |fluct P n x|}
    have ha : MeasurableSet A := event _ _
    have cmp : ∀ x, 4*D*v * fluct P n x ^ 2 ≤
        D*v^2 + v^2 * fluct P n x ^ 4 + A.indicator (fun _ => 4*D^2) x := by
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        nlinarith only [sq_nonneg (v * fluct P n x ^ 2 - 2*D),
          mul_nonneg hd.le (sq_nonneg v)]
      · rw [Set.indicator_of_notMem hx]
        have lt : |fluct P n x| < Real.sqrt (v/4) := lt_of_not_ge hx
        have ht := pow_le_pow_left₀ (abs_nonneg _) lt.le 2
        rw [sq_abs, Real.sq_sqrt (by positivity)] at ht
        nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*D*v by positivity),
          show 0 ≤ v^2 * fluct P n x ^ 4 by positivity]
    have h1 := integrable_const (μ := P) (D*v^2)
    have h2 := hj.const_mul (v^2)
    have h3 := (integrable_const (μ := P) (4*D^2)).indicator ha
    have t := integral_mono (hi.const_mul (4*D*v)) ((h1.add h2).add h3) cmp
    simp only [Pi.add_apply] at t
    rw [integral_add (f := fun x => D*v^2 + v^2 * fluct P n x ^ 4) (h1.add h2) h3, integral_add h1 h2, integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      he, integral_indicator_const _ ha, smul_eq_mul] at t
    change _ ≤ D at hb
    change _ ≤ P.real A
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [t, mul_le_mul_of_nonneg_left hb (sq_nonneg v)]
