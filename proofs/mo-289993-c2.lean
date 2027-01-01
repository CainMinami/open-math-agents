import OMAStatements.S_mo_289993_c2

open OMA.S_mo_289993_c2
open scoped ContDiff Topology
namespace MorseBoxProof

variable {n : ℕ} (μ M : ℝ)

noncomputable def cubic (x : Space n) : ℝ :=
  μ / 2 * (∑ i, (x i)^2) - M / 6 * (∑ i, x i)^3

lemma along (c : ℝ → Space n) (v : Space n) (t : ℝ)
    (hc : ∀ i, HasDerivAt (fun s => c s i) (v i) t) :
    HasDerivAt (fun s => cubic μ M (c s))
      (μ * (∑ i, c t i * v i) - M / 2 * (∑ i, c t i)^2 * ∑ i, v i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hc i).fun_pow 2)
  have j := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hc i)
  convert (h.const_mul (μ / 2)).fun_sub ((j.fun_pow 3).const_mul (M / 6)) using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, ← Finset.mul_sum]
  ring

lemma lines (x v : Space n) :
    iteratedDeriv 2 (fun t : ℝ => cubic μ M (x + t • v)) =
      fun t => μ * (∑ i, (v i)^2) - M * (∑ i, (x + t • v) i) * (∑ i, v i)^2 := by
  have hc (t : ℝ) (i : Fin n) :
      HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) t := by
    simpa using (((hasDerivAt_id' t).mul_const (v i)).const_add (x i))
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ => cubic μ M (x + t • v)) = _ from
      funext (fun t => (along μ M (fun s => x + s • v) v t (hc t)).deriv)]
  funext t
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hc t i).mul_const (v i))
  have j := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hc t i)
  rw [((h.const_mul μ).fun_sub (((j.fun_pow 2).const_mul (M / 2)).mul_const
    (∑ i, v i))).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, ← sq]
  ring

lemma valid (ε : ℝ) (hM : 0 < M) : phase (n := n) μ M ε (cubic μ M) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cubic
    fun_prop
  · intro v
    constructor
    · have h := along μ M (fun s => s • v) v 0 (fun i => by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (v i))
      simpa using h.deriv
    · simpa using congrFun (lines μ M (0 : Space n) v) 0
  · intro x _ v
    rw [iteratedDeriv_succ, lines]
    have j := HasDerivAt.fun_sum (u := Finset.univ) (A := fun i (s : ℝ) => (x + s • v) i)
      (A' := v) (x := 0) (fun i _ => by
        simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)))
    rw [(((j.const_mul M).mul_const ((∑ i, v i)^2)).const_sub
      (μ * ∑ i, (v i)^2)).deriv]
    rw [abs_neg, mul_assoc, ← pow_succ', abs_mul, abs_pow, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs v Finset.univ) _) hM.le

lemma unique (ε r : ℝ) (hr : μ * r = M / 2 * ((n : ℝ) * r)^2)
    (hb : (fun _ : Fin n => r) ∈ box ε)
    (he : hasMorseBox (n := n) ε (cubic μ M)) :
    (fun _ : Fin n => r) = 0 := by
  obtain ⟨e, k, hs, hz, _, hd, hf⟩ := he
  let p : Space n := fun _ => r
  have hp : p ∈ e.source := hs hb
  let y := e p
  have hy : y ∈ e.target := e.map_source hp
  have hi : e.symm y = p := e.left_inv hp
  suffices h : y = 0 by
    have hzmem : (0 : Space n) ∈ e.source := hs (by
      intro i
      simpa using lt_of_le_of_lt (abs_nonneg r) (hb i))
    exact e.injOn hp hzmem (h.trans hz.symm)
  funext i
  let w : Space n := Pi.single i 1
  let l : ℝ → Space n := fun t => y + t • w
  have hl : l 0 = y := by simp [l]
  have dl (j : Fin n) : HasDerivAt (fun t => l t j) (w j) 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℝ)).mul_const (w j)).const_add (y j))
  have ld : DifferentiableAt ℝ l 0 :=
    differentiableAt_pi.mpr fun j => (dl j).differentiableAt
  have hm : l 0 ∈ e.target := hl.symm ▸ hy
  have dc : DifferentiableAt ℝ (fun t => e.symm (l t)) 0 :=
    ((hd.differentiableOn (by simp) _ hm).differentiableAt
      (e.open_target.mem_nhds hm)).comp 0 ld
  let v : Space n := fun j => deriv (fun t => e.symm (l t) j) 0
  have h0 : HasDerivAt (fun t => cubic μ M (e.symm (l t))) 0 0 := by
    have a := along μ M (fun t => e.symm (l t)) v 0
      (fun j => (differentiableAt_pi.mp dc j).hasDerivAt)
    rw [hl, hi] at a
    simpa [p, ← Finset.mul_sum, ← mul_assoc, hr] using a
  let σ : Fin n → ℝ := fun j => if j.val < k.val then -1 else 1
  have hq := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => ((dl j).fun_pow 2).const_mul (σ j))).const_add (cubic μ M (0 : Space n))
  have eq := h0.unique (hq.congr_of_eventuallyEq (f₁ := fun t => cubic μ M (e.symm (l t))) (by
    filter_upwards [ld.continuousAt.eventually (e.open_target.eventually_mem hm)] with t ht
    exact hf _ ht))
  simp only [hl, Nat.cast_ofNat, Nat.reduceSub, pow_one, w, Pi.single_apply,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at eq
  change y i = 0
  unfold σ at eq
  split at eq <;> linarith

end MorseBoxProof

open MorseBoxProof

theorem OMA.solution : type_of% @OMA.S_mo_289993_c2.main := by
  intro n hn μ M ε hμ hM hε hall
  by_contra! h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let r := 2 * μ / (M * (n : ℝ)^2)
  have hr : 0 < r := by unfold r; positivity
  have hrε : r < ε := (div_lt_iff₀ (by positivity : 0 < M * (n : ℝ)^2)).mpr
    (by rwa [mul_comm ε])
  have hrel : μ * r = M / 2 * ((n : ℝ) * r)^2 := by
    unfold r
    field_simp
  have he := hall _ (valid μ M ε hM)
  have hz := unique μ M ε r hrel (fun _ => by simpa [abs_of_pos hr] using hrε) he
  exact hr.ne' (congrFun hz ⟨0, hn⟩)
