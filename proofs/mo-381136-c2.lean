import OMAStatements.S_mo_381136_c2

open OMA.S_mo_381136_c2
open scoped ContDiff
open Filter Topology

private theorem graph_diff {n : ℕ} {u : Space n → ℝ} {x : Space n}
    (h : DifferentiableAt ℝ u x) (a : Space n) :
    tangent (graph u) x a = (a, fderiv ℝ u x a) := by
  exact DFunLike.congr_fun ((hasFDerivAt_id x).prodMk h.hasFDerivAt).fderiv a

theorem OMA.solution : type_of% @OMA.S_mo_381136_c2.main := by
  intro n hn U V g u hU hV hg sym pos hu hbase hgraph x hx q hq
  let p := graph u x
  let N : Space n × ℝ := (-q,1)
  have hp : p ∈ V := hgraph hx
  have hxu := hu.contDiffAt (hU.mem_nhds hx)
  have ht := graph_diff (hxu.differentiableAt (by simp))
  have hN : ambient g p N N = 1 + g p q q := by simp [ambient,N,add_comm]
  have h1 : firstForm g (graph u) x =
      fun a b => g p a b + fderiv ℝ u x a * fderiv ℝ u x b := by
    funext a b
    rw [firstForm, ht, ht]
    rfl
  refine ⟨?_, ?_, ?_, h1, ?_⟩
  · intro a b h
    rw [ht, ht] at h
    exact congrArg Prod.fst h
  · intro a
    rw [ht]
    simp [ambient, sym _ hp a q, hq, p]
  · rw [hN]
    by_cases h : q = 0
    · simp [h]
    · exact add_pos zero_lt_one (pos p hp q h)
  · suffices hs : secondForm g (graph u) x N =
        fun a b => (fderiv ℝ (fun y => fderiv ℝ u y b) x a - horizontal g p a b q -
          (vertical g p a b + fderiv ℝ u x a * vertical g p b q +
            fderiv ℝ u x b * vertical g p a q) / 2) / Real.sqrt (1 + g p q q) by
      exact ⟨hs, congrArg₂ traceForm h1 hs⟩
    funext a b
    have he : (fun y => tangent (graph u) y b) =ᶠ[𝓝 x]
        fun y => (b, fderiv ℝ u y b) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact graph_diff ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) b
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ u y b) x := by
      exact (hxu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        |>.clm_apply (differentiableAt_const b)
    have hacc : fderiv ℝ (fun y => tangent (graph u) y b) x a =
        (0, fderiv ℝ (fun y => fderiv ℝ u y b) x a) := by
      rw [he.fderiv_eq]
      exact DFunLike.congr_fun ((hasFDerivAt_const (𝕜 := ℝ) b x).prodMk hd.hasFDerivAt).fderiv a
    have split (f : Space n × ℝ → ℝ) (v : Space n) (t : ℝ) :
        fderiv ℝ f p (v,t) = fderiv ℝ f p (v,0) + t * fderiv ℝ f p (0,1) := by
      have e : (v,t) = (v,(0 : ℝ)) + t • ((0 : Space n), (1 : ℝ)) := by
        ext <;> simp
      rw [e, map_add, map_smul, smul_eq_mul]
    rw [secondForm, hacc, ht, ht, hN]
    unfold christoffel
    change (ambient g p _ N + (fderiv ℝ _ p _ + fderiv ℝ _ p _ -
      fderiv ℝ _ p N) / 2) / _ = _
    have shift (f : Space n × ℝ → ℝ) (c : ℝ) :
        fderiv ℝ (fun y => f y + c) p = fderiv ℝ f p := by simp
    simp only [ambient, N, map_zero, zero_apply,
      mul_one, map_neg, shift, fderiv_fun_neg,
      neg_apply, horizontal, vertical]
    rw [split _ a, split _ b, split _ (-q)]
    have en : (-q, (0 : ℝ)) = -(q, (0 : ℝ)) := by simp
    rw [en, map_neg]
    ring
