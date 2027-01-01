import OMAStatements.S_mo_41896_c2

open OMA.S_mo_41896_c2 Filter Topology
namespace Counterexample

abbrev E := V 2

/- 对每个 0 < c < 1，轨道横坐标固定为 -2c²。起始纵坐标为 -c, 0, c。
虽然输入点共线，三个函数值却仿射无关，图像张成的平面与水平面有唯一交点。
首步的权重随 c 趋于 0 而无界，给出纵坐标 2。此后令隔两项的函数值减半，
于是权重为 (-1, 0, 2)。纵坐标严格递增，横坐标确定 c，故各次赋值相容。 -/
def pt (c y : ℝ) : E := ![-2*c^2, y]

def poly (p : E) : E := ![p 0 + p 1 ^ 3, p 1 + p 1 ^ 2]

def height (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => c
  | 2 => 2
  | n+3 => 2 * height c (n+2) - height c n

noncomputable def val (c : ℝ) : ℕ → E
  | 0 => poly (pt c 0)
  | 1 => poly (pt c c)
  | n+2 => (1/2 : ℝ) • val c n

def run (c : ℝ) : ℕ → E
  | 0 => pt c (-c)
  | n+1 => pt c (height c n)

def Good (c : ℝ) := 0 < c ∧ c < 1

lemma inc {c : ℝ} (hc : Good c) : StrictMono (height c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact show (0 : ℝ) < c from hc.1
    | 1 => exact show c < (2 : ℝ) from hc.2.trans one_lt_two
    | n+2 =>
      rw [height]
      linarith [ih n (by omega), ih (n+1) (by omega)]

noncomputable def fieldAt (p : E) : E := by
  classical
  exact if h : ∃ a : ℝ × ℕ, Good a.1 ∧ 2 ≤ a.2 ∧ pt a.1 (height a.1 a.2) = p
    then val h.choose.1 h.choose.2 else poly p

lemma low {p : E} (hp : p 1 < 2) : fieldAt p = poly p := by
  unfold fieldAt
  split
  · next h =>
      obtain ⟨⟨c,n⟩,hc,hn,rfl⟩ := h
      exact absurd ((inc hc).monotone hn) (not_le.mpr hp)
  · rfl

lemma onRun {c : ℝ} (hc : Good c) (n : ℕ) : fieldAt (run c (n+1)) = val c n := by
  rw [run]
  match n with
  | 0 => exact low (show (0 : ℝ) < 2 by norm_num)
  | 1 => exact low (show c < (2 : ℝ) from hc.2.trans one_lt_two)
  | n+2 =>
    unfold fieldAt
    split
    · next h =>
      obtain ⟨ha,_,he⟩ := h.choose_spec
      have he0 : -2*h.choose.1^2 = -2*c^2 := congrFun he 0
      have eq : h.choose.1 = c := by nlinarith [ha.1, hc.1]
      have he1 : height h.choose.1 h.choose.2 = height c (n+2) := congrFun he 1
      rw [eq] at he1 ⊢
      rw [(inc hc).injective he1]
    · next h => exact (h ⟨(c,n+2),hc,by simp,rfl⟩).elim

def det (a b : E) : ℝ := a 0 * b 1 - a 1 * b 0

lemma independent {c : ℝ} (hc : Good c) (n : ℕ) :
    det (val c n) (val c (n+1)) ≠ 0 := by
  induction n with
  | zero =>
    have := hc.1
    simp [val, poly, pt, det, hc.1.ne', show c+c^2 ≠ 0 by positivity]
  | succ n ih =>
    have e : det (val c (n+1)) (val c (n+2)) = -(1/2) * det (val c n) (val c (n+1)) := by
      rw [show val c (n+2) = (1/2 : ℝ) • val c n by rw [val]]
      simp only [det, Pi.smul_apply, smul_eq_mul]
      ring
    exact e.symm ▸ mul_ne_zero (by norm_num) ih

lemma unique (a b d : E) (hd : det (a-b) (d-b) ≠ 0)
    (r s t : ℝ) (hs : r+s+t = 0) (hv : r • a + s • b + t • d = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  have coord (i : Fin 2) : r*(a i-b i) + t*(d i-b i) = 0 := by
    have h := congrFun hv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    linear_combination h - b i * hs
  have hr : r = 0 := by
    apply (mul_eq_zero.mp (show r * det (a-b) (d-b) = 0 from by
      simp only [det, Pi.sub_apply]
      linear_combination (d 1-b 1)*coord 0 - (d 0-b 0)*coord 1)).resolve_right hd
  have ht : t = 0 := by
    apply (mul_eq_zero.mp (show t * det (a-b) (d-b) = 0 from by
      simp only [det, Pi.sub_apply]
      linear_combination (a 0-b 0)*coord 1 - (a 1-b 1)*coord 0)).resolve_right hd
  exact ⟨hr, by linarith, ht⟩

lemma step (p : Fin 3 → E) (q : E) (r s t : ℝ)
    (hd : det (fieldAt (p 0)-fieldAt (p 1)) (fieldAt (p 2)-fieldAt (p 1)) ≠ 0)
    (hs : r+s+t = 1)
    (hv : r • fieldAt (p 0) + s • fieldAt (p 1) + t • fieldAt (p 2) = 0)
    (hq : q = r • p 0 + s • p 1 + t • p 2) : SecantStep fieldAt p q := by
  refine ⟨![r,s,t], ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; exact hs
  · rw [Fin.sum_univ_three]; exact hv
  · rw [Fin.sum_univ_three]; exact hq
  · intro u hu he
    rw [Fin.sum_univ_three] at hu he
    obtain ⟨h₀,h₁,h₂⟩ := unique _ _ _ hd (u 0-r) (u 1-s) (u 2-t) (by linarith) (by
      simp only [sub_smul]
      have hh := congrArg₂ (· - ·) he hv
      simp only [sub_zero] at hh
      rw [← hh]
      abel)
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
    · exact sub_eq_zero.mp h₂

lemma near : fieldAt =ᶠ[𝓝 (0 : E)] poly := by
  filter_upwards [(continuous_apply (1 : Fin 2) : Continuous (fun p : E => p 1)).continuousAt
    (gt_mem_nhds (show (0 : E) 1 < 2 by norm_num))] with p hp using low hp

lemma smooth : ContDiffAt ℝ 2 fieldAt 0 := by
  have h : ContDiff ℝ 2 poly := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ 2 (fun p : E => p 0 + p 1 ^ 3)
      fun_prop
    · change ContDiff ℝ 2 (fun p : E => p 1 + p 1 ^ 2)
      fun_prop
  exact h.contDiffAt.congr_of_eventuallyEq near

lemma deriv : HasFDerivAt fieldAt (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0 := by
  apply HasFDerivAt.congr_of_eventuallyEq _ near
  change HasFDerivAt (fun p : E => fun i => poly p i)
    (ContinuousLinearMap.pi (fun i : Fin 2 => (ContinuousLinearMap.proj i : E →L[ℝ] ℝ))) 0
  apply (hasFDerivAt_pi (φ := fun i (p : E) => poly p i) (𝕜 := ℝ)).mpr
  intro i
  have h (j : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) j (0 : E)
  fin_cases i
  · simpa [poly] using! (h 0).add ((h 1).pow 3)
  · simpa [poly] using! (h 1).add ((h 1).pow 2)

lemma first {c : ℝ} (hc : Good c) :
    SecantStep fieldAt (fun i : Fin 3 => run c i.val) (run c 3) := by
  have h := hc.1
  have ha : fieldAt (pt c (-c)) = poly (pt c (-c)) := low (show -c < 2 by linarith)
  have hb : fieldAt (pt c 0) = poly (pt c 0) := low (show (0:ℝ) < 2 by norm_num)
  have hd : fieldAt (pt c c) = poly (pt c c) := low (show c < 2 by linarith [hc.2])
  apply step _ _ ((-1-c)/c^2) ((c^2+2)/c^2) ((-1+c)/c^2)
  · change det (fieldAt (pt c (-c)) - fieldAt (pt c 0))
      (fieldAt (pt c c) - fieldAt (pt c 0)) ≠ 0
    rw [ha,hb,hd]
    convert (show -2*c^5 ≠ 0 by exact mul_ne_zero (by norm_num) (by positivity)) using 1
    simp [det, poly, pt]
    ring
  · field_simp
    ring
  · change ((-1-c)/c^2) • fieldAt (pt c (-c)) + ((c^2+2)/c^2) • fieldAt (pt c 0) +
      ((-1+c)/c^2) • fieldAt (pt c c) = 0
    rw [ha,hb,hd]
    funext i
    fin_cases i <;> norm_num [poly, pt] <;> field_simp <;> ring
  · funext i
    fin_cases i <;> norm_num [run, height, pt] <;> field_simp <;> ring

lemma tailStep {c : ℝ} (hc : Good c) (n : ℕ) :
    SecantStep fieldAt (fun i : Fin 3 => run c (n+1+i.val)) (run c (n+1+2+1)) := by
  have hv : val c (n+2) = (1/2 : ℝ) • val c n := by rw [val]
  apply step _ _ (-1) 0 2
  · change det (fieldAt (run c (n+1)) - fieldAt (run c (n+1+1)))
      (fieldAt (run c (n+2+1)) - fieldAt (run c (n+1+1))) ≠ 0
    rw [onRun hc, onRun hc, onRun hc, hv]
    convert mul_ne_zero (show -(1/2 : ℝ) ≠ 0 by norm_num) (independent hc n) using 1
    simp only [det, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · norm_num
  · change (-1 : ℝ) • fieldAt (run c (n+1)) + (0 : ℝ) • fieldAt (run c (n+1+1)) +
      (2 : ℝ) • fieldAt (run c (n+2+1)) = 0
    rw [onRun hc, onRun hc, onRun hc, hv, smul_smul]
    norm_num
  · change pt c (height c (n+3)) = (-1 : ℝ) • pt c (height c n) +
      (0 : ℝ) • pt c (height c (n+1)) + (2 : ℝ) • pt c (height c (n+2))
    rw [height]
    funext i
    fin_cases i <;> simp [pt] <;> ring

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41896_c2.main) := by
  intro claim
  have hz : fieldAt 0 = 0 := by
    rw [near.eq_of_nhds]
    funext i
    fin_cases i <;> simp [poly]
  obtain ⟨δ,hδ,hconv⟩ := claim 2 le_rfl fieldAt 0 (ContinuousLinearEquiv.refl ℝ E)
    smooth hz deriv
  obtain ⟨c,hc,hs⟩ := exists_between (lt_min hδ (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨hd,hh⟩ := lt_min_iff.mp hs
  have good : Good c := ⟨hc,by linarith⟩
  have small (y : ℝ) (hy : |y| < δ) : ‖pt c y - 0‖ < δ := by
    rw [sub_zero, pi_norm_lt_iff hδ]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |-2*c^2| < δ
      rw [abs_lt]
      constructor <;> nlinarith
    · exact hy
  have ht := hconv (run c) (by
    intro i hi
    interval_cases i
    · exact small (-c) (by rwa [abs_neg, abs_of_pos hc])
    · exact small 0 (by rwa [abs_zero])
    · exact small c (by rwa [abs_of_pos hc])) (by
    intro k
    cases k with
    | zero => simpa using first good
    | succ n => exact tailStep good n)
  have he := ((continuous_apply (0 : Fin 2) : Continuous (fun p : E => p 0)).continuousAt.tendsto.comp ht)
  have const : (fun n => run c n 0) = fun _ => -2*c^2 := by
    funext n
    cases n <;> rfl
  change Tendsto (fun n => run c n 0) atTop (𝓝 (0 : ℝ)) at he
  rw [const] at he
  exact (show -2*c^2 ≠ 0 by exact mul_ne_zero (by norm_num) (by positivity))
    (tendsto_nhds_unique tendsto_const_nhds he)
