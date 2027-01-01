import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a336744

/- The digit evaluation below follows the ancestor reduction
oeis-a336744.R1.H2.R1.H2.R1. -/
private theorem ssq_two_digits {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    Ssq b (x * b + y) = x ^ 2 + y ^ 2 := by
  unfold Ssq
  have hm : x * b + y = y + b * x := by ring
  rw [hm]
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [Nat.digits_add b hb 0 x (by omega) (Or.inr hx0), Nat.digits_of_lt b x hx0 hx]
      simp
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [Nat.digits_add b hb y 0 hy (Or.inl hy0)]
      simp
    · rw [Nat.digits_add b hb y x hy (Or.inl hy0), Nat.digits_of_lt b x hx0 hx]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring

set_option maxHeartbeats 1600000 in
private lemma norm_identity {u v b q p s t : ℤ} (hq : 0 < q)
    (ht : t^2+s^2+3*p^2=q^2)
    (hu : (q^2+p^2)*u = (q^2-p^2)*b+q*(t*b+s))
    (hv : (q^2+p^2)*v = q^2-p^2+q*(s*b-t)) :
    (q^2+p^2)*(u^2+v^2) + p^2*(b^2+1) = 2*(q^2-p^2)*(u*b+v) := by
  have hx : (q^2+p^2)*u-(q^2-p^2)*b=q*(t*b+s) := by linarith
  have hy : (q^2+p^2)*v-(q^2-p^2)=q*(s*b-t) := by linarith
  apply mul_left_cancel₀ (show q^2+p^2 ≠ 0 by positivity)
  linear_combination (congrArg (fun z => z^2) hx) + (congrArg (fun z => z^2) hy) +
    q^2*(b^2+1)*ht

set_option maxHeartbeats 1200000 in
private lemma circles {a x c y b q p s t : ℤ} (hq : 0 < q)
    (ht : t^2+s^2+3*p^2=q^2)
    (ha : q*(c-a) = p*(x+y+1)) (hx : q*(x-y) = p*(a+c+b))
    (hu : (q^2+p^2)*(a+c) = (q^2-p^2)*b+q*(t*b+s))
    (hv : (q^2+p^2)*(x+y) = q^2-p^2+q*(s*b-t)) :
    a^2+x^2=c*b+y ∧ c^2+y^2=a*b+x := by
  have hn := norm_identity hq ht hu hv
  have he : a^2+x^2+c^2+y^2=(a+c)*b+x+y := by
    apply mul_left_cancel₀ (show 2*q^2 ≠ 0 by positivity)
    linear_combination hn + (congrArg (fun z => z^2) ha) + (congrArg (fun z => z^2) hx)
  have hd : c^2+y^2+(c*b+y)=a^2+x^2+(a*b+x) := by
    apply mul_left_cancel₀ hq.ne'
    linear_combination (a+c+b)*ha - (x+y+1)*hx
  constructor <;> linarith only [he,hd]

theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro b hb ⟨a,x,c,y,ha,ha',hx,hc,hy,p,q,t,s,hq,_,ht,h₁,h₂,h₃,h₄⟩
  obtain ⟨hu,hv⟩ := circles hq ht h₁ h₂ h₃ h₄
  have hax : a^2+x^2=c*b+y := by exact_mod_cast hu
  have hcy : c^2+y^2=a*b+x := by exact_mod_cast hv
  have hbig : 1 < a*b+x := by nlinarith
  refine ⟨a*b+x,by omega,by omega,2,by decide,?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one,
      ssq_two_digits hb ha' hx, hax, ssq_two_digits hb hc hy, hcy]
