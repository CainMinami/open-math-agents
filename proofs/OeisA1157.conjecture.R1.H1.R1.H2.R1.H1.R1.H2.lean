import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1
import Mathlib
open Finset

namespace OddMass1157

lemma step (x : ℚ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    1/(x+1)^(k+1) + 1/((k:ℚ)*(x+1)^k) ≤ 1/((k:ℚ)*x^k) := by
  have h := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/x by have := one_div_pos.mpr hx; linarith) k
  rw [show 1+1/x = (x+1)/x by field_simp, div_pow] at h
  rw [pow_succ]
  have hh : (x+(k:ℚ))*x^k ≤ x*(x+1)^k := by
    field_simp at h
    linarith
  have hk' : 0 < (k:ℚ) := by exact_mod_cast hk
  have H := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ x+1)
  field_simp
  nlinarith [mul_pos hk' (pow_pos hx k)]

lemma tail (s : Finset ℕ) (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : 0 < n)
    (hb : ∀ t ∈ s, n < t) :
    ∑ t ∈ s, 1/(t:ℚ)^(k+1) < 1/((k:ℚ)*n^k) := by
  induction s using Finset.induction_on_min generalizing n with
  | empty =>
    rw [sum_empty]
    positivity
  | insert t s h ih =>
    have hnt := hb t (mem_insert_self _ _)
    have ht : 0 < t := by omega
    have hx : 0 < (n:ℚ) := by exact_mod_cast hn
    have hy : (n:ℚ) + 1 ≤ t := by exact_mod_cast hnt
    rw [sum_insert (fun m => lt_irrefl t (h t m))]
    refine lt_of_lt_of_le (add_lt_add_right (ih t ht h) _) ?_
    refine le_trans ?_ (step n hx k hk)
    gcongr

lemma deficit (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ s, 0 ≤ f p)
    (hf' : ∀ p ∈ s, f p ≤ 1) :
    1 - ∑ p ∈ s, f p ≤ ∏ p ∈ s, (1-f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have non := fun i (hi : i ∈ s) => hf i (mem_insert_of_mem hi)
    have hm := ih non (fun i hi => hf' i (mem_insert_of_mem hi))
    rw [sum_insert h, prod_insert h]
    have hn := hf p (mem_insert_self _ _)
    have hu := hf' p (mem_insert_self _ _)
    have hsum := sum_nonneg non
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu)]

lemma inj {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (e : p^a = q^b) : p = q ∧ a = b := by
  have he : p^(a-1+1) = q^(b-1+1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ b)] using e
  obtain ⟨h,h'⟩ := hp.pow_inj hq he
  exact ⟨h,by omega⟩

lemma gap : OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro r hr s hs u v hu hv e p mp y hy hb
  let f (w : ℕ → ℕ) (q : ℕ) := 1/((q^w q : ℕ):ℚ)^r
  have fv (w : ℕ → ℕ) (q) (m : q ∈ s) : 0 ≤ f w q ∧ f w q ≤ 1 := by
    have hq : 1 ≤ ((q^w q : ℕ):ℚ) := by exact_mod_cast Nat.one_le_pow (w q) q (hs q m).pos
    unfold f
    exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hq) |>.trans (by norm_num)⟩
  have upper : (∏ q ∈ s, (1-f u q)) ≤ 1-f u p := by
    rw [← prod_erase_mul _ _ mp]
    refine mul_le_of_le_one_left (sub_nonneg.mpr (fv u p mp).2) (prod_le_one ?_ ?_)
    · exact fun q m => sub_nonneg.mpr (fv u q (mem_of_mem_erase m)).2
    · exact fun q m => sub_le_self _ (fv u q (mem_of_mem_erase m)).1
  have lower := deficit s (f v) (fun q m => (fv v q m).1) (fun q m => (fv v q m).2)
  have same : (∏ q ∈ s, (1-f u q)) = ∏ q ∈ s, (1-f v q) := by
    simpa only [f,Nat.cast_pow,← pow_mul,Nat.mul_comm r] using e
  rw [← same] at lower
  have le : f u p ≤ ∑ q ∈ s, f v q := by linarith
  have b := tail (s.image (fun q => q^v q)) (r-1) (by omega) y hy (by
    intro t mt
    obtain ⟨q,m,rfl⟩ := mem_image.mp mt
    exact hb q m)
  rw [sum_image (by
    intro i hi j hj hij
    exact (inj (hs i hi) (hs j hj) (hv i hi) (hv j hj) hij).1),
    Nat.sub_add_cancel (show 1 ≤ r by omega)] at b
  have ineq := le.trans_lt b
  have x := (hs p mp).pos
  have hk : 0 < r-1 := by omega
  unfold f at ineq
  have h := (one_div_lt_one_div (by positivity) (by positivity)).mp ineq
  exact_mod_cast h

end OddMass1157

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R1_H1_R1_H2_R1_H1_R1.H2 := OddMass1157.gap
