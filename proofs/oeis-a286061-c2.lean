import OMAStatements.S_oeis_a286061_c2
open OMA.S_oeis_a286061_c2 Filter Topology

namespace GapProof

private theorem images (x : ℕ) :
    expand x = [3,2,1] ∨ expand x = [3,1] ∨ expand x = [2,1] := by
  unfold expand
  split <;> simp

private theorem full (p : List ℕ) :
    let q := p.flatMap expand
    q.length = 2*p.length + p.count 3 ∧
    q.count 3 + p.count 1 = p.length ∧
    q.count 1 = p.length ∧
    q.sum + q.count 1 = 2*q.length + q.count 3 ∧
    2*q.sum ≤ 5*q.length := by
  induction p with
  | nil => simp
  | cons x p ih =>
    dsimp only at ih ⊢
    rw [List.flatMap_cons, List.count_cons, List.count_cons (a := 1) (l := p)]
    by_cases h : x = 3
    · subst x
      simp [show expand 3 = [3,2,1] by rfl, -List.length_flatMap]; omega
    by_cases g : x = 1
    · subst x
      simp [show expand 1 = [2,1] by rfl, -List.length_flatMap]; omega
    have e : expand x = [3,1] := by unfold expand; split <;> simp_all
    simp [e, -List.length_flatMap, h, g]; omega

private theorem decomp (l : List ℕ) (n : ℕ) :
    ∃ k r, (l.flatMap expand).take n = ((l.take k).flatMap expand) ++ r ∧
      r.length ≤ 2 ∧ r.count 3 ≤ 1 ∧ r.count 1 ≤ 1 ∧
      r.sum + r.count 1 = 2*r.length + r.count 3 ∧ 2*r.sum ≤ 5*r.length+1 := by
  induction l generalizing n with
  | nil => exact ⟨0, [], by simp⟩
  | cons x l ih =>
    rw [List.flatMap_cons]
    by_cases h : n < (expand x).length
    · refine ⟨0, (expand x).take n, ?_⟩
      rw [List.take_append_of_le_length h.le]
      rcases images x with e | e | e <;> rw [e] at h ⊢ <;>
        simp at h <;> simp only [List.take_zero] <;> interval_cases n <;> decide
    obtain ⟨k,r,he,hr⟩ := ih (n - (expand x).length)
    refine ⟨k+1,r,?_,hr⟩
    rw [List.take_append, he, show (x :: l).take (k+1) = x :: l.take k by rfl, List.flatMap_cons,
      List.take_of_length_le (le_of_not_gt h), List.append_assoc]

private theorem estimates (c d : ℝ) (hc : c ∈ Set.Icc (0.445 : ℝ) 0.446)
    (hd : d = c - c^2) (root : 2*c+c^2-c^3 = 1) (j n : ℕ) :
    let w := (gaps j).take n
    |(w.count 3 : ℝ) - d*w.length| ≤ 20 ∧
    |(w.count 1 : ℝ) - c*w.length| ≤ 12 ∧
    w.sum + w.count 1 = 2*w.length + w.count 3 ∧ 2*w.sum ≤ 5*w.length+1 := by
  obtain ⟨cl,cu⟩ := hc
  have dl : 0 ≤ d := by nlinarith
  have du : d ≤ 0.25 := by nlinarith [sq_nonneg (c-0.5)]
  have ec : c*(2+d) = 1 := by rw [hd]; linarith
  have ed : d*(2+d) = 1-c := by
    calc
      _ = (1-c)*(c*(2+d)) := by rw [hd]; ring
      _ = _ := by rw [ec]; ring
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => norm_num [gaps]
    | succ n =>
      dsimp only
      rw [show (gaps 0).take (n+1) = [3] by simp [gaps]]
      change |(↑(1 : ℕ) : ℝ) - d*↑(1 : ℕ)| ≤ 20 ∧
        |(↑(0 : ℕ) : ℝ) - c*↑(1 : ℕ)| ≤ 12 ∧ 3+0 = 2*1+1 ∧ 2*3 ≤ 5*1+1
      refine ⟨?_, ?_, by decide, by decide⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  | succ j ih =>
    dsimp only
    rw [gaps]
    obtain ⟨k,r,e,rl,ra,rb,rs,ru⟩ := decomp (gaps j) n
    rw [e]
    let p := (gaps j).take k
    let q := p.flatMap expand
    obtain ⟨ia,ib,_⟩ := ih k
    change |(p.count 3 : ℝ) - d*p.length| ≤ 20 at ia
    change |(p.count 1 : ℝ) - c*p.length| ≤ 12 at ib
    obtain ⟨ql,qa,qb,qs,qu⟩ := full p
    change q.count 3 + p.count 1 = p.length at qa
    have qa' : (q.count 3 : ℝ) + p.count 1 = p.length := by exact_mod_cast qa
    have rl' : (r.length : ℝ) ≤ 2 := by exact_mod_cast rl
    have ra' : (r.count 3 : ℝ) ≤ 1 := by exact_mod_cast ra
    have rb' : (r.count 1 : ℝ) ≤ 1 := by exact_mod_cast rb
    have ma := mul_le_mul du ia (abs_nonneg _) (by norm_num)
    have mb := mul_le_mul cu ia (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg dl, ← abs_mul, abs_of_nonneg dl, abs_le] at ma
    rw [← abs_of_nonneg (show 0 ≤ c by linarith), ← abs_mul, abs_le] at mb
    rw [abs_le] at ib
    have dr := mul_le_mul du rl' (Nat.cast_nonneg _) (by norm_num)
    have cr := mul_le_mul cu rl' (Nat.cast_nonneg _) (by norm_num)
    have dr0 := mul_nonneg dl (Nat.cast_nonneg (α := ℝ) r.length)
    have cr0 := mul_nonneg (show 0 ≤ c by linarith) (Nat.cast_nonneg (α := ℝ) r.length)
    change q.length = 2*p.length + p.count 3 at ql
    change q.count 1 = p.length at qb
    change q.sum + q.count 1 = 2*q.length + q.count 3 at qs
    change 2*q.sum ≤ 5*q.length at qu
    change |((q ++ r).count 3 : ℝ) - d*(q ++ r).length| ≤ 20 ∧
      |((q ++ r).count 1 : ℝ) - c*(q ++ r).length| ≤ 12 ∧
      (q ++ r).sum + (q ++ r).count 1 = 2*(q ++ r).length + (q ++ r).count 3 ∧
      2*(q ++ r).sum ≤ 5*(q ++ r).length+1
    simp only [List.count_append, List.length_append, List.sum_append, Nat.cast_add]
    refine ⟨?_, ?_, by omega, by omega⟩
    · rw [ql, abs_le]
      push_cast
      constructor <;> linarith only [qa', ma, ib, dr, dr0, ra', Nat.cast_nonneg (α := ℝ) (r.count 3), congrArg (fun x : ℝ => x*p.length) ed]
    · rw [ql, qb, abs_le]
      push_cast
      constructor <;> linarith only [mb, cr, cr0, rb', Nat.cast_nonneg (α := ℝ) (r.count 1), congrArg (fun x : ℝ => x*p.length) ec]

private theorem size (n : ℕ) : n+1 ≤ (gaps n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [gaps, (full (gaps n)).1]
    omega

end GapProof
open GapProof

theorem OMA.solution : type_of% @OMA.S_oeis_a286061_c2.main := by
  obtain ⟨c,hc,root⟩ := intermediate_value_Icc (show (0.445 : ℝ) ≤ 0.446 by norm_num)
    (f := fun x : ℝ => 2*x+x^2-x^3) (by fun_prop) (show (1 : ℝ) ∈ _ from by
      constructor <;> norm_num)
  let d := c-c^2
  let m := 2+d-c
  have hm : 1.80 ≤ m ∧ m < 1.81 := by
    obtain ⟨hl,hu⟩ := hc
    unfold m d
    constructor <;> nlinarith
  have bounds (n : ℕ) : |(a n : ℝ)-m*n| ≤ 32 ∧ 2*a n ≤ 5*n+1 := by
    have h := estimates c d hc rfl root n n
    dsimp only at h
    rw [List.length_take, min_eq_left (show n ≤ (gaps n).length by have := size n; omega)] at h
    obtain ⟨ha,hb,hs,hu⟩ := h
    have hs' : (a n : ℝ) + ((gaps n).take n).count 1 =
        2*(n : ℝ) + ((gaps n).take n).count 3 := by unfold a; exact_mod_cast hs
    refine ⟨?_, hu⟩
    rw [abs_le] at ha hb ⊢
    unfold m
    constructor <;> linarith
  refine ⟨m, hm, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (tendsto_const_div_atTop_nhds_zero_nat (32 : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, div_sub' hn'.ne', mul_comm (n : ℝ) m, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (bounds n).1 hn'.le
  intro n hn
  constructor
  · intro h
    by_contra! h'
    have : n = 1 := by omega
    subst n
    have h1 := h.2
    rw [show a 1 = 3 by rfl] at h1
    norm_num at h1
    linarith
  intro h
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
  have hu : 2*(a n : ℝ) ≤ 5*n+1 := by exact_mod_cast (bounds n).2
  have hv : (a n : ℝ)/n ≤ 2.75 := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < n)).mpr
    linarith
  constructor <;> linarith [show (0 : ℝ) ≤ (a n : ℝ)/n by positivity]
