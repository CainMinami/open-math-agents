import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1

/-
Source: https://www.erdosproblems.com/1013
Credit: @djinyus. Builds on @bennybuoy's reduction.
The vertex deletion lemma truncateGraph is from @bennybuoy's merged H3.
Source: https://github.com/lefttosolve2/open-math-agents/blob/a0a4839d3bdd8307112f375bc4feb840533abe10/proofs/Erdos1013.erdos_1013.parts.ii.R1.H1.R1.H3.lean

First use only the multipliers 2^d, allowing a seed-dependent threshold.
For the second stage use bounded multipliers on all large seeds. For each
fixed original seed choose B so that the loss (1+1/B)^3 fits the remaining
error budget. Round the target up to the next grid point m·2^d, m ≤ 2B.
The second threshold may depend arbitrarily on B.
-/

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1_H2_R1

open Filter SimpleGraph Erdos1013

private lemma truncateGraph {k n : ℕ} (G : SimpleGraph (Fin n))
    (hf : G.CliqueFree 3) (hc : ¬ G.Colorable k) :
    ∃ m ≤ n, ∃ H : SimpleGraph (Fin m), H.CliqueFree 3 ∧ H.chromaticNumber = ↑(k+1 : ℕ) := by
  induction n with
  | zero => exact (hc ⟨Coloring.ofIsEmpty⟩).elim
  | succ n ih =>
    let H := G.comap Fin.castSucc
    have ht : H.CliqueFree 3 :=
      hf.comap (SimpleGraph.Embedding.comap ⟨Fin.castSucc, Fin.castSucc_injective n⟩ G).isContained
    by_cases h : H.Colorable k
    · refine ⟨_, le_rfl, G, hf, ?_⟩
      rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
      obtain ⟨c⟩ := h
      refine ⟨⟨Coloring.mk (Fin.lastCases (Fin.last k) (fun i => (c i).castSucc)) ?_⟩, hc⟩
      intro i j
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp
      · exact fun _ => (Fin.castSucc_ne_last _).symm
      · exact fun h => c.valid h
    · obtain ⟨m, hm, hG⟩ := ih H ht h
      exact ⟨m, Nat.le.step hm, hG⟩

theorem mesh (B D t : ℕ) (hb : 0 < B) (ht : 2^D*B ≤ t) :
    ∃ d m : ℕ, D ≤ d ∧ 0 < m ∧ m ≤ 2*B ∧ t ≤ m*2^d ∧
      (m*2^d)*B ≤ (B+1)*t := by
  let d := Nat.log 2 (t/B)
  have hlo := (Nat.le_div_iff_mul_le hb).mpr ht
  have hd : D ≤ d := Nat.le_log_of_pow_le (by decide) hlo
  have hpos : 0 < t/B := lt_of_lt_of_le (by positivity) hlo
  have h1 : 2^d*B ≤ t := (Nat.le_div_iff_mul_le hb).mp (Nat.pow_log_le_self _ hpos.ne')
  have h2 : t < 2^(d+1)*B :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  let m := t/2^d+1
  have hp : 0 < 2^d := by positivity
  have hm : t/2^d < 2*B := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [pow_succ] at h2
    exact h2.trans_eq (by ring))
  refine ⟨d,m,hd,Nat.succ_pos _,hm,?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul hp).mp (show t / 2^d < m from Nat.lt_succ_self _) |>.le
  · have h3 : m*2^d ≤ t+2^d := by
      unfold m
      rw [add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self t _) _
    calc
      _ ≤ (t+2^d)*B := Nat.mul_le_mul_right _ h3
      _ ≤ (B+1)*t := by nlinarith only [h1]

theorem loss {x y c : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) (hy : y ≤ c*x) :
    y^2 * Real.log y ≤ c^3 * (x^2 * Real.log x) := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := xp.trans_le hxy
  have hxlog : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le xp).mpr (Real.exp_one_lt_three.le.trans hx)
  have h1 : 1 ≤ y/x := (one_le_div xp).mpr hxy
  have h2 : y/x ≤ c := (div_le_iff₀ xp).mpr hy
  have log : Real.log y ≤ c * Real.log x := by
    have h := Real.log_le_sub_one_of_pos (div_pos yp xp)
    rw [Real.log_div yp.ne' xp.ne'] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1.trans h2)) (sub_nonneg.mpr hxlog)]
  calc
    _ ≤ (c*x)^2 * (c*Real.log x) := by
      exact mul_le_mul (pow_le_pow_left₀ yp.le hy 2) log
        (Real.log_nonneg (by linarith)) (sq_nonneg _)
    _ = _ := by ring

theorem budget (A ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ (A+ε/2)*(1+1/(B:ℝ))^3 ≤ A+ε := by
  have h : Tendsto (fun b : ℕ => 1/(b:ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have h' := (tendsto_const_nhds (x := A+ε/2)).mul
    (((tendsto_const_nhds (x := (1:ℝ))).add h).pow 3)
  simp only [add_zero,one_pow,mul_one] at h'
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop 0).and
    (h'.eventually (gt_mem_nhds (show A+ε/2 < A+ε by linarith)))).exists
  exact ⟨b,hb,le_of_lt hb'⟩

/-- Only powers of two, starting at an arbitrary sufficiently large seed. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
    let j := 2^d*k
    (h3 j : ℝ) / ((j : ℝ)^2 * Real.log j) ≤
      (h3 k : ℝ) / ((k : ℝ)^2 * Real.log k) + ε

/-- Bounded factors only. The threshold may depend on the bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∀ᶠ j : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ L →
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.chromaticNumber = ↑(m*j) ∧ (n : ℝ) ≤
        ((h3 j : ℝ) / ((j : ℝ)^2 * Real.log j) + ε) *
          (((m*j : ℕ) : ℝ)^2 * Real.log (m*j : ℕ))

theorem main : H1 → H2 → OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1.H2 := by
  intro dyadic bounded ε he
  have he' : 0 < ε/4 := by positivity
  filter_upwards [dyadic (ε/4) he',eventually_ge_atTop 3] with k hd hk
  let A := (h3 k : ℝ) / ((k : ℝ)^2 * Real.log k)
  have kp : 0 < k := by omega
  have hA : 0 ≤ A := div_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))))
  obtain ⟨B,hb,hbudget⟩ := budget A ε he
  obtain ⟨D,hD⟩ := eventually_atTop.1 hd
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (bounded (ε/4) he' (2*B))
  filter_upwards [eventually_ge_atTop (2^(D+J)*B)] with t ht
  obtain ⟨d,m,hd',hm,hmt,ht',hmesh⟩ := mesh B (D+J) t hb ht
  let j := 2^d*k
  have hj : J ≤ j := calc
    J ≤ d := by omega
    _ ≤ 2^d := Nat.lt_two_pow_self.le
    _ ≤ j := Nat.le_mul_of_pos_right _ kp
  obtain ⟨n,G,hf,hg,hsize⟩ := hJ j hj m hm hmt
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hx : 3 ≤ t*k := hk.trans (Nat.le_mul_of_pos_left _ htpos)
  have hxy : t*k ≤ m*j := by
    unfold j
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ht'
  have hy : ((m*j : ℕ) : ℝ) ≤ (1+1/(B:ℝ))*((t*k : ℕ) : ℝ) := by
    have H : (m*j)*B ≤ (B+1)*(t*k) := by
      unfold j
      convert Nat.mul_le_mul_right k hmesh using 1 <;> ring
    have r : ((m*j : ℕ) : ℝ)*B ≤ ((B:ℝ)+1)*((t*k : ℕ) : ℝ) := by exact_mod_cast H
    have bp : (0:ℝ) < B := by exact_mod_cast hb
    field_simp
    nlinarith only [r]
  have hc : ¬ G.Colorable (t*k-1) := by
    intro hcol
    have e := hcol.chromaticNumber_le
    rw [hg,Nat.cast_le] at e
    omega
  obtain ⟨l,hl,H,hfree,hcolor⟩ := truncateGraph G hf hc
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t*k)] at hcolor
  refine ⟨l,H,hfree,hcolor,?_⟩
  have factor : (h3 j : ℝ) / ((j : ℝ)^2 * Real.log j) + ε/4 ≤ A+ε/2 := by
    have hh : (h3 j : ℝ) / ((j : ℝ)^2 * Real.log j) ≤ A+ε/4 := hD d (by omega)
    linarith
  let X := ((t*k : ℕ) : ℝ)
  let Y := ((m*j : ℕ) : ℝ)
  have hx' : 3 ≤ X := by unfold X; exact_mod_cast hx
  have hxy' : X ≤ Y := by unfold X Y; exact_mod_cast hxy
  have hx0 := Real.log_nonneg (show 1 ≤ X by linarith)
  have hy0 := Real.log_nonneg (show 1 ≤ Y by linarith)
  calc
    (l : ℝ) ≤ n := by exact_mod_cast hl
    _ ≤ _ := hsize
    _ ≤ (A+ε/2) * (Y^2*Real.log Y) :=
      mul_le_mul_of_nonneg_right factor (mul_nonneg (sq_nonneg _) hy0)
    _ ≤ (A+ε/2) * ((1+1/(B:ℝ))^3 * (X^2*Real.log X)) :=
      mul_le_mul_of_nonneg_left (loss hx' hxy' hy) (by positivity)
    _ ≤ (A+ε) * (X^2*Real.log X) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbudget (mul_nonneg (sq_nonneg _) hx0)

end OMA.R_Erdos1013_erdos_1013_parts_ii_R1_H1_R1_H2_R1
