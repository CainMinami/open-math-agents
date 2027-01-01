import OMAStatements.S_mo_338328_c2
open OMA.S_mo_338328_c2 Set Filter
open scoped Topology

namespace TreeProof
variable {a x : ℝ}

private lemma compareAvg (ha : 1 < a) (hx : x ∈ Ioo (0 : ℝ) (1/2))
    (u v w : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y ∈ Ioc (0 : ℝ) a, c * |u y - v y| ≤ w y) :
    c * |average a u x - average a v x| ≤ average a w x := by
  obtain ⟨hp, hl⟩ := hx
  have pa : 0 < a := by linarith
  have hm : 0 < 1-x := by linarith
  have h₁ := h (a*x) ⟨by positivity, mul_le_of_le_one_right pa.le (by linarith)⟩
  have h₂ := h (a*x/(1-x)) ⟨by positivity, (div_le_iff₀ hm).2
    (mul_le_mul_of_nonneg_left (by linarith) pa.le)⟩
  have h₃ := h (a*x/(1+x)) ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1+x)).2
    (mul_le_mul_of_nonneg_left (by linarith) pa.le)⟩
  have part (p s t b : ℝ) (hpos : 0 ≤ p) (hb : c * |s-t| ≤ b) :
      |c*(p*s-p*t)| ≤ p*b := by
    rw [← mul_sub, mul_left_comm, abs_mul, abs_of_nonneg hpos, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hb hpos
  unfold average
  rw [← abs_of_nonneg hc, ← abs_mul, add_sub_add_comm, add_sub_add_comm,
    mul_add, mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      (part _ _ _ _ (by positivity) h₁) (part _ _ _ _ (by positivity) h₂)))
    (part _ _ _ _ (by positivity) h₃))

private lemma drift (ha : 1 < a) (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    average a (budget a) x + 1 ≤ budget a x := by
  obtain ⟨hp, hl⟩ := hx
  have pa : 0 < a := by linarith
  have hm : 0 < 1-x := by linarith
  have hd : 0 < a-1 := by linarith
  have iden : budget a x - average a (budget a) x =
      1/x + (a-1)*x/(2*(a-1)^2) := by
    unfold average budget
    field_simp
    ring
  have hi : 1 ≤ 1/x := (le_div_iff₀ hp).2 (by linarith)
  linarith only [iden, hi, show 0 ≤ (a-1)*x/(2*(a-1)^2) by positivity]

private lemma treeBound {g : ℝ → ℝ} {M : ℝ} (ha : 1 < a) (hm : 0 ≤ M)
    (hg : ∀ y ∈ Icc (1/2 : ℝ) a, |g y| ≤ M) (n : ℕ) :
    ∀ y ∈ Ioc (0 : ℝ) a, |tree a g n y| ≤ M := by
  induction n with
  | zero =>
    intro y hy
    rw [tree]
    split
    · exact hg y ⟨by assumption, hy.2⟩
    · simpa using hm
  | succ n ih =>
    intro y hy
    rw [tree]
    split
    · exact hg y ⟨by assumption, hy.2⟩
    · rename_i h
      have H := compareAvg ha ⟨hy.1, lt_of_not_ge h⟩ (tree a g n) (fun _ => 0)
        (fun _ => M) 1 zero_le_one (by simpa using ih)
      have he : average a (fun _ => M) y = M := by unfold average; ring
      rw [he] at H
      simpa [average] using H

private lemma errorBound {g f : ℝ → ℝ} {B : ℝ} (ha : 1 < a) (hs : Solves a g f)
    (hb : 0 ≤ B) (hf : ∀ y ∈ Ioc (0 : ℝ) a, |f y| ≤ B) (n : ℕ) :
    ∀ y ∈ Ioc (0 : ℝ) a, |f y - tree a g n y| ≤ B ∧
      (n : ℝ) * |f y - tree a g n y| ≤ B * budget a y := by
  have pos (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) a) : 0 ≤ B * budget a y := by
    have pa : 0 < a := by linarith
    have hd : 0 < a-1 := by linarith
    have hp := hy.1
    have hy' := sub_nonneg.mpr hy.2
    unfold budget
    positivity
  induction n with
  | zero =>
    intro y hy
    rw [tree]
    split
    · rw [hs.1 y ⟨by assumption, hy.2⟩]
      simpa using And.intro hb (pos y hy)
    · simpa using And.intro (hf y hy) (pos y hy)
  | succ n ih =>
    intro y hy
    rw [tree]
    split
    · rw [hs.1 y ⟨by assumption, hy.2⟩]
      simpa using And.intro hb (pos y hy)
    · rename_i h
      have hi : y ∈ Ioo (0 : ℝ) (1/2) := ⟨hy.1, lt_of_not_ge h⟩
      rw [hs.2 y hi]
      have h₁ := compareAvg ha hi f (tree a g n) (fun _ => B) 1 zero_le_one
        (fun z hz => by simpa using (ih z hz).1)
      have h₂ := compareAvg ha hi f (tree a g n) (fun z => B * budget a z) n
        (by positivity) (fun z hz => (ih z hz).2)
      rw [one_mul, show average a (fun _ => B) y = B by unfold average; ring] at h₁
      rw [show average a (fun z => B * budget a z) y = B * average a (budget a) y by
        unfold average; ring] at h₂
      refine ⟨h₁, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add h₂ h₁).trans (by
        simpa [mul_add] using mul_le_mul_of_nonneg_left (drift ha hi) hb)

private lemma maximum {g f : ℝ → ℝ} {M : ℝ} (ha : 1 < a) (hs : Solves a g f)
    (hf : ∃ B : ℝ, ∀ y ∈ Ioc (0 : ℝ) a, |f y| ≤ B)
    (hm : 0 ≤ M) (hg : ∀ y ∈ Icc (1/2 : ℝ) a, |g y| ≤ M) :
    ∀ y ∈ Ioc (0 : ℝ) a, |f y| ≤ M := by
  obtain ⟨B,hB⟩ := hf
  intro y hy
  have hb := (abs_nonneg _).trans (hB y hy)
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (B * budget a y / (|f y| - M))
  have bad := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have low : |f y| - M ≤ |f y - tree a g n y| := by
    have htri := abs_add_le (f y - tree a g n y) (tree a g n y)
    rw [sub_add_cancel] at htri
    linarith only [htri, treeBound ha hm hg n y hy]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left low (Nat.cast_nonneg n)).trans
    (errorBound ha hs hb hB n y hy).2)) bad

end TreeProof

open TreeProof

theorem OMA.solution : type_of% @OMA.S_mo_338328_c2.main := by
  intro a g f M ha _hu hs hf hg
  have hm : 0 ≤ M := (abs_nonneg _).trans (hg a ⟨by linarith, le_rfl⟩)
  have bound := maximum ha hs hf hm hg
  have err : ∀ x ∈ Ioc (0 : ℝ) a, |f x - estimate a g x| ≤ M*x := by
    intro x hx
    have hp := hx.1
    have hd : 0 < a-1 := by linarith
    have pa : 0 < a := by linarith
    have hx' := sub_nonneg.mpr hx.2
    have hv : 0 < budget a x := by unfold budget; positivity
    let n := ⌈budget a x / x⌉₊
    have hn : budget a x ≤ (n : ℝ) * x := (div_le_iff₀ hp).mp (Nat.le_ceil _)
    have pn : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity : 0 < budget a x / x)
      (Nat.le_ceil _)
    apply le_of_mul_le_mul_left _ pn
    exact (errorBound ha hs hm bound n x hx).2.trans
      ((mul_le_mul_of_nonneg_left hn hm).trans_eq (mul_left_comm M (n : ℝ) x))
  have diff : Tendsto (fun x => f x - estimate a g x) (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have lim : Tendsto (fun x : ℝ => M*x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < a by linarith))] with x hx hx'
    exact err x ⟨hx, le_of_lt hx'⟩
  have equiv (L : ℝ) : Tendsto f (𝓝[>] 0) (𝓝 L) ↔ Tendsto (estimate a g) (𝓝[>] 0) (𝓝 L) := by
    constructor
    · intro h
      simpa using h.sub diff
    · intro h
      simpa using diff.add h
  refine ⟨err, equiv, fun L h => (equiv L |>.mp h).comp ?_⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
