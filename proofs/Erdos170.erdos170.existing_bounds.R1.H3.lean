import OMAReductions.R_Erdos170_erdos170_existing_bounds_R1

/-! B. A. Wichmann, A Note on Restricted Difference Bases (1963).
The marks in this ruler form five arithmetic progressions. We express each mark in base 2r+1. In these coordinates, finding two
marks with a prescribed difference reduces to linear integer inequalities. -/

section
open Finset Filter Real Erdos170
namespace Wichmann

private inductive Mark (r : ℤ) : ℤ → ℤ → Prop
  | a (i : ℤ) (h : 0 ≤ i ∧ i ≤ r := by omega) : Mark r 0 i
  | b (i : ℤ) (h : 0 ≤ i ∧ i ≤ r+1 := by omega) : Mark r i 0
  | c (i : ℤ) (h : 0 ≤ i ∧ i ≤ 2*r := by omega) : Mark r (r+1+2*i) i
  | d (i : ℤ) (h : 0 ≤ i ∧ i ≤ r+1 := by omega) : Mark r (5*r+1+i) (2*r+i)
  | e (i : ℤ) (h : 0 ≤ i ∧ i ≤ r := by omega) : Mark r (6*r+2) (3*r+1+i)

/-- Two marks whose difference has digits `q`, `s`; `t` is the borrow. -/
private inductive Diff (r q s : ℤ) : Prop
  | mk (t : ℤ) {a b c d : ℤ} (x : Mark r a b) (y : Mark r c d)
      (h : c-a+t=q ∧ d-b-t*(2*r+1)=s := by omega)

private lemma cover (r q s : ℤ) (_ : 0 ≤ q ∧ q ≤ 6*r+3 ∧ 0 ≤ s ∧ s ≤ 2*r) : Diff r q s :=
  if _ : 2*s < q-r then
    if _ : q ≤ s+4*r+1 ∧ q ≤ 5*r+1 then
      if _ : q ≤ 2*s+3*r+1 then
        if _ : (q-r)%2 = 0 then .mk 1 (.c (1+2*r-(q-r)/2)) (.e (1+r+s-(q-r)/2))
        else .mk 0 (.a ((q-r)/2-s)) (.c ((q-r)/2))
      else .mk 1 (.c (2+4*r-q+s)) (.d (3+4*r-q+2*s))
    else if _ : r < s then .mk 1 (.b (3+6*r-q)) (.e (s-r))
    else if _ : s+5*r+3 ≤ q then .mk 1 (.a (q-5*r-3-s)) (.d (q-5*r-2))
    else .mk 1 (.b (3+5*r-q+s)) (.d (1+s))
  else if _ : r < s ∧ r+q+2 ≤ 2*s then
    if _ : r < q then
      if _ : (q-r)%2 = 0 then .mk (-1) (.a (1+2*r-s+(q-r)/2)) (.c ((q-r)/2))
      else .mk 0 (.c (2*r-(q-r)/2)) (.e (s-r-1-(q-r)/2))
    else .mk (-1) (.a (1+2*r-s)) (.b (1+q))
  else if _ : q < s then .mk 0 (.d (1+r-q)) (.e (s-q))
  else if _ : q < 2*s then .mk 0 (.c (2*r-q+s)) (.d (2*s-q))
  else .mk 0 (.b (1+r-q+2*s)) (.c s)

private def marks (r : ℤ) : Finset ℤ :=
  (Icc 0 r ∪ (Icc 0 (r+1)).image (·*(2*r+1))) ∪
  ((Icc 0 (2*r)).image (fun i => (r+1+2*i)*(2*r+1)+i) ∪
  ((Icc 0 (r+1)).image (fun i => (5*r+1+i)*(2*r+1)+(2*r+i)) ∪
    (Icc 0 r).image (fun i => (6*r+2)*(2*r+1)+(3*r+1+i))))

private lemma mark_mem {r a b : ℤ} (h : Mark r a b) : a*(2*r+1)+b ∈ marks r := by
  simp only [marks, mem_union, mem_image, mem_Icc]
  cases h with
  | a i h => exact .inl <| .inl <| by simpa
  | b _ h => exact .inl <| .inr ⟨_, h, by simp⟩
  | c _ h => exact .inr <| .inl ⟨_, h, rfl⟩
  | d i h => exact .inr <| .inr <| .inl ⟨i, h, rfl⟩
  | e i h => exact .inr <| .inr <| .inr ⟨i, h, rfl⟩

private lemma short_ruler (r : ℕ) :
    ∃ A : Finset ℕ, A.card ≤ 6*r+7 ∧ (∀ a ∈ A, a ≤ 12*r^2+14*r+3) ∧ PerfectRuler (12*r^2+14*r+3) A := by
  let A := ((marks r).image Int.toNat).filter (· ≤ 12*r^2+14*r+3)
  refine ⟨A, (card_filter_le ..).trans (card_image_le.trans ?_), fun _ h => (mem_filter.1 h).2, fun k hk => ?_⟩
  · unfold marks
    grw [card_union_le, card_union_le, card_union_le, card_union_le, card_image_le, card_image_le, card_image_le, card_image_le]
    simp
    omega
  have mem {a b} (m : Mark r a b) : 0 ≤ a*(2*r+1)+b ∧ (a*(2*r+1)+b).toNat ∈ A := by
    obtain ⟨_, _, _, _⟩ : 0 ≤ a ∧ a ≤ 6*r+2 ∧ 0 ≤ b ∧ b ≤ 4*r+1 := by cases m <;> omega
    exact ⟨by positivity, mem_filter.2 ⟨mem_image_of_mem _ (mark_mem m), Int.toNat_le.2 (by push_cast; nlinarith)⟩⟩
  obtain ⟨q, s, _, _, rfl⟩ : ∃ q s, q < 6*r+4 ∧ s < 2*r+1 ∧ k = q*(2*r+1)+s :=
    ⟨_, _, Nat.div_lt_of_lt_mul (by have := mem_range.1 hk; nlinarith), Nat.mod_lt _ (by omega), (Nat.div_add_mod' _ _).symm⟩
  rcases cover r q s (by omega) with @⟨t, a, b, c, d, x, y, h, h'⟩
  have : ((q*(2*r+1)+s : ℕ) : ℤ) = c*(2*r+1)+d-(a*(2*r+1)+b) := by push_cast; rw [← h, ← h']; ring
  have := (mem x).1
  have := (mem y).1
  exact ⟨_, (mem x).2, _, (mem y).2, by omega⟩

private lemma extend {n l : ℕ} (hl : l ≤ n) (A : Finset ℕ)
    (hbound : ∀ a ∈ A, a ≤ l) (hA : PerfectRuler l A) :
    F n ≤ A.card + 2*((n-l).sqrt+2) := by
  let t := (n-l).sqrt+1
  let B := (A ∪ range t ∪ (range (t+1)).image (fun j => n-j*t)).filter (· ≤ n)
  have hab : A ⊆ B := fun a ha => by simp [B, ha, (hbound a ha).trans hl]
  have hB : B ∈ PerfectRulersLengthN n := by
    refine mem_filter.2 ⟨mem_powerset.2 fun _ h => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 h).2), fun k hk => ?_⟩
    have := mem_range.1 hk
    by_cases k ≤ l
    · obtain ⟨u,hu,v,hv,h⟩ := hA k (mem_range.2 (by omega))
      exact ⟨u,hab hu,v,hab hv,h⟩
    have ha : (n-k)%t < t := Nat.mod_lt _ (Nat.succ_pos _)
    have hj : (n-k)/t < t := Nat.div_lt_of_lt_mul ((by omega : n-k ≤ n-l).trans_lt (Nat.lt_succ_sqrt _))
    have := Nat.div_add_mod' (n-k) t
    exact ⟨_, mem_filter.2 ⟨mem_union_left _ (mem_union_right _ (mem_range.2 ha)), by omega⟩, n-(n-k)/t*t,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem _ (mem_range.2 (by omega))), by omega⟩, by omega⟩
  refine (min'_le _ _ (mem_image_of_mem _ hB)).trans ((card_filter_le ..).trans ?_)
  grw [card_union_le, card_union_le, card_image_le]
  simp [t]
  omega

end Wichmann

theorem OMA.solution : OMA.R_Erdos170_erdos170_existing_bounds_R1.H3 := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (11/ε+100/ε^2+100)
  filter_upwards [eventually_ge_atTop (12*(K+1)^2)] with n hn
  have : K+1 ≤ (n/12).sqrt := Nat.le_sqrt'.2 (by omega)
  obtain ⟨r, hr⟩ : ∃ r, (n/12).sqrt = r+1 := ⟨(n/12).sqrt-1, by omega⟩
  have : (r+1)^2 ≤ n/12 := Nat.le_sqrt'.1 hr.ge
  have : n/12 < (r+2)^2 := Nat.sqrt_lt'.1 (by omega)
  have : 12*(r+1)^2 ≤ n := by omega
  have : n < 12*(r+2)^2 := by omega
  have : (K:ℝ) ≤ r := by exact_mod_cast (by omega : K ≤ r)
  have : 0 < 11/ε := by positivity
  have : 0 < 100/ε^2 := by positivity
  have hR : (100:ℝ) ≤ r := by linarith
  have hlen : 12*r^2+14*r+3 ≤ n := by nlinarith
  have : n ≤ 12*r^2+48*r+48 := by nlinarith
  obtain ⟨A, hA, hab, hper⟩ := Wichmann.short_ruler r
  obtain ⟨t, ht, hf⟩ : ∃ t, t^2 ≤ 34*r+45 ∧ F n ≤ 6*r+11+2*t :=
    ⟨_, (Nat.sqrt_le' (n-(12*r^2+14*r+3))).trans (by omega), by have := Wichmann.extend hlen A hab hper; omega⟩
  rify at ht hf
  have ha := (div_le_iff₀ hε).1 (by linarith : 11/ε ≤ r)
  have hb := (div_le_iff₀ (pow_pos hε 2)).1 (by linarith : 100/ε^2 ≤ r)
  have herr : (t:ℝ) ≤ ε*r :=
    le_of_sq_le_sq (by nlinarith [mul_le_mul_of_nonneg_right hb r.cast_nonneg]) (by positivity)
  have hbase : 12*(r:ℝ)^2 ≤ n := by exact_mod_cast (by nlinarith : 12*r^2 ≤ n)
  have hsqrt : 3*(r:ℝ) ≤ √n := le_sqrt_of_sq_le (by nlinarith)
  have hmain : 6*(r:ℝ) ≤ √3 * √n := by
    rw [← sqrt_mul (by norm_num)]
    exact le_sqrt_of_sq_le (by nlinarith)
  rw [div_le_iff₀ (by linarith : 0 < √n)]
  linarith [mul_le_mul_of_nonneg_left hsqrt hε.le]

end
