import OMAReductions.R_oeis_a281505_R1

/-!
# Counting off-diagonal product coincidences

Write the two odd factors as y-x and y+x. For a finite family
of factor pairs the multiplicity weights have exactly two simple
moments. The first counts pairs, and the excess of the second
over the first counts ordered coincidences of distinct pairs.
Only the estimates for selecting the arithmetic family remain.
-/
namespace OMA.R_oeis_a281505_R1_H4_R1
open OMA.S_oeis_a281505 Filter Real Finset

def H1 : Prop := ∀ u v : ℕ, 0 < u → u < v → Odd u → Odd v →
  ((u^2+v^2)/2).Prime → P (u*v)

def H2 : Prop := ∀ (R : Finset (ℕ × ℕ)) (x : ℕ), (∀ z ∈ R, z.1*z.2 < x) →
  let w := fun i : ℕ => ((R.filter (fun z => z.1*z.2 = i)).card : ℝ)
  let C := ((R ×ˢ R).filter (fun z =>
    z.1.1*z.1.2 = z.2.1*z.2.2 ∧ z.1 ≠ z.2))
  (∑ i ∈ range x, w i) = R.card ∧
  (∑ i ∈ range x, (w i)^2) = (R.card : ℝ) + C.card

def H3 : Prop := ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
  ∀ᶠ x : ℕ in atTop, ∃ R : Finset (ℕ × ℕ),
    (∀ z ∈ R, 0 < z.1 ∧ z.1 < z.2 ∧ Odd z.1 ∧ Odd z.2 ∧
      ((z.1^2+z.2^2)/2).Prime ∧ z.1*z.2 < x) ∧
    (x:ℝ) ≤ (R.card:ℝ) * (log x ^ c * log (log x) ^ A) ∧
    (((R ×ˢ R).filter (fun z =>
      z.1.1*z.1.2 = z.2.1*z.2.2 ∧ z.1 ≠ z.2)).card:ℝ) ≤
      R.card * log (log x) ^ B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281505_R1.H4 := by
  rintro h₁ h₂ ⟨A,B,hA,hB,he⟩
  let D := A+B+1
  refine ⟨D,by unfold D; positivity,?_⟩
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := tendsto_log_atTop.comp hlog
  filter_upwards [he,hh.eventually (eventually_ge_atTop 2),hlog.eventually
    (eventually_gt_atTop 0)] with x h hx hpos
  obtain ⟨R,hR,hsize,hcost⟩ := h
  let L := log (log x)
  change 2 ≤ L at hx
  change 0 < log (x:ℝ) at hpos
  have hl : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  let w := fun i : ℕ => ((R.filter (fun z => z.1*z.2 = i)).card : ℝ)
  have hr (z) (hz : z ∈ R) := (hR z hz).2.2.2.2.2
  obtain ⟨hfirst,hsecond⟩ := h₂ R x hr
  refine ⟨w,?_,?_,?_⟩
  · intro i _ hi
    have hn : (R.filter (fun z => z.1*z.2 = i)).card ≠ 0 := by
      intro h0
      exact hi (by unfold w; rw [h0,Nat.cast_zero])
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hz',heq⟩ := mem_filter.mp hz
    obtain ⟨ha,hb,hc,hd,hp,_⟩ := hR z hz'
    exact heq ▸ h₁ _ _ ha hb hc hd hp
  · change (x:ℝ) ≤ (∑ i ∈ range x, w i) * (log x ^ c * L ^ D)
    rw [show (∑ i ∈ range x, w i) = R.card from hfirst]
    exact hsize.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
        (by unfold D; linarith : A ≤ D)) (by positivity)) (by positivity))
  · have hv : 1 + L ^ B ≤ L ^ D := by
      have hone : 1 ≤ L ^ B := Real.one_le_rpow hl hB
      calc
        _ ≤ L ^ B * L := by nlinarith
        _ = L ^ (B+1) := by rw [Real.rpow_add hLp,Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by unfold D; linarith)
    unfold w
    rw [hfirst,hsecond]
    apply le_trans (add_le_add le_rfl hcost)
    change (R.card:ℝ) + R.card * L^B ≤ R.card * L^D
    nlinarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) R.card)]

end OMA.R_oeis_a281505_R1_H4_R1
