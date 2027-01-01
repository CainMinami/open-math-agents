import OMAReductions.R_mse_2161989_R1_H2_R1_H2_R1_H2_R1

/-! A bounded Stern–Brocot search for the first positive Pell denominator.
The neighboring fractions a/b and c/d bracket every solution x/y still under
consideration. Unimodularity gives y ≥ b+d. At the mediant A/B, a norm
strictly greater than one forces x/y < A/B since y ≥ B. Thus each move
preserves the bracket. Fuel exhaustion still yields a valid lower bound.
A separate finite check verifies that the output itself has norm one. -/

namespace PellBracket

open OMA.S_mse_2161989

private def seek (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a,b,c,d => (a+c,b+d)
  | k+1, a,b,c,d =>
    if (a+c)^2 ≤ s*(b+d)^2 then seek s k (a+c) (b+d) c d
    else if (a+c)^2 = s*(b+d)^2+1 then (a+c,b+d)
    else seek s k a b (a+c) (b+d)

private lemma lower (s x y : ℕ) (eq : x^2 = s*y^2+1)
    (k a b c d : ℕ) (det : b*c = a*d+1) (l : a*y < b*x) (r : d*x < c*y) :
    (seek s k a b c d).2 ≤ y := by
  have bound (a b c d : ℕ) (det : b*c = a*d+1) (l : a*y < b*x) (r : d*x < c*y) : b+d ≤ y := by
    have h := congrArg (· * y) det
    have hl := Nat.mul_le_mul_right d (show a*y+1 ≤ b*x from l)
    have hr := Nat.mul_le_mul_right b (show d*x+1 ≤ c*y from r)
    nlinarith only [h,hl,hr]
  induction k generalizing a b c d with
  | zero => exact bound a b c d det l r
  | succ k ih =>
    have den := bound a b c d det l r
    rw [seek]
    split
    · rename_i h
      refine ih (a+c) (b+d) c d ?_ ?_ r
      · nlinarith only [det]
      · by_contra! e
        have h1 := Nat.pow_le_pow_left e 2
        rw [mul_pow,mul_pow,eq] at h1
        have hpos : 0 < (b+d)^2 := by
          have : 0 < b := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt l)
          positivity
        nlinarith only [h1,hpos,Nat.mul_le_mul_right (y^2) h]
    split
    · exact den
    · rename_i h1 h2
      refine ih a b (a+c) (b+d) ?_ l ?_
      · nlinarith only [det]
      · by_contra! e
        have h3 := Nat.pow_le_pow_left e 2
        rw [mul_pow,mul_pow,eq] at h3
        have hh : s*(b+d)^2+1 < (a+c)^2 := by omega
        have hy : 0 < y := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt r)
        nlinarith only [h3,Nat.pow_le_pow_left den 2,
          Nat.mul_lt_mul_of_pos_right hh (pow_pos hy 2)]

private def pair (s : ℕ) := seek s 350 0 1 1 0

private def valid (s : ℕ) : Prop :=
  0 < (pair s).2 ∧ (pair s).1^2 = s*(pair s).2^2+1

private instance (s : ℕ) : Decidable (valid s) := by unfold valid; infer_instance

private lemma fundamental {s : ℕ} (h : valid s) : f s = (pair s).2 := by
  let S := {y : ℕ | 0 < y ∧ IsSquare (s*y^2+1)}
  have hm : (pair s).2 ∈ S := ⟨h.1, (pair s).1, by rw [← h.2,pow_two]⟩
  apply le_antisymm (Nat.sInf_le hm)
  change (pair s).2 ≤ sInf S
  apply le_csInf ⟨_,hm⟩
  rintro y ⟨hy,x,he⟩
  have eq : x^2 = s*y^2+1 := by rw [pow_two,← he]
  have hx : 0 < x := by
    by_contra! h0
    rw [show x = 0 by omega] at eq
    simp at eq
  exact lower s x y eq 350 0 1 1 0 rfl (by simpa) (by simpa)

private def record (s : ℕ) :=
  if s ≤ 397 then 277 else if s ≤ 409 then 397 else if s ≤ 421 then 409
  else if s ≤ 541 then 421 else if s ≤ 661 then 541 else 661

private def check (s : ℕ) :=
  decide (s.Prime ∨ s = Nat.sqrt s * Nat.sqrt s ∨
    ((record s).Prime ∧ record s < s ∧ valid (record s) ∧ valid s ∧
      (pair s).2 < (pair (record s)).2))

private lemma block (lo width : ℕ) (h : ∀ i : Fin width, check (lo+i.val) = true)
    (s : ℕ) (hl : lo ≤ s) (hu : s < lo+width) : check s = true := by
  have b := h ⟨s-lo,by omega⟩
  change check (lo+(s-lo)) = true at b
  rwa [Nat.add_sub_of_le hl] at b

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8000 in
private theorem table (s : ℕ) (lo : 346 < s) (hi : s ≤ 692) : check s = true := by
  by_cases h347 : s < 379
  · exact block 347 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h379 : s < 411
  · exact block 379 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h411 : s < 443
  · exact block 411 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h443 : s < 475
  · exact block 443 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h475 : s < 507
  · exact block 475 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h507 : s < 539
  · exact block 507 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h539 : s < 571
  · exact block 539 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h571 : s < 603
  · exact block 571 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h603 : s < 635
  · exact block 603 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h635 : s < 667
  · exact block 635 32 (by decide +kernel) s (by omega) (by omega)
  by_cases h667 : s < 699
  · exact block 667 26 (by decide +kernel) s (by omega) (by omega)
  omega

theorem solve (s : ℕ) (lo : 346 < s) (hi : s ≤ 692) (np : ¬ s.Prime) (ns : ¬ IsSquare s) :
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p := by
  have h := table s lo hi
  rw [check,decide_eq_true_eq] at h
  rcases h with hp|hs|⟨hp,lt,hp',hs',small⟩
  · exact (np hp).elim
  · exact (ns ⟨_,hs⟩).elim
  · exact ⟨_,hp,lt,by rw [fundamental hs',fundamental hp']; exact small⟩

end PellBracket

theorem OMA.solution : OMA.R_mse_2161989_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s lo hi np ns _ _
  exact PellBracket.solve s lo hi np ns

