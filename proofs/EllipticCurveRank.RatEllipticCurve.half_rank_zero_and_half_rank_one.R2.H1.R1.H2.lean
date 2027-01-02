import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2_H1_R1
import Mathlib

namespace OMA.EllipticRankH2Proof

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

private lemma telescope_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 2 n, ((1 : ℚ) / ((d : ℚ) - 1) - 1 / (d : ℚ)) = 1 - 1 / (n : ℚ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih hk1]
      push_cast
      ring

private lemma mult_count_le (N D : ℕ) (hD : 0 < D) :
    ((Finset.Icc 1 N).filter (fun a => D ∣ a)).card ≤ N / D := by
  have hmaps : Set.MapsTo (fun a => a / D)
      (((Finset.Icc 1 N).filter (fun a => D ∣ a) : Finset ℕ) : Set ℕ)
      ((Finset.Icc 1 (N / D) : Finset ℕ) : Set ℕ) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := ha
    have hk : 1 ≤ k := by
      rcases k with _ | k
      · simp at h1
      · omega
    rw [Nat.mul_div_cancel_left k hD]
    exact ⟨hk, (Nat.le_div_iff_mul_le hD).mpr (by linarith)⟩
  have hinj : Set.InjOn (fun a => a / D)
      (((Finset.Icc 1 N).filter (fun a => D ∣ a) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    dsimp only at hab
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    rw [← h1, ← h2, hab]
  have hcard := Finset.card_le_card_of_injOn (fun a => a / D) hmaps hinj
  simpa using hcard

private lemma fourth_power_free_card (m : ℕ) (hm : 1 ≤ m) :
    m ^ 2 ≤ 2 * ((Finset.Icc 1 (m ^ 2)).filter (fun a => ∀ d ∈ Finset.Icc 2 m, ¬ d ^ 4 ∣ a)).card := by
  let S := (Finset.Icc 1 (m ^ 2)).filter (fun a => ∀ d ∈ Finset.Icc 2 m, ¬ d ^ 4 ∣ a)
  let B := (Finset.Icc 1 (m ^ 2)).filter (fun a => ∃ d ∈ Finset.Icc 2 m, d ^ 4 ∣ a)
  have hpart : S.card + B.card = m ^ 2 := by
    have hdisj : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro a hS hB
      simp only [S, B, Finset.mem_filter] at hS hB
      obtain ⟨d, hd, hdvd⟩ := hB.2
      exact hS.2 d hd hdvd
    have hunion : S ∪ B = Finset.Icc 1 (m ^ 2) := by
      ext a
      simp only [S, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hx : ∃ d ∈ Finset.Icc 2 m, d ^ 4 ∣ a
        · exact Or.inr ⟨h, hx⟩
        · exact Or.inl ⟨h, fun d hd hdvd => hx ⟨d, hd, hdvd⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
    omega
  have hBsub : B ⊆ (Finset.Icc 2 m).biUnion (fun d => (Finset.Icc 1 (m ^ 2)).filter (fun a => d ^ 4 ∣ a)) := by
    intro a ha
    simp only [B, Finset.mem_filter, Finset.mem_biUnion] at ha ⊢
    obtain ⟨hmem, d, hd, hdvd⟩ := ha
    exact ⟨d, hd, hmem, hdvd⟩
  have hBcard : B.card ≤ ∑ d ∈ Finset.Icc 2 m, (m ^ 2 / d ^ 4) := by
    calc B.card
        ≤ ((Finset.Icc 2 m).biUnion (fun d => (Finset.Icc 1 (m ^ 2)).filter (fun a => d ^ 4 ∣ a))).card :=
          Finset.card_le_card hBsub
      _ ≤ ∑ d ∈ Finset.Icc 2 m, ((Finset.Icc 1 (m ^ 2)).filter (fun a => d ^ 4 ∣ a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 2 m, (m ^ 2 / d ^ 4) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
          exact mult_count_le (m ^ 2) (d ^ 4) (by positivity)
  have hBq : (B.card : ℚ) ≤ (m ^ 2 : ℚ) / 2 := by
    calc (B.card : ℚ)
        ≤ (∑ d ∈ Finset.Icc 2 m, (m ^ 2 / d ^ 4) : ℕ) := by exact_mod_cast hBcard
      _ = ∑ d ∈ Finset.Icc 2 m, ((m ^ 2 / d ^ 4 : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ ∑ d ∈ Finset.Icc 2 m, (m ^ 2 : ℚ) / 2 * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd2
          have h1 : ((m ^ 2 / d ^ 4 : ℕ) : ℚ) ≤ ((m ^ 2 : ℕ) : ℚ) / ((d ^ 4 : ℕ) : ℚ) :=
            Nat.cast_div_le
          push_cast at h1
          have h2 : (m ^ 2 : ℚ) / (d : ℚ) ^ 4 ≤ (m ^ 2 : ℚ) / 2 * (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
            have hd_pos : (0 : ℚ) < d := by linarith
            have hd1_pos : (0 : ℚ) < (d : ℚ) - 1 := by linarith
            have hdiff : (1 : ℚ) / ((d : ℚ) - 1) - 1 / (d : ℚ) = 1 / ((d : ℚ) * ((d : ℚ) - 1)) := by
              field_simp; ring
            rw [hdiff]
            have hdenom : 2 * ((d : ℚ) * ((d : ℚ) - 1)) ≤ (d : ℚ) ^ 4 := by
              have hd2sq : (4 : ℚ) ≤ (d : ℚ) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (d : ℚ)]
            have hinv : (1 : ℚ) / (d : ℚ) ^ 4 ≤ 1 / (2 * ((d : ℚ) * ((d : ℚ) - 1))) := by
              have hpos : (0 : ℚ) < 2 * ((d : ℚ) * ((d : ℚ) - 1)) := by positivity
              exact one_div_le_one_div_of_le hpos hdenom
            have hm0 : (0 : ℚ) ≤ (m : ℚ) ^ 2 := by positivity
            calc (m ^ 2 : ℚ) / (d : ℚ) ^ 4
                = (m : ℚ) ^ 2 * (1 / (d : ℚ) ^ 4) := by ring
              _ ≤ (m : ℚ) ^ 2 * (1 / (2 * ((d : ℚ) * ((d : ℚ) - 1)))) :=
                  mul_le_mul_of_nonneg_left hinv hm0
              _ = (m ^ 2 : ℚ) / 2 * (1 / ((d : ℚ) * ((d : ℚ) - 1))) := by field_simp
          exact h1.trans h2
      _ = (m ^ 2 : ℚ) / 2 * ∑ d ∈ Finset.Icc 2 m, (1 / ((d : ℚ) - 1) - 1 / (d : ℚ)) := by
          rw [← Finset.mul_sum]
      _ = (m ^ 2 : ℚ) / 2 * (1 - 1 / (m : ℚ)) := by rw [telescope_sum m hm]
      _ ≤ (m ^ 2 : ℚ) / 2 := by
          have hmpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
          have hinv : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
          nlinarith [sq_nonneg (m : ℚ)]
  have hB2 : 2 * B.card ≤ m ^ 2 := by
    have : ((2 * B.card : ℕ) : ℚ) ≤ ((m ^ 2 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  change m ^ 2 ≤ 2 * S.card
  omega

private lemma heightLE_finite (m : ℕ) : (heightLE (108 * m ^ 6)).Finite := by
  let I := fun n : ℕ => Finset.Icc (-(n : ℤ)) n
  let U := I (3 * m ^ 2) ×ˢ I (2 * m ^ 3)
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hf : Function.Injective f := by
    intro E F h
    cases E; cases F
    simp only [f, Prod.mk.injEq] at h
    simp [h]
  have hu : Set.MapsTo f (heightLE (108 * m ^ 6)) (U : Set (ℤ × ℤ)) := by
    intro E hE
    have hmax : max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2) ≤ 108 * m ^ 6 := hE
    rw [max_le_iff] at hmax
    have ha3 : E.A.natAbs ^ 3 ≤ (3 * m ^ 2) ^ 3 := by
      have : (3 * m ^ 2) ^ 3 = 27 * m ^ 6 := by ring
      omega
    have hb2 : E.B.natAbs ^ 2 ≤ (2 * m ^ 3) ^ 2 := by
      have : (2 * m ^ 3) ^ 2 = 4 * m ^ 6 := by ring
      omega
    have ha : E.A.natAbs ≤ 3 * m ^ 2 := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp ha3
    have hb : E.B.natAbs ≤ 2 * m ^ 3 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hb2
    simp only [U, I, f, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    omega
  exact Set.Finite.of_injOn hu hf.injOn U.finite_toSet

end OMA.EllipticRankH2Proof

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2_H1_R1.H2 := by
  open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter in
  open scoped Classical in
  refine ⟨2, by omega, eventually_atTop.mpr ⟨1, fun m hm => ?_⟩⟩
  let S := (Finset.Icc 1 (m ^ 2)).filter (fun a => ∀ d ∈ Finset.Icc 2 m, ¬ d ^ 4 ∣ a)
  let T := Finset.Icc 1 (m ^ 3)
  let P := S ×ˢ T
  have hS := OMA.EllipticRankH2Proof.fourth_power_free_card m hm
  have hfin := OMA.EllipticRankH2Proof.heightLE_finite m
  let mkCurve : (p : ℕ × ℕ) → p ∈ P → RatEllipticCurve := fun p hp => by
    simp only [P, S, T, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
    refine ⟨(p.1 : ℤ), (p.2 : ℤ), ?_, ?_⟩
    · intro q hq ⟨hdA, _⟩
      have hqd : q ^ 4 ∣ p.1 := by exact_mod_cast hdA
      have hqle : q ^ 4 ≤ p.1 := Nat.le_of_dvd (by omega) hqd
      have hq2 : 2 ≤ q := hq.two_le
      have hqm : q ≤ m := by
        have hsq : q ^ 2 ≤ m ^ 2 := by
          have : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
      exact hp.1.2 q ⟨hq2, hqm⟩ hqd
    · have ha1 : (1 : ℤ) ≤ p.1 := by exact_mod_cast hp.1.1.1
      have hb1 : (1 : ℤ) ≤ p.2 := by exact_mod_cast hp.2.1
      have ha3 : (1 : ℤ) ≤ (p.1 : ℤ) ^ 3 := one_le_pow₀ ha1
      have hb2 : (1 : ℤ) ≤ (p.2 : ℤ) ^ 2 := one_le_pow₀ hb1
      omega
  let img := P.attach.image (fun x => mkCurve x.1 x.2)
  have hsub : (img : Set RatEllipticCurve) ⊆ heightLE (108 * m ^ 6) := by
    intro E hE
    simp only [img, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hE
    obtain ⟨p, hp, rfl⟩ := hE
    simp only [P, S, T, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hp
    change max (4 * ((p.1 : ℤ).natAbs) ^ 3) (27 * ((p.2 : ℤ).natAbs) ^ 2) ≤ 108 * m ^ 6
    simp only [Int.natAbs_natCast]
    rw [max_le_iff]
    have ha3 : p.1 ^ 3 ≤ m ^ 6 := by
      calc p.1 ^ 3 ≤ (m ^ 2) ^ 3 := Nat.pow_le_pow_left hp.1.1.2 3
        _ = m ^ 6 := by ring
    have hb2 : p.2 ^ 2 ≤ m ^ 6 := by
      calc p.2 ^ 2 ≤ (m ^ 3) ^ 2 := Nat.pow_le_pow_left hp.2.2 2
        _ = m ^ 6 := by ring
    omega
  have hinj : Set.InjOn (fun x : {x // x ∈ P} => mkCurve x.1 x.2) (P.attach : Set {x // x ∈ P}) := by
    intro x _ y _ hxy
    have hA : ((x.1.1 : ℤ)) = ((y.1.1 : ℤ)) := congrArg RatEllipticCurve.A hxy
    have hB : ((x.1.2 : ℤ)) = ((y.1.2 : ℤ)) := congrArg RatEllipticCurve.B hxy
    have hx1 : x.1.1 = y.1.1 := by exact_mod_cast hA
    have hx2 : x.1.2 = y.1.2 := by exact_mod_cast hB
    exact Subtype.ext (Prod.ext hx1 hx2)
  have hcard_eq : img.card = P.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hcard_le : P.card ≤ (heightLE (108 * m ^ 6)).ncard := by
    rw [← hcard_eq, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfin
  have hPcard : P.card = S.card * m ^ 3 := by
    simp [P, T]
  calc m ^ 5 = m ^ 2 * m ^ 3 := by ring
    _ ≤ (2 * S.card) * m ^ 3 := Nat.mul_le_mul_right _ hS
    _ = 2 * P.card := by rw [hPcard]; ring
    _ ≤ 2 * (heightLE (108 * m ^ 6)).ncard := Nat.mul_le_mul_left 2 hcard_le
