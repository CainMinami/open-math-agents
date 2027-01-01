import OMAStatements.S_arxiv_2202_11288_c2

/-!
Self-contained proof of the corrected Cross-splitting Galerkin coarsening lemma, Example 3.1,
elementary Fourier positivity for discrete Laplacian combinations, and Section 4 two-grid
convergence for the shifted-symmetric nonlocal diffusion system in arXiv:2202.11288.
-/

open OMA.S_arxiv_2202_11288_c2
open scoped BigOperators Matrix Complex

section GridTransfer

private lemma restriction_sum (k : ℕ) (i : Fin k) (f : Fin (2 * k + 1) → ℝ) :
    4 * ∑ p : Fin (2 * k + 1), restriction k i p * f p =
      f ⟨2 * i.val, by omega⟩ + 2 * f ⟨2 * i.val + 1, by omega⟩ + f ⟨2 * i.val + 2, by omega⟩ := by
  let p0 : Fin (2 * k + 1) := ⟨2 * i.val, by omega⟩
  let p1 : Fin (2 * k + 1) := ⟨2 * i.val + 1, by omega⟩
  let p2 : Fin (2 * k + 1) := ⟨2 * i.val + 2, by omega⟩
  have h01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have h02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p0, p2] at this; omega
  have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
  have hsub : ∑ p : Fin (2 * k + 1), restriction k i p * f p =
      ∑ p ∈ ({p0, p1, p2} : Finset (Fin (2 * k + 1))), restriction k i p * f p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hv0 : p.val ≠ 2 * i.val := fun h => hp.1 (Fin.ext h)
    have hv1 : p.val ≠ 2 * i.val + 1 := fun h => hp.2.1 (Fin.ext h)
    have hv2 : p.val ≠ 2 * i.val + 2 := fun h => hp.2.2 (Fin.ext h)
    simp [restriction, hv0, hv1, hv2]
  rw [hsub]
  have hnot0 : p0 ∉ ({p1, p2} : Finset (Fin (2 * k + 1))) := by simp [h01, h02]
  have hnot1 : p1 ∉ ({p2} : Finset (Fin (2 * k + 1))) := by simp [h12]
  rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton]
  have hr0 : restriction k i p0 = 1 / 4 := by simp [restriction, p0]
  have hr1 : restriction k i p1 = 1 / 2 := by simp [restriction, p1]
  have hr2 : restriction k i p2 = 1 / 4 := by simp [restriction, p2]
  rw [hr0, hr1, hr2]
  dsimp [p0, p1, p2]
  ring

private lemma prolongation_sum (k : ℕ) (j : Fin k) (f : Fin (2 * k + 1) → ℝ) :
    2 * ∑ q : Fin (2 * k + 1), f q * prolongation k q j =
      f ⟨2 * j.val, by omega⟩ + 2 * f ⟨2 * j.val + 1, by omega⟩ + f ⟨2 * j.val + 2, by omega⟩ := by
  have h : ∑ q : Fin (2 * k + 1), f q * prolongation k q j =
      2 * ∑ q : Fin (2 * k + 1), restriction k j q * f q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp [prolongation]
    ring
  rw [h, ← mul_assoc]
  norm_num
  exact restriction_sum k j f

private lemma eight_galerkin_apply (k : ℕ)
    (M : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (i j : Fin k) :
    8 * galerkin k M i j =
      (M ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩
        + 2 * M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        + M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 2, by omega⟩)
      + 2 * (M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩
        + 2 * M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        + M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩)
      + (M ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val, by omega⟩
        + 2 * M ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val + 1, by omega⟩
        + M ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val + 2, by omega⟩) := by
  have h1 : galerkin k M i j =
      ∑ p : Fin (2 * k + 1), restriction k i p * (∑ q : Fin (2 * k + 1), M p q * prolongation k q j) := by
    simp only [galerkin, Matrix.mul_apply]
    rw [show (∑ q : Fin (2 * k + 1), (∑ p : Fin (2 * k + 1), restriction k i p * M p q) * prolongation k q j)
        = ∑ q : Fin (2 * k + 1), ∑ p : Fin (2 * k + 1), restriction k i p * M p q * prolongation k q j
        by apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_mul]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [h1]
  have h2 : 8 * ∑ p : Fin (2 * k + 1), restriction k i p *
        (∑ q : Fin (2 * k + 1), M p q * prolongation k q j) =
      4 * ∑ p : Fin (2 * k + 1), restriction k i p *
        (2 * ∑ q : Fin (2 * k + 1), M p q * prolongation k q j) := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h2, restriction_sum]
  simp only [prolongation_sum]

private lemma prolongation_mulVec_apply (k : ℕ) (v : Fin k → ℝ) (p : Fin (2 * k + 1)) :
    (prolongation k).mulVec v p =
      if h : p.val % 2 = 1 then v ⟨p.val / 2, by omega⟩
      else (if h1 : 0 < p.val then v ⟨p.val / 2 - 1, by omega⟩ else 0) / 2
        + (if h2 : p.val < 2 * k then v ⟨p.val / 2, by omega⟩ else 0) / 2 := by
  simp only [Matrix.mulVec, dotProduct, prolongation, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  by_cases hodd : p.val % 2 = 1
  · rw [dif_pos hodd]
    let j0 : Fin k := ⟨p.val / 2, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have hp : p.val = 2 * j0.val + 1 := by dsimp [j0]; omega
      simp only [restriction, hp, show 2 * j0.val + 1 ≠ 2 * j0.val by omega, if_false, if_true]
      have hj0 : (⟨(2 * j0.val + 1) / 2, by omega⟩ : Fin k) = j0 := Fin.ext (by dsimp; omega)
      rw [hj0]; norm_num
    · intro j _ hne
      have hv : j.val ≠ p.val / 2 := fun h => hne (Fin.ext h)
      have h0 : p.val ≠ 2 * j.val := by omega
      have h1 : p.val ≠ 2 * j.val + 1 := by omega
      have h2 : p.val ≠ 2 * j.val + 2 := by omega
      simp [restriction, h0, h1, h2]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · rw [dif_neg hodd]
    by_cases hpos : 0 < p.val
    · rw [dif_pos hpos]
      by_cases hlt : p.val < 2 * k
      · rw [dif_pos hlt]
        let jL : Fin k := ⟨p.val / 2 - 1, by omega⟩
        let jR : Fin k := ⟨p.val / 2, by omega⟩
        have hLR : jL ≠ jR := fun h => by
          have := congrArg Fin.val h; dsimp [jL, jR] at this; omega
        have hsub : ∑ j : Fin k, 2 * restriction k j p * v j =
            ∑ j ∈ ({jL, jR} : Finset (Fin k)), 2 * restriction k j p * v j := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hvL : j.val ≠ p.val / 2 - 1 := fun h => hj.1 (Fin.ext h)
          have hvR : j.val ≠ p.val / 2 := fun h => hj.2 (Fin.ext h)
          have h0 : p.val ≠ 2 * j.val := by omega
          have h1 : p.val ≠ 2 * j.val + 1 := by omega
          have h2 : p.val ≠ 2 * j.val + 2 := by omega
          simp [restriction, h0, h1, h2]
        rw [hsub, Finset.sum_pair hLR]
        have hL2 : p.val = 2 * jL.val + 2 := by dsimp [jL]; omega
        have hL0 : p.val ≠ 2 * jL.val := by omega
        have hL1 : p.val ≠ 2 * jL.val + 1 := by omega
        have hR0 : p.val = 2 * jR.val := by dsimp [jR]; omega
        have hrL : restriction k jL p = 1 / 4 := by
          dsimp only [restriction]; rw [if_neg hL0, if_neg hL1, if_pos hL2]
        have hrR : restriction k jR p = 1 / 4 := by
          dsimp only [restriction]; rw [if_pos hR0]
        rw [hrL, hrR]
        change (2 * (1 / 4 : ℝ)) * v jL + (2 * (1 / 4 : ℝ)) * v jR = v jL / 2 + v jR / 2
        ring
      · rw [dif_neg hlt]
        have hp_lt := p.isLt
        let jL : Fin k := ⟨p.val / 2 - 1, by omega⟩
        rw [Finset.sum_eq_single jL]
        · have hp : p.val = 2 * jL.val + 2 := by dsimp [jL]; omega
          have h0 : p.val ≠ 2 * jL.val := by omega
          have h1 : p.val ≠ 2 * jL.val + 1 := by omega
          have hrL : restriction k jL p = 1 / 4 := by
            dsimp only [restriction]; rw [if_neg h0, if_neg h1, if_pos hp]
          rw [hrL]
          change (2 * (1 / 4 : ℝ)) * v jL = v jL / 2 + 0 / 2
          ring
        · intro j _ hne
          have hv : j.val ≠ p.val / 2 - 1 := fun h => hne (Fin.ext h)
          have h0 : p.val ≠ 2 * j.val := by omega
          have h1 : p.val ≠ 2 * j.val + 1 := by omega
          have h2 : p.val ≠ 2 * j.val + 2 := by omega
          simp [restriction, h0, h1, h2]
        · intro h; exact absurd (Finset.mem_univ jL) h
    · rw [dif_neg hpos]
      by_cases hlt : p.val < 2 * k
      · rw [dif_pos hlt]
        have hk : 0 < k := by omega
        let jR : Fin k := ⟨p.val / 2, by omega⟩
        rw [Finset.sum_eq_single jR]
        · have hp : p.val = 2 * jR.val := by dsimp [jR]; omega
          simp only [restriction, hp, if_true]
          have hJR : (⟨2 * jR.val / 2, by omega⟩ : Fin k) = jR := Fin.ext (by dsimp; omega)
          rw [hJR]; ring
        · intro j _ hne
          have hv : j.val ≠ p.val / 2 := fun h => hne (Fin.ext h)
          have h0 : p.val ≠ 2 * j.val := by omega
          have h1 : p.val ≠ 2 * j.val + 1 := by omega
          have h2 : p.val ≠ 2 * j.val + 2 := by omega
          simp [restriction, h0, h1, h2]
        · intro h; exact absurd (Finset.mem_univ jR) h
      · rw [dif_neg hlt]
        have hk0 : k = 0 := by omega
        subst hk0
        simp

private lemma prolongation_injective (k : ℕ) : Function.Injective (prolongation k).mulVec := by
  intro u v huv
  funext j
  have h := congrFun huv ⟨2 * j.val + 1, by omega⟩
  simp only [prolongation_mulVec_apply] at h
  have hodd : (2 * j.val + 1) % 2 = 1 := by omega
  rw [dif_pos hodd, dif_pos hodd] at h
  have hj : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  rwa [hj] at h

private lemma galerkin_eq_half_ptap (k : ℕ)
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) :
    galerkin k A = (1 / 2 : ℝ) • ((prolongation k).transpose * A * prolongation k) := by
  ext i j
  simp only [galerkin, prolongation, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_smul, Matrix.transpose_transpose]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  ring

private lemma parent_toeplitz :
    ∀ (n N : ℕ) (a : ℤ → ℝ) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ),
      (∀ p q : Fin (2 * n + 1), p.val < N → q.val < N → M p q = a ((q.val : ℤ) - (p.val : ℤ))) →
      ∀ i j : Fin n, 2 * i.val + 2 < N → 2 * j.val + 2 < N →
        8 * galerkin n M i j =
          a (2 * ((j.val : ℤ) - (i.val : ℤ)) - 2) + 4 * a (2 * ((j.val : ℤ) - (i.val : ℤ)) - 1)
            + 6 * a (2 * ((j.val : ℤ) - (i.val : ℤ)))
            + 4 * a (2 * ((j.val : ℤ) - (i.val : ℤ)) + 1) + a (2 * ((j.val : ℤ) - (i.val : ℤ)) + 2) := by
  intro n N a M hM i j hi hj
  rw [eight_galerkin_apply]
  have hr := fun (u v : ℕ) (hu : u < 2 * n + 1) (hv : v < 2 * n + 1) (huN : u < N) (hvN : v < N) =>
    hM ⟨u, hu⟩ ⟨v, hv⟩ huN hvN
  rw [hr (2 * i.val) (2 * j.val) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val) (2 * j.val + 1) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val) (2 * j.val + 2) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val + 1) (2 * j.val) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val + 1) (2 * j.val + 1) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val + 1) (2 * j.val + 2) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val + 2) (2 * j.val) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val + 2) (2 * j.val + 1) (by omega) (by omega) (by omega) (by omega),
      hr (2 * i.val + 2) (2 * j.val + 2) (by omega) (by omega) (by omega) (by omega)]
  dsimp only
  rw [show ((2 * j.val : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) by push_cast; ring,
      show ((2 * j.val + 1 : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) + 1 by push_cast; ring,
      show ((2 * j.val + 2 : ℕ) : ℤ) - ((2 * i.val : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) + 2 by push_cast; ring,
      show ((2 * j.val : ℕ) : ℤ) - ((2 * i.val + 1 : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) - 1 by push_cast; ring,
      show ((2 * j.val + 1 : ℕ) : ℤ) - ((2 * i.val + 1 : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) by push_cast; ring,
      show ((2 * j.val + 2 : ℕ) : ℤ) - ((2 * i.val + 1 : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) + 1 by push_cast; ring,
      show ((2 * j.val : ℕ) : ℤ) - ((2 * i.val + 2 : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) - 2 by push_cast; ring,
      show ((2 * j.val + 1 : ℕ) : ℤ) - ((2 * i.val + 2 : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) - 1 by push_cast; ring,
      show ((2 * j.val + 2 : ℕ) : ℤ) - ((2 * i.val + 2 : ℕ) : ℤ) = 2 * ((j.val : ℤ) - (i.val : ℤ)) by push_cast; ring]
  ring

private lemma csf_AA (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : r.val < Nk) (hs : s.val < Nk) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = a ((s.val : ℤ) - (r.val : ℤ)) := by
  simp [crossSplitFine, hr, hs]

private lemma csf_Ap (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : r.val < Nk) (hs : s.val = Nk) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = pvec (r.val + 1) := by
  simp [crossSplitFine, hr, hs]

private lemma csf_AB (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : r.val < Nk) (hs : Nk < s.val) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s =
      b ((s.val : ℤ) - (Nk + 1 : ℤ) - (r.val : ℤ)) := by
  simp [crossSplitFine, hr, show ¬ s.val < Nk by omega, show s.val ≠ Nk by omega]

private lemma csf_q (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : r.val = Nk) (hs : s.val < Nk) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = qvec (s.val + 1) := by
  simp [crossSplitFine, hr, hs]

private lemma csf_o (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : r.val = Nk) (hs : s.val = Nk) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = o := by
  simp [crossSplitFine, hr, hs]

private lemma csf_z (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : r.val = Nk) (hs : Nk < s.val) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = zetavec (s.val - Nk) := by
  simp [crossSplitFine, hr, show ¬ s.val < Nk by omega, show s.val ≠ Nk by omega]

private lemma csf_C (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : Nk < r.val) (hs : s.val < Nk) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s =
      c ((s.val : ℤ) - ((r.val : ℤ) - (Nk + 1 : ℤ))) := by
  simp [crossSplitFine, show ¬ r.val < Nk by omega, show r.val ≠ Nk by omega, hs]

private lemma csf_xi (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : Nk < r.val) (hs : s.val = Nk) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = xivec (r.val - Nk) := by
  simp [crossSplitFine, show ¬ r.val < Nk by omega, show r.val ≠ Nk by omega, hs]

private lemma csf_D (Nk : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ)
    (r s : Fin (2 * Nk + 1)) (hr : Nk < r.val) (hs : Nk < s.val) :
    crossSplitFine Nk a b c d pvec qvec xivec zetavec o r s = d ((s.val : ℤ) - (r.val : ℤ)) := by
  simp [crossSplitFine, show ¬ r.val < Nk by omega, show r.val ≠ Nk by omega,
    show ¬ s.val < Nk by omega, show s.val ≠ Nk by omega]

private lemma lemma_3_1_corrected :
    ∀ (m : ℕ) (a b c d : ℤ → ℝ) (pvec qvec xivec zetavec : ℕ → ℝ) (o : ℝ),
      1 ≤ m →
      let Nk := 2 * m + 1
      let G := (8 : ℝ) • galerkin Nk (crossSplitFine Nk a b c d pvec qvec xivec zetavec o)
      (∀ i j : Fin m,
        let diff : ℤ := (j.val : ℤ) - (i.val : ℤ)
        G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
          a (2 * diff - 2) + 4 * a (2 * diff - 1) + 6 * a (2 * diff)
            + 4 * a (2 * diff + 1) + a (2 * diff + 2) ∧
        G ⟨i.val, by omega⟩ ⟨m + 1 + j.val, by omega⟩ =
          b (2 * diff - 2) + 4 * b (2 * diff - 1) + 6 * b (2 * diff)
            + 4 * b (2 * diff + 1) + b (2 * diff + 2) ∧
        G ⟨m + 1 + i.val, by omega⟩ ⟨j.val, by omega⟩ =
          c (2 * diff - 2) + 4 * c (2 * diff - 1) + 6 * c (2 * diff)
            + 4 * c (2 * diff + 1) + c (2 * diff + 2) ∧
        G ⟨m + 1 + i.val, by omega⟩ ⟨m + 1 + j.val, by omega⟩ =
          d (2 * diff - 2) + 4 * d (2 * diff - 1) + 6 * d (2 * diff)
            + 4 * d (2 * diff + 1) + d (2 * diff + 2)) ∧
      (∀ i : Fin m,
        let ii : ℕ := i.val + 1
        G ⟨i.val, by omega⟩ ⟨m, by omega⟩ =
          (a ((Nk : ℤ) - 2 * ii + 1) + 2 * a ((Nk : ℤ) - 2 * ii) + a ((Nk : ℤ) - 2 * ii - 1))
            + 2 * (pvec (2 * ii - 1) + 2 * pvec (2 * ii) + pvec (2 * ii + 1))
            + (b (-2 * (ii : ℤ) + 2) + 2 * b (-2 * (ii : ℤ) + 1) + b (-2 * (ii : ℤ))) ∧
        G ⟨m, by omega⟩ ⟨i.val, by omega⟩ =
          (a (-(Nk : ℤ) + 2 * ii - 1) + 2 * a (-(Nk : ℤ) + 2 * ii) + a (-(Nk : ℤ) + 2 * ii + 1))
            + 2 * (qvec (2 * ii - 1) + 2 * qvec (2 * ii) + qvec (2 * ii + 1))
            + (c (2 * (ii : ℤ) - 2) + 2 * c (2 * (ii : ℤ) - 1) + c (2 * (ii : ℤ))) ∧
        G ⟨m + 1 + i.val, by omega⟩ ⟨m, by omega⟩ =
          (c ((Nk : ℤ) - 2 * ii + 1) + 2 * c ((Nk : ℤ) - 2 * ii) + c ((Nk : ℤ) - 2 * ii - 1))
            + 2 * (xivec (2 * ii - 1) + 2 * xivec (2 * ii) + xivec (2 * ii + 1))
            + (d (-2 * (ii : ℤ) + 2) + 2 * d (-2 * (ii : ℤ) + 1) + d (-2 * (ii : ℤ))) ∧
        G ⟨m, by omega⟩ ⟨m + 1 + i.val, by omega⟩ =
          (b (-(Nk : ℤ) + 2 * ii - 1) + 2 * b (-(Nk : ℤ) + 2 * ii) + b (-(Nk : ℤ) + 2 * ii + 1))
            + 2 * (zetavec (2 * ii - 1) + 2 * zetavec (2 * ii) + zetavec (2 * ii + 1))
            + (d (2 * (ii : ℤ) - 2) + 2 * d (2 * (ii : ℤ) - 1) + d (2 * (ii : ℤ)))) ∧
      G ⟨m, by omega⟩ ⟨m, by omega⟩ =
        (a 0 + 2 * pvec Nk + b (1 - (Nk : ℤ)))
          + 2 * (qvec Nk + 2 * o + zetavec 1)
          + (c ((Nk : ℤ) - 1) + 2 * xivec 1 + d 0) := by
  intro m a b c d pvec qvec xivec zetavec o hm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      dsimp only; push_cast; ring_nf
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      dsimp only; push_cast; ring_nf
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      dsimp only; push_cast; ring_nf
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      dsimp only; push_cast; ring_nf
  · intro i
    have hi := i.isLt
    have h1 : 2 * (i.val + 1) - 1 = 2 * i.val + 1 := by omega
    have h2 : 2 * (i.val + 1) = 2 * i.val + 2 := by omega
    have h3 : 2 * (i.val + 1) + 1 = 2 * i.val + 3 := by omega
    have h4 : 2 * (m + 1 + i.val) - (2 * m + 1) = 2 * i.val + 1 := by omega
    have h5 : 2 * (m + 1 + i.val) + 1 - (2 * m + 1) = 2 * i.val + 2 := by omega
    have h6 : 2 * (m + 1 + i.val) + 2 - (2 * m + 1) = 2 * i.val + 3 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_Ap _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_Ap _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_Ap _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      simp only [Fin.val_mk, h1, h2, h3]
      push_cast; ring_nf
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_q _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_q _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_q _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      simp only [Fin.val_mk, h1, h2, h3]
      push_cast; ring_nf
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_xi _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_xi _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_xi _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      simp only [Fin.val_mk, h1, h2, h3, h4, h5, h6]
      push_cast; ring_nf
    · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
      rw [csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_z _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_z _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_z _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
          csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
      simp only [Fin.val_mk, h1, h2, h3, h4, h5, h6]
      push_cast; ring_nf
  · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
    rw [csf_AA _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_Ap _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_AB _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_q _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_o _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_z _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_C _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_xi _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega),
        csf_D _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp; try omega) (by dsimp; try omega)]
    have h7 : 2 * m + 2 - (2 * m + 1) = 1 := by omega
    simp only [Fin.val_mk, h7]
    push_cast; ring_nf

private lemma lemma_3_1_counterexamples :
    let z : ℤ → ℝ := fun _ => 0
    let zN : ℕ → ℝ := fun _ => 0
    let δ0 : ℤ → ℝ := fun t => if t = 0 then 1 else 0
    let δ3 : ℕ → ℝ := fun t => if t = 3 then 1 else 0
    ((8 : ℝ) • galerkin 3 (crossSplitFine 3 δ0 z z z zN zN zN zN 0)) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
      (δ0 1 + 2 * δ0 0 + δ0 (-1)) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z (-1) + z (-2)) ∧
    ((8 : ℝ) • galerkin 3 (crossSplitFine 3 δ0 z z z zN zN zN zN 0)) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠
      (δ0 (-1) + 2 * δ0 0 + δ0 1) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z 1 + z 2) ∧
    ((8 : ℝ) • galerkin 3 (crossSplitFine 3 z z z z δ3 zN zN zN 0)) ⟨1, by omega⟩ ⟨1, by omega⟩ ≠
      (z 0 + 2 * δ3 2 + z (-1)) + 2 * (zN 2 + 2 * (0 : ℝ) + zN 1) + (z 1 + 2 * zN 1 + z 0) ∧
    ((8 : ℝ) • galerkin 3 (crossSplitFine 3 z z δ0 z zN zN zN zN 0)) ⟨2, by omega⟩ ⟨1, by omega⟩ ≠
      (δ0 1 + 2 * δ0 0 + δ0 (-1)) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z (-1) + z (-2)) ∧
    ((8 : ℝ) • galerkin 3 (crossSplitFine 3 z δ0 z z zN zN zN zN 0)) ⟨1, by omega⟩ ⟨2, by omega⟩ ≠
      (δ0 (-1) + 2 * δ0 0 + δ0 1) + 2 * (zN 1 + 2 * zN 2 + zN 3) + (z 0 + 2 * z 1 + z 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply]
    simp only [crossSplitFine]
    norm_num

private def ex1M (r s : Fin 15) : ℤ :=
  if (r.val < 7) ≠ (s.val < 7) then 1 else if r.val = s.val then 1 else 0

private def ex1G (i j : Fin 7) : ℤ :=
  (ex1M ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩
    + 2 * ex1M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
    + ex1M ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 2, by omega⟩)
  + 2 * (ex1M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩
    + 2 * ex1M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩
    + ex1M ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩)
  + (ex1M ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val, by omega⟩
    + 2 * ex1M ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val + 1, by omega⟩
    + ex1M ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val + 2, by omega⟩)

private def ex1E (i j : Fin 7) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 6  | 0, 1 => 1  | 0, 2 => 0  | 0, 3 => 12 | 0, 4 => 16 | 0, 5 => 16 | 0, 6 => 16
  | 1, 0 => 1  | 1, 1 => 6  | 1, 2 => 1  | 1, 3 => 12 | 1, 4 => 16 | 1, 5 => 16 | 1, 6 => 16
  | 2, 0 => 0  | 2, 1 => 1  | 2, 2 => 6  | 2, 3 => 13 | 2, 4 => 16 | 2, 5 => 16 | 2, 6 => 16
  | 3, 0 => 12 | 3, 1 => 12 | 3, 2 => 13 | 3, 3 => 12 | 3, 4 => 5  | 3, 5 => 4  | 3, 6 => 4
  | 4, 0 => 16 | 4, 1 => 16 | 4, 2 => 16 | 4, 3 => 5  | 4, 4 => 6  | 4, 5 => 1  | 4, 6 => 0
  | 5, 0 => 16 | 5, 1 => 16 | 5, 2 => 16 | 5, 3 => 4  | 5, 4 => 1  | 5, 5 => 6  | 5, 6 => 1
  | 6, 0 => 16 | 6, 1 => 16 | 6, 2 => 16 | 6, 3 => 4  | 6, 4 => 0  | 6, 5 => 1  | 6, 6 => 6
  | _, _ => 0

private lemma ex1G_eq_ex1E : ∀ i j : Fin 7, ex1G i j = ex1E i j := by decide

private lemma example_3_1 :
    (8 : ℝ) • galerkin 7
      (fun r s => if (r.val < 7) ≠ (s.val < 7) then 1 else if r.val = s.val then 1 else 0) =
      example1Expected := by
  let M : Matrix (Fin (2 * 7 + 1)) (Fin (2 * 7 + 1)) ℝ :=
    fun r s => if (r.val < 7) ≠ (s.val < 7) then 1 else if r.val = s.val then 1 else 0
  have hm : ∀ r s : Fin 15, M r s = (ex1M r s : ℝ) := by
    intro r s; dsimp [M, ex1M]; split_ifs <;> norm_num
  have he : ∀ i j : Fin 7, example1Expected i j = (ex1E i j : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> (dsimp only [example1Expected, ex1E, Matrix.of_apply]; norm_num)
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, eight_galerkin_apply 7 M i j, he]
  simp only [hm]
  have hcast : ((ex1G i j : ℤ) : ℝ) = (ex1E i j : ℝ) := congrArg (fun x : ℤ => (x : ℝ)) (ex1G_eq_ex1E i j)
  rw [← hcast]
  dsimp only [ex1G]
  push_cast; ring

end GridTransfer

section AbstractTGM

private lemma isSymm_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hA.isHermitian

private lemma diag_pos_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (i : Fin k) : 0 < A i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin k → ℝ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hne
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hpos

private lemma energySq_nonneg_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (v : Fin k → ℝ) : 0 ≤ energySq A v := by
  by_cases hv : v = 0
  · subst hv; simp [energySq]
  · exact le_of_lt (by simpa [energySq] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv)

private lemma energySq_pos_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {v : Fin k → ℝ} (hv : v ≠ 0) : 0 < energySq A v := by
  simpa [energySq] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv

private lemma dotProduct_mulVec_symm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hS : A.IsSymm)
    (u v : Fin k → ℝ) : dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hij : A i j = A j i := by
    have := congrFun (congrFun hS j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

private lemma energySq_diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    energySq (diagPart A) v = ∑ i : Fin k, A i i * (v i) ^ 2 := by
  simp only [energySq, diagPart, dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma energySq_jacobiStep {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    {η₀ ω η : ℝ} (hω0 : 0 < ω) (hη : η ≤ ω * (2 - ω * η₀))
    (hη₀ : ∀ z : Fin k → ℝ, energySq A z ≤ η₀ * energySq (diagPart A) z)
    (ν : Fin k → ℝ) :
    energySq A (jacobiStep A ω ν) ≤
      energySq A ν - η * ∑ i : Fin k, (A.mulVec ν i) ^ 2 / A i i := by
  have hS := isSymm_of_posDef hA
  have hD : ∀ i, 0 < A i i := diag_pos_of_posDef hA
  let r : Fin k → ℝ := A.mulVec ν
  let z : Fin k → ℝ := fun i => r i / A i i
  have hstep : jacobiStep A ω ν = ν - ω • z := by
    funext i; simp [jacobiStep, r, z]
  have hSsum : 0 ≤ ∑ i : Fin k, (r i) ^ 2 / A i i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hD i))
  have hzr : dotProduct z r = ∑ i : Fin k, (r i) ^ 2 / A i i := by
    simp only [dotProduct, z]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hzDz : energySq (diagPart A) z = ∑ i : Fin k, (r i) ^ 2 / A i i := by
    rw [energySq_diagPart]
    apply Finset.sum_congr rfl
    intro i _
    have hne : A i i ≠ 0 := (hD i).ne'
    dsimp [z]
    field_simp [hne]
  have hexp : energySq A (ν - ω • z) =
      energySq A ν - 2 * ω * dotProduct z r + ω ^ 2 * energySq A z := by
    simp only [energySq, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_mulVec_symm hS ν z]
    have : dotProduct z (A.mulVec ν) = dotProduct z r := rfl
    rw [this]
    ring
  rw [hstep, hexp, hzr]
  have hb := hη₀ z
  rw [hzDz] at hb
  have hω2 : 0 ≤ ω ^ 2 := sq_nonneg ω
  nlinarith only [hb, hω2, hη, hSsum]

private lemma ptap_posDef {k n : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {P : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) :
    (P.transpose * A * P).PosDef := by
  have hS := isSymm_of_posDef hA
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · change (P.transpose * A * P).transpose = P.transpose * A * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS, Matrix.mul_assoc]
  · intro v hv
    have hPv : P.mulVec v ≠ 0 := fun h => hv (hP (by simpa [Matrix.mulVec_zero] using h))
    have heq : star v ⬝ᵥ (P.transpose * A * P).mulVec v = energySq A (P.mulVec v) := by
      simp only [star_trivial, energySq]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [heq]
    exact energySq_pos_of_posDef hA hPv

private lemma abstract_tgm :
    ∀ (k n : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) (η₀ ω η : ℝ),
      A.PosDef → 0 < η₀ → 0 < ω → ω < 2 / η₀ → η ≤ ω * (2 - ω * η₀) →
      (∀ z : Fin k → ℝ, energySq A z ≤ η₀ * energySq (diagPart A) z) →
      (∀ ν : Fin k → ℝ,
        energySq A (jacobiStep A ω ν) ≤
          energySq A ν - η * ∑ i : Fin k, (A.mulVec ν i) ^ 2 / A i i) ∧
      (∀ (P : Matrix (Fin k) (Fin n) ℝ) (μ : ℝ),
        Function.Injective P.mulVec → 0 < η → 0 < μ →
        (∀ ν : Fin k → ℝ, ∃ v : Fin n → ℝ, energySq (diagPart A) (ν - P.mulVec v) ≤ μ * energySq A ν) →
        ((∃ ν : Fin k → ℝ, coarseCorr A P ν ≠ 0) → η ≤ μ) ∧
        (∀ ν : Fin k → ℝ,
          Real.sqrt (energySq A (jacobiStep A ω (coarseCorr A P ν))) ≤
            Real.sqrt (1 - η / μ) * Real.sqrt (energySq A ν))) := by
  intro k n A η₀ ω η hA hη₀_pos hω_pos hω_lt hη_le hη₀
  have hsmooth := fun ν => energySq_jacobiStep hA hω_pos hη_le hη₀ ν
  refine ⟨hsmooth, ?_⟩
  intro P μ hP hη_pos hμ_pos happrox
  have hS := isSymm_of_posDef hA
  have hD : ∀ i, 0 < A i i := diag_pos_of_posDef hA
  have hAc := ptap_posDef hA hP
  have hAc_inv : (P.transpose * A * P) * (P.transpose * A * P)⁻¹ = 1 := by
    apply Matrix.mul_nonsing_inv
    exact (isUnit_iff_ne_zero.mpr (ne_of_gt hAc.det_pos))
  have horth : ∀ ν : Fin k → ℝ, P.transpose.mulVec (A.mulVec (coarseCorr A P ν)) = 0 := by
    intro ν
    let w := (P.transpose * A * P)⁻¹.mulVec (P.transpose.mulVec (A.mulVec ν))
    change P.transpose.mulVec (A.mulVec (ν - P.mulVec w)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    have hmul : P.transpose.mulVec (A.mulVec (P.mulVec w)) =
        ((P.transpose * A * P) * (P.transpose * A * P)⁻¹).mulVec
          (P.transpose.mulVec (A.mulVec ν)) := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, hAc_inv, Matrix.one_mulVec, sub_self]
  have hproj_le : ∀ ν : Fin k → ℝ, energySq A (coarseCorr A P ν) ≤ energySq A ν := by
    intro ν
    let e := coarseCorr A P ν
    let w := (P.transpose * A * P)⁻¹.mulVec (P.transpose.mulVec (A.mulVec ν))
    have hdecomp : ν = e + P.mulVec w := by dsimp [e, coarseCorr, w]; abel
    have hzero : dotProduct (P.mulVec w) (A.mulVec e) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h0 : P.transpose.mulVec (A.mulVec e) = 0 := horth ν
      rw [h0, zero_dotProduct]
    have hzero' : dotProduct e (A.mulVec (P.mulVec w)) = 0 := by
      rw [dotProduct_mulVec_symm hS e (P.mulVec w), hzero]
    have hnn : 0 ≤ energySq A (P.mulVec w) := energySq_nonneg_of_posDef hA _
    have hexp : energySq A ν = energySq A e + energySq A (P.mulVec w) := by
      rw [hdecomp]
      simp only [energySq, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
      rw [hzero, hzero']
      ring
    linarith only [hexp, hnn]
  have hkey : ∀ ν : Fin k → ℝ,
      let e := coarseCorr A P ν
      energySq A e ≤ μ * ∑ i : Fin k, (A.mulVec e i) ^ 2 / A i i := by
    intro ν
    dsimp only
    let e := coarseCorr A P ν
    obtain ⟨v, hv⟩ := happrox e
    have horth_e : dotProduct (P.mulVec v) (A.mulVec e) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [horth ν, zero_dotProduct]
    have heq : energySq A e = dotProduct (e - P.mulVec v) (A.mulVec e) := by
      simp only [energySq, sub_dotProduct, horth_e, sub_zero]
    have hcs_lhs : energySq A e =
        ∑ i : Fin k, (Real.sqrt (A i i) * (e - P.mulVec v) i) *
          (A.mulVec e i / Real.sqrt (A i i)) := by
      rw [heq]
      simp only [dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      have hsne : Real.sqrt (A i i) ≠ 0 := (Real.sqrt_pos.mpr (hD i)).ne'
      field_simp [hsne]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin k => Real.sqrt (A i i) * (e - P.mulVec v) i)
      (fun i : Fin k => A.mulVec e i / Real.sqrt (A i i))
    rw [← hcs_lhs] at hcs
    have hfac1 : ∑ i : Fin k, (Real.sqrt (A i i) * (e - P.mulVec v) i) ^ 2 =
        energySq (diagPart A) (e - P.mulVec v) := by
      rw [energySq_diagPart]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hD i))]
    have hfac2 : ∑ i : Fin k, (A.mulVec e i / Real.sqrt (A i i)) ^ 2 =
        ∑ i : Fin k, (A.mulVec e i) ^ 2 / A i i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow, Real.sq_sqrt (le_of_lt (hD i))]
    rw [hfac1, hfac2] at hcs
    have hSnn : 0 ≤ ∑ i : Fin k, (A.mulVec e i) ^ 2 / A i i :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hD i))
    have hsq : (energySq A e) ^ 2 ≤ μ * energySq A e * ∑ i : Fin k, (A.mulVec e i) ^ 2 / A i i := by
      nlinarith only [hcs, hv, hSnn]
    rcases lt_or_eq_of_le (energySq_nonneg_of_posDef hA e) with hpos | hz
    · nlinarith only [hsq, hpos]
    · rw [← hz]; exact mul_nonneg (le_of_lt hμ_pos) hSnn
  have hbound_e : ∀ ν : Fin k → ℝ,
      energySq A (jacobiStep A ω (coarseCorr A P ν)) ≤
        (1 - η / μ) * energySq A (coarseCorr A P ν) := by
    intro ν
    have hs := hsmooth (coarseCorr A P ν)
    have hk := hkey ν
    have hdiv : energySq A (coarseCorr A P ν) / μ ≤
        ∑ i : Fin k, (A.mulVec (coarseCorr A P ν) i) ^ 2 / A i i := by
      rwa [div_le_iff₀ hμ_pos, mul_comm]
    have hm : η * (energySq A (coarseCorr A P ν) / μ) ≤
        η * ∑ i : Fin k, (A.mulVec (coarseCorr A P ν) i) ^ 2 / A i i :=
      mul_le_mul_of_nonneg_left hdiv (le_of_lt hη_pos)
    have heq : energySq A (coarseCorr A P ν) - η * (energySq A (coarseCorr A P ν) / μ) =
        (1 - η / μ) * energySq A (coarseCorr A P ν) := by
      field_simp [hμ_pos.ne']
    linarith only [hs, hm, heq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ν, hν⟩
    have hpos : 0 < energySq A (coarseCorr A P ν) := energySq_pos_of_posDef hA hν
    have hnn : 0 ≤ energySq A (jacobiStep A ω (coarseCorr A P ν)) := energySq_nonneg_of_posDef hA _
    have hb := hbound_e ν
    have h1 : 0 ≤ 1 - η / μ := by nlinarith only [hpos, hnn, hb]
    have h2 : η / μ ≤ 1 := by linarith only [h1]
    exact (div_le_one hμ_pos).mp h2
  · intro ν
    by_cases he : coarseCorr A P ν = 0
    · have hj : jacobiStep A ω (coarseCorr A P ν) = 0 := by
        rw [he]; funext i; simp [jacobiStep]
      rw [hj]
      simp [energySq]
      positivity
    · have hpos : 0 < energySq A (coarseCorr A P ν) := energySq_pos_of_posDef hA he
      have hnn : 0 ≤ energySq A (jacobiStep A ω (coarseCorr A P ν)) := energySq_nonneg_of_posDef hA _
      have hb := hbound_e ν
      have hcoef : 0 ≤ 1 - η / μ := by nlinarith only [hpos, hnn, hb]
      have htot : energySq A (jacobiStep A ω (coarseCorr A P ν)) ≤
          (1 - η / μ) * energySq A ν :=
        le_trans hb (mul_le_mul_of_nonneg_left (hproj_le ν) hcoef)
      calc
        Real.sqrt (energySq A (jacobiStep A ω (coarseCorr A P ν)))
            ≤ Real.sqrt ((1 - η / μ) * energySq A ν) := Real.sqrt_le_sqrt htot
        _ = Real.sqrt (1 - η / μ) * Real.sqrt (energySq A ν) := Real.sqrt_mul hcoef _

end AbstractTGM

section LaplacianPosDef

private lemma sum_sin_cos_telescope (l : ℕ) (φ : ℝ) :
    2 * Real.sin φ * ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ) =
      Real.sin ((2 * (l : ℝ) + 1) * φ) - Real.sin φ := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext j; simp; omega,
        Finset.sum_insert (by simp)]
    have hstep : 2 * Real.sin φ * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * φ) =
        Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * φ) - Real.sin ((2 * (n : ℝ) + 1) * φ) := by
      have ha : (2 * ((n + 1 : ℕ) : ℝ) + 1) * φ = 2 * ((n + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
      have hb : (2 * (n : ℝ) + 1) * φ = 2 * ((n + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [mul_add, ih, hstep]
    ring

private lemma sum_alt_cos_telescope (l : ℕ) (ψ : ℝ) :
    2 * Real.cos ψ * ∑ j ∈ Finset.Icc 1 l, (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * ψ) =
      (-1 : ℝ) ^ l * Real.cos ((2 * (l : ℝ) + 1) * ψ) - Real.cos ψ := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext j; simp; omega,
        Finset.sum_insert (by simp)]
    have hstep : 2 * Real.cos ψ * ((-1 : ℝ) ^ (n + 1) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * ψ)) =
        (-1 : ℝ) ^ (n + 1) * Real.cos ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ψ)
          - (-1 : ℝ) ^ n * Real.cos ((2 * (n : ℝ) + 1) * ψ) := by
      have ha : (2 * ((n + 1 : ℕ) : ℝ) + 1) * ψ = 2 * ((n + 1 : ℕ) : ℝ) * ψ + ψ := by push_cast; ring
      have hb : (2 * (n : ℝ) + 1) * ψ = 2 * ((n + 1 : ℕ) : ℝ) * ψ - ψ := by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub, pow_succ]
      ring
    rw [mul_add, ih, hstep]
    ring

private lemma sum_sq_Icc (l : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ 2 = (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext j; simp; omega,
        Finset.sum_insert (by simp), mul_add, ih]
    push_cast
    ring

private lemma sin_sq_sum_ge_aux {l : ℕ} (hl : 1 ≤ l) {φ : ℝ} (h0 : 0 ≤ φ) (hpi : φ ≤ Real.pi / 2) :
    (l : ℝ) / 2 * Real.sin φ ^ 2 ≤ ∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * φ) ^ 2 := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp
  by_cases hl1 : l = 1
  · subst hl1; simp; nlinarith only [sq_nonneg (Real.sin φ)]
  have hl2 : 2 ≤ l := by omega
  have hconv : ∀ (l : ℕ) (φ : ℝ),
      ∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * φ) ^ 2 - (l : ℝ) / 2 * Real.sin φ ^ 2 =
        ((l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ)) / 2 := by
    intro l φ
    have h1 : ∀ j : ℕ, Real.sin ((j : ℝ) * φ) ^ 2 = (1 - Real.cos (2 * (j : ℝ) * φ)) / 2 := by
      intro j
      have hc := Real.cos_two_mul ((j : ℝ) * φ)
      have hs := Real.sin_sq_add_cos_sq ((j : ℝ) * φ)
      rw [show 2 * ((j : ℝ) * φ) = 2 * (j : ℝ) * φ by ring] at hc
      linarith only [hc, hs]
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    have hcard : ∑ _j ∈ Finset.Icc 1 l, (1 : ℝ) = (l : ℝ) := by simp
    rw [hcard]
    rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
    ring
  by_cases hquarter : φ ≤ Real.pi / 4
  · by_cases hsmall : φ ≤ Real.pi / (2 * (l : ℝ))
    · have hj_le : ∀ j ∈ Finset.Icc 1 l,
          (2 / Real.pi) ^ 2 * (j : ℝ) ^ 2 * Real.sin φ ^ 2 ≤ Real.sin ((j : ℝ) * φ) ^ 2 := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
        have harg_nn : 0 ≤ (j : ℝ) * φ := by positivity
        have harg_le : (j : ℝ) * φ ≤ Real.pi / 2 := by
          have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
          calc (j : ℝ) * φ ≤ (l : ℝ) * (Real.pi / (2 * (l : ℝ))) := by
                  gcongr
             _ = Real.pi / 2 := by field_simp [hlpos.ne']
        have hlb : 2 / Real.pi * ((j : ℝ) * φ) ≤ Real.sin ((j : ℝ) * φ) :=
          Real.mul_le_sin harg_nn harg_le
        have hsin_le : Real.sin φ ≤ φ := Real.sin_le h0
        have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
        have hcmp : 2 / Real.pi * (j : ℝ) * Real.sin φ ≤ Real.sin ((j : ℝ) * φ) := by
          have hcoef : 0 ≤ 2 / Real.pi * (j : ℝ) := by positivity
          nlinarith only [hlb, hsin_le, hcoef]
        have hnn : 0 ≤ 2 / Real.pi * (j : ℝ) * Real.sin φ := by positivity
        nlinarith only [hcmp, hnn]
      have hsum := Finset.sum_le_sum hj_le
      rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
      have hsq := sum_sq_Icc l
      have hcoef : (l : ℝ) / 2 ≤ (2 / Real.pi) ^ 2 * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ 2 := by
        have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
        have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith only [Real.pi_pos, hpi_lt]
        have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
        have hsum_val : ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ 2 =
            (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) / 6 := by linarith only [hsq]
        rw [hsum_val, div_pow]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        rw [show (2 : ℝ) ^ 2 / Real.pi ^ 2 * ((l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) / 6) =
            (l : ℝ) * (2 * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1)) / (3 * Real.pi ^ 2) by ring]
        rw [le_div_iff₀ (by positivity)]
        have hprod : 15 ≤ ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) := by nlinarith only [hl_r]
        nlinarith only [hpi_sq, hprod, hl_r]
      have hsin_sq : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
      nlinarith only [hsum, hcoef, hsin_sq]
    · push Not at hsmall
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
      have hsin_lb : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin h0 hpi
      have hlsin : 1 < (l : ℝ) * Real.sin φ := by
        have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
        have h1 : 1 / (l : ℝ) < 2 / Real.pi * φ := by
          have : Real.pi < (l : ℝ) * (2 * φ) := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (l : ℝ))).mp hsmall
            linarith only [this]
          have hpi_p := Real.pi_pos
          rw [div_lt_iff₀ hlpos]
          rw [show (2 : ℝ) / Real.pi * φ * (l : ℝ) = (l : ℝ) * (2 * φ) / Real.pi by ring]
          exact (one_lt_div hpi_p).mpr this
        have h2 : 1 / (l : ℝ) < Real.sin φ := lt_of_lt_of_le h1 hsin_lb
        have := (div_lt_iff₀ hlpos).mp h2
        linarith only [this]
      have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos φ ^ 2 := by
        have hc_ge : Real.cos (Real.pi / 4) ≤ Real.cos φ :=
          Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hquarter
        have hcv : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
        rw [hcv] at hc_ge
        have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
        nlinarith only [hc_ge, hnn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have htel := sum_sin_cos_telescope l φ
      have hsin_le1 : Real.sin ((2 * (l : ℝ) + 1) * φ) ≤ 1 := Real.sin_le_one _
      have hnum : 0 ≤ 2 * Real.sin φ *
          ((l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ)) := by
        rw [mul_sub, htel]
        have hl_nn : (0 : ℝ) ≤ (l : ℝ) := by positivity
        nlinarith only [hsin_le1, hlsin, hcos_sq, hsin_pos, hl_nn]
      have hdiff : 0 ≤ (l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ) := by
        nlinarith only [hnum, hsin_pos]
      have := hconv l φ
      linarith only [this, hdiff]
  · push Not at hquarter
    let ψ : ℝ := Real.pi / 2 - φ
    have hψ0 : 0 ≤ ψ := by dsimp [ψ]; linarith
    have hψ_le : ψ ≤ Real.pi / 4 := by dsimp [ψ]; linarith
    have hcos_eq : ∀ j : ℕ, Real.cos (2 * (j : ℝ) * φ) = (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * ψ) := by
      intro j
      have harg : 2 * (j : ℝ) * φ = (j : ℝ) * Real.pi - 2 * (j : ℝ) * ψ := by dsimp [ψ]; ring
      rw [harg, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      ring
    have hcosφ : Real.cos φ = Real.sin ψ := by
      dsimp [ψ]; rw [Real.sin_pi_div_two_sub]
    have hcosψ_lb : Real.sqrt 2 / 2 ≤ Real.cos ψ := by
      have hc := Real.strictAntiOn_cos.antitoneOn ⟨hψ0, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ_le
      rwa [Real.cos_pi_div_four] at hc
    have hcosψ_pos : 0 < Real.cos ψ := lt_of_lt_of_le (by positivity) hcosψ_lb
    have hcos_half : (1 / 2 : ℝ) ≤ Real.cos (ψ / 2) ^ 2 := by
      have hc := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (show ψ / 2 ≤ Real.pi / 4 by linarith)
      rw [Real.cos_pi_div_four] at hc
      have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
      nlinarith only [hc, hnn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsin_sq_rel : 2 * Real.sin (ψ / 2) ^ 2 ≤ Real.sin ψ ^ 2 := by
      have hd : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
        simpa [show 2 * (ψ / 2) = ψ by ring] using Real.sin_two_mul (ψ / 2)
      rw [hd]
      have hs := sq_nonneg (Real.sin (ψ / 2))
      nlinarith only [hcos_half, hs]
    have h1mcos : 1 - Real.cos ψ = 2 * Real.sin (ψ / 2) ^ 2 := by
      have hc := Real.cos_two_mul (ψ / 2)
      have hs := Real.sin_sq_add_cos_sq (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at hc
      linarith only [hc, hs]
    have htop : (-1 : ℝ) ^ l * Real.cos ((2 * (l : ℝ) + 1) * ψ) ≤ 1 := by
      have habs : |(-1 : ℝ) ^ l * Real.cos ((2 * (l : ℝ) + 1) * ψ)| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact Real.abs_cos_le_one _
      exact (abs_le.mp habs).2
    have hcoef_l : 1 ≤ (l : ℝ) * Real.cos ψ := by
      have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith only [hl_r, hcosψ_lb, hsq2]
    have htel := sum_alt_cos_telescope l ψ
    have hnum : 0 ≤ 2 * Real.cos ψ *
        ((l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ)) := by
      simp_rw [hcos_eq]
      rw [mul_sub, htel, hcosφ]
      have hs_nn : 0 ≤ Real.sin ψ ^ 2 := sq_nonneg _
      nlinarith only [htop, h1mcos, hsin_sq_rel, hcoef_l, hs_nn]
    have hdiff : 0 ≤ (l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ) := by
      nlinarith only [hnum, hcosψ_pos]
    have := hconv l φ
    linarith only [this, hdiff]

private lemma sin_sq_sum_pos_Ioo {l : ℕ} (hl : 2 ≤ l) {φ : ℝ} (h0 : 0 < φ) (hquarter : φ < Real.pi / 4) :
    (l : ℝ) / 2 * Real.sin φ ^ 2 < ∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * φ) ^ 2 := by
  have hconv :
      ∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * φ) ^ 2 - (l : ℝ) / 2 * Real.sin φ ^ 2 =
        ((l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ)) / 2 := by
    have h1 : ∀ j : ℕ, Real.sin ((j : ℝ) * φ) ^ 2 = (1 - Real.cos (2 * (j : ℝ) * φ)) / 2 := by
      intro j
      have hc := Real.cos_two_mul ((j : ℝ) * φ)
      have hs := Real.sin_sq_add_cos_sq ((j : ℝ) * φ)
      rw [show 2 * ((j : ℝ) * φ) = 2 * (j : ℝ) * φ by ring] at hc
      linarith only [hc, hs]
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    rw [show Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
    ring
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  by_cases hsmall : φ ≤ Real.pi / (2 * (l : ℝ))
  · have hj_le : ∀ j ∈ Finset.Icc 1 l,
        (2 / Real.pi) ^ 2 * (j : ℝ) ^ 2 * Real.sin φ ^ 2 ≤ Real.sin ((j : ℝ) * φ) ^ 2 := by
      intro j hj
      have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
      have harg_le : (j : ℝ) * φ ≤ Real.pi / 2 := by
        have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
        calc (j : ℝ) * φ ≤ (l : ℝ) * (Real.pi / (2 * (l : ℝ))) := by gcongr
           _ = Real.pi / 2 := by field_simp [hlpos.ne']
      have hlb : 2 / Real.pi * ((j : ℝ) * φ) ≤ Real.sin ((j : ℝ) * φ) :=
        Real.mul_le_sin (by positivity) harg_le
      have hsin_le : Real.sin φ ≤ φ := Real.sin_le (le_of_lt h0)
      have hcmp : 2 / Real.pi * (j : ℝ) * Real.sin φ ≤ Real.sin ((j : ℝ) * φ) := by
        have hcoef : 0 ≤ 2 / Real.pi * (j : ℝ) := by positivity
        nlinarith only [hlb, hsin_le, hcoef]
      have hnn : 0 ≤ 2 / Real.pi * (j : ℝ) * Real.sin φ := by positivity
      nlinarith only [hcmp, hnn]
    have hsum := Finset.sum_le_sum hj_le
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hsq := sum_sq_Icc l
    have hcoef : (l : ℝ) / 2 < (2 / Real.pi) ^ 2 * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ 2 := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith only [Real.pi_pos, hpi_lt]
      have hl_r : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      have hsum_val : ∑ j ∈ Finset.Icc 1 l, (j : ℝ) ^ 2 =
          (l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) / 6 := by linarith only [hsq]
      rw [hsum_val, div_pow]
      rw [show (2 : ℝ) ^ 2 / Real.pi ^ 2 * ((l : ℝ) * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) / 6) =
          (l : ℝ) * (2 * ((l : ℝ) + 1) * (2 * (l : ℝ) + 1)) / (3 * Real.pi ^ 2) by ring]
      rw [lt_div_iff₀ (by positivity)]
      have hprod : 15 ≤ ((l : ℝ) + 1) * (2 * (l : ℝ) + 1) := by nlinarith only [hl_r]
      nlinarith only [hpi_sq, hprod, hl_r]
    have hsin_sq : 0 < Real.sin φ ^ 2 := sq_pos_of_pos hsin_pos
    nlinarith only [hsum, hcoef, hsin_sq]
  · push Not at hsmall
    have hsin_lb : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin (le_of_lt h0) (by linarith [Real.pi_pos])
    have hlsin : 1 < (l : ℝ) * Real.sin φ := by
      have hlpos : (0 : ℝ) < (l : ℝ) := by positivity
      have hpi_lt : Real.pi < (l : ℝ) * (2 * φ) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (l : ℝ))).mp hsmall
        linarith only [this]
      have h1 : 1 / (l : ℝ) < 2 / Real.pi * φ := by
        rw [div_lt_iff₀ hlpos]
        rw [show (2 : ℝ) / Real.pi * φ * (l : ℝ) = (l : ℝ) * (2 * φ) / Real.pi by ring]
        exact (one_lt_div Real.pi_pos).mpr hpi_lt
      have h2 := (div_lt_iff₀ hlpos).mp (lt_of_lt_of_le h1 hsin_lb)
      linarith only [h2]
    have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos φ ^ 2 := by
      have hc_ge : Real.cos (Real.pi / 4) ≤ Real.cos φ :=
        Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt h0, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (le_of_lt hquarter)
      rw [Real.cos_pi_div_four] at hc_ge
      have hnn : 0 ≤ Real.sqrt 2 / 2 := by positivity
      nlinarith only [hc_ge, hnn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have htel := sum_sin_cos_telescope l φ
    have hsin_le1 : Real.sin ((2 * (l : ℝ) + 1) * φ) ≤ 1 := Real.sin_le_one _
    have hnum : 0 < 2 * Real.sin φ *
        ((l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ)) := by
      rw [mul_sub, htel]
      have hl_nn : (0 : ℝ) ≤ (l : ℝ) := by positivity
      nlinarith only [hsin_le1, hlsin, hcos_sq, hsin_pos, hl_nn]
    have hdiff : 0 < (l : ℝ) * Real.cos φ ^ 2 - ∑ j ∈ Finset.Icc 1 l, Real.cos (2 * (j : ℝ) * φ) := by
      nlinarith only [hnum, hsin_pos]
    linarith only [hconv, hdiff]

private lemma sin_sq_reduce (j : ℕ) (φ : ℝ) :
    ∃ φ' ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      Real.sin φ' ^ 2 = Real.sin φ ^ 2 ∧
      ∀ k : ℕ, Real.sin ((k : ℝ) * φ') ^ 2 = Real.sin ((k : ℝ) * φ) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let n : ℤ := ⌊φ / Real.pi⌋
  let r : ℝ := φ - (n : ℝ) * Real.pi
  have hr0 : 0 ≤ r := by
    have := Int.floor_le (φ / Real.pi)
    have := (le_div_iff₀ hpi).mp this
    dsimp [r]; linarith
  have hr1 : r ≤ Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    have := (div_lt_iff₀ hpi).mp this
    dsimp [r]; linarith
  have hshift : ∀ k : ℕ, Real.sin ((k : ℝ) * r) ^ 2 = Real.sin ((k : ℝ) * φ) ^ 2 := by
    intro k
    have harg : (k : ℝ) * r = (k : ℝ) * φ - ((k : ℤ) * n : ℤ) * Real.pi := by
      dsimp [r]; push_cast; ring
    rw [harg, Real.sin_sub_int_mul_pi]
    have hsq : ((-1 : ℝ) ^ ((k : ℤ) * n)) ^ 2 = 1 := by
      rcases Int.even_or_odd ((k : ℤ) * n) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht, show t + t = 2 * t by ring, zpow_mul]; norm_num
      · rw [ht, zpow_add_one₀ (by norm_num), zpow_mul]; norm_num
    rw [mul_pow, hsq, one_mul]
  by_cases hhalf : r ≤ Real.pi / 2
  · refine ⟨r, ⟨hr0, hhalf⟩, ?_, hshift⟩
    have := hshift 1; simpa using this
  · refine ⟨Real.pi - r, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h := hshift 1
      simp only [Nat.cast_one, one_mul] at h
      rw [Real.sin_pi_sub, h]
    · intro k
      have harg : (k : ℝ) * (Real.pi - r) = (k : ℝ) * Real.pi - (k : ℝ) * r := by ring
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (0 * Real.cos ((k : ℝ) * r) - (-1) ^ k * Real.sin ((k : ℝ) * r)) ^ 2
          = ((-1 : ℝ) ^ k) ^ 2 * Real.sin ((k : ℝ) * r) ^ 2 := by ring
        _ = Real.sin ((k : ℝ) * r) ^ 2 := by rw [hsq, one_mul]
        _ = Real.sin ((k : ℝ) * φ) ^ 2 := hshift k

private lemma laplacianSymbol_eq_sin {l : ℕ} (hl : 1 ≤ l) (θ : ℝ) :
    laplacianSymbol l θ =
      (8 / (l : ℝ)) * (∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * (θ / 2)) ^ 2
        - (l : ℝ) / 2 * Real.sin (θ / 2) ^ 2) := by
  unfold laplacianSymbol
  have h1 : ∀ j : ℕ, 2 - 2 * Real.cos ((j : ℝ) * θ) = 4 * Real.sin ((j : ℝ) * (θ / 2)) ^ 2 := by
    intro j
    have hc := Real.cos_two_mul ((j : ℝ) * (θ / 2))
    have hs := Real.sin_sq_add_cos_sq ((j : ℝ) * (θ / 2))
    rw [show 2 * ((j : ℝ) * (θ / 2)) = (j : ℝ) * θ by ring] at hc
    linarith only [hc, hs]
  have h2 : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2)
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith only [hc, hs]
  simp_rw [h1, h2]
  rw [← Finset.mul_sum]
  have hln : (l : ℝ) ≠ 0 := by positivity
  have hsum_eq : ∑ x ∈ Finset.Icc 1 l, Real.sin ((x : ℝ) * (θ / 2)) ^ 2 =
      ∑ x ∈ Finset.Icc 1 l, Real.sin (θ * (x : ℝ) / 2) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by congr 2; ring
  rw [hsum_eq]
  field_simp [hln]
  ring

private lemma laplacianSymbol_nonneg (l : ℕ) (hl : 1 ≤ l) (θ : ℝ) :
    0 ≤ laplacianSymbol l θ := by
  rw [laplacianSymbol_eq_sin hl]
  obtain ⟨φ', ⟨h0, hpi⟩, hs1, hsk⟩ := sin_sq_reduce 0 (θ / 2)
  have hge := sin_sq_sum_ge_aux hl h0 hpi
  rw [hs1] at hge
  have hsum_eq : ∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * φ') ^ 2 =
      ∑ j ∈ Finset.Icc 1 l, Real.sin ((j : ℝ) * (θ / 2)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => hsk j
  rw [hsum_eq] at hge
  have hcoef : 0 ≤ 8 / (l : ℝ) := by positivity
  exact mul_nonneg hcoef (sub_nonneg.mpr hge)

private lemma laplacianSymbol_pos_Ioo {l : ℕ} (hl : 2 ≤ l) {θ : ℝ}
    (h0 : 0 < θ) (hhi : θ < Real.pi / 2) : 0 < laplacianSymbol l θ := by
  rw [laplacianSymbol_eq_sin (by omega : 1 ≤ l)]
  have hlt := sin_sq_sum_pos_Ioo hl (show 0 < θ / 2 by linarith) (show θ / 2 < Real.pi / 4 by linarith)
  have hcoef : 0 < 8 / (l : ℝ) := by positivity
  exact mul_pos hcoef (sub_pos.mpr hlt)

private lemma laplacianSymbol_pi_even (l : ℕ) (hl : 1 ≤ l) (he : Even l) :
    laplacianSymbol l Real.pi = 0 := by
  obtain ⟨m, rfl⟩ := he
  unfold laplacianSymbol
  have hsum : ∑ j ∈ Finset.Icc 1 (m + m), (2 - 2 * Real.cos ((j : ℝ) * Real.pi)) = 4 * (m : ℝ) := by
    have hstep : ∀ k : ℕ,
        ∑ j ∈ Finset.Icc 1 (2 * k), (2 - 2 * Real.cos ((j : ℝ) * Real.pi)) = 4 * (k : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
        rw [show Finset.Icc 1 ((2 * n + 1) + 1) = insert (2 * n + 2) (Finset.Icc 1 (2 * n + 1)) by
              ext j; simp; omega,
            Finset.sum_insert (by simp)]
        rw [show Finset.Icc 1 (2 * n + 1) = insert (2 * n + 1) (Finset.Icc 1 (2 * n)) by
              ext j; simp; omega,
            Finset.sum_insert (by simp), ih]
        rw [Real.cos_nat_mul_pi, Real.cos_nat_mul_pi]
        have h1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * n + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
        rw [h1, h2]
        push_cast
        ring
    rw [show m + m = 2 * m by omega]
    exact hstep m
  rw [hsum, Real.cos_pi]
  have hm_ne : (m : ℝ) + (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) + (m : ℝ) := by exact_mod_cast hl
    linarith
  push_cast
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  field_simp [hm0]
  ring

private lemma integral_cos_int_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    have hmr : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun θ => Real.sin ((m : ℝ) * θ) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ : ℝ => (m : ℝ) * θ) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      have h2 := (Real.hasDerivAt_sin ((m : ℝ) * x)).comp x h1
      have h3 := h2.div_const (m : ℝ)
      simpa [hmr] using h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((m : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous (fun θ => Real.cos ((m : ℝ) * θ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
    rw [Real.sin_int_mul_pi]
    simp

private lemma trig_norm_sq_expand {M : ℕ} (u : Fin M → ℝ) (θ : ℝ) :
    (∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
      (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2 =
      ∑ p : Fin M, ∑ q : Fin M, u p * u q * Real.cos (((q.val : ℤ) - (p.val : ℤ) : ℝ) * θ) := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have hc := Real.cos_sub ((q.val : ℝ) * θ) ((p.val : ℝ) * θ)
  rw [show (q.val : ℝ) * θ - (p.val : ℝ) * θ = ((q.val : ℤ) - (p.val : ℤ) : ℝ) * θ by push_cast; ring] at hc
  rw [hc]; ring

private lemma laplacianLike_quad_eq_integral (M j : ℕ) (hj : 1 ≤ j) (u : Fin M → ℝ) :
    2 * Real.pi * energySq (laplacianLike M j) u =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 - 2 * Real.cos ((j : ℝ) * θ)) *
          ((∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
            (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2) := by
  have hint_prod : ∀ p q : Fin M,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 - 2 * Real.cos ((j : ℝ) * θ)) *
          (u p * u q * Real.cos (((q.val : ℤ) - (p.val : ℤ) : ℝ) * θ)) =
        2 * Real.pi * (u p * laplacianLike M j p q * u q) := by
    intro p q
    let d : ℤ := (q.val : ℤ) - (p.val : ℤ)
    have htrig : ∀ θ : ℝ,
        (2 - 2 * Real.cos ((j : ℝ) * θ)) * (u p * u q * Real.cos ((d : ℝ) * θ)) =
          u p * u q * (2 * Real.cos ((d : ℝ) * θ)
            - Real.cos (((d + j : ℤ) : ℝ) * θ)
            - Real.cos (((d - j : ℤ) : ℝ) * θ)) := by
      intro θ
      have h1 := Real.cos_add ((d : ℝ) * θ) ((j : ℝ) * θ)
      have h2 := Real.cos_sub ((d : ℝ) * θ) ((j : ℝ) * θ)
      rw [show (d : ℝ) * θ + (j : ℝ) * θ = ((d + j : ℤ) : ℝ) * θ by push_cast; ring] at h1
      rw [show (d : ℝ) * θ - (j : ℝ) * θ = ((d - j : ℤ) : ℝ) * θ by push_cast; ring] at h2
      rw [h1, h2]; ring
    have heq_fn : (fun θ : ℝ => (2 - 2 * Real.cos ((j : ℝ) * θ)) *
        (u p * u q * Real.cos (((q.val : ℤ) - (p.val : ℤ) : ℝ) * θ))) =
        (fun θ : ℝ => u p * u q * (2 * Real.cos ((d : ℝ) * θ)
          - Real.cos (((d + j : ℤ) : ℝ) * θ)
          - Real.cos (((d - j : ℤ) : ℝ) * θ))) := by
      funext θ
      have hd : ((q.val : ℤ) - (p.val : ℤ) : ℝ) = (d : ℝ) := by dsimp [d]; push_cast; rfl
      rw [hd]
      exact htrig θ
    rw [heq_fn, intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun θ => 2 * Real.cos ((d : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => Real.cos (((d + j : ℤ) : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ => Real.cos (((d - j : ℤ) : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, integral_cos_int_mul, integral_cos_int_mul,
        integral_cos_int_mul]
    have hmat : laplacianLike M j p q =
        (if d = 0 then (2 : ℝ) else 0) - (if d + j = 0 then 1 else 0) - (if d - j = 0 then 1 else 0) := by
      unfold laplacianLike
      split_ifs <;> try (dsimp [d] at *; omega)
      all_goals norm_num
    rw [hmat]
    split_ifs <;> ring
  have hfun : (fun θ : ℝ => (2 - 2 * Real.cos ((j : ℝ) * θ)) *
      ((∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
        (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2)) =
      (fun θ : ℝ => ∑ p : Fin M, ∑ q : Fin M,
        (2 - 2 * Real.cos ((j : ℝ) * θ)) *
          (u p * u q * Real.cos (((q.val : ℤ) - (p.val : ℤ) : ℝ) * θ))) := by
    funext θ
    rw [trig_norm_sq_expand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
  rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · have hinner : ∀ p : Fin M,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ q : Fin M,
          (2 - 2 * Real.cos ((j : ℝ) * θ)) * (u p * u q * Real.cos (((q.val : ℤ) - (p.val : ℤ) : ℝ) * θ)) =
        ∑ q : Fin M, 2 * Real.pi * (u p * laplacianLike M j p q * u q) := by
      intro p
      rw [intervalIntegral.integral_finsetSum (fun q _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact Finset.sum_congr rfl fun q _ => hint_prod p q
    simp_rw [hinner]
    simp_rw [← Finset.mul_sum]
    congr 1
    simp only [energySq, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · intro p _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

private lemma exists_trig_pos_Ioo {M : ℕ} {u : Fin M → ℝ} (hu : u ≠ 0) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      0 < (∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
          (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2 := by
  let p : Polynomial ℂ := ∑ k : Fin M, Polynomial.C (u k : ℂ) * Polynomial.X ^ k.val
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hu
    funext k
    have hcoeff : p.coeff k.val = (u k : ℂ) := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne
        have : k.val ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact_mod_cast hcoeff.symm
  have hp_deg : p.natDegree < M := by
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hu
    have hMpos : 0 < M := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 k0)
    calc p.natDegree
        ≤ Finset.univ.sup (fun k : Fin M => (Polynomial.C (u k : ℂ) * Polynomial.X ^ k.val).natDegree) :=
          Polynomial.natDegree_sum_le _ _
      _ < M := by
          rw [Finset.sup_lt_iff (by exact_mod_cast hMpos)]
          intro k _
          calc (Polynomial.C (u k : ℂ) * Polynomial.X ^ k.val).natDegree
              ≤ k.val := by
                calc (Polynomial.C (u k : ℂ) * Polynomial.X ^ k.val).natDegree
                    ≤ (Polynomial.C (u k : ℂ)).natDegree + (Polynomial.X ^ k.val : Polynomial ℂ).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 0 + k.val := by
                      gcongr
                      · exact le_of_eq (Polynomial.natDegree_C _)
                      · exact Polynomial.natDegree_X_pow_le _
                  _ = k.val := zero_add _
            _ < M := k.isLt
  let θfn : Fin M → ℝ := fun t => Real.pi / (2 * ((t.val : ℝ) + 2))
  let zfn : Fin M → ℂ := fun t => Complex.exp (((θfn t : ℝ) : ℂ) * Complex.I)
  have hθ_mem : ∀ t : Fin M, θfn t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    intro t
    refine ⟨by dsimp [θfn]; positivity, ?_⟩
    dsimp [θfn]
    have hden : (2 : ℝ) < 2 * ((t.val : ℝ) + 2) := by linarith [show (0 : ℝ) ≤ (t.val : ℝ) by positivity]
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hz_inj : Function.Injective zfn := by
    intro t1 t2 heq
    have hθ := Complex.exp_eq_exp_iff_exists_int.mp heq
    obtain ⟨n, hn⟩ := hθ
    have him : θfn t1 = θfn t2 + (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h1 := hθ_mem t1
    have h2 := hθ_mem t2
    have hdiff_lt : |θfn t1 - θfn t2| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
    have hn0 : n = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have : 2 * Real.pi ≤ |θfn t1 - θfn t2| := by
        rw [show θfn t1 - θfn t2 = (n : ℝ) * (2 * Real.pi) by linarith, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      linarith
    subst hn0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    dsimp [θfn] at him
    have hden : 2 * ((t1.val : ℝ) + 2) = 2 * ((t2.val : ℝ) + 2) := by
      have hne1 : 2 * ((t1.val : ℝ) + 2) ≠ 0 := by positivity
      have hne2 : 2 * ((t2.val : ℝ) + 2) ≠ 0 := by positivity
      have h := (div_eq_div_iff hne1 hne2).mp him
      nlinarith [Real.pi_pos]
    have hval : (t1.val : ℝ) = (t2.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast hval)
  by_contra hall
  push Not at hall
  have hzero : ∀ t : Fin M, zfn t ∈ p.roots := by
    intro t
    have hle := hall (θfn t) (hθ_mem t)
    have hre0 : ∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θfn t) = 0 := by
      nlinarith only [hle, sq_nonneg (∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θfn t)),
        sq_nonneg (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θfn t))]
    have him0 : ∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θfn t) = 0 := by
      nlinarith only [hle, sq_nonneg (∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θfn t)),
        sq_nonneg (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θfn t))]
    have heval : p.eval (zfn t) = 0 := by
      have hpow : ∀ k : ℕ, (zfn t) ^ k =
          (Real.cos ((k : ℝ) * θfn t) : ℂ) + (Real.sin ((k : ℝ) * θfn t) : ℂ) * Complex.I := by
        intro k
        dsimp [zfn]
        rw [← Complex.exp_nat_mul]
        rw [show (k : ℂ) * (((θfn t : ℝ) : ℂ) * Complex.I) =
              (((k : ℝ) * θfn t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hpow, Complex.re_sum, Complex.zero_re]
        rw [← hre0]
        apply Finset.sum_congr rfl; intro k _
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      · simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hpow, Complex.im_sum, Complex.zero_im]
        rw [← him0]
        apply Finset.sum_congr rfl; intro k _
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
    exact (Polynomial.mem_roots hp_ne).mpr heval
  have hcard_le : (Finset.univ.image zfn).card ≤ p.roots.card := by
    have hsub : (Finset.univ.image zfn).val ⊆ p.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact hzero t
    have hnd := (Finset.univ.image zfn).nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
  rw [Finset.card_image_of_injective _ hz_inj, Finset.card_fin] at hcard_le
  have hroots_le := Polynomial.card_roots' p
  omega

private lemma laplacianLike_isSymm (M j : ℕ) : (laplacianLike M j).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, laplacianLike]
  split_ifs <;> try omega
  all_goals rfl

private lemma laplacianLike_one_quad (M : ℕ) (hM : 1 ≤ M) (u : Fin M → ℝ) :
    energySq (laplacianLike M 1) u =
      (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 1, by omega⟩) ^ 2
        + ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 := by
  have hdiag : ∑ p : Fin M, 2 * (u p) ^ 2 =
      (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 1, by omega⟩) ^ 2
        + ∑ i : Fin (M - 1), ((u ⟨i.val + 1, by omega⟩) ^ 2 + (u ⟨i.val, by omega⟩) ^ 2) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩) ^ 2 =
        ∑ p : Fin M, (u p) ^ 2 - (u ⟨0, by omega⟩) ^ 2 := by
      cases M with
      | zero => omega
      | succ k =>
        have h := Fin.sum_univ_succ (fun p : Fin (k + 1) => (u p) ^ 2)
        have heq : ∑ i : Fin (k + 1 - 1), (u ⟨i.val + 1, by omega⟩) ^ 2 =
            ∑ i : Fin k, (u i.succ) ^ 2 := rfl
        rw [heq, h]
        have hz : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
        rw [hz]; ring
    have h2 : ∑ i : Fin (M - 1), (u ⟨i.val, by omega⟩) ^ 2 =
        ∑ p : Fin M, (u p) ^ 2 - (u ⟨M - 1, by omega⟩) ^ 2 := by
      cases M with
      | zero => omega
      | succ k =>
        have h := Fin.sum_univ_castSucc (fun p : Fin (k + 1) => (u p) ^ 2)
        have heq : ∑ i : Fin (k + 1 - 1), (u ⟨i.val, by omega⟩) ^ 2 =
            ∑ i : Fin k, (u i.castSucc) ^ 2 := rfl
        rw [heq, h]
        have hl : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hl]; ring
    rw [← Finset.mul_sum]
    linarith only [h1, h2]
  have hsum_eq : energySq (laplacianLike M 1) u =
      ∑ p : Fin M, 2 * (u p) ^ 2
        - 2 * ∑ i : Fin (M - 1), u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩ := by
    simp only [energySq, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsplit : ∀ p q : Fin M,
        u p * (laplacianLike M 1 p q * u q) =
          (if p = q then 2 * (u p) ^ 2 else 0)
            - (if p.val + 1 = q.val then u p * u q else 0)
            - (if q.val + 1 = p.val then u q * u p else 0) := by
      intro p q
      unfold laplacianLike
      split_ifs <;> try (first | omega | (have := Fin.ext ‹p.val = q.val›; contradiction))
      · subst_vars; ring
      · ring
      · ring
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hup : ∑ p : Fin M, ∑ q : Fin M, (if p.val + 1 = q.val then u p * u q else 0) =
        ∑ i : Fin (M - 1), u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩ := by
      have hl : ∑ p : Fin M, ∑ q : Fin M, (if p.val + 1 = q.val then u p * u q else 0) =
          ∑ p : Fin M, if h : p.val + 1 < M then u p * u ⟨p.val + 1, h⟩ else 0 := by
        apply Finset.sum_congr rfl; intro p _
        by_cases hp : p.val + 1 < M
        · rw [dif_pos hp, Finset.sum_eq_single ⟨p.val + 1, hp⟩]
          · simp
          · intro q _ hne; have : p.val + 1 ≠ q.val := fun h => hne (Fin.ext h.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dif_neg hp]; apply Finset.sum_eq_zero; intro q _
          have := q.isLt; simp [show p.val + 1 ≠ q.val by omega]
      rw [hl]
      cases M with
      | zero => omega
      | succ k =>
        rw [Fin.sum_univ_castSucc]
        have hlast : (if h : (Fin.last k).val + 1 < k + 1 then u (Fin.last k) * u ⟨(Fin.last k).val + 1, h⟩ else 0) = 0 := by
          rw [dif_neg (by simp)]
        rw [hlast, add_zero]
        apply Finset.sum_congr rfl; intro i _
        rw [dif_pos (by simp)]
        have hc : i.castSucc = (⟨i.val, by omega⟩ : Fin (k + 1)) := rfl
        simp only [hc]
    have hdn : ∑ p : Fin M, ∑ q : Fin M, (if q.val + 1 = p.val then u q * u p else 0) =
        ∑ i : Fin (M - 1), u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩ := by
      rw [Finset.sum_comm]; exact hup
    rw [hup, hdn, show ∑ i : Fin (M - 1), 2 * (u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩) =
        2 * ∑ i : Fin (M - 1), u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩ from
        (Finset.mul_sum Finset.univ (fun i : Fin (M - 1) => u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩) 2).symm]
    ring
  rw [hsum_eq, hdiag]
  have hrhs : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 =
      ∑ i : Fin (M - 1), ((u ⟨i.val + 1, by omega⟩) ^ 2 + (u ⟨i.val, by omega⟩) ^ 2)
        - 2 * ∑ i : Fin (M - 1), u ⟨i.val, by omega⟩ * u ⟨i.val + 1, by omega⟩ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  linarith only [hrhs]

private lemma laplacianLike_one_posDef (M : ℕ) (hM : 1 ≤ M) :
    (laplacianLike M 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using laplacianLike_isSymm M 1, ?_⟩
  intro u hu
  change 0 < energySq (laplacianLike M 1) u
  rw [laplacianLike_one_quad M hM u]
  have hnn : 0 ≤ ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0nn : 0 ≤ (u ⟨0, by omega⟩) ^ 2 := sq_nonneg _
  have hlnn : 0 ≤ (u ⟨M - 1, by omega⟩) ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have h0z : u ⟨0, by omega⟩ = 0 := by nlinarith only [hle, hnn, h0nn, hlnn]
  have hdz : ∀ i : Fin (M - 1), u ⟨i.val + 1, by omega⟩ = u ⟨i.val, by omega⟩ := by
    intro i
    have hsz : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 = 0 := by
      nlinarith only [hle, hnn, h0nn, hlnn]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩))).mp hsz i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  apply hu
  funext k
  have hind : ∀ t (ht : t < M), u ⟨t, ht⟩ = 0 := by
    intro t
    induction t with
    | zero => intro _; exact h0z
    | succ n ih =>
      intro ht
      rw [hdz ⟨n, by omega⟩]
      exact ih (by omega)
  exact hind k.val k.isLt

private lemma energySq_avg_sub {K l : ℕ} (f : ℕ → Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    energySq ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, f j - f 1) v =
      (2 / (l : ℝ)) * ∑ j ∈ Finset.Icc 1 l, energySq (f j) v - energySq (f 1) v := by
  simp only [energySq, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  calc ∑ p : Fin K, v p * ∑ q : Fin K, (2 / (l : ℝ)) * (∑ j ∈ Finset.Icc 1 l, f j p q) * v q
      = ∑ p : Fin K, ∑ q : Fin K, ∑ j ∈ Finset.Icc 1 l, (2 / (l : ℝ)) * (v p * (f j p q * v q)) := by
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ p : Fin K, ∑ j ∈ Finset.Icc 1 l, ∑ q : Fin K, (2 / (l : ℝ)) * (v p * (f j p q * v q)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 l, ∑ p : Fin K, ∑ q : Fin K, (2 / (l : ℝ)) * (v p * (f j p q * v q)) :=
        Finset.sum_comm
    _ = (2 / (l : ℝ)) * ∑ j ∈ Finset.Icc 1 l, ∑ p : Fin K, v p * ∑ q : Fin K, f j p q * v q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, Finset.mul_sum]

private lemma laplacianCombo_posDef (M l : ℕ) (hM : 1 ≤ M) (hl : 1 ≤ l) :
    ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, laplacianLike M j - laplacianLike M 1).PosDef := by
  by_cases hl1 : l = 1
  · subst hl1
    have heq : (2 / ((1 : ℕ) : ℝ)) • ∑ j ∈ Finset.Icc 1 1, laplacianLike M j - laplacianLike M 1 =
        laplacianLike M 1 := by
      ext p q; simp; ring
    rw [heq]
    exact laplacianLike_one_posDef M hM
  have hl2 : 2 ≤ l := by omega
  let C := (2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, laplacianLike M j - laplacianLike M 1
  have hSym : C.IsSymm := by
    ext p q
    simp only [C, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    have hs : ∀ j, laplacianLike M j q p = laplacianLike M j p q := fun j => by
      have := congrFun (congrFun (laplacianLike_isSymm M j) p) q
      simpa [Matrix.transpose_apply] using this
    simp_rw [hs]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by change C.IsHermitian; simpa [Matrix.IsHermitian, Matrix.IsSymm] using hSym, ?_⟩
  intro u hu
  change 0 < energySq C u
  have hq : 2 * Real.pi * energySq C u =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        laplacianSymbol l θ *
          ((∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
            (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2) := by
    have hsplit : energySq C u =
        (2 / (l : ℝ)) * ∑ j ∈ Finset.Icc 1 l, energySq (laplacianLike M j) u
          - energySq (laplacianLike M 1) u := energySq_avg_sub (laplacianLike M) u
    rw [hsplit]
    have hlin : 2 * Real.pi * ((2 / (l : ℝ)) * ∑ j ∈ Finset.Icc 1 l, energySq (laplacianLike M j) u
          - energySq (laplacianLike M 1) u) =
        (2 / (l : ℝ)) * ∑ j ∈ Finset.Icc 1 l, (2 * Real.pi * energySq (laplacianLike M j) u)
          - 2 * Real.pi * energySq (laplacianLike M 1) u := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hlin]
    have hq_each : ∑ j ∈ Finset.Icc 1 l, 2 * Real.pi * energySq (laplacianLike M j) u =
        ∑ j ∈ Finset.Icc 1 l, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 - 2 * Real.cos ((j : ℝ) * θ)) *
            ((∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
              (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2) :=
      Finset.sum_congr rfl fun j hj => laplacianLike_quad_eq_integral M j (Finset.mem_Icc.mp hj).1 u
    rw [hq_each, laplacianLike_quad_eq_integral M 1 (le_refl 1) u]
    rw [← intervalIntegral.integral_finsetSum (fun j _ =>
          (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    unfold laplacianSymbol
    simp only [Nat.cast_one, one_mul]
    rw [← Finset.sum_mul]
    ring
  obtain ⟨θ0, ⟨hθ0_pos, hθ0_lt⟩, hP0⟩ := exists_trig_pos_Ioo hu
  have hS0 : 0 < laplacianSymbol l θ0 := laplacianSymbol_pos_Ioo hl2 hθ0_pos hθ0_lt
  let g : ℝ → ℝ := fun θ => laplacianSymbol l θ *
      ((∑ k : Fin M, u k * Real.cos ((k.val : ℝ) * θ)) ^ 2 +
        (∑ k : Fin M, u k * Real.sin ((k.val : ℝ) * θ)) ^ 2)
  have hcont : Continuous g := by
    dsimp [g]; unfold laplacianSymbol; fun_prop
  have hnn : ∀ θ, 0 ≤ g θ := fun θ =>
    mul_nonneg (laplacianSymbol_nonneg l hl θ) (by positivity)
  have hpos_at : 0 < g θ0 := mul_pos hS0 hP0
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have hδ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ0)) (g θ0 / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hδ
    let a := max (0 : ℝ) (θ0 - δ / 2)
    let b := min (2 * Real.pi) (θ0 + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      have h1 : 0 < θ0 := hθ0_pos
      have h2 : θ0 < 2 * Real.pi := by linarith [Real.pi_pos]
      exact max_lt (lt_min (by positivity) (by linarith)) (lt_min (by linarith) (by linarith))
    have h0a : 0 ≤ a := le_max_left _ _
    have hb2 : b ≤ 2 * Real.pi := min_le_left _ _
    have hpos_ab : 0 < ∫ θ in a..b, g θ := by
      have hlb : ∀ θ ∈ Set.Icc a b, g θ0 / 2 ≤ g θ := by
        intro θ hθ
        have hdist : |θ - θ0| < δ := by
          rw [abs_lt]
          have h1 : θ0 - δ / 2 ≤ θ := le_trans (le_max_right _ _) hθ.1
          have h2 : θ ≤ θ0 + δ / 2 := le_trans hθ.2 (min_le_right _ _)
          constructor <;> linarith
        have := hδ (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq, abs_lt] at this
        linarith
      calc (0 : ℝ) < (g θ0 / 2) * (b - a) := by positivity
        _ = ∫ _θ in a..b, (g θ0 / 2) := by simp; ring
        _ ≤ ∫ θ in a..b, g θ :=
            intervalIntegral.integral_mono_on (le_of_lt hab)
              intervalIntegrable_const (hcont.intervalIntegrable _ _) hlb
    have h1 : 0 ≤ ∫ θ in (0 : ℝ)..a, g θ :=
      intervalIntegral.integral_nonneg h0a (fun θ _ => hnn θ)
    have h2 : 0 ≤ ∫ θ in b..(2 * Real.pi), g θ :=
      intervalIntegral.integral_nonneg hb2 (fun θ _ => hnn θ)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b (2 * Real.pi))
    linarith
  have hpi2 : 0 < 2 * Real.pi := by positivity
  nlinarith only [hq, hint_pos, hpi2]

private lemma blockLaplacian_quad (M N j : ℕ) (u : Fin (M + N) → ℝ) :
    energySq (blockLaplacian M N j) u =
      energySq (laplacianLike M j) (fun p => u ⟨p.val, by omega⟩) +
      energySq (laplacianLike N j) (fun p => u ⟨M + p.val, by omega⟩) := by
  let splitSum : (Fin (M + N) → ℝ) → ℝ := fun f =>
    (∑ p : Fin M, f ⟨p.val, by omega⟩) + ∑ p : Fin N, f ⟨M + p.val, by omega⟩
  have hsp : ∀ f : Fin (M + N) → ℝ, ∑ p : Fin (M + N), f p = splitSum f := by
    intro f
    rw [Fin.sum_univ_add (a := M) (b := N) f]; rfl
  simp only [energySq, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hsp]
  dsimp [splitSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    rw [hsp]
    dsimp [splitSum]
    have hzero : ∑ q : Fin N, u ⟨p.val, by omega⟩ *
        (blockLaplacian M N j ⟨p.val, by omega⟩ ⟨M + q.val, by omega⟩ * u ⟨M + q.val, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero; intro q _
      simp [blockLaplacian, show ¬ (M + q.val < M) by omega, show ¬ (M ≤ p.val) by omega]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro q _
    simp [blockLaplacian, laplacianLike, p.isLt, q.isLt]
  · apply Finset.sum_congr rfl
    intro p _
    rw [hsp]
    dsimp [splitSum]
    have hzero : ∑ q : Fin M, u ⟨M + p.val, by omega⟩ *
        (blockLaplacian M N j ⟨M + p.val, by omega⟩ ⟨q.val, by omega⟩ * u ⟨q.val, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero; intro q _
      simp [blockLaplacian, show ¬ (M + p.val < M) by omega, show ¬ (M ≤ q.val) by omega]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro q _
    simp only [blockLaplacian, laplacianLike]
    have h1 : ¬ (M + p.val < M ∧ M + q.val < M) := by omega
    have h2 : M ≤ M + p.val ∧ M ≤ M + q.val := by omega
    rw [if_neg h1, if_pos h2]
    have heq1 : (M + p.val = M + q.val) ↔ (p.val = q.val) := by omega
    have heq2 : (M + p.val + j = M + q.val ∨ M + q.val + j = M + p.val) ↔
        (p.val + j = q.val ∨ q.val + j = p.val) := by omega
    simp only [heq1, heq2]

private lemma blockLaplacian_combo_posDef (M N l : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hl : 1 ≤ l) :
    ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLaplacian M N j - blockLaplacian M N 1).PosDef := by
  have hL := laplacianCombo_posDef M l hM hl
  have hR := laplacianCombo_posDef N l hN hl
  have hSym : ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLaplacian M N j - blockLaplacian M N 1).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    have hs : ∀ j, blockLaplacian M N j q p = blockLaplacian M N j p q := fun j => by
      unfold blockLaplacian; split_ifs <;> first | omega | rfl
    simp_rw [hs]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hSym, ?_⟩
  intro u hu
  change 0 < energySq _ u
  let uL : Fin M → ℝ := fun p => u ⟨p.val, by omega⟩
  let uR : Fin N → ℝ := fun p => u ⟨M + p.val, by omega⟩
  have hsplit : energySq ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLaplacian M N j - blockLaplacian M N 1) u =
      energySq ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, laplacianLike M j - laplacianLike M 1) uL +
      energySq ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, laplacianLike N j - laplacianLike N 1) uR := by
    rw [energySq_avg_sub (blockLaplacian M N) u, energySq_avg_sub (laplacianLike M) uL,
        energySq_avg_sub (laplacianLike N) uR]
    simp_rw [blockLaplacian_quad M N _ u]
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplit]
  have hnnL := energySq_nonneg_of_posDef hL uL
  have hnnR := energySq_nonneg_of_posDef hR uR
  by_cases hL0 : uL = 0
  · have hRne : uR ≠ 0 := by
      intro hR0
      apply hu
      funext p
      by_cases hp : p.val < M
      · exact congrFun hL0 ⟨p.val, hp⟩
      · have h := congrFun hR0 ⟨p.val - M, by omega⟩
        dsimp [uR] at h
        have hpe : (⟨M + (p.val - M), by omega⟩ : Fin (M + N)) = p := Fin.ext (by dsimp; omega)
        rwa [hpe] at h
    linarith [energySq_pos_of_posDef hR hRne]
  · linarith [energySq_pos_of_posDef hL hL0]

private lemma two_blockLap_sub_full_quad (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (u : Fin (M + N) → ℝ) :
    energySq ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1) u =
      energySq (laplacianLike M 1) (fun p => u ⟨p.val, by omega⟩) +
      energySq (laplacianLike N 1) (fun p => u ⟨M + p.val, by omega⟩) +
      2 * u ⟨M - 1, by omega⟩ * u ⟨M, by omega⟩ := by
  have hdiff : ∀ p q : Fin (M + N),
      ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1) p q =
        blockLaplacian M N 1 p q +
          (if p.val = M - 1 ∧ q.val = M then 1
           else if p.val = M ∧ q.val = M - 1 then 1
           else 0) := by
    intro p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockLaplacian, laplacianLike]
    split_ifs <;> try omega
    all_goals norm_num
  have heq : energySq ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1) u =
      energySq (blockLaplacian M N 1) u + 2 * u ⟨M - 1, by omega⟩ * u ⟨M, by omega⟩ := by
    simp only [energySq, dotProduct, Matrix.mulVec, hdiff, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    let pA : Fin (M + N) := ⟨M - 1, by omega⟩
    let pB : Fin (M + N) := ⟨M, by omega⟩
    have hAB : pA ≠ pB := fun h => by have := congrArg Fin.val h; dsimp [pA, pB] at this; omega
    have hsub : ∀ p : Fin (M + N),
        ∑ q : Fin (M + N), u p * ((if p.val = M - 1 ∧ q.val = M then (1 : ℝ)
          else if p.val = M ∧ q.val = M - 1 then 1 else 0) * u q) =
        if p = pA then u pA * u pB else if p = pB then u pB * u pA else 0 := by
      intro p
      by_cases h1 : p = pA
      · subst h1
        rw [if_pos rfl, Finset.sum_eq_single pB]
        · simp [pA, pB]
        · intro q _ hne
          have hv : q.val ≠ M := fun h => hne (Fin.ext h)
          have hv' : M - 1 ≠ M := by omega
          simp [pA, hv, hv']
        · intro h; exact absurd (Finset.mem_univ pB) h
      · by_cases h2 : p = pB
        · subst h2
          rw [if_neg h1, if_pos rfl, Finset.sum_eq_single pA]
          · simp [pA, pB]
          · intro q _ hne
            have hv : q.val ≠ M - 1 := fun h => hne (Fin.ext h)
            have hv' : M ≠ M - 1 := by omega
            simp [pB, hv, hv']
          · intro h; exact absurd (Finset.mem_univ pA) h
        · rw [if_neg h1, if_neg h2]
          apply Finset.sum_eq_zero; intro q _
          have hv1 : p.val ≠ M - 1 := fun h => h1 (Fin.ext h)
          have hv2 : p.val ≠ M := fun h => h2 (Fin.ext h)
          simp [hv1, hv2]
    rw [Finset.sum_congr rfl fun p _ => Finset.mul_sum Finset.univ _ (u p)]
    rw [Finset.sum_congr rfl fun p _ => hsub p]
    have h1 : ∀ p : Fin (M + N),
        (if p = pA then u pA * u pB else if p = pB then u pB * u pA else 0) =
        (if p = pA then u pA * u pB else 0) + (if p = pB then u pB * u pA else 0) := by
      intro p
      by_cases hp1 : p = pA
      · subst hp1; simp [hAB]
      · by_cases hp2 : p = pB
        · subst hp2; simp [hp1]
        · simp [hp1, hp2]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hmemA : pA ∈ (Finset.univ : Finset (Fin (M + N))) := Finset.mem_univ pA
    have hmemB : pB ∈ (Finset.univ : Finset (Fin (M + N))) := Finset.mem_univ pB
    simp only [hmemA, hmemB, if_true]
    ring
  rw [heq, blockLaplacian_quad]

private lemma two_blockLap_sub_full_posDef (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1).PosDef := by
  have hSym : ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : blockLaplacian M N 1 q p = blockLaplacian M N 1 p q := by
      unfold blockLaplacian; split_ifs <;> first | omega | rfl
    have h2 : laplacianLike (M + N) 1 q p = laplacianLike (M + N) 1 p q := by
      unfold laplacianLike; split_ifs <;> first | omega | rfl
    rw [h1, h2]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hSym, ?_⟩
  intro u hu
  change 0 < energySq _ u
  have hq : energySq ((2 : ℝ) • blockLaplacian M N 1 - laplacianLike (M + N) 1) u =
      (u ⟨0, by omega⟩) ^ 2 +
        ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 +
        (u ⟨M - 1, by omega⟩ + u ⟨M, by omega⟩) ^ 2 +
        ∑ i : Fin (N - 1), (u ⟨M + (i.val + 1), by omega⟩ - u ⟨M + i.val, by omega⟩) ^ 2 +
        (u ⟨M + (N - 1), by omega⟩) ^ 2 := by
    have hstep := two_blockLap_sub_full_quad M N hM hN u
    rw [hstep, laplacianLike_one_quad M hM, laplacianLike_one_quad N hN]
    simp only [add_zero]
    ring
  rw [hq]
  have h0 := sq_nonneg (u ⟨0, by omega⟩)
  have h1 : 0 ≤ ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 := sq_nonneg (u ⟨M - 1, by omega⟩ + u ⟨M, by omega⟩)
  have h3 : 0 ≤ ∑ i : Fin (N - 1), (u ⟨M + (i.val + 1), by omega⟩ - u ⟨M + i.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := sq_nonneg (u ⟨M + (N - 1), by omega⟩)
  by_contra hle
  push Not at hle
  have hz0 : u ⟨0, by omega⟩ = 0 := by nlinarith only [hle, h0, h1, h2, h3, h4]
  have hz2 : u ⟨M - 1, by omega⟩ + u ⟨M, by omega⟩ = 0 := by nlinarith only [hle, h0, h1, h2, h3, h4]
  have hs1 : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 = 0 := by
    nlinarith only [hle, h0, h1, h2, h3, h4]
  have hs3 : ∑ i : Fin (N - 1), (u ⟨M + (i.val + 1), by omega⟩ - u ⟨M + i.val, by omega⟩) ^ 2 = 0 := by
    nlinarith only [hle, h0, h1, h2, h3, h4]
  have hdL : ∀ i : Fin (M - 1), u ⟨i.val + 1, by omega⟩ = u ⟨i.val, by omega⟩ := fun i => by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hs1 i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  have hdR : ∀ i : Fin (N - 1), u ⟨M + (i.val + 1), by omega⟩ = u ⟨M + i.val, by omega⟩ := fun i => by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hs3 i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  have hLzero : ∀ t (ht : t < M), u ⟨t, by omega⟩ = 0 := by
    intro t
    induction t with
    | zero => intro _; exact hz0
    | succ n ih => intro ht; rw [hdL ⟨n, by omega⟩]; exact ih (by omega)
  have hMzero : u ⟨M, by omega⟩ = 0 := by
    have := hLzero (M - 1) (by omega)
    linarith
  have hRzero : ∀ t (ht : t < N), u ⟨M + t, by omega⟩ = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa using hMzero
    | succ n ih => intro ht; rw [hdR ⟨n, by omega⟩]; exact ih (by omega)
  apply hu
  funext p
  by_cases hp : p.val < M
  · exact hLzero p.val hp
  · have := hRzero (p.val - M) (by omega)
    simpa [show M + (p.val - M) = p.val by omega] using this

end LaplacianPosDef

section ShiftedSystem

private lemma energySq_nonneg_of_diagDom_nonpos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hS : M.IsSymm) (hD : isWeaklyDiagDom M) (hoff : ∀ i j : Fin k, i ≠ j → M i j ≤ 0)
    (u : Fin k → ℝ) : 0 ≤ energySq M u := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hS j) i
    simpa [Matrix.transpose_apply] using this
  have hident : 2 * energySq M u =
      2 * ∑ i : Fin k, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2 +
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i - u j) ^ 2 := by
    have habs : ∀ i j : Fin k, j ∈ Finset.univ.erase i → |M i j| = -M i j := fun i j hj =>
      abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)
    have hrhs : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i - u j) ^ 2 =
        2 * ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2
        + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
      have hexp : ∀ i j : Fin k, j ∈ Finset.univ.erase i →
          |M i j| * (u i - u j) ^ 2 =
            |M i j| * (u i) ^ 2 + |M i j| * (u j) ^ 2 + 2 * (u i * (M i j * u j)) := by
        intro i j hj
        have h := habs i j hj
        nlinarith only [h]
      calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i - u j) ^ 2
          = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (|M i j| * (u i) ^ 2 + |M i j| * (u j) ^ 2 + 2 * (u i * (M i j * u j))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hexp i j hj
        _ = (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i) ^ 2)
            + (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u j) ^ 2)
            + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
            simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 2 * ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2
            + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
            have hswap : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u j) ^ 2 =
                ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i) ^ 2 := by
              have h1 : ∀ f : Fin k → Fin k → ℝ,
                  ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j =
                    ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else f i j := fun f => by
                apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_erase_add Finset.univ (fun j => if i = j then 0 else f i j) (Finset.mem_univ i)]
                simp only [if_true, add_zero]
                apply Finset.sum_congr rfl; intro j hj
                rw [if_neg (Finset.ne_of_mem_erase hj).symm]
              rw [h1, h1, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              by_cases hij : i = j
              · simp [hij]
              · have hji : j ≠ i := Ne.symm hij
                simp [hij, hji, hsym j i]
            rw [hswap]
            simp_rw [← Finset.sum_mul]
            ring
    rw [hrhs]
    have henergy : energySq M u =
        ∑ i : Fin k, M i i * (u i) ^ 2 +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
      simp only [energySq, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_erase_add Finset.univ (fun j => u i * (M i j * u j)) (Finset.mem_univ i)]
      ring
    rw [henergy]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 : 0 ≤ ∑ i : Fin k, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hD i)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  linarith

private lemma energySq_nonneg_of_diagDom_nonneg {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hS : M.IsSymm) (hD : isWeaklyDiagDom M) (hoff : ∀ i j : Fin k, i ≠ j → 0 ≤ M i j)
    (u : Fin k → ℝ) : 0 ≤ energySq M u := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hS j) i
    simpa [Matrix.transpose_apply] using this
  have hident : 2 * energySq M u =
      2 * ∑ i : Fin k, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2 +
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i + u j) ^ 2 := by
    have habs : ∀ i j : Fin k, j ∈ Finset.univ.erase i → |M i j| = M i j := fun i j hj =>
      abs_of_nonneg (hoff i j (Finset.ne_of_mem_erase hj).symm)
    have hrhs : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i + u j) ^ 2 =
        2 * ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2
        + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
      have hexp : ∀ i j : Fin k, j ∈ Finset.univ.erase i →
          |M i j| * (u i + u j) ^ 2 =
            |M i j| * (u i) ^ 2 + |M i j| * (u j) ^ 2 + 2 * (u i * (M i j * u j)) := by
        intro i j hj
        have h := habs i j hj
        nlinarith only [h]
      calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i + u j) ^ 2
          = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              (|M i j| * (u i) ^ 2 + |M i j| * (u j) ^ 2 + 2 * (u i * (M i j * u j))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hexp i j hj
        _ = (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i) ^ 2)
            + (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u j) ^ 2)
            + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
            simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = 2 * ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2
            + 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
            have hswap : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u j) ^ 2 =
                ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i) ^ 2 := by
              have h1 : ∀ f : Fin k → Fin k → ℝ,
                  ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j =
                    ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else f i j := fun f => by
                apply Finset.sum_congr rfl; intro i _
                rw [← Finset.sum_erase_add Finset.univ (fun j => if i = j then 0 else f i j) (Finset.mem_univ i)]
                simp only [if_true, add_zero]
                apply Finset.sum_congr rfl; intro j hj
                rw [if_neg (Finset.ne_of_mem_erase hj).symm]
              rw [h1, h1, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              by_cases hij : i = j
              · simp [hij]
              · have hji : j ≠ i := Ne.symm hij
                simp [hij, hji, hsym j i]
            rw [hswap]
            simp_rw [← Finset.sum_mul]
            ring
    rw [hrhs]
    have henergy : energySq M u =
        ∑ i : Fin k, M i i * (u i) ^ 2 +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, u i * (M i j * u j) := by
      simp only [energySq, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_erase_add Finset.univ (fun j => u i * (M i j * u j)) (Finset.mem_univ i)]
      ring
    rw [henergy]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 : 0 ≤ ∑ i : Fin k, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hD i)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |M i j| * (u i + u j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  linarith

private lemma four_sub_laplacianLike_one_posDef (M : ℕ) (hM : 1 ≤ M) :
    ((4 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) - laplacianLike M 1).PosDef := by
  have hSym : ((4 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) - laplacianLike M 1).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hs : laplacianLike M 1 q p = laplacianLike M 1 p q := by
      unfold laplacianLike; split_ifs <;> first | omega | rfl
    rw [hs]
    by_cases h : p = q <;> simp [h, eq_comm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hSym, ?_⟩
  intro u hu
  change 0 < energySq _ u
  have hq : energySq ((4 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) - laplacianLike M 1) u =
      (u ⟨0, by omega⟩) ^ 2 + (u ⟨M - 1, by omega⟩) ^ 2
        + ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ + u ⟨i.val, by omega⟩) ^ 2 := by
    have h1 := laplacianLike_one_quad M hM u
    have h2 : energySq ((4 : ℝ) • (1 : Matrix (Fin M) (Fin M) ℝ) - laplacianLike M 1) u =
        4 * ∑ p : Fin M, (u p) ^ 2 - energySq (laplacianLike M 1) u := by
      simp only [energySq, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro p _
      simp [Finset.sum_ite_eq, sq]
      ring
    rw [h2, h1]
    have h3 : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ + u ⟨i.val, by omega⟩) ^ 2 +
        ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩) ^ 2 =
        2 * ∑ i : Fin (M - 1), ((u ⟨i.val + 1, by omega⟩) ^ 2 + (u ⟨i.val, by omega⟩) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have h4 : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩) ^ 2 =
        ∑ p : Fin M, (u p) ^ 2 - (u ⟨0, by omega⟩) ^ 2 := by
      cases M with
      | zero => omega
      | succ k =>
        have h := Fin.sum_univ_succ (fun p : Fin (k + 1) => (u p) ^ 2)
        have heq : ∑ i : Fin (k + 1 - 1), (u ⟨i.val + 1, by omega⟩) ^ 2 =
            ∑ i : Fin k, (u i.succ) ^ 2 := rfl
        rw [heq, h]
        have hz : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
        rw [hz]; ring
    have h5 : ∑ i : Fin (M - 1), (u ⟨i.val, by omega⟩) ^ 2 =
        ∑ p : Fin M, (u p) ^ 2 - (u ⟨M - 1, by omega⟩) ^ 2 := by
      cases M with
      | zero => omega
      | succ k =>
        have h := Fin.sum_univ_castSucc (fun p : Fin (k + 1) => (u p) ^ 2)
        have heq : ∑ i : Fin (k + 1 - 1), (u ⟨i.val, by omega⟩) ^ 2 =
            ∑ i : Fin k, (u i.castSucc) ^ 2 := rfl
        rw [heq, h]
        have hl : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hl]; ring
    rw [Finset.sum_add_distrib] at h3
    linarith
  rw [hq]
  have h0 := sq_nonneg (u ⟨0, by omega⟩)
  have hl := sq_nonneg (u ⟨M - 1, by omega⟩)
  have hs : 0 ≤ ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ + u ⟨i.val, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra hle
  push Not at hle
  have hz0 : u ⟨0, by omega⟩ = 0 := by nlinarith only [hle, h0, hl, hs]
  have hss : ∑ i : Fin (M - 1), (u ⟨i.val + 1, by omega⟩ + u ⟨i.val, by omega⟩) ^ 2 = 0 := by
    nlinarith only [hle, h0, hl, hs]
  have hd : ∀ i : Fin (M - 1), u ⟨i.val + 1, by omega⟩ = -u ⟨i.val, by omega⟩ := fun i => by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hss i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  apply hu
  funext k
  have hind : ∀ t (ht : t < M), u ⟨t, ht⟩ = 0 := by
    intro t
    induction t with
    | zero => intro _; exact hz0
    | succ n ih => intro ht; rw [hd ⟨n, by omega⟩, ih (by omega), neg_zero]
  exact hind k.val k.isLt

private lemma shiftedCoeff_neg (r : ℕ) (d : ℤ) : shiftedCoeff r (-d) = shiftedCoeff r d := by
  simp [shiftedCoeff]

private lemma shiftedSystem_isSymm (m r : ℕ) : (shiftedSystem m r).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, shiftedSystem]
  by_cases hp : p.val < m <;> by_cases hq : q.val < m
  · simp [hp, hq, ← shiftedCoeff_neg r ((p.val : ℤ) - (q.val : ℤ))]
  · have hq' : m ≤ q.val := by omega
    simp [hp, hq, hq', show ¬ m ≤ p.val by omega]
  · have hp' : m ≤ p.val := by omega
    simp [hp, hq, hp', show ¬ m ≤ q.val by omega]
  · have hp' : m ≤ p.val := by omega
    have hq' : m ≤ q.val := by omega
    simp [hp, hq, hp', hq', ← shiftedCoeff_neg r ((p.val : ℤ) - (q.val : ℤ))]

private lemma shiftedSystem_diag (m r : ℕ) (i : Fin (2 * m + 1)) :
    shiftedSystem m r i i = (12 * r : ℝ) - 2 := by
  unfold shiftedSystem
  split_ifs <;> try omega
  all_goals simp [shiftedCoeff]

private lemma shiftedSystem_off_nonpos (m r : ℕ) (i j : Fin (2 * m + 1)) (hij : i ≠ j) :
    shiftedSystem m r i j ≤ 0 := by
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hne : Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≠ 0 := by omega
  have hsc_np : ∀ d : ℤ, d ≠ 0 → shiftedCoeff r d ≤ 0 := fun d hd => by
    have ha : Int.natAbs d ≠ 0 := Int.natAbs_ne_zero.mpr hd
    dsimp [shiftedCoeff]; rw [if_neg ha]; split_ifs <;> norm_num
  unfold shiftedSystem
  by_cases h1 : i.val < m ∧ j.val < m
  · rw [if_pos h1]; exact hsc_np _ (by omega)
  · rw [if_neg h1]
    by_cases h2 : m ≤ i.val ∧ m ≤ j.val
    · rw [if_pos h2]; exact hsc_np _ (by omega)
    · rw [if_neg h2]
      by_cases h3 : i.val < m ∧ m ≤ j.val
      · rw [if_pos h3]; dsimp only
        by_cases hc : -(r : ℤ) ≤ (i.val : ℤ) - ((j.val - m : ℕ) : ℤ) ∧
            (i.val : ℤ) - ((j.val - m : ℕ) : ℤ) ≤ (r : ℤ) - 1
        · rw [if_pos hc]; norm_num
        · rw [if_neg hc]
      · rw [if_neg h3]; dsimp only
        by_cases hc : -(r : ℤ) ≤ (j.val : ℤ) - ((i.val - m : ℕ) : ℤ) ∧
            (j.val : ℤ) - ((i.val - m : ℕ) : ℤ) ≤ (r : ℤ) - 1
        · rw [if_pos hc]; norm_num
        · rw [if_neg hc]

private lemma same_block_sum_le (k r p : ℕ) (hr : 1 ≤ r) (hp : p < k) :
    ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
      |shiftedCoeff r ((q.val : ℤ) - (p : ℤ))| ≤ 4 * (r : ℝ) - 2 := by
  have hcoeff_eq : ∀ q : Fin k, q ≠ ⟨p, hp⟩ →
      |shiftedCoeff r ((q.val : ℤ) - (p : ℤ))| =
        ∑ d ∈ Finset.Icc 1 r,
          if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
          then (if d < r then (2 : ℝ) else 1) else 0 := by
    intro q hq
    have hne : Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ 0 := by
      have : q.val ≠ p := fun h => hq (Fin.ext h)
      omega
    by_cases hle : Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≤ r
    · rw [Finset.sum_eq_single (Int.natAbs ((q.val : ℤ) - (p : ℤ)))]
      · rw [if_pos rfl]
        dsimp only [shiftedCoeff]
        rw [if_neg hne]
        by_cases hlt : Int.natAbs ((q.val : ℤ) - (p : ℤ)) < r
        · rw [if_pos hlt, if_pos hlt]; norm_num
        · rw [if_neg hlt, if_neg hlt]
          have heq : Int.natAbs ((q.val : ℤ) - (p : ℤ)) = r := by omega
          rw [if_pos heq]; norm_num
      · intro d _ hd; simp [hd.symm]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) h
    · rw [Finset.sum_eq_zero]
      · simp only [shiftedCoeff, hne, if_false, show ¬ Int.natAbs ((q.val : ℤ) - (p : ℤ)) < r by omega,
          show Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ r by omega, abs_zero]
      · intro d hd
        have := (Finset.mem_Icc.mp hd).2
        simp [show Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ d by omega]
  calc ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩, |shiftedCoeff r ((q.val : ℤ) - (p : ℤ))|
      = ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
          ∑ d ∈ Finset.Icc 1 r,
            if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
            then (if d < r then (2 : ℝ) else 1) else 0 :=
        Finset.sum_congr rfl fun q hq => hcoeff_eq q (Finset.ne_of_mem_erase hq)
    _ = ∑ d ∈ Finset.Icc 1 r,
          ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
            if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
            then (if d < r then (2 : ℝ) else 1) else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 r, 2 * (if d < r then (2 : ℝ) else 1) := by
        apply Finset.sum_le_sum; intro d hd
        have hdpos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hcard : ((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
            (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).card ≤ 2 := by
          have hsub : ((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
              (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).image Fin.val ⊆ {p + d, p - d} := by
            intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨q, hq, rfl⟩ := hx
            have hmem := (Finset.mem_filter.mp hq).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          calc _ = (((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
                      (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ ({p + d, p - d} : Finset ℕ).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        have hsum_f : ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
              (if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
               then (if d < r then (2 : ℝ) else 1) else 0) =
            (((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
              (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).card : ℝ) *
              (if d < r then (2 : ℝ) else 1) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_f]
        have hval_nn : 0 ≤ (if d < r then (2 : ℝ) else 1) := by split_ifs <;> norm_num
        have hcard_r : (((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
            (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).card : ℝ) ≤ 2 := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcard_r hval_nn
    _ = 4 * (r : ℝ) - 2 := by
        rw [show Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) by
              ext d; simp; omega,
            Finset.sum_insert (by simp; omega)]
        have hlt_sum : ∑ d ∈ Finset.Icc 1 (r - 1), 2 * (if d < r then (2 : ℝ) else 1) =
            4 * ((r - 1 : ℕ) : ℝ) := by
          have : ∀ d ∈ Finset.Icc 1 (r - 1), 2 * (if d < r then (2 : ℝ) else 1) = 4 := by
            intro d hd; have := (Finset.mem_Icc.mp hd).2; rw [if_pos (by omega)]; norm_num
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp [show r - 1 + 1 - 1 = r - 1 by omega]; ring
        rw [hlt_sum, if_neg (lt_irrefl r)]
        have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
        rw [hr_cast]
        ring

private lemma sum_fin_two_mul_add_one (m : ℕ) (f : Fin (2 * m + 1) → ℝ) :
    ∑ j : Fin (2 * m + 1), f j =
      (∑ j : Fin m, f ⟨j.val, by omega⟩) + (∑ j : Fin (m + 1), f ⟨m + j.val, by omega⟩) := by
  let e : Fin (m + (m + 1)) ≃ Fin (2 * m + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  rfl

private lemma cross_block_sum_le (m r : ℕ) (i : Fin (2 * m + 1)) :
    ∑ j : Fin (2 * m + 1),
      (if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0) ≤ 8 * (r : ℝ) := by
  have hbound : ∀ (k : ℕ) (a b : ℤ), b - a = 2 * (r : ℤ) - 1 →
      ∑ t : Fin k, (if a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b then (4 : ℝ) else 0) ≤ 8 * (r : ℝ) := by
    intro k a b hba
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin k)).filter
        (fun t => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b)).card ≤ 2 * r := by
      let S := ((Finset.univ : Finset (Fin k)).filter
          (fun t => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b)).image (fun t => (t.val : ℤ))
      have hsub : S ⊆ Finset.Icc a b := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2
      have hcard_eq : S.card = ((Finset.univ : Finset (Fin k)).filter
          (fun t => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b)).card :=
        Finset.card_image_of_injective _ (fun x y h => Fin.ext (by exact_mod_cast h))
      rw [← hcard_eq]
      calc S.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = (b + 1 - a).toNat := Int.card_Icc a b
        _ = 2 * r := by omega
    have hr : ((Finset.univ.filter (fun t : Fin k => a ≤ (t.val : ℤ) ∧ (t.val : ℤ) ≤ b)).card : ℝ) ≤
        2 * (r : ℝ) := by exact_mod_cast hcard
    nlinarith only [hr]
  rw [sum_fin_two_mul_add_one m]
  by_cases hi : i.val < m
  · have h1 : ∑ j : Fin m, (if (i.val < m) ≠ (j.val < m)
        then |shiftedSystem m r i ⟨j.val, by omega⟩| else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hi, j.isLt]
    rw [h1, zero_add]
    have h2 : ∑ j : Fin (m + 1), (if (i.val < m) ≠ (m + j.val < m)
          then |shiftedSystem m r i ⟨m + j.val, by omega⟩| else 0) =
        ∑ j : Fin (m + 1), if (i.val : ℤ) - (r : ℤ) + 1 ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ (i.val : ℤ) + (r : ℤ)
          then (4 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro j _
      have hj : ¬ (m + j.val < m) := by omega
      dsimp only [shiftedSystem]
      rw [if_pos (by simp [hi, hj]), if_neg (by omega), if_neg (by omega), if_pos ⟨hi, by omega⟩]
      rw [show m + j.val - m = j.val by omega]
      have hcond : (-(r : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) ∧ (i.val : ℤ) - (j.val : ℤ) ≤ (r : ℤ) - 1) ↔
          ((i.val : ℤ) - (r : ℤ) + 1 ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ (i.val : ℤ) + (r : ℤ)) := by omega
      simp only [hcond]; split_ifs <;> norm_num
    rw [h2]
    exact hbound (m + 1) ((i.val : ℤ) - (r : ℤ) + 1) ((i.val : ℤ) + (r : ℤ)) (by ring)
  · have hi' : m ≤ i.val := by omega
    have h2 : ∑ j : Fin (m + 1), (if (i.val < m) ≠ (m + j.val < m)
        then |shiftedSystem m r i ⟨m + j.val, by omega⟩| else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hi, show ¬ (m + j.val < m) by omega]
    rw [h2, add_zero]
    have h1 : ∑ j : Fin m, (if (i.val < m) ≠ (j.val < m)
          then |shiftedSystem m r i ⟨j.val, by omega⟩| else 0) =
        ∑ j : Fin m, if ((i.val - m : ℕ) : ℤ) - (r : ℤ) ≤ (j.val : ℤ) ∧
            (j.val : ℤ) ≤ ((i.val - m : ℕ) : ℤ) + (r : ℤ) - 1
          then (4 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro j _
      dsimp only [shiftedSystem]
      rw [if_pos (by simp [hi, j.isLt]), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hcond : (-(r : ℤ) ≤ (j.val : ℤ) - ((i.val - m : ℕ) : ℤ) ∧
            (j.val : ℤ) - ((i.val - m : ℕ) : ℤ) ≤ (r : ℤ) - 1) ↔
          (((i.val - m : ℕ) : ℤ) - (r : ℤ) ≤ (j.val : ℤ) ∧
            (j.val : ℤ) ≤ ((i.val - m : ℕ) : ℤ) + (r : ℤ) - 1) := by omega
      simp only [hcond]; split_ifs <;> norm_num
    rw [h1]
    exact hbound m (((i.val - m : ℕ) : ℤ) - (r : ℤ)) (((i.val - m : ℕ) : ℤ) + (r : ℤ) - 1) (by ring)

private lemma shiftedSystem_isWeaklyDiagDom (m r : ℕ) (hr : 1 ≤ r) :
    isWeaklyDiagDom (shiftedSystem m r) := by
  intro i
  rw [shiftedSystem_diag]
  have hsplit : ∑ j ∈ Finset.univ.erase i, |shiftedSystem m r i j| =
      (∑ j ∈ Finset.univ.erase i, if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) +
      (∑ j : Fin (2 * m + 1), if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0) := by
    have hcross : ∑ j ∈ Finset.univ.erase i, (if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0) =
        ∑ j : Fin (2 * m + 1), (if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      simp
    rw [← hcross, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : (i.val < m) = (j.val < m) <;> simp [h]
  rw [hsplit]
  have hcross := cross_block_sum_le m r i
  have hsame : ∑ j ∈ Finset.univ.erase i,
      (if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) ≤ 4 * (r : ℝ) - 2 := by
    by_cases hi : i.val < m
    · have htotal : ∑ j : Fin (2 * m + 1),
          (if j = i then 0 else if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) =
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase ⟨i.val, hi⟩,
            |shiftedCoeff r ((j.val : ℤ) - (i.val : ℤ))| := by
        rw [sum_fin_two_mul_add_one m]
        have h2 : ∑ j : Fin (m + 1), (if (⟨m + j.val, by omega⟩ : Fin (2 * m + 1)) = i then 0
              else if (i.val < m) = (m + j.val < m) then |shiftedSystem m r i ⟨m + j.val, by omega⟩| else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hi, show ¬ (m + j.val < m) by omega]
        rw [h2, add_zero, ← Finset.sum_erase_add (Finset.univ : Finset (Fin m)) _ (Finset.mem_univ (⟨i.val, hi⟩ : Fin m))]
        simp only [if_true, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : (⟨j.val, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h =>
          Finset.ne_of_mem_erase hj (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp [hne, hi, j.isLt, shiftedSystem]
      have hconv : ∑ j ∈ Finset.univ.erase i,
          (if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) =
          ∑ j : Fin (2 * m + 1),
            (if j = i then 0 else if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        simp only [if_true, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hconv, htotal]
      exact same_block_sum_le m r i.val hr hi
    · have hi' : m ≤ i.val := by omega
      have hconv : ∑ j ∈ Finset.univ.erase i,
          (if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) =
          ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase ⟨i.val - m, by omega⟩,
            |shiftedCoeff r ((j.val : ℤ) - ((i.val - m : ℕ) : ℤ))| := by
        have h1 : ∑ j ∈ Finset.univ.erase i,
            (if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) =
            ∑ j : Fin (2 * m + 1),
              (if j = i then 0 else if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0) := by
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
          simp only [if_true, add_zero]
          apply Finset.sum_congr rfl; intro j hj
          rw [if_neg (Finset.ne_of_mem_erase hj)]
        rw [h1]
        have hsp_e := sum_fin_two_mul_add_one m
          (fun j : Fin (2 * m + 1) => if j = i then (0 : ℝ)
            else if (i.val < m) = (j.val < m) then |shiftedSystem m r i j| else 0)
        rw [hsp_e]
        have h2 : ∑ j : Fin m, (if (⟨j.val, by omega⟩ : Fin (2 * m + 1)) = i then 0
              else if (i.val < m) = (j.val < m) then |shiftedSystem m r i ⟨j.val, by omega⟩| else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hi, j.isLt]
        rw [h2, zero_add, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨i.val - m, by omega⟩ : Fin (m + 1)))]
        have hmeq : (⟨m + (i.val - m), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by dsimp; omega)
        simp only [hmeq, if_true, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : (⟨m + j.val, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp at this
          exact Finset.ne_of_mem_erase hj (Fin.ext (by dsimp; omega))
        simp only [hne, if_false, hi, show ¬ (m + j.val < m) by omega, if_true,
          shiftedSystem, hi', show m ≤ m + j.val by omega, and_self]
        congr 2; push_cast; omega
      rw [hconv]
      exact same_block_sum_le (m + 1) r (i.val - m) hr (by omega)
  -- Fix unused rewrite from earlier line
  linarith

private def blockLap (m j : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  fun p q =>
    if p.val < m ∧ q.val < m then
      if p.val = q.val then 2 else if p.val + j = q.val ∨ q.val + j = p.val then -1 else 0
    else if m ≤ p.val ∧ m ≤ q.val then
      if p.val = q.val then 2 else if p.val + j = q.val ∨ q.val + j = p.val then -1 else 0
    else 0

private lemma energySq_blockLap_eq (m j : ℕ) (u : Fin (2 * m + 1) → ℝ) :
    energySq (blockLap m j) u =
      energySq (blockLaplacian m (m + 1) j) (fun p => u ⟨p.val, by omega⟩) := by
  have heq : m + (m + 1) = 2 * m + 1 := by omega
  let e : Fin (m + (m + 1)) ≃ Fin (2 * m + 1) := finCongr heq
  simp only [energySq, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro p _
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro q _
  rfl

private lemma blockLap_isSymm (m j : ℕ) : (blockLap m j).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply]; unfold blockLap
  split_ifs <;> first | omega | rfl

private lemma blockLap_diag (m j : ℕ) (p : Fin (2 * m + 1)) : blockLap m j p p = 2 := by
  dsimp only [blockLap]
  by_cases hp : p.val < m
  · rw [if_pos ⟨hp, hp⟩, if_pos rfl]
  · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos rfl]

private lemma blockLap_same_off (m j : ℕ) (p q : Fin (2 * m + 1))
    (hsame : (p.val < m) = (q.val < m)) (hne : p.val ≠ q.val) :
    blockLap m j p q = if j = Int.natAbs ((q.val : ℤ) - (p.val : ℤ)) then -1 else 0 := by
  dsimp only [blockLap]
  have hcond : (p.val + j = q.val ∨ q.val + j = p.val) ↔ j = Int.natAbs ((q.val : ℤ) - (p.val : ℤ)) := by omega
  by_cases hp : p.val < m
  · have hq : q.val < m := hsame ▸ hp
    rw [if_pos ⟨hp, hq⟩, if_neg hne]
    simp only [hcond]
  · have hq : ¬ q.val < m := fun h => hp (hsame.symm ▸ h)
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg hne]
    simp only [hcond]

private lemma blockLap_cross (m j : ℕ) (p q : Fin (2 * m + 1))
    (hdiff : (p.val < m) ≠ (q.val < m)) : blockLap m j p q = 0 := by
  dsimp only [blockLap]
  rw [if_neg (fun h => hdiff (by simp [h.1, h.2])),
      if_neg (fun h => hdiff (by simp [show ¬ p.val < m by omega, show ¬ q.val < m by omega]))]

private lemma blockLap_combo_posDef (m l : ℕ) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLap m j - blockLap m 1).PosDef := by
  have hpd := blockLaplacian_combo_posDef m (m + 1) l hm (by omega) hl
  have hSym : ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLap m j - blockLap m 1).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hs : ∀ j, blockLap m j q p = blockLap m j p q := fun j => by
      have := congrFun (congrFun (blockLap_isSymm m j) p) q
      simpa [Matrix.transpose_apply] using this
    simp_rw [hs]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    change ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLap m j - blockLap m 1).IsHermitian
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hSym, ?_⟩
  intro u hu
  change 0 < energySq _ u
  let u' : Fin (m + (m + 1)) → ℝ := fun p => u ⟨p.val, by omega⟩
  have hu' : u' ≠ 0 := fun h => hu <| funext fun p => by
    have := congrFun h ⟨p.val, by omega⟩; exact this
  have hq : energySq ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLap m j - blockLap m 1) u =
      energySq ((2 / (l : ℝ)) • ∑ j ∈ Finset.Icc 1 l, blockLaplacian m (m + 1) j - blockLaplacian m (m + 1) 1) u' := by
    rw [energySq_avg_sub (blockLap m) u, energySq_avg_sub (blockLaplacian m (m + 1)) u']
    have he : ∀ j : ℕ, energySq (blockLap m j) u = energySq (blockLaplacian m (m + 1) j) u' :=
      fun j => energySq_blockLap_eq m j u
    simp_rw [he]
  rw [hq]
  exact energySq_pos_of_posDef hpd hu'

private lemma blockLap_one_posDef (m : ℕ) (hm : 1 ≤ m) : (blockLap m 1).PosDef := by
  have h := blockLap_combo_posDef m 1 hm (le_refl 1)
  have heq : (2 / ((1 : ℕ) : ℝ)) • ∑ j ∈ Finset.Icc 1 1, blockLap m j - blockLap m 1 = blockLap m 1 := by
    ext p q; simp; ring
  rwa [heq] at h

private lemma two_blockLap_sub_full_le (m : ℕ) (hm : 1 ≤ m) (u : Fin (2 * m + 1) → ℝ) :
    energySq (laplacianLike (2 * m + 1) 1) u ≤ 2 * energySq (blockLap m 1) u := by
  have hpd := two_blockLap_sub_full_posDef m (m + 1) hm (by omega)
  let u' : Fin (m + (m + 1)) → ℝ := fun p => u ⟨p.val, by omega⟩
  have hnn := energySq_nonneg_of_posDef hpd u'
  have hsp : energySq ((2 : ℝ) • blockLaplacian m (m + 1) 1 - laplacianLike (m + (m + 1)) 1) u' =
      2 * energySq (blockLap m 1) u - energySq (laplacianLike (2 * m + 1) 1) u := by
    have hlin : energySq ((2 : ℝ) • blockLaplacian m (m + 1) 1 - laplacianLike (m + (m + 1)) 1) u' =
        2 * energySq (blockLaplacian m (m + 1) 1) u' - energySq (laplacianLike (m + (m + 1)) 1) u' := by
      simp only [energySq, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [hlin, ← energySq_blockLap_eq]
    congr 1
    let e : Fin (m + (m + 1)) ≃ Fin (2 * m + 1) := finCongr (by omega)
    change dotProduct u' ((laplacianLike (m + (m + 1)) 1).mulVec u') =
      dotProduct u ((laplacianLike (2 * m + 1) 1).mulVec u)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro p _
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro q _
    rfl
  linarith only [hnn, hsp]

private lemma blockLap_quad_eq (m j : ℕ) (u : Fin (2 * m + 1) → ℝ) :
    energySq (blockLap m j) u =
      energySq (laplacianLike m j) (fun p => u ⟨p.val, by omega⟩) +
      energySq (laplacianLike (m + 1) j) (fun p => u ⟨m + p.val, by omega⟩) := by
  rw [energySq_blockLap_eq, blockLaplacian_quad]

private lemma shiftedSystem_decomp_cross (m r : ℕ) (hr : 1 ≤ r) (u : Fin (2 * m + 1) → ℝ) :
    ∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) * energySq (blockLap m j) u ≤
      energySq (shiftedSystem m r) u := by
  let B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    shiftedSystem m r - ∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) • blockLap m j
  have hB_eq : ∀ p q : Fin (2 * m + 1),
      B p q =
        if p = q then 8 * (r : ℝ)
        else if (p.val < m) ≠ (q.val < m) then shiftedSystem m r p q
        else 0 := by
    intro p q
    simp only [B, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl, shiftedSystem_diag]
      have hdiag_blk : ∀ j : ℕ, blockLap m j p p = 2 := by
        intro j; unfold blockLap; split_ifs <;> first | omega | rfl
      simp_rw [hdiag_blk]
      have hsum_c : ∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) * 2 = 4 * (r : ℝ) - 2 := by
        rw [show Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) by ext j; simp; omega,
            Finset.sum_insert (by simp; omega)]
        have hlt : ∑ j ∈ Finset.Icc 1 (r - 1), (-shiftedCoeff r j) * 2 = 4 * ((r - 1 : ℕ) : ℝ) := by
          have : ∀ j ∈ Finset.Icc 1 (r - 1), (-shiftedCoeff r j) * 2 = 4 := by
            intro j hj
            have h1 := (Finset.mem_Icc.mp hj).1
            have h2 := (Finset.mem_Icc.mp hj).2
            simp [shiftedCoeff, show j ≠ 0 by omega, show j < r by omega]; norm_num
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp [show r - 1 + 1 - 1 = r - 1 by omega]; ring
        have hlast : (-shiftedCoeff r r) * 2 = 2 := by
          simp [shiftedCoeff, show r ≠ 0 by omega]
        rw [hlt, hlast, show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 by simpa using Nat.cast_sub (R := ℝ) hr]; ring
      linarith
    · rw [if_neg hpq]
      have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      by_cases hsame : (p.val < m) = (q.val < m)
      · rw [if_neg (by simpa using hsame)]
        let d := Int.natAbs ((q.val : ℤ) - (p.val : ℤ))
        have hd_pos : 1 ≤ d := by omega
        have hblk : ∀ j : ℕ, blockLap m j p q = if j = d then -1 else 0 :=
          fun j => blockLap_same_off m j p q hsame hne
        simp_rw [hblk]
        have hA : shiftedSystem m r p q = shiftedCoeff r ((q.val : ℤ) - (p.val : ℤ)) := by
          dsimp only [shiftedSystem]
          by_cases hp : p.val < m
          · rw [if_pos ⟨hp, hsame ▸ hp⟩]
          · have hq : ¬ q.val < m := fun h => hp (hsame.symm ▸ h)
            rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        rw [hA]
        by_cases hle : d ≤ r
        · rw [Finset.sum_eq_single d]
          · simp only [if_true]
            have hsc : shiftedCoeff r ((q.val : ℤ) - (p.val : ℤ)) = shiftedCoeff r (d : ℤ) := by
              dsimp only [shiftedCoeff, d]; simp only [Int.natAbs_natCast]
            rw [hsc]; ring
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩) h
        · rw [Finset.sum_eq_zero]
          · simp [shiftedCoeff, show Int.natAbs ((q.val : ℤ) - (p.val : ℤ)) ≠ 0 by omega,
              show ¬ Int.natAbs ((q.val : ℤ) - (p.val : ℤ)) < r by omega,
              show Int.natAbs ((q.val : ℤ) - (p.val : ℤ)) ≠ r by omega]
          · intro j hj
            have := (Finset.mem_Icc.mp hj).2
            simp [show j ≠ d by omega]
      · rw [if_pos hsame]
        have hzero : ∀ j : ℕ, blockLap m j p q = 0 := fun j => blockLap_cross m j p q hsame
        simp_rw [hzero]
        simp
  have hB_sym : B.IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, hB_eq]
    by_cases h : p = q
    · simp [h]
    · have h' : q ≠ p := Ne.symm h
      have hs := congrFun (congrFun (shiftedSystem_isSymm m r) p) q
      simp only [Matrix.transpose_apply] at hs
      simp only [h, h', if_false, hs]
      by_cases hc : (p.val < m) = (q.val < m)
      · rw [if_neg (not_not.mpr hc), if_neg (not_not.mpr hc.symm)]
      · rw [if_pos hc, if_pos (Ne.symm hc)]
  have hB_dom : isWeaklyDiagDom B := by
    intro i
    have hdiag : B i i = 8 * (r : ℝ) := by rw [hB_eq]; simp
    rw [hdiag]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, |B i j| =
        ∑ j : Fin (2 * m + 1), if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0 := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, if_false, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      rw [hB_eq, if_neg (Finset.ne_of_mem_erase hj).symm]
      split_ifs <;> simp
    rw [hsum_eq]
    exact cross_block_sum_le m r i
  have hB_off : ∀ i j : Fin (2 * m + 1), i ≠ j → B i j ≤ 0 := fun i j hij => by
    rw [hB_eq, if_neg hij]
    split_ifs
    · exact shiftedSystem_off_nonpos m r i j hij
    · rfl
  have hB_nn := energySq_nonneg_of_diagDom_nonpos hB_sym hB_dom hB_off u
  have hsplit : energySq (shiftedSystem m r) u =
      (∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) * energySq (blockLap m j) u) +
        energySq B u := by
    have heq : shiftedSystem m r =
        (∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) • blockLap m j) + B := by
      dsimp [B]; abel
    rw [heq]
    simp only [energySq, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    calc ∑ p : Fin (2 * m + 1), u p * ∑ q : Fin (2 * m + 1),
            (∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) * blockLap m j p q) * u q
        = ∑ p : Fin (2 * m + 1), ∑ q : Fin (2 * m + 1), ∑ j ∈ Finset.Icc 1 r,
            (-shiftedCoeff r j) * (u p * (blockLap m j p q * u q)) := by
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ p : Fin (2 * m + 1), ∑ j ∈ Finset.Icc 1 r, ∑ q : Fin (2 * m + 1),
            (-shiftedCoeff r j) * (u p * (blockLap m j p q * u q)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 r, ∑ p : Fin (2 * m + 1), ∑ q : Fin (2 * m + 1),
            (-shiftedCoeff r j) * (u p * (blockLap m j p q * u q)) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) *
            ∑ p : Fin (2 * m + 1), u p * ∑ q : Fin (2 * m + 1), blockLap m j p q * u q := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum, Finset.mul_sum]
  linarith

private lemma shiftedSystem_posDef_and_jacobi (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    (shiftedSystem m r).PosDef ∧
    ((2 : ℝ) • diagPart (shiftedSystem m r) - shiftedSystem m r).PosDef := by
  let a1 : ℝ := -shiftedCoeff r 1
  have ha1_pos : 0 < a1 := by
    dsimp [a1, shiftedCoeff]
    split_ifs <;> first | omega | norm_num
  have ha1_eq : a1 = if r = 1 then 1 else 2 := by
    dsimp [a1, shiftedCoeff]
    by_cases h : r = 1
    · subst h; norm_num
    · have : 1 < r := by omega
      simp [h, this]
  let Ares : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    shiftedSystem m r - a1 • blockLap m 1
  have hAres_sym : Ares.IsSymm := by
    ext p q
    simp only [Ares, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := congrFun (congrFun (shiftedSystem_isSymm m r) p) q
    simp only [Matrix.transpose_apply] at h1
    have h2 : blockLap m 1 q p = blockLap m 1 p q := by
      unfold blockLap; split_ifs <;> first | omega | rfl
    rw [h1, h2]
  have hAres_off : ∀ i j : Fin (2 * m + 1), i ≠ j → Ares i j ≤ 0 := by
    intro i j hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [Ares, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hsame : (i.val < m) = (j.val < m)
    · by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · have hd : Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) = 1 := by omega
        have hA : shiftedSystem m r i j = -a1 := by
          dsimp only [shiftedSystem]
          by_cases hi : i.val < m
          · rw [if_pos ⟨hi, hsame ▸ hi⟩]; simp [a1, shiftedCoeff, hd]
          · have hj : ¬ j.val < m := fun h => hi (hsame.symm ▸ h)
            rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]; simp [a1, shiftedCoeff, hd]
        have hL : blockLap m 1 i j = -1 := by
          rw [blockLap_same_off m 1 i j hsame hv, if_pos hd.symm]
        rw [hA, hL]; linarith
      · have hL : blockLap m 1 i j = 0 := by
          rw [blockLap_same_off m 1 i j hsame hv, if_neg (by omega)]
        rw [hL, mul_zero, sub_zero]
        exact shiftedSystem_off_nonpos m r i j hij
    · have hL : blockLap m 1 i j = 0 := blockLap_cross m 1 i j hsame
      rw [hL, mul_zero, sub_zero]
      exact shiftedSystem_off_nonpos m r i j hij
  have hAres_dom' : isWeaklyDiagDom Ares := by
    intro i
    have hdiag_L : blockLap m 1 i i = 2 := blockLap_diag m 1 i
    have hdiag_Ares : Ares i i = (12 * r : ℝ) - 2 - 2 * a1 := by
      simp [Ares, shiftedSystem_diag, hdiag_L]; ring
    rw [hdiag_Ares]
    have hsplit : ∑ j ∈ Finset.univ.erase i, |Ares i j| =
        (∑ j ∈ Finset.univ.erase i, if (i.val < m) = (j.val < m) then |Ares i j| else 0) +
        (∑ j : Fin (2 * m + 1), if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0) := by
      have hcr : ∑ j ∈ Finset.univ.erase i,
            (if (i.val < m) ≠ (j.val < m) then |Ares i j| else 0) =
          ∑ j : Fin (2 * m + 1),
            (if (i.val < m) ≠ (j.val < m) then |shiftedSystem m r i j| else 0) := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, if_false, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        by_cases hc : (i.val < m) ≠ (j.val < m)
        · rw [if_pos hc, if_pos hc]
          have hL : blockLap m 1 i j = 0 := blockLap_cross m 1 i j hc
          simp [Ares, hL]
        · rw [if_neg hc, if_neg hc]
      rw [← hcr, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases h : (i.val < m) = (j.val < m) <;> simp [h]
    rw [hsplit]
    have hcross := cross_block_sum_le m r i
    have hsame : ∑ j ∈ Finset.univ.erase i,
        (if (i.val < m) = (j.val < m) then |Ares i j| else 0) ≤ 4 * (r : ℝ) - 2 - 2 * a1 := by
      by_cases hr1 : r = 1
      · subst hr1
        have hzero : ∑ j ∈ Finset.univ.erase i,
            (if (i.val < m) = (j.val < m) then |Ares i j| else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          split_ifs with hs
          · have hne : i.val ≠ j.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h.symm)
            have hval : Ares i j = 0 := by
              simp only [Ares, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              rw [show a1 = 1 by rw [ha1_eq]; norm_num, one_mul, blockLap_same_off m 1 i j hs hne]
              dsimp only [shiftedSystem]
              have hsc : shiftedCoeff 1 ((j.val : ℤ) - (i.val : ℤ)) =
                  if 1 = Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) then -1 else 0 := by
                dsimp only [shiftedCoeff]
                have hnz : Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≠ 0 := by omega
                rw [if_neg hnz, if_neg (by omega)]
                by_cases h1 : Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) = 1
                · rw [if_pos h1, if_pos h1.symm]
                · rw [if_neg h1, if_neg (Ne.symm h1)]
              by_cases hi : i.val < m
              · rw [if_pos ⟨hi, hs ▸ hi⟩, hsc, sub_self]
              · have hj : ¬ j.val < m := fun h => hi (hs.symm ▸ h)
                rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, hsc, sub_self]
            simp [hval]
          · rfl
        rw [hzero, ha1_eq]; norm_num
      · have hr2 : 2 ≤ r := by omega
        have ha1_v : a1 = 2 := by rw [ha1_eq, if_neg hr1]
        rw [ha1_v]
        have hbd : ∀ (k p : ℕ) (hp : p < k),
            ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
              |shiftedCoeff r ((q.val : ℤ) - (p : ℤ)) +
                (if p + 1 = q.val ∨ q.val + 1 = p then (2 : ℝ) else 0)| ≤ 4 * (r : ℝ) - 6 := by
          intro k p hp
          have hcoeff : ∀ q : Fin k, q ≠ ⟨p, hp⟩ →
              |shiftedCoeff r ((q.val : ℤ) - (p : ℤ)) +
                (if p + 1 = q.val ∨ q.val + 1 = p then (2 : ℝ) else 0)| =
              ∑ d ∈ Finset.Icc 2 r,
                if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
                then (if d < r then (2 : ℝ) else 1) else 0 := by
            intro q hq
            have hne : q.val ≠ p := fun h => hq (Fin.ext h)
            by_cases h1 : Int.natAbs ((q.val : ℤ) - (p : ℤ)) = 1
            · rw [Finset.sum_eq_zero]
              · have hc : p + 1 = q.val ∨ q.val + 1 = p := by omega
                rw [if_pos hc]
                simp [shiftedCoeff, h1, show (1 : ℕ) < r by omega]
              · intro d hd; have := (Finset.mem_Icc.mp hd).1; simp [show 1 ≠ d by omega, h1]
            · have hc : ¬ (p + 1 = q.val ∨ q.val + 1 = p) := by omega
              rw [if_neg hc, add_zero]
              by_cases hle : Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≤ r
              · rw [Finset.sum_eq_single (Int.natAbs ((q.val : ℤ) - (p : ℤ)))]
                · rw [if_pos rfl]
                  dsimp only [shiftedCoeff]
                  rw [if_neg (show Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ 0 by omega)]
                  by_cases hlt : Int.natAbs ((q.val : ℤ) - (p : ℤ)) < r
                  · rw [if_pos hlt, if_pos hlt]; norm_num
                  · rw [if_neg hlt, if_neg hlt]
                    have heq : Int.natAbs ((q.val : ℤ) - (p : ℤ)) = r := by omega
                    rw [if_pos heq]; norm_num
                · intro d _ hd; simp [hd.symm]
                · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) h
              · rw [Finset.sum_eq_zero]
                · simp [shiftedCoeff, show Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ 0 by omega,
                    show ¬ Int.natAbs ((q.val : ℤ) - (p : ℤ)) < r by omega,
                    show Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ r by omega]
                · intro d hd; have := (Finset.mem_Icc.mp hd).2
                  simp [show Int.natAbs ((q.val : ℤ) - (p : ℤ)) ≠ d by omega]
          calc _ = ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
                ∑ d ∈ Finset.Icc 2 r,
                  if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
                  then (if d < r then (2 : ℝ) else 1) else 0 :=
                Finset.sum_congr rfl fun q hq => hcoeff q (Finset.ne_of_mem_erase hq)
            _ = ∑ d ∈ Finset.Icc 2 r,
                  ∑ q ∈ (Finset.univ : Finset (Fin k)).erase ⟨p, hp⟩,
                    if Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d
                    then (if d < r then (2 : ℝ) else 1) else 0 := Finset.sum_comm
            _ ≤ ∑ d ∈ Finset.Icc 2 r, 2 * (if d < r then (2 : ℝ) else 1) := by
                apply Finset.sum_le_sum; intro d hd
                have hdpos : 2 ≤ d := (Finset.mem_Icc.mp hd).1
                have hcard : ((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
                    (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).card ≤ 2 := by
                  have hsub : ((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter
                      (fun q => Int.natAbs ((q.val : ℤ) - (p : ℤ)) = d)).image Fin.val ⊆ {p + d, p - d} := by
                    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨q, hq, rfl⟩ := hx
                    have := (Finset.mem_filter.mp hq).2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                  calc _ = (((Finset.univ.erase (⟨p, hp⟩ : Fin k)).filter _).image Fin.val).card :=
                          (Finset.card_image_of_injective _ Fin.val_injective).symm
                    _ ≤ ({p + d, p - d} : Finset ℕ).card := Finset.card_le_card hsub
                    _ ≤ 2 := Finset.card_le_two
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hval_nn : 0 ≤ (if d < r then (2 : ℝ) else 1) := by split_ifs <;> norm_num
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hval_nn
            _ = 4 * (r : ℝ) - 6 := by
                rw [show Finset.Icc 2 r = insert r (Finset.Icc 2 (r - 1)) by ext d; simp; omega,
                    Finset.sum_insert (by simp; omega)]
                have hlt : ∑ d ∈ Finset.Icc 2 (r - 1), 2 * (if d < r then (2 : ℝ) else 1) =
                    4 * ((r - 2 : ℕ) : ℝ) := by
                  have : ∀ d ∈ Finset.Icc 2 (r - 1), 2 * (if d < r then (2 : ℝ) else 1) = 4 := by
                    intro d hd; have := (Finset.mem_Icc.mp hd).2; rw [if_pos (by omega)]; norm_num
                  rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  simp [show r - 1 + 1 - 2 = r - 2 by omega]; ring
                rw [hlt, if_neg (lt_irrefl r), show ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 by simpa using Nat.cast_sub (R := ℝ) hr2]; ring
        have hconv : ∑ j ∈ Finset.univ.erase i,
            (if (i.val < m) = (j.val < m) then |Ares i j| else 0) =
            ∑ j : Fin (2 * m + 1),
              (if j = i then 0 else if (i.val < m) = (j.val < m) then |Ares i j| else 0) := by
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
          simp only [if_true, add_zero]
          apply Finset.sum_congr rfl; intro j hj; rw [if_neg (Finset.ne_of_mem_erase hj)]
        rw [hconv]
        have hsp_a := sum_fin_two_mul_add_one m
          (fun j : Fin (2 * m + 1) => if j = i then (0 : ℝ)
            else if (i.val < m) = (j.val < m) then |Ares i j| else 0)
        rw [hsp_a]
        by_cases hi : i.val < m
        · have h2 : ∑ j : Fin (m + 1), (if (⟨m + j.val, by omega⟩ : Fin (2 * m + 1)) = i then 0
                else if (i.val < m) = (m + j.val < m) then |Ares i ⟨m + j.val, by omega⟩| else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hi, show ¬ (m + j.val < m) by omega]
          rw [h2, add_zero, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ ⟨i.val, hi⟩)]
          simp only [if_true, add_zero]
          calc _ = ∑ j ∈ (Finset.univ : Finset (Fin m)).erase ⟨i.val, hi⟩,
                |shiftedCoeff r ((j.val : ℤ) - (i.val : ℤ)) +
                  (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (2 : ℝ) else 0)| := by
                apply Finset.sum_congr rfl; intro j hj
                have hne : i.val ≠ j.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h.symm)
                have hne' : (⟨j.val, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h =>
                  hne (congrArg Fin.val h).symm
                simp only [hne', if_false, hi, j.isLt, if_true, Ares, Matrix.sub_apply,
                  Matrix.smul_apply, smul_eq_mul, ha1_v, shiftedSystem, and_self]
                rw [blockLap_same_off m 1 i ⟨j.val, by omega⟩ (by simp [hi, j.isLt]) hne]
                by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
                · have hd : 1 = Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) := by omega
                  rw [if_pos hd, if_pos h1]; ring_nf
                · have hd : 1 ≠ Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) := by omega
                  rw [if_neg hd, if_neg h1]; ring_nf
            _ ≤ 4 * (r : ℝ) - 6 := hbd m i.val hi
          linarith
        · have hi' : m ≤ i.val := by omega
          have h1 : ∑ j : Fin m, (if (⟨j.val, by omega⟩ : Fin (2 * m + 1)) = i then 0
                else if (i.val < m) = (j.val < m) then |Ares i ⟨j.val, by omega⟩| else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [hi, j.isLt]
          rw [h1, zero_add, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨i.val - m, by omega⟩ : Fin (m + 1)))]
          have hmeq : (⟨m + (i.val - m), by omega⟩ : Fin (2 * m + 1)) = i := Fin.ext (by dsimp; omega)
          simp only [hmeq, if_true, add_zero]
          calc _ = ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase ⟨i.val - m, by omega⟩,
                |shiftedCoeff r ((j.val : ℤ) - ((i.val - m : ℕ) : ℤ)) +
                  (if (i.val - m) + 1 = j.val ∨ j.val + 1 = (i.val - m) then (2 : ℝ) else 0)| := by
                apply Finset.sum_congr rfl; intro j hj
                have hne : i.val - m ≠ j.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h.symm)
                have hne_i : i.val ≠ m + j.val := by omega
                have hne' : (⟨m + j.val, by omega⟩ : Fin (2 * m + 1)) ≠ i := fun h =>
                  hne_i (congrArg Fin.val h).symm
                simp only [hne', if_false, hi, show ¬ (m + j.val < m) by omega, if_true, Ares,
                  Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ha1_v, shiftedSystem,
                  hi', show m ≤ m + j.val by omega, and_self, show ¬ i.val < m by omega,
                  false_and, if_false]
                rw [blockLap_same_off m 1 i ⟨m + j.val, by omega⟩ (by simp [hi, show ¬ m + j.val < m by omega]) hne_i]
                have harg : ((m + j.val : ℕ) : ℤ) - (i.val : ℤ) = (j.val : ℤ) - ((i.val - m : ℕ) : ℤ) := by
                  push_cast; omega
                rw [harg]
                by_cases h1 : i.val - m + 1 = j.val ∨ j.val + 1 = i.val - m
                · have hd : 1 = Int.natAbs ((j.val : ℤ) - ((i.val - m : ℕ) : ℤ)) := by omega
                  rw [if_pos hd, if_pos h1]; ring_nf
                · have hd : 1 ≠ Int.natAbs ((j.val : ℤ) - ((i.val - m : ℕ) : ℤ)) := by omega
                  rw [if_neg hd, if_neg h1]; ring_nf
            _ ≤ 4 * (r : ℝ) - 6 := hbd (m + 1) (i.val - m) (by omega)
          linarith
    linarith
  have hA_pd : (shiftedSystem m r).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using shiftedSystem_isSymm m r, ?_⟩
    intro u hu
    change 0 < energySq (shiftedSystem m r) u
    have h1 := energySq_nonneg_of_diagDom_nonpos hAres_sym hAres_dom' hAres_off u
    have h2 : (blockLap m 1).PosDef := blockLap_one_posDef m (by omega)
    have h3 := energySq_pos_of_posDef h2 hu
    have hsplit : energySq (shiftedSystem m r) u =
        a1 * energySq (blockLap m 1) u + energySq Ares u := by
      have heq : shiftedSystem m r = a1 • blockLap m 1 + Ares := by
        dsimp [Ares]; abel
      rw [heq]
      simp only [energySq, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
    rw [hsplit]
    nlinarith only [h1, h3, ha1_pos]
  have h2DA_pd : ((2 : ℝ) • diagPart (shiftedSystem m r) - shiftedSystem m r).PosDef := by
    let B2 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
      ((2 : ℝ) • diagPart (shiftedSystem m r) - shiftedSystem m r) -
        a1 • ((4 : ℝ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
          blockLap m 1)
    have hB2_eq : ∀ i j : Fin (2 * m + 1),
        B2 i j = if i = j then Ares i i else -Ares i j := by
      intro i j
      simp only [B2, Ares, diagPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.diag_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [blockLap_diag]; ring
      · simp [hij]; ring
    have hB2_sym : B2.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, hB2_eq]
      have hs := congrFun (congrFun hAres_sym i) j
      simp only [Matrix.transpose_apply] at hs
      by_cases h : i = j <;> simp [h, ne_comm, hs]
    have hB2_dom : isWeaklyDiagDom B2 := by
      intro i
      rw [hB2_eq, if_pos rfl]
      have : ∑ j ∈ Finset.univ.erase i, |B2 i j| = ∑ j ∈ Finset.univ.erase i, |Ares i j| :=
        Finset.sum_congr rfl fun j hj => by
          rw [hB2_eq, if_neg (Finset.ne_of_mem_erase hj).symm, abs_neg]
      rw [this]
      exact hAres_dom' i
    have hB2_off : ∀ i j : Fin (2 * m + 1), i ≠ j → 0 ≤ B2 i j := fun i j hij => by
      rw [hB2_eq, if_neg hij]
      linarith [hAres_off i j hij]
    have h4L_pd : ((4 : ℝ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
        blockLap m 1).PosDef := by
      have hL := four_sub_laplacianLike_one_posDef m (by omega)
      have hR := four_sub_laplacianLike_one_posDef (m + 1) (by omega)
      have hSym : ((4 : ℝ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
          blockLap m 1).IsSymm := by
        ext p q
        simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        have hb : blockLap m 1 q p = blockLap m 1 p q := by
          unfold blockLap; split_ifs <;> first | omega | rfl
        rw [hb]; by_cases h : p = q <;> simp [h, eq_comm]
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hSym, ?_⟩
      intro u hu
      change 0 < energySq _ u
      let uL : Fin m → ℝ := fun p => u ⟨p.val, by omega⟩
      let uR : Fin (m + 1) → ℝ := fun p => u ⟨m + p.val, by omega⟩
      have hsp : energySq ((4 : ℝ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
            blockLap m 1) u =
          energySq ((4 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - laplacianLike m 1) uL +
          energySq ((4 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - laplacianLike (m + 1) 1) uR := by
        have h1 : ∀ (K : ℕ) (M : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ),
            energySq ((4 : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) - M) v =
              4 * ∑ p : Fin K, (v p) ^ 2 - energySq M v := by
          intro K M v
          simp only [energySq, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub,
            Finset.sum_sub_distrib]
          congr 1; apply Finset.sum_congr rfl; intro p _; simp [Finset.sum_ite_eq, sq]; ring
        rw [h1 (2 * m + 1) (blockLap m 1) u,
            h1 m (laplacianLike m 1) uL,
            h1 (m + 1) (laplacianLike (m + 1) 1) uR,
            blockLap_quad_eq m 1 u]
        have hs : ∑ p : Fin (2 * m + 1), (u p) ^ 2 =
            ∑ p : Fin m, (uL p) ^ 2 + ∑ p : Fin (m + 1), (uR p) ^ 2 := by
          exact sum_fin_two_mul_add_one m (fun p => (u p) ^ 2)
        linarith
      rw [hsp]
      have hnnL := energySq_nonneg_of_posDef hL uL
      have hnnR := energySq_nonneg_of_posDef hR uR
      by_cases hL0 : uL = 0
      · have hRne : uR ≠ 0 := fun hR0 => hu <| by
          funext p; by_cases hp : p.val < m
          · exact congrFun hL0 ⟨p.val, hp⟩
          · have h := congrFun hR0 ⟨p.val - m, by omega⟩
            dsimp [uR] at h
            have hpe : (⟨m + (p.val - m), by omega⟩ : Fin (2 * m + 1)) = p := Fin.ext (by dsimp; omega)
            rwa [hpe] at h
        linarith [energySq_pos_of_posDef hR hRne]
      · linarith [energySq_pos_of_posDef hL hL0]
    have h2S : ((2 : ℝ) • diagPart (shiftedSystem m r) - shiftedSystem m r).IsSymm := by
      ext i j
      simp only [diagPart, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.diag_apply, smul_eq_mul]
      have hs := congrFun (congrFun (shiftedSystem_isSymm m r) i) j
      simp only [Matrix.transpose_apply] at hs
      by_cases h : i = j <;> simp [h, eq_comm, hs]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian, Matrix.IsSymm] using h2S, ?_⟩
    intro u hu
    change 0 < energySq _ u
    have h1 := energySq_nonneg_of_diagDom_nonneg hB2_sym hB2_dom hB2_off u
    have h2 := energySq_pos_of_posDef h4L_pd hu
    have hsplit : energySq ((2 : ℝ) • diagPart (shiftedSystem m r) - shiftedSystem m r) u =
        a1 * energySq ((4 : ℝ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
          blockLap m 1) u + energySq B2 u := by
      have heq : ((2 : ℝ) • diagPart (shiftedSystem m r) - shiftedSystem m r) =
          a1 • ((4 : ℝ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) -
            blockLap m 1) + B2 := by
        dsimp [B2]; abel
      rw [heq]
      simp only [energySq, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _; ring
    rw [hsplit]
    nlinarith only [h1, h2, ha1_pos]
  exact ⟨hA_pd, h2DA_pd⟩

private lemma interp_approx_1D (m : ℕ) (ν : Fin (2 * m + 1) → ℝ) :
    ∃ v : Fin m → ℝ,
      2 * ∑ p : Fin (2 * m + 1), (ν p - (prolongation m).mulVec v p) ^ 2 ≤
        energySq (laplacianLike (2 * m + 1) 1) ν := by
  let v : Fin m → ℝ := fun j => ν ⟨2 * j.val + 1, by omega⟩
  refine ⟨v, ?_⟩
  rw [laplacianLike_one_quad (2 * m + 1) (by omega) ν]
  -- Split fine sum into even indices and odd indices
  have hodd_zero : ∀ j : Fin m, (ν ⟨2 * j.val + 1, by omega⟩ - (prolongation m).mulVec v ⟨2 * j.val + 1, by omega⟩) ^ 2 = 0 := by
    intro j
    rw [prolongation_mulVec_apply, dif_pos (by dsimp; omega)]
    have hj : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    rw [hj]; dsimp [v]; ring
  have heven_split : ∑ p : Fin (2 * m + 1), (ν p - (prolongation m).mulVec v p) ^ 2 =
      ∑ k : Fin (m + 1), (ν ⟨2 * k.val, by omega⟩ - (prolongation m).mulVec v ⟨2 * k.val, by omega⟩) ^ 2 := by
    let f : Fin (2 * m + 1) → ℝ := fun p => (ν p - (prolongation m).mulVec v p) ^ 2
    change ∑ p : Fin (2 * m + 1), f p = ∑ k : Fin (m + 1), f ⟨2 * k.val, by omega⟩
    have hsum : ∀ n : ℕ, ∀ g : Fin (2 * n + 1) → ℝ,
        ∑ p : Fin (2 * n + 1), g p =
          (∑ k : Fin (n + 1), g ⟨2 * k.val, by omega⟩) +
          (∑ j : Fin n, g ⟨2 * j.val + 1, by omega⟩) := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ t ih =>
        intro g
        let e : Fin ((2 * t + 1) + 2) ≃ Fin (2 * (t + 1) + 1) := finCongr (by omega)
        rw [← Equiv.sum_comp e]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hih := ih (fun p => g ⟨p.val, by omega⟩)
        have hcast : ∑ i : Fin (2 * t + 1), g (e i.castSucc.castSucc) = ∑ p : Fin (2 * t + 1), g ⟨p.val, by omega⟩ := rfl
        rw [hcast, hih]
        have hR1 := Fin.sum_univ_castSucc (fun k : Fin (t + 2) => g ⟨2 * k.val, by omega⟩)
        have hR2 := Fin.sum_univ_castSucc (fun j : Fin (t + 1) => g ⟨2 * j.val + 1, by omega⟩)
        rw [hR1, hR2]
        have hA : e (Fin.last (2 * t + 1)).castSucc = ⟨2 * t + 1, by omega⟩ := Fin.ext (by dsimp [e])
        have hB : e (Fin.last (2 * t + 2)) = ⟨2 * (t + 1), by omega⟩ := Fin.ext (by dsimp [e]; omega)
        have hC : (⟨2 * (Fin.last (t + 1)).val, by omega⟩ : Fin (2 * (t + 1) + 1)) = ⟨2 * (t + 1), by omega⟩ := rfl
        have hD : (⟨2 * (Fin.last t).val + 1, by omega⟩ : Fin (2 * (t + 1) + 1)) = ⟨2 * t + 1, by omega⟩ := rfl
        rw [hA, hB, hC, hD]
        simp only [Fin.val_castSucc]
        ring
    rw [hsum m f]
    have hz : ∑ j : Fin m, f ⟨2 * j.val + 1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => hodd_zero j
    rw [hz, add_zero]
  rw [heven_split]
  -- Define ghost-padded odd values w(k) = ν(2k-1) for 1 <= k <= m, 0 otherwise
  let w : ℕ → ℝ := fun k => if h : 1 ≤ k ∧ k ≤ m then ν ⟨2 * k - 1, by omega⟩ else 0
  have heven_le : ∀ k : Fin (m + 1),
      2 * (ν ⟨2 * k.val, by omega⟩ - (prolongation m).mulVec v ⟨2 * k.val, by omega⟩) ^ 2 ≤
        (ν ⟨2 * k.val, by omega⟩ - w k.val) ^ 2 +
        (w (k.val + 1) - ν ⟨2 * k.val, by omega⟩) ^ 2 := by
    intro k
    rw [prolongation_mulVec_apply, dif_neg (by dsimp; omega)]
    have hL : (if h1 : 0 < 2 * k.val then v ⟨2 * k.val / 2 - 1, by omega⟩ else 0) = w k.val := by
      dsimp [w, v]
      by_cases h0 : 0 < 2 * k.val
      · rw [dif_pos h0, dif_pos ⟨by omega, by omega⟩]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [dif_neg h0, dif_neg (by omega)]
    have hR : (if h2 : 2 * k.val < 2 * m then v ⟨2 * k.val / 2, by omega⟩ else 0) = w (k.val + 1) := by
      dsimp [w, v]
      by_cases h2 : 2 * k.val < 2 * m
      · rw [dif_pos h2, dif_pos ⟨by omega, by omega⟩]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [dif_neg h2, dif_neg (by omega)]
    rw [hL, hR]
    nlinarith only [sq_nonneg (w k.val - w (k.val + 1))]
  have hbound : 2 * ∑ k : Fin (m + 1),
        (ν ⟨2 * k.val, by omega⟩ - (prolongation m).mulVec v ⟨2 * k.val, by omega⟩) ^ 2 ≤
      ∑ k : Fin (m + 1),
        ((ν ⟨2 * k.val, by omega⟩ - w k.val) ^ 2 +
          (w (k.val + 1) - ν ⟨2 * k.val, by omega⟩) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => heven_le k
  have hpair_eq : ∑ k : Fin (m + 1),
        ((ν ⟨2 * k.val, by omega⟩ - w k.val) ^ 2 +
          (w (k.val + 1) - ν ⟨2 * k.val, by omega⟩) ^ 2) =
      (ν ⟨0, by omega⟩) ^ 2 + (ν ⟨2 * m, by omega⟩) ^ 2 +
        ∑ i : Fin (2 * m), (ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩) ^ 2 := by
    have hsum_even : ∀ n : ℕ, ∀ g : Fin (2 * n + 1) → ℝ,
        ∑ i : Fin (2 * n), (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) ^ 2 =
          ∑ k : Fin n, ((g ⟨2 * k.val + 1, by omega⟩ - g ⟨2 * k.val, by omega⟩) ^ 2 +
            (g ⟨2 * k.val + 2, by omega⟩ - g ⟨2 * k.val + 1, by omega⟩) ^ 2) := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ t ih =>
        intro g
        let e : Fin ((2 * t) + 2) ≃ Fin (2 * (t + 1)) := finCongr (by omega)
        rw [← Equiv.sum_comp e]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hih := ih (fun p => g ⟨p.val, by omega⟩)
        have hcast : ∑ i : Fin (2 * t), (g ⟨(e i.castSucc.castSucc).val + 1, by omega⟩ -
            g ⟨(e i.castSucc.castSucc).val, by omega⟩) ^ 2 =
            ∑ i : Fin (2 * t), (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) ^ 2 := rfl
        rw [hcast, hih]
        rw [Fin.sum_univ_castSucc (n := t)]
        have hA1 : (e (Fin.last (2 * t)).castSucc).val = 2 * t := rfl
        have hB1 : (e (Fin.last (2 * t + 1))).val = 2 * t + 1 := rfl
        simp only [hA1, hB1, Fin.val_castSucc, Fin.val_last]
        ring
    rw [hsum_even m ν]
    have hrew : ∀ n : ℕ, ∀ (a : Fin (n + 1) → ℝ) (b : ℕ → ℝ),
        ∑ k : Fin (n + 1), ((a k - b k.val) ^ 2 + (b (k.val + 1) - a k) ^ 2) =
          (a ⟨0, by omega⟩ - b 0) ^ 2 + (b (n + 1) - a ⟨n, by omega⟩) ^ 2 +
          ∑ k : Fin n, ((b (k.val + 1) - a ⟨k.val, by omega⟩) ^ 2 +
            (a ⟨k.val + 1, by omega⟩ - b (k.val + 1)) ^ 2) := by
      intro n
      induction n with
      | zero => intro a b; simp
      | succ t ih =>
        intro a b
        rw [Fin.sum_univ_castSucc (n := t + 1)]
        have hih := ih (fun k => a ⟨k.val, by omega⟩) b
        have hcast : ∑ i : Fin (t + 1), ((a i.castSucc - b i.castSucc.val) ^ 2 +
            (b (i.castSucc.val + 1) - a i.castSucc) ^ 2) =
            ∑ k : Fin (t + 1), ((a ⟨k.val, by omega⟩ - b k.val) ^ 2 +
              (b (k.val + 1) - a ⟨k.val, by omega⟩) ^ 2) := rfl
        rw [hcast, hih]
        rw [Fin.sum_univ_castSucc (n := t)]
        have h0 : (⟨0, by omega⟩ : Fin (t + 2)) = (⟨0, by omega⟩ : Fin (t + 2)) := rfl
        have h1 : (⟨t, by omega⟩ : Fin (t + 2)) = (Fin.last t).castSucc := rfl
        have h2 : (⟨t + 1, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) := rfl
        simp only [Fin.val_castSucc, Fin.val_last, h1, h2]
        ring
    rw [hrew m (fun k => ν ⟨2 * k.val, by omega⟩) w]
    have hw0 : w 0 = 0 := by simp [w]
    have hwm : w (m + 1) = 0 := by simp [w]
    rw [hw0, hwm]
    simp only [sub_zero, zero_sub, neg_sq, zero_mul]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    have hwk : w (k.val + 1) = ν ⟨2 * k.val + 1, by omega⟩ := by
      dsimp [w]; rw [dif_pos ⟨by omega, by omega⟩]; exact congrArg ν (Fin.ext (by dsimp; omega))
    rw [hwk]
    have he : (⟨2 * (k.val + 1), by omega⟩ : Fin (2 * m + 1)) = ⟨2 * k.val + 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    ring
  have hcast_last : (ν ⟨2 * m + 1 - 1, by omega⟩) ^ 2 = (ν ⟨2 * m, by omega⟩) ^ 2 :=
    congrArg (fun x => (ν x) ^ 2) (Fin.ext (by dsimp))
  have hcast_sum : ∑ i : Fin (2 * m + 1 - 1), (ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩) ^ 2 =
      ∑ i : Fin (2 * m), (ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩) ^ 2 := by
    let e : Fin (2 * m) ≃ Fin (2 * m + 1 - 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e]; rfl
  rw [hcast_last, hcast_sum]
  linarith only [hbound, hpair_eq]

private lemma shiftedSystem_all (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let A := shiftedSystem m r
    let P := prolongation m
    let R := restriction m
    A.IsSymm ∧
    isWeaklyDiagDom A ∧
    (∀ i : Fin (2 * m + 1), 0 < A i i) ∧
    (∀ i j : Fin (2 * m + 1), i ≠ j → A i j ≤ 0) ∧
    A.PosDef ∧
    ((2 : ℝ) • diagPart A - A).PosDef ∧
    (∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ ν : Fin (2 * m + 1) → ℝ,
      energySq A (jacobiStep A ω ν) ≤
        energySq A ν - ω * (2 - 2 * ω) * ∑ i : Fin (2 * m + 1), (A.mulVec ν i) ^ 2 / A i i) ∧
    (∀ ν : Fin (2 * m + 1) → ℝ,
      ∃ v : Fin m → ℝ, energySq (diagPart A) (ν - P.mulVec v) ≤ 24 * energySq A ν) ∧
    (∀ ν : Fin (2 * m + 1) → ℝ,
      P.mulVec ((galerkin m A)⁻¹.mulVec (R.mulVec (A.mulVec ν))) =
        P.mulVec ((P.transpose * A * P)⁻¹.mulVec (P.transpose.mulVec (A.mulVec ν)))) ∧
    (∀ ν : Fin (2 * m + 1) → ℝ,
      Real.sqrt (energySq A (jacobiStep A (1 / 2) (coarseCorr A P ν))) ≤
        Real.sqrt (47 / 48) * Real.sqrt (energySq A ν)) ∧
    Real.sqrt (47 / 48) < 1 := by
  dsimp only
  let A := shiftedSystem m r
  let P := prolongation m
  let R := restriction m
  have hSym := shiftedSystem_isSymm m r
  have hDom := shiftedSystem_isWeaklyDiagDom m r hr
  have hDpos : ∀ i : Fin (2 * m + 1), 0 < A i i := fun i => by
    change 0 < shiftedSystem m r i i
    rw [shiftedSystem_diag]; have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith only [hrr]
  have hOff := shiftedSystem_off_nonpos m r
  obtain ⟨hApd, h2DA⟩ := shiftedSystem_posDef_and_jacobi m r hr hrm
  have hη₀ : ∀ z : Fin (2 * m + 1) → ℝ, energySq A z ≤ 2 * energySq (diagPart A) z := by
    intro z
    have hnn := energySq_nonneg_of_posDef h2DA z
    have hsp : energySq ((2 : ℝ) • diagPart A - A) z =
        2 * energySq (diagPart A) z - energySq A z := by
      simp only [energySq, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    linarith
  have hsmooth : ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∀ ν : Fin (2 * m + 1) → ℝ,
      energySq A (jacobiStep A ω ν) ≤
        energySq A ν - ω * (2 - 2 * ω) * ∑ i : Fin (2 * m + 1), (A.mulVec ν i) ^ 2 / A i i := by
    intro ω hω0 hω1 ν
    rw [show 2 - 2 * ω = 2 - ω * 2 by ring]
    exact energySq_jacobiStep hApd hω0 (le_refl _) hη₀ ν
  have happrox : ∀ ν : Fin (2 * m + 1) → ℝ,
      ∃ v : Fin m → ℝ, energySq (diagPart A) (ν - P.mulVec v) ≤ 24 * energySq A ν := by
    intro ν
    obtain ⟨v, hv⟩ := interp_approx_1D m ν
    refine ⟨v, ?_⟩
    have h1 := shiftedSystem_decomp_cross m r hr ν
    have h2 : ∑ j ∈ Finset.Icc 1 r, energySq (blockLap m j) ν ≤
        ∑ j ∈ Finset.Icc 1 r, (-shiftedCoeff r j) * energySq (blockLap m j) ν := by
      apply Finset.sum_le_sum; intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjr := (Finset.mem_Icc.mp hj).2
      have hc : (1 : ℝ) ≤ -shiftedCoeff r j := by
        simp only [shiftedCoeff, show Int.natAbs (j : ℤ) = j by omega, show j ≠ 0 by omega, if_false]
        split_ifs <;> first | omega | norm_num
      have hpd_j : 0 ≤ energySq (blockLap m j) ν := by
        have hdom_j : isWeaklyDiagDom (blockLap m j) := by
          intro i
          have hdi : blockLap m j i i = 2 := blockLap_diag m j i
          rw [hdi]
          have hcard : ((Finset.univ.erase i).filter
              (fun q => i.val + j = q.val ∨ q.val + j = i.val)).card ≤ 2 := by
            have hsub : ((Finset.univ.erase i).filter
                (fun q => i.val + j = q.val ∨ q.val + j = i.val)).image Fin.val ⊆ {i.val + j, i.val - j} := by
              intro x hx; rw [Finset.mem_image] at hx; obtain ⟨q, hq, rfl⟩ := hx
              have := (Finset.mem_filter.mp hq).2
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            calc _ = (((Finset.univ.erase i).filter _).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ ({i.val + j, i.val - j} : Finset ℕ).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
          have hle_ind : ∑ q ∈ Finset.univ.erase i, |blockLap m j i q| ≤
              ∑ q ∈ Finset.univ.erase i, (if i.val + j = q.val ∨ q.val + j = i.val then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum; intro q hq
            have hne : i.val ≠ q.val := fun h => Finset.ne_of_mem_erase hq (Fin.ext h.symm)
            unfold blockLap
            split_ifs <;> first | omega | norm_num
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hle_ind
          exact le_trans hle_ind (by exact_mod_cast hcard)
        have hsym_j : (blockLap m j).IsSymm := by
          ext p q; simp only [Matrix.transpose_apply]; unfold blockLap; split_ifs <;> first | omega | rfl
        have hoff_j : ∀ p q : Fin (2 * m + 1), p ≠ q → blockLap m j p q ≤ 0 := by
          intro p q hpq; have hne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
          by_cases hsame : (p.val < m) = (q.val < m)
          · rw [blockLap_same_off m j p q hsame hne]; split_ifs <;> norm_num
          · rw [blockLap_cross m j p q hsame]
        exact energySq_nonneg_of_diagDom_nonpos hsym_j hdom_j hoff_j ν
      nlinarith only [hc, hpd_j]
    have h3 : ((r : ℝ) / 2) * energySq (blockLap m 1) ν ≤
        ∑ j ∈ Finset.Icc 1 r, energySq (blockLap m j) ν := by
      have hpd := blockLap_combo_posDef m r (by omega) hr
      have hnn := energySq_nonneg_of_posDef hpd ν
      have hsp := energySq_avg_sub (l := r) (blockLap m) ν
      rw [hsp] at hnn
      have hrp : (0 : ℝ) < (r : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left (show energySq (blockLap m 1) ν ≤
          (2 / (r : ℝ)) * ∑ j ∈ Finset.Icc 1 r, energySq (blockLap m j) ν by linarith)
          (show 0 ≤ (r : ℝ) / 2 by positivity)
      rw [show (r : ℝ) / 2 * ((2 / (r : ℝ)) * ∑ j ∈ Finset.Icc 1 r, energySq (blockLap m j) ν) =
          ∑ j ∈ Finset.Icc 1 r, energySq (blockLap m j) ν by field_simp [hrp.ne']] at this
      exact this
    have h4 : energySq (laplacianLike (2 * m + 1) 1) ν ≤
        2 * energySq (blockLap m 1) ν := two_blockLap_sub_full_le m (by omega) ν
    have hL1_nn : 0 ≤ energySq (laplacianLike (2 * m + 1) 1) ν :=
      energySq_nonneg_of_posDef (laplacianLike_one_posDef (2 * m + 1) (by omega)) ν
    have ha0_eq : energySq (diagPart A) (ν - P.mulVec v) =
        ((12 * r : ℝ) - 2) * ∑ p : Fin (2 * m + 1), (ν p - P.mulVec v p) ^ 2 := by
      rw [energySq_diagPart, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      change shiftedSystem m r p p * (ν p - P.mulVec v p) ^ 2 = ((12 * r : ℝ) - 2) * (ν p - P.mulVec v p) ^ 2
      rw [shiftedSystem_diag]
    rw [ha0_eq]
    have ha0_pos : (0 : ℝ) < (12 * r : ℝ) - 2 := by
      have hrr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith only [hrr]
    have hchain : ((12 * r : ℝ) - 2) / 48 * energySq (laplacianLike (2 * m + 1) 1) ν ≤
        energySq A ν := by
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
      nlinarith only [h1, h2, h3, h4, hL1_nn, hr_nn]
    nlinarith only [hv, ha0_pos, hchain]
  have hgal_eq : ∀ ν : Fin (2 * m + 1) → ℝ,
      P.mulVec ((galerkin m A)⁻¹.mulVec (R.mulVec (A.mulVec ν))) =
        P.mulVec ((P.transpose * A * P)⁻¹.mulVec (P.transpose.mulVec (A.mulVec ν))) := by
    intro ν
    have hG := galerkin_eq_half_ptap m A
    have hR : R = (1 / 2 : ℝ) • P.transpose := by
      ext i j; simp [P, R, prolongation]
    have hinv : (galerkin m A)⁻¹ = (2 : ℝ) • (P.transpose * A * P)⁻¹ := by
      rw [hG]
      have hAc := ptap_posDef hApd (prolongation_injective m)
      have hmul : ((1 / 2 : ℝ) • (P.transpose * A * P)) * ((2 : ℝ) • (P.transpose * A * P)⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hAc.det_pos))
      have hdet : IsUnit ((1 / 2 : ℝ) • (P.transpose * A * P)).det := by
        rw [Matrix.det_smul]
        exact (isUnit_iff_ne_zero.mpr (by positivity)).mul
          (isUnit_iff_ne_zero.mpr (ne_of_gt hAc.det_pos))
      have hleft := Matrix.nonsing_inv_mul _ hdet
      calc ((1 / 2 : ℝ) • (P.transpose * A * P))⁻¹
          = ((1 / 2 : ℝ) • (P.transpose * A * P))⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((1 / 2 : ℝ) • (P.transpose * A * P))⁻¹ *
              (((1 / 2 : ℝ) • (P.transpose * A * P)) * ((2 : ℝ) • (P.transpose * A * P)⁻¹)) := by
              rw [hmul]
        _ = (2 : ℝ) • (P.transpose * A * P)⁻¹ := by
              rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
    rw [hinv, hR]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    norm_num
  have htgm := (abstract_tgm (2 * m + 1) m A 2 (1 / 2) (1 / 2)
      hApd (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη₀).2
      P 24 (prolongation_injective m) (by norm_num) (by norm_num) happrox
  have hrate : ∀ ν : Fin (2 * m + 1) → ℝ,
      Real.sqrt (energySq A (jacobiStep A (1 / 2) (coarseCorr A P ν))) ≤
        Real.sqrt (47 / 48) * Real.sqrt (energySq A ν) := by
    intro ν
    have h := htgm.2 ν
    rwa [show (1 : ℝ) - (1 / 2) / 24 = 47 / 48 by norm_num] at h
  have hlt1 : Real.sqrt (47 / 48) < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hSym, hDom, hDpos, hOff, hApd, h2DA, hsmooth, happrox, hgal_eq, hrate, hlt1⟩

private lemma sec4_counterexamples :
    let A := shiftedSystem 1 1
    let e0 : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else 0
    energySq A e0 - (1 / 2 : ℝ) * ∑ i : Fin 3, (A.mulVec e0 i) ^ 2 / A i i <
      energySq A (jacobiStep A (1 / 10) e0) ∧
    ∀ v : Fin 1 → ℝ,
      (1 / 24 : ℝ) * energySq A e0 < energySq (diagPart A) (e0 - (prolongation 1).mulVec v) := by
  dsimp only
  let A := shiftedSystem 1 1
  let e0 : Fin 3 → ℝ := fun i => if i.val = 0 then 1 else 0
  have hA00 : A 0 0 = 10 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA01 : A 0 1 = -4 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA02 : A 0 2 = -4 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA10 : A 1 0 = -4 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA11 : A 1 1 = 10 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA12 : A 1 2 = -1 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA20 : A 2 0 = -4 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA21 : A 2 1 = -1 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hA22 : A 2 2 = 10 := by norm_num [A, shiftedSystem, shiftedCoeff]
  have hAe0 : A.mulVec e0 0 = 10 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, hA00]
  have hAe1 : A.mulVec e0 1 = -4 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, hA10]
  have hAe2 : A.mulVec e0 2 = -4 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, hA20]
  have he : energySq A e0 = 10 := by
    change dotProduct e0 (A.mulVec e0) = 10
    rw [dotProduct, Fin.sum_univ_three, hAe0]
    simp [e0]
  constructor
  · have hsum : ∑ i : Fin 3, (A.mulVec e0 i) ^ 2 / A i i = 66 / 5 := by
      rw [Fin.sum_univ_three, hAe0, hAe1, hAe2, hA00, hA11, hA22]; norm_num
    have hS0 : jacobiStep A (1 / 10) e0 0 = 9 / 10 := by
      dsimp only [jacobiStep, e0]; rw [hAe0, hA00]; norm_num
    have hS1 : jacobiStep A (1 / 10) e0 1 = 1 / 25 := by
      dsimp only [jacobiStep, e0]; rw [hAe1, hA11]; norm_num
    have hS2 : jacobiStep A (1 / 10) e0 2 = 1 / 25 := by
      dsimp only [jacobiStep, e0]; rw [hAe2, hA22]; norm_num
    have hAS : energySq A (jacobiStep A (1 / 10) e0) = 9441 / 1250 := by
      let u := jacobiStep A (1 / 10) e0
      have hu0 : u 0 = 9 / 10 := hS0
      have hu1 : u 1 = 1 / 25 := hS1
      have hu2 : u 2 = 1 / 25 := hS2
      change u ⬝ᵥ A.mulVec u = 9441 / 1250
      rw [dotProduct, Fin.sum_univ_three]
      change u 0 * (A.mulVec u 0) + u 1 * (A.mulVec u 1) + u 2 * (A.mulVec u 2) = 9441 / 1250
      have hm0 : A.mulVec u 0 = 217 / 25 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA00, hA01, hA02, hu0, hu1, hu2]; norm_num
      have hm1 : A.mulVec u 1 = -81 / 25 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA10, hA11, hA12, hu0, hu1, hu2]; norm_num
      have hm2 : A.mulVec u 2 = -81 / 25 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA20, hA21, hA22, hu0, hu1, hu2]; norm_num
      rw [hu0, hu1, hu2, hm0, hm1, hm2]; norm_num
    rw [he, hsum, hAS]; norm_num
  · intro v
    rw [he, energySq_diagPart, Fin.sum_univ_three]
    change (1 / 24 : ℝ) * 10 < A 0 0 * (e0 - (prolongation 1).mulVec v) 0 ^ 2 +
      A 1 1 * (e0 - (prolongation 1).mulVec v) 1 ^ 2 +
      A 2 2 * (e0 - (prolongation 1).mulVec v) 2 ^ 2
    rw [hA00, hA11, hA22]
    have hP0 : (prolongation 1).mulVec v 0 = v 0 / 2 := by
      rw [prolongation_mulVec_apply]; simp
    have hP1 : (prolongation 1).mulVec v 1 = v 0 := by
      rw [prolongation_mulVec_apply]; simp
    have hP2 : (prolongation 1).mulVec v 2 = v 0 / 2 := by
      rw [prolongation_mulVec_apply]; simp
    simp only [Pi.sub_apply, e0, Fin.val_zero, Fin.val_one, Fin.val_two, if_true,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, if_false, hP0, hP1, hP2]
    nlinarith only [sq_nonneg (v 0 - 1 / 3)]

end ShiftedSystem

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288_c2.main :=
  ⟨parent_toeplitz,
   lemma_3_1_corrected,
   lemma_3_1_counterexamples,
   example_3_1,
   abstract_tgm,
   ⟨laplacianCombo_posDef,
    blockLaplacian_combo_posDef,
    two_blockLap_sub_full_posDef,
    laplacianSymbol_nonneg,
    laplacianSymbol_pi_even⟩,
   shiftedSystem_all,
   sec4_counterexamples⟩
