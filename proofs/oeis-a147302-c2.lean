import OMAStatements.S_oeis_a147302_c2
import Mathlib

/-!
Factor each admissible radical into three coprime contributions.
The finite comparisons use fifth and sixth powers. Powers of nine
supply infinitely many examples, while later records exceed a fixed threshold.
-/

open OMA.S_oeis_a147302_c2 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a147302_c2.main := by
  have mem (c : ℕ) (hc : 2 ≤ c) : R c ∈ radicals c :=
    Nat.sInf_mem (show (radicals c).Nonempty from
      ⟨_, 1, by decide, hc, Nat.coprime_one_left _, rfl⟩)
  have lb (c : ℕ) (hc : 2 ≤ c) : 1 < R c := by
    obtain ⟨m, hm, hmc, _, e⟩ := mem c hc
    rw [e, Nat.one_lt_radical_iff]
    exact lt_of_lt_of_le hc (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm (by omega)))
  have lp (c : ℕ) (hc : 2 ≤ c) : 0 < Real.log (R c) :=
    Real.log_pos (by exact_mod_cast lb c hc)
  have upper (c : ℕ) (hc : 2 ≤ c) : R c ≤ radical ((c-1)*c) :=
    Nat.sInf_le (show radical ((c-1)*c) ∈ radicals c from
      ⟨1, by decide, hc, Nat.coprime_one_left _, by rw [one_mul]⟩)
  have fac (c m : ℕ) (h : m < c) (g : Nat.Coprime m c) :
      radical (m * (c-m) * c) = radical m * radical (c-m) * radical c := by
    have u := (Nat.coprime_sub_self_right h.le).mpr g
    have v := (Nat.coprime_self_sub_left h.le).mpr g
    rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (g.mul_left v)),
      radical_mul (Nat.coprime_iff_isRelPrime.mp u)]
  let r (n : ℕ) := ∏ p ∈ n.primeFactors, p
  have er (n : ℕ) : radical n = r n := Nat.radical_eq_prod_primeFactors
  have check : ∀ c : Fin 81, ∀ m : Fin (c.val+1),
      2 ≤ c.val → 0 < m.val → m.val < c.val → Nat.gcd m.val c.val = 1 →
      let b := r m.val * r (c.val-m.val) * r c.val
      (c.val ≤ 8 → c.val ≤ b) ∧ (c.val = 9 → 6 ≤ b) ∧
      (c.val ≠ 9 → c.val^5 ≤ b^6) := by
    unfold r
    decide +kernel
  have bounds (c : ℕ) (hc : 2 ≤ c) (hu : c < 81) :
      (c ≤ 8 → c ≤ R c) ∧ (c = 9 → 6 ≤ R c) ∧ (c ≠ 9 → c^5 ≤ R c^6) := by
    obtain ⟨m, hm, hmc, g, e⟩ := mem c hc
    rw [e, fac c m hmc g, er, er, er]
    exact check ⟨c, hu⟩ ⟨m, Nat.lt_succ_of_lt hmc⟩ hc hm hmc g
  have e9 : R 9 = 6 := by
    refine le_antisymm ((upper 9 (by decide)).trans ?_) ((bounds 9 (by decide) (by decide)).2.1 rfl)
    rw [er]
    unfold r
    decide +kernel
  have u81 : R 81 ≤ 30 := by
    refine (upper 81 (by decide)).trans ?_
    have e := fac 81 1 (by decide) (by decide)
    rw [one_mul] at e
    rw [e, er, er, er]
    unfold r
    decide +kernel
  have q2 : quality 2 = 1 := by
    have e : R 2 = 2 := by
      have u := (upper 2 (by decide)).trans (Nat.radical_le_self_iff.mpr (by decide))
      have l := lb 2 (by decide)
      omega
    unfold quality
    rw [e, div_self (Real.log_pos (by norm_num : (1:ℝ) < (↑(2:ℕ) : ℝ))).ne']
  have q9 : 6/5 < quality 9 := by
    rw [quality, lt_div_iff₀ (lp 9 (by decide)), e9]
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 6^6) (by norm_num : (6:ℝ)^6 < 9^5)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have q81 : quality 9 < quality 81 := by
    rw [quality, quality, div_lt_div_iff₀ (lp 9 (by decide)) (lp 81 (by decide)), e9]
    have h := Real.log_lt_log (by exact_mod_cast (show 0 < R 81 by have := lb 81 (by decide); omega) :
      (0:ℝ) < R 81) (show (R 81 : ℝ) < 6^2 by exact_mod_cast (show R 81 < 6^2 by omega))
    rw [Real.log_pow] at h
    norm_num at h ⊢
    rw [show (81:ℝ) = 9^2 by norm_num, Real.log_pow]
    push_cast
    nlinarith [mul_lt_mul_of_pos_left h (Real.log_pos (by norm_num : (1:ℝ) < 9))]
  have small (c : ℕ) (hc : 2 ≤ c) (hu : c < 9) : quality c ≤ 1 := by
    rw [quality, div_le_iff₀ (lp c hc), one_mul]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (bounds c hc (by omega)).1 (by omega))
  have mid (c : ℕ) (hc : 2 ≤ c) (hu : c < 81) (hn : c ≠ 9) : quality c < quality 9 := by
    apply lt_of_le_of_lt _ q9
    rw [quality, div_le_iff₀ (lp c hc)]
    have h := Real.log_le_log (by positivity : (0:ℝ) < (c:ℝ)^5)
      (show (c:ℝ)^5 ≤ (R c : ℝ)^6 by exact_mod_cast (bounds c hc hu).2.2 hn)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · ext c
    simp only [Set.mem_inter_iff, records, Set.mem_ofPred_eq, Set.mem_Iic,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hc, h⟩, hu⟩
      by_contra! hn
      by_cases hl : c < 9
      · exact (small c hc hl).not_gt (q2 ▸ h 2 (by decide) (by omega) : 1 < quality c)
      exact (mid c hc (by omega) hn.2.1).asymm (h 9 (by decide) (by omega))
    rintro (rfl | rfl | rfl)
    · exact ⟨⟨by decide, fun t ht lt => by omega⟩, by decide⟩
    · exact ⟨⟨by decide, fun t ht lt => (small t ht lt).trans_lt (by linarith)⟩, by decide⟩
    · refine ⟨⟨by decide, fun t ht lt => ?_⟩, by decide⟩
      by_cases e : t = 9
      · exact e.symm ▸ q81
      exact (mid t ht lt e).trans q81
  · intro hf
    obtain ⟨b, hb⟩ := hf.bddAbove
    let c := 9^(b+1)
    have big : b+1 < c := Nat.lt_pow_self (by decide)
    have hc : 2 ≤ c := by omega
    have mod8 : c % 8 = 1 := by
      dsimp [c]
      rw [Nat.pow_mod]
      norm_num
    let k := (c-1)/8
    have ek : c-1 = 2^3*k := by dsimp [k]; omega
    have hk : 0 < k := by omega
    have u : R c < c := by
      apply lt_of_le_of_lt (upper c hc)
      rw [ek]
      apply lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
        radical_mul_dvd)
      have e : radical c = 3 := by
        dsimp [c]
        rw [radical_pow _ (by omega), er]
        unfold r
        decide +kernel
      rw [e]
      have h := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos (2^3)) (Nat.radical_pos k))
        radical_mul_dvd
      rw [radical_pow _ (by decide)] at h
      have l := h.trans (Nat.mul_le_mul (Nat.radical_le_self_iff.mpr (by decide : 2 ≠ 0))
        (Nat.radical_le_self_iff.mpr hk.ne'))
      omega
    apply (show b < c by omega).not_ge
    apply hb
    refine ⟨hc, ?_⟩
    rw [quality, lt_div_iff₀ (lp c hc), one_mul]
    exact Real.log_lt_log (by exact_mod_cast (show 0 < R c by have := lb c hc; omega))
      (by exact_mod_cast u)
  · intro abc
    apply ((Set.finite_Iic 9).union (abc (1/5) (by norm_num))).subset
    rintro c ⟨hc, h⟩
    by_cases h9 : c ≤ 9
    · exact Or.inl h9
    obtain ⟨m, hm, hmc, g, e⟩ := mem c hc
    refine Or.inr ⟨m, c-m, hm, by omega, by omega,
      (Nat.coprime_sub_self_right hmc.le).mpr g, ?_⟩
    rw [← e]
    have hr : (0:ℝ) < R c := by exact_mod_cast (show 0 < R c by have := lb c hc; omega)
    have q := q9.trans (h 9 (by decide) (by omega))
    rw [quality, lt_div_iff₀ (lp c hc)] at q
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hr _) (by positivity)).mp
    rw [Real.log_rpow hr]
    linarith
