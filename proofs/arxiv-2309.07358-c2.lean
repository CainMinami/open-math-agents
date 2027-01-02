import OMAStatements.S_arxiv_2309_07358_c2

namespace OMA.P_arxiv_2309_07358_c2

open OMA.S_arxiv_2309_07358_c2
open scoped BigOperators

/-! ### Section 1: Arithmetic flag sum `flagSum` and `B(p, n)` -/

private lemma sum_divisors_coprime_mul_nat {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (f g h : ℕ → ℕ)
    (hmul : ∀ d₁ d₂, d₁ ∣ a → d₂ ∣ b → f (d₁ * d₂) = g d₁ * h d₂) :
    ∑ d ∈ (a * b).divisors, f d = (∑ d₁ ∈ a.divisors, g d₁) * (∑ d₂ ∈ b.divisors, h d₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hx
    simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢
    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, (mul_pos ha hb).ne'⟩
  · rintro ⟨d₁, d₂⟩ hx ⟨e₁, e₂⟩ hy heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hx hy
    have hd₁e₁ : d₁ ∣ e₁ :=
      (hcop.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1).dvd_of_dvd_mul_right ⟨d₂, heq.symm⟩
    have he₁d₁ : e₁ ∣ d₁ :=
      (hcop.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1).dvd_of_dvd_mul_right ⟨e₂, heq⟩
    have h1 : d₁ = e₁ := Nat.dvd_antisymm hd₁e₁ he₁d₁
    subst h1
    have hd₁pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hx.1.1 ha
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd₁pos heq)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have h1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    have h2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
    refine ⟨(d.gcd a, d.gcd b), by
      simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨h1, ha.ne'⟩, ⟨h2, hb.ne'⟩⟩, ?_⟩
    have hgd : d.gcd a * d.gcd b = d.gcd (a * b) := by
      have hc : Nat.Coprime (d.gcd a) (d.gcd b) :=
        (hcop.coprime_dvd_left h1).coprime_dvd_right h2
      apply Nat.dvd_antisymm
      · exact hc.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_gcd (Nat.gcd_dvd_left d a) (dvd_mul_of_dvd_left h1 b))
          (Nat.dvd_gcd (Nat.gcd_dvd_left d b) (dvd_mul_of_dvd_right h2 a))
      · have hda : d.gcd (a * b) ∣ a * b := Nat.gcd_dvd_right d (a * b)
        have hdd : d.gcd (a * b) ∣ d := Nat.gcd_dvd_left d (a * b)
        obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul hda
        rw [huv]
        exact mul_dvd_mul
          (Nat.dvd_gcd (dvd_trans (huv ▸ dvd_mul_right u v) hdd) hu)
          (Nat.dvd_gcd (dvd_trans (huv ▸ dvd_mul_left v u) hdd) hv)
    rw [hgd, Nat.gcd_eq_left hd.1]
  · rintro ⟨d₁, d₂⟩ hx
    simp only [Finset.mem_product, Nat.mem_divisors] at hx
    exact (hmul d₁ d₂ hx.1.1 hx.2.1).symm

private lemma flagSum_coprime_mul (m : ℕ) :
    ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      flagSum m (a * b) = flagSum m a * flagSum m b := by
  induction m with
  | zero => intro a b _ _ _; simp [flagSum]
  | succ m ih =>
    intro a b ha hb hcop
    simp only [flagSum]
    exact sum_divisors_coprime_mul_nat hcop ha hb
      (fun d => d * flagSum m d) (fun d => d * flagSum m d) (fun d => d * flagSum m d)
      (fun d₁ d₂ hd₁ hd₂ => by
        have hd₁p := Nat.pos_of_dvd_of_pos hd₁ ha
        have hd₂p := Nat.pos_of_dvd_of_pos hd₂ hb
        have hc := (hcop.coprime_dvd_left hd₁).coprime_dvd_right hd₂
        rw [ih d₁ d₂ hd₁p hd₂p hc]; ring)


private lemma B_coprime_mul (p a b : ℕ) (_hp : 1 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) : B p (a * b) = B p a * B p b :=
  flagSum_coprime_mul (p - 1) a b ha hb hcop

private lemma flagSum_one (m : ℕ) : flagSum m 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [flagSum, ih]

private lemma B_one (p : ℕ) : B p 1 = 1 := flagSum_one (p - 1)

private lemma B_pos (p n : ℕ) (hn : 0 < n) : 0 < B p n := by
  unfold B
  generalize p - 1 = m
  induction m generalizing n with
  | zero => simp [flagSum]
  | succ m ih =>
    simp only [flagSum]
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
    calc 0 < 1 * flagSum m 1 := by simp [flagSum_one]
      _ ≤ ∑ d ∈ n.divisors, d * flagSum m d :=
          Finset.single_le_sum (f := fun d => d * flagSum m d) (fun _ _ => Nat.zero_le _) h1

private lemma flagSum_rec_smallest (m : ℕ) :
    ∀ n : ℕ, 0 < n → flagSum (m + 1) n = ∑ t ∈ n.divisors, t ^ (m + 1) * flagSum m (n / t) := by
  induction m with
  | zero =>
    intro n _
    simp [flagSum]
  | succ m ih =>
    intro n hn
    calc flagSum (m + 2) n
        = ∑ s ∈ n.divisors, s * flagSum (m + 1) s := rfl
      _ = ∑ s ∈ n.divisors, s * ∑ t ∈ s.divisors, t ^ (m + 1) * flagSum m (s / t) :=
          Finset.sum_congr rfl fun s hs => by
            rw [ih s (Nat.pos_of_mem_divisors hs)]
      _ = ∑ s ∈ n.divisors, ∑ t ∈ s.divisors, s * (t ^ (m + 1) * flagSum m (s / t)) :=
          Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
      _ = ∑ x ∈ n.divisors.sigma (fun s => s.divisors),
            x.1 * (x.2 ^ (m + 1) * flagSum m (x.1 / x.2)) :=
          (Finset.sum_sigma n.divisors (fun s => s.divisors)
            (fun x => x.1 * (x.2 ^ (m + 1) * flagSum m (x.1 / x.2)))).symm
      _ = ∑ y ∈ n.divisors.sigma (fun t => (n / t).divisors),
            y.1 ^ (m + 2) * (y.2 * flagSum m y.2) := by
          refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨s, t⟩ hx
            simp only [Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
            have hts : t ∣ s := hx.2.1
            have hsn : s ∣ n := hx.1.1
            refine ⟨⟨dvd_trans hts hsn, hn.ne'⟩, ?_, ?_⟩
            · obtain ⟨q, rfl⟩ := hsn
              obtain ⟨u, rfl⟩ := hts
              have htpos : 0 < t := Nat.pos_of_dvd_of_pos (dvd_trans ⟨u, rfl⟩ ⟨q, rfl⟩) hn
              rw [show t * u * q / t = u * q by
                rw [mul_assoc, Nat.mul_div_cancel_left _ htpos],
                Nat.mul_div_cancel_left _ htpos]
              exact dvd_mul_right u q
            · exact (Nat.div_pos (Nat.le_of_dvd hn (dvd_trans hts hsn))
                (Nat.pos_of_dvd_of_pos hts (Nat.pos_of_dvd_of_pos hsn hn))).ne'
          · rintro ⟨s₁, t₁⟩ hx₁ ⟨s₂, t₂⟩ hx₂ heq
            simp only [Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
            have ht : t₁ = t₂ := congr_arg Sigma.fst heq
            subst ht
            have hq : s₁ / t₁ = s₂ / t₁ := by
              have := congr_arg Sigma.snd heq; simpa using this
            have h1 : s₁ = t₁ * (s₁ / t₁) := (Nat.mul_div_cancel' hx₁.2.1).symm
            have h2 : s₂ = t₁ * (s₂ / t₁) := (Nat.mul_div_cancel' hx₂.2.1).symm
            have hs : s₁ = s₂ := by rw [h1, h2, hq]
            subst hs; rfl
          · rintro ⟨t, u⟩ hy
            simp only [Finset.mem_sigma, Nat.mem_divisors] at hy
            have htpos : 0 < t := Nat.pos_of_dvd_of_pos hy.1.1 hn
            refine ⟨⟨t * u, t⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Nat.mem_divisors]
              have htun : t * u ∣ n := by
                have := mul_dvd_mul_left t hy.2.1
                rwa [Nat.mul_div_cancel' hy.1.1] at this
              exact ⟨⟨htun, hn.ne'⟩, dvd_mul_right t u, (Nat.pos_of_dvd_of_pos htun hn).ne'⟩
            · simp [Nat.mul_div_cancel_left _ htpos]
          · rintro ⟨s, t⟩ hx
            simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
            have hst : t * (s / t) = s := Nat.mul_div_cancel' hx.2.1
            calc s * (t ^ (m + 1) * flagSum m (s / t))
                = (t * (s / t)) * (t ^ (m + 1) * flagSum m (s / t)) := by rw [hst]
              _ = t ^ (m + 2) * ((s / t) * flagSum m (s / t)) := by ring
      _ = ∑ t ∈ n.divisors, t ^ (m + 2) * ∑ u ∈ (n / t).divisors, u * flagSum m u := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun t _ => ?_
          exact (Finset.mul_sum (n / t).divisors (fun u => u * flagSum m u) (t ^ (m + 2))).symm
      _ = ∑ t ∈ n.divisors, t ^ (m + 2) * flagSum (m + 1) (n / t) := rfl

private lemma flagSum_rec_pow (m n : ℕ) (hn : 0 < n) :
    flagSum (m + 1) n = ∑ d ∈ n.divisors, (n / d) ^ (m + 1) * flagSum m d := by
  rw [flagSum_rec_smallest m n hn]
  refine Finset.sum_bij (fun t _ => n / t) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Nat.mem_divisors] at ht ⊢
    exact ⟨Nat.div_dvd_of_dvd ht.1, hn.ne'⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Nat.mem_divisors] at ht₁ ht₂
    have h1 : t₁ * (n / t₁) = n := Nat.mul_div_cancel' ht₁.1
    have h2 : t₂ * (n / t₂) = n := Nat.mul_div_cancel' ht₂.1
    rw [← heq] at h2
    have hpos : 0 < n / t₁ := Nat.div_pos (Nat.le_of_dvd hn ht₁.1) (Nat.pos_of_dvd_of_pos ht₁.1 hn)
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hn.ne'⟩, ?_⟩
    exact Nat.div_div_self hd.1 hn.ne'
  · intro t ht
    rw [Nat.mem_divisors] at ht
    rw [Nat.div_div_self ht.1 hn.ne']

private lemma flagSum_prime_pow_pascal (r q m : ℕ) (hq : q.Prime) :
    flagSum (r + 1) (q ^ (m + 1)) =
      flagSum r (q ^ (m + 1)) + q ^ (r + 1) * flagSum (r + 1) (q ^ m) := by
  have h1 : ∀ k : ℕ, flagSum (r + 1) (q ^ k) =
      ∑ j ∈ Finset.range (k + 1), q ^ (j * (r + 1)) * flagSum r (q ^ (k - j)) := by
    intro k
    rw [flagSum_rec_smallest r (q ^ k) (pow_pos hq.pos k)]
    rw [Nat.divisors_prime_pow hq, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ k := by omega
    have hdiv : q ^ k / q ^ j = q ^ (k - j) := by
      have : q ^ k = q ^ j * q ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj_le]
      rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos j)]
    simp only [Function.Embedding.coeFn_mk, hdiv, ← pow_mul]
  rw [h1 (m + 1), Finset.sum_range_succ']
  simp only [zero_mul, pow_zero, one_mul, Nat.sub_zero, add_comm]
  congr 1
  rw [h1 m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : m + 1 - (j + 1) = m - j := by omega
  rw [hsub, ← mul_assoc, ← pow_add]
  congr 2; ring

private lemma flagSum_prime_pow_int (q : ℕ) (hq : q.Prime) :
    ∀ r m : ℕ,
      (flagSum r (q ^ m) : ℤ) * (∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - 1)) =
        ∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 1 + j) - 1)
  | 0, m => by
    simp only [flagSum, Nat.cast_one, one_mul, zero_add]
    exact Finset.prod_congr rfl fun j _ => by congr 2; omega
  | r + 1, 0 => by simp [flagSum_one]
  | r + 1, m + 1 => by
    have ih1 := flagSum_prime_pow_int q hq r (m + 1)
    have ih2 := flagSum_prime_pow_int q hq (r + 1) m
    rw [flagSum_prime_pow_pascal r q m hq]
    push_cast
    rw [Finset.prod_range_succ _ m, add_mul, mul_assoc]
    have hA : (flagSum r (q ^ (m + 1)) : ℤ) *
        ((∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - 1)) * ((q : ℤ) ^ (m + 1) - 1)) =
        ∏ j ∈ Finset.range (m + 1), ((q : ℤ) ^ (r + 1 + j) - 1) := by
      rw [← Finset.prod_range_succ _ m]; exact ih1
    have hB : (q : ℤ) ^ (r + 1) * (flagSum (r + 1) (q ^ m) : ℤ) *
        ((∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - 1)) * ((q : ℤ) ^ (m + 1) - 1)) =
        (q : ℤ) ^ (r + 1) * ((q : ℤ) ^ (m + 1) - 1) *
          (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1)) := by
      calc (q : ℤ) ^ (r + 1) * (flagSum (r + 1) (q ^ m) : ℤ) *
              ((∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - 1)) * ((q : ℤ) ^ (m + 1) - 1))
          = (q : ℤ) ^ (r + 1) * ((q : ℤ) ^ (m + 1) - 1) *
              ((flagSum (r + 1) (q ^ m) : ℤ) * ∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - 1)) := by ring
        _ = (q : ℤ) ^ (r + 1) * ((q : ℤ) ^ (m + 1) - 1) *
              (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1)) := by rw [ih2]
    rw [hA]
    calc (∏ j ∈ Finset.range (m + 1), ((q : ℤ) ^ (r + 1 + j) - 1)) +
            (q : ℤ) ^ (r + 1) * ((flagSum (r + 1) (q ^ m) : ℤ) *
              ((∏ j ∈ Finset.range m, ((q : ℤ) ^ (j + 1) - 1)) * ((q : ℤ) ^ (m + 1) - 1)))
        = (∏ j ∈ Finset.range (m + 1), ((q : ℤ) ^ (r + 1 + j) - 1)) +
            (q : ℤ) ^ (r + 1) * ((q : ℤ) ^ (m + 1) - 1) *
              (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1)) := by
            rw [← mul_assoc, hB]
      _ = ((q : ℤ) ^ (r + 1) - 1) * (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1)) +
            (q : ℤ) ^ (r + 1) * ((q : ℤ) ^ (m + 1) - 1) *
              (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1)) := by
            rw [Finset.prod_range_succ' (fun j => (q : ℤ) ^ (r + 1 + j) - 1) m]
            have hshift : (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 1 + (j + 1)) - 1)) =
                ∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1) :=
              Finset.prod_congr rfl fun j _ => by congr 2; omega
            rw [hshift, add_zero, mul_comm]
      _ = (∏ j ∈ Finset.range m, ((q : ℤ) ^ (r + 2 + j) - 1)) *
            ((q : ℤ) ^ (r + 2 + m) - 1) := by
            have : (q : ℤ) ^ (r + 2 + m) = (q : ℤ) ^ (r + 1) * (q : ℤ) ^ (m + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [this]; ring
      _ = ∏ j ∈ Finset.range (m + 1), ((q : ℤ) ^ (r + 2 + j) - 1) := by
            rw [Finset.prod_range_succ _ m]

private lemma B_prime_pow (p q m : ℕ) (hp : 1 ≤ p) (hq : q.Prime) :
    B p (q ^ m) * (∏ j ∈ Finset.range m, (q ^ (j + 1) - 1)) =
      ∏ j ∈ Finset.range m, (q ^ (p + j) - 1) := by
  have hint := flagSum_prime_pow_int q hq (p - 1) m
  have hp1 : p - 1 + 1 = p := by omega
  simp only [hp1] at hint
  have hcast : ∀ a : ℕ, ((q ^ a - 1 : ℕ) : ℤ) = (q : ℤ) ^ a - 1 := fun a => by
    have h1 : 1 ≤ q ^ a := Nat.one_le_pow a q hq.pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  apply Int.ofNat.inj
  change ((B p (q ^ m) * ∏ j ∈ Finset.range m, (q ^ (j + 1) - 1) : ℕ) : ℤ) =
    ((∏ j ∈ Finset.range m, (q ^ (p + j) - 1) : ℕ) : ℤ)
  unfold B
  simp only [Nat.cast_mul, Nat.cast_prod, hcast]
  exact hint

/-! ### Section 2: Counting index-`n` additive subgroups of `Fin p → ℤ` -/

private lemma addSubgroup_fin_int_equiv {p : ℕ} (K : AddSubgroup (Fin p → ℤ))
    (hK : K.index ≠ 0) : Nonempty (K ≃+ (Fin p → ℤ)) := by
  haveI : K.FiniteIndex := ⟨hK⟩
  have hfr : Module.finrank ℤ K.toIntSubmodule = p := by
    change Module.finrank ℤ K = p
    rw [AddSubgroup.finrank_eq_of_finiteIndex K, Module.finrank_fin_fun]
  have hbot : (⊥ : Submodule ℤ (Fin p → ℤ)) ≤ K.toIntSubmodule := bot_le
  let b0 := Pi.basisFun ℤ (Fin p)
  let h := Submodule.basisOfPid b0 K.toIntSubmodule
  obtain ⟨n, bK⟩ := h
  have hnp : n = p := by
    have := Module.finrank_eq_card_basis bK
    simp only [Fintype.card_fin] at this
    omega
  subst hnp
  let e1 : K ≃+ K.toIntSubmodule := AddEquiv.refl _
  exact ⟨e1.trans bK.equivFun.toAddEquiv⟩

private lemma int_addSubgroup_of_index {e : ℕ} (he : 0 < e) (L : AddSubgroup ℤ) :
    L.index = e ↔ L = AddSubgroup.zmultiples (e : ℤ) := by
  constructor
  · intro hidx
    have hcyc := Int.subgroup_cyclic L
    obtain ⟨g, hg⟩ := hcyc
    have hg' : L = AddSubgroup.zmultiples g := by rwa [← AddSubgroup.zmultiples_eq_closure] at hg
    rw [hg'] at hidx ⊢
    have hidx_g : (AddSubgroup.zmultiples g).index = g.natAbs := by
      have := Int.index_zmultiples g
      exact this
    rw [hidx_g] at hidx
    rcases Int.natAbs_eq g with hpos | hneg
    · rw [hpos, hidx]
    · rw [hneg, hidx, AddSubgroup.zmultiples_neg]
  · intro hL
    rw [hL, Int.index_zmultiples]
    exact Int.natAbs_natCast e

private lemma card_subgroups_step (p n : ℕ) (hn : 1 ≤ n)
    (hfin_prev : ∀ d ∈ n.divisors, Finite {K : AddSubgroup (Fin p → ℤ) // K.index = d}) :
    Finite {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} ∧
    Nat.card {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} =
      ∑ d ∈ n.divisors, (n / d) ^ p *
        Nat.card {K : AddSubgroup (Fin p → ℤ) // K.index = d} := by
  let π : (Fin (p + 1) → ℤ) →+ (Fin p → ℤ) :=
    { toFun := fun v i => v i.castSucc
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι : ℤ →+ (Fin (p + 1) → ℤ) :=
    { toFun := fun z => Fin.snoc (fun _ => 0) z
      map_zero' := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_add' := fun x y => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
  have hπ_ι : ∀ z, π (ι z) = 0 := fun z => by ext i; simp [π, ι]
  have hι_last : ∀ z, ι z (Fin.last p) = z := fun z => by simp [ι]
  have hsub_ι : ∀ v : Fin (p + 1) → ℤ, π v = 0 → v = ι (v (Fin.last p)) := fun v hv => by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [ι]
    · intro j
      have := congr_fun hv j
      change v j.castSucc = 0 at this
      simp [ι, this]
  let idxOf : {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} → n.divisors := fun ⟨H, hH⟩ =>
    ⟨(H.map π).index, Nat.mem_divisors.mpr ⟨by
      have hle : H ≤ (H.map π).comap π := fun v hv => ⟨v, hv, rfl⟩
      have hmul := AddSubgroup.relIndex_mul_index hle
      have hcomap : ((H.map π).comap π).index = (H.map π).index := by
        refine AddSubgroup.index_comap_of_surjective _ (fun x => ⟨Fin.snoc x 0, by ext i; simp [π]⟩)
      rw [hcomap, hH] at hmul
      exact ⟨H.relIndex ((H.map π).comap π), by rw [mul_comm, hmul]⟩, (by omega : n ≠ 0)⟩⟩
  let fiberEquiv (d : n.divisors) :
      {x : {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} // idxOf x = d} ≃
        Σ (K : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1}),
          (K.1 →+ ZMod (n / d.1)) := by
    have hd_dvd : d.1 ∣ n := (Nat.mem_divisors.mp d.2).1
    have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd_dvd hn
    have he_pos : 0 < n / d.1 := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    have hde : d.1 * (n / d.1) = n := Nat.mul_div_cancel' hd_dvd
    haveI : NeZero (n / d.1) := ⟨he_pos.ne'⟩
    let mkH (K : AddSubgroup (Fin p → ℤ)) (φ : K →+ ZMod (n / d.1)) :
        AddSubgroup (Fin (p + 1) → ℤ) :=
      { carrier := {v | ∃ hx : π v ∈ K, ((v (Fin.last p) : ℤ) : ZMod (n / d.1)) = φ ⟨π v, hx⟩}
        zero_mem' := ⟨by change π 0 ∈ K; rw [map_zero]; exact K.zero_mem, by
          have hz : (⟨π 0, by change π 0 ∈ K; rw [map_zero]; exact K.zero_mem⟩ : K) = 0 :=
            Subtype.ext (map_zero π)
          change (((0 : ℤ) : ZMod (n / d.1)) = φ ⟨π 0, _⟩)
          rw [hz, map_zero, Int.cast_zero]⟩
        add_mem' := by
          rintro u v ⟨hu, hfu⟩ ⟨hv, hfv⟩
          refine ⟨K.add_mem hu hv, ?_⟩
          change ((u (Fin.last p) + v (Fin.last p) : ℤ) : ZMod (n / d.1)) =
            φ (⟨π u, hu⟩ + ⟨π v, hv⟩)
          rw [Int.cast_add, map_add, hfu, hfv]
        neg_mem' := by
          rintro u ⟨hu, hfu⟩
          refine ⟨K.neg_mem hu, ?_⟩
          change ((-u (Fin.last p) : ℤ) : ZMod (n / d.1)) = φ (-⟨π u, hu⟩)
          rw [Int.cast_neg, map_neg, hfu] }
    have hmkH_map : ∀ K φ, (mkH K φ).map π = K := fun K φ => by
      ext x; constructor
      · rintro ⟨v, ⟨hv, _⟩, rfl⟩; exact hv
      · intro hx
        refine ⟨Fin.snoc (α := fun _ => ℤ) x ((φ ⟨x, hx⟩).val : ℤ), ⟨?_, ?_⟩, by ext i; simp [π]⟩
        · have : π (Fin.snoc (α := fun _ => ℤ) x ((φ ⟨x, hx⟩).val : ℤ)) = x := by ext i; simp [π]
          rwa [this]
        · have hπs : π (Fin.snoc (α := fun _ => ℤ) x ((φ ⟨x, hx⟩).val : ℤ)) = x := by ext i; simp [π]
          change (((Fin.snoc (α := fun _ => ℤ) x ((φ ⟨x, hx⟩).val : ℤ) (Fin.last p)) : ℤ) : ZMod (n / d.1)) =
            φ ⟨π (Fin.snoc (α := fun _ => ℤ) x ((φ ⟨x, hx⟩).val : ℤ)), by rwa [hπs]⟩
          have hsub : (⟨π (Fin.snoc (α := fun _ => ℤ) x ((φ ⟨x, hx⟩).val : ℤ)), by rwa [hπs]⟩ : K) = ⟨x, hx⟩ :=
            Subtype.ext hπs
          rw [hsub, Fin.snoc_last, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmkH_idx : ∀ (K : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1})
        (φ : K.1 →+ ZMod (n / d.1)), (mkH K.1 φ).index = n := fun K φ => by
      have hle : mkH K.1 φ ≤ K.1.comap π := fun v ⟨hv, _⟩ => hv
      have hmul := AddSubgroup.relIndex_mul_index hle
      have hcomap : (K.1.comap π).index = K.1.index :=
        AddSubgroup.index_comap_of_surjective _ (fun x => ⟨Fin.snoc x 0, by ext i; simp [π]⟩)
      let ψ : K.1.comap π →+ ZMod (n / d.1) :=
        { toFun := fun v => ((v.1 (Fin.last p) : ℤ) : ZMod (n / d.1)) - φ ⟨π v.1, v.2⟩
          map_zero' := by
            have hz : (⟨π (0 : Fin (p + 1) → ℤ), (K.1.comap π).zero_mem⟩ : K.1) = 0 := Subtype.ext (map_zero π)
            change (((0 : ℤ) : ZMod (n / d.1)) - φ ⟨π 0, _⟩) = 0
            rw [hz, map_zero, Int.cast_zero, sub_zero]
          map_add' := fun u v => by
            change ((u.1 (Fin.last p) + v.1 (Fin.last p) : ℤ) : ZMod (n / d.1)) -
              φ (⟨π u.1, u.2⟩ + ⟨π v.1, v.2⟩) = _
            rw [Int.cast_add, map_add]; ring }
      have hker : ψ.ker = (mkH K.1 φ).addSubgroupOf (K.1.comap π) := by
        ext v
        simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, ψ, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, sub_eq_zero]
        constructor
        · intro h; exact ⟨v.2, h⟩
        · rintro ⟨_, h⟩; exact h
      have hsurj : Function.Surjective ψ := fun z => by
        refine ⟨⟨ι z.val, by change π (ι z.val) ∈ K.1; rw [hπ_ι]; exact K.1.zero_mem⟩, ?_⟩
        change ((ι z.val (Fin.last p) : ℤ) : ZMod (n / d.1)) - φ ⟨π (ι z.val), _⟩ = z
        have hz : (⟨π (ι z.val), by change π (ι z.val) ∈ K.1; rw [hπ_ι]; exact K.1.zero_mem⟩ : K.1) = 0 :=
          Subtype.ext (hπ_ι z.val)
        rw [hι_last, hz, map_zero, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hrel : (mkH K.1 φ).relIndex (K.1.comap π) = n / d.1 := by
        change ((mkH K.1 φ).addSubgroupOf (K.1.comap π)).index = n / d.1
        rw [← hker, AddSubgroup.index_eq_card]
        have eQ : ((K.1.comap π) ⧸ ψ.ker) ≃+ ZMod (n / d.1) :=
          QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj
        rw [Nat.card_congr eQ.toEquiv, Nat.card_zmod]
      rw [hrel, hcomap, K.2, mul_comm, hde] at hmul
      exact hmul.symm
    have hL_eq : ∀ (H : AddSubgroup (Fin (p + 1) → ℤ)), H.index = n → (H.map π).index = d.1 →
        H.comap ι = AddSubgroup.zmultiples ((n / d.1 : ℕ) : ℤ) := by
      intro H hH hK
      have hle : H ≤ (H.map π).comap π := fun v hv => ⟨v, hv, rfl⟩
      have hmul := AddSubgroup.relIndex_mul_index hle
      have hcomap : ((H.map π).comap π).index = (H.map π).index :=
        AddSubgroup.index_comap_of_surjective _ (fun x => ⟨Fin.snoc x 0, by ext i; simp [π]⟩)
      rw [hcomap, hK, hH] at hmul
      have hrel : H.relIndex ((H.map π).comap π) = n / d.1 := by
        have := Nat.eq_of_mul_eq_mul_right hd_pos (hmul.trans (mul_comm d.1 (n / d.1) ▸ hde).symm)
        exact this
      -- Map (H.map π).comap π ⧸ H.subgroupOf ≃ ℤ ⧸ H.comap ι
      let α : ℤ →+ ((H.map π).comap π) :=
        { toFun := fun z => ⟨ι z, by simp [hπ_ι, (H.map π).zero_mem]⟩
          map_zero' := Subtype.ext (map_zero ι)
          map_add' := fun x y => Subtype.ext (map_add ι x y) }
      let β : ℤ →+ ((H.map π).comap π) ⧸ (H.addSubgroupOf ((H.map π).comap π)) :=
        (QuotientAddGroup.mk' _).comp α
      have hβ_ker : β.ker = H.comap ι := by
        ext z
        simp [β, α, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      have hβ_surj : Function.Surjective β := fun q => by
        refine Quotient.inductionOn q fun v => ?_
        obtain ⟨u, huH, hπu⟩ := v.2
        have hdiff : π (v.1 - u) = 0 := by rw [map_sub, hπu, sub_self]
        refine ⟨(v.1 - u) (Fin.last p), ?_⟩
        change QuotientAddGroup.mk ⟨ι ((v.1 - u) (Fin.last p)), _⟩ = QuotientAddGroup.mk v
        rw [QuotientAddGroup.eq]
        change -ι ((v.1 - u) (Fin.last p)) + v.1 ∈ H
        rw [← hsub_ι (v.1 - u) hdiff]
        have : -(v.1 - u) + v.1 = u := by abel
        rwa [this]
      have hL_idx : (H.comap ι).index = n / d.1 := by
        rw [AddSubgroup.index_eq_card, ← hβ_ker]
        have eQ := QuotientAddGroup.quotientKerEquivOfSurjective β hβ_surj
        rw [Nat.card_congr eQ.toEquiv, ← AddSubgroup.index_eq_card]
        exact hrel
      exact (int_addSubgroup_of_index he_pos (H.comap ι)).mp hL_idx
    exact
      { toFun := fun ⟨⟨H, hH⟩, hidx⟩ =>
          have hK : (H.map π).index = d.1 := congr_arg Subtype.val hidx
          have hL : H.comap ι = AddSubgroup.zmultiples ((n / d.1 : ℕ) : ℤ) := hL_eq H hH hK
          ⟨⟨H.map π, hK⟩,
            { toFun := fun x =>
                let v := Classical.choose x.2
                ((v (Fin.last p) : ℤ) : ZMod (n / d.1))
              map_zero' := by
                have hspec := Classical.choose_spec (show (0 : Fin p → ℤ) ∈ H.map π from (H.map π).zero_mem)
                set v := Classical.choose (show (0 : Fin p → ℤ) ∈ H.map π from (H.map π).zero_mem)
                have hv_eq : v = ι (v (Fin.last p)) := hsub_ι v hspec.2
                have hmem : v (Fin.last p) ∈ H.comap ι := by
                  change ι (v (Fin.last p)) ∈ H; rw [← hv_eq]; exact hspec.1
                rw [hL, AddSubgroup.mem_zmultiples_iff] at hmem
                obtain ⟨k, hk⟩ := hmem
                change ((v (Fin.last p) : ℤ) : ZMod (n / d.1)) = 0
                rw [← hk, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
              map_add' := fun x y => by
                set u := Classical.choose x.2
                have hu := Classical.choose_spec x.2
                set v := Classical.choose y.2
                have hv := Classical.choose_spec y.2
                set w := Classical.choose (x + y).2
                have hw := Classical.choose_spec (x + y).2
                have hdiff : π (w - (u + v)) = 0 := by
                  change π w - (π u + π v) = 0
                  rw [hu.2, hv.2, hw.2]; simp
                have hmem : (w - (u + v)) (Fin.last p) ∈ H.comap ι := by
                  change ι ((w - (u + v)) (Fin.last p)) ∈ H
                  rw [← hsub_ι _ hdiff]
                  exact H.sub_mem hw.1 (H.add_mem hu.1 hv.1)
                rw [hL, AddSubgroup.mem_zmultiples_iff] at hmem
                obtain ⟨k, hk⟩ := hmem
                have h0 : (((w - (u + v)) (Fin.last p) : ℤ) : ZMod (n / d.1)) = 0 := by
                  rw [← hk, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
                change ((w (Fin.last p) : ℤ) : ZMod (n / d.1)) =
                  ((u (Fin.last p) : ℤ) : ZMod (n / d.1)) + ((v (Fin.last p) : ℤ) : ZMod (n / d.1))
                have : (w - (u + v)) (Fin.last p) = w (Fin.last p) - (u (Fin.last p) + v (Fin.last p)) := rfl
                rw [this, Int.cast_sub, Int.cast_add, sub_eq_zero] at h0
                exact h0 }⟩
        invFun := fun ⟨K, φ⟩ =>
          ⟨⟨mkH K.1 φ, hmkH_idx K φ⟩, Subtype.ext (by
            change ((mkH K.1 φ).map π).index = d.1
            rw [hmkH_map, K.2])⟩
        left_inv := fun ⟨⟨H, hH⟩, hidx⟩ => by
          have hK : (H.map π).index = d.1 := congr_arg Subtype.val hidx
          have hL : H.comap ι = AddSubgroup.zmultiples ((n / d.1 : ℕ) : ℤ) := hL_eq H hH hK
          apply Subtype.ext; apply Subtype.ext; ext v
          constructor
          · rintro ⟨hv, hφ⟩
            set u := Classical.choose hv
            have hu := Classical.choose_spec hv
            have hdiff : π (v - u) = 0 := by rw [map_sub, hu.2, sub_self]
            have hmem_z : ((v (Fin.last p) - u (Fin.last p) : ℤ) : ZMod (n / d.1)) = 0 := by
              rw [Int.cast_sub, sub_eq_zero]; exact hφ
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem_z
            obtain ⟨k, hk⟩ := hmem_z
            have hmem : (v - u) (Fin.last p) ∈ H.comap ι := by
              rw [hL, AddSubgroup.mem_zmultiples_iff]
              exact ⟨k, by rw [smul_eq_mul, mul_comm]; exact hk.symm⟩
            have : v - u ∈ H := by
              change ι ((v - u) (Fin.last p)) ∈ H at hmem
              rwa [← hsub_ι _ hdiff] at hmem
            have hv_eq : v = (v - u) + u := by abel
            rw [hv_eq]; exact H.add_mem this hu.1
          · intro hv
            have hπv : π v ∈ H.map π := ⟨v, hv, rfl⟩
            refine ⟨hπv, ?_⟩
            set u := Classical.choose hπv
            have hu := Classical.choose_spec hπv
            have hdiff : π (v - u) = 0 := by rw [map_sub, hu.2, sub_self]
            have hmem : (v - u) (Fin.last p) ∈ H.comap ι := by
              change ι ((v - u) (Fin.last p)) ∈ H
              rw [← hsub_ι _ hdiff]
              exact H.sub_mem hv hu.1
            rw [hL, AddSubgroup.mem_zmultiples_iff] at hmem
            obtain ⟨k, hk⟩ := hmem
            have h0 : ((v (Fin.last p) - u (Fin.last p) : ℤ) : ZMod (n / d.1)) = 0 := by
              change (((v - u) (Fin.last p) : ℤ) : ZMod (n / d.1)) = 0
              rw [← hk, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
            rw [Int.cast_sub, sub_eq_zero] at h0
            exact h0
        right_inv := fun ⟨K, φ⟩ => by
          have hheq : ∀ (K₁ K₂ : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1})
              (hKeq : K₁ = K₂) (φ₁ : K₁.1 →+ ZMod (n / d.1)) (φ₂ : K₂.1 →+ ZMod (n / d.1)),
              (∀ (x : Fin p → ℤ) (h₁ : x ∈ K₁.1) (h₂ : x ∈ K₂.1), φ₁ ⟨x, h₁⟩ = φ₂ ⟨x, h₂⟩) →
              (⟨K₁, φ₁⟩ : Σ K : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1}, K.1 →+ ZMod (n / d.1)) = ⟨K₂, φ₂⟩ := by
            intro K₁ K₂ hKeq φ₁ φ₂ hval
            subst hKeq
            congr 1; ext x; exact hval x.1 x.2 x.2
          refine hheq _ _ (Subtype.ext (hmkH_map K.1 φ)) _ _ fun x h₁ h₂ => ?_
          have hv := Classical.choose_spec h₁
          obtain ⟨hvK, hvφ⟩ := hv.1
          change ((Classical.choose h₁ (Fin.last p) : ℤ) : ZMod (n / d.1)) = φ ⟨x, h₂⟩
          rw [hvφ]; congr 1; exact Subtype.ext hv.2 }
  -- First show finiteness of fibers and hence total type
  have hfin_hom : ∀ (d : ℕ), 0 < d → d ∣ n → ∀ (K : AddSubgroup (Fin p → ℤ)), K.index = d →
      Finite (K →+ ZMod (n / d)) ∧ Nat.card (K →+ ZMod (n / d)) = (n / d) ^ p := by
    intro d hd hdvd K hK
    have he_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hd
    haveI : NeZero (n / d) := ⟨he_pos.ne'⟩
    obtain ⟨e⟩ := addSubgroup_fin_int_equiv K (hK.symm ▸ hd.ne')
    let eHom : (K →+ ZMod (n / d)) ≃ ((Fin p → ℤ) →+ ZMod (n / d)) :=
      { toFun := fun φ => φ.comp e.symm.toAddMonoidHom
        invFun := fun ψ => ψ.comp e.toAddMonoidHom
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext v; simp }
    let eVec : ((Fin p → ℤ) →+ ZMod (n / d)) ≃ (Fin p → ZMod (n / d)) :=
      { toFun := fun ψ i => ψ (Pi.single (M := fun _ => ℤ) i 1)
        invFun := fun c =>
          { toFun := fun v => ∑ i : Fin p, (v i : ZMod (n / d)) * c i
            map_zero' := by simp
            map_add' := fun u v => by
              simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
        left_inv := fun ψ => by
          apply AddMonoidHom.ext; intro v
          change (∑ i : Fin p, (v i : ZMod (n / d)) * ψ (Pi.single (M := fun _ => ℤ) i 1)) = ψ v
          have hv : v = ∑ i : Fin p, v i • Pi.single (M := fun _ => ℤ) i 1 := by
            funext j; rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, if_true]
          conv_rhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_zsmul, zsmul_eq_mul]
        right_inv := fun c => by
          ext j; simp [Pi.single_apply] }
    have eTot := eHom.trans eVec
    exact ⟨Finite.of_equiv _ eTot.symm, by
      rw [Nat.card_congr eTot, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
  -- Decompose total type as sigma over d ∈ n.divisors
  have eTot : {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} ≃
      Σ d : n.divisors, {x : {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} // idxOf x = d} :=
    (Equiv.sigmaFiberEquiv idxOf).symm
  haveI : ∀ d : n.divisors, Finite {x : {H : AddSubgroup (Fin (p + 1) → ℤ) // H.index = n} // idxOf x = d} := by
    intro d
    have hd_dvd := (Nat.mem_divisors.mp d.2).1
    have hd_pos := Nat.pos_of_dvd_of_pos hd_dvd hn
    haveI := hfin_prev d.1 d.2
    haveI : ∀ K : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1}, Finite (K.1 →+ ZMod (n / d.1)) :=
      fun K => (hfin_hom d.1 hd_pos hd_dvd K.1 K.2).1
    exact Finite.of_equiv _ (fiberEquiv d).symm
  refine ⟨Finite.of_equiv _ eTot.symm, ?_⟩
  rw [Nat.card_congr eTot, Nat.card_sigma]
  rw [← Finset.sum_coe_sort n.divisors]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd_dvd := (Nat.mem_divisors.mp d.2).1
  have hd_pos := Nat.pos_of_dvd_of_pos hd_dvd hn
  haveI := hfin_prev d.1 d.2
  haveI : ∀ K : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1}, Finite (K.1 →+ ZMod (n / d.1)) :=
    fun K => (hfin_hom d.1 hd_pos hd_dvd K.1 K.2).1
  letI : Fintype {K : AddSubgroup (Fin p → ℤ) // K.index = d.1} := Fintype.ofFinite _
  rw [Nat.card_congr (fiberEquiv d), Nat.card_sigma]
  simp only [show ∀ K : {K : AddSubgroup (Fin p → ℤ) // K.index = d.1},
      Nat.card (K.1 →+ ZMod (n / d.1)) = (n / d.1) ^ p from
      fun K => (hfin_hom d.1 hd_pos hd_dvd K.1 K.2).2]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private lemma card_subgroups_eq_B (p : ℕ) (hp : 1 ≤ p) :
    ∀ n : ℕ, 1 ≤ n →
      Finite {K : AddSubgroup (Fin p → ℤ) // K.index = n} ∧
      Nat.card {K : AddSubgroup (Fin p → ℤ) // K.index = n} = B p n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction r with
  | zero =>
    intro n hn
    let f : (Fin 1 → ℤ) ≃+ ℤ :=
      { toFun := fun v => v 0
        invFun := fun z _ => z
        left_inv := fun v => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let e1 : {K : AddSubgroup (Fin 1 → ℤ) // K.index = n} ≃ {L : AddSubgroup ℤ // L.index = n} :=
      { toFun := fun ⟨K, hK⟩ =>
          ⟨K.map f.toAddMonoidHom, by
            rw [← hK, AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
            refine Nat.card_congr (QuotientAddGroup.congr K (K.map f.toAddMonoidHom) f rfl).toEquiv.symm⟩
        invFun := fun ⟨L, hL⟩ =>
          ⟨L.comap f.toAddMonoidHom, by
            rw [← hL, AddSubgroup.index_comap_of_surjective _ f.surjective]⟩
        left_inv := fun ⟨K, _⟩ => Subtype.ext (by ext v; simp)
        right_inv := fun ⟨L, _⟩ => Subtype.ext (by
          ext z; simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap]
          constructor
          · rintro ⟨x, hx, hxz⟩; rwa [← hxz]
          · intro hz; exact ⟨f.symm z, by simpa using hz, by simp⟩) }
    have huniq : ∀ L : {L : AddSubgroup ℤ // L.index = n}, L.1 = AddSubgroup.zmultiples (n : ℤ) :=
      fun L => (int_addSubgroup_of_index hn L.1).mp L.2
    haveI : Unique {L : AddSubgroup ℤ // L.index = n} :=
      { default := ⟨AddSubgroup.zmultiples (n : ℤ), (int_addSubgroup_of_index hn _).mpr rfl⟩
        uniq := fun L => Subtype.ext (huniq L) }
    exact ⟨Finite.of_equiv _ e1.symm, by rw [Nat.card_congr e1, Nat.card_unique]; simp [B, flagSum]⟩
  | succ r ih =>
    intro n hn
    obtain ⟨hfin, hcard⟩ := card_subgroups_step (r + 1) n hn
      (fun d hd => (ih (Nat.succ_pos r) d (Nat.pos_of_mem_divisors hd)).1)
    refine ⟨hfin, ?_⟩
    rw [hcard]
    have hB_eq : B (r + 1 + 1) n = flagSum (r + 1) n := rfl
    rw [hB_eq, flagSum_rec_pow r n hn]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(ih (Nat.succ_pos r) d (Nat.pos_of_mem_divisors hd)).2]; rfl

/-! ### Section 3: Commuting permutation tuples and `A(p, n, k)` -/

private def commEval {α : Type*} :
    ∀ {p : ℕ}, (Fin p → Equiv.Perm α) → (Fin p → ℤ) → Equiv.Perm α
  | 0, _, _ => 1
  | _ + 1, σ, v => σ 0 ^ v 0 * commEval (fun i => σ i.succ) (fun i => v i.succ)

private lemma commEval_comm {α : Type*} :
    ∀ {p : ℕ} (σ : Fin p → Equiv.Perm α) (_hcomm : ∀ i j, Commute (σ i) (σ j))
      (v : Fin p → ℤ) (g : Equiv.Perm α),
      (∀ i, Commute (σ i) g) → Commute (commEval σ v) g
  | 0, _, _, _, _, _ => Commute.one_left _
  | _ + 1, σ, hc, v, g, hg => by
    simp only [commEval]
    exact ((hg 0).zpow_left (v 0)).mul_left
      (commEval_comm (fun i => σ i.succ) (fun i j => hc i.succ j.succ) _ g (fun i => hg i.succ))

private lemma commEval_zero {α : Type*} :
    ∀ {p : ℕ} (σ : Fin p → Equiv.Perm α), commEval σ 0 = 1
  | 0, _ => rfl
  | _ + 1, σ => by
    simp only [commEval, Pi.zero_apply, zpow_zero, one_mul]
    exact commEval_zero (fun i => σ i.succ)

private lemma commEval_add {α : Type*} :
    ∀ {p : ℕ} (σ : Fin p → Equiv.Perm α) (_hcomm : ∀ i j, Commute (σ i) (σ j))
      (u v : Fin p → ℤ),
      commEval σ (u + v) = commEval σ u * commEval σ v
  | 0, _, _, _, _ => by simp [commEval]
  | _ + 1, σ, hc, u, v => by
    simp only [commEval, Pi.add_apply, zpow_add]
    have htail := commEval_add (fun i => σ i.succ) (fun i j => hc i.succ j.succ)
      (fun i => u i.succ) (fun i => v i.succ)
    change σ 0 ^ u 0 * σ 0 ^ v 0 * commEval (fun i => σ i.succ) ((fun i => u i.succ) + (fun i => v i.succ)) = _
    rw [htail]
    have hmid : Commute (σ 0 ^ v 0) (commEval (fun i => σ i.succ) (fun i => u i.succ)) :=
      ((commEval_comm (fun i => σ i.succ) (fun i j => hc i.succ j.succ)
        (fun i => u i.succ) (σ 0) (fun i => hc i.succ 0)).zpow_right (v 0)).symm
    calc σ 0 ^ u 0 * σ 0 ^ v 0 *
            (commEval (fun i => σ i.succ) (fun i => u i.succ) *
             commEval (fun i => σ i.succ) (fun i => v i.succ))
        = σ 0 ^ u 0 * (σ 0 ^ v 0 * commEval (fun i => σ i.succ) (fun i => u i.succ)) *
            commEval (fun i => σ i.succ) (fun i => v i.succ) := by group
      _ = σ 0 ^ u 0 * (commEval (fun i => σ i.succ) (fun i => u i.succ) * σ 0 ^ v 0) *
            commEval (fun i => σ i.succ) (fun i => v i.succ) := by rw [hmid.eq]
      _ = σ 0 ^ u 0 * commEval (fun i => σ i.succ) (fun i => u i.succ) *
            (σ 0 ^ v 0 * commEval (fun i => σ i.succ) (fun i => v i.succ)) := by group

private lemma commEval_single {α : Type*} :
    ∀ {p : ℕ} (σ : Fin p → Equiv.Perm α) (i : Fin p),
      commEval σ (Pi.single i 1) = σ i
  | 0, _, i => Fin.elim0 i
  | p' + 1, σ, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [commEval, Pi.single_eq_same, zpow_one]
      have h0 : (fun j : Fin p' => Pi.single (M := fun _ => ℤ) (0 : Fin (p' + 1)) 1 j.succ) =
          (0 : Fin p' → ℤ) := by
        funext j; simp [Pi.single_apply, Fin.succ_ne_zero]
      rw [h0, commEval_zero, mul_one]
    · intro j
      simp only [commEval, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, zpow_zero, one_mul]
      have hs : (fun k : Fin p' => Pi.single (M := fun _ => ℤ) j.succ 1 k.succ) =
          Pi.single (M := fun _ => ℤ) j 1 := by
        funext k; simp [Pi.single_apply, Fin.succ_inj]
      rw [hs, commEval_single]

private lemma commEval_hom_eq {α : Type*} :
    ∀ {p : ℕ} (φ : Multiplicative (Fin p → ℤ) →* Equiv.Perm α) (v : Fin p → ℤ),
      commEval (fun i => φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i 1))) v =
        φ (Multiplicative.ofAdd v)
  | 0, φ, v => by
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv; change 1 = φ 1; exact (map_one φ).symm
  | p + 1, φ, v => by
    simp only [commEval]
    let tailV : Fin (p + 1) → ℤ := Fin.cons (α := fun _ => ℤ) 0 (fun i => v i.succ)
    have hsplit : v = Pi.single (M := fun _ => ℤ) 0 (v 0) + tailV := by
      ext i; refine Fin.cases ?_ ?_ i
      · simp [tailV]
      · intro j; simp [tailV, Pi.single_apply, Fin.succ_ne_zero]
    have h1 : φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) 0 1)) ^ v 0 =
        φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) 0 (v 0))) := by
      rw [← map_zpow]; congr 1
      change Multiplicative.ofAdd (v 0 • Pi.single (M := fun _ => ℤ) 0 1) = _
      congr 1; ext j; simp [Pi.single_apply]
    let emb : Multiplicative (Fin p → ℤ) →* Multiplicative (Fin (p + 1) → ℤ) :=
      { toFun := fun w => Multiplicative.ofAdd (Fin.cons (α := fun _ => ℤ) 0 (Multiplicative.toAdd w))
        map_one' := by
          change Multiplicative.ofAdd (Fin.cons (α := fun _ => ℤ) 0 (0 : Fin p → ℤ)) =
            Multiplicative.ofAdd (0 : Fin (p + 1) → ℤ)
          congr 1; ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_mul' := fun w₁ w₂ => by
          change Multiplicative.ofAdd (Fin.cons (α := fun _ => ℤ) 0 (Multiplicative.toAdd w₁ + Multiplicative.toAdd w₂)) =
            Multiplicative.ofAdd (Fin.cons (α := fun _ => ℤ) 0 (Multiplicative.toAdd w₁) +
              Fin.cons (α := fun _ => ℤ) 0 (Multiplicative.toAdd w₂))
          congr 1; ext i; refine Fin.cases (by simp) (fun _ => rfl) i }
    let ψ : Multiplicative (Fin p → ℤ) →* Equiv.Perm α := φ.comp emb
    have h2 : commEval (fun i : Fin p => φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i.succ 1)))
        (fun i => v i.succ) = φ (Multiplicative.ofAdd tailV) := by
      have heq := commEval_hom_eq ψ (fun i => v i.succ)
      have harg : (fun i : Fin p => ψ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i 1))) =
          fun i : Fin p => φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i.succ 1)) := by
        funext i; dsimp only [ψ, MonoidHom.comp_apply, emb, MonoidHom.coe_mk, OneHom.coe_mk]
        congr 2; ext j; refine Fin.cases (by simp [Pi.single_apply, Fin.succ_ne_zero])
          (fun k => by simp [Pi.single_apply, Fin.succ_inj]) j
      rw [harg] at heq; exact heq
    rw [h1, h2, ← map_mul]
    congr 1
    change Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) 0 (v 0) + tailV) = _
    rw [← hsplit]

private def commTupleEquivHom (p : ℕ) (α : Type*) :
    {σ : Fin p → Equiv.Perm α // ∀ i j, Commute (σ i) (σ j)} ≃
      (Multiplicative (Fin p → ℤ) →* Equiv.Perm α) where
  toFun s :=
    { toFun := fun v => commEval s.1 v.toAdd
      map_one' := commEval_zero s.1
      map_mul' := fun u v => commEval_add s.1 s.2 u.toAdd v.toAdd }
  invFun φ :=
    ⟨fun i => φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i 1)), fun i j => by
      change φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i 1)) *
          φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) j 1)) =
        φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) j 1)) *
          φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) i 1))
      rw [← map_mul φ, ← map_mul φ, mul_comm]⟩
  left_inv s := Subtype.ext (funext fun i => commEval_single s.1 i)
  right_inv φ := by
    apply MonoidHom.ext; intro v
    exact commEval_hom_eq φ (Multiplicative.toAdd v)

private lemma commEval_mem_closure {α : Type*} :
    ∀ {p : ℕ} (σ : Fin p → Equiv.Perm α) (v : Fin p → ℤ),
      commEval σ v ∈ Subgroup.closure (Set.range σ)
  | 0, _, _ => by simp [commEval]
  | _ + 1, σ, v => by
    simp only [commEval]
    refine Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self 0)) _) ?_
    refine Subgroup.closure_mono ?_ (commEval_mem_closure (fun i => σ i.succ) (fun i => v i.succ))
    rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩

private lemma commEval_range_eq_closure {α : Type*} {p : ℕ}
    (σ : Fin p → Equiv.Perm α) (hcomm : ∀ i j, Commute (σ i) (σ j)) :
    (Set.range (commEval σ)) = (Subgroup.closure (Set.range σ) : Set (Equiv.Perm α)) := by
  ext g; constructor
  · rintro ⟨v, rfl⟩; exact commEval_mem_closure σ v
  · intro hg
    let H : Subgroup (Equiv.Perm α) :=
      { carrier := Set.range (commEval σ)
        mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, commEval_add σ hcomm u v⟩
        one_mem' := ⟨0, commEval_zero σ⟩
        inv_mem' := by
          rintro _ ⟨u, rfl⟩
          exact ⟨-u, by
            have h := commEval_add σ hcomm u (-u)
            rw [add_neg_cancel, commEval_zero] at h
            exact eq_inv_of_mul_eq_one_right h.symm⟩ }
    have hle : Subgroup.closure (Set.range σ) ≤ H :=
      (Subgroup.closure_le H).mpr (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single (M := fun _ => ℤ) i 1, commEval_single σ i⟩)
    exact hle hg

private def TransAct (p : ℕ) (α : Type*) :=
  {φ : Multiplicative (Fin p → ℤ) →* Equiv.Perm α // ∀ x y : α, ∃ g, φ g x = y}

private lemma card_transAct (p : ℕ) (hp : 1 ≤ p) (α : Type*) [Fintype α] [Nonempty α] :
    Finite (TransAct p α) ∧
    Nat.card (TransAct p α) = B p (Fintype.card α) * (Fintype.card α - 1).factorial := by
  classical
  let a₀ : α := Classical.arbitrary α
  let m := Fintype.card α
  have hm : 1 ≤ m := Fintype.card_pos
  have eTrans : TransAct p α ≃
      Σ (K : {K : AddSubgroup (Fin p → ℤ) // K.index = m}),
        {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀} := by
    let stab (φ : Multiplicative (Fin p → ℤ) →* Equiv.Perm α) : AddSubgroup (Fin p → ℤ) :=
      { carrier := {v | φ (Multiplicative.ofAdd v) a₀ = a₀}
        zero_mem' := by simp
        add_mem' := fun {u v} hu hv => by
          change φ (Multiplicative.ofAdd (u + v)) a₀ = a₀
          change φ (Multiplicative.ofAdd u * Multiplicative.ofAdd v) a₀ = a₀
          rw [map_mul, Equiv.Perm.mul_apply, hv, hu]
        neg_mem' := fun {u} hu => by
          change φ (Multiplicative.ofAdd (-u)) a₀ = a₀
          have : φ (Multiplicative.ofAdd (-u)) = (φ (Multiplicative.ofAdd u))⁻¹ := by
            rw [← map_inv]; rfl
          rw [this, Equiv.Perm.inv_eq_iff_eq]; exact hu.symm }
    let mkβ (φ : TransAct p α) : ((Fin p → ℤ) ⧸ stab φ.1) ≃ α := by
      let f : (Fin p → ℤ) ⧸ stab φ.1 → α :=
        Quotient.lift (fun v => φ.1 (Multiplicative.ofAdd v) a₀) fun u v hrel => by
          have hmem : -u + v ∈ stab φ.1 := QuotientAddGroup.leftRel_apply.mp hrel
          change φ.1 (Multiplicative.ofAdd (-u + v)) a₀ = a₀ at hmem
          have h1 : φ.1 (Multiplicative.ofAdd v) a₀ =
              φ.1 (Multiplicative.ofAdd u) (φ.1 (Multiplicative.ofAdd (-u + v)) a₀) := by
            rw [← Equiv.Perm.mul_apply, ← map_mul]
            have harg : Multiplicative.ofAdd v = Multiplicative.ofAdd u * Multiplicative.ofAdd (-u + v) := by
              change Multiplicative.ofAdd v = Multiplicative.ofAdd (u + (-u + v)); congr 1; abel
            rw [harg]
          rw [h1, hmem]
      refine Equiv.ofBijective f ⟨?_, ?_⟩
      · intro q₁ q₂ heq
        refine Quotient.inductionOn₂ q₁ q₂ (fun u v h => ?_) heq
        change φ.1 (Multiplicative.ofAdd u) a₀ = φ.1 (Multiplicative.ofAdd v) a₀ at h
        apply Quotient.sound
        exact (QuotientAddGroup.leftRel_apply).mpr (by
          change φ.1 (Multiplicative.ofAdd (-u + v)) a₀ = a₀
          change φ.1 (Multiplicative.ofAdd (-u) * Multiplicative.ofAdd v) a₀ = a₀
          rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul]
          have : Multiplicative.ofAdd (-u) * Multiplicative.ofAdd u = 1 := by
            change Multiplicative.ofAdd (-u + u) = Multiplicative.ofAdd 0; simp
          rw [this, map_one]; rfl)

      · intro y
        obtain ⟨g, hg⟩ := φ.2 a₀ y
        exact ⟨QuotientAddGroup.mk g.toAdd, hg⟩
    exact
      { toFun := fun φ =>
          ⟨⟨stab φ.1, by rw [AddSubgroup.index_eq_card, Nat.card_congr (mkβ φ), Nat.card_eq_fintype_card]⟩,
            ⟨mkβ φ, by change φ.1 1 a₀ = a₀; simp⟩⟩
        invFun := fun ⟨K, β⟩ =>
          ⟨{ toFun := fun g =>
                β.1.symm.trans ((Equiv.addLeft (QuotientAddGroup.mk g.toAdd)).trans β.1)
             map_one' := by ext x; simp
             map_mul' := fun g₁ g₂ => by
               ext x
               simp [Equiv.Perm.mul_apply, add_assoc] },
            fun x y => by
              obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (β.1.symm y - β.1.symm x)
              refine ⟨Multiplicative.ofAdd v, ?_⟩
              simp [hv, sub_add_cancel]⟩
        left_inv := fun φ => by
          apply Subtype.ext; apply MonoidHom.ext; intro g; ext x
          obtain ⟨h, hh⟩ := φ.2 a₀ x
          have hsym : (mkβ φ).symm x = QuotientAddGroup.mk (Multiplicative.toAdd h) :=
            (mkβ φ).symm_apply_eq.mpr hh.symm
          change (mkβ φ) (QuotientAddGroup.mk (Multiplicative.toAdd g) + (mkβ φ).symm x) = φ.1 g x
          rw [hsym]
          change φ.1 (Multiplicative.ofAdd (Multiplicative.toAdd g + Multiplicative.toAdd h)) a₀ = φ.1 g x
          change φ.1 (g * h) a₀ = φ.1 g x
          rw [map_mul, Equiv.Perm.mul_apply, hh]
        right_inv := fun ⟨K, β⟩ => by
          have h0 : β.1.symm a₀ = 0 := β.1.symm_apply_eq.mpr β.2.symm
          have hstab : ∀ v : Fin p → ℤ,
              β.1 (QuotientAddGroup.mk v + β.1.symm a₀) = a₀ ↔ v ∈ K.1 := by
            intro v
            rw [h0, add_zero]
            constructor
            · intro h; exact (QuotientAddGroup.eq_zero_iff v).mp (β.1.injective (h.trans β.2.symm))
            · intro hv; rw [(QuotientAddGroup.eq_zero_iff v).mpr hv, β.2]
          have hsig : ∀ (K₁ K₂ : {K : AddSubgroup (Fin p → ℤ) // K.index = m}) (hK : K₁ = K₂)
              (β₁ : {β : ((Fin p → ℤ) ⧸ K₁.1) ≃ α // β 0 = a₀})
              (β₂ : {β : ((Fin p → ℤ) ⧸ K₂.1) ≃ α // β 0 = a₀}),
              (∀ v : Fin p → ℤ, β₁.1 (QuotientAddGroup.mk v) = β₂.1 (QuotientAddGroup.mk v)) →
              (⟨K₁, β₁⟩ : Σ K : {K : AddSubgroup (Fin p → ℤ) // K.index = m},
                {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀}) = ⟨K₂, β₂⟩ := by
            intro K₁ K₂ hK β₁ β₂ hval; subst hK
            congr 1; apply Subtype.ext; apply Equiv.ext; intro q
            exact Quotient.inductionOn q hval
          refine hsig _ _ (Subtype.ext (by ext v; exact hstab v)) _ _ fun v => ?_
          change β.1 (QuotientAddGroup.mk v + β.1.symm a₀) = β.1 (QuotientAddGroup.mk v)
          rw [h0, add_zero] }
  obtain ⟨hfinK, hcardK⟩ := card_subgroups_eq_B p hp m hm
  haveI := hfinK
  have hcardβ : ∀ K : {K : AddSubgroup (Fin p → ℤ) // K.index = m},
      Finite {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀} ∧
      Nat.card {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀} = (m - 1).factorial := by
    intro K
    have hcardQ : Nat.card ((Fin p → ℤ) ⧸ K.1) = m := by rw [← AddSubgroup.index_eq_card, K.2]
    haveI : Finite ((Fin p → ℤ) ⧸ K.1) := Nat.finite_of_card_ne_zero (hcardQ.symm ▸ (by omega : m ≠ 0))
    letI : Fintype ((Fin p → ℤ) ⧸ K.1) := Fintype.ofFinite _
    have hfc : Fintype.card ((Fin p → ℤ) ⧸ K.1) = Fintype.card α := by
      rw [← Nat.card_eq_fintype_card, hcardQ]
    let e₀ : ((Fin p → ℤ) ⧸ K.1) ≃ α := by
      let e' := Fintype.equivOfCardEq hfc
      exact e'.trans (Equiv.swap (e' 0) a₀)
    have he₀ : e₀ 0 = a₀ := by simp [e₀]
    let eSub : {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀} ≃
        Equiv.Perm {x : α // x ≠ a₀} :=
      { toFun := fun ⟨β, hβ⟩ =>
          { toFun := fun ⟨x, hx⟩ => ⟨β (e₀.symm x), fun h => hx (by
              have : e₀.symm x = 0 := β.injective (h.trans hβ.symm)
              rw [← e₀.apply_symm_apply x, this, he₀])⟩
            invFun := fun ⟨y, hy⟩ => ⟨e₀ (β.symm y), fun h => hy (by
              have : β.symm y = 0 := e₀.injective (h.trans he₀.symm)
              rw [← β.apply_symm_apply y, this, hβ])⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (by simp) }
        invFun := fun τ =>
          ⟨{ toFun := fun q => if hq : q = 0 then a₀ else (τ ⟨e₀ q, fun h => hq (e₀.injective (h.trans he₀.symm))⟩).1
             invFun := fun y => if hy : y = a₀ then 0 else e₀.symm (τ.symm ⟨y, hy⟩).1
             left_inv := fun q => by
               by_cases hq : q = 0
               · simp [hq]
               · have hne : (τ ⟨e₀ q, fun h => hq (e₀.injective (h.trans he₀.symm))⟩).1 ≠ a₀ :=
                   (τ _).2
                 simp [hq, hne]
             right_inv := fun y => by
               by_cases hy : y = a₀
               · simp [hy]
               · have hne : e₀.symm (τ.symm ⟨y, hy⟩).1 ≠ 0 :=
                   fun h => (τ.symm ⟨y, hy⟩).2 (by rw [← e₀.apply_symm_apply (τ.symm _).1, h, he₀])
                 simp [hy, hne] }, by simp⟩
        left_inv := fun ⟨β, hβ⟩ => by
          apply Subtype.ext; ext q
          by_cases hq : q = 0
          · simp [hq, hβ]
          · simp [hq]
        right_inv := fun τ => by
          ext ⟨x, hx⟩
          have hne : e₀.symm x ≠ 0 := fun h => hx (by rw [← e₀.apply_symm_apply x, h, he₀])
          simp [hne] }
    refine ⟨Finite.of_equiv _ eSub.symm, ?_⟩
    rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl,
      show Fintype.card {x : α // x = a₀} = 1 from by
        haveI : Unique {x : α // x = a₀} := ⟨⟨a₀, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
        exact Fintype.card_unique]
  haveI : ∀ K : {K : AddSubgroup (Fin p → ℤ) // K.index = m},
      Finite {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀} := fun K => (hcardβ K).1
  letI : Fintype {K : AddSubgroup (Fin p → ℤ) // K.index = m} := Fintype.ofFinite _
  refine ⟨Finite.of_equiv _ eTrans.symm, ?_⟩
  rw [Nat.card_congr eTrans, Nat.card_sigma]
  simp only [show ∀ K : {K : AddSubgroup (Fin p → ℤ) // K.index = m},
    Nat.card {β : ((Fin p → ℤ) ⧸ K.1) ≃ α // β 0 = a₀} = (m - 1).factorial from
    fun K => (hcardβ K).2]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hcardK]

private lemma card_colorings_fiber :
    ∀ {k n : ℕ} (a : Fin k → ℕ), (∑ j : Fin k, a j = n) →
      (Fintype.card {c : Fin n → Fin k // ∀ j, (Finset.univ.filter (fun x => c x = j)).card = a j}) *
        (∏ j : Fin k, (a j).factorial) = n.factorial
  | 0, n, a, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    subst hsum
    simp
  | k + 1, n, a, hsum => by
    let S_card (c : Fin n → Fin (k + 1)) := Finset.univ.filter (fun x => c x = Fin.last k)
    let eColor : {c : Fin n → Fin (k + 1) // ∀ j, (Finset.univ.filter (fun x => c x = j)).card = a j} ≃
        Σ (s : {s : Finset (Fin n) // s.card = a (Fin.last k)}),
          {c' : {x : Fin n // x ∉ s.1} → Fin k //
            ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc} := by
      exact
        { toFun := fun ⟨c, hc⟩ =>
            ⟨⟨Finset.univ.filter (fun x => c x = Fin.last k), hc (Fin.last k)⟩,
              ⟨fun ⟨x, hx⟩ =>
                (c x).castPred (fun h => hx (by simp [h])),
                fun j => by
                  rw [← hc j.castSucc]
                  refine Finset.card_bij (fun (x : {x : Fin n // x ∉ Finset.univ.filter (fun x => c x = Fin.last k)}) _ => x.1) ?_ ?_ ?_
                  · rintro ⟨x, hx⟩ hmem
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
                    simpa [Fin.ext_iff] using hmem
                  · rintro ⟨x, _⟩ _ ⟨y, _⟩ _ h; exact Subtype.ext h
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                    have hne : c x ≠ Fin.last k := by rw [hx]; exact Fin.castSucc_ne_last j
                    refine ⟨⟨x, by simp [hne]⟩, ?_, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    simpa [Fin.ext_iff] using hx⟩⟩
          invFun := fun ⟨s, c'⟩ =>
            ⟨fun x => if hx : x ∈ s.1 then Fin.last k else (c'.1 ⟨x, hx⟩).castSucc,
              fun j => by
                refine Fin.lastCases ?_ ?_ j
                · convert s.2 using 2; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_cases hx : x ∈ s.1 <;> simp [hx, Fin.castSucc_ne_last]
                · intro j'
                  rw [← c'.2 j']
                  refine Finset.card_bij (fun x hx => ⟨x, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                    intro hs; rw [dif_pos hs] at hx; exact Fin.castSucc_ne_last j' hx.symm⟩) ?_ ?_ ?_
                  · intro x hx
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                    have hs : x ∉ s.1 := fun hs => by rw [dif_pos hs] at hx; exact Fin.castSucc_ne_last j' hx.symm
                    rw [dif_neg hs] at hx
                    exact Fin.castSucc_inj.mp hx
                  · intro x _ y _ h; exact congr_arg Subtype.val h
                  · rintro ⟨x, hx⟩ hmem
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                    exact ⟨x, by simp [hx, hmem], rfl⟩⟩
          left_inv := fun ⟨c, _⟩ => Subtype.ext (funext fun x => by
            by_cases hx : c x = Fin.last k
            · simp [hx]
            · simp [hx, Fin.castSucc_castPred])
          right_inv := fun ⟨s, c'⟩ => by
            have hs : Finset.univ.filter (fun x : Fin n =>
                (if hx : x ∈ s.1 then Fin.last k else (c'.1 ⟨x, hx⟩).castSucc) = Fin.last k) = s.1 := by
              ext x; by_cases hx : x ∈ s.1 <;> simp [hx, Fin.castSucc_ne_last]
            have hcol_heq : ∀ (s₁ s₂ : {s : Finset (Fin n) // s.card = a (Fin.last k)}) (_hs : s₁ = s₂)
                (c₁ : {c' : {x : Fin n // x ∉ s₁.1} → Fin k // ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc})
                (c₂ : {c' : {x : Fin n // x ∉ s₂.1} → Fin k // ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc}),
                (∀ (x : Fin n) (h₁ : x ∉ s₁.1) (h₂ : x ∉ s₂.1), c₁.1 ⟨x, h₁⟩ = c₂.1 ⟨x, h₂⟩) →
                (⟨s₁, c₁⟩ : Σ s : {s : Finset (Fin n) // s.card = a (Fin.last k)},
                  {c' : {x : Fin n // x ∉ s.1} → Fin k // ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc}) = ⟨s₂, c₂⟩ := by
              intro s₁ s₂ heq c₁ c₂ hv; subst heq
              congr 1; apply Subtype.ext; funext ⟨x, hx⟩; exact hv x hx hx
            refine hcol_heq _ _ (Subtype.ext hs) _ _ fun x h₁ h₂ => ?_
            simp [h₂] }
    have hsum' : ∑ j : Fin k, a j.castSucc = n - a (Fin.last k) := by
      rw [Fin.sum_univ_castSucc] at hsum; omega
    have ha_le : a (Fin.last k) ≤ n := by
      rw [Fin.sum_univ_castSucc] at hsum; omega
    rw [Fintype.card_congr eColor, Fintype.card_sigma]
    have hfib : ∀ s : {s : Finset (Fin n) // s.card = a (Fin.last k)},
        Fintype.card {c' : {x : Fin n // x ∉ s.1} → Fin k //
          ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc} *
        (∏ j : Fin k, (a j.castSucc).factorial) = (n - a (Fin.last k)).factorial := by
      intro s
      have hcard_c : Fintype.card {x : Fin n // x ∉ s.1} = n - a (Fin.last k) := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, s.2, Fintype.card_fin]
      let eqv := Fintype.equivFinOfCardEq hcard_c
      let e' : {c' : {x : Fin n // x ∉ s.1} → Fin k //
          ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc} ≃
        {c'' : Fin (n - a (Fin.last k)) → Fin k //
          ∀ j, (Finset.univ.filter (fun x => c'' x = j)).card = a j.castSucc} :=
        { toFun := fun ⟨c', hc'⟩ => ⟨c' ∘ eqv.symm, fun j => by
            rw [← hc' j]
            refine Finset.card_bij (fun x _ => eqv.symm x) ?_ ?_ ?_
            · intro x hx; simpa using hx
            · intro x _ y _ h; exact eqv.symm.injective h
            · intro y hy; exact ⟨eqv y, by simpa using hy, eqv.symm_apply_apply y⟩⟩
          invFun := fun ⟨c'', hc''⟩ => ⟨c'' ∘ eqv, fun j => by
            rw [← hc'' j]
            refine Finset.card_bij (fun x _ => eqv x) ?_ ?_ ?_
            · intro x hx; simpa using hx
            · intro x _ y _ h; exact eqv.injective h
            · intro y hy; exact ⟨eqv.symm y, by simpa using hy, eqv.apply_symm_apply y⟩⟩
          left_inv := fun ⟨c', _⟩ => Subtype.ext (funext fun x => by simp)
          right_inv := fun ⟨c'', _⟩ => Subtype.ext (funext fun x => by simp) }
      rw [Fintype.card_congr e']
      exact card_colorings_fiber (fun j => a j.castSucc) hsum'
    rw [Fin.prod_univ_castSucc]
    calc (∑ s : {s : Finset (Fin n) // s.card = a (Fin.last k)},
            Fintype.card {c' : {x : Fin n // x ∉ s.1} → Fin k //
              ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc}) *
            ((∏ j : Fin k, (a j.castSucc).factorial) * (a (Fin.last k)).factorial)
        = (∑ s : {s : Finset (Fin n) // s.card = a (Fin.last k)},
            Fintype.card {c' : {x : Fin n // x ∉ s.1} → Fin k //
              ∀ j, (Finset.univ.filter (fun x => c' x = j)).card = a j.castSucc} *
            (∏ j : Fin k, (a j.castSucc).factorial)) * (a (Fin.last k)).factorial := by
          rw [← mul_assoc, Finset.sum_mul]
      _ = (∑ _s : {s : Finset (Fin n) // s.card = a (Fin.last k)},
            (n - a (Fin.last k)).factorial) * (a (Fin.last k)).factorial := by
          congr 1; exact Finset.sum_congr rfl fun s _ => hfib s
      _ = (n.choose (a (Fin.last k))) * (n - a (Fin.last k)).factorial * (a (Fin.last k)).factorial := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          congr 2
          rw [Fintype.card_subtype]
          convert Finset.card_powersetCard (a (Fin.last k)) (Finset.univ : Finset (Fin n)) using 1
          · congr 1; ext s; simp [Finset.mem_powersetCard]
          · simp
      _ = n.factorial := by
          rw [mul_assoc, mul_comm (n - a (Fin.last k)).factorial, ← mul_assoc,
            Nat.choose_mul_factorial_mul_factorial ha_le]

private lemma A_formula (p n k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (A p n k : ℝ) =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ a ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i),
          ∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ) := by
  classical
  let S := {σ : Fin p → Equiv.Perm (Fin n) //
    (∀ i j, Commute (σ i) (σ j)) ∧
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure (Set.range σ)) (Fin n)) = k}
  let T := Σ (s : S),
    (MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s.1)) (Fin n) ≃ Fin k)
  let SurjCol := {c : Fin n → Fin k // Function.Surjective c}
  have hT_left : Nat.card T = A p n k * k.factorial := by
    rw [Nat.card_sigma]
    have hfib : ∀ s : S,
        Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s.1)) (Fin n) ≃ Fin k) =
          k.factorial := by
      intro s
      have hcard : Fintype.card (MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s.1)) (Fin n)) =
          Fintype.card (Fin k) := by
        rw [← Nat.card_eq_fintype_card, s.2.2, Fintype.card_fin]
      let eqv := Fintype.equivOfCardEq hcard
      rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) eqv.symm), Nat.card_eq_fintype_card,
        Fintype.card_perm, ← Nat.card_eq_fintype_card, s.2.2]
    simp only [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  have hfib_app : ∀ {c : Fin n → Fin k} (ψ : ∀ j : Fin k, TransAct p {x : Fin n // c x = j})
      (g : Multiplicative (Fin p → ℤ)) (y : Fin n) (j : Fin k) (hy : c y = j),
      ((ψ (c y)).1 g ⟨y, rfl⟩).1 = ((ψ j).1 g ⟨y, hy⟩).1 := by
    intro c ψ g y j hy; subst hy; rfl
  let glueHom (c : Fin n → Fin k) (ψ : ∀ j : Fin k, TransAct p {x : Fin n // c x = j}) :
      Multiplicative (Fin p → ℤ) →* Equiv.Perm (Fin n) :=
    { toFun := fun g =>
        { toFun := fun x => ((ψ (c x)).1 g ⟨x, rfl⟩).1
          invFun := fun x => ((ψ (c x)).1 g⁻¹ ⟨x, rfl⟩).1
          left_inv := fun x => by
            dsimp only
            set y := (ψ (c x)).1 g ⟨x, rfl⟩
            rw [hfib_app ψ g⁻¹ y.1 (c x) y.2]
            have : (ψ (c x)).1 g⁻¹ y = ⟨x, rfl⟩ := by
              change ((ψ (c x)).1 g⁻¹ * (ψ (c x)).1 g) ⟨x, rfl⟩ = ⟨x, rfl⟩
              rw [← map_mul, inv_mul_cancel, map_one]; rfl
            exact congr_arg Subtype.val this
          right_inv := fun x => by
            dsimp only
            set y := (ψ (c x)).1 g⁻¹ ⟨x, rfl⟩
            rw [hfib_app ψ g y.1 (c x) y.2]
            have : (ψ (c x)).1 g y = ⟨x, rfl⟩ := by
              change ((ψ (c x)).1 g * (ψ (c x)).1 g⁻¹) ⟨x, rfl⟩ = ⟨x, rfl⟩
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            exact congr_arg Subtype.val this }
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by
        ext x
        dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        set y := (ψ (c x)).1 g₂ ⟨x, rfl⟩
        rw [hfib_app ψ g₁ y.1 (c x) y.2, map_mul]; rfl }
  have hS_heq : ∀ (s₁ s₂ : S) (hs : s₁ = s₂)
      (f₁ : MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s₁.1)) (Fin n) ≃ Fin k)
      (f₂ : MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s₂.1)) (Fin n) ≃ Fin k),
      (∀ x : Fin n, f₁ (Quotient.mk _ x) = f₂ (Quotient.mk _ x)) →
      (⟨s₁, f₁⟩ : T) = ⟨s₂, f₂⟩ := by
    intro s₁ s₂ hs f₁ f₂ hf; subst hs
    congr 1; apply Equiv.ext; intro q; exact Quotient.inductionOn q hf
  let splitAct (s : S)
      (f : MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s.1)) (Fin n) ≃ Fin k) :
      ∀ j : Fin k, TransAct p {x : Fin n // f (Quotient.mk _ x) = j} := fun j =>
    let φ := commTupleEquivHom p (Fin n) ⟨s.1, s.2.1⟩
    have hpres : ∀ g x, f (Quotient.mk _ (φ g x)) = f (Quotient.mk _ x) := fun g x => by
      congr 1; apply Quotient.sound
      exact ⟨⟨φ g, by
        change φ g ∈ (Subgroup.closure (Set.range s.1) : Set (Equiv.Perm (Fin n)))
        rw [← commEval_range_eq_closure s.1 s.2.1]; exact ⟨Multiplicative.toAdd g, rfl⟩⟩, rfl⟩
    ⟨{ toFun := fun g =>
        { toFun := fun ⟨x, hx⟩ => ⟨φ g x, (hpres g x).trans hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨φ g⁻¹ x, (hpres g⁻¹ x).trans hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (φ g⁻¹ * φ g) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (φ g * φ g⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
       map_one' := by ext ⟨x, _⟩; simp
       map_mul' := fun g₁ g₂ => by ext ⟨x, _⟩; simp [Equiv.Perm.mul_apply] },
      fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        have hq : f (Quotient.mk _ x) = f (Quotient.mk _ y) := hx.trans hy.symm
        have hrel := Quotient.exact (f.injective hq)
        obtain ⟨⟨τ, hτ⟩, hτxy⟩ := hrel
        have hτ' : τ ∈ (Subgroup.closure (Set.range s.1) : Set (Equiv.Perm (Fin n))) := hτ
        rw [← commEval_range_eq_closure s.1 s.2.1] at hτ'
        obtain ⟨v, rfl⟩ := hτ'
        refine ⟨Multiplicative.ofAdd (-v), Subtype.ext ?_⟩
        change (commEval s.1 (-v)) x = y
        have hinv : commEval s.1 (-v) = (commEval s.1 v)⁻¹ := by
          have := commEval_add s.1 s.2.1 (-v) v
          rw [neg_add_cancel, commEval_zero] at this
          exact eq_inv_of_mul_eq_one_left this.symm
        rw [hinv, Equiv.Perm.inv_eq_iff_eq]
        exact hτxy.symm⟩
  have hglue_split : ∀ (s : S)
      (f : MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s.1)) (Fin n) ≃ Fin k),
      glueHom (fun x => f (Quotient.mk _ x)) (splitAct s f) =
        commTupleEquivHom p (Fin n) ⟨s.1, s.2.1⟩ := by
    intro s f; apply MonoidHom.ext; intro g; ext x; rfl
  let eT : T ≃ Σ (c : SurjCol), ∀ j : Fin k, TransAct p {x : Fin n // c.1 x = j} :=
    { toFun := fun ⟨s, f⟩ =>
        ⟨⟨fun x => f (Quotient.mk _ x), fun j => by
          obtain ⟨q, rfl⟩ := f.surjective j
          obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
          exact ⟨x, rfl⟩⟩, splitAct s f⟩
      invFun := fun ⟨⟨c, hsurj⟩, ψ⟩ =>
        let φ := glueHom c ψ
        let s := (commTupleEquivHom p (Fin n)).symm φ
        have hrel_iff : ∀ x y : Fin n,
            (MulAction.orbitRel (Subgroup.closure (Set.range s.1)) (Fin n)) x y ↔ c x = c y := by
          intro x y; constructor
          · rintro ⟨⟨τ, hτ⟩, hτy⟩
            have hτ' : τ ∈ (Subgroup.closure (Set.range s.1) : Set (Equiv.Perm (Fin n))) := hτ
            rw [← commEval_range_eq_closure s.1 s.2] at hτ'
            obtain ⟨v, hv⟩ := hτ'
            have hτeq : τ = φ (Multiplicative.ofAdd v) := by
              rw [← hv]
              change commTupleEquivHom p (Fin n) s (Multiplicative.ofAdd v) = _
              rw [Equiv.apply_symm_apply]
            have hyx : φ (Multiplicative.ofAdd v) y = x := by
              change τ y = x at hτy; rwa [hτeq] at hτy
            exact (congr_arg c hyx).symm.trans ((ψ (c y)).1 (Multiplicative.ofAdd v) ⟨y, rfl⟩).2
          · intro hxy
            obtain ⟨g, hg⟩ := (ψ (c y)).2 ⟨y, rfl⟩ ⟨x, hxy⟩
            refine ⟨⟨φ g, ?_⟩, congr_arg Subtype.val hg⟩
            change φ g ∈ (Subgroup.closure (Set.range s.1) : Set (Equiv.Perm (Fin n)))
            rw [← commEval_range_eq_closure s.1 s.2]
            refine ⟨Multiplicative.toAdd g, ?_⟩
            change commTupleEquivHom p (Fin n) s g = φ g
            rw [Equiv.apply_symm_apply]
        let f : MulAction.orbitRel.Quotient (Subgroup.closure (Set.range s.1)) (Fin n) ≃ Fin k :=
          Equiv.ofBijective
            (Quotient.lift c (fun x y h => (hrel_iff x y).mp h))
            ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun x y hxy =>
              Quotient.sound ((hrel_iff x y).mpr hxy)) h,
             fun j => let ⟨x, hx⟩ := hsurj j; ⟨Quotient.mk _ x, hx⟩⟩
        ⟨⟨s.1, s.2, by rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]⟩, f⟩
      left_inv := fun ⟨s, f⟩ => by
        refine hS_heq _ _ (Subtype.ext ?_) _ _ (fun _ => rfl)
        change ((commTupleEquivHom p (Fin n)).symm
          (glueHom (fun x => f (Quotient.mk _ x)) (splitAct s f))).1 = s.1
        rw [hglue_split s f, Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨c, hsurj⟩, ψ⟩ => by
        have hψ_heq : ∀ (c₁ c₂ : SurjCol) (_hc : c₁ = c₂)
            (ψ₁ : ∀ j : Fin k, TransAct p {x : Fin n // c₁.1 x = j})
            (ψ₂ : ∀ j : Fin k, TransAct p {x : Fin n // c₂.1 x = j}),
            (∀ (j : Fin k) (g : Multiplicative (Fin p → ℤ)) (x : Fin n) (h₁ : c₁.1 x = j) (h₂ : c₂.1 x = j),
              ((ψ₁ j).1 g ⟨x, h₁⟩).1 = ((ψ₂ j).1 g ⟨x, h₂⟩).1) →
            (⟨c₁, ψ₁⟩ : Σ c : SurjCol, ∀ j : Fin k, TransAct p {x : Fin n // c.1 x = j}) = ⟨c₂, ψ₂⟩ := by
          intro c₁ c₂ heq ψ₁ ψ₂ hv; subst heq
          congr 1; funext j; apply Subtype.ext; apply MonoidHom.ext; intro g; ext ⟨x, hx⟩
          exact congr_arg Fin.val (hv j g x hx hx)
        refine hψ_heq _ _ (Subtype.ext rfl) _ _ fun j g x h₁ h₂ => ?_
        change (commTupleEquivHom p (Fin n)
          ((commTupleEquivHom p (Fin n)).symm (glueHom c ψ))) g x = ((ψ j).1 g ⟨x, h₂⟩).1
        rw [Equiv.apply_symm_apply]
        exact hfib_app ψ g x j h₂ }
  let A_set := (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)
  have hT_right : (Nat.card T : ℝ) =
      (n.factorial : ℝ) * ∑ a ∈ A_set, ∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ) := by
    haveI : ∀ c : SurjCol, ∀ j : Fin k, Nonempty {x : Fin n // c.1 x = j} :=
      fun c j => let ⟨x, hx⟩ := c.2 j; ⟨⟨x, hx⟩⟩
    haveI : ∀ c : SurjCol, ∀ j : Fin k, Finite (TransAct p {x : Fin n // c.1 x = j}) :=
      fun c j => (card_transAct p hp _).1
    rw [Nat.card_congr eT, Nat.card_sigma]
    have hfib : ∀ c : SurjCol,
        Nat.card (∀ j : Fin k, TransAct p {x : Fin n // c.1 x = j}) =
          ∏ j : Fin k, (B p ((Finset.univ.filter (fun x => c.1 x = j)).card) *
            ((Finset.univ.filter (fun x => c.1 x = j)).card - 1).factorial) := by
      intro c
      rw [Nat.card_pi]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [(card_transAct p hp _).2, Fintype.card_subtype]
    simp only [hfib]
    push_cast
    let sizeVec (c : SurjCol) : A_set :=
      ⟨fun j => (Finset.univ.filter (fun x => c.1 x = j)).card, by
        rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
        refine ⟨?_, fun j => by
          obtain ⟨x, hx⟩ := c.2 j
          exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩⟩
        rw [← Finset.card_biUnion (by
          intro i _ j _ hij
          exact Finset.disjoint_left.mpr fun x hxi hxj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
            exact hij (hxi.symm.trans hxj))]
        rw [show Finset.univ.biUnion (fun j : Fin k => Finset.univ.filter (fun x : Fin n => c.1 x = j)) = Finset.univ by
          ext x; simp, Finset.card_fin]⟩
    have hgrp : (∑ c : SurjCol, ∏ j : Fin k,
          ((B p ((Finset.univ.filter (fun x => c.1 x = j)).card) : ℝ) *
           (((Finset.univ.filter (fun x => c.1 x = j)).card - 1).factorial : ℝ))) =
        ∑ a ∈ A_set,
          ((Fintype.card {c : Fin n → Fin k // ∀ j, (Finset.univ.filter (fun x => c x = j)).card = a j} : ℝ) *
           ∏ j : Fin k, ((B p (a j) : ℝ) * ((a j - 1).factorial : ℝ))) := by
      rw [← Finset.sum_coe_sort A_set]
      rw [← Finset.sum_fiberwise_of_maps_to (g := sizeVec) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ c ∈ Finset.univ.filter (fun c : SurjCol => sizeVec c = a),
          (∏ j : Fin k, ((B p ((Finset.univ.filter (fun x => c.1 x = j)).card) : ℝ) *
            (((Finset.univ.filter (fun x => c.1 x = j)).card - 1).factorial : ℝ))) =
          ∏ j : Fin k, ((B p (a.1 j) : ℝ) * ((a.1 j - 1).factorial : ℝ)) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        have heq : ∀ j, (Finset.univ.filter (fun x => c.1 x = j)).card = a.1 j :=
          fun j => congr_fun (congr_arg Subtype.val hc.2) j
        simp only [heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact_mod_cast (show (Finset.univ.filter (fun c : SurjCol => sizeVec c = a)).card =
          Fintype.card {c : Fin n → Fin k // ∀ j, (Finset.univ.filter (fun x => c x = j)).card = a.1 j} by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨c, hc⟩ => ⟨c.1, fun j =>
              congr_fun (congr_arg Subtype.val (Finset.mem_filter.mp hc).2) j⟩
            invFun := fun ⟨c, hc⟩ => ⟨⟨c, fun j => by
              have hpos : 0 < (Finset.univ.filter (fun x => c x = j)).card := by
                rw [hc j]; exact (Finset.mem_filter.mp a.2).2 j
              obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
              exact ⟨x, (Finset.mem_filter.mp hx).2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (funext hc)⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl })
    rw [hgrp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsum : ∑ j : Fin k, a j = n := (Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp ha).1)
    have hpos : ∀ j, 1 ≤ a j := (Finset.mem_filter.mp ha).2
    have hfac := card_colorings_fiber a hsum
    have hprod_ne : (∏ j : Fin k, ((a j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfacR : (Fintype.card {c : Fin n → Fin k // ∀ j, (Finset.univ.filter (fun x => c x = j)).card = a j} : ℝ) =
        (n.factorial : ℝ) / ∏ j : Fin k, ((a j).factorial : ℝ) := by
      rw [eq_div_iff hprod_ne]; exact_mod_cast hfac
    rw [hfacR, div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    have hj_pos : (a j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpos j; omega)
    have hfj : ((a j).factorial : ℝ) = (a j : ℝ) * ((a j - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by have := hpos j; omega)).symm
    have hfj1 : ((a j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfj]
    field_simp [hj_pos, hfj1]
  have hkfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl : (A p n k : ℝ) * (k.factorial : ℝ) = (Nat.card T : ℝ) := by exact_mod_cast hT_left.symm
  have : (A p n k : ℝ) * (k.factorial : ℝ) =
      (n.factorial : ℝ) * ∑ a ∈ A_set, ∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ) := hl.trans hT_right
  calc (A p n k : ℝ) = ((A p n k : ℝ) * (k.factorial : ℝ)) / (k.factorial : ℝ) := by field_simp [hkfac_ne]
    _ = ((n.factorial : ℝ) * ∑ a ∈ A_set, ∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ)) / (k.factorial : ℝ) := by rw [this]
    _ = ((n.factorial : ℝ) / (k.factorial : ℝ)) * ∑ a ∈ A_set, ∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ) := by ring

private lemma A_pos (p n k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (hkn : k ≤ n) : 1 ≤ A p n k := by
  have hR : (0 : ℝ) < (A p n k : ℝ) := by
    rw [A_formula p n k hp hk hkn]
    refine mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_pos.mpr (Nat.factorial_pos k))) ?_
    let b := n / k
    let r := n % k
    let a₀ : Fin k → ℕ := fun i => if i.1 < r then b + 1 else b
    have hb_pos : 1 ≤ b := Nat.div_pos hkn hk
    have ha₀_mem : a₀ ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun i => by dsimp [a₀]; split_ifs <;> omega⟩
      have hr : r < k := Nat.mod_lt n hk
      have hcard : (Finset.univ.filter (fun i : Fin k => i.1 < r)).card = r := by
        calc (Finset.univ.filter (fun i : Fin k => i.1 < r)).card
            = (Finset.range r).card := by
              refine Finset.card_bij (fun i _ => i.1)
                (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) hr⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          _ = r := Finset.card_range r
      calc ∑ i : Fin k, (if i.1 < r then b + 1 else b)
          = ∑ i : Fin k, (b + if i.1 < r then 1 else 0) :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
        _ = k * b + r := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
              Finset.sum_boole, Nat.cast_id, hcard]
        _ = n := Nat.div_add_mod n k
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun a ha => Finset.prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ha₀_mem)
    refine Finset.prod_pos fun i _ => ?_
    have hai : 0 < a₀ i := by dsimp [a₀]; split_ifs <;> omega
    exact div_pos (Nat.cast_pos.mpr (B_pos p (a₀ i) hai)) (Nat.cast_pos.mpr hai)
  exact_mod_cast hR

/-! ### Section 4: `E(n, k)` closed form, uniqueness, and Lemmas `weaklem`, `strictlem`, `droplem`, `binomlem` -/

private lemma balanced_exists (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ a ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i),
      ∏ i : Fin k, a i = (n / k) ^ (k - n % k) * (n / k + 1) ^ (n % k) := by
  let b := n / k
  let r := n % k
  have hb : 1 ≤ b := Nat.div_pos hkn hk
  have hr : r < k := Nat.mod_lt n hk
  let a : Fin k → ℕ := fun i => if i.1 < r then b + 1 else b
  have hlt_card : (Finset.univ.filter (fun i : Fin k => i.1 < r)).card = r := by
    convert Finset.card_fin r using 1
    refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _)
      (fun i _ j _ h => Fin.ext (congr_arg (Fin.val : Fin r → ℕ) h))
      (fun j _ => ⟨⟨j.1, lt_trans j.2 hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
  have hge_card : (Finset.univ.filter (fun i : Fin k => ¬ i.1 < r)).card = k - r := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => i.1 < r)
    rw [hlt_card, Finset.card_fin] at this; omega
  refine ⟨a, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, fun i => by dsimp [a]; split_ifs <;> omega⟩
    calc ∑ i : Fin k, (if i.1 < r then b + 1 else b)
        = ∑ i : Fin k, (b + if i.1 < r then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
      _ = k * b + r := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            Finset.sum_boole, Nat.cast_id, hlt_card]
      _ = n := Nat.div_add_mod n k
  · calc ∏ i : Fin k, (if i.1 < r then b + 1 else b)
        = (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), (if i.1 < r then b + 1 else b)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r), (if i.1 < r then b + 1 else b)) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i.1 < r) _).symm
      _ = (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), (b + 1)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r), b) := by
          congr 1
          · exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
          · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
      _ = (b + 1) ^ r * b ^ (k - r) := by
          rw [Finset.prod_const, Finset.prod_const, hlt_card, hge_card]
      _ = b ^ (k - r) * (b + 1) ^ r := mul_comm _ _

private lemma E_nonempty (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)).Nonempty :=
  let ⟨a, ha, _⟩ := balanced_exists n k hk hkn
  ⟨a, ha⟩

private lemma E_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < E n k := by
  obtain ⟨a, ha, hprod⟩ := balanced_exists n k hk hkn
  have hb : 1 ≤ n / k := Nat.div_pos hkn hk
  have : 0 < (n / k) ^ (k - n % k) * (n / k + 1) ^ (n % k) := by positivity
  exact lt_of_lt_of_le (hprod ▸ this) (Finset.le_sup (f := fun a => ∏ i, a i) ha)

private lemma E_le_of_balanced {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : Fin k → ℕ) (ha : a ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i))
    (hmax : ∀ a' ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i),
      ∏ i, a' i ≤ ∏ i, a i) :
    (∀ i j : Fin k, a i ≤ a j + 1) ∧
    (Finset.univ.filter (fun i : Fin k => a i = n / k + 1)).card = n % k ∧
    (∀ i : Fin k, a i = n / k ∨ a i = n / k + 1) ∧
    ∏ i : Fin k, a i = (n / k) ^ (k - n % k) * (n / k + 1) ^ (n % k) := by
  have hsum : ∑ i : Fin k, a i = n := Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp ha).1
  have hpos : ∀ i, 1 ≤ a i := (Finset.mem_filter.mp ha).2
  have hbal : ∀ i j : Fin k, a i ≤ a j + 1 := by
    intro i j
    by_contra hlt
    push_neg at hlt
    have hij : i ≠ j := by intro heq; subst heq; omega
    let a' : Fin k → ℕ := fun t => if t = i then a i - 1 else if t = j then a j + 1 else a t
    have ha'_mem : a' ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ t, 1 ≤ a t) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun t => by dsimp [a']; split_ifs <;> have := hpos t <;> omega⟩
      have hsum' : ∑ t : Fin k, a' t = ∑ t : Fin k, a t := by
        have h1 : ∀ t : Fin k, a' t + (if t = i then 1 else 0) = a t + (if t = j then 1 else 0) := by
          intro t; dsimp [a']
          by_cases hti : t = i
          · subst hti; simp [hij]; omega
          · by_cases htj : t = j
            · subst htj; simp [hti]
            · simp [hti, htj]
        have := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl (fun t _ => h1 t)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        omega
      omega
    have hprod_lt : ∏ t : Fin k, a t < ∏ t : Fin k, a' t := by
      let rest : Finset (Fin k) := Finset.univ.erase i |>.erase j
      have hrest_pos : 0 < ∏ t ∈ rest, a t := Finset.prod_pos fun t _ => by have := hpos t; omega
      have hp1 : ∏ t : Fin k, a t = a i * (a j * ∏ t ∈ rest, a t) := by
        rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) a (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hp2 : ∏ t : Fin k, a' t = (a i - 1) * ((a j + 1) * ∏ t ∈ rest, a t) := by
        rw [← Finset.mul_prod_erase Finset.univ a' (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) a' (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hi' : a' i = a i - 1 := by simp [a']
        have hj' : a' j = a j + 1 := by simp [a', hij.symm]
        have hr' : ∏ t ∈ rest, a' t = ∏ t ∈ rest, a t :=
          Finset.prod_congr rfl fun t ht => by
            simp only [rest, Finset.mem_erase] at ht
            simp [a', ht.1, ht.2.1]
        rw [hi', hj', hr']
      rw [hp1, hp2, ← mul_assoc, ← mul_assoc]
      refine Nat.mul_lt_mul_of_pos_right ?_ hrest_pos
      have : a i = (a i - 1) + 1 := by omega
      nlinarith
    exact absurd (hmax a' ha'_mem) (not_le_of_gt hprod_lt)
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let m := Finset.univ.inf' Finset.univ_nonempty a
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  have hvals : ∀ i : Fin k, a i = m ∨ a i = m + 1 := fun i => by
    have h1 : m ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
    have h2 : a i ≤ m + 1 := by have : m = a i₀ := hi₀; rw [this]; exact hbal i i₀
    omega
  let S1 := Finset.univ.filter (fun i : Fin k => a i = m + 1)
  have hS1_lt : S1.card < k := by
    have hi₀_not : i₀ ∉ S1 := by simp [S1, hi₀, m]
    calc S1.card ≤ (Finset.univ.erase i₀).card := Finset.card_le_card fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hi₀_not (h ▸ hi), Finset.mem_univ i⟩
      _ = k - 1 := by simp [Finset.card_erase_of_mem]
      _ < k := by omega
  have hsum_eq : k * m + S1.card = n := by
    rw [← hsum]
    calc k * m + S1.card
        = ∑ i : Fin k, (m + if a i = m + 1 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
            Finset.sum_boole, Nat.cast_id]
      _ = ∑ i : Fin k, a i := Finset.sum_congr rfl fun i _ => by
          rcases hvals i with h | h <;> simp [h]
  have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hrm : n % k < k := Nat.mod_lt n hk
  have hmq : m = n / k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul_le : k * (m + 1) ≤ k * (n / k) := Nat.mul_le_mul_left k hlt
      have : k * (m + 1) = k * m + k := by ring
      omega
    · have hmul_le : k * (n / k + 1) ≤ k * m := Nat.mul_le_mul_left k hgt
      have : k * (n / k + 1) = k * (n / k) + k := by ring
      omega
  have hrc : S1.card = n % k := by
    rw [hmq] at hsum_eq; omega
  change ∀ i : Fin k, a i = m ∨ a i = m + 1 at hvals
  have hS1_eq : S1 = Finset.univ.filter (fun i : Fin k => a i = n / k + 1) := by
    ext i; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, hmq]
  rw [hmq] at hvals
  rw [hS1_eq] at hS1_lt hsum_eq hrc
  have hS0 : (Finset.univ.filter (fun i : Fin k => ¬ a i = n / k + 1)).card = k - n % k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => a i = n / k + 1)
    rw [hrc, Finset.card_fin] at this; omega
  refine ⟨hbal, hrc, hvals, ?_⟩
  calc ∏ i : Fin k, a i
      = ∏ i : Fin k, (if a i = n / k + 1 then n / k + 1 else n / k) :=
        Finset.prod_congr rfl fun i _ => by rcases hvals i with h | h <;> simp [h]
    _ = (∏ i ∈ Finset.univ.filter (fun i : Fin k => a i = n / k + 1), (if a i = n / k + 1 then n / k + 1 else n / k)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ a i = n / k + 1), (if a i = n / k + 1 then n / k + 1 else n / k)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => a i = n / k + 1) _).symm
    _ = (∏ _i ∈ Finset.univ.filter (fun i : Fin k => a i = n / k + 1), (n / k + 1)) *
        (∏ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ a i = n / k + 1), (n / k)) := by
        congr 1
        · exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
        · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
    _ = (n / k + 1) ^ (n % k) * (n / k) ^ (k - n % k) := by
        rw [Finset.prod_const, Finset.prod_const, hrc, hS0]
    _ = (n / k) ^ (k - n % k) * (n / k + 1) ^ (n % k) := mul_comm _ _

private lemma E_exists_max (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ a ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i),
      ∏ i : Fin k, a i = E n k := by
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup _ (E_nonempty n k hk hkn) (fun a => ∏ i, a i)
  exact ⟨a, ha, heq.symm⟩

private lemma E_formula (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    E n k = (n / k) ^ (k - n % k) * (n / k + 1) ^ (n % k) := by
  obtain ⟨a, ha, hprod⟩ := E_exists_max n k hk hkn
  rw [← hprod]
  exact (E_le_of_balanced hk hkn a ha (fun a' ha' => by
    rw [hprod]; exact Finset.le_sup (f := fun a => ∏ i, a i) ha')).2.2.2

private lemma E_maximizers_card (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (((Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)).filter
      (fun a => ∏ i : Fin k, a i = E n k)).card = k.choose (n % k) := by
  have hr : n % k < k := Nat.mod_lt n hk
  let b := n / k
  let r := n % k
  have hpow_card : k.choose r = ((Finset.univ : Finset (Fin k)).powersetCard r).card := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [hpow_card]
  refine Finset.card_bij (fun a _ => Finset.univ.filter (fun i : Fin k => a i = b + 1)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha_mem, hprod⟩ := Finset.mem_filter.mp ha
    have hmax : ∀ a' ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i),
        ∏ i, a' i ≤ ∏ i, a i := fun a' ha' => by
      rw [hprod]; exact Finset.le_sup (f := fun a => ∏ i, a i) ha'
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (E_le_of_balanced hk hkn a ha_mem hmax).2.1⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨h1, hp1⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨h2, hp2⟩ := Finset.mem_filter.mp ha₂
    have hv1 := (E_le_of_balanced hk hkn a₁ h1 (fun a' ha' => hp1 ▸ Finset.le_sup ha')).2.2.1
    have hv2 := (E_le_of_balanced hk hkn a₂ h2 (fun a' ha' => hp2 ▸ Finset.le_sup ha')).2.2.1
    ext i
    have hi : (a₁ i = b + 1) ↔ (a₂ i = b + 1) := by
      have := Finset.ext_iff.mp heq i
      simpa using this
    rcases hv1 i with h | h <;> rcases hv2 i with h' | h'
    · rw [h, h']
    · exact absurd (hi.mpr h') (by rw [h]; omega)
    · exact absurd (hi.mp h) (by rw [h']; omega)
    · rw [h, h']
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    let a : Fin k → ℕ := fun i => if i ∈ S then b + 1 else b
    have hb : 1 ≤ b := Nat.div_pos hkn hk
    have ha_mem : a ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun i => by dsimp [a]; split_ifs <;> omega⟩
      calc ∑ i : Fin k, (if i ∈ S then b + 1 else b)
          = ∑ i : Fin k, (b + if i ∈ S then 1 else 0) :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
        _ = k * b + S.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
              Finset.sum_boole, Nat.cast_id]
            congr 2; ext i; simp
        _ = k * b + r := by rw [hS.2]
        _ = n := Nat.div_add_mod n k
    have hprod : ∏ i : Fin k, a i = E n k := by
      rw [E_formula n k hk hkn]
      have hSc : (Finset.univ.filter (fun i : Fin k => i ∉ S)).card = k - r := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun i => i ∈ S)
        have hfS : Finset.univ.filter (fun i : Fin k => i ∈ S) = S := by ext i; simp
        rw [hfS, hS.2, Finset.card_fin] at this; omega
      calc ∏ i : Fin k, (if i ∈ S then b + 1 else b)
          = (∏ i ∈ Finset.univ.filter (fun i : Fin k => i ∈ S), (if i ∈ S then b + 1 else b)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ S), (if i ∈ S then b + 1 else b)) :=
            (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i ∈ S) _).symm
        _ = (∏ _i ∈ Finset.univ.filter (fun i : Fin k => i ∈ S), (b + 1)) *
            (∏ _i ∈ Finset.univ.filter (fun i : Fin k => i ∉ S), b) := by
            congr 1
            · exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
            · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
        _ = (b + 1) ^ r * b ^ (k - r) := by
            have hfS : Finset.univ.filter (fun i : Fin k => i ∈ S) = S := by ext i; simp
            rw [hfS, Finset.prod_const, Finset.prod_const, hS.2, hSc]
        _ = b ^ (k - r) * (b + 1) ^ r := mul_comm _ _
    refine ⟨a, Finset.mem_filter.mpr ⟨ha_mem, hprod⟩, ?_⟩
    ext i; simp [a]

private lemma weaklem (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    E n k * E (n + 1) (k - 1) ≤ E (n + 1) k * E n (k - 1) := by
  obtain ⟨a, ha, hap⟩ := E_exists_max n k (by omega) hkn
  obtain ⟨b, hb, hbp⟩ := E_exists_max (n + 1) (k - 1) (by omega) (by omega)
  have hsum_a : ∑ i : Fin k, a i = n := Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp ha).1
  have hpos_a : ∀ i, 1 ≤ a i := (Finset.mem_filter.mp ha).2
  have hsum_b : ∑ j : Fin (k - 1), b j = n + 1 := Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hb).1
  have hpos_b : ∀ j, 1 ≤ b j := (Finset.mem_filter.mp hb).2
  have hex : ∃ (i : Fin k) (j : Fin (k - 1)), a i + 1 ≤ b j := by
    by_contra h
    push_neg at h
    have hge : ∀ i : Fin k, ∀ j : Fin (k - 1), b j ≤ a i := fun i j => by have := h i j; omega
    haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    haveI : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
    have hsum_ge : (k - 1) * a i₀ ≥ n + 1 := by
      have : ∀ j : Fin (k - 1), b j ≤ a i₀ := fun j => hge i₀ j
      calc n + 1 = ∑ j : Fin (k - 1), b j := hsum_b.symm
        _ ≤ ∑ _j : Fin (k - 1), a i₀ := Finset.sum_le_sum fun j _ => this j
        _ = (k - 1) * a i₀ := by simp
    have hsum_a_ge : k * a i₀ ≤ n := by
      calc k * a i₀ = ∑ _i : Fin k, a i₀ := by simp
        _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ => hi₀ ▸ Finset.inf'_le a (Finset.mem_univ i)
        _ = n := hsum_a
    have : 1 ≤ a i₀ := hpos_a i₀
    have hk_eq : k * a i₀ = (k - 1) * a i₀ + a i₀ := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]; ring
    omega
  obtain ⟨i, j, hij⟩ := hex
  let a' : Fin k → ℕ := Function.update a i (a i + 1)
  let b' : Fin (k - 1) → ℕ := Function.update b j (b j - 1)
  have ha'_mem : a' ∈ (Finset.Nat.antidiagonalTuple k (n + 1)).filter (fun x => ∀ t, 1 ≤ x t) := by
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, fun t => by
      by_cases ht : t = i <;> simp [a', ht]; exact hpos_a t⟩
    change ∑ t : Fin k, Function.update a i (a i + 1) t = n + 1
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    omega
  have hb'_mem : b' ∈ (Finset.Nat.antidiagonalTuple (k - 1) n).filter (fun x => ∀ t, 1 ≤ x t) := by
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, fun t => by
      by_cases ht : t = j
      · subst ht; simp [b']; have := hpos_a i; omega
      · simp [b', ht]; exact hpos_b t⟩
    change ∑ t : Fin (k - 1), Function.update b j (b j - 1) t = n
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
    have := Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)
    have hbj : 1 ≤ b j := hpos_b j
    omega
  have hle1 : ∏ t, a' t ≤ E (n + 1) k := Finset.le_sup (f := fun x => ∏ t, x t) ha'_mem
  have hle2 : ∏ t, b' t ≤ E n (k - 1) := Finset.le_sup (f := fun x => ∏ t, x t) hb'_mem
  rw [← hap, ← hbp]
  have hp1 : ∏ t, a t = a i * ∏ t ∈ Finset.univ.erase i, a t :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
  have hp2 : ∏ t, b t = b j * ∏ t ∈ Finset.univ.erase j, b t :=
    (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
  have hp1' : ∏ t, a' t = (a i + 1) * ∏ t ∈ Finset.univ.erase i, a t := by
    rw [← Finset.mul_prod_erase Finset.univ a' (Finset.mem_univ i)]
    change Function.update a i (a i + 1) i * _ = _
    rw [Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
  have hp2' : ∏ t, b' t = (b j - 1) * ∏ t ∈ Finset.univ.erase j, b t := by
    rw [← Finset.mul_prod_erase Finset.univ b' (Finset.mem_univ j)]
    change Function.update b j (b j - 1) j * _ = _
    rw [Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
  have hkey : a i * b j ≤ (a i + 1) * (b j - 1) := by
    have : b j = (b j - 1) + 1 := by omega
    nlinarith
  calc (∏ t, a t) * (∏ t, b t)
      = (a i * b j) * ((∏ t ∈ Finset.univ.erase i, a t) * (∏ t ∈ Finset.univ.erase j, b t)) := by
          rw [hp1, hp2]; ring
    _ ≤ ((a i + 1) * (b j - 1)) * ((∏ t ∈ Finset.univ.erase i, a t) * (∏ t ∈ Finset.univ.erase j, b t)) :=
          Nat.mul_le_mul_right _ hkey
    _ = (∏ t, a' t) * (∏ t, b' t) := by rw [hp1', hp2']; ring
    _ ≤ E (n + 1) k * E n (k - 1) := Nat.mul_le_mul hle1 hle2

private lemma strictlem (k n : ℕ) (hk : 2 ≤ k) (hn : k ^ 2 - 2 * k + 1 ≤ n) :
    E n k * E (n + 1) (k - 1) < E (n + 1) k * E n (k - 1) := by
  by_cases hkn : k ≤ n
  · obtain ⟨a, ha, hap⟩ := E_exists_max n k (by omega) hkn
    obtain ⟨b, hb, hbp⟩ := E_exists_max (n + 1) (k - 1) (by omega) (by omega)
    have hsum_a : ∑ i : Fin k, a i = n := Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp ha).1
    have hpos_a : ∀ i, 1 ≤ a i := (Finset.mem_filter.mp ha).2
    have hsum_b : ∑ j : Fin (k - 1), b j = n + 1 := Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hb).1
    have hpos_b : ∀ j, 1 ≤ b j := (Finset.mem_filter.mp hb).2
    have hex : ∃ (i : Fin k) (j : Fin (k - 1)), a i + 2 ≤ b j := by
      by_contra h
      push_neg at h
      have hge : ∀ i : Fin k, ∀ j : Fin (k - 1), b j ≤ a i + 1 := fun i j => by have := h i j; omega
      haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      haveI : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
      have hb_le : b j₀ ≤ a i₀ + 1 := hge i₀ j₀
      have h1 : k * a i₀ ≤ n := by
        calc k * a i₀ = ∑ _i : Fin k, a i₀ := by simp
          _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ => hi₀ ▸ Finset.inf'_le a (Finset.mem_univ i)
          _ = n := hsum_a
      have h2 : n + 1 ≤ (k - 1) * b j₀ := by
        calc n + 1 = ∑ j : Fin (k - 1), b j := hsum_b.symm
          _ ≤ ∑ _j : Fin (k - 1), b j₀ := Finset.sum_le_sum fun j _ => hj₀ ▸ Finset.le_sup' b (Finset.mem_univ j)
          _ = (k - 1) * b j₀ := by simp
      have hsub : 2 * k ≤ k ^ 2 := by nlinarith
      have hk_int : (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1 ≤ (n : ℤ) := by
        have hn' : k ^ 2 - 2 * k + 1 ≤ n := hn
        have : k ^ 2 + 1 ≤ n + 2 * k := by omega
        have : (k : ℤ) ^ 2 + 1 ≤ (n : ℤ) + 2 * (k : ℤ) := by exact_mod_cast this
        linarith
      have h1Z : (k : ℤ) * (a i₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
      have h2Z : (n : ℤ) + 1 ≤ ((k : ℤ) - 1) * (b j₀ : ℤ) := by
        have : n + 1 ≤ (k - 1) * b j₀ := h2
        have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have : (n : ℤ) + 1 ≤ ((k - 1 : ℕ) : ℤ) * (b j₀ : ℤ) := by exact_mod_cast this
        rwa [hcast] at this
      have hbZ : (b j₀ : ℤ) ≤ (a i₀ : ℤ) + 1 := by exact_mod_cast hb_le
      nlinarith
    obtain ⟨i, j, hij⟩ := hex
    let a' : Fin k → ℕ := Function.update a i (a i + 1)
    let b' : Fin (k - 1) → ℕ := Function.update b j (b j - 1)
    have ha'_mem : a' ∈ (Finset.Nat.antidiagonalTuple k (n + 1)).filter (fun x => ∀ t, 1 ≤ x t) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun t => by by_cases ht : t = i <;> simp [a', ht]; exact hpos_a t⟩
      change ∑ t : Fin k, Function.update a i (a i + 1) t = n + 1
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
      omega
    have hb'_mem : b' ∈ (Finset.Nat.antidiagonalTuple (k - 1) n).filter (fun x => ∀ t, 1 ≤ x t) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun t => by
        by_cases ht : t = j
        · subst ht; simp [b']; omega
        · simp [b', ht]; exact hpos_b t⟩
      change ∑ t : Fin (k - 1), Function.update b j (b j - 1) t = n
      rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      have := Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)
      omega
    have hle1 : ∏ t, a' t ≤ E (n + 1) k := Finset.le_sup (f := fun x => ∏ t, x t) ha'_mem
    have hle2 : ∏ t, b' t ≤ E n (k - 1) := Finset.le_sup (f := fun x => ∏ t, x t) hb'_mem
    rw [← hap, ← hbp]
    have hp1 : ∏ t, a t = a i * ∏ t ∈ Finset.univ.erase i, a t :=
      (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
    have hp2 : ∏ t, b t = b j * ∏ t ∈ Finset.univ.erase j, b t :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
    have hp1' : ∏ t, a' t = (a i + 1) * ∏ t ∈ Finset.univ.erase i, a t := by
      rw [← Finset.mul_prod_erase Finset.univ a' (Finset.mem_univ i)]
      change Function.update a i (a i + 1) i * _ = _
      rw [Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
    have hp2' : ∏ t, b' t = (b j - 1) * ∏ t ∈ Finset.univ.erase j, b t := by
      rw [← Finset.mul_prod_erase Finset.univ b' (Finset.mem_univ j)]
      change Function.update b j (b j - 1) j * _ = _
      rw [Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
    have hrest_pos : 0 < (∏ t ∈ Finset.univ.erase i, a t) * (∏ t ∈ Finset.univ.erase j, b t) :=
      mul_pos (Finset.prod_pos fun t _ => hpos_a t) (Finset.prod_pos fun t _ => hpos_b t)
    have hkey : a i * b j < (a i + 1) * (b j - 1) := by
      have : b j = (b j - 1) + 1 := by omega
      nlinarith
    calc (∏ t, a t) * (∏ t, b t)
        = (a i * b j) * ((∏ t ∈ Finset.univ.erase i, a t) * (∏ t ∈ Finset.univ.erase j, b t)) := by
            rw [hp1, hp2]; ring
      _ < ((a i + 1) * (b j - 1)) * ((∏ t ∈ Finset.univ.erase i, a t) * (∏ t ∈ Finset.univ.erase j, b t)) :=
            Nat.mul_lt_mul_of_pos_right hkey hrest_pos
      _ = (∏ t, a' t) * (∏ t, b' t) := by rw [hp1', hp2']; ring
      _ ≤ E (n + 1) k * E n (k - 1) := Nat.mul_le_mul hle1 hle2
  · have hk_sub : 2 * k ≤ k ^ 2 := by nlinarith
    have hk2 : k = 2 := by
      by_contra hne; have : 3 ≤ k := by omega
      have : k ^ 2 - 2 * k + 1 ≥ k := by zify [hk_sub]; nlinarith
      omega
    have hn1 : n = 1 := by subst hk2; omega
    subst hk2; subst hn1
    have h0 : E 1 2 = 0 := by
      unfold E
      have hempty : (Finset.Nat.antidiagonalTuple 2 1).filter (fun a => ∀ i, 1 ≤ a i) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Finset.notMem_empty, iff_false]
        rintro ⟨hs, hpos⟩
        have h1 : 1 ≤ a 0 := hpos 0
        have h2 : 1 ≤ a 1 := hpos 1
        rw [Fin.sum_univ_two] at hs; omega
      rw [hempty, Finset.sup_empty]; rfl
    rw [h0, zero_mul]
    exact mul_pos (E_pos 2 2 (by omega) (by omega)) (E_pos 1 1 (by omega) (by omega))

private lemma weaklem_chain (k : ℕ) (hk : 2 ≤ k) :
    ∀ {m n : ℕ}, k ≤ m → m ≤ n → E m k * E n (k - 1) ≤ E n k * E m (k - 1) := by
  intro m n hm hmn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · have hmn' : m ≤ n := by omega
      have h1 := ih hmn'
      have h2 := weaklem n k hk (by omega)
      have hpos : 0 < E n k * E n (k - 1) :=
        mul_pos (E_pos n k (by omega) (by omega)) (E_pos n (k - 1) (by omega) (by omega))
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      calc (E n k * E n (k - 1)) * (E m k * E (n + 1) (k - 1))
          = (E m k * E n (k - 1)) * (E n k * E (n + 1) (k - 1)) := by ring
        _ ≤ (E n k * E m (k - 1)) * (E (n + 1) k * E n (k - 1)) := Nat.mul_le_mul h1 h2
        _ = (E n k * E n (k - 1)) * (E (n + 1) k * E m (k - 1)) := by ring

private lemma Ethm_core (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    E n (k - 1) * E n (k + 1) ≤ E n k ^ 2 ∧
    (k ^ 2 - 2 * k + 2 ≤ n → E n (k - 1) * E n (k + 1) < E n k ^ 2) := by
  obtain ⟨b, hb, hbp⟩ := E_exists_max n (k + 1) (by omega) (by omega)
  have hsum_b : ∑ i : Fin (k + 1), b i = n := Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hb).1
  have hpos_b : ∀ i, 1 ≤ b i := (Finset.mem_filter.mp hb).2
  let b0 : Fin k → ℕ := fun i => b i.castSucc
  let m := ∑ i : Fin k, b0 i
  have hm_eq : m + b (Fin.last k) = n := by
    rw [← hsum_b, Fin.sum_univ_castSucc]
  have hm_ge : k ≤ m := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, b0 i := Finset.sum_le_sum fun i _ => hpos_b i.castSucc
  have hm_lt : m ≤ n - 1 := by have := hpos_b (Fin.last k); omega
  have hb0_prod : ∏ i : Fin k, b0 i = E m k := by
    have hb0_mem : b0 ∈ (Finset.Nat.antidiagonalTuple k m).filter (fun x => ∀ i, 1 ≤ x i) :=
      Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr rfl, fun i => hpos_b i.castSucc⟩
    apply le_antisymm (Finset.le_sup (f := fun x => ∏ i, x i) hb0_mem)
    obtain ⟨c, hc, hcp⟩ := E_exists_max m k (by omega) hm_ge
    let c' : Fin (k + 1) → ℕ := Fin.snoc c (b (Fin.last k))
    have hc'_mem : c' ∈ (Finset.Nat.antidiagonalTuple (k + 1) n).filter (fun x => ∀ i, 1 ≤ x i) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun i => Fin.lastCases (by simp [c']; exact hpos_b _)
        (fun j => by simp [c']; exact (Finset.mem_filter.mp hc).2 j) i⟩
      rw [Fin.sum_univ_castSucc]
      simp only [c', Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hc).1, hm_eq]
    have hle : ∏ i, c' i ≤ E n (k + 1) := Finset.le_sup (f := fun x => ∏ i, x i) hc'_mem
    rw [← hbp, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at hle
    simp only [c', Fin.snoc_castSucc, Fin.snoc_last, hcp] at hle
    exact Nat.le_of_mul_le_mul_right hle (hpos_b (Fin.last k))
  have hstep : E m k * E n (k - 1) ≤ E n k * E m (k - 1) →
      E n (k - 1) * E n (k + 1) ≤ E n k ^ 2 := by
    intro hch
    obtain ⟨d, hd, hdp⟩ := E_exists_max m (k - 1) (by omega) (by omega)
    let d' : Fin k → ℕ := fun i => Fin.snoc (α := fun _ => ℕ) d (b (Fin.last k)) (i.cast (by omega))
    have hd'_mem : d' ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun x => ∀ i, 1 ≤ x i) := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
      refine ⟨?_, fun i => by
        dsimp only [d']
        refine Fin.lastCases (by simp; exact hpos_b _)
          (fun j => by simp; exact (Finset.mem_filter.mp hd).2 j) (i.cast (by omega))⟩
      rw [show (∑ i : Fin k, d' i) = ∑ i : Fin (k - 1 + 1),
          Fin.snoc (α := fun _ => ℕ) d (b (Fin.last k)) i from
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl),
        Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hd).1, hm_eq]
    have hle_d : E m (k - 1) * b (Fin.last k) ≤ E n k := by
      have hsup := Finset.le_sup (f := fun x => ∏ i, x i) hd'_mem
      have hpd : ∏ i : Fin k, d' i = E m (k - 1) * b (Fin.last k) := by
        rw [show (∏ i : Fin k, d' i) = ∏ i : Fin (k - 1 + 1),
            Fin.snoc (α := fun _ => ℕ) d (b (Fin.last k)) i from
          Fintype.prod_equiv (finCongr (by omega)) _ _ (fun _ => rfl),
          Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hdp]
      rwa [hpd] at hsup
    have hbp_eq : E n (k + 1) = E m k * b (Fin.last k) := by
      rw [← hbp, Fin.prod_univ_castSucc, hb0_prod]
    calc E n (k - 1) * E n (k + 1)
        = (E m k * E n (k - 1)) * b (Fin.last k) := by rw [hbp_eq]; ring
      _ ≤ (E n k * E m (k - 1)) * b (Fin.last k) := Nat.mul_le_mul_right _ hch
      _ = E n k * (E m (k - 1) * b (Fin.last k)) := by ring
      _ ≤ E n k * E n k := Nat.mul_le_mul_left _ hle_d
      _ = E n k ^ 2 := by ring
  refine ⟨hstep (weaklem_chain k hk hm_ge (by omega)), fun hns => ?_⟩
  have h1 : E m k * E (n - 1) (k - 1) ≤ E (n - 1) k * E m (k - 1) :=
    weaklem_chain k hk hm_ge hm_lt
  have h2 : E (n - 1) k * E n (k - 1) < E n k * E (n - 1) (k - 1) := by
    have := strictlem k (n - 1) hk (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  have hch : E m k * E n (k - 1) < E n k * E m (k - 1) := by
    have hpos : 0 < E (n - 1) k * E (n - 1) (k - 1) :=
      mul_pos (E_pos (n - 1) k (by omega) (by omega)) (E_pos (n - 1) (k - 1) (by omega) (by omega))
    refine Nat.lt_of_mul_lt_mul_left (a := E (n - 1) k * E (n - 1) (k - 1)) ?_
    calc (E (n - 1) k * E (n - 1) (k - 1)) * (E m k * E n (k - 1))
        = (E m k * E (n - 1) (k - 1)) * (E (n - 1) k * E n (k - 1)) := by ring
      _ < (E (n - 1) k * E m (k - 1)) * (E n k * E (n - 1) (k - 1)) :=
          Nat.mul_lt_mul_of_le_of_lt h1 h2 (mul_pos (E_pos (n - 1) k (by omega) (by omega))
            (E_pos m (k - 1) (by omega) (by omega)))
      _ = (E (n - 1) k * E (n - 1) (k - 1)) * (E n k * E m (k - 1)) := by ring
  obtain ⟨d, hd, hdp⟩ := E_exists_max m (k - 1) (by omega) (by omega)
  let d' : Fin k → ℕ := fun i => Fin.snoc (α := fun _ => ℕ) d (b (Fin.last k)) (i.cast (by omega))
  have hd'_mem : d' ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun x => ∀ i, 1 ≤ x i) := by
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, fun i => by
      dsimp only [d']
      refine Fin.lastCases (by simp; exact hpos_b _)
        (fun j => by simp; exact (Finset.mem_filter.mp hd).2 j) (i.cast (by omega))⟩
    rw [show (∑ i : Fin k, d' i) = ∑ i : Fin (k - 1 + 1),
        Fin.snoc (α := fun _ => ℕ) d (b (Fin.last k)) i from
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl),
      Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hd).1, hm_eq]
  have hle_d : E m (k - 1) * b (Fin.last k) ≤ E n k := by
    have hsup := Finset.le_sup (f := fun x => ∏ i, x i) hd'_mem
    have hpd : ∏ i : Fin k, d' i = E m (k - 1) * b (Fin.last k) := by
      rw [show (∏ i : Fin k, d' i) = ∏ i : Fin (k - 1 + 1),
          Fin.snoc (α := fun _ => ℕ) d (b (Fin.last k)) i from
        Fintype.prod_equiv (finCongr (by omega)) _ _ (fun _ => rfl),
        Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hdp]
    rwa [hpd] at hsup
  have hbp_eq : E n (k + 1) = E m k * b (Fin.last k) := by
    rw [← hbp, Fin.prod_univ_castSucc, hb0_prod]
  calc E n (k - 1) * E n (k + 1)
      = (E m k * E n (k - 1)) * b (Fin.last k) := by rw [hbp_eq]; ring
    _ < (E n k * E m (k - 1)) * b (Fin.last k) := Nat.mul_lt_mul_of_pos_right hch (hpos_b (Fin.last k))
    _ = E n k * (E m (k - 1) * b (Fin.last k)) := by ring
    _ ≤ E n k * E n k := Nat.mul_le_mul_left _ hle_d
    _ = E n k ^ 2 := by ring

private lemma droplem (n k : ℕ) (hk : 2 ≤ k) (h : n ≤ k ^ 2 - k) :
    n / (k - 1) - n / k ≤ 1 ∧ n / k - n / (k + 1) ≤ 1 := by
  have hdiv_step : ∀ m : ℕ, 1 ≤ m → n ≤ m * (m + 1) → n / m - n / (m + 1) ≤ 1 := by
    intro m hm hnm
    have hq1 : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hq2 : n < (m + 1) * (n / (m + 1) + 1) := by
      have := Nat.div_add_mod n (m + 1)
      have := Nat.mod_lt n (show 0 < m + 1 by omega)
      nlinarith
    by_contra hgt
    have : n / (m + 1) + 2 ≤ n / m := by omega
    nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (k - 1) * (k - 1 + 1) = k ^ 2 - k := by
      have : k - 1 + 1 = k := by omega
      rw [this]; zify [show k ≤ k ^ 2 by nlinarith, show 1 ≤ k by omega]; ring
    have := hdiv_step (k - 1) (by omega) (by rw [h1]; exact h)
    rwa [show k - 1 + 1 = k by omega] at this
  · refine hdiv_step k (by omega) (le_trans h ?_)
    have : k ^ 2 - k ≤ k ^ 2 := Nat.sub_le _ _
    nlinarith

private lemma binomlem (a b c d : ℕ) (hsum : a + b = c + d) (hmin : min c d ≤ min a b) :
    a.factorial * b.factorial ≤ c.factorial * d.factorial := by
  have hswap : ∀ x y : ℕ, x ≤ y → ∀ z w : ℕ, z ≤ w → x + y = z + w → z ≤ x →
      x.factorial * y.factorial ≤ z.factorial * w.factorial := by
    intro x y hxy z w hzw hs hzx
    have hstep : ∀ t : ℕ, t + 1 ≤ (x + y) / 2 →
        (t + 1).factorial * (x + y - (t + 1)).factorial ≤ t.factorial * (x + y - t).factorial := by
      intro t ht
      have h1 : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
      have h2 : (x + y - t).factorial = (x + y - t) * (x + y - (t + 1)).factorial := by
        have : x + y - t = (x + y - (t + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
      rw [h1, h2]
      calc (t + 1) * t.factorial * (x + y - (t + 1)).factorial
          = (t + 1) * (t.factorial * (x + y - (t + 1)).factorial) := by ring
        _ ≤ (x + y - t) * (t.factorial * (x + y - (t + 1)).factorial) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = t.factorial * ((x + y - t) * (x + y - (t + 1)).factorial) := by ring
    have hchain : ∀ k : ℕ, z + k ≤ x →
        (z + k).factorial * (x + y - (z + k)).factorial ≤ z.factorial * (x + y - z).factorial := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hstep (z + k) (by omega)
        have h2 := ih (by omega)
        exact le_trans (by rw [show z + (k + 1) = z + k + 1 by omega]; exact h1) h2
    have := hchain (x - z) (by omega)
    rw [show z + (x - z) = x by omega, show x + y - x = y by omega, show x + y - z = w by omega] at this
    exact this
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact hswap a b hab c d hcd hsum (by simp [min_eq_left hab, min_eq_left hcd] at hmin; exact hmin)
  · rw [mul_comm c.factorial d.factorial]
    exact hswap a b hab d c hdc (by omega) (by simp [min_eq_left hab, min_eq_right hdc] at hmin; exact hmin)
  · rw [mul_comm a.factorial b.factorial]
    exact hswap b a hba c d hcd (by omega) (by simp [min_eq_right hba, min_eq_left hcd] at hmin; exact hmin)
  · rw [mul_comm a.factorial b.factorial, mul_comm c.factorial d.factorial]
    exact hswap b a hba d c hdc (by omega) (by simp [min_eq_right hba, min_eq_right hdc] at hmin; exact hmin)

/-! ### Section 5: Asymptotics `H(n)`, `F(n, k)`, and Theorem 1.2 (`asympthm`) -/

private lemma H_pos (n : ℕ) (hn : 1 ≤ n) : 0 < H n := by
  unfold H
  refine Finset.prod_pos fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.one_lt
  refine div_pos (div_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)) ?_
  refine Finset.prod_pos fun j _ => ?_
  have : (1 : ℝ) < (q : ℝ) ^ (j + 1) := one_lt_pow₀ hqR (Nat.succ_ne_zero j)
  linarith

private lemma F_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < F n k := by
  unfold F
  have hb : 1 ≤ n / k := Nat.div_pos hkn hk
  refine mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
    (pow_pos (H_pos (n / k) hb) _)) (pow_pos (H_pos (n / k + 1) (by omega)) _)

private lemma sum_range_eq_choose_two (m : ℕ) : ∑ j ∈ Finset.range m, j = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma B_prime_pow_tendsto (q m : ℕ) (hq : q.Prime) :
    Filter.Tendsto (fun p : ℕ => (B p (q ^ m) : ℝ) / ((q ^ m : ℕ) : ℝ) ^ (p + 1))
      Filter.atTop
      (nhds (((q : ℝ) ^ (m.choose 2) / (q : ℝ) ^ m) /
        ∏ j ∈ Finset.range m, ((q : ℝ) ^ (j + 1) - 1))) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hden_pos : (0 : ℝ) < ∏ j ∈ Finset.range m, ((q : ℝ) ^ (j + 1) - 1) :=
    Finset.prod_pos fun j _ => sub_pos.mpr (one_lt_pow₀ hqR (Nat.succ_ne_zero j))
  have hlim_prod : Filter.Tendsto
      (fun p : ℕ => ∏ j ∈ Finset.range m, ((q : ℝ) ^ j - ((q : ℝ)⁻¹) ^ p))
      Filter.atTop (nhds (∏ j ∈ Finset.range m, (q : ℝ) ^ j)) := by
    refine tendsto_finset_prod (Finset.range m) fun j _ => ?_
    have h0 : Filter.Tendsto (fun p : ℕ => ((q : ℝ)⁻¹) ^ p) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hqR)
    simpa using tendsto_const_nhds.sub h0
  have hprod_eq : (∏ j ∈ Finset.range m, (q : ℝ) ^ j) = (q : ℝ) ^ (m.choose 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_range_eq_choose_two]
  rw [hprod_eq] at hlim_prod
  have hmain := (hlim_prod.div_const ((q : ℝ) ^ m)).div_const (∏ j ∈ Finset.range m, ((q : ℝ) ^ (j + 1) - 1))
  refine hmain.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
  have hBf := B_prime_pow p q m hp hq
  have hBfR : (B p (q ^ m) : ℝ) * (∏ j ∈ Finset.range m, ((q : ℝ) ^ (j + 1) - 1)) =
      ∏ j ∈ Finset.range m, ((q : ℝ) ^ (p + j) - 1) := by
    have hsub : ∀ a : ℕ, ((q ^ a - 1 : ℕ) : ℝ) = (q : ℝ) ^ a - 1 := fun a => by
      rw [Nat.cast_sub (Nat.one_le_pow a q hq.pos)]; simp
    have hcastR := congr_arg (Nat.cast : ℕ → ℝ) hBf
    simp only [Nat.cast_mul, Nat.cast_prod, hsub] at hcastR
    exact hcastR
  have hqp_ne : (q : ℝ) ^ p ≠ 0 := pow_ne_zero p (by linarith)
  have hqm_ne : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m (by linarith)
  have hdiv_prod : (∏ j ∈ Finset.range m, ((q : ℝ) ^ (p + j) - 1)) / ((q : ℝ) ^ m) ^ p =
      ∏ j ∈ Finset.range m, ((q : ℝ) ^ j - ((q : ℝ)⁻¹) ^ p) := by
    have : ((q : ℝ) ^ m) ^ p = ∏ _j ∈ Finset.range m, (q : ℝ) ^ p := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm]
    rw [this, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sub_div, pow_add, mul_div_cancel_left₀ _ hqp_ne, one_div, inv_pow]
  rw [← hdiv_prod]
  change (∏ j ∈ Finset.range m, ((q : ℝ) ^ (p + j) - 1)) / ((q : ℝ) ^ m) ^ p / (q : ℝ) ^ m /
      (∏ j ∈ Finset.range m, ((q : ℝ) ^ (j + 1) - 1)) =
    (B p (q ^ m) : ℝ) / ((q ^ m : ℕ) : ℝ) ^ (p + 1)
  have hqm_cast : ((q ^ m : ℕ) : ℝ) ^ (p + 1) = ((q : ℝ) ^ m) ^ p * (q : ℝ) ^ m := by
    push_cast; rw [pow_succ]
  rw [hqm_cast]
  field_simp [hden_pos.ne', hqm_ne, pow_ne_zero p hqm_ne]
  linarith [hBfR]

private lemma B_div_tendsto (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto (fun p : ℕ => (B p n : ℝ) / ((n : ℝ) * (n : ℝ) ^ p))
      Filter.atTop (nhds (H n)) := by
  have hB_prod : ∀ p : ℕ, 1 ≤ p →
      B p n = ∏ q ∈ n.primeFactors, B p (q ^ n.factorization q) := by
    intro p hp
    have hfn : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)).symm
    conv_lhs => rw [hfn]
    have hgen : ∀ S : Finset ℕ,
        (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → Nat.Coprime (q ^ n.factorization q) (q' ^ n.factorization q')) →
        (∀ q ∈ S, 1 ≤ q ^ n.factorization q) →
        B p (∏ q ∈ S, q ^ n.factorization q) = ∏ q ∈ S, B p (q ^ n.factorization q) := by
      intro S
      induction S using Finset.induction with
      | empty => intro _ _; simp [B_one]
      | @insert q S hqS ih =>
        intro hcop_all hpos_all
        rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
        have hcop : Nat.Coprime (q ^ n.factorization q) (∏ q' ∈ S, q' ^ n.factorization q') :=
          Nat.Coprime.prod_right fun q' hq' =>
            hcop_all q (Finset.mem_insert_self q S) q' (Finset.mem_insert_of_mem hq')
              (fun h => hqS (h ▸ hq'))
        have hp1 : 1 ≤ q ^ n.factorization q := hpos_all q (Finset.mem_insert_self q S)
        have hp2 : 1 ≤ ∏ q' ∈ S, q' ^ n.factorization q' :=
          Finset.one_le_prod' fun q' hq' => hpos_all q' (Finset.mem_insert_of_mem hq')
        rw [B_coprime_mul p _ _ hp hp1 hp2 hcop,
          ih (fun a ha b hb hne => hcop_all a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hne)
             (fun a ha => hpos_all a (Finset.mem_insert_of_mem ha))]
    exact hgen n.primeFactors
      (fun q hq q' hq' hne => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hq')).mpr hne).pow _ _)
      (fun q hq => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos)
  have hfn_R : (n : ℝ) = ∏ q ∈ n.primeFactors, ((q ^ n.factorization q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)).symm
  have hlim : Filter.Tendsto
      (fun p : ℕ => ∏ q ∈ n.primeFactors,
        (B p (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ) ^ (p + 1))
      Filter.atTop (nhds (H n)) := by
    unfold H
    exact tendsto_finset_prod n.primeFactors fun q hq =>
      B_prime_pow_tendsto q (n.factorization q) (Nat.prime_of_mem_primeFactors hq)
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
  dsimp only
  rw [Finset.prod_div_distrib, hB_prod p hp, Nat.cast_prod]
  congr 1
  rw [show (n : ℝ) * (n : ℝ) ^ p = (n : ℝ) ^ (p + 1) by rw [pow_succ'], hfn_R,
    Finset.prod_pow]

private lemma asympthm (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < F n k ∧
    Filter.Tendsto (fun p : ℕ => (A p n k : ℝ) / (F n k * (E n k : ℝ) ^ p))
      Filter.atTop (nhds 1) := by
  have hFp : 0 < F n k := F_pos n k hk hkn
  have hEp : 0 < E n k := E_pos n k hk hkn
  refine ⟨hFp, ?_⟩
  let A_set := (Finset.Nat.antidiagonalTuple k n).filter (fun a => ∀ i, 1 ≤ a i)
  let Max_set := A_set.filter (fun a => ∏ i : Fin k, a i = E n k)
  have hterm : ∀ a ∈ A_set,
      Filter.Tendsto (fun p : ℕ =>
        (∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ)) / (E n k : ℝ) ^ p)
        Filter.atTop
        (nhds (if ∏ i : Fin k, a i = E n k then ∏ i : Fin k, H (a i) else 0)) := by
    intro a ha
    have hpos : ∀ i, 1 ≤ a i := (Finset.mem_filter.mp ha).2
    have hprod_le : ∏ i : Fin k, a i ≤ E n k := Finset.le_sup (f := fun a => ∏ i, a i) ha
    have hH_lim : Filter.Tendsto (fun p : ℕ =>
        ∏ i : Fin k, (B p (a i) : ℝ) / ((a i : ℝ) * (a i : ℝ) ^ p))
        Filter.atTop (nhds (∏ i : Fin k, H (a i))) :=
      tendsto_finset_prod Finset.univ fun i _ => B_div_tendsto (a i) (hpos i)
    have hratio_eq : ∀ p : ℕ,
        (∏ i : Fin k, (B p (a i) : ℝ) / (a i : ℝ)) / (E n k : ℝ) ^ p =
        (∏ i : Fin k, (B p (a i) : ℝ) / ((a i : ℝ) * (a i : ℝ) ^ p)) *
          ((∏ i : Fin k, (a i : ℝ)) / (E n k : ℝ)) ^ p := by
      intro p
      have hne : ∀ i : Fin k, (a i : ℝ) ^ p ≠ 0 :=
        fun i => pow_ne_zero p (Nat.cast_ne_zero.mpr (by have := hpos i; omega))
      rw [div_pow, ← Finset.prod_pow, ← mul_div_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      field_simp [hne i]
    simp_rw [hratio_eq]
    by_cases heq : ∏ i : Fin k, a i = E n k
    · simp only [if_pos heq]
      have h1 : (∏ i : Fin k, (a i : ℝ)) / (E n k : ℝ) = 1 := by
        rw [div_self (Nat.cast_ne_zero.mpr hEp.ne') |>.symm]; congr 1; exact_mod_cast heq
      simpa [h1] using hH_lim
    · simp only [if_neg heq]
      have hlt : ∏ i : Fin k, a i < E n k := lt_of_le_of_ne hprod_le heq
      have h0 : Filter.Tendsto (fun p : ℕ => ((∏ i : Fin k, (a i : ℝ)) / (E n k : ℝ)) ^ p)
          Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
          ((div_lt_one (Nat.cast_pos.mpr hEp)).mpr (by exact_mod_cast hlt))
      simpa using hH_lim.mul h0
  have hsum_lim := tendsto_finset_sum A_set hterm
  have hsum_val : (∑ a ∈ A_set, if ∏ i : Fin k, a i = E n k then ∏ i : Fin k, H (a i) else 0) =
      (k.factorial : ℝ) / (n.factorial : ℝ) * F n k := by
    rw [← Finset.sum_filter]
    have hconst : ∀ a ∈ Max_set,
        (∏ i : Fin k, H (a i)) = (H (n / k)) ^ (k - n % k) * (H (n / k + 1)) ^ (n % k) := by
      intro a ha
      obtain ⟨ha_mem, hprod⟩ := Finset.mem_filter.mp ha
      have hmax : ∀ a' ∈ A_set, ∏ i, a' i ≤ ∏ i, a i := fun a' ha' => by
        rw [hprod]; exact Finset.le_sup (f := fun a => ∏ i, a i) ha'
      have ⟨_, hrc, hvals, _⟩ := E_le_of_balanced hk hkn a ha_mem hmax
      have hS0 : (Finset.univ.filter (fun i : Fin k => ¬ a i = n / k + 1)).card = k - n % k := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun i => a i = n / k + 1)
        rw [hrc, Finset.card_fin] at this; omega
      calc ∏ i : Fin k, H (a i)
          = ∏ i : Fin k, (if a i = n / k + 1 then H (n / k + 1) else H (n / k)) :=
            Finset.prod_congr rfl fun i _ => by rcases hvals i with h | h <;> simp [h]
        _ = (∏ i ∈ Finset.univ.filter (fun i : Fin k => a i = n / k + 1), (if a i = n / k + 1 then H (n / k + 1) else H (n / k))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ a i = n / k + 1), (if a i = n / k + 1 then H (n / k + 1) else H (n / k))) :=
            (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => a i = n / k + 1) _).symm
        _ = (∏ _i ∈ Finset.univ.filter (fun i : Fin k => a i = n / k + 1), H (n / k + 1)) *
            (∏ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ a i = n / k + 1), H (n / k)) := by
            congr 1
            · exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
            · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
        _ = (H (n / k + 1)) ^ (n % k) * (H (n / k)) ^ (k - n % k) := by
            rw [Finset.prod_const, Finset.prod_const, hrc, hS0]
        _ = (H (n / k)) ^ (k - n % k) * (H (n / k + 1)) ^ (n % k) := mul_comm _ _
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      show Max_set.card = k.choose (n % k) from E_maximizers_card n k hk hkn]
    have hch : (k.choose (n % k) : ℝ) * (((n % k).factorial : ℝ) * ((k - n % k).factorial : ℝ)) =
        (k.factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.mod_lt n hk).le
      exact_mod_cast (by rwa [mul_assoc] at this)
    have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((n % k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : ((k - n % k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    unfold F
    field_simp [hf1, hf2, hf3]
    linear_combination (H (n / k) ^ (k - n % k) * H (n / k + 1) ^ (n % k)) * hch
  rw [hsum_val] at hsum_lim
  have hscaled := (hsum_lim.const_mul ((n.factorial : ℝ) / (k.factorial : ℝ))).div_const (F n k)
  have hval1 : ((n.factorial : ℝ) / (k.factorial : ℝ)) *
      ((k.factorial : ℝ) / (n.factorial : ℝ) * F n k) / F n k = 1 := by
    have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2, hFp.ne']
  rw [hval1] at hscaled
  refine hscaled.congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
  dsimp only
  rw [A_formula p n k hp hk hkn, ← Finset.sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-! ### Section 6: Theorem 1.1 (`mainthm`) -/


private lemma case3_E_lt (n k b₃ r₁ r₂ r₃ : ℕ) (hk : 2 ≤ k) (hb3_ge : 1 ≤ b₃)
    (hr1 : 0 < r₁) (hr1_lt : r₁ < k - 1) (hr2_lt : r₂ < k) (hr3_lt : r₃ < k + 1)
    (h1_eq : (k - 1) * (b₃ + 1) + r₁ = n) (h2_eq : k * b₃ + r₂ = n) (h3_eq : (k + 1) * b₃ + r₃ = n) :
    ((b₃ + 1) ^ (k - 1 - r₁) * (b₃ + 2) ^ r₁) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) <
      (b₃ ^ (k - r₂) * (b₃ + 1) ^ r₂) ^ 2 := by
  have h1Z : ((k : ℤ) - 1) * ((b₃ : ℤ) + 1) + (r₁ : ℤ) = (n : ℤ) := by
    have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have := congr_arg (Nat.cast : ℕ → ℤ) h1_eq; push_cast at this; rwa [hc] at this
  have h2Z : (k : ℤ) * (b₃ : ℤ) + (r₂ : ℤ) = (n : ℤ) := by exact_mod_cast h2_eq
  have h3Z : ((k : ℤ) + 1) * (b₃ : ℤ) + (r₃ : ℤ) = (n : ℤ) := by exact_mod_cast h3_eq
  have hLHS : ((b₃ + 1) ^ (k - 1 - r₁) * (b₃ + 2) ^ r₁) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) =
      b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ (k - 1 - r₁ + r₃) * (b₃ + 2) ^ r₁ := by ring
  have hRHS : (b₃ ^ (k - r₂) * (b₃ + 1) ^ r₂) ^ 2 =
      b₃ ^ (2 * (k - r₂)) * (b₃ + 1) ^ (2 * r₂) := by ring
  rw [hLHS, hRHS]
  have he0 : k + 1 - r₃ = 2 * (k - r₂) + r₁ := by
    zify [show r₃ ≤ k + 1 by omega, show r₂ ≤ k by omega]
    linarith only [h1Z, h2Z, h3Z]
  have he1 : 2 * r₂ = (k - 1 - r₁ + r₃) + 2 * r₁ := by
    zify [show r₁ ≤ k - 1 by omega, show 1 ≤ k by omega]
    linarith only [h1Z, h2Z, h3Z]
  rw [he0, he1, pow_add b₃, pow_add (b₃ + 1) (k - 1 - r₁ + r₃)]
  have hcomm_pos : 0 < b₃ ^ (2 * (k - r₂)) * (b₃ + 1) ^ (k - 1 - r₁ + r₃) := by positivity
  have hsq : b₃ * (b₃ + 2) < (b₃ + 1) ^ 2 := by
    have : (b₃ + 1) ^ 2 = b₃ * (b₃ + 2) + 1 := by ring
    omega
  have hlt : (b₃ * (b₃ + 2)) ^ r₁ < ((b₃ + 1) ^ 2) ^ r₁ := Nat.pow_lt_pow_left hsq hr1.ne'
  calc b₃ ^ (2 * (k - r₂)) * b₃ ^ r₁ * (b₃ + 1) ^ (k - 1 - r₁ + r₃) * (b₃ + 2) ^ r₁
      = (b₃ ^ (2 * (k - r₂)) * (b₃ + 1) ^ (k - 1 - r₁ + r₃)) * (b₃ * (b₃ + 2)) ^ r₁ := by
          rw [mul_pow]; ring
    _ < (b₃ ^ (2 * (k - r₂)) * (b₃ + 1) ^ (k - 1 - r₁ + r₃)) * ((b₃ + 1) ^ 2) ^ r₁ :=
          Nat.mul_lt_mul_of_pos_left hlt hcomm_pos
    _ = b₃ ^ (2 * (k - r₂)) * ((b₃ + 1) ^ (k - 1 - r₁ + r₃) * (b₃ + 1) ^ (2 * r₁)) := by
          rw [← pow_mul]; ring

private lemma case4_arith (n k b₃ r₂ r₃ : ℕ) (hk : 2 ≤ k) (hb3_ge : 1 ≤ b₃)
    (hr2_lt : r₂ < k) (hr3_lt : r₃ < k + 1)
    (h1 : (k - 1) * (b₃ + 1) = n) (h2 : k * b₃ + r₂ = n) (h3 : (k + 1) * b₃ + r₃ = n) :
    (k - 1 - 0 + r₃ = 2 * r₂) ∧
    (k + 1 - r₃ = 2 * (k - r₂)) ∧
    r₂.factorial ^ 2 * (k - r₂).factorial ^ 2 ≤
      Nat.factorial 0 * (k - 1 - 0).factorial * r₃.factorial * (k + 1 - r₃).factorial := by
  have h1Z : ((k : ℤ) - 1) * ((b₃ : ℤ) + 1) = (n : ℤ) := by
    have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have := congr_arg (Nat.cast : ℕ → ℤ) h1; push_cast at this; rwa [hc] at this
  have h2Z : (k : ℤ) * (b₃ : ℤ) + (r₂ : ℤ) = (n : ℤ) := by exact_mod_cast h2
  have h3Z : ((k : ℤ) + 1) * (b₃ : ℤ) + (r₃ : ℤ) = (n : ℤ) := by exact_mod_cast h3
  have hr2_eq : r₂ = k - b₃ - 1 := by
    have : (r₂ : ℤ) = (k : ℤ) - (b₃ : ℤ) - 1 := by linarith only [h1Z, h2Z]
    omega
  have hr3_eq : r₃ = k - 2 * b₃ - 1 := by
    have : (r₃ : ℤ) = (k : ℤ) - 2 * (b₃ : ℤ) - 1 := by linarith only [h1Z, h3Z]
    omega
  have hk_ge : 2 * b₃ + 1 ≤ k := by
    have h3nn : (0 : ℤ) ≤ (r₃ : ℤ) := Nat.cast_nonneg _
    have : 2 * (b₃ : ℤ) + 1 ≤ (k : ℤ) := by linarith only [h1Z, h3Z, h3nn]
    omega
  have e1 : k - 1 - 0 + r₃ = 2 * r₂ := by rw [hr2_eq, hr3_eq]; omega
  have e2 : k + 1 - r₃ = 2 * (k - r₂) := by rw [hr2_eq, hr3_eq]; omega
  refine ⟨e1, e2, ?_⟩
  have hle1 : r₂.factorial * r₂.factorial ≤ (k - 1).factorial * r₃.factorial :=
    binomlem r₂ r₂ (k - 1) r₃ (by omega) (by omega)
  have hle2 : (k - r₂).factorial * (k - r₂).factorial ≤ (k + 1 - r₃).factorial := by
    have hsub : k - r₂ = b₃ + 1 := by omega
    have hsub2 : k + 1 - r₃ = 2 * (b₃ + 1) := by omega
    rw [hsub, hsub2]
    have := Nat.choose_mul_factorial_mul_factorial (show b₃ + 1 ≤ 2 * (b₃ + 1) by omega)
    rw [show 2 * (b₃ + 1) - (b₃ + 1) = b₃ + 1 by omega] at this
    have hch_pos : 1 ≤ (2 * (b₃ + 1)).choose (b₃ + 1) := Nat.choose_pos (by omega)
    calc (b₃ + 1).factorial * (b₃ + 1).factorial
        = 1 * ((b₃ + 1).factorial * (b₃ + 1).factorial) := (one_mul _).symm
      _ ≤ (2 * (b₃ + 1)).choose (b₃ + 1) * ((b₃ + 1).factorial * (b₃ + 1).factorial) :=
          Nat.mul_le_mul_right _ hch_pos
      _ = (2 * (b₃ + 1)).choose (b₃ + 1) * (b₃ + 1).factorial * (b₃ + 1).factorial := by ring
      _ = (2 * (b₃ + 1)).factorial := this
  simp only [Nat.factorial_zero, one_mul, Nat.sub_zero]
  calc r₂.factorial ^ 2 * (k - r₂).factorial ^ 2
      = (r₂.factorial * r₂.factorial) * ((k - r₂).factorial * (k - r₂).factorial) := by ring
    _ ≤ ((k - 1).factorial * r₃.factorial) * (k + 1 - r₃).factorial := Nat.mul_le_mul hle1 hle2
    _ = (k - 1).factorial * r₃.factorial * (k + 1 - r₃).factorial := by ring

private lemma case5_E_lt (n k b₃ r₁ r₂ r₃ : ℕ) (hk : 2 ≤ k) (hb3_ge : 1 ≤ b₃)
    (hr1_lt : r₁ < k - 1) (hr2_lt : r₂ < k) (hr3_lt : r₃ < k + 1)
    (h1 : (k - 1) * (b₃ + 1) + r₁ = n) (h2 : k * (b₃ + 1) + r₂ = n) (h3 : (k + 1) * b₃ + r₃ = n) :
    ((b₃ + 1) ^ (k - 1 - r₁) * (b₃ + 2) ^ r₁) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) <
      ((b₃ + 1) ^ (k - r₂) * (b₃ + 2) ^ r₂) ^ 2 := by
  have h1Z : ((k : ℤ) - 1) * ((b₃ : ℤ) + 1) + (r₁ : ℤ) = (n : ℤ) := by
    have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have := congr_arg (Nat.cast : ℕ → ℤ) h1; push_cast at this; rwa [hc] at this
  have h2Z : (k : ℤ) * ((b₃ : ℤ) + 1) + (r₂ : ℤ) = (n : ℤ) := by exact_mod_cast h2
  have h3Z : ((k : ℤ) + 1) * (b₃ : ℤ) + (r₃ : ℤ) = (n : ℤ) := by exact_mod_cast h3
  have hpos_e : 0 < k + 1 - r₃ := by omega
  have he1 : 2 * (k - r₂) = (k - 1 - r₁ + r₃) + 2 * (k + 1 - r₃) := by
    zify [show r₂ ≤ k by omega, show r₁ ≤ k - 1 by omega, show 1 ≤ k by omega, show r₃ ≤ k + 1 by omega]
    linarith only [h1Z, h2Z, h3Z]
  have he2 : r₁ = 2 * r₂ + (k + 1 - r₃) := by
    zify [show r₃ ≤ k + 1 by omega]
    linarith only [h1Z, h2Z, h3Z]
  have hLHS : ((b₃ + 1) ^ (k - 1 - r₁) * (b₃ + 2) ^ r₁) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) =
      (b₃ + 1) ^ (k - 1 - r₁ + r₃) * (b₃ + 2) ^ (2 * r₂) * (b₃ * (b₃ + 2)) ^ (k + 1 - r₃) := by
    rw [he2, pow_add, mul_pow]; ring
  have hRHS : ((b₃ + 1) ^ (k - r₂) * (b₃ + 2) ^ r₂) ^ 2 =
      (b₃ + 1) ^ (k - 1 - r₁ + r₃) * (b₃ + 2) ^ (2 * r₂) * ((b₃ + 1) ^ 2) ^ (k + 1 - r₃) := by
    rw [show ((b₃ + 1) ^ (k - r₂) * (b₃ + 2) ^ r₂) ^ 2 =
      (b₃ + 1) ^ (2 * (k - r₂)) * (b₃ + 2) ^ (2 * r₂) by ring, he1, pow_add, ← pow_mul]
    ring
  rw [hLHS, hRHS]
  have hsq : b₃ * (b₃ + 2) < (b₃ + 1) ^ 2 := by
    have : (b₃ + 1) ^ 2 = b₃ * (b₃ + 2) + 1 := by ring
    omega
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsq hpos_e.ne') (by positivity)

private lemma case6_E_lt (n k b₃ r₁ r₂ r₃ : ℕ) (hk : 2 ≤ k) (hb3_ge : 1 ≤ b₃)
    (hr1_lt : r₁ < k - 1) (hr2_lt : r₂ < k) (hr3_lt : r₃ < k + 1)
    (h1 : (k - 1) * (b₃ + 2) + r₁ = n) (h2 : k * (b₃ + 1) + r₂ = n) (h3 : (k + 1) * b₃ + r₃ = n) :
    ((b₃ + 2) ^ (k - 1 - r₁) * (b₃ + 3) ^ r₁) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) <
      ((b₃ + 1) ^ (k - r₂) * (b₃ + 2) ^ r₂) ^ 2 := by
  have h1Z : ((k : ℤ) - 1) * ((b₃ : ℤ) + 2) + (r₁ : ℤ) = (n : ℤ) := by
    have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have := congr_arg (Nat.cast : ℕ → ℤ) h1; push_cast at this; rwa [hc] at this
  have h2Z : (k : ℤ) * ((b₃ : ℤ) + 1) + (r₂ : ℤ) = (n : ℤ) := by exact_mod_cast h2
  have h3Z : ((k : ℤ) + 1) * (b₃ : ℤ) + (r₃ : ℤ) = (n : ℤ) := by exact_mod_cast h3
  have hpos_e : 0 < k + 1 - r₃ := by omega
  set α := k + 1 - r₃
  set β := r₁
  have he_a : 2 * (k - r₂) + β = r₃ + 2 * α := by
    dsimp only [α, β]
    zify [show r₂ ≤ k by omega, show r₃ ≤ k + 1 by omega]
    linarith only [h1Z, h2Z, h3Z]
  have he_b : 2 * r₂ + α = (k - 1 - β) + 2 * β := by
    dsimp only [α, β]
    zify [show r₃ ≤ k + 1 by omega, show r₁ ≤ k - 1 by omega, show 1 ≤ k by omega]
    linarith only [h1Z, h2Z, h3Z]
  have hLHS : ((b₃ + 2) ^ (k - 1 - β) * (b₃ + 3) ^ β) * (b₃ ^ α * (b₃ + 1) ^ r₃) *
      ((b₃ + 1) ^ β * (b₃ + 2) ^ α) =
      (b₃ + 1) ^ r₃ * (b₃ + 2) ^ (k - 1 - β) *
        ((b₃ * (b₃ + 2)) ^ α * ((b₃ + 1) * (b₃ + 3)) ^ β) := by
    rw [mul_pow, mul_pow]; ring
  have hRHS : ((b₃ + 1) ^ (k - r₂) * (b₃ + 2) ^ r₂) ^ 2 *
      ((b₃ + 1) ^ β * (b₃ + 2) ^ α) =
      (b₃ + 1) ^ r₃ * (b₃ + 2) ^ (k - 1 - β) *
        (((b₃ + 1) ^ 2) ^ α * ((b₃ + 2) ^ 2) ^ β) := by
    calc ((b₃ + 1) ^ (k - r₂) * (b₃ + 2) ^ r₂) ^ 2 * ((b₃ + 1) ^ β * (b₃ + 2) ^ α)
        = (b₃ + 1) ^ (2 * (k - r₂) + β) * (b₃ + 2) ^ (2 * r₂ + α) := by ring
      _ = (b₃ + 1) ^ (r₃ + 2 * α) * (b₃ + 2) ^ ((k - 1 - β) + 2 * β) := by rw [he_a, he_b]
      _ = (b₃ + 1) ^ r₃ * (b₃ + 2) ^ (k - 1 - β) *
            (((b₃ + 1) ^ 2) ^ α * ((b₃ + 2) ^ 2) ^ β) := by
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring
  have hsq1 : b₃ * (b₃ + 2) < (b₃ + 1) ^ 2 := by
    have : (b₃ + 1) ^ 2 = b₃ * (b₃ + 2) + 1 := by ring
    omega
  have hsq2 : (b₃ + 1) * (b₃ + 3) ≤ (b₃ + 2) ^ 2 := by
    have : (b₃ + 2) ^ 2 = (b₃ + 1) * (b₃ + 3) + 1 := by ring
    omega
  have hprod_lt : (b₃ * (b₃ + 2)) ^ α * ((b₃ + 1) * (b₃ + 3)) ^ β <
      ((b₃ + 1) ^ 2) ^ α * ((b₃ + 2) ^ 2) ^ β :=
    Nat.mul_lt_mul_of_lt_of_le
      (Nat.pow_lt_pow_left hsq1 hpos_e.ne')
      (Nat.pow_le_pow_left hsq2 β)
      (by positivity)
  refine Nat.lt_of_mul_lt_mul_right (a := (b₃ + 1) ^ β * (b₃ + 2) ^ α) ?_
  rw [hLHS, hRHS]
  exact Nat.mul_lt_mul_of_pos_left hprod_lt (by positivity)

private lemma mainthm (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    let ratio : ℕ → ENNReal := fun p =>
      (A p n k : ENNReal) ^ 2 / ((A p n (k - 1) : ENNReal) * (A p n (k + 1) : ENNReal))
    (1 : ENNReal) ≤ Filter.liminf ratio Filter.atTop ∧
    ∃ L : ENNReal, 1 ≤ L ∧ Filter.Tendsto ratio Filter.atTop (nhds L) := by
  intro ratio
  have ha0 := asympthm n k (by omega) (by omega)
  have ha1 := asympthm n (k - 1) (by omega) (by omega)
  have ha2 := asympthm n (k + 1) (by omega) (by omega)
  let RF : ℝ := F n k ^ 2 / (F n (k - 1) * F n (k + 1))
  let RE : ℝ := (E n k : ℝ) ^ 2 / ((E n (k - 1) : ℝ) * (E n (k + 1) : ℝ))
  have hRF_pos : 0 < RF := div_pos (pow_pos ha0.1 2) (mul_pos ha1.1 ha2.1)
  have hE0_pos : 0 < E n k := E_pos n k (by omega) (by omega)
  have hE1_pos : 0 < E n (k - 1) := E_pos n (k - 1) (by omega) (by omega)
  have hE2_pos : 0 < E n (k + 1) := E_pos n (k + 1) (by omega) (by omega)
  have hRE_pos : 0 < RE := by positivity
  have hnorm_lim : Filter.Tendsto
      (fun p : ℕ =>
        ((A p n k : ℝ) ^ 2 / ((A p n (k - 1) : ℝ) * (A p n (k + 1) : ℝ))) /
          (RF * RE ^ p))
      Filter.atTop (nhds 1) := by
    have hnum := ha0.2.pow 2
    have hden := ha1.2.mul ha2.2
    have hq : Filter.Tendsto (fun p : ℕ =>
        ((A p n k : ℝ) / (F n k * (E n k : ℝ) ^ p)) ^ 2 /
        (((A p n (k - 1) : ℝ) / (F n (k - 1) * (E n (k - 1) : ℝ) ^ p)) *
         ((A p n (k + 1) : ℝ) / (F n (k + 1) * (E n (k + 1) : ℝ) ^ p))))
        Filter.atTop (nhds 1) := by
      have hdiv := hnum.div hden (by norm_num)
      have h1 : ((1 : ℝ) ^ 2) / (1 * 1) = 1 := by norm_num
      rw [h1] at hdiv
      exact hdiv
    refine hq.congr' (Filter.eventually_atTop.mpr ⟨1, fun p _ => ?_⟩)
    have hF0 : F n k ≠ 0 := ha0.1.ne'
    have hF1 : F n (k - 1) ≠ 0 := ha1.1.ne'
    have hF2 : F n (k + 1) ≠ 0 := ha2.1.ne'
    have hE0 : (E n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE0_pos.ne'
    have hE1 : (E n (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE1_pos.ne'
    have hE2 : (E n (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE2_pos.ne'
    dsimp only [RF, RE]
    simp only [div_pow, mul_pow, ← pow_mul, mul_comm p 2]
    field_simp [hF0, hF1, hF2, hE0, hE1, hE2, pow_ne_zero p hE0, pow_ne_zero p hE1, pow_ne_zero p hE2,
      pow_ne_zero (2 * p) hE0]
  have hratio_eq : ∀ p : ℕ, 1 ≤ p →
      ratio p = ENNReal.ofReal ((A p n k : ℝ) ^ 2 / ((A p n (k - 1) : ℝ) * (A p n (k + 1) : ℝ))) := by
    intro p hp
    have hd1 : 0 < A p n (k - 1) := A_pos p n (k - 1) hp (by omega) (by omega)
    have hd2 : 0 < A p n (k + 1) := A_pos p n (k + 1) hp (by omega) (by omega)
    have hd_pos : 0 < (A p n (k - 1) : ℝ) * (A p n (k + 1) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hd1) (Nat.cast_pos.mpr hd2)
    dsimp only [ratio]
    rw [ENNReal.ofReal_div_of_pos hd_pos,
      ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hRE_gt_case : 1 < RE →
      (1 : ENNReal) ≤ Filter.liminf ratio Filter.atTop ∧
      ∃ L : ENNReal, 1 ≤ L ∧ Filter.Tendsto ratio Filter.atTop (nhds L) := by
    intro hgt
    have hR_top : Filter.Tendsto
        (fun p : ℕ => (A p n k : ℝ) ^ 2 / ((A p n (k - 1) : ℝ) * (A p n (k + 1) : ℝ)))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun p : ℕ => RF * RE ^ p) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hRF_pos (tendsto_pow_atTop_atTop_of_one_lt hgt)
      have h2 := Filter.Tendsto.pos_mul_atTop zero_lt_one hnorm_lim h1
      refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun p _ => ?_⟩)
      have hne : RF * RE ^ p ≠ 0 := (mul_pos hRF_pos (pow_pos hRE_pos p)).ne'
      exact div_mul_cancel₀ _ hne
    have hE_top : Filter.Tendsto ratio Filter.atTop (nhds ⊤) := by
      refine (ENNReal.tendsto_ofReal_atTop.comp hR_top).congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
      exact (hratio_eq p hp).symm
    exact ⟨by rw [hE_top.liminf_eq]; exact le_top, ⟨⊤, le_top, hE_top⟩⟩
  have hRE_eq_case : RE = 1 → 1 ≤ RF →
      (1 : ENNReal) ≤ Filter.liminf ratio Filter.atTop ∧
      ∃ L : ENNReal, 1 ≤ L ∧ Filter.Tendsto ratio Filter.atTop (nhds L) := by
    intro hre hrf
    have hR_lim : Filter.Tendsto
        (fun p : ℕ => (A p n k : ℝ) ^ 2 / ((A p n (k - 1) : ℝ) * (A p n (k + 1) : ℝ)))
        Filter.atTop (nhds RF) := by
      have h2 := hnorm_lim.mul_const RF
      simp only [one_mul] at h2
      refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun p _ => ?_⟩)
      simp only [hre, one_pow, mul_one]
      exact div_mul_cancel₀ _ hRF_pos.ne'
    have hE_lim : Filter.Tendsto ratio Filter.atTop (nhds (ENNReal.ofReal RF)) := by
      refine (ENNReal.tendsto_ofReal hR_lim).congr' (Filter.eventually_atTop.mpr ⟨1, fun p hp => ?_⟩)
      exact (hratio_eq p hp).symm
    have h1le : (1 : ENNReal) ≤ ENNReal.ofReal RF := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hrf
    exact ⟨by rw [hE_lim.liminf_eq]; exact h1le, ⟨ENNReal.ofReal RF, h1le, hE_lim⟩⟩
  -- Case 1: n ≥ k^2 - 2k + 2
  by_cases hcase1 : k ^ 2 - 2 * k + 2 ≤ n
  · refine hRE_gt_case ?_
    rw [one_lt_div (mul_pos (Nat.cast_pos.mpr hE1_pos) (Nat.cast_pos.mpr hE2_pos))]
    exact_mod_cast (Ethm_core n k hn hk hkn).2 hcase1
  -- Remaining cases: n ≤ k^2 - 2k + 1 ≤ k^2 - k
  have hdrop : n / (k - 1) - n / k ≤ 1 ∧ n / k - n / (k + 1) ≤ 1 :=
    droplem n k hk (by omega)
  set b₁ := n / (k - 1)
  set r₁ := n % (k - 1)
  set b₂ := n / k
  set r₂ := n % k
  set b₃ := n / (k + 1)
  set r₃ := n % (k + 1)
  have hb1_eq : (k - 1) * b₁ + r₁ = n := Nat.div_add_mod n (k - 1)
  have hb2_eq : k * b₂ + r₂ = n := Nat.div_add_mod n k
  have hb3_eq : (k + 1) * b₃ + r₃ = n := Nat.div_add_mod n (k + 1)
  have hr1_lt : r₁ < k - 1 := Nat.mod_lt n (by omega)
  have hr2_lt : r₂ < k := Nat.mod_lt n (by omega)
  have hr3_lt : r₃ < k + 1 := Nat.mod_lt n (by omega)
  have hb3_ge : 1 ≤ b₃ := Nat.div_pos (by omega) (by omega)
  have hb2_ge : b₃ ≤ b₂ := Nat.div_le_div_left (by omega) (by omega)
  have hb1_ge : b₂ ≤ b₁ := Nat.div_le_div_left (by omega) (by omega)
  have hRF_split : RF =
      (((r₁.factorial * (k - 1 - r₁).factorial * r₃.factorial * (k + 1 - r₃).factorial : ℕ) : ℝ) /
       ((r₂.factorial ^ 2 * (k - r₂).factorial ^ 2 : ℕ) : ℝ)) *
      (((H b₂) ^ (2 * (k - r₂)) * (H (b₂ + 1)) ^ (2 * r₂)) /
       ((H b₁) ^ (k - 1 - r₁) * (H (b₁ + 1)) ^ r₁ * (H b₃) ^ (k + 1 - r₃) * (H (b₃ + 1)) ^ r₃)) := by
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf1 : (r₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf1' : ((k - 1 - r₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (r₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2' : ((k - r₂).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3 : (r₃.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf3' : ((k + 1 - r₃).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hH1 : H b₁ ≠ 0 := (H_pos b₁ (by omega)).ne'
    have hH1' : H (b₁ + 1) ≠ 0 := (H_pos (b₁ + 1) (by omega)).ne'
    have hH2 : H b₂ ≠ 0 := (H_pos b₂ (by omega)).ne'
    have hH2' : H (b₂ + 1) ≠ 0 := (H_pos (b₂ + 1) (by omega)).ne'
    have hH3 : H b₃ ≠ 0 := (H_pos b₃ (by omega)).ne'
    have hH3' : H (b₃ + 1) ≠ 0 := (H_pos (b₃ + 1) (by omega)).ne'
    have hF1 : F n (k - 1) =
        ((n.factorial : ℝ) / ((r₁.factorial : ℝ) * ((k - 1 - r₁).factorial : ℝ))) *
          (H b₁) ^ (k - 1 - r₁) * (H (b₁ + 1)) ^ r₁ := rfl
    have hF2 : F n k =
        ((n.factorial : ℝ) / ((r₂.factorial : ℝ) * ((k - r₂).factorial : ℝ))) *
          (H b₂) ^ (k - r₂) * (H (b₂ + 1)) ^ r₂ := rfl
    have hF3 : F n (k + 1) =
        ((n.factorial : ℝ) / ((r₃.factorial : ℝ) * ((k + 1 - r₃).factorial : ℝ))) *
          (H b₃) ^ (k + 1 - r₃) * (H (b₃ + 1)) ^ r₃ := rfl
    show F n k ^ 2 / (F n (k - 1) * F n (k + 1)) = _
    rw [hF1, hF2, hF3]
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [show 2 * (k - r₂) = (k - r₂) * 2 by ring, show 2 * r₂ = r₂ * 2 by ring, pow_mul, pow_mul]
    field_simp [hnf, hf1, hf1', hf2, hf2', hf3, hf3',
      pow_ne_zero _ hH1, pow_ne_zero _ hH1', pow_ne_zero _ hH2, pow_ne_zero _ hH2',
      pow_ne_zero _ hH3, pow_ne_zero _ hH3']
  have hE1_f : E n (k - 1) = b₁ ^ (k - 1 - r₁) * (b₁ + 1) ^ r₁ := E_formula n (k - 1) (by omega) (by omega)
  have hE2_f : E n k = b₂ ^ (k - r₂) * (b₂ + 1) ^ r₂ := E_formula n k (by omega) (by omega)
  have hE3_f : E n (k + 1) = b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃ := E_formula n (k + 1) (by omega) (by omega)
  have hH_pow_gt : ∀ x : ℕ, 1 ≤ x → (x * (x + 2) : ℝ) < ((x + 1 : ℝ) ^ 2) := fun x _ => by
    nlinarith
  -- Split on the 4 possible triples (b₁, b₂, b₃)
  have hcases : (b₁ = b₃ ∧ b₂ = b₃) ∨ (b₁ = b₃ + 1 ∧ b₂ = b₃) ∨
      (b₁ = b₃ + 1 ∧ b₂ = b₃ + 1) ∨ (b₁ = b₃ + 2 ∧ b₂ = b₃ + 1) := by omega
  rcases hcases with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · -- Case 2: (b, b, b)
    have hr_sum : 2 * r₂ = r₁ + r₃ := by
      have : (k - 1) * b₃ + r₁ = n := by rw [← hb1, hb1_eq]
      have : k * b₃ + r₂ = n := by rw [← hb2, hb2_eq]
      zify [show 1 ≤ k by omega] at *; nlinarith
    have hkr_sum : 2 * (k - r₂) = (k - 1 - r₁) + (k + 1 - r₃) := by omega
    refine hRE_eq_case ?_ ?_
    · rw [div_eq_one_iff_eq (mul_pos (Nat.cast_pos.mpr hE1_pos) (Nat.cast_pos.mpr hE2_pos)).ne']
      exact_mod_cast (by
        rw [hE1_f, hE2_f, hE3_f, hb1, hb2]
        calc (b₃ ^ (k - r₂) * (b₃ + 1) ^ r₂) ^ 2
            = b₃ ^ (2 * (k - r₂)) * (b₃ + 1) ^ (2 * r₂) := by ring
          _ = b₃ ^ ((k - 1 - r₁) + (k + 1 - r₃)) * (b₃ + 1) ^ (r₁ + r₃) := by rw [hkr_sum, hr_sum]
          _ = (b₃ ^ (k - 1 - r₁) * (b₃ + 1) ^ r₁) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) := by
              rw [pow_add, pow_add]; ring : E n k ^ 2 = E n (k - 1) * E n (k + 1))
    · rw [hRF_split, hb1, hb2]
      have hH_eq : ((H b₃) ^ (2 * (k - r₂)) * (H (b₃ + 1)) ^ (2 * r₂)) /
          ((H b₃) ^ (k - 1 - r₁) * (H (b₃ + 1)) ^ r₁ * (H b₃) ^ (k + 1 - r₃) * (H (b₃ + 1)) ^ r₃) = 1 := by
        rw [hkr_sum, hr_sum, pow_add, pow_add]
        have h1 : H b₃ ≠ 0 := (H_pos b₃ (by omega)).ne'
        have h2 : H (b₃ + 1) ≠ 0 := (H_pos (b₃ + 1) (by omega)).ne'
        field_simp [pow_ne_zero _ h1, pow_ne_zero _ h2]
      rw [hH_eq, mul_one, one_le_div (by positivity)]
      have hr_sum' : r₂ + r₂ = r₁ + r₃ := by omega
      have hkr_sum' : (k - r₂) + (k - r₂) = (k - 1 - r₁) + (k + 1 - r₃) := by omega
      have h1_eq : (k - 1) * b₃ + r₁ = n := by rw [← hb1, hb1_eq]
      have h2_eq : k * b₃ + r₂ = n := by rw [← hb2, hb2_eq]
      have hr3_le : r₃ ≤ r₂ := by
        have h1Z : (k : ℤ) * (b₃ : ℤ) + (r₂ : ℤ) = (n : ℤ) := by exact_mod_cast h2_eq
        have h3Z : ((k : ℤ) + 1) * (b₃ : ℤ) + (r₃ : ℤ) = (n : ℤ) := by exact_mod_cast hb3_eq
        linarith
      have hkr_le : k - 1 - r₁ ≤ k - r₂ := by
        have h1Z : ((k : ℤ) - 1) * (b₃ : ℤ) + (r₁ : ℤ) = (n : ℤ) := by
          have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have := congr_arg (Nat.cast : ℕ → ℤ) h1_eq; push_cast at this; rwa [hc] at this
        have h2Z : (k : ℤ) * (b₃ : ℤ) + (r₂ : ℤ) = (n : ℤ) := by exact_mod_cast h2_eq
        omega
      have hle1 : r₂.factorial * r₂.factorial ≤ r₁.factorial * r₃.factorial :=
        binomlem r₂ r₂ r₁ r₃ hr_sum' (by omega)
      have hle2 : (k - r₂).factorial * (k - r₂).factorial ≤ (k - 1 - r₁).factorial * (k + 1 - r₃).factorial :=
        binomlem (k - r₂) (k - r₂) (k - 1 - r₁) (k + 1 - r₃) hkr_sum' (by omega)
      exact_mod_cast (by
        calc r₂.factorial ^ 2 * (k - r₂).factorial ^ 2
            = (r₂.factorial * r₂.factorial) * ((k - r₂).factorial * (k - r₂).factorial) := by ring
          _ ≤ (r₁.factorial * r₃.factorial) * ((k - 1 - r₁).factorial * (k + 1 - r₃).factorial) :=
              Nat.mul_le_mul hle1 hle2
          _ = r₁.factorial * (k - 1 - r₁).factorial * r₃.factorial * (k + 1 - r₃).factorial := by ring)
  · -- Case 3 & 4: (b+1, b, b)
    by_cases hr1 : 0 < r₁
    · refine hRE_gt_case ?_
      rw [one_lt_div (mul_pos (Nat.cast_pos.mpr hE1_pos) (Nat.cast_pos.mpr hE2_pos))]
      have hnat : E n (k - 1) * E n (k + 1) < E n k ^ 2 := by
        rw [hE1_f, hE2_f, hE3_f, hb1, hb2]
        exact case3_E_lt n k b₃ r₁ r₂ r₃ hk hb3_ge hr1 hr1_lt hr2_lt hr3_lt
          (by rw [← hb1]; exact hb1_eq) (by rw [← hb2]; exact hb2_eq) hb3_eq
      exact_mod_cast hnat
    · have hr1z : r₁ = 0 := by omega
      have h1 : (k - 1) * (b₃ + 1) = n := by
        have := hb1_eq; rw [hb1, hr1z, add_zero] at this; exact this
      have h2 : k * b₃ + r₂ = n := by
        have := hb2_eq; rw [hb2] at this; exact this
      obtain ⟨e1, e2, hfac⟩ := case4_arith n k b₃ r₂ r₃ hk hb3_ge hr2_lt hr3_lt h1 h2 hb3_eq
      refine hRE_eq_case ?_ ?_
      · rw [div_eq_one_iff_eq (mul_pos (Nat.cast_pos.mpr hE1_pos) (Nat.cast_pos.mpr hE2_pos)).ne']
        exact_mod_cast (by
          rw [hE1_f, hE2_f, hE3_f, hb1, hb2, hr1z]
          calc (b₃ ^ (k - r₂) * (b₃ + 1) ^ r₂) ^ 2
              = b₃ ^ (2 * (k - r₂)) * (b₃ + 1) ^ (2 * r₂) := by ring
            _ = b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ (k - 1 - 0 + r₃) := by rw [← e1, ← e2]
            _ = ((b₃ + 1) ^ (k - 1 - 0) * (b₃ + 2) ^ 0) * (b₃ ^ (k + 1 - r₃) * (b₃ + 1) ^ r₃) := by
                simp [pow_add]; ring : E n k ^ 2 = E n (k - 1) * E n (k + 1))
      · rw [hRF_split, hb1, hb2, hr1z]
        have hH_eq : ((H b₃) ^ (2 * (k - r₂)) * (H (b₃ + 1)) ^ (2 * r₂)) /
            ((H (b₃ + 1)) ^ (k - 1 - 0) * (H (b₃ + 1 + 1)) ^ 0 * (H b₃) ^ (k + 1 - r₃) * (H (b₃ + 1)) ^ r₃) = 1 := by
          simp only [pow_zero, mul_one]
          rw [← e1, ← e2, pow_add]
          have h1' : H b₃ ≠ 0 := (H_pos b₃ (by omega)).ne'
          have h2' : H (b₃ + 1) ≠ 0 := (H_pos (b₃ + 1) (by omega)).ne'
          field_simp [pow_ne_zero _ h1', pow_ne_zero _ h2']
        rw [hH_eq, mul_one, one_le_div (by positivity)]
        exact_mod_cast hfac
  · -- Case 5: (b+1, b+1, b) → R_E > 1
    refine hRE_gt_case ?_
    rw [one_lt_div (mul_pos (Nat.cast_pos.mpr hE1_pos) (Nat.cast_pos.mpr hE2_pos))]
    have hnat : E n (k - 1) * E n (k + 1) < E n k ^ 2 := by
      rw [hE1_f, hE2_f, hE3_f, hb1, hb2]
      exact case5_E_lt n k b₃ r₁ r₂ r₃ hk hb3_ge hr1_lt hr2_lt hr3_lt
        (by rw [← hb1]; exact hb1_eq) (by rw [← hb2]; exact hb2_eq) hb3_eq
    exact_mod_cast hnat
  · -- Case 6: (b+2, b+1, b) → R_E > 1
    refine hRE_gt_case ?_
    rw [one_lt_div (mul_pos (Nat.cast_pos.mpr hE1_pos) (Nat.cast_pos.mpr hE2_pos))]
    have hnat : E n (k - 1) * E n (k + 1) < E n k ^ 2 := by
      rw [hE1_f, hE2_f, hE3_f, hb1, hb2]
      exact case6_E_lt n k b₃ r₁ r₂ r₃ hk hb3_ge hr1_lt hr2_lt hr3_lt
        (by rw [← hb1]; exact hb1_eq) (by rw [← hb2]; exact hb2_eq) hb3_eq
    exact_mod_cast hnat

end OMA.P_arxiv_2309_07358_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07358_c2.main :=
  ⟨⟨fun n k hn hk hkn => (OMA.P_arxiv_2309_07358_c2.Ethm_core n k hn hk hkn).1,
    fun n k hn hk hkn hns => (OMA.P_arxiv_2309_07358_c2.Ethm_core n k hn hk hkn).2 hns⟩,
   OMA.P_arxiv_2309_07358_c2.A_pos,
   OMA.P_arxiv_2309_07358_c2.B_coprime_mul,
   OMA.P_arxiv_2309_07358_c2.B_prime_pow,
   fun p n hp hn => (OMA.P_arxiv_2309_07358_c2.card_subgroups_eq_B p hp n hn).2,
   OMA.P_arxiv_2309_07358_c2.A_formula,
   OMA.P_arxiv_2309_07358_c2.E_formula,
   OMA.P_arxiv_2309_07358_c2.weaklem,
   OMA.P_arxiv_2309_07358_c2.strictlem,
   OMA.P_arxiv_2309_07358_c2.droplem,
   OMA.P_arxiv_2309_07358_c2.binomlem,
   OMA.P_arxiv_2309_07358_c2.asympthm,
   OMA.P_arxiv_2309_07358_c2.mainthm⟩
