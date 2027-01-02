import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R3

/-
Proof of H1 of RudinsConjecture.rudins_conjecture_strong.R3:
Complete resolution of Rudin's strong conjecture for ALL prime-power common differences `q = p ^ e`,
all `N ≥ 6`, and all `a ≥ 1` coprime to `q`.
1. Exact lower bound on `Q N 24 1` via `rudinIdx` (`rudinIdx (r - 1) < N → r ≤ Q N 24 1`).
2. Case `p = 2, e ≤ 3` (`q ∈ {2, 4, 8}`): all square roots are odd, giving consecutive step `≥ 2`,
   hence `2 * (N - 1) ≥ r^2 - r ≥ 2 * rudinIdx (r - 1)` for all `r ≥ 5`.
3. Case `p` odd (`q = p ^ e`, `d = p ^ e`) or `p = 2, e ≥ 4` (`q = 2 ^ e`, `d = 2 ^ (e - 1)`):
   at most 2 residue classes mod `d` satisfy `x^2 ≡ a (mod q)`, forcing step-2 spacing
   `x (i + 2) - x i ≥ d` with `3 * q ≤ d ^ 2`; for `r ≥ 5` (`k = (r - 1) / 2 ≥ 2`),
   `2 * q * (N - 1) ≥ 2 * d^2 * k^2 + 4 * d * k > 6 * q * k^2 ≥ 2 * q * rudinIdx (r - 1)`.
-/

open RudinsConjecture

private def rIdx (j : ℕ) : ℕ :=
  if j % 2 = 0 then (3 * (j / 2) ^ 2 + j / 2) / 2
  else (3 * (j / 2) ^ 2 + 5 * (j / 2) + 2) / 2

private def rRoot (j : ℕ) : ℕ :=
  if j % 2 = 0 then 6 * (j / 2) + 1 else 6 * (j / 2) + 5

private lemma two_mul_rIdx_even (k : ℕ) : 2 * rIdx (2 * k) = 3 * k ^ 2 + k := by
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [rIdx, if_pos hev, hdiv]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : 3 * (t + t) ^ 2 + (t + t) = 2 * (6 * t ^ 2 + t) := by ring
    rw [h1]; omega
  · have h1 : 3 * (2 * t + 1) ^ 2 + (2 * t + 1) = 2 * (6 * t ^ 2 + 7 * t + 2) := by ring
    rw [h1]; omega

private lemma two_mul_rIdx_odd (k : ℕ) : 2 * rIdx (2 * k + 1) = 3 * k ^ 2 + 5 * k + 2 := by
  have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [rIdx, if_neg hodd, hdiv]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : 3 * (t + t) ^ 2 + 5 * (t + t) + 2 = 2 * (6 * t ^ 2 + 5 * t + 1) := by ring
    rw [h1]; omega
  · have h1 : 3 * (2 * t + 1) ^ 2 + 5 * (2 * t + 1) + 2 = 2 * (6 * t ^ 2 + 11 * t + 5) := by ring
    rw [h1]; omega

private lemma twentyfour_mul_rIdx_add_one (j : ℕ) :
    24 * rIdx j + 1 = rRoot j * rRoot j := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    have hidx := two_mul_rIdx_even k
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [rRoot, if_pos hev, hdiv]
    nlinarith
  · have hidx := two_mul_rIdx_odd k
    have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [rRoot, if_neg hodd, hdiv]
    nlinarith

private lemma rIdx_strictMono : StrictMono rIdx := by
  intro i j hij
  have hi := twentyfour_mul_rIdx_add_one i
  have hj := twentyfour_mul_rIdx_add_one j
  have hrt : rRoot i < rRoot j := by
    dsimp only [rRoot]
    split_ifs <;> omega
  nlinarith

private lemma Q_eq_card_filter_h1 (N q a : ℕ) :
    Q N q a = ((Finset.range N).filter (fun n => IsSquare (q * n + a))).card := by
  classical
  have hset : {n : ℕ | n < N ∧ IsSquare (q * n + a)} =
      ↑((Finset.range N).filter (fun n => IsSquare (q * n + a))) := by
    ext n; simp
  rw [Q, hset, Set.ncard_coe_finset]

private lemma le_Q_24_1_of_rIdx_lt {N r : ℕ} (hr : 1 ≤ r) (hlt : rIdx (r - 1) < N) :
    r ≤ Q N 24 1 := by
  classical
  rw [Q_eq_card_filter_h1]
  have hsub : (Finset.range r).image rIdx ⊆
      (Finset.range N).filter (fun n => IsSquare (24 * n + 1)) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj_le : j ≤ r - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hidx_le : rIdx j ≤ rIdx (r - 1) := rIdx_strictMono.monotone hj_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨rRoot j, twentyfour_mul_rIdx_add_one j⟩
  calc r = (Finset.range r).card := (Finset.card_range r).symm
    _ = ((Finset.range r).image rIdx).card :=
        (Finset.card_image_of_injective _ rIdx_strictMono.injective).symm
    _ ≤ ((Finset.range N).filter (fun n => IsSquare (24 * n + 1))).card :=
        Finset.card_le_card hsub

private lemma four_le_Q_24_1 {N : ℕ} (hN : 6 ≤ N) : 4 ≤ Q N 24 1 := by
  apply le_Q_24_1_of_rIdx_lt (by omega)
  show rIdx 3 < N
  have : rIdx 3 = 5 := by decide
  omega

private lemma exists_sorted_roots {N q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    ∃ x : Fin (Q N q a) → ℕ,
      StrictMono x ∧
      (∀ i, 1 ≤ x i) ∧
      (∀ i, ∃ n < N, x i * x i = q * n + a) := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (q * n + a))
  have hQ : Q N q a = S.card := Q_eq_card_filter_h1 N q a
  let R : Finset ℕ := S.image (fun n => Nat.sqrt (q * n + a))
  have hinj : Set.InjOn (fun n => Nat.sqrt (q * n + a)) (S : Set ℕ) := by
    intro u hu v hv hEq
    dsimp only at hEq
    obtain ⟨ru, hru⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨rv, hrv⟩ := (Finset.mem_filter.mp hv).2
    have hu2 : Nat.sqrt (q * u + a) * Nat.sqrt (q * u + a) = q * u + a := by
      rw [hru, Nat.sqrt_eq]
    have hv2 : Nat.sqrt (q * v + a) * Nat.sqrt (q * v + a) = q * v + a := by
      rw [hrv, Nat.sqrt_eq]
    rw [hEq] at hu2
    have hmul : q * u = q * v := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
  have hR_card : R.card = Q N q a := by rw [hQ]; exact Finset.card_image_of_injOn hinj
  let emb : Fin (Q N q a) ↪o ℕ := R.orderEmbOfFin hR_card
  refine ⟨emb, emb.strictMono, ?_, ?_⟩
  · intro i
    have hmem : emb i ∈ R := R.orderEmbOfFin_mem hR_card i
    obtain ⟨n, hnS, hxeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hnS).2
    have hsq : emb i * emb i = q * n + a := by rw [← hxeq, hr, Nat.sqrt_eq]
    nlinarith
  · intro i
    have hmem : emb i ∈ R := R.orderEmbOfFin_mem hR_card i
    obtain ⟨n, hnS, hxeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hnS).2
    exact ⟨n, Finset.mem_range.mp (Finset.mem_filter.mp hnS).1, by rw [← hxeq, hr, Nat.sqrt_eq]⟩

private lemma step_two_gap_bound {N q a d : ℕ} (hN : 6 ≤ N) (hq : 1 ≤ q) (ha : 1 ≤ a)
    (hd_pos : 1 ≤ d) (hd_dom : 3 * q ≤ d ^ 2)
    (htwo : ∀ u v w : ℕ, u < v → v < w →
      u * u % q = a % q → v * v % q = a % q → w * w % q = a % q → d ≤ w - u) :
    Q N q a ≤ Q N 24 1 := by
  by_cases hr4 : Q N q a ≤ 4
  · exact le_trans hr4 (four_le_Q_24_1 hN)
  · set r : ℕ := Q N q a
    have hr5 : 5 ≤ r := by omega
    obtain ⟨x, hx_mono, hx_pos, hx_sq⟩ := exists_sorted_roots (N := N) (q := q) (a := a) hq ha
    have hmod : ∀ i : Fin r, x i * x i % q = a % q := by
      intro i
      obtain ⟨n, _, hn⟩ := hx_sq i
      rw [hn, Nat.mul_add_mod]
    have hstep2 : ∀ i : Fin r, ∀ h2 : i.val + 2 < r, d ≤ x ⟨i.val + 2, h2⟩ - x i := by
      intro i h2
      have h1 : i.val + 1 < r := by omega
      exact htwo (x i) (x ⟨i.val + 1, h1⟩) (x ⟨i.val + 2, h2⟩)
        (hx_mono (show i < ⟨i.val + 1, h1⟩ from by simp [Fin.lt_def]))
        (hx_mono (show (⟨i.val + 1, h1⟩ : Fin r) < ⟨i.val + 2, h2⟩ from by simp [Fin.lt_def]))
        (hmod i) (hmod ⟨i.val + 1, h1⟩) (hmod ⟨i.val + 2, h2⟩)
    have hlin : ∀ t : ℕ, ∀ ht : 2 * t < r, x ⟨0, by omega⟩ + d * t ≤ x ⟨2 * t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hprev : 2 * t < r := by omega
        have hih := ih hprev
        have hgap := hstep2 ⟨2 * t, hprev⟩ (by omega)
        have hle_mono : x ⟨2 * t, hprev⟩ ≤ x ⟨2 * (t + 1), ht⟩ :=
          hx_mono.monotone (show (⟨2 * t, hprev⟩ : Fin r) ≤ ⟨2 * (t + 1), ht⟩ from by
            simp [Fin.le_def])
        have hidx_eq : (⟨2 * t + 2, by omega⟩ : Fin r) = ⟨2 * (t + 1), ht⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx_eq] at hgap
        calc x ⟨0, by omega⟩ + d * (t + 1)
            = x ⟨0, by omega⟩ + d * t + d := by ring
          _ ≤ x ⟨2 * t, hprev⟩ + d := by omega
          _ ≤ x ⟨2 * (t + 1), ht⟩ := by omega
    let k : ℕ := (r - 1) / 2
    have hk2 : 2 ≤ k := by omega
    have h2k_lt : 2 * k < r := by omega
    have hx_last : x ⟨0, by omega⟩ + d * k ≤ x ⟨r - 1, by omega⟩ := by
      have h1 := hlin k h2k_lt
      have h2 : x ⟨2 * k, h2k_lt⟩ ≤ x ⟨r - 1, by omega⟩ :=
        hx_mono.monotone (show (⟨2 * k, h2k_lt⟩ : Fin r) ≤ ⟨r - 1, by omega⟩ from by
          simp [Fin.le_def]; omega)
      omega
    obtain ⟨n0, _, hn0⟩ := hx_sq ⟨0, by omega⟩
    obtain ⟨n1, hn1_lt, hn1⟩ := hx_sq ⟨r - 1, by omega⟩
    have hx0_pos : 1 ≤ x ⟨0, by omega⟩ := hx_pos ⟨0, by omega⟩
    have hdiff_sq : d ^ 2 * k ^ 2 + 2 * d * k ≤ q * (N - 1) := by
      have hsq_lb : (x ⟨0, by omega⟩ + d * k) * (x ⟨0, by omega⟩ + d * k) ≤
          x ⟨r - 1, by omega⟩ * x ⟨r - 1, by omega⟩ :=
        Nat.mul_le_mul hx_last hx_last
      have hxn : x ⟨r - 1, by omega⟩ * x ⟨r - 1, by omega⟩ ≤
          x ⟨0, by omega⟩ * x ⟨0, by omega⟩ + q * (N - 1) := by
        rw [hn1, hn0]
        have : n1 ≤ N - 1 := by omega
        nlinarith only [this, hq]
      have h2dk : 2 * d * k ≤ 2 * x ⟨0, by omega⟩ * (d * k) := by
        have hdk : 0 ≤ d * k := Nat.zero_le _
        nlinarith only [hx0_pos, hdk]
      nlinarith only [hsq_lb, hxn, h2dk]
    have hrIdx_ub : 2 * rIdx (r - 1) ≤ 6 * k ^ 2 := by
      have hle : rIdx (r - 1) ≤ rIdx (2 * k + 1) :=
        rIdx_strictMono.monotone (by omega)
      have hodd := two_mul_rIdx_odd k
      nlinarith only [hle, hodd, hk2]
    have hlt_N : rIdx (r - 1) < N := by
      have h1 : 2 * q * rIdx (r - 1) ≤ 6 * q * k ^ 2 := by nlinarith only [hrIdx_ub, hq]
      have h2 : 6 * q * k ^ 2 ≤ 2 * d ^ 2 * k ^ 2 := by nlinarith only [hd_dom]
      have h3 : 0 < 4 * d * k := by nlinarith only [hd_pos, hk2]
      have h4 : 2 * q * rIdx (r - 1) < 2 * q * (N - 1) := by nlinarith only [h1, h2, h3, hdiff_sq]
      have h5 : rIdx (r - 1) < N - 1 := by nlinarith only [h4, hq]
      omega
    exact le_Q_24_1_of_rIdx_lt (by omega) hlt_N

private lemma odd_prime_pow_two_roots {p e a u v w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (hcop : Nat.Coprime (p ^ e) a)
    (huv : u < v) (hvw : v < w)
    (hu : u * u % p ^ e = a % p ^ e) (hv : v * v % p ^ e = a % p ^ e)
    (hw : w * w % p ^ e = a % p ^ e) : p ^ e ≤ w - u := by
  by_contra hlt
  push Not at hlt
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hnot_dvd_pair : ∀ x y : ℕ, x < y → y - x < p ^ e → ¬ (p ^ e ∣ y - x) := by
    intro x y hxy hlt' hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdvd_sum : ∀ x y : ℕ, x < y → y - x < p ^ e →
      x * x % p ^ e = a % p ^ e → y * y % p ^ e = a % p ^ e → p ^ e ∣ y + x := by
    intro x y hxy hlt' hx hy
    have hpe_dvd_prod : p ^ e ∣ (y - x) * (y + x) := by
      have hfact : (y - x) * (y + x) = y * y - x * x := by
        zify [hxy.le, Nat.mul_le_mul hxy.le hxy.le]
        ring
      rw [hfact]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hxy.le hxy.le)).mp (hx.trans hy.symm)
    have hnot_p_both : ¬ (p ∣ y - x ∧ p ∣ y + x) := by
      rintro ⟨h1, h2⟩
      have h2y : p ∣ 2 * y := by
        have heq : (y - x) + (y + x) = 2 * y := by omega
        rw [← heq]
        exact dvd_add h1 h2
      have hpy : p ∣ y := by
        rcases hp.dvd_mul.mp h2y with hp2d | hpy
        · have := Nat.le_of_dvd (by decide) hp2d
          have := hp.two_le
          omega
        · exact hpy
      have hpa : p ∣ a := by
        have hpy2 : p ∣ y * y := dvd_mul_of_dvd_left hpy y
        have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmod_p : (y * y) % p = a % p := by
          calc (y * y) % p = ((y * y) % p ^ e) % p := (Nat.mod_mod_of_dvd _ hp_dvd_pe).symm
            _ = (a % p ^ e) % p := by rw [hy]
            _ = a % p := Nat.mod_mod_of_dvd _ hp_dvd_pe
        have hy0 : (y * y) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hpy2
        exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hpg : p ∣ Nat.gcd (p ^ e) a := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpa
      rw [hcop.gcd_eq_one] at hpg
      have := Nat.le_of_dvd (by decide) hpg
      have := hp.two_le
      omega
    by_cases hp_sub : p ∣ y - x
    · exfalso
      have hcop_add : Nat.Coprime (p ^ e) (y + x) :=
        Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun h => hnot_p_both ⟨hp_sub, h⟩)
      have hdvd_sub : p ^ e ∣ y - x := hcop_add.dvd_of_dvd_mul_right hpe_dvd_prod
      exact hnot_dvd_pair x y hxy hlt' hdvd_sub
    · have hcop_sub : Nat.Coprime (p ^ e) (y - x) :=
        Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hp_sub)
      exact hcop_sub.dvd_of_dvd_mul_left hpe_dvd_prod
  have h1 : p ^ e ∣ v + u := hdvd_sum u v huv (by omega) hu hv
  have h2 : p ^ e ∣ w + u := hdvd_sum u w (by omega) (by omega) hu hw
  have hdiff : p ^ e ∣ w - v := by
    have heq : (w + u) - (v + u) = w - v := by omega
    rw [← heq]
    exact Nat.dvd_sub h2 h1
  exact hnot_dvd_pair v w hvw (by omega) hdiff

private lemma pow_two_ge4_two_roots {e a u v w : ℕ} (he : 4 ≤ e) (hcop : Nat.Coprime (2 ^ e) a)
    (huv : u < v) (hvw : v < w)
    (hu : u * u % 2 ^ e = a % 2 ^ e) (hv : v * v % 2 ^ e = a % 2 ^ e)
    (hw : w * w % 2 ^ e = a % 2 ^ e) : 2 ^ (e - 1) ≤ w - u := by
  by_contra hlt
  push Not at hlt
  have hodd_a : a % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have h2not : ¬ 2 ∣ a := by
      intro h2a
      have hg : 2 ∣ Nat.gcd (2 ^ e) a := Nat.dvd_gcd h2dvd h2a
      rw [hcop.gcd_eq_one] at hg
      exact absurd hg (by decide)
    omega
  have hodd_of : ∀ x : ℕ, x * x % 2 ^ e = a % 2 ^ e → x % 2 = 1 := by
    intro x hx
    have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have hm : (x * x) % 2 = a % 2 := by
      calc (x * x) % 2 = ((x * x) % 2 ^ e) % 2 := (Nat.mod_mod_of_dvd _ h2dvd).symm
        _ = (a % 2 ^ e) % 2 := by rw [hx]
        _ = a % 2 := Nat.mod_mod_of_dvd _ h2dvd
    have hxm : (x * x) % 2 = ((x % 2) * (x % 2)) % 2 := Nat.mul_mod x x 2
    have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide)
    interval_cases h : x % 2 <;> omega
  have hnot_dvd_pair : ∀ x y : ℕ, x < y → y - x < 2 ^ (e - 1) → ¬ (2 ^ (e - 1) ∣ y - x) := by
    intro x y hxy hlt' hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hdvd_sum : ∀ x y : ℕ, x < y → y - x < 2 ^ (e - 1) →
      x * x % 2 ^ e = a % 2 ^ e → y * y % 2 ^ e = a % 2 ^ e → 2 ^ (e - 1) ∣ y + x := by
    intro x y hxy hlt' hx hy
    have hox : x % 2 = 1 := hodd_of x hx
    have hoy : y % 2 = 1 := hodd_of y hy
    have h2e_dvd_prod : 2 ^ e ∣ (y - x) * (y + x) := by
      have hfact : (y - x) * (y + x) = y * y - x * x := by
        zify [hxy.le, Nat.mul_le_mul hxy.le hxy.le]
        ring
      rw [hfact]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hxy.le hxy.le)).mp (hx.trans hy.symm)
    have h2sub : 2 ∣ y - x := by omega
    have h2add : 2 ∣ y + x := by omega
    obtain ⟨s, hs⟩ := h2sub
    obtain ⟨t, ht⟩ := h2add
    have hnot_both_even : s % 2 = 1 ∨ t % 2 = 1 := by omega
    have hpow_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by
      have he1 : e = (e - 1) + 1 := by omega
      conv_lhs => rw [he1, pow_succ, mul_comm]
    have hprod_div : 2 ^ (e - 1) ∣ s * (2 * t) := by
      rw [hs, ht, hpow_eq] at h2e_dvd_prod
      have heq : 2 * s * (2 * t) = 2 * (s * (2 * t)) := by ring
      rw [heq] at h2e_dvd_prod
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2e_dvd_prod
    have hprod_div' : 2 ^ (e - 1) ∣ (2 * s) * t := by
      rw [hs, ht, hpow_eq] at h2e_dvd_prod
      have heq : 2 * s * (2 * t) = 2 * ((2 * s) * t) := by ring
      rw [heq] at h2e_dvd_prod
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2e_dvd_prod
    rcases hnot_both_even with hs_odd | ht_odd
    · have hcop_s : Nat.Coprime (2 ^ (e - 1)) s :=
        Nat.Coprime.pow_left (e - 1) (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
      have hdvd : 2 ^ (e - 1) ∣ 2 * t := hcop_s.dvd_of_dvd_mul_left hprod_div
      rwa [← ht] at hdvd
    · exfalso
      have hcop_t : Nat.Coprime (2 ^ (e - 1)) t :=
        Nat.Coprime.pow_left (e - 1) (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
      have hdvd : 2 ^ (e - 1) ∣ 2 * s := hcop_t.dvd_of_dvd_mul_right hprod_div'
      rw [← hs] at hdvd
      exact hnot_dvd_pair x y hxy hlt' hdvd
  have h1 : 2 ^ (e - 1) ∣ v + u := hdvd_sum u v huv (by omega) hu hv
  have h2 : 2 ^ (e - 1) ∣ w + u := hdvd_sum u w (by omega) (by omega) hu hw
  have hdiff : 2 ^ (e - 1) ∣ w - v := by
    have heq : (w + u) - (v + u) = w - v := by omega
    rw [← heq]
    exact Nat.dvd_sub h2 h1
  exact hnot_dvd_pair v w hvw (by omega) hdiff

private lemma Q_le_Q_24_1_of_two_pow_le8 {N q a : ℕ} (hN : 6 ≤ N) (hq1 : 1 ≤ q) (hq8 : q ≤ 8)
    (ha1 : 1 ≤ a) (h2q : 2 ∣ q) (hcop : Nat.Coprime q a) : Q N q a ≤ Q N 24 1 := by
  by_cases hr4 : Q N q a ≤ 4
  · exact le_trans hr4 (four_le_Q_24_1 hN)
  · set r : ℕ := Q N q a
    have hr5 : 5 ≤ r := by omega
    obtain ⟨x, hx_mono, hx_pos, hx_sq⟩ := exists_sorted_roots (N := N) (q := q) (a := a) hq1 ha1
    have hodd_a : a % 2 = 1 := by
      have h2not : ¬ 2 ∣ a := by
        intro h2a
        have hg : 2 ∣ Nat.gcd q a := Nat.dvd_gcd h2q h2a
        rw [hcop.gcd_eq_one] at hg
        exact absurd hg (by decide)
      omega
    have hx_odd : ∀ i : Fin r, x i % 2 = 1 := by
      intro i
      obtain ⟨n, _, hn⟩ := hx_sq i
      obtain ⟨q', hq'⟩ := h2q
      have hm : (x i * x i) % 2 = 1 := by
        rw [hn, hq', mul_assoc, Nat.mul_add_mod]
        omega
      have hxm : (x i * x i) % 2 = ((x i % 2) * (x i % 2)) % 2 := Nat.mul_mod _ _ 2
      have hlt2 : x i % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : x i % 2 <;> omega
    have hlin : ∀ t : ℕ, ∀ ht : t < r, x ⟨0, by omega⟩ + 2 * t ≤ x ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hprev : t < r := by omega
        have hih := ih hprev
        have hlt : x ⟨t, hprev⟩ < x ⟨t + 1, ht⟩ :=
          hx_mono (show (⟨t, hprev⟩ : Fin r) < ⟨t + 1, ht⟩ from by simp [Fin.lt_def])
        have ho1 := hx_odd ⟨t, hprev⟩
        have ho2 := hx_odd ⟨t + 1, ht⟩
        omega
    have hx_last : x ⟨0, by omega⟩ + 2 * (r - 1) ≤ x ⟨r - 1, by omega⟩ := hlin (r - 1) (by omega)
    obtain ⟨n0, _, hn0⟩ := hx_sq ⟨0, by omega⟩
    obtain ⟨n1, hn1_lt, hn1⟩ := hx_sq ⟨r - 1, by omega⟩
    have hx0_pos : 1 ≤ x ⟨0, by omega⟩ := hx_pos ⟨0, by omega⟩
    set m : ℕ := r - 1
    have hm4 : 4 ≤ m := by omega
    have hdiff_sq : 4 * m ^ 2 + 4 * m ≤ q * (N - 1) := by
      have hsq_lb : (x ⟨0, by omega⟩ + 2 * m) * (x ⟨0, by omega⟩ + 2 * m) ≤
          x ⟨r - 1, by omega⟩ * x ⟨r - 1, by omega⟩ := Nat.mul_le_mul hx_last hx_last
      have hxn : x ⟨r - 1, by omega⟩ * x ⟨r - 1, by omega⟩ ≤
          x ⟨0, by omega⟩ * x ⟨0, by omega⟩ + q * (N - 1) := by
        rw [hn1, hn0]
        have : n1 ≤ N - 1 := by omega
        nlinarith only [this, hq1]
      nlinarith only [hsq_lb, hxn, hx0_pos, hm4]
    have hN_lb : m ^ 2 + m ≤ 2 * (N - 1) := by nlinarith only [hdiff_sq, hq8]
    have hrIdx_ub : 2 * rIdx m ≤ m ^ 2 + m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : m = 2 * k := by omega
        rw [h2k, two_mul_rIdx_even]
        nlinarith only
      · rw [hk, two_mul_rIdx_odd]
        nlinarith only
    apply le_Q_24_1_of_rIdx_lt (by omega)
    show rIdx m < N
    omega

theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_strong_R3.H1 := by
  intro N q a hN ⟨hq1, ha1, hcop, _⟩ hpp
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff q).mp hpp
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he3 : e ≤ 3
    · have hq8 : 2 ^ e ≤ 8 := by
        have : 2 ^ e ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) he3
        omega
      exact Q_le_Q_24_1_of_two_pow_le8 hN hq1 hq8 ha1 (dvd_pow_self 2 (by omega)) hcop
    · have he4 : 4 ≤ e := by omega
      have hdom : 3 * 2 ^ e ≤ (2 ^ (e - 1)) ^ 2 := by
        have h1 : (2 ^ (e - 1)) ^ 2 = 2 ^ (e - 2) * 2 ^ e := by
          rw [sq, ← pow_add, ← pow_add]
          congr 1; omega
        have h2 : 4 ≤ 2 ^ (e - 2) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ e - 2 by omega)
          simpa using this
        rw [h1]
        nlinarith
      exact step_two_gap_bound hN hq1 ha1 (Nat.one_le_pow _ 2 (by decide)) hdom
        (fun u v w huv hvw hu hv hw => pow_two_ge4_two_roots he4 hcop huv hvw hu hv hw)
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hpe3 : 3 ≤ p ^ e := by
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hdom : 3 * p ^ e ≤ (p ^ e) ^ 2 := by nlinarith
    exact step_two_gap_bound hN hq1 ha1 (by omega) hdom
      (fun u v w huv hvw hu hv hw => odd_prime_pow_two_roots hp hp2 he hcop huv hvw hu hv hw)
