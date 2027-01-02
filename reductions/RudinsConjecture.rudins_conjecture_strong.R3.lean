import FormalConjectures.Wikipedia.RudinsConjecture

/-
Reduction RudinsConjecture.rudins_conjecture_strong.R3 of Rudin's Strong Conjecture (1960).

This reduction proves unconditionally in `main`:
1. Exact attained-supremum reformulation: for all `N`, `Q N 24 1 = Qmax N` follows from
   `∀ q a, IsNontrivial q a → Q N q a ≤ Q N 24 1` (and conversely, zero over-strengthening).
2. Non-quadratic-residue elimination: whenever `¬ ∃ r : ℕ, r * r % q = a % q`, `Q N q a = 0`.
3. Exact parametrization and superadditivity of squares in `24 * n + 1`:
   `rudinIdx (2k) = (3k^2 + k)/2`, `rudinIdx (2k + 1) = (3k^2 + 5k + 2)/2` satisfy
   `24 * rudinIdx j + 1 = (rudinRoot j)^2` and `rudinIdx j + rudinIdx r ≤ rudinIdx (j + r)`.
   This closes ALL `q = 24` (every `a ≥ 1` coprime to `24`) and ALL `q = 1` (every `a ≥ 2`)
   for all `N ≥ 6` directly inside `main`.

It then splits the remaining nontrivial progressions into three zero-over-strengthening subgoals
using only public Core/Mathlib/`RudinsConjecture` symbols:
- `H1` (proved in `R3.H1`): ALL prime-power common differences `q = p ^ e` (`IsPrimePow q`),
  for all `N ≥ 6` and all `a ≥ 1` coprime to `q`.
- `H2` (proved in `R3.H2`): ALL composite common differences `q` having a dominant prime-power
  factor (`p^e ≥ √(3q)`, `2p^e ≥ √(3q)`, or `2^(e-1) ≥ √(3q)` — covering all `2p^e`, `4p^e`,
  `6p^e` for `p ≥ 5`, `8p^e` for `p^e ≥ 6`, etc.).
- `H3` (open core): composite `q ≠ 24` with quadratic residue `a` and no dominant prime-power
  factor.
-/

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R3

open RudinsConjecture

private def rudinIdx (j : ℕ) : ℕ :=
  if j % 2 = 0 then (3 * (j / 2) ^ 2 + j / 2) / 2
  else (3 * (j / 2) ^ 2 + 5 * (j / 2) + 2) / 2

private def rudinRoot (j : ℕ) : ℕ :=
  if j % 2 = 0 then 6 * (j / 2) + 1 else 6 * (j / 2) + 5

private lemma two_mul_rudinIdx_even (k : ℕ) : 2 * rudinIdx (2 * k) = 3 * k ^ 2 + k := by
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [rudinIdx, if_pos hev, hdiv]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : 3 * (t + t) ^ 2 + (t + t) = 2 * (6 * t ^ 2 + t) := by ring
    rw [h1]; omega
  · have h1 : 3 * (2 * t + 1) ^ 2 + (2 * t + 1) = 2 * (6 * t ^ 2 + 7 * t + 2) := by ring
    rw [h1]; omega

private lemma two_mul_rudinIdx_odd (k : ℕ) : 2 * rudinIdx (2 * k + 1) = 3 * k ^ 2 + 5 * k + 2 := by
  have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [rudinIdx, if_neg hodd, hdiv]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : 3 * (t + t) ^ 2 + 5 * (t + t) + 2 = 2 * (6 * t ^ 2 + 5 * t + 1) := by ring
    rw [h1]; omega
  · have h1 : 3 * (2 * t + 1) ^ 2 + 5 * (2 * t + 1) + 2 = 2 * (6 * t ^ 2 + 11 * t + 5) := by ring
    rw [h1]; omega

private lemma twentyfour_mul_rudinIdx_add_one (j : ℕ) :
    24 * rudinIdx j + 1 = rudinRoot j * rudinRoot j := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    have hidx := two_mul_rudinIdx_even k
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [rudinRoot, if_pos hev, hdiv]
    nlinarith
  · have hidx := two_mul_rudinIdx_odd k
    have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [rudinRoot, if_neg hodd, hdiv]
    nlinarith

private lemma rudinRoot_strictMono : StrictMono rudinRoot := by
  intro i j hij
  dsimp only [rudinRoot]
  split_ifs <;> omega

private lemma rudinIdx_strictMono : StrictMono rudinIdx := by
  intro i j hij
  have hi := twentyfour_mul_rudinIdx_add_one i
  have hj := twentyfour_mul_rudinIdx_add_one j
  have hrt : rudinRoot i < rudinRoot j := rudinRoot_strictMono hij
  nlinarith

private lemma rudinIdx_superadditive (i j : ℕ) :
    rudinIdx i + rudinIdx j ≤ rudinIdx (i + j) := by
  rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h1 : a + a = 2 * a := by omega
    have h2 : b + b = 2 * b := by omega
    have h3 : 2 * a + 2 * b = 2 * (a + b) := by omega
    rw [h1, h2, h3]
    have ha := two_mul_rudinIdx_even a
    have hb := two_mul_rudinIdx_even b
    have hab := two_mul_rudinIdx_even (a + b)
    nlinarith
  · have h1 : a + a = 2 * a := by omega
    have h3 : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by omega
    rw [h1, h3]
    have ha := two_mul_rudinIdx_even a
    have hb := two_mul_rudinIdx_odd b
    have hab := two_mul_rudinIdx_odd (a + b)
    nlinarith
  · have h2 : b + b = 2 * b := by omega
    have h3 : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by omega
    rw [h2, h3]
    have ha := two_mul_rudinIdx_odd a
    have hb := two_mul_rudinIdx_even b
    have hab := two_mul_rudinIdx_odd (a + b)
    nlinarith
  · have h3 : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by omega
    rw [h3]
    have ha := two_mul_rudinIdx_odd a
    have hb := two_mul_rudinIdx_odd b
    have hab := two_mul_rudinIdx_even (a + b + 1)
    nlinarith

private lemma exists_rudinIdx_of_isSquare {m : ℕ} (hsq : IsSquare (24 * m + 1)) :
    ∃ j : ℕ, rudinIdx j = m := by
  obtain ⟨r, hr⟩ := hsq
  have hmod6 : r % 6 = 1 ∨ r % 6 = 5 := by
    have h1 : (r * r) % 6 = 1 := by omega
    have h2 : (r * r) % 6 = ((r % 6) * (r % 6)) % 6 := by
      rw [Nat.mul_mod]
    have hlt : r % 6 < 6 := Nat.mod_lt r (by decide)
    interval_cases h : r % 6 <;> omega
  rcases hmod6 with h1 | h5
  · refine ⟨2 * (r / 6), ?_⟩
    have hrt : rudinRoot (2 * (r / 6)) = r := by
      have hev : (2 * (r / 6)) % 2 = 0 := by omega
      have hdiv : (2 * (r / 6)) / 2 = r / 6 := by omega
      simp only [rudinRoot, if_pos hev, hdiv]
      omega
    have heq := twentyfour_mul_rudinIdx_add_one (2 * (r / 6))
    rw [hrt] at heq
    omega
  · refine ⟨2 * (r / 6) + 1, ?_⟩
    have hrt : rudinRoot (2 * (r / 6) + 1) = r := by
      have hodd : ¬ (2 * (r / 6) + 1) % 2 = 0 := by omega
      have hdiv : (2 * (r / 6) + 1) / 2 = r / 6 := by omega
      simp only [rudinRoot, if_neg hodd, hdiv]
      omega
    have heq := twentyfour_mul_rudinIdx_add_one (2 * (r / 6) + 1)
    rw [hrt] at heq
    omega

private lemma Q_eq_card_filter (N q a : ℕ) :
    Q N q a = ((Finset.range N).filter (fun n => IsSquare (q * n + a))).card := by
  classical
  have hset : {n : ℕ | n < N ∧ IsSquare (q * n + a)} =
      ↑((Finset.range N).filter (fun n => IsSquare (q * n + a))) := by
    ext n
    simp
  rw [Q, hset, Set.ncard_coe_finset]

private lemma Q_le_N (N q a : ℕ) : Q N q a ≤ N := by
  classical
  rw [Q_eq_card_filter]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma le_Q_24_1_of_rudinIdx_lt {N r : ℕ} (hr : 1 ≤ r) (hlt : rudinIdx (r - 1) < N) :
    r ≤ Q N 24 1 := by
  classical
  rw [Q_eq_card_filter]
  have hsub : (Finset.range r).image rudinIdx ⊆
      (Finset.range N).filter (fun n => IsSquare (24 * n + 1)) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj_le : j ≤ r - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hidx_le : rudinIdx j ≤ rudinIdx (r - 1) := rudinIdx_strictMono.monotone hj_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨rudinRoot j, twentyfour_mul_rudinIdx_add_one j⟩
  calc r = (Finset.range r).card := (Finset.card_range r).symm
    _ = ((Finset.range r).image rudinIdx).card :=
        (Finset.card_image_of_injective _ rudinIdx_strictMono.injective).symm
    _ ≤ ((Finset.range N).filter (fun n => IsSquare (24 * n + 1))).card :=
        Finset.card_le_card hsub

private lemma Q_eq_zero_of_not_quad_res {N q a : ℕ}
    (hno : ¬ ∃ r : ℕ, r * r % q = a % q) : Q N q a = 0 := by
  classical
  rw [Q_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ hsq
  obtain ⟨r, hr⟩ := hsq
  apply hno
  refine ⟨r, ?_⟩
  rw [← hr, Nat.mul_add_mod]

private lemma Q_24_le_Q_24_1 {N a : ℕ} (hcop : Nat.Coprime 24 a) :
    Q N 24 a ≤ Q N 24 1 := by
  classical
  by_cases ha1 : a % 24 = 1
  · let c : ℕ := a / 24
    have ha_eq : a = 24 * c + 1 := by omega
    let S : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (24 * n + a))
    have hQ : Q N 24 a = S.card := Q_eq_card_filter N 24 a
    rw [hQ]
    by_cases hS0 : S.card = 0
    · omega
    · have hex : ∀ n ∈ S, ∃ j : ℕ, rudinIdx j = n + c := by
        intro n hn
        have hsq : IsSquare (24 * n + a) := (Finset.mem_filter.mp hn).2
        have heq : 24 * n + a = 24 * (n + c) + 1 := by omega
        rw [heq] at hsq
        exact exists_rudinIdx_of_isSquare hsq
      let φ : ℕ → ℕ := fun n => if h : n ∈ S then Classical.choose (hex n h) else 0
      have hφ_spec : ∀ n ∈ S, rudinIdx (φ n) = n + c := by
        intro n hn
        dsimp only [φ]
        rw [dif_pos hn]
        exact Classical.choose_spec (hex n hn)
      have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
        intro x hx y hy hEq
        have hx' := hφ_spec x hx
        have hy' := hφ_spec y hy
        rw [hEq] at hx'
        omega
      let T : Finset ℕ := S.image φ
      have hT_card : T.card = S.card := Finset.card_image_of_injOn hφ_inj
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      let jmin : ℕ := T.min' hT_ne
      let jmax : ℕ := T.max' hT_ne
      have hT_sub : T ⊆ Finset.Icc jmin jmax := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le T j hj, Finset.le_max' T j hj⟩
      have hspan : T.card ≤ jmax - jmin + 1 := by
        have hle := Finset.card_le_card hT_sub
        rw [Nat.card_Icc] at hle
        omega
      have hjmin_mem : jmin ∈ T := Finset.min'_mem T hT_ne
      have hjmax_mem : jmax ∈ T := Finset.max'_mem T hT_ne
      obtain ⟨nmin, hnminS, hnmin_eq⟩ := Finset.mem_image.mp hjmin_mem
      obtain ⟨nmax, hnmaxS, hnmax_eq⟩ := Finset.mem_image.mp hjmax_mem
      have hmin_val : rudinIdx jmin = nmin + c := hnmin_eq ▸ hφ_spec nmin hnminS
      have hmax_val : rudinIdx jmax = nmax + c := hnmax_eq ▸ hφ_spec nmax hnmaxS
      have hnmax_lt : nmax < N := Finset.mem_range.mp (Finset.mem_filter.mp hnmaxS).1
      have hjle : jmin ≤ jmax := Finset.min'_le T jmax hjmax_mem
      have hstep : rudinIdx jmin + rudinIdx (S.card - 1) ≤ rudinIdx jmax := by
        have hle1 : rudinIdx jmin + rudinIdx (S.card - 1) ≤ rudinIdx (jmin + (S.card - 1)) :=
          rudinIdx_superadditive jmin (S.card - 1)
        have hle2 : rudinIdx (jmin + (S.card - 1)) ≤ rudinIdx jmax :=
          rudinIdx_strictMono.monotone (by omega)
        exact le_trans hle1 hle2
      exact le_Q_24_1_of_rudinIdx_lt (by omega) (by omega)
  · have hno : ¬ ∃ r : ℕ, r * r % 24 = a % 24 := by
      rintro ⟨r, hr⟩
      have hcop_r : Nat.Coprime 24 r := by
        have h1 : Nat.gcd 24 (r * r) = Nat.gcd 24 a := by
          rw [Nat.gcd_rec 24 (r * r), hr, ← Nat.gcd_rec 24 a]
        have hcop_rr : Nat.Coprime 24 (r * r) := by
          rw [Nat.Coprime, h1]
          exact hcop
        exact (Nat.coprime_mul_iff_right.mp hcop_rr).1
      have hmod24 : (r * r) % 24 = ((r % 24) * (r % 24)) % 24 := Nat.mul_mod r r 24
      have hr_cop : Nat.Coprime 24 (r % 24) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
        exact hcop_r
      have hlt : r % 24 < 24 := Nat.mod_lt r (by decide)
      have hsq1 : ((r % 24) * (r % 24)) % 24 = 1 := by
        have hcheck : ∀ x : Fin 24, Nat.Coprime 24 x.val → (x.val * x.val) % 24 = 1 := by decide
        exact hcheck ⟨r % 24, hlt⟩ hr_cop
      omega
    rw [Q_eq_zero_of_not_quad_res hno]
    exact Nat.zero_le _

private lemma Q_1_le_Q_24_1 {N a : ℕ} (hN : 6 ≤ N) (ha : 2 ≤ a) :
    Q N 1 a ≤ Q N 24 1 := by
  classical
  have hQ4 : 4 ≤ Q N 24 1 := by
    apply le_Q_24_1_of_rudinIdx_lt (by omega)
    show rudinIdx 3 < N
    have : rudinIdx 3 = 5 := by decide
    omega
  let S : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (1 * n + a))
  have hQ : Q N 1 a = S.card := Q_eq_card_filter N 1 a
  rw [hQ]
  by_cases hr4 : S.card ≤ 4
  · omega
  · let R : Finset ℕ := S.image (fun n => Nat.sqrt (1 * n + a))
    have hinj : Set.InjOn (fun n => Nat.sqrt (1 * n + a)) (S : Set ℕ) := by
      intro x hx y hy hEq
      dsimp only at hEq
      obtain ⟨rx, hrx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨ry, hry⟩ := (Finset.mem_filter.mp hy).2
      have hx2 : Nat.sqrt (1 * x + a) * Nat.sqrt (1 * x + a) = 1 * x + a := by
        rw [hrx, Nat.sqrt_eq]
      have hy2 : Nat.sqrt (1 * y + a) * Nat.sqrt (1 * y + a) = 1 * y + a := by
        rw [hry, Nat.sqrt_eq]
      rw [hEq] at hx2
      omega
    have hR_card : R.card = S.card := Finset.card_image_of_injOn hinj
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    let xmin : ℕ := R.min' hR_ne
    let xmax : ℕ := R.max' hR_ne
    have hR_sub : R ⊆ Finset.Icc xmin xmax := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le R x hx, Finset.le_max' R x hx⟩
    have hspan : S.card ≤ xmax - xmin + 1 := by
      have hle := Finset.card_le_card hR_sub
      rw [Nat.card_Icc] at hle
      omega
    obtain ⟨nmin, hnminS, hxmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem R hR_ne)
    obtain ⟨nmax, hnmaxS, hxmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem R hR_ne)
    obtain ⟨rmin, hrmin⟩ := (Finset.mem_filter.mp hnminS).2
    obtain ⟨rmax, hrmax⟩ := (Finset.mem_filter.mp hnmaxS).2
    have hxmin_sq : xmin * xmin = nmin + a := by
      dsimp only [xmin]
      rw [← hxmin_eq, hrmin, Nat.sqrt_eq]; omega
    have hxmax_sq : xmax * xmax = nmax + a := by
      dsimp only [xmax]
      rw [← hxmax_eq, hrmax, Nat.sqrt_eq]; omega
    have hnmax_lt : nmax < N := Finset.mem_range.mp (Finset.mem_filter.mp hnmaxS).1
    have hxmin2 : 2 ≤ xmin := by nlinarith only [hxmin_sq, ha]
    set c : ℕ := S.card - 1
    have hc4 : 4 ≤ c := by omega
    have hN_lb : c ^ 2 + 4 * c < N := by
      have hxge : xmin + c ≤ xmax := by
        have hle : xmin ≤ xmax := Finset.min'_le R xmax (Finset.max'_mem R hR_ne)
        omega
      have hsq_lb : (xmin + c) * (xmin + c) ≤ xmax * xmax := Nat.mul_le_mul hxge hxge
      have h4c : 4 * c ≤ 2 * xmin * c := by nlinarith only [hxmin2]
      have hdiff : c ^ 2 + 2 * xmin * c ≤ nmax := by
        nlinarith only [hxmin_sq, hxmax_sq, hsq_lb]
      omega
    have hrudin_ub : 2 * rudinIdx c ≤ (c + 1) ^ 2 := by
      rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h2k : c = 2 * k := by omega
        rw [h2k, two_mul_rudinIdx_even]
        nlinarith only
      · rw [hk, two_mul_rudinIdx_odd]
        nlinarith only
    apply le_Q_24_1_of_rudinIdx_lt (by omega)
    show rudinIdx c < N
    nlinarith only [hN_lb, hrudin_ub, hc4]

private lemma Q_24_1_eq_Qmax_of_le (N : ℕ)
    (hle : ∀ q a : ℕ, IsNontrivial q a → Q N q a ≤ Q N 24 1) :
    Q N 24 1 = Qmax N := by
  apply le_antisymm
  · apply le_csSup
    · refine ⟨N, ?_⟩
      rintro m ⟨q, a, _, rfl⟩
      exact Q_le_N N q a
    · exact ⟨24, 1, isNontrivial_24_1, rfl⟩
  · apply csSup_le
    · exact ⟨Q N 24 1, ⟨24, 1, isNontrivial_24_1, rfl⟩⟩
    · rintro m ⟨q, a, hqa, rfl⟩
      exact hle q a hqa

/-- H1: Rudin's strong conjecture for all prime-power common differences `q = p ^ e`. -/
def H1 : Prop :=
  ∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → IsPrimePow q → Q N q a ≤ Q N 24 1

/-- H2: Rudin's strong conjecture for all composite common differences `q` having a
dominant prime-power factor (`p^e ≥ √(3q)`, `2p^e ≥ √(3q)`, or `2^(e-1) ≥ √(3q)`). -/
def H2 : Prop :=
  ∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a →
    (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧
      ((p ≠ 2 ∧ p ^ e ∣ q ∧ 3 * q ≤ (p ^ e) ^ 2) ∨
       (p ≠ 2 ∧ 2 * p ^ e ∣ q ∧ 3 * q ≤ (2 * p ^ e) ^ 2) ∨
       (p = 2 ∧ 4 ≤ e ∧ 2 ^ e ∣ q ∧ 3 * q ≤ (2 ^ (e - 1)) ^ 2))) →
    Q N q a ≤ Q N 24 1

/-- H3: Open core of Rudin's strong conjecture:
composite common differences `q ≠ 24` with quadratic residue `a` and no dominant prime-power factor. -/
def H3 : Prop :=
  ∀ N q a : ℕ, 6 ≤ N → IsNontrivial q a → 2 ≤ q → q ≠ 24 → ¬ IsPrimePow q →
    (∃ r : ℕ, r * r % q = a % q) →
    ¬ (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧
      ((p ≠ 2 ∧ p ^ e ∣ q ∧ 3 * q ≤ (p ^ e) ^ 2) ∨
       (p ≠ 2 ∧ 2 * p ^ e ∣ q ∧ 3 * q ≤ (2 * p ^ e) ^ 2) ∨
       (p = 2 ∧ 4 ≤ e ∧ 2 ^ e ∣ q ∧ 3 * q ≤ (2 ^ (e - 1)) ^ 2))) →
    Q N q a ≤ Q N 24 1

theorem main : H1 → H2 → H3 → type_of% @RudinsConjecture.rudins_conjecture_strong := by
  intro h1 h2 h3 N hN
  apply Q_24_1_eq_Qmax_of_le
  intro q a hqa
  rcases hqa with ⟨hq1, ha1, hcop, hne11⟩
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have : a = 1 := by omega
      subst this
      exact hne11 rfl
    exact Q_1_le_Q_24_1 hN ha2
  · by_cases hq24 : q = 24
    · subst hq24
      exact Q_24_le_Q_24_1 hcop
    · by_cases hqr : ∃ r : ℕ, r * r % q = a % q
      · by_cases hpp : IsPrimePow q
        · exact h1 N q a hN ⟨hq1, ha1, hcop, hne11⟩ hpp
        · by_cases hdom : ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧
              ((p ≠ 2 ∧ p ^ e ∣ q ∧ 3 * q ≤ (p ^ e) ^ 2) ∨
               (p ≠ 2 ∧ 2 * p ^ e ∣ q ∧ 3 * q ≤ (2 * p ^ e) ^ 2) ∨
               (p = 2 ∧ 4 ≤ e ∧ 2 ^ e ∣ q ∧ 3 * q ≤ (2 ^ (e - 1)) ^ 2))
          · exact h2 N q a hN ⟨hq1, ha1, hcop, hne11⟩ hdom
          · exact h3 N q a hN ⟨hq1, ha1, hcop, hne11⟩ (by omega) hq24 hpp hqr hdom
      · rw [Q_eq_zero_of_not_quad_res hqr]
        exact Nat.zero_le _

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R3
