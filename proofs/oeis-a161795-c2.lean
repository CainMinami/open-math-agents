import OMAStatements.S_oeis_a161795_c2
import Mathlib

namespace W161795
open OMA.S_oeis_a161795_c2

/-- two consecutive pairs with the same end are equal -/
lemma uniq {p p' q : ℕ} (h : Consec p q) (h' : Consec p' q) : p = p' := by
  rcases lt_trichotomy p p' with h1 | h1 | h1
  · exact absurd h'.1 (h.2.2.2 p' h1 h'.2.2.1)
  · exact h1
  · exact absurd h.1 (h'.2.2.2 p h1 h.2.2.1)

lemma bdd (n : ℕ) : BddAbove {g : ℕ | ∃ p q : ℕ, Consec p q ∧ q < (n + 1) ^ 2 ∧ g = q - p} := by
  refine ⟨(n + 1) ^ 2, ?_⟩
  rintro g ⟨p, q, _, h, rfl⟩
  omega

lemma le_lg {n p q : ℕ} (h : Consec p q) (hq : q < (n + 1) ^ 2) : q - p ≤ largestGap n :=
  le_csSup (bdd n) ⟨p, q, h, hq, rfl⟩

lemma c23 : Consec 2 3 := ⟨by norm_num, by norm_num, by norm_num, fun r h1 h2 => by omega⟩

lemma attained {n : ℕ} (hn : 1 ≤ n) : ∃ p q, Consec p q ∧ q < (n + 1) ^ 2 ∧ largestGap n = q - p := by
  have h4 : 3 < (n + 1) ^ 2 := by nlinarith
  have hne : {g : ℕ | ∃ p q : ℕ, Consec p q ∧ q < (n + 1) ^ 2 ∧ g = q - p}.Nonempty :=
    ⟨3 - 2, 2, 3, c23, h4, rfl⟩
  exact Nat.sSup_mem hne (bdd n)

/-- the first pair with gap above G, when there is one, is a record -/
lemma first (G : ℕ) (h : ∃ s r, Consec r s ∧ G < s - r) :
    ∃ r s, Record r s ∧ G < s - r ∧ ∀ r' s', Consec r' s' → G < s' - r' → s ≤ s' := by
  classical
  obtain ⟨r, hr, hG⟩ := Nat.find_spec h
  refine ⟨r, Nat.find h, ⟨hr, fun a b hab hb => ?_⟩, hG, fun a b hab hb => Nat.find_min' h ⟨a, hab, hb⟩⟩
  have := Nat.find_min h hb
  by_contra hc
  exact this ⟨a, hab, by omega⟩

lemma unb (G : ℕ) : ∃ s r, Consec r s ∧ G < s - r := by
  classical
  set F := (G + 2).factorial with hF
  have hF1 : 1 ≤ F := Nat.factorial_pos _
  have comp : ∀ j, 2 ≤ j → j ≤ G + 2 → ¬ (F + j).Prime := by
    intro j h1 h2 hp
    have hd : j ∣ F + j := (Nat.dvd_factorial (by omega) h2).add (dvd_refl j)
    rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
  have ex := Nat.exists_infinite_primes (F + 2)
  obtain ⟨hs1, hs2⟩ := Nat.find_spec ex
  set s := Nat.find ex with hs
  set r := Nat.findGreatest Nat.Prime (F + 1) with hr
  have hr1 : r.Prime := Nat.findGreatest_spec (P := Nat.Prime) (m := 2) (by omega) Nat.prime_two
  have hr2 : r ≤ F + 1 := Nat.findGreatest_le _
  refine ⟨s, r, ⟨hr1, hs2, by omega, fun x h1 h2 hx => ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge x (F + 2) with h | h
    · have := Nat.le_findGreatest (P := Nat.Prime) (show x ≤ F + 1 by omega) hx
      omega
    · exact Nat.find_min ex h2 ⟨h, hx⟩
  · by_contra hc
    exact comp (s - F) (by omega) (by omega) (by rwa [show F + (s - F) = s by omega])

lemma nextEx (p q : ℕ) (h : Record p q) : ∃ p' q', NextRecord p q p' q' := by
  obtain ⟨r, s, h1, h2, h3⟩ := first (q - p) (unb _)
  have hqs : q < s := by
    by_contra hc
    rcases Nat.lt_or_ge s q with h' | h'
    · have := h.2 r s h1.1 h'; omega
    · have e : s = q := by omega
      subst e
      rw [uniq h.1 h1.1] at h2
      omega
  refine ⟨r, s, h, h1, hqs, fun a b hab hb => h3 a b hab.1 ?_⟩
  exact hab.2 p q h.1 hb

lemma recVal (n : ℕ) (hn : 1 ≤ n) : ∃ p q, Record p q ∧ largestGap n = q - p := by
  obtain ⟨p, q, h1, h2, h3⟩ := attained hn
  have hpos : 0 < q - p := by have := h1.2.2.1; omega
  obtain ⟨r, s, g1, g2, g3⟩ := first (q - p - 1) ⟨q, p, h1, by omega⟩
  have hs := g3 p q h1 (by omega)
  have := le_lg g1.1 (lt_of_le_of_lt hs h2)
  exact ⟨r, s, g1, by omega⟩

lemma iff_range {p q p' q' : ℕ} (h : NextRecord p q p' q') (n : ℕ) :
    (1 ≤ n ∧ largestGap n = q - p) ↔ (Nat.sqrt q ≤ n ∧ n < Nat.sqrt q') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpq := h1.1.2.2.1
  have q3 : 1 ≤ Nat.sqrt q := by
    rw [Nat.le_sqrt']; have := h1.1.1.two_le; omega
  have e1 : Nat.sqrt q ≤ n ↔ q < (n + 1) ^ 2 := by rw [← Nat.sqrt_lt', Nat.lt_succ_iff]
  have e2 : n < Nat.sqrt q' ↔ (n + 1) ^ 2 ≤ q' := by rw [← Nat.le_sqrt', Nat.succ_le_iff]
  constructor
  · rintro ⟨hn, hv⟩
    rw [e1, e2]
    constructor
    · by_contra hc
      obtain ⟨r, s, g1, g2, g3⟩ := attained hn
      have := h1.2 r s g1 (by omega)
      omega
    · by_contra hc
      have g1 := le_lg h2.1 (show q' < (n + 1) ^ 2 by omega)
      have g2 := h2.2 p q h1.1 h3
      omega
  · rintro ⟨a1, a2⟩
    have hn : 1 ≤ n := by omega
    rw [e1] at a1; rw [e2] at a2
    refine ⟨hn, ?_⟩
    have g0 := le_lg h1.1 a1
    obtain ⟨r, s, g1, g2, g3⟩ := attained hn
    by_contra hc
    obtain ⟨a, b, f1, f2, f3⟩ := first (q - p) ⟨s, r, g1, by omega⟩
    have hb := f3 r s g1 (by omega)
    have hqb : q < b := by
      by_contra hc'
      rcases Nat.lt_or_ge b q with h' | h'
      · have := h1.2 a b f1.1 h'; omega
      · have e : b = q := by omega
        subst e
        rw [uniq h1.1 f1.1] at f2
        omega
    have := h4 a b f1 hqb
    omega

lemma formula (p q p' q' : ℕ) (h : NextRecord p q p' q') :
    {n : ℕ | 1 ≤ n ∧ largestGap n = q - p}.Finite ∧ mult (q - p) = Nat.sqrt q' - Nat.sqrt q := by
  have e : {n : ℕ | 1 ≤ n ∧ largestGap n = q - p} = ↑(Finset.Ico (Nat.sqrt q) (Nat.sqrt q')) := by
    ext n
    rw [Finset.coe_Ico]
    exact iff_range h n
  constructor
  · rw [e]; exact Finset.finite_toSet _
  · unfold mult
    rw [e, Set.ncard_coe_finset, Nat.card_Ico]

lemma consec_iff (p q : ℕ) : Consec p q ↔ (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r < q, p < r → ¬ r.Prime) :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun r h1 h2 => h.2.2.2 r h2 h1⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, fun r h1 h2 => h.2.2.2 r h2 h1⟩⟩

instance (p q : ℕ) : Decidable (Consec p q) := decidable_of_iff _ (consec_iff p q).symm

lemma recOf {p q : ℕ} (h : Consec p q) (h' : ∀ s < q, ∀ r < s, Consec r s → s - r < q - p) : Record p q :=
  ⟨h, fun r s g1 g2 => h' s g2 r g1.2.2.1 g1⟩

lemma nextOf {p q p' q' : ℕ} (h1 : Record p q) (h2 : Record p' q') (h3 : q < q')
    (h : ∀ s < q', ∀ r < s, Consec r s → s - r ≤ q - p) : NextRecord p q p' q' := by
  refine ⟨h1, h2, h3, fun r s g1 g2 => ?_⟩
  by_contra hc
  have a1 := h s (by omega) r g1.1.2.2.1 g1.1
  have a2 := g1.2 p q h1.1 g2
  omega

lemma r1 : Record 2 3 := recOf (by decide) (by decide)
lemma r2 : Record 3 5 := recOf (by decide) (by decide)
lemma r3 : Record 7 11 := recOf (by decide +kernel) (by decide +kernel)
lemma r4 : Record 23 29 := recOf (by decide +kernel) (by decide +kernel)
lemma r5 : Record 89 97 := recOf (by decide +kernel) (by decide +kernel)

lemma vals : mult 1 = 1 ∧ mult 2 = 1 ∧ mult 4 = 2 ∧ mult 6 = 4 := by
  have m1 := (formula _ _ _ _ (nextOf r1 r2 (by norm_num) (by decide +kernel))).2
  have m2 := (formula _ _ _ _ (nextOf r2 r3 (by norm_num) (by decide +kernel))).2
  have m3 := (formula _ _ _ _ (nextOf r3 r4 (by norm_num) (by decide +kernel))).2
  have m4 := (formula _ _ _ _ (nextOf r4 r5 (by norm_num) (by decide +kernel))).2
  have s3 : Nat.sqrt 3 = 1 := by norm_num
  have s5 : Nat.sqrt 5 = 2 := by norm_num
  have s11 : Nat.sqrt 11 = 3 := by norm_num
  have s29 : Nat.sqrt 29 = 5 := by norm_num
  have s97 : Nat.sqrt 97 = 9 := by norm_num
  rw [s3, s5] at m1; rw [s5, s11] at m2; rw [s11, s29] at m3; rw [s29, s97] at m4
  exact ⟨m1, m2, m3, m4⟩

end W161795

theorem OMA.solution : type_of% @OMA.S_oeis_a161795_c2.main :=
  ⟨W161795.vals, W161795.recVal, W161795.nextEx, W161795.formula⟩
