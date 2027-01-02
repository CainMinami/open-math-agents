import OMAStatements.S_oeis_a249113

-- Reduction oeis-a249113.R2 of A249113: Take n and successively add 1, 2, ..., a(n) until reaching a prime for the third time.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a249113_R2

/-!
Take a window of x^5 positive indices. Sieve the shifted triangular
numbers first to x², then to x⁴. Write R and S for the surviving counts.

Every composite in the second set factors as a × b with x⁴ < a ≤ b.
The product determines the index via 8(ab - n) + 1 = (2k + 1)².
For an upper bound it suffices to count pairs whose factors pass just
the first sieve. Counting extra pairs for the same product is harmless.

Both estimates are open. Combined, they would leave at least
S - R/3 prime values in one window, and this difference is at least three.
-/

open Finset

/-- For each starting point, find one window in which raising the
sieving limit from x² to x⁴ leaves at least a third of the first count plus three. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, 4 ≤ x ∧ n ≤ x^5 ∧
    ((Ioc 0 (x^5)).filter fun k : ℕ => x^2 < (n + k * (k + 1) / 2).minFac).card + 9 ≤
      3 * ((Ioc 0 (x^5)).filter fun k : ℕ => x^4 < (n + k * (k + 1) / 2).minFac).card

/-- Bound the number of pairs (a,b) for which 8(ab - n) + 1 is a square.
Both factors are sieved only to x². They may themselves be composite. -/
def H2 : Prop :=
  ∀ n x : ℕ, 1 ≤ n → 4 ≤ x → n ≤ x^5 →
    3 * ((Ioc (x^4) (x^5) ×ˢ Ioc (x^4) (x^6)).filter fun w : ℕ × ℕ =>
      w.1 ≤ w.2 ∧ x^2 < w.1.minFac ∧ x^2 < w.2.minFac ∧
      w.1 * w.2 ≤ n + x^5 * (x^5 + 1) / 2 ∧
      (Nat.sqrt (8 * (w.1 * w.2 - n) + 1))^2 = 8 * (w.1 * w.2 - n) + 1).card ≤
      ((Ioc 0 (x^5)).filter fun k : ℕ => x^2 < (n + k * (k + 1) / 2).minFac).card

lemma twice_triangular (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [ha, ← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  · rw [ha, show 2 * a + 1 + 1 = 2 * (a + 1) by ring,
      show (2 * a + 1) * (2 * (a + 1)) = 2 * ((2 * a + 1) * (a + 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]

lemma recover (n k : ℕ) :
    8 * ((n + k * (k + 1) / 2) - n) + 1 = (2 * k + 1)^2 := by
  rw [Nat.add_sub_cancel_left]
  nlinarith [twice_triangular k]

lemma hit_inj (n : ℕ) : Function.Injective (fun k : ℕ => n + k * (k + 1) / 2) := by
  intro i j e
  change n + i * (i + 1) / 2 = n + j * (j + 1) / 2 at e
  have he := recover n i
  rw [e, recover] at he
  rcases lt_trichotomy i j with h | h | h
  · nlinarith
  · exact h
  · nlinarith

lemma rough_factor (f a y : ℕ) (ha : 1 < a) (hd : a ∣ f)
    (hr : y < f.minFac) : y < a.minFac := by
  apply hr.trans_le
  exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : a ≠ 1)).two_le
    ((Nat.minFac_dvd _).trans hd)

/-- The two factors fit in the counting rectangle since the product is at most x^10. -/
lemma big_factor (x n k : ℕ) (hx : 4 ≤ x) (hn : 1 ≤ n) (hnx : n ≤ x^5)
    (hk : k ≤ x^5) (hr : x^4 < (n + k * (k + 1) / 2).minFac)
    (hc : ¬ Nat.Prime (n + k * (k + 1) / 2)) :
    let f := n + k * (k + 1) / 2
    let a := f.minFac
    let b := f / a
    x^4 < a ∧ a ≤ x^5 ∧ x^4 < b ∧ b ≤ x^6 ∧ a ≤ b ∧
      x^2 < a.minFac ∧ x^2 < b.minFac ∧ a * b ≤ n + x^5 * (x^5 + 1) / 2 ∧
      (Nat.sqrt (8 * (a * b - n) + 1))^2 = 8 * (a * b - n) + 1 := by
  intro f a b
  have hf : 0 < f := by
    unfold f
    omega
  have hmul : a * b = f := Nat.mul_div_cancel' (Nat.minFac_dvd f)
  have hab : a ≤ b := Nat.minFac_le_div hf hc
  have ha : x^4 < a := hr
  have hfour : 0 < x^4 := by positivity
  have hy : x^2 < f.minFac := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 2 ≤ 4)) hr
  have hbound : f ≤ n + x^5 * (x^5 + 1) / 2 :=
    Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul hk (Nat.succ_le_succ hk))) _
  have hlim : 3 ≤ x^5 := by
    have : x^1 ≤ x^5 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at this
    omega
  have hfmax : a * b ≤ x^5 * x^5 := by
    rw [hmul]
    have hz : 3 * x^5 ≤ x^5 * x^5 := Nat.mul_le_mul_right _ hlim
    nlinarith [Nat.div_mul_le_self (x^5 * (x^5 + 1)) 2]
  have ha' : a ≤ x^5 := by nlinarith
  have hb' : b ≤ x^6 := by
    apply Nat.le_of_mul_le_mul_left _ hfour
    calc
      _ ≤ a * b := Nat.mul_le_mul_right _ ha.le
      _ ≤ _ := hfmax.trans (le_of_eq (by ring))
  refine ⟨ha, ha', ha.trans_le hab, hb', hab, rough_factor f a _ (by omega)
    ⟨b, hmul.symm⟩ hy, rough_factor f b _ (by omega) ⟨a, hmul.symm.trans (mul_comm a b)⟩ hy,
    hmul.le.trans hbound, ?_⟩
  rw [hmul]
  unfold f
  rw [recover, pow_two (2 * k + 1), Nat.sqrt_eq, pow_two]

lemma three_of_card (s : Finset ℕ) (h : 3 ≤ s.card) :
    ∃ i j k, i ∈ s ∧ j ∈ s ∧ k ∈ s ∧ i < j ∧ j < k := by
  let i : Fin s.card := ⟨0, by omega⟩
  let j : Fin s.card := ⟨1, by omega⟩
  let k : Fin s.card := ⟨2, by omega⟩
  exact ⟨_, _, _, s.orderEmbOfFin_mem rfl i, s.orderEmbOfFin_mem rfl j,
    s.orderEmbOfFin_mem rfl k,
    (s.orderEmbOfFin rfl).strictMono (show i < j from Fin.mk_lt_mk.mpr (by decide)),
    (s.orderEmbOfFin rfl).strictMono (show j < k from Fin.mk_lt_mk.mpr (by decide))⟩

/-- Map a surviving composite to its least factor and complementary factor. -/
lemma count_pairs (x n : ℕ) (hx : 4 ≤ x) (hn : 1 ≤ n) (hnx : n ≤ x^5) :
    (((Ioc 0 (x^5)).filter fun k : ℕ => x^4 < (n + k * (k + 1) / 2).minFac).filter
      fun k => ¬ Nat.Prime (n + k * (k + 1) / 2)).card ≤
    ((Ioc (x^4) (x^5) ×ˢ Ioc (x^4) (x^6)).filter fun w : ℕ × ℕ =>
      w.1 ≤ w.2 ∧ x^2 < w.1.minFac ∧ x^2 < w.2.minFac ∧
      w.1 * w.2 ≤ n + x^5 * (x^5 + 1) / 2 ∧
      (Nat.sqrt (8 * (w.1 * w.2 - n) + 1))^2 = 8 * (w.1 * w.2 - n) + 1).card := by
  let f := fun k : ℕ => n + k * (k + 1) / 2
  let g := fun k : ℕ => ((f k).minFac, f k / (f k).minFac)
  refine card_le_card_of_injOn g ?_ ?_
  · intro k hk
    obtain ⟨hs, hc⟩ := mem_filter.mp hk
    obtain ⟨hi, hr⟩ := mem_filter.mp hs
    obtain ⟨ha, ha', hb, hb', hab, h1, h2, h3, h4⟩ :=
      big_factor x n k hx hn hnx (mem_Ioc.mp hi).2 hr hc
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ioc.mpr ⟨ha, ha'⟩, mem_Ioc.mpr ⟨hb, hb'⟩⟩, hab, h1, h2, h3, h4⟩
  · have prod (k : ℕ) : (g k).1 * (g k).2 = f k :=
      Nat.mul_div_cancel' (Nat.minFac_dvd (f k))
    intro i _ j _ hij
    apply hit_inj n
    change f i = f j
    rw [← prod i, ← prod j, hij]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249113.main := by
  intro h1 h2 n hn
  obtain ⟨x, hx, hnx, hs⟩ := h1 n hn
  have hb := h2 n x hn hx hnx
  let s := ((Ioc 0 (x^5)).filter fun k : ℕ => x^4 < (n + k * (k + 1) / 2).minFac)
  let hit := fun k : ℕ => Nat.Prime (n + k * (k + 1) / 2)
  have hc := count_pairs x n hx hn hnx
  have hcard : 3 ≤ (s.filter hit).card := by
    have total := card_filter_add_card_filter_not (s := s) hit
    unfold s hit at *
    omega
  obtain ⟨i, j, k, hi, hj, hk, hij, hjk⟩ := three_of_card _ hcard
  exact ⟨i, j, k, (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hi).1).1).1,
    hij, hjk, (mem_filter.mp hi).2, (mem_filter.mp hj).2, (mem_filter.mp hk).2⟩

end OMA.R_oeis_a249113_R2
