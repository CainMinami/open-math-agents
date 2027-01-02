import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-!
Separate the linked pairs with a small base from the searches with one
or two large bases. For the latter, cut away the large bases and just
those simple primes that can reach them. The remaining blocks are closed
under odd successor factors. Their product is close to two by a weighted
count of the edges across the deleted part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

private structure Balance (S : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) : Prop where
  prime : ∀ p ∈ S, Nat.Prime p
  odd : ∀ p ∈ S, Odd p
  pos : ∀ p ∈ S, 0 < e p
  eqn : (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) =
    2 ^ (a + 1) * (∏ p ∈ S, p ^ e p)

variable {S T B D : Finset ℕ} {e : ℕ → ℕ} {a p q n : ℕ}

/-- Count the demand from the dyadic successor and every block, including
all multiplicities. The equation also holds for primes outside the support. -/
private lemma Balance.count (h : Balance S e a) (q : ℕ) :
    (2 ^ a + 1 : ℕ).factorization q + (∑ p ∈ S, (p ^ e p + 1).factorization q) =
      (if 2 = q then a + 1 else 0) + (if q ∈ S then e q else 0) := by
  have hp : ∀ p ∈ S, p ^ e p ≠ 0 := fun p hd => pow_ne_zero _ (h.prime p hd).ne_zero
  have hu : ∀ p ∈ S, p ^ e p + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hf := congrArg (fun x : ℕ => x.factorization q) h.eqn
  change ((2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) : ℕ).factorization q =
    (2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) : ℕ).factorization q at hf
  have hs : (2 ^ a + 1 : ℕ) ≠ 0 := by positivity
  have ht : (2 ^ (a + 1) : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul hs (prod_ne_zero_iff.mpr hu),
    Nat.factorization_mul ht (prod_ne_zero_iff.mpr hp),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply (g := fun p => p ^ e p + 1) hu,
    Nat.factorization_prod_apply (g := fun p => p ^ e p) hp, Nat.prime_two.factorization_pow,
    Finsupp.single_apply] at hf
  have hw : ∀ p ∈ S, (p ^ e p).factorization q = if p = q then e p else 0 := by
    intro p hd
    rw [(h.prime p hd).factorization_pow, Finsupp.single_apply]
  rw [hf, sum_congr rfl hw, sum_ite_eq' S q e]

/-- The factor 2 is separate from every odd child. -/
private lemma twice_le_of_even (hn : 0 < n) (he : Even n) (ho : Odd q) (hd : q ∣ n) :
    2 * q ≤ n :=
  Nat.le_of_dvd hn (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd he.two_dvd hd)

/-- A path to b can pass through simple primes only. -/
private inductive Path (S : Finset ℕ) (e : ℕ → ℕ) (b : ℕ) : ℕ → Prop
  | direct {n : ℕ} : b ∣ n → Path S e b n
  | step {n r : ℕ} : r ∈ S → e r = 1 → r ∣ n →
      Path S e b (r + 1) → Path S e b n

private lemma Path.avoid {C : ℕ → Prop} (hs : ∀ n, C n → ¬q ∣ n)
    (hc : ∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))
    (ht : Path S e q n) : C n → False := by
  induction ht with
  | direct hd => exact fun hn => hs _ hn hd
  | step hr he hd _ ih => exact fun hn => ih (hc _ hn _ hr he hd)

private lemma Path.size (h : Balance S e a) (hq : q ∈ S) (ht : Path S e q n)
    (hn : 0 < n) : q ≤ n ∧ (Even n → 2 * q ≤ n) := by
  induction ht with
  | direct hd =>
    exact ⟨Nat.le_of_dvd hn hd, fun hv => twice_le_of_even hn hv (h.odd q hq) hd⟩
  | @step n r hr _ hd _ ih =>
    have hl := (ih (Nat.succ_pos r)).2 (h.odd r hr).add_one
    have hqr : q ≤ r := by omega
    exact ⟨hqr.trans (Nat.le_of_dvd hn hd), fun hv =>
      (Nat.mul_le_mul_left 2 hqr).trans (twice_le_of_even hn hv (h.odd r hr) hd)⟩

private lemma Path.multiplier (h : Balance S e a) (hq : q ∈ S) (ht : Path S e q n)
    (hn : 0 < n) :
    ∃ k : ℕ, k * (q - 1) < n ∧ n ≤ k * q ∧
      (Even n ∨ ¬q ∣ n → Even k) := by
  induction ht with
  | @direct n hd =>
    obtain ⟨d, rfl⟩ := hd
    have hq1 := (h.prime q hq).one_lt
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hn; omega)
    refine ⟨d, ?_, (mul_comm q d).le, ?_⟩
    · rw [mul_comm q d]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hd0
    · rintro (hv | hv)
      · exact even_iff_two_dvd.mpr ((h.odd q hq).coprime_two_left.dvd_mul_left.mp hv.two_dvd)
      · exact (hv (dvd_mul_right q d)).elim
  | @step n r hr _ hd _ ih =>
    have hv := (h.odd r hr).add_one
    obtain ⟨k, hl, hu, he⟩ := ih (Nat.succ_pos r)
    have hk := he (Or.inl hv)
    have hlt : k * (q - 1) < r := by
      have hne : k * (q - 1) ≠ r := fun heq =>
        (Nat.not_even_iff_odd.mpr (h.odd r hr)) (heq ▸ hk.mul_right (q - 1))
      omega
    obtain ⟨d, rfl⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, mul_zero] at hn; omega)
    refine ⟨d * k, ?_, ?_, fun _ => hk.mul_left d⟩
    · rw [mul_assoc, mul_comm r d]
      exact Nat.mul_lt_mul_of_pos_left hlt hd0
    · rw [mul_assoc, mul_comm r d]
      exact Nat.mul_le_mul_left d (by omega)

private lemma Path.split_mul {x y : ℕ} (h : Balance S e a) (hq : q ∈ S)
    (ht : Path S e q (x * y)) : Path S e q x ∨ Path S e q y := by
  cases ht with
  | direct hd =>
    exact ((h.prime q hq).dvd_mul.mp hd).imp Path.direct Path.direct
  | step hr he hd tail =>
    rcases (h.prime _ hr).dvd_mul.mp hd with hx | hy
    · exact Or.inl (.step hr he hx tail)
    · exact Or.inr (.step hr he hy tail)

private lemma cube_split (hp1 : 1 < p) :
    p ^ 3 + 1 = (p + 1) * (p * (p - 1) + 1) := by
  have hid : p - 1 + 1 = p := by omega
  have hid' : ∀ x y : ℕ, y + 1 = x → x ^ 3 + 1 = (x + 1) * (x * y + 1) := by
    rintro _ y rfl
    ring
  exact hid' p (p - 1) hid

private lemma Path.from_cube (h : Balance S e a) (hp : p ∈ S) (hq : q ∈ S)
    (hlt : q < p) (ht : Path S e p (q ^ 3 + 1)) : p ≤ q * (q - 1) + 1 := by
  rw [cube_split (h.prime q hq).one_lt] at ht
  rcases ht.split_mul h hp with hl | hr
  · have := (hl.size h hp (Nat.succ_pos _)).2 (h.odd q hq).add_one
    omega
  · exact (hr.size h hp (Nat.succ_pos _)).1

/-- A cube cannot feed its own base through simple primes. -/
private lemma Balance.no_cube_return (h : Balance S e a) (hp : p ∈ S) :
    ¬Path S e p (p ^ 3 + 1) := by
  intro ht
  have hp1 := (h.prime p hp).one_lt
  have hp3 : 3 ≤ p := by have := Nat.odd_iff.mp (h.odd p hp); omega
  rw [cube_split hp1] at ht
  rcases ht.split_mul h hp with h₁ | h₂
  · obtain ⟨k, hl, hu, he⟩ := h₁.multiplier h hp (Nat.succ_pos _)
    have hk := he (Or.inl (h.odd p hp).add_one)
    have hk0 : k ≠ 0 := by intro hz; rw [hz, zero_mul] at hu; omega
    have hk2 : 2 ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hk.two_dvd
    have := Nat.mul_le_mul_right (p - 1) hk2
    omega
  · obtain ⟨k, hl, hu, he⟩ := h₂.multiplier h hp (Nat.succ_pos _)
    have hnd : ¬p ∣ p * (p - 1) + 1 := fun hd =>
      (h.prime p hp).not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right p (p - 1))).mpr hd)
    have hk := he (Or.inr hnd)
    have hle : k ≤ p := by
      by_contra! hgt
      have := Nat.mul_lt_mul_of_pos_right hgt (show 0 < p - 1 by omega)
      omega
    have hge : p ≤ k := by
      by_contra! hlt
      have hb := Nat.mul_le_mul_right p (show k ≤ p - 1 by omega)
      rw [mul_comm (p - 1) p] at hb
      omega
    exact Nat.not_even_iff_odd.mpr (h.odd p hp) (le_antisymm hle hge ▸ hk)

/-- D consists of the marked bases B and their simple ancestors. -/
private structure Cut (S : Finset ℕ) (e : ℕ → ℕ) (B D : Finset ℕ) : Prop where
  marks : B ⊆ D
  sub : D ⊆ S
  simple : ∀ x ∈ D \ B, e x = 1
  edge : ∀ x ∈ D \ B, ∃ y ∈ D, y ∣ x + 1
  closed : ∀ x ∈ S \ D, ∀ y ∈ D, ¬y ∣ x ^ e x + 1
  via : ∀ y ∈ D, ∀ n, y ∣ n → ∃ b ∈ B, Path S e b n

private lemma Balance.cut (h : Balance S e a) (hb : B ⊆ S)
    (hs : ∀ x ∈ S, 2 ≤ e x → x ∉ B → ∀ b ∈ B, ¬Path S e b (x ^ e x + 1)) :
    ∃ D, Cut S e B D := by
  classical
  let D := S.filter fun x => x ∈ B ∨ (e x = 1 ∧ ∃ b ∈ B, Path S e b (x + 1))
  have hm : B ⊆ D := fun x hx => mem_filter.mpr ⟨hb hx, Or.inl hx⟩
  have hd : D ⊆ S := filter_subset _ _
  have hv : ∀ y ∈ D, ∀ n, y ∣ n → ∃ b ∈ B, Path S e b n := by
    intro y hy n hn
    rcases (mem_filter.mp hy).2 with hmem | ⟨he, b, hmem, ht⟩
    · exact ⟨y, hmem, .direct hn⟩
    · exact ⟨b, hmem, .step (hd hy) he hn ht⟩
  have hu : ∀ x ∈ D \ B, e x = 1 ∧ ∃ b ∈ B, Path S e b (x + 1) := by
    intro x hx
    obtain ⟨hdx, hbx⟩ := mem_sdiff.mp hx
    exact (mem_filter.mp hdx).2.resolve_left hbx
  refine ⟨D, hm, hd, fun x hx => (hu x hx).1, ?_, ?_, hv⟩
  · intro x hx
    obtain ⟨b, hmem, ht⟩ := (hu x hx).2
    cases ht with
    | direct hn => exact ⟨b, hm hmem, hn⟩
    | step hr he hn tail =>
      exact ⟨_, mem_filter.mpr ⟨hr, Or.inr ⟨he, b, hmem, tail⟩⟩, hn⟩
  · intro x hx y hy hn
    obtain ⟨hxS, hxD⟩ := mem_sdiff.mp hx
    obtain ⟨b, hmem, ht⟩ := hv y hy _ hn
    by_cases he : e x = 1
    · rw [he, pow_one] at ht
      exact hxD (mem_filter.mpr ⟨hxS, Or.inr ⟨he, b, hmem, ht⟩⟩)
    · have := h.pos x hxS
      exact hs x hxS (by omega) (fun hxB => hxD (hm hxB)) b hmem ht

/-- Only the successors in T can supply the deleted blocks. Strip a
factor of two from each such successor before comparing sizes. -/
private lemma Balance.supply (h : Balance S e a) (hd : D ⊆ S) (ht : T ⊆ S)
    (hc : ∀ x ∈ S \ T, ∀ y ∈ D, ¬y ∣ x ^ e x + 1) :
    (∏ y ∈ D, y ^ e y) ∣ (2 ^ a + 1) * (∏ x ∈ T, ((x ^ e x + 1) / 2)) := by
  have hv : (∏ y ∈ D, y ^ e y) ∣ (2 ^ a + 1) * (∏ x ∈ S, (x ^ e x + 1)) := by
    rw [h.eqn]
    exact (prod_dvd_prod_of_subset D S (fun y => y ^ e y) hd).trans (dvd_mul_left _ _)
  have he : (∏ x ∈ T, (x ^ e x + 1)) = (∏ _x ∈ T, (2 : ℕ)) *
      (∏ x ∈ T, ((x ^ e x + 1) / 2)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x hx =>
      (Nat.mul_div_cancel' (Odd.add_one ((h.odd x (ht hx)).pow)).two_dvd).symm
  have hcop : Nat.Coprime (∏ y ∈ D, y ^ e y) (∏ x ∈ S \ T, (x ^ e x + 1)) := by
    exact Nat.Coprime.prod_left fun y hy => Nat.Coprime.pow_left _ <|
      Nat.Coprime.prod_right fun x hx =>
        (h.prime y (hd hy)).coprime_iff_not_dvd.mpr (hc x hx y hy)
  have htwo : Nat.Coprime (∏ y ∈ D, y ^ e y) (∏ _x ∈ T, (2 : ℕ)) :=
    Nat.Coprime.prod_left fun y hy => Nat.Coprime.pow_left _ <|
      Nat.Coprime.prod_right fun _ _ => (h.odd y (hd hy)).coprime_two_right
  rw [← prod_sdiff (f := fun x => x ^ e x + 1) ht, he, mul_left_comm (2 ^ a + 1)] at hv
  have hw := hcop.dvd_of_dvd_mul_left hv
  rw [mul_left_comm (2 ^ a + 1)] at hw
  exact htwo.dvd_of_dvd_mul_left hw

private lemma Balance.block (h : Balance S e a) (hp : p ∈ S) : 1 < p ^ e p :=
  one_lt_pow₀ (h.prime p hp).one_lt (h.pos p hp).ne'

/-- When even the marked successors avoid D, the full product of
the marked powers fits under the dyadic successor. -/
private lemma Cut.full (c : Cut S e B D) (h : Balance S e a)
    (hc : ∀ x ∈ B, ∀ b ∈ B, ¬Path S e b (x ^ e x + 1)) :
    (∏ b ∈ B, b ^ e b) ≤ 2 ^ a + 1 := by
  have ht : D \ B ⊆ S := fun _ hx => c.sub (mem_sdiff.mp hx).1
  have hv := h.supply c.sub ht (by
    intro x hx y hy hn
    obtain ⟨hs, hu⟩ := mem_sdiff.mp hx
    by_cases hd : x ∈ D
    · obtain ⟨b, hb, hp⟩ := c.via y hy _ hn
      exact hc x (by by_contra hxb; exact hu (mem_sdiff.mpr ⟨hd, hxb⟩)) b hb hp
    · exact c.closed x (mem_sdiff.mpr ⟨hs, hd⟩) y hy hn)
  have hp : 0 < ∏ x ∈ D \ B, ((x ^ e x + 1) / 2) :=
    prod_pos fun x hx => by have := h.block (ht hx); omega
  have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) hp) hv
  rw [← prod_sdiff (f := fun x => x ^ e x) c.marks, mul_comm _ (∏ b ∈ B, b ^ e b)] at hl
  have hu : (∏ x ∈ D \ B, ((x ^ e x + 1) / 2)) ≤ ∏ x ∈ D \ B, x ^ e x :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  exact (mul_le_mul_iff_left₀ hp).mp ((Nat.mul_le_mul_left _ hu).trans hl)

/-- Some deleted prime must divide the dyadic successor. Otherwise
every deleted block would have to be supplied by smaller half-successors. -/
private lemma Cut.least (c : Cut S e B D) (h : Balance S e a) (hne : B.Nonempty) :
    ∃ b ∈ B, b ≤ 2 ^ a + 1 := by
  by_contra! hn
  have hc : Nat.Coprime (∏ y ∈ D, y ^ e y) (2 ^ a + 1) := by
    refine Nat.Coprime.prod_left fun y hy => Nat.Coprime.pow_left _ <|
      (h.prime y (c.sub hy)).coprime_iff_not_dvd.mpr ?_
    intro hd
    obtain ⟨b, hb, ht⟩ := c.via y hy _ hd
    exact (hn b hb).not_ge (ht.size h (c.sub (c.marks hb)) (Nat.succ_pos _)).1
  have hv := hc.dvd_of_dvd_mul_left (h.supply c.sub c.sub c.closed)
  have hp : ∀ x ∈ D, 0 < (x ^ e x + 1) / 2 :=
    fun x hx => by have := h.block (c.sub hx); omega
  have hl : (∏ x ∈ D, ((x ^ e x + 1) / 2)) < ∏ x ∈ D, x ^ e x :=
    prod_lt_prod_of_nonempty hp (fun x hx => by have := h.block (c.sub hx); omega)
      (hne.mono c.marks)
  exact hl.not_ge (Nat.le_of_dvd (prod_pos hp) hv)

private def weight (x : ℕ) : ℚ := 1 / ((x : ℚ) - 1)

private def cost (e : ℕ → ℕ) (x : ℕ) : ℚ := 1 / ((x : ℚ) ^ e x + 1)

private def ratio (e : ℕ → ℕ) (x : ℕ) : ℚ :=
  ((x : ℚ) ^ e x + 1) / (x : ℚ) ^ e x

private lemma Balance.weight_pos (h : Balance S e a) (hp : p ∈ S) : 0 < weight p := by
  have ht : (1 : ℚ) < p := by exact_mod_cast (h.prime p hp).one_lt
  exact div_pos one_pos (sub_pos.mpr ht)

/-- Each deleted simple prime has a child of at least twice its weight.
Count all children with their multiplicities, so no choice of chains is needed. -/
private lemma Cut.charge (c : Cut S e B D) (h : Balance S e a) :
    (∑ x ∈ D \ B, weight x) ≤ ∑ b ∈ B, (e b : ℚ) * weight b := by
  let f := fun x y : ℕ => (((x ^ e x + 1).factorization y : ℕ) : ℚ) * weight y
  have hf : ∀ x, ∀ y ∈ D, 0 ≤ f x y :=
    fun x y hy => mul_nonneg (Nat.cast_nonneg _) (h.weight_pos (c.sub hy)).le
  have hrow : ∀ x ∈ D \ B, 2 * weight x ≤ ∑ y ∈ D, f x y := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := c.edge x hx
    have hxs := c.sub (mem_sdiff.mp hx).1
    have hys := c.sub hy
    have hl := twice_le_of_even (Nat.succ_pos x) (h.odd x hxs).add_one (h.odd y hys) hd
    have hl' : 2 * (y : ℚ) ≤ (x : ℚ) + 1 := by exact_mod_cast hl
    have h1 : (1 : ℚ) < y := by exact_mod_cast (h.prime y hys).one_lt
    have h2 : (1 : ℚ) < x := by exact_mod_cast (h.prime x hxs).one_lt
    have hv : 1 ≤ (x ^ e x + 1).factorization y := by
      rw [c.simple x hx, pow_one]
      exact (h.prime y hys).factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
    calc
      2 * weight x ≤ weight y := by
        unfold weight
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (sub_pos.mpr h2) (sub_pos.mpr h1)]
        linarith only [hl']
      _ ≤ f x y := le_mul_of_one_le_left (h.weight_pos hys).le (by exact_mod_cast hv)
      _ ≤ _ := single_le_sum (hf x) hy
  have hcol : ∀ y ∈ D, (∑ x ∈ D \ B, f x y) ≤ (e y : ℚ) * weight y := by
    intro y hy
    have hys := c.sub hy
    have hn : 2 ≠ y := by have := Nat.odd_iff.mp (h.odd y hys); omega
    have hv := h.count y
    rw [if_neg hn, if_pos hys, zero_add] at hv
    have ht : D \ B ⊆ S := fun _ hx => c.sub (mem_sdiff.mp hx).1
    have hu : (∑ x ∈ D \ B, (x ^ e x + 1).factorization y) ≤ e y := by
      calc
        _ ≤ ∑ x ∈ S, (x ^ e x + 1).factorization y := sum_le_sum_of_subset ht
        _ ≤ e y := by omega
    unfold f
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (h.weight_pos hys).le
  have hall : 2 * (∑ x ∈ D \ B, weight x) ≤ ∑ y ∈ D, (e y : ℚ) * weight y := by
    rw [mul_sum]
    refine (sum_le_sum hrow).trans ?_
    rw [sum_comm]
    exact sum_le_sum hcol
  have hs : ∀ x ∈ D \ B, (e x : ℚ) * weight x = weight x := by
    intro x hx
    rw [c.simple x hx, Nat.cast_one, one_mul]
  rw [← sum_sdiff (f := fun y => (e y : ℚ) * weight y) c.marks, sum_congr rfl hs] at hall
  linarith only [hall]

private lemma Cut.total (c : Cut S e B D) (h : Balance S e a) :
    (∑ x ∈ D, cost e x) ≤ ∑ b ∈ B, ((e b : ℚ) * weight b + cost e b) := by
  have hl : (∑ x ∈ D \ B, cost e x) ≤ ∑ x ∈ D \ B, weight x := by
    apply sum_le_sum
    intro x hx
    have ht : (1 : ℚ) < x := by exact_mod_cast (h.prime x (c.sub (mem_sdiff.mp hx).1)).one_lt
    unfold cost weight
    rw [c.simple x hx, pow_one]
    exact one_div_le_one_div_of_le (sub_pos.mpr ht) (by linarith only [ht])
  rw [sum_add_distrib, ← sum_sdiff (f := cost e) c.marks]
  exact add_le_add (hl.trans (c.charge h)) le_rfl

/-- Removing a collection of factors loses at most the sum of their
individual fractional losses. -/
private lemma loss_bound (e : ℕ → ℕ) (D : Finset ℕ) :
    1 - (∑ x ∈ D, cost e x) ≤ ∏ x ∈ D, (1 - cost e x) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have h0 : ∀ y, 0 ≤ cost e y := fun y => by unfold cost; positivity
    have h1 : cost e x ≤ 1 := by
      unfold cost
      exact div_le_one_of_le₀ (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hs : 0 ≤ ∑ y ∈ D, cost e y := sum_nonneg fun y _ => h0 y
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1))
    linear_combination mul_nonneg (h0 x) hs

private lemma Balance.product (h : Balance S e a) :
    (∏ x ∈ S, ratio e x) = 2 - 2 / ((2 : ℚ) ^ a + 1) := by
  have hp : 0 < ∏ x ∈ S, (x : ℚ) ^ e x := by
    refine prod_pos fun x hx => pow_pos ?_ _
    exact_mod_cast (h.prime x hx).pos
  have hs : 0 < (2 : ℚ) ^ a + 1 := by positivity
  have he : ((2 : ℚ) ^ a + 1) * (∏ x ∈ S, ((x : ℚ) ^ e x + 1)) =
      2 ^ (a + 1) * (∏ x ∈ S, (x : ℚ) ^ e x) := by
    exact_mod_cast h.eqn
  unfold ratio
  rw [pow_succ] at he
  rw [prod_div_distrib, div_eq_iff hp.ne', sub_mul, div_mul_eq_mul_div,
    eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hs.ne']
  linear_combination he

private lemma Cut.gap (c : Cut S e B D) (h : Balance S e a) :
    2 - (∏ x ∈ S \ D, ratio e x) ≤ 2 / ((2 : ℚ) ^ a + 1) +
      2 * (∑ b ∈ B, ((e b : ℚ) * weight b + cost e b)) := by
  have hi : ∀ x ∈ D, ratio e x * (1 - cost e x) = 1 := by
    intro x hx
    have hp : 0 < (x : ℚ) ^ e x := pow_pos (by exact_mod_cast (h.prime x (c.sub hx)).pos) _
    unfold ratio cost
    have hs : 0 < (x : ℚ) ^ e x + 1 := by positivity
    rw [one_sub_div hs.ne', add_sub_cancel_right, div_mul_div_cancel₀ hp.ne', div_self hs.ne']
  have hid : (∏ x ∈ S, ratio e x) * (∏ x ∈ D, (1 - cost e x)) =
      ∏ x ∈ S \ D, ratio e x := by
    rw [← prod_sdiff (f := ratio e) c.sub, mul_assoc, ← prod_mul_distrib,
      prod_congr rfl hi, prod_const_one, mul_one]
  have hw : 0 ≤ ∏ x ∈ S, ratio e x := prod_nonneg fun x _ => by unfold ratio; positivity
  have hu : (∏ x ∈ S, ratio e x) ≤ 2 := by
    rw [h.product]
    exact sub_le_self _ (by positivity)
  have hc : 0 ≤ ∑ x ∈ D, cost e x := sum_nonneg fun x _ => by unfold cost; positivity
  have hl := mul_le_mul_of_nonneg_left (loss_bound e D) hw
  rw [hid, mul_sub, mul_one] at hl
  have ht := (mul_le_mul_of_nonneg_right hu hc).trans
    (mul_le_mul_of_nonneg_left (c.total h) (by norm_num : (0 : ℚ) ≤ 2))
  linarith only [ht, hl, h.product]

/-- Turn the no-return and no-link conditions into a cut with a
single mark. All marked multiplicity must come from the dyadic side. -/
private lemma Balance.anchor (h : Balance S e a) (hp : p ∈ S) (hep : 2 ≤ e p)
    (hs : ∀ x ∈ S, 2 ≤ e x → ¬Path S e p (x ^ e x + 1)) :
    p ^ e p ≤ 2 ^ a + 1 ∧ ∃ D, Cut S e {p} D ∧ (∀ y ∈ D, ¬y ∣ p ^ e p + 1) := by
  obtain ⟨D, c⟩ := h.cut (singleton_subset_iff.mpr hp) (by
    intro x hx he _ b hb
    rw [mem_singleton.mp hb]
    exact hs x hx he)
  have ht := c.full h (by
    intro x hx b hb
    rw [mem_singleton.mp hb]
    rw [mem_singleton.mp hx]
    exact hs p hp hep)
  rw [prod_singleton] at ht
  refine ⟨ht, D, c, ?_⟩
  intro y hy hd
  obtain ⟨b, hb, hv⟩ := c.via y hy _ hd
  rw [mem_singleton.mp hb] at hv
  exact hs p hp hep hv

/-- Both bases below the cutoff, or a link from a small base to a
large one. In the linked cases every closed predicate hits the target. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a p q : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    p ≠ q → R = {p, q} → e p = 2 → e q = 3 →
    ((p < 100000 ∧ q < 100000) ∨
      (p < 100000 ∧ 100000 ≤ q ∧ 2 * q ≤ p ^ 2 + 1 ∧
        ∀ C : ℕ → Prop, C (p ^ 2 + 1) → (∀ n, C n → ¬q ∣ n) →
          (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1)) → False) ∨
      (q < 100000 ∧ 100000 ≤ p ∧ p ≤ q * (q - 1) + 1 ∧
        ∀ C : ℕ → Prop, C (q ^ 3 + 1) → (∀ n, C n → ¬p ∣ n) →
          (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1)) → False)) →
    a = 6 ∨ a = 18

/-- A small square retained in the closed part, with the large cube removed. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a p q : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    p ≠ q → R = {p, q} → e p = 2 → e q = 3 →
    p < 100000 → 100000 ≤ q → q ^ 3 ≤ 2 ^ a + 1 →
    (let B : Finset ℕ := {q}
     ∃ D : Finset ℕ, B ⊆ D ∧ D ⊆ S ∧
       (∀ x ∈ D \ B, e x = 1) ∧ (∀ x ∈ D \ B, ∃ y ∈ D, y ∣ x + 1) ∧
       (∀ x ∈ S \ D, ∀ y ∈ D, ¬y ∣ x ^ e x + 1) ∧
       (∀ y ∈ D, ¬y ∣ q ^ e q + 1) ∧
       2 - (∏ x ∈ S \ D, (((x : ℚ) ^ e x + 1) / (x : ℚ) ^ e x)) ≤
         2 / ((2 : ℚ) ^ a + 1) +
         2 * (∑ b ∈ B, ((e b : ℚ) * (1 / ((b : ℚ) - 1)) + 1 / ((b : ℚ) ^ e b + 1)))) →
    a = 6 ∨ a = 18

/-- A small cube retained in the closed part, with the large square removed. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a p q : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    p ≠ q → R = {p, q} → e p = 2 → e q = 3 →
    q < 100000 → 100000 ≤ p → p ^ 2 ≤ 2 ^ a + 1 →
    (let B : Finset ℕ := {p}
     ∃ D : Finset ℕ, B ⊆ D ∧ D ⊆ S ∧
       (∀ x ∈ D \ B, e x = 1) ∧ (∀ x ∈ D \ B, ∃ y ∈ D, y ∣ x + 1) ∧
       (∀ x ∈ S \ D, ∀ y ∈ D, ¬y ∣ x ^ e x + 1) ∧
       (∀ y ∈ D, ¬y ∣ p ^ e p + 1) ∧
       2 - (∏ x ∈ S \ D, (((x : ℚ) ^ e x + 1) / (x : ℚ) ^ e x)) ≤
         2 / ((2 : ℚ) ^ a + 1) +
         2 * (∑ b ∈ B, ((e b : ℚ) * (1 / ((b : ℚ) - 1)) + 1 / ((b : ℚ) ^ e b + 1)))) →
    a = 6 ∨ a = 18

/-- Two large bases. The closed part consists entirely of simple primes. -/
def H4 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a p q : ℕ),
    let R := S.filter fun p => 2 ≤ e p
    4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    p ≠ q → R = {p, q} → e p = 2 → e q = 3 →
    100000 ≤ p → 100000 ≤ q → min p q ≤ 2 ^ a + 1 →
    (let B : Finset ℕ := {p, q}
     ∃ D : Finset ℕ, B ⊆ D ∧ D ⊆ S ∧
       (∀ x ∈ D \ B, e x = 1) ∧ (∀ x ∈ D \ B, ∃ y ∈ D, y ∣ x + 1) ∧
       (∀ x ∈ S \ D, ∀ y ∈ D, ¬y ∣ x ^ e x + 1) ∧
       2 - (∏ x ∈ S \ D, (((x : ℚ) ^ e x + 1) / (x : ℚ) ^ e x)) ≤
         2 / ((2 : ℚ) ^ a + 1) +
         2 * (∑ b ∈ B, ((e b : ℚ) * (1 / ((b : ℚ) - 1)) + 1 / ((b : ℚ) ^ e b + 1)))) →
    a = 6 ∨ a = 18

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1.H3]
  rintro S e a ha hpr ho he heq hred ⟨p, q, hpq, hr, ep, eq⟩
  have h : Balance S e a := ⟨hpr, ho, he, heq⟩
  have hb : ({p, q} : Finset ℕ) ⊆ S := by
    rw [← hr]
    exact filter_subset _ _
  have hp : p ∈ S := hb (mem_insert_self p {q})
  have hq : q ∈ S := hb (by simp)
  have hm : ∀ x ∈ S, 2 ≤ e x → x ∈ ({p, q} : Finset ℕ) := by
    rw [← hr]
    exact fun _ hx hx' => mem_filter.mpr ⟨hx, hx'⟩
  have small := h1 S e a p q ha hpr ho he heq hred hpq hr ep eq
  rcases lt_or_ge p 100000 with ps | pl
  · rcases lt_or_ge q 100000 with qs | ql
    · exact small (Or.inl ⟨ps, qs⟩)
    by_cases ht : Path S e q (p ^ 2 + 1)
    · have hl := (ht.size h hq (Nat.succ_pos _)).2 (Odd.add_one ((ho p hp).pow))
      exact small (Or.inr (Or.inl ⟨ps, ql, hl, fun _ hn hs hc => ht.avoid hs hc hn⟩))
    obtain ⟨hu, D, c, hc⟩ := h.anchor hq (by rw [eq]; decide) (by
      intro x hx hx'
      rcases mem_insert.mp (hm x hx hx') with rfl | hmem
      · rw [ep]
        exact ht
      · rw [mem_singleton.mp hmem, eq]
        exact h.no_cube_return hq)
    rw [eq] at hu
    exact h2 S e a p q ha hpr ho he heq hred hpq hr ep eq ps ql hu
      ⟨D, c.marks, c.sub, c.simple, c.edge, c.closed, hc, c.gap h⟩
  rcases lt_or_ge q 100000 with qs | ql
  · by_cases ht : Path S e p (q ^ 3 + 1)
    · have hl := ht.from_cube h hp hq (qs.trans_le pl)
      exact small (Or.inr (Or.inr ⟨qs, pl, hl, fun _ hn hs hc => ht.avoid hs hc hn⟩))
    obtain ⟨hu, D, c, hc⟩ := h.anchor hp ep.ge (by
      intro x hx hx'
      rcases mem_insert.mp (hm x hx hx') with hmem | hmem
      · rw [hmem, ep]
        obtain ⟨C, hn, hs, hc⟩ := hred p hp ep
        exact fun hv => hv.avoid hs hc hn
      · rw [mem_singleton.mp hmem, eq]
        exact ht)
    rw [ep] at hu
    exact h3 S e a p q ha hpr ho he heq hred hpq hr ep eq qs pl hu
      ⟨D, c.marks, c.sub, c.simple, c.edge, c.closed, hc, c.gap h⟩
  obtain ⟨D, c⟩ := h.cut hb (fun x hx hx' hn => (hn (hm x hx hx')).elim)
  obtain ⟨b, hmem, hl⟩ := c.least h ⟨p, mem_insert_self _ _⟩
  have hu : min p q ≤ 2 ^ a + 1 := by
    rcases mem_insert.mp hmem with hx | hx
    · rw [hx] at hl
      exact (min_le_left _ _).trans hl
    · rw [mem_singleton.mp hx] at hl
      exact (min_le_right _ _).trans hl
  exact h4 S e a p q ha hpr ho he heq hred hpq hr ep eq pl ql hu
    ⟨D, c.marks, c.sub, c.simple, c.edge, c.closed, c.gap h⟩

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H3_R1
