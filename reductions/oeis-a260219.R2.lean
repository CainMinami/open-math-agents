import OMAStatements.S_oeis_a260219
import Mathlib

/-! Finite local sieves and a correlation of two prime-counting staircases.
The input jump counts primes in a rescaled prime gap. The output jump
detects a prime whose index is n times a prime. -/
-- Credit: @kumagi

namespace OMA.R_oeis_a260219_R2
open Nat Finset
open scoped Classical

/-- A whole progression survives any finite set of local tests. -/
def H1 : Prop :=
  ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c = 1 → (Odd (a+b) ∨ Odd c) →
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ∃ r : ℕ, r < ∏ p ∈ s, p ∧ ∀ j : ℕ, ∀ p ∈ s,
        let x : ℤ := ↑(r + (∏ l ∈ s, l) * j)
        ¬ (p : ℤ) ∣ a*x^2 + b*x + c

/-- Positive correlation for locally unobstructed irreducible quadratics.
Only the two cumulative functions A and B are needed. -/
def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → ¬ IsSquare (b^2 - 4*a*c) →
    (∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ∃ x : ℕ, ∀ p ∈ s, ¬ (p : ℤ) ∣ a*(x : ℤ)^2 + b*x + c) →
    ∀ n : ℕ, 1 ≤ n →
      let A := fun i => primeCounting ((nth Nat.Prime i - 1) / n)
      let B := fun y => primeCounting (primeCounting y / n)
      ∃ N : ℕ, 0 < ∑ i ∈ Icc 1 N,
        let y := (a*(i : ℤ)^2 + b*i + c).toNat
        (A i - A (i-1)) * (B y - B (y-1))
/-- Three evaluations suffice, with a separate check at 2. -/
lemma three {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1)
    (ho : Odd (a+b) ∨ Odd c) {p : ℕ} (hp : Nat.Prime p) :
    ∃ x : ℕ, x ≤ 2 ∧ ¬ (p : ℤ) ∣ a*(x : ℤ)^2 + b*x + c := by
  by_contra! h
  have hc : (p : ℤ) ∣ c := by simpa using h 0 (by decide)
  have hd : (p : ℤ) ∣ a+b := by simpa using (dvd_sub (h 1 (by decide)) hc)
  by_cases he : p = 2
  · subst p
    norm_num at hc hd
    rcases ho with ho|ho
    · exact (Int.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    · exact (Int.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hc)
  have h2 : (p : ℤ) ∣ 2*a := by
    have h' := dvd_sub (dvd_sub (h 2 le_rfl) hc) (dvd_mul_of_dvd_right hd (2 : ℤ))
    rw [show 2*a = a*((2 : ℕ) : ℤ)^2 + b*((2 : ℕ) : ℤ) + c - c - 2*(a+b) by
      push_cast; ring]
    exact h'
  have ha : (p : ℤ) ∣ a := by
    refine ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2).resolve_left ?_
    intro htwo
    have ht : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using htwo)
    exact he ((Nat.dvd_prime Nat.prime_two).mp ht |>.resolve_left hp.ne_one)
  have hb : (p : ℤ) ∣ b := by simpa using dvd_sub hd ha
  have hpc := Int.dvd_gcd (Int.ofNat_dvd.mpr (Int.dvd_gcd ha hb)) hc
  rw [hg] at hpc
  exact hp.not_dvd_one hpc

theorem wheel : H1 := by
  intro a b c hg ho s hs
  choose f hf using fun (p : ℕ) (hp : p ∈ s) => three hg ho (hs p hp)
  let u := fun p => if hp : p ∈ s then f p hp else 0
  have hn : ∀ p ∈ s, p ≠ 0 := fun p hp => (hs p hp).ne_zero
  have hco : Set.Pairwise (↑s : Set ℕ) Nat.Coprime :=
    fun p hp q hq hne => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne
  let r := Nat.chineseRemainderOfFinset u id s hn hco
  refine ⟨r.val, Nat.chineseRemainderOfFinset_lt_prod u id hn hco, ?_⟩
  intro j p hp x
  have e : x ≡ (f p hp : ℤ) [ZMOD (p : ℤ)] := by
    apply Int.natCast_modEq_iff.mpr
    have h : r.val ≡ u p [MOD p] := r.property p hp
    have hz : (∏ l ∈ s, l) * j ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) _)
    simpa [u, hp] using h.add hz
  exact fun h => (hf p hp).2 ((((Int.ModEq.refl a).mul (e.pow 2)).add
    ((Int.ModEq.refl b).mul e)).add (Int.ModEq.refl c) |>.dvd_iff.mp h)
lemma rank_le (u i : ℕ) : primeCounting u ≤ i ↔ u < nth Nat.Prime i :=
  Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime

lemma rank_lt (i u : ℕ) : i < primeCounting u ↔ nth Nat.Prime i ≤ u :=
  lt_iff_not_ge.trans ((rank_le u i).not.trans not_lt)

lemma jump {n : ℕ} (hn : 1 ≤ n) (u v : ℕ) :
    0 < primeCounting (v/n) - primeCounting (u/n) ↔
      ∃ p : ℕ, Nat.Prime p ∧ u < p*n ∧ p*n ≤ v := by
  rw [Nat.sub_pos_iff_lt]
  constructor
  · intro h
    refine ⟨_, Nat.prime_nth_prime (primeCounting (u/n)), ?_,
      (Nat.le_div_iff_mul_le hn).mp ((rank_lt _ _).mp h)⟩
    exact lt_of_not_ge fun hu =>
      not_lt_of_ge ((Nat.le_div_iff_mul_le hn).mpr hu) ((rank_le _ _).mp le_rfl)
  · rintro ⟨p,hp,hu,hv⟩
    let i := Nat.count Nat.Prime p
    have he : nth Nat.Prime i = p := Nat.nth_count hp
    apply lt_of_le_of_lt (b := i)
    · rw [rank_le, he]
      exact lt_of_not_ge fun h => not_lt_of_ge ((Nat.le_div_iff_mul_le hn).mp h) hu
    · rw [rank_lt, he]
      exact (Nat.le_div_iff_mul_le hn).mpr hv

lemma input_jump {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    0 < primeCounting ((nth Nat.Prime i - 1)/n) -
      primeCounting ((nth Nat.Prime (i-1) - 1)/n) ↔
    ∃ p : ℕ, Nat.Prime p ∧ primeCounting (p*n) = i := by
  rw [jump hn]
  apply exists_congr
  intro p
  refine and_congr_right fun _ => ?_
  have h₁ := (Nat.prime_nth_prime i).two_le
  have h₀ := (Nat.prime_nth_prime (i-1)).two_le
  have h₂ := rank_lt (i-1) (p*n)
  have h₃ := rank_le (p*n) i
  omega

lemma output_jump {n : ℕ} (hn : 1 ≤ n) (z : ℤ) :
    0 < primeCounting (primeCounting z.toNat / n) -
      primeCounting (primeCounting (z.toNat-1) / n) ↔
    ∃ q : ℕ, Nat.Prime q ∧ z = (nth Nat.Prime (q*n-1) : ℤ) := by
  rw [jump hn]
  apply exists_congr
  intro q
  refine and_congr_right fun hq => ?_
  have h₀ : 0 < q*n := Nat.mul_pos hq.pos hn
  have h₁ := (Nat.prime_nth_prime (q*n-1)).two_le
  have h₂ := rank_lt (q*n-1) z.toNat
  have h₃ := rank_le (z.toNat-1) (q*n-1)
  omega
/-- Exact finite cutoff, with no sign or coprimality assumptions on F. -/
theorem correlation {n : ℕ} (hn : 1 ≤ n) (F : ℕ → ℤ) (N : ℕ) :
    let A := fun i => primeCounting ((nth Nat.Prime i - 1) / n)
    let B := fun y => primeCounting (primeCounting y / n)
    (0 < ∑ i ∈ Icc 1 N, (A i - A (i-1)) *
      (B (F i).toNat - B ((F i).toNat-1))) ↔
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ primeCounting (p*n) ≤ N ∧
      F (primeCounting (p*n)) = (nth Nat.Prime (q*n-1) : ℤ) := by
  intro A B
  let g := fun i => (A i - A (i-1)) * (B (F i).toNat - B ((F i).toNat-1))
  constructor
  · intro h
    obtain ⟨i,hi,hm⟩ : ∃ i ∈ Icc 1 N, 0 < g i := by
      by_contra! hz
      have z : ∑ i ∈ Icc 1 N, g i = 0 :=
        sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hz i hi)
      exact (ne_of_gt h) z
    obtain ⟨hi,hN⟩ := mem_Icc.mp hi
    have hA : 0 < A i - A (i-1) := Nat.pos_of_mul_pos_right hm
    have hB : 0 < B (F i).toNat - B ((F i).toNat-1) := Nat.pos_of_mul_pos_left hm
    obtain ⟨p,hp,rfl⟩ := (input_jump hn hi).mp hA
    obtain ⟨q,hq,e⟩ := (output_jump hn _).mp hB
    exact ⟨p,q,hp,hq,hN,e⟩
  · rintro ⟨p,q,hp,hq,hN,e⟩
    have hi : 1 ≤ primeCounting (p*n) := by
      apply (rank_lt 0 _).mpr
      rw [Nat.nth_prime_zero_eq_two]
      exact hp.two_le.trans (by simpa using Nat.mul_le_mul_left p hn)
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨_, mem_Icc.mpr ⟨hi,hN⟩, Nat.mul_pos ?_ ?_⟩
    · exact (input_jump hn hi).mpr ⟨p,hp,rfl⟩
    · exact (output_jump hn _).mpr ⟨q,hq,e⟩
/-- Conversely, avoiding even singleton sets forces the two original
coefficient conditions. -/
lemma necessary {a b c : ℤ}
    (h : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      ∃ x : ℕ, ∀ p ∈ s, ¬ (p : ℤ) ∣ a*(x : ℤ)^2 + b*x + c) :
    Int.gcd (Int.gcd a b) c = 1 ∧ (Odd (a+b) ∨ Odd c) := by
  have single (p : ℕ) (hp : Nat.Prime p) :
      ∃ x : ℕ, ¬ (p : ℤ) ∣ a*(x : ℤ)^2 + b*x + c := by
    obtain ⟨x,hx⟩ := h {p} (by simpa)
    exact ⟨x,hx p (mem_singleton_self p)⟩
  constructor
  · by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨x,hx⟩ := single p hp
    have hd' := Int.ofNat_dvd.mpr hd
    have ht := dvd_trans hd' (Int.gcd_dvd_left _ _)
    have ha := dvd_trans ht (Int.gcd_dvd_left a b)
    have hb := dvd_trans ht (Int.gcd_dvd_right a b)
    have hc := dvd_trans hd' (Int.gcd_dvd_right _ _)
    exact hx (dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)) hc)
  · obtain ⟨x,hx⟩ := single 2 Nat.prime_two
    push_cast at hx
    by_contra! ho
    have he : Even (a+b) := by simpa [← Int.not_even_iff_odd] using ho.1
    have hc : Even c := by simpa [← Int.not_even_iff_odd] using ho.2
    have ht : Even ((x : ℤ) * (x-1)) := by
      rcases Int.even_or_odd (x : ℤ) with h|h
      · exact h.mul_right _
      · exact Even.mul_left (h.sub_odd (by decide : Odd (1 : ℤ))) _
    apply hx
    rw [← even_iff_two_dvd, show a*(x : ℤ)^2 + b*x + c =
      a*(x*(x-1 : ℤ)) + (a+b)*x + c by ring]
    exact ((ht.mul_left a).add (he.mul_right _)).add hc
/-- The n = 1 case for all coefficients goes much further than a single
prime value. Translating the argument forces prime-indexed prime values
at arbitrarily large inputs. This implication is conditional on H2. -/
theorem unbounded (h : H2) (a b c : ℤ) (ha : 0 < a)
    (hg : Int.gcd (Int.gcd a b) c = 1) (ho : Odd (a+b) ∨ Odd c)
    (hd : ¬ IsSquare (b^2 - 4*a*c)) (t : ℕ) :
    ∃ i q : ℕ, t ≤ i ∧ Nat.Prime q ∧
      a*(i : ℤ)^2 + b*i + c = (nth Nat.Prime (q-1) : ℤ) := by
  let d := 2*a*t + b
  let e := a*(t : ℤ)^2 + b*t + c
  have he (x : ℕ) : a*(x : ℤ)^2 + d*x + e =
      a*((↑(x+t) : ℤ))^2 + b*(↑(x+t) : ℤ) + c := by
    dsimp [d,e]
    ring
  have hdisc : ¬ IsSquare (d^2 - 4*a*e) := by
    rwa [show d^2 - 4*a*e = b^2 - 4*a*c by dsimp [d,e]; ring]
  have hw (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      ∃ x : ℕ, ∀ p ∈ s, ¬ (p : ℤ) ∣ a*(x : ℤ)^2 + d*x + e := by
    obtain ⟨r,_,hr⟩ := wheel a b c hg ho s hs
    have hm : 1 ≤ ∏ l ∈ s, l := Finset.prod_pos fun l hl => (hs l hl).pos
    have hle : t ≤ r + (∏ l ∈ s, l) * t :=
      le_trans (by simpa using Nat.mul_le_mul_right t hm) (Nat.le_add_left _ _)
    refine ⟨r + (∏ l ∈ s, l) * t - t, fun p hp => ?_⟩
    rw [he, Nat.sub_add_cancel hle]
    exact hr t p hp
  obtain ⟨N,hN⟩ := h a d e ha hdisc hw 1 le_rfl
  obtain ⟨p,q,_,hq,_,hv⟩ := (correlation (n := 1) le_rfl
    (fun i => a*(i : ℤ)^2 + d*i + e) N).mp hN
  refine ⟨primeCounting (p*1) + t,q,Nat.le_add_left _ _,hq,?_⟩
  rw [← he,hv,mul_one q]
theorem converse (h : type_of% @OMA.S_oeis_a260219.main) : H2 := by
  intro a b c ha hd hw n hn A B
  obtain ⟨hg,ho⟩ := necessary hw
  obtain ⟨p,q,hp,hq,e⟩ := h.2 a b c ha hg ho hd n hn
  refine ⟨primeCounting (p*n), (correlation hn
    (fun i => a*(i : ℤ)^2 + b*i + c) _).mpr ?_⟩
  exact ⟨p,q,hp,hq,le_rfl,e⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260219.main := by
  intro h1 h2
  have general (a b c : ℤ) (ha : 0 < a) (hg : Int.gcd (Int.gcd a b) c = 1)
      (ho : Odd (a+b) ∨ Odd c) (hd : ¬ IsSquare (b^2 - 4*a*c)) (n : ℕ) (hn : 1 ≤ n) :
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a * (primeCounting (p*n) : ℤ)^2 +
        b * primeCounting (p*n) + c = (nth Nat.Prime (q*n-1) : ℤ) := by
    obtain ⟨N,hN⟩ := h2 a b c ha hd (fun s hs => by
      obtain ⟨r,_,hr⟩ := h1 a b c hg ho s hs
      exact ⟨r,by simpa using hr 0⟩) n hn
    obtain ⟨p,q,hp,hq,_,e⟩ := (correlation hn
      (fun i => a*(i : ℤ)^2 + b*i + c) N).mp hN
    exact ⟨p,q,hp,hq,e⟩
  refine ⟨?_,general⟩
  intro n hn
  have hd : ¬ IsSquare ((0 : ℤ)^2 - 4*1*1) := by
    rintro ⟨u,hu⟩
    nlinarith [sq_nonneg u]
  obtain ⟨p,q,hp,hq,e⟩ := general 1 0 1 (by decide) (by decide)
    (Or.inr (by decide)) hd n hn
  refine ⟨p,q,hp,hq,?_⟩
  norm_num at e
  exact_mod_cast e
end OMA.R_oeis_a260219_R2

