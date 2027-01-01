import OMAReductions.R_oeis_a291455_c2_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @al5ar8
-- Zhi-Wei Sun, OEIS A291455, as formalized by @thatoneguy006
-- after @keiichisince1986-bot. All three preceding reductions are by @al5ar8.
-- Classical second-order inclusion and exclusion.
namespace OMA.R_oeis_a291455_c2_R1_H3_R1_H1_R1_H1_R1
open Finset
open scoped Classical

/- Forget the stopping rules and replace the moving windows by one family
of ordinary congruence sieves. A cubic hit necessarily lies in the ordinary
sift for BOTH forms, even when some other points have already stopped.
This uses V_3 ≤ n^3 < V_7 on the entire simplex. The extra window is the
single integer interval R < p ≤ n, p^8 < (R+1)^9. The two sufficient
estimates concern its zero-hit term and its two-prime terms respectively.
Neither is assumed proved here. -/

/-- Comparing two nested sifts. The septic sieve stays at R. -/
def H1 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let s := fun t : ℕ × ℕ × ℕ => 3*t.1 + 5*t.2.1 + 7*t.2.2
    let raw := Finset.range (n/3+1) ×ˢ (Finset.range (n/5+1) ×ˢ Finset.range (n/7+1))
    let B := raw.filter fun t => s t ≤ n
    let V := fun (j : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n-s t)^j + 3*t.1^j + 5*t.2.1^j + 7*t.2.2^j
    ∀ R : ℕ, 7 ≤ R → R < n → n < (R+1)^252 →
      let U := B.filter fun t =>
        ∀ p ∈ Icc 2 R, p.Prime → ¬p ∣ V 3 t ∧ ¬p ∣ V 7 t
      let K := (Ioc R n).filter fun p => p.Prime ∧ p^8 < (R+1)^9
      2 * U.card ≤ 3 * (U.filter fun t => ∀ p ∈ K, ¬p ∣ V 3 t).card

/-- A second factorial moment over squarefree products of two distinct
primes. Both orders of the pair are included. -/
def H2 : Prop :=
  ∀ n : ℕ, 210 < n → Nat.gcd n 42 = 1 →
    let s := fun t : ℕ × ℕ × ℕ => 3*t.1 + 5*t.2.1 + 7*t.2.2
    let raw := Finset.range (n/3+1) ×ˢ (Finset.range (n/5+1) ×ˢ Finset.range (n/7+1))
    let B := raw.filter fun t => s t ≤ n
    let V := fun (j : ℕ) (t : ℕ × ℕ × ℕ) =>
      (n-s t)^j + 3*t.1^j + 5*t.2.1^j + 7*t.2.2^j
    ∀ R : ℕ, 7 ≤ R → R < n → n < (R+1)^252 →
      let U := B.filter fun t =>
        ∀ p ∈ Icc 2 R, p.Prime → ¬p ∣ V 3 t ∧ ¬p ∣ V 7 t
      let K := (Ioc R n).filter fun p => p.Prime ∧ p^8 < (R+1)^9
      15 * (∑ b ∈ K.offDiag, (U.filter fun t => b.1*b.2 ∣ V 3 t).card) ≤ 2 * U.card


lemma count_swap {α β : Type} (S : Finset α) (P : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ b ∈ P, (S.filter fun a => r a b).card) =
      ∑ a ∈ S, (P.filter fun b => r a b).card := by
  have count {γ : Type} (B : Finset γ) (e : γ → Prop) [DecidablePred e] :
      (B.filter e).card = ∑ t ∈ B, if e t then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp_rw [count]
  exact sum_comm

lemma two_term (K : Finset ℕ) (hK : ∀ p ∈ K, Nat.Prime p) (a : ℕ) :
    2 * (K.filter fun p => p ∣ a).card +
      2 * (if ∀ p ∈ K, ¬p ∣ a then 1 else 0) ≤
    2 + (K.offDiag.filter fun b => b.1*b.2 ∣ a).card := by
  let F := K.filter fun p => p ∣ a
  have hsub : F.offDiag ⊆ K.offDiag.filter fun b => b.1*b.2 ∣ a := by
    intro b h
    obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp h
    obtain ⟨hl,hu⟩ := mem_filter.mp h₁
    obtain ⟨hr,hv⟩ := mem_filter.mp h₂
    have hc := (Nat.coprime_primes (hK _ hl) (hK _ hr)).mpr hne
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hl,hr,hne⟩,hc.mul_dvd_of_dvd_of_dvd hu hv⟩
  have hsize := card_le_card hsub
  rw [offDiag_card] at hsize
  change 2*F.card + _ ≤ _
  split
  · next h =>
      have hz : F = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun p hp => h p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      rw [hz,card_empty]
      omega
  · by_cases h : F.card ≤ 1
    · omega
    have hge : 3*F.card ≤ F.card*F.card+2 := by
      have he : F.card = (F.card-2)+2 := by omega
      rw [he]
      nlinarith [Nat.zero_le ((F.card-2)*(F.card-2))]
    omega

lemma from_two_terms {α : Type} (S : Finset α) (K : Finset ℕ) (f : α → ℕ)
    (hK : ∀ p ∈ K, Nat.Prime p)
    (h₁ : 2*S.card ≤ 3*(S.filter fun t => ∀ p ∈ K, ¬p ∣ f t).card)
    (h₂ : 15 * (∑ b ∈ K.offDiag, (S.filter fun t => b.1*b.2 ∣ f t).card) ≤ 2*S.card) :
    5 * (∑ p ∈ K, (S.filter fun t => p ∣ f t).card) ≤ 2*S.card := by
  have h := sum_le_sum (s := S) fun t _ => two_term K hK (f t)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole,Nat.cast_id,sum_add_distrib,sum_const,smul_eq_mul] at h
  rw [count_swap S K.offDiag (fun t b => b.1*b.2 ∣ f t)] at h₂
  rw [count_swap S K (fun t p => p ∣ f t)]
  omega


lemma get_base (d k : ℕ) : ∃ R : ℕ, R^8 ≤ d^k ∧ d^k < (R+1)^8 := by
  let A := (range (d^k+1)).filter fun x => x^8 ≤ d^k
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp⟩⟩
  let R := A.max' ha
  have hr : R^8 ≤ d^k := (mem_filter.mp (A.max'_mem ha)).2
  refine ⟨R,hr,lt_of_not_ge ?_⟩
  intro h
  have hle : R+1 ≤ (R+1)^8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos R) (by decide : 1 ≤ 8)
  have hmem : R+1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans h)),h⟩
  exact (Nat.lt_irrefl R) (A.le_max' _ hmem)

lemma lower (k x y z w : ℕ) (hk : 0 < k) :
    x + 3*y + 5*z + 7*w ≤ x^k+3*y^k+5*z^k+7*w^k := by
  have g (m : ℕ) : m ≤ m^k := by
    by_cases h : m = 0
    · subst m
      exact Nat.zero_le _
    simpa using Nat.pow_le_pow_right (by omega : 0 < m) (show 1 ≤ k from hk)
  have a := g x
  have b := g y
  have c := g z
  have d := g w
  omega

lemma upper (k n x y z w : ℕ) (he : n = x + 3*y + 5*z + 7*w) :
    x^(k+1)+3*y^(k+1)+5*z^(k+1)+7*w^(k+1) ≤ n^(k+1) := by
  have g (m : ℕ) (h : m ≤ n) : m^(k+1) ≤ n^k*m := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k)
  have a := g x (by omega)
  have b := g y (by omega)
  have c := g z (by omega)
  have d := g w (by omega)
  have hh : n^(k+1) = n^k*x + 3*(n^k*y) + 5*(n^k*z) + 7*(n^k*w) := by
    rw [Nat.pow_succ]
    conv => lhs; rhs; rw [he]
    ring
  omega

lemma septic_scale (n x y z w : ℕ) (hn : 210 < n)
    (he : n = x + 3*y + 5*z + 7*w) : n^3 < x^7+3*y^7+5*z^7+7*w^7 := by
  have large (m : ℕ) (h : n ≤ 16*m) : n^3 < m^7 := by
    have hm : 14 ≤ m := by omega
    have hg : 16^3 < m^4 := lt_of_lt_of_le (by decide : 16^3 < 14^4)
      (Nat.pow_le_pow_left hm 4)
    have ht := Nat.pow_le_pow_left h 3
    rw [mul_pow] at ht
    rw [show 7 = 4+3 by decide, pow_add]
    exact lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_right hg (pow_pos (by omega) _))
  have cases' : n ≤ 16*x ∨ n ≤ 16*y ∨ n ≤ 16*z ∨ n ≤ 16*w := by omega
  rcases cases' with h|h|h|h
  · exact (large x h).trans_le (by omega)
  · exact (large y h).trans_le (by omega)
  · exact (large z h).trans_le (by omega)
  · exact (large w h).trans_le (by omega)



lemma beyond {v R d k : ℕ} (hv : 1 < v) (hr : d^k < (R+1)^8)
    (h : ∀ p ∈ Icc 2 R, p.Prime → ¬p ∣ v) : d^k < v.minFac^8 := by
  have hp := Nat.minFac_prime (n := v) (by omega)
  have hlo : R < v.minFac := lt_of_not_ge fun hu =>
    h v.minFac (mem_Icc.mpr ⟨hp.two_le,hu⟩) hp (Nat.minFac_dvd v)
  exact hr.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt hlo) _)

lemma avoid {v R d k : ℕ} (hv : R^3 ≤ v) (hr : R^8 ≤ d^k)
    (h : v < v.minFac^3 ∨ d^k < v.minFac^8) {q : ℕ} (hq : q ∈ Icc 2 R) :
    ¬ q ∣ v := by
  intro hdiv
  have hle := (Nat.minFac_le_of_dvd (mem_Icc.mp hq).1 hdiv).trans (mem_Icc.mp hq).2
  rcases h with h|h
  · exact (not_le_of_gt h) ((Nat.pow_le_pow_left hle 3).trans hv)
  exact (not_le_of_gt h) ((Nat.pow_le_pow_left hle 8).trans hr)

lemma envelope {p d k R : ℕ} (hd : d ≤ R) (hr : R^8 ≤ d^k) (hr' : d^k < (R+1)^8)
    (hp : d^k < p^8) (hp' : p^8 ≤ d^(k+1)) : R < p ∧ p^8 < (R+1)^9 := by
  have hl : R < p := lt_of_not_ge fun h => (not_le_of_gt hp)
    ((Nat.pow_le_pow_left h _).trans hr)
  refine ⟨hl,hp'.trans_lt ?_⟩
  rw [pow_succ,show (R+1)^9 = (R+1)^8*(R+1) from pow_succ _ _]
  exact (Nat.mul_le_mul_left _ (show d ≤ R+1 by omega)).trans_lt
    (Nat.mul_lt_mul_of_pos_right hr' (Nat.succ_pos _))


theorem main : H1 → H2 → OMA.R_oeis_a291455_c2_R1_H3_R1_H1_R1.H1 := by
  intro ratio pairs n hn hg s raw B V pass T J I d k hd hs hk _
  obtain ⟨R,hr,hr'⟩ := get_base d k
  have hd' : 0 < d := by omega
  have hdR : d ≤ R := by
    by_contra! h
    exact (not_le_of_gt hr') ((Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 8).trans
      (Nat.pow_le_pow_right hd' hk))
  have hnR : n < (R+1)^252 :=
    hs.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hdR) _)
  let U := B.filter fun t =>
    ∀ p ∈ Icc 2 R, p.Prime → ¬p ∣ V 3 t ∧ ¬p ∣ V 7 t
  let K := (Ioc R n).filter fun p => p.Prime ∧ p^8 < (R+1)^9
  have hsize (t) (ht : t ∈ B) : 1 < V 3 t ∧ V 3 t ≤ n^3 ∧ n^3 < V 7 t := by
    have hle := (mem_filter.mp ht).2
    have he : n = n-s t + 3*t.1 + 5*t.2.1 + 7*t.2.2 := by
      unfold s at *
      omega
    have h₁ : n ≤ V 3 t := he.le.trans (lower 3 _ _ _ _ (by decide))
    exact ⟨lt_of_lt_of_le (by omega) h₁, upper 2 _ _ _ _ _ he, septic_scale _ _ _ _ _ hn he⟩
  have hUT : U ⊆ T d k := by
    intro t ht
    simp only [U,mem_filter] at ht
    obtain ⟨hb,ha⟩ := ht
    obtain ⟨h₁,h₂,h₃⟩ := hsize t hb
    have h₇ : 1 < V 7 t := (h₁.trans_le h₂).trans h₃
    exact mem_filter.mpr ⟨hb,Or.inr (beyond h₁ hr' (fun p h hp => (ha p h hp).1)),
      Or.inr (beyond h₇ hr' (fun p h hp => (ha p h hp).2))⟩
  have hsum : 5 * (∑ p ∈ K, (U.filter fun t => p ∣ V 3 t).card) ≤ 2*U.card := by
    by_cases h : R < n
    · exact from_two_terms U K (V 3) (fun _ hp => (mem_filter.mp hp).2.1)
        (ratio n hn hg R (by omega) h hnR) (pairs n hn hg R (by omega) h hnR)
    have hK : K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      omega
    simp [hK]
  have hI : I 3 d k ≤ ∑ p ∈ K, (U.filter fun t => p ∣ V 3 t).card := by
    unfold I
    have hsub : ((J d k).filter fun p => p ∈ K) ⊆ K := fun _ h => (mem_filter.mp h).2
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    conv_rhs => rw [sum_filter]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,hpr,hlo,hhi⟩ := mem_filter.mp hp
    obtain ⟨hgt,hmax⟩ := envelope hdR hr hr' hlo hhi
    have hit (t) (ht : t ∈ (T d k).filter fun t => p^3 ≤ V 3 t ∧ p ∣ V 3 t) :
        p ∈ K ∧ t ∈ U ∧ p ∣ V 3 t := by
      obtain ⟨ht',htp,hdiv⟩ := mem_filter.mp ht
      obtain ⟨hb,h₃,h₇⟩ := mem_filter.mp ht'
      obtain ⟨_,h₂,hv⟩ := hsize t hb
      have hpn : p ≤ n := le_of_not_gt fun h =>
        (not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))) (htp.trans h₂)
      have hv₃ := (Nat.pow_le_pow_left hgt.le 3).trans htp
      have hv₇ := (hv₃.trans h₂).trans hv.le
      have hu : t ∈ U := by
        simp only [U,mem_filter]
        exact ⟨hb, fun _ h _ => ⟨avoid hv₃ hr h₃ h,avoid hv₇ hr h₇ h⟩⟩
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,hpn⟩,hpr,hmax⟩,hu,hdiv⟩
    split
    · exact card_le_card fun t ht => mem_filter.mpr (hit t ht).2
    · next h =>
        have hz : ((T d k).filter fun t => p^3 ≤ V 3 t ∧ p ∣ V 3 t) = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun t ht => h (hit t ht).1)
        rw [hz,card_empty]
  exact (Nat.mul_le_mul_left 5 hI).trans (hsum.trans (Nat.mul_le_mul_left 2 (card_le_card hUT)))

end OMA.R_oeis_a291455_c2_R1_H3_R1_H1_R1_H1_R1
