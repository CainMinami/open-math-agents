import OMAReductions.R_oeis_a222114_R1_H1_R1
import Mathlib

/-!
# Excluding even moduli by local image sizes and prime pairs

Each coprime factorization gives a separate restriction on the number of
available residue classes. A counterexample needs room for all primes up
to the modulus and at least one more. Only moduli passing every such test
need a prime-pair construction. The choices of prime pairs build on the Bounds222114 checkpoint by worker k.
-/

namespace OMA.R_oeis_a222114_R1_H1_R1_H2_R1
open OMA.S_oeis_a222114 OMA.R_oeis_a222114_R1 Finset

/-- The number of quadratic residues of the form 6i(i+1) is bounded
by multiplying the local bounds over any coprime factorization. -/
def H1 : Prop := ∀ l : List ℕ, 0 < l.prod → l.Pairwise Nat.Coprime →
    ((range l.prod).image (fun i => 6*i*(i+1) % l.prod)).card ≤
      (l.map (fun d => min ((d+1)/2) (d/Nat.gcd 12 d))).prod

/-- For even half-moduli a single difference suffices when neither
    immediate predecessor supplies a prime. -/
def H2 : Prop := ∀ r : ℕ, Even r →
    ¬ (r-1).Prime → ¬ (2*r-1).Prime →
    (∀ l : List ℕ, l.prod = 2*r → l.Pairwise Nat.Coprime →
      max 33 (Nat.primeCounting (2*r)+1) ≤
        (l.map (fun d => min ((d+1)/2) (d/Nat.gcd 12 d))).prod) →
    ∃ a ∈ Ioc 2 r, a.Prime ∧ (a+r).Prime

/-- For odd half-moduli either of two even sums suffices. -/
def H3 : Prop := ∀ r : ℕ, Odd r →
    ¬ (r+2).Prime → ¬ (2*r-1).Prime →
    (∀ l : List ℕ, l.prod = 2*r → l.Pairwise Nat.Coprime →
      max 33 (Nat.primeCounting (2*r)+1) ≤
        (l.map (fun d => min ((d+1)/2) (d/Nat.gcd 12 d))).prod) →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 2 < a ∧ a < b ∧ b ≤ 2*r ∧
      (a+b = r+1 ∨ a+b = 3*r+1)

lemma index_of_prime {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (h : p ≤ pr n) :
    ∃ i ∈ Set.Icc 1 n, pr i = p := by
  have he : pr (Nat.count Nat.Prime p+1) = p := Nat.nth_count hp
  refine ⟨_,⟨by omega,?_⟩,he⟩
  by_contra! hlt
  exact (pr_lt hn hlt).not_ge (he.le.trans h)

lemma separated {n m a b : ℕ} (hn : 1 ≤ n) (hm : m ∈ S n)
    (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hbn : b ≤ pr n) :
    ¬ m ∣ 6 * ((b-a)*(a+b-1)) := by
  obtain ⟨i,hi,ei⟩ := index_of_prime ha hn (hab.le.trans hbn)
  obtain ⟨j,hj,ej⟩ := index_of_prime hb hn hbn
  intro d
  rw [← mul_assoc] at d
  have eq : 6 * a * (a-1) % m = 6 * b * (b-1) % m := by
    obtain ⟨t,ht⟩ := d
    rw [key_identity _ _ ha.pos hab.le,ht,Nat.add_mul_mod_self_left]
  rw [← ei,← ej] at eq
  have h := hm.2 hi hj eq
  subst j
  exact hab.ne (ei.symm.trans ej)

lemma capacity (bound : H1) {n m : ℕ} (hn : 32 < n)
    (mem : m ∈ S n) (fail : m < pr n) (l : List ℕ)
    (he : l.prod = m) (hc : l.Pairwise Nat.Coprime) :
    max 33 (Nat.primeCounting m+1) ≤
      (l.map (fun d => min ((d+1)/2) (d/Nat.gcd 12 d))).prod := by
  have hm : 0 < m := lt_trans Nat.zero_lt_one mem.1
  have ht := bound l (by rwa [he]) hc
  rw [he] at ht
  have hpi : Nat.primeCounting m ≤ n-1 := by
    change Nat.count Nat.Prime (m+1) ≤ n-1
    have hcount : Nat.count Nat.Prime (pr n) = n-1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
    rw [← hcount]
    exact Nat.count_monotone (p:=Nat.Prime) fail
  apply le_trans (show max 33 (Nat.primeCounting m+1) ≤ n by omega)
  apply le_trans _ ht
  have card : (Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  rw [← card]
  apply card_le_card_of_injOn (fun k => 6 * pr k * (pr k - 1) % m)
  · intro k _
    let i := pr k - 1
    have hi : i+1 = pr k := Nat.sub_add_cancel (pr_prime k).pos
    refine mem_image.mpr ⟨i%m,mem_range.mpr (Nat.mod_lt i hm),?_⟩
    change _ = 6 * pr k * i % m
    rw [mul_right_comm 6 (pr k) i]
    calc
      _ = 6*i*(i+1)%m := by simp [Nat.mul_mod,Nat.add_mod]
      _ = _ := by rw [hi]
  · intro i hi j hj h
    exact mem.2 (mem_Icc.mp hi) (mem_Icc.mp hj) h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a222114_R1_H1_R1.H2 := by
  intro bound gaps sums n m hn hm mem cap
  by_contra! fail
  have hm2 : 2 ∣ m := by omega
  have hgc : 2 ∣ Nat.gcd 12 m := Nat.dvd_gcd (by decide) hm2
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m (by decide : 0 < 12)) hgc
  have hle := cap.trans (Nat.div_le_div_left hg (by decide : 0 < 2))
  let r := m/2
  have em : 2*r = m := by unfold r; omega
  have big : 32 < r := by unfold r; omega
  have hc : (∀ l : List ℕ, l.prod = 2*r → l.Pairwise Nat.Coprime →
      max 33 (Nat.primeCounting (2*r)+1) ≤
        (l.map (fun d => min ((d+1)/2) (d/Nat.gcd 12 d))).prod) := by
    intro l he hd
    rw [em]
    exact capacity bound hn mem fail l (he.trans em) hd
  have forbid (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
      (hle : b ≤ 2*r) (d : r ∣ b-a ∨ r ∣ a+b-1) : False := by
    apply separated (by omega) mem ha hb hab (by omega)
    rw [← em]
    apply Nat.mul_dvd_mul (by decide : 2 ∣ 6)
    exact d.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have skip : ¬ (2*r-1).Prime := by
    intro h
    apply forbid 2 _ Nat.prime_two h (by omega) (by omega)
    right
    rw [show 2+(2*r-1)-1 = 2*r by omega]
    exact dvd_mul_left _ _
  rcases Nat.even_or_odd r with hv|hv
  · have miss : ¬ (r-1).Prime := by
      intro h
      apply forbid 2 _ Nat.prime_two h (by omega) (by omega)
      right
      rw [show 2+(r-1)-1 = r by omega]
    obtain ⟨a,ha,pa,pb⟩ := gaps r hv miss skip hc
    obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
    exact forbid a _ pa pb (by omega) (by omega) (Or.inl (by rw [Nat.add_sub_cancel_left]))
  · have miss : ¬ (r+2).Prime := by
      intro h
      exact forbid 2 _ Nat.prime_two h (by omega) (by omega) (Or.inl (by rw [Nat.add_sub_cancel]))
    obtain ⟨a,b,pa,pb,_,hab,hb,hs⟩ := sums r hv miss skip hc
    apply forbid a b pa pb hab hb
    right
    rcases hs with h|h
    · rw [h,Nat.add_sub_cancel]
    · rw [h,Nat.add_sub_cancel]
      exact dvd_mul_left _ _

end OMA.R_oeis_a222114_R1_H1_R1_H2_R1

