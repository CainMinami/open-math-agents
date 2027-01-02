import OMAReductions.R_oeis_a389793_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A389793 (Zhi-Wei Sun, twin midpoint observation)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a389793.R1.lean (@adavidzh)

/-
Use a common dilation of the reduced numerator and denominator.
The two centers may independently use gaps 2, 4 or 6. In the gap 4
case no triple of primes above 3 can be spaced two apart. For gap 6,
residues 4 and 11 modulo 15 force the two odd interior candidates
to be multiples of 3 and 5 in some order. Thus neither input asks
about prime indices or tests primality throughout an interval.

Small ratios through height nine are certified below. The open
inputs concern only coprime pairs of greater height, up to inversion.
-/

namespace OMA.R_oeis_a389793_R1_H1_R1
open OMA.S_oeis_a389793

def H1 : Prop :=
  let good := fun x : ℕ =>
    (3 < x ∧ (x-1).Prime ∧ (x+1).Prime) ∨
    (5 < x ∧ (x-2).Prime ∧ (x+2).Prime) ∨
    (8 < x ∧ (x % 15 = 4 ∨ x % 15 = 11) ∧ (x-3).Prime ∧ (x+3).Prime)
  ∀ a b : ℕ, 0 < b → b < a → 10 ≤ a → a.Coprime b → Odd a → Odd b →
    ∃ t : ℕ, 0 < t ∧ good (a*t) ∧ good (b*t)

def H2 : Prop :=
  let good := fun x : ℕ =>
    (3 < x ∧ (x-1).Prime ∧ (x+1).Prime) ∨
    (5 < x ∧ (x-2).Prime ∧ (x+2).Prime) ∨
    (8 < x ∧ (x % 15 = 4 ∨ x % 15 = 11) ∧ (x-3).Prime ∧ (x+3).Prime)
  ∀ a b : ℕ, 0 < a → 0 < b → 10 ≤ max a b → a.Coprime b → Even a → Odd b →
    ∃ t : ℕ, 0 < t ∧ good (a*t) ∧ good (b*t)

lemma consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q)
    (clear : ∀ i : ℕ, p < i → i < q → ¬i.Prime) :
    ∃ k : ℕ, 0 < k ∧ pr k = p ∧ pr (k+1) = q := by
  let i := Nat.count Nat.Prime p
  have he : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hlt : p < Nat.nth Nat.Prime (i+1) := by
    rw [← he]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
  refine ⟨i+1, Nat.succ_pos _, he, ?_⟩
  change Nat.nth Nat.Prime (i+1) = q
  exact le_antisymm
    (le_of_not_gt fun h' => (not_le.mpr h) ((Nat.le_nth_of_lt_nth_succ h' hq).trans_eq he))
    (le_of_not_gt fun h' => clear _ hlt h' (Nat.prime_nth_prime _))

lemma noSmall {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 ≠ 0 := by
  intro he
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr he) with e | e <;> omega

lemma sum_at_center (x : ℕ) :
  let good := fun x : ℕ =>
    (3 < x ∧ (x-1).Prime ∧ (x+1).Prime) ∨
    (5 < x ∧ (x-2).Prime ∧ (x+2).Prime) ∨
    (8 < x ∧ (x % 15 = 4 ∨ x % 15 = 11) ∧ (x-3).Prime ∧ (x+3).Prime)
  good x → ∃ k : ℕ, 0 < k ∧ pr k + pr (k+1) = 2*x := by
  intro good hx
  have pair : ∀ d : ℕ, 0 < d → d < x → (x-d).Prime → (x+d).Prime →
      (∀ i : ℕ, x-d < i → i < x+d → ¬i.Prime) →
      ∃ k : ℕ, 0 < k ∧ pr k + pr (k+1) = 2*x := by
    intro d hd hdx hp hq clear
    obtain ⟨k,hk,hp',hq'⟩ := consecutive hp hq (by omega) clear
    exact ⟨k,hk,by omega⟩
  rcases hx with ⟨h,hp,hq⟩ | ⟨h,hp,hq⟩ | ⟨h,hr,hp,hq⟩
  · apply pair 1 (by decide) (by omega) hp hq
    intro i hi hj hpi
    have h₁ := hp.eq_two_or_odd
    have h₂ := hpi.eq_two_or_odd
    omega
  · apply pair 2 (by decide) (by omega) hp hq
    intro i hi hj hpi
    have h₁ := hp.eq_two_or_odd
    have h₂ := hpi.eq_two_or_odd
    have hix : i = x := by omega
    subst i
    have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · exact noSmall hpi (by omega) h0
    · exact noSmall hq (by omega) (Nat.dvd_iff_mod_eq_zero.mp ⟨x/3+1,by omega⟩)
    · exact noSmall hp (by omega) (Nat.dvd_iff_mod_eq_zero.mp ⟨x/3,by omega⟩)
  · apply pair 3 (by decide) (by omega) hp hq
    intro i hi hj hpi
    have h₁ := hp.eq_two_or_odd
    have h₂ := hpi.eq_two_or_odd
    have h₃ := noSmall hpi (by omega)
    have h₅ : i % 5 ≠ 0 := by
      intro he
      rcases (Nat.dvd_prime hpi).mp (Nat.dvd_iff_mod_eq_zero.mpr he) with e | e <;> omega
    have hi' : i+1 = x ∨ i = x+1 := by omega
    rcases hr with h4 | h11 <;> rcases hi' with hminus | hplus
    · exact h₃ (Nat.dvd_iff_mod_eq_zero.mp ⟨5*(x/15)+1,by omega⟩)
    · exact h₅ (Nat.dvd_iff_mod_eq_zero.mp ⟨3*(x/15)+1,by omega⟩)
    · exact h₅ (Nat.dvd_iff_mod_eq_zero.mp ⟨3*(x/15)+2,by omega⟩)
    · exact h₃ (Nat.dvd_iff_mod_eq_zero.mp ⟨5*(x/15)+4,by omega⟩)

lemma small :
  let good := fun x : ℕ =>
    (3 < x ∧ (x-1).Prime ∧ (x+1).Prime) ∨
    (5 < x ∧ (x-2).Prime ∧ (x+2).Prime) ∨
    (8 < x ∧ (x % 15 = 4 ∨ x % 15 = 11) ∧ (x-3).Prime ∧ (x+3).Prime)
  ∀ a ∈ List.range 10, ∀ b ∈ List.range 10, 0 < b → b < a → Nat.Coprime a b →
    ∃ t ∈ ([1,2,3,4,6,7,8,9,12,15] : List ℕ), 0 < t ∧ good (a*t) ∧ good (b*t) := by
  decide +kernel

lemma dilate (h₁ : H1) (h₂ : H2) :
  let good := fun x : ℕ =>
    (3 < x ∧ (x-1).Prime ∧ (x+1).Prime) ∨
    (5 < x ∧ (x-2).Prime ∧ (x+2).Prime) ∨
    (8 < x ∧ (x % 15 = 4 ∨ x % 15 = 11) ∧ (x-3).Prime ∧ (x+3).Prime)
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a ≠ b →
    ∃ t : ℕ, 0 < t ∧ good (a*t) ∧ good (b*t) := by
  intro good
  have ordered : ∀ a b : ℕ, 0 < b → b < a → Nat.Coprime a b →
      ∃ t : ℕ, 0 < t ∧ good (a*t) ∧ good (b*t) := by
    intro a b hb hba hc
    by_cases h : a < 10
    · obtain ⟨t,_,ht,ha',hb'⟩ := small a (List.mem_range.mpr h) b
        (List.mem_range.mpr (by omega)) hb hba hc
      exact ⟨t,ht,ha',hb'⟩
    by_cases he : Even a
    · have hbo : Odd b := Nat.coprime_two_left.mp (hc.of_dvd_left (even_iff_two_dvd.mp he))
      exact h₂ a b (by omega) hb (by omega) hc he hbo
    have hao : Odd a := Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)
    by_cases he' : Even b
    · obtain ⟨t,ht,hb',ha'⟩ := h₂ b a hb (by omega) (by omega) hc.symm he' hao
      exact ⟨t,ht,ha',hb'⟩
    exact h₁ a b hb hba (by omega) hc hao (Nat.odd_iff.mpr (by rw [Nat.even_iff] at he'; omega))
  intro a b ha hb hc h
  rcases h.lt_or_gt with hlt | hgt
  · obtain ⟨t,ht,hb',ha'⟩ := ordered b a ha hlt hc.symm
    exact ⟨t,ht,ha',hb'⟩
  exact ordered a b hb hgt hc

theorem main : H1 → H2 → OMA.R_oeis_a389793_R1.H1 := by
  intro h₁ h₂ r _ hr
  let a := r.num.natAbs
  let b := r.den
  have hn := Rat.num_pos.mpr hr
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := r.den_pos
  have he : r = (a : ℚ) / b := by
    unfold a b
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le, Rat.num_div_den]
  by_cases hab : a = b
  · have hb' : (b : ℚ) ≠ 0 := by positivity
    have hp : 0 < pr 1 := (Nat.prime_nth_prime _).pos
    have hp' : ((pr 1 + pr (1+1) : ℕ) : ℚ) ≠ 0 := by positivity
    exact ⟨1,1,by decide,by decide,by rw [he, hab, div_self hb', div_self hp']⟩
  obtain ⟨t,ht,hx,hy⟩ := dilate h₁ h₂ a b ha hb r.reduced hab
  obtain ⟨k,hk,hk'⟩ := sum_at_center (a*t) hx
  obtain ⟨m,hm,hm'⟩ := sum_at_center (b*t) hy
  refine ⟨k,m,hk,hm,?_⟩
  rw [he,hk',hm']
  push_cast
  field_simp

end OMA.R_oeis_a389793_R1_H1_R1
