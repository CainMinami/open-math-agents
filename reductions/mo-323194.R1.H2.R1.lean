import OMAReductions.R_mo_323194_R1

-- Reduction mo-323194.R1.H2.R1 of step mo-323194.R1.H2
-- Credit: @kumagi

namespace OMA.R_mo_323194_R1_H2_R1

open OMA.S_mo_323194
open OMA.R_mo_323194_R1 (s_cast)
open Finset

/-- Comparison with a support of size four. Below the cutoff every prime
except the exclusions is accounted for. Above it we only put forced primes
in the comparison set. -/
private lemma cap {x : ℕ} (hc : x.primeFactors.card ≤ 4)
    (B : ℕ) (T E : Finset ℕ) (hb : 0 < B)
    (ht : T.card = 4)
    (hlo : ∀ p ∈ Ico 0 B, Nat.Prime p → p ∈ E ∨ p ∈ T)
    (hex : ∀ p ∈ E, p ∉ x.primeFactors)
    (hhi : ∀ p ∈ T, 0 < p ∧ (p ≤ B ∨ p ∈ x.primeFactors)) :
    (∑ p ∈ x.primeFactors, (1 / (p:ℚ))) ≤ ∑ p ∈ T, (1 / (p:ℚ)) := by
  let F := x.primeFactors
  let f := fun p : ℕ => (1 / (p:ℚ))
  have sub : (F \ T).card ≤ (T \ F).card :=
    card_sdiff_le_card_sdiff_iff.mpr (hc.trans ht.ge)
  have ub := sum_le_card_nsmul (F \ T) f (1 / (B:ℚ)) (by
    intro p hp
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    have bp : B ≤ p := by
      by_contra! hlt
      have he := (hlo p (mem_Ico.mpr ⟨Nat.zero_le _,hlt⟩)
        (Nat.prime_of_mem_primeFactors h)).resolve_right hn
      exact hex p he h
    exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast bp))
  have lb := card_nsmul_le_sum (T \ F) f (1 / (B:ℚ)) (by
    intro p hp
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    obtain ⟨h1,h2⟩ := hhi p h
    exact one_div_le_one_div_of_le (by exact_mod_cast h1)
      (by exact_mod_cast h2.resolve_right hn))
  have mid : (F \ T).card • (1 / (B:ℚ)) ≤ (T \ F).card • (1 / (B:ℚ)) :=
    nsmul_le_nsmul_left (by positivity) sub
  have hf := sum_sdiff (f := f) (inter_subset_left (s₁ := F) (s₂ := T))
  have ht' := sum_sdiff (f := f) (inter_subset_right (s₁ := F) (s₂ := T))
  rw [show F \ (F ∩ T) = F \ T by ext; simp] at hf
  rw [show T \ (F ∩ T) = T \ F by ext; simp] at ht'
  change F.sum f ≤ T.sum f
  rw [← hf, ← ht']
  exact add_le_add_left (ub.trans (mid.trans lb)) _

private lemma missing {x : ℕ} (hn : ¬30 ∣ x) :
    2 ∉ x.primeFactors ∨ 3 ∉ x.primeFactors ∨ 5 ∉ x.primeFactors := by
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := h
  exact hn ((show Nat.Coprime (2*3) 5 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors ha) (Nat.dvd_of_mem_primeFactors hb))
    (Nat.dvd_of_mem_primeFactors hc))

/- There are only ten possible expanding supports of size at most four
when the three smallest primes are not all present. -/
set_option maxHeartbeats 1200000 in
theorem classify {x : ℕ} (hn : ¬30 ∣ x) (hc : x.primeFactors.card ≤ 4)
    (hs : 1 ≤ ∑ p ∈ x.primeFactors, (1 / (p : ℚ))) :
    x.primeFactors = {2,3,11,13} ∨
    ∃ p ∈ ({11,13,17,19,23,29,31,37,41} : Finset ℕ), x.primeFactors = {2,3,7,p} := by
  have h2 : 2 ∈ x.primeFactors := by
    by_contra e2
    exact (not_lt_of_ge hs) (lt_of_le_of_lt (cap hc 11 {3,5,7,11} {2} (by decide) (by decide) (by decide +kernel)
      (by simp only [mem_singleton, forall_eq]; exact e2) (by norm_num)) (by decide +kernel))
  have h3 : 3 ∈ x.primeFactors := by
    by_contra e3
    exact (not_lt_of_ge hs) (lt_of_le_of_lt (cap hc 11 {2,5,7,11} {3} (by decide) (by decide) (by decide +kernel)
      (by simp only [mem_singleton, forall_eq]; exact e3) (by norm_num)) (by decide +kernel))
  have e5 := ((missing hn).resolve_left (not_not.mpr h2)).resolve_left (not_not.mpr h3)
  by_cases e7 : 7 ∉ x.primeFactors
  · have h11 : 11 ∈ x.primeFactors := by
      by_contra e11
      exact (not_lt_of_ge hs) (lt_of_le_of_lt (cap hc 17 {2,3,13,17} {5,7,11} (by decide) (by decide) (by decide +kernel)
        (by simp only [forall_mem_insert, mem_singleton, forall_eq]; exact ⟨e5,e7,e11⟩) (by norm_num)) (by decide +kernel))
    have h13 : 13 ∈ x.primeFactors := by
      by_contra e13
      exact (not_lt_of_ge hs) (lt_of_le_of_lt (cap hc 17 {2,3,11,17} {5,7,13} (by decide) (by decide) (by decide +kernel)
        (by simp only [forall_mem_insert, mem_singleton, forall_eq]; exact ⟨e5,e7,e13⟩) (by norm_num)) (by decide +kernel))
    left
    symm
    exact eq_of_subset_of_card_le (by simp only [Finset.subset_iff, forall_mem_insert, mem_singleton, forall_eq]; exact ⟨h2,h3,h11,h13⟩) (hc.trans (by decide))
  have h7 := not_not.mp e7
  right
  let L : Finset ℕ := {11,13,17,19,23,29,31,37,41}
  by_cases hx : ∃ p ∈ L, p ∈ x.primeFactors
  · obtain ⟨p,hp,h⟩ := hx
    have hlarge : 11 ≤ p := (show ∀ p ∈ L, 11 ≤ p by unfold L; decide) p hp
    refine ⟨p,hp,?_⟩
    symm
    apply eq_of_subset_of_card_le (by simp only [Finset.subset_iff, forall_mem_insert, mem_singleton, forall_eq]; exact ⟨h2,h3,h7,h⟩)
    apply hc.trans
    norm_num [show 2 ≠ p by omega, show 3 ≠ p by omega, show 7 ≠ p by omega]
  push Not at hx
  have h := cap hc 43 {2,3,7,43} (insert 5 L) (by decide) (by decide)
    (by unfold L; decide +kernel) (by simp only [forall_mem_insert]; exact ⟨e5,hx⟩) (by norm_num)
  exact ((not_lt_of_ge hs) (lt_of_le_of_lt h (by decide +kernel))).elim

/-- A reduced multiplier forces every numerator prime into the next support. -/
private lemma force {x : ℕ} (hx : 0 < x) (a b p : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hd : p ∣ a) (hcop : p.Coprime b)
    (he : (∑ q ∈ x.primeFactors, 1 / (q:ℚ)) = (a:ℚ) / b) :
    p ∈ (s x).primeFactors := by
  have eq : b * s x = a * x := by
    have hb' : (b:ℚ) ≠ 0 := by positivity
    have h : (b:ℚ) * (s x:ℚ) = a * (x:ℚ) := by rw [s_cast, he]; field_simp
    exact_mod_cast h
  have hpos : 0 < b * s x := eq.symm ▸ Nat.mul_pos ha hx
  exact Nat.mem_primeFactors.mpr ⟨hp,hcop.dvd_of_dvd_mul_left
    (by rw [eq]; exact dvd_mul_of_dvd_left hd x), by intro h; simp [h] at hpos⟩

private lemma two {x : ℕ} (hx : 0 < x) (a b : ℚ)
    (h : (∑ q ∈ x.primeFactors, 1 / (q:ℚ)) ≤ a)
    (h' : (∑ q ∈ (s x).primeFactors, 1 / (q:ℚ)) ≤ b)
    (hb : 0 ≤ b) (hab : a*b < 1) : s (s x) < x := by
  have hx' : 0 < (x:ℚ) := by exact_mod_cast hx
  have ht : (s (s x):ℚ) < x := calc
    _ ≤ (s x : ℚ) * b := by rw [s_cast (s x)]; gcongr
    _ ≤ x * a * b := by rw [s_cast]; gcongr
    _ < x := by rw [mul_assoc]; exact mul_lt_of_lt_one_right hx' hab
  exact_mod_cast ht

/-- With one forced large prime, only one support can have a ratio above
15/16. The other three factors would have to be precisely 2, 3 and 7. -/
private lemma large {x q : ℕ} (hn : ¬30 ∣ x) (hc : x.primeFactors.card ≤ 4)
    (h : q ∈ x.primeFactors) (hq : 101 ≤ q) :
    x.primeFactors = {2,3,7,q} ∨
    (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) ≤ 15/16 := by
  have q2 : 2 ≠ q := by omega
  have q3 : 3 ≠ q := by omega
  have q5 : 5 ≠ q := by omega
  have q7 : 7 ≠ q := by omega
  have q11 : 11 ≠ q := by omega
  have qp : 0 < q := by omega
  have hu : 1 / (q:ℚ) ≤ 1 / 101 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  by_cases h2 : 2 ∈ x.primeFactors
  swap
  · right
    have hh := cap hc 7 {3,5,7,q} {2} (by decide)
      (by norm_num [q3,q5,q7])
      (by
        intro p hp hpr
        have hc' : ∀ p ∈ Ico 0 7, Nat.Prime p → p ∈ ({2} : Finset ℕ) ∨
            p ∈ ({3,5,7} : Finset ℕ) := by decide +kernel
        rcases hc' p hp hpr with h'|h'
        · exact Or.inl h'
        · right; simp only [mem_insert, mem_singleton] at h' ⊢; tauto)
      (by simp only [mem_singleton, forall_eq]; exact h2)
      (by simp only [forall_mem_insert, mem_singleton, forall_eq]
          exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
         ⟨by decide,Or.inl (by decide)⟩,qp,Or.inr h⟩)
    apply hh.trans
    norm_num [sum_insert,q3,q5,q7]
    rw [one_div (q:ℚ)] at hu
    linarith only [hu]
  by_cases h3 : 3 ∈ x.primeFactors
  swap
  · right
    have hh := cap hc 7 {2,5,7,q} {3} (by decide)
      (by norm_num [q2,q5,q7])
      (by
        intro p hp hpr
        have hc' : ∀ p ∈ Ico 0 7, Nat.Prime p → p ∈ ({3} : Finset ℕ) ∨
            p ∈ ({2,5,7} : Finset ℕ) := by decide +kernel
        rcases hc' p hp hpr with h'|h'
        · exact Or.inl h'
        · right; simp only [mem_insert, mem_singleton] at h' ⊢; tauto)
      (by simp only [mem_singleton, forall_eq]; exact h3)
      (by simp only [forall_mem_insert, mem_singleton, forall_eq]
          exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
         ⟨by decide,Or.inl (by decide)⟩,qp,Or.inr h⟩)
    apply hh.trans
    norm_num [sum_insert,q2,q5,q7]
    rw [one_div (q:ℚ)] at hu
    linarith only [hu]
  have e5 := ((missing hn).resolve_left (not_not.mpr h2)).resolve_left (not_not.mpr h3)
  by_cases h7 : 7 ∈ x.primeFactors
  swap
  · right
    have hh := cap hc 11 {2,3,11,q} {5,7} (by decide)
      (by norm_num [q2,q3,q11])
      (by
        intro p hp hpr
        have hc' : ∀ p ∈ Ico 0 11, Nat.Prime p → p ∈ ({5,7} : Finset ℕ) ∨
            p ∈ ({2,3,11} : Finset ℕ) := by decide +kernel
        rcases hc' p hp hpr with h'|h'
        · exact Or.inl h'
        · right; simp only [mem_insert, mem_singleton] at h' ⊢; tauto)
      (by simp only [forall_mem_insert, mem_singleton, forall_eq]; exact ⟨e5,h7⟩)
      (by simp only [forall_mem_insert, mem_singleton, forall_eq]
          exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
         ⟨by decide,Or.inl (by decide)⟩,qp,Or.inr h⟩)
    apply hh.trans
    norm_num [sum_insert,q2,q3,q11]
    rw [one_div (q:ℚ)] at hu
    linarith only [hu]
  left
  symm
  exact eq_of_subset_of_card_le
    (by simp only [Finset.subset_iff, forall_mem_insert, mem_singleton, forall_eq]; exact ⟨h2,h3,h7,h⟩)
    (hc.trans (by norm_num [q2,q3,q7]))

private lemma three {x : ℕ} (hx : 0 < x) (a b c : ℚ)
    (h : (∑ q ∈ x.primeFactors, 1 / (q:ℚ)) ≤ a)
    (h' : (∑ q ∈ (s x).primeFactors, 1 / (q:ℚ)) ≤ b)
    (h'' : (∑ q ∈ (s (s x)).primeFactors, 1 / (q:ℚ)) ≤ c)
    (hb : 0 ≤ b) (hcc : 0 ≤ c) (hab : a*b*c < 1) : s (s (s x)) < x := by
  have hx' : 0 < (x:ℚ) := by exact_mod_cast hx
  have ht : (s (s (s x)):ℚ) < x := calc
    _ ≤ (s (s x) : ℚ) * c := by rw [s_cast (s (s x))]; gcongr
    _ ≤ (s x : ℚ) * b * c := by rw [s_cast (s x)]; gcongr
    _ ≤ x * a * b * c := by rw [s_cast]; gcongr
    _ < x := by rw [mul_assoc, mul_assoc, ← mul_assoc a]; exact mul_lt_of_lt_one_right hx' hab
  exact_mod_cast ht

private lemma triple {x : ℕ} (hx : 0 < x) (h : 30 ∣ x)
    (hc : x.primeFactors.card < 4) : x.primeFactors = {2,3,5} := by
  have h2 := Nat.mem_primeFactors.mpr
    ⟨show Nat.Prime 2 by decide, dvd_trans (by decide : 2 ∣ 30) h, hx.ne'⟩
  have h3 := Nat.mem_primeFactors.mpr
    ⟨show Nat.Prime 3 by decide, dvd_trans (by decide : 3 ∣ 30) h, hx.ne'⟩
  have h5 := Nat.mem_primeFactors.mpr
    ⟨show Nat.Prime 5 by decide, dvd_trans (by decide : 5 ∣ 30) h, hx.ne'⟩
  symm
  exact eq_of_subset_of_card_le
    (by simp only [Finset.subset_iff, forall_mem_insert, mem_singleton, forall_eq]; exact ⟨h2,h3,h5⟩)
    ((show x.primeFactors.card ≤ 3 by omega).trans (by decide))

private lemma avoid {x q : ℕ} (h : 30 ∣ x → x.primeFactors.card < 4)
    (hq : q ∈ x.primeFactors) (hbig : 5 < q) : ¬30 ∣ x := by
  intro hd
  have hx := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2
  rw [triple hx hd (h hd)] at hq
  simp only [mem_insert,mem_singleton] at hq
  omega

/- The supports starting with 714 and 798 can need the third step.
The first numerator primes are 739 and 821. Retaining 2,3,7 forces
the next numerator primes 30341 and 33703 respectively. -/
set_option maxHeartbeats 4000000 in
theorem descent {x : ℕ} (hn : ¬30 ∣ x) (hc : x.primeFactors.card ≤ 4)
    (hn' : 30 ∣ s x → (s x).primeFactors.card < 4) (hc' : (s x).primeFactors.card ≤ 4)
    (hn'' : 30 ∣ s (s x) → (s (s x)).primeFactors.card < 4) (hc'' : (s (s x)).primeFactors.card ≤ 4)
    (hs : 1 ≤ ∑ p ∈ x.primeFactors, (1 / (p : ℚ))) :
    s (s x) < x ∨ s (s (s x)) < x := by
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ dvd_zero _))
  rcases classify hn hc hs with hF|⟨p,hp,hF⟩
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (859:ℚ) / 858 := by
      rw [hF]; decide +kernel
    have hq := force hx 859 858 859 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (35261:ℚ) / 36078 := by
      rw [hF']; decide +kernel
    exact Or.inl (two hx _ _ eq.le eq'.le (by decide +kernel) (by decide +kernel))
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (493:ℚ) / 462 := by
      rw [hF]; decide +kernel
    have hq := force hx 493 462 17 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    have hr := force hx 493 462 29 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    have bound := cap hc' 3 {2,3,17,29} ∅ (by decide) (by decide)
      (by decide +kernel) (by simp) (by
        simp only [forall_mem_insert,mem_singleton,forall_eq]
        exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
          ⟨by decide,Or.inr hq⟩,⟨by decide,Or.inr hr⟩⟩)
    exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (575:ℚ) / 546 := by
      rw [hF]; decide +kernel
    have hq := force hx 575 546 23 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    have hr := force hx 575 546 5 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases missing (avoid hn' hq (by decide)) with e2|e3|e5
    · have bound := cap hc' 7 {3,5,7,23} {2} (by decide) (by decide)
        (by decide +kernel) (by simp only [mem_singleton,forall_eq]; exact e2)
        (by simp only [forall_mem_insert,mem_singleton,forall_eq]
            exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
              ⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inr hq⟩⟩)
      exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    · have bound := cap hc' 7 {2,5,7,23} {3} (by decide) (by decide)
        (by decide +kernel) (by simp only [mem_singleton,forall_eq]; exact e3)
        (by simp only [forall_mem_insert,mem_singleton,forall_eq]
            exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
              ⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inr hq⟩⟩)
      exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    · exact (e5 hr).elim
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (739:ℚ) / 714 := by
      rw [hF]; decide +kernel
    have hq := force hx 739 714 739 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (30341:ℚ) / 31038 := by
      rw [hF']; decide +kernel
    have hp : 0 < s x := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2
    have hr := force hp 30341 31038 30341 (by decide) (by decide) (by norm_num)
      (by decide) (by decide) eq'
    rcases large (avoid hn'' hr (by decide)) hc'' hr (by decide) with hF''|bound'
    · have last : (∑ p ∈ (s (s x)).primeFactors, 1 / (p:ℚ)) = (∑ p ∈ ({2,3,7,30341} : Finset ℕ), 1 / (p:ℚ)) := by rw [hF'']
      exact Or.inr (three hx _ _ _ eq.le eq'.le last.le (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
    · exact Or.inr (three hx _ _ _ eq.le eq'.le bound' (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (821:ℚ) / 798 := by
      rw [hF]; decide +kernel
    have hq := force hx 821 798 821 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (33703:ℚ) / 34482 := by
      rw [hF']; decide +kernel
    have hp : 0 < s x := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2
    have hr := force hp 33703 34482 33703 (by decide) (by decide) (by norm_num)
      (by decide) (by decide) eq'
    rcases large (avoid hn'' hr (by decide)) hc'' hr (by decide) with hF''|bound'
    · have last : (∑ p ∈ (s (s x)).primeFactors, 1 / (p:ℚ)) = (∑ p ∈ ({2,3,7,33703} : Finset ℕ), 1 / (p:ℚ)) := by rw [hF'']
      exact Or.inr (three hx _ _ _ eq.le eq'.le last.le (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
    · exact Or.inr (three hx _ _ _ eq.le eq'.le bound' (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (985:ℚ) / 966 := by
      rw [hF]; decide +kernel
    have hq := force hx 985 966 197 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have hr := force hx 985 966 5 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rw [hF'] at hr
    norm_num at hr
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (1231:ℚ) / 1218 := by
      rw [hF]; decide +kernel
    have hq := force hx 1231 1218 1231 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (50513:ℚ) / 51702 := by
      rw [hF']; decide +kernel
    exact Or.inl (two hx _ _ eq.le eq'.le (by decide +kernel) (by decide +kernel))
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (1313:ℚ) / 1302 := by
      rw [hF]; decide +kernel
    have hq := force hx 1313 1302 101 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (4183:ℚ) / 4242 := by
      rw [hF']; decide +kernel
    exact Or.inl (two hx _ _ eq.le eq'.le (by decide +kernel) (by decide +kernel))
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (1559:ℚ) / 1554 := by
      rw [hF]; decide +kernel
    have hq := force hx 1559 1554 1559 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (63961:ℚ) / 65478 := by
      rw [hF']; decide +kernel
    exact Or.inl (two hx _ _ eq.le eq'.le (by decide +kernel) (by decide +kernel))
  · have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (1723:ℚ) / 1722 := by
      rw [hF]; decide +kernel
    have hq := force hx 1723 1722 1723 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
    rcases large (avoid hn' hq (by decide)) hc' hq (by decide) with hF'|bound
    swap
    · exact Or.inl (two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel))
    have eq' : (∑ p ∈ (s x).primeFactors, 1 / (p:ℚ)) = (70685:ℚ) / 72366 := by
      rw [hF']; decide +kernel
    exact Or.inl (two hx _ _ eq.le eq'.le (by decide +kernel) (by decide +kernel))

/-- A multiple of 30 with no fourth prime produces 31 but cannot
produce 7. These restrictions imply a two-step drop. -/
private lemma from_triple {x : ℕ} (hx : 0 < x) (ht : x.primeFactors = {2,3,5})
    (hn' : 30 ∣ s x → (s x).primeFactors.card < 4)
    (hc' : (s x).primeFactors.card ≤ 4) : s (s x) < x := by
  have eq : (∑ p ∈ x.primeFactors, 1 / (p:ℚ)) = (31:ℚ) / 30 := by
    rw [ht]; decide +kernel
  have hq := force hx 31 30 31 (by decide) (by decide) (by norm_num) (by decide) (by decide) eq
  have e7 : 7 ∉ (s x).primeFactors := by
    intro h7
    have m : 30 * s x = 31 * x := by
      have m' : 30 * (s x:ℚ) = 31 * (x:ℚ) := by rw [s_cast,eq]; ring
      exact_mod_cast m'
    have d : 7 ∣ 31*x := by rw [← m]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h7) 30
    have p := Nat.mem_primeFactors.mpr
      ⟨show Nat.Prime 7 by decide, (show Nat.Coprime 7 31 by decide).dvd_of_dvd_mul_left d, hx.ne'⟩
    rw [ht] at p
    norm_num at p
  rcases missing (avoid hn' hq (by decide)) with e2|e3|e5
  · have bound := cap hc' 7 {3,5,7,31} {2} (by decide) (by decide)
      (by decide +kernel) (by simp only [mem_singleton,forall_eq]; exact e2)
      (by simp only [forall_mem_insert,mem_singleton,forall_eq]
          exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
            ⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inr hq⟩⟩)
    exact two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel)
  · have bound := cap hc' 7 {2,5,7,31} {3} (by decide) (by decide)
      (by decide +kernel) (by simp only [mem_singleton,forall_eq]; exact e3)
      (by simp only [forall_mem_insert,mem_singleton,forall_eq]
          exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
            ⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inr hq⟩⟩)
    exact two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel)
  · have bound := cap hc' 11 {2,3,11,31} {5,7} (by decide) (by decide)
      (by decide +kernel) (by simp only [forall_mem_insert,mem_singleton,forall_eq]; exact ⟨e5,e7⟩)
      (by simp only [forall_mem_insert,mem_singleton,forall_eq]
          exact ⟨⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inl (by decide)⟩,
            ⟨by decide,Or.inl (by decide)⟩,⟨by decide,Or.inr hq⟩⟩)
    exact two hx _ _ eq.le bound (by decide +kernel) (by decide +kernel)

/-- Checking the first 3x supports suffices. At each positive value the
next block of at most three steps contains a strictly smaller value. -/
theorem sparse_termination (x : ℕ)
    (h : ∀ i < 3*x, (s^[i] x).primeFactors.card ≤ 4 ∧
      (30 ∣ s^[i] x → (s^[i] x).primeFactors.card < 4)) :
    ∃ n ≤ 3*x, s^[n] x = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x = 0
    · exact ⟨0,Nat.zero_le _,hz⟩
    have step (k : ℕ) (hk : k ≤ 3) (hlt : s^[k] x < x) :
        ∃ n ≤ 3*x, s^[n] x = 0 := by
      have shift : ∀ i < 3*(s^[k] x), (s^[i] (s^[k] x)).primeFactors.card ≤ 4 ∧
          (30 ∣ s^[i] (s^[k] x) → (s^[i] (s^[k] x)).primeFactors.card < 4) := by
        intro i hi
        rw [← Function.iterate_add_apply]
        exact h _ (by omega)
      obtain ⟨n,hn,eq⟩ := ih _ hlt shift
      exact ⟨n+k,by omega,by rw [Function.iterate_add_apply]; exact eq⟩
    obtain ⟨hc,ht⟩ : x.primeFactors.card ≤ 4 ∧
      (30 ∣ x → x.primeFactors.card < 4) := h 0 (by omega)
    obtain ⟨hc',ht'⟩ : (s x).primeFactors.card ≤ 4 ∧
      (30 ∣ s x → (s x).primeFactors.card < 4) := h 1 (by omega)
    obtain ⟨hc'',ht''⟩ : (s (s x)).primeFactors.card ≤ 4 ∧
      (30 ∣ s (s x) → (s (s x)).primeFactors.card < 4) := h 2 (by omega)
    by_cases hd : 30 ∣ x
    · exact step 2 (by decide) (from_triple (Nat.pos_of_ne_zero hz)
        (triple (Nat.pos_of_ne_zero hz) hd (ht hd)) ht' hc')
    by_cases hs : 1 ≤ ∑ p ∈ x.primeFactors, (1 / (p:ℚ))
    · rcases descent hd hc ht' hc' ht'' hc'' hs with h2|h3
      · exact step 2 (by decide) h2
      · exact step 3 (by decide) h3
    exact step 1 (by decide) (OMA.R_mo_323194_R1.s_lt hz (lt_of_not_ge hs))

/-- A descent problem for trajectories visiting numbers with at least
five distinct prime factors arbitrarily late. -/
def H1 : Prop :=
  ∀ x : ℕ, ¬30 ∣ x → 1 ≤ ∑ p ∈ x.primeFactors, (1 / (p:ℚ)) →
    (∀ m : ℕ, ∃ i ≥ m, 5 ≤ (s^[i] x).primeFactors.card) →
    ∃ n : ℕ, s^[n] x < x

/-- On a tail with at most four distinct primes, only trajectories
repeatedly hitting multiples of 30 with exactly four primes remain.
The next hit must always occur within the indicated finite window. -/
def H2 : Prop :=
  ∀ x : ℕ, ¬30 ∣ x → 1 ≤ ∑ p ∈ x.primeFactors, (1 / (p:ℚ)) →
    (∃ m : ℕ, ∀ j ≥ m, (s^[j] x).primeFactors.card ≤ 4 ∧
      ∃ i < 3 * s^[j] x, 30 ∣ s^[i+j] x ∧ (s^[i+j] x).primeFactors.card = 4) →
    ∃ n : ℕ, s^[n] x < x

theorem main : H1 → H2 → OMA.R_mo_323194_R1.H2 := by
  intro h1 h2 x hn hs ih
  have done (h : ∃ n : ℕ, s^[n] x < x) : ∃ n : ℕ, s^[n] x = 0 := by
    obtain ⟨k,hk⟩ := h
    obtain ⟨n,en⟩ := ih _ hk
    exact ⟨n+k, by rw [Function.iterate_add_apply]; exact en⟩
  by_cases hd : ∀ m : ℕ, ∃ i ≥ m, 5 ≤ (s^[i] x).primeFactors.card
  · exact done (h1 x hn hs hd)
  push Not at hd
  obtain ⟨m,hm⟩ := hd
  by_contra h
  apply h
  apply done
  apply h2 x hn hs
  refine ⟨m,?_⟩
  intro j hj
  refine ⟨Nat.le_of_lt_succ (hm j hj),?_⟩
  by_contra bad
  push Not at bad
  have ok : ∀ i < 3 * s^[j] x, (s^[i] (s^[j] x)).primeFactors.card ≤ 4 ∧
      (30 ∣ s^[i] (s^[j] x) → (s^[i] (s^[j] x)).primeFactors.card < 4) := by
    intro i hi
    rw [← Function.iterate_add_apply]
    have bound := hm (i+j) (by omega)
    exact ⟨by omega,fun d => lt_of_le_of_ne (by omega) (bad i hi d)⟩
  obtain ⟨k,_,hk⟩ := sparse_termination _ ok
  exact h ⟨k+j,by rw [Function.iterate_add_apply]; exact hk⟩

end OMA.R_mo_323194_R1_H2_R1
