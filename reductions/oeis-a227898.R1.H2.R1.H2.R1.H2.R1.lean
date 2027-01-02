import OMAReductions.R_oeis_a227898_R1_H2_R1_H2_R1

/-!
# A disjoint sieve for the quadratic factor

Keep the prime pairs for which the quadratic value has no prime
divisor with cube at most the square of the input. A composite
survivor is then a product of just two primes, counted exactly once
by its smaller prime divisor. Hence the remaining estimate compares
the number of survivors with a sum of separate congruence counts
without any overlap corrections.
-/

namespace OMA.R_oeis_a227898_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n x : ℕ, 1 < x → x < n^2 →
  (∀ l ∈ Finset.range n, Nat.Prime l → l^3 ≤ n^2 → ¬ l ∣ x) →
  ∀ p q : ℕ, p.Prime → q.Prime → n^2 < p^3 → n^2 < q^3 →
    p^2 ≤ x → q^2 ≤ x → p ∣ x → q ∣ x → p = q

def H2 : Prop := ∀ n x : ℕ, 1 < x → x < n^2 →
  (∀ l ∈ Finset.range n, Nat.Prime l → l^3 ≤ n^2 → ¬ l ∣ x) →
  ¬ x.Prime → ∃ l ∈ Finset.range n, Nat.Prime l ∧ n^2 < l^3 ∧ l^2 ≤ x ∧ l ∣ x

def H3 : Prop := ∀ n : ℕ, 50000 < n → Odd n → ¬ (n+(n-5)^2).Prime →
  let f := fun p : ℕ => n+(n-p)^2
  let T := (Finset.Ioo 5 n).filter (fun p => p.Prime ∧ (p+6).Prime ∧
    ∀ l ∈ Finset.range n, Nat.Prime l → l^3 ≤ n^2 → ¬ l ∣ f p)
  let L := (Finset.range n).filter (fun l => l.Prime ∧ n^2 < l^3)
  (∑ l ∈ L, (T.filter (fun p => l^2 ≤ f p ∧ l ∣ f p)).card) ≠ T.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a227898_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn ho he
  let f := fun p : ℕ => n+(n-p)^2
  let T := (Finset.Ioo 5 n).filter (fun p => p.Prime ∧ (p+6).Prime ∧
    ∀ l ∈ Finset.range n, Nat.Prime l → l^3 ≤ n^2 → ¬ l ∣ f p)
  let L := (Finset.range n).filter (fun l => l.Prime ∧ n^2 < l^3)
  let B (l : ℕ) := T.filter (fun p => l^2 ≤ f p ∧ l ∣ f p)
  have hf (p : ℕ) (hp : p ∈ T) : 1 < f p ∧ f p < n^2 := by
    have hh := Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1
    unfold f
    constructor
    · omega
    · have hbound : n-p ≤ n-1 := by omega
      have hsq' := Nat.pow_le_pow_left hbound 2
      have ha : n-1+1=n := by omega
      nlinarith [congrArg (fun k : ℕ => k^2) ha]
  have disj : (L : Set ℕ).PairwiseDisjoint B := by
    intro l hl r hr hne
    obtain ⟨_,hlp,hl3⟩ := Finset.mem_filter.mp hl
    obtain ⟨_,hrp,hr3⟩ := Finset.mem_filter.mp hr
    apply Finset.disjoint_left.mpr
    intro p hpl hpr
    obtain ⟨hp,hl2,hld⟩ := Finset.mem_filter.mp hpl
    obtain ⟨_,hr2,hrd⟩ := Finset.mem_filter.mp hpr
    exact hne (h₁ n (f p) (hf p hp).1 (hf p hp).2
      (Finset.mem_filter.mp hp).2.2.2 l r hlp hrp hl3 hr3 hl2 hr2 hld hrd)
  have exists_p : ∃ p ∈ T, (f p).Prime := by
    by_contra! h
    have eq : L.biUnion B = T := by
      ext p
      constructor
      · intro hmem
        obtain ⟨l,_,hb⟩ := Finset.mem_biUnion.mp hmem
        exact (Finset.mem_filter.mp hb).1
      · intro hp
        obtain ⟨l,hl,hlp,hl3,hl2,hld⟩ := h₂ n (f p) (hf p hp).1 (hf p hp).2
          (Finset.mem_filter.mp hp).2.2.2 (h p hp)
        exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hlp,hl3⟩,
          Finset.mem_filter.mpr ⟨hp,hl2,hld⟩⟩
    apply h₃ n hn ho he
    exact (Finset.card_biUnion disj).symm.trans (congrArg Finset.card eq)
  obtain ⟨p,hp,hf'⟩ := exists_p
  obtain ⟨hi,hp',h6,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨h5,hpn⟩ := Finset.mem_Ioo.mp hi
  refine ⟨p,n-p,h5,by omega,by omega,?_,hp',h6,hf'⟩
  have cop (x : ℕ) (h : x.Prime) (hx : 5 < x) : x.gcd 30 = 1 := by
    apply h.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 30) hd
    clear * - hd hx hle h
    interval_cases x <;> norm_num at *
  have hmod (a : ℕ) : a.gcd 30 = (a%30).gcd 30 := by
    rw [Nat.gcd_comm a 30,Nat.gcd_rec,Nat.gcd_comm]
  have h1 := cop p hp' h5
  have h2 := cop (p+6) h6 (by omega)
  have h3 := cop (f p) hf' (by unfold f; omega)
  rw [hmod p] at h1
  rw [hmod (p+6),Nat.add_mod p 6 30] at h2
  constructor
  · have ht := Nat.mod_lt p (by decide : 0 < 30)
    clear * - h1 h2 ht
    interval_cases (p%30) <;> norm_num at *
  · let g := n-p
    change (p%30+g%30+(g%30)^2).gcd 30 = 1
    rw [show f p = p+g+g^2 by unfold f g; rw [Nat.add_sub_of_le hpn.le],
      hmod (p+g+g^2),Nat.add_mod (p+g) (g^2) 30,Nat.add_mod p g 30,Nat.pow_mod g 2 30] at h3
    rw [hmod (p%30+g%30+(g%30)^2),Nat.add_mod (p%30+g%30) ((g%30)^2) 30]
    exact h3

end OMA.R_oeis_a227898_R1_H2_R1_H2_R1_H2_R1
