import OMAReductions.R_oeis_a092937_c2_R1

open Finset OMA.S_oeis_a092937_c2

namespace PrimeWindows

noncomputable def left (k : ℕ) := sSup {p : ℕ | p < 2*k ∧ p.Prime}
noncomputable def right (k : ℕ) := sInf {q : ℕ | 2*k < q ∧ q.Prime}

def Gap (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ ∀ t ∈ Ioo p q, ¬ t.Prime

lemma around (k : ℕ) (hk : 2 ≤ k) :
    3 ≤ left k ∧ left k < 2*k ∧ 2*k < right k ∧ Gap (left k) (right k) := by
  have b : BddAbove {p : ℕ | p < 2*k ∧ p.Prime} := ⟨2*k,fun _ h => h.1.le⟩
  have l : 3 ∈ {p : ℕ | p < 2*k ∧ p.Prime} := ⟨by omega,Nat.prime_three⟩
  have a : left k < 2*k ∧ (left k).Prime := Nat.sSup_mem ⟨3,l⟩ b
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (2*k+1)
  have c : 2*k < right k ∧ (right k).Prime :=
    Nat.sInf_mem (s := {q : ℕ | 2*k < q ∧ q.Prime}) ⟨q,by exact ⟨hq,pq⟩⟩
  refine ⟨le_csSup b l,a.1,c.1,a.2,c.2,?_⟩
  intro t ht pt
  obtain ⟨lo,hi⟩ := mem_Ioo.mp ht
  rcases lt_trichotomy t (2*k) with h|rfl|h
  · exact lo.not_ge (le_csSup b ⟨h,pt⟩)
  · have := pt.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 k)
    omega
  · exact hi.not_ge (Nat.sInf_le (s := {q : ℕ | 2*k < q ∧ q.Prime}) ⟨h,pt⟩)

lemma endpoints {k p q : ℕ} (hk : 2 ≤ k) (gap : Gap p q) (l : p < 2*k) (r : 2*k < q) :
    left k = p ∧ right k = q := by
  obtain ⟨_,u,v,g⟩ := around k hk
  have cmp (t : ℕ) (ht : t.Prime) := And.intro
    (show ¬ (p < t ∧ t < q) from fun h => gap.2.2 t (mem_Ioo.mpr h) ht)
    (show ¬ (left k < t ∧ t < right k) from fun h => g.2.2 t (mem_Ioo.mpr h) ht)
  have := cmp p gap.1
  have := cmp q gap.2.1
  have := cmp _ g.1
  have := cmp _ g.2.1
  omega

end PrimeWindows
open PrimeWindows

theorem OMA.solution : OMA.R_oeis_a092937_c2_R1.H1 := by
  classical
  intro n d _ P
  unfold gapFrequency
  have aux (k : ℕ) (hk : 2 ≤ k) :
      surroundingPrimeGap (2*k) = d ↔ left k + d = right k := by
    obtain ⟨_,u,v,_⟩ := around k hk
    change right k - left k = d ↔ _
    omega
  rw [card_eq_sum_card_fiberwise (f := left) (t := P) (by
    intro k hk
    obtain ⟨hK,hd⟩ := mem_filter.mp hk
    obtain ⟨a,b⟩ := mem_Icc.mp hK
    obtain ⟨c,u,v,g⟩ := around k a
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨c,by omega⟩, ?_⟩
    change Gap (left k) (left k+d)
    rwa [(aux k a).mp hd])]
  refine sum_congr rfl fun p hp => congrArg Finset.card ?_
  have g : Gap p (p+d) := (mem_filter.mp hp).2
  ext k
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨h,hd⟩,rfl⟩
    have a := (mem_Icc.mp h).1
    obtain ⟨_,u,v,_⟩ := around k a
    exact ⟨h,u,by rwa [(aux k a).mp hd]⟩
  · rintro ⟨h,u,v⟩
    have a := (mem_Icc.mp h).1
    obtain ⟨x,y⟩ := endpoints a g u v
    exact ⟨⟨h,(aux k a).mpr (by rw [x,y])⟩,x⟩
