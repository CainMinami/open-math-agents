import OMAReductions.R_oeis_a337065_R1

-- Credit: @djinyus
-- Credit: @Aranduil for the boundary identity and monotonicity lemmas in R1
-- Source: https://oeis.org/A337065
/-
For a later start at distance j, the excess endpoint length d is at most
blockSum s j divided by the prime at s+N. Give each j a consecutive interval
of codes of precisely that size. The codes determine the original length,
so a budget of N/32 discards a whole initial segment of possible starts.
For all other collisions invert the sum as a function of its start, leaving
one crossing test per competing length. Split these tests at m^4 = k^3.
-/

namespace OMA.R_oeis_a337065_R1_H2_R1

open OMA.S_oeis_a337065 Finset
open OMA.R_oeis_a337065_R1 (prime_strict sum_strict start_strict boundary_sums)
open scoped Classical

private theorem prefix_mono (f : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    ∑ i ∈ range j, f i ≤ ∑ i ∈ range k, f i :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

private theorem ranked {X : Type} {L : ℕ} (f : ℕ → ℕ) (j d : X → ℕ)
    (fits : ∀ x, d x < f (j x))
    (budget : ∀ x, ∑ i ∈ range (j x+1), f i ≤ L)
    (inj : ∀ x y, j x = j y → d x = d y → x = y) : Nat.card X ≤ L := by
  let code : X → Fin L := fun x => ⟨(∑ i ∈ range (j x), f i) + d x, by
    have := budget x
    rw [sum_range_succ] at this
    exact (Nat.add_lt_add_left (fits x) _).trans_le this⟩
  have lt (x y : X) (h : j x < j y) : (code x).val < (code y).val := by
    have cmp := prefix_mono f (show j x + 1 ≤ j y by omega)
    rw [sum_range_succ] at cmp
    exact lt_of_lt_of_le (Nat.add_lt_add_left (fits x) _)
      (cmp.trans (Nat.le_add_right _ _))
  have hi : Function.Injective code := by
    intro x y he
    have eq := congrArg Fin.val he
    rcases lt_trichotomy (j x) (j y) with l | e | g
    · exact ((lt x y l).ne eq).elim
    · simp only [code,e] at eq
      exact inj x y e (Nat.add_left_cancel eq)
    · exact ((lt y x g).ne eq.symm).elim
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective code hi

private theorem initial_budget (s N : ℕ) :
    let f := fun i => blockSum s (i+1) / Nat.nth Nat.Prime (s+N)
    32 * Set.ncard {r : Fin N | ∃ t m : ℕ, s < t ∧ m < N+r.val ∧
      blockSum t m = blockSum s (N+r.val) ∧
      32 * (∑ i ∈ range (t-s), f i) ≤ N} ≤ N := by
  intro f
  let A := {r : Fin N | ∃ t m : ℕ, s < t ∧ m < N+r.val ∧
    blockSum t m = blockSum s (N+r.val) ∧
    32 * (∑ i ∈ range (t-s), f i) ≤ N}
  have ex (r : A) : ∃ j d : ℕ, d < f j ∧ (∑ i ∈ range (j+1), f i) ≤ N/32 ∧
      blockSum s (j+1) = blockSum (s+(N+r.val.val)) (d+1) := by
    obtain ⟨t,m,ht,hm,eq,budget⟩ := r.property
    obtain ⟨d,hd,_,h⟩ := boundary_sums ht hm eq
    have cap : d * Nat.nth Nat.Prime (s+N) ≤ blockSum s (t-s) := by
      rw [h]
      calc
        _ = ∑ _i ∈ range d, Nat.nth Nat.Prime (s+N) := by simp
        _ ≤ _ := sum_le_sum (fun i _ => prime_strict.monotone (by omega))
    have hdiv := (Nat.le_div_iff_mul_le (Nat.prime_nth_prime (s+N)).pos).mpr cap
    refine ⟨t-s-1,d-1,?_⟩
    rw [show t-s-1+1=t-s by omega, show d-1+1=d by omega]
    refine ⟨?_,by omega,h⟩
    unfold f
    rw [show t-s-1+1=t-s by omega]
    omega
  choose j d hj using ex
  have card : Nat.card A ≤ N/32 := by
    apply ranked f j d (fun x => (hj x).1) (fun x => (hj x).2.1)
    intro x y ej ed
    have h := (hj x).2.2
    rw [ej,ed] at h
    have e := (start_strict (Nat.succ_pos (d y))).injective (h.symm.trans (hj y).2.2)
    exact Subtype.ext (Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel e)))
  change 32 * Nat.card A ≤ N
  omega

private theorem crossing {t m v : ℕ} (hm : 2 ≤ m) (h : blockSum t m = v) :
    sInf {u : ℕ | v ≤ blockSum u m} = t := by
  have mem : t ∈ {u : ℕ | v ≤ blockSum u m} := h.ge
  refine le_antisymm (Nat.sInf_le mem) ?_
  have hi : v ≤ blockSum (sInf {u : ℕ | v ≤ blockSum u m}) m :=
    Nat.sInf_mem (show {u : ℕ | v ≤ blockSum u m}.Nonempty from ⟨t,mem⟩)
  exact (start_strict (by omega : 0 < m)).le_iff_le.mp (h.le.trans hi)

/-- The lower range of competing lengths after removing the initial codes. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    let f := fun i => blockSum s (i+1) / Nat.nth Nat.Prime (s+N)
    32 * Set.ncard {r : Fin N | ∃ m : ℕ, 2 ≤ m ∧ m < N+r.val ∧ N+r.val < m^2 ∧
      m^4 ≤ (N+r.val)^3 ∧
      let t := sInf {u : ℕ | blockSum s (N+r.val) ≤ blockSum u m}
      s < t ∧ N < 8*(t-s)^2 ∧ t < blockSum s (N+r.val) ∧
      N < 32 * (∑ i ∈ range (t-s), f i) ∧ blockSum t m = blockSum s (N+r.val)} ≤ 7*N

/-- The upper range of competing lengths after removing the initial codes. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    let f := fun i => blockSum s (i+1) / Nat.nth Nat.Prime (s+N)
    4 * Set.ncard {r : Fin N | ∃ m : ℕ, 2 ≤ m ∧ m < N+r.val ∧ N+r.val < m^2 ∧
      (N+r.val)^3 < m^4 ∧
      let t := sInf {u : ℕ | blockSum s (N+r.val) ≤ blockSum u m}
      s < t ∧ N < 8*(t-s)^2 ∧ t < blockSum s (N+r.val) ∧
      N < 32 * (∑ i ∈ range (t-s), f i) ∧ blockSum t m = blockSum s (N+r.val)} ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a337065_R1.H2 := by
  intro low high s
  obtain ⟨L,hL⟩ := low s
  obtain ⟨M,hM⟩ := high s
  refine ⟨max L M,?_⟩
  intro N hn
  let f := fun i => blockSum s (i+1) / Nat.nth Nat.Prime (s+N)
  let A := {r : Fin N | ∃ t m : ℕ, s < t ∧ m < N+r.val ∧
    blockSum t m = blockSum s (N+r.val) ∧
    32 * (∑ i ∈ range (t-s), f i) ≤ N}
  let B := {r : Fin N | ∃ m : ℕ, 2 ≤ m ∧ m < N+r.val ∧ N+r.val < m^2 ∧
      m^4 ≤ (N+r.val)^3 ∧
      let t := sInf {u : ℕ | blockSum s (N+r.val) ≤ blockSum u m}
      s < t ∧ N < 8*(t-s)^2 ∧ t < blockSum s (N+r.val) ∧
      N < 32 * (∑ i ∈ range (t-s), f i) ∧ blockSum t m = blockSum s (N+r.val)}
  let C := {r : Fin N | ∃ m : ℕ, 2 ≤ m ∧ m < N+r.val ∧ N+r.val < m^2 ∧
      (N+r.val)^3 < m^4 ∧
      let t := sInf {u : ℕ | blockSum s (N+r.val) ≤ blockSum u m}
      s < t ∧ N < 8*(t-s)^2 ∧ t < blockSum s (N+r.val) ∧
      N < 32 * (∑ i ∈ range (t-s), f i) ∧ blockSum t m = blockSum s (N+r.val)}
  have ha : 32 * A.ncard ≤ N := initial_budget s N
  have hb : 32 * B.ncard ≤ 7*N := hL N (by omega)
  have hc : 4 * C.ncard ≤ N := hM N (by omega)
  have bound : 2 * (A ∪ (B ∪ C)).ncard ≤ N := by
    have := Set.ncard_union_le A (B ∪ C)
    have bc := Set.ncard_union_le B C
    omega
  refine le_trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard ?_)) bound
  rintro r ⟨t,m,ht,hfar,htop,hm,hk,hsq,he⟩
  by_cases near : 32 * (∑ i ∈ range (t-s), f i) ≤ N
  · exact Or.inl ⟨t,m,ht,hk,he,near⟩
  have far := lt_of_not_ge near
  have hit := crossing hm he
  rcases le_or_gt (m^4) ((N+r.val)^3) with short|long
  · refine Or.inr (Or.inl ⟨m,hm,hk,hsq,short,?_⟩)
    rw [hit]
    exact ⟨ht,hfar,htop,far,he⟩
  · refine Or.inr (Or.inr ⟨m,hm,hk,hsq,long,?_⟩)
    rw [hit]
    exact ⟨ht,hfar,htop,far,he⟩

end OMA.R_oeis_a337065_R1_H2_R1
