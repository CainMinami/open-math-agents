import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1

-- Reduction oeis-a360931-c2.R2.H2.R1.H1.R1.H4.R1 of step oeis-a360931-c2.R2.H2.R1.H1.R1.H4
-- Credit: @al5ar8

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H4_R1


/-!
A finite covering of the high tail in A360931.

The first count tests a single residue class against the earlier
prefix, without consulting its next output. The second only looks for
three values with no small prime factors and two even separators.

Write x,y,z for consecutive labels and p for the least factor of x.
If z exceeds 4T, the residue class of y modulo p is full through 4T.
Unless this is charged in the first count, y is at most 2T and y+p
is unused. Then z=y+p. The lower bound uses the factor witnessing
the actual jump, which need not be p. Iterate at three positions
spaced two apart, starting at z>10T. Each uncharged step loses at
most 2T. Oddness then forces the separators in the second count.

Source: https://oeis.org/A360931. The parent orbit lemmas build on
the work of @PythonProgrammer77 and @samyycX.
-/
open Finset OMA.S_oeis_a360931_c2
open OMA.R_oeis_a360931_c2_R2_H2_R1 (orbit_facts)

/-- Count full residue classes only at positions with a large second
input or a previously occupied first positive candidate. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let f := fun i => a (i+1)
    let P := (range T).filter fun j =>
      2 ≤ j ∧ (∀ m ∈ Icc 2 (4*T), f (j-1) ≡ m [MOD (f (j-2)).minFac] →
        m ∈ (range j).image f) ∧
      (2*T < f (j-1) ∨ f (j-1)+(f (j-2)).minFac ∈ (range j).image f)
    12288*(P.card:ℝ)*Real.log (T+1:ℕ) ≤ T

/-- Count alternating patterns of three rough values and two evens.
Only the entries strictly preceding the tested position are used. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let f := fun i => a (i+1)
    let R := (range T).filter fun j =>
      6 ≤ j ∧ 4*T < (f (j-6)).minFac ∧ Even (f (j-5)) ∧
      4*T < (f (j-4)).minFac ∧ Even (f (j-3)) ∧ 4*T < (f (j-2)).minFac
    4096*(R.card:ℝ)*Real.log (T+1:ℕ) ≤ T

theorem first_candidate {f : ℕ → ℕ} (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {T i : ℕ} (hz : 4*T < f (i+2)) :
    let p := (f i).minFac
    let y := f (i+1)
    let S := (range (i+2)).image f
    ((∀ m ∈ Icc 2 (4*T), y ≡ m [MOD p] → m ∈ S) ∧
      (2*T < y ∨ y+p ∈ S)) ∨
      (y ≤ 2*T ∧ f (i+2) = y+p) := by
  intro p y S
  have pp : p.Prime := Nat.minFac_prime (by have := pos i;omega)
  have dv : p ∣ f i := Nat.minFac_dvd _
  have available (z : ℕ) (hz : 2 ≤ z) (hm : y ≡ z [MOD p]) (hn : z ∉ S) :
      f (i+2) ≤ z := by
    refine choose i z hz ?_ ⟨p,pp,dv,hm⟩
    intro j hj he
    exact hn (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩)
  by_cases hc : 2*T < y ∨ y+p ∈ S
  · refine Or.inl ⟨?_,hc⟩
    intro m hm he
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    by_contra hn
    exact (not_le.mpr hz) ((available m hl he hn).trans hu)
  obtain ⟨hy,hnew⟩ := not_or.mp hc
  have hy' : y ≤ 2*T := le_of_not_gt hy
  have hu : f (i+2) ≤ y+p :=
    available _ ((pos _).trans (Nat.le_add_right y p))
      (by show y%p = (y+p)%p; rw [Nat.add_mod_right]) hnew
  obtain ⟨q,hq,hd,hm⟩ := valid i
  have hdiv : q ∣ f (i+2)-y := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.ofNat_sub (by omega : y ≤ f (i+2))]
    exact Nat.modEq_iff_dvd.mp hm
  have hl : p ≤ f (i+2)-y :=
    (Nat.minFac_le_of_dvd hq.two_le hd).trans (Nat.le_of_dvd (by omega) hdiv)
  exact Or.inr ⟨hy',by omega⟩

theorem even_between {x y z T : ℕ} (ht : 1 ≤ T) (hx : 2 ≤ x)
    (hx' : 4*T < x.minFac) (hz' : 4*T < z.minFac)
    (he : z = y+x.minFac) : Even y := by
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  rcases z.even_or_odd with h|⟨v,hv⟩
  · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (even_iff_two_dvd.mp h)
    omega
  exact ⟨v-u,by omega⟩

theorem cover_count {H P R : Finset ℕ}
    (h : ∀ j ∈ H, j ∈ P ∨ (2 ≤ j ∧ j-2 ∈ P) ∨ (4 ≤ j ∧ j-4 ∈ P) ∨ j ∈ R) :
    H.card ≤ 3*P.card + R.card := by
  let U := P.image (fun i => i+2)
  let V := P.image (fun i => i+4)
  have hs : H ⊆ ((P ∪ U) ∪ V) ∪ R := by
    intro j hj
    rcases h j hj with h|⟨hl,h⟩|⟨hl,h⟩|h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨j-2,h,Nat.sub_add_cancel hl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j-4,h,Nat.sub_add_cancel hl⟩))
    · exact mem_union_right _ h
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hu : U.card ≤ P.card := card_image_le
  have hv : V.card ≤ P.card := card_image_le
  have := card_union_le P U
  have := card_union_le (P ∪ U) V
  omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.H4 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩
  refine ⟨10,b₁+b₂+1,?_⟩
  intro n hn T S
  let f := fun i => a (i+1)
  let P := (range T).filter fun j =>
    2 ≤ j ∧ (∀ m ∈ Icc 2 (4*T), f (j-1) ≡ m [MOD (f (j-2)).minFac] →
      m ∈ (range j).image f) ∧
    (2*T < f (j-1) ∨ f (j-1)+(f (j-2)).minFac ∈ (range j).image f)
  let R := (range T).filter fun j =>
    6 ≤ j ∧ 4*T < (f (j-6)).minFac ∧ Even (f (j-5)) ∧
    4*T < (f (j-4)).minFac ∧ Even (f (j-3)) ∧ 4*T < (f (j-2)).minFac
  let H := (range T).filter fun j => 10*T < f j
  have hT : 1 ≤ T := by dsimp only [T];omega
  obtain ⟨_,pos,choose,valid,h₀,h₁'⟩ := orbit_facts
  change f 0 = 2 at h₀
  change f 1 = 3 at h₁'
  have test (j : ℕ) (hj : j < T) (hz : 4*T < f j) :
      j ∈ P ∨ (2 ≤ j ∧ f (j-1) ≤ 2*T ∧ f j = f (j-1)+(f (j-2)).minFac) := by
    have h : 2 ≤ j := by
      by_contra! he
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> omega
    have ha : j-2+2 = j := by omega
    have hb : j-2+1 = j-1 := by omega
    have ht := first_candidate (f:=f) pos choose valid (i:=j-2) (T:=T) (by rwa [ha])
    dsimp only at ht
    rw [ha,hb] at ht
    rcases ht with ht|ht
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hj,h,ht⟩)
    exact Or.inr ⟨h,ht⟩
  have lower (i : ℕ) : (f i).minFac ≤ f i :=
    Nat.minFac_le_of_dvd (pos i) (dvd_refl _)
  have hc : H.card ≤ 3*P.card+R.card := by
    apply cover_count
    intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    have hj := mem_range.mp hj
    rcases test j hj (by omega) with h|⟨hj₂,hy,hx⟩
    · exact Or.inl h
    have hq : 8*T < (f (j-2)).minFac := by omega
    have hq' := lower (j-2)
    rcases test (j-2) (by omega) (by omega) with h|⟨hj₄,hv,hw⟩
    · exact Or.inr (Or.inl ⟨hj₂,h⟩)
    rw [Nat.sub_sub,Nat.sub_sub] at hw
    rw [Nat.sub_sub] at hv
    norm_num at hw hv
    have hu : 4*T < (f (j-4)).minFac := by omega
    have hu6 : 6*T < (f (j-4)).minFac := by omega
    have hu' := lower (j-4)
    rcases test (j-4) (by omega) (by omega) with h|⟨hj₆,hb,ha⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,h⟩))
    rw [Nat.sub_sub,Nat.sub_sub] at ha
    rw [Nat.sub_sub] at hb
    norm_num at ha hb
    have hm : 4*T < (f (j-6)).minFac := by omega
    have h₃ := even_between (z:=f (j-2)) hT (pos (j-4)) hu (by omega) hw
    have h₅ := even_between hT (pos (j-6)) hm hu ha
    exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_range.mpr hj,by omega,by omega,h₅,hu,h₃,by omega⟩)))
  have hhigh : S.filter (fun x => 10*T < x) ⊆ H.image f := by
    intro x hx
    obtain ⟨hs,hh⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hh⟩,rfl⟩
  have hcount : (((S.filter (fun x => 10*T < x)).card):ℝ) ≤ 3*(P.card:ℝ)+R.card := by
    exact_mod_cast ((card_le_card hhigh).trans card_image_le).trans hc
  have hp : 12288*(P.card:ℝ)*Real.log (T+1:ℕ) ≤ T := h₁ n (by omega)
  have hr : 4096*(R.card:ℝ)*Real.log (T+1:ℕ) ≤ T := h₂ n (by omega)
  have ht : 0 ≤ Real.log (T+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T+1 by omega))
  linarith only [hp,hr,mul_le_mul_of_nonneg_right hcount ht]

end OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H4_R1
