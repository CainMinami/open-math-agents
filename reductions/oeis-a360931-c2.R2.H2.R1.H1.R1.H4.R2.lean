import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1

-- Reduction oeis-a360931-c2.R2.H2.R1.H1.R1.H4.R2 of step oeis-a360931-c2.R2.H2.R1.H1.R1.H4
-- Credit: @al5ar8

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H4_R2
/-!
An alternative route to the distant tail. A composite sending a label
above 2R has a full class up to 2R for every prime dividing it. H1 is
a finite sieve estimate with no occurrence of the sequence. It charges
all such composite sources up to 4R to the mass in the previous shell.
H2 looks only at prime sources. It counts a jump once for each scale
where the source is at most 4R and the output is above 2R.

A source above 4R is already in the next tail, regardless of how
far its output fell. This gives a telescoping inequality. Applying it
twice gains a second inverse logarithm on the composite error.

Source: https://oeis.org/A360931, Sudharsan Rajendiran.
The ancestor orbit facts build on @PythonProgrammer77 and @samyycX.
-/
open Finset OMA.S_oeis_a360931_c2
open OMA.R_oeis_a360931_c2_R2_H2_R1 (orbit_facts)

/-- Static estimate in a sparse shell, valid for arbitrary finite sets. -/
def H1 : Prop :=
  ∀ (S V : Finset ℕ) (R : ℕ), 1 ≤ R → 32*((Ioc R (2*R) ∩ S).card+1) ≤ R →
    (∀ x ∈ V, 2 ≤ x ∧ x ≤ 4*R ∧ ¬ x.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ x →
        ∃ u < q, ∀ m ∈ Icc 2 (2*R), m % q = u → m ∈ S) →
    (V.card:ℝ)*Real.log (R+1:ℕ) ≤ 2048*((Ioc R (2*R) ∩ S).card:ℝ)

/-- The cumulative cost of large jumps from prime inputs. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n ≥ b, ∀ m : ℕ,
    let T := 2*n
    let f := fun i => a (i+1)
    let fee := fun R => ((range (T-2)).filter fun i =>
      (f i).Prime ∧ f i ≤ 4*R ∧ 2*R < f (i+2)).card
    4096*((∑ k ∈ range m, fee (64*T*2^k) : ℕ):ℝ)*Real.log (T+1:ℕ) ≤ T

set_option maxHeartbeats 1400000 in
theorem move (sieve : H1) {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (h0 : f 0 = 2) (h1 : f 1 = 3)
    {T R : ℕ} (ht : 1 ≤ T) (hr : 64*T ≤ R) :
    let S := (range T).image f
    let H := fun r => (S.filter fun x => r < x).card
    let P := (range (T-2)).filter fun i =>
      (f i).Prime ∧ f i ≤ 4*R ∧ 2*R < f (i+2)
    ((H (2*R):ℝ))*Real.log (T+1:ℕ) + 2048*(H (2*R):ℝ) ≤
      ((H (4*R):ℝ)+P.card)*Real.log (T+1:ℕ) + 2048*(H R:ℝ) := by
  intro S H P
  let B := (range (T-2)).filter fun i => 2*R < f (i+2)
  let V := (B.image f).filter fun x => x ≤ 4*R ∧ ¬ x.Prime
  let W := Ioc R (2*R) ∩ S
  have hS : S.card = T := by unfold S;rw [card_image_of_injective _ inj,card_range]
  have hW : W.card ≤ T := (card_le_card inter_subset_right).trans hS.le
  have hv : ∀ x ∈ V, 2 ≤ x ∧ x ≤ 4*R ∧ ¬ x.Prime ∧
      ∀ q : ℕ, q.Prime → q ∣ x → ∃ u < q, ∀ m ∈ Icc 2 (2*R), m % q = u → m ∈ S := by
    intro x hx
    obtain ⟨hi,hx,hp⟩ := mem_filter.mp hx
    obtain ⟨i,hindex,rfl⟩ := mem_image.mp hi
    obtain ⟨hrange,hz⟩ := mem_filter.mp hindex
    have hit := mem_range.mp hrange
    refine ⟨pos _,hx,hp,?_⟩
    intro q hq hd
    refine ⟨f (i+1)%q,Nat.mod_lt _ hq.pos,?_⟩
    intro m hm he
    obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
    by_contra hn
    have hc := choose i m hm (fun j hj hjm =>
      hn (mem_image.mpr ⟨j,mem_range.mpr (by omega),hjm⟩)) ⟨q,hq,hd,he.symm⟩
    exact (not_le.mpr hz) (hc.trans hm')
  have hb := sieve S V R (by omega) (by change 32*(W.card+1) ≤ R;omega) hv
  have hlim : H (2*R) ≤ B.card := by
    apply le_trans _ (card_image_le (s:=B) (f:=fun i => f (i+2)))
    apply card_le_card
    intro x hx
    obtain ⟨hi,hx⟩ := mem_filter.mp hx
    obtain ⟨i,hindex,rfl⟩ := mem_image.mp hi
    have hit := mem_range.mp hindex
    have he : i-2+2=i := by
      by_cases e : i=0
      · rw [e,h0] at hx;omega
      by_cases e' : i=1
      · rw [e',h1] at hx;omega
      omega
    exact mem_image.mpr ⟨i-2,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [he]⟩,
      by rw [he]⟩
  have hsub : B.image f ⊆ (S.filter fun x => 4*R < x) ∪ P.image f ∪ V := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi',hz⟩ := mem_filter.mp hi
    by_cases he : f i ≤ 4*R
    · by_cases hp : (f i).Prime
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,
          mem_filter.mpr ⟨hi',hp,he,hz⟩,rfl⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,he,hp⟩)
    have := mem_range.mp hi'
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,lt_of_not_ge he⟩))
  have hcnt : H (2*R) ≤ H (4*R) + P.card + V.card := by
    rw [←card_image_of_injective B inj] at hlim
    exact hlim.trans ((card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _)) _)))
  have heq : W.card + H (2*R) = H R := by
    have he : W = (S.filter (fun x => R < x)) \ (S.filter (fun x => 2*R < x)) := by
      ext x
      simp only [W,mem_inter,mem_Ioc,mem_sdiff,mem_filter]
      grind
    rw [he]
    apply card_sdiff_add_card_eq_card
    intro x hx
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have hl := Real.log_le_log (by positivity : (0:ℝ) < ((T+1:ℕ):ℝ))
    (by exact_mod_cast Nat.add_le_add_right (show T ≤ R by omega) 1 :
      ((T+1:ℕ):ℝ) ≤ ((R+1:ℕ):ℝ))
  have hp : 0 ≤ Real.log (T+1:ℕ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T+1 by omega))
  have h₁ : (H (2*R):ℝ) ≤ H (4*R) + (P.card:ℝ) + V.card := by exact_mod_cast hcnt
  have h₂ : (W.card:ℝ) + H (2*R) = H R := by exact_mod_cast heq
  change (V.card:ℝ)*_ ≤ 2048*(W.card:ℝ) at hb
  linarith only [h₂,hb,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) V.card),
    mul_le_mul_of_nonneg_right h₁ hp]

theorem telescope (S : Finset ℕ) (P : ℕ → ℕ) (T : ℕ) (t : ℝ)
    (ht : 1 ≤ T)
    (step : ∀ R ≥ 64*T,
      let H := fun r => (S.filter fun x => r < x).card
      (H (2*R):ℝ)*t + 2048*(H (2*R):ℝ) ≤ ((H (4*R):ℝ)+P R)*t + 2048*(H R:ℝ))
    (B : ℕ) (hb : 64*T ≤ B)
    (cost : ∀ m : ℕ, 4096*((∑ k ∈ range m, P (B*2^k):ℕ):ℝ)*t ≤ T) :
    let H := fun r => (S.filter fun x => r < x).card
    4096*((H (2*B):ℝ)*t - 2048*(H B:ℝ)) ≤ T := by
  intro H
  have total (m : ℕ) :
      (H (2*B):ℝ)*t + 2048*(H (B*2^m):ℝ) ≤
        ((H (2*(B*2^m)):ℝ)+((∑ k ∈ range m, P (B*2^k) : ℕ):ℝ))*t + 2048*(H B:ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h₀ : B ≤ B*2^m := Nat.le_mul_of_pos_right _ (by positivity)
      have h := step _ (hb.trans h₀)
      change (H (2*(B*2^m)):ℝ)*t + 2048*(H (2*(B*2^m)):ℝ) ≤
        ((H (4*(B*2^m)):ℝ)+P (B*2^m))*t + 2048*(H (B*2^m):ℝ) at h
      rw [show B*2^(m+1)=2*(B*2^m) by ring,
        show 2*(2*(B*2^m))=4*(B*2^m) by ring,sum_range_succ,Nat.cast_add]
      linarith only [ih,h]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (S.sup id) (by decide : 1 < (2:ℕ))
  have hb' : 2^m ≤ B*2^m := Nat.le_mul_of_pos_left _ (by omega)
  have hzero : H (2*(B*2^m)) = 0 := by
    have he : (S.filter fun x => 2*(B*2^m) < x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hs,hx⟩ := mem_filter.mp hx
      have hl : x ≤ S.sup id := le_sup (f:=id) hs
      omega
    unfold H;rw [he,card_empty]
  have h := total m
  rw [hzero,Nat.cast_zero] at h
  linarith only [h,cost m,Nat.cast_nonneg (α:=ℝ) (H (B*2^m))]

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.H4 := by
  rintro hs ⟨b,hb⟩
  obtain ⟨c,_,hc⟩ := OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.log_start (4096*2048*2049)
  refine ⟨256,b+c+1,?_⟩
  intro n hn T S
  let f := fun i => a (i+1)
  let t := Real.log (T+1:ℕ)
  let H := fun r => (S.filter fun x => r < x).card
  let P := fun R => ((range (T-2)).filter fun i =>
    (f i).Prime ∧ f i ≤ 4*R ∧ 2*R < f (i+2)).card
  have ht : 1 ≤ T := by unfold T;omega
  have hlog : 4096*2048*2049 ≤ t := (hc T (by unfold T;omega)).le
  have ht' : 0 ≤ t := by linarith
  obtain ⟨inj,pos,choose,_,h0,h1⟩ := orbit_facts
  have core := telescope S P T t ht (fun R hr => move hs inj pos choose h0 h1 ht hr)
  have cost (m : ℕ) : 4096*((∑ k ∈ range m, P (64*T*2^k):ℕ):ℝ)*t ≤ T := hb n (by omega) m
  have other (m : ℕ) : 4096*((∑ k ∈ range m, P (128*T*2^k):ℕ):ℝ)*t ≤ T := by
    have h := cost (m+1)
    rw [sum_range_succ'] at h
    apply le_trans _ h
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by norm_num)) ht'
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [show 128*T*2^i=64*T*2^(i+1) by ring]
  have h₁ := core (64*T) (le_refl (64*T)) cost
  have h₂ := core (128*T) (by omega) other
  dsimp only at h₁ h₂
  rw [show 2*(64*T)=128*T by ring] at h₁
  rw [show 2*(128*T)=256*T by ring] at h₂
  have small : (H (64*T):ℝ) ≤ T := by
    exact_mod_cast ((card_filter_le _ _).trans (show S.card ≤ T from
      card_image_le.trans (card_range _).le))
  change 4096*((H (128*T):ℝ)*t - 2048*(H (64*T):ℝ)) ≤ T at h₁
  change 4096*((H (256*T):ℝ)*t - 2048*(H (128*T):ℝ)) ≤ T at h₂
  have h₃ : (H (128*T):ℝ)*t ≤ 2049*(T:ℝ) := by
    linarith only [h₁,small,Nat.cast_nonneg (α:=ℝ) T]
  change 2048*(H (256*T):ℝ)*t ≤ T
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) (H (128*T)))]

end OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H4_R2
