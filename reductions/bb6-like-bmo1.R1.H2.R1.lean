import OMAReductions.R_bb6_like_bmo1_R1

/-!
# Two counters and a sparse obstruction for the BMO1-like holdout

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2610.22603 Appendix A.2 (D transitions)
-- Source: https://wiki.bbchallenge.org/w/images/0/07/BB6_holdouts_515.txt (line 341)

H1 and H2 ask for the local odd and even tape rules from Appendix A.2
in this project's list model. The left list is nearest first, so each
outer 10 becomes [false,true]. Arbitrary blank padding is allowed.

The arithmetic step H3 has no tape or time variable. In a traversal,
D(u,4s+1,r) represents the same pair (a,w) = (u+s,2s+r) until a boundary
is hit. In particular a landing at block size 5 starts with s = 1.
The only test imposed on the arithmetic orbit is at w = 2a or 2a+1.
At those visits it must avoid w = 6 * 2^j - j - 6 (in integer arithmetic).
Indeed a long jump doubles a+3, and after j such jumps the danger
w = 2a+2 pulls back to a single equation. All short jumps except the
tested reset give odd w and hence cannot start such a chain.
-/

namespace OMA.R_bb6_like_bmo1_R1_H2_R1
open OMA.S_bb6_like_bmo1

/-- Odd length block, with or without a preceding 10 pair. -/
def H1 : Prop :=
  let d := fun n a b w : ℕ => ∃ l r : ℕ,
    run n = some ⟨.D, List.replicate b true ++
      (List.replicate a [false,true]).flatten ++ List.replicate l false,
      true, List.replicate w true ++ List.replicate r false⟩
  ∀ n a k w : ℕ, d n a (2*k+1) w →
    ∃ m > n,
      (a = 0 → w ≤ 1 → d m 0 1 (2*k+2*w+2)) ∧
      (a = 0 → 2 ≤ w → d m 0 (2*k+4) (w-2)) ∧
      (0 < a → w ≤ 1 → d m (a-1) 1 (2*k+2*w+3)) ∧
      (0 < a → 2 ≤ w → d m (a-1) (2*k+5) (w-2))

/-- Even length block at the left boundary, with nonempty suffix. -/
def H2 : Prop :=
  let d := fun n a b w : ℕ => ∃ l r : ℕ,
    run n = some ⟨.D, List.replicate b true ++
      (List.replicate a [false,true]).flatten ++ List.replicate l false,
      true, List.replicate w true ++ List.replicate r false⟩
  ∀ n k w : ℕ, 1 ≤ w → d n 0 (2*k+2) w →
    ∃ m > n,
      (w ≤ 3 → d m (k+1) 1 (2*w-1)) ∧
      (4 ≤ w → d m (k+1) 5 (w-4))

/-- Arithmetic orbit cut at complete traversals, with sparse reset exclusions. -/
def H3 : Prop :=
  ∃ P : ℕ → ℕ → Prop, P 0 1 ∧ ∀ a w, P a w →
    (w < 2*a → P (a-w/2-1) (2*w+3)) ∧
    (2*a ≤ w → w ≤ 2*a+1 →
      P 0 (2*w+2) ∧ ∀ j : ℕ, w+6+j ≠ 6*2^j) ∧
    (2*a+3 ≤ w → w ≤ 2*a+5 → P (2*a+2) (2*(w-2*a-2)-1)) ∧
    (2*a+6 ≤ w → P (2*a+3) (w-2*a-4))

theorem protect (h : H3) :
  ∃ P : ℕ → ℕ → Prop, P 0 1 ∧ ∀ a w, P a w →
    w ≠ 2*a+2 ∧
    (w < 2*a → P (a-w/2-1) (2*w+3)) ∧
    (2*a ≤ w → w ≤ 2*a+1 →
      P 0 (2*w+2)) ∧
    (2*a+3 ≤ w → w ≤ 2*a+5 → P (2*a+2) (2*(w-2*a-2)-1)) ∧
    (2*a+6 ≤ w → P (2*a+3) (w-2*a-4)) := by
  obtain ⟨P,h0,trans⟩ := h
  let Q := fun a w : ℕ => P a w ∧
    (w % 2 = 1 ∨ ∀ j : ℕ, w+2*a+10+2*j ≠ (4*a+12)*2^j)
  refine ⟨Q,⟨h0,Or.inl rfl⟩,?_⟩
  rintro a w ⟨hp,hs⟩
  obtain ⟨small,reset,mid,big⟩ := trans a w hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases hs with ho | hd
    · omega
    · have h := hd 0
      rw [Nat.pow_zero,Nat.mul_one] at h
      omega
  · intro hw
    exact ⟨small hw,Or.inl (by omega)⟩
  · intro lo hi
    obtain ⟨p,avoid⟩ := reset lo hi
    refine ⟨p,Or.inr ?_⟩
    intro j eq
    apply avoid j
    change 2*w+2+2*0+10+2*j = 12*2^j at eq
    omega
  · intro lo hi
    exact ⟨mid lo hi,Or.inl (by omega)⟩
  · intro lo
    refine ⟨big lo,?_⟩
    rcases hs with ho | hd
    · exact Or.inl (by omega)
    right
    intro j eq
    apply hd (j+1)
    rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, ← Nat.mul_assoc]
    rw [show (4*a+12)*2 = 4*(2*a+3)+12 by omega]
    omega

theorem main : H1 → H2 → H3 → OMA.R_bb6_like_bmo1_R1.H2 := by
  intro odd even ar
  obtain ⟨P,p0,trans⟩ := protect ar
  let d := fun n a b w : ℕ => ∃ l r : ℕ,
    run n = some ⟨.D, List.replicate b true ++
      (List.replicate a [false,true]).flatten ++ List.replicate l false,
      true, List.replicate w true ++ List.replicate r false⟩
  let checkpoint := fun n : ℕ => ∃ u s r : ℕ, d n u (4*s+1) r ∧ P (u+s) (2*s+r)
  have start : checkpoint 13 := ⟨0,0,1,⟨1,1,rfl⟩,p0⟩
  have advance : ∀ n, checkpoint n → ∃ m > n, checkpoint m := by
    rintro n ⟨u,s,r,hd,hp⟩
    rw [show 4*s+1 = 2*(2*s)+1 by omega] at hd
    obtain ⟨m,hm,leftEnd,leftMore,rightEnd,rightMore⟩ := odd n u (2*s) r hd
    obtain ⟨avoid,small,reset,mid,big⟩ := trans _ _ hp
    by_cases hu : u = 0
    · subst u
      by_cases hr : r ≤ 1
      · refine ⟨m,hm,0,0,2*(2*s)+2*r+2,leftEnd rfl hr,?_⟩
        rw [show 2*0+(2*(2*s)+2*r+2) = 2*(2*s+r)+2 by omega]
        exact reset (by omega) (by omega)
      · have hb := leftMore rfl (by omega)
        rw [show 2*(2*s)+4 = 2*(2*s+1)+2 by omega] at hb
        obtain ⟨l,hl,few,many⟩ := even m (2*s+1) (r-2) (by omega) hb
        refine ⟨l,Nat.lt_trans hm hl,?_⟩
        by_cases short : r-2 ≤ 3
        · refine ⟨2*s+1+1,0,2*(r-2)-1,few short,?_⟩
          rw [show 2*s+1+1+0 = 2*(0+s)+2 by omega,
            show 2*0+(2*(r-2)-1) = 2*(2*s+r-2*(0+s)-2)-1 by omega]
          exact mid (by omega) (by omega)
        · refine ⟨2*s+1+1,1,r-2-4,many (by omega),?_⟩
          rw [show 2*s+1+1+1 = 2*(0+s)+3 by omega,
            show 2*1+(r-2-4) = 2*s+r-2*(0+s)-4 by omega]
          exact big (by omega)
    · refine ⟨m,hm,?_⟩
      by_cases hr : r ≤ 1
      · refine ⟨u-1,0,2*(2*s)+2*r+3,rightEnd (by omega) hr,?_⟩
        rw [show u-1+0 = u+s-(2*s+r)/2-1 by omega,
          show 2*0+(2*(2*s)+2*r+3) = 2*(2*s+r)+3 by omega]
        exact small (by omega)
      · have hb := rightMore (by omega) (by omega)
        rw [show 2*(2*s)+5 = 4*(s+1)+1 by omega] at hb
        refine ⟨u-1,s+1,r-2,hb,?_⟩
        rw [show u-1+(s+1) = u+s by omega, show 2*(s+1)+(r-2) = 2*s+r by omega]
        exact hp
  have late (t : ℕ) : ∃ n ≥ t, checkpoint n := by
    induction t with
    | zero => exact ⟨13,Nat.zero_le _,start⟩
    | succ t ih =>
      obtain ⟨n,hn,h⟩ := ih
      obtain ⟨m,hm,k⟩ := advance n h
      exact ⟨m,by omega,k⟩
  intro t _ halt
  have stuck (n : ℕ) (hn : t ≤ n) : run n = none := by
    induction hn with
    | refl => exact halt
    | step _ ih => rw [run,ih]; rfl
  obtain ⟨n,hn,u,s,r,⟨l,b,e⟩,_⟩ := late t
  rw [stuck n hn] at e
  contradiction

end OMA.R_bb6_like_bmo1_R1_H2_R1
