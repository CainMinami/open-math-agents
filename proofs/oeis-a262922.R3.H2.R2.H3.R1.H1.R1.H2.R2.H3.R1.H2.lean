import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1
import Mathlib

open Finset OMA.S_oeis_a262922

private lemma jump {w U t a a' b b' d d' : ℕ}
    (hu : w*U ≤ a) (hw : 4*t*U ≤ w)
    (ha : a < a') (hb : b ≤ b'+2*t) (he : a ≤ d*b)
    (he' : 2 ≤ d' → a' = d'*b')
    (hd : 0 < d) (hd' : 0 < d') :
    4*a + w*(U-min d U) + (if min d U = min d' U then 0 else w) ≤
      4*a' + w*(U-min d' U) := by
  have v := min_le_right d U
  have v' := min_le_right d' U
  rw [Nat.mul_sub, Nat.mul_sub]
  have r := Nat.mul_le_mul_left w v
  have r' := Nat.mul_le_mul_left w v'
  split
  next eq => rw [eq]; omega
  next neq =>
    rcases lt_or_gt_of_ne neq with h|h
    · have hdu : d < U := by omega
      have hdd : d < d' := by omega
      rw [min_eq_left hdu.le] at h ⊢
      have h0 := he' (by omega)
      have hwb : w ≤ b := by
        apply Nat.le_of_mul_le_mul_right _ hd
        rw [Nat.mul_comm b]
        exact (Nat.mul_le_mul_left _ hdu.le).trans (hu.trans he)
      let j := min d' U - d
      have hj : 0 < j := by dsimp [j]; omega
      have hj' : d+j = min d' U := by dsimp [j]; omega
      have h1 := Nat.mul_le_mul_right b' (show d+j ≤ d' by omega)
      have h2 := Nat.mul_le_mul_right (d+j) hb
      have h3 := Nat.mul_le_mul_left (2*t) (show d+j ≤ U by omega)
      have h4 := Nat.mul_le_mul_left j hwb
      have h5 := Nat.le_mul_of_pos_left w hj
      rw [← hj', Nat.mul_add]
      have base : 2*a + w*j ≤ 2*a' := by nlinarith only [h1,h2,h3,h4,h5,he,h0,hw]
      rw [Nat.mul_comm j] at h5
      have hr := Nat.mul_le_mul_left w (show d+j ≤ U by omega)
      rw [Nat.mul_add] at hr
      omega
    · have hl := Nat.mul_le_mul_left w (show min d' U + 1 ≤ min d U by omega)
      rw [Nat.mul_add, Nat.mul_one] at hl
      omega

private lemma countChanges (p f : ℕ → ℕ) (N w : ℕ)
    (h : ∀ i < N, p i + (if f i = f (i+1) then 0 else w) ≤ p (i+1)) :
    w * ((range N).filter fun i => f i ≠ f (i+1)).card ≤ p N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have x := ih fun i hi => h i (by omega)
    have y := h N (by omega)
    rw [range_add_one, filter_insert]
    by_cases hh : f N = f (N+1)
    · rw [if_pos hh] at y
      rw [if_neg (not_not.mpr hh)]
      omega
    · rw [if_neg hh] at y
      rw [if_pos hh, card_insert_of_notMem (by simp), Nat.mul_succ]
      omega

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro e b g s n t U w _hn hs hw hw' hw'' hp size grow rel
  let f := fun z i => min (g (s-z+i*t)) U
  let P := fun z i => 4*e (s-z+i*t)+w*(U-f z i)
  let S := fun z => (range (4*n)).filter (fun i => f z i ≠ f z (i+1))
  refine ⟨(range t).biUnion S,?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hz).1
  · apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ w * ∑ z ∈ range t, (S z).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ z ∈ range t, w*(S z).card := mul_sum _ _ _
      _ ≤ ∑ _z ∈ range t, 401*n^2 := by
        apply sum_le_sum
        intro z hz
        have hz' := mem_range.mp hz
        have htop := (size (s-z+4*n*t) (by omega) (by omega)).2
        have htop' : P z (4*n) ≤ 401*n^2 := by
          have hu := (Nat.mul_le_mul_left w (Nat.sub_le U (f z (4*n)))).trans hw''
          dsimp only [P]
          omega
        refine le_trans (countChanges (P z) (f z) (4*n) w ?_) htop'
        intro i hi
        have h0 : s-t ≤ s-z+i*t := by omega
        have h1 := Nat.mul_le_mul_right t hi.le
        have hl := (size (s-z+i*t) h0 (by omega)).1
        have x := grow _ h0
        have y := rel _ h0
        have y' := rel (s-z+i*t+t) (by omega)
        dsimp only [P,f]
        simp only [Nat.succ_mul i t, ← Nat.add_assoc (s-z) (i*t)]
        exact jump (hw''.trans hl) hw' x.1 x.2 y.2.1 y'.2.2 y.1 y'.1
      _ = 401*t*n*n := by simp; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hw
  · intro i hi h k hk hk'
    let z := s+i*t-k
    have hz : z < t := by dsimp [z]; omega
    have he : s-z+i*t = k := by dsimp [z]; omega
    by_contra heq
    apply h
    refine mem_biUnion.mpr ⟨z,mem_range.mpr hz,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩⟩
    dsimp only [f]
    rw [Nat.succ_mul i t, ← Nat.add_assoc (s-z) (i*t), he]
    exact heq
