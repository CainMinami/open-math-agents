import OMAReductions.R_oeis_a284189_R1_H4_R1_H2_R1
import Mathlib

namespace DiagonalHits

open OMA.S_oeis_a284189 OMA.R_oeis_a284189_R1_H4_R1
open Finset hiding val

def x (k i : ℕ) := (pos i).1 + k
def y (n i : ℕ) := (pos i).2 + n
def peak (n k i : ℕ) := max (x k i) (y n i)
def mid (n k i : ℕ) := (x k i + y n i)/2

noncomputable def peaks (n k p m : ℕ) :=
  (range ((2*m)^2)).filter fun i => peak n k i ≤ m ∧ p ∣ val i

noncomputable def mids (n k p m : ℕ) :=
  (range ((2*m)^2)).filter fun i =>
    mid n k i ≤ m ∧ y n i < x k i ∧ (x k i + y n i)%2 = 0 ∧ p ∣ val i

lemma mem_peaks {n k p m i : ℕ} :
    i ∈ peaks n k p m ↔ peak n k i ≤ m ∧ p ∣ val i := by
  rw [peaks,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_range.mpr (before ?_),h⟩⟩
  unfold peak x y at h
  omega

lemma mem_mids {n k p m i : ℕ} :
    i ∈ mids n k p m ↔ mid n k i ≤ m ∧ y n i < x k i ∧
       (x k i + y n i)%2 = 0 ∧ p ∣ val i := by
  rw [mids,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_range.mpr (before ?_),h⟩⟩
  unfold mid x y at h
  omega

lemma inj_mid {n k p m : ℕ} (hp : p.Prime) :
    Set.InjOn (mid n k) ↑(mids n k p m) := by
  intro i hi j hj e
  obtain ⟨_,_,pi,di⟩ := mem_mids.mp hi
  obtain ⟨_,_,pj,dj⟩ := mem_mids.mp hj
  apply nonattacking hp di dj
  right; right; right
  unfold mid at e
  unfold x y at e pi pj
  omega

lemma window_eq {m M : ℕ} (h : m ≤ M) (n k p : ℕ) :
    let S := (range ((2*M)^2)).filter fun i => x k i + y n i ≤ 2*M ∧ p ∣ val i
    let T := S.filter fun i => y n i < x k i ∧ (x k i + y n i)%2 = 0
    S.filter (fun i => peak n k i ≤ m) = peaks n k p m ∧
    T.filter (fun i => mid n k i ≤ m) = mids n k p m := by
  dsimp only
  constructor
  · ext i
    simp only [mem_filter,mem_range,mem_peaks]
    constructor
    · tauto
    · rintro ⟨hi,d⟩
      unfold peak at hi
      refine ⟨⟨before ?_,by omega,d⟩,hi⟩
      unfold x y at hi
      omega
  · ext i
    simp only [mem_filter,mem_range,mem_mids]
    constructor
    · tauto
    · rintro ⟨hi,hy,he,d⟩
      unfold mid at hi
      refine ⟨⟨⟨before ?_,by omega,d⟩,hy,he⟩,hi⟩
      unfold x y at hi he
      omega


noncomputable def leftSet (n k p m : ℕ) :=
  ((peaks n k p m).filter (fun i => y n i < x k i)).image (x k)
noncomputable def rightSet (n k p m : ℕ) :=
  ((peaks n k p m).filter (fun i => ¬ y n i < x k i)).image (y n)
noncomputable def centerSet (n k p m : ℕ) :=
  (mids n k p m).image (mid n k)

theorem two_sides {n k p m : ℕ} (hp : p.Prime) :
    (peaks n k p m).image (peak n k) = leftSet n k p m ∪ rightSet n k p m ∧
    (peaks n k p m).card = (leftSet n k p m).card + (rightSet n k p m).card := by
  unfold leftSet rightSet
  constructor
  · ext j
    simp only [mem_union,mem_image,mem_filter]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases h : y n i < x k i
      · exact Or.inl ⟨i,⟨hi,h⟩,(max_eq_left h.le).symm⟩
      · exact Or.inr ⟨i,⟨hi,h⟩,(max_eq_right (le_of_not_gt h)).symm⟩
    · rintro (⟨i,⟨hi,h⟩,rfl⟩|⟨i,⟨hi,h⟩,rfl⟩)
      · exact ⟨i,hi,max_eq_left h.le⟩
      · exact ⟨i,hi,max_eq_right (le_of_not_gt h)⟩
  · rw [card_image_of_injOn,card_image_of_injOn]
    · exact (card_filter_add_card_filter_not _).symm
    · intro i hi j hj h
      apply nonattacking hp (mem_peaks.mp (mem_filter.mp hi).1).2
        (mem_peaks.mp (mem_filter.mp hj).1).2
      exact Or.inr (Or.inl (Nat.add_right_cancel h))
    · intro i hi j hj h
      apply nonattacking hp (mem_peaks.mp (mem_filter.mp hi).1).2
        (mem_peaks.mp (mem_filter.mp hj).1).2
      exact Or.inl (Nat.add_right_cancel h)

open OMA.S_oeis_a284189
open Finset hiding val
open scoped Classical

private noncomputable def rows (u v k p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).2+u < (pos i).1+v ∧ (pos i).1+k = z

private noncomputable def cols (u v n p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).1+v ≤ (pos i).2+u ∧ (pos i).2+n = z

private noncomputable def sums (u v d p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).2+u < (pos i).1+v ∧ (pos i).1+(pos i).2+d = 2*z

private theorem left_eq (n k p m : ℕ) : rows n k k p m = leftSet n k p m := by
  ext z
  simp only [rows,mem_filter,mem_range,leftSet,mem_image,mem_peaks]
  unfold peak x y
  constructor
  · rintro ⟨hz,i,di,h,e⟩
    exact ⟨i,⟨⟨by omega,di⟩,h⟩,e⟩
  · rintro ⟨i,⟨⟨h,di⟩,lt⟩,e⟩
    exact ⟨by omega,i,di,lt,e⟩

private theorem right_eq (n k p m : ℕ) : cols n k n p m = rightSet n k p m := by
  ext z
  simp only [cols,mem_filter,mem_range,rightSet,mem_image,mem_peaks]
  unfold peak x y
  constructor
  · rintro ⟨hz,i,di,h,e⟩
    exact ⟨i,⟨⟨by omega,di⟩,by omega⟩,e⟩
  · rintro ⟨i,⟨⟨h,di⟩,lt⟩,e⟩
    exact ⟨by omega,i,di,by omega,e⟩

private theorem center_eq (n k p m : ℕ) : sums n k (n+k) p m = centerSet n k p m := by
  ext z
  simp only [sums,mem_filter,mem_range,centerSet,mem_image,mem_mids,mid,x,y]
  constructor
  · rintro ⟨hz,i,di,h,e⟩
    exact ⟨i,⟨by omega,h,by omega,di⟩,by omega⟩
  · rintro ⟨i,⟨h,lt,even,di⟩,e⟩
    exact ⟨by omega,i,di,lt,by omega⟩

private theorem count3 (L R D : Finset ℕ) :
    (L ∪ R ∪ D).card + (L ∩ D).card + (R ∩ D).card ≤ L.card + R.card + D.card := by
  have he := card_union_add_card_inter (L ∪ D) (R ∪ D)
  have hh := card_union_add_card_inter L D
  have hg := card_union_add_card_inter R D
  have hi : D.card ≤ ((L ∪ D) ∩ (R ∪ D)).card :=
    card_le_card (by intro z hz; exact mem_inter.mpr ⟨mem_union_right _ hz,mem_union_right _ hz⟩)
  have hu : L ∪ D ∪ (R ∪ D) = L ∪ R ∪ D := by ext; simp; tauto
  rw [hu] at he
  omega

private theorem goal : ∀ n k p : ℕ, p.Prime → ∀ M m : ℕ, m ≤ M →
  let x := fun i => (pos i).1+k
  let y := fun i => (pos i).2+n
  let S := (range ((2*M)^2)).filter fun i => x i+y i ≤ 2*M ∧ p ∣ val i
  let T := S.filter fun i => y i < x i ∧ (x i+y i)%2 = 0
  let a := fun i => max (x i) (y i)
  let b := fun i => (x i+y i)/2
  let A := S.filter fun i => a i ≤ m
  let B := T.filter fun i => b i ≤ m
  let L := rows n k k p m
  let R := cols n k n p m
  let D := sums n k (n+k) p m
  B.card = D.card ∧
    (A.image a ∪ B.image b).card + (L ∩ D).card + (R ∩ D).card ≤ A.card + B.card := by
  intro n k p hp M m hm
  dsimp only
  obtain ⟨hA,hB⟩ := window_eq hm n k p
  change ((range ((2*M)^2)).filter (fun i => x k i + y n i ≤ 2*M ∧ p ∣ val i)).filter
    (fun i => peak n k i ≤ m) = _ at hA
  unfold peak x y at hA
  unfold mid x y at hB
  rw [hA,hB,left_eq,right_eq,center_eq]
  have hc : (mids n k p m).card = (centerSet n k p m).card :=
    (card_image_of_injOn (inj_mid hp)).symm
  obtain ⟨h₁,h₂⟩ := two_sides (n:=n) (k:=k) (m:=m) hp
  unfold peak x y at h₁
  rw [h₁,h₂,hc]
  exact ⟨rfl,count3 _ _ (centerSet n k p m)⟩

end DiagonalHits

theorem OMA.solution : OMA.R_oeis_a284189_R1_H4_R1_H2_R1.H1 := by
  exact DiagonalHits.goal

