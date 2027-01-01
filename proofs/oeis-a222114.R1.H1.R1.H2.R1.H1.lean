import OMAReductions.R_oeis_a222114_R1_H1_R1_H2_R1
import Mathlib

open Finset
namespace OMA.P_A222114

def residues (r : ℕ) := (range r).image (fun i => (6*i*(i+1)) % r)

lemma reduce (x r : ℕ) (hr : 0 < r) :
    6*x*(x+1) % r ∈ residues r := by
  refine mem_image.mpr ⟨x%r,mem_range.mpr (Nat.mod_lt _ hr),?_⟩
  simp [Nat.mul_mod, Nat.add_mod]

lemma fold (r : ℕ) :
    (residues r).card ≤ (r+1)/2 := by
  apply le_trans (b:=((range ((r+1)/2)).image (fun i => 6*i*(i+1)%r)).card)
  · apply card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    replace hi := mem_range.mp hi
    by_cases h : i < (r+1)/2
    · exact mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩
    let j := r-1-i
    refine mem_image.mpr ⟨j,mem_range.mpr (by unfold j; omega),?_⟩
    have he : r = i+j+1 := by unfold j; omega
    have eq : 6*j*(j+1) + 6*i*r = 6*i*(i+1) + 6*j*r := by rw [he]; ring
    exact (Nat.add_mul_mod_self_right _ _ _).symm.trans
      ((congrArg (fun x => x%r) eq).trans (Nat.add_mul_mod_self_right _ _ _))
  · exact card_image_le.trans_eq (card_range _)

lemma multiple (r : ℕ) (hr : 0 < r) :
    (residues r).card ≤ r / Nat.gcd 12 r := by
  let d := Nat.gcd 12 r
  have hd : 0 < d := Nat.gcd_pos_of_pos_right 12 hr
  have ed : d ∣ r := Nat.gcd_dvd_right _ _
  apply le_trans (b:=((range (r/d)).image (fun i => d*i)).card)
  · apply card_le_card
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have h2 : 2 ∣ i*(i+1) := by
      rcases Nat.even_or_odd i with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
    have h12 : 12 ∣ 6*i*(i+1) := by rw [mul_assoc]; exact mul_dvd_mul (dvd_refl 6) h2
    have hdiv : d ∣ 6*i*(i+1)%r := (Nat.dvd_mod_iff ed).mpr
      ((Nat.gcd_dvd_left 12 r).trans h12)
    obtain ⟨t,ht⟩ := hdiv
    refine mem_image.mpr ⟨t,mem_range.mpr ?_,ht.symm⟩
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [← ht,Nat.mul_div_cancel' ed]
    exact Nat.mod_lt _ hr
  · exact card_image_le.trans_eq (card_range _)

lemma product (a b : ℕ) (hp : 0 < a*b) (hc : a.Coprime b) :
    (residues (a*b)).card ≤ (residues a).card * (residues b).card := by
  have ha := Nat.pos_of_mul_pos_right hp
  have hb := Nat.pos_of_mul_pos_left hp
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (z%a,z%b))
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simp only [mem_coe,mem_product,Nat.mod_mod_of_dvd _ (dvd_mul_right a b),
      Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
    exact ⟨reduce i a ha,reduce i b hb⟩
  · have lt (z : ℕ) (hz : z ∈ residues (a*b)) : z < a*b := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact Nat.mod_lt _ hp
    intro x hx y hy he
    exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      (Prod.mk.inj he)) (lt x hx) (lt y hy)

lemma size (l : List ℕ) (hp : 0 < l.prod) (hc : l.Pairwise Nat.Coprime) :
    (residues l.prod).card ≤
      (l.map (fun d => min ((d+1)/2) (d/Nat.gcd 12 d))).prod := by
  induction l with
  | nil => exact fold 1
  | cons a l ih =>
    rw [List.prod_cons] at hp ⊢
    rw [List.map_cons,List.prod_cons]
    have ha := Nat.pos_of_mul_pos_right hp
    have hl := Nat.pos_of_mul_pos_left hp
    obtain ⟨hs,ht⟩ := List.pairwise_cons.mp hc
    have hac : a.Coprime l.prod := by
      clear ht hl hp ih hc
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.prod_cons]
        exact (hs x (by simp)).mul_right (ih (fun y hy => hs y (by simp [hy])))
    exact (product _ _ hp hac).trans (Nat.mul_le_mul (le_min (fold a) (multiple a ha)) (ih hl ht))

end OMA.P_A222114

theorem OMA.solution : OMA.R_oeis_a222114_R1_H1_R1_H2_R1.H1 := by
  exact OMA.P_A222114.size

