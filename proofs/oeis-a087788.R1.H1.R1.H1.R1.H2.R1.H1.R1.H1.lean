import OMAReductions.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset Filter Topology
open scoped Classical

private theorem crt_linear (d s t : ℕ) (hd : 0 < d) (ht : 0 < t) (td : t < d)
    (hs : s.Coprime d) :
    ∃ r : ℕ, 0 < r ∧ r < d ∧ ∀ g : ℕ, d ∣ g*s+t ↔ g%d = r := by
  let : NeZero d := ⟨hd.ne'⟩
  let u := ZMod.unitOfCoprime s hs
  let z : ZMod d := -(t : ZMod d) * ↑u⁻¹
  have val (g : ℕ) : d ∣ g*s+t ↔ g%d = z.val := by
    have inj : Function.Injective (fun z : ZMod d => z.val) := by
      intro x y h
      simpa using congrArg (fun n : ℕ => (n : ZMod d)) (show x.val = y.val from h)
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.val_natCast, inj.eq_iff]
    push_cast
    change (g:ZMod d) * ↑u + t = 0 ↔ _
    rw [← eq_neg_iff_add_eq_zero]
    constructor
    · intro e
      unfold z
      rw [← e,mul_assoc,Units.mul_inv, mul_one]
    · intro e
      rw [e]
      unfold z
      rw [mul_assoc,Units.inv_mul,mul_one]
  refine ⟨z.val,?_,z.val_lt,val⟩
  by_contra! bad
  have h := (val 0).mpr (by simp [Nat.eq_zero_of_le_zero bad])
  simp only [zero_mul,zero_add] at h
  exact td.not_ge (Nat.le_of_dvd ht h)

private theorem combine_linear (a b c g : ℕ) (ab : a.Coprime b)
    (ac : a.Coprime c) (bc : b.Coprime c) :
    (a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b)) ↔
    a*b*c ∣ g*(a*b+a*c+b*c)+(a+b+c) := by
  have aux (x y z : ℕ) : x ∣ g*(x*y+x*z+y*z)+(x+y+z) ↔ x ∣ g*(y*z)+(y+z) := by
    rw [show g*(x*y+x*z+y*z)+(x+y+z) = g*(y*z)+(y+z)+x*(g*(y+z)+1) by ring]
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).symm
  let W := g*(a*b+a*c+b*c)+(a+b+c)
  have ha : a ∣ W ↔ a ∣ g*(b*c)+(b+c) := aux a b c
  have hb : b ∣ W ↔ b ∣ g*(a*c)+(a+c) := by
    rw [show W = g*(b*a+b*c+a*c)+(b+a+c) by unfold W; ring]
    exact aux b a c
  have hc : c ∣ W ↔ c ∣ g*(a*b)+(a+b) := by
    rw [show W = g*(c*a+c*b+a*b)+(c+a+b) by unfold W; ring]
    exact aux c a b
  rw [← ha,← hb,← hc]
  constructor
  · rintro ⟨h,k,l⟩
    exact (ac.mul_left bc).mul_dvd_of_dvd_of_dvd (ab.mul_dvd_of_dvd_of_dvd h k) l
  · intro h
    have h' := (Nat.dvd_mul_right (a*b) c).trans h
    exact ⟨(Nat.dvd_mul_right a b).trans h',(Nat.dvd_mul_left b a).trans h',
      (Nat.dvd_mul_left c (a*b)).trans h⟩

private theorem good_coeff (a b c : ℕ) (ab : a.Coprime b)
    (ac : a.Coprime c) (bc : b.Coprime c) :
    (a*b+a*c+b*c).Coprime (a*b*c) := by
  have aux (x y z : ℕ) (h : x.Coprime y) (k : x.Coprime z) :
      x.Coprime (x*y+x*z+y*z) := by
    rw [← mul_add,Nat.coprime_mul_left_add_right]
    exact h.mul_right k
  rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  refine ⟨⟨(aux a b c ab ac).symm,?_⟩,?_⟩
  · rw [show a*b+a*c+b*c = b*a+b*c+a*c by ring]
    exact (aux b a c ab.symm bc).symm
  · rw [show a*b+a*c+b*c = c*a+c*b+a*b by ring]
    exact (aux c a b ac.symm bc.symm).symm

private theorem cutoff (d r : ℕ) (hd : 0 < d) :
    ∃ N : ℕ → ℕ, (∀ X, X < (d*(N X+1)+r)^3*d) ∧
        ∀ X i, 0 < i → (i ≤ N X ↔ (d*i+r)^3*d ≤ X) := by
  have ex (X : ℕ) : ∃ j, X < (d*(j+1)+r)^3*d := by
    refine ⟨X,?_⟩
    calc
      X < X+1 := by omega
      _ ≤ d*(X+1)+r := (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right ..)
      _ ≤ (d*(X+1)+r)^3 := Nat.le_self_pow (by decide) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ hd
  refine ⟨fun X => Nat.find (ex X),fun X => Nat.find_spec (ex X),?_⟩
  intro X i hi
  constructor
  · intro le
    change i ≤ Nat.find (ex X) at le
    have h := Nat.find_min (ex X) (show i-1 < Nat.find (ex X) by omega)
    simpa [Nat.sub_add_cancel hi] using le_of_not_gt h
  · intro le
    by_contra! low
    have b := Nat.find_spec (ex X)
    have h : Nat.find (ex X)+1 ≤ i := low
    exact b.not_ge (le_trans (by gcongr) le)

theorem OMA.solution : OMA.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a b c ha hab hbc ab ac bc d
  have big : 3 ≤ a*b := by nlinarith
  have bound : a+b+c < d := by
    unfold d
    nlinarith
  have hd : 0 < d := by omega
  obtain ⟨r,hr,rd,eq⟩ := crt_linear d _ _ hd (by omega : 0 < a+b+c) bound
    (good_coeff a b c ab ac bc)
  obtain ⟨N,upper,lower⟩ := cutoff d r hd
  refine ⟨r,hr,rd,(eq r).mpr (Nat.mod_eq_of_lt rd),N,upper,
    fun X h => (lower X _ h).mp le_rfl,fun X => ?_⟩
  symm
  apply card_bij (fun n _ => d*n+r)
  · intro n hn
    obtain ⟨h,prs⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := mem_Icc.mp h
    have low : d < d*n+r := by have := Nat.le_mul_of_pos_right d pos; omega
    have high := (lower X n pos).mp le
    have hi : d*n+r ≤ X := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ hd).trans high)
    have e := (eq (d*n+r)).mpr (by rw [Nat.add_mod,Nat.mul_mod_right,zero_add,
      Nat.mod_mod,Nat.mod_eq_of_lt rd])
    obtain ⟨u,v,w⟩ := (combine_linear a b c _ ab ac bc).mpr e
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,low,high,u,v,w,prs⟩
  · intro n _ m _ h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)
  · intro g hg
    obtain ⟨_,low,high,u,v,w,prs⟩ := mem_filter.mp hg
    have rem := (eq g).mp ((combine_linear a b c g ab ac bc).mp ⟨u,v,w⟩)
    have e : d*(g/d)+r = g := by rw [add_comm,← rem,Nat.mod_add_div]
    have pos : 0 < g/d := Nat.div_pos (le_of_lt low) hd
    refine ⟨g/d,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,(lower X _ pos).mpr ?_⟩,?_⟩,e⟩
    · rwa [e]
    · rwa [e]

