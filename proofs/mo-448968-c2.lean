import OMAStatements.S_mo_448968_c2

open OMA.S_mo_448968_c2

namespace PilotModel

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]

theorem unitFst (e : (ℕ × U) ≃+ (ℕ × V)) (u : U) : (e (0, u)).1 = 0 := by
  have h := congrArg Prod.fst (map_add e (0, u) (0, -u))
  rw [show ((0,u) : ℕ × U) + (0,-u) = 0 by ext <;> simp, map_zero] at h
  change 0 = (e (0,u)).1 + (e (0,-u)).1 at h
  omega

theorem decomp (e : (ℕ × U) ≃+ (ℕ × V)) (k : ℕ) (u : U) :
    e (k, u) = k • e (1, 0) + e (0, u) := by
  rw [← map_nsmul, ← map_add]
  congr 1
  ext <;> simp

theorem degree (e : (ℕ × U) ≃+ (ℕ × V)) (x : ℕ × U) :
    (e x).1 = x.1 * (e (1, 0)).1 := by
  obtain ⟨k,u⟩ := x
  rw [decomp]
  simp [unitFst]

theorem valEq (e : (ℕ × U) ≃+ (ℕ × V)) (x : ℕ × U) : (e x).1 = x.1 := by
  have h := degree e (e.symm (1, 0))
  rw [e.apply_symm_apply] at h
  have h1 : (e (1,0)).1 = 1 := Nat.eq_one_of_dvd_one ⟨_, h.trans (Nat.mul_comm _ _)⟩
  rw [degree, h1, mul_one]

def unitsMap (e : (ℕ × U) ≃+ (ℕ × V)) : U ≃+ V where
  toFun u := (e (0, u)).2
  invFun v := (e.symm (0, v)).2
  left_inv u := by
    change (e.symm (0, (e (0, u)).2)).2 = u
    rw [show (0, (e (0, u)).2) = e (0, u) from Prod.ext (unitFst e u).symm rfl,
      e.symm_apply_apply]
  right_inv v := by
    change (e (0, (e.symm (0, v)).2)).2 = v
    rw [show (0, (e.symm (0, v)).2) = e.symm (0, v) from Prod.ext (unitFst e.symm v).symm rfl,
      e.apply_symm_apply]
  map_add' u v := by
    simpa using congrArg Prod.snd (map_add e (0, u) (0, v))

def shear (f : U ≃+ V) (t : V) : (ℕ × U) ≃+ (ℕ × V) where
  toFun x := (x.1, x.1 • t + f x.2)
  invFun y := (y.1, f.symm (y.2 - y.1 • t))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    simp [add_smul]
    abel

theorem normalForm (e : (ℕ × U) ≃+ (ℕ × V)) (k : ℕ) (u : U) :
    e (k, u) = (k, k • (e (1, 0)).2 + unitsMap e u) := by
  apply Prod.ext (valEq e (k,u))
  rw [decomp e k u]
  rfl

theorem criterion (d r : ℕ) (a : U) (b : V) (e : (ℕ × U) ≃+ (ℕ × V)) :
    extendsTo d r a b e ↔
      d = r ∧ ∃ t : V, b + (e (1, 0)).2 = d • t + (e (0, a)).2 := by
  constructor
  · rintro ⟨E,h⟩
    have hu := h (0,a)
    have hg := h (1,0)
    simp only [chart, valEq, zero_mul, zero_smul, zero_add] at hu
    simp only [chart, valEq, one_mul, one_smul, add_zero] at hg
    refine ⟨(valEq E (d,a)).symm.trans (congrArg Prod.fst hg), (E (1,0)).2, ?_⟩
    rw [decomp E d a, hu] at hg
    exact congrArg Prod.snd hg.symm
  · rintro ⟨rfl,t,ht⟩
    change b + (e (1,0)).2 = d • t + unitsMap e a at ht
    refine ⟨shear (unitsMap e) t, ?_⟩
    rintro ⟨k,u⟩
    rw [normalForm e k u]
    refine Prod.ext rfl ?_
    change (k * d) • t + unitsMap e (k • a + u) =
      k • b + (k • (e (1,0)).2 + unitsMap e u)
    rw [map_add, map_nsmul, mul_smul, ← add_assoc, ← smul_add, ← ht, smul_add, add_assoc]

end PilotModel

open PilotModel

theorem OMA.solution : type_of% @OMA.S_mo_448968_c2.main := by
  constructor
  · intro U V _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hd a
      constructor
      · rintro ⟨k,u⟩ ⟨l,v⟩ h
        have hkl : k = l := Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.fst h)
        subst l
        have hu : k • a + u = k • a + v := congrArg Prod.snd h
        rw [add_left_cancel hu]
      · rintro ⟨k,u⟩ ⟨l,v⟩
        ext <;> simp [chart, add_mul, add_smul]
        abel
    · intro k y
      constructor
      · rintro ⟨e,rfl⟩
        refine ⟨⟨unitsMap e⟩, valEq e _, (e (1,0)).2, ?_⟩
        rw [normalForm e k 0, map_zero, add_zero]
      · rintro ⟨⟨f⟩,hk,t,ht⟩
        refine ⟨shear f t, Prod.ext hk.symm ?_⟩
        change k • t + f 0 = y.2
        rw [map_zero, add_zero, ht]
    · exact fun d r a b e => criterion d r a b e
    · intro j hj a b e h
      have he := ((criterion _ _ _ _ _).mp h).1
      nlinarith
  · refine ⟨shear (AddEquiv.refl ℤ) 1, ?_, ?_⟩
    · change (1, (1 : ℕ) • (1 : ℤ) + (0 : ℤ)) = (1,1)
      simp
    · rw [criterion]
      rintro ⟨_,t,ht⟩
      simp [shear] at ht
      omega
