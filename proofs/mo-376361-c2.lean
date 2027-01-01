import OMAStatements.S_mo_376361_c2

open OMA.S_mo_376361_c2 Quaternion

namespace HurwitzProof

def quat (a b c d : ℚ) : A := ⟨a,b,c,d⟩

-- Hurwitz 格的基为 1, i, j, (1+i+j+k)/2。
def basisMap : (ℤ × ℤ × ℤ × ℤ) →ₗ[ℤ] A where
  toFun p := quat (p.1 + (p.2.2.2 : ℚ)/2) (p.2.1 + (p.2.2.2 : ℚ)/2)
    (p.2.2.1 + (p.2.2.2 : ℚ)/2) ((p.2.2.2 : ℚ)/2)
  map_add' := by
    intro x y
    apply Quaternion.ext <;> simp only [re_add, imI_add, imJ_add, imK_add] <;> simp [quat] <;> ring
  map_smul' := by
    intro r x
    apply Quaternion.ext <;> simp only [re_smul, imI_smul, imJ_smul, imK_smul] <;> simp [quat, zsmul_eq_mul] <;> ring

def H : Lattice := basisMap.range

lemma coords (a b c t : ℤ) : basisMap (a,b,c,t) =
    quat (a + (t : ℚ)/2) (b + (t : ℚ)/2) (c + (t : ℚ)/2) ((t : ℚ)/2) := rfl

lemma integral (a b c d : ℤ) : quat a b c d ∈ H := by
  refine ⟨(a-d,b-d,c-d,2*d), ?_⟩
  rw [coords]
  apply Quaternion.ext <;> simp [quat]

lemma oneH : (1 : A) ∈ H := by
  convert integral 1 0 0 0 using 1
  apply Quaternion.ext <;> simp [quat]

set_option maxHeartbeats 800000 in
lemma closedH {x y : A} (hx : x ∈ H) (hy : y ∈ H) : x*y ∈ H := by
  obtain ⟨⟨a,b,c,t⟩,rfl⟩ := hx
  obtain ⟨⟨d,e,f,u⟩,rfl⟩ := hy
  refine ⟨(a*d-b*e-c*f-b*f+c*e-b*u-f*t-t*u,
    a*e+b*d-b*f+c*e+c*u+(e-f)*t,
    a*f+c*d-b*f+c*e+(c-b)*u+e*t,
    a*u+2*b*f+b*u+t*f-2*c*e-c*u-t*e+t*d+t*u), ?_⟩
  simp only [coords]
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> simp [quat] <;> ring

lemma normInt {x : A} (hx : x ∈ H) : ∃ n : ℤ, normSq x = n := by
  obtain ⟨⟨a,b,c,t⟩,rfl⟩ := hx
  refine ⟨a^2+b^2+c^2+t*(a+b+c)+t^2, ?_⟩
  rw [coords, normSq_def']
  simp [quat]
  ring

lemma rounding (x : ℚ) : (x - round x)^2 ≤ 1/4 ∧
    ((x - round x)^2 = 1/4 → x = (round x : ℚ) - 1/2) := by
  have h := sub_half_lt_round x
  have k := round_le_add_half x
  constructor
  · nlinarith
  · intro he
    by_contra hn
    have := lt_of_le_of_ne (show (round x : ℚ) - 1/2 ≤ x by linarith) (Ne.symm hn)
    nlinarith

lemma approxH (x : A) : ∃ q ∈ H, normSq (x-q) < 1 := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨ha,ea⟩ := rounding a
  obtain ⟨hb,eb⟩ := rounding b
  obtain ⟨hc,ec⟩ := rounding c
  obtain ⟨hd,ed⟩ := rounding d
  by_cases h : (a - round a)^2 + (b - round b)^2 +
      (c - round c)^2 + (d - round d)^2 < 1
  · exact ⟨_, integral (round a) (round b) (round c) (round d), by rw [normSq_def']; exact h⟩
  have hm : quat a b c d ∈ H := by
    refine ⟨(round a-round d,round b-round d,round c-round d,2*round d-1), ?_⟩
    rw [coords]
    apply Quaternion.ext <;> simp [quat] <;>
      linarith [ea (by linarith), eb (by linarith), ec (by linarith), ed (by linarith)]
  refine ⟨_, hm, ?_⟩
  change normSq (quat a b c d - quat a b c d) < 1
  simp

lemma clearOne (x : A) : ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ H := by
  obtain ⟨a,b,c,d⟩ := x
  let n : ℤ := a.den * (b.den : ℤ) * c.den * d.den
  refine ⟨n, by unfold n; positivity, ?_⟩
  change n • quat a b c d ∈ H
  rw [← Int.cast_smul_eq_zsmul ℚ]
  convert integral (a.num*b.den*c.den*d.den) (b.num*a.den*c.den*d.den)
    (c.num*a.den*b.den*d.den) (d.num*a.den*b.den*c.den) using 1
  apply Quaternion.ext <;> simp only [re_smul, imI_smul, imJ_smul, imK_smul] <;> simp [quat, n, ← Rat.mul_den_eq_num] <;> ring

lemma clearAll (M : Lattice) (h : M.FG) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ x ∈ M, n • x ∈ H := by
  induction M, h using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨n, hn, hx⟩ := clearOne x
    refine ⟨n, hn, fun y hy => ?_⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact H.smul_mem r hx
  | sup M N _ _ ih ik =>
    obtain ⟨m,hm,f⟩ := ih
    obtain ⟨n,hn,g⟩ := ik
    refine ⟨m*n, mul_ne_zero hm hn, fun z hz => ?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [smul_add, mul_smul, mul_smul, smul_comm m n x]
    exact H.add_mem (H.smul_mem _ (f x hx)) (H.smul_mem _ (g y hy))

-- 清除公共分母后，范数取非负整数值。
lemma shortest (M : Lattice) (hf : M.FG) (hn : M ≠ ⊥) :
    ∃ x ∈ M, x ≠ 0 ∧ ∀ y ∈ M, y ≠ 0 → normSq x ≤ normSq y := by
  obtain ⟨d,hd,f⟩ := clearAll M hf
  let P := fun n : ℤ => ∃ x ∈ M, x ≠ 0 ∧ normSq (d • x) = n
  have hb : ∃ b, ∀ n, P n → b ≤ n := by
    refine ⟨0, ?_⟩
    rintro n ⟨x,_,_,e⟩
    have h : (0 : ℚ) ≤ n := e ▸ (normSq_nonneg (a := d • x))
    exact_mod_cast h
  obtain ⟨z,hz,hz'⟩ := M.ne_bot_iff.mp hn
  obtain ⟨k,hk⟩ := normInt (f z hz)
  obtain ⟨l,⟨x,hx,hx',he⟩,hl⟩ :=
    Int.exists_least_of_bdd (P := P) hb ⟨k,z,hz,hz',hk⟩
  refine ⟨x,hx,hx', fun y hy hy' => ?_⟩
  obtain ⟨n,en⟩ := normInt (f y hy)
  have h : normSq (d • x) ≤ normSq (d • y) := by
    rw [he,en]
    exact_mod_cast hl n ⟨y,hy,hy',en⟩
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    normSq_smul, normSq_smul] at h
  exact le_of_mul_le_mul_left h (sq_pos_of_ne_zero (by exact_mod_cast hd))

lemma principalH (M : Lattice) (hf : M.FG) (hn : M ≠ ⊥)
    (hs : ∀ x ∈ M, ∀ q ∈ H, x*q ∈ M) :
    ∃ x ∈ M, x ≠ 0 ∧ ∀ y ∈ M, ∃ q ∈ H, x*q = y := by
  obtain ⟨x,hx,hx',hmin⟩ := shortest M hf hn
  refine ⟨x,hx,hx',fun y hy => ?_⟩
  obtain ⟨q,hq,he⟩ := approxH (x⁻¹*y)
  refine ⟨q,hq,?_⟩
  by_contra h
  have hl := hmin (y-x*q) (M.sub_mem hy (hs x hx q hq)) (sub_ne_zero.mpr (Ne.symm h))
  have hp : 0 < normSq x := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hx'))
  have ht := mul_lt_mul_of_pos_left he hp
  rw [← map_mul, mul_sub, mul_inv_cancel_left₀ hx', mul_one] at ht
  exact (not_lt_of_ge hl) ht

lemma prodStable {M N : Lattice} {a : A} (h : ∀ y ∈ N, y*a ∈ N)
    {z : A} (hz : z ∈ M*N) : z*a ∈ M*N := by
  refine Submodule.mul_induction_on (C := fun w => w*a ∈ M*N) hz ?_ ?_
  · intro x hx y hy; rw [mul_assoc]; exact Submodule.mul_mem_mul hx (h y hy)
  · intro x y hx hy; rw [add_mul]; exact (M*N).add_mem hx hy

-- 取 O H = x H，则 O 包含于 x H x⁻¹，极大性给出相等。
lemma conjugate (O : Lattice) (h : MaxOrder O) :
    ∃ x : A, x ≠ 0 ∧ ∀ q ∈ H, x*q*x⁻¹ ∈ O := by
  have hf : H.FG := Submodule.fg_range basisMap
  have ho := h.1.2.1
  have hn : O*H ≠ ⊥ := (O*H).ne_bot_iff.mpr
    ⟨1*1, Submodule.mul_mem_mul ho oneH, by simp⟩
  obtain ⟨x,hx,hx',hp⟩ := principalH (O*H) (h.1.1.mul hf) hn
    (fun _ hz _ hq => prodStable (fun _ hy => closedH hy hq) hz)
  let B := H.map ((LinearMap.mulRight ℤ x⁻¹).comp (LinearMap.mulLeft ℤ x))
  have memB (z : A) : z ∈ B ↔ ∃ q ∈ H, x*q*x⁻¹ = z := Iff.rfl
  have le : O ≤ B := by
    intro a ha
    have hm : a*x ∈ O*H := by
      refine Submodule.mul_induction_on (C := fun w => a*w ∈ O*H) hx ?_ ?_
      · intro b hb q hq
        rw [← mul_assoc]
        exact Submodule.mul_mem_mul (h.1.2.2.1 (Submodule.mul_mem_mul ha hb)) hq
      · intro b c hb hc; rw [mul_add]; exact (O*H).add_mem hb hc
    obtain ⟨q,hq,e⟩ := hp _ hm
    exact (memB _).mpr ⟨q,hq,by rw [e, mul_inv_cancel_right₀ hx']⟩
  have hb : IsOrder B := by
    refine ⟨hf.map _, le ho, Submodule.mul_le.mpr ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨q,hq,rfl⟩ := (memB a).mp ha
      obtain ⟨r,hr,rfl⟩ := (memB b).mp hb
      refine (memB _).mpr ⟨q*r,closedH hq hr,?_⟩
      simp only [mul_assoc, inv_mul_cancel_left₀ hx']
    · apply top_unique
      rw [← h.1.2.2.2]
      exact Submodule.span_mono (show (O : Set A) ⊆ (B : Set A) from le)
  refine ⟨x,hx',fun q hq => ?_⟩
  exact (h.2 B hb le) ▸ ((memB _).mpr ⟨q,hq,rfl⟩ : x*q*x⁻¹ ∈ B)

-- 将右 O 理想 I 右乘 x，得到右 H 理想。
lemma principal {O : Lattice} (h : MaxOrder O) (I : RightIdeal O) :
    ∃ a : A, a ≠ 0 ∧ ∀ y : A, y ∈ I.val ↔ ∃ z ∈ O, a*z = y := by
  obtain ⟨x,hx,hc⟩ := conjugate O h
  let M := I.val.map (LinearMap.mulRight ℤ x)
  have memM (y : A) : y ∈ M ↔ ∃ b ∈ I.val, b*x = y := Iff.rfl
  obtain ⟨b,hb,hb'⟩ := I.val.ne_bot_iff.mp I.property.2.1
  have hn := M.ne_bot_iff.mpr ⟨b*x,(memM _).mpr ⟨b,hb,rfl⟩,mul_ne_zero hb' hx⟩
  have hs : ∀ y ∈ M, ∀ q ∈ H, y*q ∈ M := by
    intro y hy q hq
    obtain ⟨z,hz,rfl⟩ := (memM _).mp hy
    refine (memM _).mpr ⟨z*(x*q*x⁻¹), I.property.2.2
      (Submodule.mul_mem_mul hz (hc q hq)), ?_⟩
    rw [mul_assoc, inv_mul_cancel_right₀ hx, mul_assoc]
  obtain ⟨u,hu,hu',hp⟩ := principalH M (I.property.1.map _) hn hs
  obtain ⟨a,ha,rfl⟩ := (memM u).mp hu
  refine ⟨a,left_ne_zero_of_mul hu',fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨q,hq,e⟩ := hp (y*x) ((memM _).mpr ⟨y,hy,rfl⟩)
    exact ⟨_,hc q hq,by rw [← mul_assoc, ← mul_assoc, e, mul_inv_cancel_right₀ hx]⟩
  · rintro ⟨z,hz,rfl⟩
    exact I.property.2.2 (Submodule.mul_mem_mul ha hz)

lemma uniqueClass {O : Lattice} (h : MaxOrder O) : Subsingleton (ClassSet O) := by
  constructor
  intro X Y
  induction X, Y using Quotient.inductionOn₂ with
  | h I J =>
    obtain ⟨a,ha,f⟩ := principal h I
    obtain ⟨b,hb,g⟩ := principal h J
    apply Quotient.sound
    refine ⟨b*a⁻¹,mul_ne_zero hb (inv_ne_zero ha),fun y => ?_⟩
    rw [f,g]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,by rw [mul_assoc, inv_mul_cancel_left₀ ha]⟩
    · rintro ⟨z,hz,e⟩
      rw [mul_assoc] at e
      exact ⟨z,hz,by rw [mul_left_cancel₀ hb e, mul_inv_cancel_left₀ ha]⟩

def idealProduct {O : Lattice} (I J : RightIdeal O) : RightIdeal O := by
  refine ⟨I.val*J.val,I.property.1.mul J.property.1,?_⟩
  obtain ⟨a,ha,ha'⟩ := I.val.ne_bot_iff.mp I.property.2.1
  obtain ⟨b,hb,hb'⟩ := J.val.ne_bot_iff.mp J.property.2.1
  have hn := (I.val*J.val).ne_bot_iff.mpr
    ⟨a*b,Submodule.mul_mem_mul ha hb,mul_ne_zero ha' hb'⟩
  have hs : I.val*J.val*O ≤ I.val*J.val := Submodule.mul_le.mpr
    fun _ hz _ hq => prodStable (fun _ hy => J.property.2.2 (Submodule.mul_mem_mul hy hq)) hz
  exact ⟨hn,hs⟩

end HurwitzProof

open HurwitzProof

theorem OMA.solution : type_of% @OMA.S_mo_376361_c2.main := by
  intro O h
  refine ⟨principal h, ?_⟩
  let U : RightIdeal O := ⟨O,h.1.1,O.ne_bot_iff.mpr ⟨1,h.1.2.1,one_ne_zero⟩,h.1.2.2.1⟩
  let := uniqueClass h
  let G : CommGroup (ClassSet O) := {
    one := cl U
    mul := Quotient.lift₂ (fun I J : RightIdeal O => cl (idealProduct I J))
      (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    inv := id
    mul_assoc := fun _ _ _ => Subsingleton.elim _ _
    one_mul := fun _ => Subsingleton.elim _ _
    mul_one := fun _ => Subsingleton.elim _ _
    inv_mul_cancel := fun _ => Subsingleton.elim _ _
    mul_comm := fun _ _ => Subsingleton.elim _ _ }
  exact ⟨G,fun I J => ⟨idealProduct I J,rfl,rfl⟩⟩
