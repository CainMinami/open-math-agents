import OMAStatements.S_mo_90088_c2

open OMA.S_mo_90088_c2
namespace MO90088
variable {k : Type} [Field k]

private theorem root [Fintype k] [DecidableEq k] (E : WeierstrassCurve k)
    (ht : traceZero E) (ho : Odd (Fintype.card k)) (h2 : (2:k) ≠ 0) :
    ∃ r, cubic E r = 0 := by
  by_contra! h
  let s := (Finset.univ : Finset (k × k)).filter (fun t => t.2^2 = cubic E t.1)
  have hs : (∑ _t ∈ s, (1 : ZMod 2)) = 0 := by
    apply Finset.sum_involution (fun t _ => (t.1, -t.2))
    · intro t _; decide
    · intro t ht' _ he
      have ey : -t.2 = t.2 := congrArg Prod.snd he
      have hz : t.2 = 0 := (mul_eq_zero.mp (show 2*t.2 = 0 by linear_combination -ey)).resolve_left h2
      exact h t.1 (by simpa [hz] using (Finset.mem_filter.mp ht').2.symm)
    · intro t _; simp
    · intro t ht'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp ht').2⟩
  have hc : s.card = Fintype.card k := ht
  obtain ⟨a, ha⟩ := ho
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc, ha] at hs
  push_cast at hs
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [hz, zero_mul, zero_add] at hs
  exact one_ne_zero hs

private theorem sqCancel {x y d : k} (hx : x ≠ 0) (e : x^2*y = d^2) :
    IsSquare y := by
  refine ⟨d/x, ?_⟩
  rw [← sq, div_pow, ← e, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]

private theorem disc (E : WeierstrassCurve k) (r : k) (hr : cubic E r = 0) :
    let A := 3*r + E.b₂
    let B := 3*r^2 + 2*E.b₂*r + 8*E.b₄
    B^2 * (A^2 - 4*B) = 16^2 * E.Δ := by
  let D := fun a b c : k => a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c
  dsimp only
  trans D E.b₂ (8*E.b₄) (16*E.b₆)
  · have he : 16*E.b₆ = -(r^3 + E.b₂*r^2 + 8*E.b₄*r) := by
      unfold cubic at hr
      linear_combination hr
    rw [he]
    unfold D
    ring
  · unfold D WeierstrassCurve.Δ
    linear_combination 64 * E.b₂^2 * E.b_relation

private theorem splitTest (E : WeierstrassCurve k) (h2 : (2:k) ≠ 0)
    (hd : E.Δ ≠ 0) (r : k) (hr : cubic E r = 0) :
    fullTwo E ↔ IsSquare E.Δ := by
  let A := 3*r + E.b₂
  let B := 3*r^2 + 2*E.b₂*r + 8*E.b₄
  let D := A^2 - 4*B
  have he : B^2 * D = 16^2 * E.Δ := disc E r hr
  have h16 : (16:k) ≠ 0 := by
    rw [show (16:k) = 2^4 by norm_num]; exact pow_ne_zero _ h2
  have hn : B^2 * D ≠ 0 := he.symm ▸ (mul_ne_zero (pow_ne_zero 2 h16) hd)
  have hb : B ≠ 0 := fun e => hn (by simp [e])
  have fac (t : k) : cubic E (r+t) = t*(t^2+A*t+B) := by
    unfold cubic at *
    dsimp [A,B]
    linear_combination hr
  constructor
  · rintro ⟨x,y,z,hxy,_,_,hx,hy,_⟩
    obtain ⟨w,hw,hw'⟩ : ∃ w, cubic E w = 0 ∧ w ≠ r := by
      by_cases e : x = r
      · exact ⟨y,hy, e ▸ hxy.symm⟩
      exact ⟨x,hx,e⟩
    have hq := fac (w-r)
    rw [add_sub_cancel, hw, eq_comm] at hq
    have h := (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hw')
    apply sqCancel h16 (d := B*(2*(w-r)+A))
    rw [← he]
    unfold D
    linear_combination -4*B^2*h
  · rintro ⟨s,hs⟩
    obtain ⟨d,hd'⟩ := sqCancel hb (d := 16*s) (by rw [he,hs]; ring)
    have dn : d ≠ 0 := fun e => hn (by rw [hd',e]; ring)
    let t := (d-A)/2
    let u := (-d-A)/2
    have ht : t^2+A*t+B = 0 := by
      dsimp [t]; field_simp; unfold D at hd'; linear_combination -hd'
    have hu : u^2+A*u+B = 0 := by
      dsimp [u]; field_simp; unfold D at hd'; linear_combination -hd'
    have htu : t-u = d := by dsimp [t,u]; field_simp; ring
    refine ⟨r,r+t,r+u,?_,?_,?_,hr,by rw [fac,ht,mul_zero],by rw [fac,hu,mul_zero]⟩
    · intro e
      have : t = 0 := by linear_combination -e
      exact hb (by simpa [this] using ht)
    · intro e
      have : u = 0 := by linear_combination -e
      exact hb (by simpa [this] using hu)
    · intro e
      exact dn (by linear_combination e - htu)
end MO90088

open MO90088

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem exceptionAtSeven : exactException := by
  refine ⟨-1,1,?_⟩
  simp only [Int.cast_neg, Int.cast_one]
  have ha : (twist (-1 : ZMod 7)).Δ ≠ 0 := by decide
  have hb : (twist (1 : ZMod 7)).Δ ≠ 0 := by decide
  refine ⟨ha,hb,?_,?_,?_,?_,?_⟩
  · unfold traceZero; decide
  · unfold traceZero; decide
  · rw [splitTest _ (by decide) ha 0 (by decide)]
    exact ⟨1, by decide⟩
  · rw [splitTest _ (by decide) hb 0 (by decide), isSquare_iff_exists_mul_self]
    decide
  · have ell (x : ℚ_[7]) (hx : x ≠ 0) : (twist x).IsElliptic := by
      constructor
      rw [isUnit_iff_ne_zero]
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, twist, hx]
    have val (x : ℚ_[7]) [(twist x).IsElliptic] : (twist x).j = 1728 := by
      have hc : (twist x).c₆ = 0 := by
        simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₆, twist]
      have he := (twist x).c_relation
      rw [hc, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
      unfold WeierstrassCurve.j
      rw [← he, mul_left_comm, show (↑(twist x).Δ'⁻¹ : ℚ_[7])*(twist x).Δ = 1
        from Units.inv_mul (twist x).Δ', mul_one]
    let := ell (-1) (by norm_num)
    let := ell 1 one_ne_zero
    exact ⟨inferInstance,inferInstance,val _,val _⟩

theorem OMA.solution : type_of% @OMA.S_mo_90088_c2.main := by
  refine ⟨?_,exceptionAtSeven⟩
  intro R k _ _ _ _ _ _ _ p m _ _ hp hk π hπ ρ _ hker E _ ht hj hne
  have h2 : (2:k) ≠ 0 := by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff k p 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have ho : Odd (Fintype.card k) := by
    rw [hk]
    exact Odd.pow (Nat.odd_iff.mpr (by omega))
  obtain ⟨r,hr⟩ := MO90088.root (E.map ρ) ht ho h2
  have hd : ρ E.Δ ≠ 0 := (E.isUnit_Δ.map ρ).ne_zero
  have test : fullTwo (E.map ρ) ↔ IsSquare (ρ E.Δ) := by
    rw [← E.map_Δ ρ] at hd ⊢
    exact splitTest _ h2 hd r hr
  have key : (E.j - 1728)*E.Δ = E.c₆^2 := by
    have hmul : E.j * E.Δ = E.c₄^3 := by
      unfold WeierstrassCurve.j
      rw [mul_right_comm, show (↑E.Δ'⁻¹ : R)*E.Δ = 1 from Units.inv_mul E.Δ', one_mul]
    linear_combination hmul - E.c_relation
  have hc : E.c₆ ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0)] at key
    exact mul_ne_zero (sub_ne_zero.mpr hne) E.isUnit_Δ.ne_zero key
  obtain ⟨n,w,hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hπ
  let u := w^2 * E.Δ'⁻¹
  have hu : (u : R)*E.Δ = (w : R)^2 := by
    change (↑(w^2) * (↑E.Δ'⁻¹ : R))*↑E.Δ' = _
    rw [mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val]
  have he : E.j - 1728 = π^(2*n)*(u : R) := by
    apply mul_right_cancel₀ E.isUnit_Δ.ne_zero
    rw [key, mul_assoc, hu, hw, Nat.mul_comm 2 n, pow_mul, mul_pow, mul_comm]
  have hunit : ρ (u : R) ≠ 0 := (u.isUnit.map ρ).ne_zero
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    simp [hz] at he
    apply hunit
    rw [← he, map_sub, map_ofNat, hj, sub_self]
  refine ⟨n,u,hn,he,?_⟩
  intro v hv
  obtain ⟨a,ha⟩ := hv
  rw [he, ← mul_sub, pow_succ, mul_assoc] at ha
  have heq := mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) ha
  have hvu : ρ v = ρ (u : R) := by
    apply Eq.symm
    rw [← sub_eq_zero, ← map_sub, hker]
    exact ⟨a,heq⟩
  rw [hvu,test]
  refine ⟨hunit,?_⟩
  have rel : ρ (u : R)*ρ E.Δ = ρ (w : R)^2 := by
    rw [← map_mul, hu, map_pow]
  constructor
  · rintro ⟨x,hx⟩
    rw [hx, ← sq, mul_comm] at rel
    exact sqCancel (fun e => hd (by rw [hx,e,zero_mul])) rel
  · rintro ⟨x,hx⟩
    rw [hx, ← sq] at rel
    exact sqCancel (fun e => hunit (by rw [hx,e,zero_mul])) rel
