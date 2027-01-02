import OMAStatements.S_oeis_a081169

-- Credit: @retiredrats
-- Source: https://oeis.org/A081169, the unaccelerated 3x-1 map.
-- For context on rational approximations in cycle bounds for the
-- different 3x+1 map, see S. Eliahou (1993), doi:10.1016/0012-365X(93)90052-U.
-- The arithmetic, finite certificates and Lean arguments here use 3x-1.

namespace OMA.R_oeis_a081169_R3
open OMA.S_oeis_a081169 Function


/- At an odd minimum not divisible by three, only 1,5 modulo 12
survive three elementary steps. For each such number below 115200,
unless it is a loop minimum, certify descent within 208 steps. -/
set_option maxHeartbeats 8000000 in
lemma finite_descent (r : ℕ) (hr : r = 1 ∨ r = 5) :
    ∀ (i : Fin 100) (j : Fin 96),
      let m := 12*(96*i.val+j.val)+r
      m = 1 ∨ m = 5 ∨ m = 17 ∨
      Nat.rec (motive := fun _ => ℕ → Bool)
        (fun z => decide (z < m)) (fun _ f z => (z < m) || f (tmap z)) 208 m = true := by
  rcases hr with rfl|rfl <;> decide +kernel

lemma cert_sound (m d z : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun z => decide (z < m)) (fun _ f z => (z < m) || f (tmap z)) d z = true) :
    ∃ j : ℕ, tmap^[j] z < m := by
  induction d generalizing z with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ d ih =>
    change ((z < m) || Nat.rec (motive := fun _ => ℕ → Bool)
      (fun w => decide (w < m)) (fun _ f w => (w < m) || f (tmap w)) d (tmap z)) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,of_decide_eq_true h⟩
    · obtain ⟨j,hj⟩ := ih (tmap z) h
      exact ⟨j+1,by rwa [iterate_succ_apply]⟩

/-- o counts the odd steps and e counts the divisions by two.
Keep both inequalities over the integers throughout. -/
lemma path_ratio {M m : ℕ} (hM : 1 ≤ M) (hm : ∀ j : ℕ, M ≤ tmap^[j] m) (p : ℕ) :
    ∃ o e : ℕ, p = o+e ∧
      (3*M-1)^o * m ≤ M^o * (2^e * tmap^[p] m) ∧
      2^e * tmap^[p] m ≤ 3^o * m ∧
      (0 < o → 2^e * tmap^[p] m < 3^o * m) := by
  induction p with
  | zero => exact ⟨0,0,by simp⟩
  | succ p ih =>
    obtain ⟨o,e,sum,lower,upper,strict⟩ := ih
    rw [iterate_succ_apply']
    let z := tmap^[p] m
    have hz : M ≤ z := hm p
    by_cases even : z % 2 = 0
    · have equal : 2^(e+1)*tmap z = 2^e*z := by
        rw [pow_succ, mul_assoc, tmap, if_pos even]
        exact congrArg (2^e * ·) (by omega)
      refine ⟨o,e+1,by omega,?_⟩
      rw [equal]
      exact ⟨lower,upper,strict⟩
    have step : tmap z = 3*z-1 := if_neg even
    have small : (3*M-1)*z ≤ M*tmap z := by
      have h1 : 3*M-1 + 1 = 3*M := by omega
      have h2 : tmap z + 1 = 3*z := by omega
      nlinarith only [hz,congrArg (· * z) h1,congrArg (M * ·) h2]
    have newupper : 2^e*tmap z < 3^(o+1)*m := by
      calc 2^e*tmap z < 2^e*(3*z) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = 3*(2^e*z) := by ring
        _ ≤ 3*(3^o*m) := Nat.mul_le_mul_left _ upper
        _ = 3^(o+1)*m := by ring
    refine ⟨o+1,e,by omega,?_,newupper.le,fun _ => newupper⟩
    calc (3*M-1)^(o+1)*m = (3*M-1)*((3*M-1)^o*m) := by ring
      _ ≤ (3*M-1)*(M^o*(2^e*z)) := Nat.mul_le_mul_left _ lower
      _ = (M^o*2^e)*((3*M-1)*z) := by ring
      _ ≤ (M^o*2^e)*(M*tmap z) := Nat.mul_le_mul_left _ small
      _ = M^(o+1)*(2^e*tmap z) := by ring

lemma cycle_ratio {M m p : ℕ} (hM : 1 ≤ M) (hm : ∀ j : ℕ, M ≤ tmap^[j] m)
    (hp : 0 < p) (hc : tmap^[p] m = m) :
    ∃ o e : ℕ, p = o+e ∧ 0 < o ∧ (3*M-1)^o ≤ M^o * 2^e ∧ 2^e < 3^o := by
  have h0 : M ≤ m := hm 0
  have pm : 0 < m := by omega
  obtain ⟨o,e,sum,lower,upper,strict⟩ := path_ratio hM hm p
  rw [hc, ← mul_assoc] at lower
  rw [hc] at upper strict
  have po : 0 < o := by
    by_contra! hn
    have he : 0 < e := by omega
    have hz : o=0 := by omega
    rw [hz, pow_zero,one_mul] at upper
    have h2 : 2^0 < 2^e := Nat.pow_lt_pow_right (by decide) he
    have hh := Nat.mul_lt_mul_of_pos_right h2 pm
    rw [pow_zero,one_mul] at hh
    exact upper.not_gt hh
  exact ⟨o,e,sum,po,Nat.le_of_mul_le_mul_right lower pm,Nat.lt_of_mul_lt_mul_right (strict po)⟩

lemma bracket {M o e a b c d : ℕ} (hd : d ≠ 0)
    (hlo : M^b * 2^a < (3*M-1)^b) (hhi : 3^d < 2^c)
    (ho : 0 < o) (low : (3*M-1)^o ≤ M^o * 2^e) (high : 2^e < 3^o) :
    a*o < b*e ∧ d*e < c*o := by
  have h1 := Nat.pow_lt_pow_left hlo ho.ne'
  have h2 := Nat.pow_le_pow_left low b
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h1
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm o b,Nat.mul_comm e b] at h2
  have ha := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)
  have h3 := Nat.pow_lt_pow_left high hd
  have h4 := Nat.pow_lt_pow_left hhi ho.ne'
  rw [← pow_mul,← pow_mul,Nat.mul_comm e d,Nat.mul_comm o d] at h3
  rw [← pow_mul,← pow_mul] at h4
  have hx := lt_trans h3 h4
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha,
         (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hx⟩


/-- The fractions 569/359 and 485/306 are neighbors. Therefore the
counts (o,e) are positive integral combinations of their column vectors. -/
lemma period_form {m p : ℕ} (hm : ∀ j : ℕ, 115200 ≤ tmap^[j] m)
    (hp : 0 < p) (hc : tmap^[p] m = m) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = 928*a + 791*b := by
  obtain ⟨o,e,h,ho,l,u⟩ := cycle_ratio (by decide : 1 ≤ 115200) hm hp hc
  obtain ⟨lo,hi⟩ := bracket (a:=569) (b:=359) (c:=485) (d:=306)
    (by decide) (by decide +kernel) (by decide +kernel) ho l u
  refine ⟨485*o-306*e,359*e-569*o,?_,?_,?_⟩ <;> omega

/-- At a higher minimum the bracketing fractions improve to 1054/665
and 24727/15601. All four comparisons are exact integer powers. -/
lemma tall_period_form {m p : ℕ} (hm : ∀ j : ℕ, 5077797 ≤ tmap^[j] m)
    (hp : 0 < p) (hc : tmap^[p] m = m) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = 1719*a + 40328*b := by
  obtain ⟨o,e,h,ho,l,u⟩ := cycle_ratio (by decide : 1 ≤ 5077797) hm hp hc
  obtain ⟨lo,hi⟩ := bracket (a:=1054) (b:=665) (c:=24727) (d:=15601)
    (by decide) (by decide +kernel) (by decide +kernel) ho l u
  refine ⟨24727*o-15601*e,665*e-1054*o,?_,?_,?_⟩ <;> omega

lemma positive {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < tmap^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [iterate_succ_apply',tmap]
    split <;> omega

lemma forward_not_three {n : ℕ} (hn : ¬3 ∣ n) (k : ℕ) : ¬3 ∣ tmap^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [iterate_succ_apply',tmap]
    split <;> omega

lemma starts_away {n : ℕ} (hn : 0 < n) : ∃ k : ℕ, ¬3 ∣ tmap^[k] n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n%2=0
    · obtain ⟨k,hk⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨k+1,by rwa [iterate_succ_apply,tmap,if_pos h]⟩
    · exact ⟨1,by rw [iterate_one,tmap,if_neg h];omega⟩

lemma shift_bad {n : ℕ} (h : ∀ j : ℕ, tmap^[j] n ∉ loopEntries)
    (i j : ℕ) : tmap^[j] (tmap^[i] n) ∉ loopEntries := by
  rw [← iterate_add_apply]
  exact h _

lemma shift_cycle {n p : ℕ} (h : tmap^[p] n = n) (i : ℕ) :
    tmap^[p] (tmap^[i] n) = tmap^[i] n := by
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,h]

lemma minimum_residue {m : ℕ} (hm : 0 < m) (h3 : ¬3 ∣ m)
    (lo : ∀ j : ℕ, m ≤ tmap^[j] m) : m%12=1 ∨ m%12=5 := by
  have a := lo 1
  rw [iterate_one,tmap] at a
  have b := lo 3
  rw [iterate_succ_apply',iterate_succ_apply',iterate_one] at b
  unfold tmap at b
  split_ifs at a b <;> omega


lemma minimum_bound {m : ℕ} (hr : m%12=1 ∨ m%12=5)
    (hbad : m ∉ loopEntries) (lo : ∀ j : ℕ, m ≤ tmap^[j] m) : 115200 < m := by
  by_contra! h
  have idx : 12*(96*(m/12/96) + (m/12)%96) + m%12 = m := by omega
  have v := finite_descent (m%12) hr ⟨m/12/96,by omega⟩ ⟨(m/12)%96,by omega⟩
  dsimp only at v
  rw [idx] at v
  rcases v with hv|hv|hv|hv
  · exact hbad (hv.symm ▸ (by decide : 1 ∈ loopEntries))
  · exact hbad (hv.symm ▸ (by decide : 5 ∈ loopEntries))
  · exact hbad (hv.symm ▸ (by decide : 17 ∈ loopEntries))
  obtain ⟨j,hj⟩ := cert_sound m 208 m hv
  exact (lo j).not_gt hj

/-- Choose the least counterexample satisfying any forward-invariant
condition, after entering the part of the graph prime to 3. -/
lemma anchor {n : ℕ} (hn : 0 < n) (hb : ∀ j : ℕ, tmap^[j] n ∉ loopEntries)
    (P : ℕ → Prop) (hpn : P n)
    (stable : ∀ z : ℕ, P z → ∀ i : ℕ, P (tmap^[i] z)) :
    ∃ m : ℕ, 115200 < m ∧ (m%12=1 ∨ m%12=5) ∧ (∀ j : ℕ, m ≤ tmap^[j] m) ∧
      P m ∧ (∀ j : ℕ, tmap^[j] m ∉ loopEntries) := by
  classical
  obtain ⟨i,hi⟩ := starts_away hn
  have exists_bad : ∃ m : ℕ, 0 < m ∧ ¬3 ∣ m ∧ P m ∧ (∀ j : ℕ, tmap^[j] m ∉ loopEntries) :=
    ⟨_,positive hn i,hi,stable n hpn i,shift_bad hb i⟩
  let m := Nat.find exists_bad
  have spec : 0 < m ∧ ¬3 ∣ m ∧ P m ∧ (∀ j : ℕ, tmap^[j] m ∉ loopEntries) :=
    Nat.find_spec exists_bad
  obtain ⟨hm,h3,hp,bad⟩ := spec
  have lo (j : ℕ) : m ≤ tmap^[j] m :=
    Nat.find_min' exists_bad ⟨positive hm j,forward_not_three h3 j,
      stable m hp j,shift_bad bad j⟩
  have hr := minimum_residue hm h3 lo
  exact ⟨m,minimum_bound hr (bad 0) lo,hr,lo,hp,bad⟩

/-- Every positive point returning in fewer than 1719 unaccelerated
steps has an iterate on one of the three listed loops. -/
lemma short_cycle {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hc : tmap^[p] n = n)
    (short : p < 1719) : ∃ j : ℕ, tmap^[j] n ∈ loopEntries := by
  by_contra! bad
  obtain ⟨m,hm,_,lo,per,_⟩ := anchor hn bad (fun z => tmap^[p] z = z)
    hc (fun _ h => shift_cycle h)
  obtain ⟨a,b,ha,hb,e⟩ := period_form (fun j => hm.le.trans (lo j)) hp per
  omega

lemma repeat_yields_cycle (m : ℕ) (h : ¬Injective (fun j : ℕ => tmap^[j] m)) :
    ∃ i p : ℕ, 0 < p ∧ tmap^[p] (tmap^[i] m) = tmap^[i] m := by
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,eq,ne⟩ := h
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,j-i,by omega,by rw [← iterate_add_apply, Nat.sub_add_cancel lt.le];exact eq.symm⟩
  · exact ⟨j,i-j,by omega,by rw [← iterate_add_apply, Nat.sub_add_cancel gt.le];exact eq⟩

/-- Exclude injective trajectories starting at a lower bound of their
own forward orbit. No global boundedness assumption on all inputs. -/
def H1 : Prop :=
  ∀ m : ℕ, 115200 < m → (m%12=1 ∨ m%12=5) → (∀ j : ℕ, m ≤ tmap^[j] m) →
    ¬Injective (fun j : ℕ => tmap^[j] m)

/-- In the finite interval of possible minima, only these period lengths
need to be eliminated. -/
def H2 : Prop :=
  ∀ m a b : ℕ, 115200 < m → m < 5077797 → (m%12=1 ∨ m%12=5) →
    (∀ j : ℕ, m ≤ tmap^[j] m) → 0 < a → 0 < b →
    tmap^[928*a + 791*b] m ≠ m

/-- For larger minima, the second rational bracket requires a period
of at least 42047 steps and a more restrictive pair of coefficients. -/
def H3 : Prop :=
  ∀ m a b : ℕ, 5077797 ≤ m → (m%12=1 ∨ m%12=5) →
    (∀ j : ℕ, m ≤ tmap^[j] m) → 0 < a → 0 < b →
    tmap^[1719*a + 40328*b] m ≠ m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a081169.main := by
  intro h1 h2 h3 n hn
  by_contra! bad
  obtain ⟨m,hm,hr,lo,_,bm⟩ := anchor hn bad (fun _ => True) trivial (fun _ _ _ => trivial)
  obtain ⟨i,p,hp,ep⟩ := repeat_yields_cycle m (h1 m hm hr lo)
  obtain ⟨z,hz,rz,lz,cycle,_⟩ :=
    anchor (positive (show 0 < m by omega) i) (shift_bad bm i)
      (fun v => tmap^[p] v = v) ep (fun _ h => shift_cycle h)
  by_cases high : 5077797 ≤ z
  · obtain ⟨a,b,ha,hb,eq⟩ := tall_period_form (fun j => high.trans (lz j)) hp cycle
    exact h3 z a b high rz lz ha hb (eq ▸ cycle)
  · obtain ⟨a,b,ha,hb,eq⟩ := period_form (fun j => hz.le.trans (lz j)) hp cycle
    exact h2 z a b hz (lt_of_not_ge high) rz lz ha hb (eq ▸ cycle)

end OMA.R_oeis_a081169_R3
