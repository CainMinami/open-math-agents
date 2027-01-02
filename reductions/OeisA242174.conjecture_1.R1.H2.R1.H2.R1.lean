import OMAReductions.R_OeisA242174_conjecture_1_R1_H2_R1

-- Reduction OeisA242174.conjecture_1.R1.H2.R1.H2.R1 of step OeisA242174.conjecture_1.R1.H2.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_OeisA242174_conjecture_1_R1_H2_R1_H2_R1

open Finset OeisA242174 OMA.R_OeisA242174_conjecture_1_R1

lemma strip_cube {p x m : ℕ} (hp : p.Prime) (ha : ¬ p ∣ m) (hx : p^3 ∣ x) :
    p^3 ∣ x / x.gcd m := by
  have hc : p.Coprime (x.gcd m) :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) (hp.coprime_iff_not_dvd.mpr ha)
  apply (hc.pow_left 3).dvd_of_dvd_mul_right
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left x m)]

/-- The previous product is reduced modulo the current term before cubing.
The factorial removes only primes in the excluded range. -/
lemma certify (B C P : ℕ)
    (test : let G := C.gcd ((P%C)^3)
            let V := G / G.gcd B.factorial
            0 < V ∧ V < B^3)
    (p : ℕ) (hp : p.Prime) (hl : B < p) (hold : p ∣ P) : ¬ p^3 ∣ C := by
  intro bad
  have hv : p^3 ∣ (P%C)^3 :=
    (((Nat.mod_modEq P C).pow 3).dvd_iff bad).mpr (pow_dvd_pow_of_dvd hold 3)
  have hs := strip_cube hp (mt hp.dvd_factorial.mp hl.not_ge) (Nat.dvd_gcd bad hv)
  exact (Nat.not_dvd_of_pos_of_lt test.1
    (test.2.trans_le (Nat.pow_le_pow_left hl.le 3))) hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e99a746c77aa74a269a6bfca654d3418fd5eb846/reductions/OeisA242174.conjecture_1.R1.lean (via LTS Wiki)
-- The recurrence scan follows @marcusbuffett, with a new test and a factorial accumulator.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
lemma finite_screen (n p k : ℕ) (hn : 1024 < n) (hu : n ≤ 2048) (hp : p.Prime)
    (hl : 4*(n-1)+1 < p) (_hk : 0 < k) (hk' : k+1 < n) (hd : p ∣ franel 4 k) :
    ¬ p^3 ∣ franel 4 n := by
  let scan : ℕ → ℕ × ℕ × ℕ × ℕ × Bool := Nat.rec (1,2,1,1,true) fun j st =>
    let n := j+1
    let C := st.2.1
    let P := st.2.2.1
    let L := st.2.2.2.1
    let B := 4*j+1
    let G := C.gcd ((P%C)^3)
    let V := G / G.gcd L
    let next := (2*(2*n+1)*(3*n^2+3*n+1)*C + 4*n*(4*n-1)*(4*n+1)*st.1) / (n+1)^3
    (C,next,P*C,L*(B+1)*(B+2)*(B+3)*(B+4),
      st.2.2.2.2 && (decide (n ≤ 1024) || decide (0 < V ∧ V < B^3)))
  have inv (j : ℕ) :
      (scan j).1 = franel 4 j ∧ (scan j).2.1 = franel 4 (j+1) ∧
      (scan j).2.2.1 = (∏ i ∈ range (j+1), franel 4 i) ∧
      (scan j).2.2.2.1 = (4*j+1).factorial ∧
      ((scan j).2.2.2.2 = true → n ≤ j → ¬ p^3 ∣ franel 4 n) := by
    induction j with
    | zero =>
      exact ⟨by decide +revert,by decide +revert,by decide +revert,by decide +revert,
        fun _ hh => by omega⟩
    | succ j ih =>
      obtain ⟨hu',hv,hP,hL,hi⟩ := ih
      refine ⟨hv,?_,?_,?_,?_⟩
      · change _ / (j+2)^3 = franel 4 (j+2)
        apply Nat.div_eq_of_eq_mul_left (by positivity)
        change 2*(2*(j+1)+1)*(3*(j+1)^2+3*(j+1)+1)*(scan j).2.1 +
          4*(j+1)*(4*(j+1)-1)*(4*(j+1)+1)*(scan j).1 = _
        rw [hu',hv,Nat.mul_comm (franel 4 (j+2))]
        exact (fourth_order_recurrence j).symm
      · change (scan j).2.2.1*(scan j).2.1 = _
        rw [prod_range_succ,hP,hv]
      · change (scan j).2.2.2.1*(4*j+1+1)*(4*j+1+2)*(4*j+1+3)*(4*j+1+4) = _
        rw [hL,show 4*(j+1)+1 = 4*j+1+4 by omega]
        rw [Nat.factorial_succ (4*j+1+3),Nat.factorial_succ (4*j+1+2),
          Nat.factorial_succ (4*j+1+1),Nat.factorial_succ (4*j+1)]
        ring
      · intro ht hnj
        let C := (scan j).2.1
        let P := (scan j).2.2.1
        let G := C.gcd ((P%C)^3)
        let V := G / G.gcd (scan j).2.2.2.1
        change ((scan j).2.2.2.2 && (decide (j+1 ≤ 1024) ||
          decide (0 < V ∧ V < (4*j+1)^3))) = true at ht
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
        rcases Nat.eq_or_lt_of_le hnj with h|h
        · subst n
          have ht' := ht.2.resolve_left (by omega)
          unfold V G P C at ht'
          rw [hv,hP,hL] at ht'
          exact certify (4*j+1) _ _ ht' p hp (by omega)
            (hd.trans (dvd_prod_of_mem (franel 4) (mem_range.mpr (by omega))))
        · exact hi ht.1 (by omega)
  exact (inv 2048).2.2.2.2 (by unfold scan; decide +kernel) hu

lemma det_step (p C A B x y u v : ℕ) (hc : p.Coprime C) (hb : p.Coprime B)
    (hne : ¬ x*v ≡ y*u [MOD p]) :
    ¬ (C*u)*(A*v+B*y) ≡ (C*v)*(A*u+B*x) [MOD p] := by
  intro eq
  rw [show (C*u)*(A*v+B*y) = C*A*u*v + C*B*(y*u) by ring,
      show (C*v)*(A*u+B*x) = C*A*u*v + C*B*(x*v) by ring] at eq
  exact hne (Nat.ModEq.cancel_left_of_coprime (hc.mul_right hb)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) eq)).symm

/-- Clearing denominators in the transfer from k to k+j+1 leaves
a determinant which is a unit at every prime in the stated range. -/
lemma transfer (k p j : ℕ) (hp : p.Prime) (hl : 4*(k+j)+1 < p) :
    let T := fun k : ℕ =>
    (Nat.rec (motive := fun _ => (ℕ × ℕ) × (ℕ × ℕ)) ((1,0),(0,1)) fun j s =>
      let m := k+j+1
      let C := (m+1)^3
      let A := 2*(2*m+1)*(3*m^2+3*m+1)
      let B := 4*m*(4*m-1)*(4*m+1)
      ((C*s.2.1,C*s.2.2),
        (A*s.2.1+B*s.1.1,A*s.2.2+B*s.1.2)))
    let s := T k j
    (¬ s.1.1*s.2.2 ≡ s.1.2*s.2.1 [MOD p]) ∧
    ∃ D : ℕ, D * franel 4 (k+j) = s.1.1*franel 4 k + s.1.2*franel 4 (k+1) ∧
      D * franel 4 (k+j+1) = s.2.1*franel 4 k + s.2.2*franel 4 (k+1) := by
  let T := fun k : ℕ =>
    (Nat.rec (motive := fun _ => (ℕ × ℕ) × (ℕ × ℕ)) ((1,0),(0,1)) fun j s =>
      let m := k+j+1
      let C := (m+1)^3
      let A := 2*(2*m+1)*(3*m^2+3*m+1)
      let B := 4*m*(4*m-1)*(4*m+1)
      ((C*s.2.1,C*s.2.2),
        (A*s.2.1+B*s.1.1,A*s.2.2+B*s.1.2)))
  induction j with
  | zero =>
    change (¬ (1:ℕ)*1 ≡ 0*0 [MOD p]) ∧
      ∃ D : ℕ, D * franel 4 k = 1*franel 4 k + 0*franel 4 (k+1) ∧
        D * franel 4 (k+1) = 0*franel 4 k + 1*franel 4 (k+1)
    refine ⟨?_,1,by simp,by simp⟩
    simpa only [one_mul,zero_mul,Nat.modEq_zero_iff_dvd] using hp.not_dvd_one
  | succ j ih =>
    obtain ⟨hdet,D,h0,h1⟩ := ih (by omega)
    let s := T k j
    let m := k+j+1
    let C := (m+1)^3
    let A := 2*(2*m+1)*(3*m^2+3*m+1)
    let B := 4*m*(4*m-1)*(4*m+1)
    have small (i : ℕ) (h : 0 < i) (h' : i < p) : p.Coprime i :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h h')
    have hc : p.Coprime C := (small (m+1) (by omega) (by omega)).pow_right 3
    have hb : p.Coprime B :=
      (((small 4 (by omega) (by omega)).mul_right (small m (by omega) (by omega))).mul_right
        (small (4*m-1) (by omega) (by omega))).mul_right (small (4*m+1) (by omega) (by omega))
    change D * franel 4 (k+j) = s.1.1*franel 4 k + s.1.2*franel 4 (k+1) at h0
    change D * franel 4 m = s.2.1*franel 4 k + s.2.2*franel 4 (k+1) at h1
    refine ⟨det_step p C A B s.1.1 s.1.2 s.2.1 s.2.2 hc hb hdet, C*D, ?_, ?_⟩
    · change C*D*franel 4 m = C*s.2.1*franel 4 k + C*s.2.2*franel 4 (k+1)
      rw [mul_assoc,h1]; ring
    · change C*D*franel 4 (m+1) =
        (A*s.2.1+B*s.1.1)*franel 4 k + (A*s.2.2+B*s.1.2)*franel 4 (k+1)
      have he : C * franel 4 (m+1) = A * franel 4 m + B * franel 4 (k+j) :=
        fourth_order_recurrence (k+j)
      rw [mul_comm C D,mul_assoc,he,mul_add,mul_left_comm D A,mul_left_comm D B,h1,h0]
      ring

/-- Exclude a common double zero of the initial sum and the second coefficient. -/
def H1 : Prop :=
  let T := fun k : ℕ =>
    (Nat.rec (motive := fun _ => (ℕ × ℕ) × (ℕ × ℕ)) ((1,0),(0,1)) fun j s =>
      let m := k+j+1
      let C := (m+1)^3
      let A := 2*(2*m+1)*(3*m^2+3*m+1)
      let B := 4*m*(4*m-1)*(4*m+1)
      ((C*s.2.1,C*s.2.2),
        (A*s.2.1+B*s.1.1,A*s.2.2+B*s.1.2)))
  ∀ k d p : ℕ, 0 < k → 0 < d → 2048 < k+d+1 → p.Prime → 4*(k+d)+1 < p →
    p^2 ∣ franel 4 k → ¬ p^2 ∣ (T k d).2.2

/-- At two simple zeros it suffices to exclude cancellation of the
first quotients modulo the square. Only the two initial sums occur. -/
def H2 : Prop :=
  let T := fun k : ℕ =>
    (Nat.rec (motive := fun _ => (ℕ × ℕ) × (ℕ × ℕ)) ((1,0),(0,1)) fun j s =>
      let m := k+j+1
      let C := (m+1)^3
      let A := 2*(2*m+1)*(3*m^2+3*m+1)
      let B := 4*m*(4*m-1)*(4*m+1)
      ((C*s.2.1,C*s.2.2),
        (A*s.2.1+B*s.1.1,A*s.2.2+B*s.1.2)))
  ∀ k d p : ℕ, 0 < k → 0 < d → 2048 < k+d+1 → p.Prime → 4*(k+d)+1 < p →
    let x := (T k d).2.1
    let y := (T k d).2.2
    p ∣ franel 4 k → ¬p^2 ∣ franel 4 k → p ∣ y → ¬p^2 ∣ y →
      ¬ p^2 ∣ x * (franel 4 k / p) + (y / p) * franel 4 (k+1)

lemma lift_obstruction {p a b x y : ℕ} (hp : p.Prime) (ha : p ∣ a) (hb : ¬ p ∣ b)
    (unit : p ∣ y → ¬ p ∣ x) (h : p^3 ∣ x*a + y*b) :
    (p^2 ∣ a ∧ p^2 ∣ y) ∨
    (p ∣ y ∧ ¬ p^2 ∣ a ∧ ¬ p^2 ∣ y ∧ p^2 ∣ x*(a/p) + (y/p)*b) := by
  have h1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans h
  have hy : p ∣ y := (hp.dvd_mul.mp ((Nat.dvd_add_right
    (dvd_mul_of_dvd_right ha x)).mp h1)).resolve_right hb
  have h2 := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans h
  by_cases hA : p^2 ∣ a
  · have he := (Nat.dvd_add_right (dvd_mul_of_dvd_right hA x)).mp h2
    exact Or.inl ⟨hA,((hp.coprime_iff_not_dvd.mpr hb).pow_left 2).dvd_of_dvd_mul_right he⟩
  right
  refine ⟨hy,hA,?_,?_⟩
  · intro hY
    have he := (Nat.dvd_add_left (dvd_mul_of_dvd_left hY b)).mp h2
    exact hA (((hp.coprime_iff_not_dvd.mpr (unit hy)).pow_left 2).dvd_of_dvd_mul_left he)
  · apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [← pow_succ',mul_add,mul_left_comm p x,Nat.mul_div_cancel' ha,
      ← mul_assoc p (y/p), Nat.mul_div_cancel' hy]
    exact h

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_1_R1_H2_R1.H2 := by
  intro h₁ h₂ n p k hn hp hl hk hk' hd
  by_cases hu : n ≤ 2048
  · exact finite_screen n p k hn hu hp hl hk hk' hd
  let d := n - (k+1)
  have he : n = k+d+1 := by omega
  have hl' : 4*(k+d)+1 < p := by omega
  have hnext : ¬ p ∣ franel 4 (k+1) :=
    fun hx => consecutive k p hp (by omega) ⟨hd,hx⟩
  let T := fun k : ℕ =>
    (Nat.rec (motive := fun _ => (ℕ × ℕ) × (ℕ × ℕ)) ((1,0),(0,1)) fun j s =>
      let m := k+j+1
      let C := (m+1)^3
      let A := 2*(2*m+1)*(3*m^2+3*m+1)
      let B := 4*m*(4*m-1)*(4*m+1)
      ((C*s.2.1,C*s.2.2),
        (A*s.2.1+B*s.1.1,A*s.2.2+B*s.1.2)))
  let s := T k d
  obtain ⟨hdet,D,_,hs⟩ := transfer k p d hp hl'
  have unit : p ∣ s.2.2 → ¬ p ∣ s.2.1 := by
    intro hy hx
    have hL := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hy s.1.1)
    have hR := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hx s.1.2)
    exact hdet (hL.trans hR.symm)
  intro bad
  rw [he] at bad
  have hsum := dvd_mul_of_dvd_right bad D
  rw [hs] at hsum
  rcases lift_obstruction hp hd hnext unit hsum with ⟨ha,hy⟩ | ⟨hy,ha,hY,hc⟩
  · exact h₁ k d p hk (by omega) (by omega) hp hl' ha hy
  · exact h₂ k d p hk (by omega) (by omega) hp hl' hd ha hy hY hc

end OMA.R_OeisA242174_conjecture_1_R1_H2_R1_H2_R1
