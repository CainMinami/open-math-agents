import OMAStatements.S_mo_393769_c2
open OMA.S_mo_393769_c2 Polynomial

namespace MOCorrection
variable {r m : ℕ} {d : Fin r → ℤ}

private theorem locus (hm : 0 < m) (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) (z : Fin r → ℂ) :
    base d m p q z ↔ ∀ i, 0 ≤ d i → z i = 0 := by
  classical
  constructor
  · intro hb i hi
    let a : Fin r → ℕ := fun j => if j = i then m else 0
    have ha : ∑ j, a j = m := by simp [a]
    have hw : ∑ j, d j * (a j : ℤ) = d i * m := by simp [a, mul_ite]
    obtain ⟨s,t,he,hn⟩ : ∃ s t : ℕ, (s : ℤ) + t = d i * m ∧ p^s * q^t ≠ 0 := by
      rcases hpq with h | h
      · exact ⟨(d i).toNat * m, 0, by simp [Int.toNat_of_nonneg hi], by simp [h]⟩
      · exact ⟨0, (d i).toNat * m, by simp [Int.toNat_of_nonneg hi], by simp [h]⟩
    let b : Index d m := ⟨a,s,t,ha,he.trans hw.symm⟩
    have h := hb (Finsupp.single b 1)
    unfold sectionValue at h
    rw [Finsupp.sum_single_index (by simp)] at h
    have hz : ∏ j, z j ^ a j = z i ^ m := by
      simp [a]
    change 1 * (p^s * q^t) * (∏ j, z j ^ a j) = 0 at h
    rw [one_mul, hz] at h
    exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp h |>.resolve_left hn)
  · intro hz c
    apply Finset.sum_eq_zero
    intro b _
    obtain ⟨i,hi,hai⟩ : ∃ i, 0 ≤ d i ∧ b.a i ≠ 0 := by
      by_contra! h
      obtain ⟨j,hj⟩ : ∃ j, b.a j ≠ 0 := by
        by_contra! h0
        have := b.degree
        simp [h0] at this
        omega
      have neg : ∀ i, b.a i ≠ 0 → d i < 0 := fun i hn => lt_of_not_ge fun he => hn (h i he)
      have hh : ∑ i, d i * (b.a i : ℤ) < 0 := by
        apply Finset.sum_neg'
        · intro i _
          by_cases h0 : b.a i = 0
          · simp [h0]
          exact mul_nonpos_of_nonpos_of_nonneg (neg i h0).le (by positivity)
        exact ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos (neg j hj) (by positivity)⟩
      rw [← b.balance] at hh
      omega
    have hz0 : ∏ j, z j ^ b.a j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz i hi, zero_pow hai])
    simp [hz0]

private theorem bound (j : Fin r) (b : Index d m) :
    -(m : ℤ) * d j ≤ ∑ i, (d i - d j) * (b.a i : ℤ) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    b.degree, ← b.balance]
  linarith

private theorem estimate (j : Fin r) (w : Fin r → ℕ) (e k : ℕ)
    (he : 0 < e) (hw : ∀ i, d i - d j ≤ (e : ℤ) * w i)
    (hk : (e : ℤ) * k ≤ -(m : ℤ) * d j)
    (c : Index d m →₀ ℂ) (p q : ℂ) (z : Fin r → P) :
    X^k ∣ arcValue c p q (fun i => X^(w i) * z i) := by
  apply Finset.dvd_sum
  intro b _
  have h : k ≤ ∑ i, w i * b.a i := by
    have h' : (e : ℤ) * k ≤ (e : ℤ) * ↑(∑ i, w i * b.a i) := by
      apply (hk.trans (bound j b)).trans
      rw [Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Nat.cast_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw i) (by positivity)
    exact_mod_cast le_of_mul_le_mul_left h' (by positivity : (0 : ℤ) < e)
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow (X : P) h)
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

private theorem orders (c : Index split4 4 →₀ ℂ) (p q : ℂ) (x y z : P) :
    X^2 ∣ localEq c p q (X*x) (X*y) (X*z) ∧
    X^4 ∣ localEq c p q (X*x) (X*y) (X^2*z) := by
  constructor
  · have H := estimate 2 ![1,1,0,1] 2 2 (by decide) (d := split4)
      (by intro i; fin_cases i <;> decide) (by decide) c p q ![x,y,1,z]
    have he : (fun i : Fin 4 => (X : P)^(![1,1,0,1] i : ℕ) * ![x,y,1,z] i) =
        ![X*x,X*y,1,X*z] := by
      funext i
      fin_cases i <;> simp
    rw [he] at H
    exact H
  · have H := estimate 2 ![1,1,0,2] 1 4 (by decide) (d := split4)
      (by intro i; fin_cases i <;> decide) (by decide) c p q ![x,y,1,z]
    have he : (fun i : Fin 4 => (X : P)^(![1,1,0,2] i : ℕ) * ![x,y,1,z] i) =
        ![X*x,X*y,1,X^2*z] := by
      funext i
      fin_cases i <;> simp
    rw [he] at H
    exact H

noncomputable section
/-- Necessary arc test for formal contact equivalence. Substitute
T(a,b,c) into a putative coordinate change from normal coordinates.
Its linear part L is common to all arcs. We even allow unrelated higher
terms and units for different arcs, and compare only modulo T⁴. -/
def matchesJets (f : P → P → P → P) (g : ADE) : Prop :=
  ∃ L : V ≃ₗ[ℂ] V, ∀ a b c : P,
    let v := L ![a.eval 0, b.eval 0, c.eval 0]
    ∃ h : Fin 3 → P, ∃ u : P, u.eval 0 ≠ 0 ∧
      X^4 ∣ f (X*C (v 0) + X^2*h 0) (X*C (v 1) + X^2*h 1)
        (X*C (v 2) + X^2*h 2) - u * normal g (X*a) (X*b) (X*c)

private theorem obstruction {f : P → P → P → P}
    (hf : ∀ x y z : P, X^4 ∣ f (X*x) (X*y) (X^2*z)) {g : ADE}
    (hm : matchesJets f g) :
    ∃ L : V ≃ₗ[ℂ] V, ∀ (a b c w : P), w.eval 0 ≠ 0 →
      (normal g (X*a) (X*b) (X*c) = X^2*w ∨ normal g (X*a) (X*b) (X*c) = X^3*w) →
      L ![a.eval 0, b.eval 0, c.eval 0] 2 ≠ 0 := by
  obtain ⟨L,hL⟩ := hm
  refine ⟨L, ?_⟩
  intro a b c w hw he hz
  obtain ⟨h,u,hu,hd⟩ := hL a b c
  let v := L ![a.eval 0, b.eval 0, c.eval 0]
  have H := hf (C (v 0) + X*h 0) (C (v 1) + X*h 1) (h 2)
  rw [mul_add, mul_add, ← mul_assoc X X, ← sq, ← mul_assoc X X, ← sq] at H
  simp only [hz, map_zero, mul_zero, zero_add] at hd
  obtain ⟨k,hk⟩ := (dvd_sub_right H).mp hd
  have H0 : u*w = X*(X*k) ∨ u*w = X*k := by
    rcases he with h1 | h1 <;> rw [h1] at hk
    · left
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℂ)))
      linear_combination hk
    · right
      apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R := ℂ)))
      linear_combination hk
  rcases H0 with e | e <;> have := congrArg (Polynomial.eval (0 : ℂ)) e <;>
    simp [hu, hw] at this

private theorem cancelDir (L : V ≃ₗ[ℂ] V) (h : L ![1,0,0] 2 ≠ 0) (z : ℂ) :
    ∃ t : ℂ, L ![t,1,z] 2 = 0 := by
  let t := -(L ![0,1,z] 2) / (L ![1,0,0] 2)
  refine ⟨t, ?_⟩
  have hv : (![t,1,z] : V) = t • (![1,0,0] : V) + ![0,1,z] := by
    ext i
    fin_cases i <;> simp
  rw [hv, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (congrArg (· + L ![0,1,z] 2) (div_mul_cancel₀ _ h)).trans (neg_add_cancel _)

private theorem exclude {f : P → P → P → P}
    (hf : ∀ x y z : P, X^4 ∣ f (X*x) (X*y) (X^2*z)) (g : ADE) :
    ¬ matchesJets f g := by
  intro hm
  obtain ⟨L,H⟩ := obstruction hf hm
  have h1 : L ![1,0,0] 2 ≠ 0 := by
    cases g with
    | A n =>
      simpa using H 1 X 0 1 (by simp) (.inr (by simp [normal]; ring))
    | _ => simpa using H 1 0 0 1 (by simp) (.inl (by simp [normal]))
  by_cases ha : ∃ n, g = .A n
  · obtain ⟨n,rfl⟩ := ha
    obtain ⟨t,ht⟩ := cancelDir L h1 0
    by_cases h : t = 0
    · subst t
      exact (show L ![0,1,0] 2 ≠ 0 by
        simpa using H X 1 0 1 (by simp) (.inr (by simp [normal]; ring))) ht
    exact (show L ![t,1,0] 2 ≠ 0 by
      simpa using H (C t) 1 0 (C t) (by simp [h]) (.inl (by simp [normal]; ring))) ht
  obtain ⟨w, hw, he⟩ : ∃ w : P, w.eval 0 ≠ 0 ∧
      ∀ a : P, normal g (X*a) (X*1) (X*1) = X^2*a^2 + X^3*w := by
    cases g with
    | A n => exact False.elim (ha ⟨n,rfl⟩)
    | D n =>
      refine ⟨1 + X^n, ?_, fun a => by simp [normal, pow_add]; ring⟩
      cases n <;> norm_num
    | E6 => exact ⟨1+X, by simp, fun a => by simp [normal]; ring⟩
    | E7 => exact ⟨1+X, by simp, fun a => by simp [normal]; ring⟩
    | E8 => exact ⟨1+X^2, by simp, fun a => by simp [normal]; ring⟩
  obtain ⟨t,ht⟩ := cancelDir L h1 1
  by_cases h : t = 0
  · subst t
    exact (show L ![0,1,1] 2 ≠ 0 by
      simpa using H 0 1 1 w hw (.inr (by rw [he]; simp))) ht
  exact (show L ![t,1,1] 2 ≠ 0 by
    simpa using H (C t) 1 1 ((C t)^2 + X*w) (by simp [h]) (.inl (by rw [he]; ring))) ht

private theorem nonADE {f : P → P → P → P}
    (hf : ∀ x y z : P, X^4 ∣ f (X*x) (X*y) (X^2*z)) : ¬ duVal f := by
  rintro ⟨g,L,R,u,U,hu,h⟩
  apply exclude hf g
  refine ⟨L, ?_⟩
  intro a b c
  let A : Fin 3 → P := ![a,b,c]
  let v : V := ![a.eval 0,b.eval 0,c.eval 0]
  have hv : v = a.eval 0 • (![1,0,0] : V) + b.eval 0 • (![0,1,0] : V) +
      c.eval 0 • (![0,0,1] : V) := by
    ext i
    fin_cases i <;> simp [v]
  have div (i : Fin 3) : X ∣ lin L A i - C (L v i) := by
    rw [X_dvd_iff, hv, map_add, map_add, map_smul, map_smul, map_smul]
    simp [lin, A, mul_comm, Polynomial.coeff_zero_eq_eval_zero]
  choose t ht using div
  refine ⟨fun i => t i + along (R i) 4 A, C u + X * along U 4 A, by simp [hu], ?_⟩
  have he (i : Fin 3) : X * lin L A i + X^2 * along (R i) 4 A =
      X * C (L v i) + X^2 * (t i + along (R i) 4 A) := by
    linear_combination X * ht i
  have H := h 4 A
  dsimp only at H
  rw [he, he, he] at H
  exact H

end
end MOCorrection

open MOCorrection

theorem OMA.solution : type_of% @OMA.S_mo_393769_c2.main := by
  refine ⟨fun _ _ _ hm => locus hm, fun _ _ _ => estimate, ?_,
    fun c p q _ => orders c p q,
    fun c p q _ => nonADE (fun x y z => (orders c p q x y z).2)⟩
  intro p q hpq z
  rw [locus (by decide) p q hpq]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
  · rintro ⟨ha,hb,hc⟩ i hi
    fin_cases i
    · exact ha
    · exact hb
    · exact False.elim ((by decide : ¬ 0 ≤ split4 2) hi)
    · exact hc
