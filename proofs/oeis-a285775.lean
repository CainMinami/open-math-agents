import OMAStatements.S_oeis_a285775
-- oeis-a285775: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a285775

def W : ℕ := 2

def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    if s.2.length = 1 then s.1 else if s.2.isEmpty then decide (p = (0, 0)) else
      (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

lemma dout (s : Bool × List ℕ) (x y : ℤ) (h : x < -W ∨ W < x ∨ y < -W ∨ W < y) :
    decode s (x, y) = s.1 := if_neg (by dsimp only; omega)

def ok (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) && (List.range (2 * W + 3)).all λ i ↦ (List.range (2 * W + 3)).all λ j ↦
    let p : ℤ × ℤ := (i - W - 1, j - W - 1)
    decode s' p == rule (decode s p) ((nbrs p).countP (decode s))

lemma stp {s s' : Bool × List ℕ} (h : ok s s' = true) (x y : ℤ) :
    rule (decode s (x, y)) ((nbrs (x, y)).countP (decode s)) = decode s' (x, y) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  by_cases hw : -(W : ℤ) - 1 ≤ x ∧ x ≤ W + 1 ∧ -(W : ℤ) - 1 ≤ y ∧ y ≤ W + 1
  · have := h.2 (x + W + 1).toNat (by omega) (y + W + 1).toNat (by omega)
    rwa [show ((x + W + 1).toNat : ℤ) - W - 1 = x by omega,
      show ((y + W + 1).toNat : ℤ) - W - 1 = y by omega, eq_comm] at this
  · simp (disch := omega) only [nbrs, List.countP_cons, List.countP_nil, dout, h.1]
    cases s.1 <;> rfl

def stages : List (Bool × List ℕ) :=
  [(false, []),
   (true, [31, 27, 17, 27, 31]),
   (false, [0, 4, 14, 4, 0]),
   (true, [27, 31, 10, 31, 27]),
   (false, [0]),
   (true, [0])]

def ix (t : ℕ) : ℕ := if t < 4 then t else 4 + t % 2

lemma hok : ∀ i < 6, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by decide +kernel

lemma key (t : ℕ) : state t = decode (stages.getD (ix t) default) := by
  induction t with
  | zero =>
    funext ⟨x, y⟩
    change decide ((x,y) = (0,0)) = decode (false,[]) (x,y)
    unfold decode
    split
    · rfl
    · simp_all
      omega
  | succ t ih =>
    funext ⟨x, y⟩
    have := stp (hok (ix t) (by unfold ix; split_ifs <;> omega)) x y
    rwa [show ix (ix t + 1) = ix (t + 1) by unfold ix; split_ifs <;> omega, ← ih] at this

lemma vals : a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 1 ∧ a 3 = 1110 ∧ a 4 = 0 ∧ a 5 = 111111 ∧ a 6 = 0 ∧ a 7 = 11111111 ∧ a 8 = 0 ∧ a 9 = 1111111111 := by
  simp only [a,key]
  decide +kernel

lemma diag (n d : ℕ) (hn : 4 ≤ n) :
    state n ((d:ℤ), (d:ℤ)) = decide (n%2=1) := by
  rw [key, ix, if_neg (by omega)]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> unfold decode <;> split <;> rfl

lemma closed1 (n : ℕ) (hn : 4 ≤ n) (hp : n % 2 = 0) : (a n : ℚ) = (0 : ℚ) := by
  simp [a,fun d => diag n d hn,hp]

lemma closed2 (n : ℕ) (hn : 4 ≤ n) (hp : n % 2 = 1) : (a n : ℚ) = ((((10 : ℚ) ^ (n + 1)) - (1 : ℚ)) / (9 : ℚ)) := by
  simp [a,fun d => diag n d hn,hp]
  rw [geom_sum_eq (by norm_num)]
  norm_num

lemma gfrec0 (n : ℕ) (hn : 8 ≤ n) : (a n : ℚ) = ((101 : ℚ)) * (a (n - 2) : ℚ) + ((-100 : ℚ)) * (a (n - 4) : ℚ) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 4 := ⟨n-4,by omega⟩
  simp only [Nat.add_sub_cancel,Nat.reduceSubDiff]
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · simp (disch := omega) [closed1]
  · simp (disch := omega) [closed2,pow_add]
    ring1

open PowerSeries in
/-- G.f.: (1 + 10*x - 100*x^2 + 100*x^3 - x^4 + x^5 + 100*x^6 - 100*x^7) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)) -/
lemma gf0 : PowerSeries.mk (λ n ↦ (a n : ℚ)) = ((1 + 10*X - 100*X ^ 2 + 100*X ^ 3 - X ^ 4 + X ^ 5 + 100*X ^ 6 - 100*X ^ 7)) * (((1 - X)*(1 + X)*(1 - 10*X)*(1 + 10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((((1 - X)*(1 + X)*(1 - 10*X)*(1 + 10*X))) : ℚ⟦X⟧) = 1-101*X^2+100*X^4 by ring1]
  ext (_|_|_|_|_|_|_|_|m) <;>
    simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
  have hr := gfrec0 (m+8) (by omega)
  simp [Nat.add_assoc] at hr ⊢
  linarith only [hr]

end OMA.S_oeis_a285775

open OMA.S_oeis_a285775 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285775.main := by
  refine ⟨gf0, fun n hn hp => closed1 n hn (Nat.even_iff.mp hp),
    fun n hn hp => closed2 n hn (Nat.odd_iff.mp hp), ?_⟩
  intro n hn; qify; linarith [gfrec0 n hn]
