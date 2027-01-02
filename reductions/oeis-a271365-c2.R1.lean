import OMAStatements.S_oeis_a271365_c2

-- Reduction oeis-a271365-c2.R1 of A271365: Number of ordered ways to write n as u^2 + v^3 + x^4 + y^5 + z^6, where u is a positive integer, and v, x, y, z are nonnegative in
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a271365_c2_R1

-- In each block [N,2N), try all fifth powers at most N/2.
-- The remainders lie in [N/2,2N), where E records the gaps for the other three powers.
-- The first bound concerns only the density of those gaps.
def H1 : Prop :=
  ∀ j : ℕ, 21 ≤ j →
    let N := 2^j
    let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
    5*E.ncard ≤ N + N/2

-- D counts failures at one integer. M counts ordered lists of distinct failed shifts
-- over the whole block. Among extensions by one unused shift, the allowed failure
-- rate is the density of E plus one eighth. The product form includes M k = 0.
def H2 : Prop :=
  ∀ j : ℕ, 21 ≤ j →
    let N := 2^j
    let L := N + N/2
    let H := Nat.nthRoot 5 (N/2) + 1
    let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
    let D := fun i : ℕ => {y : ℕ | y < H ∧ N+i-y^5 ∈ E}.ncard
    let M := fun k : ℕ => ∑ i ∈ Finset.range N, (D i).descFactorial k
    ∀ k : ℕ, 1 ≤ k → 3*k < 2*j →
      8*L*M (k+1) ≤ (8*E.ncard + L) * (H-k) * M k

theorem tuples_finite (n : ℕ) :
    {x : ℕ × ℕ × ℕ × ℕ × ℕ | 0 < x.1 ∧
      x.1 ^ 2 + x.2.1 ^ 3 + x.2.2.1 ^ 4 + x.2.2.2.1 ^ 5 + x.2.2.2.2 ^ 6 = n}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n))))).subset
  rintro ⟨u,v,x,y,z⟩ ⟨_,e⟩
  change u^2+v^3+x^4+y^5+z^6 = n at e
  change u ≤ n ∧ v ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) u
  have h₃ := Nat.le_self_pow (by decide : 3 ≠ 0) v
  have h₄ := Nat.le_self_pow (by decide : 4 ≠ 0) x
  have h₅ := Nat.le_self_pow (by decide : 5 ≠ 0) y
  have h₆ := Nat.le_self_pow (by decide : 6 ≠ 0) z
  omega

theorem two_choices (n : ℕ) (hn : 1 ≤ n)
    (h : (∃ u v x y : ℕ, 0 < u ∧ n = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5))
    (g : (∃ u v x y : ℕ, 0 < u ∧ (n-1) = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5)) :
    2 ≤ OMA.S_oeis_a271365_c2.a n := by
  obtain ⟨u,v,x,y,hu,r⟩ := h
  obtain ⟨u',v',x',y',hu',r'⟩ := g
  let p : ℕ × ℕ × ℕ × ℕ × ℕ := (u,v,x,y,0)
  let q : ℕ × ℕ × ℕ × ℕ × ℕ := (u',v',x',y',1)
  have hne : p ≠ q := by simp [p,q]
  rw [← Set.ncard_pair hne]
  apply Set.ncard_le_ncard _ (tuples_finite n)
  rintro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact ⟨hu, by simp [p,r]⟩
  · exact ⟨hu', by simp only [q,one_pow]; omega⟩

-- Shifted masks for the finite classification, following the idea in note 3439972 by @Cameron-Lyons.
theorem see_shift (L : List ℕ) (f : ℕ → ℕ) (b n : ℕ) :
    (L.foldr (fun i a => (b <<< f i) ||| a) 0).testBit n = true ↔
      ∃ i ∈ L, f i ≤ n ∧ b.testBit (n - f i) = true := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, ih]

theorem see_holes (L : List ℕ) (n : ℕ) :
    (L.foldr (fun i a => ((1 : ℕ) <<< i) ||| a) 0).testBit n = true ↔ n ∈ L := by
  rw [see_shift L (fun i => i) 1]
  have one : ∀ j, Nat.testBit 1 j = true ↔ j = 0 := by
    intro j
    simpa using (show Nat.testBit (2^0) j = true ↔ j = 0 by rw [Nat.testBit_two_pow]; simp [eq_comm])
  simp only [one, Nat.sub_eq_zero_iff_le]
  grind

theorem classify (N U V X Y : ℕ) (holes : List ℕ)
    (cert :
      let b := (List.range U).foldr (fun i a => (1 <<< (i+1)^2) ||| a) (0 : ℕ)
      let c := (List.range V).foldr (fun i a => (b <<< i^3) ||| a) 0
      let w := (List.range X).foldr (fun i a => (c <<< i^4) ||| a) 0
      let m := (List.range Y).foldr (fun i a => (w <<< i^5) ||| a) 0
      m % 2^N = (2^N-1) ^^^ holes.foldr (fun i a => ((1 : ℕ) <<< i) ||| a) 0)
    (n : ℕ) (hn : n < N) (hU : n < (U+1)^2) (hV : n < V^3)
    (hX : n < X^4) (hY : n < Y^5) : (¬ (∃ u v x y : ℕ, 0 < u ∧ n = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5)) ↔ n ∈ holes := by
  have h := congrArg (fun m : ℕ => m.testBit n) cert
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hn, Bool.true_and] at h
  have hm := congrArg (fun b => b = true) h
  have one : ∀ j, Nat.testBit 1 j = true ↔ j = 0 := by
    intro j
    simpa using (show Nat.testBit (2^0) j = true ↔ j = 0 by rw [Nat.testBit_two_pow]; simp [eq_comm])
  have flip : ∀ b : Bool, (true ^^ b) = true ↔ ¬ b = true := by decide
  change (_ = true) = (_ = true) at hm
  simp only [flip, see_holes, see_shift,
    List.mem_range, one, eq_iff_iff] at hm
  rw [← not_iff_not, not_not, ← hm]
  constructor
  · rintro ⟨u,v,x,y,hu,e⟩
    have u1 : u-1 < U := by
      by_contra! hc
      have := Nat.pow_le_pow_left (show U+1 ≤ u by omega) 2
      omega
    have v1 : v < V := by
      by_contra! hc
      have := Nat.pow_le_pow_left hc 3
      omega
    have x1 : x < X := by
      by_contra! hc
      have := Nat.pow_le_pow_left hc 4
      omega
    have y1 : y < Y := by
      by_contra! hc
      have := Nat.pow_le_pow_left hc 5
      omega
    refine ⟨y,y1,by omega,x,x1,by omega,v,v1,by omega,u-1,u1,?_⟩
    rw [Nat.sub_add_cancel hu]
    omega
  · rintro ⟨y,_,ey,x,_,ex,v,_,ev,u,_,eu,eq⟩
    exact ⟨u+1,v,x,y,by omega,by omega⟩

set_option maxRecDepth 4000 in
theorem finite_four (n : ℕ) (hn : 0 < n) (hlt : n < 2097152) :
    (¬ (∃ u v x y : ℕ, 0 < u ∧ n = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5)) ↔
      n ∈ ({8, 15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063,
        1287, 2127, 5135, 6811, 7499, 9191, 26471} : Finset ℕ) := by
  have hh : n ∈ ([0,8,15,23,55,62,71,471,478,510,646,806,839,879,939,1023,1063,1287,2127,5135,6811,7499,9191,26471] : List ℕ) ↔
      n ∈ ({8, 15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063,
        1287, 2127, 5135, 6811, 7499, 9191, 26471} : Finset ℕ) := by
    simp [hn.ne']
  rw [← hh]
  apply classify 2097152 1449 128 39 19 _ _ n hlt <;> try omega
  decide +kernel

theorem pair_lb (n u v x y z U V X Y Z : ℕ)
    (h : 0 < u ∧ u^2+v^3+x^4+y^5+z^6 = n)
    (g : 0 < U ∧ U^2+V^3+X^4+Y^5+Z^6 = n)
    (e : (u,v,x,y,z) ≠ (U,V,X,Y,Z)) : 2 ≤ OMA.S_oeis_a271365_c2.a n := by
  rw [← Set.ncard_pair e]
  apply Set.ncard_le_ncard _ (tuples_finite n)
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact h
  · exact g

theorem single_lb (n u v x y z : ℕ)
    (h : 0 < u ∧ u^2+v^3+x^4+y^5+z^6 = n)
    (hm : n ∈ ({1, 8, 15, 16, 23, 24, 56} : Finset ℕ)) :
    0 < OMA.S_oeis_a271365_c2.a n ∧ (OMA.S_oeis_a271365_c2.a n = 1 → n ∈ ({1, 8, 15, 16, 23, 24, 56} : Finset ℕ)) := by
  exact ⟨(Set.ncard_pos (tuples_finite n)).mpr ⟨(u,v,x,y,z),h⟩, fun _ => hm⟩

theorem enough_reps {n : ℕ} (h : 2 ≤ OMA.S_oeis_a271365_c2.a n) :
    0 < OMA.S_oeis_a271365_c2.a n ∧ (OMA.S_oeis_a271365_c2.a n = 1 → n ∈ ({1, 8, 15, 16, 23, 24, 56} : Finset ℕ)) := by
  exact ⟨by omega, by omega⟩

-- The consecutive-input idea was pointed out by @mattdax in note 3324605.
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem five_from_four
    (H : ∀ n : ℕ, 0 < n → ((¬ (∃ u v x y : ℕ, 0 < u ∧ n = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5)) ↔
      n ∈ ({8, 15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063,
        1287, 2127, 5135, 6811, 7499, 9191, 26471} : Finset ℕ)))
    (n : ℕ) (hn : 1 ≤ n) :
    0 < OMA.S_oeis_a271365_c2.a n ∧ (OMA.S_oeis_a271365_c2.a n = 1 → n ∈ ({1, 8, 15, 16, 23, 24, 56} : Finset ℕ)) := by
  by_cases bad : n ∈ ({1,8,15,23,55,62,71,471,478,510,646,806,839,879,939,1023,1063,1287,2127,5135,6811,7499,9191,26471,
      9,16,24,56,63,72,472,479,511,647,807,840,880,940,1024,1064,1288,2128,5136,6812,7500,9192,26472} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at bad
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact single_lb 1 1 0 0 0 0 (by decide) (by decide)
    · exact single_lb 8 2 1 1 1 1 (by decide) (by decide)
    · exact single_lb 15 2 2 1 1 1 (by decide) (by decide)
    · exact single_lb 23 2 1 2 1 1 (by decide) (by decide)
    · exact enough_reps (pair_lb 55 5 3 1 1 1 6 1 2 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 62 6 2 2 1 1 1 3 1 2 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 71 2 4 1 1 1 6 1 1 2 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 471 21 3 1 1 1 19 3 3 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 478 2 6 4 1 1 8 5 4 2 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 510 22 2 2 1 1 20 3 3 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 646 19 3 4 1 1 18 4 4 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 806 22 4 4 1 1 6 8 4 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 839 18 8 1 1 1 27 3 3 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 879 15 3 5 1 1 6 6 5 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 939 13 8 4 1 1 29 4 1 2 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 1023 6 9 4 1 1 28 5 3 2 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 1063 3 9 3 3 1 6 1 1 4 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 1287 31 1 3 3 1 11 5 2 4 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 2127 46 2 1 1 1 13 11 5 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 5135 61 11 3 1 1 42 14 5 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 6811 31 18 2 1 1 66 13 4 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 7499 79 10 4 1 1 64 10 7 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 9191 82 4 7 1 1 51 3 9 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 26471 28 29 6 1 1 46 28 7 1 1 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 9 3 0 0 0 0 1 2 0 0 0 (by decide) (by decide) (by decide))
    · exact single_lb 16 4 0 0 0 0 (by decide) (by decide)
    · exact single_lb 24 4 2 0 0 0 (by decide) (by decide)
    · exact single_lb 56 4 2 0 2 0 (by decide) (by decide)
    · exact enough_reps (pair_lb 63 6 3 0 0 0 2 3 0 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 72 8 2 0 0 0 4 2 2 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 472 16 6 0 0 0 9 7 2 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 479 14 3 4 0 0 2 6 2 3 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 511 22 3 0 0 0 14 3 4 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 647 21 5 3 0 0 16 7 2 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 807 5 5 5 2 0 22 4 2 3 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 840 24 2 4 0 0 28 2 2 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 880 28 4 0 2 0 14 3 5 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 940 26 2 4 0 0 30 2 0 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 1024 32 0 0 0 0 16 8 4 0 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 1064 8 10 0 0 0 32 2 0 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 1288 32 2 4 0 0 16 10 0 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 2128 20 12 0 0 0 40 8 2 0 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 5136 68 8 0 0 0 32 16 2 0 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 6812 50 6 8 0 0 74 2 6 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 7500 25 19 2 0 0 4 19 5 0 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 9192 64 10 8 0 0 80 14 2 2 0 (by decide) (by decide) (by decide))
    · exact enough_reps (pair_lb 26472 88 23 9 0 0 127 7 10 0 0 (by decide) (by decide) (by decide))
  · have ht : 1 < n := by
      by_contra! hc
      obtain rfl : n = 1 := by omega
      exact bad (Finset.mem_insert_self _ _)
    apply enough_reps
    apply two_choices n hn
    · by_contra hc
      apply bad
      have hh := (H n hn).mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      omega
    · by_contra hc
      apply bad
      have hh := (H (n-1) (by omega)).mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
      omega


-- There are enough distinct shifts to take K = ceil (2j / 3) draws.
theorem order_bound (j : ℕ) (hj : 20 ≤ j) :
    (2*j+2)/3 ≤ Nat.nthRoot 5 (2^j / 2) + 1 := by
  have h : 2 * (2*j)^5 ≤ 3^5 * 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have sp : (10*(2*(j+1)))^5 ≤ (11*(2*j))^5 :=
        Nat.pow_le_pow_left (by omega) _
      rw [pow_succ 2 j]
      linarith only [ih, sp, show 0 ≤ (2*j)^5 by omega]
  have t := Nat.lt_pow_nthRoot_add_one (by decide : 5 ≠ 0) (2^j/2)
  have u : (2*j)^5 ≤ (3*(Nat.nthRoot 5 (2^j / 2)+1))^5 := by
    rw [mul_pow 3]
    omega
  have v := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp u
  omega

theorem gain (j : ℕ) (hj : 20 ≤ j) : 2^j < 3^((2*j+2)/3) := by
  have p : (2^j)^3 < (3^((2*j+2)/3))^3 := by
    calc
      (2^j)^3 = 8^j := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      _ < 9^j := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 3^(2*j) := by rw [pow_mul]; rfl
      _ ≤ (3^((2*j+2)/3))^3 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  exact (not_le_of_gt p) (Nat.pow_le_pow_left h _)

-- The two bounds make the fraction of surviving lists shrink by at least
-- a factor of three per draw. A single integer with D i = H would contribute
-- all H.descFactorial K lists, contradicting the bound at order K.
theorem sieve (N H L C K : ℕ) (D : ℕ → ℕ)
    (hL : 0 < L) (hc : 5*C ≤ L) (hk : K ≤ H) (hn : N < 3^K)
    (hinit : 3*(∑ i ∈ Finset.range N, D i) ≤ H*N)
    (hstep : ∀ k, 1 ≤ k → k < K → 8*L*(∑ i ∈ Finset.range N, (D i).descFactorial (k+1)) ≤
      (8*C + L)*(H-k)*(∑ i ∈ Finset.range N, (D i).descFactorial k))
    (i : ℕ) (hi : i < N) : D i ≠ H := by
  let M (k : ℕ) := ∑ i ∈ Finset.range N, (D i).descFactorial k
  have decay (k : ℕ) (he : k < K) : 3 * M (k+1) ≤ (H-k) * M k := by
    by_cases h0 : k = 0
    · subst k
      simpa [M, Nat.descFactorial_succ] using hinit
    have f : 8*L*M (k+1) ≤ (8*C+L)*((H-k)*M k) := by
      rw [← mul_assoc (8*C+L)]
      exact hstep k (by omega) he
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*L by omega)
    have hh := Nat.mul_le_mul_right ((H-k)*M k) (show 3*(8*C+L) ≤ 8*L by omega)
    nlinarith only [hh, f]
  have bound (k : ℕ) (he : k ≤ K) : 3^k * M k ≤ N * H.descFactorial k := by
    induction k with
    | zero => simp [M]
    | succ k ih =>
      calc
        3^(k+1) * M (k+1) = 3^k * (3 * M (k+1)) := by ring
        _ ≤ 3^k * ((H-k)*M k) := Nat.mul_le_mul_left _ (decay k he)
        _ = (H-k) * (3^k*M k) := by ring
        _ ≤ (H-k) * (N*H.descFactorial k) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = N*H.descFactorial (k+1) := by rw [Nat.descFactorial_succ]; ring
  intro h
  have hstr : H.descFactorial K ≤ M K := by
    rw [← h]
    exact Finset.single_le_sum (f := fun t => (D t).descFactorial K)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have bb := (Nat.mul_le_mul_left (3^K) hstr).trans (bound K le_rfl)
  exact (not_lt_of_ge bb) (Nat.mul_lt_mul_of_pos_right hn (Nat.descFactorial_pos.mpr hk))

-- At order one each fixed shift maps its failures injectively into E.
theorem first_moment (N H : ℕ) (E : Set ℕ) (hE : E.Finite)
    (hy : ∀ y < H, y^5 ≤ N/2) :
    (∑ i ∈ Finset.range N, {y : ℕ | y < H ∧ N+i-y^5 ∈ E}.ncard) ≤ H * E.ncard := by
  classical
  have hh (i : ℕ) : {y : ℕ | y < H ∧ N+i-y^5 ∈ E}.ncard =
      ∑ y ∈ Finset.range H, if N+i-y^5 ∈ E then (1 : ℕ) else 0 := by
    have eq : {y : ℕ | y < H ∧ N+i-y^5 ∈ E} =
        ↑((Finset.range H).filter (fun y => N+i-y^5 ∈ E)) := by
      ext y
      simp
    rw [eq, Set.ncard_coe_finset]
    simp
  simp_rw [hh]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range H, E.ncard := by
      apply Finset.sum_le_sum
      intro y ymem
      have yy := hy y (Finset.mem_range.mp ymem)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard_of_injOn (fun i : ℕ => N+i-y^5) _ _ hE
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i hi j hj eq
        dsimp only at eq
        omega
    _ = _ := by simp

theorem tail (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2097152 ≤ n) :
    ∃ u v x y : ℕ, 0 < u ∧ n = u^2 + v^3 + x^4 + y^5 := by
  let j := Nat.log2 n
  let N := 2^j
  let H := Nat.nthRoot 5 (N/2) + 1
  let E := {m : ℕ | N/2 ≤ m ∧ m < 2*N ∧
      ¬ ∃ u v x : ℕ, 0 < u ∧ m = u^2 + v^3 + x^4}
  let D := fun i : ℕ => {y : ℕ | y < H ∧ N+i-y^5 ∈ E}.ncard
  have lo : N ≤ n := Nat.log2_self_le (by omega)
  have hi : n < 2*N := by
    have h : n < 2^(j+1) := Nat.lt_log2_self
    rw [pow_succ, mul_comm] at h
    exact h
  have hj : 21 ≤ j := by
    by_contra! hc
    have : N ≤ 2^20 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN : 0 < N := by unfold N; positivity
  have hy (y : ℕ) (h : y < H) : y^5 ≤ N/2 := by
    refine (Nat.pow_le_pow_left (show y ≤ Nat.nthRoot 5 (N/2) from Nat.le_of_lt_succ h) 5).trans ?_
    exact Nat.pow_nthRoot_le (.inl (by decide))
  have hE : E.Finite := by
    apply (Set.finite_Iio (2*N)).subset
    exact fun _ hm => hm.2.1
  have hc : 5*E.ncard ≤ N+N/2 := h₁ j hj
  have hzero : 3*(∑ i ∈ Finset.range N, D i) ≤ H*N := by
    calc
      _ ≤ 3*(H*E.ncard) := Nat.mul_le_mul_left _ (first_moment N H E hE hy)
      _ = H*(3*E.ncard) := by ring
      _ ≤ H*N := Nat.mul_le_mul_left _ (by omega)
  have hmiss : D (n-N) ≠ H := by
    apply sieve N H (N+N/2) E.ncard ((2*j+2)/3) D (by omega) hc
      (order_bound j (by omega)) (gain j (by omega)) hzero _ (n-N) (by omega)
    exact fun k hk hk' => h₂ j hj k hk (by omega)
  by_contra bad
  apply hmiss
  have hs : {y : ℕ | y < H ∧ N+(n-N)-y^5 ∈ E} = Set.Iio H := by
    ext y
    constructor
    · exact fun h => h.1
    · intro h
      have yy := hy y h
      refine ⟨h,by omega,by omega,?_⟩
      rintro ⟨u,v,x,hu,e⟩
      exact bad ⟨u,v,x,y,hu,by omega⟩
  unfold D
  rw [hs,Set.ncard_Iio_nat]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271365_c2.main := by
  intro h₁ h₂
  have four : ∀ n : ℕ, 0 < n → ((¬ (∃ u v x y : ℕ, 0 < u ∧ n = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5)) ↔
      n ∈ ({8, 15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287, 2127, 5135, 6811, 7499, 9191, 26471} : Finset ℕ)) := by
    intro n hn
    by_cases hlt : n < 2097152
    · exact finite_four n hn hlt
    · have ht := tail h₁ h₂ n (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => (h ht).elim
      · omega
  exact ⟨five_from_four four, four⟩

end OMA.R_oeis_a271365_c2_R1
