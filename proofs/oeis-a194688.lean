import OMAStatements.S_oeis_a194688

-- Problem: A194688: first differences of A036554 (numbers whose binary representation ends in an odd number of zeros).
-- Upstream: formal-conjectures statements/oeis-a194688.lean:0 (declaration OMA.S_oeis_a194688.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let S be the set of positive m with odd 2-adic valuation; odd numbers are not in S and
2k is in S exactly when k > 0 and k is not in S. Write b(i) for the i-th element of S (from 0)
and G(i) = b(i+1) - b(i). Then b(0) = 2, b(1) = 6, and for x = b(i) the next element is x+2 if
x+2 is in S and x+4 otherwise. The key observation is the doubling map x -> 2x - 2: if
b(beta) = 2x - 2 then the elements of S after 2x - 2 are 2x+2 (when the next element after x
is x+2), respectively 2x+2, 2x+4, 2x+6 (when it is x+4). So the gaps of S starting at index
beta are mu(G(i)), and the next block starts at 2*b(i+1) - 2. By induction the list
mu(G(0), ..., G(N-1)) is the list of the first gaps up to some index, hence so is every
iterate mu^k(4) (as G(0) = 4), and mu^n(4) has more than n letters. -/

namespace A194688Aux

open OMA.S_oeis_a194688

/-- Positive integers with odd 2-adic valuation. -/
def S (m : ℕ) : Prop := 0 < m ∧ Odd (padicValNat 2 m)

instance : DecidablePred S := fun m => inferInstanceAs (Decidable (0 < m ∧ Odd (padicValNat 2 m)))

theorem S_odd {m : ℕ} (h : m % 2 = 1) : ¬ S m := by
  rintro ⟨_, hv⟩
  have h0 : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [h0] at hv
  exact absurd hv (by decide)

theorem S_two_mul (k : ℕ) : S (2 * k) ↔ (0 < k ∧ ¬ S k) := by
  by_cases h : k=0
  · simp [h,S]
  simp only [S,padicValNat.mul (by decide : 2≠0) h,padicValNat_self,Nat.odd_iff]
  omega

theorem S_even {m : ℕ} (h : S m) : m % 2 = 0 := by
  by_contra h'
  exact S_odd (by omega) h

theorem S_pos {m : ℕ} (h : S m) : 0 < m := by
  obtain ⟨h0, -⟩ := h
  exact h0

theorem S_inf : (Set.ofPred S).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  have hmem : 2 * (2 * M + 1) ∈ Set.ofPred S :=
    (S_two_mul (2 * M + 1)).mpr ⟨by omega, S_odd (by omega)⟩
  have := hM hmem
  omega

theorem nextOf (i x y : ℕ) (hx : Nat.nth S i = x) (hy : S y) (hxy : x < y)
    (hb : ∀ j, x < j → j < y → ¬ S j) : Nat.nth S (i + 1) = y := by
  rw [← Nat.count_nth_succ_of_infinite S_inf i,hx,Nat.nth_count_eq_sInf]
  exact IsLeast.csInf_eq ⟨⟨hy,hxy⟩,fun j hj => le_of_not_gt fun h => hb j hj.2 h hj.1⟩

theorem b0 : Nat.nth S 0 = 2 := by
  rw [Nat.nth_zero]
  refine IsLeast.csInf_eq ⟨(S_two_mul 1).mpr ⟨by decide,S_odd (by decide)⟩,fun j hj => ?_⟩
  have := S_even hj
  have := S_pos hj
  omega

theorem b1 : Nat.nth S 1 = 6 := by
  apply nextOf 0 2 6 b0 ((S_two_mul 3).mpr ⟨by decide,S_odd (by decide)⟩) (by decide)
  intro j h1 h2 hj
  have := S_even hj
  rw [show j=2*2 by omega,S_two_mul] at hj
  exact hj.2 (b0 ▸ Nat.nth_mem_of_infinite S_inf 0)

theorem block (i x β : ℕ) (hx : Nat.nth S i = x) (hβ : Nat.nth S β = 2 * x - 2) :
    (S (x + 2) ∧ Nat.nth S (i + 1) = x + 2 ∧ Nat.nth S (β + 1) = 2 * x + 2) ∨
    (¬ S (x + 2) ∧ Nat.nth S (i + 1) = x + 4 ∧ Nat.nth S (β + 1) = 2 * x + 2 ∧
      Nat.nth S (β + 1 + 1) = 2 * x + 4 ∧ Nat.nth S (β + 1 + 1 + 1) = 2 * x + 6) := by
  have px : S x := by
    rw [← hx]
    exact Nat.nth_mem_of_infinite S_inf i
  have hxe : x % 2 = 0 := S_even px
  have hx0 : 0 < x := S_pos px
  have hβ1 : Nat.nth S (β + 1) = 2 * x + 2 := by
    apply nextOf β (2 * x - 2) (2 * x + 2) hβ
    · have := (S_two_mul (x + 1)).mpr ⟨by omega, S_odd (by omega)⟩
      rwa [show 2 * (x + 1) = 2 * x + 2 by ring] at this
    · omega
    · intro j h1 h2 hj
      have := S_even hj
      rw [show j=2*x by omega,S_two_mul] at hj
      exact hj.2 px
  by_cases h2 : S (x + 2)
  · left
    refine ⟨h2, ?_, hβ1⟩
    apply nextOf i x (x + 2) hx h2 (by omega)
    intro j h1 h3 hj; have := S_even hj; omega
  · right
    have h4 : S (x + 4) := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
      have ht1 : S (t + 1) := by
        by_contra hc
        apply h2
        have := (S_two_mul (t + 1)).mpr ⟨by omega, hc⟩
        rwa [show 2 * (t + 1) = 2 * t + 2 by ring] at this
      have hte := S_even ht1
      have := (S_two_mul (t + 2)).mpr ⟨by omega, S_odd (by omega)⟩
      rwa [show 2 * (t + 2) = 2 * t + 4 by ring] at this
    have hβ2 : Nat.nth S (β + 1 + 1) = 2 * x + 4 := by
      apply nextOf (β + 1) (2 * x + 2) (2 * x + 4) hβ1
      · have := (S_two_mul (x + 2)).mpr ⟨by omega, h2⟩
        rwa [show 2 * (x + 2) = 2 * x + 4 by ring] at this
      · omega
      · intro j h1 h3 hj; have := S_even hj; omega
    have hβ3 : Nat.nth S (β + 1 + 1 + 1) = 2 * x + 6 := by
      apply nextOf (β + 1 + 1) (2 * x + 4) (2 * x + 6) hβ2
      · have := (S_two_mul (x + 3)).mpr ⟨by omega, S_odd (by omega)⟩
        rwa [show 2 * (x + 3) = 2 * x + 6 by ring] at this
      · omega
      · intro j h1 h3 hj; have := S_even hj; omega
    refine ⟨h2, ?_, hβ1, hβ2, hβ3⟩
    apply nextOf i x (x + 4) hx h4 (by omega)
    intro j h1 h3 hj
    have := S_even hj
    exact h2 (by rwa [show x+2=j by omega])

/-- The gaps of S. -/
noncomputable def G (i : ℕ) : ℕ := Nat.nth S (i + 1) - Nat.nth S i

/-- The list of the first N gaps. -/
noncomputable def Gl (N : ℕ) : List ℕ := (List.range N).map G

theorem Gl_succ (N : ℕ) : Gl (N + 1) = Gl N ++ [G N] := by
  simp [Gl, List.range_succ]

theorem mu_append (l1 l2 : List ℕ) : mu (l1 ++ l2) = mu l1 ++ mu l2 := by
  simp [mu, List.flatMap_append]

theorem Gl_getD (i L : ℕ) (h : i < L) : (Gl L).getD i 0 = G i := by
  unfold Gl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  simp

theorem mainInd (N : ℕ) : ∃ β, mu (Gl N) = Gl β ∧ Nat.nth S β = 2 * Nat.nth S N - 2 := by
  induction N with
  | zero => exact ⟨0, rfl, by simp [b0]⟩
  | succ N ih =>
    obtain ⟨β, hmu, hβ⟩ := ih
    have hx2 : 2 ≤ Nat.nth S N := by
      rw [← b0]
      exact Nat.nth_monotone S_inf (Nat.zero_le N)
    rcases block N (Nat.nth S N) β rfl hβ with ⟨h2, hN1, hβ1⟩ | ⟨h2, hN1, hβ1, hβ2, hβ3⟩
    · refine ⟨β + 1, ?_, ?_⟩
      · rw [Gl_succ N,mu_append,hmu,Gl_succ β]
        rw [show G N=2 by unfold G;omega,show G β=4 by unfold G;omega]
        simp [mu]
      · omega
    · refine ⟨β+1+1+1,?_,by omega⟩
      rw [Gl_succ N,mu_append,hmu,Gl_succ (β+1+1),Gl_succ (β+1),Gl_succ β]
      rw [show G N=4 by unfold G;omega,show G β=4 by unfold G;omega,
        show G (β+1)=2 by unfold G;omega,show G (β+1+1)=2 by unfold G;omega]
      simp [mu]

theorem iterInd (k : ℕ) : ∃ L, mu^[k] [4] = Gl L ∧ k + 1 ≤ L := by
  induction k with
  | zero =>
    refine ⟨1, ?_, le_refl _⟩
    have hG0 : G 0 = 4 := by
      show Nat.nth S 1 - Nat.nth S 0 = 4
      rw [b1, b0]
    simp [Gl, hG0]
  | succ k ih =>
    obtain ⟨L, hL, hk⟩ := ih
    obtain ⟨β, hmu, hβ⟩ := mainInd L
    refine ⟨β, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hL, hmu]
    · have h6 : 6 ≤ Nat.nth S L := by
        rw [← b1]
        exact Nat.nth_monotone S_inf (by omega)
      have hlt : Nat.nth S L < Nat.nth S β := by
        rw [hβ]
        omega
      have := (Nat.nth_lt_nth S_inf).mp hlt
      omega

end A194688Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a194688.main := by
  intro n hn
  obtain ⟨L, hL, hk⟩ := A194688Aux.iterInd n
  show Nat.nth A194688Aux.S n - Nat.nth A194688Aux.S (n - 1) = _
  rw [hL, A194688Aux.Gl_getD (n - 1) L (by omega)]
  unfold A194688Aux.G
  rw [show n - 1 + 1 = n by omega]
