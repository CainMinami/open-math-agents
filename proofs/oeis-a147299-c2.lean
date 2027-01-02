import OMAStatements.S_oeis_a147299_c2

open OMA.S_oeis_a147299_c2

private theorem radical_sqfree (k : ℕ) :
    Squarefree (∏ p ∈ k.primeFactors, p) := by
  have hp : ∀ p ∈ k.primeFactors, Nat.Prime p :=
    fun _ h => (Nat.mem_primeFactors.mp h).1
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p h q g hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q g)).mpr hne)
  · exact fun p h => (hp p h).prime.squarefree

private theorem le_radical {d k : ℕ} (hk : k ≠ 0) (hd : d ∣ k) (hs : Squarefree d) :
    d ≤ ∏ p ∈ k.primeFactors, p := by
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (radical_sqfree k).ne_zero)
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hk)

private theorem in_search {m n : ℕ} (hm : 0 < m) (hlt : m < n) :
    radAt n m ∈ candidates n := by
  let j := min m (n - m)
  have hj : j ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr (by unfold j; omega)
  have he : j * n * (n - j) = m * n * (n - m) := by
    unfold j
    rcases le_total m (n - m) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Nat.sub_sub_self hlt.le]
      ac_rfl
  have hk : 0 < m * n * (n - m) :=
    Nat.mul_pos (Nat.mul_pos hm (hm.trans hlt)) (Nat.sub_pos_of_lt hlt)
  refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
  rw [he]
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.prod_primeFactors_dvd _, hk.ne'⟩, radical_sqfree _⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a147299_c2.main := by
  intro n hn
  have upper : ∀ m : ℕ, 0 < m → m < n → radAt n m ≤ a n :=
    fun _ hm hl => Finset.le_sup (f := id) (in_search hm hl)
  constructor
  · have hne : (candidates n).Nonempty := ⟨_, in_search Nat.one_pos (show 1 < n by omega)⟩
    obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup (candidates n) hne id
    have ha : a n = d := he
    obtain ⟨m, hm, hd⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hdv, hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdv, hk⟩ := Nat.mem_divisors.mp hdv
    refine ⟨m, ⟨by omega, by omega⟩, le_antisymm (upper m h1 (by omega)) ?_⟩
    rw [ha]
    exact le_radical hk hdv hs
  · rintro _ ⟨m, ⟨hm, hl⟩, rfl⟩
    exact upper m hm hl
