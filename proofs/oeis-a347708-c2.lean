import OMAStatements.S_oeis_a347708_c2

open OMA.S_oeis_a347708_c2

private theorem bounds (l : List ℕ) (m : ℕ) (hm : 2 ≤ m) (h : ordered m l) :
    0 < (parts l).1 ∧ 0 < (parts l).2 ∧
    (parts l).1 * (parts l).2 = l.prod ∧
    (l.length % 2 = 1 → m * (parts l).2 ≤ (parts l).1) ∧
    (l.length % 2 = 0 → (parts l).1 ≤ (parts l).2) := by
  induction l generalizing m with
  | nil => simp [parts]
  | cons x xs ih =>
    rw [ordered] at h
    obtain ⟨ha,hb,hp,ho,he⟩ := ih x (hm.trans h.1) h.2
    simp only [parts, List.prod_cons, List.length_cons]
    refine ⟨Nat.mul_pos (by omega) hb, ha, ?_, ?_, ?_⟩
    · rw [← hp, mul_assoc, mul_comm (parts xs).2]
    · intro ht
      exact Nat.mul_le_mul h.1 (he (by omega))
    · intro ht
      exact ho (by omega)

private theorem prime_test (n : ℕ) (hn : 1 < n) :
    A072670 n = 0 ↔ (n+1).Prime := by
  rw [A072670, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h
    apply Nat.prime_def_lt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hdv
    obtain ⟨e, he⟩ := hdv
    by_contra hne
    have hd2 : 2 ≤ d := by
      by_cases hz : d = 0
      · simp [hz] at he
      omega
    have he2 : 2 ≤ e := by
      by_contra! hh
      interval_cases e <;> simp_all
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, one_mul, mul_one] at he
    by_cases hij : i ≤ j
    · apply h (i,j)
      dsimp
      omega
    · apply h (j,i)
      dsimp
      rw [mul_comm j i]
      omega
  · rintro hp ⟨i,j⟩ ⟨⟨hi,hj⟩,hle,he⟩
    dsimp at *
    have hf : n+1 = (i+1)*(j+1) := by rw [← he]; ring
    have hv := (Nat.dvd_prime hp).mp (show i+1 ∣ n+1 from ⟨_,hf⟩)
    have : 0 < i*j := Nat.mul_pos hi.1 hj.1
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a347708_c2.main := by
  classical
  intro n hn
  let S := (Nat.divisors n).filter fun d => d*d ≤ n
  let O := keys n (fun l => l.length % 2 = 1)
  have one : 1 ∈ S := by simp [S, Nat.mem_divisors]; omega
  have sep : Disjoint O (S.erase 1) := by
    rw [Finset.disjoint_left]
    intro d hd hs
    obtain ⟨_,l,hl,hp,rfl,ho⟩ := Finset.mem_filter.mp hd
    have hsmall := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).2
    obtain ⟨ha,hb,hprod,hodd,_⟩ := bounds l 2 le_rfl hl
    have hlt : (parts l).2 < (parts l).1 := by specialize hodd ho; omega
    exact (Nat.mul_lt_mul_of_pos_left hlt ha).not_ge (by rwa [hprod,hp])
  have eq : keys n (fun _ => True) = O ∪ S.erase 1 := by
    ext d
    rw [Finset.mem_union]
    constructor
    · intro hd
      obtain ⟨hv,l,hl,hp,rfl,_⟩ := Finset.mem_filter.mp hd
      by_cases ho : l.length % 2 = 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hv,l,hl,hp,rfl,ho⟩)
      right
      obtain ⟨ha,hb,hprod,_,he⟩ := bounds l 2 le_rfl hl
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_filter.mpr ⟨hv, ?_⟩⟩
      · cases l with
        | nil => simp at hp; omega
        | cons x xs =>
          rw [ordered] at hl
          have ht := (bounds xs x hl.1 hl.2).2.1
          simp only [parts]
          exact ne_of_gt (lt_of_lt_of_le (show 1 < x from hl.1)
            (Nat.le_mul_of_pos_right x ht))
      · exact (Nat.mul_le_mul_left _ (he (by omega))).trans (hprod.trans hp).le
    · rintro (hd|hd)
      · obtain ⟨hv,l,hl,hp,he,_⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨hv,l,hl,hp,he,trivial⟩
      · obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hd
        obtain ⟨hv,hle⟩ := Finset.mem_filter.mp hs
        have hpos := Nat.pos_of_mem_divisors hv
        obtain ⟨e,he⟩ := (Nat.mem_divisors.mp hv).1
        rw [he] at hle
        have hde := Nat.le_of_mul_le_mul_left hle hpos
        apply Finset.mem_filter.mpr
        exact ⟨hv,[d,e],by simp [ordered,hde]; omega,by simp [he],by simp [parts],trivial⟩
  have hc := Finset.card_erase_add_one one
  have hc' : A347460 n = a n + (S.erase 1).card := by
    unfold A347460
    rw [eq, Finset.card_union_of_disjoint sep]
    rfl
  change (a n : ℤ) = 1 + (A347460 n : ℤ) - S.card ∧
    ((a n : ℤ) = 1 + (A347460 n : ℤ) - S.card + (A072670 n : ℤ) ↔ _)
  rw [← prime_test n hn]
  omega
