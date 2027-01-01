import OMAStatements.S_oeis_a365440_c2

open OMA.S_oeis_a365440_c2

namespace A365440Proof

private lemma bounds (a : ℕ) : 2 ≤ 2^(a+1) ∧ 2^(a+1) % 2 = 0 := by
  have h : 0 < 2^a := by positivity
  rw [pow_succ]
  omega

private lemma col {a n : ℕ} :
    n ∈ column (a+1) ↔ ∃ p : ℕ, p.Prime ∧ 2^(a+1) < p ∧ 2*n = 2^(a+1)*p := by
  have h : 0 < 2^(a+1) := by positivity
  constructor
  · rintro ⟨p,hp,hn,hl,_⟩
    have e : 2*n = 2^(a+1)*p := by rw [hn, Nat.add_sub_cancel, pow_succ]; ring
    rw [e] at hl
    exact ⟨p,hp,Nat.le_of_mul_le_mul_left hl h,e⟩
  · rintro ⟨p,hp,hl,e⟩
    refine ⟨p,hp,?_,?_,?_⟩
    · rw [Nat.add_sub_cancel]
      rw [pow_succ] at e
      nlinarith
    · rw [e]
      exact Nat.mul_le_mul_left _ hl
    · rw [e, mul_comm p]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos

private lemma infCol (a : ℕ) : (column (a+1)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (b + 2^(a+1) + 1)
  refine ⟨2^a*p, col.mpr ⟨p,pr,by omega,by rw [pow_succ]; ring⟩, ?_⟩
  have h : 0 < 2^a := by positivity
  exact lt_of_lt_of_le (by omega : b < p) (Nat.le_mul_of_pos_left p h)

private lemma one {n : ℕ} (hn : 0 < n) : consecutive n 1 :=
  ⟨2*n, by omega, by omega, by simp⟩

private lemma oddFactor {a p r : ℕ} (hp : p.Prime) (hr : r % 2 = 1)
    (hd : r ∣ 2^a*p) : r = 1 ∨ r = p := by
  have ho : Odd r := by exact ⟨r/2, by omega⟩
  exact (Nat.dvd_prime hp).mp
    (((Nat.coprime_two_left.mpr ho).pow_left a).symm.dvd_of_dvd_mul_left hd)

private lemma lengths {n a : ℕ} (hn : 0 < n) :
    n ∈ column (a+1) ↔
      ∀ d : ℕ, 0 < d → (consecutive n d ↔ d = 1 ∨ d = 2^(a+1)) := by
  obtain ⟨hb,he⟩ := bounds a
  rw [col]
  constructor
  · rintro ⟨p,hp,hpL,eq⟩ d hd
    constructor
    · rintro ⟨q,hq,par,prod⟩
      have e := eq.symm.trans prod
      by_cases h : d % 2 = 1
      · rcases oddFactor hp h (show d ∣ 2^(a+1)*p from ⟨q,e⟩) with rfl | rfl
        · exact Or.inl rfl
        · rw [mul_comm d] at e
          have := Nat.eq_of_mul_eq_mul_right hp.pos e
          omega
      · rcases oddFactor hp (show q % 2 = 1 by omega)
            (show q ∣ 2^(a+1)*p from ⟨d,by rw [e,mul_comm]⟩) with h1 | rfl
        · omega
        · exact Or.inr (Nat.eq_of_mul_eq_mul_right hp.pos e).symm
    · rintro (rfl | rfl)
      · exact one hn
      · have := hp.eq_two_or_odd
        exact ⟨p,hpL,by omega,eq⟩
  · intro h
    obtain ⟨p,hl,hpar,e⟩ := (h _ (by omega : 0 < 2^(a+1))).mpr (Or.inr rfl)
    refine ⟨p, Nat.prime_def_lt.mpr ⟨by omega, ?_⟩, hl, e⟩
    intro r hr hdiv
    obtain ⟨s,hs⟩ := hdiv
    have ro : r % 2 = 1 := by
      by_contra hh
      have h2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.mod_eq_zero_of_dvd (show 2 ∣ p from hs ▸ dvd_mul_of_dvd_left h2 s)
      omega
    have ss : 1 < s := by
      by_contra! hh
      nlinarith
    have big : 2^(a+1) < 2^(a+1)*s := by nlinarith
    have even : (2^(a+1)*s) % 2 = 0 := by rw [Nat.mul_mod,he]; simp
    have eq : 2*n = r*(2^(a+1)*s) := by rw [e,hs]; ring
    by_cases lt : r < 2^(a+1)*s
    · have := (h r (by omega)).mp ⟨_,lt,by omega,eq⟩
      omega
    · have := (h (2^(a+1)*s) (by omega)).mp
        ⟨r,by omega,by omega,by rw [eq,mul_comm]⟩
      omega

private def pulse (k d : ℕ) : ℤ :=
  if d = 1 ∨ d = 2^k then 1 else 0

private lemma pattern_diff (a i : ℕ) :
    (patternRow (a+1))[i]?.getD 0 = pulse (a+1) (i+1) - pulse (a+1) (i+2) := by
  cases a with
  | zero =>
    match i with
    | 0 => decide
    | 1 => decide
    | j+2 => simp [patternRow, pulse, show j+2+1 ≠ 2 by omega]
  | succ b =>
    have h : 4 ≤ 2^(b+1+1) := by
      rw [pow_succ]
      have := (bounds b).1
      omega
    cases i with
    | zero =>
      simp [patternRow,pulse,show 2 ≠ 2^(b+1+1) by omega]
    | succ j =>
      simp only [patternRow, show b+1+1 ≠ 1 by omega, if_false,
        List.cons_append, List.nil_append, List.getElem?_cons_succ]
      by_cases hj : j < 2^(b+1+1)-3
      · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_replicate,
          if_pos hj]
        unfold pulse
        split_ifs <;> first | omega | rfl
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
        rcases Nat.eq_zero_or_pos (j - (2^(b+1+1)-3)) with hz | hz
        · rw [hz]
          unfold pulse
          split_ifs <;> first | omega | rfl
        · by_cases ho : j - (2^(b+1+1)-3) = 1
          · rw [ho]
            unfold pulse
            split_ifs <;> first | omega | rfl
          · obtain ⟨t,ht⟩ : ∃ t, j - (2^(b+1+1)-3) = t+2 :=
              ⟨j - (2^(b+1+1)-3) - 2,by omega⟩
            rw [ht]
            unfold pulse
            split_ifs <;> first | omega | rfl

private lemma rows {n : ℕ} (hn : 0 < n) (a : ℕ) :
    n ∈ column (a+1) ↔ ∀ i : ℕ, entry n (i+1) = (patternRow (a+1))[i]?.getD 0 := by
  rw [lengths hn]
  constructor
  · intro h i
    rw [pattern_diff,entry]
    simp only [jump, pulse, h _ (Nat.succ_pos _)]
  · intro h
    have eq : ∀ i : ℕ, jump n (i+1) = pulse (a+1) (i+1) := by
      intro i
      induction i with
      | zero => simp [jump, one hn, pulse]
      | succ i ih =>
        specialize h i
        rw [entry,pattern_diff,ih] at h
        exact sub_right_inj.mp h
    intro d hd
    specialize eq (d-1)
    rw [Nat.sub_add_cancel hd,jump,pulse] at eq
    split_ifs at eq <;> simp_all only [iff_self, zero_ne_one, one_ne_zero]

end A365440Proof

open A365440Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a365440_c2.main := by
  classical
  letI : DecidablePred triangle := fun _ => Classical.propDecidable _
  refine ⟨?_,?_,?_⟩
  · rintro (_|a) n hk hn
    · omega
    exact rows hn a
  · rintro (_|a) hk
    · omega
    have mem (i : ℕ) : Nat.nth (column (a+1)) i ∈ triangle := by
      have hi := Nat.nth_mem_of_infinite (p := column (a+1)) (infCol a) i
      obtain ⟨p,hp,hl,e⟩ := col.mp hi
      refine ⟨a,p,hp,hl,?_⟩
      rw [pow_succ] at e
      nlinarith
    refine ⟨fun i => Nat.count triangle (Nat.nth (column (a+1)) i), ?_, ?_⟩
    · intro i j hij
      exact Nat.count_strict_mono (p := triangle) (mem i)
        (Nat.nth_strictMono (p := column (a+1)) (infCol a) hij)
    · exact fun i => (Nat.nth_count (p := triangle) (mem i)).symm
  · rintro (_|a) hk
    · omega
    exact infCol a
