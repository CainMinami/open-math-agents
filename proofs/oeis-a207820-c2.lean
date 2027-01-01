import OMAStatements.S_oeis_a207820_c2
open OMA.S_oeis_a207820_c2


private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

private theorem spec (f : ℕ → Bool) (n : ℕ) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun ⟨a,b⟩ i hi => if h : i = n then h.symm ▸ a else b i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

private theorem gcd_spec (x k : ℕ) (l : k < x) (u : x < k*k) :
    (x.gcd k.factorial == 1) = true ↔ x.Prime := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have pos : 2 ≤ x := by
      by_contra! bad
      have : k = 0 := by omega
      subst k
      simp at u
    refine Nat.prime_def_le_sqrt.mpr ⟨pos, ?_⟩
    intro m a b c
    have := Nat.sqrt_lt.mpr u
    have d := Nat.dvd_gcd c (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ k))
    rw [h, Nat.dvd_one] at d
    omega
  · exact fun h => h.coprime_factorial_of_lt l

private def prime (x : ℕ) :=
  if x ≤ 22 then decide x.Prime
  else if x ≤ 452 then x.gcd (Nat.factorial 22) == 1
  else if x < 204304 then x.gcd (Nat.factorial 452) == 1
  else decide x.Prime

private theorem prime_spec (x : ℕ) : prime x = true ↔ x.Prime := by
  unfold prime
  split
  · simp
  split
  · exact gcd_spec x 22 (by omega) (by omega)
  split
  · exact gcd_spec x 452 (by omega) (by omega)
  · simp

private def mem (x : ℕ) := prime x && !prime (x-2)

private def check (x : ℕ) :=
  !(mem x && prime (x+4)) ||
    (every (fun i => !mem (x+1+i)) 3 &&
      !(every (fun i => !mem (x*10+1+i)) 39))

private theorem mem_spec (x : ℕ) : mem x = true ↔ inA x := by
  simp only [mem, inA, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, prime_spec]

private theorem empty_spec (x n : ℕ) :
    every (fun i => !mem (x+1+i)) n = true ↔
      ∀ z, x < z → z < x+1+n → ¬ inA z := by
  rw [spec]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, mem_spec]
  constructor
  · intro h z a b
    simpa only [show x+1+(z-(x+1)) = z by omega] using h (z-(x+1)) (by omega)
  · exact fun h i hi => h (x+1+i) (by omega) (by omega)

private theorem upper : qualifies 10 20347 := by
  refine ⟨(mem_spec _).mp (by decide +kernel), 20353, by decide,
    (mem_spec _).mp (by decide +kernel), ?_, ?_⟩
  · exact (empty_spec 20347 5).mp (by decide +kernel)
  · exact (empty_spec 203470 59).mp (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem batch :
    every (fun j => every (fun i => check (j*100+i)) 100) 204 = true := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207820_c2.main) := by
  intro h
  obtain ⟨p, least, _, cousin⟩ := h 10 (by decide)
  have bound : p ≤ 20347 := least.2 upper
  obtain ⟨hp,y,lt,hy,_,gap⟩ : qualifies 10 p := least.1
  have b := (spec _ _).mp batch (p/100) (by omega)
  have c := (spec _ _).mp b (p%100) (by omega)
  rw [show p/100*100+p%100 = p by omega] at c
  simp only [check, (mem_spec p).mpr hp, (prime_spec _).mpr cousin, Bool.and_self,
    Bool.not_true, Bool.false_or, Bool.and_eq_true] at c
  have sep : p+4 ≤ y := by
    by_contra! bad
    exact (empty_spec p 3).mp c.1 y lt bad hy
  have e := (empty_spec (p*10) 39).mpr (fun z a b => gap z a (by omega))
  have d := c.2
  rw [e] at d
  contradiction
