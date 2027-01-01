import OMAStatements.S_oeis_a294307

/-! A constructive proof of Zhi-Wei Sun's OEIS A294307. -/

namespace PracticalComplements

/-- The subset-sum definition of Nat.IsPractical, written with Mathlib Finsets. -/
def practical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ m = ∑ i ∈ s, i

theorem practical_one : practical 1 := by
  intro m hm
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

-- No summand in a sum of naturals exceeds its total.
private lemma part_le {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ ∑ i ∈ s, i :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx

-- The divisor m itself extends the covered interval through 2*m-1.
private lemma remainder {m r : ℕ} (hm : practical m) (hr : r < 2*m) :
    ∃ s : Finset ℕ, s ⊆ m.divisors ∧ r = ∑ i ∈ s, i := by
  by_cases small : r ≤ m
  · exact hm r small
  obtain ⟨s,hs,eq⟩ := hm (r-m) (by omega)
  have fresh : m ∉ s := fun h => by have := part_le h; omega
  refine ⟨insert m s, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩) hs, ?_⟩
  rw [Finset.sum_insert fresh]
  omega

-- Divide by j. The remainder uses divisors below j, whereas every
-- divisor contributed by the quotient is a positive multiple of j.
theorem mul_double {m j : ℕ} (hm : practical m) (hm0 : 0 < m) (hj : 0 < j)
    (h : j ≤ 2*m) : practical (m*j) := by
  intro t ht
  obtain ⟨s,hs,es⟩ := remainder hm ((Nat.mod_lt t hj).trans_le h)
  obtain ⟨u,hu,eu⟩ := hm (t/j) (Nat.div_le_of_le_mul (by rwa [mul_comm]))
  have pos := (Nat.mul_pos hm0 hj).ne'
  have sep : Disjoint s (u.image (j * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx'
    have low := Nat.le_mul_of_pos_right j (Nat.pos_of_mem_divisors (hu hd))
    have high := part_le hx
    have := Nat.mod_lt t hj
    omega
  refine ⟨s ∪ u.image (j * ·), ?_, ?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pos⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hs hx)).1 _
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    rw [mul_comm m]
    exact Nat.mul_dvd_mul_left j (Nat.mem_divisors.mp (hu hd)).1
  · rw [Finset.sum_union sep, Finset.sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hj e),
      ← Finset.mul_sum, ← es, ← eu, Nat.mod_add_div]

end PracticalComplements

namespace PracticalPowerTowers

open PracticalComplements

def T (a : ℕ) : ℕ := 3^(2^a)

private theorem grow (a : ℕ) : T (a+1) = (T a)^2 := by
  simp only [T, pow_succ 2 a, pow_mul]

private theorem tall (a : ℕ) : 3 ≤ T a := by
  unfold T
  have h : 0 < 2^a := by positivity
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) h

private theorem diff_square {x : ℕ} (hx : 0 < x) : x^2-1 = (x-1)*(x+1) := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

private theorem square_step {x : ℕ} (hx : 3 ≤ x) (h : practical (x-1)) : practical (x^2-1) := by
  rw [diff_square (by omega)]
  exact mul_double h (by omega) (by omega) (by omega)

private theorem base_practical (a : ℕ) : practical (T a-1) := by
  induction a with
  | zero => exact mul_double (m:=1) (j:=2) practical_one (by decide) (by decide) (by decide)
  | succ a ih => rw [grow]; exact square_step (tall a) ih

private def S (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => x*S x h + 1

private theorem positive_sum {x h : ℕ} (hh : 0 < h) : 0 < S x h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  simp [S]

private theorem sum_equation {x : ℕ} (hx : 0 < x) (h : ℕ) : (x-1)*S x h = x^h-1 := by
  have aux : (x-1)*S x h + 1 = x^h := by
    induction h with
    | zero => simp [S]
    | succ h ih =>
      simp only [S,pow_succ,←ih]
      have hx' : x-1+1=x := by omega
      calc
        (x-1)*(x*S x h+1)+1 = ((x-1)*S x h)*x + (x-1+1) := by ring
        _ = ((x-1)*S x h+1)*x := by rw [hx']; ring
  omega

private theorem odd_factors {h x : ℕ} (ho : Odd h) (hx : 3 ≤ x) :
    ∃ q : ℕ, 0 < q ∧ q ≤ S x h ∧ S (x^2) h = S x h * q := by
  have hh : 0 < h := by obtain ⟨t,ht⟩ := ho; omega
  have hd : x+1 ∣ x^h+1 := by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow x 1
  obtain ⟨q,hq⟩ := hd
  have hpos : 0 < x^h := by positivity
  have hz : 0 < q := by by_contra! h; simp_all
  have hs := sum_equation (x:=x) (by omega) h
  have hS := positive_sum (x:=x) hh
  have hdiff : x-1+1=x := by omega
  have hbound : q ≤ S x h := by
    apply Nat.le_of_mul_le_mul_left (c:=x+1) _ (by omega)
    calc
      (x+1)*q = (x-1)*S x h+2 := by omega
      _ ≤ (x-1)*S x h + 2*S x h := by omega
      _ = (x+1)*S x h := by rw [←Nat.add_mul]; congr 1; omega
  refine ⟨q,hz,hbound,?_⟩
  have hx2 : 1 < x^2 := by nlinarith
  apply Nat.mul_left_cancel (n:=x^2-1) (by omega)
  calc
    (x^2-1)*S (x^2) h = (x^2)^h-1 := sum_equation (by omega) h
    _ = (x^h)^2-1 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 h]
    _ = (x^h-1)*(x^h+1) := diff_square hpos
    _ = (x^2-1)*(S x h*q) := by rw [←hs,hq,diff_square (by omega : 0<x)]; ring

private theorem append_sums {B h : ℕ} (hB : practical B) (hB0 : 0 < B)
    (ho : Odd h) (hsmall : S 3 h ≤ 2*B) (i : ℕ) : practical (B*S (T i) h) := by
  have hh : 0 < h := by obtain ⟨t,ht⟩ := ho; omega
  induction i with
  | zero => exact mul_double hB hB0 (positive_sum hh) hsmall
  | succ i ih =>
    obtain ⟨q,hq0,hq,hfactor⟩ := odd_factors ho (tall i)
    rw [grow,hfactor,←Nat.mul_assoc]
    have hs := positive_sum (x:=T i) hh
    have hle : S (T i) h ≤ B*S (T i) h := Nat.le_mul_of_pos_left _ hB0
    exact mul_double ih (Nat.mul_pos hB0 hs) hq0 (by omega)

/-- For a single a, every exponent from 1 through 2^a works simultaneously. -/
theorem family (a k : ℕ) (hk : 0 < k) (hka : k ≤ 2^a) : practical ((T a)^k-1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with he|ho
    · obtain ⟨t,ht⟩ := he
      have ht0 : 0<t := by omega
      have heq : k=t*2 := by omega
      rw [heq,pow_mul]
      have hbase : 3≤(T a)^t := (tall a).trans (by
        simpa only [pow_one] using Nat.pow_le_pow_right (by have := tall a; omega : 0<T a) ht0)
      exact square_step hbase (ih t (by omega) ht0 (by omega))
    · have hs := sum_equation (x:=3) (by decide) k
      have hv : 3^k ≤ T a := Nat.pow_le_pow_right (by decide) hka
      have hB := tall a
      have hsmall : S 3 k ≤ 2*(T a-1) := by omega
      rw [←sum_equation (x:=T a) (by omega) k]
      exact append_sums (base_practical a) (by omega) ho hsmall a

theorem infinitely_many (n : ℕ) :
    {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1≤k → k≤n → 0 < m^k-1 ∧ practical (m^k-1)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro cutoff
  let a := n+cutoff+1
  have ha : n ≤ a ∧ cutoff ≤ a := by dsimp [a]; omega
  have h2 : a < 2^a := Nat.lt_pow_self (by decide)
  have h3 : 2^a < T a := Nat.lt_pow_self (by decide : 1<3)
  refine ⟨T a,⟨by have := tall a; omega,?_⟩,by omega⟩
  intro k hk hkn
  have hl := Nat.pow_le_pow_right (n:=T a) (by have := tall a; omega) hk
  simp only [pow_one] at hl
  exact ⟨by have := tall a; omega, family a k hk (by omega)⟩

end PracticalPowerTowers

theorem OMA.solution : type_of% @OMA.S_oeis_a294307.main := by
  intro n _
  apply (PracticalPowerTowers.infinitely_many n).mono
  intro m hm
  refine ⟨hm.1,?_⟩
  intro k hk hn
  obtain ⟨hpos,hpr⟩ := hm.2 k hk hn
  refine ⟨hpos,?_⟩
  intro j hj
  obtain ⟨s,hs,he⟩ := hpr j hj.le
  exact ⟨s,hs,he.symm⟩

