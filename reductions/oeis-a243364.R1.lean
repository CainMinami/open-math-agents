import OMAStatements.S_oeis_a243364

/-!
# A two-parameter decimal family for A243364

-- Credit: @djinyus
-- Source: https://oeis.org/A243364

Read 245678 with successive place differences m, and then put 93
at distance r from the 8 (units to units). At x = y = 1 the polynomial
takes the value 125. Hence both spacings may be chosen independently
on a whole subgrid surviving any fixed finite list of primes.
The two remaining estimates concern a *growing* cutoff: count survivors
and bound products of two large primes, including squares.
-/

namespace OMA.R_oeis_a243364_R1

open scoped Classical

/-- Every pair of positive multiples of K! survives the sieve through K. -/
theorem subgrid (K m r : ℕ) (hm : K.factorial ∣ m) (hr : K.factorial ∣ r)
    (pos : 0 < r) (p : ℕ) (hp : p.Prime) (le : p ≤ K) :
    ¬ p ∣ 93 + 10^r * (8 + 10^m * (7 + 10^m * (6 + 10^m * (5 + 10^m * (4 + 10^m * 2))))) := by
  intro hd
  by_cases h : p ∣ 10
  · have h₁ := dvd_pow h pos.ne'
    have h₂ : p ∣ 93 := (Nat.dvd_add_left (dvd_mul_of_dvd_left h₁ _)).mp hd
    have hc : Nat.Coprime 10 93 := by decide
    exact hp.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd h h₂)
  have reduce (k : ℕ) (hk : K.factorial ∣ k) : 10^k ≡ 1 [MOD p] := by
    have hφ := Nat.dvd_factorial (Nat.totient_pos.mpr hp.pos) ((Nat.totient_le p).trans le)
    obtain ⟨l,rfl⟩ := hφ.trans hk
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr h).symm).pow l
  have x := reduce m hm
  have y := reduce r hr
  have e := (x.mul_right 2).add_left 4
  have f := (x.mul e).add_left 5
  have g := (x.mul f).add_left 6
  have i := (x.mul g).add_left 7
  have j := (x.mul i).add_left 8
  have l := (y.mul j).add_left 93
  have dv : p ∣ 5^3 := (l.dvd_iff (dvd_refl p)).mp hd
  exact h ((hp.dvd_of_dvd_pow dv).trans (by decide : 5 ∣ 10))

private theorem count_shift (d b k v : ℕ) (hd : d ≠ 0) (hv : 0 < v)
    (hk : (Nat.digits 10 b).length ≤ k) :
    (Nat.digits 10 (b + 10^k * v)).count d =
      (Nat.digits 10 b).count d + (Nat.digits 10 v).count d := by
  have e := Nat.digits_append_zeroes_append_digits
    (n := b) (k := k - (Nat.digits 10 b).length) (by decide : 1 < 10) hv
  rw [Nat.add_sub_of_le hk] at e
  rw [← e]
  simp [List.count_replicate,Ne.symm hd]

theorem signature_digits (m r d : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (hd : d ≠ 0) :
    (Nat.digits 10 (93 + 10^r * (8 + 10^m * (7 + 10^m * (6 + 10^m * (5 + 10^m * (4 + 10^m * 2))))))).count d =
      [3,9,8,7,6,5,4,2].count d := by
  rw [count_shift d 93 r _ hd (by positivity) (by exact le_trans (by decide : (Nat.digits 10 93).length ≤ 2) hr)]
  rw [count_shift d 8 m _ hd (by positivity) (by exact le_trans (by decide : (Nat.digits 10 8).length ≤ 2) hm)]
  rw [count_shift d 7 m _ hd (by positivity) (by exact le_trans (by decide : (Nat.digits 10 7).length ≤ 2) hm)]
  rw [count_shift d 6 m _ hd (by positivity) (by exact le_trans (by decide : (Nat.digits 10 6).length ≤ 2) hm)]
  rw [count_shift d 5 m _ hd (by positivity) (by exact le_trans (by decide : (Nat.digits 10 5).length ≤ 2) hm)]
  rw [count_shift d 4 m _ hd (by positivity) (by exact le_trans (by decide : (Nat.digits 10 4).length ≤ 2) hm)]
  rw [show Nat.digits 10 93 = [3,9] by decide,
      show Nat.digits 10 8 = [8] by decide,
      show Nat.digits 10 7 = [7] by decide,
      show Nat.digits 10 6 = [6] by decide,
      show Nat.digits 10 5 = [5] by decide,
      show Nat.digits 10 4 = [4] by decide,
      show Nat.digits 10 2 = [2] by decide]
  simp only [List.count_cons, List.count_nil]
  omega

private theorem place_bound {d m v k : ℕ} (h : d < 10^m) (hv : v < 10^k) :
    d + 10^m*v < 10^(m+k) := by
  rw [pow_add]
  have e := Nat.mul_le_mul_left (10^m) hv
  rw [Nat.mul_succ] at e
  omega

private theorem bounds (N m r : ℕ) (hN : 2 ≤ N)
    (hm : N ≤ m ∧ m < 2*N) (hr : N ≤ r ∧ r < 2*N) :
    N < 93 + 10^r * (8 + 10^m * (7 + 10^m * (6 + 10^m * (5 + 10^m * (4 + 10^m * 2))))) ∧
    93 + 10^r * (8 + 10^m * (7 + 10^m * (6 + 10^m * (5 + 10^m * (4 + 10^m * 2))))) < (10^(4*N))^3 := by
  have large := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ m by omega)
  have last := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ r by omega)
  have e := place_bound (m := m) (d := 4) (by omega) (by decide : 2 < 10^1)
  have e := place_bound (m := m) (d := 5) (by omega) e
  have e := place_bound (m := m) (d := 6) (by omega) e
  have e := place_bound (m := m) (d := 7) (by omega) e
  have e := place_bound (m := m) (d := 8) (by omega) e
  constructor
  · have h := Nat.lt_pow_self (n := r) (by decide : 1 < 10)
    have h' := Nat.mul_le_mul_left (10^r)
      (show 1 ≤ 8 + 10^m * (7 + 10^m * (6 + 10^m * (5 + 10^m * (4 + 10^m * 2)))) by omega)
    rw [Nat.mul_one] at h'
    omega
  · rw [← pow_mul]
    exact (place_bound (m := r) (d := 93) (by omega) e).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

/-- The cube bound leaves at most two prime factors with multiplicity. -/
theorem two_primes {v y : ℕ} (hv : 1 < v) (small : v < y^3)
    (rough : y < v.minFac) (composite : ¬ v.Prime) :
    ∃ p q : ℕ, y < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ v = p*q := by
  let p := v.minFac
  let q := v / p
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have eq : p*q = v := Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have pq : p ≤ q := Nat.minFac_le_div (by omega) composite
  refine ⟨p,q,rough,pq,pp,?_,eq.symm⟩
  by_contra nq
  have pos : 1 < q := pp.one_lt.trans_le pq
  have dvd : q.minFac ∣ v :=
    (Nat.minFac_dvd q).trans (eq ▸ (dvd_mul_left q p))
  have ge : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le dvd
  have le : y ≤ p := rough.le
  have b : y^2 ≤ q := (Nat.pow_le_pow_left (le.trans ge) 2).trans
    (Nat.minFac_sq_le_self (by omega) nq)
  have : y^3 ≤ v := by
    calc
      y^3 = y * y^2 := by ring
      _ ≤ p*q := Nat.mul_le_mul le b
      _ = v := eq
  omega

/-- Quantitative fixed-cutoff version of the first estimate: at least T²
survivors when the side of the parameter box is T times K factorial. -/
theorem fixed_cutoff (K T : ℕ) (ht : 2 ≤ T) :
  let N := T*K.factorial
  let f := fun z : ℕ × ℕ => 93 + 10^z.2 * (8 + 10^z.1 * (7 + 10^z.1 * (6 + 10^z.1 * (5 + 10^z.1 * (4 + 10^z.1 * 2)))))
  let box := Finset.Ico N (2*N) ×ˢ Finset.Ico N (2*N)
  T^2 ≤ (box.filter fun z => K < (f z).minFac).card := by
  intro N f box
  let g := fun i : ℕ => (T+i)*K.factorial
  have pos := Nat.factorial_pos K
  have hn : 2 ≤ N := ht.trans (Nat.le_mul_of_pos_right T pos)
  have interval (i : ℕ) (hi : i ∈ Finset.range T) : g i ∈ Finset.Ico N (2*N) := by
    have e := Finset.mem_range.mp hi
    apply Finset.mem_Ico.mpr
    constructor
    · exact Nat.mul_le_mul_right _ (by omega : T ≤ T+i)
    · unfold N g
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  let S := (Finset.range T).image g
  have size : S.card = T := by
    have inj : Function.Injective g := by
      intro i j h
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right pos h)
    exact (Finset.card_image_of_injective _ inj).trans (Finset.card_range T)
  have sub : S ×ˢ S ⊆ box.filter (fun z => K < (f z).minFac) := by
    rintro ⟨m,r⟩ h
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h₂
    have mi := interval i hi
    have rj := interval j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mi,rj⟩,?_⟩
    have hgt : N < f (g i,g j) :=
      (bounds N _ _ hn (Finset.mem_Ico.mp mi) (Finset.mem_Ico.mp rj)).1
    have hp := Nat.minFac_prime (by omega : f (g i,g j) ≠ 1)
    by_contra! hle
    exact subgrid K (g i) (g j) (dvd_mul_left _ _) (dvd_mul_left _ _)
      (by have := (Finset.mem_Ico.mp rj).1; omega) _ hp hle (Nat.minFac_dvd _)
  simpa only [Finset.card_product,size,pow_two] using Finset.card_le_card sub

/-- A lower bound on survivors of trial division, along unbounded blocks. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N ≥ B,
    let f := fun z : ℕ × ℕ => 93 + 10^z.2 * (8 + 10^z.1 * (7 + 10^z.1 * (6 + 10^z.1 * (5 + 10^z.1 * (4 + 10^z.1 * 2)))))
    let box := Finset.Ico N (2*N) ×ˢ Finset.Ico N (2*N)
    N ≤ 10 * (box.filter fun z => 10^(4*N) < (f z).minFac).card

/-- An upper bound for products of two large primes on every late block. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N ≥ B,
    let f := fun z : ℕ × ℕ => 93 + 10^z.2 * (8 + 10^z.1 * (7 + 10^z.1 * (6 + 10^z.1 * (5 + 10^z.1 * (4 + 10^z.1 * 2)))))
    let box := Finset.Ico N (2*N) ×ˢ Finset.Ico N (2*N)
    10 * (box.filter fun z => ∃ p q : ℕ, 10^(4*N) < p ∧ p ≤ q ∧
      p.Prime ∧ q.Prime ∧ f z = p*q).card < N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243364.main := by
  intro lower upper
  obtain ⟨B,hB⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N,hN,good⟩ := lower (B+b+2)
  have bad := hB N (by omega)
  let f := fun z : ℕ × ℕ => 93 + 10^z.2 * (8 + 10^z.1 * (7 + 10^z.1 * (6 + 10^z.1 * (5 + 10^z.1 * (4 + 10^z.1 * 2)))))
  let box := Finset.Ico N (2*N) ×ˢ Finset.Ico N (2*N)
  let rough := box.filter fun z => 10^(4*N) < (f z).minFac
  let pairs := box.filter fun z => ∃ p q : ℕ, 10^(4*N) < p ∧ p ≤ q ∧
    p.Prime ∧ q.Prime ∧ f z = p*q
  change N ≤ 10 * rough.card at good
  change 10 * pairs.card < N at bad
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show pairs.card < rough.card by omega)
  obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hz
  obtain ⟨hm,hr⟩ := Finset.mem_product.mp hb
  obtain ⟨ml,mu⟩ := Finset.mem_Ico.mp hm
  obtain ⟨rl,ru⟩ := Finset.mem_Ico.mp hr
  have bd : N < f z ∧ f z < (10^(4*N))^3 :=
    bounds N z.1 z.2 (by omega) ⟨ml,mu⟩ ⟨rl,ru⟩
  refine ⟨f z,⟨?_,?_,?_⟩,by omega⟩
  · by_contra np
    exact hz' (Finset.mem_filter.mpr ⟨hb,two_primes (by omega) bd.2 hd np⟩)
  · exact (signature_digits z.1 z.2 1 (by omega) (by omega) (by decide)).trans (by decide)
  · intro d lo hi
    apply (signature_digits z.1 z.2 d (by omega) (by omega) (by omega)).trans
    interval_cases d <;> decide

end OMA.R_oeis_a243364_R1
