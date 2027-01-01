import OMAReductions.R_oeis_a400802_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a400802 Finset
open scoped Classical

private theorem turn_add (n d i j : ℕ) :
    (d*2^i%(2^n-1))*2^j%(2^n-1) = d*2^(i+j)%(2^n-1) := by
  rw [Nat.mod_mul_mod,pow_add,mul_assoc]

private theorem turn_cycle {n d : ℕ} (_hn : 2 ≤ n) (hd : d < 2^n-1) :
    d*2^n%(2^n-1) = d := by
  have he : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel he]
  rw [mul_add,mul_one,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]

private theorem turn_pos {n d : ℕ} (hn : 2 ≤ n) (hp : 0 < d) (hd : d < 2^n-1)
    (i : ℕ) (hi : i ≤ n) : 0 < d*2^i%(2^n-1) := by
  by_contra! bad
  have h := turn_add n d i (n-i)
  rw [Nat.eq_zero_of_le_zero bad,zero_mul,Nat.zero_mod,Nat.add_sub_of_le hi,
    turn_cycle hn hd] at h
  omega

private theorem turn_eval {n d : ℕ} (hn : 2 ≤ n) (hp : 0 < d) (hd : d < 2^n-1)
    {i : ℕ} (hi : i ≤ n) (x : GaloisField 2 n) :
    x^(d*2^i%(2^n-1)) = (x^d)^(2^i) := by
  let _ := Fintype.ofFinite (GaloisField 2 n)
  rw [← pow_mul]
  by_cases z : x = 0
  · rw [z,zero_pow (turn_pos hn hp hd i hi).ne',zero_pow (by positivity)]
  have card : Fintype.card (GaloisField 2 n) = 2^n := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 n (by omega)]
  have e := FiniteField.pow_card_sub_one_eq_one x z
  rw [card] at e
  conv => rhs; arg 2; rw [← Nat.mod_add_div (d*2^i) (2^n-1)]
  rw [pow_add,pow_mul x (2^n-1),e,one_pow,mul_one]

private theorem turn_closed {n d : ℕ} (hn : 2 ≤ n) (hp : 0 < d) (hd : d < 2^n-1)
    (good : IsAPN n d) {i : ℕ} (hi : i ≤ n) : IsAPN n (d*2^i%(2^n-1)) := by
  intro b
  let F := fun x : GaloisField 2 n => (x+1)^d+x^d
  let G := fun x : GaloisField 2 n => (x+1)^(d*2^i%(2^n-1))+x^(d*2^i%(2^n-1))
  have fg (x) : G x = (iterateFrobenius _ 2 i) (F x) := by
    unfold F G
    rw [iterateFrobenius_def,add_pow_expChar_pow,turn_eval hn hp hd hi,turn_eval hn hp hd hi]
  change Set.ncard {x | G x = b} ≤ 2
  by_cases hit : ∃ y, G y = b
  · obtain ⟨y,rfl⟩ := hit
    apply le_trans _ (good (F y))
    apply Set.ncard_mono
    intro x h
    change G x = G y at h
    rw [fg,fg] at h
    exact (iterateFrobenius _ 2 i).injective h
  · have none : {x | G x = b} = ∅ := Set.eq_empty_of_forall_notMem (fun x h => hit ⟨x,h⟩)
    simp [none]

private theorem turn_lower {n d : ℕ} (hn : 2 ≤ n) (hp : 0 < d) (hd : d < 2^n-1)
    (good : IsAPN n d) {i : ℕ} (hi : i ≤ n) (ip : 0 < i)
    (fix : d*2^i%(2^n-1) = d) : n ≤ i+1 := by
  let _ := Fintype.ofFinite (GaloisField 2 n)
  let F := fun x : GaloisField 2 n => (x+1)^d+x^d
  let Z := univ.image F
  have q : 1 < (2:ℕ)^i := one_lt_pow₀ (by decide) ip.ne'
  have size : Z.card ≤ 2^i := by
    rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (GaloisField 2 n) q]
    apply Polynomial.card_le_degree_of_subset_roots
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp (show z ∈ Z from hz)
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ q)]
    unfold Polynomial.IsRoot F
    rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero,
      add_pow_expChar_pow,← turn_eval hn hp hd hi,← turn_eval hn hp hd hi,fix]
  have mult (z) : (univ.filter fun x => F x = z).card ≤ 2 := by
    rw [← Set.ncard_coe_finset]
    simpa only [coe_filter,Finset.mem_univ,true_and] using
      (show Set.ncard {x | F x = z} ≤ 2 from good z)
  have maps : Set.MapsTo F (↑(univ : Finset (GaloisField 2 n))) (↑Z) :=
    fun x hx => mem_image_of_mem _ hx
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^n = (univ : Finset (GaloisField 2 n)).card := by
      rw [card_univ,← Nat.card_eq_fintype_card,GaloisField.card 2 n (by omega)]
    _ = _ := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _z ∈ Z, 2 := sum_le_sum fun z _ => mult z
    _ = Z.card * 2 := by simp
    _ ≤ 2^(i+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ size

private theorem turn_free {n d : ℕ} (hn : 3 ≤ n) (hp : 0 < d) (hd : d < 2^n-1)
    (good : IsAPN n d) {i : ℕ} (hi : i < n)
    (fix : d*2^i%(2^n-1) = d) : i = 0 := by
  by_contra bad
  have le := turn_lower (by omega) hp hd good hi.le (by omega) fix
  have cyc := turn_add n d i 1
  rw [fix,show i+1 = n by omega,turn_cycle (by omega) hd] at cyc
  have := turn_lower (by omega) hp hd good (i := 1) (by omega) (by omega) cyc
  omega

private theorem turn_reduce {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2^n-1)
    (k : ℕ) : d*2^k%(2^n-1) = d*2^(k%n)%(2^n-1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases lt : k < n
    · rw [Nat.mod_eq_of_lt lt]
    rw [show k = n+(k-n) by omega,← turn_add,turn_cycle hn hd,
      Nat.add_mod_left]
    exact ih (k-n) (by omega)

private theorem turn_unique {n d : ℕ} (hn : 3 ≤ n) (hp : 0 < d) (hd : d < 2^n-1)
    (good : IsAPN n d) {i j : ℕ} (hi : i < n) (hj : j < n)
    (eq : d*2^i%(2^n-1) = d*2^j%(2^n-1)) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi eq.symm (by omega)).symm
  have m : 0 < 2^n-1 := by omega
  have le : j-i < n := by omega
  have same := turn_add n d i (j-i)
  rw [Nat.add_sub_of_le h,← eq] at same
  have z := turn_free hn (turn_pos (by omega) hp hd i hi.le) (Nat.mod_lt _ m)
    (turn_closed (by omega) hp hd good hi.le) le same
  omega

theorem OMA.solution : OMA.R_oeis_a400802_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  have h2 : 2 ≤ n := by omega
  have np : 0 < n := by omega
  have pow : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) np.ne'
  have mp : 0 < 2^n-1 := by omega
  let T := fun d i : ℕ => d*2^i%(2^n-1)
  let E := (Icc 1 (2^n-2)).filter (IsAPN n)
  let R := E.filter fun d => ∀ i, d ≤ T d i
  have ra : a n = R.card := by
    unfold a
    rw [← Set.ncard_coe_finset]
    congr 1
    ext d
    simp [R,E,T,and_assoc]
  have all : Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2^n-2 ∧ IsAPN n d} = E.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext d
    simp [E,and_assoc]
  have mem (d : ℕ) : d ∈ E ↔ 0 < d ∧ d < 2^n-1 ∧ IsAPN n d := by
    simp only [E,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨l,h⟩,g⟩
      exact ⟨l,by omega,g⟩
    · rintro ⟨l,h,g⟩
      exact ⟨⟨l,by omega⟩,g⟩
  have closed (d i : ℕ) (h : d ∈ E) (l : i < n) : T d i ∈ E := by
    obtain ⟨p,u,g⟩ := (mem d).mp h
    exact (mem _).mpr ⟨turn_pos h2 p u i l.le,Nat.mod_lt _ mp,turn_closed h2 p u g l.le⟩
  have inverse (d i : ℕ) (h : d ∈ E) (l : i < n) : T (T d i) (n-i) = d := by
    unfold T
    rw [turn_add,Nat.add_sub_of_le l.le,turn_cycle h2 ((mem d).mp h).2.1]
  have compare {d e i j : ℕ} (h : d ∈ R) (g : e ∈ E) (l : j < n)
      (eq : T d i = T e j) : d ≤ e := by
    have le := (mem_filter.mp h).2 (i+(n-j))
    change d ≤ T d (i+(n-j)) at le
    have same : T (T d i) (n-j) = T d (i+(n-j)) := turn_add n d i (n-j)
    rwa [← same,eq,inverse e j g l] at le
  rw [ra,all]
  apply Eq.trans (show R.card * n = (R ×ˢ range n).card by rw [card_product,card_range])
  refine card_bij (fun p _ => T p.1 p.2) ?_ ?_ ?_
  · rintro ⟨d,i⟩ h
    obtain ⟨hd,hi⟩ := mem_product.mp h
    exact closed d i (mem_filter.mp hd).1 (mem_range.mp hi)
  · rintro ⟨d,i⟩ h ⟨e,j⟩ g eq
    obtain ⟨hd,hi⟩ := mem_product.mp h
    obtain ⟨he,hj⟩ := mem_product.mp g
    have de := (mem_filter.mp hd).1
    have ee := (mem_filter.mp he).1
    change T d i = T e j at eq
    have same := le_antisymm (compare hd ee (mem_range.mp hj) eq)
      (compare he de (mem_range.mp hi) eq.symm)
    change d = e at same
    subst e
    obtain ⟨p,u,good⟩ := (mem d).mp de
    exact Prod.ext rfl (turn_unique hn p u good (mem_range.mp hi) (mem_range.mp hj) eq)
  · intro d hd
    obtain ⟨i,hi,minimal⟩ := exists_min_image (range n) (T d) (nonempty_range_iff.mpr np.ne')
    have l := mem_range.mp hi
    have te := closed d i hd l
    have rep : T d i ∈ R := by
      refine mem_filter.mpr ⟨te,fun j => ?_⟩
      have same : T (T d i) j = T d (i+j) := turn_add n d i j
      rw [same]
      have low := minimal ((i+j)%n) (mem_range.mpr (Nat.mod_lt _ np))
      exact low.trans_eq (turn_reduce h2 ((mem d).mp hd).2.1 (i+j)).symm
    refine ⟨(T d i,(n-i)%n),mem_product.mpr ⟨rep,mem_range.mpr (Nat.mod_lt _ np)⟩,?_⟩
    exact (turn_reduce h2 ((mem _).mp te).2.1 (n-i)).symm.trans (inverse d i hd l)

