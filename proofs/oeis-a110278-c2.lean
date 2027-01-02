import OMAStatements.S_oeis_a110278_c2
import Mathlib

namespace PfA110278
open OMA.S_oeis_a110278_c2

lemma sub_eq (n : ℕ) : ∀ (L : List ℕ) (r : ℕ), L.sum ≤ r → r - L.sum < n →
    subtractAll r (L ++ [n]) = r - L.sum := by
  intro L
  induction L with
  | nil => intro r _ h; simp at h; simp [subtractAll, h]
  | cons d L ih =>
    intro r h1 h2
    rw [List.sum_cons] at h1 h2 ⊢
    rw [List.cons_append, subtractAll, if_neg (by omega), ih (r-d) (by omega) (by omega)]
    omega

lemma list_eq (n : ℕ) (hn : 1 ≤ n) :
    divisorList n = (List.range n).filter (fun d => 0 < d ∧ d ∣ n) ++ [n] := by
  unfold divisorList
  rw [List.range_succ, List.filter_append]
  congr 1
  simp; omega

lemma sum_eq (n : ℕ) : ((List.range n).filter (fun d => 0 < d ∧ d ∣ n)).sum = ∑ d ∈ n.properDivisors, d := by
  have hnd : ((List.range n).filter (fun d => 0 < d ∧ d ∣ n)).Nodup := List.nodup_range.filter _
  have : n.properDivisors = ((List.range n).filter (fun d => 0 < d ∧ d ∣ n)).toFinset := by
    ext d
    simp only [Nat.mem_properDivisors, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, Nat.pos_of_dvd_of_pos h1 (by omega), h1⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h2, h1⟩
  rw [this, List.sum_toFinset _ hnd]; simp

lemma D_eq (n : ℕ) (hn : 1 ≤ n) (h : ∑ d ∈ n.divisors, d ≤ 2 * n) (h1 : n ≠ 1) :
    D n + ∑ d ∈ n.divisors, d = 2 * n := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h ⊢
  have hpos : 1 ≤ ∑ d ∈ n.properDivisors, d := by
    have := Finset.single_le_sum (f := fun d : ℕ => d) (fun i _ => Nat.zero_le i)
      (Nat.one_mem_properDivisors_iff_one_lt.2 (show 1 < n by omega))
    exact this
  unfold D
  rw [list_eq n hn, sub_eq n _ n (by rw [sum_eq]; omega) (by rw [sum_eq]; omega), sum_eq]
  omega

lemma D_prime (p : ℕ) (hp : p.Prime) : D p = p - 1 := by
  have h : ∑ d ∈ p.divisors, d = 1 + p := by
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
  have h1 := hp.two_le
  have := D_eq p (by omega) (by omega) (by omega)
  omega

lemma D_two (m : ℕ) (hm : 1 ≤ m) : D (2^m) = 1 := by
  have h : ∑ d ∈ (2^m).divisors, d = 2^(m+1) - 1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq (by norm_num)]
    simp
  have h1 : 2 ≤ 2^m := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
  have h2 : 2^(m+1) = 2*2^m := by ring
  have := D_eq (2^m) (by omega) (by omega) (by omega)
  omega

lemma fermat (k : ℕ) (hk : 1 ≤ k) (hp : (2 ^ 2 ^ k + 1).Prime) : IsTerm (2 ^ 2 ^ k) := by
  refine ⟨Nat.one_le_two_pow, ?_, ?_⟩
  · rw [D_two _ Nat.one_le_two_pow]; exact ⟨1, rfl⟩
  · rw [D_prime _ hp, Nat.add_sub_cancel]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    exact ⟨2^2^j, by rw [← pow_add]; congr 1; ring⟩

instance (n : ℕ) : Decidable (IsTerm n) :=
  inferInstanceAs (Decidable (1 ≤ n ∧ IsSquare (D n) ∧ IsSquare (D (n + 1))))

lemma small : ∀ n : ℕ, n < 301 → (IsTerm n ↔ n ∈ ({1, 4, 5, 16, 37, 256} : Finset ℕ)) := by
  decide +kernel

end PfA110278

theorem OMA.solution : type_of% @OMA.S_oeis_a110278_c2.main := by
  refine ⟨⟨?_, PfA110278.D_prime, PfA110278.D_two⟩, ⟨?_, ?_⟩, ⟨?_, PfA110278.fermat⟩, ?_,
    fun n hn => PfA110278.small n (by omega)⟩
  · intro n hn h
    exact PfA110278.D_eq n (by omega) h (by omega)
  · intro n hp
    unfold OMA.S_oeis_a110278_c2.IsTerm
    rw [PfA110278.D_prime n hp]
    exact ⟨fun h => h.2, fun h => ⟨hp.one_lt.le, h⟩⟩
  · intro n hp
    unfold OMA.S_oeis_a110278_c2.IsTerm
    rw [PfA110278.D_prime _ hp, Nat.add_sub_cancel]
    have := hp.two_le
    exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨by omega, h.2, h.1⟩⟩
  · intro m hm
    unfold OMA.S_oeis_a110278_c2.IsTerm
    rw [PfA110278.D_two m hm]
    exact ⟨fun h => h.2.2, fun h => ⟨Nat.one_le_two_pow, ⟨1, rfl⟩, h⟩⟩
  · intro h
    have h1 := h.diff (Set.finite_singleton 0)
    refine (h1.image (f := fun k => 2^2^k) ?_).mono ?_
    · intro a _ b _ hab
      exact Nat.pow_right_injective le_rfl (Nat.pow_right_injective le_rfl hab)
    · rintro _ ⟨k, ⟨hk, hk0⟩, rfl⟩
      exact PfA110278.fermat k (Nat.one_le_iff_ne_zero.2 hk0) hk
