import OMAReductions.R_oeis_a054639_c2_R2
import Mathlib
open OMA.S_oeis_a054639_c2 Filter

namespace QOrder
variable {n : ℕ}

def label (i : Fin n) : ZMod (2*n+1) := ((i.val + 1 : ℕ) : ZMod (2*n+1))

theorem step (i : Fin n) : 2 * label (queneauStep n i) = label i ∨
    2 * label (queneauStep n i) = -label i := by
  unfold label queneauStep
  split
  · right
    rw [eq_neg_iff_add_eq_zero]
    simp only
    have h : 2 * (n - 1 - i.val / 2 + 1) + (i.val + 1) = 2*n+1 := by omega
    exact_mod_cast (show ((2 * (n - 1 - i.val / 2 + 1) + (i.val + 1) : ℕ) : ZMod (2*n+1)) = 0 by
      rw [h, ZMod.natCast_self])
  · left
    simp only
    have h : 2 * (i.val / 2 + 1) = i.val + 1 := by omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (2*n+1)) h

theorem identify (i j : Fin n) (h : label i = label j ∨ label i = -label j) :
    i = j := by
  unfold label at h
  rcases h with h|h
  · have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e
    exact Fin.ext (by omega)
  · rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega

theorem iter (k : ℕ) (i : Fin n) :
    2^k * label ((queneauStep n)^[k] i) = label i ∨
    2^k * label ((queneauStep n)^[k] i) = -label i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    rcases step ((queneauStep n)^[k] i) with h|h
    · rw [h]
      exact ih
    · rw [h, mul_neg]
      rcases ih with h'|h' <;> simp [h']

theorem all_return (hn : 0 < n) (k : ℕ) :
    (∀ i : Fin n, (queneauStep n)^[k] i = i) ↔
    (2 : ZMod (2*n+1))^k = 1 ∨ (2 : ZMod (2*n+1))^k = -1 := by
  constructor
  · intro h
    have hi := iter k (⟨0,hn⟩ : Fin n)
    rw [h] at hi
    simpa [label] using hi
  · intro h i
    have hi := iter k i
    apply identify
    rcases h with h|h
    · simpa [h] using hi
    · rcases hi with hi|hi
      · right
        simpa [h, neg_eq_iff_eq_neg] using hi
      · left
        simpa [h] using hi

theorem two_unit (n : ℕ) : IsUnit (2 : ZMod (2*n+1)) := by
  have hc : Nat.Coprime 2 (2*n+1) := Nat.coprime_two_left.mpr ⟨n, by omega⟩
  simpa using (ZMod.isUnit_iff_coprime 2 (2*n+1)).mpr hc

theorem no_early (hn : IsQueneau n) {a b : ℕ} (hab : a < b) (hb : b < n) :
    ¬ ((2 : ZMod (2*n+1))^b = 2^a ∨ (2 : ZMod (2*n+1))^b = -(2^a)) := by
  intro h
  have ret := (all_return hn.1 (b-a)).mpr (by
    have e : (2 : ZMod (2*n+1)) ^ b = 2^a * 2^(b-a) := by
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rw [e] at h
    rcases h with h|h
    · left
      apply ((two_unit n).pow a).mul_right_inj.mp
      rw [h,mul_one]
    · right
      apply ((two_unit n).pow a).mul_right_inj.mp
      rw [h,mul_neg_one])
  obtain ⟨i,hi⟩ := hn.2.1 (b-a) (by omega) (by omega)
  exact hi (ret i)

theorem prime_of_q (hn : IsQueneau n) : (2*n+1).Prime := by
  have hpos := hn.1
  let x := (two_unit n).unit
  let f : Fin n × Bool → (ZMod (2*n+1))ˣ :=
    fun t => if t.2 then x ^ t.1.val else -(x ^ t.1.val)
  have hne : ∀ i j : Fin n, i.val < j.val → ∀ a b : Bool, f (i,a) ≠ f (j,b) := by
    intro i j hij a b hab
    have hh := congrArg (Units.val : (ZMod (2*n+1))ˣ → ZMod (2*n+1)) hab
    apply no_early hn hij j.isLt
    cases a <;> cases b <;> simp [f,x] at hh <;> grind
  have hneg : (1 : ZMod (2*n+1)) ≠ -1 := by
    intro e
    rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two] at e
    have ez : ((2 : ℕ) : ZMod (2*n+1)) = 0 := by simpa using e
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp ez)
    omega
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases lt_trichotomy i.val j.val with hlt|heq|hgt
    · exact (hne i j hlt a b h).elim
    · have : i = j := Fin.ext heq
      subst j
      have hh := congrArg (Units.val : (ZMod (2*n+1))ˣ → ZMod (2*n+1)) h
      have hx : (2 : ZMod (2*n+1))^i.val ≠ -(2^i.val) := by
        intro e
        apply hneg
        apply ((two_unit n).pow i.val).mul_right_inj.mp
        rw [mul_one,mul_neg_one]
        exact e
      cases a <;> cases b <;> simp [f,x] at hh ⊢ <;> grind
    · exact (hne j i hgt b a h.symm).elim
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ZMod.card_units_eq_totient] at bound
  apply (Nat.totient_eq_iff_prime (by omega : 0 < 2*n+1)).mp
  have := Nat.totient_lt (2*n+1) (by omega)
  omega

theorem q_iff : IsQueneau n ↔ (2*n+1).Prime ∧ orderOf (4 : ZMod (2*n+1)) = n := by
  by_cases hp : (2*n+1).Prime
  · have : Fact (2*n+1).Prime := ⟨hp⟩
    have hn : 0 < n := by have := hp.two_le; omega
    have hs (k : ℕ) : (4 : ZMod (2*n+1))^k = 1 ↔
        ∀ i : Fin n, (queneauStep n)^[k] i = i := by
      rw [all_return hn, show (4 : ZMod (2*n+1)) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm 2 k,
        pow_mul]
      simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg
        (a := (2 : ZMod (2*n+1))^k) (b := 1))
    rw [and_iff_right hp, orderOf_eq_iff hn]
    simp only [ne_eq, hs, not_forall]
    unfold IsQueneau
    change (0 < n ∧ (∀ k : ℕ, 0 < k → k < n → ∃ i : Fin n, (queneauStep n)^[k] i ≠ i) ∧
      (∀ i : Fin n, (queneauStep n)^[n] i = i)) ↔ _
    exact ⟨fun h => ⟨h.2.2,fun k hk hk0 => h.2.1 k hk0 hk⟩,
      fun h => ⟨hn,fun k hk0 hk => h.2 k hk hk0,h.1⟩⟩
  · exact iff_of_false (fun h => hp (prime_of_q h)) (fun h => hp h.1)

end QOrder

theorem OMA.solution : OMA.R_oeis_a054639_c2_R2.H1 := fun _ => QOrder.q_iff

