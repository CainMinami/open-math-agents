import OMAStatements.S_oeis_a117581_c2
import Mathlib

/-!
# Reduction oeis-a117581-c2.R1

The thirteen stated values collapse to four single-index claims, one per distinct value.

Smoothness is monotone in the bound, so the set behind `a k` grows with `k`. Inside a block of equal
values only the LAST index needs a maximality argument: if `a 26 = V` then the set at `p = 101` is
bounded with maximum `V`, every smaller set (`22 ≤ k ≤ 26`) sits inside it, and `V` itself lies in
each of them because `V` and `V - 1` are already `79`-smooth (checked here from explicit
factorizations). The same holds for the block `27..32` with `V` and `V - 1` both `103`-smooth.

Leaves (each a single Størmer-type maximality computation, for one prime bound):
* `H1`: `a 21 = 2286831727304145` (`p = 73`),
* `H2`: `a 26 = 9591468737351909376` (`p = 101`),
* `H3`: `a 32 = 19316158377073923834001` (`p = 131`),
* `H4`: `a 33 = 124225935845233319439174` (`p = 137`).
-/

namespace OMA.R_oeis_a117581_c2_R1

open OMA.S_oeis_a117581_c2

def H1 : Prop := a 21 = 2286831727304145

def H2 : Prop := a 26 = 9591468737351909376

def H3 : Prop := a 32 = 19316158377073923834001

def H4 : Prop := a 33 = 124225935845233319439174

theorem smooth_mono {p P m : ℕ} (h : Smooth p m) (hp : p ≤ P) : Smooth P m :=
  fun q hq hd => (h q hq hd).trans hp

theorem smooth_one (p : ℕ) : Smooth p 1 := fun _ hq hd => absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one

theorem smooth_mul {p a b : ℕ} (ha : Smooth p a) (hb : Smooth p b) : Smooth p (a * b) := by
  intro q hq hd
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · exact ha q hq h
  · exact hb q hq h

theorem smooth_prime_pow {p q e : ℕ} (hq : q.Prime) (hqp : q ≤ p) : Smooth p (q ^ e) := by
  intro r hr hd
  have := (Nat.prime_dvd_prime_iff_eq hr hq).1 (hr.dvd_of_dvd_pow hd)
  omega

theorem smooth_prod {p : ℕ} (l : List (ℕ × ℕ)) (h : ∀ x ∈ l, x.1.Prime ∧ x.1 ≤ p) :
    Smooth p (l.map fun x => x.1 ^ x.2).prod := by
  induction l with
  | nil => exact smooth_one p
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons]
    have hx := h x List.mem_cons_self
    exact smooth_mul (smooth_prime_pow hx.1 hx.2) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem s22a : Smooth 79 9591468737351909376 := by
  have := smooth_prod (p := 79)
    [(2, 21), (3, 1), (17, 3), (37, 1), (41, 1), (43, 1), (67, 1), (71, 1)] (by norm_num)
  norm_num at this
  exact this

theorem s22b : Smooth 79 (9591468737351909376 - 1) := by
  have := smooth_prod (p := 79)
    [(5, 5), (11, 1), (19, 1), (23, 2), (29, 1), (59, 4), (79, 1)] (by norm_num)
  norm_num at this ⊢
  exact this

theorem s27a : Smooth 103 19316158377073923834001 := by
  have := smooth_prod (p := 103) [(13, 2), (31, 2), (37, 2), (43, 4), (71, 4)] (by norm_num)
  norm_num at this
  exact this

theorem s27b : Smooth 103 (19316158377073923834001 - 1) := by
  have := smooth_prod (p := 103)
    [(2, 4), (3, 6), (5, 3), (7, 1), (23, 2), (29, 1), (47, 1), (59, 1), (61, 1), (73, 1),
      (97, 1), (103, 1)] (by norm_num)
  norm_num at this ⊢
  exact this

theorem nth_prime_21 : Nat.nth Nat.Prime 21 = 79 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 79) (by norm_num)
  rwa [show Nat.count Nat.Prime 79 = 21 by decide] at h

set_option maxRecDepth 20000 in
theorem nth_prime_26 :Nat.nth Nat.Prime 26 = 103 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 103) (by norm_num)
  rwa [show Nat.count Nat.Prime 103 = 26 by decide] at h

theorem nth_mono {i j : ℕ} (h : i ≤ j) : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime h

/-- If the set for the larger bound `P` has supremum `V`, and `V`, `V - 1` are `p`-smooth with
`p ≤ P`, then the set for `p` has the same supremum. -/
theorem transfer {p P V : ℕ} (hpP : p ≤ P)
    (hV : sSup {m : ℕ | 2 ≤ m ∧ Smooth P m ∧ Smooth P (m - 1)} = V) (hV2 : 2 ≤ V)
    (h1 : Smooth p V) (h2 : Smooth p (V - 1)) :
    sSup {m : ℕ | 2 ≤ m ∧ Smooth p m ∧ Smooth p (m - 1)} = V := by
  have hsub : {m : ℕ | 2 ≤ m ∧ Smooth p m ∧ Smooth p (m - 1)} ⊆
      {m : ℕ | 2 ≤ m ∧ Smooth P m ∧ Smooth P (m - 1)} :=
    fun m ⟨h0, h1, h2⟩ => ⟨h0, smooth_mono h1 hpP, smooth_mono h2 hpP⟩
  have hbdd : BddAbove {m : ℕ | 2 ≤ m ∧ Smooth P m ∧ Smooth P (m - 1)} := by
    by_contra h
    rw [Nat.sSup_of_not_bddAbove h] at hV
    omega
  apply IsGreatest.csSup_eq
  refine ⟨⟨hV2, h1, h2⟩, fun m hm => ?_⟩
  rw [← hV]
  exact le_csSup hbdd (hsub hm)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a117581_c2.main := by
  intro h1 h2 h3 h4
  refine ⟨h1, fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_, h4⟩
  · have hp : 79 ≤ Nat.nth Nat.Prime (k - 1) := nth_prime_21 ▸ nth_mono (by omega)
    unfold H2 a at h2
    unfold a
    exact transfer (nth_mono (by omega : k - 1 ≤ 26 - 1)) h2 (by norm_num)
      (smooth_mono s22a hp) (smooth_mono s22b hp)
  · have hp : 103 ≤ Nat.nth Nat.Prime (k - 1) := nth_prime_26 ▸ nth_mono (by omega)
    unfold H3 a at h3
    unfold a
    exact transfer (nth_mono (by omega : k - 1 ≤ 32 - 1)) h3 (by norm_num)
      (smooth_mono s27a hp) (smooth_mono s27b hp)

end OMA.R_oeis_a117581_c2_R1
