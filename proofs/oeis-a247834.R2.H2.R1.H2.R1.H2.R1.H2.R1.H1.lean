import OMAReductions.R_oeis_a247834_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a247834.R2.H2.R1.H2.R1.H2.R1.H1
-- by @zebramaster: https://github.com/lefttosolve2/open-math-agents/commit/a75757d0be462f28a37d2a083ead11bb82b74e12
-- Parts of this file are adapted from its later version
-- by @BAIPIAOKER: https://github.com/lefttosolve2/open-math-agents/commit/736131b2a38631b297aaa6d2072b201639390faa

/-!
# Four primes in short intervals between square roots of cubes

Adapted from the merged proof of oeis-a247834.R2.H2.R1.H2.R1.H2.R1.H1 (same argument for 601..1200); the sieve bound is raised from 204 to 343 and the certificate
covers 1201..2400.

For every odd integer n from 1201 through 2400, we certify at least four primes
strictly above sqrt(n^3) and at most sqrt((n+2)^3). Neither endpoint index
needs to be prime. The two-prime assertion for consecutive primes follows
by monotonicity.

Related computations for the distinct question of empty unit intervals
appear in OEIS A144140 and Chamberland and Straub, Weakening the Legendre
Conjecture, Example 4.1. The proof here uses no external prime data.
-/

namespace CubeWindows

/-- A number below 344 squared passes this sieve precisely when it is
prime and larger than 343. Only the forward direction is needed.  `L` is 343!
as a decimal literal (so that the kernel does not recompute it). -/
def L : ℕ := 204041444647727894832322663397251900658245332324390400529489242223120675094188773114043975799743992919578121862904221538707624613539651617735241304823433436143266461705767566584680005983534555108566627714057772167106506278461879916565954729928846028000454704474107577615388226190068321524291467011878325877132356129908197680574487841393438405895672964096092783542137458755938126723479967598884044727550474402522264572563730271549684118667663915926753884781245932247800208523136927533775595342210049945491110284451604187735397616527464845239386084578367781811330601019717014971878449223769083849020700195533187250240612211539806462750071193600000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem all_check : (List.range 342).all (fun i => L % (i + 2) == 0) = true := by
  decide +kernel

theorem dvd_L {d : ℕ} (h2 : 2 ≤ d) (h3 : d ≤ 343) : d ∣ L := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hmem : d - 2 ∈ List.range 342 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp all_check (d - 2) hmem
  have e : d - 2 + 2 = d := by omega
  rw [e] at h
  exact beq_iff_eq.mp h

def hit (n : ℕ) : Bool :=
  decide (343 < n ∧ n < 344 ^ 2 ∧ Nat.gcd n L = 1)

theorem prime_of_hit {n : ℕ} (h : hit n = true) : n.Prime := by
  simp only [hit, decide_eq_true_eq] at h
  obtain ⟨lo, hi, hg⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hdn hdvd
  have hs : n.sqrt < 344 := Nat.sqrt_lt.mpr hi
  have hdb : d ≤ 343 := by omega
  have hL : d ∣ L := dvd_L hd hdb
  have h1 := Nat.dvd_gcd hdvd hL
  rw [hg, Nat.dvd_one] at h1
  omega

/-- Count the survivors in (a, a+w]. -/
def score (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => score a w + (hit (a + w + 1)).toNat

theorem score_le (a w : ℕ) :
    a.primeCounting + score a w ≤ (a + w).primeCounting := by
  induction w with
  | zero => simp [score]
  | succ w ih =>
    rw [score, ← Nat.add_assoc, Nat.add_succ]
    by_cases h : hit (a + w + 1) = true
    · rw [h, Bool.toNat_true]
      have hp := prime_of_hit h
      have hs : (a + w + 1).primeCounting = (a + w).primeCounting + 1 :=
        Nat.count_succ_eq_succ_count_iff.mpr hp
      exact (Nat.add_le_add_right ih 1).trans_eq hs.symm
    · simp only [Bool.not_eq_true] at h
      rw [h, Bool.toNat_false, Nat.add_zero]
      exact ih.trans (Nat.monotone_primeCounting (Nat.le_succ _))

def tally (n : ℕ) : ℕ :=
  let a := (n ^ 3).sqrt
  score a (((n + 2) ^ 3).sqrt - a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate : ∀ i : Fin 600, 4 ≤ tally (1201 + 2 * i.val) := by
  decide +kernel

theorem four {n : ℕ} (lo : 1200 < n) (hi : n ≤ 2400) (hodd : Odd n) :
    (n ^ 3).sqrt.primeCounting + 4 ≤ ((n + 2) ^ 3).sqrt.primeCounting := by
  obtain ⟨m, hm⟩ := hodd
  have h := certificate ⟨m - 600, by omega⟩
  change 4 ≤ tally (1201 + 2 * (m - 600)) at h
  rw [show 1201 + 2 * (m - 600) = 2 * m + 1 by omega, ← hm] at h
  have le : (n ^ 3).sqrt ≤ ((n + 2) ^ 3).sqrt :=
    Nat.sqrt_le_sqrt (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.add_le_add_left h _).trans ?_
  refine (score_le (n ^ 3).sqrt (((n + 2) ^ 3).sqrt - (n ^ 3).sqrt)).trans
    (Nat.monotone_primeCounting ?_)
  omega

end CubeWindows

theorem OMA.solution : OMA.R_oeis_a247834_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q lo hi hp hq _ hpq _
  have gap : p + 2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have h := CubeWindows.four lo hi hpodd
  have h' := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (Nat.pow_le_pow_left gap 3))
  omega
