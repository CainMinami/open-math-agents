import OMAReductions.R_oeis_a335654_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a335654.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a335654.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @qwe75983 with OpenAI Codex
-- Write m = 6n. Divide the even legs by two and sieve their squares
-- among the divisors of 3n. The two required triples never coexist.

namespace OMA.DivisorPairs2400

private def candidates (n : ℕ) : List ℕ :=
  ((List.range' 1 n).filter fun d => n % d == 0).flatMap fun d => [d,3*d]

private lemma covers {n d : ℕ} (hn : 0 < n) (hd : d ∣ 3*n) :
    d ∈ candidates n := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
  refine List.mem_flatMap.mpr ⟨v, List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
  · have := Nat.pos_of_dvd_of_pos hv hn
    have := Nat.le_of_dvd hn hv
    rw [List.mem_range']
    exact ⟨v-1, by omega, by omega⟩
  · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hv)
  · rcases (Nat.dvd_prime Nat.prime_three).mp hu with rfl | rfl <;> simp

private def supports (ds : List ℕ) (a : ℕ) : Bool :=
  let sq := ds.map (fun i => (2*i)^2)
  ds.any fun d => (d % 2 == 1) && sq.any fun x =>
    let t := a^2 + x
    x + t < d^2 && sq.contains (d^2-t)

private lemma hit {n x y d a : ℕ} (hn : 0 < n) (hd : d ∣ 6*n) (ho : d%2 = 1)
    (hx : 2 ∣ x) (hy : 2 ∣ y) (dx : x ∣ 6*n) (dy : y ∣ 6*n)
    (lt : x < y) (he : d^2 = a^2 + x^2 + y^2) :
    supports (candidates n) a = true := by
  have h6 : 6*n = 2*(3*n) := by omega
  rw [h6] at hd dx dy
  have cp : Nat.Coprime d 2 := by
    apply Nat.Coprime.symm
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have sq {i : ℕ} (hi : 2 ∣ i) (di : i ∣ 2*(3*n)) :
      i^2 ∈ (candidates n).map (fun r => (2*r)^2) := by
    obtain ⟨r,rfl⟩ := hi
    exact List.mem_map.mpr ⟨r,covers hn ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp di),rfl⟩
  have ls : x^2 < y^2 := Nat.pow_lt_pow_left lt (by decide)
  unfold supports
  refine List.any_eq_true.mpr ⟨d,covers hn (cp.dvd_of_dvd_mul_left hd),?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.any_eq_true,
    List.contains_iff_mem]
  exact ⟨ho, x^2, sq hx dx, by omega, by rw [show d^2 - (a^2 + x^2) = y^2 by omega]; exact sq hy dy⟩

private def check (n : ℕ) : Bool :=
  let ds := candidates n
  n % 3 == 0 || !(supports ds 1 && supports ds 3)

private def run (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => check (n+k) && run n k

private lemma sound {n k i : ℕ} (hr : run n k = true) (lo : n ≤ i) (hi : i < n+k) :
    check i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [run,Bool.and_eq_true] at hr
    by_cases h : i = n+k
    · exact h.symm ▸ hr.1
    · exact ih hr.2 (by omega)

private lemma checked {n : ℕ} (lo : 200 < n) (hi : n ≤ 400) : check n = true := by
  by_cases h0 : n ≤ 220
  · exact sound (n := 201) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h1 : n ≤ 240
  · exact sound (n := 221) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h2 : n ≤ 260
  · exact sound (n := 241) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h3 : n ≤ 280
  · exact sound (n := 261) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h4 : n ≤ 300
  · exact sound (n := 281) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h5 : n ≤ 320
  · exact sound (n := 301) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h6 : n ≤ 340
  · exact sound (n := 321) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h7 : n ≤ 360
  · exact sound (n := 341) (k := 20) (by decide +kernel) (by omega) (by omega)
  by_cases h8 : n ≤ 380
  · exact sound (n := 361) (k := 20) (by decide +kernel) (by omega) (by omega)
  exact sound (n := 381) (k := 20) (by decide +kernel) (by omega) (by omega)

private lemma disjoint {m w z u v x y : ℕ} (lo : 1200 < m) (hi : m ≤ 2400)
    (h3 : 3 ∣ m) (h9 : ¬ 9 ∣ m)
    (dw : w ∣ m) (ow : w % 8 = 5 ∨ w % 8 = 7)
    (uv : u < v) (eu : 2 ∣ u) (ev : 2 ∣ v) (du : u ∣ m) (dv : v ∣ m)
    (wa : w^2 = 3^2 + u^2 + v^2)
    (dz : z ∣ m) (oz : z % 8 = 1 ∨ z % 8 = 3)
    (xy : x < y) (ex : 2 ∣ x) (ey : 2 ∣ y) (dx : x ∣ m) (dy : y ∣ m)
    (za : z^2 = 1^2 + x^2 + y^2) : False := by
  have h2 := Nat.dvd_trans eu du
  obtain ⟨n,rfl⟩ := (show 6 ∣ m by omega)
  have hw := hit (by omega) dw (by omega) eu ev du dv uv wa
  have hz := hit (by omega) dz (by omega) ex ey dx dy xy za
  have ok := checked (n := n) (by omega) (by omega)
  simp only [check, hw, hz, Bool.and_true, Bool.not_true, Bool.or_false, beq_iff_eq] at ok
  omega

end OMA.DivisorPairs2400

theorem OMA.solution : OMA.R_oeis_a335654_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m w z p q lo hi _ h3 h9 dw _ ow _ _ _ _ hw dz hz _ _ _ _ ht
  obtain ⟨u, v, _, uv, eu, ev, du, dv, wa⟩ := hw
  obtain ⟨x, y, _, xy, ex, ey, dx, dy, za⟩ := ht
  have oz := hz z 1 (by decide) (pow_one z).symm
  exact (OMA.DivisorPairs2400.disjoint lo hi h3 h9 dw ow uv eu ev du dv wa
    dz oz xy ex ey dx dy za).elim
