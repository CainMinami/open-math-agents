import OMAReductions.R_oeis_a256558_c2_R2
import Mathlib

open Finset

private theorem count_one (D L z : ℕ) (hz : z < D) :
    (L + (D-1-z))/D = ((range L).filter fun x => x%D = z).card := by
  let b := (L + (D-1-z))/D
  have ok (i : ℕ) : i < b ↔ z+D*i < L := by
    unfold b
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul, mul_comm i]
    omega
  change b = _
  calc
    _ = (range b).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun i _ => z+D*i)
      · intro i hi
        refine mem_filter.mpr ⟨mem_range.mpr ((ok i).mp (mem_range.mp hi)),?_⟩
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
      · intro i _ j _ eq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) (Nat.add_left_cancel eq)
      · intro x hx
        obtain ⟨lt,rem⟩ := mem_filter.mp hx
        have eq : z + D*(x/D) = x := rem ▸ Nat.mod_add_div x D
        exact ⟨x/D,mem_range.mpr ((ok _).mpr (by rw [eq];exact mem_range.mp lt)),eq⟩

private theorem count_residues (D L : ℕ) (hD : 0 < D) (R : ℕ → Prop) [DecidablePred R]
    (period : ∀ x, R x ↔ R (x%D)) :
    (∑ z ∈ (range D).filter R, (L + (D-1-z))/D) = ((range L).filter R).card := by
  calc
    _ = ∑ z ∈ (range D).filter R, ∑ x ∈ range L, if x%D=z then 1 else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [count_one _ _ _ (mem_range.mp (mem_filter.mp hz).1),← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      have rc : ((range L).filter R).card = ∑ x ∈ range L, if R x then 1 else 0 := by
        rw [← sum_filter]
        simp
      rw [rc]
      apply sum_congr rfl
      intro x _
      simp only [sum_ite_eq,mem_filter,mem_range,Nat.mod_lt x hD,true_and,← period x]

private theorem top_cut (s : Finset ℕ) (x M : ℕ) :
    x+max 8 (4*(s.sup id)^2) ≤ M ↔
      x+8 ≤ M ∧ ∀ q ∈ s, x+4*q^2 ≤ M := by
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    intro q hq
    have le : q ≤ s.sup id := le_sup (f:=id) hq
    have hq' : 4*q^2 ≤ 4*(s.sup id)^2 := by gcongr
    omega
  · rintro ⟨h,hq⟩
    by_cases ne : s.Nonempty
    · obtain ⟨q,hmem,heq⟩ := exists_mem_eq_sup s ne id
      rw [heq]
      specialize hq q hmem
      simp only [id_eq]
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simpa using h

theorem OMA.solution : OMA.R_oeis_a256558_c2_R2.H3 := by
  intro n
  let M := 4*n+3
  let F := fun x : ℕ => (x+1)*(x+2)
  let P := (range (n.sqrt+1)).filter Nat.Prime
  let D := fun s : Finset ℕ => 4 * ∏ q ∈ s, q
  let cost := fun s : Finset ℕ => max 8 (4*(s.sup id)^2)
  let L := fun s => (Nat.sqrt (4*(M-cost s)+1)-1)/2
  let R := fun (s : Finset ℕ) (z : ℕ) => ∀ q ∈ s, (F z/4)%q = n%q
  let val := fun s : Finset ℕ =>
    ∑ z ∈ (range (D s)).filter (R s), ((L s + (D s-1-z))/(D s) : ℕ)
  let A := (range M).filter fun x => F x+8 ≤ M
  let B := fun (x q : ℕ) => F x+4*q^2 ≤ M ∧ (F x/4)%q = n%q
  change ∀ s ∈ P.powerset, val s = (A.filter fun x => ∀ q ∈ s, B x q).card
  intro s hs
  have hD : 0 < D s := by
    refine mul_pos (by decide) (prod_pos ?_)
    intro q hq
    exact (mem_filter.mp (mem_powerset.mp hs hq)).2.pos
  have same (x q : ℕ) (hq : q ∈ s) : (F (x%D s)/4)%q = (F x/4)%q := by
    have dv : 4*q ∣ D s := mul_dvd_mul_left _ (dvd_prod_of_mem id hq)
    have mod : x%D s ≡ x [MOD 4*q] := Nat.mod_mod_of_dvd x dv
    have mul : F (x%D s) % (4*q) = F x % (4*q) := (mod.add_right 1).mul (mod.add_right 2)
    simpa only [Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v/4) mul
  have period (x : ℕ) : R s x ↔ R s (x%D s) := by
    dsimp only [R]
    exact forall_congr' fun q => forall_congr' fun hq => by rw [same x q hq]
  have cap (x : ℕ) : x < L s ↔ F x + cost s ≤ M := by
    have eq : (2*x+3)^2 = 4*F x+1 := by dsimp [F]; ring
    have bound : x < L s ↔ 2*x+3 ≤ Nat.sqrt (4*(M-cost s)+1) := by
      dsimp [L]
      omega
    rw [bound,Nat.le_sqrt,← pow_two,eq]
    have pos : 0 < F x := by dsimp [F]; positivity
    omega
  refine (count_residues _ (L s) hD (R s) period).trans (congrArg card ?_)
  ext x
  have top : F x + cost s ≤ M ↔ _ := top_cut s (F x) M
  simp only [A,mem_filter,mem_range,cap,top,R,B]
  constructor
  · rintro ⟨⟨lo,cut⟩,test⟩
    have le : x ≤ F x := by dsimp [F]; nlinarith
    exact ⟨⟨by omega,lo⟩,fun q hq => ⟨cut q hq,test q hq⟩⟩
  · rintro ⟨⟨_,lo⟩,test⟩
    exact ⟨⟨lo,fun q hq => (test q hq).1⟩,fun q hq => (test q hq).2⟩
