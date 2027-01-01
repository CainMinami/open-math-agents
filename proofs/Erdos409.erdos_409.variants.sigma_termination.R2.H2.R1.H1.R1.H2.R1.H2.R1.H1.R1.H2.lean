import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The distance between successive occurrences of 529.
Each state tracks possible residues of c*p+1. A prime congruent to 1 modulo
12 is nonzero modulo all five test primes. Filtering its possible residues
and mapping through s*(p+1) gives a safe overestimate of the next state.
A suffix of 24 interior letters already rules out a final 529. For lengths
22 and 23 we also use the initial 529. -/
-- Credit: @sashaMSU. The three-letter reduction is by @SeokhunEom.

namespace ThreeLetters
private abbrev Letter := ℕ × ℕ
private def alphabet : List Letter := [(25,31),(121,133),(289,307)]
private def mods : List ℕ := [5,7,11,17,23]
private abbrev State := ℕ → List ℕ
private def nextState (v : State) (a : Letter) : State := fun q =>
  ((List.range q).filter fun r => r != 0 && (v q).contains ((a.1*r+1)%q)).map
    fun r => (a.2*(r+1))%q


private def stop (v : State) : Bool := mods.any fun q => (v q).isEmpty
private def first := nextState List.range (529,553)
private def scan (v : State) : ℕ → Bool
  | 0 => stop (nextState v (529,553))
  | k+1 => alphabet.all fun z => stop (nextState v z) || scan (nextState v z) k

private theorem short : scan first 0 = true := by decide +kernel
private theorem medium : scan first 22 = true ∧ scan first 23 = true := by decide +kernel
private theorem long : scan List.range 24 = true := by decide +kernel

private def Fits (v : State) (n : ℕ) := ∀ q ∈ mods, n%q ∈ v q

private lemma advance {v : State} {a : Letter} {p : ℕ} (h : Fits v (a.1*p+1))
    (hp : p.Prime) (hr : p%12 = 1) : Fits (nextState v a) (a.2*(p+1)) := by
  intro q hq
  have info : q.Prime ∧ q%12 ≠ 1 := by
    revert hq q
    decide
  have hn : p%q ≠ 0 := by
    intro hz
    have eq := (Nat.prime_dvd_prime_iff_eq info.1 hp).mp (Nat.dvd_of_mod_eq_zero hz)
    exact info.2 (eq ▸ hr)
  apply List.mem_map.mpr
  refine ⟨p%q,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt p info.1.pos),?_⟩,?_⟩
  · have hh := h q hq
    simpa [hn,Nat.add_mod,Nat.mul_mod] using hh
  · simp [Nat.add_mod,Nat.mul_mod]

private lemma nonempty {v : State} {n : ℕ} (h : Fits v n) :
    stop v = false := by
  simp only [stop,List.any_eq_false]
  intro q hq
  exact Bool.eq_false_iff.mp (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (h q hq)))


private lemma initial (n : ℕ) : Fits List.range n := by
  intro q hq
  have pos : 0 < q := by revert hq q; decide
  exact List.mem_range.mpr (Nat.mod_lt n pos)

private lemma impossible {d : ℕ} (c s p : ℕ → ℕ)
    (hd : c d = 529)
    (hp : ∀ i ≤ d, (p i).Prime ∧ p i%12 = 1)
    (ha : ∀ i, 0 < i → i < d → (c i,s i) ∈ alphabet)
    (hs : ∀ i, i < d → c (i+1)*p (i+1)+1 = s i*(p i+1))
    (i k : ℕ) (hi : 0 < i) (he : i+k = d)
    (v : State) (hv : Fits v (c i*p i+1)) (h : scan v k = true) : False := by
  induction k generalizing i v with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    rw [hd] at hv
    have ht := advance (a := (529,553)) hv (hp d le_rfl).1 (hp d le_rfl).2
    rw [scan,nonempty ht] at h
    contradiction
  | succ k ih =>
    rw [scan] at h
    have g := List.all_eq_true.mp h (c i,s i) (ha i hi (by omega))
    have ht := advance (a := (c i,s i)) hv (hp i (by omega)).1 (hp i (by omega)).2
    rw [nonempty ht,Bool.false_or] at g
    change Fits _ (s i*(p i+1)) at ht
    rw [← hs i (by omega)] at ht
    exact ih (i+1) (by omega) (by omega) _ ht g

theorem solve : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d c s p hd hc hs he hp ha hr
  have hm (i : ℕ) (hi : 0 < i) (hi' : i < d) : (c i,s i) ∈ alphabet := by
    simpa [alphabet] using ha i hi hi'
  have hf : Fits first (c 1*p 1+1) := by
    rw [hr 0 hd,hs]
    exact advance (a := (529,553)) (initial _) (hp 0 (by omega)).1 (hp 0 (by omega)).2
  have no := impossible c s p he hp hm hr
  constructor
  · by_contra h
    exact no 1 0 (by decide) (by omega) first hf short
  · by_contra h
    by_cases h₁ : d = 23
    · exact no 1 22 (by decide) (by omega) first hf medium.1
    by_cases h₂ : d = 24
    · exact no 1 23 (by decide) (by omega) first hf medium.2
    exact no (d-24) 24 (by omega) (by omega) _ (initial _) long

end ThreeLetters

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  ThreeLetters.solve
