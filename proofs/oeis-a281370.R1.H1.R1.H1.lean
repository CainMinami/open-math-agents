import OMAReductions.R_oeis_a281370_R1_H1_R1

/-!
## Every prime occurs in A280864

N. J. A. Sloane, *Properties of A280864*, Theorem 3.1, steps 3.1.1–3.1.5,
https://oeis.org/A280864/a280864_5.txt (25 April 2017).
The reduction by @justinehler also uses the Type II first-appearance argument.

We sharpen the bound in 3.1.4. While a prime `p` has never occurred as a
factor, the required multiplier `m` gives the legal candidate `m * p`.
Writing the term actually chosen as `m * q`, we have `q ≤ p`, and the
*next* required multiplier divides `q`. Thus every term through the first
multiple of `p` is bounded by `p * p`.
-/

open OMA.S_oeis_a281370

namespace A280864Prime

private def common (l : List ℕ) :=
  Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))

private def required (l : List ℕ) := rad (l.getD 0 1) / common l

private def eligible (l : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ required l ∣ x ∧ x ∉ l ∧ Nat.Coprime (common l) x

private lemma common_dvd (l : List ℕ) : common l ∣ rad (l.getD 0 1) :=
  Nat.gcd_dvd_left _ _

private lemma required_dvd (l : List ℕ) : required l ∣ rad (l.getD 0 1) :=
  Nat.div_dvd_of_dvd (common_dvd l)

private lemma required_pos (l : List ℕ) : 0 < required l :=
  Nat.pos_of_dvd_of_pos (required_dvd l)
    (Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

private lemma no_square {r n : ℕ} (hr : r.Prime) : ¬r * r ∣ rad n := by
  intro hd
  have hm : r ∈ n.primeFactors := by
    have hrs : r ∣ rad n := (Nat.dvd_mul_right _ _).trans hd
    obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun a => a)).mp hrs
    rwa [(Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hq)).mp hrq]
  unfold rad at hd
  rw [← Finset.mul_prod_erase _ (fun a => a) hm] at hd
  obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun a => a)).mp
    ((Nat.mul_dvd_mul_iff_left hr.pos).mp hd)
  obtain ⟨hqr, hq'⟩ := Finset.mem_erase.mp hq
  exact hqr ((Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hq')).mp hrq).symm

private lemma required_coprime (l : List ℕ) : Nat.Coprime (required l) (common l) := by
  apply Nat.coprime_of_dvd
  intro r hr hm hw
  have hd := (Nat.dvd_div_iff_mul_dvd (common_dvd l)).mp hm
  exact no_square hr ((Nat.mul_dvd_mul hw (dvd_refl r)).trans hd)

private lemma required_next {x q : ℕ} {l : List ℕ} (hx : x = required l * q) :
    required (x :: l) ∣ q := by
  have hc : Nat.Coprime (required (x :: l)) (required l) := by
    apply Nat.coprime_of_dvd
    intro r hr hm hr'
    have hcommon : r ∣ common (x :: l) :=
      Nat.dvd_gcd (hm.trans (required_dvd _)) (hr'.trans (required_dvd l))
    exact hr.coprime_iff_not_dvd.mp
      ((required_coprime (x :: l)).of_dvd_left hm) hcommon
  apply hc.dvd_of_dvd_mul_left
  rw [← hx]
  exact (required_dvd (x :: l)).trans (Nat.prod_primeFactors_dvd x)

private lemma greedy {l : List ℕ} {a : ℕ} (h : eligible l a) :
    eligible l (next l) ∧ next l ≤ a := by
  let s := {x | eligible l x}
  have ha : a ∈ s := h
  exact ⟨Nat.sInf_mem (show s.Nonempty from ⟨a, ha⟩), Nat.sInf_le ha⟩

private lemma fresh_step {p : ℕ} (hp : p.Prime) {l : List ℕ}
    (hu : ∀ a ∈ l, ¬p ∣ a) :
    eligible l (next l) ∧ next l ≤ required l * p ∧ required (next l :: l) ≤ p ∧
      (p ∣ next l → next l ≠ p → next (next l :: l) = p) := by
  have hc : Nat.Coprime p (rad (l.getD 0 1)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have h := hd.trans (Nat.prod_primeFactors_dvd _)
    cases l with
    | nil => exact hp.not_dvd_one h
    | cons a t => exact hu a List.mem_cons_self h
  have ha : eligible l (required l * p) :=
    ⟨Nat.mul_pos (required_pos l) hp.pos, Nat.dvd_mul_right _ _,
      fun h => hu _ h (Nat.dvd_mul_left _ _),
      (required_coprime l).symm.mul_right (hc.of_dvd_right (common_dvd l)).symm⟩
  obtain ⟨he, hle⟩ := greedy ha
  obtain ⟨q, hq⟩ := he.2.1
  have hqp : q ≤ p :=
    Nat.le_of_mul_le_mul_left (hq ▸ hle) (required_pos l)
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos
    (show q ∣ next l by rw [hq]; exact Nat.dvd_mul_left _ _) he.1
  have hbound := (Nat.le_of_dvd hqpos (required_next hq)).trans hqp
  refine ⟨he, hle, hbound, ?_⟩
  intro hd hne
  have hpw : Nat.Coprime p (common (next l :: l)) := hc.of_dvd_right (Nat.gcd_dvd_right _ _)
  have hr : p ∣ required (next l :: l) := by
    apply hpw.dvd_of_dvd_mul_left
    change p ∣ common (next l :: l) * (rad (next l) / common (next l :: l))
    rw [Nat.mul_div_cancel' (show common (next l :: l) ∣ rad (next l) from common_dvd _)]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, he.1.ne'⟩)
  have heq := Nat.le_antisymm hbound (Nat.le_of_dvd (required_pos _) hr)
  have hv : eligible (next l :: l) p := by
    refine ⟨hp.pos, heq ▸ dvd_refl _, ?_, hpw.symm⟩
    intro hmem
    rcases List.mem_cons.mp hmem with heq | hm
    · exact hne heq.symm
    · exact hu p hm (dvd_refl _)
  obtain ⟨hg, hgl⟩ := greedy hv
  exact Nat.le_antisymm hgl (Nat.le_of_dvd hg.1 (hr.trans hg.2.1))

private lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k h => rw [terms, List.length_cons, h]

private lemma term_eq (k : ℕ) : t (k + 3) = next (terms k) := by
  unfold t
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [length_terms]; omega),
      length_terms, show k + 3 + 2 - 1 - (k + 3 - 1) = 2 by omega]
  rfl

private lemma force_prime (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, 1 ≤ n ∧ t n = p := by
  by_contra hmiss
  have hn : ∀ k, next (terms k) ≠ p :=
    fun k he => hmiss ⟨k + 3, by omega, (term_eq k).trans he⟩
  have h2 : p ≠ 2 := fun h => hmiss ⟨2, by decide, h.symm⟩
  have hp2 := hp.two_le
  have hb : 2 ≤ p * p := hp2.trans (Nat.le_mul_of_pos_left _ hp.pos)
  have hall (k : ℕ) :
      (∀ a ∈ terms k, ¬p ∣ a) ∧ required (terms k) ≤ p ∧
        (terms k).Nodup ∧ terms k ⊆ List.range (p * p + 1) := by
    induction k with
    | zero =>
        rw [terms]
        refine ⟨?_, ?_, by decide, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
          · exact hp.not_dvd_one
        · apply le_trans (Nat.le_of_dvd (show 0 < 2 by decide) _) hp2
          exact (required_dvd _).trans (Nat.prod_primeFactors_dvd 2)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rw [List.mem_range]
          omega
    | succ k ih =>
        obtain ⟨hu, hr, hnodup, hsub⟩ := ih
        obtain ⟨he, hle, hr', hforce⟩ := fresh_step hp hu
        rw [terms]
        refine ⟨?_, hr', List.nodup_cons.mpr ⟨he.2.2.1, hnodup⟩, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact fun hd => hn (k + 1) (hforce hd (hn k))
          · exact hu a ha'
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_range.mpr (Nat.lt_succ_of_le (hle.trans (Nat.mul_le_mul_right p hr)))
          · exact hsub ha'
  obtain ⟨_, _, hnodup, hsub⟩ := hall (p * p)
  have hlen := hnodup.length_le_of_subset hsub
  rw [length_terms, List.length_range] at hlen
  omega

end A280864Prime

theorem OMA.solution : OMA.R_oeis_a281370_R1_H1_R1.H1 := by
  exact A280864Prime.force_prime
