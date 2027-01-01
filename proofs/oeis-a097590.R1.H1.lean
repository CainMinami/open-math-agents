import OMAReductions.R_oeis_a097590_R1
import Mathlib
open OMA.S_oeis_a097590 Finset
namespace LeftFortune

lemma early {q i : ℕ} (hp : q.Prime) (hl : q < Nat.nth Nat.Prime i) : q ∣ primorialN i := by
  have hx : Nat.count Nat.Prime q < i := by
    rw [← (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt, Nat.nth_count hp]
    exact hl
  have hd : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ∣
      ∏ j ∈ range i, Nat.nth Nat.Prime j := Finset.dvd_prod_of_mem _ (mem_range.mpr hx)
  rw [Nat.nth_count hp] at hd
  exact hd

lemma margin (i : ℕ) (hi : 2 ≤ i) :
    let P := Nat.nth Nat.Prime i
    P^2+P ≤ primorialN (i+1) := by
  intro P
  have low : 6 ≤ primorialN i := by
    induction i,hi using Nat.le_induction with
    | base =>
      norm_num [primorialN,Finset.prod_range_succ,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three]
    | succ n hn ih =>
      unfold primorialN
      rw [prod_range_succ]
      exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime _).pos)
  let q := (primorialN i-1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : P ≤ q := by
    by_contra! hq
    have ha : q ∣ primorialN i := early hp hq
    have hb : q ∣ primorialN i-1 := Nat.minFac_dvd _
    have hd : q ∣ 1 := by
      have hh := Nat.dvd_sub ha hb
      rwa [show primorialN i - (primorialN i-1) = 1 by omega] at hh
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  have hu : q ≤ primorialN i-1 := Nat.minFac_le (by omega)
  have he : primorialN (i+1) = primorialN i * P := prod_range_succ _ _
  rw [he]
  nlinarith [Nat.mul_le_mul_right P (show P+1 ≤ primorialN i by omega)]

lemma rangeBound (i : ℕ) :
    let P := Nat.nth Nat.Prime i
    P+primeSum (i+1) ≤ P^2 := by
  intro P
  have hp : i+2 ≤ P := Nat.add_two_le_nth_prime _
  have hs : primeSum (i+1) ≤ (i+1)*P := by
    calc
      _ ≤ ∑ _j ∈ range (i+1), P := Finset.sum_le_sum (fun j hj =>
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          (Nat.le_of_lt_succ (mem_range.mp hj)))
      _ = _ := by simp
  nlinarith

lemma safe {i m : ℕ} (hi : 2 ≤ i) (hm : 1 < m) (ht : m < (Nat.nth Nat.Prime i)^2)
    (hs : Nat.Prime (primorialN (i+1)-m)) : Nat.nth Nat.Prime i < m ∧ m.Prime := by
  let P := Nat.nth Nat.Prime i
  have hsize : P^2 + P ≤ primorialN (i+1) := margin i hi
  have hfac := Nat.minFac_prime hm.ne'
  have hl : P < m.minFac := by
    by_contra! hh
    have hd : m.minFac ∣ primorialN (i+1) := early hfac
      (lt_of_le_of_lt hh ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i)))
    have he := (Nat.prime_dvd_prime_iff_eq hfac hs).mp (Nat.dvd_sub hd (Nat.minFac_dvd m))
    change m < P^2 at ht
    omega
  refine ⟨hl.trans_le (Nat.minFac_le (by omega)),?_⟩
  by_contra hc
  change m < P^2 at ht
  nlinarith [Nat.minFac_sq_le_self (show 0 < m by omega) hc]

lemma spec {i : ℕ} (hi : 2 ≤ i) : 1 < fortunate (i+1) ∧
    Nat.Prime (primorialN (i+1)-fortunate (i+1)) := by
  have hs := margin i hi
  have hp := Nat.add_two_le_nth_prime i
  have he : 4 ≤ primorialN (i+1) := by
    dsimp only at hs
    nlinarith
  refine Nat.sInf_mem (s:={m : ℕ | 1 < m ∧ Nat.Prime (primorialN (i+1)-m)}) ?_
  refine ⟨primorialN (i+1)-2,by omega,?_⟩
  rw [show primorialN (i+1)-(primorialN (i+1)-2) = 2 by omega]
  exact Nat.prime_two

end LeftFortune
open LeftFortune
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a097590_R1.H1 := by
  intro i hi P B
  obtain ⟨ha,hb⟩ := spec hi
  have hB : B ≤ P^2 := rangeBound i
  have hP : P ≤ fortunate (i+1) := by
    by_cases hf : fortunate (i+1) < P^2
    · exact (safe hi ha hf hb).1.le
    · unfold B at hB
      omega
  have he : ((Ico P B).filter fun m =>
      ∀ t ∈ Ioc P m, t.Prime → ¬ (primorialN (i+1)-t).Prime) =
      Ico P (min (fortunate (i+1)) B) := by
    ext m
    simp only [mem_filter,mem_Ico,lt_min_iff]
    constructor
    · rintro ⟨⟨hm,hm'⟩,hw⟩
      refine ⟨hm,?_,hm'⟩
      by_contra! hn
      obtain ⟨hl,hf⟩ := safe hi ha (lt_of_le_of_lt hn (hm'.trans_le hB)) hb
      exact hw _ (mem_Ioc.mpr ⟨hl,hn⟩) hf hb
    · rintro ⟨hm,hm',hu⟩
      refine ⟨⟨hm,hu⟩,?_⟩
      intro t ht htp ht'
      have hf : fortunate (i+1) ≤ t := Nat.sInf_le
        (s:={m : ℕ | 1 < m ∧ Nat.Prime (primorialN (i+1)-m)})
        (show 1 < t ∧ Nat.Prime (primorialN (i+1)-t) from ⟨htp.one_lt,ht'⟩)
      exact hm'.not_ge (hf.trans (mem_Ioc.mp ht).2)
  rw [he,Nat.card_Ico,Nat.add_sub_of_le (le_min hP (by unfold B;omega))]

