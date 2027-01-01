import OMAReductions.R_oeis_a098169_R1
import Mathlib
open OMA.S_oeis_a098169 Finset
open scoped Classical
namespace FortunateBounds

lemma cutoff {P m : ℕ} (hm : 1 < m) (hp : Nat.Prime (m + primorial P)) :
    P < m ∧ (m ≤ P^2 → m.Prime) := by
  have hq := Nat.minFac_prime hm.ne'
  have hl : P < m.minFac := by
    by_contra! hh
    have hd := Nat.dvd_add (Nat.minFac_dvd m) (hq.dvd_primorial_iff.mpr hh)
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    have := Nat.minFac_le (show 0 < m by omega)
    have := primorial_pos P
    omega
  have hl' := Nat.minFac_le (show 0 < m by omega)
  refine ⟨hl.trans_le hl',fun h => ?_⟩
  by_contra hc
  nlinarith [Nat.minFac_sq_le_self (show 0 < m by omega) hc]

lemma spec (i : ℕ) :
    1 < fortunate i ∧ (fortunate i + primorial (Nat.nth Nat.Prime (i-1))).Prime := by
  let P := primorial (Nat.nth Nat.Prime (i-1))
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (P+2)
  refine Nat.sInf_mem (s := {m : ℕ | 1 < m ∧ (m+P).Prime}) ?_
  exact ⟨q-P,by change 1 < q-P ∧ Nat.Prime (q-P+P);rw [Nat.sub_add_cancel (by omega)];exact ⟨by omega,hqp⟩⟩

lemma initial (i : ℕ) (hi : 0 < i) :
    Nat.primeCounting (Nat.nth Nat.Prime (i-1)) = i := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  omega

lemma survived (i q : ℕ) (hq : q ≤ (Nat.nth Nat.Prime (i-1))^2) :
    let P := Nat.nth Nat.Prime (i-1)
    (∀ t ∈ Finset.Ioo P q, t.Prime → ¬ (t + primorial P).Prime) ↔ q ≤ fortunate i := by
  intro P
  obtain ⟨hv,hv'⟩ := spec i
  have h := cutoff hv hv'
  refine ⟨fun ha => ?_,fun hx t ht htp ht' => ?_⟩
  · by_contra! hc
    exact ha _ (mem_Ioo.mpr ⟨h.1,hc⟩) (h.2 (hc.le.trans hq)) hv'
  · have he : fortunate i ≤ t := Nat.sInf_le (s:={m : ℕ | 1 < m ∧ (m+primorial P).Prime})
      (show 1 < t ∧ (t+primorial P).Prime from ⟨htp.one_lt,ht'⟩)
    exact (mem_Ioo.mp ht).2.not_ge (hx.trans he)

lemma split (P m : ℕ) (hp : P ≤ m) :
    Nat.primeCounting m = Nat.primeCounting P + ((Finset.Ioc P m).filter Nat.Prime).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  have he : range (m+1) = range (P+1) ∪ Ioc P m := by
    ext q
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  rw [he,filter_union,card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (by
    intro q ha hb
    have := mem_range.mp (mem_filter.mp ha).1
    have := mem_Ioc.mp (mem_filter.mp hb).1
    omega)

end FortunateBounds
open FortunateBounds

theorem OMA.solution : OMA.R_oeis_a098169_R1.H1 := by
  intro i hi P
  have hp : P ≤ P^2 := Nat.le_self_pow (by decide) _
  have hu : P ≤ fortunate i := (cutoff (spec i).1 (spec i).2).1.le
  have eq : min (idx i) (Nat.primeCounting (P^2)) =
      Nat.primeCounting (min (fortunate i) (P^2)) :=
    Nat.monotone_primeCounting.map_min.symm
  rw [eq,FortunateBounds.split _ _ (le_min hu hp),initial i hi]
  congr 2
  ext q
  simp only [mem_filter,mem_Ioc,le_min_iff]
  unfold P
  by_cases hq : q ≤ P^2
  · have hr := survived i q hq
    dsimp only at hr
    rw [hr]
    tauto
  · tauto

