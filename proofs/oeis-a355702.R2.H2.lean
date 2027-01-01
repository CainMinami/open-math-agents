import OMAReductions.R_oeis_a355702_R2
import Mathlib
open Finset Nat

theorem OMA.solution : OMA.R_oeis_a355702_R2.H2 := by
  intro f pos inj m hm bad
  have hm' : 0 < m.primeFactorsList.length := by
    by_contra! hz
    have he := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    rw [List.length_eq_zero_iff.mp (by omega : m.primeFactorsList.length = 0),List.prod_nil] at he
    omega
  let d := 2^(m.primeFactorsList.length-1)
  have hd : 0 < d := by unfold d; positivity
  have hdi : Function.Injective (fun q => d*q) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  refine ⟨d,hd,fun N => ?_⟩
  let P := primesLE (N/d)
  let S := P.image (fun q => d*q)
  let A := (range N).filter (fun i => ¬ N < f i)
  have cardS : S.card = (N/d).primeCounting := by
    unfold S P
    rw [card_image_of_injective _ hdi,primesLE_card_eq_primeCounting]
  have lo : (S.filter (fun x => ¬ m ≤ x)).card ≤ m := by
    apply le_trans _ (card_range m).le
    exact card_le_card (fun x hx => mem_range.mpr (lt_of_not_ge (mem_filter.mp hx).2))
  let T := S.filter (fun x => m ≤ x)
  have hs : T ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp (mem_primesLE.mp hq).1⟩
  have ha : A.image f ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨pos i,le_of_not_gt (mem_filter.mp hi).2⟩
  have hdis : Disjoint T (A.image f) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hy
    have hq' := prime_of_mem_primesLE hq
    apply bad i (by omega)
    rw [hi,(Nat.perm_primeFactorsList_mul hd.ne' hq'.ne_zero).length_eq,List.length_append,
      Nat.primeFactorsList_prime hq']
    unfold d
    rw [Nat.prime_two.primeFactorsList_pow,List.length_replicate,List.length_singleton]
    omega
  have h := card_le_card (union_subset hs ha)
  rw [card_union_of_disjoint hdis,card_image_of_injective _ inj,Nat.card_Icc] at h
  have ht : T.card + (S.filter (fun x => ¬ m ≤ x)).card = S.card :=
    card_filter_add_card_filter_not _
  have ho : ((range N).filter (fun i => N < f i)).card + A.card = N :=
    (card_filter_add_card_filter_not _).trans (card_range N)
  omega

