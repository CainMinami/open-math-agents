import OMAStatements.S_mo_315485_c2
import Mathlib

/- Adapted from the parent proof of mo-315485. -/
namespace OMA.P_mo_315485_c2
open OMA.S_mo_315485_c2

private def bound (d : ℕ) (l : List ℕ) := ∀ a ∈ l, d ≤ a

private lemma sum_scale (d : ℕ) (l : List ℕ) : (l.map (d * ·)).sum = d*l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]
private lemma scale {d n k : ℕ} {l : List ℕ} (hd : 0<d) (h : IsPartition n k l) :
    IsPartition (d*n) k (l.map (d*·)) := by
  obtain ⟨hs,hl,hp,hrel⟩:=h
  refine ⟨by rw [sum_scale,hs],by simpa using hl,?_,?_⟩
  · intro x hx; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hx; exact Nat.mul_pos hd (hp _ hb)
  · rw [List.pairwise_map]
    exact hrel.imp (fun hh => ⟨Nat.mul_lt_mul_of_pos_left hh.1 hd, Nat.mul_dvd_mul_left d hh.2⟩)

private lemma prepend {n k d : ℕ} {l : List ℕ} (hd : 0<d) (h : IsPartition n k l)
    (hb : bound 2 l) : IsPartition (d*(n+1)) (k+1) (d :: l.map (d*·)) := by
  have hs:=scale hd h
  refine ⟨by simp only [List.sum_cons,hs.1]; ring,by simp [h.2.1],?_,?_⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact hd
    · exact hs.2.2.1 _ hx
  · apply List.pairwise_cons.mpr
    refine ⟨?_,hs.2.2.2⟩
    intro x hx; obtain ⟨b,hb',rfl⟩:=List.mem_map.mp hx
    have h2:=hb b hb'
    exact ⟨by simpa using Nat.mul_lt_mul_of_pos_left (show 1<b by omega) hd, dvd_mul_right _ _⟩

private lemma divide {n k d : ℕ} {l : List ℕ} (h : IsPartition n (k+1) (d::l)) :
    ∃ u : List ℕ, d ∣ n ∧ l=u.map (d*·) ∧ IsPartition (n/d-1) k u ∧ bound 2 u := by
  have hd := h.2.2.1 d (by simp)
  have rel := (List.pairwise_cons.mp h.2.2.2).1
  let u := l.map (·/d)
  have reconstruct : u.map (d*·)=l := by
    dsimp [u]; rw [List.map_map,List.map_congr_left (g:=id) (fun b hb => ?_),List.map_id]
    exact Nat.mul_div_cancel' (rel b hb).2
  have sumEq : d*(u.sum+1)=n := by
    rw [Nat.mul_add,Nat.mul_one,←sum_scale,reconstruct,Nat.add_comm]; exact h.1
  have hn : u.sum+1 = n/d := by rw [←sumEq,Nat.mul_div_cancel_left _ hd]
  have hb : bound 2 u := by
    intro b hb; obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
    have hgt := (rel v hv).1
    have he := Nat.mul_div_cancel' (rel v hv).2
    by_contra! hh
    have hh' := Nat.mul_le_mul_left d (show v/d≤1 by omega)
    omega
  refine ⟨u,⟨_,sumEq.symm⟩,reconstruct.symm,⟨by omega,?_,fun x hx => by have := hb x hx; omega,?_⟩,hb⟩
  · have hl:=h.2.1
    simpa [u] using (show l.length=k by simpa using hl)
  · have hh := (List.pairwise_cons.mp h.2.2.2).2
    rw [←reconstruct,List.pairwise_map] at hh
    apply hh.imp
    intro a b hab
    exact ⟨(Nat.mul_lt_mul_left hd).mp hab.1,(Nat.dvd_of_mul_dvd_mul_left hd hab.2)⟩

private lemma membership (lo k n : ℕ) (l : List ℕ) :
    l ∈ partitions lo k n ↔ IsPartition n k l ∧ bound lo l := by
  induction k generalizing lo n l with
  | zero =>
    cases l with
    | nil => by_cases hn : n=0 <;> simp_all [partitions,IsPartition,bound,eq_comm]
    | cons a l => simp [partitions,IsPartition]; split <;> simp
  | succ k ih =>
    constructor
    · intro hm
      rw [partitions,Finset.mem_biUnion] at hm
      obtain ⟨d,hd,him⟩:=hm
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp him
      obtain ⟨hdiv,hlo⟩:=Finset.mem_filter.mp hd
      obtain ⟨hdn,hn⟩:=Nat.mem_divisors.mp hdiv
      have hdpos:= Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
      have hq : 0<n/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
      have he : d*(n/d-1+1)=n := by
        rw [show n/d-1+1=n/d by omega,Nat.mul_div_cancel' hdn]
      obtain ⟨hu',hb⟩:=(ih 2 _ _).mp hu
      exact ⟨he ▸ prepend hdpos hu' hb,fun x hx => by
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hlo
        · obtain ⟨b,hb',rfl⟩:=List.mem_map.mp hx
          exact hlo.trans (by simpa using Nat.mul_le_mul_left d (show 1≤b from hu'.2.2.1 b hb'))⟩
    · rintro ⟨h,hlo⟩
      cases l with
      | nil => simp [IsPartition] at h
      | cons d l =>
        obtain ⟨u,hd,he,hu,hb⟩:=divide h
        have hp:=h.2.2.1 d (by simp)
        have hs:=h.1
        have hn : n ≠ 0 := by simp only [List.sum_cons] at hs; omega
        rw [partitions,Finset.mem_biUnion]
        exact ⟨d,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩,hlo d (by simp)⟩,
          Finset.mem_image.mpr ⟨u,(ih 2 _ _).mpr ⟨hu,hb⟩,by rw [←he]⟩⟩

private lemma cardinal (lo k n : ℕ) : (partitions lo k n).card=count lo k n := by
  induction k generalizing lo n with
  | zero => simp [partitions,count]; split <;> simp
  | succ k ih =>
    rw [partitions,count, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro d hd
      have hp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [Finset.card_image_of_injective,ih]
      intro u v he
      have hh: u.map (d*·)=v.map (d*·) := (List.cons.inj he).2
      exact (List.map_injective_iff.mpr (fun a b (hab : d*a=d*b) => Nat.eq_of_mul_eq_mul_left hp hab)) hh
    · intro d hd e he hne
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨s,_,hs⟩:=Finset.mem_image.mp hu
      obtain ⟨t,_,ht⟩:=Finset.mem_image.mp hv
      exact hne (List.cons.inj (hs.trans ht.symm)).1


open Finset

private lemma step (n i : ℕ) :
    (n/(i+2))^2 + n^2/(i+2) ≤ n^2/(i+1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).2
  have h := Nat.div_mul_le_self (n^2) (i+2)
  have g := Nat.pow_le_pow_left (Nat.div_mul_le_self n (i+2)) 2
  rw [mul_pow] at g
  apply le_of_mul_le_mul_right _ (show 0 < i+2 by omega)
  nlinarith only [Nat.mul_le_mul_right (i+1) h, g,
    Nat.zero_le ((n/(i+2))^2 * (i+2))]

private lemma budget (n m : ℕ) :
    (∑ d ∈ Ico 2 (m+2), (n/d)^2) + n^2/(m+1) ≤ n^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m.succ+2 = (m+2)+1 by omega,
      show Ico 2 (m+2+1) = insert (m+2) (Ico 2 (m+2)) by
        ext x; simp only [mem_insert,mem_Ico]; omega, sum_insert (by simp)]
    rw [Nat.add_comm ((n/(m+2))^2), Nat.add_assoc]
    exact (Nat.add_le_add_left (step n m) _).trans ih

private lemma layer (lo n k : ℕ)
    (ih : ∀ t, probes 2 k t ≤ (k+1)*(t+1)^2) :
    probes lo (k+1) n ≤ n+1 + (k+1) *
      (∑ d ∈ n.divisors.filter (lo ≤ ·), (n/d)^2) := by
  rw [probes, Finset.mul_sum]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro d hd
  have hm := (mem_filter.mp hd).1
  have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2)
    (Nat.mem_divisors.mp hm).1) (Nat.pos_of_mem_divisors hm)
  simpa only [show n/d-1+1=n/d by omega] using ih (n/d-1)

private lemma inner (k n : ℕ) : probes 2 k n ≤ (k+1)*(n+1)^2 := by
  induction k generalizing n with
  | zero => simp [probes]; exact Nat.succ_le_of_lt (by positivity)
  | succ k ih =>
    have hs : n.divisors.filter (2 ≤ ·) ⊆ Ico 2 (n+2) := by
      intro d hd
      obtain ⟨hm,hl⟩ := mem_filter.mp hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2) (Nat.mem_divisors.mp hm).1
      exact mem_Ico.mpr ⟨hl,by omega⟩
    have h := (sum_le_sum_of_subset (f := fun d => (n/d)^2) hs).trans
      ((Nat.le_add_right _ _).trans (budget n n))
    apply (layer 2 n k ih).trans
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left (k+1) h) _).trans
    nlinarith [Nat.zero_le (k*n), Nat.zero_le (n^2), Nat.zero_le k, Nat.zero_le n]

end OMA.P_mo_315485_c2

open OMA.P_mo_315485_c2 OMA.S_mo_315485_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_315485_c2.main := by
  intro n k
  refine ⟨fun l => (membership 1 k n l).trans
    ⟨And.left, fun h => ⟨h,h.2.2.1⟩⟩, cardinal 1 k n, ?_⟩
  cases k with
  | zero => rw [probes]; exact Nat.succ_le_of_lt (by positivity)
  | succ k =>
    have hs : n.divisors.filter (1 ≤ ·) ⊆ insert 1 (Ico 2 (n+2)) := by
      intro d hd
      obtain ⟨hm,hl⟩ := mem_filter.mp hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2) (Nat.mem_divisors.mp hm).1
      simp only [mem_insert,mem_Ico]
      omega
    have h := sum_le_sum_of_subset (f := fun d => (n/d)^2) hs
    rw [sum_insert (by simp), Nat.div_one] at h
    have hb := budget n n
    have h' : (∑ d ∈ n.divisors.filter (1 ≤ ·), (n/d)^2) ≤ 2*n^2 := by
      rw [two_mul]
      exact h.trans (Nat.add_le_add_left ((Nat.le_add_right _ _).trans hb) _)
    apply (layer 1 n k (inner k)).trans
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left (k+1) h') _).trans
    nlinarith [Nat.zero_le (k*n), Nat.zero_le (n^2), Nat.zero_le k, Nat.zero_le n]
