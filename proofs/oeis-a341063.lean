import OMAStatements.S_oeis_a341063

/-!
# Triangular product sum of the totatives of a semiprime

Reversing the ordered totatives of N sends each x to N-x, so the
triangular sum becomes a sum over pairs x ≤ y. Symmetrizing it leaves
the first two moments and a function of the cyclic difference
d = x-y mod N. The Chinese remainder theorem counts the pairs with a
given d independently at the two primes.

Conjecture of J. M. Bergot and Robert Israel: https://oeis.org/A341063
-/

section
open Finset OMA.S_oeis_a341063

namespace Tot341

private theorem tot_mem {N x : ℕ} (hN : 2 ≤ N) :
    x ∈ totatives N ↔ x < N ∧ x.Coprime N := by
  simp only [totatives, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine and_congr_left fun h => ?_
  have : x ≠ 0 ∧ x ≠ N := by constructor <;> rintro rfl <;> simp [Nat.Coprime] at h <;> omega
  omega

private theorem tot_sorted (N : ℕ) : (totatives N).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range' 1 (by decide))

private theorem tot_rev_get (N : ℕ) (hN : 2 ≤ N) (i : Fin (totatives N).length) :
    (totatives N)[i.rev] = N - (totatives N)[i] := by
  have refl {x} (hx : x ∈ totatives N) : N-x ∈ totatives N := by
    rw [tot_mem hN] at hx ⊢
    have : x ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hx; omega
    exact ⟨by omega,(Nat.coprime_self_sub_left hx.1.le).2 hx.2⟩
  have H : (totatives N).reverse.map (N - ·) = totatives N := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) _ (tot_sorted N)
    · intro x
      simp only [List.mem_map, List.mem_reverse]
      refine ⟨fun ⟨y,hy,e⟩ => e ▸ refl hy, fun hx => ⟨N-x,refl hx,?_⟩⟩
      have := ((tot_mem hN).1 hx).1
      omega
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine (tot_sorted N).imp_of_mem fun _ hy _ => ?_
      have := ((tot_mem hN).1 hy).1
      omega
  have := i.isLt
  have e := List.getElem_of_eq H (i := i.rev) (by simp; omega)
  simp [List.getElem_reverse] at e ⊢
  rw [← e]; congr 2; omega

private theorem tot_sum (N : ℕ) (hN : 2 ≤ N) (f : ℕ → ℤ) :
    (∑ i : Fin (totatives N).length, f ((totatives N).get i)) =
      ∑ x ∈ (range N).filter (fun x => x.Coprime N), f x := by
  have : (range N).filter (fun x => x.Coprime N) = (totatives N).toFinset := by
    ext; simp [tot_mem hN]
  rw [this, List.sum_toFinset f (tot_sorted N).nodup]
  exact Fin.sum_univ_fun_getElem _ f

theorem triangle_ordered (N : ℕ) (hN : 2 ≤ N) :
    (a N : ℤ) = ∑ x ∈ (range N).filter (fun x => x.Coprime N),
      ∑ y ∈ (range N).filter (fun x => x.Coprime N),
        if x ≤ y then (x : ℤ) * ((N : ℤ) - y) else 0 := by
  have hm := (tot_sorted N).sortedLT.strictMono_get
  simp only [← tot_sum N hN, a, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  have := i.isLt
  have := j.isLt
  have hc : i.val+j.rev.val < (totatives N).length ↔ i ≤ j := by rw [Fin.val_rev, Fin.le_def]; omega
  have hj := ((tot_mem hN).1 ((totatives N).get_mem j)).1.le
  have hr : (totatives N)[j.rev] = N - (totatives N).get j := tot_rev_get N hN j
  simp only [Fin.revPerm_apply, hc, hm.le_iff_le, hr, Nat.cast_ite, Nat.cast_mul, Nat.cast_sub hj,
    Nat.cast_zero]
  rfl

theorem triangle_moments (N : ℕ) (hN : 2 ≤ N) :
    let U := (range N).filter (fun x => x.Coprime N)
    4*(a N : ℤ) = 2*(1+(U.card:ℤ))*((N:ℤ)*(∑ x ∈ U,(x:ℤ)) - ∑ x ∈ U,(x:ℤ)^2) -
      ∑ x ∈ U,∑ y ∈ U, (((x+N-y)%N:ℕ):ℤ)*((N:ℤ)-((x+N-y)%N:ℕ)) := by
  intro U
  have point : ∀ x ∈ U, ∀ y ∈ U,
      2*((if x ≤ y then (x:ℤ)*(N-y) else 0) + (if y ≤ x then (y:ℤ)*(N-x) else 0)) =
      (N:ℤ)*x + N*y - x^2 - y^2 - (((x+N-y)%N:ℕ):ℤ)*((N:ℤ)-((x+N-y)%N:ℕ)) +
      (if x = y then 2*((N:ℤ)*x - x^2) else 0) := by
    intro x hx y hy
    have hx := mem_range.1 (mem_filter.1 hx).1
    have hy := mem_range.1 (mem_filter.1 hy).1
    rcases lt_trichotomy x y with h | rfl | h
    · rw [Nat.mod_eq_of_lt (by omega : x+N-y < N), Nat.cast_sub (by omega), if_pos h.le,
        if_neg h.not_ge, if_neg h.ne]
      push_cast; ring
    · simp; ring
    · rw [Nat.mod_eq_sub_mod (by omega), show x+N-y-N = x-y by omega, Nat.mod_eq_of_lt (by omega),
        Nat.cast_sub h.le, if_neg h.not_ge, if_pos h.le, if_neg h.ne']
      ring
  have hs := sum_congr (s₁ := U) rfl fun x hx => sum_congr (s₁ := U) rfl fun y hy => point x hx y hy
  have hB : ∑ x ∈ U, ∑ y ∈ U, (if y ≤ x then (y:ℤ)*(N-x) else 0) = a N := by
    rw [sum_comm, triangle_ordered N hN]
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq,
    sum_ite_mem, inter_self] at hs
  rw [hB, ← triangle_ordered N hN] at hs
  linear_combination hs

theorem multiples_sum (p q : ℕ) (hp : 0<p) (f : ℕ → ℤ) :
    (∑ d ∈ (range (p*q)).filter (p ∣ ·), f d) = ∑ i ∈ range q, f (p*i) := by
  have eq : (range (p*q)).filter (p ∣ ·) = (range q).image (p*·) := by
    ext d
    simp only [mem_filter,mem_image,mem_range]
    constructor
    · rintro ⟨hd,i,rfl⟩
      exact ⟨i,(Nat.mul_lt_mul_left hp).1 hd,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp).2 hi,dvd_mul_right _ _⟩
  rw [eq,sum_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp]

theorem common_multiple_zero {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (h : d ∈ range (p*q)) (ha : p∣d) (hb : q∣d) : d=0 :=
  Nat.eq_zero_of_dvd_of_lt
    (((Nat.coprime_primes hp hq).2 hne).mul_dvd_of_dvd_of_dvd ha hb) (mem_range.1 h)

theorem range_moments (N : ℕ) :
    2*(∑ i ∈ range N, (i:ℤ)) = (N:ℤ)*(N-1) ∧
    6*(∑ i ∈ range N, (i:ℤ)^2) = (N:ℤ)*(N-1)*(2*N-1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ,Nat.cast_succ]
    exact ⟨by linear_combination ih.1, by linear_combination ih.2⟩

theorem unit_sums {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    let U := (range (p*q)).filter (fun a => a.Coprime (p*q))
    2*(∑ a ∈ U, (a:ℤ)) = (p:ℤ)*q*(p-1)*(q-1) ∧
    6*(∑ a ∈ U, (a:ℤ)^2) = (p:ℤ)*q*(p-1)*(q-1)*(2*p*q+1) := by
  intro U
  have part (f : ℕ → ℤ) (h0 : f 0=0) : (∑ a ∈ U, f a) +
      (∑ i ∈ range q, f (p*i)) + (∑ i ∈ range p, f (q*i)) = ∑ d ∈ range (p*q), f d := by
    rw [← multiples_sum p q hp.pos f, ← multiples_sum q p hq.pos f,Nat.mul_comm q p]
    simp only [U, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hc : d.Coprime (p*q) ↔ ¬p∣d ∧ ¬q∣d := by
      rw [Nat.coprime_comm, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd,hq.coprime_iff_not_dvd]
    by_cases ha : p∣d <;> by_cases hb : q∣d
    · simp [common_multiple_zero hp hq hne hd ha hb,h0]
    all_goals simp [hc,ha,hb]
  have u1 := part (fun i => (i:ℤ)) rfl
  have u2 := part (fun i => (i:ℤ)^2) (by simp)
  have N1 := (range_moments (p*q)).1
  have N2 := (range_moments (p*q)).2
  simp only [Nat.cast_mul, mul_pow, ← mul_sum] at u1 u2 N1 N2
  constructor
  · linear_combination 2*u1 + N1 - (p:ℤ)*(range_moments q).1 - (q:ℤ)*(range_moments p).1
  · linear_combination 6*u2 + N2 - (p:ℤ)^2*(range_moments q).2 - (q:ℤ)^2*(range_moments p).2

theorem multiples_weight (a b : ℕ) (ha : 0<a) :
    6*(∑ d ∈ range (a*b), if a∣d then (d:ℤ)*((a:ℤ)*b-d) else 0) = (a:ℤ)^2*b*(b^2-1) := by
  have h := range_moments b
  rw [← sum_filter, multiples_sum a b ha]
  simp only [Nat.cast_mul, show ∀ i : ℤ, a*i*((a:ℤ)*b-a*i) = a^2*b*i - a^2*i^2 from fun i => by ring,
    sum_sub_distrib, ← mul_sum]
  linear_combination 3*(a:ℤ)^2*b*h.1 - (a:ℤ)^2*h.2

theorem cyclic_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    let N := p*q
    let U := (range N).filter (fun a => Nat.Coprime a N)
    6*(∑ x ∈ U, ∑ y ∈ U, (((x+N-y)%N:ℕ):ℤ)*((N:ℤ)-((x+N-y)%N:ℕ))) =
      ((p:ℤ)-2)*(q-2)*(p*q)*((p*q)^2-1) +
      (q-2)*p^2*q*(q^2-1) + (p-2)*q^2*p*(p^2-1) := by
  intro N U
  have : NeZero N := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let C := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).2 hne)
  let T := (univ : Finset (ZMod N)).filter IsUnit
  let f (d : ℕ) : ℤ := d*((N:ℤ)-d)
  have sumU (g : ZMod N → ℤ) : ∑ x ∈ U, g x = ∑ u ∈ T, g u :=
    sum_nbij' (↑) ZMod.val (by simp [U, T, ZMod.isUnit_iff_coprime])
      (by simp [U, T, ZMod.val_lt, ← ZMod.isUnit_iff_coprime])
      (by simp +contextual [U, Nat.mod_eq_of_lt]) (by simp) (by simp)
  have count (d : ℕ) : (T.filter (fun u : ZMod N => IsUnit (u - d))).card =
      (p-2 + if p∣d then 1 else 0)*(q-2 + if q∣d then 1 else 0) := by
    have local_card (r : ℕ) (hr : r.Prime) [NeZero r] :
        ((univ.erase (0:ZMod r)).erase (d:ZMod r)).card = r-2 + if r∣d then 1 else 0 := by
      have := hr.two_le
      have : Fact r.Prime := ⟨hr⟩
      simp only [← ZMod.natCast_eq_zero_iff]
      split_ifs with h <;> simp [h, card_erase_of_mem, ZMod.card] <;> omega
    rw [← local_card p hp, ← local_card q hq, ← card_product]
    apply card_bijective C C.bijective
    intro z
    simp only [T, mem_filter, mem_univ, true_and, mem_product, mem_erase, ← isUnit_map_iff C z,
      ← isUnit_map_iff C (z - d), Prod.isUnit_iff, isUnit_iff_ne_zero, map_sub, map_natCast,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_natCast, Prod.snd_natCast, sub_ne_zero]
    tauto
  have he : (∑ x ∈ U, ∑ y ∈ U, f ((x+N-y)%N)) = ∑ d ∈ range N,
      (((p-2 + if p∣d then 1 else 0)*(q-2 + if q∣d then 1 else 0) : ℕ):ℤ)*f d := by
    calc
      _ = ∑ u ∈ T, ∑ v ∈ T, f (u - v).val := by
        rw [← sumU]
        refine sum_congr rfl fun x _ => ?_
        rw [← sumU]
        refine sum_congr rfl fun y hy => ?_
        have := mem_range.1 (mem_filter.1 hy).1
        rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
      _ = ∑ u ∈ T, ∑ d : ZMod N, if IsUnit (u - d) then f d.val else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_filter, ← Equiv.sum_comp (Equiv.subLeft u)]
        simp
      _ = ∑ d : ZMod N, ((T.filter (fun u => IsUnit (u - d))).card : ℤ) * f d.val := by
        rw [sum_comm]
        simp only [← sum_filter, sum_const, nsmul_eq_mul]
      _ = _ := by
        refine sum_nbij' ZMod.val (↑) (by simp [ZMod.val_lt]) (by simp) (by simp)
          (by simp +contextual [Nat.mod_eq_of_lt]) fun d _ => ?_
        rw [← count, ZMod.natCast_zmod_val]
  have point : ∀ d ∈ range N,
      (((p-2 + if p∣d then 1 else 0)*(q-2 + if q∣d then 1 else 0) : ℕ):ℤ)*f d =
      ((p:ℤ)-2)*(q-2)*(d*((p:ℤ)*q-d)) + (q-2)*(if p∣d then (d:ℤ)*((p:ℤ)*q-d) else 0) +
      (p-2)*(if q∣d then (d:ℤ)*((q:ℤ)*p-d) else 0) := by
    intro d hd
    by_cases ha : p∣d <;> by_cases hb : q∣d
    · simp [common_multiple_zero hp hq hne hd ha hb, f]
    all_goals simp [ha,hb,f,N,Nat.cast_sub hp.two_le,Nat.cast_sub hq.two_le]
    all_goals ring
  change 6*(∑ x ∈ U, ∑ y ∈ U, f ((x+N-y)%N)) = _
  rw [he, sum_congr rfl point]
  simp only [sum_add_distrib, ← mul_sum, N]
  have h1 := multiples_weight 1 (p*q) one_pos
  simp only [one_mul, one_dvd, if_true, Nat.cast_one, one_pow, Nat.cast_mul] at h1
  have h3 := multiples_weight q p hq.pos
  rw [Nat.mul_comm] at h3
  linear_combination ((p:ℤ)-2)*(q-2)*h1 + ((q:ℤ)-2)*multiples_weight p q hp.pos + ((p:ℤ)-2)*h3

end Tot341

open Tot341

theorem OMA.solution : type_of% @OMA.S_oeis_a341063.main := by
  intro p q hp hq hne
  have ht := triangle_moments (p*q) (by nlinarith [hp.two_le, hq.two_le])
  have hc : (((range (p*q)).filter (fun a => a.Coprime (p*q))).card : ℤ) = ((p:ℤ)-1)*(q-1) := by
    have h := Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne)
    rw [Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_eq_card_coprime] at h
    simp only [@Nat.coprime_comm (p*q)] at h
    rw [h, Nat.cast_mul, Nat.cast_pred hp.pos, Nat.cast_pred hq.pos]
  have hw := cyclic_sum hp hq hne
  have hs := unit_sums hp hq hne
  dsimp only at ht hw hs
  rw [hc, Nat.cast_mul] at ht
  rw [Nat.cast_mul] at hw
  linear_combination 6*ht + 6*(1+((p:ℤ)-1)*(q-1))*((p:ℤ)*q)*hs.1 -
    2*(1+((p:ℤ)-1)*(q-1))*hs.2 - hw

end
