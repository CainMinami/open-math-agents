import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-!
Two abundance estimates and a Fermat sieve bound the repeated base.
Removing 5^4 and the forced primes 313, 157, 79 leaves 64 and three
copies of 5. The predicate F tracks the numerator, lower prime bound
and root product. Each step removes the smallest remaining simple prime.
The cuts at 823 and 1279 feed the cut at 103, which joins 73, 31 and 61.

The reciprocal estimate is adapted from
@longvvy's square case in Erdos1052.erdos_1052.R49.H2.R1.H4.R1.H1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

private def M : ℕ := 2 ^ 64

private def cut (n r k : ℕ) : ℕ :=
  r * M * (2*k+4) / (r*M - n*(M+1)) + 2

private lemma splitFactors {d : ℕ} {rs : List ℕ} (hp : ∀ r ∈ rs, Nat.Prime r)
    (hd : d ∣ rs.prod) : ∃ u t : List ℕ, rs.Perm (u ++ t) ∧ u.prod = d := by
  induction rs generalizing d with
  | nil =>
    have : d = 1 := Nat.eq_one_of_dvd_one hd
    subst d
    exact ⟨[], [], by simp, rfl⟩
  | cons r rs ih =>
    have hr := hp r (by simp)
    have ht : ∀ q ∈ rs, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at hd
    by_cases rd : r ∣ d
    · obtain ⟨e, rfl⟩ := rd
      obtain ⟨u,t,perm,hu⟩ := ih ht ((Nat.mul_dvd_mul_iff_left hr.pos).mp hd)
      exact ⟨r :: u,t,perm.cons r,by simp [hu]⟩
    · obtain ⟨u,t,perm,hu⟩ := ih ht ((hr.coprime_iff_not_dvd.mpr rd).symm.dvd_of_dvd_mul_left hd)
      exact ⟨u,r :: t,(perm.cons r).trans List.perm_middle.symm,hu⟩

private structure State (a n l : ℕ) (rs : List ℕ) (S : Finset ℕ) : Prop where
  big : 1 ≤ a
  low : 3 ≤ l
  roots : ∀ r ∈ rs, Nat.Prime r
  primes : ∀ p ∈ S, Nat.Prime p ∧ l ≤ p
  eqn : (2^a + 1)*n * (∏ p ∈ S, (p+1)) = 2^a * rs.prod * ∏ p ∈ S, p

variable {a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

private lemma State.positive (s : State a n l rs S) : 0 < rs.prod := by
  exact List.prod_pos (fun r hr => (s.roots r hr).pos)

private lemma State.less (s : State a n l rs S) : n < rs.prod := by
  have hq : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (s.primes p hp).1.pos
  have he : (2^a + 1)*n ≤ 2^a * rs.prod := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [← s.eqn]
    exact Nat.mul_le_mul_left _ (prod_le_prod' (fun i _ => Nat.le_succ i))
  have := s.positive
  by_contra! bad
  nlinarith [Nat.mul_le_mul_left (2^a) bad]

private lemma State.peel (s : State a n l rs S) {p : ℕ} (hp : p ∈ S)
    (hmin : ∀ q ∈ S, p ≤ q) :
    ∃ (j d : ℕ) (u t : List ℕ), 0 < j ∧ p+1 = 2^j*d ∧
      d ∣ rs.prod ∧ rs.Perm (u ++ t) ∧ u.prod = d ∧
      State a (n*2^j) (p+1) (p::t) (S.erase p) := by
  obtain ⟨pp,pl⟩ := s.primes p hp
  have lo := s.low
  obtain ⟨j,d,od,fac⟩ := Nat.exists_eq_two_pow_mul_odd (show p+1 ≠ 0 by omega)
  have hj : 0 < j := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, pow_zero, one_mul] at fac
    have := Nat.odd_iff.mp (pp.eq_two_or_odd'.resolve_left (by omega))
    have := Nat.odd_iff.mp od
    omega
  have j2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h2d : 2*d ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul_right d j2
  have dp : d ∣ p+1 := ⟨2^j, by rw [fac, mul_comm]⟩
  have cd : Nat.Coprime d (∏ q ∈ S, q) := by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    apply Nat.Coprime.symm
    apply (s.primes q hq).1.coprime_iff_not_dvd.mpr
    intro hqd
    have := Nat.le_of_dvd (show 0 < d by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at fac) hqd
    have := hmin q hq
    omega
  have dr : d ∣ rs.prod := by
    have dv : d ∣ 2^a * rs.prod * ∏ q ∈ S, q := by
      rw [← s.eqn]
      exact dvd_mul_of_dvd_right (dp.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)) _
    exact (Nat.coprime_two_right.mpr od |>.pow_right a).dvd_of_dvd_mul_left
      (cd.dvd_of_dvd_mul_right dv)
  obtain ⟨u,t,perm,hu⟩ := splitFactors s.roots dr
  refine ⟨j,d,u,t,hj,fac,dr,perm,hu,s.big,by omega,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact pp
    · exact s.roots r (perm.mem_iff.mpr (List.mem_append_right _ hr))
  · intro q hq
    obtain ⟨ne,mq⟩ := mem_erase.mp hq
    exact ⟨(s.primes q mq).1,lt_of_le_of_ne (hmin q mq) (Ne.symm ne)⟩
  · have E := s.eqn
    rw [← mul_prod_erase S (fun x => x+1) hp, ← mul_prod_erase S (fun x => x) hp,
        perm.prod_eq, List.prod_append, hu, fac] at E
    rw [List.prod_cons]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at fac)
    linear_combination E

private def w (L r : ℕ) : ℚ := min (2 / ((L:ℚ)-1)) (1 / ((r:ℚ)-1))

private lemma wpos {L r : ℕ} (L3 : 3 ≤ L) (pr : Nat.Prime r) : 0 ≤ w L r := by
  have hr : 1 < (r:ℚ) := by exact_mod_cast pr.one_lt
  have hl : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
  exact le_min (by positivity) (by positivity)

private lemma wsum {L : ℕ} (L3 : 3 ≤ L) (hr : ∀ r ∈ rs, Nat.Prime r) :
    0 ≤ (rs.map (w L)).sum := by
  induction rs with
  | nil => simp
  | cons r t ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (wpos L3 (hr _ (by simp))) (ih (fun q hq => hr q (by simp [hq])))

private lemma wcap (L : ℕ) (t : List ℕ) :
    (t.map (w L)).sum ≤ t.length * (2 / ((L:ℚ)-1)) := by
  induction t with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [show w L r ≤ 2 / ((L:ℚ)-1) from min_le_left _ _]

/- A root r can pay for one successor of size at least 2r-1.
   Successors with no odd factor are spaced at least geometrically. -/
private lemma charge (s : State a n l rs S) (L B : ℕ) (L3 : 3 ≤ L) (Ll : L ≤ l)
    (B3 : 3 ≤ B) (bm : ∀ p ∈ S, ∀ j : ℕ, p+1 = 2^j → B ≤ p) :
    ∑ p ∈ S, (1 / ((p:ℚ)+1)) ≤ (rs.map (w L)).sum + 4 / ((B:ℚ)-1) := by
  induction S using Finset.strongInductionOn generalizing n l rs B with
  | _ S ih =>
    have bq : 1 < (B:ℚ) := by exact_mod_cast (show 1 < B by omega)
    rcases S.eq_empty_or_nonempty with he | hs
    · rw [he,sum_empty]
      exact add_nonneg (wsum L3 s.roots) (by positivity)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ q ∈ S, p ≤ q := fun q hq => S.min'_le q hq
    have lp := (s.primes p hp).2
    obtain ⟨j,d,u,t,hj,fac,_,perm,hu,next⟩ := s.peel hp hmin
    have recu := fun b => ih _ (erase_ssubset hp) next b (by omega : L ≤ p+1)
    rw [← add_sum_erase _ _ hp, (perm.map _).sum_eq,List.map_append,List.sum_append]
    have pq : 1 < (p:ℚ) := by exact_mod_cast (show 1 < p by omega)
    have cost : 1 / ((p:ℚ)+1) + w L p ≤ 2 / ((p:ℚ)-1) := by
      have h1 : 1 / ((p:ℚ)+1) ≤ 1 / ((p:ℚ)-1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      exact (add_le_add h1 (show w L p ≤ 1 / ((p:ℚ)-1) from min_le_right _ _)).trans_eq (by ring)
    cases u with
    | nil =>
      have pow : p+1 = 2^j := by simpa [← hu] using fac
      have bp := bm p hp j pow
      have hn : ∀ q ∈ S.erase p, ∀ i : ℕ, q+1 = 2^i → 2*p+1 ≤ q := by
        intro q hq i qi
        have lt : p < q := lt_of_le_of_ne (hmin q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
        have ji : j < i := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 2) h
          omega
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i by omega)
        rw [pow_succ,← pow,← qi] at h2
        omega
      have h := recu (2*p+1) (by omega : 3 ≤ 2*p+1) hn
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,add_sub_cancel_right] at h
      simp only [List.map_nil,List.sum_nil]
      have a1 : 2 / ((p:ℚ)-1) ≤ 2 / ((B:ℚ)-1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by gcongr)
      have a2 : 4 / (2*(p:ℚ)) ≤ 2 / ((p:ℚ)-1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        linarith
      rw [show 4 / ((B:ℚ)-1) = 2 / ((B:ℚ)-1) + 2 / ((B:ℚ)-1) by ring]
      linarith only [a1,a2,cost,h]
    | cons r u =>
      have h := recu B B3 (fun q hq => bm q (mem_of_mem_erase hq))
      have hru : ∀ x ∈ r::u, Nat.Prime x := fun x hx =>
        s.roots _ (perm.mem_iff.mpr (List.mem_append_left _ hx))
      have rp := hru r (by simp)
      have rd : r ∣ d := by rw [← hu,List.prod_cons]; exact dvd_mul_right _ _
      have rle : r ≤ d := Nat.le_of_dvd (by
        by_contra! hd
        simp [Nat.eq_zero_of_le_zero hd] at fac) rd
      have j2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
      have rr : 2*r ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul j2 rle
      have pay : 2 / ((p:ℚ)-1) ≤ w L r := by
        have rq : 1 < (r:ℚ) := by exact_mod_cast rp.one_lt
        have rr' : 2*(r:ℚ) ≤ p+1 := by exact_mod_cast rr
        have lq : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
        apply le_min
        · exact div_le_div_of_nonneg_left (by norm_num) (by linarith)
            (by gcongr; omega)
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      simp only [List.map_cons,List.sum_cons] at h ⊢
      linarith [wsum (rs := u) L3 (fun x hx => hru _ (by simp [hx]))]

private lemma loss (S : Finset ℕ) :
    1 - (∏ p ∈ S, (p:ℚ)) / (∏ p ∈ S, ((p:ℚ)+1)) ≤
      ∑ p ∈ S, 1 / ((p:ℚ)+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,sum_insert hp,mul_div_mul_comm]
    have le : (∏ q ∈ S, (q:ℚ)) / (∏ q ∈ S, ((q:ℚ)+1)) ≤ 1 := by
      apply div_le_one_of_le₀ _ (prod_nonneg fun _ _ => by positivity)
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => by linarith)
    rw [show (p:ℚ)/(p+1) = 1-1/(p+1) by field_simp; ring]
    nlinarith [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1 / ((p:ℚ)+1))]

/- A strict deficit bounds the next prime independently of a. -/
private lemma horizon (ha : 64 ≤ a) (s : State a n l rs S) (good : n*(M+1) < rs.prod*M) :
    ∃ p ∈ S, p < cut n rs.prod rs.length := by
  by_contra! hn
  let L := max l (cut n rs.prod rs.length)
  have low (p : ℕ) (hp : p ∈ S) : L ≤ p := max_le (s.primes p hp).2 (hn p hp)
  have L3 : 3 ≤ L := le_trans s.low (le_max_left _ _)
  have high : State a n L rs S :=
    ⟨s.big,L3,s.roots,fun p hp => ⟨(s.primes p hp).1,low p hp⟩,s.eqn⟩
  have tail := charge high L L L3 le_rfl L3 (fun p hp _ _ => low p hp)
  have hl : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
  have hr : 0 < (rs.prod:ℚ) := by exact_mod_cast s.positive
  have hm : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by decide)
  have big : (M:ℚ) ≤ (2:ℚ)^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have denom : 0 < ∏ p ∈ S, ((p:ℚ)+1) := prod_pos fun _ _ => by positivity
  have eqn : ((2:ℚ)^a + 1)*n * (∏ p ∈ S, ((p:ℚ)+1)) =
      2^a * rs.prod * ∏ p ∈ S, (p:ℚ) := by
    have e := congrArg (fun x : ℕ => (x : ℚ)) s.eqn
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_prod] using e
  have frac : (∏ p ∈ S, (p:ℚ)) / (∏ p ∈ S, ((p:ℚ)+1)) ≤
      (n:ℚ)*(M+1)/(rs.prod*M) := by
    calc
      _ = ((2:ℚ)^a + 1)*n / (2^a * rs.prod) :=
        (div_eq_div_iff denom.ne' (by positivity)).mpr (by rw [mul_comm]; exact eqn.symm)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (n:ℚ)*rs.prod)]
  have bound : 1 - (n:ℚ)*(M+1)/(rs.prod*M) ≤
      (2*(rs.length:ℚ)+4) / ((L:ℚ)-1) := by
    calc
      _ ≤ _ := (sub_le_sub_left frac 1).trans ((loss S).trans tail)
      _ ≤ _ := (add_le_add (wcap L rs) le_rfl).trans_eq (by ring)
  have exactGap : rs.prod*M*(2*rs.length+4) < (L-1)*(rs.prod*M - n*(M+1)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt good)).mp
    have := le_max_right l (cut n rs.prod rs.length)
    unfold cut at this
    change _ < max l (cut n rs.prod rs.length) - 1
    unfold cut
    omega
  have strict : (rs.prod:ℚ)*M*(2*rs.length+4) <
      ((L:ℚ)-1)*(rs.prod*M - (n:ℚ)*(M+1)) := by
    have h := Nat.cast_lt (α := ℚ) |>.mpr exactGap
    rw [Nat.cast_mul (L-1),Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sub good.le] at h
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
    exact h
  have g := (le_div_iff₀ (by linarith : 0 < (L:ℚ)-1)).mp bound
  field_simp at g
  linarith only [strict,g]

private def feasible (ban : List ℕ) (n l r : ℕ) : Prop :=
  ∃ (a : ℕ) (S : Finset ℕ), 64 ≤ a ∧ 3 ≤ l ∧
    (∀ p ∈ S, Nat.Prime p ∧ l ≤ p ∧ p ∉ ban) ∧
    (2^a+1)*n*(∏ p ∈ S, (p+1)) = 2^a*r*∏ p ∈ S, p

private lemma advance (ban : List ℕ) (n l : ℕ) (r : List ℕ) (hr : ∀ q ∈ r, Nat.Prime q)
    (hf : feasible ban n l r.prod) :
    n < r.prod ∧
    (n*(M+1) < r.prod*M →
      ∃ p j d : ℕ, l ≤ p ∧ p < cut n r.prod r.length ∧
        p.Prime ∧ p ∉ ban ∧ 0 < j ∧ p+1 = 2^j*d ∧ d ∣ r.prod ∧
        feasible ban (n*2^j) (p+1) (p*(r.prod/d))) := by
  obtain ⟨a,S,ha,hl,hp,eq⟩ := hf
  have s : State a n l r S :=
    ⟨by omega,hl,hr,fun p h => ⟨(hp p h).1,(hp p h).2.1⟩,eq⟩
  refine ⟨s.less,?_⟩
  intro margin
  obtain ⟨q,hq,hlt⟩ := horizon ha s margin
  have hs : S.Nonempty := ⟨q,hq⟩
  let p := S.min' hs
  have h := S.min'_mem hs
  have hmin : ∀ x ∈ S, p ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨j,d,u,t,hj,fac,hd,perm,hu,next⟩ := s.peel h hmin
  obtain ⟨pp,lp,out⟩ := hp p h
  refine ⟨p,j,d,lp,(hmin q hq).trans_lt hlt,pp,out,hj,fac,hd,
    a,S.erase p,ha,next.low,?_,?_⟩
  · intro x hx
    exact ⟨(next.primes x hx).1,(next.primes x hx).2,(hp x (mem_of_mem_erase hx)).2.2⟩
  · have pos := Nat.pos_of_dvd_of_pos hd s.positive
    rw [perm.prod_eq,List.prod_append,hu,Nat.mul_div_cancel_left _ pos]
    exact next.eqn

def H1 : Prop :=
  (∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p ∧ p ≠ 2) →
      (∃ b : ℕ, (∏ p ∈ Q, (p+1)) ∣ 2^b * ∏ p ∈ Q, p) →
      let x := ∏ p ∈ Q, (1 + 1 / (p : ℚ))
      x < 2 → 1 / 17645000000 < 2 - x) ∧
  ∀ F : ℕ → ℕ → ℕ → Prop,
    (∀ (n l : ℕ) (r : List ℕ), (∀ q ∈ r, Nat.Prime q) → F n l r.prod →
      let m := 2^64
      n < r.prod ∧ (3 < l → ∃ q ∈ r, q = 3 ∨ q%3 = 2 ∧ q%4 = 1) ∧
      (n*(m+1) < r.prod*m →
        ∃ p j d : ℕ, l ≤ p ∧ p < r.prod*m*(2*r.length+4)/(r.prod*m-n*(m+1))+2 ∧
          p.Prime ∧ p ∉ [79,157,313,5] ∧ 0 < j ∧ p+1 = 2^j*d ∧ d ∣ r.prod ∧
          F (n*2^j) (p+1) (p*(r.prod/d)))) →
    ¬ F (2^24) 74 [73,31,23,13,5,5].prod

def H2 : Prop :=
  ((∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p ∧ p%3 = 1) →
      (∀ p ∈ U, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ U) →
      (∀ p ∈ U, ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q^2 ∣ p+1) →
      (∀ q : ℕ, q.Prime → q ≠ 2 → ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p = r) →
      let x := ∏ p ∈ U, (((p : ℚ)+1)/p)
      x < 14/10 ∧ (x < 5/4 → x < 1247/1000)) ∧
    (∀ (P : Finset ℕ) (z t : ℕ), z.Prime → 1269 ≤ z →
      (3 ≤ t ∧ (6 ≤ t → z < 39100000000) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2^(2^t)+1 → q%3 = 2 → q = z) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
        q ∣ (2^(2^t)+1)*(∏ p ∈ P, (p+1)) → q ∈ P) ∧
      ∀ p ∈ P, ∀ q ∈ P, p%3 = 2 → q%3 = 2 → p = q) →
      z = 65537 ∨ z = 167772161)) ∧
  ∀ F : ℕ → ℕ → ℕ → Prop,
    (∀ (n l : ℕ) (r : List ℕ), (∀ q ∈ r, Nat.Prime q) → F n l r.prod →
      let m := 2^64
      n < r.prod ∧ (3 < l → ∃ q ∈ r, q = 3 ∨ q%3 = 2 ∧ q%4 = 1) ∧
      (n*(m+1) < r.prod*m →
        ∃ p j d : ℕ, l ≤ p ∧ p < r.prod*m*(2*r.length+4)/(r.prod*m-n*(m+1))+2 ∧
          p.Prime ∧ p ∉ [79,157,313,5] ∧ 0 < j ∧ p+1 = 2^j*d ∧ d ∣ r.prod ∧
          F (n*2^j) (p+1) (p*(r.prod/d)))) →
    ¬ F (2^40) 824 [823,367,127,37,31,5,5].prod ∧
    ¬ F (2^45) 1280 [1279,367,127,103,37,31,5].prod

def H3 : Prop :=
  ((∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p ∧ p ≠ 2) →
      (∃ b : ℕ, (∏ p ∈ Q, (p+1)) ∣ 2^b * ∏ p ∈ Q, p) →
      let x := ∏ p ∈ Q, (1 + 1 / (p : ℚ))
      x < 2 → 1 / 17645000000 < 2 - x) →
    (∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p ∧ p%3 = 1) →
      (∀ p ∈ U, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ U) →
      (∀ p ∈ U, ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q^2 ∣ p+1) →
      (∀ q : ℕ, q.Prime → q ≠ 2 → ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p = r) →
      let x := ∏ p ∈ U, (((p : ℚ)+1)/p)
      x < 14/10 ∧ (x < 5/4 → x < 1247/1000)) →
    ∀ (P : Finset ℕ) (a z e : ℕ), 4 ≤ a → z.Prime → z ≠ 2 → 2 ≤ e → e ≤ 4 →
      (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ z) →
      (2^a+1)*(z^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p →
      1269 ≤ z →
      let t := padicValNat 2 a
      3 ≤ t ∧ (6 ≤ t → z < 39100000000) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2^(2^t)+1 → q%3 = 2 → q = z) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
        q ∣ (2^(2^t)+1)*(∏ p ∈ P, (p+1)) → q ∈ P) ∧
      ∀ p ∈ P, ∀ q ∈ P, p%3 = 2 → q%3 = 2 → p = q) ∧
  ∀ F : ℕ → ℕ → ℕ → Prop,
    (∀ (n l : ℕ) (r : List ℕ), (∀ q ∈ r, Nat.Prime q) → F n l r.prod →
      let m := 2^64
      n < r.prod ∧ (3 < l → ∃ q ∈ r, q = 3 ∨ q%3 = 2 ∧ q%4 = 1) ∧
      (n*(m+1) < r.prod*m →
        ∃ p j d : ℕ, l ≤ p ∧ p < r.prod*m*(2*r.length+4)/(r.prod*m-n*(m+1))+2 ∧
          p.Prime ∧ p ∉ [79,157,313,5] ∧ 0 < j ∧ p+1 = 2^j*d ∧ d ∣ r.prod ∧
          F (n*2^j) (p+1) (p*(r.prod/d)))) →
    ¬ F (2^40) 824 [823,367,127,37,31,5,5].prod →
    ¬ F (2^45) 1280 [1279,367,127,103,37,31,5].prod →
    ¬ F (2^26) 104 [103,37,31,23,5,5].prod ∧ ¬ F (2^19) 32 [31,19,13,3,5,5].prod ∧
    ¬ F (2^24) 62 [61,37,23,13,5,5].prod

def H4 : Prop :=
  let F (b : List ℕ) (n l r : ℕ) := ∃ (a : ℕ) (S : Finset ℕ), 64 ≤ a ∧ 3 ≤ l ∧
    (∀ p ∈ S, Nat.Prime p ∧ l ≤ p ∧ p ∉ b) ∧
    (2^a+1)*n*(∏ p ∈ S, (p+1)) = 2^a*r*∏ p ∈ S, p
  let W := F [79,157,313,5]
  (∀ (b : List ℕ) (n l : ℕ) (r : List ℕ), (∀ q ∈ r, Nat.Prime q) → F b n l r.prod →
      let m := 2^64
      n < r.prod ∧
      (n*(m+1) < r.prod*m →
        ∃ p j d : ℕ, l ≤ p ∧ p < r.prod*m*(2*r.length+4)/(r.prod*m-n*(m+1))+2 ∧
          p.Prime ∧ p ∉ b ∧ 0 < j ∧ p+1 = 2^j*d ∧ d ∣ r.prod ∧
          F b (n*2^j) (p+1) (p*(r.prod/d)))) →
  (∀ (n l : ℕ) (r : List ℕ), (∀ q ∈ r, Nat.Prime q) → W n l r.prod →
    3 < l → ∃ q ∈ r, q = 3 ∨ q%3 = 2 ∧ q%4 = 1) ∧
  (¬ W (2^24) 74 [73,31,23,13,5,5].prod →
    ¬ W (2^26) 104 [103,37,31,23,5,5].prod →
    ¬ W (2^19) 32 [31,19,13,3,5,5].prod →
    ¬ W (2^24) 62 [61,37,23,13,5,5].prod →
    (∀ (P : Finset ℕ) (a : ℕ), 4 ≤ a → (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) →
      (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*∏ p ∈ P, p → a = 6 ∨ a = 18) ∧
    (∀ (P : Finset ℕ) (a z e : ℕ), 4 ≤ a → z.Prime → z ≠ 2 → 2 ≤ e → e ≤ 4 →
      (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ z) →
      (2^a+1)*(z^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p →
      (z < 1269 ∨ z = 65537 ∨ z = 167772161) → a = 6 ∨ a = 18))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨gap,c73⟩ ⟨⟨modGap,sieve⟩,deep⟩ ⟨bound,middle⟩ h4
  obtain ⟨available,completeCases⟩ := h4 advance
  let W := feasible [79,157,313,5]
  have step (n l : ℕ) (r : List ℕ) (hr : ∀ q ∈ r, Nat.Prime q) (hw : W n l r.prod) :
      n < r.prod ∧ (3 < l → ∃ q ∈ r, q = 3 ∨ q%3 = 2 ∧ q%4 = 1) ∧
      (n*(M+1) < r.prod*M →
        ∃ p j d : ℕ, l ≤ p ∧ p < cut n r.prod r.length ∧
          p.Prime ∧ p ∉ [79,157,313,5] ∧ 0 < j ∧ p+1 = 2^j*d ∧ d ∣ r.prod ∧
          W (n*2^j) (p+1) (p*(r.prod/d))) := by
    obtain ⟨lt,next⟩ := advance [79,157,313,5] n l r hr hw
    exact ⟨lt,available n l r hr hw,next⟩
  obtain ⟨c823,c1279⟩ := deep W step
  obtain ⟨c103,c31,c61⟩ := middle W step c823 c1279
  obtain ⟨free,small⟩ := completeCases (c73 W step) c103 c31 c61
  have large (P : Finset ℕ) (a z e : ℕ) (ha : 4 ≤ a) (hz : z.Prime) (hz2 : z ≠ 2)
      (lo : 2 ≤ e) (hi : e ≤ 4) (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ z)
      (eq : (2^a+1)*(z^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
      (high : 1269 ≤ z) : z = 65537 ∨ z = 167772161 :=
    sieve P z (padicValNat 2 a) hz high
      (bound gap modGap P a z e ha hz hz2 lo hi hp eq high)
  refine fun S e a ha hp ho he eq _ hr => ?_
  have hn (p : ℕ) (h : p ∈ S) : p ≠ 2 := by
    rintro rfl
    exact (ho 2 h).not_two_dvd_nat dvd_rfl
  have simple (p : ℕ) (h : p ∈ S) (out : p ∉ S.filter fun q => 2 ≤ e q) : p ^ e p = p := by
    have hl := he p h
    have hu : ¬2 ≤ e p := fun h2 => out (mem_filter.mpr ⟨h,h2⟩)
    rw [show e p = 1 from le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hu)) hl, pow_one]
  rcases hr with empty | ⟨z,hz,ez⟩
  · have one (p : ℕ) (h : p ∈ S) : p ^ e p = p := by
      exact simple p h (by simp [empty])
    have h1 : (∏ p ∈ S, (p^e p+1)) = ∏ p ∈ S, (p+1) :=
      prod_congr rfl fun p h => by rw [one p h]
    have h2 : (∏ p ∈ S, p^e p) = ∏ p ∈ S, p := prod_congr rfl one
    rw [h1,h2] at eq
    exact free S a ha (fun p h => ⟨hp p h,hn p h⟩) eq
  · have hmem : z ∈ S := (mem_filter.mp (show z ∈ S.filter (fun p => 2 ≤ e p) by
      rw [hz]; exact mem_singleton_self _)).1
    have one (p : ℕ) (h : p ∈ S.erase z) : p ^ e p = p := by
      obtain ⟨ne,hp'⟩ := mem_erase.mp h
      exact simple p hp' (by simpa only [hz,mem_singleton] using ne)
    have h1 : (∏ p ∈ S.erase z, (p^e p+1)) = ∏ p ∈ S.erase z, (p+1) :=
      prod_congr rfl fun p h => by rw [one p h]
    have h2 : (∏ p ∈ S.erase z, p^e p) = ∏ p ∈ S.erase z, p := prod_congr rfl one
    rw [← mul_prod_erase S (fun p => p^e p+1) hmem,
      ← mul_prod_erase S (fun p => p^e p) hmem,h1,h2,← mul_assoc,← mul_assoc] at eq
    have facts : ∀ p ∈ S.erase z, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ z := by
      intro p h
      obtain ⟨ne,hp'⟩ := mem_erase.mp h
      exact ⟨hp p hp',hn p hp',ne⟩
    have limits : 2 ≤ e z ∧ e z ≤ 4 := by
      rcases ez with h | h | h <;> rw [h] <;> decide
    have hzP := hp z hmem
    have hz2 := hn z hmem
    apply small (S.erase z) a z (e z) ha hzP hz2 limits.1 limits.2 facts eq
    rcases lt_or_ge z 1269 with low | high
    · exact .inl low
    exact .inr (large (S.erase z) a z (e z) ha hzP hz2 limits.1 limits.2 facts eq high)

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H1_R1
