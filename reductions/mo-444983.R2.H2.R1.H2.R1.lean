import OMAReductions.R_mo_444983_R2_H2_R1

/-!
Source: https://mathoverflow.net/questions/444983
Credit: @djinyus. Based on @qtyan0721's layer law (PR 283548)
and the connected windows of @mariebks and @qtyan0721.

H1 asks for the triangular transfer from deletions to extensions.
H2 is a one-diagram expansion at fixed truncated labels. The intended
L is the signed factorial-scaled log coefficient of the deletion series.
G collects gap-only terms after removing an affine function. A mark z
contributes a full term at z and a missing-tail correction indexed by
the opposite gap. U records overlaps of two tails at the same mark,
V windows containing both marks. The latter terms see shorter clips.
We prove that the clips match using transport of arbitrary gap statistics.

In particular H2 uses the two opposite gaps even when the marks agree.
The negative middle-gap term of the target is derived, not assumed.
-/

namespace OMA.R_mo_444983_R2_H2_R1_H2_R1
open Finset OMA.S_mo_444983

def H1 : Prop :=
  let A (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k, c i.succ ≤ c i.castSucc ∧
      (c i.castSucc).cells.card = (c i.succ).cells.card + 1}.ncard
  ∃ c : ℕ → ℕ → ℕ, ∀ D n, ext D n = A D n + ∑ i ∈ range n, c n i * A D i

def H2 : Prop :=
  let A (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k, c i.succ ≤ c i.castSucc ∧
      (c i.castSucc).cells.card = (c i.succ).cells.card + 1}.ncard
  let W (p : ℕ → ℕ) :=
    List.replicate (p 2) 1 ++ [p 0] ++ List.replicate (p 3) 1 ++ [p 1] ++ List.replicate (p 4) 1
  let R (p : ℕ → ℕ) :=
    let l := (W p).zipIdx.flatMap fun (v,j) => List.replicate v (j%2)
    (l.zipIdx.filter (fun q => q.1 == 0)).map fun q => (l.drop q.2).count 1
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  ∀ f : ℕ → ℕ → ℕ → ℤ,
    (∀ z i, f z z i=I i z) →
    (∀ z k i, z ≤ k → f z (k+1) i=∑ j ∈ range (k+1), if k < i+j then f z k j else 0) →
    ∀ s x y m : ℕ, 3 ≤ s → 2 ≤ x → x ≤ y → y ≤ s →
    let B (z : ℕ) := ∑ i ∈ range (s+1), f z s i
    ∃ (L : (Fin (s+2) → ℕ) → ℤ) (G : ℕ → ℤ) (T : ℕ → ℕ → ℤ)
      (U V : ℕ → ℕ → ℕ → ℤ),
    G s = B 1 ∧ (∀ k > s, G k = 0) ∧
    (∀ z, T z s = B z * (-1:ℤ)^(z+1)) ∧ (∀ z k, s < k → T z k = 0) ∧
    let P (p : ℕ → ℕ) :=
      let a := p 2
      let b := p 3
      let c := p 4
      let pair (z i j : ℕ) := U z (min (min i j) (s-z-1)) (min (max i j) (s-z-1))
      let cut (i : ℕ) := min i (s+1-(x+y))
      pair x a b + pair y b c +
        V (cut (if x=y then min a c else a)) (cut b) (cut (if x=y then max a c else c))
    ∀ (D : YoungDiagram) (p : ℕ → ℕ),
      (R p = D.rowLens ∨ R p = D.transpose.rowLens) → Even (W p).length →
      (W p).length = m → 2 ≤ p 0 → p 0 ≤ p 1 → min (p 0) s = x → min (p 1) s = y →
      L (fun i => A D i.val) =
        G (p 2+2) + G (p 3+2) + G (p 4+2) +
        T x (p 0) + T y (p 1) + T x (p 0+p 4+1) + T y (p 1+p 2+1) + P p

theorem invert {s : ℕ} (a b : ℕ → ℕ) (w : ℕ → ℕ → ℕ)
    (same : ∀ k ≤ s+1, a k + ∑ i ∈ range k, w k i * a i =
      b k + ∑ i ∈ range k, w k i * b i) :
    (fun i : Fin (s+2) => a i.val) = (fun i => b i.val) := by
  have eq (k : ℕ) (hk : k ≤ s+1) : a k = b k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have t := same k hk
      have u : (∑ i ∈ range k, w k i * a i) = ∑ i ∈ range k, w k i * b i :=
        sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)]
      omega
  exact funext fun i => eq i (by omega)

theorem at_edge {s a b : ℕ} (F : ℕ → ℤ) (van : ∀ k > s, F k = 0)
    (e : min a s = min b s) :
    F a - F b = F s * ((if s=a then 1 else 0) - (if s=b then 1 else 0)) := by
  rcases lt_trichotomy a s with h|rfl|h
  · have : a=b := by omega
    simp [this]
  · rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl|hb
    · simp
    · simp [hb.ne, van b hb]
  · rw [van a h]
    rcases eq_or_lt_of_le (show s ≤ b by omega) with rfl|hb
    · simp [h.ne]
    · simp [hb.ne,h.ne,van b hb]

theorem clipped {s a b x i j : ℕ}
    (l : min a s=x) (r : min b s=x)
    (same : ∀ k < s, (if k=a+i+1 then (1:ℤ) else 0) = (if k=b+j+1 then 1 else 0)) :
    min i (s-x-1) = min j (s-x-1) := by
  by_cases e : a+i+1 < s
  · have t := same _ e
    split_ifs at t <;> omega
  by_cases f : b+j+1 < s
  · have t := same _ f
    split_ifs at t <;> omega
  omega

theorem hist {s : ℕ} (p q : ℕ → ℕ) (F : ℕ → ℤ) (van : ∀ k ≥ s, F k = 0)
    (same : ∀ k < s,
      (if k=p 2+2 then (1:ℤ) else 0)+(if k=p 3+2 then 1 else 0)+(if k=p 4+2 then 1 else 0) =
      (if k=q 2+2 then 1 else 0)+(if k=q 3+2 then 1 else 0)+(if k=q 4+2 then 1 else 0)) :
    F (p 2+2)+F (p 3+2)+F (p 4+2)=F (q 2+2)+F (q 3+2)+F (q 4+2) := by
  let I := fun k i : ℕ => if k=i then (1:ℤ) else 0
  have rep (i : ℕ) : (∑ k ∈ range s, F k * I k i) = F i := by
    by_cases h : i < s
    · simp [I,mul_ite,h]
    · simp [I,mul_ite,h,van i (by omega)]
  have t := sum_congr (show range s = range s from rfl)
    (f := fun k => F k*(I k (p 2+2)+I k (p 3+2)+I k (p 4+2)))
    (g := fun k => F k*(I k (q 2+2)+I k (q 3+2)+I k (q 4+2)))
    (fun k h => congrArg (F k * ·) (same k (mem_range.mp h)))
  simpa only [mul_add,sum_add_distrib,rep] using t

theorem pair_eq {a b c d : ℕ} (same : ∀ F : ℕ → ℤ, F a + F b = F c + F d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have t := same (fun i => (i : ℤ))
  have h := same (fun i => if i=a then 1 else 0)
  split_ifs at h <;> omega

set_option maxHeartbeats 1300000 in
theorem match_core :
  let I (s u : ℕ) : ℤ := if s=u then 1 else 0
  ∀ (s x y : ℕ) (p q : ℕ → ℕ), 3 ≤ s → 2 ≤ x → x ≤ y → y ≤ s →
    (∀ k < s, I k (p 2+2)+I k (p 3+2)+I k (p 4+2) =
      I k (q 2+2)+I k (q 3+2)+I k (q 4+2)) →
    (if x=y then min (p 3) (s-x-1) = min (q 3) (s-x-1)
     else min (p 4) (s-x-1) = min (q 4) (s-x-1) ∧
       min (p 2) (s-y-1) = min (q 2) (s-y-1)) →
    ∀ U V : ℕ → ℕ → ℕ → ℤ,
    let P (p : ℕ → ℕ) :=
      let a := p 2
      let b := p 3
      let c := p 4
      let pair (z i j : ℕ) := U z (min (min i j) (s-z-1)) (min (max i j) (s-z-1))
      let cut (i : ℕ) := min i (s+1-(x+y))
      pair x a b + pair y b c +
        V (cut (if x=y then min a c else a)) (cut b) (cut (if x=y then max a c else c))
    P p = P q := by
  intro I s x y p q hs hx hxy hy gaps knows U V P
  have transport (t : ℕ) (ht : t+2 ≤ s) (F : ℕ → ℤ) :
      F (min (p 2) t) + F (min (p 3) t) + F (min (p 4) t) =
      F (min (q 2) t) + F (min (q 3) t) + F (min (q 4) t) := by
    let J (k : ℕ) := F (min (k-2) t) - F t
    have zero (k : ℕ) (hk : k ≥ s) : J k = 0 := by
      unfold J
      rw [min_eq_right (by omega),sub_self]
    have h := hist p q J zero gaps
    simp only [J,Nat.add_sub_cancel] at h
    omega
  have pair (z i j u v : ℕ)
      (h : (min i (s-z-1)=min u (s-z-1) ∧ min j (s-z-1)=min v (s-z-1)) ∨
           (min i (s-z-1)=min v (s-z-1) ∧ min j (s-z-1)=min u (s-z-1))) :
      U z (min (min i j) (s-z-1)) (min (max i j) (s-z-1)) =
      U z (min (min u v) (s-z-1)) (min (max u v) (s-z-1)) := by
    clear knows
    rcases h with h|h <;> congr 1 <;> omega
  by_cases same : x=y
  · rw [if_pos same] at knows
    have ends : ∀ F : ℕ → ℤ, F (min (p 2) (s-x-1)) + F (min (p 4) (s-x-1)) =
        F (min (q 2) (s-x-1)) + F (min (q 4) (s-x-1)) := by
      intro F
      have h := transport (s-x-1) (by omega) F
      rw [knows] at h
      omega
    have vm : min (p 3) (s+1-(x+y)) = min (q 3) (s+1-(x+y)) := by omega
    have both := pair_eq ends
    have vl : min (min (p 2) (p 4)) (s+1-(x+y)) = min (min (q 2) (q 4)) (s+1-(x+y)) := by
      rcases both with h|h <;> omega
    have vr : min (max (p 2) (p 4)) (s+1-(x+y)) = min (max (q 2) (q 4)) (s+1-(x+y)) := by
      rcases both with h|h <;> omega
    simp only [P, if_pos same,vm,vl,vr]
    rw [← same]
    rcases both with ⟨l,r⟩|⟨l,r⟩
    · rw [pair x (p 2) (p 3) (q 2) (q 3) (Or.inl ⟨l,knows⟩),
          pair x (p 3) (p 4) (q 3) (q 4) (Or.inl ⟨knows,r⟩)]
    · rw [pair x (p 2) (p 3) (q 3) (q 4) (Or.inr ⟨l,knows⟩),
          pair x (p 3) (p 4) (q 2) (q 3) (Or.inr ⟨knows,r⟩),add_comm (U x _ _) (U x _ _)]
  · rw [if_neg same] at knows
    obtain ⟨right,left⟩ := knows
    have ab : ∀ F : ℕ → ℤ, F (min (p 2) (s-x-1)) + F (min (p 3) (s-x-1)) =
        F (min (q 2) (s-x-1)) + F (min (q 3) (s-x-1)) := by
      intro F
      have h := transport (s-x-1) (by omega) F
      rw [right] at h
      omega
    have r : min (p 4) (s-y-1) = min (q 4) (s-y-1) := by omega
    have mid : min (p 3) (s-y-1) = min (q 3) (s-y-1) := by
      have h := transport (s-y-1) (by omega) (fun i => (i : ℤ))
      rw [left,r] at h
      omega
    have vl : min (p 2) (s+1-(x+y)) = min (q 2) (s+1-(x+y)) := by omega
    have vm : min (p 3) (s+1-(x+y)) = min (q 3) (s+1-(x+y)) := by omega
    have vr : min (p 4) (s+1-(x+y)) = min (q 4) (s+1-(x+y)) := by omega
    simp only [P, if_neg same,vm,vl,vr]
    rw [pair x (p 2) (p 3) (q 2) (q 3) (pair_eq ab),
        pair y (p 3) (p 4) (q 3) (q 4) (Or.inl ⟨mid,r⟩)]

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_mo_444983_R2_H2_R1.H2 := by
  intro transfer law
  have overlap := match_core
  delta OMA.R_mo_444983_R2_H2_R1.H2
  intro W R I Q f init step D E p q s rp rq even len hp po hq qo hs eq e0 e1 prev B x y u v
  let A (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0 = D ∧ ∀ i : Fin k, c i.succ ≤ c i.castSucc ∧
      (c i.castSucc).cells.card = (c i.succ).cells.card + 1}.ncard
  obtain ⟨w,hw⟩ := transfer
  have inv := invert (s := s) (A D) (A E) w
    (fun k hk => (hw D k).symm.trans ((eq k hk).trans (hw E k)))
  have hx : 2 ≤ x := by unfold x; omega
  have hxy : x ≤ y := by unfold x y; omega
  have hy : y ≤ s := min_le_right _ _
  have px : min (p 0) s = x := rfl
  have py : min (p 1) s = y := rfl
  have qx : min (q 0) s = x := e0.symm
  have qy : min (q 1) s = y := e1.symm
  obtain ⟨L,G,T,U,V,gs,g0,ts,t0,rep⟩ := law f init step s x y (W p).length hs hx hxy hy
  have d := rep D p rp even rfl hp po px py
  have e := rep E q rq (len ▸ even) len.symm hq qo qx qy
  have same := d.symm.trans ((congrArg L inv).trans e)
  have gaps (k) (hk : k < s) := congrArg Prod.fst (prev k hk)
  let H := fun k => if k < s then G k else 0
  have vanish (k) (h : s ≤ k) : H k = 0 := if_neg (by omega)
  have recG (k) : G k = H k + B 1 * I s k := by
    unfold H I
    rcases lt_trichotomy k s with h|rfl|h
    · simp [h,h.ne']
    · simp [gs,B]
    · simp [h.not_gt,h.ne,g0 k h]
  have deltaG : G (p 2+2)+G (p 3+2)+G (p 4+2) - (G (q 2+2)+G (q 3+2)+G (q 4+2)) =
      B 1*((Q p s).1-(Q q s).1) := by
    simp only [recG,Q]
    linear_combination hist p q H vanish gaps
  have hx0 (k : ℕ) (h : k < s) : I k (p 0) = I k (q 0) := by
    unfold I
    split_ifs <;> omega
  have hy0 (k : ℕ) (h : k < s) : I k (p 1) = I k (q 1) := by
    unfold I
    split_ifs <;> omega
  have edge (z a b : ℕ) (h : min a s = min b s) :
      T z a - T z b = B z * (-1:ℤ)^(z+1) * (I s a - I s b) :=
    (at_edge (T z) (t0 z) h).trans (by rw [ts])
  have ex := edge x _ _ e0
  have ey := edge y _ _ e1
  by_cases both : x=y ∧ x<s
  · have eqp : p 0=p 1 := by omega
    have eqq : q 0=q 1 := by omega
    have ax : p 0=x := by omega
    have bx : q 0=x := by omega
    have hmid (k) (hk : k < s) : I k (p 0+p 3+1) = I k (q 0+q 3+1) := by
      have hh := congrArg (fun t => t.2.1) (prev k hk)
      simp only [Q,if_pos eqp,if_pos eqq] at hh
      have := hx0 k hk
      omega
    have mid := clipped px qx hmid
    have core := overlap s x y p q hs hx hxy hy gaps (by rw [if_pos both.1]; exact mid) U V
    have em := edge x (p 0+p 3+1) (q 0+q 3+1) (by omega)
    let J := fun k => T x (x+k-1)
    have j0 : ∀ k ≥ s, J k = 0 := fun k hk => t0 x _ (by omega)
    have jt := hist p q J j0 gaps
    have simpJ (d : ℕ) : J (d+2) = T x (x+d+1) := by
      unfold J
      rw [show x+(d+2)-1=x+d+1 by omega]
    simp only [simpJ] at jt
    rw [core] at same
    have yy := both.1.symm
    simp only [Q] at deltaG
    simp only [← eqp,← eqq,yy] at same
    simp only [ax,bx] at same em
    simp only [u,v,if_pos both,Q,if_pos eqp,if_pos eqq]
    simp only [← eqp,← eqq,yy]
    simp only [ax,bx]
    linear_combination same - deltaG - jt + em
  · have form (r : ℕ → ℕ) (rx : min (r 0) s=x) (ry : min (r 1) s=y)
        (k : ℕ) (hk : k ≤ s) :
        (Q r k).2 = (I k (r 0)+I k (r 0+r 4+1), I k (r 1)+I k (r 1+r 2+1)) := by
      by_cases h : r 0=r 1
      · have big : s ≤ r 0 := by omega
        have z (j : ℕ) : I k (r 1+j+1) = 0 := if_neg (by omega)
        simp only [Q,h,if_true,z]
      · simp only [Q,if_neg h]
    have tails (k) (hk : k < s) :
        I k (p 0+p 4+1) = I k (q 0+q 4+1) ∧ I k (p 1+p 2+1) = I k (q 1+q 2+1) := by
      have t := congrArg Prod.snd (prev k hk)
      rw [form p px py k hk.le,form q qx qy k hk.le,hx0 k hk,hy0 k hk] at t
      simpa only [Prod.mk.injEq,add_right_inj] using t
    have lc := clipped px qx (i := p 4) (j := q 4) (fun k hk => (tails k hk).1)
    have la := clipped py qy (i := p 2) (j := q 2) (fun k hk => (tails k hk).2)
    have core := overlap s x y p q hs hx hxy hy gaps (by
      split
      · omega
      · exact ⟨lc,la⟩) U V
    rw [core] at same
    have left := edge x (p 0+p 4+1) (q 0+q 4+1) (by omega)
    have right := edge y (p 1+p 2+1) (q 1+q 2+1) (by omega)
    rw [form p px py s le_rfl,form q qx qy s le_rfl]
    simp only [u,v,if_neg both]
    linear_combination same - deltaG - ex - ey - left - right

end OMA.R_mo_444983_R2_H2_R1_H2_R1
