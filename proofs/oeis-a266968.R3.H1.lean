import OMAReductions.R_oeis_a266968_R3

namespace MixedMasks
open OMA.S_oeis_a266968

-- Build a tree of triangular numbers relative to the leftmost value.
private def tri (i : ℕ) := i * (i+1) / 2

private def tree : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, i =>
    let j := i + 2^d
    tree d i ||| (tree d j <<< (tri j - tri i))

private abbrev Masks := ℕ × ℕ
private def extend (M : Masks) (f : ℕ → ℕ) : ℕ → Masks
  | 0 => (0,0)
  | k+1 =>
    let r := extend M f k
    let a := M.1 <<< f k
    (r.1 ||| a, r.2 ||| (M.2 <<< f k) ||| (r.1 &&& a))

private def cubes := extend (tree 12 1 <<< 1, 0) (fun i => (i+1)^3) 203
private def fourths := extend cubes (fun i => i^4) 54
private def finalMasks := extend fourths (fun i => i^5) 25

private def exceptions : List ℕ := [2,6,7,14,21,22,26,41,51,184,189,206,225,229,526,708]
private def bits : List ℕ → ℕ
  | [] => 0
  | i::l => (1 <<< i) ||| bits l

private def full : ℕ := (1 <<< 8388608) - 1
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem cover :
    (finalMasks.1 &&& (finalMasks.2 ||| bits exceptions) ||| 3) &&& full = full := by
  decide +kernel
-- The first mask promises one witness, the second two distinct witnesses.
private def Sound {α : Type} (M : Masks) (R : ℕ → α → Prop) : Prop :=
  ∀ n, (M.1.testBit n = true → ∃ u, R n u) ∧
    (M.2.testBit n = true → ∃ u v, u ≠ v ∧ R n u ∧ R n v)

private def step {α : Type} (R : ℕ → α → Prop) (f : ℕ → ℕ) (k n : ℕ)
    (u : ℕ × α) : Prop := u.1 < k ∧ ∃ m, m + f u.1 = n ∧ R m u.2

private theorem extend_sound {α : Type} {R : ℕ → α → Prop} {M : Masks}
    (h : Sound M R) (f : ℕ → ℕ) (k : ℕ) : Sound (extend M f k) (step R f k) := by
  induction k with
  | zero => intro n; simp [extend]
  | succ k ih =>
    intro n
    have old {u} (hu : step R f k n u) : step R f (k+1) n u :=
      ⟨Nat.lt_succ_of_lt hu.1, hu.2⟩
    have new {a} (hl : f k ≤ n) (ha : R (n-f k) a) : step R f (k+1) n (k,a) :=
      ⟨Nat.lt_succ_self _, _, Nat.sub_add_cancel hl, ha⟩
    simp only [extend, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (ho | ⟨hl,ha⟩)
      · obtain ⟨u,hu⟩ := (ih n).1 ho
        exact ⟨u,old hu⟩
      · obtain ⟨a,hra⟩ := (h _).1 ha
        exact ⟨_,new hl hra⟩
    · rintro ((ho | ⟨hl,ha⟩) | ⟨ho,hl,ha⟩)
      · obtain ⟨u,v,ne,hu,hv⟩ := (ih n).2 ho
        exact ⟨u,v,ne,old hu,old hv⟩
      · obtain ⟨a,b,ne,hra,hrb⟩ := (h _).2 ha
        exact ⟨(k,a),(k,b),fun e => ne (congrArg Prod.snd e),new hl hra,new hl hrb⟩
      · obtain ⟨u,hu⟩ := (ih n).1 ho
        obtain ⟨a,hra⟩ := (h _).1 ha
        exact ⟨u,(k,a),fun e => hu.1.ne (congrArg Prod.fst e),old hu,new hl hra⟩

private theorem tree_sound (d i n : ℕ) (hi : 0 < i) (h : (tree d i).testBit n = true) :
    ∃ w, 0 < w ∧ tri w = tri i + n := by
  induction d generalizing i n with
  | zero =>
    simp [tree, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨i,hi,by omega⟩
  | succ d ih =>
    simp only [tree, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hl,h⟩
    · exact ih i n hi h
    obtain ⟨w,hw,eq⟩ := ih (i + 2^d) _ (Nat.add_pos_left hi _) h
    have le : tri i ≤ tri (i + 2^d) :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.succ_le_succ (Nat.le_add_right _ _)))
    exact ⟨w,hw,by omega⟩

private def base (n w : ℕ) := 0 < w ∧ tri w = n
private def relation := step (step (step base (fun i => (i+1)^3) 203)
    (fun i => i^4) 54) (fun i => i^5) 25

private theorem correct : Sound finalMasks relation := by
  have h : Sound (tree 12 1 <<< 1, 0) base := by
    intro n
    constructor
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨hl,ht⟩
      obtain ⟨w,hw,he⟩ := tree_sound 12 1 _ (by decide) ht
      rw [show tri 1 = 1 from rfl] at he
      exact ⟨w, hw, by omega⟩
    · simp
  exact extend_sound (extend_sound (extend_sound h _ _) _ _) _ _

private abbrev Quad := ℕ × ℕ × ℕ × ℕ
private def decode (u : Quad) : Quad := (u.1,u.2.1,u.2.2.1+1,u.2.2.2)

private theorem sound {n : ℕ} {u : Quad} (h : relation n u) :
    P n (decode u).1 (decode u).2.1 (decode u).2.2.1 (decode u).2.2.2 := by
  rcases h with ⟨_,m,rfl,_,a,rfl,_,b,rfl,hw,rfl⟩
  refine ⟨Nat.succ_pos _,hw,?_⟩
  simp only [decode, tri]
  ac_rfl

private theorem bit_mem (n : ℕ) (l : List ℕ) (h : (bits l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [bits] at h
  | cons i l ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · subst i; simp
    · exact List.mem_cons_of_mem _ (ih h)

private theorem covered (n : ℕ) (lo : 1 < n) (hi : n < 8388608) :
    finalMasks.1.testBit n = true ∧ (finalMasks.2.testBit n = true ∨ (bits exceptions).testBit n = true) := by
  have mask (k : ℕ) (hk : n < k) : ((1 <<< k) - 1 : ℕ).testBit n = true := by
    simp [Nat.shiftLeft_eq, hk]
  have hf : full.testBit n = true := mask _ hi
  have h3 : (3:ℕ).testBit n = false := by
    rw [show (3:ℕ) = 2^0 ||| 2^1 by decide, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    simp [show 0 ≠ n by omega, show 1 ≠ n by omega]
  have hc := congrArg (fun w : ℕ => w.testBit n) cover
  simpa only [Nat.testBit_or, Nat.testBit_and, hf, h3, Bool.or_false, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true] using hc

end MixedMasks

open MixedMasks in
theorem OMA.solution : OMA.R_oeis_a266968_R3.H1 := by
  intro n lo hi
  obtain ⟨one,two⟩ := covered n lo hi
  constructor
  · obtain ⟨u,hu⟩ := (correct n).1 one
    exact ⟨_,_,_,_,sound hu⟩
  · intro hn
    obtain ⟨u,v,ne,hu,hv⟩ := (correct n).2 (two.resolve_right fun h => hn (bit_mem n exceptions h))
    have inj : Function.Injective decode := by
      rintro ⟨x,y,z,w⟩ ⟨a,b,c,d⟩
      simp [decode]
    exact ⟨decode u,decode v,fun e => ne (inj e),sound hu,sound hv⟩

