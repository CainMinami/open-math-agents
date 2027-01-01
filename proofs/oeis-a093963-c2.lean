import OMAStatements.S_oeis_a093963_c2
import Mathlib

/-
Proof of the completing edition oeis-a093963-c2. Part (3) is the parent's proof (from the
upstream default branch, statement credited to @kristianstoyl), copied with credit into the namespace Parent below
with its final theorem renamed rec_a. Parts (1) and (2) are new: an avoiding word extends by every
letter while it has no repeated letter, and by its last letter only once it has one, so
W m (L+1) + I = W m L + m I with I = m.descFactorial L injective words, and the closed formula
satisfies the same rule.
-/

namespace OMA.P_oeis_a093963_c2.Parent

open Finset OMA.S_oeis_a093963_c2

def K (n d : ℕ) : ℤ := (d.factorial : ℤ) * ((n-d).choose d : ℕ)
def G (n : ℕ) : ℤ := ∑ d ∈ range (n+1), K n d
def H (n : ℕ) : ℤ := ∑ d ∈ range (n+1), (d : ℤ)*K n d

lemma kv {n d : ℕ} (h : n < 2*d) : K n d = 0 := by
  simp [K, Nat.choose_eq_zero_of_lt (show n-d < d by omega)]

lemma kp (n d : ℕ) :
    K (n+2) (d+1) = K (n+1) (d+1) + ((d:ℤ)+1)*K n d := by
  by_cases hd : d ≤ n
  · unfold K
    rw [show n+2-(d+1) = (n-d)+1 by omega,
      show n+1-(d+1) = n-d by omega,
      Nat.choose_succ_succ', Nat.factorial_succ]
    push_cast
    ring
  · rw [kv (n:=n+2) (d:=d+1) (by omega),
      kv (n:=n+1) (d:=d+1) (by omega),
      kv (n:=n) (d:=d) (by omega)]
    ring

lemma hE (n : ℕ) : H n = G (n+2) - G (n+1) - G n := by
  have e := sum_congr (s₁:=range (n+1)) rfl
    (fun d _ => kp n d)
  have h₁ : G (n+1) = (∑ d ∈ range (n+1), K (n+1) (d+1)) + K (n+1) 0 := by
    exact sum_range_succ' _ _
  have h₂ : G (n+2) = (∑ d ∈ range (n+1), K (n+2) (d+1)) + K (n+2) 0 := by
    unfold G
    rw [sum_range_succ, kv (n:=n+2) (d:=n+2) (by omega), add_zero]
    exact sum_range_succ' _ _
  simp_rw [add_mul, one_mul, sum_add_distrib] at e
  rw [h₁, h₂]
  simp only [K, Nat.sub_zero, Nat.choose_zero_right, Nat.factorial_zero,
    Nat.cast_one, one_mul] at e ⊢
  unfold G H
  simp only [K] at *
  linarith

lemma km (t d : ℕ) :
    ((t:ℤ)+1-d)*K t d = ((t:ℤ)+1-2*d)*K (t+1) d := by
  by_cases h : 2*d ≤ t+1
  · by_cases hd : d ≤ t
    · have e := Nat.choose_mul_succ_eq (t-d) d
      have e' := congrArg (fun z : ℕ => (z : ℤ)) e
      have hsub : d ≤ (t-d)+1 := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub] at e'
      have hz : t+1-d = (t-d)+1 := by omega
      unfold K
      rw [hz]
      push_cast [Nat.cast_sub hd] at e' ⊢
      linear_combination (d.factorial:ℤ) * e'
    · omega
  · rw [kv (n:=t) (d:=d) (by omega),
      kv (n:=t+1) (d:=d) (by omega)]
    ring

lemma gR (t : ℕ) :
    2*G (t+3)-3*G (t+2)-((t:ℤ)+2)*G (t+1)+((t:ℤ)+2)*G t = 0 := by
  have e := sum_congr (s₁:=range (t+1)) rfl
    (fun d _ => km t d)
  simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at e
  have htop : K (t+1) (t+1) = 0 := kv (by omega)
  have gnext : G (t+1) = ∑ d ∈ range (t+1), K (t+1) d := by
    simp [G, sum_range_succ _ (t+1), htop]
  have hnext : H (t+1) = ∑ d ∈ range (t+1), (d:ℤ)*K (t+1) d := by
    simp [H, sum_range_succ _ (t+1), htop]
  change ((t:ℤ)+1)*G t - H t = _ at e
  rw [← gnext, ← hnext, hE, hE] at e
  linear_combination e


def P (k d : ℕ) : ℕ := d.factorial * k.choose d
def Q (k d : ℕ) : ℕ := d * P k d

lemma pz {k d : ℕ} (hd : k < d) : P k d = 0 := by
  simp [P,Nat.choose_eq_zero_of_lt hd]

lemma p1 (k : ℕ) : P k 1 = k := by simp [P]

lemma inc {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (h : f 0 = 0) :
    ∑ d ∈ Icc 1 n, f d = ∑ d ∈ range (n+1), f d := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext d; simp; omega
  rw [he,sum_insert (by simp),h,zero_add]

lemma pt {k l : ℕ} (h : k+1 ≤ l) :
    ∑ d ∈ range l, Q k d = ∑ d ∈ range (k+1), Q k d := by
  symm
  apply sum_subset (range_mono h)
  intro d _ hd
  have hd' : k < d := by simpa using hd
  simp [Q,pz hd']

lemma ae {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    A k l = P k l + ∑ d ∈ range l, Q k d := by
  have hIcc (m : ℕ) :
      ∑ j ∈ Icc 1 m, j * j.factorial * k.choose j =
        ∑ j ∈ range (m+1), Q k j := by
    simpa only [Q,P,Nat.mul_assoc] using inc (Q k) m (by simp [Q])
  by_cases h₁ : k = 1
  · subst k
    by_cases h₂ : l = 1
    · subst l; decide
    · have hl' : 2 ≤ l := by omega
      rw [A,if_pos rfl,pz (by omega : 1 < l),zero_add,pt hl']
      decide
  by_cases h₂ : l = 1
  · subst l
    simp [A,h₁,P,Q]
  by_cases hkl : l ≤ k
  · have hp : 2 ≤ l ∧ l < k+1 := by omega
    rw [A,if_neg h₁,if_neg h₂,if_pos hp,hIcc,show l-1+1=l by omega]
    rfl
  · have hp : ¬ (2 ≤ l ∧ l < k+1) := by omega
    rw [A,if_neg h₁,if_neg h₂,if_neg hp,hIcc,pz (by omega : k < l),zero_add,pt (k:=k) (l:=l) (by omega)]

lemma ad {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (A k (l+1) : ℤ) - A k l =
      (P k (l+1) : ℤ) - P k l + (l : ℤ) * P k l := by
  rw [ae hk (by omega),ae hk hl,sum_range_succ]
  simp only [Nat.cast_add,Q,Nat.cast_mul]
  ring

lemma rs {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 n, f (n+1-k) = ∑ d ∈ Icc 1 n, f d := by
  apply sum_nbij' (fun k => n+1-k) (fun k => n+1-k)
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k hk; simp only [mem_Icc] at *; omega
  · intro k _; rfl

lemma il {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 (n+1), f k = ∑ k ∈ Icc 1 n, f k + f (n+1) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext k; simp; omega
  rw [he,sum_insert (by simp),add_comm]

lemma ps (n : ℕ) :
    ∑ k ∈ Icc 1 n, (P k (n+1-k) : ℤ) = G (n+1) - 1 := by
  have h : ∑ k ∈ Icc 1 n, (P k (n+1-k) : ℤ) = ∑ d ∈ Icc 1 n, K (n+1) d := by
    rw [← rs n (K (n+1))]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    simp [K,P,show n+1-(n+1-k)=k by omega]
  rw [h]
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext k; simp; omega
  simp [G,sum_range_succ _ (n+1),he,sum_insert (by simp : 0 ∉ Icc 1 n),
    K,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ n)]

lemma qs (n : ℕ) :
    ∑ k ∈ Icc 1 n, ((n+1-k : ℕ) : ℤ) * P k (n+1-k) = H (n+1) := by
  have h : ∑ k ∈ Icc 1 n, ((n+1-k : ℕ) : ℤ) * P k (n+1-k) =
      ∑ d ∈ Icc 1 n, (d : ℤ)*K (n+1) d := by
    rw [← rs n (fun d => (d:ℤ)*K (n+1) d)]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    simp [K,P,show n+1-(n+1-k)=k by omega]
  rw [h,inc _ n (by simp),H,sum_range_succ _ (n+1)]
  simp [K,Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ n)]

lemma adf (n : ℕ) : (a (n+1) : ℤ) - a n = G (n+2) - G (n+1) + H (n+1) := by
  have hd : ∑ k ∈ Icc 1 n, ((A k ((n+1)-k+1) : ℤ) - A k (n-k+1)) =
      ∑ k ∈ Icc 1 n, ((P k (n+2-k) : ℤ) - P k (n+1-k) +
        ((n+1-k : ℕ):ℤ)*P k (n+1-k)) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    simpa only [show (n+1)-k+1=(n+1-k)+1 by omega,show n-k+1=n+1-k by omega,
      show n+2-k=(n+1-k)+1 by omega] using ad hk₁ (l:=n+1-k) (by omega)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,ps,qs] at hd
  have htop := ps (n+1)
  rw [il] at htop
  simp only [show n+1+1-(n+1)=1 by omega,p1] at htop
  have hs : (A (n+1) 1 : ℤ) = (n+1:ℕ) := by
    rw [ae (by omega) (by decide),p1]
    simp [Q]
  unfold a
  simp only [Nat.cast_sum]
  rw [il]
  simp only [Nat.sub_self,zero_add,hs]
  linarith


theorem rec_a : ∀ n : ℕ, 7 ≤ n →
    2 * (a n : ℤ) - 5 * (a (n - 1) : ℤ) - ((n : ℤ) + 2) * (a (n - 2) : ℤ)
      + 2 * ((n : ℤ) + 6) * (a (n - 3) : ℤ) + ((n : ℤ) - 13) * (a (n - 4) : ℤ)
      - 4 * ((n : ℤ) - 3) * (a (n - 5) : ℤ) + 2 * ((n : ℤ) - 3) * (a (n - 6) : ℤ) = 0 := by
  have delta (t : ℕ) : (a (t+1) : ℤ) - a t = G (t+3) - 2*G (t+1) := by
    rw [adf,hE]
    ring
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff]
  linear_combination (norm := (push_cast; ring_nf)) 2*delta (t+6) - 3*delta (t+5) - ((t:ℤ)+12)*delta (t+4) + ((t:ℤ)+14)*delta (t+3)
    + (2*(t:ℤ)+8)*delta (t+2) - (2*(t:ℤ)+8)*delta (t+1) + gR (t+6) - 4*gR (t+4) + 4*gR (t+2)

end OMA.P_oeis_a093963_c2.Parent

namespace OMA.P_oeis_a093963_c2

open OMA.S_oeis_a093963_c2


open Classical in
lemma W_eq (m L : ℕ) : W m L = (Finset.univ.filter (fun w : Fin L → Fin m => Avoids w)).card := by
  rw [W, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma av_init {L m : ℕ} {u : Fin L → Fin m} {x : Fin m} (h : Avoids (Fin.snoc u x : Fin (L+1) → Fin m)) :
    Avoids u := by
  intro i j l hij hjl he
  have := h i.castSucc j.castSucc l.castSucc (by simpa using hij) (by simpa using hjl)
    (by simpa [Fin.snoc_castSucc] using he)
  simpa [Fin.snoc_castSucc] using this

lemma castPred_of_lt {L : ℕ} {j l : Fin (L+1)} (h : j < l) : j ≠ Fin.last L := by
  intro e; subst e; exact absurd h (not_lt.2 (Fin.le_last _))

lemma av_of_inj {L m : ℕ} {u : Fin L → Fin m} (hu : Function.Injective u) (x : Fin m) :
    Avoids (Fin.snoc u x : Fin (L+1) → Fin m) := by
  intro i j l hij hjl he
  exfalso
  have hj := castPred_of_lt hjl
  have hi := castPred_of_lt (lt_trans hij hjl)
  rw [← Fin.castSucc_castPred i hi, ← Fin.castSucc_castPred j hj, Fin.snoc_castSucc,
    Fin.snoc_castSucc] at he
  have := hu he
  have h2 : i.castPred hi < j.castPred hj := by
    rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]; exact hij
  exact absurd this (ne_of_lt h2)

lemma last_eq {L m : ℕ} {u : Fin (L+1) → Fin m} (hu : Avoids u) {i j : Fin (L+1)} (hij : i < j)
    (he : u i = u j) : u (Fin.last L) = u i := by
  rcases eq_or_lt_of_le (Fin.le_last j) with h | h
  · rw [← h, he]
  · exact hu i j _ hij h he

lemma av_noninj {L m : ℕ} {u : Fin (L+1) → Fin m} (hu : Avoids u) (hn : ¬ Function.Injective u)
    (x : Fin m) : Avoids (Fin.snoc u x : Fin (L+2) → Fin m) ↔ x = u (Fin.last L) := by
  constructor
  · intro h
    have : ∃ i j, i < j ∧ u i = u j := by
      by_contra hc
      apply hn
      intro i j he
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd ⟨i, j, h1, he⟩ hc
      · exact h1
      · exact absurd ⟨j, i, h1, he.symm⟩ hc
    obtain ⟨i, j, hij, he⟩ := this
    have h1 := h i.castSucc j.castSucc (Fin.last _) (by simpa using hij) (Fin.castSucc_lt_last _)
      (by simpa [Fin.snoc_castSucc] using he)
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at h1
    rw [h1, last_eq hu hij he]
  · rintro rfl i j l hij hjl he
    have hj := castPred_of_lt hjl
    have hi := castPred_of_lt (lt_trans hij hjl)
    have h2 : i.castPred hi < j.castPred hj := by
      rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]; exact hij
    rw [← Fin.castSucc_castPred i hi, ← Fin.castSucc_castPred j hj, Fin.snoc_castSucc,
      Fin.snoc_castSucc] at he
    rw [← Fin.castSucc_castPred i hi, Fin.snoc_castSucc]
    by_cases hl : l = Fin.last _
    · subst hl
      rw [Fin.snoc_last]
      exact last_eq hu h2 he
    · rw [← Fin.castSucc_castPred l hl, Fin.snoc_castSucc]
      have h3 : j.castPred hj < l.castPred hl := by
        rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]; exact hjl
      exact hu _ _ _ h2 h3 he

open Classical in
/-- inner count -/
lemma inner {L m : ℕ} (u : Fin L → Fin m) :
    (Finset.univ.filter (fun x : Fin m => Avoids (Fin.snoc u x : Fin (L+1) → Fin m))).card =
      (if Function.Injective u then m else 0) + (if Avoids u ∧ ¬ Function.Injective u then 1 else 0) := by
  by_cases hi : Function.Injective u
  · simp only [hi, if_true, not_true_eq_false, and_false, if_false, add_zero]
    rw [Finset.filter_true_of_mem (fun x _ => av_of_inj hi x), Finset.card_univ, Fintype.card_fin]
  · simp only [hi, if_false, zero_add, not_false_eq_true, and_true]
    by_cases ha : Avoids u
    · simp only [ha, if_true]
      cases L with
      | zero => exact absurd (fun a b _ => Subsingleton.elim a b) hi
      | succ L =>
        rw [Finset.card_eq_one]
        refine ⟨u (Fin.last L), ?_⟩
        ext x; simp [av_noninj ha hi x]
    · simp only [ha, if_false]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ h; exact ha (av_init h)

open Classical in
noncomputable def I (m L : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin L → Fin m => Function.Injective w)).card

lemma I_eq (m L : ℕ) : I m L = m.descFactorial L := by
  classical
  rw [I]
  have := Fintype.card_embedding_eq (α := Fin L) (β := Fin m)
  rw [Fintype.card_fin, Fintype.card_fin] at this
  rw [← this, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)

lemma W_rec (m L : ℕ) : W m (L+1) + I m L = W m L + m * I m L := by
  classical
  rw [W_eq, W_eq, I]
  have e : (Finset.univ.filter (fun w : Fin (L+1) → Fin m => Avoids w)).card =
      ∑ u : Fin L → Fin m, (Finset.univ.filter
        (fun x : Fin m => Avoids (Fin.snoc u x : Fin (L+1) → Fin m))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun w _ => ⟨Fin.init w, w (Fin.last L)⟩)
      (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
    · intro w hw; simpa [Fin.snoc_init_self] using hw
    · intro p hp; simpa using hp
    · intro w _; simp
    · intro p _; simp
  rw [e]
  simp_rw [inner]
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, mul_one]
  have hsplit : (Finset.univ.filter (fun w : Fin L → Fin m => Avoids w)).card =
      (Finset.univ.filter (fun w : Fin L → Fin m => Function.Injective w)).card +
      (Finset.univ.filter (fun w : Fin L → Fin m => Avoids w ∧ ¬ Function.Injective w)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h; by_cases hi : Function.Injective w
        · exact Or.inl hi
        · exact Or.inr ⟨h, hi⟩
      · rintro (h | h)
        · intro i j l hij hjl he; exact absurd (h he) (ne_of_lt hij)
        · exact h.1
    · rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h2.2 h1
  rw [hsplit]; ring

def F (m L : ℕ) : ℕ := m.descFactorial L + ∑ j ∈ Finset.Icc 1 (L - 1), j * m.descFactorial j

lemma F_rec (m L : ℕ) (hL : 1 ≤ L) : F m (L+1) + m.descFactorial L = F m L + m * m.descFactorial L := by
  rw [F, F, show L + 1 - 1 = (L - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show L - 1 + 1 = L by omega, Nat.descFactorial_succ]
  rcases le_or_gt L m with h | h
  · have : m * m.descFactorial L = (m - L) * m.descFactorial L + L * m.descFactorial L := by
      rw [← add_mul, Nat.sub_add_cancel h]
    rw [this]; ring
  · rw [(Nat.descFactorial_eq_zero_iff_lt).2 h]; ring

lemma W_zero (m : ℕ) : W m 0 = 1 := by
  rw [W, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩

lemma W_eq_F (m L : ℕ) (hL : 1 ≤ L) : W m L = F m L := by
  induction L, hL using Nat.le_induction with
  | base =>
    have := W_rec m 0
    rw [W_zero, I_eq, Nat.descFactorial_zero] at this
    rw [F]; simp at this ⊢; omega
  | succ L hL ih =>
    have h1 := W_rec m L
    have h2 := F_rec m L hL
    rw [I_eq, ih] at h1
    omega

lemma A_eq_F (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) : A m L = F m L := by
  rcases eq_or_lt_of_le hm with h | h
  · subst h
    have key : ∀ L, 1 ≤ L → F 1 L = 1 := by
      intro L hL
      induction L, hL using Nat.le_induction with
      | base => simp [F]
      | succ L hL ih => have := F_rec 1 L hL; omega
    rw [key L hL]; simp [A]
  rcases eq_or_lt_of_le hL with h' | h'
  · subst h'; simp [A, F]; omega
  have hm1 : m ≠ 1 := by omega
  have hL1 : L ≠ 1 := by omega
  by_cases hc : 2 ≤ L ∧ L < m + 1
  · simp only [A, hm1, hL1, hc, if_false, if_true, and_self, F]
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  · have hLm : m < L := by omega
    simp only [A, hm1, hL1, hc, if_false, F]
    rw [(Nat.descFactorial_eq_zero_iff_lt).2 hLm, zero_add]
    have e : ∑ j ∈ Finset.Icc 1 m, j * j.factorial * m.choose j =
        ∑ j ∈ Finset.Icc 1 m, j * m.descFactorial j :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
    rw [e]
    apply Finset.sum_subset
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj hj'
      have hmj : m < j := by
        by_contra hc
        exact hj' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, by omega⟩)
      rw [(Nat.descFactorial_eq_zero_iff_lt).2 hmj, mul_zero]

lemma W_eq_A (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) : W m L = A m L := by
  rw [W_eq_F m L hL, A_eq_F m L hm hL]

end OMA.P_oeis_a093963_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a093963_c2.main := by
  refine ⟨fun m L hm hL => OMA.P_oeis_a093963_c2.W_eq_A m L hm hL, fun n => ?_,
    OMA.P_oeis_a093963_c2.Parent.rec_a⟩
  unfold OMA.S_oeis_a093963_c2.a
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  exact OMA.P_oeis_a093963_c2.W_eq_A k (n - k + 1) hk.1 (by omega)
