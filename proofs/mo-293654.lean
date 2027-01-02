import OMAStatements.S_mo_293654

namespace OMA.S_mo_293654

variable {A : Type*} [Ring A]

def SlotAdd (f : List A → ℂ) : Prop :=
  ∀ (p q : List A) (a c : A), f (p ++ (-(a+c)) :: q) = -f (p ++ a :: q) - f (p ++ c :: q)

lemma eval_slot [Algebra ℂ A] {k : ℕ}
    (φ : MultilinearMap ℂ (fun _ : Fin k => A) ℂ) : SlotAdd (eval φ) := by
  intro p q a c
  by_cases h : p.length + (q.length + 1) = k
  · have hv (x : A) : eval φ (p ++ x :: q) = φ (Function.update
        (fun j : Fin k => (p ++ a :: q).getD j 0) ⟨p.length, by omega⟩ x) := by
      rw [eval, dif_pos (by simpa)]
      congr 1
      funext j
      have e : p ++ x :: q = (p ++ a :: q).set p.length x := by simp
      simp only [e, List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm (a := p.length)]
      split_ifs
      · rfl
      · exact (List.getD_eq_getElem _ _ _).symm
    rw [hv, hv a, hv c, neg_add, φ.map_update_add, φ.map_update_neg, φ.map_update_neg,
      sub_eq_add_neg]
  · simp [eval, h]

lemma aux_slot_prefix {f : List A → ℂ} (hf : SlotAdd f) (p q : List A) (a c : A) (l : List A) :
    bPrimeAux f (p ++ (-(a+c)) :: q) l =
      -bPrimeAux f (p ++ a :: q) l - bPrimeAux f (p ++ c :: q) l := by
  induction l generalizing q with
  | nil => simp [bPrimeAux]
  | cons x l ih =>
    cases l with
    | nil => simp [bPrimeAux]
    | cons y t =>
      simp only [bPrimeAux, List.append_assoc, List.cons_append, hf p, ih]
      ring

lemma aux_slot_suffix {f : List A → ℂ} (hf : SlotAdd f) (p q r : List A) (a c : A) :
    bPrimeAux f p (q ++ (-(a+c)) :: r) =
      -bPrimeAux f p (q ++ a :: r) - bPrimeAux f p (q ++ c :: r) := by
  induction q generalizing p with
  | nil =>
    cases r with
    | nil => simp [bPrimeAux]
    | cons y t =>
      simp only [List.nil_append, bPrimeAux, neg_mul, add_mul]
      rw [hf p t (a*y) (c*y), aux_slot_prefix hf p [] a c]
      ring
  | cons x q ih =>
    have h := ih (p ++ [x])
    cases q with
    | nil =>
      simp only [List.nil_append, List.singleton_append, bPrimeAux, mul_neg, mul_add] at h ⊢
      rw [hf p r (x*a) (x*c), h]
      ring
    | cons y t =>
      have h₀ := hf (p ++ (x*y) :: t) r a c
      simp only [List.append_assoc, List.cons_append] at h h₀
      simp only [List.cons_append, bPrimeAux, h₀, h]
      ring

lemma rot_slot (k : ℕ) (p q : List A) :
    ∃ p' q' : List A, ∀ x : A, (p ++ x :: q).rotate k = p' ++ x :: q' := by
  induction k generalizing p q with
  | zero => exact ⟨p, q, by simp⟩
  | succ k ih =>
    cases p with
    | nil =>
      obtain ⟨p', q', h⟩ := ih q []
      exact ⟨p', q', fun x => by simpa using h x⟩
    | cons z p =>
      obtain ⟨p', q', h⟩ := ih p (q ++ [z])
      exact ⟨p', q', fun x => by simpa using h x⟩

lemma weighted_slot {g : List A → ℂ} (hg : SlotAdd g) : SlotAdd (weighted g) := by
  intro p q a c
  simp only [weighted, List.length_append, List.length_cons,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p', q', h⟩ := rot_slot (p.length + (q.length+1) - i % (p.length + (q.length+1))) p q
  simp only [rotateRight, List.rotate_reverse, List.reverse_reverse, List.length_append,
    List.length_cons, h, hg p']
  ring

lemma rot_comp (l : List A) (i j : ℕ) :
    rotateRight (rotateRight l i) j = rotateRight l (i+j) := by simp [rotateRight]

lemma rot_append (p q : List A) : rotateRight (q ++ p) p.length = p ++ q := by
  rw [rotateRight, List.reverse_append, ← List.length_reverse (as := p),
    List.rotate_append_length_eq]
  simp

lemma alternating_length (x y : A) (j : ℕ) : (alternating x y j).length = j := by
  induction j generalizing x y <;> simp [alternating, *]

lemma alternating_end (x y : A) (n : ℕ) :
    alternating x y (2*n+1) = alternating x y (2*n) ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => x :: y :: l) ih

lemma alt_boundary {f : List A → ℂ} (hf : SlotAdd f) (m : ℕ) (x y : A)
    (hxy : x*y = -(x+y)) (hyx : y*x = -(y+x)) (p : List A) :
    bPrimeAux f p (alternating x y (m+1)) =
      (-1)^m * f (p ++ alternating x y m) - f (p ++ alternating y x m) := by
  induction m generalizing x y p with
  | zero => simp [alternating, bPrimeAux]
  | succ m ih =>
    have h := ih y x hyx hxy (p ++ [x])
    simp only [alternating, bPrimeAux, List.append_assoc, List.singleton_append] at h ⊢
    rw [h, hxy, hf, pow_succ]
    ring

def edge (f : List A → ℂ) : List A → ℂ
  | a :: c :: t => f ((a*c) :: t)
  | _ => 0

lemma boundary_wrap (f : List A → ℂ) (l : List A) (hlen : 2 ≤ l.length) :
    b f l = bPrime f l + (-1)^(l.length - 1) * edge f (rotateRight l 1) := by
  match l, hlen with
  | a :: c :: t, _ =>
    have h : rotateRight (a :: c :: t) 1 = (c :: t).getLastD 0 :: a :: (c :: t).dropLast := by
      obtain h | ⟨s, z, h⟩ := List.eq_nil_or_concat (c :: t)
      · simp at h
      · simp [h, rotateRight]
    simp only [b, h, edge, List.length_cons, Nat.add_sub_cancel]

lemma periodicity_alternating {f : List A → ℂ} (hf : SlotAdd f)
    {x y : A} (hxy : x*y = -(x+y)) (hyx : y*x = -(y+x))
    {n : ℕ} (hn : 1 ≤ n) (hc : IsCyclicCocycle (2*n) f) :
    periodicity f (alternating x y (2*(n+1))) =
      (2*(2*(n : ℂ)+1)) * f (alternating x y (2*n)) := by
  have hr (j : ℕ) : ∀ l : List A, l.length = 2*n → f (rotateRight l j) = (-1)^j * f l := by
    induction j with
    | zero => simp [rotateRight]
    | succ j ih =>
      intro l hl
      rw [← rot_comp, hc.1 _ (by simp [rotateRight, hl]), ih l hl,
        Odd.neg_one_pow ⟨n-1, by omega⟩, pow_succ]
      ring
  have move (p q : List A) (h : p.length + q.length = 2*n) :
      f (p ++ q) = (-1)^p.length * f (q ++ p) := by
    rw [← rot_append p q, hr _ _ (by simp; omega)]
  have edges (p q : List A) (h : p.length + q.length = 2*n+1) : bPrimeAux f p q =
      (-1)^p.length * ∑ i ∈ Finset.range (q.length - 1),
        edge f (rotateRight (p ++ q) (q.length - i)) := by
    induction q generalizing p with
    | nil => simp [bPrimeAux]
    | cons a q ih =>
      cases q with
      | nil => simp [bPrimeAux]
      | cons c t =>
        have h1 := ih (p ++ [a]) (by simp at h ⊢; omega)
        have h2 := rot_append (a :: c :: t) p
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_cons, List.length_nil, Nat.add_sub_cancel] at h1 h2 ⊢
        rw [bPrimeAux, h1, move p ((a*c) :: t) (by simp at h ⊢; omega),
          Finset.sum_range_succ', Nat.sub_zero, h2]
        simp [edge, pow_succ]
        ring
  have total (l : List A) (hl : l.length = 2*n+1) :
      b f l = ∑ i ∈ Finset.range (2*n+1), edge f (rotateRight l (2*n+1-i)) := by
    rw [boundary_wrap f l (by omega), bPrime, edges [] l (by simpa), Finset.sum_range_succ]
    simp [hl, pow_mul]
  have norm (l : List A) (hl : l.length = 2*n+1) :
      ∑ i ∈ Finset.range (2*n+1), bPrime f (rotateRight l i) = 0 := by
    have hterm (i : ℕ) (_ : i ∈ Finset.range (2*n+1)) :
        bPrime f (rotateRight l i) = -edge f (rotateRight l (i+1)) := by
      have h1 : (rotateRight l i).length = 2*n+1 := by simp [rotateRight, hl]
      have h2 := hc.2 _ h1
      rw [boundary_wrap f _ (by omega), h1, rot_comp] at h2
      simp [pow_mul] at h2
      linear_combination h2
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_eq_zero, ← hc.2 l hl, total l hl,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 2
    omega
  have hz := alternating_end y x n
  have hg := weighted_slot (g := bPrime f) (aux_slot_suffix hf [])
  have hb : periodicity f (alternating x y (2*(n+1))) = weighted (bPrime f)
      (alternating y x (2*n+1)) - weighted (bPrime f) (y :: alternating y x (2*n)) := by
    have hr1 : rotateRight (alternating x y (2*n+1+1)) 1 = y :: x :: alternating y x (2*n) := by
      rw [alternating, hz]
      exact rot_append [y] (x :: _)
    have h2 := hg [] (alternating y x (2*n)) y x
    rw [periodicity, show 2*(n+1) = 2*n+1+1 by omega,
      boundary_wrap _ _ (by rw [alternating_length]; omega), bPrime,
      alt_boundary hg _ x y hxy hyx, hr1, edge, hyx]
    simp only [List.nil_append] at h2 ⊢
    rw [h2, alternating_length, Nat.add_sub_cancel, alternating, pow_succ, pow_mul, neg_one_sq,
      one_pow]
    ring
  have hd (g : List A → ℂ) (l : List A) :
      weighted g l - weighted g (rotateRight l 1) =
        (∑ i ∈ Finset.range l.length, g (rotateRight l i)) - l.length * g l := by
    have h := Finset.sum_range_sub (fun i => (i : ℂ) * g (rotateRight l i)) l.length
    have e : rotateRight l l.length = l := by simpa using rot_append l []
    have e' : (rotateRight l 1).length = l.length := by simp [rotateRight]
    simp only [weighted, e', rot_comp, Nat.add_comm 1]
    simp [add_mul, Finset.sum_add_distrib, e] at h ⊢
    linear_combination -h
  have hrz : rotateRight (alternating y x (2*n+1)) 1 = y :: alternating y x (2*n) := by
    rw [hz]
    exact rot_append [y] _
  have ht : rotateRight (alternating y x (2*n)) 1 = alternating x y (2*n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [Nat.mul_succ, alternating, alternating_end]
    exact rot_append [x] (y :: _)
  have hcyc := hr 1 _ (alternating_length y x (2*n))
  rw [ht] at hcyc
  rw [hb, ← hrz, hd, alternating_length, norm _ (alternating_length _ _ _), bPrime,
    alt_boundary hf _ y x hyx hxy]
  simp [pow_mul, hcyc]
  ring

end OMA.S_mo_293654

open OMA.S_mo_293654 in
theorem OMA.solution : type_of% @OMA.S_mo_293654.main := by
  intro A _ _ n hn φ hφ u
  have hxy : ((↑(u⁻¹) : A) - 1) * ((↑u : A) - 1) = -(((↑(u⁻¹) : A) - 1) + ((↑u : A) - 1)) := by
    noncomm_ring [u.inv_mul]
  have hyx : ((↑u : A) - 1) * ((↑(u⁻¹) : A) - 1) = -(((↑u : A) - 1) + ((↑(u⁻¹) : A) - 1)) := by
    noncomm_ring [u.mul_inv]
  have hn' : (n : ℂ) + 1/2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; positivity)
  rw [pairing, pairing, periodicity_alternating (eval_slot φ) hxy hyx hn hφ, coefficient,
    coefficient, Finset.prod_range_succ, ← div_div,
    show 2*(2*(n : ℂ)+1) = ((n : ℂ)+1/2)*4 by ring, mul_assoc ((n : ℂ)+1/2), ← mul_assoc,
    div_mul_cancel₀ _ hn', show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add]
  ring
