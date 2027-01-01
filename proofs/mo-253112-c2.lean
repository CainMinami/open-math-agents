import OMAStatements.S_mo_253112_c2
import Mathlib.Init

open OMA.S_mo_253112_c2

private theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  · simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_nonneg h h

private theorem cauchy (L : List Edge) (f : Edge → Rat) :
    total f L * total f L ≤ total (fun _ => 1) L * total (fun e => f e * f e) L := by
  have var (xs : List Edge) (x : Rat) :
      0 ≤ total (fun e => f e*f e) xs - 2*x*total f xs + total (fun _ => 1) xs*x*x := by
    induction xs with
    | nil => simp only [total]; grind
    | cons e xs ih =>
      have h := sq (f e - x)
      simp only [total]
      grind
  induction L with
  | nil => simp only [total]; grind
  | cons e xs ih =>
    have h := var xs (f e)
    simp only [total]
    grind

private theorem bound (A B : Edge → Rat) (L : List Edge) (m n : Rat)
    (hm : peak A L m) (hn : peak B L n) (h : n ≤ m) :
    (m-n)*(m-n) ≤ total (fun _ => 1) L *
      total (fun e => (A e-B e)*(A e-B e)) L := by
  obtain ⟨s, hs⟩ := hm.1
  let f := fun e => term A s e - term B s e
  have hf (xs : List Edge) : total f xs = total (term A s) xs - total (term B s) xs := by
    induction xs with
    | nil => simp only [total]; grind
    | cons e xs ih => simp only [total, ih]; unfold f; grind
  have he : (fun e => f e*f e) = (fun e => (A e-B e)*(A e-B e)) := by
    funext e
    simp only [f, term]
    split <;> grind
  have h1 := cauchy L f
  rw [he] at h1
  have h2 := hn.2 s
  have h3 : m-n ≤ total f L := by rw [hf, hs]; grind
  have h4 : 0 ≤ m-n := (Rat.le_iff_sub_nonneg _ _).mp h
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h3 h4)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_trans h4 h3)) h1)

theorem OMA.solution : type_of% @OMA.S_mo_253112_c2.main := by
  intro A B L m n hm hn
  rcases Rat.le_total (a := n) (b := m) with h|h
  · exact bound A B L m n hm hn h
  · have hb := bound B A L n m hn hm h
    have e : (fun i => (B i-A i)*(B i-A i)) = (fun i => (A i-B i)*(A i-B i)) := by
      funext i
      grind
    rw [e, show (n-m)*(n-m) = (m-n)*(m-n) by grind] at hb
    exact hb
