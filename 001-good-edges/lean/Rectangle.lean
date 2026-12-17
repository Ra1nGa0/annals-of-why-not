import Energy

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


variable {M : ℕ} {w i j : V}

lemma trunc (h : Thin (Z.reverse ++ A)) (hi : i ∈ S A w) (hj : j ∈ S Z w) :
    P (Z.reverse ++ A) j i = P A w i * P Z w j := by
  unfold P; rw [cut]
  apply sum_eq_single w
  · intro v _ hn
    by_cases h1 : i ∈ S A v
    · by_cases h2 : j ∈ S Z v
      · have hb := h j i
        unfold cnt at hb; rw [cut] at hb
        have ht : ∑ x ∈ ({v,w} : Finset V), cnt A x i * cnt Z x j ≤ 1 :=
          le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (cp ..) (cp ..))) hb
        rw [sum_pair hn] at ht
        nlinarith [ge1 h1,ge1 h2,ge1 hi,ge1 hj]
      · rw [show mat (1/2) Z v j = 0 from (zeroMass h2).1,mul_zero]
    · rw [show mat (1/2) A v i = 0 from (zeroMass h1).1,zero_mul]
  · simp

lemma onS (A : Net V) (w : V) : ∑ i ∈ S A w, P A w i = 1 := by
  rw [← prob A w]
  exact sum_subset (subset_univ _) (fun _ _ hn => (zeroMass hn).1)

lemma rect (M : ℕ) (h : Thin (Z.reverse ++ A)) (w : V) :
    ∑ i ∈ S A w, ∑ j ∈ S Z w, X M (Z.reverse ++ A) j i = M := by
  calc
    _ = ∑ i ∈ S A w, ∑ j ∈ S Z w, (M:ℚ)*P A w i * P Z w j := by
      apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
      rw [X,trunc h hi hj,mul_assoc]
    _ = M := by simp only [← mul_sum,onS,mul_one]

def tax (M : ℕ) (L : Net V) (I : Finset V) := ∑ i ∈ I, ∑ j, D M L j i

lemma dn (M : ℕ) (L : Net V) (i j : V) : 0 ≤ D M L j i := le_max_right _ _
lemma tax_le (h : Budget M L) (I : Finset V) : tax M L I ≤ 4 := by
  unfold Budget at h; rw [sum_comm] at h
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => dn ..)) h

lemma Budget.rev (h : Budget M L) : Budget M L.reverse := by
  unfold Budget at *
  rw [sum_comm] at h; simpa only [D,X,P,trans] using h

lemma area (L : Net V) (I J : Finset V) (hn : Fintype.card V = M+2)
    (hr : ∑ i ∈ I, ∑ j ∈ J, X M L j i = M) :
    (M:ℚ) ≤ I.card * (J.card:ℚ) + tax M L I ∧
    (I.card:ℚ)*J.card ≤ M + 2*I.card + tax M L I := by
  have row (i : V) : ∑ j, X M L j i = M := by simp [X,← mul_sum,col]
  have each (i : V) (U : Finset V) : ∑ j ∈ U, X M L j i ≤ (U.card:ℚ) + ∑ j, D M L j i := by
    calc
      _ ≤ ∑ j ∈ U, (1+D M L j i) := sum_le_sum fun j _ => by
        unfold D; linarith [le_max_left (X M L j i - 1) (0:ℚ)]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
        exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => dn ..))
  constructor
  · have ht := sum_le_sum (s:=I) (fun i _ => each i J)
    rw [hr,sum_add_distrib,sum_const,nsmul_eq_mul] at ht
    exact ht
  · have each' (i : V) : (J.card:ℚ) ≤ ∑ j ∈ J, X M L j i + 2 + ∑ j, D M L j i := by
      have hc : (Jᶜ.card:ℚ) + J.card = M + (2:ℚ) := by
        exact_mod_cast (show Jᶜ.card + J.card = M+2 by rw [card_compl_add_card,hn])
      have hh := sum_add_sum_compl J (fun j => X M L j i)
      rw [row] at hh; linarith [each i Jᶜ]
    have ht := sum_le_sum (s:=I) (fun i _ => each' i)
    rw [sum_add_distrib,sum_add_distrib,hr,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
    unfold tax; linarith

structure Box (M a b : ℕ) : Prop where
  lo : M ≤ a*b+4
  hi : a*b ≤ M+4+2*a
  flip : a*b ≤ M+4+2*b

structure OK (M : ℕ) (A Z : Net V) : Prop where
  thin : Thin (Z.reverse ++ A)
  bd : Budget M (Z.reverse ++ A)
  size : Fintype.card V = M+2

lemma OK.swap (h : OK M A Z) : OK M Z A := by
  have ht := h.thin.rev; have hb := h.bd.rev
  rw [List.reverse_append,List.reverse_reverse] at ht hb
  exact ⟨ht,hb,h.size⟩

lemma OK.shift (h : OK M A (e::Z)) : OK M (e::A) Z := by
  refine ⟨?_,?_,h.size⟩
  · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h.thin
  · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h.bd

lemma OK.back (h : OK M (e::A) Z) : OK M A (e::Z) := by
  refine ⟨?_,?_,h.size⟩
  · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h.thin
  · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h.bd

lemma OK.area (h : OK M A Z) (w : V) :
    (M:ℚ) ≤ N A w * (N Z w:ℚ) + tax M (Z.reverse ++ A) (S A w) ∧
    (N A w:ℚ)*N Z w ≤ M + 2*N A w + tax M (Z.reverse ++ A) (S A w) :=
  GoodEdges.area _ _ _ h.size (rect M h.thin w)

lemma OK.box (h : OK M A Z) (w : V) : Box M (N A w) (N Z w) := by
  obtain ⟨hl,hu⟩ := h.area w
  have hv := (h.swap.area w).2
  have ht := tax_le h.bd (S A w)
  have hs := tax_le h.swap.bd (S Z w)
  constructor
  · exact_mod_cast (show (M:ℚ) ≤ N A w * (N Z w:ℚ)+4 by linarith)
  · exact_mod_cast (show (N A w:ℚ)*N Z w ≤ M+4+2*N A w by linarith)
  · exact_mod_cast (show (N A w:ℚ)*N Z w ≤ M+4+2*N Z w by linarith)

lemma OK.joint (h : OK M A (e::Z)) {x y : V} (hd : Disjoint (S A x) (S A y)) :
    N A y * N (e::Z) y ≤ N A x * N (e::Z) x + 2*N A y + 4 := by
  have hx := (h.area x).1; have hy := (h.area y).2
  have hu := tax_le h.bd (S A x ∪ S A y)
  unfold tax at *; rw [sum_union hd] at hu
  exact_mod_cast (show (N A y:ℚ)*N (e::Z) y ≤ N A x * (N (e::Z) x:ℚ) + 2*N A y + 4 by linarith)

end GoodEdges
