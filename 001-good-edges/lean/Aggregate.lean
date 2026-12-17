import Estimates

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


noncomputable section
variable {t u k r : ℕ}

lemma sideSum (hn : Fintype.card V = 2^k+r) (f : V → V → ℚ) (w : V → ℚ)
    (hs : ∀ j, ∑ i, f j i = 1) (hw : ∀ j, w j ≤ T k) :
    ∑ j, ∑ i, w j * gap k (f j i) ≤
      r * (∑ j, w j) + T k * (∑ j, ∑ i, dev k (f j i)) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum; intro j _
  rw [← mul_sum,gapRow hn _ (hs j),mul_add,mul_comm (w j) (r:ℚ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw _) (sum_nonneg fun _ _ => dp ..))

lemma sides (hn : Fintype.card V = 2^k+r) (A : Net V) (t u : ℕ) :
    ∑ j, ∑ i, (leftCost t u k A i + rightCost u k A j)*gap k (P A j i) ≤
    r * ((∑ i, leftCost t u k A i) + ∑ j, rightCost u k A j) + 2*T k * B k A := by
  have hi := sideSum hn (fun i j => P A j i) (leftCost t u k A) (col A)
    (fun i => min_le_left ..)
  have hj := sideSum hn (P A) (rightCost u k A) (prob A)
    (fun j => min_le_left ..)
  rw [sum_comm,sum_comm (f:=fun i j => dev k (P A j i))] at hi
  simp only [add_mul,sum_add_distrib]
  unfold B; linarith

lemma pricing (h : Thin A) (hs : t+u=k+1) (he : 0 < extra k A) :
    ((∑ i, leftCost t u k A i) + ∑ j, rightCost u k A j) ≤
      (2*T t + T u)*G k A := by
  have hi : ∑ i, leftCost t u k A i ≤
      ∑ i, (T t*input k A i + T k*T t*R t u A [] i) :=
    sum_le_sum fun _ _ => min_le_right ..
  have hj : ∑ j, rightCost u k A j ≤ ∑ j, T u*output k A j :=
    sum_le_sum fun _ _ => min_le_right ..
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hi
  rw [← mul_sum] at hj
  have heq : ∑ i, input k A i = G k A := sum_comm
  rw [heq] at hi
  change _ ≤ T u * G k A at hj
  linarith [mul_le_mul_of_nonneg_left (residual h hs he) (Tp t).le]

lemma mainEstimate (hn : Fintype.card V = 2^k+r) (h : Thin A) (hs : t+u=k+1)
    (ht : 0<t) (he : 0 < extra k A) (hr : 0<r) :
    T k ^ 2 * extra k A <
    (2*T t+T u) * 2 * Fintype.card V * (r:ℚ)^2 := by
  have hh := (sum_le_sum (s:=univ) (fun j _ =>
    sum_le_sum (s:=univ) (fun i _ => singleCell h hs ht j i))).trans (sides hn A t u)
  simp only [← mul_sum,sum_add_distrib,extraSum] at hh
  have hb : T k ^ 2 * extra k A ≤
      r * ((∑ i, leftCost t u k A i) + ∑ j, rightCost u k A j) := by
    unfold B at hh; linarith
  have h1 := mul_le_mul_of_nonneg_left (pricing h hs he) (by positivity : (0:ℚ) ≤ r)
  have h2 := mul_lt_mul_of_pos_left (g_lt hn h he)
    (show 0 < (r:ℚ)*(2*T t+T u) from mul_pos (by positivity) (add_pos (mul_pos (by norm_num) (Tp ..)) (Tp ..)))
  linarith only [hb,h1,h2]

lemma balanced (k : ℕ) (hk : 0<k) :
    ∃ t u : ℕ, t+u=k+1 ∧ 0<t ∧ (2*T t+T u)^2 ≤ 18*T k := by
  let t := (k+1)/2
  let u := k+1-t
  have h : t+u=k+1 := by unfold t u; omega
  have ht : 0<t := by unfold t; omega
  refine ⟨t,u,h,ht,?_⟩
  have hh := times h
  have he : u=t ∨ u=t+1 := by unfold t u; omega
  rcases he with he|he
  · rw [he] at hh ⊢; linarith
  · rw [he,Ts] at hh ⊢; linarith [Tp k]

-- Squaring only in the positive-excess branch avoids any appeal to floating point.
theorem squareNet (hn : Fintype.card V = 2^k+r) (h : Thin A)
    (he : 0 < extra k A) (hr : 0<r) (hk : 0<k) :
    (extra k A)^2 * T k ^ 3 < 72 * (Fintype.card V:ℚ)^2 * (r:ℚ)^4 := by
  obtain ⟨t,u,hs,ht,hb⟩ := balanced k hk
  have hx := mainEstimate hn h hs ht he hr
  have ha := mul_pos (pow_pos (Tp k) 2) he
  have hy := mul_self_lt_mul_self ha.le hx
  have hz := mul_le_mul_of_nonneg_right hb
    (by positivity : (0:ℚ) ≤ 4 * (Fintype.card V:ℚ)^2 * (r:ℚ)^4)
  apply lt_of_mul_lt_mul_left _ (Tp k).le
  linarith only [hy,hz]
end

end GoodEdges
