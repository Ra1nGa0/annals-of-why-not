import Cover

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


noncomputable section
variable {k t u r : ℕ} {v i j : V}

def dev (k : ℕ) (p : ℚ) := max (T k*p-1) 0
def G (k : ℕ) (A : Net V) := ∑ j, output k A j
def B (k : ℕ) (A : Net V) := ∑ j, ∑ i, dev k (P A j i)
def extra (k : ℕ) (A : Net V) : ℚ := 2*A.length - k*(Fintype.card V:ℚ)

lemma gp (k : ℕ) (x : ℚ) : 0 ≤ gap k x := le_max_right ..
lemma dp (k : ℕ) (x : ℚ) : 0 ≤ dev k x := le_max_right ..
lemma gapDev (k : ℕ) (p : ℚ) : gap k p = 1 - T k*p + dev k p := by
  unfold gap dev
  rcases le_total (T k*p) 1 with h|h
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring

lemma gapRow (hn : Fintype.card V = 2^k+r) (f : V → ℚ) (h : ∑ i, f i = 1) :
    ∑ i, gap k (f i) = r + ∑ i, dev k (f i) := by
  simp only [gapDev,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,card_univ,nsmul_eq_mul,hn,T]
  push_cast; ring

lemma g_eq (hn : Fintype.card V = 2^k+r) (A : Net V) :
    G k A = (Fintype.card V:ℚ)*r + B k A := by
  have hh (j : V) : output k A j = r + ∑ i, dev k (P A j i) := gapRow hn _ (prob A j)
  simp only [G,hh,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,B]

lemma g_lt (hn : Fintype.card V = 2^k+r) (h : Thin A) (he : 0 < extra k A) :
    G k A < 2*Fintype.card V*(r:ℚ) := by
  have hb : T k * (2*A.length) + B k A ≤
      (Fintype.card V:ℚ)*((Fintype.card V:ℚ)+((k:ℚ)-1)*T k) := by
    simpa [D,X,B,dev,T] using energy h k
  have h1 : (Fintype.card V:ℚ) = T k+r := by unfold T; exact_mod_cast hn
  have hx := mul_pos (Tp k) he
  unfold extra at hx; rw [g_eq hn]
  linarith only [hb,hx,congrArg (fun x : ℚ => (Fintype.card V:ℚ)*x) h1]

lemma tailCost (h : Thin A) (hs : t+u=k+1) (j i : V) :
    T k * ((cost A j i - k*P A j i) + tailSum t u (P A j i)) ≤ gap k (P A j i) := by
  by_cases hi : i ∈ S A j
  · obtain ⟨d,h1,h2⟩ := depth h hi
    have hb := tailBound t u d (pp A j i) h1
    rw [hs,Nat.add_sub_cancel] at hb
    rw [h2]
    rcases le_total d k with hd|hd
    · rw [Nat.cast_sub hd] at hb
      exact (mul_nonpos_of_nonneg_of_nonpos (Tp k).le
        (show (d:ℚ)*P A j i - k*P A j i + tailSum t u (P A j i) ≤ 0 by linarith)).trans (gp ..)
    · rw [Nat.sub_eq_zero_of_le hd] at hb
      simp only [Nat.cast_zero,zero_mul] at hb
      have hx := scalar d k _ (pp ..) h1
      unfold gap T; apply le_trans _ (le_max_left ..)
      have h3 := mul_nonpos_of_nonneg_of_nonpos (Tp k).le hb
      have h4 := dp k (P A j i)
      unfold dev at h4; unfold T at h3 h4; linarith
  · obtain ⟨hp,hc⟩ := zeroMass hi
    rw [hp,hc,tailZero]; simp [gap]

lemma extraSum (k : ℕ) (A : Net V) :
    ∑ j, ∑ i, (cost A j i - k*P A j i) = extra k A := by
  simp only [sum_sub_distrib,← mul_sum,prob,mul_one,total,sum_const,card_univ,nsmul_eq_mul,extra]
  ring

lemma residual (h : Thin A) (hs : t+u=k+1) (he : 0 < extra k A) :
    T k * (∑ i, R t u A [] i) ≤ G k A := by
  have h1 : ∑ i, R t u A [] i ≤ ∑ j, ∑ i, tailSum t u (P A j i) :=
    (Rsum (Z:=[]) h t u).trans (sum_le_sum fun j _ => potEnd t u A j)
  have h2 := sum_le_sum (s:=univ) (fun j _ =>
    sum_le_sum (s:=univ) (fun i _ => tailCost h hs j i))
  simp only [← mul_sum,sum_add_distrib,extraSum] at h2
  apply le_trans _ h2
  exact mul_le_mul_of_nonneg_left (by linarith) (Tp k).le

-- A fractional cover. Costs are scaled by M = 2^k, with a cap of M at each vertex.
def leftCost (t u k : ℕ) (A : Net V) (i : V) :=
  min (T k) (T t*input k A i + T k*T t*R t u A [] i)
def rightCost (u k : ℕ) (A : Net V) (j : V) :=
  min (T k) (T u*output k A j)

lemma lpos (t u k : ℕ) (A : Net V) (i : V) : 0 ≤ leftCost t u k A i :=
  le_min (Tp ..).le (add_nonneg (mul_nonneg (Tp ..).le (sum_nonneg fun _ _ => gp ..))
    (mul_nonneg (mul_nonneg (Tp ..).le (Tp ..).le) (Rpos ..)))
lemma rpos (u k : ℕ) (A : Net V) (j : V) : 0 ≤ rightCost u k A j :=
  le_min (Tp ..).le (mul_nonneg (Tp ..).le (sum_nonneg fun _ _ => gp ..))

lemma cap (h : Thin A) (hs : t+u=k+1) (ht : 0<t) (hp : 0 < P A j i)
    (hy : 2*T k * P A j i ≤ 1) :
    T k ≤ leftCost t u k A i + rightCost u k A j := by
  have h' := covered h hs ht hp hy
  have hl := lpos t u k A i; have hr := rpos u k A j
  unfold leftCost rightCost at *
  rw [min_def,min_def] at *
  split_ifs at * <;> linarith

lemma singleCell (h : Thin A) (hs : t+u=k+1) (ht : 0<t) (j i : V) :
    T k * (T k * (cost A j i - k*P A j i) + 2*dev k (P A j i)) ≤
      (leftCost t u k A i + rightCost u k A j)*gap k (P A j i) := by
  have hn := add_nonneg (lpos t u k A i) (rpos u k A j)
  by_cases hi : i ∈ S A j
  · obtain ⟨d,h1,h2⟩ := depth h hi
    have h0 := scalar d k _ (pp ..) h1
    have bound : T k * (cost A j i - k*P A j i) + 2*dev k (P A j i) ≤ gap k (P A j i) := by
      rw [gapDev,h2]; unfold dev T; linarith
    apply le_trans (mul_le_mul_of_nonneg_left bound (Tp ..).le)
    by_cases hp : 1 ≤ T k*P A j i
    · rw [gap,max_eq_right (by linarith)]; simp
    have hpos : 0 < P A j i := (pp ..).lt_of_ne (by intro hh; rw [← hh] at h1; norm_num at h1)
    have hh : 2*T k * P A j i ≤ 1 := by
      rw [mul_comm 2, mul_assoc]; exact smaller h hpos (lt_of_not_ge hp)
    exact mul_le_mul_of_nonneg_right (cap h hs ht hpos hh) (gp ..)
  · obtain ⟨hp,hc⟩ := zeroMass hi
    apply le_trans _ (mul_nonneg hn (gp ..))
    rw [hc,hp]; norm_num [dev]
end

end GoodEdges
