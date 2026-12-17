import Potential

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


noncomputable section
variable {v i j : V} {k t u : ℕ}

def gap (k : ℕ) (p : ℚ) := max (1-T k*p) 0
def input (k : ℕ) (L : Net V) (i : V) := ∑ j, gap k (P L j i)
def output (k : ℕ) (L : Net V) (j : V) := ∑ i, gap k (P L j i)

lemma memPos {A : Net V} (hp : 0 < P A v i) : i ∈ S A v := by
  by_contra hn; exact hp.ne' (zeroMass hn).1

lemma times (h : t+u=k+1) : T t * T u = 2*T k := by
  unfold T; rw [← pow_add,h,pow_succ,mul_comm]

lemma part {x p y : ℚ} (h : t+u=k+1) (hp : 0 ≤ p)
    (hx : T t*x ≤ 1) (hy : 0 < p → y = x*p) :
    T k*(p-short u p) ≤ T t * gap k y := by
  unfold short
  have hn : 0 ≤ T t * gap k y := mul_nonneg (Tp t).le (le_max_right ..)
  split
  · simpa using hn
  · rename_i hb
    rcases hp.eq_or_lt with hh|hh
    · rw [← hh]; simpa using hn
    rw [hy hh] at *
    have ha : 2*T k*p ≤ T t := by
      rw [← times h,mul_assoc]
      exact mul_le_of_le_one_right (Tp ..).le (not_lt.mp hb)
    have hc := mul_le_mul_of_nonneg_right hx (mul_nonneg (Tp k).le hp)
    have hd := mul_le_mul_of_nonneg_left (le_max_left (1-T k*(x*p)) 0) (Tp t).le
    unfold gap; linarith

lemma charge (h : Thin (Z.reverse ++ A)) (hs : t+u=k+1)
    (hp : 0 < P A v i) (hq : 0 < P Z v j)
    (ht : T t * P A v i = 1) (hu : T u * P Z v j ≤ 1) :
    T k ≤ T t * input k (Z.reverse ++ A) i +
      T u * output k (Z.reverse ++ A) j + T k * T t * bill t u A Z v i := by
  have ha : T k * (1 - sh u Z v) ≤ T t * input k (Z.reverse ++ A) i := by
    rw [← prob Z v,sh,← sum_sub_distrib,input,mul_sum,mul_sum]
    apply sum_le_sum; intro j _
    exact part hs (pp ..) ht.le (fun hp' => trunc h (memPos hp) (memPos hp'))
  have hb : T k * (1 - sh t A v) ≤ T u * output k (Z.reverse ++ A) j := by
    rw [← prob A v,sh,← sum_sub_distrib,output,mul_sum,mul_sum]
    apply sum_le_sum; intro i _
    apply part (show u+t=k+1 by omega) (pp ..) hu
    intro hi; rw [mul_comm]; exact trunc h (memPos hi) (memPos hq)
  have hc := mul_nonneg (Tp k).le
    (mul_nonneg (sub_nonneg.mpr (shbounds t A v).2) (sub_nonneg.mpr (shbounds u Z v).2))
  unfold bill fee
  rw [← mul_assoc, mul_assoc (T k) (T t),ht,mul_one]
  linarith

lemma bothPos (h : Thin (e::Z)) (hv : touches e v) (hw : touches e i)
    (hj : 0 < P Z v j) : 0 < P (e::Z) i j := by
  rcases halves h hw j with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hv with rfl|rfl <;> linarith

lemma smaller (h : Thin A) (hp : 0 < P A v i) (ht : T t * P A v i < 1) :
    T t * (2*P A v i) ≤ 1 := by
  obtain ⟨d,hd,_⟩ := depth h (memPos hp)
  unfold T at *
  have hx : t < d := by
    by_contra! hz
    have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hz) hp.le
    linarith
  rw [← mul_assoc,← pow_succ]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hx) hp.le).trans hd.le

lemma walkBack (h : Thin (Z.reverse ++ A)) (hs : t+u=k+1) (ht : 0<t)
    (hp : 0 < P A v i) (hq : 0 < P Z v j)
    (hx : T t * P A v i ≤ 1) (hy : 2*T k * P (Z.reverse ++ A) j i ≤ 1) :
    T k ≤ T t * input k (Z.reverse ++ A) i +
      T u * output k (Z.reverse ++ A) j + T k * T t * R t u A Z i := by
  induction A generalizing Z v with
  | nil =>
    have hev : v=i := by by_contra he; simp [P,mat,he] at hp
    subst v; simp [P,mat] at hx; unfold T at hx
    have hl : (2:ℚ)^1 ≤ 2^t := pow_le_pow_right₀ (by norm_num) ht
    norm_num at hl; linarith
  | cons e A ih =>
    have h' := before h
    by_cases hh : touches e v ∧ T t * P (e::A) v i = 1
    · obtain ⟨hv,he⟩ := hh
      have hu : T u * P Z v j ≤ 1 := by
        rw [trunc h (memPos hp) (memPos hq),← times hs] at hy
        calc
          _ = T t * T u * (P (e::A) v i * P Z v j) := by
            rw [mul_mul_mul_comm,he,one_mul]
          _ ≤ 1 := hy
      apply (charge h hs hp hq he hu).trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Tp ..).le (Tp ..).le)
      rw [R]
      have ha := billPos t u (e::A) Z e.a i
      have hb := billPos t u (e::A) Z e.b i
      have hc := Rpos t u A (e::Z) i
      rcases hv with rfl|rfl <;> linarith
    have ex : ∃ w, 0 < P A w i ∧ 0 < P (e::Z) w j ∧ T t * P A w i ≤ 1 := by
      by_cases hv : touches e v
      · have hl := smaller h.early hp (hx.lt_of_ne fun he => hh ⟨hv,he⟩)
        rcases halves h.early hv i with ⟨ha,_⟩|⟨ha,_⟩
        · exact ⟨e.a,by linarith,bothPos h'.late hv (left _) hq,by rw [ha]; exact hl⟩
        · exact ⟨e.b,by linarith,bothPos h'.late hv (right _) hq,by rw [ha]; exact hl⟩
      · exact ⟨v,by simpa only [P,mat,if_neg hv] using hp,by simpa only [P,mat,if_neg hv] using hq,
          by simpa only [P,mat,if_neg hv] using hx⟩
    obtain ⟨w,hw,hw',hw''⟩ := ex
    have hi := ih h' hw hw' hw'' (by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hy)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hi
    apply hi.trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Tp ..).le (Tp ..).le)
    rw [R]; exact le_add_of_nonneg_right (add_nonneg (billPos ..) (billPos ..))

lemma covered (h : Thin A) (hs : t+u=k+1) (ht : 0<t)
    (hp : 0 < P A j i) (hy : 2*T k * P A j i ≤ 1) :
    T k ≤ T t * input k A i + T u * output k A j + T k * T t * R t u A [] i := by
  have h1 : 1 ≤ T u := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)
  have hx : T t * P A j i ≤ 1 := by
    rw [← times hs] at hy
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Tp ..).le h1) hp.le) hy
  exact walkBack (Z:=[]) h hs ht hp (by simp [P,mat]) hx hy
end

end GoodEdges
