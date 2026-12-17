import Rectangle

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


noncomputable section
variable {v i j : V} {k t u : ℕ}
def T (t : ℕ) := (2:ℚ)^t
lemma Tp (t : ℕ) : 0 < T t := by unfold T; positivity
lemma Ts (t : ℕ) : T (t+1) = 2*T t := by simp [T,pow_succ,mul_comm]

-- Mass on paths with depth strictly less than the cutoff.
def short (t : ℕ) (p : ℚ) := if 1 < T t*p then p else 0
def sh (t : ℕ) (A : Net V) (v : V) := ∑ i, short t (P A v i)

lemma shbounds (t : ℕ) (A : Net V) (v : V) : 0 ≤ sh t A v ∧ sh t A v ≤ 1 := by
  unfold sh
  constructor
  · apply sum_nonneg; intro i _; unfold short; split <;> first | exact pp .. | exact le_rfl
  · rw [← prob A v]; apply sum_le_sum; intro i _
    unfold short; split <;> first | exact pp .. | exact le_rfl

lemma halves (ht : Thin (e::A)) (hv : touches e v) (i : V) :
    (P A e.a i = 2*P (e::A) v i ∧ P A e.b i = 0) ∨
    (P A e.b i = 2*P (e::A) v i ∧ P A e.a i = 0) := by
  have he : 2*P (e::A) v i = P A e.a i + P A e.b i := by
    simp only [P,mat,if_pos hv]; ring
  rw [he]
  by_cases h : i ∈ S A e.a
  · have hb : i ∉ S A e.b := fun hh => disjoint_left.mp (disj ht) h hh
    left; rw [(zeroMass hb).1]; simp
  · right; rw [(zeroMass h).1]; simp

lemma shstep (ht : Thin (e::A)) (hv : touches e v) (t : ℕ) :
    2 * sh (t+1) (e::A) v = sh t A e.a + sh t A e.b := by
  unfold sh; rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  have hs (p : ℚ) : 2 * short (t+1) p = short t (2*p) := by
    simp only [short, Ts,show ∀ x y : ℚ, 2*x*y=x*(2*y) by intros; ring]
    split <;> ring
  rw [hs]
  have h0 : short t 0 = 0 := by simp [short]
  rcases halves ht hv i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb,h0] <;> ring

lemma shzero (A : Net V) (v : V) : sh 0 A v = 0 := by
  apply sum_eq_zero; intro i _
  have hh : P A v i ≤ 1 := by
    rw [← prob A v]; exact single_le_sum (fun j _ => pp A v j) (mem_univ i)
  simp [short,T,not_lt.mpr hh]

def pot (t u : ℕ) (A Z : Net V) (v : V) : ℚ :=
  match u with
  | 0 => 0
  | u+1 => sh t A v * sh (u+1) Z v + pot (t+1) u A Z v

lemma potpos (t u : ℕ) (A Z : Net V) (v : V) : 0 ≤ pot t u A Z v := by
  induction u generalizing t with
  | zero => exact le_rfl
  | succ u ih =>
    rw [pot]; exact add_nonneg (mul_nonneg (shbounds ..).1 (shbounds ..).1) (ih _)

def fee (t u : ℕ) (A Z : Net V) (v : V) := sh t A v * sh u Z v
lemma feePos (t u : ℕ) (A Z : Net V) (v : V) : 0 ≤ fee t u A Z v :=
  mul_nonneg (shbounds ..).1 (shbounds ..).1

-- A telescoping identity replaces the double count over all short routes.
lemma localPot (ha : Thin (e::A)) (hz : Thin (e::Z)) (t u : ℕ) :
    pot t u (e::A) Z e.a + pot t u (e::A) Z e.b =
    pot t u A (e::Z) e.a + pot t u A (e::Z) e.b +
    (fee t u (e::A) Z e.a + fee t u (e::A) Z e.b) := by
  induction u generalizing t with
  | zero => simp [pot,fee,shzero]
  | succ u ih =>
    have aa := shstep ha (left e) t
    have ab := shstep ha (right e) t
    have za := shstep hz (left e) u
    have zb := shstep hz (right e) u
    simp only [pot,fee]
    specialize ih (t+1)
    unfold fee at ih
    linarith only [ih,
      congrArg (fun x : ℚ => x * sh u Z e.a) aa,congrArg (fun x : ℚ => x * sh u Z e.b) ab,
      congrArg (fun x : ℚ => x * sh t A e.a) za,congrArg (fun x : ℚ => x * sh t A e.b) zb]

lemma potStay (A Z : Net V) (hv : ¬ touches e v) (t u : ℕ) :
    pot t u (e::A) Z v = pot t u A (e::Z) v := by
  induction u generalizing t with
  | zero => rfl
  | succ u ih =>
    rw [pot,pot,ih]
    simp only [sh,P,mat,if_neg hv]

def bill (t u : ℕ) (A Z : Net V) (v i : V) := P A v i * fee t u A Z v
lemma billPos (t u : ℕ) (A Z : Net V) (v i : V) : 0 ≤ bill t u A Z v i :=
  mul_nonneg (pp ..) (feePos ..)

def R (t u : ℕ) : Net V → Net V → V → ℚ
  | [], _, _ => 0
  | e::A,Z,i => R t u A (e::Z) i + (bill t u (e::A) Z e.a i + bill t u (e::A) Z e.b i)

lemma Rpos (t u : ℕ) (A Z : Net V) (i : V) : 0 ≤ R t u A Z i := by
  induction A generalizing Z with
  | nil => exact le_rfl
  | cons e A ih => rw [R]; exact add_nonneg (ih _) (add_nonneg (billPos ..) (billPos ..))

lemma before (h : Thin (Z.reverse ++ e::A)) : Thin ((e::Z).reverse ++ A) := by
  simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h

lemma Rsum (h : Thin (Z.reverse ++ A)) (t u : ℕ) :
    ∑ i, R t u A Z i ≤ ∑ v, pot t u A Z v := by
  induction A generalizing Z with
  | nil => simp only [R,sum_const_zero]; exact sum_nonneg fun _ _ => potpos ..
  | cons e A ih =>
    have h' := before h
    specialize ih h'
    rw [splitSum e (pot t u A (e::Z))] at ih
    simp only [R,bill,sum_add_distrib,← sum_mul,prob,one_mul]
    rw [splitSum e (pot t u (e::A) Z),localPot h.early h'.late]
    have he : ∑ v ∈ (univ.erase e.a).erase e.b, pot t u (e::A) Z v =
        ∑ v ∈ (univ.erase e.a).erase e.b, pot t u A (e::Z) v :=
      sum_congr rfl fun _ hv => potStay A Z (untouched hv) t u
    rw [he]; linarith

def tailSum (t u : ℕ) (p : ℚ) : ℚ :=
  match u with
  | 0 => 0
  | u+1 => short t p + tailSum (t+1) u p

lemma potEnd (t u : ℕ) (A : Net V) (v : V) :
    pot t u A [] v ≤ ∑ i, tailSum t u (P A v i) := by
  induction u generalizing t with
  | zero => simp [pot,tailSum]
  | succ u ih =>
    simp only [pot,tailSum,sum_add_distrib]
    exact add_le_add (mul_le_of_le_one_right (shbounds ..).1 (shbounds ..).2) (ih _)

lemma tailZero (t u : ℕ) : tailSum t u 0 = 0 := by
  induction u generalizing t with
  | zero => rfl
  | succ u ih => simp [tailSum,short,ih]

lemma simpleTail (t u : ℕ) {p : ℚ} (hp : 0 ≤ p) : tailSum t u p ≤ u*p := by
  induction u generalizing t with
  | zero => simp [tailSum]
  | succ u ih =>
    rw [tailSum]; push_cast
    have hs : short t p ≤ p := by unfold short; split <;> first | exact le_rfl | exact hp
    linarith [ih (t+1)]

lemma tailBound (t u d : ℕ) {p : ℚ} (hp : 0 ≤ p) (hd : T d * p = 1) :
    tailSum t u p ≤ ((↑(t+u-1-d : ℕ)) : ℚ)*p := by
  induction u generalizing t with
  | zero => rw [tailSum]; positivity
  | succ u ih =>
    rw [tailSum]
    by_cases hh : d < t
    · rw [← tailSum]
      exact (simpleTail t (u+1) hp).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show u+1 ≤ t+(u+1)-1-d by omega)) hp)
    · have h1 : T t * p ≤ 1 := by
        calc
          _ ≤ T d * p := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : t ≤ d)) hp
          _ = 1 := hd
      rw [short,if_neg (not_lt.mpr h1),zero_add,show t+(u+1)=t+1+u by omega]
      exact ih _
end

end GoodEdges
