import Exact
import Aggregate

open Finset
namespace GoodEdges
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] {A Z L : Net V} {e : Edge V}


/-- Theorem 2 in exact integer form. Natural-number subtraction takes the positive part.
For n=2^k+r and M=2^k, this is equivalent to
  2m - kn < 6 √2 (n/M) r² / √M
because the right side is strictly positive. -/
theorem theorem_two {k r n m : ℕ} (hn : n=2^k+r) (hr : 0<r) (hs : r<2^k)
    (hp : Possible n m) :
    (2*m-k*n)^2 * (2^k)^3 < 72*n^2*r^4 := by
  classical
  have hk : 0<k := by
    by_contra! h
    have : k=0 := by omega
    rw [this,pow_zero] at hs; omega
  by_cases hx : k*n < 2*m
  · obtain ⟨U,inst,L,label,hc,hl,hsim,hg⟩ := hp
    obtain ⟨A,h,ha⟩ := sortedNet hsim hg
    have he : (↑(2*m-k*n : ℕ) : ℚ) = extra k A := by
      unfold extra; rw [ha,hl,hc,Nat.cast_sub hx.le]; push_cast; rfl
    have h1 : 0 < extra k A := by
      rw [← he]
      exact_mod_cast Nat.sub_pos_of_lt hx
    have h2 := squareNet (hc.trans hn) h h1 hr hk
    rw [← he,hc] at h2
    unfold T at h2
    exact_mod_cast h2
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hx)]
    have h1 : 0<n := by omega
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    positivity

lemma range_arithmetic {M n r : ℕ} (hr : 0<r) (hs : 25*r^4 ≤ M) (hn : n=M+r) :
    72*n^2*r^4 < 4*M^3 := by
  have hh : r ≤ r^4 := by
    simpa using (Nat.pow_le_pow_right hr (show 1≤4 by decide))
  have h0 : 0<M := by omega
  have h1 : (10*n)^2 ≤ (11*M)^2 := Nat.pow_le_pow_left (by omega) _
  have h2 := Nat.mul_le_mul h1 hs
  have h3 : 0 < M^3 := by positivity
  linarith only [h2,h3]

/-- The even-order equality in Theorem 2, including the dyadic endpoint. -/
theorem exact_range {k r n : ℕ} (hn : n=2^k+r)
    (heven : Even n) (hs : 25*r^4 ≤ 2^k) :
    Exact n (k*n/2) := by
  obtain ⟨b,hb⟩ := heven
  have he : k*n/2 = k*b := by rw [hb]; ring_nf; omega
  constructor
  · change Possible n _
    rw [he,show n=2*b by omega]
    exact lower (by omega)
  · intro m hp
    change Possible n m at hp
    by_cases hz : r=0
    · classical
      obtain ⟨U,inst,L,label,hc,hl,hsi,hg⟩ := hp
      obtain ⟨A,h,ha⟩ := sortedNet hsi hg
      have ha1 := energy h k
      have hd : 0 ≤ ∑ j, ∑ i, D (2^k) A j i :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => dn ..
      rw [ha,hl,hc] at ha1
      have hnn : (n:ℚ) = (2:ℚ)^k := by exact_mod_cast (show n=2^k by omega)
      have hle : 2*(m:ℚ) ≤ k*n := by
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^k)
        linarith only [ha1,hd,congrArg (fun x : ℚ => (n:ℚ)*x) hnn]
      have : 2*m ≤ k*n := by exact_mod_cast hle
      omega
    · have hr : 0<r := by omega
      have h4 : r ≤ r^4 := by simpa using (Nat.pow_le_pow_right hr (show 1≤4 by decide))
      have h1 := theorem_two hn hr (by omega) hp
      have h2 := range_arithmetic hr hs hn
      by_contra! bad
      have h3 : 2 ≤ 2*m-k*n := by rw [hb] at *; rw [mul_add] at *; omega
      have hx : 4 ≤ (2*m-k*n)^2 := Nat.pow_le_pow_left h3 2
      exact (not_lt.mpr (Nat.mul_le_mul_right ((2^k)^3) hx)) (h1.trans h2)

theorem example8196 : Exact 8196 53274 :=
  exact_range (k:=13) (r:=4) (by decide) (by decide) (by decide)

#print axioms theorem_two
#print axioms exact_range
#print axioms example8196

end GoodEdges
