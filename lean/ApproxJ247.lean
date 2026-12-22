import MomentJ247

namespace Mine247.J
open Finset H
open scoped Classical
noncomputable section

def base (j : ℕ) : ℝ := 1 + (j:ℝ)*2^(j-1)
def cut (t L : ℕ) := t+L+2

variable {A : Set ℕ} {j d t L W N : ℕ}

theorem count_le (A : Set ℕ) (N : ℕ) (hj : j ≤ d) :
    ((points A N).card : ℝ)^j ≤ ((N:ℝ)+1)^d := by
  have h : (points A N).card ≤ N+1 := (card_filter_le _ _).trans (card_range _).le
  exact (pow_le_pow_left₀ (by positivity) (show ((points A N).card:ℝ) ≤ N+1 by exact_mod_cast h) j).trans
    (pow_le_pow_right₀ (by simp) hj)

theorem approx (h : Clear (points A (cut t L)) j t L W) (hp : W < L) (hj : j ≤ d) :
    ∃ Z : ℤ, |(2:ℝ)^t * D.val 2 A ^ j - ((2:ℝ)^L*Z + hits (points A (cut t L)) j t W)| ≤
      base j * ((cut t L:ℝ)+1)^d / 2^L := by
  let N := cut t L
  let x := D.val 2 A
  obtain ⟨Z,hZ⟩ := moment h hp
  refine ⟨Z,?_⟩
  have low : 0 ≤ z A N := z_nonneg _ _
  have mid : z A N ≤ x := le_x _ _
  have hi : x ≤ 2 := x_le _
  have tail : 2^t * |x - z A N| ≤ 1 / 2^L := by
    have e := (D.tail (b:=2) le_rfl A (t+L)).2
    rw [Nat.cast_ofNat,show t+L+3 = N+1 by rfl,← z_eq,pow_add] at e
    rw [abs_of_nonneg (sub_nonneg.mpr mid),le_div_iff₀ (by positivity)]
    unfold x
    linarith
  have B : max |x| |z A N| ≤ 2 := by
    rw [abs_of_nonneg (low.trans mid),abs_of_nonneg low]
    exact max_le hi (mid.trans hi)
  have bd : |(2:ℝ)^t*x^j - 2^t*z A N^j| ≤ (j:ℝ)*2^(j-1)/2^L := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^t)]
    apply (mul_le_mul_of_nonneg_left (abs_pow_sub_pow_le x (z A N) j) (by positivity : 0 ≤ (2:ℝ)^t)).trans
    rw [← mul_assoc,← mul_assoc]
    have hb := pow_le_pow_left₀ (by positivity : 0 ≤ max |x| |z A N|) B (j-1)
    apply (mul_le_mul (mul_le_mul_of_nonneg_right tail (Nat.cast_nonneg (α:=ℝ) j)) hb
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  apply (abs_sub_le _ ((2:ℝ)^t*z A N^j) _).trans
  apply (add_le_add bd hZ).trans
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
  have one : (1:ℝ) ≤ ((N:ℝ)+1)^d := one_le_pow₀ (by simp)
  have mul := le_mul_of_one_le_right (show 0 ≤ (j:ℝ)*2^(j-1) by positivity) one
  unfold base
  change _ ≤ (1+(j:ℝ)*2^(j-1))*((N:ℝ)+1)^d
  linarith [count_le A N hj]

end
end Mine247.J
#print axioms Mine247.J.approx
