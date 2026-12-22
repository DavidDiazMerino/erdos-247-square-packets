import ApproxJ247

/-! Any fixed relation forces exact cancellation of signed multiplicities. -/
namespace Mine247.J
open Finset
open scoped Classical
noncomputable section

def cost (c : ℕ → ℤ) (d : ℕ) := ∑ j ∈ range (d+1), |(c j:ℝ)| * base j

variable {A : Set ℕ} {d t L W : ℕ}

theorem int_zero (z : ℤ) (h : |(z:ℝ)| < 1) : z = 0 := by
  by_contra e
  exact (not_le_of_gt h) (by exact_mod_cast Int.one_le_abs e)

theorem balance (c : ℕ → ℤ)
    (root : ∑ j ∈ range (d+1), (c j:ℝ) * D.val 2 A ^ j = 0)
    (hp : W < L)
    (space : cost c d * ((cut t L:ℝ)+1)^d * 2^W < 2^L)
    (clear : ∀ j ≤ d, Clear (points A (cut t L)) j t L W) :
    ∑ j ∈ range (d+1), c j * (hits (points A (cut t L)) j t W:ℤ) = 0 := by
  let S := points A (cut t L)
  let R := range (d+1)
  let B := ((cut t L:ℝ)+1)^d
  let f (j : ℕ) := (c j:ℝ) * D.val 2 A ^ j
  have ap (j : ℕ) (hj : j ≤ d) := approx (clear j hj) hp hj
  choose! Z hZ using ap
  let U := ∑ j ∈ R, c j * Z j
  let V := ∑ j ∈ R, c j * (hits S j t W:ℤ)
  have bd : |(2:ℝ)^t * (∑ j ∈ R, f j) - (2^L*(U:ℝ)+(V:ℝ))| ≤ cost c d * B / 2^L := by
    unfold U V cost
    rw [Int.cast_sum,Int.cast_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,
      sum_mul,div_eq_mul_inv,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    have le : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    push_cast
    have z := mul_le_mul_of_nonneg_left (hZ j le) (abs_nonneg (c j:ℝ))
    rw [← abs_mul] at z
    unfold f
    convert z using 1
    · congr 1;ring
    · unfold B; ring
  change (∑ j ∈ R, f j) = 0 at root
  rw [root,mul_zero,zero_sub,abs_neg] at bd
  have eq : (2:ℤ)^L * U + V = 0 := by
    apply int_zero
    push_cast
    have nc : 0 ≤ cost c d := sum_nonneg (fun j _ => by unfold base; positivity)
    have nb : 0 ≤ B := by unfold B; positivity
    exact bd.trans_lt ((div_lt_one (by positivity)).mpr
      (lt_of_le_of_lt (le_mul_of_one_le_right (mul_nonneg nc nb)
        (one_le_pow₀ (by norm_num))) space))
  have bound : |(V:ℝ)| < 2^L := by
    apply lt_of_le_of_lt _ space
    unfold V cost
    rw [Int.cast_sum,sum_mul,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    have le : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (hits S j t W:ℝ)),mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have cnt : (hits S j t W:ℝ) ≤ (S.card:ℝ)^j * 2^W := by exact_mod_cast cap S j t W
    apply cnt.trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (count_le A (cut t L) le).trans
    apply le_mul_of_one_le_left (by positivity)
    unfold base
    exact le_add_of_nonneg_right (by positivity)
  have zero : U = 0 := by
    apply int_zero
    have e : (V:ℝ) = -((2:ℝ)^L * (U:ℝ)) := by
      have q : (2:ℝ)^L * (U:ℝ) + V = 0 := by exact_mod_cast eq
      linarith
    rw [e,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^L)] at bound
    exact lt_of_mul_lt_mul_left (by simpa using bound : (2:ℝ)^L * |(U:ℝ)| < 2^L * 1) (by positivity)
  rw [zero,mul_zero,zero_add] at eq
  exact eq

end
end Mine247.J
#print axioms Mine247.J.balance
