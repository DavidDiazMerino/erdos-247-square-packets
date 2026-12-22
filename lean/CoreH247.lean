import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Algebraic.Defs

/-! Digit and counting lemmas extracted from the earlier project to minimize imports. -/
namespace Mine247
open Filter Finset
open scoped Classical
noncomputable section
noncomputable def points (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (· ∈ A)

namespace Schedule
theorem in_points {A : Set ℕ} {n i : ℕ} : i ∈ points A n ↔ i ≤ n ∧ i ∈ A := by
  simp [points]

end Schedule
noncomputable def flag (A : Set ℕ) (n : ℕ) : ℤ := if n ∈ A then 1 else 0

theorem flag_bound (A : Set ℕ) (n : ℕ) : |(flag A n:ℝ)| ≤ 1 := by
  unfold flag
  split <;> norm_num

variable {ι : Type} {a : ι → ℕ → ℤ} {b : ℕ} {M : ℝ}
theorem digit_sum (hb : 2 ≤ b) (ha : ∀ x n, |(a x n : ℝ)| ≤ M) (x : ι) :
    Summable (fun n => (a x n : ℝ) / (b:ℝ)^n) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hr : 1 / (b:ℝ) < 1 := (div_lt_one (by linarith : (0:ℝ)<b)).mpr hb'
  apply Summable.of_abs
  apply Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      _ ((summable_geometric_of_lt_one (by positivity) hr).mul_left M)
  intro n
  rw [abs_div, abs_of_pos (by positivity : 0 < (b:ℝ)^n), one_div_pow, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (ha _ _) (by positivity)

namespace D

noncomputable def val (b : ℕ) (A : Set ℕ) :=
  ∑' i : ℕ, (flag A i:ℝ) / (b:ℝ)^i

theorem digits {b : ℕ} (hb : 2 ≤ b) (A : Set ℕ) :
    HasSum (fun i => (flag A i:ℝ) / (b:ℝ)^i) (val b A) :=
  (digit_sum (a:=fun _ : Unit => flag A) hb (fun _ => flag_bound _) ()).hasSum

theorem tail {b : ℕ} (hb : 2 ≤ b) (A : Set ℕ) (n : ℕ) :
    0 ≤ (b:ℝ)^n*(val b A - ∑ i ∈ range (n+3), (flag A i:ℝ)/(b:ℝ)^i) ∧
    (b:ℝ)^n*(val b A - ∑ i ∈ range (n+3), (flag A i:ℝ)/(b:ℝ)^i) ≤ 1/4 := by
  have H := ((hasSum_nat_add_iff' (n+3)).mpr (digits hb A)).mul_left ((b:ℝ)^n)
  have bp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have pos : (0:ℝ) < b := by linarith
  constructor
  · apply hasSum_le _ hasSum_zero H
    intro i
    unfold flag
    split <;> simp only [Int.cast_zero,Int.cast_one] <;> positivity
  have K := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).div_const 8
  rw [show (1:ℝ)/4 = (1-1/2)⁻¹ / 8 by norm_num]
  apply hasSum_le _ H K
  intro i
  have h : (flag A (i+(n+3)):ℝ) ≤ 1 := (le_abs_self _).trans (flag_bound _ _)
  rw [← mul_div_assoc,show i+(n+3) = n+(i+3) by omega,pow_add _ n,
    mul_div_mul_left _ _ (by positivity),one_div_pow,div_div]
  rw [show i+(n+3)=n+(i+3) by omega] at h
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (b:ℝ)^(i+3))).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by simpa only [pow_add,show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) bp (i+3))

end D
end
end Mine247
#print axioms Mine247.D.tail
