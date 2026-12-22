import CoreH247

/-! Quadratic relations and binary truncations. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

def z (A : Set ℕ) (n : ℕ) : ℝ := ∑ i ∈ points A n, 1/(2:ℝ)^i
def poly (a : ℕ) (b c : ℤ) (x : ℝ) : ℝ := a*x^2 + b*x + c
def Quiet (A : Set ℕ) (n t : ℕ) := ∀ j ∈ A, n < j → t < j

variable {A : Set ℕ} {a n t k : ℕ} {b c : ℤ}

theorem z_eq (A : Set ℕ) (n : ℕ) :
    z A n = ∑ i ∈ range (n+1), (flag A i:ℝ)/(2:ℝ)^i := by
  simp only [z,points,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [flag,h]

theorem le_x (A : Set ℕ) (n : ℕ) : z A n ≤ D.val 2 A := by
  rw [z_eq,← (D.digits (b:=2) le_rfl A).tsum_eq]
  norm_num only [Nat.cast_ofNat]
  have hs := (D.digits (b:=2) le_rfl A).summable
  norm_num only [Nat.cast_ofNat] at hs
  exact hs.sum_le_tsum _ (fun j _ => by unfold flag;split <;> norm_num)

theorem z_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ z A n :=
  sum_nonneg (fun _ _ => by positivity)

theorem x_le (A : Set ℕ) : D.val 2 A ≤ 2 := by
  have K := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  rw [show (1-(1:ℝ)/2)⁻¹ = 2 by norm_num] at K
  apply hasSum_le _ (D.digits (b:=2) le_rfl A) K
  intro j
  rw [one_div_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (flag_bound A j)) (by positivity)

theorem z_inc {j : ℕ} (hj : j ∈ A) (lo : n < j) (hi : j ≤ t) : z A n < z A t := by
  have sub : points A n ⊆ points A t := fun i h => by
    obtain ⟨le,mem⟩ := Schedule.in_points.mp h
    exact Schedule.in_points.mpr ⟨by omega,mem⟩
  have hit : j ∈ points A t \ points A n := mem_sdiff.mpr ⟨Schedule.in_points.mpr ⟨hi,hj⟩,
      fun h => (not_le_of_gt lo) (Schedule.in_points.mp h).1⟩
  have pos : 0 < ∑ i ∈ points A t \ points A n, 1/(2:ℝ)^i :=
    sum_pos (fun _ _ => by positivity) ⟨j,hit⟩
  unfold z
  rw [← sum_sdiff sub (f:=fun i => 1/(2:ℝ)^i)]
  linarith

theorem away (inf : A.Infinite) (ha : 0 < a) (root : poly a b c (D.val 2 A) = 0) :
    ∃ B, ∀ n ≥ B, poly a b c (z A n) ≠ 0 := by
  have line (n) (hn : poly a b c (z A n) = 0) :
      (a:ℝ)*(D.val 2 A + z A n) + b = 0 := by
    obtain ⟨j,hj,gt⟩ := inf.exists_gt n
    have ne := sub_ne_zero.mpr ((z_inc hj gt le_rfl).trans_le (le_x _ _)).ne'
    apply (mul_eq_zero.mp _).resolve_left ne
    unfold poly at *
    nlinarith
  by_cases ex : ∃ n, poly a b c (z A n) = 0
  · obtain ⟨n,h⟩ := ex
    obtain ⟨j,hj,gt⟩ := inf.exists_gt n
    refine ⟨j,fun t ht e => ?_⟩
    linarith [line n h,line t e,mul_lt_mul_of_pos_left (z_inc hj gt ht) (by positivity : 0 < (a:ℝ))]
  exact ⟨0,fun n _ h => ex ⟨n,h⟩⟩

theorem small (root : poly a b c (D.val 2 A) = 0)
    (size : 4*(a:ℝ)+|(b:ℝ)| < 2^k)
    (nt : n ≤ t) (gap : Quiet A n (t+k+2)) :
    2^t * |poly a b c (z A n)| < (1:ℝ) := by
  have eq : points A (t+k+2) = points A n := by
    ext j
    rw [Schedule.in_points,Schedule.in_points]
    exact ⟨fun h => ⟨le_of_not_gt fun g => (not_lt_of_ge h.1) (gap _ h.2 g),h.2⟩,
      fun h => ⟨by omega,h.2⟩⟩
  have tail := (D.tail (b:=2) le_rfl A (t+k)).2
  rw [Nat.cast_ofNat,show t+k+3=t+k+2+1 by omega,←z_eq] at tail
  have e : z A (t+k+2) = z A n := by unfold z;rw [eq]
  rw [e,pow_add] at tail
  let x := D.val 2 A
  have le : z A n ≤ x := le_x _ _
  have bound : |(a:ℝ)*(x+z A n)+b| ≤ 2^k := by
    apply (abs_add_le _ _).trans
    have u : x ≤ 2 := x_le _
    have := z_nonneg A n
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    linarith [mul_le_mul_of_nonneg_left (show x+z A n ≤ 4 by linarith) (Nat.cast_nonneg (α:=ℝ) a)]
  have fac : poly a b c (z A n) = -((x-z A n)*((a:ℝ)*(x+z A n)+b)) := by
    change poly a b c x = 0 at root
    unfold poly at *
    linarith
  rw [fac,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr le)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (sub_nonneg.mpr le)) (by positivity : 0 ≤ (2:ℝ)^t))
  unfold x
  linarith

theorem dyadic (A : Set ℕ) (n : ℕ) : ∃ u : ℤ, (2:ℝ)^n * z A n = u := by
  refine ⟨∑ i ∈ points A n, (2:ℤ)^(n-i),?_⟩
  rw [z,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [Int.cast_pow,Int.cast_ofNat,←mul_div_assoc,mul_one,div_eq_iff (by positivity),
    ←pow_add,Nat.sub_add_cancel (Schedule.in_points.mp hi).1]

theorem growth (inf : A.Infinite) (ha : 0 < a) (root : poly a b c (D.val 2 A) = 0)
    (size : 4*(a:ℝ)+|(b:ℝ)| < 2^k) :
    ∃ B, ∀ n ≥ B, ∃ j ∈ A, n < j ∧ j ≤ 2*n+k+2 := by
  obtain ⟨B,h⟩ := away inf ha root
  refine ⟨B,?_⟩
  intro n hn
  by_contra! contra
  have low := small root size (show n ≤ 2*n by omega) contra
  obtain ⟨u,hu⟩ := dyadic A n
  let v : ℤ := a*u^2 + b*u*2^n + c*(2^n)^2
  have eq : (v:ℝ) = 2^(2*n)*poly a b c (z A n) := by
    unfold v poly
    push_cast
    rw [← hu,mul_comm 2 n,pow_mul];ring
  have ne : v ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at eq
    exact h n hn ((mul_eq_zero.mp eq.symm).resolve_left (by positivity))
  have ge : (1:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  rw [eq,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(2*n))] at ge
  exact (not_lt_of_ge ge) low

end
end Mine247.H
#print axioms Mine247.H.growth
