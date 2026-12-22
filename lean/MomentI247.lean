import PrefixH247

/-! Finite moments of a binary expansion at an isolated sum. -/
namespace Mine247.I
open Finset H
open scoped Classical
noncomputable section

def tuples (S : Finset ℕ) (j : ℕ) := Fintype.piFinset (fun _ : Fin j => S)
def weight {j : ℕ} (f : Fin j → ℕ) := ∑ i, f i
def hits (S : Finset ℕ) (j t : ℕ) := ((tuples S j).filter (fun f => weight f = t)).card
def Clear (S : Finset ℕ) (j t L : ℕ) :=
  ∀ f ∈ tuples S j, weight f + L ≤ t ∨ weight f = t ∨ t+L ≤ weight f

theorem size (S : Finset ℕ) (j : ℕ) : (tuples S j).card = S.card ^ j := by
  simp [tuples, Fintype.card_piFinset]

theorem cap (S : Finset ℕ) (j t : ℕ) : hits S j t ≤ S.card ^ j :=
  (card_filter_le _ _).trans (size S j).le

theorem expand (A : Set ℕ) (N j : ℕ) :
    z A N ^ j = ∑ f ∈ tuples (points A N) j, 1/(2:ℝ)^weight f := by
  have eq := prod_univ_sum (fun _ : Fin j => points A N) (fun _ i => 1/(2:ℝ)^i)
  simpa [prod_div_distrib,prod_pow_eq_pow_sum,tuples,weight,z] using eq

variable {A : Set ℕ} {j t L N : ℕ}
theorem moment (h : Clear (points A N) j t L) (hp : 0 < L) :
    ∃ Z : ℤ, |(2:ℝ)^t * z A N ^ j - ((2:ℝ)^L*Z + hits (points A N) j t)| ≤
      ((points A N).card : ℝ)^j / 2^L := by
  let S := points A N
  let D := tuples S j
  let B (f : Fin j → ℕ) : ℤ := if weight f + L ≤ t then 2^(t-(weight f+L)) else 0
  let U (f : Fin j → ℕ) : ℝ := if weight f = t then 1 else 0
  refine ⟨∑ f ∈ D, B f,?_⟩
  have cnt : (hits S j t:ℝ) = ∑ f ∈ D, U f := by
    simp [hits,D,U]
  rw [expand,mul_sum,Int.cast_sum,mul_sum,cnt,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have cap' : (S.card:ℝ)^j / 2^L = ∑ _ ∈ D, 1/(2:ℝ)^L := by
    simp [D,size,div_eq_mul_inv]
  rw [cap']
  apply sum_le_sum
  intro f hf
  dsimp only [B,U]
  rw [← mul_div_assoc,mul_one]
  rcases h f hf with e|e|e
  · rw [ite_eq_left e,ite_eq_right (by omega : weight f ≠ t),Int.cast_pow,Int.cast_ofNat,add_zero]
    have eq : (2:ℝ)^t / 2^weight f = 2^L * 2^(t-(weight f+L)) := by
      rw [div_eq_iff (by positivity),← pow_add,← pow_add,show L+(t-(weight f+L))+weight f=t by omega]
    rw [eq,sub_self,abs_zero]
    positivity
  · simp [e,show ¬ t+L ≤ t by omega]
  · rw [ite_eq_right (by omega : ¬ weight f+L ≤ t), ite_eq_right (by omega : weight f ≠ t)]
    simp only [Int.cast_zero,mul_zero,add_zero,sub_zero,abs_of_pos (by positivity : 0 < (2:ℝ)^t / 2^weight f)]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) e

end
end Mine247.I
#print axioms Mine247.I.moment
