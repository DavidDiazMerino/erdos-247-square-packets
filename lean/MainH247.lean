import SquaresH247

/-! No nonzero integer polynomial of degree at most two can vanish. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

def binary (A : Set ℕ) := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
def Excludes (x : ℝ) :=
  ∀ a b c : ℤ, (a:ℝ)*x^2 + b*x + c = 0 → a = 0 ∧ b = 0 ∧ c = 0

theorem standard (A : Set ℕ) : binary A = D.val 2 A := by
  apply tsum_congr
  intro i
  by_cases e : i ∈ A <;> simp [flag,e]

theorem signed {x : ℝ} (h : ∀ a : ℕ, 0 < a → ∀ b c : ℤ, poly a b c x ≠ 0) : Excludes x := by
  have pos (a b c : ℤ) (ha : 0 < a) : (a:ℝ)*x^2 + b*x + c ≠ 0 := by
    have r := h a.toNat (by omega) b c
    unfold poly at r
    rw [show (a.toNat:ℝ) = (a:ℝ) by exact_mod_cast Int.toNat_of_nonneg ha.le] at r
    exact r
  intro a b c hz
  have az : a = 0 := by
    rcases lt_trichotomy a 0 with l|e|g
    · apply (pos (-a) (-b) (-c) (by omega) _).elim
      push_cast;linarith
    · exact e
    · exact (pos a b c g hz).elim
  subst a
  simp only [Int.cast_zero,zero_mul,zero_add] at hz
  have bz : b = 0 := by
    by_contra ne
    apply pos (b*b) (2*b*c) (c*c) (mul_self_pos.mpr ne)
    push_cast
    nlinarith [congrArg (fun y : ℝ => y^2) hz]
  subst b
  simp at hz
  exact ⟨rfl,rfl,hz⟩

theorem main {A : Set ℕ} (inf : A.Infinite) (pos : 0 ∉ A) (few : negligible (errors A)) :
    Excludes (binary A) := by
  rw [standard]
  exact signed (squares_no_quad inf pos few)

theorem criterion {A : Set ℕ} (inf : A.Infinite) (thin : ThinPairs A) :
    Excludes (binary A) := by
  rw [standard]
  exact signed (fun _ ha => no_quad inf thin ha)

theorem not_rat {x : ℝ} (exc : Excludes x) (q : ℚ) : x ≠ (q:ℝ) := by
  intro e
  have den : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have h := exc 0 q.den (-q.num) (by
    simp only [Int.cast_zero,zero_mul,zero_add,Int.cast_natCast,Int.cast_neg]
    rw [e,Rat.cast_def,mul_div_cancel₀ _ den];ring)
  exact q.den_pos.ne' (by exact_mod_cast h.2.1)

end
end Mine247.H
#print axioms Mine247.H.main
#print axioms Mine247.H.criterion
#print axioms Mine247.H.not_rat
