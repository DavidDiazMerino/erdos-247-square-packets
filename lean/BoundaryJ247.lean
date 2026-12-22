import BalanceJ247
import Mathlib.Algebra.BigOperators.Fin

namespace Mine247.J
open Finset
open scoped Classical
noncomputable section

/-! A group of sums can be arbitrarily wide. A long empty interval after it
is still impossible in the presence of all squares, assuming the classical
representation result at 3 modulo 8. This input is only used here. -/
theorem boundary (three : ∀ n : ℕ, n % 8 = 3 →
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a^2+b^2+c^2)
    {A : Set ℕ} (sq : ∀ i : ℕ, 0 < i → i^2 ∈ A)
    {L : ℕ} (h : 8 < L) (t W : ℕ) : ¬ Clear (points A (cut t L)) 3 t L W := by
  intro clear
  let n := 8*((t+5)/8)+3
  obtain ⟨a,b,c,u,v,w,e⟩ := three n (by unfold n;omega)
  have l : t < a^2+b^2+c^2 := by unfold n at *;omega
  have r : a^2+b^2+c^2 ≤ t+8 := by unfold n at *;omega
  let f : Fin 3 → ℕ := fun i => if i = 0 then a^2 else if i = 1 then b^2 else c^2
  have mem : f ∈ tuples (points A (cut t L)) 3 := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Schedule.in_points.mpr
    unfold f cut
    split
    · exact ⟨by omega,sq a u⟩
    split
    · exact ⟨by omega,sq b v⟩
    exact ⟨by omega,sq c w⟩
  have eq : weight f = a^2+b^2+c^2 := by rw [weight,Fin.sum_univ_three];rfl
  have bad := clear f mem
  rw [eq] at bad
  omega

end
end Mine247.J
#print axioms Mine247.J.boundary
