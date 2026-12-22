import PacketsH247

/-! The packet at j spells the binary expansion of j without its leading one. -/
namespace Mine247.H
open Filter Finset
open scoped Classical
noncomputable section

def words (j : ℕ) := {r : ℕ | r ≤ Nat.log 2 j ∧ j.testBit (Nat.log 2 j - r) = true}

theorem encode (W : Set ℕ) (m : ℕ) :
    ∃ j : ℕ, 2^m ≤ j ∧ j < 2^(m+1) ∧
      ∀ r : ℕ, 0 < r → r ≤ m → (j.testBit (m-r) = true ↔ r ∈ W) := by
  induction m with
  | zero => exact ⟨1,by decide,by decide,by intros;omega⟩
  | succ m ih =>
    obtain ⟨j,lo,hi,h⟩ := ih
    let d : ℕ := if m+1 ∈ W then 1 else 0
    have d1 : d ≤ 1 := by unfold d;split <;> omega
    refine ⟨2*j+d,?_,?_,?_⟩
    · rw [pow_succ];omega
    · rw [pow_succ 2 (m+1)];omega
    intro r hr hm
    rcases eq_or_lt_of_le hm with e|e
    · rw [e,Nat.sub_self,Nat.testBit_zero,decide_eq_true_eq]
      unfold d
      split <;> simp_all
    rw [show m+1-r = (m-r).succ by omega,Nat.testBit_succ,
        show (2*j+d)/2 = j by omega]
    exact h r hr (by omega)

theorem occur (W : Set ℕ) (m T : ℕ) :
    ∃ j ≥ T, ∀ r : ℕ, 0 < r → r ≤ m → (4^j+r ∈ packed words ↔ r ∈ W) := by
  obtain ⟨j,lo,hi,h⟩ := encode W (m+T)
  have := Nat.lt_two_pow_self (n:=m+T)
  refine ⟨j,by omega,?_⟩
  intro r hr hm
  rw [digits words hr (by omega)]
  change (r ≤ Nat.log 2 j ∧ j.testBit (Nat.log 2 j - r) = true) ↔ _
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi, and_iff_right (by omega)]
  exact h r hr (by omega)


end
end Mine247.H
#print axioms Mine247.H.occur
