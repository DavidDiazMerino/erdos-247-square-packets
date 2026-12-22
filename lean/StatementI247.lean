import DensityI247

/-! Public statements. All definitions in the statements use only core Lean and Mathlib. -/
open Finset Filter
open scoped Classical

namespace Mine247.I

theorem to_binary (A : Set ℕ) : (∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i) = D.val 2 A := by
  apply tsum_congr
  intro i
  by_cases e : i ∈ A <;> simp [flag,e]

theorem pure_sparse : sparse squareSet := by
  intro d
  have e : extra squareSet = ∅ := by
    ext x
    exact iff_of_false (fun h => h.2 h.1.2.1) (by simp)
  simp [e,points]

end Mine247.I

open Mine247 Mine247.I

theorem square_subfamily_cubic :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧ (∀ x ∈ A, ∃ i : ℕ, x = i^2) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ A) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
      ∀ a b c d : ℤ, (a:ℝ)*x^3 + b*x^2 + c*x + d = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have pos : 0 ∉ squareSet := fun h => lt_irrefl _ h.1
  refine ⟨squareSet,I.infinite pure,pos,fun _ h => h.2.1,thick,zero pos pure_sparse,?_⟩
  rw [to_binary]
  exact family pure

theorem free_cubic_blocks :
    ∃ s : ℕ → ℕ, (∀ k, k ≤ s k) ∧ ∀ F : ℕ → Set ℕ,
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      (∀ k r : ℕ, 0 < r → r ≤ k → (s k+r ∈ A ↔ r ∈ F k)) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ A) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop,
        k*((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
      ∀ a b c d : ℤ, (a:ℝ)*x^3 + b*x^2 + c*x + d = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨start,?_,?_⟩
  · intro k
    have := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (I.length k)
    have h : side k ≤ start k := Nat.le_self_pow (by decide : 2 ≠ 0) _
    omega
  intro F
  refine ⟨coded F,I.infinite (keep_code F),positive F,fun _ _ => digits F,?_,?_,
    zero (positive F) (few F),?_⟩
  · intro B
    obtain ⟨R,h,g⟩ := thick B
    exact ⟨R,h,fun i l u => Or.inl (g i l u)⟩
  · intro k
    filter_upwards [few F k] with n hn
    simpa [extra,points] using hn
  · rw [to_binary]
    exact family (keep_code F)

theorem universal_cubic :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      (∀ (W : Set ℕ) (m T : ℕ), ∃ j ≥ T, ∀ r : ℕ, 0 < r → r ≤ m → (j+r ∈ A ↔ r ∈ W)) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ A) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop,
        k*((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
      ∀ a b c d : ℤ, (a:ℝ)*x^3 + b*x^2 + c*x + d = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨s,ge,f⟩ := free_cubic_blocks
  obtain ⟨A,inf,pos,bits,h⟩ := f words
  refine ⟨A,inf,pos,?_,h⟩
  intro W m T
  obtain ⟨j,lo,hi,g⟩ := encode W (m+T)
  have := Nat.lt_two_pow_self (n:=m+T)
  refine ⟨s j,le_trans (by omega) (ge j),?_⟩
  intro r hr hm
  rw [bits j r hr (by omega)]
  change (r ≤ Nat.log 2 j ∧ j.testBit (Nat.log 2 j - r) = true) ↔ _
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi, and_iff_right (by omega)]
  exact g r hr (by omega)

#print axioms square_subfamily_cubic
#print axioms free_cubic_blocks
#print axioms universal_cubic
