import CountJ247

/-! Expanded statements with no project-specific definitions. -/
open Finset Filter Mine247 Mine247.J
open scoped Classical

theorem square_subfamily_transcendental :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧ (∀ x ∈ A, ∃ i : ℕ, x = i^2) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ A) ∧
      (∀ e : ℕ, 0 < e → ∀ᶠ n in atTop,
        n^e ≤ n * ((range (n+1)).filter (· ∈ A)).card^(2*e)) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      Transcendental ℚ (∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i) := by
  have pos : 0 ∉ squareSet := fun h => lt_irrefl _ h.1
  have sp : sparse squareSet := by
    intro d
    have e : extra squareSet = ∅ := by
      ext x
      exact iff_of_false (fun h => h.2 h.1.2.1) (by simp)
    simp [e,points]
  refine ⟨squareSet,J.infinite pure,pos,fun _ h => h.2.1,thick_blocks,lower rich,zero pos sp,?_⟩
  rw [standard]
  exact family pure

theorem free_transcendental_blocks :
    ∃ s : ℕ → ℕ, (∀ k, k ≤ s k ∧ ∃ i : ℕ, s k = i^2) ∧ ∀ F : ℕ → Set ℕ,
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      (∀ k r : ℕ, 0 < r → r ≤ k → (s k+r ∈ A ↔ r ∈ F k)) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop,
        k*((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ A) ∧
      (∀ e : ℕ, 0 < e → ∀ᶠ n in atTop,
        n^e ≤ n * ((range (n+1)).filter (· ∈ A)).card^(2*e)) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      Transcendental ℚ (∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i) := by
  refine ⟨start,?_,?_⟩
  · intro k
    have := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (J.length k)
    have h : side k ≤ start k := Nat.le_self_pow (by decide : 2 ≠ 0) _
    exact ⟨by omega,side k,rfl⟩
  intro F
  refine ⟨coded F,J.infinite (keep_code F),positive F,fun _ _ => digits F,?_,?_,
    lower (rich_code F),zero (positive F) (few F),?_⟩
  · intro k
    filter_upwards [few F k] with n hn
    simpa [extra,points] using hn
  · intro B
    obtain ⟨R,h,g⟩ := thick_blocks B
    exact ⟨R,h,fun i l u => Or.inl (g i l u)⟩
  · rw [standard]
    exact family (keep_code F)

theorem universal_transcendental :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      (∀ (W : Set ℕ) (m T : ℕ), ∃ j ≥ T, ∀ r : ℕ, 0 < r → r ≤ m → (j+r ∈ A ↔ r ∈ W)) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop,
        k*((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ A) ∧
      (∀ e : ℕ, 0 < e → ∀ᶠ n in atTop,
        n^e ≤ n * ((range (n+1)).filter (· ∈ A)).card^(2*e)) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      Transcendental ℚ (∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i) := by
  obtain ⟨s,ge,f⟩ := free_transcendental_blocks
  obtain ⟨A,inf,pos,bits,h⟩ := f words
  refine ⟨A,inf,pos,?_,h⟩
  intro W m T
  obtain ⟨j,lo,hi,g⟩ := encode W (m+T)
  have := Nat.lt_two_pow_self (n:=m+T)
  refine ⟨s j,le_trans (by omega) (ge j).1,?_⟩
  intro r hr hm
  rw [bits j r hr (by omega)]
  change (r ≤ Nat.log 2 j ∧ j.testBit (Nat.log 2 j - r) = true) ↔ _
  rw [Nat.log_eq_of_pow_le_of_lt_pow lo hi, and_iff_right (by omega)]
  exact g r hr (by omega)

theorem hereditary_transcendence :
    ∃ (Q : Set ℕ) (s : ℕ → ℕ), 0 ∉ Q ∧ (∀ x ∈ Q, ∃ i : ℕ, x = i^2) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ Q) ∧
      (∀ e : ℕ, 0 < e → ∀ᶠ n in atTop,
        n^e ≤ n * ((range (n+1)).filter (· ∈ Q)).card^(2*e)) ∧
      (∀ k, k ≤ s k ∧ s k ∈ Q) ∧
      (∀ A : Set ℕ, (∀ k, s k ∈ A) →
        (∀ x ∈ A, x ∈ Q ∨ ∃ k, s k < x ∧ x ≤ s k+k) →
        Transcendental ℚ (∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i)) := by
  refine ⟨squareSet,start,fun h => lt_irrefl _ h.1,fun _ h => h.2.1,thick_blocks,lower rich,?_,?_⟩
  · intro k
    exact ⟨(show k ≤ scale k by have := high k;omega).trans (order _ (big k)).1.le,required k⟩
  intro A h g
  rw [standard]
  apply family
  refine ⟨h,?_⟩
  intro x hx
  rcases g x hx with sq|⟨k,lo,hi⟩
  · exact sq.2.2
  exact (keep_code (fun _ => Set.univ)).2 x (Or.inr ⟨k,mem_Ioc.mpr ⟨lo,hi⟩,Set.mem_univ _⟩)

#print axioms square_subfamily_transcendental
#print axioms free_transcendental_blocks
#print axioms universal_transcendental
#print axioms hereditary_transcendence
