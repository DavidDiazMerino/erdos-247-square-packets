import WordsH247

/-! Expanded statements of the results. Only the proofs refer to local definitions. -/
open Finset Filter
open scoped Classical

theorem sparse_square_digits (A : Set ℕ) (inf : A.Infinite) (pos : 0 ∉ A)
    (few : ∀ k : ℕ, ∀ᶠ n in atTop,
      k * ((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt) :
    let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
    (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
    (∀ q : ℚ, x ≠ (q:ℝ)) ∧ ∀ a b c : ℤ,
      (a:ℝ)*x^2 + b*x + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  have sm : Mine247.H.negligible (Mine247.H.errors A) := by
    intro k
    filter_upwards [few k] with n hn
    simpa [Mine247.points, Mine247.H.errors, Mine247.H.Sq] using hn
  have h := Mine247.H.main inf pos sm
  refine ⟨?_,Mine247.H.not_rat h,h⟩
  intro k
  filter_upwards [sm 1,eventually_ge_atTop (2*k*(2*k))] with n he hn
  change k*(Mine247.points A n).card ≤ n
  have size := Mine247.H.at_most A pos n
  have le : 2*k ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have ct : (Mine247.points A n).card ≤ 2*n.sqrt := by omega
  apply (Nat.mul_le_mul_left k ct).trans
  rw [←mul_assoc,mul_comm k]
  exact (Nat.mul_le_mul_right _ le).trans (Nat.sqrt_le _)

theorem sparse_sumset_digits (A : Set ℕ) (inf : A.Infinite)
    (h : ∃ D : ℕ, ∀ T M : ℕ, ∃ N ≥ M,
      let S := (range (N+1)).filter (· ∈ A)
      S.card^2 ≤ D*N ∧ T*((S ×ˢ S).image (fun v => v.1 + v.2)).card ≤ N) :
    let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
    ∀ a b c : ℤ, (a:ℝ)*x^2 + b*x + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
  Mine247.H.criterion inf h

theorem free_blocks (F : ℕ → Set ℕ) :
    ∃ A : Set ℕ,
      (∀ i, i ∈ A ↔ i ≠ 0 ∧ ((∃ j : ℕ, i = j^2) ∨
        ∃ j : ℕ, i ∈ Ioc (4^j) (4^j+j) ∧ i-4^j ∈ F j)) ∧
      (∀ j r : ℕ, 0 < r → r ≤ j → (4^j+r ∈ A ↔ r ∈ F j)) ∧
      let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
      ∀ a b c : ℤ, (a:ℝ)*x^2 + b*x + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨Mine247.H.packed F,fun _ => Iff.rfl,fun _ _ => Mine247.H.digits F,Mine247.H.packets F⟩

#print axioms sparse_square_digits
#print axioms sparse_sumset_digits
#print axioms free_blocks

theorem universal_square_digits :
    ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      (∀ j : ℕ, 0 < j → j^2 ∈ A) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop,
        k * ((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt) ∧
      (∀ (W : Set ℕ) (m T : ℕ), ∃ j ≥ T, ∀ r : ℕ, 0 < r → r ≤ m →
        (4^j+r ∈ A ↔ r ∈ W)) ∧
      let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ A)).card ≤ n) ∧
      (∀ q : ℚ, x ≠ (q:ℝ)) ∧ ∀ a b c : ℤ,
        (a:ℝ)*x^2 + b*x + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  let A := Mine247.H.packed Mine247.H.words
  have sq (j : ℕ) (hj : 0 < j) : j^2 ∈ A := ⟨by positivity,Or.inl ⟨j,rfl⟩⟩
  have inf : A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    exact ⟨(n+1)^2,sq _ (by omega),by nlinarith⟩
  have pos : 0 ∉ A := fun h => h.1 rfl
  have few : ∀ k : ℕ, ∀ᶠ n in atTop,
      k * ((range (n+1)).filter (fun i => i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2)).card ≤ n.sqrt := by
    intro k
    filter_upwards [Mine247.H.few_packed Mine247.H.words k] with n hn
    simpa [Mine247.points, Mine247.H.errors, Mine247.H.Sq, A] using hn
  exact ⟨A,inf,pos,sq,few,Mine247.H.occur,sparse_square_digits A inf pos few⟩

#print axioms universal_square_digits
