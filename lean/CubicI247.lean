import ResidueI247

namespace Mine247.I
open Finset
open scoped Classical
noncomputable section

def Window (A : Set ℕ) (M U L m : ℕ) :=
  0 < L ∧ L ≤ M ∧ m ≡ M [MOD 4*M] ∧ 3*U+L ≤ 3*m ∧ m ∈ A ∧
  ∀ x ∈ A, x ≤ cut (3*m) L → OK M U L m x

def Windows (A : Set ℕ) := ∀ C : ℝ, ∃ M U L m : ℕ, Window A M U L m ∧
  C * ((cut (3*m) L:ℝ)+1)^3 < 2^L

variable {A : Set ℕ} {M U L m : ℕ}
theorem separated (h : Window A M U L m) :
    let S := points A (cut (3*m) L)
    (∀ j ≤ 3, Clear S j (3*m) L) ∧ (∀ j < 3, hits S j (3*m) = 0) ∧ 0 < hits S 3 (3*m) := by
  obtain ⟨pos,le,hm,lo,mem,ok⟩ := h
  let S := points A (cut (3*m) L)
  have terms {j : ℕ} (f : Fin j → ℕ) (hf : f ∈ tuples S j) (i : Fin j) : OK M U L m (f i) := by
    obtain ⟨a,b⟩ := Schedule.in_points.mp (Fintype.mem_piFinset.mp hf i)
    exact ok _ b a
  have far (j : ℕ) (hj : j < 3) (f : Fin j → ℕ) (hf : f ∈ tuples S j) : Far (weight f) (3*m) L := by
    unfold weight
    have hz : OK M U L m 0 := Or.inl (zero_small le)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · simp only [Finset.univ_eq_empty, sum_empty]
      exact Or.inl (by omega)
    · rw [Fin.sum_univ_one]
      exact pair_far pos le hm lo (terms f hf 0) hz
    · rw [Fin.sum_univ_two]
      exact pair_far pos le hm lo (terms f hf 0) (terms f hf 1)
  refine ⟨?_,?_,?_⟩
  · intro j hj f hf
    rcases eq_or_lt_of_le hj with rfl|e
    · have h := triple pos le hm lo (terms f hf 0) (terms f hf 1) (terms f hf 2)
      rw [weight,Fin.sum_univ_three]
      unfold Far at h
      omega
    · have h := far _ e f hf
      unfold Far at h
      omega
  · intro j hj
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro f hf
    obtain ⟨v,e⟩ := mem_filter.mp hf
    have h := far j hj f v
    unfold Far at h
    omega
  · apply card_pos.mpr
    refine ⟨fun _ => m,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ =>
      Schedule.in_points.mpr ⟨by unfold cut;omega,mem⟩),?_⟩⟩
    simp [weight]

def Excludes (x : ℝ) := ∀ a b c d : ℤ, (a:ℝ)*x^3 + b*x^2 + c*x + d = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem leading (w : Windows A) (a b c d : ℤ)
    (root : (a:ℝ)*D.val 2 A^3+b*D.val 2 A^2+c*D.val 2 A+d = 0) : a = 0 := by
  let p : ℕ → ℤ := fun i => if i = 0 then d else if i = 1 then c else if i = 2 then b else a
  obtain ⟨M,U,L,m,h,g⟩ := w (cost p 3)
  obtain ⟨clear,low,hi⟩ := separated h
  have eq : ∑ j ∈ range (3+1), (p j:ℝ)*D.val 2 A^j = 0 := by
    simp [sum_range_succ,p]
    linarith
  have z := balance p eq h.1 g clear
  simp [sum_range_succ,p,low 0 (by decide),low 1 (by decide),low 2 (by decide)] at z
  exact z.resolve_right hi.ne'

theorem cubic (w : Windows A) : Excludes (D.val 2 A) := by
  intro a b c d h
  have ha := leading w a b c d h
  subst a
  have hb := leading w b c d 0 (by push_cast;push_cast at h;linarith [congrArg (fun y : ℝ => D.val 2 A * y) h])
  subst b
  have hc := leading w c d 0 0 (by push_cast;push_cast at h;linarith [congrArg (fun y : ℝ => D.val 2 A ^ 2 * y) h])
  subst c
  simp at h
  exact ⟨rfl,rfl,rfl,h⟩

end
end Mine247.I
#print axioms Mine247.I.separated
#print axioms Mine247.I.cubic
