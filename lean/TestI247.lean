import StatementI247

/-! Any-degree test and a boundary to this method. -/
namespace Mine247.I
open Finset
open scoped Classical
noncomputable section

def Isolated (A : Set ℕ) (d : ℕ) := ∀ C : ℝ, ∃ t L : ℕ,
    0 < L ∧ C * ((cut t L:ℝ)+1)^d < 2^L ∧
    (∀ j ≤ d, Clear (points A (cut t L)) j t L) ∧
    (∀ j < d, hits (points A (cut t L)) j t = 0) ∧
    0 < hits (points A (cut t L)) d t

theorem any_degree {A : Set ℕ} {d : ℕ} (h : Isolated A d) (c : ℕ → ℤ)
    (top : c d ≠ 0) :
    let x := ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(2:ℝ)^i
    ∑ j ∈ range (d+1), (c j:ℝ)*x^j ≠ 0 := by
  obtain ⟨t,L,hp,g,clear,low,hi⟩ := h (cost c d)
  rw [to_binary]
  intro x root
  unfold x at root
  have eq := balance c root hp g clear
  rw [sum_range_succ,sum_eq_zero (fun j hj => by rw [low j (mem_range.mp hj)];simp),zero_add] at eq
  exact (mul_ne_zero top (by exact_mod_cast hi.ne')) eq

theorem impossible {A : Set ℕ}
    (dense : ∀ t : ℕ, ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, t < x+y+z ∧ x+y+z ≤ t+8) :
    ¬ Isolated A 3 := by
  intro iso
  obtain ⟨t,L,hp,g,clear,_⟩ := iso (2^8)
  have lg : 8 < L := by
    by_contra! h
    have le := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    exact (not_le_of_gt g) (le.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))))
  obtain ⟨x,hx,y,hy,z,hz,l,u⟩ := dense t
  let f : Fin 3 → ℕ := fun i => if i = 0 then x else if i = 1 then y else z
  have mem : f ∈ tuples (points A (cut t L)) 3 := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Schedule.in_points.mpr
    unfold f cut
    split
    · exact ⟨by omega,hx⟩
    split
    · exact ⟨by omega,hy⟩
    exact ⟨by omega,hz⟩
  have w : weight f = x+y+z := by rw [weight,Fin.sum_univ_three];rfl
  have b := clear 3 le_rfl f mem
  rw [w] at b
  omega

theorem legendre_boundary
    (three : ∀ n : ℕ, n % 8 = 3 → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a^2+b^2+c^2)
    {A : Set ℕ} (sq : ∀ i : ℕ, 0 < i → i^2 ∈ A) : ¬ Isolated A 3 := by
  apply impossible
  intro t
  let n := 8*((t+5)/8)+3
  obtain ⟨a,b,c,u,v,w,e⟩ := three n (by unfold n;omega)
  exact ⟨_,sq _ u,_,sq _ v,_,sq _ w,by unfold n at *;omega,by unfold n at *;omega⟩

end
end Mine247.I
#print axioms Mine247.I.any_degree
#print axioms Mine247.I.legendre_boundary
