import DensityH247

/-! Any infinite subfamily of the positive squares, with arbitrary sparse additions. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

def Sq (n : ℕ) := ∃ j : ℕ, n = j^2
def errors (A : Set ℕ) := {i | i ∈ A ∧ ¬ Sq i}
def negligible (E : Set ℕ) := ∀ d : ℕ, ∀ᶠ n in atTop, d*(points E n).card ≤ n.sqrt

variable {A : Set ℕ}
theorem at_most (A : Set ℕ) (pos : 0 ∉ A) (N : ℕ) :
    (points A N).card ≤ N.sqrt + (points (errors A) N).card := by
  let Q := (Icc 1 N.sqrt).image (fun j => j^2)
  have sub : points A N ⊆ Q ∪ points (errors A) N := by
    intro i hi
    obtain ⟨le,mem⟩ := Schedule.in_points.mp hi
    by_cases h : Sq i
    · obtain ⟨j,rfl⟩ := h
      have jp : 1 ≤ j := by
        by_contra! h
        have : j = 0 := by omega
        exact pos (by simpa [this] using mem)
      rw [pow_two] at le
      exact mem_union_left _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨jp,Nat.le_sqrt.mpr le⟩,rfl⟩)
    exact mem_union_right _ (Schedule.in_points.mpr ⟨le,mem,h⟩)
  have hc : Q.card ≤ N.sqrt := card_image_le.trans (by simp [Nat.card_Icc])
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right hc _)

theorem split_pairs (pos : 0 ∉ A) (N : ℕ) :
    (support A N).card ≤ (Sieve.sums (2*N)).card +
      (points (errors A) N).card*(points A N).card := by
  let E := points (errors A) N
  let S := points A N
  let U := (E ×ˢ S).image idx
  have sub : support A N ⊆ Sieve.sums (2*N) ∪ U := by
    intro x hx
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨il,ia⟩ := Schedule.in_points.mp u
    obtain ⟨jl,ja⟩ := Schedule.in_points.mp v
    change i ≤ N at il
    change j ≤ N at jl
    change i ∈ A at ia
    change j ∈ A at ja
    by_cases hi : Sq i
    · by_cases hj : Sq j
      · have nz : i ≠ 0 := fun e => pos (e ▸ ia)
        obtain ⟨r,er⟩ := hi
        obtain ⟨s,es⟩ := hj
        exact mem_union_left _ (Sieve.mem_sums.mpr ⟨by unfold idx;dsimp;omega,
          by unfold idx;dsimp;omega,r,s,congrArg₂ (· + ·) er es⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_product.mpr
        ⟨Schedule.in_points.mpr ⟨jl,ja,hj⟩,u⟩,Nat.add_comm _ _⟩)
    exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨Schedule.in_points.mpr ⟨il,ia,hi⟩,v⟩,rfl⟩)
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  exact Nat.add_le_add_left (card_image_le.trans (card_product _ _).le) _

theorem thin_squares (pos : 0 ∉ A) (few : negligible (errors A)) : ThinPairs A := by
  refine ⟨4,?_⟩
  intro T M
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((few 1).and (few (4*T)))
  obtain ⟨Y,low,hs⟩ := Sieve.sparse (8*T) (2*(M+k+1))
  let N := Y/2
  obtain ⟨one,many⟩ := hk N (by unfold N;omega)
  have cnt : (points A N).card ≤ 2*N.sqrt := by have := at_most A pos N;omega
  have sq := Nat.sqrt_le N
  refine ⟨N,by unfold N;omega,?_,?_⟩
  · rw [pow_two]
    exact (Nat.mul_le_mul cnt cnt).trans (by nlinarith)
  have inc : Sieve.sums (2*N) ⊆ Sieve.sums Y := by
    intro i hi
    rw [Sieve.mem_sums] at hi ⊢
    exact ⟨hi.1,by unfold N at *;omega,hi.2.2⟩
  have s := (Nat.mul_le_mul_left (8*T) (card_le_card inc)).trans hs
  have d : 2*T*(Sieve.sums (2*N)).card ≤ N := by
    unfold N at s ⊢
    rw [mul_assoc] at s
    rw [mul_assoc]
    omega
  have e : 2*T*((points (errors A) N).card*(points A N).card) ≤ N := by
    have le := Nat.mul_le_mul many cnt
    linarith
  apply (Nat.mul_le_mul_left T (split_pairs pos N)).trans
  rw [mul_add]
  rw [mul_assoc 2 T] at d e
  omega

theorem squares_no_quad (inf : A.Infinite) (pos : 0 ∉ A) (few : negligible (errors A))
    (a : ℕ) (ha : 0 < a) (b c : ℤ) :
    poly a b c (D.val 2 A) ≠ 0 :=
  no_quad inf (thin_squares pos few) ha b c
end
end Mine247.H
#print axioms Mine247.H.squares_no_quad
