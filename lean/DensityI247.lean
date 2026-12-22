import CodeI247

namespace Mine247.I
open Finset Filter
open scoped Classical
noncomputable section

def extra (A : Set ℕ) := {i | i ∈ A ∧ ¬ ∃ j : ℕ, i = j^2}
def sparse (A : Set ℕ) := ∀ d : ℕ, ∀ᶠ n in atTop, d*(points (extra A) n).card ≤ n.sqrt

theorem few (F : ℕ → Set ℕ) : sparse (coded F) := by
  intro d
  filter_upwards [eventually_ge_atTop (start d)] with n hn
  let V := (range (n+1)).filter (fun k => start k ≤ n)
  have bd (k : ℕ) (h : start k ≤ n) : k ≤ n := by
    have q := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (length k)
    have p : side k ≤ start k := Nat.le_self_pow (by decide : 2 ≠ 0) _
    omega
  have hd : d ∈ V := mem_filter.mpr ⟨mem_range.mpr (by have := bd d hn;omega),hn⟩
  let J := V.max' ⟨d,hd⟩
  have dj : d ≤ J := le_max' V _ hd
  have sj : start J ≤ n := (mem_filter.mp (max'_mem V ⟨d,hd⟩)).2
  have sub : points (extra (coded F)) n ⊆ (range (J+1)).biUnion block := by
    intro x hx
    obtain ⟨le,hx,ns⟩ := Schedule.in_points.mp hx
    rcases hx with sq|⟨k,h,_⟩
    · exact (ns sq.2.1).elim
    have e := (mem_Ioc.mp h).1.le.trans le
    have m : k ∈ V := mem_filter.mpr ⟨mem_range.mpr (by have := bd k e;omega),e⟩
    have := le_max' V _ m
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by unfold J;omega),h⟩
  have cnt : (points (extra (coded F)) n).card ≤ (J+1)^2 := by
    apply ((card_le_card sub).trans card_biUnion_le).trans
    apply (sum_le_card_nsmul (range (J+1)) (fun k => (block k).card) (J+1) ?_).trans
    · simp [pow_two]
    intro k hk
    unfold block
    rw [Nat.card_Ioc]
    have := mem_range.mp hk
    omega
  apply (Nat.mul_le_mul (show d ≤ J+1 by omega) cnt).trans
  rw [show (J+1)*(J+1)^2 = (J+1)^3 by ring]
  exact (length J).trans (Nat.le_sqrt.mpr (by rw [←pow_two];exact sj))

theorem positive (F : ℕ → Set ℕ) : 0 ∉ coded F := by
  rintro (sq|⟨k,h,_⟩)
  · exact lt_irrefl _ sq.1
  · have := (inside h).1;omega

variable {A : Set ℕ}
theorem at_most (A : Set ℕ) (pos : 0 ∉ A) (N : ℕ) :
    (points A N).card ≤ N.sqrt + (points (extra A) N).card := by
  let Q := (Icc 1 N.sqrt).image (fun j => j^2)
  have sub : points A N ⊆ Q ∪ points (extra A) N := by
    intro i hi
    obtain ⟨le,mem⟩ := Schedule.in_points.mp hi
    by_cases h : ∃ j : ℕ, i = j^2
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

theorem zero {A : Set ℕ} (pos : 0 ∉ A) (sm : sparse A) :
    ∀ d : ℕ, ∀ᶠ n in atTop, d * (points A n).card ≤ n := by
  intro k
  filter_upwards [sm 1,eventually_ge_atTop (2*k*(2*k))] with n he hn
  have bound := at_most A pos n
  have le : 2*k ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have ct : (points A n).card ≤ 2*n.sqrt := by omega
  apply (Nat.mul_le_mul_left k ct).trans
  rw [←mul_assoc,mul_comm k]
  exact (Nat.mul_le_mul_right _ le).trans (Nat.sqrt_le _)

theorem thick (B : ℕ) : ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ squareSet := by
  have p := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (length B)
  refine ⟨side B,by omega,?_⟩
  intro i hi le
  have e : finish (scale B)+2 = side B := rfl
  have h : i^2 ≤ scale (B+1) := by
    have eq : scale (B+1) = (side B^2)^2 := by rw [scale,←pow_mul];rfl
    rw [eq]
    exact Nat.pow_le_pow_left le 2
  exact ⟨by nlinarith,⟨i,rfl⟩,buffer (by nlinarith) h⟩

end
end Mine247.I
#print axioms Mine247.I.thick
#print axioms Mine247.I.zero
#print axioms Mine247.I.few
