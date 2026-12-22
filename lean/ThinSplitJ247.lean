import GridJ247

namespace Mine247.J.Thin
open Finset
open scoped Classical
noncomputable section

def Band (n x : ℕ) := mark n ≤ x ∧ x ≤ mark n+n
def allowed (n x : ℕ) := x ∈ background n ∨ Band n x
def center (n d : ℕ) := d*mark n+width n
variable {n d j : ℕ}

theorem split_sum (jn : j ≤ n) (f : Fin j → ℕ) (ok : ∀ i, allowed n (f i)) :
    ∃ c ≤ j, ∃ g ∈ tuples (background n) j,
      (c=j → weight g = 0) ∧
      weight g + c*mark n ≤ weight f ∧ weight f ≤ weight g + c*mark n+width n := by
  let g (i : Fin j) := if Band n (f i) then 0 else f i
  let b (i : Fin j) : ℕ := if Band n (f i) then 1 else 0
  let c := ∑ i, b i
  have eq : c = (univ.filter (fun i => Band n (f i))).card := by simp [c,b]
  have up : c ≤ j := by rw [eq];exact (card_filter_le _ _).trans (by simp)
  have mem : g ∈ tuples (background n) j := by
    apply Fintype.mem_piFinset.mpr
    intro i
    unfold g
    split
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact (ok i).resolve_right (by assumption)
  refine ⟨c,up,g,mem,?_,?_,?_⟩
  · intro e
    have a : ∀ i ∈ (univ : Finset (Fin j)), Band n (f i) :=
      card_filter_eq_iff.mp (by rw [←eq,e];simp)
    exact sum_eq_zero fun i hi => by simp [g,a i hi]
  · unfold weight c
    rw [sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : Band n (f i)
    · simpa [g,b,h] using h.1
    · simp [g,b,h]
  · have u (i : Fin j) (_ : i ∈ (univ : Finset (Fin j))) :
        f i ≤ g i + b i * mark n + n := by
      by_cases h : Band n (f i)
      · simpa [g,b,h] using h.2
      · simp [g,b,h]
    have h := sum_le_sum u
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
      ←sum_mul] at h
    exact h.trans (Nat.add_le_add_left (by rw [width,pow_two];exact Nat.mul_le_mul_right n jn) _)

theorem separate (hn : 64 ≤ n) (dn : d ≤ n) (jd : j ≤ d)
    (f : Fin j → ℕ) (ok : ∀ i, allowed n (f i)) :
    Far (weight f) (center n d) (radius n) ∨
    (j = d ∧ weight f ≤ center n d ∧ center n d ≤ weight f + width n) := by
  obtain ⟨c,cj,g,hg,zero,lo,hi⟩ := split_sum (jd.trans dn) f ok
  have w := thick hn
  unfold center Far
  by_cases e : c = d
  · have eq : c = j := by omega
    rw [zero eq,zero_add,e] at lo hi
    exact Or.inr ⟨by omega,hi,by omega⟩
  have h := (chosen hn).2.2 (d-c) (by omega) (by omega) j (by omega) g hg
  have shift : (d-c)*mark n+c*mark n = d*mark n := by
    rw [←add_mul,Nat.sub_add_cancel (by omega)]
  unfold Far at h
  omega

end
end Mine247.J.Thin
#print axioms Mine247.J.Thin.separate
