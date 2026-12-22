import EnergyH247

/-! A positive fraction of cuts in a sufficiently long gap have an earlier
pair beyond the cut, with enough space before the next binary digit. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

def Rich (A : Set ℕ) (k n : ℕ) :=
  ∃ t ∈ support A n, n < t ∧ Quiet A n (t+k+2)
def cuts (A : Set ℕ) (k N : ℕ) := (range N).filter (Rich A k)
def before (A : Set ℕ) (N : ℕ) := (range N).filter (· ∈ A)
def BoundedGaps (A : Set ℕ) (B k : ℕ) :=
  ∀ n ≥ B, ∃ j ∈ A, n < j ∧ j ≤ 2*n+k+2

variable {A : Set ℕ} {B k m N : ℕ}
theorem in_before {i : ℕ} : i ∈ before A N ↔ i < N ∧ i ∈ A := by simp [before]

theorem many (bounded : BoundedGaps A B k) (hm : m ∈ A) (lt : m < N)
    (last : ∀ i ∈ A, i < N → i ≤ m) (large : 4*(B+k+4) ≤ N-m) :
    (cuts A k m).card + (N-m)/4 ≤ (cuts A k N).card := by
  let q := (N-m)/4
  obtain ⟨j,hj,lo,hi⟩ := bounded q (by unfold q;omega)
  have size : m+j+k+2 < N := by unfold q at *;omega
  have jm : j ≤ m := last j hj (by omega)
  have sub : cuts A k m ∪ Ico m (m+q) ⊆ cuts A k N := by
    intro n hn
    rcases mem_union.mp hn with h|h
    · obtain ⟨inm,rich⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp inm).trans lt),rich⟩
    obtain ⟨mn,gn⟩ := mem_Ico.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),m+j,?_,by omega,?_⟩
    · exact mem_image.mpr ⟨(m,j),mem_product.mpr ⟨Schedule.in_points.mpr ⟨mn,hm⟩,
        Schedule.in_points.mpr ⟨jm.trans mn,hj⟩⟩,rfl⟩
    intro i hA ni
    by_contra! h
    have := last i hA (by omega)
    omega
  have dis : Disjoint (cuts A k m) (Ico m (m+q)) := by
    apply disjoint_left.mpr
    intro n hn ht
    exact (not_lt_of_ge (mem_Ico.mp ht).1) (mem_range.mp (mem_filter.mp hn).1)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,Nat.card_Ico] at h
  unfold q at *
  omega

theorem cover (bounded : BoundedGaps A B k) {s : ℕ} (hs : s ∈ A) (N : ℕ) :
    N ≤ s + 4*(B+k+4)*(before A N).card + 4*(cuts A k N).card := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases small : N ≤ s
    · omega
    have ex : (before A N).Nonempty := ⟨s,in_before.mpr ⟨by omega,hs⟩⟩
    let m := (before A N).max' ex
    obtain ⟨lt,hm⟩ := in_before.mp (max'_mem (before A N) ex)
    change m < N at lt
    change m ∈ A at hm
    have last (i) (hi : i ∈ A) (it : i < N) : i ≤ m := le_max' _ _ (in_before.mpr ⟨it,hi⟩)
    have sub : before A m ⊂ before A N := by
      refine ⟨fun i h => in_before.mpr ⟨(in_before.mp h).1.trans lt,(in_before.mp h).2⟩,?_⟩
      intro h
      exact lt_irrefl m (in_before.mp (h (in_before.mpr ⟨lt,hm⟩))).1
    have increase := Nat.mul_le_mul_left (4*(B+k+4)) (show (before A m).card+1 ≤ _ from card_lt_card sub)
    rw [mul_add,mul_one] at increase
    have old := ih m lt
    have mono : (cuts A k m).card ≤ (cuts A k N).card :=
      card_le_card (filter_subset_filter _ (range_mono lt.le))
    by_cases wide : 4*(B+k+4) ≤ N-m
    · have h := many bounded hm lt last wide
      omega
    omega

def danger (A : Set ℕ) (N L : ℕ) :=
  (support A N).biUnion (fun t => Ico (t-L) t)
theorem danger_bound (A : Set ℕ) (N L : ℕ) :
    (danger A N L).card ≤ (support A N).card * L := by
  unfold danger
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (support A N) (fun t => (Ico (t-L) t).card)
    L (fun t _ => by rw [Nat.card_Ico];omega)

theorem clean {n L : ℕ} (h : n ∉ danger A N L) :
    ∀ t ∈ support A N, n < t → n+L < t := by
  intro t ht nt
  by_contra! e
  exact h (mem_biUnion.mpr ⟨t,ht,mem_Ico.mpr ⟨by omega,nt⟩⟩)
end
end Mine247.H
#print axioms Mine247.H.cover
#print axioms Mine247.H.danger_bound
