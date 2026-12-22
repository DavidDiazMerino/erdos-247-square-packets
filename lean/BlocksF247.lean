import Graph247
import CoreK247

/-! A finite obstruction to covering all fresh choices by one local graph. -/
namespace Mine247.Graph
open Finset Filter D
open scoped Classical
noncomputable section

def Room (H F : Set ℕ) := ∀ a c : ℕ, ∃ N, a * (points F N).card + c < (points H N).card

theorem room_of_little (H F : Set ℕ) (inf : H.Infinite)
    (small : ∀ a : ℕ, ∀ᶠ n in atTop, a * (points F n).card ≤ (points H n).card) :
    Room H F := by
  intro a c
  obtain ⟨s,hs,sz⟩ := inf.exists_subset_card_eq (2*c+1)
  obtain ⟨n,h,ge⟩ := ((small (2*a)).and (eventually_ge_atTop (s.sup id))).exists
  have le : s ⊆ points H n := fun i hi =>
    Schedule.in_points.mpr ⟨(le_sup (f:=id) hi).trans ge,hs hi⟩
  have := card_le_card le
  rw [mul_assoc] at h
  exact ⟨n,by omega⟩

def Spaced (s : Finset ℕ) := ∀ i ∈ s, ∀ j ∈ s, i < j → i+3 ≤ j

theorem thin (k : ℕ) (s : Finset ℕ) (h : 3*k ≤ s.card) :
    ∃ t ⊆ s, k ≤ t.card ∧ Spaced t := by
  induction k generalizing s with
  | zero => exact ⟨∅,empty_subset _,Nat.zero_le _,by simp [Spaced]⟩
  | succ k ih =>
    let i := s.min' (card_pos.mp (by omega))
    let u := s \ Ico i (i+3)
    have cut : 3*k ≤ u.card := by
      have hh := card_le_card_sdiff_add_card (s:=s) (t:=Ico i (i+3))
      rw [Nat.card_Ico] at hh
      unfold u
      omega
    obtain ⟨t,ht,sz,gap⟩ := ih u cut
    have low (j) (hj : j ∈ t) : i+3 ≤ j := by
      obtain ⟨mem,off⟩ := mem_sdiff.mp (ht hj)
      exact le_of_not_gt fun lt => off (mem_Ico.mpr ⟨min'_le _ _ mem,lt⟩)
    have hi : i ∉ t := fun hit => by have := low i hit;omega
    refine ⟨insert i t,insert_subset (min'_mem _ _) (ht.trans sdiff_subset),
      by rw [card_insert_of_notMem hi]; omega,?_⟩
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with e|hb
    · omega
    · exact low _ hb
    · have := low _ ha;omega
    · exact gap a ha b hb ab

theorem space {H F : Set ℕ} (h : Room H F) (m k r : ℕ) :
    ∃ (N : ℕ) (s : Finset ℕ), m ≤ N ∧ Spaced s ∧
      (∀ i ∈ s, i ∈ H ∧ m ≤ i ∧ i+k+3 ≤ N) ∧
      (points (F ∪ ↑(range m)) N).card*r < s.card := by
  obtain ⟨N,hN⟩ := h (3*r) (3*(m*r+1)+m+k+3)
  let t := points H N \ (range m ∪ Icc (N-(k+2)) N)
  have size := card_le_card_sdiff_add_card (s:=points H N) (t:=range m ∪ Icc (N-(k+2)) N)
  have loss := card_union_le (range m) (Icc (N-(k+2)) N)
  rw [card_range,Nat.card_Icc] at loss
  have ge := card_filter_le (range (N+1)) (· ∈ H)
  rw [card_range] at ge
  change (points H N).card ≤ _ at ge
  have le : points (F ∪ ↑(range m)) N ⊆ points F N ∪ range m := by
    intro i hi
    obtain ⟨l,hf|hm⟩ := Schedule.in_points.mp hi
    · exact mem_union_left _ (Schedule.in_points.mpr ⟨l,hf⟩)
    · exact mem_union_right _ hm
  have a := (card_le_card le).trans (card_union_le _ _)
  rw [card_range] at a
  have b := Nat.mul_le_mul_right r a
  rw [add_mul,mul_comm (points F N).card] at b
  rw [mul_assoc] at hN
  obtain ⟨s,hs,hc,hg⟩ := thin ((points (F ∪ ↑(range m)) N).card*r+1) t
    (by unfold t;omega)
  refine ⟨N,s,by omega,hg,?_,hc⟩
  intro i hi
  obtain ⟨p,q⟩ := mem_sdiff.mp (hs hi)
  obtain ⟨u,v⟩ := Schedule.in_points.mp p
  simp only [mem_union,mem_range,mem_Icc] at q
  exact ⟨v,by omega,by omega⟩

theorem close {b : ℕ} (hb : 2 ≤ b) {A C : Set ℕ} {n : ℕ}
    (agree : ∀ i < n+3, i ∈ A ↔ i ∈ C) :
    |D.val b A - D.val b C| ≤ 1/(4*(b:ℝ)^n) := by
  have eq : (∑ i ∈ range (n+3), (flag A i:ℝ)/(b:ℝ)^i) =
      ∑ i ∈ range (n+3), (flag C i:ℝ)/(b:ℝ)^i := by
    apply sum_congr rfl
    intro i hi
    simp [flag,agree i (mem_range.mp hi)]
  obtain ⟨a,a'⟩ := D.tail hb A n
  obtain ⟨c,c'⟩ := D.tail hb C n
  rw [eq] at a a'
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← abs_of_pos (show 0 < 4*(b:ℝ)^n by positivity),← abs_mul,abs_le]
  constructor <;> linarith

theorem grow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : (k:ℝ)+1 ≤ (b:ℝ)^k := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=k) |>.trans_le
    (Nat.pow_le_pow_left hb k) : k+1 ≤ b^k)

theorem split_distance {b n : ℕ} (hb : 2 ≤ b) {A C : Set ℕ}
    (diff : ¬ (n ∈ A ↔ n ∈ C))
    (same : ∀ i < n+3, i ≠ n → (i ∈ A ↔ i ∈ C)) :
    3/4 ≤ (b:ℝ)^n * |D.val b A - D.val b C| := by
  by_cases a : n ∈ A
  · have c : n ∉ C := fun h => diff (iff_of_true a h)
    exact (D.apart hb a c same).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have c : n ∈ C := by by_contra h;exact diff (iff_of_false a h)
  rw [abs_sub_comm]
  exact (D.apart hb c a (fun i l e => (same i l e).symm)).1.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem exclude {r b k N n : ℕ} {p : Poly (r+1)} (hb : 2 ≤ b)
    (lo : k+3 ≤ n) (hi : n+k+3 ≤ N)
    (A C : Fin (r+1) → Set ℕ)
    (diff : ¬ (n ∈ A 0 ↔ n ∈ C 0))
    (same : ∀ i < n+3, i ≠ n → (i ∈ A 0 ↔ i ∈ C 0))
    (other : ∀ j : Fin r, ∀ i ≤ N, i ∈ A j.succ ↔ i ∈ C j.succ)
    (ta : Trap p k (D.val b ∘ A)) (tc : Trap p k (D.val b ∘ C)) : False := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have fine (j : Fin r) : |D.val b (C j.succ) - D.val b (A j.succ)| ≤
      1/(4*(b:ℝ)^(n+k)) :=
    close hb (fun i e => (other j i (by omega)).symm)
  have near : Near (D.val b ∘ C) (D.val b ∘ A) (1/(k+1:ℝ)) := by
    intro j
    apply le_trans _ (show 1/(4*(b:ℝ)^k) ≤ 1/(k+1:ℝ) from
      one_div_le_one_div_of_le (by positivity) (by linarith [grow hb k]))
    apply close hb
    intro i e
    refine Fin.cases (same i (by omega) (by omega)).symm
      (fun l => (other l i (by omega)).symm) j
  have up := ta.2 _ tc.1 near _ (by positivity : 0 ≤ 1/(4*(b:ℝ)^(n+k))) fine
  simp only [Function.comp_apply] at up
  rw [abs_sub_comm,← mul_div_assoc,mul_one] at up
  have low := split_distance hb diff same
  have le := (le_div_iff₀ (by positivity : 0 < 4*(b:ℝ)^(n+k))).mp up
  rw [pow_add] at le
  have pos : 0 < (b:ℝ)^k := by positivity
  linarith [mul_le_mul_of_nonneg_right low pos.le,grow hb k]

/-- The pattern on fresh slots cannot be recovered from the free and past bits. -/
theorem pigeon {r b k m N : ℕ} {p : Poly (r+1)} {F K : Set ℕ} {s : Finset ℕ}
    (hb : 2 ≤ b) (lo : k+3 ≤ m) (gap : Spaced s)
    (slots : ∀ i ∈ s, i ∉ K ∧ i ∉ F ∧ m ≤ i ∧ i+k+3 ≤ N)
    (size : (points (F ∪ ↑(range m)) N).card*(r+1) < s.card)
    (A : ↥s.powerset → Fin (r+1) → Set ℕ)
    (bits : ∀ u j i, m ≤ i → i ≤ N → i ∉ F →
      (i ∈ A u j ↔ i ∈ K ∨ j = 0 ∧ i ∈ u.val))
    (bad : ∀ u, Trap p k (D.val b ∘ A u)) : False := by
  let Z := points (F ∪ ↑(range m)) N
  let code (u : ↥s.powerset) (j : Fin (r+1)) : ↥Z.powerset :=
    ⟨Z.filter (· ∈ A u j),mem_powerset.mpr (filter_subset _ _)⟩
  have sz : Fintype.card (Fin (r+1) → ↥Z.powerset) < Fintype.card ↥s.powerset := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,
      card_powerset,card_powerset,← pow_mul]
    exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) size
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code sz
  have same (j) (i) (hi : i ≤ N) (e : i ∈ F ∨ i < m) : i ∈ A u j ↔ i ∈ A v j := by
    have iz : i ∈ Z := Schedule.in_points.mpr ⟨hi,e.imp_right fun h => mem_range.mpr h⟩
    have hh := congrArg Subtype.val (congrFun eq j)
    have mem : i ∈ (code u j).val ↔ i ∈ (code v j).val := by rw [hh]
    simpa [code,iz] using mem
  have ex : ∃ n, ¬ (n ∈ u.val ↔ n ∈ v.val) := by
    by_contra! h
    exact ne (Subtype.ext (Finset.ext h))
  let n := Nat.find ex
  have hn : ¬ (n ∈ u.val ↔ n ∈ v.val) := Nat.find_spec ex
  have inside (i) (d : ¬ (i ∈ u.val ↔ i ∈ v.val)) : i ∈ s := by
    by_contra h
    exact d (iff_of_false (fun a => h (mem_powerset.mp u.property a))
      (fun a => h (mem_powerset.mp v.property a)))
  have ns := inside n hn
  obtain ⟨nk,nf,mn,nn⟩ := slots n ns
  apply exclude hb (lo.trans mn) nn (A u) (A v) _ _ _ (bad u) (bad v)
  · simpa [bits u 0 n mn (by omega) nf,bits v 0 n mn (by omega) nf,nk] using hn
  · intro i hi ine
    by_cases cond : i ∈ F ∨ i < m
    · exact same 0 i (by omega) cond
    push Not at cond
    have agree : i ∈ u.val ↔ i ∈ v.val := by
      by_contra h
      rcases lt_or_gt_of_ne ine with e|e
      · exact Nat.find_min ex e h
      have := gap n ns i (inside i h) e
      omega
    rw [bits u _ i cond.2 (by omega) cond.1,bits v _ i cond.2 (by omega) cond.1,agree]
  · intro j i hi
    by_cases cond : i ∈ F ∨ i < m
    · exact same _ i hi cond
    push Not at cond
    simp [bits u _ i cond.2 hi cond.1,bits v _ i cond.2 hi cond.1]
end
end Mine247.Graph
#print axioms Mine247.Graph.pigeon
