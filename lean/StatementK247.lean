import RoomK247

/-! Simultaneous construction. The variable b is fixed before testing
algebraic independence. No cross-base assertion is made. -/
open Mine247 Mine247.J Mine247.K Filter Finset
open scoped Classical

theorem independent_square_packets :
    ∃ (Q C : Set ℕ) (s : ℕ → ℕ) (U : (ℕ → Bool) → Set ℕ),
      let F := {i : ℕ | ∃ k, s k < i ∧ i ≤ s k+k}
      let val := fun (A : Set ℕ) (b : ℕ) =>
        ∑' i : ℕ, (if i ∈ A then 1 else 0 : ℝ)/(b:ℝ)^i
      0 ∉ Q ∧ (∀ x ∈ Q, ∃ i : ℕ, x = i^2) ∧
      (∀ k, k ≤ s k ∧ s k ∈ C) ∧
      (∀ k, s k+k < s (k+1)) ∧
      (∀ i ∈ F, ¬ ∃ j : ℕ, i = j^2) ∧
      (∀ k : ℕ, ∀ᶠ n in atTop, k*((range (n+1)).filter (· ∈ F)).card ≤ n.sqrt) ∧
      (∀ x, C ⊆ U x ∧ U x ⊆ Q) ∧
      (∀ B : ℕ, ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ C) ∧
      (∀ e : ℕ, 0 < e → ∀ᶠ n in atTop,
        n^e ≤ n * ((range (n+1)).filter (· ∈ C)).card^(2*e)) ∧
      (∀ V : (ℕ → Bool) → Set ℕ, (∀ x, V x ⊆ F) → ∀ b : ℕ, 2 ≤ b →
        AlgebraicIndependent ℚ (fun x => val (U x ∪ V x) b)) ∧
      (∀ A : Set ℕ, (∀ k, s k ∈ A) → A ⊆ Q ∪ F → Transcendental ℚ (val A 2)) := by
  have hc : Disjoint Reserve Core := Set.disjoint_left.mpr fun _ h g => g.2 h
  have hf : Disjoint Reserve Slots := by
    apply Set.disjoint_left.mpr
    rintro x h ⟨k,g⟩
    exact (inside g).2.2 h.1.2.1
  obtain ⟨T,sub,_,rob⟩ := Graph.fusion hc hf room
  have eq : {i : ℕ | ∃ k, start k < i ∧ i ≤ start k+k} = Slots := by
    ext x; simp [Slots,block]
  refine ⟨squareSet,Core,start,fun x => Core ∪ T x,?_⟩
  dsimp only
  simp only [eq]
  refine ⟨fun h => lt_irrefl _ h.1,fun _ h => h.2.1,?_,?_,?_,?_,?_,core_blocks,lower grid_core,rob,?_⟩
  · intro k
    exact ⟨(show k ≤ scale k by have := high k;omega).trans (order _ (big k)).1.le,core_mark k⟩
  · intro k
    have bound : start k+k ≤ finish (scale k) := by
      rcases Nat.eq_zero_or_pos k with e|e
      · exact (show start k+k ≤ start k by omega).trans (order _ (big k)).2.le
      exact (inside (k:=k) (x:=start k+k) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)).2.1
    exact bound.trans_lt ((next k).trans ((order _ (big (k+1))).1))
  · rintro i ⟨k,g⟩
    exact (inside g).2.2
  · intro k
    filter_upwards [few (fun _ => Set.univ) k] with n hn
    apply le_trans _ hn
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨le,m⟩ := (Schedule.in_points (A:=Slots)).mp hi
    exact Schedule.in_points.mpr ⟨le,slots_extra m⟩
  · intro x
    exact ⟨Set.subset_union_left,fun i hi => hi.elim (fun h => h.1) (fun h => (sub x h).1)⟩
  · intro A ma sa
    rw [Nat.cast_ofNat,standard]
    apply family
    refine ⟨ma,?_⟩
    intro i hi
    rcases sa hi with sq|⟨k,h⟩
    · exact sq.2.2
    exact (keep_code (fun _ => Set.univ)).2 i (Or.inr ⟨k,h,Set.mem_univ _⟩)

#print axioms independent_square_packets
