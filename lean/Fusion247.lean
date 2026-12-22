import BlocksF247

/-! Scheduling the finite obstructions on disjoint windows of H. -/
namespace Mine247.Graph
open Filter Finset D
open scoped Classical Topology
noncomputable section

abbrev Job := Σ r : ℕ, Poly (r+1) × ℕ × ℕ × ℕ × ℕ

def Stops (K F : Set ℕ) (task : Job) (m N : ℕ) (t : Finset ℕ) : Prop :=
  ∀ A : Fin (task.1+1) → Set ℕ,
    (∀ j i, m ≤ i → i ≤ N → i ∉ F → (i ∈ A j ↔ i ∈ K ∨ j = 0 ∧ i ∈ t)) →
    ¬ Trap task.2.1 task.2.2.2.1 (D.val (task.2.2.1+2) ∘ A)

variable {K H F : Set ℕ}
theorem window (hk : Disjoint H K) (hf : Disjoint H F) (hr : Room H F)
    (task : Job) (start : ℕ) :
    ∃ (m N : ℕ) (t : Finset ℕ), start ≤ m ∧ task.2.2.2.2.1 ≤ m ∧ m ≤ N ∧
      (∀ i ∈ t, i ∈ H ∧ m ≤ i ∧ i ≤ N) ∧ Stops K F task m N t := by
  obtain ⟨r,p,b,k,d,l⟩ := task
  let m := start+d+k+3
  obtain ⟨N,s,mn,gap,slots,size⟩ := space hr m k (r+1)
  have ex : ∃ t : ↥s.powerset, Stops K F ⟨r,p,b,k,d,l⟩ m N t.val := by
    by_contra! contra
    unfold Stops at contra
    push Not at contra
    choose A bits bad using contra
    apply pigeon (b:=b+2) (p:=p) (k:=k) (K:=K) (by omega) (by omega) gap _ size A bits bad
    intro i hi
    obtain ⟨ih,il,iu⟩ := slots i hi
    exact ⟨Set.disjoint_left.mp hk ih,Set.disjoint_left.mp hf ih,il,iu⟩
  obtain ⟨t,stop⟩ := ex
  refine ⟨m,N,t.val,by dsimp [m];omega,by dsimp [m];omega,mn,?_,stop⟩
  intro i hi
  obtain ⟨ih,il,iu⟩ := slots i (mem_powerset.mp t.property hi)
  exact ⟨ih,il,by omega⟩

def Prefix (T : Path → Set ℕ) :=
  ∀ (x y : Path) (m : ℕ), (∀ i < m, x i = y i) → (m ∈ T x ↔ m ∈ T y)

theorem labels {x y : Path} {d : ℕ} (h : ∀ i < d, x i = y i) :
    label x d = label y d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [label,label,ih (fun i l => h i (by omega)),h d (by omega)]

def Robust (U : Path → Set ℕ) (F : Set ℕ) :=
  ∀ V : Path → Set ℕ, (∀ x, V x ⊆ F) → ∀ b : ℕ, 2 ≤ b →
    AlgebraicIndependent ℚ (series (fun x => U x ∪ V x) b)

theorem fusion (hk : Disjoint H K) (hf : Disjoint H F) (hr : Room H F) :
    ∃ T : Path → Set ℕ, (∀ x, T x ⊆ H) ∧ Prefix T ∧ Robust (fun x => K ∪ T x) F := by
  let _ : ∀ n : ℕ, Countable (Poly (n+1)) := fun n => count (n+1)
  obtain ⟨job,onto⟩ := exists_surjective_nat Job
  choose L R W good using window hk hf hr
  let start : ℕ → ℕ := Nat.rec 0 (fun n a => R (job n) a + 1)
  let m (n : ℕ) := L (job n) (start n)
  let N (n : ℕ) := R (job n) (start n)
  let t (n : ℕ) := W (job n) (start n)
  let d (n : ℕ) := (job n).2.2.2.2.1
  let l (n : ℕ) := (job n).2.2.2.2.2
  have data (n : ℕ) : start n ≤ m n ∧ d n ≤ m n ∧ m n ≤ N n ∧
      (∀ i ∈ t n, i ∈ H ∧ m n ≤ i ∧ i ≤ N n) ∧ Stops K F (job n) (m n) (N n) (t n) :=
    good (job n) (start n)
  have step (n) : start (n+1) = N n + 1 := rfl
  have inc : StrictMono start := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [step]
    exact Nat.lt_succ_of_le ((data n).1.trans (data n).2.2.1)
  have sep {a b} (e : a < b) : N a < m b :=
    (show N a < start (a+1) by rw [step];omega).trans_le
      ((inc.monotone e).trans (data b).1)
  let T (x : Path) := {i | ∃ n, label x (d n) = l n ∧ i ∈ t n}
  have localT (x : Path) (n i) (lo : m n ≤ i) (hi : i ≤ N n) :
      i ∈ T x ↔ label x (d n) = l n ∧ i ∈ t n := by
    refine ⟨?_,fun h => ⟨n,h⟩⟩
    rintro ⟨a,h,ha⟩
    obtain ⟨_,u,v⟩ := (data a).2.2.2.1 i ha
    rcases lt_trichotomy a n with e|e|e
    · have := sep e;omega
    · subst a;exact ⟨h,ha⟩
    · have := sep e;omega
  refine ⟨T,?_,?_,?_⟩
  · rintro x i ⟨n,_,hi⟩
    exact ((data n).2.2.2.1 i hi).1
  · intro x y i eq
    have same (n) (hi : i ∈ t n) : label x (d n) = label y (d n) :=
      labels fun j hj => eq j (hj.trans_le ((data n).2.1.trans
        ((data n).2.2.2.1 i hi).2.1))
    constructor
    · rintro ⟨n,h,hi⟩; exact ⟨n,(same n hi).symm.trans h,hi⟩
    · rintro ⟨n,h,hi⟩; exact ⟨n,(same n hi).trans h,hi⟩
  intro V sub b hb
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hb
  apply independent
  intro r u inj p k
  have diff : ∀ᶠ j in atTop, ∀ i : Fin r, label (u i.succ) j ≠ label (u 0) j :=
    eventually_all.mpr fun i => distinct (fun e => Fin.succ_ne_zero i (inj e))
  obtain ⟨j,hj⟩ := diff.exists
  obtain ⟨n,hn⟩ := onto ⟨r,p,b,k,j,label (u 0) j⟩
  have stop := (data n).2.2.2.2
  rw [hn] at stop
  let A (i : Fin (r+1)) := K ∪ T (u i) ∪ V (u i)
  have goodA (a : Fin (r+1)) (i) (lo : m n ≤ i) (hi : i ≤ N n) (off : i ∉ F) :
      i ∈ A a ↔ i ∈ K ∨ a = 0 ∧ i ∈ t n := by
    have eq : label (u a) (d n) = l n ↔ a = 0 := by
      unfold d l
      rw [hn]
      refine Fin.cases (by simp) (fun z => ?_) a
      simp [hj z]
    have nv : i ∉ V (u a) := fun h => off (sub _ h)
    simp only [A,Set.mem_union,nv,or_false,localT _ n i lo hi,eq]
  have protect := stop A goodA
  have eq : series (fun x => K ∪ T x ∪ V x) (b+2) ∘ u = D.val (b+2) ∘ A := by
    funext a
    apply tsum_congr
    intro i
    by_cases h : i ∈ A a
    · simp [A] at h
      simp [A,flag,h]
    · simp [A] at h
      simp [A,flag,h]
  rw [eq]
  exact protect

theorem prefix_continuous (T : Path → Set ℕ) (dep : Prefix T) (H : Set ℕ) :
    Continuous (fun x => fun i : H => decide ((i : ℕ) ∈ T x)) := by
  apply continuous_pi
  intro i
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_nhds_of_eventually_eq
  have e : ∀ᶠ y : Path in 𝓝 x, ∀ j : Fin i.val, y j.val = x j.val := by
    apply eventually_all.mpr
    intro j
    have h : ContinuousAt (fun y : Path => y j.val) x := (continuous_apply _).continuousAt
    rw [ContinuousAt,nhds_discrete Bool] at h
    exact tendsto_pure.mp h
  filter_upwards [e] with y hy
  exact decide_eq_decide.mpr (dep y x i.val fun j hj => hy ⟨j,hj⟩)

theorem injective_of_robust {T : Path → Set ℕ} (h : Robust (fun x => K ∪ T x) F) :
    Function.Injective T := by
  have ai := h (fun _ => ∅) (fun _ => Set.empty_subset _) 2 le_rfl
  intro x y he
  apply MvPolynomial.X_injective (R:=ℚ)
  apply algebraicIndependent_iff_injective_aeval.mp ai
  rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  simp [series, he]

/-- Lemma 2. The little-o condition is expressed with integer multipliers.
Continuity is for the Cantor product topology on both spaces. -/
theorem lemma_two (hk : Disjoint H K) (hf : Disjoint H F) (kf : Disjoint K F)
    (inf : H.Infinite)
    (small : ∀ a : ℕ, ∀ᶠ n in atTop, a * (points F n).card ≤ (points H n).card) :
    ∃ T : Path → Set ℕ, (∀ x, T x ⊆ H) ∧ Function.Injective T ∧
      Continuous (fun x => fun i : H => decide ((i : ℕ) ∈ T x)) ∧
      Prefix (fun x => K ∪ T x) ∧ (∀ x, Disjoint (K ∪ T x) F) ∧
      Robust (fun x => K ∪ T x) F := by
  obtain ⟨T,sub,dep,rob⟩ := fusion hk hf (room_of_little H F inf small)
  refine ⟨T,sub,injective_of_robust rob,prefix_continuous T dep H,?_,?_,rob⟩
  · intro x y m he; simp only [Set.mem_union,dep x y m he]
  · intro x; exact Disjoint.union_left kf (hf.mono_left (sub x))
end
end Mine247.Graph
#print axioms Mine247.Graph.lemma_two
