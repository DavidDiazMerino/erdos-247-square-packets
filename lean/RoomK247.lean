import Fusion247
import CountJ247

/-! A reserve of odd squares for the graph argument, separate from the
arbitrary nonsquare blocks. -/
namespace Mine247.K
open J Finset Filter
open scoped Classical
noncomputable section

def Slots := {x : ℕ | ∃ k, x ∈ block k}
def Reserve := {x : ℕ | x ∈ squareSet ∧ x % 2 = 1 ∧
  ∃ k, scale k ≤ x ∧ x ≤ (4*scale k)^2}
def Core := squareSet \ Reserve

theorem low (k : ℕ) : (4 * scale k)^2 ≤ radius (scale k) := by
  let n := scale k
  have hn : 64 ≤ n := big k
  have e : 16 ≤ n^4 := (by omega : 16 ≤ n).trans (Nat.le_self_pow (by decide) _)
  apply le_trans _ (spec (scale k)).1
  change (4*n)^2 ≤ n^6
  linarith [Nat.mul_le_mul_right (n^2) e]

theorem outside {x k : ℕ} (a : (4*scale k)^2 < x) (b : x ≤ finish (scale k)) :
    x ∉ Reserve := by
  rintro ⟨_,_,j,lo,hi⟩
  rcases le_or_gt j k with e|e
  · have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (increasing.monotone e)) 2
    omega
  · have := earlier e;omega

theorem core_mark (k : ℕ) : start k ∈ Core :=
  ⟨required k,outside ((low k).trans_lt (large (big k))) (order _ (big k)).2.le⟩

theorem grid_core : Rich Core := by
  intro d
  filter_upwards [rich (2*d),eventually_ge_atTop (2^(2*d))] with X hx h2
  obtain ⟨b,hb,le,g⟩ := hx
  have p : (2*b)^d ≤ X := by
    have q := Nat.mul_le_mul h2 le
    rw [←mul_pow,mul_comm 2 d,pow_mul,←pow_two] at q
    exact le_of_not_gt (fun z => (Nat.pow_lt_pow_left z (by decide : 2 ≠ 0)).not_ge q)
  refine ⟨2*b,by omega,p,?_⟩
  intro i hi h
  have eq : 2*b*i = b*(2*i) := by ring
  refine ⟨by rw [eq] at h ⊢;exact g _ (by omega) h,?_⟩
  rintro ⟨_,e,_⟩
  rw [show (2*b*i)^2 = 2*(2*b^2*i^2) by ring] at e
  omega

theorem core_blocks (B : ℕ) :
    ∃ R ≥ B, ∀ i : ℕ, R ≤ i → i ≤ R^2 → i^2 ∈ Core := by
  let n := scale B
  have hn : 64 ≤ n := big B
  have hb : B+64 ≤ n := high B
  refine ⟨5*n,by omega,?_⟩
  intro i hi le
  have v : i^2 ≤ radius n := by
    apply (Nat.pow_le_pow_left le 2).trans
    apply le_trans _ (spec n).1
    have e : 625 ≤ n^2 := by nlinarith
    linarith [Nat.mul_le_mul_right (n^4) e]
  have low' : scale B ≤ i^2 := (by omega : n ≤ i).trans (Nat.le_self_pow (by decide) _)
  have f := v.trans (longer hn).le
  exact ⟨⟨by omega,⟨i,rfl⟩,one_stage low' f (Or.inl (small_bg hn v))⟩,
    outside (k:=B) (Nat.pow_lt_pow_left (by omega : 4*n < i) (by decide)) f⟩

theorem slots_extra : Slots ⊆ extra (coded fun _ => Set.univ) := by
  rintro i ⟨k,h⟩
  exact ⟨Or.inr ⟨k,h,Set.mem_univ _⟩,(inside h).2.2⟩

theorem room : Graph.Room Reserve Slots := by
  intro a c
  obtain ⟨B,hB⟩ := eventually_atTop.mp (few (fun _ => Set.univ) (8*a))
  let k := B+2*c+1
  let n := scale k
  let N := (4*n)^2
  have high' : B+2*c+1+64 ≤ n := high k
  have ge : 4*n ≤ N := Nat.le_self_pow (by decide) _
  have small : 8*a*(points Slots N).card ≤ 4*n := by
    have e := hB N (by omega)
    rw [show N.sqrt = 4*n by unfold N;rw [pow_two,Nat.sqrt_eq]] at e
    apply le_trans _ e
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨le,mem⟩ := Schedule.in_points.mp hi
    exact Schedule.in_points.mpr ⟨le,slots_extra mem⟩
  have many : n ≤ (points Reserve N).card := by
    rw [← card_range n]
    apply card_le_card_of_injOn (fun i => (2*(n+i)+1)^2)
    · intro i hi
      have := mem_range.mp hi
      have lo : n ≤ (2*(n+i)+1)^2 := (by omega : n ≤ 2*(n+i)+1).trans (Nat.le_self_pow (by decide) _)
      have up : (2*(n+i)+1)^2 ≤ N := Nat.pow_le_pow_left (by omega : 2*(n+i)+1 ≤ 4*n) 2
      have u := up.trans (low k)
      have adm := one_stage (k:=k) lo (u.trans (longer (big k)).le) (Or.inl (small_bg (big k) u))
      have odd : (2*(n+i)+1)^2 % 2 = 1 := by rw [pow_two,Nat.mul_mod];simp
      exact Schedule.in_points.mpr ⟨up,⟨by positivity,⟨_,rfl⟩,adm⟩,odd,k,lo,up⟩
    intro i _ j _ e
    dsimp at e
    nlinarith
  rw [mul_assoc] at small
  exact ⟨N,by omega⟩

end
end Mine247.K
#print axioms Mine247.K.room
#print axioms Mine247.K.grid_core
#print axioms Mine247.K.core_blocks
