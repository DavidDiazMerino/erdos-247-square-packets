import RichH247

/-! A necessary finite sumset bound for any fixed quadratic relation. -/
namespace Mine247.H
open Finset Filter
open scoped Classical
noncomputable section

variable {A : Set ℕ} {a k : ℕ} {b c : ℤ}

theorem upper (root : poly a b c (D.val 2 A) = 0) (ha : 0 < a)
    (size : 4*(a:ℝ)+|(b:ℝ)| < 2^k) (N L : ℕ) :
    2^L * (cuts A k N \ danger A N L).card ≤ 2*a*(points A N).card^2 := by
  let S := cuts A k N \ danger A N L
  let e : ℕ ↪ ℕ := ⟨fun n => n+L,fun _ _ h => Nat.add_right_cancel h⟩
  have B := budget A N (S.map e)
  rw [sum_map] at B
  have lo (n) (hn : n ∈ S) : (2:ℝ)^L ≤ 2*a*energy A N (e n) := by
    obtain ⟨good,miss⟩ := mem_sdiff.mp hn
    obtain ⟨small,t,hit,nt,gap⟩ := mem_filter.mp good
    have low := floor_energy root ha size nt hit gap
    have grow := extend (mem_range.mp small).le (clean miss)
    change _ ≤ 2*a*energy A N (n+L)
    calc
      _ ≤ 2^L * (2*a*energy A n n) := le_mul_of_one_le_right (by positivity) low
      _ = 2*a*(2^L*energy A n n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left grow (by positivity)
  have total := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,←mul_sum,mul_comm] at total
  have h := total.trans (mul_le_mul_of_nonneg_left B (by positivity))
  change 2^L * S.card ≤ _
  exact_mod_cast h

theorem finite_bound (inf : A.Infinite) (ha : 0 < a) (root : poly a b c (D.val 2 A) = 0) :
    ∃ C : ℕ, ∀ N L : ℕ, 2^L*N ≤
      2^L*(C+(C+4*L)*(support A N).card) + 8*a*(points A N).card^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4*(a:ℝ)+|(b:ℝ)|)
  have size := hk.trans (show (k:ℝ) < 2^k by exact_mod_cast (Nat.lt_two_pow_self (n:=k)))
  obtain ⟨B,hB⟩ := growth inf ha root size
  obtain ⟨s,hs⟩ := inf.nonempty
  let C := s+4*(B+k+4)
  refine ⟨C,?_⟩
  intro N L
  have cmp : (before A N).card ≤ (support A N).card := by
    apply card_le_card_of_injOn (fun i => i+i)
    · intro i hi
      obtain ⟨lt,h⟩ := in_before.mp hi
      have m := Schedule.in_points.mpr ⟨lt.le,h⟩
      exact mem_image.mpr ⟨(i,i),mem_product.mpr ⟨m,m⟩,rfl⟩
    intro i _ j _ e
    dsimp at e;omega
  have lo := cover (B:=B) (k:=k) hB hs N
  have d := danger_bound A N L
  have rem := card_le_card_sdiff_add_card (s:=cuts A k N) (t:=danger A N L)
  have up := upper root ha size N L
  have total : N ≤ C+(C+4*L)*(support A N).card+4*(cuts A k N \ danger A N L).card := by
    have cmp' := Nat.mul_le_mul (show 4*(B+k+4) ≤ C by unfold C;omega) cmp
    have cs : s ≤ C := by unfold C;omega
    rw [add_mul,mul_assoc 4 L,mul_comm L]
    omega
  apply (Nat.mul_le_mul_left (2^L) total).trans
  rw [mul_add (2^L) _ (4*_)]
  apply Nat.add_le_add_left
  linarith

def ThinPairs (A : Set ℕ) :=
  ∃ D : ℕ, ∀ T M : ℕ, ∃ N ≥ M,
    (points A N).card^2 ≤ D*N ∧ T*(support A N).card ≤ N

theorem no_quad (inf : A.Infinite) (thin : ThinPairs A) (ha : 0 < a) (b c : ℤ) :
    poly a b c (D.val 2 A) ≠ 0 := by
  intro root
  obtain ⟨C,bound⟩ := finite_bound inf ha root
  obtain ⟨D,sparse⟩ := thin
  let L := 32*a*D
  have lg : 32*a*D ≤ 2^L := Nat.lt_two_pow_self.le
  obtain ⟨N,hn,u,v⟩ := sparse (4*(C+4*L)) (4*C+1)
  have t := bound N L
  rw [mul_assoc 4] at v
  have r : 2^L * (4*(C+(C+4*L)*(support A N).card)) < 2^L * (2*N) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have s := Nat.mul_le_mul_left (32*a) u
  rw [←mul_assoc] at s
  have w := s.trans (Nat.mul_le_mul_right N lg)
  have final : 4*(2^L*N) < 3*(2^L*N) := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left 4 t
      _ = 2^L*(4*(C+(C+4*L)*(support A N).card))+32*a*(points A N).card^2 := by ring
      _ < _ := Nat.add_lt_add_of_lt_of_le r w
      _ = _ := by ring
  omega

end
end Mine247.H
#print axioms Mine247.H.finite_bound
#print axioms Mine247.H.no_quad
