import BalanceI247
import Mathlib.Algebra.BigOperators.Fin

/-! A modular certificate for a clean cubic coefficient at 3m. -/
namespace Mine247.I
open Finset
open scoped Classical
noncomputable section

def Far (s t L : ℕ) := s+L ≤ t ∨ t+L ≤ s
def Small (M U L x : ℕ) := x ≤ U ∧ Far (x % (4*M)) M L
def Big (M U L m x : ℕ) := x+2*U+L ≤ 3*m ∧ x ≡ M [MOD 4*M]
def OK (M U L m x : ℕ) := Small M U L x ∨ Big M U L m x

variable {M U L m x y z : ℕ}
theorem mixed (pos : 0 < L) (le : L ≤ M) (hm : m ≡ M [MOD 4*M])
    (hx : Big M U L m x) (hy : Big M U L m y) (hz : Small M U L z) :
    Far (x+y+z) (3*m) L := by
  by_contra e
  unfold Far at e
  let a := 3*m+L-(x+y+z)
  have eq : x+y+z+a = 3*m+L := by unfold a;omega
  have sm : 0 < a ∧ a < 2*L := by unfold a;omega
  have rel : x+y+(z+a) ≡ m+m+(m+L) [MOD 4*M] := by
    rw [←add_assoc,eq,show m+m+(m+L)=3*m+L by omega]
  have h := Nat.ModEq.add_left_cancel ((hx.2.trans hm.symm).add (hy.2.trans hm.symm)) rel
  have r := ((Nat.mod_modEq z (4*M)).add_right a).trans (h.trans (hm.add_right L))
  have b := Nat.mod_lt z (by omega : 0 < 4*M)
  have left := r.le_of_lt_add (by omega)
  have right := r.symm.le_of_lt_add (by omega)
  have := hz.2
  unfold Far at this
  omega

theorem triple (pos : 0 < L) (le : L ≤ M) (hm : m ≡ M [MOD 4*M])
    (lo : 3*U+L ≤ 3*m) (hx : OK M U L m x) (hy : OK M U L m y) (hz : OK M U L m z) :
    Far (x+y+z) (3*m) L ∨ x+y+z = 3*m := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact Or.inl (Or.inl (by linarith [hx.1,hy.1,hz.1]))
  · exact Or.inl (Or.inl (by linarith [hx.1,hy.1,hz.1]))
  · exact Or.inl (Or.inl (by linarith [hx.1,hy.1,hz.1]))
  · rw [show x+y+z=y+z+x by omega];exact Or.inl (mixed pos le hm hy hz hx)
  · exact Or.inl (Or.inl (by linarith [hx.1,hy.1,hz.1]))
  · rw [show x+y+z=x+z+y by omega];exact Or.inl (mixed pos le hm hx hz hy)
  · exact Or.inl (mixed pos le hm hx hy hz)
  · have eq : x+y+z ≡ 3*m [MOD 4*M] := by
      rw [show 3*m=m+m+m by omega]
      exact ((hx.2.trans hm.symm).add (hy.2.trans hm.symm)).add (hz.2.trans hm.symm)
    unfold Far
    by_cases h : x+y+z+L ≤ 3*m ∨ 3*m+L ≤ x+y+z
    · exact Or.inl h
    exact Or.inr (eq.eq_of_abs_lt (by rw [abs_lt];omega))

theorem zero_small (le : L ≤ M) : Small M U L 0 :=
  ⟨by omega,Or.inl (by simpa using le)⟩

theorem pair_far (pos : 0 < L) (le : L ≤ M) (hm : m ≡ M [MOD 4*M])
    (lo : 3*U+L ≤ 3*m) (hx : OK M U L m x) (hy : OK M U L m y) :
    Far (x+y) (3*m) L := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact Or.inl (by linarith [hx.1,hy.1])
  · exact Or.inl (by linarith [hx.1,hy.1])
  · exact Or.inl (by linarith [hx.1,hy.1])
  · simpa using mixed pos le hm hx hy (zero_small le)

end
end Mine247.I
#print axioms Mine247.I.triple
#print axioms Mine247.I.pair_far
