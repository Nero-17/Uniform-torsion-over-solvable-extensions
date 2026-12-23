import s03_782_blocks
import s03_782_move

namespace Q473.CE74.Factor782
open Q473.Blocks782

variable {K : Type*} [Field K]

def tr (v : V K) (a : K) : symp K :=
  ⟨Move782.transvection v a, Move782.preserves v a⟩

def generated (K : Type*) [Field K] : Subgroup (symp K) :=
  Subgroup.closure {g | ∃ (v : V K) (a : K), tr v a = g}

theorem tr_mem (v : V K) (a : K) : tr v a ∈ generated K :=
  Subgroup.subset_closure ⟨v, a, rfl⟩

theorem upper_factor (b : K) :
    upper b = tr (1,1,0,0) b * tr (1,0,0,0) (-b) * tr (0,1,0,0) (-b) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change upperMap b x = Move782.T (1,1,0,0) b
    (Move782.T (1,0,0,0) (-b) (Move782.T (0,1,0,0) (-b) x))
  ext <;> simp [upperMap, Move782.T, Move782.B] <;> ring

theorem shear_factor :
    shear (K := K) = tr (1,0,0,1) (-1 : K) * tr (1,0,0,0) 1 * tr (0,0,0,1) 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change shearByMap 1 x = Move782.T (1,0,0,1) (-1)
    (Move782.T (1,0,0,0) 1 (Move782.T (0,0,0,1) 1 x))
  ext <;> simp [shearByMap, Move782.T, Move782.B] <;> ring

theorem upper_mem (b : K) : upper b ∈ generated K := by
  rw [upper_factor]
  exact (generated K).mul_mem ((generated K).mul_mem (tr_mem _ _) (tr_mem _ _)) (tr_mem _ _)

theorem shear_mem : shear (K := K) ∈ generated K := by
  rw [shear_factor]
  exact (generated K).mul_mem ((generated K).mul_mem (tr_mem _ _) (tr_mem _ _)) (tr_mem _ _)

end Q473.CE74.Factor782
