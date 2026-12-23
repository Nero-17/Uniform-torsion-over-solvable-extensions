import s06_17201_conditional
import s06_17300_conditional

namespace Q473.ColumnTransport
open Q473.CE74.Columns17201 Module LinearMap
variable {K : Type*} [Field K]

def reorder {a b : ℕ} {V : Type*} [AddCommGroup V] [Module K V] :
    (Fin a × Fin b → V) ≃ₗ[K] (Fin (a * b) → V) where
  toFun x j := x (finProdFinEquiv.symm j)
  invFun x j := x (finProdFinEquiv j)
  left_inv x := by funext j; exact congrArg x (finProdFinEquiv.symm_apply_apply j)
  right_inv x := by funext j; exact congrArg x (finProdFinEquiv.apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I H : Type*} [Fintype I] [AddCommGroup H] [Module K H]
    (t s m : I → ℕ)

abbrev Coord := ∀ i, Fin (t i) → Fin (m i) → Matrix (Fin (s i)) (Fin (s i)) K
abbrev Vec (i : I) := Fin (m i) × Fin (s i) → K
abbrev Target := ∀ i, Fin (t i * s i) → Vec (K := K) s m i

def globalColumns : Coord (K := K) t s m ≃ₗ[K] Target (K := K) t s m :=
  LinearEquiv.piCongrRight fun i => columns.trans reorder

theorem transport (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (e : H ≃ₗ[K] Coord (K := K) t s m) (T : Module.End K H)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (Matrix (Fin (s i)) (Fin (s i)) K))
    (act : ∀ x i a, e (T x) i a = (A i).mulVec (e x i a))
    (hT : finrank K (range T) = 1) :
    ∃ i, t i * s i = 1 ∧ finrank K (range (flatten (A i)).mulVecLin) = 1 := by
  let E := e.trans (globalColumns t s m)
  let C := (E.toLinearMap.comp T).comp E.symm.toLinearMap
  let B : ∀ i, Module.End K (Vec (K := K) s m i) := fun i => (flatten (A i)).mulVecLin
  have hr : finrank K (range C) = 1 := by
    unfold C
    rw [range_comp_of_range_eq_top _ E.symm.range, range_comp, LinearEquiv.finrank_map_eq, hT]
  have block : ∀ x i j, C x i j = B i (x i j) := by
    intro x i j
    obtain ⟨y, rfl⟩ := E.surjective x
    change E (T (E.symm (E y))) i j = B i (E y i j)
    rw [E.symm_apply_apply]
    change columns (e (T y) i) (finProdFinEquiv.symm j) =
      (flatten (A i)).mulVec (columns (e y i) (finProdFinEquiv.symm j))
    rw [show e (T y) i = fun a => (A i).mulVec (e y i a) from funext (act y i)]
    exact (standard_columns (A i) (e y i)).2.2 _
  obtain ⟨i, _, hi, hb, _⟩ := Q473.X17300.rank_one
    (fun i => t i * s i) B C block (fun i => Nat.mul_pos (ht i) (hs i)) hr
  exact ⟨i, hi, hb⟩

end Q473.ColumnTransport
