import Mathlib

namespace Q473.QBasis2286
open Matrix

variable {V L ι : Type*} [CommRing V] [IsDomain V] [Field L]
    [Algebra V L] [IsFractionRing V L] [Fintype ι] [DecidableEq ι]

noncomputable def restrictMatrix (Z : Submodule V (ι → L)) (M : Matrix ι ι L)
    (h : ∀ v ∈ Z, M *ᵥ v ∈ Z) : Z →ₗ[V] Z where
  toFun z := ⟨M *ᵥ z.val, h _ z.property⟩
  map_add' x y := by
    apply Subtype.ext
    change M *ᵥ (x.val + y.val) = M *ᵥ x.val + M *ᵥ y.val
    rw [Matrix.mulVec_add]
  map_smul' c x := by
    apply Subtype.ext
    change M *ᵥ (c • x.val) = c • (M *ᵥ x.val)
    rw [Matrix.mulVec_smul]

theorem columnBasis (Z : Submodule V (ι → L)) (P Q : Matrix ι ι L)
    (inv : Q * P = 1) (span : Z = Submodule.span V (Set.range (fun j i => Q i j))) :
    ∃ b : Module.Basis ι V Z,
      (∀ j, (b j).val = fun i => Q i j) ∧
      (∀ z : Z, ∀ i, algebraMap V L (b.repr z i) = (P *ᵥ z.val) i) ∧
      ∀ (M : Matrix ι ι L) (h : ∀ v ∈ Z, M *ᵥ v ∈ Z),
        (LinearMap.toMatrix b b (restrictMatrix Z M h)).map (algebraMap V L) =
          P * M * Q := by
  have pinv : P * Q = 1 := mul_eq_one_comm.mp inv
  have recover (c : ι → V) :
      P *ᵥ (∑ j, c j • (fun i => Q i j)) = fun j => algebraMap V L (c j) := by
    have eq : (∑ j, c j • (fun i => Q i j)) = Q *ᵥ (fun j => algebraMap V L (c j)) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [eq, Matrix.mulVec_mulVec, pinv, Matrix.one_mulVec]
  have li : LinearIndependent V (fun j i => Q i j) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have h := recover c
    rw [hc, Matrix.mulVec_zero] at h
    apply IsFractionRing.injective V L
    rw [map_zero]
    exact (congrFun h j).symm
  subst Z
  let b := Module.Basis.span li
  have col (j : ι) : (b j).val = fun i => Q i j := by
    simp [b, Module.Basis.span_apply]
  have coord (z : Submodule.span V (Set.range (fun j i => Q i j))) (i : ι) :
      algebraMap V L (b.repr z i) = (P *ᵥ z.val) i := by
    have hz := congrArg (Submodule.span V (Set.range (fun j i => Q i j))).subtype
      (b.sum_repr z)
    simp only [map_sum, map_smul, Submodule.subtype_apply, col] at hz
    have eq := recover (fun j => b.repr z j)
    rw [hz] at eq
    exact (congrFun eq i).symm
  refine ⟨b, col, coord, ?_⟩
  intro M h
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, coord]
  change (P *ᵥ (M *ᵥ (b j).val)) i = (P * M * Q) i j
  rw [col, Matrix.mulVec_mulVec]
  rfl

#print axioms columnBasis
end Q473.QBasis2286
