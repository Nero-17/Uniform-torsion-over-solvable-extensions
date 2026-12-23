import Mathlib

namespace Q473.HomCoords1623D
noncomputable section

variable {R M N I J K : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J]

-- Right actions are representations of the opposite ring.
variable (A : Rᵐᵒᵖ →+* Module.End ℤ M) (B : Rᵐᵒᵖ →+* Module.End ℤ N)
  (b : Module.Basis I ℤ M) (c : Module.Basis J ℤ N) (g : K → Rᵐᵒᵖ)

def Compatible (f : M →ₗ[ℤ] N) : Prop :=
  ∀ r, f.comp (A r) = (B r).comp f

def Intertwines (T : Matrix J I ℤ) : Prop :=
  ∀ k, T * LinearMap.toMatrix b b (A (g k)) =
    LinearMap.toMatrix c c (B (g k)) * T

variable (hg : AddSubgroup.closure (Set.range g) = ⊤)
include hg in
theorem test (f : M →ₗ[ℤ] N) :
    Compatible A B f ↔ Intertwines A B b c g (LinearMap.toMatrix b c f) := by
  have coord (r : Rᵐᵒᵖ) :
      f.comp (A r) = (B r).comp f ↔
      LinearMap.toMatrix b c f * LinearMap.toMatrix b b (A r) =
        LinearMap.toMatrix c c (B r) * LinearMap.toMatrix b c f := by
    rw [← LinearMap.toMatrix_comp b b c, ← LinearMap.toMatrix_comp b c c]
    exact (LinearMap.toMatrix b c).injective.eq_iff.symm
  constructor
  · exact fun h k => (coord (g k)).mp (h (g k))
  · intro h
    let S : AddSubgroup Rᵐᵒᵖ :=
      { carrier := {r | f.comp (A r) = (B r).comp f}
        zero_mem' := by
          change f.comp (A 0) = (B 0).comp f
          ext x
          simp
        add_mem' := by
          intro r s hr hs
          change f.comp (A r) = (B r).comp f at hr
          change f.comp (A s) = (B s).comp f at hs
          change f.comp (A (r + s)) = (B (r + s)).comp f
          rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hr, hs]
        neg_mem' := by
          intro r hr
          change f.comp (A r) = (B r).comp f at hr
          change f.comp (A (-r)) = (B (-r)).comp f
          rw [map_neg, map_neg, LinearMap.comp_neg, LinearMap.neg_comp, hr] }
    have hs : AddSubgroup.closure (Set.range g) ≤ S := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨k, rfl⟩
      exact (coord (g k)).mpr (h k)
    rw [hg] at hs
    exact fun r => hs (show r ∈ (⊤ : AddSubgroup Rᵐᵒᵖ) from trivial)

def coords (gen : AddSubgroup.closure (Set.range g) = ⊤) :
    {f // Compatible A B f} ≃ {T // Intertwines A B b c g T} where
  toFun f := ⟨LinearMap.toMatrix b c f.val, (test A B b c g gen _).mp f.property⟩
  invFun T := ⟨(LinearMap.toMatrix b c).symm T.val, by
    apply (test A B b c g gen _).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact T.property⟩
  left_inv f := Subtype.ext ((LinearMap.toMatrix b c).symm_apply_apply f.val)
  right_inv T := Subtype.ext ((LinearMap.toMatrix b c).apply_symm_apply T.val)

theorem entry (f : {f // Compatible A B f}) (j : J) (i : I) :
    (coords A B b c g hg f).val j i = c.repr (f.val (b i)) j :=
  LinearMap.toMatrix_apply b c f.val j i

theorem recover (T : {T // Intertwines A B b c g T}) (x : M) :
    ((coords A B b c g hg).symm T).val x =
      ∑ j, (T.val.mulVec (b.repr x)) j • c j :=
  Matrix.toLin_apply b c T.val x

end
end Q473.HomCoords1623D
