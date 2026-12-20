import Q473.DepthBridge.ProductGeometry

namespace Q473Plus.Effect.Payload
open Q473.Variety Q473.ModelBridge Q473.Main Q473.DepthBridge
noncomputable section
variable {K : Type} [Field K] {A : AbelianVariety K}

def monoModelFourthPower (B : BinaryProduct A A)
    (C : BinaryProduct B.variety B.variety) : FinitePower A 4 where
  variety := C.variety
  dim := by rw [C.dim, B.dim]; omega
  points := {
    toFun := fun x => ![(B.points (C.points x).1).1, (B.points (C.points x).1).2,
      (B.points (C.points x).2).1, (B.points (C.points x).2).2]
    invFun := fun y => C.points.symm (B.points.symm (y 0,y 1), B.points.symm (y 2,y 3))
    left_inv := by intro x; simp
    right_inv := by
      intro y
      funext i
      fin_cases i <;> simp
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> simp }
  inc := ![C.inl.comp B.inl, C.inl.comp B.inr, C.inr.comp B.inl, C.inr.comp B.inr]
  proj := ![B.fst.comp C.fst, B.snd.comp C.fst, B.fst.comp C.snd, B.snd.comp C.snd]
  inc_apply := by
    intro j x
    funext i
    fin_cases j <;> fin_cases i <;>
      simp [GroundMap.comp_pts, C.inl_apply, C.inr_apply, B.inl_apply, B.inr_apply,
        Pi.single_apply]
  proj_apply := by
    intro i z
    fin_cases i <;>
      simp [GroundMap.comp_pts, C.fst_apply, C.snd_apply, B.fst_apply, B.snd_apply]

theorem monoModelFourthPower_variety (B : BinaryProduct A A)
    (C : BinaryProduct B.variety B.variety) :
    (monoModelFourthPower B C).variety = C.variety := rfl

end
end Q473Plus.Effect.Payload
