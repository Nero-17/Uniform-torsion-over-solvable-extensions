import Q473.DepthBridge.ProductGeometry
namespace Q473Plus.Effect
open Q473.Variety Q473.ModelBridge Q473.Main Q473.DepthBridge
variable {K : Type} [Field K] {A B : AbelianVariety K}

theorem power_point_equiv (P : BinaryProduct A B) (W : FinitePower P.variety 4) :
    ∃ e : (A.Points × B.Points) × ((A.Points × B.Points) ×
      ((A.Points × B.Points) × (A.Points × B.Points))) ≃+ W.variety.Points,
      ∀ (s : Gal K) z, e (s • z) = s • e z := by
  let E : W.variety.Points ≃+ (A.Points × B.Points) × ((A.Points × B.Points) ×
      ((A.Points × B.Points) × (A.Points × B.Points))) :=
    { toFun := fun x => (P.points (W.points x 0), P.points (W.points x 1),
          P.points (W.points x 2), P.points (W.points x 3))
      invFun := fun z => W.points.symm ![P.points.symm z.1, P.points.symm z.2.1,
          P.points.symm z.2.2.1, P.points.symm z.2.2.2]
      left_inv := by
        intro x
        apply W.points.injective
        rw [AddEquiv.apply_symm_apply]
        funext i
        fin_cases i <;> simp
      right_inv := by intro z; simp
      map_add' := by intro x y; simp }
  refine ⟨E.symm, fun s z => ?_⟩
  have aux (x : W.variety.Points) (i : Fin 4) :
      P.points (W.points (s • x) i) = s • P.points (W.points x i) := by
    rw [← W.proj_apply, ← W.proj_apply, GroundMap.equivariant]
    apply Prod.ext
    · change (P.points _).1 = s • (P.points _).1
      rw [← P.fst_apply, ← P.fst_apply, GroundMap.equivariant]
    · change (P.points _).2 = s • (P.points _).2
      rw [← P.snd_apply, ← P.snd_apply, GroundMap.equivariant]
  have h (x : W.variety.Points) : E (s • x) = s • E x := by
    change (P.points (W.points (s • x) 0), P.points (W.points (s • x) 1),
      P.points (W.points (s • x) 2), P.points (W.points (s • x) 3)) = _
    rw [aux, aux, aux, aux]
    rfl
  apply E.injective
  rw [h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
end Q473Plus.Effect
