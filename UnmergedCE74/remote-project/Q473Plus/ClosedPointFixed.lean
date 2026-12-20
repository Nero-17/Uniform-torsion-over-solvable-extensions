import Q473Plus.ClosedFramePoint
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
    {J : Type} {B : J → Type} [∀ i, CommRing (B i)] [∀ i, Algebra ℚ (B i)]
theorem closed_point_of_fixed (bound : Module.finrank ℚ K ≤ d)
    (i : J) (v : B i →ₐ[ℚ] AlgebraicClosure K)
    (fixed : ∀ (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) b, s (v b) = v b) :
    ∃ (p : ClosedFramePoint B d) (φ : p.field →ₐ[ℚ] K) (h : p.chart = i),
      (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)).comp (φ.comp p.value) =
        (h.symm ▸ v : B p.chart →ₐ[ℚ] AlgebraicClosure K) := by
  have lift (b : B i) : ∃ z : K, algebraMap K (AlgebraicClosure K) z = v b := by
    apply IntermediateField.mem_bot.mp
    apply (InfiniteGalois.mem_bot_iff_fixed (v b)).mpr
    intro s
    exact fixed s b
  choose z hz using lift
  have inj := (algebraMap K (AlgebraicClosure K)).injective
  let r : B i →ₐ[ℚ] K := {
    toFun := z
    map_one' := inj (by simp only [hz, map_one])
    map_zero' := inj (by simp only [hz, map_zero])
    map_add' := fun a b => inj (by simp only [hz, map_add])
    map_mul' := fun a b => inj (by simp only [hz, map_mul])
    commutes' := fun a => inj (by rw [hz, v.commutes, IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]) }
  let E := IntermediateField.adjoin ℚ (Set.range r)
  let x : B i →ₐ[ℚ] E := r.codRestrict E.toSubalgebra (fun b => IntermediateField.subset_adjoin ℚ _ ⟨b,rfl⟩)
  have le : Module.finrank ℚ E ≤ d :=
    (LinearMap.finrank_le_finrank_of_injective (show Function.Injective E.val.toLinearMap from E.val.injective)).trans bound
  obtain ⟨p,φ,h,eq⟩ := closed_frame_point (B := B) i E x le rfl
  subst i
  refine ⟨p,φ,rfl,?_⟩
  rw [eq]
  exact AlgHom.ext hz
end Q473Plus
