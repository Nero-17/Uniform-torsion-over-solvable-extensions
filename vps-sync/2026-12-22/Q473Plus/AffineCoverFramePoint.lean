import Q473Plus.StableFrameOrbit
import Q473Plus.Cad.EtaleFiber
open Q473Plus.Effect.KernelPoint Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.DepthBridge Matrix CategoryTheory
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
set_option maxHeartbeats 2000000 in
theorem affine_cover_frame_point (analytic : GeometricUniformisation) (dim : A.dim = m)
    {I : Type} (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℚ (B i)]
    (represented : ∀ i, (B i →ₐ[ℚ] AlgebraicClosure K) → Prop)
    (chart : ∀ (a : V₃ ≃+ T₃) (w : F₃ → AlgebraicClosure K),
      (∀ u, (∀ x, w (x*u) = w x) → u = 1) →
      ∃ (i : I) (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
        (shift : F₃ → R ≃ₐ[ℚ] R) (q : B i →ₐ[ℚ] R)
        (eval : (V₃ → T₃) → (F₃ → AlgebraicClosure K) → R → AlgebraicClosure K),
        (∀ u b, shift u (q b) = q b) ∧
        (∃ y : R →ₐ[ℚ] AlgebraicClosure K, represented i (y.comp q) ∧ ∀ r, y r = eval a w r) ∧
        (∀ (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) r,
          s (eval a w r) = eval (fun z => specAction s ≫
              (show geometricSpec K ⟶ torsionScheme A 3 1 from a z)) (fun x => s (w x)) r) ∧
        (∀ (u : F₃) r, eval (fun z => a (u.val *ᵥ z)) (fun x => w (x*u⁻¹)) r =
          eval a w (shift u r))) :
    ∃ (i : I) (E : IntermediateField ℚ K) (x : B i →ₐ[ℚ] E),
       Module.finrank ℚ E ≤ Module.finrank ℚ K ∧
       IntermediateField.adjoin ℚ (Set.range (E.val.comp x)) = E ∧
       represented i ((IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)).comp (E.val.comp x)) := by
  obtain ⟨a,w,free,stable⟩ := stable_frame_orbit A analytic dim
  obtain ⟨i,R,rr,alg,shift,q,eval,invariant,⟨y,hy,he⟩,gal,retag⟩ := chart a w free
  let v := y.comp q
  have lift (b : B i) : ∃ z : K, algebraMap K (AlgebraicClosure K) z = v b := by
    apply IntermediateField.mem_bot.mp
    apply (InfiniteGalois.mem_bot_iff_fixed (v b)).mpr
    intro s
    obtain ⟨u,⟨ha,hw⟩,_⟩ := stable s
    change s (y (q b)) = y (q b)
    rw [he,gal,← funext ha,funext hw,retag,invariant]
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
  refine ⟨i,E,x,LinearMap.finrank_le_finrank_of_injective (show Function.Injective E.val.toLinearMap from E.val.injective),rfl,?_⟩
  have heq : (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)).comp (E.val.comp x) = v := AlgHom.ext hz
  rw [heq]
  exact hy
end Q473Plus
