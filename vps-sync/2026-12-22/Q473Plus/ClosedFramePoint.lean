import Q473Plus.AffineCoverFramePoint
namespace Q473Plus
open Set
local notation "Ω" => AlgebraicClosure ℚ
variable {I : Type} (B : I → Type) [∀ i, CommRing (B i)] [∀ i, Algebra ℚ (B i)]
structure ClosedFramePoint (d : ℕ) where
  chart : I
  field : IntermediateField ℚ Ω
  [number : NumberField field]
  degree : Module.finrank ℚ field ≤ d
  value : B chart →ₐ[ℚ] field
  generates : IntermediateField.adjoin ℚ (Set.range (field.val.comp value)) = field
attribute [instance] ClosedFramePoint.number
variable {B} {K : Type} [Field K] [NumberField K] {d : ℕ}
theorem closed_frame_point (i : I) (E : IntermediateField ℚ K)
    (x : B i →ₐ[ℚ] E) (deg : Module.finrank ℚ E ≤ d)
    (span : IntermediateField.adjoin ℚ (Set.range (E.val.comp x)) = E) :
    ∃ (p : ClosedFramePoint B d) (φ : p.field →ₐ[ℚ] K) (h : p.chart = i),
      φ.comp p.value = (h.symm ▸ E.val.comp x : B p.chart →ₐ[ℚ] K) := by
  let e : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let L := E.map e
  let g : E →ₐ[ℚ] L := (e.comp E.val).codRestrict L.toSubalgebra (fun z => ⟨z,z.property,rfl⟩)
  have sur : Function.Surjective g := by
    rintro ⟨z,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  let f : E ≃ₐ[ℚ] L := AlgEquiv.ofBijective g ⟨g.injective,sur⟩
  let : Module.Finite ℚ L := Module.Finite.of_surjective f.toLinearMap f.surjective
  let : NumberField L := ⟨⟩
  have bound : Module.finrank ℚ L ≤ d := f.toLinearEquiv.finrank_eq ▸ deg
  have gen : IntermediateField.adjoin ℚ (Set.range (L.val.comp (f.toAlgHom.comp x))) = L := by
    have eq : Set.range (L.val.comp (f.toAlgHom.comp x)) = e '' Set.range (E.val.comp x) := by
      rw [← Set.range_comp]
      rfl
    rw [eq,← IntermediateField.adjoin_map,span]
  refine ⟨⟨i,L,bound,f.toAlgHom.comp x,gen⟩,E.val.comp f.symm.toAlgHom,rfl,?_⟩
  apply AlgHom.ext
  intro b
  exact congrArg E.val (f.symm_apply_apply (x b))
end Q473Plus
open Q473Plus.Effect.KernelPoint Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.DepthBridge Matrix CategoryTheory
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
set_option maxHeartbeats 2000000 in
theorem rational_frame_point (analytic : GeometricUniformisation) (dim : A.dim = m)
    {d : ℕ} (bound : Module.finrank ℚ K ≤ d)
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
    ∃ (p : ClosedFramePoint B d) (φ : p.field →ₐ[ℚ] K),
       represented p.chart ((IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)).comp (φ.comp p.value)) := by
  obtain ⟨i,E,x,le,span,rep⟩ := affine_cover_frame_point A analytic dim B represented chart
  obtain ⟨p,φ,h,eq⟩ := closed_frame_point (B := B) i E x (le.trans bound) span
  subst i
  refine ⟨p,φ,?_⟩
  rw [eq]
  exact rep
end Q473Plus
