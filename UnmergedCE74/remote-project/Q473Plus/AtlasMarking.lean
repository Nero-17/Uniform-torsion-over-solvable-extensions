import Q473Plus.OneMarking
import Q473Plus.SpecQuotient
open AlgebraicGeometry
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473.DepthBridge
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))

theorem marking_of_atlas (analytic : GeometricUniformisation) (dim : A.dim = m)
    (S : Scheme) (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S) [∀ i, Mono (chart i)]
    (change : F₃ → (S ⟶ S))
    (compatible : ∀ i u, Spec.map (CommRingCat.ofHom (σ i u).toRingEquiv.toRingHom) ≫
      chart i = chart i ≫ change u)
    (point : (V₃ ≃+ T₃) → (Spec (CommRingCat.of L) ⟶ S))
    (cover : ∀ a, ∃ (i : J) (y : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (R i))),
      y ≫ chart i = point a)
    (natural : ∀ (a : V₃ ≃+ T₃) (s : L ≃ₐ[K] L) (u : F₃),
      (∀ z, a (u.val *ᵥ z) = (specAction s ≫
        (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) →
      Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ point a = point a ≫ change u) :
    Nonempty (OneMarking A R σ) := by
  apply marking_exists A R σ analytic dim
  intro a
  obtain ⟨i,y,hy⟩ := cover a
  obtain ⟨f,rfl⟩ := (specPointEquiv (R i) L).surjective y
  refine ⟨i,f,?_⟩
  intro s u hu
  have eq := natural a s u hu
  rw [← hy,← Category.assoc,Category.assoc _ (chart i) (change u),← compatible,← Category.assoc] at eq
  have he := (cancel_mono (chart i)).mp eq
  rw [specPointEquiv_apply,← Spec.map_comp,← Spec.map_comp] at he
  exact fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) r
end Q473Plus
