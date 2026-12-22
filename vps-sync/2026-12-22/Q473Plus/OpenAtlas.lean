import Q473Plus.AtlasMarking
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

theorem field_point_in_chart {ι : Type} {S : Scheme} {U : ι → Scheme}
    (j : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (j i)] (cover : ∀ z : S, ∃ i, z ∈ Set.range (j i))
    {k : Type} [Field k] (x : Spec (CommRingCat.of k) ⟶ S) :
    ∃ (i : ι) (y : Spec (CommRingCat.of k) ⟶ U i), y ≫ j i = x := by
  obtain ⟨i,hi⟩ := cover (x (IsLocalRing.closedPoint k))
  have h : Set.range x ⊆ Set.range (j i) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k)]
    exact hi
  exact ⟨i,IsOpenImmersion.lift _ _ h,IsOpenImmersion.lift_fac _ _ h⟩

theorem marking_of_open_atlas (analytic : GeometricUniformisation) (dim : A.dim = m)
    (S : Scheme) (chart : ∀ i, Spec (CommRingCat.of (R i)) ⟶ S) [∀ i, IsOpenImmersion (chart i)]
    (change : F₃ → (S ⟶ S))
    (compatible : ∀ i u, Spec.map (CommRingCat.ofHom (σ i u).toRingEquiv.toRingHom) ≫
      chart i = chart i ≫ change u)
    (point : (V₃ ≃+ T₃) → (Spec (CommRingCat.of L) ⟶ S))
    (cover : ∀ z : S, ∃ i, z ∈ Set.range (chart i))
    (natural : ∀ (a : V₃ ≃+ T₃) (s : L ≃ₐ[K] L) (u : F₃),
      (∀ z, a (u.val *ᵥ z) = (specAction s ≫
        (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) →
      Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ point a = point a ≫ change u) :
    Nonempty (OneMarking A R σ) := by
  exact marking_of_atlas A R σ analytic dim S chart change compatible point
    (fun a => field_point_in_chart chart cover (point a)) natural
end Q473Plus
