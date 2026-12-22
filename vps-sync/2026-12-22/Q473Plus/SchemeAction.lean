import Q473Plus.Cad.InvariantOrbit
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
variable {G : Type} [Group G] {U V : Scheme}

structure SchemeAction (G : Type) [Group G] (U : Scheme) where
  act : G → (U ⟶ U)
  one : act 1 = 𝟙 U
  mul : ∀ g h, act (g * h) = act h ≫ act g

namespace SchemeAction
variable (a : SchemeAction G U)

@[instance_reducible] noncomputable def points (Ω : Scheme) : MulAction G (Ω ⟶ U) where
  smul g z := z ≫ a.act g
  one_smul z := by change z ≫ a.act 1 = z; rw [a.one, Category.comp_id]
  mul_smul g h z := by
    change z ≫ a.act (g * h) = (z ≫ a.act h) ≫ a.act g
    rw [a.mul, Category.assoc]

theorem chart {R : Type} [CommRing R] [Algebra ℚ R] (σ : G →* (R ≃ₐ[ℚ] R))
    (i : Spec (CommRingCat.of R) ⟶ U)
    (equiv : ∀ g, i ≫ a.act g =
      Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom) ≫ i)
    (Ω : Scheme) :
    letI := a.points Ω
    ∀ (g : G) (z : Ω ⟶ Spec (CommRingCat.of R)), g • (z ≫ i) =
      (z ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)) ≫ i := by
  intro g z
  change (z ≫ i) ≫ a.act g = _
  rw [Category.assoc, equiv, Category.assoc]

def affineCharts (π : U ⟶ V) : Prop :=
  ∀ y : V, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
      (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
      (i : Spec (CommRingCat.of R) ⟶ U)
      (j : Spec (CommRingCat.of (invariantAlgebra σ)) ⟶ V)
      (_ : IsOpenImmersion i) (_ : IsOpenImmersion j),
      y ∈ Set.range j ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)) π j ∧
      ∀ g : G, i ≫ a.act g =
        Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom) ≫ i

theorem localCharts {π : U ⟶ V} (h : a.affineCharts π) (Ω : Scheme) :
    letI := a.points Ω
    ∀ y : V, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
      (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
      (i : Spec (CommRingCat.of R) ⟶ U)
      (j : Spec (CommRingCat.of (invariantAlgebra σ)) ⟶ V)
      (_ : IsOpenImmersion i) (_ : IsOpenImmersion j),
      y ∈ Set.range j ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)) π j ∧
      ∀ (g : G) (z : Ω ⟶ Spec (CommRingCat.of R)), g • (z ≫ i) =
        (z ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)) ≫ i := by
  intro y
  obtain ⟨R,cr,ar,ft,σ,i,j,oi,oj,hy,pb,e⟩ := h y
  exact ⟨R,cr,ar,ft,σ,i,j,oi,oj,hy,pb,a.chart σ i e Ω⟩

end SchemeAction
end Q473Plus


