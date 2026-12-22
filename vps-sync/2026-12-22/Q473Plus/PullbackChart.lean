import Q473Plus.OpenAtlas
import Q473Plus.SpecOrbitCover
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
variable {G k : Type} [Group G] [Field k]
local notation "Ω" => Spec (CommRingCat.of k)
variable {U V : Scheme} (π : U ⟶ V)
theorem spec_cover_of_charts [MulAction G (Ω ⟶ U)]
    (localCharts : ∀ y : V, ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R)
      (_ : Algebra.FiniteType ℚ R) (σ : G →* (R ≃ₐ[ℚ] R))
      (i : Spec (CommRingCat.of R) ⟶ U)
      (j : Spec (CommRingCat.of (invariantAlgebra σ)) ⟶ V)
      (_ : IsOpenImmersion i) (_ : IsOpenImmersion j),
      y ∈ Set.range j ∧
      IsPullback i (Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)) π j ∧
      ∀ (g : G) (z : Ω ⟶ Spec (CommRingCat.of R)), g • (z ≫ i) =
        (z ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)) ≫ i) :
    SpecOrbitCover G k (fun z : Ω ⟶ U => z ≫ π) := by
  intro y
  obtain ⟨R,rr,ar,ft,σ,i,j,oi,oj,hy,pb,act⟩ := localCharts (y (IsLocalRing.closedPoint k))
  let P := Spec.map (CommRingCat.ofHom (invariantAlgebra σ).val.toRingHom)
  let b := fun z : Ω ⟶ Spec (CommRingCat.of (invariantAlgebra σ)) => z ≫ j
  let W := Set.range b
  have hW : y ∈ W := by
    have h : Set.range y ⊆ Set.range j := by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z (show Ω from IsLocalRing.closedPoint k)]
      exact hy
    exact ⟨IsOpenImmersion.lift _ _ h,IsOpenImmersion.lift_fac _ _ h⟩
  let B := Equiv.ofInjective b (fun _ _ e => (cancel_mono j).mp e)
  let T := (fun z : Ω ⟶ U => z ≫ π) ⁻¹' W
  let a : (Ω ⟶ Spec (CommRingCat.of R)) → T := fun z =>
    ⟨z ≫ i,z ≫ P,by change (z ≫ P) ≫ j = (z ≫ i) ≫ π; rw [Category.assoc,Category.assoc,pb.w]⟩
  have ha : Function.Bijective a := by
    constructor
    · exact fun _ _ e => (cancel_mono i).mp (congrArg Subtype.val e)
    · rintro ⟨z,u,hu⟩
      exact ⟨pb.lift z u hu.symm,Subtype.ext (pb.lift_fst _ _ _)⟩
  let A := Equiv.ofBijective a ha
  have lift (z : T) : A.symm z ≫ i = z.val :=
    congrArg Subtype.val (A.apply_symm_apply z)
  refine ⟨W,hW,R,rr,ar,ft,σ,A.symm,B.symm,?_,?_⟩
  · intro z
    apply B.injective
    rw [B.apply_symm_apply]
    apply Subtype.ext
    change z.val ≫ π = (A.symm z ≫ P) ≫ j
    rw [Category.assoc,← show i ≫ π = P ≫ j from pb.w,← Category.assoc,lift]
  · intro z g
    let u := A.symm z ≫ Spec.map (CommRingCat.ofHom (σ g⁻¹).toRingEquiv.toRingHom)
    have eq : (A u).val = g • z.val := by
      change u ≫ i = _
      rw [← lift z,act]
    refine ⟨eq ▸ (A u).property,?_⟩
    exact (A.symm_apply_eq.mpr (Subtype.ext eq.symm))
end Q473Plus
