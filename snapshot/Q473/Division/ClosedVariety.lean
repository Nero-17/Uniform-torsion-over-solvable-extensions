import Q473.Division.RestrictedGroup
import Q473.Division.ReducedProduct
import Q473.Division.StableDescent
import Q473.DepthBridge.BinaryScheme

/-! Construction of the abelian subvariety from a connected closed subset
whose geometric points form a subgroup. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.Division
open SubgroupScheme

variable {K : Type} [Field K] [NumberField K]

theorem closedSubgroupVariety_of_cartier (A : AbelianVariety K)
    (hc : CartierConnected) : ClosedSubgroupVariety A := by
  rintro F hF Z hZ hconn ⟨S, hS⟩
  letI : NumberField F := NumberField.of_module_finite K F
  letI : IsProper A.obj.hom := A.proper
  obtain ⟨X,j,hj,hr,hred⟩ := reduced_closed Z hZ
  let Y := Over.mk (j ≫ pullback.snd A.obj.hom (baseSpecMap F))
  have hbase : j ≫ pullback.snd A.obj.hom (baseSpecMap F) = Y.hom := rfl
  have hS' : ∀ x, supportOver F A x ∈ Set.range j ↔ x ∈ S := by
    rw [hr]
    exact hS
  have hp : IsProper Y.hom := by
    change IsProper (j ≫ pullback.snd A.obj.hom (baseSpecMap F))
    infer_instance
  have hX : ConnectedSpace X := by
    apply j.isClosedEmbedding.toIsEmbedding.toHomeomorph.connectedSpace_iff.mpr
    apply isConnected_iff_connectedSpace.mp
    rw [hr]
    exact hconn
  letI : AlgebraicGeometry.IsReduced Y.left := hred
  letI : AlgebraicGeometry.IsReduced (pullback Y.hom Y.hom) := reduced_square Y.hom
  let G : CommutativeLaw Y := law (Y := Y) j hbase S hS'
  obtain ⟨hs, hgc⟩ := hc F Y hp hred hX G
  obtain ⟨d, hd⟩ := Q473.CountBridge.exists_scheme_dimension_bound Y.hom
  obtain ⟨n, hn⟩ := Q473.DepthBridge.scheme_dim_nat_of_bound
    (Classical.choice (inferInstance : Nonempty X)) hd
  let B : AbelianVariety F := {
    obj := Y
    smooth := hs
    proper := hp
    connected := hgc
    dim := n
    dim_eq := hn
    groupLaw := G.groupLaw
    natural := G.natural }
  let k : B.sections (fieldTest F) →+ A.Points :=
    AddMonoidHom.mk' (fun x => evaluate F A (𝟙 (fieldTest F))
      (ambient (Y := Y) j hbase (show fieldTest F ⟶ Y from x)))
      (geometric_add (Y := Y) j hbase S hS')
  refine ⟨B, j, k, hj, hbase, hr, ?_⟩
  intro y
  let x : fieldTest F ⟶ Y := y
  have he := eval_ambient (Y := Y) j hbase x (𝟙 (fieldTest F))
  exact he.trans (Category.id_comp _)

theorem stableCMImageModel_of_cartier (A : AbelianVariety K)
    (comparison : ∀ (L : Type) [Field L] [NumberField L],
      (∀ X : AbelianVariety L, AnalyticUniformisation X) ∧
      ∀ X : AbelianVariety (AlgebraicClosure L), AnalyticUniformisation X)
    (split : PoincareSplitting A) (hc : CartierConnected) :
    StableCMImageModel A :=
  stableCMImageModel_of_closedSubgroup A comparison split
    (closedSubgroupVariety_of_cartier A hc)

end Q473.Division

