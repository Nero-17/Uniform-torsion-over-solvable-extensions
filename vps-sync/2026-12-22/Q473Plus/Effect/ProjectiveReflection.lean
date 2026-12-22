import Q473Plus.Effect.PolarCancel
import Q473Plus.Effect.ProjectiveUnit
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.DepthBridge
open Q473.DepthBridge.GeometricDescent
namespace Q473Plus.Effect.Atlas.Query
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
theorem projective_marked_reflection {P : Scheme.{0}} (π : P ⟶ (geometricSpec K).left)
    (a b : (cover A.obj).left ⟶ P) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ π = (scalar A.obj).left) (hb : b ≫ π = (scalar A.obj).left)
    (same : Set.range (geometricMark A a) = Set.range (geometricMark A b))
    (law : ((geometricSpec K).left ⟶ P) → ((geometricSpec K).left ⟶ P) →
      ((geometricSpec K).left ⟶ P) → Prop)
    (src : ∀ x y z, law (geometricMark A a x) (geometricMark A a y) (geometricMark A a z) ↔ x+y=z)
    (dst : ∀ x y z, law (geometricMark A b x) (geometricMark A b y) (geometricMark A b z) ↔ x+y=z) 
    {E D H : Type} [Ring E] [StarRing E] [AddCommGroup D] [AddCommGroup H]
    (analytic : GeometricUniformisation) (identify : E ≃+* ↥(geometricEndRing A))
    (μ : A.Points →+ D) (dual : ↥(geometricEndRing A) → D →+ D)
    (adj : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (B C : E) {N : ℕ} (hn : 0 < N)
    (hyperplane : (A.Points → ((geometricSpec K).left ⟶ P)) → A.Points → D)
    (pull : ∀ u : (↥(geometricEndRing A))ˣ, ∀ x,
       hyperplane (geometricMark A b ∘ u.val.val) x =
         dual u.val (hyperplane (geometricMark A b) (u.val.val x)))
    (ba : ∀ x, hyperplane (geometricMark A a) x = (2*N) • μ ((identify B).val x))
    (bc : ∀ x, hyperplane (geometricMark A b) x = (2*N) • μ ((identify C).val x))
    (β δ : H →+ A.Points) (marks : Set H) (gen : AddSubgroup.closure marks = ⊤)
    (slots : ∀ x ∈ marks, geometricMark A a (β x) = geometricMark A b (δ x)) :
    ∃ u : (↥(geometricEndRing A))ˣ,
      (∀ x, μ ((identify B).val x) = dual u.val (μ ((identify C).val (u.val.val x)))) ∧
      ∀ w, u.val.val (β w) = δ w := by
  obtain ⟨u,hu⟩ := unit_of_projective_graph A π a b ha hb same law src dst
  refine ⟨u,?_,?_⟩
  · apply RankTables.projective_polar_cancel analytic A identify μ (fun f => dual f) adj B C u hn
    intro x
    have eq : geometricMark A b ∘ u.val.val = geometricMark A a := funext hu
    have h := pull u x
    rw [eq, ba, bc, map_nsmul] at h
    exact h
  · let f := u.val.val.comp β
    have le : AddSubgroup.closure marks ≤ f.eqLocus δ := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change u.val.val (β x) = δ x
      exact mark_injective A b ((hu (β x)).trans (slots x hx))
    rw [gen] at le
    exact fun x => le (AddSubgroup.mem_top x)
end Q473Plus.Effect.Atlas.Query
