import Q473StrataSame
import SearchOpenTransfer
import AtlasSourceIntegral

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000

theorem sameSmoothPowerBranch {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {D m : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (refs : SchemeCitations)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (gi : GeometricallyIntegral a.family.π)
    (sd : SmoothOfRelativeDimension m a.family.π)
    (fibre : ∀ x, topologicalKrullDim ↥(a.family.π ⁻¹' {x}) < a.r) :
    (∃ n, Tree a n) ∨
    ∃ (V : a.family.B.Opens) (b : Ranked k), Nonempty V ∧ IsAffineOpen V ∧
      b.family = a.family.rebase V.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧
      Smooth b.family.t ∧ GeometricallyIntegral b.family.t ∧
      (∃ y, b.family.valid y) ∧ GeometricallyIntegral b.family.π ∧
      SmoothOfRelativeDimension m b.family.π ∧
      (∀ x, topologicalKrullDim ↥(b.family.π ⁻¹' {x}) < b.r) ∧
      (∀ (j : ℕ) (L : Type) [Field L] [Algebra k L],
        IsIntegral (pullback (b.family.powers.q j ≫ b.family.t)
          (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ∧
      (∀ n, Tree b n → ∃ q, Tree a (max n q)) := by
  rcases sameSmoothOpenOrClosedBound a ha dim lt refs ih with
    done | ⟨V,b,nv,aff,eq,hr,hd,hb,st,it,valid,glue⟩
  · exact Or.inl done
  have tr := openTransfer a V gi sd fibre
  rw [← eq, ← hr] at tr
  obtain ⟨gib,sdb,fb⟩ := tr
  refine Or.inr ⟨V,b,nv,aff,eq,hr,hd,hb,st,it,valid,gib,sdb,fb,?_,glue⟩
  intro j L fieldL algL
  have ft := hb.t
  have sm := sdb.smooth
  exact ChildTags.sourceIntegral b j L

#print axioms sameSmoothPowerBranch
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
