import Q473StrataSameB
import SearchOpenTransfer
import AtlasSourceIntegral

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000

theorem sameSmoothPowerWitness {k : Type} [Field k] [CharZero k]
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
      (∃ y, (a.family.rebase V.ι).valid y ∧ a.family.valid (y ≫ V.ι)) ∧ GeometricallyIntegral b.family.π ∧
      SmoothOfRelativeDimension m b.family.π ∧
      (∀ x, topologicalKrullDim ↥(b.family.π ⁻¹' {x}) < b.r) ∧
      (∀ (j : ℕ) (L : Type) [Field L] [Algebra k L],
        IsIntegral (pullback (b.family.powers.q j ≫ b.family.t)
          (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ∧
      (∀ n, Tree b n → ∃ q, Tree a (max n q)) := by
  rcases sameSmoothPowerBranch a ha dim lt refs ih gi sd fibre with
    done | ⟨V,b,nv,aff,eq,hr,hd,hb,st,it,valid,gib,sdb,fb,power,glue⟩
  · exact Or.inl done
  refine Or.inr ⟨V,b,nv,aff,eq,hr,hd,hb,st,it,?_,gib,sdb,fb,power,glue⟩
  rw [eq] at valid
  obtain ⟨y,hy⟩ := valid
  refine ⟨y,hy,?_,?_⟩
  · rw [Category.assoc]
    exact hy.1
  · exact hy.2

#print axioms sameSmoothPowerWitness
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
