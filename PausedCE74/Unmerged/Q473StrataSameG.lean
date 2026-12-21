import Q473StrataSameF
import Q473StrataTreeE
import SearchOpenTransfer
import AtlasSourceIntegral

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5000

theorem sameSmoothPrincipalDimension {k : Type} [Field k] [CharZero k]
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
      Smooth (b.family.π ≫ b.family.t) ∧
      topologicalKrullDim ↥((V : Set ↥a.family.B)ᶜ) < D ∧
      (∀ s : Γ(a.family.B, V), s ≠ 0 →
        topologicalKrullDim ↥((a.family.B.basicOpen s : Set ↥a.family.B)ᶜ) < D ∧
        ∃ p : Strata (Smaller (measure (fun _ : Ranked k => True)) ⟨a,trivial⟩),
          handles ⟨a,trivial⟩ {a.family with base := a.family.base ∩
            (a.family.B.basicOpen s : Set ↥a.family.B)ᶜ} p ∧
          ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n) ∧
      (∀ n, Tree b n → ∃ q, Tree a (max n q)) := by
  rcases sameSmoothPrincipalWitness a ha dim lt refs ih gi sd fibre with
    done | ⟨V,b,nv,aff,eq,hr,hd,hb,st,it,valid,gib,sdb,fb,power,sm,principal,glue⟩
  · exact Or.inl done
  have live : (V : Set ↥a.family.B).Nonempty := by
    obtain ⟨x⟩ := nv
    exact ⟨_,x.property⟩
  refine Or.inr ⟨V,b,nv,aff,eq,hr,hd,hb,st,it,valid,gib,sdb,fb,power,sm,
    complement_dim_lt dim V.isOpen live,?_,glue⟩
  intro s hs
  have nonempty : (a.family.B.basicOpen s : Set ↥a.family.B).Nonempty := by
    by_contra he
    exact hs (eq_zero_of_basicOpen_eq_bot s
      (bot_unique fun p hp => (he ⟨p,hp⟩).elim))
  exact ⟨complement_dim_lt dim (a.family.B.basicOpen s).isOpen nonempty,principal s hs⟩

#print axioms sameSmoothPrincipalDimension
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
