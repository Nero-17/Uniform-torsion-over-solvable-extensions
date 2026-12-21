import CommonSeededCount
import Q473StrataReducedIntegralTreeNative15
import AtlasStrat23PositiveBranch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Q473Plus.Effect.FiniteProof Atlas Atlas.Query
set_option maxHeartbeats 4400000
attribute [local instance] ChildTags.SeedAtlas.ringR ChildTags.SeedAtlas.domainR ChildTags.SeedAtlas.alg
theorem reducedSeededTreeNative21 {k : Type} [Field k] [NumberField k] [Algebra k ℂ] [Encodable k] [DecidableEq k]
    (a : Ranked k) (ha : AtlasLocal a)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (ref : SimmonsTowsner (AlgebraicClosure k))
    (model : ∀ (d : Ranked k) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      (∀ j, ∃ C : ChildTags.SeedAtlas d j, C.chart ≫ (d.family.powers.q j ≫ d.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R))) →
      ∀ b, d.family.valid b → 0 < m →
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (CommRingCat.of Ω) ⟶ d.family.B),
        SmoothOfRelativeDimension m (pullback.snd d.family.π u)) → ChildTags.CertifiedPowerInput d) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  suffices h : ∃ m, Tree a m by
    obtain ⟨m,t⟩ := h
    exact ⟨m,t,t.sound⟩
  refine reducedIntegralTreeNative15 ?_ a ha
  intro b hb ib red dim ih
  by_cases zero : b.r = 0 ∨ b.d = 0
  · apply Tree.join b (.finite 0)
    · intro n occ
      have bound := empty_split b zero n occ
      cases bound with
      | finite le => exact .finite le
    · intro c hc
      simp [Machine.support] at hc
  have rd := not_or.mp zero
  have bd : topologicalKrullDim b.family.B ≤ b.d.pred := by
    unfold topologicalKrullDim at dim ⊢
    have hh := Order.krullDim_lt_coe_iff.mp dim
    unfold Order.krullDim
    exact iSup_le fun l => Nat.cast_le.mpr (Nat.le_pred_of_lt (hh l))
  have := hb.t
  have := hb.π
  have := hb.aff
  have := hb.compact
  have nb : IsLocallyNoetherian b.family.B := LocallyOfFiniteType.isLocallyNoetherian b.family.t
  have nx : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian b.family.π
  have ns : AlgebraicGeometry.IsNoetherian b.family.X := by constructor
  obtain ⟨ι,fi,U,Z,total⟩ := hb.total
  obtain ⟨κ,fk,V,W,base⟩ := hb.base
  obtain ⟨m,t,_⟩ := atlasLocalGeometrySeeded b bd hb.toLocal U Z V W total base (Nat.pred_lt rd.2)
    ih (Nat.pos_of_ne_zero rd.1) solvers citations ext (fun d m _ _ gi sm good integr ft hm valid seeds =>
      ((positiveBranchSpecialize d sm hm.ne' valid
        (model d m gi sm good integr ft seeds)).hit citations ref).descend ref)
  exact ⟨m,t⟩
#print axioms reducedSeededTreeNative21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


