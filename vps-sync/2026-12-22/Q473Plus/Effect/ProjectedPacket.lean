import Q473Plus.Effect.PacketProjection
import Q473Plus.Effect.ProjectedQueryTest
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

open CategoryTheory.Limits
open Q473Plus.Effect.Atlas.Query
theorem projected_packet {Seed : Type}
    (checks : ∀ a : Subtype P, Option (ProjectionPacket P (ℕ × Seed)) → ∀ n, ProjectionChecks P a n)
    (a : Subtype P) [Smooth a.val.family.π]
    [IrreducibleSpace a.val.family.B]
    (n r d : ℕ) (hr : a.val.r = r+1) (hd : a.val.d = d+1)
    (dim : topologicalKrullDim a.val.family.B ≤ d)
    {L : Type} [Field L] (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}}
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (a.val.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.val.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.val.family.powers.p i ⁻¹' {b}) ≤ r)
    (U : ∀ i, Seed → Set ↥(a.val.family.powers.W i)) (s : Seed) (top : U n s =
      pullback.fst (a.val.family.powers.q n ≫ a.val.family.t) f '' (j '' (p ⁻¹' Zᶜ)))
    (view : ∀ b parts, (checks a (some ⟨n,(0,s),b,parts⟩) n).V =
      projectedSet (fun i => ⇑(a.val.family.powers.p i)) U n (0,s))
    (baseOK : ∀ ho hn, P (a.val.baseChild (projectedSet (fun i => ⇑(a.val.family.powers.p i)) U n (0,s))
      d hd dim ho hn).val)
    (fibOK : ∀ i bd ho proj hi hf, i < n →
      P (a.val.fibreChild (projectedSet (fun i => ⇑(a.val.family.powers.p i)) U n (0,s))
        r hr i (D i) bd ho proj hi hf).val) :
    ∃ (i : ProjectionPacket P (ℕ × Seed)) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  exact packet_projection P checks a n r d hr hd dim f j p t compat Z closed proper cover
    D bound irr fib nextCode
    (fun i v => imageSet (W := fun i => ↥(a.val.family.powers.W i)) (fun j => ⇑(a.val.family.powers.p j)) U v.1 i v.2)
    (nextCode_spec (W := fun i => ↥(a.val.family.powers.W i)) (fun j => ⇑(a.val.family.powers.p j)) U) (0,s) top view baseOK fibOK
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

