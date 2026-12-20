import MetricFieldTower
import HilbertClassifiedCount
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}
  (X : AbelianVariety K) (N : ℕ) (F : FineHilbertRepresentation q) (W : Type)
def MetricFixedClassification : Prop :=
  ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
    L.fixingSubgroup = (metricLevelStabilizer X N :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) →
    ∃ alg : Algebra k ↥L, letI : Algebra k ↥L := alg
    Nonempty (W ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k ↥L))))

theorem metric_fixed_class_count [NeZero N] {d r C : ℕ}
    (e : ↥(division X.Points N) ≃ (Fin r → ZMod N)) (small : Module.finrank ℚ K ≤ d)
    (cont : ∀ x : ↥(division X.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
    (classify : MetricFixedClassification X N F W)
    (bound : ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ d*((N^r)^(N^r)) →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ C) :
    Finite W ∧ Nat.card W ≤ C := by
  letI : Finite ↥(division X.Points N) := Finite.of_injective e e.injective
  obtain ⟨L,fin,eq,tower⟩ := metric_field_tower X N r d e small cont
  obtain ⟨alg,⟨classes⟩⟩ := classify L fin eq
  letI : Algebra k ↥L := alg
  obtain ⟨finiteK,hL⟩ := tower k
  letI : FiniteDimensional k ↥L := finiteK
  exact bound ↥L hL W classes
end Q473Plus.Effect.RankTables
