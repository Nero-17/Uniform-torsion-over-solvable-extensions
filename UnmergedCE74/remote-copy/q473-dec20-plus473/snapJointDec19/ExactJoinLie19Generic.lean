import ExactJoinLie19Chart
import ExactJoinLie19AtPrime
import ExactJoinLie19Formula
import ExactJoinLie19Search

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg Greenberg.RawOps MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]

noncomputable def chartTruth (F : Finset (MvPolynomial σ ℤ))
    (z : MvPolynomial σ ℤ) (w : MinorPacket (MvPolynomial σ ℤ) (List σ)) : Bool := by
  classical
  exact decide (decodedMinor minorValue F z w)

theorem chartTruth_iff (F : Finset (MvPolynomial σ ℤ)) (z : MvPolynomial σ ℤ)
    (w : MinorPacket (MvPolynomial σ ℤ) (List σ)) :
    chartTruth F z w = true ↔ decodedMinor minorValue F z w := by
  classical
  simp [chartTruth]

theorem checkMinor_iff (F : List (Formula ℤ σ)) (z : Formula ℤ σ)
    (w : MinorPacket (Formula ℤ σ) (List σ)) :
    (ops σ).checkMinor minorCode F z w = true ↔
      chartTruth (inputs (poly id) F) (poly id z) (readMinor (poly id) w) = true := by
  rw [chartTruth_iff]
  exact checkMinor_spec ops_models minorCode minorValue minorCode_spec F z w

def GenericMinor (F : Finset (MvPolynomial σ ℤ)) : Prop :=
  let I := (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).comap
    (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ))
  ∃ (G : List (MvPolynomial σ ℤ)) (cols : List σ), (∀ a ∈ G, a ∈ F) ∧
    minorValue G cols ∉ I ∧ ∀ a ∈ F, ∃ q : MvPolynomial σ ℤ, q ∉ I ∧
      q * a ∈ Ideal.span (G.toFinset : Set (MvPolynomial σ ℤ))

theorem generic_check (F : Finset (MvPolynomial σ ℤ))
    (hp : (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).IsPrime)
    (gen : GenericMinor F) :
    ∃ q d, algebraMap _ (MvPolynomial σ ℚ) q ∉
      rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F ∧ chartTruth F q d = true := by
  let f := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  let I := (rational f F).comap f
  letI : (rational f F).IsPrime := hp
  have hi : I.IsPrime := Ideal.IsPrime.comap f
  obtain ⟨G,cols,sub,hJ,hgen⟩ := gen
  obtain ⟨z,w,hz,hw⟩ := chart_of_local_generation I hi F minorValue G cols sub hJ hgen
  exact ⟨z,w,hz,(chartTruth_iff _ _ _).mpr hw⟩

def GenericMinors (σ : Type) [Fintype σ] [DecidableEq σ] : Prop :=
  ∀ F : Finset (MvPolynomial σ ℤ),
    (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).IsPrime →
    GenericMinor F

theorem minor_search (gen : GenericMinors σ) (base : List (Formula ℤ σ)) :
    ∃ u, (ops σ).verify ((ops σ).checkMinor minorCode) ((ops σ).nat 1) base u = true :=
  finite_lift_terminates ops_models checkMinor_iff
    (fun _ _ d _ => readMinor_onto ops_models d) base
    (fun F _ hp => generic_check F hp (gen F hp))

def treePrecision (gen : GenericMinors σ) (base : List (Formula ℤ σ)) : ℕ :=
  liftPrecision (ops σ) ((ops σ).checkMinor minorCode) base (minor_search gen base)

end Q473Plus.Lie.Grid

