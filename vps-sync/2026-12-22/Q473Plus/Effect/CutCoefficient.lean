import Q473Plus.Effect.DegreeFamilyBound
import Q473Plus.Effect.DegreeRanked
import Q473Plus.Effect.OpenPiece
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
variable {K J : Type} [Field K] (E : Set (MvPolynomial J K)) (d : ℕ)
noncomputable section
set_option maxHeartbeats 3000000
def goodOpen (K J : Type) [Field K] (d : ℕ) :
    (Spec (CommRingCat.of (MvPolynomial (Fin d ⊕ J × Fin d) K))).Opens :=
  PrimeSpectrum.basicOpen (separableOpen K J d)
def goodPiece : GeometricFamily K :=
  (coefficientFamily E d).openPiece (goodOpen K J d)

theorem goodPiece_closed : IsClosed (goodPiece E d).total := by
  let A := MvPolynomial (Fin d ⊕ J × Fin d) K
  let Z : Set A := {p | ∃ F ∈ E, ∃ i : Fin d, (universalResidue d F).coeff i.val = p}
  have eq : (goodPiece E d).total =
      (goodOpen K J d).ι ⁻¹' (PrimeSpectrum.zeroLocus Z) := by
    ext x
    constructor
    · intro hx p hp
      obtain ⟨F,hF,i,rfl⟩ := hp
      exact hx.2 F hF i
    · intro hx
      exact ⟨x.property,fun F hF i => hx ⟨F,hF,i,rfl⟩⟩
  rw [eq]
  exact (PrimeSpectrum.isClosed_zeroLocus Z).preimage (goodOpen K J d).ι.continuous

def cutFamily := (goodPiece E d).closedOverOpen isOpen_univ (goodPiece_closed E d)

theorem cut_bound {B : ℕ} (h : familyBound (cutFamily E d) B) :
    familyBound (coefficientFamily E d) B := by
  intro b hb
  let F := coefficientFamily E d
  let U : F.X.Opens := goodOpen K J d
  choose v hv using fun x : F.points b => lift_open_field_point U x.val x.property.2.1
  let j : F.points b ↪ (goodPiece E d).points b := {
    toFun := fun x => ⟨v x,by
      change v x ≫ U.ι ≫ F.π = b
      exact (Category.assoc (v x) U.ι F.π).symm.trans ((congrArg (· ≫ F.π) (hv x)).trans x.property.1),by
      change (v x ≫ U.ι) (IsLocalRing.closedPoint K) ∈ F.total
      rw [hv]; exact x.property.2⟩
    inj' := by
      intro x y e
      have eq : v x = v y := congrArg Subtype.val e
      exact Subtype.ext ((hv x).symm.trans (eq ▸ hv y : v x ≫ U.ι = y.val)) }
  obtain ⟨c,_,hc,⟨i⟩⟩ := (goodPiece E d).closedOverOpen_points isOpen_univ (goodPiece_closed E d) (b := b) hb
  obtain ⟨fin,bd⟩ := h c hc
  let e : F.points b ↪ (cutFamily E d).points c := j.trans i
  exact ⟨Finite.of_injective e e.injective,(Nat.card_le_card_of_injective e e.injective).trans bd⟩
#print axioms cut_bound

def openRanked [Finite J] : Ranked K where
  family := goodPiece E d
  r := (coefficientRanked E d).r
  d := (coefficientRanked E d).d
  base_dim := (coefficientRanked E d).base_dim
  fibre_dim := by
    intro b hb
    let F := coefficientFamily E d
    let U : F.X.Opens := goodOpen K J d
    let f : ↥(Subtype.val ⁻¹' (F.openPiece U).total : Set ↥((F.openPiece U).π ⁻¹' {b})) →
        ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {b})) :=
      fun x => ⟨⟨U.ι x.val.val,x.val.property⟩,x.property⟩
    have h : Topology.IsInducing f := by
      apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
      apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
      exact U.ι.isOpenEmbedding.isInducing.comp
        (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
    exact lt_of_le_of_lt h.topologicalKrullDim_le ((coefficientRanked E d).fibre_dim b hb)

def cutRanked [Finite J] : Ranked K :=
  (openRanked E d).actualChild isOpen_univ (goodPiece_closed E d)

theorem cut_degree_charts {I L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    [CharZero K] [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ) (b : I → ℕ → ℕ)
    (bound : ∀ i e, 1 ≤ e → e ≤ D → familyBound (cutRanked (eqs i) e).family (b i e))
    (hd : Module.finrank K L ≤ D)
    {Y : Type} (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) :=
  degree_family_charts eqs D b (fun i e he le => cut_bound _ _ (bound i e he le)) hd chart cover
#print axioms cut_degree_charts
end
end Q473Plus.Effect.Degree
