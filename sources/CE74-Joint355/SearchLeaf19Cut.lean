import SearchRootOccurs
import SearchRootReverse
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
open Q473Plus.Effect.FiniteProof
variable {K J : Type} [Field K] [Finite J] (E : Set (MvPolynomial J K)) (d : ℕ)
set_option maxHeartbeats 4500000

theorem coeff_occurs_cut (m : ℕ)
    (h : (coefficientFamily E d).occurs m) : (cutRanked E d).family.occurs m := by
  change (cutFamily E d).occurs m
  obtain ⟨b,hb,⟨v₀⟩⟩ := h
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
  let e : F.points b ↪ (cutFamily E d).points c := j.trans i
  exact ⟨c,hc,⟨v₀.trans e⟩⟩

theorem cut_occurs_iff (L : List (MvPolynomial J K)) (m : ℕ) :
    (cutRanked {p | p ∈ L} d).family.occurs m ↔
      Extend19.fibreOccurs (fun _ : Unit => K) (fun _ => rootEquations L d)
        (fun _ => [separableOpen K J d]) () m :=
  ⟨cutFibreOccurs L d m,fun h => coeff_occurs_cut _ d m (rootFibre_reverse L d m h)⟩

#print axioms cut_occurs_iff
end Q473Plus.Effect.Degree
