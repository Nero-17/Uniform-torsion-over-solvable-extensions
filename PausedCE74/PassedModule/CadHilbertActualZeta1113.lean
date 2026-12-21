import CadHilbertAffineResidue1113

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open MvPolynomial

noncomputable def levelField1113 {L : Type} [Field L] [NumberField L] (ζ : L) :
    IntermediateField ℚ L := evaluationResidue1113 (aeval (R := ℚ) (fun _ : Unit => ζ))

noncomputable def levelRoot1113 {L : Type} [Field L] [NumberField L] (ζ : L) :
    levelField1113 ζ :=
  evaluationToResidue1113 (aeval (R := ℚ) (fun _ : Unit => ζ)) (X ())

theorem levelRoot_onto1113 {L : Type} [Field L] [NumberField L] (ζ : L) :
    Function.Surjective (aeval (R := ℚ) (fun _ : Unit => levelRoot1113 ζ)) := by
  have eq : aeval (R := ℚ) (fun _ : Unit => levelRoot1113 ζ) =
      evaluationToResidue1113 (aeval (R := ℚ) (fun _ : Unit => ζ)) := by
    apply MvPolynomial.algHom_ext
    intro t
    cases t
    rw [aeval_X]
    rfl
  rw [eq]
  exact evaluation_surjective1113 _

set_option maxHeartbeats 2400000 in
theorem hilbert_actual_zeta1113 {g d N : ℕ} (i : Member g d)
    {L : Type} [Field L] [NumberField L] (ζ : L) (prim : IsPrimitiveRoot ζ N)
    {A : Type} [CommRing A] [Algebra ℚ A] [Algebra ↥(levelField1113 ζ) A]
    [IsScalarTower ℚ ↥(levelField1113 ζ) A]
    {ι : Type} (π : MvPolynomial ι ↥(levelField1113 ζ) →ₐ[↥(levelField1113 ζ)] A)
    (onto : Function.Surjective π) (v : A →ₐ[ℚ] i.K) :
    evaluationResidue1113 v =
      IntermediateField.adjoin ℚ (Set.range (fun t : Option ι =>
        v (t.elim (algebraMap (levelField1113 ζ) A (levelRoot1113 ζ)) (fun j => π (X j))))) ∧
    ∃ j : ↥(levelField1113 ζ) →ₐ[ℚ] evaluationResidue1113 v,
      Function.Injective j ∧ (∀ a, (j a : i.K) = v (algebraMap (levelField1113 ζ) A a)) ∧
      Module.finrank ℚ (levelField1113 ζ) ≤ Module.finrank ℚ (evaluationResidue1113 v) ∧
      Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
      Module.finrank (evaluationResidue1113 v) i.K ≤ d := by
  have val : (levelRoot1113 ζ : L) = ζ := by
    change aeval (R := ℚ) (fun _ : Unit => ζ) (X ()) = ζ
    simp
  have hp : IsPrimitiveRoot (levelRoot1113 ζ) N := by
    constructor
    · apply (levelField1113 ζ).val.injective
      rw [map_pow, map_one]
      change (levelRoot1113 ζ : L) ^ N = 1
      rw [val]
      exact prim.pow_eq_one
    · intro m hm
      apply prim.dvd_of_pow_eq_one m
      have h := congrArg (levelField1113 ζ).val hm
      rw [map_pow, map_one] at h
      change (levelRoot1113 ζ : L) ^ m = 1 at h
      rwa [val] at h
  exact hilbert_affine_residue1113 i (levelRoot1113 ζ) hp (levelRoot_onto1113 ζ) π onto v

end Q473Plus.Cad
