import Q473Plus.Effect.TableCanonical
import Q473Plus.Effect.RegularRestrict
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] [CharZero K]
  [Encodable K] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] [X.IsSeparated]
  (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (av : ∀ i, IsAffineOpen (U i))

include av in
theorem generate_canonical_table (cover : iSup U = ⊤)
    (L : X.Modules) (canonical : fixedCanonical π L) :
    letI := baseField π
    letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
    letI : ∀ i j, Algebra K Γ(X,U i ⊓ U j) := fun i j => (baseRing π (U i ⊓ U j)).toAlgebra
    letI : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
    letI : ∀ i j, IsScalarTower K Γ(X,U i ⊓ U j) X.functionField :=
      fun _ _ => affine_base_tower π
    letI : ∀ i j, IsFractionRing Γ(X,U i ⊓ U j) X.functionField :=
      fun i j => functionField_isFractionRing_of_isAffineOpen X _ ((av i).inf (av j))
    letI := genericFinite π
    ∀ (A : J → CrossChart K X.functionField
        (finrank X.functionField (KaehlerDifferential K X.functionField)))
      (reg : ∀ i, (A i).regularFrame Γ(X,U i))
      (R : J → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      [∀ i, Algebra K (R i)] [∀ i, Algebra (R i) X.functionField]
      [∀ i, IsScalarTower K (R i) X.functionField] [∀ i, IsFractionRing (R i) X.functionField]
      (x : ∀ i, Fin (A i).n → R i) (full : ∀ i, Algebra.adjoin K (Set.range (x i)) = ⊤)
      (hx : ∀ i, (A i).x = algebraMap (R i) X.functionField ∘ x i)
      (n : J → J → ℕ) (z : ∀ i j, Fin (n i j) → Γ(X,U i ⊓ U j))
      (gen : ∀ i j, Algebra.adjoin K (Set.range (z i j)) = ⊤),
      ∃ a : Transitions U, fixedCanonical π a.line ∧
        ∀ i j, a.val i j = chartExpression (z i j)
          (overlapTable rfl A R x full hx (fun i j => Γ(X,U i ⊓ U j)) n z gen
            (fun i j => ⟨(A i).regular_restrict (reg i)
              (affine_etale_restriction π (av i) ((av i).inf (av j)) inf_le_left),
              (A j).regular_restrict (reg j)
              (affine_etale_restriction π (av j) ((av i).inf (av j)) inf_le_right)⟩) i j).val := by
  let _ := baseField π
  let _ : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  let _ : ∀ i j, Algebra K Γ(X,U i ⊓ U j) := fun i j => (baseRing π (U i ⊓ U j)).toAlgebra
  have : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
  have : ∀ i j, IsScalarTower K Γ(X,U i ⊓ U j) X.functionField :=
    fun _ _ => affine_base_tower π
  have : ∀ i j, IsFractionRing Γ(X,U i ⊓ U j) X.functionField :=
    fun i j => functionField_isFractionRing_of_isAffineOpen X _ ((av i).inf (av j))
  let _ := genericFinite π
  intro A reg R _ _ _ _ _ _ x full hx n z gen
  exact table_canonical π U av cover L canonical A reg n z
    (overlapTable rfl A R x full hx (fun i j => Γ(X,U i ⊓ U j)) n z gen
      (fun i j => ⟨(A i).regular_restrict (reg i)
        (affine_etale_restriction π (av i) ((av i).inf (av j)) inf_le_left),
        (A j).regular_restrict (reg j)
        (affine_etale_restriction π (av j) ((av i).inf (av j)) inf_le_right)⟩))
end Q473Plus.Effect.Payload
