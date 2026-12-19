import Q473Plus.Effect.UniformLogMachine
import Q473Plus.Effect.InputEquation
import Q473Plus.Effect.ProperCut
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem canonical_exception [Encodable K] (e : Fin n ≃ I)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (canonical : fixedCanonical π D) (empty : emptyLogReference π)
    (machine : UniformLogMachine)
    (E : Fin n → List (Atlas.Formula K (Fin n)))
    (rel : letI := baseField π; ∀ i : live g, relations (K := K) (R := X.functionField)
      (by letI := baseField π; exact fun j => genericRatios g i (e j)) (E (e.symm i.val)))
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
          ∑ w, C w * ∏ a, v (w a) = 0) ∧
      ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
        ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  classical
  letI := baseField π
  obtain ⟨r,s,charts,cover,ne,hs,triv,hp,t,f,δ,ratios,unit,overlap,norm⟩ :=
    projective_data π g D line
  let J := Σ i, Fin (r i)
  let U := fun j : J => X.basicOpen (s j.1 j.2)
  letI : ∀ j, Nonempty (U j) := hs
  letI := Fintype.ofFinite (live g)
  letI : Encodable J := Fintype.toEncodable J
  have aff (j : J) : IsAffineOpen (U j) := (projective_affine g π j.1).basicOpen _
  let d := (Fintype.equivFin (live g)).symm
  obtain ⟨H,B,cuts,mem,he,pivot,hn,coord,piv,nz,covers,⟨back,inv⟩,refineChart⟩ :=
    live_exact_system π g d r s charts hs t
  let j₀ : J := ne.some
  obtain ⟨m,C,nonzero,zero⟩ := inputEquation π U aff (AlgebraicClosure K) g Sigma.fst
    (fun j => X.basicOpen_le _) t e d b₀ (fun i => Algebra.leftMulMatrix b₀ (b₀ i))
    (fun _ => rfl) D triv machine.solver (machine.canonical π g D canonical empty n) refs hd dimension general ext cover hp norm
    j₀ H he mem pivot f δ ratios unit overlap hn B coord (fun q k => ⟨d q,k⟩) piv cuts nz covers
    refineChart (back j₀).1 (back j₀).2 (fun i => (b₀ i : K)) (fun _ => rfl) back inv E (fun q => rel (d q)) machine.code machine.implements
  let i := (has_live g).some
  exact ⟨m,C,nonzero,zero,proper_cut π g e C i (nonzero i) zero⟩
end
end Q473Plus.Effect.Payload
