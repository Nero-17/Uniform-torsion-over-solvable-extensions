import Q473Plus.Effect.RatioVanishing
import Q473Plus.Effect.LiveExactSystem
import Q473Plus.Effect.ProjectiveData
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem live_equation [Encodable K] (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin l) → K),
      (∑ w, C w • ∏ a, (pivots g (d (w a)) : X.functionField)⁻¹ ≠ 0) ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∃ (i : live g) (h : ⊤ ≤ y ⁻¹ᵁ projectiveOpen g i),
        ∑ w, C w * ∏ a, scalarValue y (projectiveRatio g (d (w a)) i) h = 0 := by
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
  obtain ⟨H,B,cuts,mem,he,pivot,hn,coord,piv,nz,covers,⟨back,inv⟩,refineChart⟩ :=
    live_exact_system π g d r s charts hs t
  choose E rel using fun j => finite_relations (K := K) (fun i => (H i).1 / (H j).1)
  let j₀ : J := ne.some
  obtain ⟨m,C,nonzero,zero⟩ := generalTypeEquation π U aff (AlgebraicClosure K) g Sigma.fst
    (fun j => X.basicOpen_le _) t e d b₀ (fun i => Algebra.leftMulMatrix b₀ (b₀ i))
    (fun _ => rfl) D triv solver prescribed refs hd dimension general ext cover hp norm
    j₀ H he mem pivot f δ ratios unit overlap hn B coord (fun q k => ⟨d q,k⟩) piv cuts nz covers
    refineChart (back j₀).1 (back j₀).2 (fun i => (b₀ i : K)) (fun _ => rfl) back inv E rel machine impl
  refine ⟨m,C,?_,ratio_vanishing π U aff g Sigma.fst (fun j => X.basicOpen_le _) t d cover C H mem he zero⟩
  simpa only [he] using nonzero
end
end Q473Plus.Effect.Payload
