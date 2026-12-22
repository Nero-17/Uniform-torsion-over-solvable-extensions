import Q473Plus.Effect.HomogeneousEquation
import Q473Plus.Effect.GeneralTypeEquation
import Q473Plus.Effect.LiveRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 1400 in
def inputEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀
    (j₀ : J)
    (H : Fin l → X.functionField × (∀ j, A j))
    (he : ∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹)
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹)
    (aux : J → X.functionFieldˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (aux j : X.functionField) * (h q : X.functionField)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : X.functionField) / (t q : X.functionField) ∈
      Algebra.adjoin K (insert (((aux j : X.functionField) * (h q : X.functionField)^(δ j))⁻¹) (A q : Set X.functionField)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K X.functionField)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {L : Fin l → Type} (select : ∀ q, L q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (select q j)) : X.functionField)⁻¹)
    (cuts : ∀ q, L q → B q) (nz : ∀ q j, (cuts q j : X.functionField) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (select q j) =
      Algebra.adjoin K (insert (cuts q j : X.functionField)⁻¹ (B q : Set X.functionField)))
    (j : Fin l)
    (r : L j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (back : J → Σ q, L q) (inv : ∀ k, select (back k).1 (back k).2 = k)
    (E : Fin n → List (Atlas.Formula K (Fin n)))
    (rel : ∀ q, relations (fun i => genericRatios g (d q) (e i)) (E (e.symm (d q).val)))
    (machine : Nat.Partrec.Code) (_ : Implements machine solver),
    Σ m : ℕ, {C : (Fin m → Fin n) → K //
      (∀ i : live g, ∑ w, C w • ∏ a, genericRatios g i (e (w a)) ≠ 0) ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
          ∑ w, C w * ∏ a, v (w a) = 0} := by
  letI := baseField π
  dsimp only
  intro j₀ H he mem pivot aux δ ratios unit overlap hn B coord L select piv cuts nz covers refineChart j r basisValues basisEq back inv E rel machine impl
  let eqs := fun q => (E (e.symm (d q).val)).map (dropVars (liveLookup e (fun k => (d k).val)))
  have law (q) : relations (fun i => (H i).1 / (H q).1) (eqs q) := by
    simp only [he]
    exact live_relations g e d q _ (rel q)
  obtain ⟨m,C,nz,zero⟩ := generalTypeEquation π U aff Ω g idx sub t e d b₀ M table D f solver prescribed refs hd
    dimension general ext cover hp norm j₀ H he mem pivot aux δ ratios unit overlap hn B coord select
    piv cuts nz covers refineChart j r basisValues basisEq back inv eqs law machine impl
  refine ⟨m,liftWords e d C,fullLift e d C π ?_ ?_⟩
  · simpa only [he] using nz
  · exact ratio_vanishing π U aff g idx sub t d cover C H mem he zero
end
end Q473Plus.Effect.Payload
