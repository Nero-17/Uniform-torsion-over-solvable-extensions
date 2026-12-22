import Q473Plus.Effect.SmoothAtlasEquation
import Q473Plus.Effect.ScaledPadded
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 1400 in
def normalizedSmoothAtlasEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (e : Fin n ≃ I) (d : Fin l ≃ live g)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (solver : Input × ℤ →. Cut) (applySolver : onEmptyPatch π D g solver)
    (ext : NormalizedExtension) (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let h := fun k => pivots g (idx k)
    ∀ [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) X.functionField]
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
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    (r : L j)
    (basisValues : Fin q → K) (basisEq : ∀ i, basisValues i = (b₀ i : K))
    (back : J → Σ q, L q) (inv : ∀ k, select (back k).1 (back k).2 = k)
    (E : Fin l → List (Atlas.Formula K (Fin l)))
    (rel : ∀ q, relations (fun i => (H i).1 / (H q).1) (E q))
    (machine : Nat.Partrec.Code) (_ : Implements machine solver),
    Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0} := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let h := fun k => pivots g (idx k)
  dsimp only
  intro normal fraction j₀ H he mem pivot aux δ ratios unit overlap hn B coord L select piv cuts nz covers refineChart big j r basisValues basisEq back inv E rel machine impl
  refine normalizedPaddedChartEquation Ω b₀ M table A h t j₀ H mem pivot aux δ ratios unit overlap hn
    B coord select piv cuts nz covers refineChart big j r basisValues basisEq back inv E rel
    (liveLookup e (fun q => (d q).val)) solver machine impl ?_
  rintro gens full eqs eqrel α field hf b c T ht units p pair same ⟨emb,coords,code⟩ N
  exact atlas_return π U aff g idx sub t (select j r) e d α c D f solver applySolver ext cover hp norm
    H T mem he ht units _ p emb pair coords same code field hf eqs eqrel (full _) N
end
end Q473Plus.Effect.Payload

