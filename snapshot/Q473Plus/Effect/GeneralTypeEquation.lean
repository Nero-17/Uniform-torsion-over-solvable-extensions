import Q473Plus.Effect.SmoothAtlasEquation
import Q473Plus.Effect.ErasedPaddedChartEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype J] [Encodable J] {X : Scheme.{0}} [IsIntegral X] {l n m b : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))

/-- Specialization of the solver hypothesis to the identity modification,
the empty divisor and the same canonical line in both presentations. -/
def prescribedEmpty (D : X.Modules) (g : X ⟶ projective I) (solver : Input × ℤ →. Cut) : Prop :=
  IsProper π → Smooth π → IsIntegral X →
  IsClosedImmersion (prod.lift (𝟙 X ≫ π) g) →
  (∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ crossing (idealStalk ((⊤ : X.IdealSheafData).comap p) y)) →
  isLineModule D → bigLine π D → 0 < topologicalKrullDim X →
  (∀ p ∈ [(1 : MvPolynomial (Fin n) K)], ∃ d, p.IsHomogeneous d) →
  (∀ (F : Type) [Field F] (r : K →+* F) (x : X) (u : Fin n → F),
    (x ∈ (⊤ : X.IdealSheafData).support ↔
      ∀ p ∈ [(1 : MvPolynomial (Fin n) K)], p.eval₂ r u = 0)) →
  onEmptyPatch π D g solver

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 1400 in
def generalTypeEquation [DecidableEq J] [DecidableEq X.functionField] [Encodable K]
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
  intro j₀ H he mem pivot aux δ ratios unit overlap hn B coord L select piv cuts nz covers refineChart j r basisValues basisEq back inv E rel machine impl
  have line : isLineModule D := by
    intro x
    have hx : x ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U i,hi,⟨f i⟩⟩
  obtain ⟨big,auxiliary,normal,fraction,nc⟩ := smooth_inputs π D U f hp t
    (by simpa [chartFactor] using norm) refs cover j₀ dimension hd general h (fun q => (H q).1) pivot aff
  letI : ∀ k, IsIntegrallyClosed (A k) := normal
  letI : ∀ k, IsFractionRing (A k) X.functionField := fraction
  have project : IsClosedImmersion (prod.lift (𝟙 X ≫ π) g) := by rw [Category.id_comp]; infer_instance
  have positive : 0 < topologicalKrullDim X := by rw [dimension]; exact_mod_cast hd
  have contact := empty_cuts (X := X) n K
  have law : onEmptyPatch π D g solver := prescribed inferInstance inferInstance inferInstance project nc line big positive contact.1 contact.2
  exact smoothAtlasEquation π U aff Ω g idx sub t e d b₀ M table D f solver law ext cover hp norm
    j₀ H he mem pivot aux δ ratios unit overlap hn B coord select piv cuts nz covers refineChart
    auxiliary j r basisValues basisEq back inv E rel machine impl
end
end Q473Plus.Effect.Payload
