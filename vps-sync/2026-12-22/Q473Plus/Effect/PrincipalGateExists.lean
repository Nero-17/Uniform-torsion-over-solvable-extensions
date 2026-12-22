import Q473Plus.Effect.PrincipalGate
import Q473Plus.Effect.FormulaSeed
import Q473Plus.Effect.GateRequestExists
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Cardinal Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [Algebra K L] [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m d l q z : ℕ} (C : SeedAtlas a n)

set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2500000
theorem principalGate_exists {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
  (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
  (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
  (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
  (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
  (enumS : ℕ → S) (enumA : ∀ j, ℕ → A j) (h t : J → Sˣ)
  (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin L (Set.range (gens j)) = ⊤)
    (j₀ : J)
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (aux : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (aux j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin L (insert (((aux j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra L S)
    (coord : ∀ q, B q = Algebra.adjoin L (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin L (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0)
 (hsurj : Function.Surjective enumS) (hg : ∀ j, Function.Surjective (enumA j))
    (large : ℵ₀ < #Ω) (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))

    (source : relations x eqs)
    [∀ b : C.R ⊗[K] L, IsReduced (Localization.Away b)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (hbase : f = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) f)]
    {Y T : Scheme.{0}} [Nonempty Y] [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (τ : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ τ = j ≫ pullback.snd _ f)
    (k : Spec (CommRingCat.of (A i)) ⟶ T) [IsOpenImmersion k]
    (baseT : k ≫ τ = Spec.map (CommRingCat.ofHom (algebraMap L (A i)))) :
    ∃ P code b, principalGate C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P
      (chartExpression (tensorGenerators (K:=K) C.x y) P) rfl code = some b := by
  classical
  obtain ⟨P,σ,_,dom,_⟩ := formula_seed_dominant C base f hbase y hy j p τ compat k baseT
  let b := chartExpression (tensorGenerators (K:=K) C.x y) P
  letI := awayRightAlgebra b
  have facts := dual_principal C.x y C.full hy C.E F C.rel hF P b rfl
  refine ⟨P,?_⟩
  rw [principalGate_eq]
  exact gateRequest_exists A enumS enumA h t H solve eqs _ _ _ gens generates j₀ mem pivot
    aux δ ratios unit overlap hn B coord idx piv cuts nz covers refineChart big hsurj hg large correct
    i k x span source facts.2.2.1 facts.2.2.2.1 σ
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
