import SearchBoundAtlasSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω]
    {a₀ : Ranked K} {n m z : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : z = Module.finrank ℚ L)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : (NumberField.discr L).natAbs ≤ traceDiscriminant M)
    (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (canon : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
      [Smooth π] [IsProper π], ∃ D, fixedCanonical π D)
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    (applySolver : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L))
      [Smooth π] [IsProper π] {q : ℕ} (g : X ⟶ projective (Fin q))
      [IsClosedImmersion (prod.lift π g)], ∀ D, fixedCanonical π D → prescribedEmpty (n := q) π D g solver)

def atlasTrialAccept23 (q index code dim v : ℕ) : Bool :=
  match atlasDecode (n:=q) α index with
  | none => false
  | some P =>
    if h : equationAtlasCheck solve P code = true then
      if t : dimensionAtlasCheck solve ref correct P code h dim = true then
        (scanCheckedAtlasDisc C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver P code dim h t v).isSome
      else false
    else false

theorem atlasTrialDisc_isSome23 (q index code dim v : ℕ) :
    (atlasTrialDisc C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver q index code dim v).isSome =
      atlasTrialAccept23 C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver q index code dim v := by
  unfold atlasTrialDisc atlasTrialAccept23
  cases atlasDecode (n:=q) α index with
  | none => rfl
  | some P =>
    by_cases h : equationAtlasCheck solve P code = true
    · by_cases t : dimensionAtlasCheck solve ref correct P code h dim = true
      · simp only [dite_eq_left h, dite_eq_left t]
      · simp only [dite_eq_left h, dite_eq_right t, Option.isSome_none]
    · simp only [dite_eq_right h, Option.isSome_none]

theorem atlasSearchDisc_isSome23 (k : ℕ) :
    (atlasSearchDisc C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver k).isSome =
      match Encodable.decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) k with
      | none => false
      | some x => atlasTrialAccept23 C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver
          x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold atlasSearchDisc
  cases Encodable.decode (α := ℕ × ℕ × ℕ × ℕ × ℕ) k with
  | none => rfl
  | some x =>
    exact atlasTrialDisc_isSome23 C base w hw F hF basis M table α field hf solver ext solve large correct ref refs canon empty applySolver x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

#print axioms atlasTrialDisc_isSome23
#print axioms atlasSearchDisc_isSome23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
