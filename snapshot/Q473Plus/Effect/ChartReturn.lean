import Q473Plus.Effect.PatchException
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
variable {X : Scheme.{0}} {K R : Type} [Field K] [NumberField K] [DecidableEq K]
  [CommRing R] [Algebra K R] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K)) (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) (x : Fin n → R)
  (eqs : List (Formula K (Fin n)))

noncomputable def chartPoint {L : Type} [Field L] [Algebra K L] (v : R →ₐ[K] L) :=
  Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j

theorem chart_base (v : R →ₐ[K] K) (L : Type) [Field L] [Algebra K L] :
    Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ chartPoint j v =
    chartPoint j ((Algebra.ofId K L).comp v) := by
  rw [chartPoint,← Category.assoc,← Spec.map_comp]
  rfl

theorem chart_return (ext : NormalizedExtension)
    (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (full : Algebra.adjoin K (Set.range x) = ⊤) (rel : relations x eqs)
    (p : Packet) (N : ℤ) (out : Cut) (proper : exceptionSet j α x out.2 ≠ Set.univ)
    (P Q : (Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X) → Fibre (AlgebraicClosure K))
    (realize : ∀ v : R →ₐ[K] AlgebraicClosure K,
      let xs := List.ofFn fun i => v (x i)
      let β := algebraMap K (AlgebraicClosure K) α
      recipeEval β xs p.1.1 ⊆ fibreLists (L := AlgebraicClosure K) (P (chartPoint j v)).s ∧
      recipeEval β xs p.1.2 ⊆ fibreLists (L := AlgebraicClosure K) (Q (chartPoint j v)).s)
    (valid : ∀ z : Spec (CommRingCat.of K) ⟶ X, z ≫ π = 𝟙 _ →
      let y := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ exceptionSet j α x out.2 →
      Module.finrank K K ≤ 1 →
      ∀ t : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X, t ≫ 𝟙 X = y →
      (P t).height - (Q t).height ≤ Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
        ((1/2 : ℚ) : ℝ) * ((P t).height - (Q t).height) + N) :
    returnLaw α (equations α gen eqs) p N out := by
  refine geometric_return π ext α _ p N out _ proper
    (exception_coordinates π j α gen x eqs hbase full rel out.2) P Q ?_ valid
  intro xs hx hn
  obtain ⟨v,rfl⟩ := (encoded_patch α gen x full eqs rel (L := K) xs).mp hx
  refine ⟨chartPoint j v,rational_patch π j hbase v,outside_patch j α x v _ hn,?_⟩
  dsimp only
  rw [chart_base,List.map_ofFn]
  exact realize ((Algebra.ofId K (AlgebraicClosure K)).comp v)
end Q473Plus.Effect.Payload
