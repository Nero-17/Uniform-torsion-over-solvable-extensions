import Q473Plus.Effect.FieldContact
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R I : Type} [Field K] [CommRing R] [Algebra K R]
  (π : X ⟶ Spec (CommRingCat.of K)) (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] {n m : ℕ}

def generatorLaw {a : ℕ} {z : Fin a → R} (P : ChartSystem j z)
    (α : K) (x : Fin n → R) (r : Recipe) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] (y : Spec (CommRingCat.of F) ⟶ X),
    (y ≫ 𝟙 X) ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)) →
    ∀ h : (y ≫ 𝟙 X) (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤,
    let vs := recipeEval (algebraMap K F α) (pointTuple j x (y ≫ 𝟙 X) h) r
    vs.Nonempty ∧ vs ⊆ fibreLists (L := F) (sheafFibre P.M y P.s).s

def contactLaw (g : X ⟶ projective I) (e : Fin m ≃ I) (α : K) (x : Fin n → R)
    (p : ContactCode) : Prop :=
  p.2.1 = true ∧ ∃ r B, p.2.2 = [(r,B)] ∧
    (∀ (F : Type) [Field F] (y : Spec (CommRingCat.of F) ⟶ X),
      ∀ h : y (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤,
      let vs := recipeEval ((Spec.preimage (y ≫ π)).hom α) (pointTuple j x y h) r
      vs.Nonempty ∧ ∀ ys ∈ vs, ∃ w : Fin m → F,
        hasCoordinates (y ≫ g) (w ∘ e.symm) ∧ List.ofFn w = ys) ∧
    B.map (polynomialValue α m) = [1]

variable {S J : Type} [Field S] [Algebra K S] [NumberField K] [DecidableEq K]
    [Fintype J] [Encodable J] (A : J → Subalgebra K S) {l b c : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (i : J) (ι : Spec (CommRingCat.of (A i)) ⟶ X) [IsOpenImmersion ι]

theorem pair_law (hbase : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (A i))))
    (α : K) (x : Fin n → A i) (p : HeightCode)
    (hp : realizesPair A H T α b c i x p)
    (P : ChartSystem ι (posCoords A H i b c)) (Q : ChartSystem ι (negCoords A H T i c)) :
    generatorLaw π ι P α x p.1 ∧ generatorLaw π ι Q α x p.2 := by
  constructor
  · apply field_height π ι hbase
    intro F _ _ v
    refine ⟨?_,(sheaf_recipe A H T i ι α x p hp P Q v).1⟩
    rw [(hp F v).1]
    exact Set.singleton_nonempty _
  · apply field_height π ι hbase
    intro F _ _ v
    refine ⟨?_,(sheaf_recipe A H T i ι α x p hp P Q v).2⟩
    rw [(hp F v).2]
    exact Set.singleton_nonempty _
end
end Q473Plus.Effect.Payload
