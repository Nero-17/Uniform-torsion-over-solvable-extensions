import Q473Plus.Effect.FieldPoints
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R : Type} [Field K] [NumberField K] [DecidableEq K]
  [CommRing R] [Algebra K R] (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] {n : ℕ}
  (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
include hbase in
theorem field_encodes (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Atlas.Formula K (Fin n))) (rel : relations x eqs) :
    (equations α gen eqs).1 = n ∧
    ∀ (F : Type) [Field F] [Algebra K F] (xs : List F),
      holds (equations α gen eqs) (algebraMap K F α) xs ↔
      ∃ y : Spec (CommRingCat.of F) ⟶ X,
        y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)) ∧
        ∃ h : y (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤, pointTuple j x y h = xs := by
  refine ⟨rfl,?_⟩
  intro F _ _ xs
  rw [encoded_patch α gen x full eqs rel]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,point_base π j hbase v,point_inside j v,point_tuple j x v⟩
  · rintro ⟨y,hy,h,rfl⟩
    obtain ⟨v,rfl⟩ := point_factor π j hbase y hy h
    exact ⟨v,(point_tuple j x v).symm⟩

include hbase in
theorem field_height {m : ℕ} {z : Fin m → R} (P : ChartSystem j z)
    (α : K) (x : Fin n → R) (r : Recipe)
    (realize : ∀ (F : Type) [Field F] [Algebra K F] (v : R →ₐ[K] F),
      let vs := recipeEval (algebraMap K F α) (List.ofFn fun a => v (x a)) r
      vs.Nonempty ∧ vs ⊆ fibreLists (L := F) (sheafFibre P.M (chartPoint j v) P.s).s) :
    ∀ (F : Type) [Field F] [Algebra K F] (y : Spec (CommRingCat.of F) ⟶ X),
      (y ≫ 𝟙 X) ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)) →
      ∀ h : (y ≫ 𝟙 X) (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤,
      let vs := recipeEval (algebraMap K F α) (pointTuple j x (y ≫ 𝟙 X) h) r
      vs.Nonempty ∧ vs ⊆ fibreLists (L := F) (sheafFibre P.M y P.s).s := by
  intro F _ _ y
  simp only [Category.comp_id]
  intro hy h
  obtain ⟨v,rfl⟩ := point_factor π j hbase y hy h
  rw [point_tuple]
  exact realize F v
end
end Q473Plus.Effect.Payload
