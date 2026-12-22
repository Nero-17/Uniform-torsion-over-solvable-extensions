import Q473Plus.Effect.OpenChart
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
variable {X : Scheme.{0}} {K R : Type} [Field K] [NumberField K] [DecidableEq K]
  [CommRing R] [Algebra K R] {n : ℕ}
  (π : X ⟶ Spec (CommRingCat.of K)) (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤) (x : Fin n → R)
  (eqs : List (Formula K (Fin n)))

noncomputable def exceptionSet (p : Poly) : Set X :=
  (patchOpen j (evaluateRing α (List.ofFn x) p))ᶜ

theorem exception_closed (p : Poly) : IsClosed (exceptionSet j α x p) :=
  (patch_open j _).isClosed_compl

theorem exception_coordinates (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (full : Algebra.adjoin K (Set.range x) = ⊤) (rel : relations x eqs) (p : Poly)
    (L : Type) [Field L] [Algebra K L] (z : Spec (CommRingCat.of L) ⟶ X)
    (hz : z ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (he : z (IsLocalRing.closedPoint L) ∉ exceptionSet j α x p) :
    ∃ xs, holds (equations α gen eqs) (algebraMap K L α) xs ∧
      eval (algebraMap K L α) xs p ≠ 0 := by
  obtain ⟨v,_,hv⟩ := patch_factor π j hbase z hz _ (Set.notMem_compl_iff.mp he)
  refine ⟨List.ofFn (fun i => v (x i)),(encoded_patch α gen x full eqs rel _).mpr
    ⟨v,rfl⟩,?_⟩
  rw [evaluateRing_map,List.map_ofFn] at hv
  exact hv

theorem rational_patch (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (v : R →ₐ[K] K) :
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j) ≫ π = 𝟙 _ := by
  rw [Category.assoc,hbase,← Spec.map_comp]
  have e : CommRingCat.ofHom (algebraMap K R) ≫ CommRingCat.ofHom v.toRingHom =
      𝟙 (CommRingCat.of K) := by
    ext a
    exact v.commutes a
  rw [e,Spec.map_id]

theorem outside_patch (v : R →ₐ[K] K) (p : Poly)
    (hn : eval α (List.ofFn fun i => v (x i)) p ≠ 0) :
    (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j) (IsLocalRing.closedPoint K) ∉
      exceptionSet j α x p := by
  apply Set.notMem_compl_iff.mpr
  apply (patch_value_iff j v _).mpr
  rw [evaluateRing_map,List.map_ofFn]
  exact hn
end Q473Plus.Effect.Payload
