import AtlasSectionGeneric19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

theorem sectionGenericVanish19 {L R T : Type} [Field L] [CommRing R] [Field T]
    [Algebra L R] [Algebra L T] {n : ℕ}
    (ps : List (Formula L (Fin n))) (x : Fin n → R) (ι : R →ₐ[L] T)
    (y : Fin n → T) (coord : ∀ v, y v = ι (x v))
    (rel : ∀ u ∈ ps, chartExpression x u = 0) :
    Query.holds id (vanishes ps) y := by
  have aux (qs : List (Formula L (Fin n))) :
      Query.holds id (vanishes qs) y ↔ ∀ u ∈ qs, chartExpression y u = 0 := by
    clear coord rel
    induction qs <;> simp_all [vanishes, Query.holds, Test.holds, Formula.poly, expression_aeval]
  have ev (u : Formula L (Fin n)) : chartExpression y u = ι (chartExpression x u) := by
    induction u <;> simp_all only [chartExpression, map_add, map_mul, map_sub, AlgHom.commutes]
  apply (aux ps).mpr
  intro u hu
  rw [ev, rel u hu, map_zero]

theorem sectionGenericCharts19 {K L T : Type} [Field K] [Field L] [Field T]
    [Algebra K L] [Algebra L T] {c n r : ℕ}
    (z : Fin c → L) (F : Fin r → List (Formula K (Fin n ⊕ Fin c)))
    (l s p q : Fin r → Fin n) (a : Fin r → T) (i : Fin r) (factor : Fin r → T)
    (R : Fin r → Type) [∀ j, CommRing (R j)] [∀ j, Algebra L (R j)]
    (x : ∀ j, Fin n → R j) (ι : ∀ j, R j →ₐ[L] T)
    (rel : ∀ j, ∀ u ∈ (F j).map (specializeGraphParameter z), chartExpression (x j) u = 0)
    (coord : ∀ j, ι j (x j (l j)) = a j ∧ ι j (x j (s j)) = a i ∧
      ι j (x j (p j)) = factor i ∧ ι j (x j (q j)) = factor j) :
    ∀ j, ∃ y : Fin n → T, Query.holds id (vanishes ((F j).map (specializeGraphParameter z))) y ∧
      y (l j) = a j ∧ y (s j) = a i ∧ y (p j) = factor i ∧ y (q j) = factor j := by
  intro j
  exact ⟨ι j ∘ x j, sectionGenericVanish19 _ (x j) (ι j) _ (fun _ => rfl) (rel j), coord j⟩

#print axioms sectionGenericCharts19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
