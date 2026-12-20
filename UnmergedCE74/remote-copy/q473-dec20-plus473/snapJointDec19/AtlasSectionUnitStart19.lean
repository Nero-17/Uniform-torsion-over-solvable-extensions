import AtlasSectionUnitQuery19
import AtlasCoeffEncode
import AtlasParamPull
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query MvPolynomial
set_option maxHeartbeats 4500000
theorem section_unit_start19 {K : Type} [Field K] [Algebra K ℂ] {b c r : ℕ}
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (R : Fin r → Type) [∀ j, CommRing (R j)] [∀ j, Algebra ℂ (R j)] [∀ j, IsDomain (R j)]
    (x : ∀ j, Fin b → R j) (full : ∀ j, Algebra.adjoin ℂ (Set.range (x j)) = ⊤)
    (rel : ∀ j, relations (x j) ((E j).map (specializeGraphParameter z)))
    (a : ∀ j, R j) (nz : ∀ j, a j ≠ 0) :
    ∃ (d : ℕ) (v : Fin (c+d) → ℂ) (P : Fin r → Formula K (Fin b ⊕ Fin (c+d))),
      v ∘ Fin.castAdd d = z ∧
      (∀ j, chartExpression (x j) (specializeGraphParameter v (P j)) = a j) ∧
      Query.holds id (overlapConj 1 fun j => regularSectionQuery19
        ((E j).map (fun p => p.relabel (Sum.map id (Fin.castAdd d))))
        (P j) (.coeff 1) (.coeff 1)) v := by
  classical
  have express (j : Fin r) : ∃ p : Formula ℂ (Fin b), chartExpression (x j) p = a j := by
    have onto : Function.Surjective (aeval (R := ℂ) (x j)) := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
      exact full j
    obtain ⟨p,hp⟩ := onto (a j)
    obtain ⟨W,rfl⟩ := formula_surj p
    exact ⟨W,(expression_aeval (x j) W).symm.trans hp⟩
  choose p hp using express
  obtain ⟨d,w,F,hF⟩ := encodeComplexFamily K (fun _ : Fin r => b) p
  let v := Fin.append z w
  let P := fun j => (F j).relabel (Sum.map id (Fin.natAdd c))
  have left : v ∘ Fin.castAdd d = z := by funext j; simp [v]
  have right : v ∘ Fin.natAdd c = w := by funext j; simp [v]
  have hP (j : Fin r) : chartExpression (x j) (specializeGraphParameter v (P j)) = a j := by
    unfold P
    rw [specializeGraphParameter_relabel,right,hF]
    exact hp j
  refine ⟨d,v,P,left,hP,?_⟩
  rw [overlapConj_base]
  intro j
  let T := (E j).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
  have ht : relations (x j) (T.map (specializeGraphParameter v)) := by
    unfold T
    rw [specializeGraphParameter_relabel_list,left]
    exact rel j
  refine (regularSectionQuery19_iff (Ω := ℂ) v T (P j) (.coeff 1) (.coeff 1)
    (x j) (full j) ht).mpr ⟨?_,by rw [hP]; exact nz j⟩
  simp [specializeGraphParameter,chartExpression]
#print axioms section_unit_start19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
