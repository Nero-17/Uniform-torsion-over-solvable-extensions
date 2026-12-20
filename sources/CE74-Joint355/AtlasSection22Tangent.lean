import AtlasSection22Transition
import AtlasSection21Matrix
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4200
variable {K L Ω R F : Type} [Field K] [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] [Field F] [Algebra L F] [Algebra R F]
    [IsScalarTower L R F] {p c m r : ℕ}

def transitionNumerator22 (V : Fin p → Formula K (Fin p ⊕ Fin c))
    (P Q : Formula K (Fin p ⊕ Fin c)) : Formula K (Fin p ⊕ Fin c) :=
  .sub (.mul (tangentFormula19 V P) Q) (.mul P (tangentFormula19 V Q))

theorem section_frame_dual22 (z : Fin c → L)
    (E : List (Formula K (Fin p ⊕ Fin c))) (f : Fin m → Fin p)
    (V : Fin m → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin p → Fin E.length → Formula K (Fin p ⊕ Fin c))
    (W : Fin p → Fin m → Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (pass : Query.holds id (frameTest19 E f V B W) (algebraMap L Ω ∘ z)) :
    ∃ δ : Fin m → Derivation L R R,
      (∀ i j, δ i (x (f j)) = if j=i then 1 else 0) ∧
      ∀ i j, chartExpression x (specializeGraphParameter z (V i j)) = δ i (x j) := by
  rw [frameTest19,Query.holds] at pass
  have good := pass.1
  rw [differentialTest19,Query.holds,overlapConj_base,dualTest19_iff z E f V x full rel] at good
  have each (i : Fin m) : ∃ δ : Derivation L R R, ∀ j,
      δ (x j) = chartExpression x (specializeGraphParameter z (V i j)) := by
    obtain ⟨φ,hφ⟩ := tangentTest19_lift z E (V i) x full rel (good.2 i)
    exact lift_derivation19 x _ full φ hφ
  choose δ hδ using each
  exact ⟨δ,fun i j => (hδ i (f j)).trans (good.1 i j),fun i j => (hδ i j).symm⟩

theorem section_tangent22 (z : Fin c → L)
    (E : List (Formula K (Fin p ⊕ Fin c))) (f : Fin m → Fin p)
    (V : Fin m → Fin p → Formula K (Fin p ⊕ Fin c))
    (B : Fin p → Fin E.length → Formula K (Fin p ⊕ Fin c))
    (W : Fin p → Fin m → Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (pass : Query.holds id (frameTest19 E f V B W) (algebraMap L Ω ∘ z))
    (y : Fin r → Fin m → F) (P Q : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (hn : ∀ j l, algebraMap R F (chartExpression x (specializeGraphParameter z (Q j l))) ≠ 0)
    (eq : ∀ j l, y j l * algebraMap R F (chartExpression x (specializeGraphParameter z (Q j l))) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (P j l)))) :
    let ev := fun q => chartExpression x (specializeGraphParameter (K:=K) z q)
    ∀ j l, D L F (y j l) = ∑ k,
      (algebraMap R F (ev (transitionNumerator22 (V k) (P j l) (Q j l))) /
        (algebraMap R F (ev (Q j l))) ^ 2) • D L F (algebraMap R F (x (f k))) := by
  intro ev j l
  obtain ⟨base,hb⟩ := frameTest19_realize z E f V B W x full rel pass
  obtain ⟨δ,dual,val⟩ := section_frame_dual22 z E f V B W x full rel pass
  refine (section_transition22 (x ∘ f) base hb δ dual y (fun a b => ev (P a b))
    (fun a b => ev (Q a b)) hn eq j l).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  have num : ev (transitionNumerator22 (V k) (P j l) (Q j l)) =
      δ k (ev (P j l)) * ev (Q j l) - ev (P j l) * δ k (ev (Q j l)) := by
    simp only [ev,transitionNumerator22,specializeGraphParameter,chartExpression,
      tangentFormula19_derivation21 z x (V k) (δ k) (val k)]
  rw [num]
  rfl
#print axioms section_frame_dual22
#print axioms section_tangent22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
