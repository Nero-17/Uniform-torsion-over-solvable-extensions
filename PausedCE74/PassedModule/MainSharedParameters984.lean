import MainUniformCoordinates984
import AtlasCoeffEncode
import AtlasParamPull
import MainUnitTest984
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem mainSharedParameters984 {K S J : Type} [Field K] [Algebra K ℂ]
    [Field S] [Algebra ℂ S] [Fintype J] {c : ℕ} (z : Fin c → ℂ)
    (A : J → Subalgebra ℂ S) [∀ j, Algebra.FiniteType ℂ (A j)]
    (a : ∀ j, A j) (i : J) (hi : a i ≠ 0) :
    ∃ (n d : ℕ) (u : Fin d → ℂ) (x : ∀ j, Fin (n+1) → A j)
      (E : J → List (Formula K (Fin (n+1) ⊕ Fin (c+d)))),
      let y := Fin.append z u
      y ∘ Fin.castAdd d = z ∧
      (∀ j, Algebra.adjoin ℂ (Set.range (x j)) = ⊤) ∧
      (∀ j, relations (x j) ((E j).map (specializeGraphParameter y))) ∧
      (∀ j, x j 0 = a j) ∧
      Query.holds id (sectionPointQuery (E i) (.var (.inl 0))) y := by
  classical
  obtain ⟨n,x,P,full,rel,first,_,_⟩ := mainUniformCoordinates984 (K := K) z A a
  let I := Σ j : J, Fin (P j).length
  let p : I → Formula ℂ (Fin (n+1)) := fun k => (P k.1).get k.2
  obtain ⟨d,u,Q,hQ⟩ := encodeComplexFamily K (fun _ : I => n+1) p
  let y := Fin.append z u
  let E := fun j : J => List.ofFn (fun k : Fin (P j).length =>
    (Q ⟨j,k⟩).relabel (Sum.map id (Fin.natAdd c)))
  have right : y ∘ Fin.natAdd c = u := by funext j; simp [y]
  have left : y ∘ Fin.castAdd d = z := by funext j; simp [y]
  have back (j : J) : (E j).map (specializeGraphParameter y) = P j := by
    apply List.ext_getElem
    · simp [E]
    · intro k hk hk'
      simp only [E,List.getElem_map,List.getElem_ofFn,specializeGraphParameter_relabel,right]
      exact hQ ⟨j,⟨k,hk'⟩⟩
  have rel' (j : J) : relations (x j) ((E j).map (specializeGraphParameter y)) := by
    rw [back j]
    exact rel j
  refine ⟨n,d,u,x,E,left,full,rel',first,?_⟩
  have pt := sectionPointBack (Ω := ℂ) y (E i) (.var (.inl 0)) (x i) (full i)
    (rel' i) (a i) (first i).symm hi
  have same : algebraMap ℂ ℂ ∘ y = y := by funext k; simp
  rw [same] at pt
  exact pt

#print axioms mainSharedParameters984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
