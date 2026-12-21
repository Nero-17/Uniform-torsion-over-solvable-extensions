import MainSharedParameters984
import AtlasSectionRings19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem mainOverlapParameters984 {K S J : Type} [Field K] [Algebra K ℂ]
    [Field S] [Algebra ℂ S] [Fintype J] {c : ℕ} (z : Fin c → ℂ)
    (C : J → Subalgebra ℂ S) [∀ j, Algebra.FiniteType ℂ (C j)]
    (a b : ∀ j, C j) (u : ∀ j, (C j)ˣ) (eq : ∀ j, a j = b j * (u j : C j)) :
    ∃ (m d : ℕ) (v : Fin d → ℂ) (x : ∀ j, Fin m → C j)
      (E : J → List (Formula K (Fin m ⊕ Fin (c+d)))) (l s i k : Fin m),
      let y := Fin.append z v
      y ∘ Fin.castAdd d = z ∧
      (∀ j, Algebra.adjoin ℂ (Set.range (x j)) = ⊤) ∧
      (∀ j, relations (x j) ((E j).map (specializeGraphParameter y))) ∧
      (∀ j, x j l = a j ∧ x j s = b j ∧ x j i = 1 ∧ x j k = (u j : C j)) ∧
      ∀ j, Query.holds id (sectionGlueParam (E j) l s i k) y := by
  classical
  obtain ⟨n,w,_,gen,_,_,_,_⟩ := mainUniformCoordinates984 (K := K) z C a
  let x : ∀ j, Fin (n+5) → C j := fun j =>
    Fin.cons (a j) (Fin.cons (b j) (Fin.cons (1 : C j) (Fin.cons (u j : C j) (w j))))
  let l : Fin (n+5) := 0
  let s : Fin (n+5) := (0 : Fin (n+4)).succ
  let i : Fin (n+5) := (0 : Fin (n+3)).succ.succ
  let k : Fin (n+5) := (0 : Fin (n+2)).succ.succ.succ
  have pos (j) : x j l = a j ∧ x j s = b j ∧ x j i = 1 ∧ x j k = (u j : C j) := by
    simp only [x,l,s,i,k,Fin.cons_zero,Fin.cons_succ,and_self]
  have full (j) : Algebra.adjoin ℂ (Set.range (x j)) = ⊤ := by
    apply top_unique
    rw [← gen j]
    apply Algebra.adjoin_mono
    rintro _ ⟨q,rfl⟩
    exact ⟨q.succ.succ.succ.succ,by simp [x]⟩
  choose P hP using fun j => Payload.finite_relations (K := ℂ) (x j)
  let I := Σ j : J, Fin (P j).length
  let p : I → Formula ℂ (Fin (n+5)) := fun q => (P q.1).get q.2
  obtain ⟨d,v,Q,hQ⟩ := encodeComplexFamily K (fun _ : I => n+5) p
  let y := Fin.append z v
  let E := fun j : J => List.ofFn (fun q : Fin (P j).length =>
    (Q ⟨j,q⟩).relabel (Sum.map id (Fin.natAdd c)))
  have right : y ∘ Fin.natAdd c = v := by funext j; simp [y]
  have left : y ∘ Fin.castAdd d = z := by funext j; simp [y]
  have back (j : J) : (E j).map (specializeGraphParameter y) = P j := by
    apply List.ext_getElem
    · simp [E]
    · intro q hq hq'
      simp only [E,List.getElem_map,List.getElem_ofFn,specializeGraphParameter_relabel,right]
      exact hQ ⟨j,⟨q,hq'⟩⟩
  have rel (j) : relations (x j) ((E j).map (specializeGraphParameter y)) := by
    rw [back j]
    exact hP j
  refine ⟨_,d,v,x,E,l,s,i,k,left,full,rel,pos,?_⟩
  intro j
  have same : algebraMap ℂ ℂ ∘ y = y := by funext q; simp
  have test := sectionGlueParam_spec (Ω := ℂ) (E j) l s i k y
  rw [same,sectionGlueSingle_spec] at test
  apply test.mpr
  intro t ht
  have aux (ps : List (Formula ℂ (Fin (n+5)))) :
      Query.holds id (vanishes ps) t ↔ ∀ q ∈ ps, chartExpression t q = 0 := by
    clear test ht
    induction ps <;> simp_all [vanishes, Query.holds, Test.holds, Formula.poly, expression_aeval]
  obtain ⟨φ,hφ⟩ := (patch_points (x j) (full j) _ (rel j) t).mp ((aux _).mp ht)
  obtain ⟨hl,hs,hi,hk⟩ := pos j
  rw [← hφ l,← hφ i,← hφ s,← hφ k,hl,hi,hs,hk,eq j,map_mul,map_one,mul_one]

#print axioms mainOverlapParameters984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

