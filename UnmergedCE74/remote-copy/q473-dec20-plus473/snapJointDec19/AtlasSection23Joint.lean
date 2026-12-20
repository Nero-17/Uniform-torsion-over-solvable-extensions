import AtlasSection23Original
import AtlasSection23Combined
import AtlasSection21ModelExact
import AtlasSection22Seed
import AtlasSection22Code
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [Algebra K ℂ] {b c m r : ℕ}
theorem section_joint23 (R : Fin r → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (rel : ∀ i, relations (x i) ((E i).map (specializeGraphParameter z)))
    (f : Fin r → Fin m → Fin b)
    (base : ∀ i, Module.Basis (Fin m) (R i) (KaehlerDifferential ℂ (R i)))
    (coord : ∀ i k, base i k = D ℂ (R i) (x i (f i k)))
    (P Q W : Fin r → Formula K (Fin b ⊕ Fin c))
    (unit : ∀ i, chartExpression (x i) (specializeGraphParameter z (Q i)) *
      chartExpression (x i) (specializeGraphParameter z (W i)) = 1)
    (nonzero : ∀ i, chartExpression (x i) (specializeGraphParameter z (P i)) ≠ 0)
    (i : Fin r) {F : Type} [Field F] [Algebra ℂ F] [Algebra (R i) F] [IsScalarTower ℂ (R i) F] [IsFractionRing (R i) F]
    (T : Fin r → Matrix (Fin m) (Fin m) F) (p q h : Fin r → F)
    (e : ℕ) (cross : ∀ j, p j * h j * (T j).det ^ e * q i = p i * h i * q j)
    (S N : Fin r → Fin m → Formula K (Fin b ⊕ Fin c)) (y : Fin r → Fin m → F)
    (hn : ∀ j l, algebraMap (R i) F (chartExpression (x i) (specializeGraphParameter z (N j l))) ≠ 0)
    (eq : ∀ j l, y j l * algebraMap (R i) F (chartExpression (x i) (specializeGraphParameter z (N j l))) =
      algebraMap (R i) F (chartExpression (x i) (specializeGraphParameter z (S j l))))
    (mat : ∀ j l, D ℂ F (y j l) = ∑ k, T j k l • D ℂ F (algebraMap (R i) F (x i (f i k)))) :
    ∃ (d : ℕ) (u : Fin d → ℂ) (n : ℕ) (v : Fin n → ℂ)
      (test : SectionTest21 K r b m (c+d+n)) (code : CrossCode22 K r b (c+d+n)),
      let w := Fin.append (Fin.append z u) v
      let up := fun a : Formula K (Fin b ⊕ Fin c) =>
        a.relabel (Sum.map id (Fin.castAdd n ∘ Fin.castAdd d))
      Query.holds id (detQuery22 (test.E code.i) (test.V code.i) (fun j l => up (S j l))
        (fun j l => up (N j l)) code.T code.D) w ∧
      Query.holds id (code.query test) w ∧ Query.holds id test.query w ∧
      code.i = i ∧ code.e = e ∧ test.f = f ∧
      (∀ j, (test.E j).map (specializeGraphParameter w) = (E j).map (specializeGraphParameter z)) ∧
      (∀ j, specializeGraphParameter w (test.P j) = specializeGraphParameter z (P j)) ∧
      (∀ j, specializeGraphParameter w (test.Q j) = specializeGraphParameter z (Q j)) ∧
      (∀ j, specializeGraphParameter w (test.W j) = specializeGraphParameter z (W j)) ∧
      let ev := fun a : Formula K (Fin b ⊕ Fin (c+d+n)) =>
        algebraMap (R i) F (chartExpression (x i) (specializeGraphParameter w a))
      ∃ s : F, s ≠ 0 ∧ ev code.D = s ∧
        (∀ j, ev (code.P j) = p j * s) ∧
        (∀ j, ev (code.Q j) = q j * s) ∧
        (∀ j, ev (code.H j) = h j * s) ∧
        (∀ j, ev (code.T j) = (T j).det * s) := by
  obtain ⟨d,u,n,v,test,code,hc,pass,hi,he,hf,hE,hP,hQ,hW,s,nz,hd,ap,aq,ah,at'⟩ :=
    section_combined23 R x full z E rel f base coord P Q W unit nonzero i T p q h e cross
  let w := Fin.append (Fin.append z u) v
  let up := fun a : Formula K (Fin b ⊕ Fin c) =>
    a.relabel (Sum.map id (Fin.castAdd n ∘ Fin.castAdd d))
  have keep (a : Formula K (Fin b ⊕ Fin c)) : specializeGraphParameter w (up a) = specializeGraphParameter z a := by
    have left : w ∘ (Fin.castAdd n ∘ Fin.castAdd d) = z := by funext j; simp [w]
    unfold up
    rw [specializeGraphParameter_relabel,left]
  refine ⟨d,u,n,v,test,code,?_,hc,pass,hi,he,hf,hE,hP,hQ,hW,s,nz,hd,ap,aq,ah,at'⟩
  refine code.original23 test w (fun j l => up (S j l)) (fun j l => up (N j l))
    (x i) (full i) ?_ pass y ?_ ?_ T ?_ ?_
  · rw [hi,hE]; exact rel i
  · intro j l; rw [keep]; exact hn j l
  · intro j l; rw [keep,keep]; exact eq j l
  · rw [hf,hi]; exact mat
  · intro ev j
    exact (at' j).trans (congrArg (fun t => (T j).det * t) hd.symm)
#print axioms section_joint23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

