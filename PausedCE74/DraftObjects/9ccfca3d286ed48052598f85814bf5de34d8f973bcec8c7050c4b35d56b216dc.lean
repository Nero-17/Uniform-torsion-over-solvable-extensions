import Q473StrataClosureG
import Q473StrataReviewG
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1200000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)







variable {R S L : Type} [Field R] [CommRing S] [IsDomain S] [Field L]
    [Algebra R L] [Algebra S L] [IsFractionRing S L]

theorem fieldPrimitiveReady21 [∀ i, DecidableEq (J i)] (ξ : ∀ t, F t) (C : ℕ → Coeff) (rep : ∀ t, Payload.Represents (C t) (ξ t)) (hc : ∀ t, Function.Surjective (cs t))
    (base : MvPolynomial (Fin (bSize x)) (F a.1) →+* R) (hb : Function.Surjective base)
    (q : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) →+* S)
    (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p :
      {p // p ∈ a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))} =>
        MvPolynomial.rename (fullEquiv J e x) p.val))
    (square : (algebraMap S L).comp (q.comp (MvPolynomial.rename
      (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom) =
        (algebraMap R L).comp base)
    (z : L) (hz : IsIntegral R z) :
    let n := (minpoly R z).natDegree
    ∃ Q : Polynomial (MvPolynomial (Fin (bSize x)) (F a.1)),
      Q.Monic ∧ Q.map base = minpoly R z ∧ Q.natDegree = n ∧
      ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      q B ≠ 0 ∧ z * algebraMap S L (q B) = algebraMap S L (q A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        let target : wideNode J D := ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩
        ∃ u : Code21 (bSize x) (pSize J e x),
          out21 J e x v u = (n,target) ∧
          (∀ w ∈ tests21 J F cs f N e x v u,
            holds id w (Empty.elim : Empty → AlgebraicClosure (F a.1))) ∧
          read21 J F cs f N e ξ C rep ⟨x,v⟩ (Encodable.encode u) = some (n,target) ∧
          Branches19Tables (wideOccurs J F cs f N) ⟨x,v⟩ n target := by
  intro n
  have hm := minpoly.monic hz
  obtain ⟨P,hP,hd,hcoeff,_⟩ := specializeClearedPrimitive21 n (minpoly R z).coeff 1
    hm (fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi)
    (RingHom.id R) (by simp)
  have eq : P = minpoly R z := by
    ext i
    simpa using hcoeff i
  subst P
  obtain ⟨Q,hQ,hbase,hdeg,A,B,b,nz,rel,dec,t,ht,ht',k,hit⟩ :=
    integralReadDegree21 J F cs f N e x a ξ C rep hc base hb q hq ker square z
      (minpoly R z) hm (by simpa only [Polynomial.aeval_def] using minpoly.aeval R z)
  refine ⟨Q,hQ,hbase,hdeg,A,B,b,nz,rel,dec,t,ht,ht',?_⟩
  let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
  have branch := read21_sound J F cs f N e ξ C rep ⟨x,v⟩ k _ _ hit
  unfold read21 at hit
  obtain ⟨u,_,hu⟩ := Option.bind_eq_some_iff.mp hit
  split at hu
  · rename_i yes
    have pass : ∀ w ∈ tests21 J F cs f N e x v u,
        holds id w (Empty.elim : Empty → AlgebraicClosure (F a.1)) := by
      intro w hw
      exact (fieldDecision_correct decideAtlas (ξ v.1) (C v.1) (rep v.1)
        decideAtlas_correct w).mp (List.all_eq_true.mp yes w hw)
    exact ⟨u,Option.some.inj hu,pass,
      (read21_complete J F cs f N e ξ C rep x v u pass).trans hu,branch⟩
  · contradiction

#print axioms fieldPrimitiveReady21
end Q473Plus.Effect.FiniteProof.Lift19
