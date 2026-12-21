import Q473StrataReviewF
import SearchLift21IntegralPlan
import SearchLift21Planned
import SearchLift21GraphPoly
import SearchLift21Target
import SearchLift21TargetEquiv
import SearchLift21Monic
import SearchLift21Ratio
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
set_option maxHeartbeats 1200000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)







theorem rationalReadDegree21 (ξ : ∀ t, F t) (C : ℕ → Coeff) (rep : ∀ t, Payload.Represents (C t) (ξ t)) (hc : ∀ t, Function.Surjective (cs t))
    (P : Polynomial (MvPolynomial (Fin (bSize x)) (F a.1))) (hP : P.Monic)
    (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
    (openB : ∀ v : Fin (bSize x + pSize J e x) → (AlgebraicClosure (F a.1)), Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ (fullEquiv J e x)) →
      MvPolynomial.aeval v B ≠ 0)
    (relation : ∀ v : Fin (bSize x + pSize J e x) → (AlgebraicClosure (F a.1)), Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ (fullEquiv J e x)) →
      (P.map (MvPolynomial.aeval (v ∘ fun i => (fullEquiv J e x) (.inl ((bEquiv x).symm i)))).toRingHom).eval
        (MvPolynomial.aeval v A / MvPolynomial.aeval v B) = 0) :
    let g := graphPoly21 (fullEquiv J e x) (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
    let dst := dst21 (targetEquiv21 J e x) g
    ∃ b : Pair21 (bSize x + 1) (pSize J e x),
      b.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
      b.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
      ∃ k, read21 J F cs f N e ξ C rep ⟨x,a⟩ k =
        some (P.natDegree,⟨.inr (bSize x + 1,pSize J e x),a.1,b⟩) := by
  intro g dst
  obtain ⟨b,k,h₁,h₂,hk⟩ := geometricHit21MonicTable J F cs f N e ξ C rep hc x a
    P.natDegree dst (monic21 P) g P hP le_rfl (by simp [monic21]) (by
    intro v hv
    apply ratio21 (MvPolynomial.aeval v A) (MvPolynomial.aeval v B) (openB v hv)
    intro y
    exact (graphPoly21_spec (fullEquiv J e x) (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B v y).trans (and_iff_right hv)) (by
    intro v y hy
    obtain ⟨hv,he⟩ := (graphPoly21_spec (fullEquiv J e x) (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))) (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B v y).mp hy
    refine ⟨hv,?_,(dst21_spec (targetEquiv21 J e x) g (Sum.elim y v)).mpr hy⟩
    apply (monic21_spec P _ y).mpr
    rw [(eq_div_iff (openB v hv)).mpr he]
    exact relation v hv)
  exact ⟨b,h₁,h₂,k,hk⟩

variable {R S L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field L]
    [Algebra R L] [Algebra S L] [IsFractionRing S L]

theorem integralReadDegree21 (ξ : ∀ t, F t) (C : ℕ → Coeff) (rep : ∀ t, Payload.Represents (C t) (ξ t)) (hc : ∀ t, Function.Surjective (cs t))
    (base : MvPolynomial (Fin (bSize x)) (F a.1) →+* R) (hb : Function.Surjective base)
    (q : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) →+* S)
    (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p :
      {p // p ∈ a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))} =>
        MvPolynomial.rename (fullEquiv J e x) p.val))
    (square : (algebraMap S L).comp (q.comp (MvPolynomial.rename
      (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom) =
        (algebraMap R L).comp base)
    (z : L) (P : Polynomial R) (hP : P.Monic) (root : Polynomial.eval₂ (algebraMap R L) z P = 0) :
    ∃ Q : Polynomial (MvPolynomial (Fin (bSize x)) (F a.1)), Q.Monic ∧ Q.map base = P ∧ Q.natDegree = P.natDegree ∧ ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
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
        ∃ k, read21 J F cs f N e ξ C rep ⟨x,v⟩ k =
          some (P.natDegree,⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩) := by
  obtain ⟨Q,hQ,eq⟩ := liftMonic21 base hb P hP
  have zero : (Q.map ((algebraMap S L).comp (q.comp (MvPolynomial.rename
      (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom))).eval z = 0 := by
    rw [square, ← Polynomial.map_map,eq,Polynomial.eval_map]
    exact root
  obtain ⟨A,B,b,nz,rel,hb',all⟩ := genericOpen21 (Ω := AlgebraicClosure (F a.1))
    (fullEquiv J e x) _ _ (layerSurj F cs f N hc a.1) a.2.1 a.2.2 q hq ker z Q zero
  have deg : Q.natDegree = P.natDegree := by
    rw [← eq, hQ.natDegree_map]
  refine ⟨Q,hQ,eq,deg,A,B,b,nz,rel,hb',?_⟩
  rw [← deg]
  exact rationalReadDegree21 J F cs f N e x (a.1,a.2.1,b::a.2.2) ξ C rep hc Q hQ A B
    (fun v h => (all v h).1) (fun v h => (all v h).2)

#print axioms integralReadDegree21
end Q473Plus.Effect.FiniteProof.Lift19
