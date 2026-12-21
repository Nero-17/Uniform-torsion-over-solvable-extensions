import SearchLift21Generic
import SearchLift21LiftMonic
import SearchLift21Rational
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19
set_option maxHeartbeats 1800000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (x : WidthKey I D) (a : wideTables J x)
    {R S L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field L]
    [Algebra R L] [Algebra S L] [IsFractionRing S L]

theorem integralGraphUniquePlan21 (hc : ∀ t, Function.Surjective (cs t))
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
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      q B ≠ 0 ∧ z * algebraMap S L (q B) = algebraMap S L (q A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      (∀ w : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1),
        Raw21 (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
          (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (w ∘ fullEquiv J e x) →
        ∃! y : Fin 1 → AlgebraicClosure (F a.1),
          Raw21 g.1 g.2 (Sum.elim y w)) ∧
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        ∃ u : Code21 (bSize x) (pSize J e x),
          (out21 J e x v u).2 = ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ ∧
          ∀ w ∈ tests21 J F cs f N e x v u,
            holds id w (Empty.elim : Empty → AlgebraicClosure (F a.1)) := by
  obtain ⟨P,hP,root⟩ := hz
  obtain ⟨Q,hQ,eq⟩ := liftMonic21 base hb P hP
  have zero : (Q.map ((algebraMap S L).comp (q.comp (MvPolynomial.rename
      (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom))).eval z = 0 := by
    rw [square, ← Polynomial.map_map,eq,Polynomial.eval_map]
    exact root
  obtain ⟨A,B,b,nz,rel,hb',all⟩ := genericOpen21 (Ω := AlgebraicClosure (F a.1))
    (fullEquiv J e x) _ _ (layerSurj F cs f N hc a.1) a.2.1 a.2.2 q hq ker z Q zero
  refine ⟨A,B,b,nz,rel,hb',?_⟩
  constructor
  · intro w hw
    have hn := (all w hw).1
    apply ratio21 (MvPolynomial.aeval w A) (MvPolynomial.aeval w B) hn
    intro y
    exact (graphPoly21_spec (fullEquiv J e x)
      (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
      ((b::a.2.2).map (decodeEquation (layerCoeff F cs f N a.1))) A B w y).trans
      (and_iff_right hw)
  exact rationalPlan21 J F cs f N e x (a.1,a.2.1,b::a.2.2) hc Q hQ A B
    (fun v h => (all v h).1) (fun v h => (all v h).2)

#print axioms integralGraphUniquePlan21
end Q473Plus.Effect.FiniteProof.Lift19


