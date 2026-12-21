import Q473StrataLiftB
import Q473StrataRecursionD
import AtlasStrat23OneCut
import CommonReadyProjection
namespace Q473Plus.Effect.FiniteProof
open Lift19 Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    {w : I → ℕ} (e : ∀ i, J i ≃ Fin (w i))
    (proj : wideNode J D → ℕ → Option (wideNode J D × List (wideNode J D)))

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {entry : ℕ → Option (wideNode J D)}
    {good : ℕ ⊕ wideNode J D → Prop} {rank : ℕ ⊕ wideNode J D → ℕ × ℕ}
    {limit : ℕ × ℕ} {x : WidthKey I D}
open IntermediateField
variable (a : wideTables J x)
    {R S L : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Field L]
    [Algebra R L] [Algebra S L] [IsFractionRing S L]

local notation "Ready" => Preparation (rootCheck entry (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) (geometricRules proj (read21 J F cs f N e z P rep)))) good rank limit

set_option maxHeartbeats 3000000 in
theorem primitiveCutG {K : Type} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [IsScalarTower R K L] [Algebra.EssFiniteType K L] (hc : ∀ t, Function.Surjective (cs t))
    (base : MvPolynomial (Fin (bSize x)) (F a.1) →+* R) (hb : Function.Surjective base)
    (q : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1) →+* S)
    (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p :
      {p // p ∈ a.2.1.map (decodeEquation (layerCoeff F cs f N a.1))} =>
        MvPolynomial.rename (fullEquiv J e x) p.val))
    (square : (algebraMap S L).comp (q.comp (MvPolynomial.rename
      (fun i => fullEquiv J e x (.inl ((bEquiv x).symm i)))).toRingHom) =
        (algebraMap R L).comp base)
    : ∃ ζ : algebraicClosure K L, K⟮ζ⟯ = ⊤ ∧
    ∃ (A B : MvPolynomial (Fin (bSize x + pSize J e x)) (F a.1))
      (b : EquationCode (baseIndex x ⊕ pointIndex J x)),
      q B ≠ 0 ∧ ζ.val * algebraMap S L (q B) = algebraMap S L (q A) ∧
      MvPolynomial.rename (fullEquiv J e x) (decodeEquation (layerCoeff F cs f N a.1) b) = B ∧
      RingHom.ker q < Ideal.span (Set.range fun p :
        {p // p ∈ (b :: a.2.1).map (decodeEquation (layerCoeff F cs f N a.1))} =>
          MvPolynomial.rename (fullEquiv J e x) p.val) ∧
      let v : wideTables J x := (a.1,a.2.1,b::a.2.2)
      let g := graphPoly21 (fullEquiv J e x) (v.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (v.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) A B
      let dst := dst21 (targetEquiv21 J e x) g
      ∃ t : Pair21 (bSize x + 1) (pSize J e x),
        t.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
        t.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
        ∃ j d : ℕ, read21 J F cs f N e z P rep ⟨x,v⟩ j =
          some (d,⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩) ∧
        (∀ m, wideOccurs J F cs f N (⟨x,v⟩ : wideNode J D) m →
          sampleCheck (wideOccurs J F cs f N) m
            (.branches d (⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩ : wideNode J D))) ∧
        (Ready (.inr ⟨x,a.1,b :: a.2.1,a.2.2⟩) →
        Ready (.inr ⟨.inr (bSize x + 1,pSize J e x),a.1,t⟩) →
        Ready (.inr ⟨x,a⟩)) := by
  obtain ⟨ζ,gen,A,B,b,nz,rel,decode,rest⟩ :=
    primitiveRead21 J F cs f N e x a z P rep (K := K) (L := L) hc base hb q hq ker square
  refine ⟨ζ,gen,A,B,b,nz,rel,decode,?_,?_⟩
  · apply lt_of_le_not_ge
    · apply le_trans ker
      apply Ideal.span_mono
      rintro _ ⟨p,rfl⟩
      exact ⟨⟨p.val, List.mem_cons_of_mem _ p.property⟩,rfl⟩
    · intro le
      apply nz
      change B ∈ RingHom.ker q
      apply le
      apply Ideal.subset_span
      exact ⟨⟨decodeEquation (layerCoeff F cs f N a.1) b, by simp⟩,decode⟩
  obtain ⟨t,ht,ht',j,d,hit,branches⟩ := rest
  refine ⟨t,ht,ht',j,d,hit,branches19Sample branches,?_⟩
  intro closed target
  apply wideCut F J D cs f N eB eX z P rep (geometricRules proj (read21 J F cs f N e z P rep)) a b
  · exact closed
  · exact readyLift hit target
#print axioms primitiveCutG
end Q473Plus.Effect.FiniteProof


