import SearchLift21Generic
namespace Q473Plus.Effect.FiniteProof.Lift19
open Extend19
variable {T V U K S L Ω : Type} [Field K] [CommRing S] [IsDomain S] [Field L]
    [Algebra S L] [IsFractionRing S L] [Field Ω] [Algebra K Ω]

theorem genericOpenClosedCover21 (i : T ≃ V) (j : U → V) (c : ℕ → K) (hc : Function.Surjective c)
    (E H : List (EquationCode T)) (q : MvPolynomial V K →+* S) (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p : {p // p ∈ E.map (decodeEquation c)} =>
      MvPolynomial.rename i p.val))
    (z : L) (P : Polynomial (MvPolynomial U K))
    (root : (P.map ((algebraMap S L).comp (q.comp (MvPolynomial.rename j).toRingHom))).eval z = 0) :
    ∃ (A B : MvPolynomial V K) (b : EquationCode T), q B ≠ 0 ∧
      z * algebraMap S L (q B) = algebraMap S L (q A) ∧
      MvPolynomial.rename i (decodeEquation c b) = B ∧
      ∀ v : V → Ω, Raw21 (E.map (decodeEquation c)) (H.map (decodeEquation c)) (v ∘ i) →
        (Raw21 (E.map (decodeEquation c)) ((b::H).map (decodeEquation c)) (v ∘ i) ∧
          MvPolynomial.aeval v B ≠ 0 ∧
          (P.map (MvPolynomial.aeval (v ∘ j)).toRingHom).eval
            (MvPolynomial.aeval v A / MvPolynomial.aeval v B) = 0) ∨
        (Raw21 ((b::E).map (decodeEquation c)) (H.map (decodeEquation c)) (v ∘ i) ∧
          MvPolynomial.aeval v B = 0) := by
  obtain ⟨A,B,b,nz,rel,hb,hs⟩ := genericOpen21 (Ω := Ω) i j c hc E H q hq ker z P root
  refine ⟨A,B,b,nz,rel,hb,?_⟩
  intro v hv
  by_cases h : MvPolynomial.aeval v B = 0
  · refine Or.inr ⟨?_,h⟩
    have he : (MvPolynomial.aeval v).comp
        (MvPolynomial.rename i : MvPolynomial T K →ₐ[K] _) = MvPolynomial.aeval (v ∘ i) := by
      ext t
      simp
    have hz : MvPolynomial.aeval (v ∘ i) (decodeEquation c b) = 0 := by
      rw [← he]
      change MvPolynomial.aeval v (MvPolynomial.rename i (decodeEquation c b)) = 0
      rw [hb,h]
    simpa [Raw21,hz] using hv
  · have ho := (open21 i c E H b v).mpr ⟨hv,by rw [hb]; exact h⟩
    exact Or.inl ⟨ho,hs v ho⟩

#print axioms genericOpenClosedCover21
end Q473Plus.Effect.FiniteProof.Lift19
