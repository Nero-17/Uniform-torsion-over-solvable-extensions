import SearchLift21Open
import SearchLift21Fraction
import SearchLift21Specialize
import SearchLift21Factor
namespace Q473Plus.Effect.FiniteProof.Lift19
open Extend19
variable {T V U K S L Ω : Type} [Field K] [CommRing S] [IsDomain S] [Field L]
    [Algebra S L] [IsFractionRing S L] [Field Ω] [Algebra K Ω]

theorem genericOpen21 (i : T ≃ V) (j : U → V) (c : ℕ → K) (hc : Function.Surjective c)
    (E H : List (EquationCode T)) (q : MvPolynomial V K →+* S) (hq : Function.Surjective q)
    (ker : RingHom.ker q ≤ Ideal.span (Set.range fun p : {p // p ∈ E.map (decodeEquation c)} =>
      MvPolynomial.rename i p.val))
    (z : L) (P : Polynomial (MvPolynomial U K))
    (root : (P.map ((algebraMap S L).comp (q.comp (MvPolynomial.rename j).toRingHom))).eval z = 0) :
    ∃ (A B : MvPolynomial V K) (b : EquationCode T), q B ≠ 0 ∧
      z * algebraMap S L (q B) = algebraMap S L (q A) ∧
      MvPolynomial.rename i (decodeEquation c b) = B ∧
      ∀ v : V → Ω, Raw21 (E.map (decodeEquation c)) ((b::H).map (decodeEquation c)) (v ∘ i) →
        MvPolynomial.aeval v B ≠ 0 ∧
        (P.map (MvPolynomial.aeval (v ∘ j)).toRingHom).eval
          (MvPolynomial.aeval v A / MvPolynomial.aeval v B) = 0 := by
  obtain ⟨A,B,nz,rel⟩ := fraction21 q hq z
  obtain ⟨b,hb⟩ := encodeOpen21 i c hc B
  refine ⟨A,B,b,nz,rel,hb,?_⟩
  intro v hv
  obtain ⟨hs,hn⟩ := (open21 i c E H b v).mp hv
  rw [hb] at hn
  obtain ⟨w,hw⟩ := factor21 i _ _ q hq ker v hs
  have eval (a : MvPolynomial V K) : w (q a) = MvPolynomial.aeval v a := DFunLike.congr_fun hw a
  have he : w.comp (q.comp (MvPolynomial.rename j).toRingHom) =
      (MvPolynomial.aeval (v ∘ j)).toRingHom := by
    have hh : (MvPolynomial.aeval v).comp
        (MvPolynomial.rename j : MvPolynomial U K →ₐ[K] _) = MvPolynomial.aeval (v ∘ j) := by
      ext t
      simp
    apply RingHom.ext
    intro p
    exact (eval _).trans (DFunLike.congr_fun hh p)
  have h := specialize21 (algebraMap S L) (IsFractionRing.injective S L) w
    (q.comp (MvPolynomial.rename j).toRingHom) P (q A) (q B) z rel root (by rw [eval]; exact hn)
  rw [he,eval,eval] at h
  exact ⟨hn,h⟩

#print axioms genericOpen21
end Q473Plus.Effect.FiniteProof.Lift19
