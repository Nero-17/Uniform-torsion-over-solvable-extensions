import Q473StrataRootFibreNative97
import Q473StrataRootMaxNative107
import Q473StrataSampleEmbeddingNative107
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem rootSampleNative107 {R A L : Type*} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L) (p : Polynomial R) (hp : p.Monic)
    (z : A) (hz : p.eval₂ j z = 0) {k : ℕ} (hk : 0 < k)
    (x : Fin k → A →+* L) (hx : ∀ a, (x a).comp j = f) :
    ∃ (g : AdjoinRoot p →+* L) (m : ℕ) (e : Fin m ↪ Fin k),
      (∀ a, g (AdjoinRoot.of p a) = f a) ∧ k ≤ p.natDegree * m ∧
      (∀ i, (x (e i)).comp (AdjoinRoot.lift j z hz) = g) := by
  classical
  let q := fun a => (x a).comp (AdjoinRoot.lift j z hz)
  obtain ⟨i,hi⟩ := rootMaxNative107 q hk
  let m := Nat.card {a : Fin k // q a = q i}
  obtain ⟨e,he⟩ := sampleEmbeddingNative107 (fun a => q a = q i)
  refine ⟨q i,m,e,rootFibreCoeffNative97 j f p z hz (x i) (hx i),?_,he⟩
  have h := (rootFibreBoundNative97 j f p z hz x hx hp m
    (fun g _ => ⟨inferInstance, hi g⟩)).2
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using h
#print axioms rootSampleNative107
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
