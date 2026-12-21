import Q473StrataReadRootNative96
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {R A L : Type*} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L) (p : Polynomial R) (z : A) (hz : p.eval₂ j z = 0)

theorem rootFibreCoeffNative97 (x : A →+* L) (hx : x.comp j = f) (a : R) :
    (x.comp (AdjoinRoot.lift j z hz)) (AdjoinRoot.of p a) = f a := by
  simpa using DFunLike.congr_fun hx a

theorem rootFibreIffNative97 (x : A →+* L) (hx : x.comp j = f)
    (g : AdjoinRoot p →+* L) (hg : ∀ a, g (AdjoinRoot.of p a) = f a) :
    x.comp (AdjoinRoot.lift j z hz) = g ↔ x z = g (AdjoinRoot.root p) := by
  constructor
  · intro h
    simpa using DFunLike.congr_fun h (AdjoinRoot.root p)
  · intro h
    apply readRootUniqueNative96
    · simpa using h
    · intro a
      exact (rootFibreCoeffNative97 j f p z hz x hx a).trans (hg a).symm

theorem rootFibreBoundNative97 {O : Type*} (x : O → A →+* L)
    (hx : ∀ a, (x a).comp j = f) (hp : p.Monic) (n : ℕ)
    (recBound : ∀ g : AdjoinRoot p →+* L, (∀ a, g (AdjoinRoot.of p a) = f a) →
      Finite {a : O // (x a).comp (AdjoinRoot.lift j z hz) = g} ∧
      Nat.card {a : O // (x a).comp (AdjoinRoot.lift j z hz) = g} ≤ n) :
    Finite O ∧ Nat.card O ≤ p.natDegree * n := by
  apply regularRootCountNative94 j f x hx p hp z hz n
  intro t ht
  have he : p.eval₂ f t = 0 := by
    rw [← Polynomial.eval_map]
    exact ht
  let g := AdjoinRoot.lift f t he
  have hg (a : R) : g (AdjoinRoot.of p a) = f a := by simp [g]
  have hr : g (AdjoinRoot.root p) = t := by simp [g]
  have eq : (fun a : O => (x a).comp (AdjoinRoot.lift j z hz) = g) =
      (fun a => x a z = t) := by
    funext a
    apply propext
    rw [rootFibreIffNative97 j f p z hz (x a) (hx a) g hg, hr]
  have h := recBound g hg
  rw [eq] at h
  exact h
#print axioms rootFibreBoundNative97
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
