import Q473StrataRootPrefixNative104
import Q473StrataRootFibreNative97
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem restrictionPrefixNative106 {O R A L : Type}
    [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L) (x : O → A →+* L)
    (hx : ∀ a, (x a).comp j = f)
    (p : Polynomial R) (hp : p.Monic)
    (z : A) (hz : p.eval₂ j z = 0)
    (ds : List ℕ) (n : ℕ)
    (recBound : ∀ g : AdjoinRoot p →+* L,
      (∀ a, g (AdjoinRoot.of p a) = f a) →
      recursiveRootNative100 n ds
        {a : O // (x a).comp (AdjoinRoot.lift j z hz) = g}) :
    recursiveRootNative100 n (p.natDegree :: ds) O := by
  apply rootPrefixNative104 j f x hx p hp z hz ds n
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
#print axioms restrictionPrefixNative106
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
