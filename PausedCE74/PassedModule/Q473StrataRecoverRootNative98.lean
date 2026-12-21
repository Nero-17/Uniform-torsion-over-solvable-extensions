import Q473StrataRootFibreNative97
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {R A L E O : Type*} [CommRing R] [CommRing A] [Field L] [Field E]

theorem reflectAffineNative98 (e : L →+* E) :
    Function.Injective (fun x : A →+* L => e.comp x) := by
  intro x y h
  apply RingHom.ext
  intro a
  exact e.injective (DFunLike.congr_fun h a)

def recoverEmbeddingNative98 (e : L →+* E) (u : R →+* A) (g : R →+* L)
    (x : O → A →+* L) (hi : Function.Injective x)
    (W : (A →+* E) → Prop) (hw : ∀ a, W (e.comp (x a))) :
    {a : O // (x a).comp u = g} ↪
      {y : A →+* E // W y ∧ y.comp u = e.comp g} := by
  refine ⟨fun a => ⟨e.comp (x a.val),hw a.val,?_⟩,?_⟩
  · exact congrArg (fun m : R →+* L => e.comp m) a.property
  · intro a b h
    exact Subtype.ext (hi (reflectAffineNative98 e (congrArg Subtype.val h)))

theorem recoverRootBoundNative98 (e : L →+* E) (j : R →+* A) (f : R →+* L)
    (p : Polynomial R) (z : A) (hz : p.eval₂ j z = 0)
    (x : O → A →+* L) (hi : Function.Injective x) (hx : ∀ a, (x a).comp j = f)
    (W : (A →+* E) → Prop) (hw : ∀ a, W (e.comp (x a))) (hp : p.Monic) (n : ℕ)
    (recBound : ∀ g : AdjoinRoot p →+* L, (∀ a, g (AdjoinRoot.of p a) = f a) →
      Finite {y : A →+* E // W y ∧ y.comp (AdjoinRoot.lift j z hz) = e.comp g} ∧
      Nat.card {y : A →+* E // W y ∧ y.comp (AdjoinRoot.lift j z hz) = e.comp g} ≤ n) :
    Finite O ∧ Nat.card O ≤ p.natDegree * n := by
  apply rootFibreBoundNative97 j f p z hz x hx hp n
  intro g hg
  obtain ⟨hf,hc⟩ := recBound g hg
  let i := recoverEmbeddingNative98 e (AdjoinRoot.lift j z hz) g x hi W hw
  exact ⟨Finite.of_injective i i.injective,(Nat.card_le_card_of_injective i i.injective).trans hc⟩
#print axioms recoverRootBoundNative98
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
