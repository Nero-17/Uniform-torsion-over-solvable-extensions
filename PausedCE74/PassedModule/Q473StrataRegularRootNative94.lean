import Q473StrataRationalSelectorNative94
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Polynomial

theorem regularRootNative94 {R A L : Type*} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L) (x : A →+* L) (compat : x.comp j = f)
    (p : Polynomial R) (z : A) (hz : p.eval₂ j z = 0) :
    (p.map f).IsRoot (x z) := by
  have eq : x.comp (Polynomial.eval₂RingHom j z) = Polynomial.eval₂RingHom f (x z) := by
    ext r
    · simpa using DFunLike.congr_fun compat r
    · simp
  change (p.map f).eval (x z) = 0
  rw [Polynomial.eval_map]
  change Polynomial.eval₂RingHom f (x z) p = 0
  rw [← eq,RingHom.comp_apply]
  change x (p.eval₂ j z) = 0
  rw [hz,map_zero]

theorem regularRootCountNative94 {R A L B : Type*} [CommRing R] [CommRing A] [Field L]
    (j : R →+* A) (f : R →+* L) (x : B → A →+* L) (compat : ∀ b, (x b).comp j = f)
    (p : Polynomial R) (hp : p.Monic) (z : A) (hz : p.eval₂ j z = 0) (n : ℕ)
    (fib : ∀ t, (p.map f).IsRoot t → Finite {b : B // x b z = t} ∧
      Nat.card {b : B // x b z = t} ≤ n) :
    Finite B ∧ Nat.card B ≤ p.natDegree * n := by
  obtain ⟨fin,h⟩ := rationalSelectorBoundNative94 (p.map f) (hp.map f).ne_zero
    (fun b => x b z) (fun b => regularRootNative94 j f (x b) (compat b) p z hz) n fib
  exact ⟨fin,h.trans (Nat.mul_le_mul_right _ Polynomial.natDegree_map_le)⟩

#print axioms regularRootCountNative94
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
