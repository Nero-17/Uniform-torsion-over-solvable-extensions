import Q473Plus.Effect.FixedCanonical
import Q473Plus.Effect.ImageRing
import Mathlib.RingTheory.Kaehler.Basic
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section

theorem section_derivation {X : Scheme.{0}} {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    (V : X.Opens) :
    letI := (baseRing π V).toAlgebra
    ∃ l : KaehlerDifferential K Γ(X,V) →ₗ[Γ(X,V)] Γ(M,V),
      ∀ x : Γ(X,V), l (KaehlerDifferential.D K Γ(X,V) x) = d.d (X := op V) x := by
  letI := (baseRing π V).toAlgebra
  letI : Module K Γ(M,V) := Module.compHom _ (baseRing π V)
  letI : IsScalarTower K Γ(X,V) Γ(M,V) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have zero (r : K) : d.d (X := op V) (baseRing π V r) = 0 := by
    have h := d.d_app (X := op ⊤) ((Scheme.ΓSpecIso (.of K)).inv r)
    have eq := d.d_map (homOfLE (show V ≤ ⊤ from le_top)).op (π.appTop ((Scheme.ΓSpecIso (.of K)).inv r))
    rw [show d.d (X := op ⊤) (π.appTop ((Scheme.ΓSpecIso (.of K)).inv r)) = 0 from h, map_zero] at eq
    exact eq
  let L : Γ(X,V) →ₗ[K] Γ(M,V) :=
    { toFun := fun x => d.d (X := op V) x
      map_add' := fun x y => map_add _ x y
      map_smul' := by
        intro r x
        change d.d (X := op V) (baseRing π V r * x) = baseRing π V r • d.d (X := op V) x
        rw [d.d_mul, zero, smul_zero, add_zero] }
  let D : Derivation K Γ(X,V) Γ(M,V) := Derivation.mk' L (fun a b => d.d_mul (X := op V) a b)
  exact ⟨D.liftKaehlerDifferential, fun x => D.liftKaehlerDifferential_comp_D x⟩
end
end Q473Plus.Effect.Payload
