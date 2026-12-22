import Q473Plus.Effect.SheafRecipe
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Field S] [Algebra K S] [Fintype J] [Encodable J]
  (A : J → Subalgebra K S) {l b c m : ℕ}
  (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
  (i : J) (ι : Spec (CommRingCat.of (A i)) ⟶ X) [IsOpenImmersion ι]
  (π : X ⟶ Spec (CommRingCat.of K))

def ChartSystem.heightAt {R : Type} [CommRing R] {n : ℕ}
    {j : Spec (CommRingCat.of R) ⟶ X} {z : Fin n → R}
    (P : ChartSystem j z) {L : Type} [Field L] [CharZero L]
    (y : Spec (CommRingCat.of L) ⟶ X) := (sheafFibre P.M y P.s).height

theorem sheaf_return (ext : NormalizedExtension) (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) (x : Fin m → A i)
    (eqs : List (Atlas.Formula K (Fin m))) (rel : relations x eqs)
    (hbase : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (A i))))
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (p : Packet) (N : ℤ) (out : Cut) (proper : exceptionSet ι α x out.2 ≠ Set.univ)
    (hp : realizesPair A H T α b c i x p.1)
    (P : ChartSystem ι (posCoords A H i b c)) (Q : ChartSystem ι (negCoords A H T i c))
    (valid : ∀ z : Spec (CommRingCat.of K) ⟶ X, z ≫ π = 𝟙 _ →
      let y := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ exceptionSet ι α x out.2 →
      Module.finrank K K ≤ 1 →
      ∀ t : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X, t ≫ 𝟙 X = y →
      P.heightAt t - Q.heightAt t ≤ Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
        ((1/2 : ℚ) : ℝ) * (P.heightAt t - Q.heightAt t) + N) :
    returnLaw α (equations α gen eqs) p N out :=
  chart_return π ι α gen x eqs ext hbase full rel p N out proper
    (fun y => sheafFibre P.M y P.s) (fun y => sheafFibre Q.M y Q.s)
    (sheaf_recipe A H T i ι α x p.1 hp P Q) valid
end
end Q473Plus.Effect.Payload
