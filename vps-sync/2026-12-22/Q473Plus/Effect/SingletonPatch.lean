import Q473Plus.Effect.PatchReturn
import Q473Plus.Effect.ChartEval
import Q473Plus.Effect.RationalDescent
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
open scoped Classical
attribute [local instance] MinimalDescent.num
variable {X : Scheme.{0}} {K I : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype I] (π : X ⟶ Spec (CommRingCat.of K))

/-- Singleton-patch output, retaining the chart evaluation and all minimal fields. -/
def singletonSolved {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
    [IsOpenImmersion j] {n u w : ℕ} (α : K) (x : Fin n → R)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
    (N : ℤ) (out : Cut) (m : ℕ) : Prop :=
    ∃ a, [j ''ᵁ ⊤][out.1]? = some a ∧
      let Z := {y : X | y ∈ a ∧
        IsUnit (MvPolynomial.eval₂Hom (rawBase π) (fun i => affineRawValue j (x i))
          (chartPoly α n out.2) y)}ᶜ
      IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X),
        y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
        y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ Z →
        y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ (⊤ : X.IdealSheafData).support →
        ∀ D : MinimalDescent π y, Module.finrank K D.F ≤ 1 →
        (∃! t, t ≫ 𝟙 X = y) ∧
        ∀ t, t ≫ 𝟙 X = y →
        ∃ (W G : Type) (_ : LinearOrderedCommGroupWithZero G),
        ∃ (v : W → Valuation D.F G) (norm : W → ℕ)
          (primitive : W → (Fin m → D.F) → Prop) (coords : (Fin m → D.F) → Prop)
          (allowed : W → Prop),
        P.heightAt t - Q.heightAt t ≤
          (∑ᶠ w, if homogeneousHit (algebraMap K D.F) (v w) [1] (allowed w) coords (primitive w)
            then Real.log (norm w) else 0) / Module.finrank ℚ D.F +
          Real.log |(NumberField.discr D.F : ℝ)| / Module.finrank ℚ D.F +
          ((1/2 : ℚ) : ℝ) * (P.heightAt t - Q.heightAt t) + N
    

def onSingletonPatch (D : X.Modules) (g : X ⟶ projective I)
    (solver : Input × ℤ →. Cut) : Prop :=
    ∀ {R : Type} [CommRing R] [Algebra K R] (j : Spec (CommRingCat.of R) ⟶ X)
      [IsOpenImmersion j], j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)) →
      IsIso ((𝟙 X) ∣_ (j ''ᵁ ⊤)) → ((j ''ᵁ ⊤) : Set X).Nonempty →
    ∀ {m n u w : ℕ} (e : Fin m ≃ I) (α : K) (x : Fin n → R)
      (field : Coeff) (patch : EqPatch) (p : Packet)
      {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z'),
      Algebra.adjoin K (Set.range x) = ⊤ →
      presentedEmpty π j D g e α x field patch p P Q →
      ∀ N : ℤ, ∃ out ∈ solver (request field patch p,N), singletonSolved π j α x P Q N out m

omit [DecidableEq K] [Fintype I] in
theorem onEmptyPatch_of_singleton (D : X.Modules) (g : X ⟶ projective I)
    (solver : Input × ℤ →. Cut) (correct : onSingletonPatch π D g solver) :
    onEmptyPatch π D g solver := by
  intro R _ _ j _ base iso ne m n u w e α x field patch p z z' P Q full encoded N
  obtain ⟨out,mem,a,index,closed,proper,valid⟩ :=
    correct j base iso ne e α x field patch p P Q full encoded N
  have hi : out.1 = 0 ∧ j ''ᵁ ⊤ = a := by
    cases h : out.1 with
    | zero => exact ⟨rfl, Option.some.inj (by simpa [h] using index : some (j ''ᵁ ⊤) = some a)⟩
    | succ i => simp [h] at index
  obtain ⟨zero,rfl⟩ := hi
  refine ⟨out,mem,solvedEmpty_of_every_descent π j α x P Q N out zero ?_ ?_ ?_⟩
  · rw [exception_eq_chartEval π j α x base]
    exact closed
  · rw [exception_eq_chartEval π j α x base]
    exact proper
  · unfold correctAtEveryDescent
    rw [exception_eq_chartEval π j α x base]
    exact valid
end
end Q473Plus.Effect.Payload

