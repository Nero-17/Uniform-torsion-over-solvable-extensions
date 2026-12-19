import Q473Plus.Effect.PrescribedLog
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors
noncomputable section
variable {X : Scheme.{0}} {K I : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K))

/-- The universal properties in the fixed-rank canonical bundle predicate
of OAI.NumberTheory.Vojta.FixedRank.Statements (0a7d702). -/
structure AlternatingSections (M D : X.Modules) (n : ℕ) where
  value (U : X.Opens) : AlternatingMap Γ(X,U) Γ(M,U) Γ(D,U) (Fin n)
  restrict {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M,U)) :
    D.presheaf.map i.op (value U v) = value V (fun a => M.presheaf.map i.op (v a))

def fixedCanonical (D : X.Modules) : Prop :=
  isLineModule D ∧ ∃ (n : ℕ) (M : X.Modules), topologicalKrullDim X = n ∧
  (∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base)
      M.val π.c, ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)) ∧
  (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M,U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (X.presheaf.stalk y) (stalkSpace M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)) ∧
  ∃ a : AlternatingSections M D n, ∀ (N : X.Modules) (b : AlternatingSections M N n),
    ∃! h : D ⟶ N, ∀ U v, h.app U (a.value U v) = b.value U v

def divisorLine (A : X.IdealSheafData) (B : X.Modules) : Prop :=
  isLineModule B ∧ ∃ s : Γ(B,⊤), ∀ x : X,
    ∃ e : stalkSpace B x ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x : Type),
    let a := e (B.presheaf.germ ⊤ x trivial s)
    idealStalk A x = Ideal.span {a} ∧ a ∈ (X.presheaf.stalk x : Type)⁰

def fixedLog (A : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨SheafOfModules.unit X.ringCatSheaf⟩
  Classical.epsilon (fun L => ∃ D B, fixedCanonical π D ∧ divisorLine A B ∧
    Nonempty (L ≅ tensorLine D B))

def emptyIdeal (X : Scheme.{0}) : X.IdealSheafData :=
  .vanishingIdeal (.closure (∅ : Set X))

theorem emptyIdeal_eq_top : emptyIdeal X = ⊤ := by
  unfold emptyIdeal
  have h : TopologicalSpace.Closeds.closure (∅ : Set X) = ⊥ := by
    ext x
    simp
  rw [h, Scheme.IdealSheafData.vanishingIdeal_bot]

/-- The empty_log projection of FixedRank.logFacts, Comparison.lean 69–75. -/
def emptyLogReference : Prop :=
  CharZero K → IsIntegral X → IsProper π → Smooth π → ∀ D : X.Modules,
    fixedCanonical π D → Nonempty (fixedLog π (emptyIdeal X) ≅ D)

theorem fixedLog_iso (ref : emptyLogReference π) [CharZero K] [IsIntegral X] [IsProper π] [Smooth π]
    (D : X.Modules) (canonical : fixedCanonical π D) :
    Nonempty (fixedLog π ⊤ ≅ D) := by
  rw [← emptyIdeal_eq_top]
  exact ref inferInstance inferInstance inferInstance inferInstance D canonical

variable [NumberField K]
theorem prescribedEmpty_of_canonical (ref : emptyLogReference π)
    (D : X.Modules) (canonical : fixedCanonical π D)
    (g : X ⟶ projective I) (solver : Input × ℤ →. Cut)
    (correct : prescribedLog π (fixedLog π ⊤) D g solver) (n : ℕ) :
    prescribedEmpty (n := n) π D g solver := by
  intro proper smooth integral
  obtain ⟨iso⟩ := fixedLog_iso π ref D canonical
  exact prescribedEmpty_of_log π iso g solver correct n proper smooth integral
end
end Q473Plus.Effect.Payload

