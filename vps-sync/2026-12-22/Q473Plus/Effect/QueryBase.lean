import Q473Plus.Effect.EnvironmentCheck
import Q473Plus.Effect.SetCheck

namespace Q473Plus.Effect.Atlas.Query

structure SetComparison (X : Type*) (U V : Set X) where
  R : Type
  k : Type
  Ω : Type
  [fk : Field k]
  [fΩ : Field Ω]
  [alg : Algebra k Ω]
  n : ℕ
  c : R → k
  solve : Query R Empty → Bool
  correct : ∀ s, solve s = true ↔ holds c s (Empty.elim : Empty → Ω)
  chart : Query R (Fin n)
  point : (Fin n → Ω) → X → Prop
  cover : ∀ x, ∃ y, holds c chart y ∧ point y x
  realize : ∀ y, holds c chart y → ∃ x, point y x
  p : Query R (Fin n)
  q : Query R (Fin n)
  hp : ∀ y x, holds c chart y → point y x → (holds c p y ↔ x ∈ U)
  hq : ∀ y x, holds c chart y → point y x → (holds c q y ↔ x ∈ V)

namespace SetComparison
variable {X : Type*} {U V : Set X} (C : SetComparison X U V)

def test : Bool := C.solve (sameOnChart C.chart C.p C.q)

theorem test_iff : C.test = true ↔ U = V := by
  letI := C.fk
  letI := C.fΩ
  letI := C.alg
  exact chartSet_eq C.c C.solve C.correct C.chart C.point C.cover C.realize C.p C.q U V C.hp C.hq
end SetComparison
end Q473Plus.Effect.Atlas.Query

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Atlas.Query
variable {K : Type} [Field K] {P : Ranked K → Prop}

theorem query_base_iff (A : AmbientTable K) (tag : Subtype P → A.Tag)
    (read : ∀ b, A.decode (tag b) = ambientFamily b.val.family)
    (a : Subtype P) (V : ∀ i, Set ↥(a.val.family.powers.W i))
    (S : Subtype P → Set ↥a.val.family.B) (T : Subtype P → Set ↥a.val.family.X)
    (present : ∀ b, A.matchesTag tag a b = true →
      b.val.family = { a.val.family with base := S b, total := T b })
    (base : ∀ b, SetComparison _ (S b)
      (a.val.family.base ∩ (inv (a.val.family.powers.q 0) ⁻¹' V 0)ᶜ))
    (total : ∀ b, SetComparison _ (T b) a.val.family.total)
    (b : Subtype P) :
    (A.matchesTag tag a b && (base b).test && (total b).test) = true ↔
      b.val.family = a.val.family.powers.basePart V :=
  base_check_iff P a V (A.matchesTag tag a) (fun x => (base x).test)
    (fun x => (total x).test) S T (A.matchesTag_iff tag read a) present
    (fun x _ => (base x).test_iff) (fun x _ => (total x).test_iff) b
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

