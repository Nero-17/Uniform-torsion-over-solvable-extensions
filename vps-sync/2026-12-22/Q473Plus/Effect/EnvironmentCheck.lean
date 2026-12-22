import Q473Plus.Effect.BaseCheck
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

structure AmbientTable (K : Type) [Field K] where
  nx : ℕ
  nb : ℕ
  X : Fin nx → Scheme.{0}
  B : Fin nb → Scheme.{0}
  np : Fin nx → Fin nb → ℕ
  nt : Fin nb → ℕ
  π : ∀ i j, Fin (np i j) → (X i ⟶ B j)
  t : ∀ j, Fin (nt j) → (B j ⟶ Spec (CommRingCat.of K))
  X_unique : Function.Injective X
  B_unique : Function.Injective B
  π_unique : ∀ i j, Function.Injective (π i j)
  t_unique : ∀ j, Function.Injective (t j)

namespace AmbientTable
variable (A : AmbientTable K)

abbrev Tag := Σ i : Fin A.nx, Σ j : Fin A.nb, Fin (A.np i j) × Fin (A.nt j)

def decode (p : A.Tag) : GeometricFamily K :=
  ⟨A.X p.1,A.B p.2.1,A.π p.1 p.2.1 p.2.2.1,A.t p.2.1 p.2.2.2,∅,∅⟩

theorem decode_injective : Function.Injective A.decode := by
  rintro ⟨i,j,k,l⟩ ⟨u,v,w,x⟩ h
  have ei : i = u := A.X_unique (congrArg GeometricFamily.X h)
  have ej : j = v := A.B_unique (congrArg GeometricFamily.B h)
  subst u
  subst v
  have aux (F G : GeometricFamily K) (e : F = G) : HEq F.π G.π ∧ HEq F.t G.t := by
    cases e
    exact ⟨HEq.rfl,HEq.rfl⟩
  have ek : k = w := A.π_unique i j (eq_of_heq (aux _ _ h).1)
  have el : l = x := A.t_unique j (eq_of_heq (aux _ _ h).2)
  rw [ek,el]

variable {P : Ranked K → Prop} (tag : Subtype P → A.Tag)

def matchesTag (a b : Subtype P) : Bool := decide (tag b = tag a)

theorem matchesTag_iff
    (read : ∀ a, A.decode (tag a) = ambientFamily a.val.family) (a b : Subtype P) :
    A.matchesTag tag a b = true ↔ ambientFamily b.val.family = ambientFamily a.val.family := by
  rw [matchesTag,decide_eq_true_eq,← read b,← read a]
  exact A.decode_injective.eq_iff.symm
end AmbientTable
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

