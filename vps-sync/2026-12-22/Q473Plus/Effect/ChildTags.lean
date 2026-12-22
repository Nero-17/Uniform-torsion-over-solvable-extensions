import Q473Plus.Effect.RepresentedCount

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {Input : Type}

abbrev Path (Input : Type) := List (Σ n : ℕ, Input × Option (Fin n))
variable (root : Ranked K)
    (child : Ranked K → ∀ n : ℕ, Input → Option (Fin n) → Ranked K)

def run : Path Input → Ranked K
  | [] => root
  | ⟨n,u,j⟩ :: t => child (run t) n u j

def generated (a : Ranked K) : Prop := ∃ t, run root child t = a

def interpret (t : Path Input) : Subtype (generated root child) :=
  ⟨run root child t,t,rfl⟩

theorem onto : Function.Surjective (interpret root child) := by
  rintro ⟨x,t,rfl⟩
  exact ⟨t,rfl⟩

def start : Subtype (generated root child) := ⟨root,[],rfl⟩

def descend (a : Subtype (generated root child)) (n : ℕ) (u : Input)
    (j : Option (Fin n)) : Subtype (generated root child) :=
  ⟨child a.val n u j, by
    obtain ⟨t,ht⟩ := a.property
    exact ⟨⟨n,u,j⟩ :: t, by rw [run,ht]⟩⟩

def packet (a : Subtype (generated root child)) (n : ℕ) (u : Input) :
    ProjectionPacket (generated root child) Input :=
  ⟨n,u,descend root child a n u none,fun j => descend root child a n u (some j)⟩

theorem represent
    (checks : ∀ a : Subtype (generated root child),
      Option (ProjectionPacket (generated root child) Input) → ∀ n,
      ProjectionChecks (generated root child) a n)
    (a : Subtype (generated root child)) (i : ProjectionPacket (generated root child) Input)
    (_ : i.2.2.1.val.family = a.val.family.powers.basePart (checks a (some i) i.1).V)
    (_ : ∀ j, (i.2.2.2 j).val.family =
      a.val.family.powers.fibrePart (checks a (some i) i.1).V j.val) :
    (∃ b, interpret root child b = i.2.2.1) ∧ ∀ j, ∃ f, interpret root child f = i.2.2.2 j :=
  ⟨onto root child _,fun _ => onto root child _⟩

theorem witness
    (checks : ∀ a : Subtype (generated root child),
      Option (ProjectionPacket (generated root child) Input) → ∀ n,
      ProjectionChecks (generated root child) a n)
    (a : Subtype (generated root child)) (n : ℕ) (u : Input)
    (drop : ∀ j, Prod.Lex (· < ·) (· < ·) (child a.val n u j).rank a.val.rank)
    (base : (child a.val n u none).family =
      a.val.family.powers.basePart (checks a (some (packet root child a n u)) n).V)
    (fib : ∀ j : Fin n, (child a.val n u (some j)).family =
      a.val.family.powers.fibrePart (checks a (some (packet root child a n u)) n).V j.val)
    (avoid : (checks a (some (packet root child a n u)) n).avoids = true) :
    ∃ (i : ProjectionPacket (generated root child) Input) (m : ℕ)
      (x : Smaller (measure (generated root child)) a)
      (y : Fin m → Smaller (measure (generated root child)) a),
        readPacket (generated root child) a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family =
          a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  refine ⟨packet root child a n u,n,⟨descend root child a n u none,drop none⟩,
    fun j => ⟨descend root child a n u (some j),drop (some j)⟩,rfl,base,fib,?_⟩
  exact (checks a (some (packet root child a n u)) n).avoid_iff.mp avoid

example [Encodable Input] : Encodable (Path Input) := inferInstance
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
