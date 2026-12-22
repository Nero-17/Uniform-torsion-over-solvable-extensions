import AtlasSeed24Extension
namespace Q473Plus.Effect.FiniteProof.Project19
open CategoryTheory AlgebraicGeometry

variable {Ω : Type} [Field Ω] {S : Scheme.{0}}
    (s : Spec (CommRingCat.of Ω) ⟶ S)
    {X Y : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (p : X ⟶ Y) (comm : p ≫ g = f)

def seed25Point {Z : Scheme.{0}} (q : Z ⟶ S) :=
  {v : Spec (CommRingCat.of Ω) ⟶ Z // v ≫ q = s}

noncomputable def seed25Underlying {Z : Scheme.{0}} (q : Z ⟶ S) (v : seed25Point s q) : Z :=
  v.val (IsLocalRing.closedPoint Ω)

include comm in
noncomputable def seed25Forget (u : seed25Point s f) : seed25Point s g :=
  ⟨u.val ≫ p, by rw [Category.assoc, comm]; exact u.property⟩

include comm in
theorem seed25Commutes (u : seed25Point s f) :
    p (seed25Underlying s f u) =
      seed25Underlying s g (seed25Forget s f g p comm u) := rfl

include comm in
theorem seed25Extend [IsAlgClosed Ω] [LocallyOfFiniteType p]
    (V : Set X) (hV : IsOpen V) (v : seed25Point s g)
    (h : ∃ u : X, u ∈ V ∧ p u = seed25Underlying s g v) :
    ∃ r : seed25Point s f, seed25Forget s f g p comm r = v ∧
      seed25Underlying s f r ∈ V := by
  obtain ⟨r, hr, hv⟩ := seed24Extension p ⟨V,hV⟩ v.val h
  have e : r ≫ f = s := by
    rw [← comm, ← Category.assoc, hr]
    exact v.property
  exact ⟨⟨r,e⟩, Subtype.ext hr, hv⟩

#print axioms seed25Extend
end Q473Plus.Effect.FiniteProof.Project19
