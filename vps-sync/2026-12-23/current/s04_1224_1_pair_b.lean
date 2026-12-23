import Mathlib

namespace Q473.CE74.Overlap1224B

/-- Pair and Triple index the refined intersections. R is the ring of
coordinates viewed as a type, X the projective points. All data in each
comparison have already been restricted to the same intersection. -/
structure Data (Pair Triple R X M : Type) where
  sourceIdeal : Pair → Set R
  targetIdeal : Pair → Set R
  pull : Pair → R ≃ R
  change : Pair → X ≃ X
  sourceGraph : Pair → Set (X × X × X)
  targetGraph : Pair → Set (X × X × X)
  sourceZero : Pair → X
  targetZero : Pair → X
  sourceMark : Pair → M → X
  targetMark : Pair → M → X
  ij : Triple → X ≃ X
  jk : Triple → X ≃ X
  ik : Triple → X ≃ X

variable {Pair Triple R X M : Type} (d : Data Pair Triple R X M)

def onGraph (p : Pair) (x : X × X × X) : X × X × X :=
  (d.change p x.1, d.change p x.2.1, d.change p x.2.2)

def Compatible : Prop :=
  (∀ p, d.pull p '' d.targetIdeal p = d.sourceIdeal p ∧
    onGraph d p ⁻¹' d.targetGraph p = d.sourceGraph p ∧
    d.change p (d.sourceZero p) = d.targetZero p ∧
    d.change p ∘ d.sourceMark p = d.targetMark p) ∧
  ∀ t, (d.ij t).trans (d.jk t) = d.ik t

def Tests : Prop :=
  (∀ p, (∀ f, f ∈ d.targetIdeal p ↔ d.pull p f ∈ d.sourceIdeal p) ∧
    (∀ x, onGraph d p x ∈ d.targetGraph p ↔ x ∈ d.sourceGraph p) ∧
    d.change p (d.sourceZero p) = d.targetZero p ∧
    ∀ m, d.change p (d.sourceMark p m) = d.targetMark p m) ∧
  ∀ t x, d.jk t (d.ij t x) = d.ik t x

theorem tests_iff : Tests d ↔ Compatible d := by
  constructor
  · rintro ⟨h, c⟩
    refine ⟨fun p => ?_, fun t => Equiv.ext (c t)⟩
    obtain ⟨a, b, z, m⟩ := h p
    refine ⟨?_, Set.ext b, z, funext m⟩
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (a g).mp hg
    · intro hf
      obtain ⟨g, rfl⟩ := (d.pull p).surjective f
      exact ⟨g, (a g).mpr hf, rfl⟩
  · rintro ⟨h, c⟩
    refine ⟨fun p => ?_, fun t x => congrArg (fun e : X ≃ X => e x) (c t)⟩
    obtain ⟨a, b, z, m⟩ := h p
    refine ⟨fun f => ?_, fun x => Set.ext_iff.mp b x, z, fun i => congrFun m i⟩
    rw [← a]
    constructor
    · intro hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨g, hg, he⟩
      exact (d.pull p).injective he ▸ hg

end Q473.CE74.Overlap1224B
