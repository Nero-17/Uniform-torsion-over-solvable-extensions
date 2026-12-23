import Mathlib

namespace Q473.Cartier1169

variable {X : Type*} [TopologicalSpace X] {R : X → Type*}
  [∀ x, CommRing (R x)]

-- Sections are represented by their germs on U. Values off U are ignored.
-- The last two fields express openness of the complements of the supports
-- of the coherent kernel and cokernel of multiplication by a section.
structure CoherentIdeal (I : ∀ x, Ideal (R x)) where
  sectionOn : Set X → (∀ x, I x) → Prop
  restrict : ∀ U V s, IsOpen V → V ⊆ U → sectionOn U s → sectionOn V s
  liftGerm : ∀ x (a : I x), ∃ U s, IsOpen U ∧ x ∈ U ∧ sectionOn U s ∧ s x = a
  kernelOpen : ∀ U s, IsOpen U → sectionOn U s →
    IsOpen {y | y ∈ U ∧ Function.Injective (fun r : R y => r • s y)}
  cokernelOpen : ∀ U s, IsOpen U → sectionOn U s →
    IsOpen {y | y ∈ U ∧ Function.Surjective (fun r : R y => r • s y)}

theorem local_equation (I : ∀ x, Ideal (R x)) (F : CoherentIdeal I)
    (principal : ∀ x, ∃ a : I x,
      (∀ r : R x, r * (a : R x) = 0 → r = 0) ∧
      ∀ z : I x, ∃ r : R x, r * (a : R x) = (z : R x)) (x : X) :
    ∃ U s, IsOpen U ∧ x ∈ U ∧ F.sectionOn U s ∧
      ∀ y ∈ U, Function.Bijective (fun r : R y => r • s y) := by
  obtain ⟨a, reg, gen⟩ := principal x
  obtain ⟨U, s, op, hx, hs, ha⟩ := F.liftGerm x a
  have inj : Function.Injective (fun r : R x => r • s x) := by
    rw [ha]
    intro r t h
    have eq : r * (a : R x) = t * (a : R x) :=
      congrArg (fun z : I x => (z : R x)) h
    apply sub_eq_zero.mp
    apply reg
    rw [sub_mul, eq, sub_self]
  have surj : Function.Surjective (fun r : R x => r • s x) := by
    rw [ha]
    intro z
    obtain ⟨r, hr⟩ := gen z
    exact ⟨r, Subtype.ext hr⟩
  have openV := (F.kernelOpen U s op hs).inter (F.cokernelOpen U s op hs)
  refine ⟨_, s, openV, ⟨⟨hx, inj⟩, ⟨hx, surj⟩⟩, ?_, ?_⟩
  · exact F.restrict U _ s openV (fun _ hy => hy.1.1) hs
  · exact fun _ hy => ⟨hy.1.2, hy.2.2⟩

end Q473.Cartier1169
