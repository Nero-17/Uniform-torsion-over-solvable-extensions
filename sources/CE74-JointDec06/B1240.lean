import HilbertGlue
import Mathlib.AlgebraicGeometry.Pullbacks

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Descend the third coordinate of the local graphs of addition.
The common overlap graph maps to both graphs and covers the overlap. -/
theorem hilbert1240_addition {X S : Scheme.{0}} (h : X ⟶ S)
    (U : (pullback h h).OpenCover.{0})
    (G : U.I₀ → Scheme.{0}) (p : ∀ i, G i ⟶ U.X i) [∀ i, IsIso (p i)]
    (third : ∀ i, G i ⟶ X)
    (base : ∀ i, third i ≫ h = p i ≫ U.f i ≫ pullback.fst h h ≫ h)
    (W : U.I₀ → U.I₀ → Scheme.{0})
    (cover : ∀ i j, W i j ⟶ pullback (U.f i) (U.f j))
    [∀ i j, Epi (cover i j)]
    (left : ∀ i j, W i j ⟶ G i) (right : ∀ i j, W i j ⟶ G j)
    (hl : ∀ i j, left i j ≫ p i = cover i j ≫ pullback.fst (U.f i) (U.f j))
    (hr : ∀ i j, right i j ≫ p j = cover i j ≫ pullback.snd (U.f i) (U.f j))
    (transition : ∀ i j, left i j ≫ third i = right i j ≫ third j) :
    ∃! a : pullback h h ⟶ X, (∀ i, p i ≫ U.f i ≫ a = third i) ∧
      a ≫ h = pullback.fst h h ≫ h := by
  obtain ⟨a, ha, unique⟩ := hilbert_glue_over U (pullback.fst h h ≫ h) h
    (fun i => inv (p i) ≫ third i)
    (by
      intro i j
      apply (cancel_epi (cover i j)).mp
      rw [← Category.assoc, ← Category.assoc (cover i j) (pullback.snd _ _),
        ← hl, ← hr]
      simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using transition i j)
    (by
      intro i
      rw [Category.assoc, base, IsIso.inv_hom_id_assoc])
  refine ⟨a, ⟨?_, ha.2⟩, ?_⟩
  · intro i
    rw [ha.1 i, IsIso.hom_inv_id_assoc]
  · intro b hb
    apply unique
    refine ⟨?_, hb.2⟩
    intro i
    apply (cancel_epi (p i)).mp
    rw [hb.1 i, IsIso.hom_inv_id_assoc]

#print axioms hilbert1240_addition
end Q473Plus.Effect.Payload
