import AtlasSection28Formula
import AtlasSection27Kernel
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L R F : Type} [Field K] [Field L] [CommRing R] [Field F] [Algebra K L]
  [Algebra L R] [Algebra L F] [Algebra R F] [IsScalarTower L R F] {b c r : ℕ}
set_option maxHeartbeats 3600000
def principalTransition28 (i : Fin r → Fin b) (P : Fin r → Formula K (Fin b ⊕ Fin c))
    (Z W : Fin r → Formula K (Fin (b+1) ⊕ Fin c)) : Transition27 K r (b+1) c :=
  let u := fun l : Fin b => (Formula.var (.inl l.succ) : Formula K (Fin (b+1) ⊕ Fin c))
  let frac := fun j => fractionXY28 u (fun _ => u (i j)) (P j)
  ⟨fun j => Fin.cases (frac j).2 u,fun j => Fin.cases (frac j).1 (fun _ => u (i j)),Z,W⟩

theorem principalTransition28_eval (z : Fin c → L) (x : Fin (b+1) → R)
    (i : Fin r → Fin b) (P : Fin r → Formula K (Fin b ⊕ Fin c))
    (Z W : Fin r → Formula K (Fin (b+1) ⊕ Fin c)) (y : Fin r → Fin (b+1) → F)
    (nz : ∀ j, algebraMap R F (x (i j).succ) ≠ 0)
    (changeChart : ∀ (j : Fin r) (l : Fin b), y j (Fin.succ l) * algebraMap R F (x (i j).succ) =
      algebraMap R F (x l.succ))
    (inv : ∀ j, y j 0 * chartExpression (fun l : Fin b => y j l.succ)
        (specializeGraphParameter z (P j)) = 1) :
    let t := principalTransition28 i P Z W
    let a := fun v : Formula K (Fin (b+1) ⊕ Fin c) => algebraMap R F (chartExpression x (specializeGraphParameter z v))
    (∀ j l, a (t.Y j l) ≠ 0) ∧ (∀ j l, y j l * a (t.Y j l) = a (t.X j l)) := by
  intro t a
  let u := fun l : Fin b => (Formula.var (.inl l.succ) : Formula K (Fin (b+1) ⊕ Fin c))
  have base (j : Fin r) : a (t.Y j 0) ≠ 0 ∧ y j 0 * a (t.Y j 0) = a (t.X j 0) := by
    obtain ⟨hn,h⟩ := fractionXY28_map z x (fun l : Fin b => y j l.succ)
      u (fun _ => u (i j)) (P j) (fun _ => nz j) (changeChart j)
    have hu := right_ne_zero_of_mul_eq_one (inv j)
    refine ⟨?_,?_⟩
    · exact (ne_of_eq_of_ne h.symm (mul_ne_zero hu hn))
    · change y j 0 * algebraMap R F (chartExpression x (specializeGraphParameter z
        (fractionXY28 u (fun _ => u (i j)) (P j)).1)) = _
      rw [← h, ← mul_assoc, inv, one_mul]
      rfl
  constructor
  · intro j l
    exact Fin.cases (base j).1 (fun _ => nz j) l
  · intro j l
    exact Fin.cases (base j).2 (changeChart j) l
#print axioms principalTransition28_eval
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
