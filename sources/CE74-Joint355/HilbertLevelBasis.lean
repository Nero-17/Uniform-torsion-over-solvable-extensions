import HilbertMarking

namespace Q473Plus.Effect.Atlas.Query

variable {H k : Type} [AddCommGroup H] [Field k] {N m : ℕ} [NeZero N]

private theorem levelExpansion {G : Type} [AddCommGroup G]
    (f : (Fin (m+m) → ZMod N) →+ G) (x : Fin (m+m) → ZMod N) :
    f x = ∑ i, (x i).val • f (Pi.single i 1) := by
  have decomp : (∑ i, (x i).val • (Pi.single i 1 : Fin (m+m) → ZMod N)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.smul_apply, nsmul_eq_mul]
    · intro i _ h
      simp [Pi.smul_apply, Pi.single_apply, Ne.symm h, h]
    · simp
  calc
    f x = f (∑ i, (x i).val • (Pi.single i 1 : Fin (m+m) → ZMod N)) :=
      congrArg f decomp.symm
    _ = _ := by simp only [map_sum, map_nsmul]

theorem hilbertLevelBasis (odd : Odd N) (ζ : k) (primitive : IsPrimitiveRoot ζ N)
    (b : Fin (m+m) → torsionPoints N H)
    (w : torsionPoints N H →+ torsionPoints N H →+ ZMod N)
    (card : Nat.card (torsionPoints N H) = N ^ (m+m))
    (squares : ∀ i j, (ζ ^ (w (b i) (b j)).val)^2 = (standardPowers ζ N i j)^2) :
    ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N H,
      (∀ i, e (Pi.single i 1) = b i) ∧
      ∀ x y, w (e x) (e y) =
        ∑ i, x i * (∑ j, y j * symplecticEntry N i j) := by
  obtain ⟨e,he,hpair⟩ := (hilbertMarking odd ζ primitive b w card).mp squares
  refine ⟨e, he, fun x y => ?_⟩
  let left : (Fin (m+m) → ZMod N) →+ ZMod N :=
    { toFun := fun u => w (e u) (e y)
      map_zero' := by simp
      map_add' := by intro u v; simp }
  change left x = _
  rw [levelExpansion left x]
  apply Finset.sum_congr rfl
  intro i _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  let right := (w (e (Pi.single i 1))).comp e.toAddMonoidHom
  change x i * right y = _
  rw [levelExpansion right y]
  have eval (j : Fin (m+m)) : right (Pi.single j 1) = symplecticEntry N i j :=
    hpair i j
  simp only [eval, nsmul_eq_mul, ZMod.natCast_zmod_val]

end Q473Plus.Effect.Atlas.Query
