import TateGeo27

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd

variable {N : Type} [Fintype N] [DecidableEq N]

noncomputable def reduce84 (p : ℕ) [Fact p.Prime] (x : N → ℤ_[p]) :
    N → ZMod (p ^ 1) := fun j => PadicInt.toZModPow 1 (x j)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (B : AbelianVariety K)
  (E : LayerCoordinates p N B.Points)

theorem reduce84_surj (p : ℕ) [Fact p.Prime] :
    Function.Surjective (reduce84 (N := N) p) := by
  intro y
  refine ⟨fun j => ((y j).val : ℤ_[p]), ?_⟩
  funext j
  change PadicInt.toZModPow 1 ((y j).val : ℤ_[p]) = y j
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem reduce84_basis (x : geometricTate B p) :
    reduce84 p (geometricBasis27 B E x) =
      E.coord 1 (by decide) (component (forgetPrimary27 B x) 1) := by
  funext j
  exact tateCoord_spec E (forgetPrimary27 B x) 1 (by decide) j

theorem reduce84_kernel (x : geometricTate B p) :
    reduce84 p (geometricBasis27 B E x) = 0 ↔ (x.val 1).val = 0 := by
  rw [reduce84_basis]
  constructor
  · intro h
    have hz : component (forgetPrimary27 B x) 1 = 0 :=
      (E.coord 1 (by decide)).injective (h.trans (map_zero _).symm)
    exact congrArg (fun z : killedBy B.Points p 1 => z.val) hz
  · intro h
    have hz : component (forgetPrimary27 B x) 1 = 0 := Subtype.ext h
    rw [hz, map_zero]

theorem reduce84_pair {Y : Type*}
    (pair : (N → ZMod (p ^ 1)) → (N → ZMod (p ^ 1)) → Y)
    (x y : geometricTate B p) :
    pair (reduce84 p (geometricBasis27 B E x)) (reduce84 p (geometricBasis27 B E y)) =
      pair (E.coord 1 (by decide) (component (forgetPrimary27 B x) 1))
        (E.coord 1 (by decide) (component (forgetPrimary27 B y) 1)) := by
  rw [reduce84_basis, reduce84_basis]

end Q473Plus
