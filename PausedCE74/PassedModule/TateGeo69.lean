import TateGeo58
import TateGeo48
import TateGeo44
import TateGeo27

namespace Q473Plus
open Q473.Main Q473.Fields Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473Plus.Cad.LevelThree Q473.ITateProd Matrix Q473Plus.Effect.RankTables

variable {p g d : ℕ} [Fact p.Prime]
local notation "Idx69" => FourPairs (Fin (2*g))
local notation "Ambient69" => Matrix.GeneralLinearGroup Idx69 ℤ_[p]

theorem integralTypes_of_common_basis69
    (analytic : GeometricUniformisation)
    (B F : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (product : ∀ i : Member g d,
      ∃ w : (Idx69 → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate (F i) p,
        ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i (B i) (dim i)) s).val *ᵥ x) =
          primaryGaloisRep (F i) p s (w x))
    (S : Set (Subgroup Ambient69)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ (D : AbelianVariety K) (coord : LayerCoordinates p Idx69 D.Points),
          Continuous (LayerCoordinates.representation (Gal K) coord) ∧
          (LayerCoordinates.representation (Gal K) coord).range ∈ S ∧
          ∃ (e : i.K ≃+* E) (C : AbelianVariety E)
            (u : (F i).Points ≃+ C.Points) (v : C.Points ≃+ D.Points)
            (basis : LayerCoordinates p Idx69 C.Points),
            (∀ (s : Gal i.K) (x : (F i).Points), u (s • x) = gal20 e s • u x) ∧
            (∀ (t : Gal E) (x : C.Points), v (t • x) = (show Gal K from (restriction26 E t).val) • v x) ∧
            ∀ y, geometricBasis27 C basis y =
              geometricBasis27 D coord (geo44Tower C D v p y)) :
    IntegralTypes g d p := by
  apply integralTypes_of_point_fibres58 analytic B F dim product S fin
  intro i
  obtain ⟨K, k, nf, E, fd, deg, D, coord, cont, mem, e, C, u, v, basis, hu, hv, same⟩ :=
    fibres i
  refine ⟨K, k, nf, E, fd, deg, LayerCoordinates.representation (Gal K) coord,
    cont, mem, e, C, u, basis, hu, ?_⟩
  intro t
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  have action (y : geometricTate C p) :
      (LayerCoordinates.representation (Gal E) basis t).val *ᵥ geometricBasis27 C basis y =
      (LayerCoordinates.representation (Gal K) coord (restriction26 E t).val).val *ᵥ
        geometricBasis27 C basis y := by
    have h : (LayerCoordinates.representation (Gal E) basis t).val *ᵥ
        geometricBasis27 C basis y = geometricBasis27 C basis (primaryGaloisRep C p t y) :=
      tateCoord_action basis t (forgetPrimary27 C y)
        (forgetPrimary27 C (primaryGaloisRep C p t y)) (fun _ => rfl)
    rw [h, same, same]
    symm
    exact tateCoord_action coord (show Gal K from (restriction26 E t).val)
      (forgetPrimary27 D (geo44Tower C D v p y))
      (forgetPrimary27 D (geo44Tower C D v p (primaryGaloisRep C p t y)))
      (fun n => (hv t (y.val n).val).symm)
  simpa only [LinearEquiv.apply_symm_apply] using!
    action ((geometricBasis27 C basis).symm (Pi.single j 1))

end Q473Plus


