import Tate72D3
import TateGeo93

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge
open Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] {A B : AbelianVariety K}

noncomputable def restrict76E3 (X : AbelianVariety K) (σ : Field.absoluteGaloisGroup K) :
    ↥(division X.Points 3) →+ ↥(division X.Points 3) where
  toFun x := ⟨σ • x.val, by
    change (3 : ℕ) • (σ • x.val) = 0
    rw [← smul_comm σ (3 : ℕ), show (3 : ℕ) • x.val = 0 from x.property, smul_zero]⟩
  map_zero' := Subtype.ext (smul_zero σ)
  map_add' x y := Subtype.ext (smul_add σ x.val y.val)

variable (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  {r s : ℕ}
  (eA : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
  (eB : (Fin r → ZMod 3) ≃+ ↥(division B.Points 3))
  (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)
  (left : ∀ a, (∀ d, b a d = 0) → a = 0)
  (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))

include eA eB l left in
theorem matrix76E3 (σ τ : Field.absoluteGaloisGroup K) :
    (∀ x : division W.variety.Points 3, σ • x.val = τ • x.val) ↔
    ∀ i j : Fin s,
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety σ (e (Pi.single i 1))) (e (Pi.single j 1))) =
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety τ (e (Pi.single i 1))) (e (Pi.single j 1))) := by
  constructor
  · intro h i j
    have he : restrict76E3 W.variety σ (e (Pi.single i 1)) =
        restrict76E3 W.variety τ (e (Pi.single i 1)) := Subtype.ext (h _)
    rw [he]
  · intro h x
    have he := hom72D3 P W b eA eB l left e
      (restrict76E3 W.variety σ) (restrict76E3 W.variety τ)
      (fun i j => geo89Incl_injective (L := AlgebraicClosure K) 3 (h i j))
    exact congrArg Subtype.val (DFunLike.congr_fun he x)

end Q473Plus.Effect.RankTables
