import A7
import TateGeo127

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Q473Plus.Cad.LevelThree

def incl66B7 (M : Type) [AddCommGroup M] (p n : ℕ)
    (x : ↥(division M (p^n))) : ↥(division M (p^(n+1))) :=
  ⟨x.val, by
    change p^(n+1) • x.val = 0
    rw [pow_succ', mul_smul, show p^n • x.val = 0 from x.property, smul_zero]⟩

theorem link66B7 (M : Type) [AddCommGroup M] (p n : ℕ)
    (x : ↥(division M (p^(n+1)))) :
    incl66B7 M p n (down76 p n x) = p • x := Subtype.ext rfl

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}
    (P : BinaryProduct A B) (W : FinitePower P.variety 4) (p : ℕ)
    (b : ∀ n : ℕ, ↥(division A.Points (p^n)) →+
      ↥(division B.Points (p^n)) →+ Additive (rootsOfUnity (p^n) L))
    (slot : ∀ n x z, geo89Incl L (p^(n+1)) (b (n+1) x (incl66B7 B.Points p n z)) =
      geo89Incl L (p^n) (b n (down76 p n x) z))

include slot in
theorem product66B7 (n : ℕ) (x y : ↥(division W.variety.Points (p^(n+1)))) :
    geo72Pair P W (p^n) (b n) (down76 p n x) (down76 p n y) =
      rootDown91 p n (geo72Pair P W (p^(n+1)) (b (n+1)) x y) :=
  geo127_product P W p b (incl66B7 B.Points p) slot (link66B7 B.Points p)
    (coords65A7 P W p) n x y

variable {E : Type} [Field E] [NumberField K] [NumberField E] [Algebra K E]
    (U : PullbackModel W.variety (residueSpecMap K E))

theorem coords66B7 (n : ℕ) (x : ↥(division U.variety.Points (p^(n+1)))) (j : Fin 4) :
    geo61Division P W (p^n) (residueLevel138 U (p^n) (down76 p n x)) j =
      (down76 p n (geo61Division P W (p^(n+1)) (residueLevel138 U (p^(n+1)) x) j).1,
       down76 p n (geo61Division P W (p^(n+1)) (residueLevel138 U (p^(n+1)) x) j).2) := by
  rw [residue65A7, coords65A7]

include slot in
theorem residuePair66B7 (n : ℕ) (x y : ↥(division U.variety.Points (p^(n+1)))) :
    geo72Pair P W (p^n) (b n) (residueLevel138 U (p^n) (down76 p n x))
      (residueLevel138 U (p^n) (down76 p n y)) =
      rootDown91 p n (geo72Pair P W (p^(n+1)) (b (n+1))
        (residueLevel138 U (p^(n+1)) x) (residueLevel138 U (p^(n+1)) y)) := by
  rw [residue65A7, residue65A7]
  exact product66B7 P W p b slot n _ _

end Q473Plus
