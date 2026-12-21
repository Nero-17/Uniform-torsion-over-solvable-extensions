import TateGeo140
import TateGeo61
import TateGeo76

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}

def down65A7 {M : Type} [AddCommGroup M] (p n d : ℕ)
    (x : ↥(division M (p^(n+d)))) : ↥(division M (p^n)) :=
  ⟨p^d • x.val, by
    change p^n • p^d • x.val = 0
    rw [← mul_smul, ← pow_add]
    exact x.property⟩

theorem down65A7_succ {M : Type} [AddCommGroup M] (p n d : ℕ)
    (x : ↥(division M (p^(n+d+1)))) :
    down65A7 p n (d+1) x = down65A7 p n d (down76 p (n+d) x) := by
  apply Subtype.ext
  change p^(d+1) • x.val = p^d • p • x.val
  rw [pow_succ, mul_smul]

variable (P : BinaryProduct A B) (W : FinitePower P.variety 4)

theorem product65A7 (p n d : ℕ) (x : ↥(division W.variety.Points (p^(n+d))))
    (j : Fin 4) :
    geo61Division P W (p^n) (down65A7 p n d x) j =
      (down65A7 p n d (geo61Division P W (p^(n+d)) x j).1,
       down65A7 p n d (geo61Division P W (p^(n+d)) x j).2) := by
  have h := map_nsmul (geo40Product P W) (p^d) x.val
  exact Prod.ext (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).1) h))
    (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).2) h))

theorem coords65A7 (p n : ℕ) (x : ↥(division W.variety.Points (p^(n+1))))
    (j : Fin 4) :
    geo61Division P W (p^n) (down76 p n x) j =
      (down76 p n (geo61Division P W (p^(n+1)) x j).1,
       down76 p n (geo61Division P W (p^(n+1)) x j).2) := by
  have h := map_nsmul (geo40Product P W) p x.val
  exact Prod.ext (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).1) h))
    (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).2) h))

variable [NumberField K] [NumberField L] [Algebra K L]
    (U : PullbackModel A (residueSpecMap K L))

theorem residue65A7 (p n : ℕ) (x : ↥(division U.variety.Points (p^(n+1)))) :
    residueLevel138 U (p^n) (down76 p n x) =
      down76 p n (residueLevel138 U (p^(n+1)) x) := by
  apply Subtype.ext
  exact (residueTransition138 U (p^n) (p^(n+1)) p (down76 p n x) x).2 rfl

theorem system65A7 (p : ℕ)
    (x : {z : (n : ℕ) → ↥(division U.variety.Points (p^n)) //
      ∀ n, (z n).val = p • (z (n+1)).val}) (n d : ℕ) :
    (compatibleResidue140 U p x).val n =
      down65A7 p n d ((compatibleResidue140 U p x).val (n+d)) := by
  induction d with
  | zero =>
    apply Subtype.ext
    change ((compatibleResidue140 U p x).val n).val =
      p^0 • ((compatibleResidue140 U p x).val n).val
    rw [pow_zero, one_smul]
  | succ d ih =>
    have h : (compatibleResidue140 U p x).val (n+d) =
        down76 p (n+d) ((compatibleResidue140 U p x).val (n+d+1)) :=
      Subtype.ext ((compatibleResidue140 U p x).property (n+d))
    exact ih.trans ((congrArg (down65A7 p n d) h).trans
      (down65A7_succ p n d _).symm)

end Q473Plus
