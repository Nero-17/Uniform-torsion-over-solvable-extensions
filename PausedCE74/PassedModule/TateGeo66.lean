import TateGeo55
import TateGeo44

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.ITateProd Q473Plus.Cad.LevelThree
open Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L]
  (E : IntermediateField K (AlgebraicClosure K)) (e : L ≃+* E)
  (A : AbelianVariety L) (B : AbelianVariety K)
  (u : A.Points ≃+ B.Points) (p : ℕ)

def division66 (n : ℕ) (x : division A.Points (p^n)) :
    division B.Points (p^n) :=
  ⟨u x.val, by
    change p^n • u x.val = 0
    rw [← map_nsmul, show p^n • x.val = 0 from x.property, map_zero]⟩

def step66 {M : Type} [AddCommGroup M] (n : ℕ)
    (x : division M (p^(n+1))) : division M (p^n) :=
  ⟨p • x.val, by
    change p^n • (p • x.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩

theorem division66_step (n : ℕ) (x : division A.Points (p^(n+1))) :
    step66 p n (division66 A B u p (n+1) x) =
      division66 A B u p n (step66 p n x) :=
  Subtype.ext (map_nsmul u p x.val).symm

variable (hu : ∀ (s : Gal L) (x : A.Points),
  u (s • x) = (show Gal K from (restriction26 E (gal20 e s)).val) • u x)

include hu in
theorem division66_action (n : ℕ) (s : Gal L) (x : division A.Points (p^n)) :
    u (s • x.val) = (show Gal K from (restriction26 E (gal20 e s)).val) • (division66 A B u p n x).val :=
  hu s x.val

include hu in
theorem tower66_action [Fact p.Prime] (s : Gal L) (x : geometricTate A p) :
    geo44Tower A B u p (primaryGaloisRep A p s x) =
      primaryGaloisRep B p (restriction26 E (gal20 e s)).val (geo44Tower A B u p x) := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact hu s (x.val n).val

end Q473Plus

