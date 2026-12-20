import IImageGalois
import Q473.PrimeBridge.Lift

namespace Q473Plus
open Q473.Main Q473.Variety Q473.ITateProd Q473.PrimeBridge
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

noncomputable def torsionPoint46 (A : AbelianVariety K) (n : ℕ) :
    geometricTate A p →+ ↥(division A.Points (p^n)) where
  toFun x := ⟨(x.val n).val, by
    have h := killedLevel x n
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
    change p^n • (x.val n).val = 0
    exact congrArg Subtype.val h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem torsionPoint46_scalar (A : AbelianVariety K) (n : ℕ)
    (c : ℤ_[p]) (x : geometricTate A p) :
    torsionPoint46 A n (c • x) =
      (PadicInt.toZModPow n c).val • torsionPoint46 A n x := by
  apply Subtype.ext
  exact congrArg (fun z : ↥(primary p A.Points) => z.val) (scalarLevel c x n)

theorem geometric_weil_limit46 (A B : AbelianVariety K)
    (pair : ∀ n : ℕ, ↥(division A.Points (p^n)) →+
      ↥(division B.Points (p^n)) →+ ZMod (p^n))
    (χ : Field.absoluteGaloisGroup K →* ℤ_[p]ˣ)
    (compat : ∀ m n : ℕ, 0 < m → ∀ h : m ≤ n,
      ∀ (x : geometricTate A p) (y : geometricTate B p),
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
        (pair n (torsionPoint46 A n x) (torsionPoint46 B n y)) =
        pair m (torsionPoint46 A m x) (torsionPoint46 B m y))
    (equiv : ∀ n : ℕ, 0 < n → ∀ s (x : geometricTate A p) (y : geometricTate B p),
      pair n (torsionPoint46 A n (primaryGaloisRep A p s x))
        (torsionPoint46 B n (primaryGaloisRep B p s y)) =
      PadicInt.toZModPow n (χ s).val *
        pair n (torsionPoint46 A n x) (torsionPoint46 B n y)) :
    ∃ w : geometricTate A p →ₗ[ℤ_[p]] geometricTate B p →ₗ[ℤ_[p]] ℤ_[p],
      (∀ x y n, 0 < n → PadicInt.toZModPow n (w x y) =
        pair n (torsionPoint46 A n x) (torsionPoint46 B n y)) ∧
      ∀ s x y, w (primaryGaloisRep A p s x) (primaryGaloisRep B p s y) =
        (χ s).val * w x y := by
  have lift (x : geometricTate A p) (y : geometricTate B p) :=
    (existsUnique_padic_lift (p := p)
      (fun n _ => pair n (torsionPoint46 A n x) (torsionPoint46 B n y))
      (fun m n hm h => compat m n hm h x y)).exists
  choose f hf using lift
  let row (x : geometricTate A p) : geometricTate B p →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := f x
      map_add' := by
        intro y z
        apply padic_ext_positive
        intro n hn
        rw [hf _ _ n hn, map_add, map_add, map_add, hf _ _ n hn, hf _ _ n hn]
      map_smul' := by
        intro c y
        change f x (c • y) = c * f x y
        apply padic_ext_positive
        intro n hn
        rw [hf _ _ n hn, torsionPoint46_scalar, map_nsmul, nsmul_eq_mul,
          ZMod.natCast_zmod_val, map_mul, hf _ _ n hn] }
  let w : geometricTate A p →ₗ[ℤ_[p]] geometricTate B p →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := row
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change f (x + z) y = f x y + f z y
        apply padic_ext_positive
        intro n hn
        rw [hf _ _ n hn, map_add, map_add, AddMonoidHom.add_apply,
          map_add, hf _ _ n hn, hf _ _ n hn]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro y
        change f (c • x) y = c * f x y
        apply padic_ext_positive
        intro n hn
        rw [hf _ _ n hn, torsionPoint46_scalar, map_nsmul,
          AddMonoidHom.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val,
          map_mul, hf _ _ n hn] }
  refine ⟨w, hf, ?_⟩
  intro s x y
  change f _ _ = (χ s).val * f x y
  apply padic_ext_positive
  intro n hn
  rw [hf _ _ n hn, map_mul, hf _ _ n hn, equiv n hn]

end Q473Plus

