import Mathlib
import s10_2435_dense_restriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Q473.CE74.Dense2435
noncomputable section
namespace Q473.CE74.Section889
universe u
theorem weights {R : Type*} [CommRing R] (a b : ℕ) (h k : Rˣ)
    (s x : R) (g : Fin a → R) :
    (↑(k^a*h⁻¹) * s) * (↑h * x) * (∏ t, (↑(h^b*k⁻¹) * g t)) =
      (↑(h^(a*b)) : R) * (s*x*∏ t, g t) := by
  have e : k^a*h⁻¹*h*(h^b*k⁻¹)^a = h^(a*b) := by
    rw [Nat.mul_comm a b, pow_mul, mul_pow]
    simp only [mul_assoc, inv_mul_cancel, one_mul, inv_pow]
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← e]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ring

variable {X : Scheme.{u}} {I L J : Type u} {U : J → X.Opens}
  {S H T P : SheafOfModules.{u} X.ringCatSheaf}

def coord {M : SheafOfModules.{u} X.ringCatSheaf} (F : Frames U M)
    (x : sec M ⊤) (j : J) := F.coeff j _ le_rfl (res M le_top x)

def changeBy {M : SheafOfModules.{u} X.ringCatSheaf} (F : Frames U M)
    (j l : J) (r : Γ(X, U j ⊓ U l)ˣ) : Prop :=
  ∀ z : sec M (U j ⊓ U l), F.coeff j _ inf_le_left z =
    ↑r * F.coeff l _ inf_le_right z

theorem overlap {M : SheafOfModules.{u} X.ringCatSheaf} (F : Frames U M)
    (j l : J) (r : Γ(X, U j ⊓ U l)ˣ) (e : changeBy F j l r) (x : sec M ⊤) :
    X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U l ≤ U j)).op (coord F x j) =
    ↑r * X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op (coord F x l) := by
  unfold coord
  have t {V W : X.Opens} (b : W ≤ V) :
      res M b (res M (le_top : V ≤ ⊤) x) = res M le_top x :=
    (M.val.map_comp_apply (homOfLE (le_top : V ≤ ⊤)).op (homOfLE b).op x).symm
  rw [F.nat, F.nat, t, t]
  exact e _

theorem product (a b : ℕ) (A : Frames U S) (B : Frames U H)
    (C : Frames U T) (D : Frames U P)
    (frames : ∀ j l, ∃ h k : Γ(X, U j ⊓ U l)ˣ, changeBy A j l (k^a*h⁻¹) ∧
      changeBy B j l h ∧ changeBy C j l (h^b*k⁻¹) ∧ changeBy D j l (h^(a*b)))
    (s : sec S ⊤) (x : I → sec H ⊤) (g : L → sec T ⊤) (i : I) (w : Fin a → L) :
    ∃ z : sec P ⊤, ∀ j, coord D z j =
      coord A s j * coord B (x i) j * ∏ t, coord C (g (w t)) j := by
  let f := fun j => coord A s j * coord B (x i) j * ∏ t, coord C (g (w t)) j
  let y := fun j => (D.coeff j (U j) le_rfl).symm (f j)
  let E : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨P.val.presheaf, P.isSheaf⟩
  have glue : ∃! z : sec P ⊤, ∀ j, res P (le_top : U j ≤ ⊤) z = y j := by
    apply E.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) (by rw [D.cover]) y
    intro j l
    obtain ⟨h,k,eA,eB,eC,eD⟩ := frames j l
    change res P (inf_le_left : U j ⊓ U l ≤ U j) (y j) = res P inf_le_right (y l)
    apply (D.coeff j _ inf_le_left).injective
    rw [eD (res P inf_le_right (y l)), ← D.nat j (U j) _ le_rfl inf_le_left, ← D.nat l (U l) _ le_rfl inf_le_right]
    simp only [y, Equiv.apply_symm_apply, f, map_mul, map_prod,
      overlap A j l _ eA, overlap B j l _ eB, overlap C j l _ eC]
    let ρ := X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U l ≤ U l)).op
    exact weights a b h k (ρ (coord A s l)) (ρ (coord B (x i) l))
      (fun t => ρ (coord C (g (w t)) l))
  obtain ⟨z,hz⟩ := glue.exists
  exact ⟨z, fun j => by unfold coord; rw [hz]; exact Equiv.apply_symm_apply _ _⟩

theorem ratio {F : Type*} [Field F] (a b : ℕ) (j : J) (D : Frames U P)
    (z : sec P ⊤) (ev : Γ(X, U j) →+* F) (h k : Fˣ)
    (s x : F) (g : Fin a → F)
    (e : ev (coord D z j) = (↑(k^a*h⁻¹) * s) * (↑h * x) *
      ∏ t, (↑(h^b*k⁻¹) * g t)) :
    ev (coord D z j) = s*x*(∏ t, g t) / (↑(h⁻¹) : F)^(a*b) := by
  rw [e, weights, div_eq_mul_inv, ← Units.val_pow_eq_pow_val, inv_pow,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]

theorem extend [IsIntegral X] (D : Frames U P) (j : J) [Nonempty (U j)]
    (z v : sec P ⊤) (e : coord D z j = coord D v j) : z = v :=
  restrictNonempty D (le_top : U j ≤ ⊤) ((D.coeff j _ le_rfl).injective e)
end Q473.CE74.Section889
