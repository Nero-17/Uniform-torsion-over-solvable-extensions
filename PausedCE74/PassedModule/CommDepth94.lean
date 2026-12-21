import CommError69
import ExpLift73
namespace Q473Plus.Lie.Grid.Model
open NormedSpace Q473Plus.Lie.Nearby
open scoped Matrix.Norms.Operator
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]
theorem comm_depth94 (a : ℕ) (ha : 2 ≤ a) (u v : Mˣ) (X Y Z : M)
    (hu : exp (qpMatrix66 p d ((p : ℤ_[p])^a • X)) = qpMatrix66 p d u.val)
    (hv : exp (qpMatrix66 p d ((p : ℤ_[p])^a • Y)) = qpMatrix66 p d v.val)
    (deep : ∃ z, Z = (p : ℤ_[p])^2 • z)
    (inv : exp (qpMatrix66 p d Z) = qpMatrix66 p d (u*v*u⁻¹*v⁻¹).val) :
    ∃ z, Z = (p : ℤ_[p])^(2*a) • z := by
  obtain ⟨b,hb⟩ := exp_unit_lift73 a ha X u hu
  obtain ⟨c,hc⟩ := exp_unit_lift73 a ha Y v hv
  obtain ⟨r,hr⟩ := comm_error69 (p : ℤ_[p]) a u v _ _ hb hc
  have raw : ∃ t : M, (u*v*u⁻¹*v⁻¹).val - 1 = (p : ℤ_[p])^(2*a) • t := by
    rw [sub_eq_iff_eq_add.mp hr]
    refine ⟨(p : ℤ_[p])^(3*a-1-2*a) • r +
      ((X + (p : ℤ_[p])^(a-1) • b)*(Y + (p : ℤ_[p])^(a-1) • c) -
       (Y + (p : ℤ_[p])^(a-1) • c)*(X + (p : ℤ_[p])^(a-1) • b)), ?_⟩
    rw [smul_add, smul_smul, ← pow_add, show 2*a+(3*a-1-2*a) = 3*a-1 by omega]
  obtain ⟨t,ht⟩ := raw
  have lift (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 2*a) :
      ∃ z, Z = (p : ℤ_[p])^n • z := by
    induction n, hn using Nat.le_induction with
    | base => exact deep
    | succ n hn ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      obtain ⟨z,hz⟩ := exp_lift73 n hn x (u*v*u⁻¹*v⁻¹).val (by rw [← hx]; exact inv)
      rw [← hx] at hz
      refine ⟨(p : ℤ_[p])^(2*a-(n+1)) • t - (p : ℤ_[p])^(2*n-1-(n+1)) • z, ?_⟩
      rw [smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add,
        Nat.add_sub_of_le hn', Nat.add_sub_of_le (show n+1 ≤ 2*n-1 by omega), ← ht, ← hz]
      abel
  exact lift _ (by omega) le_rfl
end Q473Plus.Lie.Grid.Model
