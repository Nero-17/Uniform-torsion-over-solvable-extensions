import ExpDepth69
import OrderedDepth67

namespace Q473Plus.Lie.Grid.Model
open NormedSpace
variable {p d : ℕ} [Fact p.Prime] {T : Type*}
  [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem pair_error69 (f : M →+* T) (cont : Continuous f) (inj : Function.Injective f)
    (H : Subgroup Mˣ) (ℓ : Mˣ → M)
    (deep : ∀ g ∈ H, ∃ x : M, ℓ g = (p : ℤ_[p])^2 • x)
    (inv : ∀ g ∈ H, exp (f (ℓ g)) = f (g : M))
    (a : ℕ) (ha : 1 ≤ a) (u : Mˣ) (hu : u ∈ H) (v : Mˣ) (hv : v ∈ H)
    (du : ∃ x, ℓ u = (p : ℤ_[p])^(2*a) • x)
    (dv : ∃ x, ℓ v = (p : ℤ_[p])^(2*a) • x) :
    ∃ z, ℓ (u*v) - (ℓ u + ℓ v) = (p : ℤ_[p])^(4*a-1) • z := by
  have rem (g : Mˣ) (hg : g ∈ H) (n : ℕ) (hn : 2 ≤ n)
      (h : ∃ x, ℓ g = (p : ℤ_[p])^n • x) :
      ∃ y, (g : M) - (1 + ℓ g) = (p : ℤ_[p])^(2*n-1) • y := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := exp_depth69 f cont n hn x
    refine ⟨y, inj ?_⟩
    rw [map_sub, map_add, map_one, ← inv g hg, hx]
    exact hy
  have factor (g : Mˣ) (hg : g ∈ H) (h : ∃ x, ℓ g = (p : ℤ_[p])^(2*a) • x) :
      ∃ x y : M, (g : M) - 1 = (p : ℤ_[p])^(2*a) • x ∧
        (g : M) - (1 + ℓ g) = (p : ℤ_[p])^(4*a-1) • y := by
    obtain ⟨y,hy⟩ := rem g hg (2*a) (by omega) h
    rw [show 2*(2*a)-1 = 4*a-1 by omega] at hy
    obtain ⟨x,hx⟩ := h
    refine ⟨x + (p : ℤ_[p])^(4*a-1-2*a) • y,y,?_,hy⟩
    rw [smul_add, smul_smul, ← pow_add, show 2*a+(4*a-1-2*a) = 4*a-1 by omega, ← hx, ← hy]
    abel
  obtain ⟨x,r,hx,hr⟩ := factor u hu du
  obtain ⟨y,s,hy,hs⟩ := factor v hv dv
  have prod : (↑(u*v) : M) - 1 = (p : ℤ_[p])^(2*a) •
      (x * (v : M) + y) := by
    rw [smul_add, ← Matrix.smul_mul, ← hx, ← hy, Units.val_mul, sub_mul, one_mul]
    abel
  have lift (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 2*a) :
      ∃ z, ℓ (u*v) = (p : ℤ_[p])^n • z := by
    induction n, hn using Nat.le_induction with
    | base => exact deep _ (H.mul_mem hu hv)
    | succ n hn ih =>
      obtain ⟨z,hz⟩ := rem _ (H.mul_mem hu hv) n hn (ih (by omega))
      refine ⟨(p : ℤ_[p])^(2*a-(n+1)) • (x * (v : M) + y) -
        (p : ℤ_[p])^(2*n-1-(n+1)) • z, ?_⟩
      rw [smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add,
        Nat.add_sub_of_le hn', Nat.add_sub_of_le (show n+1 ≤ 2*n-1 by omega), ← prod, ← hz]
      abel
  obtain ⟨z,hz⟩ := rem _ (H.mul_mem hu hv) (2*a) (by omega) (lift _ (by omega) le_rfl)
  rw [show 2*(2*a)-1 = 4*a-1 by omega] at hz
  have cross : ((u : M)-1) * ((v : M)-1) = (p : ℤ_[p])^(4*a-1) • ((p : ℤ_[p]) • (x*y)) := by
    rw [hx,hy,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,← pow_add,
      ← pow_succ, show 4*a-1+1 = 2*a+2*a by omega]
  refine ⟨r + s + (p : ℤ_[p]) • (x*y) - z, ?_⟩
  rw [smul_sub, smul_add, smul_add, ← hr, ← hs, ← cross, ← hz, Units.val_mul,
    sub_mul, mul_sub, one_mul, mul_one]
  abel

end Q473Plus.Lie.Grid.Model
