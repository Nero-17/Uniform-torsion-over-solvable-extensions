import Q473VolumeHyperplaneDiff
open Filter Module
namespace Q473Plus.Cad

def CechLiftable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (res : V →ₗ[ℂ] W) : Prop :=
  ∃ (A B C D : Type) (_ : AddCommGroup A) (_ : AddCommGroup B)
    (_ : AddCommGroup C) (_ : AddCommGroup D),
    ∃ (a : A →+ B) (b : B →+ C) (d : D →+ B) (f : A →+ D)
      (q : D →+ W) (v : V →+ D),
      (∀ z, q (v z) = res z) ∧
      (∀ y, ∃ z, q z = y) ∧
      (∀ t, q (f t) = 0) ∧
      (∀ t, d (f t) = a t) ∧
      (∀ z, b (d z) = 0) ∧
      (∀ c, b c = 0 → ∃ t, a t = c) ∧
      (∀ z, d z = 0 → ∃ s, v s = z)

theorem cech_lift_surjective {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (res : V →ₗ[ℂ] W) (H : CechLiftable res) :
    Function.Surjective res := by
  obtain ⟨A,B,C,D,gA,gB,gC,gD,a,b,d,f,q,v,compat,lift,zero,square,closed,vanish,glue⟩ := H
  intro y
  obtain ⟨z,hz⟩ := lift y
  obtain ⟨t,ht⟩ := vanish (d z) (closed z)
  have hd : d (z - f t) = 0 := by rw [map_sub, square, ht, sub_self]
  obtain ⟨s,hs⟩ := glue _ hd
  exact ⟨s, by rw [← compat, hs, map_sub, zero, sub_zero, hz]⟩

theorem hyperplane_cech_chain (r : ℕ)
    (S : ℕ → ℕ → Type) [∀ i k, AddCommGroup (S i k)]
    [∀ i k, Module ℂ (S i k)] [∀ i k, FiniteDimensional ℂ (S i k)]
    (data : ∀ i < r, ∀ᶠ k in atTop,
      ∃ (mul : S i k →ₗ[ℂ] S i (k+1)) (res : S i (k+1) →ₗ[ℂ] S (i+1) (k+1)),
        Function.Injective mul ∧ LinearMap.range mul = LinearMap.ker res ∧ CechLiftable res)
    (p : ℕ → Polynomial ℝ)
    (hilb : ∀ i ≤ r, ∀ᶠ k in atTop, (finrank ℂ (S i k) : ℝ) = (p i).eval (k : ℝ)) :
    ∀ i < r, ∀ᶠ k : ℕ in atTop, (p i).eval ((k : ℝ)+1) - (p i).eval (k : ℝ) =
      (p (i+1)).eval ((k : ℝ)+1) := by
  refine hyperplane_polynomial_chain r S ?_ p hilb
  intro i hi
  filter_upwards [data i hi] with k hk
  obtain ⟨mul, res, inj, mid, H⟩ := hk
  exact ⟨mul, res, inj, mid, cech_lift_surjective res H⟩
end Q473Plus.Cad
