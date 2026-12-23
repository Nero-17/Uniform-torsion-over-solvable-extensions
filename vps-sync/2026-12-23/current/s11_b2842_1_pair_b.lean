import Mathlib

noncomputable section
namespace Q473.DifferentialExpansion2842
open scoped TensorProduct
open Set Submodule

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] (n m : ℕ)

abbrev Forms : Type _ := ↥(ExteriorAlgebra.exteriorPower A n (KaehlerDifferential K A))

def basic (v : Fin n → A) : Forms K A n :=
  exteriorPower.ιMulti A n (fun i => KaehlerDifferential.D K A (v i))

theorem basic_span : span A (range (basic K A n)) = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span A n (KaehlerDifferential K A)
    (KaehlerDifferential.span_range_derivation K A)]
  apply span_mono
  rintro _ ⟨v, hv, rfl⟩
  have h : ∀ i, ∃ a, KaehlerDifferential.D K A a = v i :=
    fun i => hv (mem_range_self i)
  choose f hf using h
  exact ⟨f, congrArg (fun u : Fin n → KaehlerDifferential K A => exteriorPower.ιMulti A n u) (funext hf)⟩

theorem expansion (x : PiTensorProduct A (fun _ : Fin m => Forms K A n)) :
    ∃ c : (Fin m → Fin n → A) →₀ A,
      (c.sum fun v a => a • PiTensorProduct.tprod A (s := fun _ : Fin m => Forms K A n)
        (fun i : Fin m => basic K A n (v i))) = x := by
  refine (Finsupp.mem_span_range_iff_exists_finsupp (R := A)
    (v := fun v : Fin m → Fin n → A => PiTensorProduct.tprod A (s := fun _ : Fin m => Forms K A n)
      (fun i : Fin m => basic K A n (v i))) (x := x)).mp ?_
  rw [PiTensorProduct.submodule_span_eq_top
    (R := A) (ι := Fin m) (M := fun _ => Forms K A n) (γ := fun _ => Fin n → A)
    (g := fun ⦃_⦄ => basic K A n) (fun _ => basic_span K A n)]
  simp

end Q473.DifferentialExpansion2842
