import Mathlib

open scoped TensorProduct

namespace Q473.CountBridge

noncomputable section

universe u v

/-- For dominant maps of characteristic-zero function fields, the differential
stays injective after extending scalars to the larger field. -/
theorem cotangent_pullback_injective (k K F : Type u) [Field k] [Field K] [Field F]
    [CharZero K] [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F] :
    Function.Injective (KaehlerDifferential.mapBaseChange k K F) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth K F :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  have : Subsingleton (Algebra.H1Cotangent K F) :=
    Algebra.FormallySmooth.subsingleton_h1Cotangent
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k K F x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

section Alternating

variable (F : Type u) [Field F] (n : ℕ) (D : Type v) [AddCommGroup D] [Module F D]

/-- The natural antisymmetrization from exterior forms to tensor powers. -/
def alternatingTensor : (⋀[F]^n D) →ₗ[F] (⨂[F]^n D) :=
  exteriorPower.alternatingMapLinearEquiv
    (MultilinearMap.alternatization (PiTensorProduct.tprod F))

/-- Projection to the exterior power after antisymmetrizing multiplies by n!. -/
theorem project_alternatingTensor :
    (PiTensorProduct.lift (exteriorPower.ιMulti F n (M := D)).toMultilinearMap).comp
      (alternatingTensor F n D) =
      n.factorial • (LinearMap.id : (⋀[F]^n D) →ₗ[F] (⋀[F]^n D)) := by
  let q := PiTensorProduct.lift (exteriorPower.ιMulti F n (M := D)).toMultilinearMap
  have hq : q.compMultilinearMap (PiTensorProduct.tprod F) =
      (exteriorPower.ιMulti F n (M := D)).toMultilinearMap :=
    PiTensorProduct.lift.symm_apply_apply _
  change q.comp _ = _
  unfold alternatingTensor
  rw [← exteriorPower.alternatingMapLinearEquiv_comp,
    ← LinearMap.compMultilinearMap_alternatization, hq,
    AlternatingMap.coe_alternatization, Fintype.card_fin, map_nsmul,
    exteriorPower.alternatingMapLinearEquiv_ιMulti]

theorem alternatingTensor_injective [CharZero F] :
    Function.Injective (alternatingTensor F n D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have h := DFunLike.congr_fun (project_alternatingTensor F n D) a
  rw [LinearMap.comp_apply, ha, map_zero, LinearMap.smul_apply, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul F] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast n.factorial_ne_zero)

end Alternating

/-- Tensor products of injections over a field are injections. -/
theorem tensor_family_injective {F : Type u} [Field F] {ι : Type*}
    {M N : ι → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module F (N i)]
    (f : ∀ i, M i →ₗ[F] N i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (PiTensorProduct.map f) := by
  choose g hg using fun i =>
    (f i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf i))
  have hl : (PiTensorProduct.map g).comp (PiTensorProduct.map f) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp only [hg, PiTensorProduct.map_id]
  exact Function.LeftInverse.injective (g := PiTensorProduct.map g)
    (fun x => DFunLike.congr_fun hl x)

section Product

variable (k F : Type u) [Field k] [Field F] [CharZero F] [Algebra k F]
  {ι : Type v} (K : ι → Type u) [∀ i, Field (K i)] [∀ i, CharZero (K i)]
  [∀ i, Algebra k (K i)] [∀ i, Algebra (K i) F] [∀ i, IsScalarTower k (K i) F]

/-- The product of the top differential forms from the factors maps to the
cotangent tensor power, with its slots grouped by projection. -/
def cotangentTensorMap :
    (⨂[F] i, ⋀[F]^(Module.finrank (K i) Ω[K i⁄k]) (F ⊗[K i] Ω[K i⁄k])) →ₗ[F]
    (⨂[F] i, ⨂[F]^(Module.finrank (K i) Ω[K i⁄k]) Ω[F⁄k]) :=
  PiTensorProduct.map fun i =>
    (alternatingTensor F (Module.finrank (K i) Ω[K i⁄k]) Ω[F⁄k]).comp
      (exteriorPower.map _ (KaehlerDifferential.mapBaseChange k (K i) F))

theorem cotangentTensorMap_injective : Function.Injective (cotangentTensorMap k F K) := by
  apply tensor_family_injective
  intro i
  apply (alternatingTensor_injective F _ _).comp
  exact exteriorPower.map_injective_field (cotangent_pullback_injective k (K i) F)

variable [Fintype ι] [∀ i, FiniteDimensional (K i) Ω[K i⁄k]]

theorem cotangentTensorSource_finrank :
    Module.finrank F
      (⨂[F] i, ⋀[F]^(Module.finrank (K i) Ω[K i⁄k]) (F ⊗[K i] Ω[K i⁄k])) = 1 := by
  classical
  let M (i : ι) : Type u := ⋀[F]^(Module.finrank (K i) Ω[K i⁄k]) (F ⊗[K i] Ω[K i⁄k])
  have h (i : ι) : Module.finrank F (M i) = 1 := by
    unfold M
    rw [exteriorPower.finrank_eq, Module.finrank_baseChange, Nat.choose_self]
  let b := _root_.Basis.piTensorProduct (M := M)
    (κ := fun i => Fin (Module.finrank F (M i))) (fun i => Module.finBasis F (M i))
  exact (Module.finrank_eq_card_basis b).trans (by simp [Fintype.card_pi, h])

theorem cotangentTensorMap_ne_zero : cotangentTensorMap k F K ≠ 0 := by
  have h := cotangentTensorSource_finrank k F K
  intro he
  have hi := cotangentTensorMap_injective k F K
  have : Subsingleton
      (⨂[F] i, ⋀[F]^(Module.finrank (K i) Ω[K i⁄k]) (F ⊗[K i] Ω[K i⁄k])) :=
    ⟨fun a b => hi (by rw [he]; rfl)⟩
  rw [Module.finrank_zero_of_subsingleton] at h
  exact Nat.zero_ne_one h

end Product

end

end Q473.CountBridge
