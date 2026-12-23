import Mathlib
import s10_2557_tensor_line

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
namespace Q473.CE74.TensorLine
noncomputable section
universe u
variable {B : Scheme.{u}} {M N : B.Modules}

theorem regular_chart {U : B.Opens} [IsNoetherianRing Γ(B,U)]
    (s : ∀ V : B.Opens, V ≤ U → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V))
    (hs : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V),
      M.presheaf.map (homOfLE k).op (s V h 1) = s W (k.trans h) 1)
    (t : Γ(B,U) ≃ₗ[Γ(B,U)] Γ(N,U)) (r : Γ(B,U))
    (avoid : ∀ p ∈ associatedPrimes Γ(B,U) Γ(B,U), r ∉ p) :
    Function.Injective (pure M N U (s U le_rfl r)) := by
  have reg : IsSMulRegular Γ(B,U) r := by
    by_contra bad
    have h : r ∈ {a : Γ(B,U) | IsSMulRegular Γ(B,U) a}ᶜ := bad
    rw [← biUnion_associatedPrimes_eq_compl_regular] at h
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h
    obtain ⟨ha, hr⟩ := Set.mem_iUnion.mp hp
    exact avoid p ha hr
  intro x y h
  have eq : s U le_rfl r ⊗ₜ[Γ(B,U)] x = s U le_rfl r ⊗ₜ[Γ(B,U)] y :=
    (sectionTensorBijective N s hs).1 h
  have hr : s U le_rfl r = r • s U le_rfl 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hr, TensorProduct.smul_tmul, TensorProduct.smul_tmul] at eq
  have e : r • x = r • y := (chartEquiv (N := N) (s U le_rfl)).injective eq
  apply t.symm.injective
  apply reg
  simpa only [map_smul] using congrArg t.symm e

structure Frames (M N : B.Modules) (W : B.Opens) (ι : Type u) where
  U : ι → B.Opens
  sub : ∀ i, U i ≤ W
  cover : ∀ x ∈ W, ∃ i, x ∈ U i
  aff : ∀ i, IsAffineOpen (U i)
  noeth : ∀ i, IsNoetherianRing Γ(B,U i)
  s : ∀ i, ∀ V : B.Opens, V ≤ U i → Γ(B,V) ≃ₗ[Γ(B,V)] Γ(M,V)
  hs : ∀ i, ∀ {V V' : B.Opens} (h : V ≤ U i) (k : V' ≤ V),
    M.presheaf.map (homOfLE k).op (s i V h 1) = s i V' (k.trans h) 1
  t : ∀ i, Γ(B,U i) ≃ₗ[Γ(B,U i)] Γ(N,U i)

variable {W : B.Opens} {ι : Type u} (C : Frames M N W ι)

def coordinate (z : Γ(M,W)) (i : ι) : Γ(B,C.U i) :=
  (C.s i (C.U i) le_rfl).symm (M.presheaf.map (homOfLE (C.sub i)).op z)

def AssociatedIndex := Σ i : ι, ↥(associatedPrimes Γ(B,C.U i) Γ(B,C.U i))

theorem injective_on_opens (z : Γ(M,W))
    (hz : ∀ a : AssociatedIndex C, Ideal.Quotient.mk a.2.val (coordinate C z a.1) ≠ 0) :
    Function.Injective (pure M N W z) := by
  intro a b hab
  apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf (U := op W)
  intro x hx
  obtain ⟨i,hxU⟩ := C.cover x hx
  letI := C.noeth i
  refine ⟨C.U i,C.sub i,hxU,?_⟩
  have he := congrArg (fun y => (line M N).presheaf.map (homOfLE (C.sub i)).op y) hab
  dsimp only at he
  rw [pure_res, pure_res] at he
  have ha : ∀ p ∈ associatedPrimes Γ(B,C.U i) Γ(B,C.U i), coordinate C z i ∉ p := by
    intro p hp h
    exact hz ⟨i,⟨p,hp⟩⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  apply regular_chart (C.s i) (C.hs i) (C.t i) (coordinate C z i) ha
  simpa only [coordinate, LinearEquiv.apply_symm_apply] using he

theorem injective_global (D : Frames M N ⊤ ι) (z : Γ(M,⊤))
    (hz : ∀ a : AssociatedIndex D, Ideal.Quotient.mk a.2.val (coordinate D z a.1) ≠ 0) :
    Function.Injective (pure M N ⊤ z) :=
  injective_on_opens D z hz

end
end Q473.CE74.TensorLine
#print axioms Q473.CE74.TensorLine.injective_global
