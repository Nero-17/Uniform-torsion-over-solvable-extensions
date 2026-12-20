import Mathlib
import Q473Plus.Effect.RelativeTensor
open TensorProduct
namespace Q473Plus.Dominance
variable {k Ω A : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommRing A] [Algebra k A]
variable {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]
variable {R : Type*} [CommRing R] (e : R ≃+* ∀ i, B i)
def branchKer (i : ι) := RingHom.ker ((Pi.evalRingHom B i).comp e.toRingHom)
omit [∀ i, IsDomain (B i)] in
theorem branch_le {p : Ideal R} (hp : p.IsPrime) : ∃ i, branchKer e i ≤ p := by
  classical
  let δ : ι → R := fun i => e.symm (Pi.single i 1)
  have hd (i : ι) : e (δ i) = Pi.single i 1 := e.apply_symm_apply _
  have hs : ∑ i, δ i = 1 := by
    apply e.injective
    rw [map_sum, map_one]
    ext j
    simp [hd, Finset.sum_apply]
  have h : ∃ i, δ i ∉ p := by
    by_contra! hn
    exact hp.one_notMem (hs ▸ p.sum_mem (fun i _ => hn i))
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun x hx => (hp.mem_or_mem (x := δ i) (y := x) ?_).resolve_left hi⟩
  change e x i = 0 at hx
  have hzero : δ i * x = 0 := by
    apply e.injective
    rw [map_mul, hd, map_zero]
    ext j
    by_cases hj : j = i
    · subst j
      simp [hx]
    · simp [hj]
  rw [hzero]
  exact p.zero_mem

omit [Fintype ι] in
theorem branch_unique {i j : ι} (h : branchKer e i ≤ branchKer e j) : i = j := by
  classical
  by_contra hn
  have ht : e.symm (Pi.single j 1) ∈ branchKer e i := by
    change e (e.symm (Pi.single j 1)) i = 0
    simp [hn]
  have hf := h ht
  change e (e.symm (Pi.single j 1)) j = 0 at hf
  simp at hf

theorem branch_min (i : ι) : branchKer e i ∈ minimalPrimes R := by
  refine ⟨⟨RingHom.ker_isPrime _, bot_le⟩, ?_⟩
  intro q hq hle
  obtain ⟨j, hj⟩ := branch_le e hq.1
  exact branch_unique e (hj.trans hle) ▸ hj

noncomputable def branchesEquiv : ι ≃ ↥(minimalPrimes R) :=
  Equiv.ofBijective (fun i => ⟨branchKer e i, branch_min e i⟩) (by
    constructor
    · intro i j h
      exact branch_unique e (le_of_eq (congrArg Subtype.val h))
    · rintro ⟨p,hp⟩
      obtain ⟨i,hi⟩ := branch_le e hp.1.1
      exact ⟨i, Subtype.ext (le_antisymm hi (hp.2 (branch_min e i).1 hi))⟩)
#print axioms branchesEquiv
variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L] [CharZero k] [IsAlgClosed Ω]
noncomputable section
open Algebra.FormallyEtale
variable (k Ω L) in
def splitConst : Ω ⊗[k] L ≃ₐ[Ω] ((L →ₐ[k] Ω) → Ω) := by
  letI := Algebra.FormallyEtale.of_isSeparable k L
  exact (equivPiOfIsSepClosed Ω (Ω ⊗[k] L)).trans
    (AlgEquiv.piCongrLeft Ω (fun _ : PrimeSpectrum (Ω ⊗[k] L) => Ω)
      ((Algebra.TensorProduct.liftEquivRight k Ω L Ω).trans
        (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω (Ω ⊗[k] L)))).symm

theorem splitConst_apply (φ : L →ₐ[k] Ω) (x : Ω ⊗[k] L) :
    splitConst k Ω L x φ = Algebra.TensorProduct.liftEquivRight k Ω L Ω φ x := by
  have := Algebra.FormallyEtale.of_isSeparable k L
  let p : PrimeSpectrum Ω := ⟨⊥, inferInstance⟩
  let f := Algebra.TensorProduct.liftEquivRight k Ω L Ω φ
  change equivPiOfIsSepClosed Ω (Ω ⊗[k] L) x (p.comap f) = f x
  rw [equivPiOfIsSepClosed_comap, equivPiOfIsSepClosed_self_apply]
def Twist (_φ : L →ₐ[k] Ω) := Ω
instance (φ : L →ₐ[k] Ω) : Field (Twist φ) := inferInstanceAs (Field Ω)
instance (φ : L →ₐ[k] Ω) : Algebra L (Twist φ) := φ.toRingHom.toAlgebra

variable (k Ω L) in
def splitLeft : L ⊗[k] Ω ≃ₐ[L] (∀ φ : L →ₐ[k] Ω, Twist φ) := by
  let f : L ⊗[k] Ω ≃+* (∀ φ : L →ₐ[k] Ω, Twist φ) :=
    (Algebra.TensorProduct.comm k L Ω).toRingEquiv.trans (splitConst k Ω L).toRingEquiv
  refine AlgEquiv.ofRingEquiv (f := f) ?_
  intro x
  funext φ
  change splitConst k Ω L (1 ⊗ₜ[k] x) φ = φ x
  rw [splitConst_apply]
  simp [Algebra.TensorProduct.liftEquivRight]

variable {E : Type} [Field E] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
variable (k Ω L E) in
def splitGeneric [DecidableEq (L →ₐ[k] Ω)] [Fintype (L →ₐ[k] Ω)] :
    E ⊗[k] Ω ≃ₐ[E] (∀ φ : L →ₐ[k] Ω, E ⊗[L] Twist φ) :=
  (Algebra.TensorProduct.cancelBaseChange k L E E Ω).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := E) (A₁ := E)) (splitLeft k Ω L)).trans
      (Algebra.TensorProduct.piRight L E E (fun φ : L →ₐ[k] Ω => Twist φ))
variable [Algebra.IsAlgebraic k Ω] 
omit [FiniteDimensional k L] [Algebra k E] [IsScalarTower k L E] in
theorem twist_domain (closed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E))
    (φ : L →ₐ[k] Ω) : IsDomain (E ⊗[L] Twist φ) := by
  let : Algebra k (Twist φ) := inferInstanceAs (Algebra k Ω)
  have : Algebra.IsAlgebraic k (Twist φ) := inferInstanceAs (Algebra.IsAlgebraic k Ω)
  have : IsScalarTower k L (Twist φ) := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  have : Algebra.IsAlgebraic L (Twist φ) := Algebra.IsAlgebraic.tower_top (K := k) L
  have : IsAlgClosed (Twist φ) := inferInstanceAs (IsAlgClosed Ω)
  have : IsAlgClosure L (Twist φ) := ⟨inferInstance, inferInstance⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := relative_tensor closed
  let f : E ⊗[L] Twist φ ≃ₐ[E] E ⊗[L] AlgebraicClosure L :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := E) (A₁ := E)) (IsAlgClosure.equiv L (Twist φ) (AlgebraicClosure L))
  exact f.injective.isDomain f

variable (k Ω L E) in
def genericBranches (closed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E)) :
    (L →ₐ[k] Ω) ≃ ↥(minimalPrimes (E ⊗[k] Ω)) := by
  classical
  letI := Fintype.ofFinite (L →ₐ[k] Ω)
  haveI := fun φ : L →ₐ[k] Ω => twist_domain closed φ
  exact branchesEquiv (splitGeneric k Ω L E).toRingEquiv
#print axioms genericBranches
omit [Algebra.IsAlgebraic k Ω] in
theorem splitGeneric_tmul [DecidableEq (L →ₐ[k] Ω)] [Fintype (L →ₐ[k] Ω)]
    (x : E) (y : Ω) (φ : L →ₐ[k] Ω) :
    splitGeneric k Ω L E (x ⊗ₜ[k] y) φ = x ⊗ₜ[L] (show Twist φ from y) := by
  simp only [splitGeneric, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.piRight_tmul]
  have ht : splitLeft k Ω L (1 ⊗ₜ[k] y) φ = (show Twist φ from y) := by
    change splitConst k Ω L (y ⊗ₜ[k] 1) φ = y
    rw [splitConst_apply]
    simp [Algebra.TensorProduct.liftEquivRight]
  change x ⊗ₜ[L] (splitLeft k Ω L (1 ⊗ₜ[k] y) φ) = _
  rw [ht]

def twistMap (σ : Ω ≃ₐ[k] Ω) (φ : L →ₐ[k] Ω) :
    Twist φ ≃ₐ[L] Twist (σ.toAlgHom.comp φ) :=
  AlgEquiv.ofRingEquiv (f := (show Twist φ ≃+* Twist (σ.toAlgHom.comp φ) from σ.toRingEquiv)) (fun _ => rfl)

theorem generic_transport
    (closed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E))
    (σ : Ω ≃ₐ[k] Ω) (φ : L →ₐ[k] Ω) (x : E ⊗[k] Ω) :
    Algebra.TensorProduct.map (AlgHom.id k E) σ.toAlgHom x ∈
      (genericBranches k Ω L E closed (σ.toAlgHom.comp φ)).val ↔
    x ∈ (genericBranches k Ω L E closed φ).val := by
  classical
  letI := Fintype.ofFinite (L →ₐ[k] Ω)
  let t : E ⊗[L] Twist φ ≃ₐ[E] E ⊗[L] Twist (σ.toAlgHom.comp φ) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl (R := E) (A₁ := E)) (twistMap σ φ)
  let s := splitGeneric k Ω L E
  let m := Algebra.TensorProduct.map (AlgHom.id k E) σ.toAlgHom
  change s (m x) (σ.toAlgHom.comp φ) = 0 ↔ s x φ = 0
  have hh : s (m x) (σ.toAlgHom.comp φ) = t (s x φ) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul x y =>
      simp only [s, m, Algebra.TensorProduct.map_tmul, splitGeneric_tmul]
      rfl
  rw [hh, map_eq_zero_iff _ t.injective]
#print axioms generic_transport
end
end Q473Plus.Dominance
