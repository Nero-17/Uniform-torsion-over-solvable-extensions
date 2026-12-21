import CadOrbitFrame
import CadAvoid

namespace Q473Plus.Cad
open MvPolynomial
noncomputable section
variable {G K L : Type*} [Group G] [Field K] [Field L] [Algebra K L]

def regularFreeSpec25 (G K : Type*) [Group G] [Field K] :
    Set (PrimeSpectrum (MvPolynomial G K)) :=
  ⋂ g : {g : G // g ≠ 1}, ⋃ j : G,
    (PrimeSpectrum.basicOpen (X (g.val * j) - X j : MvPolynomial G K) :
      Set (PrimeSpectrum (MvPolynomial G K)))

theorem isOpen_regularFreeSpec25 [_root_.Finite G] :
    IsOpen (regularFreeSpec25 G K) := by
  classical
  unfold regularFreeSpec25
  apply isOpen_iInter_of_finite
  intro g
  apply isOpen_iUnion
  intro j
  exact (PrimeSpectrum.basicOpen (X (g.val * j) - X j : MvPolynomial G K)).isOpen

def evalPoint25 (K : Type*) [Field K] [Algebra K L] (v : G → L) :
    PrimeSpectrum (MvPolynomial G K) :=
  ⟨RingHom.ker (aeval v : MvPolynomial G K →ₐ[K] L).toRingHom, RingHom.ker_isPrime _⟩

theorem evalPoint_mem_regularFreeSpec25 (v : G → L) :
    evalPoint25 K v ∈ regularFreeSpec25 G K ↔
      ∀ g : G, g ≠ 1 → ∃ j : G, v (g * j) ≠ v j := by
  have test : ∀ g j : G, evalPoint25 K v ∈
      (PrimeSpectrum.basicOpen (X (g * j) - X j : MvPolynomial G K) :
        Set (PrimeSpectrum (MvPolynomial G K))) ↔ v (g * j) ≠ v j := by
    intro g j
    change (¬ (aeval v : MvPolynomial G K →ₐ[K] L) (X (g * j) - X j) = 0) ↔ _
    rw [map_sub, aeval_X, aeval_X, sub_eq_zero]
  unfold regularFreeSpec25
  constructor
  · intro h g hg
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp h ⟨g,hg⟩)
    exact ⟨j, (test g j).mp hj⟩
  · intro h
    apply Set.mem_iInter.mpr
    intro g
    obtain ⟨j,hj⟩ := h g.val g.property
    exact Set.mem_iUnion.mpr ⟨j, (test g.val j).mpr hj⟩

theorem exists_orbitFrame_open25 [Infinite K] [FiniteDimensional K L] [_root_.Finite G]
    (χ : (L ≃ₐ[K] L) →* G) (inj : Function.Injective χ) :
    IsOpen (regularFreeSpec25 G K) ∧
      ∃ α : L, α ≠ 0 ∧ ∀ a : G, evalPoint25 K (orbitFrame χ α a) ∈ regularFreeSpec25 G K := by
  obtain ⟨α,hα,free⟩ := exists_free_nonzero2970 (K := K) (L := L)
  refine ⟨isOpen_regularFreeSpec25, α, hα, ?_⟩
  intro a
  apply (evalPoint_mem_regularFreeSpec25 _).mpr
  intro g hg
  by_contra hn
  have eq : orbitFrame χ α (a * g) = orbitFrame χ α a := by
    funext j
    by_contra he
    exact hn ⟨j, by simpa only [orbitFrame, mul_assoc] using he⟩
  have ha := orbitFrame_injective χ inj α hα free eq
  exact hg (mul_left_cancel (ha.trans (mul_one a).symm))

end
end Q473Plus.Cad
