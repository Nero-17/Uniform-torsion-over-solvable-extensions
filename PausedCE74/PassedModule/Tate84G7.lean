import Tate80F7

namespace Q473Plus.Regular80F7

variable (k G : Type) [Field k] [Group G]

noncomputable def difference84 (g x : G) : MvPolynomial G k :=
  MvPolynomial.X (x * g⁻¹) - MvPolynomial.X x

noncomputable def freeOpen84 : Set (PrimeSpectrum (MvPolynomial G k)) :=
  ⋂ g : {g : G // g ≠ 1}, ⋃ x : G,
    (PrimeSpectrum.basicOpen (difference84 k G g.val x) :
      Set (PrimeSpectrum (MvPolynomial G k)))

theorem freeOpen84_isOpen [Finite G] : IsOpen (freeOpen84 k G) := by
  unfold freeOpen84
  apply isOpen_iInter_of_finite
  intro g
  exact isOpen_iUnion fun x => (PrimeSpectrum.basicOpen (difference84 k G g.val x)).isOpen

noncomputable def evalPoint84 (v : G → k) : PrimeSpectrum (MvPolynomial G k) :=
  ⟨RingHom.ker (MvPolynomial.eval v), by
    constructor
    · intro h
      have he : (1 : MvPolynomial G k) ∈ RingHom.ker (MvPolynomial.eval v) := by rw [h]; trivial
      rw [RingHom.mem_ker, map_one] at he
      exact one_ne_zero he
    · intro x y h
      simpa only [RingHom.mem_ker, map_mul, mul_eq_zero] using h⟩

theorem evalPoint84_mem (v : G → k) :
    evalPoint84 k G v ∈ freeOpen84 k G ↔ v ∈ freeLocus k G := by
  have basic (g x : G) :
      evalPoint84 k G v ∈ (PrimeSpectrum.basicOpen (difference84 k G g x) :
        Set (PrimeSpectrum (MvPolynomial G k))) ↔
        v (x * g⁻¹) ≠ v x := by
    change difference84 k G g x ∉ RingHom.ker (MvPolynomial.eval v) ↔ _
    simp only [RingHom.mem_ker, difference84, map_sub, MvPolynomial.eval_X, sub_eq_zero]
  unfold freeOpen84
  simp only [Set.mem_iInter, Set.mem_iUnion, basic]
  constructor
  · intro h g hg
    by_contra hne
    obtain ⟨x, hx⟩ := h ⟨g, hne⟩
    exact hx (congrFun hg x)
  · intro h g
    by_contra hnone
    apply g.property
    apply h g.val
    funext x
    change v (x * g.val⁻¹) = v x
    by_contra hx
    exact hnone ⟨x, hx⟩

theorem free_extend84 {L : Type} [Field L] (i : k →+* L) (v : G → k) :
    (fun x => i (v x)) ∈ freeLocus L G ↔ v ∈ freeLocus k G := by
  constructor
  · intro h g hg
    apply h g
    funext x
    exact congrArg i (congrFun hg x)
  · intro h g hg
    apply h g
    funext x
    exact i.injective (congrFun hg x)

theorem frame_open84 (g : ℕ) :
    IsOpen (freeOpen84 ℚ (Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3))) ∧
    (freeOpen84 ℚ (Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3))).Nonempty := by
  refine ⟨freeOpen84_isOpen _ _, ?_⟩
  obtain ⟨v, hv⟩ := frame_free g
  exact ⟨evalPoint84 ℚ _ v, (evalPoint84_mem ℚ _ v).mpr hv⟩

theorem frame_extension84 (g : ℕ) {L : Type} [Field L] (i : ℚ →+* L)
    (v : Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3) → ℚ) :
    evalPoint84 L _ (fun x => i (v x)) ∈ freeOpen84 L _ ↔
      evalPoint84 ℚ _ v ∈ freeOpen84 ℚ _ := by
  rw [evalPoint84_mem, evalPoint84_mem, free_extend84 ℚ _ i v]

end Q473Plus.Regular80F7


