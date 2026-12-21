import TateGeo73

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ)
  {C : Type*} [AddCommGroup C]
  (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ C)
  (left : ∀ a, (∀ d, b a d = 0) → a = 0)
  (right : ∀ d, (∀ a, b a d = 0) → d = 0)

include left right in
theorem geo102_detect (x y : division W.variety.Points n) :
    (∀ z : Fin 4 → ↥(division A.Points n) × ↥(division B.Points n),
      geo72Pair P W n b x ((geo61Division P W n).symm z) =
      geo72Pair P W n b y ((geo61Division P W n).symm z)) ↔ x = y := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply geo73_nondegenerate P W n b left right (x - y)
    intro w
    have hw := h (geo61Division P W n w)
    rw [AddEquiv.symm_apply_apply] at hw
    have ha := geo72Pair_add_left P W n b (x - y) y w
    rw [sub_add_cancel, hw] at ha
    exact add_right_cancel (ha.symm.trans (zero_add _).symm)
  · rintro rfl z
    rfl

include left right in
theorem geo102_fixed (σ : Field.absoluteGaloisGroup K) (u : C →+ C)
    (hb : ∀ (a a' : division A.Points n) (d d' : division B.Points n),
      a'.val = σ • a.val → d'.val = σ • d.val → b a' d' = u (b a d))
    (x x' : division W.variety.Points n) (hx : x'.val = σ • x.val)
    :
    σ • x.val = x.val ↔
      ∀ y z : division W.variety.Points n, y.val = σ • z.val →
        geo72Pair P W n b x y = u (geo72Pair P W n b x z) := by
  constructor
  · intro h y z hy
    exact geo73_equivariant P W n b σ u hb x x z y h.symm hy
  · intro h
    have he : x = x' := by
      apply (geo102_detect P W n b left right x x').mp
      intro v
      let y := (geo61Division P W n).symm v
      have hy : n • y.val = 0 := y.property
      let z : division W.variety.Points n := ⟨σ⁻¹ • y.val, by
        change n • (σ⁻¹ • y.val) = 0
        rw [← smul_comm σ⁻¹ n, hy, smul_zero]⟩
      have hz : y.val = σ • z.val := (smul_inv_smul σ y.val).symm
      exact (h _ z hz).trans (geo73_equivariant P W n b σ u hb x x' z _ hx hz).symm
    exact hx.symm.trans (congrArg Subtype.val he.symm)

end Q473Plus.Effect.RankTables

