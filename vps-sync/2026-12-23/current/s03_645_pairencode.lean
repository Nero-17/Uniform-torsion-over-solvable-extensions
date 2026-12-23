import s03_645_actionfixed
import s03_645_pair_a
import Q473Plus.Surface.BracketPerfect

open Q473Plus.Surface Q473.ActionFixed645 Q473.Pair645A
namespace Q473.PairEncode645

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]
local notation "ι" => algebraMap R E

theorem encode_injective (σ : E ≃+* E) (ω : E)
    (hinj : Function.Injective ι) (fix : ∀ r : R, σ (ι r) = ι r)
    (neg : σ ω = -ω) (hne : 2 * ω ≠ 0) :
    Function.Injective (encode (R := R) ω) := by
  have recover (a b c d : R) (h : ι a + ι b * ω = ι c + ι d * ω) :
      a = c ∧ b = d := by
    have hc := congrArg σ h
    simp only [map_add, map_mul, fix, neg] at hc
    have bd : b = d := by
      apply hinj
      apply mul_right_cancel₀ hne
      linear_combination h - hc
    subst d
    exact ⟨hinj (add_right_cancel h), rfl⟩
  intro X Y eq
  have hx := recover (X 0) (X 2) (Y 0) (Y 2) (congrArg Prod.fst eq)
  have hy := recover (X 1) (X 3) (Y 1) (Y 3) (congrArg Prod.snd eq)
  funext i
  fin_cases i
  · exact hx.1
  · exact hy.1
  · exact hx.2
  · exact hy.2

theorem pair_encode (σ : E ≃+* E) (ω : E) (D : R)
    (fix : ∀ r : R, σ (ι r) = ι r) (neg : σ ω = -ω) (sq : ω^2 = ι D)
    (X Y : Fin 4 → R) :
    pair σ (encode ω X) (encode ω Y) = ι (surfaceTrace D X Y) := by
  simp only [pair, encode, surfaceTrace, map_sub, map_add, map_mul, map_ofNat,
    fix, neg, ← sq]
  ring

theorem pair_normalized [IsDomain R] (σ : E ≃+* E) (ω : E) (D t v w e f : R)
    (fix : ∀ r : R, σ (ι r) = ι r) (neg : σ ω = -ω) (sq : ω^2 = ι D)
    (ht : t ≠ 0) (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1)
    (X Y : surfaceP D t v w) :
    pair σ (encode ω X.val) (encode ω Y.val) =
      ι (t^4 * normalizedTrace D t v w e f ht he hf X Y) := by
  rw [pair_encode σ ω D fix neg sq, normalizedTrace_spec D t v w e f ht he hf X Y]

end Q473.PairEncode645
