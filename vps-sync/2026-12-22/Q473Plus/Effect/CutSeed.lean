import Q473Plus.Effect.CutPull
import Q473Plus.Effect.ExceptionalSeed
import Q473Plus.Effect.LiftUnit

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω X Y T : Type} [Field k] [Field Ω] [Algebra k Ω]
    {m n l a b : ℕ}

def cutEquations (one : R) (d : Fin a → ℕ)
    (C : ∀ j : Fin a, (Fin (d j) → Fin l) → Formula R (Fin m))
    (H : Fin l → Formula R (Fin m)) : Query R (Fin m) :=
  eachQuery one fun j => .atom (.zero (cutPull one (C j) H))

theorem cutEquations_spec {L : Type} [Field L] (r : L →+* Ω)
    (c : R → k) (one : R) (hc : c one = 1)
    (d : Fin a → ℕ) (C : ∀ j : Fin a, (Fin (d j) → Fin l) → Formula R (Fin m))
    (H : Fin l → Formula R (Fin m)) (y : Fin m → Ω)
    (coeff : ∀ j : Fin a, (Fin (d j) → Fin l) → L) (v : Fin l → L)
    (u : Ω) (hu : u ≠ 0)
    (hC : ∀ j w, aeval y ((C j w).poly c) = r (coeff j w))
    (hH : ∀ i, aeval y ((H i).poly c) = u * r (v i)) :
    holds c (cutEquations one d C H) y ↔ ∀ j, ∑ w, coeff j w * ∏ i, v (w i) = 0 := by
  rw [cutEquations, eachQuery_spec]
  apply forall_congr'
  intro j
  exact cutPull_change r c one hc (C j) H y (coeff j) v u hu (hC j) hH

def cutSeed (one : R) (src : Query R (Fin m))
    (edge : Query R (Fin m ⊕ Fin n)) (d : Fin a → ℕ) (e : Fin b → ℕ)
    (C : ∀ j : Fin a, (Fin (d j) → Fin l) → Formula R (Fin m))
    (D : ∀ j : Fin b, (Fin (e j) → Fin l) → Formula R (Fin m))
    (H : Fin l → Formula R (Fin m)) : Query R (Fin n) :=
  exceptionalSeed one src (cutEquations one d C H) (cutEquations one e D H) edge

theorem cutSeed_spec (c : R → k) (one : R) (hc : c one = 1)
    (src : Query R (Fin m)) (edge : Query R (Fin m ⊕ Fin n))
    (d : Fin a → ℕ) (e : Fin b → ℕ)
    (C : ∀ j : Fin a, (Fin (d j) → Fin l) → Formula R (Fin m))
    (D : ∀ j : Fin b, (Fin (e j) → Fin l) → Formula R (Fin m))
    (H : Fin l → Formula R (Fin m))
    (q : Y → X) (p : Y → T) (A E : Set T)
    (ref : (Fin m → Ω) → Y → Prop) (x : Fin n → Ω) (z : X)
    (sound : ∀ y, holds c edge (Sum.elim y x) → holds c src y →
      ∃ w, ref y w ∧ q w = z)
    (lift : ∀ w, q w = z → ∃ y, holds c edge (Sum.elim y x) ∧ holds c src y ∧ ref y w)
    (L : T → Type) [∀ t, Field (L t)]
    (v : ∀ t, Fin l → L t)
    (aux : ∀ t, ∀ j : Fin a, (Fin (d j) → Fin l) → L t)
    (exc : ∀ t, ∀ j : Fin b, (Fin (e j) → Fin l) → L t)
    (ha : ∀ t, t ∈ A ↔ ∀ j, ∑ w, aux t j w * ∏ i, v t (w i) = 0)
    (he : ∀ t, t ∈ E ↔ ∀ j, ∑ w, exc t j w * ∏ i, v t (w i) = 0)
    (eval : ∀ y w, holds c src y → ref y w →
      ∃ (r : L (p w) →+* Ω) (u : Ω), u ≠ 0 ∧
        (∀ j s, aeval y ((C j s).poly c) = r (aux (p w) j s)) ∧
        (∀ j s, aeval y ((D j s).poly c) = r (exc (p w) j s)) ∧
        ∀ i, aeval y ((H i).poly c) = u * r (v (p w) i)) :
    holds c (cutSeed one src edge d e C D H) x ↔ z ∈ q '' (p ⁻¹' (A ∪ E)ᶜ) := by
  unfold cutSeed
  refine exceptionalSeed_spec c one hc src _ _ edge q p A E ref x z sound lift ?_ ?_
  · intro y w hy hw
    obtain ⟨r,u,hu,hC,_,hH⟩ := eval y w hy hw
    exact (cutEquations_spec r c one hc d C H y (aux (p w)) (v (p w)) u hu hC hH).trans
      (ha (p w)).symm
  · intro y w hy hw
    obtain ⟨r,u,hu,_,hD,hH⟩ := eval y w hy hw
    exact (cutEquations_spec r c one hc e D H y (exc (p w)) (v (p w)) u hu hD hH).trans
      (he (p w)).symm

end Q473Plus.Effect.Atlas.Query
