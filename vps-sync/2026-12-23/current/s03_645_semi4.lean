import Mathlib

namespace Q473.S03Semi4

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]
variable (σ : E ≃+* E) (ω : E) (p : R) (L : ℕ)
local notation "ι" => algebraMap R E

def act (v : Fin 4 → R) (x : E × E) : E × E :=
  ((ι p)^L * ((ι (v 0) + ι p * ι (v 3) * ω) * σ x.1 + ι (v 1) * σ x.2),
   (ι p)^L * (ι (v 2) * σ x.1 + (-ι (v 0) + ι p * ι (v 3) * ω) * σ x.2))

def coeff : (Fin 4 → R) →ₗ[R] (E × E → E × E) where
  toFun := act σ ω p L
  map_add' v w := by
    funext x
    apply Prod.ext <;> simp [act] <;> ring
  map_smul' r v := by
    funext x
    apply Prod.ext <;> simp [act, Algebra.smul_def] <;> ring

theorem on_first (v : Fin 4 → R) :
    coeff σ ω p L v (1,0) =
      ((ι p)^L * (ι (v 0) + ι p * ι (v 3) * ω), (ι p)^L * ι (v 2)) := by
  change act σ ω p L v (1,0) = _
  simp [act]

theorem on_second (v : Fin 4 → R) :
    coeff σ ω p L v (0,1) =
      ((ι p)^L * ι (v 1), (ι p)^L * (-ι (v 0) + ι p * ι (v 3) * ω)) := by
  change act σ ω p L v (0,1) = _
  simp [act]

theorem anti (hw : σ ω = -ω) (v : Fin 4 → R) (x : E × E) :
    coeff σ ω p L v (ω • x) = (-ω) • coeff σ ω p L v x := by
  change act σ ω p L v (ω • x) = (-ω) • act σ ω p L v x
  apply Prod.ext <;> simp [act, hw] <;> ring

theorem recover_a (v : Fin 4 → R) :
    (coeff σ ω p L v (1,0)).1 - (coeff σ ω p L v (0,1)).2 =
      2 * (ι p)^L * ι (v 0) := by
  rw [on_first, on_second]
  dsimp
  ring

theorem recover_d (hf : ∀ r : R, σ (ι r) = ι r) (hw : σ ω = -ω)
    (v : Fin 4 → R) :
    (coeff σ ω p L v (1,0)).1 - σ (coeff σ ω p L v (1,0)).1 =
      ((ι p)^L * ι p * (2 * ω)) * ι (v 3) := by
  rw [on_first]
  simp only [map_mul, map_pow, map_add, hf, hw]
  ring

theorem coeff_injective (hi : Function.Injective (algebraMap R E))
    (hf : ∀ r : R, σ (ι r) = ι r) (hw : σ ω = -ω)
    (h2 : 2 * ω ≠ 0) (hp : ι p ≠ 0) :
    Function.Injective (coeff σ ω p L) := by
  intro v w h
  have hs := pow_ne_zero L hp
  have hd : v 3 = w 3 := by
    apply hi
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs hp) h2)
    rw [← recover_d σ ω p L hf hw v, ← recover_d σ ω p L hf hw w, h]
  have h1 := congrFun h ((1,0) : E × E)
  have h2' := congrFun h ((0,1) : E × E)
  rw [on_first, on_first, hd] at h1
  rw [on_second, on_second] at h2'
  have ha := mul_left_cancel₀ hs (congrArg Prod.fst h1)
  have hb := mul_left_cancel₀ hs (congrArg Prod.fst h2')
  have hc := mul_left_cancel₀ hs (congrArg Prod.snd h1)
  funext i
  fin_cases i
  · exact hi (add_right_cancel ha)
  · exact hi hb
  · exact hi hc
  · exact hd

end Q473.S03Semi4
