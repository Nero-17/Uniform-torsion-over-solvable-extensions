import Kummer473CoordinatePrime

namespace Q473.Kummer473
variable {S ι : Type} [CommRing S]

def coordinateFixedRing (σ : ι → S ≃+* S) : Subring S where
  carrier := {z | ∀ i, σ i z = z}
  zero_mem' := fun i => map_zero (σ i)
  one_mem' := fun i => map_one (σ i)
  add_mem' := by
    intro a b ha hb i
    rw [map_add, ha i, hb i]
  mul_mem' := by
    intro a b ha hb i
    rw [map_mul, ha i, hb i]
  neg_mem' := by
    intro a ha i
    rw [map_neg, ha i]

theorem invariantScaledCoordinate [IsDomain S] (σ : ι → S ≃+* S) (t : S) (e : ℕ)
    (he : 0 < e) (ht : t ≠ 0) (hp : (Ideal.span {t}).IsPrime)
    (hscale : ∀ i, ∃ a : S, a^e = 1 ∧ σ i t = a*t) :
    ∃ x : coordinateFixedRing σ, (x : S) = t^e ∧
      ∀ Q : Ideal (coordinateFixedRing σ), Q.IsPrime → x ∈ Q →
      (∀ J : Ideal (coordinateFixedRing σ), J.IsPrime → x ∈ J → J ≤ Q → Q ≤ J) →
      Q = (Ideal.span {t}).comap (coordinateFixedRing σ).subtype := by
  have hfixed : t^e ∈ coordinateFixedRing σ := by
    change ∀ i, σ i (t^e) = t^e
    intro i
    obtain ⟨a, ha, hi⟩ := hscale i
    rw [map_pow, hi, mul_pow, ha, one_mul]
  let x : coordinateFixedRing σ := ⟨t^e, hfixed⟩
  refine ⟨x, rfl, ?_⟩
  intro Q hQ hxQ hmin
  exact invariantPrimeDivisor (coordinateFixedRing σ) σ (fun _ => Iff.rfl)
    x t e he rfl ht hp Q hQ hxQ hmin
end Q473.Kummer473