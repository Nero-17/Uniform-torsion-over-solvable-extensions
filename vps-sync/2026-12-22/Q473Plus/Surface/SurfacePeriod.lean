import Q473Plus.Surface.ActualPeriod

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter
variable {p : ℕ} [Fact p.Prime]

theorem surface_period_from_one {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (sub : (LayerCoordinates.representation (Gal K) C).range ≤ standardFour ℤ_[p])
    (op : IsOpen {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : GeometricUniformisation) (ref : FreeLieReferences p)
    (hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety p h) = p^(4*r*2^h-7*L+1+correction p L h)) ∧
      ∀ s : ℕ, (∀ h : ℕ, 0 < h →
        (Nat.log p (Nat.card (PrimaryTower B.variety p (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) =
        (Nat.log p (Nat.card (PrimaryTower B.variety p h)) : ℤ) - (4:ℤ)*r*2^h) ↔
          orderOf (2 : ZMod (p^(L-1))) ∣ s := by
  filter_upwards [surface_actual_period (A := A) C sub op analytic ref hp L hL,
    eventually_ge_atTop (7*L)] with r hr hbound
  obtain ⟨E,fin,inst,B,hc,per⟩ := hr
  refine ⟨E,fin,inst,B,hc,fun s => ⟨fun hs => (per s).mp ⟨1,hs⟩,?_⟩⟩
  intro hs h hh
  have eq (k : ℕ) (hk : 0 < k) :
      (Nat.log p (Nat.card (PrimaryTower B.variety p k)) : ℤ) - (4:ℤ)*r*2^k =
        1 - (7:ℤ)*L + correction p L k := by
    have le := (show 7*L ≤ 4*r by omega).trans
      (Nat.le_mul_of_pos_right (4*r) (show 0 < 2^k by positivity))
    rw [hc k hk,Nat.log_pow (by omega : 1 < p),Nat.cast_add,Nat.cast_add,Nat.cast_sub le]
    push_cast
    ring
  have prime : p.Prime := Fact.out
  rw [eq _ (by omega),eq h hh,correction_period prime.ne_one hh L hs]

end Q473Plus.Surface

