import Q473Plus.Surface.Realization
import Q473Plus.Surface.SurfacePeriod
import Q473Plus.Surface.Principal
import Q473Plus.Surface.BracketFull
import Q473Plus.Surface.BracketDerived
import Q473Plus.Surface.BracketCoinvariants
import Q473Plus.Surface.ScalarSplit

namespace Q473Plus.Surface.PeriodComposition
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Q473Plus.Lie Matrix Filter QuadraticAlgebra

variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

/-- For a norm-one element its inverse is its conjugate. -/
noncomputable def signedPower (x : QuadraticAlgebra ℤ_[p] D 0) (j : ℤ) :=
  if j < 0 then star (x ^ j.natAbs) else x ^ j.natAbs

theorem prefix638 (hp : 2 < p) (x : QuadraticAlgebra ℤ_[p] D 0)
    (hx : x.norm = 1)
    (principal : ∃ u : QuadraticAlgebra ℤ_[p] D 0, IsUnit u ∧ x-1 = p*u)
    (j : ℤ) :
    IsUnit (signedPower x j).re ∧
    (j = 0 → (signedPower x j).im = 0) ∧
    (j ≠ 0 → (p : ℤ_[p])^(multiplicity p j.natAbs+1) ∣ (signedPower x j).im ∧
      (signedPower x j).im ∣ (p : ℤ_[p])^(multiplicity p j.natAbs+1)) := by
  obtain ⟨u,hu,he⟩ := principal
  have real := principal_real x ⟨u,he⟩ j.natAbs
  refine ⟨?_,?_,?_⟩
  · unfold signedPower
    split
    · generalize x ^ j.natAbs = y at real ⊢
      simpa using real
    · exact real
  · rintro rfl
    simp [signedPower]
  · intro hj
    have im := principal_imaginary hp x hx ⟨u,hu,he⟩ (show j.natAbs ≠ 0 by omega)
    unfold signedPower
    split
    · generalize x ^ j.natAbs = y at im ⊢
      simpa using im
    · exact im

theorem prefix645 (D t c a b : ℤ_[p]) (h₂ : IsUnit (2 : ℤ_[p]))
    (hD : IsUnit D) (hc : c ∣ t) (M : Matrix (Fin 4) (Fin 4) ℤ_[p]) :
    (M ∈ surfaceF D t c a b → traceLie D M) ∧
    (traceLie D M → t^2 • M ∈ surfaceF D t c a b) :=
  ⟨fun h => surfaceTrace_lie D t c a b h, surface_contains_traceLie D t c a b h₂ hD hc⟩

alias prefix678_index := Q473Plus.Surface.padic_surfaceP_index
alias prefix678_pair := Q473Plus.Surface.normalizedTrace_perfect
alias prefix678_basis := Q473Plus.Surface.symplecticBasis_pair
alias prefix658a := Q473Plus.Surface.surface_bracket_le
alias prefix711a := Q473Plus.Surface.surface_difference_image
alias prefix711a_coordinates := Q473Plus.Surface.coordinate_exponent

theorem prefix658 (D a b : ℤ_[p]) (L : ℕ) (hL : 2 ≤ L)
    (h₂ : IsUnit (2 : ℤ_[p])) (ha : IsUnit a)
    (hb : ∃ e : ℤ_[p], IsUnit e ∧ b = p*e) (hn : a^2-D*b^2 = 1) :
    bracketSpan (matBracket ℤ_[p]) (surfaceF D ((p : ℤ_[p])^L) p a b) =
      surfaceF D ((p : ℤ_[p])^L) p (a^2+D*b^2) (2*a*b) := by
  have ht : (p : ℤ_[p]) ∣ ((p : ℤ_[p])^L)^2 := by
    rw [← pow_mul]
    exact dvd_pow_self _ (by omega)
  obtain ⟨e,he,hb⟩ := hb
  exact le_antisymm (prefix658a D _ _ a b ⟨e,hb⟩ ht)
    (surface_bracket_eq D _ _ a b h₂ ha ⟨e,he,hb⟩ ht hn).ge

theorem prefix691_bounds (D a b v w : ℤ_[p]) (L r h : ℕ) (hL : 2 ≤ L)
    (hr : 4*L+12 ≤ r) (hb : (p : ℤ_[p]) ∣ b) :
    let F := scaledF D ((p : ℤ_[p])^L) p a b p (r*2^h)
    (∀ M ∈ F, ∀ X : Fin 4 → ℤ_[p], M *ᵥ X ∈
       (surfaceP D ((p : ℤ_[p])^L) v w).map ((p : ℤ_[p])^2 • LinearMap.id)) ∧
    bracketSpan (matBracket ℤ_[p]) F ≤ F.map ((p : ℤ_[p])^12 • LinearMap.id) := by
  have hreg := hr.trans (Nat.le_mul_of_pos_right r (show 0 < 2^h by positivity))
  exact ⟨fun _ hm => scaled_surface_small D p a b p v w L (r*2^h) 2 (by omega) hm,
    scaled_surface_depth D p a b p L (r*2^h) 12 (dvd_pow_self _ (by omega)) hb (by omega)⟩

alias prefix691 := Q473Plus.Surface.surface_derived
alias prefix704_scalars := Q473Plus.Surface.surface_scalar_split
alias prefix704_field := Q473Plus.Surface.open_field
alias prefix704_log := Q473Plus.Surface.surface_log_realization

/-- The same x, frame, scale and powers occur in both the derived Lie
lattices and the relative index. -/
theorem prefix711 (hp : 5 ≤ p) (hD : IsUnit D) :
    ∃ x : QuadraticAlgebra ℤ_[p] D 0, (p : ℤ_[p]) ∣ x.im ∧ ∀ L r : ℕ, 2 ≤ L → 4*L ≤ r →
      (∀ h : ℕ, layer (matBracket ℤ_[p])
        (scaledF D ((p : ℤ_[p])^L) p x.re x.im (p : ℤ_[p]) r) h =
        scaledF D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im p (r*2^h)) ∧
      ∀ h : ℕ, 0 < h →
        ((surfaceProduct D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im 1 (-p)).toAddSubgroup.map
        (fourScale p (r*2^h))).relIndex (surfaceP D ((p : ℤ_[p])^L) 1 (-p)).toAddSubgroup =
        p^(4*r*2^h-7*L+1+correction p L h) :=
  principal_lattices (by omega) hD

theorem prefix731_five (L : ℕ) (hL : 2 ≤ L) :
    orderOf (2 : ZMod (5^(L-1))) = 4*5^(L-2) := by
  rw [show L-1 = L-2+1 by omega, order_five_power]

/-- One finite extension and one pullback simultaneously witness the counts,
the positive-level periods and the eventual periods. -/
theorem compose_d3_period {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (C : LayerCoordinates p (Fin 4) A.Points)
    (sub : (LayerCoordinates.representation (Gal K) C).range ≤ standardFour ℤ_[p])
    (op : IsOpen {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range})
    (analytic : GeometricUniformisation) (ref : FreeLieReferences p)
    (hp : 5 ≤ p) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
      (∀ h : ℕ, 0 < h →
        Nat.card (PrimaryTower B.variety p h) = p^(4*r*2^h-7*L+1+correction p L h)) ∧
      (∀ s : ℕ, (∀ h : ℕ, 0 < h →
        (Nat.log p (Nat.card (PrimaryTower B.variety p (h+s))) : ℤ) - (4:ℤ)*r*2^(h+s) =
        (Nat.log p (Nat.card (PrimaryTower B.variety p h)) : ℤ) - (4:ℤ)*r*2^h) ↔
          orderOf (2 : ZMod (p^(L-1))) ∣ s) ∧
      (∀ s, periodOfError p r s (fun h => Nat.card (PrimaryTower B.variety p h)) ↔
        orderOf (2 : ZMod (p^(L-1))) ∣ s) ∧
      (p = 5 → orderOf (2 : ZMod (p^(L-1))) = 4*5^(L-2)) := by
  filter_upwards [surface_period_from_one (A := A) C sub op analytic ref hp L hL,
    eventually_ge_atTop (7*L)] with r hr hbound
  obtain ⟨E,fin,inst,B,hc,hpos⟩ := hr
  refine ⟨E,fin,inst,B,hc,hpos,period_of_counts hp (by omega) _ hc,?_⟩
  intro he
  rw [he]
  exact prefix731_five L hL

end Q473Plus.Surface.PeriodComposition
