import ExactJoinLie19Search
import ExactJoinLie19Tree
import ExactJoinLie19Minor

namespace Q473Plus.Lie.Greenberg.RawOps
open ApproxTree MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {C W D σ : Type} [Encodable C] [Encodable W] [Finite σ]
    [DecidableEq (MvPolynomial σ ℤ)]
    {o : RawOps C} {e : C → MvPolynomial σ ℤ} {decode : W → D}
    {test : List C → C → W → Bool}
    {good : Finset (MvPolynomial σ ℤ) → MvPolynomial σ ℤ → D → Bool}

theorem uniform_precision (h : o.Models e)
    (ht : ∀ F q d, test F q d = true ↔ good (inputs e F) (e q) (decode d) = true)
    (hw : ∀ F q d, good F q d = true → ∃ w, decode w = d)
    (base : List C)
    (gen : ∀ F : Finset (MvPolynomial σ ℤ), inputs e base ⊆ F →
      (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).IsPrime →
      ∃ q d, algebraMap _ (MvPolynomial σ ℚ) q ∉
        rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F ∧ good F q d = true) :
    let A := liftPrecision o test base (finite_lift_terminates h ht hw base gen)
    0 < A ∧ ∀ (p : ℕ) [Fact p.Prime] (X : Type) (ev : X → MvPolynomial σ ℤ →+* ℤ_[p])
      (near : ℕ → X → X → Prop), (∀ {n m x y}, n ≤ m → near m x y → near n x y) →
      (∀ F z d, good F z d = true →
        ∃ G ⊆ F, ∃ q J, z = q * J ∧
          (∀ n x y, near n x y → (p : ℤ_[p])^n ∣ ev x q - ev y q) ∧
          (∀ a ∈ F, ∃ u : Expression (MvPolynomial σ ℤ), u.value G = q*a) ∧
          (∀ (k n : ℕ) (x : X), 2*n ≤ k → (¬ (p : ℤ_[p])^n ∣ ev x J) →
            (∀ a ∈ G, (p : ℤ_[p])^k ∣ ev x a) →
            ∃ y, near (k-n) x y ∧ ∀ a ∈ G, ev y a = 0)) →
      ∀ m : ℕ, 0 < m → ∀ x, (∀ a ∈ base, (p : ℤ_[p])^(A*m) ∣ ev x (e a)) →
        ∃ y, near m x y ∧ ∀ a ∈ base, ev y (e a) = 0 := by
  intro A
  obtain ⟨hp,T,ok,he⟩ := liftPrecision_checked h ht base (finite_lift_terminates h ht hw base gen)
  refine ⟨hp,?_⟩
  intro p inst X ev near weak charts m hm x hx
  have deep : ∀ a ∈ inputs e base, (p : ℤ_[p])^(threshold T*m) ∣ ev x a := by
    rw [he]
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hx c hc
  have step : ∀ F z d, good F z d = true → ∀ s : ℕ, 0 < s → ∀ w,
      (∀ a ∈ F, (p : ℤ_[p])^(12*s) ∣ ev w a) → ¬ (p : ℤ_[p])^s ∣ ev w z →
      ∃ y, near s w y ∧ ∀ a ∈ F, ev y a = 0 := by
    intro F z d hd s _ w hw'
    obtain ⟨G,sub,q,J,rfl,preserve,kill,hensel⟩ := charts F z d hd
    exact minor_lift ev near weak F G sub q J preserve kill hensel s w hw'
  obtain ⟨y,hy,hz⟩ := checked_lifting good ev near weak step T _ ok m hm x deep
  exact ⟨y,hy,fun a ha => hz _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))⟩

end Q473Plus.Lie.Greenberg.RawOps
