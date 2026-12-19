import Q473Plus.Lie.PrimaryFromLogs
namespace Q473Plus.Lie
open Q473Plus.Exact
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime]
    {V G I J : Type} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [Module.IsTorsionFree ℤ_[p] V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V] in
theorem pair_word {b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V} {x y z : V} {L : Submodule ℤ_[p] V}
    (hx : x ∈ L) (hy : y ∈ L)
    (h : higherWord b p (Submodule.span ℤ_[p] {x,y}) 0 z) : higherWord b p L 0 z := by
  have sub : Submodule.span ℤ_[p] {x,y} ≤ L := by
    apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨u,hu,v,hv,l,hl,rest⟩ := h
  exact ⟨u,sub hu,v,sub hv,l,fun w hw => sub (hl w hw),rest⟩

theorem pair_derived_span
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V) (fg : L.FG)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L)
    (log : G → V) (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (H : ℕ → Subgroup G)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup G).topologicalClosure)
    (base : Submodule.span ℤ_[p] (log '' (H 0 : Set G)) = L)
    (prod : ∀ x y, ∃ (t : V) (f : I → V), (2 : ℤ_[p]) • t = b (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
          ∀ i, higherWord b p (Submodule.span ℤ_[p] {log x,log y}) 0 (f i))
    (comm : ∀ x y, ∃ f : J → V,
      HasSum f (log ⁅x,y⁆ - b (log x) (log y)) ∧ ∀ j, higherWord b p (Submodule.span ℤ_[p] {log x,log y}) 0 (f j))
    (n : ℕ) : Submodule.span ℤ_[p] (log '' (H n : Set G)) = layer b L n := by
  have pow (m : ℕ) : ∀ x ∈ layer b L m, ∀ y ∈ layer b L m,
      b x y ∈ scaled (p : ℤ_[p]) 12 (layer b L m) := by
    induction m with
    | zero => exact power
    | succ m ih => exact derived_power b (layer b L m) _ jac ih
  have finite (m : ℕ) : (layer b L m).FG := by
    induction m with
    | zero => exact fg
    | succ m ih =>
      have hh := Submodule.FG.map₂ b ih ih
      rw [Submodule.map₂_eq_span_image2] at hh
      exact hh
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [step]
    refine padicDerivedFromWords (I := J) b (layer b L n) jac (pow n) log (H n) (finite n) ih cont one inv
      ?_ ?_
    · intro x y hx hy
      obtain ⟨t,f,half,sum,words⟩ := prod x y
      have sub : layer b L (n+1) ≤ layer b L n := by
        rw [layer]
        apply Submodule.span_le.mpr
        rintro _ ⟨v,hv,w,hw,rfl⟩
        obtain ⟨u,hu,eq⟩ := pow n v hv w hw
        exact eq ▸ (layer b L n).smul_mem ((p : ℤ_[p])^12) hu
      exact productWords b (layer b L n) (finite n) jac (pow n) _ _ _ t hx hy half f sum
        (fun i => pair_word (sub hx) (sub hy) (words i))
    · intro x hx y hy
      obtain ⟨f,hs,hw⟩ := comm x y
      have mem (g : G) (hg : g ∈ H n) : log g ∈ layer b L n := by
        rw [← ih]
        exact Submodule.subset_span ⟨g,hg,rfl⟩
      exact ⟨f,hs,fun j => pair_word (mem x hx) (mem y hy) (hw j)⟩
end Q473Plus.Lie
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace
variable {p d : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

theorem pair_derived_growth [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (theory : ∀ r, Decomposition r) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M)
    (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (faithful : Function.Injective ρ)
    (comm : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) {a n h k : ℕ} (hn : 2 ≤ n)
    (det : ¬ ∀ j, ∀ y ∈ layer A ⊤ (d^2),
      (p : ℤ_[p])^(a*(n+(2*d^2+12))) ∣ (ρ y *ᵥ v) j)
    {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat d p →+* T) (rowMap : Fin d → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* (Mat d p)ˣ) (H : ℕ → Subgroup G)
    (step : ∀ m, H (m+1) = (⁅H m,H m⁆ : Subgroup G).topologicalClosure)
    (log : G → M) (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (base : Submodule.span ℤ_[p] (log '' (H 0 : Set G)) = ⊤)
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (prod : ∀ x y, ∃ (t : M) (f : I → M), (2 : ℤ_[p]) • t = A (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
          ∀ i, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {log x,log y}) 0 (f i))
    (words : ∀ x y, ∃ f : J → M,
      HasSum f (log ⁅x,y⁆ - A (log x) (log y)) ∧
        ∀ j, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {log x,log y}) 0 (f j))
    (small : ∀ g ∈ H h, ι (ρ (log g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (lift : ∀ g ∈ H h, exp (ι (ρ (log g))) = ι (π g).val)
    (cong : ∀ g ∈ H h, ∃ X, (π g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ H h, ∀ j, (p : ℤ_[p])^k ∣ ((π g).val *ᵥ v - v) j) :
    k ≤ fastConstant theory d a * n * 2^h := by
  have jac (x y z) : A x (A y z) = A (A x y) z + A y (A x z) := by
    apply faithful
    simp only [map_add,comm]
    noncomm_ring
  have eq := pair_derived_span A ⊤ (Module.Finite.fg_top) jac (fun x _ y _ => power x y)
    log cont one inv H step base prod words h
  exact span_growth theory rank A ρ faithful comm v hn det ι rowMap coord π (H h) log
    eq.ge small lift cong fixed
end Q473Plus.Lie.Grid.Model
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace
theorem pair_fast_from_logs {p d : ℕ} [Fact p.Prime] {T M K H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Field K] [Algebra ℚ_[p] K] [CharZero K] [IsAlgClosed K] [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem) (rank : Module.finrank ℤ_[p] M ≤ d^2)
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) 
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat d p)
    (faithful : Function.Injective ρ) (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin d → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat d p)ˣ →* H) (U D : Subgroup (Mat d p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-(g : Mat d p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : Mat d p, ρ x = (p : ℤ_[p])^(2*d^2+12) • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat d p))
    (j : ℤ_[p] →+* K) (hj : Function.Injective j)
    (E : T →+* Module.End K (Fin d → K))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap K (Module.End K (Fin d → K)) (algebraMap ℚ_[p] K z))
    (compat : ∀ X w, E (ι X) w = X.map j *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat d p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin d → K, x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : K, (g : Mat d p).map j *ᵥ x = z • x)
    {h k : ℕ} (rowMap : Fin d → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (τ : G →* (Mat d p)ˣ) (Dg : ℕ → Subgroup G)
    (step : ∀ m, Dg (m+1) = (⁅Dg m,Dg m⁆ : Subgroup G).topologicalClosure)
    (lg : G → M) (clg : Continuous lg) (one : lg 1 = 0) (inv : ∀ x, lg x⁻¹ = -lg x)
    (base : Submodule.span ℤ_[p] (lg '' (Dg 0 : Set G)) = ⊤)
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (prod : ∀ x y, ∃ (t : M) (f : I → M), (2 : ℤ_[p]) • t = A (lg x) (lg y) ∧
        HasSum f (lg (x*y) - (lg x + lg y) - t) ∧
          ∀ i, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f i))
    (words : ∀ x y, ∃ f : J → M,
      HasSum f (lg ⁅x,y⁆ - A (lg x) (lg y)) ∧
        ∀ j, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f j))
    (sm : ∀ g ∈ Dg h, ι (ρ (lg g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (lift : ∀ g ∈ Dg h, exp (ι (ρ (lg g))) = ι (τ g).val)
    (cong : ∀ g ∈ Dg h, ∃ X, (τ g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ Dg h, ∀ j, (p : ℤ_[p])^k ∣ ((τ g).val *ᵥ v - v) j) :
    k ≤ fastBound theory mb d * n * 2^h := by
  have det := no_line_detect mb rank ι cont inj small hn (2*d^2+12) A ρ rep v prim
    π U D sub dev red logs j hj E scalar compat forbid
  exact pair_derived_growth theory rank A ρ faithful rep v hn det ι rowMap coord τ Dg step
    lg clg one inv base power prod words sm lift cong fixed
end Q473Plus.Lie.Grid.Model
open scoped commutatorElement
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace
theorem pair_primary_from_logs {p genus d₀ : ℕ} [Fact p.Prime] {T M H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem) (rank : Module.finrank ℤ_[p] M ≤ (2*genus)^2)
    (ι : Mat (2*genus) p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat (2*genus) p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (C : ℕ → ℕ → ℕ) (D₀ : ℕ)
    (A : M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] M) (ρ : M →ₗ[ℤ_[p]] Mat (2*genus) p)
    (faithful : Function.Injective ρ) (rep : ∀ x y, ρ (A x y) = ρ x * ρ y - ρ y * ρ x)
    (v : Fin (2*genus) → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat (2*genus) p)ˣ →* H) (U D : Subgroup (Mat (2*genus) p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-(g : Mat (2*genus) p) =
      (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ x : M, ∃ X : Mat (2*genus) p, ρ x = (p : ℤ_[p])^(2*(2*genus)^2+12) • X ∧
      (∃ a : Mat (2*genus) p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat (2*genus) p))

    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (S : Set (Mat (2*genus) p))
    (red' : ∀ u v : (Mat (2*genus) p)ˣ, π u = π v → ∀ i k, (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) ∣ u.val i k - v.val i k)
    (sand : ∀ r, 1 ≤ r → r ≤ (2*genus) → Nearby.Sandwich S U (p : ℤ_[p]) (primaryDepth C D₀ genus d₀ p)
      (Nat.log p (C (2*genus^2) (d₀*p^(2*(2*genus)^2)))) r)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L))
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ (2*genus) →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O S (Nat.log p D₀)))
    {h k : ℕ} (rowMap : Fin (2*genus) → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul ℤ_[p] M]
    {G I J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (τ : G →* (Mat (2*genus) p)ˣ) (Dg : ℕ → Subgroup G)
    (step : ∀ m, Dg (m+1) = (⁅Dg m,Dg m⁆ : Subgroup G).topologicalClosure)
    (lg : G → M) (clg : Continuous lg) (one : lg 1 = 0) (inv : ∀ x, lg x⁻¹ = -lg x)
    (base : Submodule.span ℤ_[p] (lg '' (Dg 0 : Set G)) = ⊤)
    (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
    (prod : ∀ x y, ∃ (t : M) (f : I → M), (2 : ℤ_[p]) • t = A (lg x) (lg y) ∧
        HasSum f (lg (x*y) - (lg x + lg y) - t) ∧
          ∀ i, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f i))
    (words : ∀ x y, ∃ f : J → M,
      HasSum f (lg ⁅x,y⁆ - A (lg x) (lg y)) ∧
        ∀ j, Q473Plus.Exact.higherWord A p (Submodule.span ℤ_[p] {lg x,lg y}) 0 (f j))
    (sm : ∀ g ∈ Dg h, ι (ρ (lg g)) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (lift : ∀ g ∈ Dg h, exp (ι (ρ (lg g))) = ι (τ g).val)
    (cong : ∀ g ∈ Dg h, ∃ X, (τ g).val - 1 = (p : ℤ_[p]) • X)
    (fixed : ∀ g ∈ Dg h, ∀ j, (p : ℤ_[p])^k ∣ ((τ g).val *ᵥ v - v) j) :
    k ≤ primaryExponent theory mb C D₀ genus d₀ h p := by
  have hn := primaryDepth_spec C D₀ genus d₀ p
  have forbid := Nearby.nearby_forbid π U D S _ _ _ hn.2 red' sand integers frame
  exact pair_fast_from_logs theory mb rank ι cont inj small hn.1 A ρ faithful rep v prim
    π U D sub dev red logs _ ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective.comp
      (IsFractionRing.injective ℤ_[p] ℚ_[p])) E scalar compat forbid rowMap coord τ Dg step
    lg clg one inv base power prod words sm lift cong fixed
end Q473Plus.Lie.Grid.Model

