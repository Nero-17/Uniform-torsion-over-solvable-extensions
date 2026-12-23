import Mathlib
namespace D11Limit



open Filter

namespace Q473.CE74

/-- Irreducibility is expressed by density of every nonempty open.
The index can be infinite. -/
theorem escaping2896 {X R : Type*} [TopologicalSpace X]
    (irr : ∀ U : Set X, IsOpen U → U.Nonempty → Dense U)
    (point : R → X) (idx : R → WithTop ℕ)
    (Z : ℕ → Set X) (closed : ∀ i, IsClosed (Z i))
    (proper : ∀ i, ((Z i)ᶜ).Nonempty)
    (enumerate : ∀ C : Set X, IsClosed C → C ≠ Set.univ → ∃ i, Z i = C)
    (unbounded : ∀ U : Set X, IsOpen U → Dense U →
      ∀ n : ℕ, ∃ r, point r ∈ U ∧ (n : WithTop ℕ) < idx r) :
    ∃ r : ℕ → R, (∀ C : Set X, IsClosed C → C ≠ Set.univ →
      ∀ᶠ n in atTop, point (r n) ∉ C) ∧
      ∀ b : ℕ, ∀ᶠ n in atTop, (b : WithTop ℕ) < idx (r n) := by
  have opens : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ∀ i ≤ n, U ⊆ (Z i)ᶜ := by
    intro n
    induction n with
    | zero =>
      refine ⟨(Z 0)ᶜ, (closed 0).isOpen_compl, proper 0, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact Set.Subset.rfl
    | succ n ih =>
      obtain ⟨U, ho, hu, h⟩ := ih
      have hv := (closed (n+1)).isOpen_compl
      obtain ⟨x, hx, hy⟩ := (irr U ho hu).exists_mem_open hv (proper (n+1))
      refine ⟨U ∩ (Z (n+1))ᶜ, ho.inter hv, ⟨x, by constructor <;> assumption⟩, ?_⟩
      intro i hi y hy
      by_cases e : i = n+1
      · subst i
        exact hy.2
      · exact h i (by omega) hy.1
  choose U ho hu hav using opens
  choose r hr hb using fun n => unbounded (U n) (ho n) (irr _ (ho n) (hu n)) n
  refine ⟨r, ?_, ?_⟩
  · intro C hc hp
    obtain ⟨i, rfl⟩ := enumerate C hc hp
    filter_upwards [eventually_ge_atTop i] with n hn
    exact hav n i hn (hr n)
  · intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact lt_of_le_of_lt (by exact_mod_cast hn : (b : WithTop ℕ) ≤ ↑n) (hb n)

end Q473.CE74




open Filter Topology

namespace Q473.CE74.B2896PairB

theorem infinite_index_limit {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X]
    (idx : X → WithTop ℕ) (u : ℕ → X)
    (isolated : ∀ x, idx x ≠ ⊤ → IsOpen ({x} : Set X))
    (growth : ∀ m : WithTop ℕ, m ≠ ⊤ → ∀ᶠ n in atTop, m < idx (u n)) :
    ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 x) ∧ idx x = ⊤ := by
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq u
  refine ⟨x, φ, hφ, hx, ?_⟩
  by_contra hf
  have heq : ∀ᶠ n in atTop, u (φ n) = x :=
    hx ((isolated x hf).mem_nhds (Set.mem_singleton x))
  have hgt : ∀ᶠ n in atTop, idx x < idx (u (φ n)) :=
    hφ.tendsto_atTop.eventually (growth (idx x) hf)
  obtain ⟨n, hn, hlt⟩ := (heq.and hgt).exists
  rw [hn] at hlt
  exact (lt_irrefl _) hlt

end Q473.CE74.B2896PairB



namespace Q473.B2896Two

/-- Convergence is expressed by stabilization of images at each finite
level. Separation is closedness of the product in the profinite topology.
The fibre is a transitive G-set with a marked coset. -/
theorem finiteLevels {G I X : Type*} [Group G]
    (D H : Subgroup G) (A : ℕ → Subgroup G) (U : I → Subgroup G)
    (surj : ∀ n g, ∃ a ∈ A n, ∃ d ∈ D, g = a * d)
    (conv : ∀ j, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ A n, ∃ h ∈ H, ∃ u ∈ U j, a = h * u)
    (closed : ∀ g : G, (∀ j, ∃ h ∈ H, ∃ u ∈ U j, ∃ d ∈ D, g = h * u * d) →
      ∃ h ∈ H, ∃ d ∈ D, g = h * d)
    (x : ℕ → X) (proper : Set X → Prop)
    (avoid : ∀ C, proper C → ∃ N : ℕ, ∀ n ≥ N, x n ∉ C)
    (F : I → Type*) [∀ j, MulAction G (F j)] (o : ∀ j, F j)
    (orbit : ∀ j (y : F j), ∃ g : G, g • o j = y)
    (stab : ∀ j, ∀ h ∈ H, ∀ u ∈ U j, (h * u) • o j = o j)
    (Y : I → Type*) (π : ∀ j, Y j → X) (bad : ∀ j, Set (Y j) → Prop)
    (lift : ∀ j n, (∀ a ∈ A n, a • o j = o j) → ∃ y, π j y = x n)
    (finiteMap : ∀ j C, bad j C → proper (π j '' C)) :
    (∀ g : G, ∃ h ∈ H, ∃ d ∈ D, g = h * d) ∧
    ∀ j, (∀ y z : F j, ∃ d ∈ D, d • y = z) ∧
      ∃ N : ℕ, (∀ n ≥ N, ∀ a ∈ A n, a • o j = o j) ∧
        (∀ n ≥ N, ∃ y, π j y = x n) ∧
        (∀ C, bad j C → ∃ n ≥ N, ∃ y, π j y = x n ∧ y ∉ C) := by
  have full : ∀ g : G, ∃ h ∈ H, ∃ d ∈ D, g = h * d := by
    intro g
    apply closed g
    intro j
    obtain ⟨N, hn⟩ := conv j
    obtain ⟨a, ha, d, hd, rfl⟩ := surj N g
    obtain ⟨h, hh, u, hu, rfl⟩ := hn N le_rfl a ha
    exact ⟨h, hh, u, hu, d, hd, rfl⟩
  refine ⟨full, ?_⟩
  intro j
  have reach : ∀ y : F j, ∃ d ∈ D, d • o j = y := by
    intro y
    obtain ⟨g, rfl⟩ := orbit j y
    obtain ⟨h, hh, d, hd, e⟩ := full g⁻¹
    have eg : g = d⁻¹ * h⁻¹ := by rw [← mul_inv_rev, ← e, inv_inv]
    have fix : h⁻¹ • o j = o j := by
      simpa using stab j h⁻¹ (H.inv_mem hh) 1 (U j).one_mem
    exact ⟨d⁻¹, D.inv_mem hd, by rw [eg, mul_smul, fix]⟩
  constructor
  · intro y z
    obtain ⟨a, ha, rfl⟩ := reach y
    obtain ⟨b, hb, rfl⟩ := reach z
    exact ⟨b * a⁻¹, D.mul_mem hb (D.inv_mem ha), by rw [mul_smul, inv_smul_smul]⟩
  obtain ⟨N, hn⟩ := conv j
  have fixed : ∀ n ≥ N, ∀ a ∈ A n, a • o j = o j := by
    intro n hN a ha
    obtain ⟨h, hh, u, hu, rfl⟩ := hn n hN a ha
    exact stab j h hh u hu
  refine ⟨N, fixed, fun n h => lift j n (fixed n h), ?_⟩
  intro C hC
  obtain ⟨M, hm⟩ := avoid _ (finiteMap j C hC)
  obtain ⟨y, hy⟩ := lift j (max N M) (fixed _ (le_max_left _ _))
  exact ⟨max N M, le_max_left _ _, y, hy,
    fun h => hm _ (le_max_right _ _) ⟨y, h, hy⟩⟩

end Q473.B2896Two

open Filter Topology

theorem compose_d11_limit {X R S G I : Type} [TopologicalSpace X]
    [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S] [Group G]
    (irr : ∀ U : Set X, IsOpen U → U.Nonempty → Dense U)
    (point : R → X) (image : R → S) (idx : S → WithTop ℕ)
    (Z : ℕ → Set X) (closedZ : ∀ i, IsClosed (Z i))
    (properZ : ∀ i, ((Z i)ᶜ).Nonempty)
    (enumerate : ∀ C : Set X, IsClosed C → C ≠ Set.univ → ∃ i, Z i = C)
    (unbounded : ∀ U : Set X, IsOpen U → Dense U →
      ∀ n : ℕ, ∃ r, point r ∈ U ∧ (n : WithTop ℕ) < idx (image r))
    (isolated : ∀ x, idx x ≠ ⊤ → IsOpen ({x} : Set S))
    (group : S → Subgroup G) (D : Subgroup G) (U : I → Subgroup G)
    (surj : ∀ r g, ∃ a ∈ group (image r), ∃ d ∈ D, g = a * d)
    (conv : ∀ (v : ℕ → S) s, Tendsto v atTop (𝓝 s) →
      ∀ j, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ group (v n),
        ∃ h ∈ group s, ∃ u ∈ U j, a = h * u)
    (closed : ∀ s (g : G), (∀ j, ∃ h ∈ group s, ∃ u ∈ U j, ∃ d ∈ D, g = h * u * d) →
      ∃ h ∈ group s, ∃ d ∈ D, g = h * d)
    (F : S → I → Type) [∀ s j, MulAction G (F s j)] (o : ∀ s j, F s j)
    (orbit : ∀ s j (y : F s j), ∃ g : G, g • o s j = y)
    (stab : ∀ s j, ∀ h ∈ group s, ∀ u ∈ U j, (h * u) • o s j = o s j)
    (Y : S → I → Type) (π : ∀ s j, Y s j → X) (bad : ∀ s j, Set (Y s j) → Prop)
    (lift : ∀ s j r, (∀ a ∈ group (image r), a • o s j = o s j) →
      ∃ y, π s j y = point r)
    (finiteMap : ∀ s j C, bad s j C →
      IsClosed (π s j '' C) ∧ π s j '' C ≠ Set.univ) :
    ∃ (r : ℕ → R) (s : S) (φ : ℕ → ℕ),
      (∀ C : Set X, IsClosed C → C ≠ Set.univ → ∀ᶠ n in atTop, point (r n) ∉ C) ∧
      (∀ b : ℕ, ∀ᶠ n in atTop, (b : WithTop ℕ) < idx (image (r n))) ∧
      StrictMono φ ∧ Tendsto (fun n => image (r (φ n))) atTop (𝓝 s) ∧ idx s = ⊤ ∧
      (∀ g : G, ∃ h ∈ group s, ∃ d ∈ D, g = h * d) ∧
      ∀ j, (∀ y z : F s j, ∃ d ∈ D, d • y = z) ∧
        ∃ N : ℕ, (∀ n ≥ N, ∀ a ∈ group (image (r (φ n))), a • o s j = o s j) ∧
          (∀ n ≥ N, ∃ y, π s j y = point (r (φ n))) ∧
          (∀ C, bad s j C → ∃ n ≥ N, ∃ y, π s j y = point (r (φ n)) ∧ y ∉ C) := by
  obtain ⟨r, avoid, grow⟩ := Q473.CE74.escaping2896 irr point (idx ∘ image)
    Z closedZ properZ enumerate unbounded
  have growth : ∀ m : WithTop ℕ, m ≠ ⊤ →
      ∀ᶠ n in atTop, m < idx (image (r n)) := by
    intro m hm
    lift m to ℕ using hm
    exact grow m
  obtain ⟨s, φ, hφ, hs, hi⟩ := Q473.CE74.B2896PairB.infinite_index_limit
    idx (fun n => image (r n)) isolated growth
  refine ⟨r, s, φ, avoid, grow, hφ, hs, hi, ?_⟩
  exact Q473.B2896Two.finiteLevels D (group s) (fun n => group (image (r (φ n)))) U
    (fun n => surj (r (φ n))) (conv _ s hs) (closed s)
    (fun n => point (r (φ n))) (fun C => IsClosed C ∧ C ≠ Set.univ)
    (fun C hC => eventually_atTop.1 (hφ.tendsto_atTop.eventually (avoid C hC.1 hC.2)))
    (F s) (o s) (orbit s) (stab s) (Y s) (π s) (bad s)
    (fun j n => lift s j (r (φ n))) (finiteMap s)

end D11Limit
