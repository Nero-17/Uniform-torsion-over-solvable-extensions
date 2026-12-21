import Q473HilbertComponent

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert473_open_of_finite_bijective {X Y : Scheme.{0}}
    (g : X ⟶ Y) [IsFinite g] (bij : Function.Bijective g) : IsOpenMap g := by
  intro V hv
  have closed : IsClosedMap g := g.isClosedMap
  have eq : g '' V = (g '' Vᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ ⟨z,hz,ez⟩
      exact hz ((bij.1 ez).symm ▸ hx)
    · intro hy
      obtain ⟨x,rfl⟩ := bij.2 y
      exact ⟨x,by by_contra h; exact hy ⟨x,h,rfl⟩,rfl⟩
  rw [eq]
  exact (closed _ hv.isClosed_compl).isOpen_compl

theorem hilbert473_open_of_chart_maps {X Y : Scheme.{0}}
    (U : X.OpenCover.{0}) (g : X ⟶ Y) (f : ∀ i, U.X i ⟶ Y)
    (glue : ∀ i, U.f i ≫ g = f i) (op : ∀ i, IsOpenMap (f i)) :
    IsOpenMap g := by
  intro V hv
  have eq : g '' V = ⋃ i, (f i) '' ((U.f i) ⁻¹' V) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht⟩ := U.covers x
      refine Set.mem_iUnion.mpr ⟨U.idx x, t, ?_, ?_⟩
      · change U.f (U.idx x) t ∈ V
        rwa [ht]
      · rw [← glue]
        change g (U.f (U.idx x) t) = g x
        rw [ht]
    · intro hy
      obtain ⟨i,t,ht,et⟩ := Set.mem_iUnion.mp hy
      rw [← glue] at et
      exact ⟨U.f i t,ht,et⟩
  rw [eq]
  exact isOpen_iUnion fun i => op i _ (hv.preimage (U.f i).continuous)

theorem hilbert473_integral_of_chart_maps {X Y : Scheme.{0}}
    [IsReduced X] [IsIntegral Y] (U : X.OpenCover.{0})
    (g : X ⟶ Y) (bij : Function.Bijective g)
    (f : ∀ i, U.X i ⟶ Y) (glue : ∀ i, U.f i ≫ g = f i)
    (op : ∀ i, IsOpenMap (f i))
    (chart : ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V) :
    IsIntegral X :=
  hilbert473_integral_of_open_charts g bij chart
    (hilbert473_open_of_chart_maps U g f glue op)

end Q473Plus.Effect.Payload
