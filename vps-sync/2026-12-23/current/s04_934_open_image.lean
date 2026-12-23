import Mathlib

open CategoryTheory Topology Filter

namespace AlgebraicGeometry.Q473.OpenImage934

private theorem stable_at_generic {T : Type*} [TopologicalSpace T] {η : T}
    (hη : IsGenericPoint η Set.univ) {s : Set T} (hs : IsConstructible s) :
    ∀ᶠ x in 𝓝 η, x ∈ s ↔ η ∈ s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases h : η ∈ U
    · filter_upwards [hU.mem_nhds h] with x hx
      exact iff_of_true hx h
    · exact Eventually.of_forall fun x =>
        iff_of_false (fun hx => h ((hη.specializes (Set.mem_univ x)).mem_open hU hx)) h
  | union s hs t ht ihs iht =>
    filter_upwards [ihs, iht] with x hx hy
    exact or_congr hx hy
  | compl s hs ih =>
    filter_upwards [ih] with x hx
    exact not_congr hx

theorem generic_notMem_closure_image {X S : Scheme} [IsNoetherian S] [IsIntegral S]
    (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (η : S) (hη : IsGenericPoint η Set.univ)
    (W : Set X) (hW : IsOpen W) (h : η ∉ f '' W) :
    η ∉ closure (f '' W) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have hc : IsConstructible (f '' W) :=
    f.isConstructible_image ((TopologicalSpace.NoetherianSpace.isCompact W).isConstructible hW)
  have hn : (f '' W)ᶜ ∈ 𝓝 η := by
    filter_upwards [stable_at_generic hη hc] with x hx
    exact fun h' => h (hx.mp h')
  have hi := mem_interior_iff_mem_nhds.mpr hn
  rw [interior_compl] at hi
  exact hi

#print axioms generic_notMem_closure_image
end AlgebraicGeometry.Q473.OpenImage934
