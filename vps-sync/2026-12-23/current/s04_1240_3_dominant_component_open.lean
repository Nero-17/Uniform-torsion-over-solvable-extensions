import Mathlib
open CategoryTheory Topology Set
namespace AlgebraicGeometry.Q473.DominantComponent1240

variable {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]

private theorem meet_open {U V : Set T} (hu : IsOpen U) (hv : IsOpen V)
    (u : U.Nonempty) (v : V.Nonempty) : (U ∩ V).Nonempty := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  obtain ⟨z,_,hz,hw⟩ := PreirreducibleSpace.isPreirreducible_univ U V hu hv
    ⟨a,mem_univ _,ha⟩ ⟨b,mem_univ _,hb⟩
  exact ⟨z,hz,hw⟩

private theorem constant_open {s : Set T} (hs : IsConstructible s) :
    ∃ U : Set T, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, ∀ y ∈ U, (x ∈ s ↔ y ∈ s) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    by_cases h : U.Nonempty
    · exact ⟨U,hU,h,fun _ hx _ hy => iff_of_true hx hy⟩
    · exact ⟨univ,isOpen_univ,univ_nonempty,fun x _ y _ =>
        iff_of_false (fun hx => h ⟨x,hx⟩) (fun hy => h ⟨y,hy⟩)⟩
  | union s hs t ht ihs iht =>
    obtain ⟨U,hu,u,cu⟩ := ihs
    obtain ⟨V,hv,v,cv⟩ := iht
    exact ⟨U ∩ V,hu.inter hv,meet_open hu hv u v,fun x hx y hy =>
      or_congr (cu x hx.1 y hy.1) (cv x hx.2 y hy.2)⟩
  | compl s hs ih =>
    obtain ⟨U,hu,u,cu⟩ := ih
    exact ⟨U,hu,u,fun x hx y hy => not_congr (cu x hx y hy)⟩

theorem dominant_component_open {X Y : Scheme} [IsNoetherian Y] [IrreducibleSpace Y]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (C : Set X) (hC : C ∈ irreducibleComponents X) (hd : Dense (f '' C)) :
    ∃ U : Set Y, IsOpen U ∧ Dense U ∧ U ⊆ f '' C := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have ho := (isClosed_of_mem_irreducibleComponents C hC).isOpen_compl
  have hc : IsConstructible C := by
    simpa only [compl_compl] using
      ((TopologicalSpace.NoetherianSpace.isCompact Cᶜ).isConstructible ho).compl
  obtain ⟨U,hu,u,cu⟩ := constant_open (f.isConstructible_image hc)
  obtain ⟨y,hy,fy⟩ := dense_iff_inter_open.mp hd U hu u
  exact ⟨U,hu,dense_iff_inter_open.mpr (fun V hv v => meet_open hv hu v u),
    fun x hx => (cu x hx y hy).mpr fy⟩

end AlgebraicGeometry.Q473.DominantComponent1240
