import Mathlib

open scoped Pointwise Topology

namespace Q473.S11_2896_ProductClosed

theorem mem_product {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (H D : Subgroup G) (hH : IsClosed (H : Set G)) (hD : IsClosed (D : Set G))
    (U : ι → Subgroup G) (normal : ∀ j, (U j).Normal)
    (basis : (𝓝 (1 : G)).HasBasis (fun _ : ι => True) (fun j => (U j : Set G)))
    (g : G) (layers : ∀ j, ∃ h ∈ H, ∃ u ∈ U j, ∃ d ∈ D, g = h * u * d) :
    g ∈ (H : Set G) * (D : Set G) := by
  let S := (fun z : G × G => z.1 * z.2) '' ((H : Set G) ×ˢ (D : Set G))
  have closed : IsClosed S :=
    ((hH.isCompact.prod hD.isCompact).image (continuous_fst.mul continuous_snd)).isClosed
  have hg : g ∈ S := by
    by_contra hn
    have nh : (fun x : G => g * x) ⁻¹' Sᶜ ∈ 𝓝 (1 : G) := by
      apply (closed.isOpen_compl.preimage ((continuous_const : Continuous (fun _ : G => g)).mul continuous_id)).mem_nhds
      simpa [Set.mem_preimage] using hn
    obtain ⟨j, _, sub⟩ := basis.mem_iff.mp nh
    obtain ⟨h, hh, u, hu, d, hd, eq⟩ := layers j
    have hm : d⁻¹ * u⁻¹ * d ∈ U j := by
      simpa only [inv_inv] using (normal j).conj_mem u⁻¹ ((U j).inv_mem hu) d⁻¹
    have bad : g * (d⁻¹ * u⁻¹ * d) ∉ S := sub hm
    apply bad
    exact ⟨(h,d), ⟨hh,hd⟩, by change h * d = _; rw [eq]; group⟩
  obtain ⟨⟨h,d⟩, ⟨hh,hd⟩, he⟩ := hg
  exact ⟨h, hh, d, hd, he⟩

end Q473.S11_2896_ProductClosed
