import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Submodule

theorem spanBoundNative72 {K V α β : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder β] (v : α → V) (b : α → β) (s : Set α)
    (p : V) (hp : p ∈ span K (v '' s)) (hne : p ≠ 0) :
    ∃ i ∈ s, p ∈ span K (v '' {j | b j ≤ b i}) := by
  have mono {i j} (h : b i ≤ b j) :
      span K (v '' {a | b a ≤ b i}) ≤ span K (v '' {a | b a ≤ b j}) := by
    apply span_mono
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,le_trans ha h,rfl⟩
  have aux : p = 0 ∨ ∃ i ∈ s, p ∈ span K (v '' {j | b j ≤ b i}) := by
    clear hne
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact Or.inr ⟨i,hi,subset_span ⟨i,le_rfl,rfl⟩⟩
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl | ⟨i,hi,hx⟩
      · simpa using hy
      rcases hy with rfl | ⟨j,hj,hy⟩
      · exact Or.inr ⟨i,hi,by simpa using hx⟩
      rcases le_total (b i) (b j) with h | h
      · exact Or.inr ⟨j,hj,Submodule.add_mem _ (mono h hx) hy⟩
      · exact Or.inr ⟨i,hi,Submodule.add_mem _ hx (mono h hy)⟩
    | smul r x _ hx =>
      rcases hx with rfl | ⟨i,hi,hx⟩
      · exact Or.inl (smul_zero r)
      · exact Or.inr ⟨i,hi,Submodule.smul_mem _ r hx⟩
  exact aux.resolve_left hne

theorem cancelTopNative72 {K V α β : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder β] (v : α → V) (b : α → β) (j : α) (c : V →ₗ[K] K)
    (r : K) (hr : r ≠ 0)
    (hlo : ∀ i, b i < b j → c (v i) = 0)
    (htop : ∀ i, b i = b j → c (v i) = r)
    (hdiff : ∀ i, b i = b j → v i - v j ∈ span K (v '' {i | b i < b j}))
    (p : V) (hp : p ∈ span K (v '' {i | b i ≤ b j})) (hz : c p = 0) :
    p ∈ span K (v '' {i | b i < b j}) := by
  let L := span K (v '' {i | b i < b j})
  let F : V →ₗ[K] V := (r • LinearMap.id) - c.smulRight (v j)
  have hF : ∀ x ∈ span K (v '' {i | b i ≤ b j}), F x ∈ L := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      change b i ≤ b j at hi
      change r • v i - c (v i) • v j ∈ L
      rcases hi.lt_or_eq with hlt | he
      · rw [hlo i hlt,zero_smul,sub_zero]
        exact L.smul_mem r (subset_span ⟨i,hlt,rfl⟩)
      · rw [htop i he,← smul_sub]
        exact L.smul_mem r (hdiff i he)
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact L.smul_mem a hx
  have hm := hF p hp
  change r • p - c p • v j ∈ L at hm
  rw [hz,zero_smul,sub_zero] at hm
  simpa only [inv_smul_smul₀ hr] using L.smul_mem r⁻¹ hm

theorem topControlNative72 {K V α β : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder β] (wf : WellFounded ((· < ·) : β → β → Prop))
    (v : α → V) (b : α → β) (c : α → V →ₗ[K] K)
    (r : K) (hr : r ≠ 0)
    (hlo : ∀ i j, b i < b j → c j (v i) = 0)
    (htop : ∀ i j, b i = b j → c j (v i) = r)
    (hdiff : ∀ i j, b i = b j → v i - v j ∈ span K (v '' {i | b i < b j}))
    (p : V) (hp : p ∈ span K (Set.range v)) (hne : p ≠ 0) :
    ∃ j, c j p ≠ 0 := by
  have aux (t : β) : ∀ j, b j = t → p ∈ span K (v '' {i | b i ≤ b j}) → ∃ k, c k p ≠ 0 := by
    induction t using wf.induction with
    | h t ih =>
      intro j hj hm
      by_cases hz : c j p = 0
      · have hl := cancelTopNative72 v b j (c j) r hr (fun i => hlo i j)
          (fun i => htop i j) (fun i => hdiff i j) p hm hz
        obtain ⟨i,hi,hp'⟩ := spanBoundNative72 v b _ p hl hne
        exact ih (b i) (show b i < t by rw [← hj]; exact hi) i rfl hp'
      · exact ⟨j,hz⟩
  obtain ⟨j,_,hj⟩ := spanBoundNative72 v b Set.univ p (by simpa using hp) hne
  exact aux (b j) j rfl hj

#print axioms topControlNative72
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
