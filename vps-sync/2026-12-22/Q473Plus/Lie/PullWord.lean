import Q473Plus.Lie.PairDepth
namespace Q473Plus.Lie
open Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V T : Type}
  [AddCommGroup V] [Module ℤ_[p] V] [AddCommGroup T] [Module ℤ_[p] T]
  [Module.IsTorsionFree ℤ_[p] T]
  (A : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (B : T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T)
  (ι : V →ₗ[ℤ_[p]] T) (inj : Function.Injective ι)
  (rep : ∀ x y, B (ι x) (ι y) = ι (A x y))
  (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
  (power : ∀ x y, A x y ∈ scaled (p : ℤ_[p]) 12 ⊤)
include inj rep jac power in
theorem pull_word (x y : V) (z : T)
    (h : higherWord B p (Submodule.span ℤ_[p] {ι x,ι y}) 0 z) :
    ∃ w, ι w = z ∧ higherWord A p (Submodule.span ℤ_[p] {x,y}) 0 w := by
  let P := LinearMap.range ι
  have pow : ∀ a ∈ P, ∀ b ∈ P, B a b ∈ scaled (p : ℤ_[p]) 12 P := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    obtain ⟨c,_,hc⟩ := power a b
    change (p : ℤ_[p])^12 • c = A a b at hc
    refine ⟨ι c,⟨c,rfl⟩,?_⟩
    change (p : ℤ_[p])^12 • ι c = B (ι a) (ι b)
    rw [rep,← hc,map_smul]
  have mem : z ∈ P := by
    obtain ⟨a,ha,b,hb,l,hl,m,j,k,d,hj,hd,hk,hkj,h3,eq,term⟩ :=
      pair_word (L := P) ⟨x,rfl⟩ ⟨y,rfl⟩ h
    have pos : 0 < (m.map Nat.factorial).prod := by
      clear hj eq
      induction m with
      | nil => simp
      | cons n m ih => exact Nat.mul_pos (Nat.factorial_pos n) ih
    obtain ⟨u,hu⟩ := padicFactor (p := p) d (by rw [eq]; positivity)
    obtain ⟨v,hv,ev⟩ := word_depth p B P jac pow ha hb l hl m hj hd hk hkj h3 eq u hu
      (smul_right_injective T (pow_ne_zero _ (NeZero.ne _))) _ term
    rw [← ev]
    apply P.smul_mem
    have sub : layer B P 1 ≤ P := by
      rw [layer]
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      obtain ⟨w,hw,e⟩ := pow a ha b hb
      exact e ▸ P.smul_mem ((p : ℤ_[p])^12) hw
    exact sub hv
  obtain ⟨w,rfl⟩ := mem
  let L := Submodule.span ℤ_[p] ({x,y} : Set V)
  have sub : Submodule.span ℤ_[p] {ι x,ι y} ≤ L.map ι := by
    apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨x,Submodule.subset_span (by simp),rfl⟩
    · exact ⟨y,Submodule.subset_span (by simp),rfl⟩
  obtain ⟨a,ha,b,hb,l,hl,m,j,k,d,hj,hd,hk,hkj,h3,eq,term⟩ := h
  obtain ⟨u,hu,rfl⟩ := sub ha
  obtain ⟨v,hv,rfl⟩ := sub hb
  have lift (l : List T) (hl : ∀ t ∈ l, t ∈ L.map ι) :
      ∃ s : List V, (∀ t ∈ s, t ∈ L) ∧ s.length = l.length ∧
        ι (nested A u v s) = nested B (ι u) (ι v) l := by
    induction l with
    | nil => exact ⟨[],by simp,rfl,(rep u v).symm⟩
    | cons t l ih =>
      obtain ⟨q,hq,rfl⟩ := hl t (by simp)
      obtain ⟨s,hs,len,e⟩ := ih (fun t ht => hl t (by simp [ht]))
      exact ⟨q::s,by simp only [List.forall_mem_cons]; exact ⟨hq,hs⟩,by simp [len],by rw [nested,nested,← e,rep]⟩
  obtain ⟨s,hs,len,e⟩ := lift l (fun t ht => sub (hl t ht))
  refine ⟨w,rfl,u,hu,v,hv,s,hs,m,j,k,d,hj,by rwa [len],hk,hkj,h3,eq,inj ?_⟩
  rw [map_smul,map_smul,e,term]
end Q473Plus.Lie
