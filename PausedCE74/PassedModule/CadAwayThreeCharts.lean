import CadAwayOverlap

namespace Q473Plus.Cad

theorem away_three_charts2970 {A K : Type*} [CommRing A] [Field K]
    (d e f : A) (y : A →+* K)
    (zd : Localization.Away d →+* K) (ze : Localization.Away e →+* K)
    (zf : Localization.Away f →+* K)
    (hd : ∀ a, zd (algebraMap A (Localization.Away d) a) = y a)
    (he : ∀ a, ze (algebraMap A (Localization.Away e) a) = y a)
    (hf : ∀ a, zf (algebraMap A (Localization.Away f) a) = y a) :
    ∃ (i : Localization.Away d →+* Localization.Away (d * e * f))
      (j : Localization.Away e →+* Localization.Away (d * e * f))
      (k : Localization.Away f →+* Localization.Away (d * e * f)),
      ∃! z : Localization.Away (d * e * f) →+* K,
        z.comp i = zd ∧ z.comp j = ze ∧ z.comp k = zf := by
  obtain ⟨i,j,hi,hj,u,hu,_⟩ := away_overlap2970 d e y zd ze hd he
  have hbase (a : A) : u (algebraMap A (Localization.Away (d * e)) a) = y a := by
    rw [← hi]
    exact (DFunLike.congr_fun hu.1 (algebraMap A (Localization.Away d) a)).trans (hd a)
  obtain ⟨l,k,hl,hk,z,hz,_⟩ := away_overlap2970 (d * e) f y u zf hbase hf
  refine ⟨l.comp i, l.comp j, k, z, ⟨?_, ?_, hz.2⟩, ?_⟩
  · exact (congrArg (fun m => RingHom.comp m i) hz.1).trans hu.1
  · exact (congrArg (fun m => RingHom.comp m j) hz.1).trans hu.2
  · intro w hw
    apply away_overlap_unique2970 (d * e * f) y
    · intro a
      rw [← hk]
      exact (DFunLike.congr_fun hw.2.2 (algebraMap A (Localization.Away f) a)).trans (hf a)
    · intro a
      rw [← hk]
      exact (DFunLike.congr_fun hz.2 (algebraMap A (Localization.Away f) a)).trans (hf a)

end Q473Plus.Cad

