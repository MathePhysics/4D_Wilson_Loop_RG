module

public import CoreLean.BlockFormDirichletScalarKernel
public import CoreLean.SFDirichletSymm

@[expose] public section

/-! Comparing the scalar projections for the block form at the Dirichlet margin. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SequenceAverages SequenceOperators SequenceSymmetry SFBounds CompressedInverse
  PairConcrete SmallFieldDecay SmallFieldBlocks

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The range of the scalar projection is the compressed scalar
operator applied to the retained kernel of the scalar average. -/
theorem scalar_dirichlet_projection_range (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (hK : UnitG' S hG d) (hM : UnitMD S hG d)
    (hQ : ∀ v, piF0 hG d.ΩD v = v →
      piB S hG d.ΩD (Qpseq S d.inN d.log d.U v) = Qpseq S d.inN d.log d.U v) :
    let P := piF0 hG d.ΩD
    let Q := Qpseq S d.inN d.log d.U
    let A := DeltaP S d.inN d.log d.U d.aa
    let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
    Set.range R = {w | ∃ f, P f = f ∧ Q f = 0 ∧ P (A f) = w} := by
  let P := piF0 hG d.ΩD
  let Q := Qpseq S d.inN d.log d.U
  let Qs := QpseqStar S d.inN d.log d.U
  let A := DeltaP S d.inN d.log d.U d.aa
  let F := cinv P A
  let C := piB S hG d.ΩD
  let R := Rop P C F Q Qs
  let B := cinv C (Mop F Q Qs)
  have hP := piF0_idem hG d.ΩD
  have hF := P_cinv (T := A) hP
  have hFP := cinv_P (T := A) hP
  have hR (w) : R w = P w - F (Qs (B (Q (F w)))) := rfl
  change Set.range R = {w | ∃ f, P f = f ∧ Q f = 0 ∧ P (A f) = w}
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    let v := F (R u)
    have hv : P v = v := hF _
    have hQv : C (Q v) = 0 := Q_G_Rop hFP (piB_idem S hG d.ΩD) hM u
    rw [hQ v hv] at hQv
    refine ⟨v, hv, hQv, ?_⟩
    change P (A (F (R u))) = R u
    rw [P_T_cinv hP hK, hR, map_sub, hP, hF]
  · rintro ⟨f, hf, hq, he⟩
    have fw : F w = f := by
      calc
        F w = F (P (A f)) := congrArg F he.symm
        _ = F (A (P f)) := by rw [hFP, hf]
        _ = P f := cinv_T_P hP hK f
        _ = f := hf
    have hw : P w = w := by rw [← he, hP]
    refine ⟨w, ?_⟩
    rw [hR, hw, fw, hq, map_zero, map_zero, map_zero, sub_zero]
-- Two compressed ranges are compared on the same weighted scalar pairing.
/-- At the manuscript's Dirichlet margin the two scalar projections have
the same range and agree as operators, once the scalar and data units
and the compatibility of the averages with the compressions hold. -/
theorem scalar_projection_eq_torus_at_margin (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (ΩD : Set (Tor (ellT S.L S.mT))) (hd : d.ΩD = S.ef ⁻¹' ΩD)
    (hMargin : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hKD : UnitG' S hG d) (hMD : UnitMD S hG d)
    (hKT : UnitG' S hG { d with ΩD := Set.univ })
    (hMT : UnitMD S hG { d with ΩD := Set.univ })
    (hQD : ∀ f, piF0 hG d.ΩD f = f →
      piB S hG d.ΩD (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f)
    (hQT : ∀ f, piF0 hG Set.univ f = f →
      piB S hG Set.univ (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f) :
    RsD S hG d.inN d.log d.U d.aa d.ΩD = RsD S hG d.inN d.log d.U d.aa Set.univ := by
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let T := RsD S hG d.inN d.log d.U d.aa Set.univ
  let P := piF0 hG d.ΩD
  let I := piF0 (n := SequenceAverages.N0 S) hG Set.univ
  let Q := Qpseq S d.inN d.log d.U
  let A := DeltaP S d.inN d.log d.U d.aa
  let dT : Data S N := { d with ΩD := Set.univ }
  have hproj (f : Form0 N (SequenceAverages.N0 S)) (hf : ∀ x, x ∉ d.ΩD → f x = 0) :
      P f = I f := by
    funext x
    change d.ΩD.indicator (fun z => piProj hG (f z)) x =
      Set.univ.indicator (fun z => piProj hG (f z)) x
    rw [Set.indicator_of_mem (Set.mem_univ x)]
    by_cases hx : x ∈ d.ΩD
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hf x hx]
      simp [piProj]
  have hAgree (f : Form0 N (SequenceAverages.N0 S)) (hf : Q f = 0) : P f = I f ∧ P (A f) = I (A f) := by
    have hs x (hx : x ∉ d.ΩD) : f x = 0 ∧ A f x = 0 :=
      scalar_avg_kernel_delta_supported S d.inN d.log d.U d.aa ΩD hMargin f hf x
        (fun hh => hx (hd.symm ▸ hh))
    exact ⟨hproj f (fun x hx => (hs x hx).1), hproj (A f) (fun x hx => (hs x hx).2)⟩
  have hRD := scalar_dirichlet_projection_range S hG d hKD hMD hQD
  have hRT := scalar_dirichlet_projection_range S hG dT hKT hMT hQT
  change Set.range R = {w | ∃ f, P f = f ∧ Q f = 0 ∧ P (A f) = w} at hRD
  change Set.range T = {w | ∃ f, I f = f ∧ Q f = 0 ∧ I (A f) = w} at hRT
  have hRange : Set.range R = Set.range T := by
    rw [hRD, hRT]
    ext w
    constructor
    · rintro ⟨f, hP, hQ, hA⟩
      exact ⟨f, (hAgree f hQ).1.symm.trans hP, hQ, (hAgree f hQ).2.symm.trans hA⟩
    · rintro ⟨f, hI, hQ, hA⟩
      exact ⟨f, (hAgree f hQ).1.trans hI, hQ, (hAgree f hQ).2.trans hA⟩
  have hIdR (x) : R (R x) = R x :=
    Rop_idem (piF0_idem hG d.ΩD) (P_cinv (piF0_idem hG d.ΩD))
      (cinv_P (piF0_idem hG d.ΩD)) (piB_idem S hG d.ΩD) hMD x
  have hIdT (x) : T (T x) = T x :=
    Rop_idem (piF0_idem hG Set.univ) (P_cinv (piF0_idem hG Set.univ))
      (cinv_P (piF0_idem hG Set.univ)) (piB_idem S hG Set.univ) hMT x
  have hRfix (x) : R (T x) = T x := by
    have h : T x ∈ Set.range T := ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hRange.symm ▸ h
    rw [← hz, hIdR]
  have hTfix (x) : T (R x) = R x := by
    have h : R x ∈ Set.range R := ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hRange ▸ h
    rw [← hz, hIdT]
  let B := pairForm0 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hsR (u v : Form0 N (SequenceAverages.N0 S)) : B (R u) v = B u (R v) :=
    RsD_symm S hG d hKD hMD u v
  have hsT (u v : Form0 N (SequenceAverages.N0 S)) : B (T u) v = B u (T v) :=
    RsD_symm S hG dT hKT hMT u v
  have hB := pairForm0_nondegenerate (N := N) (n := SequenceAverages.N0 S) (a0_pos S)
  change R = T
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply hB.1
  intro w
  rw [show pairForm0 (aC S) (R v - T v) w = B (R v) w - B (T v) w by
    change B (R v - T v) w = _
    rw [map_sub, LinearMap.sub_apply]]
  have he : B (R v) w = B (T v) w := by
    calc
      B (R v) w = B v (R w) := hsR _ _
      _ = B v (T (R w)) := by rw [hTfix]
      _ = B (T v) (R w) := (hsT _ _).symm
      _ = B (R (T v)) w := (hsR _ _).symm
      _ = B (T v) w := by rw [hRfix]
  rw [he, sub_self]

/-- The scalar average of a retained Lie-algebra field is already
fixed by the block compression when the domain contains the first layer. -/
theorem scalar_average_retained (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ D)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (v : Form0 N (SequenceAverages.N0 S)) (hv : piF0 hG D v = v) :
    piB S hG D (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v) =
      Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v := by
  classical
  have hp (x : Site (SequenceAverages.N0 S)) : D.indicator (fun z => piProj hG (v z)) x = v x :=
    congrFun hv x
  have hzero (x : Site (SequenceAverages.N0 S)) (hx : x ∉ D) : v x = 0 := by
    have h := hp x
    rwa [Set.indicator_of_notMem hx, eq_comm] at h
  have hvπ (x : Site (SequenceAverages.N0 S)) : piProj hG (v x) = v x := by
    by_cases hx : x ∈ D
    · have h := hp x
      rwa [Set.indicator_of_mem hx] at h
    · simp [hzero x hx, piProj]
  funext b
  rw [piB_apply]
  let y := ptOfBP S b
  obtain ⟨hy, hb⟩ := ptOfBP_spec S b
  change (if y ∈ BD S D then piProj hG (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U v b)
    else 0) = _
  by_cases hyD : y ∈ BD S D
  · rw [ite_eq_left hyD, Qpseq_eq S, avgW_blk S.toDomSeq (Wf S U) hy, proj_smul, proj_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [proj_Ad hG (hW y hy x hx), hvπ]
  · have hbc (x : Site (SequenceAverages.N0 S)) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
        bc S.toDomSeq x = y := by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hy
      have hz' : bc S.toDomSeq z = y := hz
      exact ((fiber_eq S.toDomSeq z x).mpr (by rw [hz']; exact (Finset.mem_filter.mp hx).2)).trans hz'
    have hsc (x : Site (SequenceAverages.N0 S)) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
        S.toDomSeq.sc x = S.toDomSeq.sc y := by rw [← sc_bc S.toDomSeq x, hbc x hx]
    have hy0 : S.toDomSeq.sc y = 0 := by
      by_contra hn
      apply hyD
      refine (mem_BD S).mpr ⟨hy, fun x hx => hD x ?_⟩
      exact S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff x 1).mpr (by rw [hsc x hx]; omega))
    have hyN : y ∉ D := by
      intro h
      apply hyD
      refine (mem_BD S).mpr ⟨hy, fun x hx => ?_⟩
      have he := hbc x hx
      have hz := (hsc x hx).trans hy0
      have hxy : x = y := by
        have hc : Blocks.cen S.toDomSeq.L 0 x = x := by
          funext i
          simp [Blocks.cen, Blocks.cen1, Blocks.half]
        simpa only [bc, hz, hc] using he
      rwa [hxy]
    have hb0 : b.1.1 = 0 := by
      rw [← hb]
      exact hy0
    rw [ite_eq_right hyD, Qpseq_scale_zero S _ _ U v b hb0]
    exact (hzero y hyN).symm

/-- After the scalar and block inverses exist, the vector operator
on the Dirichlet domain is the compression of the torus operator. -/
theorem deltaAD_eq_torus_at_margin (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S))
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hMargin : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, S.ef ⁻¹' ΩD⟩
    let dT : Data S N := { d with ΩD := Set.univ }
    UnitG' S hG d → UnitMD S hG d → UnitG' S hG dT → UnitMD S hG dT →
      DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) =
        DeltaAD S hG d.inN d.log d.U d.aa Set.univ (aC_ne S) := by
  dsimp only
  intro hKD hMD hKT hMT
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  have hD (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Ω 1) : x ∈ D :=
    hMargin (S.ef x) hx (S.ef x)
      (by rw [dist_self]; exact mul_nonneg (by norm_num) (SeqDom.sp_pos S.Lpos 1).le)
  have hQD := scalar_average_retained S hG U D hD hW
  have hQT := scalar_average_retained S hG U Set.univ (fun _ _ => Set.mem_univ _) hW
  have h := scalar_projection_eq_torus_at_margin S hG d ΩD rfl hMargin hKD hMD hKT hMT hQD hQT
  unfold DeltaAD
  rw [h]

end CoreLean.BlockFormDirichlet
