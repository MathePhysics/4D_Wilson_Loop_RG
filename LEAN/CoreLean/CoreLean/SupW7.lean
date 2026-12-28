module

public import CoreLean.SupW6

@[expose] public section

/-! # The fields of the family `𝒟G'_ω` in the supremum norms

BALABAN_CORE.tex, l. 9917. The bound (`supD_bound`, from `walk_profile_all` and `sup_diffSel_le`, the transport of the
bonds bounded at the frame of the first cube), the locality (`supD_local`: `walkTerm_local_quad` and `diffSel_local`),
the holomorphy (`supD_holo`: `walk_holo` and `diffSel_move_analyticAt`), and the covariance (`supD_cov`:
`walkTerm_cov_complex` and `diffSel_cov`) of the terms `fac·𝒟G'_ω`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse SFAnalytic
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **(W1) bound of `fac·𝒟G'_ω`** at a quadruple at which the field norms of the walk term have the bound of
`walk_fieldNorm_bound` and the first cube has a frame. -/
lemma supD_bound {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {RW : ℕ} (β : ℝ) (𝒟 : Option (Bool × Fin 4)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (Φ : Quad S N) {F t r Bw Bs θ δ : ℝ}
    (hF0 : 0 ≤ F) (hF : F ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ θ) (hδr : δ ≤ r) (hδ : 0 ≤ δ)
    (hBs : 6 * S.L * Real.exp (5 * δ) * Bw ≤ Bs)
    (hBnd : ∀ (f : Fine → Mat) (y : Bp S), y.1 ∈ enl q 4 →
      retainedBlockNorm Φ.U β (.field 1) (fun _ => WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
        (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD Φ.U r)) q l f) y ≤
        (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ l.length *
          ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
            Real.exp (-(r * (scalarWalk hD RW Fact.out q l hq hc).dist y.1 y'.1)) * nrmB S f y')
    (hFr : ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        x + unit _ ν ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → Φ.U ν x = V ν x) ∧
      ∀ y : Bp S, VectorBlockTransports S V y 2)
    (f : Fine → Mat) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk Φ.U (supFac S 𝒟 • diffSel Φ.U 𝒟
        (WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
          q l f)) y ≤
      Bs * θ ^ l.length * vectorBlockSpacing S y.1 ^ (supExp 𝒟) *
        ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl (WalksG.lastCube q l) (0 + 4)),
          Real.exp (-(δ * (scalarWalk hD RW Fact.out q l hq hc).dist y.1 z.1)) *
            (sourceKind (N := N) (S := S)).blk Φ.U f z := by
  have hθ0 : 0 ≤ θ := ht0.trans ht
  have hb : 0 ≤ Bw * θ ^ l.length := mul_nonneg (hF0.trans hF) (pow_nonneg hθ0 _)
  have hT := walk_profile_all hme heM hD hM₃ β q l hq hc Φ hF0 hF ht0 ht hδr hBnd f
  obtain ⟨V, hUV, hVT⟩ := hFr
  have hAd : ∀ μ, ∀ x ∈ blockOf y, Dfw 1 Φ.U μ ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) •
      WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
        q l f) (x - unit _ μ) ≠ 0 → ∀ Z : Mat, ‖Ad (Φ.U.val ⟨x, μ, false⟩) Z‖ ≤ 2 * ‖Z‖ := by
    intro μ x hx hne Z
    obtain ⟨h1, h2⟩ := walkTerm_Dfw_ne_zero hM hR hD hM₃ Φ.U _ _ q l _ f μ hne
    have hv : Φ.U.val ⟨x, μ, false⟩ = V.val ⟨x, μ, false⟩ := by
      show (Φ.U μ (x - unit _ μ))⁻¹ = (V μ (x - unit _ μ))⁻¹
      rw [hUV μ (x - unit _ μ) h1 (by rw [sub_add_cancel]; exact h2)]
    rw [hv]
    exact Ad_bond_le_of_transports V (hVT y) hx μ Z
  have hBs' : 6 * S.L * Real.exp (5 * δ) * (Bw * θ ^ l.length) ≤ Bs * θ ^ l.length := by
    have := mul_le_mul_of_nonneg_right hBs (pow_nonneg hθ0 l.length)
    linarith
  rw [supFac_eq]
  exact sup_diffSel_le hRM hlog _ Φ.U β 𝒟 _ y hb hδ hBs' _ _
    (fun z => (sourceKind_isBlockNorm (N := N) (S := S)).nonneg _ _ _) hT hAd

/-- **(W1) `fac·𝒟G'_ω` vanishes on the blocks of the points of `𝐁` outside `□̃⁴` of the first cube.** -/
lemma supD_vanish {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (𝒟 : Option (Bool × Fin 4)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (f : Fine → Mat) {y : Bp S} (hy : y.1 ∉ enl q 4) :
    (sourceKind (N := N) (S := S)).blk U (LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) f) y = 0 := by
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Module.End.mul_apply]
  refine diffSel_vanish (hD := hD) hM₃ U 𝒟 q _ (fun z hz => ?_) _ hy
  have h := walkTerm_apply_zero (hD := hD) (DeltaS S.toDomSeq U (Wf S U))
    (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
    q l 1 f hz
  rwa [one_smul] at h

/-- **(W1) `fac·𝒟G'_ω` reads its input on `□̃⁴` of the last cube.** -/
lemma supD_reads_last {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (U : Config N (SequenceAverages.N0 S)) (𝒟 : Option (Bool × Fin 4)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (f : Fine → Mat) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) f =
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) ((sourceKind (N := N) (S := S)).rest (enl (WalksG.lastCube q l) (0 + 4)) f) := by
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Module.End.mul_apply]
  rw [walkTerm_reads_last hD _ _ q l f]

/-- **(W2) locality of `fac·𝒟G'_ω`**: it depends on the quadruple on `X(ω)` only. -/
lemma supD_local {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) (RW : ℕ) (𝒟 : Option (Bool × Fin 4))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) (Φ Φ' : Quad S N)
    (h : Φ.EqOn Φ' (scalarWalk hD RW Fact.out q l hq hc).X) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel Φ.U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
        q l)) =
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel Φ'.U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq Φ'.U (Wf S Φ'.U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ'.U r))
        q l)) := by
  have hW := walkTerm_local_quad hme heM hD hM₃ hm he hR₀ RW q l hq hc Φ Φ' h
  simp only at hW
  have hUU : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → Φ.U μ x = Φ'.U μ x := fun μ x h1 h2 =>
    (h.2.1 μ x (tcube5_sub_X q l hq hc List.mem_cons_self h1)
      (tcube5_sub_X q l hq hc List.mem_cons_self h2)).1
  rw [hW]
  ext f : 1
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Module.End.mul_apply]
  congr 1
  refine diffSel_local (hD := hD) hM₃ Φ.U Φ'.U 𝒟 q _ (fun z hz => ?_) hUU
  have h0 := walkTerm_apply_zero (hD := hD) (DeltaS S.toDomSeq Φ'.U (Wf S Φ'.U))
    (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ'.U r))
    q l 1 f hz
  rwa [one_smul] at h0

/-- **(W2) holomorphy of `fac·𝒟G'_ω`** along `w ↦ Quad.move U (v + φw)`, wherever `a₀²G'_ω` is holomorphic along it. -/
lemma supD_holo {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (𝒟 : Option (Bool × Fin 4))
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (h : AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
      (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • WalksG.walkTerm
        (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0) :
    AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel (Quad.move U (v + φ w)).U 𝒟 *
      WalksG.walkTerm
        (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l))) 0 := by
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a0c ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
  have h1 : AnalyticAt ℂ (fun w => eclm (WalksG.walkTerm
      (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
      (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0 := by
    refine (h.const_smul (c := (a0c ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun w => ?_)
    ext f : 1
    simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, eclm_apply, smul_smul, a0c, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_smul]
  have h2 := diffSel_move_analyticAt U v φ 𝒟
  refine (((h2.mul h1).const_smul (c := supFac S 𝒟))).congr (Filter.Eventually.of_forall fun w => ?_)
  ext f : 1
  simp only [Pi.mul_apply, Pi.smul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    LinearMap.coe_toContinuousLinearMap', eclm_apply, LinearMap.smul_apply, Module.End.mul_apply]

/-- **(W2) covariance of `fac·𝒟G'_ω` under complex gauge transformations**, given the cone conditions at the
configuration and at its transform near the cubes of the walk. -/
lemma supD_cov {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM)
    (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, ConeHyp (hM := hM) (hR := hR) z U ∧ ConeHyp (hM := hM) (hR := hR) z (U.gauge u))
    (𝒟 : Option (Bool × Fin 4)) (f : Fine → Mat) :
    LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel (U.gauge u) 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq (U.gauge u) (Wf S (U.gauge u))) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (U.gauge u) r)) q l)) ((sourceKind (N := N) (S := S)).act u f) =
    (sourceKind (N := N) (S := S)).act u (LinearMap.toContinuousLinearMap (supFac S 𝒟 • (diffSel U 𝒟 *
      WalksG.walkTerm (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r))
        q l)) f) := by
  have h := LinearMap.congr_fun (walkTerm_cov_complex hM hR hme heM hD U u hM₃ he hn2 q l hIn hcone) f
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
  have hk : ∀ g, (sourceKind (N := N) (S := S)).act u g = SFCov.AdL0 S u g := fun _ => rfl
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, hk, hk, h, map_smul]
  congr 1
  exact diffSel_cov U u 𝒟 _

end CoreLean.WalkFamilies
