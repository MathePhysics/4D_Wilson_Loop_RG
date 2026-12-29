module

public import CoreLean.WilsonLoop.Core.CurrentLeg
public import CoreLean.WilsonLoop.Core.CurrentWard
public import CoreLean.WilsonLoop.Core.PlaneWaveFormMulVec
public import CoreLean.WilsonLoop.Core.PolarisationProd

/-!
# The Ward identity of the current vertex

## Main definitions

* `ZeroCouplingSetting.WindowCurrentFields` is the space of pairs of a field and an
  invariant current.
* `ZeroCouplingSetting.windowCurrentBilinear` is the joint second derivative in
  the field and the independent current, summed over the nonzero blocks.
* `ZeroCouplingSetting.windowCurrentTest` transports a coarse test field to an
  invariant current by the adjoint average.
* `ZeroCouplingSetting.windowVertexMatrix` is the vertex `Q Θ₁` at the plane waves.

## Main statements

* `ZeroCouplingSetting.eventually_polarisation_levelCurrentLogDet_bondGradient` proves
  `Θ₁ B = 0` for a gradient on each nonzero Bloch block, tested against an arbitrary
  invariant current.
* `ZeroCouplingSetting.eventually_windowVertexMatrix_mulVec_d1sym` gives the
  identity for the matrix of `Q Θ₁` on every torus.

## Implementation notes

In the two derivatives of `𝓕(U(B), c)` the current is independent. At each point of the
gauge orbit, transport the test current back to the trivial field before differentiating
in the current. The derivative there is zero, so no differentiability of the choice of
the fine gauge transformation is needed.

## References

Supplement `S-prop:current-terms` (b), (c), (e), `S-eq:theta-trace`, `S-sec:symbols`.
-/

@[expose] public section

open Filter Matrix CoreLean.MomentumSymbols
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A pure gauge transformation fixing the coset translations transports each invariant
current line to an invariant current line. The determinant on the two lines agrees
(`S-prop:current-terms` (b)). -/
theorem exists_levelCurrentLogDet_smul_gauge_one {n m j : ℕ} (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (u : Site (P.chainScales n m).size → G.carrier)
    (hu : ∀ t ∈ (planeWave q).ker, ∀ z, u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre t) = u z)
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) (c : P.invariantLevelCurrents n m j hj q) :
    ∃ d : P.invariantLevelCurrents n m j hj q, ∀ t : ℝ,
      P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
        ((1 : Config N _).gauge fun x ↦ (u x : GLN)) (t • c : P.invariantLevelCurrents n m j hj q) =
      P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
        1 (t • d : P.invariantLevelCurrents n m j hj q) := by
  let h := P.size_eq_N0_levelSeq n m j hj
  let A := LieSpace.adL2 G.lieInput_of_compactSpace
    (fun b : Fin 4 × Site (SequenceAverages.N0 (P.levelSeq n m j hj)) ↦ u (b.2.cast h.symm))
  let d := A.symm c.val
  have hA : A d = c.val := A.apply_symm_apply _
  have hd : d ∈ P.invariantLevelCurrents n m j hj q := by
    refine P.mem_invariantLevelCurrents.2 fun y hy μ x ↦ ?_
    have hc := P.mem_invariantLevelCurrents.1 c.property y hy μ x
    rw [← hA] at hc
    simp only [A, LieSpace.ofLp_adL2_apply] at hc
    have hu' : u ((P.levelFineTranslationHom n m j hj y + x).cast h.symm) =
        u (x.cast h.symm) := by
      rw [add_comm, Site.cast_add, levelFineTranslationHom_apply]
      simp only [Site.cast_cast, Site.cast_rfl]
      exact hu y hy _
    rw [hu'] at hc
    exact (LieSpace.adHom _ _).injective hc
  refine ⟨⟨d, hd⟩, fun t ↦ ?_⟩
  have hm : (P.levelUnitData n m j hj 1).HasMeanTransports :=
    UnitFormData.hasMeanTransports_of_U_eq_one P.isLogRadius.pos.le
      (P.levelUnitData_one_U n m j hj) (P.levelUnitData_n_le n m j hj 1)
  have he := P.levelCurrentLogDet_ad_gauge hj q hm u hu O (t • d)
  rwa [show A (t • d) = t • c.val by rw [map_smul, hA]] at he

/-- The variables of the determinant of the step with an independent current: a field on the lattice
of the plane wave and a current on the fine lattice invariant under `T_p`
(`S-prop:current-terms` (b), (c)). -/
abbrev WindowCurrentFields (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) : Type :=
  (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) ×
    P.invariantLevelCurrents n m j hj q

/-- **The pure-gauge identity for the vertex on each block** (`S-prop:current-terms`
(c), (e)). For a gauge generator invariant under the translations of the plane wave,
`Θ₁(dλ ⊗ X) = 0`, tested against every invariant current. This includes the real and
imaginary parts of the character even when the label has order two. -/
theorem eventually_polarisation_levelCurrentLogDet_bondGradient [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L,
      ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ∀ l : Site ((P.chainScales n m).cellNum (n + 1)) → ℝ,
        (∀ t ∈ (planeWave q).ker, ∀ x, l (x + t) = l x) →
      ∀ (X : LieSpace G.lieInput_of_compactSpace) (c : P.invariantLevelCurrents n m j hj q),
        polarisation (fun p : P.WindowCurrentFields n m j hj q ↦
          P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
            (P.windowConfig n m q p.1) p.2)
          (bondGradient _ (fun x ↦ l x • X), 0) (0, c) = 0 := by
  filter_upwards [eventually_analyticAt_levelCurrentLogDet_windowConfig,
    eventually_levelLandauConfig_logField_gauge] with P hF hcov n m j hj q O hO l hl X c
  let C := P.invariantLevelCurrents n m j hj q
  let F := fun U (d : C) ↦ P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j)
    (planeWave q) O U d
  let H := fun p : P.WindowCurrentFields n m j hj q ↦ F (P.windowConfig n m q p.1) p.2
  have hH : ContDiffAt ℝ 2 H 0 := (hF n m j hj q O hO).contDiffAt
  have hU0 := P.windowConfig_zero n m q
  have h0 (d : C) : fderiv ℝ H 0 (0, d) = 0 := by
    have he : (fun d ↦ H (0, d)) = F 1 := by funext d; simp only [H, hU0]
    have hd : DifferentiableAt ℝ H (0, 0) := hH.differentiableAt (by norm_num)
    have hd' : DifferentiableAt ℝ (F 1) 0 := by
      rw [← he]
      exact hd.comp (0 : C) ((differentiableAt_const _).prodMk differentiableAt_id)
    have hx := hd.fderiv_comp_prodMk_right
    rw [he] at hx
    have hy := P.levelCurrentPairing_levelCurrentGradient hd' d
    rw [levelCurrentGradient_one _ hsimple, levelCurrentPairing_eq] at hy
    change fderiv ℝ (F 1) 0 = _ at hx
    change _ = fderiv ℝ (F 1) 0 d at hy
    rw [hx] at hy
    exact hy.symm.trans (by simp)
  let g := gaugeChart G.lieInput_of_compactSpace l X 0
  have hg : DifferentiableAt ℝ g 0 :=
    (contDiffAt_gaugeChart (k := 1) l X 0).differentiableAt one_ne_zero
  have ht : ∀ᶠ p in 𝓝 0, ∀ a : C, ∃ b : C, ∀ t : ℝ, H (g p, t • a) = H (0, t • b) := by
    filter_upwards [(tendsto_smul_expGauge l X 0).eventually
      (hcov n m n le_rfl (planeWave q).ker)] with p hp a
    obtain ⟨u, hu, he⟩ := hp (by simp) (fun t ht y ↦ by simp only [expGauge_apply, hl t ht y])
    have hg' : planeWaveAverage _ q (g p) = g p :=
      fieldMatrixMap_translationAverage_gaugeChart hl X (by simp) p
    have hu0 := P.chainLandauConfig_zero n m
    change P.levelLandauConfig n m n le_rfl 0 = 1 at hu0
    simp only [smul_zero, hu0] at he
    have hc : P.windowConfig n m q (g p) =
        (1 : Config N _).gauge fun x ↦ (u x : GLN) := by
      rw [windowConfig, hg']
      simpa only [g, gaugeChart, gaugeField, smul_zero] using he
    obtain ⟨b, hb⟩ := P.exists_levelCurrentLogDet_smul_gauge_one hj q u hu O a
    refine ⟨b, fun t ↦ ?_⟩
    simp only [H, hc, hU0]
    exact hb t
  have hv := polarisation_eq_zero_of_transport hH h0 hg (gaugeChart_zero _ _ _) ht (1, 0) c
  rw [show fderiv ℝ g 0 (1, 0) = _ from fderiv_gaugeChart_fst l X 0,
    show (-bondGradient _ (fun x ↦ l x • X), (0 : C)) =
      -(bondGradient _ (fun x ↦ l x • X), (0 : C)) by simp, map_neg,
    neg_apply, neg_eq_zero] at hv
  exact hv

/-- The joint second derivative of `𝓕(U(B), c)`, summed over the coset pairs off
`ℤψ_q` and read in `ℂ` for comparison with fibre traces (`S-prop:current-terms` (c)).
The mixed and current-current entries are `Θ₁` and `𝓕_{jj}`. -/
def windowCurrentBilinear (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.WindowCurrentFields n m j hj q →L[ℝ] P.WindowCurrentFields n m j hj q →L[ℝ] ℂ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs, ContinuousLinearMap.compL ℝ _ ℝ ℂ Complex.ofRealCLM ∘L
    polarisation fun p ↦ P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j)
      (planeWave q) O (P.windowConfig n m q p.1) p.2

/-- The two slots of the second derivative before imposing the relation `c = J(U)`
(`S-prop:current-terms` (c)). -/
theorem windowCurrentBilinear_apply (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (x y : P.WindowCurrentFields n m j hj q) :
    P.windowCurrentBilinear n m j hj q x y =
      ∑ O ∈ (planeWave q).nonzeroBlochPairs, (polarisation (fun p ↦
          P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j)
            (planeWave q) O (P.windowConfig n m q p.1) p.2) x y : ℂ) := by
  simp only [windowCurrentBilinear, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply]
  rfl

/-- The adjoint average followed by orthogonal projection onto the `T_p`-invariant
currents. This tests the invariant `Θ₁` against `Qᵀ` of a coarse field
(`S-eq:current-polarisation-split`). -/
def windowCurrentTest (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →L[ℝ] P.invariantLevelCurrents n m n le_rfl q :=
  (P.invariantLevelCurrents n m n le_rfl q).orthogonalProjectionOnto ∘L
    (P.currentAverageTranspose n m).toContinuousLinearMap

/-- **The vertex `Q Θ₁` at the plane waves of `q`**, before division by the volume
(`S-prop:current-terms` (c), `S-eq:current-polarisation-split`): the mixed second derivative of
`𝓕(U(B), c)`, with the current slot tested against `Qᵀ` of the wave and the field slot at the
wave itself. -/
def windowVertexMatrix (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  planeWaveForm ((P.windowCurrentBilinear n m n le_rfl q).bilinearComp
    (ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest n m q)
    (ContinuousLinearMap.inl ℝ _ _)) q

/-- **The vertex kills the gradient**, `τ(p) v(p) = 0` on the finite torus
(`S-prop:current-terms` (e)), at every label, including `q = 0` and the labels of order two. -/
theorem eventually_windowVertexMatrix_mulVec_d1sym [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
        P.windowVertexMatrix n m q *ᵥ d1sym (momentum q) = 0 := by
  filter_upwards [eventually_polarisation_levelCurrentLogDet_bondGradient hsimple,
    eventually_analyticAt_levelCurrentLogDet_windowConfig] with P hzero hF n m q
  refine planeWaveForm_mulVec_d1sym q fun l hl X B ↦ ?_
  rw [ContinuousLinearMap.bilinearComp_apply]
  rw [windowCurrentBilinear_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
  refine Finset.sum_eq_zero fun O hO ↦ ?_
  rw [polarisation_comm (hF n m n le_rfl q O hO).contDiffAt,
    hzero n m n le_rfl q O hO l hl X, Complex.ofReal_zero]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
