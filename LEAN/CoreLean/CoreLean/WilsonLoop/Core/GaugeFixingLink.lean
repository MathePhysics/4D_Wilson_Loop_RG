module

public import CoreLean.RAF5
public import CoreLean.RemP
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.StepWeights

@[expose] public section

/-!
# The gauge-fixing function in the two layers

Core (`BALABAN_CORE.tex`) `eq:gauge-fixing-function`, `def:fluctuation-remainder`: for a field `F = e^{iB}V` on the blocks of the points of the
layer `Γ_{n+1}`, with trivial mean transports of `V` there, the gauge-fixing function `𝐆(Γ_{n+1}, F)` of the mean rule
(`TransportRule.gaugeFixingFunction`) is the function `gaugeFix` of the pair `(V, B)` in the relative variables.

* `Scales.sum_offCentrePoints_eq_sum_ite`: a sum over the points of the blocks other than the
  centres, in the coordinates of the blocks.
* `DomainSeq.gaugeFixingFunction_eq_gaugeFix`: the two functions agree.
* `BoundaryChangeStep.gaugeFixing_eq_gaugeFix`: the case of the field `eq:step-field` of a step, for a background in the axial gauge.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages BlockPaths AverageHolo RelativeAverage RetainedUnit

namespace WilsonLoop

/-- The move `e^{iB}V` commutes with the identification of the lattices. -/
theorem moveC_cast_form {n n' : ℕ} (e : n = n') (V : Config N n) (B : Form1 N n) :
    moveC (V.cast e) (Form1.cast e B) = (moveC V B).cast e := by
  subst e
  rfl

/-- `a(W) = 1 - re tr W` for `W ∈ G`. -/
theorem aTerm_of_mem {G : GaugeGroup N} {W : GLN} (hW : W ∈ G.carrier) :
    aTerm W = ((1 - (ntr (W : Mat)).re : ℝ) : ℂ) := by
  rw [aTerm, ntr_reW_of_unitary W (G.unitary W hW)]
  push_cast
  rfl

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The points of the blocks of `𝖯` other than the centres** are the pairs of a point `y ∈ 𝖯` and a point `x ≠ 0` of the block `[-h, h]⁴`. -/
theorem sum_offCentrePoints_eq_sum_ite {M : Type*} [AddCommMonoid M] (P : Finset
    (S.cells (n + 1) hn).Idx)
    (f : (S.cells (n + 1) hn).Idx → Pts ((S.L - 1) / 2) → M) :
    ∑ z ∈ S.offCentrePoints n hn P, f (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) (S.blockPt hn z) =
      ∑ y ∈ P, ∑ x : Pts ((S.L - 1) / 2), if offP _ x ≠ 0 then f y x else 0 := by
  have hc : ∀ z : Site (S.cellNum n), S.blockCentre n hn z ≠ z ↔ offP _ (S.blockPt hn z) ≠ 0 := fun z ↦ by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [S.blockPt_of_blockCentre_eq hn h, offP_ctr]
    · have := S.ofs_offP_blockPt hn z
      rw [h] at this
      exact Eq.trans (funext fun μ ↦ by simp [ofs]) this
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun z ↦ ⟨CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z, S.blockPt hn z⟩) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_offCentrePoints.1 hz
    exact Finset.mem_sigma.2 ⟨h1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hc z).1 h2⟩⟩
  · intro z _ z' _ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    rw [← S.ofs_offP_blockPt hn z, ← S.ofs_offP_blockPt hn z', eq_of_heq h2, S.blockCentre_eq_centreChild hn z,
      S.blockCentre_eq_centreChild hn z', h1]
  · rintro ⟨y, x⟩ hyx
    obtain ⟨hy, hx⟩ := Finset.mem_sigma.1 hyx
    have hcc : S.blockCentre n hn (S.centreChild n hn y) = S.centreChild n hn y := by
      rw [S.blockCentre_eq_centreChild hn, parent_centreChild]
    have hx' : ∀ μ, (offP _ x μ).natAbs ≤ (S.L - 1) / 2 := fun μ ↦ by
      have := offP_inM _ x μ
      omega
    have hp : CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (ofs (S.centreChild n hn y) (offP _ x)) = y := by
      have := S.parent_ofs_blockCentre hn (z := S.centreChild n hn y) hx'
      rwa [hcc, parent_centreChild] at this
    have hb : S.blockPt hn (ofs (S.centreChild n hn y) (offP _ x)) = x := by
      have := S.blockPt_ofs_blockCentre hn (S.centreChild n hn y) x
      rwa [hcc] at this
    refine ⟨ofs (S.centreChild n hn y) (offP _ x), mem_offCentrePoints.2 ⟨Eq.mpr (congrArg (· ∈ P) hp) hy, (hc _).2 ?_⟩, ?_⟩
    · rw [hb]
      exact (Finset.mem_filter.1 hx).2
    · exact Sigma.ext hp (heq_of_eq hb)
  · intro z _
    rfl

end Scales

namespace DomainSeq

variable {G : GaugeGroup N} {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The gauge-fixing function of the mean rule in the relative variables** (Core, `eq:gauge-fixing-function`, `def:fluctuation-remainder`): let
the field `F` be `e^{iB}V` on the blocks of the points of `Γ_{n+1}`, in the domain of the mean, and let the mean transports of `V` in these blocks be
trivial. Then `𝐆(Γ_{n+1}, F)` is `gaugeFix` of `V` and `B`. -/
theorem gaugeFixingFunction_eq_gaugeFix (hr : G.IsLogRadius r) (hG : G.LieInput) {F : GField G (S.cellNum n)} {V : Config N (S.cellNum n)}
    {B : Form1 N (S.cellNum n)}
    (hF : ∀ z, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ D.layer (n + 1) hn →
      S.MeanDomain hn (GaugeGroup.meanRadiusOf r) F.toConfig z)
    (hV : ∀ z, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ D.layer (n + 1) hn → S.meanTrans hn V z = 1)
    (hFB : ∀ z, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z ∈ D.layer (n + 1) hn →
      S.EqOnBlock hn z F.toConfig (moveC V B)) :
    (((TransportRule.mean S hr hG).gaugeFixingFunction n hn (D.layer (n + 1) hn) F : ℝ) : ℂ) =
      gaugeFix D.toSeqDom n (V.cast (D.cellNum_eq_nn (by omega))) (Form1.cast (D.cellNum_eq_nn (by omega)) B) := by
  classical
  have hcell := D.cellNum_eq_nn (j := n) (by omega)
  have hterm : ∀ z ∈ S.offCentrePoints n hn (D.layer (n + 1) hn),
      ((1 - (ntr ((((TransportRule.mean S hr hG).transport n hn F z : G.carrier) : GLN) : Mat)).re : ℝ) : ℂ) =
        aTerm (trans (moveC (V.cast hcell) (Form1.cast hcell B))
            (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
              (Site.cast (D.cellNum_eq_nn hn) (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)))
            (hS D.toSeqDom) (S.blockPt hn z) *
          (trans (V.cast hcell)
            (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
              (Site.cast (D.cellNum_eq_nn hn) (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)))
            (hS D.toSeqDom) (S.blockPt hn z))⁻¹) := by
    intro z hz
    have hzP := (Scales.mem_offCentrePoints.1 hz).1
    have hT : ∀ X : Config N (S.cellNum n), trans (X.cast hcell)
        (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
          (Site.cast (D.cellNum_eq_nn hn) (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)))
        (hS D.toSeqDom) (S.blockPt hn z) = S.meanTrans hn X z := fun X ↦ by
      have h := D.meanTrans_eq_blockTransport_parent hn X z
      rw [D.parent_cast hn, D.parentCoordinate_cast hn] at h
      exact h.symm
    rw [moveC_cast_form, hT, hT, hV z hzP, _root_.inv_one, mul_one, ← S.meanTrans_congr hn (hFB z hzP),
      ← TransportRule.mean_transport_of_meanDomain hr hG hn (hF z hzP)]
    exact (aTerm_of_mem (SetLike.coe_mem _)).symm
  rw [TransportRule.gaugeFixingFunction, Complex.ofReal_sum, Finset.sum_congr rfl hterm]
  refine (S.sum_offCentrePoints_eq_sum_ite hn (D.layer (n + 1) hn) fun y x ↦
    aTerm (trans (moveC (V.cast hcell) (Form1.cast hcell B))
        (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n (Site.cast (D.cellNum_eq_nn hn) y)) (hS D.toSeqDom) x *
      (trans (V.cast hcell) (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n (Site.cast (D.cellNum_eq_nn hn) y)) (hS D.toSeqDom) x)⁻¹)).trans ?_
  refine Finset.sum_nbij (Site.cast (D.cellNum_eq_nn hn)) ?_ ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (D.levelPoint_cast_mem_Γ_iff hn y).2 hy⟩
  · intro y _ y' _ h
    exact Site.cast_injective _ h
  · intro y hy
    obtain ⟨y', rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
    exact ⟨y', (D.levelPoint_cast_mem_Γ_iff hn y').1 (Finset.mem_filter.1 hy).2, rfl⟩
  · intro y _
    rfl

end DomainSeq

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **The gauge-fixing function of a step in the relative variables** (Core, `eq:step-identity`, `def:fluctuation-remainder`): for the mean rule, a
background `U_{n+1}` in the axial gauge whose plaquettes in `Ω_{n+1}` are at most `a(a₀/a_n)²`, and `‖B'(A)‖ ≤ b`, the function
`𝐆(Γ_{n+1}, V_n(A))` is `gaugeFix` of `V^{(n)}` and `B'(A)`. -/
theorem gaugeFixing_eq_gaugeFix (A : S.unitBonds → GaugeGroup.LieSpace S.P.hG) {a b : ℝ}
    (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hax : (ℓ.stepSeq S.hLR σ.region).IsAxialGauge (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.hr S.background)
    (ha : 0 ≤ a) (hc : a ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hP : ∀ x ν τ, plaqCorners x ν τ ⊆ (ℓ.stepSeq S.hLR σ.region).Ω (n + 1) →
      (plaqDev S.background (x, ν, τ) : ℝ) ≤ a * (C.spacing 0 / C.spacing n) ^ 2)
    (hb : ‖S.moveField A‖ ≤ b) (hb1 : b ≤ 1)
    (hρ : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * a + 8 * b)) ≤ GaugeGroup.meanRadiusOf H.cubeTest.r) :
    ((S.gaugeFixing A : ℝ) : ℂ) =
      gaugeFix (ℓ.stepSeq S.hLR σ.region).toSeqDom n
        (S.evaluationField.toConfig.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk.le))
        (Form1.cast ((ℓ.stepSeq S.hLR σ.region).cellNum_eq_nn hk.le) (S.moveField A)) := by
  set D := ℓ.stepSeq S.hLR σ.region with hD
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hρ₂ : GaugeGroup.meanRadiusOf H.cubeTest.r ≤ 1 / 2 := (GaugeGroup.meanRadiusOf_le_inv_1024 _).trans (by norm_num)
  have hdvd := C.toScales.cells_side_dvd_cells hk.le hk n.le_succ
  have hΩ : D.Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region := Label.stepSeq_Ω_succ _
  have hU := D.isUnion_cells (j := n + 1) hk
  have hpts : (C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region) = D.layer (n + 1) hk := by
    ext y
    rw [CubeGrid.mem_pointsIn, D.mem_layer, Finset.mem_sdiff, hΩ, hD, Label.stepSeq_Ω_add_two]
    exact (and_iff_left (Finset.notMem_empty _)).symm
  have hcell : ∀ z, CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z ∈ D.layer (n + 1) hk →
      (C.cells (n + 1) hk).sites (CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ⊆ D.Ω (n + 1) := fun z hz ↦
    (hU.centre_mem_iff _).1 (Finset.mem_sdiff.1 (D.mem_layer.1 hz)).1
  have hPV : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, DomainSeq.plaqCornerSites n hk.le p ⊆ D.Ω (n + 1) →
      (plaqDev S.evaluationField p : ℝ) ≤ 2 * a := fun p hp ↦ by
    rw [S.evaluationField_eq]
    exact plaqDev_fieldAverage_le_two_mul_of_le C.toScales H.cubeTest.hr hk hU n.le_succ ha hc hP le_rfl p hp
  have hPF : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, DomainSeq.plaqCornerSites n hk.le p ⊆ D.Ω (n + 1) →
      (plaqDev (S.evaluationField.move (S.moveField A) (S.moveField_mem_lie A)) p : ℝ) ≤ 2 * a + 8 * b := fun p hp ↦ by
    have h1 := hs_plaq_moved_le (G := G) S.evaluationField.toConfig (S.moveField A) p.2.1 p.2.2 p.1
      (fun W hW ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl | rfl <;> exact SetLike.coe_mem _)
      (S.moveField_mem_lie A) (fun ρ z ↦ ((norm_le_pi_norm (S.moveField A ρ) z).trans (norm_le_pi_norm (S.moveField A) ρ)).trans hb) hb1
    have h2 := hs_add_le
      (((plaq (moveC S.evaluationField.toConfig (S.moveField A)) p.2.1 p.2.2 p.1 : GLN) : Mat) -
        ((plaq S.evaluationField.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat))
      (((plaq S.evaluationField.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1)
    rw [sub_add_sub_cancel] at h2
    have h3 := hPV p hp
    rw [coe_plaqDev] at h3 ⊢
    rw [GField.toConfig_move]
    linarith only [h1, h2, h3]
  have hEq : ∀ z, CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z ∈ D.layer (n + 1) hk →
      C.toScales.EqOnBlock hk z (S.stepField A).toConfig (moveC S.evaluationField.toConfig (S.moveField A)) := fun z hz ↦ by
    refine (Scales.eqOnBlock_iff hk).2 fun μ w hw _ ↦ ?_
    have hw' : (C.cells n hk.le).centre w ∈ (C.r (n + 1) hk).unionSites σ.region := by
      rw [← hΩ]
      exact hcell z hz (hw ▸ CubeGrid.centre_mem_sites_parent hdvd w)
    rw [S.stepField_eq_blockField A]
    exact congrArg Subtype.val (S.blockField_apply_of_mem (CubeSystem.mem_stepBonds.2 (Or.inl hw')))
  have hMF : ∀ z, CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z ∈ D.layer (n + 1) hk →
      C.toScales.MeanDomain hk (GaugeGroup.meanRadiusOf H.cubeTest.r) (S.stepField A).toConfig z := fun z hz ↦
    (C.toScales.meanDomain_congr hk (hEq z hz)).2 (C.toScales.meanDomain_of_plaqBoundHS hk
      (GField.isGaugeField_toConfig (S.evaluationField.move (S.moveField A) (S.moveField_mem_lie A)))
      (C.toScales.plaqBoundHS_regB_blockCentre_of_plaqDev_le hk (hcell z hz) hPF) (by positivity) hρ hρ₂)
  have hMV : ∀ z, CubeGrid.parent (C.cells n hk.le) (C.cells (n + 1) hk) z ∈ D.layer (n + 1) hk →
      C.toScales.meanTrans hk S.evaluationField.toConfig z = 1 := fun z hz ↦ by
    have hM : C.toScales.MeanDomain hk (GaugeGroup.meanRadiusOf H.cubeTest.r) S.evaluationField.toConfig z :=
      C.toScales.meanDomain_of_plaqBoundHS hk (GField.isGaugeField_toConfig _)
        (C.toScales.plaqBoundHS_regB_blockCentre_of_plaqDev_le hk (hcell z hz) hPV) (by positivity)
        (le_trans (by gcongr; linarith only [hb0]) hρ) hρ₂
    have hsc : n < D.toDomSeq.sc ((C.cells n hk.le).centre z) := by
      rw [← CubeGrid.cubeOf_centre_eq_parent hdvd z, D.cubeOf_mem_layer_iff] at hz
      omega
    have h := hax _ n hsc
    rw [TransportRule.chainStep_of_lt _ _ hk, CubeGrid.cubeOf_centre, ← S.evaluationField_eq] at h
    rw [← TransportRule.mean_transport_of_meanDomain H.cubeTest.hr H.cubeTest.hG hk hM, h]
    rfl
  rw [gaugeFixing, h𝔱, hpts]
  exact D.gaugeFixingFunction_eq_gaugeFix hk H.cubeTest.hr H.cubeTest.hG hMF hMV hEq

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
