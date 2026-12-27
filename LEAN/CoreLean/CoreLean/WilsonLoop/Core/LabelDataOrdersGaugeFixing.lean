module

public import CoreLean.WilsonLoop.Core.LabelDataComplexFamily
public import CoreLean.WilsonLoop.Core.MeanTransportDilation
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingExpansion

/-!
# The gauge fixing of a stage at a complex pair — Core `cor:label-data-orders`(iii)

## Main definitions

* `Scales.complexGaugeFixing` continues the gauge-fixing function for the mean rule.
* `blockTransportRadius` is a uniform radius for transports on a block.

## Main statements

* `Label.IsSmallOld.norm_complexGaugeFixing_pairLabelData_sub_le` bounds the change of one
  gauge-fixing term with the fields of the component held fixed.

## Implementation notes

A central bond joins distinct blocks. Thus on a path in a block the perturbation of the
reference field in `eq:label-data` is exactly `g_j B_j`. We apply Schwarz first in that move,
use the quadratic trace bound at the identity and apply Schwarz in the outer variable. This
gives the order of part (ii) without differentiating the recursion of the label.

## References

* Core, `def:gauge-fixing`, `def:preparatory-tests`, `eq:label-data`, `lem:label-data-complex`,
  `cor:label-data-orders`(iii).
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {j : ℕ} {hj : j < S.k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The holomorphic continuation of Core `eq:gauge-fixing-function` for the mean rule.
Here `aTerm T = 1 - tr ((T + T⁻¹)/2)`. -/
def Scales.complexGaugeFixing (S : Scales) {j : ℕ} (hj : j + 1 ≤ S.k)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : Config N (S.cellNum j)) : ℂ :=
  ∑ z ∈ S.offCentrePoints j hj P, aTerm (S.meanTrans hj V z)

/-- A radius depending only on the block size for the estimate of `lem:moved-transports`(ii)
used in Core `cor:label-data-orders`(iii). The denominator `2^17 (L + 1)` keeps the exponent
at most `1/8192`, hence the exponential minus one below `1/2048` (`exp_blockTransportRadius_lt`). -/
def blockTransportRadius (L : ℕ) : ℝ := 1 / (131072 * (L + 1 : ℝ))

/-- The continuation agrees with Core `def:gauge-fixing` at real fields in the mean chart. -/
theorem Scales.complexGaugeFixing_toConfig {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j))
    (hV : ∀ z ∈ S.offCentrePoints j hj P, S.MeanDomain hj (GaugeGroup.meanRadiusOf r)
      V.toConfig z) :
    S.complexGaugeFixing hj P V.toConfig =
      ((TransportRule.mean S hr hG).gaugeFixingFunction j hj P V : ℂ) := by
  rw [complexGaugeFixing, TransportRule.gaugeFixingFunction, Complex.ofReal_sum]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [aTerm, ← TransportRule.mean_transport_of_meanDomain hr hG hj (hV z hz),
    ntr_reW_of_unitary _ (G.unitary _ (Subtype.prop _)), Complex.ofReal_sub, Complex.ofReal_one]

theorem blockTransportRadius_pos (L : ℕ) : 0 < blockTransportRadius L := by
  unfold blockTransportRadius
  positivity

theorem blockTransportRadius_le (L : ℕ) : blockTransportRadius L ≤ 1 := by
  rw [blockTransportRadius, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) L]

open BlockPaths LatticePaths BlockHolonomies

private theorem exp_blockTransportRadius_lt (L : ℕ) :
    Real.exp (8 * (((L - 1) / 2 : ℕ) : ℝ) * (2 * blockTransportRadius L)) - 1 < 1 / 2048 := by
  have h : (((L - 1) / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (show (L - 1) / 2 ≤ L by omega)
  have ht : 8 * (((L - 1) / 2 : ℕ) : ℝ) * (2 * blockTransportRadius L) ≤ 1 / 8192 := by
    unfold blockTransportRadius
    field_simp
    linarith
  have he := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8192) (by norm_num) (by norm_num)
  linarith [Real.exp_le_exp.2 ht]

local notation "blockOf[" S ", " hj ", " z "]" => Scales.blockPts S hj
  (CubeGrid.parent (Scales.cells S _ (Nat.le_of_succ_le hj)) (Scales.cells S _ hj) z)

namespace Scales

variable {z : Site (S.cellNum j)} {V : Config N (S.cellNum j)}

/-- On a block close to the identity, every sufficiently small move stays in the open mean
chart and its transports have norm at most four (Core `lem:moved-transports`). -/
theorem goodAt_norm_meanTrans_moveC_le [NeZero N]
    (hV : ∀ b ∈ bondsIn (blockOf[S, hj, z]), ‖(V b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4)
    {B : Form1 N (S.cellNum j)} (hB : ‖B‖ ≤ blockTransportRadius S.L) :
    GoodAt (moveC V B) (S.blockCentre j hj z) ((S.L - 1) / 2) ∧
      ‖(S.meanTrans hj (moveC V B) z : Mat)‖ ≤ 4 := by
  set a := blockTransportRadius S.L
  have ha : 0 < a := blockTransportRadius_pos _
  set h := (S.L - 1) / 2
  set y := S.blockCentre j hj z
  have hb (σ w) (hw : w ∈ blockOf[S, hj, z]) (hw' : w + unit _ σ ∈ blockOf[S, hj, z]) :
      ‖(moveC V B σ w : Mat) - 1‖ ≤ Real.exp (2 * a) - 1 ∧
      ‖(((moveC V B σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp (2 * a) - 1 := by
    have hv : ‖(V σ w : Mat) - 1‖ ≤ a / 4 := hV (σ, w) (mem_bondsIn.2 ⟨hw, hw'⟩)
    have h₁ : ‖(V σ w : Mat) - 1‖ ≤ 1 / 2 := by linarith [blockTransportRadius_le S.L]
    have hd := norm_expU_mul_expU_sub_one_le (B σ w) ((1 / Complex.I : ℂ) • LogM (V σ w : Mat))
    have hle : ‖B σ w‖ + ‖(1 / Complex.I : ℂ) • LogM (V σ w : Mat)‖ ≤ 2 * a := by
      rw [norm_smul_logM]
      linarith [RegularAverages.norm_LogM_le h₁,
        (norm_le_pi_norm (B σ) w).trans ((norm_le_pi_norm B σ).trans hB)]
    rw [expU_I_smul_logM (lt_of_le_of_lt h₁ (by norm_num))] at hd
    exact hd.imp (·.trans (sub_le_sub_right (Real.exp_le_exp.2 hle) _))
      (·.trans (sub_le_sub_right (Real.exp_le_exp.2 hle) _))
  have hpath (x : Pts h) (Γ : Ords (offP h x)) (t : CoreLean.Bond (S.cellNum j))
      (ht : t ∈ stair y (offP h x) (ordG h x Γ) 0) :
      t.site ∈ blockOf[S, hj, z] ∧ t.plus ∈ blockOf[S, hj, z] := by
    have hm : ∀ μ, (offP h x μ).natAbs ≤ (S.L - 1) / 2 := fun μ ↦ by
      have := offP_inM h x μ
      omega
    have hl := (ordG_perm h x Γ).nodup_iff.2 (by decide)
    exact ⟨mem_blockPts.2 (S.parent_site_of_mem_stair hj hm hl ht),
      mem_blockPts.2 (S.parent_plus_of_mem_stair hj hm hl ht)⟩
  have he := exp_blockTransportRadius_lt S.L
  have hg := goodAt_of_forall_norm_apply_sub_one_le hpath hb (by positivity) he
  refine ⟨hg, ?_⟩
  set x := S.blockPt hj z
  have hol : ‖(holG (moveC V B) y h x (firstG h x) : Mat)‖ ≤ 2 := by
    have hd := Config.norm_hol_sub_one_le_exp hb (hpath x (firstG h x))
    have hl := length_stair_le y (offP_inM h x) (ordG_perm h x (firstG h x))
    have he' := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (show ((stair y (offP h x) (ordG h x (firstG h x)) 0).length : ℝ) ≤ 8 * h by
        exact_mod_cast (by omega : (stair y (offP h x) (ordG h x (firstG h x)) 0).length ≤ 8 * h))
      (show 0 ≤ 2 * a by positivity))
    unfold holG
    exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one]; linarith)
  have hv := (MeanTransports.meanV_spec (card_ords_pos _)
    (fun i ↦ (hg.expsG_le x i).trans (by norm_num))).1
  rw [meanTrans, RelativeAverage.trans, MeanTransports.mean, Units.val_mul]
  refine (norm_mul_le _ _).trans (le_trans ?_ (by norm_num : (2 : ℝ) * 2 ≤ 4))
  exact mul_le_mul (by
    refine (WalkLocal.norm_expU_le _).trans ?_
    exact (Real.exp_le_exp.2 hv).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)))
    hol (norm_nonneg _) (by norm_num)

variable [NeZero N]

/-- The holomorphic gauge fixing of Core `def:gauge-fixing` on a family small on the blocks.
Only analyticity on the internal bonds is required. -/
theorem analyticAt_complexGaugeFixing {P : Finset (S.cells (j + 1) hj).Idx}
    {U : E → Config N (S.cellNum j)} {p : E}
    (hu : ∀ z ∈ S.offCentrePoints j hj P, ∀ b ∈ bondsIn (blockOf[S, hj, z]),
      ‖(U p b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4)
    (han : ∀ z ∈ S.offCentrePoints j hj P, ∀ b ∈ bondsIn (blockOf[S, hj, z]),
      AnalyticAt ℂ (fun q ↦ (U q b.1 b.2 : Mat)) p) :
    AnalyticAt ℂ (fun q ↦ S.complexGaugeFixing hj P (U q)) p := by
  refine Finset.analyticAt_fun_sum _ fun z hz ↦ ?_
  have ht : AnalyticAt ℂ (fun q ↦ (S.meanTrans hj (U q) z : Mat)) p := by
    obtain ⟨U', he, he₀, hU'⟩ := exists_analyticAt_eqOn (V := U) _ (han z hz)
    have hg := (goodAt_norm_meanTrans_moveC_le (hj := hj) (z := z) (V := U p) (hu z hz)
      (B := 0) (by rw [norm_zero]; exact (blockTransportRadius_pos _).le)).1
    rw [moveC_zero, ← he₀] at hg
    refine (trans_analyticAt U' hU' _ _ (S.blockPt hj z) (hg.1 _)
      ((hg.2 _).trans (by norm_num))).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    exact congrArg Units.val (S.meanTrans_congr hj (z := z) (he q))
  exact analyticAt_const.sub ((ntrL (N := N)).analyticAt _ |>.comp
    ((ht.fun_add (inv_analyticAt ht)).fun_const_smul (c := (1 / 2 : ℂ))))

/-- A move by at most `δ` back to a field in the axial gauge costs order `δ²` in one
summand of the gauge fixing (Core `cor:label-data-orders`(iii)). -/
theorem norm_aTerm_meanTrans_le
    (hV : ∀ b ∈ bondsIn (blockOf[S, hj, z]), ‖(V b.1 b.2 : Mat) - 1‖ ≤ blockTransportRadius S.L / 4)
    {B : Form1 N (S.cellNum j)} {δ : ℝ} (hB : ‖B‖ ≤ δ) (hδ : δ ≤ blockTransportRadius S.L / 256)
    (hax : GoodAt (moveC V B) (S.blockCentre j hj z) ((S.L - 1) / 2) →
      S.meanTrans hj (moveC V B) z = 1) :
    ‖aTerm (S.meanTrans hj V z)‖ ≤ 2 * (8 / blockTransportRadius S.L) ^ 2 * δ ^ 2 := by
  set a := blockTransportRadius S.L
  have ha : 0 < a := blockTransportRadius_pos _
  let T (A : Form1 N (S.cellNum j)) := (S.meanTrans hj (moveC V A) z : Mat)
  have h (A : Form1 N (S.cellNum j)) (hA : A ∈ ball 0 a) :=
    goodAt_norm_meanTrans_moveC_le (V := V) (hj := hj) (z := z) hV (mem_ball_zero_iff.1 hA).le
  have hd : DifferentiableOn ℂ T (ball 0 a) := fun A hA ↦
    (trans_moveC_analyticAt (h A hA).1 _).differentiableAt.differentiableWithinAt
  have hBa : B ∈ ball 0 a := mem_ball_zero_iff.2 (by linarith)
  have ht := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hd ha
    (fun A hA ↦ (h A hA).2) (ball_subset_closedBall hBa) (h B hBa).2
  unfold T at ht
  rw [hax (h B hBa).1, moveC_zero, Units.val_one, norm_sub_rev, sub_zero] at ht
  have h₁ : ‖(S.meanTrans hj V z : Mat) - 1‖ ≤ 8 / a * δ :=
    ht.trans (by norm_num; gcongr)
  have h₂ : 8 / a * δ ≤ 1 / 32 := by rw [div_mul_eq_mul_div, div_le_iff₀ ha]; linarith
  have h₃ := DirectAction.norm_aW_sub_le (S.meanTrans hj V z) 1 h₂ h₁
    (by simpa using (norm_nonneg _).trans h₁)
  rw [show 1 - ntr (reW (1 : GLN)) = 0 from aTerm_one, sub_zero, Units.val_one] at h₃
  have hδ₀ := (norm_nonneg _).trans hB
  refine h₃.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
  nlinarith [sq_nonneg (8 / a * δ)]

end Scales

section Axial

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  RetainedVariational PairConcrete RetainedInteriorParentChain AxialReference
  RetainedGaugedBound Logarithm

/-- The chain recursion on one block, using only the chart at that block. -/
private theorem trans_principal_eq {T : SeqDom} {U W : Config N (SequenceAverages.N0 T)} {p : BPt T}
    (hlt : j < p.val.1) {y : Site (nn (hS T) T.mT T.k (j + 1))}
    (hy : levelPoint T (j + 1) y ∈ T.Δy p.val)
    (h : PrincipalAdmissibleTransformationAnalyticChart T .mean U W p)
    (hc : MeanTransportChartAt (averaged T (W.gauge
      (principalAdmissibleTransformation T .mean U W)) j) (up (hS T) T.mT T.k j y) (hS T))
    (x : Pts (hS T)) :
    trans (averaged T (W.gauge (principalAdmissibleTransformation T .mean U W)) j)
      (up (hS T) T.mT T.k j y) (hS T) x =
    trans (averaged T U j) (up (hS T) T.mT T.k j y) (hS T) x := by
  let u := principalAdmissibleTransformation T .mean U W
  let v := u ∘ SFCov.ups (hS T) T.mT T.k j
  let z := up (hS T) T.mT T.k j y
  have hw := (h j hlt).2.2.2.2.1 y hy
  have hd : MeanTransportChartAt (averaged T W j) z (hS T) :=
    fun x i ↦ ⟨hw.1 x i, (norm_le_pi_norm _ i).trans (hw.2 x).le⟩
  have he : averaged T (W.gauge u) j = (averaged T W j).gauge v :=
    SFCov.Mpow_gauge _ _ _ W u j (hlt.trans_le p.property.1).le
  have hrec : v (ofs z (offP (hS T) x)) =
      (trans (averaged T U j) z (hS T) x)⁻¹ * v z * trans (averaged T W j) z (hS T) x :=
    admissibleTransformationWith_chainRecursion T .mean _ U W p hlt _ hy _
  rw [he] at hc ⊢
  rw [trans_gauge_on_chart _ _ _ _ hd hc x, hrec]
  group
  rfl

private theorem cast_complexAverage {e R : ℕ} [NeZero R] {he : e ≤ S.mT}
    (D : DomainSeq S e he R) (hj : j ≤ S.k) (U : Config N S.size) :
    (S.complexAverage j hj U).cast (Scales.cellNum_eq_nn hj) =
      averaged D.toSeqDom (U.cast D.size_eq_N0) j := by
  funext μ x
  rw [Config.cast_apply_eq, Scales.complexAverage, Site.cast_symm_cast]
  rfl

/-- In the axial gauge for the mean rule, the holomorphic average has trivial mean
transports on blocks of the next domain (Core, `def:axial-gauge`, `cor:label-data-orders`(iii)).
`MeanChains` gives the domains of the averages and transports required in that definition. -/
theorem DomainSeq.IsAxialGauge.meanTrans_complexAverage_eq_one
    [CompactSpace G.carrier] {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R}
    {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {F : GField G S.size}
    (hax : D.IsAxialGauge (WilsonLoop.TransportRule.mean S hr hG) hr F)
    (hF : D.MeanChains hr F) {z : Site (S.cellNum j)}
    (hz : (S.cells (j + 1) hj).centre (CubeGrid.parent (S.cells j hj.le)
      (S.cells _ hj) z) ∈ D.Ω (j + 1)) :
    S.meanTrans hj (S.complexAverage j hj.le F.toConfig) z = 1 := by
  have hx := ((D.isUnion_cells hj).centre_mem_iff_centre_parent_mem
    (Scales.cells_side_dvd_cells hj.le hj (Nat.le_succ _)) z).2 hz
  have hlt := (D.toDomSeq.mem_iff _ _).1 (D.mem_toDomSeq_Ω.2 hx)
  have h := WilsonLoop.TransportRule.mean_chainStep_eq_transportFromParent D hr hG (hF _) hlt
  rw [hax _ _ hlt, (S.cells j hj.le).cubeOf_centre z] at h
  have hav : (S.complexAverage j hj.le F.toConfig).cast (D.cellNum_eq_nn hj.le) =
      averaged D.toSeqDom (F.toConfig.cast D.size_eq_N0) j := cast_complexAverage D hj.le _
  rw [D.meanTrans_eq_blockTransport_parent hj, hav]
  exact h.symm

/-- On a block of the next domain the average of the complex minimiser has the same
transports as the centre (Core `cor:label-data-orders`(iii), by `lem:admissible-explicit`). -/
theorem DomainSeq.IsComplexAxialMinimiserDefined.meanTrans_complexAverage_eq
    [NeZero N] {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}
    {V : LBond D.toSeqDom → GLN}
    (hd : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ V)
    {z : Site (S.cellNum j)}
    (hz : (S.cells (j + 1) hj).centre (CubeGrid.parent (S.cells j hj.le)
      (S.cells _ hj) z) ∈ W ∩ D.Ω (j + 1))
    {F : Config N (S.cellNum j)}
    (heq : Scales.EqOnBlock hj z F (S.complexAverage j hj.le
      (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V)))
    (hg : GoodAt F (S.blockCentre j hj z) ((S.L - 1) / 2)) :
    S.meanTrans hj F z = S.meanTrans hj (S.complexAverage j hj.le U₀.toConfig) z := by
  set y := CubeGrid.parent (S.cells j hj.le) (S.cells _ hj) z
  let w := (S.cells (j + 1) hj).centre y
  let p := determiningBlockOfFine D.toSeqDom (w.cast D.size_eq_N0)
  have hmem := mem_determiningBlockOfFine D.toSeqDom (w.cast D.size_eq_N0)
  have hchart := hd.chart p ⟨w, (mem_inter.1 hz).1, hmem⟩
  change D.toSeqDom.ef (w.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val at hmem
  unfold w at hmem
  rw [D.ef_eq_emb, Site.cast_symm_cast, ← D.levelPoint_cast hj y] at hmem
  have hlt : j < p.val.1 := by
    rw [← D.sc_centre_of_levelPoint_mem_Δy p hj y hmem]
    exact (D.toDomSeq.mem_iff w _).1 (D.mem_toDomSeq_Ω.2 (mem_inter.1 hz).2)
  have hc : MeanTransportChartAt
      ((S.complexAverage j hj.le (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V)).cast
        (Scales.cellNum_eq_nn hj.le))
      ((S.blockCentre j hj z).cast (Scales.cellNum_eq_nn hj.le)) ((S.L - 1) / 2) := by
    refine meanTransportChartAt_iff_forall_meanDomainAt.2 fun x ↦ ?_
    rw [meanDomainAt_cast_iff, ← meanDomainAt_congr (Scales.holG_blockCentre_congr hj heq x)]
    exact fun i ↦ ⟨hg.1 x i, (hg.expsG_le x i).trans (by norm_num)⟩
  rw [Scales.meanTrans_congr hj heq, Scales.meanTrans, Scales.meanTrans,
    ← trans_cast (Scales.cellNum_eq_nn hj.le), ← trans_cast (Scales.cellNum_eq_nn hj.le)
      (S.complexAverage _ _ U₀.toConfig)]
  rw [Scales.blockCentre_cast_eq_up hj, cast_complexAverage D,
    DomainSeq.cast_complexAxialMinimiser] at hc ⊢
  rw [cast_complexAverage D]
  exact trans_principal_eq hlt hmem hchart hc _

end Axial

namespace Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
  {m : ℕ} {A : Label.StageForms N C n P}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A bond inside a gauge block belongs to the fine bonds and the layer of its stage
(Core `lem:stage-coordinates`(i), `cor:label-data-orders`(iii)). -/
theorem mem_layerBonds_of_mem_stageBlock (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {hm : P.oldOrder n + m < n}
    {z : Site (C.cellNum (P.oldOrder n + m))} (hz : z ∈ ℓ.stageGaugeSites P X _ hm)
    {d : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hd : d ∈ bondsIn (blockOf[C.toScales, hm.trans_le ℓ.ord_le, z])) :
    d ∈ ℓ.stageFineBonds P X _ hm ∧
      d ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ (hm.trans_le ℓ.ord_le).le := by
  have hk := hm.trans_le ℓ.ord_le
  have hD := (mem_inter.1 (mem_stageGaugePoints.1 (Scales.mem_offCentrePoints.1 hz).1)).1
  have hU := (hX.isUnion_stageDomain hm).of_dvd (C.cells_side_dvd_pi hk)
  have hmem (x) (hx : x ∈ blockOf[C.toScales, hm.trans_le ℓ.ord_le, z]) :
      (C.cells _ hk.le).centre x ∈ ℓ.stageDomain P X (P.oldOrder n + m) := by
    refine (hU.centre_mem_iff_centre_parent_mem
      (Scales.cells_side_dvd_cells hk.le hk (Nat.le_succ _)) x).2 ?_
    exact (Scales.mem_blockPts.1 hx).symm ▸ hD
  obtain ⟨hs, ht⟩ := mem_bondsIn.1 hd
  have hs' := hmem _ hs
  have ht' := hmem _ ht
  have hf : d ∈ ℓ.stageFineBonds P X _ hm := by
    refine mem_stageFineBonds.2 ⟨Scales.mem_bondsMeeting.2 (.inl hs'), fun ho ↦ ?_⟩
    exact (Scales.mem_bondsMeeting.1 ho).elim (mem_sdiff.1 (mem_inter.1 hs').2).2
      (mem_sdiff.1 (mem_inter.1 ht').2).2
  refine ⟨hf, ?_⟩
  rw [hX.stageFineBonds_eq hL hm] at hf
  obtain ⟨h₀, h₁, h₂⟩ := ((hX.stageSeq hL m).mem_layerBonds.1 (mem_sdiff.1 hf).1)
  rw [DomainSeq.mem_layerBonds, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm.le,
    DomainSeq.localisedSeq_Ω_of_le hm]
  have hsub := (hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le
    (Nat.le_add_right _ _) hm).trans (minimalDomain_anti (Nat.le_succ _))
  refine ⟨?_, fun h ↦ h₁ (mem_inter.1 h).1, fun h ↦ h₂ (mem_inter.1 h).1⟩
  exact h₀.imp (fun h ↦ mem_inter.2 ⟨h, hsub hs'⟩) (fun h ↦ mem_inter.2 ⟨h, hsub ht'⟩)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Both blocks of `c ∈ 𝖼(D_j)` read layer data at stage `m`, including the fixed bonds
(Core `lem:stage-coordinates`(i), `cor:label-data-orders`(iii)). -/
theorem mem_layerBonds_of_mem_stageBlockPair (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {hm : P.oldOrder n + m < n}
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm)
    {d : Fin 4 × Site (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hd : d ∈ Form1.bondsIn (blockPair C.L c.1 c.2)) :
    (d.1, d.2.cast (ℓ.cellNum_eq_of_lt hm).symm) ∈
      (hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le := by
  have hj := hm.trans_le ℓ.ord_le
  have hc' := (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm).coarse_subset_coarse hc
  have hx := C.centre_natCast_val_mem_bondCells hj hd.1
  rw [← Site.cast_eq_natCast_val (ℓ.cellNum_eq_of_lt hm).symm] at hx
  have hmem := (hX.stageLocalSeq hL 𝔫 (m + 1)).bondCells_subset_Ω_pred_of_mem_bondsMeeting
    𝔫.two_mul_L_le_mul_pow_eMc hj hc' hx
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff]
  constructor
  · refine Scales.mem_bondsMeeting.2 (.inl ?_)
    simp only [Nat.succ_sub_one, stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω,
      stageΩ_succ_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _))] at hmem ⊢
    exact hmem
  · have hout := Scales.mem_bondsWithin_compl.1 (Scales.unitBond_symm_mem_bondsWithin_of_blockPair
      (ℓ.toDomainSeq.isUnion_cells hj).compl
      (Scales.mem_bondsWithin_compl.2 (mem_stageCoarseBonds.1 hc).2) hd.1 hd.2)
    intro h
    refine hout (Scales.bondsMeeting_mono ?_ h)
    exact (DomainSeq.localisedSeq_Ω_subset _).trans (by
      rw [stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
      exact subset_rfl)

/-- In a gauge block the inverse coordinate move recovers the reference field. -/
private theorem eqOnBlock_moveC_pairLabelData (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)
    (W : ComplexData N C.toScales) (A : StageForms N C n P) {hm : P.oldOrder n + m < n}
    {z : Site (C.cellNum (P.oldOrder n + m))} (hz : z ∈ ℓ.stageGaugeSites P X _ hm) :
    Scales.EqOnBlock (hm.trans_le ℓ.ord_le) z
      (moveC (hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m))
        (-Form1.cast (ℓ.cellNum_eq_of_lt hm).symm (A m hm)))
      (C.complexAverage _ (hm.trans_le ℓ.ord_le).le (hX.pairLabelConfig hL 𝔫 Z W A (m + 1))) := by
  have hk := hm.trans_le ℓ.ord_le
  intro d hd
  have hf := (hX.mem_layerBonds_of_mem_stageBlock hL 𝔫 hz hd).1
  have hne : ∀ c ∈ ℓ.stageCoarseBonds P X _ hm,
      unitCentralBond C.L c ≠ (d.1, d.2.cast (ℓ.cellNum_eq_of_lt hm)) := by
    intro c _ he
    have eq : C.centralBondAt _ hk c = d :=
      (C.unitBond _ hk).injective (by
        rw [Scales.unitBond_centralBondAt, Scales.unitBond_apply]
        exact he)
    subst d
    have h := (Scales.mem_blockPts.1 (mem_bondsIn.1 hd).2).trans
      (Scales.mem_blockPts.1 (mem_bondsIn.1 hd).1).symm
    rw [Scales.parent_centralBondAt_add_unit, Scales.parent_centralBondAt] at h
    exact unit_ne_zero (by have := C.three_le_cellNum_succ hk; omega) c.1
      (add_left_cancel (h.trans (add_zero _).symm))
  rw [moveC, hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hf, linearisedMove, moveC,
    unitLinearising_apply, Pi.sub_apply, Pi.sub_apply, unitH_apply_of_forall_ne hne, sub_zero,
    unitProj_apply_of_forall_ne hne, Config.cast_apply_cast, Pi.neg_apply, Pi.neg_apply,
    Form1.cast_apply_eq, MeanTransports.expU_I_neg, inv_mul_cancel_left]

omit [NeZero N] [CompactSpace G.carrier] in
private theorem stageGaugeSite_mem (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {hm : P.oldOrder n + m < n}
    {z : Site (C.cellNum (P.oldOrder n + m))} (hz : z ∈ ℓ.stageGaugeSites P X _ hm) :
    (C.cells _ (hm.trans_le ℓ.ord_le)).centre (CubeGrid.parent
      (C.cells _ (hm.trans_le ℓ.ord_le).le) (C.cells _ (hm.trans_le ℓ.ord_le)) z) ∈
      (C.pi n ℓ.ord_le).unionSites X ∩
        (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) := by
  have hD := (mem_inter.1 (mem_stageGaugePoints.1 (Scales.mem_offCentrePoints.1 hz).1)).1
  rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm, hX.stageSeq_succ_Ω_eq_union hL m]
  exact mem_inter.2 ⟨(mem_inter.1 hD).1, mem_inter.2 ⟨mem_union_right _ hD,
    hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le
      (Nat.le_add_right _ _) hm hD⟩⟩

private theorem norm_aTerm_pairLabelData_le {hm : P.oldOrder n + m < n}
    {W : ComplexData N C.toScales} {δ : ℝ} (hd : hX.IsLabelDataDefined hL 𝔫 Z W A)
    (hA : ‖A m hm‖ ≤ δ) (hδ : δ ≤ blockTransportRadius C.L / 256)
    {z : Site (C.cellNum (P.oldOrder n + m))} (hz : z ∈ ℓ.stageGaugeSites P X _ hm)
    (hax : C.meanTrans (hm.trans_le ℓ.ord_le) (C.complexAverage (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le (Z.field (m + 1)).toConfig) z = 1)
    (hu : ∀ d ∈ bondsIn (blockOf[C.toScales, hm.trans_le ℓ.ord_le, z]),
      ‖(hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m) d.1 d.2 : Mat) - 1‖ ≤
        blockTransportRadius C.L / 4) :
    ‖aTerm (C.meanTrans (hm.trans_le ℓ.ord_le)
      (hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m)) z)‖ ≤
      2 * (8 / blockTransportRadius C.L) ^ 2 * δ ^ 2 := by
  refine Scales.norm_aTerm_meanTrans_le hu
    (B := -Form1.cast (ℓ.cellNum_eq_of_lt hm).symm (A m hm))
    (by rwa [norm_neg, Form1.norm_cast]) hδ fun hg ↦ ?_
  exact Eq.trans ((hd.config (m + 1) hm).meanTrans_complexAverage_eq
    (hX.stageGaugeSite_mem hL 𝔫 hz)
    (hX.eqOnBlock_moveC_pairLabelData hL 𝔫 Z W A hz) hg) hax

/-- The two local conclusions needed at the real centre for `cor:label-data-orders`(iii).
The first follows from the axial gauge of the mean rule. The second uses the plaquettes
of `lem:label-data-real`(ii) together with that gauge. -/
structure IsGaugeFixingCentre (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (hm : P.oldOrder n + m < n) : Prop where
  /-- The average of the next configuration has trivial mean transports. -/
  meanTrans_eq_one : ∀ z ∈ ℓ.stageGaugeSites P X (P.oldOrder n + m) hm,
      C.meanTrans (hm.trans_le ℓ.ord_le) (C.complexAverage (P.oldOrder n + m)
        (hm.trans_le ℓ.ord_le).le (Z.field (m + 1)).toConfig) z = 1
  /-- The data are close to the identity on internal block bonds. -/
  norm_sub_one_le : ∀ z ∈ ℓ.stageGaugeSites P X (P.oldOrder n + m) hm,
      ∀ d ∈ bondsIn (blockOf[C.toScales, hm.trans_le ℓ.ord_le, z]),
      ‖((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex (P.oldOrder n + m) d.1 d.2 : Mat) -
        1‖ ≤ blockTransportRadius C.L / 8

omit [NeZero N] in
/-- Construct the centre hypothesis from the axial gauge of the next stage for the mean rule
and the bound on the current data (Core, proof of `cor:label-data-orders`(iii)). -/
theorem IsGaugeFixingCentre.of_isAxialGauge {hm : P.oldOrder n + m < n}
    (hax : (hX.stageLocalSeq hL 𝔫 (m + 1)).IsAxialGauge
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.hr (Z.field (m + 1)))
    (hF : (hX.stageLocalSeq hL 𝔫 (m + 1)).MeanChains 𝔫.cubeTest.hr (Z.field (m + 1)))
    (hZ : ∀ z ∈ ℓ.stageGaugeSites P X (P.oldOrder n + m) hm,
      ∀ d ∈ bondsIn (blockOf[C.toScales, hm.trans_le ℓ.ord_le, z]),
      ‖((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex (P.oldOrder n + m) d.1 d.2 : Mat) -
        1‖ ≤ blockTransportRadius C.L / 8) :
    hX.IsGaugeFixingCentre hL 𝔫 Z hm where
  meanTrans_eq_one _ hz := hax.meanTrans_complexAverage_eq_one hF
    (mem_inter.1 (hX.stageGaugeSite_mem hL 𝔫 hz)).2
  norm_sub_one_le := hZ

/-- **Core `cor:label-data-orders`(iii), the gauge fixing at one stage.** Vary the outer
field on the ball of radius `r = r_⋄`, keeping the scaled forms `A_j = g_j B_j` fixed, with
`δ = δ'_n`. The hypotheses `hd`, `hmv` and `han` are the conclusions of
`HasSupportMovedMinimiser.exists_labelData_complex_analytic` on this family. At the real centre
the mean rule gives trivial axial transports of the reference field. Smallness on internal
bonds uses the plaquettes of `lem:label-data-real`(ii) and the axial gauge.
The bounds on the move `b` and on `δ` make "for small γ" explicit. -/
theorem norm_complexGaugeFixing_pairLabelData_sub_le
    (hm : P.oldOrder n + m < n) {W : E → ComplexData N C.toScales}
    {r ρ δ b : ℝ} (hr : 0 < r) (hb : b ≤ blockTransportRadius C.L / 16)
    (hA : ‖A m hm‖ ≤ δ) (hδ : δ ≤ blockTransportRadius C.L / 256)
    (hZ : hX.IsGaugeFixingCentre hL 𝔫 Z hm)
    (hd : ∀ p ∈ ball 0 r, hX.IsLabelDataDefined hL 𝔫 Z (W p) A)
    (hmv : ∀ p ∈ ball 0 r,
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex (P.oldOrder n + m)) b
        (hX.pairLabelData hL 𝔫 Z (W p) A m (P.oldOrder n + m)))
    (han : ∀ p ∈ ball 0 r, ∀ d ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le, AnalyticAt ℂ (fun q ↦
        (hX.pairLabelData hL 𝔫 Z (W q) A m (P.oldOrder n + m) d.1 d.2 : Mat)) p)
    {c : E} (hc : ‖c‖ ≤ ρ) (hρ : ρ ≤ r / 4) :
    ‖((𝔫.g (P.oldOrder n + m) : ℂ) ^ 2)⁻¹ * C.complexGaugeFixing (hm.trans_le ℓ.ord_le)
        (ℓ.stageGaugePoints P X (P.oldOrder n + m) hm)
        (hX.pairLabelData hL 𝔫 Z (W c) A m (P.oldOrder n + m)) -
      ((𝔫.g (P.oldOrder n + m) : ℂ) ^ 2)⁻¹ * C.complexGaugeFixing (hm.trans_le ℓ.ord_le)
        (ℓ.stageGaugePoints P X (P.oldOrder n + m) hm)
        (hX.pairLabelData hL 𝔫 Z (W 0) A m (P.oldOrder n + m))‖ ≤
      4 * (8 / blockTransportRadius C.L) ^ 2 *
        #(ℓ.stageGaugePoints P X (P.oldOrder n + m) hm) * (C.L : ℝ) ^ 4 *
        (𝔫.g (P.oldOrder n + m) ^ 2)⁻¹ * δ ^ 2 * ρ / r := by
  let j := P.oldOrder n + m
  have hj := hm.trans_le ℓ.ord_le
  let Pj := ℓ.stageGaugePoints P X j hm
  let U (p : E) := hX.pairLabelData hL 𝔫 Z (W p) A m j
  let F (p : E) := C.complexGaugeFixing hj Pj (U p)
  set a := blockTransportRadius C.L
  have hu (p) (hp : p ∈ ball 0 r) (z) (hz : z ∈ ℓ.stageGaugeSites P X j hm)
      (d) (hd : d ∈ bondsIn (blockOf[C.toScales, hm.trans_le ℓ.ord_le, z])) :
      ‖(U p d.1 d.2 : Mat) - 1‖ ≤ a / 4 := by
    have h := (hmv p hp).norm_sub_one_le
      (by linarith [blockTransportRadius_le C.L])
      (hX.mem_layerBonds_of_mem_stageBlock hL 𝔫 hz hd).2 (G.unitary _ (Subtype.prop _))
    exact h.trans (by linarith [hZ.norm_sub_one_le z hz d hd])
  have hF : DifferentiableOn ℂ F (ball 0 r) := by
    intro p hp
    exact (Scales.analyticAt_complexGaugeFixing (U := U) (P := Pj) (hj := hj) (hu p hp)
      (fun _ hz d hd ↦ han p hp d
        (hX.mem_layerBonds_of_mem_stageBlock hL 𝔫 hz hd).2)).differentiableAt.differentiableWithinAt
  have hM (p) (hp : p ∈ ball 0 r) :
      ‖F p‖ ≤ (C.L : ℝ) ^ 4 * #Pj * (2 * (8 / a) ^ 2 * δ ^ 2) := by
    refine (norm_sum_le_of_le _ (fun z hz ↦ norm_aTerm_pairLabelData_le (hd p hp) hA hδ hz
      (hZ.meanTrans_eq_one z hz) (hu p hp z hz))).trans ?_
    rw [sum_const, nsmul_eq_mul, Scales.card_offCentrePoints, Nat.cast_mul]
    gcongr
    exact_mod_cast Nat.sub_le _ _
  have hc' : c ∈ ball 0 r := mem_ball_zero_iff.2 (by linarith)
  have ht := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hF hr hM
    (ball_subset_closedBall hc') (hM c hc')
  rw [sub_zero] at ht
  rw [← mul_sub, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
    (by positivity)).trans ?_
  change _ ≤ 4 * (8 / a) ^ 2 * #Pj * (C.L : ℝ) ^ 4 * (𝔫.g j ^ 2)⁻¹ * δ ^ 2 * ρ / r
  exact le_of_eq (by ring)

end Label.IsSmallOld

end CoreLean.WilsonLoop
