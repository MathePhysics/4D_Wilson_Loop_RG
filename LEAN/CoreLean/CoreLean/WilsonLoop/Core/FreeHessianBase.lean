module

public import CoreLean.LP3e
public import CoreLean.RetainedSupportComplete
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.FreeDataLog
public import CoreLean.WilsonLoop.Core.RetainedSupportTrivial
public import CoreLean.WilsonLoop.Core.SupportInner
public import CoreLean.WilsonLoop.Core.SupportedGaugeBridge
public import CoreLean.WilsonLoop.Core.SupportedMinimalOrbit
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion

/-!
# The base of the free Hessian on a support

## Main statements

* `MinimalOrbit.exists_supported_minimiser_gauge` identifies a supported minimum
  with the specified minimiser up to gauge.
* `MinimiserConstants.IsMinimalOrbit.exists_free_hessian_base` gives the pure gauge
  and the small real field at the base of Core `lem:free-hessian`.

## Implementation notes

Use the closed chart of `thm:support` at the trivial configuration. Its constant
for the full move, including the exterior rows, plays the role of `B₆`. Only the
values on support bonds enter the equality of configurations. The gauge is one
elsewhere and the form is zero on all other bonds.

## References

Core, `lem:free-hessian`, `thm:support`, `thm:background-field`(ii)–(iii),
`eq:background-bounds`, `lem:covariance`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceOperators WalkLocal PairConcrete RetainedVariational
  BlockFormDirichlet RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

section Field

variable {S : SeqDom}

omit [NeZero N] in
/-- The physical norm of the field and its first differences is unchanged by a
unitary gauge (Core `lem:covariance`(ii), `eq:background-bounds`). -/
theorem WalkLocal.landauFieldNorm_gauge (U : Config N (SequenceAverages.N0 S))
    (v : Bp S → ℝ) {w : Fine[S] → Matˣ} (hw : ∀ x, w x ∈ G.carrier) (A : Forms[S]) :
    landauFieldNorm (U.gauge w) v (AdF1 w A) = landauFieldNorm U v A := by
  have hd (i j : Fin 4) : Dfw (aC S) (U.gauge w) i (AdF1 w A j) =
      AdF0 w (Dfw (aC S) U i (A j)) := Dfw_gauge _ _ _ _ _
  unfold landauFieldNorm
  simp only [landauValueNorm, hd]
  simp only [AdF0, AdF1, G.opNorm_Ad (hw _)]

/-- The inner solution and the exterior term are both zero off the support
(Core `thm:support`, `lem:support-moved-minimiser`). -/
theorem RetainedVariational.RetainedSupportedInnerBackgroundAt.movedForm_eq_zero
    {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {V : LBond S → Matˣ} {D : Forms[S] → retainedLayerBonds S Ω → Mat}
    {F : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]} {r δ β b b' : ℝ}
    (h : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β b b')
    (hΩ : S.IsWide Ω) {W : Set Fine[S]} (hs : S.ef ⁻¹' Ω ⊆ W)
    {B : LBond S → Mat} (hB : ∀ c, B c ∈ G.lieC) (hr : ‖B‖ ≤ r)
    (i : Fin 4) (x : Fine[S]) (hx : x ∉ bondsOf W i) :
    retainedSupportMovedForm hG W Ω hΩ U V D F B i x = 0 := by
  classical
  let Y := B - retainedSupportExteriorData W Ω B
  have hy (c) : Y c ∈ G.lieC := by
    simp only [Y, Pi.sub_apply, retainedSupportExteriorData]
    split_ifs
    · rw [sub_self]
      exact (G.lieCSubmodule hG).zero_mem
    · simpa using hB c
  have hf := (h.2 Y hy ((retained_support_inner_data_norm W Ω B).trans hr)).2.1
  have hi : x ∉ bondsOf (S.ef ⁻¹' Ω) i := fun h ↦ hx ⟨hs h.1, hs h.2⟩
  have hz := congrFun (congrFun hf i) x
  change (bondsOf (S.ef ⁻¹' Ω) i).indicator
    (fun y ↦ piProj hG (retainedSupportedComparisonSolution hG Ω U V D F Y i y)) x = _ at hz
  rw [Set.indicator_of_notMem hi] at hz
  simpa [retainedSupportMovedForm, retainedSupportExteriorForm, hx, Y] using hz.symm

end Field

namespace RetainedVariational

/-- **The supported background theorem at one** (Core `thm:background-field`(ii)–(iii),
`thm:support`, `lem:free-hessian`). Choose the data radius before the sequence.
For a smaller variational cutoff `a`, take `ε_⋆` small enough that even the minimiser
at the edge of the closed data ball belongs to the smaller class. The bound on
the full supported move uses `C_mm`, as specified in `thm:support`. -/
theorem RetainedVariationalProblemOnSupportAt.exists_supported_move_one
    [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C a₀ a₁ B₃ β a : ℝ}
    (h : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C a₀ a₁ B₃ β)
    (hB₃ : 0 < B₃) (ha : 0 < a) (ha₀ : a ≤ a₀) :
    ∃ Cd εs B₆ ϱ : ℝ, 1 ≤ Cd ∧ 0 < εs ∧ 0 ≤ B₆ ∧
    ∀ S : SeqDom, S.L = L → m ≤ S.mM → S.L * R₂ * S.L ^ m ≤ S.L ^ S.mM →
      27 ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m R₂ W →
    ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ Cd * εs →
    ∃ (A : Forms[S]) (u : Fine[S] → Matˣ), (∀ i x, A i x ∈ G.lie) ∧
      (∀ i x, x ∉ bondsOf (S.ef ⁻¹' W) i → A i x = 0) ∧
      landauFieldNorm (S := S) oneC (fun _ ↦ 1) A ≤ B₆ * ‖B‖ ∧
      (∀ x, u x ∈ G.carrier) ∧
      SupportedMinimalField S hG (S.ef ⁻¹' W) a (retainedBackgroundMovedData 1 B)
        (restrictSupport S _ ((AverageHolo.moveC oneC (aC S • A)).gauge u)) := by
  obtain ⟨Cd, Cd', _, _, hd, hd', _, _, _, _, _, hclosed⟩ := h.background
  obtain ⟨ac, r, B₆, b, _, _, ϱ, hac, hac', _, hb, _, hb₆, _, _, hchart⟩ := hclosed
  have hp : 0 < Cd' := by linarith
  let εs := min ac (a / B₃) / Cd'
  have he : 0 < εs := by unfold εs; positivity
  have hcut : Cd' * εs ≤ min ac (a / B₃) := (le_div_iff₀' hp).mp le_rfl
  obtain ⟨hec, hea⟩ := le_min_iff.mp hcut
  refine ⟨Cd, εs, B₆, ϱ, hd, he, hb.trans hb₆, ?_⟩
  intro S hSL hm hM hR hϱ hw W hW B hB hsize
  let T := retainedBaseReblock S m hm (retained_base_cells hm)
  let Z := S.ef ⁻¹' W
  obtain ⟨hr, hΩ, D, F, hmove, hi, _, hreg⟩ :=
    hchart S hSL hm hM hR hϱ hw W hW εs he.le hec 1 (restrictSupport T Z 1)
      (fun _ ↦ G.carrier.one_mem) (supportedRegularData_one Z he.le)
      (supportedMinimalField_one hG Z (ha.le.trans ha₀))
  rw [supportedConfigValue_restrictSupport_one (S := T) Z] at hmove hi
  have hBr := hsize.trans_lt hr
  have hBc (c) := G.lie_subset_lieC (hB c)
  obtain ⟨_, _, _, _, _, hnorm, _, _, hreal, _⟩ := hmove.2.2 B hBr hBc
  obtain ⟨hA, hu, _, hmin⟩ := hreal hB
  have hsub : T.ef ⁻¹' retainedSupportInner S m R₁ W ⊆ Z :=
    Set.preimage_mono (retained_support_inner_subset S m R₁ W)
  refine ⟨_, _, hA, hi.movedForm_eq_zero hΩ hsub hBc hBr.le,
    (landauFieldNorm_le_backgroundFieldNorm (S := T) _ _).trans hnorm, hu, ?_⟩
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hwalk : 10 * T.L ^ T.mM < T.L ^ T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hw
  obtain ⟨hV, hregV⟩ := hreg B hsize hB
  have ho := (h.core.minimalOrbit T hSL rfl hTR hwalk W hW _ hV _
    (mul_pos hp he).le (hec.trans hac') hregV).orbit hG T W
  have hcrit := ho.choose_spec.2.2.2 _ hmin
  have hsmall := ho.regular_of_critical G.carrier_le_complexified _ hmin.1 hmin.2.1 hcrit
  exact hmin.mono_class ha₀ (retained_supported_regularField_mono hG T Z _
    ((le_div_iff₀' hB₃).mp hea) hsmall)

end RetainedVariational

namespace WilsonLoop

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

/-- **Identification of the supported minimum up to gauge** (Core `thm:minimiser`(i),
`thm:support`). Only equality of the data on the support rows is required.
The gauge on the fine torus is chosen to equal one off the support. -/
theorem MinimalOrbit.exists_supported_minimiser_gauge {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    {a₀ a₁ B₃ ε : ℝ} (h : MinimalOrbit hr D W hG a₀ a₁ B₃)
    (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hc : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (ha : 0 ≤ a₀) (ha' : a₀ ≤ regAvgSmallConst G r S.L)
    {V : Data G S} (hε : 0 ≤ ε) (hε' : ε ≤ a₁) (hV : IsRegularData hr D W V ε)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀ V U)
    {V' : LBond D.toSeqDom → Matˣ}
    {A : Config N (SequenceAverages.N0 D.toSeqDom)} {u : Fine[D.toSeqDom] → Matˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    (hv : ∀ c ∈ retainedLayerBonds D.toSeqDom (D.toSeqDom.ef '' (D.toSeqDom.ef ⁻¹' S.toTorus W)),
      V' c = V.toLayer D c)
    (hm : SupportedMinimalField D.toSeqDom hG (D.toSeqDom.ef ⁻¹' S.toTorus W) a₀ V'
      (restrictSupport D.toSeqDom _ (A.gauge u))) :
    ∃ w : Fine[D.toSeqDom] → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x ∉ D.toSeqDom.ef ⁻¹' S.toTorus W, w x = 1) ∧
      U.toSupported D.toSeqDom D.size_eq_N0 = restrictSupport D.toSeqDom _ (A.gauge w) := by
  classical
  rw [D.ef_preimage_toTorus] at hv hm ⊢
  let Z := Site.cast D.size_eq_N0 '' (W : Set (Site S.size))
  obtain ⟨U', heq⟩ : restrictSupport D.toSeqDom Z (A.gauge u) ∈
      Set.range (SupportField.toSupported (G := G) (D := W) D.toSeqDom D.size_eq_N0) := by
    rw [SupportField.range_toSupported]
    exact hm.2.1.1
  have hU' := (RetainedSmallField.supportedMinimal_congr (hG := hG) hv _).mp hm
  rw [← heq, supportedMinimalField_toSupported_iff hr hRM hc hG ha ha'] at hU'
  obtain ⟨g, -, hg⟩ := DomainSeq.mem_orbit_detGauges_iff.mp
    (h.isMinimal_orbit V ε hε hε' hV U' U hU' hU)
  let v : Fine[D.toSeqDom] → Matˣ := Site.castGauge D.size_eq_N0 g
  refine ⟨Z.mulIndicator (v * u), fun x ↦ ?_, fun x hx ↦ Set.mulIndicator_of_notMem hx _, ?_⟩
  · by_cases hx : x ∈ Z
    · rw [Set.mulIndicator_of_mem hx]
      exact G.carrier.mul_mem (g _).2 (hu _)
    rw [Set.mulIndicator_of_notMem hx]
    exact G.carrier.one_mem
  rw [hg, SupportField.toSupported_gauge D.toSeqDom D.size_eq_N0 U' g, heq]
  funext b
  rw [gaugeSupportedConfig_apply]
  have hx : b.val.2 ∈ Z := b.property.1
  have hy : b.val.2 + unit _ b.val.1 ∈ Z := b.property.2
  simp only [restrictSupport, Config.gauge, Set.mulIndicator_of_mem hx,
    Set.mulIndicator_of_mem hy, Pi.mul_apply, mul_inv_rev, mul_assoc, v]

/-- **The pure gauge and real perturbation at the base** (Core `lem:free-hessian`).
The equality is on the support, while the gauge and the first-difference bound
are on the whole torus. -/
structure IsFreeHessianBase (G : GaugeGroup N) (S : SeqDom) (W : Set Fine[S])
    (Ue : SupportedConfig S W N) (α : ℝ) (w : Fine[S] → Matˣ) (A : Forms[S]) : Prop where
  /-- The gauge transformation `w` has values in `G`. -/
  gauge_mem : ∀ x, w x ∈ G.carrier
  /-- `w` is trivial off the support. -/
  gauge_one : ∀ x ∉ W, w x = 1
  /-- The perturbation has values in the Lie algebra. -/
  real : ∀ i x, A i x ∈ G.lie
  /-- The perturbation vanishes off the bonds of the support. -/
  supported : ∀ i x, x ∉ bondsOf W i → A i x = 0
  /-- The perturbation and its first differences are at most `α` in layer units
  (Core `eq:background-bounds`). -/
  norm_le : landauFieldNorm (S := S) (oneC.gauge w) (fun _ ↦ 1) A ≤ α
  /-- On the support `U^e = e^{i a₀ A} U`, with the pure gauge `U` of `w`. -/
  eq_move : Ue = restrictSupport S W (AverageHolo.moveC (oneC.gauge w) (aC S • A))

omit [NeZero N] [CompactSpace G.carrier] in
/-- The base does not depend on the block size of the sequence (Core `lem:free-hessian`,
where the sequence is read with the block size `M₁`). -/
theorem IsFreeHessianBase.reblock {S : SeqDom} {W : Set Fine[S]} {Ue : SupportedConfig S W N}
    {α : ℝ} {w : Fine[S] → Matˣ} {A : Forms[S]} (h : IsFreeHessianBase G S W Ue α w A)
    {m : ℕ} (hm : m ≤ S.mM) :
    IsFreeHessianBase G (retainedBaseReblock S m hm (retained_base_cells hm)) W Ue α w A :=
  { h with }

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}
  {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {V : GField G (C.cellNum n)}
  {ε B₃ : ℝ} (h : C.IsFreeDataRegion n hn Z Λ)

include h

/-- The free minimiser is defined when the plaquette bound meets the data cutoff
(Core `prop:free-data`, `thm:minimiser`). -/
theorem isFreeDefined_of_plaqSmallOn
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (hV : C.PlaqSmallOn n hn Z ε V) (hε : ε ≤ P.a₁v) :
    P.IsFreeDefined 𝔱 n hn Z V :=
  (CubeTestParams.isFreeDefined_iff_isRegularData H).mpr ((h.isRegularData_freeSeq P hV).mono hε)

/-- **The free minimiser belongs to `𝔘_Z(B₃ ε)`** on the support of the minimal
sequence (Core `lem:free-hessian`, `thm:minimiser`(i)). -/
theorem supportedRegularField_freeMinimiser
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (hB : 0 ≤ B₃) (hV : C.PlaqSmallOn n hn Z ε V) (hε : ε ≤ P.a₁v) :
    SupportedRegularField (P.freeSeq n hn Z).toSeqDom P.hG
      (Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size)))
      (P.freeSupported 𝔱 n hn Z V) (B₃ * ε) := by
  have hd : P.IsFreeDefined 𝔱 n hn Z V :=
    h.isFreeDefined_of_plaqSmallOn H.toMinimiserUniquenessHyp hV hε
  have h₀ := h.plaqSmallOn_nonneg hV
  exact (supportedRegularField_toSupported_iff P.hG _ _ (mul_nonneg hB h₀)).mpr
    (CubeTestParams.freeMinimiser_mem_regularFields H.minimalOrbit hB H.a₁v_nonneg hd hV h₀
      (h.isUnion.of_dvd ((C.cells_side_dvd_pi hn).trans (C.pi_side_dvd_r hn))))

end CubeSystem.IsFreeDataRegion

/-- **The base of Core `lem:free-hessian`**. At the constants of `thm:minimiser`
and `thm:support`, choose the radius before the box. The support theorem may have
been chosen at a smaller block size. The first and last conditions of `eq:free-hessian-smallness`
suffice. In the tree gauge, the specified free minimiser is the move of a pure
gauge by `Ad_w A₀`, with the bound
`α'₁ = 500 √N B₆ M R_n ε` of `eq:background-bounds`. The Core cites that inequality
for `B₆`. Here `B₆` is the constant of the closed chart of `thm:support` for the full
supported move, which includes the exterior term.

The numbers of the support are chosen first (`retained_support`), then `K` with `m ≤ K.eM₁`,
`R₂ ≤ K.R₂` and `K.a₀v ≤ a₀`. In the subsequent choice of `M_c = L^eMc`
(`eq:layer-condition`), include the closed chart threshold `ϱ ≤ 27 M_c` among
the lower bounds, before choosing `M₂` and the cube system. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_free_hessian_base [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (hB₃ : 0 < B₃) :
    ∃ Cd εs B₆ ϱ : ℝ, 1 ≤ Cd ∧ 0 < εs ∧ εs ≤ K.a₁v ∧ 0 ≤ B₆ ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
      (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), C.PlaqSmallOn n hn Z ε V →
    (∀ b ∈ axialTree ((C.cells n hn).pointsIn Z), V b.1 b.2 = 1) →
    500 * Real.sqrt N * C.M * C.R n * ε ≤ min (Cd * εs) r → ε ≤ εs →
    let D := (K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z
    ∃ w A₀, IsFreeHessianBase G D.toSeqDom (Site.cast D.size_eq_N0 '' (Z : Set (Site C.size)))
      ((K.cubeTestParams hr hG C eMc heMc).freeSupported 𝔱 n hn Z V)
      (500 * Real.sqrt N * B₆ * C.M * C.R n * ε) w (AdF1 w A₀) := by
  obtain ⟨Cd, εs, B₆, ϱ, hd, he, h6, H⟩ := hbg.exists_supported_move_one hB₃ K.a₀v_pos ha
  refine ⟨Cd, min εs K.a₁v, B₆, ϱ, hd, lt_min he K.a₁v_pos, min_le_right _ _, h6, ?_⟩
  intro eMc hMc hϱ C hCL heMc hM₂ 𝔱 n hn Z Λ h V ε hV ht hs hε
  subst L
  intro D
  let P := K.cubeTestParams hr hG C eMc heMc
  have hk' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  have hH := hk.minimiserHyp_freeSeq (C := C) rfl heMc hk' hM₂ hn hZ
  have hdata := h.isRegularData_freeSeq P hV
  obtain ⟨B, hLie, hB, hY⟩ := h.exists_freeData_log P hV ht (hs.trans (min_le_right _ _))
  have he0 := h.plaqSmallOn_nonneg hV
  have he1 := hε.trans (min_le_right _ _)
  have hdef : P.IsFreeDefined 𝔱 n hn Z V :=
    h.isFreeDefined_of_plaqSmallOn hH.toMinimiserUniquenessHyp hV he1
  have hm := hmK.trans (K.eM₁_le_of_mul_le hk')
  have hpow : C.L ^ m ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos hmK
  have hMc' := (Nat.mul_le_mul (Nat.mul_le_mul_left C.L hR) hpow).trans hMc
  have hcol : R₂ + 1 ≤ C.L * K.R₂ :=
    (show R₂ + 1 ≤ 3 * K.R₂ by have := K.R₂_pos; omega).trans
      (Nat.mul_le_mul_right _ C.three_le_L)
  have hW := P.retainedSupportWideCollar_freeSeq K.M₁_pos
    ((Nat.mul_le_mul hcol hpow).trans hMc) hM₂ hZ
  have hwalk : 10 * C.L ^ eMc < C.L ^ C.mT := calc
    _ < C.L ^ 2 * C.L ^ eMc := Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos C.L_pos _)
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)
  have hsize := (hB.trans (hs.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hd))
  obtain ⟨A, u, hA, hsupp, hnorm, hu, hmin⟩ :=
    H D.toSeqDom rfl hm hMc' le_rfl hϱ hwalk (C.toTorus Z) hW B hLie hsize
  have hM₁ : 2 * C.L ≤ K.M₁ :=
    C.toScales.two_mul_L_le_sq.trans (Nat.pow_le_pow_right C.L_pos K.two_le_eM₁)
  obtain ⟨w, hw, hout, heq⟩ := hH.minimalOrbit.exists_supported_minimiser_gauge
    hH.two_mul_L_le (minimalSeq_supportCollar hM₁) K.a₀v_pos.le K.a₀v_le_regAvgSmallConst
    he0 he1 hdata (CubeTestParams.freeMinimiser_spec hdef).1 hu hY hmin
  rw [D.ef_preimage_toTorus] at hout hsupp
  refine ⟨w, A, hw, hout, fun i x ↦ G.Ad_mem_lie (hw x) (hA i x),
    fun i x hx ↦ by simp [AdF1, hsupp i x hx, Ad], ?_, ?_⟩
  · rw [landauFieldNorm_gauge _ _ hw]
    exact (hnorm.trans (mul_le_mul_of_nonneg_left hB h6)).trans_eq (by ring)
  · refine heq.trans ?_
    rw [← RelativeAverage.moveC_gauge]
    congr 2
    funext i x
    simp only [AdF, AdF1, Pi.smul_apply, Ad_smul]

end WilsonLoop

end CoreLean
