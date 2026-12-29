module

public import CoreLean.WilsonLoop.Core.BackgroundBaseBridge
public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict
public import CoreLean.WilsonLoop.Core.SupportedMinimiserFamily
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# The minimisers with free data as a holomorphic family

Core `prop:box-denominator`, "The exponent", reads the minimiser `U_{n,X}` with free data in the
chart `B ↦ e^{iB} V` of the data at the order `n`, through the fluctuation of
`lem:support-moved-minimiser`.  This file supplies the family for the minimal sequence of a union
`Z` of cubes and an arbitrary field `B` on the bonds of `T^{(n)}`, before the choice of a box.  The
rows of `B` on the layers are `DomainSeq.straightRows`; those on the lower layers belong to the
bonds near the boundary of `Z`.

## Main statements

* `CubeTestParams.exists_freeMinimiser_gauge_of_expU`: at the rows of `B` the family is the free
  minimiser of the data `e^{iB} V`, up to gauge on the bonds of `Z`.
* `MinimiserConstants.freeSeq_supportGrid`: the grid hypotheses of `thm:support` hold for the
  minimal sequence of `Z`.
* `MinimiserConstants.IsMinimalOrbit.exists_freeMinimiser_family`: the family exists at every small
  regular `V`, with the estimates of `lem:data-action`.

## Implementation notes

The numbers of `thm:support` must fit the numbers `K` of the free minimiser.  This is a hypothesis
on `K` (`m ≤ K.eM₁`, `R₂ ≤ K.R₂`, `K.a₀v ≤ a₀` and the block size of the minimal sequences), as in
`MinimiserConstants.IsMinimalOrbit.exists_free_hessian_base`.

## References

* Core, `prop:box-denominator`, `lem:support-moved-minimiser`, `lem:data-action`, `thm:support`,
  `thm:minimiser`(i), `def:minimal-sequence`, `eq:layer-condition`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex BlockFormDirichlet PairConcrete

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A field on a support which is the restriction of a gauge transform of `A` agrees on the bonds of
the support with a gauge transform of itself (Core `def:support`). -/
theorem SupportField.exists_eqOnBondsIn_gauge {n : ℕ} [NeZero n] {S' : Lattices.SeqDom}
    (h : n = SequenceAverages.N0 S') {D : Finset (Site n)} {U : SupportField G D}
    {A : Config N (SequenceAverages.N0 S')} {w : Site (SequenceAverages.N0 S') → Matˣ}
    (hw : ∀ x, w x ∈ G.carrier)
    (e : U.toSupported S' h = restrictSupport S' _ (A.gauge w)) :
    ∃ u : Site n → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      EqOnBondsIn D (A.cast h.symm) ((U.extend 1).toConfig.gauge u) := by
  subst h
  refine ⟨fun x ↦ (w x)⁻¹, fun x ↦ G.carrier.inv_mem (hw x), fun b hb ↦ ?_⟩
  rw [Config.gauge, SupportField.eqOnBondsIn_of_toSupported_eq e 1 b hb]
  change A b.1 b.2 = (w b.2)⁻¹ * (w b.2 * A b.1 b.2 * (w (b.2 + unit _ b.1))⁻¹) *
    ((w (b.2 + unit _ b.1))⁻¹)⁻¹
  group

/-- **The minimiser with free data in the chart** (Core `prop:box-denominator`, "The exponent";
`thm:minimiser`(i), `lem:support-moved-minimiser`): a family of minimisers on `Z` at the free
minimiser of `V` gives, at the rows of a field `B` with values in `𝔤` on the bonds of `T^{(n)}`, the
free minimiser of the data `V' = e^{iB} V` up to a gauge transformation on the bonds of `Z`. -/
theorem CubeTestParams.exists_freeMinimiser_gauge_of_expU
    {C : CubeSystem} (P : CubeTestParams C G) {𝔱 : TransportRule G C.toScales} {n : ℕ}
    {hn : n ≤ C.k} {Z : Finset (Site C.size)} {V V' : GField G (C.cellNum n)}
    {B₃ r' c c' δ₂ β : ℝ}
    {φ : (LBond (P.freeSeq n hn Z).toSeqDom → Mat) →
      Form1 N (SequenceAverages.N0 (P.freeSeq n hn Z).toSeqDom)}
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (h : IsSupportedMinimiserFamily (P.freeSeq n hn Z).toSeqDom P.hG
      (Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size))) P.a₀v
      ((cubeData C P.hr n hn V).toLayer (P.freeSeq n hn Z))
      (((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig.cast (P.freeSeq n hn Z).size_eq_N0)
      r' c c' δ₂ β φ)
    {B : Fin 4 × Site (C.cellNum n) → Mat} (hB : B ∈ rowPolydisc G _ r')
    (hV' : ∀ b, (V' b.1 b.2 : Matˣ) = expU (Complex.I • B b) * V b.1 b.2)
    (hd : P.IsFreeDefined 𝔱 n hn Z V') :
    ∃ u : Site C.size → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      EqOnBondsIn Z
        (expMul (C.spacing 0) (Form1.cast (P.freeSeq n hn Z).size_eq_N0.symm
            (φ ((P.freeSeq n hn Z).straightRows n hn B)))
          ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig)
        (((P.freeMinimiser 𝔱 n hn Z V').extend 1).toConfig.gauge u) := by
  obtain ⟨w₀, hw₀, hm⟩ := h.minimal _ (DomainSeq.straightRows_mem_rowPolydisc hB)
  have hreg := (CubeTestParams.isFreeDefined_iff_isRegularData H.toMinimiserUniquenessHyp).1 hd
  rw [retainedBackgroundMovedData_straightRows P.hr (P.freeSeq_Ω_succ n hn Z) hV',
    ← (P.freeSeq n hn Z).ef_preimage_toTorus] at hm
  obtain ⟨w, hw, -, he⟩ := H.minimalOrbit.exists_supported_minimiser_gauge H.two_mul_L_le
    H.supportCollar H.a₀v_nonneg H.a₀v_le H.a₁v_nonneg le_rfl hreg
    (CubeTestParams.freeMinimiser_spec hd).1 hw₀ (fun _ _ ↦ rfl) hm
  obtain ⟨u, hu, he'⟩ := SupportField.exists_eqOnBondsIn_gauge _ hw he
  refine ⟨u, hu, ?_⟩
  have ha : aC (P.freeSeq n hn Z).toSeqDom = (C.spacing 0 : ℂ) := by
    change ((SequenceAverages.a0 (P.freeSeq n hn Z).toSeqDom : ℝ) : ℂ) = _
    exact congrArg _ (DomainSeq.a0_toSeqDom _)
  rwa [expMul_cast, Config.cast_cast, ha] at he'

/-- **The grid of the support theorem in the minimal sequence of a region** (Core
`eq:layer-condition`, `def:minimal-sequence`, `thm:support`): for `M_c ≥ L K.R₂ K.M₁`, with numbers
`K` above those of the support theorem, a union of cubes of `π_n` is a wide support of its minimal
sequence. -/
theorem MinimiserConstants.freeSeq_supportGrid {L m R₂ : ℕ} (hL : 4 ≤ L)
    {K : MinimiserConstants G r L} (hmK : m ≤ K.eM₁) (hR : R₂ ≤ K.R₂) {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {C : CubeSystem} (hCL : C.L = L) (heMc : eMc ≤ C.mT) (hM₂ : eMc ≤ C.eM₂) {n : ℕ} (hn : n ≤ C.k)
    {Z : Finset (Site C.size)} (hZ : (C.pi n hn).IsUnion Z) :
    m ≤ eMc ∧ C.L * R₂ * C.L ^ m ≤ C.L ^ eMc ∧ 10 * C.L ^ eMc < C.L ^ C.mT ∧
      RetainedSupportWideCollar ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).toSeqDom m R₂
        (C.toTorus Z) := by
  subst L
  have hk' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hm := hmK.trans (K.eM₁_le_of_mul_le hk')
  have hpow : C.L ^ m ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos hmK
  have hcol : R₂ + 1 ≤ C.L * K.R₂ :=
    (show R₂ + 1 ≤ 3 * K.R₂ by have := K.R₂_pos; omega).trans
      (Nat.mul_le_mul_right _ C.three_le_L)
  let hS := (K.cubeTestParams hr hG C eMc heMc).freeSeqSupport (eM₁ := m) (heM₁ := by omega)
    (Nat.succ_pos R₂) K.M₁_pos ((Nat.mul_le_mul hcol hpow).trans hMc) hM₂ hZ
  have hW := hS.retainedSupportWideCollar (Nat.lt_succ_self R₂)
  unfold hS at hW
  erw [CubeTestParams.freeSeqSupport_sites] at hW
  refine ⟨hm, (Nat.mul_le_mul (Nat.mul_le_mul_left C.L hR) hpow).trans hMc, ?_, hW⟩
  calc
    _ < C.L ^ 2 * C.L ^ eMc := Nat.mul_lt_mul_of_pos_right (by nlinarith)
      (pow_pos C.L_pos _)
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)

/-- **The minimisers with free data in the chart of `lem:data-action`** (Core
`prop:box-denominator`, "The exponent"; `lem:data-action`(i)–(ii)).  There are numbers, chosen
before the sequence, such that at regular data `V` with `ε ≤ ε_s` on a union `Z` of cubes there is a
holomorphic family `φ` of the minimisers on `Z`, based at the free minimiser of `V`, with the
estimates of `lem:data-action`.  For a field `B` with values in `𝔤` on the bonds of `T^{(n)}` with
`‖B‖_∞ ≤ r_s`, the free minimiser of `V' = e^{iB} V` is defined and is `e^{ia₀φ(B̂)}` times that of
`V` up to gauge on the bonds of `Z`, `B̂` the rows of `B` on the layers. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_freeMinimiser_family [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR₂ : 4 * L ≤ R₂) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (ha₁ : 0 < a₁)
    (hB₃ : 0 < B₃) :
    ∃ εs rs B₆ B₆' δ₂ CG ϱ : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < B₆ ∧ 0 ≤ B₆' ∧ 0 < δ₂ ∧ 1 ≤ CG ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
      (Z : Finset (Site C.size)), (C.pi n hn).IsUnion Z →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), 0 ≤ ε → ε ≤ εs → C.PlaqSmallOn n hn Z ε V →
    let P := K.cubeTestParams hr hG C eMc heMc
    let D := P.freeSeq n hn Z
    let T := D.toSeqDom
    let W := Site.cast D.size_eq_N0 '' (Z : Set (Site C.size))
    let V₀ := (cubeData C hr n hn V).toLayer D
    let U₀ := ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig.cast D.size_eq_N0
    ∃ φ, IsDataAction (S := T) hG W U₀ V₀ a₀ (B₃ * ε) rs CG φ ∧
      IsSupportedMinimiserFamily T hG W K.a₀v V₀ U₀ rs B₆ B₆' δ₂ β φ ∧
      ∀ B ∈ rowPolydisc G (Fin 4 × Site (C.cellNum n)) rs, ∀ V' : GField G (C.cellNum n),
        (∀ b, (V' b.1 b.2 : Matˣ) = expU (Complex.I • B b) * V b.1 b.2) →
        P.IsFreeDefined 𝔱 n hn Z V' ∧
        ∃ u : Site C.size → Matˣ, (∀ x, u x ∈ G.carrier) ∧
          EqOnBondsIn Z
            (expMul (C.spacing 0) (Form1.cast D.size_eq_N0.symm (φ (D.straightRows n hn B)))
              ((P.freeMinimiser 𝔱 n hn Z V).extend 1).toConfig)
            (((P.freeMinimiser 𝔱 n hn Z V').extend 1).toConfig.gauge u) := by
  obtain ⟨εs, rs, B₆, B₆', δ₂, CG, ϱ, _, hεs, hrs, hB₆, hB₆', hδ₂, hCG, H⟩ :=
    hbg.exists_minimiserFamily (by omega) hR₂ hB₃ ha₁ K.a₀v_pos ha
  have ha₁v := K.a₁v_pos
  refine ⟨min εs (min (K.a₁v / 2) (avgDomainConst N r L)), min rs (K.a₁v / 8), B₆, B₆', δ₂, CG, ϱ,
    lt_min hεs (lt_min (by positivity) (avgDomainConst_pos hr.pos (by omega))),
    lt_min hrs (by positivity), hB₆, hB₆', hδ₂, hCG, ?_⟩
  intro eMc hMc hϱ C hCL heMc hM₂ 𝔱 n hn Z hZ V ε hε hεs' hV P D T W V₀ U₀
  obtain ⟨hm, hM, hw, hW⟩ :=
    MinimiserConstants.freeSeq_supportGrid (K := K) (hr := hr) (hG := hG) (by omega) hmK hR
      hMc hCL heMc hM₂ hn hZ
  subst L
  have hk' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hH := hk.minimiserHyp_freeSeq (C := C) rfl heMc hk' hM₂ hn hZ
  have hreg := P.isRegularData_cubeData_freeSeq hV hε (hZ.of_dvd (C.cells_side_dvd_pi hn))
  have hε₂ : ε ≤ K.a₁v / 2 := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  -- the minimiser is defined at a field with plaquettes at most `a₁`
  have hdef {V' : GField G (C.cellNum n)} (h : C.PlaqSmallOn n hn Z K.a₁v V') :
      P.IsFreeDefined 𝔱 n hn Z V' :=
    (CubeTestParams.isFreeDefined_iff_isRegularData hH.toMinimiserUniquenessHyp).2
      (P.isRegularData_cubeData_freeSeq h ha₁v.le (hZ.of_dvd (C.cells_side_dvd_pi hn)))
  have hdV := hdef (hV.mono (hε₂.trans (by linarith)))
  have hmin := (supportedMinimalField_toSupported_iff hr hH.two_mul_L_le hH.supportCollar hG
    K.a₀v_pos.le K.a₀v_le_regAvgSmallConst).2 (CubeTestParams.freeMinimiser_spec hdV).1
  let Y := P.freeSeqSupport (eM₁ := K.eM₁)
    (heM₁ := by have := K.eM₁_le_of_mul_le hk'; omega) K.R₂_pos (pow_pos C.L_pos _) hk' hM₂ hZ
  have heM₁ : 1 ≤ K.eM₁ := by have := K.two_le_eM₁; omega
  have hregS := (Y.isRegularData_iff hr heM₁ hH.two_mul_L_le
    (hεs'.trans ((min_le_right _ _).trans (min_le_right _ _)))).1 hreg
  change SupportedRegularData T W V₀ ε at hregS
  have H' := H D.toSeqDom rfl hm hM le_rfl hϱ hw (C.toTorus Z) hW
  have e : (WalkLocal.retainedBaseReblock D.toSeqDom m hm
      (WalkLocal.retained_base_cells hm)).ef ⁻¹' C.toTorus Z = W :=
    D.ef_preimage_toTorus Z
  dsimp only at H'
  rw [e] at H'
  obtain ⟨_, _, _, _, _, _, hda, hf⟩ := H' ε V₀
    ((P.freeMinimiser 𝔱 n hn Z V).toSupported T D.size_eq_N0) hε (hεs'.trans (min_le_left _ _))
    (Data.toLayer_mem D _) hregS hmin
  have hU : supportedConfigValue (WalkLocal.retainedBaseReblock D.toSeqDom m hm
      (WalkLocal.retained_base_cells hm)) W
      ((P.freeMinimiser 𝔱 n hn Z V).toSupported T D.size_eq_N0) = U₀ :=
    SupportField.supportedConfigValue_toSupported ..
  rw [hU] at hda hf
  have hf' := hf.mono (min_le_left rs (K.a₁v / 8))
  refine ⟨_, hda.mono (min_le_left _ _), hf', fun B hB V' hV' ↦ ?_⟩
  have hdV' := hdef ((hV.of_expU hB hV').mono (by linarith [min_le_right rs (K.a₁v / 8)]))
  exact ⟨hdV', P.exists_freeMinimiser_gauge_of_expU hH hf' hB hV' hdV'⟩

end CoreLean.WilsonLoop
