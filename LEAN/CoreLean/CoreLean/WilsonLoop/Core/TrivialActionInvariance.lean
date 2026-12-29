module

public import CoreLean.WilsonLoop.Core.BlockFieldLog
public import CoreLean.WilsonLoop.Core.CubeTestNearOne
public import CoreLean.WilsonLoop.Core.GridSymmetry
public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.GridIsometries
public import CoreLean.WilsonLoop.Core.SmallMinimalScales
public import CoreLean.WilsonLoop.Core.TorusIsometryCells
public import CoreLean.WilsonLoop.Core.TrivialActionFamily

@[expose] public section

/-!
# The invariance of the action of the trivial term

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii). For the term without large-field regions the density with respect to the Haar measure is

`p_n(V) = e^{K + 𝒜(W(B(V)))}`

for the fields `V` near `1`, with the action `𝒜` of the term (`CoreTerm.trivialAction`) at the representative `W(B(V)) = e^{ia₀𝓗_n(B(V))}` of the minimal
configurations for `V`: the test function is `1`, the background is a transform of `W(B(V))` by a gauge transformation with values in `G`, and the action is
gauge invariant (`CoreTerm.integrand_re_eq`). The density is continuous; so if the measure of the term is invariant under a symmetry `g` of the lattice
`T^{(n)}`, then `𝒜(W(B(gV))) = 𝒜(W(B(V)))` for all `V` near `1` (`CoreTerm.trivialAction_pullback`). The measure is invariant under the isometries which preserve the grid
`𝗋_n` (`IsGridIsometry`, `CoreTerm.IsSymmetric`).
-/

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedGauge RetainedVariational RetainedSmallField SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Two configurations are equal if their transports to another size are. -/
theorem config_eq_of_cast {m m' : ℕ} (e : m = m') {U V : Config N m} (h : U.cast e = V.cast e) : U = V := by
  subst e
  exact h

/-- A configuration whose transport is a gauge transform is the gauge transform of the transported configuration. -/
theorem config_eq_gauge_of_cast {m m' : ℕ} (e : m = m') {U : Config N m} {V : Config N m'} {w : Site m' → GLN} (h : U.cast e = V.gauge w) :
    U = (V.cast e.symm).gauge fun x => w (x.cast e) := by
  subst e
  exact h

/-- If a gauge transform, by a transformation with values in `G`, has its values in `G`, then so has the configuration. -/
theorem isGField_of_gauge {m : ℕ} {U V : Config N m} {w : Site m → GLN} (hw : ∀ x, w x ∈ G.carrier) (hU : LatticeKappa.IsGField G U)
    (h : U = V.gauge w) : LatticeKappa.IsGField G V := fun μ x => by
  have h5 : U μ x = w x * V μ x * (w (x + unit _ μ))⁻¹ := congrFun (congrFun h μ) x
  have h6 : V μ x = (w x)⁻¹ * U μ x * w (x + unit _ μ) := by rw [h5]; group
  rw [h6]
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hw x)) (hU μ x)) (hw _)

/-- **The representative `e^{ia₀𝓗_n(B)}` of the minimal configurations of the torus**, on the lattice of the cube system. -/
def torusMinimiser {hG : G.LieInput} {Q : PairSetting hG C.seqDom} {hn : n ≤ C.k} (ch : ZoneChart C.seqDom Q Set.univ n hn)
    (B : LBond (zoneT C.seqDom Q Set.univ n hn) → G.lieCSubmodule hG) : Config N C.size :=
  (zoneE (S := C.seqDom) ch (dataL hG _ B)).cast C.size_eq_N0.symm

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {S : DensitySpaces N C} {𝔒 : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)} {ϱ : Density C G n}

/-- **The minimal configurations for a field near `1` and the action of the trivial term**: there is `δ > 0` such that for `V` with `‖V(b) - 1‖ < δ` every
minimal configuration for `V` is a transform of `W(B(V))` by a gauge transformation with values in `G`, `W(B(V))` has its values in `G` if there is one, and
`B(V)` lies in the ball on which the terms are defined. -/
theorem exists_minimal_orbit (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L}
    (hP₀ : P₀.Good) {Q : PairSetting c.hG C.seqDom} (hSL : C.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM) (hβ : Q.βd ≤ Q.P.βb) (hn1 : 1 ≤ n) (hn : n ≤ C.k) (ch : ZoneChart C.seqDom Q Set.univ n hn) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ V ∈ GField.nearOne G (C.cellNum n) δ, blockLog Q hn V ∈ Metric.ball 0 ρ ∧
      ∀ U : GField G C.size, MinimalField (fullSeq C.seqDom n hn) c.hG c.a₀v (blockData V (fullSeq C.seqDom n hn)) (U.toConfig.cast C.size_eq_N0) →
        LatticeKappa.IsGField G (torusMinimiser ch (blockLog Q hn V)) ∧
          ∃ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) ∧ U.toConfig = (torusMinimiser ch (blockLog Q hn V)).gauge w := by
  have haV0 : 0 < Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    rw [e]; exact hP₀.2.2.2.1
  obtain ⟨e₁, he₁, H₁⟩ := minimalField_change_const G c.hG hGc hconn R₀ P₀ hP₀ C.seqDom Q hSL hSame hϱ hM hβ hn1 hn c.minimiser.a₀v_pos haV0
  obtain ⟨δ, hδ, hδ1, H⟩ := exists_minimal_orbit_blockLog G c.hG hGc hconn R₀ P₀ hP₀ C.seqDom Q hSL hSame hϱ hM hn1 hn ch (C.cellNum n) (lt_min hρ he₁)
  refine ⟨δ, hδ, hδ1, fun V hV => ?_⟩
  obtain ⟨h1, h2, hexp, h3⟩ := H V hV
  refine ⟨mem_ball_zero_iff.2 (h2.trans_le (min_le_left _ _)), fun U hU => ?_⟩
  have hU' : MinimalField (fullSeq C.seqDom n hn) c.hG Q.P.aV0 (blockData V (fullSeq C.seqDom n hn)) (U.toConfig.cast C.size_eq_N0) := by
    rw [hexp] at hU ⊢
    exact H₁ _ (fun c' => h1 _) (fun c' => (norm_le_pi_norm (blockLog Q hn V) _).trans (h2.le.trans (min_le_right _ _))) _ hU
  obtain ⟨w, hw, hUw⟩ := h3 _ hU'
  have hw' : ∀ x : Site C.size, w (x.cast C.size_eq_N0) ∈ G.carrier := fun x => hw _
  have e : U.toConfig = (torusMinimiser ch (blockLog Q hn V)).gauge fun x => w (x.cast C.size_eq_N0) := config_eq_gauge_of_cast C.size_eq_N0 hUw
  exact ⟨isGField_of_gauge hw' U.isGField_toConfig e, _, hw', e⟩

/-- **The integrand of the trivial term at a field `V_n` near `1`** is `e^{K + 𝒜(W(B(V_n)))}` (Core,
proof of `lem:collected-terms`(iii)), for a term of weight `1` (`CoreTerm.weight`, as for the terms
of a density of the step, `IsStepDensity.weight_one`). -/
theorem exists_integrand_re_eq (h : t.label.NoLargeFields) (hϱ : ϱ.IsDensity c S) (hsec : ϱ.SecondOn c 𝔒) (ht : t.IsDensityTerm c ϱ.couplings S)
    (hw1 : t.weight = 1) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hM₂ : c.eMc ≤ C.eM₂)
        (hκ : 0 < c.κs) (hε : 0 < c.ε n)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L}
    (hP₀ : P₀.Good) {Q : PairSetting c.hG C.seqDom} (hSL : C.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱb : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM) (hβ : Q.βd ≤ Q.P.βb) (hn1 : 1 ≤ n) (ch : ZoneChart C.seqDom Q Set.univ n t.label.ord_le) {ρ : ℝ} (hρ : 0 < ρ)
    (hread : t.ReadsFamily c S 𝔒 (torusMinimiser ch) (Metric.ball 0 ρ)) :
    ∃ (δ K : ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ V ∈ GField.nearOne G (C.cellNum n) δ, blockLog Q t.label.ord_le V ∈ Metric.ball 0 ρ) ∧
      ∀ᵐ x ∂t.measure, t.toBlock x ∈ GField.nearOne G (C.cellNum n) δ →
        (t.integrand x).re = Real.exp ((t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le (t.toBlock x)))).re + K) := by
  obtain ⟨K, hKe⟩ := TermAction.eval_add_relicPart_of_noLargeFields (T := t.action) (D := ϱ.couplings) h ht.collection ht.cutoff (C.spacing 0) c.hG
  obtain ⟨δ₁, hδ₁, hδ₁1, H⟩ := exists_minimal_orbit (c := c) hGc hconn hP₀ hSL hSame hϱb hM hβ hn1 t.label.ord_le ch hρ
  have htest := HistoryTests.eventually_regionTest_eq_one (H := c.historyTests) (K := c.minimiser) hK rfl
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans c.L_mul_R₂_mul_M₁_le) hM₂ rfl rfl rfl hκ t.label.ord_le hε t.label.densityTestRegion
  obtain ⟨δ₂, hδ₂, hsub⟩ := GField.exists_nearOne_subset htest
  have hmono : ∀ {δ δ' : ℝ}, δ ≤ δ' → GField.nearOne G (C.cellNum n) δ ⊆ GField.nearOne G (C.cellNum n) δ' := fun h V hV μ x => (hV μ x).trans_le h
  refine ⟨min δ₁ δ₂, K.re, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁1, fun V hV => (H V (hmono (min_le_left _ _) hV)).1, ?_⟩
  filter_upwards [ht.ae_history] with x hx hV
  have hχ : t.testFunction c x = 1 := hsub (hmono (min_le_right _ _) hV)
  have hχ0 : t.testFunction c x ≠ 0 := by rw [hχ]; exact one_ne_zero
  have hxh := hx (by simp [hw1]) hχ0
  -- the background is a minimal configuration for `V_n`
  have hdata : t.data x n = t.toBlock x := funext fun μ => funext fun y => ht.data_eq_toBlock x (μ, y) (by
    have h1 := t.haarBonds_subset_innerBonds
    rw [DensityTerm.haarBonds_of_noLargeFields h] at h1
    exact h1 (mem_univ _))
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := by
    have h2 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := c.eMc_add_two_le; omega) _
    omega
  have hmin := h.minimalField_background c.hr hRM c.hG c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst
    (ht.background_isMinimal hn1 x hxh hχ0) (t.data x).background
  rw [hdata] at hmin
  obtain ⟨hball, horb⟩ := H _ (hmono (min_le_left _ _) hV)
  obtain ⟨hWG, w, hw, hUw⟩ := horb _ hmin
  -- the exponent
  have hexp : t.exponent c ϱ.couplings x = t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le (t.toBlock x))) + K := by
    rw [exponent, hKe, ← hread.trivialAction_gauge hball hWG hw hϱ hsec ht, ← hUw]
    rfl
  have him : (t.exponent c ϱ.couplings x).im = 0 := by
    have hb := ht.backgroundIn x hxh hχ0
    have ha : ((C.spacing 0 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [exponent, Complex.add_im, TermAction.im_eval_eq_zero hϱ.real ht.real ha (t.isGField_backgroundConfig x) (ht.fluct_mem x hxh)
        (ht.boundaryField_mem x hxh) hb,
      TermAction.im_relicPart_eq_zero ht.real ha (t.isGField_backgroundConfig x) (ht.fluct_mem x hxh) (ht.boundaryField_mem x hxh) hb.relic, add_zero]
  rw [ht.integrand_eq_of_mem hxh, coreIntegrand, hw1, Pi.one_apply, NNReal.coe_one, one_mul, hχ,
      Complex.ofReal_one, one_mul, Complex.exp_re, him, Real.cos_zero, mul_one,
      hexp, Complex.add_re]

/-- **The action of the trivial term is invariant under the symmetries of the lattice under which its measure is invariant** (Core, proof of
`lem:collected-terms`(iii)): for the minimal configurations for `V` and for `gV`, `V` near `1`. -/
theorem trivialAction_pullback (h : t.label.NoLargeFields) (hϱ : ϱ.IsDensity c S) (hsec : ϱ.SecondOn c 𝔒) (ht : t.IsDensityTerm c ϱ.couplings S)
    (hw1 : t.weight = 1) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hM₂ : c.eMc ≤ C.eM₂)
        (hκ : 0 < c.κs) (hε : 0 < c.ε n)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L}
    (hP₀ : P₀.Good) {Q : PairSetting c.hG C.seqDom} (hSL : C.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱb : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM) (hβ : Q.βd ≤ Q.P.βb) (hn1 : 1 ≤ n) (ch : ZoneChart C.seqDom Q Set.univ n t.label.ord_le) {ρ : ℝ} (hρ : 0 < ρ)
    (hread : t.ReadsFamily c S 𝔒 (torusMinimiser ch) (Metric.ball 0 ρ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : LatticeSymm (C.cellNum n), t.toMeasure.map g.pullback = t.toMeasure → ∀ V ∈ GField.nearOne G (C.cellNum n) δ,
      (t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le (g.pullback V)))).re =
        (t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le V))).re := by
  obtain ⟨δ, K, hδ, hδ1, hball, hp⟩ := exists_integrand_re_eq h hϱ hsec ht hw1 hK hM₂ hκ hε hGc
      hconn hP₀ hSL hSame hϱb hM hβ hn1 ch hρ hread
  refine ⟨δ, hδ, fun g hinv V hV => ?_⟩
  have hc : ContinuousOn (fun V => t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le V))) (GField.nearOne G (C.cellNum n) δ) :=
    (hread.continuousOn_trivialAction Metric.isOpen_ball hϱ hsec ht).comp (continuousOn_blockLog hδ hδ1) hball
  have h1 := DensityTerm.density_pullback_of_noLargeFields (t := t.toDensityTerm) h ht.componentForm.some g hinv
    (p := fun V => Real.exp ((t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le V))).re + K))
    (fun _ _ => (Real.exp_pos _).le) (Real.continuous_exp.comp_continuousOn ((Complex.continuous_re.comp_continuousOn hc).add continuousOn_const)) hp V hV
  exact add_right_cancel (Real.exp_injective h1)

end CoreTerm

/-- **The symmetries of `T^{(n)}` map the minimal configurations for `V` to the minimal configurations for `gV`** (`isMinimal_restrict_univ_pullback_torus`,
for the sequence `Ω_1 = ⋯ = Ω_n = 𝕋`). -/
theorem minimalField_pullback {r : ℝ} (hr : G.IsLogRadius r) (hn : n ≤ C.k) (hRM : 2 * C.L ≤ 27 * C.L ^ C.eM) (hG : G.LieInput) {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r C.L) (g : LatticeSymm (C.cellNum n)) {V : GField G (C.cellNum n)} {U : GField G C.size}
    (hU : MinimalField (fullSeq C.seqDom n hn) hG a (blockData V (fullSeq C.seqDom n hn)) (U.toConfig.cast C.size_eq_N0)) :
    MinimalField (fullSeq C.seqDom n hn) hG a (blockData (g.pullback V) (fullSeq C.seqDom n hn))
      ((((C.cells n hn).liftSymm g).pullback U).toConfig.cast C.size_eq_N0) := by
  have h1 : ∀ V : GField G (C.cellNum n), (Function.update (1 : Data G C.toScales) n V) n = V := fun V => Function.update_self _ _ _
  have h2 := fun (V : GField G (C.cellNum n)) (U : GField G C.size) => isMinimal_torus_iff hr (R := 27)
    (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 n hn) hn (fun _ => rfl) hRM hG ha hc (Function.update 1 n V) U
  simp only [h1] at h2
  exact (h2 _ _).1 (DomainSeq.isMinimal_restrict_univ_pullback_torus hr g (by rw [h1, h1]) ((h2 _ _).2 hU))

/-- **The isometry preserves the grid `𝗋_j`** of the regions of the scale `j`. -/
def IsGridIsometry {j : ℕ} (hj : j ≤ C.k) (r : TorusIsometry C.seqDom j) : Prop :=
  TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj ∈ C.gridIsometries hj

/-- The lift of the cell symmetry of an isometry does not depend on the scale. -/
theorem liftSymm_cellSymm_earlier {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k) (r : TorusIsometry C.seqDom j) :
    (C.cells i (hij.trans hj)).liftSymm (TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) (r.earlier hij) (hij.trans hj)) =
      (C.cells j hj).liftSymm (TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj) :=
  LatticeSymm.ext rfl rfl ((TorusIsometry.centre_cubeOf_t (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) (r.earlier hij) (hij.trans hj)).trans
    (TorusIsometry.centre_cubeOf_t (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj).symm)

/-- An isometry which preserves the grid of a scale preserves the grids of the earlier scales. -/
theorem IsGridIsometry.earlier {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k) {r : TorusIsometry C.seqDom j} (h : IsGridIsometry hj r) : IsGridIsometry (hij.trans hj) (r.earlier hij) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨CubeGrid.refineSymm (C.r i (hij.trans hj)) (C.r j hj) k,
    (CubeGrid.liftSymm_refineSymm k (C.r_side_dvd_r_of_le hij hj)).trans (hk.trans (liftSymm_cellSymm_earlier hij hj r).symm)⟩

/-- **The isometries of a later scale `j` preserve the grid `𝗋_i`** if the side of its cubes divides the spacing of `T^{(j)}`. -/
theorem isGridIsometry_earlier_of_dvd {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k) (hd : (C.r i (hij.trans hj)).side ∣ (C.cells j hj).side) (r : TorusIsometry C.seqDom j) :
    IsGridIsometry (hij.trans hj) (r.earlier hij) :=
  ⟨CubeGrid.refineSymm (C.r i (hij.trans hj)) (C.cells j hj) (TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj),
    (CubeGrid.liftSymm_refineSymm _ hd).trans (liftSymm_cellSymm_earlier hij hj r).symm⟩

omit [CompactSpace G.carrier] in
/-- **The image of a configuration with values in `G` under an isometry of the torus** which maps `T^{(n)}` onto itself is its pull-back along the lift of a
symmetry of `T^{(n)}`, which preserves the grid `𝗋_n` if the isometry does. -/
theorem exists_pullback_of_isometry (hn : n ≤ C.k) (r : TorusIsometry C.seqDom n) {U U' : Config N C.size} (hU : LatticeKappa.IsGField G U)
    (hU' : U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0)) :
    ∃ (g : LatticeSymm (C.cellNum n)) (F : GField G C.size), F.toConfig = U ∧ U' = (((C.cells n hn).liftSymm g).pullback F).toConfig ∧ (IsGridIsometry hn r → g ∈ C.gridIsometries hn) := by
  refine ⟨(TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hn)⁻¹, GField.ofConfig U hU, rfl, ?_, fun ⟨k, hk⟩ =>
    ⟨k⁻¹, (CubeGrid.liftSymm_inv _ _).trans ((congrArg (·⁻¹) hk).trans (CubeGrid.liftSymm_inv _ _).symm)⟩⟩
  have h2 := config_eq_of_cast C.size_eq_N0
    (hU'.trans (TorusIsometry.isometryConfig_cast (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hn U))
  rw [h2, GField.toConfig_pullback]
  exact congrArg (fun q : LatticeSymm C.size => AverageHolo.act q.bond U) (CubeGrid.liftSymm_inv _ _).symm

/-- **The action of the trivial term is invariant under the isometries of the torus at the minimal configurations for small data** (Core, proof of
`lem:collected-terms`(iii)), if the measure of the term is invariant under the symmetries of `T^{(n)}` which preserve the grid `𝗋_n`: for the isometries which preserve it. -/
theorem CoreTerm.exists_trivialAction_isometry {t : CoreTerm C G n} {c : DensityConstants C G} {S : DensitySpaces N C} {𝔒 : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)} {ϱ : Density C G n}
    (h : t.label.NoLargeFields) (hϱ : ϱ.IsDensity c S) (hsec : ϱ.SecondOn c 𝔒) (ht : t.IsDensityTerm c ϱ.couplings S)
    (hw1 : t.weight = 1) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hM₂ : c.eMc ≤ C.eM₂)
        (hκ : 0 < c.κs) (hε : 0 < c.ε n)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L}
    (hP₀ : P₀.Good) {Q : PairSetting c.hG C.seqDom} (hSL : C.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱb : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM) (hβ : Q.βd ≤ Q.P.βb) (hn1 : 1 ≤ n) (ch : ZoneChart C.seqDom Q Set.univ n t.label.ord_le) {ρ : ℝ} (hρ : 0 < ρ)
    (hread : t.ReadsFamily c S 𝔒 (torusMinimiser ch) (Metric.ball 0 ρ)) (hinv : t.IsSymmetric) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry C.seqDom n) (U U' : Config N C.size), IsGridIsometry t.label.ord_le r →
      IsSmallMinimal C.seqDom c.hG n t.label.ord_le c.a₀v ε (U.cast C.size_eq_N0) →
      U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) →
        (t.trivialAction c ϱ.couplings U').re = (t.trivialAction c ϱ.couplings U).re := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := CoreTerm.trivialAction_pullback h hϱ hsec ht hw1 hK hM₂ hκ hε hGc hconn
      hP₀ hSL hSame hϱb hM hβ hn1 ch hρ hread
  obtain ⟨δ₂, hδ₂, -, H₂⟩ := CoreTerm.exists_minimal_orbit (c := c) hGc hconn hP₀ hSL hSame hϱb hM hβ hn1 t.label.ord_le ch hρ
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := by
    have h2 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := c.eMc_add_two_le; omega) _
    omega
  -- the action at a minimal configuration for a field near `1`
  have hval : ∀ V ∈ GField.nearOne G (C.cellNum n) δ₂, ∀ U : GField G C.size,
      MinimalField (fullSeq C.seqDom n t.label.ord_le) c.hG c.a₀v (blockData V (fullSeq C.seqDom n t.label.ord_le)) (U.toConfig.cast C.size_eq_N0) →
        t.trivialAction c ϱ.couplings U.toConfig = t.trivialAction c ϱ.couplings (torusMinimiser ch (blockLog Q t.label.ord_le V)) := fun V hV U hU => by
    obtain ⟨hball, horb⟩ := H₂ V hV
    obtain ⟨hWG, w, hw, hUw⟩ := horb U hU
    rw [hUw]
    exact hread.trivialAction_gauge hball hWG hw hϱ hsec ht
  refine ⟨min 1 (min δ₁ δ₂ / 4), by positivity, fun r U U' hr ⟨B, hB, hBε, hU⟩ hU' => ?_⟩
  obtain ⟨V, hV, hVB⟩ := exists_blockData_eq (G := G) (m := C.cellNum n) Q t.label.ord_le
    ((DomainSeq.cellNum_eq_nn (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) t.label.ord_le).symm) (min_le_left _ _)
    (show 2 * min 1 (min δ₁ δ₂ / 4) < min δ₁ δ₂ by linarith only [min_le_right 1 (min δ₁ δ₂ / 4), hδ]) hB hBε
  have hV₁ : V ∈ GField.nearOne G (C.cellNum n) δ₁ := fun μ x => (hV μ x).trans_le (min_le_left _ _)
  have hV₂ : V ∈ GField.nearOne G (C.cellNum n) δ₂ := fun μ x => (hV μ x).trans_le (min_le_right _ _)
  rw [← hVB] at hU
  obtain ⟨g, U, rfl, hUr, hg⟩ := exists_pullback_of_isometry (G := G) t.label.ord_le r ((LatticeKappa.isGField_cast _).1 hU.1.1) hU'
  rw [hUr, hval V hV₂ U hU, hval (g.pullback V) (GField.pullback_mem_nearOne g hV₂) _
    (minimalField_pullback c.hr t.label.ord_le hRM c.hG c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst g hU)]
  exact H₁ g (hinv g (hg hr)) V hV₁

end CoreLean.WilsonLoop
