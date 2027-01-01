module

public import CoreLean.WilsonLoop.Core.BoxTorusExtension
public import CoreLean.WilsonLoop.Proof.CurvatureGauge
public import CoreLean.WilsonLoop.Proof.DilatedBackground
public import CoreLean.WilsonLoop.Proof.InsertionGaugeBox
public import CoreLean.WilsonLoop.Proof.ReductionGaugePath
import CoreLean.WilsonLoop.Proof.BackgroundAverages
import CoreLean.WilsonLoop.Proof.ComparisonGaugeConstants
import CoreLean.WilsonLoop.Proof.ComparisonGaugeDilation

/-!
# The slow gauge of a flat background on a box — [WL] `prop:one-carried`(ii), `lem:background-gauge`

The proof of [WL] `prop:one-carried`(ii) puts the background of the term without large fields, near
a carried group, in a gauge in which it varies slowly in the units of the later step.  This file
constructs the box about the group and the gauge on a box.

## Main statements

* `InsertionGroup.dependenceSet_subset_siteBox_of_isTouchConn`,
  `InsertionGroup.exists_ballBox`: the box about a group with a connected domain.
* `IsCritical.torus_reblock`: a field critical on the torus sequence is critical, for its averages,
  on the torus sequence of another block size.
* `exists_isSlowGauge_ballBox`: a critical field of small curvature has a slowly varying gauge on
  every box whose side is at most the unit of the last scale.
* `PreCouplingConstants.eventually_exists_isSlowGauge_backgroundField`: the same along the runs, for
  the backgrounds of the terms without large-field regions, with any bound fixed before the
  coupling.

## Implementation notes

* `lem:background-gauge` is applied on a cube of `2 R₂` cells of the grid of the width `M₁`, which
  contains the box; its side in the units of the last scale is a constant of the gauge group and
  `L`.
* The block size of the run need not be as large as `lem:background-gauge` asks.  On a term without
  large-field regions all the domains are the torus, so the block size is not seen by the
  background, and the larger one only has to fit in the torus.  It does for small couplings, as the
  torus contains a cube of the side `M R_k`.

## References

* [WL] `lem:background-gauge`, `prop:one-carried`, `eq:carried-sizes`, `def:dressed-loop`(ii).
* Core `thm:minimiser`, `thm:support`, `prop:comparison`(i).
-/

public section

open Finset Filter CoreLean.Blocks CoreLean.RetainedVariational CoreLean.Transports
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The box about a group -/

/-- The sites of the ball lie in the box, the converse of `mem_siteBox_of_mem_ballBox`. -/
theorem mem_ballBox_of_mem_siteBox {n : ℕ} [NeZero n] {c : Site n} {ρ : ℕ} (hρ : 2 * ρ + 1 < n)
    {y : Site n} (hy : y ∈ siteBox c ρ) : y ∈ (ballBox c ρ hρ).sites := by
  refine ⟨fun μ ↦ ((y μ - (ballBox c ρ hρ).corner μ).val : ℤ), fun μ ↦ ⟨Int.natCast_nonneg _,
    Int.ofNat_le.2 (val_sub_ballBox_corner_le hρ hy μ)⟩, ?_⟩
  funext μ
  simp only [LatticePaths.ofs, Pi.add_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

namespace InsertionGroup

variable {n : ℕ} [NeZero n] {κ : Type*} [DecidableEq κ] {g : CubeGrid n} {γ : κ → List (Bond n)}
  {W : InsertionGroup g γ}

/-- **The dependence set of a group with a connected domain lies in a ball** about each site of the
domain, of the radius `#X_W` sides plus the radius of the dependence set ([WL]
`lem:coarse-cubes`, `def:dressed-loop`(ii)). -/
theorem dependenceSet_subset_siteBox_of_isTouchConn (hW : Cubes.IsTouchConn W.domain) {x : Site n}
    (hx : g.cubeOf x ∈ W.domain) (ρ : ℕ) :
    W.dependenceSet ρ ⊆ siteBox x (#W.domain * g.side + ρ) := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_siteNbhd.1 hz
  have hyx := hW.dinf_le_card_mul_side (CubeGrid.mem_unionSites.1 hy) hx
  exact mem_siteBox.2 ((dinf_triangle z y x).trans (by omega))

/-- **The box about a group with a connected domain** ([WL] `prop:one-carried`(ii), the cube `Q_W`):
if `R = #X_W side + ρ`, with `ρ ≥ 1`, and `2 R + 1` is less than the period, a ball of the radius
`R` contains the `ρ`-neighbourhood of the domain with its bonds, and the bonds in the positive
directions at the initial sites of the intervals. -/
theorem exists_ballBox (hW : Cubes.IsTouchConn W.domain) {ρ R : ℕ} (hρ : 1 ≤ ρ)
    (hR : R = #W.domain * g.side + ρ) (hRn : 2 * R + 1 < n) :
    ∃ x : Site n, (∀ y ∈ W.dependenceSet ρ, y ∈ (ballBox x R hRn).sites) ∧
      (∀ e ∈ bondsIn (W.dependenceSet ρ), (ballBox x R hRn).IsBond ⟨e.2, e.1, true⟩) ∧
      ∀ I ∈ W.intervals, ∀ μ, (ballBox x R hRn).IsBond ⟨I.2.startSite (γ I.1), μ, true⟩ := by
  -- the initial site of an interval lies in the domain
  have hstart (I) (hI : I ∈ W.intervals) : g.cubeOf (I.2.startSite (γ I.1)) ∈ W.domain := by
    have h := W.bondCubes_subset_domain (W.places_subset_of_mem hI
      (CyclicArc.mem_places_mk.2 (I.2.pos_mem_positions (W.len_pos I hI))))
      (CubeGrid.cubeOf_site_mem_bondCubes _)
    rwa [CyclicArc.pos_zero] at h
  obtain ⟨I₀, hI₀⟩ := W.intervals_nonempty
  set x := I₀.2.startSite (γ I₀.1)
  have hsub : W.dependenceSet ρ ⊆ siteBox x R :=
    hR ▸ dependenceSet_subset_siteBox_of_isTouchConn hW (hstart I₀ hI₀) ρ
  -- a site of the ball about `x` of the radius `R - 1` has its positive bonds in the box
  have hbond {y : Site n} (hy : dinf y x + 1 ≤ R) (μ : Fin 4) :
      (ballBox x R hRn).IsBond ⟨y, μ, true⟩ := by
    refine isBond_ballBox hRn (mem_siteBox.2 (by omega)) (mem_siteBox.2 ?_)
    have h := dinf_self_add_unit y μ
    rw [dinf_comm] at h
    exact (dinf_triangle _ y x).trans (by omega)
  refine ⟨x, fun y hy ↦ ?_, fun e he ↦ ?_, fun I hI μ ↦ hbond ?_ μ⟩
  · exact mem_ballBox_of_mem_siteBox hRn (hsub hy)
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 he
    exact isBond_ballBox hRn (hsub h₁) (hsub h₂)
  · exact (Nat.add_le_add (hW.dinf_le_card_mul_side (hstart I hI) (hstart I₀ hI₀)) hρ).trans_eq
      hR.symm

end InsertionGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### Another block size -/

/-- **A field critical on the torus sequence is critical on that of another block size** and
separation, for its averages (Core `prop:comparison`(i)): all the domains are the torus. -/
theorem IsCritical.torus_reblock {S : Scales} {e e' R R' : ℕ} [NeZero R] [NeZero R']
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} {p : ℕ} {hp : p ≤ S.k} {r a : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {V : Data G S} {U : GField G S.size}
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e')
    (h : IsCritical hr (DomainSeq.torus S e he R p hp) univ hG a V
      (SupportField.restrict univ U)) :
    IsCritical hr (DomainSeq.torus S e' he' R' p hp) univ hG a (Data.averages hr U)
      (SupportField.restrict univ U) :=
  h.restrict_averages_of_Ω_subset (D := DomainSeq.torus S e he R p hp)
    (D' := DomainSeq.torus S e' he' R' p hp) (fun _ ↦ Subset.rfl) hRM hRM' DomainSeq.hasCollar_univ
    DomainSeq.hasCollar_univ Subset.rfl

/-! ### The gauge on a box -/

variable [ConnectedSpace G.carrier]

/-- **A critical field of small curvature has a slowly varying gauge on a box** ([WL]
`lem:background-gauge`).  Let `U` be critical on the torus sequence of the scales `T`, whose last
scale `n ≥ 1` has the unit spacing.  Let `2 D ≤ L^n`, and let the plaquettes of the ball of the
radius `16 L^e L^n` about `y` be at most `E ξ²`, `ξ = L^{-n}`.  If `2 E ≤ a₁`, on the box with the
centre `y` and the side `2 D` there is a gauge in which `U = e^{iζ}`, with `‖ζ‖ ≤ b ξ` and
differences at most `b ξ²`, for `b = 2 R₂ L^m B₃ E`.  The numbers `m`, `R₂`, `a₀`, `a₁`, `B₃` are
those of Core `thm:minimiser` on a support.  The size `d` of the lattice of `U` is only
propositionally that of `T`.

As in [WL], the curvature is bounded near the box alone: the ball contains the enlarged cube `□⁺` to
which `exists_gauge_background_norm_le` is applied. -/
theorem exists_isSlowGauge_ballBox {T : Scales} {e R m R₂ d : ℕ} [NeZero R] [NeZero d]
    {he : e ≤ T.mT} (hd : d = T.size) {V : Data G T} {U : GField G d} {r a₀ a₁ B₃ E : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : RetainedSupportOrbitAtCutoffs hG T.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r T.L) (ha₁ : a₁ ≤ a₀) (hB : 0 ≤ B₃) (hL : 11 ≤ T.L)
    (hk : 1 ≤ T.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : T.L * R₂ * T.L ^ m ≤ T.L ^ e)
    (hcrit : IsCritical hr (DomainSeq.torus T e he R T.k le_rfl) univ hG a₀ V
      (SupportField.restrict univ (U.cast hd)))
    (hE : 0 ≤ E) (hEa : 2 * E ≤ a₁) (y : Site d)
    (hU : ∀ x μ ν, plaqCorners x μ ν ⊆ siteBox y (16 * (T.L ^ e * T.L ^ T.k)) →
      (plaqDev U (x, μ, ν) : ℝ) ≤ E * T.spacing 0 ^ 2)
    {D : ℕ} (hD : 2 * D ≤ T.L ^ T.k) (hDd : 2 * D + 1 < d) :
    ∃ (v : GaugeTransform G.carrier d) (ζ : Form1 N d),
      (ballBox y D hDd).IsSlowGauge G (v • U).toConfig ζ
        (2 * R₂ * T.L ^ m * B₃ * E * T.spacing 0)
        (2 * R₂ * T.L ^ m * B₃ * E * T.spacing 0 ^ 2) := by
  subst hd
  have hLpos := T.L_pos
  have hwpos : 0 < T.L ^ m * T.L ^ T.k := by positivity
  have hRm : R₂ * T.L ^ m < T.L ^ T.mT := by
    have h₁ : 0 < R₂ * T.L ^ m := by positivity
    have h₂ := hRM.trans (Nat.pow_le_pow_right hLpos he)
    rw [mul_assoc] at h₂
    nlinarith
  have hme : m ≤ T.mT := (Nat.pow_le_pow_iff_right (by omega : 1 < T.L)).1
    ((Nat.le_mul_of_pos_left _ hR₂).trans hRm.le)
  have hsize : T.size = 2 * (T.L ^ T.mT * T.L ^ T.k) := by rw [Scales.size, pow_add]
  -- the cube of `2 R₂` cells of the grid of the width `M₁`
  have hwD : 2 * D + T.L ^ m * T.L ^ T.k ≤ 2 * R₂ * (T.L ^ m * T.L ^ T.k) := by
    have h₁ : T.L ^ T.k ≤ T.L ^ m * T.L ^ T.k := Nat.le_mul_of_pos_left _ (by positivity)
    have h₂ := Nat.mul_le_mul_right (T.L ^ m * T.L ^ T.k) (by omega : 2 ≤ 2 * R₂)
    omega
  obtain ⟨B, x₀, hcorner, hcells, hin, hout⟩ := exists_aligned_box_between y hwpos
    (hsize ▸ ((Nat.mul_dvd_mul_right (pow_dvd_pow _ hme) _).mul_left 2)) (by omega) hwD
  -- the enlarged cube lies in the ball in which the curvature is bounded
  have hball : siteNbhd (Cubes.box x₀ fun _ ↦ 2 * R₂ * (T.L ^ m * T.L ^ T.k))
      (15 * (T.L ^ e * T.L ^ T.k)) ⊆ siteBox y (16 * (T.L ^ e * T.L ^ T.k)) := by
    have h₁ : 2 * R₂ * T.L ^ m ≤ T.L ^ e :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))).trans hRM
    have h₂ := Nat.mul_le_mul_right (T.L ^ T.k) h₁
    rw [mul_assoc (2 * R₂)] at h₂
    exact (siteNbhd_mono hout le_rfl).trans (siteNbhd_siteBox_subset (by omega))
  obtain ⟨v, A, hA, hbonds, hgrad⟩ := exists_gauge_background_norm_le
    (s := 2 * R₂ * T.L ^ m) (E := E) hK hc ha₁ hB hL hk hm hR₂ hRM DomainSeq.hasCollar_univ hcrit
    (q := 2 * R₂ * (T.L ^ m * T.L ^ T.k))
    (by rw [hsize]; have := pow_pos hLpos T.k; nlinarith) hcorner
    (fun i ↦ (hcells i).trans (hcells 0).symm) (by rw [hcells 0])
    (by rw [hcells 0]; push_cast; ring)
    (by push_cast; exact le_rfl)
    ((subset_univ _).trans_eq (DomainSeq.torus_Ω_of_le le_rfl).symm) hE
    (by
      have h := mul_le_mul_of_nonneg_left hEa (by positivity : (0 : ℝ) ≤ R₂ * T.L ^ m)
      push_cast
      linarith only [h])
    fun x μ ν hx ↦ hU x μ ν (hx.trans hball)
  have hξ := T.spacing_pos 0
  have hnorm (z : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) (hX : ‖X‖ ≤ z) :
      ‖(T.spacing 0 : ℂ) • X‖ ≤ z * T.spacing 0 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hX hξ.le
  -- a bond of the box is a bond of the cube
  have hmem {μ x} (hb : (ballBox y D hDd).IsBond ⟨x, μ, true⟩) :
      (μ, x) ∈ bondsIn (Cubes.box x₀ fun _ ↦ 2 * R₂ * (T.L ^ m * T.L ^ T.k)) :=
    mem_bondsIn.2 ⟨hin (mem_siteBox_of_mem_ballBox hDd hb.site_mem),
      hin (mem_siteBox_of_mem_ballBox hDd hb.plus_mem)⟩
  refine ⟨v, fun μ x ↦ (T.spacing 0 : ℂ) • A μ x, fun μ x hb ↦ (hbonds _ (hmem hb)).1,
    fun μ x _ ↦ smul_mem_lie_of_forall hA _ μ x, fun μ x hb ↦ hnorm _ _ (hbonds _ (hmem hb)).2.1,
    fun ν μ x hb _ _ ↦ ?_⟩
  have h := hgrad x (mem_bondsIn.1 (hmem hb)).1 (ν, μ)
  have hdiff : A μ (x + unit T.size ν) - A μ x =
      (T.spacing 0 : ℂ) • gradU (T.spacing 0 : ℂ) 1 A (ν, μ) x := by
    have hne : (T.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
    simp [gradU, Dfw, Ad, smul_smul, hne]
  rw [← smul_sub, hdiff, sq, ← mul_assoc]
  exact hnorm _ _ (hnorm _ _ h)

/-! ### Along the runs -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ}

/-- **The torus is large for small couplings**: a block exponent `e` fixed before the coupling is at
most `m_𝕋` on every torus which admits the step `k` ([WL] `sec:flow-coefficients`), as the cube
sizes `R_k` are large. -/
theorem eventually_le_mT (C : PreCouplingConstants L) (e : ℕ) :
    C.EventuallyForallTubeSettings fun _ S ↦ S.Admits → e ≤ S.cubeSystem.mT := by
  refine ((eventually_le_R ((L : ℝ) ^ e)).atConstants C).mono fun γ hγ S h hS ↦ ?_
  have hR : L ^ e ≤ S.cubeSystem.R S.k := by exact_mod_cast h S.k
  have hL : 1 < L := S.cubeSystem.one_lt_L
  have h₁ : L ^ e ≤ L ^ S.cubeSystem.eR S.k := hR
  have h₂ := S.admits_iff.1 hS
  have h₃ := (Nat.pow_le_pow_iff_right hL).1 h₁
  change e ≤ S.mT
  change _ + S.cubeSystem.eR S.k + 4 ≤ S.mT at h₂
  omega

end ParameterConstants.TubeSetting

/-- **The slow gauge of the flat backgrounds of the runs** ([WL] `prop:one-carried`(ii), "the
gauge"; `lem:background-gauge`, Core `thm:minimiser`): for `b > 0` fixed before the coupling and
all small couplings, on every chain run of the construction, at every field of the support of a
term of an order `n ≥ 1` without large-field regions, the background has, on every box of the side
`2 D ≤ L^n`, a gauge in which it is `e^{iζ}` with `‖ζ‖ ≤ b L^{-n}` and differences at most
`b L^{-2n}`.  The block size of the run is not compared with that of `lem:background-gauge`. -/
theorem PreCouplingConstants.eventually_exists_isSlowGauge_backgroundField {L : ℕ}
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields → ∀ (y : Site Z.scales.size) (D : ℕ), 2 * D ≤ L ^ z.n →
        ∀ hD : 2 * D + 1 < Z.scales.size,
        ∃ (v : GaugeTransform G.carrier Z.scales.size) (ζ : Form1 N Z.scales.size),
          (ballBox y D hD).IsSlowGauge G (v • z.term.backgroundField z.y).toConfig ζ
            (b * (Z.scales.spacing 0 / Z.scales.spacing z.n))
            (b * (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2) := by
  have hL := P.fortyNine_le_L
  obtain ⟨m, R₂, e₀, a₀, a₁, B₃, hm, hR₂, ha₁, -, hB₃, -, ha₁₀, ha₀, hK, hblock⟩ :=
    exists_comparisonGaugeConstants G.lieInput_of_compactSpace P.isLogRadius one_pos L P.odd_L hL
  have hRM := (hblock e₀ le_rfl).1
  have hR₂₀ : 1 ≤ R₂ := by omega
  have he₀ : 1 ≤ e₀ := by
    by_contra h
    rw [Nat.lt_one_iff.1 (not_le.1 h), pow_zero] at hRM
    have : 1 ≤ L ^ m := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hL hR₂₀) this]
  -- the curvature `E = (5/2) B₃' ε_n` is small for the gauge and for `b`
  have hsmall := (ParameterConstants.TubeSetting.eventually_couplingThreshold_ref C.A₀ C.p₀
    ((eventually_const_mul_le_nhds_zero (2 * (5 / 2 * P.K.B₃)) ha₁).and
      (eventually_const_mul_le_nhds_zero (2 * R₂ * L ^ m * B₃ * (5 / 2 * P.K.B₃)) hb))).atConstants
        C
  filter_upwards [C.eventually_exists_isCritical_torus_dilation P eMc O Hc (ha₁.trans_le ha₁₀),
    ParameterConstants.TubeSetting.eventually_le_mT C e₀, hsmall] with
    g hcrit hmT hsmall hg Z z hZ y D hDn hD
  obtain ⟨T, δ, he, hTn, hcrit⟩ := hcrit hg Z z hZ
  obtain ⟨hs₁, hs₂⟩ := hsmall hg Z.setting z.n
  have hε : (Z.runData.c.ε z.n).toReal = couplingThreshold C.A₀ C.p₀ (Z.setting.ref z.n) :=
    Z.isRunData.toReal_ε z.n
  rw [← hε] at hs₁ hs₂
  have hTL : T.L = L := δ.L_eq
  have hr : Z.runData.c.r = P.r := Z.hasPreCouplingNumbers.r_eq
  have heT : e₀ ≤ T.mT := by
    have h₁ := hmT hg Z.setting Z.admits
    have h₂ := δ.mT_add_k
    have h₃ : z.n ≤ Z.setting.cubeSystem.k := z.term.label.ord_le
    omega
  have hη : T.spacing 0 = Z.scales.spacing 0 / Z.scales.spacing z.n := by
    rw [δ.spacing_eq_spacing_mul 0, hTn, mul_div_cancel_left₀ _ (Z.scales.spacing_pos _).ne']
  set E := 5 / 2 * P.K.B₃ * (Z.runData.c.ε z.n).toReal
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) P.K.B₃_nonneg) ENNReal.toReal_nonneg
  have hLe {R e : ℕ} (hR : 2 ≤ R) (he : 1 ≤ e) : 2 * T.L ≤ R * T.L ^ e :=
    Nat.mul_le_mul hR (Nat.le_self_pow (by omega) _)
  have heM : 1 ≤ Z.setting.cubeSystem.eM := by
    have h : Z.setting.cubeSystem.eM = C.m := rfl
    have := C.eM₂_add_two_le
    omega
  have hcrit' := hcrit.torus_reblock (e' := e₀) (he' := heT) (R' := 27) (hLe (by norm_num) heM)
    (hLe (by norm_num) he₀)
  obtain ⟨v, ζ, h⟩ := exists_isSlowGauge_ballBox δ.size_eq (by rw [hTL]; exact hK)
    (by rw [hTL, hr]; exact ha₀) ha₁₀ (zero_le_one.trans hB₃) (by omega)
    (hTn ▸ z.one_le) hm hR₂₀ (by rw [hTL]; exact hRM) hcrit' hE
    ((mul_assoc _ _ _).symm.trans_le hs₁)
    y (fun x μ ν _ ↦ (z.plaqDev_backgroundField_le_five_halves hZ (x, μ, ν)).trans_eq (by rw [hη]))
    (by rw [hTL, hTn]; exact hDn) hD
  rw [hTL, hη] at h
  have hb' : 2 * R₂ * L ^ m * B₃ * E ≤ b :=
    (mul_assoc _ _ _).symm.trans_le hs₂
  have hη₀ := Z.scales.spacing_zero_div_nonneg z.n
  exact ⟨v, ζ, h.mono (mul_le_mul_of_nonneg_right hb' hη₀)
    (mul_le_mul_of_nonneg_right hb' (by positivity))⟩

end CoreLean.WilsonLoop
