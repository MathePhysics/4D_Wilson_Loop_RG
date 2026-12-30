module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter
public import CoreLean.WilsonLoop.Core.SecondOrder
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.SpacingsWeightedDistance
public import CoreLean.WilsonLoop.Core.WeightedActionCongr
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
public import CoreLean.WilsonLoop.Proof.CellEnergy

/-!
# The near sum of a cell at a smooth pair — Core `lem:cell-smooth`

## Main definitions

* `CubeGrid.cellBox` and `CubeGrid.cellDomains` give the cube and the domains at a cutoff
  independent of a label. At the cutoff `Label.cellReach` the cube is `Label.lowerCellCube`.
* `RegularFamily.nearCellSum` is Δ_* of `eq:cell-smooth`.

## Main statements

* `exists_norm_nearCellSum_le` states Core `lem:cell-smooth` for the families of
  `exists_norm_cellEnergy_le`. The proof reduces it to the comparison with real affine
  energies and per-domain errors in "The quadratic part". This comparison is open.
* `exists_mem_pairSpace_of_isSmoothPairRep` proves membership on the box.
* `RegularFamily.IsRegular.norm_sub_quadratic_le` bounds the Taylor remainder on a line
  in equivariant coordinates. The coordinates must map the line into the term's domain.
* `norm_sum_cellDomains_le` and `norm_cellEnergy_le_of_refLength` give the final sums
  and the absorption of the exponential errors.

## Implementation notes

The Core gives the second entry only on interior bonds. `PairOn.interiorPart` fills the
other entries with zero before restriction. The counterterm uses the original configuration.
All lengths of boxes and the reference length are measured in units of the fine spacing.

## References

Core `sec:regular-values`, `def:smooth-pair`, `lem:cell-smooth`, `eq:cell-smooth`,
`lem:cell-energy`, `def:regular-terms`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N n : ℕ} [NeZero n]

namespace CubeGrid

/-- The cube about the centre of a cell with half side `(D + 2) M a_j`
(Core `lem:cell-smooth`, "The near domains"). -/
def cellBox (π : CubeGrid n) (b : π.Idx) (D : ℕ) : Finset (Site n) :=
  siteBox (π.centre b) ((D + 2) * π.side)

/-- Domains through a cell up to linear size `D` (Core `eq:cell-smooth`).
Every base point in the cell gives the same domains. -/
def cellDomains (π : CubeGrid n) (b : π.Idx) (D : ℕ) : Finset (Finset π.Idx) :=
  (Cubes.domains π.num).filter fun X ↦ b ∈ X ∧ π.linSize X ≤ D

variable {π : CubeGrid n} {b : π.Idx} {D : ℕ} {X : Finset π.Idx}

theorem mem_cellDomains {x : Site n} (hx : x ∈ π.sites b) :
    X ∈ π.cellDomains b D ↔ Cubes.IsConn X ∧ x ∈ π.unionSites X ∧ π.linSize X ≤ D := by
  rw [cellDomains, mem_filter, Cubes.mem_domains, mem_unionSites, mem_sites.1 hx]

/-- The near domains lie in the cube `Q_*` (Core `lem:cell-smooth`). -/
theorem unionSites_subset_cellBox (hX : X ∈ π.cellDomains b D) :
    π.unionSites X ⊆ π.cellBox b D := by
  obtain ⟨hc, hb, hd⟩ := mem_filter.1 hX
  exact unionSites_subset_siteBox_centre (Cubes.mem_domains.1 hc) hd hb

open Blocks in
/-- The plaquettes of the base-point weight lie in `Q_*`, so the configuration of the
gauged pair gives exactly the original action (Core `lem:cell-smooth`, "The near domains"). -/
theorem weightedAction_cellBox_gauge {c : CubeGrid n} (hs : c.side ≤ π.side)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.sites b)) (q : PairOn N (π.cellBox b D))
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    weightedAction (c.hat z) (q.gauge u).toConfig = weightedAction (c.hat z) q.toConfig := by
  refine Eq.trans (weightedAction_congr_of_bondsIn (q.eqOnBondsIn_toConfig_gauge u) ?_)
    (weightedAction_gauge _ _ _)
  intro x hx μ ν hμν y hy
  have h₀ := dinf_le_one_of_mem_plaqCorners hμν.ne hy (mem_plaqCorners_self x μ ν)
  have h₁ := dinf_lt_of_hat_ne_zero hx
  have h₂ := mem_siteBox.1 (sites_subset_siteBox b (mem_pointsIn.1 hz))
  have h₃ := dinf_triangle y x (c.centre z)
  have h₄ := dinf_triangle y (c.centre z) (π.centre b)
  refine mem_siteBox.2 (le_trans ?_ (Nat.mul_le_mul_right π.side
    (show 2 ≤ D + 2 by omega)))
  omega

end CubeGrid

/-- **The near sum Δ_* of a cell** (Core `eq:cell-smooth`). The regular terms are read in
the gauge `u` of the smooth pair, the action in the given gauge. -/
def RegularFamily.nearCellSum {π c : CubeGrid n} (E : RegularFamily N π c) (β : ℝ)
    (b : π.Idx) (D : ℕ) (q : PairOn N (π.cellBox b D)) {G : GaugeGroup N}
    (u : Site n → G.carrier) : ℂ :=
  ∑ z ∈ c.pointsIn (π.sites b),
    ((∑ X ∈ (π.cellDomains b D).attach,
      (E X.val ((q.gauge fun x ↦ u x).interiorPart.restrict
        (CubeGrid.unionSites_subset_cellBox X.property)) z - E X.val .trivial z)) -
      (β : ℂ) * weightedAction (c.hat z) q.toConfig)

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
@[simp]
theorem RegularFamily.nearCellSum_trivial {π c : CubeGrid n} (E : RegularFamily N π c)
    (β : ℝ) (b : π.Idx) (D : ℕ) :
    E.nearCellSum β b D .trivial (1 : Site n → G.carrier) = 0 := by
  have e : (fun x : Site n ↦ ((1 : Site n → G.carrier) x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 := rfl
  unfold nearCellSum
  rw [e, PairOn.gauge_one]
  simp [weightedAction, plaquetteAction]

/-- Agreement of the readings in Core `lem:cell-smooth`, "The near domains".
First change the boundary entries by interior locality, then use gauge invariance. -/
theorem RegularFamily.IsRegular.interiorPart_gauge_eq {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {P : PairSpaceParams N C G}
    {α₀ α₁ E₀ κ : ℝ}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {Q : Finset (Site C.size)} (hQ : (C.pi j hj).unionSites X ⊆ Q)
    {q : PairOn N Q} {u : Site C.size → G.carrier}
    (hu : (q.gauge fun x ↦ u x).interiorPart.restrict hQ ∈
      pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    (hq : q.restrict hQ ∈ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    (z : (C.cells j hj).Idx) (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X)) :
    E X ((q.gauge fun x ↦ u x).interiorPart.restrict hQ) z = E X (q.restrict hQ) z := by
  have hmem : ∀ r ∈ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀,
      PairOn.MemComplexified G r := by
    rintro r ⟨_, _, hr, _⟩ b
    exact ⟨hr.U_mem_complexified P.setting.hG b, hr.J_mem b⟩
  have hloc := hE.interiorLocalOn P.setting.hG
    (fun _ _ ↦ pairSpace_interiorSaturated _ _ _ _ _ _) hX hz
  rw [← hE.gauge_invariant X hX z hz _ hq (fun x ↦ u x) (fun x ↦ (u x).2)]
  exact (hloc _ hu (hmem _ hu) _ ((hmem _ hq).gauge P.setting.hG
    fun x ↦ G.carrier_le_complexified (u x).2)
    ((PairOn.eqOnInterior_interiorPart _).restrict hQ).symm).symm

open GaugeGroup Metric in
omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- Core `lem:cell-smooth`, "The third order", in any equivariant coordinates `φ` of a
regular term through the trivial pair. The coordinate neighbourhood need only contain
the disc on the chosen line. The constant gauge transformations kill the linear term. -/
theorem RegularFamily.IsRegular.norm_sub_quadratic_le {π c : CubeGrid n}
    {E : RegularFamily N π c} {D : PairSets N π} {E₀ κ : ℝ} (hE : E.IsRegular G D E₀ κ)
    (hsimple : G.IsSimple) {hG : G.LieInput}
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))
    {ι : Type*} [Finite ι] {U : Set (ι → G.lieCSubmodule hG)} (hU : U ∈ 𝓝 0)
    (φ : (ι → G.lieCSubmodule hG) → PairOn N (π.unionSites X)) (h₀ : φ 0 = .trivial)
    (hφ : DifferentiableOn ℂ (PairOn.toAmbient ∘ φ) U)
    (hmem : ∀ v ∈ U, φ v ∈ D X ∧ (φ v).MemComplexified G)
    (hact : ∀ (w : G.carrier) v, φ (realField hG ι (adField hG ι w v)) =
      (φ (realField hG ι v)).gauge fun _ ↦ w)
    {V : ι → G.lieCSubmodule hG} {r : ℝ} (hr : 2 ≤ r)
    (hline : ∀ s ∈ ball (0 : ℂ) r, s • V ∈ U) :
    ‖E X (φ V) z - E X .trivial z - (2 : ℂ)⁻¹ •
      fderiv ℂ (fderiv ℂ (fun s : ℂ ↦ E X (φ (s • V)) z)) 0 1 1‖ ≤
      2 * (E₀ * Real.exp (-κ * π.linSize X)) * (1 / r) ^ 3 := by
  let _ := Fintype.ofFinite ι
  let f := fun v ↦ E X (φ v) z
  have hf : DifferentiableOn ℂ f U :=
    (hE.holomorphicNear _ hX _ hz).holomorphicOn.differentiableOn_comp hφ (fun v hv ↦ hmem v hv)
  have hdf := hf.differentiableAt hU
  have hzero : fderiv ℂ f 0 = 0 := by
    refine fderiv_eq_zero_of_adInvariant hsimple hdf fun w ↦ ?_
    have ht : Tendsto (realField hG ι) (𝓝 0) (𝓝 0) := by
      simpa using (realField hG ι).continuous.tendsto 0
    filter_upwards [ht hU] with v hv
    dsimp only [f]
    rw [hact]
    exact hE.gauge_invariant _ hX _ hz _ (hmem _ hv).1 _ fun _ ↦ w.2
  let l := fun s : ℂ ↦ s • V
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have hd : fderiv ℂ (f ∘ l) 0 = 0 := by
    have he : l 0 = 0 := zero_smul _ _
    rw [fderiv_comp _ (he.symm ▸ hdf : DifferentiableAt ℂ f (l 0)) (hl 0), he, hzero]
    rfl
  have ha := (hf.comp hl.differentiableOn hline).analyticOnNhd isOpen_ball
  have hb : ∀ s ∈ ball (0 : ℂ) r, ‖(f ∘ l) s‖ ≤ E₀ * Real.exp (-κ * π.linSize X) :=
    fun s hs ↦ hE.norm_le _ hX _ hz _ (hmem _ (hline s hs)).1
  have h := ha.norm_taylor_remainder_two_le_of_ball (by linarith) hb
    (v := 1) (by rw [norm_one]; linarith)
  rw [hd, _root_.zero_apply, sub_zero] at h
  simpa only [zero_add, Function.comp_def, l, f, one_smul, zero_smul, h₀, norm_one] using h

/-- The sum over domains and points in Core `lem:cell-smooth`, "The quadratic part".
The set of domains can be any part of the domains through the cell, including a tail.
`A` is the common factor in the per-term error before summation. -/
theorem norm_sum_cellDomains_le {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
    {κ A : ℝ} (hκ : kappaC + 4 ≤ κ) (hA : 0 ≤ A) (b : (C.pi j hj).Idx)
    {s : Finset (Finset (C.pi j hj).Idx)}
    (hs : ∀ X ∈ s, Cubes.IsConn X ∧ b ∈ X)
    (R : (C.cells j hj).Idx → Finset (C.pi j hj).Idx → ℂ)
    (hR : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), ∀ X ∈ s,
      ‖R z X‖ ≤ A * Real.exp (-κ * (C.pi j hj).linSize X) * ((C.pi j hj).linSize X + 2) ^ 4) :
    ‖∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b), ∑ X ∈ s, R z X‖ ≤
      (C.M : ℝ) ^ 4 * (16 * A * PolymerGrid.D7) := by
  let π := C.pi j hj
  have hcard : #((C.cells j hj).pointsIn (π.sites b)) = C.M ^ 4 := by
    rw [← CubeGrid.unionSites_singleton, CubeGrid.card_pointsIn_unionSites
      (CubeSystem.cells_side_dvd_pi hj), card_singleton, one_mul]
    rw [CubeSystem.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]
  have hsum : ∑ X ∈ s, Real.exp (-((κ - 4) * π.linSize X)) ≤ PolymerGrid.D7 := by
    refine le_trans ?_ (π.sum_exp_neg_linSize_le_D7 (κ := κ - 4) (by linarith) b)
    exact sum_le_sum_of_subset_of_nonneg (fun X hx ↦ mem_filter.2
      ⟨Cubes.mem_domains.2 (hs X hx).1, (hs X hx).2⟩) fun _ _ _ ↦ (Real.exp_pos _).le
  have hpoint : ∀ z ∈ (C.cells j hj).pointsIn (π.sites b),
      ‖∑ X ∈ s, R z X‖ ≤ 16 * A * PolymerGrid.D7 := by
    intro z hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 16 * A))
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun X hX ↦ (hR z hz X hX).trans ?_
    set d := π.linSize X
    have hd := π.linSize_nonneg X
    have he : d + 2 ≤ 2 * Real.exp d := by linarith [Real.add_one_le_exp d]
    calc
      _ ≤ A * Real.exp (-κ * d) * (2 * Real.exp d) ^ 4 := by gcongr
      _ = 16 * A * Real.exp (-((κ - 4) * d)) := by
        rw [mul_pow, ← Real.exp_nat_mul, show -((κ - 4) * d) = -κ * d + (4 : ℕ) * d by
          push_cast; ring, Real.exp_add]
        ring
  refine (norm_sum_le_of_le _ hpoint).trans_eq ?_
  rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]

/-- The two exponential errors of Core `lem:cell-energy` gain a factor `h^β'`
at the reference length of `lem:cell-smooth`. Even the powers of `M` are absorbed. -/
private theorem cellEnergy_decay {M T R δ h β' : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hh₁ : h ≤ 1) (hR : 32 * M / h ≤ R) (hT : R ≤ T)
    (hδ : 0 < δ) (hβ : β' ≤ 1) :
    M ^ 8 * T ^ 8 * Real.exp (-δ * T) + M ^ 10 * Real.exp (-δ * R) ≤
      (polyExpSup 17 δ + polyExpSup 11 δ) * h ^ β' := by
  have hm : M ≤ R * h := by linarith [(div_le_iff₀ hh).1 hR]
  have hr : 0 ≤ R := (div_nonneg (by linarith) hh.le).trans hR
  have hmR := hm.trans (mul_le_of_le_one_right hr hh₁)
  have ht := hr.trans hT
  have hd (p : ℕ) {x : ℝ} (hx : R ≤ x) :
      x ^ p * Real.exp (-δ * x) ≤ polyExpSup (p + 1) δ * h ^ β' := by
    have h0 := hr.trans hx
    have h1 : 1 ≤ x * h := hM.trans (hm.trans (by gcongr))
    calc
      _ ≤ x ^ p * Real.exp (-δ * x) * (x * h) :=
        le_mul_of_one_le_right (by positivity) h1
      _ = x ^ (p + 1) * Real.exp (-(δ * x)) * h := by rw [neg_mul, pow_succ]; ring
      _ ≤ (1 + x) ^ (p + 1) * Real.exp (-(δ * x)) * h := by gcongr; linarith
      _ ≤ _ := mul_le_mul (one_add_pow_mul_exp_le_polyExpSup _ hδ h0)
        (Real.self_le_rpow_of_le_one hh.le hh₁ hβ) hh.le
        (zero_le_one.trans (one_le_polyExpSup _ hδ))
  have hM₀ := zero_le_one.trans hM
  have hmT := hmR.trans hT
  rw [add_mul]
  apply add_le_add
  · refine le_trans ?_ (hd 16 hT)
    rw [show T ^ 16 = T ^ 8 * T ^ 8 by ring]
    gcongr
  · exact le_trans (by gcongr) (hd 10 le_rfl)

/-- The affine part of Core `lem:cell-smooth` at a real curvature. In fine units
`N_r = ℓ_r/L^j ≥ 32M/h` and `N = cellNum j`. The bound on `f` is in physical units. -/
theorem norm_cellEnergy_le_of_refLength {C : CubeSystem} {j m : ℕ} (hj : j ≤ C.k)
    {ℓr β' Ce δ E₀ f B : ℝ} {z : ℂ}
    (hr : 32 * (C.M : ℝ) * C.L ^ (j + m) ≤ ℓr) (hrT : ℓr ≤ C.size)
    (hδ : 0 < δ) (hβ : β' ≤ 1) (hE : 0 ≤ E₀) (hf : 0 ≤ f)
    (hF : C.spacing j ^ 2 * f ≤ B * ((C.L : ℝ) ^ m)⁻¹ ^ 2)
    (hz : ‖z‖ ≤ Ce * E₀ * ((C.M : ℝ) ^ 8 * (C.cellNum j : ℝ) ^ 8 *
        Real.exp (-δ * C.cellNum j) + (C.M : ℝ) ^ 10 * Real.exp (-δ * (ℓr / C.L ^ j))) *
        C.spacing j ^ 4 * f ^ 2) :
    ‖z‖ ≤ |Ce| * (polyExpSup 17 δ + polyExpSup 11 δ) * B ^ 2 * E₀ *
      ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  have hLj : 0 < (C.L : ℝ) ^ j := by positivity
  have hN : ℓr / (C.L : ℝ) ^ j ≤ C.cellNum j := by
    rw [div_le_iff₀' hLj]
    have he := C.L_pow_mul_cellNum (hj.trans (Nat.le_add_left ..))
    exact hrT.trans_eq (by exact_mod_cast he.symm)
  have hR : 32 * (C.M : ℝ) / ((C.L : ℝ) ^ m)⁻¹ ≤ ℓr / (C.L : ℝ) ^ j := by
    rw [le_div_iff₀ hLj, div_inv_eq_mul, mul_assoc, mul_comm ((C.L : ℝ) ^ m), ← pow_add]
    exact hr
  have hd := cellEnergy_decay hM (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
    hR hN hδ hβ
  refine hz.trans ?_
  set h := ((C.L : ℝ) ^ m)⁻¹
  have hh : 0 < h := by unfold h; positivity
  rw [mul_assoc _ (C.spacing j ^ 4), show C.spacing j ^ 4 * f ^ 2 =
    (C.spacing j ^ 2 * f) ^ 2 by ring]
  refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self Ce) hE)
    hd (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hF 2)
    (sq_nonneg _) ?_) ?_
  · have h₁ := zero_le_one.trans (one_le_polyExpSup 17 hδ)
    have h₂ := zero_le_one.trans (one_le_polyExpSup 11 hδ)
    positivity
  · rw [Real.rpow_add hh, Real.rpow_ofNat]
    exact le_of_eq (by ring)

/-- **Core `lem:cell-smooth`**. At scale `j + 1`, put `h = L⁻ᵐ` and `D_* = ⌊L^(m-1)/8⌋`.
The gauged pair lies in the space on every domain in `Q_*` and gives the original value
whenever the original restriction also lies in the space. With the coefficient of this
family the near sum is at most `C'_D(β') E₀ M⁸ h^(4+β')` in norm. The construction-wide
lower bound on the reference length is the standing assumption of `sec:regular-values`.
The extra bound at scale `j + 1 + m` does not require this scale to be at most `k`.
The block size `M_c` of the pair spaces is beyond the threshold of `lem:cell-energy`. -/
theorem exists_norm_nearCellSum_le (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) : ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good →
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ L ^ mc →
    ∀ {α₀ α₁ κ : ℝ}, 0 < α₀ → 0 < α₁ → polarisationKappa ≤ κ → ∀ K₉ : ℝ,
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ CD : ℝ,
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        (∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num,
          ∀ hX : (C.pi (j + 1) hj).unionSites X ⊆
              (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8),
            (q.gauge fun x ↦ u x).interiorPart.restrict hX ∈
              pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ ∧
            (q.restrict hX ∈ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ →
              ∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).unionSites X),
                E X ((q.gauge fun x ↦ u x).interiorPart.restrict hX) z = E X (q.restrict hX) z)) ∧
        ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
          CD * E₀ * (C.M : ℝ) ^ 8 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
  obtain ⟨Mc, henergy⟩ := exists_norm_cellEnergy_le hsimple hL
  refine ⟨Mc, fun {P₀} hP₀ {βd} hβd Br mc eM hMc {α₀ α₁ κ} hα₀ hα₁ hκ K₉ ↦ ?_⟩
  -- Polarisation needs the four real curvatures Re F, Im F, Re F + Im F and Re F - Im F.
  -- Combine the action error with the error at the singleton domain {b}.
  suffices comparison :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ B : ℝ, 0 ≤ B ∧
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (m : ℕ), 2 ≤ m → 32 * (C.M : ℝ) * C.L ^ (j + 1 + m) ≤ ℓr →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, (C.M : ℝ) * t ≤ cD →
      ∀ (b : (C.pi (j + 1) hj).Idx)
        (q : PairOn N ((C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)))
        (u : Site C.size → G.carrier) (A : Form1 N C.size) (F : SecondEntryForms N C.size),
        IsSmoothPairRep (j + 1) βd ((C.L : ℝ) ^ m)⁻¹ t β' q u A F →
        ∃ x₀ ∈ (C.pi (j + 1) hj).sites b,
        ∃ (W : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) (f : ℝ),
          (∀ i μ ν, W i μ ν ∈ G.lie) ∧ (∀ i μ ν, W i ν μ = -W i μ ν) ∧
          (∀ i μ ν, ‖W i μ ν‖ ≤ f) ∧ C.spacing (j + 1) ^ 2 * f ≤ B * ((C.L : ℝ) ^ m)⁻¹ ^ 2 ∧
        ∃ R : (C.cells (j + 1) hj).Idx → Finset (C.pi (j + 1) hj).Idx → ℂ,
          (∀ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
            ∀ X ∈ Cubes.domains (C.pi (j + 1) hj).num, b ∈ X →
              ‖R z X‖ ≤ B * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') *
                Real.exp (-κ * (C.pi (j + 1) hj).linSize X) *
                  ((C.pi (j + 1) hj).linSize X + 2) ^ 4) ∧
          ‖E.nearCellSum β b (C.L ^ (m - 1) / 8) q u‖ ≤
            ‖∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b),
              ∑ X ∈ Cubes.domains (C.pi (j + 1) hj).num with b ∈ X, R z X‖ +
            ∑ i, ‖E.cellEnergy (C.spacing 0) c.hG β
              (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
              ((C.pi (j + 1) hj).sites b) x₀ (W i)‖ by
    obtain ⟨d, hd, hmem⟩ := exists_mem_pairSpace_of_isSmoothPairRep
      (le_trans (by norm_num) hL) hP₀ hα₀ hα₁
    obtain ⟨Ce, δ, hδ, henergy⟩ := henergy hP₀ hβd Br mc eM hMc hα₀ hα₁ hκ K₉
    obtain ⟨d', hd', hcmp⟩ := comparison
    refine ⟨min d d', lt_min hd hd', fun β' hβ' ↦ ?_⟩
    obtain ⟨B, hB, hcmp⟩ := hcmp β' hβ'
    set K := |Ce| * (polyExpSup 17 δ + polyExpSup 11 δ) * B ^ 2
    refine ⟨16 * B * PolymerGrid.D7 + 4 * K, ?_⟩
    intro C e e' c hc P hP j hj E E₀ hE hcov ℓr β hr hrT hβ m hm hmR t ht hmt b q u A F H
    have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
    have hL₁ : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
    have hpos : 0 < ((C.L : ℝ) ^ m)⁻¹ := by positivity
    constructor
    · have hsmall := (le_mul_of_one_le_left ht.1.le hM).trans (le_min_iff.1 hmt).1
      have hq := hmem P e hP.sameNumbers hj
        ⟨hpos.le, inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)⟩ ht.1.le hsmall
        (show IsSmoothPairRep _ P.βd _ _ _ q u A F by rw [hP.βd_eq]; exact H)
      intro X hX hQ
      have hrq := PairOn.restrict_mem_pairSpace hq hQ hj
      exact ⟨hrq, hE.interiorPart_gauge_eq hX hQ hrq⟩
    obtain ⟨x₀, hx, W, f, hw, ha, hf, hscale, R, hR, hsum⟩ :=
      hcmp C e e' c hc P hP hj E hE hcov hr hrT hβ m hm hmR t ht (le_min_iff.1 hmt).2 b q u A F H
    have hE₀ : 0 ≤ E₀ := by
      let a := (C.pi (j + 1) hj).cubeOf ((C.cells (j + 1) hj).centre 0)
      have hv := hE.norm_le {a} (Cubes.mem_domains.2 (Cubes.isConn_singleton _)) 0
        (by rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites]; exact mem_singleton_self _)
        _ (PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le)
      exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans hv)
    have h₄ : kappaC + 4 ≤ κ := by
      apply le_trans _ hκ
      unfold polarisationKappa kappaC
      linarith
    have herr := norm_sum_cellDomains_le h₄
      (show 0 ≤ B * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') by positivity)
      b (s := (Cubes.domains (C.pi (j + 1) hj).num).filter (b ∈ ·))
      (by simp [Cubes.mem_domains]) R (fun z hz X hX ↦
        hR z hz X (mem_filter.1 hX).1 (mem_filter.1 hX).2)
    have hβ₁ := hβ'.2.trans (hP.βd_eq ▸ P.βd_lt_one.le)
    have hreal (i : Fin 4) := henergy C e e' c hc P hP hj E hE hcov hr hrT hβ b x₀ hx
      (hw i) (ha i) (hf i)
    have hK : 0 ≤ K := by
      have := zero_le_one.trans (one_le_polyExpSup 17 hδ)
      have := zero_le_one.trans (one_le_polyExpSup 11 hδ)
      unfold K
      positivity
    refine hsum.trans ((add_le_add herr (sum_le_sum fun i _ ↦
      norm_cellEnergy_le_of_refLength hj hmR hrT hδ hβ₁ hE₀
        ((norm_nonneg _).trans (hf 0 0 0)) hscale (hreal i))).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    set r := ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')
    have hkr : 0 ≤ 4 * (K * E₀ * r) := by unfold r; positivity
    exact le_trans (add_le_add le_rfl (le_mul_of_one_le_right hkr (one_le_pow₀ hM (n := 8))))
      (le_of_eq (by unfold K; ring))
  -- The linear gauge must give a small quadruple with an affine part independent of X.
  -- Apply the disc and Taylor bounds there, remove gradients by the Ward identity and
  -- compare with the affine current. The residual R must also cover the omitted domains.
  have _ := @CubeGrid.weightedAction_cellBox_gauge
  have _ := @exists_mem_pairSpace_line
  have _ := @RegularFamily.IsRegular.norm_sub_quadratic_le.{0}
  sorry

end CoreLean.WilsonLoop
