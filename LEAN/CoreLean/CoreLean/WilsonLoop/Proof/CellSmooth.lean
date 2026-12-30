module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter
public import CoreLean.WilsonLoop.Core.NearTermResidual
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

* `exists_norm_nearCellSum_le` is Core `lem:cell-smooth` for the families of
  `exists_norm_cellEnergy_le`.
* `RegularFamily.IsRegular.exists_residual` compares the near sum with the energies of four
  real curvatures and per-domain errors ("The quadratic part"), and
  `RegularFamily.IsRegular.exists_residual_crude` bounds it term by term, for a cell of a few
  blocks.
* `exists_isRegular_subAction` bounds the family less its counterterm by the family.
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

open RetainedSmallField Lattices SequenceAverages PairConcrete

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
First change the boundary entries by interior locality, then use gauge invariance at the
gauged pair. The original pair need only have values in `G^c` and `𝔤^c`. -/
theorem RegularFamily.IsRegular.interiorPart_gauge_eq {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {P : PairSpaceParams N C G}
    {α₀ α₁ E₀ κ : ℝ}
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {Q : Finset (Site C.size)} (hQ : (C.pi j hj).unionSites X ⊆ Q)
    {q : PairOn N Q} {u : Site C.size → G.carrier}
    (hu : (q.gauge fun x ↦ u x).interiorPart.restrict hQ ∈
      pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀)
    (hq : q.MemComplexified G)
    (z : (C.cells j hj).Idx) (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X)) :
    E X ((q.gauge fun x ↦ u x).interiorPart.restrict hQ) z = E X (q.restrict hQ) z := by
  have hmem : ∀ r ∈ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀,
      PairOn.MemComplexified G r := by
    rintro r ⟨_, _, hr, _⟩ b
    exact ⟨hr.U_mem_complexified P.setting.hG b, hr.J_mem b⟩
  have hloc := hE.interiorLocalOn P.setting.hG
    (fun _ _ ↦ pairSpace_interiorSaturated _ _ _ _ _ _) hX hz
  have hqu : ((q.gauge fun x ↦ u x).restrict hQ).MemComplexified G :=
    (hq.gauge P.setting.hG fun x ↦ G.carrier_le_complexified (u x).2).restrict hQ
  have hagree := (PairOn.eqOnInterior_interiorPart (q.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ))).restrict hQ
  have hqs := pairSpace_interiorSaturated _ _ _ _ _ _ _ hu _ hqu hagree.symm
  have e : ((q.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)).restrict hQ).gauge (fun x ↦ ((u x)⁻¹ : G.carrier)) =
      q.restrict hQ := by
    rw [PairOn.restrict_gauge, PairOn.gauge_gauge,
      show (fun x ↦ (((u x)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) * (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 from
        funext fun x ↦ by simp, PairOn.gauge_one]
  rw [← e, hE.gauge_invariant X hX z hz _ hqs _ fun x ↦ ((u x)⁻¹).2]
  exact (hloc _ hu (hmem _ hu) _ hqu hagree.symm).symm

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

/-! ### The comparison with the energy of the cell -/

theorem CubeGrid.linSize_enlarge_singleton_le (π : CubeGrid n) (b : π.Idx) :
    π.linSize (Cubes.enlarge {b}) ≤ 80 := by
  have h1 := CubeGrid.linSize_le_card_sub_one (CubeGrid.isConn_enlarge_singleton b)
  have h2 : (#(Cubes.enlarge {b}) : ℝ) ≤ 3 ^ 4 := by
    exact_mod_cast CubeGrid.card_enlarge_singleton_le b
  linarith

/-- The difference of a term at the gauged pair and at the trivial pair, for a domain of the
near sum, and zero for any other domain. -/
def RegularFamily.nearDifference {π c : CubeGrid n} (E : RegularFamily N π c) (b : π.Idx)
    (D : ℕ) (q : PairOn N (π.cellBox b D)) (u : Site n → G.carrier) (X : Finset π.Idx)
    (z : c.Idx) : ℂ :=
  if h : X ∈ π.cellDomains b D then
    E X ((q.gauge fun x ↦ u x).interiorPart.restrict (CubeGrid.unionSites_subset_cellBox h)) z -
      E X .trivial z
  else 0

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
theorem RegularFamily.nearCellSum_eq {π c : CubeGrid n} (E : RegularFamily N π c) (β : ℝ)
    (b : π.Idx) (D : ℕ) (q : PairOn N (π.cellBox b D)) (u : Site n → G.carrier) :
    E.nearCellSum β b D q u = ∑ z ∈ c.pointsIn (π.sites b),
      ((∑ X ∈ Cubes.domains π.num with b ∈ X, E.nearDifference b D q u X z) -
        (β : ℂ) * weightedAction (c.hat z) q.toConfig) := by
  unfold nearCellSum
  refine sum_congr rfl fun z _ ↦ ?_
  have hsub : π.cellDomains b D ⊆ {X ∈ Cubes.domains π.num | b ∈ X} := fun X hX ↦
    mem_filter.2 ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩
  have h : ∑ X ∈ Cubes.domains π.num with b ∈ X, E.nearDifference b D q u X z =
      ∑ X ∈ (π.cellDomains b D).attach, E.nearDifference b D q u X z := by
    rw [sum_attach (π.cellDomains b D) fun X ↦ E.nearDifference b D q u X z]
    refine (sum_subset hsub fun X _ hX ↦ ?_).symm
    unfold nearDifference
    exact dite_eq_right hX
  rw [h]
  refine congrArg (· - _) (sum_congr rfl fun X _ ↦ ?_)
  unfold nearDifference
  rw [dite_eq_left X.2]

open Blocks in
omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The action at a base point of the cell reads the gauged pair on the cubes which touch the
cell only. -/
theorem weightedAction_restrict_gauge {π c : CubeGrid n} (hs : c.side ≤ π.side) {b : π.Idx}
    {D : ℕ} {z : c.Idx} (hz : z ∈ c.pointsIn (π.sites b)) (q : PairOn N (π.cellBox b D))
    (u : Site n → G.carrier) (h : π.unionSites (Cubes.enlarge {b}) ⊆ π.cellBox b D) :
    weightedAction (c.hat z) ((q.gauge fun x ↦ u x).interiorPart.restrict h).toConfig =
      weightedAction (c.hat z) q.toConfig := by
  have hb : π.cubeOf (c.centre z) = b := CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)
  refine (weightedAction_congr_of_bondsIn (PairOn.toConfig_restrict h _) fun x hx μ ν hμν ↦
    hb ▸ CubeGrid.plaqCorners_subset_of_hat_ne_zero hs hx hμν).trans ?_
  exact CubeGrid.weightedAction_cellBox_gauge hs hz q fun x ↦ u x

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The near sum is that of the family less its counterterm**, if the cubes which touch the
cell are a domain of the near sum. -/
theorem RegularFamily.nearCellSum_eq_sum_subAction {π c : CubeGrid n} (E : RegularFamily N π c)
    (hs : c.side ≤ π.side) (β : ℝ) (b : π.Idx) {D : ℕ} (hD : 80 ≤ D)
    (q : PairOn N (π.cellBox b D)) (u : Site n → G.carrier) :
    E.nearCellSum β b D q u = ∑ z ∈ c.pointsIn (π.sites b),
      ∑ X ∈ Cubes.domains π.num with b ∈ X, (E.subAction β).nearDifference b D q u X z := by
  rw [E.nearCellSum_eq]
  refine sum_congr rfl fun z hz ↦ ?_
  have hb : π.cubeOf (c.centre z) = b := CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)
  have hX₀ : Cubes.enlarge {b} ∈ π.cellDomains b D := mem_filter.2
    ⟨Cubes.mem_domains.2 (CubeGrid.isConn_enlarge_singleton b),
      Cubes.subset_enlarge _ (mem_singleton_self b),
      (π.linSize_enlarge_singleton_le b).trans (by exact_mod_cast hD)⟩
  have hd : ∀ X, (E.subAction β).nearDifference b D q u X z = E.nearDifference b D q u X z -
      if X = Cubes.enlarge {b} then (β : ℂ) * weightedAction (c.hat z) q.toConfig else 0 := by
    intro X
    unfold nearDifference
    by_cases hX : X ∈ π.cellDomains b D
    · rw [dite_eq_left hX, dite_eq_left hX]
      simp only [subAction, add_apply, smul_apply, actionFamily_apply, smul_eq_mul, hb]
      by_cases he : X = Cubes.enlarge {b}
      · subst he
        have h0 : weightedAction (c.hat z)
            (PairOn.trivial : PairOn N (π.unionSites (Cubes.enlarge {b}))).toConfig = 0 := by
          simp [weightedAction, plaquetteAction]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, h0,
          weightedAction_restrict_gauge hs hz]
        ring
      · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he]
        ring
    · have hne : X ≠ Cubes.enlarge {b} := fun h ↦ hX (h.symm ▸ hX₀)
      rw [dite_eq_right hX, dite_eq_right hX, ite_eq_right hne, sub_zero]
  rw [sum_congr rfl fun X _ ↦ hd X, sum_sub_distrib, sum_ite_eq', ite_eq_left
    (mem_filter.2 ⟨(mem_filter.1 hX₀).1, (mem_filter.1 hX₀).2.1⟩)]

section Comparison

open ComplexStarModule

variable {S : Scales} {j : ℕ} {π c : CubeGrid S.size} {E : RegularFamily N π c}
  {𝔘 : PairSets N π} {E₁ κ ρ₀ βd β : ℝ} (hE : (E.subAction (β : ℂ)).IsRegular G 𝔘 E₁ κ)
  (hsimple : G.IsSimple) (hG : G.LieInput) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1)
  (hmem : ∀ X, ∀ {P : Form1 N S.size × Form1 N S.size},
    IsNearSize G S (π.unionSites X) j βd ρ₀ P →
      nearPair (S.spacing 0 : ℂ) (π.unionSites X) P.1 P.2 ∈ 𝔘 X)
  {M : ℕ} (hM : 1 ≤ M) (hside : π.side = M * S.L ^ j) (hs2 : 2 ≤ π.side)
  (hs : c.side ≤ π.side) {b : π.Idx}

include hE hsimple hG hρ₀ hρ₁ hmem hM hside hs2 hs

omit [ConnectedSpace G.carrier] in
/-- **The near sum against the energies of four real curvatures** (Core `lem:cell-smooth`, "The
quadratic part"), if the cubes which touch the cell are a domain of the near sum. -/
theorem RegularFamily.IsRegular.exists_residual {m : ℕ} (hm : 2 ≤ m)
    (h80 : 80 ≤ S.L ^ (m - 1) / 8) (hsize : 32 * π.side * S.L ^ m ≤ S.size) {t β' : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hβ : 0 < β') (hββ : β' ≤ βd) (hβd : βd ≤ 1)
    (hsm : 2 ^ 16 * (M * t) ≤ ρ₀) {q : PairOn N (π.cellBox b (S.L ^ (m - 1) / 8))}
    {u : Site S.size → G.carrier} {A : Form1 N S.size} {F : SecondEntryForms N S.size}
    (H : IsSmoothPairRep j βd ((S.L : ℝ) ^ m)⁻¹ t β' q u A F)
    (hq : ∀ X (h : π.unionSites X ⊆ π.cellBox b (S.L ^ (m - 1) / 8)),
      (q.gauge fun x ↦ u x).interiorPart.restrict h ∈ 𝔘 X) :
    ∃ W : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ,
      (∀ i μ ν, W i μ ν ∈ G.lie) ∧ (∀ i μ ν, W i ν μ = -W i μ ν) ∧
      (∀ i μ ν, S.spacing j ^ 2 * ‖W i μ ν‖ ≤ 2 ^ 17 * ((S.L : ℝ) ^ m)⁻¹ ^ 2) ∧
    ∃ R : c.Idx → Finset π.Idx → ℂ,
      (∀ z ∈ c.pointsIn (π.sites b), ∀ X ∈ Cubes.domains π.num, b ∈ X →
        ‖R z X‖ ≤ E₁ * Real.exp (-κ * π.linSize X) * (2 ^ 60 * (64 * S.L) ^ 5 / ρ₀ ^ 3 *
          ((M : ℝ) ^ 4 * (π.linSize X + 2) ^ 5 * ((S.L : ℝ) ^ m)⁻¹ ^ (4 + β')))) ∧
      ‖E.nearCellSum β b (S.L ^ (m - 1) / 8) q u‖ ≤
        ‖∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with b ∈ X, R z X‖ +
        ∑ i, ‖E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
          (π.centre b) (W i)‖ := by
  classical
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hh : 0 < ((S.L : ℝ) ^ m)⁻¹ := inv_pos.2 (one_pos.trans_le hL1)
  have hh₁ : ((S.L : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMt : t ≤ M * t := le_mul_of_one_le_left ht.le hM'
  have h32 : 32 * π.side ≤ S.size :=
    (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos m)).trans hsize
  have h3 : 3 ≤ (S.L ^ (m - 1) / 8 + 2) * π.side :=
    le_trans (by omega) (Nat.mul_le_mul (Nat.le_add_left 2 _) hs2)
  -- the curvature and its two real parts
  obtain ⟨K, hK⟩ : ∃ K, K = smoothCurvature S (π.centre b) A := ⟨_, rfl⟩
  have hKm := H.smoothCurvature_centre (x₀ := π.centre b) hG hh hh₁ ht ht₁ hβ (hββ.trans hβd)
    (by linarith only [hMt, hsm, hρ₁, ht]) (by omega) h3
  rw [← hK] at hKm
  have hKa : ∀ μ ν, K ν μ = -K μ ν := fun μ ν ↦ hK ▸ curvatureAt_antisymm μ ν
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ,
    K₁ = fun μ ν ↦ (ℜ (K μ ν) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ,
    K₂ = fun μ ν ↦ (ℑ (K μ ν) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  have hKe : K = K₁ + Complex.I • K₂ := by
    funext μ ν
    rw [hK₁, hK₂]
    exact (realPart_add_I_smul_imaginaryPart (K μ ν)).symm
  have m₁ : ∀ μ ν, K₁ μ ν ∈ G.lie := fun μ ν ↦ hK₁ ▸ (GaugeGroup.mem_lieC_iff.1 (hKm μ ν).1).1
  have m₂ : ∀ μ ν, K₂ μ ν ∈ G.lie := fun μ ν ↦ hK₂ ▸ (GaugeGroup.mem_lieC_iff.1 (hKm μ ν).1).2
  have a₁ : ∀ μ ν, K₁ ν μ = -K₁ μ ν := fun μ ν ↦ by
    simp only [hK₁]
    rw [hKa μ ν, map_neg]
    rfl
  have a₂ : ∀ μ ν, K₂ ν μ = -K₂ μ ν := fun μ ν ↦ by
    simp only [hK₂]
    rw [hKa μ ν, map_neg]
    rfl
  have hsp : 0 ≤ S.spacing j ^ 2 := sq_nonneg _
  have hht : ((S.L : ℝ) ^ m)⁻¹ ^ 2 * t ≤ ((S.L : ℝ) ^ m)⁻¹ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) ht₁
  have n₁ : ∀ μ ν, S.spacing j ^ 2 * ‖K₁ μ ν‖ ≤ 2 ^ 16 * ((S.L : ℝ) ^ m)⁻¹ ^ 2 := fun μ ν ↦ by
    refine (mul_le_mul_of_nonneg_left ?_ hsp).trans ((hKm μ ν).2.trans (by linarith only [hht]))
    rw [hK₁]
    exact realPart.norm_le (K μ ν)
  have n₂ : ∀ μ ν, S.spacing j ^ 2 * ‖K₂ μ ν‖ ≤ 2 ^ 16 * ((S.L : ℝ) ^ m)⁻¹ ^ 2 := fun μ ν ↦ by
    refine (mul_le_mul_of_nonneg_left ?_ hsp).trans ((hKm μ ν).2.trans (by linarith only [hht]))
    rw [hK₂]
    exact imaginaryPart.norm_le (K μ ν)
  have m₃ : ∀ μ ν, (K₁ + K₂) μ ν ∈ G.lie := fun μ ν ↦ hG.add_mem _ (m₁ μ ν) _ (m₂ μ ν)
  have m₄ : ∀ μ ν, (K₁ - K₂) μ ν ∈ G.lie := fun μ ν ↦
    (G.lieSubmodule hG).sub_mem (m₁ μ ν) (m₂ μ ν)
  have n₃ : ∀ μ ν, S.spacing j ^ 2 * ‖(K₁ + K₂) μ ν‖ ≤ 2 ^ 17 * ((S.L : ℝ) ^ m)⁻¹ ^ 2 :=
    fun μ ν ↦ (mul_le_mul_of_nonneg_left (norm_add_le (K₁ μ ν) (K₂ μ ν)) hsp).trans
      (by linarith only [n₁ μ ν, n₂ μ ν])
  have n₄ : ∀ μ ν, S.spacing j ^ 2 * ‖(K₁ - K₂) μ ν‖ ≤ 2 ^ 17 * ((S.L : ℝ) ^ m)⁻¹ ^ 2 :=
    fun μ ν ↦ (mul_le_mul_of_nonneg_left (norm_sub_le (K₁ μ ν) (K₂ μ ν)) hsp).trans
      (by linarith only [n₁ μ ν, n₂ μ ν])
  have hh2 : 0 ≤ ((S.L : ℝ) ^ m)⁻¹ ^ 2 := sq_nonneg _
  -- the two parts of a term
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : (Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) → c.Idx →
      Finset π.Idx → ℂ, T₂ = fun K z X ↦
    if π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4) then
      (E.subAction (β : ℂ)).affineForm hG (S.spacing 0) (π.centre b) K X z else 0 := ⟨_, rfl⟩
  have henergy : ∀ K', (∀ μ ν, K' μ ν ∈ G.lie) →
      E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
        (π.centre b) K' = ∑ z ∈ c.pointsIn (π.sites b),
          ∑ X ∈ Cubes.domains π.num with b ∈ X, T₂ K' z X := by
    intro K' hK'
    rw [RegularFamily.IsRegular.cellEnergy_eq_sum_affineForm hsimple hG hE hs h32
      (fun X ↦ eventually_nearChart_mem hρ₀ (hmem X)) (CubeGrid.centre_mem_sites b) hK']
    refine sum_congr rfl fun z hz ↦ ?_
    have hzb : ∀ X, z ∈ c.pointsIn (π.unionSites X) ↔ b ∈ X := fun X ↦ by
      rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites,
        CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)]
    simp only [hzb, hT₂]
    rw [← sum_filter, filter_filter]
  have hquad : ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with b ∈ X, T₂ K z X =
      E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
        (π.centre b) K₁ - E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4))
        (π.sites b) (π.centre b) K₂ + Complex.I / 2 *
      (E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
        (π.centre b) (K₁ + K₂) - E.cellEnergy (S.spacing 0) hG β
        (siteBox (π.centre b) (S.size / 4)) (π.sites b) (π.centre b) (K₁ - K₂)) := by
    rw [henergy K₁ m₁, henergy K₂ m₂, henergy _ m₃, henergy _ m₄]
    simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun X _ ↦ ?_
    simp only [hT₂]
    split_ifs
    · rw [hKe]
      exact RegularFamily.affineForm_complex _ hG _ _ K₁ K₂ X z
    · ring
  refine ⟨![K₁, K₂, K₁ + K₂, K₁ - K₂], ?_, ?_, ?_, fun z X ↦
    (E.subAction (β : ℂ)).nearDifference b (S.L ^ (m - 1) / 8) q u X z - 2⁻¹ * T₂ K z X, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [m₁, m₂, m₃, m₄]
  · intro i
    fin_cases i
    · exact a₁
    · exact a₂
    · intro μ ν
      change K₁ ν μ + K₂ ν μ = -(K₁ μ ν + K₂ μ ν)
      rw [a₁, a₂, neg_add]
    · intro μ ν
      change K₁ ν μ - K₂ ν μ = -(K₁ μ ν - K₂ μ ν)
      rw [a₁, a₂]
      abel
  · intro i
    fin_cases i
    · exact fun μ ν ↦ (n₁ μ ν).trans (by linarith only [hh2])
    · exact fun μ ν ↦ (n₂ μ ν).trans (by linarith only [hh2])
    · exact n₃
    · exact n₄
  · intro z hz X hX hbX
    have hz' : z ∈ c.pointsIn (π.unionSites X) := by
      rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites,
        CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)]
      exact hbX
    refine hE.norm_residual_le hG hρ₀ hmem hM hside (by omega) hX hbX hz' hsimple hρ₁ hm hsize
      ht ht₁ hβ hββ hβd hsm H hs2 (fun hd ↦ ?_) (fun hd ↦ ?_) (fun hd ↦ ?_) fun hd ↦ ?_
    · have hX' : X ∈ π.cellDomains b (S.L ^ (m - 1) / 8) := mem_filter.2 ⟨hX, hbX, hd⟩
      exact ⟨CubeGrid.unionSites_subset_cellBox hX', hq X _, dite_eq_left hX'⟩
    · exact dite_eq_right fun h ↦ hd (mem_filter.1 h).2.2
    · rw [hT₂, ← hK]
      exact ite_eq_left hd
    · rw [hT₂]
      exact ite_eq_right hd
  · rw [E.nearCellSum_eq_sum_subAction hs β b h80 q u]
    have e : ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with b ∈ X,
        (E.subAction (β : ℂ)).nearDifference b (S.L ^ (m - 1) / 8) q u X z =
        ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with b ∈ X,
          ((E.subAction (β : ℂ)).nearDifference b (S.L ^ (m - 1) / 8) q u X z -
            2⁻¹ * T₂ K z X) + 2⁻¹ * ∑ z ∈ c.pointsIn (π.sites b),
              ∑ X ∈ Cubes.domains π.num with b ∈ X, T₂ K z X := by
      simp only [mul_sum, ← sum_add_distrib, sub_add_cancel]
    rw [e, hquad]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    generalize E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
      (π.centre b) K₁ = e₁
    generalize E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
      (π.centre b) K₂ = e₂
    generalize E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
      (π.centre b) (K₁ + K₂) = e₃
    generalize E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b)
      (π.centre b) (K₁ - K₂) = e₄
    have h1 : ‖(2⁻¹ : ℂ) * (e₁ - e₂ + Complex.I / 2 * (e₃ - e₄))‖ ≤
        2⁻¹ * ((‖e₁‖ + ‖e₂‖) + 2⁻¹ * (‖e₃‖ + ‖e₄‖)) := by
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
        ?_)) (by norm_num)
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, one_div]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    linarith only [h1, norm_nonneg e₁, norm_nonneg e₂, norm_nonneg e₃, norm_nonneg e₄]

omit hsimple hρ₁ hM hside hs2 [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The bound of the near sum term by term**, for a cube of any radius. -/
theorem RegularFamily.IsRegular.exists_residual_crude {E₀ : ℝ} (hE₀ : E.IsRegular G 𝔘 E₀ κ)
    {D : ℕ} {q : PairOn N (π.cellBox b D)}
    {u : Site S.size → G.carrier}
    (hq : ∀ X (h : π.unionSites X ⊆ π.cellBox b D),
      (q.gauge fun x ↦ u x).interiorPart.restrict h ∈ 𝔘 X) :
    ∃ R : c.Idx → Finset π.Idx → ℂ,
      (∀ z ∈ c.pointsIn (π.sites b), ∀ X ∈ Cubes.domains π.num, b ∈ X →
        ‖R z X‖ ≤ (3 * E₀ + E₁) * Real.exp (-κ * π.linSize X)) ∧
      E.nearCellSum β b D q u =
        ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with b ∈ X, R z X := by
  classical
  have htriv := trivial_mem_of_isNearSize hG hρ₀ hmem
  have hQ : π.unionSites (Cubes.enlarge {b}) ⊆ π.cellBox b D :=
    CubeGrid.unionSites_enlarge_singleton_subset_siteBox b (by
      have : 2 * π.side ≤ (D + 2) * π.side := Nat.mul_le_mul_right _ (Nat.le_add_left 2 D)
      omega)
  refine ⟨fun z X ↦ E.nearDifference b D q u X z - if X = Cubes.enlarge {b} then
    (β : ℂ) * weightedAction (c.hat z) q.toConfig else 0, fun z hz X hX hbX ↦ ?_, ?_⟩
  · have hz' : z ∈ c.pointsIn (π.unionSites X) := by
      rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites,
        CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)]
      exact hbX
    have hb : π.cubeOf (c.centre z) = b := CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hz)
    have p₀ : 0 ≤ E₀ * Real.exp (-κ * π.linSize X) :=
      (norm_nonneg _).trans (hE₀.norm_le _ hX _ hz' _ (htriv X))
    have p₁ : 0 ≤ E₁ * Real.exp (-κ * π.linSize X) :=
      (norm_nonneg _).trans (hE.norm_le _ hX _ hz' _ (htriv X))
    have h1 : ‖E.nearDifference b D q u X z‖ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize X)) := by
      unfold RegularFamily.nearDifference
      split_ifs with h
      · exact (norm_sub_le _ _).trans ((add_le_add (hE₀.norm_le _ hX _ hz' _ (hq X _))
          (hE₀.norm_le _ hX _ hz' _ (htriv X))).trans_eq (two_mul _).symm)
      · rw [norm_zero]
        positivity
    have h2 : ‖if X = Cubes.enlarge {b} then
        (β : ℂ) * weightedAction (c.hat z) q.toConfig else 0‖ ≤
        E₀ * Real.exp (-κ * π.linSize X) + E₁ * Real.exp (-κ * π.linSize X) := by
      split_ifs with h
      · subst h
        have e : (β : ℂ) * weightedAction (c.hat z) q.toConfig =
            E (Cubes.enlarge {b}) ((q.gauge fun x ↦ u x).interiorPart.restrict hQ) z -
              (E.subAction (β : ℂ)) (Cubes.enlarge {b})
                ((q.gauge fun x ↦ u x).interiorPart.restrict hQ) z := by
          simp only [RegularFamily.subAction, RegularFamily.add_apply, RegularFamily.smul_apply,
            RegularFamily.actionFamily_apply, smul_eq_mul, hb]
          rw [ite_eq_left trivial, weightedAction_restrict_gauge hs hz]
          ring
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add (hE₀.norm_le _ hX _ hz' _ (hq _ _))
          (hE.norm_le _ hX _ hz' _ (hq _ _)))
      · rw [norm_zero]
        exact add_nonneg p₀ p₁
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring
  · rw [E.nearCellSum_eq]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_filter.2
      ⟨Cubes.mem_domains.2 (CubeGrid.isConn_enlarge_singleton b),
        Cubes.subset_enlarge _ (mem_singleton_self b)⟩)]

end Comparison

/-- **The family less its counterterm is regular with a multiple of the bound of the family**: the
coefficient is that of the family up to its error at the reference length. -/
theorem exists_isRegular_subAction (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hαN : √N * α₀ ≤ 1 / 2) (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ}, 0 ≤ E₀ →
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
        ∃ E₁ : ℝ, E₁ ≤ Cm * E₀ ∧ (E.subAction (β : ℂ)).IsRegular G
          (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₁ κ := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  by_cases hT : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, one_pos, fun C hCL ↦ (hT ⟨C.seqDom, hCL⟩).elim⟩
  obtain ⟨R₀, rfl⟩ := hT
  obtain ⟨Cm, δm, hCm, -, hmom⟩ := exists_subAction_moments hsimple (by omega) P₀ hP₀ eM hα₀ hα₁
    hαN hκ (abs_nonneg K₉)
  refine ⟨Cm, hCm, ?_⟩
  intro C hCL hCe c hK Pp hPp j hj E E₀ hE₀ hE hcov ℓr β hℓ hβr
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hP := hPp.sameNumbers
  have hL28 : 28 ≤ C.L := by omega
  have hb : ‖(β : ℂ) - c.familyCoeff hj E‖ ≤
      |K₉| * E₀ * Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) := by
    refine hβr.trans ?_
    rw [CubeSystem.refBound]
    gcongr
    exact le_abs_self _
  have hu : Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.2 (by positivity)
  obtain ⟨ch⟩ := zone_chart_univ hG G.isClosed_mats R₀ P₀ hP₀ C.seqDom Pp.setting.pair hCL hP
    Pp.setting.layer_ϱb.ge (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega))
    (Nat.le_add_left 1 j) hj
  have hR : 27 ≤ c.minimiser.R₂ := by
    have h1 := c.minimiser.twentyOne_mul_le_R₂
    have h2 := c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ c.eMc := by
    refine le_trans ?_ c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) c.minimiser.M₁_pos)
  exact (hmom C hCL hCe Pp hP (hPp.βd_eq.trans_le hβd) c.hr c.minimiser hj c.heMc
    c.minimiser.R₂ hK (c.fits_torus hj) hR hLe E hE hcov hb
    (mul_le_of_le_one_right (by positivity) hu) ch).1

/-- **Core `lem:cell-smooth`**. At scale `j + 1`, put `h = L⁻ᵐ` and `D_* = ⌊L^(m-1)/8⌋`.
The gauged pair lies in the space on every domain in `Q_*` and gives the original value
if the original pair has values in `G^c` and `𝔤^c`. With the coefficient of this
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
            (q.MemComplexified G →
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
                Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) *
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
    have h₄ : kappaC + 4 ≤ κ - 1 := by
      have h := hκ
      unfold polarisationKappa at h
      unfold kappaC
      linarith only [h]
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
  -- the comparison: small spaces, on which the action is regular
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  obtain ⟨a₀, h₀, h₀α, h₀N⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ α₀ ∧ √N * a₀ ≤ 1 / 2 := by
    refine ⟨min α₀ (1 / (2 * √N)), lt_min hα₀ (by positivity), min_le_left _ _, ?_⟩
    calc √N * min α₀ (1 / (2 * √N)) ≤ √N * (1 / (2 * √N)) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have hL28 : 28 ≤ L := by omega
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨ρ₁, hρ₁, hfield⟩ := exists_mem_pairSpace_of_isFieldOfSize hL28 hP₀ h₀ hα₁
  obtain ⟨d, hd, hpair⟩ := exists_mem_pairSpace_of_isSmoothPairRep hL28 hP₀ h₀ hα₁
  obtain ⟨Cm, hCm, haction⟩ := exists_isRegular_subAction hsimple hL hP₀ hβd Br mc eM h₀ hα₁ h₀N
    hκ K₉
  obtain ⟨ρ₀, hρ₀, hρ₀', hρ₀₁⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ₁ ∧ ρ₀ ≤ 1 :=
    ⟨min ρ₁ 1, lt_min hρ₁ one_pos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨min d (ρ₀ / 2 ^ 16), lt_min hd (by positivity), fun β' hβ' ↦ ?_⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = 2 ^ 60 * (64 * L) ^ 5 / ρ₀ ^ 3 := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := hCr ▸ by positivity
  refine ⟨2 ^ 17 + 2 * Cm * Cr + (3 + Cm) * L ^ 10, by positivity, ?_⟩
  intro C e e' c hc P hP j hj E E₀ hE hcov ℓr β hr hrT hβ m hm hmR t ht hmt b q u A F H
  have hM : 1 ≤ C.M := Nat.one_le_pow C.eM C.L C.L_pos
  have hM' : 1 ≤ (C.M : ℝ) := by exact_mod_cast hM
  have hL₁ : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hLm : 1 ≤ (C.L : ℝ) ^ m := one_le_pow₀ hL₁
  have hh : 0 < ((C.L : ℝ) ^ m)⁻¹ := by positivity
  have hh₁ : ((C.L : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLm
  have hβ₁ : βd ≤ 1 := hP.βd_eq ▸ P.βd_lt_one.le
  have hE₂ : E.IsRegular G
      (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) a₀ α₁ a₀) E₀ κ :=
    hE.mono fun X ↦ pairSpace_mono h₀α le_rfl h₀α
  have hE₀ : 0 ≤ E₀ := hE₂.nonneg fun _ ↦
    ⟨_, PairOn.trivial_mem_pairSpace h₀.le hα₁.le h₀.le⟩
  obtain ⟨E₁, hE₁, hEr⟩ := haction C e e' c hc P hP hj E hE₀ hE₂ hcov
    ((by positivity : (0 : ℝ) ≤ 32 * (C.M : ℝ) * C.L ^ C.k).trans hr) hβ
  have hmem : ∀ X, ∀ {p : Form1 N C.size × Form1 N C.size},
      IsNearSize G C.toScales ((C.pi (j + 1) hj).unionSites X) (j + 1) βd ρ₀ p →
      nearPair (C.spacing 0 : ℂ) ((C.pi (j + 1) hj).unionSites X) p.1 p.2 ∈
        pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) a₀ α₁ a₀ := fun X p hp ↦
    hfield P e hP.sameNumbers hj (A := p.1) (fun b _ ↦ hp.fst_mem b.1 b.2) (fun _ ↦ rfl)
      (hp.field.mono_const hρ₀') (fun b ↦ hp.snd_mem b.1.1 b.1.2)
      (by rw [hP.βd_eq]; exact hp.entry.mono_const hρ₀')
  have hsm := hmt.trans (min_le_right _ _)
  rw [le_div_iff₀' (by positivity)] at hsm
  have hq := hpair P e hP.sameNumbers hj ⟨hh.le, hh₁⟩ ht.1.le
    ((le_mul_of_one_le_left ht.1.le hM').trans (hmt.trans (min_le_left _ _)))
    (show IsSmoothPairRep _ P.βd _ _ _ q u A F by rw [hP.βd_eq]; exact H)
  have hq' : ∀ X (h : (C.pi (j + 1) hj).unionSites X ⊆
      (C.pi (j + 1) hj).cellBox b (C.L ^ (m - 1) / 8)),
      (q.gauge fun x ↦ u x).interiorPart.restrict h ∈
        pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) a₀ α₁ a₀ :=
    fun X h ↦ PairOn.restrict_mem_pairSpace hq h hj
  have hside : (C.pi (j + 1) hj).side = C.M * C.L ^ (j + 1) := C.pi_side hj
  have hs : (C.cells (j + 1) hj).side ≤ (C.pi (j + 1) hj).side :=
    Nat.le_of_dvd (C.pi (j + 1) hj).side_pos (CubeSystem.cells_side_dvd_pi hj)
  have hs2 : 2 ≤ (C.pi (j + 1) hj).side := by
    rw [hside, pow_succ]
    have h1 := Nat.mul_le_mul hM (Nat.mul_le_mul (Nat.one_le_pow j C.L C.L_pos)
      (by omega : 2 ≤ C.L))
    simpa using h1
  have hsize : 32 * (C.pi (j + 1) hj).side * C.L ^ m ≤ C.size := by
    have h1 := hmR.trans hrT
    rw [pow_add] at h1
    rw [hside]
    have h2 : 32 * C.M * (C.L ^ (j + 1) * C.L ^ m) ≤ C.size := by exact_mod_cast h1
    exact (by ring : 32 * (C.M * C.L ^ (j + 1)) * C.L ^ m =
      32 * C.M * (C.L ^ (j + 1) * C.L ^ m)).trans_le h2
  have hpow : 0 < ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := Real.rpow_pos_of_pos hh _
  have hsp := C.spacing_pos (j + 1)
  have hd0 := fun X ↦ (C.pi (j + 1) hj).linSize_nonneg X
  have hexp : ∀ X, Real.exp (-κ * (C.pi (j + 1) hj).linSize X) *
      ((C.pi (j + 1) hj).linSize X + 2) ≤
        2 * Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) := fun X ↦ by
    have h1 : (C.pi (j + 1) hj).linSize X + 2 ≤ 2 * Real.exp ((C.pi (j + 1) hj).linSize X) := by
      linarith only [Real.add_one_le_exp ((C.pi (j + 1) hj).linSize X), hd0 X]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine ⟨(C.pi (j + 1) hj).centre b, CubeGrid.centre_mem_sites b, ?_⟩
  by_cases h3 : 3 ≤ m
  · -- a cell of many blocks
    have h80 : 80 ≤ C.L ^ (m - 1) / 8 := by
      have h1 : 49 ^ 2 ≤ C.L ^ (m - 1) := (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right C.L_pos (by omega))
      omega
    obtain ⟨W, hw, ha, hf, R, hR, hsum⟩ := RegularFamily.IsRegular.exists_residual hEr hsimple
      c.hG hρ₀ hρ₀₁ hmem hM hside hs2 hs hm h80 hsize ht.1 ht.2 hβ'.1 hβ'.2 hβ₁ hsm H hq'
    refine ⟨W, 2 ^ 17 * ((C.L : ℝ) ^ m)⁻¹ ^ 2 / C.spacing (j + 1) ^ 2, hw, ha,
      fun i μ ν ↦ (le_div_iff₀' (by positivity)).2 (hf i μ ν), ?_, R, fun z hz X hX hbX ↦ ?_,
      hsum⟩
    · rw [mul_div_cancel₀ _ (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · refine (hR z hz X hX hbX).trans ?_
      have hx := hd0 X
      have hB : 2 * Cm * Cr ≤ 2 ^ 17 + 2 * Cm * Cr + (3 + Cm) * L ^ 10 := by
        have : (0 : ℝ) ≤ (3 + Cm) * L ^ 10 := by positivity
        linarith only [this]
      rw [show 2 ^ 60 * (64 * (C.L : ℝ)) ^ 5 / ρ₀ ^ 3 = Cr by rw [hCr, e]]
      calc _ = E₁ * (Cr * ((C.M : ℝ) ^ 4 * ((C.pi (j + 1) hj).linSize X + 2) ^ 4 *
              ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')) * (Real.exp (-κ * (C.pi (j + 1) hj).linSize X) *
                ((C.pi (j + 1) hj).linSize X + 2))) := by ring
        _ ≤ Cm * E₀ * (Cr * ((C.M : ℝ) ^ 4 * ((C.pi (j + 1) hj).linSize X + 2) ^ 4 *
              ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β')) *
                (2 * Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X))) :=
          mul_le_mul hE₁ (mul_le_mul_of_nonneg_left (hexp X) (by positivity)) (by positivity)
            (by positivity)
        _ = 2 * Cm * Cr * E₀ * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') *
              Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) *
                ((C.pi (j + 1) hj).linSize X + 2) ^ 4 := by ring
        _ ≤ _ := by gcongr
  · -- a cell of a few blocks: the bound term by term
    have hm2 : m = 2 := by omega
    obtain ⟨R, hR, hsum⟩ := RegularFamily.IsRegular.exists_residual_crude hEr c.hG hρ₀ hmem hs
      hE₂ hq'
    refine ⟨0, 0, fun _ _ _ ↦ G.zero_mem_lie, fun _ _ _ ↦ neg_zero.symm,
      fun _ _ _ ↦ norm_zero.le, ?_, R, fun z hz X hX hbX ↦ ?_, ?_⟩
    · rw [mul_zero]
      positivity
    · refine (hR z hz X hX hbX).trans ?_
      have hx := hd0 X
      have h1 : 1 ≤ (L : ℝ) ^ 10 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
        have h2 : ((C.L : ℝ) ^ m)⁻¹ ^ 5 ≤ ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hh hh₁
            (by push_cast; linarith only [hβ'.2, hβ₁])
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity))
        rw [hm2, ← e, inv_pow, ← pow_mul]
        exact (mul_inv_cancel₀ (by positivity)).symm
      have h4 : 1 ≤ (C.M : ℝ) ^ 4 := one_le_pow₀ hM'
      have h5 : 1 ≤ ((C.pi (j + 1) hj).linSize X + 2) ^ 4 :=
        one_le_pow₀ (by linarith only [hx])
      have h6 : Real.exp (-κ * (C.pi (j + 1) hj).linSize X) ≤
          Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) :=
        Real.exp_le_exp.2 (by linarith only [hx])
      have h7 : (3 + Cm) * (L : ℝ) ^ 10 ≤ 2 ^ 17 + 2 * Cm * Cr + (3 + Cm) * L ^ 10 :=
        le_add_of_nonneg_left (by positivity)
      calc _ ≤ ((3 + Cm) * E₀ * 1) * Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) :=
            mul_le_mul (by linarith only [hE₁]) h6 (Real.exp_pos _).le (by positivity)
        _ ≤ ((3 + Cm) * E₀ * ((L : ℝ) ^ 10 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β'))) *
              Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) := by gcongr
        _ = (3 + Cm) * (L : ℝ) ^ 10 * E₀ * 1 * ((C.L : ℝ) ^ m)⁻¹ ^ (4 + β') *
              Real.exp (-(κ - 1) * (C.pi (j + 1) hj).linSize X) * 1 := by ring
        _ ≤ _ := by gcongr
    · rw [← hsum]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _)

end CoreLean.WilsonLoop
