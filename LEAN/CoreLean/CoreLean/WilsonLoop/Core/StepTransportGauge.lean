module

public import CoreLean.WilsonLoop.Core.ComplexStepTransport
public import CoreLean.WilsonLoop.Core.LocalisedMovedGauge

/-!
# The locality and the covariance of the transports `τ_x(𝐔)` at a complex configuration

Core, `lem:component-weight`(iv), proof, "The invariance", with `lem:chain-transport`(i): if two gauge fields which are in the axial gauge near `x` differ there by a gauge
transformation `s` which is constant on the blocks, the transports at `e^{iZ}F` and at its transform differ by the conjugation with `s(x)`. For small `Z` with values in
`𝔤` this is the covariance of the mean transport of a gauge field, and both sides are holomorphic in `Z`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages Lattices Blocks CubeGrid AverageHolo DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- The plaquettes of `e^{iZ}F` in a set are at most `2a` in the unit `a_n` for small `Z` if those of `F` are at most `a`. -/
theorem exists_plaqDev_moveC_le {S : Scales} {n : ℕ} (F : GField G S.size) {W : Finset (Site S.size)} {a : ℝ} (ha : 0 < a)
    (hP : ∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, ‖Z‖ < δ → ∀ F₁ : GField G S.size,
      (F₁.cast S.size_eq_nn).toConfig = moveC (F.cast S.size_eq_nn).toConfig Z →
      ∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F₁ (y, ν, σ) : ℝ) ≤ 2 * a * (S.spacing 0 / S.spacing n) ^ 2 := by
  set Fc := (F.cast S.size_eq_nn).toConfig with hFc
  have hsn : 0 < S.spacing 0 / S.spacing n := div_pos (S.spacing_pos 0) (S.spacing_pos n)
  have hev : ∀ᶠ Z in nhds (0 : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat), ∀ q : Site (nn S.blockRadius S.mT S.k 0) × Fin 4 × Fin 4,
      hs (((plaq (moveC Fc Z) q.2.1 q.2.2 q.1 : GLN) : Mat) - 1) < hs (((plaq Fc q.2.1 q.2.2 q.1 : GLN) : Mat) - 1) + a * (S.spacing 0 / S.spacing n) ^ 2 := by
    refine Filter.eventually_all.2 fun q => ?_
    have h1 := (RetainedSmallField.plaq_family_analyticAt (fun Z => moveC Fc Z) (z := 0)
      (fun μ x => RelativeAverage.moveC_analyticAt Fc 0 μ x) q.2.1 q.2.2 q.1).continuousAt
    have h2 : ContinuousAt (fun Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat =>
        hs (((plaq (moveC Fc Z) q.2.1 q.2.2 q.1 : GLN) : Mat) - 1)) 0 := continuous_hs.continuousAt.comp (h1.sub continuousAt_const)
    refine h2.eventually_lt continuousAt_const ?_
    rw [moveC_zero]
    exact lt_add_of_pos_right _ (mul_pos ha (pow_pos hsn 2))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun Z hZ F₁ hF₁ y ν σ hy => ?_⟩
  have h1 := h (by rwa [dist_zero_right]) (y.cast S.size_eq_nn, ν, σ)
  have h2 := hP y ν σ hy
  rw [← plaqDev_cast_apply_cast (e := S.size_eq_nn), coe_plaqDev] at h2 ⊢
  rw [hF₁]
  exact h1.le.trans ((add_le_add_left h2 _).trans_eq (by ring))

/-- **The locality of the steps of the chains**: the step at a site of a union of cells of the scale `n + 1` reads the field on the bonds of the union. -/
theorem chainStep_mean_congr {S : Scales} (hr : G.IsLogRadius r) (hG : G.LieInput) {n : ℕ} (hn : n + 1 ≤ S.k) {W : Finset (Site S.size)}
    (hWu : (S.cells (n + 1) hn).IsUnion W) {F F' : GField G S.size} (hF : EqOnBondsIn W F F') {x : Site S.size} (hx : x ∈ W) :
    (TransportRule.mean S hr hG).chainStep hr F n x = (TransportRule.mean S hr hG).chainStep hr F' n x := by
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  rw [TransportRule.chainStep_of_lt _ _ hn, TransportRule.chainStep_of_lt _ _ hn]
  refine (TransportRule.mean S hr hG).transport_congr n hn _ _ _ (EqOnBondsIn.eqOnBlock (X := (S.cells n hnk).pointsIn W) hn (fun b hb => ?_) fun v hv => mem_pointsIn.2 ?_)
  · exact fieldAverage_apply_congr S hr hnk (hWu.of_dvd (Scales.cells_side_dvd_cells _ _ n.le_succ)) (fun μ x hx hx' => hF (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) le_rfl b.1 b.2
      (mem_pointsIn.1 (mem_bondsIn.1 hb).1) (mem_pointsIn.1 (mem_bondsIn.1 hb).2)
  · have h1 := (mem_children.1 hv).trans (parent_cubeOf (Scales.cells_side_dvd_cells _ _ n.le_succ) x)
    exact hWu x hx (mem_sites.2 ((cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ _ n.le_succ) v).trans h1))

/-- **The locality and the covariance of `τ_x(e^{iZ}F)`** (see the module documentation). -/
theorem exists_cStepTransport_cutAd (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.𝔱 = TransportRule.mean S P.hr P.hG → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {F F' : GField G S.size} {W : Finset (Site S.size)} {a : ℝ}, 0 < a → a ≤ c →
      (S.cells (n + 1) hn).IsUnion W →
      (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
      (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F' (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
    ∀ s : Site S.size → G.carrier, (∀ y ∈ W, s (D.stepCentre n hn y) = s y) → EqOnBondsIn W F' (F.gauge s) →
    ∀ x : Site S.size, (∀ y, dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ W) → (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F n x = 1) →
      (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F' n x = 1) →
    ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ‖Z‖ < c * ((S.L : ℝ) ^ n)⁻¹ →
      D.cStepTransport n hn (moveC (F'.cast S.size_eq_nn).toConfig (cutAd W s Z)) x =
        (s x : GLN) * D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig Z) x * (s x : GLN)⁻¹ := by
  obtain ⟨c₁, K₁, hc₁, -, H₁⟩ := exists_cStepTransport_moved (N := N) hG hcx hr L
  obtain ⟨c₂, K₂, hc₂, -, H₂⟩ := exists_meanTrans_moved (N := N) hG hcx hr L
  refine ⟨min c₁ (c₂ / 2), lt_min hc₁ (half_pos hc₂), ?_⟩
  intro S hSL hmT e he R D P hPr hPt n hn F F' W a ha hac hWu hP hP' s hs hF x hW hax hax' Z hZ hZn
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hac₁ := hac.trans (min_le_left _ _)
  have hac₂ : 2 * a ≤ c₂ := by linarith only [hac.trans (min_le_right _ _)]
  by_cases hx : x ∈ D.Ω (n + 1)
  swap
  · rw [cStepTransport, cStepTransport, ite_eq_right hx, ite_eq_right hx, mul_one, mul_inv_cancel]
  have hLn : (0 : ℝ) < ((S.L : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _)
  have hxW : x ∈ W := hW x (by rw [dinf_self]; exact Nat.zero_le _)
  -- both sides are holomorphic
  have han : ∀ (F : GField G S.size), (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
      (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F n x = 1) → ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) →
      ‖Z‖ < c₁ * ((S.L : ℝ) ^ n)⁻¹ → AnalyticAt ℂ (fun Z => ((D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig Z) x : GLN) : Mat)) Z :=
    fun F hP hax Z hZ hZn => (H₁ hSL hmT D P hPr hPt hn ha.le hac₁ hP x hW hax Z hZ c₁ hc₁ le_rfl hZn).2.2
  have hZ₁ : ‖Z‖ < c₁ * ((S.L : ℝ) ^ n)⁻¹ := hZn.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hLn.le)
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a₀, b₀⟩ := P
  dsimp only at hPr hPt hax hax' han
  subst hPr
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  set y := (S.cells (n + 1) hn).cubeOf x with hy
  set z := (S.cells n hnk).cubeOf x with hz
  have hcells : S.bondCells hn ((0 : Fin 4), y) ⊆ W := fun v hv => by
    have h1 : Cubes.Near 1 y ((S.cells (n + 1) hn).cubeOf v) := by
      rcases Scales.mem_bondCells.1 hv with h | h
      · rw [h]; exact Cubes.near_refl _ _
      · rw [h]
        have h2 := RetainedSmallField.dinf_add_nsmul_unit_le y 1 (0 : Fin 4)
        rwa [one_smul] at h2
    have h2 := near_cubeOf_iff_dinf_centre_le.1 h1
    have h3 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.near_refl 0 ((S.cells (n + 1) hn).cubeOf v))
    have h4 := dinf_triangle x ((S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf v)) v
    rw [dinf_comm v] at h3
    refine hW v ?_
    rw [S.cells_side _ hn] at h2 h3
    omega
  -- the transport of a gauge field
  have hreal : ∀ F₁ : GField G S.size, (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F₁ (y, ν, σ) : ℝ) ≤ 2 * a * (S.spacing 0 / S.spacing n) ^ 2) →
      D.cStepTransport n hn (F₁.cast S.size_eq_nn).toConfig x = ((TransportRule.mean S hr hG).chainStep hr F₁ n x : GLN) := fun F₁ hF₁ => by
    rw [cStepTransport, ite_eq_left hx, TransportRule.chainStep_of_lt]
    exact (H₂ hSL hmT hn ((0 : Fin 4), y) (by positivity) hac₂ (fun z ν σ h => hF₁ z ν σ (h.trans hcells)) z
      (Or.inl (parent_cubeOf (Scales.cells_side_dvd_cells _ _ n.le_succ) x))).1
  -- the transformation at the centres of the two cells of `x`
  have hsc : s ((S.cells (n + 1) hn).centre y) = s x := by rw [← hs x hxW, stepCentre_of_mem hx]
  have hsz : s ((S.cells n hnk).centre z) = s x := by
    have h1 : (S.cells (n + 1) hn).cubeOf ((S.cells n hnk).centre z) = y :=
      (cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ _ n.le_succ) z).trans (parent_cubeOf (Scales.cells_side_dvd_cells _ _ n.le_succ) x)
    have h2 : (S.cells n hnk).centre z ∈ D.Ω (n + 1) :=
      ((D.isUnion (n + 1) hn).of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_left _ _))) x hx (mem_sites.2 h1)
    rw [← hs _ (hWu x hxW (mem_sites.2 h1)), stepCentre_of_mem h2, h1, hsc]
  obtain ⟨δ, hδ, hsm⟩ := exists_plaqDev_moveC_le F ha hP
  obtain ⟨δ', hδ', hsm'⟩ := exists_plaqDev_moveC_le F' ha hP'
  have hrl : ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ μ x, Z μ x ∈ G.lie) → ‖Z‖ < min (min δ δ') (c₁ * ((S.L : ℝ) ^ n)⁻¹) →
      D.cStepTransport n hn (moveC (F'.cast S.size_eq_nn).toConfig (cutAd W s Z)) x =
        (s x : GLN) * D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig Z) x * (s x : GLN)⁻¹ := fun Z hZ hZn => by
    obtain ⟨F₁, hF₁, hF₁v⟩ := exists_field_moveC F hZ
    obtain ⟨F₂, hF₂, hF₂v⟩ := exists_field_moveC F' (cutAd_mem_lie W s hZ)
    have hFF : EqOnBondsIn W F₂ (F₁.gauge s) := fun b hb => by
      obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
      refine Subtype.ext ((hF₂v b.1 b.2).trans ?_)
      rw [cutAd_apply hb1 hb2, ← Ad_smul, RelativeAverage.expU_Ad, congrArg (Subtype.val) (hF b hb)]
      change _ = (s b.2 : GLN) * (F₁ b.1 b.2 : GLN) * (s (b.2 + unit _ b.1) : GLN)⁻¹
      rw [hF₁v]
      change (s b.2 : GLN) * _ * (s b.2 : GLN)⁻¹ * ((s b.2 : GLN) * (F b.1 b.2 : GLN) * (s (b.2 + unit _ b.1) : GLN)⁻¹) = _
      group
    rw [← hF₁, ← hF₂, hreal F₁ (hsm Z (hZn.trans_le ((min_le_left _ _).trans (min_le_left _ _))) F₁ hF₁),
      hreal F₂ (hsm' _ ((norm_cutAd_le W s Z).trans_lt (hZn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))) F₂ hF₂)]
    rw [chainStep_mean_congr hr hG hn hWu hFF hxW, TransportRule.chainStep_gauge _ _ F₁ s hn x]
    change (s ((S.cells (n + 1) hn).centre y) : GLN) * _ * (s ((S.cells n hnk).centre z) : GLN)⁻¹ = _
    rw [hsc, hsz]
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hent : ∀ {f : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Mat} {Z}, AnalyticAt ℂ f Z → AnalyticAt ℂ (fun Z => f Z i j) Z := fun {f Z} hf =>
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp hf
  refine eq_of_real_forms_near (f := fun Z => ((D.cStepTransport n hn (moveC (F'.cast S.size_eq_nn).toConfig (cutAd W s Z)) x : GLN) : Mat) i j)
    (g := fun Z => (((s x : GLN) * D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig Z) x * (s x : GLN)⁻¹ : GLN) : Mat) i j) hG
    (lt_min (lt_min hδ hδ') (mul_pos hc₁ hLn)) (min_le_right _ _) (fun Z hZ hZn => hent ?_) (fun Z hZ hZn => hent ?_) (fun Z hZ hZn => ?_) hZ hZ₁
  · exact (han F' hP' hax' _ (cutAd_mem_lieC hG W s hZ) ((norm_cutAd_le W s Z).trans_lt hZn)).comp_of_eq (cutAd_analyticAt W s Z) rfl
  · exact (analyticAt_const.fun_mul (han F hP hax Z hZ hZn)).fun_mul analyticAt_const
  · exact congrArg (fun q : GLN => (q : Mat) i j) (hrl Z hZ hZn)

end WilsonLoop

end CoreLean

end
