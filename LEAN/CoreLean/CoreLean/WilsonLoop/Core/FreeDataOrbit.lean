module

public import CoreLean.WilsonLoop.Core.BoxBackgroundCovariance
public import CoreLean.WilsonLoop.Core.FreeDataBoxField
public import CoreLean.WilsonLoop.Core.FreeDataEntryGauge
public import CoreLean.WilsonLoop.Core.SmallPlaquettesNhds

/-!
# The critical orbit of the free data

Core `prop:free-data`(i): the critical small extensions of an outer field are one orbit of the
gauge transformations of the points of the box, and they are the minima of the least action. The
entry gauge of `lem:box-gauges`(ii) takes every small extension into a ball of fields
`e^{i(c + y)} V`, where the least action has one critical point, its only minimum.

## Main statements

* `CubeSystem.IsFreeDataRegion.plaquette_mem_of_corner_mem`: a plaquette with a corner in the box
  lies in the region.
* `CubeTestParams.exists_boxGauges_smul_eq_boxField`: every small extension is a gauge transform of
  a field of the ball.
* `CubeTestParams.freeCriticalSet_eq_boxOrbit`: the critical small extensions are one orbit and the
  minimal small extensions.
* `CubeTestParams.IsFreeDataAction.isCriticalOn_of_isMinOn`: a minimum with plaquettes smaller than
  the bound of the small extensions is critical.

## References

Core, `prop:free-data`(i), (ii), `lem:box-gauges`(ii), `lem:problem-covariance`.
-/

@[expose] public section

open Filter Topology Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)}

/-- **A plaquette with a corner in `Λ` lies in `Z`** (Core `prop:free-data`: `Λ` is at the distance
`M a_n` from the complement of `Z`). -/
theorem CubeSystem.IsFreeDataRegion.plaquette_mem_of_corner_mem (h : C.IsFreeDataRegion n hn Z Λ)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) {y : Site (C.cellNum n)}
    (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) (hyΛ : y ∈ (C.cells n hn).pointsIn Λ) :
    p ∈ plaquettesIn ((C.cells n hn).pointsIn Z) := by
  refine mem_plaquettesIn.2 ⟨hp, Scales.plaqCorners_subset_pointsIn_iff.2 fun x hx ↦ ?_⟩
  have hy' : (C.cells n hn).centre y ∈ DomainSeq.plaqCornerSites n hn p :=
    CubeGrid.mem_pointsIn.1 (Scales.plaqCorners_subset_pointsIn_iff.2 (Subset.refl _) hy)
  have hM : 0 < C.M := pow_pos C.L_pos _
  exact h.distGE.symm.mem_of_dinf_le (Nat.mul_pos hM (pow_pos C.L_pos n))
    (CubeGrid.mem_pointsIn.1 hyΛ)
    ((DomainSeq.dinf_le_of_mem_plaqCornerSites hp.ne hx hy').trans (Nat.le_mul_of_pos_left _ hM))

variable [NeZero N] {P : CubeTestParams C G} {V V₀ : GField G (C.cellNum n)} {a ε s : ℝ}
  {y : C.outerBonds n hn Z Λ → G.lie}

namespace CubeTestParams

/-- **Every small extension is a gauge transform of a field of the ball** (Core `prop:free-data`,
"The orbit", by `lem:box-gauges`(ii)): the entry gauge takes a small extension of the outer field to
`e^{i(c + y)} V`, with `‖c‖₂` at most a multiple of `ℓ⁴ s`, `ℓ = 100 M`. -/
theorem exists_boxGauges_smul_eq_boxField (h : C.IsFreeDataRegion n hn Z Λ)
    (hV : V ∈ GField.extensions (C.bondsMeeting n hn Λ) V₀)
    (hs : C.PlaqSmallOn n hn Z s (P.boxField V 0 y))
    (hr : Real.sqrt N * (4 * ((100 * C.M : ℕ) : ℝ) ^ 2 * s) ≤ P.r)
    (ha : Real.sqrt #(C.bondsMeeting n hn Λ) *
      (Real.pi / 2 * (Real.sqrt N * (4 * ((100 * C.M : ℕ) : ℝ) ^ 2 * s))) ≤ a)
    {W : GField G (C.cellNum n)}
    (hW : W ∈ C.smallExtensions n hn Z Λ s (GField.vary _ y 1 V₀)) :
    ∃ u ∈ C.boxGauges n hn G Λ, ∃ c, ‖c‖ ≤ a ∧ u • W = P.boxField V c y := by
  obtain ⟨x₀, ℓv, hℓm, hℓ, hbox⟩ := h.exists_pointsIn_eq_box_le
  obtain ⟨u, hu, -⟩ := Scales.existsUnique_smul_eq_on_entryBonds (hℓm 0) hbox W
    (P.boxField V 0 y)
  have hext : W ∈ GField.extensions (C.bondsMeeting n hn Λ) (P.boxField V 0 y) := fun b hb ↦
    (hW.1 b hb).trans (boxField_mem_extensions hV b hb).symm
  let τ := Real.sqrt N * (4 * ((100 * C.M : ℕ) : ℝ) ^ 2 * s)
  -- the distance on the bonds which meet the box
  have hq (b) (hb : b ∈ C.bondsMeeting n hn Λ) :
      ‖(((u • W) b.1 b.2 * (P.boxField V 0 y b.1 b.2)⁻¹ : G.carrier) :
        (Matrix (Fin N) (Fin N) ℂ)ˣ) - (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ τ := by
    refine (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    refine Scales.hsDist_smul_le_of_eq_on_entryBonds hℓm hℓ hbox hext (fun x ν hν hx ↦ ?_) hu hb
    obtain ⟨z, hz, hzΛ⟩ := hx
    have hp := h.plaquette_mem_of_corner_mem (p := (x, 0, ν)) hν hz hzΛ
    exact ⟨hW.2 _ hp, hs _ hp⟩
  have hS {b} (hb : b ∈ C.freeBonds n hn Λ) : b ∈ C.bondsMeeting n hn Λ := (mem_sdiff.1 hb).1
  -- the two fields agree on the other bonds
  have hoff {b} (hb : b ∉ C.freeBonds n hn Λ) :
      (u • W) b.1 b.2 = P.boxField V 0 y b.1 b.2 := by
    by_cases hb' : b ∈ C.bondsMeeting n hn Λ
    · exact hu b (not_not.1 fun he ↦ hb (mem_sdiff.2 ⟨hb', he⟩))
    · exact (Scales.boxGauges_smul_of_notMem u.2 W hb').trans (hext b hb')
  -- the exponent on the bonds which are not in `𝗀_Λ`
  let c : LieSpace.L2 P.hG (C.freeBonds n hn Λ) := WithLp.toLp 2 fun b ↦
    logChart P.hG ((u • W) b.1.1 b.1.2 * (P.boxField V 0 y b.1.1 b.1.2)⁻¹)
  have hV₁ {b} (hb : b ∈ C.freeBonds n hn Λ) : P.boxField V 0 y b.1 b.2 = V b.1 b.2 := by
    rw [boxField, expField_apply, glueLie_of_mem hb]
    exact (congrArg (· * _) expChart_zero).trans (one_mul _)
  refine ⟨u, u.2, c, ?_, ?_⟩
  · have hc (b) : ‖c b‖ ≤ Real.pi / 2 * τ := by
      refine (hs_le_opNorm (NeZero.pos N) _).trans ?_
      exact (norm_val_logChart_le P.hG P.hr ((hq _ (hS b.2)).trans hr)).trans
        (mul_le_mul_of_nonneg_left (hq _ (hS b.2)) (by positivity))
    have hτ : 0 ≤ Real.pi / 2 * τ := by
      have hs₀ : 0 ≤ s := h.plaqSmallOn_nonneg hs
      positivity
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_) ha
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ b, ‖c b‖ ^ 2 ≤ ∑ _b : C.freeBonds n hn Λ, (Real.pi / 2 * τ) ^ 2 :=
          sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hc b) 2
      _ = #(C.freeBonds n hn Λ) * (Real.pi / 2 * τ) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ #(C.bondsMeeting n hn Λ) * (Real.pi / 2 * τ) ^ 2 := by
          gcongr
          exact sdiff_subset
  · funext μ x
    by_cases hb : (μ, x) ∈ C.freeBonds n hn Λ
    · rw [boxField, expField_apply, glueLie_of_mem hb]
      refine Eq.trans ?_ (congrArg (· * V μ x) (expChart_logChart P.hG P.hr
        ((hq _ (hS hb)).trans hr)).symm)
      exact (congrArg (_ * ·⁻¹ * V μ x) (hV₁ hb)).trans (inv_mul_cancel_right _ _) |>.symm
    · exact (hoff hb).trans ((boxField_apply_of_notMem (b := (μ, x)) hb).trans
        (boxField_apply_of_notMem (b := (μ, x)) hb).symm)

/-! ### The orbit -/

variable [CompactSpace G.carrier] {𝔱 : TransportRule G C.toScales} {W₀ : GField G (C.cellNum n)}

/-- **A minimum which represents all small extensions** (Core `prop:free-data`(i), "The orbit"): if
a gauge transformation of the box takes every small extension into a set `D` on which `W₀` is the
only minimum and the only critical point, and `W₀` is itself critical, then the critical small
extensions are the orbit of `W₀` and the minimal ones. -/
theorem freeCriticalSet_eq_boxOrbit {B₃ : ℝ}
    (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
    (hW₀ : W₀ ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V₀) {D : Set (GField G (C.cellNum n))}
    (hD : ∀ W ∈ C.smallExtensions n hn Z Λ s V₀, ∃ u ∈ C.boxGauges n hn G Λ, u • W ∈ D)
    (hmin : ∀ W ∈ D, P.freeAction 𝔱 n hn Z W₀ ≤ P.freeAction 𝔱 n hn Z W)
    (huniq : ∀ W ∈ D, (P.freeAction 𝔱 n hn Z W = P.freeAction 𝔱 n hn Z W₀ ∨
      GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) W) → W = W₀) :
    P.freeCriticalSet 𝔱 n hn Z Λ s V₀ = C.boxOrbit n hn G Λ W₀ ∧
      P.freeCriticalSet 𝔱 n hn Z Λ s V₀ = P.freeMinSet 𝔱 n hn Z Λ s V₀ := by
  have hle : ∀ W ∈ C.smallExtensions n hn Z Λ s V₀,
      P.freeAction 𝔱 n hn Z W₀ ≤ P.freeAction 𝔱 n hn Z W := fun W hW ↦ by
    obtain ⟨u, -, huD⟩ := hD W hW
    exact (hmin _ huD).trans_eq (freeAction_smul H u W)
  have horb : ∀ W, W ∈ C.smallExtensions n hn Z Λ s V₀ →
      (P.freeAction 𝔱 n hn Z W = P.freeAction 𝔱 n hn Z W₀ ∨
        GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) W) →
      W ∈ C.boxOrbit n hn G Λ W₀ := fun W hW hc ↦ by
    obtain ⟨u, hu, huD⟩ := hD W hW
    have e := huniq _ huD (hc.imp (freeAction_smul H u W).trans
      (GField.isCriticalOn_smul_iff (freeAction_smul H u)).2)
    exact Scales.mem_boxOrbit_iff.2 ⟨u⁻¹, inv_mem hu, by rw [← e, inv_smul_smul]⟩
  have hsub : C.boxOrbit n hn G Λ W₀ ⊆ P.freeCriticalSet 𝔱 n hn Z Λ s V₀ := fun W hW ↦ by
    obtain ⟨u, hu, rfl⟩ := Scales.mem_boxOrbit_iff.1 hW
    exact ⟨⟨Scales.smul_mem_extensions_of_mem_boxGauges hu hW₀.1.1,
      (Scales.plaqSmallOn_smul_iff u).2 hW₀.1.2⟩,
      (GField.isCriticalOn_smul_iff (freeAction_smul H u)).2 hW₀.2⟩
  have h₁ := Set.Subset.antisymm
    (fun W (hW : W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V₀) ↦ horb W hW.1 (.inr hW.2)) hsub
  refine ⟨h₁, Set.Subset.antisymm
    (fun W (hW : W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V₀) ↦ ⟨hW.1, ?_⟩)
    fun W (hW : W ∈ P.freeMinSet 𝔱 n hn Z Λ s V₀) ↦
      hsub (horb W hW.1 (.inl ((hW.2 hW₀.1).antisymm (hle W hW.1))))⟩
  obtain ⟨u, -, rfl⟩ := Scales.mem_boxOrbit_iff.1 (h₁ ▸ hW)
  exact fun W' hW' ↦ (freeAction_smul H u W₀).trans_le (hle W' hW')

/-- **A minimum with plaquettes smaller than `s` is critical** (Core `prop:free-data`(i)): the
least action is differentiable along the variations `e^{itA}`, which remain small extensions for
small `t`. -/
theorem IsFreeDataAction.isCriticalOn_of_isMinOn {m R₁ : ℕ} {α r Cg s' : ℝ}
    {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ}
    (h : P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V α r Cg Φ)
    {B : Fin 4 × Site (C.cellNum n) → LieSpace P.hG} (hB : ‖fun b ↦ LieSpace.val (B b)‖ < r)
    (hB₁ : ∀ b, ‖LieSpace.val (B b)‖ < 1 / 20) (hs : s' < s)
    (hW₀ : expField P.hG V B ∈ C.smallExtensions n hn Z Λ s' V₀)
    (hmin : IsMinOn (P.freeAction 𝔱 n hn Z) (C.smallExtensions n hn Z Λ s V₀)
      (expField P.hG V B)) :
    GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) (expField P.hG V B) := by
  intro A
  have hB₂ (b) : ‖LieSpace.val (B b)‖ < 1 / 10 := (hB₁ b).trans (by norm_num)
  have hd := h.hasDerivAt_freeAction_vary hB hB₂ (A := A) fun b ↦
    (differentiableAt_psi_smul_left _ ((hB₂ b).trans
      (by linarith [Real.log_two_gt_d9]))).hasDerivAt
  have hc : ContinuousAt (fun t : ℝ ↦ GField.vary _ A t (expField P.hG V B)) 0 :=
    ((GField.continuous_vary A).comp (continuous_id.prodMk continuous_const)).continuousAt
  let T : Finset (Site (C.cellNum n) × Fin 4 × Fin 4) := plaquettesIn ((C.cells n hn).pointsIn Z)
  have hplaq := hc.eventually_plaqDev_le (s := {p | p ∈ T}) T.finite_toSet
    (c := fun _ ↦ s) fun p hp ↦ by
      rw [GField.vary_zero]
      exact (hW₀.2 p hp).trans_lt hs
  have hloc : IsLocalMin (fun t : ℝ ↦ P.freeAction 𝔱 n hn Z
      (GField.vary _ A t (expField P.hG V B))) 0 := by
    filter_upwards [hplaq] with t ht
    rw [GField.vary_zero]
    exact hmin ⟨fun b hb ↦ (GField.vary_mem_extensions A t _ b hb).trans (hW₀.1 b hb), ht⟩
  rwa [hloc.hasDerivAt_eq_zero hd] at hd

end CubeTestParams

end CoreLean.WilsonLoop
