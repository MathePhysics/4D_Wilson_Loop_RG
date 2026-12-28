module

public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.OldTests
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.StepInnerOuter
public import CoreLean.WilsonLoop.Core.TestFactorisation

@[expose] public section

/-!
# The regularity of the old data where the tests of a step pass

Where the tests of a step pass at a field `V_n`, the regularity of the data of the new sequence gives that of the data of the label with `V_n` on the layer
`n`: the plaquettes of the layer `n` of the old sequence with a corner in `Ω_{n+1}` are at most `2 ε_n`, by `lem:old-tests`(i) and the bound of the
plaquettes of a field at which the test of a cube passes (Core, `lem:old-tests`, `lem:step-term`). So the assertions of `lem:old-tests`(ii) hold at every
field at which the factors of the operation of the step do not vanish.

* `CubeTestParams.plaqDev_le_of_plaquetteTest_le`: the plaquettes of a field in `□^∼`, at every scale.
* `OldTestsConstants.Holds.oldTestsRegular_of_new`: the regularity of the old data.
-/

open Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The plaquettes in `□^∼` of a field at which the plaquette test of the cube `□` of `𝗌_j` is at most `a` are at most `2a`**, at every scale `j`. -/
theorem CubeTestParams.plaqDev_le_of_plaquetteTest_le {P : CubeTestParams C G} {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx} (hM₂ : P.eMc ≤ C.eM₂)
    (hM₁ : P.M₁ ≤ C.L ^ P.eMc) (hR : 20 ≤ C.R j) {V : GField G (C.cellNum j)} {a : ℝ} (ha : 0 ≤ a) (ha₀ : 0 ≤ P.a₀v)
    (hc : P.a₀v ≤ regAvgSmallConst G P.r C.L)
    (h : P.plaquetteTest j hj c V ≤ ENNReal.ofReal a) {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj c 1) : (plaqDev V p : ℝ) ≤ 2 * a := by
  obtain rfl | hj0 := eq_or_ne j 0
  · rw [P.plaquetteTest_zero] at h
    have h1 : fieldAverage C.toScales P.hr 0 (Nat.zero_le _) (V.cast C.cellNum_zero) = V := by
      funext μ x
      change ((V.cast C.cellNum_zero).cast C.cellNum_zero.symm) μ x = _
      rw [GField.cast_apply_eq, GField.cast_apply_eq]
      exact congrArg (V μ) (Site.cast_cast_symm _ _)
    have h2 := plaqDev_fieldAverage_zero_le (hr := P.hr) (S := C.toScales) (W := cubeSupport C 0 hj c 1) (V := V.cast C.cellNum_zero) (α := a)
      (fun x ν ρ hx => plaqDev_le_of_forall_mem_plaquettesIn ha (fun q hq => ?_) hx) p hp
    · rw [h1] at h2
      linarith only [h2, ha]
    · have h3 := (plaqDev_le_plaqTest (D := fun c => cubeSupport C 0 hj c 1) (i := c) hq).trans h
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff ha] at h3
  · rw [P.plaquetteTest_of_ne_zero hj0] at h
    exact plaqDev_le_of_cubeTest_le hM₂ hM₁ hR ha ha₀ hc h hp

/-- The data on the plaquettes of a layer read the domain of the layer and the data up to the layer. -/
theorem dataPlaqField_congr_seq {S : Scales} {r : ℝ} {hr : G.IsLogRadius r} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D D' : DomainSeq S e he R} {V V' : Data G S}
    {j : ℕ} (hj : j ≤ S.k) (hΩ : D.Ω j = D'.Ω j) (hV : ∀ i ≤ j, V i = V' i) : dataPlaqField hr D V j hj = dataPlaqField hr D' V' j hj := by
  cases j with
  | zero => exact hV 0 le_rfl
  | succ i => funext μ y; simp only [dataPlaqField, hΩ, hV i (Nat.le_succ i), hV (i + 1) le_rfl]

/-- **The regularity of the data of the label where the tests of the step pass** (Core, `lem:old-tests`(i), `lem:step-term`): it follows from the
regularity of the data of the new sequence. -/
theorem OldTestsConstants.Holds.oldTestsRegular_of_new {H : HistoryTests C G} {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ} (h : O.Holds H eM₁ R₂ B₃)
    {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
    {heM₁ : eM₁ ≤ C.mT + C.k} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ} (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc)
    (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L) : H.OldTestsRegular O ℓ σ hLR Vn V W ε where
  toOldTestsParams := hreg.toOldTestsParams
  isRegularData := fun j hj p hp hpW => by
    obtain ⟨hp0, ⟨x₀, hx₀, hx₀Ω⟩, hp1⟩ := ℓ.toDomainSeq.mem_layerPlaquettes.1 hp
    have hjn : j ≤ n := not_lt.1 fun hj' => by
      have h1 : x₀ ∈ ℓ.Ω j := hx₀Ω
      rw [ℓ.Ω_of_lt j hj'] at h1
      exact notMem_empty _ h1
    have hΩ : (ℓ.step σ hLR).toDomainSeq.Ω j = ℓ.toDomainSeq.Ω j := ℓ.step_Ω_of_ne σ hLR (by omega)
    have hd : dataPlaqField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq (Data.afterStep H.cubeTest.hr n hk V Vn) j hj =
        dataPlaqField H.cubeTest.hr ℓ.toDomainSeq (Function.update V n Vn) j hj :=
      dataPlaqField_congr_seq hj hΩ fun i hi => Data.afterStep_of_ne_succ (by omega)
    by_cases hout : ∀ x ∈ DomainSeq.plaqCornerSites j hj p, x ∉ (ℓ.step σ hLR).toDomainSeq.Ω (j + 1)
    · -- a plaquette of the layer `j` of the new sequence
      have h1 := hreg.isRegularData j hj p ((ℓ.step σ hLR).toDomainSeq.mem_layerPlaquettes.2 ⟨hp0, ⟨x₀, hx₀, hΩ ▸ hx₀Ω⟩, hout⟩) hpW
      rwa [hd] at h1
    -- a plaquette of the layer `n` with a corner `x` in `Ω_{n+1}`
    push Not at hout
    obtain ⟨x, hx, hxΩ⟩ := hout
    obtain rfl : j = n := by
      by_contra hne
      have h1 : (ℓ.step σ hLR).Ω (j + 1) = ℓ.Ω (j + 1) := ℓ.step_Ω_of_ne σ hLR (by omega)
      have h2 : x ∈ (ℓ.step σ hLR).Ω (j + 1) := hxΩ
      rw [h1] at h2
      exact hp1 x hx h2
    have hxΩ' : x ∈ (C.r (j + 1) hk).unionSites (σ.region : Finset _) := ℓ.step_Ω_succ σ hLR ▸ hxΩ
    have hxE := mem_unionSites.2 (subset_enlarge _ (mem_unionSites.1 hxΩ'))
    have hEU : (C.s j hj).IsUnion ((C.r (j + 1) hk).unionSites (enlarge (σ.region : Finset _))) :=
      (isUnion_unionSites _).of_dvd (CubeSystem.s_side_dvd_r_of_le j.le_succ hk)
    have hεR : H.ε j = ENNReal.ofReal (H.ε j).toReal := (ENNReal.ofReal_toReal hnum.ε_ne_top).symm
    have hR20 : 20 ≤ C.R j := (by norm_num : 20 ≤ 50).trans (hnum.fifty_le_R.trans (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le j hk)))
    -- the corners lie in `□^∼` for the cube `□` of `x`
    have hdist : ∀ y ∈ DomainSeq.plaqCornerSites j hj p, Blocks.dinf x y ≤ C.L ^ j := fun y hy => by
      have hex : ∀ z ∈ DomainSeq.plaqCornerSites j hj p, ∃ u, z = (C.cells j hj).centre u := fun z hz => by
        simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨u, rfl⟩ := hex x hx
      obtain ⟨v, rfl⟩ := hex y hy
      have h1 := DomainSeq.touch_of_mem_plaqCornerSites (ne_of_lt hp0) hx hy
      exact (Scales.dinf_centre_cells hj u v).trans_le ((Nat.mul_le_mul_left _ h1).trans_eq (mul_one _))
    have hM₂R : C.L ^ j ≤ C.M₂ * C.R j * C.L ^ j := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (by omega))
    have hcor : DomainSeq.plaqCornerSites j hj p ⊆ cubeSupport C j hj ((C.s j hj).cubeOf x) 1 := fun y hy => by
      by_contra hn
      have h1 := distGE_unionSites_enlargeIter (C.m j hj) (refine (C.m j hj) (C.s j hj) {(C.s j hj).cubeOf x}) 0 1 x
        (sites_subset_cubeSupport j hj _ 0 (mem_sites_cubeOf x)) y (mem_compl.2 hn)
      have h2 := hdist y hy
      have h3 : 0 < C.L ^ j := pow_pos C.L_pos _
      rw [C.m_side, one_mul] at h1
      omega
    have hcorΩ : DomainSeq.plaqCornerSites j hj p ⊆ ℓ.toDomainSeq.Ω j := fun y hy => by
      obtain ⟨P, -, Q, -, hPQ⟩ := Label.mem_newRegions.1 σ.region.2
      refine ℓ.Λ_subset_Ω j (ℓ.unionSites_enlarge_newΩ_subset_Λ hk (P := P) (Q := Q) ?_)
      rw [hPQ]
      refine mem_unionSites.2 (mem_enlarge.2 ⟨_, mem_unionSites.1 hxΩ', CubeGrid.near_of_dinf_le_mul_side ?_⟩)
      have h1 : (C.cells j hj).side ∣ (C.r (j + 1) hk).side := (Scales.cells_side_dvd_cells hj hk j.le_succ).trans (C.cells_side_dvd_r hk)
      rw [one_mul]
      exact (hdist y hy).trans ((C.cells_side j hj).symm.trans_le (Nat.le_of_dvd (C.r (j + 1) hk).side_pos h1))
    have h2 := CubeTestParams.plaqDev_le_of_plaquetteTest_le (hnum.eMc_le_eM₂) hM₁ hR20 ENNReal.toReal_nonneg ha₀ hc
      ((h.plaquetteTest_le j hk ℓ σ Vn hnum hT _ (mem_inner.2 (hEU x hxE))).trans_eq hεR) hcor
    rw [plaqDev_dataPlaqField_of_subset _ _ _ hj hcorΩ, Function.update_self]
    refine h2.trans ?_
    have h3 : (H.ε j).toReal ≤ ε := by
      have h4 := hreg.ε_le
      rw [hεR] at h4
      exact (ENNReal.ofReal_le_ofReal_iff'.1 h4).resolve_right fun h5 => absurd hnum.ε_pos (by rw [hεR, ENNReal.ofReal_eq_zero.2 h5]; exact lt_irrefl _)
    have h5 : (1 : ℝ) ≤ C.L ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
    have h6 : 0 ≤ ε := ENNReal.toReal_nonneg.trans h3
    have h7 : (1 : ℝ) ≤ C.L ^ 2 * (1 + H.κs) := one_le_mul_of_one_le_of_one_le h5 (by linarith only [hnum.κs_pos])
    have h8 := mul_le_mul_of_nonneg_right h7 h6
    unfold HistoryTests.newDataConstant
    linarith only [h3, h8]

end WilsonLoop

end CoreLean

end
