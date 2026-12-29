module

public import CoreLean.WilsonLoop.Core.SupportReach
public import CoreLean.WilsonLoop.Core.WalkFieldBackground

/-!
# The set `𝒳_Ω^{[4m]}` of a component

Core, `lem:component-weight`(i), the two statements on the set `X = 𝒳_Ω^{[4m_n]}`, `m_n = ⌊R_{n+1}/8⌋`, of a component `𝒳` of the closure of the complement of `Λ_{n+1}`:

* `HistoryTests.BoundaryChangeStep.exists_two_mul_dinf_le_of_mem_compRegion`: `X` lies within the distance `½ M R_{n+1} a_{n+1}` of `𝒳_Ω`.
* `HistoryTests.BoundaryChangeStep.distGE_compRegion_Ω`: `X` lies at a distance of at least `7 M R_{n+1} a_{n+1}` (in fact `15/2`) from the domain `Ω_{n+2}` of every label of the next order which extends the label.
* `CoreTerm.compWeightForm_congr_of_region`: the form `𝔨_𝒳`, with the walks which stay in `𝒳_Ω^{[2m_n]}`, is a function of the fields `V_{n+1}` and `V_n` on the bonds in `X` only.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

section Geometry

open HistoryTests
open Lattices Blocks SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **`𝒳_Ω^{[m]}` lies within the distance `½ M R_{n+1} a_{n+1}` of `𝒳_Ω`** (Core, `lem:component-weight`(i)), for `m ≤ ½ R_{n+1}`, in particular for `m = 4 ⌊R_{n+1}/8⌋`. -/
theorem HistoryTests.BoundaryChangeStep.exists_two_mul_dinf_le_of_mem_compRegion {m : ℕ} (hm : 2 * m ≤ C.R (n + 1)) {X : S.Comp} {x : Site C.size}
    (hx : x ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m (S.compCubes X))) :
    ∃ w ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _), (C.r (n + 1) hk).cubeOf w ∈ X ∧ 2 * Blocks.dinf x w ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
  classical
  obtain ⟨c, hc, hcx⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hx)
  obtain ⟨-, w₀, hw₀, hwX, hwc⟩ := Finset.mem_filter.1 hc
  obtain ⟨w, hw, hd⟩ := (C.pi (n + 1) hk).exists_cubeOf_eq_dinf_le hcx.symm
  -- the point `w` lies in the cube of `𝗋_{n+1}` of `w₀`
  have hr : (C.r (n + 1) hk).cubeOf w = (C.r (n + 1) hk).cubeOf w₀ := by
    rw [← CubeGrid.parent_cubeOf (C.pi_side_dvd_r hk) w, ← CubeGrid.parent_cubeOf (C.pi_side_dvd_r hk) w₀, hw, hwc]
  refine ⟨w, mem_unionSites.2 (hr ▸ mem_unionSites.1 hw₀), hr ▸ hwX, ?_⟩
  rw [C.pi_side] at hd
  calc 2 * Blocks.dinf x w ≤ 2 * (m * (C.M * C.L ^ (n + 1))) := Nat.mul_le_mul_left 2 hd
    _ = 2 * m * (C.M * C.L ^ (n + 1)) := by ring
    _ ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

/-- **`𝒳_Ω^{[m]}` lies at a distance of at least `7 M R_{n+1} a_{n+1}` from the domain `Ω_{n+2}` of every label of the next order which extends the label** (Core, `lem:component-weight`(i)), for `m ≤ ½ R_{n+1}` and a set
`𝒳` of cubes of `𝗋_{n+1}` outside `Λ_{n+1}`. -/
theorem HistoryTests.BoundaryChangeStep.distGE_compRegion_Ω {m : ℕ} (hm : 2 * m ≤ C.R (n + 1)) {X : S.Comp} (hX : Disjoint X σ.newΛ) {hk' : n + 1 < C.k}
    (σ' : (ℓ.step σ S.hLR).StepChoice hk') (hLR' : 27 < 8 * C.L * C.R (n + 1 + 1)) :
    DistGE (7 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m (S.compCubes X))) (((ℓ.step σ S.hLR).step σ' hLR').Ω (n + 2)) := by
  intro x hx y hy
  obtain ⟨w, -, hwX, hd⟩ := S.exists_two_mul_dinf_le_of_mem_compRegion hm hx
  have hwZ : w ∈ (ℓ.step σ S.hLR).Z (n + 1) := (Label.mem_step_Z σ S.hLR).2 fun h => Finset.disjoint_left.1 hX hwX (mem_unionSites.1 h)
  rw [show ((ℓ.step σ S.hLR).step σ' hLR').Ω (n + 2) = _ from (ℓ.step σ S.hLR).step_Ω_succ σ' hLR'] at hy
  have h1 := (ℓ.step σ S.hLR).distGE_Z_of_mem_newRegions σ'.region.2 y hy w hwZ
  have h2 : C.M * C.R (n + 1) * C.L ^ (n + 1) ≤ C.M * C.R (n + 1 + 1) * C.L ^ (n + 1 + 1) := by
    have h3 : C.R (n + 1) ≤ C.L * C.R (n + 1 + 1) := by
      unfold CubeSystem.R
      rw [← pow_succ']
      exact Nat.pow_le_pow_right C.L_pos (C.eR_le_succ (n + 1) hk')
    calc C.M * C.R (n + 1) * C.L ^ (n + 1) ≤ C.M * (C.L * C.R (n + 1 + 1)) * C.L ^ (n + 1) := by gcongr
      _ = _ := by ring
  have h4 := Blocks.dinf_triangle w x y
  have h5 := Blocks.dinf_comm w x
  have h7 := Blocks.dinf_comm w y
  have h6 : 8 * C.M * C.R (n + 1 + 1) * C.L ^ (n + 1 + 1) = 8 * (C.M * C.R (n + 1 + 1) * C.L ^ (n + 1 + 1)) := by ring
  omega

end Geometry

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests GaugeGroup GaugeGroup.LieSpace
open Lattices Blocks SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField WalkBridge WalkLocal PartitionUnity WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- The support of a walk which stays in `𝒳_Ω^{[m]}` lies in `𝒳_Ω^{[m + 1]}`. -/
theorem _root_.CoreLean.WilsonLoop.HistoryTests.BoundaryChangeStep.walkSupport_subset_compRegion {H : HistoryTests C G} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
    {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {m : ℕ} {X : S.Comp} {Xw : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))}
    (hX : Xw ⊆ S.compRegion m X) (hg : C.eM + n ≤ C.mT + C.k) :
    (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw ⊆ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter (m + 1) (S.compCubes X)) := by
  classical
  intro z hz
  obtain ⟨c, hc, hcz⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hz)
  obtain ⟨-, y, hy, rfl⟩ := Finset.mem_filter.1 hc
  obtain ⟨y', hy', he⟩ := hX hy
  obtain rfl := Site.cast_injective _ he
  obtain ⟨c, hc, hcy⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hy')
  have h1 := dinf_lt_of_near hcz
  have h4 : ((C.toScales.grid (C.eM + n) hg).side : ℕ) = C.M * C.L ^ n := by rw [Scales.grid_side, pow_add]; rfl
  have h5 : 3 * (C.M * C.L ^ n) ≤ C.M * C.L ^ (n + 1) := (Nat.mul_le_mul_right _ C.three_le_L).trans_eq (by ring)
  rw [h4] at h1
  exact mem_unionSites.2 (Cubes.mem_enlargeIter.2 ⟨c, hc, hcy.trans (near_of_dinf_le_mul_side (by rw [C.pi_side]; omega))⟩)

/-- **The field `U_ι` of a component reads the fields in `𝒳_Ω^{[m + 1]}` only**, for a walk which stays in `𝒳_Ω^{[m]}`. -/
theorem compWalkField_congr_of_region {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw}
    {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {m : ℕ} {V V' : GField G (C.cellNum (n + 1))} {φ φ' : f.Fields} {v v' : t.label.stepOutBonds Ω → G.carrier}
    (hV : ∀ b : Fin 4 × Site (C.cellNum (n + 1)),
      (C.cells (n + 1) hk).centre b.2 ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter (m + 1) ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter (m + 1) ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      V b.1 b.2 = V' b.1 b.2)
    (hVn : ∀ b : Fin 4 × Site (C.cellNum n),
      (C.cells n hk.le).centre b.2 ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter (m + 1) ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter (m + 1) ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      outAt f Ω φ v b.1 b.2 = outAt f Ω φ' v' b.1 b.2)
    {Xw : Set (Site (SequenceAverages.N0 (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)))} (hXw : Xw ⊆ outerRegion T Ω R Λ m X) :
    compWalkField T Ω R Λ X V φ v Xw = compWalkField T Ω R Λ X V' φ' v' Xw := by
  have hsub := (refStep T Ω R Λ).walkSupport_subset_compRegion hXw (C.eM_add_le hk)
  set Y := (stepLabel T Ω R Λ).toDomainSeq.walkSupport (C.eM_add_le hk) Xw with hYdef
  have hs := T.minimiserSetting
  have hPe : T.minimiserSetting.boundaryParams.eMc = eMc := congrArg CubeTestParams.eMc hs.cubeTest_eq
  have hPr : T.minimiserSetting.boundaryParams.r = r := congrArg CubeTestParams.r hs.cubeTest_eq
  have hPa₀ : T.minimiserSetting.boundaryParams.a₀v = K.a₀v := congrArg CubeTestParams.a₀v hs.cubeTest_eq
  have hPa₁ : T.minimiserSetting.boundaryParams.a₁v = K.a₁v := congrArg CubeTestParams.a₁v hs.cubeTest_eq
  have hPM : T.minimiserSetting.boundaryParams.M₁ = K.M₁ := congrArg CubeTestParams.M₁ hs.cubeTest_eq
  have hYu : (C.toScales.grid (C.eM + n) (C.eM_add_le hk)).IsUnion Y := isUnion_unionSites _
  have heMc : T.minimiserSetting.boundaryParams.eMc + 2 ≤ C.eM := (congrArg (· + 2) hPe).trans_le hs.eMc_add_two_le
  have hC3 := C.three_le_L
  have hKR := K.twentyOne_mul_le_R₂
  have hLL := hs.L_eq
  have hMc : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ T.minimiserSetting.boundaryParams.eMc := by
    have h1 := hs.R₂_mul_M₁_le
    rw [hLL] at h1
    rw [hPe, hLL]
    exact h1
  have hRM : 2 * C.L ≤ 27 * C.L ^ T.minimiserSetting.boundaryParams.eMc := by
    have h1 : C.L ≤ K.R₂ * C.L ^ K.eM₁ := (by omega : C.L ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    omega
  have hfit := hs.fits (R := 27) hs.eMc_le_eM (by norm_num) ((stepLabel T Ω R Λ).toDomainSeq)
  have hg : T.minimiserSetting.boundaryParams.eMc + (n + 1) ≤ C.mT + C.k := by
    have := C.eM_add_le hk
    omega
  obtain ⟨hWL, hWO, hΩ1, hM⟩ := hs.isMinimalOrbit.boundarySeq hLL (stepLabel T Ω R Λ).toDomainSeq (P := T.minimiserSetting.boundaryParams.toBoundaryNumbers)
    (hn := hk) hPr hPa₀ hPa₁ (K.M₁_pos.trans_eq hPM.symm) hs.eM₁_le hMc hfit.ten_mul_lt
    ((K.eM₁_le_of_mul_le (hLL ▸ hs.R₂_mul_M₁_le)).trans_eq hPe.symm)
    ((by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))) (hg := hg) (hYu.of_dvd (Scales.grid_side_dvd _ _ (by change T.minimiserSetting.boundaryParams.eMc + (n + 1) ≤ C.eM + n; omega))) hRM
  have hΩ2 : (stepLabel T Ω R Λ).toDomainSeq.Ω (n + 1 + 1) = ∅ := (stepLabel T Ω R Λ).Ω_of_lt _ (Nat.lt_succ_self _)
  have key : (stepLabel T Ω R Λ).toDomainSeq.transportedMinimiser T.minimiserSetting.boundaryParams.toBoundaryNumbers Y n hk
      (C.fill (n + 1) hk (nearSites T Ω R Λ X) V)
      (C.fill n hk.le ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) (outAt f Ω φ v)) =
      (stepLabel T Ω R Λ).toDomainSeq.transportedMinimiser T.minimiserSetting.boundaryParams.toBoundaryNumbers Y n hk
      (C.fill (n + 1) hk (nearSites T Ω R Λ X) V')
      (C.fill n hk.le ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) (outAt f Ω φ' v')) := by
    refine DomainSeq.transportedMinimiser_congr hRM hWL hWO hM (K.a₁v_pos.le.trans_eq hPa₁.symm) (K.a₀v_pos.le.trans_eq hPa₀.symm)
      (by
        change T.minimiserSetting.boundaryParams.a₀v ≤ regAvgSmallConst G T.minimiserSetting.boundaryParams.r C.L
        rw [hPa₀, hPr, hLL]
        exact K.a₀v_le_regAvgSmallConst)
      (hYu.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hΩ1 ?_ (fun b _ h1 h2 => ?_) fun b _ h1 h2 => ?_
    · exact Finset.subset_empty.1 ((DomainSeq.boundarySeq_Ω_subset _).trans hΩ2.subset)
    · unfold Scales.fill
      split_ifs
      exacts [hV b (hsub h1) (hsub h2), rfl]
    · unfold Scales.fill
      split_ifs
      exacts [hVn b (hsub h1) (hsub h2), rfl]
  unfold compWalkField
  rw [key]

variable {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr) (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n)

/-- **The form `𝔨_𝒳` is a function of the fields `V_{n+1}` and `V_n` on the bonds in `𝒳_Ω^{[m']}` only** (Core, `lem:component-weight`(i)), for the walks which stay in `𝒳_Ω^{[m]}`, `m < m'`; in the Core `m = 2m_n` and
`m' = 4m_n`, `m_n = ⌊R_{n+1}/8⌋ ≥ 1`. -/
theorem compWeightForm_congr_of_region {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {m m' : ℕ} (hm : m < m') {V V' : GField G (C.cellNum (n + 1))} {φ φ' : f.Fields}
    {v v' : t.label.stepOutBonds Ω → G.carrier}
    (hV : ∀ b : Fin 4 × Site (C.cellNum (n + 1)),
      (C.cells (n + 1) hk).centre b.2 ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m' ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m' ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      V b.1 b.2 = V' b.1 b.2)
    (hVn : ∀ b : Fin 4 × Site (C.cellNum n),
      (C.cells n hk.le).centre b.2 ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m' ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m' ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) →
      outAt f Ω φ v b.1 b.2 = outAt f Ω φ' v' b.1 b.2)
    {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG} (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) :
    compWeightForm A₀ hγr hSb m X V φ v A = compWeightForm A₀ hγr hSb m X V' φ' v' A' := by
  have hmono : (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter (m + 1) ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) ⊆
      (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m' ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X))) :=
    unionSites_mono (Cubes.enlargeIter_mono_left hm _)
  exact A₀.walkValue_congr hγr hSb (fun ι hι => compWalkField_congr_of_region (fun b h1 h2 => hV b (hmono h1) (hmono h2)) (fun b h1 h2 => hVn b (hmono h1) (hmono h2)) hι) (outerData_congr A₀ hA)

end CoreTerm

end WilsonLoop

end CoreLean

end
