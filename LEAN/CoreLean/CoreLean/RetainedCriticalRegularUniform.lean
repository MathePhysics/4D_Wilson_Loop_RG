module

public import CoreLean.RetainedSupportedCriticalObservation
public import CoreLean.RetainedCriticalRegularObservationField
public import CoreLean.RetainedCriticalRegularObservation
public import CoreLean.RetainedCriticalRegularInnerData

@[expose] public section

/-! Uniform critical regularity in the physical variational problem. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths LatticeKappa SeqDom SequenceAverages SequenceIndex RetainedGauge
  RelativeAverage MultiscaleAverages RetainedRegionalRegularAverages RetainedStraddlingRegularity
  RetainedInteriorStraddling SFBounds BlockHolonomies Metric WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- A four-spacing collar at the first domain contains the averaging
regions of every positive prescribed row. -/
private theorem critical_regular_average_mem_on (S : SeqDom) (hG : G.LieInput)
    (U : Cfg[S]) (Z : Set Torus[S]) {cReg α : ℝ}
    (hRegional : RegionalAveragesAt G (hS S) cReg) (hU : IsGField G U)
    (hReg : RetainedBaseFieldBounds hG (S.ef ⁻¹' Z) U α) (hα : 0 ≤ α) (hSmall : (S.L : ℝ)^2 * α ≤ cReg)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hZ : ∀ x y, y ∈ S.Ω 1 → dist x y ≤ 4 * sp S.L S.k 1 → x ∈ Z)
    {j : ℕ} (hj : j ≤ S.k) (x : Site (nn (hS S) S.mT S.k j)) (i : Fin 4)
    (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ i) ∈ S.Ω j) :
    averaged S U j i x ∈ G.carrier := by
  cases j with
  | zero => exact hU i x
  | succ j =>
    have hj' : j < S.k := hj
    let a := sp S.L S.k (j + 1)
    have ha : 0 < a := Lattices.sp_pos S.Lpos _
    obtain ⟨y, hy, hNear⟩ : ∃ y ∈ S.Ω (j + 1), dist (levelPoint S (j + 1) x) y ≤ a := by
      rcases hIn with hi | hi
      · exact ⟨_, hi, by rw [dist_self]; exact ha.le⟩
      · refine ⟨_, hi, ?_⟩
        rw [levelPoint_step S hj, ← SFBounds.bend_eq_step]
        exact S.dist_bend (j + 1) (levelPoint S (j + 1) x) i
    have hRegion (v : Fin 4 → ℤ) (hv : RelativeAverage.Rg (hS S) (j + 1) i 0 v) :
        parentRegionSite S j x v ∈ (S.ef ⁻¹' Z) ∩ S.toDomSeq.Ω j := by
      let q := S.ef (parentRegionSite S j x v)
      have hDist := (dist_triangle q (levelPoint S (j + 1) x) y).trans
        (add_le_add (parentRegionSite_distance S hj' i x v hv) hNear)
      have hThree : dist q y ≤ 3 * a := by linarith only [hDist, ha]
      have hDomain : q ∈ S.Ω j := S.layer_bonds_i_four hRM hj hy hThree
      refine ⟨?_, S.mem_toDomSeq_Ω.mpr hDomain⟩
      by_cases h₀ : j = 0
      · subst j
        exact hZ q y hy (hThree.trans (mul_le_mul_of_nonneg_right (by norm_num) ha.le))
      · exact hZ q q (S.Ω_anti (by omega : 1 ≤ j) hDomain)
          (by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 1).le)
    exact (retained_parent_region_regular_at_scale_of_local_plaquettes S hG U hRegional hU hα hSmall
      hj' x i le_rfl ((S.ef ⁻¹' Z) ∩ S.toDomSeq.Ω j) hRegion
      (fun i k x _ hx => (hReg j hj'.le).1 i k x hx)).1

/-- The quantitative observation argument uses the plaquettes, currents and
prescribed rows read from the region containing its observation balls. -/
theorem retained_critical_plaquette_improvement_at_least (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {cb CJ : ℝ} (hcb : 0 < cb) (hCJ : 0 ≤ CJ) :
    ∃ mMin : ℕ, ∀ m₁ R₁ : ℕ, mMin ≤ m₁ →
    ∃ (Ra : ℕ) (cLC B' : ℝ),
      let BLC := 2 * (1 + CJ) * B'
      R₁ ≤ Ra ∧ 4 * R.L ≤ Ra ∧ 0 < cLC ∧ cLC ≤ cb ∧ 1 ≤ B' ∧ 1 ≤ BLC ∧
      ∀ (S : SeqDom), S.L = R.L → S.mM = m₁ → Ra ≤ S.R →
      ∀ (Z : Set Torus[S]), RetainedSupportWideCollar S m₁ Ra Z →
      ∀ (U : Cfg[S]), IsGField G U → CriticalField S hG U →
      ∀ ε₁ : ℝ, 0 ≤ ε₁ → BLC * ε₁ ≤ cLC → RegularDataOn S Z (layerData S U) ε₁ →
      (∀ i k x, i ≠ k → PlaqIn (S.ef ⁻¹' Z) i k x →
        (∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1) →
        hs ((plaq U i k x : Mat) - 1) ≤ ε₁) →
      ∀ α : ℝ, 0 ≤ α → α ≤ cLC → RetainedBaseFieldBounds hG (S.ef ⁻¹' Z) U α →
      ∀ j ≤ S.k, PlaqBoundHS U ((S.ef ⁻¹' Z) ∩ S.toDomSeq.Ω j)
        (max (2 * B' * ε₁) (α / (2 * (1 + CJ))) * (a0 S / sp S.L S.k j)^2) := by

  let L := R.L
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h, L]; have := R.three_le_L; omega
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < R.L by have := R.three_le_L; omega)
  have hL₀ : 0 < (L : ℝ) := zero_lt_one.trans hL
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨Mflat, Rflat, ϱ, c₅, B₂, a₄, B_H, C₆, a₅, B₅, θb, C₅, hMflat, _, hϱ, hc₅, hB₂, ha₄,
    hBH, hC₆, ha₅, hB₅, hθb, hC₅, hFlat⟩ := critical_regular_flat_solution_settings R G hG hGc hconn
  obtain ⟨cOld, cData, cField, hcOld, hcData, hcField, hField⟩ :=
    critical_regular_observation_field_on G hG hGc hconn L R.three_le_L
  obtain ⟨cRep, hcRep, hEstimate⟩ := critical_regular_observation_estimate G hG hGc h hh
  obtain ⟨cAx, hcAx, hInnerEstimate⟩ := critical_regular_inner_data_on G hGc L R.three_le_L
  obtain ⟨cReg, hcReg, hReg⟩ := retained_regional_regular_averages G hGc h hh
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (Mflat : ℝ) hL
  let mMin := max 1 m₀
  refine ⟨mMin, ?_⟩
  intro m₁ R₁ hm₁
  let M := L ^ m₁
  have hM : Mflat ≤ M := by
    apply le_of_lt
    exact_mod_cast hm₀.trans_le (pow_le_pow_right₀ hL.le ((le_max_right _ _).trans hm₁))
  obtain ⟨Raux, hRAux⟩ := exists_nat_gt (max (Rflat : ℝ) (max ϱ (3 * (L : ℝ))))
  have hRflat : Rflat ≤ Raux := by exact_mod_cast (le_max_left _ _).trans hRAux.le
  have hRϱ : ϱ ≤ (Raux : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hRAux.le
  have hRaux : 3 * L ≤ Raux := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hRAux.le
  let θ := θb / 2
  have hθ : 0 < θ := half_pos hθb
  let K : ℝ := 480 * L
  let KH := max 1 (B_H * K / Real.exp (-θ * (12 * L)))
  have hKH : 1 ≤ KH := le_max_left _ _
  let Cs := max 1 (4 * (59 * Real.sqrt N))
  have hCs : 1 ≤ Cs := le_max_left _ _
  let Cax : ℝ := 59 * Real.sqrt N
  have hCax : 0 ≤ Cax := by dsimp [Cax]; positivity
  obtain ⟨rNear, hrNear, hr⟩ := critical_regular_exterior_radius (θ := θ)
    (A := 10 * KH * Cs * (L : ℝ)^2) (ε := 1 / (8 * (1 + CJ))) hθ
    (by positivity) (by positivity)
  let q := rNear + 4
  let rBig := criticalRegularTopRadius M Raux q
  let D : ℝ := (rBig : ℝ) + 3
  let K₁ : ℝ := 3 * Real.sqrt N * (2 * rBig + 5) * (2 * (L : ℝ)^2)
  let B' := 10 * KH * (Cax * (L : ℝ)^2 + 2 * K₁) + K₁ + 1
  let BLC := 2 * (1 + CJ) * B'
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hB' : 1 ≤ B' := by
    dsimp only [B']
    exact le_add_of_nonneg_left (by positivity)
  have hBLC : 1 ≤ BLC := by
    unfold BLC
    have h := one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + CJ by linarith) hB'
    nlinarith only [h]
  have hBε (ε : ℝ) (hε : 0 ≤ ε) : ε ≤ BLC * ε := le_mul_of_one_le_left hε hBLC
  obtain ⟨mPeriod, hmPeriod⟩ := pow_unbounded_of_one_lt (2 * (rBig : ℝ) + 5) hL
  obtain ⟨Ra, hRa⟩ := exists_nat_gt (max (R₁ : ℝ) (((L : ℝ) + 1) * (D + 5)))
  have hRa₀ : R₁ ≤ Ra := by exact_mod_cast ((le_max_left _ _).trans hRa.le)
  have hRa₁ : ((L : ℝ) + 1) * (D + 5) ≤ (Ra : ℝ) := (le_max_right _ _).trans hRa.le
  let aOld := min cOld (cReg / (L : ℝ)^2)
  have haOld : 0 < aOld := lt_min hcOld (div_pos hcReg (sq_pos_of_pos hL₀))
  obtain ⟨cLC, hcLC, hLC, hCut⟩ := critical_regular_observation_cutoff (L := L) (M := M) (N := N)
    (B := B_H) (C₆ := C₆) (C₅ := C₅) (B₂ := B₂) (cOld := aOld) (cData := cData)
    (cAx := cAx) (cField := cField) (cRep := cRep) (cb := cb) (Cs := Cs) (Cax := Cax)
    (K₁ := K₁) (KH := KH) (CJ := CJ) ha₄ ha₅ hc₅ haOld hcData hcAx hcField hcRep hcb
  have hR₄ : 4 * L ≤ Ra := by
    have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
    have h := mul_le_mul_of_nonneg_left (show 5 ≤ D + 5 by linarith only [hD₀])
      (show 0 ≤ (L : ℝ) + 1 by positivity)
    exact_mod_cast (show 4 * (L : ℝ) ≤ (Ra : ℝ) from by
      linarith only [h.trans hRa₁, Nat.cast_nonneg (α := ℝ) L])
  refine ⟨Ra, cLC, B', hRa₀, hR₄, hcLC, hLC, hB', hBLC, ?_⟩
  intro S hSL hSM hRaS Z hZ U hU hCritical ε₁ hε₁ hε₁Cut hData hExterior
  have hSeparation : ((S.L : ℝ) + 1) * (D + 5) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h : Ra ≤ S.R * S.L ^ S.mM := hRaS.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    exact (by simpa only [hSL] using hRa₁ : ((S.L : ℝ) + 1) * (D + 5) ≤ Ra).trans (by exact_mod_cast h)
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have hd : 5 ≤ D + 5 := le_add_of_nonneg_left (by dsimp only [D]; positivity)
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ (S.L : ℝ) + 1 by positivity)
    exact_mod_cast (show 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) from by
      linarith only [h.trans hSeparation, Nat.cast_nonneg (α := ℝ) S.L])
  have hRadiusBudget : D + 5 ≤ (Ra : ℝ) * (S.L : ℝ)^m₁ := by
    have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
    have h₁ : D + 5 ≤ (Ra : ℝ) :=
      (le_mul_of_one_le_left (by linarith only [hD₀]) (le_add_of_nonneg_left (Nat.cast_nonneg L))).trans hRa₁
    exact h₁.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by exact_mod_cast S.Lpos)))
  have hSupport (x y : Torus[S]) (hy : y ∈ S.Ω 1)
      (hxy : dist x y ≤ 4 * sp S.L S.k 1) : x ∈ Z := by
    by_contra hOut
    have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
    have h : 4 ≤ (Ra : ℝ) * (S.L : ℝ)^m₁ := by linarith only [hRadiusBudget, hD₀]
    exact (hZ x hOut y hy).not_ge (hxy.trans (mul_le_mul_of_nonneg_right h (Lattices.sp_pos S.Lpos _).le))
  intro α hα hαCut hUα
  let εp := max (2 * B' * ε₁) (α / (2 * (1 + CJ)))
  have hεp : ε₁ ≤ εp := (le_mul_of_one_le_left hε₁ (by linarith only [hB'])).trans (le_max_left _ _)
  have hεp₀ : 0 ≤ εp := hε₁.trans hεp
  by_cases hα₀ : α = 0
  · subst α
    intro j hj i k x hx
    by_cases hik : i = k
    · subst k
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      exact mul_nonneg hεp₀ (sq_nonneg _)
    · exact ((hUα j hj).1 i k x hx).trans (mul_le_mul_of_nonneg_right hεp₀ (sq_nonneg _))
  have hαPos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα₀)
  have hεCut : ε₁ ≤ cLC := (hBε ε₁ hε₁).trans hε₁Cut
  obtain ⟨hOld', hData', hAx', hField', hRep₁, hRep₂, hLandau', hSmall, hXa, hXC, hXc, hεpCut⟩ :=
    hCut α ε₁ hα hαCut hε₁ hεCut
  have hReg' : (S.L : ℝ)^2 * α ≤ cReg := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hL₀)).1 (hOld'.trans (min_le_right _ _))
  have hDataReal (c : LBond S) : layerData S U c ∈ G.carrier := by
    let j := c.scale
    let i := c.val.2.2
    let x := crd S j c.val.2.1
    have hj : j ≤ S.k := c.property.1
    have hx : levelPoint S j x = c.val.2.1 := levelPoint_crd S hj c.property.2.1
    have hEnd : levelPoint S j (x + unit _ i) = c.val.2.1 + step S j i := by
      rw [levelPoint_step S hj, hx]
    exact critical_regular_average_mem_on S hG U Z
      ((show hS S = h by rw [hS, hSL]).symm ▸ hReg) hU hUα hα hReg' hRM hSupport hj x i
      (by rw [hx, hEnd]; exact c.property.2.2.1)
  refine critical_regular_local_plaquettes_from_observations S U hExterior
    (by dsimp [D]; positivity) hεp₀ hεp hSeparation ?_
  intro i k x hik m p hTouch hObs
  obtain ⟨hm, hCorners, _, y, hy, _, t, ht, ht₀, htk, z, hz, _, hp, hBall⟩ := hObs
  have hBallZ := critical_regular_observation_ball_in_support S m₁ Ra hZ
    (by linarith only [hRadiusBudget] : D + 3 ≤ (Ra : ℝ) * (S.L : ℝ)^m₁) hTouch ht₀ z hp hBall
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, (Nat.sub_add_cancel ht₀).symm⟩
  let t := n + 1
  let c₀ : CoverSite := fun i => (crd S t z i).val
  let z₀ : CoverSite := (S.L : ℤ)^t • c₀
  have hZ : S.ef (reduceCover (SequenceAverages.N0 S) z₀) = z := by
    rw [← critical_regular_cover_top_point S htk]
    have h : reduceCover (nn (hS S) S.mT S.k t) c₀ = crd S t z := by
      funext i
      simp [c₀, reduceCover]
    rw [h, levelPoint_crd S htk hz]
  let width := S.L ^ (S.mM + t)
  let margin := 2 * (Raux + 3) * width
  let B := criticalRegularObservationBox z₀ width q
  let P := B.fineSites width margin
  have hRadius := critical_regular_observation_box_top_bound S z₀ t Raux q
  have hRBig : criticalRegularTopRadius (S.L ^ S.mM) Raux q = rBig := by rw [hSL, hSM]
  have hRBig' : ((q + 2) + 2 * (Raux + 3)) * S.L ^ S.mM = rBig := hRBig
  have hFits : (((q : ℝ) + 2) * width + margin) * a0 S ≤ (D + 2) * sp S.L S.k t := by
    have h := hRadius.1
    change (((q : ℝ) + 2) * width + margin) * a0 S =
      (criticalRegularTopRadius (S.L ^ S.mM) Raux q : ℝ) * sp S.L S.k t at h
    rw [h, hRBig]
    exact mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (Lattices.sp_pos S.Lpos _).le
  have hCoverZ (x : CoverSite) (hx : x ∈ P) : reduceCover (SequenceAverages.N0 S) x ∈ S.ef ⁻¹' Z :=
    critical_regular_observation_box_subset S z₀ (pow_pos S.Lpos _) margin t D Z
      hFits (hZ.symm ▸ hBallZ) x hx
  obtain ⟨T, hLST, hkST, hmST, hmT, hTM, hTR, htT, hLarge, hEmpty, hInj, hRoom, hFirst,
    hTerminal, hBallT, hInner⟩ := critical_regular_observation_auxiliary_domain S z₀ t Raux q mPeriod
      (Nat.succ_pos n) htk (by rw [hSL]; exact hRaux) (by dsimp [q]; omega) D
      hFits (hZ.symm ▸ hBall)
  let red := criticalRegularSequenceReduction S T hLST hkST hmST
  have hTL : T.L = L := hLST.symm.trans hSL
  have hM1 : 1 ≤ T.mM := (le_max_left _ _).trans (hm₁.trans_eq (hTM.trans hSM).symm)
  have hM' : T.L ^ T.mM = M := by rw [hTL, hTM, hSM]
  have hTRMNat : Raux ≤ T.R * T.L ^ T.mM := by rw [hTR]; exact Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _)
  have hTRM : 2 * T.L ≤ T.R * T.L ^ T.mM := calc
    2 * T.L ≤ Raux := by rw [hTL]; omega
    _ ≤ _ := hTRMNat
  have hDim := critical_regular_observation_level_size T hM1 hLarge
  have hBasePeriod : 2 * rBig + 5 < nn (hS T) T.mT T.k t := by
    have hP : 2 * rBig + 5 < L ^ mPeriod := by exact_mod_cast hmPeriod
    rw [nn, ← L_eq T, hTL]
    exact hP.trans_le ((Nat.pow_le_pow_right R.Lpos (hmT.trans (Nat.le_add_right _ _))).trans
      (Nat.le_mul_of_pos_left _ (by norm_num)))
  have hRoomSize : (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2 := by
    have hWidth : ((T.L : ℝ)^t) ≤ width := by
      rw [← hLST]
      exact_mod_cast Nat.pow_le_pow_right S.Lpos (Nat.le_add_left _ _)
    have hP : 1 ≤ (T.L : ℝ)^t := one_le_pow₀ (by rw [hTL]; exact hL.le)
    have hR : (4 : ℝ) ≤ (Raux : ℝ) + 3 := by
      exact_mod_cast (by omega : 4 ≤ Raux + 3)
    have hM₂ := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) width)
    dsimp only [margin]
    push_cast
    nlinarith only [hWidth, hP, hM₂]
  let δ := K₁ * ε₁
  let β := Cs * (L : ℝ)^2 * α + δ
  let κ := (Cax * (L : ℝ)^2 + K₁) * ε₁
  let α' := α + (4 + 24 * (N : ℝ)) * β
  have hδ : 0 ≤ δ := mul_nonneg hK₁ hε₁
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hαPos' : 0 < α' := by dsimp only [α']; positivity
  have hαLe : α ≤ α' := le_add_of_nonneg_right (mul_nonneg (by positivity) hβ)
  have hβEq : Cs * ((L : ℝ)^2 * α) + δ = β := by dsimp only [β]; ring
  have hδEq : δ = 3 * Real.sqrt N * (2 * rBig + 5) * (2 * (L : ℝ)^2 * ε₁) := by
    dsimp only [δ, K₁]
    ring
  have hCoords (v : CoverSite) (hv : v ∈ P) (d : Fin 4) :
      |v d - (((T.L : ℤ)^t) • c₀) d| ≤ (rBig * T.L ^ t : ℕ) := by
    rw [← hLST, ← hRBig]
    exact hRadius.2 v hv d
  obtain ⟨w, hw, hAxial, hTop, hRegular, hCriticalW, hAxialW, hLayer, hLayerEq, hRows⟩ :=
    hField S T hSL hLST hkST hmST (by omega) hTRM hDim n rBig c₀ htT U α ε₁ α' hDataReal
      hα (hOld'.trans (min_le_left _ _)) hε₁ hData' hU Z hUα hData hCritical
      B width margin (hZ.symm ▸ hBall) (hZ.symm ▸ hBallZ) hBasePeriod hCoords hCoverZ hEmpty hFirst hTerminal hRoomSize hInj hRoom
      hαLe
      (by rw [← hδEq, hβEq]; dsimp only [α']; nlinarith only [hβ, hα,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hβ])
      (by rw [← hδEq, hβEq]; dsimp only [α']; linarith only [hβ, hα]) hField'
  rw [← hδEq] at hTop
  rw [← hδEq, hβEq] at hLayer
  let W := gaugedCoverExtension P (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
  obtain ⟨hChart, hLand⟩ := hFlat T hTL (hM'.symm ▸ hM) (hTR.symm ▸ hRflat)
    (hRϱ.trans (by exact_mod_cast hTRMNat)) hLarge
  obtain ⟨d, hSol, hEst, hLift, hC₅eq⟩ := hChart
  have hLandau := hLand W α' β hαPos' hβ hRegular hAxialW (fun c => (hLayer c).2)
    (by rw [← Nat.cast_pow, hM']; exact hLandau')
  have hZ' : S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^(n + 1) • c₀)) = z := hZ
  have hSmallRows := hInnerEstimate S T hSL hLST hkST hmST hTM.symm U w hw ε₁ δ hε₁ hδ hAx'
    Z hData hDataReal n Raux q rNear c₀ htT (by dsimp [q]; omega)
    hEmpty hInj hInner (fun p hp => (hBall (by simpa only [hRBig', hZ'] using hp)).1)
    (by simpa only [hRBig', hZ'] using hBallZ)
    (by simpa only [hRBig'] using hAxial n (Nat.lt_succ_self n))
    (by simpa only [hRBig'] using hTop) hLayerEq
  have hNear := critical_regular_inner_constraint_reads T hEmpty W
    (reduceCover (SequenceAverages.N0 T) z₀) rNear κ
    (fun b hb hb' => (hSmallRows b hb hb').trans_eq (by dsimp only [κ, Cax, δ]; ring))
  have hxNear : dist (S.ef x) (S.ef (reduceCover (SequenceAverages.N0 S) z₀)) ≤ sp S.L S.k t := by
    rw [hZ]
    exact Metric.mem_closedBall.mp (hp ⟨(false, false), by simp [dataCorner, levelPoint, SeqDom.ef]⟩)
  have hxP : PlaqIn (S.ef ⁻¹' S.Ω m) i k x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [dataCorner, levelPoint, SeqDom.ef] using hCorners ⟨(false, false), rfl⟩
    · simpa [dataCorner, levelPoint, SeqDom.ef] using hCorners ⟨(true, false), rfl⟩
    · simpa [dataCorner, levelPoint, SeqDom.ef] using hCorners ⟨(false, true), rfl⟩
    · simpa [dataCorner, levelPoint, SeqDom.ef] using hCorners ⟨(true, true), rfl⟩
  obtain ⟨p, hp, hPlaq, hStencil⟩ :=
    critical_regular_observation_plaquette_stencil S T hLST hkST z₀ m t q (Nat.succ_pos n)
      ht htT (by dsimp [q]; omega) x i k hxNear hxP hInner hBallT
  have hPlaq' : CoverPlaqIn P i k p := by
    have hB := B.fineSites_mono_margin width (Nat.zero_le margin)
    exact ⟨hB hPlaq.1, hB hPlaq.2.1, hB hPlaq.2.2.1, hB hPlaq.2.2.2⟩
  rw [← hp]
  have hBound := hEstimate S T (by rw [hS, hTL]) hLST.symm hkST.symm hDim hTRM U P w hw
    (hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))) a₄ B_H C₆ a₅ B₅ C₅ α' B₂ θb θ d
    hSol hEst hLift hC₅eq hBH.le (zero_le_one.trans hC₆) hC₅ hθ.le le_rfl
    (reduceCover (SequenceAverages.N0 T) z₀) t rNear i k p hPlaq' m Cs Cax K₁ CJ α ε₁ hCs hCax hK₁
    hCJ hα hε₁ hEmpty (by simpa only [hTL, δ, β] using hLayer)
    (by simpa only [hTL, κ] using hNear)
    (by simpa only [hTL] using hRep₁) (by simpa only [hTL] using hRep₂)
    (by simpa only [hTL, β, δ] using hLandau)
    (by simpa only [hTL, α', β, δ] using hSmall) hCriticalW hComplex hRows
    (by simpa only [hTL] using hXa) (by simpa only [hTL] using hXC)
    (by rw [hTL]; linear_combination hr)
    (by simpa only [hTL] using hXc) (by simpa only [hTL] using hεpCut) hStencil
  simpa only [hTL, B', εp] using hBound
/-- The physical regularity improvement on every sufficiently large common grid. -/
theorem retained_critical_regular_at_least (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mMin : ℕ, ∀ m₁ R₁ : ℕ, mMin ≤ m₁ → RetainedCriticalRegularTheorem hG R.L m₁ R₁ := by
  obtain ⟨cb, CJ, hcb, hCJ, hStep⟩ := retained_critical_regular_step_from_plaquettes hG hGc R.L R.three_le_L
  obtain ⟨mMin, h⟩ := retained_critical_plaquette_improvement_at_least R hG hGc hconn hcb hCJ
  refine ⟨mMin, ?_⟩
  intro m₁ R₁ hm
  obtain ⟨Ra, cLC, B', hRa, hRaL, hcLC, hLC, hB', hBLC, hP⟩ := h m₁ R₁ hm
  let BLC := 2 * (1 + CJ) * B'
  refine ⟨Ra, cLC, BLC, hRa, hcLC, hBLC, ?_⟩
  intro S hSL hSM hRaS U V ε₀ ε₁ hε₀ hε₀Cut hε₁ hε₁Cut hData hFibre hCritical hU
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (hSL.symm ▸ hRaL).trans (hRaS.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)))
  have hWide : RetainedSupportWideCollar S m₁ Ra Set.univ :=
    fun x hx _ _ => (hx (Set.mem_univ x)).elim
  have hData' : RegularDataOn S Set.univ (layerData S U) ε₁ := by
    rw [hFibre.2]
    exact (regularDataOn_univ_iff S V ε₁).2 hData
  have hStep' : RetainedCriticalRegularStep hG S U cLC BLC ε₁ :=
    hStep S hSL hRM U B' cLC ε₁ hB' hε₁ hLC hCritical hε₁Cut (by
      intro α hα hαCut hUα
      have hReg := retained_base_bounds_of_regular hG S U hα hUα
      have hLocal := hP S hSL hSM hRaS Set.univ hWide U hUα.1 hCritical ε₁ hε₁ hε₁Cut hData'
        (fun i k x hik _ hOut => critical_regular_prescribed_plaquette S U V hFibre.2 hData i k x hik hOut)
        α hα hαCut (by simpa only [Set.preimage_univ] using hReg)
      simpa only [Set.preimage_univ, Set.univ_inter] using hLocal)
  exact retained_critical_regular_iteration hG S U
    (mul_nonneg (zero_le_one.trans hBLC) hε₁) hε₀ hε₀Cut hε₁Cut hU hStep'


end

end CoreLean.RetainedVariational
