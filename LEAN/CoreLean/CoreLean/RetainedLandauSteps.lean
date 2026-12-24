module

public import CoreLean.RetainedLandauGaugeAprioriComplete
public import CoreLean.RetainedLandauGaugeConstraintFactory
public import CoreLean.WideRealBlockTransports

@[expose] public section

/-! The two Landau induction steps with common constants. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkLocal WalkBridge
open Blocks SFBounds BlockFormDirichlet SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The shared reference propagators for the Landau steps. The actual
correction operators use the real determining-block transports. -/
theorem retained_landau_reference_steps (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r aW B B_R C_H : ℝ, 2 ≤ mW ∧ 0 < r ∧ 0 < aW ∧ 0 ≤ B ∧ 0 ≤ B_R ∧ 0 ≤ C_H ∧
      ∀ T : SeqDom, T.L = R.L → mW ≤ T.mM → 21*T.L ≤ T.R →
      10*T.L^T.mM < T.L^T.mT →
      T.toContSeq.r1 (1 / 2) (r / 2) ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) →
      32 * Real.log T.L / r ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) →
      ∀ (ΩD : Set (Tor (ellT T.L T.mT))), WideDom T (T.ef ⁻¹' ΩD) →
      (∀ (hM : 12 ≤ T.L^T.mM) (hR : 12*T.L ≤ T.R), GridDirichlet T hM hR ΩD) →
      ∀ (U₀ : Config N (SequenceAverages.N0 T)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U₀ →
      T.toDomSeq.RegWide G T.mM U₀ α₀ (dirichletRegularSites T ΩD) →
      (T.L : ℝ)^T.mM * α₀ ≤ aW →
      RetainedPropagatorInvertible hG ΩD U₀ ∧ RetainedGlobalGreenClaims hG ΩD U₀ r B ∧
      ((∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, Wf T U₀ y x ∈ G.carrier) →
        GaugeStepOperatorProperties T hG ΩD U₀ B_R C_H) := by
  obtain ⟨mP,aW,r,B₀,haW,_,hr,_,hB₀,_,hProp⟩ :=
    retained_propagators_of_wide_regular R G hGc hG hconn
      (Cn := 1) (a_sf := 1) (δ_base := 1) (B_base := 0) le_rfl zero_lt_one zero_lt_one
  obtain ⟨Bβ,_,hProp⟩ := hProp 0 le_rfl zero_lt_one
  obtain ⟨B'₀,B'β,_,_,hProp⟩ := hProp 1 zero_lt_one le_rfl
  let b := retainedGlobalBoundConstant R r B₀
  let B_R := max 1 b * (1 + max 1 b)
  let C_H := 2 * (max 1 b)^2 * B₀ * R.toContSeq.c1 (1 / 2) (r / 2)
  have hb : 0 ≤ b := by
    unfold b retainedGlobalBoundConstant Summation.ContSeq.c1
    positivity
  refine ⟨max mP 2,r,aW,b,B_R,C_H,le_max_right _ _,hr,haW,hb,
    by dsimp only [B_R]; positivity,by dsimp only [C_H,Summation.ContSeq.c1]; positivity,?_⟩
  intro T hLT hmW hR hTor hSum hLog ΩD hWide hGrid U₀ α₀ hα₀ hU₀ hReg hSize
  let A₀ : Form1 N (SequenceAverages.N0 T) := 0
  have hA₀ : RegCovFieldOn T (nearD T (T.ef ⁻¹' ΩD)) U₀ A₀ 0 := by
    constructor <;> intros <;> simp [A₀,Ad]
  have hZero : truncD T (T.ef ⁻¹' ΩD) A₀ = 0 := by
    funext μ x
    by_cases hx : x ∈ nearD T (T.ef ⁻¹' ΩD)
    · rw [truncD_of_mem hx]
    · rw [truncD_of_not_mem hx]
      rfl
  have hPropT := hProp T hLT ((le_max_left _ _).trans hmW) hR hTor ΩD hGrid hWide U₀ α₀ hα₀ hU₀ hReg
    A₀ (fun _ _ _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) 0 le_rfl hA₀
    (by simpa only [add_zero] using hSize)
  have hMove : AverageHolo.moveC U₀ (truncD T (T.ef ⁻¹' ΩD) A₀) = U₀ := by
    rw [hZero]
    exact RelativeAverage.moveC_zero (n := SequenceAverages.N0 T) U₀
  have hInv : RetainedPropagatorInvertible hG (S := T) ΩD U₀ := hMove ▸ hPropT.invertible
  have hPhys : PhysicalPropagatorBounds hG (S := T) ΩD U₀ U₀ r 0 1 B₀ Bβ B'₀ B'β :=
    Eq.mp (congrArg (fun V : Config N (SequenceAverages.N0 T) =>
      PhysicalPropagatorBounds hG (S := T) ΩD U₀ V r 0 1 B₀ Bβ B'₀ B'β) hMove) hPropT.bounds
  have hSumEq : T.toContSeq.c1 (1 / 2) (r / 2) = R.toContSeq.c1 (1 / 2) (r / 2) := by
    unfold Summation.ContSeq.c1
    change 2^21 * (T.L : ℝ)^8 * Real.exp (2 * (1 / 2 * (r / 2))) *
      ((1 / 2 : ℝ) * (r / 2))⁻¹^4 = _
    rw [hLT]
    rfl
  have hBG : retainedGlobalBoundConstant T r B₀ = b := by
    dsimp only [retainedGlobalBoundConstant,b]
    rw [hSumEq,hLT]
  have hGlobal := ((retained_global_bounds (S := T)) hG hPhys hr hB₀ hLog hSum).1
  rw [hBG] at hGlobal
  refine ⟨hInv,hGlobal,?_⟩
  intro hW
  have hGC := AverageHolo.carrier_le_complexified G hGc hconn
  have hWc : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
      Wf T U₀ y x ∈ G.complexified := fun y hy x hx => hGC (hW y hy x hx)
  have hWNorm : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U₀ y x)⁻¹ Z‖ ≤ 2*‖Z‖ := by
    intro y hy x hx Z
    rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hW y hy x hx))]
    linarith [norm_nonneg Z]
  have hOps := gaugeStepOperatorProperties T hG ΩD U₀ hr hb hB₀ hSum hGlobal
    hPhys.projection hWide hWc hWNorm hInv.2.1
  rw [hSumEq] at hOps
  exact hOps

/-- Both parts of `prop:landau-steps` with common constants, at every
active layer depth of the same physical sequence. -/
theorem retained_landau_steps (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r cₐ Cₐ B₂ : ℝ, 2 ≤ mW ∧ 0 < r ∧ 0 < cₐ ∧ 0 ≤ Cₐ ∧ 0 ≤ B₂ ∧
    ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ m ≤ S.k, let T := S.truncate m
      T.toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), T.IsWide ΩD → WideDom T (T.ef ⁻¹' ΩD) →
      (∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R), GridDirichlet T hM hR ΩD) →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      RegularField T hG U₀ α₀ →
      T.toDomSeq.RegWide G T.mM U₀ α₀ (dirichletRegularSites T ΩD) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ ≤ cₐ →
      RetainedPropagatorInvertible hG (S := T) ΩD U₀ ∧
        RetainedLandauAprioriAt T hG ΩD U₀ α₀ cₐ Cₐ B₂ ∧
        (0 < m → RetainedLandauCorrectionAt S hG ΩD U₀ m cₐ Cₐ) := by
  obtain ⟨mW,r,aW,b,B_R,C_H,hmW₂,hr,haW,hb,hBR,hCH,hSetup⟩ :=
    retained_landau_reference_steps R G hG hGc hconn
  let h := hS R
  have hh : 1 ≤ h := by have := R.three_le_L; dsimp only [h, hS]; omega
  obtain ⟨cA, CA, B₂, hcA, hCA, hB₂, hApriori⟩ :=
    retained_landau_apriori_of_global_green G hG hGc hconn h hh hr.le hb
  let Cₐ := max CA (2 * (R.L : ℝ) + 16 * (R.L : ℝ) ^ 4 * B_R)
  have hCap : 2 * (↑(2 * h + 1 : ℕ) : ℝ) + 16 * (↑(2 * h + 1 : ℕ) : ℝ) ^ 4 * B_R ≤ Cₐ := by
    rw [Lr_hS R]
    exact le_max_right _ _
  obtain ⟨δ, cC, hδ, hcC, hCorrect⟩ := retainedLandauCorrectionAt_uniform G hGc hG h hh hBR hCH hCap
  obtain ⟨cW, hcW, hWf⟩ := Wf_mem_G_of_scaled_plaquettes h hh G hGc
  let cₐ := min cA (min cC (min aW (min δ cW / (R.L : ℝ) ^ 2)))
  have hL : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hcₐ : 0 < cₐ :=
    lt_min hcA (lt_min hcC (lt_min haW (div_pos (lt_min hδ hcW) (pow_pos hL 2))))
  refine ⟨mW, r, cₐ, Cₐ, B₂, hmW₂, hr, hcₐ,
    hCA.trans (le_max_left _ _), hB₂, ?_⟩
  intro S hSL hmW hR hTor m hm T hSum hLog ΩD hWide hWide' hGrid U₀ α₀ hα₀ hU₀ hReg hSize
  have hhT : hS T = h := by simp only [T, SeqDom.truncate, hS, hSL, h]
  have hLT : T.L = R.L := hSL
  have hm₂ : 2 ≤ T.mM := hmW₂.trans hmW
  have hn := hn_of_mM T hm₂
  have hcI : cₐ ≤ cA := min_le_left _ _
  have hcII : cₐ ≤ cC := (min_le_right _ _).trans (min_le_left _ _)
  have hcP : cₐ ≤ aW := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hcWδ : cₐ ≤ min δ cW / (R.L : ℝ) ^ 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hSizeSmall : (T.L : ℝ) ^ T.mM * α₀ ≤ aW := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hα₀).trans
      (hSize.trans hcP)
  have hαSmall : α₀ ≤ cₐ := by
    have hFactor : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM + 1 := le_add_of_nonneg_left (by positivity)
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hFactor hα₀).trans hSize
  have hαWδ : (T.L : ℝ) ^ 2 * α₀ ≤ min δ cW := by
    rw [hLT, mul_comm]
    exact (le_div_iff₀ (pow_pos hL 2)).1 (hαSmall.trans hcWδ)
  obtain ⟨hInv,hGlobal,hOpsOn⟩ := hSetup T hLT hmW hR hTor hSum hLog ΩD hWide' hGrid U₀ α₀ hα₀ hU₀.1 hReg hSizeSmall
  have hAp := hApriori T hhT hR (by omega) hn ΩD hWide hWide' U₀ α₀ hα₀ hU₀ hReg
    (hSize.trans hcI) hInv hGlobal
  refine ⟨hInv, ?_, ?_⟩
  · intro A α₁ α₂ hα₁ hα₂ hα₁c hα₂c hA hMoved hGauge hVal hAverage hQuad
    exact hAp A α₁ α₂ hα₁ hα₂ (hα₁c.trans hcI) (hα₂c.trans hcI) hA
      hMoved hGauge hVal hAverage
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (add_nonneg hα₀ hα₂)) hα₂).trans hQuad)
  · intro hm₀
    have hRM₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * S.L ≤ S.R by omega).trans
        (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    have hRM₈ : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      have H : 8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
        Nat.mul_le_mul (by have := S.three_le_L; omega) (Nat.pow_le_pow_right S.Lpos hm₂)
      exact_mod_cast H
    have hPlaq (j : ℕ) (hj : j ≤ T.k) :
        BlockHolonomies.PlaqBoundHS U₀ (T.toDomSeq.Ω j) (α₀ * (a0 T / sp T.L T.k j) ^ 2) := by
      intro μ ν x hx
      by_cases hμν : μ = ν
      · subst ν
        simp only [LatticePaths.plaq_self, Units.val_one, sub_self]
        rw [show hs (0 : Mat) = 0 by simp [hs, hs2, ntr]]
        positivity
      · exact (hU₀.2 j hj).1 μ ν x hμν hx
    have hW := hWf T hhT hRM₂ hn U₀ hU₀.1 α₀ hα₀
      (by rw [mul_comm]; exact hαWδ.trans (min_le_right _ _)) hPlaq
    have hGC := AverageHolo.carrier_le_complexified G hGc hconn
    have hWc : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified := fun y hy x _ => hGC (hW y hy x)
    have hWU : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun y hy x _ => G.unitary _ (hW y hy x)
    have hOps := hOpsOn (fun y hy x _ => hW y hy x)
    have hD (x : Site (SequenceAverages.N0 T)) (hx : T.ef x ∈ T.Ω 1) : x ∈ T.ef ⁻¹' ΩD := by
      change T.ef x ∈ ΩD
      rcases hWide with hAll | hWide
      · rw [hAll]; exact Set.mem_univ _
      · apply hWide
        refine ⟨T.ef x, hx, ?_⟩
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos (k := T.k) T.Lpos 1).le
    have h := hCorrect S hhT m hm₀ hm hn hRM₈ ΩD U₀ α₀ hα₀
      (hαWδ.trans (min_le_left _ _)) hU₀ hD hWc hWU hInv.1 hInv.2.1 hOps
    intro A u β hβ hβc hA hU hInput hAdm hAxial
    exact h A u β hβ (hβc.trans hcII) hA hU hInput hAdm hAxial

end

end CoreLean.RetainedGauge
