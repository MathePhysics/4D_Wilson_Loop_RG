module

public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.RetainedLandauOperatorsLayerWide
public import CoreLean.RetainedUnitLatticeLandauKernels
public import CoreLean.WilsonLoop.Core.FreeHessianKernel
public import CoreLean.WilsonLoop.Core.FreeHessianPair

/-!
# The holomorphic disc in the comparison of the free Hessian

## Main statements

* `freeHessianCurrent_first_end_le` converts regularity on bonds to an estimate
  with the spacing of the first end.
* `retainedLayerInverseL_dirichletG1_congr`: the inverse reads the pair only near the
  Dirichlet domain. `freeHessianPairing_zero` and `IsFreeHessianBase.freeHessianPairing_one`
  evaluate the ends of the line.
* `exists_freeHessianDisc` gives analyticity and the uniform quadratic bound
  for the inverse pairing on the complex line.

## Implementation notes

The Core uses both ends in `def:regular-pairs`(iv), then passes `L³ γ` to
`prop:pair-operators` in `thm:landau-operators`(i). Upstream's large-torus
theorem already requires a first-end bound. On a bond leaving layer `j`,
the common spacing may be `a_{j-1} = a_j/L`. We therefore divide the upstream
threshold by `L³` and also meet the analyticity threshold of `Q`. This changes
only the choice of `a₂`. The kernel constant and the decay rate stay fixed.

The upstream chart truncates the perturbation outside the one-step neighbourhood
of the Dirichlet domain. Locality identifies its inverse with the inverse at
the untruncated configuration on the line.

## References

Core, `lem:free-hessian` (the comparison), `thm:landau-operators`(i), (iii),
`eq:regular-complex`, `eq:block-form-inverse`, `eq:summation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SFBounds
  WalkLocal BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete
  RetainedVariational RelativeAverage WalkBridge CompressedInverse

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The first endpoint of a bond is at most one layer above its common
layer. Thus `a(x)³ |z J| ≤ L³ |z| β` (Core `thm:landau-operators`(i)). -/
theorem freeHessianCurrent_first_end_le {hG : G.LieInput} {W : Set Fine}
    {Ue : SupportedConfig S W N} {β : ℝ} (hreg : SupportedRegularField S hG W Ue β)
    (hβ : 0 ≤ β) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (z : ℂ) (i : Fin 4) (x : Fine) :
    vectorBlockSpacing S x ^ 3 * ‖(z • freeHessianCurrent hG Ue) i x‖ ≤
      (S.L : ℝ) ^ 3 * (‖z‖ * β) := by
  let j := S.toDomSeq.sc x
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hp := RetainedGauge.current_stencil_in_previous_domain hRM hj (S.ef_mem_sc x)
    i i (y := x) (Finset.mem_insert_self _ _)
  have h := norm_smul_freeHessianCurrent_le hreg hβ z ((Nat.sub_le j 1).trans hj) i x
    (S.mem_toDomSeq_Ω.mpr hp.1) (S.mem_toDomSeq_Ω.mpr hp.2.2.1)
  have hs := Lattices.sp_pos (k := S.k) S.Lpos (j - 1)
  have ha : vectorBlockSpacing S x ≤ (S.L : ℝ) * sp S.L S.k (j - 1) := by
    have hmono := S.sp_mono (show j ≤ j - 1 + 1 by omega)
    rw [SeqDom.sp_succ] at hmono
    simpa only [vectorBlockSpacing, j, sp, mul_comm, a0] using hmono
  exact (mul_le_mul (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le ha 3)
    h (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

variable [NeZero N]

/-- The first pairing of `eq:data-expansion` on the line of `lem:free-hessian`,
with fixed constraint `μ`. -/
def freeHessianPairing (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (A J : Forms)
    (μ : LBond S → Mat) (z : ℂ) : ℂ :=
  pairLB S N μ (retainedLayerInverseL hG ΩD (retainedPairDiscField S U A z)
    (dirichletG1 hG ΩD (retainedPairDiscField S U A z) (z • J)) μ)

/-- **Locality of the inverse of the block form** (Core
`def:landau-operators`(iv)): the inverse `(Q G₁ Q*)⁻¹` on the retained rows depends on the
pair only through its values within one step of the Dirichlet domain. -/
theorem retainedLayerInverseL_dirichletG1_congr (hG : G.LieInput) {ΩD : Set Torus}
    (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {V V' : Cfg} {J J' : Forms}
    (hV : ∀ i, ∀ x ∈ nearD S (S.ef ⁻¹' ΩD), V i x = V' i x)
    (hJ : ∀ i, ∀ x ∈ nearD S (S.ef ⁻¹' ΩD), J i x = J' i x) :
    retainedLayerInverseL hG ΩD V (dirichletG1 hG ΩD V J) =
      retainedLayerInverseL hG ΩD V' (dirichletG1 hG ΩD V' J') := by
  have hW := (retained_landau_wide_domain_conditions ΩD hΩ).1
  have hF : dirichletG1 hG ΩD V J = dirichletG1 hG ΩD V' J' :=
    (retained_pair_operator_locality hG ΩD V V' J J' hW hm hRM hV hJ).2.2.2.2.2.2.2.2.1
  have hd (x : Fine) (hx : S.ef x ∈ S.Ω 1) : x ∈ S.ef ⁻¹' ΩD :=
    hW x x hx (by rw [dinf_self'']; omega)
  have hQ := Qseq_local' hRM (hn_of_mM S hm) hd hW (U := V) (U' := V')
    (fun i x hx _ ↦ hV i x (mem_nearD_of_mem hx))
  have hk (F : Module.End ℂ Forms) : retainedLayerGreenKernel hG (ΩD := ΩD) V F =
      retainedLayerGreenKernel hG (ΩD := ΩD) V' F := by
    funext c p
    unfold retainedLayerGreenKernel
    rw [hQ, QseqStar_local hQ]
  rw [hF]
  unfold retainedLayerInverseL retainedLayerGreenSolve
  rw [hk]

/-- The Dirichlet chart and the full line give the same scalar pairing (Core
`lem:free-hessian`, `thm:landau-operators`(i)). -/
theorem freeHessianPairing_eq_truncD (hG : G.LieInput) {ΩD : Set Torus} (hΩ : S.IsWide ΩD)
    (hm : 2 ≤ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Cfg) (A J : Forms) (μ : LBond S → Mat) (z : ℂ) :
    freeHessianPairing hG ΩD U A J μ z =
      pairLB S N μ (retainedLayerInverseL hG ΩD
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (retainedPairDiscRelative S A z)))
        (dirichletG1 hG ΩD
          (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (retainedPairDiscRelative S A z)))
          (z • J)) μ) := by
  rw [freeHessianPairing, retainedLayerInverseL_dirichletG1_congr hG hΩ hm hRM (J' := z • J)
    (fun i x hx ↦ ?_) fun _ _ _ ↦ rfl]
  simp only [retainedPairDiscField, AverageHolo.moveC, truncD_of_mem hx]

/-- At zero the line is at the pure gauge with zero current (Core `lem:free-hessian`). -/
theorem freeHessianPairing_zero (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (A J : Forms)
    (μ : LBond S → Mat) :
    freeHessianPairing hG ΩD U A J μ 0 =
      pairLB S N μ (retainedLayerInverseL hG ΩD U (dirichletG1 hG ΩD U 0) μ) := by
  simp only [freeHessianPairing, retainedPairDiscField, retainedPairDiscRelative,
    zero_smul, smul_zero, AverageHolo.moveC_zero]

/-- **At one the line is at the pair `(U^e, J(U^e))`** (Core `lem:free-hessian`). The operators
read the pair only near the Dirichlet domain. If the support contains the six plaquettes of
every bond there, the move of the pure gauge is `U^e` on these bonds, and the current
continued by zero is the current of `U^e`. So neither continuation outside the support
enters. -/
theorem IsFreeHessianBase.freeHessianPairing_one {hG : G.LieInput} {ΩD : Set Torus}
    {W : Set Fine} {Ue : SupportedConfig S W N} {α : ℝ} {w : Fine → Matˣ} {A : Forms}
    (h : IsFreeHessianBase G S W Ue α w A) (hΩ : S.IsWide ΩD) (hm : 2 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hW : ∀ x ∈ nearD S (S.ef ⁻¹' ΩD), ∀ i, SupportCont.Six (LatticePaths.PlaqIn W) i x)
    (μ : LBond S → Mat) :
    freeHessianPairing hG ΩD (oneC.gauge w) A (freeHessianCurrent hG Ue) μ 1 =
      pairLB S N μ (retainedLayerInverseL hG ΩD (supportedConfigValue S W Ue)
        (dirichletG1 hG ΩD (supportedConfigValue S W Ue)
          (current (aC S) hG (supportedConfigValue S W Ue))) μ) := by
  have he := retainedLayerInverseL_dirichletG1_congr hG hΩ hm hRM
    (V := retainedPairDiscField S (oneC.gauge w) A 1) (V' := supportedConfigValue S W Ue)
    (J := freeHessianCurrent hG Ue) (J' := current (aC S) hG (supportedConfigValue S W Ue))
    (fun i x hx ↦ ?_) fun i x hx ↦ freeHessianCurrent_eq hG Ue (hW x hx i)
  · rw [freeHessianPairing, one_smul, he]
  obtain ⟨ν, hν⟩ := exists_ne i
  have hp := (hW x hx i ν hν).1
  have hb : (i, x) ∈ supportBondSet S W := ⟨hp.1, hp.2.2.1⟩
  rw [supportedConfigValue, dite_eq_left hb]
  exact (congrFun h.eq_restrictSupport_one ⟨(i, x), hb⟩).symm

/-- Analyticity and the uniform bound on the closed disc in `lem:free-hessian`.
The product condition also describes the entire line when `σ = 0`. -/
structure IsFreeHessianDisc (f : ℂ → ℂ) (σ a₂ M : ℝ) : Prop where
  /-- `f` is holomorphic on the closed disc (Core `thm:landau-operators`(i)). -/
  analyticAt : ∀ z : ℂ, ‖z‖ * σ ≤ a₂ → AnalyticAt ℂ f z
  /-- `f` is at most `M` there (Core `eq:block-form-inverse`, `eq:summation`). -/
  norm_le : ∀ z : ℂ, ‖z‖ * σ ≤ a₂ → ‖f z‖ ≤ M

omit [NeZero N] in
private theorem analyticAt_disc_apply {F : Forms → Forms → Forms} (A J : Forms) (z : ℂ)
    (h : AnalyticAt ℂ (fun p : Forms × Forms ↦ F p.1 p.2)
      (retainedPairDiscRelative S A z, z • J)) :
    AnalyticAt ℂ (fun t : ℂ ↦ F (retainedPairDiscRelative S A t) (t • J)) z := by
  have hX : AnalyticAt ℂ (retainedPairDiscRelative S A) z :=
    (analyticAt_id.smul (analyticAt_const (v := A))).fun_const_smul (c := aC S)
  have hp : AnalyticAt ℂ (fun t : ℂ ↦ (retainedPairDiscRelative S A t, t • J)) z :=
    hX.prod (analyticAt_id.smul analyticAt_const)
  exact h.comp_of_eq hp rfl

/-- Compose the joint analyticity of `G₁` and that of `Q` with the moving
inverse on the retained layer space (Core `thm:landau-operators`(i)). -/
private theorem analyticAt_layerPairing (hG : G.LieInput) (ΩD : Set Torus) (V : Forms → Cfg)
    (A J : Forms) (μ : LBond S → Mat) (z : ℂ)
    (hQ : ∀ Y : Forms, AnalyticAt ℂ (fun p ↦ Qseq S (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) (V p) Y) (retainedPairDiscRelative S A z))
    (hF : ∀ Y : Forms, AnalyticAt ℂ (fun p : Forms × Forms ↦
      dirichletG1 hG ΩD (V p.1) p.2 Y) (retainedPairDiscRelative S A z, z • J))
    (hunit : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG (V (retainedPairDiscRelative S A z))
        (dirichletG1 hG ΩD (V (retainedPairDiscRelative S A z)) (z • J)) (ΩD := ΩD)))) :
    AnalyticAt ℂ (fun t : ℂ ↦ pairLB S N μ (retainedLayerInverseL hG ΩD
      (V (retainedPairDiscRelative S A t))
      (dirichletG1 hG ΩD (V (retainedPairDiscRelative S A t)) (t • J)) μ)) z := by
  let X := retainedPairDiscRelative S A
  have hX : AnalyticAt ℂ X z :=
    (analyticAt_id.smul (analyticAt_const (v := A))).fun_const_smul (c := aC S)
  have hQ' (Y : Forms) : AnalyticAt ℂ (fun t ↦ Qseq S (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) (V (X t)) Y) z :=
    (hQ Y).comp hX
  have hF' (Y : Forms) : AnalyticAt ℂ (fun t : ℂ ↦
      dirichletG1 hG ΩD (V (X t)) (t • J) Y) z :=
    analyticAt_disc_apply (F := fun p q ↦ dirichletG1 hG ΩD (V p) q Y) A J z (hF Y)
  have hi := retainedLayerInverseL_background_analyticAt (U := fun t ↦ V (X t))
    (F := fun t ↦ dirichletG1 hG ΩD (V (X t)) (t • J)) (p₀ := z) hG ΩD hQ' hF' hunit μ
  exact ((pairLB S N μ).toContinuousLinearMap.analyticAt _).comp hi

/-- **The comparison disc of Core `lem:free-hessian`**. The Landau constants and
the analyticity radius of the averages are chosen before the sequence. For
`α = α'₁`, `β = B₃ ε`, the pairing is holomorphic through the disc of radius
`a₂ / (α + β)`, with bound `C_K ‖b‖₂²` from `eq:block-form-inverse`. The kernel
constant may be taken at least one, so that `C_K ≥ 1` (used in `sub_le_of_small`). -/
theorem exists_freeHessianDisc [CompactSpace G.carrier] {hG : G.LieInput}
    {L M₁ R₁ : ℕ} {ϱ ā₀ cPair c₄ cRS cDiv : ℝ} (hL : 28 ≤ L) (hR : 21 * L ≤ R₁)
    (hT : RetainedLandauOperatorsLargeTorusTheorem hG L M₁ R₁ ϱ ā₀ cPair c₄ cRS cDiv) :
    ∃ a₂ δ B : ℝ, 0 < a₂ ∧ 0 < δ ∧ 1 ≤ B ∧
    ∀ S : SeqDom, S.L = L → 2 ≤ S.mM → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
    ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
    (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (W : Set (Site (SequenceAverages.N0 S))) (Ue : SupportedConfig S W N)
      (α β : ℝ) (w : Site (SequenceAverages.N0 S) → Matˣ) (A : Form1 N (SequenceAverages.N0 S)),
    IsFreeHessianBase G S W Ue α w A → SupportedRegularField S hG W Ue β → 0 ≤ β →
    ∀ a : ℝ, 0 < a → ∀ b : LBond S → Mat, (∀ c, b c ∈ G.lieC) → (∀ c, b c ≠ 0 → c.ac = a) →
    IsFreeHessianDisc
      (freeHessianPairing hG ΩD (oneC.gauge w) A (freeHessianCurrent hG Ue) (a⁻¹ • b))
      (α + β) a₂ (8 * Real.sqrt N * B * summationC1 L (1 / 2) δ * ∑ c, hs (b c) ^ 2) := by
  obtain ⟨aQ, haQ, hQ⟩ := Qseq_analyticAt_of_wide_regular G G.isClosed_mats L (by omega)
  obtain ⟨aL, δ, B, haL, hδ, hB, _, hLandau⟩ := RetainedUnit.landau_kernels_at hG hT
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let a₂ := min aQ (aL / (L : ℝ) ^ 3)
  refine ⟨a₂, δ, max B 1, by unfold a₂; positivity, hδ, le_max_right _ _, ?_⟩
  intro S hSL hm hM hR' hϱ htor hsum ΩD hΩ hgrid W Ue α β w A h hreg hβ a ha b hb hscale
  subst L
  have hR₀ := hR.trans hR'
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM by omega)
  let U := oneC.gauge w
  let J := freeHessianCurrent hG Ue
  let X := retainedPairDiscRelative S A
  let V (z : ℂ) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X z))
  let F (z : ℂ) := dirichletG1 hG ΩD (V z) (z • J)
  let μ := a⁻¹ • b
  have he : freeHessianPairing hG ΩD U A J μ =
      fun z ↦ pairLB S N μ (retainedLayerInverseL hG ΩD (V z) (F z) μ) :=
    funext (freeHessianPairing_eq_truncD hG hΩ hm hRM' U A J μ)
  have hα : 0 ≤ α :=
    (landauFieldNorm_nonneg U _ (fun _ ↦ zero_le_one) A).trans h.norm_le
  rw [he]
  constructor
  all_goals
    intro z hz
    have hsmall : (S.L : ℝ) ^ S.mM * 0 + ‖z‖ * α + (S.L : ℝ) ^ 3 * (‖z‖ * β) ≤ aL := by
      have h₁ : 1 ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have h₂ := (le_div_iff₀' (by positivity : 0 < (S.L : ℝ) ^ 3)).mp
        (hz.trans (min_le_right _ _))
      rw [mul_zero, zero_add]
      refine le_trans ?_ h₂
      rw [mul_add, mul_add]
      exact add_le_add (le_mul_of_one_le_left (by positivity) h₁) le_rfl
    obtain ⟨hK, -, hF, -, hunit⟩ :=
      hLandau S rfl hM hR' hϱ htor ΩD hΩ hgrid U 0 le_rfl h.isGField (h.regWide _)
        (X z) (z • J) _ _ (by positivity : 0 ≤ ‖z‖ * α)
        (by positivity : 0 ≤ (S.L : ℝ) ^ 3 * (‖z‖ * β)) (h.regCovFieldOn z)
        (h.relative_mem_lieC hG z) (smul_freeHessianCurrent_mem_lieC hG hreg.1 z)
        (freeHessianCurrent_first_end_le hreg hβ hRM z) hsmall
  · have hx := h.regCovFieldOn z
    have hQz := hQ S rfl hR₀ (hn_of_mM S hm) (retained_landau_wide_domain_conditions ΩD hΩ).1
      U 0 le_rfl h.isGField (retained_landau_regWide_restrict ΩD U 0 (h.regWide _))
      (X z) (‖z‖ * α) (by positivity)
      ⟨fun j i x _ ↦ hx.value j i x trivial,
        fun j i k x _ _ ↦ hx.difference j i k x trivial trivial⟩
      (by rw [mul_zero, zero_add]
          exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hβ) (norm_nonneg z)).trans
            (hz.trans (min_le_left _ _)))
    exact analyticAt_layerPairing hG ΩD
      (fun p ↦ AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) A J μ z hQz hF hunit
  · refine (norm_pairLB_retainedLayerInverseL_le hK hB (by omega) hδ hsum ha b hb hscale).trans ?_
    have := summationC1_nonneg S.L (1 / 2) δ
    gcongr
    exact le_max_left _ _

end CoreLean.WilsonLoop
