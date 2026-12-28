module

public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.RetainedDivergenceFixedPointStatement
public import CoreLean.RetainedDivergenceFixedAdjointInput
public import CoreLean.RetainedFixedPointsSupport
public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedCriticalCurrentTorus
public import CoreLean.RetainedLandauGaugeApriori

@[expose] public section

/-! The two fixed maps at the physical current read only its retained collar. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing LatticePaths
  RetainedGauge RetainedVariational BlockFormDirichlet SFBounds Set CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

omit [NeZero N] in
private theorem current_continuation_projection (hG : G.LieInput) (ΩD : Set Torus) (J J' : Forms)
    (hJ : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J μ x = J' μ x) :
    piF1 hG (S.ef ⁻¹' ΩD) J = piF1 hG (S.ef ⁻¹' ΩD) J' := by
  funext μ x
  change (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun y => piProj hG (J μ y)) x =
    (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun y => piProj hG (J' μ y)) x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,hJ μ x (mem_nearD_of_mem hx.1)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx]

private theorem current_continuation_covariance (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (J J' : Forms) (hF : dirichletG1 hG ΩD U J = dirichletG1 hG ΩD U J')
    (hH : dirichletH1 hG ΩD U J = dirichletH1 hG ΩD U J') :
    retainedFluctuationCovariance hG ΩD U J = retainedFluctuationCovariance hG ΩD U J' := by
  unfold retainedFluctuationCovariance
  rw [hF,hH]

private theorem current_continuation_covariance_source (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (J J' X Y : Forms) (hP : piF1 hG (S.ef ⁻¹' ΩD) X = piF1 hG (S.ef ⁻¹' ΩD) Y) :
    retainedFluctuationCovariance hG ΩD U J X = retainedFluctuationCovariance hG ΩD U J' X →
    retainedFluctuationCovariance hG ΩD U J X = retainedFluctuationCovariance hG ΩD U J' Y := by
  intro hC
  rw [hC]
  have hX (A : Forms) : dirichletG1 hG ΩD U J' (piF1 hG (S.ef ⁻¹' ΩD) A) =
      dirichletG1 hG ΩD U J' A := cinv_P (piF1_idem hG _) A
  have hF : dirichletG1 hG ΩD U J' X = dirichletG1 hG ΩD U J' Y := by
    rw [← hX X,hP,hX Y]
  unfold retainedFluctuationCovariance
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,hF]

private theorem current_continuation_second_source (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (J X Y : Forms) (hP : piF1 hG (S.ef ⁻¹' ΩD) X = piF1 hG (S.ef ⁻¹' ΩD) Y) :
    retainedSecondProjectedGreen hG ΩD U J X = retainedSecondProjectedGreen hG ΩD U J Y := by
  have hX (A : Forms) : dirichletGc hG ΩD U J (piF1 hG (S.ef ⁻¹' ΩD) A) =
      dirichletGc hG ΩD U J A := cinv_P (piF1_idem hG _) A
  have hF : dirichletGc hG ΩD U J X = dirichletGc hG ΩD U J Y := by
    rw [← hX X,hP,hX Y]
  unfold retainedSecondProjectedGreen
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,hF]

/-- Changing the current away from the retained collar leaves both scalar potentials identical. -/
theorem retained_critical_potentials_current_local (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (J J' : Forms) (D : Forms → Rows[ΩD])
    (hJ : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J μ x = J' μ x)
    (hH : dirichletHpi hG ΩD U J = dirichletHpi hG ΩD U J')
    (hπ : dirichletDeltaPi S hG (retainedFunctionalData ΩD U J) =
      dirichletDeltaPi S hG (retainedFunctionalData ΩD U J')) :
    retainedPotential hG ΩD U J D = retainedPotential hG ΩD U J' D ∧
    retainedPotentialPi hG ΩD U J D = retainedPotentialPi hG ΩD U J' D := by
  let H := retainedLinearisingHpi hG ΩD U J
  have hL : retainedLinearisingHpi hG ΩD U J = H := rfl
  have hH' : H = retainedLinearisingHpi hG ΩD U J' := by
    unfold H retainedLinearisingHpi
    rw [hH]
  have hP := current_continuation_projection hG ΩD J J' hJ
  have hPair (b : Rows[ΩD]) : pair1 (aC S) (H b) J = pair1 (aC S) (H b) J' := by
    have hHb : piF1 hG (S.ef ⁻¹' ΩD) (H b) = H b :=
      retainedDivergence_Hpi_supported hG ΩD U J b
    have hh : ⟪H b,J⟫ = ⟪H b,J'⟫ := calc
      _ = ⟪H b,piF1 hG (S.ef ⁻¹' ΩD) J⟫ := by rw [← CriticalSequence.piF1_symm,hHb]
      _ = ⟪H b,piF1 hG (S.ef ⁻¹' ΩD) J'⟫ := by rw [hP]
      _ = _ := by rw [← CriticalSequence.piF1_symm,hHb]
    exact hh
  constructor
  · funext A
    unfold retainedPotential
    simp only [hL,← hH',Vpot,hPair]
  · funext A
    unfold retainedPotentialPi
    simp only [hL,← hH',hπ,Vpot,hPair]

/-- The original two fixed maps and their two reconstructions are independent of
the current chosen outside the operator collar. -/
theorem retained_critical_fixed_maps_current_local (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (J J' : Forms) (D : Forms → Rows[ΩD])
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hm : 2 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hJ : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J μ x = J' μ x) :
    RetainedPairOperatorEquality hG ΩD U U J J' ∧
    retainedFluctuationCovariance hG ΩD U J = retainedFluctuationCovariance hG ΩD U J' ∧
    retainedDivergenceFixedMapZero hG ΩD U J D = retainedDivergenceFixedMapZero hG ΩD U J' D ∧
    retainedDivergenceFixedMapOne hG ΩD U J D = retainedDivergenceFixedMapOne hG ΩD U J' D ∧
    ∀ (F : Lie[hG] → Forms) (H : Rows[ΩD] →ₗ[ℂ] Forms),
      retainedDivergenceFixedSolution hG ΩD U J D F H =
        retainedDivergenceFixedSolution hG ΩD U J' D F H := by
  have hOp := retained_pair_operator_locality hG ΩD U U J J' hWide hm hRM (fun _ _ _ => rfl) hJ
  have hKeep := hOp
  obtain ⟨_,_,_,hπ,_,hH,hΔ,_,hF,hH₁,_,_,hF₀⟩ := hOp
  have hC := current_continuation_covariance hG ΩD U J J' hF hH₁
  have hP := current_continuation_projection hG ΩD J J' hJ
  have hCj := current_continuation_covariance_source hG ΩD U J J' J J' hP (LinearMap.congr_fun hC J)
  have hFj : retainedSecondProjectedGreen hG ΩD U J J = retainedSecondProjectedGreen hG ΩD U J' J' := by
    rw [hF₀]
    exact current_continuation_second_source hG ΩD U J' J J' hP
  obtain ⟨hV,hVπ⟩ := retained_critical_potentials_current_local hG ΩD U J J' D hJ hH hπ
  refine ⟨hKeep,hC,?_,?_,?_⟩
  · funext B A
    unfold retainedDivergenceFixedMapZero
    dsimp only
    rw [hFj,hF₀,hΔ,hV]
  · funext B A
    unfold retainedDivergenceFixedMapOne
    dsimp only
    rw [hCj,hC,hVπ]
  · intro F H
    funext b
    unfold retainedDivergenceFixedSolution retainedLinearisingHpi
    rw [hH]

/-- The physical current of a continued field, restricted to the
operator collar, supplies the bounded value witness of the divergence theorem. -/
theorem retained_critical_supported_current_witness (hG : G.LieInput) (ΩD : Set Torus)
    {m R₁ : ℕ} (Z : Set (Site (SequenceAverages.N0 S)))
    (hZ : RetainedBaseNeighbourhood S m R₁ ΩD Z)
    (U : Cfg) (hU : ∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier)
    {α β : ℝ} (hα : 0 ≤ α) (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hBase : RetainedBaseFieldBounds hG Z U α) :
    let V := retainedBaseGaugeExtension Z U
    let J := current (aC S) hG V
    let p := truncD S (S.ef ⁻¹' ΩD) J
    let γ := (S.L : ℝ)^3*α
    (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J μ x = p μ x) ∧
    (∀ μ x, p μ x ∈ G.lie) ∧
    RetainedPairDivergenceWitness G V (landauDivergenceCurrent V 0 0 p) β γ 0 0 p := by
  intro V J p γ
  have hAgree (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ Z)
      (hy : x+unit _ μ ∈ Z) : V μ x = U μ x := by
    classical
    exact ite_eq_left ⟨hx,hy⟩
  have hV : LatticeKappa.IsGField G V := by
    intro μ x
    classical
    change (if x ∈ Z ∧ x+unit _ μ ∈ Z then U μ x else 1) ∈ G.carrier
    split_ifs with h
    · exact hU μ x h
    · exact G.carrier.one_mem
  have hJ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : J μ x ∈ G.lie := by
    have h := supportCurrent_mem_lie hG Set.univ V hV μ x
    rwa [supportCurrent_univ S hG V] at h
  have hp (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : p μ x ∈ G.lie := by
    by_cases hx : x ∈ nearD S (S.ef ⁻¹' ΩD)
    · rw [show p μ x = J μ x from truncD_of_mem hx]
      exact hJ μ x
    · rw [show p μ x = 0 from truncD_of_not_mem hx]
      exact G.zero_mem_lie
  refine ⟨fun μ x hx => (show p μ x = J μ x from truncD_of_mem hx).symm,hp,?_⟩
  apply retained_bounded_current_source hG V p β γ (mul_nonneg (by positivity) hα)
    (fun μ x => G.lie_subset_lieC (hp μ x))
  intro μ x
  by_cases hx : x ∈ nearD S (S.ef ⁻¹' ΩD)
  · rw [show p μ x = J μ x from truncD_of_mem hx]
    let j := S.toDomSeq.sc x
    let s := sp S.L S.k (j-1)
    have hj : j ≤ S.k := S.toDomSeq.sc_le x
    have hj' : j-1 ≤ S.k := (Nat.sub_le j 1).trans hj
    have hxj : S.ef x ∈ S.Ω j := S.ef_mem_sc x
    have hs : 0 < s := Lattices.sp_pos S.Lpos _
    have hNear (z : Site (SequenceAverages.N0 S)) (hz : dist (S.ef z) (S.ef x) ≤ 2*a0 S) : z ∈ Z := by
      apply retained_base_near_sites_two ΩD Z hZ x hx
      rw [dist_eq_norm,norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)] at hz
      change (Blocks.dinf z x : ℝ)*a0 S ≤ 2*a0 S at hz
      have hz' : (Blocks.dinf z x : ℝ) ≤ 2 := le_of_mul_le_mul_right hz (a0_pos S)
      exact_mod_cast hz'
    have hP (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : y ∈ ({x,x-unit _ ν} : Finset _)) :
        PlaqIn Z ν μ y := by
      obtain ⟨h₀,h₁,h₂,h₃⟩ := current_stencil_in_ball x μ ν hy
      exact ⟨hNear _ h₀,hNear _ h₁,hNear _ h₂,hNear _ h₃⟩
    have hsix : SupportCont.Six (PlaqIn Z) μ x := fun ν _ =>
      ⟨hP ν x (Finset.mem_insert_self _ _),hP ν (x-unit _ ν) (by simp)⟩
    have hLoc := current_stencil_in_previous_domain hRM hj hxj μ μ (y := x) (Finset.mem_insert_self _ _)
    have hzx := hP μ x (Finset.mem_insert_self _ _)
    have hBaseJ := (hBase (j-1) hj').2 μ x
      ⟨hzx.1,S.mem_toDomSeq_Ω.mpr hLoc.1⟩
      ⟨hzx.2.2.1,S.mem_toDomSeq_Ω.mpr hLoc.2.2.1⟩ hsix
    have hLocJ : J μ x = current (aC S) hG U μ x := by
      apply SupportCont.current_local
      have hB (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : PlaqIn Z ν μ y) :
          SupportCont.BondsAgree V U ν μ y := by
        obtain ⟨h₀,h₁,h₂,h₃⟩ := hy
        exact ⟨hAgree ν y h₀ h₁,hAgree μ (y+unit _ ν) h₁ h₃,
          hAgree ν (y+unit _ μ) h₂ (by simpa only [add_assoc,add_comm (unit _ μ) (unit _ ν)] using h₃),
          hAgree μ y h₀ h₂⟩
      exact fun ν hν => ⟨hB _ _ (hsix ν hν).1,hB _ _ (hsix ν hν).2⟩
    have ha : vectorBlockSpacing S x ≤ (S.L : ℝ)*s := by
      have h := S.sp_mono (show j ≤ (j-1)+1 by omega)
      rw [SeqDom.sp_succ] at h
      simpa only [vectorBlockSpacing,j,s,sp,mul_comm,a0] using h
    have hJBound : ‖J μ x‖ ≤ α/s^3 := by rw [hLocJ]; exact hBaseJ
    calc
      _ ≤ ((S.L : ℝ)*s)^3*(α/s^3) := mul_le_mul
        (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le ha 3) hJBound (norm_nonneg _) (by positivity)
      _ = γ := by dsimp only [γ]; field_simp
  · rw [show p μ x = 0 from truncD_of_not_mem hx,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) hα

/-- The two solutions of the divergence fixed-point theorem at a bounded
collar witness supply the actual fixed points at the current of the field. -/
theorem retained_critical_supported_fixed_reference (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (p : Forms) (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hm : 2 ≤ S.mM)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U μ x = p μ x)
    {β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ} (hγ : γ ≤ a₄/C₆)
    (hF : RetainedDivergenceFixedPointsAt hG ΩD U 0 0 0 p β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆) :
    let J := current (aC S) hG U
    let n := landauFieldNorm U (fun _ => 1)
    let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)
    ∃ (D : Forms → Rows[ΩD]) (F₀ F₁ : Lie[hG] → Forms),
      RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D ∧
      RetainedLinearisingPairAt ΩD U (retainedLinearisingHpi hG ΩD U J) B θ c₄ κ κ' D ∧
      (∀ A : Lie[hG], n A.val ≤ a₄ →
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) ∧
      (∀ A : Lie[hG], n A.val ≤ a₄ → AnalyticAt ℂ F₁ A ∧
        ∀ᶠ B in nhds A,
          retainedDivergenceFixedMapOne hG ΩD U J D B (retainedLieProjection hG (F₁ B)) = F₁ B) ∧
      let A₀ := retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀
      let A₁ := retainedDivergenceFixedSolution hG ΩD U J D F₁ H₁
      ∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) → B*nb b ≤ a₄ →
        retainedLinearisingConstraint ΩD U (A₀ b) = b ∧
        n (A₀ b) ≤ C₆*(γ+nb b) ∧ n (A₁ b) ≤ C₆*(γ+nb b) ∧
        AnalyticAt ℂ A₀ b ∧ AnalyticAt ℂ A₁ b := by
  intro J n nb H₀ H₁ r C₅
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms))
  have hV : V = U := by
    have hZero : truncD S (S.ef ⁻¹' ΩD) (0 : Forms) = 0 := by
      funext μ x
      unfold truncD
      split <;> rfl
    change AverageHolo.moveC U _ = U
    rw [hZero,RelativeAverage.moveC_zero]
  let q₀ : Forms × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms := (0,0,0,p)
  unfold RetainedDivergenceFixedPointsAt at hF
  dsimp only at hF
  obtain ⟨D,hPair,hBase,_,s₀,s₁,_,hF⟩ := hF
  let D₀ (A : Forms) := D (q₀,A)
  obtain ⟨F₀,F₁,hBalls,hRec⟩ := hF hγ
  let f₀ (A : Lie[hG]) := F₀ (q₀,A)
  let f₁ (A : Lie[hG]) := F₁ (q₀,A)
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U := hV
  simp only [CoreLean.WalkLocal.retained_divergence_value_only_current,hMove] at hPair hBalls hRec
  rw [CoreLean.WalkLocal.retained_divergence_value_only_current] at hBase
  obtain ⟨hOp,_,hMap₀,hMap₁,hSol⟩ :=
    retained_critical_fixed_maps_current_local hG ΩD U J p D₀ hWide hm hRM hp
  have hH := hOp.2.2.2.2.2.1
  have hH₁ := hOp.2.2.2.2.2.2.2.2.2.1
  have hLift : retainedLinearisingHpi hG ΩD U J = retainedLinearisingHpi hG ΩD U p := by
    unfold retainedLinearisingHpi
    rw [hH]
  refine ⟨D₀,f₀,f₁,?_,?_,?_,?_,?_⟩
  · unfold RetainedLinearisingAt at hBase ⊢
    dsimp only
    rw [hMove,hH]
    dsimp only at hBase
    rw [hMove] at hBase
    exact hBase
  · rw [hLift]
    exact hPair
  · intro A hA
    obtain ⟨h₀,h₁,_⟩ := hBalls A hA
    exact ⟨by rw [hMap₀]; exact h₀,by rw [hMap₁]; exact h₁⟩
  · intro A hA
    obtain ⟨_,_,_,hAn,_,hEv,_⟩ := hBalls A hA
    have hParam : AnalyticAt ℂ (fun B : Lie[hG] => (q₀,B)) A := analyticAt_const.prod analyticAt_id
    refine ⟨hAn.comp hParam,?_⟩
    have hT : Filter.Tendsto (fun B : Lie[hG] => (q₀,B)) (nhds A) (nhds (q₀,A)) :=
      hParam.continuousAt.tendsto
    filter_upwards [hT.eventually hEv] with B hB
    rw [hMove,CoreLean.WalkLocal.retained_divergence_value_only_current] at hB
    rw [hMap₁]
    exact hB
  · intro A₀ A₁ b hb hn
    let H₁' := dirichletH1 hG ΩD U p ∘ₗ retainedLayerExtendL ΩD
    have hL₁ : H₁ = H₁' := by
      dsimp only [H₁,H₁']
      rw [hH₁]
    dsimp only [A₀,A₁]
    rw [hL₁,hSol f₀ H₀,hSol f₁ H₁']
    obtain ⟨hAn₀,hAn₁,hQ,hBound₀,hBound₁⟩ := hRec b hb hn
    have hParam : AnalyticAt ℂ (fun v : Rows[ΩD] => (q₀,v)) b := analyticAt_const.prod analyticAt_id
    have ha₀ := hAn₀.comp hParam
    have ha₁ := hAn₁.comp hParam
    simp only [Function.comp_def,hMove,CoreLean.WalkLocal.retained_divergence_value_only_current] at ha₀ ha₁
    exact ⟨hQ,(retainedDivergenceFixedResponse_field_le U β _).trans hBound₀,
      (retainedDivergenceFixedResponse_field_le U β _).trans hBound₁,ha₀,ha₁⟩

omit [NeZero N] in
/-- Zero relative perturbation is the actual reference continuation. -/
theorem retained_critical_supported_moved_zero (ΩD : Set Torus) (U : Cfg) :
    AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U := by
  have hz : truncD S (S.ef ⁻¹' ΩD) (0 : Forms) = 0 := by
    funext μ x
    unfold truncD
    split <;> rfl
  rw [hz,RelativeAverage.moveC_zero]

/-- The same divergence operators provide H₀, H₁ and the linearising Hπ
with their common uniform coefficient. -/
private theorem retained_critical_supported_lift_bounds_at_value (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (p : Forms)
    {δ Bg θ Bd κRef γb CT β γ CQ : ℝ} (hθ : 0 ≤ θ) (hBd : 1 ≤ Bd)
    (hOp : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p
      δ Bg θ Bd κRef γb CT 0 β γ CQ) :
    RetainedLinearisingHBound ΩD U (retainedLinearisingHpi hG ΩD U p) Bd (θ / 2) ∧
    ∀ b : retainedLayerBonds S ΩD → Mat,
      let nb := Bd * retainedLinearisingLayerNorm ΩD (fun _ => 1) b
      landauFieldNorm U (fun _ => 1) (dirichletH0 hG ΩD U (retainedLayerExtendL ΩD b)) ≤ nb ∧
      landauFieldNorm U (fun _ => 1) (dirichletH1 hG ΩD U p (retainedLayerExtendL ΩD b)) ≤ nb := by
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms))
  have hV : V = U := retained_critical_supported_moved_zero ΩD U
  have hJ : landauDivergenceCurrent V 0 0 p = p := CoreLean.WalkLocal.retained_divergence_value_only_current V p
  have hH := (retainedDivergence_linearising_lift_from_operators hG ΩD U 0 0 0 p hθ hOp).1
  change RetainedLinearisingHBound ΩD V
    (retainedLinearisingHpi hG ΩD V (landauDivergenceCurrent V 0 0 p)) (max 1 Bd) (θ / 2) at hH
  rw [hJ, hV, max_eq_right hBd] at hH
  refine ⟨hH, ?_⟩
  intro b nb
  have hB₀ := hOp.2.2.1
  dsimp only at hB₀
  rw [show AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = V from rfl, hJ, hV] at hB₀
  let w : Bp S → ℝ := fun _ => 1
  let M := retainedLinearisingLayerNorm ΩD w b
  have hw := retainedLinearisingWeight_one (S := S) 0 (by norm_num)
  have hM : 0 ≤ M := retainedLinearisingLayerNorm_nonneg ΩD w (fun _ => zero_le_one) b
  have hBound : RetainedPairLayerBound ΩD w (-1) b M := (retainedLinearisingLayerNorm_le ΩD w b hM).1 le_rfl
  have h1 := hB₀ (dirichletH1 hG ΩD U p) (by simp) w 0 le_rfl (by positivity) hw b M hM hBound
  have h0 := hB₀ (dirichletH0 hG ΩD U) (by simp) w 0 le_rfl (by positivity) hw b M hM hBound
  rw [← retainedLayerExtendL_eq] at h0 h1
  exact ⟨(retainedDivergenceFixedResponse_field_le U β (dirichletH0 hG ΩD U (retainedLayerExtendL ΩD b))).trans h0,
    (retainedDivergenceFixedResponse_field_le U β (dirichletH1 hG ΩD U p (retainedLayerExtendL ΩD b))).trans h1⟩

/-- The same divergence operators provide H₀, H₁ and the linearising Hπ
with their common uniform coefficient. -/
theorem retained_critical_supported_lift_bounds (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (p : Forms) (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hm : 2 ≤ S.mM)
    (hRM : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ))
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → current (aC S) hG U μ x = p μ x)
    {δ Bg θ Bd κRef γb CT β γ CQ : ℝ} (hθ : 0 ≤ θ) (hBd : 1 ≤ Bd)
    (hOp : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p
      δ Bg θ Bd κRef γb CT 0 β γ CQ) :
    let J := current (aC S) hG U
    RetainedLinearisingHBound ΩD U (retainedLinearisingHpi hG ΩD U J) Bd (θ / 2) ∧
    ∀ b : retainedLayerBonds S ΩD → Mat,
      let nb := Bd * retainedLinearisingLayerNorm ΩD (fun _ => 1) b
      landauFieldNorm U (fun _ => 1) (dirichletH0 hG ΩD U (retainedLayerExtendL ΩD b)) ≤ nb ∧
      landauFieldNorm U (fun _ => 1) (dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)) ≤ nb := by
  intro J
  have hOperators := retained_pair_operator_locality hG ΩD U U J p hWide hm hRM (fun _ _ _ => rfl) hp
  have hHπ : dirichletHpi hG ΩD U J = dirichletHpi hG ΩD U p := hOperators.2.2.2.2.2.1
  have hH₁ : dirichletH1 hG ΩD U J = dirichletH1 hG ΩD U p := hOperators.2.2.2.2.2.2.2.2.2.1
  have hH : retainedLinearisingHpi hG ΩD U J = retainedLinearisingHpi hG ΩD U p := by
    unfold retainedLinearisingHpi
    rw [hHπ]
  rw [hH]
  obtain ⟨hB,hLift⟩ := retained_critical_supported_lift_bounds_at_value hG ΩD U p hθ hBd hOp
  refine ⟨hB,?_⟩
  intro b nb
  rw [hH₁]
  exact hLift b

end

end CoreLean.WalkLocal
