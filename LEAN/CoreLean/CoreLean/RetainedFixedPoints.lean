module

public import CoreLean.RetainedDivergenceFixedPoints
public import CoreLean.RetainedLinearising
public import CoreLean.RetainedLandauOperatorsCommonConstants
public import CoreLean.RetainedFixedPointsSupport

@[expose] public section

/-! The two fixed points at a bounded second entry. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet WalkBridge Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Pair" => Forms × Forms
local notation "DivergenceChart" => Forms × Tensors × Scalars × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The two physical maps of the manuscript, at a bounded regular
second entry and the actual correction of the linearising proposition. -/
def RetainedTwoFixedPointsAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (D : Forms → Rows[ΩD]) (γ a₄ C₆ : ℝ) : Prop :=
  let V (W : Forms) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) W)
  let n := landauFieldNorm (V X) (fun _ => 1)
  let Q := retainedLinearisingAverage ΩD (V X)
  let R := RsD S hG (fun _ => True) LogU (V X) 1 (S.ef ⁻¹' ΩD)
  let Ds := retainedFluctuationDs hG ΩD (V X)
  let z₀ := (X,J)
  let Φ₀ := retainedDivergenceFixedMapZero hG ΩD (V X) J D
  let Φ₁ := retainedDivergenceFixedMapOne hG ΩD (V X) J D
  γ ≤ a₄ / C₆ →
    ∃ (Df : (Forms × Forms) × Forms → Rows[ΩD]) (F₀ F₁ : (Forms × Forms) × Lie[hG] → Forms),
      (∀ A : Lie[hG], landauValueNorm (fun _ => 1) (-1) A.val ≤ 2*a₄ →
        AnalyticAt ℂ Df (z₀,A.val) ∧ Df (z₀,A.val) = D A.val) ∧
      ∀ B : Lie[hG], n B.val ≤ a₄ →
        let z := (z₀,B)
        RetainedDivergenceFixedOnBall hG (V X) a₄ (Φ₀ B) (F₀ z) ∧
        RetainedDivergenceFixedOnBall hG (V X) a₄ (Φ₁ B) (F₁ z) ∧
        AnalyticAt ℂ F₀ z ∧ AnalyticAt ℂ F₁ z ∧
        (∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapZero hG ΩD (V q.1.1) q.1.2 (fun W => Df (q.1,W))
          q.2 (retainedLieProjection hG (F₀ q)) = F₀ q) ∧
        (∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapOne hG ΩD (V q.1.1) q.1.2 (fun W => Df (q.1,W))
          q.2 (retainedLieProjection hG (F₁ q)) = F₁ q) ∧
        n (F₀ z) ≤ C₆*(γ+n B.val^2) ∧ n (F₁ z) ≤ C₆*(γ+n B.val^2) ∧
        Q (F₀ z) = 0 ∧ (J = current (aC S) hG (V X) → Q (F₁ z) = 0 ∧ R (Ds (F₁ z)) = 0)

/-- The uniform two fixed points proposition on the globally regular
Landau chart, with the inherited wide-torus walk condition. -/
def RetainedTwoFixedPointsTheorem (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ (M₁ R₁ : ℕ) (ϱb a₂ a₃ δ₂ C₅ a₄ C₆ : ℝ),
    10 ≤ M₁ ∧ 21*L ≤ R₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < δ₂ ∧ 0 ≤ C₅ ∧
    0 < a₄ ∧ a₄ ≤ a₃/4 ∧ 1 ≤ C₆ ∧
    ∀ (S : SeqDom), S.L = L → M₁ ≤ S.L^S.mM → R₁ ≤ S.R →
      ϱb ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L^S.mM) (hR : 12*S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
      0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
      (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x^3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
    ∃ D, RetainedLinearisingAt hG ΩD U X J a₃ δ₂ C₅ D ∧
      RetainedTwoFixedPointsAt hG ΩD U X J D γ a₄ C₆

/-- Restriction of the divergence construction to a bounded second
entry and the smaller ball of the bounded-current proposition. -/
theorem retained_two_fixed_points_at_of_divergence (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X J : Forms) (D : Forms → Rows[ΩD])
    {β B θ c₄ κ κ' a₃' a₄d C₄d C₆d γ K a₃ δ₂ C₅ a₄ : ℝ}
    (hγ : 0 ≤ γ) (hK : 1 ≤ K) (hCd : 1 ≤ C₆d) (ha₄ : 0 < a₄) (hBall : a₄ ≤ a₄d)
    (hCut : 4*a₄ ≤ min a₃ (retainedLinearisingRadius S.L c₄ κ κ' B)) (hMargin : C₆d*a₄ ≤ 1/6)
    (hD : RetainedLinearisingAt hG ΩD U X J a₃ δ₂ C₅ D)
    (hDivergence : RetainedDivergenceFixedPointsAt hG ΩD U X 0 0 J β (K*γ) B θ c₄ κ κ' a₃' a₄d C₄d C₆d)
    {B₁ δ₁ : ℝ} (hFluct : RetainedFluctuationClaims hG ΩD U X J B₁ δ₁) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    (∀ f : Forms, piF1 hG (S.ef ⁻¹' ΩD) f = f → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) LogU V f c.val ∈ G.lieC) →
    RetainedTwoFixedPointsAt hG ΩD U X J D γ a₄ (6*K*C₆d) := by
  intro V hQ
  unfold RetainedTwoFixedPointsAt
  intro V' n Q R Ds p Φ₀ Φ₁ hγsmall
  let γd := K*γ
  let q₀ : DivergenceChart := (X,0,0,J)
  let Jd := landauDivergenceCurrent V 0 0 J
  let R₀ := retainedLinearisingRadius S.L c₄ κ κ' B
  have hJ : Jd = J := CoreLean.WalkLocal.retained_divergence_value_only_current V J
  have hCd₀ : 0 < C₆d := zero_lt_one.trans_le hCd
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hγd : C₆d*γd ≤ a₄/6 := by
    have h := (le_div_iff₀ (show 0 < 6*K*C₆d by positivity)).1 hγsmall
    dsimp only [γd]
    nlinarith only [h]
  have hγd' : K*γ ≤ a₄d/C₆d := by
    apply (le_div_iff₀ hCd₀).2
    change γd*C₆d ≤ a₄d
    linarith only [hγd,hBall,ha₄]
  obtain ⟨D₀,hLd,hLd',hLjoint,src₀,src₁,hSrc,hFixed⟩ := hDivergence
  obtain ⟨A₀,A₁,hAt,_⟩ := hFixed hγd'
  let D' (A : Forms) := D₀ (q₀,A)
  have hD' : RetainedLinearisingAt hG ΩD U X J R₀ θ
      ((1+κ')*(1+B)*(2*κ+18*κ'+72*S.L/c₄)) D' := by
    change RetainedLinearisingAt hG ΩD U X Jd R₀ θ _ D' at hLd'
    rwa [hJ] at hLd'
  have hEq (A : Lie[hG]) (hA : landauValueNorm (fun _ => 1) (-1) A.val ≤ min a₃ R₀) :
      D A.val = D' A.val :=
    retained_bounded_linearising_agree hG ΩD U X J D D' hD hD' A hA
  let I (x : Pair) : DivergenceChart := (x.1,0,0,x.2)
  let ID (q : Pair × Forms) : DivergenceChart × Forms := (I q.1,q.2)
  let IF (q : Pair × Lie[hG]) : DivergenceChart × Lie[hG] := (I q.1,q.2)
  have hI (x : Pair) : AnalyticAt ℂ I x :=
    analyticAt_fst.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_snd))
  have hID (x : Pair × Forms) : AnalyticAt ℂ ID x :=
    ((hI x.1).comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
  have hIF (x : Pair × Lie[hG]) : AnalyticAt ℂ IF x :=
    ((hI x.1).comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
  let Df (q : Pair × Forms) := D₀ (ID q)
  let F₀ (q : Pair × Lie[hG]) := A₀ (IF q)
  let F₁ (q : Pair × Lie[hG]) := A₁ (IF q)
  refine ⟨Df,F₀,F₁,?_,?_⟩
  · intro A hA
    have hAr : landauValueNorm (fun _ => 1) (-1) A.val ≤ min a₃ R₀ := by
      exact hA.trans ((show 2*a₄ ≤ 4*a₄ by linarith only [ha₄]).trans hCut)
    have h := (hLjoint A (hAr.trans (min_le_right _ _))).1
    exact ⟨h.comp (f := ID) (hID (p,A.val)),(hEq A hAr).symm⟩
  · intro Abar hAbar
    let z := (p,Abar)
    let n₀ := landauFieldNorm V (fun _ => 1)
    let nd := retainedDivergenceFixedResponse V β
    let Φ₀' := retainedDivergenceFixedMapZero hG ΩD V J D' Abar
    let Φ₁' := retainedDivergenceFixedMapOne hG ΩD V J D' Abar
    have hA : n₀ Abar.val ≤ a₄ := hAbar
    obtain ⟨hF₀,hF₁,hAn₀,hAn₁,hG₀,hG₁,hQ₀,hN₀,hN₁⟩ := hAt Abar (hA.trans hBall)
    change RetainedDivergenceFixedOnBall hG V a₄d (retainedDivergenceFixedMapZero hG ΩD V Jd D' Abar) (F₀ z) at hF₀
    change RetainedDivergenceFixedOnBall hG V a₄d (retainedDivergenceFixedMapOne hG ΩD V Jd D' Abar) (F₁ z) at hF₁
    rw [hJ] at hF₀ hF₁
    have hMaps (A : Lie[hG]) (hAA : n₀ A.val ≤ a₄) : Φ₀ Abar A = Φ₀' A ∧ Φ₁ Abar A = Φ₁' A := by
      have h := landauFieldNorm_sub_le V (fun _ => 1) (fun _ => zero_le_one) A.val (-Abar.val)
      have hAplus : n₀ (A+Abar).val ≤ n₀ A.val+n₀ Abar.val := by
        simpa only [n₀,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using h
      have hAA' : landauValueNorm (fun _ => 1) (-1) (A+Abar).val < min a₃ R₀ :=
        ((le_max_left _ _).trans hAplus).trans_lt (by linarith only [hAA,hA,ha₄,hCut])
      exact retained_bounded_fixed_maps_agree hG ΩD V J D D' hEq A Abar hAA'
    have hBefore : C₆d*(γd+n₀ Abar.val^2) ≤ a₄/3 := by
      have hA₀ := landauFieldNorm_nonneg V (fun _ => 1) (fun _ => zero_le_one) Abar.val
      have hA2 : n₀ Abar.val^2 ≤ a₄^2 := pow_le_pow_left₀ hA₀ hA 2
      have hSq : C₆d*n₀ Abar.val^2 ≤ a₄/6 := by
        have h := mul_le_mul_of_nonneg_right hMargin ha₄.le
        exact (mul_le_mul_of_nonneg_left hA2 hCd₀.le).trans (by nlinarith only [h])
      nlinarith only [hγd,hSq]
    have hSz₀ : n₀ (F₀ z) ≤ C₆d*(γd+n₀ Abar.val^2) :=
      (retainedDivergenceFixedResponse_field_le V β (F₀ z)).trans hN₀
    have hSz₁ : n₀ (F₁ z) ≤ C₆d*(γd+n₀ Abar.val^2) :=
      (retainedDivergenceFixedResponse_field_le V β (F₁ z)).trans hN₁
    have h0 := retained_bounded_fixed_on_smaller_ball hG V (Φ₀ Abar) Φ₀' (F₀ z) hBall
      (fun A hA => (hMaps A hA).1) hF₀ (hSz₀.trans hBefore)
    have h1 := retained_bounded_fixed_on_smaller_ball hG V (Φ₁ Abar) Φ₁' (F₁ z) hBall
      (fun A hA => (hMaps A hA).2) hF₁ (hSz₁.trans hBefore)
    have hSize : C₆d*(γd+n₀ Abar.val^2) ≤ (6*K*C₆d)*(γ+n₀ Abar.val^2) := by
      have hγ₀ : 0 ≤ γ := hγ
      have hKγ : γd ≤ (6*K)*γ :=
        mul_le_mul_of_nonneg_right (by linarith only [hK]) hγ₀
      have hKA : n₀ Abar.val^2 ≤ (6*K)*n₀ Abar.val^2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hK])
      exact (mul_le_mul_of_nonneg_left (add_le_add hKγ hKA) hCd₀.le).trans_eq (by ring)
    have ht : Tendsto IF (𝓝 z) (𝓝 (q₀,Abar)) := (hIF z).continuousAt
    have hGerm₀ : ∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapZero hG ΩD (V' q.1.1) q.1.2
        (fun W => Df (q.1,W)) q.2 (retainedLieProjection hG (F₀ q)) = F₀ q := by
      filter_upwards [ht.eventually hG₀] with q hq
      simpa only [IF,I,F₀,Df,ID,CoreLean.WalkLocal.retained_divergence_value_only_current] using hq
    have hGerm₁ : ∀ᶠ q in 𝓝 z, retainedDivergenceFixedMapOne hG ΩD (V' q.1.1) q.1.2
        (fun W => Df (q.1,W)) q.2 (retainedLieProjection hG (F₁ q)) = F₁ q := by
      filter_upwards [ht.eventually hG₁] with q hq
      simpa only [IF,I,F₁,Df,ID,CoreLean.WalkLocal.retained_divergence_value_only_current] using hq
    refine ⟨h0,h1,hAn₀.comp (f := IF) (hIF z),hAn₁.comp (f := IF) (hIF z),
      hGerm₀,hGerm₁,hSz₀.trans hSize,hSz₁.trans hSize,hQ₀,?_⟩
    intro hJphys
    let C := retainedFluctuationCovariance hG ΩD V J
    let F := F₁ z
    let Nπ := retainedPotentialGradient hG (fun A => retainedPotentialPi hG ΩD V J D A.val)
      (retainedLieProjection hG F + Abar)
    have hF : -C J - C Nπ = F := h1.2.2.2.2.2
    have hRange : C (-J-Nπ) = F := by rw [map_sub,map_neg,hF]
    change Q F = 0 ∧ R (Ds F) = 0
    rw [← hRange]
    exact retained_bounded_fluctuation_range hG ΩD U X J hFluct hQ hJphys (-J-Nπ)

omit [NeZero N] in
private theorem bounded_parameters_cast {L L' : ℕ} (h : L = L')
    (P : RetainedPropagatorCorollaryParameters L) (c : ℝ) :
    ((h ▸ P).size.R_sf = P.size.R_sf) ∧
    ((h ▸ P).size.m₁ = P.size.m₁) ∧ (h ▸ P).cutoff N c = P.cutoff N c := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- The two fixed points at a bounded regular Landau pair. The
Hölder exponent used for the divergence specialization is fixed. -/
theorem retained_two_fixed_points (T : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    RetainedTwoFixedPointsTheorem hG T.L := by
  let L := T.L
  let cAvg : ℝ := 1
  let c₆ := min (1/512 : ℝ) ((48*Real.sqrt N)⁻¹)
  let cS := retainedVectorSchauderGaugeCutoff N
  let β : ℝ := 1/2
  let K := 4*(L : ℝ)^3
  let kReg := 30*(N : ℝ)*(L : ℝ)^3
  have hL : 3 ≤ L := T.three_le_L
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast T.Lpos
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact (show (1 : ℝ) ≤ 4 by norm_num).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL₁.le))
  have hkReg : 1 ≤ kReg := by
    dsimp only [kReg]
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hN₁) (one_le_pow₀ hL₁.le)
  have hcAvg : 0 < cAvg := zero_lt_one
  have hc₆ : 0 < c₆ := by dsimp only [c₆]; positivity
  have hcS : 0 < cS := by dsimp only [cS,retainedVectorSchauderGaugeCutoff]; positivity
  obtain ⟨P,cPair,θ,ϱD,hcPair,hθ,hRate,hθr,hDiv⟩ :=
    retained_divergence_fixed_points_with_operators G hGc hG hconn T (cAvg := cAvg) (c₆ := c₆)
      (cS := cS) hcAvg hc₆.le (min_le_left _ _) (min_le_right _ _) le_rfl
  obtain ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄d,C₄d,C₆d,hcDiv,hcDivp,hBd,hc₄,hκ,hκ',ha₃',ha₃'r,
    ha₄d,ha₄d',hC₄d,hC₆d,hDivAt⟩ :=
    hDiv β (by dsimp only [β]; norm_num) (by dsimp only [β]; norm_num)
  obtain ⟨MF,RF,hMF,hRF,ϱF,aF,δ₁,B₁,haF,hδ₁,hB₁,_,_,_,_,_,_,Bβ,Bmix,_,hFluctAt⟩ :=
    retained_landau_and_fluctuation_theorems T G hGc hG hconn
      (ā₀ := 1) (cPair := cPair) (c₄ := cAvg) (cRS := 1) (cDiv := cDiv)
      zero_lt_one hcPair hcAvg zero_lt_one hcDiv
  obtain ⟨ML,RL,ϱL,aL,a₃,δ₂,C₅,hML,hRL,haL,ha₃,hδ₂,_,hC₅,hLinearAt⟩ :=
    retained_linearising T G hGc hG hconn hδ₁
  let cSet := retainedRegularSettingCutoff P N cPair cAvg c₆ cS
  let m := max P.size.m₁ 2
  let M₁ := max MF (max ML (L^m))
  let R₁ := max RF (max RL P.size.R_sf)
  let ϱSel := max ϱD (max (4*(L : ℝ)^2) (T.toContSeq.r1 (1/2) (θ/2)))
  let ϱb := max ϱF (max ϱL ϱSel)
  let a₂ := min aF (min aL (min (cSet/kReg) (cDiv/K)))
  let a₃d := retainedLinearisingRadius L c₄ κ κ' Bd
  let a₄ := min a₄d (min (a₃/4) (min (a₃d/4) (1/(6*C₆d))))
  let C₆ := 6*K*C₆d
  have hCut := (retained_propagator_corollary_cutoff_bounds (N := N) T.Lpos P hcAvg).1
  have hcSet : 0 < cSet := by unfold cSet retainedRegularSettingCutoff; positivity
  have ha₂ : 0 < a₂ := by
    dsimp only [a₂]
    exact lt_min haF (lt_min haL (lt_min (div_pos hcSet (zero_lt_one.trans_le hkReg))
      (div_pos hcDiv (zero_lt_one.trans_le hK))))
  have ha₃d : 0 < a₃d := ha₃'.trans_le ha₃'r
  have hC₆d₀ : 0 < C₆d := zero_lt_one.trans_le hC₆d
  have ha₄ : 0 < a₄ := lt_min ha₄d (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ha₄₁ : a₄ ≤ a₄d := min_le_left _ _
  have ha₄₂ : a₄ ≤ a₃/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₄₃ : a₄ ≤ a₃d/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₄₄ : a₄ ≤ 1/(6*C₆d) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMargin : C₆d*a₄ ≤ 1/6 := by
    have h := (le_div_iff₀ (show 0 < 6*C₆d by positivity)).1 ha₄₄
    linarith only [h]
  have hC₆ : 1 ≤ C₆ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hK) hC₆d
  refine ⟨M₁,R₁,ϱb,a₂,a₃,δ₂,C₅,a₄,C₆,hMF.trans (le_max_left _ _),hRF.trans (le_max_left _ _),
    ha₂,ha₃,hδ₂,hC₅,ha₄,ha₄₂,hC₆,?_⟩
  intro S hSL hM hR hSep hWalk ΩD hWide hGrid U α₀ hα₀ hU hReg X J α₁ γ hα₁ hγ hX hXc hJc hJ hSmall
  have hRF' : RF ≤ S.R := (le_max_left _ _).trans hR
  have hRL' : RL ≤ S.R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hMF' : MF ≤ S.L^S.mM := (le_max_left _ _).trans hM
  have hML' : ML ≤ S.L^S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hSepF := (le_max_left _ _).trans hSep
  have hSepL := ((le_max_left _ _).trans (le_max_right _ _)).trans hSep
  have hSepSel := ((le_max_right _ _).trans (le_max_right _ _)).trans hSep
  obtain ⟨D,hD,_⟩ := hLinearAt S hSL hML' hRL' hSepL hWalk ΩD hWide hGrid U α₀ hα₀ hU hReg
    X J α₁ γ hα₁ hγ hX hXc hJc hJ
    (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_,hFluct⟩ := hFluctAt S hSL hMF' hRF' hSepF hWalk ΩD hWide hGrid U α₀ hα₀ hU hReg
    X J α₁ γ hα₁ hγ hX hXc hJc hJ (hSmall.trans (min_le_left _ _))
  let P' : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ P
  have hCast := bounded_parameters_cast (N := N) hSL.symm P cAvg
  have hRP : P'.size.R_sf ≤ S.R := hCast.1.trans_le
    (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  have hmP : P'.size.m₁ ≤ S.mM := by
    have hM' : L^m ≤ S.L^S.mM := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
    have hM'' : L^m ≤ L^S.mM := by simpa only [hSL] using hM'
    have hp : (L : ℝ)^m ≤ (L : ℝ)^S.mM := by exact_mod_cast hM''
    exact hCast.2.1.trans_le ((le_max_left _ _).trans ((pow_le_pow_iff_right₀ hL₁).1 hp))
  have hTor : 16 ≤ ellT S.L S.mT := by
    have hp : 1 ≤ S.L^S.mM := Nat.succ_le_of_lt (pow_pos S.Lpos _)
    have hi : 8 ≤ S.L^S.mT := by omega
    unfold ellT
    exact_mod_cast (Nat.mul_le_mul_left 2 hi)
  have hSr : (S.L : ℝ) = L := by exact_mod_cast hSL
  have hSumEq : S.toContSeq.r1 (1/2) (θ/2) = T.toContSeq.r1 (1/2) (θ/2) := by
    simp only [Summation.ContSeq.r1,show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl,hSL]
  have hSepP : max ϱD (max (4*(S.L : ℝ)^2) (S.toContSeq.r1 (1/2) (θ/2))) ≤
      ((S.R*S.L^S.mM : ℕ) : ℝ) := by
    rw [hSr,hSumEq]
    exact hSepSel
  have hGeo : RetainedPairSettingGeometry G ΩD U P' θ ϱD :=
    ⟨hWide,hRP,hSepP,hTor,Or.inl ⟨hmP,hGrid⟩⟩
  have hReg' : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) := by
    intro j hj c s hCube _
    exact hReg j hj c s hCube (fun _ _ => Set.mem_univ _)
  have hX' : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ :=
    ⟨fun j i x _ => hX.value j i x trivial,fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  have hCutEq : retainedRegularSettingCutoff P' N cPair cAvg c₆ cS = cSet := by
    have hPC : P'.cutoff N cAvg = P.cutoff N cAvg := hCast.2.2
    have hSr' : (S.L : ℝ) = T.L := hSr
    unfold cSet retainedRegularSettingCutoff
    rw [hPC,hSr']
  have hBudget : 30*(N : ℝ)*(S.L : ℝ)^3*(S.L : ℝ)^S.mM*α₀+α₁ ≤
      retainedRegularSettingCutoff P' N cPair cAvg c₆ cS := by
    have hB : (S.L : ℝ)^S.mM*α₀ + α₁ ≤ cSet/kReg :=
      (le_add_of_nonneg_right hγ).trans
        (hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hh := (le_div_iff₀ (zero_lt_one.trans_le hkReg)).1 hB
    have hα : α₁ ≤ kReg*α₁ := le_mul_of_one_le_left hα₁ hkReg
    rw [hCutEq]
    rw [show 30*(N : ℝ)*(S.L : ℝ)^3 = kReg by dsimp only [kReg]; rw [hSr]]
    linarith only [hh,hα]
  let εp := 30*Real.sqrt N*(S.L : ℝ)^3*(S.L : ℝ)^S.mM*α₀
  have hBg : RetainedPairBackgroundSetting G ΩD U X P' cPair cAvg c₆ cS θ ϱD α₀ α₁ εp :=
    (retained_regular_pair_setting hG hGc hconn P' cPair cAvg c₆ cS θ ϱD hcAvg
      ΩD U hGeo hU α₀ hα₀ hReg' X α₁ hα₁ (fun i x _ => hXc i x) hX' hBudget).1
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  have hγd₀ : 0 ≤ K*γ := mul_nonneg (zero_le_one.trans hK) hγ
  have hγd : K*γ ≤ cDiv := by
    have hγ' : γ ≤ cDiv/K :=
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg (by positivity) hα₀) hα₁)).trans
        (hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    exact (mul_comm K γ).trans_le ((le_div_iff₀ (zero_lt_one.trans_le hK)).1 hγ')
  have hSource := retained_bounded_current_source hG V J β (K*γ) hγd₀ hJc
    (fun i x => (hJ i x).trans (le_mul_of_one_le_left hγ hK))
  obtain ⟨hFixed,a,CQ,κRef,γb,CT,CP,CR,r₃,C₂,C₃,C_Q,C_Q',_,_,_,_,hChart,_,_⟩ :=
    hDivAt S hSL ΩD U X 0 0 J α₀ α₁ εp (K*γ) hγd₀ hγd hBg (Or.inl hWalk) hSource
  have hRad : retainedLinearisingRadius S.L c₄ κ κ' Bd = a₃d := by rw [hSL]
  have hCut' : 4*a₄ ≤ min a₃ (retainedLinearisingRadius S.L c₄ κ κ' Bd) := by
    rw [hRad]
    exact le_min (by linarith only [ha₄₂]) (by linarith only [ha₄₃])
  exact ⟨D,hD,retained_two_fixed_points_at_of_divergence hG ΩD U X J D hγ hK hC₆d ha₄ ha₄₁
    hCut' hMargin hD hFixed hFluct hChart.vectorAverage⟩

end

end CoreLean.WalkLocal
