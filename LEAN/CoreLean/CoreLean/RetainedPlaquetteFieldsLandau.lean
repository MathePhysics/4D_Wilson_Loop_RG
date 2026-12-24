module

public import CoreLean.RetainedPlaquetteFieldsGeneral
public import CoreLean.RetainedCriticalRegularSolution

@[expose] public section

/-! The Landau induction for the physical continuation on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators Blocks SFBounds WalkLocal WalkBridge
  RetainedGauge LatticePaths BlockFormDirichlet PairConcrete LayerBump RetainedInteriorAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)

/-- The full prefix representative, including its first-order norm
needed by the next correction and all four regional bounds on the support. -/
def RetainedPlaquetteLandauPrefixAt (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S])
    (U₀ U : Cfg[S]) (ε B₂ : ℝ) : Prop :=
  let W := S.ef ⁻¹' ΩD
  ∃ (u : Fine[S] → Matˣ) (A : Forms[S]),
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ W, u x = 1) ∧ RetainedGauge.Admissible S .mean U₀ u ∧
    (∀ μ x, A μ x ∈ G.lie) ∧ (∀ μ x, ¬ SupportCont.BondOf W μ x → A μ x = 0) ∧
    U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A) ∧
    InLandauGauge S hG ΩD U₀ A ∧ landauFieldNorm U₀ (fun _ => 1) A ≤ B₂*ε ∧
    RegionalGaugeBoundsOn W U₀ A (B₂*ε) ∧
    relativeAverage S U₀ A = constraintField S .mean (layerData S U) (layerData S U₀)

theorem RetainedPlaquetteLandauPrefixAt.toSupported (hG : G.LieInput)
    {ΩD : Set Torus[S]} {U₀ U : Cfg[S]} {ε B₂ : ℝ}
    (h : RetainedPlaquetteLandauPrefixAt S hG ΩD U₀ U ε B₂) :
    RetainedPlaquetteLandauSupportedAt (S := S) hG ΩD U₀ U ε B₂ := by
  obtain ⟨u,A,hu,hOff,hAdm,hA,hAsupp,hMove,hGauge,_,hReg,hData⟩ := h
  exact ⟨u,A,hu,hOff,hAdm,hA,hAsupp,fun μ x _ => congrFun (congrFun hMove μ) x,
    hGauge,fun j hj μ x hx hIn => hReg j hj μ x hx hIn.1,fun c => congrFun hData c.val⟩

private theorem plaquette_landau_prefix_mono (hG : G.LieInput)
    {ΩD : Set Torus[S]} {U₀ U : Cfg[S]} {ε B₂ ε' B₂' : ℝ}
    (h : RetainedPlaquetteLandauPrefixAt S hG ΩD U₀ U ε B₂) (hSize : B₂*ε ≤ B₂'*ε') :
    RetainedPlaquetteLandauPrefixAt S hG ΩD U₀ U ε' B₂' := by
  obtain ⟨u,A,hu,hOff,hAdm,hA,hAsupp,hMove,hGauge,hNorm,hReg,hData⟩ := h
  refine ⟨u,A,hu,hOff,hAdm,hA,hAsupp,hMove,hGauge,hNorm.trans hSize,?_,hData⟩
  intro j hj μ x hx hW
  obtain ⟨hV,hD,hC,hL⟩ := hReg j hj μ x hx hW
  exact ⟨hV.trans hSize,fun ν => (hD ν).trans hSize,hC.trans hSize,hL.trans hSize⟩

/-- The initial prefix uses the same logarithm and coefficient as on
the torus, with the exterior condition recovered by admissibility. -/
theorem retained_plaquette_landau_base_prefix (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (ΩD : Set Torus[S]) (U₀ U : Cfg[S]) (δ : ℝ),
      let T := S.truncate 0
      let W := S.ef ⁻¹' ΩD
      WideDom T W → RetainedPropagatorInvertible hG (S := T) ΩD U₀ →
      LatticeKappa.IsGField G U₀ → LatticeKappa.IsGField G U →
      (∀ μ x, ¬SupportCont.BondOf W μ x → U μ x = U₀ μ x) →
      0 ≤ δ → δ ≤ r →
      (∀ c : LBond T, ‖((layerData T U c * (layerData T U₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
      RetainedPlaquetteLandauPrefixAt T hG ΩD U₀ U δ (18*Real.pi) := by
  obtain ⟨r₀,hr₀,hInitial⟩ := retained_landau_initial G hG hGc
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let r := min r₀ (Real.log 2 / (36*Real.pi+1))
  refine ⟨r,lt_min hr₀ (div_pos hlog (by positivity)),?_⟩
  intro S ΩD U₀ U δ T W hWide hInv hU₀ hU hOff hδ hδr hData
  obtain ⟨u,A,hu,hAdm,hA,hMove,hGauge,hReg,hEq⟩ :=
    hInitial S ΩD U₀ U δ hWide hInv hU₀ hU hδ (hδr.trans (min_le_left _ _)) hData
  have hδbound : 18*Real.pi*δ < Real.log 2 := by
    have H := (le_div_iff₀ (show 0 < 36*Real.pi+1 by positivity)).1 (hδr.trans (min_le_right _ _))
    nlinarith only [H,mul_nonneg Real.pi_pos.le hδ,hδ,hlog]
  have hSmall (μ : Fin 4) (x : Fine[S]) : ‖aC T • A μ x‖ < Real.log 2 := by
    rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos T).le]
    have h0 := (hReg 0 (Nat.zero_le _) μ x
      (by rw [truncate_Ω_of_le _ le_rfl,S.Ω_zero]; exact Set.mem_univ _)).1
    have he : sp T.L T.k 0 = a0 T := by simp [sp,a0]
    rw [he] at h0
    exact h0.trans_lt hδbound
  have hCollar : SupportCollar T W := by
    intro x y hy _
    rw [truncate_Ω_of_lt S (by decide : 0 < 1)] at hy
    exact hy.elim
  obtain ⟨huOut,hAOut⟩ := retained_plaquette_representative_support (S := T) hCollar U₀ U u A hAdm hOff hMove hSmall
  exact ⟨u,A,hu,huOut,hAdm,hA,hAOut,hMove,hGauge,
    critical_regular_field_norm_of_regional T U₀ A hReg,fun j hj μ x hx _ => hReg j hj μ x hx,hEq⟩

/-- The constraint equation and the improved bounds after a positive-depth correction. -/
def RetainedPlaquetteLandauImproveAt (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S])
    (U₀ U : Cfg[S]) (α₀ α₁ α₂ B₂ : ℝ) : Prop :=
  ∀ (u : Fine[S] → Matˣ) (A : Forms[S]),
    (∀ x, u x ∈ G.carrier) → (∀ μ x, A μ x ∈ G.lie) → RetainedGauge.Admissible S .mean U₀ u →
    U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A) →
    InLandauGauge S hG ΩD U₀ A → piF1 hG (S.ef ⁻¹' ΩD) A = A →
    (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ α₂) →
    relativeAverage S U₀ A = constraintField S .mean (layerData S U) (layerData S U₀) ∧
      landauFieldNorm U₀ (fun _ => 1) A ≤ B₂*(α₀+α₁) ∧
      RegionalGaugeBoundsOn (S.ef ⁻¹' ΩD) U₀ A (B₂*(α₀+α₁))

/-- Correct a supported representative and use the exact constraint
and a priori bounds on the next prefix. -/
theorem retained_plaquette_landau_prefix_successor (hG : G.LieInput) (ΩD : Set Torus[S]) (U₀ U : Cfg[S])
    {m : ℕ} (hm : m ≤ S.k) {α₀ α₁ αPrev cₐ Cₐ B₂ : ℝ}
    (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (hOff : ∀ μ x, ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x)
    (hβ : 0 ≤ B₂*(α₀+αPrev)) (hβSmall : B₂*(α₀+αPrev) ≤ cₐ)
    (hLog : Cₐ*(B₂*(α₀+αPrev)) < Real.log 2)
    (hPrev : RetainedPlaquetteLandauPrefixAt (S.truncate (m-1)) hG ΩD U₀ U (α₀+αPrev) B₂)
    (hCorrection : RetainedLandauCorrectionAt S hG ΩD U₀ m cₐ Cₐ)
    (hAx : InAxialGauge (S.truncate m) .mean U₀ U)
    (hImprove : RetainedPlaquetteLandauImproveAt (S.truncate m) hG ΩD U₀ U α₀ α₁
      (Cₐ*(B₂*(α₀+αPrev))) B₂) :
    RetainedPlaquetteLandauPrefixAt (S.truncate m) hG ΩD U₀ U (α₀+α₁) B₂ := by
  let T := S.truncate m
  let T₁ := S.truncate (m-1)
  let β := B₂*(α₀+αPrev)
  obtain ⟨u₁,A₁,hU₁,_,hAdm₁,hA₁,_,hAct₁,_,hNorm₁,_,_⟩ := hPrev
  have hAct₁S : U.gauge (fun x => (u₁ x)⁻¹) = AverageHolo.moveC U₀ (aC S • A₁) := hAct₁
  have hRestore : (AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁ = U := by
    rw [← hAct₁S]
    simpa only [inv_inv] using RelativeAverage.gauge_gauge_inv U (fun x => (u₁ x)⁻¹)
  have hInput (j : ℕ) (hj : j ≤ m) (μ : Fin 4) (x : Fine[S]) (hx : S.ef x ∈ S.Ω j) :
      let a := sp S.L S.k (min j (m-1))
      a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a^2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β := by
    let ℓ := min j (m-1)
    have hℓ : ℓ ≤ S.k := (min_le_left _ _).trans (hj.trans hm)
    have hx₁ : T₁.ef x ∈ T₁.Ω ℓ := by
      rw [show T₁.Ω ℓ = S.Ω ℓ from truncate_Ω_of_le S (min_le_right _ _)]
      exact S.Ω_anti (min_le_left _ _) hx
    have hSpace := regional_spacing_le (S := T₁) hℓ hx₁
    have hFine := gauge_field_norm_pointwise (S := T₁) U₀ A₁ hNorm₁ μ x
    exact ⟨(mul_le_mul_of_nonneg_right hSpace (norm_nonneg _)).trans hFine.1,fun ν =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Lattices.sp_pos S.Lpos ℓ).le hSpace 2)
        (norm_nonneg _)).trans (hFine.2 ν)⟩
  have hAx₁ : InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) := by
    rwa [hRestore]
  obtain ⟨lam,A,hLam,hA,hAdm,hChange,hGauge,_,_,hVal⟩ :=
    hCorrection A₁ u₁ β hβ hβSmall hA₁ hU₁ hInput hAdm₁ hAx₁
  let u' (x : Fine[S]) : Matˣ := expU (Complex.I • lam x)
  let u (x : Fine[S]) : Matˣ := u₁ x * u' x
  have hu (x : Fine[S]) : u x ∈ G.carrier :=
    G.carrier.mul_mem (hU₁ x) (RelativeAverage.exp_mem_of_lie G (hLam x))
  have hMove : U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC T • A) := by
    have he : U.gauge (fun x => (u x)⁻¹) =
        (U.gauge (fun x => (u₁ x)⁻¹)).gauge (fun x => (u' x)⁻¹) := by
      funext μ x
      simp only [Config.gauge,u,_root_.mul_inv_rev,inv_inv]
      group
    rw [he,hAct₁S]
    exact hChange
  have hCollarT : SupportCollar T (T.ef ⁻¹' ΩD) := fun x y hy hdist =>
    hCollar x y (RetainedInteriorAveragesTruncation.trunc_subset S m 1 hy) hdist
  have hSmall (μ : Fin 4) (x : Fine[S]) : ‖aC T • A μ x‖ < Real.log 2 := by
    rw [norm_smul,aC,Complex.norm_real,Real.norm_of_nonneg (a0_pos T).le]
    have hx₀ : T.ef x ∈ T.Ω 0 := by rw [T.Ω_zero]; exact Set.mem_univ _
    have hs := regional_spacing_le (S := T) (Nat.zero_le _) hx₀
    have hscale : a0 T = sp T.L T.k 0 := by simp [sp,a0]
    rw [hscale]
    exact ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (hVal μ x)).trans_lt hLog
  obtain ⟨huOut,hAOut⟩ := retained_plaquette_representative_support (S := T) hCollarT U₀ U u A hAdm hOff hMove hSmall
  have hSupport : piF1 hG (T.ef ⁻¹' ΩD) A = A := by
    funext μ x
    change (bondsOf (T.ef ⁻¹' ΩD) μ).indicator (fun y => piProj hG (A μ y)) x = A μ x
    by_cases hx : x ∈ bondsOf (T.ef ⁻¹' ΩD) μ
    · rw [Set.indicator_of_mem hx,proj_of_mem hG (GaugeGroup.lie_subset_lieC (hA μ x))]
    · rw [Set.indicator_of_notMem hx,hAOut μ x hx]
  obtain ⟨hData,hNorm,hReg⟩ := hImprove u A hu hA hAdm hMove hGauge hSupport hVal
  exact ⟨u,A,hu,huOut,hAdm,hA,hAOut,hMove,hGauge,hNorm,hReg,hData⟩

private theorem plaquette_landau_prefix_congr (hG : G.LieInput) {T : SeqDom} (e : S = T)
    {ΩD : Set Torus[S]} {ΩD' : Set Torus[T]} {U₀ U : Cfg[S]} {U₀' U' : Cfg[T]}
    (hD : HEq ΩD ΩD') (h₀ : HEq U₀ U₀') (h : HEq U U') {ε B₂ : ℝ}
    (H : RetainedPlaquetteLandauPrefixAt S hG ΩD U₀ U ε B₂) :
    RetainedPlaquetteLandauPrefixAt T hG ΩD' U₀' U' ε B₂ := by
  cases e
  cases hD
  cases h₀
  cases h
  exact H

/-- Assemble the supported representatives of every prefix using the
same correction and a priori coefficients. -/
theorem retained_plaquette_landau_from_prefixes (hG : G.LieInput) (ΩD : Set Torus[S]) (U₀ U : Cfg[S])
    (α₀ cₐ Cₐ B₂ : ℝ) (α : ℕ → ℝ) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (hOff : ∀ μ x, ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x)
    (hBase : RetainedPlaquetteLandauPrefixAt (S.truncate 0) hG ΩD U₀ U (α₀+α 0) B₂)
    (hAx : ∀ m ≤ S.k, InAxialGauge (S.truncate m) .mean U₀ U)
    (hCorrection : ∀ m ≤ S.k, 0 < m → RetainedLandauCorrectionAt S hG ΩD U₀ m cₐ Cₐ)
    (hImprove : ∀ m ≤ S.k, RetainedPlaquetteLandauImproveAt (S.truncate m) hG ΩD U₀ U α₀ (α m)
      (Cₐ*(B₂*(α₀+α (m-1)))) B₂)
    (hSize : ∀ m ≤ S.k, let β := B₂*(α₀+α (m-1))
      0 ≤ β ∧ β ≤ cₐ ∧ Cₐ*β < Real.log 2) :
    RetainedPlaquetteLandauSupportedAt (S := S) hG ΩD U₀ U (α₀+α S.k) B₂ := by
  have H (m : ℕ) : m ≤ S.k → RetainedPlaquetteLandauPrefixAt (S.truncate m) hG ΩD U₀ U (α₀+α m) B₂ := by
    induction m with
    | zero => exact fun _ => hBase
    | succ m ih =>
      intro hm
      obtain ⟨hβ,hβSmall,hLog⟩ := hSize (m+1) hm
      exact retained_plaquette_landau_prefix_successor hG ΩD U₀ U hm hCollar hOff hβ hβSmall hLog
        (ih ((Nat.le_succ m).trans hm)) (hCorrection (m+1) hm (Nat.succ_pos m))
        (hAx (m+1) hm) (hImprove (m+1) hm)
  exact (plaquette_landau_prefix_congr hG (truncate_full S)
    (ΩD := ΩD) (ΩD' := ΩD) (U₀ := U₀) (U := U) (U₀' := U₀) (U' := U) HEq.rfl HEq.rfl HEq.rfl
    (H S.k le_rfl)).toSupported hG

/-- A real gauge transformation preserves the local plaquette and
current bounds of the continued field. -/
theorem retained_plaquette_gauge_neighbourhood (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    (Z : Set Fine[S]) (U : Cfg[S]) (u : Fine[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    {α : ℝ} (h : RetainedBaseFieldBounds (S := S) hG Z U α) :
    RetainedBaseFieldBounds (S := S) hG Z (U.gauge u) α := by
  intro j hj
  constructor
  · intro μ ν x hx
    rw [plaq_gauge]
    change hs (Ad (u x) (plaq U μ ν x : Mat)-1) ≤ _
    rw [Ad_sub_one,GaugeGroup.hs_Ad (hu x)]
    exact (h j hj).1 μ ν x hx
  · intro μ x hx hy hSix
    rw [gauge_current_covariance hG hComplex (aC S) U u hu]
    change ‖Ad (u x) (current (aC S) hG U μ x)‖ ≤ _
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact (h j hj).2 μ x hx hy hSix

/-- Uniformly recover the retained layer equation and improve the
corrected representative's size using the supplied continuation. -/
theorem retained_plaquette_landau_improve_uniform (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (h : ℕ) (hh : 1 ≤ h)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) :
    ∃ c C B₂ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ B₂ ∧ c < Real.log 2 ∧
      ∀ (S : SeqDom), hS S = h → 21*S.L ≤ S.R →
      (∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      ∀ (m₁ R₁ : ℕ) (ΩD : Set Torus[S]) (Z : Set Fine[S]),
      S.IsWide ΩD → WideDom S (S.ef ⁻¹' ΩD) → RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ U : Cfg[S]) (α₀ α₁ α₂ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → (S.L : ℝ)^S.mM*α₀ ≤ c → α₁ ≤ c → α₂ ≤ c →
        C*(α₀+α₂)*α₂ ≤ α₀+α₁ →
        (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
        (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
        (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → RetainedBaseFieldBounds (S := S) hG Z U α₀ →
        let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
        let V := retainedBaseGaugeExtension (S := S) Z U
        S.toDomSeq.RegWide G S.mM V₀ α₀ (dirichletRegularSites S ΩD) →
        InAxialGauge S .mean V₀ V →
        (∀ q : retainedLayerBonds S ΩD, ‖((layerData S V q.val*(layerData S V₀ q.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ α₁) →
        RetainedPropagatorInvertible hG ΩD V₀ → RetainedGlobalGreenClaims hG ΩD V₀ r B →
        RetainedPlaquetteLandauImproveAt S hG ΩD V₀ V α₀ α₁ α₂ B₂ := by
  obtain ⟨c₀,c₂,C_R,hc₀,hc₂,hCR,hRows⟩ := gauge_apriori_layer_data G hGc hconn h hh
  obtain ⟨ρ,c_rep,hρ,hc_rep,hConstraint⟩ := retained_plaquette_landau_constraint_continued G hG hGc h hh
  let L := (2*h+1 : ℕ)
  let cK := aprioriCutoff L N B c₂
  let a := 1 / (48*Real.sqrt (N : ℝ))
  let s := Real.log 2 / (2*(2*(L : ℝ)+C_R+1))
  let c := min c₀ (min c_rep (min (ρ/(L : ℝ)^2) (min (ρ/(4*(L : ℝ))) (min cK (min a s)))))
  let C := 4*(512*N : ℝ) + 252*((N : ℝ)*Real.sqrt N) + 16*N*2*C_R
  let K := 2*B*((L : ℝ)^3 * (3+16*N*2*(480*(L : ℝ))))
  let B₂ := aprioriRegionalCoefficient L N B K
  have hL : 0 < (L : ℝ) := by dsimp only [L]; positivity
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsN := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N : 0 < (N : ℝ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hc : 0 < c := by
    dsimp only [c,s,a,cK]
    exact lt_min hc₀ (lt_min hc_rep (lt_min (div_pos hρ (by positivity))
      (lt_min (div_pos hρ (by positivity)) (lt_min (aprioriCutoff_pos L hB hc₂)
        (lt_min (one_div_pos.mpr (by positivity)) (div_pos hlog (by positivity)))))))
  have hcLog : c < Real.log 2 := by
    refine (show c ≤ s by simp [c,min_le_iff]).trans_lt ?_
    dsimp only [s]
    apply div_lt_self hlog
    nlinarith only [hL,hCR]
  refine ⟨c,C,B₂,hc,by dsimp only [C]; positivity,hK.trans (le_max_left _ _),hcLog,?_⟩
  intro S hS hR hSize hRM m₁ R₁ ΩD Z hWide hWideF hZ U₀ U α₀ α₁ α₂ hα₀ hα₁ hα₂ hSizes hα₁c hα₂c
    hQuad hU₀ hU hEq hBase₀ hBase V₀ V hReg hAx hData hInv hGreen u A hu hLie hAdm hMove hGauge hSupp hVal
  have hSL : S.L = L := by rw [L_eq S,hS]
  have hSLr : (S.L : ℝ) = (L : ℝ) := by exact_mod_cast hSL
  have hRM₄ : 4*S.L ≤ S.R*S.L^S.mM :=
    (show 4*S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM₂' : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2*S.L ≤ S.R*S.L^S.mM by omega)
  have hα₀c : α₀ ≤ c := by
    have hOne : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact (le_mul_of_one_le_left hα₀ (one_le_pow₀ hOne)).trans hSizes
  have hα₀ρ : (S.L : ℝ)^2*α₀ ≤ ρ := by
    rw [hSLr,mul_comm]
    exact (le_div_iff₀ (pow_pos hL 2)).1 (hα₀c.trans (by simp [c,min_le_iff]))
  have hα₂cut : α₂ ≤ aprioriCutoff S.L N B c₂ := by
    rw [hSL]
    exact hα₂c.trans (show c ≤ cK by simp [c,min_le_iff])
  have hα₂small : α₂ ≤ min 1 a := hα₂cut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₂R : α₂ ≤ c₂ := hα₂cut.trans (min_le_left _ _)
  have hα₀small : α₀ ≤ a := hα₀c.trans (by simp [c,min_le_iff])
  have hAbsorb : B*((S.L : ℝ)^3 * (512*N) * (3*α₂)) ≤ 1/4 := by
    have hCut := hα₂cut.trans ((min_le_right _ _).trans (min_le_right _ _))
    have H : α₂ * (4*(B*(S.L : ℝ)^3*(512*N)*3)+1) ≤ (1 : ℝ) :=
      (le_div_iff₀ (show 0 < 4*(B*(S.L : ℝ)^3*(512*N)*3)+1 by positivity)).1 hCut
    nlinarith only [H,hα₂]
  have hVal' (j : ℕ) (hj : j ≤ S.k) (μ : Fin 4) (x : Fine[S]) (hx : S.ef x ∈ S.Ω j) :
      sp S.L S.k j * ‖A μ x‖ ≤ α₂ :=
    (mul_le_mul_of_nonneg_right (regional_spacing_le hj hx) (norm_nonneg _)).trans (hVal μ x)
  have hV₀ : LatticeKappa.IsGField G V₀ := retained_plaquette_extension_gauge S Z U₀ hU₀
  obtain ⟨hRows₀,hRemainder⟩ := hRows S hS hR hSize ΩD hWideF V₀ α₀ hα₀ hV₀ hReg
    (hSizes.trans (min_le_left _ _))
  have hRem := hRemainder A α₂ hα₂ hα₂R hVal'
  have hRelLog (q : LBond S) : ‖(q.ac : ℂ) • relativeAverage S V₀ A q‖ < Real.log 2 := by
    have H := gauge_relative_average_scaled_bound S hRM₂' hα₂ hRows₀ A hVal' hRem q
    have ha : α₂ ≤ 1 := hα₂small.trans (min_le_left _ _)
    have hsq : α₂^2 ≤ α₂ := by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right ha hα₂
    have hBound := (le_div_iff₀ (show 0 < 2*(2*(L : ℝ)+C_R+1) by positivity)).1
      (hα₂c.trans (show c ≤ s by simp [c,min_le_iff]))
    rw [hSLr] at H
    nlinarith only [H,hBound,mul_le_mul_of_nonneg_left hsq hCR,hα₂,hlog]
  let t := ρ/(2*(L : ℝ))
  have ht : 0 < t := div_pos hρ (by positivity)
  have htρ : (S.L : ℝ)*t ≤ ρ := by
    rw [hSLr,show (L : ℝ)*t = ρ/2 by dsimp only [t]; field_simp [hL.ne']]
    linarith only [hρ]
  have hα₂t : α₂ < t := by
    refine (hα₂c.trans (show c ≤ ρ/(4*(L : ℝ)) by simp [c,min_le_iff])).trans_lt ?_
    exact div_lt_div_of_pos_left hρ (by positivity) (by linarith)
  obtain ⟨hDataEq,hAvg⟩ := hConstraint S hS hSize hRM₄ m₁ R₁ ΩD Z hWide hWideF hZ U₀ U α₀ α₁ t
    hα₀ hα₀ρ (hα₀c.trans (by simp [c,min_le_iff])) hα₁ (hα₁c.trans (by simp [c,min_le_iff])) ht.le htρ
    hU₀ hU hEq hBase₀ hBase A (fun μ x => (hVal μ x).trans_lt hα₂t) hLie
    u hu hAdm hMove hAx hData hRelLog
  have hAvg' (q : LBond S) : q.ac * ‖relativeAverage S V₀ A q‖ ≤ 480*S.L*α₁ := by
    have H := hAvg q
    rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg q.ac_pos.le] at H
  let U₁ := U.gauge (fun x => (u x)⁻¹)
  have hBase₁ : RetainedBaseFieldBounds (S := S) hG Z U₁ α₀ :=
    retained_plaquette_gauge_neighbourhood hG (AverageHolo.carrier_le_complexified G hGc hconn)
      Z U _ (fun x => G.carrier.inv_mem (hu x)) hBase
  have hMove₁ (ν : Fin 4) (y : Fine[S]) (hy : SupportCont.BondOf Z ν y) :
      AverageHolo.moveC V₀ (aC S • A) ν y = U₁ ν y := by
    rw [←hMove]
    unfold Config.gauge
    change (u y)⁻¹ * (retainedBaseGaugeExtension (S := S) Z U) ν y * ((u (y+unit _ ν))⁻¹)⁻¹ =
      (u y)⁻¹ * U ν y * ((u (y+unit _ ν))⁻¹)⁻¹
    have hV : retainedBaseGaugeExtension (S := S) Z U ν y = U ν y := ite_eq_left hy
    rw [hV]
  have hLieC := fun μ x => GaugeGroup.lie_subset_lieC (hLie μ x)
  have hFirst := retained_plaquette_landau_first_order_continued hG hGc hconn ΩD Z hZ hRM₄ U₀ U₁ A
    hα₀ hα₁ hα₂ hα₀small hα₂small hCR hr hB hAbsorb hQuad hU₀ hBase₀ hBase₁ hLieC hSupp
    hMove₁ hGauge hVal' hRows₀ hAvg' hRem hInv hGreen
  have hRegional := retained_plaquette_landau_apriori_continued hG hGc hconn ΩD Z hZ hWide hRM₄ hRM U₀ U₁ A
    hα₀ hα₁ hα₂ hα₀small hα₂small hCR hr hB hAbsorb hQuad hU₀ hBase₀ hBase₁ hLieC hSupp
    hMove₁ hGauge hVal' hRows₀ hAvg' hRem hInv hGreen
  refine ⟨hDataEq,?_⟩
  have hE : 2*B*((S.L : ℝ)^3 * (aprioriSourceCoefficients S N 2 C_R).1 * (α₀+α₁)) = K*(α₀+α₁) := by
    dsimp only [K,aprioriSourceCoefficients,Prod.fst]
    rw [hSLr]
    ring
  refine ⟨hFirst.trans (hE.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hα₀ hα₁))),?_⟩
  simpa only [aprioriSourceCoefficients,Prod.fst,hSLr,hSL,K,B₂] using hRegional

omit [NeZero N] in
private theorem plaquette_full_prefix_data (S : SeqDom) (U₀ U : Cfg[S]) (δ : ℝ)
    (hData : ∀ c : LBond S, ‖((layerData S U c*(layerData S U₀ c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) :
    ∀ c : LBond (S.truncate S.k),
      ‖((layerData (S.truncate S.k) U c*(layerData (S.truncate S.k) U₀ c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ := by
  let close (T : SeqDom) (V₀ V : Cfg[T]) := ∀ c : LBond T,
    ‖((layerData T V c*(layerData T V₀ c)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ
  have castClose {T T' : SeqDom} (e : T = T') (V₀ V : Cfg[T]) (h : close T V₀ V) :
      close T' (cast (congrArg (fun F => Cfg[F]) e) V₀) (cast (congrArg (fun F => Cfg[F]) e) V) := by
    cases e
    exact h
  have h := castClose (truncate_full S).symm U₀ U hData
  exact Eq.mp (congrArg₂ (close (S.truncate S.k)) (cast_eq _ _) (cast_eq _ _)) h

private def prefixDataRadius (S : SeqDom) (N : ℕ) (α₀ α₁ : ℝ) (m : ℕ) : ℝ :=
  if m = S.k then α₁ else interiorRadius S N α₀ α₁

private structure PlaquetteLandauBudget (S : SeqDom) (N : ℕ) (α₀ α₁ c Cₐ B₂ η : ℝ) : Prop where
  block : (S.L : ℝ)^S.mM * α₀ ≤ η
  scaled : (S.L : ℝ)^2 * α₀ ≤ η
  background : α₀ ≤ η
  curvature : 2*α₀ ≤ η/(200*Real.sqrt N*(S.L : ℝ)^2)
  relative : α₁ ≤ η/(24*Real.pi*(S.L : ℝ))
  axial : 2*(S.L : ℝ)^2*α₀ + interiorRadius S N α₀ α₁ ≤ η
  data : ∀ m, 0 ≤ prefixDataRadius S N α₀ α₁ m ∧ prefixDataRadius S N α₀ α₁ m ≤ η
  step : ∀ m, let α := prefixDataRadius S N α₀ α₁
    let β := B₂*(α₀+α (m-1))
    0 ≤ α m ∧ 0 ≤ β ∧ β ≤ c ∧ α m ≤ c ∧ Cₐ*β ≤ c ∧ Cₐ*(α₀+Cₐ*β)*(Cₐ*β) ≤ α₀+α m

private theorem plaquette_landau_budget_choose (L : ℕ) (hL₀ : 0 < L)
    {c Cₐ B₂ η : ℝ} (hCₐ : 0 ≤ Cₐ) (hB₂ : 0 ≤ B₂) (hη : 0 < η) (hηc : η ≤ c) (hηOne : η ≤ 1) :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ S : SeqDom, S.L = L → ∀ α₀ α₁ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → ((S.L : ℝ)^S.mM+1)*α₀+α₁ ≤ c₅ →
      PlaquetteLandauBudget S N α₀ α₁ c Cₐ B₂ η := by
  classical
  let l := (L : ℝ)
  let P := 2+48*Real.pi*l+5*l^2*(59*Real.sqrt N)
  let D := Cₐ*B₂*P
  let Q := max 1 (max B₂ (Cₐ*B₂))*P
  let weights : Finset ℝ := {1,P,2*l^2+P,400*Real.sqrt N*l^2,24*Real.pi*l,l^2,Q,Cₐ*(1+D)*D}
  have hPmem : P ∈ weights := by simp only [weights,Finset.mem_insert,true_or,or_true]
  have hOne : (1 : ℝ) ∈ weights := Finset.mem_insert_self _ _
  let F := weights.sup' ⟨1,hOne⟩ id
  have hF' {q : ℝ} (hq : q ∈ weights) : q ≤ F := Finset.le_sup' id hq
  have hF : 0 < F := zero_lt_one.trans_le (hF' hOne)
  refine ⟨η/F,div_pos hη hF,?_⟩
  intro S hSL α₀ α₁ hα₀ hα₁ hSize
  let ε := α₀+α₁
  let α' := interiorRadius S N α₀ α₁
  let α := prefixDataRadius S N α₀ α₁
  have hε : 0 ≤ ε := add_nonneg hα₀ hα₁
  have hSLr : (S.L : ℝ) = l := congrArg (fun n : ℕ => (n : ℝ)) hSL
  have hSizeη : ((S.L : ℝ)^S.mM+1)*α₀+α₁ ≤ η :=
    hSize.trans (div_le_self hη.le (hF' hOne))
  have hMα₀ : (S.L : ℝ)^S.mM*α₀ ≤ η := by nlinarith only [hSizeη,hα₀,hα₁]
  have hεSize : ε ≤ η/F := by
    have H := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ (S.L:ℝ)^S.mM+1 from le_add_of_nonneg_left (by positivity)) hα₀
    simpa only [ε,one_mul] using (add_le_add H (le_refl α₁)).trans hSize
  have hSmall {q : ℝ} (hq : q ∈ weights) : q*ε ≤ η := by
    have H := (le_div_iff₀ hF).1 hεSize
    rw [mul_comm ε F] at H
    exact (mul_le_mul_of_nonneg_right (hF' hq) hε).trans H
  have hα₀ε : α₀ ≤ ε := le_add_of_nonneg_right hα₁
  have hα₁ε : α₁ ≤ ε := le_add_of_nonneg_left hα₀
  have hεη : ε ≤ η := by simpa only [one_mul] using hSmall hOne
  have hαle : α₁ ≤ α' := by
    dsimp only [α',interiorRadius]
    have H : 0 ≤ 48*Real.pi*(S.L : ℝ)*α₁ := by positivity
    have H' : 0 ≤ 5*(S.L : ℝ)^2*(59*Real.sqrt N)*α₀ := by positivity
    linarith only [H,H']
  have hP : α₀+α' ≤ P*ε := by
    dsimp only [α',interiorRadius,ε,P]
    rw [hSLr]
    have H := mul_nonneg (show 0 ≤ 1+48*Real.pi*l by positivity) hα₀
    have H' := mul_nonneg (show 0 ≤ 1+5*l^2*(59*Real.sqrt N) by positivity) hα₁
    nlinarith only [H,H']
  have hαlow (m : ℕ) : α₁ ≤ α m := by
    dsimp only [α,prefixDataRadius]
    split_ifs <;> first | exact le_rfl | exact hαle
  have hαhigh (m : ℕ) : α m ≤ α' := by
    dsimp only [α,prefixDataRadius]
    split_ifs <;> first | exact le_rfl | exact hαle
  have hαP (m : ℕ) : α₀+α m ≤ P*ε := (add_le_add (le_refl α₀) (hαhigh m)).trans hP
  refine ⟨hMα₀,?_,hα₀ε.trans hεη,?_,?_,?_,?_,?_⟩
  · rw [hSLr]
    exact (mul_le_mul_of_nonneg_left hα₀ε (sq_nonneg l)).trans (hSmall (by simp [weights]))
  · have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    rw [hSLr]
    apply (le_div_iff₀ (by positivity)).2
    have H : 400*Real.sqrt N*l^2*ε ≤ η := hSmall (by simp [weights])
    have H' := mul_le_mul_of_nonneg_left hα₀ε (show 0 ≤ 400*Real.sqrt (N : ℝ)*l^2 by positivity)
    nlinarith only [H,H']
  · rw [hSLr]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm α₁]
    exact (mul_le_mul_of_nonneg_left hα₁ε (by positivity)).trans (hSmall (by simp [weights]))
  · rw [hSLr]
    have H := mul_le_mul_of_nonneg_left hα₀ε (sq_nonneg l)
    have H' : α' ≤ P*ε := (le_add_of_nonneg_left hα₀).trans hP
    have H'' : (2*l^2+P)*ε ≤ η := hSmall (by simp [weights])
    nlinarith only [H,H',H'']
  · intro m
    exact ⟨hα₁.trans (hαlow m),((le_add_of_nonneg_left hα₀).trans (hαP m)).trans (hSmall hPmem)⟩
  · intro m
    exact landau_induction_budgets hα₀ hα₁ (hα₁.trans (hαlow (m-1))) (hαlow m)
      (by dsimp only [P,l]; positivity) hB₂ hCₐ (hαP (m-1)) (hαP m)
      (by simpa only [Q,mul_assoc] using (hSmall (q := Q) (by simp [weights])).trans hηc)
      ((hSmall (q := Cₐ*(1+D)*D) (by simp [weights])).trans hηOne)

/-- The axial-to-Landau theorem on a support with a physical continuation
on the prescribed neighbourhood of the Dirichlet domain. -/
theorem retained_landau_gauge_continued (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ r c₅ B₂ : ℝ, 2 ≤ mW ∧ 0 < r ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
      ∀ (S : SeqDom), S.L = R.L → mW ≤ S.mM → 21*S.L ≤ S.R →
      10*S.L^S.mM < S.L^S.mT →
      (∀ m ≤ S.k, (S.truncate m).toContSeq.r1 (1/2) (r/2) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ)) →
      32*Real.log S.L/r ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      ∀ (m₁ R₁ : ℕ) (ΩD : Set Torus[S]) (Z : Set Fine[S]),
      S.IsWide ΩD → SupportCollar S (S.ef ⁻¹' ΩD) →
      (∀ (hM : 12 ≤ S.L^S.mM) (hR : 12*S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
        (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
        (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
        (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → RetainedBaseFieldBounds (S := S) hG Z U α₀ →
        let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
        let V := retainedBaseGaugeExtension (S := S) Z U
        (∀ m ≤ S.k, (S.truncate m).toDomSeq.RegWide G S.mM V₀ α₀ (dirichletRegularSites (S.truncate m) ΩD)) →
        InAxialGauge S .mean V₀ V →
        (∀ c : retainedLayerBonds S ΩD, ‖((layerData S V c.val*(layerData S V₀ c.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ α₁) →
        ((S.L : ℝ)^S.mM+1)*α₀+α₁ ≤ c₅ →
        RetainedPlaquetteLandauSupportedAt (S := S) hG ΩD V₀ V (α₀+α₁) B₂ := by
  classical
  obtain ⟨mW,r,aW,B,B_R,C_H,hmW₂,hr,haW,hB,hBR,hCH,hLinear⟩ :=
    retained_landau_reference_steps R G hG hGc hconn
  let h := hS R
  have hh : 1 ≤ h := by have := R.three_le_L; dsimp only [h,hS]; omega
  obtain ⟨cI,CI,B_I,hcI,hCI,hBI,hcIlog,hImprove⟩ :=
    retained_plaquette_landau_improve_uniform G hG hGc hconn h hh hr.le hB
  obtain ⟨r₀,hr₀,hInitial⟩ := retained_plaquette_landau_base_prefix G hG hGc
  obtain ⟨c₂,cax,ρI,hc₂,hcax,hρI,hInterior⟩ := retained_plaquette_interior_data_continued G hG hGc h hh
  obtain ⟨δW,hδW,hWT⟩ := retained_plaquette_reference_transports G hGc h hh
  let L := (R.L : ℝ)
  let Cₐ := max CI (2*L+16*L^4*B_R)
  have hCap : 2*((2*h+1 : ℕ) : ℝ)+16*((2*h+1 : ℕ) : ℝ)^4*B_R ≤ Cₐ := by
    rw [Lr_hS R]
    exact le_max_right _ _
  obtain ⟨δC,cC,hδC,hcC,hCorrect⟩ :=
    retained_plaquette_landau_correction_continued G hG hGc hconn h hh hBR hCH hCap
  let c := min cI cC
  let B₂ := max B_I (18*Real.pi)
  let η := min c (min r₀ (min c₂ (min cax (min ρI (min δW (min δC aW))))))
  have hη : 0 < η := lt_min (lt_min hcI hcC)
    (lt_min hr₀ (lt_min hc₂ (lt_min hcax (lt_min hρI (lt_min hδW (lt_min hδC haW))))))
  have hB₂ : 0 ≤ B₂ := hBI.trans (le_max_left _ _)
  have hCₐ : 0 ≤ Cₐ := hCI.trans (le_max_left _ _)
  have hηOne : η ≤ 1 := by
    have H : Real.log 2 ≤ 1 := by
      have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [H]
    exact (min_le_left _ _ : η ≤ c).trans ((min_le_left _ _ : c ≤ cI).trans (hcIlog.le.trans H))
  obtain ⟨c₅,hc₅,hChoose⟩ :=
    plaquette_landau_budget_choose (N := N) R.L R.Lpos hCₐ hB₂ hη (min_le_left _ _) hηOne
  refine ⟨mW,r,c₅,B₂,hmW₂,hr,hc₅,hB₂,?_⟩
  intro S hSL hmW hR hTor hSum hLog m₁ R₁ ΩD Z hWide hCollar hGrid hZ U₀ U α₀ α₁ hα₀ hα₁
    hU₀ hU hEq hBase₀ hBase V₀ V hReg hAx hLayer hSize
  let α := prefixDataRadius S N α₀ α₁
  have hBudget := hChoose S hSL α₀ α₁ hα₀ hα₁ hSize
  have hS : hS S = h := by simp only [hS,hSL,h]
  have hRM₅ : 5*S.L ≤ S.R*S.L^S.mM :=
    (show 5*S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM₂' : 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2*S.L ≤ S.R*S.L^S.mM by omega)
  have hRM₈ : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) := by
    have H : 8*S.L^2 ≤ S.R*S.L^S.mM :=
      Nat.mul_le_mul (by have := S.three_le_L; omega) (Nat.pow_le_pow_right S.Lpos (hmW₂.trans hmW))
    exact_mod_cast H
  have hηρ : η ≤ ρI := by simp [η,min_le_iff]
  have hInteriorPlaq := hBudget.curvature.trans (div_le_div_of_nonneg_right hηρ (by positivity))
  have hInteriorData := hBudget.relative.trans (div_le_div_of_nonneg_right hηρ (by positivity))
  have hInteriorSmall := hBudget.axial.trans (show η ≤ cax by simp [η,min_le_iff])
  have hIn := hInterior S hS m₁ R₁ ΩD Z hWide hZ hRM₅ U₀ U α₀ α₁ hU₀ hU hEq hBase₀ hBase
    hAx hLayer hα₀ hα₁ (hBudget.background.trans (by simp [η,min_le_iff])) hInteriorPlaq hInteriorData hInteriorSmall
  have hFull := retained_plaquette_layer_data_continued (S := S) ΩD Z hWide (by omega) U₀ U α₁ hα₁ hEq hLayer
  have hDataAt (m : ℕ) (hm : m ≤ S.k) (q : LBond (S.truncate m)) :
      ‖((layerData (S.truncate m) V q*(layerData (S.truncate m) V₀ q)⁻¹ : Matˣ) : Mat)-1‖ ≤ α m := by
    by_cases he : m = S.k
    · subst m
      rw [show α S.k = α₁ by simp [α,prefixDataRadius]]
      exact plaquette_full_prefix_data S V₀ V α₁ hFull q
    · rw [show α m = interiorRadius S N α₀ α₁ by simp [α,prefixDataRadius,he]]
      exact hIn.truncated m hm q
  have hWideAt (m : ℕ) : (S.truncate m).IsWide ΩD := plaquette_wide_truncate S ΩD hWide m
  have hWideF (m : ℕ) : WideDom (S.truncate m) ((S.truncate m).ef ⁻¹' ΩD) :=
    retainedFluctuation_wideDom_of_isWide (hWideAt m)
  have hAxAt (m : ℕ) (_ : m ≤ S.k) : InAxialGauge (S.truncate m) .mean V₀ V :=
    RetainedInteriorAveragesTruncation.axialGauge_truncate S .mean V₀ V hAx m
  have hV₀ : LatticeKappa.IsGField G V₀ := retained_plaquette_extension_gauge S Z U₀ hU₀
  have hV : LatticeKappa.IsGField G V := retained_plaquette_extension_gauge S Z U hU
  have hOff := retained_plaquette_extensions_eq_off (S := S) Z (S.ef ⁻¹' ΩD) U₀ U hEq
  have hSizeα : (S.L : ℝ)^2*α₀ ≤ η := hBudget.scaled
  have hSetup (m : ℕ) (hm : m ≤ S.k) :=
    hLinear (S.truncate m) hSL hmW hR hTor (hSum m hm) hLog ΩD (hWideF m)
      (fun hM hR => hGrid hM hR) V₀ α₀ hα₀ hV₀ (hReg m hm) (hBudget.block.trans (by simp [η,min_le_iff]))
  have hBaseAt : RetainedPlaquetteLandauPrefixAt (S.truncate 0) hG ΩD V₀ V (α₀+α 0) B₂ := by
    have hα₀' := (hBudget.data 0).1
    have hSize₀ : α 0 ≤ r₀ := (hBudget.data 0).2.trans (by simp [η,min_le_iff])
    have H := hInitial S ΩD V₀ V (α 0) (hWideF 0) (hSetup 0 (Nat.zero_le _)).1
      hV₀ hV hOff hα₀' hSize₀ (hDataAt 0 (Nat.zero_le _))
    exact plaquette_landau_prefix_mono hG H
      (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hα₀) hα₀' hB₂)
  have hCorrectionAt (m : ℕ) (hm : m ≤ S.k) (hm₀ : 0 < m) :
      RetainedLandauCorrectionAt S hG ΩD V₀ m c Cₐ := by
    let T := S.truncate m
    have hN := hn_of_mM T (hmW₂.trans hmW)
    have hLocal := retained_plaquette_admissibility_region (S := T) hG ΩD Z
      (retained_plaquette_neighbourhood_truncate S m₁ R₁ m ΩD Z hZ) (hWideF m) hRM₂' U₀ α₀
      (retained_plaquette_base_bounds_truncate S hG Z U₀ α₀ m hBase₀)
    have hWF := hWT T hS hRM₂' hN V₀ α₀ hα₀ (hSizeα.trans (by simp [η,min_le_iff])) hV₀ _ hLocal
    obtain ⟨hInv,_,hOps⟩ := hSetup m hm
    have H := hCorrect S hS m hm₀ hm hN hRM₈ m₁ R₁ ΩD Z hZ U₀ α₀ (hWideF m) hα₀
      (hSizeα.trans (by simp [η,min_le_iff])) hU₀ hBase₀ hInv.1 hInv.2.1 (hOps (fun y hy x _ => hWF y hy x))
    intro A u β hβ hβc
    exact H A u β hβ (hβc.trans (min_le_right _ _))
  have hImproveAt (m : ℕ) (hm : m ≤ S.k) :
      RetainedPlaquetteLandauImproveAt (S.truncate m) hG ΩD V₀ V α₀ (α m)
        (Cₐ*(B₂*(α₀+α (m-1)))) B₂ := by
    let T := S.truncate m
    let α₂ := Cₐ*(B₂*(α₀+α (m-1)))
    obtain ⟨hαm,hβ,_,hαmc,hα₂c,hQuad⟩ := hBudget.step m
    have hα₂ : 0 ≤ α₂ := mul_nonneg hCₐ hβ
    have hQuadI : CI*(α₀+α₂)*α₂ ≤ α₀+α m :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hα₀ hα₂)) hα₂).trans hQuad
    have hN := hn_of_mM T (hmW₂.trans hmW)
    obtain ⟨hInv,hGn,_⟩ := hSetup m hm
    have H := hImprove T hS hR hN hRM₈ m₁ R₁ ΩD Z (hWideAt m) (hWideF m)
      (retained_plaquette_neighbourhood_truncate S m₁ R₁ m ΩD Z hZ) U₀ U α₀ (α m) α₂ hα₀ hαm hα₂
      (hBudget.block.trans ((min_le_left _ _ : η ≤ c).trans (min_le_left _ _)))
      (hαmc.trans (min_le_left _ _)) (hα₂c.trans (min_le_left _ _)) hQuadI hU₀ hU hEq
      (retained_plaquette_base_bounds_truncate S hG Z U₀ α₀ m hBase₀)
      (retained_plaquette_base_bounds_truncate S hG Z U α₀ m hBase)
      (hReg m hm) (hAxAt m hm) (fun q => hDataAt m hm q.val) hInv hGn
    intro u A hu hA hAdm hMove hGauge hSupp hVal
    obtain ⟨hId,hNorm,hBounds⟩ := H u A hu hA hAdm hMove hGauge hSupp hVal
    have hSize := mul_le_mul_of_nonneg_right (show B_I ≤ B₂ from le_max_left _ _) (add_nonneg hα₀ hαm)
    refine ⟨hId,hNorm.trans hSize,?_⟩
    intro j hj μ x hx hxD
    obtain ⟨hV,hD,hC,hL⟩ := hBounds j hj μ x hx hxD
    exact ⟨hV.trans hSize,fun ν => (hD ν).trans hSize,hC.trans hSize,hL.trans hSize⟩
  have H := retained_plaquette_landau_from_prefixes hG ΩD V₀ V α₀ c Cₐ B₂ α hCollar hOff
    hBaseAt hAxAt hCorrectionAt hImproveAt (by
      intro m _
      obtain ⟨_,hβ,hβc,_,hα₂c,_⟩ := hBudget.step m
      exact ⟨hβ,hβc,(hα₂c.trans (min_le_left _ _)).trans_lt hcIlog⟩)
  have hFinal : α S.k = α₁ := ite_eq_left rfl
  rwa [hFinal] at H

private theorem plaquette_grid_dirichlet (S : SeqDom) (ΩD : Set Torus[S])
    (hGrid : ∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ ΩD = ⋃ c ∈ C, cell (sM S 0) c)
    (hM : 12 ≤ S.L^S.mM) (hR : 12*S.L ≤ S.R) : GridDirichlet S hM hR ΩD := by
  obtain ⟨C,hC,hΩ⟩ := hGrid
  right
  intro y hy
  rw [hΩ] at hy
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp hy
  have hLat := hC hz
  choose g hg using hLat
  have hCentre : qT (ellT S.L S.mT) (fun i => (g i : ℝ) * (toScales S hM hR).s 0) = z := by
    funext i
    exact (hg i).symm
  refine ⟨g,?_⟩
  rw [hCentre]
  refine ⟨hyz,?_⟩
  intro x hx
  rw [hΩ]
  exact Set.mem_iUnion₂.mpr ⟨z,hz,hx⟩

omit [NeZero N] in
/-- The continued plaquette and current bounds are monotone in their radius. -/
theorem plaquette_base_bounds_mono (hG : G.LieInput) (Z : Set Fine[S]) (U : Cfg[S]) {a b : ℝ}
    (hab : a ≤ b) (H : RetainedBaseFieldBounds (S := S) hG Z U a) :
    RetainedBaseFieldBounds (S := S) hG Z U b := by
  intro j hj
  obtain ⟨hP,hJ⟩ := H j hj
  refine ⟨fun μ ν x hx => (hP μ ν x hx).trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _)),?_⟩
  intro μ x hx hy hS
  exact (hJ μ x hx hy hS).trans
    (div_le_div_of_nonneg_right hab (pow_nonneg (Lattices.sp_pos S.Lpos j).le 3))

/-- The supported Landau application of the plaquette-fields lemma
on the smaller grid, with the base coefficient and exact continuation. -/
theorem retained_plaquette_fields_supported_landau (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ ρb c₅ B₂ : ℝ, 2 ≤ mW ∧ 0 < ρb ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
      ∀ (S : SeqDom), S.L = R.L → ∀ (P : RetainedPropagatorCorollaryParameters S.L),
      mW ≤ P.size.m₁ → 21*S.L ≤ P.size.R_sf →
      ∀ (_cPair cAvg _c₆ _cS _θ _ϱ cBox BBox : ℝ),
      0 < cAvg → 0 ≤ BBox → RetainedBaseBoxGaugeAt hG S.L P.size.m₁ P.size.R_sf cBox BBox →
      ∀ hm : P.size.m₁ ≤ S.mM,
      max ρb (6*(S.L : ℝ)*P.size.R_sf*(S.L : ℝ)^P.size.m₁) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
      10*S.L^P.size.m₁ < S.L^S.mT →
      let T := retainedBaseReblock S P.size.m₁ hm (retained_base_cells hm)
      let Cpf := retainedPlaquetteCoefficient S.L P.size.R_sf BBox
      ∀ (ΩD : Set Torus[S]) (Z : Set Fine[S]), T.IsWide ΩD → SupportCollar T (T.ef ⁻¹' ΩD) →
      (∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM T 0) ∧ ΩD = ⋃ c ∈ C, cell (sM T 0) c) →
      RetainedBaseNeighbourhood S P.size.m₁ P.size.R_sf ΩD Z →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 < α →
      (20*(S.L : ℝ)+3*P.size.R_sf)*(S.L : ℝ)^P.size.m₁*(S.L : ℝ)^3*α ≤ cBox →
      (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U₀ α →
      let a := Cpf*α
      let V₀ := retainedBaseGaugeExtension (S := S) Z U₀
      P.size.R_sf ≤ T.R ∧
        (∀ m : ℕ, (T.truncate m).toDomSeq.RegWide G P.size.m₁ V₀ a
          (dirichletRegularSites (T.truncate m) ΩD) true) ∧
        ∀ (U : Cfg[S]) (δ : ℝ), 0 ≤ δ →
          (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
          RetainedBaseFieldBounds (S := S) hG Z U a →
          (∀ μ x, SupportCont.BondOf Z μ x → ¬SupportCont.BondOf (T.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
          let V := retainedBaseGaugeExtension (S := S) Z U
          InAxialGauge T .mean V₀ V →
          (∀ c : retainedLayerBonds T ΩD, ‖((layerData T V c.val*(layerData T V₀ c.val)⁻¹ : Matˣ) : Mat)-1‖ ≤ δ) →
          ((S.L : ℝ)^P.size.m₁+1)*a+δ ≤ c₅ →
          RetainedPlaquetteLandauSupportedAt (S := T) hG ΩD V₀ V (a+δ) B₂ := by
  obtain ⟨mW,r,c₅,B₂,hmW₂,hr,hc₅,hB₂,hLandau⟩ := retained_landau_gauge_continued R G hG hGc hconn
  let ρb := max 1 (max (R.toContSeq.r1 (1/2) (r/2)) (32*Real.log R.L/r))
  refine ⟨mW,ρb,c₅,B₂,hmW₂,zero_lt_one.trans_le (le_max_left _ _),hc₅,hB₂,?_⟩
  intro S hSL P hmW hR cPair cAvg c₆ cS θ ϱ cBox BBox hcAvg hBBox hGauge hm hRM hTor
    T Cpf ΩD Z hWide hCollar hGrid hZ U₀ α hα hBox hU₀ hBase₀ a V₀
  have hProd : ((T.R*T.L^T.mM : ℕ) : ℝ) = ((S.R*S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hρ : ρb ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) := (le_max_left _ _).trans (hRM.trans_eq hProd.symm)
  obtain ⟨hR',hWideAll⟩ := retained_plaquette_fields_prefix_regional hG hGc hconn S P
    cPair cAvg c₆ cS θ ϱ cBox BBox hcAvg hBBox hGauge hm ((le_max_right _ _).trans hRM)
    ΩD hWide Z hZ U₀ hα.le hU₀ hBase₀ hBox hGrid
  refine ⟨hR',hWideAll,?_⟩
  intro U δ hδ hU hBase hEq V hAx hData hSmall
  have hαa : α ≤ a := le_mul_of_one_le_left hα.le (le_max_left _ _)
  have hReg (m : ℕ) (_ : m ≤ T.k) :
      (T.truncate m).toDomSeq.RegWide G T.mM V₀ a (dirichletRegularSites (T.truncate m) ΩD) := by
    intro j hj x n hx hxD
    obtain ⟨v,A,hv,hA,hD,_⟩ := hWideAll m j hj x n hx hxD
    exact ⟨v,A,hv,hA,hD,fun h => by cases h⟩
  have hSum (m : ℕ) (_ : m ≤ T.k) :
      (T.truncate m).toContSeq.r1 (1/2) (r/2) ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) := by
    rw [r1_congr (S := T.truncate m) (S' := R) hSL]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hLog : 32 * Real.log T.L / r ≤ ((T.R*T.L^T.mM : ℕ) : ℝ) := by
    calc
      _ = 32 * Real.log R.L / r := congrArg (fun l : ℕ => 32 * Real.log l/r) hSL
      _ ≤ ρb := (le_max_right _ _).trans (le_max_right _ _)
      _ ≤ _ := hρ
  exact hLandau T hSL hmW (hR.trans hR') hTor hSum hLog P.size.m₁ P.size.R_sf ΩD Z hWide hCollar
    (plaquette_grid_dirichlet T ΩD hGrid) hZ U₀ U a δ (hα.le.trans hαa) hδ hU₀ hU hEq
    (plaquette_base_bounds_mono (S := T) hG Z U₀ hαa hBase₀)
    hBase hReg hAx hData hSmall

end

end CoreLean.RetainedVariational
