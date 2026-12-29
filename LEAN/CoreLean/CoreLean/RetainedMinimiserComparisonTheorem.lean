module

public import CoreLean.RetainedSupportMovedMinimiserTheorem
public import CoreLean.RetainedSupportTwoMovesUniform
public import CoreLean.RetainedSupportDataLocality

@[expose] public section

/-! Uniform comparison of nested minimisers and of two moves at the selected base. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet LatticeKappa RelativeAverage SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

/-- The comparison proposition and the two-move lemma on the same
supported minimiser, with the uniform constants of its moved chart. The
cutoff `aV0` may be taken below any `aMax > 0`. The moved chart itself is
returned on a radius `r' > r`, and for real `B` with `‖B‖ ≤ r` the moved
data are regular with the uniform constant `ε'` and their critical fields are
the orbit of one minimiser, which is regular with the constant `B₃ * ε'`.
The moved data are also given with the values of the moved form in the Lie algebra and of
the principal admissible transformation in the group. -/
theorem retained_minimiser_comparison_and_two_moves (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    {C_d : ℝ} (hC_d : 1 ≤ C_d) {aMax : ℝ} (haMax : 0 < aMax) :
    ∃ (m₁ R₁ R₂ : ℕ) (aV0 εMax ε' B₃ r δ B₆ ϱ Ctm : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ aV0 ≤ aMax ∧ 0 < εMax ∧ 0 ≤ ε' ∧ 1 ≤ B₃ ∧ 0 < r ∧ 0 < δ ∧ 0 ≤ B₆ ∧ 0 < Ctm ∧
    ∀ (S T : SeqDom), T.L = R.L → (hL : S.L = T.L) → (hk : S.k = T.k) → (hT : S.mT = T.mT) →
      T.mM = m₁ → R₂ ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT → ϱ ≤ RM[T] →
    ∀ (W₁ : Set (Fine[S])) (W₀ : Set (Torus[T])), RetainedSupportWideCollar T m₁ R₂ W₀ →
      SupportCollar S W₁ → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ W₀ = ⋃ x ∈ C, cell (sM T 0) x) →
    ∀ U : SupportedConfig S W₁ N, SupportedRegularField S hG W₁ U aV0 → SupportedCriticalField S hG W₁ U →
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let W₁' : Set (Fine[T]) := e ▸ W₁
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εMax → SupportedRegularData T W V₀ ε →
    ∃ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (U₀ : Cfg[T]) (hΩ : T.IsWide Ω)
      (D : Forms[T] → retainedLayerBonds T Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
      RetainedBaseNeighbourhood T m₁ R₁ Ω Z ∧
      C_d * ε ≤ r ∧
      RetainedSupportComparisonAt T hG W₀ W₁' m₁ R₁ Ω hΩ U' U₀ V₀ D F₀ aV0 (B₃ * ε) r δ B₆ ∧
      RetainedSupportTwoMovesAt hG W Ω hΩ U₀ V₀ D F₀ r δ (B₆ + 48 * Real.exp (4 * δ)) Ctm ∧
      (∃ r' > r, RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ r' aV0 (B₆ + 50)) ∧
      ∀ B : LBond T → Mat, ‖B‖ ≤ r → (∀ c, B c ∈ G.lie) →
        SupportedRegularData T W (retainedBackgroundMovedData V₀ B) ε' ∧
          RetainedSupportedMinimalOrbitAt hG T W (retainedBackgroundMovedData V₀ B) aV0
            (B₃ * ε') ∧
        (∀ i x, retainedSupportMovedForm hG W Ω hΩ U₀ V₀ D F₀ B i x ∈ G.lie) ∧
        ∀ x, principalAdmissibleTransformation T .mean U₀
          (AverageHolo.moveC U₀ (aC T • retainedSupportMovedForm hG W Ω hΩ U₀ V₀ D F₀ B)) x ∈ G.carrier := by
  let L := R.L
  have hL : 3 ≤ L := R.three_le_L
  have hLp : 0 < (L : ℝ) := by exact_mod_cast R.Lpos
  have hC_dpos : 0 < C_d := zero_lt_one.trans_le hC_d
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m₁,R₁,R₂,aOld,aV1,B₃,_,hm₁,hm₂,hR₁,hR₂,haOld,haV1,hB₃,_,hOrbit,hBackground,_⟩ :=
    retained_support_moved_minimiser R hG hGc hconn mMin hC_d zero_lt_one (βb := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨a,ε₀,r₀,t,δ,B₆,B₆',ϱBg,_,ha,hε₀,hr₀,ht,hδ,_,hB₆,_,hCharts⟩ := hBackground
  obtain ⟨cRows,hcRows,hRows⟩ := retained_support_layerData_mem hG hGc L hL
  obtain ⟨rData,CData,hrData,hCData,hDataMove⟩ := retained_background_moved_supported_regular G hGc L
  have hCDataPos : 0 < CData := (by norm_num : (0 : ℝ) < 5).trans_le hCData
  have hB₃pos : 0 < B₃ := zero_lt_one.trans_le hB₃
  let aV0 := min (min aOld aMax) (min a (cRows / (L : ℝ)^2))
  let εBar := min rData (min aV1 (aV0 / B₃) / CData)
  have haV0 : 0 < aV0 := lt_min (lt_min haOld haMax) (lt_min ha (div_pos hcRows (pow_pos hLp _)))
  have hεBar : 0 < εBar := lt_min hrData (div_pos (lt_min haV1 (div_pos haV0 hB₃pos)) hCDataPos)
  have hDataCut : CData * εBar ≤ min aV1 (aV0 / B₃) := by
    rw [mul_comm]
    exact (le_div_iff₀ hCDataPos).1 (min_le_right _ _)
  have hBarCut : εBar ≤ aV1 :=
    (le_mul_of_one_le_left hεBar.le (by linarith only [hCData])).trans (hDataCut.trans (min_le_left _ _))
  obtain ⟨rMove,hrMove,hrMove₀,hJoin⟩ := retained_support_moved_background_uniform_continued
    hG hGc hconn L hL (lt_min hr₀ hεBar) ht haV0 hB₆
  obtain ⟨αMax,r,ϱTwo,Ctm,hαMax,hr,hrLt,hCtm,hTwo⟩ :=
    retained_support_two_moves_of_minimiser_comparison hG hGc hComplex L hL
      hrMove hδ hB₆ (by positivity : 0 ≤ B₆ + 50)
  let εMax := min (min ε₀ εBar) (min (min rMove (min αMax aV0) / B₃) (r / C_d))
  let ϱ := max ϱBg ϱTwo
  have hεMax : 0 < εMax :=
    lt_min (lt_min hε₀ hεBar) (lt_min (div_pos (lt_min hrMove (lt_min hαMax haV0)) hB₃pos) (div_pos hr hC_dpos))
  refine ⟨m₁,R₁,R₂,aV0,εMax,CData * εBar,B₃,r,δ,B₆,ϱ,Ctm,hm₁,hm₂,hR₁,hR₂,haV0,
    (min_le_left _ _).trans (min_le_right _ _),hεMax,(mul_pos hCDataPos hεBar).le,hB₃,hr,hδ,hB₆,
    hCtm,?_⟩
  intro S T hTL hLST hk hT hM hRT hLarge hϱ W₁ W₀ hW hW₁ hRM₁ hGrid
    U hReg hCrit e W W₁' U' V₀ hNest hSub ε hε hεMax' hData
  have hRgeom : T.L * (20 + 5 * R₁) + 6 ≤ R₂ := by rwa [hTL]
  have hR₁T : R₁ ≤ T.R := calc
    _ ≤ 20 + 5 * R₁ := by omega
    _ ≤ T.L * (20 + 5 * R₁) := Nat.le_mul_of_pos_left _ T.Lpos
    _ ≤ _ := by omega
  have hR5 : 5 * T.L ≤ T.R :=
    (show 5 * T.L ≤ T.L * (20 + 5 * R₁) by
      rw [Nat.mul_comm 5 T.L]
      exact Nat.mul_le_mul_left _ (by omega)).trans ((Nat.le_add_right _ _).trans (hRgeom.trans hRT))
  have hRM5 : 5 * T.L ≤ T.R * T.L ^ T.mM := hR5.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := by omega
  have hSep : (20 + 5 * (R₁ : ℝ)) * (T.L : ℝ)^m₁ * T.L ≤ RM[T] := by
    have hc : T.L * (20 + 5 * R₁) ≤ T.R := by omega
    have hc' : (T.L : ℝ) * (20 + 5 * (R₁ : ℝ)) ≤ T.R := by exact_mod_cast hc
    calc
      _ = (T.L : ℝ) * (20 + 5 * (R₁ : ℝ)) * (T.L : ℝ)^m₁ := by ring
      _ ≤ (T.R : ℝ) * (T.L : ℝ)^m₁ := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by rw [Nat.cast_mul,Nat.cast_pow,hM]
  have hLarge' : 10 * T.L ^ m₁ < T.L ^ T.mT := by rwa [← hM]
  have hTorus : 16 ≤ ellT T.L T.mT := by
    have h10 : 10 < T.L ^ T.mT := (Nat.le_mul_of_pos_right 10 (pow_pos T.Lpos _)).trans_lt hLarge
    unfold ellT
    exact_mod_cast (show 16 ≤ 2 * T.L ^ T.mT by omega)
  have hWideI := retained_support_inner_wide T m₁ R₁ R₂ (by omega) hRgeom W₀ hW
  have hInto := retained_support_inner_subset T m₁ R₁ W₀
  have hWideW : T.IsWide W₀ := by
    rcases hWideI with he | h
    · exact Or.inl (Set.eq_univ_of_forall fun x => hInto (he.symm ▸ Set.mem_univ x))
    · exact Or.inr fun x hx => hInto (h x hx)
  have hCollar : SupportCollar T W := fun x y hy hx =>
    retained_nested_wide_margin W₀ hWideW y hy (T.ef x) hx
  have hSize := hn_of_mM T (by rwa [hM])
  have hε₀' : ε ≤ ε₀ := (hεMax'.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεBar' : ε ≤ εBar := (hεMax'.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₁ : ε ≤ aV1 := hεBar'.trans hBarCut
  have heSmall : B₃ * ε ≤ min rMove (min αMax aV0) := by
    rw [mul_comm]
    exact (le_div_iff₀ hB₃pos).1 ((hεMax'.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hCdBall : C_d * ε ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hC_dpos).1 ((hεMax'.trans (min_le_right _ _)).trans (min_le_right _ _))
  let F := supportedConfigValue S W₁ U
  have hF : IsGField G F := supportedConfigValue_isGField S G W₁ U hReg.1
  have hU' : IsGField G U' := by
    intro i x
    change ((e ▸ F : Cfg[T]) i x) ∈ G.carrier
    rw [comparison_cast_config_apply e]
    exact hF i _
  have hR' := retained_comparison_restrict_regular S T hG hLST hk hT W₁ W F aV0 hReg.2
    (fun i x _ => hF i x) hNest hSub
  have hB' := retained_support_bounds_of_restriction hG T W U' hR'
  have hCutRows : (T.L : ℝ)^2 * aV0 ≤ cRows := by
    rw [hTL,mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hV₀ : ∀ c, V₀ c ∈ G.carrier :=
    hRows T hTL (fun j _ => hSize j) hRM₂ W hCollar U' aV0 haV0.le hCutRows hU' hB'
  have hOrbit₀ := hOrbit T hTL hM hRT hLarge W₀ hW V₀ ε hε hε₁ hV₀ hData
  have hOrbitBase := hOrbit₀.shrink_cutoff hComplex ((min_le_left _ _).trans (min_le_left _ _))
    (heSmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hDataOn : RegularDataOn T W₀ V₀ ε := by
    intro j i k x hp hCorners
    apply hData j i k x hp
    intro u v
    let z := dataCorner T j i k x u v
    let y := SFCov.ups (hS T) T.mT T.k j z
    have hy : T.ef y = levelPoint T j z := levelPoint_ups T hp.1 z
    exact ⟨y,(by change T.ef y ∈ W₀; rw [hy]; exact hCorners u v),hy⟩
  have hDataBar : SupportedRegularData T W V₀ εBar :=
    fun j i k x hp hCorners => (hData j i k x hp hCorners).trans hεBar'
  have hMovedOrbit (B : LBond T → Mat) (hB : ‖B‖ < rMove) (hLie : ∀ c, B c ∈ G.lie) :
      SupportedRegularData T W (retainedBackgroundMovedData V₀ B) (CData * εBar) ∧
        RetainedSupportedMinimalOrbitAt hG T W (retainedBackgroundMovedData V₀ B) aV0
          (B₃ * (CData * εBar)) := by
    have hBbar : ‖B‖ ≤ εBar := hB.le.trans (hrMove₀.trans (min_le_right _ _))
    obtain ⟨hGdata,hMovedData⟩ := hDataMove T hTL hRM₂ W₀ hWideW V₀ εBar hεBar.le
      (min_le_left _ _) hDataBar hV₀ B hBbar hLie
    have hεcut : CData * εBar ≤ aV1 := hDataCut.trans (min_le_left _ _)
    have hαcut : B₃ * (CData * εBar) ≤ aV0 := by
      rw [mul_comm B₃]
      exact (le_div_iff₀ hB₃pos).1 (hDataCut.trans (min_le_right _ _))
    have H := hOrbit T hTL hM hRT hLarge W₀ hW (retainedBackgroundMovedData V₀ B)
      (CData * εBar) (by positivity) hεcut hGdata hMovedData
    exact ⟨hMovedData,H.shrink_cutoff hComplex ((min_le_left _ _).trans (min_le_left _ _)) hαcut⟩
  have hChart (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (Q : Cfg[T]) (hΩ : T.IsWide Ω)
      (hCollarΩ : SupportCollar T (T.ef ⁻¹' Ω)) (hΩW : Ω ⊆ W₀)
      (hGridΩ : ∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ Ω = ⋃ x ∈ C, cell (sM T 0) x)
      (hRegion : RetainedBaseNeighbourhood T m₁ R₁ Ω Z) (hQ : IsGField G Q)
      (hBQ : RetainedBaseFieldBounds hG Z Q aV0) (hWZ : W ⊆ Z)
      (hExt : retainedBaseGaugeExtension (S := T) Z Q = Q) (hQU : Q = U')
      (hMin : SupportedMinimalField T hG W aV0 V₀ (restrictSupport T W Q))
      (hRegQ : SupportedRegularField T hG W (restrictSupport T W Q) (B₃ * ε)) :
      ∃ (D : Forms[T] → retainedLayerBonds T Ω → Mat)
        (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
        RetainedSupportedInnerBackgroundAt hG Ω Q V₀ D F₀ rMove δ (1/2) B₆ B₆' ∧
        RetainedSupportMovedMinimiserAt hG W Ω hΩ Q V₀ D F₀ rMove aV0 (B₆ + 50) := by
    have hBQ' := plaquette_base_bounds_mono (S := T) hG Z Q ((min_le_right _ _).trans (min_le_left _ _) : aV0 ≤ a) hBQ
    have hDataQ : RegularDataOn T W₀ (layerData T Q) ε := by rw [hQU]; exact hDataOn
    obtain ⟨_,_,_,_,hCritical⟩ := hOrbitBase
    have hCriticalQ := hCritical _ hMin
    have h := hCharts T hTL hM hR₁T ((le_max_left _ _).trans hϱ) hTorus hLarge'
      W₀ Ω Z hWideW hΩ hΩW hCollar hCollarΩ hGridΩ hWZ hRegion Q V₀ ε hε hε₀' hQ hBQ'
    rw [hExt] at h
    obtain ⟨D,F₀,hInner⟩ := h (fun c _ => congrArg (fun V => layerData T V c) hQU.symm) hDataQ hCriticalQ
    have hCut := min_le_left r₀ εBar
    have hSmallInner : RetainedSupportMovedInnerCharts hG W Ω Q V₀ D F₀ (min r₀ εBar) t δ (1/2) B₆ B₆' :=
      ⟨hInner.nested,hInner.nearby,
        ⟨hInner.inner.1,fun B hL hB => hInner.inner.2 B hL (hB.trans hCut)⟩,
        fun B hb hL => hInner.phase B (hb.trans_le hCut) hL,
        fun B hb hL => hInner.rows B (hb.trans_le hCut) hL⟩
    have hRegQ' := retained_supported_regularField_mono hG T W _ (heSmall.trans (min_le_left _ _)) hRegQ
    exact ⟨D,F₀,hJoin T hTL hSize hRM5 W Ω hΩ hCollar (Set.preimage_mono hΩW)
      Q V₀ D F₀ δ (1/2) B₆' hQ hRegQ' hSmallInner
      fun B hB hLie => ⟨_,(hMovedOrbit B hB hLie).2⟩⟩
  obtain ⟨Ω,Z,Q,hΩ,D,F₀,hRegion,_,_,_,hMoved,hCompare,hMoves⟩ :=
    hTwo S T hTL hLST hk hT ((le_max_right _ _).trans hϱ) m₁ R₁ R₂ hm₂ hM hRgeom hSep
      W₁ W₀ hW hW₁ hCollar hGrid U hRM₁ aV0 (B₃*ε) (1/2) B₆' (by positivity)
      (heSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hReg hCrit hNest hSub hOrbitBase hChart
  exact ⟨Ω,Z,Q,hΩ,D,F₀,hRegion,hCdBall,hCompare,hMoves,⟨_,hrLt,hMoved⟩,
    fun B hB hLie => by
      have hReal := (hMoved.2.2 B (hB.trans_lt hrLt) fun c => G.lie_subset_lieC (hLie c)).2.2.2.2.2.2.2.2.1 hLie
      exact ⟨(hMovedOrbit B (hB.trans_lt hrLt) hLie).1, (hMovedOrbit B (hB.trans_lt hrLt) hLie).2, hReal.1,
        hReal.2.1⟩⟩

/-- The comparison proposition and the two-move lemma on the same
supported minimiser, with the uniform constants of its moved chart. The last
clause is the orbit of the minimal configurations for the moved data, which
gives the uniqueness of the moved minimiser in an axial gauge, and the values
of the form in the Lie algebra and of the transformation in the group. -/
theorem retained_minimiser_comparison_and_two_moves (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    {C_d : ℝ} (hC_d : 1 ≤ C_d) :
    ∃ (m₁ R₁ R₂ : ℕ) (aV0 εMax B₃ r δ B₆ ϱ Ctm : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < εMax ∧ 1 ≤ B₃ ∧ 0 < r ∧ 0 < δ ∧ 0 ≤ B₆ ∧ 0 < Ctm ∧
    ∀ (S T : SeqDom), T.L = R.L → (hL : S.L = T.L) → (hk : S.k = T.k) → (hT : S.mT = T.mT) →
      T.mM = m₁ → R₂ ≤ T.R → 10 * T.L ^ T.mM < T.L ^ T.mT → ϱ ≤ RM[T] →
    ∀ (W₁ : Set (Fine[S])) (W₀ : Set (Torus[T])), RetainedSupportWideCollar T m₁ R₂ W₀ →
      SupportCollar S W₁ → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ W₀ = ⋃ x ∈ C, cell (sM T 0) x) →
    ∀ U : SupportedConfig S W₁ N, SupportedRegularField S hG W₁ U aV0 → SupportedCriticalField S hG W₁ U →
    let e := retained_comparison_lattice_size S T hL hk hT
    let W := T.ef ⁻¹' W₀
    let W₁' : Set (Fine[T]) := e ▸ W₁
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εMax → SupportedRegularData T W V₀ ε →
    ∃ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (U₀ : Cfg[T]) (hΩ : T.IsWide Ω)
      (D : Forms[T] → retainedLayerBonds T Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
      RetainedBaseNeighbourhood T m₁ R₁ Ω Z ∧
      C_d * ε ≤ r ∧
      RetainedSupportComparisonAt T hG W₀ W₁' m₁ R₁ Ω hΩ U' U₀ V₀ D F₀ aV0 (B₃ * ε) r δ B₆ ∧
      RetainedSupportTwoMovesAt hG W Ω hΩ U₀ V₀ D F₀ r δ (B₆ + 48 * Real.exp (4 * δ)) Ctm ∧
      ∀ B : LBond T → Mat, ‖B‖ ≤ r → (∀ c, B c ∈ G.lie) →
        (∃ α : ℝ, RetainedSupportedMinimalOrbitAt hG T W (retainedBackgroundMovedData V₀ B) aV0 α) ∧
        (∀ i x, retainedSupportMovedForm hG W Ω hΩ U₀ V₀ D F₀ B i x ∈ G.lie) ∧
        ∀ x, principalAdmissibleTransformation T .mean U₀
          (AverageHolo.moveC U₀ (aC T • retainedSupportMovedForm hG W Ω hΩ U₀ V₀ D F₀ B)) x ∈ G.carrier := by
  obtain ⟨m₁, R₁, R₂, aV0, εMax, ε', B₃, r, δ, B₆, ϱ, Ctm, h1, h2, h3, h4, h5, -, h6, -, h7, h8, h9, h10, h11, H⟩ :=
    retained_minimiser_comparison_moved_orbit R hG hGc hconn mMin hC_d one_pos
  refine ⟨m₁, R₁, R₂, aV0, εMax, B₃, r, δ, B₆, ϱ, Ctm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
  intro S T hTL hL hk hT a1 a2 a3 a4 W₁ W₀ b1 b2 b3 b4 U c1 c2 e W W₁' U' V₀ n1 n2 ε e1 e2 e3
  obtain ⟨Ω, Z, U₀, hΩ, D, F₀, g1, g2, g3, g4, ⟨r', hr', g5⟩, g6⟩ :=
    H S T hTL hL hk hT a1 a2 a3 a4 W₁ W₀ b1 b2 b3 b4 U c1 c2 n1 n2 ε e1 e2 e3
  refine ⟨Ω, Z, U₀, hΩ, D, F₀, g1, g2, g3, g4, fun B hB hLie => ?_⟩
  have hReal := (g5.2.2 B (hB.trans_lt hr') fun c => G.lie_subset_lieC (hLie c)).2.2.2.2.2.2.2.2.1 hLie
  exact ⟨⟨_, (g6 B hB hLie).2⟩, hReal.1, hReal.2.1⟩

end

end CoreLean.RetainedVariational
