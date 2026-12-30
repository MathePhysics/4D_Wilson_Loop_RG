module

public import CoreLean.RetainedSupportTwoMoves
public import CoreLean.RetainedSupportMovedMinimiserUniform
public import CoreLean.RetainedSupportMinimiserComparison

@[expose] public section

/-! The uniform two-move comparison on either retained Dirichlet domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete WalkLocal SmallFieldBlocks
  RetainedGauge BlockFormDirichlet LayerBump LatticeKappa RetainedAdmissiblePair
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Rows[" T "]" => LBond T → Mat
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

/-- The segment bound and the relative gauge for two moves of the same
physical supported minimiser. -/
def RetainedSupportTwoMovesAt (hG : G.LieInput) (W : Set (Fine[S])) (Ω : Set (Torus[S]))
    (hΩ : S.IsWide Ω) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]) (r δ Bcomp Ctm : ℝ) : Prop :=
  ∀ (B₁ B₂ : Rows[S]), (∀ c, B₁ c ∈ G.lieC) → (∀ c, B₂ c ∈ G.lieC) →
    ‖B₁‖ ≤ r → ‖B₂‖ ≤ r →
  ∀ (s : Finset (LBond S)), (∀ c ∉ s, (B₂ - B₁) c = 0) → ∀ p : BPt S,
    let φ := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let K₁ := φ B₁
    let K₂ := φ B₂
    let Z₁ := AverageHolo.moveC U (aC S • K₁)
    let Z₂ := AverageHolo.moveC U (aC S • K₂)
    let w₁ := principalAdmissibleTransformation S .mean U Z₁
    let w₂ := principalAdmissibleTransformation S .mean U Z₂
    let A := gaugeForm S w₁ (retainedTwoMovesRelativeForm S K₁ K₂)
    let w := retainedTwoMovesGauge (S := S) w₁ w₂
    let a := sp S.L S.k p.val.1
    ∃ y : Bp S, S.ef y.val = p.val.2 ∧
      let η := 2 * Bcomp * retainedComparisonMoment S δ s (B₂ - B₁) y
      η ≤ 16 * Bcomp * (S.toContSeq).c1 (1 / 2) δ *
        Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖B₂ - B₁‖ ∧
      Z₂.gauge w₂ = (AverageHolo.moveC (Z₁.gauge w₁) (aC S • A)).gauge w ∧
      (∀ x, w x ∈ G.complexified) ∧
      ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
        (a * ‖fun i => (K₂ - K₁) i x‖ +
          a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ ≤ η) ∧
        a * ‖fun i => A i x‖ + ‖(w x : Mat) - 1‖ ≤ Ctm * η ∧
        a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U (K₂ - K₁)) i x‖ + a^3 * ‖fun i => Lap (aC S) U ((K₂ - K₁) i) x‖ ≤ η

/-- The common separation needed for the block charts and the weighted sum. -/
def retainedSupportTwoMovesSeparation (L : ℕ) (δ : ℝ) : ℝ :=
  max (2 * (L : ℝ)) (max 1 ((16 * Real.log (L : ℝ) + 4) / ((1 / 2) * δ)))

private theorem two_moves_grid_bounds (S : SeqDom) (L : ℕ) (hSL : S.L = L) (δ : ℝ)
    (hϱ : retainedSupportTwoMovesSeparation L δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    2 * S.L ≤ S.R * S.L ^ S.mM ∧
      S.toContSeq.r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hSizeReal := (le_max_left (2 * (L : ℝ)) _).trans hϱ
    rw [← hSL] at hSizeReal
    exact_mod_cast hSizeReal
  · change max 1 ((16 * Real.log (S.L : ℝ) + 4) / ((1 / 2) * δ)) ≤ _
    rw [show (S.L : ℝ) = (L : ℝ) from congrArg (fun l : ℕ => (l : ℝ)) hSL]
    exact (le_max_right _ _).trans hϱ

/-- The cutoff and relative-gauge constant depend only on the group and
lattice spacing. The closed data radius uses the available open chart
radius and its moved-field bound, and works on both Dirichlet domains. -/
theorem retained_support_two_moves_uniform (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ αMax Ctm : ℝ, 0 < αMax ∧ 0 < Ctm ∧
    ∀ (rMove δ Cmm : ℝ), 0 < rMove → 0 < δ → 0 ≤ Cmm →
    ∃ r ϱ : ℝ, 0 < r ∧ r < rMove ∧ retainedSupportTwoMovesSeparation L δ ≤ ϱ ∧
    ∀ (S : SeqDom), S.L = L → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω),
    ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ)
      (D : Forms[S] → retainedLayerBonds S Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    ∀ (α aV0 βb B₆ B₆' : ℝ), 0 ≤ α → α ≤ αMax → 0 ≤ B₆ →
      SupportCollar S W → IsGField G U →
      SupportedRegularField S hG W (restrictSupport S W U) α →
      RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ rMove δ βb B₆ B₆' →
      RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ rMove aV0 Cmm →
      RetainedSupportTwoMovesAt hG W Ω hΩ U V₀ D F₀ r δ (B₆ + 48 * Real.exp (4 * δ)) Ctm := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨rGauge, Ctm, hrGauge, hCtm, hTwo⟩ := retained_support_two_moves G hGc h hh
  let αMax := 2 * rGauge / (L : ℝ)^2
  refine ⟨αMax, Ctm, div_pos (mul_pos (by norm_num) hrGauge) (pow_pos hLp 2), hCtm, ?_⟩
  intro rMove δ Cmm hrMove hδ hCmm
  let t : ℝ := min (1 / 256) (rGauge / 2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos hrGauge)
  have hCmm' : 0 < Cmm + 1 := by linarith only [hCmm]
  let r := min (rMove / 2) (t / (Cmm + 1))
  have hr : 0 < r := lt_min (half_pos hrMove) (div_pos ht hCmm')
  have hr' : r < rMove := (min_le_left _ _).trans_lt (half_lt_self hrMove)
  have hRadius : Cmm * r ≤ t := calc
    Cmm * r ≤ r * (Cmm + 1) := by
      rw [mul_comm Cmm r]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
    _ ≤ t := (le_div_iff₀ hCmm').mp (min_le_right _ _)
  refine ⟨r, retainedSupportTwoMovesSeparation L δ, hr, hr', le_rfl, ?_⟩
  intro S hSL hϱ W Ω hΩ U V₀ D F₀ α aV0 βb B₆ B₆' hα hαMax hB₆ hW hU hReg hInner hMoved
  have hSh : hS S = h := by rw [hS, hSL]
  obtain ⟨hSize, hSum⟩ := two_moves_grid_bounds S L hSL δ hϱ
  have hαSmall : (S.L : ℝ)^2 * α ≤ 2 * rGauge := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).mp hαMax
  have hBounds := retained_support_bounds_of_restriction hG S W U hReg
  have hPla := retained_support_continued_determining_plaquettes S hG hW hSize U hα hBounds
  intro B₁ B₂ hB₁ hB₂ hBr₁ hBr₂ s hs p
  obtain ⟨y, hy, hDecay, hEq, hLocal⟩ := hTwo S hSh hG U α hα hαSmall hU hPla
    W Ω hΩ V₀ D F₀ r rMove aV0 δ βb B₆ B₆' Cmm hr' hδ hB₆ hCmm hSize hSum hRadius
    hInner hMoved B₁ B₂ hB₁ hB₂ hBr₁ hBr₂ s hs p
  obtain ⟨_, _, hw₁, _⟩ := hMoved.2.2 B₁ (hBr₁.trans_lt hr') hB₁
  obtain ⟨_, _, hw₂, _⟩ := hMoved.2.2 B₂ (hBr₂.trans_lt hr') hB₂
  refine ⟨y, hy, hDecay, hEq, ?_, hLocal⟩
  intro x
  exact G.complexified.mul_mem (hw₂ x).2 (G.complexified.inv_mem (hw₁ x).2)

/-- The continued background and its two-move comparison share the
same inner reconstruction and moved minimiser in both domain branches. -/
theorem retained_support_two_moves_of_moved_charts (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {r₀ t aV0 δ B₆ : ℝ}
    (hr₀ : 0 < r₀) (ht : 0 < t) (haV0 : 0 < aV0) (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) :
    ∃ α r rMove ϱ Ctm : ℝ,
    0 < α ∧ 0 < r ∧ r < rMove ∧ rMove ≤ r₀ ∧ 0 < Ctm ∧
    ∀ (S : SeqDom), S.L = L → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω),
      SupportCollar S W → S.ef ⁻¹' Ω ⊆ W →
    ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ)
      (D : Forms[S] → retainedLayerBonds S Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]) (βb B₆' : ℝ),
      IsGField G U → SupportedRegularField S hG W (restrictSupport S W U) α →
      RetainedSupportMovedInnerCharts hG W Ω U V₀ D F₀ r₀ t δ βb B₆ B₆' →
      (∀ B : Rows[S], ‖B‖ < rMove → (∀ c, B c ∈ G.lie) → ∃ ξ : ℝ,
        RetainedSupportedMinimalOrbitAt hG S W (retainedBackgroundMovedData V₀ B) aV0 ξ) →
      RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ rMove δ βb B₆ B₆' ∧
      RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ rMove aV0 (B₆ + 50) ∧
      RetainedSupportTwoMovesAt hG W Ω hΩ U V₀ D F₀ r δ (B₆ + 48 * Real.exp (4 * δ)) Ctm := by
  obtain ⟨rMove, hrMove, hrMove₀, hBackground⟩ :=
    retained_support_moved_background_uniform_continued hG hGc hconn L hL hr₀ ht haV0 hB₆
  obtain ⟨αMax, Ctm, hαMax, hCtm, hSelect⟩ := retained_support_two_moves_uniform hG hGc L hL
  have hCmm : 0 ≤ B₆ + 50 := by positivity
  obtain ⟨r, ϱTwo, hr, hr', _, hTwo⟩ := hSelect rMove δ (B₆ + 50) hrMove hδ hCmm
  let α := min rMove αMax
  let ϱ := max (5 * (L : ℝ)) ϱTwo
  have hα : 0 < α := lt_min hrMove hαMax
  refine ⟨α, r, rMove, ϱ, Ctm, hα, hr, hr', hrMove₀, hCtm, ?_⟩
  intro S hSL hWalk hϱ W Ω hΩ hW hΩW U V₀ D F₀ βb B₆' hU hReg hCharts hOrbit
  have hSize : 5 * S.L ≤ S.R * S.L ^ S.mM := by
    have hSizeReal := (le_max_left (5 * (L : ℝ)) ϱTwo).trans hϱ
    rw [← hSL] at hSizeReal
    exact_mod_cast hSizeReal
  have hRegMove := retained_supported_regularField_mono hG S W (restrictSupport S W U)
    (min_le_left rMove αMax) hReg
  obtain ⟨hInner, hMoved⟩ := hBackground S hSL hWalk hSize W Ω hΩ hW hΩW
    U V₀ D F₀ δ βb B₆' hU hRegMove hCharts hOrbit
  exact ⟨hInner, hMoved, hTwo S hSL ((le_max_right _ _).trans hϱ) W Ω hΩ U V₀ D F₀
    α aV0 βb B₆ B₆' hα.le (min_le_right rMove αMax) hB₆ hW hU hReg hInner hMoved⟩

/-- Compare the two minimisers and two moves on the very same selected
comparison domain, continuation, and physical fixed-point chart. -/
theorem retained_support_two_moves_of_minimiser_comparison (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hComplex : G.carrier ≤ G.complexified) (L : ℕ) (hL : 3 ≤ L)
    {rMove δ B₆ Cmm : ℝ} (hrMove : 0 < rMove) (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hCmm : 0 ≤ Cmm) :
    ∃ αMax r ϱ Ctm : ℝ, 0 < αMax ∧ 0 < r ∧ r < rMove ∧ 0 < Ctm ∧
    ∀ (S T : SeqDom), T.L = L → (hLST : S.L = T.L) → (hk : S.k = T.k) → (hT : S.mT = T.mT) →
      ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (m R₁ R₂ : ℕ), 2 ≤ m → T.mM = m → T.L * (20 + 5 * R₁) + 6 ≤ R₂ →
      (20 + 5 * (R₁ : ℝ)) * (T.L : ℝ)^m * T.L ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (W₁ : Set (Fine[S])) (W₀ : Set (Torus[T])),
      RetainedSupportWideCollar T m R₂ W₀ →
      SupportCollar S W₁ → SupportCollar T (T.ef ⁻¹' W₀) →
      (∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧
        W₀ = ⋃ x ∈ C, cell (sM T 0) x) →
    ∀ (U : SupportedConfig S W₁ N), 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (aV0 α βb B₆' : ℝ), 0 ≤ α → α ≤ αMax →
      SupportedRegularField S hG W₁ U aV0 → SupportedCriticalField S hG W₁ U →
    let e := retained_comparison_lattice_size S T hLST hk hT
    let W := T.ef ⁻¹' W₀
    let W₁' : Set (Fine[T]) := e ▸ W₁
    let U' : Cfg[T] := e ▸ supportedConfigValue S W₁ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (e ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (e.symm ▸ x : Fine[S]) ∈ W₁) →
    RetainedSupportedMinimalOrbitAt hG T W V₀ aV0 α →
    (∀ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (U₀ : Cfg[T]) (hΩ : T.IsWide Ω),
      SupportCollar T (T.ef ⁻¹' Ω) → Ω ⊆ W₀ →
      (∃ C : Set (Torus[T]), C ⊆ Lat (ellT T.L T.mT) (sM T 0) ∧ Ω = ⋃ x ∈ C, cell (sM T 0) x) →
      RetainedBaseNeighbourhood T m R₁ Ω Z → IsGField G U₀ → RetainedBaseFieldBounds hG Z U₀ aV0 →
      W ⊆ Z → retainedBaseGaugeExtension (S := T) Z U₀ = U₀ → U₀ = U' →
      SupportedMinimalField T hG W aV0 V₀ (restrictSupport T W U₀) →
      SupportedRegularField T hG W (restrictSupport T W U₀) α →
      ∃ (D : Forms[T] → retainedLayerBonds T Ω → Mat)
        (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
        RetainedSupportedInnerBackgroundAt hG Ω U₀ V₀ D F₀ rMove δ βb B₆ B₆' ∧
        RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ rMove aV0 Cmm) →
    ∃ (Ω : Set (Torus[T])) (Z : Set (Fine[T])) (U₀ : Cfg[T]) (hΩ : T.IsWide Ω)
      (D : Forms[T] → retainedLayerBonds T Ω → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
      RetainedBaseNeighbourhood T m R₁ Ω Z ∧ IsGField G U₀ ∧
      SupportedRegularField T hG W (restrictSupport T W U₀) α ∧
      RetainedSupportedInnerBackgroundAt hG Ω U₀ V₀ D F₀ rMove δ βb B₆ B₆' ∧
      RetainedSupportMovedMinimiserAt hG W Ω hΩ U₀ V₀ D F₀ rMove aV0 Cmm ∧
      RetainedSupportComparisonAt T hG W₀ W₁' m R₁ Ω hΩ U' U₀ V₀ D F₀ aV0 α r δ B₆ ∧
      RetainedSupportTwoMovesAt hG W Ω hΩ U₀ V₀ D F₀ r δ (B₆ + 48 * Real.exp (4 * δ)) Ctm := by
  obtain ⟨αMax, Ctm, hαMax, hCtm, hSelect⟩ := retained_support_two_moves_uniform hG hGc L hL
  obtain ⟨r, ϱ, hr, hr', hSepTwo, hTwo⟩ := hSelect rMove δ Cmm hrMove hδ hCmm
  refine ⟨αMax, r, ϱ, Ctm, hαMax, hr, hr', hCtm, ?_⟩
  intro S T hTL hLST hk hT hϱ m R₁ R₂ hm hM hR₂ hSep W₁ W₀ hW hW₁ hCollar hGrid U hRM₁
    aV0 α βb B₆' hα hαsmall hReg hCrit e W W₁' U' V₀ hNest hSub hOrbit hChart
  obtain ⟨hRM, hSum⟩ := two_moves_grid_bounds T L hTL δ (hSepTwo.trans hϱ)
  obtain ⟨Ω, Z, U₀, hΩ, D, F₀, hRegion, hU₀, hReg₀, hInner, hMoved, hCompare⟩ :=
    retained_support_minimiser_comparison_of_moved_charts S T hG hComplex hLST hk hT
      m R₁ R₂ hm hM hR₂ hSep W₁ W₀ hW hW₁ hCollar hGrid U hRM₁ hRM
      aV0 α r rMove δ βb B₆ B₆' Cmm hr.le hr' hδ hB₆ hSum hReg hCrit hNest hSub hOrbit hChart
  exact ⟨Ω, Z, U₀, hΩ, D, F₀, hRegion, hU₀, hReg₀, hInner, hMoved, hCompare,
    hTwo T hTL hϱ W Ω hΩ U₀ V₀ D F₀ α aV0 βb B₆ B₆' hα hαsmall hB₆ hCollar hU₀ hReg₀ hInner hMoved⟩

end

end CoreLean.RetainedVariational
