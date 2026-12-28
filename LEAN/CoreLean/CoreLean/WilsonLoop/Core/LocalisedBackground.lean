module

public import CoreLean.WilsonLoop.Core.BoundaryChangeStep
public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.StepInnerOuter
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The localised minimiser and the minimiser

The Core's `lem:localised-background` for a set `Y ⊆ Ω_n` which is a union of cubes of the grid of side `L M_c`: the minimiser `U_Y` of
the sequence localised to `Y`, for the mixed data of the averages of a minimiser `F`, has averages of the order `n` which differ from
those of `F` by `C ε e^{-δd}` at the distance `(d + K) L^{n+1}` from the complement of `Y`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_localisedField_close`.

## References

* Core, `lem:localised-background`, `def:localised-sequence`, `prop:comparison`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices Blocks DomainSeq

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The localised minimiser near a minimiser of a sequence with larger domains** (Core, `lem:localised-background` and the proof of `lem:chain-boundary-fields`, for
general sequences of domains): the domains of a sequence `D₂` lie in those of `D`, `F` is the minimiser of `D` for regular data `V` on a support `W` in the axial gauge, and
the localised minimiser is that of `D₂` and `Y`, for the averages of `F`. The set `Y ⊆ Ω_n(D₂) \ Ω_{n+2}(D₂)` is a union of cubes of the side `L M_c` in `W`, and two sites outside
`Ω_{n+1}(D₂) ∩ Ω_{n+1}(Y)` within `L^{n+1}` lie on the same side of `Ω_{n+1}(D₂)`. The conclusions are those of `exists_localisedField_close`, the case `D₂ = D`: a
label which was formed at an earlier step has smaller domains than the label which later steps and operations form from it. -/
theorem exists_localisedField_close_of_subset [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D D₂ : DomainSeq S e he R) (_ : ∀ i, D₂.Ω i ⊆ D.Ω i) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {n : ℕ} (hn : n + 1 ≤ S.k) {Y : Finset (Site S.size)}, Disjoint Y (D₂.Ω (n + 2)) →
      (∀ hg : eMc + 1 ≤ S.mT + S.k, (S.grid (eMc + 1) hg).IsUnion Y) → Y ⊆ D₂.Ω n → Y ⊆ W.sites →
      (∀ x x', x ∉ (D₂.boundarySeq P Y n hn).Ω (n + 1) → x' ∉ (D₂.boundarySeq P Y n hn).Ω (n + 1) → dinf x x' ≤ S.L ^ (n + 1) →
        (x ∈ D₂.Ω (n + 1) ↔ x' ∈ D₂.Ω (n + 1))) →
    ∀ {V : Data G S} {ε : ℝ}, 0 ≤ ε → ε ≤ c → IsRegularData P.hr D W.sites V ε →
    ∀ F : GField G S.size, F = (axialMinimiser P.hr D W.sites P.hG P.𝔱 P.a₀v P.a₁v V).extend V.background →
      D.IsAxialGauge P.𝔱 P.hr F ∧ axialMinimiser P.hr D W.sites P.hG P.𝔱 P.a₀v P.a₁v V ∈ fieldsWithData P.hr D W.sites V ∧
      (2 * S.L ≤ 27 * S.L ^ P.eMc ∧ (D₂.boundarySeq P Y n hn).ContainsLayerBlocks Y ∧ (D₂.boundarySeq P Y n hn).ContainsΩOneBonds Y ∧
        MinimalOrbit P.hr (D₂.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v K.B₃ ∧ IsRegularData P.hr (D₂.boundarySeq P Y n hn) Y
          (D₂.boundaryData P n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)) P.a₁v) ∧
      ∀ (b : Fin 4 × Site (S.cellNum n)) (d : ℝ), 0 ≤ d →
        (∀ z ∉ Y, (d + (2 * (S.L : ℝ) ^ (eMc + 2) + 5)) * (S.L : ℝ) ^ (n + 1) ≤ dinf ((S.cells n (Nat.le_of_succ_le hn)).centre b.2) z) →
        ‖(((D₂.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b.1 b.2 *
          (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-δ * d) * ε) ∧
        (b ∉ S.bondsMeeting n (Nat.le_of_succ_le hn) (D₂.Ω (n + 1)) →
          D₂.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b.1 b.2 =
            fieldAverage S P.hr n (Nat.le_of_succ_le hn) F b.1 b.2) := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨0, 0, fun K _ _ _ => ⟨0, fun _ _ => ⟨1, 1, 1, one_pos, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩⟩⟩
  obtain ⟨hL3, -⟩ := hL
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, -, hR₂, ha₀, hβ₀, hδ, hC, Hcmp⟩ := exists_comparison_fieldAverage hG hr L 2
  obtain ⟨cs, hcs, Hmix⟩ := exists_norm_fieldAverage_sub_mixedData_le (N := N) hG hr L
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := exists_isRegularData_of_fieldAverage_close hG hr L
  refine ⟨m₁, R₂ + 1, fun K hK hKe hKR' => ⟨m₁ + Q + K.eM₁ + K.R₂ + 3, fun eMc heMc₀ => ?_⟩⟩
  set A : ℝ := max 1 (4 * (59 * Real.sqrt N)) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hB1 := K.one_le_B₃
  set T : ℝ := 2 * ((L : ℝ) ^ 2 * K.B₃) + 2 * (A * K.B₃) with hT
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hLB : 1 ≤ (L : ℝ) ^ 2 * K.B₃ := one_le_mul_of_one_le_of_one_le hL2 hB1
  have hAB : 1 ≤ A * K.B₃ := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hT1 : 1 ≤ T := by linarith only [hT, hLB, hAB]
  have hTC : 1 ≤ C₂ * T := one_le_mul_of_one_le_of_one_le hC₂ hT1
  have ha₁ := K.a₁v_pos
  set κ : ℝ := min (min a₀ cs) (min (min β₀ r₂) K.a₁v) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min ha₀ hcs) (lt_min (lt_min hβ₀ hr₂) ha₁)
  have hX : 1 ≤ K.B₃ * (C₂ * T) := one_le_mul_of_one_le_of_one_le hB1 hTC
  have hX0 : 0 < K.B₃ * (C₂ * T) := one_pos.trans_le hX
  refine ⟨κ / (K.B₃ * (C₂ * T)), C * (A * K.B₃), δ / 2, div_pos hκ0 hX0, mul_pos hC (one_pos.trans_le hAB), half_pos hδ, ?_⟩
  intro S hSL e he R _ D D₂ hDD P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ W n hn Y hΩ hYu hYΩ hYW hside V ε hε hεc hV F hF
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a, b⟩ := P
  dsimp only at hPr hPe hPt hPM hPa₀ hPa₁
  obtain rfl := hPr.symm
  obtain rfl := hPe.symm
  obtain rfl := hPM.symm
  obtain rfl := hPa₀.symm
  obtain rfl := hPa₁.symm
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  subst hSL
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hKeM : K.eM₁ ≤ eMc := by omega
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  -- the sizes of the blocks
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := by
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hMc₁ : (R₂ + 1) * S.L ^ m₁ ≤ S.L ^ eMc := (Nat.mul_le_mul hKR' (hple hKe)).trans hMc
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  have hRe : 27 * S.L ^ eMc ≤ R * S.L ^ e := Nat.mul_le_mul hR (hple hle)
  -- the numbers
  have hεX : K.B₃ * (C₂ * T) * ε ≤ κ := by rw [mul_comm]; exact (le_div_iff₀ hX0).1 hεc
  have hB0 : 0 < K.B₃ := one_pos.trans_le hB1
  have hTε : 0 ≤ T * ε := mul_nonneg (one_pos.trans_le hT1).le hε
  have hCTε : 0 ≤ C₂ * (T * ε) := mul_nonneg (one_pos.trans_le hC₂).le hTε
  have hε3 : K.B₃ * (C₂ * (T * ε)) ≤ κ := le_trans (le_of_eq (by ring)) hεX
  have hε2 : C₂ * (T * ε) ≤ κ := (le_mul_of_one_le_left hCTε hB1).trans hε3
  have hε1 : T * ε ≤ κ := (le_mul_of_one_le_left hTε hC₂).trans hε2
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg hB0.le hε
  have hABε : 0 ≤ A * (K.B₃ * ε) := mul_nonneg (one_pos.trans_le hA1).le hBε
  have hTe : T * ε = 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) + 2 * (A * (K.B₃ * ε)) := by rw [hT]; ring
  have hLBε : K.B₃ * ε ≤ (S.L : ℝ) ^ 2 * (K.B₃ * ε) := le_mul_of_one_le_left hBε hL2
  have hβε : A * (K.B₃ * ε) ≤ κ := by linarith only [hTe, hLBε, hε1, hABε, hBε]
  have hBεκ : K.B₃ * ε ≤ κ := by linarith only [hTe, hLBε, hε1, hABε, hBε]
  have hκa₀ : κ ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hκcs : κ ≤ cs := (min_le_left _ _).trans (min_le_right _ _)
  have hκβ : κ ≤ β₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκr : κ ≤ r₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκa₁ : κ ≤ K.a₁v := (min_le_right _ _).trans (min_le_right _ _)
  have hεa₁ : ε ≤ K.a₁v := (le_mul_of_one_le_left hε hB1).trans (hBεκ.trans hκa₁)
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos hB0 ha₁
    linarith only [h1, h2]
  -- the minimiser on the support `W`
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  have hRM : 4 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRe
  have hRM2 : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRe
  have hMin : ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {R₁ : ℕ} [NeZero R₁] (D₁ : DomainSeq S e₁ he₁ R₁) (W₁ : D₁.Support K.eM₁ heM₁ K.R₂) (_ : K.eM₁ ≤ e₁)
      (_ : 27 * S.L ^ eMc ≤ R₁ * S.L ^ e₁) {V₁ : Data G S} {ε₁ : ℝ} (_ : 0 ≤ ε₁) (_ : ε₁ ≤ K.a₁v) (_ : IsRegularData hr' D₁ W₁.sites V₁ ε₁),
      IsCritical hr' D₁ W₁.sites hG' K.a₀v V₁ (axialMinimiser hr' D₁ W₁.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V₁) ∧
      axialMinimiser hr' D₁ W₁.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V₁ ∈ regularFields D₁ W₁.sites hG' (K.B₃ * ε₁) ∧
      D₁.IsAxialGaugeOn W₁.sites (TransportRule.mean S hr' hG') hr' V₁
        (axialMinimiser hr' D₁ W₁.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V₁) ∧
      MinimalOrbit hr' D₁ W₁.sites hG' K.a₀v K.a₁v K.B₃ := by
    intro e₁ he₁ R₁ _ D₁ W₁ h1 h2 V₁ ε₁ hε₁ hε₁' hV₁
    have hO : MinimalOrbit hr' D₁ W₁.sites hG' K.a₀v K.a₁v K.B₃ :=
      hK D₁ ⟨rfl, h1, (hMc.trans (Nat.le_mul_of_pos_left _ (by omega))).trans h2, hTen⟩ heM₁ W₁
    have hRM₁ : 2 * S.L ≤ R₁ * S.L ^ e₁ := le_trans (by omega) h2
    have hWL := W₁.containsLayerBlocks hRM₁ hR2
    have hWO := W₁.containsΩOneBonds (by omega : 0 < K.R₂)
    obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr' hG') hRM₁ hWL hWO hO ha₁.le (hV₁.mono hε₁')
    have hreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr' hG') hRM₁ hWL hWO hO hε₁ hε₁' hV₁
    exact ⟨hmin.isCritical (le_trans (by omega) h2) (W₁.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
      (regularFields_mono (mul_le_mul_of_nonneg_left hε₁' hB0.le) hreg), hreg, hax, hO⟩
  obtain ⟨hcU, hrU, haxU, -⟩ := hMin D W (hKeM.trans hle) hRe hε hεa₁ hV
  set U := axialMinimiser hr' D W.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V with hU
  replace hF : F = U.extend V.background := hF
  have haxF : D.IsAxialGauge (TransportRule.mean S hr' hG') hr' F := by rw [hF]; exact haxU
  -- the localised sequence with its supports
  set D' : DomainSeq S eMc he' 27 := D₂.boundarySeq ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn with hD'
  have hM₁ : 0 < K.M₁ := pow_pos hLp _
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hm₁k : m₁ ≤ S.mT + S.k := by omega
  let WK : D'.Support K.eM₁ heM₁ K.R₂ := localisedSeqSupport (D := D₂) (heMc_le := hle) (hR := hR)
    ((hYu hgr).of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu hgr) hM₁ hMc
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) := localisedSeqSupport (D := D₂) (heMc_le := hle) (hR := hR)
    ((hYu hgr).of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu hgr) hM₁ hMc₁
  have hsub₂ : ∀ i, D'.Ω i ⊆ D₂.Ω i := fun i => boundarySeq_Ω_subset i
  have hsub : ∀ i, D'.Ω i ⊆ D.Ω i := fun i => (hsub₂ i).trans (hDD i)
  have haxF₂ : D₂.IsAxialGauge (TransportRule.mean S hr' hG') hr' F := fun x m hm => haxF x m (hm.trans_le (by
    by_contra hlt
    exact (Finset.mem_sdiff.1 (D.mem_sdiff_sc x)).2 (D.Ω_anti (by omega) (hDD _ (Finset.mem_sdiff.1 (D₂.mem_sdiff_sc x)).1))))
  have hrU₂ : U ∈ regularFields D₂ W.sites hG' (K.B₃ * ε) :=
    ⟨fun j hj p hp => hrU.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter_left (hDD j)) hp), fun j hj b hb hb' => hrU.2 j hj b hb (bondsIn_mono (hDD j) hb')⟩
  have hD'2 : ∀ i, n + 2 ≤ i → D'.Ω i = ∅ := fun i hi => localisedSeq_Ω_of_lt (by omega)
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  -- the mixed data of the averages of `F`
  set V' : Data G S := mixedData S hr' (D₂.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F) (fieldAverage S hr' n hnk F) with hV'
  have hdinf : ∀ {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)), i ≤ n + 1 →
      dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤ S.L ^ (n + 1) := fun hi b h =>
    (CubeGrid.dinf_centre_add_unit_le (S.cells _ hi) b.2 b.1).trans (hple h)
  have hV'n : ∀ b : Fin 4 × Site (S.cellNum n), b ∉ S.bondsMeeting n hnk (D₂.Ω (n + 1)) → V' n b.1 b.2 = fieldAverage S hr' n hnk F b.1 b.2 := fun b hb => by
    rw [hV', mixedData_of_notMem hnk hb, fieldAverage_straightExt_self]
  have hV's : ∀ b ∈ D'.layerBonds (n + 1) hn, V' (n + 1) b.1 b.2 = fieldAverage S hr' (n + 1) hn F b.1 b.2 := fun b hb => by
    rw [hV', mixedData_of_mem hn (Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hb).1.imp (fun h => hsub₂ _ h) fun h => hsub₂ _ h)), fieldAverage_straightExt_self]
  have hcase : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, i ≤ n ∨ i = n + 1 := fun i hi b hb => by
    by_contra h
    have h2 := (D'.mem_layerBonds.1 hb).1
    rw [hD'2 i (by omega)] at h2
    exact h2.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
  have hP : ∀ m, m ≤ n + 1 → 1 ≤ m → D₂.HasSmallPlaquettes m F (K.B₃ * ε) := fun m hm hW => by
    rw [hF]
    exact HasSmallPlaquettes.of_mem_regularFields hG' hBε hrU₂ V.background (hm.trans hn) ((D₂.Ω_anti hW).trans ((hDD 1).trans W.Ω_one_subset))
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ Y → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      ‖((fieldAverage S hr' i hi (U.extend V.background) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ A * (K.B₃ * ε) := by
    intro i hi b hb h1 h2
    rw [← hF]
    rcases hcase i hi b hb with h | rfl
    · obtain ⟨-, h3, h4⟩ := D'.mem_layerBonds.1 hb
      have h5 : D'.Ω (n + 1) ⊆ D'.Ω (i + 1) := D'.Ω_anti (Nat.succ_le_succ h)
      have h6 : (S.cells i hi).centre b.2 ∈ D₂.Ω (n + 1) ↔ (S.cells i hi).centre (b.2 + unit _ b.1) ∈ D₂.Ω (n + 1) :=
        hside _ _ (fun h' => h3 (h5 h')) (fun h' => h4 (h5 h')) (hdinf hi b (h.trans n.le_succ))
      have hen : 1 ≤ e := by omega
      exact Hmix rfl D₂ hen n hn haxF₂ hBε (hBεκ.trans hκcs) (hP n n.le_succ) (hP (n + 1) le_rfl n.succ_pos) h b.1 b.2 (hYΩ h1) (hYΩ h2) h6 (Finset.disjoint_left.1 hΩ h1) (Finset.disjoint_left.1 hΩ h2)
    · rw [hV's b hb, sub_self, norm_zero]
      exact hABε
  have hVreg : IsRegularData hr' D' Y V' (C₂ * (T * ε)) :=
    Hreg rfl (D := D) (D' := D') hRM' hsub WK (by omega) (by omega) hYW hBε hrU.1 V.background V' hABε hdev
      (by linarith only [hTe, hABε]) (by have h0 : 0 ≤ (S.L : ℝ) ^ 2 * (K.B₃ * ε) := hBε.trans hLBε
                                         linarith only [hTe, h0]) (hε1.trans hκr)
  -- the localised minimiser
  obtain ⟨hcU', hrU', haxU', hO'⟩ := hMin D' WK hKeM le_rfl hCTε (hε2.trans hκa₁) hVreg
  have hU' : D₂.localisedMinimiser ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn (fieldAverage S hr' (n + 1) hn F)
      (fieldAverage S hr' n hnk F) = axialMinimiser hr' D' Y hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V' :=
    localisedMinimiser_eq_axialMinimiser hRM' (WK.containsLayerBlocks hRM' hR2) (WK.containsΩOneBonds (by omega)) hO' ha₁.le K.a₀v_pos.le
      K.a₀v_le_regAvgSmallConst _ _
  have hloc : D₂.localisedField ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn (fieldAverage S hr' (n + 1) hn F)
      (fieldAverage S hr' n hnk F) = fieldAverage S hr' n hnk ((axialMinimiser hr' D' Y hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V').extend V'.background) := by
    rw [localisedField, hU']
    rfl
  refine ⟨haxF, hcU.1.2, ⟨hRM', WK.containsLayerBlocks hRM' hR2, WK.containsΩOneBonds (by omega), hO', hVreg.mono (hε2.trans hκa₁)⟩, fun b d hd hb => ?_⟩
  show ‖(((D₂.localisedField _ Y n hn (fieldAverage S hr' (n + 1) hn F) (fieldAverage S hr' n hnk F) b.1 b.2 * (fieldAverage S hr' n hnk F b.1 b.2)⁻¹ :
    G.carrier) : GLN) : Mat) - 1‖ ≤ _ ∧ (_ → D₂.localisedField _ Y n hn (fieldAverage S hr' (n + 1) hn F) (fieldAverage S hr' n hnk F) b.1 b.2 =
      fieldAverage S hr' n hnk F b.1 b.2)
  rw [hloc]
  have hpw : (0 : ℝ) < (S.L : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast hLp) _
  set t : ℝ := 2 * (S.L : ℝ) ^ (eMc + 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have htri : ∀ x y z : Site S.size, (dinf x z : ℝ) ≤ dinf x y + dinf y z := fun x y z => by exact_mod_cast dinf_triangle x y z
  -- the distance of the blocks of the bond from the complement of `Y`
  have hx : ∀ x ∈ S.bondCells hnk b, ∀ z ∉ Y, (d + (t + 4)) * (S.L : ℝ) ^ (n + 1) ≤ dinf x z := fun x hx z hz => by
    have h1 := hb z hz
    have h2 : dinf x ((S.cells n hnk).centre b.2) ≤ S.L ^ (n + 1) := by
      have h3 := S.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
      have h4 : 3 * S.L ^ n ≤ S.L ^ (n + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h3L
      omega
    have h3 : (dinf ((S.cells n hnk).centre b.2) x : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := by rw [dinf_comm]; exact_mod_cast h2
    have h4 := htri ((S.cells n hnk).centre b.2) x z
    have h5 : (d + (t + 5)) * (S.L : ℝ) ^ (n + 1) = (d + (t + 4)) * (S.L : ℝ) ^ (n + 1) + (S.L : ℝ) ^ (n + 1) := by ring
    linarith only [h1, h3, h4, h5]
  have hdt : 0 ≤ d * (S.L : ℝ) ^ (n + 1) := mul_nonneg hd hpw.le
  have htp : 0 ≤ t * (S.L : ℝ) ^ (n + 1) := mul_nonneg ht0 hpw.le
  have hdepth : ∀ m ≤ n + 1, (minimalDepth S eMc K.M₁ m : ℝ) ≤ t * (S.L : ℝ) ^ (n + 1) := fun m hm => by
    have h1 := minimalDepth_add_pow_le (S := S) (eMc := eMc) (M₁ := K.M₁) (Nat.pow_le_pow_right hLp hKeM) m
    have h2 : 2 * S.L ^ (eMc + 2) * S.L ^ m ≤ 2 * S.L ^ (eMc + 2) * S.L ^ (n + 1) := Nat.mul_le_mul_left _ (hple hm)
    have h3 : (minimalDepth S eMc K.M₁ m : ℝ) ≤ (2 * S.L ^ (eMc + 2) * S.L ^ (n + 1) : ℕ) := by exact_mod_cast (Nat.le_add_right _ _).trans (h1.trans h2)
    rw [ht]
    push_cast at h3
    exact h3
  have hscale : ∀ x : Site S.size, D'.toDomSeq.sc x ≤ n + 1 := fun x => by
    by_contra h
    have h1 := (Finset.mem_sdiff.1 (D'.mem_sdiff_sc x)).1
    rw [hD'2 _ (by omega)] at h1
    exact Finset.notMem_empty _ h1
  have hcell : ∀ x w : Site S.size, (S.cells _ (D'.toDomSeq.sc_le x)).cubeOf w = (S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x →
      (dinf x w : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := fun x w h => by
    exact_mod_cast (CubeGrid.dinf_le_side_sub_one h.symm).trans ((Nat.sub_le _ _).trans (hple (hscale x)))
  have hxY : ∀ x ∈ S.bondCells hnk b, x ∈ Y := fun x hxb => by
    by_contra h
    have h1 := hx x hxb x h
    rw [dinf_self, Nat.cast_zero] at h1
    have h5 : (d + (t + 4)) * (S.L : ℝ) ^ (n + 1) = d * (S.L : ℝ) ^ (n + 1) + t * (S.L : ℝ) ^ (n + 1) + 4 * (S.L : ℝ) ^ (n + 1) := by ring
    linarith only [h1, h5, hdt, htp, hpw]
  have h5 : (d + (t + 4)) * (S.L : ℝ) ^ (n + 1) = d * (S.L : ℝ) ^ (n + 1) + t * (S.L : ℝ) ^ (n + 1) + 4 * (S.L : ℝ) ^ (n + 1) := by ring
  -- the blocks of the bond lie in `Ω'_n`
  have hxΩ : ∀ x ∈ S.bondCells hnk b, x ∈ D'.Ω n := fun x hxb => by
    rw [hD', boundarySeq_Ω, minimalΩ_of_le n.le_succ]
    refine Finset.mem_inter.2 ⟨hYΩ (hxY x hxb), mem_minimalDomain_of_distGE (Nat.add_le_add he' hnk) (distGE_singleton_right_iff.2 fun z hz => ?_)⟩
    have h2 := hx x hxb z (Finset.mem_compl.1 hz)
    have h3 := hdepth n n.le_succ
    rw [dinf_comm]
    have h4 : (minimalDepth S eMc K.M₁ n : ℝ) < dinf x z := by linarith only [h2, h3, h5, hdt, hpw]
    exact Nat.le_sub_one_of_lt (Nat.cast_lt.1 h4)
  have hl := S.centre_mem_bondCells_left hnk b
  have hr₀ := S.centre_mem_bondCells_right hnk b
  refine ⟨?_, fun hbΩ => ?_⟩
  swap
  · exact (hcU'.1.2 n hnk b (D'.mem_layerBonds.2 ⟨Or.inl (hxΩ _ hl), fun h => hbΩ (Scales.mem_bondsMeeting.2 (Or.inl (hsub₂ _ h))),
      fun h => hbΩ (Scales.mem_bondsMeeting.2 (Or.inr (hsub₂ _ h)))⟩) (hxY _ hl) (hxY _ hr₀)).trans (hV'n b hbΩ)
  have key := Hcmp rfl ((Nat.mul_le_mul_left 10 (hple hKe)).trans_lt hTen) D D' (by omega) (by omega)
    (((Nat.lt_pow_self (by omega : 1 < S.L)).le.trans (hple (by omega : R₂ ≤ eMc - m₁))).trans (Nat.le_mul_of_pos_left _ (by omega))) hRM2 hsub
    (W.supportCollar hR2) Wm hYW hcU (regularFields_mono (hBεκ.trans hκa₀) hrU) haxU hcU' (regularFields_mono (hε3.trans hκa₀) hrU') haxU'
    hABε (hβε.trans hκβ) hdev (hD'2 (n + 1 + 1) le_rfl) hnk b (fun x hxb => ?_) (fun x hxb w hw => ?_) d hd (fun _ x hxb i hi b' hb' h1 h2 hne w hw => ?_)
  · rw [← hF] at key
    refine key.trans (le_of_eq ?_)
    rw [neg_mul]
    ring
  · have h1 := hxΩ x hxb
    by_contra h
    exact (Finset.mem_sdiff.1 (D'.mem_sdiff_sc x)).2 (D'.Ω_anti (by omega) h1)
  · by_contra h
    have h1 := hx x hxb w h
    have h2 := hcell x w (CubeGrid.mem_sites.1 hw)
    linarith only [h1, h2, h5, hdt, htp, hpw]
  · -- the data differ from the averages near the complement of `Y` only
    rcases hcase i hi b' hb' with hin | rfl
    swap
    · exact absurd (by rw [← hF]; exact (hV's b' hb').symm) hne
    obtain ⟨-, h3, h4⟩ := D'.mem_layerBonds.1 hb'
    have hnm : (S.cells i hi).centre b'.2 ∉ minimalDomain S eMc K.M₁ Y (i + 1) := fun hm => by
      rw [hD', boundarySeq_Ω, minimalΩ_of_le (Nat.succ_le_succ hin)] at h3
      have h6 : (S.cells i hi).centre b'.2 ∉ D₂.Ω (i + 1) := fun h => h3 (Finset.mem_inter.2 ⟨h, hm⟩)
      rcases hin.lt_or_eq with hlt | rfl
      · exact h6 (D₂.Ω_anti hlt (hYΩ h1))
      · refine hne ?_
        rw [← hF]
        refine (hV'n b' fun h => ?_).symm
        have h7 := hside _ _ (D'.mem_layerBonds.1 hb').2.1 h4 (hdinf hi b' i.le_succ)
        exact (Scales.mem_bondsMeeting.1 h).elim h6 fun h => h6 (h7.2 h)
    obtain ⟨z, hz, hzd⟩ := exists_dinf_le_of_not_distGE fun h => hnm (mem_minimalDomain_of_distGE (by omega) h)
    have h6 := hx x hxb z (Finset.mem_compl.1 hz)
    have h7 := hcell x w hw
    have h8 := htri x w z
    have h9 := htri w ((S.cells i hi).centre b'.2) z
    have h10 : (dinf ((S.cells i hi).centre b'.2) z : ℝ) ≤ t * (S.L : ℝ) ^ (n + 1) := by
      rw [dinf_comm]
      exact (by exact_mod_cast hzd : (dinf z ((S.cells i hi).centre b'.2) : ℝ) ≤ minimalDepth S eMc K.M₁ (i + 1)).trans (hdepth _ (Nat.succ_le_succ hin))
    have h11 : (d + 2) * (S.L : ℝ) ^ (n + 1) = d * (S.L : ℝ) ^ (n + 1) + 2 * (S.L : ℝ) ^ (n + 1) := by ring
    linarith only [h5, h6, h7, h8, h9, h10, h11, hpw]

/-- **The localised minimiser near the minimiser** (Core, `lem:localised-background`, for a general sequence of domains): for the numbers
`K` of `thm:minimiser` with `M₁`, `R₂` large, a block size `M_c = L^{eMc}` large for `K`, and data `V` regular with a small constant `ε` on
a support `W` of a sequence `D`, let `F` be the minimiser for `V` in the axial gauge.  Let `Y ⊆ Ω_n \ Ω_{n+2}` be a union of cubes
of the side `L M_c` in `W` such that two sites outside `Ω_{n+1} ∩ Ω_{n+1}(Y)` within `L^{n+1}` lie on the same side of `Ω_{n+1}`.  Then
* `F` is in the axial gauge and has the data `V`;
* the average of the order `n` of the localised minimiser at a bond at the distance `(d + 2 L^{eMc+2} + 5) L^{n+1}` from `Yᶜ` differs from
  that of `F` by at most `C ε e^{-δd}`;
* the two averages are equal at such a bond (`d = 0`) with no end in `Ω_{n+1}`, which is a bond of the layer `n` of both sequences. -/
theorem exists_localisedField_close [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {n : ℕ} (hn : n + 1 ≤ S.k) {Y : Finset (Site S.size)}, Disjoint Y (D.Ω (n + 2)) →
      (∀ hg : eMc + 1 ≤ S.mT + S.k, (S.grid (eMc + 1) hg).IsUnion Y) → Y ⊆ D.Ω n → Y ⊆ W.sites →
      (∀ x x', x ∉ (D.boundarySeq P Y n hn).Ω (n + 1) → x' ∉ (D.boundarySeq P Y n hn).Ω (n + 1) → dinf x x' ≤ S.L ^ (n + 1) →
        (x ∈ D.Ω (n + 1) ↔ x' ∈ D.Ω (n + 1))) →
    ∀ {V : Data G S} {ε : ℝ}, 0 ≤ ε → ε ≤ c → IsRegularData P.hr D W.sites V ε →
    ∀ F : GField G S.size, F = (axialMinimiser P.hr D W.sites P.hG P.𝔱 P.a₀v P.a₁v V).extend V.background →
      D.IsAxialGauge P.𝔱 P.hr F ∧ axialMinimiser P.hr D W.sites P.hG P.𝔱 P.a₀v P.a₁v V ∈ fieldsWithData P.hr D W.sites V ∧
      (2 * S.L ≤ 27 * S.L ^ P.eMc ∧ (D.boundarySeq P Y n hn).ContainsLayerBlocks Y ∧ (D.boundarySeq P Y n hn).ContainsΩOneBonds Y ∧
        MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v K.B₃ ∧ IsRegularData P.hr (D.boundarySeq P Y n hn) Y
          (D.boundaryData P n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)) P.a₁v) ∧
      ∀ (b : Fin 4 × Site (S.cellNum n)) (d : ℝ), 0 ≤ d →
        (∀ z ∉ Y, (d + (2 * (S.L : ℝ) ^ (eMc + 2) + 5)) * (S.L : ℝ) ^ (n + 1) ≤ dinf ((S.cells n (Nat.le_of_succ_le hn)).centre b.2) z) →
        ‖(((D.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b.1 b.2 *
          (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-δ * d) * ε) ∧
        (b ∉ S.bondsMeeting n (Nat.le_of_succ_le hn) (D.Ω (n + 1)) →
          D.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b.1 b.2 =
            fieldAverage S P.hr n (Nat.le_of_succ_le hn) F b.1 b.2) := by
  obtain ⟨e₀, R₀, H⟩ := exists_localisedField_close_of_subset (N := N) hr hG L
  refine ⟨e₀, R₀, fun K hK h1 h2 => ?_⟩
  obtain ⟨eMc₀, H⟩ := H K hK h1 h2
  refine ⟨eMc₀, fun eMc h => ?_⟩
  obtain ⟨c, C, δ, hc, hC, hδ, H⟩ := H eMc h
  exact ⟨c, C, δ, hc, hC, hδ, fun {S} hS {e he R} _ D => H (S := S) hS D D fun _ => Finset.Subset.rfl⟩

end MinimiserConstants

end WilsonLoop

end CoreLean
