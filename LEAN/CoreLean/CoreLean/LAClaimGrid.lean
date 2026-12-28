module

public import CoreLean.LAStepBundle
public import CoreLean.LAClaimAux
public import CoreLean.LAStepGridPair

@[expose] public section

/-! # The clause of the grid maps

BALABAN_CORE.tex, `prop:localised-action`(ii), the transport under a grid map, for the potentials `StepPot.Vp` of two settings
with the numbers chosen in the order of the core.
* `gridClause`, `grid_claim`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

variable (ρ : RefNumbers) (βd : ℝ) (mB RB : ℕ)

/-- **The transport under a grid map**, for potentials which depend on `A` in `Y` only. -/
def gridClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun K _ _ εf E₀ ν κ mm cloc k n mM 𝒢 a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁ D =>
    ∀ (𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
      (D' : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB K 𝒢' a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁)
      (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → 𝒢'.Q.Br = 𝒢.Q.Br →
    ∀ {Y Z : Set 𝒢.Tr} {Y' Z' : Set 𝒢'.Tr}, 𝒢.ZCond Z → 𝒢'.ZCond Z' → 𝒢.YIn Y Z → 𝒢'.YIn Y' Z' →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)), MapsOnto 𝒢 𝒢' τ Z Z' → MapsOnto 𝒢 𝒢' τ Y Y' →
      TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y →
    ∀ {q : PairOn (N := N) 𝒢.S Z} {q'' : PairOn (N := N) 𝒢'.S Z'}, τ.σ = 1 ∨ 𝒢.PairReal q → PairCorr 𝒢 𝒢' τ q q'' →
    ∀ {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Mat} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
      {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)},
      𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q U A' K ψ p → PairArgs 𝒢.OD 𝒞.T Y q U →
      (∀ U'', RealCorr 𝒢 𝒢' τ U U'' → PairArgs 𝒢'.OD 𝒞'.T Y' q'' U'') →
      (∀ A A₁ : 𝒢.Fld, 𝒢.IsField 𝒞.g εf A → 𝒢.IsField 𝒞.g εf A₁ → 𝒢.AgreeOn Y A A₁ →
        (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q)).V A = (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q)).V A₁) →
      (∀ U₁ A₁' K₁ ψ₁ p₁, 𝒢'.StepRep 𝒢'.Q.Br 𝒢'.Q.one_le_Br Z' αp₀ αp₁ q'' U₁ A₁' K₁ ψ₁ p₁ → PairArgs 𝒢'.OD 𝒞'.T Y' q'' U₁ →
        ∀ A A₁ : 𝒢'.Fld, 𝒢'.IsField 𝒞'.g εf A → 𝒢'.IsField 𝒞'.g εf A₁ → 𝒢'.AgreeOn Y' A A₁ →
        (D'.Vp 𝒞' hE₀ Y' (restrictPairTo 𝒢'.S Z' Y' q'')).V A =
          (D'.Vp 𝒞' hE₀ Y' (restrictPairTo 𝒢'.S Z' Y' q'')).V A₁) →
    ∀ {A : 𝒢.Fld} {A'' : 𝒢'.Fld}, 𝒢.IsField 𝒞.g εf A → 𝒢'.IsField 𝒞'.g εf A'' → FieldCorr 𝒢 𝒢' τ Y A A'' →
      (D'.Vp 𝒞' hE₀ Y' (restrictPairTo 𝒢'.S Z' Y' q'')).V A'' = (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q)).V A

omit [NeZero N] in
/-- A union of cubes which is not empty contains a fine site. -/
theorem fineSet_nonempty {S : SeqDom} {n : ℕ} {Y : Set (Tor (ellT S.L S.mT))} (hY : IsLocDomain S n Y)
    (hn : Y.Nonempty) : (fineSet S Y).Nonempty := by
  obtain ⟨C, hC, rfl, -⟩ := hY
  obtain ⟨z, hz⟩ := hn
  obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hz
  refine ⟨crd S 0 c, ?_⟩
  have e : S.ef (crd S 0 c) = c := GridMaps.latPt_spec S (m := S.mM) (n := n) (hC hc)
  show S.ef (crd S 0 c) ∈ cubesOf S (gridSide S (S.L ^ S.mM) n) C
  rw [e]
  exact mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall_self (half_pos (gridSide_pos S S.mM n)).le⟩

variable {ρ βd}

theorem grid_claim (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hβ0 : 0 < βd) (hβ1 : βd < 1)
    (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (gridClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨a₀, εg, ha₀, hεg, HH⟩ := pair_grid G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hh hPG βd hβ0 hβ1
  refine ⟨a₀, 1, 1, 0, 30, ha₀, one_pos, one_pos, fun RW hRW => ?_⟩
  obtain ⟨mlow, mwY, cu, cdp', c₁₅, Cη, Kf, cmf, Cbc, Cb, Cb', hcu, hcdp', hc₁₅, -, hKf, hcmf, -, -, -, HH⟩ := HH RW hRW
  refine ⟨cu, mlow, hcu, fun F hFW hFβ hFe hFm hFX hFne _ => ⟨max mwY 4, fun mw hmw c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩
  obtain ⟨c₁₁', hc₁₁', HH⟩ := HH F C₁₇ hFW hFβ hFe hFm hFX hFne h17
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  refine ⟨0, crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0, c₁₁', cdp', 1, 1, 0,
    crl₀_pos (zero_le_one.trans hKf) hcmf hG hrM R₀ h12 h19 hθ one_pos le_rfl, hc₁₁', hcdp', one_pos, one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham _ hcrl0 hcrl hc₁₁ hcdp _ _ κ hκ mm hmm _
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨η, hη, hη1, -, hη2⟩ := exists_eta Cη 0 (mul_pos hc₁₅ hmm)
  refine ⟨0, fun q _ C₁₀ _ mM _ _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨ρ₁, hρ₁, HF⟩ := exists_stepField_finset G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc h12 hη (mul_pos hcrl0 hexp) {Cb, Cb'}
  refine ⟨min (ρ₁ / 3) (εg / 3), by positivity, ?_⟩
  intro εf hεf hεfl0 E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D 𝒢' D' 𝒞 𝒞' hE₀' hg hβ hBr Y Z Y' Z' hZ hZ' hY hY' τ hτZ hτY hT
    q₁ q'' hσ hq U A' Kq ψ p hr hargs hargs' hloc hloc' A A'' hA hA'' hAA
  have hεfl := hεfl0.trans (min_le_left _ _)
  have hεf3 := hεfl0.trans (min_le_right _ _)
  by_cases hYn : Y.Nonempty
  · have hYn' : Y'.Nonempty := by
      obtain ⟨x, hx⟩ := fineSet_nonempty hY.1 hYn
      have h : τ.map x ∈ fineSet 𝒢'.S Y' := hτY ▸ mem_image_of_mem _ hx
      exact ⟨_, h⟩
    simp only [D.Vp_eq 𝒞 hE₀' hYn] at hloc ⊢
    simp only [D'.Vp_eq 𝒞' hE₀' hYn'] at hloc' ⊢
    exact HH D.step D'.step hcQ hcrl ham ham0 hcdp hc₁₁ ((le_max_left _ _).trans hmw) ((le_max_right _ _).trans hmw) 𝒞 𝒞' hE₀'
      hg hβ hBr η hη hη2 hη1 εf
      (fun x h0 hx => ⟨HF x h0 (by linarith only [hx, hεfl]) Cb (by simp), HF x h0 (by linarith only [hx, hεfl]) Cb' (by simp)⟩)
      D.hmc D.hRS D.hmn D'.hmc D'.hRS D'.hmn hZ hZ' hY hY' τ hτZ hτY hT
      (hσ.imp_right fun h => ⟨h, by linarith only [hεf3]⟩) hq hr hargs hargs' hloc hloc' hA hA'' hAA
  · have hYn' : ¬ Y'.Nonempty := fun h => by
      obtain ⟨x, hx⟩ := fineSet_nonempty hY'.1 h
      rw [← hτY] at hx
      obtain ⟨y, hy, -⟩ := hx
      exact hYn ⟨_, hy⟩
    exact (congrArg (fun W : Potential 𝒢' => W.V A'') (D'.Vp_empty 𝒞' hE₀' hYn' _)).trans
      (congrArg (fun W : Potential 𝒢 => W.V A) (D.Vp_empty 𝒞 hE₀' hYn _)).symm

end RetainedUnit
end CoreLean

end
