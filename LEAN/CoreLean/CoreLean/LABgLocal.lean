module

public import CoreLean.LABgPot
public import CoreLean.LAVconsLocalA
public import CoreLean.LABgDefs
public import CoreLean.LABgNumbers

@[expose] public section

/-! # The background potential: the quadratic form, its symmetry, and the locality in `A`

BALABAN_CORE.tex, `prop:localised-action`(iii), first line, and the dependence of `𝐕(Y; A)` on `A` on the bonds of `Y`
only, for the potential `bgPot` of the objects of a step: `lem:remainder-local` for `𝐕_g` and `𝐕_J`, and `VconsQ_congr_A`
for the constituents. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC

/-- **The decomposition, the symmetry of the form, and the locality in `A`** (see the module documentation). -/
theorem bg_local (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) {rM : ℝ} (hrM : 0 < rM) :
    ∃ cu : ℝ, 0 < cu ∧ ∀ F : WalkNums, F.ccube ≤ cu → F.ccube ≤ 1 / 256 → ∀ c₁₂ C₁₉ : ℝ, 0 < c₁₂ → 0 ≤ C₁₉ →
    ∃ crl : ℝ, 0 < crl ∧ ∀ κ₁ : ℝ, 2 ≤ κ₁ → ∀ γ εf : ℝ, γ ≤ crl * Real.exp (-(128 * κ₁)) →
      εf ≤ crl * Real.exp (-(128 * κ₁)) →
    ∀ (ν : SettingNumbers) (κ mm aV0 aV1 B₃ εBF cloc : ℝ) (k n mM : ℕ)
      (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (hj : n < 𝒢.S.k) (mw : ℕ)
      (hmw' : mw ≤ (oldSeq 𝒢.S n).mM) (hC : RetainedBaseCells (oldSeq 𝒢.S n) mw) (B a₃ a₅ αb C₁₇ : ℝ)
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (κ₁ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇) (m₁ R₁ : ℕ) (CS δ₀ : ℝ),
      StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀ →
    ∀ (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ), 0 < g → ∀ (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ)
      (A : 𝒢.Fld), g * ‖A‖ < εf → ∀ Y : Set 𝒢.Tr, IsLocDomain 𝒢.S n Y →
      (bgPot O hmn g E β Y).V A = (bgPot O hmn g E β Y).quad A + (bgPot O hmn g E β Y).V'' A ∧
      (∀ b b' X X', (bgPot O hmn g E β Y).Qf A b b' X X' = (bgPot O hmn g E β Y).Qf A b' b X' X) ∧
      ∀ A' : 𝒢.Fld, g * ‖A'‖ < εf → O.RowsLe g A → O.RowsLe g A' → O.TermsGood 𝒢.OD hmn g E β κ₁ A →
        O.TermsGood 𝒢.OD hmn g E β κ₁ A' → 𝒢.AgreeOn Y A A' → (bgPot O hmn g E β Y).Each fun f => f A = f A' := by
  have hh28 : 28 ≤ 2 * hS R₀ + 1 := by change 28 ≤ 2 * ((R₀.L - 1) / 2) + 1; obtain ⟨r, hr⟩ := R₀.L_odd; omega
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, hc₀r, hcm, -, -, -, -, -, hK1, HR⟩ :=
    remainder_local G hG hGc hconn hN (hS R₀) hh28 rM hrM
  refine ⟨c₀r, hc₀r, fun F hFc hF256 c₁₂ C₁₉ hc₁₂ hC₁₉ => ?_⟩
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  refine ⟨crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0,
    crl₀_pos (zero_le_one.trans hK1) hcm hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl, ?_⟩
  intro κ₁ hκ₁ γ εf hγ hεf ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 hj mw hmw' hC B a₃ a₅ αb C₁₇ ΩD hWD O m₁ R₁ CS δ₀ hsz hmn g hg E β A
    hA Y hY
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [𝒢.L_eq]
  have hL28 : 28 ≤ 𝒢.S.L := 𝒢.L_eq ▸ h28
  have hr : rStarRL Krl cm hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 κ₁ =
      crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 * Real.exp (-(128 * κ₁)) := by
    unfold rStarRL; rw [crlRL_eq Krl cm hG rM 𝒢.L_eq]
  have hsep : 27 ≤ 𝒢.S.R := 𝒢.step.sep
  have hκp0 : 0 < κ₁ + 1 / 2 := by linarith only [hκ₁]
  obtain ⟨-, -, hquad, hloc, -⟩ := HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    (fun q => qXT_zero_sub hFc q) (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf hκp0
    (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκ₁ rfl hc₁₂ one_pos
    (le_refl (0 : ℝ)) (hr ▸ hγ) hmn g hg
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hU : (⋃ c ∈ ((cellsOf 𝒢.S n hmn Y : Finset (Tor (ellT 𝒢.S.L 𝒢.S.mT))) : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))), cell (piSide (S := TT) 𝒢.S.mM n) c) = Y :=
    cubesOf_cellsOf hmn hY.isCubeUnion
  have hadm := O.bg.adm.mono (Set.subset_univ (YSet 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)))
  have hgn : ‖(g : ℂ)‖ = g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  have hsm : ∀ X : 𝒢.Fld, g * ‖X‖ < εf → ‖(g : ℂ) • X‖ <
      rStarRL Krl cm hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 κ₁ := fun X hX => by
    rw [norm_smul, hgn, hr]; exact hX.trans_le hεf
  have hball : ∀ X : 𝒢.Fld, g * ‖X‖ < εf → X ∈ Metric.ball (0 : 𝒢.Fld)
      (rStarRL Krl cm hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 κ₁ / ‖(g : ℂ)‖) := fun X hX => by
    rw [Metric.mem_ball, dist_zero_right, hgn, lt_div_iff₀ hg, hr, mul_comm]; exact hX.trans_le hεf
  obtain ⟨hq1, hq2, -⟩ := hquad 𝒢.D.U (bgV hG (TT) 𝒢.D.U) O.bg.lie O.bg.skew O.σ.cset O.σ.bset hcO hbO
    (cellsOf 𝒢.S n hmn Y) hadm
  have hquadE : ∀ X : 𝒢.Fld, g * ‖X‖ < εf →
      (bgPot O hmn g E β Y).V X = (bgPot O hmn g E β Y).quad X + (bgPot O hmn g E β Y).V'' X := fun X hX => by
    have e : O.Vg hmn g (cellsOf 𝒢.S n hmn Y) X = (bgPot O hmn g E β Y).quad X := by
      rw [bgPot_quad]; exact hq1 X (hball X hX)
    exact congrArg (fun z : ℂ => z + (bgPot O hmn g E β Y).V'' X) e
  have hsy : ∀ μ ν X Z, O.VgF hmn g (cellsOf 𝒢.S n hmn Y) A μ ν X Z = O.VgF hmn g (cellsOf 𝒢.S n hmn Y) A ν μ Z X :=
    hq2 A (hball A hA)
  refine ⟨hquadE A hA, fun b b' X X' => bondForm_symm hsy b b' X X', ?_⟩
  intro A' hA' hR hR' hT hT' hAA
  have hAg : ∀ μ z, levelPoint 𝒢.S n z ∈ (⋃ c ∈ ((cellsOf 𝒢.S n hmn Y : Finset (Tor (ellT 𝒢.S.L 𝒢.S.mT))) : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))),
      cell (piSide (S := TT) 𝒢.S.mM n) c) → levelPoint 𝒢.S n (z + unit _ μ) ∈
      (⋃ c ∈ ((cellsOf 𝒢.S n hmn Y : Finset (Tor (ellT 𝒢.S.L 𝒢.S.mT))) : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))), cell (piSide (S := TT) 𝒢.S.mM n) c) →
      A μ z = A' μ z := fun μ z h1 h2 => hAA μ z (hU ▸ h1) (hU ▸ h2)
  obtain ⟨e1, e2⟩ := hloc 𝒢.D.U 𝒢.D.U (bgV hG (TT) 𝒢.D.U) (bgV hG (TT) 𝒢.D.U) O.bg.lie O.bg.lie O.bg.skew O.bg.skew
    O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) hadm hadm
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ A A' (hsm A hA) (hsm A' hA') hAg
  have e3 : O.Vc 𝒢.OD hmn g E β (cellsOf 𝒢.S n hmn Y) A = O.Vc 𝒢.OD hmn g E β (cellsOf 𝒢.S n hmn Y) A' :=
    VconsQ_congr_A 𝒢.S n mw hmw' hC O.hD hG hj hsz.lev hsz.threeL (by omega) O.pf hmn hκp0 O.σ.cset O.σ.bset hcO rM g
      𝒢.D.U (bgV hG (TT) 𝒢.D.U) O.bg.lie O.bg.skew A A' hR hR' (cellsOf 𝒢.S n hmn Y) hadm hAg _ _ _ _ hT hT'
  have e1' : O.Vg hmn g (cellsOf 𝒢.S n hmn Y) A = O.Vg hmn g (cellsOf 𝒢.S n hmn Y) A' := e1
  have e2' : O.VJ g (cellsOf 𝒢.S n hmn Y) A = O.VJ g (cellsOf 𝒢.S n hmn Y) A' := e2
  have hV'' : (bgPot O hmn g E β Y).V'' A = (bgPot O hmn g E β Y).V'' A' := congrArg₂ (· + ·) e2' e3
  have hV : (bgPot O hmn g E β Y).V A = (bgPot O hmn g E β Y).V A' := congrArg₂ (· + ·) e1' hV''
  refine ⟨hV, ?_, hV''⟩
  have h1 := hquadE A hA
  have h2 := hquadE A' hA'
  rw [hV, hV''] at h1
  exact add_right_cancel (h1.symm.trans h2)

end RetainedUnit
end CoreLean

end
