module

public import CoreLean.RetainedPlaquetteFieldsLandau

@[expose] public section

/-! The full-depth Landau correction at the supported critical reference. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal WalkBridge
  SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

private theorem residual_reference_congr (S T : SeqDom) (e : T = S)
    (eTor : Torus[T] = Torus[S]) (eFine : SequenceAverages.N0 T = SequenceAverages.N0 S)
    (hG : G.LieInput) (Ω : Set (Torus[S])) (V : Cfg[S]) (B_R C_H : ℝ)
    (hFine : WideDom S (S.ef ⁻¹' Ω)) (hInv : RetainedPropagatorInvertible hG Ω V)
    (hOps : GaugeStepOperatorProperties S hG Ω V B_R C_H) :
    let Ω' : Set (Torus[T]) := eTor.symm ▸ Ω
    let V' : Cfg[T] := eFine.symm ▸ V
    WideDom T (T.ef ⁻¹' Ω') ∧ RetainedPropagatorInvertible hG Ω' V' ∧
      GaugeStepOperatorProperties T hG Ω' V' B_R C_H := by
  subst T
  exact ⟨hFine,hInv,hOps⟩

/-- At positive depth the physical Landau reference operators provide
the correction and its quadratic residual on the continued support. -/
theorem retained_critical_supported_residual_uniform (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (mW : ℕ) (r aW cRef c_ap C_ap : ℝ),
    2 ≤ mW ∧ 0 < r ∧ 0 < aW ∧ 0 < cRef ∧ 0 < c_ap ∧ 0 ≤ C_ap ∧
    ∀ (S : SeqDom), S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
      S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM[S] → 32 * Real.log S.L / r ≤ RM[S] →
    ∀ (m R₁ : ℕ) (Ω : Set (Torus[S])) (Z : Set (Fine[S])),
      S.IsWide Ω → RetainedBaseNeighbourhood S m R₁ Ω Z →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR Ω) →
    ∀ (U : Cfg[S]) (α αWide : ℝ),
      0 ≤ α → (S.L : ℝ)^2 * α ≤ cRef → 0 ≤ αWide →
      (S.L : ℝ)^S.mM * αWide ≤ aW →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    let V := retainedBaseGaugeExtension (S := S) Z U
    S.toDomSeq.RegWide G S.mM V αWide (dirichletRegularSites S Ω) →
    0 < S.k → RetainedLandauCorrectionWithResidualAt S hG Ω V S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) V) (RetainedGauge.Admissible (S.truncate S.k) .mean V) := by
  obtain ⟨mW,r,aW,B,B_R,C_H,hmW,hr,haW,_,hBR,hCH,hLinear⟩ :=
    retained_landau_reference_steps R G hG hGc hconn
  let h := hS R
  have hh : 1 ≤ h := by
    have := R.three_le_L
    dsimp only [h,hS]
    omega
  let C_ap := 2 * ((2 * h + 1 : ℕ) : ℝ) + 16 * ((2 * h + 1 : ℕ) : ℝ)^4 * B_R
  obtain ⟨δW,hδW,hTransport⟩ := retained_plaquette_reference_transports G hGc h hh
  obtain ⟨δC,c_ap,hδC,hc_ap,hCorrect⟩ :=
    retained_plaquette_landau_correction_with_residual_continued G hG hGc hconn h hh hBR hCH
      (le_refl C_ap)
  refine ⟨mW,r,aW,min δW δC,c_ap,C_ap,hmW,hr,haW,lt_min hδW hδC,hc_ap,by dsimp [C_ap]; positivity,?_⟩
  intro S hSL hM hR hTor hSum hLog m R₁ Ω Z hΩ hZ hGrid U α αWide hα hαRef hαWide hWideCut
    hU hB V hReg hk
  have hSS : hS S = h := by simp only [hS,hSL,h]
  have hN := hn_of_mM S (hmW.trans hM)
  have hFine := retainedFluctuation_wideDom_of_isWide hΩ
  have hV := retained_plaquette_extension_gauge S Z U hU
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM[S] := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM from
      (show 2 * S.L ≤ 21 * S.L by omega).trans (hR.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))))
  have hRM₈ : 8 * (S.L : ℝ)^2 ≤ RM[S] := by
    have h : 8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
      Nat.mul_le_mul (by have := S.three_le_L; omega) (Nat.pow_le_pow_right S.Lpos (hmW.trans hM))
    exact_mod_cast h
  have hLocal := retained_plaquette_admissibility_region (S := S) hG Ω Z hZ hFine hRM₂ U α hB
  have hWT := hTransport S hSS hRM₂ hN V α hα (hαRef.trans (min_le_left _ _)) hV _ hLocal
  obtain ⟨hInv,_,hOps⟩ := hLinear S hSL hM hR hTor hSum hLog Ω hFine hGrid V αWide hαWide hV hReg hWideCut
  obtain ⟨hFineT,hInvT,hOpsT⟩ := residual_reference_congr S (S.truncate S.k) (SeqDom.truncate_full S)
    rfl rfl hG Ω V B_R C_H hFine hInv (hOps (fun y hy x _ => hWT y hy x))
  exact hCorrect S hSS S.k hk le_rfl hN hRM₈ m R₁ Ω Z hZ U α
    hFineT hα (hαRef.trans (min_le_right _ _)) hU hB hInvT.1 hInvT.2.1 hOpsT

end

end CoreLean.RetainedVariational
