import CoreLean.PairDirichletWideLayerInverse
import CoreLean.WideDomain

/-! Uniform layer inversion on the manuscript's global wide-class regime. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  MultiscaleAverages WalkBridge BlockFormDirichlet BlockHolonomies SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

omit [NeZero N] in
/-- A continuously wide domain gives the fine width and the layer margin. -/
theorem retained_landau_wide_domain_conditions
    (ΩD : Set (Tor (ellT S.L S.mT))) (hWide : S.IsWide ΩD) :
    WideDom S (S.ef ⁻¹' ΩD) ∧
      (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) := by
  rcases hWide with rfl | hWide
  · exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  constructor
  · intro x y hy hxy
    apply hWide (S.ef x)
    refine ⟨S.ef y, hy, ?_⟩
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S), sp, pow_one]
    have hxy' : (Blocks.dinf x y : ℝ) ≤ 5 * (S.L : ℝ) := by exact_mod_cast hxy
    exact (mul_le_mul_of_nonneg_right hxy' (eta_pos (k := S.k) S.Lpos).le).trans_eq (by ring)
  · intro z hz x hx
    exact hWide x ⟨z, hz, hx.trans (by linarith [Lattices.sp_pos (k := S.k) S.Lpos 1])⟩

omit [NeZero N] in
/-- Global wide-class regularity restricts to the sites of a retained chart. -/
theorem retained_landau_regWide_restrict {G : GaugeGroup N}
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (α : ℝ)
    (h : S.toDomSeq.RegWide G S.mM U α Set.univ) :
    S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S ΩD) := by
  intro j hj c s hCube _
  exact h j hj c s hCube (fun _ _ => trivial)

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Use global wide plaquettes only for the reference layer. The moved fields use the retained chart.
/-- The same reference layer estimate applies to every Green operator
whose weighted difference from the uncorrected Green is sufficiently small. -/
theorem retained_landau_layer_inverse_of_global_wide_pair (S₀ : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {r c_f : ℝ} (hr : 0 < r) (hc_f : 0 < c_f) :
    ∃ mW : ℕ, ∃ a ρ θ ϱ C η : ℝ,
      0 < a ∧ 0 < ρ ∧ ρ ≤ r / 16 ∧ 0 < θ ∧ θ ≤ ρ / 2 ∧ 0 < C ∧ 0 < η ∧
      max (4 * (S₀.L : ℝ)^2) (12 * θ⁻¹ * Real.log S₀.L) ≤ ϱ ∧
      ∀ S : SeqDom, S.L = S₀.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        S.IsWide ΩD →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ (X : Forms[S]) (α : ℝ), 0 ≤ α →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α → (S.L : ℝ)^S.mM * α₀ + α ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      let Green := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      S.toContSeq.r1 1 (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      ∀ F : Module.End ℂ Forms[S],
        (∀ (base : Bp S) (A : Forms[S]) (M : ℝ), 0 ≤ M →
          (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          dirichletWeightedFieldNorm V ρ base (F A - Green A) ≤ η * M) →
        let Y := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
          (retainedLayerGreenKernel hG V F (ΩD := ΩD))
        IsUnit Y ∧ ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
          ‖(Ring.inverse Y (single p Z)).ofLp b‖ ≤
            C * Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  classical
  obtain ⟨mW, a₀, a₁, c_b, ρ, θ, ϱ, C, η, ha₀, _, ha₁, hcb, _, hρ, hρr, hθ, hθρ, hC, hη, hϱ, hLayer⟩ :=
    retainedLayerGreenInverse_of_small_wide_pair S₀ G hGc hG hconn
      (Cn := 1) (a_sf := 1) (B_base := 0) le_rfl zero_lt_one hr hc_f
  have hL : (0 : ℝ) < S₀.L := by exact_mod_cast S₀.Lpos
  let a := min (a₀ / 2) (min a₁ (min (1 / (320 * (S₀.L : ℝ))) (c_b / (30 * (S₀.L : ℝ)^3))))
  have ha : 0 < a := lt_min (by positivity) (lt_min ha₁ (lt_min (by positivity) (by positivity)))
  refine ⟨mW, a, ρ, θ, ϱ, C, η, ha, hρ, hρr, hθ, hθρ, hC, hη, hϱ, ?_⟩
  intro S hSL hm hR hTor hRM hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α hα hXc hX hSmall V Green
  have haRef := (le_add_of_nonneg_right hα).trans (hSmall.trans (min_le_left _ _))
  have haRel := (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ)^S.mM * α₀)).trans
    (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haP := (le_add_of_nonneg_right hα).trans
    (hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hcb' := (le_add_of_nonneg_right hα).trans
    (hSmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ)^S.mM * α₀ ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < 320 * (S₀.L : ℝ) by positivity)).mp haP
    have he : 320 * (S₀.L : ℝ) * (S.L : ℝ)^S.mM * α₀ ≤ 1 := by nlinarith only [hh]
    simpa only [hSL] using he
  let εp := 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  have hεp : 0 ≤ εp := by dsimp only [εp]; positivity
  have hεp' : εp ≤ c_b := by
    have hh := (le_div_iff₀ (show 0 < 30 * (S₀.L : ℝ)^3 by positivity)).mp hcb'
    dsimp only [εp]
    rw [hSL] at hh ⊢
    nlinarith only [hh]
  have hRM' : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L^S.mM) hR
  have hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2) := by
    intro j _ i k x hx
    have hh := S.toDomSeq.wide_plaquettes_torus hRM' hα₀ h320 hReg i k hx
    have hSpacing : a0 S / sp S.L S.k j = ((S.L : ℝ)^j)⁻¹ := by
      change eta S.L S.k / ((S.L : ℝ)^j * eta S.L S.k) = _
      field_simp [(eta_pos (k := S.k) S.Lpos).ne']
    rw [hSpacing, inv_pow, ← div_eq_mul_inv]
    exact hh
  obtain ⟨hWideFine, hMargin⟩ := retained_landau_wide_domain_conditions ΩD hWide
  exact hLayer S hSL hm hR hTor hRM hn ΩD hGrid hWideFine hMargin U α₀ hα₀ haRef hU hReg
    εp hεp hεp' hP X hXc α hα hX haRel

end

end CoreLean.WalkLocal
