import CoreLean.BlockFormWideTorusPositivity
import CoreLean.MovedPlaquette
import CoreLean.RetainedLandauOperatorsRealRayGeometry

/-! Scaled plaquette bounds on the moved wide pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages RegularAverages LatticePaths BlockHolonomies
  BlockFormDirichlet SFBounds SmallFieldBlocks SequenceIndex PairConcrete
  BlockFormDirichlet.LayerBump MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
-- Translate the four retained plaquette sites into the normalized covariant bounds.
/-- The scaled plaquette estimate survives the relative displacement on the retained domain. -/
theorem retained_landau_moved_scaled_plaquettes {G : GaugeGroup N}
    (ΩD : Set (Tor (ellT S.L S.mT))) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) {εp α : ℝ} (hεp : 0 ≤ εp) (hα : 0 ≤ α)
    (hSmall₀ : Real.sqrt N * εp ≤ 1 / 512) (hSmall₁ : α ≤ 1 / 512)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hP : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ S.ef ⁻¹' ΩD)
      (εp * (a0 S / sp S.L S.k j)^2)) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    ∀ j ≤ S.k, PlaqBoundHS V (S.toDomSeq.Ω j ∩ S.ef ⁻¹' ΩD)
      ((εp + 10 * α) * (a0 S / sp S.L S.k j)^2) := by
  intro V j hj μ ν x hx
  let a := (S.L : ℝ) ^ j
  let Y := truncD S (S.ef ⁻¹' ΩD) X
  have ha : 1 ≤ a := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hSpacing : a0 S / sp S.L S.k j = 1 / a := by
    change eta S.L S.k / (a * eta S.L S.k) = 1 / a
    field_simp [(eta_pos (k := S.k) S.Lpos).ne', (zero_lt_one.trans_le ha).ne']
  have hY := regCovField_truncD G hU hα hWide hReg
  have hx₀ := S.mem_toDomSeq_Ω.1 hx.1.1
  have hxμ := S.mem_toDomSeq_Ω.1 hx.2.1.1
  have hxν := S.mem_toDomSeq_Ω.1 hx.2.2.1.1
  have hxμν := S.mem_toDomSeq_Ω.1 hx.2.2.2.1
  have hxνμ : S.ef (x + unit _ ν + unit _ μ) ∈ S.Ω j := by
    simpa only [add_right_comm x] using hxμν
  have hb : hs ((plaq U μ ν x : Matˣ) - 1 : Mat) ≤ εp * (1 / a)^2 := by
    have hh := hP j hj μ ν x hx
    rwa [hSpacing] at hh
  have hd₁ : a ^ 2 * ‖MovedPlaquette.Dcov U Y 1 μ ν x‖ ≤ α := by
    simpa only [MovedPlaquette.Dcov, Complex.ofReal_one, inv_one, one_smul] using
      hY.difference j μ ν x trivial trivial hx₀ hxμ hxν hxμν
  have hd₂ : a ^ 2 * ‖MovedPlaquette.Dcov U Y 1 ν μ x‖ ≤ α := by
    simpa only [MovedPlaquette.Dcov, Complex.ofReal_one, inv_one, one_smul] using
      hY.difference j ν μ x trivial trivial hx₀ hxν hxμ hxνμ
  have hV : MovedPlaquette.move U Y 1 = V := by
    funext i z
    simp only [MovedPlaquette.move, Complex.ofReal_one, one_smul]
    rfl
  have h := MovedPlaquette.moved_plaquette G (NeZero.pos N) U hU Y μ ν x
    (η := 1) (a := a) (ρ := α) one_pos ha hεp hα hb
    (hY.value j μ x trivial hx₀ hxμ) (hY.value j ν _ trivial hxμ hxμν)
    (hY.value j μ _ trivial hxν hxνμ) (hY.value j ν x trivial hx₀ hxν)
    hd₁ hd₂ hSmall₀ hSmall₁
  rw [hV] at h
  let P : Mat := plaq U μ ν x
  let W : Mat := plaq V μ ν x
  change hs (W - 1) ≤ (εp + 10 * α) * (a0 S / sp S.L S.k j)^2
  rw [hSpacing]
  calc
    _ = hs ((W - P) + (P - 1)) := by congr 1; abel
    _ ≤ hs (W - P) + hs (P - 1) := hs_add_le _ _
    _ ≤ 10 * α * (1 / a)^2 + εp * (1 / a)^2 := add_le_add (h.1.trans h.2) hb
    _ = _ := by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
-- Use one plaquette threshold for the transports and the two derivatives of the average.
/-- The real geometry needed by the Landau precisions at the actual moved gauge field. -/
theorem retained_landau_moved_real_geometry (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ),
        0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      LatticeKappa.IsGField G V →
      (∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.carrier) ∧
      (∀ A : Form1 N (SequenceAverages.N0 S),
        (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie) ∧
      (∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) →
        ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0 ∧
        ∀ A A' : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
          C2 S (fun _ => True) logM V A A' c ∈ G.lie) := by
  obtain ⟨εW, hεW, hW⟩ := Wf_mem_G_of_scaled_plaquettes_on ((L - 1) / 2) (by omega) G hGc
  obtain ⟨εQ, hεQ, hQ⟩ := Qseq_mem_lie_of_plaquettes_uniform_on G hGc hG L hL
  obtain ⟨ε₂, hε₂, h₂⟩ := retained_landau_C2_mem_lie_of_plaquettes_on G hGc hG L hL
  let K : ℝ := 30 * (L : ℝ)^3 + 10
  let ε := min (min εQ ε₂) (min (εW / ((L : ℝ)^2 + 1)) ((1 / 512) / (Real.sqrt N + 1)))
  let a := min (1 / (320 * (L : ℝ))) (ε / (K + 1))
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hε : 0 < ε := lt_min (lt_min hεQ hε₂) (lt_min (by positivity) (by positivity))
  refine ⟨a, lt_min (by positivity) (by positivity), ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmall V hV
  let D := S.ef ⁻¹' ΩD
  let η := 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  let κ := η + 10 * α₁
  have hRM := (Nat.mul_le_mul_right (S.L ^ S.mM) hR :
    (21 * S.L) * S.L^S.mM ≤ S.R * S.L^S.mM)
  have hRM' : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hκ₀ : 0 ≤ κ := by dsimp only [κ, η]; positivity
  have hκ : κ ≤ ε := by
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hA : a * (K + 1) ≤ ε := (le_div_iff₀ (show 0 < K + 1 by positivity)).mp (min_le_right _ _)
    have hh := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ K + 1 by positivity)
    have hMul : κ ≤ ((S.L : ℝ)^S.mM * α₀ + α₁) * (K + 1) := by
      dsimp only [κ, η, K]
      rw [hSL]
      let v := (L : ℝ)^S.mM * α₀
      let k := 30 * (L : ℝ)^3
      have hv : 0 ≤ v := by dsimp only [v]; positivity
      have hk : 0 ≤ k := by dsimp only [k]; positivity
      calc
        _ = k * v + 10 * α₁ := by dsimp only [k, v]; ring
        _ ≤ (k + 10 + 1) * v + (k + 10 + 1) * α₁ := by
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hv)
            (mul_le_mul_of_nonneg_right (by linarith) hα₁)
        _ = _ := by dsimp only [k, v]; ring
    exact hMul.trans (hh.trans hA)
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ)^S.mM * α₀ ≤ 1 := by
    have hh : (S.L : ℝ)^S.mM * α₀ ≤ 1 / (320 * (L : ℝ)) := by
      exact (le_add_of_nonneg_right hα₁).trans (hSmall.trans (min_le_left _ _))
    rw [hSL] at hh ⊢
    have hh' := (le_div_iff₀ (show 0 < 320 * (L : ℝ) by positivity)).mp hh
    nlinarith only [hh']
  have hε₀ : 0 ≤ η := by dsimp only [η]; positivity
  have hBound : κ ≤ (1 / 512) / (Real.sqrt N + 1) :=
    hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSmallScaled : κ * (Real.sqrt N + 1) ≤ 1 / 512 :=
    (le_div_iff₀ (show 0 < Real.sqrt N + 1 by positivity)).mp hBound
  have hη : Real.sqrt N * η ≤ 1 / 512 := by
    dsimp only [κ] at hSmallScaled
    nlinarith only [hSmallScaled, hε₀, hα₁, mul_nonneg hα₁ (Real.sqrt_nonneg N)]
  have hα₁' : α₁ ≤ 1 / 512 := by
    dsimp only [κ] at hSmallScaled
    nlinarith only [hSmallScaled, hε₀, hα₁,
      mul_nonneg hα₁ (Real.sqrt_nonneg N), mul_nonneg hε₀ (Real.sqrt_nonneg N)]
  have hP := retained_landau_moved_scaled_plaquettes ΩD hWide U hU X hε₀ hα₁ hη hα₁' hX
    (wide_scaled_plaquettes hWide hRM' hα₀ h320 hReg)
  have h₁ : κ * (S.L : ℝ)^2 ≤ εW := by
    have h := (le_div_iff₀ (show 0 < (L : ℝ)^2 + 1 by positivity)).mp
      (hκ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hSL]
    nlinarith only [h, hκ₀]
  refine ⟨hW S (by simp [hS, hSL]) hRM₂ hn V hV κ hκ₀ h₁ D ?_ hP,
    hQ S hSL hRM₄ hn V hV hκ₀ (hκ.trans ((min_le_left _ _).trans (min_le_left _ _))) D
      (rowBox_subset_wide hWide hRM₄) hP,
    h₂ S hSL hn hRM₄ V hV κ hκ₀ (hκ.trans ((min_le_left _ _).trans (min_le_right _ _))) D
      (rowBox_subset_wide hWide hRM₄) hP⟩
  intro y hy hj z hz
  exact positive_average_region_retained hWide hRM₂ hj (S.toDomSeq.mem_sc y) z hz

end

end CoreLean.WalkLocal
