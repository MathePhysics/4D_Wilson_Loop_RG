module

public import CoreLean.WilsonLoop.Core.MovedRebase
public import CoreLean.WilsonLoop.Core.UncutPairGauge

/-!
# The configurations of the walks for two representations, with the numbers of the minimiser

Core, `lem:component-weight`(iv), proof, "The configurations of the walks at the pair". The conditions of `IsMovedMinimiser.movedField_rebase` hold for the numbers of the
minimiser, when the fields between `F` and `e^{iZ}F` have small plaquettes.

* `gauge_mem_plaqFields`: a gauge transformation keeps the plaquettes.
* `MinimiserConstants.exists_hasMovedPath`: fields with small plaquettes have configurations of the walks after a gauge transformation into the axial gauge.
* `MinimiserConstants.exists_movedField_rebase`: the configurations for two representations.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The plaquettes of a field do not change under a gauge transformation. -/
theorem gauge_mem_plaqFields {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {α : ℝ} {F : GField G S.size}
    (hF : SupportField.restrict W F ∈ plaqFields D W α) (g : Site S.size → G.carrier) : SupportField.restrict W (F.gauge g) ∈ plaqFields D W α := fun j hj p hp => by
  have h1 := hF j hj p hp
  have h2 : ∀ F₁ : GField G S.size, plaqDev ((SupportField.restrict W F₁).extend 1) p = plaqDev F₁ p := fun F₁ => by
    conv_rhs => rw [← SupportField.extend_restrict (D := W) F₁]
    exact SupportField.plaqDev_extend_congr 1 F₁ _ (plaquettesIn_mono Finset.inter_subset_left hp)
  rw [h2] at h1 ⊢
  rw [plaqDev_eq_of_eqOnBondsIn_gauge (V := F) g fun b _ => rfl]
  exact h1

/-- **Fields with small plaquettes on the way from `F` to `e^{iZ}F` have configurations of the walks.** -/
theorem MinimiserConstants.exists_hasMovedPath [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c : ℝ, 0 < c ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    eMc + 5 ≤ e → ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {Y : Finset (Site S.size)}, (∀ hg : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg).IsUnion Y) → Y ⊆ D.Ω n →
    ∀ {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c → ∀ {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat},
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ F₁ : GField G S.size, (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (t • Z) →
        SupportField.restrict Y F₁ ∈ plaqFields D Y α) → HasMovedPath D P Y n hn F Z := by
  intro K hK
  obtain ⟨eMc₀, H⟩ := exists_localised_moved (N := N) hr hG L K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c, C, C', hc, hC, hC', H⟩ := H eMc heMc
  refine ⟨c, hc, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ Y hYu hYΩ F α hα hαc Z hpl t ht F₁ hF₁
  obtain ⟨𝒜, w, hAw, -⟩ := H hSL D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ hn hΩ hYu hYΩ hα hαc
    (gauge_mem_plaqFields (hpl t ht F₁ hF₁) ⇑(D.axialRep P.𝔱 P.hr F₁))
    fun x _ l hl => (isAxialGauge_iff D P.𝔱 P.hr).1 (isAxialGauge_gauge_axialRep F₁) x l hl
  exact ⟨_, c, C, 𝒜, w, hc, hAw⟩

/-- **The configurations of the walks for two representations, with the numbers of the minimiser** (`IsMovedMinimiser.movedField_rebase`). -/
theorem MinimiserConstants.exists_movedField_rebase (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    eMc + 5 ≤ e → ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {Y : Finset (Site S.size)}, (∀ hg : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg).IsUnion Y) →
    ∀ {F F' : GField G S.size} {c C : ℝ}, 0 < c → ∀ {𝒜 𝒜' w w'}, IsMovedMinimiser D P Y n hn F c C 𝒜 w → IsMovedMinimiser D P Y n hn F' c C 𝒜' w' →
    ∀ (s : Site S.size → G.carrier) {O : Set ℂ}, IsPreconnected O → (0 : ℂ) ∈ O →
    ∀ {Z Z' : ℂ → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat}, AnalyticOnNhd ℂ Z O → AnalyticOnNhd ℂ Z' O →
      (∀ ζ ∈ O, (∀ μ x, Z ζ μ x ∈ G.lieC) ∧ ‖Z ζ‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹) → (∀ ζ ∈ O, (∀ μ x, Z' ζ μ x ∈ G.lieC) ∧ ‖Z' ζ‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹) →
      (∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ O ∧ (∀ μ x, Z t μ x ∈ G.lie) ∧ (∀ μ x, Z' t μ x ∈ G.lie) ∧ SameMoved Y s F F' (Z t) (Z' t) ∧
        HasMovedPath D P Y n hn F (Z t) ∧ HasMovedPath D P Y n hn F' (Z' t)) →
    ∀ ζ ∈ O, ∀ μ x, (μ, x) ∈ bondsIn Y → D.movedField P Y n hn F' 𝒜' w' (Z' ζ) μ (x.cast D.size_eq_N0) =
      (s (D.stepCentre n hn x) : GLN) * D.movedField P Y n hn F 𝒜 w (Z ζ) μ (x.cast D.size_eq_N0) * (s (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹ := by
  intro K hK
  refine ⟨K.eM₁ + K.R₂ + 30, fun eMc heMc => ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ Y hYu F F' c C hc 𝒜 𝒜' w w' h h' s O hO' h0 Z Z' hZa hZa' hZ hZ' hrl ζ hζ μ x hx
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
  -- the sizes of the blocks
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc :=
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the localised sequence with its support
  set D' : DomainSeq S eMc he' 27 := D.boundarySeq ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn with hD'
  have hM₁ : 0 < K.M₁ := pow_pos hLp _
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hYn := hYu (by omega)
  have hYu' : (S.grid (eMc + 1) hgr).IsUnion Y := hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  let WK : D'.Support K.eM₁ heM₁ K.R₂ := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc
  have hO : MinimalOrbit hr' D' Y hG' K.a₀v K.a₁v K.B₃ :=
    hK D' ⟨rfl, by omega, hMc.trans (Nat.le_mul_of_pos_left _ (by omega)), hTen⟩ heM₁ WK
  exact IsMovedMinimiser.movedField_rebase hRM' (WK.containsLayerBlocks hRM' hR2) (WK.containsΩOneBonds (by omega : 0 < K.R₂)) hO K.a₁v_pos.le K.a₀v_pos.le
    K.a₀v_le_regAvgSmallConst (hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))) WK.Ω_one_subset
    (Finset.subset_empty.1 ((boundarySeq_Ω_subset (n + 2)).trans_eq hΩ)) hc h h' s hO' h0 hZa hZa' hZ hZ' hrl hζ hx

end WilsonLoop

end CoreLean

end
