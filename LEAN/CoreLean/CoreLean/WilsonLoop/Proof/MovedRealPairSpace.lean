module

public import CoreLean.WilsonLoop.Core.RealPairSpace
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.TwoMoves
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The pair of a moved gauge field in the space of its scale

Core (`BALABAN_CORE.tex`), `prop:chain-membership`(iii) at a real pair: the terms of the scale `n` of the label are read at the third configuration `c₁` on domains which can touch the complement of
the body.  There the regularity of `c₁` alone does not give the gauges of `def:pair-space`, as they reach the boundary of the domain; `c₁` is instead a move `(e^{ia₀𝓗}F)^w` of the background `F`, which is
regular beyond the domain.  This file proves the membership for such a move (`exists_ofCurrent_expMul_mem_pairSpace_of_near`): the hypotheses are the bounds of the plaquettes and of the current of `F` within one cube
of `X`, and the left side of `eq:comparison` for `𝓗` in the unit `a_j` at the sites of `X` only.

As in `Core/SmoothPairSpace.lean`, `prop:space-stability`(ii) is applied with an auxiliary exponent for the Hölder bound of `∇𝓗`, which gives the conditions on the configuration; the second
entry `J(e^{ia₀𝓗}F) = J(F) + D^*D𝓗 + 𝐅(F, 𝓗)` is bounded by `eq:comparison` and `eq:current-remainder`.
-/

@[expose] public section

open Filter
open scoped Pointwise Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks Transports LatticePaths RetainedSmallField PairConcrete _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- **An auxiliary exponent**: a field with the two supremum bounds with respect to a gauge field is a shift with the bound `4ρ` for some positive exponent. -/
theorem IsFieldOfSize.exists_isShiftOfSize {S : Scales} {X : Finset (Site S.size)} {j : ℕ} {ρ : ℝ} {U : GField G S.size} {A : Form1 N S.size} (hA : IsFieldOfSize S U.toConfig X j ρ A) (hρ : 0 ≤ ρ) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, IsShiftOfSize S U.toConfig X j β (4 * ρ) A 0 := by
  have hL : 0 < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) _
  have hc : Continuous fun b : ℝ ↦ (1 / (S.L : ℝ) ^ j) ^ b := continuous_const.rpow continuous_id fun _ ↦ Or.inl (by positivity)
  obtain ⟨β, ⟨hβ, hβ₁⟩, hb⟩ : ∃ b : ℝ, b ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 / 2 < (1 / (S.L : ℝ) ^ j) ^ b := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (hc.continuousAt.eventually_const_lt (show (1 : ℝ) / 2 < (1 / (S.L : ℝ) ^ j) ^ (0 : ℝ) by norm_num)).filter_mono nhdsWithin_le_nhds] with b hb he
    exact ⟨hb, he⟩
  have hle : ρ ≤ 4 * ρ := by linarith only [hρ]
  refine ⟨β, ⟨hβ, hβ₁⟩, fun b h ↦ (hA.A_le b h).trans hle, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x _ μ ν hx ↦ (hA.grad_le x μ ν hx).trans hle
  · intro i x y γ _ _ _ h₀ _ hX
    have hx : plaqCorners x i.1 i.2 ⊆ X := plaqCorners_subset_of_forall_plaqCell fun z hz ↦ hX z (subset_boxHull _ (Or.inl hz))
    have hy : plaqCorners y i.1 i.2 ⊆ X := by
      refine plaqCorners_subset_of_forall_plaqCell fun z hz ↦ ?_
      have := hX _ (subset_boxHull _ (Or.inr (Set.vadd_mem_vadd_set hz)))
      rwa [vadd_eq_add, ← ofs_ofs, ofs_displacement] at this
    have h₁ : (1 : ℝ) ≤ d1 x y := by exact_mod_cast h₀
    have h₂ : 1 / 2 ≤ ((d1 x y : ℝ) / S.L ^ j) ^ β := hb.le.trans (Real.rpow_le_rpow (by positivity) (by gcongr) hβ.le)
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos (S.spacing_pos j))]
    simp only [SecondEntryForms.gradForms_K]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, G.opNorm_Ad (U.hol_mem γ)]
    refine (add_le_add (hA.grad_le y i.1 i.2 hy) (hA.grad_le x i.1 i.2 hx)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4 * ρ)]
  · intro x _ _
    simpa using hρ.trans hle
  · exact HolderBoundOn.zero (by positivity)
  · intro b _ _
    simpa using hρ.trans hle

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The pair of a moved gauge field lies in the space of its scale** (Core `prop:chain-membership`(iii) at a real pair, with `prop:space-stability`(ii)): for a block size beyond a threshold and any
radii there is `τ > 0` such that this holds for `e^{ia₀𝓗}F` on `X` if the plaquettes and the current of `F` are at most `τ` in the unit `a_j` within `Ma_j` of `X`, and the left side of `eq:comparison`
for `𝓗` in this unit is at most `τ` at the sites of `X`. -/
theorem exists_ofCurrent_expMul_mem_pairSpace_of_near {L : ℕ} (hL : 28 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
      ∀ eM, m₀ ≤ eM → ∀ (Br : ℝ) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ τ : ℝ, 0 < τ ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ Pp : PairSpaceParams N C G,
      Pp.setting.consts.SameNumbers P₀ → Pp.Br = Br → ∀ {j : ℕ}, j ≤ C.k → ∀ {X W : Finset (Site C.size)}, (∀ x ∈ X, ∀ y, dinf x y ≤ C.M * C.L ^ j → y ∈ W) →
      ∀ {F : GField G C.size}, (∀ p ∈ plaquettesIn W, (plaqDev F p : ℝ) ≤ τ * (C.spacing 0 / C.spacing j) ^ 2) →
      (∀ b ∈ innerBondsIn W, ‖current (C.spacing 0 : ℂ) Pp.setting.hG F.toConfig b.1 b.2‖ ≤ τ / C.spacing j ^ 3) →
      ∀ {H : Form1 N C.size}, (∀ μ x, H μ x ∈ G.lie) → (∀ x ∈ X, comparisonFieldSize F H (C.spacing j) x ≤ τ) →
      PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG X (expMul (C.spacing 0 : ℂ) H F.toConfig) ∈ pairSpace Pp j X α₀ α₁ α₀ := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  case neg => exact ⟨0, fun _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, fun C e => (hR ⟨C.seqDom, e⟩).elim⟩⟩
  obtain ⟨m₀, hbase⟩ := exists_ofCurrent_mem_pairSpace (G := G) hL hLh hh
  refine ⟨m₀, fun {P₀} hP₀ hpg eM heM Br α₀ α₁ hα₀ hα₁ => ?_⟩
  obtain ⟨R₀, rfl⟩ := hR
  obtain ⟨a, c, ha, -, hc, hstab⟩ := exists_spaceStability_ii G G.lieInput_of_compactSpace R₀ P₀ hP₀
  -- the radii of the base
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = min α₀ a := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = min (min α₁ a) (1 / 512) := ⟨_, rfl⟩
  have h₀ : 0 < b₀ := hb₀ ▸ lt_min hα₀ ha
  have h₁ : 0 < b₁ := hb₁ ▸ lt_min (lt_min hα₁ ha) (by norm_num)
  have h₁α : b₁ ≤ α₁ := hb₁ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have h₁a : b₁ ≤ a := hb₁ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h₁s : b₁ ≤ 1 / 512 := hb₁ ▸ min_le_right _ _
  obtain ⟨τ₀, hτ₀, hbase⟩ := hbase hP₀ hpg eM heM Br (half_pos h₀) (half_pos h₁)
  have hN₁ : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hN₀ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  -- the bound of the field
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min (min τ₀ (c * min b₀ b₁ / 8)) (min (α₀ / (2 + 512 * N)) (1 / (512 * N))) := ⟨_, rfl⟩
  have hm : 0 < min b₀ b₁ := lt_min h₀ h₁
  have hτpos : 0 < τ := hτ ▸ lt_min (lt_min hτ₀ (by positivity)) (lt_min (by positivity) (by positivity))
  have hττ₀ : τ ≤ τ₀ := hτ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hτc : 8 * τ ≤ c * min b₀ b₁ := by
    have : τ ≤ c * min b₀ b₁ / 8 := hτ ▸ (min_le_left _ _).trans (min_le_right _ _)
    linarith only [this]
  have hτα : (2 + 512 * N) * τ ≤ α₀ := by
    have : τ ≤ α₀ / (2 + 512 * N) := hτ ▸ (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  have hτN : 512 * N * τ ≤ 1 := by
    have : τ ≤ 1 / (512 * N) := hτ ▸ (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  refine ⟨τ, hτpos, ?_⟩
  intro C hCL hCe Pp hP hBr j hj X W hW F hplaq hcur H hH hsize
  have ha₀ := C.spacing_pos 0
  have haj := C.spacing_pos j
  have hsqN : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ hN₀ two_ne_zero
  have hτ48 : Real.sqrt N * τ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_right hsqN hτpos.le
    linarith only [this, hτN]
  -- the bounds of the form at the sites of `X`
  have hA₁ : ∀ x ∈ X, ∀ μ, C.spacing j * ‖H μ x‖ ≤ τ := fun x hx μ => by
    have h1 := norm_le_pi_norm (fun i ↦ H i x) μ
    have h2 := hsize x hx
    unfold comparisonFieldSize at h2
    have h3 : C.spacing j * ‖H μ x‖ ≤ C.spacing j * ‖fun i ↦ H i x‖ := by gcongr
    have h4 : 0 ≤ C.spacing j ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (C.spacing 0 : ℂ) F.toConfig i.1 (H i.2) x‖ := by positivity
    have h5 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) i x‖ := by positivity
    have h6 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Lap (C.spacing 0 : ℂ) F.toConfig (H i) x‖ := by positivity
    linarith only [h2, h3, h4, h5, h6]
  have hA₂ : ∀ x ∈ X, ∀ μ ν, C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x‖ ≤ τ := fun x hx μ ν => by
    have h1 := norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦ Dfw (C.spacing 0 : ℂ) F.toConfig i.1 (H i.2) x) (μ, ν)
    have h2 := hsize x hx
    unfold comparisonFieldSize at h2
    have h3 : C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x‖ ≤ C.spacing j ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (C.spacing 0 : ℂ) F.toConfig i.1 (H i.2) x‖ := by gcongr
    have h4 : 0 ≤ C.spacing j * ‖fun i ↦ H i x‖ := by positivity
    have h5 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) i x‖ := by positivity
    have h6 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Lap (C.spacing 0 : ℂ) F.toConfig (H i) x‖ := by positivity
    linarith only [h2, h3, h4, h5, h6]
  have hA₃ : ∀ x ∈ X, ∀ μ, C.spacing j ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) μ x‖ ≤ τ := fun x hx μ => by
    have h1 := norm_le_pi_norm (fun i ↦ Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) i x) μ
    have h2 := hsize x hx
    unfold comparisonFieldSize at h2
    have h3 : C.spacing j ^ 3 * ‖Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) μ x‖ ≤
        C.spacing j ^ 3 * ‖fun i ↦ Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) i x‖ := by gcongr
    have h4 : 0 ≤ C.spacing j * ‖fun i ↦ H i x‖ := by positivity
    have h5 : 0 ≤ C.spacing j ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (C.spacing 0 : ℂ) F.toConfig i.1 (H i.2) x‖ := by positivity
    have h6 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Lap (C.spacing 0 : ℂ) F.toConfig (H i) x‖ := by positivity
    linarith only [h2, h3, h4, h5, h6]
  have hXW : X ⊆ W := fun x hx => hW x hx x (by rw [dinf_self]; exact Nat.zero_le _)
  -- the base
  obtain ⟨U, A', hrep, hder⟩ := hbase C hCL hCe Pp hP hBr hj hW (fun p hp => (hplaq p hp).trans (by gcongr)) fun b hb => (hcur b hb).trans (by gcongr)
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : PairOn N X, q₀ = ⟨(PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG X F.toConfig).U, 0⟩ := ⟨_, rfl⟩
  have hqU : (PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG X F.toConfig).U = q₀.U := by rw [hq₀]
  have hcfg := hrep.toIsPairSpaceConfigRep.congr_U hqU
  -- the form with respect to the real part of the base
  have hfield : IsFieldOfSize C.toScales (U.extend 1).toConfig X j (2 * τ) H := by
    refine ⟨fun b hb => (hA₁ _ (mem_bondsIn.1 hb).1 _).trans (by linarith only [hτpos]), fun x μ ν hx => ?_⟩
    obtain ⟨hx₀, hxμ, -, -⟩ := plaqCorners_subset_iff.1 hx
    have hb : (μ, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxμ⟩
    have h1 : F.toConfig μ x = expU ((Complex.I * (C.spacing 0 : ℂ)) • A' μ x) * (U.extend 1).toConfig μ x := by
      rw [← hrep.toIsPairSpaceConfigRep.toConfig_eq hb, PairOn.toConfig_of_mem _ hb]
      rfl
    have hd : ‖Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x - Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (H ν) x‖ ≤ 8 * ‖A' μ x‖ * ‖H ν (x + unit _ μ)‖ := by
      rw [Dfw, Dfw, h1]
      exact RetainedSmallField.dcov_moved_le ha₀ (hrep.toIsPairSpaceConfigRep.spacing_zero_mul_norm_le (by linarith only [h₁s, h₁]) hb) ((U.extend 1) μ x).2 _ _
    have h2 : C.spacing j * ‖A' μ x‖ ≤ b₁ / 2 := hrep.form_le (μ, x) hb
    have h3 := hA₁ _ hxμ ν
    have h4 := hA₂ x hx₀ μ ν
    have h5 : ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (H ν) x‖ ≤ ‖Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x‖ + 8 * ‖A' μ x‖ * ‖H ν (x + unit _ μ)‖ := by
      have := norm_le_norm_add_norm_sub' (Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (H ν) x) (Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x)
      rw [norm_sub_rev] at this
      exact this.trans (by gcongr)
    have h6 : (C.spacing j * ‖A' μ x‖) * (C.spacing j * ‖H ν (x + unit _ μ)‖) ≤ b₁ / 2 * τ := mul_le_mul h2 h3 (by positivity) (by positivity)
    have h7 : b₁ / 2 * τ ≤ 1 / 8 * τ := mul_le_mul_of_nonneg_right (by linarith only [h₁s]) hτpos.le
    calc C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (H ν) x‖ ≤
          C.spacing j ^ 2 * (‖Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x‖ + 8 * ‖A' μ x‖ * ‖H ν (x + unit _ μ)‖) := by gcongr
      _ = C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) F.toConfig μ (H ν) x‖ + 8 * ((C.spacing j * ‖A' μ x‖) * (C.spacing j * ‖H ν (x + unit _ μ)‖)) := by ring
      _ ≤ 2 * τ := by linarith only [h4, h6, h7]
  obtain ⟨δ, hδ, hshift⟩ := hfield.exists_isShiftOfSize (by positivity)
  -- the stability with the auxiliary exponent
  let P' : PairSpaceParams N C G := { Pp with setting := { Pp.setting with pair := { Pp.setting.pair with βd := δ, βd_pos := hδ.1, βd_lt_one := hδ.2 } } }
  obtain ⟨A'', hr, hd⟩ := hstab P' hCL hP (hL.trans_eq hCL.symm) (X := X) h₀.le h₁.le (hb₀ ▸ min_le_right _ _) h₁a (show 4 * (2 * τ) ≤ c * min b₀ b₁ by linarith only [hτc]) (q := q₀) (U := U) (A' := A')
    (A := H) (ψ := 0)
    { j_le := hj
      rep := ⟨hcfg, fun b => by rw [hq₀]; exact G.lie_subset_lieC G.zero_mem_lie, HasDivergenceSize.of_norm_le (by positivity) fun b hb => ⟨by rw [hq₀]; exact G.lie_subset_lieC G.zero_mem_lie, by
        rw [hq₀]
        simp only [Pi.zero_apply, norm_zero, mul_zero]
        positivity⟩⟩
      derived := by
        rw [← PairOn.toConfig_congr hqU]
        exact hder
      A_mem := fun μ x => G.lie_subset_lieC (hH μ x)
      ψ_mem := fun _ => G.lie_subset_lieC G.zero_mem_lie
      shift := hshift }
  have hu : (q₀.move (C.spacing 0) P'.setting.hG H 0).U = (PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG X (expMul (C.spacing 0 : ℂ) H F.toConfig)).U := by
    funext b
    rw [PairOn.move_U, ← hqU]
    rfl
  have h₀α : b₀ ≤ α₀ := hb₀ ▸ min_le_left _ _
  -- the second entry
  have hmv : ∀ μ x, expMul (C.spacing 0 : ℂ) H F.toConfig μ x ∈ G.carrier := fun μ x => by
    rw [← F.toConfig_move_smul hH (C.spacing 0)]
    exact (GField.isGField_toConfig _) μ x
  have hJmem : ∀ μ x, current (C.spacing 0 : ℂ) Pp.setting.hG (expMul (C.spacing 0 : ℂ) H F.toConfig) μ x ∈ G.lieC := fun μ x => G.lie_subset_lieC (current_mem_lie Pp.setting.hG _ hmv μ x)
  have hJ : ∀ b ∈ innerBondsIn X, C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) Pp.setting.hG (expMul (C.spacing 0 : ℂ) H F.toConfig) b.1 b.2‖ ≤ α₀ := by
    rintro ⟨μ, x⟩ hb
    have hx : x ∈ X := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    have h1 := hcur (μ, x) (innerBondsIn_mono hXW hb)
    rw [le_div_iff₀' (by positivity)] at h1
    have hstar : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site C.size)), y ∈ X ∧ plaqCorners y ν μ ⊆ X := fun ν hν y hy => by
      obtain ⟨h2, h3⟩ := mem_innerBondsIn.1 hb ν hν
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hx, h2⟩
      · rw [Finset.mem_singleton.1 hy]
        exact ⟨h3 (mem_plaqCorners_self _ _ _), h3⟩
    have hun : ∀ y ∈ X, unitNorm F.toConfig H (C.spacing j) y ≤ τ := fun y hy => by
      have h2 := hsize y hy
      unfold comparisonFieldSize at h2
      have h5 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) i y‖ := by positivity
      have h6 : 0 ≤ C.spacing j ^ 3 * ‖fun i ↦ Lap (C.spacing 0 : ℂ) F.toConfig (H i) y‖ := by positivity
      refine le_trans (le_of_eq ?_) (by linarith only [h2, h5, h6] : C.spacing j * ‖fun i ↦ H i y‖ + C.spacing j ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (C.spacing 0 : ℂ) F.toConfig i.1 (H i.2) y‖ ≤ τ)
      rfl
    have h48 : τ ≤ 1 / (48 * Real.sqrt N) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hτ48]
    have hrem := pow_mul_norm_currentRemainder_expMul_le (S := C.toScales) (D := X) (A := 0) (c := H) (τ := 0) (m := τ) (t := τ) (a := C.spacing j) Pp.setting.hG G.carrier_le_complexified F.isGField_toConfig
      (C.spacing_monotone j.zero_le) (fun _ _ => G.lie_subset_lieC G.zero_mem_lie) (fun b _ => G.lie_subset_lieC (hH _ _)) hb
      (fun ν hν y hy => unitNorm_zero.le) (fun ν hν y hy => hun y (hstar ν hν y hy).1) (fun ν hν y hy => ?_) hτ48 (by norm_num) (by linarith only [h48]) h48
    · rw [expMul_zero_left] at hrem
      have h2 := dStarD_add_currentRemainder (a := (C.spacing 0 : ℂ)) (hG := Pp.setting.hG) F.toConfig H μ x
      have h3 : current (C.spacing 0 : ℂ) Pp.setting.hG (expMul (C.spacing 0 : ℂ) H F.toConfig) μ x = current (C.spacing 0 : ℂ) Pp.setting.hG F.toConfig μ x +
          (Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) μ x + currentRemainder (C.spacing 0 : ℂ) Pp.setting.hG F.toConfig H μ x) := by
        rw [h2]
        abel
      rw [h3]
      have h4 := norm_add₃_le (a := current (C.spacing 0 : ℂ) Pp.setting.hG F.toConfig μ x) (b := Ds2 (C.spacing 0 : ℂ) F.toConfig (D1 (C.spacing 0 : ℂ) F.toConfig H) μ x)
        (c := currentRemainder (C.spacing 0 : ℂ) Pp.setting.hG F.toConfig H μ x)
      rw [← add_assoc]
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C.spacing j ^ 3)
      rw [mul_add, mul_add] at h5
      linarith only [h5, h1, hA₃ x hx μ, hrem, hτα]
    · have hp : (y, ν, μ) ∈ plaquettesIn W ∨ (y, μ, ν) ∈ plaquettesIn W := by
        have h2 := (hstar ν hν y hy).2.trans hXW
        rcases lt_or_gt_of_ne hν with h | h
        · exact Or.inl (mem_plaquettesIn.2 ⟨h, h2⟩)
        · exact Or.inr (mem_plaquettesIn.2 ⟨h, by rwa [plaqCorners_comm]⟩)
      change (plaqDev F (y, ν, μ) : ℝ) ≤ _
      rcases hp with hp | hp
      · exact hplaq _ hp
      · rw [plaqDev_swap F y μ ν]
        exact hplaq _ hp
  refine ⟨U, A'', ⟨(hr.toIsPairSpaceConfigRep.congr_U hu).mono Pp.Br_nonneg h₀α h₁α, fun b => hJmem _ _, ?_⟩, ?_⟩
  · exact HasDivergenceSize.of_norm_le hα₀.le fun b hb => ⟨hJmem _ _, hJ b hb⟩
  · rw [← PairOn.toConfig_congr hu]
    exact hd.mono h₀α

end CoreLean.WilsonLoop

end
