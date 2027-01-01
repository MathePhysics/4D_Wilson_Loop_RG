module

public import CoreLean.WilsonLoop.Core.RealPairSpace
import CoreLean.WilsonLoop.Core.MovedFamilyBase
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds

/-!
# The real representative of a field with its current — linear smallness

For the background pair before the move of [WL] `eq:localised-h-size` and
`eq:expansion-condition`, the radius in `eq:space-of-step` decreases with the coupling.
The tolerance on the real field must therefore work for a range of radii.

## Main statements

* `PairSpaceRep.isPairSpaceRep` transfers conditions (i)–(iii) of Core `def:pair-space` from the
  closed union of cells to the fine sites, preserving the representative.
* `IsPairSpaceRep.restrict_of_zero_form` identifies the real part on the support bonds and
  sets the second radius to zero when the form vanishes.
* `exists_linear_ofCurrent_rep` gives these conditions for the field with its own current,
  with the field itself as real part and form zero, at all small positive radii `δ`.

## Implementation notes

Apply Core `lem:regular-membership` at regularity `u * δ`, with both radii `δ`, then use the
vanishing of the form to take the second radius to zero. The bounds on the real field on a
margin are assumed here. Their verification for backgrounds is separate, as in Core
`prop:membership-background` and `prop:chain-membership`(i). No assertion about the derived
configurations of Core `def:pair-space`(iv) is needed.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open Blocks Lattices RetainedGauge RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- An upstream representative on the closed union of cells satisfies (i)–(iii) of Core
`def:pair-space` on the fine sites. The exponential bound ensures that the gauge potentials on
boxes take values in the Lie algebra. -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.isPairSpaceRep
    (C : CubeSystem) {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq C.toScales C.eM he R} {hG : G.LieInput} {Q : PairSetting hG D.toSeqDom}
    {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ}
    {q : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus X)}
    {U : SupportedConfig D.toSeqDom (fineSet D.toSeqDom (C.toTorus X)) N}
    {A' : XBonds D.toSeqDom (C.toTorus X) → Matrix (Fin N) (Fin N) ℂ}
    (hrep : PairSpaceRep Q j (C.toTorus X) α₀ α₁ γ₀ q U A') {r : ℝ} (hr : G.IsLogRadius r)
    (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) :
    IsPairSpaceRep C G Q.βd Q.Br j α₀ α₁ γ₀
      ((pairOnEquiv (D.ef_preimage_toTorus X)).symm q)
      (SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U hrep.real_mem)
      (Form1.cast D.size_eq_N0.symm (formValue D.toSeqDom (C.toTorus X) A')) := by
  have hconfig := hrep.isPairSpaceConfigRep C hr hα
  refine { hconfig with J_mem := fun b ↦ hrep.second_mem _, size := ?_ }
  refine hasDivergenceSize_of_isOfSize D (hG := hG) (J := q.2) ?_
  rw [← supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem]
  exact hrep.second_size

omit [NeZero N] in
/-- In Core `def:pair-space`(i)–(iii), a pair with zero form determines its real part on
the support bonds and satisfies both bounds in (ii) with radius zero. -/
theorem IsPairSpaceRep.restrict_of_zero_form {C : CubeSystem} {βd Br α₀ α₁ γ₀ : ℝ}
    {j : ℕ} {X : Finset (Site C.size)} {J : Form1 N C.size}
    {U : GField G C.size} {V : SupportField G X}
    (hrep : IsPairSpaceRep C G βd Br j α₀ α₁ γ₀ (PairOn.ofConfig X U.toConfig J) V 0) :
    IsPairSpaceRep C G βd Br j α₀ 0 γ₀ (PairOn.ofConfig X U.toConfig J)
      (SupportField.restrict X U) 0 := by
  have hV : SupportField.restrict X U = V := by
    funext b
    apply Subtype.ext
    have hb := hrep.eq b
    rw [Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero, one_mul] at hb
    exact hb
  rw [hV]
  exact { hrep with
    form_le := fun _ _ ↦ by simp
    grad_le := fun _ _ _ _ ↦ by simp [Dfw, Ad] }

/-- The bounds of Core `eq:regular-membership-conditions` at `t = n' = u * δ`, together with
the constraints on the radii and the box gauges in the transfer of Core `def:pair-space`. -/
private theorem exists_linear_regular_radii (N : ℕ) (L M Br Crm : ℝ) {c₅ cdl c r : ℝ}
    (hc₅ : 0 < c₅) (hcdl : 0 < cdl) (hc : 0 < c) (hr : 0 < r) :
    ∃ u : ℝ, 0 < u ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      20 * L ^ 4 * M * (u * δ) ≤ c₅ ∧ M * (u * δ + u * δ) ≤ cdl ∧
      Real.sqrt N * (u * δ) ≤ 1 / 512 ∧ u * δ ≤ 1 / 512 ∧
      Crm * (u * δ + u * δ) ≤ δ ∧ u * δ ≤ δ ∧
      L ^ 2 * δ ≤ c ∧ L * δ ≤ c ∧ Real.exp (20 * L * M * Br * δ) - 1 ≤ r := by
  obtain ⟨u, hu₂, hu⟩ := ((eventually_const_mul_le_nhdsGT_zero (Crm * 2) one_pos).and
    (Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  have hexp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Real.exp (20 * L * M * Br * δ) - 1 ≤ r := by
    have hf : Continuous (fun δ : ℝ ↦ Real.exp (20 * L * M * Br * δ) - 1) := by fun_prop
    exact nhdsWithin_le_nhds ((hf.tendsto' 0 0 (by simp)).eventually_le_const hr)
  have hs : (0 : ℝ) < 1 / 512 := by norm_num
  refine ⟨u, hu.1, eventually_nhdsGT_iff_exists_forall_le.mp ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_const_mul_le_nhdsGT_zero (20 * L ^ 4 * M * u) hc₅,
    eventually_const_mul_le_nhdsGT_zero (M * 2 * u) hcdl,
    eventually_const_mul_le_nhdsGT_zero (Real.sqrt N * u) hs,
    eventually_const_mul_le_nhdsGT_zero u hs,
    eventually_const_mul_le_nhdsGT_zero (L ^ 2) hc,
    eventually_const_mul_le_nhdsGT_zero L hc, hexp] with δ hδ h₅ hdl hN ht h₀ h₁ he
  change 0 < δ at hδ
  refine ⟨?_, ?_, ?_, ht, ?_, mul_le_of_le_one_left hδ.le hu.2, h₀, h₁, he⟩
  · rwa [← mul_assoc]
  · rwa [← two_mul, ← mul_assoc, ← mul_assoc]
  · rwa [← mul_assoc]
  · rw [← two_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_of_le_one_left hδ.le hu₂

/-- **Linear smallness for the real current pair** (Core `lem:regular-membership`, for [WL]
`eq:space-of-step`). Beyond a block exponent fixed before the derived constants, choose
`d, u > 0` uniformly in the system, scale and support. For every `0 < δ ≤ d`, the plaquette
and current bounds of size `u * δ` in scale units on a margin of one block are assumed here.
They give Core `def:pair-space`(i)–(iii) with radii `δ, 0, δ` over the given field itself. -/
theorem exists_linear_ofCurrent_rep [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ m₀ : ℕ, ∀ (P₀ : DerivedConstants G.lieInput_of_compactSpace L),
    P₀.Good → ∀ m : ℕ, m₀ ≤ m → ∀ Br : ℝ, ∃ d u : ℝ, 0 < d ∧ 0 < u ∧
    ∀ (C : CubeSystem), C.L = L → C.eM = m → ∀ (Q : PairSpaceParams N C G),
    Q.setting.consts.SameNumbers P₀ → Q.Br = Br →
    ∀ (j : ℕ), j ≤ C.k → ∀ (δ : ℝ), 0 < δ → δ ≤ d →
    ∀ (X W : Finset (Site C.size)), (∀ x ∈ X, ∀ y, dinf x y ≤ C.M * C.L ^ j → y ∈ W) →
    ∀ U : GField G C.size,
    (∀ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ≤ u * δ * (C.spacing 0 / C.spacing j) ^ 2) →
    (∀ b ∈ innerBondsIn W, C.spacing j ^ 3 *
      ‖current (C.spacing 0 : ℂ) Q.setting.hG U.toConfig b.1 b.2‖ ≤ u * δ) →
    IsPairSpaceRep C G Q.βd Q.Br j δ 0 δ
      (PairOn.ofCurrent (C.spacing 0) Q.setting.hG X U.toConfig) (SupportField.restrict X U) 0 := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  case neg =>
    refine ⟨0, fun _ _ _ _ _ ↦ ⟨1, 1, one_pos, one_pos, ?_⟩⟩
    exact fun C hCL ↦ (hR ⟨C.seqDom, hCL⟩).elim
  obtain ⟨R₀, rfl⟩ := hR
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ :=
    le_trans (by omega : 2 ≤ 21 * R₀.L) (Nat.le_mul_of_pos_right _ (pow_pos R₀.Lpos _))
  refine ⟨m₁ + 3, fun P₀ hP₀ m hm Br ↦ ?_⟩
  obtain ⟨c₅, cdl, Crm, c, hc₅, hcdl, -, hc, hrep⟩ := exists_currentPair_rep G
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier
    G.carrier_le_complexified R₀ hL P₀ hP₀ hSize hBox
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  obtain ⟨u, hu, d, hd, hsmall⟩ := exists_linear_regular_radii N R₀.L ((R₀.L : ℝ) ^ m)
    Br Crm hc₅ hcdl hc hr.pos
  refine ⟨d, u, hd, hu, ?_⟩
  intro C hCL hCm Q hQ hBr j hj δ hδ hδd X W hW U hplaq hcur
  rw [← hCL, ← hCm, ← hBr] at hsmall
  obtain ⟨h₅, hdl, hN, ht, hrm, hle, h₀, h₁, hexp⟩ := hsmall δ hδ hδd
  -- The Landau box and its margin fit inside the block size.
  have hbox : C.L * (21 * R₀.L * C.L ^ m₁) ≤ C.L ^ C.eM := by
    rw [← hCL]
    calc
      C.L * (21 * C.L * C.L ^ m₁) ≤ C.L * (C.L * C.L * C.L ^ m₁) := by gcongr; omega
      _ = C.L ^ (m₁ + 3) := by ring
      _ ≤ _ := Nat.pow_le_pow_right C.L_pos (by omega)
  have hmargin : 21 * R₀.L * C.L ^ m₁ + 1 ≤ C.M := by
    have hpos : 0 < 21 * R₀.L * C.L ^ m₁ := by rw [hCL]; omega
    exact Nat.succ_le_of_lt ((lt_mul_of_one_lt_left hpos (by omega)).trans_le hbox)
  let D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)
  have hreg := hasMargin_of_near D Q.setting.hG hW (mul_pos hu hδ).le hplaq
    (fun b hb ↦ (le_div_iff₀' (pow_pos (C.spacing_pos j) 3)).2 (hcur b hb)) hmargin
  have hmc := Q.setting.pair.two_mul_mul_pow_mc_le (show 9 ≤ C.L by omega)
  have hU := hrep D.toSeqDom
    (Q.setting.pair.transport D.toSeqDom rfl rfl Q.setting.pair.mc_le)
    hCL hQ Q.setting.layer_ϱb.ge hmc (show m₁ ≤ C.eM by omega) hbox (j := j) hj
    (α₀ := δ) (α₁ := δ) (mul_pos hu hδ) h₅ hdl hN ht hrm hle hle h₀ h₁
    ((LatticeKappa.isGField_cast _).2 U.isGField_toConfig) hreg
  -- Transfer the two entries and identify the real part using the zero form.
  have hlog : Real.exp (20 * C.L * C.M * Q.Br * δ) - 1 ≤ r := by
    rwa [CubeSystem.M, Nat.cast_pow]
  have h := hU.isPairSpaceRep C hr hlog
  rw [pairOnEquiv_symm_currentPair, PairConcrete.aC, D.a0_toSeqDom,
    formValue_zero (N := N) (S := D.toSeqDom) (C.toTorus X), ← Form1.castₗ_apply, map_zero] at h
  exact h.restrict_of_zero_form

end CoreLean.WilsonLoop
