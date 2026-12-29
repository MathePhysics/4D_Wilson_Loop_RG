module

public import CoreLean.P3B8
public import CoreLean.PairTerms8
public import CoreLean.StepDataExist
public import CoreLean.ULPG
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The radius of the class of upstream's data of a step is positive — `thm:minimiser`

Upstream's theorems on a step (`WalkFamilies.small_field_step`, Core `thm:small-field-step`) give
the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` with the existence of the data of a step
(`RetainedUnit.StepDataExist`), but do not state the sign of `a^v_0`, the radius of the class
`𝔘(a^v_0)` in which the background is minimal.  The sign follows from the existence, for `𝔤 ≠ 0`.

## Main statements

* `CoreLean.WilsonLoop.exists_mem_carrier_ne_one_of_eventually`: a group with `𝔤 ≠ 0` has elements
  other than `1` in every neighbourhood of `1`.
* `CoreLean.RetainedUnit.StepDataExist.aV0_pos`: `StepDataExist` gives `0 < a^v_0`, for `𝔤 ≠ 0` and
  an odd `L ≥ 11`.

## References

* Core `thm:minimiser`(i), `def:step-setting`(iii), `def:regular-data`, `def:regular-fields`(i).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **A group with `𝔤 ≠ 0` is not discrete**: a property which holds near `1` holds at an element
`g ≠ 1` of `G`, on a curve `t ↦ e^{itA}` with `A ∈ 𝔤`, `A ≠ 0`. -/
theorem exists_mem_carrier_ne_one_of_eventually {G : GaugeGroup N} {hG : G.LieInput}
    [Nontrivial (LieSpace hG)] {p : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop} (hp : ∀ᶠ g in 𝓝 1, p g) :
    ∃ g ∈ G.carrier, g ≠ 1 ∧ p g := by
  obtain ⟨X, hX⟩ := exists_ne (0 : LieSpace hG)
  set A := LieSpace.val X
  have hA0 : A ≠ 0 := fun h ↦ hX (LieSpace.ext h)
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Complex.I • A)) (Complex.I • A) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • A) 0
  have hc : Tendsto (fun t : ℝ ↦ expU (t • Complex.I • A)) (𝓝[≠] 0) (𝓝 1) := by
    refine ((continuous_expU.comp (continuous_id.smul continuous_const)).tendsto' 0 1 ?_).mono_left
      nhdsWithin_le_nhds
    ext1
    simp
  obtain ⟨t, ht1, ht⟩ := ((hexp.eventually_ne (c := 1)
    (smul_ne_zero Complex.I_ne_zero hA0)).and (hc.eventually hp)).exists
  refine ⟨_, ?_, fun h ↦ ht1 (by rw [← expU_val, h, Units.val_one]), ht⟩
  rw [show t • Complex.I • A = (Complex.I * (t : ℂ)) • A by
    rw [← Complex.coe_smul, smul_smul, mul_comm]]
  exact (LieSpace.val_mem X).2 t

end WilsonLoop

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  MultiscaleAverages WilsonLoop _root_.CoreLean.GaugeGroup

variable [NeZero N]

/-- **The number `a^v_0` of the data of a step is positive** (Core `thm:minimiser`(i),
`def:step-setting`(iii)): if the data of a step exist for all regular data with a small constant
(`StepDataExist`), for a group with `𝔤 ≠ 0` and an odd `L ≥ 11`, then `0 < a^v_0`.

On a torus with `k = 0` the data are the configuration itself.  Those which are `g ∈ G` at one bond
and `1` elsewhere are regular for `g` near `1`, so there are data of a step for them, whose
configuration has the plaquette `g`.  If `a^v_0 ≤ 0`, the plaquettes of a configuration of the
class `𝔘(a^v_0)` are `1`, hence `g = 1`; but `G` has elements `g ≠ 1` near `1`. -/
theorem StepDataExist.aV0_pos {G : GaugeGroup N} {hG : G.LieInput} [Nontrivial (LieSpace hG)]
    {L : ℕ} (hL : Odd L) (h11 : 11 ≤ L) {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist hG L aV0 aV1 B₃ εBF) : 0 < aV0 := by
  obtain ⟨m, R, a, ha, HD⟩ := hData
  -- the torus with `k = 0`
  let S₀ : Scales := ⟨L, hL, by omega, 0, m + 1, by omega⟩
  have : NeZero (R + 2 * L) := ⟨by omega⟩
  let S : SeqDom := (DomainSeq.torus S₀ m (Nat.le_succ m) (R + 2 * L) 0 le_rfl).toSeqDom
  have hLm : 1 ≤ L ^ m := Nat.one_le_pow _ _ (by omega)
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 2 * L ≤ R + 2 * L by omega).trans (Nat.le_mul_of_pos_right _ hLm)
  have hΩ (x) : x ∈ S.Ω 0 := S.Ω_zero ▸ mem_univ x
  have : Fact (1 < SequenceAverages.N0 S) := ⟨by
    rw [SequenceAverages.N0_eq]
    have : 0 < S.L ^ (S.mT + S.k) := pow_pos S.Lpos _
    omega⟩
  -- the configuration which is `g` at one bond and `1` at the others
  let W (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Config N (SequenceAverages.N0 S) :=
    fun μ x ↦ if μ = 0 ∧ x = 0 then g else 1
  have hWc (μ x) : Continuous fun g ↦ W g μ x := by
    by_cases h : μ = 0 ∧ x = 0
    · simp only [W, h, and_self, ite_true]
      exact continuous_id
    · simp only [W, h, ite_false]
      exact continuous_const
  have hPc (μ ν x) :
      Continuous fun g ↦ hs ((plaq (W g) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    simp only [plaq_eq]
    exact PairTerms.hs_cont.comp ((Units.continuous_val.comp ((((hWc _ _).mul (hWc _ _)).mul
      (hWc _ _).inv).mul (hWc _ _).inv)).sub continuous_const)
  -- an element `g ≠ 1` of `G` for which its plaquettes are small
  obtain ⟨g, hgG, hg1, hg⟩ : ∃ g ∈ G.carrier, g ≠ 1 ∧ ∀ μ ν x,
      hs ((plaq (W g) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) < a := by
    refine exists_mem_carrier_ne_one_of_eventually (hG := hG) ?_
    simp only [eventually_all]
    refine fun μ ν x ↦ (hPc μ ν x).continuousAt.eventually_lt continuousAt_const ?_
    have hW1 : W 1 = fun _ _ ↦ 1 := by funext μ x; exact ite_self _
    simpa [hW1, plaq_eq, SupportCont.hs_zero] using ha
  have hWG (μ x) : W g μ x ∈ G.carrier := by
    change (if μ = 0 ∧ x = 0 then g else 1) ∈ G.carrier
    split_ifs
    exacts [hgG, G.carrier.one_mem]
  -- the data of a step for the data of this configuration
  have h10 : 10 * S.L ^ S.mM < S.L ^ S.mT := by
    change 10 * L ^ m < L ^ (m + 1)
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hLm
  have hR : R ≤ (R + 2 * L) * L ^ (m - m) := by simp
  obtain ⟨D, hDV, -⟩ := HD S rfl le_rfl hR h10 hRM (layerData S (W g)) a
    (fun c ↦ by
      have hc : c.scale = 0 := Nat.le_zero.1 c.2.1
      change averaged S (W g) c.scale _ _ ∈ _
      rw [hc]
      exact hWG _ _)
    ha.le le_rfl
    (fun j μ ν x hp ↦ by
      obtain rfl : j = 0 := Nat.le_zero.1 hp.1
      rw [data_plaq_eq_averaged S _ hRM 0 μ ν x hp]
      exact (hg μ ν x).le)
  -- the plaquette of its background at the bond is `g`
  have hbond : IsDataPlaquette S 0 0 1 0 :=
    ⟨le_rfl, by simp, ⟨false, false, hΩ _⟩, fun _ _ ↦ S.Ω_top 1 Nat.one_pos ▸ notMem_empty _⟩
  have hp : plaq D.U 0 1 0 = plaq (W g) 0 1 0 := by
    have h1 := data_plaq_eq_averaged S D.U hRM 0 0 1 0 hbond
    rw [D.minimal.1.2, hDV] at h1
    exact h1.symm.trans (data_plaq_eq_averaged S (W g) hRM 0 0 1 0 hbond)
  have hWp : plaq (W g) 0 1 0 = g := by
    have h1 : unit (SequenceAverages.N0 S) 1 ≠ 0 := fun h ↦ by
      have := congrFun h 1
      simp [unit] at this
    rw [plaq_eq]
    simp [W, h1]
  by_contra! hle
  have h := (D.minimal.2.1.2 0 (Nat.zero_le _)).1 0 1 0 (by simp) ⟨hΩ _, hΩ _, hΩ _, hΩ _⟩
  rw [hp, hWp] at h
  have h0 := h.trans (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))
  have h2 := WalkFamilies.eq_zero_of_hs2_eq_zero (le_antisymm (Real.sqrt_eq_zero'.1
    (le_antisymm h0 (Real.sqrt_nonneg _))) (hs2_nonneg _))
  exact hg1 (Units.ext (sub_eq_zero.1 h2))

end RetainedUnit

end CoreLean
