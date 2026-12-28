module

public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.RetainedNearbyCriticalUniform

/-!
# The analytic solution on a uniform ball about a critical field

## Main definitions

* `CriticalBall` keeps the analytic solution and its real gauge at the same pair.
* `HasCriticalBallsAt` states uniformity over the tori at one block exponent and one regularity,
  and `HasCriticalBalls` for every target regularity.

## Main statements

* `exists_criticalBall` gives a uniform ball of complex constraint rows at a regular
  critical configuration. For real data in this ball the same solution gives a
  critical configuration in the prescribed regularity class, up to a real gauge.

## Implementation notes

Use the starting chart of the nearby-critical theorem to retain the equality of
the analytic lift constant with the uniform constant. Choose the common block
exponent above any prescribed lower bound before prescribing the regularity.

## References

* Core `thm:critical`, `lem:nearby-critical`, `eq:coordinates-constant`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  MultiscaleAverages RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-- The chart at a critical pair in Core `thm:critical`(iii), with the real move
of `lem:nearby-critical` in the regularity class `a₀`. -/
structure CriticalBall (T : SeqDom) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (a₀ a : ℝ) where
  /-- The regularity constant at the starting pair. -/
  α : ℝ
  /-- The radius for the lift in Core `thm:critical`. -/
  a₄ : ℝ
  /-- Bound on the linear lift. -/
  B_H : ℝ
  /-- Constant for the two fixed points. -/
  C₆ : ℝ
  /-- The two reconstructions of Core `thm:critical`. -/
  d : RetainedCriticalSolutionData (S := T) hG U α a₄ B_H C₆
  /-- The lift radius is positive. -/
  a₄_pos : 0 < a₄
  /-- The projected current vanishes at a critical field. -/
  projected : retainedSecondProjectedGreen hG Set.univ U (current (aC T) hG U)
    (current (aC T) hG U) = 0
  /-- The solution vanishes for the unperturbed data. -/
  zero : retainedCriticalSolution d 0 = 0
  /-- Analyticity at all complex Lie-valued rows in the given ball. -/
  analytic : ∀ b : LBond T → Mat, (∀ c, b c ∈ G.lieC) → nearbyCriticalLayerNorm T b ≤ a →
    AnalyticAt ℂ (retainedCriticalSolution d) (fun c ↦ b c.val)
  /-- The real solution gives a critical field for the new data up to gauge. -/
  nearby : ∀ V : LBond T → Matˣ, (∀ c, V c ∈ G.carrier) →
    RetainedNearbyConstraintDefined T V (layerData T U) →
    let b := principalConstraintField T V (layerData T U)
    nearbyCriticalLayerNorm T b ≤ a →
    let A := retainedCriticalSolution d (fun c ↦ b c.val)
    (∀ μ x, A μ x ∈ G.lie) ∧ ∃ u : Site (SequenceAverages.N0 T) → Matˣ,
      (∀ x, u x ∈ G.carrier) ∧
      let X := (AverageHolo.moveC U (aC T • A)).gauge u
      CriticalField T hG X ∧ X ∈ DataFibre T G V ∧ RegularField T hG X a₀

/-- **Critical balls at one regularity** (Core `thm:critical`(iii), `lem:nearby-critical`): every
sequence with the scale factor `L`, the block exponent `m`, the separation product at least `ρ`
and `10 L^m < ℓ_𝕋` has, at every configuration in `𝔘(a)` which is critical, a critical ball whose
real moves land in `𝔘(a₀)`. -/
def HasCriticalBallsAt (hG : G.LieInput) (L m : ℕ) (ρ a₀ a : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → S.mM = m →
    ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ U : Config N (SequenceAverages.N0 S), RegularField S hG U a → CriticalField S hG U →
      Nonempty (CriticalBall S hG U a₀ a)

/-- Uniform version of Core `lem:nearby-critical` at exponent `m` with lower bound
`ρ` on the separation product. The target regularity is prescribed afterwards. -/
def HasCriticalBalls (hG : G.LieInput) (L m : ℕ) (ρ : ℝ) : Prop :=
  ∀ a₀ : ℝ, 0 < a₀ → ∃ a : ℝ, 0 < a ∧ HasCriticalBallsAt hG L m ρ a₀ a

/-- Uniformity in the sequence in Core `thm:critical` and `lem:nearby-critical`.
Choose the lower cutoff on the exponent before the desired regularity `a₀`. One
small number `a` suffices for the regularity of the base and the norm of the rows.
There is nothing to prove at a number `L` which is not the scale factor of a sequence. -/
theorem exists_criticalBall [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (L w₀ : ℕ) :
    ∃ (m : ℕ) (ρ : ℝ), w₀ ≤ m ∧ HasCriticalBalls hG L m ρ := by
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨w₀, 0, le_rfl, fun _ _ ↦ ⟨1, one_pos, fun S hS ↦ (hT ⟨S, hS⟩).elim⟩⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨m, R, ρ, c, P, a₄, B, C, a₅, B₅, _, _, _, _, hw, hm, -, -, hc, hP,
    ha₄, hB, -, ha₅, hB₅, -, -, -, -, -, -, start⟩ :=
    retained_background_common_starting_chart T hG w₀ G.isClosed_mats G.isConnected_carrier
  obtain ⟨c₄, cb, J, hc₄, hcb, hJ, move⟩ := retained_nearby_critical_of_critical_solution_data
    G G.isClosed_mats hG G.isConnected_carrier T.L T.three_le_L
  obtain ⟨cRef, rD, href, hrD, data⟩ := retained_nearby_critical_data_chart hG G.isClosed_mats
    (hS T) (by unfold hS; have := T.three_le_L; omega)
  refine ⟨m, max ρ (4 * (T.L : ℝ)), hw, fun a₀ h₀ ↦ ?_⟩
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0,
      (20 * (T.L : ℝ) + 3 * R) * (T.L : ℝ)^m * (T.L : ℝ)^3 * a < c ∧
      (((T.L ^ m : ℕ) : ℝ) + 1) * P * a < a₅ ∧
      (T.L : ℝ)^2 * a < c₄ ∧ a < cRef ∧ a < rD ∧ a < a₅ ∧ B * a < a₄ ∧
      (T.L : ℝ) * B₅ * (P * a + a) < c₄ ∧
      (1 + 10 * B₅) * (P * a + a) < cb ∧
      512 * (B₅ + Real.sqrt N * P) * (P * a + a) < 1 ∧
      (1 + J) * (1 + 10 * B₅) * (P * a + a) < a₀ := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    simp only [eventually_and]
    repeat' apply And.intro
    all_goals
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      simp [hc, ha₅, hc₄, href, hrD, ha₄, hcb, h₀]
  obtain ⟨a, ha, box, h₅, h₄, hRef, hD, ha₅', ha₄', sm, budget, log, reg⟩ :=
    (eventually_mem_nhdsWithin.and small).exists
  change 0 < a at ha
  refine ⟨a, ha, fun Q hQL hM hsep hQ10 U hu hcrit ↦ ?_⟩
  rw [hM, ← hQL] at hsep
  rw [← hQL] at box h₅ h₄ sm
  obtain ⟨d, hsol, -, -, hB', han, -⟩ := start Q hQL hM ((le_max_left _ _).trans hsep)
    hQ10 U a ha.le hu box.le h₅.le
  obtain ⟨-, hproj, hz⟩ := hsol.2.2 hcrit
  refine ⟨{ α := P * a, a₄ := a₄, B_H := B, C₆ := C, d := d, a₄_pos := ha₄
            projected := hproj, zero := hz, analytic := ?_, nearby := ?_ }⟩
  · intro b hb hb'
    apply (han (fun c ↦ b c.val) (fun c ↦ hb c.val) ?_).1
    rw [hB', retained_critical_torus_layer_norm]
    exact (mul_le_mul_of_nonneg_left hb' hB.le).trans ha₄'.le
  intro V hV hdef b hb
  have hRM : 2 * Q.L ≤ Q.R * Q.L ^ Q.mM := by
    have h : 4 * (Q.L : ℝ) ≤ ((Q.R * Q.L ^ Q.mM : ℕ) : ℝ) := by
      rw [hM]; exact (le_max_right _ _).trans hsep
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans (by exact_mod_cast h)
  obtain ⟨he, hexp, hlie⟩ := data Q (by simp only [hS, hQL])
    (nearby_level_size Q (hM.symm ▸ hm) hQ10) hRM U a ha.le hRef.le hu V hV hdef (hb.trans hD.le)
  have hnb : nearbyCriticalLayerNorm Q (constraintField Q .mean V (layerData Q U)) ≤ a :=
    he ▸ (show nearbyCriticalLayerNorm Q (principalConstraintField Q V (layerData Q U)) ≤ a from hb)
  have hs := add_le_add_right hnb (P * a)
  have hP₀ := zero_le_one.trans hP
  obtain ⟨-, hA, -, hu', -, hC, hf, hr⟩ := move Q hQL m R ρ c P a₄ B C a₅ B₅ hP hB₅ U a d hsol
    V hM hsep ha.le hu (by simpa only [Nat.cast_pow] using box.le) h₅.le h₄.le
    hV hexp hlie (hnb.trans ha₅'.le)
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt sm)
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans budget.le)
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans log.le)
  have hb' : b = constraintField Q .mean V (layerData Q U) := he
  rw [hb']
  exact ⟨hA, _, hu', hC, hf, retained_regularField_mono hG Q _
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans reg.le) hr⟩

end WilsonLoop
end CoreLean
