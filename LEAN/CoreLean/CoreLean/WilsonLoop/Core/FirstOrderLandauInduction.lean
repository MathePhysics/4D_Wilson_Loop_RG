module

public import CoreLean.RetainedLandauGaugeInduction
public import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# First-order bounds in the Landau gauge induction

## Main definitions and results

* `FirstOrderLandauGaugeAt` retains the constraint and the first two regional estimates
  of `RetainedLandauGaugeAt`.
* `firstOrderLandauGaugeAt_succ` and `firstOrderLandauGaugeAt_of_prefixes` give the
  induction for any condition on the gauge orbit admitting a first-order estimate.

## Implementation notes

Only the values and first differences on the previous prefix enter the correction.
The hypothesis on the moved field can therefore vary with the prefix. The application
to Hölder curvature supplies it by gauge invariance and truncation.

## References

* Core, `C-thm:landau-gauge`, `C-prop:landau-steps`, `C-lem:landau-constraint`.
* Supplement, `S-lem:holder-landau`, `S-eq:holder-landau`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The regional value and forward difference estimates of `S-eq:holder-landau`. -/
def FirstOrderRegionalBounds (S : SeqDom) (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (K : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j →
    sp S.L S.k j * ‖A μ x‖ ≤ K ∧
    ∀ ν : Fin 4, sp S.L S.k j ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ K

omit [NeZero N] in
/-- Both estimates in `S-eq:holder-landau` persist with a larger bound. -/
theorem FirstOrderRegionalBounds.mono {U₀ : Cfg} {A : Form1 N (SequenceAverages.N0 S)}
    {K K' : ℝ} (h : FirstOrderRegionalBounds S U₀ A K) (hK : K ≤ K') :
    FirstOrderRegionalBounds S U₀ A K' := by
  intro j hj μ x hx
  obtain ⟨hv, hd⟩ := h j hj μ x hx
  exact ⟨hv.trans hK, fun ν ↦ (hd ν).trans hK⟩

/-- The representative in `S-lem:holder-landau`, including `C-eq:landau-constraint`.
Compared with `RetainedLandauGaugeAt` we keep only the first-order bounds. -/
def FirstOrderLandauGaugeAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ U : Config N (SequenceAverages.N0 S)) (K : ℝ) : Prop :=
  ∃ (u : Site (SequenceAverages.N0 S) → Matˣ) (A : Form1 N (SequenceAverages.N0 S)),
    (∀ x, u x ∈ G.carrier) ∧ Admissible S .mean U₀ u ∧ (∀ μ x, A μ x ∈ G.lie) ∧
    U.gauge (fun x ↦ (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A) ∧
    InLandauGauge S hG ΩD U₀ A ∧ FirstOrderRegionalBounds S U₀ A K ∧
    relativeAverage S U₀ A = constraintField S .mean (layerData S U) (layerData S U₀)

/-- Enlarge the bound of a representative in `S-lem:holder-landau`. -/
theorem FirstOrderLandauGaugeAt.mono {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ U : Cfg}
    {K K' : ℝ} (h : FirstOrderLandauGaugeAt S hG ΩD U₀ U K) (hK : K ≤ K') :
    FirstOrderLandauGaugeAt S hG ΩD U₀ U K' := by
  obtain ⟨u, A, hu, hadm, hA, hmove, hg, hreg, heq⟩ := h
  exact ⟨u, A, hu, hadm, hA, hmove, hg, hreg.mono hK, heq⟩

/-- The conclusion of `C-thm:landau-gauge` supplies the first-order conclusion
of `S-lem:holder-landau`, in particular at the initial scale. -/
theorem _root_.CoreLean.RetainedGauge.RetainedLandauGaugeAt.firstOrder
    {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ U : Cfg} {ε B : ℝ}
    (h : RetainedLandauGaugeAt S hG ΩD U₀ U ε B) :
    FirstOrderLandauGaugeAt S hG ΩD U₀ U (B * ε) := by
  obtain ⟨u, A, hu, hadm, hA, hmove, hg, hreg, heq⟩ := h
  refine ⟨u, A, hu, hadm, hA, hmove, hg, ?_, heq⟩
  intro j hj μ x hx
  obtain ⟨hv, hd, -⟩ := hreg j hj μ x hx
  exact ⟨hv, hd⟩

/-- The a priori estimate of `S-lem:holder-landau` (i') at fixed sizes. The condition
`P` on the corrected field can be any condition valid throughout the given gauge orbit. -/
def FirstOrderLandauAprioriAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Config N (SequenceAverages.N0 S))
    (P : Config N (SequenceAverages.N0 S) → Prop) (α₁ α₂ K : ℝ) : Prop :=
  ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lie) →
    P (AverageHolo.moveC U₀ (aC S • A)) → InLandauGauge S hG ΩD U₀ A →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    (∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ 480 * S.L * α₁) →
    FirstOrderRegionalBounds S U₀ A K

/-- The induction step of `S-lem:holder-landau`. Apply `C-prop:landau-steps`(ii)
at size `b`, read the constraint at size `C * b` and recover the bound `K`. -/
theorem firstOrderLandauGaugeAt_succ {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ U : Cfg}
    {m : ℕ} (hm : m ≤ S.k) {c C b α₁ K : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hPrev : FirstOrderLandauGaugeAt (S.truncate (m - 1)) hG ΩD U₀ U b)
    (hCorrection : RetainedLandauCorrectionAt S hG ΩD U₀ m c C)
    (hAxial : InAxialGauge (S.truncate m) .mean U₀ U)
    (hConstraint : LandauInductionConstraint (S.truncate m) G U₀ U α₁ (C * b))
    {P : Cfg → Prop} (hP : ∀ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) → P (U.gauge u))
    (hApriori : FirstOrderLandauAprioriAt (S.truncate m) hG ΩD U₀ P α₁ (C * b) K) :
    FirstOrderLandauGaugeAt (S.truncate m) hG ΩD U₀ U K := by
  let T := S.truncate m
  obtain ⟨v, B, hv, hadm, hB, hmove, -, hreg, -⟩ := hPrev
  change Fine → Matˣ at v
  change Form1 N (SequenceAverages.N0 S) at B
  change U.gauge v⁻¹ = AverageHolo.moveC U₀ (aC S • B) at hmove
  have hrestore : (AverageHolo.moveC U₀ (aC S • B)).gauge v = U := by
    rw [← hmove, Config.gauge_gauge]
    exact (congrArg U.gauge (mul_inv_cancel v)).trans U.gauge_one
  -- In the last region use the preceding spacing, since Ω m ⊆ Ω (m - 1).
  have hinput (j : ℕ) (hj : j ≤ m) (μ : Fin 4) (x : Fine) (hx : S.ef x ∈ S.Ω j) :
      sp S.L S.k (min j (m - 1)) * ‖B μ x‖ ≤ b ∧
      ∀ ν : Fin 4, sp S.L S.k (min j (m - 1)) ^ 2 * ‖Dfw (aC S) U₀ ν (B μ) x‖ ≤ b := by
    apply hreg _ ((min_le_left _ _).trans (hj.trans hm))
    rw [truncate_Ω_of_le S (min_le_right _ _)]
    exact S.Ω_anti (min_le_left _ _) hx
  obtain ⟨lam, A, hlam, hA, hadm', hchange, hg, -, -, hval⟩ :=
    hCorrection B v b hb hbc hB hv hinput hadm (by rwa [hrestore])
  let w (x : Fine) := expU (Complex.I • lam x)
  let u := v * w
  have hu (x : Fine) : u x ∈ G.carrier :=
    G.carrier.mul_mem (hv x) (RelativeAverage.exp_mem_of_lie G (hlam x))
  have hact : U.gauge u⁻¹ = AverageHolo.moveC U₀ (aC T • A) := by
    rw [show u⁻¹ = w⁻¹ * v⁻¹ from mul_inv_rev v w, ← Config.gauge_gauge]
    exact (congrArg (fun V : Cfg ↦ V.gauge w⁻¹) hmove).trans hchange
  have hsize (j : ℕ) (hj : j ≤ T.k) (μ : Fin 4) (x : Fine) (hx : T.ef x ∈ T.Ω j) :
      sp T.L T.k j * ‖A μ x‖ ≤ C * b :=
    (mul_le_mul_of_nonneg_right (regional_spacing_le hj hx) (norm_nonneg _)).trans (hval μ x)
  obtain ⟨heq, havg⟩ := hConstraint u A hu hA hadm' hact hsize
  refine ⟨u, A, hu, hadm', hA, hact, hg, hApriori A hA ?_ hg hsize havg, heq⟩
  exact (congrArg P hact).mp (hP _ fun x ↦ G.carrier.inv_mem (hu x))

/-- Induction on the prefixes in `C-thm:landau-gauge` and `S-lem:holder-landau`.
Allow different data radii, bounds and gauge-invariant conditions at each depth.
In particular the last step can use the original data radius. -/
theorem firstOrderLandauGaugeAt_of_prefixes {ΩD : Set (Tor (ellT S.L S.mT))} {U₀ U : Cfg}
    {c C : ℝ} (α K : ℕ → ℝ) (P : ℕ → Cfg → Prop)
    (hBase : FirstOrderLandauGaugeAt (S.truncate 0) hG ΩD U₀ U (K 0))
    (hSize : ∀ m ≤ S.k, 0 < m → 0 ≤ K (m - 1) ∧ K (m - 1) ≤ c)
    (hCorrection : ∀ m ≤ S.k, 0 < m → RetainedLandauCorrectionAt S hG ΩD U₀ m c C)
    (hAxial : ∀ m ≤ S.k, 0 < m → InAxialGauge (S.truncate m) .mean U₀ U)
    (hConstraint : ∀ m ≤ S.k, 0 < m →
      LandauInductionConstraint (S.truncate m) G U₀ U (α m) (C * K (m - 1)))
    (hP : ∀ m ≤ S.k, 0 < m → ∀ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) → P m (U.gauge u))
    (hApriori : ∀ m ≤ S.k, 0 < m →
      FirstOrderLandauAprioriAt (S.truncate m) hG ΩD U₀ (P m) (α m) (C * K (m - 1)) (K m)) :
    FirstOrderLandauGaugeAt S hG ΩD U₀ U (K S.k) := by
  have hall (m : ℕ) (hm : m ≤ S.k) : FirstOrderLandauGaugeAt (S.truncate m) hG ΩD U₀ U (K m) := by
    induction m with
    | zero => exact hBase
    | succ m ih =>
      have hp := Nat.succ_pos m
      obtain ⟨hb, hbc⟩ := hSize _ hm hp
      exact firstOrderLandauGaugeAt_succ hm hb hbc (ih (Nat.le_of_succ_le hm))
        (hCorrection _ hm hp) (hAxial _ hm hp) (hConstraint _ hm hp) (hP _ hm hp)
        (hApriori _ hm hp)
  convert! hall S.k le_rfl using 1
  congr 1
  exact S.truncate_full.symm

end CoreLean.WilsonLoop
