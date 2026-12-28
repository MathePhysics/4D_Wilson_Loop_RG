module

public import CoreLean.WilsonLoop.Core.DensityStepGood
public import CoreLean.WilsonLoop.Core.StepLayerRead
public import CoreLean.WilsonLoop.Core.StepArgNums

@[expose] public section

/-!
# The gauges of a step for small `γ`

Core (`BALABAN_CORE.tex`), `lem:layer-gauge-condition` and `lem:layer-gauges`: a regular gauge field has gauges on the cubes of the layers. For small `γ` the numbers of the regularity satisfy the
conditions of the gauges at all scales of a step at once, for the new domains, the old boundary and relic terms, the old `𝐑`-terms, and the sets in the support of the old label.

* `StepGaugesHold`: the four statements for one step.
* `exists_gamma_stepGauges`: **they hold for small `γ`.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}

/-- **The gauges of a step**: a gauge field which is regular with the numbers `τ` near a set has gauges with the constant `Br` and the radii `θρ₀` there. The sets are the domains of the new terms, the
domains of the old boundary and relic terms, the domains of the old `𝐑`-terms, and the subsets of the support of the old label. -/
def StepGaugesHold (hG : G.LieInput) {t : CoreTerm C G n} {σ : t.label.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (hj : n + 1 ≤ S.seqDom.k) (Br θ : ℝ) (τ ρ₀ : ℕ → ℝ) : Prop :=
      (∀ (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) →
        IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) U → LayerGauges S.seqDom G Br S.seqDom.Ω (n + 1) (C.toScales.toTorus (S.termSet k X)) (fun l => θ * ρ₀ l) U) ∧
      (∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) →
        IsRegularIn hG S.seqDom τ (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 S.seqDom.Ω (t.marginZone (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i) U →
          LayerGauges S.seqDom G Br S.seqDom.Ω (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1
            (C.toScales.toTorus (t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ∩ t.label.support)) (fun l => θ * ρ₀ l) U) ∧
      (∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) (U : Config N (SequenceAverages.N0 S.seqDom)), i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) →
        (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ i.1 S.seqDom.Ω
          (extSet S.seqDom (C.toScales.toTorus (CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k i.1)) ∩
            latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
          LayerGauges S.seqDom G Br S.seqDom.Ω i.1 i.dom (fun l => θ * ρ₀ l) U) ∧
      ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
          (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
            latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
          LayerGauges S.seqDom G Br S.seqDom.Ω j (C.toScales.toTorus A) (fun l => θ * ρ₀ l) U

/-- **The gauges of a step hold for small `γ`**, with the regularity `τ_l = K_τε_l` and the radii `ρ_{0,l} = α_{0,l}/f`. -/
theorem exists_gamma_stepGauges (hG : G.LieInput) {L e m₁ R₁ : ℕ} (hL28 : 28 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) (hm₁ : m₁ ≤ e)
    (hRe : L * (R₁ * L ^ m₁) ≤ L ^ e) (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₁ : D.q₁ = D.q₀) (hpq : D.p₀ < D.q₀) {Kτ f : ℝ} (hK : 0 < Kτ) (hf : 0 < f) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e →
      ∀ {n : ℕ} {hk : n < C.k}, (∀ j ≤ n, 24 ≤ C.R j) → ∀ {τ ρ₀ : ℕ → ℝ} {Br θ : ℝ}, 1 ≤ Br → 1 / 2 ≤ θ → (∀ l ≤ n + 1, τ l = Kτ * s.ε l) → (∀ l ≤ n + 1, ρ₀ l = s.α₀ l / f) →
        ∀ {H : HistoryTests C G} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (hj : n + 1 ≤ S.seqDom.k), StepGaugesHold hG S hj Br θ τ ρ₀ := by
  obtain ⟨cg, Cg, hcg, hCg, HN⟩ := HistoryTests.BoundaryChangeStep.exists_newGauges hG hL28 hOdd hSize hBox
  obtain ⟨cg', Cg', hcg', hCg', HO⟩ := HistoryTests.BoundaryChangeStep.exists_stepGauges hG hL28 hOdd hSize hBox
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨γ₅, g0, g1, Hγ⟩ := exists_gamma_gauges D hp₀ hq₁ hpq (Kτ := Kτ) (f := f) (Mb := (L : ℝ) ^ e) (cg := min cg cg') (Cg := max Cg Cg') (r := 1 / 2) hK hf (pow_pos hL0 _) (lt_min hcg hcg')
    (hCg.trans (le_max_left _ _)) one_half_pos
  refine ⟨γ₅, g0, g1, fun γ hγ hγ5 {s C} hs hCL heC {n hk} hR {τ ρ₀ Br θ} hBr hθ hτ hρ₀ {H eM₁ R₂ t σ} S hj => ?_⟩
  subst hCL heC
  have K := Hγ γ hγ hγ5 hs hk hτ hρ₀ (ρ₁ := fun l => s.α₁ l / f) (fun _ _ => rfl)
  have k0 : ∀ l ≤ n + 1, 0 ≤ τ l := fun l hl => (K l hl).1.1.le
  have k1 : ∀ l ≤ n + 1, (C.L : ℝ) ^ C.eM * τ (l - 1) ≤ min cg cg' := fun l hl => (K l hl).1.2.1
  have k2 : ∀ l ≤ n + 1, max Cg Cg' * τ (l - 1) ≤ Br * (θ * ρ₀ l) := fun l hl => (K l hl).1.2.2.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hθ.trans (le_mul_of_one_le_left (one_half_pos.le.trans hθ) hBr)) (K l hl).2.2.1.le)
  have kC : ∀ l ≤ n + 1, 0 ≤ τ (l - 1) := fun l hl => k0 _ ((Nat.sub_le _ _).trans hl)
  refine ⟨fun k X U hU hreg => HN S hj rfl hm₁ hRe (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk)) k0 (fun l hl => (k1 l hl).trans (min_le_left _ _))
    (fun l hl => (mul_le_mul_of_nonneg_right (le_max_left _ _) (kC l hl)).trans (k2 l hl)) k X U hU hreg, ?_⟩
  exact HO S hj rfl hm₁ hRe (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk)) hR (fun l hl => k0 l (Nat.le_succ_of_le hl)) (fun l hl => (k1 l (Nat.le_succ_of_le hl)).trans (min_le_right _ _))
    fun l hl => (mul_le_mul_of_nonneg_right (le_max_right _ _) (kC l (Nat.le_succ_of_le hl))).trans (k2 l (Nat.le_succ_of_le hl))

end CoreLean.WilsonLoop

end
