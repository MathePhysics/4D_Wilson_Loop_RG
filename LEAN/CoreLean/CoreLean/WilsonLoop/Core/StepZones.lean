module

public import CoreLean.StepActDet
public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.WalkReadable

@[expose] public section

/-!
# The sets on which the bounds of the arguments of a step are asked

Core, `cor:step-argument-admissible`: the quadruple of a pair with the bounds of a step's argument on `Y^∼` is admissible for the walks in the interior of a union `Y` of cubes of
`π_n`. For the terms which read the pair on a set `Z` of sites, `Y` is the union of the cubes which meet `Z`. If `Z` is itself
the set of the sites of a union of cubes, no site is added: the pair is given on `Z` only (`cor:support-argument-admissible`).

* `readZone`: this union; `isReadable_readZone`: a set of sites whose neighbours lie in `Z` is readable in it.
* `exists_stepAdm`: the arguments with the bounds of a step are admissible on it; `SettingAdm.of_stepAdm`: also for the walks of the determinant.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField
open WalkFamilies WalkFamilies.ActStep GridMaps

section Zone

variable {S : SeqDom} {n : ℕ} (hn : n ≤ S.k)

/-- The cubes of `π_n` which meet a set of sites. -/
def readCubes (Z : Set (Site (SequenceAverages.N0 S))) : Finset (scaleGrid S n).Idx := @Finset.filter _ (fun c => ∃ z ∈ Z, (stepGrid S hn).cubeOf z = c) (Classical.decPred _) Finset.univ

/-- **The union of the cubes of `π_n` which meet a set `Z` of sites.** -/
def readZone (Z : Set (Site (SequenceAverages.N0 S))) : Set (Tor (ellT S.L S.mT)) := gset S n (readCubes hn Z)

theorem isCubeUnion_readZone (Z : Set (Site (SequenceAverages.N0 S))) : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) (readZone hn Z) := isCubeUnion_gset hn _

/-- A site lies in the zone of `Z` if and only if its cube contains a site of `Z`. -/
theorem ef_mem_readZone_iff {Z : Set (Site (SequenceAverages.N0 S))} {x : Site (SequenceAverages.N0 S)} :
    S.ef x ∈ readZone hn Z ↔ ∃ z ∈ Z, (stepGrid S hn).cubeOf z = (stepGrid S hn).cubeOf x :=
  (ef_mem_gset_iff hn).trans ((@Finset.mem_filter _ _ (_) _ _).trans (and_iff_right (Finset.mem_univ _)))

/-- **A set of sites whose neighbours lie in `Z` is readable in the zone of `Z`.** -/
theorem isReadable_readZone {Z X : Set (Site (SequenceAverages.N0 S))} (hX : ∀ x ∈ X, ∀ z, dinf z x ≤ 1 → z ∈ Z) : IsReadable S (readZone hn Z) X :=
  isReadable_of_neighbours fun x hx z hz => (ef_mem_readZone_iff hn).2 ⟨z, hX x hx z hz, rfl⟩

end Zone

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The arguments with the bounds of a step are admissible** on the readable sets of a union of cubes of `π_n` (`exists_eventually_admissible` for all the arguments). -/
theorem exists_stepAdm (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
      ∀ {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
        {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD),
      S.L = R₀.L → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γ → 0 < F.β → ∀ {βd : ℝ}, F.β ≤ βd → βd < 1 →
      ∀ {Ysh : Set (Tor (ellT S.L S.mT))}, IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh → ∀ {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n mw F.RW ΩD W →
      ∀ {t n' γ₀ : ℝ}, ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ c5' →
      ∀ {B : ℝ}, 0 ≤ B →
        2 * (S.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t + (S.L : ℝ) ^ 2 * (1 + B) * n' < F.cGam' →
        16 * (S.L : ℝ) ^ 3 * (1 + B) * γ₀ < γ → ∀ j : ℕ,
          StepAdm (tilde S (gridSide S (S.L ^ S.mM) n) Ysh ∩ latSupport S W) (Ysh ∩ latSupport S W) βd t n' γ₀ A Ysh B j := by
  obtain ⟨c5', B2', m₁, h1, h2, H⟩ := exists_eventually_admissible G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, h1, h2, ?_⟩
  intro rM F S n hj mw hmw hC γ CD ΩD _ A a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 βd a12 a13 Ysh hY W hW t n' γ₀ n1 B hB n2 n3 j x hb hl h
  exact (H A a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 hY hW hb hl h n1 hB n2 n3).mono fun z hz s hs X hX => hz s hs X hX.1 hX.2

/-- **The same for the walks of the determinant and of the functions `𝗓_c`** of a step. -/
theorem SettingAdm.of_stepAdm {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
    {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) {Br : ℝ} (hBr : 1 ≤ Br)
    (hle : G.carrier ≤ G.complexified) {Yt Ys Ysh : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))} {βd t n' γ₀ R : ℝ} (hR : 1 ≤ R) {j : ℕ}
    (h : StepAdm Yt Ys βd t n' γ₀ X.A Ysh R j) : SettingAdm hG βd t n' γ₀ (X.pset Br hBr) Yt Ys Ysh j := fun x hb hl hx =>
  (h x hb hl hx).quad hle hb hR

end CoreLean.WilsonLoop

end
