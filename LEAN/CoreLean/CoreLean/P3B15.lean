module

public import CoreLean.P3B14b

@[expose] public section

/-! # `lem:layer-pair`(i), P3B15: the plaquettes of `U₀` at the plaquettes of `Y^{∼-1}`

For every chart `d` (with the minimal configuration `U₀` for the data `V₀` of `U` in the axial gauge): `U₀` is critical
(the last clause of the orbit), so it has the regularity `B₃ε₁` of the orbit (`regular_of_critical`). At a plaquette
of `Y^{∼-1}` let `j` be the least scale of its corners; its corners lie in `Ω_j`, hence in the domain `j` of `𝖲_Y`
(`localised_layer_of_tildeNeg`), and the unit `plaqUnit` is `a_j`. So the plaquette is at most `B₃ε₁(a₀/a_j)²`.
* `tildeNeg_subset`, `sc_le_of_empty`, `layerPair_U0_plaq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem tildeNeg_subset (S : SeqDom) {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    (Y : Set (Tor (ellT S.L S.mT))) : tildeNeg S s 1 Y ⊆ Y := by
  intro x hx
  by_contra hxY
  have h := tildeNeg_far S hs hM hp hx hxY
  rw [dist_self] at h
  linarith

theorem sc_le_of_empty (S : SeqDom) {n : ℕ} (hS2 : S.Ω (n + 2) = ∅) (y : Site (SequenceAverages.N0 S)) :
    S.toDomSeq.sc y ≤ n + 1 := by
  by_contra h
  have h1 := S.ef_mem_sc y
  have h2 : S.Ω (S.toDomSeq.sc y) ⊆ S.Ω (n + 2) := S.Ω_anti (by omega)
  rw [hS2] at h2
  exact h2 h1

/-- **The plaquettes of `U₀` on `Y^{∼-1}`** (see the module documentation). -/
theorem layerPair_U0_plaq (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom) (n : ℕ)
    (Q : PairSetting hG S) (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let Ym1 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y
    ∀ (U V : SupportedConfig TY Yf N) (d : SupportChart hG SY Q.P Q.m₁_le Y U V) {ε₁ : ℝ},
      RetainedSupportedMinimalOrbitAt hG TY Yf (supportData hG SY Q.P Q.m₁_le Y U) Q.P.aV0 (Q.P.B₃ * ε₁) →
      ∀ μ ν x, μ ≠ ν → PlaqIn Ym1 μ ν x →
        hs ((plaq (supportedConfigValue TY Yf d.U₀) μ ν x : Mat) - 1) ≤
          Q.P.B₃ * ε₁ * (a0 S / plaqUnit S μ ν x) ^ 2 := by
  intro SY TY Yf Ym1 U V d ε₁ hOrbit μ ν x hμν hx
  have hcrit : SupportedCriticalField TY hG Yf d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  -- the least scale of the corners
  let sc := S.toDomSeq.sc
  let j₀ := min (min (sc x) (sc (x + unit _ μ))) (min (sc (x + unit _ ν)) (sc (x + unit _ μ + unit _ ν)))
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hmono : Monotone (fun j : ℕ => a0 S * (S.L : ℝ) ^ j) := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hab) (a0_pos S).le
  have hunit : plaqUnit S μ ν x = sp S.L S.k j₀ := by
    unfold plaqUnit vectorBlockSpacing
    rw [← hmono.map_min, ← hmono.map_min, ← hmono.map_min]
    simp only [Lattices.sp, a0, j₀, sc]
    rw [mul_comm]
    rfl
  have hj₀n : j₀ ≤ n + 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (sc_le_of_empty S hS2 x))
  have hcorner (y : Site (SequenceAverages.N0 S)) (hy : y ∈ Ym1) (hjy : j₀ ≤ sc y) :
      y ∈ Yf ∩ TY.toDomSeq.Ω j₀ := by
    have hsM := gridSide_pos S S.mM n
    have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
    have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
    refine ⟨tildeNeg_subset S hsM hM0 hp Y hy, ?_⟩
    change TY.ef y ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y j₀
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · rw [h0]; unfold localisedDomain; simp only [if_true]; exact mem_univ _
    · have hyΩ : S.ef y ∈ S.Ω j₀ := S.Ω_anti hjy (S.ef_mem_sc y)
      exact localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hy hpos hj₀n hyΩ
  have hPI : PlaqIn (Yf ∩ TY.toDomSeq.Ω j₀) μ ν x :=
    ⟨hcorner _ hx.1 ((min_le_left _ _).trans (min_le_left _ _)),
     hcorner _ hx.2.1 ((min_le_left _ _).trans (min_le_right _ _)),
     hcorner _ hx.2.2.1 ((min_le_right _ _).trans (min_le_left _ _)),
     hcorner _ hx.2.2.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hk : j₀ ≤ TY.k := by change j₀ ≤ S.k; omega
  have hb := (hreg.2 j₀ hk).1 μ ν x hPI
  rw [hunit]
  exact hb

end CoreLean.RetainedSmallField

end
