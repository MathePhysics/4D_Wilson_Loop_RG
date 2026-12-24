module

public import CoreLean.P3B15

@[expose] public section

/-! # `lem:layer-pair`(i), P3B16: the current of `U₀` at the bonds of `Y^{∼-1}`

As for the plaquettes (P3B15): `U₀` has the regularity `B₃ε₁` of the orbit, whose current bound
`‖J(U₀)(b)‖ ≤ B₃ε₁a_j^{-3}` holds at the bonds of `Y ∩ Ω_j` whose six plaquettes lie in `Y`. At a bond of `Y^{∼-1}`,
with `j` the least scale of its ends, the ends lie in the domain `j` of `𝖲_Y`, the six plaquettes have their corners
within `a₀` of an end, hence in `Y` (`tildeNeg_far`), and `bondUnit = a_j`.
* `neighbour_mem_of_tildeNeg`, `layerPair_U0_current`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies SupportCont

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A fine site within `a₀` of a point of `Y^{∼-1}` lies in `Y`. -/
theorem neighbour_mem_of_tildeNeg (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (hmM : 1 ≤ S.mM)
    {Y : Set (Tor (ellT S.L S.mT))}
    {x z : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y)
    (hd : dist (S.ef z) (S.ef x) ≤ a0 S) : S.ef z ∈ Y := by
  by_contra hz
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have h := tildeNeg_far S hsM hM0 hp hx hz
  rw [dist_comm] at h
  have hlt : a0 S < gridSide S (S.L ^ S.mM) n := by
    unfold gridSide
    have h1 : (1 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by
      have : 1 < S.L ^ S.mM := Nat.one_lt_pow (by omega) (by have := S.three_le_L; omega)
      exact_mod_cast this
    have h2 : a0 S ≤ sp S.L S.k n := by
      have := S.sp_mono (Nat.zero_le n)
      simpa [sp, a0] using this
    have h3 : 0 < a0 S := a0_pos S
    nlinarith
  linarith

/-- **The current of `U₀` on `Y^{∼-1}`** (see the module documentation). -/
theorem layerPair_U0_current (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom) (n : ℕ)
    (Q : PairSetting hG S) (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let Ym1 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y
    ∀ (U V : SupportedConfig TY Yf N) (d : SupportChart hG SY Q.P Q.m₁_le Y U V) {ε₁ : ℝ},
      RetainedSupportedMinimalOrbitAt hG TY Yf (supportData hG SY Q.P Q.m₁_le Y U) Q.P.aV0 (Q.P.B₃ * ε₁) →
      ∀ μ x, x ∈ bondsOf Ym1 μ →
        bondUnit S μ x ^ 3 * ‖current (aC TY) hG (supportedConfigValue TY Yf d.U₀) μ x‖ ≤ Q.P.B₃ * ε₁ := by
  intro SY TY Yf Ym1 U V d ε₁ hOrbit μ x hx
  have hcrit : SupportedCriticalField TY hG Yf d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  let sc := S.toDomSeq.sc
  let j₀ := min (sc x) (sc (x + unit _ μ))
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hmono : Monotone (fun j : ℕ => a0 S * (S.L : ℝ) ^ j) := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hab) (a0_pos S).le
  have hunit : bondUnit S μ x = sp S.L S.k j₀ := by
    unfold bondUnit vectorBlockSpacing
    rw [← hmono.map_min]
    simp only [Lattices.sp, a0, j₀, sc]
    rw [mul_comm]
    rfl
  have hj₀n : j₀ ≤ n + 1 := (min_le_left _ _).trans (sc_le_of_empty S hS2 x)
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hcorner (y : Site (SequenceAverages.N0 S)) (hy : y ∈ Ym1) (hjy : j₀ ≤ sc y) :
      y ∈ Yf ∩ TY.toDomSeq.Ω j₀ := by
    refine ⟨tildeNeg_subset S hsM hM0 hp Y hy, ?_⟩
    change TY.ef y ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y j₀
    rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
    · rw [h0]; unfold localisedDomain; simp only [if_true]; exact mem_univ _
    · have hyΩ : S.ef y ∈ S.Ω j₀ := S.Ω_anti hjy (S.ef_mem_sc y)
      exact localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hy hpos hj₀n hyΩ
  have h0 := hcorner x hx.1 (min_le_left _ _)
  have h1 := hcorner _ hx.2 (min_le_right _ _)
  -- the six plaquettes of the bond lie in `Y`
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h00 : S.mM = 0 := by omega
    rw [h00, pow_zero] at hM
    have : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
    nlinarith
  have hnear (z y : Site (SequenceAverages.N0 S)) (hy : y ∈ Ym1) (hd : dist (S.ef z) (S.ef y) ≤ a0 S) :
      z ∈ Yf := neighbour_mem_of_tildeNeg S hn.le hmM hy hd
  have hnb (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y + unit _ ν)) (S.ef y) ≤ a0 S :=
    support_neighbor_dist S y ν
  have hnb' (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y - unit _ ν)) (S.ef y) ≤ a0 S := by
    have h := support_neighbor_dist S (y - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h
    exact h
  have hxY : x ∈ Yf := tildeNeg_subset S hsM hM0 hp Y hx.1
  have hx1Y : x + unit _ μ ∈ Yf := tildeNeg_subset S hsM hM0 hp Y hx.2
  have hSix : Six (PlaqIn Yf) μ x := by
    intro ν hν
    refine ⟨⟨hxY, hnear _ x hx.1 (hnb x ν), hx1Y, ?_⟩, ⟨hnear _ x hx.1 (hnb' x ν), ?_, ?_, ?_⟩⟩
    · rw [add_right_comm]; exact hnear _ _ hx.2 (hnb _ ν)
    · rw [sub_add_cancel]; exact hxY
    · have e : x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν := by abel
      rw [e]; exact hnear _ _ hx.2 (hnb' _ ν)
    · rw [sub_add_cancel]; exact hx1Y
  have hk : j₀ ≤ TY.k := by change j₀ ≤ S.k; omega
  have hb := (hreg.2 j₀ hk).2 μ x h0 h1 hSix
  rw [hunit]
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j₀
  have hsp3 : 0 < sp S.L S.k j₀ ^ 3 := by positivity
  calc sp S.L S.k j₀ ^ 3 * ‖current (aC TY) hG (supportedConfigValue TY Yf d.U₀) μ x‖
      ≤ sp S.L S.k j₀ ^ 3 * (Q.P.B₃ * ε₁ / sp S.L S.k j₀ ^ 3) := mul_le_mul_of_nonneg_left hb hsp3.le
    _ = Q.P.B₃ * ε₁ := by field_simp

end CoreLean.RetainedSmallField

end
